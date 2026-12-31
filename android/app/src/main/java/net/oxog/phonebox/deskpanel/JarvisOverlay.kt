package net.oxog.phonebox.deskpanel

import android.Manifest
import android.animation.ObjectAnimator
import android.animation.ValueAnimator
import android.annotation.SuppressLint
import android.app.Activity
import android.content.Context
import android.content.Intent
import android.content.pm.PackageManager
import android.graphics.Color
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.os.VibrationEffect
import android.os.Vibrator
import android.speech.RecognitionListener
import android.speech.RecognizerIntent
import android.speech.SpeechRecognizer
import android.speech.tts.TextToSpeech
import android.speech.tts.UtteranceProgressListener
import android.text.TextUtils
import android.util.Log
import android.view.Gravity
import android.view.KeyEvent
import android.view.View
import android.view.ViewGroup
import android.webkit.JavascriptInterface
import android.webkit.PermissionRequest
import android.webkit.WebChromeClient
import android.webkit.WebResourceRequest
import android.webkit.WebResourceResponse
import android.webkit.WebSettings
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.TextView
import androidx.webkit.WebViewAssetLoader
import org.json.JSONObject
import java.io.BufferedReader
import java.io.InputStreamReader
import java.net.HttpURLConnection
import java.net.URL
import java.util.Locale

/**
 * Integración nativa ambiental de J.A.R.V.I.S. dentro de PhoneBox (v11):
 * - Diseño cristal neutro oscuro + acento verde esmeralda (#10B981 / #34D399), calibrado
 *   para Redmi Note 13 Pro+ en horizontal (2712x1220 / 904x407dp) y responsive.
 * - SIN cuadros de diálogo flotantes: al escuchar o ejecutar, atenúa sutilmente la pantalla
 *   y enciende un halo luminoso verde + barra de luz fluida en el borde inferior con texto
 *   limpio sobre el brillo.
 * - Modo híbrido automático (Gemini Live + respaldo Flash + voz Android TTS), IP automática
 *   desde AgentLink y silencio real de hardware (Vol+ y Vol- juntos o mantener presionado).
 */
class JarvisOverlay(
    private val activity: Activity,
    private val panelWeb: WebView,
    private val agentLink: AgentLink
) {

    companion object {
        private const val TAG = "JarvisOverlay"
        private const val PREFS = "jarvis_overlay_prefs"
        private const val KEY_BACKEND = "backend_url"
        private const val DEFAULT_BACKEND = "http://192.168.40.12:3000"
        private const val REQ_MIC = 4091
        private const val FALLBACK_COOLDOWN_MS = 15 * 60 * 1000L
        private val WAKE_REGEX = Regex(
            "\\b(jarvis|yarvis|harvis|jarbis|yarbis|charvis|sarvis|yaris|darvis|javis|garvis|j\\.a\\.r\\.v\\.i\\.s)\\b",
            RegexOption.IGNORE_CASE
        )
        private val AFTER_WAKE_REGEX = Regex(
            "^.*?\\b(?:jarvis|yarvis|harvis|jarbis|yarbis|charvis|sarvis|yaris|darvis|javis|garvis|j\\.a\\.r\\.v\\.i\\.s)\\b[,:\\s]*",
            RegexOption.IGNORE_CASE
        )
    }

    private val handler = Handler(Looper.getMainLooper())
    private val prefs by lazy { activity.getSharedPreferences(PREFS, Context.MODE_PRIVATE) }

    private var hiddenWeb: WebView? = null
    private var webReady = false

    // Minimal glass status pill + integrated ambient light bar (NO dialog box!)
    private var miniPill: TextView? = null
    private var dimOverlay: View? = null
    private var bottomGlowView: View? = null
    private var lightBarContainer: LinearLayout? = null
    private var whisperText: TextView? = null
    private var lightRibbon: View? = null
    private var pulseAnimator: ObjectAnimator? = null

    private var speechRecognizer: SpeechRecognizer? = null
    private var tts: TextToSpeech? = null
    private var ttsReady = false

    private var wakeListening = false
    private var wakeStartedAtMs = 0L
    private var wakeDetected = false
    private var lastCapturedAfterWake = ""
    private var awaitingSingleFallback = false

    private var isConnected = false
    private var isBusyFallback = false
    private var fallbackMode = false
    private var fallbackUntilMs = 0L

    private var isMicMuted = false
    private var destroyed = false
    private var volUpPressed = false
    private var volDownPressed = false
    private var comboConsumed = false

    private var backendUrl: String
        get() = (prefs.getString(KEY_BACKEND, DEFAULT_BACKEND) ?: DEFAULT_BACKEND).trimEnd('/')
        set(value) {
            prefs.edit().putString(KEY_BACKEND, value.trimEnd('/')).apply()
        }

    private fun resolveBackendUrl(): String {
        val info = runCatching { agentLink.connectionInfo() }.getOrNull()
        val host = info?.found?.takeIf { it.isNotBlank() }
            ?: info?.manual?.firstOrNull { it.isNotBlank() }
            ?: info?.paired?.firstOrNull { it.isNotBlank() }
        if (!host.isNullOrBlank()) {
            val cleanHost = host.substringBefore(':').trim()
            if (cleanHost.isNotBlank()) return "http://$cleanHost:3000"
        }
        return backendUrl
    }

    private val hideAmbientRunnable = Runnable {
        hideAmbientBar()
    }

    private val restartWakeRunnable = Runnable {
        if (!destroyed && !isMicMuted && !isConnected && !isBusyFallback && !awaitingSingleFallback) {
            startWakeRecognizer()
        }
    }

    private val commitWakeRunnable = Runnable {
        if (!destroyed && wakeDetected && !isConnected && !isMicMuted && !isBusyFallback) {
            val cmd = lastCapturedAfterWake.trim()
            activateJarvis(cmd)
        }
    }

    private val ttsSafetyUnlockRunnable = Runnable {
        if (!destroyed && isBusyFallback) {
            Log.w(TAG, "TTS safety unlock triggered -> resuming wake listener")
            isBusyFallback = false
            awaitingSingleFallback = false
            updateMiniPill()
            scheduleWakeRestart(300L)
        }
    }

    private val wakeWatchdogRunnable: Runnable = object : Runnable {
        override fun run() {
            if (destroyed) return
            if (!isMicMuted && !isConnected && !isBusyFallback && !awaitingSingleFallback) {
                val ageMs = System.currentTimeMillis() - wakeStartedAtMs
                if (!wakeListening) {
                    Log.i(TAG, "Wake watchdog: not listening -> starting SpeechRecognizer")
                    startWakeRecognizer()
                } else if (!wakeDetected && ageMs > 22_000L) {
                    Log.i(TAG, "Wake watchdog: recycling stale SpeechRecognizer after ${ageMs}ms")
                    stopWakeRecognizer()
                    startWakeRecognizer()
                }
            }
            handler.postDelayed(this, 6000L)
        }
    }

    fun attach() {
        val root = activity.findViewById<ViewGroup>(android.R.id.content) ?: return
        val density = activity.resources.displayMetrics.density
        fun dp(v: Int) = (v * density).toInt()

        // 1. Subtle screen-dimming veil (non-blocking, fades in only while J.A.R.V.I.S. is active)
        val dim = View(activity).apply {
            setBackgroundColor(Color.parseColor("#5C05080B"))
            alpha = 0f
            visibility = View.GONE
            isClickable = false
            isFocusable = false
        }
        root.addView(
            dim,
            FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT
            )
        )
        dimOverlay = dim

        // 2. Soft luminous bottom edge glow (emerald aurora rising from bottom edge)
        val glow = View(activity).apply {
            background = bottomGlowDrawable("#10B981")
            alpha = 0f
            visibility = View.GONE
            isClickable = false
            isFocusable = false
        }
        root.addView(
            glow,
            FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                dp(84),
                Gravity.BOTTOM
            )
        )
        bottomGlowView = glow

        // 3. Integrated bottom light ribbon + clean whisper caption (NO floating box!)
        val barContainer = LinearLayout(activity).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER_HORIZONTAL
            visibility = View.GONE
            alpha = 0f
            isClickable = false
            isFocusable = false
            setPadding(dp(36), 0, dp(36), dp(10))
        }

        val caption = TextView(activity).apply {
            text = ""
            textSize = 13f
            typeface = Typeface.create("sans-serif-medium", Typeface.NORMAL)
            setTextColor(Color.parseColor("#F8FAFC"))
            gravity = Gravity.CENTER
            maxLines = 2
            ellipsize = TextUtils.TruncateAt.END
            setShadowLayer(12f, 0f, 2f, Color.parseColor("#E6000000"))
            setPadding(dp(12), 0, dp(12), dp(8))
        }

        val ribbon = View(activity).apply {
            background = lightRibbonDrawable("#10B981", "#6EE7B7")
            elevation = dp(8).toFloat()
        }

        barContainer.addView(
            caption,
            LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            )
        )
        barContainer.addView(
            ribbon,
            LinearLayout.LayoutParams(
                dp(460),
                dp(4)
            )
        )

        root.addView(
            barContainer,
            FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.WRAP_CONTENT,
                Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL
            )
        )
        lightBarContainer = barContainer
        whisperText = caption
        lightRibbon = ribbon

        // 4. Discreet neutral obsidian frosted pill in top-right corner
        val pill = TextView(activity).apply {
            text = "● J.A.R.V.I.S."
            textSize = 11f
            typeface = Typeface.create("sans-serif-medium", Typeface.BOLD)
            setTextColor(Color.parseColor("#E2E8F0"))
            setPadding(dp(11), dp(5), dp(11), dp(5))
            background = pillDrawable("#990D1016", "#33FFFFFF", dp(18).toFloat())
            elevation = dp(12).toFloat()
            setOnClickListener {
                when {
                    isMicMuted -> toggleMuteHardware()
                    isConnected -> {
                        isConnected = false
                        hiddenWeb?.evaluateJavascript("window.jarvisSleepToStandby?.()", null)
                        updateMiniPill()
                        hideAmbientBar()
                        scheduleWakeRestart(450L)
                    }
                    isBusyFallback || awaitingSingleFallback -> {
                        awaitingSingleFallback = false
                        isBusyFallback = false
                        stopWakeRecognizer()
                        runCatching { tts?.stop() }
                        updateMiniPill()
                        hideAmbientBar()
                        scheduleWakeRestart(450L)
                    }
                    else -> {
                        vibrateShort()
                        activateJarvis("")
                    }
                }
            }
            setOnLongClickListener {
                toggleMuteHardware()
                true
            }
        }
        root.addView(
            pill,
            FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.WRAP_CONTENT,
                FrameLayout.LayoutParams.WRAP_CONTENT,
                Gravity.TOP or Gravity.END
            ).apply {
                topMargin = dp(10)
                marginEnd = dp(48)
            }
        )
        miniPill = pill

        // 5. Android Spanish TextToSpeech + Hidden WebRTC engine
        initTts()
        ensureMicPermission()
        initHiddenEngine(root)
        scheduleWakeRestart(600L)
        handler.postDelayed(wakeWatchdogRunnable, 6000L)
    }

    private fun bottomGlowDrawable(hex: String): GradientDrawable {
        val base = Color.parseColor(hex)
        val c0 = Color.argb(0, Color.red(base), Color.green(base), Color.blue(base))
        val c1 = Color.argb(65, Color.red(base), Color.green(base), Color.blue(base))
        val c2 = Color.argb(150, Color.red(base), Color.green(base), Color.blue(base))
        return GradientDrawable(GradientDrawable.Orientation.TOP_BOTTOM, intArrayOf(c0, c1, c2))
    }

    private fun lightRibbonDrawable(edgeHex: String, coreHex: String): GradientDrawable {
        val edge = Color.parseColor(edgeHex)
        val core = Color.parseColor(coreHex)
        val trans = Color.argb(0, Color.red(edge), Color.green(edge), Color.blue(edge))
        val mid = Color.argb(230, Color.red(edge), Color.green(edge), Color.blue(edge))
        return GradientDrawable(
            GradientDrawable.Orientation.LEFT_RIGHT,
            intArrayOf(trans, mid, core, mid, trans)
        ).apply {
            cornerRadius = 999f
        }
    }

    private fun startRibbonPulse() {
        pulseAnimator?.cancel()
        val target = lightRibbon ?: return
        pulseAnimator = ObjectAnimator.ofFloat(target, View.ALPHA, 0.55f, 1.0f).apply {
            duration = 900L
            repeatMode = ValueAnimator.REVERSE
            repeatCount = ValueAnimator.INFINITE
            start()
        }
    }

    private fun stopRibbonPulse() {
        pulseAnimator?.cancel()
        pulseAnimator = null
        lightRibbon?.alpha = 1f
    }

    private fun showAmbientBar(
        text: String,
        edgeHex: String = "#10B981",
        coreHex: String = "#6EE7B7",
        dimScreen: Boolean = true,
        pulse: Boolean = true,
        autoHideMs: Long = 0L
    ) {
        activity.runOnUiThread {
            handler.removeCallbacks(hideAmbientRunnable)
            bottomGlowView?.background = bottomGlowDrawable(edgeHex)
            lightRibbon?.background = lightRibbonDrawable(edgeHex, coreHex)
            whisperText?.text = text
            whisperText?.visibility = if (text.isBlank()) View.GONE else View.VISIBLE

            if (dimScreen) {
                dimOverlay?.visibility = View.VISIBLE
                dimOverlay?.animate()?.alpha(1f)?.setDuration(220L)?.start()
            } else {
                dimOverlay?.animate()?.alpha(0f)?.setDuration(200L)?.withEndAction {
                    dimOverlay?.visibility = View.GONE
                }?.start()
            }

            bottomGlowView?.visibility = View.VISIBLE
            bottomGlowView?.animate()?.alpha(1f)?.setDuration(220L)?.start()

            lightBarContainer?.visibility = View.VISIBLE
            lightBarContainer?.animate()?.alpha(1f)?.setDuration(200L)?.start()

            if (pulse) startRibbonPulse() else stopRibbonPulse()

            if (autoHideMs > 0L) {
                handler.postDelayed(hideAmbientRunnable, autoHideMs)
            }
        }
    }

    private fun hideAmbientBar() {
        activity.runOnUiThread {
            handler.removeCallbacks(hideAmbientRunnable)
            stopRibbonPulse()
            dimOverlay?.animate()?.alpha(0f)?.setDuration(240L)?.withEndAction {
                dimOverlay?.visibility = View.GONE
            }?.start()
            bottomGlowView?.animate()?.alpha(0f)?.setDuration(240L)?.withEndAction {
                bottomGlowView?.visibility = View.GONE
            }?.start()
            lightBarContainer?.animate()?.alpha(0f)?.setDuration(200L)?.withEndAction {
                lightBarContainer?.visibility = View.GONE
            }?.start()
        }
    }

    private fun initTts() {
        runCatching {
            tts = TextToSpeech(activity) { status ->
                if (status == TextToSpeech.SUCCESS) {
                    val locales = listOf(
                        Locale("es", "CO"),
                        Locale("es", "MX"),
                        Locale("es", "US"),
                        Locale("es", "ES")
                    )
                    for (loc in locales) {
                        val r = tts?.setLanguage(loc) ?: TextToSpeech.LANG_NOT_SUPPORTED
                        if (r != TextToSpeech.LANG_MISSING_DATA && r != TextToSpeech.LANG_NOT_SUPPORTED) {
                            break
                        }
                    }
                    tts?.setSpeechRate(1.06f)
                    tts?.setOnUtteranceProgressListener(object : UtteranceProgressListener() {
                        override fun onStart(utteranceId: String?) {}
                        override fun onDone(utteranceId: String?) {
                            activity.runOnUiThread {
                                handler.removeCallbacks(ttsSafetyUnlockRunnable)
                                isBusyFallback = false
                                awaitingSingleFallback = false
                                updateMiniPill()
                                if (!isMicMuted && !isConnected) {
                                    scheduleWakeRestart(350L)
                                }
                            }
                        }
                        @Deprecated("Deprecated in Java")
                        override fun onError(utteranceId: String?) {
                            activity.runOnUiThread {
                                handler.removeCallbacks(ttsSafetyUnlockRunnable)
                                isBusyFallback = false
                                awaitingSingleFallback = false
                                updateMiniPill()
                                if (!isMicMuted && !isConnected) {
                                    scheduleWakeRestart(450L)
                                }
                            }
                        }
                    })
                    ttsReady = true
                }
            }
        }
    }

    private fun speakFallback(text: String) {
        val clean = text.replace(Regex("[*_`#]+"), "").trim()
        handler.removeCallbacks(ttsSafetyUnlockRunnable)
        if (ttsReady && clean.isNotBlank()) {
            val safetyMs = (clean.length * 75L + 1800L).coerceIn(2800L, 9000L)
            handler.postDelayed(ttsSafetyUnlockRunnable, safetyMs)
            val params = Bundle()
            val res = tts?.speak(clean, TextToSpeech.QUEUE_FLUSH, params, "jarvis_${System.currentTimeMillis()}")
            if (res != TextToSpeech.SUCCESS) {
                handler.removeCallbacks(ttsSafetyUnlockRunnable)
                isBusyFallback = false
                awaitingSingleFallback = false
                updateMiniPill()
                scheduleWakeRestart(400L)
            }
        } else {
            isBusyFallback = false
            awaitingSingleFallback = false
            updateMiniPill()
            scheduleWakeRestart(400L)
        }
    }

    fun handleKeyEvent(event: KeyEvent): Boolean {
        val code = event.keyCode
        if (code != KeyEvent.KEYCODE_VOLUME_UP && code != KeyEvent.KEYCODE_VOLUME_DOWN) return false

        if (event.action == KeyEvent.ACTION_DOWN) {
            if (code == KeyEvent.KEYCODE_VOLUME_UP) volUpPressed = true
            if (code == KeyEvent.KEYCODE_VOLUME_DOWN) volDownPressed = true
            if (volUpPressed && volDownPressed && !comboConsumed) {
                comboConsumed = true
                toggleMuteHardware()
                return true
            }
            return comboConsumed
        } else if (event.action == KeyEvent.ACTION_UP) {
            if (code == KeyEvent.KEYCODE_VOLUME_UP) volUpPressed = false
            if (code == KeyEvent.KEYCODE_VOLUME_DOWN) volDownPressed = false
            val wasCombo = comboConsumed
            if (!volUpPressed && !volDownPressed) comboConsumed = false
            return wasCombo
        }
        return false
    }

    fun toggleMuteHardware() {
        isMicMuted = !isMicMuted
        vibrateShort()
        if (isMicMuted) {
            isConnected = false
            isBusyFallback = false
            awaitingSingleFallback = false
            wakeDetected = false
            lastCapturedAfterWake = ""
            handler.removeCallbacks(commitWakeRunnable)
            handler.removeCallbacks(restartWakeRunnable)
            stopWakeRecognizer()
            runCatching { tts?.stop() }
            hiddenWeb?.evaluateJavascript("window.jarvisHardMute?.()", null)
            updateMiniPill()
            showAmbientBar(
                "Micrófono silenciado · Vol+ y Vol- para reactivar",
                edgeHex = "#E11D48",
                coreHex = "#FB7185",
                dimScreen = false,
                pulse = false,
                autoHideMs = 2400L
            )
        } else {
            updateMiniPill()
            showAmbientBar(
                "Micrófono activo · Di \"Jarvis\" cuando me necesites",
                edgeHex = "#10B981",
                coreHex = "#6EE7B7",
                dimScreen = false,
                pulse = false,
                autoHideMs = 2000L
            )
            if (ensureMicPermission()) {
                scheduleWakeRestart(300L)
            }
        }
    }

    private fun extractAfterWake(text: String): String {
        return AFTER_WAKE_REGEX.replaceFirst(text, "").trim()
    }

    private fun isInFallbackCooldown(): Boolean {
        if (fallbackMode && System.currentTimeMillis() >= fallbackUntilMs) {
            fallbackMode = false
        }
        return fallbackMode
    }

    private fun activateJarvis(command: String) {
        activity.runOnUiThread {
            if (destroyed || isMicMuted) return@runOnUiThread
            handler.removeCallbacks(commitWakeRunnable)
            handler.removeCallbacks(restartWakeRunnable)
            wakeDetected = false
            lastCapturedAfterWake = ""
            stopWakeRecognizer()

            if (isInFallbackCooldown()) {
                if (command.isNotBlank()) {
                    runFallbackCommand(command)
                } else {
                    listenSingleFallbackCommand()
                }
                return@runOnUiThread
            }

            isConnected = true
            updateMiniPill()
            val caption = if (command.isNotBlank()) "\"$command\"" else "Te escucho, señor…"
            showAmbientBar(caption, "#10B981", "#6EE7B7", dimScreen = true, pulse = true)
            if (webReady) {
                val escaped = JSONObject.quote(command)
                hiddenWeb?.evaluateJavascript("window.jarvisAutoConnect?.($escaped)", null)
            }
        }
    }

    private fun listenSingleFallbackCommand() {
        activity.runOnUiThread {
            if (destroyed || isMicMuted || !hasMicPermission()) return@runOnUiThread
            if (!SpeechRecognizer.isRecognitionAvailable(activity)) return@runOnUiThread
            stopWakeRecognizer()
            awaitingSingleFallback = true
            isBusyFallback = true
            updateMiniPill()
            showAmbientBar("Escuchando…", "#10B981", "#6EE7B7", dimScreen = true, pulse = true)

            val sr = SpeechRecognizer.createSpeechRecognizer(activity)
            sr.setRecognitionListener(object : RecognitionListener {
                override fun onReadyForSpeech(params: Bundle?) {}
                override fun onBeginningOfSpeech() {}
                override fun onRmsChanged(rmsdB: Float) {}
                override fun onBufferReceived(buffer: ByteArray?) {}
                override fun onEndOfSpeech() {}

                override fun onError(error: Int) {
                    awaitingSingleFallback = false
                    isBusyFallback = false
                    stopWakeRecognizer()
                    updateMiniPill()
                    hideAmbientBar()
                    scheduleWakeRestart(350L)
                }

                override fun onPartialResults(partialResults: Bundle?) {
                    val best = partialResults?.getStringArrayList(SpeechRecognizer.RESULTS_RECOGNITION)?.firstOrNull()
                    if (!best.isNullOrBlank()) {
                        showAmbientBar("Escuchando… \"$best\"", "#10B981", "#6EE7B7", dimScreen = true, pulse = true)
                    }
                }

                override fun onResults(results: Bundle?) {
                    awaitingSingleFallback = false
                    val best = results?.getStringArrayList(SpeechRecognizer.RESULTS_RECOGNITION)?.firstOrNull()?.trim().orEmpty()
                    stopWakeRecognizer()
                    if (best.isNotBlank()) {
                        runFallbackCommand(best)
                    } else {
                        isBusyFallback = false
                        updateMiniPill()
                        hideAmbientBar()
                        scheduleWakeRestart(350L)
                    }
                }

                override fun onEvent(eventType: Int, params: Bundle?) {}
            })

            val intent = Intent(RecognizerIntent.ACTION_RECOGNIZE_SPEECH).apply {
                putExtra(RecognizerIntent.EXTRA_LANGUAGE_MODEL, RecognizerIntent.LANGUAGE_MODEL_FREE_FORM)
                putExtra(RecognizerIntent.EXTRA_LANGUAGE, "es-CO")
                putExtra(RecognizerIntent.EXTRA_PARTIAL_RESULTS, true)
                putExtra(RecognizerIntent.EXTRA_MAX_RESULTS, 1)
                putExtra(RecognizerIntent.EXTRA_SPEECH_INPUT_COMPLETE_SILENCE_LENGTH_MILLIS, 1200L)
            }
            speechRecognizer = sr
            runCatching { sr.startListening(intent) }.onFailure {
                awaitingSingleFallback = false
                isBusyFallback = false
                updateMiniPill()
                hideAmbientBar()
                scheduleWakeRestart(500L)
            }
        }
    }

    private fun runFallbackCommand(command: String) {
        isConnected = false
        isBusyFallback = true
        updateMiniPill()
        showAmbientBar("\"$command\"", "#059669", "#A7F3D0", dimScreen = true, pulse = true)

        Thread {
            try {
                val targetUrl = "${resolveBackendUrl()}/api/fallback/chat"
                val conn = (URL(targetUrl).openConnection() as HttpURLConnection).apply {
                    requestMethod = "POST"
                    connectTimeout = 8000
                    readTimeout = 25000
                    doOutput = true
                    setRequestProperty("Accept", "application/json")
                    setRequestProperty("Content-Type", "application/json; charset=utf-8")
                    val payload = JSONObject().put("text", command).toString()
                    outputStream.use { os -> os.write(payload.toByteArray(Charsets.UTF_8)) }
                }
                val code = conn.responseCode
                val stream = if (code in 200..299) conn.inputStream else conn.errorStream
                val raw = stream?.let { BufferedReader(InputStreamReader(it)).use { r -> r.readText() } } ?: "{}"
                conn.disconnect()

                val json = JSONObject(raw)
                if (code in 200..299 && json.optBoolean("ok", false)) {
                    val reply = json.optString("reply", "Listo, señor.")
                    val page = json.optString("page", "")
                    activity.runOnUiThread {
                        if (page.isNotBlank()) {
                            val escapedPage = JSONObject.quote(page)
                            panelWeb.evaluateJavascript("window.__jarvisShowPage?.($escapedPage)", null)
                        }
                        showAmbientBar(reply, "#10B981", "#6EE7B7", dimScreen = false, pulse = false, autoHideMs = 5200L)
                        speakFallback(reply)
                    }
                } else {
                    val errMsg = json.optString("error", "Error HTTP $code")
                    activity.runOnUiThread {
                        isBusyFallback = false
                        updateMiniPill()
                        showAmbientBar(errMsg, "#E11D48", "#FB7185", dimScreen = false, pulse = false, autoHideMs = 4200L)
                        scheduleWakeRestart(1000L)
                    }
                }
            } catch (ex: Exception) {
                activity.runOnUiThread {
                    isBusyFallback = false
                    updateMiniPill()
                    showAmbientBar(ex.message ?: "Sin conexión al PC", "#E11D48", "#FB7185", dimScreen = false, pulse = false, autoHideMs = 4200L)
                    scheduleWakeRestart(1200L)
                }
            }
        }.start()
    }

    private fun scheduleWakeRestart(delayMs: Long) {
        handler.removeCallbacks(restartWakeRunnable)
        if (!destroyed && !isMicMuted && !isConnected && !isBusyFallback && !awaitingSingleFallback) {
            handler.postDelayed(restartWakeRunnable, delayMs)
        }
    }

    private fun startWakeRecognizer() {
        activity.runOnUiThread {
            if (destroyed || isMicMuted || isConnected || isBusyFallback || awaitingSingleFallback || wakeListening) return@runOnUiThread
            if (!hasMicPermission()) {
                scheduleWakeRestart(1500L)
                return@runOnUiThread
            }
            if (!SpeechRecognizer.isRecognitionAvailable(activity)) {
                Log.w(TAG, "SpeechRecognizer not available on device")
                return@runOnUiThread
            }

            stopWakeRecognizer()
            wakeDetected = false
            lastCapturedAfterWake = ""

            val sr = SpeechRecognizer.createSpeechRecognizer(activity)
            sr.setRecognitionListener(object : RecognitionListener {
                override fun onReadyForSpeech(params: Bundle?) {
                    wakeListening = true
                }

                override fun onBeginningOfSpeech() {}
                override fun onRmsChanged(rmsdB: Float) {}
                override fun onBufferReceived(buffer: ByteArray?) {}
                override fun onEndOfSpeech() {
                    wakeListening = false
                }

                override fun onError(error: Int) {
                    wakeListening = false
                    Log.d(TAG, "Wake SR onError=$error wakeDetected=$wakeDetected")
                    if (wakeDetected && !isConnected && !isMicMuted && !isBusyFallback) {
                        val cmd = lastCapturedAfterWake.trim()
                        activateJarvis(cmd)
                        return
                    }
                    stopWakeRecognizer()
                    val delay = when (error) {
                        SpeechRecognizer.ERROR_NO_MATCH,
                        SpeechRecognizer.ERROR_SPEECH_TIMEOUT -> 180L
                        SpeechRecognizer.ERROR_RECOGNIZER_BUSY -> 650L
                        else -> 900L
                    }
                    scheduleWakeRestart(delay)
                }

                override fun onResults(results: Bundle?) {
                    wakeListening = false
                    val matches = results?.getStringArrayList(SpeechRecognizer.RESULTS_RECOGNITION)
                    val matched = matches?.firstOrNull { WAKE_REGEX.containsMatchIn(it) }
                    if (matched != null || wakeDetected) {
                        val finalCmd = when {
                            matched != null -> extractAfterWake(matched).ifBlank { lastCapturedAfterWake.trim() }
                            else -> lastCapturedAfterWake.trim()
                        }
                        activateJarvis(finalCmd)
                    } else {
                        scheduleWakeRestart(150L)
                    }
                }

                override fun onPartialResults(partialResults: Bundle?) {
                    val matches = partialResults?.getStringArrayList(SpeechRecognizer.RESULTS_RECOGNITION)
                    val best = matches?.firstOrNull { WAKE_REGEX.containsMatchIn(it) }
                        ?: matches?.firstOrNull()
                        ?: return

                    if (!wakeDetected) {
                        if (WAKE_REGEX.containsMatchIn(best)) {
                            wakeDetected = true
                            vibrateShort()
                            val after = extractAfterWake(best)
                            if (after.isNotBlank()) {
                                lastCapturedAfterWake = after
                                showAmbientBar("Escuchando… \"$after\"", "#10B981", "#6EE7B7", dimScreen = true, pulse = true)
                                handler.removeCallbacks(commitWakeRunnable)
                                handler.postDelayed(commitWakeRunnable, 750L)
                            } else {
                                showAmbientBar("Te escucho, señor…", "#10B981", "#6EE7B7", dimScreen = true, pulse = true)
                                handler.removeCallbacks(commitWakeRunnable)
                                handler.postDelayed(commitWakeRunnable, 1100L)
                            }
                        }
                    } else {
                        val after = if (WAKE_REGEX.containsMatchIn(best)) extractAfterWake(best) else best.trim()
                        if (after.isNotBlank()) {
                            lastCapturedAfterWake = after
                            showAmbientBar("Escuchando… \"$after\"", "#10B981", "#6EE7B7", dimScreen = true, pulse = true)
                            handler.removeCallbacks(commitWakeRunnable)
                            handler.postDelayed(commitWakeRunnable, 750L)
                        }
                    }
                }

                override fun onEvent(eventType: Int, params: Bundle?) {}
            })

            val intent = Intent(RecognizerIntent.ACTION_RECOGNIZE_SPEECH).apply {
                putExtra(RecognizerIntent.EXTRA_LANGUAGE_MODEL, RecognizerIntent.LANGUAGE_MODEL_FREE_FORM)
                putExtra(RecognizerIntent.EXTRA_LANGUAGE, "es-CO")
                putExtra(RecognizerIntent.EXTRA_PARTIAL_RESULTS, true)
                putExtra(RecognizerIntent.EXTRA_MAX_RESULTS, 3)
                putExtra(RecognizerIntent.EXTRA_SPEECH_INPUT_COMPLETE_SILENCE_LENGTH_MILLIS, 1200L)
                putExtra(RecognizerIntent.EXTRA_SPEECH_INPUT_POSSIBLY_COMPLETE_SILENCE_LENGTH_MILLIS, 900L)
            }

            speechRecognizer = sr
            wakeStartedAtMs = System.currentTimeMillis()
            runCatching {
                sr.startListening(intent)
                wakeListening = true
            }.onFailure {
                Log.w(TAG, "Failed to start wake recognizer: ${it.message}")
                wakeListening = false
                scheduleWakeRestart(1200L)
            }
        }
    }

    private fun stopWakeRecognizer() {
        wakeListening = false
        speechRecognizer?.let { sr ->
            runCatching { sr.stopListening() }
            runCatching { sr.cancel() }
            runCatching { sr.destroy() }
        }
        speechRecognizer = null
    }

    private fun vibrateShort() {
        runCatching {
            @Suppress("DEPRECATION")
            val v = activity.getSystemService(Context.VIBRATOR_SERVICE) as? Vibrator ?: return
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
                v.vibrate(VibrationEffect.createOneShot(45, VibrationEffect.DEFAULT_AMPLITUDE))
            } else {
                @Suppress("DEPRECATION")
                v.vibrate(45)
            }
        }
    }

    private fun pillDrawable(fillHex: String, strokeHex: String, radiusPx: Float): GradientDrawable {
        return GradientDrawable().apply {
            shape = GradientDrawable.RECTANGLE
            cornerRadius = radiusPx
            setColor(Color.parseColor(fillHex))
            setStroke(2, Color.parseColor(strokeHex))
        }
    }

    private fun updateMiniPill() {
        activity.runOnUiThread {
            val density = activity.resources.displayMetrics.density
            val radius = 18f * density
            miniPill?.apply {
                when {
                    isMicMuted -> {
                        text = "● Silenciado"
                        setTextColor(Color.parseColor("#FDA4AF"))
                        background = pillDrawable("#992A0912", "#66F43F5E", radius)
                    }
                    isBusyFallback -> {
                        text = "● Ejecutando"
                        setTextColor(Color.parseColor("#A7F3D0"))
                        background = pillDrawable("#B306281E", "#9934D399", radius)
                    }
                    isConnected -> {
                        text = "● En línea"
                        setTextColor(Color.parseColor("#6EE7B7"))
                        background = pillDrawable("#B306281E", "#AA10B981", radius)
                    }
                    else -> {
                        text = "● J.A.R.V.I.S."
                        setTextColor(Color.parseColor("#E2E8F0"))
                        background = pillDrawable("#990D1016", "#33FFFFFF", radius)
                    }
                }
            }
        }
    }

    private fun hasMicPermission(): Boolean {
        return if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.M) {
            activity.checkSelfPermission(Manifest.permission.RECORD_AUDIO) == PackageManager.PERMISSION_GRANTED
        } else {
            true
        }
    }

    private fun ensureMicPermission(): Boolean {
        if (hasMicPermission()) return true
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.M) {
            activity.requestPermissions(arrayOf(Manifest.permission.RECORD_AUDIO), REQ_MIC)
        }
        return false
    }

    @SuppressLint("SetJavaScriptEnabled")
    private fun initHiddenEngine(root: ViewGroup) {
        val assetLoader = WebViewAssetLoader.Builder()
            .addPathHandler("/assets/", WebViewAssetLoader.AssetsPathHandler(activity))
            .build()

        val wv = WebView(activity).apply {
            alpha = 0.01f
            isFocusable = false
            isClickable = false
            settings.javaScriptEnabled = true
            settings.domStorageEnabled = true
            settings.mediaPlaybackRequiresUserGesture = false
            settings.mixedContentMode = WebSettings.MIXED_CONTENT_ALWAYS_ALLOW
            addJavascriptInterface(NativeBridge(), "JarvisNative")
            webViewClient = object : WebViewClient() {
                override fun shouldInterceptRequest(
                    view: WebView,
                    request: WebResourceRequest
                ): WebResourceResponse? {
                    return assetLoader.shouldInterceptRequest(request.url)
                }

                override fun onPageFinished(view: WebView, url: String?) {
                    webReady = true
                }
            }
            webChromeClient = object : WebChromeClient() {
                override fun onPermissionRequest(request: PermissionRequest) {
                    activity.runOnUiThread {
                        if (hasMicPermission()) request.grant(request.resources) else request.deny()
                    }
                }
            }
            loadUrl("https://appassets.androidplatform.net/assets/jarvis/index.html")
        }

        root.addView(wv, FrameLayout.LayoutParams(1, 1))
        hiddenWeb = wv
    }

    fun destroy() {
        destroyed = true
        handler.removeCallbacksAndMessages(null)
        stopRibbonPulse()
        stopWakeRecognizer()
        runCatching {
            tts?.stop()
            tts?.shutdown()
        }
        tts = null
        hiddenWeb?.let { runCatching { it.destroy() } }
        hiddenWeb = null
        dimOverlay = null
        bottomGlowView = null
        lightBarContainer = null
        whisperText = null
        lightRibbon = null
        miniPill = null
    }

    inner class NativeBridge {
        @JavascriptInterface
        fun onHudEvent(payloadJson: String) {
            activity.runOnUiThread {
                try {
                    val obj = JSONObject(payloadJson)
                    val state = obj.optString("state", "idle")
                    val title = obj.optString("title", "")
                    val detail = obj.optString("detail", "")
                    val page = obj.optString("page", "")

                    if (page.isNotBlank()) {
                        val escapedPage = JSONObject.quote(page)
                        panelWeb.evaluateJavascript("window.__jarvisShowPage?.($escapedPage)", null)
                    }

                    when (state) {
                        "rate_limited" -> {
                            isConnected = false
                            fallbackMode = true
                            fallbackUntilMs = System.currentTimeMillis() + FALLBACK_COOLDOWN_MS
                            if (detail.isNotBlank()) {
                                runFallbackCommand(detail)
                            } else {
                                listenSingleFallbackCommand()
                            }
                        }
                        "idle" -> {
                            isConnected = false
                            if (!isBusyFallback && !awaitingSingleFallback) {
                                updateMiniPill()
                                hideAmbientBar()
                                if (!isMicMuted) {
                                    scheduleWakeRestart(500L)
                                }
                            }
                        }
                        "connecting" -> {
                            isConnected = true
                            updateMiniPill()
                            showAmbientBar(detail.ifBlank { "Conectando…" }, "#10B981", "#6EE7B7", dimScreen = true, pulse = true)
                        }
                        "done_speaking" -> {
                            isConnected = true
                            updateMiniPill()
                            showAmbientBar(detail, "#10B981", "#6EE7B7", dimScreen = false, pulse = false, autoHideMs = 4500L)
                        }
                        "tool" -> {
                            isConnected = true
                            updateMiniPill()
                            showAmbientBar(title.ifBlank { "Ejecutando…" }, "#059669", "#A7F3D0", dimScreen = true, pulse = true)
                        }
                        "speaking" -> {
                            isConnected = true
                            updateMiniPill()
                            showAmbientBar(detail, "#10B981", "#6EE7B7", dimScreen = false, pulse = true)
                        }
                        "error" -> {
                            isConnected = false
                            updateMiniPill()
                            showAmbientBar(detail.ifBlank { title }, "#E11D48", "#FB7185", dimScreen = false, pulse = false, autoHideMs = 4200L)
                            if (!isMicMuted) {
                                scheduleWakeRestart(1200L)
                            }
                        }
                        else -> {
                            isConnected = true
                            updateMiniPill()
                            val hideAfter = if (detail == "Dime, señor…") 2200L else 0L
                            showAmbientBar(detail.ifBlank { "Escuchando…" }, "#10B981", "#6EE7B7", dimScreen = true, pulse = true, autoHideMs = hideAfter)
                        }
                    }
                } catch (ex: Exception) {
                    Log.w(TAG, "HUD event parse error: ${ex.message}")
                }
            }
        }

        @JavascriptInterface
        fun request(method: String, path: String, bodyJson: String): String {
            return try {
                val targetUrl = "${resolveBackendUrl()}$path"
                val conn = (URL(targetUrl).openConnection() as HttpURLConnection).apply {
                    requestMethod = method
                    connectTimeout = 8000
                    readTimeout = 15000
                    setRequestProperty("Accept", "application/json")
                    if (method == "POST" || method == "PUT") {
                        doOutput = true
                        setRequestProperty("Content-Type", "application/json; charset=utf-8")
                        outputStream.use { os -> os.write(bodyJson.toByteArray(Charsets.UTF_8)) }
                    }
                }
                val code = conn.responseCode
                val stream = if (code in 200..299) conn.inputStream else conn.errorStream
                val text = stream?.let { BufferedReader(InputStreamReader(it)).use { r -> r.readText() } } ?: "{}"
                conn.disconnect()
                val wrapper = JSONObject()
                wrapper.put("ok", code in 200..299)
                wrapper.put("status", code)
                try {
                    val parsed = JSONObject(text)
                    if (code in 200..299) {
                        wrapper.put("data", parsed)
                    } else {
                        wrapper.put("error", parsed.optString("error", "HTTP $code"))
                        wrapper.put("data", parsed)
                    }
                } catch (_: Exception) {
                    wrapper.put("error", text)
                }
                wrapper.toString()
            } catch (ex: Exception) {
                JSONObject()
                    .put("ok", false)
                    .put("status", 0)
                    .put("error", ex.message ?: "Error de red con backend J.A.R.V.I.S.")
                    .toString()
            }
        }

        @JavascriptInterface
        fun close() {
            activity.runOnUiThread { toggleMuteHardware() }
        }

        @JavascriptInterface
        fun setBackendUrl(url: String) {
            if (url.startsWith("http://") || url.startsWith("https://")) {
                backendUrl = url
            }
        }
    }
}
