/* ============================================================
   بلدية العطف – نظام إدارة الانتخابات المحلية 2026
   منطق التطبيق، الحسابات الانتخابية، والتفاعل
   ============================================================ */
(function () {
  "use strict";

  var KEY = "atteuf_elections_2026_state_v1";
  var ADMIN_HASH_KEY = "atteuf_admin_hash_v2";
  var ADMIN_READY_KEY = "atteuf_admin_ready_v2";
  var OLD_ADMIN_CODE_KEY = "atteuf_admin_code";
  var LOGIN_FAIL_KEY = "atteuf_login_fails_v2";
  var LOGIN_LOCK_KEY = "atteuf_login_lock_v2";
  var ROLE_KEY = "atteuf_role";
  var ADMIN_PAGES = ["dashboard", "data"];
  var ADMIN_ACTIONS = ["add-program", "progress-plus", "progress-minus", "delete-program",
    "add-task", "toggle-task", "delete-task", "add-candidate", "delete-candidate", "export", "reset"];
  /* القائمتان الواردتان في الوثائق المرفقة فقط تدخلان محاكاة السيناريو */
  var POLL_IDS = ["wafaa", "fln"];
  var state;
  var ui = {
    page: "dashboard",
    role: "visitor",
    programSector: "الكل",
    programQuery: "",
    taskFilter: "الكل",
    candidateList: "all",
    candidateQuery: "",
    editList: "wafaa",
    pollShares: null,
    pollScenario: "base"
  };

  /* ---------------- helpers ---------------- */
  function $(sel, root) { return (root || document).querySelector(sel); }
  function $$(sel, root) { return Array.prototype.slice.call((root || document).querySelectorAll(sel)); }
  function esc(v) {
    return String(v == null ? "" : v)
      .replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;").replace(/'/g, "&#39;");
  }
  function clone(o) { return JSON.parse(JSON.stringify(o)); }

  /* SHA-256 بصيغة نصية ثابتة (بدون اعتماد على Secure Contexts)، لتخزين رمز الأدمن مشفّراً */
  var SHA_K = [
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
  ];
  function rotr(x, n) { return ((x >>> n) | (x << (32 - n))) >>> 0; }
  function sha256(text) {
    var msg = String(text), bytes = [], i, c, t;
    for (i = 0; i < msg.length; i++) {
      c = msg.charCodeAt(i);
      if (c < 0x80) bytes.push(c);
      else if (c < 0x800) bytes.push(0xc0 | (c >> 6), 0x80 | (c & 63));
      else bytes.push(0xe0 | (c >> 12), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63));
    }
    var bits = bytes.length * 8, hi = Math.floor(bits / 4294967296), lo = bits >>> 0;
    bytes.push(0x80);
    while (bytes.length % 64 !== 56) bytes.push(0);
    bytes.push((hi >>> 24) & 255, (hi >>> 16) & 255, (hi >>> 8) & 255, hi & 255,
      (lo >>> 24) & 255, (lo >>> 16) & 255, (lo >>> 8) & 255, lo & 255);
    var H = [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
    var w = new Array(64), off, a, b, cc, d, e, f, g, h, s0, s1, t1, t2, ch, maj;
    for (off = 0; off < bytes.length; off += 64) {
      for (t = 0; t < 16; t++) {
        w[t] = ((bytes[off + t * 4] << 24) | (bytes[off + t * 4 + 1] << 16) |
          (bytes[off + t * 4 + 2] << 8) | bytes[off + t * 4 + 3]) >>> 0;
      }
      for (t = 16; t < 64; t++) {
        s0 = rotr(w[t - 15], 7) ^ rotr(w[t - 15], 18) ^ (w[t - 15] >>> 3);
        s1 = rotr(w[t - 2], 17) ^ rotr(w[t - 2], 19) ^ (w[t - 2] >>> 10);
        w[t] = (w[t - 16] + s0 + w[t - 7] + s1) >>> 0;
      }
      a = H[0]; b = H[1]; cc = H[2]; d = H[3]; e = H[4]; f = H[5]; g = H[6]; h = H[7];
      for (t = 0; t < 64; t++) {
        s1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
        ch = (e & f) ^ (~e & g);
        t1 = (h + s1 + ch + SHA_K[t] + w[t]) >>> 0;
        s0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
        maj = (a & b) ^ (a & cc) ^ (b & cc);
        t2 = (s0 + maj) >>> 0;
        h = g; g = f; f = e; e = (d + t1) >>> 0;
        d = cc; cc = b; b = a; a = (t1 + t2) >>> 0;
      }
      H[0] = (H[0] + a) >>> 0; H[1] = (H[1] + b) >>> 0; H[2] = (H[2] + cc) >>> 0; H[3] = (H[3] + d) >>> 0;
      H[4] = (H[4] + e) >>> 0; H[5] = (H[5] + f) >>> 0; H[6] = (H[6] + g) >>> 0; H[7] = (H[7] + h) >>> 0;
    }
    return H.map(function (x) { return ("00000000" + x.toString(16)).slice(-8); }).join("");
  }
  function hashAdminCode(code) { return sha256("atteuf-admin-v2|" + String(code).trim()); }

  /* تنظيف بيانات JSON المستوردة: منع المفاتيح الخطرة وحماية من الإدخال الضخم/المتعمق */
  var BAD_KEYS = { __proto__: 1, constructor: 1, prototype: 1 };
  function sanitizeTree(value, depth) {
    if (depth > 8) throw new Error("depth");
    if (typeof value === "string") {
      if (value.length > 5000) throw new Error("string");
      return value;
    }
    if (typeof value === "number") return isFinite(value) ? value : 0;
    if (typeof value === "boolean" || value === null) return value;
    if (Array.isArray(value)) {
      if (value.length > 2000) throw new Error("array");
      return value.map(function (x) { return sanitizeTree(x, depth + 1); });
    }
    if (value && typeof value === "object") {
      var out = {}, keys = Object.keys(value);
      if (keys.length > 500) throw new Error("keys");
      keys.forEach(function (k) {
        if (BAD_KEYS[k]) return;
        out[k] = sanitizeTree(value[k], depth + 1);
      });
      return out;
    }
    return null;
  }
  function safeParseState(text) {
    if (typeof text !== "string" || text.length > 2 * 1024 * 1024) throw new Error("size");
    var obj = sanitizeTree(JSON.parse(text), 0);
    if (!obj || !obj.meta || typeof obj.meta !== "object") throw new Error("shape");
    if (!Array.isArray(obj.lists) || !obj.lists.length) throw new Error("shape");
    var listsOk = obj.lists.every(function (l) {
      return l && typeof l === "object" && Array.isArray(l.candidates);
    });
    if (!listsOk) throw new Error("shape");
    if (!Array.isArray(obj.pollScenarios) || !obj.pollScenarios.length) throw new Error("shape");
    if (!isFinite(Number(obj.meta.seats))) throw new Error("shape");
    return obj;
  }
  function loadState(text) {
    try { return safeParseState(text); }
    catch (e) { return clone(window.MUNI_DATA); }
  }

  function num(n, d) { return Number(n || 0).toLocaleString("ar-DZ", { maximumFractionDigits: d == null ? 0 : d }); }
  function pct(n, d) { return num(n, d == null ? 1 : d) + "٪"; }
  function listById(id) { return state.lists.find(function (l) { return l.id === id; }); }
  function pollLists() { return POLL_IDS.map(listById).filter(Boolean); }
  /* استبعاد أي قوائم إضافية؛ نسبة كل قائمة محصورة بين 20 و80 ومجموعهما 100 */
  function cleanPollShares(shares) {
    var vals = { wafaa: 50, fln: 50 };
    (shares || []).forEach(function (s) {
      if (POLL_IDS.indexOf(s.list) >= 0) {
        vals[s.list] = Math.min(80, Math.max(20, Number(s.value) || 0));
      }
    });
    var wafaa = vals.wafaa;
    return [
      { list: "wafaa", value: wafaa },
      { list: "fln", value: 100 - wafaa }
    ];
  }
  /* توحيد البيانات المحفوظة قديماً مع التعديلات الحالية */
  function cleanData() {
    if (!state.meta) state.meta = clone(window.MUNI_DATA.meta);
    if (!state.meta.seats || Number(state.meta.seats) === 16) state.meta.seats = 19;
    if (!state.meta.seatNote || state.meta.seatNote.indexOf("مجموع المقاعد الموزعة") < 0) {
      state.meta.seatNote = clone(window.MUNI_DATA.meta).seatNote;
    }
    if (state.lawCards) state.lawCards.forEach(function (c) {
      if (c.n === "06" && c.text.indexOf("مجموع المقاعد الموزعة") < 0) {
        var def = window.MUNI_DATA.lawCards.find(function (x) { return x.n === "06"; });
        if (def) c.text = def.text;
      }
    });
    if (!state.lists || !state.lists.length) state.lists = clone(window.MUNI_DATA.lists);
    state.lists = state.lists.filter(function (l) { return l.id !== "rnd" && l.id !== "citizens"; });
    if (!state.lists.some(function (l) { return l.id === ui.editList; })) ui.editList = "wafaa";
    if (ui.candidateList !== "all" && !state.lists.some(function (l) { return l.id === ui.candidateList; })) ui.candidateList = "all";
    var jobCorrections = {
      "wafaa:3": ["موظف – مجلس القضاء", "رئيس المجلس الشعبي البلدي"],
      "wafaa:4": ["موظف وناشط جمعوي", "موظف – مجلس القضاء"],
      "wafaa:5": ["مهندس مدني – ترقية العقارية", "موظف وناشط جمعوي"],
      "wafaa:6": ["رئيس المجلس الشعبي البلدي", "مهندس مدني – ترقية العقارية"],
      "fln:1": ["مختص في المالية", "أستاذ محامي"],
      "fln:2": ["محامي وعضو مكتب محافظة FLN", "رئيس قسم فحص صناعي"],
      "fln:3": ["رئيس قسم فحص صناعي", "مدير متوسطة"],
      "fln:5": ["مدير متوسطة", "مختص في المالية وعضو مكتب محافظة FLN"],
      "fln:8": ["ماستر هندسة إعلام آلي", "نحال وناشط جمعوي"],
      "fln:9": ["أستاذ التعليم الثانوي", "ماستر هندسة إعلام آلي"],
      "fln:10": ["نحال وناشط جمعوي", "أستاذ التعليم الثانوي"]
    };
    state.lists.forEach(function (l) {
      l.candidates.forEach(function (c) {
        if (c.name === "بكري خضير") { c.name = "بكلي خضير"; c.uncertain = false; }
        var fix = jobCorrections[l.id + ":" + c.n];
        if (fix && c.job === fix[0]) { c.job = fix[1]; c.uncertain = false; }
      });
    });
    if (!state.electionCalc) state.electionCalc = clone(window.MUNI_DATA.electionCalc);
    if (!state.electionCalc.listVotes) state.electionCalc.listVotes = clone(window.MUNI_DATA.electionCalc.listVotes);
    ["registered", "voters", "invalid", "expressed", "finalExpressed"].forEach(function (k) {
      state.electionCalc[k] = Math.max(0, Number(state.electionCalc[k]) || 0);
    });
    POLL_IDS.forEach(function (id) {
      if (state.electionCalc.listVotes[id] == null) state.electionCalc.listVotes[id] = 0;
      state.electionCalc.listVotes[id] = Math.max(0, Number(state.electionCalc.listVotes[id]) || 0);
    });
    var flnList = state.lists.find(function (l) { return l.id === "fln"; });
    if (flnList && flnList.code === "—") flnList.code = "101";
    if (!state.pollScenarios || !state.pollScenarios.length) state.pollScenarios = clone(window.MUNI_DATA.pollScenarios);
    state.pollScenarios.forEach(function (sc) { sc.shares = cleanPollShares(sc.shares); });
    if (!state.pollTrend || !state.pollTrend.length) state.pollTrend = clone(window.MUNI_DATA.pollTrend);
    state.pollTrend.forEach(function (d) {
      POLL_IDS.forEach(function (id) { if (d[id] == null) d[id] = 0; });
    });
    if (!state.committees || !state.committees.length) state.committees = clone(window.MUNI_DATA.committees);
    state.committees.forEach(function (c) {
      var wasTransport = c.name === "لجنة النقل والمواصلات";
      if (wasTransport) c.name = "لجنة الخدمات العامة والمدرسية";
      if (wasTransport || c.focus === "الطرق، النقل العمومي، الإنارة") {
        c.focus = "الطرق، النقل، الإنارة، والمرافق المدرسية";
      }
      delete c.chair;
    });
    state.committees = state.committees.filter(function (c) {
      return c.id !== "c8" && c.name !== "خلية متابعة الانتخابات";
    });
    if (state.programs) state.programs.forEach(function (p) {
      if (p.owner === "لجنة النقل والمواصلات") p.owner = "لجنة الخدمات العامة والمدرسية";
      if (p.owner === "خلية متابعة الانتخابات") p.owner = "لجنة الرقابة والتقييم";
    });
    if (state.tasks) state.tasks.forEach(function (t) {
      if (t.committee === "لجنة النقل والمواصلات") t.committee = "لجنة الخدمات العامة والمدرسية";
      if (t.committee === "خلية متابعة الانتخابات") t.committee = "لجنة الرقابة والتقييم";
    });
  }
  function save() { try { localStorage.setItem(KEY, JSON.stringify(state)); } catch (e) {} }
  function toast(msg) {
    var t = $("#toast");
    t.textContent = msg;
    t.classList.add("show");
    clearTimeout(toast._t);
    toast._t = setTimeout(function () { t.classList.remove("show"); }, 2600);
  }
  function confirmBox(msg, onYes) {
    if (window.confirm(msg)) onYes();
  }

  /* ---------------- الأدمن والزوار ---------------- */
  function isAdmin() { return ui.role === "admin"; }
  function syncRoleUI() {
    document.body.classList.toggle("visitor", !isAdmin());
    var a = $("#admin-btn"), v = $("#visitor-btn");
    if (a) a.classList.toggle("active", isAdmin());
    if (v) v.classList.toggle("active", !isAdmin());
  }
  function setRole(role) {
    ui.role = role === "admin" ? "admin" : "visitor";
    try { sessionStorage.setItem(ROLE_KEY, ui.role); } catch (e) {}
    if (!isAdmin() && ADMIN_PAGES.indexOf(ui.page) >= 0) ui.page = "council";
    syncRoleUI();
    go(ui.page);
  }
  function storeAdminHash(code) {
    try {
      localStorage.setItem(ADMIN_HASH_KEY, hashAdminCode(code));
      localStorage.setItem(ADMIN_READY_KEY, "1");
      localStorage.removeItem(OLD_ADMIN_CODE_KEY);
    } catch (e) {}
  }
  function generateAdminCode() {
    var n = 0;
    try {
      if (window.crypto && window.crypto.getRandomValues) {
        var buf = new Uint32Array(1);
        window.crypto.getRandomValues(buf);
        n = buf[0];
      } else n = Math.floor(Math.random() * 4294967295);
    } catch (e) { n = Math.floor(Math.random() * 4294967295); }
    var code = ("000000" + (n % 1000000)).slice(-6);
    storeAdminHash(code);
    clearLoginFails();
    return code;
  }
  function ensureAdminCode() {
    var hash = "", old = "";
    try {
      hash = localStorage.getItem(ADMIN_HASH_KEY) || "";
      old = localStorage.getItem(OLD_ADMIN_CODE_KEY) || "";
    } catch (e) {}
    if (hash && old) { try { localStorage.removeItem(OLD_ADMIN_CODE_KEY); } catch (e) {} }
    if (hash) return { code: null, fresh: false, migrated: false };
    if (old) {
      storeAdminHash(old);
      return { code: old, fresh: false, migrated: true };
    }
    return { code: generateAdminCode(), fresh: true, migrated: false };
  }
  function verifyAdminCode(entered) {
    var code = String(entered || "").trim();
    if (!/^\d{6}$/.test(code)) return false;
    var stored = "";
    try { stored = localStorage.getItem(ADMIN_HASH_KEY) || ""; } catch (e) {}
    if (!stored) return false;
    var actual = hashAdminCode(code);
    if (actual.length !== stored.length) return false;
    var diff = 0;
    for (var i = 0; i < actual.length; i++) diff |= (actual.charCodeAt(i) ^ stored.charCodeAt(i));
    return diff === 0;
  }
  function getFailCount() {
    var n = 0;
    try { n = parseInt(localStorage.getItem(LOGIN_FAIL_KEY) || "0", 10) || 0; } catch (e) {}
    return n < 0 ? 0 : n;
  }
  function setFailCount(n) { try { localStorage.setItem(LOGIN_FAIL_KEY, String(n)); } catch (e) {} }
  function clearLoginFails() {
    try { localStorage.removeItem(LOGIN_FAIL_KEY); localStorage.removeItem(LOGIN_LOCK_KEY); } catch (e) {}
  }
  function lockUntil() {
    var t = 0;
    try { t = parseInt(localStorage.getItem(LOGIN_LOCK_KEY) || "0", 10) || 0; } catch (e) {}
    if (t && t > Date.now()) return t;
    if (t) { try { localStorage.removeItem(LOGIN_LOCK_KEY); } catch (e) {} }
    return 0;
  }
  function remainingLockSeconds() { var t = lockUntil(); return t ? Math.ceil((t - Date.now()) / 1000) : 0; }
  function registerLoginFailure() {
    var n = getFailCount() + 1;
    setFailCount(n);
    if (n >= 5) {
      try { localStorage.setItem(LOGIN_LOCK_KEY, String(Date.now() + 15 * 60 * 1000)); } catch (e) {}
      setFailCount(0);
      toast("محاولات فاشلة كثيرة؛ القفل 15 دقيقة");
      return;
    }
    toast("الرقم السري غير صحيح (" + (5 - n) + " محاولات متبقية)");
  }
  function showAdminCode(code, kind) {
    var title = kind === "fresh" ? "تم توليد الرقم السري للأدمن" :
      kind === "migrated" ? "تم تحديث حماية الرقم السري" : "الرقم السري للأدمن";
    var note = kind === "migrated" ?
      "رقمك السري السابق ما زال صالحاً؛ نُقل إلى تخزين مشفّر. احفظه في مكان آمن." :
      "احفظ هذا الرقم في مكان آمن؛ يُطلب عند الدخول كأدمن. يمكنك توليد رقم جديد من وضع الأدمن.";
    var back = $("#modal");
    back.innerHTML = '<div class="modal"><h3>' + title + "</h3>" +
      '<p class="disclaimer">' + note + "</p>" +
      '<div class="big-code">' + esc(code) + '</div>' +
      '<div class="modal-foot"><button class="btn primary" data-modal="ok">تم الحفظ</button></div></div>';
    back.hidden = false;
  }
  function askAdminLogin() {
    var sec = remainingLockSeconds();
    if (sec > 0) {
      toast("الدخول مغلق مؤقتاً؛ أعد المحاولة بعد " + Math.ceil(sec / 60) + " دقيقة");
      return;
    }
    openModal("الدخول كأدمن", [
      { key: "code", label: "الرقم السري الخاص بالأدمن (6 أرقام)", type: "password" }
    ], function (d) {
      if (verifyAdminCode(d.code)) {
        clearLoginFails();
        setRole("admin");
        toast("مرحباً بك في وضع الأدمن");
      } else registerLoginFailure();
    });
  }
  function regenerateAdminCode() {
    if (!isAdmin()) { toast("هذا الإجراء للأدمن فقط"); return; }
    confirmBox("توليد رقم سري جديد للأدمن؟ الرقم الحالي سيتوقف عن العمل.", function () {
      var code = generateAdminCode();
      showAdminCode(code, "fresh");
      toast("تم توليد رقم سري جديد");
    });
  }

  /* ---------------- electoral engine ---------------- */
  /* توزيع المقاعد وفق المواد 171–173: عتبة 5٪، حاصل الانتخاب، الباقي الأقوى */
  function allocate(rawVotes, seats, threshold) {
    var total = 0, ids = Object.keys(rawVotes);
    ids.forEach(function (id) { total += Number(rawVotes[id] || 0); });
    var eligible = ids.filter(function (id) {
      return threshold === 0 || (total > 0 && (Number(rawVotes[id]) / total) * 100 >= threshold - 1e-9);
    });
    var allBelow = eligible.length === 0;
    if (allBelow) eligible = ids.slice();
    var effectiveTotal = eligible.reduce(function (a, id) { return a + Number(rawVotes[id]); }, 0);
    var quotient = seats > 0 ? effectiveTotal / seats : 0;

    var rows = eligible.map(function (id, i) {
      var v = Number(rawVotes[id] || 0);
      var base = quotient > 0 ? Math.floor(v / quotient) : 0;
      return { id: id, votes: v, base: base, remainder: v - base * quotient, extra: 0, index: i };
    });
    var used = rows.reduce(function (a, r) { return a + r.base; }, 0);
    var left = Math.max(0, seats - used);
    var ordered = rows.slice().sort(function (a, b) {
      if (Math.abs(b.remainder - a.remainder) > 1e-9) return b.remainder - a.remainder;
      return a.index - b.index; // تعادل: ترتيب القائمة (في الواقع يُحتسب متوسط العمر)
    });
    for (var i = 0; i < left; i++) { if (ordered[i % ordered.length]) ordered[i % ordered.length].extra += 1; }
    rows.forEach(function (r) { r.seats = r.base + r.extra; r.share = total ? r.votes / total * 100 : 0; });

    var excluded = ids.filter(function (id) { return eligible.indexOf(id) === -1; })
      .map(function (id) { return { id: id, votes: Number(rawVotes[id] || 0), share: total ? Number(rawVotes[id]) / total * 100 : 0 }; });

    return {
      total: total, effectiveTotal: effectiveTotal, quotient: quotient, rows: rows, excluded: excluded,
      allBelow: allBelow, threshold: threshold, seats: seats,
      allocated: rows.reduce(function (a, r) { return a + r.seats; }, 0)
    };
  }

  /* تحويل النسب إلى أصوات تقديرية (10,000 صوت معياري) ثم توزيع المقاعد */
  function votesFromShares(shares) {
    var raw = {};
    var sum = shares.reduce(function (a, s) { return a + Math.max(0, Number(s.value) || 0); }, 0) || 1;
    shares.forEach(function (s) { raw[s.list] = Math.round(Math.max(0, Number(s.value) || 0) / sum * 10000); });
    return raw;
  }

  /* ضبط النسب مجموعها 100 بالباقي الأقوى */
  function normalizeShares(shares) {
    var vals = shares.map(function (s) { return Math.max(0, Number(s.value) || 0); });
    var sum = vals.reduce(function (a, b) { return a + b; }, 0) || 1;
    var scaled = vals.map(function (v) { return v / sum * 100; });
    var floors = scaled.map(Math.floor);
    var left = 100 - floors.reduce(function (a, b) { return a + b; }, 0);
    var order = scaled.map(function (v, i) { return { i: i, r: v - floors[i] }; })
      .sort(function (a, b) { return b.r - a.r; });
    for (var k = 0; k < left; k++) floors[order[k % order.length].i] += 1;
    return shares.map(function (s, i) { return { list: s.list, value: floors[i] }; });
  }

  /* ---------------- حاسبة نتائج الاقتراع ---------------- */
  function calcValues() {
    var c = state.electionCalc || window.MUNI_DATA.electionCalc;
    var registered = Math.max(0, Number(c.registered) || 0);
    var voters = Math.max(0, Number(c.voters) || 0);
    var invalid = Math.max(0, Number(c.invalid) || 0);
    var expressedManual = Math.max(0, Number(c.expressed) || 0);
    var finalManual = Math.max(0, Number(c.finalExpressed) || 0);
    var computedExpressed = Math.max(0, voters - invalid);
    var expressed = expressedManual > 0 ? expressedManual : computedExpressed;
    var finalExpressed = finalManual > 0 ? finalManual : expressed;
    var lv = c.listVotes || {};
    var votes = {
      wafaa: Math.max(0, Number(lv.wafaa) || 0),
      fln: Math.max(0, Number(lv.fln) || 0)
    };
    var listSum = votes.wafaa + votes.fln;
    var turnout = registered ? voters / registered * 100 : 0;
    var invalidRate = voters ? invalid / voters * 100 : 0;
    var validityRate = voters ? expressed / voters * 100 : 0;
    var diff = finalExpressed - listSum;
    var res = listSum > 0 ? allocate(votes, Number(state.meta.seats), Number(state.meta.threshold)) : null;
    var shares = listSum > 0 ? {
      wafaa: votes.wafaa / listSum * 100,
      fln: votes.fln / listSum * 100
    } : { wafaa: 0, fln: 0 };
    return {
      registered: registered, voters: voters, invalid: invalid,
      expressedManual: expressedManual, finalManual: finalManual,
      computedExpressed: computedExpressed, expressed: expressed,
      finalExpressed: finalExpressed, votes: votes, listSum: listSum,
      turnout: turnout, invalidRate: invalidRate, validityRate: validityRate,
      diff: diff, res: res, shares: shares
    };
  }

  /* ---------------- SVG charts ---------------- */
  function donutSVG(items, centerTop, centerBottom) {
    var C = 2 * Math.PI * 70;
    var total = items.reduce(function (a, i) { return a + Math.max(0, i.value); }, 0) || 1;
    var acc = 0;
    var parts = items.map(function (it) {
      var frac = Math.max(0, it.value) / total;
      var len = frac * C;
      var dash = Math.max(0, len - 1.5);
      var s = '<circle cx="105" cy="105" r="70" fill="none" stroke="' + esc(it.color) +
        '" stroke-width="26" stroke-dasharray="' + dash.toFixed(2) + ' ' + (C - dash).toFixed(2) +
        '" stroke-dashoffset="' + (-acc).toFixed(2) + '" transform="rotate(-90 105 105)"><title>' +
        esc(it.label) + " " + num(it.value) + "</title></circle>";
      acc += len;
      return s;
    }).join("");
    return '<svg viewBox="0 0 210 210" width="210" height="210" role="img" aria-label="رسم بياني">' +
      '<circle cx="105" cy="105" r="70" fill="none" stroke="var(--line-soft)" stroke-width="26"></circle>' +
      parts + "</svg>" +
      '<div class="donut-center"><b>' + esc(centerTop) + "</b><span>" + esc(centerBottom) + "</span></div>";
  }

  function trendSVG() {
    var W = 660, H = 230, padX = 46, padY = 24;
    var data = state.pollTrend;
    var max = 60, min = 0;
    var x = function (i) { return padX + i * ((W - padX - 16) / Math.max(1, data.length - 1)); };
    var y = function (v) { return H - padY - (v - min) / (max - min) * (H - padY * 2); };
    var grid = "";
    [0, 15, 30, 45, 60].forEach(function (v) {
      grid += '<line x1="' + padX + '" y1="' + y(v) + '" x2="' + (W - 12) + '" y2="' + y(v) +
        '" stroke="var(--line-soft)" stroke-width="1"></line>' +
        '<text x="' + (padX - 8) + '" y="' + (y(v) + 4) + '" fill="var(--muted-2)" font-size="10" text-anchor="end">' + v + "</text>";
    });
    var lines = "";
    pollLists().forEach(function (l) {
      var pts = data.map(function (d, i) { return x(i) + "," + y(d[l.id] || 0); }).join(" ");
      lines += '<polyline points="' + pts + '" fill="none" stroke="' + esc(l.color) +
        '" stroke-width="2.6" stroke-linejoin="round" stroke-linecap="round"></polyline>';
      data.forEach(function (d, i) {
        lines += '<circle cx="' + x(i) + '" cy="' + y(d[l.id] || 0) + '" r="3.4" fill="' + esc(l.color) + '"></circle>';
      });
    });
    var labels = data.map(function (d, i) {
      return '<text x="' + x(i) + '" y="' + (H - 5) + '" fill="var(--muted)" font-size="10" text-anchor="middle">' + esc(d.week) + "</text>";
    }).join("");
    return '<svg viewBox="0 0 ' + W + ' ' + H + '" width="100%" role="img" aria-label="اتجاه التوقعات">' + grid + lines + labels + "</svg>";
  }

  /* ---------------- pages ---------------- */
  function renderDashboard() {
    var s = state.meta;
    var totalBudget = state.programs.reduce(function (a, p) { return a + Number(p.budget || 0); }, 0);
    var avgProg = state.programs.length ? Math.round(state.programs.reduce(function (a, p) { return a + Number(p.progress || 0); }, 0) / state.programs.length) : 0;
    var done = state.tasks.filter(function (t) { return t.status === "منجزة"; }).length;
    var candidates = state.lists.reduce(function (a, l) { return a + l.candidates.length; }, 0);
    var today = new Date();
    var election = new Date(s.electionDate + "T00:00:00");
    var diff = Math.round((election - new Date(today.getFullYear(), today.getMonth(), today.getDate())) / 86400000);
    var cd = diff > 0 ? String(diff) : diff === 0 ? "0" : String(Math.abs(diff));
    var cdLabel = diff > 0 ? "يوم متبقي على الاقتراع" : diff === 0 ? "اليوم يوم الاقتراع" : "يوم انقضى على الاقتراع";

    $("#page-dashboard").innerHTML =
      '<div class="hero"><div class="hero-inner">' +
        '<div class="hero-copy">' +
          '<span class="hero-kicker"><span class="dot"></span> الاستحقاق المحلي 2026 · ' + esc(s.wilaya) + "</span>" +
          "<h1>" + esc(s.commune) + ' <span>بين الانتخابات والتنمية</span></h1>' +
          "<p>منصة إدارية تفاعلية لتتبع البرامج التنموية، أعمال اللجان، تشكيل المجلس المنتخب، ومحاكاة نتائج الاقتراع وفق القانون العضوي المعدّل لسنة 2026.</p>" +
          '<div class="hero-actions">' +
            '<button class="btn primary" data-go="council">محاكاة تشكيل المجلس ←</button>' +
            '<button class="btn" data-go="programs">استعراض البرامج</button>' +
            '<button class="btn gold" data-go="law">الإطار القانوني</button>' +
          "</div>" +
        "</div>" +
        '<div class="countdown"><div class="label">العدّ التنازلي</div><div class="big">' + cd +
          '</div><div class="unit">' + cdLabel + '</div><div class="date">الاقتراع: 28 نوفمبر 2026</div></div>' +
      "</div></div>" +

      '<div class="grid g4">' +
        kpi("🗳️", s.seats, "مقعداً في المجلس", "العهدة 2026 – 2031") +
        kpi("👥", num(candidates), "مترشحاً في القوائم", num(state.lists.length) + " قوائم مُدارة") +
        kpi("🏗️", num(state.programs.length), "برنامجاً تنموياً", "بميزانية " + num(totalBudget) + " مليون دج") +
        kpi("✅", done + " / " + state.tasks.length, "مهمة منجزة", "تحديث مباشر") +
      "</div>" +

      '<div class="section-title">قراءة سريعة للحالة</div>' +
      '<div class="grid g-side">' +
        '<div class="card"><div class="card-head"><div class="card-icon">📊</div><h3>مؤشرات الأداء</h3><span class="spacer"></span>' +
          '<span class="chip ok">مُحدّث</span></div>' +
          ind("متوسط نسبة إنجاز البرامج", avgProg) +
          ind("نسبة المهام المنجزة", state.tasks.length ? Math.round(done / state.tasks.length * 100) : 0) +
          ind("الالتزام المالي المُخطط", Math.min(100, Math.round(totalBudget / 1500 * 100))) +
          '<p class="disclaimer">المؤشرات تقديرية وتُحسب من البيانات المُدارة داخل التطبيق، ولا تمثل تقارير رسمية للبلدية.</p>' +
        "</div>" +
        '<div class="card"><div class="card-head"><div class="card-icon">🗓️</div><h3>محطات العملية الانتخابية</h3></div>' +
          '<div class="timeline">' + state.lawSteps.slice(0, 4).map(function (st) {
            return '<div class="tl-item"><div class="tl-day">' + esc(st.day) + '</div><div class="tl-title">' + esc(st.title) + "</div><div class=\"tl-desc\">" + esc(st.desc) + "</div></div>";
          }).join("") + "</div>" +
          '<button class="btn sm" data-go="law">كل المحطات</button>' +
        "</div>" +
      "</div>" +

      '<div class="section-title">القوائم المُدارة</div>' +
      '<div class="grid g2">' + state.lists.slice(0, 4).map(function (l) {
        var items = [{ label: "مقاعد متوقعة", value: 1, color: l.color }];
        return '<div class="card"><div class="card-head"><span class="list-dot" style="background:' + esc(l.color) + '"></span>' +
          '<h3>' + esc(l.name) + '</h3><span class="spacer"></span><span class="chip">' + esc(l.kind) + "</span></div>" +
          '<p style="color:var(--muted);font-size:12.5px;margin:0 0 10px">' + esc(l.slogan) + "</p>" +
          '<div class="prog-meta"><span>' + num(l.candidates.length) + " مترشحاً</span><span>" + esc(l.code) + "</span></div>" +
          '<div class="progress"><i style="width:' + Math.min(100, l.candidates.length / 26 * 100) + "%;background:" + esc(l.color) + '"></i></div>' +
          "</div>";
      }).join("") + "</div>" +

      noteBox("info", "تنويه مهم: جميع التوقعات والاستطلاعات والنتائج المعروضة نماذج توضيحية لأغراض التدريب والتخطيط، وليست نتائج رسمية أو استطلاعات منشورة. لا يُعتد بها إلا بإعلان السلطة الوطنية المستقلة للانتخابات.");
  }

  function kpi(ico, value, label, delta) {
    return '<div class="card"><div class="kpi"><div class="card-icon">' + ico + '</div><div>' +
      '<div class="value">' + esc(value) + '</div><div class="label">' + esc(label) + '</div>' +
      '<div class="delta">' + esc(delta) + "</div></div></div></div>";
  }
  function ind(label, value) {
    return '<div style="margin-bottom:14px"><div class="bar-top" style="display:flex;justify-content:space-between;font-size:12.5px">' +
      "<span>" + esc(label) + '</span><b class="mono">' + value + "٪</b></div>" +
      '<div class="progress"><i style="width:' + Math.max(0, Math.min(100, value)) + '%"></i></div></div>';
  }
  function noteBox(kind, text) {
    return '<div class="note ' + (kind === "info" ? "info" : "") + '"><span class="n-ico">' +
      (kind === "info" ? "ⓘ" : "⚠") + "</span><span>" + esc(text) + "</span></div>";
  }

  function renderPrograms() {
    var sectors = ["الكل"];
    state.programs.forEach(function (p) { if (sectors.indexOf(p.sector) === -1) sectors.push(p.sector); });
    var list = state.programs.filter(function (p) {
      return (ui.programSector === "الكل" || p.sector === ui.programSector) &&
        (!ui.programQuery || (p.title + " " + p.desc + " " + p.sector).indexOf(ui.programQuery) >= 0);
    });
    var total = state.programs.reduce(function (a, p) { return a + Number(p.budget || 0); }, 0);

    $("#page-programs").innerHTML =
      '<div class="page-head"><h2 class="page-title"><span class="bar"></span>البرامج التنموية</h2>' +
        '<p class="page-desc">محفظة مشاريع البلدية للعهدة 2026–2031: الأولويات، الميزانية التقديرية، نسبة الإنجاز، ومؤشرات الأداء.</p></div>' +
      '<div class="grid g4" style="margin-bottom:18px">' +
        kpi("💰", num(total), "مليون دج ميزانية مخططة", "مجموع البرامج") +
        kpi("📈", state.programs.filter(function (p) { return p.status === "جارٍ"; }).length, "مشروع جارٍ", "تنفيذ مباشر") +
        kpi("📅", state.programs.filter(function (p) { return p.status === "مجدول"; }).length, "مشروع مجدول", "مراحل قادمة") +
        kpi("🎯", state.programs.length, "قطاعاً تنموياً", "تغطية شاملة") +
      "</div>" +
      '<div class="toolbar">' +
        '<input class="input search" id="program-search" placeholder="ابحث في البرامج..." value="' + esc(ui.programQuery) + '">' +
        '<button class="btn sm primary admin-only" data-action="add-program">+ برنامج جديد</button>' +
      "</div>" +
      '<div class="toolbar">' + sectors.map(function (s) {
        return '<button class="chip click ' + (ui.programSector === s ? "active" : "") + '" data-sector="' + esc(s) + '">' + esc(s) + "</button>";
      }).join("") + "</div>" +
      (list.length ? '<div class="grid g3">' + list.map(function (p) {
        return '<div class="card program"><div class="sector-line"><span class="chip info">' + esc(p.sector) + "</span>" +
          statusChip(p.status) + "</div><h3>" + esc(p.title) + "</h3><p>" + esc(p.desc) + "</p>" +
          '<div class="facts"><span class="fact">الميزانية <b>' + num(p.budget) + " م دج</b></span>" +
          '<span class="fact">المدة <b>' + esc(p.period) + "</b></span></div>" +
          '<div class="facts"><span class="fact">المؤشر <b>' + esc(p.kpi) + "</b></span></div>" +
          '<div class="prog-meta"><span>الإنجاز</span><b class="mono">' + num(p.progress) + "٪</b></div>" +
          '<div class="progress ' + (p.progress < 25 ? "red" : p.progress < 50 ? "gold" : "") + '"><i style="width:' + Math.max(0, Math.min(100, p.progress)) + '%"></i></div>' +
          '<div class="prog-meta"><span>' + esc(p.owner) + '</span><span>' + esc(p.id.toUpperCase()) + "</span></div>" +
          '<div class="inline-actions" style="margin-top:12px">' +
            '<button class="btn sm" data-action="progress-minus" data-id="' + esc(p.id) + '">−</button>' +
            '<button class="btn sm" data-action="progress-plus" data-id="' + esc(p.id) + '">+</button>' +
            '<button class="btn sm danger admin-only" data-action="delete-program" data-id="' + esc(p.id) + '">حذف</button>' +
          "</div></div>";
      }).join("") + "</div>" : '<div class="card empty">لا توجد برامج مطابقة للبحث.</div>');
  }
  function statusChip(s) {
    var c = s === "منجزة" ? "ok" : s === "متأخرة" ? "bad" : s === "جارية" ? "info" : "warn";
    return '<span class="chip ' + c + '">' + esc(s) + "</span>";
  }

  function renderCommittees() {
    var tasks = state.tasks.filter(function (t) { return ui.taskFilter === "الكل" || t.status === ui.taskFilter; });
    $("#page-committees").innerHTML =
      '<div class="page-head"><h2 class="page-title"><span class="bar"></span>اللجان والمهام</h2>' +
        '<p class="page-desc">اللجان الدائمة المقترح تشكيلها بعد تنصيب المجلس، مع توزيع المهام ومتابعة حالة الإنجاز.</p></div>' +
      '<div class="section-title">اللجان الدائمة</div>' +
      '<div class="grid g4">' + state.committees.map(function (c) {
        return '<div class="card committee" style="border-right-color:' + esc(c.color) + '">' +
          '<div class="card-head"><div class="card-icon" style="color:' + esc(c.color) + '">◈</div>' +
            '<h3>' + esc(c.name) + "</h3></div>" +
          '<div class="focus">' + esc(c.focus) + "</div>" +
          '<div class="prog-meta" style="margin-top:10px"><span>الأعضاء</span><b>' + num(c.members) + "</b></div>" +
          "</div>";
      }).join("") + "</div>" +

      '<div class="section-title">لوحة المهام</div>' +
      '<div class="toolbar">' + ["الكل", "جارية", "مجدولة", "منجزة", "متأخرة"].map(function (f) {
        return '<button class="chip click ' + (ui.taskFilter === f ? "active" : "") + '" data-task-filter="' + f + '">' + f + "</button>";
      }).join("") +
      '<span class="spacer" style="flex:1"></span><button class="btn sm primary admin-only" data-action="add-task">+ مهمة</button></div>' +
      '<div class="card flat">' + (tasks.length ? tasks.map(function (t) {
        var done = t.status === "منجزة";
        return '<div class="task ' + (done ? "done" : "") + '">' +
          '<input type="checkbox" ' + (done ? "checked" : "") + ' data-action="toggle-task" data-id="' + esc(t.id) + '" aria-label="تبديل الحالة">' +
          '<div style="flex:1"><div class="t-title">' + esc(t.title) + "</div>" +
          '<div class="t-meta"><span>' + esc(t.committee) + "</span>" +
            '<span class="chip ' + (t.priority === "عالية" ? "bad" : t.priority === "متوسطة" ? "warn" : "") + '">' + esc(t.priority) + "</span>" +
            statusChip(t.status) + "<span class=\"mono\">" + esc(t.due) + "</span></div></div>" +
          '<button class="btn sm danger admin-only" data-action="delete-task" data-id="' + esc(t.id) + '">حذف</button>' +
          "</div>";
      }).join("") : '<div class="empty">لا توجد مهام بهذه الحالة.</div>') + "</div>";
  }

  function renderVision() {
    $("#page-vision").innerHTML =
      '<div class="page-head"><h2 class="page-title"><span class="bar"></span>الأفاق والتحديات</h2>' +
        '<p class="page-desc">خارطة طريق خمسية، تحليل SWOT، وأبرز التحديات التي تواجه التنمية المحلية ببلدية العطف.</p></div>' +
      '<div class="section-title">الأفاق الاستراتيجية 2026 – 2031</div>' +
      '<div class="grid g3">' + state.horizons.map(function (h, i) {
        return '<div class="card horizon" style="border-top-color:' + ["#1f9d76", "#4f8ee0", "#d9a441"][i] + '">' +
          '<div class="period">' + esc(h.period) + "</div><h3>" + esc(h.title) + "</h3><ul>" +
          h.items.map(function (x) { return "<li>" + esc(x) + "</li>"; }).join("") + "</ul></div>";
      }).join("") + "</div>" +

      '<div class="section-title">تحليل SWOT</div>' +
      '<div class="swot-grid">' +
        swot("s", "نقاط القوة", "💪", state.swot.forces) +
        swot("w", "نقاط الضعف", "⚠️", state.swot.faiblesses) +
        swot("o", "الفرص", "🚀", state.swot.opportunites) +
        swot("t", "التهديدات", "🌪️", state.swot.menaces) +
      "</div>" +

      '<div class="section-title">التحديات وإجراءات التكفل</div>' +
      '<div class="grid g2">' + state.challenges.map(function (c) {
        var cls = c.level === "حرجة" ? "hot" : c.level === "عالية" ? "high" : "mid";
        return '<div class="card challenge"><span class="lv ' + cls + '">' + esc(c.level) + "</span>" +
          "<div><h4>" + esc(c.title) + '</h4><p>' + esc(c.effect) + '</p><div class="action">▸ ' + esc(c.action) + "</div></div></div>";
      }).join("") + "</div>";
  }
  function swot(c, title, ico, items) {
    return '<div class="swot-box ' + c + '"><h4>' + ico + " " + esc(title) + "</h4><ul>" +
      items.map(function (x) { return "<li>" + esc(x) + "</li>"; }).join("") + "</ul></div>";
  }

  function renderCouncil() {
    var shares = cleanPollShares(ui.pollShares || state.pollScenarios[0].shares);
    var res = allocate(votesFromShares(shares), Number(state.meta.seats), Number(state.meta.threshold));
    var byId = {}; res.rows.forEach(function (r) { byId[r.id] = r; });
    var winner = res.rows.slice().sort(function (a, b) { return b.seats - a.seats; })[0];
    var winnerList = winner ? listById(winner.id) : null;

    $("#page-council").innerHTML =
      '<div class="page-head"><h2 class="page-title"><span class="bar"></span>المجلس المحتمل تشكيله</h2>' +
        '<p class="page-desc">محاكاة قانونية لتوزيع ' + num(state.meta.seats) + ' مقعداً وفق نظام القائمة المفتوحة، عتبة ' +
        num(state.meta.threshold) + "٪، وقاعدة الباقي الأقوى. يقتصر التحكم على القائمتين الواردتين في الوثائق (الوفاء و FLN)؛ غيّر النسب أدناه لاستعراض سيناريوهات مختلفة.</p></div>" +
      noteBox("info", "المجلس المُعرض تقديري: اختيار الأعضاء يتم افتراضياً حسب ترتيب أسماء القائمة، لأن الأصوات التفضيلية الفعلية لا تتوفر قبل الاقتراع. التوزيع النهائي يخضع للنتائج المعلنة من السلطة المستقلة.") +

      '<div class="grid g-side">' +
        '<div class="card"><div class="card-head"><div class="card-icon">🎚️</div><h3>تحكم في السيناريو</h3></div>' +
          '<div class="toolbar">' + state.pollScenarios.map(function (sc) {
            return '<button class="chip click ' + (ui.pollScenario === sc.id ? "active" : "") + '" data-scenario="' + esc(sc.id) + '">' + esc(sc.name) + "</button>";
          }).join("") + "</div>" +
          shares.map(function (s) {
            var l = listById(s.list);
            return '<div class="slider-row"><div class="s-top"><span><i class="swatch" style="background:' + esc(l.color) + '"></i>' +
              esc(l.short) + '</span><b class="mono">' + s.value + "٪</b></div>" +
              '<input type="range" min="20" max="80" value="' + s.value + '" data-share="' + esc(s.list) + '"></div>';
          }).join("") +
          '<div class="prog-meta" style="margin-top:10px"><span>عدد الأصوات المعياري</span><b class="mono">' + num(res.total) + "</b></div>" +
          '<div class="prog-meta"><span>الحد الأقصى لكل قائمة</span><b class="mono">80٪ (الأدنى 20٪)</b></div>' +
        "</div>" +
        '<div class="card"><div class="card-head"><div class="card-icon">🧮</div><h3>نتيجة توزيع المقاعد</h3></div>' +
          '<div class="chart-box"><div class="donut-wrap">' +
            donutSVG(res.rows.filter(function (r) { return r.seats > 0; }).map(function (r) {
              var l = listById(r.id); return { label: l.short, value: r.seats, color: l.color };
            }), String(res.allocated), "مقعداً موزّعة") + "</div>" +
            '<div class="legend">' + res.rows.map(function (r) {
              var l = listById(r.id);
              return '<div class="legend-row"><span class="sw" style="background:' + esc(l.color) + '"></span>' +
                '<span class="nm">' + esc(l.short) + '</span><b class="mono">' + r.seats + "</b></div>";
            }).join("") + res.excluded.map(function (r) {
              return '<div class="legend-row" style="opacity:.45"><span class="sw" style="background:var(--muted-2)"></span>' +
                '<span class="nm">' + esc(listById(r.id).short) + ' (تحت العتبة)</span><b>0</b></div>';
            }).join("") + "</div></div>" +
          '<div style="margin-top:16px">' + res.rows.map(function (r) {
            var l = listById(r.id);
            return '<div class="result-line"><span class="list-dot" style="background:' + esc(l.color) + '"></span>' +
              '<span class="nm">' + esc(l.short) + '</span><span class="chip">' + pct(r.share) + "</span>" +
              '<span class="seats" style="color:' + esc(l.color) + '">' + r.seats + "</span></div>";
          }).join("") + "</div>" +
        "</div>" +
      "</div>" +

      '<div class="section-title">خطوات الحساب القانوني</div>' +
      '<div class="grid g3">' +
        calcCard("1", "الأصوات المعبّر عنها", num(res.total), "المجموع المعياري للأصوات الصحيحة") +
        calcCard("2", (res.allBelow ? "جميع القوائم (لا قائمة بلغت العتبة)" : "الأصوات المعتمدة بعد العتبة"), num(res.effectiveTotal), "استُبعدت الأصوات تحت " + num(state.meta.threshold) + "٪") +
        calcCard("3", "حاصل الانتخاب (Quotient)", num(res.quotient, 2), "الأصوات المعتمدة ÷ " + num(state.meta.seats) + " مقعداً") +
      "</div>" +
      '<div class="card" style="margin-top:16px"><div class="table-wrap"><table class="calc-table"><thead><tr>' +
        "<th>القائمة</th><th>الأصوات</th><th>النسبة</th><th>مقاعد صحيحة</th><th>الباقي</th><th>مقاعد إضافية</th><th>الإجمالي</th>" +
        "</tr></thead><tbody>" + res.rows.map(function (r) {
          var l = listById(r.id);
          return "<tr><td><span class=\"list-dot\" style=\"background:" + esc(l.color) + "\"></span>" + esc(l.short) + "</td>" +
            "<td class=\"mono\">" + num(r.votes) + "</td><td class=\"mono\">" + pct(r.share) + "</td>" +
            "<td class=\"mono\">" + r.base + '</td><td class="mono">' + num(r.remainder, 1) + "</td>" +
            "<td class=\"mono\">+" + r.extra + '</td><td class="mono"><b>' + r.seats + "</b></td></tr>";
        }).join("") + "</tbody></table></div></div>" +

      '<div class="section-title">التشكيلة المتوقعة للأعضاء</div>' +
      '<div class="grid g2">' + res.rows.filter(function (r) { return r.seats > 0; }).sort(function (a, b) { return b.seats - a.seats; }).map(function (r) {
        var l = listById(r.id);
        return '<div class="card"><div class="card-head"><span class="list-dot" style="background:' + esc(l.color) + '"></span>' +
          '<h3>' + esc(l.short) + '</h3><span class="spacer"></span><span class="chip ok">' + r.seats + " مقعداً</span></div>" +
          '<div class="council-list">' + l.candidates.slice(0, r.seats).map(function (c, i) {
            return '<div class="council-seat"><span class="rank">' + (i + 1) + '</span><span class="who">' + esc(c.name) +
              '<span class="job">' + esc(c.job) + "</span></span></div>";
          }).join("") + "</div></div>";
      }).join("") + "</div>" +

      (winnerList ? '<div class="note" style="margin-top:18px"><span class="n-ico">★</span><span>أكبر قائمة من حيث المقاعد: <b>' +
        esc(winnerList.name) + "</b> بـ " + winner.seats + " مقعداً. رئيس المجلس يُنتخب من بين الأعضاء وفق قانون البلدية 11-10 المعدّل، وليس تلقائياً بحكم عدد المقاعد.</span></div>" : "");
  }
  function calcCard(n, title, val, sub) {
    return '<div class="card"><span class="chip">' + esc(n) + "</span><div class=\"kpi\" style=\"margin-top:10px\"><div>" +
      '<div class="label">' + esc(title) + '</div><div class="value" style="font-size:24px" class="mono">' + esc(val) +
      '</div><div class="delta">' + esc(sub) + "</div></div></div></div>";
  }

  function renderPolls() {
    var shares = cleanPollShares(ui.pollShares || state.pollScenarios[0].shares);
    var sc = state.pollScenarios.find(function (x) { return x.id === ui.pollScenario; }) || state.pollScenarios[0];
    var res = allocate(votesFromShares(shares), Number(state.meta.seats), Number(state.meta.threshold));
    $("#page-polls").innerHTML =
      '<div class="page-head"><h2 class="page-title"><span class="bar"></span>استطلاع الآراء والنتائج المتوقعة</h2>' +
        '<p class="page-desc">نماذج استطلاع توضيحية ونسبة الإقبال المتوقعة، مع تحليل أثر العتبة وقاعدة الباقي الأقوى على المقاعد.</p></div>' +
      noteBox("", "تنويه: الأرقام أدناه مساحة عمل تقديرية للتخطيط والتدريب، وليست استطلاعاً ميدانياً منشوراً ولا نتيجة رسمية. يُمنع اعتمادها كتنبؤ الانتخابي.") +
      '<div class="grid g4" style="margin-bottom:18px">' +
        kpi("📊", num(sc.sample), "حالة عيّنة تقديرية", "هامش ±" + num(sc.margin) + "٪") +
        kpi("🗳️", num(sc.turnout) + "٪", "الإقبال المتوقع", "ناخبون مسجلون") +
        kpi("🏛️", res.allocated + " / " + state.meta.seats, "مقعداً بعد التوزيع", "قاعدة الباقي الأقوى") +
        kpi("🚫", num(res.excluded.length), "قائمة تحت العتبة", "عتبة " + num(state.meta.threshold) + "٪") +
      "</div>" +
      '<div class="grid g-side">' +
        '<div class="card"><div class="card-head"><div class="card-icon">📈</div><h3>اتجاه التوقعات خلال الحملة</h3></div>' +
          trendSVG() +
          '<div class="toolbar" style="margin-top:10px">' + pollLists().map(function (l) {
            return '<span class="chip"><i class="swatch" style="background:' + esc(l.color) + '"></i>' + esc(l.short) + "</span>";
          }).join("") + "</div>" +
        "</div>" +
        '<div class="card"><div class="card-head"><div class="card-icon">🥧</div><h3>توزيع الأصوات</h3></div>' +
          '<div class="chart-box"><div class="donut-wrap">' +
            donutSVG(shares.map(function (s) { var l = listById(s.list); return { label: l.short, value: s.value, color: l.color }; }),
              pct(shares[0].value, 0), "للقائمة الأولى") + "</div>" +
            '<div class="legend">' + shares.map(function (s) {
              var l = listById(s.list);
              return '<div class="legend-row"><span class="sw" style="background:' + esc(l.color) + '"></span>' +
                '<span class="nm">' + esc(l.short) + '</span><b class="mono">' + s.value + "٪</b></div>";
            }).join("") + "</div></div>" +
          '<div style="margin-top:18px">' + shares.map(function (s) {
            var l = listById(s.list);
            return '<div class="bar-row"><div class="bar-top"><span>' + esc(l.short) + '</span><b class="mono">' + s.value + "٪</b></div>" +
              '<div class="bar-track"><i style="width:' + s.value + "%;background:" + esc(l.color) + '"></i></div></div>';
          }).join("") + "</div>" +
        "</div>" +
      "</div>" +
      '<div class="section-title">مقارنة السيناريوهات</div>' +
      '<div class="grid g3">' + state.pollScenarios.map(function (s0) {
        var r = allocate(votesFromShares(cleanPollShares(s0.shares)), Number(state.meta.seats), Number(state.meta.threshold));
        var top = r.rows.slice().sort(function (a, b) { return b.seats - a.seats; })[0];
        return '<div class="card"><div class="card-head"><h3>' + esc(s0.name) + '</h3><span class="spacer"></span>' +
          '<span class="chip info">±' + num(s0.margin) + "٪</span></div>" +
          '<p style="color:var(--muted);font-size:12.5px">' + esc(s0.desc) + "</p>" +
          r.rows.map(function (r0) {
            var l = listById(r0.id);
            return '<div class="result-line"><span class="list-dot" style="background:' + esc(l.color) + '"></span>' +
              '<span class="nm">' + esc(l.short) + '</span><span class="chip">' + pct(r0.share, 0) + "</span>" +
              '<b class="mono">' + r0.seats + "</b></div>";
          }).join("") +
          '<div class="disclaimer">الإقبال: ' + num(s0.turnout) + "٪ · العيّنة: " + num(s0.sample) +
          (top ? " · الأكبر: " + esc(listById(top.id).short) : "") + "</div></div>";
      }).join("") + "</div>";
  }

  function calcField(key, label, value, hint) {
    return '<div class="field"><label>' + esc(label) + '</label>' +
      '<input class="input" type="number" min="0" step="1" data-calc="' + key + '" value="' + esc(value) + '">' +
      (hint ? '<div class="disclaimer" style="margin-top:5px">' + esc(hint) + "</div>" : "") + "</div>";
  }

  function renderCalculator() {
    var v = calcValues();
    var seatCount = Number(state.meta.seats);
    var matchChip = v.diff === 0 ? '<span class="chip ok">مطابق</span>' :
      v.diff > 0 ? '<span class="chip warn">فرق +' + num(v.diff) + " صوتاً</span>" :
      '<span class="chip bad">زيادة ' + num(Math.abs(v.diff)) + " صوتاً</span>";
    var balance = v.voters - v.expressed - v.invalid;
    var balanceChip = balance === 0 ? '<span class="chip ok">متسق</span>' :
      '<span class="chip warn">فرق ' + num(Math.abs(balance)) + " صوتاً</span>";
    var donutItems = v.res ? v.res.rows.filter(function (r) { return r.seats > 0; }).map(function (r) {
      var l = listById(r.id); return { label: l.short, value: r.seats, color: l.color };
    }) : [];

    $("#page-calc").innerHTML =
      '<div class="page-head"><h2 class="page-title"><span class="bar"></span>حاسبة الانتخابات المحلية</h2>' +
        '<p class="page-desc">إدخال أرقام الاقتراع يدوياً واشتقاق نسبة المشاركة، الأصوات الملغاة، الأصوات المعبر عنها، وتوزيع ' +
        num(seatCount) + ' مقعداً بين قائمتي الوفاء و FLN وفق العتبة وقاعدة الباقي الأقوى.</p></div>' +
      noteBox("info", "الأرقام تُدخل من محاضر الاقتراع الرسمية. هذه الحاسبة أداة تحقق داخلية داخل التطبيق، ولا تُعد بديلاً عن إعلان السلطة الوطنية المستقلة للانتخابات.") +
      '<div class="grid g2">' +
        '<div class="card"><div class="card-head"><div class="card-icon">🗳️</div><h3>الهيئة الناخبة والأصوات</h3></div>' +
          calcField("registered", "عدد الهيئة الناخبة المسجلين", v.registered, "") +
          calcField("voters", "عدد المصوتين", v.voters, "") +
          calcField("invalid", "عدد الأصوات الملغاة", v.invalid, "") +
          calcField("expressed", "عدد الأصوات المعبر عنها", v.expressedManual,
            v.expressedManual > 0 ? "قيمة يدوية معتمدة" : "المقترح تلقائياً: " + num(v.computedExpressed) + " = المصوتون − الملغاة") +
          calcField("finalExpressed", "عدد الأصوات المعبر عنها النهائي", v.finalManual,
            v.finalManual > 0 ? "قيمة يدوية معتمدة" : "المقترح تلقائياً: " + num(v.expressed) + " (= المعبر عنها)") +
        "</div>" +
        '<div class="card"><div class="card-head"><div class="card-icon">📥</div><h3>أصوات القوائم</h3></div>' +
          calcField("listVotes.wafaa", "عدد أصوات قائمة الوفاء (101)", v.votes.wafaa, "") +
          calcField("listVotes.fln", "عدد أصوات جبهة التحرير الوطني (101)", v.votes.fln, "") +
          '<div class="result-line"><span class="nm">مجموع أصوات القوائم</span><b class="mono">' + num(v.listSum) + "</b></div>" +
          '<div class="result-line"><span class="nm">المعبر عنها النهائي المعتمد</span><b class="mono">' + num(v.finalExpressed) + "</b></div>" +
          '<div class="result-line"><span class="nm">تطابق المجموع مع النهائي</span>' + matchChip + "</div>" +
          '<div class="toolbar" style="margin-top:14px"><button class="btn sm primary" data-action="apply-calc-to-council">اعتماد في محاكاة المجلس</button></div>' +
        "</div>" +
      "</div>" +
      '<div class="section-title">مؤشرات الاقتراع</div>' +
      '<div class="grid g4">' +
        kpi("📈", pct(v.turnout), "نسبة المشاركة", num(v.voters) + " / " + num(v.registered) + " مسجل") +
        kpi("🚫", pct(v.invalidRate), "نسبة الأصوات الملغاة", num(v.invalid) + " صوتاً") +
        kpi("✅", pct(v.validityRate), "نسبة الأصوات الصحيحة", num(v.expressed) + " صوتاً") +
        kpi("🔢", num(v.finalExpressed), "الأصوات المعبر عنها النهائي", "أساس النتائج") +
      "</div>" +
      '<div class="section-title">التحقق من تطابق الأرقام</div>' +
      '<div class="grid g2">' +
        '<div class="card"><div class="card-head"><h3>علاقة المصوتين بالأصوات</h3><span class="spacer"></span>' + balanceChip + "</div>" +
          '<div class="disclaimer">المصوتون (' + num(v.voters) + ') = المعبر عنها (' + num(v.expressed) + ') + الملغاة (' + num(v.invalid) + '). أي فرق يُظهر تنبيهاً ولا يوقف الحساب.</div></div>' +
        '<div class="card"><div class="card-head"><h3>الفرق بين النهائي ومجموع القوائم</h3><span class="spacer"></span>' + matchChip + "</div>" +
          '<div class="disclaimer">الفرق = المعبر عنها النهائي − مجموع أصوات القوائم = ' + num(v.diff) + " صوتاً.</div></div>" +
      "</div>" +
      '<div class="section-title">توزيع المقاعد (' + num(seatCount) + ' مقعداً)</div>' +
      (v.res ?
        '<div class="grid g-side">' +
          '<div class="card"><div class="card-head"><div class="card-icon">🧮</div><h3>النتيجة حسب الأصوات المدخلة</h3></div>' +
            '<div class="chart-box"><div class="donut-wrap">' +
              donutSVG(donutItems, String(v.res.allocated), "مقعداً موزّعة") +
            '</div><div class="legend">' + v.res.rows.map(function (r) {
              var l = listById(r.id);
              return '<div class="legend-row"><span class="sw" style="background:' + esc(l.color) + '"></span>' +
                '<span class="nm">' + esc(l.short) + '</span><b class="mono">' + r.seats + "</b></div>";
            }).join("") + "</div></div>" +
            '<div style="margin-top:16px">' + v.res.rows.map(function (r) {
              var l = listById(r.id);
              return '<div class="result-line"><span class="list-dot" style="background:' + esc(l.color) + '"></span>' +
                '<span class="nm">' + esc(l.short) + '</span><span class="chip">' + pct(r.share) + "</span>" +
                '<span class="seats" style="color:' + esc(l.color) + '">' + r.seats + "</span></div>";
            }).join("") + "</div>" +
          "</div>" +
          '<div class="card"><div class="card-head"><div class="card-icon">📐</div><h3>خطوات الحساب</h3></div>' +
            calcCard("1", "مجموع أصوات القوائم", num(v.res.total), "أساس توزيع المقاعد") +
            calcCard("2", "الأصوات المعتمدة بعد العتبة", num(v.res.effectiveTotal), "عتبة " + num(state.meta.threshold) + "٪") +
            calcCard("3", "حاصل الانتخاب", num(v.res.quotient, 2), "الأصوات المعتمدة ÷ " + num(seatCount) + " مقعداً") +
          "</div>" +
        "</div>" +
        '<div class="card" style="margin-top:16px"><div class="table-wrap"><table class="calc-table"><thead><tr>' +
          "<th>القائمة</th><th>الرمز</th><th>الأصوات</th><th>النسبة</th><th>مقاعد صحيحة</th><th>الباقي</th><th>الإجمالي</th>" +
        "</tr></thead><tbody>" + v.res.rows.map(function (r) {
          var l = listById(r.id);
          return "<tr><td><span class=\"list-dot\" style=\"background:" + esc(l.color) + "\"></span>" + esc(l.short) + "</td>" +
            "<td class=\"mono\">" + esc(l.code) + "</td><td class=\"mono\">" + num(r.votes) + "</td>" +
            "<td class=\"mono\">" + pct(r.share) + "</td><td class=\"mono\">" + r.base + "</td>" +
            "<td class=\"mono\">" + num(r.remainder, 1) + "</td><td class=\"mono\"><b>" + r.seats + "</b></td></tr>";
        }).join("") + "</tbody></table></div></div>"
        : noteBox("", "أدخل عدد أصوات القوائم أعلاه لعرض توزيع المقاعد.")) +
      noteBox("", "تنويه: الحاسبة أداة تحقق وتدريب؛ النتائج تقديرية داخل التطبيق ولا تمثل إعلاناً رسمياً للسلطة الوطنية المستقلة للانتخابات.");
  }

  function renderCandidates() {
    var lists = ui.candidateList === "all" ? state.lists : state.lists.filter(function (l) { return l.id === ui.candidateList; });
    var rows = [];
    lists.forEach(function (l) { l.candidates.forEach(function (c) { rows.push({ list: l, c: c }); }); });
    if (ui.candidateQuery) rows = rows.filter(function (r) {
      return (r.c.name + " " + r.c.job).indexOf(ui.candidateQuery) >= 0;
    });
    $("#page-candidates").innerHTML =
      '<div class="page-head"><h2 class="page-title"><span class="bar"></span>القوائم والمرشحون</h2>' +
        '<p class="page-desc">قوائم المترشحين المستخرجة من الوثائق المرفقة، مع إمكانية البحث والتعديل من قسم البيانات.</p></div>' +
      noteBox("", "الأسماء والمهنيات مستخرجة آلياً من الصور المرفقة، وقد تحتوي على أخطاء في القراءة. الأسماء المعلَّمة بـ ⚠ تحتاج تحققاً من القوائم الرسمية المودعة لدى السلطة المستقلة للانتخابات.") +
      '<div class="toolbar">' +
        '<input class="input search" id="candidate-search" placeholder="ابحث باسم المترشح أو مهنته..." value="' + esc(ui.candidateQuery) + '">' +
        '<select class="select" id="candidate-list-select" style="max-width:260px">' +
          '<option value="all">كل القوائم</option>' + state.lists.map(function (l) {
            return '<option value="' + esc(l.id) + '" ' + (ui.candidateList === l.id ? "selected" : "") + ">" + esc(l.name) + "</option>";
          }).join("") + "</select>" +
      "</div>" +
      '<div class="grid g2" style="margin-bottom:18px">' + state.lists.map(function (l) {
        return '<div class="card"><div class="card-head"><span class="list-dot" style="background:' + esc(l.color) + '"></span>' +
          '<h3>' + esc(l.name) + '</h3><span class="spacer"></span><span class="chip">' + esc(l.kind) + "</span></div>" +
          '<p style="font-size:12.5px;color:var(--muted);margin:0 0 8px">' + esc(l.slogan) + "</p>" +
          '<div class="prog-meta"><span>' + num(l.candidates.length) + " مترشحاً</span><span>" + esc(l.note) + "</span></div></div>";
      }).join("") + "</div>" +
      '<div class="table-wrap"><table><thead><tr><th>#</th><th>القائمة</th><th>المترشح</th><th>الصفة / المهنة</th><th>التحقق</th></tr></thead><tbody>' +
        (rows.length ? rows.map(function (r) {
          return "<tr><td><span class=\"num\">" + r.c.n + '</span></td><td><span class="list-dot" style="background:' +
            esc(r.list.color) + '"></span>' + esc(r.list.short) + "</td><td><b>" + esc(r.c.name) + "</b></td>" +
            "<td>" + esc(r.c.job) + "</td><td>" + (r.c.uncertain ? '<span class="chip warn">⚠ تحقق</span>' : '<span class="chip ok">✓</span>') + "</td></tr>";
        }).join("") : '<tr><td colspan="5" class="empty">لا توجد نتائج.</td></tr>') +
      "</tbody></table></div>";
  }

  function renderLaw() {
    $("#page-law").innerHTML =
      '<div class="page-head"><h2 class="page-title"><span class="bar"></span>الإطار القانوني وآلية الاقتراع</h2>' +
        '<p class="page-desc">القواعد المعتمدة في محاكاة التطبيق: القانون العضوي 21-01 المعدّل بالقانون العضوي 26-05، وقانون البلدية 11-10 المعدّل.</p></div>' +
      '<div class="grid g2">' + state.lawCards.map(function (c) {
        return '<div class="card law-card"><span class="num">' + esc(c.n) + '</span><h3>' + esc(c.title) +
          '</h3><p>' + esc(c.text) + '</p><div class="ref">' + esc(c.ref) + "</div></div>";
      }).join("") + "</div>" +
      '<div class="section-title">المسار الزمني للعملية</div>' +
      '<div class="card"><div class="timeline">' + state.lawSteps.map(function (st) {
        return '<div class="tl-item"><div class="tl-day">' + esc(st.day) + '</div><div class="tl-title">' + esc(st.title) +
          '</div><div class="tl-desc">' + esc(st.desc) + "</div></div>";
      }).join("") + "</div></div>" +

      '<div class="section-title">حاسبة المقاعد</div>' +
      '<div class="grid g2">' +
        '<div class="card"><h3 style="margin:0 0 12px">معطيات الحساب</h3>' +
          '<div class="field"><label>عدد مقاعد المجلس</label><select class="select" id="seat-select">' +
            [13, 15, 19, 23, 33, 43].map(function (v) {
              return '<option value="' + v + '" ' + (Number(state.meta.seats) === v ? "selected" : "") + ">" + v + " مقعداً</option>";
            }).join("") + "</select></div>" +
          '<div class="field"><label>نسبة العتبة (٪)</label><select class="select" id="threshold-select">' +
            [0, 5, 7].map(function (v) {
              return '<option value="' + v + '" ' + (Number(state.meta.threshold) === v ? "selected" : "") + ">" + v + "٪</option>";
            }).join("") + "</select></div>" +
          '<p class="disclaimer">' + esc(state.meta.seatNote) + "</p>" +
        "</div>" +
        '<div class="card"><h3 style="margin:0 0 12px">مراجع البيانات</h3><ul style="font-size:12.5px;color:var(--muted);padding-right:18px">' +
          state.meta.sources.map(function (x) { return "<li>" + esc(x) + "</li>"; }).join("") +
          "</ul><p class=\"disclaimer\">للرجوع إلى النص الرسمي: الجريدة الرسمية للجمهورية الجزائرية، العدد 24 لسنة 2026.</p></div>" +
      "</div>";
  }

  function renderData() {
    $("#page-data").innerHTML =
      '<div class="page-head"><h2 class="page-title"><span class="bar"></span>إدارة البيانات</h2>' +
        '<p class="page-desc">تعديل البيانات وحفظها محلياً في المتصفح، مع إمكانية التصدير والاستيراد بصيغة JSON.</p></div>' +
      noteBox("info", "تُحفظ التعديلات في هذا المتصفح فقط (localStorage). استخدم «تصدير البيانات» لنسخة احتياطية قبل مسح ذاكرة المتصفح.") +
      '<div class="toolbar">' +
        '<button class="btn primary admin-only" data-action="export">⬇ تصدير البيانات</button>' +
        '<label class="btn admin-only">⬆ استيراد بيانات<input type="file" id="import-file" accept="application/json" hidden></label>' +
        '<button class="btn danger admin-only" data-action="reset">↺ استعادة البيانات الأصلية</button>' +
      "</div>" +
      '<div class="section-title">تحرير القوائم والمترشحين</div>' +
      '<div class="card"><div class="toolbar">' +
        '<select class="select" id="edit-list-select" style="max-width:300px">' + state.lists.map(function (l) {
          return '<option value="' + esc(l.id) + '" ' + (ui.editList === l.id ? "selected" : "") + ">" + esc(l.name) + "</option>";
        }).join("") + "</select>" +
        '<button class="btn sm primary admin-only" data-action="add-candidate">+ مترشح</button>' +
      "</div>" +
      '<div class="table-wrap"><table><thead><tr><th>#</th><th>الاسم</th><th>المهنة</th><th>⚠</th><th></th></tr></thead><tbody>' +
        listById(ui.editList).candidates.map(function (c, i) {
          return "<tr><td>" + c.n + '</td><td><input class="input" data-edit-candidate="' + i + '" data-field="name" value="' + esc(c.name) + '"></td>' +
            '<td><input class="input" data-edit-candidate="' + i + '" data-field="job" value="' + esc(c.job) + '"></td>' +
            '<td><input type="checkbox" ' + (c.uncertain ? "checked" : "") + ' data-edit-uncertain="' + i + '"></td>' +
            '<td><button class="btn sm danger admin-only" data-action="delete-candidate" data-index="' + i + '">حذف</button></td></tr>';
        }).join("") + "</tbody></table></div></div>" +

      '<div class="section-title">ملاحظات المنصة</div>' +
      '<div class="card"><p style="font-size:12.5px;color:var(--muted);margin:0">' +
        "هذا التطبيق أُعدّ لأغراض العرض والتخطيط الإداري والتدريب على محاكاة الانتخابات. لا يمثل موقعاً رسمياً للسلطة الوطنية المستقلة للانتخابات ولا للبلدية، ولا ينشر نتائج رسمية. " +
        "يجب التحقق من الأسماء والأرقام والقوانين من المصادر الرسمية قبل أي استخدام إداري أو إعلامي.</p></div>";
  }

  /* ---------------- modal ---------------- */
  function openModal(title, fields, onSave) {
    var body = fields.map(function (f) {
      if (f.type === "select") {
        return '<div class="field"><label>' + esc(f.label) + '</label><select class="select" data-f="' + esc(f.key) + '">' +
          f.options.map(function (o) { return '<option value="' + esc(o) + '">' + esc(o) + "</option>"; }).join("") + "</select></div>";
      }
      return '<div class="field"><label>' + esc(f.label) + '</label><input class="input" data-f="' + esc(f.key) +
        '" value="' + esc(f.value || "") + '" type="' + (f.type || "text") + '"></div>';
    }).join("");
    var back = $("#modal");
    back.innerHTML = '<div class="modal"><h3>' + esc(title) + "</h3>" + body +
      '<div class="modal-foot"><button class="btn primary" data-modal="save">حفظ</button>' +
      '<button class="btn" data-modal="cancel">إلغاء</button></div></div>';
    back.hidden = false;
    back._save = function () {
      var data = {};
      $$("[data-f]", back).forEach(function (i) { data[i.getAttribute("data-f")] = i.value; });
      onSave(data);
      back.hidden = true;
    };
  }

  /* ---------------- events ---------------- */
  function go(page) {
    if (!isAdmin() && ADMIN_PAGES.indexOf(page) >= 0) page = "council";
    ui.page = page;
    syncRoleUI();
    $$(".nav-item").forEach(function (n) { n.classList.toggle("active", n.getAttribute("data-page") === page); });
    $$(".page").forEach(function (p) { p.hidden = p.id !== "page-" + page; });
    var titles = {
      dashboard: "لوحة القيادة", programs: "البرامج التنموية", committees: "اللجان والمهام",
      vision: "الأفاق والتحديات", council: "تشكيل المجلس", polls: "استطلاع الآراء",
      calc: "حاسبة الانتخابات المحلية", candidates: "القوائم والمرشحون",
      law: "الإطار القانوني", data: "إدارة البيانات"
    };
    $("#crumb").innerHTML = "الرئيسية / <strong>" + esc(titles[page] || page) + "</strong>";
    window.scrollTo({ top: 0, behavior: "smooth" });
    $("#sidebar").classList.remove("open");
  }

  function bind() {
    document.addEventListener("click", function (e) {
      var t = e.target.closest("[data-page],[data-go],[data-sector],[data-task-filter],[data-scenario],[data-action],[data-modal]");
      if (!t) return;
      if (t.hasAttribute("data-page")) { go(t.getAttribute("data-page")); return; }
      if (t.hasAttribute("data-go")) { go(t.getAttribute("data-go")); return; }
      if (t.hasAttribute("data-sector")) { ui.programSector = t.getAttribute("data-sector"); renderPrograms(); return; }
      if (t.hasAttribute("data-task-filter")) { ui.taskFilter = t.getAttribute("data-task-filter"); renderCommittees(); return; }
      if (t.hasAttribute("data-scenario")) {
        var sc = state.pollScenarios.find(function (x) { return x.id === t.getAttribute("data-scenario"); });
        if (sc) { ui.pollScenario = sc.id; ui.pollShares = cleanPollShares(sc.shares); renderCouncil(); renderPolls(); }
        return;
      }
      var modalAction = t.getAttribute("data-modal");
      if (modalAction) {
        if (modalAction === "save" && $("#modal")._save) $("#modal")._save();
        else $("#modal").hidden = true;
        return;
      }
      var a = t.getAttribute("data-action");
      if (!a) return;
      if (ADMIN_ACTIONS.indexOf(a) >= 0 && !isAdmin()) { toast("هذا الإجراء للأدمن فقط"); return; }
      var id = t.getAttribute("data-id");

      switch (a) {
        case "add-program":
          openModal("إضافة برنامج تنموي", [
            { key: "title", label: "عنوان البرنامج" },
            { key: "sector", label: "القطاع" },
            { key: "budget", label: "الميزانية (مليون دج)", type: "number" },
            { key: "period", label: "المدة", value: "2026 – 2031" },
            { key: "owner", label: "اللجنة المسؤولة" },
            { key: "kpi", label: "مؤشر الأداء" }
          ], function (d) {
            if (!d.title) return;
            state.programs.unshift({ id: "p" + Date.now(), sector: d.sector || "عام", title: d.title,
              budget: Number(d.budget) || 0, progress: 0, status: "مجدول", period: d.period,
              owner: d.owner || "—", kpi: d.kpi || "—", desc: "برنامج مضاف من الواجهة." });
            save(); renderPrograms(); toast("تمت إضافة البرنامج");
          });
          break;
        case "progress-plus":
        case "progress-minus":
          state.programs.forEach(function (p) {
            if (p.id === id) p.progress = Math.max(0, Math.min(100, Number(p.progress) + (a === "progress-plus" ? 5 : -5)));
          });
          save(); renderPrograms(); break;
        case "delete-program":
          confirmBox("حذف هذا البرنامج؟", function () {
            state.programs = state.programs.filter(function (p) { return p.id !== id; });
            save(); renderPrograms(); toast("تم الحذف");
          });
          break;
        case "add-task":
          openModal("إضافة مهمة", [
            { key: "title", label: "المهمة" },
            { key: "committee", label: "اللجنة" },
            { key: "priority", label: "الأولوية", type: "select", options: ["عالية", "متوسطة", "منخفضة"] },
            { key: "due", label: "تاريخ الاستحقاق", type: "date", value: "2026-12-31" }
          ], function (d) {
            if (!d.title) return;
            state.tasks.unshift({ id: "t" + Date.now(), title: d.title, committee: d.committee || "—",
              status: "مجدولة", priority: d.priority || "متوسطة", due: d.due || "—" });
            save(); renderCommittees(); toast("تمت إضافة المهمة");
          });
          break;
        case "toggle-task":
          state.tasks.forEach(function (x) { if (x.id === id) x.status = x.status === "منجزة" ? "جارية" : "منجزة"; });
          save(); renderCommittees(); break;
        case "delete-task":
          state.tasks = state.tasks.filter(function (x) { return x.id !== id; });
          save(); renderCommittees(); break;
        case "add-candidate":
          openModal("إضافة مترشح إلى " + listById(ui.editList).name, [
            { key: "name", label: "الاسم الكامل" },
            { key: "job", label: "المهنة / الصفة" }
          ], function (d) {
            if (!d.name) return;
            var arr = listById(ui.editList).candidates;
            arr.push({ n: arr.length + 1, name: d.name, job: d.job || "—", uncertain: false });
            save(); renderData(); toast("تمت إضافة المترشح");
          });
          break;
        case "delete-candidate":
          confirmBox("حذف هذا المترشح؟", function () {
            var arr = listById(ui.editList).candidates;
            arr.splice(Number(t.getAttribute("data-index")), 1);
            arr.forEach(function (c, i) { c.n = i + 1; });
            save(); renderData();
          });
          break;
        case "apply-calc-to-council":
          (function () {
            var v = calcValues();
            if (!v.listSum) { toast("أدخل أصوات القوائم أولاً"); return; }
            var rawW = v.shares.wafaa;
            var clamped = rawW < 20 || rawW > 80;
            var w = Math.min(80, Math.max(20, rawW));
            ui.pollShares = [
              { list: "wafaa", value: w },
              { list: "fln", value: 100 - w }
            ];
            ui.pollScenario = "custom";
            renderCouncil(); renderPolls(); go("council");
            toast(clamped ? "تم الضبط إلى حدود التحكم 20–80٪" : "تم اعتماد الأرقام في محاكاة المجلس");
          })();
          break;
        case "export":
          (function () {
            var blob = new Blob([JSON.stringify(state, null, 2)], { type: "application/json" });
            var a2 = document.createElement("a");
            a2.href = URL.createObjectURL(blob);
            a2.download = "atteuf-elections-2026-data.json";
            a2.click();
            setTimeout(function () { URL.revokeObjectURL(a2.href); }, 1000);
            toast("تم تصدير البيانات");
          })();
          break;
        case "reset":
          confirmBox("استعادة البيانات الأصلية؟ ستفقد كل التعديلات المحلية.", function () {
            state = clone(window.MUNI_DATA);
            cleanData();
            ui.pollShares = cleanPollShares(state.pollScenarios[0].shares);
            save(); renderAll(); toast("تمت الاستعادة");
          });
          break;
      }
    });

    document.addEventListener("input", function (e) {
      var el = e.target;
      if (el.id === "program-search") { ui.programQuery = el.value; renderPrograms(); $("#program-search").focus(); }
      else if (el.id === "candidate-search") { ui.candidateQuery = el.value; renderCandidates(); $("#candidate-search").focus(); }
      else if (el.hasAttribute("data-share")) {
        var sid = el.getAttribute("data-share");
        var sval = Math.min(80, Math.max(20, Number(el.value) || 0));
        var otherId = sid === "wafaa" ? "fln" : "wafaa";
        ui.pollShares = ui.pollShares || cleanPollShares(state.pollScenarios[0].shares);
        ui.pollShares.forEach(function (s) {
          if (s.list === sid) s.value = sval;
          else if (s.list === otherId) s.value = 100 - sval;
        });
        ui.pollScenario = "custom";
        var pos = el.selectionStart;
        renderCouncil(); renderPolls();
        var fresh = $('[data-share="' + sid + '"]');
        if (fresh) { fresh.focus(); try { fresh.setSelectionRange(pos, pos); } catch (err) {} }
      } else if (el.hasAttribute("data-calc")) {
        var calcKey = el.getAttribute("data-calc");
        var calcVal = Math.max(0, Number(el.value) || 0);
        if (!state.electionCalc) state.electionCalc = clone(window.MUNI_DATA.electionCalc);
        if (calcKey.indexOf("listVotes.") === 0) {
          if (!state.electionCalc.listVotes) state.electionCalc.listVotes = clone(window.MUNI_DATA.electionCalc.listVotes);
          state.electionCalc.listVotes[calcKey.split(".")[1]] = calcVal;
        } else state.electionCalc[calcKey] = calcVal;
        save();
        var calcPos = el.selectionStart;
        renderCalculator();
        var calcFresh = $('[data-calc="' + calcKey + '"]');
        if (calcFresh) { calcFresh.focus(); try { calcFresh.setSelectionRange(calcPos, calcPos); } catch (err) {} }
      } else if (el.hasAttribute("data-edit-candidate")) {
        var i = Number(el.getAttribute("data-edit-candidate"));
        listById(ui.editList).candidates[i][el.getAttribute("data-field")] = el.value;
        save();
      } else if (el.hasAttribute("data-edit-uncertain")) {
        listById(ui.editList).candidates[Number(el.getAttribute("data-edit-uncertain"))].uncertain = el.checked;
        save();
      }
    });

    document.addEventListener("change", function (e) {
      var el = e.target;
      if (el.id === "candidate-list-select") { ui.candidateList = el.value; renderCandidates(); }
      else if (el.id === "edit-list-select") { ui.editList = el.value; renderData(); }
      else if (el.id === "seat-select") { state.meta.seats = Number(el.value); save(); renderCouncil(); renderPolls(); renderDashboard(); toast("تم تحديث عدد المقاعد"); }
      else if (el.id === "threshold-select") { state.meta.threshold = Number(el.value); save(); renderCouncil(); renderPolls(); toast("تم تحديث العتبة"); }
      else if (el.id === "import-file") {
        var f = el.files && el.files[0];
        el.value = "";
        if (!f) return;
        if (!isAdmin()) { toast("هذا الإجراء للأدمن فقط"); return; }
        if (f.size > 2 * 1024 * 1024) { toast("الملف كبير جداً (الحد 2 ميغابايت)"); return; }
        var reader = new FileReader();
        reader.onload = function () {
          try {
            var obj = safeParseState(String(reader.result));
            confirmBox("سيستبدل الاستيراد البيانات المحفوظة حالياً. متابعة؟", function () {
              state = obj; cleanData();
              ui.pollShares = cleanPollShares(state.pollScenarios[0].shares);
              save(); renderAll(); toast("تم استيراد البيانات");
            });
          } catch (err) { toast("الملف غير صالح أو يحتوي بيانات غير آمنة"); }
        };
        reader.onerror = function () { toast("تعذر قراءة الملف"); };
        reader.readAsText(f);
      }
    });

    $("#theme-btn").addEventListener("click", function () {
      var cur = document.documentElement.getAttribute("data-theme");
      var next = cur === "light" ? "dark" : "light";
      document.documentElement.setAttribute("data-theme", next);
      localStorage.setItem("atteuf_theme", next);
      this.textContent = next === "light" ? "☀" : "☾";
    });
    var adminBtn = $("#admin-btn"), visitorBtn = $("#visitor-btn"), regenBtn = $("#regen-code-btn");
    if (adminBtn) adminBtn.addEventListener("click", function () {
      if (isAdmin()) { toast("أنت في وضع الأدمن بالفعل"); return; }
      askAdminLogin();
    });
    if (visitorBtn) visitorBtn.addEventListener("click", function () {
      setRole("visitor");
      toast("تم التبديل إلى وضع الزوار");
    });
    if (regenBtn) regenBtn.addEventListener("click", regenerateAdminCode);
    $("#menu-btn").addEventListener("click", function () { $("#sidebar").classList.toggle("open"); });
    $("#modal").addEventListener("click", function (e) { if (e.target === this) this.hidden = true; });
    document.addEventListener("keydown", function (e) {
      if (e.key === "Escape") { $("#modal").hidden = true; $("#sidebar").classList.remove("open"); }
    });
  }

  function renderAll() {
    renderDashboard(); renderPrograms(); renderCommittees(); renderVision();
    renderCouncil(); renderPolls(); renderCalculator(); renderCandidates(); renderLaw(); renderData();
    go(ui.page);
  }

  function init() {
    var theme = localStorage.getItem("atteuf_theme") || "dark";
    document.documentElement.setAttribute("data-theme", theme);
    $("#theme-btn").textContent = theme === "light" ? "☀" : "☾";
    var savedRole = "visitor";
    try { savedRole = sessionStorage.getItem(ROLE_KEY) || "visitor"; } catch (e) {}
    ui.role = savedRole === "admin" ? "admin" : "visitor";
    if (!isAdmin() && ADMIN_PAGES.indexOf(ui.page) >= 0) ui.page = "council";
    var codeInfo = ensureAdminCode();
    var saved = "";
    try { saved = localStorage.getItem(KEY) || ""; } catch (e) {}
    state = loadState(saved);
    cleanData();
    save();
    ui.pollShares = cleanPollShares(state.pollScenarios[0].shares);
    bind();
    renderAll();
    syncRoleUI();
    if (codeInfo.code) showAdminCode(codeInfo.code, codeInfo.migrated ? "migrated" : "fresh");
  }

  document.addEventListener("DOMContentLoaded", init);
})();
