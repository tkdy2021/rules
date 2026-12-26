function cmHex(s) {
  var o = new Uint8Array(s.length / 2);
  for (var i = 0; i < o.length; i++) o[i] = parseInt(s.substr(i * 2, 2), 16);
  return o;
}

var CM_AES = (function () {
  var S = new Uint8Array(256), I = new Uint8Array(256), d = new Uint8Array(256);
  var i, x = 0, xi = 0;
  for (i = 0; i < 256; i++) d[i] = i < 128 ? i << 1 : (i << 1) ^ 0x11b;
  for (i = 0; i < 256; i++) {
    var s = xi ^ (xi << 1) ^ (xi << 2) ^ (xi << 3) ^ (xi << 4);
    s = (s >>> 8) ^ (s & 255) ^ 0x63;
    S[x] = s;
    I[s] = x;
    var x2 = d[x], x4 = d[x2], x8 = d[x4];
    if (!x) { x = xi = 1; } else { x = x2 ^ d[d[d[x8 ^ x2]]]; xi ^= d[d[xi]]; }
  }
  var T = [new Uint32Array(256), new Uint32Array(256), new Uint32Array(256), new Uint32Array(256)];
  var U = [new Uint32Array(256), new Uint32Array(256), new Uint32Array(256), new Uint32Array(256)];
  for (i = 0; i < 256; i++) {
    var a = S[i], a2 = d[a], a3 = a2 ^ a;
    var t = ((a2 << 24) | (a << 16) | (a << 8) | a3) >>> 0;
    T[0][i] = t; T[1][i] = ((t >>> 8) | (t << 24)) >>> 0; T[2][i] = ((t >>> 16) | (t << 16)) >>> 0; T[3][i] = ((t >>> 24) | (t << 8)) >>> 0;
    var b = I[i], b2 = d[b], b4 = d[b2], b8 = d[b4];
    var m9 = b8 ^ b, mb = b8 ^ b2 ^ b, md = b8 ^ b4 ^ b, me = b8 ^ b4 ^ b2;
    var u = ((me << 24) | (m9 << 16) | (md << 8) | mb) >>> 0;
    U[0][i] = u; U[1][i] = ((u >>> 8) | (u << 24)) >>> 0; U[2][i] = ((u >>> 16) | (u << 16)) >>> 0; U[3][i] = ((u >>> 24) | (u << 8)) >>> 0;
  }
  function expand(k) {
    var w = new Uint32Array(44), r = 1;
    for (var n = 0; n < 4; n++) w[n] = ((k[n * 4] << 24) | (k[n * 4 + 1] << 16) | (k[n * 4 + 2] << 8) | k[n * 4 + 3]) >>> 0;
    for (n = 4; n < 44; n++) {
      var v = w[n - 1];
      if (n % 4 === 0) {
        v = ((S[(v >>> 16) & 255] << 24) | (S[(v >>> 8) & 255] << 16) | (S[v & 255] << 8) | S[v >>> 24]) ^ (r << 24);
        r = d[r] & 255;
      }
      w[n] = (w[n - 4] ^ v) >>> 0;
    }
    return w;
  }
  function invExpand(w) {
    var o = new Uint32Array(44);
    for (var r = 0; r <= 10; r++) {
      for (var c = 0; c < 4; c++) {
        var v = w[(10 - r) * 4 + c];
        o[r * 4 + c] = (r === 0 || r === 10) ? v : (U[0][S[v >>> 24]] ^ U[1][S[(v >>> 16) & 255]] ^ U[2][S[(v >>> 8) & 255]] ^ U[3][S[v & 255]]) >>> 0;
      }
    }
    return o;
  }
  function be(b, p) { return ((b[p] << 24) | (b[p + 1] << 16) | (b[p + 2] << 8) | b[p + 3]) >>> 0; }
  function put(b, p, v) { b[p] = v >>> 24; b[p + 1] = (v >>> 16) & 255; b[p + 2] = (v >>> 8) & 255; b[p + 3] = v & 255; }
  function encrypt(pt, key, iv) {
    var w = expand(key), pad = 16 - (pt.length % 16), n = pt.length + pad, out = new Uint8Array(n);
    out.set(pt);
    for (var i = pt.length; i < n; i++) out[i] = pad;
    var c0 = be(iv, 0), c1 = be(iv, 4), c2 = be(iv, 8), c3 = be(iv, 12);
    var T0 = T[0], T1 = T[1], T2 = T[2], T3 = T[3];
    for (var p = 0; p < n; p += 16) {
      var a = (be(out, p) ^ c0 ^ w[0]) >>> 0, b = (be(out, p + 4) ^ c1 ^ w[1]) >>> 0, c = (be(out, p + 8) ^ c2 ^ w[2]) >>> 0, e = (be(out, p + 12) ^ c3 ^ w[3]) >>> 0;
      var k = 4;
      for (var r = 1; r < 10; r++) {
        var a1 = T0[a >>> 24] ^ T1[(b >>> 16) & 255] ^ T2[(c >>> 8) & 255] ^ T3[e & 255] ^ w[k++];
        var b1 = T0[b >>> 24] ^ T1[(c >>> 16) & 255] ^ T2[(e >>> 8) & 255] ^ T3[a & 255] ^ w[k++];
        var c1x = T0[c >>> 24] ^ T1[(e >>> 16) & 255] ^ T2[(a >>> 8) & 255] ^ T3[b & 255] ^ w[k++];
        var e1 = T0[e >>> 24] ^ T1[(a >>> 16) & 255] ^ T2[(b >>> 8) & 255] ^ T3[c & 255] ^ w[k++];
        a = a1 >>> 0; b = b1 >>> 0; c = c1x >>> 0; e = e1 >>> 0;
      }
      c0 = (((S[a >>> 24] << 24) | (S[(b >>> 16) & 255] << 16) | (S[(c >>> 8) & 255] << 8) | S[e & 255]) ^ w[k++]) >>> 0;
      c1 = (((S[b >>> 24] << 24) | (S[(c >>> 16) & 255] << 16) | (S[(e >>> 8) & 255] << 8) | S[a & 255]) ^ w[k++]) >>> 0;
      c2 = (((S[c >>> 24] << 24) | (S[(e >>> 16) & 255] << 16) | (S[(a >>> 8) & 255] << 8) | S[b & 255]) ^ w[k++]) >>> 0;
      c3 = (((S[e >>> 24] << 24) | (S[(a >>> 16) & 255] << 16) | (S[(b >>> 8) & 255] << 8) | S[c & 255]) ^ w[k++]) >>> 0;
      put(out, p, c0); put(out, p + 4, c1); put(out, p + 8, c2); put(out, p + 12, c3);
    }
    return out;
  }
  function decrypt(ct, key, iv) {
    if (!ct.length || ct.length % 16) return null;
    var w = invExpand(expand(key)), out = new Uint8Array(ct.length);
    var c0 = be(iv, 0), c1 = be(iv, 4), c2 = be(iv, 8), c3 = be(iv, 12);
    var U0 = U[0], U1 = U[1], U2 = U[2], U3 = U[3];
    for (var p = 0; p < ct.length; p += 16) {
      var n0 = be(ct, p), n1 = be(ct, p + 4), n2 = be(ct, p + 8), n3 = be(ct, p + 12);
      var a = (n0 ^ w[0]) >>> 0, b = (n1 ^ w[1]) >>> 0, c = (n2 ^ w[2]) >>> 0, e = (n3 ^ w[3]) >>> 0;
      var k = 4;
      for (var r = 1; r < 10; r++) {
        var a1 = U0[a >>> 24] ^ U1[(e >>> 16) & 255] ^ U2[(c >>> 8) & 255] ^ U3[b & 255] ^ w[k++];
        var b1 = U0[b >>> 24] ^ U1[(a >>> 16) & 255] ^ U2[(e >>> 8) & 255] ^ U3[c & 255] ^ w[k++];
        var c1x = U0[c >>> 24] ^ U1[(b >>> 16) & 255] ^ U2[(a >>> 8) & 255] ^ U3[e & 255] ^ w[k++];
        var e1 = U0[e >>> 24] ^ U1[(c >>> 16) & 255] ^ U2[(b >>> 8) & 255] ^ U3[a & 255] ^ w[k++];
        a = a1 >>> 0; b = b1 >>> 0; c = c1x >>> 0; e = e1 >>> 0;
      }
      var o0 = ((I[a >>> 24] << 24) | (I[(e >>> 16) & 255] << 16) | (I[(c >>> 8) & 255] << 8) | I[b & 255]) ^ w[k++];
      var o1 = ((I[b >>> 24] << 24) | (I[(a >>> 16) & 255] << 16) | (I[(e >>> 8) & 255] << 8) | I[c & 255]) ^ w[k++];
      var o2 = ((I[c >>> 24] << 24) | (I[(b >>> 16) & 255] << 16) | (I[(a >>> 8) & 255] << 8) | I[e & 255]) ^ w[k++];
      var o3 = ((I[e >>> 24] << 24) | (I[(c >>> 16) & 255] << 16) | (I[(b >>> 8) & 255] << 8) | I[a & 255]) ^ w[k++];
      put(out, p, (o0 ^ c0) >>> 0); put(out, p + 4, (o1 ^ c1) >>> 0); put(out, p + 8, (o2 ^ c2) >>> 0); put(out, p + 12, (o3 ^ c3) >>> 0);
      c0 = n0; c1 = n1; c2 = n2; c3 = n3;
    }
    var pad = out[out.length - 1];
    if (pad < 1 || pad > 16) return null;
    for (var q = out.length - pad; q < out.length; q++) if (out[q] !== pad) return null;
    return out.subarray(0, out.length - pad);
  }
  return { encrypt: encrypt, decrypt: decrypt };
})();

var CM_B64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
function cmB64Dec(s) {
  s = s.replace(/\s+/g, "");
  if (!s.length || s.length % 4 || !/^[A-Za-z0-9+\/]+={0,2}$/.test(s)) return null;
  var map = cmB64Dec.m;
  if (!map) { map = cmB64Dec.m = new Uint8Array(256); for (var i = 0; i < 64; i++) map[CM_B64.charCodeAt(i)] = i; }
  var pad = s.charAt(s.length - 1) === "=" ? (s.charAt(s.length - 2) === "=" ? 2 : 1) : 0;
  var n = s.length / 4 * 3 - pad, o = new Uint8Array(n), p = 0;
  for (var j = 0; j < s.length; j += 4) {
    var v = (map[s.charCodeAt(j)] << 18) | (map[s.charCodeAt(j + 1)] << 12) | (map[s.charCodeAt(j + 2)] << 6) | map[s.charCodeAt(j + 3)];
    if (p < n) o[p++] = v >>> 16;
    if (p < n) o[p++] = (v >>> 8) & 255;
    if (p < n) o[p++] = v & 255;
  }
  return o;
}
function cmB64Enc(b) {
  var parts = [], cur = [], n = b.length;
  for (var i = 0; i < n; i += 3) {
    var a = b[i], c = i + 1 < n ? b[i + 1] : 0, e = i + 2 < n ? b[i + 2] : 0;
    cur.push(CM_B64.charAt(a >>> 2), CM_B64.charAt(((a & 3) << 4) | (c >>> 4)), i + 1 < n ? CM_B64.charAt(((c & 15) << 2) | (e >>> 6)) : "=", i + 2 < n ? CM_B64.charAt(e & 63) : "=");
    if (cur.length >= 8192) { parts.push(cur.join("")); cur = []; }
  }
  parts.push(cur.join(""));
  return parts.join("");
}
function cmUtf8Dec(b) {
  var parts = [], cur = [], i = 0, n = b.length;
  while (i < n) {
    var c = b[i++], u;
    if (c < 0x80) u = c;
    else if (c < 0xe0) u = ((c & 31) << 6) | (b[i++] & 63);
    else if (c < 0xf0) u = ((c & 15) << 12) | ((b[i++] & 63) << 6) | (b[i++] & 63);
    else u = ((c & 7) << 18) | ((b[i++] & 63) << 12) | ((b[i++] & 63) << 6) | (b[i++] & 63);
    if (u > 0xffff) { u -= 0x10000; cur.push(0xd800 + (u >> 10), 0xdc00 + (u & 1023)); } else cur.push(u);
    if (cur.length >= 4096) { parts.push(String.fromCharCode.apply(null, cur)); cur = []; }
  }
  parts.push(String.fromCharCode.apply(null, cur));
  return parts.join("");
}
function cmUtf8Enc(s) {
  var n = s.length, o = new Uint8Array(n * 3), p = 0;
  for (var i = 0; i < n; i++) {
    var c = s.charCodeAt(i);
    if (c >= 0xd800 && c < 0xdc00 && i + 1 < n) { c = 0x10000 + ((c - 0xd800) << 10) + (s.charCodeAt(++i) - 0xdc00); }
    if (c < 0x80) o[p++] = c;
    else if (c < 0x800) { o[p++] = 0xc0 | (c >> 6); o[p++] = 0x80 | (c & 63); }
    else if (c < 0x10000) { o[p++] = 0xe0 | (c >> 12); o[p++] = 0x80 | ((c >> 6) & 63); o[p++] = 0x80 | (c & 63); }
    else { o[p++] = 0xf0 | (c >> 18); o[p++] = 0x80 | ((c >> 12) & 63); o[p++] = 0x80 | ((c >> 6) & 63); o[p++] = 0x80 | (c & 63); }
  }
  return o.subarray(0, p);
}
function cmMd5(str) {
  var b = cmUtf8Enc(str), n = b.length, words = ((n + 8) >>> 6) + 1, X = new Int32Array(words * 16), i;
  for (i = 0; i < n; i++) X[i >> 2] |= b[i] << ((i % 4) * 8);
  X[n >> 2] |= 0x80 << ((n % 4) * 8);
  X[words * 16 - 2] = n * 8;
  var K = cmMd5.K;
  if (!K) { K = cmMd5.K = new Int32Array(64); for (i = 0; i < 64; i++) K[i] = Math.floor(Math.abs(Math.sin(i + 1)) * 4294967296) | 0; }
  var R = [7, 12, 17, 22, 5, 9, 14, 20, 4, 11, 16, 23, 6, 10, 15, 21];
  var A = 0x67452301, B = 0xefcdab89 | 0, C = 0x98badcfe | 0, D = 0x10325476;
  for (var o = 0; o < X.length; o += 16) {
    var a = A, c1 = B, c = C, d = D;
    for (i = 0; i < 64; i++) {
      var f, g, q = i >> 4;
      if (q === 0) { f = (c1 & c) | (~c1 & d); g = i; }
      else if (q === 1) { f = (d & c1) | (~d & c); g = (5 * i + 1) % 16; }
      else if (q === 2) { f = c1 ^ c ^ d; g = (3 * i + 5) % 16; }
      else { f = c ^ (c1 | ~d); g = (7 * i) % 16; }
      var s = R[q * 4 + (i % 4)], t = (a + f + K[i] + X[o + g]) | 0, tmp = d;
      d = c; c = c1; c1 = (c1 + ((t << s) | (t >>> (32 - s)))) | 0; a = tmp;
    }
    A = (A + a) | 0; B = (B + c1) | 0; C = (C + c) | 0; D = (D + d) | 0;
  }
  var out = "", arr = [A, B, C, D];
  for (i = 0; i < 4; i++) for (var j = 0; j < 4; j++) { var v = (arr[i] >>> (j * 8)) & 255; out += (v < 16 ? "0" : "") + v.toString(16); }
  return out;
}

const CMCC_STORE = "cmcc_sign_qx_v1";
const CMCC_BASE = "https://wx.10086.cn";
const CMCC_ACTIVITY = "1021122301";
const CMCC_CHANNEL = "P00000132551";
const CMCC_HUB = "qwhdhub";
const CMCC_H5_UA = "Mozilla/5.0 (iPhone; CPU iPhone OS 18_7 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Mobile/15E148/wkwebview leadeon/12.5.9/CMCCIT";
const CMCC_APP_UA = "ChinaMobile/12.5.9 (iPhone; iOS 27.0.1; Scale/3.00)";
const CMCC_REQ_KEY = "tVkdaRWRY0ZkV1Vr";
const CMCC_REQ_IV = "VjFSQ1ZtVkQxRTlQ";
const CMCC_RESP_KEY = "RYV0hCV1lV25KYVJ";
const CMCC_TOK_KEY = "bAIgvwAuA4tbDr9d";
const CMCC_TOK_IV = "9791027341711819";
const CMCC_SALT = "Leadeon/SecurityOrganization";

function cmccRead(key) {
    try {
        if (typeof $persistentStore !== "undefined" && $persistentStore && $persistentStore.read) {
            return $persistentStore.read(key) || "";
        }
        if (typeof $prefs !== "undefined" && $prefs && $prefs.valueForKey) {
            return $prefs.valueForKey(key) || "";
        }
    } catch (e) {}
    return "";
}

function cmccWrite(val, key) {
    try {
        if (typeof $persistentStore !== "undefined" && $persistentStore && $persistentStore.write) {
            return $persistentStore.write(String(val), key);
        }
        if (typeof $prefs !== "undefined" && $prefs && $prefs.setValueForKey) {
            return $prefs.setValueForKey(String(val), key);
        }
    } catch (e) {}
    return false;
}

function cmccPostNotify(title, sub, body) {
    try {
        if (typeof $notification !== "undefined" && $notification && $notification.post) {
            $notification.post(title, sub, body || "");
            return;
        }
        if (typeof $notify === "function") {
            $notify(title, sub, body || "");
        }
    } catch (e) {}
}

function cmccFetch(req) {
    if (typeof $httpClient !== "undefined" && $httpClient) {
        return new Promise(function (resolve, reject) {
            var method = String((req && req.method) || "GET").toLowerCase();
            var fn = $httpClient[method] || $httpClient.get;
            var opt = {
                url: req.url,
                headers: req.headers || {},
                "auto-cookie": false,
                "auto-redirect": false
            };
            if (req.body !== undefined && req.body !== null) opt.body = req.body;
            if (req.timeout !== undefined) opt.timeout = req.timeout;
            if (req.autoRedirect !== undefined) opt["auto-redirect"] = !!req.autoRedirect;
            fn.call($httpClient, opt, function (err, resp, data) {
                if (err) {
                    reject(new Error(typeof err === "string" ? err : ((err && (err.message || err.error)) || String(err))));
                    return;
                }
                var status = resp && (resp.status != null ? resp.status : resp.statusCode);
                resolve({
                    statusCode: Number(status || 0),
                    headers: (resp && resp.headers) || {},
                    body: typeof data === "string" ? data : (data == null ? "" : String(data))
                });
            });
        });
    }
    if (typeof $task !== "undefined" && $task && $task.fetch) {
        var qxReq = {
            url: req.url,
            method: (req && req.method) || "GET",
            headers: (req && req.headers) || {}
        };
        if (req.body !== undefined && req.body !== null) qxReq.body = req.body;
        if (req.autoRedirect === false) qxReq.opts = { redirection: false };
        return $task.fetch(qxReq);
    }
    return Promise.reject(new Error("当前运行环境不支持网络请求"));
}

function cmccError(err) {
    return (err && (err.message || err.error)) || String(err || "未知错误");
}

function cmccLog(text) {
    console.log("[中国移动签到·灵犀] " + cmccRedact(text));
}

function cmccMaskPhone(p) {
    var s = String(p || "").replace(/\D/g, "");
    if (s.length === 11) return s.slice(0, 3) + "****" + s.slice(7);
    return s || "";
}

function cmccStatePhone(st) {
    if (!st) return "";
    if (st.base && st.base.userCheckId) {
        var n = parseInt(String(st.base.userCheckId), 16);
        if (n && String(n).length === 11) return String(n);
    }
    if (st.phone) return String(st.phone);
    return "";
}

function cmccNotify(subtitle, body) {
    var st = cmccLoad();
    var ph = cmccMaskPhone(cmccStatePhone(st));
    var sub = (ph ? ph + " · " : "") + (subtitle || "");
    cmccPostNotify("中国移动签到·灵犀", cmccRedact(sub), cmccRedact(body || ""));
}

function cmccCaptureNotify(detail) {
    var st = cmccLoad();
    var now = Date.now();
    if (st.ckNotifyAt && now - Number(st.ckNotifyAt) < 120000) return;
    st.ckNotifyAt = now;
    cmccSave(st);
    cmccNotify("CK 已获取", detail || "之后会自动签到，也可先手动运行任务「中国移动签到·灵犀」");
}

function cmccSleep(ms) {
    return new Promise(function (resolve) { setTimeout(resolve, ms); });
}

function cmccPad(n) {
    return n < 10 ? "0" + n : String(n);
}

function cmccToday() {
    var d = new Date(Date.now() + 8 * 3600 * 1000);
    return String(d.getUTCFullYear()) + cmccPad(d.getUTCMonth() + 1) + cmccPad(d.getUTCDate());
}

function cmccBytes(s) {
    var out = new Uint8Array(s.length);
    for (var i = 0; i < s.length; i++) out[i] = s.charCodeAt(i) & 255;
    return out;
}

function cmccAesEncStr(text, keyStr, ivStr) {
    return cmB64Enc(CM_AES.encrypt(cmUtf8Enc(text), cmccBytes(keyStr), cmccBytes(ivStr)));
}

function cmccAesDecStr(body, keyStr, ivStr) {
    if (typeof body !== "string") return null;
    var ct = cmB64Dec(body);
    if (!ct || !ct.length) return null;
    var pt = CM_AES.decrypt(ct, cmccBytes(keyStr), cmccBytes(ivStr));
    if (!pt) return null;
    return cmUtf8Dec(pt);
}

function cmccUuid() {
    return "xxxxxxxx-xxxx-4xxx-yxxx-xxxxxxxxxxxx".replace(/[xy]/g, function (c) {
        var r = Math.floor(Math.random() * 16);
        var v = c === "x" ? r : ((r & 3) | 8);
        return v.toString(16);
    });
}

function cmccHeader(headers, name) {
    var keys = Object.keys(headers || {});
    for (var i = 0; i < keys.length; i++) {
        if (keys[i].toLowerCase() === name.toLowerCase()) {
            var v = headers[keys[i]];
            return v == null ? "" : String(v);
        }
    }
    return "";
}

function cmccCookieList(raw) {
    if (!raw) return [];
    if (Array.isArray(raw)) return raw.map(function (x) { return String(x || ""); });
    return String(raw).split(/,(?=\s*[A-Za-z][A-Za-z0-9_\-]*=)/);
}

function cmccCookieMap(raw) {
    var list = cmccCookieList(raw), map = {};
    for (var i = 0; i < list.length; i++) {
        var seg = String(list[i] || "").trim().split(";")[0];
        var eq = seg.indexOf("=");
        if (eq < 1) continue;
        var k = seg.slice(0, eq).trim();
        var v = seg.slice(eq + 1).trim();
        if (k) map[k] = v;
    }
    return map;
}

function cmccAppTokenFromHeaders(headers) {
    var list = cmccCookieList(cmccHeader(headers, "set-cookie"));
    for (var i = 0; i < list.length; i++) {
        var sc = String(list[i] || "").trim();
        if (/(?:^|;\s*)JSESSIONID=/.test(sc)) return sc;
    }
    return "";
}

function cmccLoad() {
    try { return JSON.parse(cmccRead(CMCC_STORE) || "{}") || {}; } catch (e) { return {}; }
}

function cmccSave(state) {
    try { cmccWrite(JSON.stringify(state), CMCC_STORE); } catch (e) {}
}

function cmccUpdate(patch) {
    var st = cmccLoad();
    var keys = Object.keys(patch || {});
    for (var i = 0; i < keys.length; i++) {
        var k = keys[i];
        if (k === "base" && patch.base && st.base) st.base = Object.assign({}, st.base, patch.base);
        else st[k] = patch[k];
    }
    cmccSave(st);
    return st;
}

function cmccPickParams(text, out) {
    if (!text) return;
    var s = String(text);
    var m = /\/qwhdmark\/(\d+)/.exec(s);
    if (m && m[1]) out.activityId = m[1];
    var c = /[?&]channelId=([A-Za-z0-9]+)/.exec(s);
    if (c && c[1]) out.channelId = c[1];
}

function cmccLearnParams(url, referer) {
    var patch = {};
    function add(s) {
        if (!s) return;
        var str = String(s);
        cmccPickParams(str, patch);
        try {
            var dec = decodeURIComponent(str);
            if (dec !== str) cmccPickParams(dec, patch);
            var m = /[?&]actUrl=([^&#]+)/.exec(dec);
            if (m) {
                var au = decodeURIComponent(m[1]);
                cmccPickParams(au, patch);
                try { cmccPickParams(decodeURIComponent(au), patch); } catch (e) {}
            }
        } catch (e) {}
    }
    add(url);
    add(referer);
    if (Object.keys(patch).length) cmccUpdate(patch);
}

function cmccOnRequestHeader() {
    var url = ($request && $request.url) || "";
    var headers = ($request && $request.headers) || {};
    if (/\/qwhdhub\/api\/mark\//.test(url)) {
        var ck = cmccHeader(headers, "cookie");
        var m = /(?:^|;\s*)QWHD_SESSION_TOKEN=([^;]+)/.exec(ck);
        if (m) {
            var patch = { h5Token: m[1], h5At: Date.now(), h5Cookie: ck };
            var ref = cmccHeader(headers, "referer");
            if (/\/qwhdmark\//.test(ref)) patch.referer = ref;
            cmccUpdate(patch);
            cmccCaptureNotify("活动 CK 已获取");
        }
        cmccLearnParams(url, cmccHeader(headers, "referer"));
    }
}

function cmccOnRequestBody() {
    var url = ($request && $request.url) || "";
    var body = ($request && $request.body) || "";
    var headers = ($request && $request.headers) || {};
    if (/\/qwhdsso\/appTokenLogin/i.test(url)) {
        var obj = null;
        try { obj = JSON.parse(body); } catch (e) {}
        if (!obj) return;
        var patch = {};
        if (obj.token && /JSESSIONID=/.test(String(obj.token))) {
            patch.appToken = String(obj.token);
            patch.appTokenAt = Date.now();
        }
        if (obj.jwtToken) patch.jwt = String(obj.jwtToken);
        var base = {};
        ["provinceCode", "cityCode", "userCheckId", "carrierOperator", "appVersionCode"].forEach(function (k) {
            if (obj[k]) base[k] = String(obj[k]);
        });
        if (Object.keys(base).length) patch.base = base;
        var ua = cmccHeader(headers, "user-agent");
        if (ua) patch.h5Ua = ua;
        cmccUpdate(patch);
        cmccLearnParams(url, cmccHeader(headers, "referer"));
        if (patch.appToken || patch.base) cmccCaptureNotify("App CK 已保存，之后可自动签到");
        return;
    }
    if (/\/biz-orange\/LN\/.+\/autoLogin/i.test(url)) {
        var plain = cmccAesDecStr(body, CMCC_REQ_KEY, CMCC_REQ_IV);
        if (!plain) return;
        var tpl = null;
        try { tpl = JSON.parse(plain); } catch (e) {}
        if (!tpl || !tpl.xk) return;
        var p = { tpl: plain, xk: String(tpl.xk), tplUrl: url, tplAt: Date.now() };
        var ua2 = cmccHeader(headers, "user-agent");
        if (ua2) p.tplUa = ua2;
        if (tpl.tel) p.phone = String(tpl.tel);
        var hadTpl = !!cmccLoad().tpl;
        cmccUpdate(p);
        if (!hadTpl) cmccCaptureNotify("自动登录模板已保存，可自动刷新 CK");
    }
}

function cmccOnResponse() {
    var headers = ($response && $response.headers) || {};
    var body = ($response && $response.body) || "";
    var map = cmccCookieMap(cmccHeader(headers, "set-cookie"));
    if (map.QWHD_SESSION_TOKEN) {
        var parts = [];
        if (map.qwhd_center_router) parts.push("qwhd_center_router=" + map.qwhd_center_router);
        if (map.yx) parts.push("yx=" + map.yx);
        parts.push("QWHD_SESSION_TOKEN=" + map.QWHD_SESSION_TOKEN);
        var patch = { h5Token: map.QWHD_SESSION_TOKEN, h5At: Date.now(), h5Cookie: parts.join("; ") };
        var reqUrl = (typeof $request !== "undefined" && $request && $request.url) || "";
        if (/\/qwhdmark\//.test(reqUrl)) patch.referer = reqUrl;
        cmccUpdate(patch);
        cmccCaptureNotify("活动 CK 已获取");
    }
    if (typeof body !== "string" || !body.length) return;
    var obj = null;
    try { obj = JSON.parse(body); } catch (e) {}
    if (obj) {
        if (obj.code === "SUCCESS" && obj.data && obj.data.jwt) {
            cmccUpdate({ jwt: String(obj.data.jwt), jwtAt: Date.now() });
            cmccCaptureNotify("登录凭证已更新");
            if (obj.data.url) {
                try { cmccLearnParams("", decodeURIComponent(obj.data.url)); } catch (e) { cmccLearnParams("", obj.data.url); }
            }
        }
        return;
    }
    if (body.length > 200000 || !/^[A-Za-z0-9+/=\s]+$/.test(body)) return;
    var dec = cmccAesDecStr(body, CMCC_RESP_KEY, CMCC_REQ_IV);
    if (!dec) return;
    var d = null;
    try { d = JSON.parse(dec); } catch (e) {}
    if (d && String(d.retCode) === "000000") {
        var at = cmccAppTokenFromHeaders(headers);
        if (at) {
            var okPatch = { appToken: at, appTokenAt: Date.now() };
            if (d.rspBody && /^1\d{10}$/.test(String(d.rspBody.userName || ""))) okPatch.phone = String(d.rspBody.userName);
            cmccUpdate(okPatch);
            cmccCaptureNotify("App CK 已获取");
        }
    }
}

function cmccEnsureBase(st) {
    var tpl = null;
    try { tpl = JSON.parse(st.tpl || "{}"); } catch (e) { tpl = null; }
    var b = st.base || {};
    if (!b.provinceCode && tpl && tpl.prov) b.provinceCode = String(tpl.prov);
    if (!b.cityCode && tpl && tpl.city) b.cityCode = String(tpl.city);
    if (!b.userCheckId) {
        var ph = st.phone || (tpl && tpl.tel) || "";
        if (/^1\d{10}$/.test(String(ph))) b.userCheckId = parseInt(String(ph), 10).toString(16);
    }
    if (!b.appVersionCode && tpl && tpl.cv) b.appVersionCode = String(tpl.cv);
    if (!b.carrierOperator) b.carrierOperator = "002";
    if (!b.provinceCode) b.provinceCode = "571";
    if (!b.cityCode) b.cityCode = "0579";
    if (!b.appVersionCode) b.appVersionCode = "12.5.9";
    st.base = b;
    return b;
}

function cmccMintAllowed(st) {
    var tpl = null;
    try { tpl = JSON.parse(st.tpl || "{}"); } catch (e) { tpl = null; }
    if (!tpl || !st.xk) return false;
    if (st.base && st.base.userCheckId && tpl.tel) {
        var dec = String(parseInt(String(st.base.userCheckId), 16));
        if (dec !== String(tpl.tel)) return false;
    }
    return true;
}

async function cmccGetLoginPage(st) {
    var activityId = st.activityId || CMCC_ACTIVITY;
    var channelId = st.channelId || CMCC_CHANNEL;
    var actUrl = CMCC_BASE + "/" + CMCC_HUB + "/qwhdmark/" + activityId + "?channelId=" + channelId;
    var loginUrl = CMCC_BASE + "/qwhdsso/login?dlwmh=true&actUrl=" + encodeURIComponent(actUrl);
    var res = await cmccFetch({
        url: loginUrl,
        method: "GET",
        headers: {
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "zh-CN,zh-Hans;q=0.9",
            "User-Agent": st.h5Ua || CMCC_H5_UA
        }
    });
    if (res.statusCode < 200 || res.statusCode >= 300) throw new Error("登录页 HTTP " + res.statusCode);
    var html = String(res.body || "");
    var m = /loginPath\s*=\s*['"]([^'"]+)['"]/.exec(html);
    if (!m) m = /(\/appTokenLogin\?sid=[A-Za-z0-9]+)/.exec(html);
    if (!m) throw new Error("登录页未返回 sid");
    var p = m[1];
    if (p.charAt(0) !== "/") p = "/" + p;
    if (p.indexOf("/qwhdsso/") !== 0) p = "/qwhdsso" + p;
    return { url: CMCC_BASE + p, actUrl: actUrl, loginUrl: loginUrl };
}

async function cmccPostLogin(st, lp, kind, value) {
    var base = cmccEnsureBase(st);
    var body = {
        jwtToken: kind === "jwt" ? value : null,
        token: kind === "jwt" ? "" : value,
        provinceCode: base.provinceCode,
        cityCode: base.cityCode,
        userCheckId: base.userCheckId,
        carrierOperator: base.carrierOperator || "002",
        appVersionCode: base.appVersionCode || "12.5.9",
        took: 60 + Math.floor(Math.random() * 300)
    };
    var res = await cmccFetch({
        url: lp.url,
        method: "POST",
        headers: {
            "Accept": "*/*",
            "Content-Type": "application/json;charset=UTF-8",
            "Origin": CMCC_BASE,
            "Referer": lp.loginUrl,
            "Accept-Language": "zh-CN,zh-Hans;q=0.9",
            "User-Agent": st.h5Ua || CMCC_H5_UA
        },
        body: JSON.stringify(body)
    });
    var json = null;
    try { json = JSON.parse(res.body || ""); } catch (e) {}
    if (!json) throw new Error("登录返回无法解析（HTTP " + res.statusCode + "）");
    return json;
}

async function cmccMint(st) {
    var now = Date.now();
    if (!cmccMintAllowed(st)) throw new Error("缺少可用的自动登录模板，请冷启动中国移动 App 一次");
    if (st.blockedUntil && Number(st.blockedUntil) > now) throw new Error("登录风控静默中，暂不自动刷新 CK");
    if (st.mintAt && now - Number(st.mintAt) < 10 * 60 * 1000) throw new Error("距上次自动刷新不足 10 分钟");
    var url = st.tplUrl || "https://client.app.coc.10086.cn/biz-orange/LN/uamrandcodelogin/autoLogin";
    if (!/^https:\/\/client\.app\.coc\.10086\.cn\/biz-orange\/LN\/[A-Za-z0-9_/-]+\/autoLogin(?:\?|$)/.test(url)) throw new Error("登录模板地址不匹配");
    var plain = String(st.tpl || "");
    var xk = String(st.xk || "");
    var ts = String(now);
    var nonce = String(10000000 + Math.floor(Math.random() * 90000000));
    var jsid = cmccUuid();
    var path = url.replace(/^https?:\/\/[^/]+/, "");
    var tok = cmB64Enc(CM_AES.encrypt(cmUtf8Enc(xk + "_" + path + "_" + ts + "_" + nonce), cmccBytes(CMCC_TOK_KEY), cmccBytes(CMCC_TOK_IV)));
    var xs = cmMd5(url + "_" + plain + "_" + CMCC_SALT);
    var sign = cmMd5(tok + "_" + ts + "_" + nonce + "_" + jsid);
    var payload = cmccAesEncStr(plain, CMCC_REQ_KEY, CMCC_REQ_IV);
    st.mintAt = now;
    cmccSave(st);
    var res = await cmccFetch({
        url: url,
        method: "POST",
        headers: {
            "Accept": "*/*",
            "xs": xs,
            "x-sign": sign,
            "x-nonce": nonce,
            "x-token": tok,
            "x-qen": "14",
            "x-time": ts,
            "Accept-Encoding": "deflate",
            "Accept-Language": "zh-Hans-CN;q=1",
            "Content-Type": "application/Json",
            "User-Agent": st.tplUa || CMCC_APP_UA,
            "Cookie": "JSESSIONID=" + jsid + "; UID=placeholder"
        },
        body: payload
    });
    var dec = cmccAesDecStr(res.body, CMCC_RESP_KEY, CMCC_REQ_IV);
    var obj = null;
    try { obj = JSON.parse(dec || ""); } catch (e) {}
    if (!obj) throw new Error("自动登录返回无法解密（HTTP " + res.statusCode + "）");
    var code = String(obj.retCode || "");
    if (code !== "000000") {
        var block = 0;
        if (code === "214100") block = 2 * 3600 * 1000;
        else if (code === "214103") block = 24 * 3600 * 1000;
        else if (code === "213245") block = 2 * 3600 * 1000;
        else if (code === "233031") block = 10 * 60 * 1000;
        else if (code === "420000") block = 2 * 3600 * 1000;
        if (block) {
            st.blockedUntil = Date.now() + block;
            st.blockedCode = code;
            cmccSave(st);
        }
        throw new Error("自动登录失败：" + code + " " + (obj.retDesc || ""));
    }
    var at = cmccAppTokenFromHeaders(res.headers);
    if (!at) throw new Error("自动登录未返回新的 App 会话");
    st.appToken = at;
    st.appTokenAt = Date.now();
    st.blockedUntil = 0;
    st.blockedCode = "";
    cmccSave(st);
    cmccLog("已自动刷新 App CK");
    return at;
}

async function cmccEstablish(st, force) {
    var now = Date.now();
    if (!force && st.h5Cookie && st.referer && now - Number(st.h5At || 0) < 20 * 60 * 1000) {
        return { cookie: st.h5Cookie, referer: st.referer };
    }
    var lp = await cmccGetLoginPage(st);
    var resp = null;
    if (st.jwt) {
        resp = await cmccPostLogin(st, lp, "jwt", st.jwt);
        if (resp.code !== "SUCCESS") resp = null;
    }
    if (!resp && st.appToken) {
        resp = await cmccPostLogin(st, lp, "token", st.appToken);
        if (resp.code !== "SUCCESS") resp = null;
    }
    if (!resp) {
        var fresh = await cmccMint(st);
        resp = await cmccPostLogin(st, lp, "token", fresh);
        if (resp.code !== "SUCCESS") throw new Error("App 登录失败：" + (resp.code || "") + " " + (resp.msg || ""));
    }
    var data = resp.data || {};
    if (!data.url) throw new Error("登录响应缺少活动页地址");
    if (data.jwt) {
        st.jwt = String(data.jwt);
        st.jwtAt = now;
    }
    var curUrl = data.url;
    var map = {};
    var finalUrl = data.url;
    for (var hop = 0; hop < 5; hop++) {
        if (!/^https:\/\/wx\.10086\.cn\//i.test(curUrl)) throw new Error("登录跳转地址异常");
        var res = await cmccFetch({
            url: curUrl,
            method: "GET",
            autoRedirect: false,
            headers: {
                "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                "Accept-Language": "zh-CN,zh-Hans;q=0.9",
                "User-Agent": st.h5Ua || CMCC_H5_UA
            }
        });
        if (res.statusCode < 200 || res.statusCode >= 400) throw new Error("活动页 HTTP " + res.statusCode);
        var hopMap = cmccCookieMap(cmccHeader(res.headers, "set-cookie"));
        Object.keys(hopMap).forEach(function (k) { map[k] = hopMap[k]; });
        finalUrl = curUrl;
        if (map.QWHD_SESSION_TOKEN) break;
        var loc = cmccHeader(res.headers, "location");
        if (res.statusCode >= 300 && res.statusCode < 400 && loc) {
            if (/^https?:\/\//i.test(loc)) curUrl = loc;
            else if (loc.charAt(0) === "/") curUrl = CMCC_BASE + loc;
            else break;
        } else {
            break;
        }
    }
    if (!map.QWHD_SESSION_TOKEN) throw new Error("活动会话未下发 QWHD_SESSION_TOKEN");
    var parts = [];
    if (map.qwhd_center_router) parts.push("qwhd_center_router=" + map.qwhd_center_router);
    if (map.yx) parts.push("yx=" + map.yx);
    parts.push("QWHD_SESSION_TOKEN=" + map.QWHD_SESSION_TOKEN);
    st.h5Cookie = parts.join("; ");
    st.h5Token = map.QWHD_SESSION_TOKEN;
    st.h5At = now;
    st.referer = finalUrl;
    cmccSave(st);
    cmccLog("活动 CK 已刷新");
    cmccLearnParams("", finalUrl);
    return { cookie: st.h5Cookie, referer: finalUrl };
}

async function cmccMarkApi(st, session, path, body) {
    var res = await cmccFetch({
        url: CMCC_BASE + "/" + CMCC_HUB + "/api/mark/" + path,
        method: "POST",
        headers: {
            "Accept": "*/*",
            "Content-Type": "application/json;charset=UTF-8",
            "Origin": CMCC_BASE,
            "Referer": session.referer,
            "login-check": "1",
            "x-requested-with": "XMLHttpRequest",
            "Accept-Language": "zh-CN,zh-Hans;q=0.9",
            "User-Agent": st.h5Ua || CMCC_H5_UA,
            "Cookie": session.cookie
        },
        body: JSON.stringify(body || {})
    });
    if (res.statusCode < 200 || res.statusCode >= 300) throw new Error("接口 HTTP " + res.statusCode);
    var json = null;
    try { json = JSON.parse(res.body || ""); } catch (e) {}
    if (!json) throw new Error("接口返回无法解析");
    var map = cmccCookieMap(cmccHeader(res.headers, "set-cookie"));
    if (map.QWHD_SESSION_TOKEN) {
        var parts = [];
        if (map.qwhd_center_router) parts.push("qwhd_center_router=" + map.qwhd_center_router);
        if (map.yx) parts.push("yx=" + map.yx);
        parts.push("QWHD_SESSION_TOKEN=" + map.QWHD_SESSION_TOKEN);
        st.h5Cookie = parts.join("; ");
        st.h5Token = map.QWHD_SESSION_TOKEN;
        st.h5At = Date.now();
        cmccSave(st);
        if (session) session.cookie = st.h5Cookie;
    }
    return json;
}

function cmccStoredSession(st) {
    if (st && st.h5Cookie && st.referer) return { cookie: st.h5Cookie, referer: st.referer };
    return null;
}

function cmccSignedToday(data, today) {
    var list = data && Array.isArray(data.markstatus) ? data.markstatus : [];
    for (var i = 0; i < list.length; i++) {
        if (String(list[i].date) === today && (String(list[i].status) === "1" || String(list[i].status) === "2")) return true;
    }
    return false;
}

function cmccMarkOk(mark) {
    return !!mark && (mark.code === "SUCCESS" || mark.status === "HAVE_MARKED" || /已签/.test(String(mark.msg || "")));
}

function cmccMarkError(mark) {
    if (!mark) return "无返回";
    return ((mark.code || "") + " " + (mark.status || "") + " " + (mark.msg || "")).trim() || "无返回";
}

async function cmccSafeMark(st, session, path, body) {
    try {
        return await cmccMarkApi(st, session, path, body);
    } catch (e) {
        var msg = cmccError(e);
        return { code: /HTTP (401|403)/.test(msg) ? "__AUTH__" : "__ERR__", msg: msg };
    }
}


/* fflate 0.8.2, unzlibSync (https://github.com/101arrowz/fflate)
MIT License

Copyright (c) 2023 Arjun Barrett

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
*/
var CmccZlib=(()=>{var k=Object.defineProperty;var yr=Object.getOwnPropertyDescriptor;var wr=Object.getOwnPropertyNames;var mr=Object.prototype.hasOwnProperty;var xr=(r,n)=>{for(var t in n)k(r,t,{get:n[t],enumerable:!0})},zr=(r,n,t,a)=>{if(n&&typeof n=="object"||typeof n=="function")for(let e of wr(n))!mr.call(r,e)&&e!==t&&k(r,e,{get:()=>n[e],enumerable:!(a=yr(n,e))||a.enumerable});return r};var Ar=r=>zr(k({},"__esModule",{value:!0}),r);var Lr={};xr(Lr,{unzlibSync:()=>ur});var h=Uint8Array,S=Uint16Array,Mr=Int32Array,er=new h([0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0,0,0,0]),ir=new h([0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13,0,0]),Sr=new h([16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]),ar=function(r,n){for(var t=new S(31),a=0;a<31;++a)t[a]=n+=1<<r[a-1];for(var e=new Mr(t[30]),a=1;a<30;++a)for(var c=t[a];c<t[a+1];++c)e[c]=c-t[a]<<5|a;return{b:t,r:e}},or=ar(er,2),sr=or.b,Ur=or.r;sr[28]=258,Ur[258]=28;var fr=ar(ir,0),Fr=fr.b,$r=fr.r,j=new S(32768);for(o=0;o<32768;++o)g=(o&43690)>>1|(o&21845)<<1,g=(g&52428)>>2|(g&13107)<<2,g=(g&61680)>>4|(g&3855)<<4,j[o]=((g&65280)>>8|(g&255)<<8)>>1;var g,o,I=(function(r,n,t){for(var a=r.length,e=0,c=new S(n);e<a;++e)r[e]&&++c[r[e]-1];var y=new S(n);for(e=1;e<n;++e)y[e]=y[e-1]+c[e-1]<<1;var p;if(t){p=new S(1<<n);var z=15-n;for(e=0;e<a;++e)if(r[e])for(var U=e<<4|r[e],w=n-r[e],i=y[r[e]-1]++<<w,s=i|(1<<w)-1;i<=s;++i)p[j[i]>>z]=U}else for(p=new S(a),e=0;e<a;++e)r[e]&&(p[e]=j[y[r[e]-1]++]>>15-r[e]);return p}),Z=new h(288);for(o=0;o<144;++o)Z[o]=8;var o;for(o=144;o<256;++o)Z[o]=9;var o;for(o=256;o<280;++o)Z[o]=7;var o;for(o=280;o<288;++o)Z[o]=8;var o,hr=new h(32);for(o=0;o<32;++o)hr[o]=5;var o;var Dr=I(Z,9,1);var Tr=I(hr,5,1),W=function(r){for(var n=r[0],t=1;t<r.length;++t)r[t]>n&&(n=r[t]);return n},u=function(r,n,t){var a=n/8|0;return(r[a]|r[a+1]<<8)>>(n&7)&t},Y=function(r,n){var t=n/8|0;return(r[t]|r[t+1]<<8|r[t+2]<<16)>>(n&7)},Cr=function(r){return(r+7)/8|0},Ir=function(r,n,t){return(n==null||n<0)&&(n=0),(t==null||t>r.length)&&(t=r.length),new h(r.subarray(n,t))};var Zr=["unexpected EOF","invalid block type","invalid length/literal","invalid distance","stream finished","no stream handler",,"no callback","invalid UTF-8 data","extra field too long","date not in range 1980-2099","filename too long","stream finishing","invalid zip data"],l=function(r,n,t){var a=new Error(n||Zr[r]);if(a.code=r,Error.captureStackTrace&&Error.captureStackTrace(a,l),!t)throw a;return a},Br=function(r,n,t,a){var e=r.length,c=a?a.length:0;if(!e||n.f&&!n.l)return t||new h(0);var y=!t,p=y||n.i!=2,z=n.i;y&&(t=new h(e*3));var U=function(rr){var nr=t.length;if(rr>nr){var tr=new h(Math.max(nr*2,rr));tr.set(t),t=tr}},w=n.f||0,i=n.p||0,s=n.b||0,x=n.l,B=n.d,F=n.m,D=n.n,G=e*8;do{if(!x){w=u(r,i,1);var O=u(r,i+1,3);if(i+=3,O)if(O==1)x=Dr,B=Tr,F=9,D=5;else if(O==2){var P=u(r,i,31)+257,J=u(r,i+10,15)+4,K=P+u(r,i+5,31)+1;i+=14;for(var T=new h(K),$=new h(19),f=0;f<J;++f)$[Sr[f]]=u(r,i+f*3,7);i+=J*3;for(var Q=W($),lr=(1<<Q)-1,vr=I($,Q,1),f=0;f<K;){var V=vr[u(r,i,lr)];i+=V&15;var v=V>>4;if(v<16)T[f++]=v;else{var A=0,E=0;for(v==16?(E=3+u(r,i,3),i+=2,A=T[f-1]):v==17?(E=3+u(r,i,7),i+=3):v==18&&(E=11+u(r,i,127),i+=7);E--;)T[f++]=A}}var X=T.subarray(0,P),m=T.subarray(P);F=W(X),D=W(m),x=I(X,F,1),B=I(m,D,1)}else l(1);else{var v=Cr(i)+4,q=r[v-4]|r[v-3]<<8,L=v+q;if(L>e){z&&l(0);break}p&&U(s+q),t.set(r.subarray(v,L),s),n.b=s+=q,n.p=i=L*8,n.f=w;continue}if(i>G){z&&l(0);break}}p&&U(s+131072);for(var cr=(1<<F)-1,pr=(1<<D)-1,H=i;;H=i){var A=x[Y(r,i)&cr],M=A>>4;if(i+=A&15,i>G){z&&l(0);break}if(A||l(2),M<256)t[s++]=M;else if(M==256){H=i,x=null;break}else{var d=M-254;if(M>264){var f=M-257,C=er[f];d=u(r,i,(1<<C)-1)+sr[f],i+=C}var N=B[Y(r,i)&pr],R=N>>4;N||l(3),i+=N&15;var m=Fr[R];if(R>3){var C=ir[R];m+=Y(r,i)&(1<<C)-1,i+=C}if(i>G){z&&l(0);break}p&&U(s+131072);var b=s+d;if(s<m){var _=c-m,gr=Math.min(m,b);for(_+s<0&&l(3);s<gr;++s)t[s]=a[_+s]}for(;s<b;++s)t[s]=t[s-m]}}n.l=x,n.p=H,n.b=s,n.f=w,x&&(w=1,n.m=F,n.d=B,n.n=D)}while(!w);return s!=t.length&&y?Ir(t,0,s):t.subarray(0,s)};var Er=new h(0);var Gr=function(r,n){return((r[0]&15)!=8||r[0]>>4>7||(r[0]<<8|r[1])%31)&&l(6,"invalid zlib data"),(r[1]>>5&1)==+!n&&l(6,"invalid zlib data: "+(r[1]&32?"need":"unexpected")+" dictionary"),(r[1]>>3&4)+2};function ur(r,n){return Br(r.subarray(Gr(r,n&&n.dictionary),-4),{i:2},n&&n.out,n&&n.dictionary)}var Or=typeof TextDecoder!="undefined"&&new TextDecoder,qr=0;try{Or.decode(Er,{stream:!0}),qr=1}catch(r){}return Ar(Lr);})();

const LX_KEY = "cmcc_lingxi_v36";
const LX_LOCK = "cmcc_lingxi_run_v36";

function cmccRedact(value) {
    return String(value || "").replace(/https?:\/\/[^\s，；]+/g, "[链接]")
        .replace(/(?:cookie|token|jwt|jsessionid|authorization)\s*[:=]\s*\S+/ig, "[已隐藏]")
        .replace(/\d{11,}|[0-9a-zA-Z_+=%-]{32,}/g, "***").slice(0, 650);
}

function lxEnabled() {
    if (typeof $argument === "undefined" || $argument == null) return true;
    var arg = $argument;
    if (typeof arg === "string" && /^\s*\{/.test(arg)) {
        try { arg = JSON.parse(arg); } catch (_) { return false; }
    }
    var flag = typeof arg === "object" && arg ? arg.auto_activate : arg;
    return /^(true|1|on)$/i.test(String(flag));
}

function lxRead(key) {
    try { return JSON.parse(cmccRead(key) || "{}") || {}; } catch (_) { return {}; }
}

function lxSave(record) {
    var raw = JSON.stringify(record);
    cmccWrite(raw, LX_KEY);
    if (cmccRead(LX_KEY) !== raw) throw new Error("无法保存发券记录，请在 App 内核对");
}

async function cmccRunOnce() {
    var now = Date.now(), lock = lxRead(LX_LOCK);
    if (lock.until > now && lock.until <= now + 120000) {
        cmccLog("已有签到任务运行中，本次跳过");
        return;
    }
    var mine = JSON.stringify({until: now + 120000, id: cmccUuid()});
    cmccWrite(mine, LX_LOCK);
    if (cmccRead(LX_LOCK) !== mine) throw new Error("任务正在运行或本地存储不可用");
    try { await cmccTask(); }
    finally { if (cmccRead(LX_LOCK) === mine) cmccWrite("{}", LX_LOCK); }
}

function lxList(v) { return Array.isArray(v) ? v : []; }

function lxEntry(url) {
    var s = String(url || "").replace(/&amp;/g, "&");
    var path = /^https:\/\/wx\.10086\.cn\/qwhdhub\/diy-client\/(\d{6,16})\/?\?([^#\s]+)$/.exec(s);
    if (!path) return "";
    var code = /(?:^|&)A_C_CODE=([A-Za-z0-9_-]{1,80})(?:&|$)/.exec(path[2]);
    return code ? CMCC_BASE + "/qwhdhub/diy-client/" + path[1] + "?A_C_CODE=" + code[1] : "";
}

function lxCatalog(data) {
    return lxList(data.accumulateTaskInfo).concat(lxList(data.myTaskInfo)).filter(function (x) {
        return x && x.prize && /需激活/.test(x.prize.name || "");
    });
}

function lxChooseEntry(items, day, direct) {
    if (direct) return lxEntry(direct);
    var sameDay = items.filter(function (x) { return Number(x.num) === day; });
    var urls = (sameDay.length ? sameDay : items).map(function (x) { return lxEntry(x.prize.useUrl); });
    return urls.length && urls.every(function (u) { return u && u === urls[0]; }) ? urls[0] : "";
}

function lxOwner(st) {
    var account = cmccStatePhone(st) || (st.base && st.base.userCheckId);
    return account ? cmMd5("cmcc_lingxi:" + account) : "current";
}

function lxPending(st, today, day, rewards, items) {
    var owner = lxOwner(st);
    var old = lxRead(LX_KEY);
    if (old.date === today && old.owner === owner && old.day === day) {
        if (!old.entry && !old.invalidEntry && old.phase === "pending") old.entry = lxChooseEntry(items, day);
        return old;
    }
    var match = rewards.find(function (r) {
        var m = /(\d+)\s*签/.exec(r.name || "");
        return /需激活/.test(r.name) && (!m || Number(m[1]) === day);
    });
    // 从同一天的旧版运行结果迁移待办，不能仅凭未来几天的活动链接触发发券。
    if (!match && st.lastDate === today) {
        var prev = String(st.lastResult || "").split(/[；\n]/).find(function (s) {
            return new RegExp("(^|\\D)" + day + "签.*需激活").test(s);
        });
        if (prev) match = { name: prev };
    }
    if (!match || !Number.isInteger(day) || day < 1 || day > 31) return null;
    var entry = lxChooseEntry(items, day, match.useUrl);
    return {date: today, owner: owner, day: day, phase: "pending", name: cmccRedact(match.name),
        entry: entry, invalidEntry: !!match.useUrl && !entry};
}

function lxCheck(ok, msg) { if (!ok) throw new Error(msg); }

function lxPageData(raw) {
    if (typeof raw === "object" && raw) return raw;
    lxCheck(typeof raw === "string" && raw.length < 600000, "活动页面配置缺失");
    if (/^\s*\{/.test(raw)) return JSON.parse(raw);
    var bytes = cmB64Dec(raw);
    lxCheck(bytes && bytes.length > 6, "活动配置编码异常");
    var unpacked = CmccZlib.unzlibSync(bytes, {out: new Uint8Array(1024 * 1024)});
    lxCheck(unpacked.length < 1024 * 1024, "活动配置过大");
    return JSON.parse(cmUtf8Dec(unpacked));
}

function lxInTime(info) {
    var start = String(info.startAt || "").replace(/\D/g, "");
    var end = String(info.finishAt || "").replace(/\D/g, "");
    var now = new Date(Date.now() + 28800000).toISOString().replace(/\D/g, "").slice(0, 14);
    return start.length === 14 && end.length === 14 && start <= now && now <= end;
}

function lxResolve(info, record) {
    var a = info.templateActivity || {};
    lxCheck(a.activityName === "灵犀超级加倍" && a.state === "RUNNING" && lxInTime(a), "活动已结束或规则已变更");
    lxCheck(record.entry === lxEntry(CMCC_BASE + "/qwhdhub/diy-client/" + a.code +
        "?A_C_CODE=" + ((info.extendProps || {}).A_C_CODE || "")), "活动入口与配置不符");
    var methods = lxList(info.playMethodInfos).filter(function (p) {
        return p.actPlayMethod && p.actPlayMethod.name === "好礼直送";
    });
    lxCheck(methods.length === 1, "无法确定唯一的好礼直送组件");
    var method = methods[0], id = method.actPlayMethod.componentId;
    lxCheck(/^[A-Za-z0-9_-]{5,80}$/.test(id) && method.activity && lxInTime(method.activity) &&
        method.activity.name === a.activityName, "发券组件无效或不在活动期");
    var page = lxPageData(info.activityPageConfigJson);
    var element = lxList((lxList(page.pages)[0] || {}).elements).find(function (x) {
        return x.componentName === "giftDelivery" && x.elementId === id;
    });
    lxCheck(element && element.pluginProps, "活动页与发券组件不匹配");
    var pool = "签" + record.day + "天奖池";
    var amount = String(record.name).replace(/\s/g, "").match(/\d+(?:\.\d+)?(?:MB|GB|元)/i);
    var prizes = lxList((method.actLotteryLogicInfo || {}).prizes).filter(function (x) {
        return x.pool === pool && x.name && /流量券|话费兑换券/.test(x.name) &&
            (!amount || x.name.replace(/\s/g, "").toUpperCase().includes(amount[0].toUpperCase()));
    });
    lxCheck(prizes.length, "未匹配当日签到奖池或面额");
    return {id: id, template: a, activity: method.activity, groups: page.customerConfig,
        props: element.pluginProps, pool: pool, prizes: prizes};
}

function lxCookie(cookie, changes) {
    var fields = ["qwhd_center_router", "yx", "QWHD_SESSION_TOKEN"], values = {};
    String(cookie || "").split(/;\s*/).forEach(function (pair) {
        var pos = pair.indexOf("="), k = pair.slice(0, pos);
        if (pos > 0 && fields.indexOf(k) >= 0) values[k] = pair.slice(pos + 1);
    });
    fields.forEach(function (k) { if (changes && changes[k]) values[k] = changes[k]; });
    lxCheck(values.QWHD_SESSION_TOKEN, "活动登录已失效");
    return fields.filter(function (k) { return values[k]; }).map(function (k) {
        return k + "=" + values[k];
    }).join("; ");
}

async function lxRequest(ctx, path, method, body) {
    var session = ctx.session;
    var headers = {"Accept": "*/*", "User-Agent": ctx.st.h5Ua || CMCC_H5_UA,
        "Cookie": lxCookie(session.cookie), "Referer": ctx.record.entry};
    var page = method === "PAGE";
    if (!page) {
        headers["Content-Type"] = "application/json";
        headers["login-check"] = "1";
    } else {
        headers.Accept = "text/html,application/xhtml+xml,*/*";
        headers.Referer = String(session.referer).split("?")[0];
    }
    var opt = {url: page ? ctx.record.entry : CMCC_BASE + "/qwhdhub/" + path,
        method: page ? "GET" : method, autoRedirect: false, headers: headers};
    if (method === "POST") {
        headers.Origin = CMCC_BASE;
        opt.body = JSON.stringify(body || {});
    }
    var res = await cmccFetch(opt);
    var update = cmccCookieMap(cmccHeader(res.headers, "set-cookie"));
    session.cookie = lxCookie(session.cookie, update);
    if (update.QWHD_SESSION_TOKEN) {
        ctx.st.h5Cookie = session.cookie;
        ctx.st.h5Token = update.QWHD_SESSION_TOKEN;
        ctx.st.h5At = Date.now();
    }
    var json;
    try { if (!page) json = JSON.parse(res.body); } catch (_) {}
    if (res.statusCode === 401 || (page && /^https?:\/\/wx\.10086\.cn\/qwhdsso\/login/.test(cmccHeader(res.headers, "location"))) ||
        (json && json.code === "GOTO_LOGIN")) {
        var error = new Error("活动登录已失效");
        error.auth = true;
        throw error;
    }
    lxCheck(res.statusCode === 200, "活动接口返回 HTTP " + res.statusCode);
    if (page) return;
    lxCheck(json && json.code === "SUCCESS" && json.success !== false && json.data != null,
        "活动未确认成功" + (json && /^[A-Z0-9_]{1,40}$/.test(json.code) ? "（" + json.code + "）" : ""));
    return json.data;
}

async function lxEligibility(ctx, cfg) {
    var user = await lxRequest(ctx, "user/info", "GET");
    var a = cfg.template, props = cfg.props;
    lxCheck(user.channel === "app" && !user.preview && user.is10086Black === false &&
        String(user.activityId) === String(a.code), "当前账号或活动渠道不符合条件");
    function allowed(list, value) {
        return !list || String(list).split(",").some(function (x) { return x === "000" || x === String(value); });
    }
    lxCheck(allowed(a.accessChannels, user.channel) && allowed(a.provs, user.provinceCode) &&
        allowed(a.cityCodes, user.cityCode) && (!props.enableSpecificChannel ||
        lxList(props.channel).indexOf(user.channel) >= 0), "当前地区或活动渠道不符合条件");
    // 只识别本期页面的正反两组资格条件，其他规则交由 App 处理。
    var groups = cfg.groups;
    lxCheck(Array.isArray(groups) && groups.length === 2 && groups[0].listType === 3 &&
        groups[1].listType === 4 && groups[0].customerId && groups[0].customerId === groups[1].customerId &&
        groups.every(function (g) { return g.customerType === 3 && g.customerName === "全网活动统一黑名单"; }),
        "活动资格规则已变化");
    var body = groups.map(function (g) {
        return {listType: g.listType, customerGroup: {customerId: g.customerId,
            customerName: g.customerName, customerType: g.customerType}};
    });
    var filtered = await lxRequest(ctx, "customerGroup/filter", "POST", body);
    lxCheck(Array.isArray(filtered) && filtered.length === 1 && filtered[0].listType === 4 &&
        filtered[0].index === 1 && filtered[0].customerGroup &&
        filtered[0].customerGroup.customerId === groups[1].customerId, "活动资格未确认");
}

function lxConfirm(record, cfg, results) {
    var actual = lxList(results).find(function (i) {
        return String(i.winAt || "").slice(0, 10).replace(/-/g, "") === record.date &&
            String(i.templateActivityCode) === String(cfg.template.code) &&
            String(i.activityId) === String(cfg.activity.code) && i.prizePool === cfg.pool &&
            i.orderNumber && !i.prizeNoStock && cfg.prizes.some(function (p) {
                return p.name === i.prizeName && String(p.stockId) === String(i.prizeId);
            });
    });
    if (!actual) return false;
    record.phase = "confirmed";
    record.issued = cmccRedact(actual.prizeName);
    lxSave(record);
    return true;
}

async function lxActivate(ctx) {
    var record = ctx.record;
    lxCheck(record.entry && lxEntry(record.entry) === record.entry, "未找到唯一的官方激活入口");
    var code = record.entry.split("/diy-client/")[1].split("?")[0];
    await lxRequest(ctx, "", "PAGE");
    var info = await lxRequest(ctx, "diyActivity/info/" + code, "GET");
    var cfg = lxResolve(info, record);
    await lxEligibility(ctx, cfg);
    var base = "diyLottery/";
    var remain = await lxRequest(ctx, base + "period/remain/" + cfg.id, "POST");
    lxCheck(remain.remain === 0 || remain.remain === 1, "领取次数异常");
    var confirmed = false;
    if (record.phase === "pending" && remain.remain === 1 && remain.winRemain !== 0) {
        lxCheck(cmccToday() === record.date && lxInTime(cfg.template) && lxInTime(cfg.activity), "已过当日激活时间");
        var live = lxRead(LX_KEY);
        lxCheck(live.date === record.date && live.owner === record.owner && live.phase === "pending" &&
            live.day === record.day && lxOwner(cmccLoad()) === record.owner, "账号或领奖状态已变化");
        record.phase = "submitted";
        lxSave(record);
        try {
            var issued = await lxRequest(ctx, base + "lotterySafely/" + cfg.id, "GET");
            confirmed = lxConfirm(record, cfg, issued);
        } catch (_) {
            cmccLog("激活结果不明确，仅查询发券记录");
        }
    }
    if (!confirmed) {
        var last = await lxRequest(ctx, base + "queryLast/" + cfg.id, "GET");
        lxCheck(lxConfirm(record, cfg, last), "未查到匹配的当日发券记录");
    }
    return "灵犀已发券 · " + record.issued + "，请在「我的卡券」中查看和使用";
}

async function lxHandle(st, session, record, refresh) {
    if (record.phase === "confirmed") return "今日灵犀已发券 · " + record.issued;
    lxSave(record);
    if (!lxEnabled()) return "未开启自动激活，请于今天 24 点前前往灵犀";
    var ctx = {record: record, session: session, st: st};
    try { return await lxActivate(ctx); }
    catch (e) {
        if (!e.auth || record.phase !== "pending") throw e;
        ctx.session = await refresh();
        return await lxActivate(ctx);
    }
}

async function cmccTask() {
    var st = cmccLoad();
    cmccEnsureBase(st);
    if (!cmccStoredSession(st) && !st.jwt && !st.appToken && !st.tpl) {
        cmccNotify("尚未获取 CK", "请打开中国移动 App → 我的 → 签到有礼，进入签到页一次后自动获取");
        return;
    }
    var today = cmccToday();
    var lines = [];
    var session = cmccStoredSession(st);
    var refreshed = false;

    async function refresh() {
        refreshed = true;
        session = await cmccEstablish(st, true);
        return session;
    }

    async function status() {
        if (!session) await refresh();
        return await cmccSafeMark(st, session, "mark31/markstatus", {});
    }

    function accOf(d) {
        return d && d.userinfo && d.userinfo.accumulateTimes != null ? d.userinfo.accumulateTimes : "?";
    }

    var stResp = await status();
    if (stResp && stResp.code === "__ERR__") throw new Error("查询签到状态失败：" + cmccMarkError(stResp));
    if (!stResp || stResp.code !== "SUCCESS") {
        if (!refreshed) {
            cmccLog("现有 CK 失效，刷新 CK 后重试");
            await refresh();
            stResp = await status();
        }
        if (!stResp || stResp.code !== "SUCCESS") throw new Error("查询签到状态失败：" + cmccMarkError(stResp));
    }
    var data = stResp.data || {};
    var items = lxCatalog(data), rewards = [];
    var acc = accOf(data);
    if (cmccSignedToday(data, today)) {
        lines.push("今日已签到（累计 " + acc + " 天）");
    } else {
        var mark = await cmccSafeMark(st, session, "mark31/domark", { date: today });
        if (!cmccMarkOk(mark)) {
            var probe = await cmccSafeMark(st, session, "mark31/markstatus", {});
            if (probe && probe.code === "SUCCESS") {
                data = probe.data || data;
                acc = accOf(data);
                if (cmccSignedToday(data, today)) {
                    mark = { code: "SUCCESS", status: "HAVE_MARKED", msg: "已签", data: data };
                } else {
                    throw new Error("签到失败：" + cmccMarkError(mark));
                }
            } else if (!refreshed && probe && probe.code !== "__ERR__") {
                cmccLog("签到失败且 CK 失效，刷新 CK 后重试");
                await refresh();
                var chk = await cmccSafeMark(st, session, "mark31/markstatus", {});
                if (chk && chk.code === "SUCCESS") {
                    data = chk.data || data;
                    acc = accOf(data);
                }
                if (!chk || chk.code !== "SUCCESS") throw new Error("登录刷新后无法确认签到状态");
                if (cmccSignedToday(data, today)) {
                    mark = { code: "SUCCESS", status: "HAVE_MARKED", msg: "已签", data: data };
                } else {
                    mark = await cmccSafeMark(st, session, "mark31/domark", { date: today });
                }
            } else {
                throw new Error("签到失败：" + cmccMarkError(mark));
            }
        }
        if (!cmccMarkOk(mark)) throw new Error("签到失败：" + cmccMarkError(mark));
        var again = await cmccSafeMark(st, session, "mark31/markstatus", {});
        if (again && again.code === "SUCCESS") {
            data = again.data || data;
            acc = accOf(data);
        } else if (mark && mark.data && Array.isArray(mark.data.taskAwardChance)) {
            data.taskAwardChance = mark.data.taskAwardChance;
        }
        if (mark.status === "HAVE_MARKED") {
            lines.push("今日已签到（累计 " + acc + " 天）");
        } else {
            var prize = mark.data && mark.data.markPrize && mark.data.markPrize.name ? mark.data.markPrize.name : "";
            if (prize) rewards.push(mark.data.markPrize);
            lines.push("签到成功（累计 " + acc + " 天）" + (prize ? "，获得：" + prize : ""));
        }
    }
    items = items.concat(lxCatalog(data));
    var chances = Array.isArray(data.taskAwardChance) ? data.taskAwardChance : [];
    for (var j = 0; j < chances.length; j++) {
        var t = chances[j] || {};
        if (!t.id) continue;
        if (cmccToday() !== today) break;
        var r = await cmccSafeMark(st, session, "mark31/taskAward/" + encodeURIComponent(String(t.id)), {});
        var pn = r && r.data && r.data.prizeName ? r.data.prizeName : "";
        if (r && r.code === "SUCCESS" && pn) {
            rewards.push({name: pn, useUrl: r.data.useUrl || (r.data.prize || {}).useUrl});
            lines.push("签到奖励 · " + pn);
            // 先存待办，后续任务网络超时也可以从已签到分支继续。
            var pending = lxPending(st, today, Number(acc), rewards, items);
            if (pending && pending.phase === "pending") {
                try { lxSave(pending); } catch (_) { cmccLog("待办保存失败，将在激活前重新确认存储状态"); }
            }
        }
        else lines.push("领奖 " + t.id + "：" + ((r && (r.msg || r.status || r.code)) || "失败"));
        if (j + 1 < chances.length) await cmccSleep(1200);
    }
    try {
        var rec = lxPending(st, today, Number(acc), rewards, items);
        if (rec && cmccToday() === today) {
            lines.push(await lxHandle(st, session, rec, refresh));
        } else if (rewards.some(function (x) { return /需激活/.test(x.name); })) {
            lines.push("未匹配当日激活信息，请在 App 内核对");
        }
    } catch (e) {
        lines.push("灵犀发券待核对 · " + cmccRedact(cmccError(e)).slice(0, 90) +
            "。请在今日 24 点前查看我的卡券，未领到可前往灵犀");
    }
    st.lastRun = new Date().toISOString();
    st.lastDate = today;
    st.lastResult = cmccRedact(lines.join("；"));
    if (lxOwner(cmccLoad()) === lxOwner(st)) cmccSave(st);
    cmccLog(lines.join(" | "));
    if (lines.length === 1) cmccNotify(lines[0], "");
    else cmccNotify(lines[0], lines.slice(1).join("\n"));
}

function cmccRewrite() {
    if (typeof $response !== "undefined" && $response) {
        cmccOnResponse();
        return;
    }
    if (typeof $request !== "undefined" && $request) {
        var url = $request.url || "";
        if (/\/qwhdsso\/appTokenLogin/i.test(url) || /\/biz-orange\/LN\/.+\/autoLogin/i.test(url)) cmccOnRequestBody();
        else if (/\/qwhdhub\/api\/mark\//.test(url)) cmccOnRequestHeader();
    }
}

if (typeof $request === "undefined" && typeof $response === "undefined") {
    cmccRunOnce().catch(function (err) {
        var msg = cmccError(err);
        cmccLog("任务失败：" + msg);
        if (/CK|登录|会话|sid|风控|模板|App/.test(msg)) {
            cmccNotify("CK 已失效，请重新获取", msg + "\n请打开中国移动 App → 我的 → 签到有礼 进入签到页一次");
        } else {
            cmccNotify("签到失败", msg.slice(0, 160));
        }
    }).then(function () { $done(); }, function () { $done(); });
} else {
    try { cmccRewrite(); } catch (e) { cmccLog("CK 捕获失败：" + cmccError(e)); }
    $done({});
}
