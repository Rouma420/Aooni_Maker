// ==========================================================
// 基本設定・定数・画面（ステージ／キャンバス）
// ==========================================================

const TILE = 48, VIEW_W = 11, SPEED = 4, HALF = TILE / 2, R = 60, LMAX = 8, UNDER = 8, LIM = 1048575, MAXSZ = 200, DEFSZ = 20;
const $ = id => document.getElementById(id);
const cv = $('game'), ctx = cv.getContext('2d');
let viewW = VIEW_W;
// ゲーム画面は常に 9:18（縦長）。外側は青いグリッド背景
const STG = { x: 0, y: 0, w: 0, h: 0 };
function calcStage() {
  const W = window.innerWidth, H = window.innerHeight;
  const w = Math.floor(Math.min(W, H / 2)), h = w * 2;
  STG.w = w;
  STG.h = h;
  STG.x = Math.floor((W - w) / 2);
  STG.y = Math.floor((H - h) / 2);
  const st = $('stage').style;
  st.setProperty('--sx', STG.x + 'px');
  st.setProperty('--sy', STG.y + 'px');
  st.setProperty('--sw', w + 'px');
  st.setProperty('--sh', h + 'px');
  document.documentElement.style.setProperty('--sw', w + 'px');
  document.documentElement.style.setProperty('--sh', h + 'px');
}
calcStage();
addEventListener('resize', calcStage);
function resize() {
  const s = STG.w / (viewW * TILE);
  cv.width = viewW * TILE;
  cv.height = Math.ceil(STG.h / s);
  cv.style.width = STG.w + 'px';
  cv.style.height = (cv.height * s) + 'px';
}
addEventListener('resize', resize);
resize();
// ==========================================================
// ゲーム全体の状態（プレイヤー・弾幕・モード・スキン）
// ==========================================================

let oniSk = null, dmSk = null;
const bullets = [];
let dmT = 0, dmV = 0, dmSnds = [], ltSnds = [];
const dm = { on: false, n: 16, i: 1.5, s: 4, snd: '', lt: false, ln: 8, lc: '#ff0', li: 1.5, lf: true, ls: '' };
const LT_COLORS = ['#f00', '#f50', '#fa0', '#ff0', '#af0', '#0f0', '#0fa', '#0ff', '#0af', '#05f', '#00f', '#50f', '#a0f', '#f0f', '#f0a', '#000', '#fff'];
const LT_WARN = 1000, LT_FLASH = 800, LT_R = 5, LT_CYCLE = 1500, LT_SPREAD = 500, LT_FIRE = 2000, LT_KILL = 1500, LT_HIT = 500, LT_TINT = .5, LT_FAN = 200;
const strikes = [];
const DM_LIFE = 10000;
const player = { x: 0 * TILE + HALF, y: 0 * TILE + HALF, tx: 0, ty: 0, moving: false, face: 0, anim: 0 };
let slide = false, moveD = [0, 0]; // 氷の床：滑走中は操作不能
let skin = null, sheet = null, mode = 'title', pset = { speed: 4, view: 11, flip: false, dark: false, dn: 9 };
const START = 2, SNEAK = 3, ERASE = 4, GOAL = 5, GMAX = 64;
const RMAX = 64; // 部屋：1〜64個
let rmSel = 1, rmScroll = 0; // 部屋を編集で選択中の部屋番号と、番号の行のスクロール位置
const GCOL = new Array(64).fill('#fff');
let grpScroll = 0, jlScroll = 0;
const SW_HOLD = 1000;
// ==========================================================
// ギミック状態（牢屋・感圧板）・座標ヘルパー・マップサイズ
// ==========================================================

function jinit() {
  const o = new Set();
  for (let g = 1; g <= GMAX; g++)
    if (gset.jo[g - 1] === 1)
      o.add(g);
  return o;
}
const gOpen = g => openG.has(g) !== ppOn.has(g); // 感圧板は牢屋の状態を反転（最初閉じている→乗ると開く／最初開いている→乗ると閉まる）
const jailClosed = (x, y) => {
  const g = jls.get(ckey(x, y));
  return g !== undefined && !gOpen(g);
};
const KO = 1048576, KM = 2097152;
const ckey = (x, y) => (x + KO) * KM + (y + KO);
const kx = k => Math.floor(k / KM) - KO, ky = k => k % KM - KO;
const inRange = (x, y) => x >= -LIM && x <= LIM && y >= -LIM && y <= LIM;
const bx0 = () => AW == null ? -LIM : 0, bx1 = () => AW == null ? LIM : AW - 1;
const by0 = () => AH == null ? -LIM : 0, by1 = () => AH == null ? LIM : AH - 1;
const inMap = (x, y) => x >= bx0() && x <= bx1() && y >= by0() && y <= by1();
function setMapSize(w, h) {
  AW = w;
  AH = h;
  const cut = M => M.forEach((v, k) => {
    if (!inMap(kx(k), ky(k)))
      M.delete(k);
  });
  cut(tiles);
  cut(pcol);
  cut(ocol);
  cut(pat);
  cut(goals);
  cut(sws);
  cut(sts);
  cut(pps);
  cut(jls);
  cut(jz);
  cut(ice);
  cut(dts);
  cut(slows);
  cut(rooms);
  cut(vns);
  cut(wps);
  tri.forEach(cut);
  lay.forEach(cut);
  cut(onis);
  hist.length = 0;
  updUndo();
  clampStarts();
  clampCam();
  renderEdMenu();
  saveMap();
}
// ==========================================================
// マップデータ・青鬼設定の変数
// ==========================================================

let tiles = new Map(), pcol = new Map(), ocol = new Map(), pat = new Map(), start = { x: 0, y: 0 }, starts = new Map([[ckey(0, 0), 1]]), goals = new Map(), sws = new Map(), sts = new Map(), stR = [], tapReq = false, pps = new Map(), ppOn = new Set(), ppK = new Set(), swKind = 'sw', jls = new Map(), openG = new Set(), swGrp = 1, swT = 0, swKey = null, swDone = null, swArm = true, swSess = false, swPrev = false, cleared = false, clearStart = 0, editing = false, tool = 3, ctool = 0, colMode = '', showCol = false, showPcol = false, showOcol = false, AW = DEFSZ, AH = DEFSZ, painting = false;
let oniT = 0, oniAt = 0, oniLoop = 0, oniLoopSec = 10, oniSp = [], gset = { time: 240, text: '', clr: '', img: '', jo: new Array(GMAX).fill(0) };
const SPAWN_MS = 4000, DROP_MS = 200, ONI_MAX = 200;
let survT = 0, deadStart = 0, deadShown = false;
const DEAD_MS = 2000;
const OV_ANIM_MS = 700; // 死亡・クリア演出のアニメ時間（CSSの.7sと同じ）
let onis = new Map(), onisRt = [], sysMode = '', oniTool = 'put', caught = false, oniImg = null;
const ONI_SPEED = 2, ONI_SMIN = .5, ONI_SMAX = 8;
let oniSpeed = ONI_SPEED, oniMode = 0, oniAxis = 0, oniWall = 0, oniDash = 0;
const cS = v => {
  v = Number(v);
  return Number.isFinite(v) ? Math.max(ONI_SMIN, Math.min(ONI_SMAX, v)) : ONI_SPEED;
};
const cN = (v, a, b, d) => {
  v = Number(v);
  return Number.isFinite(v) ? Math.max(a, Math.min(b, v)) : d;
};
const dsN = v => Math.round(cN(v, .5, 30, 4) * 2) / 2, dsOld = v => Math.round(cN(v, 1, 12, 3) * 1.25 * 2) / 2;
const mkOni = (p, ver) => ({ s: p.length > 2 ? cS(p[2]) : ONI_SPEED, m: p[4] === 1 ? 1 : 0, ax: p[5] === 1 ? 1 : 0, db: p[6] === 1 ? 1 : 0, dn: Math.round(cN(p[7], 1, 36, 16)), di: cN(p[8], .1, 10, 1.5), ds: ver >= 5 ? dsN(p[9]) : dsOld(p[9]), k: p.length > 10 ? String(p[10] || '') : null, w: p[11] === 1 ? 1 : 0, bk: p.length > 12 ? String(p[12] || '') : null, bs: p.length > 13 ? String(p[13] || '') : null, at: p.length > 14 ? Math.round(cN(p[14], 0, 999, 0)) : 0, lp: p.length > 15 ? Math.round(cN(p[15], 0, 999, 0)) : 0, lt: p.length > 16 ? Math.round(cN(p[16], 0, 36, 0)) : 0, lc: p.length > 17 && LT_COLORS.includes(String(p[17])) ? String(p[17]) : '#ff0', li: p.length > 18 ? cN(p[18], .5, 10, 1.5) : 1.5, lf: p.length > 19 ? (p[19] === 1 ? 1 : 0) : 1, ls: p.length > 20 ? String(p[20] || '') : '', dh: p[21] === 1 ? 1 : 0 });
// ==========================================================
// エディタ状態・レイヤー・取り消し（Undo）履歴
// ==========================================================

let lay = Array.from({ length: LMAX }, () => new Map()), mapImgs = [], curImg = 0, cl = 1, vis = new Array(LMAX).fill(true), snk = new Array(LMAX).fill(true);
let edCam = { x: 4 * TILE + HALF, y: 4 * TILE + HALF }, edZoom = 1, panMode = false, panDrag = null, pinch = null, pickHidden = false;
const ptrs = new Map();
let paintId = -1;
const LN = n => 'レイヤー' + n + (n > UNDER ? '(上)' : '');
const hist = [];
let strokeLog = new Map(), undoBtn = null, tri = Array.from({ length: LMAX }, () => new Map());
function updUndo() {
  if (undoBtn) {
    undoBtn.disabled = !hist.length;
    undoBtn.style.opacity = hist.length ? 1 : .35;
  }
}
function logCell(t, key, old) {
  const id = t + ':' + key;
  if (!strokeLog.has(id))
    strokeLog.set(id, { t, key, old });
}
function setLay(li, key, v) {
  const L = lay[li], old = L.get(key);
  if (old === v || (old && v && old.i === v.i && old.x === v.x && old.y === v.y))
    return;
  logCell(li, key, old);
  if (v === undefined)
    L.delete(key);
  else
    L.set(key, v);
}
function setTri(li, key, v) {
  const M = tri[li], old = M.get(key);
  if (old === v)
    return;
  logCell('a' + li, key, old);
  if (v === undefined)
    M.delete(key);
  else
    M.set(key, v);
}
function setPc(key, v) {
  const old = pcol.get(key);
  if (old === v)
    return;
  logCell('p', key, old);
  if (v === undefined)
    pcol.delete(key);
  else
    pcol.set(key, v);
}
function setPat(key, v) {
  const old = pat.get(key);
  if (old === v)
    return;
  logCell('r', key, old);
  if (v === undefined)
    pat.delete(key);
  else
    pat.set(key, v);
}
function setOc(key, v) {
  const old = ocol.get(key);
  if (old === v)
    return;
  logCell('c', key, old);
  if (v === undefined)
    ocol.delete(key);
  else
    ocol.set(key, v);
}
function setOni(key, v) {
  const old = onis.get(key);
  if (old === v || (old && v && ['s', 'm', 'ax', 'db', 'dn', 'di', 'ds', 'k', 'w', 'bk', 'bs', 'at', 'lp'].every(k => old[k] === v[k])))
    return;
  logCell('o', key, old);
  if (v === undefined)
    onis.delete(key);
  else
    onis.set(key, v);
}
function syncStart() {
  const it = starts.keys().next();
  start = it.done ? { x: 0, y: 0 } : { x: kx(it.value), y: ky(it.value) };
}
function clampStarts() {
  syncStart();
  const ns = new Map();
  starts.forEach((v, k) => {
    if (inMap(kx(k), ky(k)))
      ns.set(k, 1);
  });
  if (!ns.size)
    ns.set(ckey(Math.max(bx0(), Math.min(bx1(), start.x)), Math.max(by0(), Math.min(by1(), start.y))), 1);
  starts = ns;
  syncStart();
  starts.forEach((v, k) => {
    pcol.delete(k);
    goals.delete(k);
    dts.delete(k);
    slows.delete(k);
    vns.delete(k);
    wps.delete(k);
    sws.delete(k);
    sts.delete(k);
    jls.delete(k);
  });
}
function setGl(key, v) {
  const old = goals.get(key);
  if (old === v)
    return;
  logCell('g', key, old);
  if (v === undefined)
    goals.delete(key);
  else
    goals.set(key, v);
}
function setSw(key, v) {
  const old = sws.get(key);
  if (old === v)
    return;
  logCell('w', key, old);
  if (v === undefined)
    sws.delete(key);
  else
    sws.set(key, v);
}
function setSt(key, v) {
  const old = sts.get(key);
  if (old === v)
    return;
  logCell('u', key, old);
  if (v === undefined)
    sts.delete(key);
  else
    sts.set(key, v);
}
function setPp(key, v) {
  const old = pps.get(key);
  if (old === v)
    return;
  logCell('v', key, old);
  if (v === undefined)
    pps.delete(key);
  else
    pps.set(key, v);
}
function setJz(key, v) {
  const old = jz.get(key);
  if (old === v)
    return;
  logCell('z', key, old);
  if (v === undefined)
    jz.delete(key);
  else
    jz.set(key, v);
}
function setIc(key, v) {
  const old = ice.get(key);
  if (old === v)
    return;
  logCell('i', key, old);
  if (v === undefined)
    ice.delete(key);
  else
    ice.set(key, v);
}
function setDt(key, v) {
  const old = dts.get(key);
  if (old === v)
    return;
  logCell('d', key, old);
  if (v === undefined)
    dts.delete(key);
  else
    dts.set(key, v);
}
function setRm(key, v) {
  const old = rooms.get(key);
  if (old === v)
    return;
  logCell('m', key, old);
  if (v === undefined)
    rooms.delete(key);
  else
    rooms.set(key, v);
}
function setSl(key, v) {
  const old = slows.get(key);
  if (old === v)
    return;
  logCell('l', key, old);
  if (v === undefined)
    slows.delete(key);
  else
    slows.set(key, v);
}
function setVn(key, v) {
  const old = vns.get(key);
  if (old === v)
    return;
  logCell('n', key, old);
  if (v === undefined)
    vns.delete(key);
  else
    vns.set(key, v);
}
function setWp(key, v) {
  const old = wps.get(key);
  if (old === v)
    return;
  logCell('x', key, old);
  if (v === undefined)
    wps.delete(key);
  else
    wps.set(key, v);
}
function wpNext(ck) {
  const g = wps.get(ck);
  if (g === undefined)
    return null;
  const ks = [...wps].filter(([k, v]) => v === g).map(([k]) => k).sort((a, b) => a - b);
  return ks.length > 1 ? ks[(ks.indexOf(ck) + 1) % ks.length] : null;
}
function wpSound() {
  try {
    if (oneBuf.warp)
      sfxPlay(oneBuf.warp);
  }
  catch (e) {
  }
}
function setJl(key, v) {
  const old = jls.get(key);
  if (old === v)
    return;
  if (v === undefined && jz.has(key))
    setJz(key, undefined);
  logCell('j', key, old);
  if (v === undefined)
    jls.delete(key);
  else
    jls.set(key, v);
}
function setSp(key, v) {
  const old = starts.get(key);
  if (old === v)
    return;
  logCell('q', key, old);
  if (v === undefined)
    starts.delete(key);
  else
    starts.set(key, v);
  syncStart();
}
function revertLog(entries) {
  for (let n = entries.length - 1; n >= 0; n--) {
    const e = entries[n];
    if (e.t === 's') {
      start = e.old;
      continue;
    }
    const M = e.t === 't' ? tiles : e.t === 'o' ? onis : e.t === 'p' ? pcol : e.t === 'c' ? ocol : e.t === 'r' ? pat : e.t === 'q' ? starts : e.t === 'g' ? goals : e.t === 'w' ? sws : e.t === 'u' ? sts : e.t === 'v' ? pps : e.t === 'j' ? jls : e.t === 'z' ? jz : e.t === 'i' ? ice : e.t === 'd' ? dts : e.t === 'l' ? slows : e.t === 'm' ? rooms : e.t === 'n' ? vns : e.t === 'x' ? wps : (typeof e.t === 'string' && e.t[0] === 'a') ? tri[+e.t.slice(1)] : lay[e.t];
    if (e.old === undefined)
      M.delete(e.key);
    else
      M.set(e.key, e.old);
  }
  syncStart();
}
function endStroke() {
  if (!painting)
    return;
  painting = false;
  if (strokeLog.size) {
    hist.push([...strokeLog.values()]);
    if (hist.length > 100)
      hist.shift();
    updUndo();
    saveMap();
  }
  strokeLog = new Map();
}
function cancelStroke() {
  if (!painting)
    return;
  painting = false;
  revertLog([...strokeLog.values()]);
  strokeLog = new Map();
}
function undo() {
  if (!hist.length)
    return;
  revertLog(hist.pop());
  updUndo();
  renderEd();
  saveMap();
}
// ==========================================================
// 画像キャッシュ
// ==========================================================

const imgC = new Map(), imgById = id => {
  let m = imgC.get(id);
  if (!m && (m = mapImgs.find(x => x.id === id)))
    imgC.set(id, m);
  return m;
};
// ==========================================================
// カウントダウン・HUD・クリア／死亡演出
// ==========================================================

let readyOn = false, cdTimers = [];
function cdBeep(buf) {
  if (buf)
    sfxPlay(buf);
}
function cancelCountdown() {
  cdTimers.forEach(clearTimeout);
  cdTimers = [];
  readyOn = false;
  const r = $('rdy');
  if (r)
    r.classList.remove('on');
  const iv = $('intro');
  if (iv)
    iv.classList.remove('on');
}
function startCountdown() {
  cancelCountdown();
  readyOn = true;
  oniT = 0;
  // 開始前にテキストを表示し（空でもダイアログは出す）、OKを押したらReady→GOが始まる
  { const sp = document.createElement('span'); sp.textContent = gset.text || ''; $('introT').replaceChildren(sp); }
  $('intro').classList.add('on');
  $('introOk').onclick = () => {
    $('intro').classList.remove('on');
    runCountdown();
  };
}
function runCountdown() {
  readyOn = true;
  oniT = 0;
  const r = $('rdy'), t = $('rdyT');
  r.classList.add('on');
  const show = (txt, cls) => {
    t.className = '';
    void t.offsetWidth;
    t.textContent = txt;
    t.className = cls || '';
  };
  show('Ready', 'rd');
  for (let i = 0; i < 3; i++)
    cdTimers.push(setTimeout(() => cdBeep(oneBuf.ready), i * 1000));
  cdTimers.push(setTimeout(() => {
    show('GO', 'go');
    cdBeep(oneBuf.go);
  }, 3000));
  cdTimers.push(setTimeout(() => {
    readyOn = false;
    r.classList.remove('on');
    restartBgm();
  }, 4600));
}
let hudC = {};
function hudSet(id, v) {
  if (hudC[id] !== v) {
    hudC[id] = v;
    $(id).textContent = v;
  }
}
function updHud() {
  $('hud').classList.toggle('off', !!((caught && deadStart) || cleared));
  let cnt = 0, nx = Infinity;
  for (const o of onisRt) {
    if (!readyOn && oniT >= o.at) {
      if (!o.lo)
        cnt++;
    }
    else if (o.m !== 1) // 巡回青鬼は「青鬼追加まで」に数えない
      nx = Math.min(nx, o.at - oniT);
  }
  for (const sp of oniSp)
    if (sp.v.m !== 1)
      nx = Math.min(nx, sp.next - oniT);
  const ns = nx === Infinity ? 0 : Math.ceil(nx / 1000);
  const rem = Math.max(0, Math.ceil(gset.time - survT / 1000));
  hudSet('hOni', String(cnt));
  hudSet('hNext', String(Math.floor(ns / 60)).padStart(2, '0') + ':' + String(ns % 60).padStart(2, '0'));
  hudSet('hRem', String(rem).padStart(3, '0'));
  $('hRem').classList.toggle('l', rem >= 1000);
  hudSet('hTot', String(gset.time));
  const pct = Math.max(0, Math.min(100, (1 - survT / (gset.time * 1000)) * 100)).toFixed(1) + '%';
  if (hudC.p !== pct) {
    hudC.p = pct;
    $('hC').style.setProperty('--p', pct);
  }
  hudSet('hText', gset.text);
}
function clipClr(v) {
  let n = 0, out = '';
  for (const ch of String(v).replace(/\r\n?/g, '\n')) {
    if (ch === '\n')
      out += ch;
    else if (n < 8) {
      out += ch;
      n++;
    }
  }
  return out;
}
// ==========================================================
// クリア演出：紙吹雪（小さな粒と、ひらひら落ちるリボン）
// ==========================================================
const CONF_COL = ['#ff4d4d', '#4dff88', '#4da6ff', '#ffd24d', '#ff7ad9', '#ffffff', '#ff9a3c', '#b36bff'];
let confCv = null, confCx = null, confP = [], confRun = false, confLast = 0;
function confSpawn(w, k, burst) {
  const col = CONF_COL[Math.floor(Math.random() * CONF_COL.length)];
  confP.push({
    x: Math.random() * (w + STG.h * .5) - STG.h * .25,
    y: burst ? -Math.random() * STG.h * .5 : -10 * k,
    vx: 0,
    vy: (1.4 + Math.random() * 2.2) * k,
    sw: Math.random() * Math.PI * 2,
    sf: .03 + Math.random() * .05,
    sa: 0,
    sz: (3.6 + Math.random() * 3.2) * k,
    col
  });
  {
    const q = confP[confP.length - 1], an = Math.random() * Math.PI / 4; // 0〜45度の斜め
    q.vx = (Math.random() < .5 ? -1 : 1) * q.vy * Math.tan(an);
  }
}
function confFrame(t) {
  if (!confRun)
    return;
  const dt = Math.min(3, Math.max(.2, (t - confLast) / 16.67));
  confLast = t;
  const w = STG.w, h = STG.h, k = w / 390, dpr = Math.min(2, window.devicePixelRatio || 1);
  if (confCv.width !== Math.round(w * dpr) || confCv.height !== Math.round(h * dpr)) {
    confCv.width = Math.round(w * dpr);
    confCv.height = Math.round(h * dpr);
  }
  confCx.setTransform(dpr, 0, 0, dpr, 0, 0);
  confCx.clearRect(0, 0, w, h);
  const ov = $('over').classList;
  if (!cleared || !(ov.contains('pre') || ov.contains('on'))) {
    confStop();
    return;
  }
  {
    const n = Math.floor(dt * 2.4 + Math.random());
    for (let i = 0; i < n && confP.length < 500; i++)
      confSpawn(w, k, false);
  }
  for (let i = confP.length - 1; i >= 0; i--) {
    const p = confP[i];
    p.y += p.vy * dt;
    p.sw += p.sf * dt;
    p.x += Math.sin(p.sw) * p.sa * dt + p.vx * dt;
    if (p.y > h + 20 * k || p.x < -60 * k - h * .3 || p.x > w + 60 * k + h * .3) {
      confP.splice(i, 1);
      continue;
    }
    {
      confCx.fillStyle = p.col;
      const ph = p.sz * 1.5;
      confCx.save();
      confCx.translate(p.x, p.y);
      confCx.rotate(Math.atan2(-p.vx, p.vy)); // 動く向きに長い辺をそろえる
      confCx.fillRect(-p.sz / 2, -ph / 2, p.sz, ph);
      confCx.restore();
    }
  }
  requestAnimationFrame(confFrame);
}
function confStop() {
  confP = [];
  confRun = false;
  if (confCv)
    confCv.style.display = 'none';
}
function confStart() {
  if (!confCv) {
    confCv = document.createElement('canvas');
    confCv.id = 'conf';
    $('stage').appendChild(confCv);
    confCx = confCv.getContext('2d');
  }
  confP = [];
  confCv.style.display = 'block';
  const k = STG.w / 390;
  for (let i = 0; i < 160; i++)
    confSpawn(STG.w, k, true);
  if (!confRun) {
    confRun = true;
    confLast = performance.now();
    requestAnimationFrame(confFrame);
  }
}
const CLEAR_MS = 800;
let clearDelay = CLEAR_MS;
function startClear() {
  if (cleared)
    return;
  cleared = true;
  clearStart = performance.now();
  deadShown = false;
  resetOniBgm(); // クリアBGMを頭から流す
  confStart();
  player.moving = false;
  player.anim = 0;
  $('oTime').textContent = Math.floor(survT / 1000);
  clearDelay = oneBuf.clear ? Math.max(CLEAR_MS, oneBuf.clear.duration * 1000) : CLEAR_MS;
  try {
    if (oneBuf.clear)
      sfxPlay(oneBuf.clear);
  }
  catch (e) {
  }
  $('ovT').style.whiteSpace = 'pre-line';
  $('ovT').style.textAlign = 'center';
  $('ovT').textContent = gset.clr || 'クリア';
  $('ovT').style.color = '#fd0';
  $('over').classList.add('pre');
  $('ovL').textContent = 'クリア時間';
  $('oRetry').style.display = 'none';
}
function startDeath() {
  if (invincible || cleared) {
    caught = false;
    return;
  }
  if (deadStart)
    return;
  {
    const gx = Math.floor(player.x / TILE), gy = Math.floor(player.y / TILE);
    Object.assign(player, { tx: gx, ty: gy, x: gx * TILE + HALF, y: gy * TILE + HALF, moving: false, anim: 0 });
  }
  deadStart = performance.now();
  deadShown = false;
  $('ovT').textContent = '死亡';
  $('ovT').style.color = '';
  $('over').classList.add('pre');
  $('ovL').textContent = '生存時間';
  $('oRetry').style.display = '';
  $('oTime').textContent = Math.floor(survT / 1000);
  try {
    sfxPlay(oneBuf.dead);
  }
  catch (e) {
  }
}
// ==========================================================
// 青鬼・プレイヤーのリセット
// ==========================================================

function mkOniRt(x, y, v, atMs, noWait) {
  return { sw: noWait ? 0 : SPAWN_MS, tx: x, ty: y, x: x * TILE + HALF, y: y * TILE + HALF, moving: false, face: 0, anim: 0, dir: 1, dt: (v.di || 0) * 1000, dv: 0, s: v.s, m: v.m, ax: v.ax, db: v.db, dn: v.dn, di: v.di, ds: v.ds, k: v.k, w: v.w, bk: v.bk, bs: v.bs, at: atMs, lo: v.lp > 0 ? 1 : 0, lt: v.lt || 0, lc: v.lc || '#ff0', li: v.li || 1.5, lf: v.lf === 0 ? 0 : 1, ls: v.ls || '', dh: v.dh ? 1 : 0, dsT: 0, dsh: 0, fast: false };
}
function resetOnis() {
  onisRt = [];
  oniSp = [];
  onis.forEach((v, k) => {
    const x = kx(k), y = ky(k), at = (v.at || 0) * 1000;
    onisRt.push(mkOniRt(x, y, v, at, v.lp > 0));
    if (v.lp > 0)
      oniSp.push({ x, y, v, lp: v.lp * 1000, next: at + v.lp * 1000 }); // ループ：以降は lp 秒ごとに同じ場所へ新しい青鬼が出現する
  });
  caught = false;
  cleared = false;
  openG = jinit();
  jOpenPrev = null;
  for (let g = 1; g <= GMAX; g++)
    jp[g] = openG.has(g) ? 1 : 0;
  swT = 0;
  swKey = null;
  swDone = null;
  swArm = true;
  swSess = false;
  swPrev = false;
  resetSt();
  ppOn = new Set();
  ppK = new Set();
  updPp(true);
  for (let g = 1; g <= GMAX; g++)
    jp[g] = gOpen(g) ? 1 : 0;
  oniT = 0;
  deadStart = 0;
  deadShown = false;
  $('over').classList.remove('on', 'pre');
  confStop();
}
function resetPlayer() {
  wpLock = '';
  const ks = [...starts.keys()], k = ks.length ? ks[Math.floor(Math.random() * ks.length)] : ckey(start.x, start.y), sx = kx(k), sy = ky(k);
  Object.assign(player, { tx: sx, ty: sy, x: sx * TILE + HALF, y: sy * TILE + HALF, moving: false, face: 0, anim: 0 });
  slide = false;
  bullets.length = 0;
  strikes.length = 0;
  dmT = 0;
  dmV = 0;
  survT = 0;
  resetOnis();
}
// ==========================================================
// エディタUI（ツールバー・メニュー・マップ画像）
// ==========================================================

const ed = $('ed');
const edMsg = document.createElement('div');
edMsg.style.cssText = 'flex:1 0 100%;color:#f00;font:calc(13 * var(--u))/1.4 system-ui,sans-serif;display:none';
function msg2(t) {
  edMsg.textContent = t;
  edMsg.style.display = t ? 'block' : 'none';
}
const edDone = document.createElement('button');
edDone.className = 'tl';
edDone.textContent = '完了';
edDone.style.cssText = 'background:#8af;color:#000;border-color:#8af';
let pickCv = null, rangeBtn = null, pickCell = 44, pickOx = 0, pickOy = 0, pickImg = 0, rangeMode = true, pkDrag = null, mapThumbRow = null;
const scBtn = document.createElement('button');
scBtn.className = 'tl';
scBtn.textContent = 'スクロール';
scBtn.style.touchAction = 'none';
scBtn.oncontextmenu = e => e.preventDefault();
function applyPick() {
  if (!pickCv || !pickCv.parentNode)
    return;
  const w = pickCv.parentNode, t = 'none';
  w.style.overflow = 'hidden';
  w.style.touchAction = t;
  pickCv.style.touchAction = t;
}
function setPan(on) {
  if (panMode === on)
    return;
  panMode = on;
  if (!on) {
    panDrag = null;
    pinch = null;
  }
  scBtn.classList.toggle('on', on);
  applyPick();
}
scBtn.onclick = () => setPan(!panMode);
let edSel = false;
const edPan = () => panMode || !(edSel || colMode || sysMode);
let mapDrag = null, mapLp = null, mapDragTimer = null, mapNoClick = false, mapMovedOrder = false;
function setLayer(n) {
  edSel = true;
  cl = n;
  colMode = '';
  sysMode = '';
  msg2('');
  if (!imgById(curImg) && mapImgs.length)
    curImg = mapImgs[0].id;
  if (tool !== ERASE)
    tool = imgById(curImg) ? 3 : ERASE;
  renderEd();
}
function makeMapThumb(m) {
  const b = document.createElement('button');
  b.type = 'button';
  b.className = 'mapThumb' + (tool === 3 && curImg === m.id ? ' on' : '');
  b.dataset.id = m.id;
  b.oncontextmenu = e => e.preventDefault();
  b.style.cssText = 'width:100%;height:auto;aspect-ratio:1/1';
  const c = document.createElement('canvas');
  c.width = c.height = 64;
  c.style.cssText = 'width:80%;height:80%;image-rendering:pixelated;pointer-events:none';
  const g = c.getContext('2d');
  g.imageSmoothingEnabled = false;
  const k = Math.min(64 / m.img.width, 64 / m.img.height), w = m.img.width * k, h = m.img.height * k;
  g.drawImage(m.img, (64 - w) / 2, (64 - h) / 2, w, h);
  b.appendChild(c);
  b.onclick = () => {
    if (!mapNoClick) {
      curImg = m.id;
      setTool(3);
    }
  };
  return b;
}
let delImgT = 0;
function delMapImg(id) {
  const i = mapImgs.findIndex(m => m.id === id);
  if (i < 0)
    return;
  mapImgs.splice(i, 1);
  imgC.delete(id);
  lay.forEach(L => {
    [...L].forEach(([k, c]) => {
      if (c.i === id)
        L.delete(k);
    });
  });
  hist.length = 0;
  if (curImg === id)
    curImg = mapImgs.length ? mapImgs[Math.min(i, mapImgs.length - 1)].id : 0;
  if (!mapImgs.length)
    tool = ERASE;
  saveMap();
  renderEd();
}
function renderMapThumbs() {
  if (!mapThumbRow)
    return;
  mapThumbRow.innerHTML = '';
  mapImgs.forEach(m => mapThumbRow.appendChild(makeMapThumb(m)));
}
function edBarVis() {
  ed.style.display = (edSel || colMode || sysMode) ? '' : 'none';
}
function renderEd() {
  edBarVis();
  ed.innerHTML = '';
  ed.appendChild(edMsg);
  pickCv = null;
  mapThumbRow = null;
  const B = (label, on, fn) => {
    const b = document.createElement('button');
    b.className = 'tl' + (on ? ' on' : '');
    b.textContent = label;
    b.onclick = fn;
    return b;
  };
  const bot = document.createElement('div');
  bot.style.cssText = 'flex:1 0 100%;display:flex;gap:calc(8 * var(--u))';
  const rowTop = [], rowBot = [];
  const pm = !colMode && !sysMode && tool === 3 && imgById(curImg);
  if (!colMode && !sysMode) {
    if (pm && !pickHidden)
      ed.appendChild(buildPick(pm));
    if (pm) {
      const tg = B(pickHidden ? '画像を表示' : '画像を非表示', false, () => {
        pickHidden = !pickHidden;
        renderEd();
      });
      tg.style.cssText = 'flex:none;height:calc(64 * var(--u));font-size:calc(24 * var(--u))';
      const tbox = document.createElement('div');
      tbox.style.cssText = 'position:absolute;right:calc(calc(10 * var(--u)) + env(safe-area-inset-right,0px));top:calc(-72 * var(--u));display:flex;gap:calc(6 * var(--u));z-index:5';
      tbox.appendChild(tg);
      ed.appendChild(tbox);
    }
  }
  if (sysMode) {
    const hint = document.createElement('div');
    hint.style.cssText = 'flex:1 0 100%;color:#8af;font:calc(13 * var(--u))/1.4 system-ui,sans-serif';
    if (sysMode === 'player') {
    }
    else {
      ed.appendChild(B('＋ 置く', oniTool === 'put', () => {
        oniTool = 'put';
        renderEd();
      }));
      ed.appendChild(B('消す', oniTool === 'del', () => {
        oniTool = 'del';
        renderEd();
      }));
      if (oniTool === 'put')
        ed.appendChild(oniParams());
    }
  }
  else if (colMode) {
    const ch = document.createElement('div');
    ch.style.cssText = 'display:none;flex:1 0 100%;color:#8af;font:calc(13 * var(--u))/1.4 system-ui,sans-serif';
    ch.textContent = { sneak: '△（' + LN(cl) + '）：キャラの足元がこのマスより上なら画像が手前、下なら後ろに表示されます', player: '', oni: '青鬼の当たり判定：✕の場所は青鬼が通れません', start: '', ostart: '', goal: 'ゴール：プレイヤーがこのマスに入るとクリアになります', ice: '滑るマス：乗ると止まれるまで滑り続け、その間は操作できません', wp: 'ワープマス：同じ番号のタイルに乗ると、同じ番号の別のタイルへ移動します（3つ以上は番号順に巡回）。青鬼・石像もワープ。プレイ中は透明', rm: '部屋：番号（1〜64）を選んで、○で部屋にするマスを塗り、✕で外します。プレイ中は、プレイヤーがいる部屋（○の部分）だけが表示され、他の部分（キャラ・青鬼・マップ）は表示されません。弾幕は表示されます', sl: '減速：プレイヤーがこのマスの上にいる間、移動速度が50%遅くなります（プレイ中は透明）', dt: '死ぬマス：プレイ中は透明。プレイヤーが乗ると死亡します（編集中は赤く表示）', vn: '消えるマス：プレイ中は透明。青鬼がこのマスに入ると消えます（編集中は紫で表示）', sw: 'スイッチ：通れないマス。隣から1秒押し続けると、同じ番号の牢屋がすべて開閉します', jl: '牢屋：閉じている間は、プレイヤーも青鬼も通れません' }[colMode];
    const nm = document.createElement('div');
    nm.style.cssText = 'flex:1 0 100%;box-sizing:border-box;text-align:center;color:#8af;font:var(--fw-b) calc(34 * var(--u)) system-ui,sans-serif;margin-bottom:calc(18 * var(--u));white-space:nowrap;overflow:hidden;text-overflow:ellipsis';
    nm.textContent = { sneak: '前後を選ぶ', player: '当たり判定', oni: '当たり判定', start: 'スポーン位置を編集', ostart: 'スポーン位置', rm: '部屋を編集', goal: 'ゴール', ice: '滑るマス', wp: 'ワープマス', sl: '減速', dt: '死ぬマス', vn: '青鬼が消えるマス', sw: swKind === 'pp' ? '感圧板' : 'スイッチ', jl: '牢屋', st: '石像', pat: '青鬼の動き', jz: '牢屋の前後' }[colMode] || '';
    ed.appendChild(nm);
    if (colMode === 'sw')
      [['スイッチ', 'sw'], ['感圧板', 'pp']].forEach(([t, k]) => {
        ed.appendChild(B(t, swKind === k, () => {
          swKind = k;
          ctool = GOAL;
          renderEd();
        }));
      });
    if (colMode === 'rm') {
      const rg = document.createElement('div');
      rg.style.cssText = 'flex:1 0 100%;display:flex;gap:calc(6 * var(--u));overflow-x:auto;overflow-y:hidden;touch-action:pan-x;-webkit-overflow-scrolling:touch;padding-bottom:2px';
      for (let g = 1; g <= RMAX; g++) {
        const rb = B(String(g), rmSel === g, () => {
          rmSel = g;
          ctool = GOAL;
          renderEd();
        });
        rb.style.fontSize = 'calc(18 * var(--u))';
        rb.style.flex = 'none';
        rb.style.minWidth = 'calc(56 * var(--u))';
        rb.style.padding = '0 calc(6 * var(--u))';
        rg.appendChild(rb);
      }
      rg.onscroll = () => {
        rmScroll = rg.scrollLeft;
      };
      ed.appendChild(rg);
      rg.scrollLeft = rmScroll;
      requestAnimationFrame(() => {
        rg.scrollLeft = rmScroll;
      });
    }
    if (colMode === 'sw' || colMode === 'jl' || colMode === 'wp')
    {
      const gr = document.createElement('div');
      gr.style.cssText = 'flex:1 0 100%;display:flex;gap:calc(6 * var(--u));overflow-x:auto;overflow-y:hidden;touch-action:pan-x;-webkit-overflow-scrolling:touch;padding-bottom:2px';
      for (let g = 1; g <= GMAX; g++) {
        const gb = B(String(g), swGrp === g, () => {
          swGrp = g;
          ctool = GOAL;
          renderEd();
        });
        gb.style.fontSize = 'calc(18 * var(--u))';
        gb.style.flex = 'none';
        gb.style.minWidth = 'calc(56 * var(--u))';
        gb.style.padding = '0 calc(6 * var(--u))';
        gr.appendChild(gb);
      }
      gr.onscroll = () => {
        grpScroll = gr.scrollLeft;
      };
      ed.appendChild(gr);
      gr.scrollLeft = grpScroll;
      requestAnimationFrame(() => {
        gr.scrollLeft = grpScroll;
      });
    }
    if (colMode === 'jl') {
      const jt = document.createElement('div');
      jt.style.cssText = 'flex:1 0 100%;color:#8af;font:var(--fw-b) calc(13 * var(--u)) system-ui,sans-serif';
      jt.textContent = '牢屋の開閉（ゲーム開始時）';
      ed.appendChild(jt);
      const jg = document.createElement('div');
      jg.style.cssText = 'flex:1 0 100%;display:flex;gap:calc(6 * var(--u));overflow-x:auto;overflow-y:hidden;touch-action:pan-x;-webkit-overflow-scrolling:touch;padding-bottom:2px';
      jg.onscroll = () => {
        jlScroll = jg.scrollLeft;
      };
      for (let g = 1; g <= GMAX; g++) {
        const on = gset.jo[g - 1] === 1;
        const jb = B(g + '：' + (on ? '開' : '閉'), on, () => {
          gset.jo[g - 1] = on ? 0 : 1;
          saveMap();
          renderEd();
        });
        jb.style.padding = '0 calc(8 * var(--u))';
        jb.style.height = 'calc(44 * var(--u))';
        jb.style.flex = 'none';
        jb.style.minWidth = 'calc(72 * var(--u))';
        jg.appendChild(jb);
      }
      ed.appendChild(jg);
      jg.scrollLeft = jlScroll;
      requestAnimationFrame(() => {
        jg.scrollLeft = jlScroll;
      });
    }
    (colMode === 'rm' ? [['○', GOAL], ['✕', 0]] : colMode === 'pat' ? [['↑', 1], ['↓', 2], ['←', 3], ['→', 4], ['消', 0]] : (colMode === 'sneak' || colMode === 'jz') ? [['↓', 0], ['↑', SNEAK]] : (colMode === 'start' || colMode === 'ostart') ? [['置く', START], ['消す', 0]] : (colMode === 'goal' || colMode === 'sw' || colMode === 'jl' || colMode === 'st' || colMode === 'ice' || colMode === 'dt' || colMode === 'sl' || colMode === 'vn' || colMode === 'wp') ? [['置く', GOAL], ['消す', 0]] : [['○', 0], ['✕', 1]]).forEach(([n, i]) => {
      const b = B(n, ctool === i, () => {
        ctool = i;
        msg2('');
        renderEd();
      });
      if (n.length === 1)
        b.style.fontSize = 'calc(18 * var(--u))';
      if (colMode === 'sneak' || colMode === 'jz')
        b.style.color = n === '↓' ? '#f00' : '#00f';
      else if (n === '○' || (n === '✕' && colMode !== 'start' && colMode !== 'ostart' && colMode !== 'goal' && colMode !== 'sw' && colMode !== 'jl' && colMode !== 'st' && colMode !== 'ice' && colMode !== 'dt' && colMode !== 'sl' && colMode !== 'rm' && colMode !== 'vn' && colMode !== 'wp'))
        b.style.color = n === '○' ? '#00f' : '#f00';
      bot.appendChild(b);
    });
  }
  else {
    {
      const tb = B('↑', false, () => {
        colMode = 'sneak';
        ctool = SNEAK;
        sysMode = '';
        msg2('');
        renderEd();
      });
      tb.style.fontSize = 'calc(24 * var(--u))';
      tb.style.height = 'calc(64 * var(--u))';
      rowBot.push(tb);
    }
    const pb = B('置く', tool === 3 && !!imgById(curImg), () => setTool(3));
    pb.style.height = 'calc(64 * var(--u))';
    pb.style.fontSize = 'calc(24 * var(--u))';
    if (!imgById(curImg)) {
      pb.disabled = true;
      pb.style.opacity = .35;
    }
    rowTop.push(pb);
    const eb = B('消す', tool === ERASE, () => setTool(ERASE));
    eb.style.height = 'calc(64 * var(--u))';
    eb.style.fontSize = 'calc(24 * var(--u))';
    rowTop.push(eb);
  }
  scBtn.classList.toggle('on', panMode);
  undoBtn = B('戻す', false, () => {
    undo();
  });
  const bigSt = ['height', 'fontSize', 'flex', 'minWidth', 'padding'];
  if (colMode) {
    undoBtn.style.cssText = '';
    const bot2 = document.createElement('div');
    bot2.style.cssText = 'flex:1 0 100%;display:flex;gap:calc(8 * var(--u))';
    bot.appendChild(undoBtn);
    bot2.append(scBtn, edDone);
    [...bot.children, ...bot2.children].forEach(b => {
      b.style.height = 'calc(64 * var(--u))';
      b.style.fontSize = 'calc(24 * var(--u))';
      b.style.flex = '1 1 0';
      b.style.minWidth = '0';
      b.style.padding = '0';
    });
    ed.appendChild(bot);
    ed.appendChild(bot2);
  }
  else {
    bigSt.forEach(k => {
      scBtn.style[k] = '';
      edDone.style[k] = '';
    });
    [scBtn, undoBtn, edDone].forEach(b => {
      b.style.height = 'calc(64 * var(--u))';
      b.style.fontSize = 'calc(24 * var(--u))';
    });
    rowTop.push(undoBtn);
    rowBot.push(scBtn, edDone);
    [rowTop, rowBot].forEach(items => {
      const row = document.createElement('div');
      row.style.cssText = 'flex:1 0 100%;display:flex;gap:calc(6 * var(--u))';
      items.forEach(b => {
        b.style.flex = '1 1 0';
        b.style.minWidth = '0';
        b.style.padding = '0';
        row.appendChild(b);
      });
      ed.appendChild(row);
    });
  }
  updUndo();
  if (!colMode && !sysMode) {
    const imgRow = document.createElement('div');
    imgRow.style.cssText = 'flex:1 0 100%;display:flex;gap:calc(6 * var(--u))';
    const addLb = document.createElement('label');
    addLb.className = 'tl';
    addLb.style.cssText += 'display:flex;align-items:center;justify-content:center;position:relative;flex:1 1 0;min-width:0;height:calc(64 * var(--u));font-size:calc(24 * var(--u))';
    addLb.innerHTML = '＋ 画像を追加<input type="file" accept="image/*" style="position:absolute;width:1px;height:1px;opacity:0;pointer-events:none">';
    addLb.querySelector('input').onchange = e => {
      onMapImg(e);
    };
    imgRow.appendChild(addLb);
    {
      const db = B('画像を削除', false, async () => {
        if (!(await confirmDel('他のマップからも消えます')))
          return;
        delMapImg(curImg);
      });
      db.classList.add('dl');
      db.style.flex = '1 1 0';
      db.style.minWidth = '0';
      db.style.height = 'calc(64 * var(--u))';
      db.style.fontSize = 'calc(24 * var(--u))';
      db.style.padding = '0 calc(4 * var(--u))';
      if (!imgById(curImg))
        db.disabled = true;
      imgRow.appendChild(db);
    }
    ed.appendChild(imgRow);
    const listRow = document.createElement('div');
    listRow.style.cssText = 'flex:1 0 100%;display:grid;grid-template-columns:repeat(3,1fr);gap:calc(6 * var(--u));align-content:start;max-height:calc((var(--sw) - calc(36 * var(--u)) - env(safe-area-inset-left,0px) - env(safe-area-inset-right,0px)) / 3 + calc(4 * var(--u)));overflow-y:auto;padding:2px;touch-action:pan-y;scrollbar-width:none';
    listRow.addEventListener('touchmove', e => {
      if (mapDrag && e.cancelable)
        e.preventDefault();
    }, { passive: false });
    mapThumbRow = listRow;
    renderMapThumbs();
    ed.appendChild(listRow);
  }
  renderEdMenu();
}
let edMenuOpen = false, edSub = '';
const edMenuEl = $('edMenu'), edMenuBtn = $('edMenuBtn');
let edMenuScroll = 0, edMenuScrollSub = null; // 「〇〇を編集」でメニューを閉じたときの位置（完了で戻すため）
function setEdMenu(o, keep) {
  const sc0 = edMenuEl.querySelector(':scope > .sc');
  if (!o && edMenuOpen && sc0) {
    edMenuScroll = sc0.scrollTop;
    edMenuScrollSub = edSub;
  }
  if (!o) {
    try {
      if (isPrevMenu()) {
        bgmPrev = '';
        bgmSync();
        updBgm();
      }
    }
    catch (e) {
    }
  }
  edMenuOpen = o;
  edMenuEl.classList.toggle('open', o);
  $('edMenuBg').classList.toggle('open', o);
  if (o && keep && edMenuScrollSub === edSub) {
    const sc1 = edMenuEl.querySelector(':scope > .sc');
    if (sc1)
      sc1.scrollTop = edMenuScroll; // 完了で戻ったときは、元々見ていた場所へ
  }
}
edMenuBtn.onclick = () => {
  if (menu.classList.contains('open')) {
    menu.classList.remove('open');
    renderEdMenu();
    setEdMenu(true);
    return;
  }
  if (edMenuOpen)
    return;
  edSub = '';
  edScrollSub = null;
  renderEdMenu();
  setEdMenu(true);
};
function wrapEdScroll() {
  const m = edMenuEl;
  const sc = document.createElement('div');
  sc.className = 'sc';
  [...m.children].filter(c => !c.classList.contains('dt') && !c.classList.contains('hubClose')).forEach(c => sc.appendChild(c));
  m.insertBefore(sc, m.querySelector('.hubClose'));
  if (edSub !== '') {
    const t = document.createElement('div');
    t.className = 'dt';
    t.textContent = { game: 'ゲームシステム', map: 'マップシステム', player: 'プレイヤーシステム', oni: '青鬼システム' }[edSub] || '';
    m.insertBefore(t, m.firstChild);
  }
}
let edScrollSub = null; // 直前に描画したタブ（同じタブの再描画ならスクロール位置を保つ）
function renderEdMenu() {
  const oldSc = edMenuEl.querySelector(':scope > .sc'), keep = oldSc && edScrollSub === edSub ? oldSc.scrollTop : 0;
  renderEdMenuInner();
  edScrollSub = edSub;
  const nsc = edMenuEl.querySelector(':scope > .sc');
  if (nsc && keep)
    nsc.scrollTop = keep; // ボタンを押して再描画しても、見ていた場所のまま
}
function renderEdMenuInner() {
  renderEdMenuBody();
  if (edSub === '') {
    wrapEdScroll();
    return;
  }
  const cr = document.createElement('div');
  cr.className = 'hubClose';
  const cb = document.createElement('button');
  cb.className = 'box';
  cb.textContent = '閉じる';
  cb.onclick = () => {
    if (isPrevMenu()) {
      bgmPrev = '';
      bgmSync();
      updBgm();
    }
    edSub = '';
    renderEdMenu();
  };
  cr.appendChild(cb);
  edMenuEl.appendChild(cr);
  wrapEdScroll();
}
let thickGrid = 0; // マップ編集中の太いグリッド線（0=なし／3／4）。左上(0,0)のマスから数える
function renderEdMenuBody() {
  const m = edMenuEl;
  m.innerHTML = '';
  m.classList.toggle('top', edSub === '');
  const sec = t => {
    const d = document.createElement('div');
    if (t && !['残り時間', 'ゴール', 'スイッチ', '感圧板', '石像', '牢屋', 'ワープマス', '滑るマス', '死ぬタイル', '消えるマス', 'スタート位置', 'プレイヤーの当たり判定', 'プレイヤーの設定'].includes(t)) {
      const h = document.createElement('div');
      h.className = 'mh';
      h.textContent = t;
      d.appendChild(h);
    }
    m.appendChild(d);
    const r = document.createElement('div');
    r.className = 'mr';
    d.appendChild(r);
    return r;
  };
  const btn = (label, on, fn) => {
    const b = document.createElement('button');
    b.className = 'tl' + (on ? ' on' : '');
    b.textContent = label;
    b.onclick = fn;
    return b;
  };
  const rowOf = (sel, eye) => {
    const row = document.createElement('div');
    row.style.cssText = 'display:flex;gap:calc(6 * var(--u))';
    sel.style.cssText = 'flex:1 1 auto;text-align:left;padding:0 calc(12 * var(--u))';
    eye.style.cssText = 'flex:none;width:52px;padding:0';
    row.appendChild(sel);
    row.appendChild(eye);
    return row;
  };
  if (edSub === '') {
    const ht = document.createElement('div');
    ht.className = 'dt';
    ht.textContent = 'メニュー';
    m.appendChild(ht);
    const tp = sec('');
    tp.style.gap = 'calc(20 * var(--u))';
    tp.style.flexDirection = 'column';
    tp.style.alignItems = 'stretch';
    [['game', 'ゲームシステム'], ['map', 'マップシステム'], ['player', 'プレイヤーシステム'], ['oni', '青鬼システム']].forEach(([k, t]) => {
      const b = btn(t, false, () => {
        edSub = k;
        renderEdMenu();
      });
      b.style.cssText = 'width:100%;height:calc(62 * var(--u));flex:none;font:var(--fw-b) calc(24 * var(--u)) system-ui,sans-serif';
      tp.appendChild(b);
    });
    {
      const sv = btn('保存', false, () => exitEdit());
      sv.style.cssText = 'width:100%;height:calc(62 * var(--u));flex:none;font:var(--fw-b) calc(24 * var(--u)) system-ui,sans-serif';
      tp.appendChild(sv);
    }
    const cr = document.createElement('div');
    cr.className = 'hubClose';
    const cb = btn('閉じる', false, () => setEdMenu(false));
    cb.className = 'box';
    cr.appendChild(cb);
    m.appendChild(cr);
    return;
  }
  const ttl = document.createElement('span');
  ttl.textContent = { game: 'ゲームシステム', map: 'マップシステム', player: 'プレイヤーシステム', oni: '青鬼システム' }[edSub] || '';
  ttl.style.cssText = 'font:var(--fw-b) calc(34 * var(--u)) system-ui,sans-serif;color:#8af';
  const col1 = (t) => {
    const r = sec(t);
    r.style.flexDirection = 'column';
    r.style.alignItems = 'stretch';
    return r;
  };
  const note = (t) => {
    const d = document.createElement('div');
    d.style.display = 'none';
    return d;
  };
  const jsave = () => {
    saveMap();
    renderEdMenu();
  };
  const dis = (b, d) => {
    b.disabled = d;
    b.style.opacity = d ? .35 : 1;
    return b;
  };
  const fl = (t, fn, nm) => {
    const l = document.createElement('label');
    l.className = 'tl';
    l.style.cssText += ';display:flex;align-items:center;justify-content:center;position:relative;text-align:center';
    l.textContent = t;
    const inp = document.createElement('input');
    inp.type = 'file';
    inp.accept = 'image/*';
    inp.style.cssText = 'position:absolute;width:1px;height:1px;opacity:0;pointer-events:none';
    inp.onchange = async (e) => {
      const f = e.target.files[0];
      e.target.value = '';
      if (!f)
        return;
      try {
        const u = await imgToData(f, 1536, 3 * TILE);
        fn(u, f);
      }
      catch (err) {
        if (err && err.message === 'big') {
          imgMsgFor = nm;
          imgMsg = '画像は縦横とも' + 3 * TILE + 'px（3×3マス）以内のものだけ追加できます。';
          renderEdMenu();
        }
      }
    };
    l.appendChild(inp);
    return l;
  };
  const showImgMsg = host => {
    if (imgMsg) {
      const em = document.createElement('div');
      em.textContent = imgMsg;
      em.style.cssText = 'color:#f00;font:calc(13 * var(--u))/1.4 system-ui,sans-serif';
      host.appendChild(em);
      imgMsg = '';
    }
  };
  if (edSub === 'player') {
    const r = col1('スタート位置');
    r.style.gap = 'calc(20 * var(--u))';
    r.appendChild(btn('スポーン位置を編集', colMode === 'start', () => {
      colMode = 'start';
      ctool = START;
      sysMode = '';
      msg2('');
      renderEd();
      setEdMenu(false);
    }));
    r.appendChild(btn('当たり判定を編集', colMode === 'player', () => {
      colMode = 'player';
      ctool = 1;
      sysMode = '';
      msg2('');
      renderEd();
      setEdMenu(false);
    }));
    r.appendChild(btn('減速を編集', colMode === 'sl', () => {
      colMode = 'sl';
      ctool = GOAL;
      sysMode = '';
      msg2('');
      renderEd();
      setEdMenu(false);
    }));
    r.appendChild(btn('死ぬマスを編集', colMode === 'dt', () => {
      colMode = 'dt';
      ctool = GOAL;
      sysMode = '';
      msg2('');
      renderEd();
      setEdMenu(false);
    }));
    const ps = col1('プレイヤーの設定');
    ps.style.gap = 'calc(20 * var(--u))';
    const pd = document.createElement('div');
    pd.style.cssText = 'display:flex;flex-direction:column;gap:calc(20 * var(--u));width:100%';
    const stLbl = 'font:var(--fw-b) calc(18 * var(--u)) system-ui,sans-serif;color:#8af';
    const spS = stepper('速さ', () => pset.speed, v => {
      pset.speed = v;
      saveMap();
    }, 1, 16, 1, true);
    spS.firstChild.style.cssText = stLbl;
    pd.appendChild(spS);
    const vwS = stepper('視野（横マス）', () => pset.view, v => {
      pset.view = v;
      saveMap();
    }, 5, 31, 1, true);
    vwS.firstChild.style.cssText = stLbl;
    pd.appendChild(vwS);
    pd.appendChild(btn('暗闇：' + (pset.dark ? 'オン' : 'オフ'), pset.dark, () => {
      pset.dark = !pset.dark;
      saveMap();
      renderEdMenu();
    }));
    if (pset.dark) {
      const dkS = stepper('暗闇の範囲（マス）', () => pset.dn, v => {
        pset.dn = Math.round(v);
        saveMap();
      }, 3, 31, 1, true);
      dkS.firstChild.style.cssText = stLbl;
      pd.appendChild(dkS);
    }
    ps.appendChild(pd);
    ps.appendChild(btn('操作の上下左右反転：' + (pset.flip ? 'オン' : 'オフ'), pset.flip, () => {
      pset.flip = !pset.flip;
      saveMap();
      renderEdMenu();
    }));
    return;
  }
  if (edSub === 'game') {
    const th = col1('サムネイル画像');
    const pv = document.createElement('div');
    pv.style.cssText = 'width:100%;aspect-ratio:' + THUMB_R + ' / 1;background:#000 center / cover no-repeat;border:2px solid #fff;box-sizing:border-box';
    if (gset.img)
      pv.style.backgroundImage = 'url("' + gset.img + '")';
    th.appendChild(pv);
    const tr = document.createElement('div');
    tr.style.cssText = 'display:flex;gap:calc(8 * var(--u));width:100%';
    const fi = document.createElement('input');
    fi.type = 'file';
    fi.accept = 'image/*';
    fi.onchange = async () => {
      const f = fi.files[0];
      fi.value = '';
      if (!f)
        return;
      try {
        setThumb(await makeThumb(f));
      }
      catch (e) {
        console.warn(e);
      }
      renderEdMenu();
    };
    const tadd = btn('画像を追加', false, () => fi.click());
    const tdel = btn('削除', false, async () => {
      if (!(await confirmDel()))
        return;
      setThumb('');
      renderEdMenu();
    });
    tdel.classList.add('dl');
    tadd.style.flex = '1 1 0';
    tdel.style.flex = '1 1 0';
    tadd.style.background = '#000';
    tadd.style.color = '#fff';
    tdel.style.background = '#510';
    tdel.style.color = '#fff';
    [tadd, tdel].forEach(b => {
      b.style.border = '2px solid #fff';
      b.style.webkitAppearance = 'none';
    });
    fi.style.display = 'none';
    tr.append(tadd, tdel, fi);
    th.appendChild(tr);
    th.appendChild(note('遊ぶ画面のマップ一覧に表示されます。未設定のときは黒になります。'));
    const tx = col1('テキスト');
    const ta = document.createElement('textarea');
    ta.value = gset.text;
    ta.maxLength = 40;
    ta.rows = 3;
    ta.placeholder = '';
    ta.style.cssText = 'width:100%;box-sizing:border-box;background:#000;color:#fff;border:2px solid #fff;border-radius:0;padding:calc(8 * var(--u));font:calc(14 * var(--u))/1.5 system-ui,sans-serif;resize:none';
    ta.onchange = () => {
      gset.text = ta.value.slice(0, 40);
      saveMap();
    };
    tx.appendChild(ta);
    tx.appendChild(note('プレイ中、画面右上に表示されます（0〜40文字）。'));
    const cx = col1('クリア時のテキスト');
    const ci = document.createElement('textarea');
    ci.rows = 2;
    ci.value = gset.clr || '';
    ci.style.cssText = 'width:100%;box-sizing:border-box;background:#000;color:#fff;border:2px solid #fff;border-radius:0;padding:calc(8 * var(--u));font:calc(18 * var(--u))/1.4 system-ui,sans-serif;outline:0;resize:none;user-select:text;-webkit-user-select:text';
    ci.onchange = () => {
      gset.clr = clipClr(ci.value);
      ci.value = gset.clr;
      saveMap();
    };
    cx.appendChild(ci);
    cx.appendChild(note('クリアしたときに画面に表示される文字です（8文字まで・改行できます）。空欄なら「クリア」と表示されます。'));
    const g = col1('残り時間');
    const gd = document.createElement('div');
    gd.style.cssText = 'display:flex;flex-direction:column;gap:calc(8 * var(--u));width:100%';
    const tmS = stepper('残り時間', () => gset.time, v => {
      gset.time = v;
      saveMap();
    }, 10, 3600, 1, true);
    tmS.firstChild.style.cssText = 'font:var(--fw-b) calc(18 * var(--u)) system-ui,sans-serif;color:#8af';
    gd.appendChild(tmS);
    g.appendChild(gd);
    g.appendChild(note('10〜3600秒。残り時間が0になると死亡します。'));
    const bg = col1('プレイ中のBGM');
    bg.appendChild(sndRows(sndCfg('menu')));
    const gl = col1('ギミック');
    gl.appendChild(btn('ゴールを編集', colMode === 'goal', () => {
      colMode = 'goal';
      ctool = GOAL;
      sysMode = '';
      msg2('');
      renderEd();
      setEdMenu(false);
    }));
    gl.appendChild(note('ゴールのマスを置けます（複数可）。プレイヤーがそのマスに入るとクリアになります。置いたマスは通れるようになります。現在：' + goals.size + 'マス'));
    const sj = col1('スイッチ');
    sj.appendChild(btn('スイッチを編集', colMode === 'sw' && swKind === 'sw', () => {
      colMode = 'sw';
      swKind = 'sw';
      ctool = GOAL;
      sysMode = '';
      msg2('');
      renderEd();
      setEdMenu(false);
    }));
    sj.appendChild(note('スイッチのマスは通れません。隣から1秒押し続けると、同じ番号の牢屋がすべて開閉します。'));
    const pb = col1('感圧板');
    pb.appendChild(btn('感圧板を編集', colMode === 'sw' && swKind === 'pp', () => {
      colMode = 'sw';
      swKind = 'pp';
      ctool = GOAL;
      sysMode = '';
      msg2('');
      renderEd();
      setEdMenu(false);
    }));
    pb.appendChild(note('キャラ・青鬼・石像が乗っている間、同じ番号の牢屋の状態が反転します（最初閉じている牢屋は開き、最初開いている牢屋は閉まります）。'));
    const sb = col1('石像');
    sb.appendChild(btn('石像を編集', colMode === 'st', () => {
      colMode = 'st';
      ctool = GOAL;
      sysMode = '';
      msg2('');
      renderEd();
      setEdMenu(false);
    }));
    sb.appendChild(note('キャラが石像の方を向いて画面をタップすると、その方向に0.2秒で1マス動きます。'));
    const lb = col1('牢屋');
    lb.appendChild(btn('牢屋を編集', colMode === 'jl', () => {
      colMode = 'jl';
      ctool = GOAL;
      sysMode = '';
      msg2('');
      renderEd();
      setEdMenu(false);
    }));
    lb.appendChild(note('上から 上枠・扉・縦枠 の順に重なります。扉は0.1秒で左へ1マス動きます。'));
    const wb = col1('ワープマス');
    wb.appendChild(btn('ワープマスを編集', colMode === 'wp', () => {
      colMode = 'wp';
      ctool = GOAL;
      sysMode = '';
      msg2('');
      renderEd();
      setEdMenu(false);
    }));
    wb.appendChild(note('番号（1〜64）ごとにワープ先を連携できます。同じ番号のタイルに乗ると別のタイルへ移動します。3つ以上は番号内を順に巡回。青鬼と石像もワープします。プレイ中は透明です。現在：' + wps.size + 'マス'));
    const ib = col1('滑るマス');
    ib.appendChild(btn('滑るマスを編集', colMode === 'ice', () => {
      colMode = 'ice';
      ctool = GOAL;
      sysMode = '';
      msg2('');
      renderEd();
      setEdMenu(false);
    }));
    ib.appendChild(note('滑るマスに乗ると、壁などにぶつかるか滑らないマスに出るまで、同じ方向に滑り続けます。滑っている間は操作できません。現在：' + ice.size + 'マス'));
    return;
  }
  if (edSub === 'oni') {
    const oc = col1('');
    oc.appendChild(oniSysMenu());
    return;
  }
  const r2 = sec('');
  r2.style.flexDirection = 'column';
  r2.style.alignItems = 'stretch';
  for (let n = 1; n <= LMAX; n++) {
    const sel = btn(LN(n), edSel && !colMode && !sysMode && cl === n, () => {
      setLayer(n);
      setEdMenu(false);
    });
    const eye = btn(vis[n - 1] ? '表示' : '非表示', false, () => {
      vis[n - 1] = !vis[n - 1];
      renderEdMenu();
    });
    r2.appendChild(rowOf(sel, eye));
  }
  const r4 = sec('');
  r4.style.flexDirection = 'column';
  r4.style.alignItems = 'stretch';
  let wV = AW == null ? DEFSZ : AW, hV = AH == null ? DEFSZ : AH;
  const szLbl = 'font:var(--fw-b) calc(18 * var(--u)) system-ui,sans-serif;color:#8af';
  const wS = stepper('横', () => wV, v => {
    wV = v;
  }, 1, MAXSZ, 1, true);
  wS.firstChild.style.cssText = szLbl;
  r4.appendChild(wS);
  const hS = stepper('縦', () => hV, v => {
    hV = v;
  }, 1, MAXSZ, 1, true);
  hS.firstChild.style.cssText = szLbl;
  r4.appendChild(hS);
  r4.appendChild(btn('マップサイズを適用', true, () => setMapSize(wV, hV)));
  r4.appendChild(btn('部屋を編集', colMode === 'rm', () => {
    colMode = 'rm';
    ctool = GOAL;
    sysMode = '';
    msg2('');
    renderEd();
    setEdMenu(false);
  }));
  r4.appendChild(btn('太線グリッド：' + (thickGrid ? thickGrid + '×' + thickGrid + 'マス' : 'なし'), thickGrid > 0, () => {
    thickGrid = thickGrid === 0 ? 3 : thickGrid === 3 ? 4 : 0; // なし → 3×3 → 4×4 → なし
    renderEdMenu();
  }));
  m.insertBefore(r4.parentNode, r2.parentNode);
}
function setTool(i) {
  tool = i;
  msg2('');
  renderEd();
}
const mapEntry = (id, img, blob) => ({ id, img, blob, w: img.width / TILE, h: img.height / TILE, sel: { x: 0, y: 0, w: 1, h: 1 } });
function onMapImg(e) {
  const f = e.target.files[0];
  e.target.value = '';
  if (!f)
    return;
  msg2('');
  rangeMode = true;
  const blob = f.slice(0, f.size, f.type), url = URL.createObjectURL(blob), img = new Image();
  img.onload = () => {
    URL.revokeObjectURL(url);
    cropOpen(img);
  };
  img.onerror = () => msg2('画像を読み込めませんでした。');
  img.src = url;
}
ed.addEventListener('pointerdown', e => {
  const t = e.target.closest('.mapThumb');
  if (!t || mapDrag)
    return;
  mapLp = { id: e.pointerId, x: e.clientX, y: e.clientY };
  clearTimeout(mapDragTimer);
  mapDragTimer = setTimeout(() => {
    mapMovedOrder = false;
    mapDrag = { id: mapLp.id, el: t, px: mapLp.x, py: mapLp.y };
    if (navigator.vibrate)
      navigator.vibrate(15);
    applyMapDrag();
  }, 400);
});
addEventListener('pointermove', e => {
  if (mapLp && !mapDrag && e.pointerId === mapLp.id && Math.hypot(e.clientX - mapLp.x, e.clientY - mapLp.y) > 10) {
    clearTimeout(mapDragTimer);
    mapLp = null;
    return;
  }
  if (mapDrag && e.pointerId === mapDrag.id) {
    mapDrag.px = e.clientX;
    mapDrag.py = e.clientY;
    updateMapDrag();
  }
});
function endMapDrag(e) {
  clearTimeout(mapDragTimer);
  mapLp = null;
  if (!mapDrag || e.pointerId !== mapDrag.id)
    return;
  mapDrag.el.classList.remove('drag');
  mapDrag.el.style.transform = '';
  mapDrag = null;
  mapNoClick = true;
  setTimeout(() => {
    mapNoClick = false;
  }, 150);
  if (mapMovedOrder) {
    mapMovedOrder = false;
    renderEd();
    saveMap();
  }
}
addEventListener('pointerup', endMapDrag);
addEventListener('pointercancel', endMapDrag);
function applyMapDrag() {
  const el = mapDrag.el;
  el.classList.add('drag');
  el.style.transform = '';
  const r = el.getBoundingClientRect();
  el.style.transform = 'translate(' + (mapDrag.px - r.left - r.width / 2) + 'px,' + (mapDrag.py - r.top - r.height / 2) + 'px) scale(1.08)';
}
function updateMapDrag() {
  if (!mapThumbRow || !mapDrag)
    return;
  const a = mapDrag.el, idA = +a.dataset.id, idxA = mapImgs.findIndex(m => m.id === idA);
  if (idxA < 0)
    return;
  for (const b of mapThumbRow.children) {
    if (b === a)
      continue;
    const idB = +b.dataset.id, idxB = mapImgs.findIndex(m => m.id === idB);
    if (idxB < 0)
      continue;
    const r = b.getBoundingClientRect();
    if (mapDrag.px > r.left && mapDrag.px < r.right && mapDrag.py > r.top && mapDrag.py < r.bottom) {
      mapImgs.splice(idxB, 0, mapImgs.splice(idxA, 1)[0]);
      mapMovedOrder = true;
      mapThumbRow.insertBefore(a, idxB > idxA ? b.nextSibling : b);
      break;
    }
  }
  applyMapDrag();
}
// ==========================================================
// エディタ：画像クロップ
// ==========================================================

const crop = $('crop'), ccv = $('cropCv'), cg = ccv.getContext('2d');
let cImg = null, cSel = null, cSnap = true, cA = null, cK = 1;
function cropOpen(img) {
  cImg = img;
  ccv.width = img.width;
  ccv.height = img.height;
  cSel = { x: 0, y: 0, w: img.width, h: img.height };
  cSnap = true;
  crop.classList.add('on');
  cropFit();
  cropDraw();
}
function cropFit() {
  if (!cImg)
    return;
  const w = crop.querySelector('.cw');
  cK = Math.min(w.clientWidth / cImg.width, w.clientHeight / cImg.height, 8);
  ccv.style.width = cImg.width * cK + 'px';
  ccv.style.height = cImg.height * cK + 'px';
}
addEventListener('resize', () => {
  if (crop.classList.contains('on')) {
    cropFit();
    cropDraw();
  }
});
function cropPt(e) {
  const r = ccv.getBoundingClientRect();
  return { x: Math.max(0, Math.min(ccv.width - .001, (e.clientX - r.left) * ccv.width / r.width)), y: Math.max(0, Math.min(ccv.height - .001, (e.clientY - r.top) * ccv.height / r.height)) };
}
function cropRect(a, b) {
  let x0 = Math.min(a.x, b.x), x1 = Math.max(a.x, b.x), y0 = Math.min(a.y, b.y), y1 = Math.max(a.y, b.y);
  if (cSnap) {
    x0 = Math.floor(x0 / TILE) * TILE;
    y0 = Math.floor(y0 / TILE) * TILE;
    x1 = (Math.floor(x1 / TILE) + 1) * TILE;
    y1 = (Math.floor(y1 / TILE) + 1) * TILE;
  }
  x0 = Math.floor(x0);
  y0 = Math.floor(y0);
  x1 = Math.min(ccv.width, Math.ceil(x1));
  y1 = Math.min(ccv.height, Math.ceil(y1));
  return { x: x0, y: y0, w: Math.max(1, x1 - x0), h: Math.max(1, y1 - y0) };
}
function cropDraw() {
  const W = ccv.width, H = ccv.height, s = cSel;
  cg.clearRect(0, 0, W, H);
  cg.imageSmoothingEnabled = false;
  cg.drawImage(cImg, 0, 0);
  cg.fillStyle = 'rgba(0,0,0,.6)';
  cg.fillRect(0, 0, W, s.y);
  cg.fillRect(0, s.y + s.h, W, H - s.y - s.h);
  cg.fillRect(0, s.y, s.x, s.h);
  cg.fillRect(s.x + s.w, s.y, W - s.x - s.w, s.h);
  if (cSnap) {
    cg.strokeStyle = 'rgba(255,255,255,.5)';
    cg.lineWidth = 1 / cK;
    cg.beginPath();
    for (let x = s.x + TILE; x < s.x + s.w; x += TILE) {
      cg.moveTo(x, s.y);
      cg.lineTo(x, s.y + s.h);
    }
    for (let y = s.y + TILE; y < s.y + s.h; y += TILE) {
      cg.moveTo(s.x, y);
      cg.lineTo(s.x + s.w, y);
    }
    cg.stroke();
  }
  cg.strokeStyle = '#f00';
  cg.lineWidth = 2 / cK;
  cg.strokeRect(s.x, s.y, s.w, s.h);
  $('cropInfo').textContent = 'ドラッグで範囲を選択 ／ 選択中: ' + Math.ceil(s.w / TILE) + '×' + Math.ceil(s.h / TILE) + 'マス（' + s.w + '×' + s.h + 'px）';
}
ccv.onpointerdown = e => {
  cA = cropPt(e);
  ccv.setPointerCapture(e.pointerId);
  cSel = cropRect(cA, cA);
  cropDraw();
};
ccv.onpointermove = e => {
  if (cA) {
    cSel = cropRect(cA, cropPt(e));
    cropDraw();
  }
};
ccv.onpointerup = ccv.onpointercancel = () => {
  cA = null;
};
$('cropNo').onclick = () => {
  crop.classList.remove('on');
  cImg = null;
};
$('cropOk').onclick = () => {
  const s = cSel, w = Math.ceil(s.w / TILE) * TILE, h = Math.ceil(s.h / TILE) * TILE, c = document.createElement('canvas');
  c.width = w;
  c.height = h;
  c.getContext('2d').drawImage(cImg, s.x, s.y, s.w, s.h, 0, 0, s.w, s.h);
  crop.classList.remove('on');
  cImg = null;
  rangeMode = true;
  c.toBlob(b => {
    if (!b) {
      msg2('トリミングに失敗しました。');
      return;
    }
    loadImageFromBlob(b).then(img => {
      const id = mapImgs.reduce((a, m) => Math.max(a, m.id), 0) + 1;
      mapImgs.push(mapEntry(id, img, b));
      curImg = id;
      colMode = '';
      sysMode = '';
      tool = 3;
      renderEd();
      saveMap();
    }).catch(() => msg2('画像を読み込めませんでした。'));
  }, 'image/png');
};
// ==========================================================
// エディタ：画像ピッカー・描画・ペイント・ズーム／パン
// ==========================================================

function buildPick(m) {
  if (pickImg !== m.id) {
    pickImg = m.id;
    pickOx = pickOy = 0;
  }
  const w = document.createElement('div');
  w.style.cssText = 'flex:1 0 100%;height:calc(var(--sh) * 0.34);position:relative;overflow:hidden;background:#000;border:2px solid #8af;touch-action:none;-webkit-overflow-scrolling:touch';
  const c = document.createElement('canvas');
  c.width = m.img.width;
  c.height = m.img.height;
  pickCv = c;
  c.style.cssText = 'display:block;position:absolute;left:' + pickOx + 'px;top:' + pickOy + 'px;image-rendering:pixelated;width:' + m.w * pickCell + 'px;height:' + m.h * pickCell + 'px;touch-action:none;background:repeating-conic-gradient(#555 0 25%,#777 0 50%) 0 0/calc(16 * var(--u)) calc(16 * var(--u))';
  const cell = e => {
    const r = c.getBoundingClientRect();
    return { x: Math.max(0, Math.min(m.w - 1, Math.floor((e.clientX - r.left) / r.width * m.w))), y: Math.max(0, Math.min(m.h - 1, Math.floor((e.clientY - r.top) / r.height * m.h))) };
  };
  const setSel = (a, b) => {
    m.sel = { x: Math.min(a.x, b.x), y: Math.min(a.y, b.y), w: Math.abs(a.x - b.x) + 1, h: Math.abs(a.y - b.y) + 1 };
    drawPick(m);
  };
  const pk = new Map();
  let pz = null;
  c.onpointerdown = e => {
    pk.set(e.pointerId, { x: e.clientX, y: e.clientY });
    c.setPointerCapture(e.pointerId);
    if (pk.size >= 2) {
      if (!panMode)
        return;
      if (pkDrag && pkDrag.prev) {
        m.sel = pkDrag.prev;
        drawPick(m);
      }
      pkDrag = null;
      const [a, b] = [...pk.values()];
      pz = { d: Math.hypot(a.x - b.x, a.y - b.y) || 1, z: pickCell };
      return;
    }
    pkDrag = { id: e.pointerId, sx: e.clientX, sy: e.clientY, ox: pickOx, oy: pickOy, a: cell(e), prev: { ...m.sel } };
    if (rangeMode && !panMode)
      setSel(pkDrag.a, pkDrag.a);
  };
  c.onpointermove = e => {
    if (pk.has(e.pointerId))
      pk.set(e.pointerId, { x: e.clientX, y: e.clientY });
    if (pz) {
      if (pk.size < 2)
        return;
      const [a, b] = [...pk.values()], d = Math.hypot(a.x - b.x, a.y - b.y) || 1, mx = (a.x + b.x) / 2, my = (a.y + b.y) / 2, wr = w.getBoundingClientRect();
      const bl = wr.left + w.clientLeft, bt = wr.top + w.clientTop, ux = (mx - bl - pickOx) / pickCell, uy = (my - bt - pickOy) / pickCell;
      pickCell = Math.max(.02, Math.min(160, pz.z * d / pz.d));
      c.style.width = m.w * pickCell + 'px';
      c.style.height = m.h * pickCell + 'px';
      pickOx = mx - bl - ux * pickCell;
      pickOy = my - bt - uy * pickCell;
      c.style.left = pickOx + 'px';
      c.style.top = pickOy + 'px';
      return;
    }
    if (!pkDrag || e.pointerId !== pkDrag.id)
      return;
    if (rangeMode && !panMode) {
      setSel(pkDrag.a, cell(e));
      return;
    }
    if (!panMode)
      return;
    pickOx = pkDrag.ox + (e.clientX - pkDrag.sx);
    pickOy = pkDrag.oy + (e.clientY - pkDrag.sy);
    c.style.left = pickOx + 'px';
    c.style.top = pickOy + 'px';
  };
  c.onpointerup = e => {
    pk.delete(e.pointerId);
    if (!pk.size)
      pz = null;
    if (pkDrag && e.pointerId === pkDrag.id && (!rangeMode || panMode) && Math.hypot(e.clientX - pkDrag.sx, e.clientY - pkDrag.sy) < 8) {
      setSel(pkDrag.a, pkDrag.a);
    }
    if (pkDrag && e.pointerId === pkDrag.id)
      pkDrag = null;
  };
  c.onpointercancel = e => {
    pk.delete(e.pointerId);
    if (!pk.size)
      pz = null;
    pkDrag = null;
  };
  w.appendChild(c);
  drawPick(m);
  applyPick();
  return w;
}
function drawPick(m) {
  if (!pickCv)
    return;
  const g = pickCv.getContext('2d'), W = pickCv.width, H = pickCv.height, s = m.sel;
  g.clearRect(0, 0, W, H);
  g.imageSmoothingEnabled = false;
  g.drawImage(m.img, 0, 0);
  g.strokeStyle = 'rgba(255,255,255,.4)';
  g.lineWidth = 1.5;
  g.beginPath();
  for (let x = TILE; x < W; x += TILE) {
    g.moveTo(x, 0);
    g.lineTo(x, H);
  }
  for (let y = TILE; y < H; y += TILE) {
    g.moveTo(0, y);
    g.lineTo(W, y);
  }
  g.stroke();
  g.fillStyle = 'rgba(255,0,0,.25)';
  g.fillRect(s.x * TILE, s.y * TILE, s.w * TILE, s.h * TILE);
  g.strokeStyle = '#f00';
  g.lineWidth = 4;
  g.strokeRect(s.x * TILE + 2, s.y * TILE + 2, s.w * TILE - 4, s.h * TILE - 4);
}
function edView() {
  const k = cv.width / STG.w, vh = Math.max(TILE, cv.height - ed.offsetHeight * k);
  return { k, cx: cv.width / 2, cy: vh / 2 };
}
function clampCam() {
  const M = TILE * 8;
  edCam.x = Math.max(bx0() * TILE - M, Math.min((bx1() + 1) * TILE + M, edCam.x));
  edCam.y = Math.max(by0() * TILE - M, Math.min((by1() + 1) * TILE + M, edCam.y));
}
function setZoomAt(px, py, nz) {
  nz = Math.max(.2, Math.min(4, nz));
  const v = edView();
  const wx = edCam.x + (px - v.cx) / edZoom, wy = edCam.y + (py - v.cy) / edZoom;
  edZoom = nz;
  edCam.x = wx - (px - v.cx) / nz;
  edCam.y = wy - (py - v.cy) / nz;
  clampCam();
}
function edCell(e) {
  const v = edView();
  const x = Math.floor((edCam.x + ((e.clientX - STG.x) * v.k - v.cx) / edZoom) / TILE), y = Math.floor((edCam.y + ((e.clientY - STG.y) * v.k - v.cy) / edZoom) / TILE);
  return inMap(x, y) ? { x, y } : null;
}
function paint(c) {
  const key = ckey(c.x, c.y);
  if (colMode === 'start') {
    if (ctool === START) {
      setSp(key, 1);
      setPc(key, undefined);
      setGl(key, undefined);
      setSw(key, undefined);
      setSt(key, undefined);
      setJl(key, undefined);
      setVn(key, undefined);
      if (onis.has(key))
        setOni(key, undefined);
    }
    else if (starts.size > 1)
      setSp(key, undefined);
    return;
  }
  if (colMode === 'goal') {
    if (ctool === GOAL) {
      if (starts.has(key) || sws.has(key) || jls.has(key) || sts.has(key) || pps.has(key))
        return;
      setGl(key, 1);
      setDt(key, undefined);
      setWp(key, undefined);
      setPc(key, undefined);
    }
    else
      setGl(key, undefined);
    return;
  }
  if (colMode === 'sw') {
    if (ctool === GOAL) {
      if (swKind === 'pp') {
        if (goals.has(key) || jls.has(key))
          return;
        setSw(key, undefined);
        setPp(key, swGrp);
        setPc(key, undefined);
      }
      else {
        if (starts.has(key) || goals.has(key) || jls.has(key) || onis.has(key) || sts.has(key))
          return;
        setPp(key, undefined);
        setSw(key, swGrp);
        setPc(key, undefined);
      }
    }
    else {
      setSw(key, undefined);
      setPp(key, undefined);
    }
    return;
  }
  if (colMode === 'ice') {
    if (ctool === GOAL) {
      if (pcol.has(key) || sws.has(key) || jls.has(key))
        return;
      setIc(key, 1);
    }
    else
      setIc(key, undefined);
    return;
  }
  if (colMode === 'wp') {
    if (ctool === GOAL) {
      if (starts.has(key) || goals.has(key) || pcol.has(key) || sws.has(key) || jls.has(key) || sts.has(key) || pps.has(key) || dts.has(key))
        return;
      setWp(key, swGrp);
    }
    else
      setWp(key, undefined);
    return;
  }
  if (colMode === 'vn') {
    if (ctool === GOAL) {
      if (starts.has(key) || onis.has(key) || sws.has(key) || jls.has(key))
        return;
      setVn(key, 1);
    }
    else
      setVn(key, undefined);
    return;
  }
  if (colMode === 'rm') {
    if (ctool === GOAL)
      setRm(key, rmSel);
    else
      setRm(key, undefined);
    return;
  }
  if (colMode === 'sl') {
    if (ctool === GOAL) {
      if (starts.has(key) || goals.has(key) || pcol.has(key) || sws.has(key) || jls.has(key))
        return;
      if (wps.has(key))
        return;
      setSl(key, 1);
    }
    else
      setSl(key, undefined);
    return;
  }
  if (colMode === 'dt') {
    if (ctool === GOAL) {
      if (starts.has(key) || goals.has(key) || pcol.has(key) || sws.has(key) || jls.has(key))
        return;
      if (wps.has(key))
        return;
      setDt(key, 1);
    }
    else
      setDt(key, undefined);
    return;
  }
  if (colMode === 'st') {
    if (ctool === GOAL) {
      if (starts.has(key) || goals.has(key) || sws.has(key) || jls.has(key) || onis.has(key))
        return;
      setSt(key, 1);
      setPc(key, undefined);
    }
    else
      setSt(key, undefined);
    return;
  }
  if (colMode === 'jl') {
    if (ctool === GOAL) {
      if (starts.has(key) || goals.has(key) || sws.has(key) || onis.has(key) || sts.has(key) || pps.has(key))
        return;
      setJl(key, swGrp);
    }
    else
      setJl(key, undefined);
    return;
  }
  if (colMode === 'ostart') {
    if (ctool === 0) {
      setOni(key, undefined);
      return;
    }
    if (ocol.has(key) || starts.has(key) || jls.has(key) || sws.has(key) || sts.has(key) || vns.has(key))
      return;
    setOni(key, { s: oniSpeed, m: oniMode, ax: oniAxis, db: dm.on ? 1 : 0, dn: dm.n, di: dm.i, ds: dm.s, k: oniSk ? sid(oniSk) : '', w: oniWall, dh: oniDash, bk: dmSk ? sid(dmSk) : '', bs: dm.snd || '', at: oniAt, lp: oniLoop ? oniLoopSec : 0, lt: dm.lt ? dm.ln : 0, lc: dm.lc, li: dm.li, lf: dm.lf ? 1 : 0, ls: dm.ls || '' });
    return;
  }
  if (colMode === 'pat') {
    if (ctool >= 1 && ctool <= 4) {
      if (!ocol.has(key))
        setPat(key, ctool);
    }
    else
      setPat(key, undefined);
    return;
  }
  if (colMode === 'jz') {
    if (!jls.has(key))
      return;
    setJz(key, ctool === SNEAK ? 1 : undefined);
    return;
  }
  if (colMode === 'sneak') {
    setTri(cl - 1, key, ctool === SNEAK ? 3 : undefined);
    return;
  }
  if (colMode === 'player') {
    if (ctool === 1) {
      if (starts.has(key) || goals.has(key))
        return;
      setPc(key, 1);
    }
    else
      setPc(key, undefined);
    return;
  }
  if (colMode === 'oni') {
    if (ctool === 1) {
      if (onis.has(key))
        return;
      setOc(key, 1);
    }
    else
      setOc(key, undefined);
    return;
  }
  const li = cl - 1;
  if (tool === ERASE) {
    setLay(li, key, undefined);
    return;
  }
  const m = imgById(curImg);
  if (!m)
    return;
  const q = m.sel || { x: 0, y: 0, w: m.w, h: m.h };
  for (let dy = 0; dy < q.h; dy++)
    for (let dx = 0; dx < q.w; dx++) {
      const x = c.x + dx, y = c.y + dy;
      if (inMap(x, y))
        setLay(li, ckey(x, y), { i: m.id, x: q.x + dx, y: q.y + dy });
    }
}
function pinchPts() {
  const [a, b] = [...ptrs.values()], k = cv.width / STG.w;
  return { d: Math.hypot(a.x - b.x, a.y - b.y) || 1, mx: (a.x + b.x) / 2 * k, my: (a.y + b.y) / 2 * k };
}
function pinchStart() {
  const p = pinchPts(), v = edView();
  pinch = { d: p.d, z: edZoom, wx: edCam.x + (p.mx - v.cx) / edZoom, wy: edCam.y + (p.my - v.cy) / edZoom };
  panDrag = null;
}
function pinchMove() {
  const p = pinchPts(), v = edView();
  edZoom = Math.max(.2, Math.min(4, pinch.z * p.d / pinch.d));
  edCam.x = pinch.wx - (p.mx - v.cx) / edZoom;
  edCam.y = pinch.wy - (p.my - v.cy) / edZoom;
  clampCam();
}
addEventListener('pointermove', e => {
  if (!editing)
    return;
  if (ptrs.has(e.pointerId))
    ptrs.set(e.pointerId, { x: e.clientX, y: e.clientY });
  if (pinch && ptrs.size >= 2) {
    pinchMove();
    return;
  }
  if (panDrag && e.pointerId === panDrag.id) {
    const k = cv.width / STG.w;
    edCam.x = panDrag.cx - (e.clientX - panDrag.sx) * k / edZoom;
    edCam.y = panDrag.cy - (e.clientY - panDrag.sy) * k / edZoom;
    clampCam();
    return;
  }
  if (painting && e.pointerId === paintId) {
    const c = edCell(e);
    if (c)
      paint(c);
  }
});
function upPtr(e) {
  if (!ptrs.delete(e.pointerId))
    return;
  if (pinch) {
    if (ptrs.size < 2) {
      pinch = null;
      if (ptrs.size === 1 && edPan()) {
        const [id, p] = [...ptrs.entries()][0];
        panDrag = { id, sx: p.x, sy: p.y, cx: edCam.x, cy: edCam.y };
      }
    }
  }
  else if (panDrag && panDrag.id === e.pointerId)
    panDrag = null;
}
addEventListener('pointerup', upPtr);
addEventListener('pointercancel', upPtr);
const endPaint = e => {
  if (e.pointerId === paintId)
    endStroke();
};
addEventListener('pointerup', endPaint);
addEventListener('pointercancel', endPaint);
addEventListener('wheel', e => {
  if (!editing || !edPan() || e.target.closest('#ed,#crop,#menu,#edMenu,#edMenuBg,#sfxDlg,#dbgDlg'))
    return;
  e.preventDefault();
  const k = cv.width / STG.w;
  if (e.ctrlKey || e.metaKey) {
    setZoomAt((e.clientX - STG.x) * k, (e.clientY - STG.y) * k, edZoom * Math.exp(-e.deltaY * .01));
  }
  else {
    edCam.x += e.deltaX * k / edZoom;
    edCam.y += e.deltaY * k / edZoom;
    clampCam();
  }
}, { passive: false });
function startEdit() {
  go('edit');
  $('menu').classList.remove('open');
  setEdMenu(false);
  editing = true;
  edCam = { x: start.x * TILE + HALF, y: start.y * TILE + HALF };
  edZoom = 1;
  panMode = false;
  panDrag = null;
  pinch = null;
  ptrs.clear();
  document.body.classList.add('editing');
  setLayer(cl);
  edSel = false;
  edBarVis();
  for (const k in keys)
    keys[k] = false;
  vec = { x: 0, y: 0 };
  resetPlayer();
}
function exitEdit() {
  setEdMenu(false);
  endStroke();
  editing = false;
  painting = false;
  panMode = false;
  panDrag = null;
  pinch = null;
  ptrs.clear();
  document.body.classList.remove('editing');
  resetPlayer();
  saveMap();
  mKind = 'manage';
  renderMaps();
  go('maps');
}
edDone.onclick = () => {
  if (colMode || sysMode) {
    endStroke();
    colMode = '';
    sysMode = '';
    msg2('');
    setPan(false);
    renderEd();
    setEdMenu(true, true);
    return;
  }
  endStroke();
  edSel = false;
  msg2('');
  setPan(false);
  renderEd();
  saveMap();
  setEdMenu(true, true);
};
// ==========================================================
// マップ：シリアライズ
// ==========================================================

function serMap() {
  const T = [];
  tiles.forEach((v, k) => T.push([kx(k), ky(k), v]));
  const Ls = lay.map(L => {
    const a = [];
    L.forEach((c, k) => a.push([kx(k), ky(k), c.i, c.x, c.y]));
    return a;
  });
  const O = [];
  onis.forEach((v, k) => O.push([kx(k), ky(k), v.s, 1, v.m, v.ax, v.db, v.dn, v.di, v.ds, v.k == null ? '' : v.k, v.w ? 1 : 0, v.bk == null ? '' : v.bk, v.bs == null ? '' : v.bs, v.at || 0, v.lp || 0, v.lt || 0, v.lc || '#ff0', v.li || 1.5, v.lf === 0 ? 0 : 1, v.ls == null ? '' : v.ls, v.dh ? 1 : 0]));
  const P = [];
  pcol.forEach((v, k) => P.push([kx(k), ky(k)]));
  const C = [];
  ocol.forEach((v, k) => C.push([kx(k), ky(k)]));
  const SP = [...starts.keys()].map(k => [kx(k), ky(k)]);
  const TR = tri.map(M => {
    const a = [];
    M.forEach((v, k) => a.push([kx(k), ky(k)]));
    return a;
  });
  const PT = [];
  pat.forEach((v, k) => PT.push([kx(k), ky(k), v]));
  const GL = [];
  goals.forEach((v, k) => GL.push([kx(k), ky(k)]));
  const SW = [];
  sws.forEach((v, k) => SW.push([kx(k), ky(k), v]));
  const JL = [];
  jls.forEach((v, k) => JL.push([kx(k), ky(k), v]));
  const PP = [];
  pps.forEach((v, k) => PP.push([kx(k), ky(k), v]));
  const ST = [];
  sts.forEach((v, k) => ST.push([kx(k), ky(k)]));
  const JZ = [];
  jz.forEach((v, k) => JZ.push([kx(k), ky(k)]));
  const DT = [];
  dts.forEach((v, k) => DT.push([kx(k), ky(k)]));
  const RM = [];
  rooms.forEach((n, k) => RM.push([kx(k), ky(k), n]));
  const SL = [];
  slows.forEach((v, k) => SL.push([kx(k), ky(k)]));
  const VN = [];
  vns.forEach((v, k) => VN.push([kx(k), ky(k)]));
  const WP = [];
  wps.forEach((v, k) => WP.push([kx(k), ky(k), v]));
  const IC = [];
  ice.forEach((v, k) => IC.push([kx(k), ky(k)]));
  return { v: 5, tri: TR, w: AW, h: AH, tiles: T, pcol: P, ocol: C, pat: PT, goals: GL, sws: SW, pp: PP, st: ST, jls: JL, jz: JZ, ic: IC, dt: DT, sl: SL, rm: RM, vn: VN, wp: WP, start, starts: SP, pset: { s: pset.speed, v: pset.view, f: pset.flip ? 1 : 0, d: pset.dark ? 1 : 0, dn: pset.dn }, gset: { t: gset.time, x: gset.text, cx: gset.clr || '', im: gset.img || '', jo: gset.jo.slice(0, GMAX) }, lay: Ls, onis: O };
}
// ==========================================================
// マップ：保存／読込（IndexedDB）
// ==========================================================

let maps = [{ id: 1, name: 'マップ1', w: DEFSZ, h: DEFSZ }], curMapId = 1;
const emptyMapDoc = () => ({ v: 3, w: DEFSZ, h: DEFSZ, tiles: [], pcol: [], ocol: [], start: { x: 0, y: 0 }, lay: Array.from({ length: LMAX }, () => []) });
const dbGet = async (k) => {
  const db = await openDB();
  return new Promise((res, rej) => {
    const r = db.transaction(STORE, 'readonly').objectStore(STORE).get(k);
    r.onsuccess = () => res(r.result);
    r.onerror = () => rej(r.error);
  });
};
const dbPut = async (k, v) => {
  let err;
  for (let i = 0; i < 3; i++) {
    try {
      const db = await openDB();
      return await new Promise((res, rej) => {
        const tx = dbTx(db, 'readwrite');
        tx.objectStore(STORE).put(v, k);
        tx.oncomplete = res;
        tx.onerror = () => rej(tx.error);
        tx.onabort = () => rej(tx.error || new Error('abort'));
      });
    }
    catch (e) {
      err = e;
      dbPromise = null;
      dbHandle = null;
      await new Promise(r => setTimeout(r, 150 * (i + 1)));
    }
  }
  throw err;
};
const dbDel = async (k) => {
  const db = await openDB();
  return new Promise((res, rej) => {
    const tx = db.transaction(STORE, 'readwrite');
    tx.objectStore(STORE).delete(k);
    tx.oncomplete = res;
    tx.onerror = () => rej(tx.error);
  });
};
async function saveMeta() {
  try {
    await dbPut('maps', maps.map(x => ({ ...x })));
    await dbPut('curMap', curMapId);
  }
  catch (e) {
    console.warn(e);
  }
}
let saveChain = Promise.resolve(), lastSavedStr = '', saveToastT = 0;
function saveToast(t) {
  let d = document.getElementById('saveToast');
  if (!d) {
    d = document.createElement('div');
    d.id = 'saveToast';
    d.style.cssText = 'position:fixed;left:50%;top:calc(12 * var(--u));transform:translateX(-50%);z-index:99999;background:#c0392b;color:#fff;padding:calc(8 * var(--u)) calc(14 * var(--u));border-radius:calc(8 * var(--u));font-size:calc(14 * var(--u));font-weight:bold;max-width:calc(var(--sw) * 0.9);text-align:center;pointer-events:none';
    $('stage').appendChild(d);
  }
  d.textContent = t;
  d.style.display = '';
  clearTimeout(saveToastT);
  saveToastT = setTimeout(() => {
    d.style.display = 'none';
  }, 6000);
}
function mapSnapshot() {
  const id = curMapId, data = serMap(), imgs = mapImgs.map(m => ({ id: m.id, blob: m.blob }));
  const me = maps.find(x => x.id === id);
  if (me) {
    me.w = AW;
    me.h = AH;
  }
  return { id, data, imgs, list: maps.map(x => ({ ...x })), str: id + ':' + JSON.stringify(data) + ':' + imgs.map(m => m.id).join(',') };
}
function putSnapshot(db, s) {
  return new Promise((res, rej) => {
    const tx = dbTx(db, 'readwrite'), st = tx.objectStore(STORE);
    st.put(s.data, 'map:' + s.id);
    st.put(s.imgs, 'mapImgs');
    st.put(s.list, 'maps');
    st.put(s.id, 'curMap');
    tx.oncomplete = res;
    tx.onerror = () => rej(tx.error);
    tx.onabort = () => rej(tx.error || new Error('abort'));
  });
}
async function writeSnapshot(s) {
  let err;
  for (let i = 0; i < 4; i++) {
    try {
      await putSnapshot(await openDB(), s);
      lastSavedStr = s.str;
      return true;
    }
    catch (e) {
      err = e;
      dbPromise = null;
      dbHandle = null;
      await new Promise(r => setTimeout(r, 200 * (i + 1)));
    }
  }
  console.warn('マップの保存に失敗しました:', err);
  saveToast('保存に失敗しました。ストレージの空き容量やブラウザの設定を確認してください');
  return false;
}
function saveMap() {
  if (!curMapId)
    return Promise.resolve();
  const s = mapSnapshot();
  saveChain = saveChain.then(() => writeSnapshot(s), () => writeSnapshot(s));
  return saveChain;
}
function isEditing() {
  return document.body.classList.contains('editing') && !!curMapId;
}
function saveIfDirty() {
  if (!isEditing())
    return;
  try {
    const s = mapSnapshot();
    if (s.str !== lastSavedStr) {
      saveChain = saveChain.then(() => writeSnapshot(s), () => writeSnapshot(s));
    }
  }
  catch (e) {
    console.warn(e);
  }
}
function flushNow() {
  if (!isEditing())
    return;
  try {
    const s = mapSnapshot();
    if (s.str === lastSavedStr)
      return;
    if (dbHandle) {
      putSnapshot(dbHandle, s).then(() => {
        lastSavedStr = s.str;
      }, () => {
      });
    }
    else
      saveChain = saveChain.then(() => writeSnapshot(s), () => writeSnapshot(s));
  }
  catch (e) {
    console.warn(e);
  }
}
setInterval(saveIfDirty, 1000);
addEventListener('pagehide', flushNow);
addEventListener('beforeunload', flushNow);
document.addEventListener('visibilitychange', () => {
  if (document.hidden)
    flushNow();
});
try {
  if (navigator.storage && navigator.storage.persist)
    navigator.storage.persist();
}
catch (e) {
}
function applyMap(m) {
  pset = { speed: 4, view: 11, flip: false, dark: false, dn: 9 };
  gset = { time: 240, text: '', clr: '', img: '', jo: new Array(GMAX).fill(0) };
  snk = new Array(LMAX).fill(true);
  tri = Array.from({ length: LMAX }, () => new Map());
  tiles = new Map();
  pcol = new Map();
  ocol = new Map();
  pat = new Map();
  lay = Array.from({ length: LMAX }, () => new Map());
  AW = DEFSZ;
  AH = DEFSZ;
  start = { x: 0, y: 0 };
  starts = new Map([[ckey(0, 0), 1]]);
  goals = new Map();
  sws = new Map();
  sts = new Map();
  pps = new Map();
  jls = new Map();
  jz = new Map();
  ice = new Map();
  dts = new Map();
  slows = new Map();
  rooms = new Map();
  vns = new Map();
  wps = new Map();
  onis = new Map();
  hist.length = 0;
  updUndo();
  imgC.clear();
  if (m && Array.isArray(m.tiles)) {
    const addT = (x, y, v) => {
      if (!inRange(x, y))
        return;
      if (v === 3)
        tiles.set(ckey(x, y), 3);
      else if (v === 1 && !(m.v >= 3)) {
        pcol.set(ckey(x, y), 1);
        ocol.set(ckey(x, y), 1);
      }
    };
    if (m.pset && typeof m.pset === 'object') {
      const q = m.pset, n = (v, a, b, d) => {
        v = Number(v);
        return Number.isFinite(v) ? Math.max(a, Math.min(b, v)) : d;
      };
      pset = { speed: Math.round(n(q.s, 1, 16, 4)), view: Math.round(n(q.v, 5, 31, 11)), flip: q.f === 1 || q.f === true, dark: q.d === 1, dn: Math.round(n(q.dn, 3, 31, 9)) };
    }
    if (m.gset && typeof m.gset === 'object') {
      const q = m.gset, t = Number(q.t);
      gset = { time: Number.isFinite(t) ? Math.max(10, Math.min(3600, Math.round(t))) : 240, text: typeof q.x === 'string' ? q.x.slice(0, 40) : gset.text, clr: typeof q.cx === 'string' ? clipClr(q.cx) : '', img: typeof q.im === 'string' && q.im.startsWith('data:image/') ? q.im : '', jo: Array.from({ length: GMAX }, (_, i) => Array.isArray(q.jo) && q.jo[i] === 1 ? 1 : 0) };
    }
    if (Array.isArray(m.sn))
      m.sn.slice(0, LMAX).forEach((v, i) => {
        snk[i] = v !== 0;
      });
    if (m.v >= 2) {
      AW = m.w > 0 ? m.w : null;
      AH = m.h > 0 ? m.h : null;
      m.tiles.forEach(([x, y, v]) => addT(x, y, v));
      [[m.pcol, pcol], [m.ocol, ocol]].forEach(([a, M]) => (Array.isArray(a) ? a : []).forEach(p => {
        if (Array.isArray(p) && inRange(p[0], p[1]))
          M.set(ckey(p[0], p[1]), 1);
      }));
      (Array.isArray(m.pat) ? m.pat : []).forEach(p => {
        if (Array.isArray(p) && inRange(p[0], p[1]) && p[2] >= 1 && p[2] <= 4)
          pat.set(ckey(p[0], p[1]), p[2] | 0);
      });
      (m.lay || []).slice(0, LMAX).forEach((a, li) => (a || []).forEach(([x, y, i, sx, sy]) => {
        if (imgById(i) && inRange(x, y))
          lay[li].set(ckey(x, y), { i, x: sx, y: sy });
      }));
    }
    else {
      const sq = Math.round(Math.sqrt(m.tiles.length));
      const ow = m.w || m.area || (sq * sq === m.tiles.length ? sq : 10);
      AW = ow;
      AH = m.h || m.area || Math.ceil(m.tiles.length / ow);
      m.tiles.forEach((t, k) => {
        if (t === 1 || t === 3)
          addT(k % ow, Math.floor(k / ow), t);
      });
      const L = Array.isArray(m.lay) ? m.lay : (Array.isArray(m.timg) ? [m.timg] : []);
      L.slice(0, LMAX).forEach((src, li) => {
        if (Array.isArray(src))
          src.forEach((c, k) => {
            if (c && imgById(c.i))
              lay[li].set(ckey(k % ow, Math.floor(k / ow)), { i: c.i, x: c.x, y: c.y });
          });
      });
    }
    if (Array.isArray(m.tri))
      m.tri.slice(0, LMAX).forEach((a, li) => (Array.isArray(a) ? a : []).forEach(q => {
        if (Array.isArray(q) && inRange(q[0], q[1]))
          tri[li].set(ckey(q[0], q[1]), 3);
      }));
    else
      tiles.forEach((v, k) => {
        for (let li = 0; li < LMAX; li++)
          if (snk[li])
            tri[li].set(k, 3);
      });
    tiles.clear();
    if (Array.isArray(m.starts) && m.starts.length) {
      starts = new Map();
      m.starts.forEach(q => {
        if (Array.isArray(q) && inRange(q[0], q[1]))
          starts.set(ckey(q[0], q[1]), 1);
      });
      if (!starts.size)
        starts.set(ckey(0, 0), 1);
    }
    else if (m.start && typeof m.start.x === 'number' && typeof m.start.y === 'number' && inRange(m.start.x, m.start.y))
      starts = new Map([[ckey(m.start.x, m.start.y), 1]]);
    (Array.isArray(m.goals) ? m.goals : []).forEach(q => {
      if (Array.isArray(q) && inRange(q[0], q[1]))
        goals.set(ckey(q[0], q[1]), 1);
    });
    (Array.isArray(m.st) ? m.st : []).forEach(q => {
      if (Array.isArray(q) && inRange(q[0], q[1]))
        sts.set(ckey(q[0], q[1]), 1);
    });
    [[m.sws, sws], [m.pp, pps], [m.jls, jls], [m.wp, wps]].forEach(([a, M]) => (Array.isArray(a) ? a : []).forEach(q => {
      if (Array.isArray(q) && inRange(q[0], q[1]) && q[2] >= 1 && q[2] <= GMAX)
        M.set(ckey(q[0], q[1]), q[2] | 0);
    }));
    (Array.isArray(m.jz) ? m.jz : []).forEach(q => {
      if (Array.isArray(q) && inRange(q[0], q[1]))
        jz.set(ckey(q[0], q[1]), 1);
    });
    (Array.isArray(m.dt) ? m.dt : []).forEach(q => {
      if (Array.isArray(q) && inRange(q[0], q[1]))
        dts.set(ckey(q[0], q[1]), 1);
    });
    (Array.isArray(m.rm) ? m.rm : []).forEach(q => {
      if (Array.isArray(q) && inRange(q[0], q[1]) && q[2] >= 1 && q[2] <= RMAX)
        rooms.set(ckey(q[0], q[1]), q[2] | 0);
    });
    (Array.isArray(m.sl) ? m.sl : []).forEach(q => {
      if (Array.isArray(q) && inRange(q[0], q[1]))
        slows.set(ckey(q[0], q[1]), 1);
    });
    (Array.isArray(m.vn) ? m.vn : []).forEach(q => {
      if (Array.isArray(q) && inRange(q[0], q[1]))
        vns.set(ckey(q[0], q[1]), 1);
    });
    (Array.isArray(m.ic) ? m.ic : []).forEach(q => {
      if (Array.isArray(q) && inRange(q[0], q[1]))
        ice.set(ckey(q[0], q[1]), 1);
    });
    if (!gimStored) {
      setJimgs(Array.isArray(m.ji) ? m.ji : null);
      setSimg(m.si);
      setStimg(m.sti);
      setPpimg(m.pi);
      if (jlist.some(Boolean) || swImg || stImg || ppImg)
        gimSave();
    } // 旧データ：共通設定が未保存のときだけ、マップ内の画像を1回引き継ぐ
    syncStart();
    (Array.isArray(m.onis) ? m.onis : []).forEach(p => {
      if (Array.isArray(p) && inRange(p[0], p[1]))
        onis.set(ckey(p[0], p[1]), mkOni(p, m.v));
    });
  }
  if (AW == null || AH == null) {
    let mx = 0, my = 0, Mx = -1, My = -1;
    const scan = (x, y) => {
      if (x < mx)
        mx = x;
      if (y < my)
        my = y;
      if (x > Mx)
        Mx = x;
      if (y > My)
        My = y;
    };
    tri.forEach(M => M.forEach((v, k) => scan(kx(k), ky(k))));
    pcol.forEach((v, k) => scan(kx(k), ky(k)));
    ocol.forEach((v, k) => scan(kx(k), ky(k)));
    lay.forEach(L => L.forEach((c, k) => scan(kx(k), ky(k))));
    starts.forEach((v, k) => scan(kx(k), ky(k)));
    goals.forEach((v, k) => scan(kx(k), ky(k)));
    sws.forEach((v, k) => scan(kx(k), ky(k)));
    sts.forEach((v, k) => scan(kx(k), ky(k)));
    pps.forEach((v, k) => scan(kx(k), ky(k)));
    jls.forEach((v, k) => scan(kx(k), ky(k)));
    ice.forEach((v, k) => scan(kx(k), ky(k)));
    dts.forEach((v, k) => scan(kx(k), ky(k)));
    slows.forEach((v, k) => scan(kx(k), ky(k)));
    rooms.forEach((v, k) => scan(kx(k), ky(k)));
    vns.forEach((v, k) => scan(kx(k), ky(k)));
    wps.forEach((v, k) => scan(kx(k), ky(k)));
    const ox = mx < 0 ? -mx : 0, oy = my < 0 ? -my : 0;
    if (ox || oy) {
      tri = tri.map(M => new Map([...M].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v])));
      tiles = new Map([...tiles].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      pcol = new Map([...pcol].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      ocol = new Map([...ocol].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      pat = new Map([...pat].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      lay = lay.map(L => new Map([...L].map(([k, c]) => [ckey(kx(k) + ox, ky(k) + oy), c])));
      onis = new Map([...onis].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      starts = new Map([...starts].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      goals = new Map([...goals].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      sws = new Map([...sws].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      sts = new Map([...sts].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      pps = new Map([...pps].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      jls = new Map([...jls].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      jz = new Map([...jz].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      ice = new Map([...ice].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      dts = new Map([...dts].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      slows = new Map([...slows].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      rooms = new Map([...rooms].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      vns = new Map([...vns].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      wps = new Map([...wps].map(([k, v]) => [ckey(kx(k) + ox, ky(k) + oy), v]));
      syncStart();
      Mx += ox;
      My += oy;
    }
    if (AW == null)
      AW = Math.max(DEFSZ, Mx + 1);
    if (AH == null)
      AH = Math.max(DEFSZ, My + 1);
  }
  AW = Math.max(1, Math.min(MAXSZ, AW));
  AH = Math.max(1, Math.min(MAXSZ, AH));
  {
    const cut = M => M.forEach((v, k) => {
      if (!inMap(kx(k), ky(k)))
        M.delete(k);
    });
    cut(tiles);
    cut(pcol);
    cut(ocol);
    cut(pat);
    cut(goals);
    cut(sws);
    cut(sts);
    cut(pps);
    cut(jls);
    cut(jz);
  cut(ice);
  cut(dts);
  cut(slows);
  cut(rooms);
  cut(vns);
  cut(wps);
    tri.forEach(cut);
    lay.forEach(cut);
    cut(onis);
  }
  clampStarts();
  onis.forEach((v, k) => {
    if (ocol.has(k))
      onis.delete(k);
  });
  resetPlayer();
  const me = maps.find(x => x.id === curMapId);
  if (me) {
    me.w = AW;
    me.h = AH;
  }
}
async function loadMap() {
  await gimLoad();
  try {
    const [im, list, cur] = [await dbGet('mapImgs'), await dbGet('maps'), await dbGet('curMap')];
    for (const it of (im || [])) {
      try {
        const img = await loadImageFromBlob(it.blob);
        mapImgs.push(mapEntry(it.id, img, it.blob));
      }
      catch (e) {
      }
    }
    if (Array.isArray(list))
      maps = list.filter(x => x && typeof x.id === 'number').map(x => ({ id: x.id, name: String(x.name || 'マップ'), w: x.w == null ? null : x.w, h: x.h == null ? null : x.h, img: typeof x.img === 'string' ? x.img : '' }));
    curMapId = maps.length ? (maps.some(x => x.id === cur) ? cur : maps[0].id) : 0;
    let m = curMapId ? await dbGet('map:' + curMapId) : null;
    if (!m && curMapId === 1 && !Array.isArray(list))
      m = await dbGet('map');
    applyMap(m);
  }
  catch (e) {
    console.warn(e);
  }
  renderEd();
  updHomeName();
}
// ==========================================================
// ギミック：データ・画像（牢屋・スイッチ・感圧板・石像）
// ==========================================================

function viewRange(l, t, w, h) {
  return { x0: Math.max(bx0(), Math.floor(l / TILE)), x1: Math.min(bx1(), Math.floor((l + w) / TILE)), y0: Math.max(by0(), Math.floor(t / TILE)), y1: Math.min(by1(), Math.floor((t + h) / TILE)) };
}
function fillMapBg(l, t, w, h, col) {
  const x0 = Math.max(bx0() * TILE, Math.floor(l)), x1 = Math.min((bx1() + 1) * TILE, Math.ceil(l + w));
  const y0 = Math.max(by0() * TILE, Math.floor(t)), y1 = Math.min((by1() + 1) * TILE, Math.ceil(t + h));
  if (x1 > x0 && y1 > y0) {
    ctx.fillStyle = col || '#fff';
    ctx.fillRect(x0, y0, x1 - x0, y1 - y0);
  }
}
let jp = new Array(GMAX + 1).fill(0);
let jOpenPrev = null;
const JMAX = 3;
let jlist = Array(JMAX).fill(null), swImg = null, stImg = null, ppImg = null, imgMsg = '', imgMsgFor = '';
let jz = new Map(), ice = new Map(), dts = new Map(), slows = new Map(), rooms = new Map(), vns = new Map(), wps = new Map(), wpLock = '';
const JNAMES = ['縦枠', '扉', '上枠'];
function setJimgs(a) {
  jlist = Array(JMAX).fill(null);
  (Array.isArray(a) ? a : []).forEach((v, idx) => {
    if (idx >= JMAX || !v)
      return;
    const dn = JNAMES[idx];
    let o = null;
    if (typeof v === 'string') {
      if (v.startsWith('data:image/'))
        o = { n: dn, u: v, z: [] };
    }
    else if (v && typeof v.u === 'string' && v.u.startsWith('data:image/')) {
      const n = dn;
      o = { n, u: v.u, g: v.g === 1, z: Array.isArray(v.z) ? v.z.slice(0, 1024).map(x => x ? 1 : 0) : [] };
    }
    if (o) {
      const im = new Image();
      im.src = o.u;
      o.el = im;
      jlist[idx] = o;
    }
  });
}
function jPick(u, z0, done, grid) {
  const im = new Image();
  im.onload = () => {
    const w = im.naturalWidth, hh = im.naturalHeight, T = TILE;
    const cols = grid ? Math.ceil(w / T) : 1, n = grid ? Math.ceil(hh / T) : Math.max(1, Math.min(8, Math.round(hh / w))), N = cols * n;
    let z = Array.from({ length: N }, (_, i) => z0 && z0.length === N && z0[i] ? 1 : 0), tool = 0, hist = [], down = false, pan = false;
    const ov = document.createElement('div');
    ov.id = 'jpick';
    ov.style.cssText = 'position:fixed;inset:0;z-index:50;background:#fff;display:flex;flex-direction:column;touch-action:none;user-select:none;-webkit-user-select:none';
    const hint = document.createElement('div');
    hint.style.cssText = 'flex:none;padding:calc(6 * var(--u)) calc(10 * var(--u));background:#eef1ff;color:#222;font:calc(12 * var(--u))/1.4 system-ui,sans-serif';
    hint.textContent = (grid ? w + '×' + hh + 'px（横' + cols + '×縦' + n + 'マス）　' : '') + '↓＝キャラの後ろ　↑＝キャラの手前（足元がマスの下端より上なら手前）';
    const area = document.createElement('div');
    area.style.cssText = 'flex:1;min-height:0;display:flex;overflow:auto;background:#fff';
    const s = Math.max(grid ? 20 : 40, Math.min(grid ? 96 : Math.floor(STG.w * .7), Math.floor((STG.w - 16) / cols), Math.floor((STG.h - 140) / n))), k = 2;
    const c = document.createElement('canvas');
    c.width = s * k * cols;
    c.height = s * k * n;
    c.style.cssText = 'width:' + (s * cols) + 'px;height:' + (s * n) + 'px;display:block;margin:auto;touch-action:none';
    const g = c.getContext('2d');
    const arrow = (cx, cy, d, dn) => {
      const q = dn ? 1 : -1;
      g.moveTo(cx, cy - d * q);
      g.lineTo(cx, cy + d * q);
      g.moveTo(cx - d * .7, cy + d * .3 * q);
      g.lineTo(cx, cy + d * q);
      g.lineTo(cx + d * .7, cy + d * .3 * q);
    };
    const draw = () => {
      const S = s * k, f = S / T;
      g.fillStyle = '#fff';
      g.fillRect(0, 0, c.width, c.height);
      g.imageSmoothingEnabled = !grid && w > 96;
      for (let j = 0; j < n; j++)
        for (let q = 0; q < cols; q++) {
          const i = j * cols + q, x0 = q * S, y0 = j * S;
          if (grid) {
            const m = jcellRaw(true, w, hh, n, q, j);
            g.drawImage(im, m.sx, m.sy, m.sw, m.sh, x0, y0 + S - m.sh * f, m.sw * f, m.sh * f);
          }
          else
            g.drawImage(im, 0, hh / n * j, w, hh / n, 0, y0, S, S);
          if (z[i]) {
            g.fillStyle = 'rgba(127,156,245,.35)';
            g.fillRect(x0, y0, S, S);
          }
        }
      g.lineJoin = 'round';
      g.lineCap = 'round';
      g.lineWidth = S * .05;
      for (const v of [0, 1]) {
        g.beginPath();
        for (let j = 0; j < n; j++)
          for (let q = 0; q < cols; q++) {
            if ((z[j * cols + q] ? 1 : 0) !== v)
              continue;
            arrow(q * S + S / 2, j * S + S / 2, S * .28, !v);
          }
        g.strokeStyle = v ? '#8af' : '#f00';
        g.stroke();
      }
      g.strokeStyle = 'rgba(128,128,128,.5)';
      g.lineWidth = 2;
      g.beginPath();
      for (let j = 0; j <= n; j++) {
        g.moveTo(0, j * S);
        g.lineTo(c.width, j * S);
      }
      for (let q = 0; q <= cols; q++) {
        g.moveTo(q * S, 0);
        g.lineTo(q * S, c.height);
      }
      g.stroke();
    };
    const apply = e => {
      if (pan)
        return;
      const r = c.getBoundingClientRect(), q = Math.floor((e.clientX - r.left) / r.width * cols), j = Math.floor((e.clientY - r.top) / r.height * n);
      if (j < 0 || j >= n || q < 0 || q >= cols)
        return;
      const i = j * cols + q;
      if (z[i] !== tool) {
        z[i] = tool;
        draw();
      }
    };
    c.onpointerdown = e => {
      if (pan)
        return;
      down = true;
      hist.push(z.slice());
      c.setPointerCapture && c.setPointerCapture(e.pointerId);
      apply(e);
    };
    c.onpointermove = e => {
      if (down)
        apply(e);
    };
    c.onpointerup = c.onpointercancel = () => {
      down = false;
    };
    area.appendChild(c);
    const bar = document.createElement('div');
    bar.style.cssText = 'display:flex;gap:calc(6 * var(--u));padding:calc(10 * var(--u)) calc(10 * var(--u)) calc(calc(10 * var(--u)) + env(safe-area-inset-bottom,0px));background:#000;border-top:2px solid #8af';
    const mk = (t, on, fn) => {
      const b = document.createElement('button');
      b.className = 'tl' + (on ? ' on' : '');
      b.style.padding = '0 calc(6 * var(--u))';
      b.textContent = t;
      b.onclick = fn;
      bar.appendChild(b);
      return b;
    };
    const bd = mk('↓', true, () => {
      tool = 0;
      bd.classList.add('on');
      bu.classList.remove('on');
    });
    const bu = mk('↑', false, () => {
      tool = 1;
      bu.classList.add('on');
      bd.classList.remove('on');
    });
    bd.style.color = '#f00';
    bu.style.color = '#00f';
    bd.style.fontSize = bu.style.fontSize = 'calc(18 * var(--u))';
    if (grid && (cols > 4 || n > 4)) {
      const bp = mk('移動', false, () => {
        pan = !pan;
        bp.classList.toggle('on', pan);
        c.style.touchAction = pan ? 'auto' : 'none';
      });
    }
    mk('戻す', false, () => {
      if (hist.length) {
        z = hist.pop();
        draw();
      }
    });
    mk('やめる', false, () => ov.remove());
    const ok = mk('完了', false, () => {
      ov.remove();
      done(z);
    });
    ok.style.background = '#8af';
    ok.style.color = '#000';
    ov.appendChild(hint);
    ov.appendChild(area);
    ov.appendChild(bar);
    $('stage').appendChild(ov);
    draw();
  };
  im.onerror = () => {
  };
  im.src = u;
}
const siSave = () => swImg ? { n: swImg.n, u: swImg.u, g: 1, z: (swImg.z || []).slice(0, 1024).map(x => x ? 1 : 0) } : null;
const stiSave = () => stImg ? { n: stImg.n, u: stImg.u, g: 1, z: (stImg.z || []).slice(0, 1024).map(x => x ? 1 : 0) } : null;
const ppiSave = () => ppImg ? { n: ppImg.n, u: ppImg.u, g: 1, z: (ppImg.z || []).slice(0, 1024).map(x => x ? 1 : 0) } : null;
function setPpimg(v) {
  ppImg = null;
  if (v && typeof v.u === 'string' && v.u.startsWith('data:image/')) {
    const o = { n: '感圧板', u: v.u, g: true, z: Array.isArray(v.z) ? v.z.slice(0, 1024).map(x => x ? 1 : 0) : [] };
    const im = new Image();
    im.src = o.u;
    o.el = im;
    ppImg = o;
  }
}
function setStimg(v) {
  stImg = null;
  if (v && typeof v.u === 'string' && v.u.startsWith('data:image/')) {
    const o = { n: '石像', u: v.u, g: true, z: Array.isArray(v.z) ? v.z.slice(0, 1024).map(x => x ? 1 : 0) : [] };
    const im = new Image();
    im.src = o.u;
    o.el = im;
    stImg = o;
  }
}
function setSimg(v) {
  swImg = null;
  if (v && typeof v.u === 'string' && v.u.startsWith('data:image/')) {
    const o = { n: 'スイッチ', u: v.u, g: true, z: Array.isArray(v.z) ? v.z.slice(0, 1024).map(x => x ? 1 : 0) : [] };
    const im = new Image();
    im.src = o.u;
    o.el = im;
    swImg = o;
  }
}
const jlSave = () => jlist.map(o => o ? { n: o.n, u: o.u, g: o.g ? 1 : 0, z: (o.z || []).slice(0, 1024).map(x => x ? 1 : 0) } : null);
// ==========================================================
// ギミック画像設定（全マップ共通）
// ==========================================================

// --- ギミック画像（スイッチ・感圧板・牢屋・石像）：全マップ共通。タイトル画面の「設定」で変更 ---
let gimStored = false, gimMsg = '';
let gimChain = Promise.resolve();
function gimSave() {
  gimStored = true;
  if (!gimLoadOk) {
    saveToast('ギミック画像の読み込みに失敗したため保存を止めました。再読み込みしてください');
    return Promise.resolve();
  }
  const v = { ji: jlSave(), si: siSave(), sti: stiSave(), pi: ppiSave() };
  gimChain = gimChain.then(() => dbPut('gimImgs', v)).catch(e => {
    console.warn(e);
    gimMsg = '画像を保存できませんでした（端末の空き容量を確認してください）。';
    saveToast('画像を保存できませんでした。端末の空き容量を確認してください');
    renderGim();
  });
  return gimChain;
}
let gimLoadOk = true;
async function gimLoad() {
  for (let i = 0; i < 3; i++) {
    try {
      const d = await dbGet('gimImgs');
      if (d) {
        gimStored = true;
        setJimgs(d.ji);
        setSimg(d.si);
        setStimg(d.sti);
        setPpimg(d.pi);
      }
      gimLoadOk = true;
      return;
    }
    catch (e) {
      console.warn(e);
      gimLoadOk = false;
      dbPromise = null;
      dbHandle = null;
      await new Promise(r => setTimeout(r, 200 * (i + 1)));
    }
  }
  gimStored = true;
  saveToast('ギミック画像の読み込みに失敗しました。再読み込みしてください');
}
function gimCard(host, o, name, put) {
  const card = document.createElement('div');
  card.style.cssText = 'display:flex;flex-direction:column;gap:calc(6 * var(--u));width:100%';
  const tl = (t, fn) => {
    const b = document.createElement('button');
    b.type = 'button';
    b.className = 'tl';
    b.textContent = t;
    b.onclick = fn;
    return b;
  };
  const fl = t => {
    return (fn) => {
      const l = document.createElement('label');
      l.className = 'tl';
      l.style.cssText += ';display:flex;align-items:center;justify-content:center;position:relative;text-align:center';
      if (t === '画像を追加') {
        l.innerHTML = '<svg width="38" height="38" viewBox="0 0 38 38" style="margin-right:calc(8 * var(--u));flex:none"><path d="M19 4v30M4 19h30" stroke="#fff" stroke-width="5" stroke-linecap="round" fill="none"/></svg>';
        l.appendChild(document.createTextNode(t));
      }
      else
        l.textContent = t;
      const inp = document.createElement('input');
      inp.type = 'file';
      inp.accept = 'image/*';
      inp.style.cssText = 'position:absolute;width:1px;height:1px;opacity:0;pointer-events:none';
      inp.onchange = async (e) => {
        const f = e.target.files[0];
        e.target.value = '';
        if (!f)
          return;
        try {
          const u = await imgToData(f, 1536, 3 * TILE);
          fn(u);
        }
        catch (err) {
          if (err && err.message === 'big') {
            gimMsg = name + '：画像は縦横とも' + 3 * TILE + 'px（3×3マス）以内のものだけ追加できます。';
            renderGim();
          }
        }
      };
      l.appendChild(inp);
      l.addEventListener('click', e => {
        if (e.target === inp)
          return;
        e.preventDefault();
        inp.click();
      });
      return l;
    };
  };
  const done = () => {
    gimSave();
    renderGim();
  };
  const r1 = document.createElement('div');
  r1.style.cssText = 'display:flex;gap:calc(8 * var(--u));align-items:center';
  const th = document.createElement(o ? 'img' : 'div');
  if (o)
    th.src = o.u;
  th.style.cssText = 'flex:none;width:calc(84 * var(--u));height:calc(84 * var(--u));object-fit:contain;background:#222;border:2px solid #fff;box-sizing:border-box';
  const rm = tl('削除', async () => {
    if (!(await confirmDel()))
      return;
    put(null);
    done();
  });
  rm.classList.add('dl');
  rm.style.cssText += ';flex:none;padding:0 calc(20 * var(--u))';
  if (!o) {
    rm.disabled = true;
    rm.style.opacity = .35;
  }
  const pick = tl('前後を選ぶ', () => {
    if (o)
      jPick(o.u, o.z, z => {
        o.z = z;
        done();
      }, !!o.g);
  });
  pick.style.cssText += ';flex:1 1 0;min-width:0';
  if (!o) {
    pick.disabled = true;
    pick.style.opacity = .35;
  }
  r1.appendChild(th);
  r1.appendChild(pick);
  r1.appendChild(rm);
  const r2 = document.createElement('div');
  r2.style.cssText = 'display:flex;gap:calc(6 * var(--u))';
  if (o) {
    const ch = fl('画像変更')(u => {
      jPick(u, o.g ? o.z : [], z => {
        o.u = u;
        o.z = z;
        o.g = true;
        const im = new Image();
        im.src = u;
        o.el = im;
        done();
      }, true);
    });
    ch.style.flex = '1 1 0';
    r2.appendChild(ch);
    if (!o.el.complete)
      o.el.addEventListener('load', () => renderGim(), { once: true });
  }
  else {
    const ad = fl('画像を追加')(u => {
      jPick(u, [], z => {
        const im = new Image();
        im.src = u;
        put({ n: name, u, g: true, z, el: im });
        done();
      }, true);
    });
    ad.style.flex = '1 1 0';
    r2.appendChild(ad);
  }
  if (JNAMES.includes(name)) {
    const nm = document.createElement('div');
    nm.textContent = name;
    nm.style.cssText = 'color:#8af;font:calc(14 * var(--u)) system-ui,sans-serif';
    card.appendChild(nm);
  }
  card.appendChild(r1);
  card.appendChild(r2);
  host.appendChild(card);
}
function renderGim() {
  const box = document.getElementById('gimBox');
  if (!box)
    return;
  const dl = sfxDlg.querySelector('#setSub .sc'), top = dl ? dl.scrollTop : 0;
  box.innerHTML = '';
  const sec = t => {
    const g = document.createElement('div');
    g.style.cssText = 'display:flex;flex-direction:column;gap:calc(6 * var(--u))';
    const h = document.createElement('div');
    h.className = 'szl';
    h.textContent = t;
    g.appendChild(h);
    box.appendChild(g);
    return g;
  };
  gimCard(sec('スイッチ'), swImg, 'スイッチ', v => {
    swImg = v;
  });
  gimCard(sec('感圧板'), ppImg, '感圧板', v => {
    ppImg = v;
  });
  const lb = sec('牢屋');
  for (let i = JMAX - 1; i >= 0; i--)
    gimCard(lb, jlist[i], JNAMES[i], v => {
      jlist[i] = v;
    });
  gimCard(sec('石像'), stImg, '石像', v => {
    stImg = v;
  });
  if (gimMsg) {
    const em = document.createElement('div');
    em.textContent = gimMsg;
    em.style.cssText = 'color:#f00;font:calc(13 * var(--u))/1.4 system-ui,sans-serif';
    box.appendChild(em);
    gimMsg = '';
  }
  if (dl)
    dl.scrollTop = top;
}
// ==========================================================
// 描画：牢屋画像・ギミック・レイヤー・シーン・エディタ
// ==========================================================

// 牢屋画像：g=true は元のサイズのまま48pxで分割（左下を牢屋マスに合わせる）。g=false は旧形式（幅を1マスに縮小・縦はマス数で分割）
const jgrid = o => {
  const im = o.el;
  if (!im || !im.naturalWidth)
    return { ok: false, cols: 1, rows: 1, w: 0, h: 0 };
  const w = im.naturalWidth, h = im.naturalHeight;
  return o.g ? { ok: true, cols: Math.ceil(w / TILE), rows: Math.ceil(h / TILE), w, h } : { ok: true, cols: 1, rows: Math.max(1, Math.min(8, Math.round(h / w))), w, h };
};
const jrows = o => jgrid(o).rows;
function jcellRaw(g, w, h, rows, c, r) {
  const T = TILE;
  if (!g) {
    const hh = Math.round(h * T / w), dh = hh / rows, sh = h / rows;
    return { sx: 0, sy: sh * r, sw: w, sh, dx: 0, dy: T - hh + dh * r, dw: T, dh };
  }
  const sx = c * T, ey = h - (rows - 1 - r) * T, sy = Math.max(0, ey - T), sw = Math.min(T, w - sx);
  return { sx, sy, sw, sh: ey - sy, dx: sx, dy: T - h + sy, dw: sw, dh: ey - sy };
}
const jfront = o => {
  const G = jgrid(o), z = o.z || [], k = z.join('') + '|' + G.cols + 'x' + G.rows;
  if (o._frK !== k) {
    o._frK = k;
    o._fr = [];
    if (G.ok)
      for (let i = 0; i < G.cols * G.rows; i++)
        if (z[i])
          o._fr.push(i);
  }
  return o._fr;
};
function jpad(r) {
  if (r.x1 < r.x0 || r.y1 < r.y0 || !jlist.concat([swImg, stImg, ppImg]).some(Boolean))
    return r;
  let px = 0, py = 0;
  jlist.concat([swImg, stImg, ppImg]).forEach(o => {
    if (!o)
      return;
    const G = jgrid(o);
    if (G.cols - 1 > px)
      px = G.cols - 1;
    if (G.rows - 1 > py)
      py = G.rows - 1;
  });
  return { x0: r.x0 - px, x1: r.x1, y0: r.y0, y1: r.y1 + py };
}
function imgToData(f, mx, lim) {
  return new Promise((res, rej) => {
    const u = URL.createObjectURL(f), im = new Image();
    im.onload = () => {
      URL.revokeObjectURL(u);
      if (lim && (im.width > lim || im.height > lim)) {
        rej(new Error('big'));
        return;
      }
      const m = Math.min(1, (mx || 256) / Math.max(im.width, im.height)), c = document.createElement('canvas');
      c.width = Math.max(1, Math.round(im.width * m));
      c.height = Math.max(1, Math.round(im.height * m));
      c.getContext('2d').drawImage(im, 0, 0, c.width, c.height);
      res(c.toDataURL('image/png'));
    };
    im.onerror = () => {
      URL.revokeObjectURL(u);
      rej(new Error('img'));
    };
    im.src = u;
  });
}
function jimgBack(o, G) {
  const im = o.el, z = o.z || [];
  if (!o.g || !z.some(Boolean))
    return null;
  const key = z.join('') + '|' + G.cols + 'x' + G.rows;
  if (o._bk && o._bkEl === im && o._bkKey === key)
    return o._bk;
  const c = document.createElement('canvas');
  c.width = G.w;
  c.height = G.h;
  const g = c.getContext('2d');
  g.drawImage(im, 0, 0);
  for (let r = 0; r < G.rows; r++)
    for (let q = 0; q < G.cols; q++)
      if (z[r * G.cols + q]) {
        const k = jcellRaw(true, G.w, G.h, G.rows, q, r);
        g.clearRect(k.sx, k.sy, k.sw, k.sh);
      }
  o._bk = c;
  o._bkEl = im;
  o._bkKey = key;
  return c;
}
function jimgDraw(o, x, y, mode, idx) {
  const im = o.el;
  if (!im || !im.complete || !im.naturalWidth)
    return;
  const T = TILE, G = jgrid(o);
  ctx.imageSmoothingEnabled = !o.g && im.naturalWidth > 96;
  if (mode === undefined) {
    if (o.g)
      ctx.drawImage(im, x, y + T - G.h);
    else {
      const hh = Math.round(G.h * T / G.w);
      ctx.drawImage(im, x, y + T - hh, T, hh);
    }
  }
  else if (mode === 'cell') {
    const r = Math.floor(idx / G.cols), c = idx % G.cols, k = jcellRaw(o.g, G.w, G.h, G.rows, c, r);
    ctx.drawImage(im, k.sx, k.sy, k.sw, k.sh, x + k.dx, y + k.dy, k.dw, k.dh);
  }
  else if (o.g) {
    const b = jimgBack(o, G);
    ctx.drawImage(b || im, x, y + T - G.h);
  }
  else {
    const z = o.z || [];
    for (let r = 0; r < G.rows; r++) {
      if (z[r])
        continue;
      const k = jcellRaw(false, G.w, G.h, G.rows, 0, r);
      ctx.drawImage(im, k.sx, k.sy, k.sw, k.sh, x + k.dx, y + k.dy, k.dw, k.dh);
    }
  }
  ctx.imageSmoothingEnabled = false;
}
function updJAnim() {
  if (mode !== 'play')
    return;
  const jNow = [];
  for (let g = 1; g <= GMAX; g++)
    jNow[g] = gOpen(g);
  if (jOpenPrev) {
    let jCh = false;
    for (let g = 1; g <= GMAX; g++)
      if (jNow[g] !== jOpenPrev[g] && [...jls.values()].includes(g))
        jCh = true;
    if (jCh) {
      try {
        if (oneBuf.swon)
          sfxPlay(oneBuf.swon);
      }
      catch (e) {
      }
    }
  }
  jOpenPrev = jNow;
  for (let g = 1; g <= GMAX; g++) {
    const t = gOpen(g) ? 1 : 0;
    if (jp[g] < t)
      jp[g] = Math.min(t, jp[g] + STEP / 100);
    else if (jp[g] > t)
      jp[g] = Math.max(t, jp[g] - STEP / 100);
  }
}
function drawSwJl(r, edit, pass) {
  const T = TILE, h = T / 2, any = jlist.some(Boolean);
  ctx.save();
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  ctx.lineJoin = 'round';
  const label = (txt, cx, cy, sz) => {
    ctx.font = '700 ' + Math.round(T * sz) + 'px system-ui,sans-serif';
    ctx.lineWidth = 4;
    ctx.strokeStyle = '#000';
    ctx.strokeText(txt, cx, cy);
    ctx.fillStyle = '#fff';
    ctx.fillText(txt, cx, cy);
  };
  const ov = (px, py, col) => {
    ctx.globalAlpha = .2;
    ctx.fillStyle = col;
    ctx.fillRect(px, py, T, T);
    ctx.globalAlpha = 1;
    ctx.lineWidth = 3;
    ctx.strokeStyle = col;
    ctx.strokeRect(px + 1.5, py + 1.5, T - 3, T - 3);
  };
  const label2 = (ch, g, px, py) => {
    label(ch, px + h, py + T * .3, .3);
    label(String(g), px + h, py + T * .7, .3);
  };
  if (edit && wps.size)
    eachIn(wps, r, (x, y, key, g) => {
      const px = x * T, py = y * T;
      ov(px, py, '#000');
      label2('転', g, px, py);
    });
  if (edit && dts.size)
    eachIn(dts, r, (x, y) => {
      const px = x * T, py = y * T;
      ctx.fillStyle = 'rgba(220,0,0,.2)';
      ctx.fillRect(px, py, T, T);
      ctx.lineWidth = 3;
      ctx.strokeStyle = '#f33';
      ctx.strokeRect(px + 1.5, py + 1.5, T - 3, T - 3);
      label('死', px + h, py + h, .4);
    });
  if (edit && slows.size)
    eachIn(slows, r, (x, y) => {
      const px = x * T, py = y * T;
      ov(px, py, '#0ff');
      label('遅', px + h, py + h, .4);
    });
  if (edit && vns.size)
    eachIn(vns, r, (x, y) => {
      const px = x * T, py = y * T;
      ov(px, py, '#00f');
      label('消', px + h, py + h, .4);
    });
  if (edit && ice.size)
    eachIn(ice, r, (x, y) => {
      const px = x * T, py = y * T;
      ov(px, py, '#0ff');
      label('滑', px + h, py + h, .4);
    });
  eachIn(jls, jpad(r), (x, y, key, g) => {
    const px = x * T, py = y * T, p = edit ? 0 : jp[g];
    ctx.globalAlpha = 1;
    if (any) {
      jlist.forEach((o, i) => {
        if (o)
          jimgDraw(o, px - (i === 1 ? Math.round(p * T) : 0), py, edit ? undefined : 'back');
      });
    }
    else if (p < 1 && !edit) {
      ctx.globalAlpha *= 1 - p;
      ctx.fillStyle = '#000';
      ctx.fillRect(px, py, T, T);
    }
    ctx.globalAlpha = 1;
    if (edit) {
      ov(px, py, '#000');
      label2('牢', g, px, py);
    }
  });
  eachIn(pps, jpad(r), (x, y, key, g) => {
    const px = x * T, py = y * T;
    if (ppImg)
      jimgDraw(ppImg, px, py, edit ? undefined : 'back');
    else if (!edit) {
      ctx.fillStyle = '#888';
      ctx.fillRect(px + 3, py + 3, T - 6, T - 6);
      ctx.lineWidth = 2;
      ctx.strokeStyle = '#888';
      ctx.strokeRect(px + 4, py + 4, T - 8, T - 8);
    }
    if (edit) {
      ov(px, py, '#000');
      label2('板', g, px, py);
    }
  });
  eachIn(sws, jpad(r), (x, y, key, g) => {
    const px = x * T, py = y * T;
    if (swImg)
      jimgDraw(swImg, px, py, edit ? undefined : 'back');
    else if (!edit) {
      ctx.fillStyle = '#000';
      ctx.fillRect(px, py, T, T);
    }
    if (edit) {
      ov(px, py, '#000');
      label2('押', g, px, py);
    }
  });
  if (edit) {
    eachIn(sts, jpad(r), (x, y) => {
      const px = x * T, py = y * T;
      if (stImg)
        jimgDraw(stImg, px, py);
      ov(px, py, '#0ff');
      label('像', px + h, py + h, .4);
    });
  }
  else
    stR.forEach(s => {
      const px = Math.round(s.x), py = Math.round(s.y);
      if (stImg)
        jimgDraw(stImg, px, py, 'back');
      else {
        ctx.fillStyle = '#000';
        ctx.fillRect(px, py, T, T);
      }
    });
  ctx.restore();
}
function eachIn(M, r, fn) {
  if (r.x1 < r.x0 || r.y1 < r.y0)
    return;
  const area = (r.x1 - r.x0 + 1) * (r.y1 - r.y0 + 1);
  if (M.size < area) {
    M.forEach((v, key) => {
      const x = kx(key), y = ky(key);
      if (x >= r.x0 && x <= r.x1 && y >= r.y0 && y <= r.y1)
        fn(x, y, key, v);
    });
  }
  else {
    for (let y = r.y0; y <= r.y1; y++)
      for (let x = r.x0; x <= r.x1; x++) {
        const key = ckey(x, y), v = M.get(key);
        if (v !== undefined)
          fn(x, y, key, v);
      }
  }
}
function drawLayers(a, b, edit, overMode, r) {
  ctx.imageSmoothingEnabled = false;
  for (let li = a; li <= b; li++) {
    if (edit && !vis[li])
      continue;
    const L = lay[li];
    if (!L.size)
      continue;
    eachIn(L, r, (x, y, key, c) => {
      if (overMode !== 'all') {
        const isOver = tri[li].has(key);
        if (overMode === 'normal' && isOver)
          return;
        if (overMode === 'over' && !isOver)
          return;
      }
      const m = imgById(c.i);
      if (!m)
        return;
      ctx.drawImage(m.img, c.x * TILE, c.y * TILE, TILE, TILE, x * TILE, y * TILE, TILE, TILE);
    });
  }
}
function drawScene(r, edit, chars) {
  const items = [];
  let q = 0;
  for (let li = 0; li < UNDER; li++) {
    if (edit && !vis[li])
      continue;
    const L = lay[li], T = tri[li];
    if (!T.size || !L.size)
      continue;
    eachIn(T, r, (x, y, key) => {
      const c = L.get(key);
      if (c)
        items.push({ d: (y + 1) * TILE, t: 1, q: q++, x, y, c });
    });
  }
  if (!edit && stImg)
    stR.forEach(s => {
      const G = jgrid(stImg), sy = Math.round(s.y);
      jfront(stImg).forEach(j => items.push({ d: sy + TILE - (G.rows - 1 - Math.floor(j / G.cols)) * TILE, t: 1, q: q++, jl: { o: stImg, x: Math.round(s.x) / TILE, y: sy / TILE, g: 0, i: -1, j } }));
    });
  if (!edit && ppImg)
    eachIn(pps, jpad(r), (x, y) => {
      const G = jgrid(ppImg);
      jfront(ppImg).forEach(j => items.push({ d: (y + 1) * TILE - (G.rows - 1 - Math.floor(j / G.cols)) * TILE, t: 1, q: q++, jl: { o: ppImg, x, y, g: 0, i: -1, j } }));
    });
  if (!edit && swImg)
    eachIn(sws, jpad(r), (x, y) => {
      const G = jgrid(swImg);
      jfront(swImg).forEach(j => items.push({ d: (y - (G.rows - 1 - Math.floor(j / G.cols)) + 1) * TILE, t: 1, q: q++, jl: { o: swImg, x, y, g: 0, i: -1, j } }));
    });
  if (!edit && jlist.some(Boolean))
    eachIn(jls, jpad(r), (x, y, key, g) => {
      jlist.forEach((o, i) => {
        if (!o)
          return;
        const G = jgrid(o);
        jfront(o).forEach(j => items.push({ d: (y - (G.rows - 1 - Math.floor(j / G.cols)) + 1) * TILE, t: 1, q: q++, jl: { o, x, y, g, i, j } }));
      });
    });
  chars.forEach(h => items.push({ d: h.foot, t: 0, q: q++, h }));
  items.sort((a, b) => a.d - b.d || a.t - b.t || a.q - b.q);
  for (const it of items) {
    if (it.h) {
      it.h.draw();
    }
    else if (it.jl) {
      const { o, x, y, g, i, j } = it.jl;
      jimgDraw(o, Math.round(x * TILE - (i === 1 ? Math.round(jp[g] * TILE) : 0)), Math.round(y * TILE), 'cell', j);
    }
    else {
      const m = imgById(it.c.i);
      ctx.imageSmoothingEnabled = false;
      if (m)
        ctx.drawImage(m.img, it.c.x * TILE, it.c.y * TILE, TILE, TILE, it.x * TILE, it.y * TILE, TILE, TILE);
    }
  }
  ctx.imageSmoothingEnabled = false;
}
function drawEditor() {
  const v = edView(), z = edZoom;
  ctx.fillStyle = '#000';
  ctx.fillRect(0, 0, cv.width, cv.height);
  ctx.save();
  ctx.translate(Math.round(v.cx - edCam.x * z), Math.round(v.cy - edCam.y * z));
  ctx.scale(z, z);
  const vl = edCam.x - v.cx / z, vt = edCam.y - v.cy / z, vw = cv.width / z, vh = cv.height / z;
  fillMapBg(vl, vt, vw, vh, '#fff');
  const r = viewRange(vl, vt, vw, vh), ok = r.x1 >= r.x0 && r.y1 >= r.y0;
  drawLayers(0, UNDER - 1, true, 'normal', r);
  drawSwJl(r, true);
  const chars = [], topOn = [];
  starts.forEach((v, k) => {
    const x = kx(k), y = ky(k);
    chars.push({ foot: (y + 1) * TILE, draw: () => drawPlayer(x * TILE, y * TILE) });
  });
  onis.forEach((v, k) => {
    const x = kx(k), y = ky(k);
    (v.w ? topOn : chars).push({ foot: (y + 1) * TILE, draw: () => drawOni(x * TILE, y * TILE, 1, null, v.k) });
  });
  drawScene(r, true, chars);
  drawLayers(UNDER, LMAX - 1, true, 'all', r);
  topOn.sort((a, b) => a.foot - b.foot).forEach(h => h.draw());
  {
    const T = TILE;
    const ovr = (M, col) => {
      M.forEach((v, k) => {
        const px = kx(k) * T, py = ky(k) * T;
        ctx.globalAlpha = .2;
        ctx.fillStyle = col;
        ctx.fillRect(px, py, T, T);
        ctx.globalAlpha = 1;
        ctx.lineWidth = 3;
        ctx.lineJoin = 'miter';
        ctx.strokeStyle = col;
        ctx.strokeRect(px + 1.5, py + 1.5, T - 3, T - 3);
      });
    };
    ovr(starts, '#f00');
    ovr(onis, '#00f');
    ovr(goals, '#0f0');
    if (colMode === 'rm' && rooms.size) { // 部屋（○）：マップ画像より手前に、番号つきで表示
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      ctx.lineJoin = 'round';
      eachIn(rooms, r, (x, y, key, n) => {
        const px = x * T, py = y * T;
        ctx.globalAlpha = .25;
        ctx.fillStyle = '#fff';
        ctx.fillRect(px, py, T, T);
        ctx.globalAlpha = 1;
        ctx.lineWidth = 3;
        ctx.strokeStyle = '#fff';
        ctx.strokeRect(px + 1.5, py + 1.5, T - 3, T - 3);
        ctx.font = '700 ' + Math.round(T * (n > 9 ? .4 : .5)) + 'px system-ui,sans-serif';
        ctx.lineWidth = 4;
        ctx.strokeStyle = '#000';
        ctx.strokeText(String(n), px + T / 2, py + T / 2);
        ctx.fillStyle = '#fff';
        ctx.fillText(String(n), px + T / 2, py + T / 2);
      });
    }
  }
  const sV = colMode === 'sneak' || showCol, pV = colMode === 'player' || showPcol, oV = colMode === 'oni' || showOcol;
  if (sV || pV || oV || colMode === 'start' || colMode === 'ostart' || colMode === 'jz') {
    const T = TILE, h = T / 2;
    // ギミック編集と同じ見た目：半透明の塗り＋同色の縁どり
    const ovc = (x, y, col, al) => {
      ctx.globalAlpha = al;
      ctx.fillStyle = col;
      ctx.fillRect(x * T, y * T, T, T);
      ctx.globalAlpha = 1;
      ctx.lineWidth = 3;
      ctx.lineJoin = 'miter';
      ctx.strokeStyle = col;
      ctx.strokeRect(x * T + 1.5, y * T + 1.5, T - 3, T - 3);
    };
    if (sV)
      eachIn(tri[cl - 1], r, (x, y) => ovc(x, y, '#00f', .2));
    if (colMode === 'jz')
      eachIn(jz, r, (x, y) => ovc(x, y, '#00f', .2));
    if (pV)
      eachIn(pcol, r, (x, y) => ovc(x, y, '#f00', colMode === 'player' ? .2 : .2));
    if (oV)
      eachIn(ocol, r, (x, y) => ovc(x, y, '#f00', colMode === 'oni' ? .2 : .2));
    if (z >= .4 && ok) {
      ctx.lineJoin = 'round';
      ctx.lineCap = 'round';
      const cross = (M, d, col, w) => {
        ctx.beginPath();
        eachIn(M, r, (x, y) => {
          const cx = x * T + h, cy = y * T + h;
          ctx.moveTo(cx - d, cy - d);
          ctx.lineTo(cx + d, cy + d);
          ctx.moveTo(cx + d, cy - d);
          ctx.lineTo(cx - d, cy + d);
        });
        ctx.lineWidth = w;
        ctx.strokeStyle = col;
        ctx.stroke();
      };
      const arrow = (cx, cy, d, dn) => {
        const k = dn ? 1 : -1;
        ctx.moveTo(cx, cy - d * k);
        ctx.lineTo(cx, cy + d * k);
        ctx.moveTo(cx - d * .7, cy + d * .3 * k);
        ctx.lineTo(cx, cy + d * k);
        ctx.lineTo(cx + d * .7, cy + d * .3 * k);
      };
      if (colMode && colMode !== 'start' && colMode !== 'ostart' && colMode !== 'goal' && colMode !== 'sw' && colMode !== 'jl' && colMode !== 'st' && colMode !== 'jz' && colMode !== 'ice' && colMode !== 'dt' && colMode !== 'sl' && colMode !== 'rm' && colMode !== 'vn' && colMode !== 'wp') {
        const sn = colMode === 'sneak';
        const E = colMode === 'start' ? starts : colMode === 'sneak' ? tri[cl - 1] : colMode === 'player' ? pcol : ocol;
        for (let y = r.y0; y <= r.y1; y++)
          for (let x = r.x0; x <= r.x1; x++)
            if (!E.has(ckey(x, y)))
              ovc(x, y, sn ? '#f00' : '#00f', .2);
        ctx.beginPath();
        for (let y = r.y0; y <= r.y1; y++)
          for (let x = r.x0; x <= r.x1; x++) {
            if (E.has(ckey(x, y)))
              continue;
            const cx = x * T + h, cy = y * T + h;
            if (sn)
              arrow(cx, cy, T * .28, true);
            else {
              ctx.moveTo(cx + T * .28, cy);
              ctx.arc(cx, cy, T * .28, 0, Math.PI * 2);
            }
          }
        ctx.lineWidth = 4;
        ctx.strokeStyle = sn ? '#f00' : '#00f';
        ctx.stroke();
      }
      if (oV)
        cross(ocol, T * .22, '#f00', 5);
      if (pV)
        cross(pcol, T * .22, '#f00', 5);
      if (sV) {
        ctx.beginPath();
        eachIn(tri[cl - 1], r, (x, y) => {
          arrow(x * T + h, y * T + h, T * .28, false);
        });
        ctx.lineWidth = 4;
        ctx.strokeStyle = '#00f';
        ctx.stroke();
      }
      if (colMode === 'jz') {
        eachIn(jls, r, (x, y, key) => {
          if (!jz.has(key))
            ovc(x, y, '#f00', .2);
        });
        eachIn(jz, r, (x, y) => ovc(x, y, '#00f', .2));
        ctx.beginPath();
        eachIn(jls, r, (x, y, key) => {
          if (!jz.has(key))
            arrow(x * T + h, y * T + h, T * .28, true);
        });
        ctx.lineWidth = 4;
        ctx.strokeStyle = '#f00';
        ctx.stroke();
        ctx.beginPath();
        eachIn(jz, r, (x, y) => {
          arrow(x * T + h, y * T + h, T * .28, false);
        });
        ctx.strokeStyle = '#00f';
        ctx.stroke();
      }
    }
  }
  if ((colMode === 'pat' || (colMode === 'ostart' && oniMode === 1)) && z >= .3 && ok) {
    const T = TILE, h = T / 2, d0 = T * .3;
    if (colMode === 'pat')
      eachIn(ocol, r, (x, y) => {
        ctx.fillStyle = 'rgba(0,0,0,.2)';
        ctx.fillRect(x * T, y * T, T, T);
      });
    ctx.lineJoin = 'round';
    ctx.lineCap = 'round';
    ctx.beginPath();
    eachIn(pat, r, (x, y, key, dd) => {
      const vx = dd === 3 ? -1 : dd === 4 ? 1 : 0, vy = dd === 1 ? -1 : dd === 2 ? 1 : 0, cx = x * T + h, cy = y * T + h, tx = cx + vx * d0, ty = cy + vy * d0, px = -vy, py = vx;
      ctx.moveTo(cx - vx * d0, cy - vy * d0);
      ctx.lineTo(tx, ty);
      ctx.moveTo(tx - vx * d0 * .7 + px * d0 * .7, ty - vy * d0 * .7 + py * d0 * .7);
      ctx.lineTo(tx, ty);
      ctx.lineTo(tx - vx * d0 * .7 - px * d0 * .7, ty - vy * d0 * .7 - py * d0 * .7);
    });
    ctx.lineWidth = 5;
    ctx.strokeStyle = '#8af';
    ctx.stroke();
  }
  if (ok) {
    ctx.lineWidth = 1 / z;
    ctx.strokeStyle = 'rgba(128,128,128,.5)';
    ctx.beginPath();
    for (let x = r.x0; x <= r.x1 + 1; x++) {
      ctx.moveTo(x * TILE, r.y0 * TILE);
      ctx.lineTo(x * TILE, (r.y1 + 1) * TILE);
    }
    for (let y = r.y0; y <= r.y1 + 1; y++) {
      ctx.moveTo(r.x0 * TILE, y * TILE);
      ctx.lineTo((r.x1 + 1) * TILE, y * TILE);
    }
    ctx.stroke();
    if (thickGrid) {
      ctx.lineWidth = 3 / z;
      ctx.strokeStyle = '#000';
      ctx.beginPath();
      for (let x = Math.ceil(r.x0 / thickGrid) * thickGrid; x <= r.x1 + 1; x += thickGrid) {
        ctx.moveTo(x * TILE, r.y0 * TILE);
        ctx.lineTo(x * TILE, (r.y1 + 1) * TILE);
      }
      for (let y = Math.ceil(r.y0 / thickGrid) * thickGrid; y <= r.y1 + 1; y += thickGrid) {
        ctx.moveTo(r.x0 * TILE, y * TILE);
        ctx.lineTo((r.x1 + 1) * TILE, y * TILE);
      }
      ctx.stroke();
    }
    if (AW == null || AH == null) {
      ctx.lineWidth = 2 / z;
      ctx.strokeStyle = 'rgba(127,156,245,.8)';
      ctx.beginPath();
      if (AW == null) {
        ctx.moveTo(0, r.y0 * TILE);
        ctx.lineTo(0, (r.y1 + 1) * TILE);
      }
      if (AH == null) {
        ctx.moveTo(r.x0 * TILE, 0);
        ctx.lineTo((r.x1 + 1) * TILE, 0);
      }
      ctx.stroke();
    }
  }
  ctx.strokeStyle = '#f00';
  ctx.lineWidth = 3 / z;
  starts.forEach((v, k) => ctx.strokeRect(kx(k) * TILE + 1.5 / z, ky(k) * TILE + 1.5 / z, TILE - 3 / z, TILE - 3 / z));
  ctx.restore();
}
// ==========================================================
// 入力（キーボード・仮想スティック）
// ==========================================================

const keys = {};
const map = { ArrowUp: 'u', w: 'u', W: 'u', ArrowDown: 'd', s: 'd', S: 'd', ArrowLeft: 'l', a: 'l', A: 'l', ArrowRight: 'r', d: 'r', D: 'r' };
addEventListener('keydown', e => {
  const k = map[e.key];
  if (k) {
    keys[k] = true;
    e.preventDefault();
  }
  if ((e.key === ' ' || e.key === 'Enter') && !e.repeat && mode === 'play' && !editing && !/^(INPUT|TEXTAREA|BUTTON|SELECT)$/.test(e.target.tagName || ''))
    tapReq = true;
});
addEventListener('keyup', e => {
  const k = map[e.key];
  if (k)
    keys[k] = false;
});
let stick = null, vec = { x: 0, y: 0 };
addEventListener('pointerdown', e => {
  if (e.target.closest('#menu,#menuBtn,#ed,#jpick,#crop,#edMenu,#edMenuBg,#edMenuBtn,#sfxDlg,#dbgDlg,#title,#home,#maps,#over,#intro') || stick)
    return;
  if (editing) {
    ptrs.set(e.pointerId, { x: e.clientX, y: e.clientY });
    if (edPan()) {
      if (ptrs.size >= 2) {
        cancelStroke();
        pinchStart();
        return;
      }
      panDrag = { id: e.pointerId, sx: e.clientX, sy: e.clientY, cx: edCam.x, cy: edCam.y };
      return;
    }
    if (ptrs.size >= 2 || painting)
      return;
    paintId = e.pointerId;
    painting = true;
    strokeLog = new Map();
    const c = edCell(e);
    if (c)
      paint(c);
    return;
  }
  if (mode !== 'play')
    return;
  $('menu').classList.remove('open');
  stick = { id: e.pointerId, ox: e.clientX, oy: e.clientY, t0: performance.now(), mv: false };
});
addEventListener('pointermove', e => {
  if (!stick || e.pointerId !== stick.id)
    return;
  let dx = e.clientX - stick.ox, dy = e.clientY - stick.oy;
  const len = Math.hypot(dx, dy);
  if (len > 12)
    stick.mv = true;
  if (len > R) {
    dx *= R / len;
    dy *= R / len;
    stick.ox = e.clientX - dx; // 指を動かした先が新しい中心になる
    stick.oy = e.clientY - dy;
  }
  vec = len > 8 ? { x: dx, y: dy } : { x: 0, y: 0 };
});
function end(e) {
  if (!stick || e.pointerId !== stick.id)
    return;
  if (e.type === 'pointerup' && !stick.mv && performance.now() - stick.t0 < 400 && mode === 'play' && !editing)
    tapReq = true; // 短いタップ＝石像を押す
  stick = null;
  vec = { x: 0, y: 0 };
}
addEventListener('pointerup', end);
addEventListener('pointercancel', end);
// ==========================================================
// スキン：保存／読込（IndexedDB）
// ==========================================================

const DB_NAME = 'aooni_maker_db', DB_VER = 1, STORE = 'state';
const OLD_DB_NAME = 'skin_switcher_db';
let dbPromise = null;
let dbHandle = null;
function migrateOldDB(db) {
  return new Promise(res => {
    try {
      const rq = indexedDB.open(OLD_DB_NAME);
      rq.onupgradeneeded = () => {
        rq.transaction.abort();
      };
      rq.onerror = () => res();
      rq.onsuccess = () => {
        const od = rq.result;
        if (!od.objectStoreNames.contains(STORE)) {
          od.close();
          return res();
        }
        const st = od.transaction(STORE, 'readonly').objectStore(STORE);
        const kq = st.getAllKeys(), vq = st.getAll();
        vq.onerror = () => {
          od.close();
          res();
        };
        vq.onsuccess = () => {
          const keys = kq.result, vals = vq.result;
          od.close();
          if (!keys.length) {
            indexedDB.deleteDatabase(OLD_DB_NAME);
            return res();
          }
          const tx = db.transaction(STORE, 'readwrite');
          const ns = tx.objectStore(STORE);
          keys.forEach((k, i) => ns.put(vals[i], k));
          tx.oncomplete = () => {
            indexedDB.deleteDatabase(OLD_DB_NAME);
            res();
          };
          tx.onerror = tx.onabort = () => res();
        };
      };
    }
    catch (e) {
      res();
    }
  });
}
function openDB() {
  if (dbPromise)
    return dbPromise;
  dbPromise = new Promise((resolve, reject) => {
    if (!('indexedDB' in window))
      return reject(new Error('no indexedDB'));
    const req = indexedDB.open(DB_NAME, DB_VER);
    req.onupgradeneeded = () => {
      const db = req.result;
      if (!db.objectStoreNames.contains(STORE))
        db.createObjectStore(STORE);
    };
    req.onsuccess = () => {
      const db = req.result;
      dbHandle = db;
      db.onversionchange = () => {
        db.close();
        dbHandle = null;
        dbPromise = null;
      };
      db.onclose = () => {
        dbHandle = null;
        dbPromise = null;
      };
      migrateOldDB(db).then(() => resolve(db));
    };
    req.onerror = () => reject(req.error);
  });
  dbPromise.catch(() => {
    dbPromise = null;
    dbHandle = null;
  });
  return dbPromise;
}
function dbTx(db, mode) {
  try {
    return db.transaction(STORE, mode, mode === 'readwrite' ? { durability: 'strict' } : undefined);
  }
  catch (e) {
    return db.transaction(STORE, mode);
  }
}
async function saveState() {
  try {
    const db = await openDB();
    const items = skins.map(s => ({
      id: sid(s),
      name: s.name,
      cat: s.cat,
      scale: s.scale || 1,
      ds: dsK(s),
      hb: s.hb || 0,
      fav: s.fav ? 1 : 0,
      blob: s.blob
    }));
    await new Promise((resolve, reject) => {
      const tx = db.transaction(STORE, 'readwrite');
      const st = tx.objectStore(STORE);
      st.put(items, 'skins');
      st.put(cur, 'cur');
      st.put(skins.indexOf(oniSk), 'oniCur');
      st.put(skins.indexOf(dmSk), 'dmCur');
      tx.oncomplete = () => resolve();
      tx.onerror = () => reject(tx.error);
    });
  }
  catch (e) {
    console.warn('保存に失敗しました:', e);
  }
}
function loadImageFromBlob(blob) {
  return new Promise((resolve, reject) => {
    const url = URL.createObjectURL(blob);
    const img = new Image();
    img.onload = () => {
      URL.revokeObjectURL(url);
      resolve(img);
    };
    img.onerror = () => {
      URL.revokeObjectURL(url);
      reject(new Error('load error'));
    };
    img.src = url;
  });
}
// ホームで歩かせる時の画像サイズ別の倍率（512x1024は1倍、1024x2048は0.5倍）。スキン一覧の倍率に掛け合わせる
function homeScale(img) {
  if (img.width === 512 && img.height === 1024)
    return 1;
  if (img.width === 1024 && img.height === 2048)
    return 0.5;
  return 0;
}
async function loadState() {
  try {
    const db = await openDB();
    const { items, savedCur, savedOni, savedDm } = await new Promise((resolve, reject) => {
      const tx = db.transaction(STORE, 'readonly');
      const st = tx.objectStore(STORE);
      const r1 = st.get('skins'), r2 = st.get('cur'), r3 = st.get('oniCur'), r4 = st.get('dmCur');
      tx.oncomplete = () => resolve({ items: r1.result || [], savedCur: typeof r2.result === 'number' ? r2.result : -1, savedOni: typeof r3.result === 'number' ? r3.result : -1, savedDm: typeof r4.result === 'number' ? r4.result : -1 });
      tx.onerror = () => reject(tx.error);
    });
    const loaded = [];
    for (const it of items) {
      if (!it || !it.blob)
        continue;
      try {
        const img = await loadImageFromBlob(it.blob);
        loaded.push({
          id: it.id || newSid(),
          img,
          blob: it.blob,
          name: it.name || '名前なし',
          cat: (it.cat === 'oni' || it.cat === 'bullet') ? it.cat : 'skin',
          scale: it.scale || 1,
          ds: dsK(it),
          hb: it.hb || 0,
          fav: it.fav ? 1 : 0,
          sheet: it.cat === 'bullet' ? null : (it.cat === 'oni' ? sheetOK(img) : analyze(img))
        });
      }
      catch (e) {
      }
    }
    skins.splice(0, skins.length, ...loaded);
    if (savedCur >= 0 && savedCur < skins.length) {
      cur = savedCur;
      skin = skins[cur].img;
      sheet = skins[cur].sheet;
    }
    else {
      cur = -1;
      skin = null;
      sheet = null;
    }
    if (savedOni >= 0 && savedOni < skins.length && skins[savedOni].cat === 'oni') {
      oniSk = skins[savedOni];
      oniImg = { img: oniSk.img, blob: oniSk.blob, name: oniSk.name };
    }
    if (savedDm >= 0 && savedDm < skins.length && skins[savedDm].cat === 'bullet')
      dmSk = skins[savedDm];
    renderList();
    if (items.some(it => it && it.blob && !it.id))
      saveState();
  }
  catch (e) {
    console.warn('読み込みに失敗しました:', e);
  }
}
// ==========================================================
// スキン一覧・詳細UI
// ==========================================================

const menu = $('menu');
new MutationObserver(() => {
  edMenuBtn.textContent = menu.classList.contains('open') ? '戻る' : 'メニュー';
}).observe(menu, { attributes: true, attributeFilter: ['class'] });
$('menuBtn').onclick = () => go('home');
$('close').onclick = () => menu.classList.remove('open');
function analyze(img) {
  const off = document.createElement('canvas');
  off.width = img.width;
  off.height = img.height;
  const o = off.getContext('2d', { willReadFrequently: true });
  o.drawImage(img, 0, 0);
  const W = img.width * 63 / 64, H = img.height * 63 / 64;
  if (W < 3)
    return null;
  const cw = W / 3;
  if (H < W * 1.2 || Math.floor(H / cw) < 4)
    return null;
  const cs = Math.floor(cw);
  let x0 = cs, y0 = cs, x1 = 0, y1 = 0;
  try {
    for (let r = 0; r < 4; r++)
      for (let c = 0; c < 3; c++) {
        const d = o.getImageData(Math.floor(c * cw), Math.floor(r * cw), cs, cs).data;
        for (let y = 0; y < cs; y++)
          for (let x = 0; x < cs; x++)
            if (d[(y * cs + x) * 4 + 3] > 10) {
              if (x < x0)
                x0 = x;
              if (x > x1)
                x1 = x;
              if (y < y0)
                y0 = y;
              if (y > y1)
                y1 = y;
            }
      }
  }
  catch (e) {
    x0 = 0;
    y0 = 0;
    x1 = cs - 1;
    y1 = cs - 1;
  }
  if (x1 < x0) {
    x0 = 0;
    y0 = 0;
    x1 = cs - 1;
    y1 = cs - 1;
  }
  return { cw, bx: x0, by: y0, bw: x1 - x0 + 1, bh: y1 - y0 + 1 };
}
const ALLOWED = ['128x256', '256x512', '512x1024', '1024x2048'];
const sheetOK = img => ALLOWED.includes(img.width + 'x' + img.height) ? analyze(img) : null;
const skins = [];
let cur = -1, tab = 'skin';
const gridEl = $('grid'), msg = $('msg'), qEl = $('q');
let favOnly = false;
function tb(s) {
  if (s.tb)
    return s.tb;
  const img = s.img, q = s.sheet;
  const rw = q ? Math.floor(q.cw) : img.width, rh = q ? Math.floor(q.cw) : img.height;
  // 画像の位置による自動トリミングはせず、常にアニメーションの左上1コマ（画像全体）をそのまま表示する
  s.tb = { x: 0, y: 0, w: rw, h: rh };
  return s.tb;
  let x0 = rw, y0 = rh, x1 = -1, y1 = -1;
  try {
    const o = document.createElement('canvas');
    o.width = rw;
    o.height = rh;
    const g = o.getContext('2d', { willReadFrequently: true });
    g.drawImage(img, 0, 0, rw, rh, 0, 0, rw, rh);
    const d = g.getImageData(0, 0, rw, rh).data;
    for (let y = 0; y < rh; y++)
      for (let x = 0; x < rw; x++)
        if (d[(y * rw + x) * 4 + 3] > 10) {
          if (x < x0)
            x0 = x;
          if (x > x1)
            x1 = x;
          if (y < y0)
            y0 = y;
          if (y > y1)
            y1 = y;
        }
  }
  catch (e) {
    x1 = -1;
  }
  s.tb = x1 < x0 ? { x: 0, y: 0, w: rw, h: rh } : { x: x0, y: y0, w: x1 - x0 + 1, h: y1 - y0 + 1 };
  return s.tb;
}
function dsK(s) {
  return s.ds === 1.5 ? 1.5 : s.ds === 2 ? 2 : 1;
}
const LIST_SHRINK = 0.8; // 一覧のスキン・青鬼を少し小さく表示
function listScale(s) {
  if (s.cat === 'bullet')
    return 3;
  if (s.cat === 'oni' && !s.sheet) {
    const b = tb(s);
    return Math.min(4, 56 / Math.max(b.w, b.h));
  }
  return { 128: 3, 256: 2, 512: 1, 1024: 0.5 }[s.img.width] || 1;
}
function art(s, big) {
  const w = document.createElement('div');
  w.className = 'art';
  const c = document.createElement('canvas'), t = c.getContext('2d');
  if (!s) {
    c.width = c.height = 48;
    c.className = 'd';
    t.fillStyle = '#fff';
    t.fillRect(0, 0, 48, 48);
    t.fillStyle = '#000';
    t.fillRect(2, 2, 44, 44);
  }
  else {
    const b = tb(s);
    c.width = b.w;
    c.height = b.h;
    t.drawImage(s.img, b.x, b.y, b.w, b.h, 0, 0, b.w, b.h);
  }
  if (s) {
    const k = listScale(s) * (big ? 2 : LIST_SHRINK) * (dsK(s));
    c.style.width = 'calc(' + (c.width * k) + ' * var(--u))';
    c.style.height = 'calc(' + (c.height * k) + ' * var(--u))';
  }
  w.appendChild(c);
  return w;
}
// 図鑑：画面に映っているカードだけ画像を作り、外れたら外す（枚数が多くても重くならないように）
let listIO = null;
function renderList() {
  const st = gridEl.scrollTop;
  if (listIO)
    listIO.disconnect();
  listIO = new IntersectionObserver(es => {
    for (const en of es) {
      const d = en.target;
      if (en.isIntersecting) {
        if (!d._art) {
          d._art = art(d._s);
          d.insertBefore(d._art, d.firstChild);
        }
      }
      else if (d._art) {
        d._art.remove();
        d._art = null;
      }
    }
  }, { root: gridEl, rootMargin: '150px 0px' });
  gridEl.innerHTML = '';
  let mh = 0;
  skins.forEach(s => {
    if (s.cat !== tab)
      return;
    const t = tb(s);
    mh = Math.max(mh, t.h * listScale(s) * LIST_SHRINK * (dsK(s)));
  });
  gridEl.style.setProperty('--mh', 'calc(' + mh + ' * var(--u))');
  const kw = qEl.value.trim().toLowerCase();
  let n = 0;
  skins.forEach((s, i) => {
    if (s.cat !== tab)
      return;
    const nm = s.name;
    if (favOnly && !s.fav)
      return;
    if (kw && !nm.toLowerCase().includes(kw))
      return;
    n++;
    const d = document.createElement('div');
    d.className = 'card';
    d.dataset.i = i;
    d.oncontextmenu = e => e.preventDefault();
    d._s = s;
    listIO.observe(d); // 画像は、画面に映ったときに作る
    if ((s.cat === 'skin' && i === cur) || (s.cat === 'oni' && s === oniSk) || (s.cat === 'bullet' && s === dmSk)) {
      const u = document.createElement('div');
      u.className = 'use';
      u.textContent = '使用中';
      d.appendChild(u);
    }
    d.onclick = () => {
      if (!noClick)
        openDetail(i);
    };
    gridEl.appendChild(d);
  });
  if (!n) {
    const e = document.createElement('div');
    e.className = 'empty';
    e.textContent = '';
    gridEl.appendChild(e);
  }
  gridEl.scrollTop = st;
  updArrows();
}
qEl.oninput = renderList;
$('favOnly').onclick = () => {
  favOnly = !favOnly;
  $('favOnly').classList.toggle('on', favOnly);
  $('favOnly').setAttribute('aria-pressed', favOnly);
  renderList();
};
document.querySelectorAll('.tab').forEach(b => b.onclick = () => {
  tab = b.dataset.t;
  document.querySelectorAll('.tab').forEach(x => x.classList.toggle('on', x === b));
  detail.classList.remove('on');
  nameBar.classList.remove('on');
  pending = null;
  gridEl.scrollTop = 0;
  renderList();
});
let pending = null;
const nameBar = $('nameBar'), nameIn = $('nameIn');
function addPending() {
  if (!pending)
    return;
  pending.name = nameIn.value.trim() || '名前なし';
  pending.cat = tab;
  skins.push(pending);
  pending = null;
  nameBar.classList.remove('on');
  select(skins.length - 1);
  saveState();
}
$('nameOk').onclick = addPending;
nameIn.onkeydown = e => {
  if (e.key === 'Enter')
    addPending();
};
$('nameNo').onclick = () => {
  pending = null;
  nameBar.classList.remove('on');
};
const detail = $('detail');
let dIdx = 0;
function openDetail(i) {
  disarm();
  dIdx = i;
  const s = skins[i];
  const dn = $('dtName');
  dn.value = s.name;
  dn.readOnly = false;
  const a = $('dtArt');
  a.innerHTML = '';
  a.appendChild(art(s, true).firstChild);
  a.classList.toggle('ctr', s.cat === 'bullet');
  $('dtFav').classList.toggle('on', !!s.fav);
  updSz();
  $('dtUse').textContent = { oni: 'この青鬼を使う', bullet: 'この弾幕を使う' }[s.cat] || 'スキンを使う';
  {
    const szw = $('detail').querySelector('.szw');
    szw.style.display = (s.cat === 'skin' || s.cat === 'oni') ? '' : 'none';
    szw.children[1].style.display = 'none'; // 弾幕の当たり判定はデバッグ設定へ移動
    $('dtSetBtn').style.display = (s.cat === 'skin' || s.cat === 'oni') ? '' : 'none';
  }
  $('dtSet').classList.remove('on');
  detail.classList.add('on');
}
function updSz() {
  const s = skins[dIdx];
  document.querySelectorAll('.sz').forEach(g => {
    const key = g.dataset.k;
    let k = s ? (s[key] || 1) : 1;
    if (key === 'hb' && s && !s.hb)
      k = (s.scale || 1) < 1 ? 1 : (s.scale || 1) < 2 ? 2 : 3;
    g.querySelectorAll('.box').forEach(b => {
      b.disabled = !s;
      b.classList.toggle('on', !!s && +b.dataset.s === k);
    });
  });
}
document.querySelectorAll('.sz').forEach(g => g.querySelectorAll('.box').forEach(b => b.onclick = () => {
  const s = skins[dIdx];
  if (!s)
    return;
  s[g.dataset.k] = +b.dataset.s;
  const a = $('dtArt');
  a.innerHTML = '';
  a.appendChild(art(s, true).firstChild);
  a.classList.toggle('ctr', s.cat === 'bullet');
  updSz();
  renderList();
  saveState();
}));
$('dtFav').onclick = () => {
  const s = skins[dIdx];
  if (!s)
    return;
  s.fav = s.fav ? 0 : 1;
  $('dtFav').classList.toggle('on', !!s.fav);
  renderList();
  saveState();
};
$('dtClose').onclick = () => detail.classList.remove('on');
$('dtSetBtn').onclick = () => {
  updSz();
  $('dtSet').classList.add('on');
};
$('dtSetClose').onclick = () => $('dtSet').classList.remove('on');
const dn0 = $('dtName');
dn0.onchange = () => {
  const s = skins[dIdx];
  if (!s)
    return;
  s.name = dn0.value.trim() || s.name;
  dn0.value = s.name;
  if (s === oniSk && oniImg)
    oniImg.name = s.name;
  renderList();
  saveState();
};
dn0.onkeydown = e => {
  if (e.key === 'Enter')
    dn0.blur();
};
let drag = null, lp = null, dragTimer = null, noClick = false, movedOrder = false;
gridEl.addEventListener('pointerdown', e => {
  const c = e.target.closest('.card');
  if (!c || drag)
    return;
  lp = { id: e.pointerId, x: e.clientX, y: e.clientY };
  clearTimeout(dragTimer);
  dragTimer = setTimeout(() => {
    movedOrder = false;
    drag = { id: lp.id, el: c, px: lp.x, py: lp.y, tick: setInterval(autoScroll, 16) };
    if (navigator.vibrate)
      navigator.vibrate(15);
    applyDrag();
  }, 400);
});
gridEl.addEventListener('touchmove', e => {
  if (drag && e.cancelable)
    e.preventDefault();
}, { passive: false });
addEventListener('pointermove', e => {
  if (lp && !drag && e.pointerId === lp.id && Math.hypot(e.clientX - lp.x, e.clientY - lp.y) > 10) {
    clearTimeout(dragTimer);
    lp = null;
    return;
  }
  if (drag && e.pointerId === drag.id) {
    drag.px = e.clientX;
    drag.py = e.clientY;
    updateDrag();
  }
});
function endDrag(e) {
  clearTimeout(dragTimer);
  lp = null;
  if (!drag || e.pointerId !== drag.id)
    return;
  clearInterval(drag.tick);
  drag = null;
  noClick = true;
  setTimeout(() => {
    noClick = false;
  }, 150);
  renderList();
  if (movedOrder) {
    movedOrder = false;
    saveState();
  }
}
addEventListener('pointerup', endDrag);
addEventListener('pointercancel', endDrag);
function applyDrag() {
  const el = drag.el;
  el.classList.add('drag');
  el.style.transform = '';
  const r = el.getBoundingClientRect();
  el.style.transform = 'translate(' + (drag.px - r.left - r.width / 2) + 'px,' + (drag.py - r.top - r.height / 2) + 'px) scale(1.08)';
}
function updateDrag() {
  const a = drag.el, di = +a.dataset.i;
  for (const b of gridEl.children) {
    const j = +b.dataset.i;
    if (b === a)
      continue;
    const r = b.getBoundingClientRect();
    if (drag.px > r.left && drag.px < r.right && drag.py > r.top && drag.py < r.bottom) {
      skins.splice(j, 0, skins.splice(di, 1)[0]);
      if (cur === di)
        cur = j;
      else if (di < j && cur > di && cur <= j)
        cur--;
      else if (di > j && cur >= j && cur < di)
        cur++;
      movedOrder = true;
      for (const c of gridEl.children) {
        const k = +c.dataset.i;
        if (c === a)
          c.dataset.i = j;
        else if (di < j && k > di && k <= j)
          c.dataset.i = k - 1;
        else if (di > j && k >= j && k < di)
          c.dataset.i = k + 1;
      }
      gridEl.insertBefore(a, j > di ? b.nextSibling : b);
      break;
    }
  }
  applyDrag();
}
function autoScroll() {
  if (!drag)
    return;
  const r = gridEl.getBoundingClientRect();
  let d = 0;
  if (drag.py < r.top + 50)
    d = -40;
  else if (drag.py > r.bottom - 50)
    d = 40;
  if (d) {
    gridEl.scrollTop += d;
    updateDrag();
  }
}
function confirmDel(sub, title, yes) {
  return new Promise(res => {
    let el = document.getElementById('cfm');
    if (!el) {
      el = document.createElement('div');
      el.id = 'cfm';
      el.innerHTML = '<div class="cb"><div class="ct">本当に削除しますか？</div><div class="cs"></div><div class="cr"><button class="cn" type="button">いいえ</button><button class="cy" type="button">削除</button></div></div>';
      document.body.appendChild(el);
    }
    const sb = el.querySelector('.cs');
    sb.textContent = sub || '';
    sb.style.display = sub ? '' : 'none';
    el.querySelector('.ct').textContent = title || '本当に削除しますか？';
    el.querySelector('.cy').textContent = yes || '削除';
    const done = v => {
      el.classList.remove('on');
      res(v);
    };
    el.querySelector('.cn').onclick = () => done(false);
    el.querySelector('.cy').onclick = () => done(true);
    el.classList.add('on');
  });
}
const dtDel = $('dtDel');
let delT = 0;
function disarm() {
  clearTimeout(delT);
  dtDel.classList.remove('arm');
  dtDel.textContent = '削除';
}
dtDel.onclick = async () => {
  if (!(await confirmDel()))
    return;
  disarm();
  if (!skins[dIdx])
    return;
  if (skins[dIdx] === oniSk) {
    oniSk = null;
    oniImg = null;
    dbDel('oniImg').catch(() => {
    });
  }
  if (skins[dIdx] === dmSk)
    dmSk = null;
  skins.splice(dIdx, 1);
  if (cur === dIdx) {
    cur = -1;
    skin = null;
    sheet = null;
  }
  else if (cur > dIdx)
    cur--;
  detail.classList.remove('on');
  renderList();
  saveState();
};
$('dtClose').addEventListener('click', disarm);
$('dtUse').onclick = () => {
  select(dIdx);
  detail.classList.remove('on');
  saveState();
};
let scTween = 0;
function scrollGrid(dy) {
  cancelAnimationFrame(scTween);
  const from = gridEl.scrollTop, max = gridEl.scrollHeight - gridEl.clientHeight;
  const to = Math.max(0, Math.min(max, from + dy)), t0 = performance.now();
  (function step(t) {
    const k = Math.min(1, (t - t0) / 220), e = 1 - Math.pow(1 - k, 3);
    gridEl.scrollTop = from + (to - from) * e;
    updArrows();
    if (k < 1)
      scTween = requestAnimationFrame(step);
  })(t0);
}
function updArrows() {
  const max = gridEl.scrollHeight - gridEl.clientHeight;
  $('up').disabled = gridEl.scrollTop <= 1;
  $('down').disabled = gridEl.scrollTop >= max - 1;
}
$('up').onclick = () => scrollGrid(-1e9);
$('down').onclick = () => scrollGrid(1e9);
gridEl.addEventListener('scroll', updArrows);
addEventListener('resize', updArrows);
function select(i) {
  const s = skins[i];
  if (s && s.cat === 'bullet') {
    dmSk = s;
    renderList();
    return;
  }
  if (s && s.cat === 'oni') {
    oniSk = s;
    oniImg = { img: s.img, blob: s.blob, name: s.name };
    dbPut('oniImg', { blob: s.blob, name: s.name }).catch(() => {
    });
    renderList();
    return;
  }
  cur = i;
  skin = s ? s.img : null;
  sheet = s ? s.sheet : null;
  renderList();
}
{
  const fileLb = $('file').parentNode;
  fileLb.addEventListener('click', e => {
    if (e.target === $('file'))
      return;
    e.preventDefault();
    $('file').click();
  });
}
$('file').onchange = e => {
  const f = e.target.files[0];
  e.target.value = '';
  if (!f)
    return;
  msg.textContent = '';
  const blob = f.slice(0, f.size, f.type);
  const url = URL.createObjectURL(blob), img = new Image();
  img.onload = () => {
    URL.revokeObjectURL(url);
    const k = img.width + 'x' + img.height;
    if (tab === 'bullet' && k !== '16x16') {
      msg.textContent = '読み込めません。弾幕の画像は 16x16 のみ使えます(この画像は ' + k + ')。';
      return;
    }
    if ((tab === 'skin' || tab === 'oni') && !ALLOWED.includes(k)) {
      msg.textContent = '読み込めません。使えるサイズは 128x256 / 256x512 / 512x1024 / 1024x2048 です(この画像は ' + k + ')。';
      return;
    }
    pending = { img, blob, sheet: tab === 'bullet' ? null : analyze(img), scale: 1 };
    nameIn.value = f.name.replace(/\.[^.]+$/, '');
    nameBar.classList.add('on');
    nameIn.focus();
    nameIn.select();
  };
  img.onerror = () => {
    msg.textContent = '画像を読み込めませんでした。';
  };
  img.src = url;
};
// ==========================================================
// BGM・SE（音設定・再生）
// ==========================================================

const sfx = { buf: null, blob: null, name: '', ac: null };
const oneBuf = { dead: null, ready: null, go: null, swon: null, swoff: null, warp: null, stpush: null, clear: null, cresult: null };
const isOne = k => k === 'sfx' || k in oneBuf;
const sfxDlg = $('sfxDlg'), sfxMsg = $('sfxMsg');
const audioCtx = () => sfx.ac || (sfx.ac = new (window.AudioContext || window.webkitAudioContext)());
function sfxPlay(b) {
  if (arguments.length === 0)
    b = sfx.buf; // 引数なし＝ボタン音。個別の音が未設定（null）のときはボタン音で代用せず無音
  if (!b)
    return;
  const c = audioCtx(), s = c.createBufferSource();
  if (c.state === 'suspended')
    c.resume();
  s.buffer = b;
  s.connect(c.destination);
  s.start();
}
const SND_CATS = [['sfx', 'ボタンのSE'], ['title', 'ホーム中のBGM'], ['edit', '編集中のBGM'], ['play', 'プレイ中のBGM'], ['menu', 'プレイ中のBGM'], ['o1', '青鬼1体のBGM'], ['o2', '青鬼2体のBGM'], ['o3', '青鬼3体のBGM'], ['warp', '移動時のSE'], ['stpush', '石像を押した時のSE'], ['swon', '牢屋のSE'], ['dead', 'ゲームオーバーのSE'], ['ready', 'カウントダウンのSE'], ['go', 'カウントスタートのSE'], ['clear', '勝利のSE'], ['cresult', '勝利リザルトのSE']];
const sndLib = { sfx: { list: [], sel: '' }, title: { list: [], sel: '' }, edit: { list: [], sel: '' }, play: { list: [], sel: '' }, menu: { list: [], sel: '' }, o1: { list: [], sel: '' }, o2: { list: [], sel: '' }, o3: { list: [], sel: '' }, dead: { list: [], sel: '' }, ready: { list: [], sel: '' }, go: { list: [], sel: '' }, swon: { list: [], sel: '' }, swoff: { list: [], sel: '' }, warp: { list: [], sel: '' }, stpush: { list: [], sel: '' }, clear: { list: [], sel: '' }, cresult: { list: [], sel: '' } };
const sndErr = {};
const sndId = () => 'n' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6);
const bgm = { title: null, edit: null, play: null, menu: null, o1: null, o2: null, o3: null };
const isOniK = k => k === 'o1' || k === 'o2' || k === 'o3';
const isPrevMenu = () => bgmPrev === 'menu' || isOniK(bgmPrev);
const bgmEl = new Audio();
bgmEl.loop = true;
bgmEl.volume = .7;
bgmEl.preload = 'auto';
let bgmUrl = '', bgmPrev = '';
let sndReady = false, sndSaving = Promise.resolve();
function saveSnd() {
  if (!sndReady)
    return sndSaving;
  const o = {};
  for (const [k] of SND_CATS)
    o[k] = { sel: sndLib[k].sel, list: sndLib[k].list.map(u => ({ id: u.id, name: u.name, blob: u.blob })) };
  return sndSaving = sndSaving.then(async () => {
    const db = await openDB();
    await new Promise((res, rej) => {
      const tx = db.transaction(STORE, 'readwrite');
      tx.objectStore(STORE).put(o, 'sndlib');
      tx.oncomplete = res;
      tx.onerror = tx.onabort = () => rej(tx.error || new Error('abort'));
    });
  }).catch(e => {
    console.warn(e);
    sfxMsg.textContent = '音の保存に失敗しました（端末の空き容量を確認してください）。';
  });
}
const AUDIO_MIME = { mp3: 'audio/mpeg', m4a: 'audio/mp4', mp4: 'audio/mp4', aac: 'audio/aac', ogg: 'audio/ogg', oga: 'audio/ogg', opus: 'audio/ogg', flac: 'audio/flac', wav: 'audio/wav', webm: 'audio/webm' };
async function applySnd(k) {
  const L = sndLib[k], it = L.list.find(u => u.id === L.sel) || null;
  if (k === 'sfx') {
    if (!it) {
      sfx.buf = sfx.blob = null;
      sfx.name = '';
    }
    else {
      if (!it.buf)
        it.buf = await audioCtx().decodeAudioData(await it.blob.arrayBuffer());
      Object.assign(sfx, { buf: it.buf, blob: it.blob, name: it.name });
    }
  }
  else if (k in oneBuf) {
    if (!it)
      oneBuf[k] = null;
    else {
      if (!it.buf)
        it.buf = await audioCtx().decodeAudioData(await it.blob.arrayBuffer());
      oneBuf[k] = it.buf;
    }
  }
  else {
    if (it && !it.url)
      it.url = URL.createObjectURL(it.blob);
    bgm[k] = it;
    if (!isOniK(k) || bgmPrev === k)
      bgmUrl = '';
    bgmSync();
  }
}
const BGM_MIN = 0.1, BGM_MAX = 480, SE_MIN = 0.1, SE_MAX = 20;
async function sndAdd(k, f) {
  const fail = t => {
    sndErr[k] = t;
    updBgm();
  };
  if (!AUDIO_OK(f))
    return fail('音声ファイルを選んでください。');
  const lim = isOne(k) ? 5e6 : 100e6;
  if (f.size > lim)
    return fail('ファイルが大きすぎます。' + (lim / 1e6) + 'MB以内にしてください。');
  let blob;
  try {
    blob = new Blob([await f.arrayBuffer()], { type: f.type || AUDIO_MIME[(f.name.split('.').pop() || '').toLowerCase()] || 'audio/wav' });
  }
  catch (e) {
    return fail('この音声ファイルは読み込めませんでした。');
  }
  if (!isOne(k)) {
    let d;
    try {
      d = await tvDuration(blob, 'audio');
    }
    catch (e) {
      return fail('この音声ファイルは読み込めませんでした。');
    }
    if (!isFinite(d) || d < BGM_MIN - .05 || d > BGM_MAX + .05) {
      const t = x => x < 60 ? x.toFixed(1) + '秒' : Math.floor(x / 60) + '分' + String(Math.floor(x % 60)).padStart(2, '0') + '秒';
      return fail('BGMは0.1秒〜8分のものを選んでください。この曲は' + (isFinite(d) ? t(d) : '長さ不明') + 'です。');
    }
  }
  const it = { id: sndId(), name: f.name.replace(/\.[^.]+$/, ''), blob };
  if (isOne(k)) {
    try {
      it.buf = await audioCtx().decodeAudioData(await blob.arrayBuffer());
    }
    catch (e) {
      return fail('この音声ファイルは読み込めませんでした。');
    }
    const sd = it.buf.duration;
    if (!isFinite(sd) || sd < SE_MIN - .05 || sd > SE_MAX + .05)
      return fail('SEは' + SE_MIN + '秒〜' + SE_MAX + '秒のものを選んでください。この音は' + (isFinite(sd) ? sd.toFixed(1) + '秒' : '長さ不明') + 'です。');
  }
  sndLib[k].list.push(it);
  sndLib[k].sel = it.id;
  sndErr[k] = '';
  try {
    await applySnd(k);
  }
  catch (e) {
    sndLib[k].list.pop();
    sndLib[k].sel = '';
    return fail('この音声ファイルは読み込めませんでした。');
  }
  saveSnd();
  if (k === 'sfx')
    sfxPlay();
  else if (k in oneBuf)
    sfxPlay(oneBuf[k]);
  else
    bgmPrev = k;
  bgmSync();
  updBgm();
}
function sndRemove(k, u) {
  const L = sndLib[k], i = L.list.indexOf(u);
  if (i < 0)
    return;
  L.list.splice(i, 1);
  if (u.url)
    URL.revokeObjectURL(u.url);
  if (L.sel === u.id) {
    L.sel = '';
    if (bgmPrev === k)
      bgmPrev = '';
  }
  applySnd(k).then(() => {
    saveSnd();
    updBgm();
  });
}
function sndCfg(k) {
  const L = sndLib[k];
  return { list: L.list, sel: () => L.sel,
    pick: u => {
      L.sel = L.sel === u.id ? '' : u.id;
      if (!isOne(k))
        bgmPrev = L.sel ? k : '';
      applySnd(k).then(() => {
        saveSnd();
        bgmSync();
        updBgm();
        if (k === 'sfx' && L.sel)
          sfxPlay();
        if (k in oneBuf && L.sel)
          sfxPlay(oneBuf[k]);
      });
    },
    rename: (u, n) => {
      u.name = n;
      saveSnd();
    },
    remove: u => sndRemove(k, u),
    reorder: ids => {
      reorderBy(L.list, ids);
      saveSnd();
    },
    add: f => sndAdd(k, f), err: () => sndErr[k] || '', rerender: updBgm };
}
const BGM_KEYS = ['title', 'edit', 'play', 'o1', 'o2', 'o3'];
function renderSnd() {
  const bgmBox = $('sndLists'), seBox = $('seLists');
  if (!bgmBox || !seBox)
    return;
  renderTv();
  const dl = sfxDlg.querySelector('#setSub .sc'), top = dl ? dl.scrollTop : 0;
  bgmBox.innerHTML = '';
  seBox.innerHTML = '';
  SND_CATS.forEach(([k, t]) => {
    if (k === 'menu')
      return;
    const g = document.createElement('div');
    g.style.cssText = 'display:flex;flex-direction:column;gap:calc(6 * var(--u))';
    const h = document.createElement('div');
    h.className = 'szl';
    h.textContent = t;
    g.appendChild(h);
    g.appendChild(sndRows(sndCfg(k)));
    (BGM_KEYS.includes(k) ? bgmBox : seBox).appendChild(g);
  });
  if (dl)
    dl.scrollTop = top;
}
function updBgm() {
  if (sfxDlg.classList.contains('on'))
    renderSnd();
  if (edMenuOpen && edSub === 'game')
    renderEdMenu();
}
const SET_PAGES = { tv: ['タイトル画面設定', 'tvBox'], bgm: ['BGM設定', 'sndLists'], se: ['SE設定', 'seLists'], gim: ['ギミック画像設定', 'gimBox'] };
function setHub() {
  allDisarm();
  sfxMsg.textContent = '';
  $('hubMsg').textContent = '';
  $('setDlg').classList.add('hub');
  document.querySelectorAll('#setDlg .sc').forEach(e => {
    e.scrollTop = 0;
  });
}
function setPage(p) {
  const [title, id] = SET_PAGES[p];
  Object.values(SET_PAGES).forEach(([, i]) => {
    $(i).style.display = i === id ? 'flex' : 'none';
  });
  $('subTitle').textContent = title;
  $('setDlg').classList.remove('hub');
  document.querySelectorAll('#setDlg .sc').forEach(e => {
    e.scrollTop = 0;
  });
}
function openSfx() {
  allDisarm();
  sfxMsg.textContent = '';
  renderSnd();
  renderGim();
  setHub();
  sfxDlg.classList.add('on');
}
document.querySelectorAll('#setHub .hubBtn').forEach(b => {
  b.onclick = () => {
    if (b.dataset.p === 'dbg') {
      sfxDlg.classList.remove('on');
      allDisarm();
      $('dbgMsg').textContent = '';
      $('dbgDlg').classList.add('on');
      return;
    }
    setPage(b.dataset.p);
  };
});
// --- 全データの書き出し／読み込み ---
const BACKUP_NAME = 'aooni_maker_backup.json';
const idbReq = r => new Promise((res, rej) => {
  r.onsuccess = () => res(r.result);
  r.onerror = () => rej(r.error);
});
async function encBackup(v) {
  if (v instanceof Blob)
    return { __blob: await blobToDataUrl(v), t: v.type, n: v.name };
  if (v instanceof ArrayBuffer)
    return { __ab: await blobToDataUrl(new Blob([v])) };
  if (Array.isArray(v)) {
    const a = [];
    for (const x of v)
      a.push(await encBackup(x));
    return a;
  }
  if (v && typeof v === 'object') {
    const o = {};
    for (const k of Object.keys(v))
      o[k] = await encBackup(v[k]);
    return o;
  }
  return v;
}
async function decBackup(v) {
  if (Array.isArray(v)) {
    const a = [];
    for (const x of v)
      a.push(await decBackup(x));
    return a;
  }
  if (v && typeof v === 'object') {
    if (typeof v.__blob === 'string') {
      const b = dataUrlToBlob(v.__blob), t = v.t || '';
      return v.n ? new File([b], v.n, { type: t }) : new Blob([b], { type: t });
    }
    if (typeof v.__ab === 'string')
      return await dataUrlToBlob(v.__ab).arrayBuffer();
    const o = {};
    for (const k of Object.keys(v))
      o[k] = await decBackup(v[k]);
    return o;
  }
  return v;
}
$('dataExport').onclick = async () => {
  const msg = $('dbgMsg');
  msg.textContent = '書き出し中…';
  try {
    const db = await openDB();
    const st = dbTx(db, 'readonly').objectStore(STORE);
    const [keys, vals] = await Promise.all([idbReq(st.getAllKeys()), idbReq(st.getAll())]);
    const data = [];
    for (let i = 0; i < keys.length; i++)
      data.push([keys[i], await encBackup(vals[i])]);
    const blob = new Blob([JSON.stringify({ app: 'aooni_maker', v: 1, data })], { type: 'application/json' });
    const a = document.createElement('a');
    a.href = URL.createObjectURL(blob);
    a.download = BACKUP_NAME;
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(a.href), 10000);
    msg.textContent = '書き出しました。';
  }
  catch (e) {
    msg.textContent = '書き出しに失敗しました。';
  }
};
$('dataImport').onclick = () => $('dataFile').click();
$('dataFile').onchange = async e => {
  const f = e.target.files[0], msg = $('dbgMsg');
  e.target.value = '';
  if (!f)
    return;
  if (!(await confirmDel('現在のデータはすべて上書きされます', 'データを読み込みますか？', '読み込む')))
    return;
  msg.textContent = '読み込み中…';
  try {
    const j = JSON.parse(await f.text());
    if (!j || j.app !== 'aooni_maker' || !Array.isArray(j.data))
      throw new Error('bad file');
    const items = [];
    for (const [k, v] of j.data)
      items.push([k, await decBackup(v)]);
    const db = await openDB();
    await new Promise((res, rej) => {
      const tx = db.transaction(STORE, 'readwrite');
      const st = tx.objectStore(STORE);
      st.clear();
      items.forEach(([k, v]) => st.put(v, k));
      tx.oncomplete = res;
      tx.onerror = () => rej(tx.error);
      tx.onabort = () => rej(tx.error);
    });
    location.reload();
  }
  catch (err) {
    msg.textContent = '読み込みに失敗しました。ファイルを確認してください。';
  }
};
$('subBack').onclick = () => {
  allDisarm();
  bgmPrev = '';
  bgmSync();
  setHub();
};
$('sfxClose').onclick = () => {
  allDisarm();
  bgmPrev = '';
  bgmSync();
  sfxDlg.classList.remove('on');
};
addEventListener('pointerdown', e => {
  const b = e.target.closest('button,label,.card');
  if (b && !b.disabled && !b.dataset.ns)
    sfxPlay();
}, true);
addEventListener('pointerup', () => {
  const c = sfx.ac;
  if (c && c.state === 'suspended')
    c.resume();
}, true);
// ==========================================================
// プレイ中のBGM（通常BGM／青鬼接近BGM）
// ==========================================================

function curBgmKey() {
  return bgmPrev || (mode === 'edit' ? 'edit' : mode === 'play' ? (bgm.menu ? 'menu' : 'play') : 'title');
}
// --- プレイ中のBGM（通常BGM／青鬼接近BGM）---
// 青鬼が半径ONI_BGM_RマスにいるとBGMを青鬼数に合わせたものへ切替。聞こえない方は停止し、鳴らす時は毎回最初から。
const ONI_KEYS = ['o1', 'o2', 'o3'], ONI_BGM_R = 10, BGM_VOL = .7, VOICE_MAX = 10e6;
// プレイ中のBGM用：WebAudioのバッファ再生（ループの継ぎ目や頭出しで前の音が混ざらない）。大きいファイルはaudio要素で代用。
class BufVoice {
  constructor(it) {
    this.it = it;
    this.g = null;
    this.s = null;
    this.cv = -1;
  }
  start() {
    this.stop();
    const c = audioCtx();
    if (c.state === 'suspended')
      c.resume();
    if (!this.g) {
      this.g = c.createGain();
      this.g.connect(c.destination);
    }
    const s = c.createBufferSource();
    s.buffer = this.it.vbuf;
    s.loop = true;
    s.connect(this.g);
    s.start(0);
    this.s = s;
  }
  stop() {
    if (this.s) {
      try {
        this.s.stop();
      }
      catch (e) {
      }
      try {
        this.s.disconnect();
      }
      catch (e) {
      }
      this.s = null;
    }
  }
  vol(v) {
    if (!this.g) {
      const c = audioCtx();
      this.g = c.createGain();
      this.g.connect(c.destination);
    }
    if (v !== this.cv) {
      this.cv = v;
      this.g.gain.value = v;
    }
  }
}
class ElVoice {
  constructor(it) {
    this.on = false;
    this.cv = -1;
    this.g = null;
    const a = this.a = new Audio();
    a.loop = true;
    a.preload = 'auto';
    a.src = it.url;
    try {
      const c = audioCtx();
      this.g = c.createGain();
      c.createMediaElementSource(a).connect(this.g);
      this.g.connect(c.destination);
    }
    catch (e) {
      this.g = null;
    }
  }
  start() {
    const a = this.a;
    this.on = true;
    a.pause();
    try {
      const c = audioCtx();
      if (c.state === 'suspended')
        c.resume();
    }
    catch (e) {
    }
    const run = () => {
      if (!this.on)
        return;
      const q = a.play();
      if (q && q.catch)
        q.catch(() => {
        });
    };
    if (a.currentTime > .01) {
      a.addEventListener('seeked', run, { once: true });
      a.currentTime = 0;
    }
    else
      run();
  }
  stop() {
    this.on = false;
    this.a.pause();
  }
  vol(v) {
    if (v === this.cv)
      return;
    this.cv = v;
    if (this.g)
      this.g.gain.value = v;
    else
      this.a.volume = v;
  }
}
function decodeVoice(it) {
  if (!it || it.vbuf || it._dec || !it.blob || it.blob.size > VOICE_MAX)
    return;
  it._dec = performance.now();
  it.blob.arrayBuffer().then(ab => audioCtx().decodeAudioData(ab)).then(b => {
    it.vbuf = b;
  }).catch(() => {
  }).then(() => {
    it._decDone = 1;
  });
}
function makeVoice(it) {
  return it.vbuf ? (it._bv || (it._bv = new BufVoice(it))) : (it._ev || (it._ev = new ElVoice(it)));
}
const mainSlot = { v: null, it: null }, oniSlot = { v: null, it: null };
function slotSet(sl, it, vol) {
  if (!it) {
    if (sl.v) {
      sl.v.stop();
      sl.v = null;
      sl.it = null;
    }
    return;
  }
  if (sl.it !== it || !sl.v) {
    if (sl.v) {
      sl.v.stop();
      sl.v = null;
      sl.it = null;
    }
    if (it._dec && !it._decDone && performance.now() - it._dec < 2000)
      return;
    const v = makeVoice(it);
    v.vol(vol);
    v.start();
    sl.v = v;
    sl.it = it;
  }
  sl.v.vol(vol);
}
function preloadOniBgm() {
  try {
    decodeVoice(bgm[curBgmKey()]);
    decodeVoice(bgm.play);
    ONI_KEYS.forEach(k => decodeVoice(bgm[k]));
  }
  catch (e) {
  }
}
function oniBgmUpdate() {
  if (document.hidden)
    return;
  const inPlay = mode === 'play' && !bgmPrev;
  if (inPlay && cleared) { // クリア後：タイトル画面の設定で選んだ「プレイ中BGM」を流す（青鬼BGM・ゲームシステムBGMは止める）
    slotSet(mainSlot, bgm.play || bgm[curBgmKey()], BGM_VOL);
    slotSet(oniSlot, null, 0);
    return;
  }
  let near = 1e9, cnt = 0;
  if (inPlay && !caught && !readyOn) {
    for (const o of onisRt) {
      if (oniT < o.at)
        continue;
      cnt++;
      const d = Math.hypot(o.x - player.x, o.y - player.y) / TILE;
      if (d < near)
        near = d;
    }
  }
  const pri = !!bgm.menu; // ゲームシステムのBGMが設定されていれば常に優先（青鬼BGMは鳴らさない）
  const inR = !pri && near < ONI_BGM_R;
  const oit = inR && cnt > 0 ? bgm[ONI_KEYS[Math.min(cnt, 3) - 1]] : null;
  slotSet(mainSlot, inPlay && !inR ? bgm[curBgmKey()] : null, BGM_VOL);
  slotSet(oniSlot, oit, Math.min(1, .5 + (ONI_BGM_R - 1 - Math.floor(near)) * .125));
}
function resetOniBgm() {
  slotSet(mainSlot, null, 0);
  slotSet(oniSlot, null, 0);
}
function restartBgm() {
  resetOniBgm();
  try {
    bgmEl.currentTime = 0;
  }
  catch (e) {
  }
  bgmSync();
}
function bgmSync() {
  if (mode === 'play' && !bgmPrev) {
    bgmEl.pause();
    return;
  }
  const k = curBgmKey(), d = bgm[k];
  if (!d) {
    bgmEl.pause();
    bgmUrl = '';
    return;
  }
  if (document.hidden) {
    bgmEl.pause();
    return;
  }
  if (bgmUrl !== d.url) {
    bgmEl.src = d.url;
    bgmUrl = d.url;
    bgmEl.currentTime = 0;
  }
  if (bgmEl.paused) {
    const p = bgmEl.play();
    if (p && p.catch)
      p.catch(() => {
      });
  }
}
bgmEl.onerror = () => {
  if (bgmUrl) {
    const k = curBgmKey();
    sndErr[k] = 'この音声ファイルは再生できませんでした。';
    sfxMsg.textContent = 'この音声ファイルは再生できませんでした。';
    updBgm();
  }
};
async function loadSnd() {
  try {
    const db = await openDB();
    const get = key => new Promise((res, rej) => {
      const r = db.transaction(STORE).objectStore(STORE).get(key);
      r.onsuccess = () => res(r.result);
      r.onerror = () => rej(r.error);
    });
    const d = await get('sndlib');
    if (d && typeof d === 'object') {
      for (const [k] of SND_CATS) {
        const c = d[k];
        if (c && Array.isArray(c.list)) {
          sndLib[k].list = c.list.filter(u => u && u.blob).map(u => ({ id: String(u.id), name: u.name || '名前なし', blob: u.blob }));
          sndLib[k].sel = sndLib[k].list.some(u => u.id === c.sel) ? c.sel : '';
        }
      }
    }
    else {
      const o = await get('sfx');
      if (o && o.blob) {
        const it = { id: sndId(), name: o.name || '名前なし', blob: o.blob };
        sndLib.sfx.list.push(it);
        sndLib.sfx.sel = it.id;
      }
      for (const [k] of SND_CATS) {
        if (isOne(k))
          continue;
        const b = await get('bgm_' + k);
        if (b && b.blob) {
          const it = { id: sndId(), name: b.name || '名前なし', blob: b.blob };
          sndLib[k].list.push(it);
          sndLib[k].sel = it.id;
        }
      }
      sndReady = true;
      saveSnd();
    }
    sndReady = true;
    for (const [k] of SND_CATS) {
      try {
        await applySnd(k);
      }
      catch (e) {
        console.warn(e);
      }
    }
  }
  catch (e) {
    console.warn(e);
  }
  updBgm();
  bgmSync();
  try {
    if (navigator.storage && navigator.storage.persist)
      navigator.storage.persist().catch(() => {
      });
  }
  catch (e) {
  }
}
// ==========================================================
// 初期化・起動時の読込
// ==========================================================

['pointerup', 'keydown', 'touchend'].forEach(ev => addEventListener(ev, () => {
  if (bgmEl.paused)
    bgmSync();
}, true));
document.addEventListener('visibilitychange', () => {
  bgmSync();
  try {
    const c = sfx.ac;
    if (c) {
      if (document.hidden)
        c.suspend();
      else
        c.resume();
    }
  }
  catch (e) {
  }
});
renderList();
loadState();
loadMap();
loadSnd();
loadOniImg();
loadDm();
// ==========================================================
// ギミック・当たり判定の更新（プレイヤー移動・石像・感圧板・updateCore）
// ==========================================================

function dir() {
  const f = pset.flip;
  if (keys.u)
    return [0, f ? 1 : -1];
  if (keys.d)
    return [0, f ? -1 : 1];
  if (keys.l)
    return [f ? 1 : -1, 0];
  if (keys.r)
    return [f ? -1 : 1, 0];
  if (vec.x || vec.y) {
    const vx = f ? -vec.x : vec.x, vy = f ? -vec.y : vec.y;
    return Math.abs(vx) > Math.abs(vy) ? [Math.sign(vx), 0] : [0, Math.sign(vy)];
  }
  return [0, 0];
}
const ST_MS = 200; // 石像が動く時間（0.2秒）
function updPp(silent) {
  const on = new Set(), ks = new Set();
  if (pps.size) {
    const occ = new Set([ckey(Math.floor(player.x / TILE), Math.floor(player.y / TILE))]);
    stR.forEach(s => occ.add(s.mv ? ckey(s.fx, s.fy) : ckey(s.tx, s.ty)));
    onisRt.forEach(o => {
      if (oniT >= o.at)
        occ.add(ckey(Math.floor(o.x / TILE), Math.floor(o.y / TILE)));
    });
    pps.forEach((g, k) => {
      if (occ.has(k)) {
        on.add(g);
        ks.add(k);
      }
    });
  }
  ppOn = on;
  ppK = ks;
}
function resetSt() {
  stR = [];
  sts.forEach((v, k) => {
    const x = kx(k), y = ky(k);
    stR.push({ tx: x, ty: y, fx: x, fy: y, x: x * TILE, y: y * TILE, mv: null });
  });
  tapReq = false;
}
function stBlock(x, y) {
  return stR.some(s => (s.tx === x && s.ty === y) || (s.mv && s.fx === x && s.fy === y));
}
function stFree(x, y) {
  return inMap(x, y) && !pcol.has(ckey(x, y)) && !ocol.has(ckey(x, y)) && !jailClosed(x, y) && !sws.has(ckey(x, y)) && !goals.has(ckey(x, y)) && !stBlock(x, y);
}
function updSt() {
  if (tapReq) {
    tapReq = false;
    if (!player.moving && !slide && !stR.some(s => s.mv)) {
      const [fx, fy] = [[0, 1], [-1, 0], [1, 0], [0, -1]][player.face], sx = player.tx + fx, sy = player.ty + fy, s = stR.find(q => q.tx === sx && q.ty === sy);
      if (s && stFree(sx + fx, sy + fy)) {
        s.fx = sx;
        s.fy = sy;
        s.tx = sx + fx;
        s.ty = sy + fy;
        s.mv = { t: 0 };
        try {
          if (oneBuf.stpush)
            sfxPlay(oneBuf.stpush);
        }
        catch (e) {
        }
      }
    }
  }
  stR.forEach(s => {
    if (!s.mv)
      return;
    s.mv.t += STEP;
    const q = Math.min(1, s.mv.t / ST_MS);
    s.x = (s.fx + (s.tx - s.fx) * q) * TILE;
    s.y = (s.fy + (s.ty - s.fy) * q) * TILE;
    if (q >= 1) {
      s.x = s.tx * TILE;
      s.y = s.ty * TILE;
      s.mv = null;
      if (wps.size) {
        const nk = wpNext(ckey(s.tx, s.ty));
        if (nk !== null) {
          const nx = kx(nk), ny = ky(nk);
          if (!stBlock(nx, ny) && !(player.tx === nx && player.ty === ny)) {
            s.tx = s.fx = nx;
            s.ty = s.fy = ny;
            s.x = nx * TILE;
            s.y = ny * TILE;
            wpSound();
          }
        }
      }
    }
  });
}
function isPassable(gx, gy) {
  if (!inMap(gx, gy))
    return false;
  if (wallPass)
    return true;
  return !pcol.has(ckey(gx, gy)) && !jailClosed(gx, gy) && !sws.has(ckey(gx, gy)) && !stBlock(gx, gy);
}
function update() {
  updateCore();
  if (invincible && caught)
    caught = false;
}
function updateCore() {
  if (readyOn)
    return;
  oniT += STEP;
  if (cleared)
    caught = false;
  if (cleared || caught) {
    slide = false;
    settleChars();
    tapReq = false;
    updSt();
    updPp();
    updateDm();
    return;
  } // 死亡・ゴール後：青鬼とキャラは歩きかけの一歩を終えて静止画像で止まる。背後のギミックは動き続ける
  if (wps.size && !player.moving) {
    const ck = ckey(player.tx, player.ty);
    if (!wps.has(ck))
      wpLock = '';
    else if (wpLock !== ck) {
      const nk = wpNext(ck);
      if (nk !== null) {
        const nx = kx(nk), ny = ky(nk);
        Object.assign(player, { tx: nx, ty: ny, x: nx * TILE + HALF, y: ny * TILE + HALF, moving: false, anim: 0 });
        slide = false;
        wpLock = nk;
        wpSound();
      }
    }
  }
  if (dts.size && !player.moving && !cleared && dts.has(ckey(player.tx, player.ty))) {
    caught = true;
    startDeath();
    if (caught)
      return;
  }
  if (goals.size && !player.moving && goals.has(ckey(player.tx, player.ty))) {
    startClear();
    return;
  }
  {
    let sk = null, sg;
    // スイッチ操作：一度手を離してから押し直し、止まったまま長押しする（歩きながら押しっぱなしでは反応しない）
    // 方向キー／スワイプでスイッチの方向を押す、または画面をその場で長押し（スイッチの方を向いているとき）で反応
    const [ddx, ddy] = dir(), pressed = !!(ddx || ddy || stick);
    if (!pressed) {
      swArm = true;
      swSess = false;
    }
    else if (!swPrev) {
      swSess = swArm && !player.moving;
      swArm = false;
    }
    swPrev = pressed;
    if (player.moving || slide)
      swSess = false;
    if (sws.size && swSess && !player.moving) {
      const [fx, fy] = (ddx || ddy) ? [ddx, ddy] : [[0, 1], [-1, 0], [1, 0], [0, -1]][player.face];
      const k2 = ckey(player.tx + fx, player.ty + fy), g2 = sws.get(k2);
      if (g2) {
        sk = k2;
        sg = g2;
      }
    }
    if (sg) {
      if (swDone !== sk) {
        if (swKey !== sk) {
          swKey = sk;
          swT = 0;
        }
        swT += STEP;
        if (swT >= SW_HOLD) {
          swT = 0;
          swDone = sk;
          const was = openG.has(sg);
          if (was)
            openG.delete(sg);
          else
            openG.add(sg);
        }
      }
    }
    else {
      swKey = null;
      swT = 0;
      swDone = null;
    }
  }
  survT += STEP;
  if (survT >= gset.time * 1000) {
    survT = gset.time * 1000;
    caught = true;
    startDeath();
    if (caught)
      return;
  }
  const p = player;
  if (!p.moving) {
    const [dx, dy] = slide ? moveD : dir(); // 滑走中は入力を無視して同じ方向へ進む
    if (!dx && !dy)
      p.anim = 0;
    if (dx || dy) {
      const nf = dy > 0 ? 0 : dx < 0 ? 1 : dx > 0 ? 2 : 3;
      if (nf !== p.face)
        p.anim = 0; // 向きが変わったらアニメーションを最初から再生
      p.face = nf;
      const nx = p.tx + dx, ny = p.ty + dy;
      if (isPassable(nx, ny)) {
        p.tx = nx;
        p.ty = ny;
        p.moving = true;
        moveD = [dx, dy];
      }
      else {
        p.anim = 0;
        slide = false;
      }
    }
  }
    if (p.moving) {
    const gx = p.tx * TILE + HALF, gy = p.ty * TILE + HALF;
    const spd = pset.speed * (slows.size && slows.has(ckey(Math.floor(p.x / TILE), Math.floor(p.y / TILE))) ? .5 : 1); // 減速マスの上は50%
    const mx = Math.sign(gx - p.x) * Math.min(spd, Math.abs(gx - p.x));
    const my = Math.sign(gy - p.y) * Math.min(spd, Math.abs(gy - p.y));
    p.x += mx;
    p.y += my;
    if (!slide) p.anim += STEP;
    if (p.x === gx && p.y === gy) {
      p.moving = false;
      slide = ice.has(ckey(p.tx, p.ty)); // 氷のマスに着いたら、止まれるまで滑り続ける
      if (slide) p.anim = 0;
    }
  }
  updSt();
  updPp();
  updateOnis();
  updateDm();
}
// ==========================================================
// 青鬼画像・弾幕の設定・更新・描画
// ==========================================================

async function setOniImg(blob, name) {
  const img = await loadImageFromBlob(blob);
  oniImg = { img, blob, name };
}
function stepper(label, get, set, min, max, step, wide) {
  const w = document.createElement('div');
  w.style.cssText = wide ? 'display:flex;gap:calc(6 * var(--u));align-items:center;justify-content:space-between;width:100%' : 'display:flex;gap:calc(4 * var(--u));align-items:center';
  const sp = document.createElement('span');
  sp.textContent = label;
  sp.style.cssText = 'font:var(--fw-b) calc(13 * var(--u)) system-ui,sans-serif;color:#8af;margin-right:2px';
  const inp = document.createElement('input');
  inp.type = 'number';
  inp.inputMode = 'decimal';
  inp.min = min;
  inp.max = max;
  inp.step = step;
  inp.className = 'szNum';
  inp.style.width = 'calc(64 * var(--u))';
  inp.value = get();
  const apply = v => {
    if (!Number.isFinite(v))
      v = get();
    v = +(Math.round(Math.max(min, Math.min(max, v)) / step) * step).toFixed(4);
    set(v);
    inp.value = get();
  };
  inp.onchange = () => apply(Number(inp.value));
  inp.onkeydown = e => {
    if (e.key === 'Enter')
      inp.blur();
  };
  const mk = (t, d) => {
    const b = document.createElement('button');
    b.type = 'button';
    b.className = 'tl';
    b.textContent = t;
    b.style.cssText = 'flex:none;width:40px;padding:0;font-size:calc(20 * var(--u))';
    b.onclick = () => apply(get() + d * step);
    return b;
  };
  if (wide) {
    const g = document.createElement('div');
    g.style.cssText = 'display:flex;gap:calc(4 * var(--u));align-items:center';
    g.append(mk('−', -1), inp, mk('＋', 1));
    w.append(sp, g);
  }
  else
    w.append(sp, mk('−', -1), inp, mk('＋', 1));
  return w;
}
const dmN = (v, a, b, d) => {
  v = Number(v);
  return Number.isFinite(v) ? Math.max(a, Math.min(b, v)) : d;
};
function saveDm() {
  dbPut('dmCfg', { on: dm.on, n: dm.n, i: dm.i, s: dm.s, snd: dm.snd, u: 1, lt: dm.lt, ln: dm.ln, lc: dm.lc, li: dm.li, lf: dm.lf, ls: dm.ls }).catch(() => {
  });
}
function saveLtSnds() {
  dbPut('ltSnds', ltSnds.map(u => ({ id: u.id, name: u.name, blob: u.blob }))).catch(() => {
  });
}
function saveDmSnds() {
  dbPut('dmSnds', dmSnds.map(u => ({ id: u.id, name: u.name, blob: u.blob }))).catch(() => {
  });
}
async function loadDm() {
  try {
    const c = await dbGet('dmCfg');
    if (c) {
      dm.on = c.on === true;
      if (!(c.n === 8 && c.i === 2 && c.s === 3)) {
        dm.n = Math.round(dmN(c.n, 1, 36, 16));
        dm.i = dmN(c.i, .1, 10, 1.5);
        dm.s = c.u === 1 ? dsN(c.s) : dsOld(c.s);
      }
      if (typeof c.snd === 'string')
        dm.snd = c.snd;
      dm.lt = c.lt === true;
      dm.ln = Math.round(dmN(c.ln, 1, 36, 8));
      dm.lc = LT_COLORS.includes(c.lc) ? c.lc : '#ff0';
      dm.li = dmN(c.li, .5, 10, 1.5);
      dm.lf = c.lf !== false;
      dm.ls = typeof c.ls === 'string' ? c.ls : '';
    }
    const l = await dbGet('dmSnds');
    if (Array.isArray(l))
      for (const u of l) {
        try {
          const buf = await audioCtx().decodeAudioData(await u.blob.arrayBuffer());
          dmSnds.push({ id: u.id, name: u.name, blob: u.blob, buf });
        }
        catch (e) {
        }
      }
    const l2 = await dbGet('ltSnds');
    if (Array.isArray(l2))
      for (const u of l2) {
        try {
          const buf = await audioCtx().decodeAudioData(await u.blob.arrayBuffer());
          ltSnds.push({ id: u.id, name: u.name, blob: u.blob, buf });
        }
        catch (e) {
        }
      }
    if (!Array.isArray(l2) && dm.ls) {
      const old = dmSnds.find(q => q.id === dm.ls);
      if (old) {
        ltSnds.push({ id: old.id, name: old.name, blob: old.blob, buf: old.buf });
        saveLtSnds();
      }
    }
    if (!dmSnds.some(q => q.id === dm.snd))
      dm.snd = '';
    if (!ltSnds.some(q => q.id === dm.ls))
      dm.ls = '';
  }
  catch (e) {
    console.warn(e);
  }
}
function removeDmSnd(id) {
  const i = dmSnds.findIndex(q => q.id === id);
  if (i < 0)
    return;
  dmSnds.splice(i, 1);
  if (dm.snd === id)
    dm.snd = '';
  if (dm.ls === id)
    dm.ls = '';
  saveDmSnds();
  saveDm();
  renderEdMenu();
}
function removeLtSnd(id) {
  const i = ltSnds.findIndex(q => q.id === id);
  if (i < 0)
    return;
  ltSnds.splice(i, 1);
  if (dm.ls === id)
    dm.ls = '';
  saveLtSnds();
  saveDm();
  renderEdMenu();
}
let dmSndErr = '';
async function dmSndAdd(f, forLt) {
  const fail = t => {
    dmSndErr = t;
    renderEdMenu();
  };
  if (!AUDIO_OK(f))
    return fail('音声ファイルを選んでください。');
  if (f.size > 2e7)
    return fail('ファイルが大きすぎます（20MB以内）。');
  try {
    const ac = audioCtx();
    if (ac.state === 'suspended' && ac.resume)
      ac.resume().catch(() => {
      });
    const data = await f.arrayBuffer();
    const buf = await new Promise((res, rej) => {
      const r = ac.decodeAudioData(data.slice(0), res, rej);
      if (r && r.then)
        r.then(res, rej);
    });
    const blob = new Blob([data], { type: f.type || 'audio/wav' });
    const u = { id: 'u' + Date.now(), name: f.name.replace(/\.[^.]+$/, ''), blob, buf };
    if (forLt) {
      ltSnds.push(u);
      dm.ls = u.id;
      saveLtSnds();
    }
    else {
      dmSnds.push(u);
      dm.snd = u.id;
      saveDmSnds();
    }
    dmSndErr = '';
    saveDm();
    renderEdMenu();
    playDmSnd(u.id);
  }
  catch (err) {
    console.warn(err);
    fail('この音声は読み込めませんでした。別の形式（wav・mp3など）を試してください。');
  }
}
function playDmSnd(id) {
  if (id == null)
    id = dm.snd;
  if (!id)
    return;
  const u = dmSnds.find(q => q.id === id) || ltSnds.find(q => q.id === id);
  if (!u)
    return;
  const c = audioCtx();
  if (c.state === 'suspended')
    c.resume();
  const b = c.createBufferSource(), g = c.createGain();
  g.gain.value = .6;
  b.buffer = u.buf;
  b.connect(g);
  g.connect(c.destination);
  b.start();
}
const dmCv = {};
function dmLook() {
  if (dmCv.k)
    return dmCv.k;
  const c = document.createElement('canvas');
  c.width = c.height = 16;
  const g = c.getContext('2d');
  g.fillStyle = '#000';
  g.fillRect(0, 0, 16, 16);
  return dmCv.k = c;
}
function updateDm() {
  const pb = playerBox();
  for (let i = strikes.length - 1; i >= 0; i--) {
    const s = strikes[i];
    s.t += STEP;
    if (!s.hit && s.t >= LT_WARN)
      s.hit = true;
    if (s.t >= LT_WARN && s.t < LT_WARN + LT_HIT + (s.f ? LT_KILL : 0) && !cleared && player.x === s.tx * TILE + HALF && player.y === s.ty * TILE + HALF)
      caught = true;
    if (!s.played && s.t >= LT_WARN) {
      s.played = true;
      if (s.g.snd)
        playDmSnd(s.g.snd);
    }
    if (s.f && s.t >= LT_WARN)
      ltFireStep(s, STEP / 1000);
    if (s.t >= LT_WARN + (s.f ? LT_FIRE : LT_FLASH))
      strikes.splice(i, 1);
  }
  for (let i = bullets.length - 1; i >= 0; i--) {
    const b = bullets[i];
    b.x += b.vx;
    b.y += b.vy;
    b.t += STEP;
    if (b.t > DM_LIFE) {
      bullets.splice(i, 1);
      continue;
    }
    if (!cleared && boxHit({ l: b.x - BH / 2, r: b.x + BH / 2, t: b.y - BH / 2, b: b.y + BH / 2 }, pb))
      caught = true;
  }
  const firedSnd = new Set();
  for (const o of onisRt) {
    if (!o.db || oniT < o.at)
      continue;
    if (o.lt > 0) {
      const cyc = (o.li || 1.5) * 1000;
      o.ltT = (o.ltT === undefined ? cyc : o.ltT) + STEP;
      if (o.ltT >= cyc) {
        o.ltT = 0;
        spawnStrikes(o.lt, o.lc, o.lf !== 0, o.ls);
      }
    }
    o.dt += STEP;
    if (o.dt < o.di * 1000)
      continue;
    o.dt = 0;
    o.dv++;
    const a0 = -Math.PI / 2 + Math.PI / o.dn; // 毎回同じ向き（真上には1発も飛ばない）
    for (let k = 0; k < o.dn; k++) {
      const a = a0 + k * 2 * Math.PI / o.dn;
      bullets.push({ x: o.x, y: o.y, vx: Math.cos(a) * o.ds * TILE * STEP / 1000, vy: Math.sin(a) * o.ds * TILE * STEP / 1000, t: 0, bk: o.bk });
    }
    firedSnd.add(o.bs == null ? dm.snd : o.bs);
  }
  if (bullets.length > 4000)
    bullets.splice(0, bullets.length - 4000);
  firedSnd.forEach(id => playDmSnd(id));
  if (caught)
    startDeath();
}
// 落雷：2秒周期で、プレイヤーの半径5マス内のマスに0.5秒の間にランダムな時間差で予告（跡）を出し、1秒後に雷が落ちる
function spawnStrikes(n, color, fire, snd) {
  const px = Math.floor(player.x / TILE), py = Math.floor(player.y / TILE), c = [];
  for (let dy = -LT_R; dy <= LT_R; dy++)
    for (let dx = -LT_R; dx <= LT_R; dx++)
      if (dx * dx + dy * dy <= LT_R * LT_R && inMap(px + dx, py + dy))
        c.push([px + dx, py + dy]);
  for (let i = c.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [c[i], c[j]] = [c[j], c[i]];
  }
  const grp = { snd: snd || '', played: false };
  c.slice(0, n).forEach(([tx, ty]) => strikes.push({ tx, ty, g: grp, t: -Math.random() * LT_SPREAD, hit: false, f: !!fire, c: color || '#ff0', seed: Math.random() * 1000 }));
}
// 燃え上がる炎：雲模様のテクスチャを加算合成した粒を、中心へ寄せながら上へ昇らせる
let ltTexCv = null, ltFireBuf = null;
function ltFlameTex() {
  if (ltTexCv)
    return ltTexCv;
  const N = 64, t = document.createElement('canvas');
  t.width = t.height = N;
  const g2 = t.getContext('2d'), img = g2.createImageData(N, N), grid = Array.from({ length: 4096 }, Math.random);
  const noise = (px, py) => {
    const ix = px | 0, iy = py | 0, fx = px - ix, fy = py - iy, sx = fx * fx * (3 - 2 * fx), sy = fy * fy * (3 - 2 * fy);
    const v = (a, b) => grid[(a & 63) + (b & 63) * 64];
    const top = v(ix, iy) + (v(ix + 1, iy) - v(ix, iy)) * sx, bot = v(ix, iy + 1) + (v(ix + 1, iy + 1) - v(ix, iy + 1)) * sx;
    return top + (bot - top) * sy;
  };
  for (let j = 0; j < N; j++)
    for (let i = 0; i < N; i++) {
      let v = 0, a = .5;
      for (let o = 0, f = 5 / N; o < 5; o++, f *= 2, a /= 2)
        v += a * noise(i * f + o * 7 + (i + j) * f * .3, j * f + o * 13);
      const cloud = Math.min(1, Math.max(0, (v - .48) * 2.6 + .55));
      const rr = Math.max(0, 1 - Math.hypot(i - N / 2, j - N / 2) / (N / 2)), radial = rr * rr * (3 - 2 * rr);
      img.data.set([255, 255, 255, 255 * cloud * radial], (j * N + i) * 4);
    }
  g2.putImageData(img, 0, 0);
  return ltTexCv = t;
}
const ltEase = t => t * t * (3 - 2 * t);
const ltSizeAt = k => k < .59 ? .505 + .495 * ltEase(k / .59) : 1 - ltEase((k - .59) / .41);
function ltEmit() {
  const z = Math.random() * 2 - 1, a = Math.random() * Math.PI * 2, r = Math.sqrt(1 - z * z), rd = (lo, hi) => lo + Math.random() * (hi - lo);
  return { age: 0, life: rd(1, 1.5), size: rd(1, 1.5), rot: rd(0, Math.PI * 2), spin: rd(-Math.PI, Math.PI), g: 9.81 * rd(.3, .5), x: r * Math.cos(a) * .01, y: r * Math.sin(a) * .01, vx: r * Math.cos(a) * .3, vy: r * Math.sin(a) * .3 };
}
function ltFireStep(s, d) {
  if (!s.pts) {
    s.pts = [];
    s.stock = 0;
    s.T = 0;
  }
  const tf = s.t - LT_WARN, P = s.pts;
  d *= 1.2; // 立ち上がりを少し速く
  s.stock += d * 50 * Math.min(1, tf / 120);
  while (s.stock >= 1) {
    P.push(ltEmit());
    s.stock--;
  }
  for (let i = P.length - 1; i >= 0; i--) {
    const p = P[i];
    p.age += d;
    if (p.age >= p.life) {
      P[i] = P[P.length - 1];
      P.pop();
      continue;
    }
    s.T += d / Math.max(P.length, 1);
    p.vx += (-p.x * 2.4 + Math.sin(s.T * 40 + p.y * 3) * .25) * d;
    p.vy += p.g * d;
    p.x += p.vx * d;
    p.y += p.vy * d;
    p.rot += p.spin * d;
  }
}
function ltDrawFire(s, sp, cx, cy) {
  const P = s.pts;
  if (!P || !P.length)
    return;
  const W = Math.ceil(TILE * 3.2), H = Math.ceil(TILE * 4.3), u = TILE * .85, ox = W / 2, oy = H - TILE * .8, tex = ltFlameTex();
  if (!ltFireBuf || ltFireBuf.width !== W || ltFireBuf.height !== H) {
    ltFireBuf = document.createElement('canvas');
    ltFireBuf.width = W;
    ltFireBuf.height = H;
  }
  const bx = ltFireBuf.getContext('2d');
  bx.setTransform(1, 0, 0, 1, 0, 0);
  bx.globalCompositeOperation = 'source-over';
  bx.globalAlpha = 1;
  bx.fillStyle = '#000';
  bx.fillRect(0, 0, W, H);
  bx.globalCompositeOperation = 'lighter';
  const one = (p, scale, alpha) => {
    const sz = p.size * ltSizeAt(p.age / p.life) * u * scale;
    if (sz < 2 || alpha < .01)
      return;
    const co = Math.cos(p.rot), si = Math.sin(p.rot);
    bx.globalAlpha = alpha;
    bx.setTransform(.9 * co, si, -.9 * si, co, ox + p.x * u, oy - p.y * u);
    bx.drawImage(tex, -sz / 2, -sz / 2, sz, sz);
  };
  for (const p of P)
    one(p, 1, 1 - p.age / p.life); // まず白黒で形を描く
  bx.setTransform(1, 0, 0, 1, 0, 0);
  bx.globalAlpha = 1;
  const v = sp.body, m = Math.max(v[0], v[1], v[2], 1), tint = w => 'rgb(' + v.map(e => Math.round(e / m * 255 * (1 - w) + 255 * w)).join(',') + ')';
  const gr = bx.createLinearGradient(0, oy, 0, oy - u * 2.5);
  gr.addColorStop(0, tint(.3));
  gr.addColorStop(.5, tint(0));
  gr.addColorStop(1, tint(0));
  bx.globalCompositeOperation = 'multiply';
  bx.fillStyle = gr;
  bx.fillRect(0, 0, W, H); // 色を付ける
  bx.globalCompositeOperation = 'lighter';
  for (const p of P) {
    const k = p.age / p.life;
    if (k < .8)
      one(p, .8, .6 * (1 - k / .8)); // 白い芯
  }
  ctx.globalAlpha = 1; // 消えるときはアニメーションなしで、すぐ消える
  ctx.drawImage(ltFireBuf, Math.round(cx - ox), Math.round(cy + TILE * .5 - TILE * .4 - oy)); // 炎の根元を0.4マス上げる
}
function ltRnd(seed, n) {
  const x = Math.sin(seed * 12.9898 + n * 78.233) * 43758.5453;
  return x - Math.floor(x);
}
function ltRgba2(v, a) {
  return 'rgba(' + v[0] + ',' + v[1] + ',' + v[2] + ',' + a + ')';
}
function ltRgba(c, a) {
  const h = c.length === 4 ? c[1] + c[1] + c[2] + c[2] + c[3] + c[3] : c.slice(1);
  return 'rgba(' + parseInt(h.slice(0, 2), 16) + ',' + parseInt(h.slice(2, 4), 16) + ',' + parseInt(h.slice(4, 6), 16) + ',' + a + ')';
}
function ltPill(cx, cy, w, h) {
  const r = h / 2;
  ctx.beginPath();
  ctx.moveTo(cx - w / 2 + r, cy - r);
  ctx.lineTo(cx + w / 2 - r, cy - r);
  ctx.arc(cx + w / 2 - r, cy, r, -Math.PI / 2, Math.PI / 2);
  ctx.lineTo(cx - w / 2 + r, cy + r);
  ctx.arc(cx - w / 2 + r, cy, r, Math.PI / 2, Math.PI * 1.5);
  ctx.closePath();
}
const ltCache = {};
function ltRgb(c) {
  const h = c.length === 4 ? c[1] + c[1] + c[2] + c[2] + c[3] + c[3] : c.slice(1);
  return [parseInt(h.slice(0, 2), 16), parseInt(h.slice(2, 4), 16), parseInt(h.slice(4, 6), 16)];
}
function ltMix(c, t, k) {
  return ltRgb(c).map(v => Math.round(v + (t - v) * k));
}
// 炎と爆煙の画像を色ごとに1回だけ作って使い回す（毎フレームの描画を軽くする）
function ltSprites(c) {
  const key = c + TILE;
  if (ltCache[key])
    return ltCache[key];
  const mk = (w, h) => {
    const cv = document.createElement('canvas');
    cv.width = Math.ceil(w);
    cv.height = Math.ceil(h);
    return cv;
  };
  const P = 64, pc = document.createElement('canvas');
  pc.width = P;
  pc.height = P;
  const px2 = pc.getContext('2d'), pg = px2.createRadialGradient(P / 2, P / 2, 0, P / 2, P / 2, P / 2);
  pg.addColorStop(0, 'rgba(255,255,255,1)');
  pg.addColorStop(.45, 'rgba(255,255,255,.55)');
  pg.addColorStop(.75, ltRgba(c, .35));
  pg.addColorStop(1, 'rgba(0,0,0,0)');
  px2.fillStyle = pg;
  px2.fillRect(0, 0, P, P);
  const sc = document.createElement('canvas');
  sc.width = sc.height = 64;
  const sx2 = sc.getContext('2d'), sg = sx2.createRadialGradient(32, 32, 0, 32, 32, 32), sb = ltMix(c, 255, .08);
  sg.addColorStop(0, ltRgba2(sb, .95));
  sg.addColorStop(.45, ltRgba2(sb, .55));
  sg.addColorStop(1, ltRgba2(sb, 0));
  sx2.fillStyle = sg;
  sx2.fillRect(0, 0, 64, 64);
  // 炎：白→黄→オレンジとなめらかに変わる色を、上ほど透明にして1枚の絵にする（最初に1回だけ作る）
  const FW = Math.ceil(TILE * .9), FH = Math.ceil(TILE * 2.45), fcv = document.createElement('canvas');
  fcv.width = FW;
  fcv.height = FH;
  const fx = fcv.getContext('2d'), fhh = TILE * 2.4, fym = -TILE * .5, fhw = TILE * .4, yel = ltMix(c, 255, LT_TINT), ora = ltRgb(c);
  fx.translate(FW / 2, FH - TILE * .02);
  fx.beginPath();
  fx.moveTo(-fhw, fym);
  fx.bezierCurveTo(-fhw, fym - TILE * .9, -fhw * .45, fym - TILE * 1.35, 0, -fhh);
  fx.bezierCurveTo(fhw * .45, fym - TILE * 1.35, fhw, fym - TILE * .9, fhw, fym);
  fx.ellipse(0, fym, fhw, TILE * .5, 0, 0, Math.PI);
  fx.closePath();
  fx.save();
  fx.clip();
  fx.save();
  fx.translate(0, -TILE * .65);
  fx.scale(1, 2);
  const rg = fx.createRadialGradient(0, 0, 0, 0, 0, TILE * .44);
  rg.addColorStop(0, 'rgb(255,255,255)');
  rg.addColorStop(.5, 'rgb(255,255,255)');
  rg.addColorStop(.78, ltRgba2(yel, 1));
  rg.addColorStop(1, ltRgba2(ora, 1));
  fx.fillStyle = rg;
  fx.fillRect(-TILE, -TILE, TILE * 2, TILE * 2);
  fx.restore();
  fx.restore();
  fx.setTransform(1, 0, 0, 1, 0, 0);
  fx.globalCompositeOperation = 'destination-in';
  const fa = fx.createLinearGradient(0, FH, 0, FH - fhh);
  fa.addColorStop(0, 'rgba(0,0,0,1)');
  fa.addColorStop(.45, 'rgba(0,0,0,.92)');
  fa.addColorStop(1, 'rgba(0,0,0,0)');
  fx.fillStyle = fa;
  fx.fillRect(0, 0, FW, FH);
  const bm = document.createElement('canvas');
  bm.width = 32;
  bm.height = 128;
  const bx2 = bm.getContext('2d'), bgr = bx2.createLinearGradient(0, 0, 32, 0), bl = ltMix(c, 255, LT_TINT);
  bgr.addColorStop(0, ltRgba2(bl, 0));
  bgr.addColorStop(.3, ltRgba2(bl, .7));
  bgr.addColorStop(.5, 'rgba(255,255,255,.95)');
  bgr.addColorStop(.7, ltRgba2(bl, .7));
  bgr.addColorStop(1, ltRgba2(bl, 0));
  bx2.fillStyle = bgr;
  bx2.fillRect(0, 0, 32, 128);
  bx2.globalCompositeOperation = 'destination-in';
  const bvg = bx2.createLinearGradient(0, 0, 0, 128);
  bvg.addColorStop(0, 'rgba(0,0,0,.05)');
  bvg.addColorStop(.7, 'rgba(0,0,0,.7)');
  bvg.addColorStop(1, 'rgba(0,0,0,1)');
  bx2.fillStyle = bvg;
  bx2.fillRect(0, 0, 32, 128);
  const lt = ltMix(c, 255, LT_TINT);
  // 落雷の印：中心が白く、外側へ色がなめらかに薄れる1枚のグラデーション
  const mkS = document.createElement('canvas');
  mkS.width = 64;
  mkS.height = 32;
  const mx = mkS.getContext('2d');
  mx.translate(32, 16);
  mx.scale(1, .5);
  const mg = mx.createRadialGradient(0, 0, 0, 0, 0, 32);
  mg.addColorStop(0, 'rgba(255,255,255,1)');
  mg.addColorStop(.28, 'rgba(255,255,255,.85)');
  mg.addColorStop(.5, ltRgba2(lt, .85));
  mg.addColorStop(.75, ltRgba(c, .6));
  mg.addColorStop(1, ltRgba(c, 0));
  mx.fillStyle = mg;
  mx.fillRect(-32, -32, 64, 64);
  // 落ちてくる雷：中心が白く、外側へなめらかに薄れる横方向のグラデーション
  const bt = document.createElement('canvas');
  bt.width = 32;
  bt.height = 4;
  const btx = bt.getContext('2d'), btg = btx.createLinearGradient(0, 0, 32, 0);
  btg.addColorStop(0, ltRgba(c, 0));
  btg.addColorStop(.2, ltRgba(c, .35));
  btg.addColorStop(.38, ltRgba2(lt, .75));
  btg.addColorStop(.5, 'rgba(255,255,255,1)');
  btg.addColorStop(.62, ltRgba2(lt, .75));
  btg.addColorStop(.8, ltRgba(c, .35));
  btg.addColorStop(1, ltRgba(c, 0));
  btx.fillStyle = btg;
  btx.fillRect(0, 0, 32, 4);
  return ltCache[key] = { pc, bm, mk: mkS, bt, fl: fcv, FW, FH, sm: sc, ring: ltRgba2(ltMix(c, 255, LT_TINT), 1), body: ltRgb(c), lite: 'rgb(' + lt[0] + ',' + lt[1] + ',' + lt[2] + ')' };
}
function drawStrikes(camX, camY, marks) {
  if (!strikes.length)
    return;
  ctx.save();
  ctx.globalCompositeOperation = 'lighter';
  for (const s of strikes) {
    if (s.t < 0)
      continue;
    const cx = s.tx * TILE + HALF, cy = s.ty * TILE + HALF, fy = cy + 6, sp = ltSprites(s.c);
    if (marks !== s.t < LT_WARN)
      continue;
    ctx.globalCompositeOperation = s.c === '#000' ? 'source-over' : 'lighter';
    if (s.t < LT_WARN) {
      // 予告の印：不透明（加算合成にしない）
      ctx.globalAlpha = 1;
      ctx.globalCompositeOperation = 'source-over';
      {
        const mw = TILE * .4, mh = TILE * .2, mr = mh / 2, mx0 = cx - mw / 2, my0 = fy - mh / 2;
        ctx.fillStyle = s.c;
        ctx.beginPath();
        ctx.moveTo(mx0 + mr, my0);
        ctx.lineTo(mx0 + mw - mr, my0);
        ctx.arc(mx0 + mw - mr, my0 + mr, mr, -Math.PI / 2, Math.PI / 2);
        ctx.lineTo(mx0 + mr, my0 + mh);
        ctx.arc(mx0 + mr, my0 + mr, mr, Math.PI / 2, Math.PI * 1.5);
        ctx.closePath();
        ctx.fill();
      }
    }
    else {
      const p = (s.t - LT_WARN) / LT_FLASH;
      if (p < 1) {
        const fanP = Math.min(1, (s.t - LT_WARN) / LT_FAN), ease = 1 - Math.pow(1 - fanP, 3), top = camY - TILE;
        // 落ちてくる雷：まっすぐ一気に落ちる、やわらかい光（外側ほど薄く、中心は白）
        const head = top + (fy - top) * Math.min(1, p / .18), colA = Math.max(0, 1 - p * 1.6);
        if (colA > 0 && head > top) {
          ctx.globalAlpha = colA;
          ctx.drawImage(sp.bt, cx - TILE * .45, top, TILE * .9, head - top);
        }
        // 着弾後も残る、やわらかい光の柱（だんだん細く薄く）
        const bwid = TILE * (1.0 - .55 * p);
        ctx.globalAlpha = Math.max(0, 1 - p * 1.1) * .8;
        ctx.drawImage(sp.bm, cx - bwid / 2, top, bwid, fy - top);
        // 着弾の白い閃光
        const fw2 = TILE * (1.4 + 1.2 * ease);
        ctx.globalAlpha = Math.max(0, 1 - fanP);
        ctx.drawImage(sp.pc, cx - fw2 / 2, fy - fw2 * .4, fw2, fw2 * .8);
        // 着弾点から放射状に弾ける、細くギザギザした電気のすじ（約0.07秒ごとに形が変わる）
        const fr2 = Math.floor(s.t / 70), fa = Math.max(0, 1 - fanP);
        ctx.globalAlpha = fa * .2;
        for (let q = 0; q < 5 && fanP < 1; q++) {
          const hx = cx + (ltRnd(s.seed, q + 120) - .5) * TILE * 2.4 * ease, hy = fy - TILE * (.3 + ltRnd(s.seed, q + 130) * 1.4) * ease, hr = TILE * (.8 + ltRnd(s.seed, q + 140) * .8) * ease;
          ctx.drawImage(sp.pc, hx - hr, hy - hr * .8, hr * 2, hr * 1.6);
        }
        ctx.lineCap = 'round';
        ctx.lineJoin = 'round';
        for (let ps = 0; ps < 2 && fanP < 1; ps++) {
          ctx.beginPath();
          for (let q = 0; q < 26; q++) {
            const ang = -Math.PI * (.03 + .94 * ltRnd(s.seed + fr2, q)), len = TILE * (.7 + ltRnd(s.seed + fr2, q + 30) * 1.9) * ease;
            const ux = Math.cos(ang), uy = Math.sin(ang);
            let x2 = cx + (ltRnd(s.seed + fr2, q + 10) - .5) * TILE * .3, y2 = fy;
            ctx.moveTo(x2, y2);
            for (let j = 1; j <= 5; j++) {
              const jt = (ltRnd(s.seed + fr2, q * 9 + j) - .5) * TILE * .3;
              x2 += ux * len / 5 - uy * jt;
              y2 += uy * len / 5 + ux * jt;
              ctx.lineTo(x2, y2);
            }
          }
          ctx.lineWidth = ps ? 1.3 : 4;
          ctx.strokeStyle = ps ? '#fff' : sp.lite;
          ctx.globalAlpha = fa * (ps ? 1 : .35);
          ctx.stroke();
        }
        // 地面を走る衝撃と火花
        ctx.globalAlpha = Math.max(0, 1 - fanP) * .9;
        ctx.fillStyle = '#fff';
        ctx.beginPath();
        if (fanP < 1)
          ctx.ellipse(cx, fy, TILE * 2.2 * ease, TILE * .05, 0, 0, Math.PI * 2);
        ctx.fill();
        const spP = Math.min(1, (s.t - LT_WARN) / 400), spE = 1 - Math.pow(1 - spP, 3); // 火花は少し長く（0.4秒）
        ctx.globalAlpha = (1 - spP) * .9;
        ctx.strokeStyle = '#fff';
        ctx.lineWidth = 2;
        ctx.beginPath();
        for (let q = 0; q < 8 && spP < 1; q++) {
          const a = -Math.PI * (-.05 + 1.1 * ltRnd(s.seed, q + 70)), r0 = TILE * (.8 + ltRnd(s.seed, q + 90) * 1.8) * spE, l = TILE * (.15 + ltRnd(s.seed, q + 100) * .2);
          const sx = cx + Math.cos(a) * r0, sy = fy + Math.sin(a) * r0;
          ctx.moveTo(sx, sy);
          ctx.lineTo(sx + Math.cos(a) * l, sy + Math.sin(a) * l);
        }
        ctx.stroke();
      }
    }
    if (s.f && s.t >= LT_WARN && s.t < LT_WARN + LT_FIRE) {
      // 残る炎（幅0.8マス・高さ2.4マス）：1秒かけて大きくなる。炎の絵は色ごとに1回だけ作って貼る
      if (s.c !== '#000')
        ltDrawFire(s, sp, cx, cy);
      else {
        const tf = s.t - LT_WARN, inten = Math.min(1, tf / 150);
        const gk = Math.max(.04, 1 - Math.pow(1 - Math.min(1, tf / 1000), 2));
        ctx.globalCompositeOperation = 'source-over';
        ctx.globalAlpha = inten;
        ctx.save();
        ctx.translate(cx, cy + TILE * .5 + TILE * .02);
        ctx.scale(gk, gk);
        ctx.drawImage(sp.fl, -sp.FW / 2, -(sp.FH - TILE * .02));
        ctx.restore();
      }
    }
  }
  ctx.restore();
}
function bulletSkinOf(k) {
  if (k == null)
    return dmSk;
  if (k === '')
    return null;
  for (const q of skins)
    if (q.cat === 'bullet' && q.id === k)
      return q;
  return null;
}
function drawBullets(camX, camY) {
  if (!bullets.length)
    return;
  const w = TILE * .48, h = TILE * .48;
  ctx.imageSmoothingEnabled = false;
  for (const b of bullets) {
    if (b.x < camX - w || b.x > camX + cv.width + w || b.y < camY - h || b.y > camY + cv.height + h)
      continue;
    const bs = bulletSkinOf(b.bk), im = bs ? bs.img : dmLook();
    ctx.drawImage(im, Math.round(b.x - w / 2), Math.round(b.y - h / 2), w, h);
  }
}
// ==========================================================
// 青鬼設定UI（速度・サウンド・パラメータ）
// ==========================================================

function saveOniCfg() {
  dbPut('oniCfg', { s: oniSpeed, m: oniMode, a: oniAxis, w: oniWall, dh: oniDash, at: oniAt, lo: oniLoop, ls: oniLoopSec }).catch(() => {
  });
}
let sndEditId = '';
const AUDIO_OK = f => !(f.type && !/^audio\//.test(f.type) && !/\.(wav|mp3|m4a|aac|ogg|oga|opus|flac|webm|mp4)$/i.test(f.name));
function reorderBy(list, ids) {
  const m = new Map(list.map(u => [u.id, u]));
  list.splice(0, list.length, ...ids.map(i => m.get(i)).filter(Boolean));
}
function attachReorder(row, h, box, done) {
  let timer = 0, drag = false, sx = 0, sy = 0, pid = -1;
  const rows = () => [...box.children].filter(x => x.dataset && x.dataset.sid);
  h.style.userSelect = 'none';
  h.style.webkitUserSelect = 'none';
  h.style.webkitTouchCallout = 'none';
  h.addEventListener('pointerdown', e => {
    if (e.pointerType === 'mouse' && e.button !== 0)
      return;
    sx = e.clientX;
    sy = e.clientY;
    pid = e.pointerId;
    drag = false;
    clearTimeout(timer);
    timer = setTimeout(() => {
      timer = 0;
      drag = true;
      row.style.outline = '2px solid #8af';
      row.style.background = 'rgba(127,156,245,.25)';
      row.style.position = 'relative';
      row.style.zIndex = '2';
      row.style.boxShadow = '0 calc(4 * var(--u)) calc(14 * var(--u)) rgba(0,0,0,.6)';
      try {
        h.setPointerCapture(pid);
      }
      catch (_) {
      }
      try {
        if (navigator.vibrate)
          navigator.vibrate(15);
      }
      catch (_) {
      }
    }, 200);
  });
  h.addEventListener('pointermove', e => {
    if (!drag) {
      if (timer && Math.hypot(e.clientX - sx, e.clientY - sy) > 10) {
        clearTimeout(timer);
        timer = 0;
      }
      return;
    }
    e.preventDefault();
    const rs = rows(), mine = rs.indexOf(row);
    const fy = e.clientY - box.getBoundingClientRect().top + box.offsetTop;
    const flip = mut => {
      const tops = new Map(rs.map(x => [x, x.getBoundingClientRect().top]));
      mut();
      rs.forEach(x => {
        if (x === row)
          return;
        const d = tops.get(x) - x.getBoundingClientRect().top;
        if (d) {
          x.style.transition = 'none';
          x.style.transform = 'translateY(' + d + 'px)';
          x.getBoundingClientRect();
          x.style.transition = 'transform .2s ease';
          x.style.transform = '';
        }
      });
    };
    for (let i = 0; i < rs.length; i++) {
      const r = rs[i];
      if (r === row)
        continue;
      const mid = r.offsetTop + r.offsetHeight / 2;
      if (i < mine && fy < mid) {
        flip(() => box.insertBefore(row, r));
        break;
      }
      if (i > mine && fy > mid) {
        flip(() => box.insertBefore(row, r.nextSibling));
        break;
      }
    }
  });
  const end = () => {
    clearTimeout(timer);
    timer = 0;
    if (!drag)
      return;
    drag = false;
    row.style.outline = '';
    row.style.background = '';
    row.style.zIndex = '';
    row.style.boxShadow = '';
    h._sup = true;
    setTimeout(() => {
      h._sup = false;
    }, 400);
    done(rows().map(x => x.dataset.sid));
  };
  h.addEventListener('pointerup', end);
  h.addEventListener('pointercancel', end);
  h.addEventListener('touchmove', e => {
    if (drag && e.cancelable)
      e.preventDefault();
  }, { passive: false });
  h.addEventListener('contextmenu', e => e.preventDefault());
}
function sndRows(c) {
  const box = document.createElement('div');
  box.style.cssText = 'display:flex;flex-direction:column;gap:calc(6 * var(--u));width:100%';
  const tl = (t, on, fn, w) => {
    const b = document.createElement('button');
    b.type = 'button';
    b.className = 'tl' + (on ? ' on' : '');
    b.textContent = t;
    b.onclick = fn;
    if (w)
      b.style.cssText = 'flex:none;width:' + w + 'px;padding:0';
    return b;
  };
  c.list.forEach(u => {
    const r = document.createElement('div');
    r.dataset.sid = u.id;
    r.style.cssText = 'display:flex;gap:calc(6 * var(--u));align-items:stretch';
    if (sndEditId === u.id) {
      const inp = document.createElement('input');
      inp.type = 'text';
      inp.maxLength = 30;
      inp.value = u.name;
      inp.autocomplete = 'off';
      inp.style.cssText = 'flex:1 1 auto;min-width:0;height:calc(44 * var(--u));box-sizing:border-box;background:#000;color:#fff;border:2px solid #8af;font:var(--fw-b) calc(14 * var(--u)) system-ui,sans-serif;padding:0 calc(8 * var(--u))';
      const ok = () => {
        const n = inp.value.trim();
        if (n)
          c.rename(u, n);
        sndEditId = '';
        c.rerender();
      };
      inp.onkeydown = e => {
        if (e.key === 'Enter')
          ok();
      };
      r.appendChild(inp);
      r.appendChild(tl('決定', false, ok, 52));
      r.appendChild(tl('取消', false, () => {
        sndEditId = '';
        c.rerender();
      }, 52));
      box.appendChild(r);
      setTimeout(() => {
        try {
          inp.focus();
          inp.select();
        }
        catch (e) {
        }
      }, 0);
      return;
    }
    const sel = tl(u.name, c.sel() === u.id, () => {
      if (sel._sup)
        return;
      c.pick(u);
    });
    sel.style.cssText = 'flex:1 1 auto;min-width:0;text-align:left;padding:0 calc(10 * var(--u));overflow:hidden;text-overflow:ellipsis;white-space:nowrap';
    const nm = tl('名前', false, () => {
      sndEditId = u.id;
      c.rerender();
    }, 48);
    const del = tl('削除', false, null, 48);
    del.classList.add('dl');
    del.onclick = async () => {
      if (!(await confirmDel()))
        return;
      c.remove(u);
    };
    r.append(sel, nm, del);
    box.appendChild(r);
    attachReorder(r, sel, box, ids => c.reorder(ids));
  });
  const lb = document.createElement('label');
  lb.className = 'tl';
  lb.style.cssText += 'display:flex;align-items:center;justify-content:center;position:relative';
  lb.innerHTML = (c.addLabel || '＋ 音を追加') + '<input type="file" accept="' + (c.accept || 'audio/*,.wav,.mp3,.m4a,.aac,.ogg,.flac') + '" style="position:absolute;width:1px;height:1px;opacity:0;pointer-events:none">';
  lb.querySelector('input').onchange = e => {
    const f = e.target.files[0];
    e.target.value = '';
    if (f)
      c.add(f);
  };
  box.appendChild(lb);
  const er = c.err && c.err();
  if (er) {
    const d = document.createElement('div');
    d.style.cssText = 'font:calc(13 * var(--u))/1.5 system-ui,sans-serif;color:#f00';
    d.textContent = er;
    box.appendChild(d);
  }
  return box;
}
function oniParams(wide) {
  const d = document.createElement('div');
  d.style.cssText = wide ? 'display:flex;flex-direction:column;gap:calc(8 * var(--u));width:100%' : 'flex:1 0 100%;display:flex;flex-wrap:wrap;gap:calc(10 * var(--u))';
  const re = () => {
    renderEd();
    renderEdMenu();
  };
  const tg = (label, on, fn) => {
    const b = document.createElement('button');
    b.className = 'tl' + (on ? ' on' : '');
    b.textContent = label;
    b.onclick = fn;
    return b;
  };
  const row = () => {
    const r = document.createElement('div');
    r.style.cssText = 'display:flex;gap:calc(6 * var(--u));' + (wide ? 'width:100%' : 'flex:1 0 100%');
    return r;
  };
  const rowOf = (a, b) => {
    const r = document.createElement('div');
    r.style.cssText = 'display:flex;gap:calc(6 * var(--u))';
    a.style.cssText = 'flex:1 1 auto;text-align:left;padding:0 calc(12 * var(--u))';
    b.style.cssText = 'flex:none;width:52px;padding:0';
    r.append(a, b);
    return r;
  };
  {
    const b = tg('＋画像を追加' + (oniSk ? '（使用中：' + oniSk.name + '）' : ''), !!oniSk, () => openList('oni'));
    d.appendChild(oniSk ? rowOf(b, tg('外す', false, () => {
      delOniImg();
      re();
    })) : b);
  }
  const mr = row();
  mr.appendChild(tg('追尾', oniMode === 0, () => {
    oniMode = 0;
    if (colMode === 'pat')
      colMode = '';
    saveOniCfg();
    re();
  }));
  mr.appendChild(tg('巡回', oniMode === 1, () => {
    oniMode = 1;
    saveOniCfg();
    re();
  }));
  d.appendChild(mr);
  if (oniMode === 1)
    d.appendChild(tg('矢印を編集', colMode === 'pat', () => {
      colMode = 'pat';
      ctool = 1;
      sysMode = '';
      msg2('');
      renderEd();
      setEdMenu(false);
    }));
  d.appendChild(tg('加速：' + (oniDash ? 'オン' : 'オフ'), oniDash === 1, () => {
    oniDash = oniDash ? 0 : 1;
    saveOniCfg();
    re();
  }));
  d.appendChild(tg('壁貫通：' + (oniWall ? 'オン' : 'オフ'), oniWall === 1, () => {
    oniWall = oniWall ? 0 : 1;
    saveOniCfg();
    re();
  }));
  d.appendChild(stepper('速さ', () => oniSpeed, v => {
    oniSpeed = v;
    saveOniCfg();
  }, ONI_SMIN, ONI_SMAX, .5, wide));
  d.appendChild(stepper('出現（開始から何秒後）', () => oniAt, v => {
    oniAt = v;
    saveOniCfg();
  }, 0, 999, 1, wide));
  {
    const lr = row();
    lr.appendChild(tg('1回きり', !oniLoop, () => {
      oniLoop = 0;
      saveOniCfg();
      re();
    }));
    lr.appendChild(tg('ループ', oniLoop === 1, () => {
      oniLoop = 1;
      saveOniCfg();
      re();
    }));
    d.appendChild(lr);
    if (oniLoop)
      d.appendChild(stepper('ループ間隔（何秒ごと）', () => oniLoopSec, v => {
        oniLoopSec = v;
        saveOniCfg();
      }, 1, 999, 1, wide));
  }
  d.appendChild(tg('弾幕：' + (dm.on ? 'オン' : 'オフ'), dm.on, () => {
    dm.on = !dm.on;
    saveDm();
    re();
  }));
  if (dm.on) {
    {
      const b = tg('＋画像を追加' + (dmSk ? '（使用中：' + dmSk.name + '）' : ''), !!dmSk, () => openList('bullet'));
      d.appendChild(dmSk ? rowOf(b, tg('外す', false, () => {
        dmSk = null;
        saveState();
        re();
      })) : b);
    }
    const sd = document.createElement('div');
    sd.style.cssText = 'flex:1 0 100%;display:flex;flex-direction:column;gap:calc(6 * var(--u));width:100%';
    sd.appendChild(sndRows({ list: dmSnds, sel: () => dm.snd,
      pick: u => {
        dm.snd = dm.snd === u.id ? '' : u.id;
        saveDm();
        if (dm.snd)
          playDmSnd(dm.snd);
        re();
      },
      rename: (u, n) => {
        u.name = n;
        saveDmSnds();
      },
      remove: u => removeDmSnd(u.id),
      reorder: ids => {
        reorderBy(dmSnds, ids);
        saveDmSnds();
      },
      add: f => dmSndAdd(f), err: () => dmSndErr, rerender: re }));
    d.appendChild(sd);
    d.appendChild(stepper('弾幕の量', () => dm.n, v => {
      dm.n = v;
      saveDm();
    }, 1, 36, 1, wide));
    d.appendChild(stepper('弾幕の間隔', () => dm.i, v => {
      dm.i = v;
      saveDm();
    }, .1, 10, .1, wide));
    d.appendChild(stepper('弾幕の速さ', () => dm.s, v => {
      dm.s = v;
      saveDm();
    }, .5, 30, .5, wide));
    d.appendChild(tg('落雷：' + (dm.lt ? 'オン' : 'オフ'), dm.lt, () => {
      dm.lt = !dm.lt;
      saveDm();
      re();
    }));
    if (dm.lt) {
      d.appendChild(stepper('落雷の数', () => dm.ln, v => {
        dm.ln = Math.round(v);
        saveDm();
      }, 1, 36, 1, wide));
      d.appendChild(tg('炎が残る：' + (dm.lf ? 'オン' : 'オフ'), dm.lf, () => {
        dm.lf = !dm.lf;
        saveDm();
        re();
      }));
      const lh = document.createElement('div');
      lh.className = 'mh';
      lh.style.cssText = 'flex:1 0 100%;width:100%';
      lh.textContent = '落雷のサウンド';
      d.appendChild(lh);
      const ls2 = document.createElement('div');
      ls2.style.cssText = 'flex:1 0 100%;display:flex;flex-direction:column;gap:calc(6 * var(--u));width:100%';
      ls2.appendChild(sndRows({ list: ltSnds, sel: () => dm.ls,
        pick: u => {
          dm.ls = dm.ls === u.id ? '' : u.id;
          saveDm();
          if (dm.ls)
            playDmSnd(dm.ls);
          re();
        },
        rename: (u, n) => {
          u.name = n;
          saveLtSnds();
        },
        remove: u => removeLtSnd(u.id),
        reorder: ids => {
          reorderBy(ltSnds, ids);
          saveLtSnds();
        },
        add: f => dmSndAdd(f, true), err: () => dmSndErr, rerender: re }));
      d.appendChild(ls2);
      d.appendChild(stepper('落雷の間隔', () => dm.li, v => {
        dm.li = v;
        saveDm();
      }, .5, 10, .5, wide));
      const cl = document.createElement('div');
      cl.style.cssText = 'flex:1 0 100%;display:flex;flex-wrap:wrap;gap:calc(10 * var(--u));width:100%';
      LT_COLORS.forEach(c => {
        const b = document.createElement('button');
        b.type = 'button';
        b.className = 'tl ltc' + (dm.lc === c ? ' sel' : '');
        b.setAttribute('aria-label', c);
        b.style.cssText = 'flex:none;width:calc(54 * var(--u))!important;height:calc(54 * var(--u))!important;padding:0;background:' + c + ';border-color:' + (dm.lc === c ? '#8af' : '#fff');
        b.onclick = () => {
          dm.lc = c;
          saveDm();
          re();
        };
        cl.appendChild(b);
      });
      d.appendChild(cl);
    }
  }
  d.appendChild(tg('追加', colMode === 'ostart', () => {
    colMode = 'ostart';
    ctool = START;
    sysMode = '';
    msg2('');
    renderEd();
    setEdMenu(false);
  }));
  return d;
}
function oniSysMenu() {
  const d = document.createElement('div');
  d.style.cssText = 'display:flex;flex-direction:column;gap:calc(20 * var(--u));width:100%';
  const re = () => {
    renderEd();
    renderEdMenu();
  };
  const tg = (label, on, fn) => {
    const b = document.createElement('button');
    b.className = 'tl' + (on ? ' on' : '');
    b.textContent = label;
    b.onclick = fn;
    return b;
  };
  const row = () => {
    const r = document.createElement('div');
    r.style.cssText = 'display:flex;gap:calc(8 * var(--u));width:100%';
    return r;
  };
  const rowOf = (a, b) => {
    const r = document.createElement('div');
    r.style.cssText = 'display:flex;gap:calc(8 * var(--u))';
    a.style.cssText = 'flex:1 1 auto;text-align:left;padding:0 calc(12 * var(--u))';
    b.style.cssText = 'flex:none;width:52px;padding:0';
    r.append(a, b);
    return r;
  };
  const imgBtn = (nm, on, fn) => {
    const b = tg('', on, fn);
    const sp = document.createElement('span');
    sp.style.cssText = 'display:block;max-width:100%;line-height:1.15';
    sp.appendChild(document.createTextNode('＋画像を追加'));
    if (nm) {
      const sm = document.createElement('span');
      sm.textContent = '（使用中：' + nm + '）';
      sm.style.cssText = 'display:block;font-size:calc(13 * var(--u));overflow:hidden;text-overflow:ellipsis;white-space:nowrap';
      sp.appendChild(sm);
    }
    b.appendChild(sp);
    return b;
  };
  const hd = t => {
    const h = document.createElement('div');
    h.className = 'mh';
    h.textContent = t;
    return h;
  };
  const stp = (label, get, set, min, max, step) => {
    const w = stepper(label, get, set, min, max, step, true);
    w.firstChild.style.cssText = 'font:var(--fw-b) calc(18 * var(--u)) system-ui,sans-serif;color:#8af';
    return w;
  };
  const go = (mode, tool) => () => {
    colMode = mode;
    ctool = tool;
    sysMode = '';
    msg2('');
    renderEd();
    setEdMenu(false);
  };
  d.appendChild(tg('スポーン位置を編集', colMode === 'ostart', go('ostart', START)));
  d.appendChild(tg('当たり判定を編集', colMode === 'oni', go('oni', 1)));
  d.appendChild(tg('青鬼が消えるマスを編集', colMode === 'vn', go('vn', GOAL)));
  d.appendChild(hd('青鬼の画像'));
  {
    const b = imgBtn(oniSk && oniSk.name, !!oniSk, () => openList('oni'));
    d.appendChild(oniSk ? rowOf(b, tg('外す', false, () => {
      delOniImg();
      re();
    })) : b);
  }
  d.appendChild(stp('速さ', () => oniSpeed, v => {
    oniSpeed = v;
    saveOniCfg();
  }, ONI_SMIN, ONI_SMAX, .5));
  d.appendChild(stp('出現時間', () => oniAt, v => {
    oniAt = v;
    saveOniCfg();
  }, 0, 999, 1));
  {
    const lr = row();
    const b1 = tg('一体出現', !oniLoop, () => {
      oniLoop = 0;
      saveOniCfg();
      re();
    });
    const b2 = tg('無限出現', oniLoop === 1, () => {
      oniLoop = 1;
      saveOniCfg();
      re();
    });
    b1.style.cssText = b2.style.cssText = 'flex:1 1 0;min-width:0';
    lr.append(b1, b2);
    d.appendChild(lr);
    if (oniLoop)
      d.appendChild(stp('ループ時間', () => oniLoopSec, v => {
        oniLoopSec = v;
        saveOniCfg();
      }, 1, 999, 1));
  }
  {
    const mr = row();
    mr.appendChild(tg('追尾', oniMode === 0, () => {
      oniMode = 0;
      if (colMode === 'pat')
        colMode = '';
      saveOniCfg();
      re();
    }));
    mr.appendChild(tg('巡回', oniMode === 1, () => {
      oniMode = 1;
      saveOniCfg();
      re();
    }));
    [...mr.children].forEach(x => x.style.cssText = 'flex:1 1 0;min-width:0');
    d.appendChild(mr);
    if (oniMode === 1)
      d.appendChild(tg('矢印を編集', colMode === 'pat', go('pat', 1)));
  }
  d.appendChild(tg('加速：' + (oniDash ? 'オン' : 'オフ'), oniDash === 1, () => {
    oniDash = oniDash ? 0 : 1;
    saveOniCfg();
    re();
  }));
  d.appendChild(tg('壁貫通：' + (oniWall ? 'オン' : 'オフ'), oniWall === 1, () => {
    oniWall = oniWall ? 0 : 1;
    saveOniCfg();
    re();
  }));
  d.appendChild(tg('弾幕：' + (dm.on ? 'オン' : 'オフ'), dm.on, () => {
    dm.on = !dm.on;
    saveDm();
    re();
  }));
  if (dm.on) {
    d.appendChild(hd('弾幕の画像'));
    {
      const b = imgBtn(dmSk && dmSk.name, !!dmSk, () => openList('bullet'));
      d.appendChild(dmSk ? rowOf(b, tg('外す', false, () => {
        dmSk = null;
        saveState();
        re();
      })) : b);
    }
    d.appendChild(hd('弾幕のSE'));
    d.appendChild(sndRows({ list: dmSnds, sel: () => dm.snd,
      pick: u => {
        dm.snd = dm.snd === u.id ? '' : u.id;
        saveDm();
        if (dm.snd)
          playDmSnd(dm.snd);
        re();
      },
      rename: (u, n) => {
        u.name = n;
        saveDmSnds();
      },
      remove: u => removeDmSnd(u.id),
      reorder: ids => {
        reorderBy(dmSnds, ids);
        saveDmSnds();
      },
      add: f => dmSndAdd(f), err: () => dmSndErr, rerender: re }));
    d.appendChild(stp('弾幕の量', () => dm.n, v => {
      dm.n = v;
      saveDm();
    }, 1, 36, 1));
    d.appendChild(stp('弾幕の間隔', () => dm.i, v => {
      dm.i = v;
      saveDm();
    }, .1, 10, .1));
    d.appendChild(stp('弾幕の速さ', () => dm.s, v => {
      dm.s = v;
      saveDm();
    }, .5, 30, .5));
    d.appendChild(tg('落雷：' + (dm.lt ? 'オン' : 'オフ'), dm.lt, () => {
      dm.lt = !dm.lt;
      saveDm();
      re();
    }));
    if (dm.lt) {
      d.appendChild(hd('落雷の色'));
      const cl = document.createElement('div');
      cl.style.cssText = 'display:flex;flex-wrap:wrap;gap:calc(10 * var(--u));width:100%';
      LT_COLORS.forEach(c => {
        const b = document.createElement('button');
        b.type = 'button';
        b.className = 'tl ltc' + (dm.lc === c ? ' sel' : '');
        b.setAttribute('aria-label', c);
        b.style.cssText = 'flex:none;width:calc(54 * var(--u))!important;height:calc(54 * var(--u))!important;padding:0;background:' + c + ';border-color:' + (dm.lc === c ? '#8af' : '#fff');
        b.onclick = () => {
          dm.lc = c;
          saveDm();
          re();
        };
        cl.appendChild(b);
      });
      d.appendChild(cl);
      d.appendChild(hd('落雷のSE'));
      d.appendChild(sndRows({ list: ltSnds, sel: () => dm.ls,
        pick: u => {
          dm.ls = dm.ls === u.id ? '' : u.id;
          saveDm();
          if (dm.ls)
            playDmSnd(dm.ls);
          re();
        },
        rename: (u, n) => {
          u.name = n;
          saveLtSnds();
        },
        remove: u => removeLtSnd(u.id),
        reorder: ids => {
          reorderBy(ltSnds, ids);
          saveLtSnds();
        },
        add: f => dmSndAdd(f, true), err: () => dmSndErr, rerender: re }));
      d.appendChild(stp('落雷の量', () => dm.ln, v => {
        dm.ln = Math.round(v);
        saveDm();
      }, 1, 36, 1));
      d.appendChild(stp('落雷の間隔', () => dm.li, v => {
        dm.li = v;
        saveDm();
      }, .5, 10, .5));
      d.appendChild(tg('炎の追加：' + (dm.lf ? 'オン' : 'オフ'), dm.lf, () => {
        dm.lf = !dm.lf;
        saveDm();
        re();
      }));
    }
  }
  return d;
}
function openList(t) {
  setEdMenu(false);
  menu.classList.add('open');
  const b = document.querySelector('.tab[data-t="' + t + '"]');
  if (b)
    b.click();
  updArrows();
}
function delOniImg() {
  oniImg = null;
  oniSk = null;
  saveState();
  renderList();
  dbDel('oniImg').catch(() => {
  });
  renderEd();
}
async function loadOniImg() {
  try {
    const c = await dbGet('oniCfg');
    if (c) {
      oniSpeed = cS(c.s);
      oniMode = c.m === 1 ? 1 : 0;
      oniAxis = c.a === 1 ? 1 : 0;
      oniWall = c.w === 1 ? 1 : 0;
      oniDash = c.dh === 1 ? 1 : 0;
      oniAt = Math.max(0, Math.min(999, Math.round(Number(c.at) || 0)));
      oniLoop = c.lo === 1 ? 1 : 0;
      oniLoopSec = Math.max(1, Math.min(999, Math.round(Number(c.ls) || 10)));
    }
    const d = await dbGet('oniImg');
    if (d && d.blob && !oniSk)
      await setOniImg(d.blob, d.name);
  }
  catch (e) {
    console.warn(e);
  }
}
// ==========================================================
// 青鬼：スキン・描画
// ==========================================================

const newSid = () => 's' + Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
function sid(sk) {
  return sk.id || (sk.id = newSid());
}
function oniSkinOf(k) {
  if (k == null)
    return oniSk || (oniImg ? { img: oniImg.img, sheet: null } : null);
  if (k === '')
    return null;
  for (const q of skins)
    if (q.cat === 'oni' && q.id === k)
      return q;
  return null;
}
function drawOni(px, py, z, o, k) {
  z = z || 1;
  const sk = oniSkinOf(k);
  z *= (sk && sk.scale) || 1;
  if (sk && sk.sheet) {
    const q = sk.sheet, seq = [1, 0, 2, 0], col = (o && (o.moving || o.anim > 0)) ? seq[Math.floor(o.anim / ANIM_MS) % 4] : 0, row = o ? o.face : 0;
    const w = Math.max(1, Math.round(q.bw * z)), h = Math.max(1, Math.round(q.bh * z));
    ctx.imageSmoothingEnabled = false;
    ctx.drawImage(sk.img, Math.floor(col * q.cw) + q.bx, Math.floor(row * q.cw) + q.by, q.bw, q.bh, px + Math.round((TILE - w) / 2), py + TILE - h, w, h);
  }
  else if (sk) {
    const im = sk.img, kk = Math.min(TILE / im.width, TILE / im.height) * z, w = Math.max(1, Math.round(im.width * kk)), h = Math.max(1, Math.round(im.height * kk));
    ctx.imageSmoothingEnabled = true;
    ctx.drawImage(im, px + Math.round((TILE - w) / 2), py + TILE - h, w, h);
    ctx.imageSmoothingEnabled = false;
  }
  else if (!editing) {
    const S = Math.max(1, Math.round(TILE * z));
    ctx.fillStyle = '#000';
    ctx.fillRect(px + Math.round((TILE - S) / 2), py + TILE - S, S, S);
  }
}
// ==========================================================
// 当たり判定（ヒットボックス）
// ==========================================================

const HB = TILE * .6;
const hbox = c => ({ l: c.x - HB / 2, r: c.x + HB / 2, t: c.y - HB / 2, b: c.y + HB / 2 });
function hitTest(a, b) {
  const p = hbox(a), q = hbox(b);
  return p.l < q.r && p.r > q.l && p.t < q.b && p.b > q.t;
}
const BH = TILE * .4;
function boxHit(p, q) {
  return p.l < q.r && p.r > q.l && p.t < q.b && p.b > q.t;
}
// プレイヤーの弾幕用の当たり判定：小・中・大の3段階（スキン設定で選ぶ。足元は0.6四方の箱の下端に合わせ、上に伸びる）
let hbLv = 2; // デバッグ設定：1=ミニ 2=ノーマル 3=ドデカ
function hbLevel() {
  if (hbLv >= 1 && hbLv <= 3)
    return hbLv - 1;
  const sk = skin && skins[cur];
  if (sk && (sk.hb === 1 || sk.hb === 2 || sk.hb === 3))
    return sk.hb - 1; // スキン設定で選んだ段階
  const k = skin ? ((sk && sk.scale) || 1) : .5; // 未設定のときはスキンの倍率に合わせる
  return k < 1 ? 0 : k < 2 ? 1 : 2;
}
// 弾幕用。マス（青鬼・移動）用は hbox(player)
function playerBox() {
  const lv = hbLevel();
  if (lv === 2) {
    const b = player.y + HALF;
    return { l: player.x - HALF, r: player.x + HALF, t: b - 2.6 * TILE, b };
  } // 大：横1マス×縦2.6マス（足元から上へ）
  const h = lv === 0 ? .8 : 1.2, b = player.y + HALF; // 小・中は枠の下端をマスの一番下に揃える
  const hw = lv === 0 ? .3 * TILE : HB / 2; // 小：横0.6×縦0.8マス
  return { l: player.x - hw, r: player.x + hw, t: b - h * TILE, b };
}
// ==========================================================
// 青鬼：移動・更新
// ==========================================================

function oniFree(o, x, y) {
  return inMap(x, y) && (o.w || (!ocol.has(ckey(x, y)) && !jailClosed(x, y) && !sws.has(ckey(x, y)) && !stBlock(x, y)));
}
function oniWallFree(o, x, y) {
  return inMap(x, y) && (o.w || (!ocol.has(ckey(x, y)) && !jailClosed(x, y) && !sws.has(ckey(x, y)) && !stBlock(x, y)));
}
function settleChars() {
  const mv = o => {
    const gx = o.tx * TILE + HALF, gy = o.ty * TILE + HALF;
    o.x += Math.sign(gx - o.x) * Math.min(o.s !== undefined ? o.s : pset.speed, Math.abs(gx - o.x));
    o.y += Math.sign(gy - o.y) * Math.min(o.s !== undefined ? o.s : pset.speed, Math.abs(gy - o.y));
    o.anim += STEP;
    if (o.x === gx && o.y === gy)
      o.moving = false;
  };
  for (const o of onisRt) {
    if (oniT < o.at + o.sw)
      continue;
    if (o.moving)
      mv(o);
    if (!o.moving)
      o.anim = 0;
  }
  const p = player;
  if (p.moving) {
    const gx = p.tx * TILE + HALF, gy = p.ty * TILE + HALF;
    p.x += Math.sign(gx - p.x) * Math.min(pset.speed, Math.abs(gx - p.x));
    p.y += Math.sign(gy - p.y) * Math.min(pset.speed, Math.abs(gy - p.y));
    p.anim += STEP;
    if (p.x === gx && p.y === gy)
      p.moving = false;
  }
  if (!p.moving)
    p.anim = 0;
}
function oniShortest(o) {
  const x0 = bx0(), y0 = by0(), W = bx1() - x0 + 1, H = by1() - y0 + 1;
  if (W <= 0 || H <= 0 || W * H > 250000)
    return null;
  const sx = o.tx - x0, sy = o.ty - y0, ex = player.tx - x0, ey = player.ty - y0;
  if (ex < 0 || ey < 0 || ex >= W || ey >= H || sx < 0 || sy < 0 || sx >= W || sy >= H)
    return null;
  if (sx === ex && sy === ey)
    return null;
  const prev = new Int32Array(W * H).fill(-1), q = new Int32Array(W * H);
  const s0 = sy * W + sx, e0 = ey * W + ex;
  let h = 0, t = 0;
  q[t++] = s0;
  prev[s0] = s0;
  const D = [[1, 0], [-1, 0], [0, 1], [0, -1]];
  while (h < t && prev[e0] < 0) {
    const c = q[h++], cx = c % W, cy = (c - cx) / W;
    for (const [a, b] of D) {
      const nx = cx + a, ny = cy + b;
      if (nx < 0 || ny < 0 || nx >= W || ny >= H)
        continue;
      const n = ny * W + nx;
      if (prev[n] >= 0 || !oniFree(o, nx + x0, ny + y0))
        continue;
      prev[n] = c;
      q[t++] = n;
    }
  }
  if (prev[e0] < 0)
    return false; // たどり着けるルートがない（null は「調べられない／すでに同じマス」）
  let c = e0;
  while (prev[c] !== s0)
    c = prev[c];
  return [(c % W) - sx, Math.floor(c / W) - sy];
}
function updateOnis() {
  for (const sp of oniSp)
    while (oniT >= sp.next) {
      if (onisRt.length < ONI_MAX)
        onisRt.push(mkOniRt(sp.x, sp.y, sp.v, sp.next, true));
      sp.next += sp.lp;
    }
  for (const o of onisRt) {
    if (oniT < o.at + o.sw)
      continue;
    if (o.dh)
      o.dsT += STEP;
    if (o.m !== 1) { // 追尾青鬼：36〜40秒に1回、4〜8秒間だけプレイヤーを追わずにランダム移動
      if (o.rw > 0)
        o.rw -= STEP;
      else {
        o.rwT = (o.rwT || 0) + (o.noRt ? 0 : STEP); // プレイヤーへたどり着けるルートがあるときだけカウント
        if (!o.rwN)
          o.rwN = 36000 + Math.random() * 4000;
        if (o.rwT >= o.rwN) {
          o.rwT = 0;
          o.rwN = 36000 + Math.random() * 4000;
          o.rw = 4000 + Math.random() * 4000;
        }
      }
    }
    if (!o.moving) {
      let dashing = false, st0;
      const go = (a, b) => {
        o.tx += a;
        o.ty += b;
        const nf = b > 0 ? 0 : a < 0 ? 1 : a > 0 ? 2 : 3;
        if (nf !== o.face)
          o.anim = 0; // 向きが変わったらアニメーションを最初から再生
        o.face = nf;
        o.moving = true;
        o.fast = dashing;
      };
      const DIRS = [[0, 1], [-1, 0], [1, 0], [0, -1]];
      const dashGo = () => {
        const [a, b] = DIRS[o.face];
        if (o.dsh > 0 && oniFree(o, o.tx + a, o.ty + b)) {
          dashing = true;
          go(a, b);
          o.dsh--;
        }
        else
          o.dsh = 0;
      };
      if (o.dsh > 0)
        dashGo();
      else if (o.dh) {
        if (!o.dsN)
          o.dsN = 4000 + Math.random() * 4000; // 次の加速までの時間：4〜8秒のランダム
        if (o.dsT >= o.dsN) {
          o.dsT = 0;
          o.dsN = 4000 + Math.random() * 4000;
          o.dsh = 4; // 4〜8秒に1回、向いている方向へ4マス先まで4倍速で突進
          dashGo();
        }
      }
      if (o.moving) {
      }
      else if (o.m === 1) {
        const ad = pat.get(ckey(o.tx, o.ty));
        if (ad)
          o.hd = ad; // 矢印のマスに来たらその向きに変える
        if (o.hd) {
          const a = o.hd === 3 ? -1 : o.hd === 4 ? 1 : 0, b = o.hd === 1 ? -1 : o.hd === 2 ? 1 : 0;
          if (oniFree(o, o.tx + a, o.ty + b))
            go(a, b);
        } // 向いている方向に歩き続ける（壁でふさがるとその場で待つ）
      }
      else if (o.rw > 0 || (st0 = oniShortest(o), o.noRt = st0 === false)) { // ランダム移動の時間中、またはプレイヤーへたどり着けるルートがないとき（見つかるまで）
        const cand = DIRS.filter(([a, b]) => oniFree(o, o.tx + a, o.ty + b)); // 来た道へ戻るのも含めて、進める方向からランダムに選ぶ
        if (cand.length) {
          const [a, b] = cand[Math.floor(Math.random() * cand.length)];
          go(a, b);
        }
      }
      else {
        const dx = player.tx - o.tx, dy = player.ty - o.ty;
        let c = [];
        const st = st0;
        if (st)
          c.push(st);
        else {
          if (dx)
            c.push([Math.sign(dx), 0]);
          if (dy)
            c.push([0, Math.sign(dy)]);
        }
        for (const [a, b] of c) {
          if (oniFree(o, o.tx + a, o.ty + b)) {
            go(a, b);
            break;
          }
        }
      }
      if (!o.moving) {
        o.anim = 0;
        if (![[1, 0], [-1, 0], [0, 1], [0, -1]].some(([a, b]) => oniWallFree(o, o.tx + a, o.ty + b))) {
          const f = [0, 1, 2, 3].filter(v => v !== o.face);
          o.face = f[Math.floor(Math.random() * f.length)];
        }
      } // 四方向すべて壁や牢屋ならその場でランダムな向きに回転（1秒に60回・青鬼は壁扱いしない）
    }
    if (o.moving) {
      const gx = o.tx * TILE + HALF, gy = o.ty * TILE + HALF;
      const sp2 = o.s * (o.fast ? 4 : 1);
      o.x += Math.sign(gx - o.x) * Math.min(sp2, Math.abs(gx - o.x));
      o.y += Math.sign(gy - o.y) * Math.min(sp2, Math.abs(gy - o.y));
      o.anim += STEP;
      if (o.x === gx && o.y === gy) {
        o.moving = false;
        if (wps.size) {
          const nk = wpNext(ckey(o.tx, o.ty));
          if (nk !== null) {
            o.tx = kx(nk);
            o.ty = ky(nk);
            o.x = o.tx * TILE + HALF;
            o.y = o.ty * TILE + HALF;
            wpSound();
          }
        }
      }
    }
    if (vns.size && !o.moving && vns.has(ckey(o.tx, o.ty))) {
      o.gone = true; // 消えるマスに入った青鬼は消える
      continue;
    }
    if (Math.floor(o.x / TILE) === Math.floor(player.x / TILE) && Math.floor(o.y / TILE) === Math.floor(player.y / TILE))
      caught = true;
  }
  if (onisRt.some(o => o.gone))
    onisRt = onisRt.filter(o => !o.gone);
  if (caught)
    startDeath();
}
// ==========================================================
// プレイヤー描画・ヒットボックス表示
// ==========================================================

const ANIM_MS = 200; // 歩行アニメの切り替え間隔(ms)
function drawPlayer(px, py) {
  if (sheet) {
    const seq = [1, 0, 2, 0], col = slide ? 0 : ((player.moving || player.anim > 0) ? seq[Math.floor(player.anim / ANIM_MS) % 4] : 0);
    const k = (skins[cur] && skins[cur].scale) || 1;
    const w = Math.max(1, Math.round(sheet.bw * k)), h = Math.max(1, Math.round(sheet.bh * k));
    ctx.imageSmoothingEnabled = false;
    ctx.drawImage(skin, Math.floor(col * sheet.cw) + sheet.bx, Math.floor(player.face * sheet.cw) + sheet.by, sheet.bw, sheet.bh, px + Math.round((TILE - w) / 2), py + TILE - h, w, h);
  }
  else if (skin) {
    const k = (skins[cur] && skins[cur].scale) || 1;
    const w = Math.max(1, Math.round(skin.width * k)), h = Math.max(1, Math.round(skin.height * k));
    ctx.imageSmoothingEnabled = false;
    ctx.drawImage(skin, px + Math.round((TILE - w) / 2), py + TILE - h, w, h);
  }
  else if (!editing) {
    ctx.fillStyle = '#000';
    ctx.fillRect(px, py, TILE, TILE);
  }
}
let fallenBox = null, fallenFor = null;
function getFallen() {
  if (!sheet || !skin)
    return null;
  if (fallenFor === skin && fallenBox)
    return fallenBox;
  fallenFor = skin;
  fallenBox = null;
  const cw = sheet.cw, cs = Math.floor(cw), sx = 0, sy = Math.floor(4 * cw);
  if (sy + cs > skin.height + 1)
    return null;
  const off = document.createElement('canvas');
  off.width = cs;
  off.height = cs;
  const o = off.getContext('2d', { willReadFrequently: true });
  o.drawImage(skin, sx, sy, cs, cs, 0, 0, cs, cs);
  let x0 = cs, y0 = cs, x1 = -1, y1 = -1;
  try {
    const d = o.getImageData(0, 0, cs, cs).data;
    for (let y = 0; y < cs; y++)
      for (let x = 0; x < cs; x++)
        if (d[(y * cs + x) * 4 + 3] > 10) {
          if (x < x0)
            x0 = x;
          if (x > x1)
            x1 = x;
          if (y < y0)
            y0 = y;
          if (y > y1)
            y1 = y;
        }
  }
  catch (e) {
    x0 = 0;
    y0 = 0;
    x1 = cs - 1;
    y1 = cs - 1;
  }
  if (x1 < x0)
    return null;
  fallenBox = { sx: sx + x0, sy: sy + y0, w: x1 - x0 + 1, h: y1 - y0 + 1 };
  return fallenBox;
}
function drawFallen(px, py) {
  const b = getFallen();
  if (!b) {
    drawPlayer(px, py);
    return;
  }
  const k = (skins[cur] && skins[cur].scale) || 1;
  const w = Math.max(1, Math.round(b.w * k)), h = Math.max(1, Math.round(b.h * k));
  ctx.imageSmoothingEnabled = false;
  ctx.drawImage(skin, b.sx, b.sy, b.w, b.h, px + Math.round((TILE - w) / 2), py + TILE - h, w, h);
}
// プレイヤー名（ホーム画面で入力・8文字まで）。弾幕の当たり判定の上端から0.2マス上に赤文字で表示
let pName = 'ひろし', pOfficial = false, pTitle = '公式';
function clipName(v) {
  return Array.from(String(v || '').replace(/[\r\n]/g, '')).slice(0, 8).join('');
}
function drawPlayerName() {
  const showT = pOfficial && pTitle;
  if (!pName && !showT)
    return;
  const t = Math.round(playerBox().t - TILE * .2), f = Math.round(TILE * .41);
  ctx.save();
  ctx.textBaseline = 'bottom';
  ctx.textAlign = 'left';
  ctx.font = 'bold ' + f + 'px system-ui,sans-serif';
  const nw = pName ? ctx.measureText(pName).width : 0;
  const bpx = Math.round(f * .3), bh = Math.round(f * 1.2), gap = pName ? Math.round(f * .25) : 0;
  const bw = showT ? ctx.measureText(pTitle).width + bpx * 2 : 0;
  // 名前は常にキャラの中央。称号は名前の右に付ける（名前の位置は動かない）
  let x = Math.round(player.x - nw / 2);
  if (pName) {
    ctx.fillStyle = '#f00';
    ctx.fillText(pName, x, t);
  }
  else
    x = Math.round(player.x - bw / 2);
  if (showT) {
    const rm = ctx.measureText('公'), bx = pName ? Math.round(x + nw + gap) : x, by = Math.round(t - (rm.actualBoundingBoxAscent - rm.actualBoundingBoxDescent) / 2 - bh / 2), r = Math.round(f * .22);
    ctx.fillStyle = '#61E';
    ctx.beginPath();
    ctx.moveTo(bx + r, by);
    ctx.lineTo(bx + bw - r, by);
    ctx.arcTo(bx + bw, by, bx + bw, by + r, r);
    ctx.lineTo(bx + bw, by + bh - r);
    ctx.arcTo(bx + bw, by + bh, bx + bw - r, by + bh, r);
    ctx.lineTo(bx + r, by + bh);
    ctx.arcTo(bx, by + bh, bx, by + bh - r, r);
    ctx.lineTo(bx, by + r);
    ctx.arcTo(bx, by, bx + r, by, r);
    ctx.closePath();
    ctx.fill();
    ctx.fillStyle = '#fff';
    ctx.fillText(pTitle, bx + bpx, t); // 名前と同じ文字サイズ・同じ高さ（背景は文字の実際の位置に合わせる）
  }
  ctx.restore();
}
$('hName').value = pName;
$('hName').oninput = () => {
  const v = clipName($('hName').value);
  if (v !== $('hName').value)
    $('hName').value = v;
  pName = v;
  dbPut('pname', { v }).catch(() => {
  });
};
function saveTitle() {
  dbPut('pbadge', { o: pOfficial ? 1 : 0, t: pTitle }).catch(() => {
  });
}
// ホームの称号欄に直接入力（文字があれば称号オン、空ならオフ）
$('hTitle').value = pOfficial ? pTitle : '';
$('hTitle').oninput = () => {
  const v = Array.from($('hTitle').value.replace(/[\r\n]/g, '')).slice(0, 3).join('');
  if (v !== $('hTitle').value)
    $('hTitle').value = v;
  pTitle = v;
  pOfficial = v.length > 0;
  saveTitle();
};
dbGet('pbadge').then(c => {
  if (c) {
    pOfficial = c.o === 1;
    if (typeof c.t === 'string')
      pTitle = Array.from(c.t).slice(0, 3).join('');
    $('hTitle').value = pOfficial ? pTitle : '';
  }
}).catch(() => {
});
dbGet('pname').then(c => {
  if (c && typeof c.v === 'string') {
    pName = clipName(c.v);
    $('hName').value = pName;
  }
}).catch(() => {
});
let hbShow = false;
function drawHitboxes() {
  if (!hbShow)
    return;
  ctx.save();
  ctx.lineWidth = 2;
  ctx.strokeStyle = '#f00';
  const m = hbox(player);
  ctx.strokeRect(m.l, m.t, HB, HB);
  ctx.strokeStyle = '#0f6';
  const p = playerBox();
  ctx.strokeRect(p.l, p.t, p.r - p.l, p.b - p.t);
  ctx.strokeStyle = '#8af';
  ctx.beginPath();
  for (const o of onisRt) {
    if (readyOn || oniT < o.at)
      continue;
    const q = hbox(o);
    ctx.rect(q.l, q.t, HB, HB);
  }
  ctx.stroke();
  ctx.strokeStyle = '#ff0';
  ctx.beginPath();
  for (const b of bullets)
    ctx.rect(b.x - BH / 2, b.y - BH / 2, BH, BH);
  ctx.stroke();
  ctx.restore();
}
function updHb() {
  const t = 'ヒットボックス表示：' + (hbShow ? 'オン' : 'オフ');
  document.querySelectorAll('.hbBtn').forEach(b => {
    b.textContent = t;
    b.classList.toggle('on', hbShow);
  });
}
function toggleHb() {
  hbShow = !hbShow;
  updHb();
  dbPut('hbCfg', { on: hbShow }).catch(() => {
  });
}
// ==========================================================
// 描画（メイン）・作業中表示・ゲームループ
// ==========================================================

// 部屋：プレイヤーがいる部屋（○の部分）だけを表示し、他の部分は黒で隠す（部屋の外にいるときは通常どおり全体を表示）
// 部屋の判定：マスの中心に着くまでは、出発したマスにいるものとして扱う（少し入っただけでは切り替わらない）
function roomKey(e) {
  const dx = Math.sign(e.tx * TILE + HALF - e.x), dy = Math.sign(e.ty * TILE + HALF - e.y);
  return ckey(e.tx - dx, e.ty - dy);
}
function curRoom() {
  return rooms.size ? rooms.get(roomKey(player)) : undefined;
}
function hideOtherRooms(r, n) {
  const p = new Path2D();
  ctx.fillStyle = '#000';
  for (let y = r.y0; y <= r.y1; y++) {
    let x0 = null;
    for (let x = r.x0; x <= r.x1 + 1; x++) {
      const hid = x <= r.x1 && rooms.get(ckey(x, y)) !== n;
      if (hid && x0 === null)
        x0 = x;
      else if (!hid && x0 !== null) {
        p.rect(x0 * TILE, y * TILE, (x - x0) * TILE, TILE);
        x0 = null;
      }
    }
  }
  ctx.fill(p);
  return p;
}
function draw() {
  if (mode === 'title' || mode === 'home' || mode === 'maps')
    return;
  if (editing) {
    drawEditor();
    return;
  }
  const camX = Math.round(player.x - cv.width / 2), camY = Math.round(player.y - cv.height / 2);
  ctx.fillStyle = '#000';
  ctx.fillRect(0, 0, cv.width, cv.height);
  ctx.save();
  ctx.translate(-camX, -camY);
  fillMapBg(camX, camY, cv.width, cv.height, '#000');
  const r = viewRange(camX, camY, cv.width, cv.height);
  drawLayers(0, UNDER - 1, false, 'normal', r);
  drawStrikes(camX, camY, true);
  drawSwJl(r, false);
  const room = curRoom(); // いる部屋（○）があるときは、その部屋以外のマップを隠す。キャラ・青鬼は隠したマスよりも手前、他の部屋にいる本体は非表示
  const topOn = [], chars = [];
  (wallPass ? topOn : chars).push({ foot: player.y + HALF, draw: () => (caught && deadStart ? drawFallen : drawPlayer)(Math.round(player.x - HALF), Math.round(player.y - HALF)) });
  if (!readyOn)
    for (const o of onisRt) {
      if (oniT < o.at)
        continue;
      if (room !== undefined && rooms.get(roomKey(o)) !== room)
        continue;
      (o.w ? topOn : chars).push({ foot: o.y + HALF, draw: () => {
          const fy = Math.round(o.y - HALF);
          let yy = fy;
          const ag = oniT - o.at;
          if (!o.lo && ag < DROP_MS) {
            const t = ag / DROP_MS, top = camY - 2 * TILE;
            if (fy > top)
              yy = Math.round(top + (fy - top) * t * t);
          }
          drawOni(Math.round(o.x - HALF), yy, 1, o, o.k);
        } });
    }
  const vis = [...topOn, ...chars]; // 隠したマスの上に描き直すキャラ・青鬼
  drawScene(r, false, chars);
  if (room === undefined)
    drawBullets(camX, camY);
  drawStrikes(camX, camY, false);
  drawLayers(UNDER, LMAX - 1, false, 'all', r);
  topOn.sort((a, b) => a.foot - b.foot).forEach(h => h.draw());
  drawHitboxes();
  drawPlayerName();
  if (room !== undefined) {
    const hp = hideOtherRooms(r, room);
    ctx.save();
    ctx.clip(hp); // 隠したマスの上にだけ、キャラ・青鬼を手前に描き直す
    vis.sort((a, b) => a.foot - b.foot).forEach(h => h.draw());
    drawPlayerName();
    ctx.restore();
    drawBullets(camX, camY);
  }
  ctx.restore();
  if (pset.dark && !readyOn) {
    const dx = player.x - camX, dy = player.y - camY;
    const dr = pset.dn * TILE / 2, fe = TILE * .8, gr = ctx.createRadialGradient(dx, dy, Math.max(0, dr - fe), dx, dy, dr + fe);
    gr.addColorStop(0, 'rgba(0,0,0,0)');
    gr.addColorStop(1, 'rgba(0,0,0,1)');
    ctx.fillStyle = gr;
    ctx.fillRect(0, 0, cv.width, cv.height);
  }
  if ((caught && deadStart) || cleared) {
    ctx.fillStyle = 'rgba(0,0,0,.8)';
    ctx.fillRect(0, 0, cv.width, cv.height);
  }
}
const workEl = $('work'), workBar = workEl ? workEl.querySelector('.wb i') : null, workTxt = workEl ? workEl.querySelector('.wt') : null;
let workOn = false;
function updWork() {
  if (!workEl)
    return;
  const show = mode === 'play' && !editing && !caught && !cleared && swKey !== null && swDone !== swKey && swT > 0;
  if (!show) {
    if (workOn) {
      workEl.style.display = 'none';
      workOn = false;
    }
    return;
  }
  const s = cv.width ? STG.w / cv.width : 1, u = TILE * s;
  const camX = Math.round(player.x - cv.width / 2), camY = Math.round(player.y - cv.height / 2);
  const px = (player.x - camX) * s, py = (player.y - camY) * s;
  workEl.style.display = 'block';
  workOn = true;
  workEl.style.left = px + 'px';
  workEl.style.top = (py + u * .2) + 'px';
  workEl.style.transform = 'translate(-50%,0)';
  if (workTxt) {
    workTxt.style.fontSize = Math.round(STG.w * .058) + 'px';
    workTxt.style.color = '#8af';
  }
  const wb = workEl.querySelector('.wb');
  if (wb) {
    wb.style.width = Math.round(STG.w * .36) + 'px';
    wb.style.height = Math.round(STG.w * .027) + 'px';
  }
  if (workBar)
    workBar.style.width = Math.min(100, swT / SW_HOLD * 100) + '%';
}
let last = performance.now(), acc = 0;
const STEP = 1000 / 60;
function loop(t) {
  acc += Math.min(t - last, 100);
  last = t;
  while (acc >= STEP) {
    if (mode === 'play')
      update();
    updJAnim();
    acc -= STEP;
  }
  if (mode === 'play' && caught && !deadStart && !cleared)
    startDeath();
  if (mode === 'play')
    updHud();
  updWork();
  oniBgmUpdate();
  if (caught && deadStart && !deadShown && t - deadStart >= DEAD_MS) {
    deadShown = true;
    $('over').classList.add('on');
  }
  if (cleared && !$('over').classList.contains('on') && t - clearStart >= Math.max(0, clearDelay - OV_ANIM_MS))
    $('over').classList.add('on'); // リザルトBGMが鳴る瞬間にアニメが終わるよう、その分早く始める
  if (cleared && !deadShown && t - clearStart >= clearDelay) {
    deadShown = true;
    try {
      sfxPlay(oneBuf.cresult);
    }
    catch (e) {
    }
  }
  draw();
  requestAnimationFrame(loop);
}
requestAnimationFrame(loop);
// ==========================================================
// UI・画面遷移（タイトル／ホーム／プレイ／編集）
// ==========================================================

// --- 画面の切り替え（タイトル／ホーム／プレイ／マップ編集） ---
function go(m) {
  mode = m;
  viewW = m === 'play' ? pset.view : VIEW_W;
  resize();
  $('title').classList.toggle('on', m === 'title');
  tvPlay(m === 'title');
  $('home').classList.toggle('on', m === 'home');
  if (m === 'home')
    startHomeAnim();
  $('maps').classList.toggle('on', m === 'maps');
  document.body.classList.toggle('play', m === 'play');
  for (const k in keys)
    keys[k] = false;
  vec = { x: 0, y: 0 };
  stick = null;
  $('over').classList.remove('on', 'pre');
  confStop();
  $('oRetry').style.display = '';
  caught = false;
  cleared = false;
  deadStart = 0;
  deadShown = false;
  cancelCountdown();
  if (m === 'play')
    startCountdown();
  resetOniBgm();
  if (m === 'play')
    preloadOniBgm();
  bgmSync();
}

// --- ホーム中央：使用中のスキンをその場で歩かせる ---
let homeRaf = 0;
function homeTick(t) {
  if (mode !== 'home') {
    homeRaf = 0;
    return;
  }
  homeRaf = requestAnimationFrame(homeTick);
  const btn = $('hSkin'), cv = $('hChar');
  const W = btn.clientWidth;
  if (!W)
    return;
  const H = Math.round(W * 124 / 240), footY = H * 66 / 124;
  const k = ((skin && homeScale(skin)) || 1) * ((skins[cur] && skins[cur].scale) || 1);
  let sw = TILE, sh = TILE;
  if (sheet && skin) {
    sw = sheet.bw * k;
    sh = sheet.bh * k;
  }
  else if (skin) {
    sw = skin.width * k;
    sh = skin.height * k;
  }
  let unit = W * 0.54 * 0.85 * 0.85 / TILE; // 円の大きさはそのまま、キャラだけ少し小さく
  const dpr = window.devicePixelRatio || 1;
  const extra = Math.ceil(Math.max(TILE * unit * 1.6, sh * unit + 3 * unit + 4 - footY));
  const side = Math.max(0, Math.ceil((sw * unit + 8 - W) / 2));
  const CW = W + side * 2, CH = H + extra;
  const cw = Math.round(CW * dpr), ch = Math.round(CH * dpr);
  if (cv.width !== cw || cv.height !== ch) {
    cv.width = cw;
    cv.height = ch;
    cv.style.width = CW + 'px';
    cv.style.height = CH + 'px';
    cv.style.top = (-extra) + 'px';
    cv.style.left = (-side) + 'px';
  }
  const g = cv.getContext('2d');
  g.setTransform(dpr, 0, 0, dpr, 0, 0);
  g.clearRect(0, 0, CW, CH);
  g.imageSmoothingEnabled = false;
  const fx = CW / 2, fy = extra + footY; // 足元の位置（円の中心やや下）
  if (sheet && skin) {
    const seq = [1, 0, 2, 0], col = seq[Math.floor(t / ANIM_MS) % 4];
    const w = sheet.bw * k * unit, h = sheet.bh * k * unit;
    g.drawImage(skin, Math.floor(col * sheet.cw) + sheet.bx, Math.floor(0 * sheet.cw) + sheet.by, sheet.bw, sheet.bh, Math.round(fx - w / 2), Math.round(fy - h), Math.round(w), Math.round(h));
  }
  else {
    const bob = Math.abs(Math.sin(t / ANIM_MS * Math.PI / 2)) * 3 * unit;
    if (skin) {
      const w = skin.width * k * unit, h = skin.height * k * unit;
      g.drawImage(skin, Math.round(fx - w / 2), Math.round(fy - h - bob), Math.round(w), Math.round(h));
    }
    else {
      g.fillStyle = '#000';
      g.fillRect(Math.round(fx - TILE * unit / 2), Math.round(fy - TILE * unit - bob), Math.round(TILE * unit), Math.round(TILE * unit));
    }
  }
}
function startHomeAnim() {
  if (!homeRaf)
    homeRaf = requestAnimationFrame(homeTick);
}
$('title').onclick = e => {
  if (!e.target.closest('#tSet,#tDbg'))
    go('home');
};
$('tSet').onclick = openSfx;
// ==========================================================
// タイトル画面：タイトル動画設定
// ==========================================================

let tvUrl = '', tvName = '';
const tvLib = { list: [], sel: '' };
let tvErr = '', tvSaving = Promise.resolve();
const TV_MIN = 1, TV_MAX = 30;
function tvPlay(on) {
  const v = $('tVid');
  if (!v || !tvUrl)
    return;
  if (on) {
    const q = v.play();
    if (q && q.catch)
      q.catch(() => {
      });
  }
  else
    v.pause();
}
function updTv() {
  $('tVid').classList.toggle('on', !!tvUrl);
}
async function setTv(blob, name) {
  if (tvUrl)
    URL.revokeObjectURL(tvUrl);
  tvUrl = URL.createObjectURL(blob);
  tvName = name || '動画';
  const v = $('tVid');
  v.src = tvUrl;
  v.muted = true;
  v.load();
  updTv();
  tvPlay(mode === 'title');
}
function clearTv() {
  if (tvUrl)
    URL.revokeObjectURL(tvUrl);
  tvUrl = '';
  tvName = '';
  const v = $('tVid');
  v.removeAttribute('src');
  v.load();
  updTv();
}
function applyTv() {
  const it = tvLib.list.find(u => u.id === tvLib.sel);
  if (it)
    setTv(it.blob, it.name);
  else
    clearTv();
}
function saveTv() {
  const o = { sel: tvLib.sel, list: tvLib.list.map(u => ({ id: u.id, name: u.name, blob: u.blob })) };
  return tvSaving = tvSaving.then(() => dbPut('titleVidLib', o)).catch(() => {
    sfxMsg.textContent = '動画を保存できませんでした（端末の空き容量を確認してください）。';
  });
}
function tvDuration(blob, kind) {
  return new Promise((res, rej) => {
    const v = document.createElement(kind || 'video'), u = URL.createObjectURL(blob);
    const done = fn => x => {
      v.removeAttribute('src');
      v.load();
      URL.revokeObjectURL(u);
      fn(x);
    };
    v.preload = 'metadata';
    v.muted = true;
    let fin = false;
    const ok = () => {
      const d = v.duration; // 後片付けで長さが消えるので先に控える
      done(() => res(d))();
    };
    const fail = done(rej);
    const end = fn => {
      if (!fin) {
        fin = true;
        clearTimeout(tm);
        fn();
      }
    };
    const tm = setTimeout(() => end(fail), 10000);
    v.onloadedmetadata = () => {
      if (isFinite(v.duration))
        return end(ok);
      v.ondurationchange = () => {  // 長さ情報のない動画：終端までシークして長さを求める
        if (isFinite(v.duration))
          end(ok);
      };
      v.currentTime = 1e101;
    };
    v.onerror = () => end(fail);
    v.src = u;
  });
}
async function tvAddFile(f) {
  tvErr = '';
  if ((f.type && !/^video\//.test(f.type)) || !(f.type || /\.(mp4|mov|m4v|webm|ogv)$/i.test(f.name))) {
    tvErr = '動画ファイルを選んでください。';
    return renderTv();
  }
  if (f.size > 100e6) {
    tvErr = 'ファイルが大きすぎます。100MB以内にしてください。';
    return renderTv();
  }
  let d;
  try {
    d = await tvDuration(f);
  }
  catch (e) {
    tvErr = 'この動画は読み込めませんでした。';
    return renderTv();
  }
  if (!isFinite(d) || d < TV_MIN - .05 || d > TV_MAX + .05) {
    tvErr = '動画は' + TV_MIN + '秒〜' + TV_MAX + '秒のものを選んでください。この動画は' + (isFinite(d) ? d.toFixed(1) + '秒' : '長さ不明') + 'です。';
    return renderTv();
  }
  const it = { id: sndId(), name: f.name.replace(/\.[^.]+$/, ''), blob: f };
  tvLib.list.push(it);
  tvLib.sel = it.id;
  applyTv();
  saveTv();
  renderTv();
}
function tvCfg() {
  return { list: tvLib.list, sel: () => tvLib.sel,
    pick: u => {
      tvLib.sel = tvLib.sel === u.id ? '' : u.id;
      applyTv();
      saveTv();
      renderTv();
    },
    rename: (u, n) => {
      u.name = n;
      if (tvLib.sel === u.id)
        tvName = n;
      saveTv();
    },
    remove: u => {
      const i = tvLib.list.indexOf(u);
      if (i < 0)
        return;
      tvLib.list.splice(i, 1);
      if (tvLib.sel === u.id) {
        tvLib.sel = '';
        applyTv();
      }
      saveTv();
      renderTv();
    },
    reorder: ids => {
      reorderBy(tvLib.list, ids);
      saveTv();
    },
    add: tvAddFile, err: () => tvErr, rerender: renderTv,
    addLabel: '＋ 動画を追加', accept: 'video/*' };
}
function renderTv() {
  const box = $('tvBox');
  if (!box)
    return;
  box.innerHTML = '';
  const h = document.createElement('div');
  h.className = 'szl';
  h.textContent = 'タイトル画面の動画';
  box.append(h, sndRows(tvCfg()));
}
(async () => {
  try {
    const d = await dbGet('titleVidLib');
    if (d && Array.isArray(d.list)) {
      tvLib.list = d.list.filter(u => u && u.blob).map(u => ({ id: u.id || sndId(), name: u.name || '動画', blob: u.blob }));
      tvLib.sel = tvLib.list.some(u => u.id === d.sel) ? d.sel : '';
    }
    else {
      const o = await dbGet('titleVid'); // 旧形式（1本だけ）からの引き継ぎ
      if (o && o.blob) {
        const it = { id: sndId(), name: (o.name || '動画').replace(/\.[^.]+$/, ''), blob: o.blob };
        tvLib.list.push(it);
        tvLib.sel = it.id;
        await saveTv();
        dbDel('titleVid').catch(() => {
        });
      }
    }
    applyTv();
  }
  catch (e) {
  }
  renderTv();
})();
updTv();
// ==========================================================
// デバッグ設定
// ==========================================================

let invincible = false, wallPass = false;
function updWp() {
  const b = $('wpSet');
  b.textContent = '自分の壁貫通：' + (wallPass ? 'オン' : 'オフ');
  b.classList.toggle('on', wallPass);
}
$('wpSet').onclick = () => {
  wallPass = !wallPass;
  updWp();
};
function updInv() {
  const b = $('invSet');
  b.textContent = '無敵モード：' + (invincible ? 'オン' : 'オフ');
  b.classList.toggle('on', invincible);
}
$('invSet').onclick = () => {
  invincible = !invincible;
  updInv();
};
$('tDbg').onclick = () => {
  allDisarm();
  $('dbgMsg').textContent = '';
  $('dbgDlg').classList.add('on');
};
$('dbgClose').onclick = () => {
  allDisarm();
  $('dbgDlg').classList.remove('on');
  openSfx();
};
$('hbSet').onclick = toggleHb;
const HB_LV_NAME = ['', 'ミニ', 'ノーマル', 'ドデカ'];
function updHbLv() {
  $('hbLvSet').textContent = '弾幕の当たり判定：' + HB_LV_NAME[hbLv];
}
$('hbLvSet').onclick = () => {
  hbLv = hbLv % 3 + 1;
  updHbLv();
  dbPut('hbLv', { v: hbLv }).catch(() => {
  });
};
dbGet('hbLv').then(c => {
  if (c && c.v >= 1 && c.v <= 3) {
    hbLv = c.v;
    updHbLv();
  }
}).catch(() => {
});
dbGet('hbCfg').then(c => {
  if (c && c.on) {
    hbShow = true;
    updHb();
  }
}).catch(() => {
});
// ==========================================================
// マップ一覧・書き出し
// ==========================================================

// --- マップ一覧 ---
let mBusy = false, mArm = 0, mArmT = 0;
function updHomeName() {
}
const THUMB_R = 4.2; // サムネイルの横÷縦
function makeThumb(file) {
  return new Promise((res, rej) => {
    const fr = new FileReader();
    fr.onload = () => res(String(fr.result));
    fr.onerror = () => rej(new Error('image'));
    fr.readAsDataURL(file);
  });
}
function setThumb(d) {
  gset.img = d;
  const m = maps.find(x => x.id === curMapId);
  if (m)
    m.img = d;
  saveMap();
  saveMeta();
}
function mapSizeText(m) {
  return m.w == null || m.h == null ? '広さ：未設定' : '広さ：' + m.w + '×' + m.h;
}
let mKind = 'manage';
function renderMaps() {
  const L = $('mList'), top = L.scrollTop;
  L.innerHTML = '';
  const play = mKind === 'play';
  $('maps').querySelector('.tt').textContent = play ? 'プレイするマップ' : '作成したマップ';
  $('mNew').style.display = play ? 'none' : '';
  $('maps').classList.add('pl');
  if (!maps.length) {
    const d = document.createElement('div');
    d.style.cssText = 'text-align:center;color:#8af;font:calc(13 * var(--u)) system-ui,sans-serif;padding:calc(24 * var(--u)) calc(8 * var(--u));line-height:1.6';
    d.textContent = play ? 'マップがありません。ホームの「作成したマップ」から作ってください。' : 'マップがありません。「＋ 新しいマップ」で作れます。';
    L.appendChild(d);
  }
  maps.forEach(m => {
    const r = document.createElement('div');
    r.className = 'mrow';
    r.dataset.id = m.id;
    if (play) {
      r.className = 'mrow pc';
      r.innerHTML = '<button class="mcard" data-a="play"><div class="mimg"></div><div class="mnm"></div></button>';
      r.querySelector('.mnm').textContent = m.name;
      if (m.img)
        r.querySelector('.mimg').style.backgroundImage = 'url("' + m.img + '")';
    }
    else {
      r.className = 'mrow pc';
      r.innerHTML = '<div class="mcard mg"><button class="mimg" data-a="edit" aria-label="編集"></button><input class="mn" maxlength="20"><div class="mgb"><div class="mbs mb1"><button class="tl" data-a="dup">複製</button><button class="tl" data-a="png">PNG保存</button></div><div class="mbs mb2"><button class="tl" data-a="exp">ステージを書き出す</button><button class="tl dl" data-a="del">削除</button></div></div></div>';
      if (m.img)
        r.querySelector('.mimg').style.backgroundImage = 'url("' + m.img + '")';
      r.querySelector('.mn').value = m.name;
      const d = r.querySelector('[data-a=del]');
      if (mArm === m.id) {
        d.classList.add('arm');
        d.textContent = '本当に削除';
      }
    }
    const mi = r.querySelector('.mi');
    if (mi)
      mi.textContent = mapSizeText(m);
    L.appendChild(r);
  });
  L.scrollTop = top;
}
function mDisarm() {
  clearTimeout(mArmT);
  if (mArm) {
    mArm = 0;
    renderMaps();
  }
}
async function switchMap(id) {
  if (id === curMapId)
    return;
  await saveMap();
  const m = await dbGet('map:' + id);
  curMapId = id;
  applyMap(m);
  renderEd();
  await dbPut('curMap', id);
  updHomeName();
}
async function newMap() {
  await saveMap();
  const id = maps.reduce((a, x) => Math.max(a, x.id), 0) + 1;
  let n = maps.length + 1;
  while (maps.some(x => x.name === 'マップ' + n))
    n++;
  maps.push({ id, name: 'マップ' + n, w: DEFSZ, h: DEFSZ });
  await dbPut('map:' + id, emptyMapDoc());
  await switchMap(id);
  await saveMeta();
}
async function dupMap(id) {
  await saveMap();
  const src = maps.find(x => x.id === id);
  if (!src)
    return;
  const doc = (await dbGet('map:' + id)) || emptyMapDoc();
  const nid = maps.reduce((a, x) => Math.max(a, x.id), 0) + 1;
  maps.splice(maps.indexOf(src) + 1, 0, { id: nid, name: (src.name + ' コピー').slice(0, 20), w: src.w, h: src.h, img: src.img || '' });
  await dbPut('map:' + nid, doc);
  await saveMeta();
}
async function delMap(id) {
  const i0 = maps.findIndex(x => x.id === id);
  if (i0 < 0)
    return;
  if (id === curMapId) {
    if (maps.length > 1)
      await switchMap((maps[i0 + 1] || maps[i0 - 1]).id);
    else {
      curMapId = 0;
      applyMap(null);
      renderEd();
    }
  }
  const i = maps.findIndex(x => x.id === id);
  if (i < 0)
    return;
  maps.splice(i, 1);
  await dbDel('map:' + id);
  await saveMeta();
}
async function exportPng(id) {
  const prev = curMapId, msg = $('mMsg');
  msg.textContent = 'PNGを作成中…';
  await new Promise(r => setTimeout(r, 30));
  try {
    if (id !== curMapId)
      await switchMap(id);
    const W = AW, H = AH, name = (maps.find(x => x.id === id) || {}).name || 'map';
    const tp = Math.max(1, Math.min(TILE, Math.floor(Math.min(8192 / Math.max(W, H), Math.sqrt(16e6 / (W * H))))));
    const c = document.createElement('canvas');
    c.width = W * tp;
    c.height = H * tp;
    const g = c.getContext('2d');
    if (!g)
      throw new Error('canvas');
    g.fillStyle = '#fff';
    g.fillRect(0, 0, c.width, c.height);
    g.imageSmoothingEnabled = tp < TILE;
    g.imageSmoothingQuality = 'high';
    const pass = (a, b) => {
      for (let li = a; li <= b; li++)
        lay[li].forEach((cell, key) => {
          const x = kx(key), y = ky(key);
          if (!inMap(x, y))
            return;
          const m = imgById(cell.i);
          if (!m)
            return;
          g.drawImage(m.img, cell.x * TILE, cell.y * TILE, TILE, TILE, x * tp, y * tp, tp, tp);
        });
    };
    pass(0, UNDER - 1);
    pass(UNDER, LMAX - 1);
    const blob = await new Promise(r => c.toBlob(r, 'image/png'));
    if (!blob)
      throw new Error('blob');
    const fn = name.replace(/[\\/:*?"<>|]/g, '_') + '.png', file = new File([blob], fn, { type: 'image/png' });
    let done = false;
    if (navigator.canShare && navigator.canShare({ files: [file] })) {
      try {
        await navigator.share({ files: [file], title: name });
        done = true;
      }
      catch (e) {
        if (e && e.name === 'AbortError') {
          msg.textContent = '';
          return;
        }
      }
    }
    if (!done) {
      const u = URL.createObjectURL(blob), a = document.createElement('a');
      a.href = u;
      a.download = fn;
      document.body.appendChild(a);
      a.click();
      a.remove();
      setTimeout(() => URL.revokeObjectURL(u), 30000);
    }
    msg.textContent = 'PNGを保存しました（' + c.width + '×' + c.height + 'px' + (tp < TILE ? '・大きいマップのため縮小' : '') + '）';
  }
  catch (err) {
    console.warn(err);
    msg.textContent = 'PNGを作成できませんでした。';
  }
  finally {
    if (curMapId !== prev) {
      try {
        await switchMap(prev);
      }
      catch (e) {
      }
    }
  }
}
function blobToDataUrl(blob) {
  return new Promise((res, rej) => {
    const r = new FileReader();
    r.onload = () => res(r.result);
    r.onerror = () => rej(r.error);
    r.readAsDataURL(blob);
  });
}
function dataUrlToBlob(u) {
  const p = u.split(','), mime = (p[0].match(/:(.*?);/) || [])[1] || 'application/octet-stream', b = atob(p[1] || ''), n = b.length, a = new Uint8Array(n);
  for (let i = 0; i < n; i++)
    a[i] = b.charCodeAt(i);
  return new Blob([a], { type: mime });
}
async function safeDataUrl(blob) {
  try {
    if (!blob || !blob.size)
      return null;
    return await blobToDataUrl(blob);
  }
  catch (e) {
    return null;
  }
}
async function exportStage(id) {
  const prev = curMapId, msg = $('mMsg');
  msg.textContent = 'ステージデータを書き出し中…';
  await new Promise(r => setTimeout(r, 30));
  try {
    if (id !== curMapId)
      await switchMap(id);
    const mInfo = maps.find(x => x.id === id) || { name: 'ステージ' };
    const doc = serMap();
    const usedImgIds = new Set();
    lay.forEach(L => L.forEach(c => usedImgIds.add(c.i)));
    const expImgs = [];
    for (const m of mapImgs) {
      if (usedImgIds.has(m.id)) {
        const d = await safeDataUrl(m.blob);
        if (d)
          expImgs.push({ id: m.id, data: d });
      }
    }
    const usedSkinIds = new Set();
    if (cur >= 0 && skins[cur])
      usedSkinIds.add(sid(skins[cur]));
    if (oniSk)
      usedSkinIds.add(sid(oniSk));
    if (dmSk)
      usedSkinIds.add(sid(dmSk));
    onis.forEach(v => {
      if (v.k)
        usedSkinIds.add(v.k);
      if (v.bk)
        usedSkinIds.add(v.bk);
    });
    const expSkins = [];
    for (const s of skins) {
      if (usedSkinIds.has(sid(s))) {
        const d = await safeDataUrl(s.blob);
        if (d)
          expSkins.push({ id: sid(s), name: s.name, cat: s.cat, scale: s.scale || 1, ds: dsK(s), hb: s.hb || 0, data: d, use: (s === skins[cur] ? 1 : 0) | (s === oniSk ? 2 : 0) | (s === dmSk ? 4 : 0) });
      }
    }
    const expSnds = {};
    for (const [k] of SND_CATS) {
      const L = sndLib[k], it = L.list.find(u => u.id === L.sel);
      if (it) {
        const d = await safeDataUrl(it.blob);
        if (d)
          expSnds[k] = { id: it.id, name: it.name, data: d };
      }
    }
    const usedDmSndIds = new Set();
    if (dm.snd)
      usedDmSndIds.add(dm.snd);
    if (dm.ls)
      usedDmSndIds.add(dm.ls);
    onis.forEach(v => {
      if (v.bs)
        usedDmSndIds.add(v.bs);
      if (v.ls)
        usedDmSndIds.add(v.ls);
    });
    const expDmSnds = [];
    for (const u of dmSnds.concat(ltSnds)) {
      if (usedDmSndIds.has(u.id)) {
        const d = await safeDataUrl(u.blob);
        if (d)
          expDmSnds.push({ id: u.id, name: u.name, data: d });
      }
    }
    const payload = { app: 'aooni_maker_stage', ver: 1, name: mInfo.name, map: doc, mapImgs: expImgs, skins: expSkins, snds: expSnds, dmSnds: expDmSnds, gim: { ji: jlSave(), si: siSave(), sti: stiSave(), pi: ppiSave() } };
    const json = JSON.stringify(payload);
    const blob = new Blob([json], { type: 'application/json' });
    const fn = mInfo.name.replace(/[\\/:*?"<>|]/g, '_') + '.json';
    const u = URL.createObjectURL(blob), a = document.createElement('a');
    a.href = u;
    a.download = fn;
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(u), 30000);
    msg.textContent = 'ステージを書き出しました（' + fn + '）';
  }
  catch (err) {
    console.warn(err);
    msg.textContent = 'ステージの書き出しに失敗しました（' + (err && err.message ? err.message : '不明なエラー') + '）';
  }
  finally {
    if (curMapId !== prev) {
      try {
        await switchMap(prev);
      }
      catch (e) {
      }
    }
  }
}
$('mList').addEventListener('click', async (e) => {
  const b = e.target.closest('button[data-a]');
  if (!b || b.disabled || mBusy)
    return;
  const id = +b.closest('.mrow').dataset.id, a = b.dataset.a;
  if (a !== 'png')
    $('mMsg').textContent = '';
  if (a === 'del') {
    if (!(await confirmDel()))
      return;
  }
  mArm = 0;
  clearTimeout(mArmT);
  mBusy = true;
  try {
    if (a === 'edit') {
      await switchMap(id);
      startEdit();
      return;
    }
    if (a === 'play') {
      await switchMap(id);
      resetPlayer();
      go('play');
      return;
    }
    if (a === 'exp') {
      await exportStage(id);
      return;
    }
    if (a === 'png') {
      await exportPng(id);
      return;
    }
    if (a === 'dup')
      await dupMap(id);
    if (a === 'del')
      await delMap(id);
  }
  catch (err) {
    console.warn(err);
  }
  finally {
    mBusy = false;
  }
  renderMaps();
});
(function () {
  const L = $('mList');
  let lp = null, dr = null, timer = null, block = false;
  const others = () => [...L.querySelectorAll('.mrow')].filter(r => !dr || r !== dr.r);
  const clearMarks = () => L.querySelectorAll('.mrow').forEach(r => r.classList.remove('dropB', 'dropA'));
  const target = () => {
    const o = others();
    let idx = 0;
    for (const r of o) {
      const b = r.getBoundingClientRect();
      if (b.top + b.height / 2 < dr.py)
        idx++;
    }
    return { o, idx };
  };
  const upd = () => {
    if (!dr)
      return;
    dr.r.style.transform = 'translateY(' + (dr.py - dr.y0 + L.scrollTop - dr.st0) + 'px)';
    const { o, idx } = target();
    clearMarks();
    if (idx < o.length)
      o[idx].classList.add('dropB');
    else if (o.length)
      o[o.length - 1].classList.add('dropA');
  };
  const auto = () => {
    if (!dr)
      return;
    const b = L.getBoundingClientRect();
    if (dr.py < b.top + 50)
      L.scrollTop -= 40;
    else if (dr.py > b.bottom - 50)
      L.scrollTop += 40;
    upd();
  };
  L.addEventListener('pointerdown', e => {
    if (mKind === 'play' || dr || e.target.closest('input,.mgb'))
      return;
    const r = e.target.closest('.mrow');
    if (!r)
      return;
    lp = { id: e.pointerId, x: e.clientX, y: e.clientY, r };
    clearTimeout(timer);
    timer = setTimeout(() => {
      if (!lp)
        return;
      dr = { id: lp.id, r: lp.r, y0: lp.y, py: lp.y, st0: L.scrollTop, tick: setInterval(auto, 16) };
      dr.r.classList.add('dragging');
      if (navigator.vibrate)
        navigator.vibrate(15);
      upd();
    }, 400);
  });
  addEventListener('pointermove', e => {
    if (lp && !dr && e.pointerId === lp.id && Math.hypot(e.clientX - lp.x, e.clientY - lp.y) > 10) {
      clearTimeout(timer);
      lp = null;
      return;
    }
    if (dr && e.pointerId === dr.id) {
      dr.py = e.clientY;
      upd();
    }
  });
  L.addEventListener('touchmove', e => {
    if (dr && e.cancelable)
      e.preventDefault();
  }, { passive: false });
  const fin = async e => {
    clearTimeout(timer);
    if (e && lp && e.pointerId !== lp.id)
      return;
    lp = null;
    if (!dr)
      return;
    if (e && e.pointerId !== dr.id)
      return;
    clearInterval(dr.tick);
    const d = dr, { o, idx } = target();
    clearMarks();
    d.r.classList.remove('dragging');
    d.r.style.transform = '';
    dr = null;
    block = true;
    setTimeout(() => {
      block = false;
    }, 350);
    const ids = o.map(r => +r.dataset.id);
    ids.splice(idx, 0, +d.r.dataset.id);
    const before = maps.map(m => m.id).join();
    maps.sort((a, b) => ids.indexOf(a.id) - ids.indexOf(b.id));
    if (maps.map(m => m.id).join() !== before)
      await saveMeta();
    renderMaps();
  };
  addEventListener('pointerup', fin);
  addEventListener('pointercancel', fin);
  L.addEventListener('contextmenu', e => e.preventDefault());
  L.addEventListener('click', e => {
    if (block) {
      e.stopImmediatePropagation();
      e.preventDefault();
    }
  }, true);
})();
$('mList').addEventListener('change', e => {
  if (!e.target.classList.contains('mn'))
    return;
  const id = +e.target.closest('.mrow').dataset.id, m = maps.find(x => x.id === id);
  if (!m)
    return;
  m.name = e.target.value.trim().slice(0, 20) || m.name;
  e.target.value = m.name;
  saveMeta();
  updHomeName();
});
$('mNew').onclick = async () => {
  if (mBusy)
    return;
  mBusy = true;
  try {
    await newMap();
  }
  catch (err) {
    console.warn(err);
  }
  finally {
    mBusy = false;
  }
  renderMaps();
  $('mList').scrollTop = 1e6;
};
$('mClose').onclick = () => $('mBack').onclick();
$('mBack').onclick = () => {
  mDisarm();
  go('home');
};
$('hEdit').onclick = () => {
  mKind = 'manage';
  renderMaps();
  go('maps');
};
$('hPlay').onclick = () => {
  mKind = 'play';
  renderMaps();
  go('maps');
};
$('hSkin').onclick = () => {
  menu.classList.add('open');
  updArrows();
};
$('hSet').onclick = openSfx;
$('oRetry').onclick = () => {
  resetPlayer();
  restartBgm();
  startCountdown();
};
$('oHome').onclick = () => go('home');
// ==========================================================
// 全データ削除
// ==========================================================

// 追加したデータ（スキン・マップ・画像・音）をすべて削除
const allDel = $('allDel');
let allT = 0;
function allDisarm() {
  clearTimeout(allT);
  allDel.classList.remove('arm');
  allDel.textContent = '全データを削除';
}
allDel.onclick = async () => {
  if (!(await confirmDel('追加したデータがすべて消えます')))
    return;
  allDisarm();
  try {
    const db = await openDB();
    await new Promise((res, rej) => {
      const tx = db.transaction(STORE, 'readwrite');
      tx.objectStore(STORE).clear();
      tx.oncomplete = res;
      tx.onerror = () => rej(tx.error);
    });
    location.reload();
  }
  catch (e) {
    $('dbgMsg').textContent = '削除に失敗しました。';
  }
};
