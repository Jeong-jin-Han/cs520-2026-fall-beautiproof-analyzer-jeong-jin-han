// Records docs/demo/demo.mp4: --grade → block report → live editor (Lean answers) → My tactics.
// Everything on screen is the real tool: the terminal shows the real --grade output, the pages are
// the real report and the real editor served by editor/serve.py. Waits for Lean are shown, not cut.
//   node smoke/video.mjs        (needs lake build, google-chrome, ffmpeg)
import { spawn, execFileSync, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const TMP = path.join(ROOT, 'tmp', 'video');
const OUT = path.join(ROOT, 'docs', 'demo', 'demo.mp4');
const LENGTH = 88;   // seconds: the docs quote it ("88 s"), so the end card absorbs the variance in Lean's waits
const W = 1152, H = 720, DPR = 1.5, EPORT = 8812, DPORT = 9333, FPS = 15;
const sleep = ms => new Promise(r => setTimeout(r, ms));
const esc = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
fs.rmSync(TMP, { recursive: true, force: true });
fs.mkdirSync(TMP, { recursive: true });

// ---------- the real --grade run shown in the terminal scene ----------
const BIN = path.join(ROOT, '.lake/build/bin/beautiproof');
const grade = spawnSync(BIN, ['smoke/fixtures/Pairs.lean', '--grade', '--only', 'even_add_messy'], { cwd: ROOT, encoding: 'utf8' });
const src = fs.readFileSync(path.join(ROOT, 'smoke/fixtures/Pairs.lean'), 'utf8').split('\n');
const at = src.findIndex(l => l.startsWith('theorem even_add_messy'));
const proof = src.slice(at, at + 2);

// ---------- processes: live editor server, headless Chrome ----------
const procs = [];
// the editor writes into its file: give it a copy (the fixture's goals, plus one finished proof
// whose steps the saved tactic will replace)
const LIVE_FILE = path.join(TMP, 'Editor.lean');
fs.writeFileSync(LIVE_FILE, fs.readFileSync(path.join(ROOT, 'smoke/fixtures/Editor.lean'), 'utf8').trimEnd() +
  '\n\ntheorem even_six : Even 6 := by\n  apply Even.ss\n  apply Even.ss\n  apply Even.ss\n  apply Even.zero\n');
const srv = spawn('python3', [path.join(ROOT, 'editor/serve.py'), LIVE_FILE, '--port', String(EPORT)],
  { cwd: ROOT, stdio: 'ignore' });
procs.push(srv);
const chrome = spawn('google-chrome', ['--headless=new', '--disable-gpu', '--no-sandbox', '--hide-scrollbars',
  `--remote-debugging-port=${DPORT}`, `--user-data-dir=${fs.mkdtempSync(path.join(os.tmpdir(), 'bp-video-'))}`, `--window-size=${W},${H}`, 'about:blank'],
  { stdio: 'ignore' });
procs.push(chrome);
const stop = () => procs.forEach(p => { try { p.kill(); } catch {} });
process.on('exit', stop);

async function until(f, what, ms = 90000) {
  for (const t0 = Date.now(); Date.now() - t0 < ms; await sleep(300)) {
    try { const v = await f(); if (v) return v; } catch {}
  }
  throw new Error('timed out: ' + what);
}
const target = await until(async () => (await (await fetch(`http://127.0.0.1:${DPORT}/json/list`)).json()).find(t => t.type === 'page'), 'chrome');
await until(async () => (await fetch(`http://127.0.0.1:${EPORT}/`)).ok, 'editor/serve.py');

// ---------- a small DevTools client ----------
const sock = new WebSocket(target.webSocketDebuggerUrl);
await new Promise((r, j) => { sock.onopen = r; sock.onerror = j; });
let seq = 0;
const pending = new Map(), events = [];
sock.onmessage = e => {
  const m = JSON.parse(e.data);
  if (m.id && pending.has(m.id)) { pending.get(m.id)(m); pending.delete(m.id); } else events.forEach(f => f(m));
};
const send = (method, params = {}) => new Promise((res, rej) => {
  const id = ++seq;
  pending.set(id, m => m.error ? rej(new Error(method + ': ' + m.error.message)) : res(m.result));
  sock.send(JSON.stringify({ id, method, params }));
});
const js = async expr => {
  const r = await send('Runtime.evaluate', { expression: expr, awaitPromise: true, returnByValue: true });
  if (r.exceptionDetails) throw new Error(expr.slice(0, 80) + ' → ' + (r.exceptionDetails.exception?.description || r.exceptionDetails.text));
  return r.result.value;
};
await send('Page.enable');
await send('Emulation.setDeviceMetricsOverride', { width: W, height: H, deviceScaleFactor: DPR, mobile: false });

// caption bar, a drawn cursor and a click ring: headless screenshots show no real cursor
const OVERLAY = `(() => {
  if (window.__bp) return;
  const st = document.createElement('style');
  st.textContent = '#__cap{position:fixed;left:0;right:0;bottom:0;z-index:2147483646;pointer-events:none;background:rgba(17,17,17,.9);color:#fff;'
    + 'font:600 22px/1.4 "Noto Sans KR","Noto Sans CJK KR",system-ui,sans-serif;padding:12px 32px 11px;text-align:center;word-break:keep-all;text-wrap:balance}'
    + '#__cap small{display:block;font:400 15px/1.35 system-ui,sans-serif;color:#d4d4d4;margin-top:1px;text-wrap:balance}'
    + 'body{padding-bottom:120px!important}aside .card{max-height:calc(100vh - 2rem - 112px)!important}'
    + '#__cur{position:fixed;z-index:2147483647;left:-60px;top:-60px;pointer-events:none}'
    + '#__ring{position:fixed;z-index:2147483645;width:36px;height:36px;border-radius:50%;border:3px solid #ea580c;background:rgba(234,88,12,.15);'
    + 'left:-90px;top:-90px;pointer-events:none}';
  document.head.appendChild(st);
  const add = (id, html) => { const d = document.createElement('div'); d.id = id; d.innerHTML = html || ''; document.body.appendChild(d); return d; };
  const cap = add('__cap'), ring = add('__ring');
  const cur = add('__cur', '<svg width="24" height="24" viewBox="0 0 24 24"><path d="M3 2 L3 19 L7.6 14.6 L10.8 21.6 L13.8 20.3 L10.6 13.4 L17 13.4 Z" fill="#111" stroke="#fff" stroke-width="1.5" stroke-linejoin="round"/></svg>');
  cap.style.display = 'none';
  window.__bp = {
    cap(ko, en) { cap.innerHTML = ko.replaceAll('\\n', '<br>') + (en ? '<small>' + en + '</small>' : ''); cap.style.display = ko ? 'block' : 'none'; },
    at(x, y) { cur.style.left = x + 'px'; cur.style.top = y + 'px'; },
    ring(x, y) { ring.style.left = (x - 18) + 'px'; ring.style.top = (y - 18) + 'px'; },
  };
})()`;

// ---------- frames: each screenshot is held for a given time ----------
const frames = [];
let cx = W * 0.6, cy = H * 0.55;
async function shot(sec) {
  const { data } = await send('Page.captureScreenshot', { format: 'png' });
  const f = path.join(TMP, `f${String(frames.length).padStart(4, '0')}.png`);
  fs.writeFileSync(f, Buffer.from(data, 'base64'));
  frames.push([f, sec]);
}
const hold = sec => shot(sec);
async function go(url) {
  const loaded = new Promise(r => { const f = m => { if (m.method === 'Page.loadEventFired') { events.splice(events.indexOf(f), 1); r(); } }; events.push(f); });
  await send('Page.navigate', { url });
  await loaded;
  await js(`new Promise(r => setTimeout(r, 900))`);   // KaTeX renders after load
  await js(OVERLAY);
  await js(`__bp.at(${cx}, ${cy})`);
}
const cap = (ko, en) => js(`__bp.cap(${JSON.stringify(ko)}, ${JSON.stringify(en)})`);   // captions always sit at the bottom
async function scrollEl(sel, to, sec = 0.5) {   // scroll a panel, filmed frame by frame
  const s = JSON.stringify(sel);
  const [from, max] = await js(`(() => { const e = document.querySelector(${s}); return [e.scrollTop, e.scrollHeight - e.clientHeight]; })()`);
  const end = Math.min(to, max), n = Math.max(4, Math.round(sec * FPS));
  for (let i = 1; i <= n; i++) {
    const k = i / n, e = k < 0.5 ? 2 * k * k : 1 - (-2 * k + 2) ** 2 / 2;
    await js(`document.querySelector(${s}).scrollTop = ${from + (end - from) * e}`);
    await shot(1 / FPS);
  }
}
async function box(sel) {
  return js(`(() => { const e = document.querySelector(${JSON.stringify(sel)}); if (!e) return null;
    const r = e.getBoundingClientRect(); return [r.left + Math.min(r.width / 2, 70), r.top + Math.min(r.height / 2, 18)]; })()`);
}
async function show(sel, block = 'center') {
  await js(`document.querySelector(${JSON.stringify(sel)}).scrollIntoView({block: '${block}'}); if ('${block}' === 'start') scrollBy(0, -14)`);
}
async function moveTo(x, y, sec = 0.7, extra = '') {
  const n = Math.max(4, Math.round(sec * FPS)), x0 = cx, y0 = cy;
  for (let i = 1; i <= n; i++) {
    const k = i / n, e = k < 0.5 ? 2 * k * k : 1 - (-2 * k + 2) ** 2 / 2;
    cx = x0 + (x - x0) * e; cy = y0 + (y - y0) * e;
    await js(`__bp.at(${cx}, ${cy}); ${extra.replaceAll('$X', cx).replaceAll('$Y', cy)}`);
    await shot(1 / FPS);
  }
}
async function click(sel, settle = 300) {
  const p = await box(sel);
  if (!p) throw new Error('nothing to click: ' + sel);
  await moveTo(p[0], p[1]);
  await js(`__bp.ring(${p[0]}, ${p[1]})`);
  await shot(0.15);
  for (const type of ['mousePressed', 'mouseReleased'])
    await send('Input.dispatchMouseEvent', { type, x: p[0], y: p[1], button: 'left', clickCount: 1 });
  await sleep(settle);
  await js(`__bp.ring(-99, -99)`);
}
// HTML5 drag and drop: a ghost follows the cursor, then the page gets a real drop event
async function drag(fromSel, toSel) {
  const a = await box(fromSel), b = await box(toSel);
  await moveTo(a[0], a[1]);
  await js(`(() => { const s = document.querySelector(${JSON.stringify(fromSel)}), g = s.cloneNode(true); g.id = '__ghost';
    Object.assign(g.style, {position: 'fixed', zIndex: 2147483644, opacity: .9, pointerEvents: 'none', margin: 0, width: s.offsetWidth + 'px',
      left: '${a[0]}px', top: '${a[1]}px', transform: 'translate(-40%, -40%) rotate(-2deg)', boxShadow: '0 8px 20px rgba(0,0,0,.2)'});
    document.body.appendChild(g); })()`);
  await shot(0.2);
  await moveTo(b[0], b[1], 1.0, `__ghost.style.left = '$Xpx'; __ghost.style.top = '$Ypx';
    document.querySelector(${JSON.stringify(toSel)}).classList.toggle('over', Math.hypot($X - ${b[0]}, $Y - ${b[1]}) < 160);`);
  await shot(0.3);
  await js(`(() => { const s = document.querySelector(${JSON.stringify(fromSel)}), sl = document.querySelector(${JSON.stringify(toSel)});
    const dt = new DataTransfer(); dt.setData('text/plain', 'i' + s.dataset.i);
    sl.dispatchEvent(new DragEvent('drop', {bubbles: true, cancelable: true, dataTransfer: dt})); __ghost.remove(); })()`);
  await sleep(300);
}
async function type(text) {
  for (const ch of text) { await send('Input.insertText', { text: ch }); await shot(0.18); }
}
async function waitLean(t) {             // the live editor asks Lean; keep filming in real time
  const t0 = Date.now();
  for (;;) {
    const msg = await js(`(document.querySelectorAll('#ws > .card')[${t}].querySelector('.msg') || {}).textContent || ''`);
    if (msg && msg !== 'asking Lean…') return [(Date.now() - t0) / 1000, msg];
    const t1 = Date.now();
    await shot(0.25);
    if (Date.now() - t1 < 250) await sleep(250 - (Date.now() - t1));   // a frame per quarter second of real time
    if (Date.now() - t0 > 60000) throw new Error('Lean did not answer');
  }
}

// ---------- scene 0: title ----------
const page = (name, body, css = '') => {
  const f = path.join(TMP, name);
  fs.writeFileSync(f, `<!doctype html><html><head><meta charset="utf-8"><style>
    body{margin:0;height:100vh;font-family:"Noto Sans KR","Noto Sans CJK KR",system-ui,sans-serif}${css}</style></head><body>${body}</body></html>`);
  return 'file://' + f;
};
await go(page('title.html', `<div class="c"><h1>BeautiProof</h1><p>커널은 증명이 맞는지 본다.<br>우리는 사람이 따라갈 수 있는지 본다.</p>
  <small>The kernel checks that a proof is correct. We check that a person can follow it.</small></div>`,
  `body{display:grid;place-items:center;background:#111;color:#fff;text-align:center}h1{font-size:64px;margin:0 0 18px;letter-spacing:-1px}
   p{font-size:30px;line-height:1.5;margin:0 0 18px}small{font-size:18px;color:#bbb}`));
await js(`__bp.at(-99, -99)`);
await hold(3.2);

// ---------- scene 1: the block report — the contrast first ----------
await go('file://' + path.join(ROOT, 'docs/demo/pairs.html'));
await show('#even_add_clean', 'start');
await js(`scrollBy(0, -20)`);
await cap('보고서: 같은 정리의 두 증명을 블록으로 그린다', 'The report: two proofs of the same theorem, drawn as blocks');
await hold(2.2);
await click('#even_add_clean details.case summary', 500);
await cap('위 증명은 ss 경우의 결정(식 바꾸기, Even.ss 적용)이 블록으로 보인다', 'Above: the decision in case ss is spelled out in blocks');
await hold(3.2);
await moveTo(...(await box('#even_add_messy .warn')));
await cap('아래 증명은 같은 결정이 자동화 속에 숨었다: ⚠ hidden · case ss', 'Below: the same decision is buried in automation');
await hold(3.6);

// ---------- scene 2: the grader ----------
const out = grade.stdout.trimEnd().split('\n').map(l => {
  const e = esc(l);
  return /hiddenCases|"verdict"|hiddenDecisions/.test(l) ? `<mark>${e}</mark>` : e;
}).join('\n');
const steps = [
  ['cmd', 'sed -n ' + (at + 1) + ',' + (at + 2) + 'p smoke/fixtures/Pairs.lean'],
  ['out', proof.map(esc).join('\n')],
  ['cmd', 'beautiproof smoke/fixtures/Pairs.lean --grade --only even_add_messy'],
  ['out', out],
  ['cmd', 'echo $?'],
  ['out', String(grade.status)]];
const term = `<div class="t"><div class="bar"><i></i><i></i><i></i></div><pre id="p"></pre></div>`;
await go(page('term.html', term, `body{background:#e9e9ea;display:grid;place-items:start center}
  .t{margin-top:18px;width:min(1110px,96vw);background:#1e1e1e;border-radius:10px;box-shadow:0 10px 30px rgba(0,0,0,.25);overflow:hidden}
  .bar{height:28px;background:#323233;display:flex;gap:8px;align-items:center;padding-left:12px}.bar i{width:12px;height:12px;border-radius:50%;background:#ff5f57}
  .bar i+i{background:#febc2e}.bar i+i+i{background:#28c840}
  pre{margin:0;padding:14px 18px 120px;color:#e6e6e6;font:13px/1.42 "DejaVu Sans Mono",ui-monospace,monospace;white-space:pre-wrap;min-height:560px}
  b{color:#7ee787;font-weight:400} mark{background:#5a4a00;color:#ffe58a}`));
await js(`__bp.at(-99, -99)`);
await cap('채점기: 결정을 숨긴 한 줄짜리 증명', 'The grader on a one-line proof that buries a decision');
let shown = '';
const put = html => js(`document.getElementById('p').innerHTML = ${JSON.stringify(html)}`);
for (const [kind, text] of steps) {
  if (kind === 'cmd') {
    for (let i = 0; i <= text.length; i += 3) { await put(shown + '<b>$</b> ' + esc(text.slice(0, i)) + '▌'); await shot(1 / FPS); }
    shown += '<b>$</b> ' + esc(text) + '\n';
    await put(shown); await hold(0.4);
  } else {
    shown += text + '\n';
    await put(shown);
    if (text === out) {
      await hold(1.2);
      await cap('--grade: 숨은 결정 1개, 숨은 경우 ss와 그 경우가 쓴 보조정리를 증명 항에서 읽어 알려 준다',
        '--grade names the buried case (ss) and what its proof term uses: Nat.add_right_comm, Even.ss');
      await hold(4.5);
    } else await hold(1.4);
  }
}
await cap('종료 코드 1: 숨은 결정이 있다. 채점기는 1이면 감점이나 조교 검토로, 3(믿을 수 없는 파일)이면 따로 본다',
  'Exit 1: something is hidden; an autograder can deduct points or send it to a TA (exit 3 would mean an untrusted file)');
await hold(3.0);

// ---------- scene 3: the live editor ----------
await js(`localStorage.removeItem('beautiproof.lib')`).catch(() => {});
await go(`http://127.0.0.1:${EPORT}/`);
await js(`localStorage.removeItem('beautiproof.lib'); LIB = []; renderLib()`);
const card = name => js(`[...document.querySelectorAll('#ws > .card h2')].findIndex(h => h.textContent === ${JSON.stringify(name)})`);
const t4 = await card('even_four');
await show(`#ws > .card:nth-child(${t4 + 1})`, 'start');
await cap('편집기: 빈 칸(sorry)을 고르면, Lean이 먼저 적용해 본 블록만 추천한다', 'The editor: pick an empty slot; Lean has already tried every suggested block');
await click(`.slot[data-t="${t4}"]`, 400);
await hold(2.4);
await cap('★ 블록을 빈 칸으로 끌어다 놓는다', 'Drag the ★ block into the slot');
await drag('#pal .blk:first-child', `.slot[data-t="${t4}"]`);
await hold(1.0);
for (let i = 0; i < 4; i++) {
  const open = await js(`!!document.querySelector('.slot[data-t="${t4}"]')`);
  if (!open) break;
  await cap('남은 칸도 ★를 따라 채운다 (클릭해도 된다)', 'Follow ★ for the rest (a click works too)');
  await click('#pal .blk:first-child', 350);
}
await cap('모든 목표가 닫혔다. 아래 Lean 코드가 편집기가 쓴 증명이고, 이 코드도 --grade를 통과한다',
  'Every goal is closed; the Lean below is what the editor wrote, and it passes --grade');
await moveTo(...(await box(`#ws > .card:nth-child(${t4 + 1}) .status`)));
await hold(3.6);

const te = await card('exists_even');
await show(`#ws > .card:nth-child(${te + 1})`, 'start');
await cap('증인은 직접 고른다: "exists ▢" 블록을 놓고 LaTeX으로 적는다', 'You choose the witness: place "exists ▢" and type it in LaTeX');
await click(`.slot[data-t="${te}"]`, 400);
await hold(1.2);
const ex = await js(`focus ? focus.node.suggs.findIndex(s => s.input && s.shape === 'exists') : -1`);
if (ex < 0) throw new Error('no exists block');
await click(`#pal .blk[data-i="${ex}"]`, 400);
await click(`#ws > .card:nth-child(${te + 1}) input.tex`, 200);
await type('0');
await cap('Enter를 누르면 LaTeX을 Lean 항으로 옮겨 로컬 서버의 Lean이 바로 검사한다', 'Enter: the LaTeX becomes a Lean term and Lean checks it on the local server');
await hold(0.8);
await send('Input.dispatchKeyEvent', { type: 'keyDown', key: 'Enter', code: 'Enter', windowsVirtualKeyCode: 13, text: '\r', unmodifiedText: '\r' });
await send('Input.dispatchKeyEvent', { type: 'keyUp', key: 'Enter', code: 'Enter', windowsVirtualKeyCode: 13 });
await sleep(150);
if (!(await js(`(document.querySelectorAll('#ws > .card')[${te}].querySelector('.msg') || {}).textContent || ''`)))
  await js(`document.querySelector('#ws > .card:nth-child(${te + 1}) input.tex').dispatchEvent(new Event('change', {bubbles: true}))`);
const [secs, msg] = await waitLean(te);
console.log(`Lean answered in ${secs.toFixed(1)} s: ${msg}`);
await cap(`Lean이 다음 목표를 돌려줬다 (${secs.toFixed(1)}초). 남은 칸은 ★로 끝낸다`, `Lean returned the next goal (${secs.toFixed(1)} s); ★ finishes the rest`);
await hold(2.0);
for (let i = 0; i < 4; i++) {
  if (!(await js(`!!document.querySelector('.slot[data-t="${te}"]')`))) break;
  await click('#pal .blk:first-child', 350);
}
await moveTo(...(await box(`#ws > .card:nth-child(${te + 1}) .status`)));
await hold(2.4);

// ---------- scene 4: into the file — save the proof, save the tactic, export ----------
async function filmUntil(done, step = 0.5, ms = 120000, speed = 2) {   // a wait for Lean, shown at 2× and labelled so
  await js(`(() => { let b = document.getElementById('__ff'); if (!b) { b = document.createElement('div'); b.id = '__ff';
    Object.assign(b.style, {position: 'fixed', right: '14px', top: '14px', zIndex: 2147483647, background: '#111', color: '#fff',
      font: '600 15px/1.2 system-ui, sans-serif', padding: '6px 10px', borderRadius: '6px'}); document.body.appendChild(b); }
    b.textContent = '⏩ ${speed}× · Lean re-checks the file'; b.style.display = 'block'; })()`);
  try {
    for (const t0 = Date.now(); Date.now() - t0 < ms; ) {
      const t1 = Date.now();
      if (await done()) return (Date.now() - t0) / 1000;
      try { await shot(step / speed); } catch {}
      const left = step * 1000 - (Date.now() - t1);
      if (left > 0) await sleep(left);
    }
    throw new Error('timed out while filming');
  } finally {
    await js(`(document.getElementById('__ff') || {style: {}}).style.display = 'none'`);
  }
}
await show(`#ws > .card:nth-child(${t4 + 1})`, 'start');
await cap('반복되는 블록 묶음은 ☆로 "내 전술"에 저장한다', 'Save a run of blocks to My tactics with ☆');
await click(`.save[data-t="${t4}"][data-p="r"]`, 400);
await hold(1.6);
await cap('💾 블록으로 만든 증명을 파일에 저장한다. Lean이 다시 검사한 뒤에만 쓴다', '💾 saves the proof into the file, but only after Lean re-checks it');
await click(`[data-savefile="${t4}"]`, 300);
const msgOf = t => `(document.querySelectorAll('#ws > .card')[${t}].querySelector('.msg') || {}).textContent || ''`;
const saveSecs = await filmUntil(async () => (await js(msgOf(t4))).startsWith('✓'));
console.log(`saved in ${saveSecs.toFixed(1)} s`);
await hold(1.4);
await show(`#ws > .card:nth-child(${te + 1})`, 'start');
await cap('다른 정리의 블록은 그대로 남는다. exists_even도 저장한다', 'The other theorems keep their blocks; save exists_even too');
await click(`[data-savefile="${te}"]`, 300);
const save2 = await filmUntil(async () => (await js(msgOf(te))).startsWith('✓'));
console.log(`saved again in ${save2.toFixed(1)} s`);
await hold(1.4);
// a caption that needs two lines is broken by hand where the sense breaks, into two lines of about the same length
await cap('내보내기: 전술을 파일에 매크로로 쓰고, 같은 단계가 이어진 곳을 모두 바꾼다\n파일에 미리 있던 even_six도 같은 단계를 써서 함께 바뀐다',
  'Export writes the tactic into the file as a macro and replaces every run of its steps; even_six, already in the file, uses the same steps');
await hold(3.0);
await click('#export', 300);
const exportSecs = await filmUntil(async () => js(`!!document.querySelector('#exportBox .done, #exportBox .open')`));
console.log(`exported in ${exportSecs.toFixed(1)} s`);
await cap('Lean이 다시 검사했다: 명제는 그대로, 증명은 여전히 블록 증명. 바꿀 때마다 시각을 붙인 백업이 남는다',
  'Lean re-checked the file: statements unchanged, no block proof lost; every write keeps a timestamped backup');
await scrollEl('aside .card', 1e6);              // the result and its diff, above the caption
await moveTo(...(await box('#exportBox pre.diff')));
await hold(2.4);
await scrollEl('#exportBox pre.diff', 1e6);      // the diff's last hunk: even_six
await hold(2.4);

// ---------- end card ----------
await go(page('end.html', `<div class="c"><h1>BeautiProof</h1>
  <p><code>beautiproof File.lean --grade</code> · <code>--html</code> · <code>--editor</code> · <code>python3 editor/serve.py File.lean</code></p>
  <p class="s">숨은 결정의 수 하나로 채점기 · 보고서 · 편집기 · 자동 수정을 움직인다<br><span class="e">One number, the count of hidden decisions, drives the grader, the report, the editor and the rewrites</span></p>
  <small>github.com/Jeong-jin-Han/cs520-2026-fall-beautiproof-analyzer-jeong-jin-han</small></div>`,
  `body{display:grid;place-items:center;background:#111;color:#fff;text-align:center}h1{font-size:52px;margin:0 0 22px}
   p{font-size:21px;margin:0 0 16px}code{background:#2a2a2a;border-radius:5px;padding:2px 8px;font-size:18px}.s{font-size:24px;margin:26px 0;line-height:1.5}.e{font-size:17px;color:#cfcfcf}
   small{font-size:17px;color:#aaa}`));
await js(`__bp.at(-99, -99)`);
await hold(Math.max(3.0, LENGTH - frames.reduce((t, [, d]) => t + d, 0)));

// ---------- encode ----------
stop();
const list = frames.map(([f, d]) => `file '${f}'\nduration ${d.toFixed(4)}`).join('\n') + `\nfile '${frames.at(-1)[0]}'\n`;
fs.writeFileSync(path.join(TMP, 'list.txt'), list);
execFileSync('ffmpeg', ['-y', '-loglevel', 'error', '-f', 'concat', '-safe', '0', '-i', path.join(TMP, 'list.txt'),
  '-vf', 'fps=30,format=yuv420p', '-c:v', 'libx264', '-preset', 'slow', '-crf', '24', '-tune', 'stillimage',
  '-movflags', '+faststart', OUT]);
const total = frames.reduce((a, [, d]) => a + d, 0);
console.log(`${OUT}  ${frames.length} frames, ${total.toFixed(1)} s, ${(fs.statSync(OUT).size / 1e6).toFixed(2)} MB`);
process.exit(0);
