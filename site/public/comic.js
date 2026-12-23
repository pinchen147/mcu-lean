// The five pictures on the stage. The art is in the page as ordinary images with live lettering; this file adds what moves:
// the year badge, Play again, and the rat's page, where a bolt runs from panel to panel.
const Comic = (() => {
const narrow = matchMedia('(max-width:760px)');
const again = el => { el.classList.remove('play'); void el.getBoundingClientRect(); el.classList.add('play'); };
/* a picture that shakes once, and says in words what it shows */
const replay = text => (stage, _, say) => { const next = () => { again(stage); say(text); }; stage.onclick = next; return { next }; };

/* ---------- Tony's birthday: the badge sets a year and both captions answer ---------- */
function birthday(stage, _, say) {
  let y = null, turn = 0; const dial = stage.querySelector('.dial'), [a, b] = stage.querySelectorAll('.cap b');
  function set(k) {
    if (k < 1966 || k > 1973) return; turn += Math.sign(k - (y ?? k - 1)) || 1; y = k; const born = y < 1970, wrong = y < 1968 || y > 1969, If = `If born in ${y}, he `, no = y > 1969 ? `is ${1983 - y} at most.` : `is at least ${1982 - y}.`;
    a.textContent = If + (born ? 'is already alive.' : 'is not born yet.'); b.textContent = If + (wrong ? no : 'can be 14.'); a.classList.toggle('no', born); b.classList.toggle('no', wrong);
    dial.querySelector('strong').textContent = y; dial.style.setProperty('--turn', turn * 45 + 'deg');
    const t = `Born in ${y}: ${born ? 'he is already alive in 1970, which contradicts Endgame' : 'Endgame fits'}, and ${wrong ? `he ${no.slice(0, -1)} in 1983, which contradicts Iron Man 3` : 'Iron Man 3 fits'}.`; dial.setAttribute('aria-valuenow', y); dial.setAttribute('aria-valuetext', t); say(t, 'Next year');
  }
  const next = () => set(y === null ? 1969 : y === 1973 ? 1966 : y + 1);
  dial.onclick = next; dial.onkeydown = e => { const k = { ArrowRight: 1, ArrowUp: 1, ArrowLeft: -1, ArrowDown: -1 }[e.key]; if (k) { e.preventDefault(); set(y ? y + k : 1969); } };
  return { next };
}

/* ---------- The rat: one button, one bolt, 13 panels ---------- */
const TALE = ['ratFreesScott', 'scottSuggestsTimeTravel', 'timeHeist', 'steveReturnsStones', 'steveStaysWithPeggy', 'loki2012Escapes', 'lokiMeetsTVA', 'lokiBecomesGod', 'lokiSendsSteveTo828', 'doomsReactorExplodes', 'doomWantsRevenge', 'doomTakesLokisHeart', 'multiverseCollapses'];
/* `q` is the corners of each panel; the page is black, so the gaps are the gutters. `at` is where a panel's number sits, above its left corner.
   `way` is the bolt's path to the next number. Rows read left to right, and the bolt comes back through the upper lane of the gutter */
const PAGE = {
  wide: { w: 1056, h: 550, bar: 44, bar1: 42, q: [[[10, 10], [376, 10], [346, 540], [10, 540]], [[398, 24], [544, 24], [537, 168], [390, 168]], [[560, 24], [694, 24], [702, 168], [553, 168]], [[710, 24], [856, 24], [849, 168], [718, 168]], [[872, 24], [1032, 24], [1032, 168], [865, 168]], [[388, 208], [530, 208], [538, 352], [380, 352]], [[546, 208], [692, 208], [684, 352], [554, 352]], [[708, 208], [850, 208], [858, 352], [700, 352]], [[866, 208], [1032, 208], [1032, 352], [874, 352]], [[378, 392], [536, 392], [528, 540], [370, 540]], [[552, 392], [694, 392], [700, 540], [544, 540]], [[710, 392], [842, 392], [834, 540], [716, 540]], [[858, 392], [1032, 392], [1032, 540], [850, 540]]],
    at: [[34, 519], [398, 14], [560, 14], [710, 14], [872, 14], [404, 198], [562, 198], [724, 198], [882, 198], [394, 382], [568, 382], [726, 382], [874, 382]],
    way: [[[346, 398], [362, 340], [372, 210], [380, 110], [388, 14]], [], [], [], [[1044, 14], [1044, 178], [404, 178]], [], [], [], [[1044, 198], [1044, 362], [394, 362]], [], [], []] },
  slim: { w: 390, h: 1604, bar: 40, bar1: 46, q: [[[16, 8], [374, 8], [374, 524], [16, 524]], [[16, 562], [196, 562], [190, 706], [16, 706]], [[210, 562], [374, 562], [374, 706], [204, 706]], [[16, 740], [190, 740], [196, 884], [16, 884]], [[204, 740], [374, 740], [374, 884], [210, 884]], [[16, 918], [186, 918], [180, 1062], [16, 1062]], [[200, 918], [374, 918], [374, 1062], [194, 1062]], [[16, 1096], [180, 1096], [186, 1240], [16, 1240]], [[194, 1096], [374, 1096], [374, 1240], [200, 1240]], [[16, 1274], [196, 1274], [190, 1418], [16, 1418]], [[210, 1274], [374, 1274], [374, 1418], [204, 1418]], [[16, 1452], [184, 1452], [176, 1596], [16, 1596]], [[198, 1452], [374, 1452], [374, 1596], [190, 1596]]],
    at: [[34, 501], [32, 551], [226, 551], [32, 729], [220, 729], [32, 907], [216, 907], [32, 1085], [210, 1085], [32, 1263], [226, 1263], [32, 1441], [214, 1441]],
    way: [[[352, 392], [382, 412], [382, 533], [32, 533]], [], [[382, 551], [382, 715], [32, 715]], [], [[382, 729], [382, 893], [32, 893]], [], [[382, 907], [382, 1071], [32, 1071]], [], [[382, 1085], [382, 1249], [32, 1249]], [], [[382, 1263], [382, 1427], [32, 1427]], []] } };
const f1 = n => Math.round(n * 10) / 10;
let seed; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
/* a jagged line through the points */
const zig = (P, j, step) => { const o = [P[0]]; for (let i = 1; i < P.length; i++) { const a = P[i - 1], b = P[i], L = Math.hypot(b[0] - a[0], b[1] - a[1]), n = Math.max(2, Math.round(L / step)); for (let k = 1; k < n; k++) { const s = (k % 2 ? 1 : -1) * j * (.25 + rnd() * 1.15), t = (k + (rnd() - .5) * .75) / n; o.push([a[0] + (b[0] - a[0]) * t - (b[1] - a[1]) / L * s, a[1] + (b[1] - a[1]) * t + (b[0] - a[0]) / L * s]); } o.push(b); } return 'M' + o.map(a => a.map(f1).join(' ')).join('L'); };
const bolt = (P, w) => { const d = zig(P, w * .66, w * 3.4), m = (k, col, x = '') => `<path d="${d}" fill="none" stroke="${col}" stroke-width="${f1(w * k)}" stroke-linejoin="miter" stroke-miterlimit="6" ${x}/>`; return m(2.6, '#ffd200', 'opacity=".22"') + m(1.65, '#0b0920') + m(1, '#ffd200') + m(.42, '#fffdf0'); };
function ratScene(stage, data, say) {
  const page = stage.querySelector('.page'), panels = [...page.querySelectorAll('.ev')], over = page.querySelector('svg'), box = stage.parentElement, ghost = box.querySelector('.ghost'), rat = TALE[0]; let cut = null;
  const name = k => page.querySelector(`[data-k=${k}] span`).textContent, plain = { src: ghost.firstChild.src, w: ghost.firstChild.width, h: ghost.firstChild.height };
  function build() {
    const slim = narrow.matches, G = slim ? PAGE.slim : PAGE.wide, r = slim ? 11 : 12;
    panels.forEach((n, i) => { const P = G.q[i], x0 = Math.min(P[0][0], P[3][0]), x1 = Math.max(P[1][0], P[2][0]), y0 = P[0][1], y1 = P[2][1], w = x1 - x0, h = y1 - y0, u = v => f1(v / G.w * 1000) / 10 + 'cqw';
      Object.assign(n.style, { left: x0 / G.w * 100 + '%', top: y0 / G.h * 100 + '%', width: w / G.w * 100 + '%', height: h / G.h * 100 + '%', clipPath: `polygon(${P.map(([x, y]) => `${f1((x - x0) / w * 1000) / 10}% ${(y - y0) / h * 100}%`)})` });
      n.style.setProperty('--bar', (i ? G.bar : G.bar1) / h * 100 + '%'); n.lastElementChild.style.padding = `0 ${u(x1 - P[2][0] + (slim ? 12 : 2))} 0 ${u(P[3][0] - x0 + (i ? slim ? 9 : 12 : 44))}`; });
    seed = 5; over.setAttribute('viewBox', `0 0 ${G.w} ${G.h}`);
    over.innerHTML = G.way.map((via, j) => `<g class="lk" data-to="${j + 1}">${bolt(j ? [G.at[j], ...via, G.at[j + 1]] : [...via, G.at[1]], j ? slim ? 3.6 : 4.4 : slim ? 6 : 11)}</g>`).join('') + TALE.map((k, i) => { const [x, y] = G.at[i]; return `<g class="nm" data-k="${k}"><circle cx="${x}" cy="${y}" r="${r}"/><text x="${x}" y="${y + r * .44}" font-size="${slim ? 14 : 15}" text-anchor="middle">${i + 1}</text></g>`; }).join('');
    paint();
  }
  function paint() {
    const out = cut ? window.fallen(cut) : new Set(), t0 = TALE.indexOf(cut), end = TALE.findLastIndex(k => !out.has(k)), wait = i => (cut ? Math.max(0, i - t0) * .11 : i * .05) + 's', left = TALE.length - out.size;
    page.querySelectorAll('.ev,.nm').forEach(n => { const k = n.dataset.k, i = TALE.indexOf(k); n.classList.toggle('dark', out.has(k)); n.style.setProperty('--w', wait(i)); if (n.matches('.nm')) return; n.setAttribute('aria-pressed', k === cut); n.setAttribute('aria-label', `${i + 1}. ${name(k)}. ${k === cut ? 'Put it back' : 'Take it away'}`); });
    /* the bolt reaches as far as the last event that still happens */
    over.querySelectorAll('.lk').forEach(n => { n.style.setProperty('--w', wait(+n.dataset.to)); n.classList.toggle('dead', cut === rat || +n.dataset.to > end); });
    page.classList.toggle('quiet', cut === rat);
    const other = cut && cut !== rat, img = other ? page.querySelector(`[data-k=${cut}] img`) : null; ghost.classList.toggle('event', !!other); Object.assign(ghost.firstChild, other ? { src: img.src, width: 480, height: 320 } : { src: plain.src, width: plain.w, height: plain.h });
    box.querySelector('.cut').textContent = other ? `If “${name(cut)}” never happens` : 'If the rat never frees Scott'; box.querySelector('.left').textContent = cut ? left : 0; return left;
  }
  function pull(k) { cut = k; const left = paint(); say(cut ? `${left} of the 13 events still happen. The multiverse does not collapse.` : 'All 13 events happen.', cut ? 'Put it back' : 'Remove the rat'); }
  panels.forEach(n => n.onclick = () => pull(cut === n.dataset.k ? null : n.dataset.k)); narrow.addEventListener('change', build); build();
  return { next: () => pull(cut ? null : rat) };
}
return { tony: birthday, rat: ratScene,
  cube: replay('The same glowing cube twice. Before 1942, it is on SHIELD’s shelf. In 1945 or later, a claw lifts it from the sea floor.'),
  call: replay('Age of Ultron: “We did it. The job is finished.” Ragnarok: “We don’t know where Ultron’s headed ...”'),
  steve: replay('Four hats on an empty bench, one for each answer that still fits the films.') };
})();
