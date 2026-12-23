// The rat's page: 13 panels and a bolt that runs from one to the next. Pressing a panel removes that event and all that depend on it.
const narrow = matchMedia('(max-width:719px)');
const TALE = ['ratFreesScott', 'scottSuggestsTimeTravel', 'timeHeist', 'steveReturnsStones', 'steveStaysWithPeggy', 'loki2012Escapes', 'lokiMeetsTVA', 'lokiBecomesGod', 'lokiSendsSteveTo828', 'doomsReactorExplodes', 'doomWantsRevenge', 'doomTakesLokisHeart', 'multiverseCollapses'];
/* `q` is the corners of each panel; the page is black, so the gaps are the gutters. `at` is where a panel's number sits, above its left corner.
   `way` is the bolt's path to the next number. Rows read left to right, and the bolt comes back through the upper lane of the gutter */
const PAGE = {
  wide: { w: 708, h: 457, bar: 48, bar1: 34, q: [[[18, 18], [240, 18], [240, 439], [18, 439]], [[254, 36], [357, 36], [353, 149], [254, 149]], [[367, 36], [464, 36], [468, 149], [363, 149]], [[475, 36], [580, 36], [576, 149], [479, 149]], [[591, 36], [690, 36], [690, 149], [587, 149]], [[254, 181], [353, 181], [357, 294], [254, 294]], [[363, 181], [468, 181], [464, 294], [367, 294]], [[479, 181], [576, 181], [580, 294], [475, 294]], [[587, 181], [690, 181], [690, 294], [591, 294]], [[254, 326], [357, 326], [353, 439], [254, 439]], [[367, 326], [464, 326], [468, 439], [363, 439]], [[475, 326], [580, 326], [576, 439], [479, 439]], [[591, 326], [690, 326], [690, 439], [587, 439]]],
    at: [[36, 422], [272, 25], [385, 25], [493, 25], [609, 25], [272, 170], [381, 170], [497, 170], [605, 170], [272, 315], [385, 315], [493, 315], [609, 315]],
    way: [[[215, 322], [244, 290], [247, 60]], [], [], [], [[699, 25], [699, 158], [272, 158]], [], [], [], [[699, 170], [699, 303], [272, 303]], [], [], []] },
  slim: { w: 400, h: 1002, bar: 56, bar1: 36, q: [[[18, 18], [382, 18], [382, 332], [18, 332]], [[18, 364], [135, 364], [131, 495], [18, 495]], [[145, 364], [255, 364], [259, 495], [141, 495]], [[265, 364], [382, 364], [382, 495], [269, 495]], [[18, 527], [131, 527], [135, 658], [18, 658]], [[141, 527], [259, 527], [255, 658], [145, 658]], [[269, 527], [382, 527], [382, 658], [265, 658]], [[18, 690], [135, 690], [131, 821], [18, 821]], [[145, 690], [255, 690], [259, 821], [141, 821]], [[265, 690], [382, 690], [382, 821], [269, 821]], [[18, 853], [131, 853], [135, 984], [18, 984]], [[141, 853], [259, 853], [255, 984], [145, 984]], [[269, 853], [382, 853], [382, 984], [265, 984]]],
    at: [[36, 314], [36, 353], [163, 353], [283, 353], [36, 516], [159, 516], [287, 516], [36, 679], [163, 679], [283, 679], [36, 842], [159, 842], [287, 842]],
    way: [[[384, 228], [391, 250], [391, 341], [36, 341]], [], [], [[391, 353], [391, 504], [36, 504]], [], [], [[391, 516], [391, 667], [36, 667]], [], [], [[391, 679], [391, 830], [36, 830]], [], []] } };
const f1 = n => Math.round(n * 10) / 10;
let seed; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
/* a jagged line through the points */
const zig = (P, j, step) => { const o = [P[0]]; for (let i = 1; i < P.length; i++) { const a = P[i - 1], b = P[i], L = Math.hypot(b[0] - a[0], b[1] - a[1]), n = Math.max(2, Math.round(L / step)); for (let k = 1; k < n; k++) { const s = (k % 2 ? 1 : -1) * j * (.25 + rnd() * 1.15), t = (k + (rnd() - .5) * .75) / n; o.push([a[0] + (b[0] - a[0]) * t - (b[1] - a[1]) / L * s, a[1] + (b[1] - a[1]) * t + (b[0] - a[0]) / L * s]); } o.push(b); } return 'M' + o.map(a => a.map(f1).join(' ')).join('L'); };
const bolt = (P, w) => { const d = zig(P, w * .66, w * 3.4), m = (k, c) => `<path class="${c}" d="${d}" stroke-width="${f1(w * k)}"/>`; return m(1.65, 'edge') + m(1, 'gold') + m(.42, 'core'); };
function ratScene(card, needs) {
  const page = card.querySelector('.page'), panels = [...page.querySelectorAll('.ev')], over = page.querySelector('svg'), state = card.querySelector('.state'), ask = state.textContent; let cut = null;
  const fallen = start => { const out = new Set([start]); for (const k of TALE) if (needs[k].some(n => out.has(n))) out.add(k); return out; };
  function build() {
    const G = narrow.matches ? PAGE.slim : PAGE.wide, r = 11;
    panels.forEach((n, i) => { const P = G.q[i], x0 = Math.min(P[0][0], P[3][0]), x1 = Math.max(P[1][0], P[2][0]), y0 = P[0][1], y1 = P[2][1], w = x1 - x0, h = y1 - y0, u = v => f1(v / G.w * 1000) / 10 + 'cqw';
      Object.assign(n.style, { left: x0 / G.w * 100 + '%', top: y0 / G.h * 100 + '%', width: w / G.w * 100 + '%', height: h / G.h * 100 + '%', clipPath: `polygon(${P.map(([x, y]) => `${f1((x - x0) / w * 1000) / 10}% ${(y - y0) / h * 100}%`)})` });
      n.style.setProperty('--bar', (i ? G.bar : G.bar1) / h * 100 + '%'); n.lastElementChild.style.padding = `0 ${u(x1 - P[2][0])} 0 ${u(P[3][0] - x0 + (i ? 1 : 36))}`; });
    seed = 5; page.style.aspectRatio = G.w + '/' + G.h; over.setAttribute('viewBox', `0 0 ${G.w} ${G.h}`);
    over.innerHTML = G.way.map((via, j) => `<g class="lk" data-to="${j + 1}">${bolt(j ? [G.at[j], ...via, G.at[j + 1]] : [...via, G.at[1]], j ? 3.6 : 6)}</g>`).join('') + TALE.map((k, i) => { const [x, y] = G.at[i]; return `<g class="nm" data-k="${k}"><circle cx="${x}" cy="${y}" r="${r}"/><text x="${x}" y="${y + r * .44}" font-size="14" text-anchor="middle">${i + 1}</text></g>`; }).join('');
    paint();
  }
  function paint() {
    const out = cut ? fallen(cut) : new Set(), t0 = TALE.indexOf(cut), end = TALE.findLastIndex(k => !out.has(k)), wait = i => (cut ? Math.max(0, i - t0) * .11 : i * .05) + 's', left = TALE.length - out.size;
    page.querySelectorAll('.ev,.nm').forEach(n => { const k = n.dataset.k, i = TALE.indexOf(k); n.classList.toggle('dark', out.has(k)); n.style.setProperty('--w', wait(i)); if (n.matches('.nm')) return; n.setAttribute('aria-pressed', k === cut); n.setAttribute('aria-label', `${i + 1}. ${n.lastElementChild.textContent}. ${k === cut ? 'Put it back' : 'Remove it'}`); });
    /* the bolt reaches as far as the last event that still happens */
    over.querySelectorAll('.lk').forEach(n => { n.style.setProperty('--w', wait(+n.dataset.to)); n.classList.toggle('dead', !left || +n.dataset.to > end); });
    state.textContent = !cut ? ask : left ? `Without event ${t0 + 1}, ${left} of the 13 still happen.` : 'Without the rat, none of the 13 happens.';
  }
  panels.forEach(n => n.onclick = () => { cut = cut === n.dataset.k ? null : n.dataset.k; paint(); }); narrow.addEventListener('change', build); build();
}
