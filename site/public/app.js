// The page works as text and links without this file; everything here adds to it.
const $ = (s, r = document) => r.querySelector(s), $$ = (s, r = document) => [...r.querySelectorAll(s)];
const el = (tag, props = {}, ...kids) => { const n = Object.assign(document.createElement(tag), props); n.append(...kids); return n; };
const json = id => JSON.parse($('#' + id).textContent), still = matchMedia('(prefers-reduced-motion: reduce)').matches;
document.documentElement.classList.add('js');

// ---- One finding at a time
const names = $$('.names button'), slides = $$('.slide'), dots = $('.dots'), pause = $('.pause'); let now = 0, timer;
slides.forEach(() => dots.append(el('i')));
function show(n) {
  now = (n + slides.length) % slides.length;
  slides.forEach((s, i) => { s.classList.toggle('on', i === now); dots.children[i].classList.toggle('on', i === now); });
  names.forEach((b, i) => { b.setAttribute('aria-selected', i === now); b.tabIndex = i === now ? 0 : -1; });
  const b = names[now], row = b.parentNode; row.scrollTo({ left: b.offsetLeft - row.offsetLeft - 20 });
}
function run(on) { clearInterval(timer); timer = on ? setInterval(() => document.hidden || $('dialog').open || show(now + 1), 8000) : 0; pause.textContent = on ? 'Pause' : 'Play'; }
names.forEach((b, i) => { b.id = 'name-' + i; slides[i].setAttribute('role', 'tabpanel'); slides[i].setAttribute('aria-labelledby', b.id); b.setAttribute('aria-controls', slides[i].id); b.onclick = () => { run(false); show(i); }; });
$('.names').onkeydown = e => { const d = { ArrowRight: 1, ArrowLeft: -1 }[e.key]; if (d) { run(false); show(now + d); names[now].focus(); e.preventDefault(); } };
for (const ev of ['pointerdown', 'focusin', 'input']) $('.slides').addEventListener(ev, () => run(false));
pause.onclick = () => run(!timer); show(0); run(!still);

// ---- Tony: each film allows some birth years, and no year is in both
{
  const root = $('#tony'), input = $('input', root), [end, im3] = $$('.half', root);
  const draw = () => {
    const y = +input.value, okEnd = y >= 1970, okIm = y === 1968 || y === 1969, candles = 1983 - y;
    $('output', root).textContent = y; end.classList.toggle('no', !okEnd); im3.classList.toggle('no', !okIm);
    $('svg', end).innerHTML = `<g class="ln"><path d="M40 70h120l-14 34H54zM52 118q48 14 96 0M60 104l-8 14M140 104l8 14M40 70q0-44 48-44v44"/>${okEnd ? '' : `<circle cx="112" cy="50" r="13"/><path d="M107 48v1M117 48v1M108 55q4 4 8 0M124 70q2-14 16-14 14 0 16 14"/>`}</g>`;
    $('svg', im3).innerHTML = `<g class="ln"><path d="M24 118h152M36 118V72h128v46M36 90q16 12 32 0t32 0 32 0 32 0"/>${Array.from({ length: candles }, (_, i) => { const x = 100 + (i - (candles - 1) / 2) * 8; return `<path d="M${x} 72V52M${x} 45v-3"/>`; }).join('')}</g>`;
    $('.res', end).textContent = okEnd ? 'Fits' : 'Already born'; $('.res', im3).textContent = okIm ? 'Fits' : `He is ${candles - 1} or ${candles}`;
    for (const h of [end, im3]) $('.res', h).classList.toggle('bad', h.classList.contains('no'));
  };
  input.oninput = draw; draw();
}

// ---- Tesseract: a 70-year bar that never fits a 67-year gap
{
  const root = $('#cube'), input = $('input', root), at = y => (y - 1934) / 90 * 100;
  $('.mk.a', root).style.left = at(1945) + '%'; $('.mk.b', root).style.right = 100 - at(2012) + '%';
  $('.ax', root).innerHTML = [1940, 1960, 1980, 2000, 2020].map(y => `<span style="left:${at(y)}%">${y}</span>`).join('');
  const draw = () => {
    const y = +input.value, early = Math.max(0, 1945 - y), late = Math.max(0, y + 70 - 2012), bar = $('.bar', root);
    bar.style.left = at(y) + '%'; bar.style.width = at(y + 70) - at(y) + '%'; $('.l', bar).style.width = early / 70 * 100 + '%'; $('.r', bar).style.width = late / 70 * 100 + '%';
    const r = $('.res', root); r.classList.add('bad');
    r.textContent = [early && `starts ${early} year${early > 1 ? 's' : ''} before he found it`, late && `ends ${late} year${late > 1 ? 's' : ''} too late`].filter(Boolean).join(', ').replace(/^./, c => c.toUpperCase());
  };
  input.oninput = draw; draw();
}

// ---- The call
$('#call .act').onclick = e => { const on = $('#call .calls').classList.toggle('replayed'); e.target.textContent = on ? 'Hide the replay' : 'Replay it in Ragnarok'; };

// ---- The rat: what falls is worked out from `needs` in Rat.lean
{
  const { needs, events } = json('data'), svg = $('.chain'), order = Object.keys(needs), root = $('#rat');
  const place = { ratFreesScott: [190, 0, 'Rat frees Scott'], scottSuggestsTimeTravel: [190, 1, 'Scott has an idea'], timeHeist: [190, 2, 'The Time Heist'], steveReturnsStones: [92, 3, 'Steve returns Stones'], steveStaysWithPeggy: [92, 4, 'Steve stays with Peggy'],
    loki2012Escapes: [288, 3, '2012 Loki escapes'], lokiMeetsTVA: [288, 4, 'Loki meets the TVA'], lokiBecomesGod: [288, 5, 'Loki becomes a god'], lokiSendsSteveTo828: [92, 5, 'Loki moves Steve'], doomsReactorExplodes: [92, 6, 'Doom’s reactor blows'],
    doomWantsRevenge: [92, 7, 'Doom wants revenge'], doomTakesLokisHeart: [190, 8, 'Doom takes Loki’s heart'], multiverseCollapses: [190, 9, 'The multiverse collapses'] };
  const Y = r => r * 46 + 2, NS = 'http://www.w3.org/2000/svg', make = (t, a) => { const n = document.createElementNS(NS, t); for (const k in a) n.setAttribute(k, a[k]); return n; };
  const links = [], nodes = {}; let cut = null;
  for (const k of order) for (const n of needs[k]) { const [x1, r1] = place[n], [x2, r2] = place[k], y = Y(r2) - 7, l = make('path', { d: `M${x1} ${Y(r1) + 32}V${y}H${x2}V${Y(r2)}` }); links.push([k, l]); svg.append(l); }
  for (const k of order) {
    const [x, r, t] = place[k], w = x === 190 ? 200 : 180, g = make('g', { role: 'button', tabindex: 0, 'aria-label': 'Remove: ' + events[k] }), txt = make('text', { x, y: Y(r) + 22 }); txt.textContent = t;
    g.append(make('rect', { x: x - w / 2, y: Y(r), width: w, height: 32 }), txt); nodes[k] = g; svg.append(g);
    g.onclick = () => remove(cut === k ? null : k); g.onkeydown = e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); g.onclick(); } };
  }
  window.fallen = start => { const out = new Set([start]); for (const k of order) if (needs[k].some(n => out.has(n))) out.add(k); return out; };
  function remove(k) {
    cut = k; const out = k ? window.fallen(k) : new Set();
    for (const n of order) { nodes[n].classList.toggle('cut', n === k); nodes[n].classList.toggle('down', out.has(n) && n !== k); nodes[n].setAttribute('aria-pressed', n === k); }
    for (const [n, l] of links) l.classList.toggle('down', out.has(n));
    const r = $('.res', root), left = order.length - out.size; r.classList.toggle('bad', !!k);
    r.textContent = !k ? 'All 13 events happen.' : left ? `${left} still happen${left === 1 ? 's' : ''}. Doomsday does not.` : 'Nothing happens. No Doomsday.';
    $('.act', root).textContent = k ? 'Put it back' : 'Remove the rat';
  }
  $('.act', root).onclick = () => remove(cut ? null : order[0]);
  $('.copy', root).onclick = async e => { try { await navigator.clipboard.writeText($('pre', root).textContent); e.target.textContent = 'Copied'; } catch { getSelection().selectAllChildren($('pre', root)); e.target.textContent = 'Selected'; } };
}

// ---- The old Steve: four answers
{
  const root = $('#steve'), buttons = $$('.answers button', root), man = '<circle cx="0" cy="-30" r="8"/><path d="M0 -22V-6H14V8M0 -14l10 6"/>', bench = '<path d="M376 78h74M384 78v18M442 78v18M376 60h74"/>';
  const A = [['He gets off Battleworld. Endgame showed how his story ends, seven years early.', 'M20 70H180V170H280V70H370', 'Battleworld', 1], ['Nobody erased him, despite Loki’s warning. So staying could work, and Doom’s family may have died for nothing.', 'M20 170H300V70H370', 'A past where he stayed', 1],
    ['He lived a long life elsewhere. If that hurt nobody, Loki could have picked that universe instead of Doom’s.', 'M20 120H140V170H300V70H370', 'A different universe', 1], ['Sam got the shield from an impostor.', 'M330 40l0 0', 'No Steve reaches the bench', 0]];
  const pick = i => { buttons.forEach((b, n) => b.setAttribute('aria-pressed', n === i)); const [t, d, l, steve] = A[i]; $('.res', root).textContent = t;
    $('.route', root).innerHTML = `<svg viewBox="0 0 470 210" aria-hidden="true"><g class="ln"><path stroke="#E1E4EA" d="M20 70H370M20 170H370"/><path stroke-width="3" d="${d}"/>${bench}<g transform="translate(412 70)" ${steve ? '' : 'stroke-dasharray="3 4"'}>${man}</g></g><text x="20" y="56">Our universe</text><text x="20" y="196">${l}</text></svg>`; };
  buttons.forEach((b, i) => b.onclick = () => pick(i)); pick(0);
}

// ---- Rows with filters, search and pages: the same for clashes and films
function list(section, size) {
  const box = $('.rows', section), all = [...box.children], search = $('.tools input', section), filters = $$('.filters button', section), pager = $('.pager', section); let tag = '', page = 0;
  const hits = () => { const w = search.value.toLowerCase().replace(/'/g, '’').split(/\s+/).filter(Boolean); return [...box.children].filter(r => (!tag || r.dataset.tag.split(' ').includes(tag)) && w.every(x => r.dataset.text.includes(x))); };
  function draw() {
    const h = hits(), pages = Math.max(1, Math.ceil(h.length / size)); page = Math.min(page, pages - 1); const on = new Set(h.slice(page * size, page * size + size));
    for (const r of all) r.hidden = !on.has(r);
    $('.none', section).hidden = h.length > 0; filters.forEach(b => b.setAttribute('aria-pressed', b.dataset.f === tag));
    const go = (d, t, l) => { const b = el('button', { type: 'button', textContent: t, disabled: page + d < 0 || page + d >= pages, onclick: () => { page += d; draw(); $('.tools', section).scrollIntoView({ block: 'start' }); } }); b.setAttribute('aria-label', l); return b; };
    pager.replaceChildren(go(-1, '←', 'Previous page'), el('span', { textContent: `${page + 1} / ${pages} (${h.length})` }), go(1, '→', 'Next page'));
  }
  filters.forEach(b => b.onclick = () => { tag = b.dataset.f; page = 0; draw(); }); search.oninput = () => { page = 0; draw(); }; draw();
  return { draw, reveal(row) { tag = ''; search.value = ''; page = Math.floor([...box.children].indexOf(row) / size); draw(); } };
}
const clashes = list($('#clashes'), 12), films = list($('#films'), 12);
$$('#films thead button').forEach((b, i) => b.onclick = () => {
  const th = b.parentNode, up = th.getAttribute('aria-sort') === (i ? 'descending' : 'ascending') ? (i ? 1 : -1) : (i ? -1 : 1), body = $('#films tbody');
  $$('#films thead th').forEach(t => t.removeAttribute('aria-sort')); th.setAttribute('aria-sort', up > 0 ? 'ascending' : 'descending');
  [...body.children].sort((a, c) => up * (a.children[i].dataset.v - c.children[i].dataset.v) || a.children[0].dataset.v - c.children[0].dataset.v).forEach(r => body.append(r)); films.draw();
});
function openHash() { const t = location.hash.length > 1 && document.getElementById(location.hash.slice(1)); if (!t || t.tagName !== 'DETAILS') return; if (t.matches('.row')) clashes.reveal(t); t.open = true; t.scrollIntoView({ block: 'start', behavior: 'instant' }); }
addEventListener('hashchange', openHash); openHash();
document.addEventListener('click', e => { const a = e.target.closest('a[href^="#"]'); if (a && a.getAttribute('href') === location.hash) setTimeout(openHash); });

// ---- Look someone up
{
  const input = $('#lookup input'), hits = $('#hits'), who = $('#who'); let U, found = [], at = 0;
  const load = () => U ??= fetch('/universe.json').then(r => { if (!r.ok) throw r.status; return r.json(); }).catch(() => { U = null; who.replaceChildren(el('p', { textContent: 'The facts did not load. Check your connection and try again.' })); throw 0; });
  const close = () => { hits.hidden = true; input.setAttribute('aria-expanded', false); input.removeAttribute('aria-activedescendant'); };
  const mark = () => { [...hits.children].forEach((li, i) => { li.setAttribute('aria-selected', i === at); if (i === at) { li.scrollIntoView({ block: 'nearest' }); input.setAttribute('aria-activedescendant', li.id); } }); };
  const count = (u, p) => p[1].reduce((n, i) => n + u.things[i].length, 0);
  async function suggest() {
    const u = await load(), q = input.value.trim().toLowerCase().replace(/'/g, '’'); if (!q) return close();
    const score = p => { const n = p[0].toLowerCase(); return n.startsWith(q) ? 2 : n.includes(' ' + q) ? 1 : n.includes(q) ? 0 : -1; };
    found = u.people.map(p => [score(p), count(u, p), p]).filter(x => x[0] >= 0).sort((a, b) => (b[0] > 0) - (a[0] > 0) || b[1] - a[1]).slice(0, 30); at = 0;
    hits.replaceChildren(...(found.length ? found.map(([, n, p], i) => { const li = el('li', { id: 'hit-' + i, onpointerdown: e => { e.preventDefault(); choose(p[0]); } }, p[0], el('span', { textContent: `${n} fact${n > 1 ? 's' : ''}` })); li.setAttribute('role', 'option'); return li; }) : [el('li', { textContent: 'Nobody by that name was logged.' })]));
    hits.hidden = false; input.setAttribute('aria-expanded', true); if (found.length) mark();
  }
  async function choose(name) {
    const u = await load(), p = u.people.find(x => x[0] === name), by = new Map(); if (!p) return;
    for (const i of p[1]) for (const f of u.things[i]) { if (!by.has(f[0])) by.set(f[0], []); by.get(f[0]).push(f); }
    const order = [...by.keys()].sort((a, b) => a - b), n = count(u, p), bad = new Set(p[1].flatMap(i => u.things[i].map(f => f[4]).filter(x => x > 0))).size;
    const strip = el('div', { className: 'strip' }, ...u.films.map((f, i) => { const c = el('i'); if (by.has(i + 1)) { const a = el('a', { href: '#in-' + (i + 1), className: by.get(i + 1).some(x => x[4] > 0) ? 'c' : '' }); a.setAttribute('aria-label', f); c.append(a); } return c; }));
    who.replaceChildren(el('h3', { textContent: name }), el('p', { textContent: `${n} fact${n > 1 ? 's' : ''} in ${order.length} film${order.length > 1 ? 's' : ''}. ${bad ? `${bad} clash${bad > 1 ? 'es' : ''}, in red.` : 'No clashes.'}` }), strip, el('div', { className: 'ends' }, el('span', { textContent: 'Iron Man, 2008' }), el('span', { textContent: 'Loki series' })),
      ...order.map(k => el('div', { className: 'film', id: 'in-' + k }, el('h4', { textContent: u.films[k - 1] }), el('ul', {}, ...by.get(k).map(f => el('li', {}, f[4] > 0 ? el('a', { href: '#clash-' + f[4], className: 'bad', textContent: f[1] }) : el('b', { textContent: f[1] }), el('small', { textContent: `${f[2]} ${f[3]}` })))))));
    input.value = ''; close(); $$('.chips button').forEach(b => b.setAttribute('aria-pressed', b.textContent === name));
  }
  input.oninput = suggest; input.onfocus = () => { load(); if (input.value) suggest(); }; input.onblur = close;
  input.onkeydown = e => { if (e.key === 'Escape') return close(); if (hits.hidden || !found.length) return; const d = { ArrowDown: 1, ArrowUp: -1 }[e.key]; if (d) { at = (at + d + found.length) % found.length; mark(); e.preventDefault(); } else if (e.key === 'Enter') { choose(found[at][2][0]); e.preventDefault(); } };
  for (const n of ['Tony Stark', 'Thor', 'Loki', 'Natasha Romanoff', 'Tesseract', 'Mjolnir']) { const b = el('button', { type: 'button', textContent: n, onclick: () => choose(n) }); b.setAttribute('aria-pressed', false); $('.chips').append(b); }
  window.choose = choose; new IntersectionObserver((e, o) => { if (e[0].isIntersecting) { o.disconnect(); who.childElementCount && $('h3', who) || choose('Tony Stark').catch(() => {}); } }, { rootMargin: '600px' }).observe($('#lookup'));
}

// ---- Which section is on screen
const seen = new IntersectionObserver(es => es.forEach(e => { if (e.isIntersecting) $$('.tabs a').forEach(a => a.classList.toggle('on', a.hash === '#' + e.target.id)); }), { rootMargin: '-30% 0px -65%' });
$$('.list').forEach(s => seen.observe(s));

// ---- What is Lean?
{
  const box = $('dialog'), opener = $('[data-popup]'), accepted = json('refusals'), years = $('.years', box), res = $('.res', box), prove = $('.act', box); let y0 = 0;
  for (const y of Object.keys(accepted)) years.append(el('button', { type: 'button', textContent: y, onclick: e => { e.target.classList.add('tried'); const im = y === '1968' || y === '1969'; res.textContent = `${y} breaks ${im ? 'Endgame' : 'Iron Man 3'}. ${accepted[y] ? '' : 'Lean refuses it.'}`; } }));
  prove.onclick = () => { $('.line', box).classList.add('done'); $$('button', years).forEach(b => b.classList.add('tried')); res.textContent = 'No year fits both films. Lean checked the proof.'; };
  opener.setAttribute('role', 'button'); opener.setAttribute('aria-haspopup', 'dialog');
  opener.onclick = e => { e.preventDefault(); y0 = scrollY; box.showModal(); box.scrollTop = 0; document.documentElement.classList.add('locked'); };
  opener.onkeydown = e => { if (e.key === ' ') { e.preventDefault(); opener.click(); } };
  const restore = () => { if (box.open) return; document.documentElement.classList.remove('locked'); opener.focus({ preventScroll: true }); scrollTo({ top: y0, behavior: 'instant' }); };
  const shut = () => { box.close(); restore(); };
  $('.x', box).onclick = shut;
  box.onclick = e => { const r = box.getBoundingClientRect(); if (e.target === box && (e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom)) shut(); };
  box.oncancel = e => { e.preventDefault(); shut(); }; // Escape
}
