// The page works as text and links without this file; everything here adds to it.
const $ = (s, r = document) => r.querySelector(s), $$ = (s, r = document) => [...r.querySelectorAll(s)];
const el = (tag, props = {}, ...kids) => { const n = Object.assign(document.createElement(tag), props); n.append(...kids); return n; };
const json = id => JSON.parse($('#' + id).textContent), still = matchMedia('(prefers-reduced-motion: reduce)').matches;
document.documentElement.classList.add('js');

// ---- One finding at a time: 10 seconds each, 30 after a click. It waits while someone is pointing at it, using it or reading a popup
const hero = $('.show'), names = $$('.jump button'), slides = $$('.slide'), row = $('.jump');
let now = 0, timer = 0, held = false, hover = false, focus = false, away = false, tiles = false;
// Side by side, all scenes share one height. Stacked, each has its own, so a scene changes by itself only while the tiles below it are out of sight
const wide = matchMedia('(min-width:1200px)');
function show(n) {
  now = (n + slides.length) % slides.length;
  slides.forEach((s, i) => { s.classList.toggle('on', i === now); });
  names.forEach((b, i) => { b.setAttribute('aria-selected', i === now); b.tabIndex = i === now ? 0 : -1; });
  row.scrollTo({ left: names[now].offsetLeft });
}
function plan() {
  clearTimeout(timer); timer = 0;
  if (still || hover || focus || away || (tiles && !wide.matches) || document.hidden || $('dialog').open) return;
  timer = setTimeout(() => { held = false; show(now + 1); plan(); }, +(held ? hero.dataset.hold : hero.dataset.every));
}
const hold = () => { held = true; plan(); }, pick = n => { show(n); hold(); if (!wide.matches) hero.scrollIntoView({ block: 'start' }); };
names.forEach((b, i) => { b.id = 'name-' + i; slides[i].setAttribute('role', 'tabpanel'); slides[i].setAttribute('aria-labelledby', b.id); b.setAttribute('aria-controls', slides[i].id); b.onclick = () => pick(i); });
row.onkeydown = e => { const d = { ArrowRight: 1, ArrowLeft: -1 }[e.key]; if (d) { pick(now + d); names[now].focus(); e.preventDefault(); } };
$('.slides').addEventListener('click', hold);
hero.addEventListener('pointerenter', e => { if (e.pointerType === 'mouse') { hover = true; plan(); } });
hero.addEventListener('pointerleave', () => { hover = false; plan(); });
hero.addEventListener('focusin', e => { focus = e.target.matches(':focus-visible'); plan(); });
hero.addEventListener('focusout', () => { focus = false; plan(); });
document.addEventListener('visibilitychange', plan); $('dialog').addEventListener('close', plan); $('dialog').addEventListener('toggle', plan);
new IntersectionObserver(e => { away = !e.at(-1).isIntersecting; plan(); }).observe(hero);
new IntersectionObserver(e => { tiles = e.at(-1).isIntersecting; plan(); }).observe(row); wide.addEventListener('change', plan);
show(0);

ratScene($('#rat .card'), json('data').needs);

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
  const load = () => U ??= fetch('/universe.json', { cache: 'no-cache' }).then(r => { if (!r.ok) throw r.status; return r.json(); }).catch(() => { U = null; who.replaceChildren(el('p', { textContent: 'The facts did not load. Check your connection and try again.' })); throw 0; });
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
const seen = new IntersectionObserver(es => es.forEach(e => { if (e.isIntersecting) $$('.sections a').forEach(a => a.classList.toggle('on', a.hash === '#' + e.target.id)); }), { rootMargin: '-30% 0px -65%' });
$$('.list').forEach(s => seen.observe(s));

// ---- What is Lean?
{
  const box = $('dialog'), opener = $('[data-popup]'), claim = $('.claim', box), guess = $('.guess', box), why = $('.why', box); let y0 = 0;
  const ask = () => { why.hidden = true; guess.hidden = false; claim.classList.remove('hit'); };
  $$('button', guess).forEach((b, i) => b.onclick = () => { $('h3', why).textContent = (i ? 'You’re right. ' : '') + 'Lean says: not in these films.'; guess.hidden = true; why.hidden = false; claim.classList.add('hit'); why.focus({ preventScroll: true }); });
  opener.setAttribute('role', 'button'); opener.setAttribute('aria-haspopup', 'dialog');
  opener.onclick = e => { e.preventDefault(); y0 = scrollY; ask(); box.showModal(); box.scrollTop = 0; };
  opener.onkeydown = e => { if (e.key === ' ') { e.preventDefault(); opener.click(); } };
  const restore = () => { if (box.open) return; opener.focus({ preventScroll: true }); scrollTo({ top: y0, behavior: 'instant' }); };
  const shut = () => { box.close(); restore(); };
  // The page behind stays put while its scrollbar stays visible, so opening the popup moves nothing
  let y = 0; const keep = e => { const up = (e.deltaY ?? y - e.touches[0].clientY) < 0; if (e.touches) y = e.touches[0].clientY; if (!e.ctrlKey && (!box.contains(e.target) || (up ? box.scrollTop <= 0 : box.scrollTop + box.clientHeight >= box.scrollHeight - 1))) e.preventDefault(); };
  box.addEventListener('touchstart', e => { y = e.touches[0].clientY; }, { passive: true }); for (const t of ['wheel', 'touchmove']) box.addEventListener(t, keep, { passive: false });
  addEventListener('scroll', () => { if (box.open && scrollY !== y0) scrollTo({ top: y0, behavior: 'instant' }); });
  $('.x', box).onclick = shut;
  box.onclick = e => { const r = box.getBoundingClientRect(); if (e.target === box && (e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom)) shut(); };
  box.oncancel = e => { e.preventDefault(); shut(); }; // Escape
}
