"""Checks the built site against the ledger and the proofs. Usage: python3 site/build.py && python3 site/test.py"""
import json, os, re, html, subprocess, sys
S = os.path.dirname(os.path.abspath(__file__)); R = os.path.dirname(S); sys.dont_write_bytecode = True; sys.path.insert(0, R)
import build as ledger
P = S + '/public'
page = open(P + '/index.html').read(); U = json.load(open(P + '/universe.json')); bad = []; n = 0
def ok(name, got, want):
    global n; n += 1
    if got != want: bad.append(f'{name}: got {got}, want {want}')

# Counts, against the page and the raw ledger
raw = sum(1 for f in os.listdir(R + '/facts') if re.fullmatch(r'[A-H]\.jsonl', f) for l in open(f'{R}/facts/{f}') if l.strip())
rows = re.findall(r'<details class="row" id="(clash-\d+)" data-tag="(\w+)"', page)
shown = sum(map(len, U['things'])); blip = sum(f[3] == 'Our note' for t in U['things'] for f in t)
ok('facts', shown, 1653); ok('facts files, plus the nine later additions and the returns after the Blip', raw + len(ledger.EXTRA) + blip, shown); ok('things', len(U['things']), 1273); ok('clashes', len(rows), 87); ok('unexplained', sum(t == 'open' for _, t in rows), 5)
ok('unexplained come first', [t for _, t in rows[:5]], ['open'] * 5); films = page[page.index('id="films"'):page.index('id="method"')]; ok('films', films.count('<th scope="row"'), 39); ok('names', len(U['people']), 650)
ok('every thing has one name', sorted(i for _, x in U['people'] for i in x), list(range(1273)))
for t, k in re.findall(r'data-f="(\w+)"[^>]*>[^<]* <span>(\d+)</span>', page[page.index('id="clashes"'):page.index('id="lookup"')]): ok('filter ' + t, sum(x == t for _, x in rows), int(k))
ok('facts per film add up', sum(int(x) for x in re.findall(r'</th><td data-v="(\d+)"', films)) + int(re.search(r'series Loki: (\d+) facts', films)[1]), shown)

# The rat: the page's own rule for what falls, against `needs` read afresh from Rat.lean, for all 13 removals
src = open(R + '/Rat.lean').read(); body = src[src.index('def needs'):src.index('inductive Happens')]
needs = {m[1]: re.findall(r'\w+', m[2]) for m in re.finditer(r'\| (\w+) => \[(.*?)\]', body)}
data = json.loads(re.search(r'id="data">(.*?)</script>', page)[1]); js = open(P + '/app.js').read(); fn = re.search(r'window\.fallen = (.*?);\n', js)[1]
got = json.loads(subprocess.run(['node', '-e', f'const needs={json.dumps(data["needs"])},data={{needs}},order=Object.keys(needs),f={fn};console.log(JSON.stringify(Object.fromEntries(order.map(k=>[k,[...f(k)].sort()]))))'], capture_output=True, text=True, check=True).stdout)
def happens(cut):
    done = set()
    while new := {e for e, ns in needs.items() if e != cut and e not in done and set(ns) <= done}: done |= new
    return done
ok('events', len(needs), 13)
for k in needs: ok('without ' + k, got[k], sorted(set(needs) - happens(k))); ok('Doomsday without ' + k, 'multiverseCollapses' in got[k], True)

# The popup's claim is the theorem in TonyBirthday.lean
ok('theorem behind the popup', 'theorem no_birthday' in open(R + '/TonyBirthday.lean').read(), True)

# The comic page: the bolt stays in the gutters, meets the numbers in order, and the words are the proof's events
comic = open(P + '/comic.js').read()
geo = json.loads(subprocess.run(['node', '-e', comic[comic.index('const PAGE = '):comic.index('function ratScene')] + 'console.log(JSON.stringify(PAGE))'], capture_output=True, text=True, check=True).stdout)
def inside(x, y, q): return all((b[0] - a[0]) * (y - a[1]) - (b[1] - a[1]) * (x - a[0]) > 0 for a, b in zip(q, q[1:] + q[:1]))
for name, g in geo.items():
    ok(name + ' panels, numbers and bolts', (len(g['q']), len(g['at']), len(g['way'])), (13, 13, 12)); hit = []
    for i, via in enumerate(g['way'][1:], 1):
        pts = [g['at'][i], *via, g['at'][i + 1]]
        for a, b in zip(pts, pts[1:]):
            for k in range(101):
                x, y = (a[0] + (b[0] - a[0]) * k / 100, a[1] + (b[1] - a[1]) * k / 100); hit += [i for q in g['q'] if inside(x, y, q)]
    ok(name + ' bolt crosses no panel', hit, [])
ok('events on the comic page', re.findall(r"'(\w+)'", re.search(r'const TALE = \[(.*?)\]', comic)[1]), list(needs))
ok('five tiles, five findings', (len(re.findall('<button role="tab"', page)), page.count('<article class="slide"')), (5, 5))
ok('the 13 events are counted from the proof', page.count('of the 13 events above happen'), 2)

for name, g in geo.items():
    lanes = {}
    for i, (x, y) in enumerate(g['at'][1:], 2): lanes.setdefault(y // 30, []).append((i, x))
    ok(name + ' rows read left to right', [r for r in lanes.values() if r != sorted(r) or [x for _, x in r] != sorted(x for _, x in r)], [])

# The printed pictures: real images that keep their place, with live lettering and nobody in them
def webp_size(f):
    b = open(f, 'rb').read(); k = b[12:16]
    if k == b'VP8X': return int.from_bytes(b[24:27], 'little') + 1, int.from_bytes(b[27:30], 'little') + 1
    if k == b'VP8L': v = int.from_bytes(b[21:25], 'little'); return (v & 0x3fff) + 1, (v >> 14 & 0x3fff) + 1
    return int.from_bytes(b[26:28], 'little') & 0x3fff, int.from_bytes(b[28:30], 'little') & 0x3fff
ART = dict(tony=[1, 1, 0, 0, 0], cube=[1, 1, 0, 0, 0], call=[1, 1, 0, 0, 0], rat=[1, 0, 0, 0], bench=[1, 0, 0, 0]) | {f'event-{i}': [1] for i in range(2, 14)}
for name, described in ART.items():
    tags = re.findall(rf'<img src="/{name}\.webp(?:\?v=\w+)?" width="(\d+)" height="(\d+)"(?: loading="lazy")? alt="([^"]*)"', page); size = webp_size(f'{P}/{name}.webp')
    ok(name + ' image sizes', {(int(w), int(h)) for w, h, _ in tags}, {size}); ok(name + ' images: scenes described, crops silent', sorted((int(bool(a)) for *_, a in tags), reverse=True), described)
ok('every image keeps its place', all(re.search(r'width="\d+" height="\d+".* alt="', i) for i in re.findall(r'<img[^>]*>', page)), True)
ok('the rat\'s pictures load lazily', len(re.findall(r'<img src="/(?:rat|event-\d+)\.webp[^>]*loading="lazy"', page)), 13)
panel = re.findall(r'class="ev" data-k="(\w+)"><img src="/([\w-]+)\.webp', page); ok('each event has its own picture', panel, [(k, f'event-{i}' if i > 1 else 'rat') for i, k in enumerate(needs, 1)])
ok('sounds', re.findall(r'class="boom">([^<]+)<', page), ['CLONK!', 'CLICK!', 'CREAK!'])
ok('live lettering', (re.findall(r'class="year">(\d+)<', page), len(re.findall(r'<q>', page))), (['1970', '1983'], 2))
ok('old drawings are gone', [w for w in ['bump', 'cake(', 'cockpit', 'handset', 'TORSO', 'claw(', 'crate', 'LAND', 'tiles', 'mini('] if w in comic], [])
ok('motion only when wanted', '@media(prefers-reduced-motion:no-preference){.on .play .half{animation' in open(P + '/comic.css').read(), True)

# The picture for shared links
png = open(P + '/share.png', 'rb').read()
ok('share picture is 1200 x 630', (int.from_bytes(png[16:20], 'big'), int.from_bytes(png[20:24], 'big')), (1200, 630))
ok('share picture is linked', '<meta property="og:image" content="https://mcu-lean.pinchen.me/share.png">' in page, True)

# The signature, first in the footer of every page and underlined at rest
import hashlib
for f in ('index.html', '404.html'):
    refs = re.findall(r'(?:href|src)="(/[\w./-]+\.(?:css|js|webp|svg|png))(?:\?v=(\w+))?"', open(f'{P}/{f}').read())
    ok(f + ' names each file by its content', all(v == hashlib.sha256(open(P + u, 'rb').read()).hexdigest()[:10] for u, v in refs) and len(refs) > 4, True)
css = open(P + '/comic.css').read()
for f in ['index.html', '404.html']:
    t = open(f'{P}/{f}').read(); ok(f + ' signature', '<p class="made">Made by <a class="by" href="https://pinchen.me">Pin Chen</a></p></footer>' in t, True); ok(f + ' unofficial', 'unofficial fan project' in t, True)
ok('signature underlined at rest', '.by{color:var(--ink);text-decoration:underline' in css, True)

# Links: anchors exist, files exist here and in the repository
for f in ['index.html', '404.html']:
    t = open(f'{P}/{f}').read(); ids = re.findall(r' id="([^"]+)"', t); ok(f + ' unique ids', len(ids), len(set(ids)))
    for h in set(re.findall(r'(?:href|src)="([^"]+)"', t)):
        h = html.unescape(h)
        if h.startswith('#'): ok('anchor ' + h, h[1:] in ids, True)
        elif h.startswith('/#'): ok('anchor ' + h, f' id="{h[2:]}"' in page, True)
        elif h.startswith('/'): ok('file ' + h, os.path.exists(P + (h.split('?')[0] if h != '/' else '/index.html')), True)
        elif m := re.match(r'https://github\.com/pinchen147/mcu-lean/(?:blob|tree)/main/(.+)', h): ok('repository ' + m[1], os.path.exists(f'{R}/{m[1]}'), True)
ok('no template left', '{{' in page, False)
words = len(re.sub(r'<[^>]+>', ' ', page[page.index('<h2 id="lean-h"'):page.index('</dialog>')]).split()); ok('popup is short', words <= 90, True)
print('\n'.join(bad) if bad else f'All {n} checks pass. Popup: {words} words.'); raise SystemExit(bool(bad))
