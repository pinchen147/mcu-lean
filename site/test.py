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
got = json.loads(subprocess.run(['node', '-e', f'const needs={json.dumps(data["needs"])},order=Object.keys(needs),f={fn};console.log(JSON.stringify(Object.fromEntries(order.map(k=>[k,[...f(k)].sort()]))))'], capture_output=True, text=True, check=True).stdout)
def happens(cut):
    done = set()
    while new := {e for e, ns in needs.items() if e != cut and e not in done and set(ns) <= done}: done |= new
    return done
ok('events', len(needs), 13)
for k in needs: ok('without ' + k, got[k], sorted(set(needs) - happens(k))); ok('Doomsday without ' + k, 'multiverseCollapses' in got[k], True)

# Every birth year shown as refused was refused by a real Lean run
ref = json.load(open(S + '/lean/refusals.json')); ok('years refused', [y for y, r in ref.items() if r['accepted']], [])
for y, r in ref.items(): ok('year ' + y, [r['ironMan3'], r['endgame']], [int(y) in (1968, 1969), int(y) >= 1970])

# Links: anchors exist, files exist here and in the repository
for f in ['index.html', '404.html']:
    t = open(f'{P}/{f}').read(); ids = re.findall(r' id="([^"]+)"', t); ok(f + ' unique ids', len(ids), len(set(ids)))
    for h in set(re.findall(r'(?:href|src)="([^"]+)"', t)):
        h = html.unescape(h)
        if h.startswith('#'): ok('anchor ' + h, h[1:] in ids, True)
        elif h.startswith('/#'): ok('anchor ' + h, f' id="{h[2:]}"' in page, True)
        elif h.startswith('/'): ok('file ' + h, os.path.exists(P + (h if h != '/' else '/index.html')), True)
        elif m := re.match(r'https://github\.com/pinchen147/mcu-lean/(?:blob|tree)/main/(.+)', h): ok('repository ' + m[1], os.path.exists(f'{R}/{m[1]}'), True)
ok('no template left', '{{' in page, False)
words = len(re.sub(r'<[^>]+>', ' ', page[page.index('<h2 id="lean-h"'):page.index('</dialog>')]).split()); ok('popup is short', words <= 110, True)
print('\n'.join(bad) if bad else f'All {n} checks pass. Popup: {words} words.'); raise SystemExit(bool(bad))
