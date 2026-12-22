"""Builds the site from the ledger. Usage: python3 site/build.py
Reads ../facts through ../build.py, Rat.lean and lean/refusals.json. Writes public/index.html, public/404.html and public/universe.json."""
import sys, os, json, re, html, collections
S = os.path.dirname(os.path.abspath(__file__)); R = os.path.dirname(S); sys.dont_write_bytecode = True; sys.path[:0] = [R, S]
import build as ledger, names
e = lambda s: html.escape(str(s), quote=True)
REPO = 'https://github.com/pinchen147/mcu-lean'; BLOB = REPO + '/blob/main/'
FILMS = re.search(r"enumerate\('([^']+)'\.split", open(R + '/build.py').read())[1].split('|')
H = ledger.load(); N = names.Names(H); KEYS = sorted(H)
TAG = {'UNEXPLAINED': ('open', 'Unexplained'), 'lie or secret': ('lie', 'Lie or secret'), 'honest mistake': ('error', 'Honest mistake'), 'rounding or loose talk': ('loose', 'Loose talk'),
       'moved offscreen': ('off', 'Moved offscreen'), 'compatible, only our labels differ': ('label', 'Our labels')}
WHY = {'off': 'It changed between scenes and no film showed the change.', 'label': 'Both can be true. We described them in different words.'}

def quote(f): return 'Banner brings back everyone who was snapped.' if ours(f) else f['quote'].strip().strip('"“”').replace("'", '’').replace('"', '”')
def said(f): return quote(f) if ours(f) else f'“{quote(f)}”'
def ours(f): return f['quote'].startswith('(Endgame: Banner')
def speaker(f):
    if ours(f): return 'Our note'
    if f.get('by'): return N.top(f['by']) if f['by'] != 'narrator' else 'Narrator'
    return 'Plot summary' if f['src'].split('.')[1] == 'wiki' else 'Dialogue'

things, clashes, people = [], [], collections.defaultdict(list)
for i, k in enumerate(KEYS):
    base, _, rest = k[1].partition(':'); facts = []; at = {}
    for f in H[k]:
        at[id(f)] = len(facts); facts.append([f['film'], names.says(N, k[0], rest, f['value']), said(f), speaker(f), -1])
    things.append(facts); people[N.top(base)].append(i)
    for c in ledger.chapters(k, H[k]).values():
        if len({f['value'] for f in c}) > 1:
            v, why = ledger.verdict(k); tag = TAG[v][0]
            clashes.append(dict(key=k, tag=tag, label=TAG[v][1], why=why.replace("'", '’') or WHY[tag], facts=c, title=names.title(N, k), at=[(i, at[id(f)]) for f in c]))
order = ['open', 'lie', 'error', 'off', 'loose', 'label']; clashes.sort(key=lambda c: order.index(c['tag']))
for n, c in enumerate(clashes, 1):
    c['id'] = f'clash-{n}'
    for i, j in c['at']: things[i][j][4] = n
nfacts = sum(map(len, things)); must = int(re.search(r'theorem fewest_all .*?: (\d+) ≤', open(R + '/AllFilms.lean').read())[1])

def row(c):
    films = list(dict.fromkeys(FILMS[f['film'] - 1] for f in c['facts'])); side = ', '.join(films[:2]) + (f' and {len(films) - 2} more' if len(films) > 2 else '')
    by = collections.OrderedDict()
    for f in c['facts']: by.setdefault(f['value'], []).append(f)
    rest = c['key'][1].partition(':')[2]
    cols = ''.join(f'<div><h4>{e(names.says(N, c["key"][0], rest, v))}</h4>' + ''.join(f'<blockquote><p>{e(said(f))}</p><cite>{e(FILMS[f["film"] - 1])}. {e(speaker(f))}</cite></blockquote>' for f in fs) + '</div>' for v, fs in by.items())
    text = ' '.join([c['title'], *films, *(quote(f) for f in c['facts'])]).lower()
    proof = {'tony_stark': 'TonyBirthday.lean'}.get(c['key'][1], 'AllFilms.lean') if c['key'][0] == 'birth_year' else 'AllFilms.lean'
    return f'''<details class="row" id="{c['id']}" data-tag="{c['tag']}" data-text="{e(text)}"><summary><span class="tag {c['tag']}">{e(c['label'])}</span><b>{e(c['title'])}</b><span class="side">{e(side)}</span><i aria-hidden="true"></i></summary>
<div class="open"><div class="sides">{cols}</div><p><b>Our verdict.</b> {e(c['why'])}</p><p class="src"><a href="{BLOB}{proof}">The proof</a> <a href="{BLOB}CLASHES.md">The full record</a></p></div></details>'''

def filters(items): return ''.join(f'<button type="button" data-f="{k}" aria-pressed="{"true" if not i else "false"}">{e(l)} <span>{n}</span></button>' for i, (k, l, n) in enumerate(items))
cnt = collections.Counter(c['tag'] for c in clashes); label = {t: l for t, l in TAG.values()}
clash_filters = filters([('', 'All', len(clashes))] + [(t, label[t], cnt[t]) for t in order])

films = []
for n, name in enumerate(FILMS, 1):
    cs = [c for c in clashes if any(f['film'] == n for f in c['facts'])]
    films.append((n, name, sum(f[0] == n for t in things for f in t), len(cs), sum(c['tag'] == 'open' for c in cs)))
loki = films.pop()
dot = lambda x: x or '<span aria-label="none">·</span>'
film_rows = '\n'.join(f'<tr data-text="{e(nm.lower())}" data-tag="{"open clash" if o else "clash" if c else "none"}"><th scope="row" data-v="{n}">{e(nm)}</th><td data-v="{f}">{f}</td><td data-v="{c}">{dot(c)}</td><td data-v="{o}">{dot(o)}</td></tr>' for n, nm, f, c, o in films)
film_filters = filters([('', 'All films', len(films)), ('open', 'With an unexplained clash', sum(o > 0 for *_, o in films)), ('none', 'No clash', sum(c == 0 for *_, c, _ in films))])

src = open(R + '/Rat.lean').read()
needs = {m[1]: [x.strip() for x in m[2].split(',') if x.strip()] for m in re.finditer(r'\| (\w+) => \[(.*?)\]', src[src.index('def needs'):src.index('inductive Happens')])}
EVENT = dict(ratFreesScott='the rat frees Scott', scottSuggestsTimeTravel='Scott suggests time travel', timeHeist='the Time Heist', steveReturnsStones='Steve returns the Stones', steveStaysWithPeggy='Steve stays with Peggy',
 loki2012Escapes='the 2012 Loki escapes', lokiMeetsTVA='that Loki meets the TVA', lokiBecomesGod='he becomes a god', lokiSendsSteveTo828='Loki sends Steve to Doom’s Earth', doomsReactorExplodes='Doom’s reactor explodes',
 doomWantsRevenge='Doom wants revenge', doomTakesLokisHeart='Doom takes Loki’s heart', multiverseCollapses='the multiverse collapses')
assert set(EVENT) == set(needs) and len(needs) == 13
proof = '\n'.join(' ∨ '.join(f'¬({EVENT[n]})' for n in ns) + f' => ¬({EVENT[ev]})' for ev, ns in needs.items() if ns) + '\n\n∴ ¬(the rat) => ¬(Doomsday)   ∎'

LEAN = [('AllFilms.lean', 'Every logged fact and every clash', f'At least {must} facts must go, and {must} is enough'), ('Rat.lean', 'Who caused Doomsday', 'Without the rat, nothing on the chain happens'),
 ('TonyBirthday.lean', 'When Tony Stark was born', 'No birthday fits both films'), ('DoomsdaySteve.lean', 'Who the old Steve was', 'Only four answers are left'), ('Engine.lean', 'The dates in films 1 to 23', 'At least four dated lines must go'),
 ('HomecomingClock.lean', 'The dates in Homecoming', 'Its own dates disagree'), ('Plot.lean', 'The rule behind every clash', 'No clash means a consistent story exists')]
lean_rows = ''.join(f'<tr><th scope="row"><a href="{BLOB}{f}">{f}</a></th><td>{e(a)}</td><td>{e(b)}</td></tr>' for f, a, b in LEAN)
cid = lambda s, a=None: next(c['id'] for c in clashes if c['key'][1] == s and (a is None or c['key'][0] == a))
ref = json.load(open(S + '/lean/refusals.json'))
ctx = dict(REPO=REPO, BLOB=BLOB, FACTS=f'{nfacts:,}', THINGS=f'{len(things):,}', NAMES=len(people), CLASHES=len(clashes), OPEN=cnt['open'], MUST=must, OFF=cnt['off'], ROWS='\n'.join(map(row, clashes)), CLASH_FILTERS=clash_filters,
 FILM_ROWS=film_rows, FILM_FILTERS=film_filters, LOKI=f'{loki[2]} facts and {loki[3]} clash' + 'es' * (loki[3] != 1), FILMFACTS=f'{nfacts - loki[2]:,}', PROOF=e(proof), LEAN_ROWS=lean_rows, C_TONY=cid('tony_stark', 'birth_year'), C_CUBE=cid('when_shield_got_the_tesseract'),
 C_CALL=cid('natasha_last_call_to_hulk'), C_ICE=cid('year_steve_went_in_the_ice'), C_SERUM=cid('bruce_banner:experiment_was_super_soldier_program'), C_ODIN=cid('odin:firstborn'),
 DATA=json.dumps(dict(needs=needs, events=EVENT), ensure_ascii=False), REFUSALS=json.dumps({y: r['accepted'] for y, r in ref.items()}), MARK=open(S + '/public/mark.svg').read().strip())
def page(src, dst, **more):
    c = {**ctx, **more}; t = open(f'{S}/{src}').read(); t = re.sub(r'\{\{(\w+)\}\}', lambda m: str(c[m[1]]), t.replace('{{HEAD}}', open(S + '/head.html').read()))
    t = re.sub(r'\{\{(\w+)\}\}', lambda m: str(c[m[1]]), t)
    os.makedirs(os.path.dirname(f'{S}/public/{dst}'), exist_ok=True); open(f'{S}/public/{dst}', 'w').write(t)
page('page.html', 'index.html', TITLE='The MCU in Lean', DESC='39 Marvel films and the series Loki, written as facts and checked by Lean, a proof checker.')
page('404.html', '404.html', TITLE='Page not found. The MCU in Lean', DESC='Page not found.')
json.dump(dict(films=FILMS, people=sorted(people.items(), key=lambda p: p[0].lower()), things=things), open(S + '/public/universe.json', 'w'), ensure_ascii=False, separators=(',', ':'))
print(len(films), 'films', nfacts, 'facts', len(things), 'things', len(clashes), 'clashes', cnt['open'], 'unexplained', len(people), 'names')
