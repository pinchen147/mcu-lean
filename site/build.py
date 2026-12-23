"""Builds the site from the ledger. Usage: python3 site/build.py
Reads ../facts through ../build.py and Rat.lean. Writes public/index.html, public/404.html and public/universe.json."""
import sys, os, json, re, html, collections, hashlib
S = os.path.dirname(os.path.abspath(__file__)); R = os.path.dirname(S); sys.dont_write_bytecode = True; sys.path[:0] = [R, S]
import build as ledger, names
e = lambda s: html.escape(str(s), quote=True)
REPO = 'https://github.com/pinchen147/mcu-lean'; BLOB = REPO + '/blob/main/'
FILMS = re.search(r"enumerate\('([^']+)'\.split", open(R + '/build.py').read())[1].split('|')
H = ledger.load(); N = names.Names(H); KEYS = sorted(H)
TAG = {'UNEXPLAINED': ('open', 'Unexplained'), 'lie or secret': ('lie', 'Lie or secret'), 'honest mistake': ('error', 'Honest mistake'), 'rounding or loose talk': ('loose', 'Loose talk'),
       'moved offscreen': ('off', 'Moved offscreen'), 'compatible, only our labels differ': ('label', 'Our labels')}
WHY = {'off': 'It changed between scenes and no film showed the change.', 'label': 'Both can be true. We described them in different words.'}

def quote(f): return f['quote'].strip().strip('"“”').replace("'", '’').replace('"', '”')
def said(f): return f'“{quote(f)}”'
def speaker(f):
    if f.get('by'): return N.top(f['by']) if f['by'] != 'narrator' else 'Narrator'
    return 'Dialogue' if f['src'].endswith(('.dlg.txt', '.new.txt')) else 'Plot summary' if f['src'].endswith('.wiki.txt') else 'Wiki article'

# The ledger's short verdicts, said in full for a reader who has only this page
SAY = {'When was Tony Stark born?': 'Tony is 14 in 1983, so he was born in 1968 or 1969. But his mother is still expecting a baby in 1970. If that baby is Tony, no date fits, and TonyBirthday.lean proves it.',
 'What did Natasha tell the Hulk on their last call?': 'Both messages ask Hulk to turn the jet around, in almost the same words, but Natasha gives different news. One possible excuse is that there were two calls.',
 'When did SHIELD get the Tesseract?': '“Over 70 years” before 2012 means 1942 or earlier, but Howard Stark found the Tesseract after the crash of 1945. One possible excuse is that Pierce was rounding up.',
 'When did Steve Rogers go into the ice?': 'Steve says “75 years ago” in 2015, which means 1940. One possible excuse is that he was rounding, but “70 years” would have been both rounder and correct.',
 'Did Bruce Banner know he was making super-soldier serum?': 'Ross says that Banner thought the project was about radiation resistance, and was never told. Coulson says that Banner was after the super-soldier formula. One possible excuse is that the SHIELD file is wrong.',
 'Is Loki alive?': 'Loki survived his fall in Thor. In The Dark World he faked his death.',
 'Is Odin alive?': 'Loki lied about Odin’s death.',
 'Who killed Quentin Beck?': 'Beck framed Peter Parker for his death.',
 'How did Nick Fury lose his eye?': 'Fury lets people believe a false story about his eye.',
 'Is John Walker still with his wife?': 'Walker talks as if his home is happy. Bucky says that his wife has left.',
 'Which Earth is Quentin Beck from?': 'His whole story was made up.',
 'Is Antonia Dreykov alive?': 'Natasha thought she had killed Antonia.',
 'Is Janet van Dyne alive?': 'Hank did not know that Janet had survived.',
 'How did Natasha lose her birth family?': 'The film itself corrects the first story.',
 'How long was Steve Rogers frozen?': 'From 1945 to about 2011 is 66 years. Both 65 and 70 are round numbers for that.',
 'What powers Loki’s scepter?': 'Fury thought the cube powered the scepter. Its gem is the Mind Stone.',
 'Is Hydra finished?': 'Hydra was hiding inside SHIELD.',
 'Is T’Challa alive?': 'T’Challa was in a coma, not dead.',
 'Is Gamora alive?': 'The first Gamora died. The living one came from 2014.',
 'Does baby Franklin Richards have powers?': 'The tests missed Franklin’s powers.',
 'Who took Thor’s hammer?': 'A child tells this story. Hela did not steal the hammer. She caught it and broke it.'}
things, clashes, people = [], [], collections.defaultdict(list)
for i, k in enumerate(KEYS):
    base, _, rest = k[1].partition(':'); facts = []; at = {}
    for f in H[k]:
        at[id(f)] = len(facts); facts.append([f['film'], names.says(N, k[0], rest, f['value']), said(f), speaker(f), -1])
    things.append(facts); people[N.top(base)].append(i)
    for c in ledger.chapters(k, H[k]).values():
        if len({f['value'] for f in c}) > 1:
            v, why = ledger.verdict(k); tag = TAG[v][0]
            clashes.append(dict(key=k, tag=tag, label=TAG[v][1], why=SAY.get(names.title(N, k)) or why.replace("'", '’') or WHY[tag], facts=c, title=names.title(N, k), at=[(i, at[id(f)]) for f in c]))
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
    cols = ''.join(f'<div><h4>{e(names.says(N, c["key"][0], rest, v))}</h4>' + ''.join(f'<blockquote{" class=told" if speaker(f) in ("Plot summary", "Wiki article", "Narrator") else ""}><p>{e(said(f))}</p><cite>{e(FILMS[f["film"] - 1])}. {e(speaker(f))}</cite></blockquote>' for f in fs) + '</div>' for v, fs in by.items())
    text = ' '.join([c['title'], *films, *(quote(f) for f in c['facts'])]).lower()
    proof = {'tony_stark': 'TonyBirthday.lean'}.get(c['key'][1], 'AllFilms.lean') if c['key'][0] == 'birth_year' else 'AllFilms.lean'
    return f'''<details class="row" id="{c['id']}" data-tag="{c['tag']}" data-text="{e(text)}"><summary><span class="tag {c['tag']}">{e(c['label'])}</span><b>{e(c['title'])}</b><span class="side">{e(side)}</span><i aria-hidden="true"></i></summary>
<div class="open"><div class="sides">{cols}</div><p><b>Our verdict.</b> {e(c['why'])}</p><p class="src"><a href="{BLOB}{proof}">The proof</a> <a href="{BLOB}CLASHES.md">The full record</a></p></div></details>'''

def filters(items): return ''.join(f'<button type="button" data-f="{k}" aria-pressed="{"true" if not i else "false"}">{e(l)} <span>{n}</span></button>' for i, (k, l, n) in enumerate(items))
cnt = collections.Counter(c['tag'] for c in clashes); label = {t: l for t, l in TAG.values()}
clash_filters = filters([('', 'All', len(clashes))] + [(t, label[t], cnt[t]) for t in order if cnt[t]])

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
 loki2012Escapes='the 2012 Loki escapes', lokiMeetsTVA='that Loki meets the TVA', lokiBecomesGod='he becomes guardian of the multiverse', lokiSendsSteveTo828='Loki sends Steve to Doom’s Earth', doomsReactorExplodes='Doom’s reactor explodes',
 doomWantsRevenge='Doom wants revenge', doomTakesLokisHeart='Doom takes Loki’s heart', multiverseCollapses='the multiverse collapses')
assert set(EVENT) == set(needs) and len(needs) == 13
# What each panel shows, for a reader who cannot see it
ALT = ['A scruffy rat grins and presses a big yellow button.', 'The hands of a watch spin backwards.', 'A robber’s sack is full of ticking clocks.', 'Six bright gems lie in an open case.', 'Two pairs of shoes dance beside a gramophone.', 'A glowing blue cube slides away.',
 'A judge’s hammer smashes a clock.', 'An empty golden throne stands in the roots of a glowing green tree.', 'A red suitcase flies out of a door towards another Earth.', 'A metal reactor bursts open.', 'An iron fist hits a table next to a cracked picture frame.', 'An iron hand crushes a green crystal heart.', 'Two Earths crash into each other.']
cap = lambda s: re.sub('^(That Loki|He) ', 'Loki ', s[0].upper() + s[1:]).replace('becomes guardian of', 'guards')  # panels are small
ART = lambda i: ('event-%d' % i, 480, 320) if i > 1 else ('rat', 1000, 1333)
slim = '<source media="(max-width:719px)" srcset="/rat-wide.webp" width="728" height="584">'
panels = '\n'.join(f'<button type="button" class="ev" data-k="{k}"><picture>{slim if i == 1 else ""}<img src="/{ART(i)[0]}.webp" width="{ART(i)[1]}" height="{ART(i)[2]}" loading="lazy" alt="{ALT[i - 1]}"></picture><span>{e(cap(t))}</span></button>' for i, (k, t) in enumerate(EVENT.items(), 1))

LEAN = [('AllFilms.lean', 'Every logged fact and every clash', f'At least {must} facts must go, and {must} is enough'), ('Rat.lean', 'Who caused Doomsday', 'If each link holds, no rat means none of the 13 events'),
 ('TonyBirthday.lean', 'When Tony Stark was born', 'No birthday fits both films, if the unborn baby is Tony'), ('DoomsdaySteve.lean', 'Who the old Steve was', 'Only four answers are left, given five assumptions'), ('Engine.lean', 'The dates in films 1 to 23', 'At least three dated lines must go, or four with a newspaper we could not check'),
 ('HomecomingClock.lean', 'Homecoming against Infinity War', 'Eight years and six years cannot both be right'), ('Plot.lean', 'The rule behind every clash', 'If no facts clash, one story can fit them all')]
lean_rows = ''.join(f'<tr><th scope="row"><a href="{BLOB}{f}">{f}</a></th><td>{e(a)}</td><td>{e(b)}</td></tr>' for f, a, b in LEAN)
cid = lambda s, a=None: next(c['id'] for c in clashes if c['key'][1] == s and (a is None or c['key'][0] == a))
ctx = dict(REPO=REPO, FILMCOUNT=len(films), BLOB=BLOB, FACTS=f'{nfacts:,}', THINGS=f'{len(things):,}', NAMES=len(people), CLASHES=len(clashes), OPEN=cnt['open'], MUST=must, OFF=cnt['off'], ROWS='\n'.join(map(row, clashes)), CLASH_FILTERS=clash_filters,
 FILM_ROWS=film_rows, FILM_FILTERS=film_filters, LOKI=f'{loki[2]} facts and {loki[3]} clash' + 'es' * (loki[3] != 1), FILMFACTS=f'{nfacts - loki[2]:,}', LOKIFACTS=loki[2], PANELS=panels, LEAN_ROWS=lean_rows, C_TONY=cid('tony_stark', 'birth_year'), C_CUBE=cid('when_shield_got_the_tesseract'),
 C_CALL=cid('natasha_last_call_to_hulk'), C_ICE=cid('year_steve_went_in_the_ice'), C_SERUM=cid('bruce_banner:experiment_was_super_soldier_program'), C_ODIN=cid('odin:firstborn'),
 DATA=json.dumps(dict(needs=needs, events=EVENT), ensure_ascii=False), MARK=open(S + '/public/mark.svg').read().strip())
def page(src, dst, **more):
    c = {**ctx, **more}; t = open(f'{S}/{src}').read(); t = re.sub(r'\{\{(\w+)\}\}', lambda m: str(c[m[1]]), t.replace('{{HEAD}}', open(S + '/head.html').read()))
    t = re.sub(r'\{\{(\w+)\}\}', lambda m: str(c[m[1]]), t)
    # Each file's address carries a hash of its content, so a browser never mixes a new page with an old stylesheet.
    t = re.sub(r'((?:href|src|srcset)=")(/[\w./-]+\.(?:css|js|webp|svg|png))"', lambda m: f'{m[1]}{m[2]}?v={hashlib.sha256(open(S + "/public" + m[2], "rb").read()).hexdigest()[:10]}"', t)
    os.makedirs(os.path.dirname(f'{S}/public/{dst}'), exist_ok=True); open(f'{S}/public/{dst}', 'w').write(t)
page('page.html', 'index.html', TITLE='MCU in Lean', DESC=f'Every Marvel Cinematic Universe film, formalized in Lean. {len(films)} films and the series Loki, {nfacts:,} facts, {len(clashes)} contradictions.')
page('404.html', '404.html', TITLE='Page not found. MCU in Lean', DESC='Page not found.')
json.dump(dict(films=FILMS, people=sorted(people.items(), key=lambda p: p[0].lower()), things=things), open(S + '/public/universe.json', 'w'), ensure_ascii=False, separators=(',', ':'))
print(len(films), 'films', nfacts, 'facts', len(things), 'things', len(clashes), 'clashes', cnt['open'], 'unexplained', len(people), 'names')
