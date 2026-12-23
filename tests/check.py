"""Tests the ledger the way a doubting reader would.
Usage: python3 tests/check.py [folder of source texts]

The source texts are not in this repository. Without the folder, the quotes are not checked and the script says so.
The folder holds src/ (transcripts and plots, named as in each fact's "src") and dd/ (wiki pages)."""
import collections, html, itertools, json, os, re, sys
sys.dont_write_bytecode = True
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, R)
import build
H = build.load(); used = [f for v in H.values() for f in v]
rows = [json.loads(l) for n in 'ABCDEFGHI' for l in open(f'{R}/facts/{n}.jsonl')]; byid = {d['id']: d for d in rows}
bad = []; done = 0
def ok(what, good):
    global done; done += 1
    if not good: bad.append(what)
norm = lambda s: re.sub(r'[^a-z0-9]', '', html.unescape(re.sub(r'\[\[(?:[^\]|]*\|)?([^\]]*)\]\]', r'\1', re.sub(r'<br ?/?>', ' ', s))).lower())

# 1. Every quote is in its source, letter for letter once case, spaces and punctuation are gone
quotes = 0
if len(sys.argv) > 1:
    text = {}
    def src(s):
        if s not in text: raw = open(os.path.join(sys.argv[1], s if s.startswith('dd/') else 'src/' + s), errors='replace').read(); text[s] = raw, norm(raw)
        return text[s]
    for d in rows:  # very short quotes must match exactly, punctuation included
        raw, plain = src(d['src']); q = norm(d['quote']); quotes += 1
        ok(f'{d["id"]}: quote not in {d["src"]}', q in plain if len(q) >= 6 else bool(q) and d['quote'] in raw)
ok('ids are unique', len(byid) == len(rows))
for d in rows: ok(d['id'] + ': kind', d['kind'] in ('sets', 'shows', 'says')); ok(d['id'] + ': status', d.get('status') in (None, 'unverified'))

# 2. Every flag has one decision, with a reason and evidence, and the ledger agrees with the decision
D = [json.loads(l) for l in open(R + '/FACTCHECK.jsonl')]; seen = collections.Counter(d['flag'] for d in D)
ok('one decision per flag', all(n == 1 for n in seen.values()))
flagged = os.path.join(R, 'tests/flags.txt'); want = open(flagged).read().split('\n')[:-1]
ok('flags and decisions match: ' + str(set(want) ^ set(seen)), set(want) == set(seen))
for d in D:
    ok(d['flag'] + ': decision', d['decision'] in ('fixed', 'refuted', 'unverified', 'site text')); ok(d['flag'] + ': reason and evidence', bool(d['reason'].strip()) and '\n' not in d['reason'] and bool(d['evidence'].strip()))
    if d['decision'] == 'unverified' : ok(d['flag'] + ': marked unverified', byid[d['flag']].get('status') == 'unverified')
ok('nothing is unverified without a decision', {d['id'] for d in rows if d.get('status')} == {d['flag'] for d in D if d['decision'] == 'unverified'})

# 3. Two facts about one thing at one moment disagree only where that is the clash we list; two changes never share a moment
MOMENT = {('knows', 'bruce_banner:experiment_was_super_soldier_program'), ('exists', 'vibranium_left_in_wakanda_after_klaue_theft'), ('ability', 'franklin_richards@828:power_cosmic')}
for k, v in H.items():
    if k[0] in build.FIX: continue
    for a, b in itertools.combinations(v, 2):
        if a['pos'] == b['pos'] and a['value'] != b['value']:
            ok(f'{k}: {a["id"]} and {b["id"]} share a moment', k in MOMENT and k in build.V); ok(f'{k}: two changes at one moment', not a['kind'] == b['kind'] == 'sets')

# 4. Nobody comes back with the snapped who was not snapped
snapped = 0
for (a, s), v in H.items():
    if a != 'alive': continue
    for f in v:
        if f['kind'] == 'sets' and f['value'] == 'yes' and 12270 <= f['pos'] <= 12299:
            snapped += 1; dead = [g for g in v if g['value'] == 'no' and g['pos'] < f['pos']]
            ok(f'{s} returns without having been snapped', bool(dead) and dead[-1]['pos'] >= 11090)
            ok(f'{s} died before the Snap', not any(g['kind'] == 'sets' and g['pos'] < 11090 and not any(h['kind'] == 'sets' and h['value'] == 'yes' and g['pos'] < h['pos'] < 11090 for h in v) for g in dead))
ok('Vision stays dead', all(f['value'] == 'no' or f['pos'] < 11089 for f in H['alive', 'vision'] if f['pos'] < 16000))

# 5. The counts, made again from the clash rule itself, not from build.py's own loop
def chapter(k, v, f): return 0 if k[0] in build.FIX else sum(g['kind'] == 'sets' and g['pos'] <= f['pos'] for g in v)
clashes = drop = whole = 0; verdicts = collections.Counter(); films = collections.Counter()
for k, v in H.items():
    c = collections.defaultdict(lambda: collections.Counter())
    for f in v: c[chapter(k, v, f)][f['value']] += 1
    hit = [x for x in c.values() if len(x) > 1]; clashes += len(hit); drop += sum(sum(x.values()) - max(x.values()) for x in hit)
    if hit: verdicts[build.verdict(k)[0]] += len(hit)
    if hit:  # smallest number of whole records, change marks included
        for n in range(1, len(v)):
            if any(all(a['value'] == b['value'] or chapter(k, r, a) != chapter(k, r, b) for a, b in itertools.combinations(r, 2)) for r in itertools.combinations(v, len(v) - n)): whole += n; break
loki = sum(f['film'] == 40 for f in used); nfilms = len({f['film'] for f in used} - {40})
N = dict(facts=len(used), films=nfilms, film_facts=len(used) - loki, loki_facts=loki, things=len(H), clashes=clashes, unexplained=verdicts[build.OPEN], drop=drop, whole=whole, unverified=len(rows) - len(used))
lean = open(R + '/AllFilms.lean').read()
ok('Lean proves the same minimum', f': {drop} ≤ w.length' in lean); ok('Lean has every fact', lean.count('⟨') >= len(used) and f'{len(used)} facts about {len(H)} things' in lean)
ok('CLASHES.md is current', f'{len(used)} facts about {len(H)} things. {clashes} clashes. At least {drop} facts' in open(R + '/CLASHES.md').read())

# 6. Every number in the README is one of these, or is listed here with where it comes from
readme = open(R + '/README.md').read(); say = lambda n: f'{n:,}'
for text_, what in [(f'{say(N["film_facts"])} plot facts from {nfilms} films', 'film facts'), (f'{loki} from the series', 'Loki facts'), (f'{say(len(used))} in all', 'all facts'), (f'**{clashes} clashes**', 'clashes'),
                   (f'At least {drop} of the {say(len(used))} facts', 'minimum'), (f'{drop} is enough', 'minimum'), (f'{verdicts[build.LIE]} are lies', 'lies'), (f'{verdicts[build.ERR]} are honest mistakes', 'mistakes'), (f'{verdicts[build.OFF]} are things that moved offscreen', 'offscreen'),
                   (f'{N["unverified"]} more', 'unverified'), (f'needs {whole}', 'whole records'), (f'{len(D)} flags', 'flags')]: ok(f'README: {what} should read "{text_}"', text_ in readme)
known = {say(x) for x in N.values()} | {str(x) for x in verdicts.values()} | {str(len(D))} | {str(x) for x in collections.Counter(d['decision'] for d in D).values()}
other = {'1', '2', '3', '4', '5'} | {'14', '1970', '1983'} | {'23'} | {'70', '75', '1940', '1942', '1945', '2012', '2015'}  # list numbers, Tony's lines, the dated films, the quotes and years in the five
for n in re.findall(r'(?<![\w,.])\d[\d,]*(?![\w])', re.sub(r'\]\([^)]*\)', ']', readme)): ok(f'README: where does {n} come from?', n.rstrip(',') in known | other)
for f in ('README.md', 'LEDGER.md', 'RAT.md', 'DOOMSDAY.md', 'FACTCHECK.md', 'site-text.md', 'CLASHES.md'): ok(f + ' has no em dash of ours', '—' not in re.sub(r'"[^"\n]*"', '', open(f'{R}/{f}').read()))

print('\n'.join('FAIL ' + b for b in bad) if bad else f'All {done} checks pass.')
print('Quotes checked: ' + (str(quotes) if quotes else 'none, no source folder given')); print(json.dumps(N), dict(verdicts)); raise SystemExit(bool(bad))
