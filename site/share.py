"""Writes share.html, the source of public/share.png. The title stands between real lines from the films, in the order of the ledger. The two sides of a clash are in gold."""
import glob, html, json, re

NAMES = json.load(open('site/public/universe.json'))['films']
facts = [json.loads(l) for p in sorted(glob.glob('facts/*.jsonl')) if not p.endswith('.rules.jsonl') for l in open(p) if l.strip()]
# Both sides of clashes that CLASHES.md calls unexplained or an honest mistake.
PAIRS = ["I'm 14 years old", 'wife Maria expecting', 'the ice in ’45', 'the ice 75 years ago', 'property for over 70 years', 'recovers the Tesseract from the ocean', 'We did it. The job is finished', "know where Ultron's headed"]
def tidy(s):
    s = re.sub(r'\s+', ' ', s.replace('God, my original wound. -', '')).strip(' -')
    return s if s[-1] in '.!?' else s + '.'
hot = [next(f for f in facts if k in f['quote']) for k in PAIRS]
cold = [f for f in facts if f['kind'] == 'says' and f.get('status') != 'unverified' and 34 < len(tidy(f['quote'])) < 74 and tidy(f['quote'])[-1] in '.!?' and tidy(f['quote'])[0].isupper()]
step = len(cold) // 40
cold = cold[::step]
def line(i):
    row = []
    for j in range(5):
        if j == 1 + i % 2: row.append(f"<b>{html.escape(tidy(hot[i]['quote']))}</b>")
        else: row.append(html.escape(tidy(cold[(i * 5 + j) % len(cold)]['quote'])))
    return f'<p style="margin-left:-{[60, 380, 200, 480][i % 4]}px">' + ' '.join(row) + '</p>'
page = open('site/share.html').read()
page = re.sub(r'(?s)(<div class="top">).*?(</div>)', lambda m: m[1] + ''.join(map(line, range(4))) + m[2], page)
page = re.sub(r'(?s)(<div class="end">).*?(</div>)', lambda m: m[1] + ''.join(map(line, range(4, 8))) + m[2], page)
open('site/share.html', 'w').write(page)
print(len(cold), [tidy(f['quote'])[:60] for f in hot])
