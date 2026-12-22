"""Asks Lean to accept each false claim "Tony was born in YEAR" and records what it really says.
Usage: LEAN_BIN=... python3 site/lean/refusals.py        Writes site/lean/refusals.json"""
import subprocess, json, os, re, tempfile
D = os.path.dirname(os.path.abspath(__file__)); lean = os.path.join(os.environ.get('LEAN_BIN', ''), 'lean')
base = open(D + '/TonyExplained.lean').read(); out = {}
for y in range(1966, 1974):
    claim = f'\ntheorem born_in_{y} : IronMan3 {y} ∧ Endgame {y} := by\n  constructor\n  · show IronMan3 {y}; decide\n  · show Endgame {y}; decide\n'
    with tempfile.TemporaryDirectory() as t:
        open(t + '/C.lean', 'w').write(base + claim)
        r = subprocess.run([lean, 'C.lean'], cwd=t, capture_output=True, text=True, timeout=60)
    first = base.count('\n') + 4; bad = [int(n) - first for n in re.findall(r'C\.lean:(\d+):\d+: error', r.stdout)]
    out[y] = dict(accepted=r.returncode == 0, ironMan3=0 not in bad, endgame=1 not in bad, says=r.stdout.replace('C.lean:', '').strip())
json.dump(out, open(D + '/refusals.json', 'w'), indent=1, ensure_ascii=False)
for y, o in out.items(): print(y, o['accepted'], o['ironMan3'], o['endgame'])
print(out[1969]['says'])
