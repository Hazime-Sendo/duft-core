"""Compare freshly produced JSON results with reference_results/ (numbers within relative tolerance; booleans and strings exactly)."""
import json, sys, math, os
out, ref = sys.argv[1], sys.argv[2]; RTOL, ATOL = 1e-6, 1e-12
bad = []
def cmp(a, b, path):
    if isinstance(a, dict) and isinstance(b, dict):
        if set(a) != set(b): bad.append((path, 'keys differ')); return
        for k in a: cmp(a[k], b[k], path + '/' + str(k))
    elif isinstance(a, list) and isinstance(b, list):
        if len(a) != len(b): bad.append((path, 'length differs')); return
        for i, (x, y) in enumerate(zip(a, b)): cmp(x, y, f'{path}[{i}]')
    elif isinstance(a, bool) or isinstance(b, bool) or isinstance(a, str) or a is None:
        if a != b: bad.append((path, f'{a!r} != {b!r}'))
    elif isinstance(a, (int, float)) and isinstance(b, (int, float)):
        if not (abs(a - b) <= ATOL + RTOL * max(abs(a), abs(b))): bad.append((path, f'{a} vs {b}'))
    else: bad.append((path, 'type differs'))
files = sorted(f for f in os.listdir(ref) if f.endswith('.json')); n = 0
for f in files:
    cmp(json.load(open(os.path.join(out, f))), json.load(open(os.path.join(ref, f))), f); n += 1
print(f'compared {n} result files; mismatches: {len(bad)}')
for b in bad[:30]: print('  ', b)
sys.exit(1 if bad else 0)
