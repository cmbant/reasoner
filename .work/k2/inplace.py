"""In-place sign-set change for a declaration that ALREADY takes `kind`: replace (ε = 1 ∨ ε = -1) by (kindEps kind ε) in its block.
usage: inplace.py FILE NAME"""
import sys
sys.path.insert(0, '/home/user/scratch/lane-as1/.work/k2')
import re
path, name = sys.argv[1], sys.argv[2]
lines = open(path).read().split('\n')
pat = re.compile(r'^(private |noncomputable |protected )*(theorem|lemma|def|abbrev) ' + re.escape(name) + r'(?=[\s{(\[⦃]|$)')
idx = [i for i, l in enumerate(lines) if pat.match(l)]
assert len(idx) == 1, (name, idx)
TOP = re.compile(r'^(theorem |lemma |noncomputable |/--|/-!|private |@\[|end |section|namespace |open |#|set_option|attribute |def |abbrev |instance |class |structure |variable |universe |omit |include |public |@\[expose\])')
s = idx[0]; e = s + 1
while e < len(lines) and not TOP.match(lines[e]): e += 1
n = 0
for i in range(s, e):
    c = lines[i].count('(ε = 1 ∨ ε = -1)')
    n += c
    lines[i] = lines[i].replace('(ε = 1 ∨ ε = -1)', '(kindEps kind ε)')
open(path, 'w').write('\n'.join(lines))
print('replaced', n, 'in', name)
