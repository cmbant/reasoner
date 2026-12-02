import re, glob, os, sys, json
root = '/home/user/scratch/lane-as1/FormalResearch/SignUncertainty'
DECL = re.compile(r'^(?:private |noncomputable |protected |@\[[^\]]*\] )*(theorem|lemma|def|abbrev|instance) ([\w.\']+)', re.M)
decls = {}  # name -> (file, text)
for f in glob.glob(os.path.join(root, '*.lean')):
    t = open(f).read()
    ms = list(DECL.finditer(t))
    for k, m in enumerate(ms):
        e = ms[k+1].start() if k+1 < len(ms) else len(t)
        name = m.group(2)
        # strip guard blocks
        body = re.sub(r'/-- info:.*?#print axioms \S+', '', t[m.start():e], flags=re.S)
        body = re.sub(r'/--.*?-/', '', body, flags=re.S)
        body = re.sub(r'/-!.*?-/', '', body, flags=re.S)
        body = re.sub(r'--[^\n]*', '', body)
        decls.setdefault(name, []).append((os.path.basename(f), body))
seeds = sys.argv[1].split(',')
names = sorted(decls, key=len, reverse=True)
pat = re.compile(r'(?<![\w.])(' + '|'.join(re.escape(d) for d in names) + r')(?![\w])')
closure = set(); stack = list(seeds)
while stack:
    n = stack.pop()
    if n in closure or n not in decls: continue
    closure.add(n)
    for _, body in decls[n]:
        for d in set(pat.findall(body)):
            if d not in closure: stack.append(d)
out = []
for n in sorted(closure):
    for f, body in decls[n]:
        flags = []
        if 'StripKernelChoice.star' in body: flags.append('STAR')
        if re.search(r'ε = 1 ∨ ε = -1', body): flags.append('DISJ')
        if re.search(r'\bkind\b', body): flags.append('KIND')
        out.append(f"{f}\t{n}\t{','.join(flags)}")
print('\n'.join(out))
print(len(closure), file=sys.stderr)
