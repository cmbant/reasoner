"""Bottom-up order for converting the needs_k set. usage: order_k.py SEED  -> prints name file (topological)."""
import re, sys, glob, os, subprocess
ROOT = '/home/user/scratch/lane-as1/FormalResearch/SignUncertainty'
out = subprocess.run([sys.executable, os.path.join(os.path.dirname(__file__), 'needs_k.py'), sys.argv[1]],
                     capture_output=True, text=True).stdout.splitlines()
need = {}
for ln in out:
    m = re.match(r'^(\w+): (\S+) \((\d+) lines\)', ln)
    if m: need[m.group(2)] = m.group(1)
DECL = re.compile(r'^(?:private |noncomputable |protected |@\[[^\]]*\] )*(theorem|lemma|def|abbrev|structure|instance) +([^\s:({\[]+)')
STOP = re.compile(r'^(/--|/-!|theorem |lemma |private |noncomputable |protected |def |abbrev |structure |instance |#|set_option |end |section|namespace|open |variable|@\[|attribute|-/)')
text = {}
for f in sorted(glob.glob(os.path.join(ROOT, '*.lean'))):
    L = open(f, encoding='utf-8').read().split('\n'); i = 0
    while i < len(L):
        m = DECL.match(L[i])
        if m:
            j = i + 1
            while j < len(L) and not STOP.match(L[j]): j += 1
            text.setdefault(m.group(2), '\n'.join(L[i:j])); i = j
        else: i += 1
deps = {n: {w for w in re.findall(r"(?<![\w.])([A-Za-z_][\w']*)(?!\w)", text.get(n, '')) if w in need and w != n} for n in need}
order, done = [], set()
while len(done) < len(need):
    ready = sorted(n for n in need if n not in done and deps[n] <= done)
    if not ready:
        print('CYCLE among', sorted(n for n in need if n not in done)); break
    for n in ready: order.append(n); done.add(n)
for n in order: print(need[n], n, len(text.get(n, '').split('\n')))
