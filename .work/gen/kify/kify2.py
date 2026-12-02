"""In-place kind generalisation of ONE star declaration (theorem / lemma / def) in a module file.

usage: kify2.py FILE NAME
 - the block (docstring + header + body) is found by name, up to the next top-level item;
 - K text: `NAMEK (kind : StripKernelChoice) [KernelBandFacts kind]` (defs: no instance binder), and every
   word X with a kind-indexed twin XK (or the alias ctHG -> ctHGk) becomes `(XK kind)`;
   `(ε = 1 ∨ ε = -1)` -> `kindEps kind ε`; `FctWarpSolveStmt K4` -> `(FctWarpSolveStmtK kind) K4`;
 - the star declaration keeps its statement and becomes a wrapper `:= NAMEK StripKernelChoice.star args`,
   where explicit `h : FctWarpSolveStmt K4` arguments are passed as `((FctWarpSolveStmtK_star K4).mpr h)`.
 - extra rules: --rules FILE.py with RULES = [(regex, replacement), ...] applied last.
"""
import re, sys, glob, os, runpy
ROOT = '/home/user/scratch/lane-as1/FormalResearch/SignUncertainty'
STOP = re.compile(r'^(/--|/-!|theorem |lemma |private |noncomputable |protected |def |abbrev |structure |instance |#|set_option |end |section|namespace|open |variable|@\[|attribute|-/)')
DECLRE = r'^(?:private |noncomputable |protected )*(theorem|lemma|def|abbrev) +'
ALIAS = {'ctHG': 'ctHGk'}

def twins():
    kd = set()
    for f in glob.glob(os.path.join(ROOT, '*.lean')):
        for ln in open(f, encoding='utf-8'):
            m = re.match(DECLRE + r'(\w+)K \(kind : StripKernelChoice\)', ln)
            if m: kd.add(m.group(2))
    return kd

def twins_defs():
    out = set()
    for f in glob.glob(os.path.join(ROOT, '*.lean')):
        for ln in open(f, encoding='utf-8'):
            m = re.match(r'^(?:private |noncomputable |protected )*(def|abbrev) +(\w+)K \(kind : StripKernelChoice\)', ln)
            if m: out.add(m.group(2) + 'K')
    return out

def find_cut(text):
    """index of the top-level ':=' ending the header (skipping `let x :=` inside the statement)."""
    depth = 0; i = 0
    while i < len(text):
        ch = text[i]
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif depth == 0 and text.startswith(':=', i):
            pre = text[max(0, i - 60):i]
            if not re.search(r'\blet\s+[^\s:]+(\s*:\s*[^=]+)?\s*$', pre):
                return i
        i += 1
    raise SystemExit('no header cut')

def binders(header):
    """list of (kind_char, names, typetext) for the binder groups after the declaration name."""
    m = re.match(DECLRE + r"[^\s]+", header)
    i = m.end(); out = []
    while True:
        while i < len(header) and header[i] in ' \n\t': i += 1
        if i >= len(header) or header[i] not in '({[⦃': break
        op = header[i]; cl = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}[op]
        d = 0; j = i
        while j < len(header):
            if header[j] == op: d += 1
            elif header[j] == cl:
                d -= 1
                if d == 0: break
            j += 1
        inner = header[i + 1:j]
        if ' : ' in inner and op == '(':
            nm, ty = inner.split(' : ', 1)
            out.append((op, nm.split(), ty.strip()))
        elif op == '[':
            out.append((op, [], inner))
        else:
            out.append((op, inner.split(), ''))
        i = j + 1
    return out, header[i:]

def main():
    path, name = sys.argv[1], sys.argv[2]
    # usage: kify2.py FILE NAME [--noinst] [--rules FILE]
    rules_extra = []
    if '--rules' in sys.argv:
        rules_extra = runpy.run_path(sys.argv[sys.argv.index('--rules') + 1])['RULES']
    lines = open(path, encoding='utf-8').read().split('\n')
    s = next((i for i, x in enumerate(lines) if re.match(DECLRE + re.escape(name) + r'(?![\w\'])', x)), None)
    if s is None: sys.exit('decl not found: ' + name)
    st = s
    dl = s - 1
    if dl >= 0 and lines[dl].strip() == '' and dl - 1 >= 0 and lines[dl - 1].rstrip().endswith('-/'):
        dl = dl - 1   # docstring separated from the declaration by one blank line: keep it with the block
    if dl > 0 and lines[dl].rstrip().endswith('-/') and dl != s:
        t = dl
        while t >= 0 and not lines[t].startswith('/--') and lines[t].strip() != '': t -= 1
        if t >= 0 and lines[t].startswith('/--'): st = t
    elif st > 0 and lines[st - 1].rstrip().endswith('-/'):
        t = st - 1
        while t >= 0 and not lines[t].startswith('/--'): t -= 1
        st = t
    e = s + 1
    while e < len(lines) and not STOP.match(lines[e]): e += 1
    while e - 1 > s and lines[e - 1].strip() == '': e -= 1
    block = '\n'.join(lines[st:e])
    m = re.search(DECLRE + re.escape(name) + r'(?![\w\'])', block, re.M)
    head_doc = block[:m.start()]
    decl = block[m.start():]
    kw = m.group(1)
    cut = find_cut(decl)
    header = decl[:cut].rstrip(); body = decl[cut:]
    # the declaration keyword as written (may carry `private`): keep prefix
    prefix = re.match(r'^((?:private |noncomputable |protected )*)', decl).group(1)
    kd = twins() | set(ALIAS)
    names_in = set(re.findall(r"(?<![\w.'])([A-Za-z_][\w']*)(?![\w'])", header + body))
    subs = []
    for w in sorted(names_in):
        if w == name or w not in kd: continue
        tgt = ALIAS.get(w, w + 'K')
        subs.append((r"(?<![\w.'])" + re.escape(w) + r"(?![\w'])", f"({tgt} kind)"))
    subs.insert(0, (r"(?<![\w.'])([A-Za-z_][\w']*) StripKernelChoice\.star(?![\w'])", lambda mm: f"({mm.group(1)}K kind)" if mm.group(1) in kd else mm.group(0)))
    subs.append((r"StripKernelChoice\.star", "kind"))
    subs.append((r"\(ε = 1 ∨ ε = -1\)", "(kindEps kind ε)"))
    subs.append((r"ε = 1 ∨ ε = -1", "kindEps kind ε"))
    subs.append((r"\bFctWarpSolveStmt (K4)\b", r"(FctWarpSolveStmtK kind) \1"))
    subs += rules_extra
    def apply(t):
        for pat, rep in subs: t = re.sub(pat, rep, t)
        return t
    # the NAME StripKernelChoice.star rule must precede the generic kind-twin rule: applied first above
    bl, rest = binders(header)
    inst = kw != 'def' and '--noinst' not in sys.argv   # --noinst: upstream of FctKernelBandClass (no KernelBandFacts)
    kbind = ' (kind : StripKernelChoice)' + (' [KernelBandFacts kind]' if inst else '')
    kheader = re.sub(DECLRE + re.escape(name) + r"(?![\w'])", lambda mm: f"{mm.group(0)[:-len(name)]}{name}K{kbind}", header, count=1)
    kheader = apply(kheader[:len(kheader)])
    # drop the kind-binder duplication of apply on the just-inserted (kind : ...) text
    kheader = kheader.replace(f"({name}K kind)", f"{name}K")
    kheader = re.sub(r'\(kind : StripKernelChoice\)', '(kind : StripKernelChoice)', kheader)
    kbody = apply(body)
    # unfold / simp only [...] / dsimp only [...]: DEFINITIONS are named without the kind argument
    kdefs = twins_defs()
    def strip_defs(seg):
        return re.sub(r'\(([A-Za-z_0-9]+K) kind\)', lambda mm: mm.group(1) if mm.group(1) in kdefs else mm.group(0), seg)
    kbody = re.sub(r'(unfold |simp only \[|dsimp only \[)([^\]\n]*)', lambda mm: mm.group(1) + strip_defs(mm.group(2)), kbody)
    kbody = re.sub(r'(unfold )(\S[^\n;]*)', lambda mm: mm.group(1) + strip_defs(mm.group(2)), kbody)
    kblock = (f"/-- Kind-indexed form of `{name}` (star: `{name}`). -/\n" + f"{prefix}" + kheader.lstrip()[0:0]
              + kheader.lstrip() + ('' if kheader.rstrip().endswith(':=') else '') + ' ' + kbody.lstrip() + '\n') if False else None
    # assemble: header text (kind-indexed) then body
    kheader_clean = kheader.lstrip()
    kblock = f"/-- Kind-indexed form of `{name}` (star: `{name}`). -/\n{kheader_clean} {kbody.lstrip()}".rstrip() + "\n"
    # wrapper: original header and body := NAMEK .star args
    args = []
    for op, nms, ty in bl:
        if op != '(':
            continue
        for nm in nms:
            mm = re.fullmatch(r'FctWarpSolveStmt (\w+)', ty)
            if mm:
                args.append(f"((FctWarpSolveStmtK_star {mm.group(1)}).mpr {nm})")
            else:
                args.append(nm)
    wrap_head = head_doc + prefix + header + ' :='
    wrapper = f"{wrap_head}\n  {name}K {'StripKernelChoice.star' if inst else ''} {' '.join(args)}".replace('  ', ' ') if False else None
    kind_arg = 'StripKernelChoice.star'
    wrapper = f"{head_doc}{header} :=\n  {name}K {kind_arg} {' '.join(args)}".rstrip() + "\n"
    new = kblock + "\n" + wrapper
    out = lines[:st] + new.split('\n')[:-1] + lines[e:]
    open(path, 'w', encoding='utf-8').write('\n'.join(out))
    print(f"ok {name}: {e - st} lines -> {len(new.split(chr(10))) - 1}; args {args}")
if __name__ == '__main__':
    main()
