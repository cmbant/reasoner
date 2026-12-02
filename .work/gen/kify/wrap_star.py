"""Replace star declarations by wrappers of EXISTING kind-indexed declarations (no new K block).
usage: wrap_star.py FILE SPEC...   SPEC = name:wrap:KNAME  |  name:delete
  wrap: keeps the star header (docstring + statement), proof := KNAME StripKernelChoice.star <explicit args>,
        with explicit `h : FctWarpSolveStmt K4` passed as ((FctWarpSolveStmtK_star K4).mpr h).
  delete: removes the declaration (its K twin, in an imported module, provides it)."""
import re, sys, os
sys.path.insert(0, os.path.dirname(__file__))
from kify2 import find_cut, binders, DECLRE, STOP

def block_of(lines, name):
    s = next((i for i, x in enumerate(lines) if re.match(DECLRE + re.escape(name) + r"(?![\w'])", x)), None)
    if s is None: raise SystemExit('not found: ' + name)
    st = s
    dl = s - 1
    if dl >= 0 and lines[dl].strip() == '' and dl - 1 >= 0 and lines[dl - 1].rstrip().endswith('-/'):
        dl -= 1
    if dl > 0 and lines[dl].rstrip().endswith('-/') and dl != s:
        t = dl
        while t >= 0 and not lines[t].startswith('/--') and lines[t].strip() != '': t -= 1
        if t >= 0 and lines[t].startswith('/--'): st = t
    e = s + 1
    while e < len(lines) and not STOP.match(lines[e]): e += 1
    while e - 1 > s and lines[e - 1].strip() == '': e -= 1
    return s, st, e

def main():
    path = sys.argv[1]
    lines = open(path, encoding='utf-8').read().split('\n')
    for spec in sys.argv[2:]:
        parts = spec.split(':')
        name, mode = parts[0], parts[1]
        s, st, e = block_of(lines, name)
        block = '\n'.join(lines[st:e])
        m = re.search(DECLRE + re.escape(name) + r"(?![\w'])", block, re.M)
        head_doc = block[:m.start()]
        decl = block[m.start():]
        if mode == 'delete':
            new = []
        elif mode == 'wrap':
            kname = parts[2]
            cut = find_cut(decl)
            header = decl[:cut].rstrip()
            bl, _ = binders(header)
            args = []
            for op, nms, ty in bl:
                if op != '(': continue
                for nm in nms:
                    mm = re.fullmatch(r'FctWarpSolveStmt (\w+)', ty)
                    args.append(f"((FctWarpSolveStmtK_star {mm.group(1)}).mpr {nm})" if mm else nm)
            txt = f"{head_doc}{header} :=\n  {kname} StripKernelChoice.star {' '.join(args)}".rstrip()
            new = txt.split('\n')
        else:
            raise SystemExit('bad mode')
        # keep one blank line after the replaced block
        lines = lines[:st] + new + lines[e:]
        print(f"{mode} {name}: {e - st} -> {len(new)} lines")
    open(path, 'w', encoding='utf-8').write('\n'.join(lines))
if __name__ == '__main__':
    main()
