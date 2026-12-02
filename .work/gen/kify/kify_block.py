"""Generalise a star declaration in place to a kind-indexed one, with a star wrapper.

usage: kify_block.py FILE START END STAR_NAME K_NAME RULES_PY
  START..END (1-based, inclusive): the star block (docstring through the end of the proof).
  The K theorem gets `(kind : StripKernelChoice) [KernelBandFacts kind]` and the star
  statement's `(ε = 1 ∨ ε = -1)` / `FctWarpSolveStmt` are rewritten; RULES_PY is a python file
  defining RULES, a list of (old, new) literal replacements applied in order.
  Output replaces the block in FILE (in place); the star wrapper keeps the original statement.
"""
import sys, re, runpy

path, start, end, star, kname, rules_path = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5], sys.argv[6]
RULES = runpy.run_path(rules_path)["RULES"]
lines = open(path, encoding="utf-8").read().split("\n")
block = "\n".join(lines[start - 1:end])

# split docstring / statement / proof
m = re.search(r"^theorem " + re.escape(star) + r"\b", block, re.M) or re.search(r"^lemma " + re.escape(star) + r"\b", block, re.M)
if m is None:
    sys.exit("star declaration header not found")
head_doc = block[:m.start()]
body = block[m.start():]
kw = "theorem" if body.startswith("theorem") else "lemma"
# statement ends at the first line ending with ':= by' or ':=' at top level
idx = body.find(":= by")
idx2 = body.find(":=\n")
cut = min(i for i in [idx, idx2] if i >= 0)
stmt = body[:cut].rstrip() + "\n"
proof = body[cut:]

# star statement binders
kstmt = stmt.replace(f"{kw} {star} ", f"{kw} {kname} (kind : StripKernelChoice) [KernelBandFacts kind] ", 1)
kstmt = kstmt.replace("(h : FctWarpSolveStmt K4)", "(h : FctWarpSolveStmtK kind K4)")
kstmt = kstmt.replace("(ε = 1 ∨ ε = -1)", "kindEps kind ε")
kproof = proof
for old, new in RULES:
    kstmt = kstmt.replace(old, new)
    kproof = kproof.replace(old, new)
kblock = ("/-- Kind-indexed form of `" + star + "` (star: `" + star + "`, the `StripKernelChoice.star` instance). -/\n"
          + kstmt.rstrip() + " " + kproof.lstrip() .rstrip() + "\n")

wrap_stmt = stmt.rstrip()
wrapper = (head_doc + wrap_stmt + " :=\n  " + kname + " StripKernelChoice.star hK4 ((FctWarpSolveStmtK_star K4).mpr h)\n")
new_text = kblock + "\n" + wrapper
out = lines[:start - 1] + new_text.rstrip("\n").split("\n") + lines[end:]
open(path, "w", encoding="utf-8").write("\n".join(out))
print("ok: wrote", len(new_text.split("\n")), "lines in place of", end - start + 1)
