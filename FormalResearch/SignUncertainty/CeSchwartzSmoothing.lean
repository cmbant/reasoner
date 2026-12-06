module

public import FormalResearch.CohnElkies.CohnElkiesRadius

/-!
# `lem:ce-schwartz` for compact `X` (Paper I, `ce_radius.tex`): re-export

Thin re-export. The smoothing lemma `ce_schwartz_smoothing` (Schwartz smoothing of a continuous Cohn-Elkies pair at
strict signs on a compact `X`, radius increase `η₀`, radiality preserved) and its radial-mollifier machinery
(`radialMollifier`, `gDamp`, `psiMol`, `hMol` and the `hMol_*` lemmas) are in `CohnElkiesRadius.lean`, where the
radius-only `ce_mollify_approx` is derived from `ce_schwartz_smoothing` (the case `X = ∅`). This module keeps the
import path for existing importers; the names are unchanged.
-/
