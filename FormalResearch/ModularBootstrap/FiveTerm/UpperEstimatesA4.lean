module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates

/-!
# FIVE-U package U-S, amendment (A4): the pointwise cell floor `E8cell` of the Region-I window

Source: `CFT/modular_bootstrap/paper/constant_term_slit_strip.tex`, Lemma C13 (2) (proof, the paragraph "On cell `n`",
`W_D^tip(-v;d) = A_base(v)[sin²(πξ) + ½(cosh 2πη_n - 1)] e^{E_off(v)}`, line 1101) and Lemma C13 (3) (proof, the two bullets
"Cells `1 ≤ n ≤ n_0`" and "Cells `n_0 < n ≤ N_split`", lines 1136-1142); `cts:tip-shared` (b1) (lines 852-868).
**Statements only** (`def ... : Prop`); `UpperEstimates.lean`, `UpperEstimatesA5.lean` are unchanged.

`E8` (`UpperEstimates.lean`) controls the tapered Airy product `W = Wtip` at the Airy nodes `a_n` (clause (iii)),
as an upper bound `(i)` and as integrals; the assembly A4 (`c13_regionI`) needs a *lower bound between the nodes*,
at every `v = κ σ̂(x)` of a cell, because the negative part of `e^{c'L}(-ĥ_0)` is large exactly where `Ai(-v)^2` is.
`E8cell` is that statement, one package in the `UniformEstBuf` shell with three conjuncts (the TeX uses the same
three comparisons, with the constants named in the bullets of C13 (3)):

* `E8cellFirst`: cell 1, the slope at the simple zero `u_1 = a_1 - d` (`h_0 e^{c'L} ≥ c_0 c' (u_1 - û)`);
* `E8cellLow`: cells `2 ≤ n ≤ n_0`, the dip floor (`h_0 e^{c'L} ≥ (c_dip/n_0) C_I² c'^{2/3} δ`);
* `E8cellMid`: cells `n_0 < n ≤ N_split`, `W ≥ A_base [sin² + ½ coshm1_n] (1 - err)`.

Conventions common to the three (deviations from the TeX, all of them re-parametrisations, not weakenings):

* **Cells are the Voronoi cells of the Airy zeros** (`AiryCell`): `v ∈ cell n` iff `(|a_{n-1}| + |a_n|)/2 ≤ v ≤ (|a_n| + |a_{n+1}|)/2`.
  The TeX writes `|p_Ai(v) - n| ≤ 1/2` with `p_Ai` the Airy phase (`p_Ai(|a_n|) = n`, `p_Ai' = 1/(π² M²)`); the two partitions of
  `[|a_1|, ∞)` differ by `O(n^{-1/3})`-shifted endpoints and the TeX argument is insensitive to the choice.  The cells of `AiryCell`
  need no definition of `p_Ai` (not in the library) and are what the consumer (`x ↦ n(x)`) can use with only `airyZero` monotonicity.
* **`sin²(πξ)` is replaced by `Ai(-v)²`, `M²` by `1/(π √v)`.**  `Ai(-v)² = M²(-v) sin²(π ξ)` exactly, `ξ = p_Ai(v) - n`,
  `M² = Ai² + Bi²`, so `A_base sin²(πξ) = Ai(-v)² · pref` with `pref d v := (v - |a_1| - d)/(v - |a_1|)²`, and the bracket is
  `Ai(-v)² + ½ M²(-v) coshm1_n` times `pref`.  Since `M²(-v) = (π √v)⁻¹ (1 + O(v^{-3}))` (DLMF 9.8.20; `v^{-3} ≍ n^{-2}`, already in
  the error) the statement uses the explicit amplitude `(π √v)⁻¹ = v^{-1/2}/π` in the `coshm1` term (`AbaseWtip`), which is the
  amplitude of the E4 band-ratio line (`Cpre c^{1/3} 2^{-1/3} √π v^{-1/2} ≈ combAmp · Rdel`) and needs no Airy phase and no `Bi`
  in the consumer.  At `v = |a_n|`, `d = 0` it is `E8 (iii)`: `Π_n(0) = W(-|a_n|)/Ai'(a_n)²`, `M²(-|a_n|) = Bi(a_n)² = 1/(π² Ai'(a_n)²)`
  (Wronskian `Ai Bi' - Ai' Bi = 1/π`) and `1/Ai'(a_n)² = κ s_Ai'(n)(1 + O(n^{-2}))` (`inv_airyAi'_sq_close`).
* **The cell variation `|ξ|/n`** of the TeX bullet (3) is `|v - |a_n|| n^{-2/3}` (`|ξ| ≍ |v - |a_n|| n^{1/3}`, since
  `p_Ai' = 1/(π² M²) ≍ n^{1/3}`); it enters the relative error of `E8cellMid`: it is the relative error of
  replacing `ε_n²/(v - |a_n|)²` by `W_n/ξ²` (the comb of (b1) is evaluated at the node width and the curvature of `p_Ai` moves `ξ` by a
  relative `O(|ξ|/n)`).  It is part of the bracket error (the TeX lists it in the bullet (3) error, not in `E_off`).
* **Lower bounds only.**  The TeX gives the two-sided `W = A_base[·] e^{E_off}`; the assembly uses only the lower bound
  (the multiplier `1 - err` is allowed to be negative: the claim is then trivial because the bracket is `≥ 0`).
* **Constants.**  `C` is the absolute constant of the `UniformEstBuf` shell (before `C_buf, C_I, n_0`: `c_dip = C⁻¹`, `c_0 = C⁻¹`,
  `C_0 = C` of the TeX); `C'` (after `P`) carries `O_{C_I,C_buf}(c'^{-1} log c' / (|n - N| + 1))`, the jump of the height buffer at
  `k = N_split` (amendment 2026-12 of `E8 (iii)`, same term).  The term `λ n^{2/3}/(n - n_0)` is the jump of (b1) at `n_0`, also as in `E8 (iii)`.
  Both terms are *absolute-constant/`P`-constant relative errors* that the consumer absorbs by `c ≥ c_0(P, D)` for fixed `n_0`
  (`n_0 < n < 2 n_0`: `λ n^{2/3}/(n - n_0) ≤ λ (2 n_0)^{2/3}`); see the notes for the quantifier analysis.
-/

@[expose] public section

open Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb

/-- The Voronoi cell of the Airy zero `a_n` in the variable `v = -u` (`n ≥ 2`):
`(|a_{n-1}| + |a_n|)/2 ≤ v ≤ (|a_n| + |a_{n+1}|)/2`.  (The TeX's `|p_Ai(v) - n| ≤ 1/2`; see the module docstring.) -/
def AiryCell (n : ℕ) (v : ℝ) : Prop :=
  (|airyZero (n - 1)| + |airyZero n|) / 2 ≤ v ∧ v ≤ (|airyZero n| + |airyZero (n + 1)|) / 2

/-- The equispaced-comb amplitude `A_base` of the cell computation, in the form that needs no Airy phase and no `Bi`:
`A_base(v) = (v - |a_1| - d)/(v - |a_1|)² · v^{-1/2}/π` (the exact amplitude is `M²(-v) = Ai² + Bi² = (π √v)⁻¹ (1 + O(v^{-3}))`,
and `A_base(v) sin²(πξ) = Ai(-v)² (v - |a_1| - d)/(v - |a_1|)²` exactly with `M²`; see the module docstring).  It comes from `W = -Ai(u)² (u - u_1) ∏_{k ≥ 2}((u - u_k)² + ε_k²)/∏_{k ≥ 1}(u - a_k)²`
(`airyWindowProd`, `f = 1`, `u_1 = a_1 - d`) at `u = -v`: the factor `-(u - u_1) = v - |a_1| - d` and the first-site
denominator `(u - a_1)² = (v - |a_1|)²` are the `k = 1` site, the factors `k ≥ 2` are the comb.  At `v = |a_n|`, `d = 0`:
`A_base(|a_n|) = (1/(π² Ai'(a_n)²))/(|a_n| - |a_1|) (1 + O(n^{-2}))`, which with `½ (cosh 2πη_n - 1)` is `Π_n(0) Ai'(a_n)²` of `E8 (iii)`.
TeX: the unnamed explicit amplitude of line 1101 (`A_base(v)`). -/
noncomputable def AbaseWtip (d v : ℝ) : ℝ :=
  v ^ (-(1 / 2) : ℝ) / π * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2)

/-- The relative error of `E8cellMid` at `(n, v)`:
`C (n^{-2} + λ n^{-1/3} + c'^{-1} log c' + λ n^{2/3}/(n - n_0) + |v - |a_n|| n^{-2/3}) + C' c'^{-1} log c'/(|n - N_split| + 1)`.
The first four terms of the bracket and the two buffer terms are those of `E8 (iii)` (`cts:Pin-asymp`, with the amendments of `E8`);
the last term of `C(…)` is the cell variation `|ξ|/n` of C13 (3), bullet 2 (see the module docstring). -/
noncomputable def cellRelErr (C C' : ℝ) (P : UpperParams) (c : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
      lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
    C' * (c⁻¹ * Real.log c / (|(n : ℝ) - Nsplit P.toCutoffParams c| + 1))

/-- **`E8cellFirst`: the slope floor on cell 1** (C13 (3), bullet 1, cell 1: "`h_0 e^{c'L} ≥ c_0 c'(u_1 - û)`", line 1137; the
slope of `W` at the simple zero `u_1 = a_1 - d`: `W(-v) = Ai(-v)² (v - |a_1| - d)/(v - |a_1|)² ∏_{k ≥ 2}(…)`, where the
product is `≥ 1/2` since `δ_k = 0` for `k ≤ N_split`, `Σ_{k > N} |δ_k|/|a_1 - a_k| = O(c'^{-1} log c')`, and
`Ai(-v)²/(v - |a_1|)² ≥ c > 0` on `[|a_1| - 1, (|a_1| + |a_2|)/2]`).
For `|a_1| + d ≤ v ≤ (|a_1| + |a_2|)/2`: `Re W_D^tip(-v; d) ≥ C⁻¹ (v - |a_1| - d)`.
(`h_0 e^{c'L} = pref · Re W · …` with `pref ≍ c'` is E7, so this is the TeX's inequality in the `W`-variable.) -/
def E8cellFirst (_rs C _C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  ∀ v : ℝ, |airyZero 1| + d ≤ v → v ≤ (|airyZero 1| + |airyZero 2|) / 2 →
    C⁻¹ * (v - |airyZero 1| - d) ≤ (Wtip P c d ((-v : ℝ) : ℂ)).re

/-- **`E8cellLow`: the dip floor on the cells `2 ≤ n ≤ n_0`** (C13 (3), bullet 1: "on `2 ≤ n ≤ n_0`,
`h_0 e^{c'L} ≥ (c_dip/n_0) C_I² c'^{2/3} δ`", line 1137).  Here `ε_{n,u}²/gap_n² = η_n² = C_I² c'^{-1/3} δ` (`coshm1_n = cosh(2π C_I c'^{-1/6}δ^{1/2}) - 1`,
`UpperDesign.coshm1`, case `k ≤ n_0`), and every factor `1 + ε_k²/(v - v_k)²` of the product is `≥ 1` (up to the `O(c'^{-1} log c')` of the
shifted sites `k > N`), so `W ≥ Ai(-v)² pref (1 + ε_n²/(v - |a_n|)²)(1/2) ≥ c n^{-1} η_n²`, with `c` absolute.
For `2 ≤ n ≤ n_0` and `v` in cell `n`: `Re W_D^tip(-v; d) ≥ (C⁻¹/n_0) C_I² c'^{-1/3} δ` (`c_dip = C⁻¹`, absolute). -/
def E8cellLow (_rs C _C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ P.n0 → ∀ v : ℝ, AiryCell n v →
    C⁻¹ / (P.n0 : ℝ) * (P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c) ≤
      (Wtip P c d ((-v : ℝ) : ℂ)).re

/-- **`E8cellMid`: the pointwise cell floor on `n_0 < n ≤ N_split`** (C13 (2), proof, line 1101, with (b1) at the point `v` of
the cell instead of the node (`ς = ξ`); C13 (3), bullet 2, the displayed `h_0 e^{c'L} / (2|F_δ(iy)| T_{ξ_*}^{-3/2}) ≥ Υ_n^{-1}[8ξ² + (cosh(2πη_n) - 1)(1 - C_0(…))]`
in the `W`-variable, line 1140).  For `v` in cell `n`, `n_0 < n ≤ N_split`, `d` in the shell range:
`Re W_D^tip(-v; d) ≥ (Ai(-v)² (v - |a_1| - d)/(v - |a_1|)² + ½ AbaseWtip d v · coshm1_n) (1 - cellRelErr)`,
that is `A_base(v) [sin²(πξ) + ½ (cosh(2πη_n) - 1)] (1 - err)` (`AbaseWtip`, `cellRelErr`).
`C` absolute, `C'` after `P`.  Deviations: see the module docstring (cells, `sin²` replaced by `Ai²`, `|ξ|/n`, lower bound only). 
The guards `|a_1| + d ≤ v` and `0 ≤ coshm1` (both true on the Mid cells, where A4 consumes the floor) make the statement
monotone in `(C, C')`, which `UniformEstBuf.and` needs (A4 run 8).
-/
def E8cellMid (_rs C C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  ∀ n : ℕ, P.n0 < n → n ≤ Nsplit P.toCutoffParams c → ∀ v : ℝ, AiryCell n v →
    |airyZero 1| + d ≤ v → 0 ≤ coshm1 P c n →
    (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
        1 / 2 * AbaseWtip d v * coshm1 P c n) * (1 - cellRelErr C C' P c n v) ≤
      (Wtip P c d ((-v : ℝ) : ℂ)).re

/-- **`E8cell`: the pointwise cell floor of the Region-I window** (the input of the assembly A4, `c13_regionI`; C13 (2) proof line 1101
and (3) lines 1136-1142): `E8cellFirst ∧ E8cellLow ∧ E8cellMid` in the `UniformEstBuf` shell (`C` absolute: independent of
`C_buf, C_I, n_0, D`; `C'` after `P`).  Proof package (not proved here): the `E8 (iii)` route (`UpperE8C5Cl5*`, `cell_core`, `comb_cell_low`,
`pair_drift` at a point `ς = ξ` of the cell) with `v` continuous; `E8cellFirst`, `E8cellLow` are elementary (all factors `≥ 1/2`). -/
def E8cell : Prop := UniformEstBuf fun rs C C' P c d =>
  E8cellFirst rs C C' P c d ∧ E8cellLow rs C C' P c d ∧ E8cellMid rs C C' P c d

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
