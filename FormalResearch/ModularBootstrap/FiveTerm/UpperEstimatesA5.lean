module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperPsiTilde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperMainInputs
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfIntegrals
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfPrimIntegrals
public import FormalResearch.Special.AiryBound

/-!
# FIVE-U package U-S, amendment (A5): the statements the `c14_vacuum` prototype found missing

Source: `CFT/modular_bootstrap/paper/constant_term_slit_strip.tex`, Lemmas C10-C14; design `FIVEU_DESIGN.md` section 4.7
("U-S amendment (A5)"); the findings are in the A5 prototype `UpperA5Skeleton.lean`.  **Statements only** (`def ... : Prop`),
except the small consequences proved at the end of the file: `UpperEstimates.lean` is unchanged, so all its proofs keep working.

The new Props (each docstring gives its TeX source, its consumer and the deviation from the TeX):

* `E0ii'` : phase closeness `‖ψ̃ - ψ_0‖ ≤ Cδ` on the complex disc (strengthens `E0 (ii)`; proof package: with `E0`);
* `E10` : the holomorphic tip factor `A(u) = G_geo^full(x(u))` on the fixed-size disc, with its two-term jet (new package);
* `ETauReg` : `σ_δ(a(x)) ≍ δ` and `C²` bounds for `τ_reg(a(x))` on the window (with `E4`);
* `E4bLobe`, `E4cAll` : the Laplace-Airy kernels and the variable-`τ` primitive on all of `ℝ` (lobe decay, bounded window, the
  `v`-derivative form of the primitive identity) (with `E4b`, `E4c`, which are proved);
* `E8vi` : the first sample of the tapered Airy product (with `E8`);
* `ECsubReg` : `C²` bounds for `C^up_sub` on the window (with `E4`).

`UpperAssemblyGoalA5` is `UpperAssemblyGoal` with these as extra hypotheses; both have the same conclusion
`UpperAssemblyConclusion`.  The quantifier shells are those of `UpperEstimates.lean` (`UniformEst`: the constant `C` is
independent of the buffers `C_buf, C_I, n_0` and of `D`).
-/

@[expose] public section

open Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Mixtures

/-! ### 1. Constants of the amendment -/

/-- `K = 2^{2/3} β_tip`: the rescaling `ψ̃(a) = -K Ψ_c(-a/K)` between the phase `ψ^up_δ(a)` of the saddle chart and the signed tip chart
`Ψ_δ(τ)` (`psiTilde`, `UpperPsiTilde.lean`; `a = -2^{2/3} β_tip τ`, `3π k_tip = 2 β_tip^{3/2}`, TeX line 752). -/
noncomputable def psiKtip : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip

/-- `c_Sm' := c_Sm = -(|a_1|/κ_comb) · 7π/(15√2)` (TeX, line 1063): the removable tip value `c_Sm λ` of the exponent
`-(|a_1|λ/κ_comb) ∂_y 𝒦(x, ξ_*)` at `x = ξ_*`; the value comes from `tip_exponent_eq` (`UpperA5Skeleton.lean`) and the slit expansion
`1/τ - (π/(2√2)) y^{-2} → 7π/(15√2)`. -/
noncomputable def cSmTip : ℝ := -(|airyZero 1| / kappaComb) * (7 * π / (15 * Real.sqrt 2))

/-- `g_1^{geo}` at `δ = 0`: `-4π/(15√2)` (TeX, line 1220: `G_geo = 1 + g_1^{geo} τ + O(τ²)`, `g_1^{geo} = -4π/(15√2) + O(δ)`). -/
noncomputable def g1GeoZero : ℝ := -(4 * π / (15 * Real.sqrt 2))

/-! ### 2. `E0ii'`: phase closeness on the complex disc -/

/-- **`E0ii'`: closeness of the saddle-linear phase to the `δ = 0` phase on a complex disc** (strengthening of `E0 (ii)`; TeX line 971:
`‖B_δ^{env} - B_0‖_{C³} ≤ C(δ + c'^{-1})` with the single residual phase `-δφ_δ(F(v)) - ψ^up_δ(a) s = s(s²+a)(h̃_0(s²,a) + O(δ))`, i.e.
`ψ^up_δ(a) = ψ_0(a) + O(δ)` uniformly on the complex chart `|a| ≤ a_*`; line 752: `ψ^up_δ(a) = -K Ψ_δ(-a/K)`).
For every holomorphic `Ψ_c` on `ball 0 τ_0` with real trace `Ψ_δ = psiDelta δ`, the rescaled phase `ψ̃ = psiTilde K Ψ_c` is within `Cδ`
of `ψ_0 = virPsi 0` on `ball 0 (K min(τ_0, τ_1))`.

*Consumers.* The `B_1` bound of `E4` (`|B_1| + |∂B_1| ≤ C c'^{-2/3}`: with `E0 (ii)` alone `ε_ψ = O(1)` and only `B_1 = O(1)` is provable,
whereas A5 needs `|B_1| ≲ c'^{-1/3} log c'`, `|B_1| + |∂_a B_1| ≲ log c'`), the secant coefficient `C^up_sub` (`csub_secant_close`), the
boundary-condition step of `UpperAiryBC` (`UpperPsiTilde`).

*Form.* The Prop quantifies over **every** `Ψ_c` satisfying the two defining clauses of `E0 (ii)` (holomorphic on a ball, real trace
`psiDelta`) instead of restating `E0` with an extra conjunct: `E0` is unchanged, and the identity theorem makes `Ψ_c` unique on the connected ball
(the real trace accumulates), so this is a statement about *the* `Ψ_c` of `E0` and a consumer applies it to the `Ψ_c` it obtained from `E0`
(`psiTilde_close_of_E0`).  The constants `(τ_1, C)` are independent of `δ` and of `τ_0`; `τ_1` caps the radius so that `virPsi 0`
(a germ at `0`, built from `Classical.choose`) is only evaluated inside its chart.  Deviation from the TeX: none (the TeX states it on a
"shrunk polydisc"). -/
def E0ii' : Prop :=
  ∃ τ1 C : ℝ, 0 < τ1 ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ (τ0 : ℝ) (Ψc : ℂ → ℂ), 0 < τ0 →
    DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0) → (∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (psiDelta δ τ : ℂ)) →
    ∀ a ∈ ball (0 : ℂ) (psiKtip * min τ0 τ1), ‖psiTilde psiKtip Ψc a - virPsi 0 a‖ ≤ C * δ

/-- **`E0` with the closeness conjunct** (the "`E0'`" form of `E0ii'`): from `E0` and `E0ii'` there are `τ_0, C` such that for every `δ` the `Ψ_c` of `E0 (ii)`
(holomorphic on `ball 0 τ_0`, real trace `psiDelta`, `‖Ψ_c‖ ≤ C`, `‖Ψ_c'(0) - γ_0‖ ≤ Cδ`) additionally satisfies
`‖ψ̃(a) - ψ_0(a)‖ ≤ Cδ` on `ball 0 (K τ_0)`.  This is how a consumer of `E0` uses `E0ii'`. Class: proved. -/
theorem psiTilde_close_of_E0 (h0 : E0) (h0' : E0ii') :
    ∃ τ0 C : ℝ, 0 < τ0 ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∃ Ψc : ℂ → ℂ, DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0) ∧
        (∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (psiDelta δ τ : ℂ)) ∧ (∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ C) ∧
        ‖deriv Ψc 0 - (gamma0 : ℂ)‖ ≤ C * δ ∧
        ∀ a ∈ ball (0 : ℂ) (psiKtip * τ0), ‖psiTilde psiKtip Ψc a - virPsi 0 a‖ ≤ C * δ := by
  obtain ⟨-, τ0, C, hτ0, hC, hΨ⟩ := h0
  obtain ⟨τ1, C', hτ1, hC', hclose⟩ := h0'
  refine ⟨min τ0 τ1, max C C', lt_min hτ0 hτ1, lt_max_of_lt_left hC, fun δ hδ hδ4 => ?_⟩
  obtain ⟨⟨Ψc, hd, hreal, hb, hγ⟩, -⟩ := hΨ δ hδ hδ4
  have hδ0 : 0 ≤ δ := hδ.le
  refine ⟨Ψc, hd.mono (ball_subset_ball (min_le_left _ _)),
    fun τ hτ => hreal τ (hτ.trans_le (min_le_left _ _)),
    fun z hz => (hb z (ball_subset_ball (min_le_left _ _) hz)).trans (le_max_left _ _),
    hγ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0), fun a ha => ?_⟩
  exact (hclose δ hδ hδ4 τ0 Ψc hτ0 hd hreal a ha).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.psiTilde_close_of_E0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psiTilde_close_of_E0

/-! ### 3. `E10`: the holomorphic tip factor -/

/-- **`E10`: the holomorphic tip factor** (C14 proof, the Airy-window step (a), TeX line 1224; `G_geo`, `G_geo^full` at line 1220).
`cts:Wtip-local` (`E8 (iv)`) is applied with `A(u) = G_geo^full(x(u))`, `G_geo^full = G_geo · exp(-(|a_1|λ/κ_comb) ∂_y 𝒦(x, ξ_*))`,
`x(u) = τ̂^{-1}(-λu/κ_comb)`, and needs `A` holomorphic on a ball of radius `> R_N ≈ |a_N|` and bounded there, for **both signs of `u`**
("the analytic factors have uniformly bounded holomorphic extensions to a fixed complex tip chart ... take `ν_0` small enough that the closed disc
of radius `λ R_N/κ_comb` lies strictly inside this chart").

There is a fixed `τ_0 > 0` and, in the `UniformEst` shell (`r_*` and `ν_0max` are chosen after `τ_0`, which is how "`r_*`, `ν_0` small" enters):
(1) the disc `ball 0 R'`, `R' = κ_comb τ_0/(2λ)` (the tip chart `|τ̂| < τ_0/2`), contains `a_{N_split+1}` and `-κ_comb σ̂(x)` for every
`x ∈ [x_-, x_split]`; (2) there is `A` holomorphic on it, bounded by `C`, whose restriction to the real window values is
`G_geo^full` (`Ggeo P0 c x · exp(-(|a_1|λ/κ_comb) ∂_y 𝒦(x, ξ_*))`; in particular `A(a_n) = G_geo^full(χ'_n)`, `n ≤ N_split`, since
`-κ_comb σ̂(χ̃_n) = a_n` there); (3) the **two-term jet**
`‖A(u) - 1 - λ(c_Sm - g_1 u/κ_comb)‖ ≤ C(λ²(1 + |u|²) + c'^{-1})` on the disc with `|g_1 - g_1^{geo,0}| ≤ Cδ`.

*Consumers.* A5 step (a): `Wtip-local` (`E8 (iv)`, any holomorphic `A` with `|A| ≤ M` on `|u| = R_N`); the hypotheses `|G^full - 1| ≤ Cλ(1+|σ̂|)`
and `|G^full| ≤ C` of `tipShared_d` (`UpperTipSharedD`) via the jet or Cauchy's bound `|A'| ≤ Cλ`; the first sample `A(a_1) = 1 + O(λ + c'^{-1})`;
the Taylor coefficients `g_1^{geo}, c_Sm` of the finite-part identity (C14 (b), (c)).

*Deviation from the prototype (`a5_prototype.md` section 4 item 2).* The jet has the additive error `+ C c'^{-1}`: the prototype's
`C λ²(1+|u|²)` alone is **false**, because `G_geo^full` is a function of `τ = langerTau x` while `u` is the *hatted* coordinate
`τ̂ = τ + c'^{-1} Ψ_δ(τ) = -λu/κ_comb`, so `A(u) = 1 + c_Sm λ + g_1 τ + O(τ² + λτ + λ²)` with `τ = -λu/κ_comb - Ψ_c(0)/c' + ...` carries the constant
`-g_1 Ψ_δ(0)/c' ≍ λ^{3/2}`, which is not `O(λ²)` (`c'^{-1} = (k_tip λ^{3/2})` up to a constant).  This is all A5 needs (`c'^{-1} ≤ c'^{-1} log c'`).
`g_1` is existential (not defined in Lean): it is the `τ`-coefficient of `G_geo`; its value `-4π/(15√2)` at `δ = 0` is numerically confirmed
(`a5_checks.py` (2): `(G_geo - 1)/τ = -0.592449` at `r = 10^{-5}` against `-0.592384`) and the `O(δ)` is the TeX line 1220.
`c_Sm` is the one of the TeX (line 1063) and of `tip_exponent_eq`.  Both are *identification* clauses of an analytic continuation, so `A` is unique
(identity theorem on the real window), and the statement is satisfiable iff the TeX continuation claim holds; no assumption is hidden in `A`.

*Proof package.* A new package (`E10`): the analytic continuation of `F_even^exact = exp(L_ev(-τ g(τ)²))` (`L_ev` the even part of the analytic `log F_δ`),
of `𝒦(·, ξ_*)` (removable diagonal), of `τ ↦ x(τ)` and of the inverse of `τ̂ = τ + c'^{-1}Ψ_c(τ)` (inverse function theorem / Rouché, using `E0` and `c'` large).
The `A5`-side use needs only the statement. -/
def E10 : Prop := ∃ τ0 : ℝ, 0 < τ0 ∧ UniformEst fun rs C P c _d =>
  let P0 := P.toCutoffParams
  let δ := delta P0 c
  let R' : ℝ := kappaComb * τ0 / (2 * lam c)
  |airyZero (Nsplit P0 c + 1)| < R' ∧
  (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P0 c → |kappaComb * sigmaHat P0 c x| < R') ∧
  ∃ (A : ℂ → ℂ) (g1 : ℝ),
    DifferentiableOn ℂ A (ball (0 : ℂ) R') ∧
    (∀ u ∈ ball (0 : ℂ) R', ‖A u‖ ≤ C) ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P0 c →
      A (((-(kappaComb * sigmaHat P0 c x) : ℝ) : ℂ)) =
        ((Ggeo P0 c x * Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar)) : ℝ) : ℂ)) ∧
    |g1 - g1GeoZero| ≤ C * δ ∧
    ∀ u ∈ ball (0 : ℂ) R',
      ‖A u - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * u / (kappaComb : ℂ))‖ ≤ C * (lam c ^ 2 * (1 + ‖u‖ ^ 2) + c⁻¹)

/-! ### 4. `ETauReg`: the regularisation scale on the window -/

/-- **`ETauReg`: two-sided bound and regularity of `τ_reg(a(x))` on the window** (`τ_reg(a) = c'^{1/3} σ_δ(a)` and
`σ_δ(a) = (η_δ/κ_0)(1 + O(|a| + δ²)) ≍ δ` uniformly on the chart, TeX lines 795, 797: "`σ_δ(a) ≍ δ` uniformly on the chart", `τ_reg ≍ c'^{-2/3} log c'`;
`τ_v = τ_reg(a(x(v)))` and `|∂_v^j τ_v| ≤ C_j λ^j τ_max` for `j = 1, 2` in C14 (d), TeX line 1272).  For `x ∈ [x_-, x_split]`:
`δ/C ≤ σ_δ(a(x)) ≤ Cδ` (so `C^{-1} c'^{-2/3} log c' ≤ τ_reg ≤ C c'^{-2/3} log c'`) and `x ↦ τ_reg(a(x))` is `C²` on `[x_-, x_split]` with
`|∂_x^j τ_reg| ≤ C c'^{-2/3} log c'`, `j = 1, 2` (then `dx/dv = λ/(κ τ̂'(x))` gives `|∂_v^j τ_v| ≤ Cλ^j τ_max`).

*Consumers.* A5 (7a) (the lower bound `τ_reg ≥ τ_max/C` makes the third `Ẽ` term `c'^{-4/3} log c' ∫ v^{1/2} e^{-Xτ} dv = O(c'^{-4/3} (log c')^{-1/2})`),
(7d) (`τ_v'` in the integration by parts of `P(v, τ_v)`), S6 (the midpoint rule for `F_1`, `F_2`: second derivative in the Airy index `p`).
Today `sigmaDelta` is an `sInf` with no stated regularity: the lower bound is not exported and the upper bound is only inside `E4`'s proof.

*Form.* `ContDiffOn` with `derivWithin`/`iteratedDerivWithin` on the closed window (the endpoint derivatives are one-sided, and a bare `deriv` is
junk outside differentiability); `C` depends on `(r_*, ν_0, K_δ)` only (the shell `UniformEst`: the statement has no buffer).  The window must lie in
the chart of `E0 (i)` (`r_*`, `ν_0max` small, chosen by the shell).  Deviation from the TeX: none (TeX gives the regularity implicitly: "smoothness in `x`"). -/
def ETauReg : Prop := UniformEst fun rs C P c _d =>
  let P0 := P.toCutoffParams
  let δ := delta P0 c
  let I : Set ℝ := Icc (xiStar - rs) (xsplit P0 c)
  let f : ℝ → ℝ := fun x => tauReg P0 c (aOfX x)
  (∀ x ∈ I, δ / C ≤ sigmaDelta δ (aOfX x) ∧ sigmaDelta δ (aOfX x) ≤ C * δ) ∧
  ContDiffOn ℝ 2 f I ∧
  ∀ x ∈ I, |derivWithin f I x| ≤ C * c ^ (-(2 / 3) : ℝ) * Real.log c ∧
    |iteratedDerivWithin 2 f I x| ≤ C * c ^ (-(2 / 3) : ℝ) * Real.log c

/-! ### 5. `E4bLobe`, `E4cAll`: the Laplace-Airy kernels on all of `ℝ` -/

/-- **`E4bLobe`: exponential decay of `I_half` and `J_{3/2}` on the lobe** (`cts:Ihalf-bnds` proof, TeX lines 998-1000, and C14 (d), line 1274:
"exponential decay for `v < -1`"; the `Ai` decay `Ai(t) ≤ C e^{-(2/3) t^{3/2}}`, `t ≥ 0`): uniformly for `τ ∈ (0, 1)`, `v ≤ -1`:
`|I_half(-v, τ)| + |J_{3/2}(v, τ)| ≤ C e^{-|v|^{3/2}/C}`.  Consumer: A5 (7c) (`J_{3/2}` term of `E4` on the lobe `v ≤ -1`, which `E4b` lines 4-5
do not cover: it states `J_{3/2}` only for `v ≥ 1` and `|v| ≤ 4`) and the lobe part of the leading transform term.  Satisfiable: elementary
(`s + 2^{2/3}|v| ≥ 0`, `(s + a)^{3/2} ≥ s^{3/2} + a^{3/2}`); proved below (`e4bLobe`). -/
def E4bLobe : Prop := ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ v : ℝ, v ≤ -1 →
  |Ihalf (-v) τ| + |J32 v τ| ≤ C * Real.exp (-(|v| ^ (3 / 2 : ℝ) / C))

/-- **`E4cAll`: the variable-`τ` primitive `P = Pprim` on all of `ℝ`** (C14 proof, TeX lines 1276-1284: "both primitives are bounded on bounded windows and
decay exponentially on the lobe"; `P(v, τ) = ∫_{-∞}^v [I_half(-s, τ) - 1_{s>0} √π (2^{2/3} s)^{-1/2} e^{-2^{2/3} τ s}] ds` up to the constant
`-(√π/2^{2/3})`, `Pprim`).  For `τ ∈ (0, 1]`: (i) `|P(v, τ)| ≤ C (1 + v_+)^{-1}` and `|∂_τ P(v, τ)| ≤ C (1 + v_+)^{-1/2}` for **all** `v` (`E4c` is the
case `v ≥ 2`: `E4cAll → E4c`, `e4cAll_toE4c`); (ii) for `v ≤ -1` both are `≤ C e^{-|v|^{3/2}/C}`; (iii) `v ↦ P(v, τ)` is continuous and, for `v ≠ 0`, has derivative
`∂_v P = -(2^{2/3}/√π)(I_half(-v, τ) - 1_{v>0} √π (2^{2/3} v)^{-1/2} e^{-2^{2/3} τ v})` (the `v`-derivative form of the primitive identity
`ihalf_integral_sub_main_eq_pprim`, which is proved only integrated and for `S ≥ 0`; at `v = 0` the derivative has the integrable singularity `v^{-1/2}`).
Consumer: A5 (7d): `∫ L_c ∂_v P(v, τ_v) dv = [L_c P] - ∫ L_c' P - ∫ L_c τ_v' ∂_τ P` over the whole window including the lobe and `|v| ≤ 2`
(the surviving integral is `∫ L_c √π X^{-1/2}`).  Satisfiable: `P(v, τ) = ∫_0^∞ s^{-1/2} e^{-τ s} B(s - X) ds`, `B = ∫_{-∞}^t Ai - 1_{t>0}`,
`C = tB - Ai'`, `C' = B`; for `∂_τ P` one integration by parts gives `|∂_τ P| ≤ ∫ |w_1'| |C(s - X)| ds`, `|w_1'| ≤ s^{-1/2}`, uniformly bounded for bounded `X`;
for `X → -∞` all of `B, C` decay like `e^{-(2/3)|X|^{3/2}}`; the derivative is `B' = Ai - δ_0`.  Numerical check (`amend_checks.py`, scipy): the `v`-derivative formula to `10^{-8}`,
`|P| ≤ 0.53`, `|∂_τ P| ≤ 0.20` on `-1 ≤ v ≤ 2` for `τ ∈ {10^{-1}, 10^{-2}, 10^{-3}}`, `P` and `∂_τ P` decaying faster than `e^{-(4/3)|v|^{3/2}}` for `v ≤ -1`.
Proved here: clause (ii) (`pprim_lobe_bound`) and `E4cAll → E4c`; open: the bounded-window clause of (i) (`v ∈ (-1, 2)`: one integration by parts against `C = tB - Ai'`, as in `pprim_X_deriv_bound`
but for `X` of either sign) and (iii). -/
def E4cAll : Prop := ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
  (∀ v : ℝ, |Pprim v τ| ≤ C * (1 + max v 0)⁻¹ ∧
      |deriv (fun t => Pprim v t) τ| ≤ C * (1 + max v 0) ^ (-(1 / 2) : ℝ)) ∧
  (∀ v : ℝ, v ≤ -1 → |Pprim v τ| ≤ C * Real.exp (-(|v| ^ (3 / 2 : ℝ) / C)) ∧
      |deriv (fun t => Pprim v t) τ| ≤ C * Real.exp (-(|v| ^ (3 / 2 : ℝ) / C))) ∧
  Continuous (fun v => Pprim v τ) ∧
  ∀ v : ℝ, v ≠ 0 → HasDerivAt (fun w => Pprim w τ)
    (-((2 : ℝ) ^ (2 / 3 : ℝ) / Real.sqrt π) *
      (Ihalf (-v) τ - (if 0 < v then Real.sqrt π * ((2 : ℝ) ^ (2 / 3 : ℝ) * v) ^ (-(1 / 2) : ℝ) *
        Real.exp (-((2 : ℝ) ^ (2 / 3 : ℝ) * τ * v)) else 0))) v

/-! ### 6. `E8vi`: the first sample of the tapered Airy product -/

/-- **`E8vi`: the first sample** (Lemma V `ut:V`, `Π_1 = -d R_1`, with `R_1 = 1 + O(λ + c'^{-1} log c')`; used in the C14 proof, TeX line 1224:
"by Lemma V, the first sample is `-d A(a_1) R_1 = -d + O(|d|(λ + c'^{-1} log c'))`"; and C13 (2), line 1086: `|R_1 - 1| = O(λ + c'^{-1} log c')`):
`|W_D^{tip}(a_1; d)/Ai'(a_1)² + d| ≤ C |d| (λ + c'^{-1} log c')`.
The sum `λ Σ_k k^{-4/3}` bounds the effect of the heights (`ε_{k,u}² ≲ η_k² k^{-2/3} ≲ λ`, `η_k² ≤ λ` for `k ≤ n_0` and `η_k² ≤ Cλ k^{2/3}` beyond) and
`Σ_k |δ_k|/|a_1 - a_k| = O(c'^{-1} log c')` the site shifts `u_k ≠ a_k` for `k > N_split`; so `C` is independent of the buffers (`UniformEst`, not `UniformEstBuf`).
*Consumer:* A5 (5f), the first Airy sample in `Wtip-local`.  *Why a new clause:* it cannot be extracted from `E8 (ii) + (iv) + (v)` (differences of `O(c'^{-1/3})` quantities).
Deviation from the TeX: none (the real part is used, as for the other clauses of `E8`). -/
def E8vi : Prop := UniformEst fun _ C P c d =>
  |(Wtip P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤ C * |d| * (lam c + c⁻¹ * Real.log c)

/-! ### 7. `ECsubReg`: regularity of `C^up_sub` -/

/-- **`ECsubReg`: `C²` regularity of the secant coefficient** (TeX line 815: "`C^up_sub` ... depends only on the outer function and the CFU chart",
"extended real-analytically across `a(x) = 0`"; lines 931: "`C_pre`, `C^up_sub` are smooth on `[x_-, x_split]`").  `C^up_sub` is a function of `x` alone (no `c'`, `δ`, `d`),
so the statement has no shell: there are `r_0, C > 0` such that `C^up_sub` is `C²` on `[ξ_* - r_0, ξ_* + r_0]` with `|C^up_sub| + |C^up_sub'| + |C^up_sub''| ≤ C`
(one-sided derivatives at the endpoints).  The window `[x_-, x_split]` lies in it for `r_* ≤ r_0` and `ν_0max` small (`x_split - ξ_* ≤ r_0`).
*Consumer:* A5 S6, the midpoint rule for `F_2(v) = D_c C^up_sub c'^{-1/3} X^{1/2} e^{-τ_v X}` (`C²` in `v` is needed; with `C¹` only the midpoint error loses a `log c'`:
`c'^{-4/3} log² c'`); the `L_c'`-type bounds.  `E4` gives only `|C_pre'| ≤ C` and nothing on `C^up_sub`.  *Proof package:* `E4`/`E0` (a property of `B_0`, `ampB0_smooth`, `B0ev_eq_evenPart`).
Satisfiable: `B_0(s; a)` is holomorphic near `(0, 0)` (the removable singularity `B0` fills in), `a(x)` is real-analytic with `a'(ξ_*) ≠ 0`, and the divided difference is analytic through `a = 0`.
Deviation: not a statement of `E4` (it would cost the `E4` proof nothing, but `E4` is proved with `CsubUp` only `C¹`). -/
def ECsubReg : Prop := ∃ r0 C : ℝ, 0 < r0 ∧ 0 < C ∧
  ContDiffOn ℝ 2 CsubUp (Icc (xiStar - r0) (xiStar + r0)) ∧
  ∀ x ∈ Icc (xiStar - r0) (xiStar + r0),
    |CsubUp x| ≤ C ∧ |derivWithin CsubUp (Icc (xiStar - r0) (xiStar + r0)) x| ≤ C ∧
      |iteratedDerivWithin 2 CsubUp (Icc (xiStar - r0) (xiStar + r0)) x| ≤ C

/-! ### 8. The amended assembly goal -/

/-- The conclusion of the assembly goal (`UpperAssemblyGoal` of `UpperEstimates.lean`, unchanged): absolute constants `P : UpperParams` and a record `I`
of `UpperMainInputs` whose `h0`, `x1`, `xs`, `Fc`, `Kδ` are the concrete construction. -/
def UpperAssemblyConclusion : Prop :=
  ∃ (P : UpperParams) (I : UpperMainInputs srcVir Wslit Kedge Gout g1Vir gamma0),
    I.Kδ = P.Kδ ∧ (∀ c d, I.h0 c d = h0Vir P c d) ∧ (∀ c d, I.x1 c d = chi1 P.toCutoffParams c d) ∧
      (∀ c d, I.xs c d = xsplit P.toCutoffParams c) ∧ (∀ c, I.Fc c = FcVir c)

/-- **The amended assembly goal** (A5): `UpperAssemblyGoal` with the amendment Props `E0ii'`, `E4bLobe`, `E4cAll`, `E8vi`, `E10`, `ETauReg`, `ECsubReg` as
further hypotheses.  The conclusion is the same (`UpperAssemblyConclusion`), and `UpperAssemblyGoal` is not edited: once the amendment Props are proved
(each by the package named in `FIVEU_DESIGN.md` 4.7 "U-S amendment (A5)"), `UpperAssemblyGoalA5` is what the assembly packages A1-A5 prove, and `UpperAssemblyGoal`
(or its replacement, with the same hypothesis list as here minus the redundant `E4c`) is the form in which `UpperMainInputs` is delivered.  `E4c` is kept in the list for
literalness: `E4cAll → E4c` (`e4cAll_toE4c`). -/
def UpperAssemblyGoalA5 : Prop :=
  E0 → E0ii' → E1 → E3 → E4 → E4b → E4bLobe → E4c → E4cAll → E5 → E6 → E7 → E8 → E8vi → E9 → E10 → ETauReg → ECsubReg →
    UpperAssemblyConclusion

/-- `UpperAssemblyGoal` is the goal with the conclusion `UpperAssemblyConclusion` (the two definitions agree). -/
theorem upperAssemblyGoal_iff :
    UpperAssemblyGoal ↔ (E0 → E1 → E3 → E4 → E4b → E4c → E5 → E6 → E7 → E8 → E9 → UpperAssemblyConclusion) :=
  Iff.rfl

/-- The amended goal follows from the old one (extra hypotheses are only easier): the amendment changes what must be *proved*, not the target. -/
theorem upperAssemblyGoalA5_of_goal (h : UpperAssemblyGoal) : UpperAssemblyGoalA5 :=
  fun h0 _ h1 h3 h4 h4b _ h4c _ h5 h6 h7 h8 _ h9 _ _ _ => h h0 h1 h3 h4 h4b h4c h5 h6 h7 h8 h9

/-! ### 9. Small proved consequences -/

/-- `E4cAll` contains `E4c` (`v ≥ 2`: `(1 + v)^{-1} ≤ v^{-1}`, `(1 + v)^{-1/2} ≤ v^{-1/2}`). Class: proved. -/
theorem e4cAll_toE4c (h : E4cAll) : E4c := by
  obtain ⟨C, hC, hall⟩ := h
  refine ⟨C, hC, fun v τ hv hτ hτ1 => ?_⟩
  have hv0 : 0 < v := by linarith only [hv]
  obtain ⟨h1, -⟩ := hall τ hτ hτ1
  have hm : max v 0 = v := max_eq_left hv0.le
  obtain ⟨a1, a2⟩ := h1 v
  rw [hm] at a1 a2
  refine ⟨a1.trans ?_, a2.trans ?_⟩
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hv0 (by linarith only)) hC.le
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hv0 (by linarith only) (by norm_num)) hC.le

/-- The `Ai` decay on the forbidden side in the form used on the lobe: for `s ≥ 0`, `a ≥ 1`,
`|Ai(s + a)| ≤ (e^{2/3}/(2√π)) e^{-(2/3) a^{3/2}} e^{-(2/3) s}` (`(s+a)^{3/2} ≥ a^{3/2} + s^{3/2} ≥ a^{3/2} + s - 1`). -/
lemma abs_airyAi_add_le {s a : ℝ} (hs : 0 ≤ s) (ha : 1 ≤ a) :
    |airyAi (s + a)| ≤ Real.exp (2 / 3) / (2 * Real.sqrt π) * Real.exp (-(2 / 3) * a ^ (3 / 2 : ℝ)) *
      Real.exp (-(2 / 3) * s) := by
  have ht : 0 < s + a := by linarith only [hs, ha]
  have h1 := airyAi_abs_le ht
  have hsup : s ^ (3 / 2 : ℝ) + a ^ (3 / 2 : ℝ) ≤ (s + a) ^ (3 / 2 : ℝ) :=
    Real.add_rpow_le_rpow_add hs (by linarith only [ha]) (by norm_num)
  have hs32 : s - 1 ≤ s ^ (3 / 2 : ℝ) := by
    by_cases hs1 : 1 ≤ s
    · have : s ^ (1 : ℝ) ≤ s ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
      rw [Real.rpow_one] at this
      linarith only [this]
    · have := Real.rpow_nonneg hs (3 / 2 : ℝ)
      linarith only [this, not_le.mp hs1]
  have hq : (s + a) ^ (-(1 / 4) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hs, ha]) (by norm_num)
  have hπ : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hexp : Real.exp (-(2 / 3) * (s + a) ^ (3 / 2 : ℝ)) ≤
      Real.exp (2 / 3) * Real.exp (-(2 / 3) * a ^ (3 / 2 : ℝ)) * Real.exp (-(2 / 3) * s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hsup, hs32])
  calc |airyAi (s + a)| ≤ 1 / (2 * Real.sqrt π) * (s + a) ^ (-(1 / 4) : ℝ) *
        Real.exp (-(2 / 3) * (s + a) ^ (3 / 2 : ℝ)) := h1
    _ ≤ 1 / (2 * Real.sqrt π) * 1 * (Real.exp (2 / 3) * Real.exp (-(2 / 3) * a ^ (3 / 2 : ℝ)) *
        Real.exp (-(2 / 3) * s)) := by
      gcongr
    _ = _ := by ring

/-- `(2^{2/3} w)^{3/2} = 2 w^{3/2}` for `w ≥ 0`. -/
lemma two_rpow_mul_rpow_three_halves {w : ℝ} (hw : 0 ≤ w) :
    ((2 : ℝ) ^ (2 / 3 : ℝ) * w) ^ (3 / 2 : ℝ) = 2 * w ^ (3 / 2 : ℝ) := by
  rw [Real.mul_rpow (by positivity) hw, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- **Lobe decay of a weighted moment** `∫_0^∞ s^p e^{-τ s} f(s + a) ds`, `p > -1`, `τ ≥ 0`, `a ≥ 1`, for any measurable `f` with
`|f(s + a)| ≤ K_0 e^{-(2/3) a^{3/2}} e^{-(2/3) s}` (`s ≥ 0`, `a ≥ 1`): the moment is `≤ K e^{-(2/3) a^{3/2}}`. -/
lemma lobe_moment_gen {f : ℝ → ℝ} (_hf : Measurable f) {K0 : ℝ} (hK0nn : 0 ≤ K0)
    (hbd : ∀ s a : ℝ, 0 ≤ s → 1 ≤ a →
      |f (s + a)| ≤ K0 * Real.exp (-(2 / 3) * a ^ (3 / 2 : ℝ)) * Real.exp (-(2 / 3) * s))
    {p : ℝ} (hp : -1 < p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ a : ℝ, 0 ≤ τ → 1 ≤ a →
      |∫ s in Ioi (0 : ℝ), s ^ p * Real.exp (-(τ * s)) * f (s + a)| ≤
        K * Real.exp (-(2 / 3) * a ^ (3 / 2 : ℝ)) := by
  set W : ℝ := ∫ s in Ioi (0 : ℝ), airyLaplaceWeight p (2 / 3) s with hW
  have hint := integrableOn_airyLaplaceWeight hp (by norm_num : (0 : ℝ) < 2 / 3)
  have hWnn : 0 ≤ W := setIntegral_nonneg measurableSet_Ioi fun s hs =>
    airyLaplaceWeight_nonneg p _ (le_of_lt hs)
  refine ⟨K0 * W, by positivity, fun τ a hτ ha => ?_⟩
  have hg : IntegrableOn (fun s => K0 * Real.exp (-(2 / 3) * a ^ (3 / 2 : ℝ)) *
      airyLaplaceWeight p (2 / 3) s) (Ioi 0) := hint.const_mul _
  have hle := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun s : ℝ => s ^ p * Real.exp (-(τ * s)) * f (s + a)) hg (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs0.le p),
      abs_of_nonneg (Real.exp_pos (-(τ * s))).le]
    have hAi := hbd s a hs0.le ha
    have hτs : Real.exp (-(τ * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hτ, hs0])
    have hsp := Real.rpow_nonneg hs0.le p
    calc s ^ p * Real.exp (-(τ * s)) * |f (s + a)|
        ≤ s ^ p * 1 * (K0 * Real.exp (-(2 / 3) * a ^ (3 / 2 : ℝ)) * Real.exp (-(2 / 3) * s)) := by
          gcongr
      _ = _ := by
          simp only [airyLaplaceWeight]
          rw [show -((2 / 3 : ℝ) * s) = -(2 / 3) * s by ring]
          ring)
  rw [Real.norm_eq_abs] at hle
  refine hle.trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

/-- **Lobe decay of a weighted Airy moment** `∫_0^∞ s^p e^{-τ s} Ai(s + a) ds`, `p > -1`, `τ ≥ 0`, `a ≥ 1`: `≤ K_p e^{-(2/3) a^{3/2}}`. -/
lemma lobe_moment_bound {p : ℝ} (hp : -1 < p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ a : ℝ, 0 ≤ τ → 1 ≤ a →
      |∫ s in Ioi (0 : ℝ), s ^ p * Real.exp (-(τ * s)) * airyAi (s + a)| ≤
        K * Real.exp (-(2 / 3) * a ^ (3 / 2 : ℝ)) :=
  lobe_moment_gen continuous_airyAi.measurable
    (K0 := Real.exp (2 / 3) / (2 * Real.sqrt π)) (by positivity) (fun _ _ hs ha => abs_airyAi_add_le hs ha) hp

/-- The first Airy primitive on the lobe: for `t ≥ 1`, `|B(t)| = ∫_t^∞ |Ai| ≤ (3/2) (e^{2/3}/(2√π)) e^{-(2/3) t^{3/2}}`. -/
lemma abs_airyPrimB_le {t : ℝ} (ht : 1 ≤ t) :
    |airyPrimB t| ≤ 3 / 2 * (Real.exp (2 / 3) / (2 * Real.sqrt π)) * Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) := by
  set K0 : ℝ := Real.exp (2 / 3) / (2 * Real.sqrt π) with hK0
  have hπ : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have ht0 : 0 < t := by linarith only [ht]
  have hB : airyPrimB t = -∫ r in Ioi t, airyAi r := by
    change (if 0 < t then 0 else 1) - ∫ r in Ioi t, airyAi r = _
    rw [ite_eq_left ht0]; ring
  have hg : IntegrableOn (fun r : ℝ => K0 * Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) * Real.exp ((2 / 3) * t) *
      Real.exp (-(2 / 3) * r)) (Ioi t) :=
    (exp_neg_integrableOn_Ioi t (by norm_num : (0 : ℝ) < 2 / 3)).const_mul _
  have hle := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi t))
    (f := fun r : ℝ => airyAi r) hg (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrt : t < r := hr
    have h := abs_airyAi_add_le (s := r - t) (a := t) (by linarith only [hrt]) ht
    rw [show r - t + t = r by ring] at h
    rw [Real.norm_eq_abs]
    refine h.trans (le_of_eq ?_)
    rw [show -(2 / 3 : ℝ) * (r - t) = (2 / 3) * t + -(2 / 3) * r by ring, Real.exp_add]
    ring)
  rw [Real.norm_eq_abs] at hle
  have hint : ∫ r in Ioi t, K0 * Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) * Real.exp ((2 / 3) * t) *
      Real.exp (-(2 / 3) * r) = K0 * Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) * Real.exp ((2 / 3) * t) *
        (3 / 2 * Real.exp (-(2 / 3) * t)) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-(2 / 3) : ℝ) < 0)]
    ring
  rw [hB, abs_neg]
  refine hle.trans (le_of_eq ?_)
  rw [hint]
  have : Real.exp ((2 / 3) * t) * Real.exp (-(2 / 3) * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc K0 * Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) * Real.exp ((2 / 3) * t) * (3 / 2 * Real.exp (-(2 / 3) * t))
      = 3 / 2 * K0 * Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) * (Real.exp ((2 / 3) * t) * Real.exp (-(2 / 3) * t)) := by ring
    _ = _ := by rw [this]; ring

/-- `|B(s + a)| ≤ K_B e^{-(2/3) a^{3/2}} e^{-(2/3) s}` for `s ≥ 0`, `a ≥ 1` (`B = airyPrimB`; the lobe form of `abs_airyPrimB_le`). -/
lemma abs_airyPrimB_add_le {s a : ℝ} (hs : 0 ≤ s) (ha : 1 ≤ a) :
    |airyPrimB (s + a)| ≤ 3 / 2 * (Real.exp (2 / 3) / (2 * Real.sqrt π)) * Real.exp (2 / 3) *
      Real.exp (-(2 / 3) * a ^ (3 / 2 : ℝ)) * Real.exp (-(2 / 3) * s) := by
  have h := abs_airyPrimB_le (t := s + a) (by linarith only [hs, ha])
  have hsup : s ^ (3 / 2 : ℝ) + a ^ (3 / 2 : ℝ) ≤ (s + a) ^ (3 / 2 : ℝ) :=
    Real.add_rpow_le_rpow_add hs (by linarith only [ha]) (by norm_num)
  have hs32 : s - 1 ≤ s ^ (3 / 2 : ℝ) := by
    by_cases hs1 : 1 ≤ s
    · have : s ^ (1 : ℝ) ≤ s ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
      rw [Real.rpow_one] at this
      linarith only [this]
    · have := Real.rpow_nonneg hs (3 / 2 : ℝ)
      linarith only [this, not_le.mp hs1]
  have hexp : Real.exp (-(2 / 3) * (s + a) ^ (3 / 2 : ℝ)) ≤
      Real.exp (2 / 3) * Real.exp (-(2 / 3) * a ^ (3 / 2 : ℝ)) * Real.exp (-(2 / 3) * s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hsup, hs32])
  have hπ : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  calc |airyPrimB (s + a)| ≤ 3 / 2 * (Real.exp (2 / 3) / (2 * Real.sqrt π)) *
        Real.exp (-(2 / 3) * (s + a) ^ (3 / 2 : ℝ)) := h
    _ ≤ 3 / 2 * (Real.exp (2 / 3) / (2 * Real.sqrt π)) *
        (Real.exp (2 / 3) * Real.exp (-(2 / 3) * a ^ (3 / 2 : ℝ)) * Real.exp (-(2 / 3) * s)) := by gcongr
    _ = _ := by ring

/-- **`E4bLobe`** (`E4b` on the lobe `v ≤ -1`): `|I_half(-v, τ)| + |J_{3/2}(v, τ)| ≤ C e^{-|v|^{3/2}/C}`, from the Airy decay
`|Ai(t)| ≲ e^{-(2/3) t^{3/2}}`, `t ≥ 1`, and `(s + a)^{3/2} ≥ a^{3/2} + s - 1`, `a = 2^{2/3}|v|`, `a^{3/2} = 2|v|^{3/2}`.
Class: proved (`τ ∈ (0, 1)`; the same proof gives every `τ ≥ 0`). -/
theorem e4bLobe : E4bLobe := by
  obtain ⟨K1, hK1, h1⟩ := lobe_moment_bound (p := -(1 / 2)) (by norm_num)
  obtain ⟨K2, hK2, h2⟩ := lobe_moment_bound (p := 1 / 2) (by norm_num)
  set M : ℝ := Real.sqrt π * K1 + K2 with hM
  have hπ : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hMnn : 0 ≤ M := by positivity
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun τ hτ _ v hv => ?_⟩
  have hvabs : |v| = -v := abs_of_nonpos (by linarith only [hv])
  have hw : 1 ≤ |v| := by rw [hvabs]; linarith only [hv]
  have hk : (1 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have ha : 1 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * |v| := by nlinarith only [hk, hw]
  have ha3 : ((2 : ℝ) ^ (2 / 3 : ℝ) * |v|) ^ (3 / 2 : ℝ) = 2 * |v| ^ (3 / 2 : ℝ) :=
    two_rpow_mul_rpow_three_halves (abs_nonneg v)
  have hE : Real.exp (-(2 / 3) * ((2 : ℝ) ^ (2 / 3 : ℝ) * |v|) ^ (3 / 2 : ℝ)) =
      Real.exp (-(4 / 3) * |v| ^ (3 / 2 : ℝ)) := by rw [ha3]; congr 1; ring
  have hI : |Ihalf (-v) τ| ≤ Real.sqrt π * K1 * Real.exp (-(4 / 3) * |v| ^ (3 / 2 : ℝ)) := by
    have := h1 τ ((2 : ℝ) ^ (2 / 3 : ℝ) * |v|) hτ.le ha
    rw [hE] at this
    unfold Ihalf
    rw [abs_mul, abs_of_pos hπ]
    have e : ∀ s : ℝ, s + (2 : ℝ) ^ (2 / 3 : ℝ) * -v = s + (2 : ℝ) ^ (2 / 3 : ℝ) * |v| := fun s => by
      rw [hvabs]
    simp_rw [e]
    calc Real.sqrt π * |∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * Real.exp (-(τ * s)) *
          airyAi (s + (2 : ℝ) ^ (2 / 3 : ℝ) * |v|)|
        ≤ Real.sqrt π * (K1 * Real.exp (-(4 / 3) * |v| ^ (3 / 2 : ℝ))) := by gcongr
      _ = _ := by ring
  have hJ : |J32 v τ| ≤ K2 * Real.exp (-(4 / 3) * |v| ^ (3 / 2 : ℝ)) := by
    have := h2 τ ((2 : ℝ) ^ (2 / 3 : ℝ) * |v|) hτ.le ha
    rw [hE] at this
    unfold J32
    have e : ∀ s : ℝ, s - (2 : ℝ) ^ (2 / 3 : ℝ) * v = s + (2 : ℝ) ^ (2 / 3 : ℝ) * |v| := fun s => by
      rw [hvabs]; ring
    simp_rw [e]
    exact this
  have hx : 0 ≤ |v| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg v) _
  have hexp : Real.exp (-(4 / 3) * |v| ^ (3 / 2 : ℝ)) ≤ Real.exp (-(|v| ^ (3 / 2 : ℝ) / max M 1)) := by
    refine Real.exp_le_exp.mpr ?_
    have hm1 : 1 ≤ max M 1 := le_max_right _ _
    have : |v| ^ (3 / 2 : ℝ) / max M 1 ≤ |v| ^ (3 / 2 : ℝ) := div_le_self hx hm1
    linarith only [this, hx]
  calc |Ihalf (-v) τ| + |J32 v τ|
      ≤ M * Real.exp (-(4 / 3) * |v| ^ (3 / 2 : ℝ)) := by
        have := add_le_add hI hJ
        calc _ ≤ _ := this
          _ = _ := by rw [hM]; ring
    _ ≤ max M 1 * Real.exp (-(|v| ^ (3 / 2 : ℝ) / max M 1)) := by
        gcongr
        exact le_max_left _ _

/-- **The lobe clause of `E4cAll`** (ii): for `v ≤ -1`, `τ ∈ (0, 1]`, `|P(v, τ)| + |∂_τ P(v, τ)| ≤ C e^{-|v|^{3/2}/C}`.  Proved from the decay of the first Airy
primitive on the lobe (`abs_airyPrimB_add_le`) and `hasDerivAt_pprim`.  Class: proved.  (The remaining clauses of `E4cAll`, the bounded window and the `v`-derivative form,
are not proved here.) -/
theorem pprim_lobe_bound : ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ v : ℝ, v ≤ -1 →
    |Pprim v τ| ≤ C * Real.exp (-(|v| ^ (3 / 2 : ℝ) / C)) ∧
      |deriv (fun t => Pprim v t) τ| ≤ C * Real.exp (-(|v| ^ (3 / 2 : ℝ) / C)) := by
  obtain ⟨K1, hK1, h1⟩ := lobe_moment_gen (f := airyPrimB) airyPrimB_measurable
    (K0 := 3 / 2 * (Real.exp (2 / 3) / (2 * Real.sqrt π)) * Real.exp (2 / 3)) (by positivity)
    (fun _ _ hs ha => abs_airyPrimB_add_le hs ha) (p := -(1 / 2)) (by norm_num)
  obtain ⟨K2, hK2, h2⟩ := lobe_moment_gen (f := airyPrimB) airyPrimB_measurable
    (K0 := 3 / 2 * (Real.exp (2 / 3) / (2 * Real.sqrt π)) * Real.exp (2 / 3)) (by positivity)
    (fun _ _ hs ha => abs_airyPrimB_add_le hs ha) (p := 1 / 2) (by norm_num)
  set M : ℝ := K1 + K2 with hM
  have hMnn : 0 ≤ M := by positivity
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun τ hτ _ v hv => ?_⟩
  have hvabs : |v| = -v := abs_of_nonpos (by linarith only [hv])
  have hw : 1 ≤ |v| := by rw [hvabs]; linarith only [hv]
  have hk : (1 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have ha : 1 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * |v| := by nlinarith only [hk, hw]
  have ha3 : ((2 : ℝ) ^ (2 / 3 : ℝ) * |v|) ^ (3 / 2 : ℝ) = 2 * |v| ^ (3 / 2 : ℝ) :=
    two_rpow_mul_rpow_three_halves (abs_nonneg v)
  have hE : Real.exp (-(2 / 3) * ((2 : ℝ) ^ (2 / 3 : ℝ) * |v|) ^ (3 / 2 : ℝ)) =
      Real.exp (-(4 / 3) * |v| ^ (3 / 2 : ℝ)) := by rw [ha3]; congr 1; ring
  have e : ∀ s : ℝ, s - (2 : ℝ) ^ (2 / 3 : ℝ) * v = s + (2 : ℝ) ^ (2 / 3 : ℝ) * |v| := fun s => by
    rw [hvabs]; ring
  have hP : |Pprim v τ| ≤ K1 * Real.exp (-(4 / 3) * |v| ^ (3 / 2 : ℝ)) := by
    have := h1 τ ((2 : ℝ) ^ (2 / 3 : ℝ) * |v|) hτ.le ha
    rw [hE] at this
    unfold Pprim
    simp_rw [e]
    exact this
  have hD : |deriv (fun t => Pprim v t) τ| ≤ K2 * Real.exp (-(4 / 3) * |v| ^ (3 / 2 : ℝ)) := by
    have := h2 τ ((2 : ℝ) ^ (2 / 3 : ℝ) * |v|) hτ.le ha
    rw [hE] at this
    rw [(hasDerivAt_pprim v (show -(2 / 3 : ℝ) < τ by linarith only [hτ])).deriv, abs_neg]
    simp only [airyLaplaceWeight]
    simp_rw [e]
    exact this
  have hx : 0 ≤ |v| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg v) _
  have hexp : Real.exp (-(4 / 3) * |v| ^ (3 / 2 : ℝ)) ≤ Real.exp (-(|v| ^ (3 / 2 : ℝ) / max M 1)) := by
    refine Real.exp_le_exp.mpr ?_
    have hm1 : 1 ≤ max M 1 := le_max_right _ _
    have : |v| ^ (3 / 2 : ℝ) / max M 1 ≤ |v| ^ (3 / 2 : ℝ) := div_le_self hx hm1
    linarith only [this, hx]
  have hmM : M ≤ max M 1 := le_max_left _ _
  refine ⟨hP.trans ?_, hD.trans ?_⟩
  · exact mul_le_mul (by linarith only [hmM, hK2, hM]) hexp (Real.exp_pos _).le
      (lt_of_lt_of_le one_pos (le_max_right _ _)).le
  · exact mul_le_mul (by linarith only [hmM, hK1, hM]) hexp (Real.exp_pos _).le
      (lt_of_lt_of_le one_pos (le_max_right _ _)).le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.pprim_lobe_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pprim_lobe_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.e4bLobe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4bLobe

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.e4cAll_toE4c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4cAll_toE4c

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
