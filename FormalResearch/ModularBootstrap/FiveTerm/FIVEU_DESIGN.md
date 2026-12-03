# FIVE-U design: the sharp upper bound by the exact comb with smoothing

Scope: PLAN.md row FIVE-U (`cts:smooth-env`, `cts:tip-shared`, `cts:upper-design`, `cts:regionII-floor`,
`cts:shifted-langer`, `pm:tip-match`, `cts:upper-vac`, `cts:transfer` upper half, `thm:spinless-expansion` upper
half). New files in `FiveTerm/Upper*.lean`; the one planned edit of an existing file is U-S's change to `UpperMainInputs` (section 4.2); U-Ai adds `Special/AirySiteCurve.lean`. Source:
`CFT/modular_bootstrap/paper/constant_term_slit_strip.tex` (Lemmas C10-C15), `five_term_roadmap.tex`
(`app:gp-construct`...`app:gp-assembly`), `modular_bootstrap_gap_proof.tex` (reduction to a phase threshold).

## 1. What the upper bound is, and where the work is

The test is `g = (h_0 - H h_0)/2`, `h_0 = E_delta B_D`: `E_delta` is the strip form of `F_delta = m_delta F_*`
(`F_*` the exact minimiser of `cts:main`, `m_delta` the square-root regulariser, `delta = K c'^{-1} log c'`),
`B_D` a Blaschke comb with a real first zero at Airy position `|a_1| + d`, Airy-phase sites for `k <= N_split`,
shifted CFU quantiles for `k >= 2 N_split`, and every site `k >= 2` split into a conjugate pair whose height follows
the phase-locked detuning `R_delta`. The assembly (`app:gp-assembly`) has three parts.

* **A. Phase-to-dimension and choice of `d` (pure real analysis).** Choose `d` from the vacuum expansion
  `V/F_c = -d + (c'^{-1/3}/c_*) B[F_delta] + O(c'^{-4/3} log c')`, check `g_vac > 0`, feasibility at
  `t(chi_1') + C c'^{-1} log c'`, convert the first-site phase through the Langer chart.
* **B. The constants:** `J[F_delta] - c_0^* <= C delta^2`, `B[F_delta] = -alpha_tip delta/2 + O(delta^2)`
  (`cts:smooth-env` (1)).
* **C. The estimates (U1)-(U4)** behind the family: membership and the vacuum identity of `h_0` (K7 with an
  envelope), Region II (branch-cut-wrapped saddle descent, product comparison on the hole), Region I (Laplace-Airy
  representation, shifted Langer identity, quantile and pair-height bookkeeping), the vacuum expansion with the
  tip-dipole cancellation `pm:tip-match`.

A and B are done (section 3), and so is `cts:smooth-env` (2)-(3) (`outerS3`, `outerS4`). C is the bulk of the work and is **not** done: it is the content of C11-C14; section 4 fixes the construction and splits it into packages.

## 2. Interface decisions (generic in `(W, K, g_1, G)`, and in the source)

* The outer-function side is `OuterDatum W K g1 G` (FIVE-0). Every lemma of B takes it as a hypothesis, so
  Virasoro is the instance `gout_outerDatum_g1Out` (with `g1Out = g1Vir`) and the fixed-weight case needs only another
  datum (FIVE-W: the datum for `(w,Q)`, `g1`, `g3` from `ctu:jets`).
* The source side is `ShiftSource` (PM-0), not `FixedWeightProblem`: `T_V`, `Delta_best`, `IsFeasible`, `TestClass`
  exist for it, `ShiftSource.ofProblem` embeds `FixedWeightProblem` with `rfl` bridges, so `FixedWeightProblem` and
  PM mixtures are instances and no duplicate is needed. Everything in A is stated for an arbitrary `src : ShiftSource`.
* The five-term constants enter only through `(c_0, gamma_0)` (`c0StarOf g1`, `gamma0Of g1 g3`; Virasoro `c0Star`,
  `gamma0`), so the chart conversion is generic in two reals (`dimension_le_of_phase_le`).
* **The interface between A and C is the Prop `SharpUpperFamily src W K G g1 gamma0`** (`UpperAssembly.lean`): a family
  `g(c', d)` with (U1) test-class membership, (U4) the vacuum expansion, (U2)-(U4) positivity beyond
  `t(chi_1(c',d)) + C_1 c'^{-1} log c'`, and the first-site phase relation `eq:gp-first-site`. Constants `K_delta, C_V,
  C_1, C_tau` are independent of the shift range `D`; only the threshold depends on `D`. Each lemma of C proves some
  fields of it for the concrete construction of section 4.3.
  This is a named hypothesis of the paper's own reduction (`gp:U`) split into its estimates, not the conclusion:
  the conclusion is the dimension-level expansion, and the choice of `d`, the sign of `g_vac`, feasibility and the
  chart inversion are proved from the fields.

## 3. Delivered slices (all `lake build`, axioms `[propext, Classical.choice, Quot.sound]`)

| module | content | label |
|---|---|---|
| `UpperSmoothEnv` | `fDelta`, `combB`; `fDelta_hAdm` (`F_delta in H_adm`, `F_delta'(0) = -g1 - delta/2`), zero-free, `F_delta(0)=1`, `0 <= J - c0 <= 25 alpha_C delta^2`, `B[F_*] = 0`, `|B[F_delta] + alpha_tip delta/2| <= 25 alpha_C delta^2`; Virasoro instance `smooth_env_one_virasoro` | `cts:smooth-env` (1) |
| `UpperPhaseChart` | `tauPhase`, `dimension_chart_expansion` (`|Delta - (c/Lambda_V + (2 xi/3) c eps + K_2 c eps^2)| <= 6 c eps^3`), `phase_poly_bound`, **`dimension_le_of_phase_le`**: `tau(x) <= tau_* + C c^{-2} log c  =>  c/12 + c x^2/3 <=` five-term `+ C_+ c^{-1} log c`, generic in `(c_0, gamma_0)` | `gp:E5`, end of `eq:gp-upper-final` |
| `UpperTipMatch` | `tip_match` (unconditional): the slit coordinate expansion from `cosh(pi x) = sqrt2 (1+y^2)/(1-y^2)`, `kTip = 32 (sqrt Y)^3/(9 pi^2)`, and the tip-dipole estimate `O(c'^{-1} (lambda S)^{1/2})` in the paper's variables, `kappaComb` (`kappa^{3/2} = 3 pi/2`) | `pm:tip-match` (C14_0) |
| `UpperDetuning` | `fStar_edge_eq` (`K F_*(e^{-i psi}) = q F_*(iy)`, generic in the datum), `fDelta_edge_ratio` (`|F_d(iy)+K F_d| = D_d |F_d(iy)|`, `|K F_d| = R_d |F_d(iy)|`), `detuneD_bounds` (`1 < D <= 1+R`, `R/10 <= D-1`, `D <= 1+sqrt2`), `detuneR_pow4_bounds`, `1+sqrt2 < cosh(pi/2)` | `cts:smooth-env` (3), `R_delta`, `D_delta` |
| `UpperPairPhi`, `UpperPairTaylor`, `UpperPairDrift`, `UpperPairGamma`, `UpperTipSharedD` | `pair_cancel`, `ScaleHyp.taylor`, `pair_drift` (b1, explicit constants, with weight-jump terms), `pair_drift_gamma` (b2), `tipShared_d` | `cts:tip-shared` (b1), (b2), (d) |
| `UpperMainInputs` | skeleton: `UpperMainInputs` (fields `c11_membership`, `c11_first_site`, `c12_regionII`, `c13_regionI`, `c14_vacuum` over an abstract comb `h0`; the test is `upperTest = pairOdd u (hankelTransform w u)`), `sharpUpperFamily_of_inputs`, `sharp_upper_of_inputs`, `spinless_upper_of_inputs`; concrete open statements `AiryLinearMoment` (tip-shared (a)), `AiryPrimitiveDecay` (tip-shared (c)) | skeleton |
| `Asymptotics/RiccatiBarrier`, `Asymptotics/MidpointRule` | phase-free cores: `nonpos_of_deriv_ge_mul`, `abs_le_of_riccati_barrier` (comparison for the unstable branch of a Riccati equation: `e' = p e - r`, `p >= 1`, `|r| <= p rho - rho'` gives `|e| <= rho`); `midpoint_remainder` (`|f(c) - int_cell f| <= B/12` from `|f''| <= B`) | shared (Paper I may use) |
| `Special/AiryLogDerivAsym` | `riccG_threeTerm`: `|Ai'/Ai + sqrt x + 1/(4x) - 5/(32 x^{5/2})| <= x^{-4}` (`x >= 1`); `airy_sq_sub_x_asymp`: `|(Ai'/Ai)^2 - x - 1/(2 sqrt x) + 1/(4x^2)| <= 5 x^{-7/2}`; `airy_zero_sum_asymp`: the Hadamard sum rule with this two-term asymptotics | `cts:tip-shared` (a), input |
| `Special/AiryMomentCells`, `AiryMomentLimit`, `AiryZeroLinearMoment` | cell estimates (`cphi_cell`, `dcell_bound`, `dcell_tendsto`, `cphi_integral = 1/(2 sqrt x)`), the limits `x^3 * (...)` as `x -> infinity` (`head_tendsto`, `diff_tsum_tendsto`, `dcell_tsum_tendsto`), **`moment_identity`** `sum_n (m_n - kappa c_n^{2/3}) + kappa sum_n d_0(c_n) = kappa int_0^{1/4} u^{2/3}` and `moment_finite`; `airyZero_linear_moment` | `cts:tip-shared` (a) / `cts:airy-sum-zero` |
| `UpperAiryMoment` | **`airyLinearMoment : AiryLinearMoment`** (unconditional) | `cts:tip-shared` (a) |
| `Special/AiryPrimitiveNeg`, `UpperAiryPrimitive` | `Bneg_decay` (`|B| <= 16 |t|^{-3/4}`, `|tB - Ai'| <= 16 |t|^{-5/4}`, one integration by parts with `Ai'' = x Ai`, envelope bounds only), **`airyPrimitiveDecay : AiryPrimitiveDecay`** (unconditional) | `cts:tip-shared` (c) |
| `UpperAssembly` | `SharpUpperFamily`; **`sharp_upper_of_family`** (any `ShiftSource`) and **`spinless_upper_of_family`** (`Delta_best <= ... + c0Star + c1Langer c^{-1/3} + d2Star c^{-2/3} + C c^{-1} log c`) | `cts:transfer` and `thm:spinless-expansion`, upper half, **modulo `SharpUpperFamily`** |

## 4. What remains: the concrete construction and the package split (design of 2026-11-30)

`SharpUpperFamily` is reached through `UpperMainInputs` (`sharpUpperFamily_of_inputs`). What is missing is (i) the
concrete comb `h_0 = E_delta B_D` and (ii) the analytic lemmas C11-C14 for it. This section fixes (i) exactly and splits
(ii) into packages that can run in parallel once one statements package (U-S) is on a branch. TeX: `constant_term_slit_strip.tex`
lines 682-1300 (`cts:s6`); every symbol below is defined there.

### 4.1 Already in Lean (do not redo)

* **`cts:smooth-env` (2)-(3) are proved for Virasoro**: `OuterStrip.outerS3 : OuterS3`, `outerS4 : OuterS4`
  (`OuterS3Assembly`; statements in `OuterStripStatements`): the envelope `EeExt δ` (= `ℰ_δ`, even, zero-free on
  `|Im b| < 1/2 + η_δ`, positive on `ℝ`, `= Estripped δ` on the upper half-strip), the branch-point factorisation
  `Ee = (1-(1-δ)ζ_D)^{-1/2} Esm` on `bandUpper (1/16)` with two-sided `Esm` bounds and `C^2` log bounds, the global strip
  bound, both boundary modulus identities; `dphi δ` (`δφ_δ`) with the `C^2` bounds (`OuterS4a`, with the corrected
  `min(r,1)` form), `DeltaPhi δ` (`ΔΦ_δ`) holomorphic with `Re ΔΦ = 0` on `E_+` and `C^2` bounds (`OuterS4b`); `zetaD`,
  `etaDelta` (`η_δ`). These are for `Gout` only (FIVE-W needs the same for the `(w,Q)` datum). Earlier text calling
  C10 (2)-(3) open is superseded.
* Comb machinery: `Upper/Comb/Factors` (`blaschkeT`, `comb_pairProd_hasProdLocallyUniformlyOn`: K1(a) for **arbitrary**
  sites `χ_k ≥ 0` with `∑ e^{-πχ_k} < ∞` and `|ε_k| ≤ 1/8`, holomorphic on `|Im b| < 7/8`, `blaschkePairQ_mono_eps`),
  `Upper/Design/PerturbP` (`pairT`, `designSite`, but `designComb` has a *fixed reference tail*, which the FIVE-U comb does
  not: all its sites are shifted and its heights vary to infinity, so FIVE-U uses its own `∏'`).
* Coordinates: `cumulN` (`N(x)`), `lambdaComb` (`λ`), `chiQuantile`, `siteGap` (`Upper/Comb/ZeroLaw`); `langerTau` (the
  analytic signed Langer `τ(x)`, `Upper/Ramped/LangerTau*`, inverse in `LangerTauInv`) and `tauPhase = (N/k_tip)^{2/3}`
  (`UpperPhaseChart`). They agree on `x ≥ ξ_*`; there is no bridge lemma yet: U-S states it, and the design uses
  `langerTau` (it is the paper's `τ`, analytic across `ξ_*`).
* Airy zeros: `airyZero_second_order` (`|a_n + T^{2/3}(1 + 5/(48T²))| ≤ 2T^{-10/3}`, `T = airyZeroT n`), enough for a
  smooth site curve (4.3).
* Membership for sources: `Mixtures/CrossingB.pmix_crossing_b` runs `fwM_of_decay` for any `ShiftSource` with
  `FloorData`; with decay bounds (C11 (3)) this gives `c11_membership` (finding of section 6: K7 is replaced by decay).
* `cts:tip-shared` (a)-(d), `pm:tip-match`, `cts:smooth-env` (1), the algebraic half of (3) (`UpperDetuning`).

### 4.2 Check of `UpperMainInputs` against the paper (satisfiability)

Read field by field against C11-C15 with the construction of 4.3; no field is stronger than the paper:
`c11_first_site` is `τ̂(χ'_1) = λ(|a_1|+d)/κ_comb` solved for `τ` with `Ψ_δ(0) = 3c_1(δ)/(8√2)`, `Ψ_δ'(0) = γ_0 + O(δ)`
(the `O(δ c'^{-5/3})`, `O(c'^{-7/3})`, `O(|d| c'^{-5/3})` errors are inside `C_τ c'^{-2}`; sign convention `c_1(δ) = -g_1 - δ/2`
as in `fDelta_hAdm`); `c12`/`c13` are C12 (2) and C13 (3) (Lean asks `≥ 0`, the paper proves `> 0`); `c14` is
`cts:Vc-exp` with `V^tot = -g_vac/π`. Quantifiers match the paper (`K_δ, C_V, C_1', C_τ` and `h_0` fixed before `D`; `c_0`
after `D`; `C_buf, C_I, n_0` absolute). Two changes, made in U-S:
1. `Fc` becomes the explicit `FK_c^{(1)} C_*` (`(2√2/(πλ))^{3/2} c'^{1/2} λ/(√3 π) √ξ_* (1-e^{-4πξ_*})² · 4π√κ_comb`), not a free field.
2. C14's vacuum term is the Virasoro one: the construction and `c14_vacuum` are proved for
   `src = ShiftSource.ofProblem virasoroProblem` (the generic-`src` statement stays as the interface; FIVE-W supplies other
   instances). Satisfiability of the full record is then exactly the paper's C11-C14 for this `h_0`.

### 4.3 The construction (package U-S, file `UpperDesign.lean`, definitions only)

Parameters (TeX `cts:cutoffs`): absolute constants `ν_0, K_δ, C_buf, C_I, n_0` as a structure `UpperParams` (positivity
fields only; the size conditions are hypotheses of the lemmas that need them). For `c' > 1`, `d`:
* `δ = K_δ c'^{-1} log c'`, `N = N_split = ⌊ν_0 c'⌋₊`, `j_hole = ⌊c'/log c'⌋₊`, `λ = lambdaComb c'`.
* `M_c(x) = c' cumulN x + dphi δ x/(2π)`; `Ψ_δ(τ) = dphi δ (x(τ)) / (3π k_tip τ^{1/2})` (`τ > 0`), `τ̂ = τ + c'^{-1}Ψ_δ(τ)`,
  `σ̂ = τ̂/λ` (with `τ = langerTau`).
* Shifted quantiles `χ^sh_a = sInf {x ≥ ξ_* | a - 1/4 ≤ M_c x}` (`a ≥ 1`); U-S proves only that this is the solution of
  `M_c(χ^sh_a) = a - 1/4` when `M_c` is continuous and strictly increasing on `[ξ_*, ∞)` (Virasoro, `c_1 > 0`, `c'` large: E1).
* Site curve on the window: `s_Ai(t)` from 4.3.1, `σ̂(χ̃_a) = θ(a/N) s_Ai(a) + (1 - θ(a/N)) σ̂(χ^sh_a)` for `1 ≤ a ≤ 2N`,
  `χ̃_a = χ^sh_a` beyond (`θ` a fixed `C^∞` cutoff, `1` on `(-∞,1]`, `0` on `[2,∞)`; Mathlib `ContDiffBump`/`smoothTransition`).
* First site `χ'_1(d)`: `τ̂(χ'_1) = λ(|a_1| + d)/κ_comb`; `χ'_k = χ̃_k` (`k ≥ 2`).
* Heights (`cts:design`), as an explicit `if` on `k ≤ n_0`, `n_0 < k ≤ N`, `k > N`, with `R_δ` (`UpperDetuning`), `q_sub`,
  `Υ_k`, `τ_reg`, `ε_tip`, `η_II` as defined in the TeX (each a `noncomputable def`; `η = arcosh(1 + rhs)/(2π)`, the rhs
  clipped at `0` so the definition is total; E1 proves the clip is inactive); `ε'_k = η_k / M_c'(χ^sh_k)`.
* `B_D(b) = blaschkeT χ'_1 b · ∏' k, pairT (χ'_{k+2}) (ε'_{k+2}) b`, `h_0 = EeExt δ · B_D`, `upperTest` as now.
* `W_D^tip(u; d)` (C13), `F_even^exact`, `K_s`, the kernels `I_half`, `ΔI`, `M`, `J_{3/2}` (`cts:Ihalf-def`),
  `C_pre`, `C^up_sub`, `B_{0,ev}` (C11 (2)), `Π_n` (Lemma V), `G_geo`, `D_c` (C14).
Where a TeX object is defined through a chart inverse (`V(s;a)`, `x(τ)`), use the existing Lean inverse; if none exists,
define it by `sInf` on the monotone range and leave the inverse property to the package that needs it.

#### 4.3.1 Smooth site curve through the Airy zeros (package U-Ai: **done**, `Special/AirySite{Bump,Main,Curve}.lean`)
**Done (2026-11-30):** `exists_airySiteCurve` (unconditional; `C0 = 400000`, `C = 50000`): `ScaleHyp s s1 s2 s3 C0`, `s k = |a_k|/κ_comb`
for `k ≥ 1`, and `|s - Φ| ≤ Ct^{-4/3}`, `|s' - Φ'| ≤ Ct^{-7/3}`, `|s'' - Φ''| ≤ Ct^{-10/3}`, `|s''' - Φ'''| ≤ Ct^{-10/3}` with
`Φ = airySitePhi t = (t - 1/4)^{2/3}` (`airySitePhi_eq`: `= ((3π/2)(t-1/4))^{2/3}/κ_comb`). The bump is the explicit `C^3` polynomial
`(max(1 - 4x², 0))^4` (so `s` is `C^3`, which is all `ScaleHyp` and the TeX use); no head patch was needed: `s' ≥ t^{-1/3}/8` on
`[1, ∞)` (`airySite1_lower`), using `|e_1| ≤ 1/50` from `airyZero_one`. The design text below is kept as the specification.
Statement: `∃ s s1 s2 s3, ScaleHyp s s1 s2 s3 C0 ∧ ∀ k ≥ 1, s k = |a_k|/κ_comb ∧ |s t - Φ_t| ≤ C t^{-4/3}` with
derivative bounds `|s^{(j)}(t) - Φ^{(j)}_t| ≤ C t^{-4/3-j}` for `j ≤ 2` and `|s'''(t) - Φ'''_t| ≤ C t^{-10/3}` (the bump terms
are `O(k^{-10/3})` in every derivative, so `t^{-13/3}` does not follow; `t^{-10/3} ≤ t^{-7/3}` is what `ScaleHyp` needs). Construction: `s(t) = T(t)^{2/3}(1 + 5/(48T(t)²))/κ_comb
+ ∑_k e_k φ(t - k)` with `T(t) = 3π(4t-1)/8`, `e_k` the `O(k^{-10/3})` remainder of `airyZero_second_order`, `φ` a fixed
smooth bump supported in `(-1/2, 1/2)`, `φ(0) = 1` (so only one bump is active at each `t` and all derivative bounds
are termwise). This replaces the TeX's `θ_Ai^{-1}` interpolation, which needs Airy modulus-phase theory not in Lean; only
the listed properties are used (C11 (1), C12, C13 (2)). On a finite head (`k < k_0`, where `airyZero_second_order` or `s' > 0` is not yet effective) patch with any smooth increasing
interpolation of the nodes. Keep the true Airy slope `1/Ai'(a_k)^2` distinct from `s'(k)`; both are `π|a_k|^{-1/2}(1+O(k^{-2}))`
where `cts:Pin-asymp` and C14's midpoint rule use them.

### 4.4 Statements of the analytic lemmas (package U-S, file `UpperEstimates.lean`, Props only)

One `def … : Prop` per TeX display, over the 4.3 objects, quantified as in the TeX (`∃ C c_0`, uniform in
`|d| ≤ D c'^{-4/3} log c'` with `c_0` after `D`; the general-`(δ,d,N_0,η_k)` forms of C11 (1)-(2) only where a later package
uses them):
`E1` C11 (1) (site geometry, `cts:sh-site-err`, taper bounds, `M_c'' > 0` **at the quantiles `a ≥ 1` only** (near the tip
`M_c'' < 0` for `c_1 > 0`; for `c_1 < 0` monotonicity fails there), weighted bounds `M_c' ≍ c'(1+x)`, `|M_c''| ≤ Cc'`,
`|M_c'''| ≤ Cc'(1+x)^{-1}` on the ray, the physical widths `ε'_k ≲ λ` (so `|ε'_k| ≤ 1/8` and K1(a) applies; the cap `η_k < 1/4`
alone does not give it), `∑ e^{-πχ^sh_k} < ∞`, and that the height clip is inactive with `sup η_k < 1/4`, `η_k² ≤ Cλk^{2/3}`); `E2` C11 (2) first part (`log B_D = c'Φ_0 + ΔΦ + Φ_{1,sh}` on `N_0`, with the `Φ_{1,sh}`
bounds); `E3` `cts:SDV-upper`; `E4` `cts:regI-vdC` with `E^up_CFU` bounds and `cts:Ihalf-bnds`; `E5` C11 (3) decay bounds
for `h_0`, `ĥ_0`; `E6` `cts:regII-fl`, `cts:regII-2side`; `E7` `cts:sh-langer` with the `E_win` bounds; `E8` C13 (2)
(`|W_D^tip| ≤ C(1+|u|)^{-3/2} e(u)`, `cts:Wtip-vac`, `cts:Pin-asymp`, `cts:Wtip-local`, `cts:Wtip-tail`).
Plus the target theorem, stated with the proof left to the A-packages:
`upperMainInputs_virasoro : UpperMainInputs (ShiftSource.ofProblem virasoroProblem) Wslit Kedge Gout g1Vir gamma0`, built
from `E1 ∧ … ∧ E8` (U-S states `upperMainInputs_of_estimates : E1 → … → E8 → UpperMainInputs …` with fields proved by
A1-A5 below, so U-S itself contains no proof obligations beyond definitional ones).
Each `E_i` exports what its consumers use, which is more than the TeX display: A4 needs the cellwise pair floor and first-cell
slope from the proof of C13 (2)-(3) and the pointwise `E_win` bound from the proof of C13 (1); A5 needs the signed band
integral (or a differentiable slow amplitude; the pointwise `O(λ)` phase of `cts:SDV-upper` does not survive the integration by
parts), the variable-`τ` primitive bound `|∂_τ P| ≤ C v^{-1/2}`, and the fixed-gap lobe estimate; A3 needs continuity, the
radial Fourier-pair identity and `StripContinuation` besides decay (the inputs of `pmix_crossing_b`). `cts:Wtip-vac` and the
perturbed `cts:Wtip-tail` need not be exported if A5 uses `cts:Wtip-local` (with `A = 1` for the window mass) and the
unperturbed tail. **Before any downstream package starts, a fresh-context review checks each `E_i` against the TeX display it names**
(quantifiers, which constants may depend on which, `x`- vs `t`- vs `σ̂`-variables, sign of `c_1`): a mis-stated `E_i` makes
the assembly vacuous or false, and that is the main risk of this split.

### 4.5 Packages and order

| package | content (TeX) | needs | size | kind |
|---|---|---|---|---|
| **U-S** | 4.3 definitions, 4.4 statements, `tauPhase = langerTau` on `x ≥ ξ_*`, `Fc` explicit, the `UpperMainInputs` change of 4.2 | - | 1-1.5k | definitions; review gate |
| **U-Ai** | 4.3.1 smooth Airy site curve | - | 0.9k | **done** (`exists_airySiteCurve`) |
| A1 | `c12_regionII` from `E3`, `E6` (C12 (2): triangle inequality, `C_buf = 4(C_1+C_2)+1`) | U-S | 0.3-0.6k | assembly |
| A2 | `c11_first_site` from the definitions, `Ψ_δ` Taylor at `0` (needs `Ψ_δ(0)`, `Ψ_δ'(0) = γ_δ`: from `dphi` near the tip, `OuterS2`) | U-S | 0.5-1k | assembly |
| A3 | `c11_membership` from `E5` via `pmix_crossing_b` (`FloorData` of the Virasoro source) | U-S | 0.3-0.6k | assembly |
| A4 | `c13_regionI` from `E1`, `E4`, `E7`, `E8` (C13 (3): cells `≤ n_0`, then `n_0 < n ≤ N` by completing the square) | U-S | 1-2k | assembly |
| A5 | `c14_vacuum` from `E3`, `E4`, `E6`, `E7`, `E8` + `tip_match`, `tipShared_d`, `airyLinearMoment`, `airyPrimitiveDecay` (C14 proof: lobe, band, window (a)-(d), cancellation of `x_split`) | U-S | 2-4k | assembly |
| E1 | C11 (1) | U-S, U-Ai | 1.5-2.5k | estimate |
| E2 | C11 (2) `log B_D` decomposition (K1 (d), K3 over the shifted quantiles) | E1 | 1-2k | estimate |
| E3 | `cts:SDV-upper` (five-piece deformation with the Hankel loop around `[b_br, i(1/2+u_1)]`; amplitude version of `Upper/Saddle` `SDV`) | E2, `outerS3` | 2-3k | estimate |
| E4 | `cts:regI-vdC`, `cts:Ihalf-bnds` (secant Laplace-Airy; reuse `UpperAiryBC*` for `cts:BC-bnds`) | E2 | 3-5k | estimate (hardest) |
| E5 | C11 (3) decay | E3 | 0.5-1k | estimate |
| E6 | C12 (1) (`Upper/Holes` K4-K6, `pair_drift`, `blaschkePairQ_mono_eps`) | E1 | 3-5k | estimate |
| E7 | C13 (1) (Prop. 1.2 kernel, Lemma ID, `pair_drift_gamma`) | E1 | 3-5k | estimate |
| E8 | C13 (2) (Lemma V/G/E of `Upper/Window`, `ap:thmD` good-circle quadrature, DLMF 9.7.9 tail) | E1 | 2-4k | estimate |
| E0 | tip chart `a(x)`, holomorphic `Ψ_δ` on `|τ| < τ_0` (E0 (ii)), `Ψ_δ` bounds (E0 (iii)); 4.7 "E-packages must add" | U-S | 1-2k (est.) | estimate; proved |
| E9 | C14 fixed-gap lobe | E2 | 0.5-1k (est.) | estimate; proved |
| E10 | holomorphic `G_geo^full ∘ x(u)` for A5 (4.7 remaining issue 2) | U-S | 1.7k | estimate; proved (`UpperE10Final.e10`) |
| close | `upperMainInputs_virasoro`, hence `spinless_upper_of_inputs` unconditional | all | S | assembly |

Order: U-S and U-Ai in parallel first (one agent each). Before U-S is frozen, prototype the two highest-risk consumers
against draft statements: A5's branch/secant cancellation (the `q_sub` heights against the `J_{3/2}` term of E4, C14 (d)) and
A4's one-sided Region-I bound (E4's `ΔI - M ≤ ½ c_A Ai²` line); they fix the final shape of E4, E7, E8. After the U-S review, A1-A5 and E1 can all start (assemblies against
the `E_i` Props are independent of the estimates' proofs); then E2, E6, E7, E8 in parallel after E1; E3, E4 after E2; E5
after E3. A5 is the C14 work of the earlier plan, now unblocked by the statements rather than by C11-C13's proofs. Every
assembly package may find that an `E_i` is too weak for its use: it then states the precise strengthening, checks it
against the TeX, and asks the lead to amend U-S (never weakens the target). Total about 25-35k lines as before; the critical
path is U-S -> E1 -> E2 -> E4. No second CFU stack: the exact CFU map of `cts:cauchy-dual` Step 4 is already in Lean on the
lower side (`LowerKedgeCfu.virV`, `virXPrime`, the exact cubic identity), so E1/E4/E7 reuse it (check its conjugation and phase
conventions; add the imaginary-axis inverse for the branch point `-iσ_δ(a)`), not Paper I's perturbative chart, whose `M_c`
rewrite (section 7) would cost 1-3k more. This refines the PLAN.md section 6 rule (which aimed at one CFU stack).

**Status and risks (review of 2026-11-30).**
* Done: U-S, U-Ai, `E4b`, `E4c`. E4 partial: `upperE4_cpre` (all clauses except the `Ẽ` remainders and `B1`), the general complex-path
  double IBP with endpoint cancellation (`Analysis/OscIbp*`, branch `lean-fiveu-e4-ibp`); in progress Lemma BC and S1-S2 + tail.
* Critical-path risk: all E4 work is conditional on `E0`, `E1`, `E2`, which have no owner. `E1` is upstream of `E2, E6, E7, E8`: start it next.
* Shape risk: the order above asked for A4/A5 prototypes against draft `E4` before freezing. A4's need (one-sided `ΔI − M`) was adopted;
  A5's (`q_sub` against the `J_{3/2}` term, C14 (d)) has not been tested against the `Ẽ` clauses now being proved. Prototype A5 first.
* Statement gaps: A4 cellwise floor (4.7 issue 1, resolved by `E8cell`), A5 `E10` (issue 2), E1 should state `xsplit − ξ* → 0` (Lean derives it,
  `xsplit_lt_of_E1`, under `ν_0max ≤ r²/24`). The S3 boundary terms `F(P_0)` at the `Γ_Ai` junction are `O(c'^{-1}e^{-c' Im φ(P_0)})` and
  must be absorbed when the arcs are replaced by the full Airy line (S6); the TeX's `O(c'^{-3/2})` does not mention them.
* Size: E4 with E4b/E4c is about 15k lines against the 3-5k estimate; scale the remaining estimates accordingly.

### 4.6 External review (codex `gpt-6.2-sol`, high, 2026-11-30) and what was adopted

Adopted above: the U-Ai derivative correction and finite-head patch; `M_c'' > 0` at quantiles only, weighted `M_c` bounds
(TeX fix in C12's proof at QIprojects, see section 5); physical-width proof for K1(a); consumer-driven `E_i` (A3-A5 inputs);
consumer prototypes before freezing U-S; reuse of `virV`. Also:
* **Keep `q_sub` and the secant term.** Dropping it leaves an uncancelled `c'^{-4/3}∫ v^{1/2}e^{-2^{2/3}τ_v v} dv ≍ c'^{-1/3}(log c')^{-3/2}`
  in C14 (d), far above `c'^{-4/3} log c'`; freezing its coefficient at the tip gains only powers of `1/log c'`. Keep the one-sided
  `ΔI - M` bound too: the absolute `O(τ/v)` bound costs `c'^{-4/3} log² c'`. Reuse `airyBC_bnd_W0/W1/W2` for the absolute parts.
* **Signed tip chart.** Define `Ψ_δ` on the signed chart through the odd analytic log of `F_δ` (the positive-`τ` quotient alone
  does not serve E4, E7 on the lobe); A2 needs the cubic outer jet (`VirasoroG3Taylor`) as well as the phase bounds. `B_D(i/2) = -1`:
  normalise E2's logarithm there (value `iπ`). E3/E4 need the slit-domain continuation of the upper envelope off the cut from
  `EsmExt` and the square-root factor (`OuterS3` gives holomorphy only on the smaller strip).
* **FIVE-W now (0.5-1.5k in U-S):** parametrise the outer/amplitude inputs as one structure (strip continuation with its branch
  factor, analytic `Ψ_δ` and jets, normalised Cardy density with its correction, Hankel amplitude and saddle identities, `F_c`),
  with a Virasoro instance; the counting law, chart, Airy product and transfer stay shared. `OuterDatum` and `ShiftSource` alone
  carry too little (the general `F_c` has `(2ξ_*)^{w-1} Q(e^{-4πξ_*})`; E4's amplitude has the reciprocal normalised `Q` factor).
* *Optional simplifications, each to be checked first:* coarsen the eight height buffers on `n_0 < k ≤ N` to
  `C[H_k(c'^{-1/3}k^{-2/3} + c'^{-1} log c') + c'^{-4/3}(log c' + k^{1/3})]`, `H_k = R_k(1 - e^{-2^{2/3}τ_k|a_k|})` (0.3-0.8k; recheck
  the `C_I`/`C_buf` comparison); *speculative:* a sharp site join instead of the taper (site error `O(c'^{-2})` against spacing
  `c'^{-1}` at `k ≍ N`; a smooth comparator may still be needed for `pair_drift`), and a Region-II contour whose central chord
  stays below the branch point at height `η_δ/2` (0.5-1.5k).
* *Alternative routes:* none shown shorter. Evaluating the transform term through the exact vacuum identity of `pmix_crossing_b`
  might shorten the signed half of E4/A5 (speculative); perturbing the ramped `O(1)` witness or using duality does not give the
  quantitative feasible test.

### 4.7 Package U-S as delivered (`UpperDesign.lean`, `UpperEstimates.lean`; statements only, elaborate, no proofs)

**Files.** `UpperDesign.lean` (definitions + the bridge `langerTau_eq_tauPhase`, proved: it is `langerTau_eq_of_ge`),
`UpperEstimates.lean` (`E0, E1, E2, E3, E4, E4b, E4c, E5, E6, E7, E8, E9`, the shells `UniformEst` and `UniformEstBuf`, `UpperAssemblyGoal`). `UpperMainInputs` is
**unchanged** (design 4.2 change 1 is done by the goal, not the field): `UpperAssemblyGoal` asks for `P : UpperParams` and `I :
UpperMainInputs (ShiftSource.ofProblem virasoroProblem) Wslit Kedge Gout g1Vir gamma0` with `I.Kδ = P.Kδ`, `I.h0 = h0Vir P`,
`I.x1 = chi1 P`, `I.xs = xsplit P`, `I.Fc = FcVir`, so the fields are about the concrete comb and an explicit `Fc`. The
design 4.2 change 2 (Virasoro `c14`) is the choice of `srcVir`. `E2` (C11 (2) first part) and `E9` (the fixed-gap lobe of C14) were added in
the review below: `E2` is an input of the proofs of `E3, E4, E5, E9` (not a hypothesis of the goal), `E9` is a hypothesis of the goal (A5).
Not delivered: the FIVE-W outer-input structure (optional item 4), `D_c(v)` (an intermediate of the C14 proof, not a statement), a
non-vacuity witness.

**Quantifier shell (`UniformEst`).** `∃ r_0>0, ∀ r_*∈(0,r_0], ∃ R (ν0max>0), ∀ (ν_0,K_δ) in range, ∃ C ≥ 1, ∀ (C_buf,C_I,n_0) in range,
∀ D>0, ∃ c_0, ∀ c' ≥ c_0, ∀ |d| ≤ D c'^{-4/3} log c', S`. `C` depends on `(r_*,ν_0,K_δ)` only, **not** on `C_buf, C_I, n_0, D`: this is
what A1 needs (`C_buf := 4(C_1+C_2)+1`, `C_1` from `E6`, `C_2` from `E3`, then `C_I ≥ 2C_buf + CIlin`, `n_0 ≥ n0min`), and it is
the strong reading of "absolute once `c' ≥ c_0(C_buf,C_I,n_0,D)`"; **a reviewer should check it for `E4, E7, E8`** (the TeX says
absolute only after `c_0(C_buf, C_I, n_0, D)`; independence of the buffers is explicit only for the `η_k²` bound, `E_comb`,
`E_SD`). The `ν_0max > 0` guard prevents proving an `E_i` vacuously with an empty range. The window radius `r_*` is a top
quantifier (E4, E7 use `x_- = ξ_* - r_*`; E0 has its own `r_0`: the assembly takes `r_* ≤ min`). Estimates with a genuinely
`c'`- or buffer-dependent constant carry an inner `∃`: `E5` (`C(c)` of C11 (3)), `E6` (`O_{C_I,C_buf}` of `regII-2side`), `E8`
(`O_{C_I,n_0}` of `Wtip-vac`). All thresholds in a range are *conjunctive and monotone* (`ν_0 ≤`, `K_δ ≥ Kmin(ν_0)`), so ranges
of different `E_i` combine by `min`/`max`.

**Second shell (`UniformEstBuf`).** `E6` (two-sided asymptotic, `O_{C_I,C_buf}`) and `E8` (`∑_{n ≤ n_0} Π_n(0) ≤ C' c'^{-1/3}δ`, `O_{C_I,n_0}`)
have a constant that depends on the buffers. The first version put an `∃ C'` *inside* the statement `S`, i.e. after `c'`: then `C'` depends on
`c'` and the clause is vacuous (any bounded function is `≤ C' c'^{-1}log c'` for a large enough `C'`). `UniformEstBuf` places `∃ C'` after `P` and
before `D`.

**Definitional choices.**
* `UpperParams = CutoffParams (ν_0,K_δ) + (C_buf,C_I,n_0)`, positivity fields only; `delta` has the same expression as in
  `UpperMainInputs`. `Nsplit = ⌊ν_0 c⌋₊`, `jhole = ⌊c/log c⌋₊`, `lam = lambdaComb`.
* `Mc = c·cumulN + dphi δ/(2π)`; `chiSh a = sInf {x ≥ ξ_* | a - 1/4 ≤ Mc x}` (first crossing); `tauHat = langerTau + c⁻¹ Ψ_δ(langerTau)`,
  `sigmaHat = tauHat/λ`; `tauHatInv s = sInf {x ≥ ξ_* | s ≤ tauHat x}` (first crossing; `E1` states the defining equation
  `tauHat (chi1) = λ(|a_1|+d)/κ` and `Mc (chiSh a) = a - 1/4`, which pin the inverses).
* **`Ψ_δ` (`psiDelta`) is signed**: `τ>0`: `dphi δ (langerTauInv τ)/(3π k_tip √τ)`; `τ<0`: `oddLogF δ (ζ_D(x(τ)))/(3π k_tip √(-τ))`,
  `oddLogF δ u = Re(log m_δ(u) - log m_δ(-u))/2 - u·Re Tout(-u²)` (odd part of `log F_δ` at the real point `u`; `Tout = psiBase.Tout`,
  `θ_out(y) = y Tout(y²)` as in `virThetaOutC`; `x(τ) = xOfTauNeg τ` by `sInf`); `τ=0`: `3 c_1(δ)/(8√2)`, `c_1 = Re slope0 (fDelta Gout δ)`.
  **E-packages must add** (E0): that the three pieces glue to a real-analytic function with a holomorphic extension to
  `|τ| < τ_0`, `δ`-uniform, with `Ψ_δ(0) = 3c_1/(8√2)`, `Ψ_δ'(0) = γ_δ`, `|γ_δ - γ_0| ≤ Cδ`, and `|Ψ^{(j)}| ≤ C(1+τ)^{-1/2-j}`. The
  negative-side formula is an honest statement of the TeX ("odd part of `log F_δ(ζ_D(x))`") but it has not been checked
  numerically against the positive side; if the glue fails, the sign of `Tout` is the first suspect. The complex-`τ` continuation
  is *not* defined in Lean, only asserted to exist (E0); E4/E7 on the lobe use it through `x ↦ a(x)`, `F_even^exact`.
* Site curve: `airySite` (U-Ai), **not** `Classical.choose` of `exists_airySiteCurve` (the def is public and has the properties).
  Deviation from the TeX (`|a(t)|/κ_comb` with `a = θ_Ai^{-1}(..)`), design 4.3.1.
* `thetaCut t = 1 - smoothTransition (t-1)` (`C^∞`, `1` on `t ≤ 1`, `0` on `t ≥ 2`).
* `aOfX x = sInf {a | Re virXPrime a = x ∧ ∀ b, Re virXPrime b = x → |a| ≤ |b|}` (the preimage of smallest modulus; **changed in review**:
  `virXPrime` is built from `Classical.choose` and is determined only as a germ at `0`, and `Function.invFun` returns an arbitrary preimage,
  possibly in the undetermined region, which would make E0 (i) unprovable). This reads the paper's `a(x)` as the inverse of the
  saddle-frequency map of the lower-side chart; E0 states `|a(x)| ≤ a_*`, `virXPrime (a(x)) = x`, `a(x)<0`
  for `x>ξ_*` on `|x - ξ_*| ≤ r_0`. `sigmaDelta δ a = sInf {σ>0 | virV (-iσ) a = -iη_δ}` (`σ_δ(a) = iV^{-1}(-iη_δ;a)`), `tauReg = c^{1/3}σ_δ`.
  Neither inverse property is proved here. (`a(x) = virXPrime⁻¹` is the reading of `cts:cauchy-dual` Step 4 and of `virXPrime_eq_virasoroXiInf`;
  `a(x) < 0` for `x > ξ_*` is consistent with `x'(a) = ξ_* + β F_1(β)`, `a = -D(β)²β`.) `sigmaDelta` (`sInf` of the positive solutions) is fine for the same
  reason: the genuine small solution lies in the germ region, where `virV(-iσ; a)` is injective, and all others lie outside it.
* `B0raw s a` is the TeX `B_0` written with `W_slit` instead of `G_outer(-iy)` (`1/G_outer(-iy) = e^{iθ_out}/|G_outer(iy)|`,
  `|G_outer(iy)| = W_slit(y)`, `OuterS1`): `4(1-y²)/(1+y²)² (sFF'/y²)^{1/2} V_s e^{i(θ_out(y(V)) - ψ_0(a)s)}/W_slit`, with
  `y = yVirC`, `F = virEdgeFC`, `θ_out = virThetaOutC`, `ψ_0 = virPsi 0`, and `W_slit` extended to complex `v` through `x = F(v)`
  (checked against Lean `Wslit y = √(x/ξ_*)((1-e^{-4πx})/(1-e^{-4πξ_*}))²/((1-y²)√(1+6y²+y⁴))`, `x = F(v)`: the same formula).
  **Changed in review:** at `s = 0` the expression is `0/0` and Lean returns `0`, so `B0ev 0 a = 0` and `deriv (B0ev · 0) 0 = 0` (discontinuous at `q = 0`),
  which would make `CsubUp ≡ 0`-wrong at every `x`. `B0` now fills the removable singularity by `limUnder (𝓝[≠] 0)`. `B0ev q a = (B0(√q) + B0(-√q))/2`;
  `CsubUp` is the TeX secant coefficient with the `a = 0` branch `∂_q B_{0,ev}(0;0)`.
  **Numerics (review, mpmath, 40 digits):** with `V(s;0)` solving `φ_0(V) = s³/3` (`φ_0(v) = (4π/3) v ∫_0^1 (F(tv) - ξ_*) dt`) and the `B_0` formula,
  `B_{0,ev}(0;0) = 2.2003683064368…` against `8·6^{1/6}π^{-5/6}√ξ_* = 2.20036830643685…`, and `C^up_sub(ξ_*) = -2√(2π/(3ξ_*)) ∂_q B_{0,ev}(0;0) =
  11.63693039191…` against `(6π)^{1/3}(27-16√2) = 11.63693039198…` (agreement to the fit accuracy `10^{-10}`). At `a = 0`, `θ_out - ψ_0 s = O(s³)`, so
  the phase factor enters `B_{0,ev}` only at `O(q³)`: the check does not test `Tout`/`ψ_0`, only the amplitude `√(sFF'/y²) V_s/W`.
* Heights: `coshm1 P c k` is `cosh(2πη_k) - 1` in all three cases of `cts:design` (`k ≤ n_0`, `n_0<k≤N`, `k>N`), `eta = arcosh(1 + max · 0)/(2π)`,
  clip inactive by E1 (`0 < coshm1`); `Upsilon` uses `langerK` (`𝒦 = log Q + log tanh(π(x+y)/2)`, `Upper/Ramped/LangerKernel`); `TXi x = Re T_{ξ_*}(x)`
  (`= y(x)²`: `tanh a tanh b = (cosh(a+b) - cosh(a-b))/(cosh(a+b) + cosh(a-b))`, `cosh πξ_* = √2`, so `T_{ξ_*}^{-3/2} = y^{-3}`; A1 uses this with
  `|K_edge F_δ(e^{-iψ})| = R_δ |F_δ(iy)|` (`fDelta_edge_ratio`) to identify `hankelAmp = combAmp · R_δ`).
* `BD = blaschkeT χ'_1 · ∏' j, pairT χ̃_{j+2} ε'_{j+2}`, `h0Vir = EeExt δ · BD`; widths depend on `χ'_k = χ̃_k` (`k ≥ 2`), hence not on `d`.
* `Wtip = airyWindowProd 1 (a_1 - d) uSite epsU` (`Upper/Window/Product`, `f = 1`); `uSite` for `k > 2N` is `uWKB`, which is `-κ(k-1/4)^{2/3}`
  (the TeX's `u_k^W`, assumed to be this Airy WKB node: **check against Lemma G** `ut:G`); `epsU = κ σ̂'(χ̃_k) ε'_k` for `2 ≤ k ≤ 2N`.
* `Fexact`, `Ks`, `Ggeo`, `Pi0`, `Ihalf`, `DeltaI`, `Mker`, `J32`, `Pprim`, `fAiry` follow the TeX displays (`Ihalf` etc. are `∫ over Ioi 0`).
* `FcVir` is the TeX `F K_c^{(1)} C_*` of C14 (line 1202) and **is the correct constant** (review): `V(c'x²/3) ≈ (1-e^{-4πx})² as(c'L(x))`,
  `as(z) = e^z/√(2πz)` (`cardyV_asymptotic_real`, `w = 1`, `Q = (1-e^{-4πx})²`), `dt = (2/3)c'x dx`, `dx = λ dσ̂/τ'`, and `E7`'s prefactor
  `(2√2/(πλ))^{3/2} C_* κ W e^{-3K_s/2} F_even^exact` give `h_0 V dt = [(2√2/(πλ))^{3/2} (c'^{1/2}λ/(√3π)) √ξ_* (1-e^{-4πξ_*})² C_*] · κ W G_geo dσ̂`
  with `G_geo(ξ_*) = 1` and no further factor (`√3/(2π)·(2/3) = 1/(√3π)`). The `sech²(πξ_*/2)` of `Upper.Window.Cardy.FKc 1 1 c'` is **not** an error
  there: the Window files treat the envelope `h_0 = sech²(πb/2) B_D` of `upper_transfer.tex` (`WindowLimit`, `Tail`, `LemmaR`), for which the Cardy
  bound is stated with `sech²(πx/2)` on the left and `sech²(πξ_*/2)` in `FV_c`. For the present `h_0 = ℰ_δ B_D` one has `FcVir = FKc 1 1 c' · C_* / sech²(πξ_*/2)`;
  A5 must not reuse `FKc` unscaled (nor the Window lemmas stated for the `sech²` envelope without the factor `sech²(πξ_*/2)/sech²(πx/2) = 1 + O(x-ξ_*)`).
  `langerK ξ_* ξ_* = log(π/(2√2))` (`τ'(ξ_*) = 1`, `tanh πξ_* = 1/√2`), so `K_s(ξ_*) = 0` as the TeX asserts.

**Deviations of the statements from the TeX (all in docstrings).**
* `E1` exports more than `cts:upper-design` (1) (K1(a) hypotheses `|ε'_k| ≤ 1/8`, `ε' ≲ λ`, summability; weighted `M_c` bounds on `x ≥ x_split`;
  `M_c'' > 0` at quantiles only) and uses `x`-derivatives of `Mc` in place of `(χ^sh)'` (`(χ^sh)' = 1/M_c'(χ^sh)`).
  Spacing/error/taper bounds are for `1 ≤ k ≤ 4N`, `1 ≤ a ≤ 2N` (the TeX's `N_0 = N_split` case only; the general-`(δ,d,N_0,η_k)` clauses are
  not exported, as the design allowed).
* `E3` merges the vertical-loop term into the relative `O(c'^{-1})` error (the loop is `O(c'^{-6}e^{-2πx})`), and **adds** the signed band integral
  `|∫_{t(x_split)}^∞ ĥ_0 V dt| ≤ C c'^{-4/3} F_c` (design 4.4: A5 cannot integrate by parts the pointwise bound).
* `E4` takes `C_pre`, `B_1` existentially (smoothness `ContDiff ℝ 1` is part of the statement, since `deriv` of a non-smooth function is `0`); the band
  ratio is stated as a relative bound; the lobe bound uses `exp(-|v|^{3/2}/C)`. The kernel bounds `E4b` (`cts:Ihalf-bnds`, with the one-sided
  `ΔI - M` line) and the primitive bound `E4c` are separate, charge-free statements.
* `E5` has the A3 exports (continuity, `DecayBound`, `StripContinuation`); the Fourier pair is automatic (`fourier_radialLift_eq_hankelTransform`).
* `E7` writes `E_win = Esm + Xi` existentially, adds the pointwise `Xi` bound in the variable `(1+|σ̂|)^{-1/2}` (the TeX's `n^{-1/3}` on cell `n`), and uses `dx` with the
  Jacobian `σ̂'(x)` for the TeX `dσ̂`.
* `E8` states the tail integral in the variable `s = σ̂`, and `Wtip-local` for `A` holomorphic on a ball `ball 0 R'`, `R' > R`, with `|A| ≤ M` on `|u| = R`;
  integrability of `W` and of the tail integrand is part of the statement (Lean's `∫` is `0` otherwise).
* `E6` states the floor with `u' = frac(aTilde x)`, `aTilde = sInf {a ≥ 1 | x ≤ χ̃_a}`.

* **Review changes (2026-11-30, fresh-context review of the statements):** `E7` now has `ContDiff ℝ 1 Esm`, `Continuous Xi` and the integrability of the
  `dσ̂` integrand (otherwise `deriv`/`∫` are junk and the existential `Esm, Xi` can be chosen non-measurable); `E3` has `IntegrableOn` for the band integral;
  `E4b` has `IntegrableOn Ihalf` in its last line; `E8` (iii) has the `λ 1_{n ≤ 2n_0}` relative term and the additive `n^{-10/3}` **only on the taper** (TeX line 1074:
  an additive `n^{-10/3}` on `n_0 < n ≤ N` would be `O(1)` after summation and destroy the `c'^{-4/3}` precision of C14);
  `E6`, `E8` use `UniformEstBuf`; `E2`, `E9` added (below); the TeX line (Pin-asymp) was corrected to carry `λ 1_{n ≤ 2n_0}` (QIprojects `paperfix-fiveu-us`).
* `E2` (as stated): a holomorphic logarithm `L` of `B_D` on `{|Im b - 1/2| < 1/8}`, `L(i/2) = iπ`, `Φ_{1,sh} = L - c'Φ_0 - ΔΦ_δ` with `Φ_0 = Phi0 = ∫ ρ_U φ_y`
  (`phiY`, `rhoU`; same branch convention as `DeltaPhi`), `Re Φ_{1,sh} = 0` on `E_+`, `C^2` bound `C` on `N_0`, and the structure of the proof
  `Φ_{1,sh} = iπ - (3/2)φ_{ξ_*} + Φ̃_1` with `‖Φ̃_1‖_{C^2(N_0)} ≤ Cλ`, `Φ̃_1(i/2) = 0`, `Re Φ̃_1 = 0` on `E_+` (this implies the TeX edge bound `|Φ_{1,sh} - (iπ + 3iψ)| ≤ Cc'^{-2/3}|v|`).
* `E9` (as stated): `∫_{t ≤ t(x_-)} (|h_0| + |ĥ_0|)|V| dt ≤ C e^{-c'/C}` with integrability; it is the "fixed-gap lobe" bullet of the C14 proof, which no `E_i` contained.

**Remaining issues found in review (not fixed; prioritised).**
1. *(A4 blocker, TOO-WEAK)* `E8` exports only node values `Π_n(0)` and the quadrature, but `c13_regionI` (C13 (3)) needs the **cellwise floor** of the window
   product on every cell, `W(-v;d) = A_base(v)[sin²(πξ) + ½(cosh 2πη_n - 1)] e^{E_off(v)}` with `|E_off| ≤ C(λ n^{-1/3} + λ 1_{n ≤ 2n_0} + c'^{-1}log c')`
   (`ξ = p(v) - n` the Airy phase offset, `A_base` the equispaced-comb amplitude; proof of C13 (2)), for `n_0 < n ≤ N`, the cell-`n ≤ n_0` lower bounds
   `h_0e^{c'L} ≥ (c_dip/n_0) C_I² c'^{2/3} δ`, and the first-cell slope `h_0 e^{c'L} ≥ c_0 c'(u_1 - û)`. These are not derivable from `E7 + E8` as stated.
   **Resolved** by the contract `UpperEstimatesA4.E8cell` (`E8cellFirst`, `E8cellLow`, `E8cellMid`; lead-reviewed). Cells are the intervals between
   consecutive Airy-zero midpoints, `sin²(πξ)` is replaced exactly by `Ai(-v)²` and `A_base` by `v^{-1/2}/π` (the `M²` error `O(v^{-3})` is absorbed by
   `n^{-2}`); the relative error carries the amended `n_0` and `N` terms and `|v-|a_n||n^{-2/3}`, which only weaken a lower bound.
2. *(A5 blocker, missing)* C14 step (a) applies `cts:Wtip-local` with `A(u) = G_geo^full(x(u))`, `x(u) = τ̂^{-1}(-λu/κ)`, which needs a holomorphic extension of
   `G_geo^full = G_geo exp(-(|a_1|λ/κ)∂_y𝒦)` to `|u| ≤ R'` (`R' ≈ 4κ N^{2/3}`, i.e. `|τ| ≲ τ_0/2`), uniformly bounded, for **both signs of `u`**. `E0` exports
   only `Ψ_δ`; the extension of `F_even^exact` (even part of the analytic `log F_δ ∘ ζ_D`), of the kernel `𝒦(·, ξ_*)` (removable diagonal) and of the inverse of
   `τ̂` (`tauHatInv` is defined for `x ≥ ξ_*` only) are not stated. Add an `E10` of the form `∃ A : ℂ → ℂ, DifferentiableOn ℂ A (ball 0 R')` bounded by `C`, equal to
   `G_geo^full ∘ x(u)` on real `u` with `x(u) ∈ [x_-, x_split]`.
3. *(A1)* none: with `C` independent of `D, C_buf, C_I, n_0` (`E3`, `E6`) the argument of C12 (2) closes; the phases (`θ`, `ε_ph`, `u'` vs `M_c`) do not enter (only `cos ≤ 1`).
   `E3`'s `θ`-statement is not used by A1 and may be dropped.
4. *(A2)* `E0 + E1` suffice; A2 must prove `c1Delta δ = -g1Vir - δ/2` (`fDelta_hAdm`). The `Ψ_δ(0)` clause of the TeX is encoded by `psiDelta δ 0 = 3 c1Delta δ/(8√2)` and `Ψc 0 = psiDelta δ 0`.
5. *(A3)* `E5` suffices for `pmix_crossing_b` (`DecayBound` is `C e^{-c'L - πx}`, weaker than E5's `2πx`); `FloorData` of the Virasoro source is separate.
6. *(shell)* `UniformEst` has an `r_0` of its own and `E0` another: the assembly takes `r_* ≤ min`. `C ≥ 1` independent of `C_buf, C_I, n_0, D`: TeX-supported for `E3`, `E6`
   (explicit) and used only there by A1; for `E4, E7, E8` A4 needs independence of `C_I, n_0` to choose them (C13 (3)), which is the TeX proof's `C_neg` and `C_0`
   *after* the `λ 1_{n ≤ 2n_0}` term is split off (done in `E8` (iii)); `E1` height bounds are stated for `c ≥ c_0(C_I, ...)` with absolute `C` as in the TeX.
7. *(E0)* uniform in `δ ∈ (0, 1/4)` (TeX: `δ_0` small): true by the same proof (`m_δ` has branch points `≥ 1`), harmless.
8. *(definitions)* `psiDelta (τ<0)`, `oddLogF`: the sign of `Tout` is right (`Tout(w) = B_G(-w)` with `log G(z) = A(z²) + zB(z²)`; `Tout(0) = g1Vir = G'(0) = -1.438…`,
   and `oddLogF(u) ≈ u(-δ/2 - g_1) = u c_1`); the pieces glue analytically (`ζ_D² = -y²`, `y = √τ g(τ)`, `u = √(-τ) g(τ)`, `Ψ(0) = 3c_1/(8√2)` checked from `3πk_tip = 2β^{3/2}`).
   `Tout`, `virV`, `virXPrime` are `Classical.choose` germs (valid near `0` only): every statement using them quantifies over a small chart (`r_0`), as here.
9. `Ggeo`, `Pi0` (n > 2N), `jhole` are defined but not used by any statement (fine).

#### U-S amendment (A5)

The A5 prototype (`UpperA5Skeleton.lean`, which proves the algebraic half of `c14_vacuum` against `E0`-`E9`) found that the analytic half needs seven statements the
`E_i` do not contain.  They are **new Props in `UpperEstimatesA5.lean`** (`UpperEstimates.lean` is not edited, so every existing proof keeps working); each has a docstring with
the TeX lines, the consumer in A4/A5/E4 and the deviation from the TeX.  `UpperAssemblyGoalA5` is `UpperAssemblyGoal` with them as extra hypotheses (same conclusion
`UpperAssemblyConclusion`; `upperAssemblyGoalA5_of_goal` checks that the amended goal follows from the old one); `UpperAssemblyGoal` is kept as is, and once the Props are proved the goal
to deliver is the amended one (`E4c` is redundant there: `e4cAll_toE4c`).  `E2` is still not a hypothesis of the goal.

| Prop | statement (shell) | owner of the proof | status |
|---|---|---|---|
| `E0ii'` | `‖ψ̃ - ψ_0‖ ≤ Cδ` on `ball 0 (K min(τ_0, τ_1))` for every holomorphic `Ψ_c` with real trace `psiDelta` (own constants; `psiTilde_close_of_E0` combines it with `E0`) | package `E0` (with `E0`: same identity-theorem continuation of `ψ^up_δ - ψ_0 = (arctan y - arctan((1-δ)y))/(2 s_*)`, `psiUp_spec`) | open; unblocks `B_1 = O(c'^{-2/3})`, BC, `csub_secant_close` |
| `E10` | `∃ τ_0`, `UniformEst`: `A` holomorphic and `≤ C` on `ball 0 (κτ_0/(2λ))`, `A(-κσ̂(x)) = G_geo^full(x)` on `[x_-, x_split]`, jet `‖A - 1 - λ(c_Sm - g_1 u/κ)‖ ≤ C(λ²(1+|u|²) + c'^{-1})`, `|g_1 + 4π/(15√2)| ≤ Cδ` | **new package** (`E10`): analytic continuation of `F_even^exact`, `𝒦(·,ξ_*)`, `x(τ)`, the inverse of `τ̂ = τ + c'^{-1}Ψ_c`; uses `E0`, `E1` | open |
| `ETauReg` | `UniformEst`: `δ/C ≤ σ_δ(a(x)) ≤ Cδ`, `x ↦ τ_reg(a(x))` is `C²` on `[x_-, x_split]`, `|∂^j| ≤ C c'^{-2/3} log c'` (`j = 1, 2`) | package `E4` (it has the upper bound already inside the proof of `E4`; add the lower bound and the derivatives) | open |
| `ECsubReg` | `∃ r_0 C`: `C^up_sub ∈ C²[ξ_* ± r_0]`, `|C^up_sub| + |C'| + |C''| ≤ C` (no shell: `C^up_sub` is a function of `x` alone) | package `E4` (property of `B_0`: `ampB0_smooth`, `B0ev_eq_evenPart`) | open |
| `E4bLobe` | `∃ C`, `τ ∈ (0,1)`, `v ≤ -1`: `|I_half(-v,τ)| + |J_{3/2}(v,τ)| ≤ C e^{-|v|^{3/2}/C}` | package `E4b` | **proved** (`e4bLobe`) |
| `E4cAll` | `∃ C`, `τ ∈ (0,1]`: `|P| ≤ C(1+v_+)^{-1}`, `|∂_τ P| ≤ C(1+v_+)^{-1/2}` for all `v`; both `≤ C e^{-|v|^{3/2}/C}` for `v ≤ -1`; `P` continuous, `∂_v P = -(2^{2/3}/√π)(I_half(-v,τ) - 1_{v>0} √π (2^{2/3}v)^{-1/2} e^{-2^{2/3}τv})` for `v ≠ 0` | package `E4c` | **proved** (`UpperE4cAll.e4cAll`: the `E4c` clause and the lobe clause via `e4cAll_toE4c`, `pprim_lobe_bound`; the bounded window (i) and the `v`-derivative form (iii) via `UpperE4cAllWindow`, `UpperE4cAllDeriv`) |
| `E8vi` | `UniformEst`: `|W^tip(a_1; d)/Ai'(a_1)² + d| ≤ C|d|(λ + c'^{-1} log c')` (Lemma V: `Π_1 = -d R_1`, `R_1 = ∏_{k ≥ 2}((a_1-u_k)² + ε_{k,u}²)/(a_1 - a_k)²`) | package `E8` (from `E1`'s `η_k` bounds and `airyWindowProd_at_airyZero_le`) | open |

**Deviations from the prototype (`a5_prototype.md` section 4).**
* *`E10` jet.* The prototype's jet `‖A - 1 - λ(c_Sm - g_1 u/κ)‖ ≤ Cλ²(1+|u|²)` is false: `G_geo^full` is a function of `τ = langerTau`, while `u` is the hatted coordinate
  `τ̂ = τ + c'^{-1}Ψ_c(τ) = -λu/κ`, so `A(u) = 1 + c_Sm λ + g_1(-λu/κ - Ψ_c(0)/c') + O(τ² + λτ + λ²)` carries the constant `-g_1 Ψ_δ(0)/c' ≍ λ^{3/2} ≫ λ²`.  The statement has the additive `C c'^{-1}`
  (all A5 needs: `A(a_1) = 1 + O(λ + c'^{-1})`, `|G^full - 1| ≤ Cλ(1+|σ̂|)` by Cauchy's bound `|A'| ≤ Cλ`).  `E10` also states that the window and `a_{N_split+1}` lie in the disc (this is where `r_*` and `ν_0max` small enter, since
  `τ_0` is chosen before the shell) and that `g_1` is existential (`-4π/(15√2) + O(δ)`: numerically confirmed at `δ = 0`, `a5_checks.py` (2); the `O(δ)` is the TeX line 1220).
* *`E0ii'`.* Stated for **every** `Ψ_c` with the two defining clauses of `E0 (ii)` (holomorphic on a ball, real trace) rather than as `E0` plus a conjunct: `E0` is untouched, the identity theorem
  makes `Ψ_c` unique so it is a statement about the `Ψ_c` of `E0`, and it has its own cap `τ_1` so that `virPsi 0` (a germ) is only evaluated in its chart.
* *`ECsubReg`* has no `UniformEst` shell: `C^up_sub` does not depend on `c'`, `δ`, `d`, `P`.  The window lies in `[ξ_* ± r_0]` for `r_* ≤ r_0` and `ν_0max` small.
* *`E4cAll` (iii)* is the `v`-derivative form of the primitive identity; the integrated form `ihalf_integral_sub_main_eq_pprim` is proved for `S ≥ 0` only, and A5 (7d) integrates over the lobe too. All clauses are now proved (`UpperE4cAll.e4cAll`).
* *`E8vi`* uses `UniformEst`, not `UniformEstBuf`: `ε_{k,u}² ≲ η_k²k^{-2/3} ≲ λ` is independent of the buffers (`η_k² ≤ λ` for `k ≤ n_0`).
* Not changed: `E3, E6, E7, E9`, `E1`, the `Ẽ` and band clauses of `E4`, `E4b` lines 1-6, `B_1` accuracy (kept at `c'^{-2/3}` given `E0ii'`; without it relax to `C(c'^{-2/3} + δ)` as in `regI-vdC-gen`).

## 5. Findings on the paper

* **C13 (3), Mid cells near `N_split` (proof gap, repair adopted; A4 runs 10-11).** The `C_I`-buffer argument ("`C_I` sufficiently large gives `g(t) > 0`") does not close on cells `n` near `N`: the buffer jump at `N` (bullet below) costs `O_{C_I,C_buf}(c'^{-1}log c'/(|n-N|+1))` relatively, with a constant affine in `C_I` (Lean: `C' = a(P_0) C_I + b(P_0)`, slope not small), so `C_I ≥ C + C'` is circular. Mathematically the slope is `≍ W_N ≍ (ν_0/k_tip)^{2/3}` (small for `ν_0` small), but extracting that needs tracked constants through E8. Adopted repair: for `3N/4 < n ≤ N` compare instead with the **sharp (`C_buf`) comb**: the window product is monotone in the heights and `η♯_k² ≤ η_k²` for `k ≤ N` (`coshm1_ge_II`), so `W` is bounded below by the comb with weight `ρη♯²` on both sides of `N` (no jump), whose bracket is `coshm1II` with gain `C_buf R c'^{-1}log c'`; the comparison then needs only `C_buf ≥ C_b(P_0)` (as in Region II). Cells `n ≤ 3N/4` keep the `C_I` argument, where the jump term is `O(C'/(ν_0 c'))·c'^{-1}log c'`, negligible. TeX C13 (3) should state this split (paper fix pending).


* **Amendment 3 (E7 shell).** `E7` now uses `UniformEstBuf`, with every bound carrying the second constant `C'` (after `P`). Reason (E7 runs 10-11): the site heights `η_k` depend on `(C_buf, C_I, n_0)` (`E1`'s height constant is chosen after `P`), and on cells `n ≤ n_1(n_0)`, where the E8 bridge weight is not exact, `|Ξ|` is bounded absolutely by `C λ n_0^{1/3}`. Consumers need only `c ≥ c_0(P)` (A4: `|E_win| ≤ log 2` and relative errors `→ 0`; A5: `CV` at a fixed `P`). TeX `cts:sh-langer` writes `C` without saying which parameters it depends on; it should read `O_{C_I,C_buf,n_0}` (suspicion, to be confirmed when the integral clause is done).


* **`cts:Pin-asymp` (C13 (2)), the jump at `n_0` (statement corrected, 2026-12).** The low sites `k ≤ n_0` have heights
  `≍ c'^{-4/3} log c'`, while the mid-band weight at a cell `n > n_0` is `W_n ≍ λ n^{2/3}`. Through the pair sum the missing left
  factors move `Π_n(0)` relatively by `≍ W_n Σ_{k ≤ n_0} (n-k)^{-2} ≍ λ n^{2/3}/(n - n_0)`, which at `n = n_0 + 1` is `≍ λ n_0^{2/3}`:
  the stated `O(λ 1_{n ≤ 2n_0})` with an absolute constant is false for large `n_0`. The corrected term `C λ n^{2/3}/(n - n_0)`
  (absolute `C`; `≤ 2λ n^{-1/3}` for `n > 2n_0`) is what Lean `E8` (iii) now states. Found by the E8 agent (run 15).

* **`cts:Pin-asymp` (C13 (2)), implied-constant dependence (statement made precise, 2026-12).** At `k = N_split` the heights
  switch from the mid formula (buffer `C_I`) to `coshm1II` (buffer `C_buf`): an additive jump `≍ (C_I - C_buf) R c'^{-1} log c'`,
  i.e. relative `θ ≍ (C_I - C_buf) c'^{-1} log c'` for all `k > N`, with `C_I ≥ 2C_buf + 8`. Through the pair sum (`cts:tip-shared` (b1),
  term `Σ w|θ|/(s'^2 m^2)`) this moves `Π_n(0)` relatively by `≍ θ W_n/(|n-N|+1)`, with `W_N ≍ (ν_0/k_tip)^{2/3}` fixed. So the
  `O(c'^{-1} log c')` of `Pin-asymp` cannot be absolute (independent of `C_I`); what the proof gives is an absolute
  `O(c'^{-1} log c')` plus `O_{C_I,C_buf}(c'^{-1} log c'/(|n-N|+1))`. Lean `E8` (iii) carries the second term with the second
  (`C_I`-dependent) constant `C'`. **Consumers to check:** A4 (C13 (3), needs the absolute part only for small `n`, where the new term
  is `O_{C_I}(c'^{-2} log c')`) and A5 (C14, summed error `O_{C_I}(c'^{-1} log c')`, harmless since `C_I` is fixed absolute there).
  The TeX statement now carries the localized buffer term and the `n_0` jump, matching `E8` (iii); QIprojects PR 321 propagates
  the `n_0` jump through the proofs of `cts:tip-shared` (b2), C13 and C14 (vacuum cost `O(λ² log c')`).


* `cts:airy-sum-zero` (proof of `cts:tip-shared` (a)): the proof writes the Hadamard sum rule as `sum_k f(b_k)` with the
  smooth sites `b_k = b(k)`, but the sum rule is over the true zeros `|a_k|/kappa_comb = b_k + eta_k`,
  `eta_k = O(k^{-4/3})` (`airyZero_delta_exists`); the shifts `eta_k` enter the `X^{-3}` coefficient
  (`-2 sum eta_k`), so the identity actually proved is `sum_k eta_k/kappa + sum_k m_k = int_{1/4}^{1/2} b da`
  (Lean `moment_identity`, `m_k` the cell defects), and the stated `O(K^{-1/3})` conclusion for the true zeros holds
  (numerically `sum_{k<=K}|a_k|/kappa - int_0^{K+1/4} u^{2/3} du = -0.0418 K^{-1/3}(1+o(1))`) but is not `sum m_k = int b`
  alone.  The step "using DLMF 9.7.5" is replaced here by the Riccati-barrier three-term asymptotics of `Ai'/Ai`.
* `cts:tip-shared` (c) (`B = O(|t|^{-3/4})`, `C = O(|t|^{-5/4})`) needs only one integration by parts and the
  envelope bounds (`B = Ai'/t + Ai/t^2 + O(|t|^{-9/4})`), not the second-order oscillatory terms.

* `app:gp-assembly`: `K_+` is chosen larger than twice the vacuum-error constant, which is "uniform in `|d| <= D
  c'^{-4/3} log c'`", while `D` must contain `K_+` (`|d| <= (alpha_tip K_delta/c_* + K_+) c'^{-4/3} log c'`). This is
  non-circular only if the error constant is independent of `D` (the paper's "implied constants absolute once
  `c' >= c_0(..., D)`"). `SharpUpperFamily` records exactly this quantifier order (`C_V` before `D`).
* `thm:spinless-expansion` is stated for `Delta_best(c)` with `c' = c - 1`; in Lean the argument is `c'` throughout
  (`Delta_best c' = c'/12 + T_V c'`), which is the paper's convention in the supplement.
* `cts:smooth-env` (1) holds for every `delta in (0,1)` (not only `< delta_0`), with the absolute constant `25 alpha_C`.

* C12 proof (`constant_term_slit_strip.tex`, Region II hole step): `|M_c^{(j)}| ≤ Cc'` (`j ≤ 3`) on `x ≥ x_split` fails for
  `j = 1` (`ρ_U(y) ~ (4/3)y`, so `M_c' ≍ c'(1+x)`); the conclusion `|(χ^sh)'''| ≤ C(χ^sh)'/a²` holds with the weighted bounds
  `|M_c''| ≤ Cc'`, `|M_c'''| ≤ Cc'(1+x)^{-1}`. Fixed in the TeX (QIprojects session branch, 2026-11-30); no statement changes.

* `cts:Ihalf-bnds` (Lean `e4b`): the Airy-square input actually used is the Abel integral
  `int_0^infty s^{-1/2} Ai(s + 2^{2/3}x) ds = 2^{2/3} pi Ai(x)^2` (`integral_rpow_neg_half_airyAi`), worth citing in that
  form; the `min(tau, v^{-1})` in the `Delta I - M` upper bound can be `tau`; the DLMF 9.7.9-10 asymptotics for
  `E_J(v,0+)` are replaced by the exact energy identity `pi(Ai'(-v)^2 + v Ai(-v)^2) = sqrt v + O(...)`. Proof-presentation
  points, not errors.
* C11 (2), line 966 (Lean `upperCfu_hankel_of_e1_e2`): applying SD_H needs `EdgeHankelHyp` for the concrete comb on the
  full strip, i.e. normal convergence and strip regularity of `B_D` from the site geometry (E1); the paper leaves this
  implicit. `Phi_tilde` is Hermitian (`Phit_neg_conj`) only after the `-i pi` normalisation: the logarithm itself
  satisfies `L(-conj b) = conj L(b) + 2 pi i`.

## 6. Finding (K7 is not applied verbatim)

`cts:upper-design` (3) says K7 "applies verbatim" to `h_0 = E_delta B_D`. K7's hypotheses (i)-(ii) (analytic on
`|Im b| < 7/8`, `|B| <= 1` on `|Im b| <= 1/2`, `Phi_1` bounded with two derivatives on `|Im b - 1/2| <= 1/4`) fail for
`E_delta B_D`: `E_delta` has the branch point `i(1/2 + eta_delta)`, `eta_delta ~ delta`, inside that strip, and
`|E_delta|` is unbounded near it. What the Lean K7 chain really needs is the decay bound of the paper's five-piece
deformation (part (2)); `fwM_of_decay` (membership from decay) and the vacuum identity are independent of `InnerCombHyp`.
So the amplitude-carrying version is: take the decay estimate as the input of `c11_membership`, not re-derive it from
`InnerCombHyp`.

## 7. Reuse map (audited 2026-11-27 with Paper I `SignUncertainty`)

No field of `UpperMainInputs` (`c11_first_site`, `c11_membership`, `c12_regionII`, `c13_regionI`, `c14_vacuum`) is discharged directly by Paper I alone:

| field / label | existing declarations it can use | gap |
|---|---|---|
| `c11_first_site` (C11 (1) site relation, C10 (3) `Psi`) | `UpperPhaseChart` (`tauPhase`, `dimension_chart_expansion`), `UpperTipMatch`, `Upper/Ramped/Langer{Chart,Sites,Tau*}` (O(1) Langer chart and site curve for the Virasoro density), `SignUncertainty/FctChart.cfu_chart_core`, `FctCfuTheta.cfu_chart`, `FctHomotopy*`, `FctJCBound`, `FctChartSetup` (phase-free `C^18` divided-difference cubic chart `P(x)=x(ell - kappa x^2 + r(x^2))` & jet towers) | `FctChart`/`FctCfuTheta` are for the Bessel-phase shape `P(x) = x p(x^2)`, `p = l - kappa z + r`, `C^18` bounds `eps = c^{-1/2}`; the Virasoro chart `M_c(x) = c'N(x) + dphi/(2 pi)` with `sigma^{3/2}` normal form is a separate object (Paper I plan agreement 5). Rewriting `M_c` into `ell - kappa z + r(z)` with `C^18` bounds is missing, as are the shifted-quantile geometry `chi_a^sh` (C11 (1)) and `Psi_delta` (needs C10 (3), i.e. `theta_out` from FIVE-L). |
| `c11_membership` (C11 (3)) | `Upper/Membership/{FWM,HankelTransform,RadialFourier,DecayIntegrability}` (`fwM_of_decay`, `k7_membership_vacuumW` proof steps), `Upper/Hankel/*`, `Upper/Saddle/*` (`SDV`, `TwoSaddleContour`, `FWSD` amplitude versions) | `InnerCombHyp` does not hold for `E_delta B_D` (branch point `i(1/2+eta_delta)`, finding in section 6): the decay bound with envelope (five-piece deformation, C11 (2)) is the missing input; `fwM_of_decay` is reusable as is. |
| `c12_regionII` (C12) | `Upper/Holes/*` (K4-K6 hole comparison), `Upper/Ramped/RampedHolePairs`, `RampedRegionII`, `UpperPair*` (pair drift cancellation, proved) | Euler-product evaluation with the sharp pair drift: `pair_drift` is proved; the monotonicity of `|T_{chi+i eps}|^2` in `eps` already exists (`Upper/Comb/Factors.blaschkePairQ_mono_eps`, `Upper/Bump/PairFactor`); the trigonometric positivity (`C_buf = 4(C_1+C_2)+1`) is elementary and not yet written; the descent estimate (C11 (2)) is needed for `E_SD`. |
| `c13_regionI` (C13) | `Upper/Window/*` (Lemmas G, V, E), `Upper/Ramped/RampedBumpRegionI`, `RampedRegionOne*`, `Special/AiryCft2*`, `UpperPairGamma`, `UpperTipSharedD`, `SignUncertainty/FctWeighted`, `FctVDiff`, `FctDJet*`, `FctUnscaledCuspLemma.fct_unscaled_cusp` (phase-free unscaled cusp integral) | `cts:Wtip-vac`/`Wtip-local` (`W_D^tip` bounds, `Pi_n` asymptotics), Laplace-Airy representation `eq:regI-vdC` with `cts:tip-shared` (c), the shifted Langer identity with the global tip kernel. |
| `c14_vacuum` (C14) | `UpperTipMatch`, `UpperTipSharedD`, `UpperSmoothEnv` (`combB_fDelta_bounds`), `Upper/Ramped/RampedBumpVacuum*` (O(1) vacuum sum), `UpperAiryMoment.airyLinearMoment` (proved), `UpperAiryPrimitive.airyPrimitiveDecay` (proved) | `W_D^tip` bounds / asymptotics and the Airy-window sum matching `E_delta B_D` against the vacuum term. |
| `cts:smooth-env` (2), (3) | **done** for Virasoro: `OuterStrip.outerS3`, `outerS4` (`OuterS3Assembly`) | none for Virasoro; FIVE-W needs the `(w,Q)` analogue |
