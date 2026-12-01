# A5 design and handoff

## Run 5 status (read first)

Done and built (branch `lean-fiveu-a5`, worktree reasoner-fiveu-e4): `UpperA5WindowShell` (`UniformEstBuf.bind'`, `Plus`), `UpperA5WindowCombSide`
(`window_comb_side_of`, step (1')), `UpperA5Pi0Pointwise` (`coshm1_mid_size`, `pi_model_size`: the E8(iii) concern is resolved, no E-amendment needed),
`UpperA5WindowHatSide` (`window_split_of_continuous` (needs E5 continuity), E4 integrand identity). Remaining for `c14_window_of`: (2) the site-sum error and
midpoint sum, (3), (3b), (4a), (4b). Shape of `window_midpoint_sum` (checked): `{N} {B} {f f' f''} (2 ≤ N) (0 ≤ B) (HasDerivAt f f' / f' f'' on Icc 1 N) (ContinuousOn f'' (Icc 1 N))
(∀ t ∈ Icc 1 N, |f t| ≤ B ∧ |f'' t| ≤ B / t^2) : |∑ n ∈ Icc 2 N, f n - ∫ t in 1..N, f t| ≤ 3 * B`. It sums from index 2 and the error is `3 B` with `B ≥ sup |f|`;
for `f = F` (the real-index continuation of the mid-band summand) `B = C c^(-4/3) log c` by (A) of `pi_model_size`, so the shape fits PROVIDED `F` is the continuation of
the mid-band formula to ALL real `t ≥ 1` (not cut at `n0`): the sum over `n ≤ n0` is then replaced by the actual `Pi0` using the E8 mass clause and `|F| ≤ B` (`n0 * B = O(err)`).
`|F''| ≤ B/t^2` is the real analytic input (`F(t) = wCW(χ̃ t) m_t Υ_t (Rdel(χ̃ t) (1 - e^{-2^{2/3} τ_reg κ s_Ai(t)}) - qSub(χ̃ t))`, second derivatives along `t ↦ χ̃ t`
from `tilde_derivs` (E1), `ETauReg`, `ECsubReg`, `Rdel` derivatives (`UpperE6Rder`), `Υ` derivative); the `C_I` brackets S1, S2 of `coshm1_mid_eq` are NOT part of `F`: treat them as
errors using (A)/(B)-type bounds (`C_I R Θ S1 ≲ c^(-4/3) log c n^(4/3) S1(n)` with `S1 = n^-2 + c^(-1/3) n^(-2/3) + λ n^(-1/3) + c^-1 log c`; for the `c^-1 log c` piece use `R Θ ≤ R ≲ λ n^(2/3)`, giving `c^(-5/3) log c N^(1/3)`).

Next concrete step (not started): `UpperA5SiteSums` + `window_site_error_of`:
`UniformEstBuf fun rs _ C P c d => |∑ n ∈ Icc 2 N, wCW(χ̃ n) Pi0 P c n - ∑ n ∈ Ioc P.n0 N, wCW(χ̃ n) * m_n * coshm1 P c n| ≤ C * err` from `e8cl4`/`e8cl5` (E8 mass / (iii); unconditional UEB statements, so no `h8` needed),
`pi_model_size_buf` (UniformEstBuf form of (A),(B); range `ν0 ≤ νM`), E10 (`|wCW| ≤ Mw` on the window, `chiTilde n ∈ Icc lo hi` from `window_chart_bounds`), merged with `UniformEstBuf.bind'`.
Elementary lemmas needed: (S) `∑_{n ∈ Icc 1 N} n^(-s) ≤ N^(1-s)/(1-s)` for `0<s<1` by induction using `Real.rpow_one_add_le_one_add_mul_self` (`(N/(N+1))^(1-s) ≤ 1 - (1-s)/(N+1)`);
`∑_{Ioo 0 n} (i^2)⁻¹ ≤ 2` (`sum_Ioo_inv_sq_le`); the split `n^(2/3)/(n-n0) ≤ 2 n^(-1/3) + [n < 2 n0] (2 n0)^(2/3)` for `n > n0`; harmonic bound `∑_{n ∈ Ioc n0 N} 1/(|n-N|+1) ≤ 1 + log N`
(`harmonic_le_one_add_log`, reindex `n ↦ N - n`); and `log c^2 ≤ 4c` to absorb `c^-1 log c * c^(-4/3) log c * (1 + log c)`. All error terms of E8(iii) except the `C' c^-1 log c/(|n-N|+1)` one are bounded with (A) or (B) as listed in (2).


Choose one positive lobe radius `rs` below the minimum allowed by the input shells
and `xiStar`. At that radius merge the `ParamRange` values by taking the minimum
of the positive upper bounds on `ν0`, the pointwise maximum of the lower bounds
on `Kδ`, and the maxima of the buffer thresholds. The band adds the cap
`ν0 ≤ kTip / 10` to use `UpperE1.xsplit_ge`. The lead can intersect this range
with A1–A4 before fixing `P`. The vacuum constant may depend on the buffers of
`P` and is chosen before `D`. All eventual charge thresholds, including the
absorption of `|d| * lam c`, come after `D`. Returning a `UniformEstBuf` leaves
the choice of `P` to the common assembly.

Write `U t = envProfile c (h0Vir P c d) t`,
`H t = hankelTransform srcVir.w U t`, `V = Vker c`, `F = FcVir c`,
`s = xsplit P.toCutoffParams c`, `ys = yOfX s`,
`a = c / 3 * (xiStar - rs)^2`, `b = c / 3 * s^2`,
`err = c ^ (-(4 / 3) : ℝ) * Real.log c`, and `m = c ^ (-(1 / 3) : ℝ) / cStar`.

## Five pieces and Lean interfaces

1. **Lobe, E9.** `UpperA5Outer.c14_lobe_of` proves
   `UniformEst fun rs C P c d => 1 ≤ c ∧
   |(∫ t in Ioc 0 a, (U t - H t) * V t) / F| ≤ C * c ^ (-(4 / 3) : ℝ)`.
   It uses the absolute integrable majorant in E9 and `lobe_over_Fc`.
2. **Band transform, E3.** `UpperA5Outer.c14_band_transform_of` proves
   `UniformEst fun _ C P c d => 1 ≤ c ∧
   |(∫ t in Ioi b, H t * V t) / F| ≤ C * c ^ (-(4 / 3) : ℝ)`.
   The signed band clause suffices and the endpoint is null. E5 gives the
   full pairing integrability via `UpperA5Outer.c14_pair_integrable`.
   These three estimates share the 98-line `UpperA5Outer.lean`.
3. **Band comb, E1/E5/E6.** `UpperA5Band.c14_comb_band_of` proves
   `UniformEstBuf fun rs _ C P c d => UpperA5Reduce.C14Band rs C P c d`,
   where `C14Band` is
   `|(∫ t in Ioi b, U t * V t) / F + slitVacuumMain c ys| ≤ C * err`.
   Auxiliary modules prove the slit Jacobian and Cardy coefficient, uniform
   smooth decay away from the tip, one IBP in the E1 phase, and the E6
   pointwise remainder. E5 supplies continuity and integrability for the
   `t = c * x^2 / 3` substitution. The band modules and detuning estimates total
   about 1.25k lines. The gap from `xsplit_ge` allows replacing slit and
   arc detuning moduli by one at cost `O(c^(-1/3) * δ)`. Keep the dipole
   factor in the mean and in the oscillatory amplitude.
4. **Window, E0/E1/E4/E4b/E4bLobe/E4cAll/E7/E8/E8vi/E10/ETauReg/ECsubReg.**
   The exact outstanding statement is below. Estimated several leaf modules
   and roughly 2–3k lines. E0ii' is an upstream input to the precision already
   in E4. E4cAll covers E4c.
5. **Finite-part combination.** Use the undetuned primitives
   `bandRegularPrimitive y = -1/y - y + 4*y/(1+y²)` and
   `bandTipPrimitive y = -1/(3*y³) + 1/y - y + y³/3`. Both evaluate to zero
   at one. `UpperA5Slit.c14_slit_band_mean` proves
   ```lean
   (c ^ (-(1 / 3) : ℝ) / cStar * alphaC) *
     (∫ y in Ioo s 1, (1 - y ^ 2) * (1 + qSlit y + slitTipFactor c y) / y ^ 2) =
       -slitVacuumMain c s
   ```
   for `0 < c` and `0 < s < 1`. Here that lemma's `s` is a slit
   coordinate. `slitVacuumMain` is `m * alphaC` times the first primitive plus
   `3 * |a_1| / (16 * c)` times the second. The window must identify the same
   primitives at its endpoint. `c14_combB_small` proves
   `|m * combB Wslit Kedge (fDelta Gout δ)| ≤
   ((alphaTip / 2 + 25 * alphaC) * P.Kδ / cStar) * err` from C10(1).
   This permits replacing the band and window mean by their undetuned
   primitives within the stated precision. The normalized dipole coefficient
   and the cancellation at arbitrary slit cutoffs are exact.
   `UpperA5Reduce.c14_vacuum_from_band_window` plugs these bounds into
   `c14_assembly`. The primitives, functional bound and pointwise assembly
   occupy about 300 lines.

## Airy-window implementation

- `UpperA5WindowQuad` proves `real_window_quadrature` and
  `real_window_comb_samples`. The negative endpoint uses
  `UpperE8.zero_geom` and `UpperE8.geom_err`. The positive segment is
  bounded in either orientation by the integral over the ray from the
  smaller endpoint. For `weighted_samples_detuning`, subtract the exact
  `UpperE8.vac_decomp` identities at `d` and `0`. The tails cancel and
  the E8(ii) and E8vi bounds then control `|d| * ∑ Πₙ(0)/(a₁-aₙ)`.
  This avoids repeating the product tail estimates.
- `UpperA5WindowCombQuad.comb_defect_in_x` pulls the same estimate back
  by `u = -κ σ̂(x)`. The intermediate value theorem extends the real-valued
  trace in E10 to the entire real integration interval.
- `UpperA5WindowChart.window_chart_bounds` makes the left gap and the exact
  locations of the right endpoint and middle sites available eventually at
  fixed `P`. `UpperA5WindowRate.window_comb_error_budget` absorbs all errors
  in `c ^ (-(4 / 3) : ℝ) * Real.log c` with the constant chosen before `D`.
  `UpperA5WindowCombEstimate.window_comb_quadrature_of h8 h8vi h10` packages
  these as `UniformEstBuf fun rs _ C P c d => C14CombDefect rs C P c d`.
  `UpperA5WindowMass.window_samples_mass_bound` gives
  `∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), Pi0 P c n ≤ C * c ^ (-(1 / 3) : ℝ)`.
- `UpperA5WindowAiry` defines the reflected Airy kernel, its mass primitive,
  and its linear-moment primitive. The latter is `airyEnergy` plus
  `(-airyZero 1) * airyWindowMass`. `airy_window_primitive_estimates`
  proves the mass through the dipole term and the first moment through
  its inverse-square-root term. `weighted_remainder_at_positive_cutoff`
  bounds the difference between the Airy and finite-part densities
  against a quadratic Taylor remainder by `K * B * (1 + Real.log S)`.
  The integration by parts is on `[10,S]`. On `[0,10]` the remainder
  times the model density is integrable by domination by `v^(-1/2)`.
- `UpperA5WindowDensity` proves the exact normalizations
  `window_comb_normalization`, `window_density_unshifted`, and
  `window_transform_slit_density`. The transform uses `band_identity`
  and `B0ev_eq_B0raw_saddle` in the same unshifted chart. The scale
  identity is `scale_identity` with equal phase arguments. The undetuned
  leading transform model integrates exactly to
  `(c ^ (-(1 / 3) : ℝ) / cStar * alphaC) * (4 * y / (1 + y ^ 2))`
  by `window_transform_slit_integral`.
- `UpperA5WindowCardy.window_cardy_c1` obtains the value and derivative
  bounds on the relative Cardy error from `cardyComplexExpansion`.
  `UpperA5WindowPhysical.window_physical_pairing` uses the monotone
  Jacobian formula for set integrals to obtain the exact pairing in `x`.
  This substitution needs neither E5 nor continuity of the physical
  profiles. `window_e7_physical_pointwise` exposes the Cardy and shifted
  Jacobian factors in the E7 comb. `UpperA5WindowFreeze.freeze_signed_window`
  bounds the prefactor error via an abstract signed pairing and absolute moments.
- `UpperA5WindowMidpoint.window_midpoint_sum` uses Peano kernels on the
  whole interior cells and direct bounds at the ends. It only needs the
  derivative estimates on the closed index interval `[1,N]`.
- `UpperA5WindowLaplace.window_variable_pprim_ibp` proves the variable-damping
  primitive identity across zero. The chain rule off zero uses a Lipschitz
  estimate for the Laplace kernel uniform in its Airy argument on any
  positive damping range. `UpperA5WindowJ32.window_j32_comparator_bound`
  integrates the E4b and E4bLobe comparator errors with variable damping.
  `UpperA5WindowTransformBound.window_transform_remainder_raw` integrates
  the explicit two-sided envelopes for the non-odd part of the E4 remainder.
- `UpperA5WindowSlit` proves `slit_dipole_quartic_remainder` and
  `slit_dipole_finite_part_bound`. The elementary identity
  `w^4 - 1 - 4*(w-1) = (w-1)^2*(w^2 + 2*w + 3)`, where
  `w = ‖mEps δ (I*y)‖`, bounds the subtracted density without a
  mixed-derivative argument. The difference of finite parts at
  `0 < s ≤ 1` is bounded by `δ/(2*s) + 4*δ`.

- `UpperA5WindowFinitePart` (repaired from the Codex WIP): `airyWindowFinitePart`,
  `windowAffinePrimitive`, `airy_window_finite_part_is_limit` (finite part is the small-cutoff limit of
  the regularized integral plus the affine primitive) and `weighted_window_finite_part` (pairing of the
  Airy kernel with a smooth amplitude with Taylor data `A0, A1`; error
  `K*(B*(1+log S) + |A0|*S^(-2) + |A1|/S)`).
- `UpperA5WindowPhysComb.window_physical_comb_freeze`: step (1) of the proof order, conditional. It
  combines `window_e7_physical_pointwise` with `freeze_signed_window` (`A = windowCombWeight`,
  `H = windowPhysicalMultiplier = (1 + Cardy rel)/(1 + c^-1 psi') - 1`) and returns
  `|phys comb - undetuned comb| <= |H x0 + Esm x0 + Xi x0| * S + M*(l*V + X + 3 r^2 T)`.
  Inputs still to be supplied: S (signed integral of `A W J`), T, V, X and the multiplier bounds.
- `UpperA5WindowMoments`: `airyEnv_real_le_one`, `window_change_of_variables` (u = -kappa sigma(x)),
  `integral_one_add_abs_rpow_le`, `window_weighted_abs_bound`, `wtip_re_abs_le` (E8(i) on the real
  line), `window_wtip_weighted_bound`, `window_chart_expanding`, and
  `window_first_moment_bound`: T <= 4C (weight 1) and
  V <= C*((4 lam/kappa)*4*(1+R)^(1/2) + 4 lam s0 * 4) for `|x - x0|`, given
  `sigma-hat' >= 1/(4 lam)` and `|sigma-hat(x0)| <= s0`, `R >= max |u(lo)|, |u(hi)|`.
  With `R ~ c^(2/3)`, `lam ~ c^(-2/3)`, `s0 ~ 1/(c lam)` this gives `l*V = O(c^(-4/3))` for `l = O(1/c)`.

- `UpperA5WindowMultiplier`: `window_multiplier_bounds` (for `rs <= rho`, `c >= c0`,
  `0 < delta < 1/4`, `x in [xi* - rs, xi* + 1]`: `windowPhysicalMultiplier` is differentiable with
  `|H| + |H'| <= K/c`; uses `psiDelta_d2`, `langerTau_near_tip`, `window_cardy_c1`) and
  `window_variation_of_deriv` (Lipschitz variation of `H + Esm` from derivative bounds; feeds the
  `hvar` input of `window_physical_comb_freeze` with `l = K/c + C/c`).

- `UpperA5WindowSigned` (run 4): `window_mass_split`, `window_signed_raw`, `window_signed_rate` and the shell
  `window_signed_bound_of (h8 : E8) (h10 : E10) : UniformEstBuf fun rs _ C P c d =>
  |∫ x in (ξ*-rs)..(xsplit), windowCombWeight x * (Wtip P c d (-(κ σ̂ x))).re * (κ * deriv σ̂ x)| ≤ C * c^(-1/3)`.
  **Shorter route for S** (recorded because the earlier plan said S needs steps (2)-(4)): freeze the weight at `u = 0`
  with the E10 jet, read the frozen mass `∫_{a_N}^{L} W` off E8 (ii) minus E8 (v) (the `Σ_{N+1}^{2N} Pi0` cancel),
  use `window_samples_mass_bound` for `Σ_{2}^{N} Pi0` and bound the variation by `window_wtip_weighted_bound`
  (weight `a|u| + b`, `λ R'` = const). So S needs neither the midpoint sums nor the transform side.
  `window_multiplier_bounds` now also exports `DifferentiableAt psiDelta (langerTau x)`,
  `DifferentiableAt langerTau x` and `1 + c⁻¹ psiDelta' ≠ 0` (the `hψ`, `hτ`, `hden` inputs of the freeze).

Remaining work for `c14_window_of`: see below.

## Outstanding theorem

```lean
theorem c14_window_of (h0 : E0) (h1 : E1) (h4 : E4)
    (h4b : E4b) (h4bL : E4bLobe) (h4cA : E4cAll)
    (h7 : E7) (h8 : E8) (h8vi : E8vi) (h10 : E10)
    (hτ : ETauReg) (hcs : ECsubReg) :
    UniformEstBuf fun rs _ C P c d =>
      UpperA5Reduce.C14Window rs C P c d
```

The body of the existing definition is exactly

```lean
let s := xsplit P.toCutoffParams c
|(∫ t in Ioc (c / 3 * (xiStar - rs) ^ 2) (c / 3 * s ^ 2),
    (envProfile c (h0Vir P c d) t -
      hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t) * Vker c t) / FcVir c +
    d - UpperA5Slit.slitVacuumMain c (yOfX s)| ≤
  C * (c ^ (-(4 / 3) : ℝ) * Real.log c)
```

Status of the proof order (what is proved, what is open):

- Step (1), physical comb: DONE as `window_comb_side_of` (run 5; see (1') below).
- Steps (2)-(4): none assembled. The Lean-level pieces that exist: comb quadrature, mass bound,
  midpoint sums, Airy primitives, finite part (now compiled), Laplace/Pprim IBP, J32 comparator,
  transform remainder, slit dipole finite part. Missing glue (each needs its own leaf module):
  (2a) E8(iii) site sum -> `D_c * combAmp * Rdelta * (1 - exp(-tau_v X_v))`-type midpoint sum
  with `window_midpoint_sum` (needs C^2 of the summand in the Airy index: ETauReg, ECsubReg, E4);
  (3a) `window_hat_decomp` cancellation and the E4 `B0ev` comparison; (3b) the J32/Pprim pieces
  turned into the `X^(-1/2)` finite part; (4a) evaluating `weighted_window_finite_part` at
  `A0, A1` from the Cpre/Csub Taylor data at the shifted origin, and the change to the
  unshifted coordinate; (4b) `slit_dipole_finite_part_bound` against `slitVacuumMain`.

### Interfaces for the remaining steps (run 4; exact Lean shape, in proof order)

Notation: `P0 = P.toCutoffParams`, `N = Nsplit P0 c`, `lo = xiStar - rs`, `hi = xsplit P0 c`,
`wCW = windowCombWeight P0 c`, `u x = -(kappaComb * sigmaHat P0 c x)`, `J x = kappaComb * deriv (sigmaHat P0 c) x`,
`pw = windowPhysicalWeight c`, `err = c^(-(4/3)) * Real.log c`.

**(1') DONE (run 5, commit 2eb8bee4): `UpperA5WindowCombSide.window_comb_side_of (h7 : E7) (h8 : E8) (h8vi : E8vi) (h10 : E10) :
UniformEstBuf fun rs _ C P c d => C14CombSide rs C P c d`** with
`C14CombSide rs C P c d := |∫ lo..hi, pw x * (uProf P c d x * exp (c * Lfun x)) + d - ((∑ n ∈ Icc 2 N, wCW (chiTilde P0 c n) * Pi0 P c n) + ∫ lo..hi, wCW x * (fAiry ((-(κ σ̂ x):ℝ):ℂ)).re * (κ * deriv σ̂ x))| ≤ C * (c^(-4/3) * log c)`
(`pw = windowPhysicalWeight c`, `wCW = windowCombWeight P0 c`, `lo = ξ*-rs`, `hi = xsplit P0 c`). Pointwise core
`window_comb_side_core` (all constants explicit, `combSideB` monotone). Shell tools (UpperA5WindowShell, reusable for every later merge):
`Plus S` (monotone envelope of a statement), `UniformEstBuf.plus`, `Plus.mono`, `UniformEstBuf.and_plus`,
**`UniformEstBuf.bind'`** (hypothesis `UniformEstBuf S`; conclusion's *second* constant `C'` may be chosen from `C₁, C₁'`; the extra
eventual facts, e.g. chart/multiplier/delta thresholds, go into `c₀`), and in CombSide `MonoSt`, `MonoSt.plus`, `MonoSt.and`.
Pattern for a merge: `A_i := UniformEstBuf.plus src_i`, nest `UniformEstBuf.and A_i (…) MonoSt.plus (MonoSt.and …)`, then `refine UniformEstBuf.bind' hall ?_`,
supply `r₂` (min of absolute radii), `R := ⟨kTip/10, fun _ => 0, 0, 0⟩`, `C := 1`, `C'` an explicit monotone function (`combSideB`-style, `gcongr`),
`c₀` from `Filter.Eventually.and` of the eventual facts, then unpack `Plus`.
NOTE E7, E10, E8Cl1 constants sit in different slots: E7 body and signed/quad statements use the THIRD constant, E10 (`toBuf`) and E8Cl1 the SECOND.
Also `UpperE8.e8cl1 : UniformEstBuf E8Cl1` is unconditional (the envelope needs no hypothesis).

**(1'') DONE (run 5, commit after 0c986ce1; UpperA5WindowHatSide).**
`window_split_of_continuous (P) (hc : 0 < c) (hlo : 0 < lo) (hlh : lo ≤ hi) (hu : ContinuousOn (envProfile c (h0Vir P c d)) (Ici 0)) (hh : ContinuousOn (hankelTransform srcVir.w (envProfile c (h0Vir P c d))) (Ici 0)) :
(∫ t in Ioc (c/3*lo^2) (c/3*hi^2), (env t - hankel env t) * Vker c t) / FcVir c = (∫ lo..hi, pw x * (uProf P c d x * exp (c * Lfun x))) - ∫ lo..hi, pw x * (hhatProf P c d x * exp (c * Lfun x))`.
**NEEDS E5** (`ContinuousOn env`, `ContinuousOn hankel` on `Ici 0` are exactly the E5 clauses 2 and 3): the E4 statement alone gives no integrability of `ĥ`, so
`c14_window_of` must take `(h5 : E5)` too (the final `c14_vacuum_of` has `h5`; `UpperA5Assemble.c14_vacuum_of_window` is unaffected). `windowPhysicalWeight_continuousOn` (via `srcVir.continuous_cardyV`).
E4 integrand identity (no analysis, by definition of `Ẽ`): `windowEodd c P B1`, `windowEtilde P c d Cpre B1` (definitionally E4's `Etilde`), `window_hat_integrand`,
`window_hat_integral : ∫ lo..hi, pw * (hhatProf * exp) = -∫ lo..hi, pw * (Cpre c^(1/3) Ihalf(-v, τr) + CsubUp c^(-1/3) J32 v τr + windowEodd + windowEtilde)` (`v = κ σ̂`, `τr = tauReg P0 c (aOfX x)`).
The integrability of the four pieces (needed to split this integral further in step (3)) is NOT yet established: `Ihalf`, `J32` are continuous in `(v, τ)` (check E4b-type lemmas) and `Cpre`, `CsubUp` are `C¹`, so the first
two pieces are continuous on the window; `windowEtilde` is then continuous as the difference of the continuous `ĥ e^{cL}` (E5) and the others.

**(2) site sum -> midpoint sums** (`UpperA5WindowSiteSum`, NOT written). **The E8(iii) concern is RESOLVED without amending E8.**
Run 5 proved (UpperA5Pi0Pointwise, commit 0c986ce1; `UpperE1.coshm1_mid_size`, `UpperE1.pi_model_size`): there is `νM > 0` such that for every
`P` with `P.ν0 ≤ νM` there are `C, c1` with, for `c ≥ c1`, `P.n0 < n ≤ Nsplit`: with `m_n := (1/Ai'(a_n)²)²/(2π²(|a_n|-|a_1|))` (the E8(iii) model weight)
  (A) `m_n * coshm1 P c n ≤ C * (c^(-4/3) * log c)`,   (B) `m_n * coshm1 P c n ≤ C * (c^(-2/3) * n^(-2/3))`
(from `coshm1_mid_eq`, `mid_facts`, `upsilon_bounds`: `coshm1 ≤ C c^(-4/3) log c n^(4/3)` and `≤ C λ n^(2/3)`; `m_n ≤ Cm n^(-4/3)` via
`UpperA4AiryCell.deriv_sq_lower` and `airyZero_abs_bounds`, lemma `model_weight_le`). So no pointwise bound on `Pi0` itself is needed: E8(iii) gives
`|Pi0 - m_n coshm1| ≤ ε_n m_n coshm1 (+ taper, absent for n ≤ N)` and the error sums are, with `|wCW| ≤ Mw` and (A),(B):
  `Σ n^-2 M_n ≲ c^(-4/3) log c` (A);  `Σ λ n^(-1/3) M_n ≲ λ N^(2/3) c^(-4/3) log c ≲ err` (A, `λ N^(2/3) ≲ ν0^(2/3)`);
  `c^-1 log c Σ M_n ≲ c^-1 log c c^(-2/3) N^(1/3) ≲ err` (B);  `Σ λ n^(2/3)/(n-n0) M_n ≲ λ (N^(2/3) + n0^(2/3) log N) c^(-4/3) log c ≲ err` (A);
  `C' c^-1 log c Σ M_n/(|n-N|+1) ≲ c^(-7/3) log^3 c` (A).   For `n ≤ n0`: E8 mass clause `Σ_{n ≤ n0} Pi0 ≤ C' c^(-1/3) δ = O(err)`.
  (The jump term `λ n^(2/3)/(n-n0)` at `n = n0+1` is `λ (n0+1)^(2/3) = O(c^(-2/3))` times `M_n ≲ c^(-4/3) log c`.)
Remaining for (2): the Lean sum bounds above (elementary `Σ n^(-s)` estimates over `Icc`), then the model sum `Σ_{n0<n≤N} wCW(χ̃_n) m_n coshm1_n` against
`∫ F(t) dt` by `window_midpoint_sum` (needs `C²` in the Airy index of the `coshm1_mid_eq` summand: `ETauReg`, `ECsubReg`, E4; and `coshm1_mid_eq` makes the summand explicit:
`Υ (Rdel (1-e^{-2^{2/3} τ_reg |a_n|}) - qSub + C_I Rdel (1-e^{-…}) S1 + C_I S2)`; S1, S2 are the explicit `C_I` brackets).
```lean
theorem window_site_sum_model (h8 h4 hτ hcs ...) : UniformEstBuf fun rs _ C P c d =>
  |∑ n ∈ Finset.Icc 2 N, wCW (chiTilde P0 c n) * Pi0 P c n - ∫ t in (n0+1..N), F P c t| ≤ C * err
```
with `F` the interpolation through `airySite` of `wCW(χ̃ t) m_t coshm1(t)` (replace `Ai'(a_t)^(-4)` by `π²/|a_t|` first; relative `O(t^-3)`).
Use `UniformEstBuf.bind'` with sources E8, e1 (`coshm1_mid_size`), the mass bound, and the E10 weight bound `|wCW| ≤ Mw`.

**(3) `window_hat_decomp` + B0ev + band_identity** (`UpperA5WindowTransformSum`, NOT written): exact statement
`window_hat_decomp` (UpperA5Skeleton) with `L = D_c*Cpre*c^(1/3)`, `M = Mker`, `comp = (2^(2/3) v)^(1/2) e^{-2^(2/3) tau_v v}`,
`main = sqrt π (2^(2/3) v)^(-1/2) e^{-...}`, `g = sqrt π (2^(2/3) v)^(-1/2)`, `Eo = E_odd`, `Et = Etilde`; set `s = [v_lo, v_hi]`
(the chart image). Inputs: E4b `DeltaI`/`J32` comparators, E4bLobe, E4cAll + `window_variable_pprim_ibp`, `window_j32_comparator_bound`,
`window_transform_remainder_raw`. Leading density: `window_transform_slit_density`, `window_transform_slit_integral` (undetuned model
`(c^(-1/3)/cStar*alphaC)*(4y/(1+y²))`), `B0ev` comparison of E4 with relative error `C(δ + c^-1)` and `band_identity`.
**(3b)** the `J32`/`Pprim` integrals reduce to `∫ L sqrt π X^(-1/2)` (finite part) via `window_variable_pprim_ibp`.

**(4a)** `weighted_window_finite_part` with `A0 = Cpre(ξ*)-type`, `A1` from the `Cpre'`/`CsubUp` data (E4 gives `|Cpre'| <= C`,
ECsubReg `CsubUp ∈ C²`), then change of coordinate shifted -> unshifted at the integrated error scale (`window_density_unshifted`).
**(4b)** `slit_dipole_finite_part_bound` against `slitVacuumMain c (yOfX hi)` via `UpperA5Slit.c14_slit_band_mean` and the primitives
`bandRegularPrimitive`, `bandTipPrimitive`.

**Final assembly**: `c14_window_of` = (1') + (1'') + (2) + (3) + (4); `c14_vacuum_of := c14_vacuum_of_window` (UpperA5Assemble).

Original suggested proof order for that statement:

- In the physical window put `W x = (Wtip P c d (windowChartU P0 c x : ℂ)).re`
  and `J x = kappaComb * deriv (sigmaHat P0 c) x`. The next comb estimate is
  ```lean
  |(∫ x in (xiStar - rs)..(xsplit P0 c),
      windowPhysicalWeight c x * (uProf P c d x * Real.exp (c * Lfun x))) -
    (∫ x in (xiStar - rs)..(xsplit P0 c), windowCombWeight P0 c x * W x * J x)| ≤
    C * (c ^ (-(4 / 3) : ℝ) * Real.log c)
  ```
  Freeze the `O(c^(-1))` smooth factors against the signed integrated
  `O(c^(-1/3))` Airy window. Use E8(i) and E7's weighted variation for the
  residuals. The uniform contour quadrature, endpoint changes, and removal
  of the first sample are proved in `window_comb_quadrature_of`.
- Turn the remaining Airy sums into the explicit detuning and secant integrals.
  Apply the midpoint rule to `D_c * combAmp * Rδ * (1 - exp (-τ_v * X_v))`
  and `D_c * Csub * c^(-1/3) * X_v^(1/2) * exp (-τ_v * X_v)`. Replacing the first
  integrand by `D_c * Cpre * c^(1/3) * M` comes after quadrature. E4 only
  bounds one derivative of the existential `Cpre`.
- Integrate the E4 transform remainder, Airy odd term, `J32` comparator,
  and variable-`τ` primitive. ETauReg gives the required lower damping
  bound and chain-rule bounds. Cancel the two quadrature integrals using
  `window_hat_decomp`. For the remaining smooth leading density use the
  E4 `B0ev` comparison with relative error `O(δ + c^(-1))` and the exact
  `band_identity` in the unshifted coordinate. The E4 band clause alone
  would incur `O(c^(-1))` here.
- Integrate the continuous Airy kernel using the quadrature identity, the
  Airy energy asymptotic, and the primitives regularized at the shifted
  coordinate origin. Change to the unshifted coordinate at the integrated
  error scale. At fixed `c, δ`, match the dipole finite part in the slit
  coordinate. Use `tip_match` only as the small-cutoff limit, never at the
  macroscopic split where its error is `O(c^(-1))`. In the regular integral,
  `norm_mEps_slit_near_one` gives `bδ - b0 = O(δ * y^2)`. For the dipole,
  `slit_dipole_quartic_remainder` already subtracts the constant and linear
  terms in `z = y^2` from the explicit `bδ`, with error `O(δ * y^4)`.
  `slit_dipole_finite_part_bound` then controls replacement at positive
  cutoffs. An alternative is to remove detuning from the continuous
  geometric amplitude first, using the real trace in `tipEnvelope` to get
  a pointwise difference of `O(δ * |τ|)` even on the lobe. The surviving
  transform density already has the undetuned factor `(1 - y^2) * qSlit y`.

The checked `UpperA5Assemble.c14_vacuum_of_window h1 h3 h5 h6 h9`
accepts exactly this window estimate and returns
`UniformEstBuf fun _ _ CV P c d => C14Vacuum CV P c d`.
Substituting `c14_window_of` gives the intended final statement.

```lean
theorem c14_vacuum_of (h0 : E0) (h1 : E1) (h3 : E3) (h4 : E4)
    (h4b : E4b) (h4bL : E4bLobe) (h4cA : E4cAll) (h5 : E5)
    (h6 : E6) (h7 : E7) (h8 : E8) (h8vi : E8vi) (h9 : E9) (h10 : E10)
    (hτ : ETauReg) (hcs : ECsubReg) :
    UniformEstBuf fun _ _ CV P c d =>
      0 < FcVir c ∧
      |(-(srcVir.gVac (c / 12) (upperTest srcVir (h0Vir P c d) c)) / π) / FcVir c
        + d - c ^ (-(1 / 3) : ℝ) / cStar *
          combB Wslit Kedge (fDelta Gout (delta P.toCutoffParams c))| ≤
        CV * (c ^ (-(4 / 3) : ℝ) * Real.log c)
```

The field's separate normalization positivity follows by shrinking its charge
range to positive charges and applying `FcVir_pos`. The displayed bound is
the field after reassociating the multiplications.

## Numerical checks and contract audit

`a5/check_identities.py` checks the tip derivative identity, the geometric jet,
and the band scalar coefficient. `a5/check_cutoffs.py` independently integrates
the undetuned band mean and dipole term and checks the negative window primitive
at three choices of `c, ys`. Residuals were below `2 × 10⁻⁶¹` at
60-digit working precision.

The completed pieces required no contract changes. The outstanding window
proof and its use of the amended E-statements have not been fully verified.
