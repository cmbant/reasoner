# A5 design and handoff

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

- Step (1), physical comb: `window_physical_comb_freeze` is proved. Its multiplier inputs are now
  available from `window_multiplier_bounds` + `window_variation_of_deriv` (`|H| <= K/c`, `hvar` with
  `l = (K + C)/c`, `hden` from `|c^-1 psi'| <= M/c <= 1/2` (inside the bound's proof; export if
  needed), `hH` continuity from differentiability); still to instantiate with the chart facts
  (`window_chart_bounds`, `|sigma-hat(xi*)| <= C/(c lam)` from E0's `Psi_c` bound, `xsplit <= xi* + 1`)
  and `Esm` differentiability (E7 gives `ContDiff 1`) -- bookkeeping, no new analysis;
  (b) T and V from `UpperA5WindowMoments` (done), X from E7 (integral clause, directly); (c) **S** is now proved (`window_signed_bound_of`, independent of (2)-(4)); `r^2*T` and `l*V` are absorbed in
  `c^(-4/3)` with `r = O(c^(-2/3))`, `l = O(1/c)`.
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

**(1') `window_comb_side_of`** (UpperA5WindowCombSide, NOT yet written; all inputs proved):
```lean
theorem window_comb_side_of (h7 : E7) (h8 : E8) (h8vi : E8vi) (h10 : E10) :
  UniformEstBuf fun rs _ C P c d =>
    |(∫ x in lo..hi, windowPhysicalWeight c x * (uProf P c d x * Real.exp (c * Lfun x))) + d -
      ((∑ n ∈ Finset.Icc 2 N, wCW (chiTilde P0 c n) * Pi0 P c n) +
        ∫ x in lo..hi, wCW x * (fAiry (u x : ℂ)).re * J x)| ≤ C * err
```
Proof: `window_comb_quadrature_of h8 h8vi h10` (comb defect: `∫ wCW (W - fAiry) J + d = Σ + O(err)`) plus
`window_physical_comb_freeze` at `x0 = xiStar`, `A = wCW`, with: `S` from `window_signed_bound_of`; `T <= 4*C8` and
`V` from `window_wtip_weighted_bound`/`window_first_moment_bound` (`R = kappaComb*tau0/(2*lam c)` from E10, `s0 = C/(c*lam c)` from
`langerTau_xiStar` and `UpperE10TipWin.psiDelta_zero_uniform`: `sigmaHat xi* = c^-1 psiDelta 0 / lam`); `X` from E7's last clause
(`‖W‖ >= |Re W|`, factor `kappaComb`); `Esm, Xi` from E7; `H` from `window_multiplier_bounds` on `[lo, hi] ⊆ [xi*-rs, xi*+1]`
(`xsplit <= xi* + 1` is `UpperE7Unif.sigmaHat_window_unif`); `hvar` from `window_variation_of_deriv` with `l = (K+C7)/c`;
`r = (K + C7 + C7*l0) * c^(-2/3)` (needs `r <= 1`: an extra `c` large), so `3 r^2 T = O(c^(-4/3))`, `l*V = O(c^(-4/3))`
(`lam*(1+R')^(1/2) <= sqrt(l0*(l0+kappa*tau0/2)) * c^(-1/3)`, see `window_signed_rate.hvar1` for the same computation),
`|H x0 + Esm x0 + Xi x0| * S = O(c^(-1) * c^(-1/3))`. Regularity of `wCW` (continuity, `|wCW| <= C`) is the E10 data used inside
`window_signed_raw` (`hwc`); export it as a `UniformEstBuf` conjunct of `window_signed_bound_of` or re-derive from `A`.
Suggested shape of the merge: sources E7, E8, E10, `window_comb_quadrature_of`, `window_signed_bound_of`, chart (`window_chart_bounds`),
multiplier (`window_multiplier_bounds`), `sigmaHat_window_unif`; merge by hand as in `window_comb_quadrature_of`.

**(1'') hat side** `window_hat_side_of (h4 ...)`: `|∫ pw * (-(hhatProf P c d x) * exp (c * Lfun x)) - ∫ pw * [Cpre c^(1/3) Ihalf(-v, tau_v) + CsubUp c^(-1/3) J32 v tau_v + E_odd + Etilde]| = 0`
is an identity of integrands by the definition of `Etilde` in E4 (so only integrability is needed), with `pw` the exact physical weight;
`windowPhysicalWeight = windowCardyDensity * (1 + windowCardyRelative)` and `windowCardyDensity * PrefA4 = ...` (`window_comb_normalization`).
The split `∫ (u - ĥ) = ∫ u - ∫ ĥ` needs integrability of `pw*u*e^{cL}` (E7 + continuity) and of `pw*ĥ*e^{cL}` (E4 pieces).

**(2) site sum -> midpoint sums** (`UpperA5WindowSiteSum`, NOT written).
```lean
-- model summand in the Airy index t (real, t in [n0+1, N]), airySite t = |a_t|/kappa interpolates the zeros:
-- μ t := (1/Ai'(a_t)^2)^2 / (2π²(|a_t| - |a_1|)) is NOT smooth in t: replace Ai'(a_n)^(-4) by π²/|a_n| (relative error O(n^-3)·... ) first
theorem window_site_sum_model (h8 h4 hτ hcs ...) : UniformEstBuf fun rs _ C P c d =>
  |∑ n ∈ Finset.Icc 2 N, wCW (chiTilde P0 c n) * Pi0 P c n - ∫ t in (n0+1..N), F P c t| ≤ C * err
```
with `F t = wCW(χ̃ t) * (π²/|a_t|)/(2π²(|a_t|-|a_1|)) * coshm1(t)` interpolated through `airySite`, i.e. F is the composite of the
`D_c * combAmp * Rdel * (1 - exp (-tau_v X_v))` and `D_c * CsubUp * c^(-1/3) * X_v^(1/2) * exp(-tau_v X_v)` integrands with `v = kappa*sigmaHat`.
`window_midpoint_sum` needs `|F| <= B`, `|F''| <= B/t^2` on `[1, N]` (shifted to start at `n0`).
**CONCERN (E8(iii) may be too weak; check before investing).** The relative error of E8(iii) contains `n^(-2)`, `lam c * n^(2/3)/(n-n0)` and
`c^-1 log c`. Summing `n^(-2) * Pi0 n` over `n0 < n <= N` needs a pointwise size of `Pi0`; E8 only gives the mass `Σ Pi0 <= C c^(-1/3)`
and (`window_samples_mass_bound`) `Pi0 n <= A lam n^(-2/3)`; then `Σ n^(-2) Pi0 n <= A lam Σ n^(-8/3) ≍ c^(-2/3)` which is larger than
the target `c^(-4/3) log c` by `c^(2/3)/log c` (the relative `c^-1 log c` term is fine: `c^-1 log c * c^(-1/3)`). It closes only if `Pi0 n <= C c^(-4/3) log c * n^b`
with `b <= 1/3`-ish (heuristically `Pi0 n ≍ n^(-4/3) coshm1 n` and `coshm1 n ≲ c^(-4/3) log c * n^(4/3)` at small `n`, because `combAmp ≍ (x-xi*)^(-3/2)` makes
`qSub ≍ c^(-4/3) n^(4/3)`). That size is not an E-statement and is not derivable from E8 alone. Proposed amendment (to be checked
numerically first): add to `E8` (or a new `E8Size`) the clause
`∀ n, P.n0 < n → n <= N → Pi0 P c n <= C * (c^(-(4/3)) * Real.log c) * n^(1/3 : ℝ)`  (equivalently the model size `coshm1 P c n <= C c^(-4/3) log c n^(5/3)`).
Same for the `lam c * n^(2/3)/(n - n0)` term.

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
