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

Suggested proof order for that statement:

- Reduce the comb window via E7 and the leading Cardy weight. Freeze the
  `O(c^(-1))` smooth factors against the signed integrated `O(c^(-1/3))`
  Airy window. Use E8(i) and E7's weighted variation for the residuals.
  Apply E8(iv) to the holomorphic E10 amplitude. Adjust the contour endpoints
  using the E8 bounds. E8vi gives the first sample and E10 bounds its weight
  relative to one. The exact `d`-dependence at the other sites costs
  `O(|d| * λ)`.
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
  subtract the constant and linear terms in `z = y^2` from the explicit
  `bδ y = (1 - y^2) * ((1 + y^2) / (1 + (1 - δ)^2 * y^2))^(1/4)`. The mixed derivative
  `∂δ ∂z²` is bounded on the compact rectangle, yielding
  `O(δ * y^4)` in the subtracted density. This replaces the detuned finite
  part by the undetuned one at cost `O(c^(-1) * δ)`. The surviving transform
  density already has the undetuned factor `(1 - y^2) * qSlit y`.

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
