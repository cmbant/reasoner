> Status: done; proof route retained for reference. `E10` is proved (`UpperE10Final.e10`; general weight `gw_e10`, `UpperE10GW`). Declarations are in `THEOREM_MAP.md` (`FiveTerm/Upper*`); the current state is in `../FIVEU_DESIGN.md` (section 4.5) and `../FIVEW_DESIGN.md`.

# FIVE-U E10

## Design

The contract is `UpperDesign.E10` in `UpperEstimatesA5.lean`. It formalizes the real trace, the holomorphic disc, the uniform bound and the two-term jet in C14(a). The estimate retains the additive `c⁻¹` from the change between the unshifted and shifted Langer coordinates.

1. **Chart** (`UpperE10Chart.lean`). Set `tipChartX z = virXPrime (-(Kt : ℂ) * z)`. The two real saddle identities give its signed real trace. Strict monotonicity of `langerTau` identifies each real inverse. Differentiating the trace gives `deriv tipChartX (langerTau x) = (deriv langerTau x)⁻¹`. The positive real expression for the signed slit square extends via `UpperE0.yy_eq_zC_ball` and equals `q(z) = z * psiBase.Y0 z`. The first two coefficients of `Y0` are existing inputs.
2. **Kernel** (`UpperE10Kernel.lean`). The real identity `tanhProd_eq` puts the kernel off the diagonal in terms of that signed square. The normalization is `tipKs z = log (Y0 z) - log slitY`, including the diagonal. The second-variable derivative has the regular expression `dslope (fun w => 1 - slitY / Y0 w) 0 z + slitY * q(z)`, with value `slitB` at zero. Symmetry identifies the real diagonal derivative from the derivative of the kernel trace. This proves the signed extension of the factor already computed by `tip_exponent_eq` on the slit.
3. **Envelope** (`UpperE10Envelope.lean`). `gout_local` supplies a holomorphic extension of `Gout`. In the square-root coordinate `s`, the slit point is `I * s * sqrt (Y0 (s^2))`. Apply the identity theorem from positive real `s` to the product of the continued slit modulus and its known odd phase. On the lobe the resulting real exponential cancels the `Tout` part of `oddLogF`, and the regularizer leaves its explicit even part. Thus the thermal factor times `Fexact` is
   `(1-q)^2 * sqrt(1+6*q+q^2) * ((1+q)/(1+(1-δ)^2*q))^(1/4)`
   on the whole real tip window. This uses the exact definition of `fDelta`, its slit polar formula and the existing local outer extension. No independent factorization or reflection proof is required.
4. **Geometric jet** (`UpperE10Geo.lean`). Twice differentiate the signed slit identity to obtain `X''(0) = 2*(slitB - slitY)`. Multiplying the normalized envelope, kernel exponential and inverse Jacobian gives a uniformly bounded holomorphic `G` with `G(0)=1` and exact slope `g1GeoZero + slitY * (1 - (1-δ)^2)/4`. At `δ=0` this gives `-4π/(15√2)` by symbolic computation.
5. **Shift and assembly** (`UpperE10Inverse.lean`, `UpperE10Final.lean`). The generic small perturbation of the identity has a Banach fixed point on the closed disc of radius `3r/4` for targets in the disc of radius `r/2`. The derivative bound is `1/2`, so the inverse is holomorphic there by the local inverse function theorem. Cauchy's estimate on an interior circle supplies the derivative bound from E0(ii). Bound the unshifted jet by the Schwarz estimate applied to two divided differences and the quadratic exponential estimate. The inverse displacement is at most `M/c`, yielding `c⁻¹` in the transported jet. Use the existing `e10_disc'` in the final cutoff shell.

The formal contract states the real trace at the exact shifted coordinate. The informal sample sentence in its docstring has a first-site caveat: the moved site `chi1 P c d` has shifted coordinate `a₁-d`. Equality at the moved site is read at that coordinate. This requires no change to `E10`.

## Lean interfaces

These declarations are in `FormalResearch.ModularBootstrap.FiveTerm.UpperE10`.
```lean
theorem tipChart :
    ∃ r : ℝ, 0 < r ∧ r ≤ psiBase.rY ∧
      DifferentiableOn ℂ tipChartX (ball 0 r) ∧ tipChartX 0 = (xiStar : ℂ) ∧
      (∀ x : ℝ, 0 < x → |langerTau x| < r →
        tipChartX (langerTau x : ℂ) = (x : ℂ) ∧
        deriv tipChartX (langerTau x : ℂ) = (((deriv langerTau x)⁻¹ : ℝ) : ℂ)) ∧
      (∀ z ∈ ball 0 r, (Complex.cosh ((π : ℂ) * tipChartX z) - (√2 : ℝ)) /
        (Complex.cosh ((π : ℂ) * tipChartX z) + (√2 : ℝ)) = z * psiBase.Y0 z)

theorem tipKernel :
    ∃ r : ℝ, 0 < r ∧ DifferentiableOn ℂ tipKs (ball 0 r) ∧
      DifferentiableOn ℂ tipKernelDerivative (ball 0 r) ∧ tipKs 0 = 0 ∧
      deriv tipKs 0 = (slitB : ℂ) ∧ tipKernelDerivative 0 = (slitB : ℂ) ∧
      ∀ x : ℝ, 0 < x → |langerTau x| < r →
        tipKs (langerTau x : ℂ) = (Ks x : ℂ) ∧
        tipKernelDerivative (langerTau x : ℂ) = ((deriv (fun y => langerK x y) xiStar : ℝ) : ℂ)

theorem tipEnvelope :
    ∃ r : ℝ, 0 < r ∧ r ≤ psiBase.rY ∧
      ∀ (P : CutoffParams) (c x : ℝ), 0 < delta P c → delta P c < 1 / 4 → 0 < x →
        |langerTau x| < r →
        let q := langerTau x * Yr (langerTau x)
        tipThermalReal x * Fexact P c x =
          (1 - q) ^ 2 * √(1 + 6 * q + q ^ 2) *
            ((1 + q) / (1 + (1 - delta P c) ^ 2 * q)) ^ (1 / 4 : ℝ)

theorem tipGeo :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∃ (G : ℂ → ℂ) (g : ℝ), DifferentiableOn ℂ G (ball 0 r) ∧ G 0 = 1 ∧
        deriv G 0 = (g : ℂ) ∧ |g - g1GeoZero| ≤ C * δ ∧
        (∀ z ∈ ball 0 r, ‖G z‖ ≤ C) ∧
        ∀ (P : CutoffParams) (c x : ℝ), delta P c = δ → 0 < x →
          |langerTau x| < r → G (langerTau x : ℂ) = (Ggeo P c x : ℂ)

theorem shiftedTipInverse {r M : ℝ} {h : ℂ → ℂ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (ball 0 r))
    (hsize : M ≤ r / 4) (hbound : ∀ z ∈ ball 0 r, ‖h z‖ ≤ M)
    (hderiv : ∀ z ∈ closedBall 0 (3 * r / 4), ‖deriv h z‖ ≤ 1 / 2) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (ball 0 (r / 2)) ∧
      (∀ w ∈ ball 0 (r / 2), T w ∈ ball 0 (3 * r / 4) ∧
        T w + h (T w) = w ∧ ‖T w - w‖ ≤ M) ∧
      ∀ z ∈ ball 0 (3 * r / 4), z + h z ∈ ball 0 (r / 2) → T (z + h z) = z

theorem e10 : E10
```

The intermediate `tipOuterLobeNorm` and `tipChartSecond` also have guards. The private assembly interfaces bound the exponential product on the unshifted disc and use E0(ii) for the small perturbation. The endpoint and window inclusion are the existing `UpperE10Disc.e10_disc'`.

## Verification and delivery

- The required dependency build completed successfully. `UpperE10Final.lean` passed `lake env lean`, and the leaf build for `FormalResearch.ModularBootstrap.FiveTerm.UpperE10Final` completed successfully. The final guard confirms the standard dependencies `[propext, Classical.choice, Quot.sound]`. All three clauses of E10 are proved.
- The shared worktree administration directory is mounted read-only, so ordinary `git add` could not lock its index. The three commits are on `lean-fiveu-e10` in the separate local Git directory `/home/user/scratch/codex/e10-commit.IISitJ/.git`. The sandbox blocked the configured signing service, so the commits are unsigned. The shared worktree retains the same source edits.
- The verified bundle is `/home/user/scratch/codex/lean-fiveu-e10.bundle`. Its prerequisite is `72b604e0`. The commits are `3e0ae2d1` for the chart, kernel and inverse, `665289bc` for the signed envelope and geometric jet, and `e830958a` for the full E10 assembly.
