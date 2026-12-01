module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpAiry
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCpreSmooth
public import FormalResearch.ModularBootstrap.FiveTerm.UpperGammaOdd

/-!
# The Region-I secant Laplace-Airy decomposition of `-ĥ_0 e^{c'L}` (assembly of S5 and S6)

C11 (2), `cts:regI-vdC`.  **Proved.**  With `λ = c`, `μ = c^{-1/3}`, `â = a + ψ/c`, `v = -c^{2/3} â/2^{2/3}`, `τ = c^{1/3} σ`:
if the real number `H = -ĥ_0(c'x²/3) e^{c'L(x)}` is `√(2c/(3x)) e^{iπ/4}` times the real-line three pieces (the Hankel
representation split at `±V(s₁)`, a named hypothesis `hHank`) and the three pieces are `modelInt + remInt + E` (S5), then

`H = C_pre^{(k)} c^{1/3} I_half(-v, τ) + C_sub^{(k)} c^{-1/3} J_{3/2}(v, τ) + O_odd^{(k)} K₁(v, τ) + R`,
`|R| ≤ √(2c/(3x)) (‖remInt‖ + ‖E‖)`,

with the coefficients read off the secant data of `B = ampB(·, a)`:
`C_pre^{(k)} = 2√(2/(3x)) Re C₀` (`= cpreExp` for `k = c`), `C_sub^{(k)} = -2√(2π/(3x)) Re C₁`,
`O_odd^{(k)} = 2√(2π/(3x)) Re B₁` (`B₁ = Γ₁(a)`, so `O_odd K₁(v, 0) = E_odd` of `E4` on `v ≥ 1`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval
open FormalResearch.Special FormalResearch.EvenOddSplit

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign

noncomputable section

/-- `√(2c/(3x)) μ^{1/2} 2 = 2√(2/(3x)) c^{1/3}` etc.: the real scalings, `μ = c^{-1/3}`. -/
lemma regI_scalings {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Real.sqrt (2 * c / (3 * x)) * ((c ^ (-(1 / 3 : ℝ))) ^ (1 / 2 : ℝ) * 2) = 2 * Real.sqrt (2 / (3 * x)) * c ^ (1 / 3 : ℝ) ∧
    Real.sqrt (2 * c / (3 * x)) * ((c ^ (-(1 / 3 : ℝ))) ^ (5 / 2 : ℝ) * (-2 * Real.sqrt π)) =
      (-2 * Real.sqrt (2 * π / (3 * x))) * c ^ (-(1 / 3) : ℝ) ∧
    Real.sqrt (2 * c / (3 * x)) * ((c ^ (-(1 / 3 : ℝ))) ^ (3 / 2 : ℝ) * (2 * Real.sqrt π)) =
      2 * Real.sqrt (2 * π / (3 * x)) := by
  have hx3 : 0 < 3 * x := by positivity
  have h2 : Real.sqrt (2 * c / (3 * x)) = Real.sqrt (2 / (3 * x)) * c ^ (1 / 2 : ℝ) := by
    rw [show 2 * c / (3 * x) = 2 / (3 * x) * c by ring, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow c]
  have h3 : Real.sqrt (2 * π / (3 * x)) = Real.sqrt π * Real.sqrt (2 / (3 * x)) := by
    rw [show 2 * π / (3 * x) = π * (2 / (3 * x)) by ring, Real.sqrt_mul Real.pi_pos.le]
  have hp : ∀ p : ℝ, (c ^ (-(1 / 3 : ℝ))) ^ p = c ^ (-(1 / 3 : ℝ) * p) := fun p => (Real.rpow_mul hc.le _ _).symm
  rw [hp, hp, hp, h2, h3]
  refine ⟨?_, ?_, ?_⟩
  · have : c ^ (1 / 2 : ℝ) * c ^ (-(1 / 3 : ℝ) * (1 / 2)) = c ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hc]; norm_num
    calc _ = 2 * Real.sqrt (2 / (3 * x)) * (c ^ (1 / 2 : ℝ) * c ^ (-(1 / 3 : ℝ) * (1 / 2))) := by ring
      _ = _ := by rw [this]
  · have : c ^ (1 / 2 : ℝ) * c ^ (-(1 / 3 : ℝ) * (5 / 2)) = c ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc]; norm_num
    calc _ = -2 * Real.sqrt π * Real.sqrt (2 / (3 * x)) * (c ^ (1 / 2 : ℝ) * c ^ (-(1 / 3 : ℝ) * (5 / 2))) := by ring
      _ = _ := by rw [this]; ring
  · have : c ^ (1 / 2 : ℝ) * c ^ (-(1 / 3 : ℝ) * (3 / 2)) = 1 := by
      rw [← Real.rpow_add hc]; norm_num
    calc _ = 2 * Real.sqrt π * Real.sqrt (2 / (3 * x)) * (c ^ (1 / 2 : ℝ) * c ^ (-(1 / 3 : ℝ) * (3 / 2))) := by ring
      _ = _ := by rw [this]; ring

/-- **Region-I decomposition of `-ĥ_0 e^{c'L}`.**  Class: proved from the S5 identity and the Hankel representation
(both hypotheses; see the module docstring). -/
theorem upperIbp_regI_decomp {δ k c a ψ s₁ rs x : ℝ} {F ψt : ℂ → ℂ} {E : ℂ} {Hval : ℝ}
    (hc : 0 < c) (hx : 0 < x) (hs : 0 < s₁) (hah : -(s₁ ^ 2 / 2) ≤ a) (hσ : 0 ≤ sigmaDelta δ a)
    (hHank : (Hval : ℂ) = (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
      edgePieces δ k c a s₁ F)
    (hS5 : edgePieces δ k c a s₁ F = modelInt δ k c a ψ s₁ rs F ψt + remInt δ k c a ψ s₁ rs F ψt + E) :
    ∃ R : ℝ,
      Hval = (2 * Real.sqrt (2 / (3 * x)) * (secC0 (ampBa δ k F ψt a) (ahat a ψ c)).re) * c ^ (1 / 3 : ℝ) *
          Ihalf (-(-(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ))) (c ^ (1 / 3 : ℝ) * sigmaDelta δ a) +
        (-2 * Real.sqrt (2 * π / (3 * x)) *
            (secC1 (ampBa δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re) * c ^ (-(1 / 3) : ℝ) *
          J32 (-(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ)) (c ^ (1 / 3 : ℝ) * sigmaDelta δ a) +
        (2 * Real.sqrt (2 * π / (3 * x)) * (secB1 (ampBa δ k F ψt a) (ahat a ψ c)).re) *
          K1ker (-(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ)) (c ^ (1 / 3 : ℝ) * sigmaDelta δ a) + R ∧
      |R| ≤ Real.sqrt (2 * c / (3 * x)) * (‖remInt δ k c a ψ s₁ rs F ψt‖ + ‖E‖) := by
  set σ : ℝ := sigmaDelta δ a with hσdef
  set μ : ℝ := c ^ (-(1 / 3 : ℝ)) with hμdef
  have hμ : 0 < μ := Real.rpow_pos_of_pos hc _
  have hμ3 : c * μ ^ 3 = 1 := by
    have : μ ^ 3 = c ^ (-1 : ℝ) := by
      rw [hμdef, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
    rw [this, Real.rpow_neg_one]; field_simp
  have hcμ : c * μ = c ^ (2 / 3 : ℝ) := by
    rw [hμdef, ← Real.rpow_one_add' hc.le (by norm_num)]; norm_num
  have hμinv : σ / μ = c ^ (1 / 3 : ℝ) * σ := by
    rw [hμdef, Real.rpow_neg hc.le, div_inv_eq_mul, mul_comm]
  set ahr : ℝ := a + ψ / c with hahr
  have hlin : c * ahr = c * a + ψ := by rw [hahr]; field_simp
  have hahat : ahat a ψ c = (ahr : ℂ) := by unfold ahat; rw [hahr]; push_cast; rfl
  set v : ℝ := -(c ^ (2 / 3 : ℝ) * ahr) / 2 ^ (2 / 3 : ℝ) with hv
  have h23 : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := by positivity
  have hahv : c * μ * ahr = -(2 ^ (2 / 3 : ℝ) * v) := by
    rw [hcμ, hv]; field_simp
  have hahu : c * μ * ahr = 2 ^ (2 / 3 : ℝ) * (-v) := by rw [hahv]; ring
  have hd0 : 0 < s₁ / 2 := by positivity
  -- the model integral
  have hmod : modelInt δ k c a ψ s₁ rs F ψt =
      secC0 (ampBa δ k F ψt a) (ahat a ψ c) * lineT (fun _ => 1) c (ahr : ℂ) σ (s₁ / 2) +
      secC1 (ampBa δ k F ψt a) rs (ahat a ψ c) (σ : ℂ) * lineT (fun s => s ^ 2 + (ahr : ℂ)) c (ahr : ℂ) σ (s₁ / 2) +
      secB1 (ampBa δ k F ψt a) (ahat a ψ c) * lineT (fun s => Complex.I * s) c (ahr : ℂ) σ (s₁ / 2) := by
    unfold modelInt
    rw [hahat]
    exact modelInt_split hc hs hah hσ hlin _ _ _
  have T0 := lineT0_eq (u := -v) hμ hμ3 hσ hd0 hahu
  have T1 := lineT1_eq hμ hμ3 hσ hd0 hahv
  have T2 := lineT2_eq hμ hμ3 hσ hd0 hahv
  set sq : ℝ := Real.sqrt (2 * c / (3 * x)) with hsq
  set eI : ℂ := Complex.exp ((π : ℂ) * Complex.I / 4) with heI
  set C0 := secC0 (ampBa δ k F ψt a) (ahat a ψ c) with hC0
  set C1 := secC1 (ampBa δ k F ψt a) rs (ahat a ψ c) (σ : ℂ) with hC1
  set B1 := secB1 (ampBa δ k F ψt a) (ahat a ψ c) with hB1
  set Rm := remInt δ k c a ψ s₁ rs F ψt with hRm
  have hmain : (Hval : ℂ) = (sq : ℂ) * (C0 * ((μ ^ (1 / 2 : ℝ) * (2 * Ihalf (-v) (σ / μ)) : ℝ) : ℂ) +
      C1 * ((μ ^ (5 / 2 : ℝ) * (-2 * Real.sqrt π * J32 v (σ / μ)) : ℝ) : ℂ) +
      B1 * ((μ ^ (3 / 2 : ℝ) * (2 * Real.sqrt π * K1ker v (σ / μ)) : ℝ) : ℂ)) + (sq : ℂ) * (eI * (Rm + E)) := by
    rw [hHank, hS5, hmod, ← T0, ← T1, ← T2]
    ring
  obtain ⟨hs0, hs1, hs2⟩ := regI_scalings hc hx
  refine ⟨((sq : ℂ) * (eI * (Rm + E))).re, ?_, ?_⟩
  · have hre := congrArg Complex.re hmain
    rw [Complex.ofReal_re, Complex.add_re] at hre
    have key : ((sq : ℂ) * (C0 * ((μ ^ (1 / 2 : ℝ) * (2 * Ihalf (-v) (σ / μ)) : ℝ) : ℂ) +
        C1 * ((μ ^ (5 / 2 : ℝ) * (-2 * Real.sqrt π * J32 v (σ / μ)) : ℝ) : ℂ) +
        B1 * ((μ ^ (3 / 2 : ℝ) * (2 * Real.sqrt π * K1ker v (σ / μ)) : ℝ) : ℂ))).re =
        sq * (μ ^ (1 / 2 : ℝ) * (2 * Ihalf (-v) (σ / μ))) * C0.re +
        sq * (μ ^ (5 / 2 : ℝ) * (-2 * Real.sqrt π * J32 v (σ / μ))) * C1.re +
        sq * (μ ^ (3 / 2 : ℝ) * (2 * Real.sqrt π * K1ker v (σ / μ))) * B1.re := by
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [key] at hre
    have e0 : sq * (μ ^ (1 / 2 : ℝ) * (2 * Ihalf (-v) (σ / μ))) = 2 * Real.sqrt (2 / (3 * x)) * c ^ (1 / 3 : ℝ) *
        Ihalf (-v) (σ / μ) := by
      have := hs0
      rw [← hμdef] at this
      calc _ = (sq * (μ ^ (1 / 2 : ℝ) * 2)) * Ihalf (-v) (σ / μ) := by ring
        _ = _ := by rw [hsq, this]
    have e1 : sq * (μ ^ (5 / 2 : ℝ) * (-2 * Real.sqrt π * J32 v (σ / μ))) =
        (-2 * Real.sqrt (2 * π / (3 * x))) * c ^ (-(1 / 3) : ℝ) * J32 v (σ / μ) := by
      have := hs1
      rw [← hμdef] at this
      calc _ = (sq * (μ ^ (5 / 2 : ℝ) * (-2 * Real.sqrt π))) * J32 v (σ / μ) := by ring
        _ = _ := by rw [hsq, this]
    have e2 : sq * (μ ^ (3 / 2 : ℝ) * (2 * Real.sqrt π * K1ker v (σ / μ))) =
        2 * Real.sqrt (2 * π / (3 * x)) * K1ker v (σ / μ) := by
      have := hs2
      rw [← hμdef] at this
      calc _ = (sq * (μ ^ (3 / 2 : ℝ) * (2 * Real.sqrt π))) * K1ker v (σ / μ) := by ring
        _ = _ := by rw [hsq, this]
    rw [e0, e1, e2, hμinv] at hre
    have hv' : v = -(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ) := by rw [hv, hahr]
    rw [hv'] at hre
    linarith only [hre]
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), heI]
    have : ‖Complex.exp ((π : ℂ) * Complex.I / 4)‖ = 1 := by
      rw [show (π : ℂ) * Complex.I / 4 = ((π / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [this, one_mul]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

/-- `C₀ = Γ(a)`: the leading secant coefficient is `gammaFun` of `UpperGamma` (`ψt(a) = ψ`). -/
lemma secC0_eq_gammaFun (δ k c a ψ : ℝ) (F ψt : ℂ → ℂ) (hψ : ψt (a : ℂ) = (ψ : ℂ)) :
    secC0 (ampBa δ k F ψt a) (ahat a ψ c) = gammaFun δ k c F ψt (a : ℂ) := by
  unfold secC0 ampBa ahat gammaFun
  rw [hψ]

/-- `B₁ = Γ₁(a)`: the odd leading secant coefficient is `gamma1Fun` of `UpperGammaOdd` (`ψt(a) = ψ`). -/
lemma secB1_eq_gamma1Fun (δ k c a ψ : ℝ) (F ψt : ℂ → ℂ) (hψ : ψt (a : ℂ) = (ψ : ℂ)) :
    secB1 (ampBa δ k F ψt a) (ahat a ψ c) = gamma1Fun δ k c F ψt (a : ℂ) := by
  unfold secB1 ampBa ahat gamma1Fun
  rw [hψ]

/-- `C_pre^{(k)} = cpreExp` at `a = a(x)`. -/
lemma cpreScale_secC0_eq_cpreExp (δ k c ψ x : ℝ) (F ψt : ℂ → ℂ) (hψ : ψt ((aOfX x : ℝ) : ℂ) = (ψ : ℂ)) :
    cpreScale x * (secC0 (ampBa δ k F ψt (aOfX x)) (ahat (aOfX x) ψ c)).re = cpreExp δ k c F ψt x := by
  rw [secC0_eq_gammaFun δ k c (aOfX x) ψ F ψt hψ]
  rfl

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.regI_scalings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regI_scalings

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_regI_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_regI_decomp

/-- **The `Ẽ` of `E4`, exactly.**  With `Ẽ := H - C_pre c^{1/3} I_half(-v, τ) - C_sub c^{-1/3} J_{3/2}(v, τ) - E_odd` (the definition in
`E4`, `E_odd = 4π√(2π/(3x)) B₁ Ai(-v) Ai'(-v) 1_{1 ≤ v}`), `B₁ = Re Γ₁(a)` and the S5/Hankel hypotheses of `upperIbp_regI_decomp`,

`Ẽ = (C_pre^{(k)} - C_pre) c^{1/3} I_half + (C_sub^{(k)} - C_sub) c^{-1/3} J_{3/2} + O_odd^{(k)} (K₁(v, τ) - 2π Ai Ai' 1_{1 ≤ v}) + R`,
`|R| ≤ √(2c/(3x)) (‖remInt‖ + ‖E‖)`.

The four summands are what the remaining inputs bound: the `C_pre` link (`k = c` vs `k_x`), the secant precision of `C_sub`, `B₁ = O(c^{-2/3})`
with the `K₁` bounds, and the S7 bound on the remainder integral.  Class: proved (algebra). -/
theorem upperIbp_etilde_decomp {δ k c a ψ s₁ rs x Cpre Csub B1 : ℝ} {F ψt : ℂ → ℂ} {E : ℂ} {Hval : ℝ}
    (hc : 0 < c) (hx : 0 < x) (hs : 0 < s₁) (hah : -(s₁ ^ 2 / 2) ≤ a) (hσ : 0 ≤ sigmaDelta δ a)
    (hHank : (Hval : ℂ) = (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
      edgePieces δ k c a s₁ F)
    (hS5 : edgePieces δ k c a s₁ F = modelInt δ k c a ψ s₁ rs F ψt + remInt δ k c a ψ s₁ rs F ψt + E)
    (hB1 : B1 = (secB1 (ampBa δ k F ψt a) (ahat a ψ c)).re) :
    ∃ R : ℝ, |R| ≤ Real.sqrt (2 * c / (3 * x)) * (‖remInt δ k c a ψ s₁ rs F ψt‖ + ‖E‖) ∧
      ∀ v τ : ℝ, v = -(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ) → τ = c ^ (1 / 3 : ℝ) * sigmaDelta δ a →
        Hval - Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ - Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ -
            4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0) =
          ((2 * Real.sqrt (2 / (3 * x)) * (secC0 (ampBa δ k F ψt a) (ahat a ψ c)).re - Cpre) * c ^ (1 / 3 : ℝ) *
              Ihalf (-v) τ) +
            ((-2 * Real.sqrt (2 * π / (3 * x)) * (secC1 (ampBa δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re - Csub) *
              c ^ (-(1 / 3) : ℝ) * J32 v τ) +
            2 * Real.sqrt (2 * π / (3 * x)) * B1 * (K1ker v τ - 2 * π * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)) + R := by
  obtain ⟨R, hR, hRb⟩ := upperIbp_regI_decomp hc hx hs hah hσ hHank hS5
  refine ⟨R, hRb, fun v τ hv hτ => ?_⟩
  subst hv hτ hB1
  rw [hR]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.cpreScale_secC0_eq_cpreExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cpreScale_secC0_eq_cpreExp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_etilde_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_etilde_decomp

end

end FormalResearch.ModularBootstrap.FiveTerm
