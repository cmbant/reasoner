module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCHermitian
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuSecant
public import FormalResearch.ModularBootstrap.FiveTerm.UpperAmpOdd

/-!
# The secant coefficient of `B_even` equals `C^up_sub`'s divided difference to `O(δ + 1/k + ε_ψ + M² + 1/c + σ²)` (`E4`; TeX 966-975)

The coarse bound `csub_secant_close` is linear in the comb remainder `M = ‖F‖`; with `M ≍ λ = O(c'^{-2/3})` this loses `c'^{1/3}`.
Here the Hermitian structure of `F` (`UpperBCHermitian`) gives the factorisation `B = B⁰ e^{iθ₁}`, `B⁰ = ampB δ k 0 ψ`, and the
even part of a product, `Ev(B⁰ X) = Ev(B⁰) Ev(X) + q Od(B⁰) Od(X)` (`evenPart_mul`), `X = e^{iθ₁}`, `θ₁` odd: `Ev(X) - 1 = O(M²)`,
`Od(X) = O(M)`.  With `Od(B⁰) = (q + a) Õ_0 + O(δ + 1/k + ε_ψ)` (`Õ_0(-a; a) = 0`), the cross term `q (q + a) W_×` is split by the identity
`q (q + a) = (q + â)(q + τ) + q (a - â - τ) - â τ` (`upperCfu_cross_term`): the first term has vanishing divided difference at the nodes
`-â, -τ` (`divQ_zero_of_factor`) and the rest is `O(M (Ψ/c + τ))`.  The result is `O(M²)`, not `O(M)`.
Class: proved.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.FineOrderSigned

/-! ### Kernel-level algebra -/

/-- The even kernel of a product: `Ev(h₁h₂) = Ev h₁ Ev h₂ + w² Od h₁ Od h₂`. -/
lemma evenKernel_mul (h₁ h₂ : ℂ → ℂ) (w : ℂ) :
    evenKernel (fun s => h₁ s * h₂ s) w =
      evenKernel h₁ w * evenKernel h₂ w + w ^ 2 * (oddKernel h₁ w * oddKernel h₂ w) := by
  by_cases hw : w = 0
  · subst hw
    simp only [evenKernel, neg_zero]
    ring
  · rw [oddKernel_of_ne h₁ hw, oddKernel_of_ne h₂ hw]
    simp only [evenKernel]
    field_simp
    ring

/-- The even part of a product: `Ev(h₁ h₂)(q) = Ev h₁(q) Ev h₂(q) + q Od h₁(q) Od h₂(q)`. -/
lemma evenPart_mul (h₁ h₂ : ℂ → ℂ) (q : ℂ) :
    evenPart (fun s => h₁ s * h₂ s) q =
      evenPart h₁ q * evenPart h₂ q + q * (oddPart h₁ q * oddPart h₂ q) := by
  unfold evenPart oddPart
  rw [evenKernel_mul]
  congr 2
  exact sq_cpow_inv_two q

/-- The even part depends only on the values on the ball: if `h = h'` on `ball 0 r` then `Ev h q = Ev h' q` for `‖q‖ < r²`. -/
lemma evenPart_congr_ball {h h' : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (heq : ∀ s ∈ ball (0 : ℂ) r, h s = h' s) {q : ℂ}
    (hq : q ∈ ball (0 : ℂ) (r ^ 2)) : evenPart h q = evenPart h' q := by
  have hw : q ^ (2⁻¹ : ℂ) ∈ ball (0 : ℂ) r := norm_cpow_inv_two_lt hr.le hq
  have hw' : -q ^ (2⁻¹ : ℂ) ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
  unfold evenPart evenKernel
  rw [heq _ hw, heq _ hw']

/-- Linearity of `oddPart`. -/
lemma oddPart_sub' {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hg : DifferentiableOn ℂ g (ball 0 r)) (q : ℂ) :
    oddPart (fun s => f s - g s) q = oddPart f q - oddPart g q := by
  unfold oddPart
  exact oddKernel_sub hr hf hg _

/-- `i · oddPartI = oddPart`. -/
lemma I_mul_oddPartI (h : ℂ → ℂ) (q : ℂ) : Complex.I * oddPartI h q = oddPart h q := by
  unfold oddPartI
  rw [← mul_assoc, mul_neg, Complex.I_mul_I]
  ring

/-! ### Divided differences with a factored zero -/

/-- The divided difference of `(q - c)(q - q') W(q)` at the nodes `c, q'` vanishes (Cauchy). -/
lemma divQ_zero_of_factor {W : ℂ → ℂ} {R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ) (hW : DifferentiableOn ℂ W (ball 0 ρ))
    {c q : ℂ} (hc : ‖c‖ < R) (hq : ‖q‖ < R) :
    divQ (fun z => (z - c) * (z - q) * W z) R c q = 0 := by
  unfold divQ
  have hcongr : ∮ ζ in C(0, R), (fun z => (z - c) * (z - q) * W z) ζ / ((ζ - q) * (ζ - c)) =
      ∮ ζ in C(0, R), W ζ := by
    refine circleIntegral.integral_congr hR.le fun ζ hζ => ?_
    have hζR : ‖ζ‖ = R := mem_sphere_zero_iff_norm.1 hζ
    have h1 : ζ - q ≠ 0 := by
      intro h0; have : ‖ζ‖ = ‖q‖ := by rw [sub_eq_zero.1 h0]
      linarith
    have h2 : ζ - c ≠ 0 := by
      intro h0; have : ‖ζ‖ = ‖c‖ := by rw [sub_eq_zero.1 h0]
      linarith
    simp only
    field_simp
  rw [hcongr]
  have hdc : DiffContOnCl ℂ W (ball (0 : ℂ) R) := hW.diffContOnCl_ball (closedBall_subset_ball hRρ)
  rw [hdc.circleIntegral_eq_zero hR.le]
  simp

/-- `divQ` depends only on the values on the circle. -/
lemma divQ_congr_sphere {f g : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R) (hfg : ∀ ζ ∈ sphere (0 : ℂ) R, f ζ = g ζ) (c q : ℂ) :
    divQ f R c q = divQ g R c q := by
  unfold divQ
  congr 1
  exact circleIntegral.integral_congr hR fun ζ hζ => by simp only [hfg ζ hζ]

/-- Linearity of `divQ` (sum). -/
lemma divQ_add {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hf : ContinuousOn f (sphere (0 : ℂ) R))
    (hg : ContinuousOn g (sphere (0 : ℂ) R)) {c q : ℂ} (hc : ‖c‖ < R) (hq : ‖q‖ < R) :
    divQ (fun z => f z + g z) R c q = divQ f R c q + divQ g R c q := by
  unfold divQ
  rw [← smul_add, ← circleIntegral.integral_add
    ((continuousOn_divQ_integrand hf hc hq).circleIntegrable hR.le)
    ((continuousOn_divQ_integrand hg hc hq).circleIntegrable hR.le)]
  simp only [add_div]

/-! ### The abstract perturbation estimate -/

/-- **Secant estimate for a perturbed even part.**  For `E, X₁, X_o, Õ, D` holomorphic on `ball 0 ρ₀ ⊃ closedBall 0 R`, with sup bounds on the
circle `‖ζ‖ = R` and nodes `‖c‖, ‖q'‖ ≤ R/2`:
`‖[c, q'] (E X₁ + q ((q + a) Õ + D) X_o)‖ ≤ (R / (R/2)²)(C_E e₁ + (R ‖a + c + q'‖ + ‖c‖‖q'‖) K x₁ + R d₁ x₁)`.
The `(q + a) Õ X_o q` term is `(q - c)(q - q') Õ X_o + (q (a + c + q') - c q') Õ X_o`; the first has vanishing divided difference.
Class: proved. -/
theorem divQ_perturb_bound {R ρ0 : ℝ} (hR : 0 < R) (hRρ : R < ρ0) {E X1 Xo Ot Dl : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E (ball 0 ρ0)) (hX1 : DifferentiableOn ℂ X1 (ball 0 ρ0))
    (hXo : DifferentiableOn ℂ Xo (ball 0 ρ0)) (hOt : DifferentiableOn ℂ Ot (ball 0 ρ0))
    (hDl : DifferentiableOn ℂ Dl (ball 0 ρ0)) {CE e1 x1 K d1 : ℝ}
    (bE : ∀ ζ ∈ sphere (0 : ℂ) R, ‖E ζ‖ ≤ CE) (b1 : ∀ ζ ∈ sphere (0 : ℂ) R, ‖X1 ζ‖ ≤ e1)
    (bo : ∀ ζ ∈ sphere (0 : ℂ) R, ‖Xo ζ‖ ≤ x1) (bK : ∀ ζ ∈ sphere (0 : ℂ) R, ‖Ot ζ‖ ≤ K)
    (bd : ∀ ζ ∈ sphere (0 : ℂ) R, ‖Dl ζ‖ ≤ d1) (a c q' : ℂ) (hc : ‖c‖ ≤ R / 2) (hq : ‖q'‖ ≤ R / 2) :
    ‖divQ (fun q => E q * X1 q + q * ((q + a) * Ot q + Dl q) * Xo q) R c q'‖ ≤
      R * (CE * e1 + (R * ‖a + c + q'‖ + ‖c‖ * ‖q'‖) * (K * x1) + R * (d1 * x1)) / (R / 2) ^ 2 := by
  have hsph : ∀ ζ ∈ sphere (0 : ℂ) R, ζ ∈ ball (0 : ℂ) ρ0 := fun ζ hζ => by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact hRρ
  have hcR : ‖c‖ < R := by linarith
  have hqR : ‖q'‖ < R := by linarith
  set T : ℂ → ℂ := fun q => E q * X1 q + q * ((q + a) * Ot q + Dl q) * Xo q with hT
  set Z : ℂ → ℂ := fun z => (z - c) * (z - q') * (Ot z * Xo z) with hZ
  have hTd : DifferentiableOn ℂ T (ball 0 ρ0) := by
    refine (hE.mul hX1).add ?_
    exact ((differentiableOn_id.mul ((differentiableOn_id.add_const a).mul hOt |>.add hDl))).mul hXo
  have hZd : DifferentiableOn ℂ Z (ball 0 ρ0) :=
    (((differentiableOn_id.sub_const c).mul (differentiableOn_id.sub_const q')).mul (hOt.mul hXo))
  have hTc : ContinuousOn T (sphere (0 : ℂ) R) := hTd.continuousOn.mono hsph
  have hZc : ContinuousOn Z (sphere (0 : ℂ) R) := hZd.continuousOn.mono hsph
  have hZ0 : divQ Z R c q' = 0 := divQ_zero_of_factor hR hRρ (hOt.mul hXo) hcR hqR
  have hsub := divQ_sub hR hTc hZc hcR hqR
  rw [hZ0, sub_zero] at hsub
  have hbd : ∀ ζ ∈ sphere (0 : ℂ) R, ‖T ζ - Z ζ‖ ≤
      CE * e1 + (R * ‖a + c + q'‖ + ‖c‖ * ‖q'‖) * (K * x1) + R * (d1 * x1) := by
    intro ζ hζ
    have hζR : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    have e : T ζ - Z ζ = E ζ * X1 ζ + (ζ * (a + c + q') - c * q') * (Ot ζ * Xo ζ) + ζ * (Dl ζ * Xo ζ) := by
      simp only [hT, hZ]; ring
    rw [e]
    have h1 : ‖E ζ * X1 ζ‖ ≤ CE * e1 := by
      rw [norm_mul]
      exact mul_le_mul (bE ζ hζ) (b1 ζ hζ) (norm_nonneg _) ((norm_nonneg _).trans (bE ζ hζ))
    have h2 : ‖(ζ * (a + c + q') - c * q') * (Ot ζ * Xo ζ)‖ ≤ (R * ‖a + c + q'‖ + ‖c‖ * ‖q'‖) * (K * x1) := by
      rw [norm_mul]
      have hOX : ‖Ot ζ * Xo ζ‖ ≤ K * x1 := by
        rw [norm_mul]
        exact mul_le_mul (bK ζ hζ) (bo ζ hζ) (norm_nonneg _) ((norm_nonneg _).trans (bK ζ hζ))
      have hco : ‖ζ * (a + c + q') - c * q'‖ ≤ R * ‖a + c + q'‖ + ‖c‖ * ‖q'‖ := by
        calc ‖ζ * (a + c + q') - c * q'‖ ≤ ‖ζ * (a + c + q')‖ + ‖c * q'‖ := norm_sub_le _ _
          _ = R * ‖a + c + q'‖ + ‖c‖ * ‖q'‖ := by rw [norm_mul, norm_mul, hζR]
      exact mul_le_mul hco hOX (norm_nonneg _) (by positivity)
    have h3 : ‖ζ * (Dl ζ * Xo ζ)‖ ≤ R * (d1 * x1) := by
      rw [norm_mul, hζR, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ hR.le
      exact mul_le_mul (bd ζ hζ) (bo ζ hζ) (norm_nonneg _) ((norm_nonneg _).trans (bd ζ hζ))
    calc ‖E ζ * X1 ζ + (ζ * (a + c + q') - c * q') * (Ot ζ * Xo ζ) + ζ * (Dl ζ * Xo ζ)‖
        ≤ ‖E ζ * X1 ζ‖ + ‖(ζ * (a + c + q') - c * q') * (Ot ζ * Xo ζ)‖ + ‖ζ * (Dl ζ * Xo ζ)‖ := norm_add₃_le
      _ ≤ _ := by linarith only [h1, h2, h3]
  have hfin := norm_divQ_le hR (by linarith : R / 2 < R) hbd hc hq
  rw [hsub] at hfin
  have hR2 : R - R / 2 = R / 2 := by ring
  rw [hR2] at hfin
  exact hfin

/-! ### The phase factor `X = e^{iθ}` of an odd phase -/

/-- `‖q ^ (1/2)‖ = ρ` when `‖q‖ = ρ²`. -/
lemma norm_cpow_inv_two_of_norm_eq {q : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hq : ‖q‖ = ρ ^ 2) : ‖q ^ (2⁻¹ : ℂ)‖ = ρ := by
  have h := sq_cpow_inv_two q
  have h2 : ‖q ^ (2⁻¹ : ℂ)‖ ^ 2 = ρ ^ 2 := by rw [← norm_pow, h, hq]
  exact (pow_left_inj₀ (norm_nonneg _) hρ two_ne_zero).mp h2

/-- **`Ev(e^{iθ}) - 1 = O(M²)`** for an odd phase `θ`, `‖θ‖ ≤ M ≤ 1` on `ball 0 r`, at every `‖q‖ < r²`.  Class: proved. -/
theorem norm_evenPart_exp_sub_one_le {θ : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hodd : ∀ s ∈ ball (0 : ℂ) r, θ (-s) = -θ s) (hb : ∀ s ∈ ball (0 : ℂ) r, ‖θ s‖ ≤ M) (hM : M ≤ 1) {q : ℂ}
    (hq : q ∈ ball (0 : ℂ) (r ^ 2)) :
    ‖evenPart (fun s => Complex.exp (Complex.I * θ s)) q - 1‖ ≤ M ^ 2 := by
  have hw : q ^ (2⁻¹ : ℂ) ∈ ball (0 : ℂ) r := norm_cpow_inv_two_lt hr.le hq
  set w := q ^ (2⁻¹ : ℂ) with hwdef
  set z : ℂ := Complex.I * θ w with hz
  have hzn : ‖z‖ ≤ M := by rw [hz, norm_mul, Complex.norm_I, one_mul]; exact hb w hw
  have hz1 : ‖z‖ ≤ 1 := hzn.trans hM
  have hneg : Complex.I * θ (-w) = -z := by rw [hodd w hw, hz]; ring
  have e : evenPart (fun s => Complex.exp (Complex.I * θ s)) q - 1 =
      ((Complex.exp z - 1 - z) + (Complex.exp (-z) - 1 - (-z))) / 2 := by
    unfold evenPart evenKernel
    rw [← hwdef]
    beta_reduce
    rw [hneg, ← hz]
    ring
  rw [e, norm_div]
  have h1 := Complex.norm_exp_sub_one_sub_id_le hz1
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := -z) (by rwa [norm_neg])
  rw [norm_neg] at h2
  have h3 : ‖(Complex.exp z - 1 - z) + (Complex.exp (-z) - 1 - (-z))‖ ≤ ‖z‖ ^ 2 + ‖z‖ ^ 2 :=
    (norm_add_le _ _).trans (add_le_add h1 h2)
  have hz2 : ‖z‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzn 2
  have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [hn2]
  linarith only [h3, hz2]

/-- **`Od(e^{iθ}) = O(M)`** on the circle `‖q‖ = ρ²`, `0 < ρ < r`: `‖Od(e^{iθ})(q)‖ ≤ 2M/ρ`.  Class: proved. -/
theorem norm_oddPart_exp_le {θ : ℂ → ℂ} {r M ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hodd : ∀ s ∈ ball (0 : ℂ) r, θ (-s) = -θ s) (hb : ∀ s ∈ ball (0 : ℂ) r, ‖θ s‖ ≤ M) (hM : M ≤ 1) {q : ℂ}
    (hq : ‖q‖ = ρ ^ 2) : ‖oddPart (fun s => Complex.exp (Complex.I * θ s)) q‖ ≤ 2 * M / ρ := by
  set w := q ^ (2⁻¹ : ℂ) with hwdef
  have hwn : ‖w‖ = ρ := norm_cpow_inv_two_of_norm_eq hρ.le hq
  have hw : w ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff, hwn]; exact hρr
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hwn; linarith
  set z : ℂ := Complex.I * θ w with hz
  have hzn : ‖z‖ ≤ M := by rw [hz, norm_mul, Complex.norm_I, one_mul]; exact hb w hw
  have hz1 : ‖z‖ ≤ 1 := hzn.trans hM
  have hneg : Complex.I * θ (-w) = -z := by rw [hodd w hw, hz]; ring
  have e : oddPart (fun s => Complex.exp (Complex.I * θ s)) q =
      ((Complex.exp z - 1) - (Complex.exp (-z) - 1)) / (2 * w) := by
    unfold oddPart
    rw [← hwdef, oddKernel_of_ne _ hw0]
    rw [hneg, ← hz]
    ring
  rw [e, norm_div, norm_mul, hwn]
  have h1 := Complex.norm_exp_sub_one_le hz1
  have h2 := Complex.norm_exp_sub_one_le (x := -z) (by rwa [norm_neg])
  rw [norm_neg] at h2
  have h3 : ‖(Complex.exp z - 1) - (Complex.exp (-z) - 1)‖ ≤ 2 * ‖z‖ + 2 * ‖z‖ := (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [hn2, div_le_div_iff₀ (by positivity) hρ]
  nlinarith only [h3, hzn, hρ]

/-- `X = e^{iθ}` is holomorphic where `θ` is. -/
lemma differentiableOn_exp_I_mul {θ : ℂ → ℂ} {U : Set ℂ} (hd : DifferentiableOn ℂ θ U) :
    DifferentiableOn ℂ (fun s => Complex.exp (Complex.I * θ s)) U :=
  ((differentiableOn_const Complex.I).mul hd).cexp

/-! ### The secant coefficient with the Hermitian refinement -/

/-- **The secant coefficient of `B_even` is `C^up_sub`'s divided difference up to `O(δ + 1/k + ε_ψ + M² + Ψ/c + ‖τ‖)`.**
With the Hermitian comb remainder (`F(-b̄) = conj F(b)`, `Re F = 0` on the edge) the error is quadratic in `M = ‖F‖`
(`M ≍ λ`, so `M² = O(c^{-1})`), not linear as in `csub_secant_close`.  The constant `C` depends on `r` only.  Class: proved. -/
theorem csub_secant_close_herm : ∃ r₀ δ₀ : ℝ, 0 < r₀ ∧ 0 < δ₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ C : ℝ, 0 < C ∧
    ∀ (δ k M εψ Ψ c : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → 1 ≤ k → 0 ≤ M → M ≤ 1 → 0 ≤ εψ → εψ ≤ 1 → 0 < c →
      Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
      (∀ v : ℝ, |v| < 1 / 32 → (F ((v : ℂ) + Complex.I / 2)).re = 0) →
      DifferentiableOn ℂ ψ (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψ a‖ ≤ Ψ) →
      (∀ a ∈ ball (0 : ℂ) r, ‖ψ a - virPsi 0 a‖ ≤ εψ) →
      ∀ a τ : ℂ, ‖a‖ < gammaRad r → ‖τ‖ < gammaRad r →
        ‖divQ (evenPart (fun s => ampB δ k F ψ s a)) ((r / 2) ^ 2) (-(a + ψ a / (c : ℂ))) (-τ) -
            divQ (evenPart (fun s => ampB0 s a)) ((r / 2) ^ 2) (-a) 0‖ ≤
          C * (δ + 1 / k + εψ + M ^ 2 + Ψ / c + ‖τ‖) := by
  obtain ⟨r₁, δ₁, C₁, hr₁, hδ₁, hC₁, hsm⟩ := ampB_smooth_le
  obtain ⟨r₂, δ₂, C₂, hr₂, hδ₂, hC₂, hr₂1, hBC⟩ := ampB_close_ampB0
  obtain ⟨r₃, C₃, hr₃, hC₃, h₃⟩ := ampB0_smooth
  obtain ⟨ρg, hρg, hodd0⟩ := ampB0_oddPartI_zero
  obtain ⟨Rc, hRc, hchart⟩ := exists_virV_chart
  obtain ⟨rs, δs, Cs, hrs, hδs, hCs, hcoarse⟩ := csub_secant_close
  refine ⟨min (min (min r₁ r₂) (min r₃ ρg)) (min (min Rc rs) 1),
    min (min (min δ₁ δ₂) δs) 1, lt_min (lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hρg)) (lt_min (lt_min hRc hrs) one_pos),
    lt_min (lt_min (lt_min hδ₁ hδ₂) hδs) one_pos, fun r hr hrr => ?_⟩
  have hr1 : r ≤ r₁ := hrr.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hr2 : r ≤ r₂ := hrr.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hr3 : r ≤ r₃ := hrr.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hrρ : r ≤ ρg := hrr.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hrRc : r ≤ Rc := hrr.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hrrs : r ≤ rs := hrr.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hr11 : r ≤ 1 := hrr.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- radii
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by rw [hρ]; linarith
  set R : ℝ := ρ ^ 2 with hR
  have hR0 : 0 < R := by positivity
  have hRe : R = r ^ 2 / 4 := by rw [hR, hρ]; ring
  set ρS : ℝ := 3 * r / 4 with hρS
  have hρS0 : 0 < ρS := by positivity
  have hρSr : ρS < r := by rw [hρS]; linarith
  set S : ℝ := ρS ^ 2 with hS
  have hS0 : 0 < S := by positivity
  have hSe : S = 9 * r ^ 2 / 16 := by rw [hS, hρS]; ring
  have hRS : R < S := by rw [hRe, hSe]; nlinarith only [hr]
  have hSr : S < r ^ 2 := by rw [hSe]; nlinarith only [hr]
  set K : ℝ := S * (C₃ / ρS) / (S - R) ^ 2 with hK
  have hK0 : 0 ≤ K := by
    have : 0 < S - R := sub_pos.2 hRS
    positivity
  set CA : ℝ := C₃ + 3 * C₂ with hCA
  have hCA0 : 0 < CA := by positivity
  set C0 : ℝ := Cs / r ^ 4 + 4 * CA / R + 12 * K / ρ + 8 * C₂ / ρ ^ 2 with hC0
  have hC0pos : 0 < C0 := by
    have : 0 < Cs / r ^ 4 := by positivity
    have h2 : 0 ≤ 4 * CA / R := by positivity
    have h3 : 0 ≤ 12 * K / ρ := by positivity
    have h4 : 0 ≤ 8 * C₂ / ρ ^ 2 := by positivity
    linarith
  refine ⟨C0, hC0pos, ?_⟩
  intro δ k M εψ Ψ c F ψ hδ hδδ hk hM0 hM1 hεψ0 hεψ1 hc hΨc hFd hFb hFh hFre hψd hψb hψε a τ ha hτ
  have hδ1 : δ < δ₁ := hδδ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ2 : δ < δ₂ := hδδ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδs' : δ < δs := hδδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ11 : δ < 1 := hδδ.trans_le (min_le_right _ _)
  have hkpos : 0 < k := lt_of_lt_of_le one_pos hk
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
  have hra4 : ra ≤ r / 4 := gammaRad_le_quarter r
  have hra32 : ra ≤ r ^ 2 / 32 := gammaRad_le_sq r
  have har : ‖a‖ < r := ha.trans_le (hra4.trans (by linarith))
  -- (1) the coarse bound for the F = 0 amplitude
  have hcs := hcoarse r hr hrrs δ k 0 εψ Ψ c (fun _ => (0 : ℂ)) ψ hδ hδs' hk le_rfl zero_le_one hεψ0 hεψ1 hc hΨc
    (differentiableOn_const 0) (fun b _ => by simp) hψd hψb hψε a τ ha hτ
  -- the chart and the data of the phase
  have hVchart : ∀ s ∈ ball (0 : ℂ) r, ‖virV s a‖ < 1 / 32 ∧ DifferentiableAt ℂ (fun t => virV t a) s := fun s hs =>
    hchart s a ((mem_ball_zero_iff.mp hs).trans_le hrRc) (har.trans_le hrRc)
  have hV : ∀ s ∈ ball (0 : ℂ) r, ‖virV s a‖ < 1 / 32 := fun s hs => (hVchart s hs).1
  have hVd : DifferentiableOn ℂ (fun s => virV s a) (ball (0 : ℂ) r) := fun s hs =>
    (hVchart s hs).2.differentiableWithinAt
  have hodd := hermitian_odd hFd hFh hFre
  have hθd := differentiableOn_thetaChart hFd hVd hV
  have hθodd : ∀ s ∈ ball (0 : ℂ) r, thetaChart F (-s) a = -thetaChart F s a := fun s hs => thetaChart_neg hodd (hV s hs)
  have hθb : ∀ s ∈ ball (0 : ℂ) r, ‖thetaChart F s a‖ ≤ M := fun s hs => norm_thetaChart_le hFb (hV s hs)
  set θ : ℂ → ℂ := fun s => thetaChart F s a with hθ
  set X : ℂ → ℂ := fun s => Complex.exp (Complex.I * θ s) with hX
  set A : ℂ → ℂ := fun s => ampB δ k (fun _ => (0 : ℂ)) ψ s a with hA
  have hXd : DifferentiableOn ℂ X (ball (0 : ℂ) r) := differentiableOn_exp_I_mul hθd
  have hAd : DifferentiableOn ℂ A (ball (0 : ℂ) r) := by
    intro s hs
    have h := (hsm r hr hr1 δ k 0 Ψ (fun _ => (0 : ℂ)) ψ hδ hδ1 hkpos (differentiableOn_const 0) (fun b _ => by simp)
      hψd hψb s a (mem_ball_zero_iff.mp hs) har).2
    have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB δ k (fun _ => (0 : ℂ)) ψ p.1 p.2) (s, a) :=
      h.differentiableAt (by simp)
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, a)) s := differentiableAt_id.prodMk (differentiableAt_const _)
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => ampB δ k (fun _ => (0 : ℂ)) ψ p.1 p.2)
      (f := fun t : ℂ => (t, a)) s hd hi).differentiableWithinAt
  have h0d : DifferentiableOn ℂ (fun s => ampB0 s a) (ball (0 : ℂ) r) := by
    intro s hs
    have h := (h₃ s a ((mem_ball_zero_iff.mp hs).trans_le hr3) (har.trans_le hr3)).2
    have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB0 p.1 p.2) (s, a) := h.differentiableAt (by simp)
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, a)) s := differentiableAt_id.prodMk (differentiableAt_const _)
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => ampB0 p.1 p.2) (f := fun t : ℂ => (t, a)) s hd hi).differentiableWithinAt
  have h0b : ∀ s ∈ ball (0 : ℂ) r, ‖ampB0 s a‖ ≤ C₃ := fun s hs =>
    (h₃ s a ((mem_ball_zero_iff.mp hs).trans_le hr3) (har.trans_le hr3)).1
  -- Lemma BC for the F = 0 amplitude
  set ε₀ : ℝ := δ + 1 / k + εψ with hε₀
  have hu : 0 ≤ 1 / k := by positivity
  have hε₀0 : 0 ≤ ε₀ := by rw [hε₀]; linarith
  have hε₀3 : ε₀ ≤ 3 := by
    have : 1 / k ≤ 1 := by rw [div_le_one hkpos]; exact hk
    rw [hε₀]; linarith
  have hYb : ∀ s ∈ ball (0 : ℂ) r, ‖A s - ampB0 s a‖ ≤ C₂ * ε₀ := by
    intro s hs
    have := hBC r hr hr2 δ k 0 εψ (fun _ => (0 : ℂ)) ψ hδ hδ2 hk le_rfl zero_le_one hεψ0 hεψ1 (fun b _ => by simp) hψε
      s a (mem_ball_zero_iff.mp hs) har
    simpa [hε₀, hA] using this
  have hAb : ∀ s ∈ ball (0 : ℂ) r, ‖A s‖ ≤ CA := by
    intro s hs
    have h1 := h0b s hs
    have h2 := hYb s hs
    have h3 : ‖A s‖ ≤ ‖ampB0 s a‖ + ‖A s - ampB0 s a‖ := by
      have := norm_add_le (ampB0 s a) (A s - ampB0 s a)
      simpa using this
    nlinarith only [h1, h2, h3, hε₀3, hC₂, hCA]
  -- the pieces of the even-part decomposition
  set O0 : ℂ → ℂ := oddPartI (fun s => ampB0 s a) with hO0
  have hO0d : DifferentiableOn ℂ O0 (ball (0 : ℂ) (r ^ 2)) := differentiableOn_oddPartI hr h0d
  have hO0z : O0 (-a) = 0 := hodd0 a (har.trans_le hrρ)
  have hYd : DifferentiableOn ℂ (fun s => A s - ampB0 s a) (ball (0 : ℂ) r) := hAd.sub h0d
  set E : ℂ → ℂ := evenPart A with hE
  set X1 : ℂ → ℂ := fun q => evenPart X q - 1 with hX1
  set Xo : ℂ → ℂ := oddPart X with hXo
  set Ot : ℂ → ℂ := fun q => Complex.I * divQ O0 S (-a) q with hOt
  set Dl : ℂ → ℂ := oddPart (fun s => A s - ampB0 s a) with hDl
  have hra_R : ra ≤ R / 4 := by rw [hRe]; linarith
  have haS : -a ∈ ball (0 : ℂ) S := by
    rw [mem_ball_zero_iff, norm_neg]
    have : ‖a‖ < R := by linarith
    linarith
  have hsub_S : ball (0 : ℂ) S ⊆ ball (0 : ℂ) (r ^ 2) := ball_subset_ball hSr.le
  have hEd : DifferentiableOn ℂ E (ball (0 : ℂ) S) := (differentiableOn_evenPart hr hAd).mono hsub_S
  have hX1d : DifferentiableOn ℂ X1 (ball (0 : ℂ) S) :=
    ((differentiableOn_evenPart hr hXd).sub_const 1).mono hsub_S
  have hXod : DifferentiableOn ℂ Xo (ball (0 : ℂ) S) := (differentiableOn_oddPart hr hXd).mono hsub_S
  have hOtd : DifferentiableOn ℂ Ot (ball (0 : ℂ) S) :=
    (differentiableOn_divQ_fst hS0 hSr hO0d haS).const_mul Complex.I
  have hDld : DifferentiableOn ℂ Dl (ball (0 : ℂ) S) := (differentiableOn_oddPart hr hYd).mono hsub_S
  have hRr2 : R < r ^ 2 := by rw [hRe]; nlinarith only [hr]
  have hsphr : ∀ ζ ∈ sphere (0 : ℂ) R, ζ ∈ ball (0 : ℂ) (r ^ 2) := fun ζ hζ => by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact hRr2
  have hsphn : ∀ ζ ∈ sphere (0 : ℂ) R, ‖ζ‖ = ρ ^ 2 := fun ζ hζ => mem_sphere_zero_iff_norm.mp hζ
  -- sup bounds on the circle
  have bE : ∀ ζ ∈ sphere (0 : ℂ) R, ‖E ζ‖ ≤ CA := fun ζ hζ => norm_evenPart_le hr hAb (hsphr ζ hζ)
  have b1 : ∀ ζ ∈ sphere (0 : ℂ) R, ‖X1 ζ‖ ≤ M ^ 2 := fun ζ hζ =>
    norm_evenPart_exp_sub_one_le hr hθodd hθb hM1 (hsphr ζ hζ)
  have bo : ∀ ζ ∈ sphere (0 : ℂ) R, ‖Xo ζ‖ ≤ 2 * M / ρ := fun ζ hζ =>
    norm_oddPart_exp_le hρ0 hρr hθodd hθb hM1 (hsphn ζ hζ)
  have hO0S : ∀ ζ ∈ sphere (0 : ℂ) S, ‖O0 ζ‖ ≤ C₃ / ρS := fun ζ hζ =>
    norm_oddPartI_le hρS0 hρSr h0d h0b (by rw [mem_sphere_zero_iff_norm.mp hζ])
  have hc1R : ‖-a‖ ≤ R := by rw [norm_neg]; linarith
  have bK : ∀ ζ ∈ sphere (0 : ℂ) R, ‖Ot ζ‖ ≤ K := by
    intro ζ hζ
    have h := norm_divQ_le hS0 hRS hO0S hc1R (show ‖ζ‖ ≤ R from (mem_sphere_zero_iff_norm.mp hζ).le) 
    simp only [hOt, norm_mul, Complex.norm_I, one_mul]
    exact h
  have bd : ∀ ζ ∈ sphere (0 : ℂ) R, ‖Dl ζ‖ ≤ C₂ * ε₀ / ρ := fun ζ hζ =>
    norm_oddPart_le hρ0 hρr hYd hYb (by rw [hsphn ζ hζ])
  -- the decomposition of the odd part of `A`
  have hdecomp : ∀ ζ ∈ sphere (0 : ℂ) R, oddPart A ζ = (ζ + a) * Ot ζ + Dl ζ := by
    intro ζ hζ
    have hζS : ζ ∈ ball (0 : ℂ) S := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact hRS
    have h1 := oddPart_sub' hr hAd h0d ζ
    have h2 := divQ_eq hS0 hSr hO0d haS hζS
    rw [hO0z, sub_zero] at h2
    have h3 : oddPart (fun s => ampB0 s a) ζ = Complex.I * O0 ζ := (I_mul_oddPartI _ ζ).symm
    simp only [hOt, hDl]
    have h4 : oddPart A ζ = oddPart (fun s => A s - ampB0 s a) ζ + oddPart (fun s => ampB0 s a) ζ := by
      linear_combination (-1 : ℂ) * h1
    rw [h4, h3, h2]
    ring
  have hdiff : ∀ ζ ∈ sphere (0 : ℂ) R, evenPart (fun s => A s * X s) ζ - E ζ =
      E ζ * X1 ζ + ζ * ((ζ + a) * Ot ζ + Dl ζ) * Xo ζ := by
    intro ζ hζ
    rw [evenPart_mul A X ζ, hdecomp ζ hζ]
    simp only [hX1, hXo, hE]
    ring
  -- the factorisation on the ball
  have hBA : ∀ s ∈ ball (0 : ℂ) r, ampB δ k F ψ s a = A s * X s := by
    intro s hs
    rw [ampB_factor δ k ψ hFh hodd (hV s hs)]
    simp only [hA, hX, hθ, exp_I_thetaChart]
  -- reduce to `T`
  set c' : ℂ := -(a + ψ a / (c : ℂ)) with hc'
  set q' : ℂ := -τ with hq'
  have hψc : ‖ψ a / (c : ℂ)‖ ≤ Ψ / c := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact div_le_div_of_nonneg_right (hψb a (mem_ball_zero_iff.mpr har)) hc.le
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
  have hΨcra : Ψ / c ≤ ra := by rw [div_le_iff₀ hc]; linarith
  have hc1 : ‖c'‖ ≤ R / 2 := by
    rw [hc', norm_neg]
    calc ‖a + ψ a / (c : ℂ)‖ ≤ ‖a‖ + ‖ψ a / (c : ℂ)‖ := norm_add_le _ _
      _ ≤ R / 2 := by linarith only [ha, hψc, hΨcra, hra_R]
  have hq1 : ‖q'‖ ≤ R / 2 := by rw [hq', norm_neg]; linarith
  have hcR : ‖c'‖ < R := by linarith
  have hqR : ‖q'‖ < R := by linarith
  have hAXd : DifferentiableOn ℂ (evenPart (fun s => A s * X s)) (ball (0 : ℂ) (r ^ 2)) :=
    differentiableOn_evenPart hr (hAd.mul hXd)
  have hcAX : ContinuousOn (evenPart (fun s => A s * X s)) (sphere (0 : ℂ) R) := hAXd.continuousOn.mono hsphr
  have hcE : ContinuousOn E (sphere (0 : ℂ) R) := (differentiableOn_evenPart hr hAd).continuousOn.mono hsphr
  have hEB : divQ (evenPart (fun s => ampB δ k F ψ s a)) R c' q' = divQ (evenPart (fun s => A s * X s)) R c' q' :=
    divQ_congr_sphere hR0.le (fun ζ hζ => evenPart_congr_ball hr hBA (hsphr ζ hζ)) c' q'
  have hsubAX := divQ_sub hR0 hcAX hcE hcR hqR
  have hT : divQ (fun z => evenPart (fun s => A s * X s) z - E z) R c' q' =
      divQ (fun q => E q * X1 q + q * ((q + a) * Ot q + Dl q) * Xo q) R c' q' :=
    divQ_congr_sphere hR0.le hdiff c' q'
  have hP := divQ_perturb_bound hR0 hRS hEd hX1d hXod hOtd hDld bE b1 bo bK bd a c' q' hc1 hq1
  -- numerics
  set u : ℝ := Ψ / c + ‖τ‖ with hu_def
  have hu0 : 0 ≤ u := by
    have : 0 ≤ Ψ / c := by positivity
    have := norm_nonneg τ
    rw [hu_def]; linarith
  have hnode : ‖a + c' + q'‖ ≤ u := by
    have e : a + c' + q' = -(ψ a / (c : ℂ)) - τ := by rw [hc', hq']; ring
    rw [e]
    calc ‖-(ψ a / (c : ℂ)) - τ‖ ≤ ‖-(ψ a / (c : ℂ))‖ + ‖τ‖ := norm_sub_le _ _
      _ ≤ u := by rw [norm_neg]; linarith
  have hqu : ‖q'‖ ≤ u := by
    rw [hq', norm_neg, hu_def]
    have : 0 ≤ Ψ / c := by positivity
    linarith
  have hnodes : R * ‖a + c' + q'‖ + ‖c'‖ * ‖q'‖ ≤ (3 * R / 2) * u := by
    have h1 : R * ‖a + c' + q'‖ ≤ R * u := mul_le_mul_of_nonneg_left hnode hR0.le
    have h2 : ‖c'‖ * ‖q'‖ ≤ (R / 2) * u := mul_le_mul hc1 hqu (norm_nonneg _) (by positivity)
    linarith only [h1, h2]
  have hx1 : 2 * M / ρ ≤ 2 / ρ := by
    apply div_le_div_of_nonneg_right _ hρ0.le
    linarith
  have hx10 : 0 ≤ 2 * M / ρ := by positivity
  have hKx : K * (2 * M / ρ) ≤ K * (2 / ρ) := mul_le_mul_of_nonneg_left hx1 hK0
  have hbr : CA * M ^ 2 + (R * ‖a + c' + q'‖ + ‖c'‖ * ‖q'‖) * (K * (2 * M / ρ)) +
      R * (C₂ * ε₀ / ρ * (2 * M / ρ)) ≤
      CA * M ^ 2 + (3 * R / 2) * u * (K * (2 / ρ)) + R * (C₂ * ε₀ / ρ * (2 / ρ)) := by
    have h1 : (R * ‖a + c' + q'‖ + ‖c'‖ * ‖q'‖) * (K * (2 * M / ρ)) ≤ (3 * R / 2) * u * (K * (2 / ρ)) :=
      mul_le_mul hnodes hKx (by positivity) (by positivity)
    have h2 : C₂ * ε₀ / ρ * (2 * M / ρ) ≤ C₂ * ε₀ / ρ * (2 / ρ) :=
      mul_le_mul_of_nonneg_left hx1 (by positivity)
    have h3 : R * (C₂ * ε₀ / ρ * (2 * M / ρ)) ≤ R * (C₂ * ε₀ / ρ * (2 / ρ)) := mul_le_mul_of_nonneg_left h2 hR0.le
    linarith only [h1, h3]
  have hPfin : ‖divQ (fun q => E q * X1 q + q * ((q + a) * Ot q + Dl q) * Xo q) R c' q'‖ ≤
      (4 * CA / R) * M ^ 2 + (12 * K / ρ) * u + (8 * C₂ / ρ ^ 2) * ε₀ := by
    refine hP.trans ?_
    have e : R * (CA * M ^ 2 + (R * ‖a + c' + q'‖ + ‖c'‖ * ‖q'‖) * (K * (2 * M / ρ)) +
        R * (C₂ * ε₀ / ρ * (2 * M / ρ))) / (R / 2) ^ 2 =
        (4 / R) * (CA * M ^ 2 + (R * ‖a + c' + q'‖ + ‖c'‖ * ‖q'‖) * (K * (2 * M / ρ)) +
        R * (C₂ * ε₀ / ρ * (2 * M / ρ))) := by
      field_simp
      ring
    rw [e]
    calc (4 / R) * (CA * M ^ 2 + (R * ‖a + c' + q'‖ + ‖c'‖ * ‖q'‖) * (K * (2 * M / ρ)) +
        R * (C₂ * ε₀ / ρ * (2 * M / ρ))) ≤
        (4 / R) * (CA * M ^ 2 + (3 * R / 2) * u * (K * (2 / ρ)) + R * (C₂ * ε₀ / ρ * (2 / ρ))) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = (4 * CA / R) * M ^ 2 + (12 * K / ρ) * u + (8 * C₂ / ρ ^ 2) * ε₀ := by field_simp; ring
  -- assemble
  have hfin : ‖divQ (evenPart (fun s => ampB δ k F ψ s a)) R c' q' - divQ (evenPart (fun s => ampB0 s a)) R (-a) 0‖ ≤
      C0 * (δ + 1 / k + εψ + M ^ 2 + Ψ / c + ‖τ‖) := by
    have hsplit : divQ (evenPart (fun s => ampB δ k F ψ s a)) R c' q' - divQ (evenPart (fun s => ampB0 s a)) R (-a) 0 =
        (divQ (evenPart (fun s => ampB δ k F ψ s a)) R c' q' - divQ E R c' q') +
        (divQ E R c' q' - divQ (evenPart (fun s => ampB0 s a)) R (-a) 0) := by ring
    have hd1 : divQ (evenPart (fun s => ampB δ k F ψ s a)) R c' q' - divQ E R c' q' =
        divQ (fun q => E q * X1 q + q * ((q + a) * Ot q + Dl q) * Xo q) R c' q' := by
      rw [hEB, ← hsubAX, hT]
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [hd1]
    have hcs' : ‖divQ E R c' q' - divQ (evenPart (fun s => ampB0 s a)) R (-a) 0‖ ≤
        (Cs / r ^ 4) * (δ + 1 / k + 0 + εψ + Ψ / c + ‖τ‖) := hcs
    have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
    have hΨc0 : 0 ≤ Ψ / c := by positivity
    have ht := norm_nonneg τ
    have hn1 : 0 ≤ Cs / r ^ 4 := by positivity
    have hn2 : 0 ≤ 4 * CA / R := by positivity
    have hn3 : 0 ≤ 12 * K / ρ := by positivity
    have hn4 : 0 ≤ 8 * C₂ / ρ ^ 2 := by positivity
    have hεp : 0 ≤ εψ := hεψ0
    have hδp := hδ.le
    have ehe : ε₀ = δ + 1 / k + εψ := hε₀
    have hH : (Cs / r ^ 4) * (δ + 1 / k + 0 + εψ + Ψ / c + ‖τ‖) +
        ((4 * CA / R) * M ^ 2 + (12 * K / ρ) * u + (8 * C₂ / ρ ^ 2) * ε₀) ≤
        C0 * (δ + 1 / k + εψ + M ^ 2 + Ψ / c + ‖τ‖) := by
      rw [hC0, hu_def, ehe]
      nlinarith only [mul_nonneg hn1 hM2, mul_nonneg hn2 hΨc0, mul_nonneg hn2 ht, mul_nonneg hn2 hu,
        mul_nonneg hn2 hεp, mul_nonneg hn2 hδp, mul_nonneg hn3 hM2, mul_nonneg hn3 hu, mul_nonneg hn3 hεp,
        mul_nonneg hn3 hδp, mul_nonneg hn4 hM2, mul_nonneg hn4 hΨc0, mul_nonneg hn4 ht,
        mul_nonneg hn4 hu, mul_nonneg hn4 hεp, mul_nonneg hn4 hδp, mul_nonneg hn1 hΨc0, mul_nonneg hn1 ht,
        mul_nonneg hn1 hu, mul_nonneg hn1 hεp, mul_nonneg hn1 hδp, mul_nonneg hn2 hM2, mul_nonneg hn3 hΨc0,
        mul_nonneg hn3 ht]
    linarith only [hcs', hPfin, hH]
  exact hfin

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.evenPart_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evenPart_mul

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.divQ_zero_of_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms divQ_zero_of_factor

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.divQ_perturb_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms divQ_perturb_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.norm_evenPart_exp_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_evenPart_exp_sub_one_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.norm_oddPart_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_oddPart_exp_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.csub_secant_close_herm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms csub_secant_close_herm

end FormalResearch.ModularBootstrap.FiveTerm
