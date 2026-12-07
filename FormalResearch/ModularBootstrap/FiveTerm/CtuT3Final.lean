module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuT3Tchart
public import FormalResearch.ModularBootstrap.FiveTerm.CtuT3Numerics
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-!
# `ctu:tip-kernel` (3): the `t`-chart finite part with error `O(c̃^{-4/3} log c̃)` (piece 6d)

`t_chart_finite_part`: for `Ψ, 𝒜` holomorphic on `|τ| ≤ τ_0`, `‖Ψ‖ ≤ M_Ψ`, `‖𝒜‖ ≤ 1`, `λ = lam c̃`, `T = τ_0/(2λ)`,
`s₁ c̃^{2/3} ≤ S ≤ T` and `σ(t)` an inverse of `σ ↦ σ + s_0(σ)` on `[-T, S]`,
`∫_{-T+s_0(-T)}^{S+s_0(S)} μ(t) A(σ(t)) dt = A_0 𝓕_as(S) + A_1 𝓖_as(S) + ∫_0^S μ̄ r dσ + O(c̃^{-4/3} log c̃)`,
the constant depending on `(τ_0, M_Ψ, s₁)` only.  It is `CtuT3Tchart.tchart_explicit` with the bracket bounded by
`CtuT3Numerics.bracket_bound` at the scalings `λ = k_tip^{-2/3} u²`, `u = c̃^{-1/3}`.  Class: proved.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuT3Final

open UpperA5WindowAiry FormalResearch.Special UpperDesign CtuT3Scaling CtuT3Cauchy CtuT3Tchart CtuT3Numerics
  FormalResearch.ModularBootstrap

/-- `A ≤ X/u²` when `A/X ≤ t₁` and `u t₁ ≤ 1`, `u ≤ 1`. -/
lemma aux_ge {A X u t₁ : ℝ} (hX : 0 < X) (hu : 0 < u) (hu1 : u ≤ 1) (hut : u * t₁ ≤ 1)
    (hA : A / X ≤ t₁) : A ≤ X / u ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ hX] at hA
  have h1 : A * u ^ 2 ≤ t₁ * X * u ^ 2 := mul_le_mul_of_nonneg_right hA (by positivity)
  have h2 : t₁ * X * u ^ 2 = X * (u * t₁) * u := by ring
  have h3 : X * (u * t₁) * u ≤ X * 1 * 1 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hut hX.le) hu1 hu.le (by positivity)
  nlinarith only [h1, h2, h3]

lemma inv_pow3 (y : ℝ) (hy : 0 < y) : (y ^ 2 * y)⁻¹ = (y⁻¹) ^ 3 := by field_simp

lemma inv_pow4 (y : ℝ) (hy : 0 < y) : ((y ^ 2) ^ 2)⁻¹ = (y⁻¹) ^ 4 := by field_simp

lemma inv_pow2 (y : ℝ) (hy : 0 < y) : 1 / (y ^ 2) = (y⁻¹) ^ 2 := by field_simp

/-- **`ctu:tip-kernel` (3)**, the finite part in the `t`-chart. -/
theorem t_chart_finite_part (τ₀ MΨ s₁ : ℝ) (hτ : 0 < τ₀) (hM : 0 ≤ MΨ) (hs₁ : 0 < s₁) :
    ∃ K c₁ : ℝ, 0 ≤ K ∧ 1 ≤ c₁ ∧ ∀ {c S T : ℝ} {Ψ 𝒜 : ℂ → ℂ} {ω : ℝ → ℝ},
      c₁ ≤ c → T = τ₀ / (2 * lam c) → s₁ * c ^ (2 / 3 : ℝ) ≤ S → S ≤ T →
      DifferentiableOn ℂ Ψ (closedBall 0 τ₀) → (∀ z ∈ closedBall 0 τ₀, ‖Ψ z‖ ≤ MΨ) →
      DifferentiableOn ℂ 𝒜 (closedBall 0 τ₀) → (∀ z ∈ closedBall 0 τ₀, ‖𝒜 z‖ ≤ 1) →
      (∀ σ ∈ Icc (-T) S, ω (σ + s0 Ψ (lam c) c σ) = σ) →
      |(∫ t in (-T + s0 Ψ (lam c) c (-T))..(S + s0 Ψ (lam c) c S),
            kappaComb * airyWindowKernel (kappaComb * t) * (𝒜 ((lam c * ω t : ℝ) : ℂ)).re) -
          ((𝒜 0).re * Fas S + lam c * (deriv 𝒜 0).re * Gas S +
            ∫ σ in (0 : ℝ)..S, muBar σ * ((𝒜 ((lam c * σ : ℝ) : ℂ)).re - (𝒜 0).re -
              lam c * (deriv 𝒜 0).re * σ))| ≤
        K * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  obtain ⟨K, hK0, hK⟩ := tchart_explicit
  have hκ : 0 < kappaComb := FiveTerm.kappaComb_pos
  have hkT : 0 < kTip := kTip_pos
  set κ := kappaComb with hκdef
  set k0 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk0def
  have hk0 : 0 < k0 := Real.rpow_pos_of_pos hkT _
  set Λ : ℝ := κ * τ₀ / (2 * k0) with hΛdef
  have hΛ : 0 < Λ := by positivity
  set β : ℝ := 16 * k0 ^ 2 / (κ ^ 2 * τ₀ ^ 2) with hβdef
  set γ : ℝ := κ * MΨ / k0 with hγdef
  set δ : ℝ := 2 * MΨ / τ₀ with hδdef
  set η : ℝ := 2 * k0 / (κ * τ₀) with hηdef
  have hs1κ : 0 < κ * s₁ := by positivity
  set σ₁ : ℝ := √(κ * s₁) with hσ₁def
  have hσ₁ : 0 < σ₁ := Real.sqrt_pos.mpr hs1κ
  set σ₂ : ℝ := √Λ with hσ₂def
  have hσ₂ : 0 ≤ σ₂ := Real.sqrt_nonneg _
  set lΛ : ℝ := Real.log Λ with hlΛdef
  have hβ : 0 ≤ β := by positivity
  have hγ : 0 ≤ γ := by positivity
  have hδ : 0 ≤ δ := by positivity
  have hη : 0 ≤ η := by positivity
  set Cb : ℝ := β * (3 + |lΛ| + γ * σ₂) + (1 / σ₁ ^ 4 + γ / σ₁ ^ 3 + 1 / Λ ^ 2) +
    η * (1 / σ₁ ^ 2 + γ / σ₁ + δ + δ * σ₂ + 1 / Λ ^ 2) with hCbdef
  have hCb : 0 ≤ Cb := by positivity
  set t₁ : ℝ := 3 + 4 * γ + 2 * δ + 11 / Λ + 12 / (κ * s₁) with ht₁def
  have h11 : 0 ≤ 11 / Λ := by positivity
  have h12 : 0 ≤ 12 / (κ * s₁) := by positivity
  have ht₁ : 3 ≤ t₁ := by linarith only [hγ, hδ, h11, h12]
  refine ⟨2 * K * Cb, t₁ ^ 3, by positivity, ?_, ?_⟩
  · nlinarith only [ht₁, mul_nonneg (by linarith only [ht₁] : (0 : ℝ) ≤ t₁) (by linarith only [ht₁] : (0 : ℝ) ≤ t₁)]
  intro c S T Ψ 𝒜 ω hc hT hS hST hΨd hΨb h𝒜d h𝒜b hω
  have ht₁3 : 27 ≤ t₁ ^ 3 := by nlinarith only [ht₁, mul_nonneg (by linarith only [ht₁] : (0 : ℝ) ≤ t₁ - 3) (by linarith only [ht₁] : (0 : ℝ) ≤ t₁)]
  have hc0 : 0 < c := by linarith only [hc, ht₁3]
  set u : ℝ := c ^ (-(1 / 3) : ℝ) with hudef
  have hu0 : 0 < u := Real.rpow_pos_of_pos hc0 _
  have hu3 : u ^ 3 = c⁻¹ := by
    rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]; norm_num
  have hu2 : c ^ (-(2 / 3) : ℝ) = u ^ 2 := by
    rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hu4 : c ^ (-(4 / 3) : ℝ) = u ^ 4 := by
    rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hcu : c * u ^ 3 = 1 := by rw [hu3]; field_simp
  have hc' : c = (u ^ 3)⁻¹ := by rw [hu3, inv_inv]
  have hcpow : c ^ (2 / 3 : ℝ) = 1 / u ^ 2 := by
    rw [← hu2, Real.rpow_neg hc0.le, one_div, inv_inv]
  have hlam : lam c = k0 * u ^ 2 := by rw [UpperE1.lam_eq hc0, hu2]
  have hlam0 : 0 < lam c := by rw [hlam]; positivity
  have hlamc : lam c * c = k0 / u := by
    rw [hlam, eq_div_iff hu0.ne']; linear_combination k0 * hcu
  have hut : u * t₁ ≤ 1 := by
    have h : (u * t₁) ^ 3 ≤ 1 := by
      have : (u * t₁) ^ 3 = t₁ ^ 3 * c⁻¹ := by rw [mul_pow, hu3]; ring
      rw [this, ← div_eq_mul_inv, div_le_one hc0]; exact hc
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).mp h
  have hu1 : u ≤ 1 := by nlinarith only [hut, ht₁, hu0]
  -- the small parameters
  have hε0' : κ * MΨ / (lam c * c) = γ * u := by
    rw [hlamc, hγdef]; field_simp
  have hε1' : 2 * MΨ / (τ₀ * c) = δ * u ^ 3 := by
    rw [hc', hδdef]; field_simp
  have hκT : κ * T = Λ / u ^ 2 := by
    rw [hT, hlam, hΛdef]; field_simp
  have hγt : γ ≤ t₁ / 4 := by linarith only [ht₁def, hδ, h11, h12]
  have hδt : δ ≤ t₁ / 2 := by linarith only [ht₁def, hγ, h11, h12]
  have hε0 : κ * MΨ / (lam c * c) ≤ 1 / 4 := by
    rw [hε0']
    nlinarith only [mul_le_mul_of_nonneg_right hγt hu0.le, hut]
  have hε1 : 2 * MΨ / (τ₀ * c) ≤ 1 / 2 := by
    rw [hε1']
    have hu3u : u ^ 3 ≤ u := by nlinarith only [hu0, hu1, mul_nonneg hu0.le hu0.le]
    nlinarith only [mul_le_mul_of_nonneg_right hδt hu0.le, hut, mul_le_mul_of_nonneg_left hu3u hδ]
  have hTκ : 11 ≤ κ * T := by
    rw [hκT]
    refine le_trans ?_ (aux_ge (A := 11) hΛ hu0 hu1 hut ?_)
    · exact le_rfl
    · linarith only [ht₁def, hγ, hδ, h12]
  -- the chart parameter `S`
  have hSge : κ * s₁ / u ^ 2 ≤ κ * S := by
    have h := mul_le_mul_of_nonneg_left hS hκ.le
    rw [hcpow] at h
    calc κ * s₁ / u ^ 2 = κ * (s₁ * (1 / u ^ 2)) := by ring
      _ ≤ κ * S := h
  have hSκ : 12 ≤ κ * S := by
    refine le_trans ?_ hSge
    refine aux_ge (A := 12) hs1κ hu0 hu1 hut ?_
    linarith only [ht₁def, hγ, hδ, h11]
  have hY0 : 0 < κ * S := by linarith only [hSκ]
  have hYT : κ * S ≤ Λ / u ^ 2 := by rw [← hκT]; exact mul_le_mul_of_nonneg_left hST hκ.le
  have hUu : 0 < u ^ 2 := by positivity
  set s : ℝ := √(κ * S) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr hY0
  have hsq : s ^ 2 = κ * S := Real.sq_sqrt hY0.le
  have hsσ : s * u ≤ σ₂ := by
    have h : s * u = √(κ * S * u ^ 2) := by
      rw [Real.sqrt_mul hY0.le, Real.sqrt_sq hu0.le]
    rw [h]
    apply Real.sqrt_le_sqrt
    have := mul_le_mul_of_nonneg_right hYT hUu.le
    rwa [div_mul_cancel₀ _ hUu.ne'] at this
  have hsσ₁ : σ₁ ≤ s * u := by
    have h : s * u = √(κ * S * u ^ 2) := by
      rw [Real.sqrt_mul hY0.le, Real.sqrt_sq hu0.le]
    rw [h]
    apply Real.sqrt_le_sqrt
    have := mul_le_mul_of_nonneg_right hSge hUu.le
    rwa [div_mul_cancel₀ _ hUu.ne'] at this
  have hq : (√(κ * S))⁻¹ ≤ u / σ₁ := by
    rw [← hsdef, inv_eq_one_div, div_le_div_iff₀ hs0 hσ₁]; linarith only [hsσ₁]
  have hq0 : 0 ≤ (√(κ * S))⁻¹ := by positivity
  have hρ : 0 ≤ u / σ₁ := by positivity
  obtain ⟨e1, e2, -⟩ := kappa_rpow (κ * S) hY0
  have hr12 : (κ * S) ^ (-(1 / 2) : ℝ) ≤ u / σ₁ := by rw [e1]; exact hq
  have hr32 : (κ * S) ^ (-(3 / 2) : ℝ) ≤ u ^ 3 / σ₁ ^ 3 := by
    rw [e2, ← div_pow]
    have : (κ * S * √(κ * S))⁻¹ = ((√(κ * S))⁻¹) ^ 3 := by
      have h := inv_pow3 s hs0
      rw [hsq] at h; exact h
    rw [this]; exact pow_le_pow_left₀ hq0 hq 3
  have hr2 : (κ * S) ^ (-(2) : ℝ) ≤ u ^ 4 / σ₁ ^ 4 := by
    rw [← div_pow, Real.rpow_neg hY0.le, Real.rpow_two]
    have : ((κ * S) ^ 2)⁻¹ = ((√(κ * S))⁻¹) ^ 4 := by
      have h := inv_pow4 s hs0
      rw [hsq] at h; exact h
    rw [this]; exact pow_le_pow_left₀ hq0 hq 4
  have hib : 1 / (κ * S) ≤ u ^ 2 / σ₁ ^ 2 := by
    rw [← div_pow]
    have : 1 / (κ * S) = ((√(κ * S))⁻¹) ^ 2 := by
      have h := inv_pow2 s hs0
      rw [hsq] at h; exact h
    rw [this]; exact pow_le_pow_left₀ hq0 hq 2
  have hlogc : 1 ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc0]
    have := Real.exp_one_lt_d9
    linarith only [this, hc, ht₁3]
  have hlb : Real.log (κ * S) ≤ lΛ + 2 * Real.log c := by
    have h1 : Real.log (κ * S) ≤ Real.log (κ * T) := Real.log_le_log hY0 (mul_le_mul_of_nonneg_left hST hκ.le)
    have hT' : κ * T = Λ * c ^ (2 / 3 : ℝ) := by rw [hκT, hcpow]; field_simp
    have h2 : Real.log (κ * T) = lΛ + (2 / 3) * Real.log c := by
      rw [hT', Real.log_mul hΛ.ne' (Real.rpow_pos_of_pos hc0 _).ne', Real.log_rpow hc0]
    linarith only [h1, h2, hlogc]
  -- the Cauchy bounds on the amplitude
  have hA0 : |(𝒜 0).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (h𝒜b 0 (by simp [hτ.le]))
  have hA1' : |(deriv 𝒜 0).re| ≤ 2 * 1 / τ₀ := by
    have := (cauchy_jet hτ h𝒜d h𝒜b).2.2.1 0 (by simp; positivity)
    simpa using this
  have ha1 : |lam c / κ * (deriv 𝒜 0).re| ≤ η * u ^ 2 := by
    rw [abs_mul, abs_of_pos (div_pos hlam0 hκ), hlam, hηdef]
    calc k0 * u ^ 2 / κ * |(deriv 𝒜 0).re| ≤ k0 * u ^ 2 / κ * (2 * 1 / τ₀) :=
          mul_le_mul_of_nonneg_left hA1' (by positivity)
      _ = 2 * k0 / (κ * τ₀) * u ^ 2 := by field_simp
  have hB : 16 * (lam c / κ) ^ 2 / τ₀ ^ 2 ≤ β * u ^ 4 := by
    rw [hlam, hβdef]; apply le_of_eq; field_simp
  have hε0le : κ * MΨ / (lam c * c) ≤ γ * u := hε0'.le
  have hε1le : 2 * MΨ / (τ₀ * c) ≤ δ * u ^ 3 := hε1'.le
  have hA2 : 1 / (-(κ * T)) ^ 2 ≤ u ^ 4 / Λ ^ 2 := by
    apply le_of_eq
    rw [hκT, neg_sq]; field_simp
  have key := bracket_bound hβ hγ hδ hη hσ₁ hσ₂ hΛ hu0 hu1 (by linarith only [hlogc] : (0 : ℝ) ≤ Real.log c)
    (by positivity : (0 : ℝ) ≤ 16 * (lam c / κ) ^ 2 / τ₀ ^ 2) hB
    (by positivity : (0 : ℝ) ≤ κ * MΨ / (lam c * c)) hε0le
    (by positivity : (0 : ℝ) ≤ 2 * MΨ / (τ₀ * c)) hε1le hA0 ha1 hs0.le hsσ hlb
    (by positivity : (0 : ℝ) ≤ 1 / (-(κ * T)) ^ 2) hA2
    (by positivity : (0 : ℝ) ≤ (κ * S) ^ (-(2) : ℝ)) hr2
    (by positivity : (0 : ℝ) ≤ (κ * S) ^ (-(3 / 2) : ℝ)) hr32
    (by positivity : (0 : ℝ) ≤ (κ * S) ^ (-(1 / 2) : ℝ)) hr12
    (by positivity : (0 : ℝ) ≤ 1 / (κ * S)) hib
  have h1 := @hK τ₀ MΨ (lam c) c S T Ψ 𝒜 ω hτ hM hlam0 hc0 hT hTκ hSκ hST hε0 hε1 hΨd hΨb h𝒜d h𝒜b hω
  calc _ ≤ K * (16 * (lam c / κ) ^ 2 / τ₀ ^ 2 * (1 + Real.log (κ * S) + κ * MΨ / (lam c * c) * √(κ * S)) +
          |(𝒜 0).re| * ((κ * S) ^ (-(2) : ℝ) + κ * MΨ / (lam c * c) * (κ * S) ^ (-(3 / 2) : ℝ) +
            1 / (-(κ * T)) ^ 2) +
          |lam c / κ * (deriv 𝒜 0).re| * (1 / (κ * S) + κ * MΨ / (lam c * c) * (κ * S) ^ (-(1 / 2) : ℝ) +
            2 * MΨ / (τ₀ * c) * (1 + √(κ * S)) + 1 / (-(κ * T)) ^ 2)) := h1
    _ ≤ K * (Cb * (u ^ 4 * (1 + Real.log c))) := mul_le_mul_of_nonneg_left key hK0
    _ ≤ K * (Cb * (u ^ 4 * (2 * Real.log c))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith only [hlogc]) (by positivity)) hCb) hK0
    _ = 2 * K * Cb * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by rw [hu4]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuT3Final.t_chart_finite_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t_chart_finite_part

end FormalResearch.ModularBootstrap.FiveTerm.CtuT3Final
