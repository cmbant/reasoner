module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Cpre
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpEtildeClause
public import FormalResearch.ModularBootstrap.FiveTerm.UpperGamma

/-!
# Small asymptotic facts for the `E4` assembly

`etaDelta δ → 0`, `κ_comb/λ = c^{2/3} β_tip`, the bounds `δ ≤ 3 K_δ c^{-2/3}`, `λ ≤ k_tip^{-2/3} c^{-2/3}`, and the identification of the Airy
argument `v = κ_comb σ̂(x)` of `E4` with `-(c^{2/3} â)/2^{2/3}` of the Laplace-Airy decomposition.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Comb

noncomputable section

/-- `η_δ → 0` as `δ → 0`. -/
lemma tendsto_etaDelta_zero : Tendsto etaDelta (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt etaDelta 0 := by
    unfold etaDelta
    refine ContinuousAt.div_const (Real.continuous_arcsin.continuousAt.comp ?_) _
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h0 : etaDelta 0 = 0 := by simp [etaDelta]
  simpa [h0] using h.tendsto

/-- `η_{δ(c)} < η` for large `c`. -/
lemma eventually_etaDelta_lt (P : CutoffParams) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ c : ℝ in atTop, etaDelta (delta P c) < η :=
  (tendsto_etaDelta_zero.comp (tendsto_delta_zero P)).eventually (Iio_mem_nhds hη)

/-- `κ_comb / λ(c) = c^{2/3} β_tip`. -/
lemma kappa_div_lam {c : ℝ} (hc : 0 < c) : kappaComb / lam c = c ^ (2 / 3 : ℝ) * betaTip := by
  have hk : 0 < kTip := kTip_pos
  have h1 : lam c = (kTip * c) ^ (-(2 / 3) : ℝ) := rfl
  rw [h1, Real.rpow_neg (by positivity), div_inv_eq_mul, betaTip_eq_rpow, kappaComb,
    ← Real.mul_rpow (by positivity) (by positivity), mul_comm (c ^ (2 / 3 : ℝ)),
    ← Real.mul_rpow (by positivity) hc.le]
  congr 1
  ring

/-- `λ(c) = k_tip^{-2/3} c^{-2/3}`. -/
lemma lam_eq_rpow {c : ℝ} (hc : 0 < c) : lam c = kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) := by
  have hk : 0 < kTip := kTip_pos
  show (kTip * c) ^ (-(2 / 3) : ℝ) = _
  exact Real.mul_rpow hk.le hc.le

/-- `δ ≤ 3 K_δ c^{-2/3}` for `c ≥ 1`. -/
lemma delta_le_rpow (P : CutoffParams) {c : ℝ} (hc : 1 ≤ c) : delta P c ≤ 3 * P.Kδ * c ^ (-(2 / 3) : ℝ) := by
  have hc0 : 0 < c := by linarith
  have h := Real.log_le_rpow_div hc0.le (by norm_num : (0 : ℝ) < 1 / 3)
  have e : c ^ (-1 : ℝ) * c ^ (1 / 3 : ℝ) = c ^ (-(2 / 3) : ℝ) := by
    rw [← Real.rpow_add hc0]; norm_num
  unfold delta
  have hK := P.Kδ_pos
  calc P.Kδ * c ^ (-1 : ℝ) * Real.log c ≤ P.Kδ * c ^ (-1 : ℝ) * (c ^ (1 / 3 : ℝ) / (1 / 3)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 3 * P.Kδ * (c ^ (-1 : ℝ) * c ^ (1 / 3 : ℝ)) := by ring
    _ = 3 * P.Kδ * c ^ (-(2 / 3) : ℝ) := by rw [e]

/-- **General-weight Airy argument** (`ctu:upper-transfer`, `cts:regI-vdC`). -/
lemma vhatOf_eq (D : OuterTipDatum) {P0 : CutoffParams} {c x a ψ : ℝ} (hc : 0 < c)
    (hlink : a = -((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) * langerTau x)
    (hψ : ψ = -((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) * UpperE0.psiDeltaOf D (delta P0 c) (-a / ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip))) :
    kappaComb * UpperE1.sigmaHatOf D P0 c x = -(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / (2 : ℝ) ^ (2 / 3 : ℝ) := by
  have hβ := betaTip_pos
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  set K : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip with hK
  have hK0 : 0 < K := by positivity
  have hτ : langerTau x = -a / K := by rw [hlink]; field_simp
  have hlam : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hκ : kappaComb * UpperE1.sigmaHatOf D P0 c x = kappaComb / lam c * UpperE1.tauHatOf D P0 c x := by
    unfold UpperE1.sigmaHatOf; ring
  rw [hκ, kappa_div_lam hc]
  unfold UpperE1.tauHatOf
  rw [hτ, hψ]
  field_simp
  rw [hK]
  ring

/-- **The Airy argument.**  If `a = -K τ(x)` (the tip link) and `ψ = -K Ψ_δ(-a/K)` (the phase of `E0 (ii)`), `K = 2^{2/3} β_tip`, then
`κ_comb σ̂(x) = -(c^{2/3} (a + ψ/c))/2^{2/3}`.  Class: proved. -/
lemma vhat_eq {P0 : CutoffParams} {c x a ψ : ℝ} (hc : 0 < c)
    (hlink : a = -((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) * langerTau x)
    (hψ : ψ = -((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) * psiDelta (delta P0 c) (-a / ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip))) :
    kappaComb * sigmaHat P0 c x = -(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / (2 : ℝ) ^ (2 / 3 : ℝ) := by
  have hβ := betaTip_pos
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  set K : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip with hK
  have hK0 : 0 < K := by positivity
  have hτ : langerTau x = -a / K := by rw [hlink]; field_simp
  have hlam : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hκ : kappaComb * sigmaHat P0 c x = kappaComb / lam c * tauHat P0 c x := by
    unfold sigmaHat; ring
  rw [hκ, kappa_div_lam hc]
  unfold tauHat
  rw [hτ, hψ]
  field_simp
  rw [hK]
  ring

/-- The large-`c` thresholds of the `E4` assembly, all at once.  Class: proved. -/
lemma e4_thresholds (P0 : CutoffParams) {Ccp Ψ s₁ rS δall η₅ Cτ : ℝ} (hs₁ : 0 < s₁) (hrS : 0 < rS)
    (hδall : 0 < δall) (hη₅ : 0 < η₅) (hCτ : 0 ≤ Cτ) :
    ∀ᶠ c : ℝ in atTop, Real.exp 1 ≤ c ∧ delta P0 c < δall ∧ etaDelta (delta P0 c) < η₅ ∧ Ψ ≤ c * (s₁ ^ 2 / 4) ∧
      Ψ ≤ c * gammaRad rS ∧ Ccp * lam c ≤ 1 ∧ c ^ (1 / 3 : ℝ) * (Cτ * delta P0 c) < 1 ∧
      (Cτ * delta P0 c) ^ 2 ≤ rS ^ 2 / 8 := by
  have hd := tendsto_delta_zero P0
  have hg : 0 < gammaRad rS := gammaRad_pos hrS
  have e1 : ∀ᶠ c : ℝ in atTop, Real.exp 1 ≤ c := eventually_ge_atTop _
  have e2 : ∀ᶠ c : ℝ in atTop, delta P0 c < δall := hd.eventually (Iio_mem_nhds hδall)
  have e3 := eventually_etaDelta_lt P0 hη₅
  have e4 : ∀ᶠ c : ℝ in atTop, Ψ ≤ c * (s₁ ^ 2 / 4) := by
    filter_upwards [eventually_ge_atTop (Ψ / (s₁ ^ 2 / 4))] with c hc
    rwa [div_le_iff₀ (by positivity)] at hc
  have e5 : ∀ᶠ c : ℝ in atTop, Ψ ≤ c * gammaRad rS := by
    filter_upwards [eventually_ge_atTop (Ψ / gammaRad rS)] with c hc
    rwa [div_le_iff₀ hg] at hc
  have e6 : ∀ᶠ c : ℝ in atTop, Ccp * lam c ≤ 1 := by
    have h : Tendsto (fun c : ℝ => Ccp * lam c) atTop (𝓝 0) := by
      simpa using tendsto_lambdaComb_atTop.const_mul Ccp
    exact (h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun c hc => hc.le
  have e7 : ∀ᶠ c : ℝ in atTop, c ^ (1 / 3 : ℝ) * (Cτ * delta P0 c) < 1 := by
    have h : Tendsto (fun c : ℝ => 3 * P0.Kδ * Cτ * c ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul (3 * P0.Kδ * Cτ)
    filter_upwards [h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)), eventually_ge_atTop (1 : ℝ)] with c hc hc1
    have hc0 : 0 < c := by linarith
    have h1 := delta_le_rpow P0 hc1
    have e : c ^ (1 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) = c ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    calc c ^ (1 / 3 : ℝ) * (Cτ * delta P0 c) ≤ c ^ (1 / 3 : ℝ) * (Cτ * (3 * P0.Kδ * c ^ (-(2 / 3) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCτ) (by positivity)
      _ = 3 * P0.Kδ * Cτ * (c ^ (1 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ)) := by ring
      _ = 3 * P0.Kδ * Cτ * c ^ (-(1 / 3) : ℝ) := by rw [e]
      _ < 1 := hc
  have e8 : ∀ᶠ c : ℝ in atTop, (Cτ * delta P0 c) ^ 2 ≤ rS ^ 2 / 8 := by
    have h : Tendsto (fun c : ℝ => (Cτ * delta P0 c) ^ 2) atTop (𝓝 0) := by
      simpa using (hd.const_mul Cτ).pow 2
    exact (h.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < rS ^ 2 / 8))).mono fun c hc => hc.le
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8] with c a1 a2 a3 a4 a5 a6 a7 a8
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩

/-- The `k`-link constants: with `k = 4π c x/3`, `x ≥ x₀ > 0`, `M ≤ 1`, `Ck e^{M + ΨR}(1/k + 1/c) ≤ Ck e^{1+ΨR} (3/(4π x₀) + 1) c⁻¹`. -/
lemma klink_arith {x₀ x c Ck M Ψ R : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hc : 0 < c) (hCk : 0 ≤ Ck) (hM : M ≤ 1) :
    Ck * Real.exp (M + Ψ * R) * (1 / (4 * π * c * x / 3) + 1 / c) ≤
      Ck * Real.exp (1 + Ψ * R) * (3 / (4 * π * x₀) + 1) * c⁻¹ := by
  have hpi := Real.pi_pos
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  have h1 : 1 / (4 * π * c * x / 3) ≤ 3 / (4 * π * x₀) * c⁻¹ := by
    have e : 1 / (4 * π * c * x / 3) = 3 / (4 * π * x) * c⁻¹ := by field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hx, hpi])
  have h2 : Real.exp (M + Ψ * R) ≤ Real.exp (1 + Ψ * R) := Real.exp_le_exp.mpr (by linarith only [hM])
  have h3 : 1 / (4 * π * c * x / 3) + 1 / c ≤ (3 / (4 * π * x₀) + 1) * c⁻¹ := by
    have : 1 / c = c⁻¹ := one_div c
    rw [this]; linarith only [h1]
  have h4 : 0 ≤ 1 / (4 * π * c * x / 3) + 1 / c := by positivity
  calc Ck * Real.exp (M + Ψ * R) * (1 / (4 * π * c * x / 3) + 1 / c) ≤
        Ck * Real.exp (1 + Ψ * R) * ((3 / (4 * π * x₀) + 1) * c⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hCk) h3 h4 (by positivity)
    _ = Ck * Real.exp (1 + Ψ * R) * (3 / (4 * π * x₀) + 1) * c⁻¹ := by ring

/-- `2√(2/(3x)) ≤ 2√(2π/(3x))`. -/
lemma sqrt_two_div_le {x : ℝ} (hx : 0 < x) : 2 * Real.sqrt (2 / (3 * x)) ≤ 2 * Real.sqrt (2 * π / (3 * x)) := by
  have hpi : (1 : ℝ) ≤ π := by have := Real.pi_gt_three; linarith
  have : 2 / (3 * x) ≤ 2 * π / (3 * x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hpi, hx]
  have := Real.sqrt_le_sqrt this
  linarith only [this]

/-- `2√(2π/(3x)) ≤ 2√(2π/(3x₀))` for `x ≥ x₀ > 0`. -/
lemma sqrt_two_pi_le {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x) :
    2 * Real.sqrt (2 * π / (3 * x)) ≤ 2 * Real.sqrt (2 * π / (3 * x₀)) := by
  have hpi := Real.pi_pos
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  have : 2 * π / (3 * x) ≤ 2 * π / (3 * x₀) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hx, hpi]
  have := Real.sqrt_le_sqrt this
  linarith only [this]

end

end FormalResearch.ModularBootstrap.FiveTerm
