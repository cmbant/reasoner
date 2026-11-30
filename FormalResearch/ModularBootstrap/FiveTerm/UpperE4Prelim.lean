module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Cpre
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpEtildeClause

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
  have hτ : langerTau x = -a / K := by
    rw [hlink]; field_simp
  have hlam : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hκ : kappaComb * sigmaHat P0 c x = kappaComb / lam c * tauHat P0 c x := by
    unfold sigmaHat; ring
  rw [hκ, kappa_div_lam hc]
  unfold tauHat
  rw [hτ, hψ]
  field_simp
  rw [hK]
  ring

end

end FormalResearch.ModularBootstrap.FiveTerm
