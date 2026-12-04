module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Tip
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Ray
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Ray3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tau

/-!
# FIVE-U package E2, part 7: size conditions of the quantile curve and the derivatives of `F(a) = 2 φ_{χ^sh_a}(b)`

* `chiSh_site_bounds`: the two regional size conditions of `integral_Fpp_le` / `riemann_sum_le` for `χ^sh`
  (`a ≤ A_0 = k_tip c/4` from `chiSh_sizes`, `a ≥ A_0` from `ray_bounds`, using `χ^sh_{A_0} ≥ ξ_* + 1/(4K)`).
* `Fc, F1c, F2c`: the derivative chain of `a ↦ 2 φ_{χ^sh_a}(b)` and the bound
  `‖F''‖ ≤ 2 C e^{-π|χ - |Re b||} (χ'^2 + |χ''|)`.

Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE2
open UpperDesign OuterStrip UpperE1

lemma epsA_ge_quarter {c a : ℝ} (hc : 0 < c) (ha : kTip / 8 * c ≤ a) : 1 / 4 ≤ epsA c a := by
  have hk := kTip_pos
  have hA : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h := epsA_cube hc hA
  have hε := epsA_pos hc hA
  by_contra hcon
  push Not at hcon
  have h1 : epsA c a ^ 3 < (1 / 4) ^ 3 := pow_lt_pow_left₀ hcon hε.le (by norm_num)
  have h2 : (kTip * c) ^ 2 * epsA c a ^ 3 < (kTip * c) ^ 2 * (1 / 4) ^ 3 :=
    mul_lt_mul_of_pos_left h1 (by positivity)
  have h3 : (kTip / 8 * c) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
  have h4 : (kTip / 8 * c) ^ 2 = (kTip * c) ^ 2 / 64 := by ring
  rw [h] at h2
  have : 0 < (kTip * c) ^ 2 := by positivity
  nlinarith only [h2, this, h3, h4]

/-- The cube identity `(λ a^{2/3})^3 = a^2/(k c)^2` gives `λ a^{p} ≤ 1` for `a ≤ k c/4`, `p ∈ {1/3, 2/3}`. -/
lemma lam_mul_rpow_le_one {c a : ℝ} (hc : 0 < c) (hkc1 : 1 ≤ kTip * c) (ha0 : 0 ≤ a) (ha : a ≤ kTip / 4 * c) :
    lam c * a ^ (1 / 3 : ℝ) ≤ 1 ∧ lam c * a ^ (2 / 3 : ℝ) ≤ 1 := by
  have hk := kTip_pos
  have hl0 : 0 ≤ lam c := by unfold lam lambdaComb; positivity
  have hlc : lam c ^ 3 = 1 / (kTip * c) ^ 2 := lambdaComb_cube hc
  have hkc : 0 < kTip * c := by positivity
  have e1 : ((a ^ (1 / 3 : ℝ)) ^ 3) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]; norm_num
  have e2 : ((a ^ (2 / 3 : ℝ)) ^ 3) = a ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]; norm_num
  have hkc4 : a ≤ kTip * c / 4 := by linarith
  constructor
  · have hcube : (lam c * a ^ (1 / 3 : ℝ)) ^ 3 ≤ 1 := by
      rw [mul_pow, e1, hlc]
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith only [hkc4, hkc1, ha0]
    exact (pow_le_one_iff_of_nonneg (mul_nonneg hl0 (Real.rpow_nonneg ha0 _)) (by norm_num)).mp hcube
  · have hcube : (lam c * a ^ (2 / 3 : ℝ)) ^ 3 ≤ 1 := by
      rw [mul_pow, e2, hlc]
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith only [hkc4, hkc, ha0, mul_nonneg ha0 ha0]
    exact (pow_le_one_iff_of_nonneg (mul_nonneg hl0 (Real.rpow_nonneg ha0 _)) (by norm_num)).mp hcube

/-- Regional size conditions for `χ^sh` over `D : OuterStripDatum` (`A_0 = k_tip c/4 - 1`). -/
theorem chiShOf_site_bounds (D : OuterStripDatum) (P : CutoffParams) :
    ∃ K M : ℝ, 1 ≤ K ∧ 1 ≤ M ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    1 ≤ kTip / 4 * c - 1 ∧
    (∀ a : ℝ, 1 ≤ a → a ≤ kTip / 4 * c →
      a * xj1Of D P c a ≤ K * (lam c * a ^ (2 / 3 : ℝ)) ∧ |xj2Of D P c a| * a ≤ K * xj1Of D P c a) ∧
    (∀ a : ℝ, kTip / 4 * c - 1 ≤ a → xj1Of D P c a ≤ M / c ∧ |xj2Of D P c a| ≤ M / c * xj1Of D P c a) ∧
    (∀ a a' : ℝ, kTip / 4 * c - 1 ≤ a → a ≤ a' → xj1Of D P c a' ≤ M * xj1Of D P c a) ∧
    π * (M / c) ≤ 1 ∧ lam c * (kTip / 4 * c - 1) ^ (1 / 3 : ℝ) ≤ 1 ∧
    lam c * (kTip / 4 * c) ^ (2 / 3 : ℝ) ≤ 1 ∧ 1 / c ≤ lam c := by
  obtain ⟨K, hK, c1s, hc1s, hsz⟩ := chiShOf_sizes D P
  obtain ⟨c1c, hc1c, hcal⟩ := chiShOf_calculus D P
  have hk := kTip_pos
  have hr0 : 0 < 1 / (4 * K) := by positivity
  obtain ⟨C, hC, c1r, hc1r, hray⟩ := ray_boundsOf D P hr0
  obtain ⟨c1m, hc1m, hlm⟩ := lam_mul_large 1
  refine ⟨K, C ^ 3, hK, by nlinarith [one_le_pow₀ hC (n := 3)],
    max (max (max c1s c1c) (max c1r c1m)) (max (8 / kTip) (π * C ^ 3 + 1)), ?_, fun c hc => ?_⟩
  · exact hc1s.trans ((le_max_left c1s c1c).trans ((le_max_left _ (max c1r c1m)).trans (le_max_left _ _)))
  have hcs : c1s ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hcc : c1c ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hcr : c1r ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hc))
  have hcm : c1m ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hc))
  have hc3 : 8 / kTip ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc4 : π * C ^ 3 + 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hpi := Real.pi_pos
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have hc0 : 0 < c := by nlinarith [mul_nonneg hpi.le (by linarith : (0 : ℝ) ≤ C ^ 3)]
  have h8 : 8 ≤ kTip * c := by
    have : 8 / kTip ≤ c := hc3
    rw [div_le_iff₀ hk] at this
    linarith
  have hA : 1 ≤ kTip / 4 * c - 1 := by nlinarith only [h8]
  have hA' : 1 ≤ kTip / 4 * c := by linarith
  obtain ⟨hj, hpos⟩ := hcal c hcc
  have hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiShOf D P c) (xj1Of D P c a) a := fun a ha => (hj a ha).1
  have hmono := chiShOf_strictMonoOn hjet hpos
  -- region 2 preliminaries
  have hlow : ∀ a : ℝ, kTip / 4 * c - 1 ≤ a → xiStar + 1 / (4 * K) ≤ chiShOf D P c a := by
    intro a ha
    obtain ⟨-, hl, -⟩ := hsz c hcs (kTip / 4 * c - 1) hA (by linarith)
    have he := epsA_ge_quarter (c := c) (a := kTip / 4 * c - 1) hc0 (by nlinarith only [h8])
    have h1 : 1 / (4 * K) ≤ K⁻¹ * epsA c (kTip / 4 * c - 1) := by
      have : K⁻¹ * (1 / 4) ≤ K⁻¹ * epsA c (kTip / 4 * c - 1) :=
        mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (by linarith))
      calc 1 / (4 * K) = K⁻¹ * (1 / 4) := by field_simp
        _ ≤ _ := this
    have hm2 : chiShOf D P c (kTip / 4 * c - 1) ≤ chiShOf D P c a :=
      hmono.monotoneOn (show kTip / 4 * c - 1 ∈ Ici 1 from hA) (show a ∈ Ici 1 from le_trans hA ha) ha
    linarith
  have hM' : ∀ a : ℝ, kTip / 4 * c - 1 ≤ a →
      C⁻¹ * (c * (1 + chiShOf D P c a)) ≤ deriv (McOf D P c) (chiShOf D P c a) ∧
      deriv (McOf D P c) (chiShOf D P c a) ≤ C * (c * (1 + chiShOf D P c a)) ∧
      |deriv (deriv (McOf D P c)) (chiShOf D P c a)| ≤ C * c := fun a ha =>
    hray c hcr _ (hlow a ha)
  have hx0 : ∀ a : ℝ, kTip / 4 * c - 1 ≤ a → 0 ≤ chiShOf D P c a := fun a ha => by
    have := hlow a ha
    have := xiStar_pos
    have : (0 : ℝ) < 1 / (4 * K) := hr0
    linarith
  have hxj1 : ∀ a : ℝ, kTip / 4 * c - 1 ≤ a → xj1Of D P c a ≤ C / c := by
    intro a ha
    obtain ⟨h1, -, -⟩ := hM' a ha
    have hx := hx0 a ha
    unfold xj1Of
    have hpos' : 0 < C⁻¹ * (c * (1 + chiShOf D P c a)) := by positivity
    calc (deriv (McOf D P c) (chiShOf D P c a))⁻¹ ≤ (C⁻¹ * (c * (1 + chiShOf D P c a)))⁻¹ :=
          inv_anti₀ hpos' h1
      _ = C / (c * (1 + chiShOf D P c a)) := by field_simp
      _ ≤ C / c := by
          apply div_le_div_of_nonneg_left (by linarith) hc0
          nlinarith only [hx, hc0]
  have hxj1p : ∀ a : ℝ, kTip / 4 * c - 1 ≤ a → 0 < xj1Of D P c a := fun a ha => hpos a (le_trans hA ha)
  have hCle : C ≤ C ^ 3 := by nlinarith only [hC, one_le_pow₀ hC (n := 2)]
  refine ⟨hA, fun a ha haA => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, h8, h9, -⟩ := hsz c hcs a ha haA
    exact ⟨h8, h9⟩
  · intro a ha
    refine ⟨(hxj1 a ha).trans (div_le_div_of_nonneg_right hCle hc0.le), ?_⟩
    obtain ⟨-, -, h3⟩ := hM' a ha
    have h1 := hxj1 a ha
    have h2 := hxj1p a ha
    have e : xj2Of D P c a = -(deriv (deriv (McOf D P c)) (chiShOf D P c a) * xj1Of D P c a ^ 3) := rfl
    rw [e, abs_neg, abs_mul, abs_of_pos (pow_pos h2 3)]
    have h4 : xj1Of D P c a ^ 2 ≤ (C / c) ^ 2 := pow_le_pow_left₀ h2.le h1 2
    calc |deriv (deriv (McOf D P c)) (chiShOf D P c a)| * xj1Of D P c a ^ 3
        ≤ (C * c) * (xj1Of D P c a ^ 3) := mul_le_mul_of_nonneg_right h3 (pow_pos h2 3).le
      _ = C * c * xj1Of D P c a ^ 2 * xj1Of D P c a := by ring
      _ ≤ C * c * (C / c) ^ 2 * xj1Of D P c a := by
          apply mul_le_mul_of_nonneg_right _ h2.le
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = C ^ 3 / c * xj1Of D P c a := by field_simp
  · intro a a' ha haa'
    obtain ⟨h1, h2, -⟩ := hM' a ha
    obtain ⟨h1', -, -⟩ := hM' a' (ha.trans haa')
    have hxa := hx0 a ha
    have hmon : chiShOf D P c a ≤ chiShOf D P c a' :=
      hmono.monotoneOn (show a ∈ Ici 1 from le_trans hA ha) (show a' ∈ Ici 1 from le_trans hA (ha.trans haa')) haa'
    have hpa : 0 < xj1Of D P c a := hxj1p a ha
    unfold xj1Of at hpa ⊢
    have hMa : 0 < deriv (McOf D P c) (chiShOf D P c a) := by
      by_contra hneg; push Not at hneg; exact absurd (inv_nonpos.mpr hneg) (not_le.mpr hpa)
    have hlow' : C⁻¹ * (c * (1 + chiShOf D P c a)) ≤ deriv (McOf D P c) (chiShOf D P c a') := by
      refine le_trans ?_ h1'
      have : 0 ≤ C⁻¹ * c := by positivity
      nlinarith only [hmon, this]
    have hpos2 : 0 < C⁻¹ * (c * (1 + chiShOf D P c a)) := by positivity
    calc (deriv (McOf D P c) (chiShOf D P c a'))⁻¹ ≤ (C⁻¹ * (c * (1 + chiShOf D P c a)))⁻¹ := inv_anti₀ hpos2 hlow'
      _ = C ^ 2 * (C * (c * (1 + chiShOf D P c a)))⁻¹ := by field_simp
      _ ≤ C ^ 2 * (deriv (McOf D P c) (chiShOf D P c a))⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact inv_anti₀ hMa h2
      _ ≤ C ^ 3 * (deriv (McOf D P c) (chiShOf D P c a))⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hMa.le)
          nlinarith only [hC, one_le_pow₀ hC (n := 2)]
  · have : π * C ^ 3 ≤ c := by linarith only [hc4]
    rw [mul_div_assoc', div_le_one hc0]
    exact this
  · have hA0 : 0 ≤ kTip / 4 * c - 1 := by linarith
    have hmon : (kTip / 4 * c - 1) ^ (1 / 3 : ℝ) ≤ (kTip / 4 * c) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hA0 (by linarith) (by norm_num)
    have hl0 : 0 ≤ lam c := by unfold lam lambdaComb; positivity
    exact (mul_le_mul_of_nonneg_left hmon hl0).trans (lam_mul_rpow_le_one hc0 (by linarith) (by linarith) le_rfl).1
  · exact (lam_mul_rpow_le_one hc0 (by linarith) (by linarith) le_rfl).2
  · have := hlm c hcm
    rw [div_le_iff₀ hc0]
    linarith

/-- Regional size conditions for `χ^sh` (`A_0 = k_tip c/4 - 1`). -/
theorem chiSh_site_bounds (P : CutoffParams) : ∃ K M : ℝ, 1 ≤ K ∧ 1 ≤ M ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    1 ≤ kTip / 4 * c - 1 ∧
    (∀ a : ℝ, 1 ≤ a → a ≤ kTip / 4 * c →
      a * xj1 P c a ≤ K * (lam c * a ^ (2 / 3 : ℝ)) ∧ |xj2 P c a| * a ≤ K * xj1 P c a) ∧
    (∀ a : ℝ, kTip / 4 * c - 1 ≤ a → xj1 P c a ≤ M / c ∧ |xj2 P c a| ≤ M / c * xj1 P c a) ∧
    (∀ a a' : ℝ, kTip / 4 * c - 1 ≤ a → a ≤ a' → xj1 P c a' ≤ M * xj1 P c a) ∧
    π * (M / c) ≤ 1 ∧ lam c * (kTip / 4 * c - 1) ^ (1 / 3 : ℝ) ≤ 1 ∧
    lam c * (kTip / 4 * c) ^ (2 / 3 : ℝ) ≤ 1 ∧ 1 / c ≤ lam c :=
  chiShOf_site_bounds virasoroOuterStripDatum P

/-! ### The derivative chain of `a ↦ 2 φ_{χ^sh_a}(b)` -/

/-- `F(a) = 2 φ_{χ^sh_a}(b)` over `D : OuterStripDatum`. -/
noncomputable def FcOf (D : OuterStripDatum) (P : CutoffParams) (c : ℝ) (b : ℂ) (a : ℝ) : ℂ :=
  2 * combPhiDeriv 0 0 (chiShOf D P c a : ℂ) b

/-- `F'(a) = 2 ∂_ζ φ_{χ} χ'` over `D : OuterStripDatum`. -/
noncomputable def F1cOf (D : OuterStripDatum) (P : CutoffParams) (c : ℝ) (b : ℂ) (a : ℝ) : ℂ :=
  2 * combPhiDeriv 0 1 (chiShOf D P c a : ℂ) b * (xj1Of D P c a : ℂ)

/-- `F''(a) = 2 (∂²_ζ φ_χ χ'^2 + ∂_ζ φ_χ χ'')` over `D : OuterStripDatum`. -/
noncomputable def F2cOf (D : OuterStripDatum) (P : CutoffParams) (c : ℝ) (b : ℂ) (a : ℝ) : ℂ :=
  2 * (combPhiDeriv 0 2 (chiShOf D P c a : ℂ) b * ((xj1Of D P c a ^ 2 : ℝ) : ℂ) +
    combPhiDeriv 0 1 (chiShOf D P c a : ℂ) b * (xj2Of D P c a : ℂ))

/-- `F(a) = 2 φ_{χ^sh_a}(b)`. -/
noncomputable abbrev Fc (P : CutoffParams) (c : ℝ) (b : ℂ) (a : ℝ) : ℂ :=
  FcOf virasoroOuterStripDatum P c b a

/-- `F'(a) = 2 ∂_ζ φ_{χ} χ'`. -/
noncomputable abbrev F1c (P : CutoffParams) (c : ℝ) (b : ℂ) (a : ℝ) : ℂ :=
  F1cOf virasoroOuterStripDatum P c b a

/-- `F''(a) = 2 (∂²_ζ φ_χ χ'^2 + ∂_ζ φ_χ χ'')`. -/
noncomputable abbrev F2c (P : CutoffParams) (c : ℝ) (b : ℂ) (a : ℝ) : ℂ :=
  F2cOf virasoroOuterStripDatum P c b a

lemma FcOf_eq (D : OuterStripDatum) (P : CutoffParams) (c : ℝ) (b : ℂ) (a : ℝ) :
    FcOf D P c b a = (2 : ℂ) * phiZeta (chiShOf D P c a : ℂ) b := by
  simp [FcOf, combPhiDeriv_zero]

lemma Fc_eq (P : CutoffParams) (c : ℝ) (b : ℂ) (a : ℝ) :
    Fc P c b a = (2 : ℂ) * phiZeta (chiSh P c a : ℂ) b :=
  FcOf_eq virasoroOuterStripDatum P c b a

lemma hasDerivAt_combPhiDeriv_chiOf {D : OuterStripDatum} {P : CutoffParams} {c : ℝ} (i j : ℕ)
    {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8)
    {a : ℝ} (_ha : 3 / 4 < a) (hχ : -1 / 4 < chiShOf D P c a)
    (hjet : HasDerivAt (chiShOf D P c) (xj1Of D P c a) a) :
    HasDerivAt (fun a' : ℝ => combPhiDeriv i j (chiShOf D P c a' : ℂ) b)
      (combPhiDeriv i (j + 1) (chiShOf D P c a : ℂ) b * (xj1Of D P c a : ℂ)) a := by
  have hbo : b ∈ combNOpen := hb.trans (by norm_num : (1 / 8 : ℝ) < 9 / 32)
  have hζ : (chiShOf D P c a : ℂ) ∈ combZOpen := ⟨by simpa using hχ, by simp⟩
  have h1 := hasDerivAt_combPhiDeriv_zeta (i := i) (j := j) hbo hζ
  have h2 : HasDerivAt (fun a' : ℝ => (chiShOf D P c a' : ℂ)) (xj1Of D P c a : ℂ) a := hjet.ofReal_comp
  have h3 := h1.scomp a h2
  refine h3.congr_deriv ?_
  simp only [smul_eq_mul]; ring

lemma hasDerivAt_combPhiDeriv_chi {P : CutoffParams} {c : ℝ} (i j : ℕ) {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8)
    {a : ℝ} (ha : 3 / 4 < a) (hχ : -1 / 4 < chiSh P c a)
    (hjet : HasDerivAt (chiSh P c) (xj1 P c a) a) :
    HasDerivAt (fun a' : ℝ => combPhiDeriv i j (chiSh P c a' : ℂ) b)
      (combPhiDeriv i (j + 1) (chiSh P c a : ℂ) b * (xj1 P c a : ℂ)) a :=
  hasDerivAt_combPhiDeriv_chiOf (D := virasoroOuterStripDatum) i j hb ha hχ hjet

lemma chiShOf_gt_neg {D : OuterStripDatum} {P : CutoffParams} {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 3 / 4 < a) :
    -1 / 4 < chiShOf D P c a := by
  obtain ⟨hlt, -, -⟩ := chiShOf_spec_half D P hc (a := a) (by linarith)
  have := xiStar_pos
  linarith

lemma chiSh_gt_neg {P : CutoffParams} {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 3 / 4 < a) :
    -1 / 4 < chiSh P c a :=
  chiShOf_gt_neg (D := virasoroOuterStripDatum) hc ha

theorem F_derivsOf {D : OuterStripDatum} {P : CutoffParams} {c : ℝ} (hc : 0 < c) {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8)
    (hcal : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiShOf D P c) (xj1Of D P c a) a ∧
      HasDerivAt (xj1Of D P c) (xj2Of D P c a) a ∧
      HasDerivAt (xj2Of D P c) (xj3Of D P c a) a) {a : ℝ} (ha : 3 / 4 < a) :
    HasDerivAt (FcOf D P c b) (F1cOf D P c b a) a ∧ HasDerivAt (F1cOf D P c b) (F2cOf D P c b a) a := by
  obtain ⟨hj, hj1, hj2⟩ := hcal a ha
  have hχ := chiShOf_gt_neg (D := D) (P := P) hc ha
  have h0 := hasDerivAt_combPhiDeriv_chiOf (D := D) (P := P) (c := c) 0 0 hb ha hχ hj
  refine ⟨?_, ?_⟩
  · have := h0.const_mul (2 : ℂ)
    exact this.congr_deriv (by simp only [F1cOf]; ring)
  · have h1 := hasDerivAt_combPhiDeriv_chiOf (D := D) (P := P) (c := c) 0 1 hb ha hχ hj
    have h3 : HasDerivAt (fun a' : ℝ => (xj1Of D P c a' : ℂ)) (xj2Of D P c a : ℂ) a := hj1.ofReal_comp
    have h4 := (h1.mul h3).const_mul (2 : ℂ)
    have e : F1cOf D P c b = fun a' : ℝ => 2 * (combPhiDeriv 0 1 (chiShOf D P c a' : ℂ) b * (xj1Of D P c a' : ℂ)) := by
      funext a'; simp only [F1cOf]; ring
    rw [e]
    exact h4.congr_deriv (by simp only [F2cOf]; push_cast; ring)

theorem F_derivs {P : CutoffParams} {c : ℝ} (hc : 0 < c) {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8)
    (hcal : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiSh P c) (xj1 P c a) a ∧ HasDerivAt (xj1 P c) (xj2 P c a) a ∧
      HasDerivAt (xj2 P c) (xj3 P c a) a) {a : ℝ} (ha : 3 / 4 < a) :
    HasDerivAt (Fc P c b) (F1c P c b a) a ∧ HasDerivAt (F1c P c b) (F2c P c b a) a :=
  F_derivsOf (D := virasoroOuterStripDatum) hc hb hcal ha

/-- Continuity of `F''` and its domination by the weight over `D : OuterStripDatum`. -/
theorem F2_domOf (D : OuterStripDatum) (P : CutoffParams) : ∃ Cφ : ℝ, 0 < Cφ ∧ ∀ c : ℝ, 0 < c →
    (∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiShOf D P c) (xj1Of D P c a) a ∧
      HasDerivAt (xj1Of D P c) (xj2Of D P c a) a ∧
      HasDerivAt (xj2Of D P c) (xj3Of D P c a) a) → ∀ {b : ℂ}, |b.im - 1 / 2| < 1 / 8 →
    ContinuousOn (F2cOf D P c b) (Ici 1) ∧
    ∀ a : ℝ, 1 ≤ a → ‖F2cOf D P c b a‖ ≤
      Cφ * (gX |b.re| (chiShOf D P c a) * (xj1Of D P c a ^ 2 + |xj2Of D P c a|)) := by
  obtain ⟨C, hC, hbd, -⟩ := combPhiDeriv_bound
  refine ⟨2 * C, by positivity, fun c hc hcal b hb => ⟨?_, fun a ha => ?_⟩⟩
  · intro a ha
    have ha' : 3 / 4 < a := by have := ha.out; linarith
    obtain ⟨hj, hj1, hj2⟩ := hcal a ha'
    have hχ := chiShOf_gt_neg (D := D) (P := P) hc ha'
    have c2 := (hasDerivAt_combPhiDeriv_chiOf (D := D) (P := P) (c := c) 0 2 hb ha' hχ hj).continuousAt
    have c1 := (hasDerivAt_combPhiDeriv_chiOf (D := D) (P := P) (c := c) 0 1 hb ha' hχ hj).continuousAt
    have x1 : ContinuousAt (fun a' : ℝ => (xj1Of D P c a' : ℂ)) a :=
      (Complex.continuous_ofReal.continuousAt.comp hj1.continuousAt)
    have x2 : ContinuousAt (fun a' : ℝ => (xj2Of D P c a' : ℂ)) a :=
      (Complex.continuous_ofReal.continuousAt.comp hj2.continuousAt)
    have hF : ContinuousAt (F2cOf D P c b) a := by
      unfold F2cOf
      refine ContinuousAt.mul continuousAt_const (ContinuousAt.add (ContinuousAt.mul c2 ?_) (ContinuousAt.mul c1 x2))
      have := x1.mul x1
      refine (this.congr (Eventually.of_forall fun a' => ?_))
      simp only [Pi.mul_apply]; push_cast; ring
    exact hF.continuousWithinAt
  · have hbN : b ∈ combNMid := hb.trans (by norm_num : (1 / 8 : ℝ) < 17 / 64)
    have hχ0 : 0 ≤ chiShOf D P c a := by
      obtain ⟨hlt, -, -⟩ := chiShOf_spec D P hc ha
      exact (xiStar_pos.trans hlt).le
    have hζ : (chiShOf D P c a : ℂ) ∈ combZ := ⟨by simpa using hχ0, by simp⟩
    have b1 := hbd 0 1 (by norm_num) (by norm_num) hbN hζ
    have b2 := hbd 0 2 (by norm_num) (by norm_num) hbN hζ
    simp only [Complex.ofReal_re] at b1 b2
    have hw : Real.exp (-π * |chiShOf D P c a - (|b.re|)|) = gX |b.re| (chiShOf D P c a) := by
      unfold gX; congr 1; ring
    rw [hw] at b1 b2
    unfold F2cOf
    rw [norm_mul, Complex.norm_ofNat]
    have hn1 : ‖(xj1Of D P c a ^ 2 : ℝ)‖ = xj1Of D P c a ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc 2 * ‖combPhiDeriv 0 2 (chiShOf D P c a : ℂ) b * ((xj1Of D P c a ^ 2 : ℝ) : ℂ) +
          combPhiDeriv 0 1 (chiShOf D P c a : ℂ) b * (xj2Of D P c a : ℂ)‖
        ≤ 2 * (C * gX |b.re| (chiShOf D P c a) * xj1Of D P c a ^ 2 +
            C * gX |b.re| (chiShOf D P c a) * |xj2Of D P c a|) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_real, hn1]
            exact mul_le_mul_of_nonneg_right b2 (sq_nonneg _)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right b1 (abs_nonneg _)
      _ = 2 * C * (gX |b.re| (chiShOf D P c a) * (xj1Of D P c a ^ 2 + |xj2Of D P c a|)) := by ring

/-- Continuity of `F''` and its domination by the weight. -/
theorem F2_dom (P : CutoffParams) : ∃ Cφ : ℝ, 0 < Cφ ∧ ∀ c : ℝ, 0 < c →
    (∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiSh P c) (xj1 P c a) a ∧ HasDerivAt (xj1 P c) (xj2 P c a) a ∧
      HasDerivAt (xj2 P c) (xj3 P c a) a) → ∀ {b : ℂ}, |b.im - 1 / 2| < 1 / 8 →
    ContinuousOn (F2c P c b) (Ici 1) ∧
    ∀ a : ℝ, 1 ≤ a → ‖F2c P c b a‖ ≤
      Cφ * (gX |b.re| (chiSh P c a) * (xj1 P c a ^ 2 + |xj2 P c a|)) :=
  F2_domOf virasoroOuterStripDatum P

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
