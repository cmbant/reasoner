module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Env
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Site

/-!
# FIVE-U package E8, part 8: the envelope clause `(i)`

`E8i`: `‖W_D^tip(u; d)‖ ≤ C (1+|u|)^{-3/2} e(u)` on `ℂ`, with `C` uniform in the `UniformEst` shell (Lemma G with a constant
depending only on the `AiryProdTailHypothesis` constant `C_H`, `airyWindowProd_bound_unif`).  `C_H` is uniform because
`|u_k - u_k^W| ≤ |u_k - a_k| + |δ_k^{WKB}| ≤ C λ k^{-2/3} + C_0 k^{-4/3} ≤ C' k^{-4/3}` and `ε_{k,u}² ≤ C λ ≤ C' k^{-2/3}`
for `k ≤ 2 N_split` (`λ k^{2/3} ≲ ν_0^{2/3}` there), and the sites are exact beyond (`site_data`).  The ratio constant for
`uF = a_1 - d`, `|d| ≤ 1` is explicit (`ratio_one`).  Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Comb

/-- **The `E8 (i)` clause over `D : UpperDatum`** in the `UniformEst` shell. -/
def E8iOf (D : OuterStrip.UpperDatum) : Prop := UniformEst fun _ C P c d =>
  ∀ u : ℂ, ‖WtipOf D P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u

/-- **The `E8 (i)` clause** in the `UniformEst` shell. -/
def E8i : Prop := UniformEst fun _ C P c d =>
  ∀ u : ℂ, ‖Wtip P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u

/-- `|d| ≤ D c^{-4/3} log c` is eventually `≤ 1`. -/
lemma d_le_one {D c d : ℝ} (hD : 0 < D) (hc : 3 * D ≤ c)
    (hd : |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c) : |d| ≤ 1 := by
  have hc0 : 0 < c := by linarith
  have hlog : Real.log c ≤ c ^ (1 / 3 : ℝ) / (1 / 3) := Real.log_le_rpow_div hc0.le (by norm_num)
  have e : c ^ (-(4 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = c⁻¹ := by
    rw [← Real.rpow_add hc0, show (-(4 / 3) : ℝ) + 1 / 3 = -1 by norm_num, Real.rpow_neg_one]
  have hp : 0 ≤ c ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  calc |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c := hd
    _ ≤ D * c ^ (-(4 / 3) : ℝ) * (c ^ (1 / 3 : ℝ) / (1 / 3)) :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg hD.le hp)
    _ = 3 * D * (c ^ (-(4 / 3) : ℝ) * c ^ (1 / 3 : ℝ)) := by ring
    _ = 3 * D * c⁻¹ := by rw [e]
    _ ≤ 1 := by
        rw [mul_inv_le_iff₀ hc0]; linarith

/-- The ratio constant for `f = 1`, `u_F = a_1 - d`, `|d| ≤ 1`. -/
lemma ratio_one : ∃ C_rat : ℝ, 0 < C_rat ∧ ∀ uF ∈ {x : ℝ | |airyZero 1 - x| ≤ 1}, ∀ u : ℂ,
    (∀ k : ℕ, 1 ≤ k → (1 / 4 : ℝ) * airyGap k ≤ ‖u - (airyZero k : ℂ)‖) →
      ‖(u - (uF : ℂ)) / (∏ k ∈ Finset.Icc 1 1, (u - (airyZero k : ℂ)) ^ 2)‖ ≤
        C_rat * (1 + ‖u‖) ^ (1 - 2 * ((1 : ℕ) : ℝ)) := by
  have hg : 0 < (1 / 4 : ℝ) * airyGap 1 := by have := airyGap_pos (k := 1) le_rfl; positivity
  set g := (1 / 4 : ℝ) * airyGap 1 with hgdef
  set A : ℝ := 1 + |airyZero 1| with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨(1 + 1 / g) * (1 + A / g), by positivity, fun uF huF u hu => ?_⟩
  simp only [Set.mem_ofPred_eq] at huF
  simp only [Finset.Icc_self, Finset.prod_singleton]
  have hr : g ≤ ‖u - (airyZero 1 : ℂ)‖ := hu 1 le_rfl
  set r := ‖u - (airyZero 1 : ℂ)‖ with hrdef
  have hr0 : 0 < r := lt_of_lt_of_le hg hr
  have e : (1 + ‖u‖) ^ (1 - 2 * ((1 : ℕ) : ℝ)) = (1 + ‖u‖)⁻¹ := by
    rw [show (1 - 2 * ((1 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  rw [e, norm_div, norm_pow]
  have h1u : 0 < 1 + ‖u‖ := by positivity
  have hnum : ‖u - (uF : ℂ)‖ ≤ r + 1 := by
    have : u - (uF : ℂ) = (u - (airyZero 1 : ℂ)) + (((airyZero 1 - uF : ℝ)) : ℂ) := by push_cast; ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith only [huF]
  have hu1 : 1 + ‖u‖ ≤ r + A := by
    have : ‖u‖ ≤ r + |airyZero 1| := by
      have := norm_add_le (u - (airyZero 1 : ℂ)) (airyZero 1 : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at this
      exact this
    simp only [hA]; linarith only [this]
  rw [← div_eq_mul_inv, le_div_iff₀ h1u, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hrg : 1 ≤ r / g := by rw [le_div_iff₀ hg]; linarith
  have h1 : r + 1 ≤ (1 + 1 / g) * r := by
    have : 1 / g * r ≥ 1 := by rw [one_div, inv_mul_eq_div]; exact hrg
    nlinarith only [this]
  have h2 : r + A ≤ (1 + A / g) * r := by
    have : A / g * r ≥ A := by
      have : A / g * r = A * (r / g) := by ring
      rw [this]; nlinarith only [hrg, hA0]
    nlinarith only [this]
  calc ‖u - (uF : ℂ)‖ * (1 + ‖u‖) ≤ (r + 1) * (r + A) :=
        mul_le_mul hnum hu1 h1u.le (by positivity)
    _ ≤ ((1 + 1 / g) * r) * ((1 + A / g) * r) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

/-- `λ k^{2/3} ≤ 2^{2/3} (ν_0/k_tip)^{2/3}` for `k ≤ 2 N_split`. -/
lemma lam_rpow_le_Kr (P0 : CutoffParams) {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k ≤ 2 * Nsplit P0 c) :
    lam c * (k : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * (P0.ν0 / kTip) ^ (2 / 3 : ℝ) := by
  have h1 : (k : ℝ) ≤ 2 * (Nsplit P0 c : ℝ) := by exact_mod_cast hk
  have h2 : (k : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * (Nsplit P0 c : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by norm_num)
  have h3 := lam_mul_rpow_le P0 hc (le_refl (Nsplit P0 c))
  have hl := lam_pos' hc
  calc lam c * (k : ℝ) ^ (2 / 3 : ℝ) ≤ lam c * ((2 : ℝ) ^ (2 / 3 : ℝ) * (Nsplit P0 c : ℝ) ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hl.le
    _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (lam c * (Nsplit P0 c : ℝ) ^ (2 / 3 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Generic uniform tail hypothesis from site data for any `(u, e)` equal to `(uWKB, 0)` beyond `2 N_split`. -/
lemma sites_unif_of_cutoff (P : UpperParams) {c : ℝ} (hc : 0 < c) {Cs C0 : ℝ} (hCs : 0 ≤ Cs) (hC0 : 0 ≤ C0)
    {u e : ℕ → ℝ}
    (hu_cut : ∀ k : ℕ, ¬ k ≤ 2 * Nsplit P.toCutoffParams c → u k = uWKB k)
    (he_cut : ∀ k : ℕ, ¬ k ≤ 2 * Nsplit P.toCutoffParams c → e k = 0)
    (hZ : ∀ k : ℕ, 1 ≤ k → |deltaWKB k| ≤ C0 * (k : ℝ) ^ (-(4 / 3) : ℝ))
    (hδ : ∀ k : ℕ, 2 ≤ k → |airyZero k - u k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hε : ∀ k : ℕ, 2 ≤ k → e k ^ 2 ≤ Cs * lam c) :
    ∀ k : ℕ, 1 < k →
      |u k - uWKB k| ≤
          ((Cs * ((2 : ℝ) ^ (2 / 3 : ℝ) * (P.ν0 / kTip) ^ (2 / 3 : ℝ)) + C0) +
            (Cs * ((2 : ℝ) ^ (2 / 3 : ℝ) * (P.ν0 / kTip) ^ (2 / 3 : ℝ)) + 1)) * (k : ℝ) ^ (-(4 / 3) : ℝ) ∧
      |e k| ≤
          ((Cs * ((2 : ℝ) ^ (2 / 3 : ℝ) * (P.ν0 / kTip) ^ (2 / 3 : ℝ)) + C0) +
            (Cs * ((2 : ℝ) ^ (2 / 3 : ℝ) * (P.ν0 / kTip) ^ (2 / 3 : ℝ)) + 1)) * (k : ℝ) ^ (-(1 / 3) : ℝ) := by
  intro k hk
  set Kr : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * (P.ν0 / kTip) ^ (2 / 3 : ℝ) with hKr
  have hν := P.ν0_pos
  have hkt := kTip_pos
  have hKr0 : 0 ≤ Kr := by positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlam0 := lam_pos' hc
  set M : ℝ := Cs * Kr with hM
  have hM0 : 0 ≤ M := mul_nonneg hCs hKr0
  have hK0 : 0 ≤ (M + C0) + (M + 1) := by positivity
  by_cases hk2 : k ≤ 2 * Nsplit P.toCutoffParams c
  · have hl := lam_rpow_le_Kr P.toCutoffParams hc hk2
    set t := (k : ℝ) ^ (-(1 / 3) : ℝ) with ht
    have ht0 : 0 < t := Real.rpow_pos_of_pos hk0 _
    have ht2 : (k : ℝ) ^ (-(2 / 3) : ℝ) = t ^ 2 := (rpow_third_sq hk0).symm
    have ht4 : (k : ℝ) ^ (-(4 / 3) : ℝ) = t ^ 4 := (rpow_third_fourth hk0).symm
    have hkp : (k : ℝ) ^ (2 / 3 : ℝ) * t ^ 2 = 1 := by
      rw [← ht2, ← Real.rpow_add hk0]; norm_num
    have hlt : lam c ≤ Kr * t ^ 2 := by
      have : lam c = (lam c * (k : ℝ) ^ (2 / 3 : ℝ)) * t ^ 2 := by rw [mul_assoc, hkp, mul_one]
      rw [this]
      exact mul_le_mul_of_nonneg_right hl (by positivity)
    constructor
    · have h1 : |u k - uWKB k| ≤ |airyZero k - u k| + |airyZero k - uWKB k| := by
        have : u k - uWKB k = (airyZero k - uWKB k) - (airyZero k - u k) := by ring
        rw [this]
        linarith only [abs_sub (airyZero k - uWKB k) (airyZero k - u k)]
      have h2 := hδ k (by omega)
      have h3 : |airyZero k - uWKB k| ≤ C0 * t ^ 4 := by
        have := hZ k (by omega); rw [ht4] at this; exact this
      rw [ht2] at h2
      rw [ht4]
      have h4 : Cs * lam c * t ^ 2 ≤ Cs * (Kr * t ^ 2) * t ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlt hCs) (by positivity)
      have h5 : 0 ≤ t ^ 4 := by positivity
      have h7 : Cs * (Kr * t ^ 2) * t ^ 2 = M * t ^ 4 := by rw [hM]; ring
      have h8 : 0 ≤ (M + 1) * t ^ 4 := by positivity
      nlinarith only [h1, h2, h3, h4, h7, h8]
    · have h1 : e k ^ 2 ≤ Cs * lam c := hε k (by omega)
      have h2 : e k ^ 2 ≤ ((M + C0) + (M + 1)) ^ 2 * t ^ 2 * (1 : ℝ) := by
        have h3 : Cs * lam c ≤ M * t ^ 2 := by
          calc Cs * lam c ≤ Cs * (Kr * t ^ 2) := mul_le_mul_of_nonneg_left hlt hCs
            _ = M * t ^ 2 := by rw [hM]; ring
        have h4 : M * t ^ 2 ≤ ((M + C0) + (M + 1)) ^ 2 * t ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith only [hM0, hC0]
        linarith only [h1, h3, h4]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      calc e k ^ 2 ≤ ((M + C0) + (M + 1)) ^ 2 * t ^ 2 * 1 := h2
        _ = (((M + C0) + (M + 1)) * t) ^ 2 := by ring
  · rw [hu_cut k hk2, he_cut k hk2, sub_self, abs_zero]
    exact ⟨mul_nonneg hK0 (Real.rpow_nonneg hk0.le _), mul_nonneg hK0 (Real.rpow_nonneg hk0.le _)⟩

/-- The uniform tail hypothesis from site data over `D : UpperDatum`. -/
lemma sites_unifOf (D : OuterStrip.UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c)
    {Cs C0 : ℝ} (hCs : 0 ≤ Cs) (hC0 : 0 ≤ C0)
    (hZ : ∀ k : ℕ, 1 ≤ k → |deltaWKB k| ≤ C0 * (k : ℝ) ^ (-(4 / 3) : ℝ))
    (hδ : ∀ k : ℕ, 2 ≤ k → |airyZero k - uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤
      Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hε : ∀ k : ℕ, 2 ≤ k → epsUOf D P c k ^ 2 ≤ Cs * lam c) :
    ∀ k : ℕ, 1 < k →
      |uSiteOf D.toOuterTipDatum P.toCutoffParams c k - uWKB k| ≤
          ((Cs * ((2 : ℝ) ^ (2 / 3 : ℝ) * (P.ν0 / kTip) ^ (2 / 3 : ℝ)) + C0) +
            (Cs * ((2 : ℝ) ^ (2 / 3 : ℝ) * (P.ν0 / kTip) ^ (2 / 3 : ℝ)) + 1)) * (k : ℝ) ^ (-(4 / 3) : ℝ) ∧
      |epsUOf D P c k| ≤
          ((Cs * ((2 : ℝ) ^ (2 / 3 : ℝ) * (P.ν0 / kTip) ^ (2 / 3 : ℝ)) + C0) +
            (Cs * ((2 : ℝ) ^ (2 / 3 : ℝ) * (P.ν0 / kTip) ^ (2 / 3 : ℝ)) + 1)) * (k : ℝ) ^ (-(1 / 3) : ℝ) :=
  sites_unif_of_cutoff P hc hCs hC0
    (fun k hk => by
      have hk2 : ¬ k ≤ 2 * Nsplit P.toCutoffParams c := by omega
      have hk3 : ¬ k ≤ Nsplit P.toCutoffParams c := by omega
      simp only [uSiteOf, hk3, hk2, ite_false])
    (fun k hk => by
      have hk2 : ¬ k ≤ 2 * Nsplit P.toCutoffParams c := by omega
      simp only [epsUOf, hk2, and_false, ite_false])
    hZ hδ hε

/-- The uniform tail hypothesis from the site data. -/
lemma sites_unif (P : UpperParams) {c : ℝ} (hc : 0 < c) {Cs C0 : ℝ} (hCs : 0 ≤ Cs) (hC0 : 0 ≤ C0)
    (hZ : ∀ k : ℕ, 1 ≤ k → |deltaWKB k| ≤ C0 * (k : ℝ) ^ (-(4 / 3) : ℝ))
    (hδ : ∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hε : ∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) :
    ∀ k : ℕ, 1 < k →
      |uSite P.toCutoffParams c k - uWKB k| ≤
          ((Cs * ((2 : ℝ) ^ (2 / 3 : ℝ) * (P.ν0 / kTip) ^ (2 / 3 : ℝ)) + C0) +
            (Cs * ((2 : ℝ) ^ (2 / 3 : ℝ) * (P.ν0 / kTip) ^ (2 / 3 : ℝ)) + 1)) * (k : ℝ) ^ (-(4 / 3) : ℝ) ∧
      |epsU P c k| ≤
          ((Cs * ((2 : ℝ) ^ (2 / 3 : ℝ) * (P.ν0 / kTip) ^ (2 / 3 : ℝ)) + C0) +
            (Cs * ((2 : ℝ) ^ (2 / 3 : ℝ) * (P.ν0 / kTip) ^ (2 / 3 : ℝ)) + 1)) * (k : ℝ) ^ (-(1 / 3) : ℝ) :=
  sites_unif_of_cutoff P hc hCs hC0
    (fun k hk => by
      have hk2 : ¬ k ≤ 2 * Nsplit P.toCutoffParams c := by omega
      have hk3 : ¬ k ≤ Nsplit P.toCutoffParams c := by omega
      simp only [uSite, hk3, hk2, ite_false])
    (fun k hk => by
      have hk2 : ¬ k ≤ 2 * Nsplit P.toCutoffParams c := by omega
      simp only [epsU, hk2, and_false, ite_false])
    hZ hδ hε

/-- **`E8 (i)` over `D : UpperDatum`**: the uniform envelope of the tapered Airy product. -/
theorem e8iOf (D : OuterStrip.UpperDatum) : E8iOf D := by
  obtain ⟨r0, hr0, hS⟩ := site_dataOf D
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨R, hR, fun P0 hP0 => ?_⟩
  obtain ⟨Cs, hCs, hP⟩ := hRP P0 hP0
  obtain ⟨C0, hC0, hZ⟩ := deltaWKB_le_exists
  obtain ⟨C_rat, hC_rat, hrat⟩ := ratio_one
  have hCs0 : 0 ≤ Cs := by linarith
  have hν := P0.ν0_pos
  have hkt := kTip_pos
  set Kr : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * (P0.ν0 / kTip) ^ (2 / 3 : ℝ) with hKr
  have hKr0 : 0 ≤ Kr := by positivity
  set C_H : ℝ := (Cs * Kr + C0) + (Cs * Kr + 1) with hCH
  have hCH0 : 0 < C_H := by have := mul_nonneg hCs0 hKr0; positivity
  obtain ⟨CG, hCG, hbd⟩ := airyWindowProd_bound_unif 1 le_rfl hCH0 {x : ℝ | |airyZero 1 - x| ≤ 1} hC_rat hrat
  refine ⟨max 1 CG, le_max_left _ _, fun P hPP hRok => ?_⟩
  intro Dv hD
  obtain ⟨c0', hP1c⟩ := hP P hPP hRok Dv hD
  refine ⟨max c0' (max 1 (3 * Dv)), fun c hc d hd => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hcc0, hc1, hc3⟩ := hc
  have hc0 : 0 < c := by linarith
  have hd1 : |d| ≤ 1 := d_le_one hD hc3 hd
  obtain ⟨hδ, hε⟩ := hP1c c hcc0 d hd
  subst hPP
  have hsu := sites_unifOf D P hc0 hCs0 hC0.le (fun k hk => hZ k hk) hδ hε
  intro u
  have hw := hbd (airyZero 1 - d) (by simpa using hd1)
    (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c) hsu u
  have e : (-((2 * ((1 : ℕ) : ℝ) - 1 / 2)) : ℝ) = -(3 / 2) := by norm_num
  rw [e] at hw
  have hW : WtipOf D P c d u = airyWindowProd 1 (airyZero 1 - d)
      (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c) u := rfl
  rw [hW]
  refine hw.trans ?_
  have h1 : CG ≤ max 1 CG := le_max_right _ _
  have h2 : 0 ≤ (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (airyEnv_pos u).le
  calc CG * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u = CG * ((1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) := by ring
    _ ≤ max 1 CG * ((1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) := mul_le_mul_of_nonneg_right h1 h2
    _ = _ := by ring

/-- Virasoro specialisation of `E8iOf`. -/
theorem e8i_of_virasoro (h : E8iOf OuterStrip.virasoroUpperDatum) : E8i := by
  obtain ⟨r0, hr0, hS⟩ := h
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨{ R with ν0max := min R.ν0max (kTip / 10) }, lt_min hR (by positivity), fun P0 hP0 => ?_⟩
  have hok0 : R.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hRP P0 hok0
  obtain ⟨cv, -, hvir⟩ := wtipOf_virasoro_eventually P0 hν
  refine ⟨C, hC, fun P hPP hRok D hD => ?_⟩
  obtain ⟨c0', hP1c⟩ := hP P hPP ⟨hPP ▸ hok0, hRok.2.1, hRok.2.2⟩ D hD
  refine ⟨max c0' cv, fun c hc d hd u => ?_⟩
  have h1 := hP1c c ((le_max_left _ _).trans hc) d hd u
  obtain ⟨-, -, hW, -, -, -⟩ := hvir c ((le_max_right _ _).trans hc)
  simpa only [hW P hPP d] using h1

/-- **`E8 (i)`**: the uniform envelope of the tapered Airy product. -/
theorem e8i : E8i := e8i_of_virasoro (e8iOf OuterStrip.virasoroUpperDatum)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8iOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8iOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8i

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
