module

public import FormalResearch.ModularBootstrap.Integrality.HBIntegerClusters
public import FormalResearch.ModularBootstrap.Integrality.HBIntegerMixture
public import FormalResearch.ModularBootstrap.Mixtures.SingleLevelMixture

/-!
# Cluster-mass equivalents and exponential concentration at the integer HB nodes, positive finite mixtures

`integrality.tex`, Theorem INT-3HB (`int:hb-integer`), last clauses, for a positive finite mixture `M : MixtureData`
in the original parameter `c = n` (the mixture form of `int_hb_integer_clusters_src`).  As in the gap theorem
(`HBIntegerMixture`), the `CommonSource` theorem is applied to `M.rebase.commonSource` at the rebased charge
`c - 12 r_min` and transported back.  The transport has three ingredients:

* the denominators: `cardyV` is the same at the same `t` (`rebase_cardyDensity'`), and `jAiry c t = jAiry (c-Δ) t · q`
  with `q = ((c-Δ)/c)^{1/6} → 1` (`jAiry_eq_mul_ratio`);
* the windows: the Airy windows `shrinkW c z r` and `shrinkW (c-Δ) z r'` are nested for fixed radii `r₁ < r < r₂`
  up to the error `β Δ (8ξ_*+6)/c^{1/3} → 0` (`uAiry_sub_small`); the concentration windows `[B ± e^{-αc}]` are nested
  for `α₁ > α > α₂` (the exponent `α c` against `α (c-Δ)`);
* finiteness: a crossing measure is finite on the windows (`crossing_lt_top_of_bddAbove`), since
  `shrinkW (c-Δ) z r₂ ⊆ (-∞, (c-Δ)(ξ_*+1)²/3]` once `β (c-Δ)^{2/3} ≥ |z - r₂|`.

The limits of the rebased windows are the given limits at every admissible radius, so the squeeze gives the
original limits.  Statements: `int_hb_integer_clusters_mixture` (the same clauses as `int_hb_integer_clusters_src`,
with `M.toSource`, `M.hbB` and the original charge `c n`).

All statements are **proved**; no hypothesis beyond the paper's and those of `int_hb_integer_clusters_src`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.FoldTip

/-- Squeeze for normalised masses in a mixed setting: the mass of `X n` lies between those of `lo n ⊆ X n` and
`X n ⊆ hi n`, and the denominators differ by the factor `q_n → 1`. -/
lemma mass_squeeze {ν : ℕ → Measure ℝ} {X lo hi : ℕ → Set ℝ} {Dn D'n qn : ℕ → ℝ} {ω : ℝ}
    (hX : ∀ᶠ n in atTop, lo n ⊆ X n ∧ X n ⊆ hi n)
    (hfin : ∀ᶠ n in atTop, ν n (hi n) ≠ ⊤)
    (hD' : ∀ᶠ n in atTop, 0 ≤ D'n n)
    (hDq : ∀ᶠ n in atTop, Dn n = D'n n * qn n)
    (hq : Tendsto qn atTop (𝓝 1)) (hqpos : ∀ᶠ n in atTop, 0 < qn n)
    (hlo : Tendsto (fun n => (ν n (lo n)).toReal / D'n n) atTop (𝓝 ω))
    (hhi : Tendsto (fun n => (ν n (hi n)).toReal / D'n n) atTop (𝓝 ω)) :
    Tendsto (fun n => (ν n (X n)).toReal / Dn n) atTop (𝓝 ω) := by
  have hA : Tendsto (fun n => (ν n (lo n)).toReal / D'n n / qn n) atTop (𝓝 ω) := by
    have h := hlo.div hq one_ne_zero
    rw [div_one] at h
    exact h
  have hB : Tendsto (fun n => (ν n (hi n)).toReal / D'n n / qn n) atTop (𝓝 ω) := by
    have h := hhi.div hq one_ne_zero
    rw [div_one] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA hB ?_ ?_
  · filter_upwards [hX, hfin, hD', hDq, hqpos] with n hXn hfn hD0 hDn hqn
    have hsub1 : ν n (lo n) ≤ ν n (X n) := measure_mono hXn.1
    have hsub2 : ν n (X n) ≤ ν n (hi n) := measure_mono hXn.2
    have hXfin : ν n (X n) ≠ ⊤ := ne_top_of_le_ne_top hfn hsub2
    have h1 : (ν n (lo n)).toReal ≤ (ν n (X n)).toReal := ENNReal.toReal_mono hXfin hsub1
    rw [hDn, ← div_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 hD0) hqn.le
  · filter_upwards [hX, hfin, hD', hDq, hqpos] with n hXn hfn hD0 hDn hqn
    have hsub2 : ν n (X n) ≤ ν n (hi n) := measure_mono hXn.2
    have h2 : (ν n (X n)).toReal ≤ (ν n (hi n)).toReal := ENNReal.toReal_mono hfn hsub2
    rw [hDn, ← div_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h2 hD0) hqn.le

/-- A window `shrinkW c z r` lies in `(-∞, c (ξ_*+1)²/3]` once `|z - r| ≤ β c^{2/3}`. -/
lemma shrinkW_subset_Iic {c z r : ℝ} (hc : 0 < c) (hz : |z - r| ≤ betaTip * c ^ ((2 : ℝ) / 3)) :
    shrinkW c z r ⊆ Iic (c * (xiStar + 1) ^ 2 / 3) := by
  intro t ht
  obtain ⟨htpos, hu⟩ := ht
  simp only [mem_Ioo] at hu
  by_contra hcon
  have hlt : c * (xiStar + 1) ^ 2 / 3 < t := not_le.mp hcon
  have hξ : 0 < xiStar := xiStar_pos
  have hsq : (xiStar + 1) ^ 2 < 3 * t / c := by
    rw [lt_div_iff₀ hc]
    linarith
  have hsqrt : xiStar + 1 < √(3 * t / c) := by
    rw [Real.lt_sqrt (by linarith)]
    exact hsq
  have hβc : 0 < betaTip * c ^ ((2 : ℝ) / 3) := mul_pos betaTip_pos (Real.rpow_pos_of_pos hc _)
  have hu' : uAiry c t = -betaTip * (√(3 * t / c) - xiStar) * c ^ ((2 : ℝ) / 3) := rfl
  have hneg := neg_abs_le (z - r)
  have hab := abs_le.mp hz
  have h5 : betaTip * c ^ ((2 : ℝ) / 3) < betaTip * (√(3 * t / c) - xiStar) * c ^ ((2 : ℝ) / 3) := by
    have : 1 < √(3 * t / c) - xiStar := by linarith
    nlinarith
  rw [hu'] at hu
  nlinarith [hu.1, hab.1, hneg]

/-- Eventually the Airy windows at the original and at the rebased charge are nested for fixed radii
`r₁ < r < r₂`, given that the Airy error `β Δ (8 ξ_*+6) / c^{1/3}` is below `min (r - r₁) (r₂ - r)`. -/
lemma shrinkW_sandwich {c Δ z r₁ r r₂ : ℝ} (hΔ : 0 ≤ Δ) (hc2 : 2 * Δ ≤ c) (hc1 : 1 ≤ c - Δ)
    (hA : (|z| + r₂ + 1) / betaTip ≤ (c - Δ) ^ ((2 : ℝ) / 3))
    (hB : (|z| + r₂ + 1) / betaTip ≤ c ^ ((2 : ℝ) / 3))
    (h₁ : r₁ < r) (h₂ : r < r₂)
    (hε : betaTip * Δ * (8 * xiStar + 6) / c ^ ((1 : ℝ) / 3) < min (r - r₁) (r₂ - r)) :
    shrinkW (c - Δ) z r₁ ⊆ shrinkW c z r ∧ shrinkW c z r ⊆ shrinkW (c - Δ) z r₂ := by
  have hm1 : min (r - r₁) (r₂ - r) ≤ r - r₁ := min_le_left _ _
  have hm2 : min (r - r₁) (r₂ - r) ≤ r₂ - r := min_le_right _ _
  constructor
  · rintro t ⟨htpos, hu⟩
    have hu1 : |uAiry (c - Δ) t - z| < r₁ := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hK : |uAiry (c - Δ) t| ≤ |z| + r₂ + 1 := by
      have := abs_lt.mp hu1
      rw [abs_le]
      constructor <;> linarith [neg_abs_le z, le_abs_self z]
    have hb := uAiry_sub_small (c := c) (Δ := Δ) (K := |z| + r₂ + 1) hΔ hc2 hc1 hA hB t (Or.inr hK)
    have he := abs_le.mp hb
    exact ⟨htpos, by linarith [hu.1, he.1], by linarith [hu.2, he.2]⟩
  · rintro t ⟨htpos, hu⟩
    have hu1 : |uAiry c t - z| < r := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hK : |uAiry c t| ≤ |z| + r₂ + 1 := by
      have := abs_lt.mp hu1
      rw [abs_le]
      constructor <;> linarith [neg_abs_le z, le_abs_self z]
    have hb := uAiry_sub_small (c := c) (Δ := Δ) (K := |z| + r₂ + 1) hΔ hc2 hc1 hA hB t (Or.inl hK)
    have he := abs_le.mp hb
    exact ⟨htpos, by linarith [hu.1, he.1], by linarith [hu.2, he.2]⟩

/-- Exponent sandwich: for `α₂ < α < α₁`, eventually `α c ≤ α₁ (c - Δ)` and `α₂ (c - Δ) ≤ α c`. -/
lemma exp_sandwich_eventually {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) {α α₁ α₂ Δ : ℝ}
    (h₁ : α < α₁) (h₂ : α₂ < α) :
    ∀ᶠ n in atTop, α * c n ≤ α₁ * (c n - Δ) ∧ α₂ * (c n - Δ) ≤ α * c n := by
  have hA := (hc.const_mul_atTop (sub_pos.mpr h₁)).eventually_ge_atTop (α₁ * Δ)
  have hB := (hc.const_mul_atTop (sub_pos.mpr h₂)).eventually_ge_atTop (-(α₂ * Δ))
  filter_upwards [hA, hB] with n hAn hBn
  constructor <;> nlinarith [hAn, hBn]

/-- The ratio `((c - Δ)/c)^{1/6}` tends to `1`. -/
lemma ratio_pow_tendsto {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) {Δ : ℝ} :
    Tendsto (fun n => ((c n - Δ) / c n) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n => (c n - Δ) / c n) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n => 1 - Δ / c n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hc)
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hc.eventually_gt_atTop 0] with n hn
    field_simp
  have h3 := h1.rpow_const (p := (1 : ℝ) / 6) (Or.inr (by norm_num))
  simpa using h3

/-- The Airy error `β Δ (8 ξ_*+6)/c^{1/3}` tends to `0`. -/
lemma airy_err_tendsto {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) (Δ : ℝ) :
    Tendsto (fun n => betaTip * Δ * (8 * xiStar + 6) / c n ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num)).comp hc)

/-- Transport of a fixed-radius Airy window limit from the rebased charge `c - Δ` to `c`. -/
lemma shrink_transfer {ν : ℕ → Measure ℝ} {c Dn D'n : ℕ → ℝ} {Δ z r r₁ r₂ ω : ℝ}
    (hc : Tendsto c atTop atTop) (hΔ : 0 ≤ Δ) (h₁ : r₁ < r) (h₂ : r < r₂)
    (hfin : ∀ᶠ n in atTop, ν n (shrinkW (c n - Δ) z r₂) ≠ ⊤)
    (hD' : ∀ᶠ n in atTop, 0 ≤ D'n n)
    (hDq : ∀ᶠ n in atTop, Dn n = D'n n * ((c n - Δ) / c n) ^ ((1 : ℝ) / 6))
    (hlo : Tendsto (fun n => (ν n (shrinkW (c n - Δ) z r₁)).toReal / D'n n) atTop (𝓝 ω))
    (hhi : Tendsto (fun n => (ν n (shrinkW (c n - Δ) z r₂)).toReal / D'n n) atTop (𝓝 ω)) :
    Tendsto (fun n => (ν n (shrinkW (c n) z r)).toReal / Dn n) atTop (𝓝 ω) := by
  have hcΔ : Tendsto (fun n => c n - Δ) atTop atTop := (tendsto_sub_const_atTop Δ).comp hc
  have hmin : 0 < min (r - r₁) (r₂ - r) := lt_min (by linarith) (by linarith)
  have hsmall := (tendsto_order.1 (airy_err_tendsto hc Δ)).2 _ hmin
  have hpow2 : Tendsto (fun n => c n ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hc
  have hpow2' : Tendsto (fun n => (c n - Δ) ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hcΔ
  have hX : ∀ᶠ n in atTop, shrinkW (c n - Δ) z r₁ ⊆ shrinkW (c n) z r ∧
      shrinkW (c n) z r ⊆ shrinkW (c n - Δ) z r₂ := by
    filter_upwards [hc.eventually_ge_atTop (2 * Δ), hcΔ.eventually_ge_atTop 1,
      hpow2'.eventually_ge_atTop ((|z| + r₂ + 1) / betaTip),
      hpow2.eventually_ge_atTop ((|z| + r₂ + 1) / betaTip), hsmall] with n h1 h2 h3 h4 h5
    exact shrinkW_sandwich hΔ h1 h2 h3 h4 h₁ h₂ h5
  have hq : Tendsto (fun n => ((c n - Δ) / c n) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) := ratio_pow_tendsto hc
  have hqpos : ∀ᶠ n in atTop, 0 < ((c n - Δ) / c n) ^ ((1 : ℝ) / 6) := by
    filter_upwards [hc.eventually_gt_atTop 0, hcΔ.eventually_gt_atTop 0] with n hn hn'
    exact Real.rpow_pos_of_pos (div_pos hn' hn) _
  exact mass_squeeze hX hfin hD' hDq hq hqpos hlo hhi

/-- Transport of a concentration-window limit: the windows `[B ± e^{-α c}]` are nested between those of radii
`e^{-α₁(c-Δ)}` and `e^{-α₂(c-Δ)}` for `α₂ < α < α₁`. -/
lemma icc_transfer {ν : ℕ → Measure ℝ} {c B Dn D'n : ℕ → ℝ} {Δ α α₁ α₂ ω : ℝ}
    (hc : Tendsto c atTop atTop) (hα₁ : α < α₁) (hα₂ : α₂ < α)
    (hfin : ∀ᶠ n in atTop, ν n (Icc (B n - Real.exp (-(α₂ * (c n - Δ))))
      (B n + Real.exp (-(α₂ * (c n - Δ))))) ≠ ⊤)
    (hD' : ∀ᶠ n in atTop, 0 ≤ D'n n)
    (hDq : ∀ᶠ n in atTop, Dn n = D'n n * ((c n - Δ) / c n) ^ ((1 : ℝ) / 6))
    (hlo : Tendsto (fun n => (ν n (Icc (B n - Real.exp (-(α₁ * (c n - Δ))))
      (B n + Real.exp (-(α₁ * (c n - Δ)))))).toReal / D'n n) atTop (𝓝 ω))
    (hhi : Tendsto (fun n => (ν n (Icc (B n - Real.exp (-(α₂ * (c n - Δ))))
      (B n + Real.exp (-(α₂ * (c n - Δ)))))).toReal / D'n n) atTop (𝓝 ω)) :
    Tendsto (fun n => (ν n (Icc (B n - Real.exp (-(α * c n))) (B n + Real.exp (-(α * c n))))).toReal /
      Dn n) atTop (𝓝 ω) := by
  have hX : ∀ᶠ n in atTop, Icc (B n - Real.exp (-(α₁ * (c n - Δ)))) (B n + Real.exp (-(α₁ * (c n - Δ)))) ⊆
      Icc (B n - Real.exp (-(α * c n))) (B n + Real.exp (-(α * c n))) ∧
      Icc (B n - Real.exp (-(α * c n))) (B n + Real.exp (-(α * c n))) ⊆
      Icc (B n - Real.exp (-(α₂ * (c n - Δ)))) (B n + Real.exp (-(α₂ * (c n - Δ)))) := by
    filter_upwards [exp_sandwich_eventually (Δ := Δ) hc hα₁ hα₂] with n hn
    have e1 : Real.exp (-(α₁ * (c n - Δ))) ≤ Real.exp (-(α * c n)) :=
      Real.exp_le_exp.2 (by linarith [hn.1])
    have e2 : Real.exp (-(α * c n)) ≤ Real.exp (-(α₂ * (c n - Δ))) :=
      Real.exp_le_exp.2 (by linarith [hn.2])
    exact ⟨Icc_subset_Icc (by linarith) (by linarith), Icc_subset_Icc (by linarith) (by linarith)⟩
  have hq : Tendsto (fun n => ((c n - Δ) / c n) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) := ratio_pow_tendsto hc
  have hqpos : ∀ᶠ n in atTop, 0 < ((c n - Δ) / c n) ^ ((1 : ℝ) / 6) := by
    have hcΔ : Tendsto (fun n => c n - Δ) atTop atTop := (tendsto_sub_const_atTop Δ).comp hc
    filter_upwards [hc.eventually_gt_atTop 0, hcΔ.eventually_gt_atTop 0] with n hn hn'
    exact Real.rpow_pos_of_pos (div_pos hn' hn) _
  exact mass_squeeze hX hfin hD' hDq hq hqpos hlo hhi

/-- Eventually the centre of a Airy-window sequence is positive when its Airy coordinate tends to a finite limit. -/
lemma pos_of_uAiry_tendsto {c t : ℕ → ℝ} (hc : Tendsto c atTop atTop) {z : ℝ}
    (h : Tendsto (fun n => uAiry (c n) (t n)) atTop (𝓝 z)) : ∀ᶠ n in atTop, 0 < t n := by
  have hbd : ∀ᶠ n in atTop, |uAiry (c n) (t n)| ≤ |z| + 1 := by
    filter_upwards [h.eventually (Metric.ball_mem_nhds z one_pos)] with n hn
    rw [Real.dist_eq] at hn
    have := abs_sub_abs_le_abs_sub (uAiry (c n) (t n)) z
    linarith
  have hbig : ∀ᶠ n in atTop, |z| + 1 < betaTip * xiStar * c n ^ ((2 : ℝ) / 3) := by
    have h2 : Tendsto (fun n => betaTip * xiStar * c n ^ ((2 : ℝ) / 3)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num)).comp hc).const_mul_atTop (mul_pos betaTip_pos xiStar_pos)
    exact h2.eventually_gt_atTop _
  filter_upwards [hc.eventually_gt_atTop 0, hbd, hbig] with n hcn hbdn hbign
  by_contra hneg
  push Not at hneg
  have hs0 : √(3 * t n / c n) = 0 := Real.sqrt_eq_zero'.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hcn.le)
  have hu : uAiry (c n) (t n) = betaTip * xiStar * c n ^ ((2 : ℝ) / 3) := by
    unfold uAiry; rw [hs0]; ring
  rw [hu, abs_of_pos (mul_pos (mul_pos betaTip_pos xiStar_pos) (Real.rpow_pos_of_pos hcn _))] at hbdn
  linarith


/-- Eventual bound `x ≤ β (c n)^{2/3}`. -/
lemma eventually_le_beta_pow {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) (x : ℝ) :
    ∀ᶠ n in atTop, x ≤ betaTip * c n ^ ((2 : ℝ) / 3) :=
  (((tendsto_rpow_atTop (by norm_num)).comp hc).const_mul_atTop betaTip_pos).eventually_ge_atTop x

/-- A function `a n → ... → z` of the Airy coordinate is eventually bounded by `|z| + 1`. -/
lemma uAiry_abs_eventually {c t : ℕ → ℝ} {z : ℝ} (h : Tendsto (fun n => uAiry (c n) (t n)) atTop (𝓝 z)) :
    ∀ᶠ n in atTop, |uAiry (c n) (t n)| ≤ |z| + 1 := by
  filter_upwards [h.eventually (Metric.ball_mem_nhds z one_pos)] with n hn
  rw [Real.dist_eq] at hn
  have := abs_sub_abs_le_abs_sub (uAiry (c n) (t n)) z
  linarith

/-- Transport of an Airy coordinate limit from the rebased charge `c - Δ` to `c` (same centre `t`). -/
lemma uAiry_transfer {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) {Δ : ℝ} (hΔ : 0 ≤ Δ) {t : ℕ → ℝ} {z : ℝ}
    (h : Tendsto (fun n => uAiry (c n - Δ) (t n)) atTop (𝓝 z)) :
    Tendsto (fun n => uAiry (c n) (t n)) atTop (𝓝 z) := by
  have hcΔ : Tendsto (fun n => c n - Δ) atTop atTop := (tendsto_sub_const_atTop Δ).comp hc
  have hbd := uAiry_abs_eventually (c := fun n => c n - Δ) h
  have hpowc : ∀ᶠ n in atTop, (|z| + 1) / betaTip ≤ c n ^ ((2 : ℝ) / 3) :=
    ((tendsto_rpow_atTop (by norm_num)).comp hc).eventually_ge_atTop _
  have hpowcΔ : ∀ᶠ n in atTop, (|z| + 1) / betaTip ≤ (c n - Δ) ^ ((2 : ℝ) / 3) :=
    ((tendsto_rpow_atTop (by norm_num)).comp hcΔ).eventually_ge_atTop _
  have hd : Tendsto (fun n => uAiry (c n) (t n) - uAiry (c n - Δ) (t n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (airy_err_tendsto hc Δ)
    filter_upwards [hc.eventually_ge_atTop (2 * Δ), hcΔ.eventually_ge_atTop 1, hpowcΔ, hpowc, hbd]
      with n h1 h2 h3 h4 h5
    rw [Real.norm_eq_abs]
    exact uAiry_sub_small hΔ h1 h2 h3 h4 (t n) (Or.inr h5)
  have h3 := h.add hd
  rw [add_zero] at h3
  exact Tendsto.congr (fun n => by ring) h3

/-- Eventual positivity of the rebased-or-not Airy centre `t` whose Airy coordinate is bounded. -/
lemma pos_of_uAiry_tendsto' {c t : ℕ → ℝ} (hc : Tendsto c atTop atTop) {z : ℝ}
    (h : Tendsto (fun n => uAiry (c n) (t n)) atTop (𝓝 z)) : ∀ᶠ n in atTop, 0 < t n :=
  pos_of_uAiry_tendsto hc h

/-- `cardyV` at the original charge equals `cardyV` of the rebased mixture at `c - 12 r_min`, at every `t`. -/
lemma cardyV_rebase_eq (M : MixtureData) (c t : ℝ) :
    M.toSource.cardyV (c / 12) t = M.rebase.toSource.cardyV ((c - 12 * M.rmin) / 12) t := by
  have h := M.rebase_cardyDensity' c t
  unfold ShiftSource.cardyDensity at h
  exact (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h).symm

/-- `jAiry` is non-negative for `c > 0`, `t ≥ 0`. -/
lemma jAiry_nonneg' {c t : ℝ} (hc : 0 < c) (_ht : 0 ≤ t) : 0 ≤ jAiry c t := by
  unfold jAiry
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hc.le _))
    (mul_nonneg (by norm_num) betaTip_pos.le)

/-- The denominators of the original and of the rebased window normalisation differ by `((c-Δ)/c)^{1/6}`. -/
lemma den_rebase (M : MixtureData) {c t : ℝ} (hc : 0 < c) (hc' : 0 < c - 12 * M.rmin) :
    2 * Real.pi * M.toSource.cardyV (c / 12) t * jAiry c t =
      2 * Real.pi * M.rebase.toSource.cardyV ((c - 12 * M.rmin) / 12) t * jAiry (c - 12 * M.rmin) t *
        ((c - 12 * M.rmin) / c) ^ ((1 : ℝ) / 6) := by
  rw [cardyV_rebase_eq, jAiry_eq_mul_ratio hc' hc t]
  ring

/-- The integer threshold of the rebased mixture at `c - 12 r_min` is the original one. -/
lemma hbIntThreshold_rebase (M : MixtureData) {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0) (D : ShellHBData)
    (F : HBSiteFamily D) (c : ℝ) :
    hbIntThreshold (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg) (c - 12 * M.rmin) =
      M.hbIntThreshold D F c := by
  unfold FormalResearch.ModularBootstrap.Mixtures.MixtureData.hbIntThreshold hbIntThreshold
  rw [HBSiteFamily.rebase_s_sub]
  exact FormalResearch.ModularBootstrap.Mixtures.MixtureData.rebase_constrainedIntThresholdS M c _

/-- The prescribed-site threshold `B_n` of the mixture is eventually positive. -/
lemma hbB_pos_eventually (M : MixtureData) {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0) (D : ShellHBData)
    (F : HBSiteFamily D) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ∀ᶠ n in atTop, 0 < M.hbB D F (c n) := by
  obtain ⟨C₁, h⟩ := hb_integer_gap_core (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg)
  have h' := hc.eventually ((tendsto_sub_const_atTop (12 * M.rmin)).eventually h)
  filter_upwards [h'] with n hn
  obtain ⟨-, hpos, hle, -, -⟩ := hn
  rw [← M.hbB_rebase hi₀ D F (c n)]
  exact lt_of_lt_of_le hpos hle

/-- The exact positivity of `2π V J` at a non-negative centre, in the rebased normalisation. -/
lemma den_nonneg_rebase (M : MixtureData) {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0) {c t : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) (ht : ∀ᶠ n in atTop, 0 ≤ t n) :
    ∀ᶠ n in atTop, 0 ≤ 2 * Real.pi * M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) (t n) *
      jAiry (c n - 12 * M.rmin) (t n) := by
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop := (tendsto_sub_const_atTop _).comp hc
  filter_upwards [hc'.eventually_ge_atTop ((M.rebase.commonSource hi₀).a₀ * 12), hc'.eventually_gt_atTop 0, ht]
    with n h1 h2 h3
  have hA : (M.rebase.commonSource hi₀).a₀ ≤ (c n - 12 * M.rmin) / 12 := by linarith
  have hV : 0 ≤ M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) (t n) :=
    ((M.rebase.commonSource hi₀).at_ hA).nonneg_V h3
  exact mul_nonneg (mul_nonneg (by positivity) hV) (jAiry_nonneg' h2 h3)

/-- The mixture analogue of `HBIntClusterClaim`: the same clauses with the original charge `c n`, the mixture's own
amplitude `M.toSource` and the original threshold `M.hbB D F (c n)`. -/
def HBIntClusterClaimMix (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) (c : ℕ → ℝ)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (ν : ℕ → Measure ℝ) : Prop :=
  (∀ k : Fin CD.K, CD.z k = D.tm → ∀ r : ℝ, 0 < r → CD.a < D.tm - r → D.tm + r < CD.b →
    (∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|) →
      Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
          (2 * Real.pi * M.toSource.cardyV (c n / 12) (M.hbB D F (c n)) * jAiry (c n) (M.hbB D F (c n))))
        atTop (𝓝 (CD.ω k)) ∧
      ∀ α : ℝ, 0 < α → α < intL →
        Tendsto (fun n => (ν n (Icc (M.hbB D F (c n) - Real.exp (-(α * c n)))
            (M.hbB D F (c n) + Real.exp (-(α * c n))))).toReal /
          (2 * Real.pi * M.toSource.cardyV (c n / 12) (M.hbB D F (c n)) * jAiry (c n) (M.hbB D F (c n))))
        atTop (𝓝 (CD.ω k))) ∧
  (∀ k : Fin CD.K, CD.z k ∉ D.S → ∃ tStar : ℕ → ℝ,
    Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) ∧
    ∀ r : ℝ, 0 < r → CD.a < CD.z k - r → CD.z k + r < CD.b →
      (∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|) →
        Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
            (2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
          atTop (𝓝 (CD.ω k)) ∧
        ∀ α : ℝ, 0 < α → 2 * α < intL →
          Tendsto (fun n => (ν n (Icc (tStar n - Real.exp (-(α * c n))) (tStar n + Real.exp (-(α * c n))))).toReal /
            (2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
          atTop (𝓝 (CD.ω k)))

/-- Two admissible radii around a radius at which the admissibility conditions hold (an open set of conditions). -/
lemma exists_radii {P : ℝ → Prop} {r : ℝ} (hr : 0 < r) (hP : ∀ᶠ s in 𝓝 r, P s) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r ∧ r < r₂ ∧ P r₁ ∧ P r₂ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hP
  have hδpos : 0 < min ε r / 2 := div_pos (lt_min hε hr) two_pos
  have hδε : min ε r / 2 < ε := by linarith [min_le_left ε r]
  have hδr : min ε r / 2 < r := by linarith [min_le_right ε r]
  refine ⟨r - min ε r / 2, r + min ε r / 2, by linarith, by linarith, by linarith, hball ?_, hball ?_⟩
  · rw [Real.dist_eq, show r - min ε r / 2 - r = -(min ε r / 2) by ring, abs_neg, abs_of_pos hδpos]
    exact hδε
  · rw [Real.dist_eq, show r + min ε r / 2 - r = min ε r / 2 by ring, abs_of_pos hδpos]
    exact hδε

/-- Finiteness of the rebased window at the upper radius, from the crossing measure. -/
lemma shrink_top_ne {src : ShiftSource} {a : ℝ} (meas : SourceCrossingMeasure src a) {c z r : ℝ}
    (hc : 0 < c) (hz : |z - r| ≤ betaTip * c ^ ((2 : ℝ) / 3)) :
    meas.ν (shrinkW c z r) ≠ ⊤ :=
  ne_top_of_lt (crossing_lt_top_of_bddAbove src a meas (R := c * (xiStar + 1) ^ 2 / 3) (fun _ ht => shrinkW_subset_Iic hc hz ht))

/-- Finiteness of a concentration window `[B ± e]` with `e ≤ 1`. -/
lemma icc_top_ne {src : ShiftSource} {a : ℝ} (meas : SourceCrossingMeasure src a) {B e : ℝ} (he : e ≤ 1) :
    meas.ν (Icc (B - e) (B + e)) ≠ ⊤ :=
  ne_top_of_lt (crossing_lt_top_of_bddAbove src a meas (R := B + 1) (fun t ht => ht.2.trans (by linarith)))


/-- **Theorem INT-3HB, cluster-mass equivalents and exponential concentration, positive finite mixtures**
(`int:hb-integer`, original parameter `c = n`).  The clauses of `int_hb_integer_clusters_src`, with `M.toSource`,
`M.hbB D F (c n)` and the original charge; `ν n` are integer-degeneracy crossing measures carried by
`{prescribed sites} ∪ [M.hbIntThreshold, ∞)` (the integer optimisers, by `int_hb_integer_optimiser_mixture`). -/
theorem int_hb_integer_clusters_mixture (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D))
    (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      IsIntegerCounting meas.ν ∧ meas.ν (hbSiteSet D (F.s (c n)) ∪ Ici (M.hbIntThreshold D F (c n)))ᶜ = 0) :
    HBIntClusterClaimMix M D F c CD ν := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hΔ : 0 ≤ 12 * M.rmin := by have := M.rmin_nonneg; positivity
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    (tendsto_sub_const_atTop (12 * M.rmin)).comp hc
  have hν' : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure (M.rebase.commonSource hi₀).src
      ((c n - 12 * M.rmin) / 12), ν n = meas.ν ∧ IsIntegerCounting meas.ν ∧
      meas.ν (hbSiteSet D ((F.rebase M.rmin_nonneg).s (c n - 12 * M.rmin)) ∪
        Ici (hbIntThreshold (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg) (c n - 12 * M.rmin)))ᶜ = 0 := by
    filter_upwards [hν] with n hn
    obtain ⟨meas, hνn, hint, hsupp⟩ := hn
    refine ⟨M.crossingRebaseAt meas, hνn, hint, ?_⟩
    rw [HBSiteFamily.rebase_s_sub, hbIntThreshold_rebase M hi₀ D F (c n)]
    exact hsupp
  have hR := int_hb_integer_clusters_src (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg) hc' K hK
    ha_lo ha_hi hb CD hCD hν'
  unfold HBIntClusterClaim at hR
  obtain ⟨hR1, hR2⟩ := hR
  have hBrw : ∀ n, (F.rebase M.rmin_nonneg).B (M.rebase.commonSource hi₀) (c n - 12 * M.rmin) =
      M.hbB D F (c n) := fun n => M.hbB_rebase hi₀ D F (c n)
  simp only [hBrw] at hR1 hR2
  have hBpos := hbB_pos_eventually M hi₀ D F hc
  have hBnn : ∀ᶠ n in atTop, 0 ≤ M.hbB D F (c n) := hBpos.mono fun n h => h.le
  have hcpos : ∀ᶠ n in atTop, 0 < c n := hc.eventually_gt_atTop 0
  have hc'pos : ∀ᶠ n in atTop, 0 < c n - 12 * M.rmin := hc'.eventually_gt_atTop 0
  have hc'nn : ∀ᶠ n in atTop, 0 ≤ c n - 12 * M.rmin := hc'pos.mono fun n h => h.le
  refine ⟨fun k hk r hr hra hrb hj => ?_, fun k hk => ?_⟩
  · -- clause (I): terminal node
    have hopen : ∀ᶠ s in 𝓝 r, (CD.a < D.tm - s ∧ D.tm + s < CD.b ∧
        ∀ j : Fin CD.K, CD.z j ≠ D.tm → s < |CD.z j - D.tm|) := by
      refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
      · exact continuousAt_const.eventually_lt ((continuous_const.sub continuous_id).continuousAt) hra
      · exact ((continuous_const.add continuous_id).continuousAt).eventually_lt continuousAt_const hrb
      · refine Filter.eventually_all.2 fun j => ?_
        by_cases hz : CD.z j ≠ D.tm
        · exact ((continuous_id.continuousAt).eventually_lt continuousAt_const (hj j hz)).mono
            fun s hs => fun _ => hs
        · exact Filter.Eventually.of_forall fun s h => absurd h hz
    obtain ⟨r₁, r₂, hr₁, hr₁r, hrr₂, hP₁, hP₂⟩ := exists_radii hr hopen
    have hfin : ∀ᶠ n in atTop, ν n (shrinkW (c n - 12 * M.rmin) (CD.z k) r₂) ≠ ⊤ := by
      filter_upwards [hν', hc'pos, eventually_le_beta_pow hc' (|CD.z k - r₂|)] with n ⟨meas, hνn, _, _⟩ hpos hbnd
      rw [hνn]
      exact shrink_top_ne meas hpos hbnd
    have hD'0 := den_nonneg_rebase M hi₀ hc hBnn
    have hDq : ∀ᶠ n in atTop, 2 * Real.pi * M.toSource.cardyV (c n / 12) (M.hbB D F (c n)) *
        jAiry (c n) (M.hbB D F (c n)) = 2 * Real.pi * M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12)
          (M.hbB D F (c n)) * jAiry (c n - 12 * M.rmin) (M.hbB D F (c n)) *
          ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6) := by
      filter_upwards [hcpos, hc'pos] with n h1 h2
      exact den_rebase M h1 h2
    have hlo := (hR1 k hk r₁ hr₁ hP₁.1 hP₁.2.1 hP₁.2.2).1
    have hhi := (hR1 k hk r₂ (by linarith) hP₂.1 hP₂.2.1 hP₂.2.2).1
    have hfix := shrink_transfer (Dn := fun n => 2 * Real.pi * M.toSource.cardyV (c n / 12) (M.hbB D F (c n)) *
        jAiry (c n) (M.hbB D F (c n)))
      (D'n := fun n => 2 * Real.pi * M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) (M.hbB D F (c n)) *
        jAiry (c n - 12 * M.rmin) (M.hbB D F (c n))) hc hΔ hr₁r hrr₂ hfin hD'0 hDq hlo hhi
    refine ⟨hfix, fun α hα hαL => ?_⟩
    have hα1 : 0 < (α + intL) / 2 := by linarith [intL_pos]
    have hα1L : (α + intL) / 2 < intL := by linarith
    have hα2 : 0 < α / 2 := by linarith
    have hα2L : α / 2 < intL := by linarith [intL_pos]
    have hlo_α := (hR1 k hk r hr hra hrb hj).2 ((α + intL) / 2) hα1 hα1L
    have hhi_α := (hR1 k hk r hr hra hrb hj).2 (α / 2) hα2 hα2L
    have hfinα : ∀ᶠ n in atTop, ν n (Icc (M.hbB D F (c n) - Real.exp (-(α / 2 * (c n - 12 * M.rmin))))
        (M.hbB D F (c n) + Real.exp (-(α / 2 * (c n - 12 * M.rmin))))) ≠ ⊤ := by
      filter_upwards [hν', hc'nn] with n ⟨meas, hνn, _, _⟩ hnn
      rw [hνn]
      refine icc_top_ne meas (B := M.hbB D F (c n)) (Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg hα2.le hnn)))
    exact icc_transfer (B := fun n => M.hbB D F (c n))
      (Dn := fun n => 2 * Real.pi * M.toSource.cardyV (c n / 12) (M.hbB D F (c n)) *
        jAiry (c n) (M.hbB D F (c n)))
      (D'n := fun n => 2 * Real.pi * M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) (M.hbB D F (c n)) *
        jAiry (c n - 12 * M.rmin) (M.hbB D F (c n))) hc (by linarith) (by linarith) hfinα hD'0 hDq hlo_α hhi_α
  · -- clause (II): subsequent nodes
    obtain ⟨t', ht'lim, hpart⟩ := hR2 k hk
    have ht'pos : ∀ᶠ n in atTop, 0 < t' n := pos_of_uAiry_tendsto hc' ht'lim
    have ht'nn : ∀ᶠ n in atTop, 0 ≤ t' n := ht'pos.mono fun n h => h.le
    refine ⟨t', uAiry_transfer hc hΔ ht'lim, fun r hr hra hrb hj => ?_⟩
    have hopen : ∀ᶠ s in 𝓝 r, (CD.a < CD.z k - s ∧ CD.z k + s < CD.b ∧
        ∀ j : Fin CD.K, j ≠ k → s < |CD.z j - CD.z k|) := by
      refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
      · exact continuousAt_const.eventually_lt ((continuous_const.sub continuous_id).continuousAt) hra
      · exact ((continuous_const.add continuous_id).continuousAt).eventually_lt continuousAt_const hrb
      · refine Filter.eventually_all.2 fun j => ?_
        by_cases hjk : j ≠ k
        · exact ((continuous_id.continuousAt).eventually_lt continuousAt_const (hj j hjk)).mono
            fun s hs => fun _ => hs
        · exact Filter.Eventually.of_forall fun s h => absurd h hjk
    obtain ⟨r₁, r₂, hr₁, hr₁r, hrr₂, hP₁, hP₂⟩ := exists_radii hr hopen
    have hfin : ∀ᶠ n in atTop, ν n (shrinkW (c n - 12 * M.rmin) (CD.z k) r₂) ≠ ⊤ := by
      filter_upwards [hν', hc'pos, eventually_le_beta_pow hc' (|CD.z k - r₂|)] with n ⟨meas, hνn, _, _⟩ hpos hbnd
      rw [hνn]
      exact shrink_top_ne meas hpos hbnd
    have hD'0 := den_nonneg_rebase M hi₀ hc ht'nn
    have hDq : ∀ᶠ n in atTop, 2 * Real.pi * M.toSource.cardyV (c n / 12) (t' n) * jAiry (c n) (t' n) =
        2 * Real.pi * M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) (t' n) *
          jAiry (c n - 12 * M.rmin) (t' n) * ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6) := by
      filter_upwards [hcpos, hc'pos] with n h1 h2
      exact den_rebase M h1 h2
    have hlo := (hpart r₁ hr₁ hP₁.1 hP₁.2.1 hP₁.2.2).1
    have hhi := (hpart r₂ (by linarith) hP₂.1 hP₂.2.1 hP₂.2.2).1
    have hfix := shrink_transfer (Dn := fun n => 2 * Real.pi * M.toSource.cardyV (c n / 12) (t' n) *
        jAiry (c n) (t' n))
      (D'n := fun n => 2 * Real.pi * M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) (t' n) *
        jAiry (c n - 12 * M.rmin) (t' n)) hc hΔ hr₁r hrr₂ hfin hD'0 hDq hlo hhi
    refine ⟨hfix, fun α hα hα2L => ?_⟩
    have hα₁ : 0 < (α + intL / 2) / 2 := by linarith [intL_pos]
    have hα₁lt : α < (α + intL / 2) / 2 := by linarith
    have hα₁2 : 2 * ((α + intL / 2) / 2) < intL := by linarith
    have hα₂ : 0 < α / 2 := by linarith
    have hα₂2 : 2 * (α / 2) < intL := by linarith
    have hlo_α := (hpart r hr hra hrb hj).2 ((α + intL / 2) / 2) hα₁ hα₁2
    have hhi_α := (hpart r hr hra hrb hj).2 (α / 2) hα₂ hα₂2
    have hfinα : ∀ᶠ n in atTop, ν n (Icc (t' n - Real.exp (-(α / 2 * (c n - 12 * M.rmin))))
        (t' n + Real.exp (-(α / 2 * (c n - 12 * M.rmin))))) ≠ ⊤ := by
      filter_upwards [hν', hc'nn] with n ⟨meas, hνn, _, _⟩ hnn
      rw [hνn]
      refine icc_top_ne meas (B := t' n) (Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg hα₂.le hnn)))
    exact icc_transfer (B := t')
      (Dn := fun n => 2 * Real.pi * M.toSource.cardyV (c n / 12) (t' n) * jAiry (c n) (t' n))
      (D'n := fun n => 2 * Real.pi * M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) (t' n) *
        jAiry (c n - 12 * M.rmin) (t' n)) hc hα₁lt (by linarith) hfinα hD'0 hDq hlo_α hhi_α

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_integer_clusters_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_integer_clusters_mixture

end FormalResearch.ModularBootstrap.Integrality
