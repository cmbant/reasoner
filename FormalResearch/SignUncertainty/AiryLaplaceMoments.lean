module

public import FormalResearch.SignUncertainty.CeCanonicalDefs
public import FormalResearch.SignUncertainty.ShellLaplaceZeros

/-!
# Laplace Transform Continuity and Moment-Improved Zero Multiplicity (`lem:airy-laplace-general` (1))

Source: `CFT/sign_uncertainty/paper/ce_radius.tex` (`lem:airy-laplace-general` (1)) and
`ce_airy_lp_proofs.tex` (`lem:airy-even-node-obstruction`, lines 746–775).

* `laplaceL_continuousOn_Ici`, `integral_nonneg_of_laplaceL_pos_nonneg`: continuity of
  `L_g(y) = ∫ g(u) e^{yu} du` on `[0, ∞)` for integrable `g` with `HasPolyLeftAiryRightBound g`.
* `laplace_zero_multiplicity_le_of_moments`, `airyLaplace_zero_multiplicity_le_of_moments`,
  `laplaceC_zero_analyticOrder_le_of_moments`: if `(∏_{t ∈ L} (u - t)) g(u) ≥ 0` (strictly
  positive somewhere) and `∫ u^ℓ g(u) du = 0` for `0 ≤ ℓ ≤ M`, then `M + 1 ≤ L.length` and the
  total multiplicity of positive zeros of `L_g` (and `airyLaplace g`, and `analyticOrderNatAt` of
  `laplaceC g`) is at most `L.length - (M + 1)`.
-/

@[expose] public section

open Complex Polynomial MeasureTheory Filter Topology Metric Set intervalIntegral
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.Special

/-! ### Part 1: Continuity of `laplaceL` on `[0, ∞)` -/

/-- Continuity of `laplaceL g` on `[0, ∞)` for an integrable function with `HasPolyLeftAiryRightBound g`. -/
theorem laplaceL_continuousOn_Ici {g : ℝ → ℝ} (hg : HasPolyLeftAiryRightBound g)
    (hgi : Integrable g) : ContinuousOn (laplaceL g) (Ici 0) := by
  -- Show continuity on `Icc 0 Y` for every `Y > 0`.
  have hIcc : ∀ Y : ℝ, 0 < Y → ContinuousOn (laplaceL g) (Icc 0 Y) := by
    intro Y hY
    obtain ⟨hgc, -, ⟨C₂, ν, hC₂, hright⟩⟩ := hg
    let bound : ℝ → ℝ := fun u =>
      if u ≤ 0 then |g u| else C₂ * (1 + |u|) ^ ν * airyEnv (u : ℂ) * Real.exp (Y * u)
    have hbound_int : Integrable bound := by
      have hleft : IntegrableOn bound (Iic 0) :=
        (hgi.norm.integrableOn (s := Iic 0)).congr_fun
          (fun u hu => by
            have hu' : u ≤ 0 := mem_Iic.mp hu
            simp only [bound, hu', ite_true, Real.norm_eq_abs]) measurableSet_Iic
      have hright_int : IntegrableOn bound (Ioi 0) :=
        ((integrableOn_airyEnv_Ici C₂ ν Y 0 hC₂).mono_set Ioi_subset_Ici_self).congr_fun
          (fun u hu => by
            have hnot : ¬(u ≤ 0) := not_le.mpr (mem_Ioi.mp hu)
            simp only [bound, hnot, ite_false]) measurableSet_Ioi
      have hunion : Iic (0 : ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
      rw [← integrableOn_univ, ← hunion]
      exact hleft.union hright_int
    refine continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · intro y _
      exact (hgc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · intro y hy
      refine Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      dsimp [bound]
      by_cases hu : u ≤ 0
      · simp only [hu, ite_true]
        have hexp : Real.exp (y * u) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hy.1 hu)
        exact mul_le_of_le_one_right (abs_nonneg _) hexp
      · simp only [hu, ite_false]
        have hu0 : 0 < u := not_le.mp hu
        have hr := hright u hu0.le
        rw [abs_of_pos hu0]
        have hexp : Real.exp (y * u) ≤ Real.exp (Y * u) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hy.2 hu0.le)
        exact mul_le_mul hr hexp (Real.exp_pos _).le (by
          have : 0 ≤ (1 + u) ^ ν := Real.rpow_nonneg (by linarith only [hu0]) _
          have : 0 ≤ airyEnv (u : ℂ) := (airyEnv_pos _).le
          positivity)
    · refine Eventually.of_forall fun u => ?_
      exact (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))).continuousOn
  intro y hy
  have hY : 0 < y + 1 := by linarith only [mem_Ici.mp hy]
  have hsub : Icc 0 (y + 1) ∈ 𝓝[Ici 0] y :=
    mem_nhdsWithin.mpr ⟨Iio (y + 1), isOpen_Iio, (by show y < y + 1; linarith only),
      fun z ⟨hz1, hz2⟩ => ⟨hz2, le_of_lt hz1⟩⟩
  exact ((hIcc (y + 1) hY) y ⟨hy, (by show y ≤ y + 1; linarith only)⟩).mono_of_mem_nhdsWithin hsub

/-- If `H ∈ 𝒢` has `laplaceL (fun u => (H u).re) y ≥ 0` for all `y > 0`, then `∫ H ≥ 0`. -/
lemma integral_nonneg_of_laplaceL_pos_nonneg {H : ℂ → ℂ} (hH : InAiryClass H)
    (hL : ∀ y : ℝ, 0 < y → 0 ≤ laplaceL (fun u => (H (u : ℂ)).re) y) :
    0 ≤ ∫ u : ℝ, (H (u : ℂ)).re := by
  have hc := laplaceL_continuousOn_Ici hH.to_polyLeftAiryRightBound (by simpa using hH.2.1.re)
  have h0 : Tendsto (laplaceL (fun u => (H (u : ℂ)).re)) (𝓝[>] (0 : ℝ))
      (𝓝 (laplaceL (fun u => (H (u : ℂ)).re) 0)) :=
    (hc 0 (by simp : (0 : ℝ) ∈ Ici 0)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hge : 0 ≤ laplaceL (fun u => (H (u : ℂ)).re) 0 :=
    ge_of_tendsto h0 (eventually_nhdsWithin_of_forall fun y hy => hL y hy)
  simpa [laplaceL] using hge


/-! ### Part 3: Weighted Rolle multiplicity bound with `M + 1` vanishing moments -/

private lemma rolle_shift_step_gen {f : ℝ → ℝ} {t a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hf0a : f a = 0) (hf0b : f b = 0)
    (hfd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, deriv f c - t * f c = 0 := by
  let φ : ℝ → ℝ := fun y => Real.exp (-t * y) * f y
  have hφc : ContinuousOn φ (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hfc
  have hφab : φ a = φ b := by simp [φ, hf0a, hf0b]
  have hderiv : ∀ x ∈ Ioo a b,
      HasDerivAt φ (Real.exp (-t * x) * (deriv f x - t * f x)) x := by
    intro x hx
    have hdF : HasDerivAt f (deriv f x) x :=
      ((hfd x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    have hdE : HasDerivAt (fun y => Real.exp (-t * y)) (-t * Real.exp (-t * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-t)).exp
    exact (hdE.mul hdF).congr_deriv (by ring)
  obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero hab hφc hφab hderiv
  exact ⟨c, hc, (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'⟩

private lemma contDiffOn_shift_gen {g : ℝ → ℝ} {t : ℝ}
    (hg : ∀ n : ℕ, ContDiffOn ℝ n g (Ioi 0)) :
    ∀ n : ℕ, ContDiffOn ℝ n (fun y => deriv g y - t * g y) (Ioi 0) := fun n =>
  ((hg (n + 1)).deriv_of_isOpen isOpen_Ioi le_rfl).sub (contDiffOn_const.mul (hg n))

private lemma iteratedDeriv_shift_gen {g : ℝ → ℝ} {t z : ℝ} (hz : 0 < z)
    (hg : ∀ n : ℕ, ContDiffOn ℝ n g (Ioi 0)) (k : ℕ) :
    iteratedDeriv k (fun y => deriv g y - t * g y) z =
      iteratedDeriv (k + 1) g z - t * iteratedDeriv k g z := by
  have hdg : ContDiffAt ℝ k (deriv g) z :=
    ((hg (k + 1)).deriv_of_isOpen isOpen_Ioi le_rfl).contDiffAt (isOpen_Ioi.mem_nhds hz)
  have htg : ContDiffAt ℝ k (fun y => t * g y) z :=
    contDiffAt_const.mul ((hg k).contDiffAt (isOpen_Ioi.mem_nhds hz))
  change iteratedDeriv k (deriv g - fun y => t * g y) z = _
  rw [iteratedDeriv_sub hdg htg, ← iteratedDeriv_succ', iteratedDeriv_const_mul_field]

private lemma exists_inter_zeros_gen {g : ℝ → ℝ} {t : ℝ}
    (hg : ∀ n : ℕ, ContDiffOn ℝ n g (Ioi 0)) :
    ∀ (zs : List ℝ), zs.Pairwise (· ≤ ·) → zs.Nodup →
      (∀ z ∈ zs, 0 < z ∧ g z = 0) →
      ∃ W : Finset ℝ,
        W.card = zs.length - 1 ∧
        (∀ w ∈ W, 0 < w ∧ deriv g w - t * g w = 0 ∧ w ∉ zs) ∧
        (∀ a0 : ℝ, (∀ z ∈ zs, a0 ≤ z) → ∀ w ∈ W, a0 < w)
  | [], _, _, _ => ⟨∅, by simp⟩
  | [_], _, _, _ => ⟨∅, by simp⟩
  | a :: b :: rest, hp, hnd, hz => by
    have hp_cons := List.pairwise_cons.mp hp
    have hnd_cons := List.nodup_cons.mp hnd
    have hab : a < b := lt_of_le_of_ne (hp_cons.1 b (by simp)) (fun h => hnd_cons.1 (by simp [h]))
    have ha0 : 0 < a := (hz a (by simp)).1
    have hga : g a = 0 := (hz a (by simp)).2
    have hgb : g b = 0 := (hz b (by simp)).2
    have hIcc : Icc a b ⊆ Ioi 0 := fun x hx => ha0.trans_le hx.1
    have hIoo : Ioo a b ⊆ Ioi 0 := fun x hx => ha0.trans hx.1
    obtain ⟨w, hw_mem, hw_eq⟩ := rolle_shift_step_gen hab
      ((hg 1).continuousOn.mono hIcc) hga hgb (((hg 1).differentiableOn (by norm_num)).mono hIoo)
    obtain ⟨W', hW'card, hW'prop, hW'lb⟩ := exists_inter_zeros_gen hg (b :: rest) hp_cons.2 hnd_cons.2
      (fun z hz' => hz z (by simp [hz']))
    have hb_lb : ∀ z ∈ b :: rest, b ≤ z := by
      intro z hz'
      rcases List.mem_cons.mp hz' with rfl | hz''
      · exact le_rfl
      · exact (List.pairwise_cons.mp hp_cons.2).1 z hz''
    have hw_not_W' : w ∉ W' := fun hw => absurd (hW'lb b hb_lb w hw) (not_lt.mpr hw_mem.2.le)
    refine ⟨insert w W', ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hw_not_W', hW'card]; simp
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · refine ⟨ha0.trans hw_mem.1, hw_eq, fun hmem => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact absurd hw_mem.1 (lt_irrefl _)
        · exact absurd (hb_lb x hmem') (not_le.mpr hw_mem.2)
      · obtain ⟨hx0, hxg, hx_not⟩ := hW'prop x hx'
        refine ⟨hx0, hxg, fun hmem => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact absurd (hW'lb b hb_lb x hx') (not_lt.mpr hab.le)
        · exact hx_not hmem'
    · intro a0 ha0_lb x hx
      have ha0_a : a0 ≤ a := ha0_lb a (by simp)
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha0_a.trans_lt hw_mem.1
      · exact (ha0_a.trans hab.le).trans_lt (hW'lb b hb_lb x hx')

private lemma weighted_rolle_step_gen {g : ℝ → ℝ} {t : ℝ}
    (hg : ∀ n : ℕ, ContDiffOn ℝ n g (Ioi 0))
    (Z : Finset ℝ) (m : ℝ → ℕ)
    (hm : ∀ z ∈ Z, 0 < z ∧ 1 ≤ m z ∧ ∀ k < m z, iteratedDeriv k g z = 0) :
    ∃ (Z₁ : Finset ℝ) (m₁ : ℝ → ℕ),
      (∀ z ∈ Z₁, 0 < z ∧ 1 ≤ m₁ z ∧
        ∀ k < m₁ z, iteratedDeriv k (fun y => deriv g y - t * g y) z = 0) ∧
      (Z.Nonempty → ∑ z ∈ Z, m z ≤ (∑ z ∈ Z₁, m₁ z) + 1) := by
  let zs := Z.sort (· ≤ ·)
  obtain ⟨W, hWcard, hWprop, _⟩ := exists_inter_zeros_gen (t := t) hg zs
    (Z.pairwise_sort (· ≤ ·)) (Z.sort_nodup (· ≤ ·)) fun z hz => by
      have hzZ : z ∈ Z := (Finset.mem_sort (· ≤ ·)).mp hz
      have hmz := hm z hzZ
      exact ⟨hmz.1, by simpa using hmz.2.2 0 hmz.2.1⟩
  let Z_stay := Z.filter (fun z => 2 ≤ m z)
  let m₁ : ℝ → ℕ := fun z => if z ∈ Z then m z - 1 else 1
  have hdisj : Disjoint Z_stay W := Finset.disjoint_left.mpr fun z hzZ hzW =>
    (hWprop z hzW).2.2 ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mp hzZ).1)
  refine ⟨Z_stay ∪ W, m₁, fun z hz => ?_, fun hZ => ?_⟩
  · rcases Finset.mem_union.mp hz with hzS | hzW
    · have hzZ := (Finset.mem_filter.mp hzS).1
      have hm2 := (Finset.mem_filter.mp hzS).2
      have hmz := hm z hzZ
      refine ⟨hmz.1, ?_, fun k hk => ?_⟩
      · dsimp [m₁]; rw [ite_eq_left_iff.mpr (fun h => absurd hzZ h)]; omega
      · dsimp [m₁] at hk; rw [ite_eq_left_iff.mpr (fun h => absurd hzZ h)] at hk
        rw [iteratedDeriv_shift_gen hmz.1 hg k, hmz.2.2 (k + 1) (by omega),
          hmz.2.2 k (by omega), mul_zero, sub_zero]
    · have hW := hWprop z hzW
      have hz_notZ : z ∉ Z := fun h => hW.2.2 ((Finset.mem_sort (· ≤ ·)).mpr h)
      refine ⟨hW.1, ?_, fun k hk => ?_⟩
      · dsimp [m₁]; rw [ite_eq_right_iff.mpr (fun h => absurd h hz_notZ)]
      · dsimp [m₁] at hk; rw [ite_eq_right_iff.mpr (fun h => absurd h hz_notZ)] at hk
        have hk0 : k = 0 := by omega
        subst hk0; simpa using hW.2.1
  · rw [Finset.sum_union hdisj]
    have hsum1 : ∑ z ∈ Z_stay, m₁ z = ∑ z ∈ Z, (m z - 1) := by
      have hcongr : ∑ z ∈ Z_stay, m₁ z = ∑ z ∈ Z_stay, (m z - 1) :=
        Finset.sum_congr rfl fun z hz => by
          dsimp [m₁]; rw [ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_filter.mp hz).1 h)]
      rw [hcongr]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun z hzZ hz_not => ?_
      have h1 : m z = 1 := by
        have := (hm z hzZ).2.1
        by_contra hne
        exact hz_not (Finset.mem_filter.mpr ⟨hzZ, by omega⟩)
      simp [h1]
    have hsum2 : ∑ w ∈ W, m₁ w = W.card := by
      calc ∑ w ∈ W, m₁ w = ∑ _ ∈ W, 1 := Finset.sum_congr rfl fun w hw => by
            have hz_notZ : w ∉ Z := fun h => (hWprop w hw).2.2 ((Finset.mem_sort (· ≤ ·)).mpr h)
            dsimp [m₁]; rw [ite_eq_right_iff.mpr (fun h => absurd h hz_notZ)]
        _ = W.card := by simp
    have hsumZ : ∑ z ∈ Z, m z = (∑ z ∈ Z, (m z - 1)) + Z.card := by
      have hpt : ∀ z ∈ Z, m z = (m z - 1) + 1 := fun z hz => by have := (hm z hz).2.1; omega
      calc ∑ z ∈ Z, m z = ∑ z ∈ Z, ((m z - 1) + 1) := Finset.sum_congr rfl hpt
        _ = (∑ z ∈ Z, (m z - 1)) + Z.card := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hZc : 1 ≤ Z.card := Finset.Nonempty.card_pos hZ
    rw [hsum1, hsum2, hWcard, Finset.length_sort, hsumZ]; omega

private lemma weighted_rolle_step_from_zero_gen {f : ℝ → ℝ} {t : ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf0 : f 0 = 0)
    (hf : ∀ n : ℕ, ContDiffOn ℝ n f (Ioi 0))
    (Z : Finset ℝ) (hZ : Z.Nonempty) (m : ℝ → ℕ)
    (hm : ∀ z ∈ Z, 0 < z ∧ 1 ≤ m z ∧ ∀ k < m z, iteratedDeriv k f z = 0) :
    ∃ (Z₁ : Finset ℝ) (m₁ : ℝ → ℕ),
      (∀ z ∈ Z₁, 0 < z ∧ 1 ≤ m₁ z ∧
        ∀ k < m₁ z, iteratedDeriv k (fun y => deriv f y - t * f y) z = 0) ∧
      ∑ z ∈ Z, m z ≤ ∑ z ∈ Z₁, m₁ z := by
  let zs := Z.sort (· ≤ ·)
  obtain ⟨W, hWcard, hWprop, hWlb⟩ := exists_inter_zeros_gen (t := t) hf zs
    (Z.pairwise_sort (· ≤ ·)) (Z.sort_nodup (· ≤ ·)) fun z hz => by
      have hzZ : z ∈ Z := (Finset.mem_sort (· ≤ ·)).mp hz
      have hmz := hm z hzZ
      exact ⟨hmz.1, by simpa using hmz.2.2 0 hmz.2.1⟩
  let z₀ := Z.min' hZ
  have hz₀Z : z₀ ∈ Z := Z.min'_mem hZ
  have hz₀_pos : 0 < z₀ := (hm z₀ hz₀Z).1
  have hfz₀ : f z₀ = 0 := by simpa using (hm z₀ hz₀Z).2.2 0 (hm z₀ hz₀Z).2.1
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := rolle_shift_step_gen hz₀_pos
    (hf_cont.mono Icc_subset_Ici_self) hf0 hfz₀
    (((hf 1).differentiableOn (by norm_num)).mono Ioo_subset_Ioi_self)
  have hw₀_notZ : w₀ ∉ Z := fun h => absurd (Z.min'_le w₀ h) (not_le.mpr hw₀_mem.2)
  have hw₀_notW : w₀ ∉ W := fun h => by
    have hz₀_lb : ∀ z ∈ zs, z₀ ≤ z := fun z hz => Z.min'_le z ((Finset.mem_sort (· ≤ ·)).mp hz)
    exact absurd (hWlb z₀ hz₀_lb w₀ h) (not_lt.mpr hw₀_mem.2.le)
  let W₀ := insert w₀ W
  let Z_stay := Z.filter (fun z => 2 ≤ m z)
  let m₁ : ℝ → ℕ := fun z => if z ∈ Z then m z - 1 else 1
  have hdisj : Disjoint Z_stay W₀ := Finset.disjoint_left.mpr fun z hzS hzW => by
    have hzZ := (Finset.mem_filter.mp hzS).1
    rcases Finset.mem_insert.mp hzW with rfl | hzW'
    · exact hw₀_notZ hzZ
    · exact (hWprop z hzW').2.2 ((Finset.mem_sort (· ≤ ·)).mpr hzZ)
  refine ⟨Z_stay ∪ W₀, m₁, fun z hz => ?_, ?_⟩
  · rcases Finset.mem_union.mp hz with hzS | hzW
    · have hzZ := (Finset.mem_filter.mp hzS).1
      have hm2 := (Finset.mem_filter.mp hzS).2
      have hmz := hm z hzZ
      refine ⟨hmz.1, ?_, fun k hk => ?_⟩
      · dsimp [m₁]; rw [ite_eq_left_iff.mpr (fun h => absurd hzZ h)]; omega
      · dsimp [m₁] at hk; rw [ite_eq_left_iff.mpr (fun h => absurd hzZ h)] at hk
        rw [iteratedDeriv_shift_gen hmz.1 hf k, hmz.2.2 (k + 1) (by omega),
          hmz.2.2 k (by omega), mul_zero, sub_zero]
    · rcases Finset.mem_insert.mp hzW with rfl | hzW'
      · refine ⟨hw₀_mem.1, ?_, fun k hk => ?_⟩
        · dsimp [m₁]; rw [ite_eq_right_iff.mpr (fun h => absurd h hw₀_notZ)]
        · dsimp [m₁] at hk; rw [ite_eq_right_iff.mpr (fun h => absurd h hw₀_notZ)] at hk
          have hk0 : k = 0 := by omega
          subst hk0; simpa using hw₀_eq
      · have hW := hWprop z hzW'
        have hz_notZ : z ∉ Z := fun h => hW.2.2 ((Finset.mem_sort (· ≤ ·)).mpr h)
        refine ⟨hW.1, ?_, fun k hk => ?_⟩
        · dsimp [m₁]; rw [ite_eq_right_iff.mpr (fun h => absurd h hz_notZ)]
        · dsimp [m₁] at hk; rw [ite_eq_right_iff.mpr (fun h => absurd h hz_notZ)] at hk
          have hk0 : k = 0 := by omega
          subst hk0; simpa using hW.2.1
  · rw [Finset.sum_union hdisj]
    have hsum1 : ∑ z ∈ Z_stay, m₁ z = ∑ z ∈ Z, (m z - 1) := by
      have hcongr : ∑ z ∈ Z_stay, m₁ z = ∑ z ∈ Z_stay, (m z - 1) :=
        Finset.sum_congr rfl fun z hz => by
          dsimp [m₁]; rw [ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_filter.mp hz).1 h)]
      rw [hcongr]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun z hzZ hz_not => ?_
      have h1 : m z = 1 := by
        have := (hm z hzZ).2.1
        by_contra hne
        exact hz_not (Finset.mem_filter.mpr ⟨hzZ, by omega⟩)
      simp [h1]
    have hsum2 : ∑ w ∈ W₀, m₁ w = W₀.card := by
      calc ∑ w ∈ W₀, m₁ w = ∑ _ ∈ W₀, 1 := Finset.sum_congr rfl fun w hw => by
            have hz_notZ : w ∉ Z := by
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact hw₀_notZ
              · exact fun h => (hWprop w hw').2.2 ((Finset.mem_sort (· ≤ ·)).mpr h)
            dsimp [m₁]; rw [ite_eq_right_iff.mpr (fun h => absurd h hz_notZ)]
        _ = W₀.card := by simp
    have hsumZ : ∑ z ∈ Z, m z = (∑ z ∈ Z, (m z - 1)) + Z.card := by
      have hpt : ∀ z ∈ Z, m z = (m z - 1) + 1 := fun z hz => by have := (hm z hz).2.1; omega
      calc ∑ z ∈ Z, m z = ∑ z ∈ Z, ((m z - 1) + 1) := Finset.sum_congr rfl hpt
        _ = (∑ z ∈ Z, (m z - 1)) + Z.card := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hW₀c : W₀.card = Z.card := by
      have hZc : 1 ≤ Z.card := Finset.Nonempty.card_pos hZ
      rw [Finset.card_insert_of_notMem hw₀_notW, hWcard, Finset.length_sort]; omega
    rw [hsum1, hsum2, hW₀c, hsumZ]

private lemma exists_zero_laplaceApply_of_gt_gen :
    ∀ (L : List ℝ) (g : ℝ → ℝ),
      (∀ n : ℕ, ContDiffOn ℝ n g (Ioi 0)) →
      ∀ (Z : Finset ℝ) (m : ℝ → ℕ),
        (∀ z ∈ Z, 0 < z ∧ 1 ≤ m z ∧ ∀ k < m z, iteratedDeriv k g z = 0) →
        L.length < ∑ z ∈ Z, m z →
        ∃ y : ℝ, 0 < y ∧ laplaceApply L g y = 0
  | [], g, _, Z, m, hm, hgt => by
    have hZ : Z.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hgt; omega
    obtain ⟨z, hzZ⟩ := hZ
    have hmz := hm z hzZ
    exact ⟨z, hmz.1, by change g z = 0; simpa using hmz.2.2 0 hmz.2.1⟩
  | t :: L, g, hg, Z, m, hm, hgt => by
    have hZ : Z.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hgt; omega
    obtain ⟨Z₁, m₁, hm₁, hsum⟩ := weighted_rolle_step_gen (t := t) hg Z m hm
    have hgt₁ : L.length < ∑ z ∈ Z₁, m₁ z := by simp at hgt; have := hsum hZ; omega
    exact exists_zero_laplaceApply_of_gt_gen L (fun y => deriv g y - t * g y)
      (contDiffOn_shift_gen hg) Z₁ m₁ hm₁ hgt₁

private lemma integral_poly_mul_zero_of_moments {g : ℝ → ℝ} {M : ℕ}
    (hmom_int : ∀ ℓ ≤ M, Integrable (fun u : ℝ => u ^ ℓ * g u))
    (hmom_zero : ∀ ℓ ≤ M, ∫ u : ℝ, u ^ ℓ * g u = 0)
    (P : ℝ[X]) (hPdeg : P.natDegree ≤ M) :
    Integrable (fun u : ℝ => P.eval u * g u) ∧ ∫ u : ℝ, P.eval u * g u = 0 := by
  have heq : (fun u : ℝ => P.eval u * g u) =
      fun u : ℝ => ∑ ℓ ∈ Finset.range (P.natDegree + 1), P.coeff ℓ * (u ^ ℓ * g u) := by
    funext u
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ℓ _ => by ring
  rw [heq]
  have hterm_int : ∀ ℓ ∈ Finset.range (P.natDegree + 1),
      Integrable (fun u : ℝ => P.coeff ℓ * (u ^ ℓ * g u)) := fun ℓ hℓ =>
    (hmom_int ℓ (by have := Finset.mem_range.mp hℓ; omega)).const_mul _
  refine ⟨integrable_finsetSum _ hterm_int, ?_⟩
  rw [integral_finsetSum _ hterm_int]
  refine Finset.sum_eq_zero fun ℓ hℓ => ?_
  rw [MeasureTheory.integral_const_mul, hmom_zero ℓ (by have := Finset.mem_range.mp hℓ; omega), mul_zero]

private lemma list_prod_sub_poly (L : List ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ L.length ∧ ∀ u : ℝ, P.eval u = (L.map (fun t => u - t)).prod := by
  induction L with
  | nil => exact ⟨1, by simp, fun _ => by simp⟩
  | cons a ts ih =>
    obtain ⟨P, hPdeg, hPeq⟩ := ih
    refine ⟨(Polynomial.X - Polynomial.C a) * P, ?_, fun u => ?_⟩
    · refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X_sub_C]; simp; omega
    · rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        hPeq u, List.map_cons, List.prod_cons]

private lemma HasPolyLeftAiryRightBound.mul_list_sub_pub :
    ∀ (L : List ℝ) {f : ℝ → ℝ}, HasPolyLeftAiryRightBound f →
      HasPolyLeftAiryRightBound (fun u => (L.map (fun t => u - t)).prod * f u)
  | [], _, hf => by simpa using hf
  | t :: ts, f, hf =>
    ((HasPolyLeftAiryRightBound.mul_list_sub_pub ts (hf.mul_id_sub t)).congr (by
      funext u; simp only [List.map_cons, List.prod_cons]; ring))

private lemma weighted_rolle_chain_from_zero :
    ∀ (L₁ : List ℝ) (g : ℝ → ℝ), HasPolyLeftAiryRightBound g →
      (∀ k < L₁.length, Integrable (fun u : ℝ => ((L₁.take k).map (fun t => u - t)).prod * g u)) →
      (∀ k < L₁.length, ∫ u : ℝ, ((L₁.take k).map (fun t => u - t)).prod * g u = 0) →
      ∀ (Z : Finset ℝ), Z.Nonempty → ∀ (m : ℝ → ℕ),
      (∀ z ∈ Z, 0 < z ∧ 1 ≤ m z ∧ ∀ k < m z, iteratedDeriv k (laplaceL g) z = 0) →
      ∃ (Z₁ : Finset ℝ) (m₁ : ℝ → ℕ),
        (∀ z ∈ Z₁, 0 < z ∧ 1 ≤ m₁ z ∧
          ∀ k < m₁ z, iteratedDeriv k (laplaceL (fun u => (L₁.map (fun t => u - t)).prod * g u)) z = 0) ∧
        ∑ z ∈ Z, m z ≤ ∑ z ∈ Z₁, m₁ z
  | [], g, _, _, _, Z, _, m, hm => ⟨Z, m, fun z hz => by simpa [laplaceL] using hm z hz, le_rfl⟩
  | t :: ts, g, hg, hL₁_int, hL₁_zero, Z, hZ, m, hm => by
    have hg_int : Integrable g := by simpa using hL₁_int 0 (by simp)
    have hg_zero : ∫ u : ℝ, g u = 0 := by simpa using hL₁_zero 0 (by simp)
    have hf_cont : ContinuousOn (laplaceL g) (Ici 0) := laplaceL_continuousOn_Ici hg hg_int
    have hf0 : laplaceL g 0 = 0 := by simpa [laplaceL] using hg_zero
    have hf_smooth : ∀ n : ℕ, ContDiffOn ℝ n (laplaceL g) (Ioi 0) := fun n => hg.contDiffOn_nat n
    obtain ⟨Z₁, m₁, hm₁, hsum₁⟩ := weighted_rolle_step_from_zero_gen (t := t) hf_cont hf0 hf_smooth Z hZ m hm
    have hZ₁_ne : Z₁.Nonempty := by
      by_contra hne
      have h0 : ∑ z ∈ Z₁, m₁ z = 0 := by rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      obtain ⟨z, hz⟩ := hZ
      have hpos : 1 ≤ ∑ w ∈ Z, m w :=
        (hm z hz).2.1.trans (Finset.single_le_sum (fun w _ => Nat.zero_le _) hz)
      omega
    -- On `Ioi 0`, `deriv (laplaceL g) - t * laplaceL g` equals `laplaceL (fun u => (u - t) * g u)`.
    have heq_on : EqOn (fun y => deriv (laplaceL g) y - t * laplaceL g y)
        (laplaceL (fun u => (u - t) * g u)) (Ioi 0) := by
      intro y hy
      have h := laplaceApply_eq_integral g hg [t] y (mem_Ioi.mp hy)
      unfold laplaceL
      simpa [laplaceApply] using h
    have hm₁' : ∀ z ∈ Z₁, 0 < z ∧ 1 ≤ m₁ z ∧
        ∀ k < m₁ z, iteratedDeriv k (laplaceL (fun u => (u - t) * g u)) z = 0 := by
      intro z hz
      obtain ⟨hz0, hm1z, hiter⟩ := hm₁ z hz
      refine ⟨hz0, hm1z, fun k hk => ?_⟩
      have hev : (fun y => deriv (laplaceL g) y - t * laplaceL g y) =ᶠ[𝓝 z]
          laplaceL (fun u => (u - t) * g u) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, isOpen_Ioi.mem_nhds hz0, heq_on⟩
      rw [← hev.iteratedDeriv_eq k]
      exact hiter k hk
    have hts_int : ∀ k < ts.length,
        Integrable (fun u : ℝ => ((ts.take k).map (fun r => u - r)).prod * ((u - t) * g u)) := by
      intro k hk
      have h := hL₁_int (k + 1) (by simp; omega)
      refine h.congr (Eventually.of_forall fun u => ?_)
      simp only [List.take_succ_cons, List.map_cons, List.prod_cons]; ring
    have hts_zero : ∀ k < ts.length,
        ∫ u : ℝ, ((ts.take k).map (fun r => u - r)).prod * ((u - t) * g u) = 0 := by
      intro k hk
      have h := hL₁_zero (k + 1) (by simp; omega)
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [List.take_succ_cons, List.map_cons, List.prod_cons]; ring
    obtain ⟨Z₂, m₂, hm₂, hsum₂⟩ := weighted_rolle_chain_from_zero ts (fun u => (u - t) * g u)
      (hg.mul_id_sub t) hts_int hts_zero Z₁ hZ₁_ne m₁ hm₁'
    refine ⟨Z₂, m₂, fun z hz => ?_, hsum₁.trans hsum₂⟩
    have hfn : (fun u : ℝ => ((t :: ts).map (fun r => u - r)).prod * g u) =
        fun u : ℝ => (ts.map (fun r => u - r)).prod * ((u - t) * g u) := by
      funext u; simp only [List.map_cons, List.prod_cons]; ring
    rw [hfn]
    exact hm₂ z hz

/-- **Moment-improved Laplace zero multiplicity bound (`lem:airy-laplace-general` (1))**:
if `g : ℝ → ℝ` satisfies `HasPolyLeftAiryRightBound g`, `(∏_{t ∈ L} (u - t)) g(u) ≥ 0` everywhere
and strictly positive at some `u₀`, and `∫ u^ℓ g(u) du = 0` for all `0 ≤ ℓ ≤ M` (with absolute
integrability), then `M + 1 ≤ L.length` and the total multiplicity of positive zeros of
`laplaceL g` is at most `L.length - (M + 1)`. -/
theorem laplace_zero_multiplicity_le_of_moments {g : ℝ → ℝ} (hg : HasPolyLeftAiryRightBound g)
    (L : List ℝ)
    (hL_nn : ∀ u : ℝ, 0 ≤ (L.map (fun t => u - t)).prod * g u)
    (hL_pos : ∃ u₀ : ℝ, 0 < (L.map (fun t => u₀ - t)).prod * g u₀)
    (M : ℕ)
    (hmom_int : ∀ ℓ ≤ M, Integrable (fun u : ℝ => u ^ ℓ * g u))
    (hmom_zero : ∀ ℓ ≤ M, ∫ u : ℝ, u ^ ℓ * g u = 0) :
    M + 1 ≤ L.length ∧
      ∀ (Z : Finset ℝ), (∀ z ∈ Z, 0 < z) → ∀ (mult : ℝ → ℕ),
        (∀ z ∈ Z, ∀ k < mult z, iteratedDeriv k (laplaceL g) z = 0) →
        ∑ z ∈ Z, mult z ≤ L.length - (M + 1) := by
  have hpos_int : ∀ (h : ℝ → ℝ), Continuous h → Integrable h → (∀ u, 0 ≤ h u) →
      (∃ u₀, 0 < h u₀) → 0 < ∫ u : ℝ, h u := by
    intro h hc hi hnn ⟨u₀, hu₀⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc.continuousAt (h u₀ / 2) (by positivity)
    have hlow : ∀ x ∈ Ioo (u₀ - δ) (u₀ + δ), h u₀ / 2 ≤ h x := fun x hx => by
      have hd := hball (x := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hx.1, hx.2])
      rw [Real.dist_eq, abs_lt] at hd; linarith only [hd.1]
    have hmono := setIntegral_mono_on
      (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      hi.integrableOn measurableSet_Ioo hlow
    have hval : ∫ _x in Ioo (u₀ - δ) (u₀ + δ), (h u₀ / 2 : ℝ) = (2 * δ) * (h u₀ / 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith only [hδ])]; ring
    have hle := setIntegral_le_integral (s := Ioo (u₀ - δ) (u₀ + δ)) hi (Eventually.of_forall hnn)
    have hprod : 0 < (2 * δ) * (h u₀ / 2) := by positivity
    linarith only [hmono, hval, hle, hprod]
  have hL_ge : M + 1 ≤ L.length := by
    by_contra hlt
    have hle : L.length ≤ M := by omega
    obtain ⟨P, hPdeg, hPeq⟩ := list_prod_sub_poly L
    obtain ⟨hPi, hP0⟩ := integral_poly_mul_zero_of_moments hmom_int hmom_zero P (hPdeg.trans hle)
    have hcont : Continuous (fun u : ℝ => P.eval u * g u) := (Polynomial.continuous P).mul hg.1
    have hgt := hpos_int (fun u => P.eval u * g u) hcont hPi
      (fun u => by rw [hPeq u]; exact hL_nn u)
      (by obtain ⟨u₀, hu₀⟩ := hL_pos; exact ⟨u₀, by rw [hPeq u₀]; exact hu₀⟩)
    linarith only [hP0, hgt]
  refine ⟨hL_ge, fun Z hZ mult hmult => ?_⟩
  let Z' := Z.filter (fun z => 0 < mult z)
  have hsum_eq : ∑ z ∈ Z, mult z = ∑ z ∈ Z', mult z := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun z hzZ hz_not => ?_
    by_contra hne
    exact hz_not (Finset.mem_filter.mpr ⟨hzZ, Nat.pos_of_ne_zero hne⟩)
  rw [hsum_eq]
  by_cases hZ' : Z'.Nonempty
  · by_contra hgt
    push Not at hgt
    let L₁ := L.take (M + 1)
    let L₂ := L.drop (M + 1)
    have hL₁_len : L₁.length = M + 1 := List.length_take_of_le hL_ge
    have hL₂_len : L₂.length = L.length - (M + 1) := List.length_drop
    have hL₁_int : ∀ k < L₁.length,
        Integrable (fun u : ℝ => ((L₁.take k).map (fun t => u - t)).prod * g u) := by
      intro k hk
      obtain ⟨P, hPdeg, hPeq⟩ := list_prod_sub_poly (L₁.take k)
      have hdeg : P.natDegree ≤ M := hPdeg.trans (by simp [List.length_take]; omega)
      have h := (integral_poly_mul_zero_of_moments hmom_int hmom_zero P hdeg).1
      exact h.congr (Eventually.of_forall fun u => by dsimp only; rw [hPeq u])
    have hL₁_zero : ∀ k < L₁.length,
        ∫ u : ℝ, ((L₁.take k).map (fun t => u - t)).prod * g u = 0 := by
      intro k hk
      obtain ⟨P, hPdeg, hPeq⟩ := list_prod_sub_poly (L₁.take k)
      have hdeg : P.natDegree ≤ M := hPdeg.trans (by simp [List.length_take]; omega)
      have h := (integral_poly_mul_zero_of_moments hmom_int hmom_zero P hdeg).2
      rw [← h]
      exact integral_congr_ae (Eventually.of_forall fun u => by dsimp only; rw [hPeq u])
    have hmZ' : ∀ z ∈ Z', 0 < z ∧ 1 ≤ mult z ∧ ∀ k < mult z, iteratedDeriv k (laplaceL g) z = 0 :=
      fun z hz => ⟨hZ z (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2,
        hmult z (Finset.mem_filter.mp hz).1⟩
    obtain ⟨Z₁, m₁, hm₁, hsum₁⟩ := weighted_rolle_chain_from_zero L₁ g hg hL₁_int hL₁_zero Z' hZ' mult hmZ'
    let g₁ : ℝ → ℝ := fun u => (L₁.map (fun t => u - t)).prod * g u
    have hg₁ : HasPolyLeftAiryRightBound g₁ := hg.mul_list_sub_pub L₁
    have hgt₁ : L₂.length < ∑ z ∈ Z₁, m₁ z := by omega
    obtain ⟨y, hy, hy0⟩ := exists_zero_laplaceApply_of_gt_gen L₂ (laplaceL g₁)
      (fun n => hg₁.contDiffOn_nat n) Z₁ m₁ hm₁ hgt₁
    have hy_eq : laplaceApply L₂ (laplaceL g₁) y =
        ∫ u : ℝ, (L.map (fun t => u - t)).prod * g u * Real.exp (y * u) := by
      have h := laplaceApply_eq_integral g₁ hg₁ L₂ y hy
      change laplaceApply L₂ (laplaceL g₁) y = _ at h
      rw [h]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have hprod : (L₂.map (fun t => u - t)).prod * (L₁.map (fun t => u - t)).prod =
          (L.map (fun t => u - t)).prod := by
        rw [mul_comm, ← List.prod_append, ← List.map_append, List.take_append_drop]
      dsimp [g₁]
      rw [← mul_assoc ((L₂.map (fun t => u - t)).prod), hprod]
    rw [hy0] at hy_eq
    have hLg : HasPolyLeftAiryRightBound (fun u => (L.map (fun t => u - t)).prod * g u) :=
      hg.mul_list_sub_pub L
    have hcont : Continuous (fun u : ℝ => (L.map (fun t => u - t)).prod * g u * Real.exp (y * u)) :=
      hLg.1.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hint : Integrable (fun u : ℝ => (L.map (fun t => u - t)).prod * g u * Real.exp (y * u)) :=
      hLg.integrable_exp hy
    have hgt_int := hpos_int _ hcont hint
      (fun u => mul_nonneg (hL_nn u) (Real.exp_pos _).le)
      (by obtain ⟨u₀, hu₀⟩ := hL_pos; exact ⟨u₀, mul_pos hu₀ (Real.exp_pos _)⟩)
    linarith only [hy_eq, hgt_int]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hZ', Finset.sum_empty]
    exact Nat.zero_le _

/-- Multiplying by a smooth nonvanishing factor preserves zero multiplicities: if
`iteratedDeriv k (a * f) z = 0` for all `k < n` and `a z ≠ 0`, then `iteratedDeriv k f z = 0` for
all `k < n`. -/
lemma iteratedDeriv_eq_zero_of_mul_eq_zero {a f : ℝ → ℝ} {z : ℝ} {n : ℕ}
    (ha : ContDiffAt ℝ n a z) (hf : ContDiffAt ℝ n f z) (haz : a z ≠ 0)
    (h : ∀ k < n, iteratedDeriv k (fun y => a y * f y) z = 0) :
    ∀ k < n, iteratedDeriv k f z = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hleib := iteratedDeriv_mul (ha.of_le (by exact_mod_cast hk.le))
      (hf.of_le (by exact_mod_cast hk.le))
    have h0 : iteratedDeriv k (fun y => a y * f y) z = 0 := h k hk
    change iteratedDeriv k (a * f) z = 0 at h0
    rw [hleib, Finset.sum_range_succ'] at h0
    have hrest : ∑ i ∈ Finset.range k,
        (k.choose (i + 1) : ℝ) * iteratedDeriv (i + 1) a z * iteratedDeriv (k - (i + 1)) f z = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : k - (i + 1) < k := by have := Finset.mem_range.mp hi; omega
      rw [ih (k - (i + 1)) hik (hik.trans hk), mul_zero]
    rw [hrest, zero_add] at h0
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left haz

/-- Same multiplicity bound for `airyLaplace g` (`e^{-y³/12} * laplaceL g`). -/
theorem airyLaplace_zero_multiplicity_le_of_moments {g : ℝ → ℝ} (hg : HasPolyLeftAiryRightBound g)
    (L : List ℝ)
    (hL_nn : ∀ u : ℝ, 0 ≤ (L.map (fun t => u - t)).prod * g u)
    (hL_pos : ∃ u₀ : ℝ, 0 < (L.map (fun t => u₀ - t)).prod * g u₀)
    (M : ℕ)
    (hmom_int : ∀ ℓ ≤ M, Integrable (fun u : ℝ => u ^ ℓ * g u))
    (hmom_zero : ∀ ℓ ≤ M, ∫ u : ℝ, u ^ ℓ * g u = 0)
    (Z : Finset ℝ) (hZ : ∀ z ∈ Z, 0 < z) (mult : ℝ → ℕ)
    (hmult : ∀ z ∈ Z, ∀ k < mult z, iteratedDeriv k (airyLaplace g) z = 0) :
    ∑ z ∈ Z, mult z ≤ L.length - (M + 1) := by
  refine (laplace_zero_multiplicity_le_of_moments hg L hL_nn hL_pos M hmom_int hmom_zero).2
    Z hZ mult fun z hz => ?_
  have hz_pos : 0 < z := hZ z hz
  have ha_smooth : ContDiffAt ℝ (mult z) (fun y : ℝ => Real.exp (-(y ^ 3) / 12)) z := by
    have hpoly : ContDiff ℝ (mult z) (fun y : ℝ => -(y ^ 3) / 12) :=
      ((contDiff_id.pow 3).neg).div_const 12
    exact (Real.contDiff_exp.comp hpoly).contDiffAt
  have hf_smooth : ContDiffAt ℝ (mult z) (laplaceL g) z :=
    (hg.contDiffOn_nat (mult z)).contDiffAt (isOpen_Ioi.mem_nhds hz_pos)
  exact iteratedDeriv_eq_zero_of_mul_eq_zero ha_smooth hf_smooth (Real.exp_pos _).ne'
    (fun k hk => by
      have heq : (fun y : ℝ => Real.exp (-(y ^ 3) / 12) * laplaceL g y) = airyLaplace g := rfl
      rw [heq]; exact hmult z hz k hk)

/-- Complex Laplace transform on `{w : ℂ | 0 < w.re}` for `analyticOrderNatAt`. -/
noncomputable def laplaceC (g : ℝ → ℝ) (w : ℂ) : ℂ :=
  ∫ u : ℝ, (g u : ℂ) * Complex.exp (w * (u : ℂ))

private lemma laplaceC_ofReal (g : ℝ → ℝ) (y : ℝ) :
    laplaceC g (y : ℂ) = (laplaceL g y : ℂ) := by
  unfold laplaceC laplaceL
  have heq : (fun u : ℝ => (g u : ℂ) * Complex.exp ((y : ℂ) * (u : ℂ))) =
      fun u : ℝ => ((g u * Real.exp (y * u) : ℝ) : ℂ) := by
    ext u; rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [heq]; exact integral_ofReal

private lemma iteratedDeriv_laplaceC_ofReal {g : ℝ → ℝ} (hg : HasPolyLeftAiryRightBound g) :
    ∀ (k : ℕ) (y : ℝ), 0 < y →
      iteratedDeriv k (laplaceC g) (y : ℂ) = ((iteratedDeriv k (laplaceL g) y : ℝ) : ℂ) := by
  have hisOpen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hDiff : DifferentiableOn ℂ (laplaceC g) {w : ℂ | 0 < w.re} := hg.holomorphic_right
  suffices h : ∀ k : ℕ, DifferentiableOn ℂ (deriv^[k] (laplaceC g)) {w : ℂ | 0 < w.re} ∧
      ∀ y : ℝ, 0 < y → (deriv^[k] (laplaceC g)) (y : ℂ) = ((deriv^[k] (laplaceL g) y : ℝ) : ℂ) by
    intro k y hy
    simpa [iteratedDeriv_eq_iterate] using (h k).2 y hy
  intro k
  induction k with
  | zero => exact ⟨hDiff, fun y _ => laplaceC_ofReal g y⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1.deriv hisOpen, fun y hy => ?_⟩
    rw [Function.iterate_succ_apply']
    have hd_g : HasDerivAt (deriv^[k] (laplaceC g)) (deriv (deriv^[k] (laplaceC g)) (y : ℂ)) (y : ℂ) :=
      ((ih.1 (y : ℂ) (by simpa using hy)).differentiableAt (hisOpen.mem_nhds (by simpa using hy))).hasDerivAt
    have hd_comp : HasDerivAt (fun x : ℝ => (deriv^[k] (laplaceC g)) (x : ℂ))
        (deriv (deriv^[k] (laplaceC g)) (y : ℂ)) y := by
      simpa using hd_g.comp_ofReal
    have hev : (fun x : ℝ => (deriv^[k] (laplaceC g)) (x : ℂ)) =ᶠ[𝓝 y]
        fun x : ℝ => ((deriv^[k] (laplaceL g) x : ℝ) : ℂ) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hy) fun x hx => ih.2 x hx
    have hd_fC : HasDerivAt (fun x : ℝ => ((deriv^[k] (laplaceL g) x : ℝ) : ℂ))
        (deriv (deriv^[k] (laplaceC g)) (y : ℂ)) y := hd_comp.congr_of_eventuallyEq hev.symm
    have hd_re : HasDerivAt (deriv^[k] (laplaceL g)) (deriv (deriv^[k] (laplaceC g)) (y : ℂ)).re y :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hd_fC).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp)
    have hd_im : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (deriv (deriv^[k] (laplaceC g)) (y : ℂ)).im y :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hd_fC).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp)
    have him0 : (deriv (deriv^[k] (laplaceC g)) (y : ℂ)).im = 0 :=
      hd_im.unique (hasDerivAt_const y (0 : ℝ))
    exact Complex.ext (hd_re.unique hd_re.differentiableAt.hasDerivAt) him0

/-- Complex `analyticOrderNatAt` version of the moment-improved Laplace zero bound. -/
theorem laplaceC_zero_analyticOrder_le_of_moments {g : ℝ → ℝ} (hg : HasPolyLeftAiryRightBound g)
    (L : List ℝ)
    (hL_nn : ∀ u : ℝ, 0 ≤ (L.map (fun t => u - t)).prod * g u)
    (hL_pos : ∃ u₀ : ℝ, 0 < (L.map (fun t => u₀ - t)).prod * g u₀)
    (M : ℕ)
    (hmom_int : ∀ ℓ ≤ M, Integrable (fun u : ℝ => u ^ ℓ * g u))
    (hmom_zero : ∀ ℓ ≤ M, ∫ u : ℝ, u ^ ℓ * g u = 0)
    (Z : Finset ℝ) (hZ : ∀ z ∈ Z, 0 < z) :
    ∑ z ∈ Z, analyticOrderNatAt (laplaceC g) (z : ℂ) ≤ L.length - (M + 1) := by
  have hisOpen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hDiff : DifferentiableOn ℂ (laplaceC g) {w : ℂ | 0 < w.re} := hg.holomorphic_right
  have hAn : AnalyticOnNhd ℂ (laplaceC g) {w : ℂ | 0 < w.re} := hDiff.analyticOnNhd hisOpen
  have hiter := iteratedDeriv_laplaceC_ofReal hg
  have hnot_top : ∀ z ∈ Z, analyticOrderAt (laplaceC g) (z : ℂ) ≠ ⊤ := by
    intro z hz htop
    have hz_pos := hZ z hz
    have hev0 : ∀ᶠ w in 𝓝 (z : ℂ), laplaceC g w = 0 := analyticOrderAt_eq_top.mp htop
    have hall0 : ∀ k : ℕ, iteratedDeriv k (laplaceL g) z = 0 := fun k => by
      have hkc : iteratedDeriv k (laplaceC g) (z : ℂ) = 0 := by
        rw [EventuallyEq.iteratedDeriv_eq k hev0]; simp
      rw [hiter k z hz_pos] at hkc
      exact Complex.ofReal_eq_zero.mp hkc
    have hL_zero : ∀ (Ls : List ℝ) (f : ℝ → ℝ), (∀ n : ℕ, ContDiffOn ℝ n f (Ioi 0)) →
        (∀ k : ℕ, iteratedDeriv k f z = 0) → laplaceApply Ls f z = 0 := by
      intro Ls
      induction Ls with
      | nil => intro f _ hf0; change f z = 0; simpa using hf0 0
      | cons t Ls ih =>
        intro f hf hf0
        exact ih (fun y => deriv f y - t * f y) (contDiffOn_shift_gen hf) fun k => by
          rw [iteratedDeriv_shift_gen hz_pos hf k, hf0 (k + 1), hf0 k, mul_zero, sub_zero]
    have h0 := hL_zero L (laplaceL g) (fun n => hg.contDiffOn_nat n) hall0
    have hode := laplaceApply_eq_integral g hg L z hz_pos
    change laplaceApply L (laplaceL g) z = _ at hode
    rw [h0] at hode
    have hLg : HasPolyLeftAiryRightBound (fun u => (L.map (fun t => u - t)).prod * g u) :=
      hg.mul_list_sub_pub L
    have hcont : Continuous (fun u : ℝ => (L.map (fun t => u - t)).prod * g u * Real.exp (z * u)) :=
      hLg.1.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hint : Integrable (fun u : ℝ => (L.map (fun t => u - t)).prod * g u * Real.exp (z * u)) :=
      hLg.integrable_exp hz_pos
    obtain ⟨u₀, hu₀⟩ := hL_pos
    have hu₀_pos : 0 < (L.map (fun t => u₀ - t)).prod * g u₀ * Real.exp (z * u₀) :=
      mul_pos hu₀ (Real.exp_pos _)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt _ (half_pos hu₀_pos)
    have hlow : ∀ x ∈ Ioo (u₀ - δ) (u₀ + δ),
        ((L.map (fun t => u₀ - t)).prod * g u₀ * Real.exp (z * u₀)) / 2 ≤
          (L.map (fun t => x - t)).prod * g x * Real.exp (z * x) := fun x hx => by
      have hd := hball (x := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hx.1, hx.2])
      rw [Real.dist_eq, abs_lt] at hd; linarith only [hd.1]
    have hmono := setIntegral_mono_on
      (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      hint.integrableOn measurableSet_Ioo hlow
    have hval : ∫ _x in Ioo (u₀ - δ) (u₀ + δ),
        (((L.map (fun t => u₀ - t)).prod * g u₀ * Real.exp (z * u₀)) / 2 : ℝ) =
        (2 * δ) * (((L.map (fun t => u₀ - t)).prod * g u₀ * Real.exp (z * u₀)) / 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith only [hδ])]; ring
    have hle := setIntegral_le_integral (s := Ioo (u₀ - δ) (u₀ + δ)) hint
      (Eventually.of_forall fun u => mul_nonneg (hL_nn u) (Real.exp_pos _).le)
    have hprod : 0 < (2 * δ) * (((L.map (fun t => u₀ - t)).prod * g u₀ * Real.exp (z * u₀)) / 2) := by
      positivity
    linarith only [hode, hmono, hval, hle, hprod]
  refine (laplace_zero_multiplicity_le_of_moments hg L hL_nn hL_pos M hmom_int hmom_zero).2
    Z hZ (fun z => analyticOrderNatAt (laplaceC g) (z : ℂ)) fun z hz k hk => ?_
  have hz_pos := hZ z hz
  have han : AnalyticAt ℂ (laplaceC g) (z : ℂ) := hAn (z : ℂ) (by simpa using hz_pos)
  have hle : (analyticOrderNatAt (laplaceC g) (z : ℂ) : ℕ∞) ≤ analyticOrderAt (laplaceC g) (z : ℂ) := by
    rw [Nat.cast_analyticOrderNatAt (hnot_top z hz)]
  have hkc := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han).mp hle k hk
  rw [hiter k z hz_pos] at hkc
  exact Complex.ofReal_eq_zero.mp hkc


/-- info: 'FormalResearch.SignUncertainty.laplace_zero_multiplicity_le_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.laplace_zero_multiplicity_le_of_moments

/-- info: 'FormalResearch.SignUncertainty.airyLaplace_zero_multiplicity_le_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.airyLaplace_zero_multiplicity_le_of_moments

/-- info: 'FormalResearch.SignUncertainty.laplaceC_zero_analyticOrder_le_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.laplaceC_zero_analyticOrder_le_of_moments

end FormalResearch.SignUncertainty
