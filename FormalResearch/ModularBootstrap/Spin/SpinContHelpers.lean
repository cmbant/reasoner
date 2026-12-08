module

public import FormalResearch.ModularBootstrap.Spin.SpinAxisTrace
public import FormalResearch.ModularBootstrap.Spin.SpinCheb2D
public import FormalResearch.ModularBootstrap.Spin.SpinCos2DRepair
public import FormalResearch.ModularBootstrap.Spin.SpinIntObstruction
public import FormalResearch.ModularBootstrap.Spin.SpinD2Reserve
public import FormalResearch.ModularBootstrap.Spin.SpinS4Assembly
public import FormalResearch.ModularBootstrap.Integrality.AtomBounds

/-!
# Helpers for Continuous-Spin Integer-Degeneracy Attainment (`int:cont-spin`)

Infrastructure for Theorem INT-7 (`CFT/modular_bootstrap/paper/integrality_spin.tex`, `int:cont-spin`):
1. Coordinate bijection `spinSquareMap r = (r.1^2 / 2, r.2^2 / 2)` on `[0, ∞)^2`, swap invariance,
   and preservation of `IsIntegerCounting` and sums of integer-counting measures.
2. Zero-seminorm vanishing `SpinTestClass.eq_zero_of_spinM2_eq_zero` and the 2D Virasoro counting
   bound (`int:2d-counting`) via `commonSource_counting_bound`.
3. The staircase support `staircaseR` / `staircaseT` (`Ω_L(T_log) ⊂ X ⊂ Ω_L(T_log - 1/2)`), and
   Step 1 everywhere-positive reserve measure via `dslReserve`, `spin_axis_trace`, and `spinS4`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Real ENNReal NNReal Pointwise

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Integrality

/-! ### Section 1: Coordinate map `r ↔ t` on `[0, ∞)^2` and integer-counting pushforward -/

/-- Forward energy coordinate map `(r_L, r_R) ↦ (r_L^2 / 2, r_R^2 / 2)`. -/
noncomputable def spinSquareMap (r : ℝ × ℝ) : ℝ × ℝ := (r.1 ^ 2 / 2, r.2 ^ 2 / 2)

/-- Inverse coordinate map `(t_L, t_R) ↦ (√(2 t_L), √(2 t_R))` on `[0, ∞)^2`. -/
noncomputable def spinSqrtMap (t : ℝ × ℝ) : ℝ × ℝ := (Real.sqrt (2 * t.1), Real.sqrt (2 * t.2))

lemma continuous_spinSquareMap : Continuous spinSquareMap :=
  ((continuous_fst.pow 2).div_const 2).prodMk ((continuous_snd.pow 2).div_const 2)

lemma measurable_spinSquareMap : Measurable spinSquareMap := continuous_spinSquareMap.measurable

lemma continuous_spinSqrtMap : Continuous spinSqrtMap :=
  (Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).prodMk
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_snd))

lemma measurable_spinSqrtMap : Measurable spinSqrtMap := continuous_spinSqrtMap.measurable

lemma spinSquareMap_swap (r : ℝ × ℝ) : spinSquareMap r.swap = (spinSquareMap r).swap := rfl

lemma spinSqrtMap_swap (t : ℝ × ℝ) : spinSqrtMap t.swap = (spinSqrtMap t).swap := rfl

lemma spinSqrtMap_spinSquareMap {r : ℝ × ℝ} (hr1 : 0 ≤ r.1) (hr2 : 0 ≤ r.2) :
    spinSqrtMap (spinSquareMap r) = r := by
  ext
  · change Real.sqrt (2 * (r.1 ^ 2 / 2)) = r.1
    rw [show 2 * (r.1 ^ 2 / 2) = r.1 ^ 2 by ring, Real.sqrt_sq hr1]
  · change Real.sqrt (2 * (r.2 ^ 2 / 2)) = r.2
    rw [show 2 * (r.2 ^ 2 / 2) = r.2 ^ 2 by ring, Real.sqrt_sq hr2]

lemma spinSquareMap_spinSqrtMap {t : ℝ × ℝ} (ht1 : 0 ≤ t.1) (ht2 : 0 ≤ t.2) :
    spinSquareMap (spinSqrtMap t) = t := by
  ext
  · change (Real.sqrt (2 * t.1)) ^ 2 / 2 = t.1
    rw [Real.sq_sqrt (by linarith)]; ring
  · change (Real.sqrt (2 * t.2)) ^ 2 / 2 = t.2
    rw [Real.sq_sqrt (by linarith)]; ring

lemma spinSquareMap_mem_quadrant (r : ℝ × ℝ) :
    spinSquareMap r ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
  ⟨div_nonneg (sq_nonneg _) zero_le_two, div_nonneg (sq_nonneg _) zero_le_two⟩

lemma spinSqrtMap_mem_quadrant (t : ℝ × ℝ) :
    spinSqrtMap t ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩

lemma isClosed_spinSquareMap_image {X : Set (ℝ × ℝ)} (hXc : IsClosed X)
    (hXsub : X ⊆ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) : IsClosed (spinSquareMap '' X) := by
  have heq : spinSquareMap '' X =
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∩ (spinSqrtMap ⁻¹' X) := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨spinSquareMap_mem_quadrant r, ?_⟩
      rw [Set.mem_preimage, spinSqrtMap_spinSquareMap (hXsub hr).1 (hXsub hr).2]
      exact hr
    · rintro ⟨ht, hpre⟩
      exact ⟨spinSqrtMap t, hpre, spinSquareMap_spinSqrtMap ht.1 ht.2⟩
  rw [heq]
  exact (isClosed_Ici.prod isClosed_Ici).inter (hXc.preimage continuous_spinSqrtMap)

lemma isSwapInvariantSet_spinSquareMap_image {X : Set (ℝ × ℝ)} (hXs : IsSwapInvariantSet X) :
    IsSwapInvariantSet (spinSquareMap '' X) := by
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨r.swap, hXs r hr, spinSquareMap_swap r⟩

lemma isIntegerCounting_map_spinSquareMap {μ : Measure (ℝ × ℝ)} (hμint : IsIntegerCounting μ)
    (hμq : μ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))ᶜ = 0) :
    IsIntegerCounting (μ.map spinSquareMap) := by
  obtain ⟨S, d, hSfin, hdge, hμeq⟩ := hμint
  have hSq : ∀ x ∈ S, x ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
    intro x hx
    by_contra hnx
    have h0 : μ {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hnx) hμq
    have hge1 : 1 ≤ μ {x} := by
      rw [hμeq, Measure.sum_apply _ (measurableSet_singleton x)]
      calc (1 : ℝ≥0∞) ≤ (d x : ℝ≥0∞) := by exact_mod_cast hdge x hx
        _ = (d x : ℝ≥0∞) * (Measure.dirac x) {x} := by simp
        _ ≤ ∑' y : S, (d y.1 : ℝ≥0∞) * (Measure.dirac y.1) {x} :=
            le_tsum (fun y : S => (d y.1 : ℝ≥0∞) * (Measure.dirac y.1) {x}) ⟨x, hx⟩
    rw [h0] at hge1
    exact absurd hge1 (by simp)
  refine ⟨spinSquareMap '' S, fun t => d (spinSqrtMap t), fun K hK => ?_, fun t ht => ?_, ?_⟩
  · have hsub : spinSquareMap '' S ∩ K ⊆ spinSquareMap '' (S ∩ spinSqrtMap '' K) := by
      rintro t ⟨⟨r, hrS, rfl⟩, htK⟩
      exact ⟨r, ⟨hrS, spinSquareMap r, htK,
        spinSqrtMap_spinSquareMap (hSq r hrS).1 (hSq r hrS).2⟩, rfl⟩
    exact ((hSfin (spinSqrtMap '' K) (hK.image continuous_spinSqrtMap)).image _).subset hsub
  · rcases ht with ⟨r, hr, rfl⟩
    dsimp only
    rw [spinSqrtMap_spinSquareMap (hSq r hr).1 (hSq r hr).2]
    exact hdge r hr
  · ext A hA
    rw [Measure.map_apply measurable_spinSquareMap hA,
      hμeq, Measure.sum_apply _ (measurable_spinSquareMap hA),
      Measure.sum_apply _ hA]
    let e : S ≃ ↥(spinSquareMap '' S) :=
      ⟨fun x => ⟨spinSquareMap x.1, x.1, x.2, rfl⟩,
       fun y => ⟨spinSqrtMap y.1, by
         obtain ⟨r, hr, hreq⟩ := y.2
         rw [← hreq, spinSqrtMap_spinSquareMap (hSq r hr).1 (hSq r hr).2]
         exact hr⟩,
       fun x => Subtype.ext (spinSqrtMap_spinSquareMap (hSq x.1 x.2).1 (hSq x.1 x.2).2),
       fun y => Subtype.ext (by
         obtain ⟨r, hr, hreq⟩ := y.2
         dsimp
         rw [← hreq]
         exact congrArg spinSquareMap (spinSqrtMap_spinSquareMap (hSq r hr).1 (hSq r hr).2))⟩
    rw [← e.tsum_eq]
    refine tsum_congr fun x => ?_
    have he_val : (e x).1 = spinSquareMap x.1 := rfl
    simp only [smul_apply, smul_eq_mul, he_val]
    have hx_eq : spinSqrtMap (spinSquareMap x.1) = x.1 :=
      spinSqrtMap_spinSquareMap (hSq x.1 x.2).1 (hSq x.1 x.2).2
    rw [hx_eq]
    congr 1
    by_cases hmem : spinSquareMap x.1 ∈ A
    · have hpre : x.1 ∈ spinSquareMap ⁻¹' A := hmem
      simp [Measure.dirac_apply' _ (measurable_spinSquareMap hA),
        Measure.dirac_apply' _ hA, hmem, hpre]
    · have hpre : x.1 ∉ spinSquareMap ⁻¹' A := hmem
      simp [Measure.dirac_apply' _ (measurable_spinSquareMap hA),
        Measure.dirac_apply' _ hA, hmem, hpre]

lemma isIntegerCounting_add {μ₁ μ₂ : Measure (ℝ × ℝ)} (h₁ : IsIntegerCounting μ₁)
    (h₂ : IsIntegerCounting μ₂) : IsIntegerCounting (μ₁ + μ₂) := by
  classical
  obtain ⟨S₁, d₁, hS₁fin, hd₁, hμ₁⟩ := h₁
  obtain ⟨S₂, d₂, hS₂fin, hd₂, hμ₂⟩ := h₂
  let d : ℝ × ℝ → ℕ := fun x => (if x ∈ S₁ then d₁ x else 0) + (if x ∈ S₂ then d₂ x else 0)
  refine ⟨S₁ ∪ S₂, d, fun K hK => ?_, fun x hx => ?_, ?_⟩
  · rw [Set.union_inter_distrib_right]
    exact (hS₁fin K hK).union (hS₂fin K hK)
  · rcases hx with h | h
    · dsimp [d]; split_ifs <;> linarith [hd₁ x h]
    · dsimp [d]; split_ifs <;> linarith [hd₂ x h]
  · ext A hA
    rw [add_apply, hμ₁, hμ₂,
      Measure.sum_apply _ hA, Measure.sum_apply _ hA, Measure.sum_apply _ hA]
    simp only [smul_apply, smul_eq_mul]
    let f₁ : ℝ × ℝ → ℝ≥0∞ := fun x => (if x ∈ S₁ then (d₁ x : ℝ≥0∞) else 0) * (Measure.dirac x) A
    let f₂ : ℝ × ℝ → ℝ≥0∞ := fun x => (if x ∈ S₂ then (d₂ x : ℝ≥0∞) else 0) * (Measure.dirac x) A
    have hsplit1 : ∑' x : ↥(S₁ ∪ S₂), f₁ x.1 = ∑' x : S₁, (d₁ x.1 : ℝ≥0∞) * (Measure.dirac x.1) A := by
      rw [tsum_subtype (S₁ ∪ S₂) f₁, tsum_subtype S₁ (fun x => (d₁ x : ℝ≥0∞) * (Measure.dirac x) A)]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ S₁
      · simp [f₁, Set.indicator, hx, Set.mem_union]
      · simp [f₁, Set.indicator, hx]
    have hsplit2 : ∑' x : ↥(S₁ ∪ S₂), f₂ x.1 = ∑' x : S₂, (d₂ x.1 : ℝ≥0∞) * (Measure.dirac x.1) A := by
      rw [tsum_subtype (S₁ ∪ S₂) f₂, tsum_subtype S₂ (fun x => (d₂ x : ℝ≥0∞) * (Measure.dirac x) A)]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ S₂
      · simp [f₂, Set.indicator, hx, Set.mem_union]
      · simp [f₂, Set.indicator, hx]
    have hterm : (∑' x : ↥(S₁ ∪ S₂), (d x.1 : ℝ≥0∞) * (Measure.dirac x.1) A) =
        ∑' x : ↥(S₁ ∪ S₂), (f₁ x.1 + f₂ x.1) := by
      refine tsum_congr fun x => ?_
      simp only [f₁, f₂, d]; push_cast; ring
    rw [hterm, tsum_add, hsplit1, hsplit2]

lemma isSwapInvariantMeasure_add_swap (σ : Measure (ℝ × ℝ)) :
    IsSwapInvariantMeasure (σ + Measure.map Prod.swap σ) := by
  unfold IsSwapInvariantMeasure
  rw [Measure.map_add _ _ measurable_swap, Measure.map_map measurable_swap measurable_swap]
  have hid : Prod.swap ∘ Prod.swap = (id : ℝ × ℝ → ℝ × ℝ) := by ext p <;> rfl
  rw [hid, Measure.map_id, add_comm]

lemma integrable_exp_cosh_2d {a bL bR : ℝ} (ha0 : 0 ≤ a) (hbL : 0 < bL) (hbR : 0 < bR) :
    Integrable (fun r : ℝ × ℝ =>
      Real.exp (-π * (bL * r.1 ^ 2 + bR * r.2 ^ 2)) *
        Real.cosh (π / 2 * Real.sqrt a * r.1) * Real.cosh (π / 2 * Real.sqrt a * r.2)) volume := by
  let C : ℝ := Real.exp (π * a / (4 * bL) + π * a / (4 * bR))
  have h1d : ∀ (b x : ℝ), 0 < b →
      Real.cosh (π / 2 * Real.sqrt a * x) ≤
        Real.exp (π * a / (4 * b)) * Real.exp (π * (b / 4) * x ^ 2) := fun b x hb => by
    have hc_nn : 0 ≤ π / 2 * Real.sqrt a := by positivity
    have hcosh : Real.cosh (π / 2 * Real.sqrt a * x) ≤
        Real.exp (π / 2 * Real.sqrt a * |x|) := by
      calc Real.cosh (π / 2 * Real.sqrt a * x)
          = (Real.exp (π / 2 * Real.sqrt a * x) + Real.exp (-(π / 2 * Real.sqrt a * x))) / 2 :=
            Real.cosh_eq _
        _ ≤ (Real.exp (π / 2 * Real.sqrt a * |x|) + Real.exp (π / 2 * Real.sqrt a * |x|)) / 2 := by
            refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) zero_le_two
            · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self x) hc_nn)
            · rw [← mul_neg]
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs x) hc_nn)
        _ = Real.exp (π / 2 * Real.sqrt a * |x|) := by ring
    refine hcosh.trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (Real.sqrt (a / (2 * b)) - Real.sqrt (b / 2) * |x|) ^ 2 := sq_nonneg _
    have ham : Real.sqrt a * |x| ≤ a / (2 * b) + (b / 2) * x ^ 2 := by
      have h1 : Real.sqrt (a / (2 * b)) * (Real.sqrt (b / 2) * |x|) = Real.sqrt a * |x| / 2 := by
        rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg ha0 (by positivity))]
        have hdiv : a / (2 * b) * (b / 2) = a / 2 ^ 2 := by field_simp
        rw [hdiv, Real.sqrt_div ha0, Real.sqrt_sq zero_le_two]
        ring
      have hsq1 : Real.sqrt (a / (2 * b)) ^ 2 = a / (2 * b) := Real.sq_sqrt (by positivity)
      have hsq2 : (Real.sqrt (b / 2) * |x|) ^ 2 = (b / 2) * x ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      nlinarith
    have hpi : 0 ≤ π / 2 := by positivity
    calc π / 2 * Real.sqrt a * |x| = π / 2 * (Real.sqrt a * |x|) := by ring
      _ ≤ π / 2 * (a / (2 * b) + (b / 2) * x ^ 2) := mul_le_mul_of_nonneg_left ham hpi
      _ = π * a / (4 * b) + π * (b / 4) * x ^ 2 := by ring
  have hdom : Integrable (fun r : ℝ × ℝ => C * Real.exp (-π * ((3 * bL / 4) * r.1 ^ 2 + (3 * bR / 4) * r.2 ^ 2)))
      volume := by
    have h1 := integrable_exp_neg_mul_sq (by positivity : 0 < π * (3 * bL / 4))
    have h2 := integrable_exp_neg_mul_sq (by positivity : 0 < π * (3 * bR / 4))
    rw [Measure.volume_eq_prod]
    refine ((h1.mul_prod h2).congr (Eventually.of_forall fun r => ?_)).const_mul C
    dsimp only
    rw [← Real.exp_add]
    congr 1; ring
  refine hdom.mono' ?_ (Eventually.of_forall fun r => ?_)
  · exact (((Real.continuous_exp.comp (by fun_prop)).mul
      (Real.continuous_cosh.comp (by fun_prop))).mul
      (Real.continuous_cosh.comp (by fun_prop))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
      (Real.cosh_pos _).le)]
    have hL := h1d bL r.1 hbL
    have hR := h1d bR r.2 hbR
    calc Real.exp (-π * (bL * r.1 ^ 2 + bR * r.2 ^ 2)) *
            Real.cosh (π / 2 * Real.sqrt a * r.1) * Real.cosh (π / 2 * Real.sqrt a * r.2)
        ≤ Real.exp (-π * (bL * r.1 ^ 2 + bR * r.2 ^ 2)) *
            (Real.exp (π * a / (4 * bL)) * Real.exp (π * (bL / 4) * r.1 ^ 2)) *
            (Real.exp (π * a / (4 * bR)) * Real.exp (π * (bR / 4) * r.2 ^ 2)) := by gcongr
      _ = C * Real.exp (-π * ((3 * bL / 4) * r.1 ^ 2 + (3 * bR / 4) * r.2 ^ 2)) := by
          dsimp [C]; simp_rw [mul_assoc, ← Real.exp_add]; congr 1; ring

/-! ### Section 2: Zero-seminorm vanishing and 2D Virasoro counting bound (`int:2d-counting`) -/

lemma SpinTestClass.eq_zero_of_spinM2_eq_zero {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ}
    (hΦ : SpinTestClass a Φ) (h0 : spinM2 a Φ = 0) : ∀ r : ℝ × ℝ, Φ r = 0 := by
  have ha0 : 0 < a := by linarith
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hint : Integrable (fun p : ℝ × ℝ => |Φ p| * spinV1 a p.1 * spinV1 a p.2) volume :=
    hΦ.int_M2
  have hnn : ∀ p : ℝ × ℝ, 0 ≤ |Φ p| * spinV1 a p.1 * spinV1 a p.2 := fun p =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (spinV1_nonneg ha p.1)) (spinV1_nonneg ha p.2)
  have hae : ∀ᵐ p : ℝ × ℝ ∂volume, |Φ p| * spinV1 a p.1 * spinV1 a p.2 = 0 :=
    (integral_eq_zero_iff_of_nonneg hnn hint).mp h0
  have hcont : Continuous (fun p : ℝ × ℝ => |Φ p| * spinV1 a p.1 * spinV1 a p.2) := by
    have hV1 : Continuous (spinV1 a) := by unfold spinV1; fun_prop
    exact ((hΦ.cont.abs).mul (hV1.comp continuous_fst)).mul (hV1.comp continuous_snd)
  have hopen : IsOpen {p : ℝ × ℝ | |Φ p| * spinV1 a p.1 * spinV1 a p.2 ≠ 0} :=
    isOpen_compl_singleton.preimage hcont
  have hnull : volume {p : ℝ × ℝ | |Φ p| * spinV1 a p.1 * spinV1 a p.2 ≠ 0} = 0 := by
    rwa [← ae_iff]
  have hempty : {p : ℝ × ℝ | |Φ p| * spinV1 a p.1 * spinV1 a p.2 ≠ 0} = ∅ := by
    by_contra hne
    have hpos := hopen.measure_pos volume (Set.nonempty_iff_ne_empty.mpr hne)
    exact hpos.ne' hnull
  have hnz_eq : ∀ p : ℝ × ℝ, p.1 ≠ 0 → p.2 ≠ 0 → Φ p = 0 := by
    intro p hp1 hp2
    have hV1 : 0 < spinV1 a p.1 := lt_of_lt_of_le (by
      have hmin : 0 < min 1 (Real.sqrt a * |p.1|) := lt_min one_pos (mul_pos hsqa (abs_pos.mpr hp1))
      positivity) (spinV1_ge_inv_two_a_exp_min_sq ha p.1)
    have hV2 : 0 < spinV1 a p.2 := lt_of_lt_of_le (by
      have hmin : 0 < min 1 (Real.sqrt a * |p.2|) := lt_min one_pos (mul_pos hsqa (abs_pos.mpr hp2))
      positivity) (spinV1_ge_inv_two_a_exp_min_sq ha p.2)
    have h0' : |Φ p| * spinV1 a p.1 * spinV1 a p.2 = 0 := by
      by_contra hc
      have : p ∈ ({p : ℝ × ℝ | |Φ p| * spinV1 a p.1 * spinV1 a p.2 ≠ 0} : Set (ℝ × ℝ)) := hc
      rw [hempty] at this
      exact this
    have h_abs : |Φ p| = 0 := by
      rcases mul_eq_zero.mp h0' with h | h
      · rcases mul_eq_zero.mp h with h1 | h2
        · exact h1
        · exact absurd h2 hV1.ne'
      · exact absurd h hV2.ne'
    exact abs_eq_zero.mp h_abs
  have hdense : Dense {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0} := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨p, hp⟩
    rw [Metric.isOpen_iff] at hUo
    obtain ⟨r, hr0, hball⟩ := hUo p hp
    let δ₁ : ℝ := if p.1 = 0 then r / 3 else 0
    let δ₂ : ℝ := if p.2 = 0 then r / 3 else 0
    have hmem : (p.1 + δ₁, p.2 + δ₂) ∈ U := by
      refine hball ?_
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ ?_
      · dsimp [δ₁]; split_ifs
        · simp [abs_of_pos hr0]; linarith
        · simpa [Real.dist_eq] using hr0
      · dsimp [δ₂]; split_ifs
        · simp [abs_of_pos hr0]; linarith
        · simpa [Real.dist_eq] using hr0
    refine ⟨(p.1 + δ₁, p.2 + δ₂), hmem, ?_, ?_⟩
    · dsimp [δ₁]; split_ifs with h <;> simp [h, hr0.ne']
    · dsimp [δ₂]; split_ifs with h <;> simp [h, hr0.ne']
  have hclosed : IsClosed {p : ℝ × ℝ | Φ p = 0} := isClosed_eq hΦ.cont continuous_const
  have hsub : {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0} ⊆ {p : ℝ × ℝ | Φ p = 0} := fun p hp =>
    hnz_eq p hp.1 hp.2
  have huniv : univ ⊆ {p : ℝ × ℝ | Φ p = 0} := by
    rw [← hdense.closure_eq]
    exact hclosed.closure_subset_iff.mpr hsub
  exact fun r => huniv trivial

/-- The canonical `CommonSource` for spinless Virasoro (`w = 1`, `m = 2`, `tv = 4`). -/
noncomputable def virasoroCommonSource : CommonSource where
  src := ShiftSource.ofProblem virasoroProblem
  F :=
    { m := virasoroProblem.m
      μ := virasoroProblem.μ
      hμ := virasoroProblem.hμ
      d := 1
      hd := one_pos }
  a₀ := virasoroProblem.totalShift
  at_ ha :=
    { pos := by rw [virasoroProblem_totalShift] at ha; linarith
      shift := (ofProblem_shiftLE_iff virasoroProblem).mpr ha
      prob_shift := ha
      floor := fun t _ => le_of_eq (by simp only [one_mul, ofProblem_cardyV]; rfl) }

lemma virasoroCommonSource_tv : virasoroCommonSource.src.tv = 4 := by
  unfold virasoroCommonSource ShiftSource.ofProblem
  rw [ofAtoms_tv]
  have hm2 : virasoroProblem.m = 2 := rfl
  have hterm : ∀ s : Finset (Fin virasoroProblem.m), |(-1 : ℝ) ^ s.card| = 1 := fun s => by
    rw [abs_pow, abs_neg, abs_one, one_pow]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    hm2, Nat.reducePow, nsmul_eq_mul, mul_one, Nat.cast_ofNat]

/-- **2D counting bound** (`integrality_spin.tex`, `int:2d-counting`):
for `a ≥ 2`, `1 ≤ T₀`, and any crossing measure `meas` on `X ⊆ spinConeB 0 ∩ {t_L + t_R ≥ T₀}`,
for every `R ≥ 1`, `meas.ν (spinSquareMap '' [0, R]^2) ≤ 12 R exp(6π a + 4π √a R)`. -/
theorem spin_2d_counting_bound {a T₀ R : ℝ} (ha : 2 ≤ a) (hT₀ : 1 ≤ T₀) (hR : 1 ≤ R)
    {X : Set (ℝ × ℝ)} (hX : X ⊆ spinConeB 0 ∩ {p : ℝ × ℝ | T₀ ≤ p.1 + p.2})
    (meas : SpinCrossingMeasureOn a X) :
    meas.ν.real (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R)) ≤
      12 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R) := by
  have ha0 : 0 ≤ a := by linarith
  have hT₀_nn : 0 ≤ T₀ := by linarith
  have hX_sum0 : X ⊆ {p : ℝ × ℝ | 0 ≤ p.1 + p.2} := fun p hp => hT₀_nn.trans (hX hp).2
  let rmeas := meas.toRadAdmissible hX_sum0
  have hrad_supp : rmeas.ν (Ici T₀)ᶜ = 0 := by
    rw [Set.compl_Ici]
    exact meas.toRadAdmissible_atGap hT₀_nn (fun p hp => (hX hp).2)
  let smeas : SourceCrossingMeasure virasoroCommonSource.src a :=
    { ν := rmeas.ν
      supp_nonneg := rmeas.supp_nonneg
      finite_laplace := rmeas.finite_laplace
      crossing := fun {β} hβ => by
        simpa [virasoroCommonSource, ofProblem_w, ofProblem_cardyDensity] using rmeas.crossing hβ }
  have ha_ge : max virasoroCommonSource.a₀ (max 1 (virasoroCommonSource.src.w : ℝ)) ≤ a := by
    simp only [virasoroCommonSource, virasoroProblem_totalShift, ofProblem_w, virasoroProblem_w,
      Nat.cast_one]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hT_ge : max 1 (virasoroCommonSource.src.w : ℝ) ≤ T₀ := by
    simp only [virasoroCommonSource, ofProblem_w, virasoroProblem_w, Nat.cast_one, max_self]
    exact hT₀
  have hcount := (commonSource_counting_bound virasoroCommonSource ha_ge hT_ge smeas hrad_supp).2
    (R ^ 2) (one_le_pow₀ hR)
  have hfin_icc : rmeas.ν (Icc T₀ (R ^ 2)) ≠ ⊤ := by
    have hlap := (rmeas.finite_laplace one_pos).2
    have hle_lint : ENNReal.ofReal (Real.exp (-2 * π * R ^ 2)) * rmeas.ν (Icc T₀ (R ^ 2)) ≤
        ∫⁻ t in Ici 0, ‖Real.exp (-2 * π * 1 * t)‖ₑ ∂rmeas.ν := by
      calc ENNReal.ofReal (Real.exp (-2 * π * R ^ 2)) * rmeas.ν (Icc T₀ (R ^ 2))
          = ∫⁻ _ in Icc T₀ (R ^ 2), ENNReal.ofReal (Real.exp (-2 * π * R ^ 2)) ∂rmeas.ν := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ t in Icc T₀ (R ^ 2), ‖Real.exp (-2 * π * 1 * t)‖ₑ ∂rmeas.ν := by
            refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_pos _).le]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [ht.2, Real.pi_pos]))
        _ ≤ ∫⁻ t in Ici 0, ‖Real.exp (-2 * π * 1 * t)‖ₑ ∂rmeas.ν :=
            lintegral_mono_set (fun t ht => hT₀_nn.trans ht.1)
    have hmul_lt : ENNReal.ofReal (Real.exp (-2 * π * R ^ 2)) * rmeas.ν (Icc T₀ (R ^ 2)) < ⊤ :=
      lt_of_le_of_lt hle_lint hlap
    intro htop
    rw [htop] at hmul_lt
    have hc_pos : ENNReal.ofReal (Real.exp (-2 * π * R ^ 2)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [ENNReal.mul_top hc_pos] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  have hle_meas : meas.ν (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R)) ≤ rmeas.ν (Icc T₀ (R ^ 2)) := by
    have hsplit : spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R) ⊆
        Xᶜ ∪ ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Icc T₀ (R ^ 2)) := by
      rintro t ⟨r, ⟨hr1, hr2⟩, rfl⟩
      by_cases htX : spinSquareMap r ∈ X
      · right
        simp only [Set.mem_preimage, Set.mem_Icc, spinSquareMap]
        refine ⟨(hX htX).2, ?_⟩
        nlinarith [hr1.1, hr1.2, hr2.1, hr2.2]
      · exact Or.inl htX
    calc meas.ν (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R))
        ≤ meas.ν (Xᶜ ∪ ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Icc T₀ (R ^ 2))) := measure_mono hsplit
      _ ≤ meas.ν Xᶜ + meas.ν ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Icc T₀ (R ^ 2)) :=
          measure_union_le _ _
      _ = rmeas.ν (Icc T₀ (R ^ 2)) := by
          rw [meas.supp, zero_add]
          have hmap : meas.ν ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Icc T₀ (R ^ 2)) =
              (spinRadMarginal meas.ν) (Icc T₀ (R ^ 2)) :=
            (Measure.map_apply (measurable_fst.add measurable_snd) measurableSet_Icc).symm
          exact hmap
  have hreal_le : meas.ν.real (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R)) ≤ smeas.ν.real (Icc T₀ (R ^ 2)) :=
    ENNReal.toReal_mono hfin_icc hle_meas
  refine hreal_le.trans (hcount.trans_eq ?_)
  rw [virasoroCommonSource_tv]
  have hpow : (R ^ 2) ^ (((virasoroCommonSource.src.w : ℝ)) / 2) = R := by
    simp only [virasoroCommonSource, ofProblem_w, virasoroProblem_w, Nat.cast_one]
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul (by linarith)]
    norm_num
  have hsqrt : Real.sqrt (a * R ^ 2) = Real.sqrt a * R := by
    rw [Real.sqrt_mul ha0, Real.sqrt_sq (by linarith)]
  rw [hpow, hsqrt]
  ring_nf

/-! ### Section 3: Staircase support and Step 1 reserve measure -/

/-- Fine grid subdivision count `N₀ = ⌈4 √(2 T_log)⌉`. -/
noncomputable def spinN0 (T_log : ℝ) : ℕ := Nat.ceil (4 * Real.sqrt (2 * T_log))

/-- Fine grid step size `h₀ = 1 / N₀`. -/
noncomputable def spinH0 (T_log : ℝ) : ℝ := 1 / (spinN0 T_log : ℝ)

/-- Coarse transition radius `R_* = ⌈√(2 T_log)⌉ + 1`. -/
noncomputable def spinRStar (T_log : ℝ) : ℕ := Nat.ceil (Real.sqrt (2 * T_log)) + 1

/-- Initial empty-square count `p₀ = ⌊N₀ √T_log⌋ - 1`. -/
noncomputable def spinP0 (T_log : ℝ) : ℕ := Nat.floor ((spinN0 T_log : ℝ) * Real.sqrt T_log) - 1

/-- Index set `ℐ₀` of allowed fine squares above `2 T_log`. -/
def staircaseIdx (T_log : ℝ) : Set (ℕ × ℕ) :=
  {pq : ℕ × ℕ | 2 * T_log < ((pq.1 + 1 : ℝ) * spinH0 T_log) ^ 2 +
    ((pq.2 + 1 : ℝ) * spinH0 T_log) ^ 2}

/-- Staircase support `X` in `r`-coordinates `[0, ∞)^2`. -/
noncomputable def staircaseR (T_log : ℝ) : Set (ℝ × ℝ) :=
  ⋃ pq ∈ staircaseIdx T_log,
    Icc ((pq.1 : ℝ) * spinH0 T_log) (((pq.1 : ℝ) + 1) * spinH0 T_log) ×ˢ
      Icc ((pq.2 : ℝ) * spinH0 T_log) (((pq.2 : ℝ) + 1) * spinH0 T_log)

/-- Staircase support `X_t` in `(t_L, t_R)` energy coordinates. -/
noncomputable def staircaseT (T_log : ℝ) : Set (ℝ × ℝ) := spinSquareMap '' staircaseR T_log

/-- Uniform reserve coefficient `δ(a) = 1 / (600 a^{6/7})`. -/
noncomputable def spinDelta (a : ℝ) : ℝ := 1 / (600 * a ^ (6 / 7 : ℝ))

lemma spinDelta_pos {a : ℝ} (ha : 0 < a) : 0 < spinDelta a := by
  unfold spinDelta; positivity

lemma spinDelta_le_one {a : ℝ} (ha : 1 ≤ a) : spinDelta a ≤ 1 := by
  unfold spinDelta
  rw [div_le_one (by positivity)]
  have ha1 : (1 : ℝ) ≤ a ^ (6 / 7 : ℝ) := Real.one_le_rpow ha (by norm_num)
  linarith

lemma spinN0_pos {T_log : ℝ} (hT : 0 < T_log) : 0 < spinN0 T_log := by
  unfold spinN0
  exact Nat.ceil_pos.mpr (by positivity)

lemma spinH0_pos {T_log : ℝ} (hT : 0 < T_log) : 0 < spinH0 T_log := by
  unfold spinH0
  exact div_pos one_pos (Nat.cast_pos.mpr (spinN0_pos hT))

lemma spinH0_le {T_log : ℝ} (hT : 0 < T_log) :
    spinH0 T_log ≤ 1 / (4 * Real.sqrt (2 * T_log)) := by
  unfold spinH0 spinN0
  have h1 : 4 * Real.sqrt (2 * T_log) ≤ (Nat.ceil (4 * Real.sqrt (2 * T_log)) : ℝ) := Nat.le_ceil _
  exact one_div_le_one_div_of_le (by positivity) h1

lemma staircaseIdx_swap {T_log : ℝ} {pq : ℕ × ℕ} (h : pq ∈ staircaseIdx T_log) :
    pq.swap ∈ staircaseIdx T_log := by
  dsimp [staircaseIdx] at h ⊢
  linarith only [h]

lemma staircaseIdx_up_fst {T_log : ℝ} {p q : ℕ} (hpq : (p, q) ∈ staircaseIdx T_log)
    (hT : 0 < T_log) : (p + 1, q) ∈ staircaseIdx T_log := by
  dsimp [staircaseIdx] at hpq ⊢
  have hh0 : 0 ≤ spinH0 T_log := (spinH0_pos hT).le
  have hle : ((p : ℝ) + 1) * spinH0 T_log ≤ (((p + 1 : ℕ) : ℝ) + 1) * spinH0 T_log := by
    push_cast; gcongr; linarith
  have hsq : (((p : ℝ) + 1) * spinH0 T_log) ^ 2 ≤
      ((((p + 1 : ℕ) : ℝ) + 1) * spinH0 T_log) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hle 2
  linarith only [hpq, hsq]

lemma staircaseIdx_up_snd {T_log : ℝ} {p q : ℕ} (hpq : (p, q) ∈ staircaseIdx T_log)
    (hT : 0 < T_log) : (p, q + 1) ∈ staircaseIdx T_log := by
  dsimp [staircaseIdx] at hpq ⊢
  have hh0 : 0 ≤ spinH0 T_log := (spinH0_pos hT).le
  have hle : ((q : ℝ) + 1) * spinH0 T_log ≤ (((q + 1 : ℕ) : ℝ) + 1) * spinH0 T_log := by
    push_cast; gcongr; linarith
  have hsq : (((q : ℝ) + 1) * spinH0 T_log) ^ 2 ≤
      ((((q + 1 : ℕ) : ℝ) + 1) * spinH0 T_log) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  linarith only [hpq, hsq]

lemma staircaseR_subset_quadrant {T_log : ℝ} (hT : 0 < T_log) :
    staircaseR T_log ⊆ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
  rintro r hr
  simp only [staircaseR, Set.mem_iUnion, Set.mem_prod, Set.mem_Icc, exists_prop] at hr
  rcases hr with ⟨pq, -, ⟨hp1, _⟩, ⟨hq1, _⟩⟩
  have hh0 := (spinH0_pos hT).le
  exact ⟨le_trans (by positivity) hp1, le_trans (by positivity) hq1⟩

lemma isSwapInvariantSet_staircaseR (T_log : ℝ) : IsSwapInvariantSet (staircaseR T_log) := by
  rintro r hr
  simp only [staircaseR, Set.mem_iUnion, Set.mem_prod, Set.mem_Icc, exists_prop] at hr ⊢
  rcases hr with ⟨pq, hpq, hr1, hr2⟩
  exact ⟨pq.swap, staircaseIdx_swap hpq, hr2, hr1⟩

lemma isClosed_staircaseR {T_log : ℝ} (hT : 0 < T_log) : IsClosed (staircaseR T_log) := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro r hr
  have hh0 := spinH0_pos hT
  let M : ℕ := Nat.ceil ((max 0 (r.1 + 1)) / spinH0 T_log) + 1
  let N : ℕ := Nat.ceil ((max 0 (r.2 + 1)) / spinH0 T_log) + 1
  let S_fin : Finset (ℕ × ℕ) :=
    Finset.filter (fun pq => pq ∈ staircaseIdx T_log) (Finset.range M ×ˢ Finset.range N)
  let F : Set (ℝ × ℝ) := ⋃ pq ∈ S_fin,
    Icc ((pq.1 : ℝ) * spinH0 T_log) (((pq.1 : ℝ) + 1) * spinH0 T_log) ×ˢ
      Icc ((pq.2 : ℝ) * spinH0 T_log) (((pq.2 : ℝ) + 1) * spinH0 T_log)
  have hFc : IsClosed F :=
    isClosed_biUnion_finset fun pq _ => isClosed_Icc.prod isClosed_Icc
  let U : Set (ℝ × ℝ) := (Iio (r.1 + 1) ×ˢ Iio (r.2 + 1)) ∩ Fᶜ
  refine ⟨U, fun q hq hqR => ?_, (isOpen_Iio.prod isOpen_Iio).inter hFc.isOpen_compl, ?_⟩
  · simp only [staircaseR, Set.mem_iUnion, Set.mem_prod, Set.mem_Icc, exists_prop] at hqR
    rcases hqR with ⟨pq, hpq, hq1, hq2⟩
    have hM : pq.1 < M := by
      have hp_le : (pq.1 : ℝ) ≤ (max 0 (r.1 + 1)) / spinH0 T_log := by
        rw [le_div_iff₀ hh0]
        exact hq1.1.trans (hq.1.1.le.trans (le_max_right _ _))
      have hceil : (pq.1 : ℝ) ≤ (Nat.ceil ((max 0 (r.1 + 1)) / spinH0 T_log) : ℝ) :=
        hp_le.trans (Nat.le_ceil _)
      exact_mod_cast lt_of_le_of_lt hceil (by linarith :
        (Nat.ceil ((max 0 (r.1 + 1)) / spinH0 T_log) : ℝ) <
          (Nat.ceil ((max 0 (r.1 + 1)) / spinH0 T_log) : ℝ) + 1)
    have hN : pq.2 < N := by
      have hq_le : (pq.2 : ℝ) ≤ (max 0 (r.2 + 1)) / spinH0 T_log := by
        rw [le_div_iff₀ hh0]
        exact hq2.1.trans (hq.1.2.le.trans (le_max_right _ _))
      have hceil : (pq.2 : ℝ) ≤ (Nat.ceil ((max 0 (r.2 + 1)) / spinH0 T_log) : ℝ) :=
        hq_le.trans (Nat.le_ceil _)
      exact_mod_cast lt_of_le_of_lt hceil (by linarith :
        (Nat.ceil ((max 0 (r.2 + 1)) / spinH0 T_log) : ℝ) <
          (Nat.ceil ((max 0 (r.2 + 1)) / spinH0 T_log) : ℝ) + 1)
    apply hq.2
    simp only [F, S_fin, Set.mem_iUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      exists_prop]
    exact ⟨pq, ⟨⟨hM, hN⟩, hpq⟩, hq1, hq2⟩
  · refine ⟨⟨by simp, by simp⟩, fun hrF => hr ?_⟩
    simp only [F, S_fin, Set.mem_iUnion, Finset.mem_filter, exists_prop] at hrF
    rcases hrF with ⟨pq, ⟨_, hpq⟩, h1, h2⟩
    exact Set.mem_iUnion.mpr ⟨pq, Set.mem_iUnion.mpr ⟨hpq, h1, h2⟩⟩

lemma liouvilleCone_subset_staircaseT {T_log : ℝ} (hT : 0 < T_log) :
    liouvilleCone T_log ⊆ staircaseT T_log := by
  intro t ⟨ht1, ht2, htSum⟩
  have hh0 := spinH0_pos hT
  let r := spinSqrtMap t
  have hr1 : 0 ≤ r.1 := Real.sqrt_nonneg _
  have hr2 : 0 ≤ r.2 := Real.sqrt_nonneg _
  let p : ℕ := Nat.floor (r.1 / spinH0 T_log)
  let q : ℕ := Nat.floor (r.2 / spinH0 T_log)
  have hp1 : (p : ℝ) * spinH0 T_log ≤ r.1 :=
    (le_div_iff₀ hh0).mp (Nat.floor_le (div_nonneg hr1 hh0.le))
  have hp2 : r.1 < ((p : ℝ) + 1) * spinH0 T_log :=
    (div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one _)
  have hq1 : (q : ℝ) * spinH0 T_log ≤ r.2 :=
    (le_div_iff₀ hh0).mp (Nat.floor_le (div_nonneg hr2 hh0.le))
  have hq2 : r.2 < ((q : ℝ) + 1) * spinH0 T_log :=
    (div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one _)
  have hpq : (p, q) ∈ staircaseIdx T_log := by
    dsimp [staircaseIdx]
    have hs1 : r.1 ^ 2 < (((p : ℝ) + 1) * spinH0 T_log) ^ 2 := by nlinarith
    have hs2 : r.2 ^ 2 < (((q : ℝ) + 1) * spinH0 T_log) ^ 2 := by nlinarith
    have hsum_eq : r.1 ^ 2 + r.2 ^ 2 = 2 * (t.1 + t.2) := by
      dsimp [r, spinSqrtMap]; rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
    linarith
  refine ⟨r, ?_, spinSquareMap_spinSqrtMap ht1 ht2⟩
  exact Set.mem_iUnion.mpr ⟨(p, q), Set.mem_iUnion.mpr ⟨hpq, ⟨hp1, hp2.le⟩, ⟨hq1, hq2.le⟩⟩⟩

lemma staircaseT_subset_liouvilleCone {T_log : ℝ} (hT : 1 ≤ T_log) :
    staircaseT T_log ⊆ liouvilleCone (T_log - 1 / 2) := by
  have hT0 : 0 < T_log := by linarith
  have hh0 := spinH0_pos hT0
  have hh0_le := spinH0_le hT0
  rintro _ ⟨r, hr, rfl⟩
  simp only [staircaseR, Set.mem_iUnion, Set.mem_prod, Set.mem_Icc, exists_prop] at hr
  rcases hr with ⟨⟨p, q⟩, hpq, ⟨hr1_lo, hr1_hi⟩, ⟨hr2_lo, hr2_hi⟩⟩
  have hr1_nn : 0 ≤ r.1 := le_trans (by positivity) hr1_lo
  have hr2_nn : 0 ≤ r.2 := le_trans (by positivity) hr2_lo
  have hmem := spinSquareMap_mem_quadrant r
  refine ⟨hmem.1, hmem.2, ?_⟩
  dsimp [staircaseIdx] at hpq
  set h := spinH0 T_log
  have hbound : 2 * T_log < (r.1 + h) ^ 2 + (r.2 + h) ^ 2 := by
    have h1 : ((p : ℝ) + 1) * h ≤ r.1 + h := by linarith
    have h2 : ((q : ℝ) + 1) * h ≤ r.2 + h := by linarith
    have hsq1 : (((p : ℝ) + 1) * h) ^ 2 ≤ (r.1 + h) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hsq2 : (((q : ℝ) + 1) * h) ^ 2 ≤ (r.2 + h) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    linarith
  set S : ℝ := Real.sqrt (r.1 ^ 2 + r.2 ^ 2)
  have hS_sq : S ^ 2 = r.1 ^ 2 + r.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hCS : r.1 + r.2 ≤ Real.sqrt 2 * S := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two, hS_sq]
    nlinarith [sq_nonneg (r.1 - r.2)]
  have htri : (r.1 + h) ^ 2 + (r.2 + h) ^ 2 ≤ (S + Real.sqrt 2 * h) ^ 2 := by
    calc (r.1 + h) ^ 2 + (r.2 + h) ^ 2
        = S ^ 2 + 2 * h * (r.1 + r.2) + 2 * h ^ 2 := by rw [hS_sq]; ring
      _ ≤ S ^ 2 + 2 * h * (Real.sqrt 2 * S) + (Real.sqrt 2 * h) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt zero_le_two]
          gcongr
      _ = (S + Real.sqrt 2 * h) ^ 2 := by ring
  have hsqrt_lt : Real.sqrt (2 * T_log) < S + Real.sqrt 2 * h :=
    (Real.sqrt_lt' (by positivity)).mpr (hbound.trans_le htri)
  have hsub : Real.sqrt (2 * T_log) - Real.sqrt 2 * h < S := by linarith
  have hrem : 4 * h * Real.sqrt T_log ≤ 1 / Real.sqrt 2 := by
    calc 4 * h * Real.sqrt T_log
        ≤ 4 * (1 / (4 * Real.sqrt (2 * T_log))) * Real.sqrt T_log := by gcongr
      _ = Real.sqrt T_log / (Real.sqrt 2 * Real.sqrt T_log) := by
          rw [Real.sqrt_mul zero_le_two]; ring
      _ = 1 / Real.sqrt 2 := by
          have hsT : Real.sqrt T_log ≠ 0 := (Real.sqrt_pos.mpr hT0).ne'
          field_simp
  have hr2_ge1 : (1 / Real.sqrt 2 : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hpos_lhs : 0 ≤ Real.sqrt (2 * T_log) - Real.sqrt 2 * h := by
    have h4 : 4 * h * Real.sqrt T_log ≤ 1 := hrem.trans hr2_ge1.le
    have h2h : Real.sqrt 2 * h ≤ 1 / 4 := by
      have hsT : 1 ≤ Real.sqrt T_log := Real.one_le_sqrt.mpr hT
      have hs2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      calc Real.sqrt 2 * h
          ≤ Real.sqrt 2 * (1 / (4 * Real.sqrt (2 * T_log))) := by gcongr
        _ = 1 / (4 * Real.sqrt T_log) := by
            rw [Real.sqrt_mul zero_le_two]
            have hTpos' : Real.sqrt T_log ≠ 0 := (Real.sqrt_pos.mpr hT0).ne'
            field_simp [hs2pos.ne', hTpos']
        _ ≤ 1 / (4 * 1) := by gcongr
        _ = 1 / 4 := by norm_num
    have hs2T : 1 ≤ Real.sqrt (2 * T_log) := Real.one_le_sqrt.mpr (by linarith)
    linarith
  have hS_ge : (Real.sqrt (2 * T_log) - Real.sqrt 2 * h) ^ 2 ≤ S ^ 2 :=
    pow_le_pow_left₀ hpos_lhs hsub.le 2
  have hexp : (Real.sqrt (2 * T_log) - Real.sqrt 2 * h) ^ 2 =
      2 * T_log - 4 * h * Real.sqrt T_log + 2 * h ^ 2 := by
    have h2T : Real.sqrt (2 * T_log) ^ 2 = 2 * T_log := Real.sq_sqrt (by positivity)
    have hs22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hmul : Real.sqrt (2 * T_log) * Real.sqrt 2 = 2 * Real.sqrt T_log := by
      rw [Real.sqrt_mul zero_le_two]; ring_nf; rw [Real.sq_sqrt zero_le_two]; ring
    nlinarith
  rw [hexp, hS_sq] at hS_ge
  have h2h_nn : 0 ≤ 2 * h ^ 2 := by positivity
  have hsum2 : 2 * (T_log - 1 / 2) ≤ r.1 ^ 2 + r.2 ^ 2 := by linarith
  dsimp [spinSquareMap]
  linarith

lemma staircaseR_disjoint_initial {T_log : ℝ} (hT : 1 ≤ T_log) :
    (Iio ((spinP0 T_log : ℝ) * spinH0 T_log) ×ˢ Iio ((spinP0 T_log : ℝ) * spinH0 T_log)) ∩
      staircaseR T_log = ∅ := by
  have hT0 : 0 < T_log := by linarith
  have hh0 := spinH0_pos hT0
  ext r
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hr1, hr2⟩ hrR
  simp only [staircaseR, Set.mem_iUnion, Set.mem_prod, Set.mem_Icc, exists_prop] at hrR
  rcases hrR with ⟨⟨p, q⟩, hpq, ⟨hp1, _⟩, ⟨hq1, _⟩⟩
  have hp_lt : p < spinP0 T_log := by
    by_contra hge; push Not at hge
    have : (spinP0 T_log : ℝ) * spinH0 T_log ≤ (p : ℝ) * spinH0 T_log :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hh0.le
    linarith
  have hq_lt : q < spinP0 T_log := by
    by_contra hge; push Not at hge
    have : (spinP0 T_log : ℝ) * spinH0 T_log ≤ (q : ℝ) * spinH0 T_log :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hh0.le
    linarith
  have hp1_le : (p : ℝ) + 1 ≤ spinP0 T_log := by exact_mod_cast hp_lt
  have hq1_le : (q : ℝ) + 1 ≤ spinP0 T_log := by exact_mod_cast hq_lt
  have hp0_lt : (spinP0 T_log : ℝ) * spinH0 T_log < Real.sqrt T_log := by
    have hfl : ((Nat.floor ((spinN0 T_log : ℝ) * Real.sqrt T_log) : ℕ) : ℝ) ≤
        (spinN0 T_log : ℝ) * Real.sqrt T_log := Nat.floor_le (by positivity)
    have hpos_fl : 1 ≤ Nat.floor ((spinN0 T_log : ℝ) * Real.sqrt T_log) := by
      rw [Nat.one_le_floor_iff]
      have hceil : 4 * Real.sqrt (2 * T_log) ≤ (spinN0 T_log : ℝ) := Nat.le_ceil _
      have hs1 : 1 ≤ Real.sqrt T_log := Real.one_le_sqrt.mpr hT
      have hs2 : 1 ≤ Real.sqrt (2 * T_log) := Real.one_le_sqrt.mpr (by linarith)
      nlinarith
    have hp0_cast : (spinP0 T_log : ℝ) = (Nat.floor ((spinN0 T_log : ℝ) * Real.sqrt T_log) : ℝ) - 1 := by
      unfold spinP0
      rw [Nat.cast_sub hpos_fl, Nat.cast_one]
    rw [hp0_cast, show spinH0 T_log = 1 / (spinN0 T_log : ℝ) from rfl]
    have hNpos : (0 : ℝ) < spinN0 T_log := Nat.cast_pos.mpr (spinN0_pos hT0)
    rw [mul_one_div, div_lt_iff₀ hNpos]
    linarith
  have h1 : ((p : ℝ) + 1) * spinH0 T_log < Real.sqrt T_log :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp1_le hh0.le) hp0_lt
  have h2 : ((q : ℝ) + 1) * spinH0 T_log < Real.sqrt T_log :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq1_le hh0.le) hp0_lt
  have hs1 : (((p : ℝ) + 1) * spinH0 T_log) ^ 2 < T_log := by
    nlinarith [Real.sq_sqrt hT0.le, show 0 ≤ ((p : ℝ) + 1) * spinH0 T_log by positivity]
  have hs2 : (((q : ℝ) + 1) * spinH0 T_log) ^ 2 < T_log := by
    nlinarith [Real.sq_sqrt hT0.le, show 0 ≤ ((q : ℝ) + 1) * spinH0 T_log by positivity]
  dsimp [staircaseIdx] at hpq
  linarith

lemma staircaseR_tail_subset {T_log : ℝ} (hT : 0 < T_log) :
    Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) \
        (Iio (spinRStar T_log : ℝ) ×ˢ Iio (spinRStar T_log : ℝ)) ⊆ staircaseR T_log := by
  intro r ⟨⟨hr1, hr2⟩, hnout⟩
  change 0 ≤ r.1 at hr1
  change 0 ≤ r.2 at hr2
  have hh0 := spinH0_pos hT
  let p : ℕ := Nat.floor (r.1 / spinH0 T_log)
  let q : ℕ := Nat.floor (r.2 / spinH0 T_log)
  have hp1 : (p : ℝ) * spinH0 T_log ≤ r.1 :=
    (le_div_iff₀ hh0).mp (Nat.floor_le (div_nonneg hr1 hh0.le))
  have hp2 : r.1 < ((p : ℝ) + 1) * spinH0 T_log :=
    (div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one _)
  have hq1 : (q : ℝ) * spinH0 T_log ≤ r.2 :=
    (le_div_iff₀ hh0).mp (Nat.floor_le (div_nonneg hr2 hh0.le))
  have hq2 : r.2 < ((q : ℝ) + 1) * spinH0 T_log :=
    (div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one _)
  have hmax : (spinRStar T_log : ℝ) ≤ max r.1 r.2 := by
    rw [Set.mem_prod, Set.mem_Iio, Set.mem_Iio, not_and_or, not_lt, not_lt] at hnout
    rcases hnout with h | h
    · exact h.trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)
  have hR_gt : Real.sqrt (2 * T_log) < (spinRStar T_log : ℝ) := by
    unfold spinRStar; push_cast; linarith [Nat.le_ceil (Real.sqrt (2 * T_log))]
  have hsq_ge : 2 * T_log < r.1 ^ 2 + r.2 ^ 2 := by
    have hlt : Real.sqrt (2 * T_log) < max r.1 r.2 := hR_gt.trans_le hmax
    have h1 : 2 * T_log < (max r.1 r.2) ^ 2 := by
      have := Real.sq_sqrt (by linarith : 0 ≤ 2 * T_log)
      nlinarith [Real.sqrt_nonneg (2 * T_log)]
    have h2 : (max r.1 r.2) ^ 2 ≤ r.1 ^ 2 + r.2 ^ 2 := by
      rcases le_total r.1 r.2 with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg r.1]
      · rw [max_eq_left h]; linarith [sq_nonneg r.2]
    exact h1.trans_le h2
  have hpq : (p, q) ∈ staircaseIdx T_log := by
    dsimp [staircaseIdx]
    have hs1 : r.1 ^ 2 < (((p : ℝ) + 1) * spinH0 T_log) ^ 2 := by nlinarith
    have hs2 : r.2 ^ 2 < (((q : ℝ) + 1) * spinH0 T_log) ^ 2 := by nlinarith
    linarith
  exact Set.mem_iUnion.mpr ⟨(p, q), Set.mem_iUnion.mpr ⟨hpq, ⟨hp1, hp2.le⟩, ⟨hq1, hq2.le⟩⟩⟩

/-- Weighted Lebesgue reserve measure `W_{1/8} 1_{X} dr_L dr_R` on `[0, ∞)^2`. -/
noncomputable def rhoStairR (a T_log : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (staircaseR T_log)).withDensity fun r => ENNReal.ofReal (spinW18 a r)

lemma rhoStairR_swap_invariant (a : ℝ) {T_log : ℝ} (_hT : 0 < T_log) :
    IsSwapInvariantMeasure (rhoStairR a T_log) := by
  unfold IsSwapInvariantMeasure rhoStairR
  have hpreX : Prod.swap ⁻¹' staircaseR T_log = staircaseR T_log := by
    ext r; rw [Set.mem_preimage]
    exact ⟨fun h => by simpa using isSwapInvariantSet_staircaseR T_log _ h,
      fun h => isSwapInvariantSet_staircaseR T_log _ h⟩
  have hmpX : MeasurePreserving Prod.swap (volume.restrict (staircaseR T_log))
      (volume.restrict (staircaseR T_log)) := by
    have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
      rw [Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap
    have h1 := hsw.restrict_preimage_emb
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding (staircaseR T_log)
    change MeasurePreserving Prod.swap (volume.restrict (Prod.swap ⁻¹' staircaseR T_log))
      (volume.restrict (staircaseR T_log)) at h1
    rwa [hpreX] at h1
  ext A hA
  rw [Measure.map_apply measurable_swap hA, withDensity_apply _ (measurable_swap hA),
    withDensity_apply _ hA]
  have hWswap : ∀ r : ℝ × ℝ, spinW18 a r.swap = spinW18 a r := fun r => by
    unfold spinW18; simp [mul_comm]
  calc ∫⁻ r in Prod.swap ⁻¹' A, ENNReal.ofReal (spinW18 a r) ∂(volume.restrict (staircaseR T_log))
      = ∫⁻ r in Prod.swap ⁻¹' A, ENNReal.ofReal (spinW18 a r.swap) ∂(volume.restrict (staircaseR T_log)) := by
          refine setLIntegral_congr_fun (measurable_swap hA) fun r _ => by rw [hWswap]
    _ = ∫⁻ r in A, ENNReal.ofReal (spinW18 a r) ∂(volume.restrict (staircaseR T_log)) :=
          hmpX.setLIntegral_comp_preimage_emb
            (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
            (fun r => ENNReal.ofReal (spinW18 a r)) A

lemma rhoStairR_compl_eq_zero (a : ℝ) {T_log : ℝ} (hT : 0 < T_log) :
    rhoStairR a T_log (staircaseR T_log)ᶜ = 0 := by
  unfold rhoStairR
  have hmX : MeasurableSet (staircaseR T_log) := (isClosed_staircaseR hT).measurableSet
  rw [withDensity_apply _ hmX.compl, Measure.restrict_restrict hmX.compl,
    Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

lemma rhoStairR_integrable_exp {a T_log bL bR : ℝ} (ha0 : 0 ≤ a) (hbL : 0 < bL) (hbR : 0 < bR) :
    Integrable (fun r : ℝ × ℝ => Real.exp (-π * (bL * r.1 ^ 2 + bR * r.2 ^ 2)))
      (rhoStairR a T_log) := by
  have hf_meas : Measurable (fun r : ℝ × ℝ => Real.exp (-π * (bL * r.1 ^ 2 + bR * r.2 ^ 2))) := by
    fun_prop
  have hw_meas : Measurable (fun r : ℝ × ℝ => spinW18 a r) := by
    unfold spinW18; fun_prop
  rw [rhoStairR, integrable_withDensity_iff_integrable_smul₀' hw_meas.ennreal_ofReal.aemeasurable]
  · refine ((integrable_exp_cosh_2d ha0 hbL hbR).restrict).mono' ?_ (Eventually.of_forall fun r => ?_)
    · exact ((ENNReal.measurable_toReal.comp hw_meas.ennreal_ofReal).mul hf_meas).aestronglyMeasurable
    · rw [Real.norm_eq_abs, smul_eq_mul, ENNReal.toReal_ofReal (spinW18_nonneg a r),
        abs_of_nonneg (mul_nonneg (spinW18_nonneg a r) (Real.exp_pos _).le)]
      unfold spinW18; ring_nf; exact le_rfl
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

/-- **Step 1 reserve measure (`int:cont-spin`)**: given `c ≥ 40`, `a = (c - 1) / 12`, `T_log ≥ 3 / 2`,
and the slack obstruction `∀ Φ, ¬ SpinIsSlackFeasible a T_log Φ`, constructs a swap-invariant
crossing measure `ν₀` on `staircaseT T_log` whose pullback `ν₀R` to `staircaseR T_log` satisfies
`δ(a) • rhoStairR a T_log ≤ ν₀R`, finite Gaussian moments, and exact crossing. -/
theorem spin_step1_reserve {c T_log : ℝ} (hc : 40 ≤ c) (hT : 3 / 2 ≤ T_log)
    (hNoSlack : ∀ Φ : ℝ × ℝ → ℝ, ¬ SpinIsSlackFeasible ((c - 1) / 12) T_log Φ) :
    let a := (c - 1) / 12
    ∃ ν₀ : SpinCrossingMeasureOn a (staircaseT T_log),
      IsSwapInvariantMeasure ν₀.ν ∧
      ENNReal.ofReal (spinDelta a) • ((rhoStairR a T_log).map spinSquareMap) ≤ ν₀.ν := by
  intro a
  have ha : 2 ≤ a := by dsimp [a]; linarith
  have ha0 : 0 ≤ a := by linarith
  have hT0 : 0 < T_log := by linarith
  have hT1 : 1 ≤ T_log - 1 / 2 := by linarith
  have hT_half : 0 < T_log - 1 / 2 := by linarith
  have hXc_R : IsClosed (staircaseR T_log) := isClosed_staircaseR hT0
  have hXc_T : IsClosed (staircaseT T_log) :=
    isClosed_spinSquareMap_image hXc_R (staircaseR_subset_quadrant hT0)
  have hXs_T : IsSwapInvariantSet (staircaseT T_log) :=
    isSwapInvariantSet_spinSquareMap_image (isSwapInvariantSet_staircaseR T_log)
  have hXsub : staircaseT T_log ⊆ spinConeB 0 ∩ {p : ℝ × ℝ | (T_log - 1 / 2) ≤ p.1 + p.2} := by
    intro p hp
    have hpL := staircaseT_subset_liouvilleCone (by linarith : 1 ≤ T_log) hp
    exact ⟨⟨by linarith [hpL.1], by linarith [hpL.2.1]⟩, hpL.2.2⟩
  let δ := spinDelta a
  let σ : Measure (ℝ × ℝ) := ENNReal.ofReal δ • ((rhoStairR a T_log).map spinSquareMap)
  have hσ_supp : σ (staircaseT T_log)ᶜ = 0 := by
    dsimp [σ]
    rw [smul_apply, Measure.map_apply measurable_spinSquareMap hXc_T.isOpen_compl.measurableSet]
    have hsub : spinSquareMap ⁻¹' (staircaseT T_log)ᶜ ⊆ (staircaseR T_log)ᶜ := by
      intro r hr hrR; exact hr ⟨r, hrR, rfl⟩
    rw [measure_mono_null hsub (rhoStairR_compl_eq_zero a hT0), smul_eq_mul, mul_zero]
  have hσ_swap : IsSwapInvariantMeasure σ := by
    dsimp [σ]; unfold IsSwapInvariantMeasure
    ext A hA
    rw [Measure.map_apply measurable_swap hA, smul_apply, smul_apply,
      Measure.map_apply measurable_spinSquareMap (measurable_swap hA),
      Measure.map_apply measurable_spinSquareMap hA]
    congr 1
    have hinv := rhoStairR_swap_invariant a hT0
    unfold IsSwapInvariantMeasure at hinv
    calc (rhoStairR a T_log) (spinSquareMap ⁻¹' (Prod.swap ⁻¹' A))
        = (rhoStairR a T_log) (Prod.swap ⁻¹' (spinSquareMap ⁻¹' A)) := rfl
      _ = ((rhoStairR a T_log).map Prod.swap) (spinSquareMap ⁻¹' A) :=
          (Measure.map_apply measurable_swap (hA.preimage measurable_spinSquareMap)).symm
      _ = (rhoStairR a T_log) (spinSquareMap ⁻¹' A) := by rw [hinv]
  have hσ_int : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * (1 / 2 : ℝ) * (p.1 + p.2))) σ := by
    dsimp [σ]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [integrable_map_measure (by fun_prop : Continuous fun p : ℝ × ℝ =>
        Real.exp (-2 * π * (1 / 2 : ℝ) * (p.1 + p.2))).aestronglyMeasurable
      measurable_spinSquareMap.aemeasurable]
    have heq : ((fun p : ℝ × ℝ => Real.exp (-2 * π * (1 / 2 : ℝ) * (p.1 + p.2))) ∘ spinSquareMap) =
        fun r => Real.exp (-π * ((1 / 2 : ℝ) * r.1 ^ 2 + (1 / 2 : ℝ) * r.2 ^ 2)) := by
      ext r; simp only [Function.comp_apply, spinSquareMap]; congr 1; ring
    rw [heq]
    exact rhoStairR_integrable_exp ha0 (by norm_num) (by norm_num)
  refine (dslReserve ha (by norm_num : (0 : ℝ) ≤ 0) hT_half (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hXc_T hXs_T hXsub σ hσ_supp hσ_swap hσ_int).2 ?_
  intro N q hq_mem hq_nn
  let Ψ : ℝ × ℝ → ℝ := fun p => Real.exp (-2 * π * (p.1 + p.2)) * q p
  let Φ : ℝ × ℝ → ℝ := spinLiftTToR Ψ
  have hΨ_cert : SpinCertifiedT a Ψ := exp_mul_mem_SpinCertifiedT hq_mem
  have hΦ_J : SpinTestClassJ a Φ := spinLiftTToR_mem_SpinTestClassJ ha hΨ_cert
  have hΦ_class : SpinTestClass a Φ := hΦ_J.base
  have hqc : Continuous q := by
    refine Submodule.span_induction (p := fun f _ => Continuous f) ?_ continuous_zero
      (fun _ _ _ _ hf hg => hf.add hg) (fun c _ _ hf => continuous_const.mul hf) hq_mem
    rintro _ ⟨m, n, -, -, rfl⟩
    unfold spinOddLagPolyBasis
    exact continuous_const.mul
      ((((LP.continuous_lagL (1 / 2) m).comp (continuous_const.mul continuous_fst)).mul
        ((LP.continuous_lagL (1 / 2) n).comp (continuous_const.mul continuous_snd))).add
      (((LP.continuous_lagL (1 / 2) m).comp (continuous_const.mul continuous_snd)).mul
        ((LP.continuous_lagL (1 / 2) n).comp (continuous_const.mul continuous_fst))))
  have hΨ_cont : Continuous Ψ := by
    unfold Ψ; fun_prop
  have haxis := spin_axis_trace hc hΦ_class
  have hW_int : IntegrableOn (fun r : ℝ × ℝ => Φ r * spinW18 a r) (staircaseR T_log) volume := by
    refine (haxis.1.integrableOn.mono_set (staircaseR_subset_quadrant hT0)).mono' ?_ ?_
    · exact (hΦ_class.cont.mul (by unfold spinW18; fun_prop)).aestronglyMeasurable
    · refine Eventually.of_forall fun r => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spinW18_nonneg a r)]
  have hσ_eval : ∫ p, Ψ p ∂σ = δ * ∫ r in staircaseR T_log, Φ r * spinW18 a r := by
    have hw_meas : Measurable (spinW18 a) := by unfold spinW18; fun_prop
    have hΦ_int_R : Integrable Φ (rhoStairR a T_log) := by
      rw [rhoStairR, integrable_withDensity_iff_integrable_smul₀' hw_meas.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine hW_int.congr_fun (fun r _ => ?_) (isClosed_staircaseR hT0).measurableSet
      rw [smul_eq_mul, ENNReal.toReal_ofReal (spinW18_nonneg a r), mul_comm]
    dsimp [σ]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (spinDelta_pos (by linarith)).le, smul_eq_mul]
    congr 1
    rw [integral_map measurable_spinSquareMap.aemeasurable hΨ_cont.aestronglyMeasurable]
    change ∫ r, Φ r ∂(rhoStairR a T_log) = _
    unfold rhoStairR
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun (isClosed_staircaseR hT0).measurableSet fun r _ => ?_
    rw [smul_eq_mul, ENNReal.toReal_ofReal (spinW18_nonneg a r), mul_comm]
  rw [hσ_eval]
  by_cases hM2 : spinM2 a Φ = 0
  · have hΦ0 := SpinTestClass.eq_zero_of_spinM2_eq_zero ha hΦ_class hM2
    have hvac0 : spinVacT a Ψ = 0 := by
      unfold spinVacT spinPhiVac
      change -(∫ p : ℝ × ℝ, Φ p * spinV1 a p.1 * spinV1 a p.2) = 0
      simp [hΦ0]
    have hI0 : ∫ r in staircaseR T_log, Φ r * spinW18 a r = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r _ => by simp [hΦ0 r]
    rw [hI0, mul_zero, hvac0, neg_zero]
  · have hM2_pos : 0 < spinM2 a Φ :=
      lt_of_le_of_ne (spinM2_nonneg ha Φ) (Ne.symm hM2)
    have hL_nn : ∀ p ∈ liouvilleCone T_log, 0 ≤ spinEvalT Φ p := fun p hp => by
      have hpT : p ∈ staircaseT T_log := liouvilleCone_subset_staircaseT hT0 hp
      have hEval : spinEvalT Φ p = Ψ p := by
        dsimp [Φ, spinLiftTToR, spinEvalT]
        have hsq1 : (Real.sqrt (2 * p.1)) ^ 2 / 2 = p.1 := by
          rw [Real.sq_sqrt (by linarith [hp.1])]; ring
        have hsq2 : (Real.sqrt (2 * p.2)) ^ 2 / 2 = p.2 := by
          rw [Real.sq_sqrt (by linarith [hp.2.1])]; ring
        rw [hsq1, hsq2]
      rw [hEval]
      exact mul_nonneg (Real.exp_pos _).le (hq_nn p hpT)
    have hNot := hNoSlack Φ
    have hvac_lt : spinPhiVac a Φ < -(12 * a)⁻¹ * spinM2 a Φ := by
      by_contra hge; push Not at hge
      exact hNot ⟨hΦ_class, hM2_pos, hge, hL_nn⟩
    have hvac_gt : (12 * a)⁻¹ * spinM2 a Φ < -spinVacT a Ψ := by
      change (12 * a)⁻¹ * spinM2 a Φ < -spinPhiVac a Φ
      linarith
    have hI_le : ∫ r in staircaseR T_log, Φ r * spinW18 a r ≤
        ∫ r in Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), |Φ r| * spinW18 a r := by
      calc ∫ r in staircaseR T_log, Φ r * spinW18 a r
          ≤ ∫ r in staircaseR T_log, |Φ r| * spinW18 a r :=
              setIntegral_mono_on hW_int (haxis.1.integrableOn.mono_set (staircaseR_subset_quadrant hT0))
                (isClosed_staircaseR hT0).measurableSet fun r _ =>
                  mul_le_mul_of_nonneg_right (le_abs_self _) (spinW18_nonneg a r)
        _ ≤ ∫ r in Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), |Φ r| * spinW18 a r :=
              setIntegral_mono_set haxis.1.integrableOn
                (Eventually.of_forall fun r => mul_nonneg (abs_nonneg _) (spinW18_nonneg a r))
                (ae_of_all _ fun _ h => staircaseR_subset_quadrant hT0 h)
    have ha_pos : 0 < a := by linarith
    have htr : ∫ r in Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), |Φ r| * spinW18 a r ≤
        50 * a ^ (-(1 / 7 : ℝ)) * spinM2 a Φ := haxis.2.2
    have hδ_mul : δ * (50 * a ^ (-(1 / 7 : ℝ))) = (12 * a)⁻¹ := by
      dsimp [δ, spinDelta]
      have hrpow : a ^ (6 / 7 : ℝ) * a ^ (1 / 7 : ℝ) = a := by
        rw [← Real.rpow_add ha_pos]; norm_num
      have hrneg : a ^ (-(1 / 7 : ℝ)) = (a ^ (1 / 7 : ℝ))⁻¹ := Real.rpow_neg ha0 _
      rw [hrneg]
      have hp1 : (0 : ℝ) < a ^ (6 / 7 : ℝ) := Real.rpow_pos_of_pos ha_pos _
      have hp2 : (0 : ℝ) < a ^ (1 / 7 : ℝ) := Real.rpow_pos_of_pos ha_pos _
      field_simp [hp1.ne', hp2.ne', ha_pos.ne']
      nlinarith [hrpow]
    have hI_bd : δ * ∫ r in staircaseR T_log, Φ r * spinW18 a r ≤
        (12 * a)⁻¹ * spinM2 a Φ := by
      calc δ * ∫ r in staircaseR T_log, Φ r * spinW18 a r
          ≤ δ * ∫ r in Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), |Φ r| * spinW18 a r :=
              mul_le_mul_of_nonneg_left hI_le (spinDelta_pos ha_pos).le
        _ ≤ δ * (50 * a ^ (-(1 / 7 : ℝ)) * spinM2 a Φ) :=
              mul_le_mul_of_nonneg_left htr (spinDelta_pos ha_pos).le
        _ = (δ * (50 * a ^ (-(1 / 7 : ℝ)))) * spinM2 a Φ := by ring
        _ = (12 * a)⁻¹ * spinM2 a Φ := by rw [hδ_mul]
    exact hI_bd.trans hvac_gt.le


/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.spin_2d_counting_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spin_2d_counting_bound

/-- info: 'FormalResearch.ModularBootstrap.Spin.spin_step1_reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spin_step1_reserve

/-- info: 'FormalResearch.ModularBootstrap.Spin.isIntegerCounting_map_spinSquareMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.isIntegerCounting_map_spinSquareMap

/-- info: 'FormalResearch.ModularBootstrap.Spin.isIntegerCounting_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.isIntegerCounting_add

/-- info: 'FormalResearch.ModularBootstrap.Spin.isSwapInvariantMeasure_add_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.isSwapInvariantMeasure_add_swap

/-- info: 'FormalResearch.ModularBootstrap.Spin.integrable_exp_cosh_2d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.integrable_exp_cosh_2d

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinTestClass.eq_zero_of_spinM2_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinTestClass.eq_zero_of_spinM2_eq_zero

/-- info: 'FormalResearch.ModularBootstrap.Spin.rhoStairR_integrable_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.rhoStairR_integrable_exp

/-- info: 'FormalResearch.ModularBootstrap.Spin.staircaseT_subset_liouvilleCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.staircaseT_subset_liouvilleCone

/-- info: 'FormalResearch.ModularBootstrap.Spin.liouvilleCone_subset_staircaseT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.liouvilleCone_subset_staircaseT

/-- info: 'FormalResearch.ModularBootstrap.Spin.rhoStairR_compl_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.rhoStairR_compl_eq_zero

end FormalResearch.ModularBootstrap.Spin
