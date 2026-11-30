module

public import FormalResearch.ModularBootstrap.TwoLevel.ClarkRigidityAtomic

/-!
# Cutoff removal and the vacuum pairing identity from ideal windows (PM-3A, Steps 1-2)

Abstract results on a locally finite measure `ν` carried by `(-∞, B]` (no physical sequences).

* `integrable_integral_le_of_idealIneq`: if `G` is continuous, `G ≥ 0` on `(-∞, q]` and
  `IdealIneq ν B G q V` (cutoff inequalities `∫ cutoff_{A,B} G dν ≤ V`, `A ≤ q - 2`), then `G ∈ L¹(ν)` and
  `∫ G dν ≤ V`.  (The cutoff-removal core of `FoldTip.wp_integral_le`, for `IdealIneq`.)
* `PairingFamily ν B P`: the hypothesis that `(u - p)(u - q) P(u)` is an ideal window for every `q < min p 0`.
* `integrable_pow_mul_of_pairingFamily`: Step 1, `u^j P ∈ L¹(ν)` for `j ≤ 2`.
* `integral_eq_of_pairingFamily`: Step 2 (`pmix:rigidity`(c)): `∫ P dν = ∫ P du` and `∫ u P dν = ∫ u P du`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.TwoLevel

/-- A continuous function dominated on a left ray by a `ν`-integrable one is `ν`-integrable, for `ν` locally
finite and carried by `(-∞, B]`. -/
theorem integrable_of_dom_left {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B r : ℝ}
    (hB : ν (Ioi B) = 0) {g H : ℝ → ℝ} (hg : Continuous g) (hH : Integrable H ν) {C : ℝ}
    (hdom : ∀ u ≤ r, |g u| ≤ C * |H u|) : Integrable g ν := by
  set r' : ℝ := min r B
  have hleft : IntegrableOn g (Iic r') ν := by
    refine Integrable.mono' ((hH.norm.const_mul C).restrict) hg.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall fun u hu => ?_)
    simpa using hdom u (hu.trans (min_le_left _ _))
  have hmid : IntegrableOn g (Ioc r' B) ν :=
    (hg.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hIic : IntegrableOn g (Iic B) ν := by
    rw [← Iic_union_Ioc_eq_Iic (min_le_right r B)]
    exact hleft.union hmid
  have hres : ν = ν.restrict (Iic B) := (Measure.restrict_eq_self_of_ae_mem (ae_le_of_supp hB)).symm
  exact hres ▸ hIic

private lemma cutoff_mono_left {A₁ A₂ B u : ℝ} (h : A₁ ≤ A₂) :
    cutoff A₂ B u ≤ cutoff A₁ B u := by
  unfold cutoff
  exact max_le_max le_rfl (min_le_min le_rfl (min_le_min (by linarith) le_rfl))

/-- **Cutoff removal for `IdealIneq`**: an ideal window, nonnegative on `(-∞, q]`, is `ν`-integrable and
satisfies `∫ G dν ≤ V`. -/
theorem integrable_integral_le_of_idealIneq {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B : ℝ}
    (hB : ν (Ioi B) = 0) {G : ℝ → ℝ} (hG : Continuous G) {q V : ℝ} (hnn : ∀ u, u ≤ q → 0 ≤ G u)
    (hI : IdealIneq ν B G q V) : Integrable G ν ∧ ∫ u, G u ∂ν ≤ V := by
  set b : ℝ := min q B with hb
  have hbq : b ≤ q := min_le_left _ _
  have hbB : b ≤ B := min_le_right _ _
  set A : ℕ → ℝ := fun n => min (b - 2) (-(n : ℝ)) with hA
  have hAq : ∀ n, A n ≤ q - 2 := fun n => (min_le_left _ _).trans (by linarith)
  have hAb : ∀ n, A n ≤ b - 2 := fun n => min_le_left _ _
  let f : ℕ → ℝ → ℝ := fun n u => cutoff (A n) B u * G u
  have hfc : ∀ n, Integrable (f n) ν := fun n =>
    integrable_of_cs ((cutoff_continuous _ _).mul hG) (HasCompactSupport.mul_cutoff _ _)
  have hae : ∀ᵐ u ∂ν, u ≤ B := ae_le_of_supp hB
  have hres : ν.restrict (Iic B) = ν := Measure.restrict_eq_self_of_ae_mem hae
  have hJ : IntegrableOn G (Ioc b B) ν :=
    (hG.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  -- on `Ioc b B` the cutoff is `1`
  have hfJ : ∀ n, ∫ u in Ioc b B, f n u ∂ν = ∫ u in Ioc b B, G u ∂ν := fun n =>
    setIntegral_congr_fun measurableSet_Ioc fun u hu => by
      have := hAb n
      simp only [f]; rw [cutoff_eq_one (by linarith [hu.1]) hu.2, one_mul]
  have hsplit : ∀ n, ∫ u, f n u ∂ν =
      (∫ u in Iic b, f n u ∂ν) + ∫ u in Ioc b B, G u ∂ν := fun n => by
    rw [← hfJ n, ← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (hfc n).integrableOn (hfc n).integrableOn, Iic_union_Ioc_eq_Iic hbB]
    conv_lhs => rw [← hres]
  have hfnn : ∀ n, ∀ u ∈ Iic b, 0 ≤ f n u := fun n u hu =>
    mul_nonneg (cutoff_nonneg _ _ _) (hnn u (hu.trans hbq))
  set C : ℝ := V - ∫ u in Ioc b B, G u ∂ν with hC
  have hbound : ∀ n, ∫ u in Iic b, f n u ∂ν ≤ C := fun n => by
    have := hI (A n) (hAq n)
    have h2 := hsplit n
    simp only [hC]; linarith
  have hC0 : 0 ≤ C := (setIntegral_nonneg measurableSet_Iic (hfnn 0)).trans (hbound 0)
  have hlim : ∀ u ∈ Iic b, Tendsto (fun n => ENNReal.ofReal (f n u)) atTop
      (𝓝 (ENNReal.ofReal (G u))) := by
    intro u hu
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (-u)
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hAu : A n ≤ u := (min_le_right _ _).trans (by linarith)
    simp only [f]; rw [cutoff_eq_one hAu (hu.trans hbB), one_mul]
  have hmono : ∀ u ∈ Iic b, Monotone fun n => ENNReal.ofReal (f n u) := fun u hu n m hnm =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (cutoff_mono_left (by
      have : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
      simp only [hA]; exact min_le_min le_rfl (by linarith))) (hnn u (hu.trans hbq)))
  have hlint := lintegral_tendsto_of_tendsto_of_monotone
    (μ := ν.restrict (Iic b)) (f := fun n u => ENNReal.ofReal (f n u))
    (F := fun u => ENNReal.ofReal (G u))
    (fun n => ((cutoff_continuous _ _).mul hG).measurable.ennreal_ofReal.aemeasurable)
    (ae_restrict_of_forall_mem measurableSet_Iic hmono)
    (ae_restrict_of_forall_mem measurableSet_Iic hlim)
  have hle : ∀ n, ∫⁻ u in Iic b, ENNReal.ofReal (f n u) ∂ν ≤ ENNReal.ofReal C := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hfc n).integrableOn
      (ae_restrict_of_forall_mem measurableSet_Iic (hfnn n))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hGlint : ∫⁻ u in Iic b, ENNReal.ofReal (G u) ∂ν ≤ ENNReal.ofReal C :=
    le_of_tendsto hlint (Eventually.of_forall hle)
  have hIic : IntegrableOn G (Iic b) ν := by
    refine ⟨hG.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hnorm : ∫⁻ u in Iic b, ‖G u‖ₑ ∂ν = ∫⁻ u in Iic b, ENNReal.ofReal (G u) ∂ν :=
      setLIntegral_congr_fun measurableSet_Iic fun u hu => by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn u (hu.trans hbq))]
    rw [hnorm]; exact hGlint.trans_lt ENNReal.ofReal_lt_top
  have hGint : Integrable G ν := by
    have : IntegrableOn G (Iic B) ν := by
      rw [← Iic_union_Ioc_eq_Iic hbB]; exact hIic.union hJ
    rwa [IntegrableOn, hres] at this
  refine ⟨hGint, ?_⟩
  have hdct : Tendsto (fun n => ∫ u, f n u ∂ν) atTop (𝓝 (∫ u, G u ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun u => |G u|) (fun n => (hfc n).1) hGint.abs
      (fun n => Eventually.of_forall fun u => ?_) ?_
    · simp only [f, Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg _ _ u)]
      exact mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one _ _ u)
    · filter_upwards [hae] with u hu
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (-u)
      refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
      have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      have hAu : A n ≤ u := (min_le_right _ _).trans (by linarith)
      simp only [f]; rw [cutoff_eq_one hAu hu, one_mul]
  exact le_of_tendsto hdct (Eventually.of_forall fun n => hI (A n) (hAq n))


/-- The hypothesis of Steps 1-2: for every `q < min p 0` the function `(u - p)(u - q) P(u)` is an ideal window
(`IdealIneq` at index `q` with value its Lebesgue integral). -/
def PairingFamily (ν : Measure ℝ) (B : ℝ) (P : ℝ → ℝ) : Prop :=
  ∀ p q : ℝ, q < p → q < 0 →
    IdealIneq ν B (fun u => (u - p) * (u - q) * P u) q (∫ u, (u - p) * (u - q) * P u)

lemma window_nonneg {P : ℝ → ℝ} (hP0 : ∀ u, 0 ≤ P u) {p q : ℝ} (hqp : q < p) {u : ℝ} (hu : u ≤ q) :
    0 ≤ (u - p) * (u - q) * P u :=
  mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (hP0 u)

/-- Window inequality without cutoffs: `(u-p)(u-q) P ∈ L¹(ν)` and `∫ ... dν ≤ ∫ ... du`. -/
theorem integrable_window_of_pairingFamily {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B : ℝ}
    (hB : ν (Ioi B) = 0) {P : ℝ → ℝ} (hP : Continuous P) (hP0 : ∀ u, 0 ≤ P u)
    (hF : PairingFamily ν B P) {p q : ℝ} (hqp : q < p) (hq : q < 0) :
    Integrable (fun u => (u - p) * (u - q) * P u) ν ∧
      ∫ u, (u - p) * (u - q) * P u ∂ν ≤ ∫ u, (u - p) * (u - q) * P u :=
  integrable_integral_le_of_idealIneq hB (by fun_prop) (fun _ hu => window_nonneg hP0 hqp hu)
    (hF p q hqp hq)

/-- **Step 1**: `u^j P ∈ L¹(ν)` for `j ≤ 2`. -/
theorem integrable_pow_mul_of_pairingFamily {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B : ℝ}
    (hB : ν (Ioi B) = 0) {P : ℝ → ℝ} (hP : Continuous P) (hP0 : ∀ u, 0 ≤ P u)
    (hF : PairingFamily ν B P) {j : ℕ} (hj : j ≤ 2) : Integrable (fun u => u ^ j * P u) ν := by
  have hH := (integrable_window_of_pairingFamily hB hP hP0 hF (p := 0) (q := -1)
    (by norm_num) (by norm_num)).1
  refine integrable_of_dom_left hB (r := -2) (by fun_prop) hH (C := 4) fun u hu => ?_
  have hPu := hP0 u
  have hpow : |u ^ j| ≤ 1 + u ^ 2 := by
    interval_cases j
    · simp; nlinarith [sq_nonneg u]
    · rw [pow_one]; nlinarith [abs_nonneg u, sq_abs u, sq_nonneg (|u| - 1)]
    · simp
  have hq : 0 ≤ (u - 0) * (u - -1) := by nlinarith
  rw [abs_mul, abs_of_nonneg hPu, abs_mul, abs_of_nonneg hPu, abs_of_nonneg hq]
  calc |u ^ j| * P u ≤ (1 + u ^ 2) * P u := mul_le_mul_of_nonneg_right hpow hPu
    _ ≤ 4 * (((u - 0) * (u - -1)) * P u) := by
      have : 1 + u ^ 2 ≤ 4 * ((u - 0) * (u - -1)) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this hPu]

/-- Pure real-variable core of Step 2. -/
lemma moments_eq_zero_of_family {d0 d1 d2 : ℝ}
    (h : ∀ p q : ℝ, q < p → q < 0 → d2 - (p + q) * d1 + p * q * d0 ≤ 0) : d0 = 0 ∧ d1 = 0 := by
  have hc : ∀ p : ℝ, d1 ≤ p * d0 := by
    intro p
    by_contra hlt
    push Not at hlt
    have hc : 0 < d1 - p * d0 := by linarith
    set M : ℝ := (|d2 - p * d1| + 1) / (d1 - p * d0) + |p| + 1 with hM
    have hM1 : (|d2 - p * d1| + 1) / (d1 - p * d0) * (d1 - p * d0) = |d2 - p * d1| + 1 :=
      div_mul_cancel₀ _ hc.ne'
    have hdiv : 0 ≤ (|d2 - p * d1| + 1) / (d1 - p * d0) := by positivity
    have := h p (-M) (by linarith [neg_abs_le p, abs_nonneg p]) (by linarith [abs_nonneg p])
    have hexp : d2 - (p + -M) * d1 + p * -M * d0 = (d2 - p * d1) + M * (d1 - p * d0) := by ring
    rw [hexp] at this
    have h2 : M * (d1 - p * d0) ≥ |d2 - p * d1| + 1 := by
      rw [hM, add_mul, add_mul, hM1]
      nlinarith [abs_nonneg p, hc]
    linarith [neg_abs_le (d2 - p * d1)]
  have hd0 : d0 = 0 := by
    by_contra hne
    have := hc ((d1 - 1) / d0)
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  subst hd0
  have hd1 : d1 ≤ 0 := by simpa using hc 0
  refine ⟨rfl, le_antisymm hd1 ?_⟩
  by_contra hlt
  push Not at hlt
  have hpos : 0 < -d1 := by linarith
  set p : ℝ := 2 + (|d2| + 1) / (-d1) with hp
  have hdiv : (|d2| + 1) / (-d1) * (-d1) = |d2| + 1 := div_mul_cancel₀ _ hpos.ne'
  have hdiv0 : 0 ≤ (|d2| + 1) / (-d1) := by positivity
  have := h p (-1) (by linarith) (by norm_num)
  have h3 : (p + -1) * (-d1) = (|d2| + 1) + (-d1) := by
    rw [hp]; nlinarith [hdiv]
  nlinarith [neg_abs_le d2, abs_nonneg d2]


/-- **Step 2** (`pmix:rigidity`(c)): if `u^j P ∈ L¹(du)` for `j ≤ 2` and `(u-p)(u-q) P` are ideal windows for
every `q < min p 0`, then `ν` pairs `P` and `u P` exactly as Lebesgue measure does:
`∫ P dν = ∫ P du` and `∫ u P dν = ∫ u P du`. -/
theorem pairing_eq_of_pairingFamily {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B : ℝ}
    (hB : ν (Ioi B) = 0) {P : ℝ → ℝ} (hP : Continuous P) (hP0 : ∀ u, 0 ≤ P u)
    (hF : PairingFamily ν B P) (hv : ∀ j : ℕ, j ≤ 2 → Integrable (fun u => u ^ j * P u)) :
    ∫ u, P u ∂ν = ∫ u, P u ∧ ∫ u, u * P u ∂ν = ∫ u, u * P u := by
  have hn : ∀ j : ℕ, j ≤ 2 → Integrable (fun u => u ^ j * P u) ν := fun j hj =>
    integrable_pow_mul_of_pairingFamily hB hP hP0 hF hj
  have h0n : Integrable P ν := by simpa using hn 0 (by norm_num)
  have h1n : Integrable (fun u => u * P u) ν := by simpa using hn 1 (by norm_num)
  have h2n : Integrable (fun u => u ^ 2 * P u) ν := hn 2 le_rfl
  have h0v : Integrable P := by simpa using hv 0 (by norm_num)
  have h1v : Integrable (fun u => u * P u) := by simpa using hv 1 (by norm_num)
  have h2v : Integrable (fun u => u ^ 2 * P u) := hv 2 le_rfl
  have hlin : ∀ (m : Measure ℝ) (p q : ℝ), Integrable P m → Integrable (fun u => u * P u) m →
      Integrable (fun u => u ^ 2 * P u) m → ∫ u, (u - p) * (u - q) * P u ∂m =
        ∫ u, u ^ 2 * P u ∂m - (p + q) * ∫ u, u * P u ∂m + p * q * ∫ u, P u ∂m := by
    intro m p q i0 i1 i2
    have : (fun u => (u - p) * (u - q) * P u) =
        fun u => (u ^ 2 * P u - (p + q) * (u * P u)) + p * q * P u := by funext u; ring
    have ia : Integrable (fun u => (p + q) * (u * P u)) m := i1.const_mul _
    have ib : Integrable (fun u => p * q * P u) m := i0.const_mul _
    have isub : Integrable (fun u => u ^ 2 * P u - (p + q) * (u * P u)) m := i2.sub ia
    rw [this, integral_add isub ib, integral_sub i2 ia, integral_const_mul, integral_const_mul]
  have key : ∀ p q : ℝ, q < p → q < 0 →
      (∫ u, u ^ 2 * P u ∂ν - ∫ u, u ^ 2 * P u) - (p + q) * (∫ u, u * P u ∂ν - ∫ u, u * P u) +
        p * q * (∫ u, P u ∂ν - ∫ u, P u) ≤ 0 := by
    intro p q hqp hq
    have := (integrable_window_of_pairingFamily hB hP hP0 hF hqp hq).2
    rw [hlin ν p q h0n h1n h2n, hlin volume p q h0v h1v h2v] at this
    linarith
  have := moments_eq_zero_of_family key
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.pairing_eq_of_pairingFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairing_eq_of_pairingFamily

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.integrable_integral_le_of_idealIneq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrable_integral_le_of_idealIneq

end FormalResearch.ModularBootstrap.Rigidity
