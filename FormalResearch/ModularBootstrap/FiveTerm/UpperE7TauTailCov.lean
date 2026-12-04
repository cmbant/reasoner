module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceMomB
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9Real
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Ray
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6FInt

/-!
# FIVE-U package E7, part 94: the tail integral as twice the sum of the cell integrals (`TauTailReg`)

`cov_Ioc_shift`: for `g` continuous on `[χ^sh_{a₀}, ∞)` and `a₀ ≤ b`, `2 M_c' g` is integrable on `(χ^sh_{a₀}, χ^sh_b]` with integral
`2 ∫_{a₀}^b g(χ^sh_a) da` (the change of variables `chiSh_cov_Ioc` for `g ∘ max(·, χ^sh_{a₀})`, subtracted at `a₀`).
`tail_integral_eq`: if `2 M_c' g` is integrable on `(χ^sh_{a₀}, ∞)` and the unit cell integrals are summable,
`∫_{(χ^sh_{a₀}, ∞)} 2 M_c' g = 2 Σ_m ∫_{a₀+m}^{a₀+m+1} g(χ^sh_t) dt`.
`integrableOn_tail_ext`: integrability on a final ray `(χ^sh_b, ∞)` extends to `(χ^sh_{a₀}, ∞)`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE2 FormalResearch.ModularBootstrap.Upper.Comb

/-- Change of variables from `a₀` on, for a function continuous only on `[χ^sh_{a₀}, ∞)`. -/
theorem cov_Ioc_shift (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a0 b : ℝ, 1 ≤ a0 → a0 ≤ b →
    ∀ g : ℝ → ℝ, ContinuousOn g (Ici (chiSh P c a0)) →
      chiSh P c a0 ≤ chiSh P c b ∧
      IntegrableOn (fun y => 2 * deriv (Mc P c) y * g y) (Ioc (chiSh P c a0) (chiSh P c b)) ∧
      (∫ y in Ioc (chiSh P c a0) (chiSh P c b), 2 * deriv (Mc P c) y * g y) =
        2 * ∫ a in a0..b, g (chiSh P c a) := by
  obtain ⟨c1, hc1, hcov⟩ := chiSh_cov_Ioc P
  obtain ⟨c2, hc2, hcal⟩ := chiSh_calculus P
  refine ⟨max c1 c2, le_trans hc1 (le_max_left _ _), fun c hc a0 b ha0 hab g hg => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hcc2 : c2 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hb1 : 1 ≤ b := ha0.trans hab
  obtain ⟨hj, hpos⟩ := hcal c hcc2
  have hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiSh P c) (xj1 P c a) a := fun a ha => (hj a ha).1
  have hmono := chiSh_strictMonoOn hjet hpos
  have hcont : ∀ a : ℝ, 1 ≤ a → ContinuousAt (chiSh P c) a := fun a ha =>
    (hjet a (by linarith)).continuousAt
  set Y : ℝ := chiSh P c a0 with hY
  set gt : ℝ → ℝ := fun y => g (max y Y) with hgt
  have hxi : ∀ a : ℝ, 1 ≤ a → xiStar < chiSh P c a := fun a ha => (chiSh_spec P hc0 ha).1
  have hgtc : ContinuousOn gt (Ioi xiStar) := by
    refine hg.comp (continuous_id.max continuous_const).continuousOn (fun y _ => ?_)
    exact le_max_right _ _
  obtain ⟨-, hI1, hE1⟩ := hcov c hcc1 b hb1 gt hgtc
  obtain ⟨-, hI0, hE0⟩ := hcov c hcc1 a0 ha0 gt hgtc
  have hle1 : chiSh P c 1 ≤ chiSh P c a0 := hmono.monotoneOn (show (1 : ℝ) ∈ Ici 1 from le_rfl)
    (show a0 ∈ Ici 1 from ha0) ha0
  have hle2 : chiSh P c a0 ≤ chiSh P c b := hmono.monotoneOn (show a0 ∈ Ici 1 from ha0)
    (show b ∈ Ici 1 from hb1) hab
  have hsplit : Ioc (chiSh P c 1) (chiSh P c b) = Ioc (chiSh P c 1) Y ∪ Ioc Y (chiSh P c b) :=
    (Ioc_union_Ioc_eq_Ioc hle1 hle2).symm
  have hI2 : IntegrableOn (fun y => 2 * deriv (Mc P c) y * gt y) (Ioc Y (chiSh P c b)) :=
    hI1.mono_set (by rw [hsplit]; exact subset_union_right)
  have hcongr : ∀ y ∈ Ioc Y (chiSh P c b), 2 * deriv (Mc P c) y * gt y = 2 * deriv (Mc P c) y * g y := by
    intro y hy
    simp only [hgt]
    rw [max_eq_left hy.1.le]
  refine ⟨hle2, hI2.congr_fun hcongr measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc (fun y hy => (hcongr y hy).symm)]
  have hdisj : Disjoint (Ioc (chiSh P c 1) Y) (Ioc Y (chiSh P c b)) := Ioc_disjoint_Ioc_of_le le_rfl
  have hU : (∫ y in Ioc (chiSh P c 1) (chiSh P c b), 2 * deriv (Mc P c) y * gt y) =
      (∫ y in Ioc (chiSh P c 1) Y, 2 * deriv (Mc P c) y * gt y) +
        ∫ y in Ioc Y (chiSh P c b), 2 * deriv (Mc P c) y * gt y := by
    rw [hsplit]
    exact setIntegral_union hdisj measurableSet_Ioc hI0 hI2
  have hcgi : ContinuousOn (fun a => gt (chiSh P c a)) (Ici 1) := by
    refine hgtc.comp (fun a ha => (hcont a ha).continuousWithinAt) (fun a ha => hxi a ha)
  have hii : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v → IntervalIntegrable (fun a => gt (chiSh P c a)) volume u v := by
    intro u v hu hv
    refine (hcgi.mono ?_).intervalIntegrable
    intro a ha
    exact le_trans (le_min hu hv) ha.1
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hii 1 a0 le_rfl ha0) (hii a0 b ha0 hb1)
  have hcg2 : ∫ a in a0..b, gt (chiSh P c a) = ∫ a in a0..b, g (chiSh P c a) := by
    refine intervalIntegral.integral_congr (fun a ha => ?_)
    rw [uIcc_of_le hab] at ha
    have : Y ≤ chiSh P c a := hmono.monotoneOn (show a0 ∈ Ici 1 from ha0)
      (show a ∈ Ici 1 from ha0.trans ha.1) ha.1
    simp only [hgt]
    rw [max_eq_left this]
  rw [← hcg2]
  linarith [hU, hE1, hE0, hadj]

/-- The integral over `[a₀, a₀ + M]` is the sum of the unit cell integrals. -/
theorem cell_sum_interval (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a0 : ℝ, 1 ≤ a0 →
    ∀ g : ℝ → ℝ, ContinuousOn g (Ici (chiSh P c a0)) → ∀ M : ℕ,
      ∫ a in a0..(a0 + M), g (chiSh P c a) =
        ∑ m ∈ Finset.range M, ∫ t in (a0 + m)..(a0 + m + 1), g (chiSh P c t) := by
  obtain ⟨c2, hc2, hcal⟩ := chiSh_calculus P
  refine ⟨max c2 1, le_max_right _ _, fun c hc a0 ha0 g hg M => ?_⟩
  have hcc2 : c2 ≤ c := (le_max_left _ _).trans hc
  obtain ⟨hj, hpos⟩ := hcal c hcc2
  have hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiSh P c) (xj1 P c a) a := fun a ha => (hj a ha).1
  have hcont : ∀ a : ℝ, 1 ≤ a → ContinuousAt (chiSh P c) a := fun a ha =>
    (hjet a (by linarith)).continuousAt
  have hcgi : ContinuousOn (fun a => g (chiSh P c a)) (Ici a0) := by
    refine hg.comp (fun a ha => (hcont a (ha0.trans ha)).continuousWithinAt) (fun a ha => ?_)
    have : chiSh P c a0 ≤ chiSh P c a := (chiSh_strictMonoOn hjet hpos).monotoneOn
      (show a0 ∈ Ici 1 from ha0) (show a ∈ Ici 1 from ha0.trans ha) ha
    exact this
  have hii : ∀ u v : ℝ, a0 ≤ u → a0 ≤ v → IntervalIntegrable (fun a => g (chiSh P c a)) volume u v := by
    intro u v hu hv
    refine (hcgi.mono ?_).intervalIntegrable
    intro a ha
    exact le_trans (le_min hu hv) ha.1
  have hsa := intervalIntegral.sum_integral_adjacent_intervals (f := fun a => g (chiSh P c a))
    (μ := volume) (a := fun k : ℕ => a0 + (k : ℝ)) (n := M) (fun k _ => hii _ _
      (by have := k.cast_nonneg (α := ℝ); linarith) (by have := (k + 1).cast_nonneg (α := ℝ); push_cast; linarith))
  simp only [Nat.cast_zero, add_zero] at hsa
  rw [← hsa]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast
  ring_nf

theorem tail_integral_eq (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a0 : ℝ, 1 ≤ a0 →
    ∀ g : ℝ → ℝ, ContinuousOn g (Ici (chiSh P c a0)) →
      IntegrableOn (fun y => 2 * deriv (Mc P c) y * g y) (Ioi (chiSh P c a0)) →
      Summable (fun m : ℕ => ∫ t in (a0 + m)..(a0 + m + 1), g (chiSh P c t)) →
      ∫ y in Ioi (chiSh P c a0), 2 * deriv (Mc P c) y * g y =
        2 * ∑' m : ℕ, ∫ t in (a0 + m)..(a0 + m + 1), g (chiSh P c t) := by
  obtain ⟨c1, hc1, hcov⟩ := cov_Ioc_shift P
  obtain ⟨c2, hc2, hcs⟩ := cell_sum_interval P
  refine ⟨max (max c1 c2) 1, le_max_right _ _, fun c hc a0 ha0 g hg hint hsum => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcc2 : c2 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith [le_max_right (max c1 c2) 1]
  have htend : Tendsto (fun m : ℕ => chiSh P c (a0 + m)) atTop atTop :=
    (chiSh_tendsto_atTop hc0).comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have h1 := intervalIntegral_tendsto_integral_Ioi (chiSh P c a0) hint htend
  have h2 : Tendsto (fun M : ℕ => ∫ y in (chiSh P c a0)..(chiSh P c (a0 + M)),
      2 * deriv (Mc P c) y * g y) atTop
      (nhds (2 * ∑' m : ℕ, ∫ t in (a0 + m)..(a0 + m + 1), g (chiSh P c t))) := by
    have hs := (hsum.hasSum.mul_left 2).tendsto_sum_nat
    refine hs.congr (fun M => ?_)
    obtain ⟨hle, -, hE⟩ := hcov c hcc1 a0 (a0 + M) ha0 (by have := M.cast_nonneg (α := ℝ); linarith) g hg
    rw [intervalIntegral.integral_of_le hle, hE, ← Finset.mul_sum, hcs c hcc2 a0 ha0 g hg M]
  exact tendsto_nhds_unique h1 h2

/-- Integrability on a final ray extends to `(χ^sh_{a₀}, ∞)`. -/
theorem integrableOn_tail_ext (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a0 b : ℝ, 1 ≤ a0 → a0 ≤ b →
    ∀ g : ℝ → ℝ, ContinuousOn g (Ici (chiSh P c a0)) →
      IntegrableOn (fun y => 2 * deriv (Mc P c) y * g y) (Ioi (chiSh P c b)) →
      IntegrableOn (fun y => 2 * deriv (Mc P c) y * g y) (Ioi (chiSh P c a0)) := by
  obtain ⟨c1, hc1, hcov⟩ := cov_Ioc_shift P
  refine ⟨c1, hc1, fun c hc a0 b ha0 hab g hg hint => ?_⟩
  obtain ⟨hle, hI, -⟩ := hcov c hc a0 b ha0 hab g hg
  have := hI.union hint
  rwa [Ioc_union_Ioi_eq_Ioi hle] at this

/-- **Integrability of the tail potential density** from the summability of the cell integrals: the integrand `2 M_c' realLogT x`
is `≤ 0` on `[Y, ∞)` (`Y = χ^sh_{a₀} ≥ ξ_* + r`, `M_c' ≥ 0` there), and its partial integrals are the partial sums of the cells. -/
theorem tail_integrable (P : CutoffParams) {r : ℝ} (hr : 0 < r) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a0 : ℝ, 1 ≤ a0 →
    ∀ x : ℝ, 0 < x → x < chiSh P c a0 → xiStar + r ≤ chiSh P c a0 →
      Summable (fun m : ℕ => ∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiSh P c t)) →
      IntegrableOn (fun y => 2 * deriv (Mc P c) y * realLogT x y) (Ioi (chiSh P c a0)) := by
  obtain ⟨c1, hc1, hcov⟩ := cov_Ioc_shift P
  obtain ⟨c2, hc2, hcs⟩ := cell_sum_interval P
  obtain ⟨C, hC, c3, hc3, hray⟩ := ray_bounds P hr
  refine ⟨max (max c1 c2) c3, le_trans hc1 ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc a0 ha0 x hx hxY hYr hsum => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcc2 : c2 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcc3 : c3 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  set Y : ℝ := chiSh P c a0 with hY
  have hg : ContinuousOn (realLogT x) (Ici Y) := fun y hy =>
    (realLogT_continuousAt hx (by linarith [xiStar_pos, hy.out, hYr]) (ne_of_gt (lt_of_lt_of_le hxY hy.out))).continuousWithinAt
  have hnn : ∀ y : ℝ, Y ≤ y → 2 * deriv (Mc P c) y * realLogT x y ≤ 0 := by
    intro y hy
    have hy' : xiStar + r ≤ y := hYr.trans hy
    obtain ⟨hl, -, -⟩ := hray c hcc3 y hy'
    have : 0 ≤ deriv (Mc P c) y := le_trans (mul_nonneg (inv_nonneg.mpr (by linarith)) (mul_nonneg hc0.le (by linarith [xiStar_pos]))) hl
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (UpperE9.realLogT_nonpos y)
  have htend : Tendsto (fun m : ℕ => chiSh P c (a0 + m)) atTop atTop :=
    (chiSh_tendsto_atTop hc0).comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (2 * ∑' m : ℕ,
      |∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiSh P c t)|) Y
    (b := fun m : ℕ => chiSh P c (a0 + m)) (l := atTop) (fun M => ?_) htend
    (Filter.Eventually.of_forall fun M => ?_)
  · obtain ⟨-, hI, -⟩ := hcov c hcc1 a0 (a0 + M) ha0 (by have := M.cast_nonneg (α := ℝ); linarith) _ hg
    exact hI
  · obtain ⟨hle, -, hE⟩ := hcov c hcc1 a0 (a0 + M) ha0 (by have := M.cast_nonneg (α := ℝ); linarith) _ hg
    have h1 : ∫ y in Y..(chiSh P c (a0 + M)), ‖2 * deriv (Mc P c) y * realLogT x y‖ =
        -(∫ y in Y..(chiSh P c (a0 + M)), 2 * deriv (Mc P c) y * realLogT x y) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [uIcc_of_le hle] at hy
      simp only [Real.norm_eq_abs]
      exact abs_of_nonpos (hnn y hy.1)
    rw [h1, intervalIntegral.integral_of_le hle, hE, hcs c hcc2 a0 ha0 _ hg M]
    have hs : ∑ m ∈ Finset.range M, ∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiSh P c t) ≥
        -∑ m ∈ Finset.range M, |∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiSh P c t)| := by
      rw [ge_iff_le, neg_le, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum (fun m _ => ?_)
      exact neg_le_abs _
    have hab : Summable (fun m : ℕ => |∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiSh P c t)|) := hsum.abs
    have hle2 : ∑ m ∈ Finset.range M, |∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiSh P c t)| ≤
        ∑' m : ℕ, |∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiSh P c t)| :=
      hab.sum_le_tsum _ (fun _ _ => abs_nonneg _)
    linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tail_integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_integral_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.integrableOn_tail_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrableOn_tail_ext

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tail_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_integrable

/-! ### Over a datum (`FIVE-W` U9) -/

set_option maxHeartbeats 800000

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- Change of variables from `a₀` on, for a function continuous only on `[χ^sh_{a₀}, ∞)`. -/
theorem cov_Ioc_shiftOf (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a0 b : ℝ, 1 ≤ a0 → a0 ≤ b →
    ∀ g : ℝ → ℝ, ContinuousOn g (Ici (chiShOf D.toOuterStripDatum P c a0)) →
      chiShOf D.toOuterStripDatum P c a0 ≤ chiShOf D.toOuterStripDatum P c b ∧
      IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * g y) (Ioc (chiShOf D.toOuterStripDatum P c a0) (chiShOf D.toOuterStripDatum P c b)) ∧
      (∫ y in Ioc (chiShOf D.toOuterStripDatum P c a0) (chiShOf D.toOuterStripDatum P c b), 2 * deriv (McOf D.toOuterStripDatum P c) y * g y) =
        2 * ∫ a in a0..b, g (chiShOf D.toOuterStripDatum P c a) := by
  obtain ⟨c1, hc1, hcov⟩ := chiSh_cov_IocOf D P
  obtain ⟨c2, hc2, hcal⟩ := chiShOf_calculus D.toOuterStripDatum P
  refine ⟨max c1 c2, le_trans hc1 (le_max_left _ _), fun c hc a0 b ha0 hab g hg => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hcc2 : c2 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hb1 : 1 ≤ b := ha0.trans hab
  obtain ⟨hj, hpos⟩ := hcal c hcc2
  have hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiShOf D.toOuterStripDatum P c) (xj1Of D.toOuterStripDatum P c a) a := fun a ha => (hj a ha).1
  have hmono := UpperE2.chiShOf_strictMonoOn hjet hpos
  have hcont : ∀ a : ℝ, 1 ≤ a → ContinuousAt (chiShOf D.toOuterStripDatum P c) a := fun a ha =>
    (hjet a (by linarith)).continuousAt
  set Y : ℝ := chiShOf D.toOuterStripDatum P c a0 with hY
  set gt : ℝ → ℝ := fun y => g (max y Y) with hgt
  have hxi : ∀ a : ℝ, 1 ≤ a → xiStar < chiShOf D.toOuterStripDatum P c a := fun a ha => (chiShOf_spec D.toOuterStripDatum P hc0 ha).1
  have hgtc : ContinuousOn gt (Ioi xiStar) := by
    refine hg.comp (continuous_id.max continuous_const).continuousOn (fun y _ => ?_)
    exact le_max_right _ _
  obtain ⟨-, hI1, hE1⟩ := hcov c hcc1 b hb1 gt hgtc
  obtain ⟨-, hI0, hE0⟩ := hcov c hcc1 a0 ha0 gt hgtc
  have hle1 : chiShOf D.toOuterStripDatum P c 1 ≤ chiShOf D.toOuterStripDatum P c a0 := hmono.monotoneOn (show (1 : ℝ) ∈ Ici 1 from le_rfl)
    (show a0 ∈ Ici 1 from ha0) ha0
  have hle2 : chiShOf D.toOuterStripDatum P c a0 ≤ chiShOf D.toOuterStripDatum P c b := hmono.monotoneOn (show a0 ∈ Ici 1 from ha0)
    (show b ∈ Ici 1 from hb1) hab
  have hsplit : Ioc (chiShOf D.toOuterStripDatum P c 1) (chiShOf D.toOuterStripDatum P c b) = Ioc (chiShOf D.toOuterStripDatum P c 1) Y ∪ Ioc Y (chiShOf D.toOuterStripDatum P c b) :=
    (Ioc_union_Ioc_eq_Ioc hle1 hle2).symm
  have hI2 : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * gt y) (Ioc Y (chiShOf D.toOuterStripDatum P c b)) :=
    hI1.mono_set (by rw [hsplit]; exact subset_union_right)
  have hcongr : ∀ y ∈ Ioc Y (chiShOf D.toOuterStripDatum P c b), 2 * deriv (McOf D.toOuterStripDatum P c) y * gt y = 2 * deriv (McOf D.toOuterStripDatum P c) y * g y := by
    intro y hy
    simp only [hgt]
    rw [max_eq_left hy.1.le]
  refine ⟨hle2, hI2.congr_fun hcongr measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc (fun y hy => (hcongr y hy).symm)]
  have hdisj : Disjoint (Ioc (chiShOf D.toOuterStripDatum P c 1) Y) (Ioc Y (chiShOf D.toOuterStripDatum P c b)) := Ioc_disjoint_Ioc_of_le le_rfl
  have hU : (∫ y in Ioc (chiShOf D.toOuterStripDatum P c 1) (chiShOf D.toOuterStripDatum P c b), 2 * deriv (McOf D.toOuterStripDatum P c) y * gt y) =
      (∫ y in Ioc (chiShOf D.toOuterStripDatum P c 1) Y, 2 * deriv (McOf D.toOuterStripDatum P c) y * gt y) +
        ∫ y in Ioc Y (chiShOf D.toOuterStripDatum P c b), 2 * deriv (McOf D.toOuterStripDatum P c) y * gt y := by
    rw [hsplit]
    exact setIntegral_union hdisj measurableSet_Ioc hI0 hI2
  have hcgi : ContinuousOn (fun a => gt (chiShOf D.toOuterStripDatum P c a)) (Ici 1) := by
    refine hgtc.comp (fun a ha => (hcont a ha).continuousWithinAt) (fun a ha => hxi a ha)
  have hii : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v → IntervalIntegrable (fun a => gt (chiShOf D.toOuterStripDatum P c a)) volume u v := by
    intro u v hu hv
    refine (hcgi.mono ?_).intervalIntegrable
    intro a ha
    exact le_trans (le_min hu hv) ha.1
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hii 1 a0 le_rfl ha0) (hii a0 b ha0 hb1)
  have hcg2 : ∫ a in a0..b, gt (chiShOf D.toOuterStripDatum P c a) = ∫ a in a0..b, g (chiShOf D.toOuterStripDatum P c a) := by
    refine intervalIntegral.integral_congr (fun a ha => ?_)
    rw [uIcc_of_le hab] at ha
    have : Y ≤ chiShOf D.toOuterStripDatum P c a := hmono.monotoneOn (show a0 ∈ Ici 1 from ha0)
      (show a ∈ Ici 1 from ha0.trans ha.1) ha.1
    simp only [hgt]
    rw [max_eq_left this]
  rw [← hcg2]
  linarith [hU, hE1, hE0, hadj]


/-- The integral over `[a₀, a₀ + M]` is the sum of the unit cell integrals. -/
theorem cell_sum_intervalOf (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a0 : ℝ, 1 ≤ a0 →
    ∀ g : ℝ → ℝ, ContinuousOn g (Ici (chiShOf D.toOuterStripDatum P c a0)) → ∀ M : ℕ,
      ∫ a in a0..(a0 + M), g (chiShOf D.toOuterStripDatum P c a) =
        ∑ m ∈ Finset.range M, ∫ t in (a0 + m)..(a0 + m + 1), g (chiShOf D.toOuterStripDatum P c t) := by
  obtain ⟨c2, hc2, hcal⟩ := chiShOf_calculus D.toOuterStripDatum P
  refine ⟨max c2 1, le_max_right _ _, fun c hc a0 ha0 g hg M => ?_⟩
  have hcc2 : c2 ≤ c := (le_max_left _ _).trans hc
  obtain ⟨hj, hpos⟩ := hcal c hcc2
  have hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiShOf D.toOuterStripDatum P c) (xj1Of D.toOuterStripDatum P c a) a := fun a ha => (hj a ha).1
  have hcont : ∀ a : ℝ, 1 ≤ a → ContinuousAt (chiShOf D.toOuterStripDatum P c) a := fun a ha =>
    (hjet a (by linarith)).continuousAt
  have hcgi : ContinuousOn (fun a => g (chiShOf D.toOuterStripDatum P c a)) (Ici a0) := by
    refine hg.comp (fun a ha => (hcont a (ha0.trans ha)).continuousWithinAt) (fun a ha => ?_)
    have : chiShOf D.toOuterStripDatum P c a0 ≤ chiShOf D.toOuterStripDatum P c a := (UpperE2.chiShOf_strictMonoOn hjet hpos).monotoneOn
      (show a0 ∈ Ici 1 from ha0) (show a ∈ Ici 1 from ha0.trans ha) ha
    exact this
  have hii : ∀ u v : ℝ, a0 ≤ u → a0 ≤ v → IntervalIntegrable (fun a => g (chiShOf D.toOuterStripDatum P c a)) volume u v := by
    intro u v hu hv
    refine (hcgi.mono ?_).intervalIntegrable
    intro a ha
    exact le_trans (le_min hu hv) ha.1
  have hsa := intervalIntegral.sum_integral_adjacent_intervals (f := fun a => g (chiShOf D.toOuterStripDatum P c a))
    (μ := volume) (a := fun k : ℕ => a0 + (k : ℝ)) (n := M) (fun k _ => hii _ _
      (by have := k.cast_nonneg (α := ℝ); linarith) (by have := (k + 1).cast_nonneg (α := ℝ); push_cast; linarith))
  simp only [Nat.cast_zero, add_zero] at hsa
  rw [← hsa]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast
  ring_nf


theorem tail_integral_eqOf (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a0 : ℝ, 1 ≤ a0 →
    ∀ g : ℝ → ℝ, ContinuousOn g (Ici (chiShOf D.toOuterStripDatum P c a0)) →
      IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * g y) (Ioi (chiShOf D.toOuterStripDatum P c a0)) →
      Summable (fun m : ℕ => ∫ t in (a0 + m)..(a0 + m + 1), g (chiShOf D.toOuterStripDatum P c t)) →
      ∫ y in Ioi (chiShOf D.toOuterStripDatum P c a0), 2 * deriv (McOf D.toOuterStripDatum P c) y * g y =
        2 * ∑' m : ℕ, ∫ t in (a0 + m)..(a0 + m + 1), g (chiShOf D.toOuterStripDatum P c t) := by
  obtain ⟨c1, hc1, hcov⟩ := cov_Ioc_shiftOf D P
  obtain ⟨c2, hc2, hcs⟩ := cell_sum_intervalOf D P
  refine ⟨max (max c1 c2) 1, le_max_right _ _, fun c hc a0 ha0 g hg hint hsum => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcc2 : c2 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith [le_max_right (max c1 c2) 1]
  have htend : Tendsto (fun m : ℕ => chiShOf D.toOuterStripDatum P c (a0 + m)) atTop atTop :=
    (UpperE2.chiShOf_tendsto_atTop (D := D.toOuterStripDatum) (P := P) hc0).comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have h1 := intervalIntegral_tendsto_integral_Ioi (chiShOf D.toOuterStripDatum P c a0) hint htend
  have h2 : Tendsto (fun M : ℕ => ∫ y in (chiShOf D.toOuterStripDatum P c a0)..(chiShOf D.toOuterStripDatum P c (a0 + M)),
      2 * deriv (McOf D.toOuterStripDatum P c) y * g y) atTop
      (nhds (2 * ∑' m : ℕ, ∫ t in (a0 + m)..(a0 + m + 1), g (chiShOf D.toOuterStripDatum P c t))) := by
    have hs := (hsum.hasSum.mul_left 2).tendsto_sum_nat
    refine hs.congr (fun M => ?_)
    obtain ⟨hle, -, hE⟩ := hcov c hcc1 a0 (a0 + M) ha0 (by have := M.cast_nonneg (α := ℝ); linarith) g hg
    rw [intervalIntegral.integral_of_le hle, hE, ← Finset.mul_sum, hcs c hcc2 a0 ha0 g hg M]
  exact tendsto_nhds_unique h1 h2


/-- Integrability on a final ray extends to `(χ^sh_{a₀}, ∞)`. -/
theorem integrableOn_tail_extOf (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a0 b : ℝ, 1 ≤ a0 → a0 ≤ b →
    ∀ g : ℝ → ℝ, ContinuousOn g (Ici (chiShOf D.toOuterStripDatum P c a0)) →
      IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * g y) (Ioi (chiShOf D.toOuterStripDatum P c b)) →
      IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * g y) (Ioi (chiShOf D.toOuterStripDatum P c a0)) := by
  obtain ⟨c1, hc1, hcov⟩ := cov_Ioc_shiftOf D P
  refine ⟨c1, hc1, fun c hc a0 b ha0 hab g hg hint => ?_⟩
  obtain ⟨hle, hI, -⟩ := hcov c hc a0 b ha0 hab g hg
  have := hI.union hint
  rwa [Ioc_union_Ioi_eq_Ioi hle] at this


/-- **Integrability of the tail potential density** from the summability of the cell integrals: the integrand `2 M_c' realLogT x`
is `≤ 0` on `[Y, ∞)` (`Y = χ^sh_{a₀} ≥ ξ_* + r`, `M_c' ≥ 0` there), and its partial integrals are the partial sums of the cells. -/
theorem tail_integrableOf (D : OuterTipDatum) (P : CutoffParams) {r : ℝ} (hr : 0 < r) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a0 : ℝ, 1 ≤ a0 →
    ∀ x : ℝ, 0 < x → x < chiShOf D.toOuterStripDatum P c a0 → xiStar + r ≤ chiShOf D.toOuterStripDatum P c a0 →
      Summable (fun m : ℕ => ∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiShOf D.toOuterStripDatum P c t)) →
      IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * realLogT x y) (Ioi (chiShOf D.toOuterStripDatum P c a0)) := by
  obtain ⟨c1, hc1, hcov⟩ := cov_Ioc_shiftOf D P
  obtain ⟨c2, hc2, hcs⟩ := cell_sum_intervalOf D P
  obtain ⟨C, hC, c3, hc3, hray⟩ := ray_boundsOf D.toOuterStripDatum P hr
  refine ⟨max (max c1 c2) c3, le_trans hc1 ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc a0 ha0 x hx hxY hYr hsum => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcc2 : c2 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcc3 : c3 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  set Y : ℝ := chiShOf D.toOuterStripDatum P c a0 with hY
  have hg : ContinuousOn (realLogT x) (Ici Y) := fun y hy =>
    (realLogT_continuousAt hx (by linarith [xiStar_pos, hy.out, hYr]) (ne_of_gt (lt_of_lt_of_le hxY hy.out))).continuousWithinAt
  have hnn : ∀ y : ℝ, Y ≤ y → 2 * deriv (McOf D.toOuterStripDatum P c) y * realLogT x y ≤ 0 := by
    intro y hy
    have hy' : xiStar + r ≤ y := hYr.trans hy
    obtain ⟨hl, -, -⟩ := hray c hcc3 y hy'
    have : 0 ≤ deriv (McOf D.toOuterStripDatum P c) y := le_trans (mul_nonneg (inv_nonneg.mpr (by linarith)) (mul_nonneg hc0.le (by linarith [xiStar_pos]))) hl
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (UpperE9.realLogT_nonpos y)
  have htend : Tendsto (fun m : ℕ => chiShOf D.toOuterStripDatum P c (a0 + m)) atTop atTop :=
    (UpperE2.chiShOf_tendsto_atTop (D := D.toOuterStripDatum) (P := P) hc0).comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (2 * ∑' m : ℕ,
      |∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiShOf D.toOuterStripDatum P c t)|) Y
    (b := fun m : ℕ => chiShOf D.toOuterStripDatum P c (a0 + m)) (l := atTop) (fun M => ?_) htend
    (Filter.Eventually.of_forall fun M => ?_)
  · obtain ⟨-, hI, -⟩ := hcov c hcc1 a0 (a0 + M) ha0 (by have := M.cast_nonneg (α := ℝ); linarith) _ hg
    exact hI
  · obtain ⟨hle, -, hE⟩ := hcov c hcc1 a0 (a0 + M) ha0 (by have := M.cast_nonneg (α := ℝ); linarith) _ hg
    have h1 : ∫ y in Y..(chiShOf D.toOuterStripDatum P c (a0 + M)), ‖2 * deriv (McOf D.toOuterStripDatum P c) y * realLogT x y‖ =
        -(∫ y in Y..(chiShOf D.toOuterStripDatum P c (a0 + M)), 2 * deriv (McOf D.toOuterStripDatum P c) y * realLogT x y) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [uIcc_of_le hle] at hy
      simp only [Real.norm_eq_abs]
      exact abs_of_nonpos (hnn y hy.1)
    rw [h1, intervalIntegral.integral_of_le hle, hE, hcs c hcc2 a0 ha0 _ hg M]
    have hs : ∑ m ∈ Finset.range M, ∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiShOf D.toOuterStripDatum P c t) ≥
        -∑ m ∈ Finset.range M, |∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiShOf D.toOuterStripDatum P c t)| := by
      rw [ge_iff_le, neg_le, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum (fun m _ => ?_)
      exact neg_le_abs _
    have hab : Summable (fun m : ℕ => |∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiShOf D.toOuterStripDatum P c t)|) := hsum.abs
    have hle2 : ∑ m ∈ Finset.range M, |∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiShOf D.toOuterStripDatum P c t)| ≤
        ∑' m : ℕ, |∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiShOf D.toOuterStripDatum P c t)| :=
      hab.sum_le_tsum _ (fun _ _ => abs_nonneg _)
    linarith


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.cov_Ioc_shiftOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cov_Ioc_shiftOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.cell_sum_intervalOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell_sum_intervalOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tail_integral_eqOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_integral_eqOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.integrableOn_tail_extOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrableOn_tail_extOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tail_integrableOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_integrableOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
