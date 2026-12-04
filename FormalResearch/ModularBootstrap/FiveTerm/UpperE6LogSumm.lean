module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6LogBD

/-!
# FIVE-U package E6, step S8 (C): summability of `log Q_k` and positivity of the pair factors

`abs_combH_le`: `|log tanh(π z/2)| ≤ 3 e^{-π z}` for `z ≥ 2/π`.  `summable_realLogT_chiTilde`: `Σ_k realLogT x χ̃_{k+2}`
converges absolutely.  `pairQ_summable`: for `x ≥ x0 > 0` off the nodes `χ̃_{k+2}` and widths `|e_k| ≤ 1/8` with
`Σ e_k²` summable, every pair factor is positive and `Σ log Q_k` is summable (the hypotheses of `log_bdw`).
Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Design
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

lemma abs_combH_le {z : ℝ} (hz : 2 / π ≤ z) : |combH z| ≤ 3 * Real.exp (-(π * z)) := by
  have hpi := Real.pi_pos
  have ha : 1 ≤ π * z / 2 := by
    have : 2 ≤ π * z := by rwa [div_le_iff₀ hpi, mul_comm] at hz
    linarith
  set a : ℝ := π * z / 2 with ha_def
  set u : ℝ := Real.exp (-(2 * a)) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 / 2 := by
    have h1 : Real.exp (-(2 * a)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-2) ≤ 1 / 2 := by
      have := Real.exp_one_gt_d9
      have h3 : Real.exp (-2) = (Real.exp 1)⁻¹ ^ 2 := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
      rw [h3]
      have h4 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
      have h5 : 0 ≤ (Real.exp 1)⁻¹ := by positivity
      nlinarith only [h4, h5]
    linarith
  have hth : Real.tanh a = (1 - u) / (1 + u) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have e1 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    have e2 : u = Real.exp (-a) * Real.exp (-a) := by rw [hu, ← Real.exp_add]; ring_nf
    have hp : 0 < Real.exp a := Real.exp_pos a
    have hq : 0 < Real.exp (-a) := Real.exp_pos (-a)
    rw [e2]
    field_simp
    linear_combination (2 * Real.exp (-a)) * e1
  have hlog : combH z = Real.log (1 - u) - Real.log (1 + u) := by
    unfold combH
    rw [← ha_def, hth, Real.log_div (by linarith) (by linarith)]
  obtain ⟨h1, h2⟩ := neg_log_one_sub_le hu0.le hu1
  obtain ⟨h3, h4⟩ := log_one_add_le hu0.le
  have hex : Real.exp (-(π * z)) = u := by rw [hu, ha_def]; congr 1; ring
  rw [hex, hlog, abs_le]
  constructor <;> linarith

lemma summable_realLogT_chiTildeOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    Summable fun k : ℕ => realLogT x (UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ)) := by
  have hpi := Real.pi_pos
  have hs := summable_exp_neg_pi_chiTildeOf_e6 D P hc
  have hs' : Summable fun k : ℕ => (3 * Real.exp (π * x) + 3) * Real.exp (-(π * UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ))) :=
    hs.mul_left _
  refine Summable.of_norm_bounded_eventually_nat hs' ?_
  have ht := hs.tendsto_atTop_zero
  have hev : ∀ᶠ k : ℕ in atTop, Real.exp (-(π * UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ))) < Real.exp (-(π * (x + 1))) :=
    ht.eventually (gt_mem_nhds (Real.exp_pos _))
  filter_upwards [hev] with k hk
  have hχ : x + 1 < UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ) := by
    have := Real.exp_lt_exp.mp hk
    nlinarith only [this, hpi]
  set χ := UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ) with hχdef
  have hχ0 : 0 ≤ χ := chiTildeOf_nn D ..
  have hne : χ ≠ x := by intro h; linarith
  rw [Real.norm_eq_abs, realLogT_eq_combH hx hχ0 hne]
  have hab : |x - χ| = χ - x := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
  rw [hab]
  have h2pi : 2 / π ≤ 1 := by rw [div_le_iff₀ hpi]; linarith [Real.pi_gt_three]
  have b1 := abs_combH_le (z := χ - x) (by linarith)
  have b2 := abs_combH_le (z := x + χ) (by linarith)
  have e1 : Real.exp (-(π * (χ - x))) = Real.exp (π * x) * Real.exp (-(π * χ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(π * (x + χ))) ≤ Real.exp (-(π * χ)) := Real.exp_le_exp.mpr (by nlinarith only [hx, hpi])
  have := abs_add_le (combH (χ - x)) (combH (x + χ))
  nlinarith only [this, b1, b2, e1, e2]

/-- **Summability of `log Q_k` from the weighted widths.**  The hypothesis is `∑ e_k²/(1 + (x - χ̃_k)²) < ∞`; the comb of
`B_D` does *not* satisfy the unweighted `∑ e_k² < ∞` (its widths are `ε'_k ≍ 1/(c(1+χ_k))`, so `∑ ε'_k² ≍ ∑ 1/(c k) = ∞`). -/
theorem pairQ_summable_wOf (D : OuterTipDatum) {x0 : ℝ} (hx0 : 0 < x0) (P : CutoffParams) {c : ℝ} (hc : 0 < c) (e : ℕ → ℝ)
    (h8 : ∀ k, |e k| ≤ 1 / 8) {x : ℝ} (hx : x0 ≤ x)
    (he2 : Summable fun k : ℕ => e (k + 2) ^ 2 / (1 + (x - UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ)) ^ 2))
    (hne : ∀ k : ℕ, x ≠ UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ)) :
    (∀ k : ℕ, 0 < blaschkePairQ (UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x) ∧
      Summable fun k : ℕ => Real.log (blaschkePairQ (UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x) := by
  obtain ⟨C, hC0, hC⟩ := pairQ_log_corr_w hx0
  have hx0' : 0 ≤ x := by linarith
  refine ⟨fun k => (hC _ _ x (chiTildeOf_nn D ..) hx (hne k) (h8 _)).1, ?_⟩
  have hs1 := summable_realLogT_chiTildeOf D P hc hx0'
  have hbd : Summable fun k : ℕ => 2 * |realLogT x (UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ))| +
      (2 + C) * (e (k + 2) ^ 2 / (1 + (x - UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ)) ^ 2)) :=
    (hs1.abs.mul_left 2).add (he2.mul_left _)
  refine Summable.of_norm_bounded_eventually_nat hbd ?_
  have ht := (summable_exp_neg_pi_chiTildeOf_e6 D P hc).tendsto_atTop_zero
  have hev : ∀ᶠ k : ℕ in atTop, Real.exp (-(π * UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ))) < Real.exp (-(π * (x + 1))) :=
    ht.eventually (gt_mem_nhds (Real.exp_pos _))
  filter_upwards [hev] with k hk
  have hχ : x + 1 < UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ) := by
    have := Real.exp_lt_exp.mp hk
    nlinarith only [this, Real.pi_pos]
  obtain ⟨-, hk2⟩ := hC _ _ x (chiTildeOf_nn D ..) hx (hne k) (h8 (k + 2))
  set χ := UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ)
  have hsq : 1 ≤ (x - χ) ^ 2 := by nlinarith only [hχ]
  have hpos : 0 < (x - χ) ^ 2 := by linarith
  have hq : 0 ≤ e (k + 2) ^ 2 / (x - χ) ^ 2 := by positivity
  have hq1 : e (k + 2) ^ 2 / (x - χ) ^ 2 ≤ 2 * (e (k + 2) ^ 2 / (1 + (x - χ) ^ 2)) := by
    rw [mul_div_assoc', div_le_div_iff₀ hpos (by positivity)]
    nlinarith only [hsq, sq_nonneg (e (k + 2)), mul_nonneg (sq_nonneg (e (k + 2))) (sub_nonneg.mpr hsq)]
  obtain ⟨l1, l2⟩ := log_one_add_le hq
  rw [Real.norm_eq_abs]
  have := abs_sub_le_iff.mp (show |Real.log (blaschkePairQ χ (e (k + 2)) x) -
      (2 * realLogT x χ + Real.log (1 + e (k + 2) ^ 2 / (x - χ) ^ 2))| ≤
        C * (e (k + 2) ^ 2 / (1 + (x - χ) ^ 2)) by
    rw [← sub_sub]; exact hk2)
  have hab : |Real.log (blaschkePairQ χ (e (k + 2)) x)| ≤
      |2 * realLogT x χ| + |Real.log (1 + e (k + 2) ^ 2 / (x - χ) ^ 2)| +
        C * (e (k + 2) ^ 2 / (1 + (x - χ) ^ 2)) := by
    rw [abs_le]; constructor <;> cases abs_cases (2 * realLogT x χ) <;>
      cases abs_cases (Real.log (1 + e (k + 2) ^ 2 / (x - χ) ^ 2)) <;> linarith [this.1, this.2]
  rw [abs_of_nonneg l1, abs_mul, abs_two] at hab
  nlinarith only [hab, hq1, l2]

/-- The unweighted form: `∑ e_k² < ∞` suffices (but does not hold for the comb of `B_D`; see `pairQ_summable_wOf D`). -/
theorem pairQ_summableOf (D : OuterTipDatum) {x0 : ℝ} (hx0 : 0 < x0) (P : CutoffParams) {c : ℝ} (hc : 0 < c) (e : ℕ → ℝ)
    (h8 : ∀ k, |e k| ≤ 1 / 8) (he2 : Summable fun k => e k ^ 2) {x : ℝ} (hx : x0 ≤ x)
    (hne : ∀ k : ℕ, x ≠ UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ)) :
    (∀ k : ℕ, 0 < blaschkePairQ (UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x) ∧
      Summable fun k : ℕ => Real.log (blaschkePairQ (UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x) := by
  refine pairQ_summable_wOf D hx0 P hc e h8 hx ?_ hne
  have hs2 : Summable fun k : ℕ => e (k + 2) ^ 2 := (summable_nat_add_iff 2).mpr he2
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs2
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (e (k + 2)), mul_nonneg (sq_nonneg (e (k + 2))) (sq_nonneg (x - UpperE1.chiTildeOf D P c ((k + 2 : ℕ) : ℝ)))]

lemma summable_realLogT_chiTilde (P : CutoffParams) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    Summable fun k : ℕ => realLogT x (chiTilde P c ((k + 2 : ℕ) : ℝ)) := by
  simpa only [chiTildeOf_virasoro_pos P hc] using summable_realLogT_chiTildeOf virasoroOuterTipDatum P hc hx

theorem pairQ_summable_w {x0 : ℝ} (hx0 : 0 < x0) (P : CutoffParams) {c : ℝ} (hc : 0 < c) (e : ℕ → ℝ)
    (h8 : ∀ k, |e k| ≤ 1 / 8) {x : ℝ} (hx : x0 ≤ x)
    (he2 : Summable fun k : ℕ => e (k + 2) ^ 2 / (1 + (x - chiTilde P c ((k + 2 : ℕ) : ℝ)) ^ 2))
    (hne : ∀ k : ℕ, x ≠ chiTilde P c ((k + 2 : ℕ) : ℝ)) :
    (∀ k : ℕ, 0 < blaschkePairQ (chiTilde P c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x) ∧
      Summable fun k : ℕ => Real.log (blaschkePairQ (chiTilde P c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x) := by
  simpa only [chiTildeOf_virasoro_pos P hc] using
    pairQ_summable_wOf virasoroOuterTipDatum hx0 P hc e h8 hx
      (by simpa only [chiTildeOf_virasoro_pos P hc] using he2)
      (by simpa only [chiTildeOf_virasoro_pos P hc] using hne)

theorem pairQ_summable {x0 : ℝ} (hx0 : 0 < x0) (P : CutoffParams) {c : ℝ} (hc : 0 < c) (e : ℕ → ℝ)
    (h8 : ∀ k, |e k| ≤ 1 / 8) (he2 : Summable fun k => e k ^ 2) {x : ℝ} (hx : x0 ≤ x)
    (hne : ∀ k : ℕ, x ≠ chiTilde P c ((k + 2 : ℕ) : ℝ)) :
    (∀ k : ℕ, 0 < blaschkePairQ (chiTilde P c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x) ∧
      Summable fun k : ℕ => Real.log (blaschkePairQ (chiTilde P c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x) := by
  simpa only [chiTildeOf_virasoro_pos P hc] using
    pairQ_summableOf virasoroOuterTipDatum hx0 P hc e h8 he2 hx
      (by simpa only [chiTildeOf_virasoro_pos P hc] using hne)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.pairQ_summable_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairQ_summable_w

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.pairQ_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairQ_summable

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
