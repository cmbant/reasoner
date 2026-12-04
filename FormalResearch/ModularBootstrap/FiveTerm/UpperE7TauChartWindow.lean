module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartNodeLoc
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailCells
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailId

/-!
# The real window for the E7 logarithmic contour

For `ctu:tip-kernel` (1), small splitting parameters keep the entire evaluation
interval and the exact continuum cut in a prescribed Langer neighborhood.
The right-hand side of the contour is separated from all evaluation points
by a positive constant for each fixed cutoff parameter.
-/

@[expose] public section

open Set Metric

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap

/-- In `ctu:tip-kernel` (1), the physical window and continuum cut fit
inside the prescribed radius `w`, for a sufficiently small splitting parameter.
The gap in the unshifted Langer coordinate depends on the fixed `P`, and is
uniform in the charge and the evaluation point. -/
theorem tauChart_window {w : ℝ} (hw : 0 < w) (hwξ : w < xiStar) :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ kTip / 10 ∧
      ∀ P : UpperParams, P.ν0 ≤ ν → ∃ m c₁ : ℝ, 0 < m ∧ 1 ≤ c₁ ∧
        ∀ c : ℝ, c₁ ≤ c →
          1 ≤ Nsplit P.toCutoffParams c ∧
          xsplit P.toCutoffParams c ∈ Ioc xiStar (xiStar + w) ∧
          pieceYc P.toCutoffParams c ∈ Ioc xiStar (xiStar + w) ∧
          ∀ x ∈ Icc (xiStar - w) (xsplit P.toCutoffParams c),
            m ≤ langerTau (pieceYc P.toCutoffParams c) - langerTau x := by
  obtain ⟨νn, hνn, hloc⟩ := nodeLocAll w hw
  have hk := kTip_pos
  refine ⟨min νn (kTip / 10), lt_min hνn (by positivity), min_le_right _ _, ?_⟩
  intro P hP
  let Q := P.toCutoffParams
  have hνk : Q.ν0 ≤ kTip / 10 := hP.trans (min_le_right _ _)
  obtain ⟨cN, hcN, hN⟩ := hloc P (hP.trans (min_le_left _ _))
  obtain ⟨rX, hrX, cX, _, hX⟩ := xsplit_ge Q hνk
  obtain ⟨q, _, θ, r, _, cT, hq, _, hθ, _, hr, _, _, hT⟩ := tail_cells Q hνk
  have hw0 : 0 < xiStar - w := sub_pos.mpr hwξ
  obtain ⟨k, hk0, hτ⟩ := langerTau_deriv_ge_const_of hw0
  refine ⟨k * (θ * r), max cN (max cX cT), by positivity, hcN.trans (le_max_left _ _), ?_⟩
  intro c hc
  have hcN' := (le_max_left cN (max cX cT)).trans hc
  have hcX' := (le_max_left cX cT).trans ((le_max_right cN (max cX cT)).trans hc)
  have hcT' := (le_max_right cX cT).trans ((le_max_right cN (max cX cT)).trans hc)
  obtain ⟨hNs, _, _, hxabs, hyabs⟩ := hN c hcN' 0 (by norm_num) (by simpa only [abs_zero] using Real.rpow_nonneg (show 0 ≤ c from by linarith only [hcN, hcN']) (-(1 / 3) : ℝ))
  have hxlo : xiStar < xsplit Q c := lt_of_lt_of_le (lt_add_of_pos_right _ hrX) (hX c hcX')
  have hxq : xsplit Q c ≤ xiStar + q * (xsplit Q c - xiStar) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr hxlo.le)]
  have htail : ∀ x : ℝ, 0 < x → x ≤ xsplit Q c →
      x < pieceYc Q c ∧ θ * r ≤ pieceYc Q c - x := by
    intro x hx hxle
    have ht := (hT c hcT' x hx (hxle.trans hxq)).1 (2 * (Nsplit Q c : ℝ) + 1 / 2) le_rfl
    have hY : chiTilde Q c (2 * (Nsplit Q c : ℝ) + 1 / 2) = pieceYc Q c :=
      chiTilde_of_gt Q c (by linarith only)
    rw [hY] at ht
    exact ⟨ht.1, (mul_le_mul_of_nonneg_left ht.2.2.2.1 hθ.le).trans ht.2.1⟩
  have hylo : xiStar < pieceYc Q c :=
    (htail xiStar xiStar_pos hxlo.le).1
  refine ⟨hNs, ⟨hxlo, ?_⟩, ⟨hylo, ?_⟩, ?_⟩
  · linarith only [(abs_le.mp hxabs).2]
  · linarith only [(abs_le.mp hyabs).2]
  · intro x hx
    obtain ⟨hxy, hgap⟩ := htail x (hw0.trans_le hx.1) hx.2
    exact (mul_le_mul_of_nonneg_left hgap hk0.le).trans (langerTau_sub_ge hw0 hτ hx.1 hxy.le)

/-- A sufficiently small physical interval around the tip is mapped inside
any prescribed open interval around zero in the unshifted Langer chart. This
chooses the physical radius for the contour of `ctu:tip-kernel` (1). -/
theorem tauChart_langer_window {R : ℝ} (hR : 0 < R) :
    ∃ w : ℝ, 0 < w ∧ w < xiStar ∧
      ∀ x ∈ Icc (xiStar - w) (xiStar + w), |langerTau x| < R := by
  have hξ := xiStar_pos
  have hcont := (contDiffOn_langerTau 0).continuousOn.continuousAt (Ioi_mem_nhds hξ)
  obtain ⟨s, hs, hb⟩ := Metric.continuousAt_iff.mp hcont R hR
  refine ⟨min (s / 2) (xiStar / 2), lt_min (by positivity) (by positivity),
    (min_le_right _ _).trans_lt (by linarith only [hξ]), ?_⟩
  intro x hx
  have hd : dist x xiStar < s := by
    rw [Real.dist_eq]
    have hle := min_le_left (s / 2) (xiStar / 2)
    exact abs_lt.mpr ⟨by linarith only [hx.1, hle, hs], by linarith only [hx.2, hle, hs]⟩
  simpa only [Real.dist_eq, langerTau_xiStar, sub_zero] using hb hd

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChart_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChart_window

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChart_langer_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChart_langer_window

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- In `ctu:tip-kernel` (1), the physical window and continuum cut fit
inside the prescribed radius `w`, for a sufficiently small splitting parameter.
The gap in the unshifted Langer coordinate depends on the fixed `P`, and is
uniform in the charge and the evaluation point. -/
theorem tauChart_windowOf (D : OuterTipDatum) {w : ℝ} (hw : 0 < w) (hwξ : w < xiStar) :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ kTip / 10 ∧
      ∀ P : UpperParams, P.ν0 ≤ ν → ∃ m c₁ : ℝ, 0 < m ∧ 1 ≤ c₁ ∧
        ∀ c : ℝ, c₁ ≤ c →
          1 ≤ Nsplit P.toCutoffParams c ∧
          xsplitOf D P.toCutoffParams c ∈ Ioc xiStar (xiStar + w) ∧
          pieceYcOf D P.toCutoffParams c ∈ Ioc xiStar (xiStar + w) ∧
          ∀ x ∈ Icc (xiStar - w) (xsplitOf D P.toCutoffParams c),
            m ≤ langerTau (pieceYcOf D P.toCutoffParams c) - langerTau x := by
  obtain ⟨νn, hνn, hloc⟩ := nodeLocAllOf D w hw
  have hk := kTip_pos
  refine ⟨min νn (kTip / 10), lt_min hνn (by positivity), min_le_right _ _, ?_⟩
  intro P hP
  let Q := P.toCutoffParams
  have hνk : Q.ν0 ≤ kTip / 10 := hP.trans (min_le_right _ _)
  obtain ⟨cN, hcN, hN⟩ := hloc P (hP.trans (min_le_left _ _))
  obtain ⟨rX, hrX, cX, _, hX⟩ := xsplit_geOf D Q hνk
  obtain ⟨q, _, θ, r, _, cT, hq, _, hθ, _, hr, _, _, hT⟩ := tail_cellsOf D Q hνk
  have hw0 : 0 < xiStar - w := sub_pos.mpr hwξ
  obtain ⟨k, hk0, hτ⟩ := langerTau_deriv_ge_const_of hw0
  refine ⟨k * (θ * r), max cN (max cX cT), by positivity, hcN.trans (le_max_left _ _), ?_⟩
  intro c hc
  have hcN' := (le_max_left cN (max cX cT)).trans hc
  have hcX' := (le_max_left cX cT).trans ((le_max_right cN (max cX cT)).trans hc)
  have hcT' := (le_max_right cX cT).trans ((le_max_right cN (max cX cT)).trans hc)
  obtain ⟨hNs, _, _, hxabs, hyabs⟩ := hN c hcN' 0 (by norm_num) (by simpa only [abs_zero] using Real.rpow_nonneg (show 0 ≤ c from by linarith only [hcN, hcN']) (-(1 / 3) : ℝ))
  have hxlo : xiStar < xsplitOf D Q c := lt_of_lt_of_le (lt_add_of_pos_right _ hrX) (hX c hcX')
  have hxq : xsplitOf D Q c ≤ xiStar + q * (xsplitOf D Q c - xiStar) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr hxlo.le)]
  have htail : ∀ x : ℝ, 0 < x → x ≤ xsplitOf D Q c →
      x < pieceYcOf D Q c ∧ θ * r ≤ pieceYcOf D Q c - x := by
    intro x hx hxle
    have ht := (hT c hcT' x hx (hxle.trans hxq)).1 (2 * (Nsplit Q c : ℝ) + 1 / 2) le_rfl
    have hY : chiTildeOf D Q c (2 * (Nsplit Q c : ℝ) + 1 / 2) = pieceYcOf D Q c :=
      chiTilde_of_gtOf D Q c (by linarith only)
    rw [hY] at ht
    exact ⟨ht.1, (mul_le_mul_of_nonneg_left ht.2.2.2.1 hθ.le).trans ht.2.1⟩
  have hylo : xiStar < pieceYcOf D Q c :=
    (htail xiStar xiStar_pos hxlo.le).1
  refine ⟨hNs, ⟨hxlo, ?_⟩, ⟨hylo, ?_⟩, ?_⟩
  · linarith only [(abs_le.mp hxabs).2]
  · linarith only [(abs_le.mp hyabs).2]
  · intro x hx
    obtain ⟨hxy, hgap⟩ := htail x (hw0.trans_le hx.1) hx.2
    exact (mul_le_mul_of_nonneg_left hgap hk0.le).trans (langerTau_sub_ge hw0 hτ hx.1 hxy.le)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChart_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChart_windowOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
