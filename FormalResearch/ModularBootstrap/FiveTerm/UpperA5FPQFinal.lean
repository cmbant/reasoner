module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQU
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQAbs
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPExt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombQuad
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQJet

/-! # A5 defect, `Q` structure: the defect profile `Q` of the window and its bounds

Final assembly of step 1 of the structural route: for the window chart `x(w) = G(s w)`, `s = λ/κ`, there is a global `C²` function `Q`
with `Aρ - T_reg - T_tip = a w^{-5/2} Q` on `(0, W]` (`A = windowCombWeight`) and the `hM`, `hR` bounds of `defect_pointwise`.
Class: proved. -/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQFinal

open FiveTerm.UpperDesign UpperA5FPQChart UpperA5FPQIdent UpperA5FPQU UpperA5FPQAbs UpperA5FPExt UpperA5FPQPoint UpperA5FPQJet
  FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Ramped FiveTerm.OuterStrip FormalResearch.Special
  UpperA5WindowCombQuad FormalResearch.ModularBootstrap.Upper.Comb

/-- A `C²` function of the strip height, rescaled to `w = τ/s` and extended to a global `C²` function. -/
theorem ext_scaled {f : ℝ → ℝ} {ρ s W : ℝ} (hf : ContDiffOn ℝ 2 f (Ioo (-ρ) ρ)) (hs : 0 < s)
    (hW : 0 ≤ W) (hsW : s * W < ρ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 2 F ∧ ∀ w ∈ Icc (0 : ℝ) W, F w = f (s * w) ∧ deriv F w = s * deriv f (s * w) ∧
      deriv (deriv F) w = s ^ 2 * deriv (deriv f) (s * w) := by
  have hρ : 0 < ρ := lt_of_le_of_lt (mul_nonneg hs.le hW) hsW
  have hfs : ContDiffOn ℝ 2 (fun w => f (s * w)) (Ioo (-(ρ / s)) (ρ / s)) := by
    refine hf.comp (contDiff_const.mul contDiff_id).contDiffOn ?_
    intro w hw
    rw [mem_Ioo] at hw ⊢
    have e : s * (ρ / s) = ρ := mul_div_cancel₀ ρ hs.ne'
    constructor
    · have := mul_lt_mul_of_pos_left hw.1 hs; rw [mul_neg, e] at this; exact this
    · have := mul_lt_mul_of_pos_left hw.2 hs; rw [e] at this; exact this
  have hr1 : 0 < (ρ / s + W) / 2 := by positivity
  have hWr : W < (ρ / s + W) / 2 := by
    have : W < ρ / s := by rw [lt_div_iff₀ hs]; linarith
    linarith
  have hrR : (ρ / s + W) / 2 < ρ / s := by
    have : W < ρ / s := by rw [lt_div_iff₀ hs]; linarith
    linarith
  obtain ⟨F, hFc, hFeq⟩ := smooth_ext hr1 hrR hfs
  refine ⟨F, hFc, fun w hw => ?_⟩
  have hwr : |w| < (ρ / s + W) / 2 := by
    rw [abs_of_nonneg hw.1]; exact lt_of_le_of_lt hw.2 hWr
  obtain ⟨hd1, hd2⟩ := ext_deriv hFeq hwr
  have e1 : deriv (fun w => f (s * w)) = fun w => s * deriv f (s * w) := by
    funext w; have := deriv_comp_mul_left s f w; simpa using this
  have e2 : deriv (deriv (fun w => f (s * w))) w = s ^ 2 * deriv (deriv f) (s * w) := by
    rw [e1]
    have := deriv_comp_mul_left s (deriv f) w
    have h3 : deriv (fun w => s * deriv f (s * w)) w = s * deriv (fun w => deriv f (s * w)) w :=
      congrFun (deriv_const_mul_field' s) w
    rw [h3, this]; simp; ring
  refine ⟨hFeq w hwr, ?_, ?_⟩
  · rw [hd1, e1]
  · rw [hd2, e2]

/-- The exact pointwise identity `A ρ - T_reg - T_tip = a w^{-5/2} Q` at a point of the window chart. -/
theorem ident_pt (P : CutoffParams) {Qt : ℝ → ℝ} {ρ : ℝ} (H : ChartHyp Qt ρ) {c w : ℝ} (hc : 0 < c)
    (hδ0 : 0 < delta P c) (hδ1 : delta P c ≤ 1 / 4) (hw : 0 < w) (hwρ : lam c / kappaComb * w < ρ) (a : ℝ) :
    let x := langerTauInv (lam c / kappaComb * w)
    let s := lam c / kappaComb
    windowCombWeight P c x * (a * w ^ (-(3 / 2) : ℝ) + a * |airyZero 1| * w ^ (-(5 / 2) : ℝ)) -
        Ggeo P c x * a * w ^ (-(3 / 2) : ℝ) / UpperA5FPMacro.Udet (delta P c) (yOfX x) -
        (Ggeo P c x * a * w ^ (-(3 / 2) : ℝ) / UpperA5FPMacro.Udet (delta P c) (yOfX x)) * epsTip c x =
      a * w ^ (-(5 / 2) : ℝ) * (Gt Qt (s * w) * ((w + |airyZero 1|) * (Uf (delta P c) Qt (s * w) *
        Real.exp (|airyZero 1| * s * Xh Qt (s * w)) - 1) - w * (|airyZero 1| * s * Xh Qt (s * w)))) := by
  intro x s
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  have hs : 0 < s := div_pos hl hκ
  have hτ0 : 0 < s * w := mul_pos hs hw
  have hτ : langerTau x = s * w := langerTau_langerTauInv hτ0.le
  have hxge : xiStar ≤ x := (langerTauInv_spec hτ0.le).1
  have hx : xiStar < x := by
    rcases hxge.eq_or_lt with h | h
    · exfalso; rw [← h, langerTau_xiStar] at hτ; linarith
    · exact h
  have hxρ : langerTau x < ρ := by rw [hτ]; exact hwρ
  have hU := Udet_eq_Uf H hδ0 (by linarith) hx hxρ
  have hG := ggeo_eq P H hc hx hxρ
  have hE := tipE_eq_Xh H hc hx hxρ
  rw [hτ] at hU hG hE
  have hX : UpperDesign.tipE c x = |airyZero 1| * s * Xh Qt (s * w) := hE
  have hwc : windowCombWeight P c x = Ggeo P c x * Real.exp (UpperDesign.tipE c x) := by
    unfold windowCombWeight
    rw [tip_exponent_eq hc hx]; rfl
  have hε : epsTip c x = UpperDesign.tipE c x + |airyZero 1| / w := by
    unfold UpperDesign.tipE
    rw [hτ]
    have : kappaComb * (s * w) = lam c * w := by
      simp only [s]; field_simp
    rw [this]
    have hwne := hw.ne'
    have hlne := hl.ne'
    field_simp
    ring
  have hUpos : 0 < Uf (delta P c) Qt (s * w) := by
    have hτρ : s * w ∈ Ioo (-ρ) ρ := ⟨by linarith [hτ0, H.hρ], hwρ⟩
    obtain ⟨-, -, hR⟩ := range_facts hδ0 hδ1 (H.hq _ hτρ).2
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) hR) _
  have hUne : UpperA5FPMacro.Udet (delta P c) (yOfX x) ≠ 0 := by rw [hU]; exact hUpos.ne'
  have halg := UpperA5FPMacro.defect_algebra (a := a) (z := |airyZero 1|) (w := w) (Gg := Ggeo P c x)
    (X := UpperDesign.tipE c x) (U := UpperA5FPMacro.Udet (delta P c) (yOfX x)) (ε := epsTip c x) hw hUne hε
  rw [hwc]
  rw [halg, hG, hU, hX]
  congr 1
  field_simp

/-- The window weight in the chart: `wCW(x(w)) = Gτ(s w) · U · e^{|a₁| s X_h(s w)}`. -/
theorem wcw_chart (P : CutoffParams) {Qt : ℝ → ℝ} {ρ : ℝ} (H : ChartHyp Qt ρ) {c w : ℝ} (hc : 0 < c)
    (hδ0 : 0 < delta P c) (hδ1 : delta P c ≤ 1 / 4) (hw : 0 < w) (hwρ : lam c / kappaComb * w < ρ) :
    windowCombWeight P c (langerTauInv (lam c / kappaComb * w)) =
      Gt Qt (lam c / kappaComb * w) * Uf (delta P c) Qt (lam c / kappaComb * w) *
        Real.exp (|airyZero 1| * (lam c / kappaComb) * Xh Qt (lam c / kappaComb * w)) := by
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  have hs : 0 < lam c / kappaComb := div_pos hl hκ
  have hτ0 : 0 < lam c / kappaComb * w := mul_pos hs hw
  set x := langerTauInv (lam c / kappaComb * w) with hxdef
  have hτ : langerTau x = lam c / kappaComb * w := langerTau_langerTauInv hτ0.le
  have hxge : xiStar ≤ x := (langerTauInv_spec hτ0.le).1
  have hx : xiStar < x := by
    rcases hxge.eq_or_lt with h | h
    · exfalso; rw [← h, langerTau_xiStar] at hτ; linarith
    · exact h
  have hxρ : langerTau x < ρ := by rw [hτ]; exact hwρ
  have hU := Udet_eq_Uf H hδ0 (by linarith) hx hxρ
  have hG := ggeo_eq P H hc hx hxρ
  have hE := tipE_eq_Xh H hc hx hxρ
  rw [hτ] at hU hG hE
  have hwc : windowCombWeight P c x = Ggeo P c x * Real.exp (UpperDesign.tipE c x) := by
    unfold windowCombWeight
    rw [tip_exponent_eq hc hx]; rfl
  rw [hwc, hG, hU, hE]

/-- **Step 1 of the structural route.**  For any scale `s' ≥ max(s, δ)` (`s = λ/κ`) with `L s' ≤ 1/2` and `s' W ≤ τ₁` there is a
global `C²` profile `Q` with the exact defect identity on `(0, W]` and the `defect_pointwise` bounds.  (`L, τ₁` are absolute.) -/
theorem Q_defect :
    ∃ L τ1 : ℝ, 1 ≤ L ∧ 0 < τ1 ∧ τ1 ≤ 1 ∧ ∀ (P : CutoffParams) {c : ℝ}, 0 < c → 0 < delta P c → delta P c ≤ 1 / 4 →
      ∀ s' : ℝ, lam c / kappaComb ≤ s' → delta P c ≤ s' → L * s' ≤ 1 / 2 →
      ∀ W : ℝ, 0 ≤ W → s' * W ≤ τ1 →
      ∃ Q : ℝ → ℝ, ContDiff ℝ 2 Q ∧
        (∀ w ∈ Icc (0 : ℝ) W, |deriv (deriv Q) w| ≤ 55 * L ^ 2 * (s') ^ 2) ∧
        (∀ w ∈ Icc (0 : ℝ) W, |Q w - Q 0 - deriv Q 0 * w| ≤
          30 * L ^ 3 * s' ^ 2 * w + 15 * L ^ 3 * delta P c * s' * w ^ 2) ∧
        |Q 0| ≤ 4 * L ^ 3 * s' ∧
        |deriv Q 0| ≤ 15 * L ^ 3 * s' ^ 2 ∧
        (∃ Au : ℝ → ℝ, ContDiff ℝ 2 Au ∧
          (∀ w ∈ Ioc (0 : ℝ) W, Au w = windowCombWeight P c (langerTauInv (lam c / kappaComb * w))) ∧
          Au 0 = Real.exp (lam c * cSmTip) ∧ Q 0 = |airyZero 1| * (Au 0 - 1) ∧
          deriv Q 0 = (Au 0 - 1 - lam c * cSmTip) +
            |airyZero 1| * (deriv Au 0 - lam c / kappaComb * g1GeoZero)) ∧
        ∀ a : ℝ, ∀ w ∈ Ioc (0 : ℝ) W,
          windowCombWeight P c (langerTauInv (lam c / kappaComb * w)) *
              (a * w ^ (-(3 / 2) : ℝ) + a * |airyZero 1| * w ^ (-(5 / 2) : ℝ)) -
            Ggeo P c (langerTauInv (lam c / kappaComb * w)) * a * w ^ (-(3 / 2) : ℝ) /
              UpperA5FPMacro.Udet (delta P c) (yOfX (langerTauInv (lam c / kappaComb * w))) -
            (Ggeo P c (langerTauInv (lam c / kappaComb * w)) * a * w ^ (-(3 / 2) : ℝ) /
              UpperA5FPMacro.Udet (delta P c) (yOfX (langerTauInv (lam c / kappaComb * w)))) *
              epsTip c (langerTauInv (lam c / kappaComb * w)) = a * w ^ (-(5 / 2) : ℝ) * Q w := by
  obtain ⟨ρ, Qt, hρ, hQ, h0, hder, hq, hy1, hy2, hQjet⟩ := qt_data
  have H : ChartHyp Qt ρ := ⟨hρ, hQ, h0, hder, hq, hy2⟩
  obtain ⟨hG, hXh⟩ := chart_smooth hρ hQ (fun τ hτ => lt_trans (by positivity) (hq τ hτ).1)
  set τ1 : ℝ := min 1 (ρ / 2) with hτ1
  have hτ1pos : 0 < τ1 := lt_min one_pos (by positivity)
  have hτ1ρ : τ1 < ρ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨LG, hLG1, hLG⟩ := bounded_derivs hG hτ1ρ hρ
  obtain ⟨LX, hLX1, hLX⟩ := bounded_derivs hXh hτ1ρ hρ
  obtain ⟨LU, hLU1, hLU⟩ := Uf_bounds H hτ1ρ
  set z : ℝ := |airyZero 1| with hz
  have hz0 : 0 ≤ z := abs_nonneg _
  set L : ℝ := LG + z * LX + LU + z with hL
  have hL1 : 1 ≤ L := by nlinarith only [hLG1, mul_nonneg hz0 (by linarith : (0:ℝ) ≤ LX), hLU1, hz0]
  refine ⟨L, τ1, hL1, hτ1pos, min_le_left _ _, fun P c hc hδ0 hδ1 s' hss' hδM hLs W hW hsW => ?_⟩
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  set s : ℝ := lam c / kappaComb with hs
  have hs0 : 0 < s := div_pos hl hκ
  set δ : ℝ := delta P c with hδ
  have hs'0 : 0 < s' := lt_of_lt_of_le hs0 hss'
  have hsW1 : s * W ≤ τ1 := le_trans (mul_le_mul_of_nonneg_right hss' hW) hsW
  have hsWρ : s * W < ρ := lt_of_le_of_lt hsW1 hτ1ρ
  have hsW1' : s' * W ≤ 1 := hsW.trans (min_le_left _ _)
  -- the three extended functions
  obtain ⟨Fg, hFg, hFgv⟩ := ext_scaled hG hs0 hW hsWρ
  obtain ⟨FX0, hFX0, hFXv⟩ := ext_scaled hXh hs0 hW hsWρ
  obtain ⟨FU, hFU, hFUv⟩ := ext_scaled (hLU δ hδ0 hδ1).1 hs0 hW hsWρ
  set X' : ℝ → ℝ := fun w => z * s * FX0 w with hX'
  have hX'c : ContDiff ℝ 2 X' := contDiff_const.mul hFX0
  have hX'd : deriv X' = fun w => z * s * deriv FX0 w := deriv_const_mul_field' (z * s)
  have hX'dd : deriv (deriv X') = fun w => z * s * deriv (deriv FX0) w := by
    rw [hX'd]; exact deriv_const_mul_field' (z * s)
  have hτw : ∀ w ∈ Icc (0 : ℝ) W, s * w ∈ Icc 0 τ1 := fun w hw =>
    ⟨mul_nonneg hs0.le hw.1, le_trans (mul_le_mul_of_nonneg_left hw.2 hs0.le) hsW1⟩
  have hzL : z ≤ L := by nlinarith only [hLG1, mul_nonneg hz0 (by linarith : (0:ℝ) ≤ LX), hLU1, hz0, hL]
  have hLGL : LG ≤ L := by nlinarith only [mul_nonneg hz0 (by linarith : (0:ℝ) ≤ LX), hLU1, hz0, hL]
  have hLXL : z * LX ≤ L := by nlinarith only [hLG1, hLU1, hz0, hL]
  have hLUL : LU ≤ L := by nlinarith only [hLG1, mul_nonneg hz0 (by linarith : (0:ℝ) ≤ LX), hz0, hL]
  have hLpos : 0 ≤ L := by linarith
  have hstruct := Q_structure (g := Fg) (X := X') (U := FU) (z := z) hFg hX'c hFU (L := L) (s := s') (δ := δ) (W := W)
    hL1 hs'0 hδ0.le hδM hsW1' hLs hz0 hzL hW
    (fun w hw => by
      obtain ⟨a0, -, -⟩ := hLG _ (hτw w hw)
      rw [(hFgv w hw).1]; exact a0.trans hLGL)
    (fun w hw => by
      obtain ⟨-, a1, -⟩ := hLG _ (hτw w hw)
      rw [(hFgv w hw).2.1, abs_mul, abs_of_nonneg hs0.le]
      calc s * |deriv (Gt Qt) (s * w)| ≤ s' * L := mul_le_mul hss' (a1.trans hLGL) (abs_nonneg _) hs'0.le
        _ = L * s' := by ring)
    (fun w hw => by
      obtain ⟨-, -, a2⟩ := hLG _ (hτw w hw)
      rw [(hFgv w hw).2.2, abs_mul, abs_of_nonneg (sq_nonneg s)]
      calc s ^ 2 * |deriv (deriv (Gt Qt)) (s * w)| ≤ s' ^ 2 * L :=
            mul_le_mul (pow_le_pow_left₀ hs0.le hss' 2) (a2.trans hLGL) (abs_nonneg _) (sq_nonneg _)
        _ = L * s' ^ 2 := by ring)
    (fun w hw => by
      obtain ⟨a0, -, -⟩ := hLX _ (hτw w hw)
      have : X' w = z * s * Xh Qt (s * w) := by simp only [hX', (hFXv w hw).1]
      rw [this, abs_mul, abs_mul, abs_of_nonneg hz0, abs_of_nonneg hs0.le]
      calc z * s * |Xh Qt (s * w)| ≤ z * s' * LX :=
            mul_le_mul (mul_le_mul_of_nonneg_left hss' hz0) a0 (abs_nonneg _) (mul_nonneg hz0 hs'0.le)
        _ = (z * LX) * s' := by ring
        _ ≤ L * s' := mul_le_mul_of_nonneg_right hLXL hs'0.le)
    (fun w hw => by
      obtain ⟨-, a1, -⟩ := hLX _ (hτw w hw)
      rw [hX'd]; simp only [(hFXv w hw).2.1]
      rw [show z * s * (s * deriv (Xh Qt) (s * w)) = (z * s ^ 2) * deriv (Xh Qt) (s * w) by ring, abs_mul,
        abs_of_nonneg (mul_nonneg hz0 (sq_nonneg s))]
      calc z * s ^ 2 * |deriv (Xh Qt) (s * w)| ≤ z * s' ^ 2 * LX :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hss' 2) hz0) a1 (abs_nonneg _)
              (mul_nonneg hz0 (sq_nonneg _))
        _ = (z * LX) * s' ^ 2 := by ring
        _ ≤ L * s' ^ 2 := mul_le_mul_of_nonneg_right hLXL (sq_nonneg _))
    (fun w hw => by
      obtain ⟨-, -, a2⟩ := hLX _ (hτw w hw)
      rw [hX'dd]; simp only [(hFXv w hw).2.2]
      rw [show z * s * (s ^ 2 * deriv (deriv (Xh Qt)) (s * w)) = (z * s ^ 3) * deriv (deriv (Xh Qt)) (s * w) by ring,
        abs_mul, abs_of_nonneg (mul_nonneg hz0 (pow_nonneg hs0.le 3))]
      calc z * s ^ 3 * |deriv (deriv (Xh Qt)) (s * w)| ≤ z * s' ^ 3 * LX :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hss' 3) hz0) a2 (abs_nonneg _)
              (mul_nonneg hz0 (pow_nonneg hs'0.le 3))
        _ = (z * LX) * s' ^ 3 := by ring
        _ ≤ L * s' ^ 3 := mul_le_mul_of_nonneg_right hLXL (pow_nonneg hs'0.le 3))
    (fun w hw => by
      have := ((hLU δ hδ0 hδ1).2 _ (hτw w hw)).1
      rw [(hFUv w hw).1]
      calc |Uf δ Qt (s * w) - 1| ≤ LU * δ * (s * w) := this
        _ ≤ L * δ * s' * w := by
          have h1 : LU * δ * (s * w) ≤ L * δ * (s * w) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLUL hδ0.le) (mul_nonneg hs0.le hw.1)
          have h2 : L * δ * (s * w) ≤ L * δ * (s' * w) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hss' hw.1) (mul_nonneg hLpos hδ0.le)
          nlinarith only [h1, h2])
    (fun w hw => by
      have := ((hLU δ hδ0 hδ1).2 _ (hτw w hw)).2.1
      rw [(hFUv w hw).2.1, abs_mul, abs_of_nonneg hs0.le]
      calc s * |deriv (Uf δ Qt) (s * w)| ≤ s' * (LU * δ) := mul_le_mul hss' this (abs_nonneg _) hs'0.le
        _ ≤ s' * (L * δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLUL hδ0.le) hs'0.le
        _ = L * δ * s' := by ring)
    (fun w hw => by
      have := ((hLU δ hδ0 hδ1).2 _ (hτw w hw)).2.2
      rw [(hFUv w hw).2.2, abs_mul, abs_of_nonneg (sq_nonneg s)]
      calc s ^ 2 * |deriv (deriv (Uf δ Qt)) (s * w)| ≤ s' ^ 2 * (LU * δ) :=
            mul_le_mul (pow_le_pow_left₀ hs0.le hss' 2) this (abs_nonneg _) (sq_nonneg _)
        _ ≤ s' ^ 2 * (L * δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLUL hδ0.le) (sq_nonneg _)
        _ = L * δ * s' ^ 2 := by ring)
  obtain ⟨hQc, hQ2, hQ1, hQR, hQ0⟩ := hstruct
  refine ⟨Qf Fg X' FU z, hQc, hQ2, hQR, hQ0, ?_, ?_, ?_⟩
  · have := hQ1 0 ⟨le_rfl, hW⟩
    simpa using this
  · -- the chart amplitude `Au = g U e^X` and the jets at `0`
    have hw00 : (0 : ℝ) ∈ Icc (0 : ℝ) W := ⟨le_rfl, hW⟩
    have hGt0 : Gt Qt 0 = 1 := Gt_zero H
    have hU0 : Uf δ Qt 0 = 1 := by unfold Uf; rw [H.h0]; simp
    have hXh0 := Xh_zero H hQjet
    have hGt1 := Gt_deriv_zero H hQjet
    obtain ⟨hFg0, hFg1, -⟩ := hFgv 0 hw00
    obtain ⟨hFU0, hFU1, -⟩ := hFUv 0 hw00
    obtain ⟨hFX0', -, -⟩ := hFXv 0 hw00
    rw [mul_zero] at hFg0 hFU0 hFX0' hFg1 hFU1
    have hX'0 : X' 0 = z * s * (-(7 * π / (15 * √2))) := by simp only [hX', hFX0', hXh0]
    have hX'0' : X' 0 = lam c * cSmTip := by
      rw [hX'0]; unfold cSmTip; simp only [hs, hz]; field_simp
    have hFgd : HasDerivAt Fg (deriv Fg 0) 0 := (hFg.differentiable (by norm_num) 0).hasDerivAt
    have hFUd : HasDerivAt FU (deriv FU 0) 0 := (hFU.differentiable (by norm_num) 0).hasDerivAt
    have hX'd1 : HasDerivAt X' (deriv X' 0) 0 := (hX'c.differentiable (by norm_num) 0).hasDerivAt
    have hexp : HasDerivAt (fun w => Real.exp (X' w)) (Real.exp (X' 0) * deriv X' 0) 0 := hX'd1.exp
    have hAuc : ContDiff ℝ 2 (fun w => Fg w * FU w * Real.exp (X' w)) :=
      (hFg.mul hFU).mul (Real.contDiff_exp.comp hX'c)
    have hAud : HasDerivAt (fun w => Fg w * FU w * Real.exp (X' w))
        (deriv Fg 0 * FU 0 * Real.exp (X' 0) + Fg 0 * deriv FU 0 * Real.exp (X' 0) +
          Fg 0 * FU 0 * (Real.exp (X' 0) * deriv X' 0)) 0 := by
      have := (hFgd.mul hFUd).mul hexp
      refine this.congr_deriv ?_
      simp only [Pi.mul_apply]; ring
    have hAu0 : Fg 0 * FU 0 * Real.exp (X' 0) = Real.exp (lam c * cSmTip) := by
      rw [hFg0, hFU0, hGt0, hU0, hX'0']; ring
    refine ⟨fun w => Fg w * FU w * Real.exp (X' w), hAuc, ?_, hAu0, ?_, ?_⟩
    · intro w hw
      have hw0 : w ∈ Icc (0 : ℝ) W := ⟨hw.1.le, hw.2⟩
      show Fg w * FU w * Real.exp (X' w) = _
      rw [wcw_chart P H hc hδ0 hδ1 hw.1 (lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left hw.2 hs0.le) hsW1) hτ1ρ),
        (hFgv w hw0).1, (hFUv w hw0).1]
      have : X' w = z * s * Xh Qt (s * w) := by simp only [hX', (hFXv w hw0).1]
      rw [this]
    · show Qf Fg X' FU z 0 = z * (Fg 0 * FU 0 * Real.exp (X' 0) - 1)
      unfold Qf Bv Vv
      rw [hFg0, hFU0, hGt0, hU0, hX'0']
      ring
    · have hdq := congrFun (deriv_Qf (z := z) hFg hX'c hFU).1 0
      have hAud' := hAud.deriv
      show deriv (Qf Fg X' FU z) 0 = (Fg 0 * FU 0 * Real.exp (X' 0) - 1 - lam c * cSmTip) +
        z * (deriv (fun w => Fg w * FU w * Real.exp (X' w)) 0 - lam c / kappaComb * g1GeoZero)
      rw [hdq, hAud']
      have hg1 : deriv Fg 0 = s * g1GeoZero := by
        rw [hFg1, hGt1]; unfold g1GeoZero; ring
      unfold B1 Bv V1 Vv
      rw [hg1, hFg0, hFU0, hGt0, hU0, hX'0']
      have hcs : lam c / kappaComb = s := rfl
      rw [hcs]
      ring
  · intro a w hw
    have hwρ : s * w < ρ := lt_of_le_of_lt
      (le_trans (mul_le_mul_of_nonneg_left hw.2 hs0.le) hsW1) hτ1ρ
    have hw0 : w ∈ Icc (0 : ℝ) W := ⟨hw.1.le, hw.2⟩
    refine (ident_pt P H hc hδ0 hδ1 hw.1 hwρ a).trans ?_
    congr 1
    unfold Qf Bv Vv
    rw [(hFgv w hw0).1, (hFUv w hw0).1]
    have : X' w = z * s * Xh Qt (s * w) := by simp only [hX', (hFXv w hw0).1]
    rw [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQFinal.ext_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ext_scaled

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQFinal.ident_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ident_pt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQFinal.Q_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Q_defect

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQFinal.wcw_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wcw_chart

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQFinal
