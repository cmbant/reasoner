module

public import FormalResearch.ModularBootstrap.Rigidity.HBOccupancy
public import FormalResearch.ModularBootstrap.Blowup.HbNormLimit

/-!
# Constants of `int:hb-reserve`: `κ_N^res` and `p_N`

`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`): for a strict Hermite-Biehler datum `D : ShellHBData`
(`G_N = D.G`, zeros `z_1 > ... > z_{m_0} = t_m = D.tm`, weights `ω_k = hbQuadWeight D z_k`),

* `hbMass D = ‖G_N‖₁`;
* `hbSlope D = |G_N'(t_m)| / ‖G_N‖₁` (the normalised slope at the terminal node, `> 0`);
* `hbKappa D = ω_{m_0} |G_N'(z_{m_0})| / (ℓ_V ‖G_N‖₁)` (`int:kappa-hb`, with `ℓ_V = c_*`), the slope constant;
* `hbPN D = ‖G_N‖₁⁻¹ ∫_{-∞}^{z_{m_0}} G_N`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Rigidity FormalResearch.ModularBootstrap.FoldTip

/-- `‖G_N‖₁`. -/
noncomputable def hbMass (D : ShellHBData) : ℝ := ∫ x : ℝ, ‖D.G (x : ℂ)‖

lemma hbMass_pos (D : ShellHBData) : 0 < hbMass D := D.G_l1_pos

/-- `|G_N'(t_m)| / ‖G_N‖₁`. -/
noncomputable def hbSlope (D : ShellHBData) : ℝ := -(deriv D.G (D.tm : ℂ)).re / hbMass D

/-- `κ_N^res = ω_{m_0} |G_N'(z_{m_0})| / (ℓ_V ‖G_N‖₁)`, `ℓ_V = c_*` (`int:kappa-hb`). -/
noncomputable def hbKappa (D : ShellHBData) : ℝ := hbQuadWeight D D.tm * hbSlope D / cStar

/-- `p_N = ‖G_N‖₁⁻¹ ∫_{-∞}^{z_{m_0}} G_N`. -/
noncomputable def hbPN (D : ShellHBData) : ℝ := ∫ x in Iic D.tm, D.normG x

/-- `G_N'(t_m) < 0` (`G_N ≥ 0` to the left of `t_m`, `G_N'(t_m) ≠ 0`). -/
lemma hb_deriv_tm_neg (D : ShellHBData) : (deriv D.G (D.tm : ℂ)).re < 0 := by
  have hdG : HasDerivAt (fun x : ℝ => D.G (x : ℂ)) (deriv D.G (D.tm : ℂ)) D.tm := by
    simpa only [mul_one] using (D.G_diff (D.tm : ℂ)).hasDerivAt.comp_ofReal
  set f : ℝ → ℝ := fun x => (D.G (x : ℂ)).re with hf
  have hdf : HasDerivAt f (deriv D.G (D.tm : ℂ)).re D.tm :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt D.tm hdG
  have hne : (deriv D.G (D.tm : ℂ)).re ≠ 0 := fun h0 =>
    D.G_deriv_ne_zero D.tm D.tm_mem (Complex.ext h0 (hb_G_deriv_im_zero D D.tm))
  have hf0 : f D.tm = 0 := by simp [hf, D.G_eq_zero_on_S D.tm D.tm_mem]
  have hslope := hasDerivAt_iff_tendsto_slope.mp hdf
  have hle : (deriv D.G (D.tm : ℂ)).re ≤ 0 := by
    have hlt : Tendsto (slope f D.tm) (𝓝[<] D.tm) (𝓝 (deriv D.G (D.tm : ℂ)).re) :=
      hslope.mono_left (nhdsWithin_mono _ fun x (hx : x < D.tm) => ne_of_lt hx)
    refine le_of_tendsto hlt ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x < D.tm := hx
    rw [slope_def_field, hf0, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (D.G_nonneg_left x hx'.le) (by linarith)
  exact lt_of_le_of_ne hle hne

lemma hbSlope_pos (D : ShellHBData) : 0 < hbSlope D :=
  div_pos (neg_pos.2 (hb_deriv_tm_neg D)) (hbMass_pos D)

lemma hbKappa_pos (D : ShellHBData) : 0 < hbKappa D :=
  div_pos (mul_pos (hbQuadWeight_pos_of_mem D D.tm_mem) (hbSlope_pos D)) cStar_pos

/-- `G_N` is positive somewhere to the left of `t_m`. -/
lemma exists_G_pos_left (D : ShellHBData) : ∃ x : ℝ, x < D.tm ∧ 0 < (D.G (x : ℂ)).re := by
  have hdG : HasDerivAt (fun x : ℝ => D.G (x : ℂ)) (deriv D.G (D.tm : ℂ)) D.tm := by
    simpa only [mul_one] using (D.G_diff (D.tm : ℂ)).hasDerivAt.comp_ofReal
  set f : ℝ → ℝ := fun x => (D.G (x : ℂ)).re with hf
  have hdf : HasDerivAt f (deriv D.G (D.tm : ℂ)).re D.tm :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt D.tm hdG
  have hf0 : f D.tm = 0 := by simp [hf, D.G_eq_zero_on_S D.tm D.tm_mem]
  have hneg := hb_deriv_tm_neg D
  have hlt : Tendsto (slope f D.tm) (𝓝[<] D.tm) (𝓝 (deriv D.G (D.tm : ℂ)).re) :=
    (hasDerivAt_iff_tendsto_slope.mp hdf).mono_left
      (nhdsWithin_mono _ fun x (hx : x < D.tm) => ne_of_lt hx)
  obtain ⟨x, hx1, hx2⟩ := (((hlt.eventually (gt_mem_nhds hneg)).and self_mem_nhdsWithin).and
    (Ioo_mem_nhdsLT (show D.tm - 1 < D.tm by linarith))).exists
  have hx : x < D.tm := hx1.2
  refine ⟨x, hx, ?_⟩
  have h := hx1.1
  rw [slope_def_field, hf0, sub_zero] at h
  by_contra hcon
  push Not at hcon
  have : f x / (x - D.tm) ≥ 0 := div_nonneg_of_nonpos hcon (by linarith)
  linarith

/-- `p_N > 0`. -/
lemma hbPN_pos (D : ShellHBData) : 0 < hbPN D := by
  obtain ⟨x0, hx0, hGx0⟩ := exists_G_pos_left D
  have hcont := D.normG_continuous
  have hnn : ∀ x ∈ Iic D.tm, 0 ≤ D.normG x := fun x hx =>
    div_nonneg (D.G_nonneg_left x hx) (hbMass_pos D).le
  unfold hbPN
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Iic hnn)
    D.normG_integrable.integrableOn]
  have hpos0 : 0 < D.normG x0 := div_pos hGx0 (hbMass_pos D)
  have hopen : IsOpen {x : ℝ | 0 < D.normG x} := isOpen_lt continuous_const hcont
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hopen x0 hpos0
  have hsub : Ioo (max (x0 - e) (x0 - (D.tm - x0))) x0 ⊆ Function.support D.normG ∩ Iic D.tm := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have : x ∈ Metric.ball x0 e := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2, le_max_left (x0 - e) (x0 - (D.tm - x0))]
      exact (hball this).ne'
    · exact (hx.2.trans hx0).le
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  have : max (x0 - e) (x0 - (D.tm - x0)) < x0 := max_lt (by linarith) (by linarith)
  simpa using this

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hbPN_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hbPN_pos

end FormalResearch.ModularBootstrap.Integrality
