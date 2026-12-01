module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Pot
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartPsi

/-!
# FIVE-U package E7, part 8: `F_even^exact` is positive and continuous on the window

On `[x_-, x_split]` (tip lobe included) `Fexact = ‖F_δ(ζ_D(x))‖ exp(-3π k_tip (max(-τ,0))^{1/2} Ψ_δ(τ))` is continuous and
positive: `ζ_D(x)` is the real point `zetaDReal x` for `x ≤ ξ_*` and `i y(x)` for `x ≥ ξ_*` (glued at `ζ_D(ξ_*) = 0`), it
stays in `closure halfDisc \ singPts` where `F_δ` is continuous, `‖F_δ(ζ_D(x))‖ = ‖ℰ_δ(x)‖ e^{Re ΔΦ_δ(x)} > 0`, and `Ψ_δ` is
continuous on `(-τ_0, ∞)` (`psiDelta_near_zero`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap

lemma zetaD_le {x : ℝ} (hx : x ≤ xiStar) (hx0 : 0 < x) : zetaD (x : ℂ) = (zetaDReal x : ℂ) := by
  rcases hx.eq_or_lt with h | h
  · subst h
    unfold zetaD zetaDReal
    rw [zetaD_arg_eq, cosh_pi_xiStar]; simp
  · exact zetaD_real_lt (by rw [abs_of_pos hx0]; exact h)

lemma zetaD_mem_diff {x : ℝ} (hx : 0 < x) : zetaD (x : ℂ) ∈ closure halfDisc \ singPts := by
  rcases le_or_gt x xiStar with h | h
  · rw [zetaD_le h hx]
    rcases h.eq_or_lt with he | hl
    · subst he
      have : zetaDReal xiStar = 0 := by
        unfold zetaDReal; rw [cosh_pi_xiStar]; simp
      rw [this, Complex.ofReal_zero]
      refine ⟨mem_closure_halfDisc (by simp) (by simp), ?_⟩
      rw [mem_singPts_iff]; norm_num [Complex.ext_iff]
    · exact real_mem_diff (zetaDReal_mem (by rw [abs_of_pos hx]; exact hl))
  · rw [zetaD_ge h.le]
    exact slit_mem_diff (yOfX_mem h)

lemma continuous_zetaDReal : Continuous zetaDReal := by
  unfold zetaDReal
  refine Real.continuous_sqrt.comp (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_)
  have := Real.cosh_pos (π * x)
  have := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  linarith

lemma continuous_yOfX : Continuous yOfX := by
  unfold yOfX
  refine Real.continuous_sqrt.comp (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_)
  have := Real.cosh_pos (π * x)
  have := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- `x ↦ ‖F_δ(ζ_D(x))‖` is continuous on `x > 0` windows. -/
lemma continuousOn_fnorm {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {lo hi : ℝ} (hlo : 0 < lo) :
    ContinuousOn (fun x : ℝ => ‖fDelta Gout δ (zetaD (x : ℂ))‖) (Icc lo hi) := by
  have hcont := (fDelta_hAdm gout_outerDatum_g1Out hδ0 (by linarith)).cont
  have hz : ContinuousOn (fun x : ℝ => zetaD (x : ℂ)) (Icc lo hi) := by
    have h1 : ContinuousOn (fun x : ℝ => zetaD (x : ℂ)) (Icc lo hi ∩ Iic xiStar) :=
      ((Complex.continuous_ofReal.comp continuous_zetaDReal).continuousOn).congr
        (fun x hx => zetaD_le hx.2 (lt_of_lt_of_le hlo hx.1.1))
    have h2 : ContinuousOn (fun x : ℝ => zetaD (x : ℂ)) (Icc lo hi ∩ Ici xiStar) :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_yOfX)).continuousOn).congr
        (fun x hx => zetaD_ge hx.2)
    have := h1.union_of_isClosed h2 (isClosed_Icc.inter isClosed_Iic) (isClosed_Icc.inter isClosed_Ici)
    rwa [← inter_union_distrib_left, Iic_union_Ici, inter_univ] at this
  exact (hcont.comp hz (fun x hx => zetaD_mem_diff (lt_of_lt_of_le hlo hx.1))).norm

lemma fnorm_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {x : ℝ} (hx : 0 < x) :
    0 < ‖fDelta Gout δ (zetaD (x : ℂ))‖ := by
  rw [← EeExt_modulus_all hδ0 hδ1 hx]
  have h := (EeExt_real_pos hδ0 hδ1 x).1
  have : 0 < ‖EeExt δ (x : ℂ)‖ := lt_of_lt_of_le h (Complex.re_le_norm _)
  positivity

/-- **`F_even^exact` on the window**: positive and continuous on `[lo, hi]`, `lo ≥ ξ_* - r_1`. -/
theorem fexact_window (P : CutoffParams) : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ lo hi : ℝ, xiStar - r1 ≤ lo →
      ContinuousOn (Fexact P c) (Icc lo hi) ∧ ∀ x ∈ Icc lo hi, 0 < Fexact P c x := by
  obtain ⟨τ0, M, hτ0, hM, hψ⟩ := psiDelta_near_zero
  obtain ⟨ρ, hρ, hρξ, hnear⟩ := langerTau_near_tip hτ0
  refine ⟨ρ, hρ, hρξ, (16 * P.Kδ) ^ 2 + 1, by nlinarith [sq_nonneg (16 * P.Kδ), P.Kδ_pos], fun c hc lo hi hlo => ?_⟩
  have hKd := P.Kδ_pos
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hδ0 := UpperE1.delta_pos P hc1
  have hδ1 := UpperE1.delta_lt_quarter P hc
  have hlo0 : 0 < lo := by linarith
  have htau : ∀ x ∈ Icc lo hi, -τ0 < langerTau x := by
    intro x hx
    rcases le_or_gt xiStar x with h | h
    · have : 0 ≤ langerTau x := by
        rcases h.eq_or_lt with he | hl
        · rw [← he, langerTau_xiStar]
        · exact (langerTau_pos_of_gt hl).le
      linarith
    · have := (hnear x (by rw [abs_le]; constructor <;> linarith [hx.1])).1
      linarith [(abs_lt.1 this).1]
  refine ⟨?_, fun x hx => ?_⟩
  · unfold Fexact
    have hτc : ContinuousOn langerTau (Icc lo hi) :=
      (contDiffOn_langerTau 0).continuousOn.mono (fun x hx => lt_of_lt_of_le hlo0 hx.1)
    have hmax : ContinuousOn (fun x => max (-(langerTau x)) 0) (Icc lo hi) := (hτc.neg).sup continuousOn_const
    have hpow : ContinuousOn (fun x => (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ)) (Icc lo hi) :=
      hmax.rpow_const (fun x _ => Or.inr (by norm_num))
    have hpsi : ContinuousOn (fun x => psiDelta (delta P c) (langerTau x)) (Icc lo hi) :=
      ((hψ _ hδ0 hδ1).1).comp hτc (fun x hx => htau x hx)
    exact (continuousOn_fnorm hδ0 hδ1 hlo0).mul
      (Real.continuous_exp.comp_continuousOn (((continuousOn_const.mul hpow).mul hpsi).neg))
  · unfold Fexact
    exact mul_pos (fnorm_pos hδ0 hδ1 (lt_of_lt_of_le hlo0 hx.1)) (Real.exp_pos _)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.fexact_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fexact_window

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
