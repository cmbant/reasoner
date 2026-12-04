module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Pot
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartPsi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperFexactOf

/-!
# FIVE-U package E7, part 8: `F_even^exact` is positive and continuous on the window

On `[x_-, x_split]` (tip lobe included) `Fexact = ‖F_δ(ζ_D(x))‖ exp(-3π k_tip (max(-τ,0))^{1/2} Ψ_δ(τ))` is continuous and
positive: `ζ_D(x)` is the real point `zetaDReal x` for `x ≤ ξ_*` and `i y(x)` for `x ≥ ξ_*` (glued at `ζ_D(ξ_*) = 0`), it
stays in `closure halfDisc \ singPts` where `F_δ` is continuous, `‖F_δ(ζ_D(x))‖ = ‖ℰ_δ(x)‖ e^{Re ΔΦ_δ(x)} > 0`, and `Ψ_δ` is
continuous on `(-τ_0, ∞)` (`psiDelta_near_zero`).  Class: proved.

Over `D : UpperDatum` (`fexactOf_window`, input `E0Of D.toOuterTipDatum`): the continuity of `F_δ^{(D)}` is the datum field `hfDelta_cont`, the modulus
identity on the lobe is `hEeExt_modulus_lobe`; the Virasoro `fexact_window` is the instance of the abstract `fexact_window_of_ext`.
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

/-- `x ↦ ‖F_δ^{(D)}(ζ_D(x))‖` is continuous on `x > 0` windows (`D.hfDelta_cont`). -/
lemma continuousOn_fnormOf (D : UpperDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {lo hi : ℝ} (hlo : 0 < lo) :
    ContinuousOn (fun x : ℝ => ‖fDelta D.Gout δ (zetaD (x : ℂ))‖) (Icc lo hi) := by
  have hcont := D.hfDelta_cont hδ0 hδ1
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

/-- `x ↦ ‖F_δ(ζ_D(x))‖` is continuous on `x > 0` windows. -/
lemma continuousOn_fnorm {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {lo hi : ℝ} (hlo : 0 < lo) :
    ContinuousOn (fun x : ℝ => ‖fDelta Gout δ (zetaD (x : ℂ))‖) (Icc lo hi) :=
  continuousOn_fnormOf virasoroUpperDatum hδ0 hδ1 hlo

lemma fnorm_posOf (D : UpperDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {x : ℝ} (hx : 0 < x) :
    0 < ‖fDelta D.Gout δ (zetaD (x : ℂ))‖ := by
  rw [← EeExt_modulus_allOf D hδ0 hδ1 hx]
  have h := (D.hEeExt_real hδ0 hδ1 x).1
  have : 0 < ‖D.EeExt δ (x : ℂ)‖ := lt_of_lt_of_le h (Complex.re_le_norm _)
  positivity

lemma fnorm_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {x : ℝ} (hx : 0 < x) :
    0 < ‖fDelta Gout δ (zetaD (x : ℂ))‖ :=
  fnorm_posOf virasoroUpperDatum hδ0 hδ1 hx

/-- **`F_even^exact` on the window, abstract form**: for a family `fn δ` of continuous positive moduli on `x > 0` and a tip slope
`ψ δ` continuous on `(-τ_0, ∞)` with bounded derivative on `|τ| < τ_0/2` (`psiDelta_near_zero`), the product
`fn δ x · exp(-3π k_tip (max(-τ(x),0))^{1/2} ψ δ (τ(x)))` is positive and continuous on `[lo, hi]`, `lo ≥ ξ_* - r_1`.
Instances: `fexact_window` (Virasoro `Fexact`) and `fexactOf_window` (`FexactOf D`). -/
theorem fexact_window_of_ext {fn ψ : ℝ → ℝ → ℝ}
    (hψ : ∃ τ0 M : ℝ, 0 < τ0 ∧ 0 < M ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ContinuousOn (ψ δ) (Ioi (-τ0)) ∧
        ∀ τ : ℝ, |τ| < τ0 / 2 → ∃ d : ℝ, HasDerivAt (ψ δ) d τ ∧ |d| ≤ M)
    (hfc : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ lo hi : ℝ, 0 < lo → ContinuousOn (fn δ) (Icc lo hi))
    (hfp : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ x : ℝ, 0 < x → 0 < fn δ x) (P : CutoffParams) :
    ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → ∀ lo hi : ℝ, xiStar - r1 ≤ lo →
        ContinuousOn (fun x => fn (delta P c) x *
          Real.exp (-(3 * π * kTip * (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ) * ψ (delta P c) (langerTau x))))
          (Icc lo hi) ∧
        ∀ x ∈ Icc lo hi, 0 < fn (delta P c) x *
          Real.exp (-(3 * π * kTip * (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ) * ψ (delta P c) (langerTau x))) := by
  obtain ⟨τ0, M, hτ0, hM, hψ⟩ := hψ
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
  · have hτc : ContinuousOn langerTau (Icc lo hi) :=
      (contDiffOn_langerTau 0).continuousOn.mono (fun x hx => lt_of_lt_of_le hlo0 hx.1)
    have hmax : ContinuousOn (fun x => max (-(langerTau x)) 0) (Icc lo hi) := (hτc.neg).sup continuousOn_const
    have hpow : ContinuousOn (fun x => (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ)) (Icc lo hi) :=
      hmax.rpow_const (fun x _ => Or.inr (by norm_num))
    have hpsi : ContinuousOn (fun x => ψ (delta P c) (langerTau x)) (Icc lo hi) :=
      ((hψ _ hδ0 hδ1).1).comp hτc (fun x hx => htau x hx)
    exact (hfc _ hδ0 hδ1 lo hi hlo0).mul
      (Real.continuous_exp.comp_continuousOn (((continuousOn_const.mul hpow).mul hpsi).neg))
  · exact mul_pos (hfp _ hδ0 hδ1 x (lt_of_lt_of_le hlo0 hx.1)) (Real.exp_pos _)

/-- **`F_even^{exact,(D)}` on the window**: `FexactOf D` is positive and continuous on `[lo, hi]`, `lo ≥ ξ_* - r_1`
(input: `E0Of D`).  Class: proved. -/
theorem fexactOf_window (D : UpperDatum) (he0 : UpperE0.E0Of D.toOuterTipDatum) (P : CutoffParams) :
    ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → ∀ lo hi : ℝ, xiStar - r1 ≤ lo →
        ContinuousOn (UpperE10.FexactOf D.toOuterTipDatum P c) (Icc lo hi) ∧
          ∀ x ∈ Icc lo hi, 0 < UpperE10.FexactOf D.toOuterTipDatum P c x :=
  fexact_window_of_ext (fn := fun δ x => ‖fDelta D.Gout δ (zetaD (x : ℂ))‖)
    (ψ := UpperE0.psiDeltaOf D.toOuterTipDatum) (psiDeltaOf_near_zero D.toOuterTipDatum he0)
    (fun _ hδ0 hδ1 _ _ hlo => continuousOn_fnormOf D hδ0 hδ1 hlo)
    (fun _ hδ0 hδ1 _ hx => fnorm_posOf D hδ0 hδ1 hx) P

/-- **`F_even^exact` on the window**: positive and continuous on `[lo, hi]`, `lo ≥ ξ_* - r_1`. -/
theorem fexact_window (P : CutoffParams) : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ lo hi : ℝ, xiStar - r1 ≤ lo →
      ContinuousOn (Fexact P c) (Icc lo hi) ∧ ∀ x ∈ Icc lo hi, 0 < Fexact P c x :=
  fexact_window_of_ext (fn := fun δ x => ‖fDelta Gout δ (zetaD (x : ℂ))‖) (ψ := psiDelta) psiDelta_near_zero
    (fun _ hδ0 hδ1 _ _ hlo => continuousOn_fnorm hδ0 hδ1 hlo)
    (fun _ hδ0 hδ1 _ hx => fnorm_pos hδ0 hδ1 hx) P

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.fexact_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fexact_window

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.fexactOf_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fexactOf_window

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
