module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho

/-! # A5 step (4a-ii) data: shifted amplitude, Taylor facts and the near region

For `A` and a shift `e` (both `C^2`) set `φ w = w + e w`, `f w = A (φ w)` and
`uAmp w = f w - f 0 - f'(0) w`, `remA v = A v - A 0 - A'(0) v`.  `Hyp` bundles the hypotheses of the
shift comparison `fp_shift` (see `UpperA5FPShift2`): `|A''| ≤ B` on `[-1, W+1]`, `|e| ≤ e0`, `|e'| ≤ δ1`,
`|e''| ≤ δ2` on `[0, W]`.  This module proves the chain-rule facts and the quadratic bound of `uAmp` on `[0,1]`.
Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift

open UpperA5WindowAiry UpperA5WindowFinitePart UpperA5FPRho UpperDesign FormalResearch.Special

structure Hyp (A e : ℝ → ℝ) (W B δ1 δ2 e0 : ℝ) : Prop where
  hA : ContDiff ℝ 2 A
  he : ContDiff ℝ 2 e
  hW : 2 ≤ W
  hB : 0 ≤ B
  hδ1 : 0 ≤ δ1
  hδ1' : δ1 ≤ 1 / 4
  hδ2 : 0 ≤ δ2
  he0 : 0 ≤ e0
  he0' : e0 ≤ 1 / 4
  hA2 : ∀ v ∈ Icc (-1 : ℝ) (W + 1), |deriv (deriv A) v| ≤ B
  heb : ∀ w ∈ Icc (0 : ℝ) W, |e w| ≤ e0 ∧ |deriv e w| ≤ δ1 ∧ |deriv (deriv e) w| ≤ δ2

/-- The amplitude pulled back by the shift. -/
noncomputable def shiftF (A e : ℝ → ℝ) (w : ℝ) : ℝ := A (w + e w)

noncomputable def remA (A : ℝ → ℝ) (v : ℝ) : ℝ := A v - A 0 - deriv A 0 * v

noncomputable def uAmp (A e : ℝ → ℝ) (w : ℝ) : ℝ :=
  shiftF A e w - shiftF A e 0 - deriv (shiftF A e) 0 * w

section
variable {A e : ℝ → ℝ} {W B δ1 δ2 e0 : ℝ}

theorem Hyp.diffA (H : Hyp A e W B δ1 δ2 e0) : Differentiable ℝ A := H.hA.differentiable (by norm_num)
theorem Hyp.diffe (H : Hyp A e W B δ1 δ2 e0) : Differentiable ℝ e := H.he.differentiable (by norm_num)

theorem Hyp.contA' (H : Hyp A e W B δ1 δ2 e0) : Continuous (deriv A) := by
  have h2 : ContDiff ℝ (1 + 1) A := by norm_num; exact H.hA
  exact ((contDiff_succ_iff_deriv (n := 1)).mp h2).2.2.continuous

theorem Hyp.conte' (H : Hyp A e W B δ1 δ2 e0) : Continuous (deriv e) := by
  have h2 : ContDiff ℝ (1 + 1) e := by norm_num; exact H.he
  exact ((contDiff_succ_iff_deriv (n := 1)).mp h2).2.2.continuous

theorem Hyp.rem_bd (H : Hyp A e W B δ1 δ2 e0) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) (W + 1)) :
    |deriv A v - deriv A 0| ≤ B * |v| ∧ |remA A v| ≤ B * v ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) (W + 1) := ⟨by norm_num, by linarith only [H.hW]⟩
  have := taylor_two H.hA (M := B) (t := v)
    (fun z hz => H.hA2 z (uIcc_subset_Icc h0 hv hz))
  refine ⟨this.1, ?_⟩
  have e : remA A v = A v - A 0 - deriv A 0 * v := rfl
  rw [e]; exact this.2

theorem Hyp.e_bd2 (H : Hyp A e W B δ1 δ2 e0) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) W) :
    |e w - e 0 - deriv e 0 * w| ≤ δ2 * w ^ 2 := by
  have := (taylor_two H.he (M := δ2) (t := w)
    (fun z hz => (H.heb z (by rw [uIcc_of_le hw.1] at hz; exact ⟨hz.1, hz.2.trans hw.2⟩)).2.2)).2
  exact this

theorem Hyp.hasDerivAt_shiftF (H : Hyp A e W B δ1 δ2 e0) (w : ℝ) :
    HasDerivAt (shiftF A e) (deriv A (w + e w) * (1 + deriv e w)) w := by
  have h1 : HasDerivAt (fun w => w + e w) (1 + deriv e w) w :=
    (hasDerivAt_id w).add (H.diffe w).hasDerivAt
  exact ((H.diffA (w + e w)).hasDerivAt).comp w h1

theorem Hyp.deriv_shiftF (H : Hyp A e W B δ1 δ2 e0) (w : ℝ) :
    deriv (shiftF A e) w = deriv A (w + e w) * (1 + deriv e w) := (H.hasDerivAt_shiftF w).deriv

theorem Hyp.contDiff_shiftF (H : Hyp A e W B δ1 δ2 e0) : ContDiff ℝ 2 (shiftF A e) :=
  H.hA.comp (contDiff_id.add H.he)

theorem Hyp.deriv2_shiftF (H : Hyp A e W B δ1 δ2 e0) (w : ℝ) :
    deriv (deriv (shiftF A e)) w =
      deriv (deriv A) (w + e w) * (1 + deriv e w) ^ 2 + deriv A (w + e w) * deriv (deriv e) w := by
  have hd : deriv (shiftF A e) = fun w => deriv A (w + e w) * (1 + deriv e w) := funext H.deriv_shiftF
  rw [hd]
  have h2 : ContDiff ℝ (1 + 1) A := by norm_num; exact H.hA
  have h3 : ContDiff ℝ (1 + 1) e := by norm_num; exact H.he
  have hA' : Differentiable ℝ (deriv A) :=
    (((contDiff_succ_iff_deriv (n := 1)).mp h2).2.2).differentiable (by norm_num)
  have he' : Differentiable ℝ (deriv e) :=
    (((contDiff_succ_iff_deriv (n := 1)).mp h3).2.2).differentiable (by norm_num)
  have h1 : HasDerivAt (fun w => w + e w) (1 + deriv e w) w :=
    (hasDerivAt_id w).add (H.diffe w).hasDerivAt
  have hc := (hA' (w + e w)).hasDerivAt.comp w h1
  have hm := hc.mul ((hasDerivAt_const w (1 : ℝ)).add (he' w).hasDerivAt)
  have hfun : (fun w => deriv A (w + e w) * (1 + deriv e w)) =
      (deriv A ∘ fun w => w + e w) * ((fun _ => (1 : ℝ)) + deriv e) := by
    funext x; simp [Pi.mul_apply]
  rw [hfun, hm.deriv]
  simp only [Pi.add_apply, Function.comp_apply]
  ring

theorem Hyp.phi_bd (H : Hyp A e W B δ1 δ2 e0) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) W) :
    w - e0 ≤ w + e w ∧ w + e w ≤ w + e0 := by
  have := (abs_le.mp (H.heb w hw).1); constructor <;> linarith only [this.1, this.2]

/-- Quadratic bound of the shifted remainder on `[0,1]`. -/
theorem Hyp.near_bd (H : Hyp A e W B δ1 δ2 e0) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    |uAmp A e w| ≤ (2 * B + (|deriv A 0| + 2 * B) * δ2) * w ^ 2 := by
  have hW := H.hW
  have hbd : ∀ z ∈ uIcc (0 : ℝ) w, |deriv (deriv (shiftF A e)) z| ≤ 2 * B + (|deriv A 0| + 2 * B) * δ2 := by
    intro z hz
    rw [uIcc_of_le hw.1] at hz
    have hzW : z ∈ Icc (0 : ℝ) W := ⟨hz.1, by linarith only [hz.2, hw.2, hW]⟩
    obtain ⟨h1, h2, h3⟩ := H.heb z hzW
    have hφ : z + e z ∈ Icc (-1 : ℝ) (W + 1) := by
      have := abs_le.mp h1
      constructor <;> linarith only [this.1, this.2, hz.1, hz.2, hw.2, H.he0', hW]
    rw [H.deriv2_shiftF]
    have hA2 := H.hA2 _ hφ
    have hA1 := (H.rem_bd hφ).1
    have hφ' : |z + e z| ≤ 2 := by
      have := abs_le.mp h1
      rw [abs_le]; constructor <;> linarith only [this.1, this.2, hz.1, hz.2, hw.2, H.he0']
    have hA1' : |deriv A (z + e z)| ≤ |deriv A 0| + 2 * B := by
      calc |deriv A (z + e z)| = |(deriv A (z + e z) - deriv A 0) + deriv A 0| := by ring_nf
        _ ≤ |deriv A (z + e z) - deriv A 0| + |deriv A 0| := abs_add_le _ _
        _ ≤ B * |z + e z| + |deriv A 0| := by linarith only [hA1]
        _ ≤ |deriv A 0| + 2 * B := by nlinarith only [hφ', H.hB]
    have hq : |1 + deriv e z| ^ 2 ≤ 2 := by
      have := abs_le.mp h2
      have : |1 + deriv e z| ≤ 5 / 4 := by
        rw [abs_le]; constructor <;> linarith only [this.1, this.2, H.hδ1']
      nlinarith only [this, abs_nonneg (1 + deriv e z)]
    calc |deriv (deriv A) (z + e z) * (1 + deriv e z) ^ 2 + deriv A (z + e z) * deriv (deriv e) z|
        ≤ |deriv (deriv A) (z + e z) * (1 + deriv e z) ^ 2| + |deriv A (z + e z) * deriv (deriv e) z| :=
          abs_add_le _ _
      _ = |deriv (deriv A) (z + e z)| * |1 + deriv e z| ^ 2 + |deriv A (z + e z)| * |deriv (deriv e) z| := by
          rw [abs_mul, abs_mul, abs_pow]
      _ ≤ B * 2 + (|deriv A 0| + 2 * B) * δ2 := by
          have := mul_le_mul hA2 hq (sq_nonneg _) H.hB
          have := mul_le_mul hA1' h3 (abs_nonneg _) (by nlinarith only [abs_nonneg (deriv A 0), H.hB])
          linarith only [this, ‹|deriv (deriv A) (z + e z)| * |1 + deriv e z| ^ 2 ≤ B * 2›]
      _ = _ := by ring
  have := (taylor_two H.contDiff_shiftF (M := 2 * B + (|deriv A 0| + 2 * B) * δ2) (t := w) hbd).2
  exact this

end

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift.Hyp.near_bd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hyp.near_bd

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift.Hyp.deriv2_shiftF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hyp.deriv2_shiftF

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift
