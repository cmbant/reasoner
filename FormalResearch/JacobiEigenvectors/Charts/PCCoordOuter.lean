module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordAnalytic
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordMoser
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkPhasesPC
public import FormalResearch.JacobiEigenvectors.TheoremA.GeometrySoftUnif

/-!
# Paper J, Phase II (WP4): `C^1` linear extension, outer continuation, `mu0_S0`, and `zeta_T`

Provides the helper machinery that turns the local Moser coordinate (`exists_moser_pc_coord` in
`Charts/PCCoordMoser.lean`) and Morse data (`exists_morse_pc_data` in `Charts/PCCoordAnalytic.lean`)
into the full soft-edge parabolic-cylinder coordinate on `|x| ≤ 2 η` and its `C^1` extension to `ℝ`:
* `extC1Linear`: `C^1` linear extension of a `C^1` function on `[a, b]` to all of `ℝ`, preserving
  derivatives on `[a, b]` (including endpoints) and global derivative bounds.
* `arccoshR_contDiffOn`: `C^n` regularity of `arccoshR` on `[c, d]` (`1 < c < d`).
* `exists_modelOutInv`: `C^3` inverse of the model outer action
  `F_out(z_lo, m, z) = ∫_{z_lo}^z (1/2) √(ξ^2 - 4 m) dξ` on `z ≥ z_lo` (`4 |m| ≤ z_lo^2 / 2`).
* `jointC_glue3`: gluing three `JointC` functions on overlapping closed intervals
  `[A, b1]`, `[a2, b2]`, `[a3, B]` (`A < a2 < b1 < a3 < b2 < B`) into one `JointC` function on `[A, B]`.
* `mu0_S0_of_moser`: proves the well-action identity `π μ₀(α) = ∫_0^L arccos Υ_0 du` (`eq:cha-mu0`,
  `SoftEdgeCore.mu0_S0`) from the Moser dispersion identity and `integral_sqrt_sub_sq`.
* `zeta_T_of_disp`: proves `cT * (-Tfun) ≤ ζ^2 / 4 - μ₀` (`SoftEdgeCore.zeta_T`) from the outer
  dispersion identity `(1/2) √(ζ^2 - 4 μ₀) ∂_x ζ = arccoshR Υ_0`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

/-! ### Section 1: `C^1` linear extension outside `[a, b]` -/

/-- `C^1` linear extension of `f` outside `[a, b]` using its endpoint one-sided derivatives. -/
def extC1Linear (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < a then f a + derivWithin f (Icc a b) a * (x - a)
  else if b < x then f b + derivWithin f (Icc a b) b * (x - b)
  else f x

/-- Derivative of `extC1Linear a b f` on all of `ℝ` (clamped at the endpoints). -/
def extC1LinearDeriv (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < a then derivWithin f (Icc a b) a
  else if b < x then derivWithin f (Icc a b) b
  else derivWithin f (Icc a b) x

lemma extC1Linear_eq {a b : ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc a b) :
    extC1Linear a b f x = f x := by
  unfold extC1Linear
  rw [if_neg (not_lt.mpr hx.1), if_neg (not_lt.mpr hx.2)]

lemma extC1Linear_hasDerivAt {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (x : ℝ) :
    HasDerivAt (extC1Linear a b f) (extC1LinearDeriv a b f x) x := by
  set d := fun y => derivWithin f (Icc a b) y
  have hf_d : ∀ y ∈ Icc a b, HasDerivWithinAt f (d y) (Icc a b) y := fun y hy =>
    (hf.differentiableOn one_ne_zero y hy).hasDerivWithinAt
  by_cases hxa : x < a
  · have hlin : HasDerivAt (fun y => f a + d a * (y - a)) (d a) x := by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul (d a)).const_add (f a)
    have hev : extC1Linear a b f =ᶠ[𝓝 x] fun y => f a + d a * (y - a) := by
      filter_upwards [Iio_mem_nhds hxa] with y hy
      unfold extC1Linear; rw [if_pos (mem_Iio.mp hy)]
    have hd : extC1LinearDeriv a b f x = d a := by unfold extC1LinearDeriv; rw [if_pos hxa]
    rw [hd]; exact hlin.congr_of_eventuallyEq hev
  · by_cases hbx : b < x
    · have hlin : HasDerivAt (fun y => f b + d b * (y - b)) (d b) x := by
        simpa using (((hasDerivAt_id x).sub_const b).const_mul (d b)).const_add (f b)
      have hev : extC1Linear a b f =ᶠ[𝓝 x] fun y => f b + d b * (y - b) := by
        filter_upwards [Ioi_mem_nhds hbx] with y hy
        have hby : b < y := mem_Ioi.mp hy
        unfold extC1Linear; rw [if_neg (not_lt.mpr (hab.le.trans hby.le)), if_pos hby]
      have hd : extC1LinearDeriv a b f x = d b := by
        unfold extC1LinearDeriv; rw [if_neg hxa, if_pos hbx]
      rw [hd]; exact hlin.congr_of_eventuallyEq hev
    · have hx : x ∈ Icc a b := ⟨not_lt.mp hxa, not_lt.mp hbx⟩
      have hd_eq : extC1LinearDeriv a b f x = d x := by
        unfold extC1LinearDeriv; rw [if_neg hxa, if_neg hbx]
      rw [hd_eq]
      rcases hx.1.eq_or_lt with rfl | hax
      · -- Left endpoint `x = a`: glue `Iic a` (linear) and `Ici a` (`f`)
        have hleft : HasDerivWithinAt (extC1Linear a b f) (d a) (Iic a) a := by
          have hlin : HasDerivWithinAt (fun y => f a + d a * (y - a)) (d a) (Iic a) a := by
            simpa using (((hasDerivWithinAt_id a (Iic a)).sub_const a).const_mul (d a)).const_add (f a)
          refine hlin.congr (fun y hy => ?_) (by simp [extC1Linear_eq hx])
          rcases hy.eq_or_lt with rfl | hlt
          · simp [extC1Linear_eq hx]
          · unfold extC1Linear; rw [if_pos hlt]
        have hright : HasDerivWithinAt (extC1Linear a b f) (d a) (Ici a) a := by
          have hf_r : HasDerivWithinAt f (d a) (Ici a) a :=
            (hf_d a hx).mono_of_mem_nhdsWithin
              (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hab, fun y ⟨hy1, hy2⟩ => ⟨hy2, hy1.le⟩⟩)
          refine hf_r.congr_of_eventuallyEq ?_ (extC1Linear_eq hx)
          filter_upwards [mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hab, fun y hy => hy⟩] with y ⟨hy1, hy2⟩
          exact extC1Linear_eq ⟨hy2, hy1.le⟩
        exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := a)]; exact hleft.union hright)
      · rcases hx.2.eq_or_lt with hxb_eq | hxb
        · subst x
          -- Right endpoint `x = b`: glue `Iic b` (`f`) and `Ici b` (linear)
          have hleft : HasDerivWithinAt (extC1Linear a b f) (d b) (Iic b) b := by
            have hf_l : HasDerivWithinAt f (d b) (Iic b) b :=
              (hf_d b hx).mono_of_mem_nhdsWithin
                (mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hab, fun y ⟨hy1, hy2⟩ => ⟨hy1.le, hy2⟩⟩)
            refine hf_l.congr_of_eventuallyEq ?_ (extC1Linear_eq hx)
            filter_upwards [mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hab, fun y hy => hy⟩] with y ⟨hy1, hy2⟩
            exact extC1Linear_eq ⟨hy1.le, hy2⟩
          have hright : HasDerivWithinAt (extC1Linear a b f) (d b) (Ici b) b := by
            have hlin : HasDerivWithinAt (fun y => f b + d b * (y - b)) (d b) (Ici b) b := by
              simpa using (((hasDerivWithinAt_id b (Ici b)).sub_const b).const_mul (d b)).const_add (f b)
            refine hlin.congr (fun y hy => ?_) (by simp [extC1Linear_eq hx])
            rcases hy.eq_or_lt with rfl | hgt
            · simp [extC1Linear_eq hx]
            · unfold extC1Linear; rw [if_neg (not_lt.mpr (hab.le.trans hgt.le)), if_pos hgt]
          exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := b)]; exact hleft.union hright)
        · -- Interior `a < x < b`
          have hnh : Icc a b ∈ 𝓝 x := Icc_mem_nhds hax hxb
          have hev : extC1Linear a b f =ᶠ[𝓝 x] f := by
            filter_upwards [hnh] with y hy; exact extC1Linear_eq hy
          exact ((hf_d x hx).hasDerivAt hnh).congr_of_eventuallyEq hev

lemma extC1Linear_deriv {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (x : ℝ) :
    deriv (extC1Linear a b f) x = extC1LinearDeriv a b f x :=
  (extC1Linear_hasDerivAt hab hf x).deriv

lemma extC1Linear_deriv_eq {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    deriv (extC1Linear a b f) x = derivWithin f (Icc a b) x := by
  rw [extC1Linear_deriv hab hf x]
  unfold extC1LinearDeriv
  rw [if_neg (not_lt.mpr hx.1), if_neg (not_lt.mpr hx.2)]

lemma extC1Linear_contDiff {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) : ContDiff ℝ 1 (extC1Linear a b f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (extC1Linear_hasDerivAt hab hf x).differentiableAt, ?_⟩
  have hdeq : deriv (extC1Linear a b f) = fun x => derivWithin f (Icc a b) (max a (min b x)) := by
    ext x
    rw [extC1Linear_deriv hab hf x]
    unfold extC1LinearDeriv
    by_cases hxa : x < a
    · rw [if_pos hxa, min_eq_right (hxa.le.trans hab.le), max_eq_left hxa.le]
    · by_cases hbx : b < x
      · rw [if_neg hxa, if_pos hbx, min_eq_left hbx.le, max_eq_right hab.le]
      · rw [if_neg hxa, if_neg hbx, min_eq_right (not_lt.mp hbx), max_eq_right (not_lt.mp hxa)]
  rw [hdeq]
  have hd_cont : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  exact hd_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun x => ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩)

lemma extC1Linear_deriv_bounds {a b dm dp : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hbd : ∀ x ∈ Icc a b, dm ≤ derivWithin f (Icc a b) x ∧ derivWithin f (Icc a b) x ≤ dp) (x : ℝ) :
    dm ≤ deriv (extC1Linear a b f) x ∧ deriv (extC1Linear a b f) x ≤ dp := by
  rw [extC1Linear_deriv hab hf x]
  unfold extC1LinearDeriv
  split_ifs with h1 h2
  · exact hbd a (left_mem_Icc.mpr hab.le)
  · exact hbd b (right_mem_Icc.mpr hab.le)
  · exact hbd x ⟨not_lt.mp h1, not_lt.mp h2⟩

/-! ### Section 2: `arccoshR` smoothness and model outer action inversion -/

lemma arccoshR_contDiffOn {c d : ℝ} (hc : 1 < c) (n : ℕ) :
    ContDiffOn ℝ (n : WithTop ℕ∞) arccoshR (Icc c d) := by
  intro x hx
  have hx1 : 1 < x := lt_of_lt_of_le hc hx.1
  have hsq : 0 < x ^ 2 - 1 := by nlinarith
  have h1 : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y : ℝ => y ^ 2 - 1) x :=
    ((contDiff_id.pow 2).sub contDiff_const).contDiffAt
  have h2 : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y : ℝ => Real.sqrt (y ^ 2 - 1)) x := by
    have hr := (Real.contDiffAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hsq.ne')).comp x h1
    exact hr.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => Real.sqrt_eq_rpow _))
  have h3 : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y : ℝ => y + Real.sqrt (y ^ 2 - 1)) x :=
    contDiffAt_id.add h2
  have hpos : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  exact (h3.log hpos.ne').contDiffWithinAt

/-- Model outer action `F_out(z_lo, m, z) = ∫_{z_lo}^z (1/2) √(ξ^2 - 4 m) dξ`. -/
def modelOutAct (z_lo m z : ℝ) : ℝ :=
  ∫ ξ in z_lo..z, (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m)

/-- `C^3` inversion of `modelOutAct z_lo m` for `|m| ≤ m_hi`, `4 m_hi ≤ z_lo^2 / 2`, on `A ∈ [0, A_hi]`. -/
lemma exists_modelOutInv {z_lo m_hi A_hi : ℝ} (hz_lo : 0 < z_lo) (hm_hi : 0 ≤ m_hi)
    (hA_hi : 0 < A_hi) (h4m : 4 * m_hi ≤ z_lo ^ 2 / 2) :
    ∃ (z_hi : ℝ) (inv : ℝ → ℝ → ℝ),
      z_lo < z_hi ∧
      JointC (Icc (-m_hi) m_hi) 0 A_hi 3 inv ∧
      (∀ m ∈ Icc (-m_hi) m_hi, ∀ A ∈ Icc 0 A_hi,
        inv m A ∈ Icc z_lo z_hi ∧ modelOutAct z_lo m (inv m A) = A) ∧
      (∀ m ∈ Icc (-m_hi) m_hi, ∀ z ∈ Icc z_lo z_hi,
        modelOutAct z_lo m z ∈ Icc 0 A_hi → inv m (modelOutAct z_lo m z) = z) ∧
      (∀ m ∈ Icc (-m_hi) m_hi, ∀ A ∈ Icc 0 A_hi,
        derivWithin (inv m) (Icc 0 A_hi) A = 2 / Real.sqrt (inv m A ^ 2 - 4 * m)) := by
  -- Lower bound on the integrand `(1/2) √(ξ^2 - 4 m) ≥ c_lo := z_lo / 4` for `ξ ≥ z_lo / 2`?
  -- Actually `z_lo0 := z_lo * 3 / 4` satisfies `4 m_hi ≤ z_lo^2 / 2`, so `z_lo0^2 - 4 m_hi = 9/16 z_lo^2 - 4 m_hi ≥ z_lo^2 / 16`!
  -- Working on `Icc z_lo0 z_hi` puts `z_lo` in the INTERIOR `Ioo z_lo0 z_hi` so `JointC.inv1D` applies directly!
  set z_lo0 : ℝ := 3 * z_lo / 4
  have hz_lo0_lt : z_lo0 < z_lo := by dsimp only [z_lo0]; linarith
  have hz_lo0_pos : 0 < z_lo0 := by dsimp only [z_lo0]; linarith
  have harg_lb : ∀ m ∈ Icc (-m_hi) m_hi, ∀ ξ, z_lo0 ≤ ξ → z_lo ^ 2 / 16 ≤ ξ ^ 2 - 4 * m := by
    intro m hm ξ hξ
    have h1 : z_lo0 ^ 2 ≤ ξ ^ 2 := by nlinarith
    have h2 : z_lo0 ^ 2 = 9 * z_lo ^ 2 / 16 := by dsimp only [z_lo0]; ring
    nlinarith [hm.2, h4m]
  set c_out : ℝ := z_lo / 8
  have hc_out_pos : 0 < c_out := by positivity
  have hint_lb : ∀ m ∈ Icc (-m_hi) m_hi, ∀ ξ, z_lo0 ≤ ξ →
      c_out ≤ (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m) := by
    intro m hm ξ hξ
    have h1 : Real.sqrt (z_lo ^ 2 / 16) ≤ Real.sqrt (ξ ^ 2 - 4 * m) := Real.sqrt_le_sqrt (harg_lb m hm ξ hξ)
    have h2 : Real.sqrt (z_lo ^ 2 / 16) = z_lo / 4 := by
      rw [show z_lo ^ 2 / 16 = (z_lo / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    dsimp only [c_out]; linarith
  set z_hi : ℝ := z_lo + A_hi / c_out + 1
  have hz_lt : z_lo0 < z_hi := by dsimp only [z_hi]; linarith [div_pos hA_hi hc_out_pos]
  have hz_lo_hi : z_lo < z_hi := by dsimp only [z_hi]; linarith [div_pos hA_hi hc_out_pos]
  -- `modelOutAct z_lo` is `JointC (Icc (-m_hi) m_hi) z_lo0 z_hi 3`
  have harg_J : JointC (Icc (-m_hi) m_hi) z_lo0 z_hi 3 (fun m ξ => ξ ^ 2 - 4 * m) := by
    have hξ2 : JointC (Icc (-m_hi) m_hi) z_lo0 z_hi 3 (fun _ ξ => ξ ^ 2) := by
      simpa only [sq] using (JointC.id hz_lt 3).mul hz_lt (JointC.id hz_lt 3)
    have h4mc : JointC (Icc (-m_hi) m_hi) z_lo0 z_hi 3 (fun m _ => 4 * m) :=
      JointC.const hz_lt 3 (continuousOn_const.mul continuousOn_id)
    exact hξ2.sub hz_lt h4mc
  set w_lo := z_lo ^ 2 / 16
  set w_hi := z_hi ^ 2 + 4 * m_hi + 1
  have hw_lo_pos : 0 < w_lo := by positivity
  have hw_lt : w_lo < w_hi := by dsimp only [w_lo, w_hi]; nlinarith
  have hintegrand_J : JointC (Icc (-m_hi) m_hi) z_lo0 z_hi 3
      (fun m ξ => (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m)) := by
    have hsq := JointC.comp_fixed hz_lt hw_lt (contDiffOn_sqrt_pos hw_lo_pos 3) harg_J
      (fun m hm ξ hξ => ⟨harg_lb m hm ξ hξ.1, by dsimp only [w_hi]; nlinarith [hm.1, hξ.1, hξ.2]⟩)
    exact (JointC.const hz_lt 3 (continuousOn_const (c := (1 / 2 : ℝ)))).mul hz_lt hsq
  have hF_d : ∀ m ∈ Icc (-m_hi) m_hi, ∀ z ∈ Icc z_lo0 z_hi,
      HasDerivWithinAt (modelOutAct z_lo m) ((1 / 2 : ℝ) * Real.sqrt (z ^ 2 - 4 * m)) (Icc z_lo0 z_hi) z :=
    fun m hm z hz => hasDerivWithinAt_integral_right_Icc ⟨hz_lo0_lt.le, hz_lo_hi.le⟩
      (hintegrand_J.1 m hm).continuousOn hz
  have hF_deriv_eq : ∀ m ∈ Icc (-m_hi) m_hi, ∀ z ∈ Icc z_lo0 z_hi,
      derivWithin (modelOutAct z_lo m) (Icc z_lo0 z_hi) z = (1 / 2 : ℝ) * Real.sqrt (z ^ 2 - 4 * m) :=
    fun m hm z hz => (hF_d m hm z hz).derivWithin (uniqueDiffOn_Icc hz_lt z hz)
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ => modelOutAct z_lo p.1 p.2) (Icc (-m_hi) m_hi ×ˢ Icc z_lo0 z_hi) := by
    -- Rewrite `∫ ξ in z_lo..z, g m ξ = (z - z_lo) * ∫ s in 0..1, g m (z_lo + s * (z - z_lo))`
    have hrew : ∀ p ∈ Icc (-m_hi) m_hi ×ˢ Icc z_lo0 z_hi,
        modelOutAct z_lo p.1 p.2 =
          (p.2 - z_lo) * ∫ s in (0 : ℝ)..1, (1 / 2 : ℝ) * Real.sqrt ((z_lo + s * (p.2 - z_lo)) ^ 2 - 4 * p.1) := by
      rintro ⟨m, z⟩ ⟨_, _⟩
      unfold modelOutAct
      by_cases hzz : z = z_lo
      · simp [hzz]
      · have hne : z - z_lo ≠ 0 := sub_ne_zero.mpr hzz
        have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
          (f := fun ξ => (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m)) hne z_lo
        simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub
        have hmul := congrArg ((z - z_lo) * ·) hsub
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
        dsimp only
        rw [← hmul]
        congr 1; refine intervalIntegral.integral_congr (fun s _ => ?_); ring_nf
    refine (ContinuousOn.mul (continuousOn_snd.sub continuousOn_const)
      (continuousOn_integral_unit_param (S := Icc (-m_hi) m_hi ×ˢ Icc z_lo0 z_hi)
        (G := fun p s => (1 / 2 : ℝ) * Real.sqrt ((z_lo + s * (p.2 - z_lo)) ^ 2 - 4 * p.1)) ?_)).congr hrew
    fun_prop
  have hF_J : JointC (Icc (-m_hi) m_hi) z_lo0 z_hi 3 (modelOutAct z_lo) := by
    have hcd3 : ∀ m ∈ Icc (-m_hi) m_hi, ContDiffOn ℝ 3 (modelOutAct z_lo m) (Icc z_lo0 z_hi) := by
      intro m hm
      rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_cast]
      rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hz_lt)]
      refine ⟨fun z hz => (hF_d m hm z hz).differentiableWithinAt, fun h => by norm_num at h, ?_⟩
      exact ((hintegrand_J.1 m hm).of_le (by norm_num)).congr (hF_deriv_eq m hm)
    exact JointC.of_deriv hcd3 hF_cont ((hintegrand_J.of_le (by omega)).congr hF_deriv_eq)
  -- Lower slope `c_out` gives strict monotonicity, surjectivity onto `Icc 0 A_hi`, and continuous inverse
  have hF_diff : ∀ m ∈ Icc (-m_hi) m_hi, ∀ z₁ ∈ Icc z_lo0 z_hi, ∀ z₂ ∈ Icc z_lo0 z_hi, z₁ ≤ z₂ →
      c_out * (z₂ - z₁) ≤ modelOutAct z_lo m z₂ - modelOutAct z_lo m z₁ := by
    intro m hm z₁ hz₁ z₂ hz₂ hle
    rcases hle.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (modelOutAct z_lo m)
      (fun y => (1 / 2 : ℝ) * Real.sqrt (y ^ 2 - 4 * m)) hlt
      ((hF_J.1 m hm).continuousOn.mono (Icc_subset_Icc hz₁.1 hz₂.2))
      (fun y hy => (hF_d m hm y ⟨(lt_of_le_of_lt hz₁.1 hy.1).le, (lt_of_lt_of_le hy.2 hz₂.2).le⟩).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hz₁.1 hy.1) (lt_of_lt_of_le hy.2 hz₂.2)))
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
    have hlb := hint_lb m hm ξ (lt_of_le_of_lt hz₁.1 hξ.1).le
    nlinarith
  have hF_surj : ∀ m ∈ Icc (-m_hi) m_hi, ∀ A ∈ Icc 0 A_hi, ∃ z ∈ Icc z_lo z_hi,
      z ∈ Ioo z_lo0 z_hi ∧ modelOutAct z_lo m z = A := by
    intro m hm A hA
    have h0 : modelOutAct z_lo m z_lo = 0 := by simp [modelOutAct]
    have hhi : A_hi < modelOutAct z_lo m z_hi := by
      have h1 := hF_diff m hm z_lo ⟨hz_lo0_lt.le, hz_lo_hi.le⟩ z_hi (right_mem_Icc.mpr hz_lt.le) hz_lo_hi.le
      rw [h0, sub_zero] at h1
      have h2 : z_hi - z_lo = A_hi / c_out + 1 := by dsimp only [z_hi]; ring
      rw [h2, mul_add, mul_div_cancel₀ _ hc_out_pos.ne', mul_one] at h1
      linarith
    have hA_in : A ∈ Icc (modelOutAct z_lo m z_lo) (modelOutAct z_lo m z_hi) :=
      ⟨by linarith [hA.1, h0], by linarith [hA.2, hhi]⟩
    obtain ⟨z, hz_mem, hFz⟩ := intermediate_value_Icc hz_lo_hi.le
      ((hF_J.1 m hm).continuousOn.mono (Icc_subset_Icc hz_lo0_lt.le le_rfl)) hA_in
    refine ⟨z, hz_mem, ⟨lt_of_lt_of_le hz_lo0_lt hz_mem.1,
      lt_of_le_of_ne hz_mem.2 (fun h => by rw [h] at hFz; linarith [hA.2, hhi])⟩, hFz⟩
  have hF_surj' : ∀ m A, ∃ z : ℝ, (m ∈ Icc (-m_hi) m_hi ∧ A ∈ Icc 0 A_hi) →
      z ∈ Icc z_lo z_hi ∧ z ∈ Ioo z_lo0 z_hi ∧ modelOutAct z_lo m z = A := by
    intro m A
    by_cases h : m ∈ Icc (-m_hi) m_hi ∧ A ∈ Icc 0 A_hi
    · obtain ⟨z, hz1, hz2, hz3⟩ := hF_surj m h.1 A h.2
      exact ⟨z, fun _ => ⟨hz1, hz2, hz3⟩⟩
    · exact ⟨z_lo, fun h' => absurd h' h⟩
  choose inv hinv_sp using hF_surj'
  have hinv_spec : ∀ m ∈ Icc (-m_hi) m_hi, ∀ A ∈ Icc 0 A_hi,
      inv m A ∈ Icc z_lo z_hi ∧ inv m A ∈ Ioo z_lo0 z_hi ∧ modelOutAct z_lo m (inv m A) = A :=
    fun m hm A hA => hinv_sp m A ⟨hm, hA⟩
  have hinv_cont : ContinuousOn (fun p : ℝ × ℝ => inv p.1 p.2) (Icc (-m_hi) m_hi ×ˢ Icc 0 A_hi) := by
    intro ⟨m0, A0⟩ ⟨hm0, hA0⟩
    show Tendsto (fun p : ℝ × ℝ => inv p.1 p.2) (𝓝[Icc (-m_hi) m_hi ×ˢ Icc 0 A_hi] (m0, A0)) (𝓝 (inv m0 A0))
    rw [Metric.tendsto_nhds]
    intro ε hε
    set z0 := inv m0 A0
    have hz0_mem : z0 ∈ Icc z_lo0 z_hi := ⟨(hinv_spec m0 hm0 A0 hA0).2.1.1.le, (hinv_spec m0 hm0 A0 hA0).2.1.2.le⟩
    have hFc : ContinuousWithinAt (fun m => modelOutAct z_lo m z0) (Icc (-m_hi) m_hi) m0 :=
      (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun m hm => ⟨hm, hz0_mem⟩)) m0 hm0
    have hev_m : ∀ᶠ m in 𝓝[Icc (-m_hi) m_hi] m0, |modelOutAct z_lo m z0 - modelOutAct z_lo m0 z0| < c_out * ε / 2 :=
      Metric.tendsto_nhds.mp hFc (c_out * ε / 2) (by positivity)
    have hev_A : ∀ᶠ A in 𝓝[Icc 0 A_hi] A0, |A - A0| < c_out * ε / 2 :=
      Metric.tendsto_nhds.mp continuousWithinAt_id (c_out * ε / 2) (by positivity)
    have hprod : ∀ᶠ p : ℝ × ℝ in 𝓝[Icc (-m_hi) m_hi ×ˢ Icc 0 A_hi] (m0, A0),
        |modelOutAct z_lo p.1 z0 - modelOutAct z_lo m0 z0| < c_out * ε / 2 ∧ |p.2 - A0| < c_out * ε / 2 := by
      rw [nhdsWithin_prod_eq]; exact hev_m.prod_mk hev_A
    filter_upwards [hprod, self_mem_nhdsWithin] with ⟨m, A⟩ ⟨h1, h2⟩ ⟨hm, hA⟩
    have hzm : inv m A ∈ Icc z_lo0 z_hi := ⟨(hinv_spec m hm A hA).2.1.1.le, (hinv_spec m hm A hA).2.1.2.le⟩
    have hdiff : c_out * |inv m A - z0| ≤ |modelOutAct z_lo m (inv m A) - modelOutAct z_lo m z0| := by
      rcases le_total (inv m A) z0 with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        rw [abs_sub_comm]; exact (hF_diff m hm (inv m A) hzm z0 hz0_mem hle).trans (le_abs_self _)
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact (hF_diff m hm z0 hz0_mem (inv m A) hzm hle).trans (le_abs_self _)
    have htri : |modelOutAct z_lo m (inv m A) - modelOutAct z_lo m z0| < c_out * ε := by
      rw [(hinv_spec m hm A hA).2.2]
      have h0 : modelOutAct z_lo m0 z0 = A0 := (hinv_spec m0 hm0 A0 hA0).2.2
      rw [h0] at h1
      have := abs_add_le (A - A0) (A0 - modelOutAct z_lo m z0)
      rw [show A - A0 + (A0 - modelOutAct z_lo m z0) = A - modelOutAct z_lo m z0 by ring,
        abs_sub_comm A0] at this
      linarith
    rw [Real.dist_eq]; nlinarith
  obtain ⟨hinv_J, hinv_d⟩ := JointC.inv1D hz_lt hA_hi (by norm_num : 1 ≤ 3) hF_J
    (fun m hm z hz => by rw [hF_deriv_eq m hm z hz]; exact lt_of_lt_of_le hc_out_pos (hint_lb m hm z hz.1))
    (fun m hm A hA => (hinv_spec m hm A hA).2.1)
    (fun m hm A hA => (hinv_spec m hm A hA).2.2) hinv_cont
  refine ⟨z_hi, inv, hz_lo_hi, hinv_J, fun m hm A hA => ⟨(hinv_spec m hm A hA).1, (hinv_spec m hm A hA).2.2⟩,
    ?_, ?_⟩
  · intro m hm z hz hFz
    have h1 := hinv_spec m hm (modelOutAct z_lo m z) hFz
    have hzm : z ∈ Icc z_lo0 z_hi := ⟨hz_lo0_lt.le.trans hz.1, hz.2⟩
    have hzm2 : inv m (modelOutAct z_lo m z) ∈ Icc z_lo0 z_hi := ⟨h1.2.1.1.le, h1.2.1.2.le⟩
    rcases le_total (inv m (modelOutAct z_lo m z)) z with hle | hle
    · have h := hF_diff m hm _ hzm2 z hzm hle; rw [h1.2.2, sub_self] at h; nlinarith
    · have h := hF_diff m hm z hzm _ hzm2 hle; rw [h1.2.2, sub_self] at h; nlinarith
  · intro m hm A hA
    rw [hinv_d m hm A hA, hF_deriv_eq m hm (inv m A) ⟨(hinv_spec m hm A hA).2.1.1.le, (hinv_spec m hm A hA).2.1.2.le⟩]
    ring

/-! ### Section 3: Gluing three `JointC` pieces on overlapping closed intervals -/

lemma jointC_glue3 {P : Type*} [TopologicalSpace P] {K : Set P} {A a2 b1 a3 b2 B : ℝ}
    (h1 : A < a2) (h2 : a2 < b1) (h3 : b1 < a3) (h4 : a3 < b2) (h5 : b2 < B)
    {n : ℕ} {fL fM fR : P → ℝ → ℝ}
    (hL : JointC K A b1 n fL) (hM : JointC K a2 b2 n fM) (hR : JointC K a3 B n fR)
    (hLM : ∀ μ ∈ K, ∀ x ∈ Icc a2 b1, fL μ x = fM μ x)
    (hMR : ∀ μ ∈ K, ∀ x ∈ Icc a3 b2, fM μ x = fR μ x) :
    let f : P → ℝ → ℝ := fun μ x => if x < a2 then fL μ x else if b2 < x then fR μ x else fM μ x
    JointC K A B n f ∧
    (∀ μ ∈ K, ∀ x ∈ Icc A b1, f μ x = fL μ x) ∧
    (∀ μ ∈ K, ∀ x ∈ Icc a2 b2, f μ x = fM μ x) ∧
    (∀ μ ∈ K, ∀ x ∈ Icc a3 B, f μ x = fR μ x) := by
  intro f
  have hfL : ∀ μ ∈ K, ∀ x ∈ Icc A b1, f μ x = fL μ x := fun μ hμ x hx => by
    dsimp only [f]
    split_ifs with hxa hbx
    · rfl
    · linarith [hx.2]
    · exact (hLM μ hμ x ⟨not_lt.mp hxa, hx.2⟩).symm
  have hfM : ∀ μ ∈ K, ∀ x ∈ Icc a2 b2, f μ x = fM μ x := fun μ _ x hx => by
    dsimp only [f]
    rw [if_neg (not_lt.mpr hx.1), if_neg (not_lt.mpr hx.2)]
  have hfR : ∀ μ ∈ K, ∀ x ∈ Icc a3 B, f μ x = fR μ x := fun μ hμ x hx => by
    dsimp only [f]
    split_ifs with hxa hbx
    · linarith [hx.1]
    · rfl
    · exact hMR μ hμ x ⟨hx.1, not_lt.mp hbx⟩
  have hAB : A < B := by linarith
  have hsubL : Icc A b1 ⊆ Icc A B := Icc_subset_Icc le_rfl (by linarith)
  have hsubM : Icc a2 b2 ⊆ Icc A B := Icc_subset_Icc h1.le h5.le
  have hsubR : Icc a3 B ⊆ Icc A B := Icc_subset_Icc (by linarith) le_rfl
  have hcd : ∀ μ ∈ K, ContDiffOn ℝ (n : WithTop ℕ∞) (f μ) (Icc A B) := by
    intro μ hμ x hx
    by_cases hxb1 : x < b1
    · have hnh : Icc A b1 ∈ 𝓝[Icc A B] x :=
        mem_nhdsWithin.mpr ⟨Iio b1, isOpen_Iio, hxb1, fun y ⟨hy1, hy2⟩ => ⟨hy2.1, hy1.le⟩⟩
      exact ((hL.1 μ hμ x ⟨hx.1, hxb1.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnh (fun y hy => hfL μ hμ y hy)) (hfL μ hμ x ⟨hx.1, hxb1.le⟩)
    · by_cases ha3x : a3 < x
      · have hnh : Icc a3 B ∈ 𝓝[Icc A B] x :=
          mem_nhdsWithin.mpr ⟨Ioi a3, isOpen_Ioi, ha3x, fun y ⟨hy1, hy2⟩ => ⟨hy1.le, hy2.2⟩⟩
        exact ((hR.1 μ hμ x ⟨ha3x.le, hx.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh (fun y hy => hfR μ hμ y hy)) (hfR μ hμ x ⟨ha3x.le, hx.2⟩)
      · have hxM : x ∈ Ioo a2 b2 := ⟨by linarith, by linarith⟩
        have hnh : Icc a2 b2 ∈ 𝓝[Icc A B] x :=
          mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hxM.1 hxM.2)
        exact ((hM.1 μ hμ x ⟨hxM.1.le, hxM.2.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh (fun y hy => hfM μ hμ y hy)) (hfM μ hμ x ⟨hxM.1.le, hxM.2.le⟩)
  -- `iteratedDerivWithin i (f μ) (Icc A B)` agrees with `fL`, `fM`, `fR` on each subinterval
  have hcont : ∀ i ≤ n, ContinuousOn (fun p : P × ℝ => iteratedDerivWithin i (f p.1) (Icc A B) p.2) (K ×ˢ Icc A B) := by
    intro i hi ⟨μ0, x0⟩ ⟨hμ0, hx0⟩
    by_cases hxb1 : x0 < b1
    · have hnh : K ×ˢ Icc A b1 ∈ 𝓝[K ×ˢ Icc A B] (μ0, x0) := by
        rw [nhdsWithin_prod_eq]
        exact Filter.prod_mem_prod self_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Iio b1, isOpen_Iio, hxb1, fun y ⟨hy1, hy2⟩ => ⟨hy2.1, hy1.le⟩⟩)
      have heq : ∀ p ∈ K ×ˢ Icc A b1,
          iteratedDerivWithin i (f p.1) (Icc A B) p.2 = iteratedDerivWithin i (fL p.1) (Icc A b1) p.2 := by
        rintro ⟨μ, x⟩ ⟨hμ, hx⟩
        rw [← iteratedDerivWithin_Icc_subset (by linarith) hAB hsubL ((hcd μ hμ).of_le (by exact_mod_cast hi)) hx]
        exact iteratedDerivWithin_congr (hfL μ hμ) hx
      exact ((hL.2 i hi (μ0, x0) ⟨hμ0, hx0.1, hxb1.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnh heq) (heq (μ0, x0) ⟨hμ0, hx0.1, hxb1.le⟩)
    · by_cases ha3x : a3 < x0
      · have hnh : K ×ˢ Icc a3 B ∈ 𝓝[K ×ˢ Icc A B] (μ0, x0) := by
          rw [nhdsWithin_prod_eq]
          exact Filter.prod_mem_prod self_mem_nhdsWithin
            (mem_nhdsWithin.mpr ⟨Ioi a3, isOpen_Ioi, ha3x, fun y ⟨hy1, hy2⟩ => ⟨hy1.le, hy2.2⟩⟩)
        have heq : ∀ p ∈ K ×ˢ Icc a3 B,
            iteratedDerivWithin i (f p.1) (Icc A B) p.2 = iteratedDerivWithin i (fR p.1) (Icc a3 B) p.2 := by
          rintro ⟨μ, x⟩ ⟨hμ, hx⟩
          rw [← iteratedDerivWithin_Icc_subset (by linarith) hAB hsubR ((hcd μ hμ).of_le (by exact_mod_cast hi)) hx]
          exact iteratedDerivWithin_congr (hfR μ hμ) hx
        exact ((hR.2 i hi (μ0, x0) ⟨hμ0, ha3x.le, hx0.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh heq) (heq (μ0, x0) ⟨hμ0, ha3x.le, hx0.2⟩)
      · have hxM : x0 ∈ Ioo a2 b2 := ⟨by linarith, by linarith⟩
        have hnh : K ×ˢ Icc a2 b2 ∈ 𝓝[K ×ˢ Icc A B] (μ0, x0) := by
          rw [nhdsWithin_prod_eq]
          exact Filter.prod_mem_prod self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hxM.1 hxM.2))
        have heq : ∀ p ∈ K ×ˢ Icc a2 b2,
            iteratedDerivWithin i (f p.1) (Icc A B) p.2 = iteratedDerivWithin i (fM p.1) (Icc a2 b2) p.2 := by
          rintro ⟨μ, x⟩ ⟨hμ, hx⟩
          rw [← iteratedDerivWithin_Icc_subset (by linarith) hAB hsubM ((hcd μ hμ).of_le (by exact_mod_cast hi)) hx]
          exact iteratedDerivWithin_congr (hfM μ hμ) hx
        exact ((hM.2 i hi (μ0, x0) ⟨hμ0, hxM.1.le, hxM.2.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh heq) (heq (μ0, x0) ⟨hμ0, hxM.1.le, hxM.2.le⟩)
  exact ⟨⟨hcd, hcont⟩, hfL, hfM, hfR⟩

/-- Gluing three `C^3` functions with uniform `C^3` bounds and joint `C^0` continuity on
overlapping closed intervals `[A, b1]`, `[a2, b2]`, `[a3, B]`. -/
lemma contDiffOn3_glue3 {P : Type*} [TopologicalSpace P] {K : Set P} {A a2 b1 a3 b2 B M : ℝ}
    (h1 : A < a2) (h2 : a2 < b1) (h3 : b1 < a3) (h4 : a3 < b2) (h5 : b2 < B)
    {fL fM fR : P → ℝ → ℝ}
    (hL_cd : ∀ μ ∈ K, ContDiffOn ℝ 3 (fL μ) (Icc A b1))
    (hM_cd : ∀ μ ∈ K, ContDiffOn ℝ 3 (fM μ) (Icc a2 b2))
    (hR_cd : ∀ μ ∈ K, ContDiffOn ℝ 3 (fR μ) (Icc a3 B))
    (hL_bd : ∀ μ ∈ K, ∀ i ≤ 3, ∀ x ∈ Icc A b1, |iteratedDerivWithin i (fL μ) (Icc A b1) x| ≤ M)
    (hM_bd : ∀ μ ∈ K, ∀ i ≤ 3, ∀ x ∈ Icc a2 b2, |iteratedDerivWithin i (fM μ) (Icc a2 b2) x| ≤ M)
    (hR_bd : ∀ μ ∈ K, ∀ i ≤ 3, ∀ x ∈ Icc a3 B, |iteratedDerivWithin i (fR μ) (Icc a3 B) x| ≤ M)
    (hL_c : ContinuousOn (fun p : P × ℝ => fL p.1 p.2) (K ×ˢ Icc A b1))
    (hM_c : ContinuousOn (fun p : P × ℝ => fM p.1 p.2) (K ×ˢ Icc a2 b2))
    (hR_c : ContinuousOn (fun p : P × ℝ => fR p.1 p.2) (K ×ˢ Icc a3 B))
    (hLM : ∀ μ ∈ K, ∀ x ∈ Icc a2 b1, fL μ x = fM μ x)
    (hMR : ∀ μ ∈ K, ∀ x ∈ Icc a3 b2, fM μ x = fR μ x) :
    let f : P → ℝ → ℝ := fun μ x => if x < a2 then fL μ x else if b2 < x then fR μ x else fM μ x
    (∀ μ ∈ K, ContDiffOn ℝ 3 (f μ) (Icc A B)) ∧
    (∀ μ ∈ K, ∀ i ≤ 3, ∀ x ∈ Icc A B, |iteratedDerivWithin i (f μ) (Icc A B) x| ≤ M) ∧
    ContinuousOn (fun p : P × ℝ => f p.1 p.2) (K ×ˢ Icc A B) ∧
    (∀ μ ∈ K, ∀ x ∈ Icc A b1, f μ x = fL μ x) ∧
    (∀ μ ∈ K, ∀ x ∈ Icc a2 b2, f μ x = fM μ x) ∧
    (∀ μ ∈ K, ∀ x ∈ Icc a3 B, f μ x = fR μ x) := by
  intro f
  have hfL : ∀ μ ∈ K, ∀ x ∈ Icc A b1, f μ x = fL μ x := fun μ hμ x hx => by
    dsimp only [f]; split_ifs with hxa hbx
    · rfl
    · linarith [hx.2]
    · exact (hLM μ hμ x ⟨not_lt.mp hxa, hx.2⟩).symm
  have hfM : ∀ μ ∈ K, ∀ x ∈ Icc a2 b2, f μ x = fM μ x := fun μ _ x hx => by
    dsimp only [f]; rw [if_neg (not_lt.mpr hx.1), if_neg (not_lt.mpr hx.2)]
  have hfR : ∀ μ ∈ K, ∀ x ∈ Icc a3 B, f μ x = fR μ x := fun μ hμ x hx => by
    dsimp only [f]; split_ifs with hxa hbx
    · linarith [hx.1]
    · rfl
    · exact hMR μ hμ x ⟨hx.1, not_lt.mp hbx⟩
  have hAB : A < B := by linarith
  have hsubL : Icc A b1 ⊆ Icc A B := Icc_subset_Icc le_rfl (by linarith)
  have hsubM : Icc a2 b2 ⊆ Icc A B := Icc_subset_Icc h1.le h5.le
  have hsubR : Icc a3 B ⊆ Icc A B := Icc_subset_Icc (by linarith) le_rfl
  have hcd : ∀ μ ∈ K, ContDiffOn ℝ 3 (f μ) (Icc A B) := by
    intro μ hμ x hx
    by_cases hxb1 : x < b1
    · have hnh : Icc A b1 ∈ 𝓝[Icc A B] x :=
        mem_nhdsWithin.mpr ⟨Iio b1, isOpen_Iio, hxb1, fun y ⟨hy1, hy2⟩ => ⟨hy2.1, hy1.le⟩⟩
      exact ((hL_cd μ hμ x ⟨hx.1, hxb1.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnh (fun y hy => hfL μ hμ y hy)) (hfL μ hμ x ⟨hx.1, hxb1.le⟩)
    · by_cases ha3x : a3 < x
      · have hnh : Icc a3 B ∈ 𝓝[Icc A B] x :=
          mem_nhdsWithin.mpr ⟨Ioi a3, isOpen_Ioi, ha3x, fun y ⟨hy1, hy2⟩ => ⟨hy1.le, hy2.2⟩⟩
        exact ((hR_cd μ hμ x ⟨ha3x.le, hx.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh (fun y hy => hfR μ hμ y hy)) (hfR μ hμ x ⟨ha3x.le, hx.2⟩)
      · have hxM : x ∈ Ioo a2 b2 := ⟨by linarith, by linarith⟩
        have hnh : Icc a2 b2 ∈ 𝓝[Icc A B] x :=
          mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hxM.1 hxM.2)
        exact ((hM_cd μ hμ x ⟨hxM.1.le, hxM.2.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh (fun y hy => hfM μ hμ y hy)) (hfM μ hμ x ⟨hxM.1.le, hxM.2.le⟩)
  have hbd : ∀ μ ∈ K, ∀ i ≤ 3, ∀ x ∈ Icc A B, |iteratedDerivWithin i (f μ) (Icc A B) x| ≤ M := by
    intro μ hμ i hi x hx
    by_cases hxb1 : x ≤ b1
    · rw [← iteratedDerivWithin_Icc_subset (by linarith) hAB hsubL ((hcd μ hμ).of_le (by exact_mod_cast hi)) ⟨hx.1, hxb1⟩,
        iteratedDerivWithin_congr (hfL μ hμ) ⟨hx.1, hxb1⟩]
      exact hL_bd μ hμ i hi x ⟨hx.1, hxb1⟩
    · by_cases ha3x : a3 ≤ x
      · rw [← iteratedDerivWithin_Icc_subset (by linarith) hAB hsubR ((hcd μ hμ).of_le (by exact_mod_cast hi)) ⟨ha3x, hx.2⟩,
          iteratedDerivWithin_congr (hfR μ hμ) ⟨ha3x, hx.2⟩]
        exact hR_bd μ hμ i hi x ⟨ha3x, hx.2⟩
      · have hxM : x ∈ Icc a2 b2 := ⟨by linarith, by linarith⟩
        rw [← iteratedDerivWithin_Icc_subset (by linarith) hAB hsubM ((hcd μ hμ).of_le (by exact_mod_cast hi)) hxM,
          iteratedDerivWithin_congr (hfM μ hμ) hxM]
        exact hM_bd μ hμ i hi x hxM
  have hcont : ContinuousOn (fun p : P × ℝ => f p.1 p.2) (K ×ˢ Icc A B) := by
    intro ⟨μ0, x0⟩ ⟨hμ0, hx0⟩
    by_cases hxb1 : x0 < b1
    · have hnh : K ×ˢ Icc A b1 ∈ 𝓝[K ×ˢ Icc A B] (μ0, x0) := by
        rw [nhdsWithin_prod_eq]
        exact Filter.prod_mem_prod self_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Iio b1, isOpen_Iio, hxb1, fun y ⟨hy1, hy2⟩ => ⟨hy2.1, hy1.le⟩⟩)
      exact ((hL_c (μ0, x0) ⟨hμ0, hx0.1, hxb1.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnh (fun p hp => hfL p.1 hp.1 p.2 hp.2))
        (hfL μ0 hμ0 x0 ⟨hx0.1, hxb1.le⟩)
    · by_cases ha3x : a3 < x0
      · have hnh : K ×ˢ Icc a3 B ∈ 𝓝[K ×ˢ Icc A B] (μ0, x0) := by
          rw [nhdsWithin_prod_eq]
          exact Filter.prod_mem_prod self_mem_nhdsWithin
            (mem_nhdsWithin.mpr ⟨Ioi a3, isOpen_Ioi, ha3x, fun y ⟨hy1, hy2⟩ => ⟨hy1.le, hy2.2⟩⟩)
        exact ((hR_c (μ0, x0) ⟨hμ0, ha3x.le, hx0.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh (fun p hp => hfR p.1 hp.1 p.2 hp.2))
          (hfR μ0 hμ0 x0 ⟨ha3x.le, hx0.2⟩)
      · have hxM : x0 ∈ Ioo a2 b2 := ⟨by linarith, by linarith⟩
        have hnh : K ×ˢ Icc a2 b2 ∈ 𝓝[K ×ˢ Icc A B] (μ0, x0) := by
          rw [nhdsWithin_prod_eq]
          exact Filter.prod_mem_prod self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hxM.1 hxM.2))
        exact ((hM_c (μ0, x0) ⟨hμ0, hxM.1.le, hxM.2.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh (fun p hp => hfM p.1 hp.1 p.2 hp.2))
          (hfM μ0 hμ0 x0 ⟨hxM.1.le, hxM.2.le⟩)
  exact ⟨hcd, hbd, hcont, hfL, hfM, hfR⟩

/-- Faà di Bruno `C^3` derivative bounds for a composition `f ∘ g` on `[a, b]`. -/
lemma contDiffOn3_comp_bounds {a b c d Mf Mg : ℝ} (hab : a < b) (hcd : c < d)
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc c d)) (hg : ContDiffOn ℝ 3 g (Icc a b))
    (hmaps : ∀ x ∈ Icc a b, g x ∈ Icc c d)
    (hf_bd : ∀ j ≤ 3, ∀ y ∈ Icc c d, |iteratedDerivWithin j f (Icc c d) y| ≤ Mf)
    (hg_bd : ∀ j ≤ 3, ∀ x ∈ Icc a b, |iteratedDerivWithin j g (Icc a b) x| ≤ Mg) :
    ∀ i ≤ 3, ∀ x ∈ Icc a b,
      |iteratedDerivWithin i (f ∘ g) (Icc a b) x| ≤
        Mf * (1 + Mg + Mg ^ 2 + Mg ^ 3 + 3 * Mg ^ 2 + Mg) := by
  have hud_ab := uniqueDiffOn_Icc hab
  have hud_cd := uniqueDiffOn_Icc hcd
  set f1 := derivWithin f (Icc c d)
  set f2 := derivWithin f1 (Icc c d)
  set f3 := derivWithin f2 (Icc c d)
  set g1 := derivWithin g (Icc a b)
  set g2 := derivWithin g1 (Icc a b)
  set g3 := derivWithin g2 (Icc a b)
  have hf1_cd : ContDiffOn ℝ 2 f1 (Icc c d) := hf.derivWithin hud_cd (by norm_num)
  have hf2_cd : ContDiffOn ℝ 1 f2 (Icc c d) := hf1_cd.derivWithin hud_cd (by norm_num)
  have hg1_cd : ContDiffOn ℝ 2 g1 (Icc a b) := hg.derivWithin hud_ab (by norm_num)
  have hg2_cd : ContDiffOn ℝ 1 g2 (Icc a b) := hg1_cd.derivWithin hud_ab (by norm_num)
  have hf_eq1 : ∀ y ∈ Icc c d, f1 y = iteratedDerivWithin 1 f (Icc c d) y := fun y _ => by
    rw [iteratedDerivWithin_one]
  have hf_eq2 : ∀ y ∈ Icc c d, f2 y = iteratedDerivWithin 2 f (Icc c d) y := fun y _ => by
    dsimp only [f2, f1]; rw [congrFun (iteratedDerivWithin_succ' (n := 1)) y, iteratedDerivWithin_one]
  have hf_eq3 : ∀ y ∈ Icc c d, f3 y = iteratedDerivWithin 3 f (Icc c d) y := fun y _ => by
    dsimp only [f3, f2, f1]
    rw [congrFun (iteratedDerivWithin_succ' (n := 2)) y, congrFun (iteratedDerivWithin_succ' (n := 1)) y,
      iteratedDerivWithin_one]
  have hg_eq1 : ∀ x ∈ Icc a b, g1 x = iteratedDerivWithin 1 g (Icc a b) x := fun x _ => by
    rw [iteratedDerivWithin_one]
  have hg_eq2 : ∀ x ∈ Icc a b, g2 x = iteratedDerivWithin 2 g (Icc a b) x := fun x _ => by
    dsimp only [g2, g1]; rw [congrFun (iteratedDerivWithin_succ' (n := 1)) x, iteratedDerivWithin_one]
  have hg_eq3 : ∀ x ∈ Icc a b, g3 x = iteratedDerivWithin 3 g (Icc a b) x := fun x _ => by
    dsimp only [g3, g2, g1]
    rw [congrFun (iteratedDerivWithin_succ' (n := 2)) x, congrFun (iteratedDerivWithin_succ' (n := 1)) x,
      iteratedDerivWithin_one]
  -- Explicit 1st, 2nd, 3rd derivatives of `f ∘ g`
  have hd1 : ∀ x ∈ Icc a b, derivWithin (f ∘ g) (Icc a b) x = f1 (g x) * g1 x := fun x hx => by
    have hfd := ((hf.of_le (by norm_num)).differentiableOn one_ne_zero (g x) (hmaps x hx)).hasDerivWithinAt
    have hgd := ((hg.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    exact (hfd.comp x hgd hmaps).derivWithin (hud_ab x hx)
  have hd2 : ∀ x ∈ Icc a b,
      iteratedDerivWithin 2 (f ∘ g) (Icc a b) x = f2 (g x) * g1 x ^ 2 + f1 (g x) * g2 x := by
    intro x hx
    rw [congrFun (iteratedDerivWithin_succ' (n := 1)) x, iteratedDerivWithin_one,
      derivWithin_congr hd1 (hd1 x hx)]
    have hf1d := ((hf1_cd.of_le (by norm_num)).differentiableOn one_ne_zero (g x) (hmaps x hx)).hasDerivWithinAt
    have hgd := ((hg.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hg1d := ((hg1_cd.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun y => f1 (g y)) (f2 (g x) * g1 x) (Icc a b) x := by
      simpa only [Function.comp_def] using hf1d.comp x hgd hmaps
    have hmul : HasDerivWithinAt (fun y => f1 (g y) * g1 y)
        (f2 (g x) * g1 x * g1 x + f1 (g x) * g2 x) (Icc a b) x := hcomp.mul hg1d
    rw [hmul.derivWithin (hud_ab x hx)]; ring
  have hd3 : ∀ x ∈ Icc a b,
      iteratedDerivWithin 3 (f ∘ g) (Icc a b) x =
        f3 (g x) * g1 x ^ 3 + 3 * f2 (g x) * g1 x * g2 x + f1 (g x) * g3 x := by
    intro x hx
    rw [congrFun (iteratedDerivWithin_succ (n := 2)) x, derivWithin_congr hd2 (hd2 x hx)]
    have hf2d := (hf2_cd.differentiableOn one_ne_zero (g x) (hmaps x hx)).hasDerivWithinAt
    have hf1d := ((hf1_cd.of_le (by norm_num)).differentiableOn one_ne_zero (g x) (hmaps x hx)).hasDerivWithinAt
    have hgd := ((hg.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hg1d := ((hg1_cd.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hg2d := (hg2_cd.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hc2 : HasDerivWithinAt (fun y => f2 (g y)) (f3 (g x) * g1 x) (Icc a b) x := by
      simpa only [Function.comp_def] using hf2d.comp x hgd hmaps
    have hc1 : HasDerivWithinAt (fun y => f1 (g y)) (f2 (g x) * g1 x) (Icc a b) x := by
      simpa only [Function.comp_def] using hf1d.comp x hgd hmaps
    have htot : HasDerivWithinAt (fun y => f2 (g y) * g1 y ^ 2 + f1 (g y) * g2 y)
        (f3 (g x) * g1 x * g1 x ^ 2 + f2 (g x) * (2 * g1 x ^ (2 - 1) * g2 x) +
          (f2 (g x) * g1 x * g2 x + f1 (g x) * g3 x)) (Icc a b) x :=
      (hc2.mul (hg1d.pow 2)).add (hc1.mul hg2d)
    rw [htot.derivWithin (hud_ab x hx)]; ring
  intro i hi x hx
  have hf0 : |f (g x)| ≤ Mf := by simpa only [iteratedDerivWithin_zero] using hf_bd 0 (by omega) (g x) (hmaps x hx)
  have hf1b : |f1 (g x)| ≤ Mf := by rw [hf_eq1 _ (hmaps x hx)]; exact hf_bd 1 (by omega) _ (hmaps x hx)
  have hf2b : |f2 (g x)| ≤ Mf := by rw [hf_eq2 _ (hmaps x hx)]; exact hf_bd 2 (by omega) _ (hmaps x hx)
  have hf3b : |f3 (g x)| ≤ Mf := by rw [hf_eq3 _ (hmaps x hx)]; exact hf_bd 3 (by omega) _ (hmaps x hx)
  have hg1b : |g1 x| ≤ Mg := by rw [hg_eq1 x hx]; exact hg_bd 1 (by omega) x hx
  have hg2b : |g2 x| ≤ Mg := by rw [hg_eq2 x hx]; exact hg_bd 2 (by omega) x hx
  have hg3b : |g3 x| ≤ Mg := by rw [hg_eq3 x hx]; exact hg_bd 3 (by omega) x hx
  have hB : 0 ≤ Mg ^ 2 ∧ 0 ≤ Mg ^ 3 := ⟨sq_nonneg Mg, pow_nonneg hMg 3⟩
  interval_cases i
  · rw [iteratedDerivWithin_zero]; dsimp only [Function.comp_def]; nlinarith
  · rw [iteratedDerivWithin_one, hd1 x hx, abs_mul]
    have h1 : |f1 (g x)| * |g1 x| ≤ Mf * Mg := mul_le_mul hf1b hg1b (abs_nonneg _) hMf
    nlinarith
  · rw [hd2 x hx]
    have h1 : |f2 (g x) * g1 x ^ 2| ≤ Mf * Mg ^ 2 := by
      rw [abs_mul, abs_pow]; exact mul_le_mul hf2b (pow_le_pow_left₀ (abs_nonneg _) hg1b 2) (by positivity) hMf
    have h2 : |f1 (g x) * g2 x| ≤ Mf * Mg := by
      rw [abs_mul]; exact mul_le_mul hf1b hg2b (abs_nonneg _) hMf
    have htri := abs_add_le (f2 (g x) * g1 x ^ 2) (f1 (g x) * g2 x)
    nlinarith
  · rw [hd3 x hx]
    have h1 : |f3 (g x) * g1 x ^ 3| ≤ Mf * Mg ^ 3 := by
      rw [abs_mul, abs_pow]; exact mul_le_mul hf3b (pow_le_pow_left₀ (abs_nonneg _) hg1b 3) (by positivity) hMf
    have h2 : |3 * f2 (g x) * g1 x * g2 x| ≤ 3 * Mf * Mg ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h2a : |f2 (g x)| * |g1 x| ≤ Mf * Mg := mul_le_mul hf2b hg1b (abs_nonneg _) hMf
      have h2b : |f2 (g x)| * |g1 x| * |g2 x| ≤ (Mf * Mg) * Mg := mul_le_mul h2a hg2b (abs_nonneg _) (by positivity)
      nlinarith
    have h3 : |f1 (g x) * g3 x| ≤ Mf * Mg := by
      rw [abs_mul]; exact mul_le_mul hf1b hg3b (abs_nonneg _) hMf
    have htri1 := abs_add_le (f3 (g x) * g1 x ^ 3 + 3 * f2 (g x) * g1 x * g2 x) (f1 (g x) * g3 x)
    have htri2 := abs_add_le (f3 (g x) * g1 x ^ 3) (3 * f2 (g x) * g1 x * g2 x)
    nlinarith

/-! ### Section 4: `mu0_S0` well-action identity and `zeta_T` inequality -/

/-- Well-action identity `eq:cha-mu0` (`SoftEdgeCore.mu0_S0`) from the Moser pullback identity
and `integral_sqrt_sub_sq`. -/
lemma mu0_S0_of_moser {L uc bandHi X α μ0 r_in R1 : ℝ} {G0 B0 x_of_t ζ_t : ℝ → ℝ}
    (hL : 0 < L) (hα_nn : 0 ≤ α) (hX : X = bandHi - α)
    (huc_in : 0 < uc - r_in ∧ uc + r_in < L)
    (hR1 : 0 < R1) (hαR : α < R1 ^ 2)
    (hG0_cont : ContinuousOn G0 (Icc 0 L)) (hB0_cont : ContinuousOn B0 (Icc 0 L))
    (hG0_pos : ∀ u ∈ Icc 0 L, 0 < G0 u)
    (hμ0_zero : α = 0 → μ0 = 0) (hμ0_pos : 0 < α → 0 < μ0)
    (hxt_cd : ContDiffOn ℝ 1 x_of_t (Icc (-R1) R1))
    (hxt_mem : ∀ τ ∈ Icc (-R1) R1, x_of_t τ ∈ Ioo (-r_in) r_in)
    (hxt'_pos : ∀ τ ∈ Icc (-R1) R1, 0 < derivWithin x_of_t (Icc (-R1) R1) τ)
    (hζ_cd : ContDiffOn ℝ 1 ζ_t (Icc (-R1) R1))
    (hζ_turn : 0 < α → ζ_t (Real.sqrt α) = 2 * Real.sqrt μ0 ∧ ζ_t (-Real.sqrt α) = -2 * Real.sqrt μ0)
    (hζ_well : ∀ τ ∈ Icc (-Real.sqrt α) (Real.sqrt α), ζ_t τ ^ 2 ≤ 4 * μ0)
    (hmoser : ∀ τ ∈ Icc (-Real.sqrt α) (Real.sqrt α),
      (1 / 2 : ℝ) * Real.sqrt (4 * μ0 - ζ_t τ ^ 2) * derivWithin ζ_t (Icc (-R1) R1) τ =
        Real.arccos ((X - B0 (uc + x_of_t τ)) / (2 * Real.sqrt (E0 L G0 (uc + x_of_t τ)))) *
          derivWithin x_of_t (Icc (-R1) R1) τ)
    (hout : ∀ u ∈ Ioo 0 L,
      (u < uc + x_of_t (-Real.sqrt α) ∨ uc + x_of_t (Real.sqrt α) < u) →
        2 * Real.sqrt (E0 L G0 u) ≤ X - B0 u) :
    Real.pi * μ0 = ∫ u in (0 : ℝ)..L, Real.arccos ((X - B0 u) / (2 * Real.sqrt (E0 L G0 u))) := by
  set φ : ℝ → ℝ := fun u => Real.arccos ((X - B0 u) / (2 * Real.sqrt (E0 L G0 u)))
  have hE0_pos : ∀ u ∈ Ioo 0 L, 0 < E0 L G0 u := fun u hu => by
    dsimp only [E0]
    have hG := hG0_pos u ⟨hu.1.le, hu.2.le⟩
    have h1 : 0 < L - u := by linarith [hu.2]
    exact mul_pos (mul_pos hu.1 h1) hG
  have hφ_zero_out : ∀ u ∈ Ioo 0 L,
      (u < uc + x_of_t (-Real.sqrt α) ∨ uc + x_of_t (Real.sqrt α) < u) → φ u = 0 := by
    intro u hu hor
    have hE := hE0_pos u hu
    have hge1 : 1 ≤ (X - B0 u) / (2 * Real.sqrt (E0 L G0 u)) := by
      rw [one_le_div (by positivity)]; exact hout u hu hor
    exact Real.arccos_eq_zero.mpr hge1
  rcases hα_nn.eq_or_lt with rfl | hα_pos
  · rw [hμ0_zero rfl, mul_zero]
    symm
    rw [intervalIntegral.integral_of_le hL.le]
    have hneL : ∀ᵐ u ∂(volume.restrict (Ioc 0 L)), u ≠ L := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton L)] with u hu _; exact hu
    have hne0 : ∀ᵐ u ∂(volume.restrict (Ioc 0 L)), u ≠ uc + x_of_t 0 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (uc + x_of_t 0))] with u hu _; exact hu
    have hae : ∀ᵐ u ∂(volume.restrict (Ioc 0 L)), φ u = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hneL, hne0] with u hu h1 h2
      have h0 : Real.sqrt 0 = 0 := Real.sqrt_zero
      refine hφ_zero_out u ⟨hu.1, lt_of_le_of_ne hu.2 h1⟩ ?_
      rw [h0, neg_zero]
      exact lt_or_gt_of_ne h2
    rw [integral_congr_ae hae, MeasureTheory.integral_zero]
  · -- `0 < α`: split `∫_0^L = ∫_0^{u_-} + ∫_{u_-}^{u_+} + ∫_{u_+}^L`
    have hsqα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
    have hsqα_lt : Real.sqrt α < R1 := by
      rw [Real.sqrt_lt' hR1]; exact hαR
    set uL := uc + x_of_t (-Real.sqrt α)
    set uR := uc + x_of_t (Real.sqrt α)
    have hxt_strict : StrictMonoOn x_of_t (Icc (-R1) R1) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hxt_cd.continuousOn (fun τ hτ => by
        rw [interior_Icc] at hτ
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2)]
        exact hxt'_pos τ ⟨hτ.1.le, hτ.2.le⟩)
    have huL_lt_uR : uL < uR := by
      have h := hxt_strict ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : -Real.sqrt α < Real.sqrt α)
      dsimp only [uL, uR]; linarith
    have huL_in : 0 < uL := by
      have hm := hxt_mem (-Real.sqrt α) ⟨by linarith, by linarith⟩; dsimp only [uL]; linarith [hm.1, huc_in.1]
    have huR_in : uR < L := by
      have hm := hxt_mem (Real.sqrt α) ⟨by linarith, by linarith⟩; dsimp only [uR]; linarith [hm.2, huc_in.2]
    -- `φ = 0` on `Ioo 0 uL` and `Ioo uR L`
    have hint_L : ∫ u in (0 : ℝ)..uL, φ u = 0 := by
      rw [intervalIntegral.integral_of_le huL_in.le]
      have hae : ∀ᵐ u ∂(volume.restrict (Ioc 0 uL)), φ u = 0 := by
        have hne : ∀ᵐ u ∂(volume.restrict (Ioc 0 uL)), u ≠ uL := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton uL)] with u hu _; exact hu
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with u hu hune
        exact hφ_zero_out u ⟨hu.1, lt_of_le_of_lt hu.2 (huL_lt_uR.trans huR_in)⟩ (Or.inl (lt_of_le_of_ne hu.2 hune))
      rw [integral_congr_ae hae, MeasureTheory.integral_zero]
    have hint_R : ∫ u in uR..L, φ u = 0 := by
      rw [intervalIntegral.integral_of_le huR_in.le]
      have hae : ∀ᵐ u ∂(volume.restrict (Ioc uR L)), φ u = 0 := by
        have hne : ∀ᵐ u ∂(volume.restrict (Ioc uR L)), u ≠ L := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton L)] with u hu _; exact hu
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with u hu hune
        exact hφ_zero_out u ⟨huL_in.trans (huL_lt_uR.trans hu.1), lt_of_le_of_ne hu.2 hune⟩ (Or.inr hu.1)
      rw [integral_congr_ae hae, MeasureTheory.integral_zero]
    have hφ_cont_mid : ContinuousOn φ (Icc uL uR) := by
      have hE_cont : ContinuousOn (fun u => E0 L G0 u) (Icc uL uR) :=
        ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul
          (hG0_cont.mono (Icc_subset_Icc huL_in.le huR_in.le)))
      have hE_ne : ∀ u ∈ Icc uL uR, 2 * Real.sqrt (E0 L G0 u) ≠ 0 := fun u hu => by
        have h1 : 0 < E0 L G0 u := hE0_pos u ⟨lt_of_lt_of_le huL_in hu.1, lt_of_le_of_lt hu.2 huR_in⟩
        positivity
      exact Real.continuous_arccos.comp_continuousOn
        (((continuousOn_const.sub (hB0_cont.mono (Icc_subset_Icc huL_in.le huR_in.le))).div
          (continuousOn_const.mul hE_cont.sqrt) hE_ne))
    have hint_0L_L : IntervalIntegrable φ volume 0 uL := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      rw [uIoc_of_le huL_in.le]
      show ∀ᵐ u ∂(volume.restrict (Ioc 0 uL)), (0 : ℝ) = φ u
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton uL)] with u hune hu
      exact (hφ_zero_out u ⟨hu.1, lt_of_le_of_lt hu.2 (huL_lt_uR.trans huR_in)⟩
        (Or.inl (lt_of_le_of_ne hu.2 hune))).symm
    have hint_mid : IntervalIntegrable φ volume uL uR :=
      (hφ_cont_mid.mono (by rw [uIcc_of_le huL_lt_uR.le])).intervalIntegrable
    have hint_uR_L : IntervalIntegrable φ volume uR L := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      rw [uIoc_of_le huR_in.le]
      show ∀ᵐ u ∂(volume.restrict (Ioc uR L)), (0 : ℝ) = φ u
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton L)] with u hune hu
      exact (hφ_zero_out u ⟨huL_in.trans (huL_lt_uR.trans hu.1), lt_of_le_of_ne hu.2 hune⟩ (Or.inr hu.1)).symm
    have hsplit : ∫ u in (0 : ℝ)..L, φ u = ∫ u in uL..uR, φ u := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals hint_0L_L hint_mid
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_0L_L.trans hint_mid) hint_uR_L
      rw [hint_L, zero_add] at h1
      rw [← h1, hint_R, add_zero] at h2
      exact h2.symm
    rw [hsplit]
    -- Change of variables `u = uc + x_of_t τ` on `[-√α, √α]`
    have hsub_t : Icc (-Real.sqrt α) (Real.sqrt α) ⊆ Icc (-R1) R1 :=
      Icc_subset_Icc (by linarith) hsqα_lt.le
    have hcov1 := intervalIntegral.integral_comp_mul_deriv' (a := -Real.sqrt α) (b := Real.sqrt α)
      (f := fun τ => uc + x_of_t τ) (f' := fun τ => derivWithin x_of_t (Icc (-R1) R1) τ) (g := φ)
      (fun τ hτ => by
        rw [uIcc_of_le (by linarith)] at hτ
        have hnh : Icc (-R1) R1 ∈ 𝓝 τ := Icc_mem_nhds (by linarith [hτ.1]) (by linarith [hτ.2])
        have hd := ((hxt_cd.differentiableOn one_ne_zero τ (hsub_t hτ)).hasDerivWithinAt.hasDerivAt hnh).const_add uc
        exact hd)
      ((hxt_cd.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith)) le_rfl).mono
        (by rw [uIcc_of_le (by linarith)]; exact hsub_t))
      (hφ_cont_mid.mono (by
        rintro _ ⟨τ, hτ, rfl⟩
        rw [uIcc_of_le (by linarith)] at hτ
        exact ⟨by dsimp only [uL]; linarith [hxt_strict.monotoneOn (hsub_t ⟨le_rfl, by linarith⟩) (hsub_t hτ) hτ.1],
               by dsimp only [uR]; linarith [hxt_strict.monotoneOn (hsub_t hτ) (hsub_t ⟨by linarith, le_rfl⟩) hτ.2]⟩))
    -- Change of variables `z = ζ_t τ` on `[-√α, √α]`
    have hcov2 := intervalIntegral.integral_comp_mul_deriv' (a := -Real.sqrt α) (b := Real.sqrt α)
      (f := ζ_t) (f' := fun τ => derivWithin ζ_t (Icc (-R1) R1) τ)
      (g := fun z => (1 / 2 : ℝ) * Real.sqrt (4 * μ0 - z ^ 2))
      (fun τ hτ => by
        rw [uIcc_of_le (by linarith)] at hτ
        have hnh : Icc (-R1) R1 ∈ 𝓝 τ := Icc_mem_nhds (by linarith [hτ.1]) (by linarith [hτ.2])
        exact (hζ_cd.differentiableOn one_ne_zero τ (hsub_t hτ)).hasDerivWithinAt.hasDerivAt hnh)
      ((hζ_cd.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith)) le_rfl).mono
        (by rw [uIcc_of_le (by linarith)]; exact hsub_t))
      (by fun_prop)
    have hmid_eq : ∫ τ in (-Real.sqrt α)..(Real.sqrt α),
        (1 / 2 : ℝ) * Real.sqrt (4 * μ0 - ζ_t τ ^ 2) * derivWithin ζ_t (Icc (-R1) R1) τ =
        ∫ τ in (-Real.sqrt α)..(Real.sqrt α),
          φ (uc + x_of_t τ) * derivWithin x_of_t (Icc (-R1) R1) τ :=
      intervalIntegral.integral_congr (fun τ hτ => by
        rw [uIcc_of_le (by linarith)] at hτ
        exact hmoser τ hτ)
    have hcov1' : ∫ u in uL..uR, φ u =
        ∫ τ in (-Real.sqrt α)..(Real.sqrt α), φ (uc + x_of_t τ) * derivWithin x_of_t (Icc (-R1) R1) τ := by
      rw [← hcov1]
      refine intervalIntegral.integral_congr (fun τ _ => by dsimp only [Function.comp_def])
    have hcov2' : ∫ z in (-2 * Real.sqrt μ0)..(2 * Real.sqrt μ0), (1 / 2 : ℝ) * Real.sqrt (4 * μ0 - z ^ 2) =
        ∫ τ in (-Real.sqrt α)..(Real.sqrt α),
          (1 / 2 : ℝ) * Real.sqrt (4 * μ0 - ζ_t τ ^ 2) * derivWithin ζ_t (Icc (-R1) R1) τ := by
      have ht := hζ_turn hα_pos
      rw [← ht.2, ← ht.1, ← hcov2]
      refine intervalIntegral.integral_congr (fun τ _ => by dsimp only [Function.comp_def])
    rw [hcov1', ← hmid_eq, ← hcov2']
    have hsq_id := integral_sqrt_sub_sq (u := μ0) (t := -1) (hμ0_pos hα_pos) le_rfl (by norm_num)
    simp only [mul_neg_one, Real.arccos_neg_one, neg_one_sq, sub_self, Real.sqrt_zero,
      mul_zero, sub_zero] at hsq_id
    rw [show Real.pi * μ0 = μ0 * Real.pi by ring, ← hsq_id]
    rw [show (-2 * Real.sqrt μ0 : ℝ) = -(2 * Real.sqrt μ0) by ring]
    refine intervalIntegral.integral_congr (fun z _ => ?_)
    have : (1 / 2 : ℝ) * Real.sqrt (4 * μ0 - z ^ 2) = Real.sqrt (μ0 - z ^ 2 / 4) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    exact this.symm

/-- Elementary hyperbolic bound: `sinh θ ≤ cosh M * θ` for `0 ≤ θ ≤ M`. -/
lemma sinh_le_cosh_mul {θ M : ℝ} (hθ : 0 ≤ θ) (hM : θ ≤ M) :
    Real.sinh θ ≤ Real.cosh M * θ := by
  rcases hθ.eq_or_lt with rfl | hpos
  · simp
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hpos
    Real.continuous_sinh.continuousOn (fun x _ => Real.hasDerivAt_sinh x)
  rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hmv
  have hle : Real.cosh ξ ≤ Real.cosh M := by
    have h1 : |ξ| ≤ |M| := by rw [abs_of_pos hξ.1, abs_of_pos (hpos.trans_le hM)]; exact hξ.2.le.trans hM
    exact Real.cosh_le_cosh.mpr h1
  nlinarith

/-- `SoftEdgeCore.zeta_T`: from `(1/2) √(ζ^2 - 4 μ₀) * ∂_x ζ = arccoshR Υ`, `0 < ∂_x ζ ≤ dp`,
`E0 ≤ e_hi`, `1 ≤ Υ ≤ Υ_max`, we get `cT * (-T) ≤ ζ^2 / 4 - μ₀`. -/
lemma zeta_T_of_disp {E0val B0val X ζval μ0val dζ e_hi Υ_max dp : ℝ}
    (hE_pos : 0 < E0val) (hE_le : E0val ≤ e_hi) (hΥ_le : (X - B0val) / (2 * Real.sqrt E0val) ≤ Υ_max)
    (hΥ_max : 1 ≤ Υ_max) (_hdζ_nn : 0 ≤ dζ) (hdζ_le : dζ ≤ dp) (hdp : 0 < dp)
    (hT : 4 * E0val - (X - B0val) ^ 2 ≤ 0) (hXB : 0 ≤ X - B0val)
    (hζ_ge : 4 * μ0val ≤ ζval ^ 2)
    (hdisp : (1 / 2 : ℝ) * Real.sqrt (ζval ^ 2 - 4 * μ0val) * dζ =
      arccoshR ((X - B0val) / (2 * Real.sqrt E0val))) :
    (4 * e_hi * Υ_max ^ 2 * dp ^ 2 + 1)⁻¹ * (-(4 * E0val - (X - B0val) ^ 2)) ≤
      ζval ^ 2 / 4 - μ0val := by
  set Υ := (X - B0val) / (2 * Real.sqrt E0val)
  have hsqE : 0 < Real.sqrt E0val := Real.sqrt_pos.mpr hE_pos
  have hΥ1 : 1 ≤ Υ := by
    rw [one_le_div (by positivity)]
    have hsq : (2 * Real.sqrt E0val) ^ 2 = 4 * E0val := by rw [mul_pow, Real.sq_sqrt hE_pos.le]; norm_num
    nlinarith
  set θ := arccoshR Υ
  have hθ_nn : 0 ≤ θ := arccoshR_nonneg hΥ1
  have hcosh : Real.cosh θ = Υ := cosh_arccoshR hΥ1
  have hsinh2 : Real.sinh θ ^ 2 = Υ ^ 2 - 1 := by
    have := Real.cosh_sq_sub_sinh_sq θ; rw [hcosh] at this; linarith
  have hsinh_le : Real.sinh θ ≤ Υ_max * θ := by
    have h1 := sinh_le_cosh_mul hθ_nn le_rfl
    rw [hcosh] at h1
    nlinarith
  have hΥ2_le : Υ ^ 2 - 1 ≤ Υ_max ^ 2 * θ ^ 2 := by
    rw [← hsinh2]
    have hsnn : 0 ≤ Real.sinh θ := Real.sinh_nonneg_iff.mpr hθ_nn
    nlinarith
  have hT_eq : -(4 * E0val - (X - B0val) ^ 2) = 4 * E0val * (Υ ^ 2 - 1) := by
    dsimp only [Υ]; rw [div_pow, mul_pow, Real.sq_sqrt hE_pos.le]; field_simp; ring
  have hθ_le : θ ≤ dp * Real.sqrt (ζval ^ 2 / 4 - μ0val) := by
    rw [← hdisp]
    have h1 : (1 / 2 : ℝ) * Real.sqrt (ζval ^ 2 - 4 * μ0val) = Real.sqrt (ζval ^ 2 / 4 - μ0val) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    rw [h1]
    nlinarith [Real.sqrt_nonneg (ζval ^ 2 / 4 - μ0val)]
  have hθ2_le : θ ^ 2 ≤ dp ^ 2 * (ζval ^ 2 / 4 - μ0val) := by
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ ζval ^ 2 / 4 - μ0val)
    nlinarith [hθ_nn, hθ_le, hsq, Real.sqrt_nonneg (ζval ^ 2 / 4 - μ0val)]
  have he_pos : 0 < e_hi := lt_of_lt_of_le hE_pos hE_le
  have hden_pos : 0 < 4 * e_hi * Υ_max ^ 2 * dp ^ 2 + 1 := by positivity
  rw [inv_mul_le_iff₀ hden_pos, hT_eq]
  have h1 : 4 * E0val * (Υ ^ 2 - 1) ≤ 4 * e_hi * (Υ_max ^ 2 * θ ^ 2) :=
    mul_le_mul (by linarith) hΥ2_le (by nlinarith) (by linarith)
  have h2 : 4 * e_hi * (Υ_max ^ 2 * θ ^ 2) ≤ 4 * e_hi * Υ_max ^ 2 * dp ^ 2 * (ζval ^ 2 / 4 - μ0val) := by
    have : 0 ≤ 4 * e_hi * Υ_max ^ 2 := by positivity
    nlinarith [hθ2_le]
  nlinarith [h1, h2]

end FormalResearch.JacobiEigenvectors.Charts
