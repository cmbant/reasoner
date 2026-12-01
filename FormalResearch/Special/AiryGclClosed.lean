module

public import FormalResearch.Special.AiryCellPotential

/-!
# The closed form of the Airy continuum potential `G_K` (phase-free)

For `a = K + 1/4`, `S = s(a) = W²` (`W = airyW a`), `G_K(u) = ∫_0^a 2 log|u + s(ν)| dν` has the closed form
`airyGcl a u = 2a log(u + S) - (4/3) a + (4/3) u P_u(a)` (`P_u = airyPcl`), obtained from `ν s'(ν) = (2/3) s(ν)` by parts.
`hasDerivAt_airyGcl`: `∂_u G_K = 2 P_u(a)` for every `u > -S`, including `u = 0` (`C¹` across `0`, although `P_u(a)` is not
differentiable there).  `airyGcl_sub_tendsto`: `G_K(U) - 2a log U → 0` as `U → ∞`.  All proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.Special

/-- The closed form of `∫_0^a 2 log |u + s(ν)| dν` on `u > -s(a)`. -/
noncomputable def airyGcl (a u : ℝ) : ℝ :=
  2 * a * Real.log (u + airyCell a) - 4 / 3 * a + 4 / 3 * u * airyPcl u a

lemma airyW_cube {a : ℝ} (ha : 0 ≤ a) : (airyW a) ^ 3 = 3 * π / 2 * a := by
  unfold airyW
  rw [mul_pow, sqrt_airyKap_cube, ← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

lemma airyGcl_deriv_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (airyGcl a) (2 * airyPcl t a) t := by
  have hW := airyW_pos ha
  have hW2 := airyW_sq ha.le
  have hW3 := airyW_cube ha.le
  set W := airyW a with hWd
  have hr : 0 < √t := Real.sqrt_pos.mpr ht
  have hr2 : √t ^ 2 = t := Real.sq_sqrt ht.le
  have hsq : HasDerivAt (fun s : ℝ => √s) (1 / (2 * √t)) t := by
    have := (hasDerivAt_id t).sqrt ht.ne'
    simpa using this
  have hx : HasDerivAt (fun s : ℝ => W / √s) (-(W * (1 / (2 * √t))) / √t ^ 2) t := by
    have := (hasDerivAt_const t W).div hsq hr.ne'
    exact this.congr_deriv (by simp)
  have hat := hx.arctan
  have hlog : HasDerivAt (fun s : ℝ => Real.log (s + W ^ 2)) (1 / (t + W ^ 2)) t := by
    have := ((hasDerivAt_id t).add_const (W ^ 2)).log (by simp; positivity)
    simpa using this
  have hP : HasDerivAt (fun s : ℝ => 2 / π * (W - √s * Real.arctan (W / √s)))
      (2 / π * (0 - (1 / (2 * √t) * Real.arctan (W / √t) +
        √t * (1 / (1 + (W / √t) ^ 2) * (-(W * (1 / (2 * √t))) / √t ^ 2))))) t :=
    (((hasDerivAt_const t W).sub (hsq.mul hat))).const_mul _
  have hG := (((hlog.const_mul (2 * a)).sub_const (4 / 3 * a)).add
    (((hasDerivAt_id t).const_mul (4 / 3)).mul hP))
  have hev : (airyGcl a) =ᶠ[𝓝 t] fun s : ℝ => 2 * a * Real.log (s + W ^ 2) - 4 / 3 * a +
      (4 / 3 * id s) * (2 / π * (W - √s * Real.arctan (W / √s))) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs' : 0 < s := hs
    simp only [airyGcl, airyPcl, hs', ite_true, hW2, id]
    rfl
  refine (hG.congr_of_eventuallyEq hev).congr_deriv ?_
  have hPt : airyPcl t a = 2 / π * (W - √t * Real.arctan (W / √t)) := by
    simp only [airyPcl, ht, ite_true]
    rfl
  rw [hPt]
  generalize Real.arctan (W / √t) = A
  have hπ := Real.pi_pos
  have h1 : (1 + (W / √t) ^ 2) = (t + W ^ 2) / t := by
    rw [div_pow, hr2]; field_simp
  rw [h1]
  have hS : a = 2 * W ^ 3 / (3 * π) := by field_simp; linarith
  rw [hS]
  generalize √t = r at hr hr2 ⊢
  subst hr2
  simp only [id]
  field_simp
  ring

lemma airyGcl_deriv_neg {a t : ℝ} (ha : 0 < a) (ht : t < 0) (hts : 0 < t + airyCell a) :
    HasDerivAt (airyGcl a) (2 * airyPcl t a) t := by
  have hW := airyW_pos ha
  have hW2 := airyW_sq ha.le
  have hW3 := airyW_cube ha.le
  set W := airyW a with hWd
  have hv : 0 < √(-t) := Real.sqrt_pos.mpr (by linarith)
  have hv2 : √(-t) ^ 2 = -t := Real.sq_sqrt (by linarith)
  have hvW : √(-t) < W := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hsq : HasDerivAt (fun s : ℝ => √(-s)) (-1 / (2 * √(-t))) t := by
    have := (hasDerivAt_id t).neg.sqrt (by simpa using (by linarith : -t ≠ 0))
    exact this.congr_deriv (by simp)
  have hQ : HasDerivAt (fun s : ℝ => (W - √(-s)) / (W + √(-s)))
      ((-(-1 / (2 * √(-t))) * (W + √(-t)) - (W - √(-t)) * (-1 / (2 * √(-t)))) / (W + √(-t)) ^ 2) t := by
    have := ((hasDerivAt_const t W).sub hsq).div ((hasDerivAt_const t W).add hsq) (by simp only [Pi.add_apply]; linarith)
    exact this.congr_deriv (by simp)
  have hQpos : 0 < (W - √(-t)) / (W + √(-t)) := div_pos (by linarith) (by linarith)
  have hL := hQ.log hQpos.ne'
  have hlog : HasDerivAt (fun s : ℝ => Real.log (s + W ^ 2)) (1 / (t + W ^ 2)) t := by
    have := ((hasDerivAt_id t).add_const (W ^ 2)).log (by simp; rw [hW2]; exact hts.ne')
    simpa using this
  have hP : HasDerivAt (fun s : ℝ => 2 / π * (W + √(-s) / 2 * Real.log ((W - √(-s)) / (W + √(-s)))))
      (2 / π * (0 + ((-1 / (2 * √(-t))) / 2 * Real.log ((W - √(-t)) / (W + √(-t))) +
        √(-t) / 2 * (((-(-1 / (2 * √(-t))) * (W + √(-t)) - (W - √(-t)) * (-1 / (2 * √(-t)))) /
          (W + √(-t)) ^ 2) / ((W - √(-t)) / (W + √(-t))))))) t :=
    ((hasDerivAt_const t W).add ((hsq.div_const 2).mul hL)).const_mul _
  have hG := (((hlog.const_mul (2 * a)).sub_const (4 / 3 * a)).add
    (((hasDerivAt_id t).const_mul (4 / 3)).mul hP))
  have hev : (airyGcl a) =ᶠ[𝓝 t] fun s : ℝ => 2 * a * Real.log (s + W ^ 2) - 4 / 3 * a +
      (4 / 3 * id s) * (2 / π * (W + √(-s) / 2 * Real.log ((W - √(-s)) / (W + √(-s))))) := by
    have hnb : ∀ᶠ s in 𝓝 t, s < 0 := Iio_mem_nhds ht
    filter_upwards [hnb] with s hs
    have hs' : ¬ 0 < s := not_lt.mpr hs.le
    simp only [airyGcl, airyPcl, hs', hs, ite_true, ite_false, hW2, id, Real.log_abs]
    rfl
  refine (hG.congr_of_eventuallyEq hev).congr_deriv ?_
  have hPt : airyPcl t a = 2 / π * (W + √(-t) / 2 * Real.log ((W - √(-t)) / (W + √(-t)))) := by
    simp only [airyPcl, not_lt.mpr ht.le, ht, ite_true, ite_false, Real.log_abs]
    rfl
  rw [hPt]
  generalize Real.log ((W - √(-t)) / (W + √(-t))) = L
  have hπ := Real.pi_pos
  have hS : a = 2 * W ^ 3 / (3 * π) := by field_simp; linarith
  have ht' : t = -√(-t) ^ 2 := by rw [hv2]; ring
  rw [hS]
  generalize √(-t) = v at hv hv2 hvW ht' ⊢
  subst ht'
  have hWv : W - v ≠ 0 := by linarith
  have hWv' : W + v ≠ 0 := by linarith
  have hWW : -v ^ 2 + W ^ 2 ≠ 0 := by nlinarith
  simp only [id]
  field_simp
  ring

/-- `u ↦ P_u(a)` is continuous at `u = 0`. -/
lemma airyPcl_continuousAt_zero {a : ℝ} (ha : 0 < a) : ContinuousAt (fun u => airyPcl u a) 0 := by
  have hW := airyW_pos ha
  set W := airyW a with hWd
  have hP0 : airyPcl 0 a = 2 / π * W := by simp [airyPcl]; rfl
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · have hc : ContinuousAt (fun u : ℝ => 2 / π * (W + √(-u) / 2 * Real.log ((W - √(-u)) / (W + √(-u))))) 0 := by
      have h1 : ContinuousAt (fun u : ℝ => √(-u)) 0 := (Real.continuous_sqrt.comp continuous_neg).continuousAt
      have h2 : ContinuousAt (fun u : ℝ => Real.log ((W - √(-u)) / (W + √(-u)))) 0 := by
        refine ContinuousAt.log ((continuousAt_const.sub h1).div (continuousAt_const.add h1) ?_) ?_
        · simp; exact hW.ne'
        · simp; exact hW.ne'
      exact (continuousAt_const.add ((h1.div_const 2).mul h2)).const_mul _
    refine (hc.continuousWithinAt (s := Iic 0)).congr (fun u hu => ?_) ?_
    · rcases lt_or_eq_of_le (show u ≤ 0 from hu) with h | h
      · simp only [airyPcl, not_lt.mpr h.le, h, ite_true, ite_false, Real.log_abs]; rfl
      · subst h; simp [airyPcl]; rfl
    · simp [hP0]
  · have hg : Tendsto (fun u : ℝ => √u * Real.arctan (W / √u)) (𝓝[Ici 0] 0) (𝓝 0) := by
      have h2 : Tendsto (fun u : ℝ => 2 * √u) (𝓝[Ici 0] 0) (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).const_mul 2
        simpa using this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu => ?_) h2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg u)]
      have h1 := Real.arctan_lt_pi_div_two (W / √u)
      have h3 := Real.neg_pi_div_two_lt_arctan (W / √u)
      have h4 : |Real.arctan (W / √u)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [Real.pi_le_four]
      nlinarith [Real.sqrt_nonneg u]
    have hE : Tendsto (fun u : ℝ => 2 / π * (W - √u * Real.arctan (W / √u))) (𝓝[Ici 0] 0) (𝓝 (2 / π * (W - 0))) :=
      (tendsto_const_nhds.sub hg).const_mul _
    rw [sub_zero] at hE
    show Tendsto (fun u => airyPcl u a) (𝓝[Ici 0] 0) (𝓝 (airyPcl 0 a))
    rw [hP0]
    refine hE.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rcases lt_or_eq_of_le (show 0 ≤ u from hu) with h | h
    · simp only [airyPcl, h, ite_true]; rfl
    · subst h; simp [airyPcl]; rfl

lemma airyGcl_deriv_ne {a t : ℝ} (ha : 0 < a) (hts : 0 < t + airyCell a) (ht : t ≠ 0) :
    HasDerivAt (airyGcl a) (2 * airyPcl t a) t := by
  rcases lt_or_gt_of_ne ht with h | h
  · exact airyGcl_deriv_neg ha h hts
  · exact airyGcl_deriv_pos ha h

lemma airyGcl_continuousAt {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : 0 < u + airyCell a) :
    ContinuousAt (airyGcl a) u := by
  by_cases h0 : u = 0
  · subst h0
    have hl : ContinuousAt (fun u : ℝ => Real.log (u + airyCell a)) 0 :=
      (continuousAt_id.add continuousAt_const).log (by simpa using hu.ne')
    have hid : ContinuousAt (fun u : ℝ => 4 / 3 * u) 0 := continuousAt_const.mul continuousAt_id
    have h1 : ContinuousAt (fun u : ℝ => 2 * a * Real.log (u + airyCell a) - 4 / 3 * a) 0 :=
      (continuousAt_const.mul hl).sub continuousAt_const
    exact h1.add (hid.mul (airyPcl_continuousAt_zero ha))
  · exact (airyGcl_deriv_ne ha hu h0).continuousAt

/-- `∂_u G_K = 2 P_u(a)` for all `u > -s(a)`, including `u = 0`. -/
theorem hasDerivAt_airyGcl {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : 0 < u + airyCell a) :
    HasDerivAt (airyGcl a) (2 * airyPcl u a) u := by
  by_cases h0 : u = 0
  · subst h0
    have hC := airyCell_pos ha
    have hcont := airyGcl_continuousAt ha (u := 0) (by simpa using hC)
    have hPc := airyPcl_continuousAt_zero ha
    have hder : ∀ y, 0 < y + airyCell a → y ≠ 0 → deriv (airyGcl a) y = 2 * airyPcl y a :=
      fun y hy hy0 => (airyGcl_deriv_ne ha hy hy0).deriv
    have hmem : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < y + airyCell a := by
      have : ContinuousAt (fun y : ℝ => y + airyCell a) 0 := continuousAt_id.add continuousAt_const
      exact this.eventually (lt_mem_nhds (by simpa using hC))
    have hg : Tendsto (fun y => 2 * airyPcl y a) (𝓝 0) (𝓝 (2 * airyPcl 0 a)) := hPc.tendsto.const_mul 2
    have A : HasDerivWithinAt (airyGcl a) (2 * airyPcl 0 a) (Ici 0) 0 := by
      refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0) (fun y hy =>
        (airyGcl_deriv_pos ha hy).differentiableAt.differentiableWithinAt) hcont.continuousWithinAt
        self_mem_nhdsWithin ?_
      refine (hg.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with y hy hy2
      exact (hder y hy2 (ne_of_gt hy)).symm
    have B : HasDerivWithinAt (airyGcl a) (2 * airyPcl 0 a) (Iic 0) 0 := by
      have hs : Ioo (-(airyCell a)) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by linarith)
      refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo (-(airyCell a)) 0) (fun y hy =>
        (airyGcl_deriv_ne ha (by linarith [hy.1]) hy.2.ne).differentiableAt.differentiableWithinAt)
        hcont.continuousWithinAt hs ?_
      refine (hg.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with y hy hy2
      exact (hder y hy2 (ne_of_lt hy)).symm
    simpa using B.union A
  · exact airyGcl_deriv_ne ha hu h0

/-- `P_U(a) ≥ a / (U + s(a))` for `U > 0`. -/
lemma airyPcl_lower {U a : ℝ} (hU : 0 < U) (ha : 0 < a) : a / (U + airyCell a) ≤ airyPcl U a := by
  have hcont : ContinuousOn (airyPcl U) (Icc 0 a) := by
    have : Continuous (airyPcl U) := by
      have hst : 0 < √U := Real.sqrt_pos.mpr hU
      unfold airyPcl
      simp only [hU, ite_true]
      exact (continuous_airyW.sub (continuous_const.mul
        (Real.continuous_arctan.comp (continuous_airyW.div_const _)))).const_mul _
    exact this.continuousOn
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (airyPcl U) (fun ν => 1 / (U + airyCell ν)) ha hcont
    (fun x hx => hasDerivAt_airyPcl hx.1 (by have := airyCell_nonneg hx.1.le; linarith))
  rw [airyPcl_zero, sub_zero, sub_zero] at hξe
  have hc := airyCell_nonneg hξ.1.le
  have hcm := airyCell_mono hξ.1.le hξ.2.le
  have hpos : 0 < U + airyCell ξ := by linarith
  have e : airyPcl U a = a / (U + airyCell ξ) := by
    field_simp at hξe ⊢; linarith
  rw [e]
  exact div_le_div_of_nonneg_left ha.le hpos (by linarith)

/-- Anchor: `G_K(U) - 2a log U → 0` as `U → ∞`. -/
theorem airyGcl_sub_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun U : ℝ => airyGcl a U - 2 * a * Real.log U) atTop (𝓝 0) := by
  set S := airyCell a with hS
  have hS0 : 0 < S := airyCell_pos ha
  have h1 : Tendsto (fun U : ℝ => Real.log (U + S) - Real.log U) atTop (𝓝 0) := by
    have : Tendsto (fun U : ℝ => Real.log (1 + S / U)) atTop (𝓝 (Real.log (1 + 0))) := by
      have h := (tendsto_const_nhds (x := S)).div_atTop tendsto_id
      exact (Real.continuousAt_log (by norm_num)).tendsto.comp (tendsto_const_nhds.add h)
    rw [add_zero, Real.log_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with U hU
    rw [← Real.log_div (by positivity) hU.ne']
    congr 1; field_simp
  have h2 : Tendsto (fun U : ℝ => U * airyPcl U a) atTop (𝓝 a) := by
    have hlow : Tendsto (fun U : ℝ => U * (a / (U + S))) atTop (𝓝 a) := by
      have : Tendsto (fun U : ℝ => a / (1 + S / U)) atTop (𝓝 (a / (1 + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add ((tendsto_const_nhds (x := S)).div_atTop tendsto_id)) (by norm_num)
      rw [add_zero, div_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with U hU
      field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with U hU
      exact mul_le_mul_of_nonneg_left (airyPcl_lower hU ha) hU.le
    · filter_upwards [eventually_gt_atTop 0] with U hU
      have := (airyPcl_pos_bounds hU ha).2
      calc U * airyPcl U a ≤ U * (a / U) := mul_le_mul_of_nonneg_left this hU.le
        _ = a := by field_simp
  have h3 : Tendsto (fun U : ℝ => 2 * a * (Real.log (U + S) - Real.log U) - 4 / 3 * a + 4 / 3 * (U * airyPcl U a))
      atTop (𝓝 (2 * a * 0 - 4 / 3 * a + 4 / 3 * a)) :=
    ((h1.const_mul _).sub_const _).add (h2.const_mul _)
  have e : 2 * a * 0 - 4 / 3 * a + 4 / 3 * a = 0 := by ring
  rw [e] at h3
  refine h3.congr (fun U => ?_)
  simp only [airyGcl, hS]
  ring

/-- `u ↦ P_u(a)` is continuous on `u > -s(a)`. -/
lemma airyPcl_continuousAt {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 < y + airyCell a) :
    ContinuousAt (fun u => airyPcl u a) y := by
  by_cases h0 : y = 0
  · subst h0; exact airyPcl_continuousAt_zero ha
  · have hG := (airyGcl_deriv_ne ha hy h0).continuousAt
    have hl : ContinuousAt (fun u : ℝ => Real.log (u + airyCell a)) y :=
      (continuousAt_id.add continuousAt_const).log hy.ne'
    have h1 : ContinuousAt (fun u : ℝ => 3 / (4 * u) * (airyGcl a u - 2 * a * Real.log (u + airyCell a) + 4 / 3 * a)) y :=
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by simpa using h0)).mul
        ((hG.sub (continuousAt_const.mul hl)).add continuousAt_const)
    refine h1.congr ?_
    filter_upwards [(isOpen_compl_singleton (x := (0 : ℝ))).mem_nhds h0] with u hu
    have hu' : u ≠ 0 := hu
    simp only [airyGcl]
    field_simp
    ring

/-- `G_K` is `C¹` on `u > -s(a)`. -/
theorem contDiffAt_airyGcl {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : 0 < u + airyCell a) :
    ContDiffAt ℝ 1 (airyGcl a) u := by
  have hmem : ∀ᶠ y in 𝓝 u, 0 < y + airyCell a :=
    (continuousAt_id.add continuousAt_const).eventually (lt_mem_nhds hu)
  rw [contDiffAt_one_iff]
  refine ⟨fun y => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * airyPcl y a), _, hmem.and hmem,
    ?_, fun y hy => hasDerivAt_airyGcl ha hy.1⟩
  intro y hy
  have h : ContinuousAt (fun y => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * airyPcl y a)) y := by
    have := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.continuousAt.comp
      (f := fun y => 2 * airyPcl y a) (x := y) (continuousAt_const.mul (airyPcl_continuousAt ha hy.1))
    exact this
  exact h.continuousWithinAt

/-- info: 'FormalResearch.Special.hasDerivAt_airyGcl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_airyGcl

/-- info: 'FormalResearch.Special.airyGcl_sub_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyGcl_sub_tendsto

/-- info: 'FormalResearch.Special.contDiffAt_airyGcl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiffAt_airyGcl

end FormalResearch.Special
