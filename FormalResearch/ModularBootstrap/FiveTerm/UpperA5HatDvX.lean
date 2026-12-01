module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPprim
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatEodd

/-! # A5 step (3.2b): `x`-form facts on the variable-`τ` primitive `P`

* `continuousWithinAt_pprim_curve`: `x ↦ P(V x, T x)` is continuous for continuous `V`, `T` with `0 < T < 1` (Lipschitz in `τ` uniformly in `v`, `E4cAll`).
* `ihalf_bdd`, `dv_bound`: `|I_half(-w, τ)| <= B_I` for all `w`, `τ ∈ (0,1)` (`E4b`, `E4bLobe`), hence `|∂_v P| <= A + A' w^{-1/2} 1_{w>0}`.
* `dv_aesm`: `x ↦ ∂_v P(V x, T x)` is a.e.-strongly measurable on `[lo, hi]` (limit of difference quotients of the continuous `x ↦ P(V x + h, T x)`).
Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDvX

open UpperDesign FormalResearch.Special UpperA5WindowLaplace

theorem continuousWithinAt_pprim_curve (h : E4cAll) {V T : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hV : ContinuousWithinAt V s x) (hT : ContinuousWithinAt T s x) (hT0 : 0 < T x) (hT1 : T x < 1) :
    ContinuousWithinAt (fun y => Pprim (V y) (T y)) s x := by
  obtain ⟨C, hC, h⟩ := h
  have hLip : ∀ w : ℝ, LipschitzOnWith ⟨C, hC.le⟩ (fun t => Pprim w t) (Ioo 0 1) := by
    intro w
    apply (convex_Ioo (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    · intro t ht
      exact (hasDerivAt_pprim w (by linarith only [ht.1])).differentiableAt.differentiableWithinAt.hasDerivWithinAt
    · intro t ht
      change ‖derivWithin (fun t => Pprim w t) (Ioo 0 1) t‖ ≤ C
      rw [derivWithin_of_isOpen isOpen_Ioo ht, Real.norm_eq_abs]
      have hbd := ((h t ht.1 ht.2.le).1 w).2
      exact hbd.trans (mul_le_of_le_one_right hC.le (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith only [le_max_right w 0]) (by norm_num)))
  have hcont : ContinuousAt (fun w => Pprim w (T x)) (V x) := (h (T x) hT0 hT1.le).2.2.1.continuousAt
  have h1 : Tendsto (fun y => Pprim (V y) (T x)) (𝓝[s] x) (𝓝 (Pprim (V x) (T x))) :=
    hcont.tendsto.comp hV
  have hgood : ∀ᶠ y in 𝓝[s] x, T y ∈ Ioo (0 : ℝ) 1 := hT (Ioo_mem_nhds hT0 hT1)
  have h2 : Tendsto (fun y => Pprim (V y) (T y) - Pprim (V y) (T x)) (𝓝[s] x) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y => C * |T y - T x|) ?_ ?_
    · filter_upwards [hgood] with y hy
      have := (hLip (V y)).dist_le_mul (T y) hy (T x) ⟨hT0, hT1⟩
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      have this' : dist (Pprim (V y) (T y)) (Pprim (V y) (T x)) ≤ C * dist (T y) (T x) := this
      rw [Real.dist_eq (T y)] at this'
      exact this'
    · have : Tendsto (fun y => |T y - T x|) (𝓝[s] x) (𝓝 0) := by
        have := (hT.tendsto.sub_const (T x))
        simpa using this.abs
      simpa using this.const_mul C
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr' (Eventually.of_forall fun y => ?_)
  simp only [add_sub_cancel]

theorem ihalf_bdd (h4b : E4b) (h4bL : E4bLobe) :
    ∃ BI : ℝ, 0 ≤ BI ∧ ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ w : ℝ, |Ihalf (-w) τ| ≤ BI := by
  obtain ⟨C1, hC1, h1⟩ := h4b
  obtain ⟨C2, hC2, h2⟩ := h4bL
  set B0 : ℝ := 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * 9 with hB0
  have hB0n : 0 ≤ B0 := by positivity
  refine ⟨B0 + C1 + Real.sqrt π + C2, by positivity, fun τ hτ0 hτ1 w => ?_⟩
  obtain ⟨hA1, hA2, -, -, -, -⟩ := h1 τ hτ0 hτ1
  have hAi : 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * airyAi (-w) ^ 2 ≤ B0 := by
    have := abs_airyAi_le_three (-w)
    have h9 : airyAi (-w) ^ 2 ≤ 9 := by nlinarith only [this, abs_nonneg (airyAi (-w)), sq_abs (airyAi (-w))]
    rw [hB0]
    exact mul_le_mul_of_nonneg_left h9 (by positivity)
  have hAi0 : 0 ≤ 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * airyAi (-w) ^ 2 := by positivity
  have hsq := Real.sqrt_nonneg π
  have hI : Ihalf (-w) τ = 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * airyAi (-w) ^ 2 - DeltaI w τ := by
    unfold DeltaI; ring
  rcases le_or_gt w (-1) with hw | hw
  · have := h2 τ hτ0 hτ1 w hw
    have he : Real.exp (-(|w| ^ (3 / 2 : ℝ) / C2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ |w| ^ (3 / 2 : ℝ) / C2 := by positivity
      linarith only [this]
    have hnn := abs_nonneg (J32 w τ)
    have h5 := mul_le_mul_of_nonneg_left he hC2.le
    linarith only [this, h5, hnn, hB0n, hC1, hsq]
  · rcases le_or_gt w 4 with hw4 | hw4
    · have hd := hA2 w (abs_le.mpr ⟨by linarith only [hw], hw4⟩)
      have : |DeltaI w τ| ≤ C1 := by nlinarith only [hd, hτ1, hC1, abs_nonneg (DeltaI w τ)]
      rw [hI]
      have := abs_le.mp this
      rw [abs_le]
      constructor <;> nlinarith only [this, hAi, hAi0, hB0n, hsq, hC2, hC1]
    · have hw1 : 1 ≤ w := by linarith only [hw4]
      have hd := hA1 w hw1
      have hM : |Mker w τ| ≤ Real.sqrt π := by
        unfold Mker
        have e1 : (0 : ℝ) < 1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * w)) := by
          have : Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * w)) < 1 := by
            have : 0 < 2 ^ (2 / 3 : ℝ) * τ * w := by positivity
            exact Real.exp_lt_one_iff.mpr (by linarith only [this])
          linarith only [this]
        have e2 : 1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * w)) ≤ 1 := by
          have := (Real.exp_pos (-(2 ^ (2 / 3 : ℝ) * τ * w))).le
          linarith only [this]
        have e3 : w ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw1 (by norm_num)
        have e3' : 0 ≤ w ^ (-(1 / 2) : ℝ) := by positivity
        have e4 : (2 : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
        have e4' : 0 ≤ (2 : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
        rw [abs_of_nonneg (by positivity)]
        calc 2 ^ (-(1 / 3) : ℝ) * √π * w ^ (-(1 / 2) : ℝ) * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * w)))
            ≤ 1 * √π * 1 * 1 := by gcongr
          _ = √π := by ring
      have hdd : |DeltaI w τ| ≤ Real.sqrt π + C1 := by
        have h3 : |DeltaI w τ| ≤ |Mker w τ| + |DeltaI w τ - Mker w τ| := by
          have := abs_add_le (Mker w τ) (DeltaI w τ - Mker w τ)
          simpa using this
        have h4 : C1 * τ / w ≤ C1 := by
          rw [div_le_iff₀ (by linarith only [hw1])]
          nlinarith only [hτ1, hC1, hw1, hτ0]
        linarith only [h3, hM, hd, h4]
      rw [hI]
      have := abs_le.mp hdd
      rw [abs_le]
      constructor <;> nlinarith only [this, hAi, hAi0, hB0n, hsq, hC2, hC1]

theorem dv_bound (h4b : E4b) (h4bL : E4bLobe) :
    ∃ AD AD2 : ℝ, 0 ≤ AD ∧ 0 ≤ AD2 ∧ ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ w : ℝ,
      |windowPprimDv w τ| ≤ AD + AD2 * (if 0 < w then w ^ (-(1 / 2) : ℝ) else 0) := by
  obtain ⟨BI, hBI, hB⟩ := ihalf_bdd h4b h4bL
  set β : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) with hβ
  have hβ0 : 0 < β := by positivity
  have hsp : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  refine ⟨β / √π * BI, β / √π * (√π * β ^ (-(1 / 2) : ℝ)), by positivity, by positivity, fun τ hτ0 hτ1 w => ?_⟩
  unfold windowPprimDv
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ β / √π)]
  have hI := hB τ hτ0 hτ1 w
  unfold windowLaplaceMain
  split_ifs with hw
  · have hm : |√π * (β * w) ^ (-(1 / 2) : ℝ) * Real.exp (-(β * τ * w))| ≤ √π * β ^ (-(1 / 2) : ℝ) * w ^ (-(1 / 2) : ℝ) := by
      rw [abs_of_nonneg (by positivity), Real.mul_rpow hβ0.le hw.le, ← mul_assoc]
      have : Real.exp (-(β * τ * w)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ β * τ * w := by positivity
        linarith only [this]
      have h0 : 0 ≤ √π * β ^ (-(1 / 2) : ℝ) * w ^ (-(1 / 2) : ℝ) := by positivity
      nlinarith only [this, h0]
    have : |Ihalf (-w) τ - √π * (β * w) ^ (-(1 / 2) : ℝ) * Real.exp (-(β * τ * w))| ≤
        BI + √π * β ^ (-(1 / 2) : ℝ) * w ^ (-(1 / 2) : ℝ) := by
      have := abs_sub (Ihalf (-w) τ) (√π * (β * w) ^ (-(1 / 2) : ℝ) * Real.exp (-(β * τ * w)))
      linarith only [this, hI, hm]
    calc β / √π * _ ≤ β / √π * (BI + √π * β ^ (-(1 / 2) : ℝ) * w ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  · rw [sub_zero, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left hI (by positivity)

/-- `x ↦ ∂_v P(V x, T x)` is a.e.-strongly measurable on `[lo, hi]` (`V x ≠ 0` off one point `x0`). -/
theorem dv_aesm (h : E4cAll) {lo hi x0 : ℝ} {V T : ℝ → ℝ} (hV : ContinuousOn V (Icc lo hi))
    (hT : ContinuousOn T (Icc lo hi)) (hTr : ∀ x ∈ Icc lo hi, 0 < T x ∧ T x < 1)
    (hv0 : ∀ x ∈ Icc lo hi, x ≠ x0 → V x ≠ 0) :
    AEStronglyMeasurable (fun x => windowPprimDv (V x) (T x)) (volume.restrict (Icc lo hi)) := by
  let f : ℕ → ℝ → ℝ := fun n x => ((n : ℝ) + 1) *
    (Pprim (V x + 1 / ((n : ℝ) + 1)) (T x) - Pprim (V x) (T x))
  have hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict (Icc lo hi)) := by
    intro n
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
    refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
    · intro x hx
      exact continuousWithinAt_pprim_curve h (V := fun y => V y + 1 / ((n : ℝ) + 1)) (hV x hx |>.add_const _) (hT x hx)
        (hTr x hx).1 (hTr x hx).2
    · intro x hx
      exact continuousWithinAt_pprim_curve h (hV x hx) (hT x hx) (hTr x hx).1 (hTr x hx).2
  refine aestronglyMeasurable_of_tendsto_ae atTop hf ?_
  have hne : ∀ᵐ x ∂(volume.restrict (Icc lo hi)), x ≠ x0 := by
    have : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({x0} : Set ℝ) := (Set.countable_singleton x0).ae_notMem _
    exact ae_restrict_of_ae (this.mono fun x hx => by simpa using hx)
  filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with x hx hxI
  obtain ⟨C, hC, hh⟩ := h
  have hd := ((hh (T x) (hTr x hxI).1 (hTr x hxI).2.le).2.2.2 (V x) (hv0 x hxI hx))
  have hd' : HasDerivAt (fun w => Pprim w (T x)) (windowPprimDv (V x) (T x)) (V x) := hd
  have hs := hd'.tendsto_slope_zero
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => ?_⟩
    simp only [mem_compl_iff, mem_singleton_iff]
    positivity
  have := hs.comp ht
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, smul_eq_mul, f, one_div, inv_inv]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDvX.dv_aesm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dv_aesm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDvX.dv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dv_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDvX.ihalf_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ihalf_bdd

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDvX.continuousWithinAt_pprim_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousWithinAt_pprim_curve

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDvX
