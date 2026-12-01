module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Fexact
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Height
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Skeleton
public import FormalResearch.ModularBootstrap.Upper.Ramped.RampedVacuumWeight

/-!
# FIVE-U assembly A4, step (β) closed: `PrefA4 ≥ c_* c` on a window `[lo, hi] ⊂ (ξ_*, ∞)`

For `x > ξ_*`: `τ(x) ≥ 0`, so `Fexact = ‖F_δ(i y(x))‖` (the `Ψ_δ` factor is `exp 0`).  By `fDelta_factor`,
`F_δ(z) (1-(1-δ)z)^{1/2}` is `δ`-independent on the half-disc, hence (continuity, density) on the slit `z = iy`; with
`1 ≤ |1-(1-δ) i y| ≤ 2` this gives `‖F_δ(iy)‖ ≥ ½ ‖F_{1/8}(iy)‖`, and the latter is continuous and positive on `[lo, hi]`.
The remaining factors of `PrefA4` are `δ`-independent and continuous on `[lo, hi]` (`K_s`, `∂_y 𝒦(x, ξ_*)`), or
`1 + O(λ)`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref FormalResearch.ModularBootstrap.FiveTerm.UpperE7
  FormalResearch.ModularBootstrap.FiveTerm.StripOuter

/-- The `δ`-twisted quantity `‖F_δ(z)‖ √‖1-(1-δ)z‖`. -/
noncomputable def phi (δ : ℝ) (z : ℂ) : ℝ :=
  ‖fDelta Gout δ z‖ * Real.sqrt ‖(1 : ℂ) - (((1 - δ : ℝ)) : ℂ) * z‖

lemma norm_cpow_neg_half {w : ℂ} : ‖w ^ (-(1 / 2 : ℂ))‖ = (Real.sqrt ‖w‖)⁻¹ := by
  have : (-(1 / 2 : ℂ)) = (((-(1 / 2) : ℝ)) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_cpow_real, Real.rpow_neg (norm_nonneg _), Real.sqrt_eq_rpow]

lemma one_sub_ne_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 : ℂ) - (((1 - δ : ℝ)) : ℂ) * z ≠ 0 := by
  intro h
  have hn : ‖(((1 - δ : ℝ)) : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt 0 (1 - δ) with h0 | h0
    · rw [abs_of_nonneg h0]; nlinarith only [norm_nonneg z, hz, hδ0]
    · rw [abs_of_neg h0]; nlinarith only [norm_nonneg z, hz, hδ1]
  have : (((1 - δ : ℝ)) : ℂ) * z = 1 := by linear_combination -h
  rw [this] at hn; simp at hn

/-- On the open half-disc `phi δ z` does not depend on `δ ∈ (0,1)`. -/
lemma phi_eq_halfDisc {δ δ0 : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ0 : 0 < δ0) (hδ01 : δ0 < 1) {z : ℂ}
    (hz : z ∈ halfDisc) : phi δ z = phi δ0 z := by
  have key : ∀ e : ℝ, 0 < e → e < 1 → phi e z =
      ‖(1 + z ^ 2) ^ 2 / (R4c z * ((1 - z) ^ (-(1 / 2 : ℂ)) * Gtilde R4c z))‖ := by
    intro e he he1
    unfold phi
    rw [fDelta_factor he he1 hz, mul_div_assoc, norm_mul, norm_cpow_neg_half]
    have hw : (0 : ℝ) < Real.sqrt ‖(1 : ℂ) - (((1 - e : ℝ)) : ℂ) * z‖ :=
      Real.sqrt_pos.2 (norm_pos_iff.2 (one_sub_ne_zero he he1 hz.1))
    field_simp
  rw [key δ hδ hδ1, key δ0 hδ0 hδ01]

lemma halfDisc_sub_diff : halfDisc ⊆ closure halfDisc \ singPts := by
  intro z hz
  refine ⟨subset_closure hz, fun h => ?_⟩
  have h1 := hz.1
  simp only [singPts, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h <;> rw [h] at h1 <;> simp at h1

lemma continuousOn_phi {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ContinuousOn (phi δ) (closure halfDisc \ singPts) := by
  have hcont := (fDelta_hAdm gout_outerDatum_g1Out hδ0 hδ1).cont
  unfold phi
  refine hcont.norm.mul (Real.continuous_sqrt.comp_continuousOn ?_)
  exact (Continuous.continuousOn (by fun_prop))

/-- `phi δ` is `δ`-independent on the closure of the half-disc (away from the singular points). -/
lemma phi_eq_closure {δ δ0 : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ0 : 0 < δ0) (hδ01 : δ0 < 1) {w : ℂ}
    (hw : w ∈ closure halfDisc \ singPts) : phi δ w = phi δ0 w := by
  have : (𝓝[halfDisc] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw.1
  have t1 : Tendsto (phi δ) (𝓝[halfDisc] w) (𝓝 (phi δ w)) :=
    ((continuousOn_phi hδ hδ1 w hw).mono halfDisc_sub_diff).tendsto
  have t2 : Tendsto (phi δ0) (𝓝[halfDisc] w) (𝓝 (phi δ0 w)) :=
    ((continuousOn_phi hδ0 hδ01 w hw).mono halfDisc_sub_diff).tendsto
  have he : phi δ =ᶠ[𝓝[halfDisc] w] phi δ0 :=
    eventually_nhdsWithin_of_forall fun z hz => phi_eq_halfDisc hδ hδ1 hδ0 hδ01 hz
  exact tendsto_nhds_unique_of_eventuallyEq t1 t2 he

/-- On the slit, `‖F_δ(iy)‖ ≥ ½ ‖F_{δ0}(iy)‖` for `δ, δ0 ∈ (0,1)`, `y ∈ (0,1)`. -/
lemma fnorm_slit_ge {δ δ0 : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ0 : 0 < δ0) (hδ01 : δ0 < 1) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    1 / 2 * ‖fDelta Gout δ0 (Complex.I * y)‖ ≤ ‖fDelta Gout δ (Complex.I * y)‖ := by
  have h := phi_eq_closure hδ hδ1 hδ0 hδ01 (slit_mem_diff hy)
  unfold phi at h
  have hlo : ∀ e : ℝ, 0 < e → e < 1 → 1 ≤ ‖(1 : ℂ) - (((1 - e : ℝ)) : ℂ) * (Complex.I * y)‖ := by
    intro e he he1
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have : ((1 : ℂ) - (((1 - e : ℝ)) : ℂ) * (Complex.I * y)).re = 1 := by simp
    rw [this]; simp
  have hhi : ‖(1 : ℂ) - (((1 - δ : ℝ)) : ℂ) * (Complex.I * y)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hy.1, abs_of_pos (by linarith)]
    nlinarith only [hy.1, hy.2, hδ]
  have hs1 : 1 ≤ Real.sqrt ‖(1 : ℂ) - (((1 - δ0 : ℝ)) : ℂ) * (Complex.I * y)‖ := by
    rw [Real.one_le_sqrt]; exact hlo δ0 hδ0 hδ01
  have hs2 : Real.sqrt ‖(1 : ℂ) - (((1 - δ : ℝ)) : ℂ) * (Complex.I * y)‖ ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith only [hhi]
  have hp := norm_nonneg (fDelta Gout δ (Complex.I * y))
  have hp0 := norm_nonneg (fDelta Gout δ0 (Complex.I * y))
  have hsp : 0 ≤ Real.sqrt ‖(1 : ℂ) - (((1 - δ : ℝ)) : ℂ) * (Complex.I * y)‖ := Real.sqrt_nonneg _
  nlinarith only [h, hs1, hs2, hp, hp0, hsp, mul_le_mul_of_nonneg_left hs2 hp, mul_le_mul_of_nonneg_left hs1 hp0]

lemma exists_fnorm_lower {lo hi : ℝ} (hlo : 0 < lo) :
    ∃ m0 : ℝ, 0 < m0 ∧ ∀ x ∈ Icc lo hi, m0 ≤ ‖fDelta Gout (1 / 8) (zetaD (x : ℂ))‖ := by
  rcases (Icc lo hi).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, by simp [he]⟩
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (continuousOn_fnorm (δ := 1 / 8) (by norm_num) (by norm_num) hlo)
  exact ⟨_, fnorm_pos (by norm_num) (by norm_num) (lt_of_lt_of_le hlo hx0.1), fun x hx => hmin hx⟩

/-- `Fexact ≥ m0/2` on `[lo, hi] ⊂ (ξ_*, ∞)`, uniformly in `δ ∈ (0, 1/4)`. -/
lemma fexact_ge {lo hi : ℝ} (hlo : xiStar < lo) {m0 : ℝ}
    (hm : ∀ x ∈ Icc lo hi, m0 ≤ ‖fDelta Gout (1 / 8) (zetaD (x : ℂ))‖) (P0 : CutoffParams) {c : ℝ}
    (hc : (16 * P0.Kδ) ^ 2 + 1 ≤ c) {x : ℝ} (hx : x ∈ Icc lo hi) : 1 / 2 * m0 ≤ Fexact P0 c x := by
  have hKd := P0.Kδ_pos
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P0.Kδ)]
  have hδ0 := UpperE1.delta_pos P0 hc1
  have hδ1 := UpperE1.delta_lt_quarter P0 hc
  have hxs : xiStar < x := lt_of_lt_of_le hlo hx.1
  have hτ : 0 < langerTau x := langerTau_pos_of_gt hxs
  unfold Fexact
  have hmx : max (-(langerTau x)) 0 = 0 := max_eq_right (by linarith)
  rw [hmx, Real.zero_rpow (by norm_num)]
  simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
  rw [zetaD_ge hxs.le]
  have h := fnorm_slit_ge hδ0 (by linarith) (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) (yOfX_mem hxs)
  have := hm x hx
  rw [zetaD_ge hxs.le] at this
  linarith only [h, this]

lemma t1_eq {c : ℝ} (hc : 0 < c) :
    (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) = (2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * kTip * c := by
  have hk := kTip_pos
  rw [UpperE1.lam_eq hc]
  have e : 2 * Real.sqrt 2 / (π * (kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ))) =
      (2 * Real.sqrt 2 / π) * (kTip ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ)) := by
    have e1 : kTip ^ (-(2 / 3) : ℝ) = (kTip ^ (2 / 3 : ℝ))⁻¹ := Real.rpow_neg hk.le _
    have e2 : c ^ (-(2 / 3) : ℝ) = (c ^ (2 / 3 : ℝ))⁻¹ := Real.rpow_neg hc.le _
    have p1 : 0 < kTip ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hk _
    have p2 : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
    rw [e1, e2]; field_simp
  rw [e, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (Real.rpow_nonneg hk.le _)
    (Real.rpow_nonneg hc.le _), ← Real.rpow_mul hk.le, ← Real.rpow_mul hc.le]
  norm_num; ring

lemma ks_bound {lo hi : ℝ} (hlo : 0 < lo) : ∃ M : ℝ, ∀ x ∈ Icc lo hi, |Ks x| ≤ M := by
  have hc : ContinuousOn Ks (Icc lo hi) := by
    unfold Ks
    exact (contDiffOn_langerK_xiStar.continuousOn.mono
      (fun x (hx : x ∈ Icc lo hi) => (lt_of_lt_of_le hlo hx.1 : 0 < x))).sub continuousOn_const
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨M, fun x hx => by simpa using hM x hx⟩

lemma dk_bound {lo hi : ℝ} (hlo : xiStar < lo) :
    ∃ M : ℝ, ∀ x ∈ Icc lo hi, |deriv (fun y => langerK x y) xiStar| ≤ M := by
  have hξ := xiStar_pos
  have hx0 : ∀ x ∈ Icc lo hi, 0 < x := fun x hx => by linarith [hx.1]
  have hs1 : ∀ x ∈ Icc lo hi, Real.sinh (π * (x - xiStar)) ≠ 0 := fun x hx =>
    (Real.sinh_pos_iff.2 (mul_pos Real.pi_pos (by linarith [hx.1]))).ne'
  have hs2 : ∀ x ∈ Icc lo hi, Real.sinh (π * (x + xiStar)) ≠ 0 := fun x hx =>
    (Real.sinh_pos_iff.2 (mul_pos Real.pi_pos (by linarith [hx0 x hx]))).ne'
  have hτ : ∀ x ∈ Icc lo hi, langerTau x ≠ 0 := fun x hx =>
    (langerTau_pos_of_gt (lt_of_lt_of_le hlo hx.1)).ne'
  have hc : ContinuousOn (fun x : ℝ => 1 / langerTau x +
      (-π / Real.sinh (π * (x - xiStar)) + π / Real.sinh (π * (x + xiStar)))) (Icc lo hi) := by
    have ht : ContinuousOn langerTau (Icc lo hi) := (contDiffOn_langerTau 0).continuousOn.mono hx0
    refine (continuousOn_const.div ht hτ).add ?_
    refine (continuousOn_const.div (by fun_prop) hs1).add (continuousOn_const.div (by fun_prop) hs2)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨M, fun x hx => ?_⟩
  rw [deriv_langerK_xiStar (lt_of_lt_of_le hlo hx.1)]
  simpa using hM x hx

/-- **`PrefA4 ≥ c_* c'` on `[lo, hi] ⊂ (ξ_*, ∞)`, uniformly in `δ`** (`P0` only enters through `c_1`). -/
theorem a4PrefLower : A4PrefLower := by
  intro lo hi hlo
  have hξ := xiStar_pos
  have hlo0 : 0 < lo := by linarith
  obtain ⟨m0, hm0, hm⟩ := exists_fnorm_lower (hi := hi) hlo0
  obtain ⟨MK, hMK⟩ := ks_bound (hi := hi) hlo0
  obtain ⟨MD0, hMD0⟩ := dk_bound (hi := hi) hlo
  set MD : ℝ := max MD0 0 with hMD
  have hMD0' : 0 ≤ MD := le_max_right _ _
  have hk := kTip_pos
  have hkap := kappaComb_pos
  have hZ : 0 < |airyZero 1| := abs_pos.2 (airyZero_neg 1).ne
  have hk1 : 0 < (2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * kTip := by positivity
  refine ⟨(2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * kTip * Real.exp (-(3 / 2 * MK)) * (4 * π * Real.sqrt kappaComb) *
    kappaComb * (1 / 2 * m0) * Real.exp (-1), by positivity, fun P0 => ?_⟩
  obtain ⟨cl, hcl, hL⟩ := UpperE1.lam_le_of_large (ε := kappaComb / (|airyZero 1| * MD + 1)) (by positivity)
  refine ⟨max cl ((16 * P0.Kδ) ^ 2 + 1), le_trans hcl (le_max_left _ _), fun c hc x hx1 hx2 => ?_⟩
  have hcl' : cl ≤ c := (le_max_left _ _).trans hc
  have hcK : (16 * P0.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by nlinarith [sq_nonneg (16 * P0.Kδ), P0.Kδ_pos]
  have hxm : x ∈ Icc lo hi := ⟨hx1, hx2⟩
  have hF := fexact_ge hlo hm P0 hcK hxm
  have hlam := hL c hcl'
  have hl0 : 0 < lam c := UpperE7.lam_pos' hc0
  have hKs : -(3 / 2 * MK) ≤ -(3 / 2 * Ks x) := by
    have := (le_abs_self (Ks x)).trans (hMK x hxm)
    linarith only [this]
  have hE1 : Real.exp (-(3 / 2 * MK)) ≤ Real.exp (-(3 / 2 * Ks x)) := Real.exp_le_exp.mpr hKs
  have hD : |airyZero 1| * lam c / kappaComb * |deriv (fun y => langerK x y) xiStar| ≤ 1 := by
    have hDx : |deriv (fun y => langerK x y) xiStar| ≤ MD := (hMD0 x hxm).trans (le_max_left _ _)
    have h1 : |airyZero 1| * lam c / kappaComb * |deriv (fun y => langerK x y) xiStar| ≤
        |airyZero 1| * lam c / kappaComb * MD := mul_le_mul_of_nonneg_left hDx (by positivity)
    refine h1.trans ?_
    have h2 : lam c * (|airyZero 1| * MD + 1) ≤ kappaComb := by
      have := mul_le_mul_of_nonneg_right hlam (by positivity : (0 : ℝ) ≤ |airyZero 1| * MD + 1)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    rw [div_mul_eq_mul_div, div_le_one hkap]
    nlinarith only [h2, hl0, mul_nonneg hZ.le hMD0']
  have hE3 : Real.exp (-1) ≤
      Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar)) := by
    refine Real.exp_le_exp.mpr ?_
    have := (neg_abs_le (deriv (fun y => langerK x y) xiStar))
    have h3 : |airyZero 1| * lam c / kappaComb * |deriv (fun y => langerK x y) xiStar| ≥
        |airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    linarith only [hD, h3]
  unfold PrefA4
  rw [t1_eq hc0]
  have hF0 : 0 ≤ 1 / 2 * m0 := by positivity
  have hFn : 0 ≤ Fexact P0 c x := hF0.trans hF
  calc _ = ((2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * kTip * c) * Real.exp (-(3 / 2 * MK)) *
        (4 * π * Real.sqrt kappaComb) * kappaComb * (1 / 2 * m0) * Real.exp (-1) := by ring
    _ ≤ _ := by gcongr

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower.a4PrefLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4PrefLower

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower
