module

public import FormalResearch.Special.AiryGclClosed
public import FormalResearch.Special.AiryLogDerivTail
public import FormalResearch.Special.AiryAsymPos
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7AiryC1

/-!
# FIVE-U package E7, part 90: the Airy lemma of `TauCoreRegOf` at the value level

`airyFK K t = Σ_{k ≤ K} 2 log|t - a_k| - 2 log|Ai t|`, `G_K = airyGcl (K + 1/4)` (`∫_0^{K+1/4} 2 log|t + s(ν)| dν`),
`R(t) = log 4π + (4/3) t₊^{3/2}`, `E_K = F_K - G_K - R`.  This file: the profile `R` and its `C¹` property, the removable-singularity
extension of `F_K` across the zeros, and the anchor `E_K(U) → 0` as `U → ∞`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.Special

/-- Removable singularities: a function which is `C¹` off a finite set `Z` and has a `C¹` local replacement at each point of `Z`
has a `C¹` extension on the open set `Ω`. -/
lemma exists_c1_ext {f : ℝ → ℝ} {Z Ω : Set ℝ} (hZ : Z.Finite)
    (hoff : ∀ x ∈ Ω, x ∉ Z → ContDiffAt ℝ 1 f x)
    (hon : ∀ z ∈ Z, z ∈ Ω → ∃ G : ℝ → ℝ, ContDiffAt ℝ 1 G z ∧ ∀ᶠ y in 𝓝 z, y ∉ Z → G y = f y) :
    ∃ g : ℝ → ℝ, (∀ x ∈ Ω, ContDiffAt ℝ 1 g x) ∧ ∀ x, x ∉ Z → g x = f x := by
  classical
  have hex : ∀ z : ℝ, ∃ G : ℝ → ℝ, z ∈ Z → z ∈ Ω →
      (ContDiffAt ℝ 1 G z ∧ ∀ᶠ y in 𝓝 z, y ∉ Z → G y = f y) := by
    intro z
    by_cases h : z ∈ Z ∧ z ∈ Ω
    · obtain ⟨G, hG⟩ := hon z h.1 h.2
      exact ⟨G, fun _ _ => hG⟩
    · exact ⟨f, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose G hG using hex
  refine ⟨fun x => if x ∈ Z then G x x else f x, fun x hx => ?_, fun x hx => by simp [hx]⟩
  by_cases hxZ : x ∈ Z
  · obtain ⟨hc, hev⟩ := hG x hxZ hx
    refine hc.congr_of_eventuallyEq ?_
    have hfin : ∀ᶠ y in 𝓝 x, y ∉ Z \ {x} :=
      (hZ.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [hev, hfin] with y hy1 hy2
    by_cases hyZ : y ∈ Z
    · have : y = x := by
        by_contra hne
        exact hy2 ⟨hyZ, hne⟩
      subst this; simp [hyZ]
    · simp [hyZ, hy1 hyZ]
  · have hf := hoff x hx hxZ
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [hZ.isClosed.isOpen_compl.mem_nhds hxZ] with y hy
    simp [show y ∉ Z from hy]

lemma contDiffAt_one_of_hasDerivAt {f g : ℝ → ℝ} {x : ℝ}
    (hd : ∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y) (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y) :
    ContDiffAt ℝ 1 f x := by
  rw [contDiffAt_one_iff]
  refine ⟨fun y => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g y), _, hd.and hg, ?_, fun y hy => hy.1⟩
  intro y hy
  have h : ContinuousAt (fun y => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g y)) y := by
    have := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.continuousAt.comp (f := g) (x := y) hy.2
    exact this
  exact h.continuousWithinAt

/-- The limit profile `R(t) = log 4π + (4/3) t₊^{3/2}`. -/
noncomputable def airyRp (t : ℝ) : ℝ := Real.log (4 * π) + 4 / 3 * (max t 0) ^ (3 / 2 : ℝ)

lemma continuous_airyRp : Continuous airyRp := by
  unfold airyRp
  exact continuous_const.add (continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const (fun _ => Or.inr (by norm_num))))

lemma hasDerivAt_airyRp (t : ℝ) : HasDerivAt airyRp (2 * √t) t := by
  have hne : ∀ y : ℝ, y ≠ 0 → HasDerivAt airyRp (2 * √y) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have hev : airyRp =ᶠ[𝓝 y] fun _ => Real.log (4 * π) := by
        filter_upwards [Iio_mem_nhds h] with z hz
        simp [airyRp, max_eq_right (le_of_lt (show z < 0 from hz))]
      have : √y = 0 := Real.sqrt_eq_zero'.mpr h.le
      rw [this, mul_zero]
      exact (hasDerivAt_const y _).congr_of_eventuallyEq hev
    · have hev : airyRp =ᶠ[𝓝 y] fun z => Real.log (4 * π) + 4 / 3 * z ^ (3 / 2 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h] with z hz
        simp [airyRp, max_eq_left (le_of_lt (show 0 < z from hz))]
      have hd := (((hasDerivAt_id y).rpow_const (p := (3 / 2 : ℝ)) (Or.inl h.ne')).const_mul (4 / 3)).const_add
        (Real.log (4 * π))
      refine (hd.congr_deriv ?_).congr_of_eventuallyEq hev
      rw [Real.sqrt_eq_rpow]
      simp only [id]
      norm_num
      ring
  have hg : ContinuousAt (fun y : ℝ => 2 * √y) t :=
    continuousAt_const.mul Real.continuous_sqrt.continuousAt
  by_cases h0 : t = 0
  · subst h0
    exact hasDerivAt_of_hasDerivAt_of_ne (fun y hy => hne y hy) continuous_airyRp.continuousAt hg
  · exact hne t h0

lemma contDiffAt_airyRp (t : ℝ) : ContDiffAt ℝ 1 airyRp t :=
  contDiffAt_one_of_hasDerivAt (Filter.Eventually.of_forall hasDerivAt_airyRp)
    (Filter.Eventually.of_forall fun y => (Real.continuous_sqrt.continuousAt (x := y)).const_mul 2)

/-- `F_K(t) = Σ_{k ≤ K} 2 log|t - a_k| - 2 log|Ai t|`. -/
noncomputable def airyFK (K : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range K, 2 * Real.log (t + airyZeroAbs (i + 1)) - 2 * Real.log (airyAi t)

lemma airyFK_succ_eq (K : ℕ) (t : ℝ) : airyFK (K + 1) t = -airyPartK K t := by
  rw [airyPartK_eq]
  unfold airyFK airyZeroAbs
  ring_nf

/-- `E_K = F_K - G_K - R`. -/
noncomputable def airyEK (K : ℕ) (t : ℝ) : ℝ := airyFK K t - airyGcl ((K : ℝ) + 1 / 4) t - airyRp t

lemma airy_tendsto_log_add_sub_log (c : ℝ) : Tendsto (fun U : ℝ => Real.log (U + c) - Real.log U) atTop (𝓝 0) := by
  have : Tendsto (fun U : ℝ => Real.log (1 + c / U)) atTop (𝓝 (Real.log (1 + 0))) := by
    have h := (tendsto_const_nhds (x := c)).div_atTop tendsto_id
    exact (Real.continuousAt_log (by norm_num)).tendsto.comp (tendsto_const_nhds.add h)
  rw [add_zero, Real.log_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with U hU
  have hU0 : 0 < U := lt_of_le_of_lt (le_max_left _ _) hU
  have hc : 0 < U + c := by have := lt_of_le_of_lt (le_max_right _ _) hU; linarith
  rw [← Real.log_div hc.ne' hU0.ne']
  congr 1; field_simp

/-- `-2 log Ai(U) = (4/3) U^{3/2} + log 4π + (1/2) log U + o(1)`. -/
lemma airy_log_asym_tendsto : Tendsto (fun U : ℝ => -2 * Real.log (airyAi U) - 4 / 3 * U ^ (3 / 2 : ℝ) -
    Real.log (4 * π) - 1 / 2 * Real.log U) atTop (𝓝 0) := by
  set P : ℝ → ℝ := fun U => 1 / (2 * √π) * U ^ (-(1 / 4) : ℝ) * Real.exp (-(2 / 3) * U ^ (3 / 2 : ℝ)) with hP
  have hPpos : ∀ U : ℝ, 0 < U → 0 < P U := fun U hU => by
    simp only [hP]; positivity
  have hδ : Tendsto (fun U : ℝ => 5 / 48 / U ^ (3 / 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  have hr : Tendsto (fun U : ℝ => airyAi U / P U) atTop (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ hδ
    filter_upwards [eventually_gt_atTop 0] with U hU
    have h := airyAi_sub_leading_le hU
    have hp := hPpos U hU
    rw [Real.dist_eq, show airyAi U / P U - 1 = (airyAi U - P U) / P U by field_simp, abs_div, abs_of_pos hp,
      div_le_iff₀ hp]
    simpa [hP] using h
  have hlog : Tendsto (fun U : ℝ => Real.log (airyAi U / P U)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hr
    rw [Real.log_one] at this
    exact this
  have hc : 2 * Real.log (2 * √π) = Real.log (4 * π) := by
    have := Real.log_pow (2 * √π) 2
    push_cast at this
    rw [← this]
    congr 1
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
  have hlim := (hlog.const_mul (-2))
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with U hU
  have hU0 : 0 < U := by linarith
  have hp := hPpos U hU0
  have hδ1 : 5 / 48 / U ^ (3 / 2 : ℝ) < 1 := by
    have h1 : (1 : ℝ) ≤ U ^ (3 / 2 : ℝ) := Real.one_le_rpow hU.le (by norm_num)
    rw [div_lt_one (by linarith)]; linarith
  have hA : 0 < airyAi U := by
    have h := airyAi_sub_leading_le hU0
    have h2 := (abs_le.mp h).1
    have h3 : 0 < 1 - 5 / 48 / U ^ (3 / 2 : ℝ) := by linarith
    have : (1 - 5 / 48 / U ^ (3 / 2 : ℝ)) * P U ≤ airyAi U := by simp only [hP] at *; linarith
    exact lt_of_lt_of_le (mul_pos h3 hp) this
  rw [Real.log_div hA.ne' hp.ne']
  have hlogP : Real.log (P U) = -Real.log (2 * √π) - 1 / 4 * Real.log U - 2 / 3 * U ^ (3 / 2 : ℝ) := by
    simp only [hP]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_rpow hU0, one_div, Real.log_inv]
    ring
  rw [hlogP]
  linarith

/-- **Anchor**: `E_K(U) → 0` as `U → ∞`. -/
theorem airyEK_tendsto (K : ℕ) : Tendsto (airyEK K) atTop (𝓝 0) := by
  have hA : Tendsto (fun U : ℝ => ∑ i ∈ Finset.range K,
      2 * (Real.log (U + airyZeroAbs (i + 1)) - Real.log U)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range K) (fun i _ =>
      (airy_tendsto_log_add_sub_log (airyZeroAbs (i + 1))).const_mul 2)
    simpa using this
  have hB := airyGcl_sub_tendsto (a := (K : ℝ) + 1 / 4) (by positivity)
  have hlim := (hA.sub hB).add airy_log_asym_tendsto
  simp only [sub_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with U hU
  simp only [airyEK, airyFK, airyRp, max_eq_left hU.le]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

lemma continuousAt_deriv_of_c1 {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 1 f x) :
    ContinuousAt (deriv f) x := by
  have h := hf.continuousAt_fderiv (by norm_num)
  have h2 : ContinuousAt (fun y => fderiv ℝ f y 1) x :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp h
  exact h2.congr (Filter.Eventually.of_forall fun y => rfl)

/-- derivative bound by `B/(t+S)^2` gives the oscillation bound `B/(u+S)`. -/
lemma abs_sub_le_of_deriv_bound {g d : ℝ → ℝ} {B S u : ℝ} (hS : 0 < u + S)
    (hd : ∀ t, u ≤ t → HasDerivAt g (d t) t) (hb : ∀ t, u ≤ t → |d t| ≤ B / (t + S) ^ 2)
    {U : ℝ} (hU : u ≤ U) : |g u - g U| ≤ B / (u + S) := by
  have hq : ∀ t, u ≤ t → HasDerivAt (fun s : ℝ => B / (s + S)) (-(B / (t + S) ^ 2)) t := by
    intro t ht
    have h1 : t + S ≠ 0 := by linarith
    have := (hasDerivAt_const t B).div ((hasDerivAt_id t).add_const S) h1
    exact this.congr_deriv (by simp only [id]; ring)
  have hqpos : ∀ t, u ≤ t → 0 ≤ B / (t + S) := by
    intro t ht
    have : 0 ≤ B := by
      have := (abs_nonneg (d u)).trans (hb u le_rfl)
      have h2 : 0 < (u + S) ^ 2 := by positivity
      by_contra hneg
      push Not at hneg
      have := div_neg_of_neg_of_pos hneg h2
      linarith
    have : 0 < t + S := by linarith
    positivity
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (σ * g U + B / (U + S)) ≤ σ * g u + B / (u + S) := by
    intro σ hσ
    have hanti : AntitoneOn (fun t => σ * g t + B / (t + S)) (Icc u U) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u U) ?_ ?_ ?_
      · intro t ht
        exact (((hd t ht.1).const_mul σ).add (hq t ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact (((hd t (interior_subset ht |>.1)).const_mul σ).add (hq t (interior_subset ht |>.1))).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        have hdt : HasDerivAt (fun t => σ * g t + B / (t + S)) (σ * d t + -(B / (t + S) ^ 2)) t :=
          ((hd t ht'.1).const_mul σ).add (hq t ht'.1)
        rw [hdt.deriv]
        have := abs_le.mp (hb t ht'.1)
        rcases hσ with rfl | rfl <;> nlinarith [this.1, this.2]
    exact hanti ⟨le_rfl, hU⟩ ⟨hU, le_rfl⟩ hU
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  have h3 := hqpos U hU
  rw [abs_le]
  constructor <;> linarith

/-- The derivative of `E_K` off the zeros of `Ai`, on `t > -s(K + 1/4)`. -/
lemma airyEK_hasDerivAt (K : ℕ) {t : ℝ} (hS : 0 < t + airyCell ((K : ℝ) + 1 / 4)) (hAi : airyAi t ≠ 0) :
    HasDerivAt (airyEK K) (2 * (∑ i ∈ Finset.range K, 1 / (t + airyZeroAbs (i + 1)) - airyAi' t / airyAi t -
      airyPcl t ((K : ℝ) + 1 / 4) - √t)) t := by
  have hz : ∀ i ∈ Finset.range K, HasDerivAt (fun s : ℝ => 2 * Real.log (s + airyZeroAbs (i + 1)))
      (2 * (1 / (t + airyZeroAbs (i + 1)))) t := by
    intro i _
    have hne : t + airyZeroAbs (i + 1) ≠ 0 := by
      intro h
      apply hAi
      have : t = airyZero (i + 1) := by unfold airyZeroAbs at h; linarith
      rw [this]; exact airyAi_airyZero _
    have := (((hasDerivAt_id t).add_const (airyZeroAbs (i + 1))).log (by simpa using hne)).const_mul 2
    exact this.congr_deriv (by simp)
  have hs := HasDerivAt.fun_sum hz
  have hA := ((hasDerivAt_airyAi t).log hAi).const_mul 2
  have hF : HasDerivAt (airyFK K) (∑ i ∈ Finset.range K, 2 * (1 / (t + airyZeroAbs (i + 1))) -
      2 * (airyAi' t / airyAi t)) t := by
    have := hs.sub hA
    exact this
  have hG := hasDerivAt_airyGcl (a := (K : ℝ) + 1 / 4) (by positivity) hS
  have hR := hasDerivAt_airyRp t
  have := (hF.sub hG).sub hR
  refine this.congr_deriv ?_
  rw [← Finset.mul_sum]
  ring

/-- Zeros of `Ai` in the window `t > -(5/6) s(K + 1/4)` are among `a_1, …, a_K`. -/
lemma airy_zero_window {Cη : ℝ} (hCη : 0 ≤ Cη)
    (hη : ∀ k : ℕ, 1 ≤ k → |airyZeroAbs k - airyCell ((k : ℝ) - 1 / 4)| ≤ Cη * (k : ℝ) ^ (-(4 / 3) : ℝ))
    {K : ℕ} (hK : 1 ≤ K) (hKK : 6 * Cη ≤ airyKap * (K : ℝ) ^ (2 / 3 : ℝ))
    {t : ℝ} (ht : -(5 / 6) * airyCell ((K : ℝ) + 1 / 4) < t) (h0 : airyAi t = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ K ∧ t = airyZero n := by
  have htn : t ≤ 0 := by
    by_contra h
    exact (airyAi_pos (not_le.mp h).le).ne' h0
  obtain ⟨n, hn1, hn⟩ := exists_airyZero_eq h0 htn
  refine ⟨n, hn1, ?_, hn⟩
  by_contra hnK
  have hnK' : K + 1 ≤ n := by omega
  have h1 : airyZero n ≤ airyZero (K + 1) := airyZero_anti (by omega) hnK'
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 := hη (K + 1) (by omega)
  have h3 : Cη * ((K + 1 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) ≤ Cη := by
    have : ((K + 1 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by push_cast; linarith) (by norm_num)
    nlinarith
  have h4 : airyCell ((K : ℝ) + 1 / 4) ≤ airyCell (((K + 1 : ℕ) : ℝ) - 1 / 4) :=
    airyCell_mono (by positivity) (by push_cast; linarith)
  have h5 : airyKap * (K : ℝ) ^ (2 / 3 : ℝ) ≤ airyCell ((K : ℝ) + 1 / 4) :=
    airyCell_mono (a := (K : ℝ)) (by positivity) (by linarith)
  have h6 := (abs_le.mp h2).1
  unfold airyZeroAbs at h6
  have h7 : (6 : ℝ) * Cη ≤ 6 * airyCell ((K : ℝ) + 1 / 4) := by linarith
  have h8 : airyZero n ≥ -(5 / 6) * airyCell ((K : ℝ) + 1 / 4) → False := by
    intro h; linarith
  have : t = airyZero n := hn
  linarith

lemma airyFK_c1_ext {K : ℕ} (hK : 1 ≤ K) {Ω : Set ℝ}
    (hz : ∀ t ∈ Ω, airyAi t = 0 → ∃ n : ℕ, 1 ≤ n ∧ n ≤ K ∧ t = airyZero n) :
    ∃ g : ℝ → ℝ, (∀ x ∈ Ω, ContDiffAt ℝ 1 g x) ∧ ∀ x, airyAi x ≠ 0 → g x = airyFK K x := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  set Z : Set ℝ := airyZero '' Set.Icc 1 (K' + 1) with hZ
  have hZf : Z.Finite := (Set.finite_Icc 1 (K' + 1)).image _
  have hnZ : ∀ x, x ∉ Z → ∀ n : ℕ, 1 ≤ n → n ≤ K' + 1 → x ≠ airyZero n := by
    intro x hx n h1 h2 hxn
    exact hx ⟨n, ⟨h1, h2⟩, hxn.symm⟩
  obtain ⟨g, hg1, hg2⟩ := exists_c1_ext (f := airyFK (K' + 1)) (Z := Z) (Ω := Ω) hZf
    (fun x hx hxZ => by
      have hA : airyAi x ≠ 0 := by
        intro h0
        obtain ⟨n, h1, h2, h3⟩ := hz x hx h0
        exact hxZ ⟨n, ⟨h1, h2⟩, h3.symm⟩
      have := (airyPart_c1_off K' (u := id) contDiffAt_id hA (hnZ x hxZ)).neg
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [hZf.isClosed.isOpen_compl.mem_nhds hxZ] with y hy
      simp only [id]
      rw [airyFK_succ_eq])
    (fun z hzZ hzΩ => by
      obtain ⟨m, ⟨hm1, hmK⟩, rfl⟩ := hzZ
      obtain ⟨G, hG, hev⟩ := airyPart_c1_zero K' m hm1 hmK (u := id) contDiffAt_id rfl
      refine ⟨fun y => -G y, hG.neg, ?_⟩
      filter_upwards [hev] with y hy hyZ
      have := hy (fun n h1 h2 => by simpa using hnZ y hyZ n h1 h2)
      simp only [id] at this
      rw [airyFK_succ_eq, this])
  refine ⟨g, hg1, fun x hx => hg2 x ?_⟩
  rintro ⟨n, -, hn⟩
  apply hx
  rw [← hn]; exact airyAi_airyZero n


/-- `C¹` extension of `E_K` across the zeros of `Ai` in the window `t > -(5/6) s(K + 1/4)`. -/
lemma airyEK_c1_ext {Cη : ℝ} (hCη : 0 ≤ Cη)
    (hη : ∀ k : ℕ, 1 ≤ k → |airyZeroAbs k - airyCell ((k : ℝ) - 1 / 4)| ≤ Cη * (k : ℝ) ^ (-(4 / 3) : ℝ))
    {K : ℕ} (hK : 1 ≤ K) (hKK : 6 * Cη ≤ airyKap * (K : ℝ) ^ (2 / 3 : ℝ)) :
    ∃ Et : ℝ → ℝ, (∀ s : ℝ, -(5 / 6) * airyCell ((K : ℝ) + 1 / 4) < s → ContDiffAt ℝ 1 Et s) ∧
      ∀ s : ℝ, airyAi s ≠ 0 → Et s = airyEK K s := by
  have hz : ∀ s ∈ Ioi (-(5 / 6) * airyCell ((K : ℝ) + 1 / 4)), airyAi s = 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ K ∧ s = airyZero n :=
    fun s hs h0 => airy_zero_window hCη hη hK hKK hs h0
  obtain ⟨g, hg1, hg2⟩ := airyFK_c1_ext hK hz
  have ha0 : 0 < (K : ℝ) + 1 / 4 := by positivity
  have hKS : airyKap * (K : ℝ) ^ (2 / 3 : ℝ) ≤ airyCell ((K : ℝ) + 1 / 4) :=
    airyCell_mono (a := (K : ℝ)) (by positivity) (by linarith)
  have hS0 : 0 < airyCell ((K : ℝ) + 1 / 4) := lt_of_lt_of_le (by have := airyKap_pos; positivity) hKS
  refine ⟨fun s => g s - airyGcl ((K : ℝ) + 1 / 4) s - airyRp s, fun s hs => ?_, fun s hs => ?_⟩
  · have hsS : 0 < s + airyCell ((K : ℝ) + 1 / 4) := by linarith
    exact ((hg1 s hs).sub (contDiffAt_airyGcl ha0 hsS)).sub (contDiffAt_airyRp s)
  · simp only [airyEK, hg2 s hs]

/-- **Value level of the Airy lemma** (`F_K - G_K = log 4π + (4/3) t₊^{3/2} + E_K`): for `K ≥ K₀` and `t ≥ -(2/3) s(K + 1/4)`
off the zeros of `Ai`: `|E_K(t)| ≤ C/K` and `|E_K'(t)| ≤ C K^{-5/3}`, with `E_K'` the explicit expression of `airyEK_hasDerivAt`. -/
theorem airy_FG_value : ∃ C : ℝ, 0 ≤ C ∧ ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ K : ℕ, K0 ≤ K →
    ∀ t : ℝ, -(2 / 3) * airyCell ((K : ℝ) + 1 / 4) ≤ t → airyAi t ≠ 0 →
      |airyEK K t| ≤ C / K ∧
      |2 * (∑ i ∈ Finset.range K, 1 / (t + airyZeroAbs (i + 1)) - airyAi' t / airyAi t -
        airyPcl t ((K : ℝ) + 1 / 4) - √t)| ≤ C * (K : ℝ) ^ (-(5 / 3) : ℝ) := by
  obtain ⟨Cη, hCη, hη⟩ := airyZero_cell
  obtain ⟨K0, hK0, hK0'⟩ := exists_K0 hCη
  have hk := airyKap_pos
  set D : ℝ := airyKap / 6 + 6 * Cη with hD
  have hD0 : 0 < D := by positivity
  refine ⟨18 * D / airyKap ^ 2 + 6 * D / airyKap, by positivity, K0, hK0, fun K hK t ht hAi => ?_⟩
  have hK1 : 1 ≤ K := le_trans hK0 hK
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKK := hK0' K hK
  set a : ℝ := (K : ℝ) + 1 / 4 with ha
  set S : ℝ := airyCell a with hS
  have ha0 : 0 < a := by rw [ha]; linarith
  have hKS : airyKap * (K : ℝ) ^ (2 / 3 : ℝ) ≤ S := airyCell_mono (a := (K : ℝ)) (by positivity) (by linarith)
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hKS
  set B : ℝ := 2 * D * (K : ℝ) ^ (-(1 / 3) : ℝ) with hB
  -- derivative bound
  have hder : ∀ s : ℝ, -(2 / 3) * S ≤ s → airyAi s ≠ 0 →
      |2 * (∑ i ∈ Finset.range K, 1 / (s + airyZeroAbs (i + 1)) - airyAi' s / airyAi s -
        airyPcl s a - √s)| ≤ B / (s + S) ^ 2 := by
    intro s hs hAs
    have := airy_logderiv_comparison hCη hη hK1 hKK hs hAs
    rw [abs_mul, abs_two, hB]
    have h2 : 2 * (D * (K : ℝ) ^ (-(1 / 3) : ℝ) / (s + S) ^ 2) = 2 * D * (K : ℝ) ^ (-(1 / 3) : ℝ) / (s + S) ^ 2 := by ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  -- zeros
  have hz : ∀ s ∈ Ioi (-(5 / 6) * S), airyAi s = 0 → ∃ n : ℕ, 1 ≤ n ∧ n ≤ K ∧ s = airyZero n :=
    fun s hs h0 => airy_zero_window hCη hη hK1 hKK hs h0
  obtain ⟨Et, hΩ, hEeq⟩ := airyEK_c1_ext hCη hη hK1 hKK
  have hoff : ∀ y : ℝ, -(2 / 3) * S ≤ y → airyAi y ≠ 0 → |deriv Et y| ≤ B / (y + S) ^ 2 := by
    intro y hy hAy
    have hyS : 0 < y + S := by linarith
    have hnb : ∀ᶠ z in 𝓝 y, airyAi z ≠ 0 :=
      (contDiff_airyAi.continuous.continuousAt).eventually_ne hAy
    have hd := airyEK_hasDerivAt K (t := y) hyS hAy
    have hd' : HasDerivAt Et _ y := hd.congr_of_eventuallyEq (by
      filter_upwards [hnb] with z hz using hEeq z hz)
    rw [hd'.deriv]
    exact hder y hy hAy
  set Zf : Set ℝ := airyZero '' Set.Icc 1 K with hZf
  have hZfin : Zf.Finite := (Set.finite_Icc 1 K).image _
  have hdEt : ∀ s : ℝ, -(2 / 3) * S ≤ s → |deriv Et s| ≤ B / (s + S) ^ 2 := by
    intro s hs
    have hsΩ : -(5 / 6) * S < s := by linarith
    by_cases hAs : airyAi s = 0
    · have hcont := continuousAt_deriv_of_c1 (hΩ s hsΩ)
      have hev : ∀ᶠ y in 𝓝[>] s, |deriv Et y| ≤ B / (y + S) ^ 2 := by
        have h1 : ∀ᶠ y in 𝓝[>] s, y ∈ Ioi s := self_mem_nhdsWithin
        have h2 : ∀ᶠ y in 𝓝 s, -(5 / 6) * S < y := Ioi_mem_nhds hsΩ
        have h3 : ∀ᶠ y in 𝓝 s, y ∉ Zf \ {s} :=
          (hZfin.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
        filter_upwards [h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3] with y hy1 hy2 hy3
        have hAy : airyAi y ≠ 0 := by
          intro h0
          obtain ⟨n, hn1, hn2, hn3⟩ := hz y hy2 h0
          exact hy3 ⟨⟨n, ⟨hn1, hn2⟩, hn3.symm⟩, ne_of_gt hy1⟩
        exact hoff y (by have : s < y := hy1; linarith) hAy
      have hl1 : Tendsto (fun y => |deriv Et y|) (𝓝[>] s) (𝓝 |deriv Et s|) :=
        (hcont.abs).tendsto.mono_left nhdsWithin_le_nhds
      have hl2 : Tendsto (fun y : ℝ => B / (y + S) ^ 2) (𝓝[>] s) (𝓝 (B / (s + S) ^ 2)) := by
        have : ContinuousAt (fun y : ℝ => B / (y + S) ^ 2) s :=
          continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2)
            (by have : 0 < s + S := by linarith
                positivity)
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto hl1 hl2 hev
    · exact hoff s hs hAs
  have hHD : ∀ s : ℝ, -(2 / 3) * S ≤ s → HasDerivAt Et (deriv Et s) s := fun s hs =>
    ((hΩ s (by linarith)).differentiableAt (by norm_num)).hasDerivAt
  have hosc : ∀ U : ℝ, t ≤ U → |Et t - Et U| ≤ B / (t + S) :=
    fun U hU => abs_sub_le_of_deriv_bound (by linarith) (fun s hs => hHD s (by linarith))
      (fun s hs => hdEt s (by linarith)) hU
  have hlim : Tendsto (fun U : ℝ => Et U) atTop (𝓝 0) := by
    refine (airyEK_tendsto K).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with U hU
    exact (hEeq U (airyAi_pos hU.le).ne').symm
  have hEt_abs : |Et t| ≤ B / (t + S) := by
    have h1 : Tendsto (fun U : ℝ => |Et t - Et U|) atTop (𝓝 |Et t - 0|) :=
      ((tendsto_const_nhds.sub hlim).abs)
    rw [sub_zero] at h1
    exact le_of_tendsto h1 (by filter_upwards [eventually_ge_atTop t] with U hU using hosc U hU)
  have hEtE : Et t = airyEK K t := hEeq t hAi
  rw [hEtE] at hEt_abs
  -- arithmetic
  have hts : S / 3 ≤ t + S := by linarith
  have hKpow : (K : ℝ) ^ (-(1 / 3) : ℝ) * (K : ℝ) ^ (-(2 / 3) : ℝ) = (K : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hKpow2 : (K : ℝ) ^ (-(1 / 3) : ℝ) * (K : ℝ) ^ (-(4 / 3) : ℝ) = (K : ℝ) ^ (-(5 / 3) : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hKp1 : (K : ℝ) ^ (-1 : ℝ) = 1 / K := by rw [Real.rpow_neg_one]; simp
  have hS1 : 0 < (K : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have hneg23 : (K : ℝ) ^ (-(2 / 3) : ℝ) = 1 / (K : ℝ) ^ (2 / 3 : ℝ) := by
    rw [Real.rpow_neg (by linarith), one_div]
  have hneg43 : (K : ℝ) ^ (-(4 / 3) : ℝ) = 1 / ((K : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by
    rw [Real.rpow_neg (by linarith), one_div, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hKn : 0 < (K : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
  constructor
  · -- value bound
    refine hEt_abs.trans ?_
    have h1 : B / (t + S) ≤ B / (S / 3) := div_le_div_of_nonneg_left (by positivity) (by positivity) hts
    have h2 : B / (S / 3) = 6 * D * (K : ℝ) ^ (-(1 / 3) : ℝ) / S := by rw [hB]; field_simp; norm_num
    have h3 : 6 * D * (K : ℝ) ^ (-(1 / 3) : ℝ) / S ≤ 6 * D * (K : ℝ) ^ (-(1 / 3) : ℝ) / (airyKap * (K : ℝ) ^ (2 / 3 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hKS
    have h4 : 6 * D * (K : ℝ) ^ (-(1 / 3) : ℝ) / (airyKap * (K : ℝ) ^ (2 / 3 : ℝ)) = 6 * D / airyKap / K := by
      have e1 : (K : ℝ) ^ (-(1 / 3) : ℝ) = (K : ℝ) ^ (-1 : ℝ) * (K : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      rw [e1, hKp1]; field_simp
    have h5 : 6 * D / airyKap / K ≤ (18 * D / airyKap ^ 2 + 6 * D / airyKap) / K := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : 0 ≤ 18 * D / airyKap ^ 2 := by positivity
      linarith
    linarith
  · -- derivative bound
    refine (hder t ht hAi).trans ?_
    have h1 : B / (t + S) ^ 2 ≤ B / (S / 3) ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hts 2)
    have h2 : B / (S / 3) ^ 2 = 18 * D * (K : ℝ) ^ (-(1 / 3) : ℝ) / S ^ 2 := by rw [hB]; field_simp; ring
    have h3 : 18 * D * (K : ℝ) ^ (-(1 / 3) : ℝ) / S ^ 2 ≤
        18 * D * (K : ℝ) ^ (-(1 / 3) : ℝ) / (airyKap * (K : ℝ) ^ (2 / 3 : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hKS 2)
    have h4 : 18 * D * (K : ℝ) ^ (-(1 / 3) : ℝ) / (airyKap * (K : ℝ) ^ (2 / 3 : ℝ)) ^ 2 =
        18 * D / airyKap ^ 2 * (K : ℝ) ^ (-(5 / 3) : ℝ) := by
      rw [← hKpow2, hneg43]; field_simp
    have h5 : 18 * D / airyKap ^ 2 * (K : ℝ) ^ (-(5 / 3) : ℝ) ≤
        (18 * D / airyKap ^ 2 + 6 * D / airyKap) * (K : ℝ) ^ (-(5 / 3) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : 0 ≤ 6 * D / airyKap := by positivity
      linarith
    linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.airyEK_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyEK_tendsto

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.airyEK_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyEK_hasDerivAt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.airy_FG_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_FG_value

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.airyFK_c1_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyFK_c1_ext

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.hasDerivAt_airyRp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_airyRp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
