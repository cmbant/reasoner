module

public import FormalResearch.SignUncertainty.HankelThresholdStrict

/-!
# `gt:7.9a` (3): feasibility with prescribed sites, unconditional attainment, `0 < T_c^{+1}` (Paper I)

Source: `CFT/sign_uncertainty/paper/general_theorems.tex`, `gt:7.9a` (3), proof ("For finiteness (also with bounded
prescribed sites bounded away from zero), use the Gaussians `g_b` ... `V_b^ε = (b^{-c} g_{1/b} + ε g_b)/(1 + ε b^{-c})`
... `f = V_b^ε - 2V_B^ε + V_{2B}^ε` has zero origin value and is strictly positive on `S̄` for sufficiently large
`B > b`. Its slowest-decaying exponential `g_{1/(2B)}` has a positive coefficient, giving a strictly positive terminal
ray").

* `gaussEps c ε a = a^{-c} e^{-2π s/a} + ε e^{-2π a s}`, `gaussNorm = (1 + ε a^{-c})⁻¹ gaussEps`: the reciprocal-scale
  Gaussian eigenfunctions (`isHankelEigenfn_gaussEps`, `gaussNorm_zero`).
* `hankelFeasible_sites_nonempty`: for every real `c > 1/2`, both signs, and every set `S` of sites with
  `a ≤ s ≤ B_S` (`a > 0`), there are `T`, `f` with `IsHankelFeasible c ε T f`, `f 0 = 0` and `f s > 0` on `S`.
* `hankelAttainment_sites`: unconditional attainment with additional nonnegative sign constraints on any finite set of
  positive sites (`hankelAttainment_proved` without its feasibility hypothesis).
* `hankelT_thresholds`: `0 < T_c^{+1} < T_c^{-1}` for every real `c > 1/2`, and both thresholds are attained (the
  feasible classes are nonempty, so `T_c^{±1} < ∞`).

Not restated: the explicit lower bound `T_c^ε ≥ (Γ(c+1)/2)^{1/c}/(2π)` of the proof (only positivity is in the
statement). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.Special

/-! ### Reciprocal-scale Gaussian eigenfunctions of either sign -/

/-- `W_a^ε(s) = a^{-c} e^{-2π s/a} + ε e^{-2π a s}`. -/
noncomputable def gaussEps (c ε a s : ℝ) : ℝ := a ^ (-c) * gaussA (1 / a) s + ε * gaussA a s

/-- `V_a^ε = W_a^ε / (1 + ε a^{-c})`, normalised so that `V_a^ε(0) = ε`. -/
noncomputable def gaussNorm (c ε a s : ℝ) : ℝ := (1 + ε * a ^ (-c))⁻¹ * gaussEps c ε a s

lemma continuous_gaussEps (c ε a : ℝ) : Continuous (gaussEps c ε a) := by
  unfold gaussEps gaussA; fun_prop

/-- `W_a^ε ∈ 𝒜_c^ε` for `c > 1/2`, `a > 0`, `ε = ±1`. -/
theorem isHankelEigenfn_gaussEps {c ε a : ℝ} (hc : 1 / 2 < c) (hε : ε = 1 ∨ ε = -1) (ha : 0 < a) :
    IsHankelEigenfn c ε (gaussEps c ε a) where
  cont := (continuous_gaussEps c ε a).continuousOn
  int := by
    have hc0 : 0 < c := by linarith
    have h : IntegrableOn (fun s : ℝ => a ^ (-c) * (gaussA (1 / a) s * hankelRho0 c s) +
        ε * (gaussA a s * hankelRho0 c s)) (Ioi 0) :=
      ((integrableOn_gaussA_rho0 hc0 (one_div_pos.mpr ha)).const_mul (a ^ (-c))).add
        ((integrableOn_gaussA_rho0 hc0 ha).const_mul ε)
    refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [gaussEps]
    ring
  eigen Δ hΔ := by
    have hc0 : 0 < c := by linarith
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hi1 := integrableOn_mul_hankelKernel hc (integrableOn_gaussA_rho0 hc0 (one_div_pos.mpr ha)) Δ
    have hi2 := integrableOn_mul_hankelKernel hc (integrableOn_gaussA_rho0 hc0 ha) Δ
    have hΔ0 : 0 ≤ Δ := hΔ
    unfold besselHankelTransform
    have e : (fun s : ℝ => gaussEps c ε a s * hankelRho0 c s * hankelKernel c Δ s) = fun s =>
        a ^ (-c) * (gaussA (1 / a) s * hankelRho0 c s * hankelKernel c Δ s) +
          ε * (gaussA a s * hankelRho0 c s * hankelKernel c Δ s) := by
      funext s; simp only [gaussEps]; ring
    rw [e, integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
    have h1 := besselHankelTransform_gauss hc0 (one_div_pos.mpr ha) hΔ0
    have h2 := besselHankelTransform_gauss hc0 ha hΔ0
    unfold besselHankelTransform at h1 h2
    rw [h1, h2]
    have hpow : a ^ (-c) * (1 / a) ^ (-c) = 1 := by
      rw [one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
      have : a ^ c ≠ 0 := (Real.rpow_pos_of_pos ha c).ne'
      field_simp
    have hd : Δ / (1 / a) = a * Δ := by field_simp
    have hd' : Δ / a = 1 / a * Δ := by field_simp
    simp only [gaussEps, gaussA, hd, hd']
    have : a ^ (-c) * ((1 / a) ^ (-c) * Real.exp (-(2 * π * (a * Δ)))) =
        Real.exp (-(2 * π * (a * Δ))) := by rw [← mul_assoc, hpow, one_mul]
    rw [this]
    linear_combination (-(Real.exp (-(2 * π * (a * Δ))))) * hε2

lemma one_add_mul_rpow_pos {c ε a : ℝ} (hc : 0 < c) (hε : ε = 1 ∨ ε = -1) (ha : 1 < a) :
    0 < 1 + ε * a ^ (-c) := by
  have h1 : a ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg ha (by linarith)
  have h0 : 0 < a ^ (-c) := Real.rpow_pos_of_pos (by linarith) _
  rcases hε with rfl | rfl <;> linarith

lemma one_add_mul_rpow_le {c ε a : ℝ} (hc : 0 < c) (hε : ε = 1 ∨ ε = -1) (ha : 1 < a) :
    1 + ε * a ^ (-c) ≤ 2 := by
  have h1 : a ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg ha (by linarith)
  have h0 : 0 < a ^ (-c) := Real.rpow_pos_of_pos (by linarith) _
  rcases hε with rfl | rfl <;> linarith

theorem isHankelEigenfn_gaussNorm {c ε a : ℝ} (hc : 1 / 2 < c) (hε : ε = 1 ∨ ε = -1) (ha : 0 < a) :
    IsHankelEigenfn c ε (gaussNorm c ε a) :=
  (isHankelEigenfn_gaussEps hc hε ha).smul _

lemma gaussNorm_zero {c ε a : ℝ} (hc : 0 < c) (hε : ε = 1 ∨ ε = -1) (ha : 1 < a) :
    gaussNorm c ε a 0 = ε := by
  have hne := (one_add_mul_rpow_pos hc hε ha).ne'
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  unfold gaussNorm gaussEps gaussA
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  field_simp
  linear_combination (-(a ^ (-c))) * hε2

/-! ### Estimates for `V_a^ε` on a set of sites `a ≤ s ≤ B_S` -/

/-- Upper bound for large scales: `|V_B^ε(s)| ≤ 2 (B^{-c} + e^{-2π B a})` for `s ≥ a` once `B^{-c} ≤ 1/2`. -/
lemma gaussNorm_abs_le {c ε B a s : ℝ} (hε : ε = 1 ∨ ε = -1) (hB : 1 < B)
    (hP : B ^ (-c) ≤ 1 / 2) (ha : 0 < a) (hs : a ≤ s) :
    |gaussNorm c ε B s| ≤ 2 * (B ^ (-c) + Real.exp (-(2 * π * (B * a)))) := by
  have hP0 : 0 < B ^ (-c) := Real.rpow_pos_of_pos (by linarith) _
  have hden : 1 / 2 ≤ 1 + ε * B ^ (-c) := by rcases hε with rfl | rfl <;> linarith
  have hden0 : 0 < 1 + ε * B ^ (-c) := by linarith
  have hg1 : gaussA (1 / B) s ≤ 1 := by
    unfold gaussA
    refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ 2 * π * (1 / B * s) := by
      have := ha.trans_le hs
      positivity
    linarith
  have hg0 : 0 ≤ gaussA (1 / B) s := (Real.exp_pos _).le
  have hE : gaussA B s ≤ Real.exp (-(2 * π * (B * a))) := by
    unfold gaussA
    refine Real.exp_le_exp.mpr ?_
    have : B * a ≤ B * s := mul_le_mul_of_nonneg_left hs (by linarith)
    nlinarith [Real.pi_pos]
  have hE0 : 0 ≤ gaussA B s := (Real.exp_pos _).le
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hW : |gaussEps c ε B s| ≤ B ^ (-c) + Real.exp (-(2 * π * (B * a))) := by
    unfold gaussEps
    calc |B ^ (-c) * gaussA (1 / B) s + ε * gaussA B s|
        ≤ |B ^ (-c) * gaussA (1 / B) s| + |ε * gaussA B s| := abs_add_le _ _
      _ = B ^ (-c) * gaussA (1 / B) s + gaussA B s := by
          rw [abs_mul, abs_mul, abs_of_pos hP0, abs_of_nonneg hg0, hεabs, abs_of_nonneg hE0, one_mul]
      _ ≤ B ^ (-c) * 1 + Real.exp (-(2 * π * (B * a))) := by
          have := mul_le_mul_of_nonneg_left hg1 hP0.le
          linarith
      _ = _ := by ring
  unfold gaussNorm
  rw [abs_mul, abs_of_pos (inv_pos.mpr hden0)]
  have hinv : (1 + ε * B ^ (-c))⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hden0]; linarith
  calc (1 + ε * B ^ (-c))⁻¹ * |gaussEps c ε B s|
      ≤ 2 * (B ^ (-c) + Real.exp (-(2 * π * (B * a)))) :=
        mul_le_mul hinv hW (abs_nonneg _) (by norm_num)

/-- Lower bound on a set of sites for a large scale `b`: if `e^{-2π a b} ≤ ½ b^{-c} e^{-2π B_S / b}` then
`V_b^ε(s) ≥ ¼ b^{-c} e^{-2π B_S / b}` for `a ≤ s ≤ B_S`. -/
lemma gaussNorm_lower {c ε b a BS s : ℝ} (hc : 0 < c) (hε : ε = 1 ∨ ε = -1) (hb : 1 < b)
    (hC : Real.exp (-(2 * π * (a * b))) ≤ 1 / 2 * b ^ (-c) * Real.exp (-(2 * π * BS / b)))
    (hs : a ≤ s) (hsB : s ≤ BS) :
    1 / 4 * b ^ (-c) * Real.exp (-(2 * π * BS / b)) ≤ gaussNorm c ε b s := by
  have hP0 : 0 < b ^ (-c) := Real.rpow_pos_of_pos (by linarith) _
  have hden0 := one_add_mul_rpow_pos hc hε hb
  have hden2 := one_add_mul_rpow_le hc hε hb
  have hb0 : 0 < b := by linarith
  have hg : Real.exp (-(2 * π * BS / b)) ≤ gaussA (1 / b) s := by
    unfold gaussA
    refine Real.exp_le_exp.mpr ?_
    have : s / b ≤ BS / b := div_le_div_of_nonneg_right hsB hb0.le
    have h2 : 2 * π * BS / b = 2 * π * (BS / b) := by ring
    have h3 : 1 / b * s = s / b := by ring
    rw [h2, h3]
    nlinarith [Real.pi_pos]
  have hE : gaussA b s ≤ Real.exp (-(2 * π * (a * b))) := by
    unfold gaussA
    refine Real.exp_le_exp.mpr ?_
    have : b * a ≤ b * s := mul_le_mul_of_nonneg_left hs hb0.le
    nlinarith [Real.pi_pos]
  have hE0 : 0 ≤ gaussA b s := (Real.exp_pos _).le
  have hεE : -gaussA b s ≤ ε * gaussA b s := by rcases hε with rfl | rfl <;> linarith
  have hN : 1 / 2 * b ^ (-c) * Real.exp (-(2 * π * BS / b)) ≤ gaussEps c ε b s := by
    unfold gaussEps
    have := mul_le_mul_of_nonneg_left hg hP0.le
    linarith
  unfold gaussNorm
  have hN0 : 0 ≤ gaussEps c ε b s := le_trans (by positivity) hN
  calc 1 / 4 * b ^ (-c) * Real.exp (-(2 * π * BS / b))
      = (1 / 2) * (1 / 2 * b ^ (-c) * Real.exp (-(2 * π * BS / b))) := by ring
    _ ≤ (1 + ε * b ^ (-c))⁻¹ * (1 / 2 * b ^ (-c) * Real.exp (-(2 * π * BS / b))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) hden0]; linarith
    _ ≤ (1 + ε * b ^ (-c))⁻¹ * gaussEps c ε b s :=
        mul_le_mul_of_nonneg_left hN (inv_pos.mpr hden0).le

lemma gaussA_split (r ρ s : ℝ) :
    gaussA r s = gaussA ρ s * Real.exp (-(2 * π * ((r - ρ) * s))) := by
  unfold gaussA; rw [← Real.exp_add]; congr 1; ring

lemma tendsto_gaussA_decay {k : ℝ} (hk : 0 < k) :
    Tendsto (fun s : ℝ => Real.exp (-(2 * π * (k * s)))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun s : ℝ => 2 * π * (k * s)) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity : 0 < 2 * π * k) |>.congr (fun s => by simp only [id]; ring)
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)

/-- **`gt:7.9a` (3), nonemptiness with prescribed sites** (`general_theorems.tex`, proof of `gt:7.9a`): for every real
`c > 1/2`, either sign `ε = ±1`, and every set `S` of sites bounded and bounded away from zero (`a ≤ s ≤ B_S`,
`a > 0`), the feasible class is nonempty even with `f(0) = 0` and `f > 0` at every site: `f = V_b^ε - 2 V_B^ε +
V_{2B}^ε` for `b` large and then `B > b` large. Unconditional. -/
theorem hankelFeasible_sites_nonempty {c ε : ℝ} (hc : 1 / 2 < c) (hε : ε = 1 ∨ ε = -1)
    {S : Set ℝ} {a BS : ℝ} (ha : 0 < a) (hS : ∀ s ∈ S, a ≤ s ∧ s ≤ BS) :
    ∃ (T : ℝ) (f : ℝ → ℝ), IsHankelFeasible c ε T f ∧ f 0 = 0 ∧ ∀ s ∈ S, 0 < f s := by
  have hc0 : 0 < c := by linarith
  -- the large scale `b`
  have hQ : Tendsto (fun b : ℝ => 2 * (b ^ c * Real.exp (-(2 * π * a) * b)) * Real.exp (2 * π * BS / b))
      atTop (𝓝 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero c (2 * π * a) (by positivity)
    have h2 : Tendsto (fun b : ℝ => Real.exp (2 * π * BS / b)) atTop (𝓝 1) := by
      have : Tendsto (fun b : ℝ => 2 * π * BS / b) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have := (Real.continuous_exp.tendsto 0).comp this
      rwa [Function.comp_def, Real.exp_zero] at this
    simpa using (h1.const_mul 2).mul h2
  obtain ⟨b, hqb, hb⟩ := ((hQ.eventually (gt_mem_nhds one_pos)).and (eventually_gt_atTop (1 : ℝ))).exists
  have hb0 : 0 < b := by linarith
  have hC : Real.exp (-(2 * π * (a * b))) ≤ 1 / 2 * b ^ (-c) * Real.exp (-(2 * π * BS / b)) := by
    have hY : 0 < b ^ c := Real.rpow_pos_of_pos hb0 _
    have hX : 0 < Real.exp (2 * π * BS / b) := Real.exp_pos _
    have hE : Real.exp (-(2 * π * a) * b) = Real.exp (-(2 * π * (a * b))) := by congr 1; ring
    rw [hE] at hqb
    have hneg : Real.exp (-(2 * π * BS / b)) = (Real.exp (2 * π * BS / b))⁻¹ := by
      rw [← Real.exp_neg]
    rw [hneg, Real.rpow_neg hb0.le, show 1 / 2 * (b ^ c)⁻¹ * (Real.exp (2 * π * BS / b))⁻¹ =
      1 / 2 / (b ^ c * Real.exp (2 * π * BS / b)) by field_simp, le_div_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (-(2 * π * (a * b)))]
  set m : ℝ := 1 / 4 * b ^ (-c) * Real.exp (-(2 * π * BS / b)) with hm
  have hm0 : 0 < m := by
    have : 0 < b ^ (-c) := Real.rpow_pos_of_pos hb0 _
    positivity
  -- the larger scale `B`
  have hδ : Tendsto (fun B : ℝ => 6 * (B ^ (-c) + Real.exp (-(2 * π * (B * a))))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun B : ℝ => B ^ (-c)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hc0
    have h2 : Tendsto (fun B : ℝ => Real.exp (-(2 * π * (B * a)))) atTop (𝓝 0) := by
      have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (2 * π * a) (by positivity)
      simp only [Real.rpow_zero, one_mul] at this
      refine this.congr (fun B => ?_); congr 1; ring
    simpa using (h1.add h2).const_mul 6
  have hP : Tendsto (fun B : ℝ => B ^ (-c)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hc0
  obtain ⟨B, hBm, hBb, hBP⟩ := ((hδ.eventually (gt_mem_nhds hm0)).and
    ((eventually_gt_atTop b).and (hP.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))).exists
  have hB1 : 1 < B := by linarith
  have hB0 : 0 < B := by linarith
  have h2B1 : 1 < 2 * B := by linarith
  have hP2B : (2 * B) ^ (-c) ≤ B ^ (-c) := by
    rw [Real.mul_rpow (by norm_num) hB0.le]
    have h2 : (2 : ℝ) ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have : 0 < B ^ (-c) := Real.rpow_pos_of_pos hB0 _
    nlinarith
  -- the function
  set f : ℝ → ℝ := fun s => gaussNorm c ε b s - ((2 : ℝ) * gaussNorm c ε B s - gaussNorm c ε (2 * B) s) with hf
  have hfeig : IsHankelEigenfn c ε f :=
    IsHankelEigenfn.sub_of_hc hc (isHankelEigenfn_gaussNorm hc hε hb0)
      (IsHankelEigenfn.sub_of_hc hc ((isHankelEigenfn_gaussNorm hc hε hB0).smul 2)
        (isHankelEigenfn_gaussNorm hc hε (by linarith)))
  have hf0 : f 0 = 0 := by
    simp only [hf, gaussNorm_zero hc0 hε hb, gaussNorm_zero hc0 hε hB1, gaussNorm_zero hc0 hε h2B1]
    ring
  have hfS : ∀ s ∈ S, 0 < f s := by
    intro s hs
    obtain ⟨has, hsB⟩ := hS s hs
    have hl := gaussNorm_lower hc0 hε hb hC has hsB
    have hB' := gaussNorm_abs_le (c := c) (ε := ε) (s := s) hε hB1 (by linarith) ha has
    have h2' := gaussNorm_abs_le (c := c) (ε := ε) (s := s) hε h2B1 (by linarith) ha has
    have hexp : Real.exp (-(2 * π * (2 * B * a))) ≤ Real.exp (-(2 * π * (B * a))) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [Real.pi_pos, mul_pos hB0 ha]
    rw [abs_le] at hB' h2'
    simp only [hf]
    nlinarith [hB'.1, hB'.2, h2'.1, h2'.2]
  -- the terminal ray: the slowest exponential is `g_{1/(2B)}`
  set ρ : ℝ := 1 / (2 * B) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hlamb := one_add_mul_rpow_pos hc0 hε hb
  have hlamB := one_add_mul_rpow_pos hc0 hε hB1
  have hlam2B := one_add_mul_rpow_pos hc0 hε h2B1
  set h : ℝ → ℝ := fun s =>
    (1 + ε * b ^ (-c))⁻¹ * (b ^ (-c) * Real.exp (-(2 * π * ((1 / b - ρ) * s))) +
        ε * Real.exp (-(2 * π * ((b - ρ) * s)))) -
      (2 * ((1 + ε * B ^ (-c))⁻¹ * (B ^ (-c) * Real.exp (-(2 * π * ((1 / B - ρ) * s))) +
        ε * Real.exp (-(2 * π * ((B - ρ) * s))))) -
       (1 + ε * (2 * B) ^ (-c))⁻¹ * ((2 * B) ^ (-c) +
        ε * Real.exp (-(2 * π * ((2 * B - ρ) * s))))) with hh
  have hfh : ∀ s, f s = gaussA ρ s * h s := by
    intro s
    have e1 := gaussA_split (1 / b) ρ s
    have e2 := gaussA_split b ρ s
    have e3 := gaussA_split (1 / B) ρ s
    have e4 := gaussA_split B ρ s
    have e5 := gaussA_split (2 * B) ρ s
    simp only [hf, hh, gaussNorm, gaussEps]
    rw [e1, e2, e3, e4, e5]
    ring
  have hk : ∀ r : ℝ, ρ < r → Tendsto (fun s : ℝ => Real.exp (-(2 * π * ((r - ρ) * s)))) atTop (𝓝 0) :=
    fun r hr => tendsto_gaussA_decay (sub_pos.mpr hr)
  have hρb : ρ < 1 / b := by
    rw [hρ]; apply one_div_lt_one_div_of_lt hb0; linarith
  have hρb' : ρ < b := by
    have : ρ < 1 := by rw [hρ, div_lt_one (by positivity)]; linarith
    linarith
  have hρB : ρ < 1 / B := by
    rw [hρ]; apply one_div_lt_one_div_of_lt hB0; linarith
  have hρB' : ρ < B := by
    have : ρ < 1 := by rw [hρ, div_lt_one (by positivity)]; linarith
    linarith
  have hρ2B : ρ < 2 * B := by
    have : ρ < 1 := by rw [hρ, div_lt_one (by positivity)]; linarith
    linarith
  have hlim : Tendsto h atTop (𝓝 ((1 + ε * (2 * B) ^ (-c))⁻¹ * (2 * B) ^ (-c))) := by
    have t1 := hk _ hρb
    have t2 := hk _ hρb'
    have t3 := hk _ hρB
    have t4 := hk _ hρB'
    have t5 := hk _ hρ2B
    have := ((((t1.const_mul (b ^ (-c))).add (t2.const_mul ε)).const_mul (1 + ε * b ^ (-c))⁻¹).sub
      ((((t3.const_mul (B ^ (-c))).add (t4.const_mul ε)).const_mul (1 + ε * B ^ (-c))⁻¹).const_mul 2
        |>.sub (((tendsto_const_nhds (x := (2 * B) ^ (-c))).add (t5.const_mul ε)).const_mul
          (1 + ε * (2 * B) ^ (-c))⁻¹)))
    simpa only [mul_zero, add_zero, zero_sub, sub_neg_eq_add, zero_add, sub_zero] using this
  have hL : 0 < (1 + ε * (2 * B) ^ (-c))⁻¹ * (2 * B) ^ (-c) :=
    mul_pos (inv_pos.mpr hlam2B) (Real.rpow_pos_of_pos (by linarith) _)
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds hL))
  have hpos : ∀ s ≥ max X 0, 0 < f s := fun s hs => by
    rw [hfh s]
    exact mul_pos (Real.exp_pos _) (hX s (le_trans (le_max_left _ _) hs))
  have hX0 := le_max_right X 0
  exact ⟨max X 0, f, ⟨hfeig, ⟨max X 0 + 1, mem_Ici.mpr (by linarith),
    (hpos _ (by linarith)).ne'⟩, by rw [hf0]; norm_num, fun Δ hΔ => (hpos Δ hΔ).le⟩, hf0, hfS⟩

/-- `hfeas_ex` of `hankelAttainment_proved` holds for every finite set of positive sites. -/
theorem hankelFeasible_finsetSites_nonempty {c ε : ℝ} (hc : 1 / 2 < c) (hε : ε = 1 ∨ ε = -1)
    (sites : Finset ℝ) (hsites : ∀ s ∈ sites, 0 < s) :
    ∃ (T : ℝ) (f : ℝ → ℝ), IsHankelFeasible c ε T f ∧ f 0 = 0 ∧ ∀ s ∈ sites, 0 < f s := by
  obtain ⟨a, ha, BS, hab⟩ : ∃ a : ℝ, 0 < a ∧ ∃ BS : ℝ, ∀ s ∈ sites, a ≤ s ∧ s ≤ BS := by
    rcases sites.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, 1, by simp [h]⟩
    · exact ⟨sites.min' h, hsites _ (Finset.min'_mem _ _), sites.max' h,
        fun s hs => ⟨Finset.min'_le _ _ hs, Finset.le_max' _ _ hs⟩⟩
  exact hankelFeasible_sites_nonempty hc hε (S := (sites : Set ℝ)) ha
    (fun s hs => hab s (Finset.mem_coe.mp hs))

/-- **`gt:7.9a` (3), attainment with additional sign constraints** (unconditional): for every real `c > 1/2`, either
sign, and every finite set `sites` of positive points, the infimum of the feasible thresholds `T` with `f ≥ 0` on
`sites` is attained (`hankelAttainment_proved` with its feasibility hypothesis discharged by
`hankelFeasible_finsetSites_nonempty`). -/
theorem hankelAttainment_sites {c ε : ℝ} (hc : 1 / 2 < c) (hε : ε = 1 ∨ ε = -1)
    (sites : Finset ℝ) (hsites : ∀ s ∈ sites, 0 < s) :
    ∃ (T : ℝ) (f : ℝ → ℝ), IsHankelSiteMinimizer c ε sites T f := by
  obtain ⟨T, f, hf, -, hpos⟩ := hankelFeasible_finsetSites_nonempty hc hε sites hsites
  exact hankelAttainment_proved c hc ε hε sites hsites ⟨T, f, hf, fun s hs => (hpos s hs).le⟩

/-- **`gt:7.9a` (3), the thresholds** (`general_theorems.tex`): for every real `c > 1/2`, both thresholds are attained
(`IsLeast`, so the feasible classes are nonempty and `T_c^{±1} < ∞`), and `0 < T_c^{+1} < T_c^{-1}`. Unconditional. -/
theorem hankelT_thresholds {c : ℝ} (hc : 1 / 2 < c) :
    0 < hankelT 1 c ∧ hankelT 1 c < hankelT (-1) c ∧
    IsLeast {T : ℝ | ∃ f, IsHankelFeasible c 1 T f} (hankelT 1 c) ∧
    IsLeast {T : ℝ | ∃ f, IsHankelFeasible c (-1) T f} (hankelT (-1) c) := by
  have hc0 : 0 < c := by linarith
  have hleast : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      ∃ Tm : ℝ, IsLeast {T : ℝ | ∃ f, IsHankelFeasible c ε T f} Tm ∧ 0 < Tm := fun ε hε => by
    obtain ⟨Tm, fm, hmin⟩ := hankelAttainment_sites hc hε ∅ (by simp)
    refine ⟨Tm, ⟨⟨fm, hmin.feasible⟩, fun T ⟨f, hf⟩ => hmin.least T f hf (by simp)⟩, ?_⟩
    set K : HankelKernelData c := hankelKernelData hc
    exact feasible_threshold_pos hc0 ((K.isFeasible_iff rfl _ _ _).mpr hmin.feasible)
  obtain ⟨Tp, hp, hTp⟩ := hleast 1 (Or.inl rfl)
  obtain ⟨Tn, hn, hTn⟩ := hleast (-1) (Or.inr rfl)
  have ep : hankelT 1 c = Tp := by unfold hankelT; exact hp.csInf_eq
  have en : hankelT (-1) c = Tn := by unfold hankelT; exact hn.csInf_eq
  exact ⟨by rw [ep]; exact hTp, hankelT_pos_lt_neg hc, by rw [ep]; exact hp, by rw [en]; exact hn⟩

/-- info: 'FormalResearch.SignUncertainty.hankelFeasible_sites_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hankelFeasible_sites_nonempty

/-- info: 'FormalResearch.SignUncertainty.hankelAttainment_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hankelAttainment_sites

/-- info: 'FormalResearch.SignUncertainty.hankelT_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hankelT_thresholds

end FormalResearch.SignUncertainty
