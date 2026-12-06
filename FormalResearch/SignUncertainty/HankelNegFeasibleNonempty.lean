module

public import FormalResearch.SignUncertainty.HankelBesselLaguerre
public import FormalResearch.SignUncertainty.RadialCompactness

/-!
# The `(-1)`-feasible Hankel class is nonempty for every real `c > 1/2` (`gt:7.9a` (3))

Source: `general_theorems.tex`, proof of `gt:7.9a` (3) ("for finiteness ... use the Gaussians `g_b` ... With no sites, the
two-term difference `V_B^{-1} - V_b^{-1}` for `B > b > 1` already suffices for the negative sign").

* `besselHankelTransform_comp_mul`: `𝓗_c[f(b ·)](Δ) = b^{-c} 𝓗_c[f](Δ/b)` for `b > 0`.
* `besselHankelTransform_gauss`: `𝓗_c[e^{-2π a ·}](Δ) = a^{-c} e^{-2πΔ/a}` for `a > 0`, `Δ ≥ 0`, `c > 0`.
* `isHankelEigenfn_gaussOdd`: `u_a = a^{-c} e^{-2π s/a} - e^{-2π a s} ∈ 𝒜_c^{-1}` for `c > 1/2`, `a > 0`.
* `hankelFeasible_neg_nonempty`: for every real `c > 1/2` there are `T` and `f` with `IsHankelFeasible c (-1) T f`
  and `f 0 = 0`: `f = (1 - 2^{-c}) u_4 - (1 - 4^{-c}) u_2`.

Axioms: `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.Special

lemma hankelRho0_mul_of_nonneg {c b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) :
    hankelRho0 c (b * s) = b ^ (c - 1) * hankelRho0 c s := by
  unfold hankelRho0
  rw [Real.mul_rpow hb.le hs]
  ring

/-- Dilation: `𝓗_c[f(b ·)](Δ) = b^{-c} 𝓗_c[f](Δ/b)` for `b > 0`. -/
theorem besselHankelTransform_comp_mul {c b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) (Δ : ℝ) :
    besselHankelTransform c (fun s => f (b * s)) Δ = b ^ (-c) * besselHankelTransform c f (Δ / b) := by
  unfold besselHankelTransform
  set g : ℝ → ℝ := fun t => f t * hankelRho0 c t * hankelKernel c (Δ / b) t with hg
  have hpow : b ^ (1 - c) * b ^ (c - 1) = 1 := by
    rw [← Real.rpow_add hb]; simp
  have h1 : ∀ s ∈ Ioi (0 : ℝ), f (b * s) * hankelRho0 c s * hankelKernel c Δ s = b ^ (1 - c) * g (b * s) := by
    intro s hs
    have hs' : 0 ≤ s := le_of_lt hs
    have hk : hankelKernel c Δ s = hankelKernel c (Δ / b) (b * s) := by
      unfold hankelKernel
      congr 1
      field_simp
    simp only [hg]
    rw [hankelRho0_mul_of_nonneg hb hs', ← hk]
    calc f (b * s) * hankelRho0 c s * hankelKernel c Δ s
        = (b ^ (1 - c) * b ^ (c - 1)) * (f (b * s) * hankelRho0 c s * hankelKernel c Δ s) := by
          rw [hpow, one_mul]
      _ = _ := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
    integral_comp_mul_left_Ioi g 0 hb, mul_zero, smul_eq_mul]
  have h2 : b ^ (1 - c) = b * b ^ (-c) := by
    rw [show 1 - c = 1 + -c by ring, Real.rpow_add hb, Real.rpow_one]
  rw [h2]
  field_simp

/-- The Gaussian `s ↦ e^{-2π a s}`. -/
noncomputable def gaussA (a s : ℝ) : ℝ := Real.exp (-(2 * π * (a * s)))

lemma integrableOn_gaussA_rho0 {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    IntegrableOn (fun s => gaussA a s * hankelRho0 c s) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun t : ℝ => Real.exp (-(2 * π * t)) * hankelRho0 c t) 0 ha).mpr
    (by rw [mul_zero]; exact integrableOn_exp_rho0 hc)
  have h' : IntegrableOn (fun x : ℝ => a ^ (1 - c) * (Real.exp (-(2 * π * (a * x))) * hankelRho0 c (a * x)))
      (Ioi 0) := h.const_mul (a ^ (1 - c))
  refine h'.congr_fun (fun s hs => ?_) measurableSet_Ioi
  have hs' : 0 ≤ s := le_of_lt hs
  have hpow : a ^ (1 - c) * a ^ (c - 1) = 1 := by
    rw [← Real.rpow_add ha]; simp
  simp only [gaussA]
  rw [hankelRho0_mul_of_nonneg ha hs']
  calc a ^ (1 - c) * (Real.exp (-(2 * π * (a * s))) * (a ^ (c - 1) * hankelRho0 c s))
      = (a ^ (1 - c) * a ^ (c - 1)) * (Real.exp (-(2 * π * (a * s))) * hankelRho0 c s) := by ring
    _ = _ := by rw [hpow, one_mul]

/-- `𝓗_c[e^{-2π a ·}](Δ) = a^{-c} e^{-2πΔ/a}` for `c > 0`, `a > 0`, `Δ ≥ 0`. -/
theorem besselHankelTransform_gauss {c a : ℝ} (hc : 0 < c) (ha : 0 < a) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    besselHankelTransform c (gaussA a) Δ = a ^ (-c) * Real.exp (-(2 * π * (Δ / a))) := by
  have this : besselHankelTransform c (gaussA a) Δ =
      a ^ (-c) * besselHankelTransform c (fun s => Real.exp (-(2 * π * s))) (Δ / a) :=
    besselHankelTransform_comp_mul (c := c) ha (fun s => Real.exp (-(2 * π * s))) Δ
  rw [this, besselHankelTransform_exp hc (div_nonneg hΔ ha.le)]

/-- `u_a(s) = a^{-c} e^{-2π s/a} - e^{-2π a s}`. -/
noncomputable def gaussOdd (c a s : ℝ) : ℝ := a ^ (-c) * gaussA (1 / a) s - gaussA a s

lemma continuous_gaussOdd (c a : ℝ) : Continuous (gaussOdd c a) := by
  unfold gaussOdd gaussA
  fun_prop

/-- `u_a ∈ 𝒜_c^{-1}` for `c > 1/2`, `a > 0`. -/
theorem isHankelEigenfn_gaussOdd {c a : ℝ} (hc : 1 / 2 < c) (ha : 0 < a) :
    IsHankelEigenfn c (-1) (gaussOdd c a) where
  cont := (continuous_gaussOdd c a).continuousOn
  int := by
    have hc0 : 0 < c := by linarith
    have h : IntegrableOn (fun s : ℝ => a ^ (-c) * (gaussA (1 / a) s * hankelRho0 c s) -
        gaussA a s * hankelRho0 c s) (Ioi 0) :=
      ((integrableOn_gaussA_rho0 hc0 (one_div_pos.mpr ha)).const_mul (a ^ (-c))).sub
        (integrableOn_gaussA_rho0 hc0 ha)
    refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [gaussOdd]
    ring
  eigen Δ hΔ := by
    have hc0 : 0 < c := by linarith
    have hi1 := integrableOn_mul_hankelKernel hc (integrableOn_gaussA_rho0 hc0 (one_div_pos.mpr ha)) Δ
    have hi2 := integrableOn_mul_hankelKernel hc (integrableOn_gaussA_rho0 hc0 ha) Δ
    have hΔ0 : 0 ≤ Δ := hΔ
    unfold besselHankelTransform
    have e : (fun s : ℝ => gaussOdd c a s * hankelRho0 c s * hankelKernel c Δ s) = fun s =>
        a ^ (-c) * (gaussA (1 / a) s * hankelRho0 c s * hankelKernel c Δ s) -
          gaussA a s * hankelRho0 c s * hankelKernel c Δ s := by
      funext s; simp only [gaussOdd]; ring
    rw [e, integral_sub (hi1.const_mul _) hi2, integral_const_mul]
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
    simp only [gaussOdd, gaussA, hd, hd']
    have : a ^ (-c) * ((1 / a) ^ (-c) * Real.exp (-(2 * π * (a * Δ)))) =
        Real.exp (-(2 * π * (a * Δ))) := by rw [← mul_assoc, hpow, one_mul]
    rw [this]
    ring

lemma IsHankelEigenfn.sub_of_hc {c ε : ℝ} (hc : 1 / 2 < c) {f g : ℝ → ℝ} (hf : IsHankelEigenfn c ε f)
    (hg : IsHankelEigenfn c ε g) : IsHankelEigenfn c ε (fun s => f s - g s) where
  cont := hf.cont.sub hg.cont
  int := by
    refine (hf.int.sub hg.int).congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    ring
  eigen Δ hΔ := by
    have hi1 := integrableOn_mul_hankelKernel hc hf.int Δ
    have hi2 := integrableOn_mul_hankelKernel hc hg.int Δ
    have h1 := hf.eigen Δ hΔ
    have h2 := hg.eigen Δ hΔ
    unfold besselHankelTransform at h1 h2 ⊢
    have e : (fun s : ℝ => (f s - g s) * hankelRho0 c s * hankelKernel c Δ s) = fun s =>
        f s * hankelRho0 c s * hankelKernel c Δ s - g s * hankelRho0 c s * hankelKernel c Δ s := by
      funext s; ring
    rw [e, integral_sub hi1 hi2, h1, h2]
    ring

/-- The `(-1)`-feasible class is nonempty for every real `c > 1/2`, even with `f(0) = 0`:
`f = (1 - 2^{-c}) u_4 - (1 - 4^{-c}) u_2` (`gt:7.9a` (3), the two-term difference of reciprocal-scale Gaussians). -/
theorem hankelFeasible_neg_nonempty {c : ℝ} (hc : 1 / 2 < c) :
    ∃ (T : ℝ) (f : ℝ → ℝ), IsHankelFeasible c (-1) T f ∧ f 0 = 0 := by
  have hc0 : 0 < c := by linarith
  set α : ℝ := 1 - (2 : ℝ) ^ (-c) with hα
  set β : ℝ := 1 - (4 : ℝ) ^ (-c) with hβ
  set p4 : ℝ := (4 : ℝ) ^ (-c) with hp4
  set p2 : ℝ := (2 : ℝ) ^ (-c) with hp2
  have hp2lt : p2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hp4pos : 0 < p4 := Real.rpow_pos_of_pos (by norm_num) _
  have hαpos : 0 < α := by rw [hα]; linarith
  set f : ℝ → ℝ := fun s => α * gaussOdd c 4 s - β * gaussOdd c 2 s with hf
  have hfeig : IsHankelEigenfn c (-1) f :=
    IsHankelEigenfn.sub_of_hc hc ((isHankelEigenfn_gaussOdd hc (by norm_num : (0 : ℝ) < 4)).smul α)
      ((isHankelEigenfn_gaussOdd hc (by norm_num : (0 : ℝ) < 2)).smul β)
  have hf0 : f 0 = 0 := by
    simp only [hf, gaussOdd, gaussA, mul_zero]
    rw [hα, hβ]
    ring
  -- tail: `f s = e^{-2π s/4} h(s)` with `h(s) → α 4^{-c} > 0`
  have hdecay : ∀ k : ℝ, 0 < k → Tendsto (fun s : ℝ => Real.exp (-(2 * π * (k * s)))) atTop (𝓝 0) := by
    intro k hk
    have hlin : Tendsto (fun s : ℝ => 2 * π * (k * s)) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity : 0 < 2 * π * k) |>.congr (fun s => by simp only [id]; ring)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
  set h : ℝ → ℝ := fun s => α * p4 - α * Real.exp (-(2 * π * (15 / 4 * s)))
      - β * p2 * Real.exp (-(2 * π * (1 / 4 * s))) + β * Real.exp (-(2 * π * (7 / 4 * s))) with hh
  have hfh : ∀ s, f s = Real.exp (-(2 * π * (1 / 4 * s))) * h s := by
    intro s
    simp only [hf, hh, gaussOdd, gaussA, hp4, hp2]
    have e1 : Real.exp (-(2 * π * (4 * s))) = Real.exp (-(2 * π * (1 / 4 * s))) *
        Real.exp (-(2 * π * (15 / 4 * s))) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(2 * π * (1 / 2 * s))) = Real.exp (-(2 * π * (1 / 4 * s))) *
        Real.exp (-(2 * π * (1 / 4 * s))) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-(2 * π * (2 * s))) = Real.exp (-(2 * π * (1 / 4 * s))) *
        Real.exp (-(2 * π * (7 / 4 * s))) := by
      rw [← Real.exp_add]; congr 1; ring
    have e4 : Real.exp (-(2 * π * (1 / (4 : ℝ) * s))) = Real.exp (-(2 * π * (1 / 4 * s))) := rfl
    rw [e1, e2, e3]
    ring
  have hhlim : Tendsto h atTop (𝓝 (α * p4)) := by
    have t1 := hdecay (15 / 4) (by norm_num)
    have t2 := hdecay (1 / 4) (by norm_num)
    have t3 := hdecay (7 / 4) (by norm_num)
    have := (((tendsto_const_nhds (x := α * p4)).sub (t1.const_mul α)).sub
      ((t2.const_mul (β * p2)))).add (t3.const_mul β)
    simpa only [mul_zero, sub_zero, add_zero] using this
  have hevent : ∀ᶠ s in atTop, 0 < h s :=
    hhlim.eventually (lt_mem_nhds (by positivity : 0 < α * p4)) |>.mono fun s hs => hs
  obtain ⟨X, hX⟩ := eventually_atTop.mp hevent
  have hpos : ∀ s ≥ max X 0, 0 < f s := fun s hs => by
    rw [hfh s]
    exact mul_pos (Real.exp_pos _) (hX s (le_trans (le_max_left _ _) hs))
  refine ⟨max X 0, f, ⟨hfeig, ⟨max X 0 + 1, ?_, (hpos _ (by linarith [le_max_right X 0])).ne'⟩, ?_, ?_⟩, hf0⟩
  · exact mem_Ici.mpr (by linarith [le_max_right X 0])
  · rw [hf0]; norm_num
  · intro Δ hΔ
    exact (hpos Δ hΔ).le

/-- info: 'FormalResearch.SignUncertainty.hankelFeasible_neg_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hankelFeasible_neg_nonempty

end FormalResearch.SignUncertainty
