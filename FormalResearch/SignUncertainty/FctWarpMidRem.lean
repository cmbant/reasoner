/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctInnerSymbolsA
public import FormalResearch.SignUncertainty.FctCuspEdgeIbp
public import FormalResearch.Analysis.VanDerCorput
public import FormalResearch.CohnElkies.DualPhaseAndO3

/-!
# Middle band: the oscillatory Newton-remainder estimate (`fct:warp-mid`, `fct:newton-rem`)

Leaf module for `fct:warp-asymp` (2) (middle band `L ∈ [Sw * c^{-2/3}, 3 * δ_L]`).  After the Bleistein
two-point fit `μ - M₀ = (u² - 4v) · (Newton remainder)` (`FctWarpMidNewton`), the remainder
contributes to `𝒮_{-v}` an oscillatory integral against the Airy phase `ψ(u) = -v u + u³/12`
with stationary point `u₀ = 2 √v`.  This module proves the amplitude-independent estimate:

* `mid_newton_rem`: let `H ∈ C³((0,∞))` with `‖H^{(r)}(u)‖ ≤ D u^{σ-r} max(u,u₀)^p` (`r ≤ 3`,
  `σ ∈ {1/2, 3/2}`, `p ≥ 0`) and `H = 0` on `[U, ∞)`.  If `u^{-1/2} κ = (u² - 4v) H` on `(0,∞)`, then
  the Abel limit `𝒮_{-v}[κ]` exists and
  `‖𝒮_{-v}[κ]‖ ≤ C D (u₀^{p+σ-3/2} + (U+1)^{p+σ-6})` (`C = C(p,σ)`, `p + σ ≠ 6`).

The proof is: no regulator (`H` has compact support); one exact integration by parts turns
`(u² - 4v) H` into `-4i H'` (with the endpoint `u = 1/v`); then absolute integration on
`[0, 1/v]`, two (pointwise-bounded) IBP steps on `[1/v, 3u₀/4]`, van der Corput on
`[3u₀/4, 1.05 u₀]` and three IBP steps on `[1.05 u₀, U + 1]`, via `ibpStep`
(`FctCuspEdgeIbp`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctSymA FormalResearch.SignUncertainty.FctCuspEdge
open FormalResearch.Analysis FormalResearch.CohnElkies

namespace FormalResearch.SignUncertainty
namespace MidRem

/-! ### 1. The phase `φ(u) = v u - u³/12` -/

/-- `exp (I φ(u)) = exp (-I (û u + u³/12))` at `û = -v`. -/
noncomputable def ph (v : ℝ) : ℝ → ℝ := fun u => v * u - u ^ 3 / 12

lemma hasDerivAt_ph (v u : ℝ) : HasDerivAt (ph v) (v - u ^ 2 / 4) u := by
  unfold ph
  have h1 : HasDerivAt (fun x : ℝ => v * x) v u := by
    simpa using (hasDerivAt_id u).const_mul v
  have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / 12) (u ^ 2 / 4) u := by
    have := (hasDerivAt_pow 3 u).div_const 12
    convert this using 1
    norm_num; ring
  exact h1.sub h2

lemma deriv_ph (v : ℝ) : deriv (ph v) = fun u => v - u ^ 2 / 4 :=
  funext fun u => (hasDerivAt_ph v u).deriv

lemma iter2_ph (v : ℝ) : iteratedDeriv 2 (ph v) = fun u => -u / 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_ph]
  funext u
  have : HasDerivAt (fun u : ℝ => v - u ^ 2 / 4) (-u / 2) u := by
    have h := (hasDerivAt_pow 2 u).div_const 4
    have h' := (hasDerivAt_const u v).sub h
    convert h' using 1
    norm_num; ring
  exact this.deriv

lemma iter3_ph (v : ℝ) : iteratedDeriv 3 (ph v) = fun _ => -(1 / 2 : ℝ) := by
  rw [iteratedDeriv_succ, iter2_ph]
  funext u
  have : HasDerivAt (fun u : ℝ => -u / 2) (-(1 / 2 : ℝ)) u := by
    have h := ((hasDerivAt_id u).neg).div_const 2
    convert h using 1
    · funext x; simp
    · norm_num
  exact this.deriv

lemma iter4_ph (v : ℝ) : iteratedDeriv 4 (ph v) = fun _ => (0 : ℝ) := by
  rw [iteratedDeriv_succ, iter3_ph]
  funext u
  simp

lemma contDiff_ph (v : ℝ) : ContDiff ℝ 4 (ph v) := by
  unfold ph; fun_prop

lemma norm_expI (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

lemma bdry_norm (v x : ℝ) (z : ℂ) :
    ‖Complex.exp (Complex.I * (ph v x : ℂ)) * (z / (Complex.I * ((deriv (ph v) x : ℝ) : ℂ)))‖ =
      ‖z‖ / |v - x ^ 2 / 4| := by
  rw [norm_mul, norm_expI, one_mul, norm_div, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, deriv_ph]

/-! ### 2. Comparison of powers on `[α u₀, β u₀]` -/

lemma rpow_scale_le {u u₀ α β s : ℝ} (hα : 0 < α) (hu₀ : 0 < u₀) (hu1 : α * u₀ ≤ u)
    (hu2 : u ≤ β * u₀) : u ^ s ≤ max (α ^ s) (β ^ s) * u₀ ^ s := by
  have hu : 0 < u := lt_of_lt_of_le (mul_pos hα hu₀) hu1
  have h1 : α ≤ u / u₀ := by rw [le_div_iff₀ hu₀]; exact hu1
  have h2 : u / u₀ ≤ β := by rw [div_le_iff₀ hu₀]; exact hu2
  have h3 : u ^ s = (u / u₀) ^ s * u₀ ^ s := by
    rw [← Real.mul_rpow (div_nonneg hu.le hu₀.le) hu₀.le, div_mul_cancel₀ _ hu₀.ne']
  rw [h3]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu₀.le _)
  rcases le_total 0 s with hs | hs
  · exact (Real.rpow_le_rpow (by positivity) h2 hs).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hα h1 hs).trans (le_max_left _ _)

/-! ### 3. Exact integration by parts: `(u² - 4v) H e^{iφ} → -4i H' e^{iφ}` -/

lemma step1_ibp {v a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {H : ℝ → ℂ}
    (hH : ContDiffOn ℝ 1 H (Ioi 0)) :
    ∫ u in a..b, ((u ^ 2 - 4 * v : ℝ) : ℂ) * H u * Complex.exp (Complex.I * (ph v u : ℂ)) =
      4 * Complex.I * (H b * Complex.exp (Complex.I * (ph v b : ℂ)) -
        H a * Complex.exp (Complex.I * (ph v a : ℂ))) -
      4 * Complex.I * ∫ u in a..b, deriv H u * Complex.exp (Complex.I * (ph v u : ℂ)) := by
  have hsub : uIcc a b ⊆ Ioi 0 := by
    rw [uIcc_of_le hab]; exact fun x hx => lt_of_lt_of_le ha hx.1
  have hHd : ∀ x ∈ uIcc a b, HasDerivAt H (deriv H x) x := fun x hx =>
    ((hH.differentiableOn one_ne_zero x (hsub hx)).differentiableAt
      (isOpen_Ioi.mem_nhds (hsub hx))).hasDerivAt
  have hvd : ∀ x ∈ uIcc a b, HasDerivAt (fun u => Complex.exp (Complex.I * (ph v u : ℂ)))
      (Complex.exp (Complex.I * (ph v x : ℂ)) * (Complex.I * ((v - x ^ 2 / 4 : ℝ) : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t => Complex.I * (ph v t : ℂ))
        (Complex.I * ((v - x ^ 2 / 4 : ℝ) : ℂ)) x := ((hasDerivAt_ph v x).ofReal_comp).const_mul _
    exact h1.cexp
  have hderiv_cont : ContinuousOn (deriv H) (Ioi 0) :=
    (hH.derivWithin isOpen_Ioi.uniqueDiffOn (m := 0) (by norm_num)).continuousOn.congr
      fun t ht => (derivWithin_of_isOpen isOpen_Ioi ht).symm
  have hHc : ContinuousOn H (Ioi 0) := hH.continuousOn
  have hci : IntervalIntegrable (deriv H) volume a b := (hderiv_cont.mono hsub).intervalIntegrable
  have hexp_cont : Continuous (fun x : ℝ => Complex.exp (Complex.I * (ph v x : ℂ))) := by
    have : Continuous (ph v) := (contDiff_ph v).continuous
    fun_prop
  have hv'i : IntervalIntegrable (fun x => Complex.exp (Complex.I * (ph v x : ℂ)) *
      (Complex.I * ((v - x ^ 2 / 4 : ℝ) : ℂ))) volume a b := by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hHd hvd hci hv'i
  have hL : ∫ u in a..b, ((u ^ 2 - 4 * v : ℝ) : ℂ) * H u * Complex.exp (Complex.I * (ph v u : ℂ)) =
      4 * Complex.I * ∫ u in a..b, H u * (Complex.exp (Complex.I * (ph v u : ℂ)) *
        (Complex.I * ((v - u ^ 2 / 4 : ℝ) : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hL, hibp]
  ring


/-! ### 4. Existence of the Abel limit for compactly supported amplitudes -/

lemma fctW_zero (v u : ℝ) : fctW (-v) 0 u = Complex.I * (ph v u : ℂ) := by
  unfold fctW ph
  push_cast
  ring

/-- `fctSEps (-v) ε κ → e^{-iπ/4} ∫₀^W (u² - 4v) H e^{iφ}` when `u^{-1/2} κ = (u² - 4v) H` and `H`
vanishes on `[W, ∞)`; no regulator is needed. -/
lemma mid_limit {v W B0 : ℝ} (_hW : 0 < W) {κ H : ℝ → ℂ}
    (hκ : ∀ u, 0 < u → fctRho u * κ u = ((u ^ 2 - 4 * v : ℝ) : ℂ) * H u)
    (hHc : ContinuousOn H (Ioi 0)) (hH0 : ∀ u, W ≤ u → H u = 0)
    (hbd : ∀ u ∈ Ioc 0 W, ‖((u ^ 2 - 4 * v : ℝ) : ℂ) * H u‖ ≤ B0) :
    FctSLimit (-v) κ (Complex.exp (((-(π / 4) : ℝ) : ℂ) * Complex.I) *
      ∫ u in Ioc 0 W, ((u ^ 2 - 4 * v : ℝ) : ℂ) * H u * Complex.exp (Complex.I * (ph v u : ℂ))) := by
  unfold FctSLimit
  set F : ℝ → ℝ → ℂ := fun ε u =>
    ((u ^ 2 - 4 * v : ℝ) : ℂ) * H u * Complex.exp (fctW (-v) ε u) with hF
  have hI : ∀ ε : ℝ, fctSEps (-v) ε κ = Complex.exp (((-(π / 4) : ℝ) : ℂ) * Complex.I) *
      ∫ u in Ioc 0 W, F ε u := by
    intro ε
    rw [fctSEps_eq]
    congr 1
    have hzero : ∀ u ∈ Ioi (0 : ℝ) \ Ioc 0 W,
        fctRho u * Complex.exp (fctW (-v) ε u) * κ u = 0 := by
      intro u hu
      have hWu : W < u := by
        by_contra hle; push Not at hle; exact hu.2 ⟨hu.1, hle⟩
      have hk := hκ u hu.1
      calc fctRho u * Complex.exp (fctW (-v) ε u) * κ u
          = Complex.exp (fctW (-v) ε u) * (fctRho u * κ u) := by ring
        _ = 0 := by rw [hk, hH0 u hWu.le, mul_zero, mul_zero]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hzero]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    have hk := hκ u hu.1
    simp only [hF]
    calc fctRho u * Complex.exp (fctW (-v) ε u) * κ u
        = Complex.exp (fctW (-v) ε u) * (fctRho u * κ u) := by ring
      _ = _ := by rw [hk]; ring
  have hfun : (fun ε : ℝ => fctSEps (-v) ε κ) = fun ε => Complex.exp (((-(π / 4) : ℝ) : ℂ) * Complex.I) *
      ∫ u in Ioc 0 W, F ε u := funext hI
  rw [hfun]
  refine tendsto_const_nhds.mul ?_
  have hF0 : ∀ u, F 0 u = ((u ^ 2 - 4 * v : ℝ) : ℂ) * H u * Complex.exp (Complex.I * (ph v u : ℂ)) := by
    intro u; simp only [hF, fctW_zero]
  have hbint : IntegrableOn (fun _ : ℝ => B0) (Ioc 0 W) := integrableOn_const (by simp)
  have hmeas : ∀ ε : ℝ, ContinuousOn (F ε) (Ioi 0) := fun ε => by
    have h1 : ContinuousOn (fun u : ℝ => ((u ^ 2 - 4 * v : ℝ) : ℂ)) (Ioi 0) :=
      (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
    exact (h1.mul hHc).mul (continuous_fctW (-v) ε).cexp.continuousOn
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc (0 : ℝ) W))
    (l := 𝓝[>] (0 : ℝ)) (F := F) (f := F 0) (fun _ => B0)
    (Eventually.of_forall fun ε =>
      ((hmeas ε).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
      have hb := hbd u hu
      simp only [hF, norm_mul] at hb ⊢
      exact (mul_le_of_le_one_right (by positivity) (norm_exp_fctW_le (le_of_lt hε) u)).trans hb)
    hbint
    (Eventually.of_forall fun u => by
      simp only [hF]
      exact tendsto_const_nhds.mul
        (((continuous_fctW_eps (-v) u).cexp.tendsto 0).mono_left nhdsWithin_le_nhds))
  simpa only [hF0] using hlim

/-! ### 5. Symbol hypotheses on the amplitude -/

/-- Symbol-type hypotheses: `H ∈ C³((0,∞))` and `‖H^{(r)}(u)‖ ≤ D u^{σ-r} max(u,u₀)^p` (`r ≤ 3`). -/
structure MidAmp (u0 D p σ : ℝ) (H : ℝ → ℂ) : Prop where
  cd : ContDiffOn ℝ 3 H (Ioi 0)
  bd : ∀ r : ℕ, r ≤ 3 → ∀ u : ℝ, 0 < u →
    ‖iteratedDeriv r H u‖ ≤ D * u ^ (σ - (r : ℝ)) * max u u0 ^ p

lemma MidAmp.cd_deriv {u0 D p σ : ℝ} {H : ℝ → ℂ} (h : MidAmp u0 D p σ H) :
    ContDiffOn ℝ 2 (deriv H) (Ioi 0) :=
  (h.cd.derivWithin isOpen_Ioi.uniqueDiffOn (m := 2) (by norm_num)).congr
    fun t ht => (derivWithin_of_isOpen isOpen_Ioi ht).symm

/-- `‖H'^{(j)}(x)‖ ≤ (D x^{σ-1} max(x,u₀)^p) x^{-j}` for `j ≤ 2`. -/
lemma MidAmp.hhk {u0 D p σ : ℝ} {H : ℝ → ℂ} (h : MidAmp u0 D p σ H) {x : ℝ} (hx : 0 < x) {j : ℕ}
    (hj : j ≤ 2) :
    ‖iteratedDeriv j (deriv H) x‖ ≤ (D * x ^ (σ - 1) * max x u0 ^ p) * x ^ (-(j : ℤ)) := by
  rw [← iteratedDeriv_succ']
  have hb := h.bd (j + 1) (by omega) x hx
  have he : x ^ (σ - ((j + 1 : ℕ) : ℝ)) = x ^ (σ - 1) * x ^ (-(j : ℤ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  rw [he] at hb
  calc _ ≤ D * (x ^ (σ - 1) * x ^ (-(j : ℤ))) * max x u0 ^ p := hb
    _ = _ := by ring

lemma ibp_pt {n : ℕ} (hn : n ≤ 2) {v : ℝ} {U : Set ℝ} (hU : IsOpen U) {h : ℝ → ℂ}
    (hh : ContDiffOn ℝ (n + 1 : ℕ) h U) {x K Λ M : ℝ} (hx : x ∈ U) (hx0 : 0 < x)
    (hΛ : 0 < Λ) (hK : 1 ≤ K) (hM : 0 ≤ M) (hφ1 : Λ ≤ |v - x ^ 2 / 4|)
    (hKx : x ^ 2 ≤ 2 * K * |v - x ^ 2 / 4|)
    (hhk : ∀ j ≤ n + 1, ‖iteratedDeriv j h x‖ ≤ M * x ^ (-(j : ℤ))) :
    ∀ j ≤ n, ‖iteratedDeriv j (ibpStep (ph v) h) x‖ ≤
      (104 * K ^ 3 * M / (Λ * x)) * x ^ (-(j : ℤ)) := by
  refine ibpStep_deriv_bound hn hU (contDiff_ph v).contDiffOn hh hx hΛ hx0 hK hM ?_ ?_ hhk
  · rw [deriv_ph]; exact hφ1
  · intro j hj
    rw [deriv_ph]
    have hKA : 0 ≤ K * |v - x ^ 2 / 4| := mul_nonneg (by linarith) (abs_nonneg _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · have h2 : iteratedDeriv (1 + 1) (ph v) x = -x / 2 := by
        rw [show (1 + 1 = 2) from rfl, iter2_ph]
      rw [h2, abs_div, abs_neg, abs_of_pos hx0, abs_two]
      have : K * (x : ℝ) ^ (-((1 : ℕ) : ℤ)) * |v - x ^ 2 / 4| = x⁻¹ * (K * |v - x ^ 2 / 4|) := by
        rw [Nat.cast_one, zpow_neg_one]; ring
      rw [this]
      calc x / 2 = x⁻¹ * (x ^ 2 / 2) := by field_simp
        _ ≤ x⁻¹ * (K * |v - x ^ 2 / 4|) := by
          gcongr; linarith
    · have h3 : iteratedDeriv (2 + 1) (ph v) x = -(1 / 2 : ℝ) := by
        rw [show (2 + 1 = 3) from rfl, iter3_ph]
      rw [h3]
      have : K * (x : ℝ) ^ (-((2 : ℕ) : ℤ)) * |v - x ^ 2 / 4| = (x ^ 2)⁻¹ * (K * |v - x ^ 2 / 4|) := by
        rw [zpow_neg, zpow_natCast]; ring
      rw [this, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) = (x ^ 2)⁻¹ * (x ^ 2 / 2) := by field_simp
        _ ≤ (x ^ 2)⁻¹ * (K * |v - x ^ 2 / 4|) := by
          gcongr; linarith
    · have h4 : iteratedDeriv (3 + 1) (ph v) x = 0 := by
        rw [show (3 + 1 = 4) from rfl, iter4_ph]
      rw [h4, abs_zero]
      positivity

/-! ### 6. Region I `[0, 4/u₀²]`: absolute integration -/

lemma rpow_two_nat (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := Real.rpow_two x

lemma regI {u0 v D p σ : ℝ} (hv : v = u0 ^ 2 / 4) (hu0 : 20 ≤ u0) (_hD : 0 ≤ D)
    (hσ : 0 < σ) {H : ℝ → ℂ} (hH : MidAmp u0 D p σ H) :
    ‖∫ u in (0 : ℝ)..(4 / u0 ^ 2), ((u ^ 2 - 4 * v : ℝ) : ℂ) * H u *
        Complex.exp (Complex.I * (ph v u : ℂ))‖ ≤
      D * u0 ^ (p + 2) * ((4 / u0 ^ 2) ^ (σ + 1) / (σ + 1)) := by
  have hu0pos : 0 < u0 := by linarith
  have h4v : 4 * v = u0 ^ 2 := by rw [hv]; ring
  set a : ℝ := 4 / u0 ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]; nlinarith
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc (0 : ℝ) a →
      ‖((t ^ 2 - 4 * v : ℝ) : ℂ) * H t * Complex.exp (Complex.I * (ph v t : ℂ))‖ ≤
        (D * u0 ^ (p + 2)) * t ^ σ := by
    refine Eventually.of_forall fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ u0 := by linarith [ht.2]
    have hH0 := hH.bd 0 (by norm_num) t ht0
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at hH0
    rw [max_eq_right ht1] at hH0
    rw [norm_mul, norm_mul, norm_expI, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hq : |t ^ 2 - 4 * v| ≤ u0 ^ 2 := by
      rw [h4v, abs_le]; constructor <;> nlinarith [sq_nonneg t, ht.2]
    calc |t ^ 2 - 4 * v| * ‖H t‖ ≤ u0 ^ 2 * (D * t ^ σ * u0 ^ p) :=
          mul_le_mul hq hH0 (norm_nonneg _) (by positivity)
      _ = (D * u0 ^ (p + 2)) * t ^ σ := by
          rw [Real.rpow_add hu0pos, rpow_two_nat]; ring
  have hgi : IntervalIntegrable (fun t : ℝ => (D * u0 ^ (p + 2)) * t ^ σ) volume 0 a :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (r := σ) (by linarith)).const_mul _
  refine (intervalIntegral.norm_integral_le_of_norm_le ha0.le hbound hgi).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < σ)),
    Real.zero_rpow (by linarith : σ + 1 ≠ 0), sub_zero]

/-! ### 7. Region II `[4/u₀², 3u₀/4]`: one exact step and one bounded `ibpStep` -/

lemma regII {u0 v D p σ : ℝ} (hv : v = u0 ^ 2 / 4) (hu0 : 20 ≤ u0) (hD : 0 ≤ D)
    (hσ : σ = 1 / 2 ∨ σ = 3 / 2) {H : ℝ → ℂ} (hH : MidAmp u0 D p σ H) :
    ‖∫ u in (4 / u0 ^ 2)..(3 / 4 * u0), deriv H u * Complex.exp (Complex.I * (ph v u : ℂ))‖ ≤
      52000 * D * u0 ^ (p - 2) * ((3 / 4 * u0) ^ (σ - 1) + (4 / u0 ^ 2) ^ (σ - 1)) := by
  have hu0pos : 0 < u0 := by linarith
  have hσ1 : |σ - 1| = 1 / 2 := by
    rcases hσ with rfl | rfl <;> norm_num [abs_of_neg, abs_of_pos]
  have hσne : σ - 2 ≠ -1 := by
    rcases hσ with rfl | rfl <;> norm_num
  set a : ℝ := 4 / u0 ^ 2 with ha
  set b : ℝ := 3 / 4 * u0 with hb
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by
    rw [ha, hb, div_le_iff₀ (by positivity)]; nlinarith
  have hbu : b < u0 := by rw [hb]; linarith
  set Λ : ℝ := 7 * u0 ^ 2 / 64 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hφge : ∀ x ∈ Icc a b, Λ ≤ v - x ^ 2 / 4 := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans ha0.le hx.1
    have hx2 : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 hx.2 2
    rw [hv, hΛ]
    nlinarith [hb]
  have hU : IsOpen (Ioo (0 : ℝ) u0) := isOpen_Ioo
  have hsub : Icc a b ⊆ Ioo 0 u0 := fun x hx =>
    ⟨lt_of_lt_of_le ha0 hx.1, lt_of_le_of_lt hx.2 hbu⟩
  have hφne : ∀ x ∈ Ioo (0 : ℝ) u0, deriv (ph v) x ≠ 0 := fun x hx => by
    rw [deriv_ph]
    have : x ^ 2 < u0 ^ 2 := by nlinarith [hx.1, hx.2]
    exact (by rw [hv]; nlinarith : 0 < v - x ^ 2 / 4).ne'
  have hcd1 : ContDiffOn ℝ 1 (deriv H) (Ioo 0 u0) :=
    (hH.cd_deriv.of_le (by norm_num)).mono (fun x hx => hx.1)
  have hibp := ibpStep_integral hab hU hsub
    ((contDiff_ph v).of_le (by norm_num)).contDiffOn hcd1 hφne
  have hswap : ∫ u in a..b, deriv H u * Complex.exp (Complex.I * (ph v u : ℂ)) =
      ∫ u in a..b, Complex.exp (Complex.I * (ph v u : ℂ)) * deriv H u :=
    intervalIntegral.integral_congr fun u _ => mul_comm _ _
  have hbdry : ∀ x ∈ Icc a b, ‖deriv H x‖ / |v - x ^ 2 / 4| ≤ (D * u0 ^ p / Λ) * x ^ (σ - 1) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
    have h1 := hH.hhk hx0 (j := 0) (by norm_num)
    simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at h1
    rw [max_eq_right (by linarith [hx.2, hbu] : x ≤ u0)] at h1
    have h2 : Λ ≤ |v - x ^ 2 / 4| := by
      rw [abs_of_pos (by linarith [hφge x hx, hΛ0])]; exact hφge x hx
    calc ‖deriv H x‖ / |v - x ^ 2 / 4| ≤ (D * x ^ (σ - 1) * u0 ^ p) / Λ :=
          div_le_div₀ (by positivity) h1 hΛ0 h2
      _ = (D * u0 ^ p / Λ) * x ^ (σ - 1) := by ring
  have hpt : ∀ x ∈ Icc a b, ‖Complex.exp (Complex.I * (ph v x : ℂ)) * ibpStep (ph v) (deriv H) x‖ ≤
      (2808 * D * u0 ^ p / Λ) * x ^ (σ - 2) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
    have hxU : x ∈ Ioo 0 u0 := hsub hx
    have hxu : x ≤ u0 := hxU.2.le
    have hφ1 : Λ ≤ |v - x ^ 2 / 4| := by
      rw [abs_of_pos (by linarith [hφge x hx, hΛ0])]; exact hφge x hx
    have hKx : x ^ 2 ≤ 2 * 3 * |v - x ^ 2 / 4| := by
      have hx2 : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0.le hx.2 2
      have : b ^ 2 = 9 * u0 ^ 2 / 16 := by rw [hb]; ring
      nlinarith [hΛ, hφ1]
    have hhk' : ∀ j ≤ 0 + 1, ‖iteratedDeriv j (deriv H) x‖ ≤
        (D * x ^ (σ - 1) * u0 ^ p) * x ^ (-(j : ℤ)) := fun j hj => by
      have := hH.hhk hx0 (j := j) (by omega)
      rwa [max_eq_right hxu] at this
    have hcdU : ContDiffOn ℝ ((0 + 1 : ℕ)) (deriv H) (Ioo 0 u0) := by simpa using hcd1
    have hres := ibp_pt (n := 0) (by norm_num) (v := v) hU hcdU hxU hx0 hΛ0
      (K := 3) (by norm_num) (M := D * x ^ (σ - 1) * u0 ^ p) (by positivity) hφ1 hKx hhk' 0 le_rfl
    simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hres
    rw [norm_mul, norm_expI, one_mul]
    calc ‖ibpStep (ph v) (deriv H) x‖ ≤ 104 * 3 ^ 3 * (D * x ^ (σ - 1) * u0 ^ p) / (Λ * x) := hres
      _ = (2808 * D * u0 ^ p / Λ) * x ^ (σ - 2) := by
          have hx2 : x ^ (σ - 2) = x ^ (σ - 1) / x := by
            rw [show σ - 2 = (σ - 1) - 1 by ring, Real.rpow_sub hx0 (σ - 1) 1, Real.rpow_one]
          rw [hx2]
          generalize x ^ (σ - 1) = y
          field_simp
          ring
  have hnot0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]; intro h0; linarith [h0.1, ha0]
  have hgi : IntervalIntegrable (fun x : ℝ => (2808 * D * u0 ^ p / Λ) * x ^ (σ - 2)) volume a b :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hnot0)).const_mul _
  have hI := intervalIntegral.norm_integral_le_of_norm_le hab
    (Eventually.of_forall fun x hx => hpt x ⟨hx.1.le, hx.2⟩) hgi
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hσne, hnot0⟩),
    show σ - 2 + 1 = σ - 1 by ring] at hI
  have hXnn : 0 ≤ b ^ (σ - 1) + a ^ (σ - 1) := by positivity
  have hcoef : 0 ≤ D * u0 ^ p / Λ := by positivity
  have hval : (2808 * D * u0 ^ p / Λ) * ((b ^ (σ - 1) - a ^ (σ - 1)) / (σ - 1)) ≤
      (2808 * D * u0 ^ p / Λ) * (2 * (b ^ (σ - 1) + a ^ (σ - 1))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (le_abs_self _).trans ?_
    rw [abs_div, hσ1, div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
    have : |b ^ (σ - 1) - a ^ (σ - 1)| ≤ b ^ (σ - 1) + a ^ (σ - 1) := by
      rw [abs_le]; constructor <;> linarith [Real.rpow_nonneg ha0.le (σ - 1), Real.rpow_nonneg (ha0.le.trans hab) (σ - 1)]
    linarith
  rw [hswap, hibp]
  have hTb := bdry_norm v b (deriv H b)
  have hTa := bdry_norm v a (deriv H a)
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbb := hbdry b hb_mem
  have haa := hbdry a ha_mem
  have hnorm : ‖Complex.exp (Complex.I * (ph v b : ℂ)) * (deriv H b / (Complex.I * ((deriv (ph v) b : ℝ) : ℂ))) -
      Complex.exp (Complex.I * (ph v a : ℂ)) * (deriv H a / (Complex.I * ((deriv (ph v) a : ℝ) : ℂ))) +
      Complex.I * ∫ x in a..b, Complex.exp (Complex.I * (ph v x : ℂ)) * ibpStep (ph v) (deriv H) x‖ ≤
      ‖deriv H b‖ / |v - b ^ 2 / 4| + ‖deriv H a‖ / |v - a ^ 2 / 4| +
        ‖∫ x in a..b, Complex.exp (Complex.I * (ph v x : ℂ)) * ibpStep (ph v) (deriv H) x‖ := by
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_sub_le _ _).trans ?_) (by rw [norm_mul, Complex.norm_I, one_mul])
    rw [hTb, hTa]
  refine hnorm.trans ?_
  have hc7 : D * u0 ^ p / Λ = 64 / 7 * D * u0 ^ (p - 2) := by
    rw [Real.rpow_sub hu0pos, rpow_two_nat, hΛ]; field_simp
  have hfin : (D * u0 ^ p / Λ) * b ^ (σ - 1) + (D * u0 ^ p / Λ) * a ^ (σ - 1) +
      (2808 * D * u0 ^ p / Λ) * (2 * (b ^ (σ - 1) + a ^ (σ - 1))) =
      (D * u0 ^ p / Λ) * (5617 * (b ^ (σ - 1) + a ^ (σ - 1))) := by ring
  calc _ ≤ (D * u0 ^ p / Λ) * b ^ (σ - 1) + (D * u0 ^ p / Λ) * a ^ (σ - 1) +
        (2808 * D * u0 ^ p / Λ) * (2 * (b ^ (σ - 1) + a ^ (σ - 1))) := by linarith
    _ = (64 / 7 * D * u0 ^ (p - 2)) * (5617 * (b ^ (σ - 1) + a ^ (σ - 1))) := by rw [hfin, hc7]
    _ ≤ 52000 * D * u0 ^ (p - 2) * (b ^ (σ - 1) + a ^ (σ - 1)) := by
        have : 0 ≤ D * u0 ^ (p - 2) * (b ^ (σ - 1) + a ^ (σ - 1)) := by positivity
        nlinarith

/-! ### 8. Region III `[3u₀/4, 21u₀/20]`: van der Corput around the saddle -/

lemma vdc_var {amp : ℝ → ℂ} {a T V : ℝ} (haT : a ≤ T) (ha : 0 < a)
    (hCD : ContDiffOn ℝ 1 amp (Ioi 0))
    (hV : ∫ x in Icc a T, ‖deriv amp x‖ ≤ V) :
    BoundedVariationOn amp (Icc a T) ∧ (eVariationOn amp (Icc a T)).toReal ≤ V := by
  have hIcc : Icc a T ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
  have hd : ∀ x ∈ Icc a T, HasDerivAt amp (deriv amp x) x := fun x hx =>
    ((hCD.contDiffAt (isOpen_Ioi.mem_nhds (hIcc hx))).differentiableAt (by norm_num)).hasDerivAt
  have hderiv_cont : ContinuousOn (deriv amp) (Ioi 0) :=
    (hCD.derivWithin isOpen_Ioi.uniqueDiffOn (m := 0) (by norm_num)).continuousOn.congr
      fun t ht => (derivWithin_of_isOpen isOpen_Ioi ht).symm
  have hci : IntervalIntegrable (deriv amp) volume a T :=
    (hderiv_cont.mono hIcc).intervalIntegrable_of_Icc haT
  have hev := eVariationOn_le_integral_norm_deriv haT hd hci
  have hX : ∫ t in a..T, ‖deriv amp t‖ ≤ V := by
    rw [intervalIntegral.integral_of_le haT, ← integral_Icc_eq_integral_Ioc]
    exact hV
  have hX0 : 0 ≤ ∫ t in a..T, ‖deriv amp t‖ :=
    intervalIntegral.integral_nonneg haT fun t _ => norm_nonneg _
  have hV0 : 0 ≤ V := hX0.trans hX
  have hne : eVariationOn amp (Icc a T) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hev
  exact ⟨hne, ENNReal.toReal_le_of_le_ofReal hV0 (hev.trans (ENNReal.ofReal_le_ofReal hX))⟩

/-- Sup bound for `H^{(r)}` on `[3u₀/4, 21u₀/20]`. -/
lemma mid_sup {u0 D p σ : ℝ} (hu0 : 0 < u0) (hp : 0 ≤ p) {H : ℝ → ℂ} (hH : MidAmp u0 D p σ H)
    {r : ℕ} (hr : r ≤ 3) {x : ℝ} (hx1 : 3 / 4 * u0 ≤ x) (hx2 : x ≤ 21 / 20 * u0) (hD : 0 ≤ D) :
    ‖iteratedDeriv r H x‖ ≤ D * max ((3 / 4 : ℝ) ^ (σ - (r : ℝ))) ((21 / 20 : ℝ) ^ (σ - (r : ℝ))) *
      u0 ^ (σ - (r : ℝ)) * (21 / 20 * u0) ^ p := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
  have hb := hH.bd r hr x hx0
  have h1 : x ^ (σ - (r : ℝ)) ≤ max ((3 / 4 : ℝ) ^ (σ - (r : ℝ))) ((21 / 20 : ℝ) ^ (σ - (r : ℝ))) *
      u0 ^ (σ - (r : ℝ)) := rpow_scale_le (by norm_num) hu0 hx1 hx2
  have h2 : max x u0 ^ p ≤ (21 / 20 * u0) ^ p :=
    Real.rpow_le_rpow (le_max_of_le_left hx0.le) (max_le hx2 (by linarith)) hp
  calc _ ≤ D * x ^ (σ - (r : ℝ)) * max x u0 ^ p := hb
    _ ≤ D * (max ((3 / 4 : ℝ) ^ (σ - (r : ℝ))) ((21 / 20 : ℝ) ^ (σ - (r : ℝ))) *
        u0 ^ (σ - (r : ℝ))) * (21 / 20 * u0) ^ p := by
        gcongr
    _ = _ := by ring

lemma regIII {u0 v D p σ : ℝ} (_hv : v = u0 ^ 2 / 4) (hu0 : 20 ≤ u0) (hD : 0 ≤ D) (hp : 0 ≤ p)
    {H : ℝ → ℂ} (hH : MidAmp u0 D p σ H) :
    ‖∫ u in (3 / 4 * u0)..(21 / 20 * u0), deriv H u * Complex.exp (Complex.I * (ph v u : ℂ))‖ ≤
      8 * (D * max ((3 / 4 : ℝ) ^ (σ - 1)) ((21 / 20 : ℝ) ^ (σ - 1)) * u0 ^ (σ - 1) * (21 / 20 * u0) ^ p +
        (3 / 10 * u0) * (D * max ((3 / 4 : ℝ) ^ (σ - 2)) ((21 / 20 : ℝ) ^ (σ - 2)) * u0 ^ (σ - 2) *
          (21 / 20 * u0) ^ p)) / Real.sqrt (3 * u0 / 8) := by
  have hu0pos : 0 < u0 := by linarith
  set a : ℝ := 3 / 4 * u0 with ha
  set b : ℝ := 21 / 20 * u0 with hb
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by rw [ha, hb]; linarith
  have hIcc : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha0 hx.1
  set M : ℝ := D * max ((3 / 4 : ℝ) ^ (σ - 1)) ((21 / 20 : ℝ) ^ (σ - 1)) * u0 ^ (σ - 1) *
    (21 / 20 * u0) ^ p with hM
  set B2 : ℝ := D * max ((3 / 4 : ℝ) ^ (σ - 2)) ((21 / 20 : ℝ) ^ (σ - 2)) * u0 ^ (σ - 2) *
    (21 / 20 * u0) ^ p with hB2
  have hM1 : ∀ x ∈ Icc a b, ‖deriv H x‖ ≤ M := by
    intro x hx
    have := mid_sup hu0pos hp hH (r := 1) (by norm_num) hx.1 hx.2 hD
    simpa [iteratedDeriv_one, hM] using this
  have hM2 : ∀ x ∈ Icc a b, ‖deriv (deriv H) x‖ ≤ B2 := by
    intro x hx
    have := mid_sup hu0pos hp hH (r := 2) (by norm_num) hx.1 hx.2 hD
    have h2 : iteratedDeriv 2 H = deriv (deriv H) := by
      rw [iteratedDeriv_succ', iteratedDeriv_one]
    rw [h2] at this
    simpa [hB2] using this
  have hVar : ∫ x in Icc a b, ‖deriv (deriv H) x‖ ≤ (b - a) * B2 := by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc a b)
      (f := fun x => ‖deriv (deriv H) x‖) (C := B2) (by simp)
      (fun x hx => by simpa using hM2 x hx)
    rw [Real.volume_real_Icc_of_le hab] at h1
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, mul_comm] using h1)
  have hcd1 : ContDiffOn ℝ 1 (deriv H) (Ioi 0) := hH.cd_deriv.of_le (by norm_num)
  obtain ⟨hbv, hvar⟩ := vdc_var hab ha0 hcd1 hVar
  have hVC := van_der_corput_second (a := a) (b := b) (c := 1) (lam := 3 * u0 / 8) hab one_pos
    (by positivity) (φ := ph v) (φ' := fun y => v - y ^ 2 / 4) (φ'' := fun y => -y / 2)
    (fun y _ => hasDerivAt_ph v y)
    (fun y _ => by
      have h := (hasDerivAt_const y v).sub ((hasDerivAt_pow 2 y).div_const 4)
      convert h using 1; norm_num; ring)
    (Or.inr fun x hx y hy hxy => by
      have hx0 : 0 ≤ x := (lt_of_lt_of_le ha0 hx.1).le
      nlinarith [hxy, hx0])
    (fun y hy => by
      have hy0 : 0 < y := lt_of_lt_of_le ha0 hy.1
      rw [abs_div, abs_neg, abs_of_pos hy0, abs_two]
      rw [ha] at hy
      nlinarith [hy.1])
    (h := deriv H) (hcd1.continuousOn.mono hIcc) hbv hM1
  have hswap : ∫ u in a..b, deriv H u * Complex.exp (Complex.I * (ph v u : ℂ)) =
      ∫ u in a..b, deriv H u * Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (ph v u : ℂ)) :=
    intervalIntegral.integral_congr fun u _ => by simp
  rw [hswap]
  refine hVC.trans ?_
  have hvarb : (eVariationOn (deriv H) (Icc a b)).toReal ≤ (b - a) * B2 := hvar
  have hba : b - a = 3 / 10 * u0 := by rw [ha, hb]; ring
  rw [hba] at hvarb
  gcongr
  linarith

/-! ### 9. Region IV `[21u₀/20, U + 1]`: three steps of `ibpStep` -/

lemma deriv_eq_zero_of_support {H : ℝ → ℂ} {U x : ℝ} (hx : U < x) (hH0 : ∀ u, U ≤ u → H u = 0) :
    deriv H x = 0 := by
  have h : H =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun u hu => hH0 u (le_of_lt hu)
  rw [h.deriv_eq, deriv_const]


/-- Common pointwise facts on region IV: `|φ'| ≥ x²/44`. -/
lemma regIV_phi {u0 v x : ℝ} (hv : v = u0 ^ 2 / 4) (hu0 : 0 < u0) (hx : 21 / 20 * u0 ≤ x) :
    x ^ 2 / 44 ≤ |v - x ^ 2 / 4| := by
  have hx2 : (21 / 20 * u0) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
  have hneg : v - x ^ 2 / 4 < 0 := by rw [hv]; nlinarith
  rw [abs_of_neg hneg, hv]
  nlinarith

lemma regIV_pt {u0 v D p σ : ℝ} (hv : v = u0 ^ 2 / 4) (hu0 : 20 ≤ u0) (hD : 0 ≤ D)
    {H : ℝ → ℂ} (hH : MidAmp u0 D p σ H) {x : ℝ} (hx : 21 / 20 * u0 ≤ x) :
    (∀ j ≤ 1, ‖iteratedDeriv j (ibpStep (ph v) (deriv H)) x‖ ≤
      (104 * 22 ^ 3 * (D * x ^ (σ - 1) * x ^ p) / ((x ^ 2 / 44) * x)) * x ^ (-(j : ℤ))) ∧
    ‖ibpStep (ph v) (ibpStep (ph v) (deriv H)) x‖ ≤
      (104 * 22 ^ 3 * 44) ^ 2 * D * x ^ (σ + p - 7) := by
  have hu0pos : 0 < u0 := by linarith
  have hx0 : 0 < x := by nlinarith
  have hxu : u0 < x := by nlinarith
  have hxU : x ∈ Ioi u0 := hxu
  have hU : IsOpen (Ioi u0) := isOpen_Ioi
  have hφne : ∀ y ∈ Ioi u0, deriv (ph v) y ≠ 0 := fun y hy => by
    rw [deriv_ph]
    have : u0 ^ 2 < y ^ 2 := by have : u0 < y := hy; nlinarith
    exact (by rw [hv]; nlinarith : v - y ^ 2 / 4 < 0).ne
  have hcd2 : ContDiffOn ℝ ((1 + 1 : ℕ)) (deriv H) (Ioi u0) := by
    simpa using hH.cd_deriv.mono (Ioi_subset_Ioi hu0pos.le)
  have hcd3 : ContDiffOn ℝ ((0 + 1 : ℕ)) (ibpStep (ph v) (deriv H)) (Ioi u0) := by
    simpa using contDiffOn_ibpStep (n := 1) hU
      ((contDiff_ph v).of_le (by norm_num)).contDiffOn hcd2 hφne
  have hΛ : x ^ 2 / 44 ≤ |v - x ^ 2 / 4| := regIV_phi hv hu0pos hx
  have hΛ0 : 0 < x ^ 2 / 44 := by positivity
  have hKx : x ^ 2 ≤ 2 * 22 * |v - x ^ 2 / 4| := by linarith
  have hM0 : 0 ≤ D * x ^ (σ - 1) * x ^ p := by positivity
  have hhk' : ∀ j ≤ 1 + 1, ‖iteratedDeriv j (deriv H) x‖ ≤
      (D * x ^ (σ - 1) * x ^ p) * x ^ (-(j : ℤ)) := fun j hj => by
    have := hH.hhk hx0 (j := j) (by omega)
    rwa [max_eq_left hxu.le] at this
  have h1 := ibp_pt (n := 1) (by norm_num) (v := v) hU hcd2 hxU hx0 hΛ0 (K := 22) (by norm_num)
    (M := D * x ^ (σ - 1) * x ^ p) hM0 hΛ hKx hhk'
  refine ⟨h1, ?_⟩
  have hM2 : 0 ≤ 104 * 22 ^ 3 * (D * x ^ (σ - 1) * x ^ p) / ((x ^ 2 / 44) * x) := by positivity
  have h2 := ibp_pt (n := 0) (by norm_num) (v := v) hU hcd3 hxU hx0 hΛ0 (K := 22) (by norm_num)
    (M := 104 * 22 ^ 3 * (D * x ^ (σ - 1) * x ^ p) / ((x ^ 2 / 44) * x)) hM2 hΛ hKx
    (fun j hj => h1 j (by omega)) 0 le_rfl
  simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at h2
  refine h2.trans (le_of_eq ?_)
  have hxp : x ^ (σ - 1) * x ^ p = x ^ (σ + p - 1) := by rw [← Real.rpow_add hx0]; ring_nf
  have hx7 : x ^ (σ + p - 7) = x ^ (σ + p - 1) / x ^ 6 := by
    rw [show σ + p - 7 = (σ + p - 1) - 6 by ring, Real.rpow_sub hx0,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hDx : D * x ^ (σ - 1) * x ^ p = D * x ^ (σ + p - 1) := by rw [mul_assoc, hxp]
  rw [hDx, hx7]
  field_simp

/-- `‖ibpStep φ H'‖(x) ≤ κ₀ D x^{σ+p-4}` (first of the two bounded steps). -/
lemma regIV_h3 {u0 v D p σ : ℝ} (hv : v = u0 ^ 2 / 4) (hu0 : 20 ≤ u0) (hD : 0 ≤ D)
    {H : ℝ → ℂ} (hH : MidAmp u0 D p σ H) {x : ℝ} (hx : 21 / 20 * u0 ≤ x) :
    ‖ibpStep (ph v) (deriv H) x‖ ≤ (104 * 22 ^ 3 * 44) * D * x ^ (σ + p - 4) := by
  have hx0 : 0 < x := by nlinarith
  have h1 := (regIV_pt hv hu0 hD hH hx).1 0 (by norm_num)
  simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at h1
  refine h1.trans (le_of_eq ?_)
  have hxp : x ^ (σ - 1) * x ^ p = x ^ (σ + p - 1) := by rw [← Real.rpow_add hx0]; ring_nf
  have hx4 : x ^ (σ + p - 4) = x ^ (σ + p - 1) / x ^ 3 := by
    rw [show σ + p - 4 = (σ + p - 1) - 3 by ring, Real.rpow_sub hx0,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hDx : D * x ^ (σ - 1) * x ^ p = D * x ^ (σ + p - 1) := by rw [mul_assoc, hxp]
  rw [hDx, hx4]
  field_simp

/-- Region IV: three `ibpStep`s (one exact, two bounded), boundary terms at `21u₀/20` only. -/
lemma regIV {u0 v D p σ U : ℝ} (hv : v = u0 ^ 2 / 4) (hu0 : 20 ≤ u0) (hD : 0 ≤ D)
    (hps : σ + p - 6 ≠ 0) {H : ℝ → ℂ} (hH : MidAmp u0 D p σ H)
    (hU : 21 / 20 * u0 ≤ U) (hH0 : ∀ u, U ≤ u → H u = 0) :
    ‖∫ u in (21 / 20 * u0)..(U + 1), deriv H u * Complex.exp (Complex.I * (ph v u : ℂ))‖ ≤
      (1600 / 41 / u0 ^ 2) * D * ((21 / 20 * u0) ^ (σ + p - 1) +
        (104 * 22 ^ 3 * 44) * (21 / 20 * u0) ^ (σ + p - 4)) +
      (104 * 22 ^ 3 * 44) ^ 2 * D *
        (((U + 1) ^ (σ + p - 6) + (21 / 20 * u0) ^ (σ + p - 6)) / |σ + p - 6|) := by
  have hu0pos : 0 < u0 := by linarith
  set a : ℝ := 21 / 20 * u0 with ha
  set b : ℝ := U + 1 with hb
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by rw [hb]; linarith
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hau : u0 < a := by rw [ha]; linarith
  have hU' : IsOpen (Ioi u0) := isOpen_Ioi
  have hsub : Icc a b ⊆ Ioi u0 := fun x hx => lt_of_lt_of_le hau hx.1
  have hφne : ∀ y ∈ Ioi u0, deriv (ph v) y ≠ 0 := fun y hy => by
    rw [deriv_ph]
    have : u0 ^ 2 < y ^ 2 := by have : u0 < y := hy; nlinarith
    exact (by rw [hv]; nlinarith : v - y ^ 2 / 4 < 0).ne
  have hcd2 : ContDiffOn ℝ ((1 + 1 : ℕ)) (deriv H) (Ioi u0) := by
    simpa using hH.cd_deriv.mono (Ioi_subset_Ioi hu0pos.le)
  have hcd1 : ContDiffOn ℝ 1 (deriv H) (Ioi u0) :=
    (hH.cd_deriv.of_le (by norm_num)).mono (Ioi_subset_Ioi hu0pos.le)
  have hcd3 : ContDiffOn ℝ 1 (ibpStep (ph v) (deriv H)) (Ioi u0) := by
    simpa using contDiffOn_ibpStep (n := 1) hU'
      ((contDiff_ph v).of_le (by norm_num)).contDiffOn hcd2 hφne
  have hibp1 := ibpStep_integral hab hU' hsub ((contDiff_ph v).of_le (by norm_num)).contDiffOn hcd1 hφne
  have hibp2 := ibpStep_integral hab hU' hsub ((contDiff_ph v).of_le (by norm_num)).contDiffOn hcd3 hφne
  have hswap : ∫ u in a..b, deriv H u * Complex.exp (Complex.I * (ph v u : ℂ)) =
      ∫ u in a..b, Complex.exp (Complex.I * (ph v u : ℂ)) * deriv H u :=
    intervalIntegral.integral_congr fun u _ => mul_comm _ _
  have hH'b : deriv H b = 0 := deriv_eq_zero_of_support (by rw [hb]; linarith) hH0
  have hh3b : ibpStep (ph v) (deriv H) b = 0 := by
    unfold ibpStep
    have h : (fun x => deriv H x / ((deriv (ph v) x : ℝ) : ℂ)) =ᶠ[𝓝 b] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds (by rw [hb]; linarith : U < b)) fun x hx => by
        simp [deriv_eq_zero_of_support hx hH0]
    rw [h.deriv_eq, deriv_const]
  have hφa : |v - a ^ 2 / 4| = 41 * u0 ^ 2 / 1600 := by
    rw [hv, ha]
    have : u0 ^ 2 / 4 - (21 / 20 * u0) ^ 2 / 4 = -(41 * u0 ^ 2 / 1600) := by ring
    rw [this, abs_neg, abs_of_pos (by positivity)]
  have hint_pt : ∀ x ∈ Icc a b,
      ‖Complex.exp (Complex.I * (ph v x : ℂ)) * ibpStep (ph v) (ibpStep (ph v) (deriv H)) x‖ ≤
        ((104 * 22 ^ 3 * 44) ^ 2 * D) * x ^ (σ + p - 7) := fun x hx => by
    rw [norm_mul, norm_expI, one_mul]
    exact (regIV_pt hv hu0 hD hH hx.1).2
  have hnot0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]; intro h0; linarith [h0.1, ha0]
  have hne : σ + p - 7 ≠ -1 := fun h => hps (by linarith)
  have hgi : IntervalIntegrable (fun x : ℝ => ((104 * 22 ^ 3 * 44) ^ 2 * D) * x ^ (σ + p - 7))
      volume a b := (intervalIntegral.intervalIntegrable_rpow (Or.inr hnot0)).const_mul _
  have hI := intervalIntegral.norm_integral_le_of_norm_le hab
    (Eventually.of_forall fun x hx => hint_pt x ⟨hx.1.le, hx.2⟩) hgi
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hne, hnot0⟩),
    show σ + p - 7 + 1 = σ + p - 6 by ring] at hI
  have hval : ((104 * 22 ^ 3 * 44) ^ 2 * D) * ((b ^ (σ + p - 6) - a ^ (σ + p - 6)) / (σ + p - 6)) ≤
      ((104 * 22 ^ 3 * 44) ^ 2 * D) * ((b ^ (σ + p - 6) + a ^ (σ + p - 6)) / |σ + p - 6|) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (le_abs_self _).trans ?_
    rw [abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    have h1 := Real.rpow_nonneg hb0.le (σ + p - 6)
    have h2 := Real.rpow_nonneg ha0.le (σ + p - 6)
    rw [abs_le]; constructor <;> linarith
  -- boundary terms
  have hTa1 := bdry_norm v a (deriv H a)
  have hTa2 := bdry_norm v a (ibpStep (ph v) (deriv H) a)
  have hTb1 := bdry_norm v b (deriv H b)
  have hTb2 := bdry_norm v b (ibpStep (ph v) (deriv H) b)
  have hz1 : ‖deriv H b‖ / |v - b ^ 2 / 4| = 0 := by rw [hH'b, norm_zero, zero_div]
  have hz2 : ‖ibpStep (ph v) (deriv H) b‖ / |v - b ^ 2 / 4| = 0 := by
    rw [hh3b, norm_zero, zero_div]
  have hH'a : ‖deriv H a‖ ≤ D * a ^ (σ + p - 1) := by
    have h0 := hH.hhk ha0 (j := 0) (by norm_num)
    simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at h0
    rw [max_eq_left hau.le] at h0
    have hxp : a ^ (σ - 1) * a ^ p = a ^ (σ + p - 1) := by rw [← Real.rpow_add ha0]; ring_nf
    calc _ ≤ D * a ^ (σ - 1) * a ^ p := h0
      _ = D * a ^ (σ + p - 1) := by rw [mul_assoc, hxp]
  have hh3a := regIV_h3 hv hu0 hD hH (x := a) le_rfl
  have hden : 0 < 41 * u0 ^ 2 / 1600 := by positivity
  have hT1 : ‖deriv H a‖ / |v - a ^ 2 / 4| ≤ (1600 / 41 / u0 ^ 2) * D * a ^ (σ + p - 1) := by
    rw [hφa, div_le_iff₀ hden]
    calc ‖deriv H a‖ ≤ D * a ^ (σ + p - 1) := hH'a
      _ = (1600 / 41 / u0 ^ 2) * D * a ^ (σ + p - 1) * (41 * u0 ^ 2 / 1600) := by
          field_simp
  have hT2 : ‖ibpStep (ph v) (deriv H) a‖ / |v - a ^ 2 / 4| ≤
      (1600 / 41 / u0 ^ 2) * D * ((104 * 22 ^ 3 * 44) * a ^ (σ + p - 4)) := by
    rw [hφa, div_le_iff₀ hden]
    calc ‖ibpStep (ph v) (deriv H) a‖ ≤ (104 * 22 ^ 3 * 44) * D * a ^ (σ + p - 4) := hh3a
      _ = (1600 / 41 / u0 ^ 2) * D * ((104 * 22 ^ 3 * 44) * a ^ (σ + p - 4)) * (41 * u0 ^ 2 / 1600) := by
          field_simp
  rw [hswap, hibp1, hibp2]
  have hn1 := norm_add_le
    (Complex.exp (Complex.I * (ph v b : ℂ)) * (deriv H b / (Complex.I * ((deriv (ph v) b : ℝ) : ℂ))) -
      Complex.exp (Complex.I * (ph v a : ℂ)) * (deriv H a / (Complex.I * ((deriv (ph v) a : ℝ) : ℂ))))
    (Complex.I * (Complex.exp (Complex.I * (ph v b : ℂ)) *
        (ibpStep (ph v) (deriv H) b / (Complex.I * ((deriv (ph v) b : ℝ) : ℂ))) -
      Complex.exp (Complex.I * (ph v a : ℂ)) *
        (ibpStep (ph v) (deriv H) a / (Complex.I * ((deriv (ph v) a : ℝ) : ℂ))) +
      Complex.I * ∫ x in a..b, Complex.exp (Complex.I * (ph v x : ℂ)) *
        ibpStep (ph v) (ibpStep (ph v) (deriv H)) x))
  have hn2 := norm_sub_le
    (Complex.exp (Complex.I * (ph v b : ℂ)) * (deriv H b / (Complex.I * ((deriv (ph v) b : ℝ) : ℂ))))
    (Complex.exp (Complex.I * (ph v a : ℂ)) * (deriv H a / (Complex.I * ((deriv (ph v) a : ℝ) : ℂ))))
  rw [norm_mul, Complex.norm_I, one_mul] at hn1
  have hn3 := norm_add_le
    (Complex.exp (Complex.I * (ph v b : ℂ)) *
        (ibpStep (ph v) (deriv H) b / (Complex.I * ((deriv (ph v) b : ℝ) : ℂ))) -
      Complex.exp (Complex.I * (ph v a : ℂ)) *
        (ibpStep (ph v) (deriv H) a / (Complex.I * ((deriv (ph v) a : ℝ) : ℂ))))
    (Complex.I * ∫ x in a..b, Complex.exp (Complex.I * (ph v x : ℂ)) *
        ibpStep (ph v) (ibpStep (ph v) (deriv H)) x)
  have hn4 := norm_sub_le
    (Complex.exp (Complex.I * (ph v b : ℂ)) *
        (ibpStep (ph v) (deriv H) b / (Complex.I * ((deriv (ph v) b : ℝ) : ℂ))))
    (Complex.exp (Complex.I * (ph v a : ℂ)) *
        (ibpStep (ph v) (deriv H) a / (Complex.I * ((deriv (ph v) a : ℝ) : ℂ))))
  rw [norm_mul, Complex.norm_I, one_mul] at hn3
  linarith

end MidRem

end FormalResearch.SignUncertainty
