module

public import FormalResearch.SignUncertainty.HankelNegFeasibleNonempty
public import FormalResearch.SignUncertainty.CeHankelDefs

/-!
# `prop:ce-finite-attainment`: nonemptiness of the Cohn-Elkies Hankel class with prescribed sites (Paper I)

Source: `CFT/sign_uncertainty/paper/ce_radius.tex`, `prop:ce-finite-attainment`, first part: "Nonemptiness forces `S` to be bounded
away from zero by continuity at the origin, and is automatic for bounded such `S` (including `S = ∅`), even with strict signs at
the sites and strict transform positivity", proved there by the Gaussian buffer `(eq:ce-gaussian-buffer)`
`h = w_b + (1 - b^{-2c})/(a^{-2c} - 1) w_a`, `w_b(Δ) = h_c(b²Δ)`.

* `IsHankelPairFn c h g`: continuous mutual Hankel transforms of finite mass (the fields of `IsHankelCEFeasible c T h g`
  without origin, positivity and tail), closed under sums and scalar multiples; the atoms are
  `(e^{-2π a ·}, a^{-c} e^{-2π · /a})` (`isHankelPairFn_atom`).
* `ceBase c μ`: the base pair `h_μ = α e^{-π μ s} - β e^{-π μ s/2}`, `α = 4^c - 1`, `β = 2^c - 1`, `ĥ_μ(0) = μ^{-c} h_μ(0)`,
  strictly positive transform, `h_μ ≤ 0` exactly beyond `L/μ`, `L = (2/π) log(2^c + 1)`.  This replaces the quadratic Gaussian
  `h_c` of `thm:ce-gaussian` in the buffer: only a strictly positive transform and a last sign radius are used, and the
  two-exponential pair has both for every real `c > 0` with elementary Hankel transforms (`besselHankelTransform_gauss`).
* `ceFeasible_sites_nonempty`: for real `c > 1/2` and `S ⊆ [δ, B]`, `δ > 0`, there are `T`, `h`, `g` with
  `IsHankelCEFeasible c T h g`, `h < 0` at every site and `g > 0` on `[0, ∞)`.  `S = ∅` is allowed.
* `exists_pos_lt_of_ceFeasible`: the converse clause: a site set carrying a feasible pair with `h ≤ 0` on `S` is bounded away
  from zero.

The other clauses are in `CeFiniteThreshold`, `CeFiniteTerminal`, `CeFiniteAttainment` (attainment and compactness) and
`CeFiniteEuclid` (integer `d`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.SignUncertainty

/-! ### Hankel pairs and Gaussian atoms -/

/-- Continuous mutual Hankel transforms of finite mass on `[0, ∞)` (no origin, sign or tail conditions). -/
structure IsHankelPairFn (c : ℝ) (h g : ℝ → ℝ) : Prop where
  h_cont : ContinuousOn h (Ici 0)
  g_cont : ContinuousOn g (Ici 0)
  h_int : IntegrableOn (fun Δ => h Δ * hankelRho0 c Δ) (Ioi 0)
  g_int : IntegrableOn (fun Δ => g Δ * hankelRho0 c Δ) (Ioi 0)
  g_eq : ∀ Δ ∈ Ici (0 : ℝ), besselHankelTransform c h Δ = g Δ
  h_eq : ∀ Δ ∈ Ici (0 : ℝ), besselHankelTransform c g Δ = h Δ

lemma besselHankelTransform_add {c : ℝ} (hc : 1 / 2 < c) {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun s => f s * hankelRho0 c s) (Ioi 0))
    (hg : IntegrableOn (fun s => g s * hankelRho0 c s) (Ioi 0)) (Δ : ℝ) :
    besselHankelTransform c (fun s => f s + g s) Δ =
      besselHankelTransform c f Δ + besselHankelTransform c g Δ := by
  unfold besselHankelTransform
  rw [← integral_add (integrableOn_mul_hankelKernel hc hf Δ) (integrableOn_mul_hankelKernel hc hg Δ)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only
  ring

lemma besselHankelTransform_const_mul {c : ℝ} (a : ℝ) (f : ℝ → ℝ) (Δ : ℝ) :
    besselHankelTransform c (fun s => a * f s) Δ = a * besselHankelTransform c f Δ := by
  unfold besselHankelTransform
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only
  ring

lemma IsHankelPairFn.add {c : ℝ} (hc : 1 / 2 < c) {h₁ g₁ h₂ g₂ : ℝ → ℝ} (H₁ : IsHankelPairFn c h₁ g₁)
    (H₂ : IsHankelPairFn c h₂ g₂) :
    IsHankelPairFn c (fun s => h₁ s + h₂ s) (fun s => g₁ s + g₂ s) where
  h_cont := H₁.h_cont.add H₂.h_cont
  g_cont := H₁.g_cont.add H₂.g_cont
  h_int := by
    refine (H₁.h_int.add H₂.h_int).congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  g_int := by
    refine (H₁.g_int.add H₂.g_int).congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  g_eq Δ hΔ := by
    rw [besselHankelTransform_add hc H₁.h_int H₂.h_int, H₁.g_eq Δ hΔ, H₂.g_eq Δ hΔ]
  h_eq Δ hΔ := by
    rw [besselHankelTransform_add hc H₁.g_int H₂.g_int, H₁.h_eq Δ hΔ, H₂.h_eq Δ hΔ]

lemma IsHankelPairFn.smul {c : ℝ} (k : ℝ) {h g : ℝ → ℝ} (H : IsHankelPairFn c h g) :
    IsHankelPairFn c (fun s => k * h s) (fun s => k * g s) where
  h_cont := continuousOn_const.mul H.h_cont
  g_cont := continuousOn_const.mul H.g_cont
  h_int := by
    have h : IntegrableOn (fun s => k * (h s * hankelRho0 c s)) (Ioi 0) := H.h_int.const_mul k
    refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
    ring
  g_int := by
    have h : IntegrableOn (fun s => k * (g s * hankelRho0 c s)) (Ioi 0) := H.g_int.const_mul k
    refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
    ring
  g_eq Δ hΔ := by rw [besselHankelTransform_const_mul, H.g_eq Δ hΔ]
  h_eq Δ hΔ := by rw [besselHankelTransform_const_mul, H.h_eq Δ hΔ]

/-- The Gaussian atom `(e^{-2π a s}, a^{-c} e^{-2π s/a})` is a Hankel pair, `c > 1/2`, `a > 0`. -/
theorem isHankelPairFn_atom {c a : ℝ} (hc : 1 / 2 < c) (ha : 0 < a) :
    IsHankelPairFn c (gaussA a) (fun s => a ^ (-c) * gaussA (1 / a) s) where
  h_cont := (by unfold gaussA; fun_prop : Continuous (gaussA a)).continuousOn
  g_cont := (by unfold gaussA; fun_prop : Continuous (fun s : ℝ => a ^ (-c) * gaussA (1 / a) s)).continuousOn
  h_int := integrableOn_gaussA_rho0 (by linarith) ha
  g_int := by
    have h : IntegrableOn (fun s => a ^ (-c) * (gaussA (1 / a) s * hankelRho0 c s)) (Ioi 0) :=
      (integrableOn_gaussA_rho0 (by linarith : 0 < c) (one_div_pos.mpr ha)).const_mul (a ^ (-c))
    refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
    ring
  g_eq Δ hΔ := by
    have h1 := besselHankelTransform_gauss (by linarith : 0 < c) ha (Δ := Δ) hΔ
    rw [h1]
    simp only [gaussA]
    congr 2
    field_simp
  h_eq Δ hΔ := by
    have h1 := besselHankelTransform_gauss (by linarith : 0 < c) (one_div_pos.mpr ha) (Δ := Δ) hΔ
    rw [besselHankelTransform_const_mul, h1]
    have hpow : a ^ (-c) * (1 / a) ^ (-c) = 1 := by
      rw [one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
      have : a ^ c ≠ 0 := (Real.rpow_pos_of_pos ha c).ne'
      field_simp
    simp only [gaussA]
    rw [← mul_assoc, hpow, one_mul]
    congr 2
    field_simp

/-! ### The base pair -/

lemma two_rpow_gt_one {c : ℝ} (hc : 0 < c) : 1 < (2 : ℝ) ^ c := Real.one_lt_rpow (by norm_num) hc

lemma four_rpow_eq (c : ℝ) : (4 : ℝ) ^ c = ((2 : ℝ) ^ c) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm, Real.rpow_mul (by norm_num)]
  norm_num

lemma div_two_rpow_neg {c μ : ℝ} (hμ : 0 < μ) : (μ / 2) ^ (-c) = μ ^ (-c) * (2 : ℝ) ^ c := by
  rw [Real.div_rpow hμ.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

lemma div_four_rpow_neg {c μ : ℝ} (hμ : 0 < μ) : (μ / 4) ^ (-c) = μ ^ (-c) * ((2 : ℝ) ^ c) ^ 2 := by
  rw [Real.div_rpow hμ.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), four_rpow_eq]
  field_simp

/-- Physical side of the base pair at scale `μ`: `h_μ = (4^c - 1) e^{-π μ s} - (2^c - 1) e^{-π μ s/2}`. -/
noncomputable def ceBaseH (c μ s : ℝ) : ℝ :=
  ((4 : ℝ) ^ c - 1) * gaussA (μ / 2) s + (-((2 : ℝ) ^ c - 1)) * gaussA (μ / 4) s

/-- Transform side of the base pair at scale `μ`. -/
noncomputable def ceBaseG (c μ s : ℝ) : ℝ :=
  ((4 : ℝ) ^ c - 1) * ((μ / 2) ^ (-c) * gaussA (1 / (μ / 2)) s) +
    (-((2 : ℝ) ^ c - 1)) * ((μ / 4) ^ (-c) * gaussA (1 / (μ / 4)) s)

theorem isHankelPairFn_base {c μ : ℝ} (hc : 1 / 2 < c) (hμ : 0 < μ) :
    IsHankelPairFn c (ceBaseH c μ) (ceBaseG c μ) :=
  ((isHankelPairFn_atom hc (by positivity : 0 < μ / 2)).smul ((4 : ℝ) ^ c - 1)).add hc
    ((isHankelPairFn_atom hc (by positivity : 0 < μ / 4)).smul (-((2 : ℝ) ^ c - 1)))

lemma ceBaseH_eq (c μ s : ℝ) :
    ceBaseH c μ s = (((2 : ℝ) ^ c) ^ 2 - 1) * Real.exp (-(π * μ * s / 2)) ^ 2 -
      ((2 : ℝ) ^ c - 1) * Real.exp (-(π * μ * s / 2)) := by
  unfold ceBaseH gaussA
  rw [four_rpow_eq, sq (Real.exp _), ← Real.exp_add]
  have e1 : -(2 * π * (μ / 2 * s)) = -(π * μ * s / 2) + -(π * μ * s / 2) := by ring
  have e2 : -(2 * π * (μ / 4 * s)) = -(π * μ * s / 2) := by ring
  rw [e1, e2]
  ring

lemma ceBaseH_zero (c μ : ℝ) : ceBaseH c μ 0 = ((2 : ℝ) ^ c) ^ 2 - (2 : ℝ) ^ c := by
  rw [ceBaseH_eq]; simp

lemma ceBaseG_eq {c μ : ℝ} (hμ : 0 < μ) (s : ℝ) :
    ceBaseG c μ s = μ ^ (-c) * (2 : ℝ) ^ c * ((2 : ℝ) ^ c - 1) * Real.exp (-(4 * π * s / μ)) *
      (((2 : ℝ) ^ c + 1) - (2 : ℝ) ^ c * Real.exp (-(4 * π * s / μ))) := by
  unfold ceBaseG gaussA
  rw [four_rpow_eq, div_two_rpow_neg hμ, div_four_rpow_neg hμ]
  have e1 : -(2 * π * (1 / (μ / 2) * s)) = -(4 * π * s / μ) := by field_simp; ring
  have e2 : -(2 * π * (1 / (μ / 4) * s)) = -(4 * π * s / μ) + -(4 * π * s / μ) := by field_simp; ring
  rw [e1, e2, Real.exp_add]
  ring

lemma ceBaseG_zero {c μ : ℝ} (hμ : 0 < μ) : ceBaseG c μ 0 = μ ^ (-c) * (((2 : ℝ) ^ c) ^ 2 - (2 : ℝ) ^ c) := by
  rw [ceBaseG_eq hμ]; simp; ring

lemma ceBaseG_pos {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) {s : ℝ} (hs : 0 ≤ s) : 0 < ceBaseG c μ s := by
  rw [ceBaseG_eq hμ]
  have hu := two_rpow_gt_one hc
  have hE0 : 0 < Real.exp (-(4 * π * s / μ)) := Real.exp_pos _
  have hE1 : Real.exp (-(4 * π * s / μ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 4 * π * s / μ := by positivity
    linarith
  have h1 : 0 < ((2 : ℝ) ^ c + 1) - (2 : ℝ) ^ c * Real.exp (-(4 * π * s / μ)) := by
    nlinarith only [hu, hE0, hE1, mul_le_mul_of_nonneg_left hE1 (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ c)]
  have h2 : 0 < μ ^ (-c) := Real.rpow_pos_of_pos hμ _
  have h3 : 0 < (2 : ℝ) ^ c - 1 := by linarith
  positivity

/-- The last sign radius `L = (2/π) log (2^c + 1)` of the base pair at scale `1`. -/
noncomputable def ceBaseL (c : ℝ) : ℝ := 2 * Real.log ((2 : ℝ) ^ c + 1) / π

lemma ceBaseL_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ ceBaseL c := by
  unfold ceBaseL
  have := two_rpow_gt_one hc
  have : 0 ≤ Real.log ((2 : ℝ) ^ c + 1) := Real.log_nonneg (by linarith)
  positivity

lemma ceBaseH_nonpos {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) {s : ℝ} (hs : ceBaseL c / μ ≤ s) :
    ceBaseH c μ s ≤ 0 := by
  rw [ceBaseH_eq]
  have hu := two_rpow_gt_one hc
  set F := Real.exp (-(π * μ * s / 2)) with hF
  have hF0 : 0 < F := Real.exp_pos _
  have hFle : (2 ^ c + 1) * F ≤ 1 := by
    have h1 : ceBaseL c ≤ μ * s := by rwa [div_le_iff₀ hμ, mul_comm] at hs
    have h2 : -(π * μ * s / 2) ≤ -Real.log ((2 : ℝ) ^ c + 1) := by
      have : 2 * Real.log ((2 : ℝ) ^ c + 1) ≤ π * (μ * s) := by
        have := (div_le_iff₀ Real.pi_pos).mp h1
        linarith
      linarith
    calc ((2 : ℝ) ^ c + 1) * F ≤ ((2 : ℝ) ^ c + 1) * Real.exp (-Real.log ((2 : ℝ) ^ c + 1)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by linarith)
      _ = 1 := by rw [Real.exp_neg, Real.exp_log (by linarith)]; field_simp
  have h3 : 0 < (2 : ℝ) ^ c - 1 := by linarith
  have : (((2 : ℝ) ^ c) ^ 2 - 1) * F ^ 2 - ((2 : ℝ) ^ c - 1) * F =
      ((2 : ℝ) ^ c - 1) * F * (((2 : ℝ) ^ c + 1) * F - 1) := by ring
  rw [this]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

lemma ceBaseH_le_one {c μ : ℝ} (hc : 0 < c) {s : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ) :
    ceBaseH c μ s ≤ ((2 : ℝ) ^ c) ^ 2 - 1 := by
  rw [ceBaseH_eq]
  have hu := two_rpow_gt_one hc
  have hF0 : 0 < Real.exp (-(π * μ * s / 2)) := Real.exp_pos _
  have hF1 : Real.exp (-(π * μ * s / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ π * μ * s / 2 := by positivity
    linarith
  set F := Real.exp (-(π * μ * s / 2))
  have hF2 : F ^ 2 ≤ 1 := by nlinarith only [hF0, hF1]
  have h1 : 0 ≤ ((2 : ℝ) ^ c) ^ 2 - 1 := by nlinarith only [hu]
  have h2 : 0 ≤ ((2 : ℝ) ^ c - 1) * F := mul_nonneg (by linarith) hF0.le
  nlinarith only [mul_le_mul_of_nonneg_left hF2 h1, h2]

lemma ceBaseH_site_le {c μ δ B s : ℝ} (hc : 0 < c) (hμ : 0 < μ) (hδ : 0 < δ)
    (hμδ : 2 * Real.log (2 * ((2 : ℝ) ^ c + 1)) / (π * δ) ≤ μ) (hs : δ ≤ s) (hsB : s ≤ B) :
    ceBaseH c μ s ≤ -(((2 : ℝ) ^ c - 1) * Real.exp (-(π * μ * B / 2)) / 2) := by
  rw [ceBaseH_eq]
  have hu := two_rpow_gt_one hc
  set F := Real.exp (-(π * μ * s / 2)) with hF
  have hF0 : 0 < F := Real.exp_pos _
  have hFlow : Real.exp (-(π * μ * B / 2)) ≤ F := by
    apply Real.exp_le_exp.mpr
    have : π * μ * s ≤ π * μ * B := mul_le_mul_of_nonneg_left hsB (by positivity)
    linarith
  have hFup : ((2 : ℝ) ^ c + 1) * F ≤ 1 / 2 := by
    have h1 : 2 * Real.log (2 * ((2 : ℝ) ^ c + 1)) ≤ π * δ * μ := by
      have := (div_le_iff₀ (by positivity : 0 < π * δ)).mp hμδ
      linarith [this, (by ring : μ * (π * δ) = π * δ * μ)]
    have h2 : -(π * μ * s / 2) ≤ -Real.log (2 * ((2 : ℝ) ^ c + 1)) := by
      have : π * μ * δ ≤ π * μ * s := mul_le_mul_of_nonneg_left hs (by positivity)
      nlinarith only [h1, this]
    calc ((2 : ℝ) ^ c + 1) * F ≤ ((2 : ℝ) ^ c + 1) * Real.exp (-Real.log (2 * ((2 : ℝ) ^ c + 1))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by linarith)]; field_simp
  have h3 : 0 < (2 : ℝ) ^ c - 1 := by linarith
  have e : (((2 : ℝ) ^ c) ^ 2 - 1) * F ^ 2 - ((2 : ℝ) ^ c - 1) * F =
      ((2 : ℝ) ^ c - 1) * F * (((2 : ℝ) ^ c + 1) * F - 1) := by ring
  rw [e]
  have h4 : ((2 : ℝ) ^ c - 1) * F * (((2 : ℝ) ^ c + 1) * F - 1) ≤ ((2 : ℝ) ^ c - 1) * F * (-(1 / 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : ((2 : ℝ) ^ c - 1) * Real.exp (-(π * μ * B / 2)) ≤ ((2 : ℝ) ^ c - 1) * F :=
    mul_le_mul_of_nonneg_left hFlow h3.le
  nlinarith only [h4, h5]

/-- **`prop:ce-finite-attainment`, nonemptiness** (`ce_radius.tex`): for real `c > 1/2` and a set `S` of sites bounded and
bounded away from zero (`δ ≤ s ≤ B`, `δ > 0`; `S = ∅` allowed) there is a feasible Cohn-Elkies Hankel pair
`IsHankelCEFeasible c T h g` (`h, g` continuous mutual Hankel transforms of finite mass, `h(0) = g(0) > 0`, `g ≥ 0`,
`h ≤ 0` on `[T, ∞)`) with strict signs at the sites, `h < 0` on `S`, and strictly positive transform, `g > 0` on
`[0, ∞)`.  Proved (unconditional), by the paper's buffer `h = w_λ + κ w_ν` with the two-exponential base pair `ceBase`
in place of the quadratic Gaussian `h_c`; the paper's Schwartz clause for integer `d` is not stated. -/
theorem ceFeasible_sites_nonempty {c : ℝ} (hc : 1 / 2 < c) {S : Set ℝ} {δ B : ℝ} (hδ : 0 < δ)
    (hS : ∀ s ∈ S, δ ≤ s ∧ s ≤ B) :
    ∃ (T : ℝ) (h g : ℝ → ℝ), IsHankelCEFeasible c T h g ∧ (∀ s ∈ S, h s < 0) ∧
      ∀ Δ : ℝ, 0 ≤ Δ → 0 < g Δ := by
  have hc0 : 0 < c := by linarith
  set u : ℝ := (2 : ℝ) ^ c with hu_def
  have hu : 1 < u := two_rpow_gt_one hc0
  have hu1 : 0 < u - 1 := by linarith
  have hu2 : 0 < u ^ 2 - 1 := by nlinarith only [hu]
  have hL := ceBaseL_nonneg hc0
  -- the large scale `λ` and the buffer weight `κ`
  set lam : ℝ := 1 + 2 * Real.log (2 * (u + 1)) / (π * δ) with hlam_def
  have hlog : 0 ≤ Real.log (2 * (u + 1)) := Real.log_nonneg (by linarith)
  have hlam1 : 1 < lam := by
    have : 0 ≤ 2 * Real.log (2 * (u + 1)) / (π * δ) := by positivity
    have h0 : 0 < 2 * Real.log (2 * (u + 1)) / (π * δ) ∨ 2 * Real.log (2 * (u + 1)) / (π * δ) = 0 :=
      this.lt_or_eq.imp id Eq.symm
    have hpos : 0 < Real.log (2 * (u + 1)) := Real.log_pos (by linarith)
    have : 0 < 2 * Real.log (2 * (u + 1)) / (π * δ) := by positivity
    linarith
  have hlam0 : 0 < lam := by linarith
  have hlam_ge : 2 * Real.log (2 * (u + 1)) / (π * δ) ≤ lam := by linarith
  set m' : ℝ := (u - 1) * Real.exp (-(π * lam * B / 2)) / 2 with hm'_def
  have hm' : 0 < m' := by positivity
  set κ : ℝ := m' / (2 * (u ^ 2 - 1)) with hκ_def
  have hκ : 0 < κ := by positivity
  have hlamc : 0 < 1 - lam ^ (-c) := by
    have : lam ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hlam1 (by linarith)
    linarith
  set σ : ℝ := 1 + (1 - lam ^ (-c)) / κ with hσ_def
  have hσ1 : 1 < σ := by have : 0 < (1 - lam ^ (-c)) / κ := by positivity
                         linarith
  set ν : ℝ := σ ^ (-(1 / c)) with hν_def
  have hν0 : 0 < ν := Real.rpow_pos_of_pos (by linarith) _
  have hν1 : ν < 1 := Real.rpow_lt_one_of_one_lt_of_neg hσ1 (by
    have : 0 < 1 / c := by positivity
    linarith)
  have hνσ : ν ^ (-c) = σ := by
    rw [hν_def, ← Real.rpow_mul (by linarith)]
    have : -(1 / c) * -c = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hpair := (isHankelPairFn_base hc hlam0).add hc ((isHankelPairFn_base hc hν0).smul κ)
  have hgpos : ∀ Δ : ℝ, 0 ≤ Δ → 0 < ceBaseG c lam Δ + κ * ceBaseG c ν Δ := fun Δ hΔ =>
    add_pos (ceBaseG_pos hc0 hlam0 hΔ) (mul_pos hκ (ceBaseG_pos hc0 hν0 hΔ))
  refine ⟨ceBaseL c / ν, fun s => ceBaseH c lam s + κ * ceBaseH c ν s,
    fun s => ceBaseG c lam s + κ * ceBaseG c ν s, ?_, ?_, hgpos⟩
  · refine ⟨hpair.h_cont, hpair.g_cont, hpair.h_int, hpair.g_int, hpair.g_eq, hpair.h_eq, ?_, hgpos 0 le_rfl,
      fun Δ hΔ => (hgpos Δ hΔ).le, fun Δ hΔ => ?_, by positivity⟩
    · simp only [ceBaseH_zero, ceBaseG_zero hlam0, ceBaseG_zero hν0, hνσ]
      have : κ * σ = κ + (1 - lam ^ (-c)) := by
        rw [hσ_def]; field_simp
      calc (u ^ 2 - u) + κ * (u ^ 2 - u) = (lam ^ (-c) + (κ + (1 - lam ^ (-c)))) * (u ^ 2 - u) := by ring
        _ = _ := by rw [← this]; ring
    · have hnu : ceBaseL c / lam ≤ Δ := by
        refine le_trans ?_ hΔ
        exact div_le_div_of_nonneg_left hL hν0 (by linarith)
      have h1 := ceBaseH_nonpos hc0 hlam0 hnu
      have h2 := ceBaseH_nonpos hc0 hν0 hΔ
      nlinarith only [h1, h2, hκ]
  · intro s hs
    obtain ⟨hs1, hs2⟩ := hS s hs
    have h1 := ceBaseH_site_le (c := c) (μ := lam) hc0 hlam0 hδ hlam_ge hs1 hs2
    have h2 := ceBaseH_le_one (c := c) (μ := ν) hc0 (hδ.le.trans hs1) hν0
    have h3 : κ * ceBaseH c ν s ≤ κ * (u ^ 2 - 1) := mul_le_mul_of_nonneg_left h2 hκ.le
    have h4 : κ * (u ^ 2 - 1) = m' / 2 := by
      rw [hκ_def]; field_simp
    have e : -(((2 : ℝ) ^ c - 1) * Real.exp (-(π * lam * B / 2)) / 2) = -m' := by rw [hm'_def]
    simp only
    nlinarith only [h1, h3, h4, hm', e]

/-- `prop:ce-finite-attainment`: nonemptiness forces `S` to be bounded away from zero ("by continuity at the origin"):
if `(h, g)` is a feasible pair with `h ≤ 0` on a set `S ⊆ (0, ∞)`, some `δ > 0` satisfies `δ ≤ s` for all `s ∈ S`. -/
theorem exists_pos_le_of_ceFeasible {c T : ℝ} {h g : ℝ → ℝ} (H : IsHankelCEFeasible c T h g) {S : Set ℝ}
    (hS : ∀ s ∈ S, h s ≤ 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, 0 ≤ s → δ ≤ s := by
  have hpos : 0 < h 0 := by rw [H.origin]; exact H.pos
  have hev : ∀ᶠ x in 𝓝[Ici 0] (0 : ℝ), 0 < h x := (H.h_cont 0 (mem_Ici.mpr le_rfl)).eventually (lt_mem_nhds hpos)
  obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ' / 2, by positivity, fun s hs hs0 => ?_⟩
  by_contra hlt
  push Not at hlt
  have : s ∈ Metric.ball (0 : ℝ) δ' ∩ Ici 0 := ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith, hs0⟩
  exact absurd (hS s hs) (not_le.mpr (hball this))

/-- info: 'FormalResearch.SignUncertainty.ceFeasible_sites_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceFeasible_sites_nonempty

end FormalResearch.SignUncertainty
