module

public import FormalResearch.ModularBootstrap.Mixtures.SingleLevelSrc
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHB

/-!
# `sr:single-level` for positive mixtures in the original parameter (`spectral_rigidity.tex`, Corollary `sr:single-level`)

For a positive finite mixture `M` (`(H_{w,mix})`), the paper states (a), (b) and `sr:ed1-asym` with the un-rebased
amplitude `A = A_orig` (`M.toSource.ampl`), charge `n = c̃` and offset `b = T_mix(c̃) - T_*(c̃)`.  The Lean source results
(`Mixtures/SingleLevelSrc`, `Mixtures/SourceNearOptMass`) are stated for the rebased common source
`M.rebase.commonSource` at charge `c̃ - 12 r_min` (`pmix:rebase`), with the rebased amplitude.

Check of the two forms (answer: they agree; the only difference is an `o(1)` shift of the Airy coordinate):
* amplitude: `A_reb(x) = e^{4π r_min x} A_orig(x)` (`MixtureData.rebase_ampl`);
* threshold: `T_mix` is unchanged (`MixtureData.rebase_T_V`), while `T_*(c̃) - T_*(c̃ - 12 r_min) = 12 ξ̄ r_min + o(1)`;
* exponent: `(2/3) arsinh 1 · 12 r_min - (π/ξ_*) · 12 ξ̄ r_min = 4π ξ_* r_min` and `(π/ξ_*) A_opt = 2π|a_1|/(3β)`
  exactly, so the rebased and un-rebased denominators of `sr:ed1-asym` differ by exactly the factor
  `((c̃ - 12 r_min)/c̃)^{1/6} → 1` (`edAsym_den_eq`);
* Jacobian: `J(c̃, t) = J(c̃ - 12 r_min, t)·((c̃ - 12 r_min)/c̃)^{1/6}` (`jAiry_eq_mul_ratio`);
* Airy coordinate: the rebased sets use `uAiry (c̃ - 12 r_min)`, the paper uses `uAiry c̃`; they differ by
  `β Δ (8ξ_*+6)/c̃^{1/3}` on bounded `u` (`uAiry_sub_small`), which is absorbed by a sandwich of the sets at two fixed radii.

Results: `sr_single_level_mixture_a` (positions, support, first atomic weight), `sr_single_level_mixture_b`
(first-cluster mass; its second conjunct is the `sr:ed1-asym` form) and `sr_single_level_mixture_asym`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.Special FormalResearch.SignUncertainty FixedWeight

namespace MixtureData

variable (M : MixtureData)

/-- Amplitude of the rebased mixture: `A_reb(x) = e^{4π r_min x} A_orig(x)`. -/
lemma rebase_ampl (x : ℝ) :
    M.rebase.toSource.ampl x = Real.exp (4 * π * M.rmin * x) * M.toSource.ampl x := by
  unfold ShiftSource.ampl
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show M.d j.1 * (-1 : ℝ) ^ j.2.card * Real.exp (-4 * π * (M.r j.1 - M.rmin + (M.Q j.1).shiftSum j.2) * x) =
    Real.exp (4 * π * M.rmin * x) *
      (M.d j.1 * (-1 : ℝ) ^ j.2.card * Real.exp (-4 * π * (M.r j.1 + (M.Q j.1).shiftSum j.2) * x))
  rw [show -4 * π * (M.r j.1 - M.rmin + (M.Q j.1).shiftSum j.2) * x =
      4 * π * M.rmin * x + -4 * π * (M.r j.1 + (M.Q j.1).shiftSum j.2) * x by ring, Real.exp_add]
  ring

end MixtureData

/-- `arsinh 1 = π ξ_*` (definition of `ξ_*`). -/
lemma arsinh_one_eq : Real.arsinh 1 = π * xiStar := by
  unfold xiStar; field_simp [Real.pi_pos.ne']

/-- `12 ξ̄ (π/ξ_*) = 4 π ξ_*`. -/
lemma twelve_xiBar_pi_div : 12 * xiBar * (π / xiStar) = 4 * π * xiStar := by
  unfold xiBar; field_simp [xiStar_pos.ne']; ring

/-- Cube roots: for `Δ ≥ 0`, `c^{1/3} - (c - Δ)^{1/3} → 0`. -/
lemma cbrt_sub_tendsto {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Tendsto (fun c : ℝ => c ^ ((1 : ℝ) / 3) - (c - Δ) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
  have hcube : Tendsto (fun c : ℝ => c ^ ((1 : ℝ) / 3)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hsq : Tendsto (fun c : ℝ => (c ^ ((1 : ℝ) / 3)) ^ 2) atTop atTop := by
    simpa only [sq] using hcube.atTop_mul_atTop₀ hcube
  have hbound : Tendsto (fun c : ℝ => Δ / (c ^ ((1 : ℝ) / 3)) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [eventually_ge_atTop Δ, eventually_gt_atTop (0 : ℝ)] with c hcΔ hc0
    have hb0 : 0 ≤ (c - Δ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
    have hba : (c - Δ) ^ ((1 : ℝ) / 3) ≤ c ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    linarith
  · filter_upwards [eventually_ge_atTop Δ, eventually_gt_atTop (0 : ℝ)] with c hcΔ hc0
    set a := c ^ ((1 : ℝ) / 3) with ha
    set b := (c - Δ) ^ ((1 : ℝ) / 3) with hb
    have ha0 : 0 < a := Real.rpow_pos_of_pos hc0 _
    have hb0 : 0 ≤ b := Real.rpow_nonneg (by linarith) _
    have hba : b ≤ a := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have ha3 : a ^ 3 = c := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    have hb3 : b ^ 3 = c - Δ := by
      rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hΔeq : Δ = (a - b) * (a ^ 2 + a * b + b ^ 2) := by
      have : Δ = a ^ 3 - b ^ 3 := by rw [ha3, hb3]; ring
      rw [this]; ring
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) (mul_nonneg ha0.le hb0), mul_nonneg (sub_nonneg.mpr hba) (sq_nonneg b)]

/-- Exact identity of the two denominators of `sr:ed1-asym` (paper: un-rebased amplitude `ao`, charge `c`,
offset `b`; Lean wrapper: rebased amplitude `ar = e^{4π r_min ξ_*} ao`, charge `c - 12 r_min`, same offset `b`).
The exponents differ by exactly `4π ξ_* r_min` and the charge powers by `((c-12 r_min)/c)^{1/6}`. -/
lemma edAsym_den_eq (rmin c b ao ar : ℝ) (hc : 0 < c) (hc' : 0 < c - 12 * rmin)
    (hr : ar = Real.exp (4 * π * rmin * xiStar) * ao) :
    ao * c ^ (-(1 / 6 : ℝ)) * Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c +
        (2 * π * |airyZero 1| / (3 * betaTip)) * c ^ ((1 : ℝ) / 3) + (π / xiStar) * (b - TStar c)) =
      ar * (c - 12 * rmin) ^ (-(1 / 6 : ℝ)) *
        Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * (c - 12 * rmin) +
          (2 * π * |airyZero 1| / (3 * betaTip)) * (c - 12 * rmin) ^ ((1 : ℝ) / 3) +
          (π / xiStar) * (b - TStar (c - 12 * rmin))) *
        ((c - 12 * rmin) / c) ^ ((1 : ℝ) / 6) := by
  have hE : (2 / 3 : ℝ) * Real.arsinh 1 * c +
      (2 * π * |airyZero 1| / (3 * betaTip)) * c ^ ((1 : ℝ) / 3) + (π / xiStar) * (b - TStar c) =
      ((2 / 3 : ℝ) * Real.arsinh 1 * (c - 12 * rmin) +
          (2 * π * |airyZero 1| / (3 * betaTip)) * (c - 12 * rmin) ^ ((1 : ℝ) / 3) +
          (π / xiStar) * (b - TStar (c - 12 * rmin))) + 4 * π * xiStar * rmin := by
    unfold TStar Aopt cStar xiBar
    rw [arsinh_one_eq]
    field_simp [xiStar_pos.ne', betaTip_pos.ne']
    ring
  have hP : c ^ (-(1 / 6 : ℝ)) = (c - 12 * rmin) ^ (-(1 / 6 : ℝ)) * ((c - 12 * rmin) / c) ^ ((1 : ℝ) / 6) := by
    rw [Real.div_rpow hc'.le hc.le, Real.rpow_neg hc.le, Real.rpow_neg hc'.le]
    have h1 : 0 < c ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hc _
    have h2 : 0 < (c - 12 * rmin) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hc' _
    field_simp
  have hao : ao * Real.exp (4 * π * xiStar * rmin) = ar := by
    rw [hr]
    rw [show 4 * π * xiStar * rmin = 4 * π * rmin * xiStar by ring]
    ring
  rw [hE, Real.exp_add, hP, ← hao]
  ring

/-- Airy coordinate transfer: `u_c(t) - u_{c-Δ}(t)` is `O(c^{-1/3})` uniformly on the set where `u_{c-Δ}` is
bounded, with the explicit bound `β Δ (s + 2|s - ξ_*|) / c^{1/3}`, `s = √(3t/(c-Δ))`. -/
lemma uAiry_sub_le {c Δ : ℝ} (hΔ : 0 ≤ Δ) (hc' : 0 < c - Δ) (t : ℝ) :
    |uAiry c t - uAiry (c - Δ) t| ≤
      betaTip * Δ * (√(3 * t / (c - Δ)) + 2 * |√(3 * t / (c - Δ)) - xiStar|) / c ^ ((1 : ℝ) / 3) := by
  have hc0 : 0 < c := by linarith
  have hcΔ : c - Δ ≤ c := by linarith
  set c' := c - Δ with hcdef
  set s := √(3 * t / c') with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hq0 : 0 ≤ c' / c := div_nonneg hc'.le hc0.le
  have hsc : √(3 * t / c) = s * √(c' / c) := by
    have : 3 * t / c = (3 * t / c') * (c' / c) := by field_simp
    rw [this, Real.sqrt_mul' _ hq0]
  set r := √(c' / c) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr (div_le_one_of_le₀ hcΔ hc0.le)
  have hr2 : r ^ 2 = c' / c := Real.sq_sqrt hq0
  set a := c ^ ((1 : ℝ) / 3) with ha
  set a' := c' ^ ((1 : ℝ) / 3) with ha'
  have ha0 : 0 < a := Real.rpow_pos_of_pos hc0 _
  have ha'0 : 0 < a' := Real.rpow_pos_of_pos hc' _
  have ha3 : a ^ 3 = c := by rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have ha'3 : a' ^ 3 = c' := by rw [ha', ← Real.rpow_natCast, ← Real.rpow_mul hc'.le]; norm_num
  have hp : c ^ ((2 : ℝ) / 3) = a ^ 2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hq : c' ^ ((2 : ℝ) / 3) = a' ^ 2 := by
    rw [ha', ← Real.rpow_natCast, ← Real.rpow_mul hc'.le]; norm_num
  have hΔeq : Δ = (a - a') * (a ^ 2 + a * a' + a' ^ 2) := by
    have : Δ = a ^ 3 - a' ^ 3 := by rw [ha3, ha'3]; ring
    rw [this]; ring
  have hab_nn : 0 ≤ a - a' := by
    have : a' ≤ a := Real.rpow_le_rpow hc'.le hcΔ (by norm_num)
    linarith
  have hcub : (a - a') * a ^ 2 ≤ Δ := by
    nlinarith [mul_nonneg hab_nn (mul_nonneg ha0.le ha'0.le), mul_nonneg hab_nn (sq_nonneg a')]
  have hsq : a ^ 2 - a' ^ 2 ≤ 2 * Δ / a := by
    have h1 : (a - a') * (a + a') ≤ 2 * Δ / a := by
      rw [le_div_iff₀ ha0]
      nlinarith [mul_le_mul_of_nonneg_right hcub (by linarith : (0:ℝ) ≤ a + a')]
    have : a ^ 2 - a' ^ 2 = (a - a') * (a + a') := by ring
    linarith
  have hsq0 : 0 ≤ a ^ 2 - a' ^ 2 := by nlinarith [mul_nonneg hab_nn (by linarith : (0:ℝ) ≤ a + a')]
  have h1r : 1 - r ≤ Δ / c := by
    have : Δ / c = 1 - c' / c := by rw [hcdef]; field_simp; ring
    rw [this, ← hr2]; nlinarith
  have hkey : uAiry c t - uAiry c' t =
      -betaTip * ((r - 1) * s * a ^ 2 + (s - xiStar) * (a ^ 2 - a' ^ 2)) := by
    unfold uAiry
    rw [hsc, hp, hq]
    ring
  rw [hkey, abs_mul, abs_neg, abs_of_pos betaTip_pos]
  have hA : |(r - 1) * s * a ^ 2| ≤ Δ * s / a := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_nonneg hs0, abs_sub_comm,
      abs_of_nonneg (by linarith : 0 ≤ 1 - r)]
    have hd : (1 - r) * a ^ 2 ≤ Δ / a := by
      have : Δ / c * a ^ 2 = Δ / a := by rw [← ha3]; field_simp
      nlinarith [mul_le_mul_of_nonneg_right h1r (sq_nonneg a)]
    have e : Δ * s / a = Δ / a * s := by ring
    nlinarith [mul_le_mul_of_nonneg_right hd hs0, e]
  have hB : |(s - xiStar) * (a ^ 2 - a' ^ 2)| ≤ |s - xiStar| * (2 * Δ / a) := by
    rw [abs_mul, abs_of_nonneg hsq0]
    exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
  have hfin : |(r - 1) * s * a ^ 2 + (s - xiStar) * (a ^ 2 - a' ^ 2)| ≤
      Δ * s / a + |s - xiStar| * (2 * Δ / a) :=
    (abs_add_le _ _).trans (add_le_add hA hB)
  have hβ : 0 < betaTip := betaTip_pos
  calc betaTip * |(r - 1) * s * a ^ 2 + (s - xiStar) * (a ^ 2 - a' ^ 2)|
      ≤ betaTip * (Δ * s / a + |s - xiStar| * (2 * Δ / a)) := mul_le_mul_of_nonneg_left hfin hβ.le
    _ = betaTip * Δ * (s + 2 * |s - xiStar|) / a := by ring
    _ = betaTip * Δ * (s + 2 * |s - xiStar|) / c ^ ((1 : ℝ) / 3) := rfl

/-- Uniform transfer of the Airy coordinate: if `|u_c(t)| ≤ K` or `|u_{c-Δ}(t)| ≤ K`, then (for `c` large,
depending on `K`, `Δ`) `|u_c(t) - u_{c-Δ}(t)| ≤ β Δ (8ξ_* + 6) / c^{1/3}`. -/
lemma uAiry_sub_small {c Δ K : ℝ} (hΔ : 0 ≤ Δ) (hc2 : 2 * Δ ≤ c) (hc1 : 1 ≤ c - Δ)
    (hA : K / betaTip ≤ (c - Δ) ^ ((2 : ℝ) / 3)) (hB : K / betaTip ≤ c ^ ((2 : ℝ) / 3)) (t : ℝ)
    (h : |uAiry c t| ≤ K ∨ |uAiry (c - Δ) t| ≤ K) :
    |uAiry c t - uAiry (c - Δ) t| ≤ betaTip * Δ * (8 * xiStar + 6) / c ^ ((1 : ℝ) / 3) := by
  have hc0 : 0 < c := by linarith
  have hc'0 : 0 < c - Δ := by linarith
  have hβ : 0 < betaTip := betaTip_pos
  have hξ : 0 < xiStar := xiStar_pos
  have hK_le : ∀ {q : ℝ}, 0 < q → K / betaTip ≤ q → K ≤ betaTip * q := fun {q} hq h' => by
    rw [div_le_iff₀ hβ] at h'; linarith
  -- the two sign-bounds on `s = √(3t/(c-Δ))` and `√(3t/c)`
  have hs_bd : √(3 * t / (c - Δ)) ≤ 2 * xiStar + 2 ∧ |√(3 * t / (c - Δ)) - xiStar| ≤ 3 * xiStar + 2 := by
    rcases h with h | h
    · -- via `u_c`: `√(3t/c) - ξ` bounded, `s ≤ 2 √(3t/c)`
      have hq0 : 0 < c ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
      have hu : |√(3 * t / c) - xiStar| ≤ 1 := by
        unfold uAiry at h
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hβ, abs_of_pos hq0] at h
        have hK' := hK_le hq0 hB
        have : |√(3 * t / c) - xiStar| * (betaTip * c ^ ((2 : ℝ) / 3)) ≤ 1 * (betaTip * c ^ ((2 : ℝ) / 3)) := by
          nlinarith
        exact le_of_mul_le_mul_right this (by positivity)
      have hr : 1 / 2 ≤ √((c - Δ) / c) := by
        rw [Real.le_sqrt (by norm_num) (div_nonneg hc'0.le hc0.le), le_div_iff₀ hc0]; nlinarith
      have hsc : √(3 * t / c) = √(3 * t / (c - Δ)) * √((c - Δ) / c) := by
        have : 3 * t / c = (3 * t / (c - Δ)) * ((c - Δ) / c) := by field_simp
        rw [this, Real.sqrt_mul' _ (div_nonneg hc'0.le hc0.le)]
      have hs0 : 0 ≤ √(3 * t / (c - Δ)) := Real.sqrt_nonneg _
      have hpos : 0 ≤ √(3 * t / c) := Real.sqrt_nonneg _
      have hup : √(3 * t / c) ≤ xiStar + 1 := by
        have := (abs_le.mp hu).2; linarith
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hr hs0]
      · have : |√(3 * t / (c - Δ)) - xiStar| ≤ √(3 * t / (c - Δ)) + xiStar := by
          rw [abs_le]; constructor <;> nlinarith [Real.sqrt_nonneg (3 * t / (c - Δ))]
        nlinarith [mul_le_mul_of_nonneg_left hr hs0]
    · have hq0 : 0 < (c - Δ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hc'0 _
      have hu : |√(3 * t / (c - Δ)) - xiStar| ≤ 1 := by
        unfold uAiry at h
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hβ, abs_of_pos hq0] at h
        have hK' := hK_le hq0 hA
        have : |√(3 * t / (c - Δ)) - xiStar| * (betaTip * (c - Δ) ^ ((2 : ℝ) / 3)) ≤
            1 * (betaTip * (c - Δ) ^ ((2 : ℝ) / 3)) := by nlinarith
        exact le_of_mul_le_mul_right this (by positivity)
      have hs0 : 0 ≤ √(3 * t / (c - Δ)) := Real.sqrt_nonneg _
      constructor
      · have := (abs_le.mp hu).2; linarith
      · linarith
  obtain ⟨hs1, hs2⟩ := hs_bd
  have hdiff := uAiry_sub_le hΔ hc'0 t
  have hM : betaTip * Δ * (√(3 * t / (c - Δ)) + 2 * |√(3 * t / (c - Δ)) - xiStar|) ≤
      betaTip * Δ * (8 * xiStar + 6) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hβ.le hΔ)
    linarith
  calc |uAiry c t - uAiry (c - Δ) t|
      ≤ betaTip * Δ * (√(3 * t / (c - Δ)) + 2 * |√(3 * t / (c - Δ)) - xiStar|) / c ^ ((1 : ℝ) / 3) := hdiff
    _ ≤ betaTip * Δ * (8 * xiStar + 6) / c ^ ((1 : ℝ) / 3) :=
        div_le_div_of_nonneg_right hM (Real.rpow_nonneg hc0.le _)

/-- Finiteness of a crossing measure on `[0, R]` (copy of the private `admissibleMeasure_Ici_sub_lt_top_src`). -/
lemma crossing_lt_top_of_subset_Icc (src : ShiftSource) (a : ℝ)
    (meas : SourceCrossingMeasure src a) {S : Set ℝ} {R : ℝ} (hS : S ⊆ Icc 0 R) : meas.ν S < ⊤ := by
  let B : ℝ := Real.exp (-2 * π * 1 * R)
  have hB_pos : 0 < B := Real.exp_pos _
  have hfin := meas.finite_laplace one_pos
  have hlin_lt : (∫⁻ t in Ici 0, ENNReal.ofReal (Real.exp (-2 * π * 1 * t)) ∂meas.ν) < ⊤ := by
    have h1 : (∫⁻ t in Ici 0, ‖Real.exp (-2 * π * 1 * t)‖ₑ ∂meas.ν) < ⊤ := hfin.2
    have hcongr : (∫⁻ t in Ici 0, ‖Real.exp (-2 * π * 1 * t)‖ₑ ∂meas.ν) =
        ∫⁻ t in Ici 0, ENNReal.ofReal (Real.exp (-2 * π * 1 * t)) ∂meas.ν :=
      lintegral_congr_ae (ae_of_all _ fun t => Real.eNorm_of_nonneg (Real.exp_pos _).le)
    rwa [hcongr] at h1
  have hsub_ge : S ⊆ {t ∈ Ici 0 | ENNReal.ofReal B ≤ ENNReal.ofReal (Real.exp (-2 * π * 1 * t))} := by
    intro t ht
    have ht_icc := hS ht
    refine ⟨ht_icc.1, ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)⟩
    nlinarith [Real.pi_pos, ht_icc.2]
  have hae : AEMeasurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-2 * π * 1 * t)))
      (meas.ν.restrict (Ici 0)) :=
    (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ =>
      Real.exp (-2 * π * 1 * t))).aemeasurable
  have hmarkov := mul_meas_ge_le_lintegral₀ hae (ENNReal.ofReal B)
  have hmeas_ge : meas.ν S ≤ (meas.ν.restrict (Ici 0))
      {t : ℝ | ENNReal.ofReal B ≤ ENNReal.ofReal (Real.exp (-2 * π * 1 * t))} := by
    have h1 : meas.ν S ≤ meas.ν ({t ∈ Ici 0 | ENNReal.ofReal B ≤ ENNReal.ofReal (Real.exp (-2 * π * 1 * t))}) :=
      measure_mono hsub_ge
    have hmeas_set : MeasurableSet {t : ℝ | ENNReal.ofReal B ≤ ENNReal.ofReal (Real.exp (-2 * π * 1 * t))} :=
      measurableSet_le measurable_const (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable
    rwa [Measure.restrict_apply hmeas_set, Set.inter_comm]
  have hmul_lt : ENNReal.ofReal B * meas.ν S < ⊤ :=
    (by gcongr : ENNReal.ofReal B * meas.ν S ≤ ENNReal.ofReal B * (meas.ν.restrict (Ici 0))
      {t : ℝ | ENNReal.ofReal B ≤ ENNReal.ofReal (Real.exp (-2 * π * 1 * t))}).trans_lt
      (hmarkov.trans_lt hlin_lt)
  rcases ENNReal.mul_lt_top_iff.mp hmul_lt with ⟨_, hlt⟩ | h0 | h0
  · exact hlt
  · exfalso
    have hle0 : B ≤ 0 := ENNReal.ofReal_eq_zero.mp h0
    linarith [hB_pos]
  · rw [h0]; exact ENNReal.zero_lt_top

/-- A crossing measure is finite on sets bounded above (it vanishes on `(-∞, 0)`). -/
lemma crossing_lt_top_of_bddAbove (src : ShiftSource) (a : ℝ) (meas : SourceCrossingMeasure src a)
    {S : Set ℝ} {R : ℝ} (hS : ∀ t ∈ S, t ≤ R) : meas.ν S < ⊤ := by
  have hsub : S ⊆ Icc 0 (max R 0) ∪ Iio 0 := by
    intro t ht
    rcases lt_or_ge t 0 with h0 | h0
    · exact Or.inr h0
    · exact Or.inl ⟨h0, (hS t ht).trans (le_max_left _ _)⟩
  calc meas.ν S ≤ meas.ν (Icc 0 (max R 0) ∪ Iio 0) := measure_mono hsub
    _ ≤ meas.ν (Icc 0 (max R 0)) + meas.ν (Iio 0) := measure_union_le _ _
    _ < ⊤ := by
      rw [meas.supp_nonneg, add_zero]
      exact crossing_lt_top_of_subset_Icc src a meas subset_rfl

/-- `toReal` sandwich for nested sets of finite measure. -/
lemma toReal_mono_sandwich {ν : Measure ℝ} {A B C : Set ℝ} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hC : ν C ≠ ⊤) : (ν A).toReal ≤ (ν B).toReal ∧ (ν B).toReal ≤ (ν C).toReal :=
  ⟨ENNReal.toReal_mono (ne_top_of_le_ne_top hC (measure_mono hBC)) (measure_mono hAB),
    ENNReal.toReal_mono hC (measure_mono hBC)⟩

/-- If `u_c(t) = -β(√(3t/c) - ξ_*) c^{2/3}` lies in `(a₁ - r, a₁ + r)` and `β c^{2/3} ≥ |a₁| + r`, then `t ≤ c(ξ_*+1)²/3`. -/
lemma t_le_of_uAiry_near {c r t : ℝ} (hc : 0 < c) (hβc : |airyZero 1| + r ≤ betaTip * c ^ ((2 : ℝ) / 3))
    (h : |uAiry c t - airyZero 1| < r) : t ≤ c * (xiStar + 1) ^ 2 / 3 := by
  have hP : 0 < c ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hc _
  have hβ : 0 < betaTip := betaTip_pos
  have hu := (abs_lt.mp h).1
  unfold uAiry at hu
  have hX : √(3 * t / c) - xiStar < 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : betaTip * c ^ ((2 : ℝ) / 3) ≤ betaTip * c ^ ((2 : ℝ) / 3) * (√(3 * t / c) - xiStar) :=
      le_mul_of_one_le_right (by positivity) hcon
    have h2 : -(|airyZero 1| + r) ≥ -(betaTip * c ^ ((2 : ℝ) / 3) * (√(3 * t / c) - xiStar)) := by
      nlinarith [neg_abs_le (airyZero 1)]
    nlinarith [neg_abs_le (airyZero 1)]
  have hs0 : 0 ≤ √(3 * t / c) := Real.sqrt_nonneg _
  by_cases ht : 0 ≤ t
  · have hsq : (√(3 * t / c)) ^ 2 = 3 * t / c := Real.sq_sqrt (by positivity)
    have hlt : √(3 * t / c) < xiStar + 1 := by linarith
    have : 3 * t / c < (xiStar + 1) ^ 2 := by
      rw [← hsq]; exact pow_lt_pow_left₀ hlt hs0 (by norm_num)
    rw [div_lt_iff₀ hc] at this
    nlinarith
  · have : 0 ≤ c * (xiStar + 1) ^ 2 / 3 := by positivity
    linarith [not_le.mp ht]

/-- `jAiry` ratio under the charge shift: `J(c, t) = J(c - Δ, t) · ((c - Δ)/c)^{1/6}`. -/
lemma jAiry_eq_mul_ratio {c Δ : ℝ} (hc' : 0 < c - Δ) (hc : 0 < c) (t : ℝ) :
    jAiry c t = jAiry (c - Δ) t * ((c - Δ) / c) ^ ((1 : ℝ) / 6) := by
  unfold jAiry
  set x := (c - Δ) / c with hx
  have hx0 : 0 < x := div_pos hc' hc
  have hsc : √(3 * t / c) = √(3 * t / (c - Δ)) * √x := by
    have : 3 * t / c = (3 * t / (c - Δ)) * x := by rw [hx]; field_simp
    rw [this, Real.sqrt_mul' _ hx0.le]
  have hsqrt : √x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
  have hcr : c ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) = (c - Δ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.mul_rpow hc.le hx0.le, hx, mul_div_cancel₀ _ hc.ne']
  have hfac : x ^ ((1 : ℝ) / 2) = x ^ ((1 : ℝ) / 6) * x ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hx0]; norm_num
  rw [hsc, hsqrt, hfac]
  have hb : 0 < x ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hx0 _
  calc 2 * (√(3 * t / (c - Δ)) * (x ^ ((1 : ℝ) / 6) * x ^ ((1 : ℝ) / 3))) * c ^ ((1 : ℝ) / 3) / (3 * betaTip)
      = 2 * √(3 * t / (c - Δ)) * (c ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3)) * x ^ ((1 : ℝ) / 6) / (3 * betaTip) := by
        ring
    _ = 2 * √(3 * t / (c - Δ)) * (c - Δ) ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 6) / (3 * betaTip) := by
        rw [hcr]
    _ = _ := by ring

/-- Positivity of the denominator from a positive limit of `D n / E n` with `D n ≥ 0`. -/
lemma pos_of_div_tendsto {D E : ℕ → ℝ} {L : ℝ} (hD : ∀ᶠ n in atTop, 0 ≤ D n) (hL : 0 < L)
    (h : Tendsto (fun n => D n / E n) atTop (𝓝 L)) : ∀ᶠ n in atTop, 0 < E n := by
  filter_upwards [hD, h.eventually (lt_mem_nhds hL)] with n hD' hpos
  by_contra hn
  push Not at hn
  have : D n / E n ≤ 0 := div_nonpos_of_nonneg_of_nonpos hD' hn
  linarith

/-- Squeeze: if `Dl/E → L`, `Dh/E → L`, `Dl ≤ Dm ≤ Dh` and `q → 1`, then `Dm/(E q) → L`. -/
lemma sandwich_div_limit {Dl Dm Dh E q : ℕ → ℝ} {L : ℝ}
    (hl : Tendsto (fun n => Dl n / E n) atTop (𝓝 L)) (hh : Tendsto (fun n => Dh n / E n) atTop (𝓝 L))
    (hq : Tendsto q atTop (𝓝 1)) (hqpos : ∀ᶠ n in atTop, 0 < q n) (hEpos : ∀ᶠ n in atTop, 0 < E n)
    (hlm : ∀ᶠ n in atTop, Dl n ≤ Dm n) (hmh : ∀ᶠ n in atTop, Dm n ≤ Dh n) :
    Tendsto (fun n => Dm n / (E n * q n)) atTop (𝓝 L) := by
  have hqinv : Tendsto (fun n => (q n)⁻¹) atTop (𝓝 1) := by
    simpa using hq.inv₀ one_ne_zero
  have hlo : Tendsto (fun n => Dl n / E n * (q n)⁻¹) atTop (𝓝 L) := by
    simpa using hl.mul hqinv
  have hup : Tendsto (fun n => Dh n / E n * (q n)⁻¹) atTop (𝓝 L) := by
    simpa using hh.mul hqinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [hlm, hEpos, hqpos] with n hn hE hq0
    rw [← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_right hn (mul_pos hE hq0).le
  · filter_upwards [hmh, hEpos, hqpos] with n hn hE hq0
    rw [← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_right hn (mul_pos hE hq0).le

/-- **`sr:single-level` (b), positive mixtures, in the original parameter** (`spectral_rigidity.tex`,
Corollary `sr:single-level`, with the un-rebased amplitude `A_orig`, charge `n = c̃` and offset
`b = T_mix(c̃) - T_*(c̃)`).  For crossing measures `ν_n` of the mixture `M` at charges `c̃_n → ∞` with gaps
`τ_n ≥ T_mix(c̃_n) - η_n`, `0 ≤ η_n ≤ e^{-γ c̃_n^{1/3}}`, `γ > 2πr/(3β)`, `0 < r < |a_1 - a_2|`, the raw first
cluster mass `D_1(r) = ν_n{t : |u_{c̃_n}(t) - a_1| < r}` satisfies
* `D_1(r)/(2π V(c̃/12, T_mix) J(c̃, T_mix)) → Ai'(a_1)^{-2}` (`airyNodeWeight 0`), and
* the `sr:ed1-asym` normalisation with `A_orig`, `c̃`, `b = T_mix(c̃) - T_*(c̃)` tends to `1`.
Proof: the rebased Lean result of `mixture_one_level_near_opt_mass_rebased` at two radii `r/2 < r < r_+`,
sandwiched through `uAiry_sub_small`, and the exact identities `edAsym_den_eq`, `jAiry_eq_mul_ratio`. -/
theorem sr_single_level_mixture_b (M : MixtureData) {r γ : ℝ}
    (hr : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ m : SourceCrossingMeasure M.toSource (c n / 12),
      ν n = m.ν ∧ m.ν (Ici (M.toSource.T_V (c n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
        (2 * Real.pi * M.toSource.cardyV (c n / 12) (M.toSource.T_V (c n)) *
          jAiry (c n) (M.toSource.T_V (c n))))
      atTop (𝓝 (airyNodeWeight 0)) ∧
    Tendsto (fun n => (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
        (2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.w - 1) * M.toSource.ampl xiStar /
          (Real.sqrt 3 * betaTip) * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
          Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
            (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
            (Real.pi / xiStar) * (M.toSource.T_V (c n) - TStar (c n)))))
      atTop (𝓝 1) := by
  have hβ : 0 < betaTip := betaTip_pos
  have hπ : 0 < π := Real.pi_pos
  have hN : 0 < airyNodeWeight 0 := airyNodeWeight_pos 0
  have hΔ0 : 0 ≤ 12 * M.rmin := by linarith [M.rmin_nonneg]
  -- auxiliary radii `r/2 < r < rp`, with `2π rp/(3β) < γ`
  set m₀ : ℝ := min |airyZero 1 - airyZero 2| (3 * betaTip * γ / (2 * π)) with hm₀
  have hγ' : 2 * π * r < γ * (3 * betaTip) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * betaTip)).mp hγ
    linarith
  have hrm₀ : r < m₀ := lt_min hr_sep ((lt_div_iff₀ (by positivity)).mpr (by linarith))
  set rp : ℝ := (r + m₀) / 2 with hrp
  have hrrp : r < rp := by rw [hrp]; linarith
  have hrp_lt : rp < m₀ := by rw [hrp]; linarith
  have hrp_sep : rp < |airyZero 1 - airyZero 2| := lt_of_lt_of_le hrp_lt (min_le_left _ _)
  have hγp : 2 * π * rp / (3 * betaTip) < γ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : rp * (2 * π) < 3 * betaTip * γ := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp
        (lt_of_lt_of_le hrp_lt (min_le_right _ _))
      linarith
    nlinarith
  have hrm_pos : 0 < r / 2 := by linarith
  have hrm_sep : r / 2 < |airyZero 1 - airyZero 2| := by linarith [hr_sep]
  have hγm : 2 * π * (r / 2) / (3 * betaTip) < γ := by
    have : 2 * π * (r / 2) / (3 * betaTip) ≤ 2 * π * r / (3 * betaTip) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  -- rebased wrappers at the two radii
  have Wm := mixture_one_level_near_opt_mass_rebased M hrm_pos hrm_sep hγm hc hη ν hν
  have Wp := mixture_one_level_near_opt_mass_rebased M (by linarith : 0 < rp) hrp_sep hγp hc hη ν hν
  dsimp only at Wm Wp
  obtain ⟨Wm1, Wm2⟩ := Wm
  obtain ⟨Wp1, Wp2⟩ := Wp
  have hcpow : Tendsto (fun n => c n ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hc
  have hc'T : Tendsto (fun n => c n - (12 * M.rmin)) atTop atTop := by
    have := tendsto_atTop_add_const_right atTop (-(12 * M.rmin)) hc
    simpa [sub_eq_add_neg] using this
  have hc'pow : Tendsto (fun n => (c n - (12 * M.rmin)) ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hc'T
  have hεT : Tendsto (fun n => betaTip * (12 * M.rmin) * (8 * xiStar + 6) / c n ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num)).comp hc)
  have hKβ : ∀ᶠ n in atTop, (|airyZero 1| + rp) / betaTip ≤ (c n - (12 * M.rmin)) ^ ((2 : ℝ) / 3) :=
    hc'pow.eventually (eventually_ge_atTop _)
  have hKβ' : ∀ᶠ n in atTop, (|airyZero 1| + rp) / betaTip ≤ c n ^ ((2 : ℝ) / 3) :=
    hcpow.eventually (eventually_ge_atTop _)
  have hev : ∀ᶠ n in atTop, 2 * (12 * M.rmin) ≤ c n ∧ 1 ≤ c n - (12 * M.rmin) ∧
      betaTip * (12 * M.rmin) * (8 * xiStar + 6) / c n ^ ((1 : ℝ) / 3) < r / 2 ∧
      betaTip * (12 * M.rmin) * (8 * xiStar + 6) / c n ^ ((1 : ℝ) / 3) < rp - r := by
    filter_upwards [hc.eventually (eventually_ge_atTop (2 * (12 * M.rmin))), hc'T.eventually (eventually_ge_atTop 1),
      hεT.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < r / 2)),
      hεT.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < rp - r))] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  -- the sandwich of the rebased sets by the paper's sets (for each `n`, with the same measure)
  have hsand : ∀ᶠ n in atTop,
      (ν n {t : ℝ | |uAiry (c n - (12 * M.rmin)) t - airyZero 1| < r / 2}).toReal ≤
        (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal ∧
      (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal ≤
        (ν n {t : ℝ | |uAiry (c n - (12 * M.rmin)) t - airyZero 1| < rp}).toReal := by
    filter_upwards [hν, hev, hKβ, hKβ'] with n ⟨m, hνm, _⟩ ⟨h2Δ, h1, hε1, hε2⟩ hA hB
    rw [hνm]
    have hc'pos : 0 < c n - (12 * M.rmin) := by linarith
    have hc0 : 0 < c n := by linarith
    have hAB : {t : ℝ | |uAiry (c n - (12 * M.rmin)) t - airyZero 1| < r / 2} ⊆
        {t : ℝ | |uAiry (c n) t - airyZero 1| < r} := by
      intro t ht
      have ht' : |uAiry (c n - (12 * M.rmin)) t - airyZero 1| < r / 2 := ht
      have hK' : |uAiry (c n - (12 * M.rmin)) t| ≤ |airyZero 1| + rp := by
        have := abs_sub_abs_le_abs_sub (uAiry (c n - (12 * M.rmin)) t) (airyZero 1)
        linarith
      have hd := uAiry_sub_small hΔ0 h2Δ h1 hA hB t (Or.inr hK')
      have := abs_sub_le (uAiry (c n) t) (uAiry (c n - (12 * M.rmin)) t) (airyZero 1)
      show |uAiry (c n) t - airyZero 1| < r
      linarith
    have hBC : {t : ℝ | |uAiry (c n) t - airyZero 1| < r} ⊆
        {t : ℝ | |uAiry (c n - (12 * M.rmin)) t - airyZero 1| < rp} := by
      intro t ht
      have ht' : |uAiry (c n) t - airyZero 1| < r := ht
      have hK' : |uAiry (c n) t| ≤ |airyZero 1| + rp := by
        have := abs_sub_abs_le_abs_sub (uAiry (c n) t) (airyZero 1)
        linarith
      have hd := uAiry_sub_small hΔ0 h2Δ h1 hA hB t (Or.inl hK')
      have := abs_sub_le (uAiry (c n - (12 * M.rmin)) t) (uAiry (c n) t) (airyZero 1)
      rw [abs_sub_comm (uAiry (c n - (12 * M.rmin)) t) (uAiry (c n) t)] at this
      show |uAiry (c n - (12 * M.rmin)) t - airyZero 1| < rp
      linarith
    have hβc : |airyZero 1| + rp ≤ betaTip * (c n - (12 * M.rmin)) ^ ((2 : ℝ) / 3) := by
      have h := (div_le_iff₀ hβ).mp hA
      linarith [mul_comm betaTip ((c n - (12 * M.rmin)) ^ ((2 : ℝ) / 3))]
    have hCfin : m.ν {t : ℝ | |uAiry (c n - (12 * M.rmin)) t - airyZero 1| < rp} ≠ ⊤ := by
      apply ne_top_of_lt
      apply crossing_lt_top_of_bddAbove M.toSource (c n / 12) m
        (R := (c n - (12 * M.rmin)) * (xiStar + 1) ^ 2 / 3)
      intro t ht
      exact t_le_of_uAiry_near hc'pos hβc ht
    exact toReal_mono_sandwich hAB hBC hCfin
  -- the correction factor `q_n = ((c̃ - 12 r_min)/c̃)^{1/6} → 1`
  have hqT : Tendsto (fun n => (c n - (12 * M.rmin)) / c n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => (12 * M.rmin) * (c n)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hc).const_mul (12 * M.rmin)
    have h2 : Tendsto (fun n => 1 - (12 * M.rmin) * (c n)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    refine h2.congr' ?_
    filter_upwards [hc.eventually_gt_atTop 0] with n hn
    field_simp
  have hq : Tendsto (fun n => ((c n - (12 * M.rmin)) / c n) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) := by
    have := hqT.rpow_const (p := (1 : ℝ) / 6) (Or.inl one_ne_zero)
    simpa using this
  have hqpos : ∀ᶠ n in atTop, 0 < ((c n - (12 * M.rmin)) / c n) ^ ((1 : ℝ) / 6) := by
    filter_upwards [hev] with n hn
    have hc0 : 0 < c n := by linarith [hn.2.1, hΔ0]
    exact Real.rpow_pos_of_pos (div_pos (by linarith [hn.2.1]) hc0) _
  -- conjunct (b): the exact first-cluster normalisation
  have hJ : ∀ n, 0 < c n - (12 * M.rmin) → 0 < c n → jAiry (c n) (M.toSource.T_V (c n)) =
      jAiry (c n - (12 * M.rmin)) (M.toSource.T_V (c n)) * ((c n - (12 * M.rmin)) / c n) ^ ((1 : ℝ) / 6) :=
    fun n h1 h2 => jAiry_eq_mul_ratio h1 h2 _
  have hE1pos := pos_of_div_tendsto (L := airyNodeWeight 0)
    (Eventually.of_forall fun n => ENNReal.toReal_nonneg) hN Wm1
  have hconj1 := sandwich_div_limit (L := airyNodeWeight 0) Wm1 Wp1 hq hqpos hE1pos
    (by filter_upwards [hsand] with n hn using hn.1) (by filter_upwards [hsand] with n hn using hn.2)
  have hconj2pos := pos_of_div_tendsto (L := 1) (Eventually.of_forall fun n => ENNReal.toReal_nonneg)
    one_pos Wm2
  have hconj2 := sandwich_div_limit (L := 1) Wm2 Wp2 hq hqpos hconj2pos
    (by filter_upwards [hsand] with n hn using hn.1) (by filter_upwards [hsand] with n hn using hn.2)
  refine ⟨?_, ?_⟩
  · refine hconj1.congr' ?_
    filter_upwards [hev] with n hn
    have hc'pos : 0 < c n - (12 * M.rmin) := by linarith [hn.2.1]
    have hc0 : 0 < c n := by linarith
    rw [hJ n hc'pos hc0]
    congr 1
    ring
  · refine hconj2.congr' ?_
    filter_upwards [hev] with n hn
    have hc'pos : 0 < c n - (12 * M.rmin) := by linarith [hn.2.1]
    have hc0 : 0 < c n := by linarith
    have hr_amp : (2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.rebase.toSource.w - 1) *
        M.rebase.toSource.ampl xiStar / (Real.sqrt 3 * betaTip)) * airyNodeWeight 0 =
        Real.exp (4 * π * M.rmin * xiStar) * ((2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.w - 1) *
          M.toSource.ampl xiStar / (Real.sqrt 3 * betaTip)) * airyNodeWeight 0) := by
      have hw : M.rebase.toSource.w = M.w := rfl
      rw [hw, MixtureData.rebase_ampl]; ring
    have key := edAsym_den_eq M.rmin (c n) (M.toSource.T_V (c n))
      ((2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.w - 1) * M.toSource.ampl xiStar /
        (Real.sqrt 3 * betaTip)) * airyNodeWeight 0)
      ((2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.rebase.toSource.w - 1) *
        M.rebase.toSource.ampl xiStar / (Real.sqrt 3 * betaTip)) * airyNodeWeight 0)
      hc0 (by linarith) (by rw [hr_amp])
    rw [key]

/-- `|x y - N| ≤ |x - N| |y| + |N| |y - 1|`. -/
lemma abs_mul_sub_le_ratio (x y N : ℝ) : |x * y - N| ≤ |x - N| * |y| + |N| * |y - 1| := by
  rw [show x * y - N = (x - N) * y + N * (y - 1) by ring]
  exact (abs_add_le _ _).trans (le_of_eq (by rw [abs_mul, abs_mul]))

/-- Uniform ratio bound: if `|x - N| ≤ ε/4` and `|y - 1| ≤ min 1 (ε/(4(|N|+1)))` then `|x y - N| ≤ ε`. -/
lemma ratio_uniform_bound {N ε x y : ℝ} (hε : 0 < ε) (hx : |x - N| ≤ ε / 4)
    (hy : |y - 1| ≤ min 1 (ε / (4 * (|N| + 1)))) : |x * y - N| ≤ ε := by
  have hy1 : |y - 1| ≤ 1 := hy.trans (min_le_left _ _)
  have hy2 : |y - 1| ≤ ε / (4 * (|N| + 1)) := hy.trans (min_le_right _ _)
  have hyabs : |y| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub y 1
    simp only [abs_one] at this
    linarith
  have h1 : |x - N| * |y| ≤ ε / 4 * 2 := mul_le_mul hx hyabs (abs_nonneg _) (by positivity)
  have h2 : |N| * |y - 1| ≤ ε / 4 := by
    calc |N| * |y - 1| ≤ |N| * (ε / (4 * (|N| + 1))) := mul_le_mul_of_nonneg_left hy2 (abs_nonneg _)
      _ ≤ ε / 4 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg N]
  have := abs_mul_sub_le_ratio x y N
  linarith

/-- **`sr:single-level` (a), positive mixtures, in the original parameter** (`spectral_rigidity.tex`, Corollary
`sr:single-level`, with the un-rebased amplitude, charge `n = c̃` and `T_mix`).  For `R ∈ (|a_K|, |a_{K+1}|)`:
the positions `t_k(c̃)` (with `t_1 = T_mix(c̃)`) satisfy: every attaining crossing measure `ν` (vanishing on
`[T_mix, ∞)ᶜ`) has support in `{t ≥ T_mix, |u_{c̃}(t)| ≤ R}` equal to `{t_1, …, t_K}`, and the first atomic weight
`ν({T_mix}) / (2π V(c̃/12, T_mix) J(c̃, T_mix))` tends to `Ai'(a_1)^{-2}`, uniformly over attaining measures. -/
theorem sr_single_level_mixture_a (M : MixtureData) (K : ℕ) (hK : 1 ≤ K) {R : ℝ}
    (hlo : |airyZero K| < R) (hhi : R < |airyZero (K + 1)|) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ∃ tStar : Fin K → ℕ → ℝ,
      (∀ᶠ n in atTop, StrictMono (fun k => tStar k n) ∧ tStar ⟨0, hK⟩ n = M.toSource.T_V (c n) ∧
        ∀ k : Fin K, 0 < tStar k n ∧ |uAiry (c n) (tStar k n)| ≤ R) ∧
      (∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure M.toSource (c n / 12),
        m.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0 →
        m.ν.support ∩ {t ∈ Ici (M.toSource.T_V (c n)) | |uAiry (c n) t| ≤ R} =
          Set.range (fun k => tStar k n)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure M.toSource (c n / 12),
        m.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0 →
        |(m.ν {M.toSource.T_V (c n)}).toReal /
            (2 * Real.pi * M.toSource.cardyV (c n / 12) (M.toSource.T_V (c n)) *
              jAiry (c n) (M.toSource.T_V (c n))) - airyNodeWeight 0| ≤ ε) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀ with hC
  have hβ : 0 < betaTip := betaTip_pos
  have hΔ0 : 0 ≤ 12 * M.rmin := by linarith [M.rmin_nonneg]
  set Rm : ℝ := (|airyZero K| + R) / 2 with hRm
  set Rp : ℝ := (R + |airyZero (K + 1)|) / 2 with hRp
  have hRm1 : |airyZero K| < Rm := by rw [hRm]; linarith
  have hRm2 : Rm < R := by rw [hRm]; linarith
  have hRp1 : R < Rp := by rw [hRp]; linarith
  have hRp2 : Rp < |airyZero (K + 1)| := by rw [hRp]; linarith
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop := by
    have := tendsto_atTop_add_const_right atTop (-(12 * M.rmin)) hc
    simpa [sub_eq_add_neg] using this
  obtain ⟨tm, hm1, hm2, hm3⟩ := sr_single_level_src_a C K hK (hRm1) (hRm2.trans hhi) hc'
  obtain ⟨tp, hp1, hp2, -⟩ := sr_single_level_src_a C K hK (hRm1.trans (hRm2.trans hRp1)) hRp2 hc'
  have hcpow : Tendsto (fun n => c n ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hc
  have hc'pow : Tendsto (fun n => (c n - 12 * M.rmin) ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hc'
  have hεT : Tendsto (fun n => betaTip * (12 * M.rmin) * (8 * xiStar + 6) / c n ^ ((1 : ℝ) / 3))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num)).comp hc)
  have hδ : 0 < min (R - Rm) (Rp - R) := lt_min (by linarith) (by linarith)
  have hev : ∀ᶠ n in atTop, 2 * (12 * M.rmin) ≤ c n ∧ 1 ≤ c n - 12 * M.rmin ∧
      Rp / betaTip ≤ (c n - 12 * M.rmin) ^ ((2 : ℝ) / 3) ∧ Rp / betaTip ≤ c n ^ ((2 : ℝ) / 3) ∧
      betaTip * (12 * M.rmin) * (8 * xiStar + 6) / c n ^ ((1 : ℝ) / 3) < min (R - Rm) (Rp - R) := by
    filter_upwards [hc.eventually (eventually_ge_atTop (2 * (12 * M.rmin))),
      hc'.eventually (eventually_ge_atTop 1), hc'pow.eventually (eventually_ge_atTop (Rp / betaTip)),
      hcpow.eventually (eventually_ge_atTop (Rp / betaTip)), hεT.eventually (gt_mem_nhds hδ)] with n h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  -- Airy transfer between the paper's coordinate `u_c` and the rebased coordinate `u_{c-12 r_min}`
  have hT1 : ∀ᶠ n in atTop, ∀ t : ℝ, |uAiry (c n - 12 * M.rmin) t| ≤ Rm → |uAiry (c n) t| ≤ R := by
    filter_upwards [hev] with n hn t ht
    have hd := uAiry_sub_small hΔ0 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 t (Or.inr (ht.trans (by linarith)))
    have h2 := abs_sub_abs_le_abs_sub (uAiry (c n) t) (uAiry (c n - 12 * M.rmin) t)
    linarith [min_le_left (R - Rm) (Rp - R), hn.2.2.2.2]
  have hT2 : ∀ᶠ n in atTop, ∀ t : ℝ, |uAiry (c n) t| ≤ R → |uAiry (c n - 12 * M.rmin) t| ≤ Rp := by
    filter_upwards [hev] with n hn t ht
    have hd := uAiry_sub_small hΔ0 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 t (Or.inl (ht.trans (by linarith)))
    have h2 := abs_sub_abs_le_abs_sub (uAiry (c n - 12 * M.rmin) t) (uAiry (c n) t)
    rw [abs_sub_comm (uAiry (c n - 12 * M.rmin) t) (uAiry (c n) t)] at h2
    linarith [min_le_right (R - Rm) (Rp - R), hn.2.2.2.2]
  have hTc : ∀ n, C.src.T_V (c n - 12 * M.rmin) = M.toSource.T_V (c n) := fun n => M.rebase_T_V (c n)
  have hRmRp : Rm ≤ Rp := by linarith
  -- the support identity (second conjunct), for every attaining measure
  have P1 : ∀ᶠ n in atTop, StrictMono (fun k => tm k n) ∧ tm ⟨0, hK⟩ n = M.toSource.T_V (c n) ∧
      ∀ k : Fin K, 0 < tm k n ∧ |uAiry (c n) (tm k n)| ≤ R := by
    filter_upwards [hm1, hT1] with n hn hT
    obtain ⟨hmono, h0, hpos⟩ := hn
    exact ⟨hmono, h0.trans (hTc n), fun k => ⟨(hpos k).1, hT (tm k n) (hpos k).2⟩⟩
  have P2 : ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure M.toSource (c n / 12),
      m.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0 →
      m.ν.support ∩ {t ∈ Ici (M.toSource.T_V (c n)) | |uAiry (c n) t| ≤ R} =
        Set.range (fun k => tm k n) := by
    filter_upwards [hm2, hp2, hm1, hp1, hT1, hT2] with n Sl Sh hm1n hp1n hT1n hT2n
    intro m hm
    have hm' : (M.crossingRebaseAt m).ν (Ici (C.src.T_V (c n - 12 * M.rmin)))ᶜ = 0 := by
      rw [hTc n]; exact hm
    have Al := Sl (M.crossingRebaseAt m) hm'
    have Ah := Sh (M.crossingRebaseAt m) hm'
    rw [hTc n] at Al Ah
    change m.ν.support ∩ {t ∈ Ici (M.toSource.T_V (c n)) | |uAiry (c n - 12 * M.rmin) t| ≤ Rm} =
      Set.range (fun k => tm k n) at Al
    change m.ν.support ∩ {t ∈ Ici (M.toSource.T_V (c n)) | |uAiry (c n - 12 * M.rmin) t| ≤ Rp} =
      Set.range (fun k => tp k n) at Ah
    have hmonoL : StrictMono (fun k => tm k n) := hm1n.1
    have hmonoH : StrictMono (fun k => tp k n) := hp1n.1
    have hsub : Set.range (fun k => tm k n) ⊆ Set.range (fun k => tp k n) := by
      rw [← Al, ← Ah]
      intro x hx
      exact ⟨hx.1, hx.2.1, le_trans hx.2.2 hRmRp⟩
    have hcard : (Set.range (fun k => tp k n)).ncard ≤ (Set.range (fun k => tm k n)).ncard := by
      rw [Set.ncard_range_of_injective hmonoH.injective, Set.ncard_range_of_injective hmonoL.injective]
    have hEq : Set.range (fun k => tm k n) = Set.range (fun k => tp k n) :=
      Set.eq_of_subset_of_ncard_le hsub hcard (Set.finite_range _)
    apply Set.Subset.antisymm
    · intro x hx
      have hx2 : x ∈ m.ν.support ∩ {t ∈ Ici (M.toSource.T_V (c n)) | |uAiry (c n - 12 * M.rmin) t| ≤ Rp} :=
        ⟨hx.1, hx.2.1, hT2n x hx.2.2⟩
      rw [Ah] at hx2
      rw [hEq]
      exact hx2
    · intro x hx
      rw [← Al] at hx
      exact ⟨hx.1, hx.2.1, hT1n x hx.2.2⟩
  have hqT : Tendsto (fun n => (c n - 12 * M.rmin) / c n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => (12 * M.rmin) * (c n)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hc).const_mul (12 * M.rmin)
    have h2 : Tendsto (fun n => 1 - (12 * M.rmin) * (c n)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    refine h2.congr' ?_
    filter_upwards [hc.eventually_gt_atTop 0] with n hn
    field_simp
  have hq : Tendsto (fun n => ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) := by
    have := hqT.rpow_const (p := (1 : ℝ) / 6) (Or.inl one_ne_zero)
    simpa using this
  have hqinv : Tendsto (fun n => (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹) atTop (𝓝 1) := by
    simpa using hq.inv₀ one_ne_zero
  have hcpos : ∀ᶠ n in atTop, 0 < c n := by
    filter_upwards [hev] with n hn
    linarith [hn.2.1, hΔ0]
  have hqpos : ∀ᶠ n in atTop, 0 < ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6) := by
    filter_upwards [hev, hcpos] with n hn hc0
    exact Real.rpow_pos_of_pos (div_pos (by linarith [hn.2.1]) hc0) _
  have hV : ∀ n, C.src.cardyV ((c n - 12 * M.rmin) / 12) (M.toSource.T_V (c n)) =
      M.toSource.cardyV (c n / 12) (M.toSource.T_V (c n)) := by
    intro n
    show M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) _ = _
    rw [M.rebase_charge]
    exact M.rebase_cardyV _ _
  -- the first atomic weight, uniformly over attaining measures
  have P3 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure M.toSource (c n / 12),
      m.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0 →
      |(m.ν {M.toSource.T_V (c n)}).toReal /
          (2 * Real.pi * M.toSource.cardyV (c n / 12) (M.toSource.T_V (c n)) *
            jAiry (c n) (M.toSource.T_V (c n))) - airyNodeWeight 0| ≤ ε := by
    intro ε hε
    have hη : 0 < min 1 (ε / (4 * (|airyNodeWeight 0| + 1))) :=
      lt_min one_pos (by positivity)
    have hqev := (Metric.tendsto_nhds.mp hqinv) _ hη
    have hx := hm3 (ε / 4) (by positivity)
    filter_upwards [hx, hqev, hev, P1, hqpos, hcpos] with n hxn hyn hvn hP1n hqn hc0n
    intro m hm
    have hm' : (M.crossingRebaseAt m).ν (Ici (C.src.T_V (c n - 12 * M.rmin)))ᶜ = 0 := by
      rw [hTc n]; exact hm
    have hx' := hxn (M.crossingRebaseAt m) hm'
    rw [hP1n.2.1, hTc n, hV n] at hx'
    have hx2 : |(m.ν {M.toSource.T_V (c n)}).toReal /
        (2 * Real.pi * M.toSource.cardyV (c n / 12) (M.toSource.T_V (c n)) *
          jAiry (c n - 12 * M.rmin) (M.toSource.T_V (c n))) - airyNodeWeight 0| ≤ ε / 4 := hx'
    have hc'pos : 0 < c n - 12 * M.rmin := by linarith [hvn.2.1]
    have hJ : jAiry (c n) (M.toSource.T_V (c n)) =
        jAiry (c n - 12 * M.rmin) (M.toSource.T_V (c n)) * ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6) :=
      jAiry_eq_mul_ratio hc'pos hc0n _
    have hdiv : (m.ν {M.toSource.T_V (c n)}).toReal /
        (2 * Real.pi * M.toSource.cardyV (c n / 12) (M.toSource.T_V (c n)) *
          (jAiry (c n - 12 * M.rmin) (M.toSource.T_V (c n)) *
            ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))) =
        (m.ν {M.toSource.T_V (c n)}).toReal /
          (2 * Real.pi * M.toSource.cardyV (c n / 12) (M.toSource.T_V (c n)) *
            jAiry (c n - 12 * M.rmin) (M.toSource.T_V (c n))) *
          (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹ := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hJ, hdiv]
    have hy : |(((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹ - 1| ≤
        min 1 (ε / (4 * (|airyNodeWeight 0| + 1))) := by
      rw [Real.dist_eq] at hyn
      exact hyn.le
    exact ratio_uniform_bound hε hx2 hy
  exact ⟨tm, P1, P2, P3⟩



/-- **`sr:ed1-asym` for positive mixtures, original parameter** (the second conjunct of
`sr_single_level_mixture_b`): `D_1(r)/(amp·Ai'(a_1)^{-2}·c̃^{-1/6}·exp[(2/3) arsinh 1·c̃ + (2π|a_1|/(3β)) c̃^{1/3}
+ (π/ξ_*)(T_mix(c̃) - T_*(c̃))]) → 1` with `amp = 2√ξ_*(2ξ_*)^{w-1} A_orig(ξ_*)/(√3 β)`. -/
theorem sr_single_level_mixture_asym (M : MixtureData) {r γ : ℝ}
    (hr : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ m : SourceCrossingMeasure M.toSource (c n / 12),
      ν n = m.ν ∧ m.ν (Ici (M.toSource.T_V (c n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
        (2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.w - 1) * M.toSource.ampl xiStar /
          (Real.sqrt 3 * betaTip) * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
          Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
            (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
            (Real.pi / xiStar) * (M.toSource.T_V (c n) - TStar (c n)))))
      atTop (𝓝 1) :=
  (sr_single_level_mixture_b M hr hr_sep hγ hc hη ν hν).2

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.sr_single_level_mixture_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sr_single_level_mixture_a

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.sr_single_level_mixture_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sr_single_level_mixture_b

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.sr_single_level_mixture_asym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sr_single_level_mixture_asym

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.edAsym_den_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edAsym_den_eq

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.uAiry_sub_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uAiry_sub_small

end FormalResearch.ModularBootstrap.Mixtures
