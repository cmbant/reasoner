module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperB0Zero

/-!
# The `B0ev` clause of `C_pre`, relative form (C11 (2), `cts:regI-vdC`; `E4`)

Combines `upperCfu_Cpre_clause_neg` (`a < 0`) and `upperCfu_Cpre_clause_zero` (`a = 0`) with the lower bound
`‖B_{0,ev}(-a; a)‖ ≥ b₀ > 0` (`B0ev_saddle_norm_lower`, `B0_zero_zero_pos`): for every `a ≤ 0` small,
`|Re B_e(-â) - Re B_{0,ev}(-a; a)| ≤ C (δ + 1/k + M² + 1/c) ‖B_{0,ev}(-a; a)‖`, `â = a + ψ/c`, `ψ = ψ^up_δ(a)` for `a < 0`
(arbitrary bounded `ψ` at `a = 0`).  With `M = O(λ) = O(c^{-2/3})`, `k = 4π c x/3`, `δ = K c⁻¹ log c`, the bracket is
`O(c⁻¹ log c)`: this is the `(δ + c⁻¹)` clause of `E4` for `C_pre x = 2√(2/(3x)) Re B_e(-â; a)` (multiply by `2√(2/(3x))`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- **The `B0ev` clause of `C_pre`** (`E4`, `xiStar ≤ x` range, before inserting `a = a(x)`): see the module docstring.
`B0ev(-a;a)` is real.  The tuple `(B, B_e, B_o)` is the amplitude split of `upperCfu_amplitude_split` for the stated `(a, δ, k, ψ, F)` (its link to the
Hankel amplitude is `hrel`).  Class: proved. -/
theorem upperCfu_Cpre_clause :
    ∃ r m δ₀ a₀ Ψ C : ℝ, 0 < r ∧ 0 < m ∧ 0 < δ₀ ∧ 0 < a₀ ∧ 0 ≤ Ψ ∧ PsiUpBdd Ψ ∧ 0 < C ∧
      ∀ (a δ k c M ψ : ℝ) (F : ℂ → ℂ), a ≤ 0 → |a| < a₀ → 0 < δ → δ < δ₀ → etaDelta δ < m * r → 0 < k →
        0 < c → 4 * Ψ ≤ c * r ^ 2 → M ≤ 1 / 2 → (a < 0 → ψ = psiUp δ a) → |ψ| ≤ Ψ →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
        F (Complex.I / 2) = 0 → (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
        0 < sigmaDelta δ a ∧ 0 < ‖B0ev (-(a : ℂ)) (a : ℂ)‖ ∧ (B0ev (-(a : ℂ)) (a : ℂ)).im = 0 ∧ ∃ B Be Bo : ℂ → ℂ,
          DifferentiableOn ℂ B (ball (0 : ℂ) r) ∧
          DifferentiableOn ℂ Be (ball (0 : ℂ) (r ^ 2)) ∧ DifferentiableOn ℂ Bo (ball (0 : ℂ) (r ^ 2)) ∧
          (∀ s : ℂ, B s = Be (s ^ 2) + Complex.I * s * Bo (s ^ 2)) ∧
          (∀ s : ℝ, (s : ℂ) ∈ ball (0 : ℂ) r →
            B s * ((s : ℂ) + sigmaDelta δ a * Complex.I) ^ (-(1 / 2 : ℂ)) =
              starRingEnd ℂ (upperAmp δ F k (virV s (a : ℂ) + Complex.I / 2)) *
                deriv (fun t => virV t (a : ℂ)) s * Complex.exp (-(Complex.I * ψ * s))) ∧
          |(Be (-(((a + ψ / c : ℝ)) : ℂ))).re - (B0ev (-(a : ℂ)) (a : ℂ)).re| ≤
            C * (δ + 1 / k + M ^ 2 + 1 / c) * ‖B0ev (-(a : ℂ)) (a : ℂ)‖ := by
  obtain ⟨rn, mn, δn, an, Ψ, C₂n, K₀, K₁, hrn, hmn, hδn, han, hΨ, hΨb, hC₂n, hK₀, hK₁, hneg⟩ :=
    upperCfu_Cpre_clause_neg
  obtain ⟨rz, mz, δz, C₂z, C₁z, hrz, hmz, hδz, hC₂z, hC₁z, hzero⟩ := upperCfu_Cpre_clause_zero
  obtain ⟨b₀, ε, hb₀, hε, hlow⟩ := B0ev_saddle_norm_lower
  obtain ⟨L, hL, -, hB0ev0, -⟩ := B0_zero_zero_pos
  set r : ℝ := min rn rz with hrdef
  have hr : 0 < r := lt_min hrn hrz
  have hrn' : r ≤ rn := min_le_left _ _
  have hrz' : r ≤ rz := min_le_right _ _
  -- constants of the absolute error terms
  set Kn : ℝ := K₁ * Real.exp (1 / 2) / b₀ with hKn
  set Kz : ℝ := 4 * (C₁z * Real.exp (1 / 2 + Ψ * rz)) / rz ^ 2 * Ψ / L with hKz
  refine ⟨r, min (mn * rn / r) (mz * rz / r), min δn δz, min an ε, Ψ,
    max (max C₂n (C₂z)) (max Kn Kz) + 1, hr, lt_min (by positivity) (by positivity), lt_min hδn hδz,
    lt_min han hε, hΨ, hΨb, by positivity, ?_⟩
  intro a δ k c M ψ F ha ha0 hδ hδ₀ hη hk hc hΨc hM hψa hψ hFd hFb hFh hF0 hFre
  have hmr_n : (min (mn * rn / r) (mz * rz / r)) * r ≤ mn * rn := by
    have : (min (mn * rn / r) (mz * rz / r)) ≤ mn * rn / r := min_le_left _ _
    calc (min (mn * rn / r) (mz * rz / r)) * r ≤ (mn * rn / r) * r := mul_le_mul_of_nonneg_right this hr.le
      _ = mn * rn := by field_simp
  have hmr_z : (min (mn * rn / r) (mz * rz / r)) * r ≤ mz * rz := by
    have : (min (mn * rn / r) (mz * rz / r)) ≤ mz * rz / r := min_le_right _ _
    calc (min (mn * rn / r) (mz * rz / r)) * r ≤ (mz * rz / r) * r := mul_le_mul_of_nonneg_right this hr.le
      _ = mz * rz := by field_simp
  have hδ_n : δ < δn := hδ₀.trans_le (min_le_left _ _)
  have hδ_z : δ < δz := hδ₀.trans_le (min_le_right _ _)
  have ha_n : |a| < an := ha0.trans_le (min_le_left _ _)
  have ha_ε : |a| < ε := ha0.trans_le (min_le_right _ _)
  have hΨn : 4 * Ψ ≤ c * rn ^ 2 := hΨc.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr.le hrn' 2) hc.le)
  have hΨz : 4 * Ψ ≤ c * rz ^ 2 := hΨc.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr.le hrz' 2) hc.le)
  have hη_n : etaDelta δ < mn * rn := hη.trans_le hmr_n
  have hη_z : etaDelta δ < mz * rz := hη.trans_le hmr_z
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hFb (Complex.I / 2) (mem_ball_self (by norm_num)))
  have hCmax : max (max C₂n C₂z) (max Kn Kz) + 1 > 0 := by positivity
  rcases ha.lt_or_eq with hneg' | hzero'
  · -- `a < 0`
    obtain ⟨hσ, B, Be, Bo, hBd, hBed, hBod, hBsplit, hrel, -, hreal, hineq⟩ :=
      hneg a δ k c M F hneg' ha_n hδ hδ_n hη_n hk hc hΨn hM hFd hFb hFh hFre
    have hψeq : ψ = psiUp δ a := hψa hneg'
    subst hψeq
    have hlow' : b₀ ≤ ‖B0ev (-(a : ℂ)) (a : ℂ)‖ := hlow a hneg' (ha_ε)
    have hpos : 0 < ‖B0ev (-(a : ℂ)) (a : ℂ)‖ := hb₀.trans_le hlow'
    refine ⟨hσ, hpos, hreal, B, Be, Bo, hBd.mono (ball_subset_ball hrn'), hBed.mono (ball_subset_ball
      (pow_le_pow_left₀ hr.le hrn' 2)), hBod.mono (ball_subset_ball (pow_le_pow_left₀ hr.le hrn' 2)),
      hBsplit, fun s hs => hrel s (ball_subset_ball hrn' hs), ?_⟩
    set N : ℝ := ‖B0ev (-(a : ℂ)) (a : ℂ)‖ with hN
    set Cm : ℝ := max (max C₂n C₂z) (max Kn Kz) + 1 with hCm
    have hC1 : C₂n ≤ Cm := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
    have hC2 : Kn ≤ Cm := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
    have hC3 : 1 ≤ Cm := by
      have : 0 ≤ max (max C₂n C₂z) (max Kn Kz) := (le_max_of_le_left (le_max_of_le_left hC₂n.le))
      linarith
    have hK : K₁ * Real.exp M / c ≤ Kn * N / c := by
      rw [div_le_div_iff_of_pos_right hc]
      have h1 : K₁ * Real.exp M ≤ K₁ * Real.exp (1 / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hM) hK₁
      have h2 : K₁ * Real.exp (1 / 2) ≤ Kn * N := by
        rw [hKn, div_mul_eq_mul_div, le_div_iff₀ hb₀]
        exact mul_le_mul_of_nonneg_left hlow' (by positivity)
      exact h1.trans h2
    have hk1 : 0 < 1 / k := by positivity
    have e1 : C₂n * δ ≤ Cm * δ := mul_le_mul_of_nonneg_right hC1 hδ.le
    have e2 : 1 / k ≤ Cm * (1 / k) := le_mul_of_one_le_left hk1.le hC3
    have e3 : M ^ 2 ≤ Cm * M ^ 2 := le_mul_of_one_le_left (sq_nonneg M) hC3
    have e4 : Kn / c ≤ Cm * (1 / c) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right hC2 (by positivity)
    have hS : C₂n * δ + 1 / k + M ^ 2 + Kn / c ≤ Cm * (δ + 1 / k + M ^ 2 + 1 / c) := by
      linarith only [e1, e2, e3, e4]
    calc |(Be (-(((a + psiUp δ a / c : ℝ)) : ℂ))).re - (B0ev (-(a : ℂ)) (a : ℂ)).re|
        ≤ N * (C₂n * δ + 1 / k + M ^ 2) + K₁ * Real.exp M / c := by rw [hN]; exact hineq
      _ ≤ N * (C₂n * δ + 1 / k + M ^ 2) + Kn * N / c := by linarith
      _ = N * (C₂n * δ + 1 / k + M ^ 2 + Kn / c) := by ring
      _ ≤ N * (Cm * (δ + 1 / k + M ^ 2 + 1 / c)) := mul_le_mul_of_nonneg_left hS hpos.le
      _ = Cm * (δ + 1 / k + M ^ 2 + 1 / c) * N := by ring
  · -- `a = 0`
    subst hzero'
    obtain ⟨hσ, B, Be, Bo, hBd, hBed, hBod, hBsplit, hrel, -, -, hshift⟩ :=
      hzero 0 δ k ψ M Ψ c F rfl hδ hδ_z hη_z hk hc hψ hΨz hFd hFb hFh hF0 hFre
    have hB00 : B0ev (-(((0 : ℝ)) : ℂ)) (((0 : ℝ)) : ℂ) = (L : ℂ) := by
      rw [Complex.ofReal_zero, neg_zero]; exact hB0ev0
    have hN : ‖B0ev (-(((0 : ℝ)) : ℂ)) (((0 : ℝ)) : ℂ)‖ = L := by
      rw [hB00, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    have hpos : 0 < ‖B0ev (-(((0 : ℝ)) : ℂ)) (((0 : ℝ)) : ℂ)‖ := by rw [hN]; exact hL
    refine ⟨hσ, hpos, by rw [hB00]; exact Complex.ofReal_im L, B, Be, Bo, hBd.mono (ball_subset_ball hrz'), hBed.mono (ball_subset_ball
      (pow_le_pow_left₀ hr.le hrz' 2)), hBod.mono (ball_subset_ball (pow_le_pow_left₀ hr.le hrz' 2)),
      hBsplit, fun s hs => hrel s (ball_subset_ball hrz' hs), ?_⟩
    rw [hN] at hshift
    rw [hN]
    set Cm : ℝ := max (max C₂n C₂z) (max Kn Kz) + 1 with hCm
    have hC1 : C₂z ≤ Cm := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
    have hC2 : Kz ≤ Cm := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
    have hC3 : 1 ≤ Cm := by
      have : 0 ≤ max (max C₂n C₂z) (max Kn Kz) := (le_max_of_le_left (le_max_of_le_left hC₂n.le))
      linarith
    have hK : 4 * (C₁z * Real.exp (M + Ψ * rz)) / rz ^ 2 * (Ψ / c) ≤ Kz * L / c := by
      have h1 : Real.exp (M + Ψ * rz) ≤ Real.exp (1 / 2 + Ψ * rz) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : 4 * (C₁z * Real.exp (M + Ψ * rz)) / rz ^ 2 * (Ψ / c) ≤
          4 * (C₁z * Real.exp (1 / 2 + Ψ * rz)) / rz ^ 2 * (Ψ / c) := by
        gcongr
      refine h2.trans (le_of_eq ?_)
      rw [hKz]
      field_simp
    have hk1 : 0 < 1 / (2 * k) := by positivity
    have hk2 : 1 / (2 * k) ≤ 1 / k := by
      rw [div_le_div_iff₀ (by positivity) hk]; nlinarith
    have e1 : C₂z * δ ≤ Cm * δ := mul_le_mul_of_nonneg_right hC1 hδ.le
    have e2 : 1 / k ≤ Cm * (1 / k) := le_mul_of_one_le_left (by positivity) hC3
    have e3 : M ^ 2 ≤ Cm * M ^ 2 := le_mul_of_one_le_left (sq_nonneg M) hC3
    have e4 : Kz / c ≤ Cm * (1 / c) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right hC2 (by positivity)
    have hS : C₂z * δ + 1 / (2 * k) + Kz / c ≤ Cm * (δ + 1 / k + M ^ 2 + 1 / c) := by
      linarith only [e1, e2, e3, e4, hk2, sq_nonneg M]
    have hre : |(Be (-(((0 + ψ / c : ℝ)) : ℂ))).re - (B0ev (-(((0 : ℝ)) : ℂ)) (((0 : ℝ)) : ℂ)).re| ≤
        ‖Be (-(((0 + ψ / c : ℝ)) : ℂ)) - B0ev (-(((0 : ℝ)) : ℂ)) (((0 : ℝ)) : ℂ)‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm
        (Be (-(((0 + ψ / c : ℝ)) : ℂ)) - B0ev (-(((0 : ℝ)) : ℂ)) (((0 : ℝ)) : ℂ))
    calc _ ≤ ‖Be (-(((0 + ψ / c : ℝ)) : ℂ)) - B0ev (-(((0 : ℝ)) : ℂ)) (((0 : ℝ)) : ℂ)‖ := hre
      _ ≤ L * (C₂z * δ + 1 / (2 * k)) + 4 * (C₁z * Real.exp (M + Ψ * rz)) / rz ^ 2 * (Ψ / c) := hshift
      _ ≤ L * (C₂z * δ + 1 / (2 * k)) + Kz * L / c := by linarith
      _ = L * (C₂z * δ + 1 / (2 * k) + Kz / c) := by ring
      _ ≤ L * (Cm * (δ + 1 / k + M ^ 2 + 1 / c)) := mul_le_mul_of_nonneg_left hS hL.le
      _ = Cm * (δ + 1 / k + M ^ 2 + 1 / c) * L := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_Cpre_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_Cpre_clause

end FormalResearch.ModularBootstrap.FiveTerm
