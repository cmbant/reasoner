module

public import FormalResearch.ModularBootstrap.GeneralWeight.LeadingDualId
public import FormalResearch.ModularBootstrap.FiveTerm.LowerKedgeOuter
public import FormalResearch.ModularBootstrap.FiveTerm.OuterRestDeriv

/-!
# Fixed-`δ_0` Outer Stationary Phase for General-Weight `gwKedgeEps` (`cts:Kedge-outer`, Step A6.1)

Parameterises the Virasoro outer stationary-phase theorem (`virasoro_kedge_outer_kernel_asymp` in
`FiveTerm/LowerKedgeOuter.lean`) to the general-weight edge kernel `gwKedgeEps prob.w (nullAmp prob)`:

* `abs_bdryF_decay_inv_sq`, `bdryF_D2_inv_sq`: `O((1 + τ)⁻²)` decay of `bdryF` and its derivatives
  under `O((1 + |t|)⁻²)` derivative bounds on `ℝ`.
* `continuous_thetaOutWA_data`: global `C²` branch `thetaOutWAT prob` of
  `arg(GoutWA prob.w (nullAmp prob) (i tanh(π τ / 4)))` with `|Θ₁(τ)|, |Θ₂(τ)| ≤ C / (1 + τ)²`
  for `τ ≥ 0`.
* `expThetaOutWA_D2_global`, `expThetaOutWA_oscAmpBound`, `nullAmp_D2_global`,
  `nullAmp_oscAmpBound`: uniform `D2` and `OscAmpBound` packages for the general-weight outer phase
  and null-vector amplitude factors.
* `generalWeight_kedge_outer_of_delta`: for every `prob : FixedWeightProblem` and `δ_hi > 0`,
  `gwKedgeEps prob.w (nullAmp prob) c ε x' = lowerWeps ε (lowerY x') * sin(lowerThetaEps (GoutWA ...) ε (lowerY x') - 2π c cumulN x') + O_{prob, δ_hi}(c⁻¹)`
  uniformly for `ε ∈ (0, 1/2)` and `x' ≥ ξ_* + δ_hi`.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.CtOsc

noncomputable section

/-! ### 1. `O((1 + τ)⁻²)` decay of `bdryF` and `C²` regularity -/

private lemma abs_bdryF_decay_inv_sq {g g' : ℝ → ℝ} {B0 B1 : ℝ}
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hd : ∀ t, HasDerivAt g (g' t) t)
    (hg0 : ∀ t, |g t| ≤ B0)
    (hg1 : ∀ t, |g' t| ≤ B1 / (1 + |t|) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 ≤ τ → |bdryF g τ| ≤ C / (1 + τ) ^ 2 := by
  have hpi := Real.pi_pos
  have hc_g : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hg1_bdd : ∀ t, |g' t| ≤ B1 := fun t => (hg1 t).trans <| by
    have h1 : (1 : ℝ) ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
    exact div_le_self hB1 h1
  -- Auxiliary exponential-to-inverse-square bound: `e^{-π τ / 4} ≤ 32 / (π² (1 + τ)²)` for `τ ≥ 0`.
  have hexp_inv_sq : ∀ τ : ℝ, 0 ≤ τ → Real.exp (-(π / 4 * τ)) ≤ (1 + 64 / π ^ 2) / (1 + τ) ^ 2 := by
    intro τ hτ
    have h1 : 1 + (π / 4) * τ + ((π / 4) * τ) ^ 2 / 2 ≤ Real.exp ((π / 4) * τ) := by
      have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (π / 4) * τ) 3
      simpa [Finset.sum_range_succ, Nat.factorial] using this
    have hsq : (1 + τ) ^ 2 ≤ (1 + 64 / π ^ 2) * Real.exp ((π / 4) * τ) := by
      have h2 : (1 + τ) ^ 2 ≤ 2 + 2 * τ ^ 2 := by nlinarith [sq_nonneg (τ - 1)]
      have h3 : 2 ≤ 2 * Real.exp ((π / 4) * τ) := by nlinarith [Real.one_le_exp (by positivity : 0 ≤ (π / 4) * τ)]
      have h4 : 2 * τ ^ 2 ≤ (64 / π ^ 2) * (((π / 4) * τ) ^ 2 / 2) := by
        have hpi2 : π ^ 2 ≠ 0 := pow_ne_zero 2 hpi.ne'
        field_simp [hpi2]; ring_nf; linarith
      have h5 : ((π / 4) * τ) ^ 2 / 2 ≤ Real.exp ((π / 4) * τ) := by linarith [mul_nonneg (by positivity : 0 ≤ π / 4) hτ]
      have h6 : 2 * τ ^ 2 ≤ (64 / π ^ 2) * Real.exp ((π / 4) * τ) :=
        h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
      have h7 : 1 ≤ Real.exp ((π / 4) * τ) := Real.one_le_exp (by positivity)
      have h8 : (1 + τ) ^ 2 ≤ 1 * Real.exp ((π / 4) * τ) + (64 / π ^ 2) * Real.exp ((π / 4) * τ) := by
        have h9 : 2 * τ ≤ 1 + τ ^ 2 := by nlinarith [sq_nonneg (τ - 1)]
        have h10 : (π / 4) * τ ≤ Real.exp ((π / 4) * τ) - 1 := by linarith [Real.add_one_le_exp ((π / 4) * τ)]
        -- Simply use `(1 + τ)^2 ≤ (2 + 64 / π^2) * exp(π τ / 4)`? Wait: `1 + 64/π^2` works directly if we check `2 ≤ 64/π^2`!
        have hpi_lt : π < 4 := Real.pi_lt_four
        have hpi2_lt : π ^ 2 < 16 := by nlinarith
        have h2_le : 2 ≤ 64 / π ^ 2 - 2 := by
          rw [le_sub_iff_add_le, le_div_iff₀ (sq_pos_of_pos hpi)]; nlinarith
        nlinarith [Real.exp_pos ((π / 4) * τ)]
      linarith
    rw [le_div_iff₀ (by positivity), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith
  -- Integrability of `|s| / |sinh(π s)|` on `ℝ` (bounded by `StripBdry.majL 1`!).
  have hmaj_int : Integrable (StripBdry.majL 1) := StripBdry.integrable_majL 1
  set I_maj : ℝ := ∫ s : ℝ, StripBdry.majL 1 s
  have hImaj_nn : 0 ≤ I_maj := integral_nonneg fun s => by
    have := StripBdry.shift_integrand_le_lin (h := id) (h' := fun _ => 1) (B := 1)
      (fun t => hasDerivAt_id t) (fun _ => by simp) 0 s
    exact (abs_nonneg _).trans (by simpa using this)
  have hsinh_tail : ∀ s : ℝ, 1 / 2 ≤ |s| → 1 / |Real.sinh (π * s)| ≤ 4 * Real.exp (-(π * |s|)) := by
    intro s hs
    have hps : 1 ≤ π * |s| := by nlinarith [Real.pi_gt_three]
    have hsh_eq : |Real.sinh (π * s)| = Real.sinh (π * |s|) := by
      rcases le_total 0 s with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
      · rw [abs_of_nonpos h, mul_neg, Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr (by nlinarith))]
    rw [hsh_eq]
    have hsh_ge : (1 / 4 : ℝ) * Real.exp (π * |s|) ≤ Real.sinh (π * |s|) := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-(π * |s|)) ≤ (1 / 2 : ℝ) * Real.exp (π * |s|) := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        have : (2 : ℝ) ≤ Real.exp (π * |s|) := by linarith [Real.add_one_le_exp (π * |s|)]
        nlinarith [Real.exp_pos (π * |s|)]
      linarith
    have hsh_pos : 0 < Real.sinh (π * |s|) := lt_of_lt_of_le (by positivity) hsh_ge
    rw [div_le_iff₀ hsh_pos, Real.exp_neg]
    have : 4 * (Real.exp (π * |s|))⁻¹ * ((1 / 4) * Real.exp (π * |s|)) = 1 := by
      field_simp [(Real.exp_pos _).ne']
    nlinarith [Real.exp_pos (π * |s|)]
  -- Also `∫_{|s| ≥ R} e^{-π|s|} ds = (2/π) e^{-π R}` for `R ≥ 0`.
  have hexp_tail_int : ∀ R : ℝ, 0 ≤ R →
      ∫ s in {s : ℝ | R ≤ |s|}, Real.exp (-(π * |s|)) = (2 / π) * Real.exp (-(π * R)) := by
    intro R hR
    have hset : {s : ℝ | R ≤ |s|} = Iic (-R) ∪ Ici R := by
      ext s; simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
      constructor
      · rintro (h | h) <;> [exact Or.inr h; exact Or.inl (by linarith)]
      · rintro (h | h) <;> [exact Or.inr (by linarith); exact Or.inl h]
    rw [hset]
    have hdisj : Disjoint (Iio (-R)) (Ici R) := by
      rw [Set.disjoint_left]; intro s h1 h2; simp at h1 h2; linarith
    have hae : (Iic (-R) ∪ Ici R : Set ℝ) =ᵐ[volume] Iio (-R) ∪ Ici R := by
      filter_upwards [Iio_ae_eq_Iic (μ := volume) (a := -R)] with s hs
      exact ⟨fun h => h.elim (fun h1 => Or.inl (hs.mpr h1)) Or.inr,
        fun h => h.elim (fun h1 => Or.inl (hs.mp h1)) Or.inr⟩
    rw [setIntegral_congr_set hae]
    have hiR_oi : IntegrableOn (fun s : ℝ => Real.exp (-(π * |s|))) (Ioi R) := by
      refine (integrableOn_exp_mul_Ioi (by linarith : -π < 0) R).congr_fun (fun s hs => ?_) measurableSet_Ioi
      dsimp only; rw [abs_of_nonneg (hR.trans (mem_Ioi.mp hs).le)]; ring_nf
    have hiR : IntegrableOn (fun s : ℝ => Real.exp (-(π * |s|))) (Ici R) :=
      hiR_oi.congr_set_ae Ioi_ae_eq_Ici.symm
    have hiL : IntegrableOn (fun s : ℝ => Real.exp (-(π * |s|))) (Iio (-R)) := by
      have hcomp := (integrableOn_exp_mul_Ioi (by linarith : -π < 0) R).comp_neg
      rw [Set.neg_Ioi] at hcomp
      refine hcomp.congr_fun (fun s hs => ?_) measurableSet_Iio
      have hs' : s < -R := mem_Iio.mp hs
      dsimp only [Function.comp_apply]; rw [abs_of_neg (by linarith)]; ring_nf
    rw [setIntegral_union hdisj measurableSet_Ici hiL hiR]
    have hR_val : ∫ s in Ici R, Real.exp (-(π * |s|)) = Real.exp (-(π * R)) / π := by
      rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm]
      have hcon : Set.EqOn (fun s : ℝ => Real.exp (-(π * |s|))) (fun s : ℝ => Real.exp ((-π) * s)) (Ioi R) :=
        fun s hs => by dsimp only; rw [abs_of_nonneg (hR.trans (mem_Ioi.mp hs).le)]; ring_nf
      rw [setIntegral_congr_fun measurableSet_Ioi hcon, integral_exp_mul_Ioi (by linarith : -π < 0) R]
      ring_nf
    have hL_val : ∫ s in Iio (-R), Real.exp (-(π * |s|)) = Real.exp (-(π * R)) / π := by
      have h1 : ∫ s in Iio (-R), Real.exp (-(π * |s|)) = ∫ s in Ioi R, Real.exp (-(π * |-s|)) := by
        have := integral_comp_neg_Ioi R (fun s : ℝ => Real.exp (-(π * |s|)))
        rw [setIntegral_congr_set Iio_ae_eq_Iic.symm] at this
        exact this.symm
      rw [h1]
      have hcon : Set.EqOn (fun s : ℝ => Real.exp (-(π * |-s|))) (fun s : ℝ => Real.exp ((-π) * s)) (Ioi R) :=
        fun s hs => by dsimp only; rw [abs_neg, abs_of_nonneg (hR.trans (mem_Ioi.mp hs).le)]; ring_nf
      rw [setIntegral_congr_fun measurableSet_Ioi hcon, integral_exp_mul_Ioi (by linarith : -π < 0) R]
      ring_nf
    rw [hR_val, hL_val]; ring
  let C_sm : ℝ := 4 * (B1 * I_maj + 1)
  let C_lg : ℝ := 4 * B1 * I_maj + (16 * B0 / π) * (1 + 64 / π ^ 2)
  let C : ℝ := max C_sm C_lg + 1
  refine ⟨C, by positivity, fun τ hτ => ?_⟩
  rw [bdryF_eq_shift]
  have hint : Integrable (fun s : ℝ => (g (τ + s) - g τ) / Real.sinh (π * s)) := by
    refine (StripBdry.integrable_majL B1).mono' ?_ (Eventually.of_forall fun s => ?_)
    · exact (((hc_g.comp (continuous_const.add continuous_id)).measurable.sub measurable_const).div
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact StripBdry.shift_integrand_le_lin hd hg1_bdd τ s
  by_cases hτ1 : τ ≤ 1
  · -- For `0 ≤ τ ≤ 1`, `(1 + τ)² ≤ 4` and `|bdryF g τ| ≤ B1 * I_maj`.
    have hbd : |∫ s : ℝ, (g (τ + s) - g τ) / Real.sinh (π * s)| ≤ B1 * I_maj := by
      calc |∫ s : ℝ, (g (τ + s) - g τ) / Real.sinh (π * s)|
          = ‖∫ s : ℝ, (g (τ + s) - g τ) / Real.sinh (π * s)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s : ℝ, ‖(g (τ + s) - g τ) / Real.sinh (π * s)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s : ℝ, StripBdry.majL B1 s := integral_mono hint.norm (StripBdry.integrable_majL B1)
              fun s => by rw [Real.norm_eq_abs]; exact StripBdry.shift_integrand_le_lin hd hg1_bdd τ s
        _ = B1 * I_maj := by
              have hsc : StripBdry.majL B1 = fun s => B1 * StripBdry.majL 1 s := by
                ext s; unfold StripBdry.majL; ring
              rw [hsc, integral_const_mul]
    have hsq4 : (1 + τ) ^ 2 ≤ 4 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    calc |∫ s : ℝ, (g (τ + s) - g τ) / Real.sinh (π * s)| * (1 + τ) ^ 2
        ≤ (B1 * I_maj) * 4 := mul_le_mul hbd hsq4 (by positivity) (by positivity)
      _ ≤ C_sm := by dsimp [C_sm]; linarith
      _ ≤ C := by dsimp [C]; linarith [le_max_left C_sm C_lg]
  · -- For `τ > 1`, split at `|s| < τ / 2` and `|s| ≥ τ / 2`.
    push Not at hτ1
    let S_in : Set ℝ := {s : ℝ | |s| < τ / 2}
    let S_out : Set ℝ := {s : ℝ | τ / 2 ≤ |s|}
    have hS_in_m : MeasurableSet S_in := measurableSet_lt continuous_abs.measurable measurable_const
    have hS_out_m : MeasurableSet S_out := measurableSet_le measurable_const continuous_abs.measurable
    have hdisj : Disjoint S_in S_out := by
      rw [Set.disjoint_left]; intro s h1 h2; simp [S_in, S_out] at h1 h2; linarith
    have hunion : S_in ∪ S_out = univ := by
      ext s; simp only [S_in, S_out, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact lt_or_ge |s| (τ / 2)
    have hsplit : ∫ s : ℝ, (g (τ + s) - g τ) / Real.sinh (π * s) =
        (∫ s in S_in, (g (τ + s) - g τ) / Real.sinh (π * s)) +
          ∫ s in S_out, (g (τ + s) - g τ) / Real.sinh (π * s) := by
      rw [← setIntegral_univ, ← hunion, setIntegral_union hdisj hS_out_m hint.integrableOn hint.integrableOn]
    rw [hsplit]
    -- Inner part: on `|s| < τ/2`, `|τ + θ s| ≥ τ / 2`, so `|g'(τ + θ s)| ≤ 4 B1 / (1 + τ)²`.
    have hin_pt : ∀ s ∈ S_in, ‖(g (τ + s) - g τ) / Real.sinh (π * s)‖ ≤
        (4 * B1 / (1 + τ) ^ 2) * StripBdry.majL 1 s := by
      intro s hs
      have hs_lt : |s| < τ / 2 := hs
      rw [Real.norm_eq_abs]
      by_cases hs0 : s = 0
      · subst hs0; simp only [add_zero, sub_self, mul_zero, Real.sinh_zero, div_zero, abs_zero]
        exact mul_nonneg (by positivity) (by
          have := StripBdry.shift_integrand_le_lin (h := id) (h' := fun _ => 1) (B := 1)
            (fun t => hasDerivAt_id t) (fun _ => by simp) 0 0
          simpa using this)
      · have hmvt : |g (τ + s) - g τ| ≤ (4 * B1 / (1 + τ) ^ 2) * |s| := by
          have hmv : ∃ c ∈ uIoo τ (τ + s), g (τ + s) - g τ = g' c * s := by
            rcases lt_or_gt_of_ne hs0 with hlt | hgt
            · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : τ + s < τ)
                hc_g.continuousOn (fun t _ => hd t)
              refine ⟨c, by rw [uIoo_of_ge (by linarith)]; exact hc, ?_⟩
              have hne : τ - (τ + s) ≠ 0 := by linarith
              rw [eq_div_iff hne] at hce; linarith
            · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : τ < τ + s)
                hc_g.continuousOn (fun t _ => hd t)
              refine ⟨c, by rw [uIoo_of_le (by linarith)]; exact hc, ?_⟩
              have hne : (τ + s) - τ ≠ 0 := by linarith
              rw [eq_div_iff hne] at hce; linarith
          obtain ⟨c, hc, hce⟩ := hmv
          have hc_ge : τ / 2 ≤ c := by
            have h1 : min τ (τ + s) ≤ c := hc.1.le
            have h2 : τ / 2 ≤ τ + s := by linarith [(abs_lt.mp hs_lt).1]
            exact (le_min (by linarith) h2).trans h1
          have h1c : (1 + τ) / 2 ≤ 1 + |c| := by
            rw [abs_of_nonneg (by linarith)]; linarith
          have hsq_le : ((1 + τ) / 2) ^ 2 ≤ (1 + |c|) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1c 2
          have hg'c : |g' c| ≤ 4 * B1 / (1 + τ) ^ 2 := by
            calc |g' c| ≤ B1 / (1 + |c|) ^ 2 := hg1 c
              _ ≤ B1 / ((1 + τ) / 2) ^ 2 := div_le_div_of_nonneg_left hB1 (by positivity) hsq_le
              _ = 4 * B1 / (1 + τ) ^ 2 := by field_simp; ring
          rw [hce, abs_mul]
          exact mul_le_mul_of_nonneg_right hg'c (abs_nonneg s)
        have hmaj_ge : |s| / |Real.sinh (π * s)| ≤ StripBdry.majL 1 s := by
          have := StripBdry.shift_integrand_le_lin (h := id) (h' := fun _ => 1) (B := 1)
            (fun t => hasDerivAt_id t) (fun _ => by simp) 0 s
          simpa [abs_div] using this
        rw [abs_div]
        calc |g (τ + s) - g τ| / |Real.sinh (π * s)|
            ≤ ((4 * B1 / (1 + τ) ^ 2) * |s|) / |Real.sinh (π * s)| :=
              div_le_div_of_nonneg_right hmvt (abs_nonneg _)
          _ = (4 * B1 / (1 + τ) ^ 2) * (|s| / |Real.sinh (π * s)|) := by ring
          _ ≤ (4 * B1 / (1 + τ) ^ 2) * StripBdry.majL 1 s :=
              mul_le_mul_of_nonneg_left hmaj_ge (by positivity)
    have hin_bd : |∫ s in S_in, (g (τ + s) - g τ) / Real.sinh (π * s)| ≤ (4 * B1 * I_maj) / (1 + τ) ^ 2 := by
      calc |∫ s in S_in, (g (τ + s) - g τ) / Real.sinh (π * s)|
          = ‖∫ s in S_in, (g (τ + s) - g τ) / Real.sinh (π * s)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in S_in, ‖(g (τ + s) - g τ) / Real.sinh (π * s)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in S_in, (4 * B1 / (1 + τ) ^ 2) * StripBdry.majL 1 s :=
            setIntegral_mono_on hint.integrableOn.norm (hmaj_int.integrableOn.const_mul _) hS_in_m hin_pt
        _ = (4 * B1 / (1 + τ) ^ 2) * ∫ s in S_in, StripBdry.majL 1 s := integral_const_mul _ _
        _ ≤ (4 * B1 / (1 + τ) ^ 2) * I_maj := by
            gcongr
            exact setIntegral_le_integral hmaj_int (Eventually.of_forall fun s => by
              have := StripBdry.shift_integrand_le_lin (h := id) (h' := fun _ => 1) (B := 1)
                (fun t => hasDerivAt_id t) (fun _ => by simp) 0 s
              exact (abs_nonneg _).trans (by simpa using this))
        _ = (4 * B1 * I_maj) / (1 + τ) ^ 2 := by ring
    -- Outer part: on `|s| ≥ τ/2 > 1/2`, `|g(τ+s) - g(τ)| ≤ 2 B0`, `1 / |sinh(π s)| ≤ 4 e^{-π|s|}`.
    have hout_pt : ∀ s ∈ S_out, ‖(g (τ + s) - g τ) / Real.sinh (π * s)‖ ≤
        (8 * B0) * Real.exp (-(π * |s|)) := by
      intro s hs
      have hs_ge : 1 / 2 ≤ |s| := by have : τ / 2 ≤ |s| := hs; linarith
      rw [Real.norm_eq_abs, abs_div]
      have hdiff : |g (τ + s) - g τ| ≤ 2 * B0 :=
        (abs_sub _ _).trans (by linarith [hg0 (τ + s), hg0 τ])
      calc |g (τ + s) - g τ| / |Real.sinh (π * s)|
          = |g (τ + s) - g τ| * (1 / |Real.sinh (π * s)|) := by ring
        _ ≤ (2 * B0) * (4 * Real.exp (-(π * |s|))) :=
            mul_le_mul hdiff (hsinh_tail s hs_ge) (by positivity) (by positivity)
        _ = (8 * B0) * Real.exp (-(π * |s|)) := by ring
    have hexp_out_int : IntegrableOn (fun s : ℝ => Real.exp (-(π * |s|))) S_out := by
      have hi_all : Integrable (fun s : ℝ => Real.exp (-(π * |s|))) := by
        have hpos : IntegrableOn (fun s : ℝ => Real.exp (-(π * |s|))) (Ioi 0) :=
          (integrableOn_exp_mul_Ioi (by linarith : -π < 0) 0).congr_fun
            (fun s hs => by rw [abs_of_pos (mem_Ioi.mp hs)]; ring_nf) measurableSet_Ioi
        have hneg : IntegrableOn (fun s : ℝ => Real.exp (-(π * |s|))) (Iic 0) := by
          have h1 := (integrableOn_exp_mul_Ioi (by linarith : -π < 0) 0).comp_neg
          rw [Set.neg_Ioi, neg_zero] at h1
          refine (h1.congr_set_ae Iio_ae_eq_Iic.symm).congr_fun (fun s hs => ?_) measurableSet_Iic
          dsimp only [Function.comp_apply]; rw [abs_of_nonpos (mem_Iic.mp hs)]; ring_nf
        exact (integrableOn_univ.mp (by rw [← Iic_union_Ioi (a := (0 : ℝ))]; exact hneg.union hpos))
      exact hi_all.integrableOn
    have hout_bd : |∫ s in S_out, (g (τ + s) - g τ) / Real.sinh (π * s)| ≤
        ((16 * B0 / π) * (1 + 64 / π ^ 2)) / (1 + τ) ^ 2 := by
      calc |∫ s in S_out, (g (τ + s) - g τ) / Real.sinh (π * s)|
          = ‖∫ s in S_out, (g (τ + s) - g τ) / Real.sinh (π * s)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in S_out, ‖(g (τ + s) - g τ) / Real.sinh (π * s)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in S_out, (8 * B0) * Real.exp (-(π * |s|)) :=
            setIntegral_mono_on hint.integrableOn.norm (hexp_out_int.const_mul _) hS_out_m hout_pt
        _ = (8 * B0) * ∫ s in S_out, Real.exp (-(π * |s|)) := integral_const_mul _ _
        _ = (8 * B0) * ((2 / π) * Real.exp (-(π * (τ / 2)))) := by rw [hexp_tail_int (τ / 2) (by linarith)]
        _ = (16 * B0 / π) * Real.exp (-(π / 2 * τ)) := by ring_nf
        _ ≤ (16 * B0 / π) * Real.exp (-(π / 4 * τ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
        _ ≤ (16 * B0 / π) * ((1 + 64 / π ^ 2) / (1 + τ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hexp_inv_sq τ hτ) (by positivity)
        _ = ((16 * B0 / π) * (1 + 64 / π ^ 2)) / (1 + τ) ^ 2 := by ring
    calc |(∫ s in S_in, (g (τ + s) - g τ) / Real.sinh (π * s)) +
            ∫ s in S_out, (g (τ + s) - g τ) / Real.sinh (π * s)|
        ≤ |∫ s in S_in, (g (τ + s) - g τ) / Real.sinh (π * s)| +
            |∫ s in S_out, (g (τ + s) - g τ) / Real.sinh (π * s)| := abs_add_le _ _
      _ ≤ (4 * B1 * I_maj) / (1 + τ) ^ 2 + ((16 * B0 / π) * (1 + 64 / π ^ 2)) / (1 + τ) ^ 2 :=
          add_le_add hin_bd hout_bd
      _ = C_lg / (1 + τ) ^ 2 := by dsimp [C_lg]; ring
      _ ≤ C / (1 + τ) ^ 2 := div_le_div_of_nonneg_right (by dsimp [C]; linarith [le_max_right C_sm C_lg]) (by positivity)

private lemma bdryF_D2_inv_sq {f d1 d2 d3 : ℝ → ℝ} {B1 B2 B3 : ℝ}
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3)
    (h1 : ∀ t, HasDerivAt f (d1 t) t)
    (h2 : ∀ t, HasDerivAt d1 (d2 t) t)
    (h3 : ∀ t, HasDerivAt d2 (d3 t) t)
    (hb1 : ∀ t, |d1 t| ≤ B1)
    (hb2 : ∀ t, |d2 t| ≤ B2 / (1 + |t|) ^ 2)
    (hb3 : ∀ t, |d3 t| ≤ B3 / (1 + |t|) ^ 2) :
    ∃ C : ℝ, 0 < C ∧
      (∀ τ, HasDerivAt (bdryF f) (bdryF d1 τ) τ) ∧
      (∀ τ, HasDerivAt (bdryF d1) (bdryF d2 τ) τ) ∧
      Continuous (bdryF d2) ∧
      (∀ τ : ℝ, 0 ≤ τ → |bdryF d1 τ| ≤ C / (1 + τ) ^ 2 ∧ |bdryF d2 τ| ≤ C / (1 + τ) ^ 2) := by
  have hb2_u : ∀ t, |d2 t| ≤ B2 := fun t => (hb2 t).trans (div_le_self hB2 (by nlinarith [abs_nonneg t]))
  have hb3_u : ∀ t, |d3 t| ≤ B3 := fun t => (hb3 t).trans (div_le_self hB3 (by nlinarith [abs_nonneg t]))
  have hc_d2 : Continuous d2 := continuous_iff_continuousAt.mpr fun t => (h3 t).continuousAt
  have hc_bdry : Continuous (bdryF d2) := by
    have hfun : bdryF d2 = fun x : ℝ => ∫ s : ℝ, (d2 (x + s) - d2 x) / Real.sinh (π * s) :=
      funext (bdryF_eq_shift d2)
    rw [hfun]
    refine continuous_of_dominated (bound := StripBdry.majL B3) ?_ ?_ (StripBdry.integrable_majL B3) ?_
    · intro x
      exact (((hc_d2.comp (continuous_const.add continuous_id)).measurable.sub
        measurable_const).div ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).measurable)).aestronglyMeasurable
    · intro x
      filter_upwards with s
      rw [Real.norm_eq_abs]; exact StripBdry.shift_integrand_le_lin h3 hb3_u x s
    · have hae : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
        rw [ae_iff, show {s : ℝ | ¬ s ≠ 0} = {(0 : ℝ)} by ext s; simp]; simp
      filter_upwards [hae] with s _hs
      exact (((hc_d2.comp (continuous_id.add continuous_const)).sub hc_d2).div_const _)
  obtain ⟨C1, hC1, hbd1⟩ := abs_bdryF_decay_inv_sq hB1 hB2 h2 hb1 hb2
  obtain ⟨C2, hC2, hbd2⟩ := abs_bdryF_decay_inv_sq hB2 hB3 h3 hb2_u hb3
  refine ⟨max C1 C2, lt_max_of_lt_left hC1,
    fun τ => StripBdry.hasDerivAt_bdryF_lin h1 h2 hb1 hb2_u τ,
    fun τ => StripBdry.hasDerivAt_bdryF_lin h2 h3 hb2_u hb3_u τ,
    hc_bdry, fun τ hτ => ⟨(hbd1 τ hτ).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
      (hbd2 τ hτ).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩⟩

/-! ### 2. `C³` inverse-square derivative bounds for `aW` and `log(1 - e^{-4π μ xT})` -/

private lemma exp_neg_le_inv_sq {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Real.exp (-(a * |t|)) ≤ (2 + 4 / a ^ 2) / (1 + |t|) ^ 2 := by
  have h1 : 1 + a * |t| + (a * |t|) ^ 2 / 2 ≤ Real.exp (a * |t|) := by
    have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a * |t|) 3
    simpa [Finset.sum_range_succ, Nat.factorial] using this
  have h2 : (1 + |t|) ^ 2 ≤ (2 + 4 / a ^ 2) * Real.exp (a * |t|) := by
    have h4 : (1 + |t|) ^ 2 ≤ 2 + 2 * |t| ^ 2 := by nlinarith [sq_nonneg (|t| - 1)]
    have h5 : 2 ≤ 2 * Real.exp (a * |t|) := by nlinarith [Real.one_le_exp (by positivity : 0 ≤ a * |t|)]
    have h6 : 2 * |t| ^ 2 ≤ (4 / a ^ 2) * ((a * |t|) ^ 2 / 2) := by
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
      field_simp [ha2]; ring_nf; linarith
    have h7 : (a * |t|) ^ 2 / 2 ≤ Real.exp (a * |t|) := by linarith [mul_nonneg ha.le (abs_nonneg t)]
    have h8 : 2 * |t| ^ 2 ≤ (4 / a ^ 2) * Real.exp (a * |t|) :=
      h6.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
    linarith
  rw [le_div_iff₀ (by positivity), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

private lemma one_sub_Tt_sq_eq (t : ℝ) : 1 - Tt t ^ 2 = (Real.cosh (π * t))⁻¹ := by
  have hc : 0 < Real.cosh (π * t) := Real.cosh_pos _
  have h1 : 1 + (√2 * Real.sinh (π * t / 2)) ^ 2 = Real.cosh (π * t) := one_add_two_sinh_sq t
  have hT : Tt t = √2 * Real.sinh (π * t / 2) / √(Real.cosh (π * t)) := by
    unfold Tt vT; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.tanh_arsinh, h1]
  rw [hT, div_pow, Real.sq_sqrt hc.le]
  field_simp [hc.ne']
  linarith

private lemma inv_cosh_le_two_exp (t : ℝ) : (Real.cosh (π * t))⁻¹ ≤ 2 * Real.exp (-(π * |t|)) := by
  have hch : (1 / 2 : ℝ) * Real.exp (π * |t|) ≤ Real.cosh (π * t) := by
    have : Real.cosh (π * t) = Real.cosh (π * |t|) := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.cosh_neg]
    rw [this, Real.cosh_eq]
    linarith [Real.exp_pos (-(π * |t|))]
  rw [inv_le_iff_one_le_mul₀ (Real.cosh_pos _), Real.exp_neg]
  have : 2 * (Real.exp (π * |t|))⁻¹ * ((1 / 2) * Real.exp (π * |t|)) = 1 := by
    field_simp [(Real.exp_pos _).ne']
  nlinarith [Real.exp_pos (π * |t|)]

private lemma vD2_eq_simple (t : ℝ) :
    vD2 t = -(√2 * π * Real.sinh (π * t / 2)) / (4 * Real.cosh (π * t) ^ (3 / 2 : ℝ)) := by
  have hc : 0 < Real.cosh (π * t) := Real.cosh_pos _
  have hr : 0 < √(Real.cosh (π * t)) := Real.sqrt_pos.mpr hc
  have hsq : √(Real.cosh (π * t)) ^ 2 = Real.cosh (π * t) := Real.sq_sqrt hc.le
  have h32 : Real.cosh (π * t) ^ (3 / 2 : ℝ) = Real.cosh (π * t) * √(Real.cosh (π * t)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hc.le (by norm_num)]; norm_num
  have hch2 : 2 * Real.cosh (π * t / 2) ^ 2 = 1 + Real.cosh (π * t) := (one_add_cosh_eq t).symm
  unfold vD2
  rw [sinh_double, h32]
  field_simp [hc.ne', hr.ne']
  rw [hsq]
  linear_combination -(4 * Real.sinh (π * t / 2) * Real.cosh (π * t)) * hch2

private lemma abs_vD2_decay (t : ℝ) : |vD2 t| ≤ (π / 2) * Real.exp (-(π * |t|)) := by
  rw [vD2_eq_simple]
  have hc : 0 < Real.cosh (π * t) := Real.cosh_pos _
  have h32 : Real.cosh (π * t) ^ (3 / 2 : ℝ) = Real.cosh (π * t) * √(Real.cosh (π * t)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hc.le (by norm_num)]; norm_num
  rw [h32, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two),
    abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 4 * (Real.cosh (π * t) * √(Real.cosh (π * t))))]
  have hsh : √2 * |Real.sinh (π * t / 2)| ≤ √(Real.cosh (π * t)) := abs_sinh_half_le t
  calc √2 * π * |Real.sinh (π * t / 2)| / (4 * (Real.cosh (π * t) * √(Real.cosh (π * t))))
      = (π / 4) * ((√2 * |Real.sinh (π * t / 2)|) / √(Real.cosh (π * t))) * (Real.cosh (π * t))⁻¹ := by ring
    _ ≤ (π / 4) * 1 * (2 * Real.exp (-(π * |t|))) := by
        have h1 : √2 * |Real.sinh (π * t / 2)| / √(Real.cosh (π * t)) ≤ 1 :=
          (div_le_one (Real.sqrt_pos.mpr hc)).mpr hsh
        have h2 := inv_cosh_le_two_exp t
        have hpi := Real.pi_pos
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (inv_nonneg.mpr hc.le) (by positivity)
    _ = (π / 2) * Real.exp (-(π * |t|)) := by ring

private lemma vD2_hasDerivAt_decay :
    ∃ vD3 : ℝ → ℝ, (∀ t, HasDerivAt vD2 (vD3 t) t) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t, |vD3 t| ≤ C * Real.exp (-(π * |t|)) := by
  let vD3 : ℝ → ℝ := fun t =>
    -(√2 * π ^ 2 / 8) * Real.cosh (π * t / 2) / Real.cosh (π * t) ^ (3 / 2 : ℝ) +
    (3 * √2 * π ^ 2 / 8) * Real.sinh (π * t / 2) * Real.sinh (π * t) / Real.cosh (π * t) ^ (5 / 2 : ℝ)
  refine ⟨vD3, fun t => ?_, 2 * π ^ 2, by positivity [Real.pi_pos], fun t => ?_⟩
  · have hc : 0 < Real.cosh (π * t) := Real.cosh_pos _
    have hfun : vD2 = fun s => -(√2 * π / 4) * (Real.sinh (π * s / 2) * Real.cosh (π * s) ^ (-(3 / 2 : ℝ))) := by
      ext s; rw [vD2_eq_simple, Real.rpow_neg (Real.cosh_pos _).le]; ring
    rw [hfun]
    have h1 : HasDerivAt (fun s => Real.sinh (π * s / 2)) (Real.cosh (π * t / 2) * (π / 2)) t := by
      have := (Real.hasDerivAt_sinh (π * t / 2)).comp t (((hasDerivAt_id t).const_mul π).div_const 2)
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s => Real.cosh (π * s)) (Real.sinh (π * t) * π) t := by
      have := (Real.hasDerivAt_cosh (π * t)).comp t ((hasDerivAt_id t).const_mul π)
      exact this.congr_deriv (by ring)
    have h3 : HasDerivAt (fun s => Real.cosh (π * s) ^ (-(3 / 2 : ℝ)))
        ((-(3 / 2 : ℝ)) * Real.cosh (π * t) ^ (-(5 / 2 : ℝ)) * (Real.sinh (π * t) * π)) t := by
      have := h2.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hc.ne')
      exact this.congr_deriv (by rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring)
    refine ((h1.mul h3).const_mul (-(√2 * π / 4))).congr_deriv ?_
    dsimp [vD3]
    rw [Real.rpow_neg hc.le, Real.rpow_neg hc.le]; ring
  · have hc : 0 < Real.cosh (π * t) := Real.cosh_pos _
    have h32 : Real.cosh (π * t) ^ (3 / 2 : ℝ) = Real.cosh (π * t) * √(Real.cosh (π * t)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hc.le (by norm_num)]; norm_num
    have h52 : Real.cosh (π * t) ^ (5 / 2 : ℝ) = Real.cosh (π * t) ^ 2 * √(Real.cosh (π * t)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.cosh (π * t)) 2,
        ← Real.rpow_add hc]; norm_num
    have hch_le : Real.cosh (π * t / 2) ≤ √(Real.cosh (π * t)) := cosh_half_le_sqrt t
    have hsh_le : √2 * |Real.sinh (π * t / 2)| ≤ √(Real.cosh (π * t)) := abs_sinh_half_le t
    have hsh_c : |Real.sinh (π * t)| ≤ Real.cosh (π * t) := by
      rw [abs_le]
      refine ⟨?_, (Real.sinh_lt_cosh (π * t)).le⟩
      have h := Real.sinh_lt_cosh (-(π * t))
      rw [Real.sinh_neg, Real.cosh_neg] at h; linarith
    have hinv := inv_cosh_le_two_exp t
    have hs2_le : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hpi := Real.pi_pos
    have ht1 : |-(√2 * π ^ 2 / 8) * Real.cosh (π * t / 2) / Real.cosh (π * t) ^ (3 / 2 : ℝ)| ≤
        (π ^ 2 / 2) * Real.exp (-(π * |t|)) := by
      rw [h32, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity),
        abs_of_pos (Real.cosh_pos _), abs_of_pos (by positivity)]
      calc (√2 * π ^ 2 / 8) * Real.cosh (π * t / 2) / (Real.cosh (π * t) * √(Real.cosh (π * t)))
          = (√2 * π ^ 2 / 8) * (Real.cosh (π * t / 2) / √(Real.cosh (π * t))) * (Real.cosh (π * t))⁻¹ := by ring
        _ ≤ (2 * π ^ 2 / 8) * 1 * (2 * Real.exp (-(π * |t|))) := by
            have h1 : Real.cosh (π * t / 2) / √(Real.cosh (π * t)) ≤ 1 :=
              (div_le_one (Real.sqrt_pos.mpr hc)).mpr hch_le
            have h2 : √2 * π ^ 2 / 8 ≤ 2 * π ^ 2 / 8 := by gcongr
            exact mul_le_mul (mul_le_mul h2 h1 (by positivity) (by positivity)) hinv (by positivity) (by positivity)
        _ = (π ^ 2 / 2) * Real.exp (-(π * |t|)) := by ring
    have ht2 : |(3 * √2 * π ^ 2 / 8) * Real.sinh (π * t / 2) * Real.sinh (π * t) / Real.cosh (π * t) ^ (5 / 2 : ℝ)| ≤
        (3 * π ^ 2 / 4) * Real.exp (-(π * |t|)) := by
      rw [h52, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 * √2 * π ^ 2 / 8),
        abs_of_pos (by positivity : 0 < Real.cosh (π * t) ^ 2 * √(Real.cosh (π * t)))]
      calc (3 * √2 * π ^ 2 / 8) * |Real.sinh (π * t / 2)| * |Real.sinh (π * t)| /
            (Real.cosh (π * t) ^ 2 * √(Real.cosh (π * t)))
          = (3 * π ^ 2 / 8) * (√2 * |Real.sinh (π * t / 2)| / √(Real.cosh (π * t))) *
            (|Real.sinh (π * t)| / Real.cosh (π * t)) * (Real.cosh (π * t))⁻¹ := by ring
        _ ≤ (3 * π ^ 2 / 8) * 1 * 1 * (2 * Real.exp (-(π * |t|))) := by
            have h1 : √2 * |Real.sinh (π * t / 2)| / √(Real.cosh (π * t)) ≤ 1 :=
              (div_le_one (Real.sqrt_pos.mpr hc)).mpr hsh_le
            have h2 : |Real.sinh (π * t)| / Real.cosh (π * t) ≤ 1 := (div_le_one hc).mpr hsh_c
            have h12 : (3 * π ^ 2 / 8) * (√2 * |Real.sinh (π * t / 2)| / √(Real.cosh (π * t))) *
                (|Real.sinh (π * t)| / Real.cosh (π * t)) ≤ (3 * π ^ 2 / 8) * 1 * 1 := by
              have h3 : (3 * π ^ 2 / 8) * (√2 * |Real.sinh (π * t / 2)| / √(Real.cosh (π * t))) ≤ (3 * π ^ 2 / 8) * 1 :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
              exact mul_le_mul h3 h2 (by positivity) (by positivity)
            exact mul_le_mul h12 hinv (inv_nonneg.mpr hc.le) (by positivity)
        _ = (3 * π ^ 2 / 4) * Real.exp (-(π * |t|)) := by ring
    dsimp [vD3]
    calc _ ≤ (π ^ 2 / 2) * Real.exp (-(π * |t|)) + (3 * π ^ 2 / 4) * Real.exp (-(π * |t|)) :=
          (abs_add_le _ _).trans (add_le_add ht1 ht2)
      _ ≤ (2 * π ^ 2) * Real.exp (-(π * |t|)) := by nlinarith [Real.exp_pos (-(π * |t|)), sq_nonneg π]

private lemma abs_Tp_Tpp_decay (t : ℝ) :
    |Tp t| ≤ 2 * π * Real.exp (-(π * |t|)) ∧ |Tpp t| ≤ 5 * π ^ 2 * Real.exp (-(π * |t|)) := by
  have h1 := one_sub_Tt_sq_eq t
  have hinv := inv_cosh_le_two_exp t
  have hTp : |Tp t| ≤ 2 * π * Real.exp (-(π * |t|)) := by
    unfold Tp; rw [h1, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    calc π * (Real.cosh (π * t))⁻¹ * |vD t| ≤ π * (2 * Real.exp (-(π * |t|))) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv Real.pi_pos.le) (abs_vD_le t) (abs_nonneg _) (by positivity)
      _ = 2 * π * Real.exp (-(π * |t|)) := by ring
  have hTpp : |Tpp t| ≤ 5 * π ^ 2 * Real.exp (-(π * |t|)) := by
    unfold Tpp; rw [h1]
    have ht1 : |-(2 * π * Tt t * Tp t * vD t)| ≤ 4 * π ^ 2 * Real.exp (-(π * |t|)) := by
      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos Real.pi_pos]
      have h12 : 2 * π * |Tt t| * |Tp t| ≤ 2 * π * 1 * (2 * π * Real.exp (-(π * |t|))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (abs_Tt_le t) (by positivity)) hTp (abs_nonneg _) (by positivity)
      exact (mul_le_mul h12 (abs_vD_le t) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |π * (Real.cosh (π * t))⁻¹ * vD2 t| ≤ π ^ 2 * Real.exp (-(π * |t|)) := by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
      have h12 : π * (Real.cosh (π * t))⁻¹ * |vD2 t| ≤ π * (2 * Real.exp (-(π * |t|))) * (π / 2 * 1) := by
        have hv2 : |vD2 t| ≤ π / 2 * 1 := (abs_vD2_decay t).trans (by
          have : Real.exp (-(π * |t|)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg t])
          nlinarith [Real.pi_pos])
        exact mul_le_mul (mul_le_mul_of_nonneg_left hinv Real.pi_pos.le) hv2 (abs_nonneg _) (by positivity)
      exact h12.trans_eq (by ring)
    have hadd : π * (-(2 * Tt t * Tp t) * vD t + (Real.cosh (π * t))⁻¹ * vD2 t) =
        -(2 * π * Tt t * Tp t * vD t) + π * (Real.cosh (π * t))⁻¹ * vD2 t := by ring
    rw [hadd]
    exact (abs_add_le _ _).trans (by linarith)
  exact ⟨hTp, hTpp⟩

private lemma bT_lower_linear (t : ℝ) : (1 / 8 : ℝ) * (1 + |t|) ≤ bT t := by
  have hb_ge_half : (1 / 2 : ℝ) ≤ bT t := by
    unfold bT; rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg (vT t)]
  have hb_ge_v : |vT t| ≤ bT t := by
    unfold bT; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hv_ge : |t| / 4 ≤ |vT t| := by
    have hv_even : |vT t| = vT |t| := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (vT_nonneg h)]
      · have hneg : vT (-t) = -vT t := by unfold vT; rw [mul_neg, neg_div, Real.sinh_neg, mul_neg, Real.arsinh_neg, neg_div]
        have hv_np : vT t ≤ 0 := by linarith [vT_nonneg (neg_nonneg.mpr h), hneg]
        rw [abs_of_nonpos h, abs_of_nonpos hv_np, hneg]
    rw [hv_even]
    have hsh : Real.sinh (π * (|t| / 4)) ≤ √2 * Real.sinh (π * |t| / 2) := by
      have h1 : Real.sinh (π * (|t| / 4)) ≤ Real.sinh (π * |t| / 2) :=
        Real.sinh_le_sinh.mpr (by nlinarith [Real.pi_pos, abs_nonneg t])
      have h2 : 1 ≤ √2 := by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
      nlinarith [Real.sinh_nonneg_iff.mpr (by positivity : 0 ≤ π * |t| / 2)]
    unfold vT
    rw [le_div_iff₀ Real.pi_pos, show |t| / 4 * π = Real.arsinh (Real.sinh (π * (|t| / 4))) by
      rw [Real.arsinh_sinh]; ring]
    exact Real.arsinh_le_arsinh.mpr hsh
  linarith

private lemma aW_deriv_data :
    ∃ d1 d2 d3 : ℝ → ℝ,
      (∀ t, HasDerivAt aW (d1 t) t) ∧
      (∀ t, HasDerivAt d1 (d2 t) t) ∧
      (∀ t, HasDerivAt d2 (d3 t) t) ∧
      ∃ B1 B2 B3 : ℝ, 0 ≤ B1 ∧ 0 ≤ B2 ∧ 0 ≤ B3 ∧
        (∀ t, |d1 t| ≤ B1) ∧
        (∀ t, |d2 t| ≤ B2 / (1 + |t|) ^ 2) ∧
        (∀ t, |d3 t| ≤ B3 / (1 + |t|) ^ 2) := by
  obtain ⟨vD3, hvD3, Cv3, hCv3, hvD3_bd⟩ := vD2_hasDerivAt_decay
  -- Part 1: `f1 t = log (xT t / xiStar)`, `f1' = xD / xT = Tt / (2 xT)`.
  let u1 : ℝ → ℝ := fun t => Tt t / (2 * xT t)
  let u2 : ℝ → ℝ := fun t => (Tp t * xT t - Tt t ^ 2 / 2) / (2 * xT t ^ 2)
  let u3 : ℝ → ℝ := fun t =>
    ((Tpp t * xT t - Tp t * Tt t / 2) * (2 * xT t ^ 2) -
      (Tp t * xT t - Tt t ^ 2 / 2) * (2 * xT t * Tt t)) / (2 * xT t ^ 2) ^ 2
  have hu1 : ∀ t, HasDerivAt (fun s => Real.log (xT s / xiStar)) (u1 t) t := fun t => by
    have h1 := ((hasDerivAt_xT t).div_const xiStar).log (div_pos (xT_pos t) xiStar_pos).ne'
    refine h1.congr_deriv ?_
    dsimp [u1]; rw [xD_eq_half_tanh]; field_simp [(xT_pos t).ne', xiStar_pos.ne']
  have hu2 : ∀ t, HasDerivAt u1 (u2 t) t := fun t => by
    have h1 := (hasDerivAt_Tt t).div ((hasDerivAt_xT t).const_mul 2) (by positivity [xT_pos t])
    refine h1.congr_deriv ?_
    dsimp [u2]; unfold Tp; rw [xD_eq_half_tanh]; field_simp [(xT_pos t).ne']
  have hu3 : ∀ t, HasDerivAt u2 (u3 t) t := fun t => by
    have hnum : HasDerivAt (fun s => Tp s * xT s - Tt s ^ 2 / 2)
        (Tpp t * xT t - Tp t * Tt t / 2) t := by
      have ha := (hasDerivAt_Tp t).mul (hasDerivAt_xT t)
      have hb := ((hasDerivAt_Tt t).pow 2).div_const 2
      refine (ha.sub hb).congr_deriv ?_
      unfold Tp; rw [xD_eq_half_tanh]; ring
    have hden : HasDerivAt (fun s => 2 * xT s ^ 2) (2 * xT t * Tt t) t := by
      have h := ((hasDerivAt_xT t).pow 2).const_mul 2
      refine h.congr_deriv ?_; rw [xD_eq_half_tanh]; ring
    exact hnum.div hden (by positivity [xT_pos t])
  -- Linear lower bound `c_x * (1 + |t|) ≤ xT t`.
  let c_x : ℝ := min (xiStar / 2) (1 / 4)
  have hcx_pos : 0 < c_x := lt_min (half_pos xiStar_pos) (by norm_num)
  have hxT_lin : ∀ t, c_x * (1 + |t|) ≤ xT t := fun t => by
    have h1 : xiStar ≤ xT t := xiStar_le_xT t
    have h2 : |t| / 2 ≤ xT t := xT_ge_half_abs t
    have h3 : c_x ≤ xiStar / 2 := min_le_left _ _
    have h4 : c_x ≤ 1 / 4 := min_le_right _ _
    nlinarith [abs_nonneg t]
  have hu1_bd : ∀ t, |u1 t| ≤ 1 / (2 * xiStar) := fun t => by
    have hxi := xiStar_pos
    have hx := xT_pos t
    dsimp [u1]; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * xT t)]
    exact div_le_div₀ zero_le_one (abs_Tt_le t) (by positivity) (by linarith [xiStar_le_xT t])
  have hexp_pi : ∀ t, Real.exp (-(π * |t|)) ≤ (2 + 4 / π ^ 2) / (1 + |t|) ^ 2 :=
    fun t => exp_neg_le_inv_sq Real.pi_pos t
  have hpi := Real.pi_pos
  have hu2_bd : ∀ t, |u2 t| ≤ (π * (2 + 4 / π ^ 2) / c_x + 1 / (4 * c_x ^ 2)) / (1 + |t|) ^ 2 := fun t => by
    have hx := xT_pos t
    have hxl := hxT_lin t
    have htp := (abs_Tp_Tpp_decay t).1
    have hsplit : u2 t = Tp t / (2 * xT t) - Tt t ^ 2 / (4 * xT t ^ 2) := by
      dsimp [u2]; field_simp [hx.ne']; ring
    rw [hsplit]
    have ha : |Tp t / (2 * xT t)| ≤ (π * (2 + 4 / π ^ 2) / c_x) / (1 + |t|) ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * xT t)]
      have h1 : c_x ≤ xT t := by nlinarith [abs_nonneg t]
      calc |Tp t| / (2 * xT t) ≤ (2 * π * Real.exp (-(π * |t|))) / (2 * c_x) :=
            div_le_div₀ (by positivity) htp (by positivity) (by linarith)
        _ = (π / c_x) * Real.exp (-(π * |t|)) := by ring
        _ ≤ (π / c_x) * ((2 + 4 / π ^ 2) / (1 + |t|) ^ 2) :=
            mul_le_mul_of_nonneg_left (hexp_pi t) (by positivity)
        _ = (π * (2 + 4 / π ^ 2) / c_x) / (1 + |t|) ^ 2 := by ring
    have hb : |Tt t ^ 2 / (4 * xT t ^ 2)| ≤ (1 / (4 * c_x ^ 2)) / (1 + |t|) ^ 2 := by
      rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < 4 * xT t ^ 2)]
      have hsq : (c_x * (1 + |t|)) ^ 2 ≤ xT t ^ 2 := pow_le_pow_left₀ (by positivity) hxl 2
      have ht2 : |Tt t| ^ 2 ≤ 1 := by nlinarith [abs_Tt_le t, abs_nonneg (Tt t)]
      calc |Tt t| ^ 2 / (4 * xT t ^ 2) ≤ 1 / (4 * (c_x * (1 + |t|)) ^ 2) :=
            div_le_div₀ zero_le_one ht2 (by positivity) (by linarith)
        _ = (1 / (4 * c_x ^ 2)) / (1 + |t|) ^ 2 := by field_simp [hcx_pos.ne']
    exact (abs_sub _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  have hu3_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |u3 t| ≤ B / (1 + |t|) ^ 2 := by
    let B : ℝ := (5 * π ^ 2 / (2 * c_x) + 3 * π / (2 * c_x ^ 2)) * (2 + 4 / π ^ 2) + 1 / (4 * c_x ^ 3)
    refine ⟨B, by positivity, fun t => ?_⟩
    have hx := xT_pos t
    have hxl := hxT_lin t
    have h1 : c_x ≤ xT t := by nlinarith [abs_nonneg t]
    have htp := (abs_Tp_Tpp_decay t).1
    have htpp := (abs_Tp_Tpp_decay t).2
    have hsplit : u3 t = Tpp t / (2 * xT t) - (3 / 2) * (Tp t * Tt t) / (2 * xT t ^ 2) +
        Tt t ^ 3 / (4 * xT t ^ 3) := by
      dsimp [u3]; field_simp [hx.ne']; ring
    rw [hsplit]
    have ha : |Tpp t / (2 * xT t)| ≤ (5 * π ^ 2 / (2 * c_x)) * (2 + 4 / π ^ 2) / (1 + |t|) ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * xT t)]
      calc |Tpp t| / (2 * xT t) ≤ (5 * π ^ 2 * Real.exp (-(π * |t|))) / (2 * c_x) :=
            div_le_div₀ (by positivity) htpp (by positivity) (by linarith)
        _ = (5 * π ^ 2 / (2 * c_x)) * Real.exp (-(π * |t|)) := by ring
        _ ≤ (5 * π ^ 2 / (2 * c_x)) * ((2 + 4 / π ^ 2) / (1 + |t|) ^ 2) :=
            mul_le_mul_of_nonneg_left (hexp_pi t) (by positivity)
        _ = (5 * π ^ 2 / (2 * c_x)) * (2 + 4 / π ^ 2) / (1 + |t|) ^ 2 := by ring
    have hb : |(3 / 2) * (Tp t * Tt t) / (2 * xT t ^ 2)| ≤
        (3 * π / (2 * c_x ^ 2)) * (2 + 4 / π ^ 2) / (1 + |t|) ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        abs_of_pos (by positivity : 0 < 2 * xT t ^ 2)]
      have hsq : c_x ^ 2 ≤ xT t ^ 2 := pow_le_pow_left₀ hcx_pos.le h1 2
      have hnum : (3 / 2) * (|Tp t| * |Tt t|) ≤ 3 * π * Real.exp (-(π * |t|)) := by
        have := mul_le_mul htp (abs_Tt_le t) (abs_nonneg _) (by positivity)
        linarith
      calc (3 / 2) * (|Tp t| * |Tt t|) / (2 * xT t ^ 2)
          ≤ (3 * π * Real.exp (-(π * |t|))) / (2 * c_x ^ 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
        _ = (3 * π / (2 * c_x ^ 2)) * Real.exp (-(π * |t|)) := by ring
        _ ≤ (3 * π / (2 * c_x ^ 2)) * ((2 + 4 / π ^ 2) / (1 + |t|) ^ 2) :=
            mul_le_mul_of_nonneg_left (hexp_pi t) (by positivity)
        _ = (3 * π / (2 * c_x ^ 2)) * (2 + 4 / π ^ 2) / (1 + |t|) ^ 2 := by ring
    have hc : |Tt t ^ 3 / (4 * xT t ^ 3)| ≤ (1 / (4 * c_x ^ 3)) / (1 + |t|) ^ 2 := by
      rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < 4 * xT t ^ 3)]
      have ht3 : |Tt t| ^ 3 ≤ 1 := by
        have := abs_Tt_le t
        calc |Tt t| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) this 3
          _ = 1 := one_pow 3
      have hcub : (c_x * (1 + |t|)) ^ 3 ≤ xT t ^ 3 := pow_le_pow_left₀ (by positivity) hxl 3
      have h13 : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 3 := by nlinarith [abs_nonneg t]
      calc |Tt t| ^ 3 / (4 * xT t ^ 3) ≤ 1 / (4 * (c_x * (1 + |t|)) ^ 3) :=
            div_le_div₀ zero_le_one ht3 (by positivity) (by linarith)
        _ = (1 / (4 * c_x ^ 3)) / (1 + |t|) ^ 3 := by field_simp [hcx_pos.ne']
        _ ≤ (1 / (4 * c_x ^ 3)) / (1 + |t|) ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) h13
    calc |Tpp t / (2 * xT t) - (3 / 2) * (Tp t * Tt t) / (2 * xT t ^ 2) + Tt t ^ 3 / (4 * xT t ^ 3)|
        ≤ |Tpp t / (2 * xT t) - (3 / 2) * (Tp t * Tt t) / (2 * xT t ^ 2)| + |Tt t ^ 3 / (4 * xT t ^ 3)| :=
          abs_add_le _ _
      _ ≤ (|Tpp t / (2 * xT t)| + |(3 / 2) * (Tp t * Tt t) / (2 * xT t ^ 2)|) + |Tt t ^ 3 / (4 * xT t ^ 3)| := by
          gcongr; exact abs_sub _ _
      _ ≤ ((5 * π ^ 2 / (2 * c_x)) * (2 + 4 / π ^ 2) / (1 + |t|) ^ 2 +
            (3 * π / (2 * c_x ^ 2)) * (2 + 4 / π ^ 2) / (1 + |t|) ^ 2) +
            (1 / (4 * c_x ^ 3)) / (1 + |t|) ^ 2 := by gcongr
      _ = B / (1 + |t|) ^ 2 := by dsimp [B]; ring
  -- Part 2: `f2 t = log (bT t / xiStar) = (1/2) log (vT t ^ 2 + 1/4) - log xiStar`.
  let q : ℝ → ℝ := fun t => vT t ^ 2 + 1 / 4
  have hq_eq : ∀ t, q t = bT t ^ 2 := fun t => by dsimp [q]; unfold bT; rw [Real.sq_sqrt (by positivity)]
  have hq_pos : ∀ t, 0 < q t := fun t => by dsimp [q]; positivity
  have hq_lin : ∀ t, (1 / 64 : ℝ) * (1 + |t|) ^ 2 ≤ q t := fun t => by
    rw [hq_eq]
    have := bT_lower_linear t
    calc (1 / 64 : ℝ) * (1 + |t|) ^ 2 = ((1 / 8) * (1 + |t|)) ^ 2 := by ring
      _ ≤ bT t ^ 2 := pow_le_pow_left₀ (by positivity) this 2
  have hv_le_b : ∀ t, |vT t| ≤ √(q t) := fun t => by
    dsimp [q]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  let w1 : ℝ → ℝ := fun t => vT t * vD t / q t
  let w2 : ℝ → ℝ := fun t => (vD t ^ 2 + vT t * vD2 t) / q t - 2 * vT t ^ 2 * vD t ^ 2 / q t ^ 2
  let w3 : ℝ → ℝ := fun t =>
    ((3 * vD t * vD2 t + vT t * vD3 t) * q t - (vD t ^ 2 + vT t * vD2 t) * (2 * vT t * vD t)) / q t ^ 2 -
    ((4 * vT t * vD t ^ 3 + 4 * vT t ^ 2 * vD t * vD2 t) * q t ^ 2 -
      2 * vT t ^ 2 * vD t ^ 2 * (4 * q t * vT t * vD t)) / q t ^ 4
  have hq_d : ∀ t, HasDerivAt q (2 * vT t * vD t) t := fun t => by
    dsimp [q]; exact (((hasDerivAt_vT t).pow 2).add_const (1 / 4 : ℝ)).congr_deriv (by ring)
  have hw1 : ∀ t, HasDerivAt (fun s => Real.log (bT s / xiStar)) (w1 t) t := fun t => by
    have hrew : (fun s => Real.log (bT s / xiStar)) = fun s => (1 / 2 : ℝ) * Real.log (q s) - Real.log xiStar := by
      ext s; unfold bT; rw [Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne' xiStar_pos.ne',
        Real.log_sqrt (by positivity)]; dsimp [q]; ring
    rw [hrew]
    refine ((((hq_d t).log (hq_pos t).ne').const_mul (1 / 2 : ℝ)).sub_const _).congr_deriv ?_
    dsimp [w1]; ring
  have hw2 : ∀ t, HasDerivAt w1 (w2 t) t := fun t => by
    have hnum : HasDerivAt (fun s => vT s * vD s) (vD t ^ 2 + vT t * vD2 t) t := by
      exact ((hasDerivAt_vT t).mul (hasDerivAt_vD t)).congr_deriv (by ring)
    refine (hnum.div (hq_d t) (hq_pos t).ne').congr_deriv ?_
    dsimp [w2]; field_simp [(hq_pos t).ne']
  have hw3 : ∀ t, HasDerivAt w2 (w3 t) t := fun t => by
    have ha_n : HasDerivAt (fun s => vD s ^ 2 + vT s * vD2 s) (3 * vD t * vD2 t + vT t * vD3 t) t := by
      exact (((hasDerivAt_vD t).pow 2).add ((hasDerivAt_vT t).mul (hvD3 t))).congr_deriv (by ring)
    have ha := ha_n.div (hq_d t) (hq_pos t).ne'
    have hb_n : HasDerivAt (fun s => 2 * vT s ^ 2 * vD s ^ 2)
        (4 * vT t * vD t ^ 3 + 4 * vT t ^ 2 * vD t * vD2 t) t := by
      have h1 := ((hasDerivAt_vT t).pow 2).const_mul 2
      have h2 := (hasDerivAt_vD t).pow 2
      exact (h1.mul h2).congr_deriv (by simp only [Pi.pow_apply]; ring)
    have hb_d : HasDerivAt (fun s => q s ^ 2) (4 * q t * vT t * vD t) t := by
      exact ((hq_d t).pow 2).congr_deriv (by ring)
    have hb := hb_n.div hb_d (pow_ne_zero 2 (hq_pos t).ne')
    refine (ha.sub hb).congr_deriv ?_
    dsimp [w3]; field_simp [(hq_pos t).ne']
  have hw1_bd : ∀ t, |w1 t| ≤ 2 := fun t => by
    dsimp [w1]; rw [abs_div, abs_mul, abs_of_pos (hq_pos t)]
    have hsq : |vT t| ≤ q t * 2 := by
      have h1 : |vT t| ≤ √(q t) := hv_le_b t
      have h2 : (1 / 2 : ℝ) ≤ √(q t) := by
        rw [hq_eq, Real.sqrt_sq (bT_pos t).le]
        unfold bT; rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg (vT t)]
      have h3 : √(q t) * √(q t) = q t := Real.mul_self_sqrt (hq_pos t).le
      nlinarith
    exact (div_le_iff₀ (hq_pos t)).mpr (by nlinarith [abs_vD_le t, abs_nonneg (vT t)])
  have h1q : ∀ t, 1 / q t ≤ 64 / (1 + |t|) ^ 2 := fun t => by
    rw [div_le_div_iff₀ (hq_pos t) (by positivity)]; linarith [hq_lin t]
  have hv_over_q : ∀ t, |vT t| / q t ≤ 2 := fun t => by
    have h1 : |vT t| ≤ √(q t) := hv_le_b t
    have h2 : (1 / 2 : ℝ) ≤ √(q t) := by
      rw [hq_eq, Real.sqrt_sq (bT_pos t).le]
      unfold bT; rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg (vT t)]
    have h3 : √(q t) * √(q t) = q t := Real.mul_self_sqrt (hq_pos t).le
    rw [div_le_iff₀ (hq_pos t)]; nlinarith
  have hv2_over_q : ∀ t, vT t ^ 2 / q t ≤ 1 := fun t => by
    rw [div_le_one (hq_pos t)]; dsimp [q]; linarith
  have hw2_bd : ∀ t, |w2 t| ≤ (192 + π * (2 + 4 / π ^ 2)) / (1 + |t|) ^ 2 := fun t => by
    have hq := hq_pos t
    have ha : |vD t ^ 2 / q t| ≤ 64 / (1 + |t|) ^ 2 := by
      rw [abs_div, abs_pow, abs_of_pos hq]
      have hd2 : |vD t| ^ 2 ≤ 1 := by nlinarith [abs_vD_le t, abs_nonneg (vD t)]
      calc |vD t| ^ 2 / q t ≤ 1 / q t := div_le_div_of_nonneg_right hd2 hq.le
        _ ≤ 64 / (1 + |t|) ^ 2 := h1q t
    have hb : |vT t * vD2 t / q t| ≤ (π * (2 + 4 / π ^ 2)) / (1 + |t|) ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos hq]
      calc |vT t| * |vD2 t| / q t = (|vT t| / q t) * |vD2 t| := by ring
        _ ≤ 2 * ((π / 2) * Real.exp (-(π * |t|))) :=
            mul_le_mul (hv_over_q t) (abs_vD2_decay t) (abs_nonneg _) zero_le_two
        _ = π * Real.exp (-(π * |t|)) := by ring
        _ ≤ π * ((2 + 4 / π ^ 2) / (1 + |t|) ^ 2) :=
            mul_le_mul_of_nonneg_left (hexp_pi t) Real.pi_pos.le
        _ = _ := by ring
    have hc : |2 * vT t ^ 2 * vD t ^ 2 / q t ^ 2| ≤ 128 / (1 + |t|) ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_pow, abs_pow, abs_of_pos (pow_pos hq 2)]
      have hd2 : |vD t| ^ 2 ≤ 1 := by nlinarith [abs_vD_le t, abs_nonneg (vD t)]
      have hsq_v : |vT t| ^ 2 = vT t ^ 2 := sq_abs _
      rw [hsq_v]
      calc 2 * vT t ^ 2 * |vD t| ^ 2 / q t ^ 2 = 2 * (vT t ^ 2 / q t) * |vD t| ^ 2 * (1 / q t) := by ring
        _ ≤ 2 * 1 * 1 * (64 / (1 + |t|) ^ 2) := by
            have h12 : 2 * (vT t ^ 2 / q t) * |vD t| ^ 2 ≤ 2 * 1 * 1 := by
              have h1 := mul_le_mul_of_nonneg_left (hv2_over_q t) zero_le_two
              exact mul_le_mul h1 hd2 (sq_nonneg _) (by positivity)
            exact mul_le_mul h12 (h1q t) (by positivity) (by positivity)
        _ = 128 / (1 + |t|) ^ 2 := by ring
    have hrew : w2 t = vD t ^ 2 / q t + vT t * vD2 t / q t - 2 * vT t ^ 2 * vD t ^ 2 / q t ^ 2 := by
      dsimp [w2]; ring
    rw [hrew]
    calc _ ≤ |vD t ^ 2 / q t + vT t * vD2 t / q t| + |2 * vT t ^ 2 * vD t ^ 2 / q t ^ 2| := abs_sub _ _
      _ ≤ (|vD t ^ 2 / q t| + |vT t * vD2 t / q t|) + |2 * vT t ^ 2 * vD t ^ 2 / q t ^ 2| := by
          gcongr; exact abs_add_le _ _
      _ ≤ (64 / (1 + |t|) ^ 2 + (π * (2 + 4 / π ^ 2)) / (1 + |t|) ^ 2) + 128 / (1 + |t|) ^ 2 := by gcongr
      _ = (192 + π * (2 + 4 / π ^ 2)) / (1 + |t|) ^ 2 := by ring
  have hw3_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |w3 t| ≤ B / (1 + |t|) ^ 2 := by
    let B : ℝ := (6 * π + 2 * Cv3 + 12 * π) * (2 + 4 / π ^ 2) + 1792
    refine ⟨B, by positivity, fun t => ?_⟩
    have hq := hq_pos t
    have h1q_le4 : 1 / q t ≤ 4 := by
      rw [div_le_iff₀ hq]; dsimp [q]; nlinarith [sq_nonneg (vT t)]
    have hrew : w3 t = 3 * vD t * vD2 t / q t + vT t * vD3 t / q t -
        6 * vT t * vD t ^ 3 / q t ^ 2 - 6 * vT t ^ 2 * vD t * vD2 t / q t ^ 2 +
        8 * vT t ^ 3 * vD t ^ 3 / q t ^ 3 := by
      dsimp [w3]; field_simp [hq.ne']; ring
    rw [hrew]
    have h1 : |3 * vD t * vD2 t / q t| ≤ 6 * π * (2 + 4 / π ^ 2) / (1 + |t|) ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hq]
      calc 3 * |vD t| * |vD2 t| / q t = 3 * |vD t| * (1 / q t) * |vD2 t| := by ring
        _ ≤ 3 * 1 * 4 * ((π / 2) * Real.exp (-(π * |t|))) := by
            have ha := mul_le_mul (mul_le_mul_of_nonneg_left (abs_vD_le t) (by norm_num : (0 : ℝ) ≤ 3)) h1q_le4 (by positivity) (by norm_num)
            exact mul_le_mul ha (abs_vD2_decay t) (abs_nonneg _) (by norm_num)
        _ = 6 * π * Real.exp (-(π * |t|)) := by ring
        _ ≤ 6 * π * ((2 + 4 / π ^ 2) / (1 + |t|) ^ 2) := mul_le_mul_of_nonneg_left (hexp_pi t) (by positivity)
        _ = 6 * π * (2 + 4 / π ^ 2) / (1 + |t|) ^ 2 := by ring
    have h2 : |vT t * vD3 t / q t| ≤ 2 * Cv3 * (2 + 4 / π ^ 2) / (1 + |t|) ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos hq]
      calc |vT t| * |vD3 t| / q t = (|vT t| / q t) * |vD3 t| := by ring
        _ ≤ 2 * (Cv3 * Real.exp (-(π * |t|))) := mul_le_mul (hv_over_q t) (hvD3_bd t) (abs_nonneg _) zero_le_two
        _ = 2 * Cv3 * Real.exp (-(π * |t|)) := by ring
        _ ≤ 2 * Cv3 * ((2 + 4 / π ^ 2) / (1 + |t|) ^ 2) := mul_le_mul_of_nonneg_left (hexp_pi t) (by positivity)
        _ = 2 * Cv3 * (2 + 4 / π ^ 2) / (1 + |t|) ^ 2 := by ring
    have h3 : |6 * vT t * vD t ^ 3 / q t ^ 2| ≤ 768 / (1 + |t|) ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow, abs_of_pos (pow_pos hq 2)]
      have hd3 : |vD t| ^ 3 ≤ 1 := (pow_le_pow_left₀ (abs_nonneg _) (abs_vD_le t) 3).trans_eq (one_pow 3)
      calc 6 * |vT t| * |vD t| ^ 3 / q t ^ 2 = 6 * (|vT t| / q t) * |vD t| ^ 3 * (1 / q t) := by ring
        _ ≤ 6 * 2 * 1 * (64 / (1 + |t|) ^ 2) := by
            have ha := mul_le_mul (mul_le_mul_of_nonneg_left (hv_over_q t) (by norm_num : (0 : ℝ) ≤ 6)) hd3 (by positivity) (by norm_num)
            exact mul_le_mul ha (h1q t) (by positivity) (by norm_num)
        _ = 768 / (1 + |t|) ^ 2 := by ring
    have h4 : |6 * vT t ^ 2 * vD t * vD2 t / q t ^ 2| ≤ 12 * π * (2 + 4 / π ^ 2) / (1 + |t|) ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
        abs_pow, sq_abs, abs_of_pos (pow_pos hq 2)]
      calc 6 * vT t ^ 2 * |vD t| * |vD2 t| / q t ^ 2 = 6 * (vT t ^ 2 / q t) * |vD t| * (1 / q t) * |vD2 t| := by ring
        _ ≤ 6 * 1 * 1 * 4 * ((π / 2) * Real.exp (-(π * |t|))) := by
            have ha := mul_le_mul (mul_le_mul_of_nonneg_left (hv2_over_q t) (by norm_num : (0 : ℝ) ≤ 6)) (abs_vD_le t) (abs_nonneg _) (by norm_num)
            have hb := mul_le_mul ha h1q_le4 (by positivity) (by norm_num)
            exact mul_le_mul hb (abs_vD2_decay t) (abs_nonneg _) (by norm_num)
        _ = 12 * π * Real.exp (-(π * |t|)) := by ring
        _ ≤ 12 * π * ((2 + 4 / π ^ 2) / (1 + |t|) ^ 2) := mul_le_mul_of_nonneg_left (hexp_pi t) (by positivity)
        _ = 12 * π * (2 + 4 / π ^ 2) / (1 + |t|) ^ 2 := by ring
    have h5 : |8 * vT t ^ 3 * vD t ^ 3 / q t ^ 3| ≤ 1024 / (1 + |t|) ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_pow, abs_pow,
        abs_of_pos (pow_pos hq 3)]
      have hd3 : |vD t| ^ 3 ≤ 1 := (pow_le_pow_left₀ (abs_nonneg _) (abs_vD_le t) 3).trans_eq (one_pow 3)
      have hv3 : |vT t| ^ 3 / q t ^ 2 ≤ 2 := by
        have hsq : |vT t| ^ 2 = vT t ^ 2 := sq_abs _
        calc |vT t| ^ 3 / q t ^ 2 = (|vT t| ^ 2 / q t) * (|vT t| / q t) := by ring
          _ = (vT t ^ 2 / q t) * (|vT t| / q t) := by rw [hsq]
          _ ≤ 1 * 2 := mul_le_mul (hv2_over_q t) (hv_over_q t) (by positivity) zero_le_one
          _ = 2 := one_mul 2
      have h16 : 8 * (|vT t| ^ 3 / q t ^ 2) * |vD t| ^ 3 ≤ 16 := by
        have ha := mul_le_mul (mul_le_mul_of_nonneg_left hv3 (by norm_num : (0 : ℝ) ≤ 8)) hd3 (by positivity) (by norm_num)
        linarith
      calc 8 * |vT t| ^ 3 * |vD t| ^ 3 / q t ^ 3 = (8 * (|vT t| ^ 3 / q t ^ 2) * |vD t| ^ 3) * (1 / q t) := by ring
        _ ≤ 16 * (64 / (1 + |t|) ^ 2) := mul_le_mul h16 (h1q t) (by positivity) (by norm_num)
        _ = 1024 / (1 + |t|) ^ 2 := by ring
    have htri : |3 * vD t * vD2 t / q t + vT t * vD3 t / q t - 6 * vT t * vD t ^ 3 / q t ^ 2 -
        6 * vT t ^ 2 * vD t * vD2 t / q t ^ 2 + 8 * vT t ^ 3 * vD t ^ 3 / q t ^ 3| ≤
        |3 * vD t * vD2 t / q t| + |vT t * vD3 t / q t| + |6 * vT t * vD t ^ 3 / q t ^ 2| +
        |6 * vT t ^ 2 * vD t * vD2 t / q t ^ 2| + |8 * vT t ^ 3 * vD t ^ 3 / q t ^ 3| := by
      calc _ ≤ |3 * vD t * vD2 t / q t + vT t * vD3 t / q t - 6 * vT t * vD t ^ 3 / q t ^ 2 -
              6 * vT t ^ 2 * vD t * vD2 t / q t ^ 2| + |8 * vT t ^ 3 * vD t ^ 3 / q t ^ 3| := abs_add_le _ _
        _ ≤ |3 * vD t * vD2 t / q t + vT t * vD3 t / q t - 6 * vT t * vD t ^ 3 / q t ^ 2| +
              |6 * vT t ^ 2 * vD t * vD2 t / q t ^ 2| + |8 * vT t ^ 3 * vD t ^ 3 / q t ^ 3| := by
            gcongr; exact abs_sub _ _
        _ ≤ |3 * vD t * vD2 t / q t + vT t * vD3 t / q t| + |6 * vT t * vD t ^ 3 / q t ^ 2| +
              |6 * vT t ^ 2 * vD t * vD2 t / q t ^ 2| + |8 * vT t ^ 3 * vD t ^ 3 / q t ^ 3| := by
            gcongr; exact abs_sub _ _
        _ ≤ _ := by gcongr; exact abs_add_le _ _
    exact htri.trans (by
      have := add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5
      refine this.trans_eq ?_; dsimp [B]; ring)
  obtain ⟨Bu3, hBu3, hbu3⟩ := hu3_bd
  obtain ⟨Bw3, hBw3, hbw3⟩ := hw3_bd
  refine ⟨fun t => u1 t + w1 t, fun t => u2 t + w2 t, fun t => u3 t + w3 t,
    fun t => by unfold aW; exact (hu1 t).add (hw1 t),
    fun t => (hu2 t).add (hw2 t), fun t => (hu3 t).add (hw3 t),
    1 / (2 * xiStar) + 2,
    (π * (2 + 4 / π ^ 2) / c_x + 1 / (4 * c_x ^ 2)) + (192 + π * (2 + 4 / π ^ 2)),
    Bu3 + Bw3, by positivity [xiStar_pos], by positivity [Real.pi_pos], add_nonneg hBu3 hBw3,
    fun t => (abs_add_le _ _).trans (add_le_add (hu1_bd t) (hw1_bd t)),
    fun t => (abs_add_le _ _).trans ((add_le_add (hu2_bd t) (hw2_bd t)).trans_eq (by ring)),
    fun t => (abs_add_le _ _).trans ((add_le_add (hbu3 t) (hbw3 t)).trans_eq (by ring))⟩

private lemma logOneSubExp_deriv_data {μ : ℝ} (hμ : 0 < μ) :
    ∃ d1 d2 d3 : ℝ → ℝ,
      (∀ t, HasDerivAt (fun s => Real.log (1 - Real.exp (-(4 * π * μ * xT s)))) (d1 t) t) ∧
      (∀ t, HasDerivAt d1 (d2 t) t) ∧
      (∀ t, HasDerivAt d2 (d3 t) t) ∧
      ∃ B1 B2 B3 : ℝ, 0 ≤ B1 ∧ 0 ≤ B2 ∧ 0 ≤ B3 ∧
        (∀ t, |d1 t| ≤ B1) ∧
        (∀ t, |d2 t| ≤ B2 / (1 + |t|) ^ 2) ∧
        (∀ t, |d3 t| ≤ B3 / (1 + |t|) ^ 2) := by
  let E : ℝ → ℝ := fun t => Real.exp (-(4 * π * μ * xT t))
  let W : ℝ → ℝ := fun t => E t / (1 - E t)
  let E0 : ℝ := Real.exp (-(4 * π * μ * xiStar))
  have hpi := Real.pi_pos
  have hE0_lt1 : E0 < 1 := Real.exp_lt_one_iff.mpr (by have := xiStar_pos; nlinarith [mul_pos hpi hμ])
  have hE_le : ∀ t, E t ≤ E0 := fun t => Real.exp_le_exp.mpr (by
    have := xiStar_le_xT t; nlinarith [mul_pos hpi hμ])
  have hE_lt1 : ∀ t, E t < 1 := fun t => lt_of_le_of_lt (hE_le t) hE0_lt1
  have hE_exp : ∀ t, E t ≤ Real.exp (-(2 * π * μ * |t|)) := fun t => Real.exp_le_exp.mpr (by
    have := xT_ge_half_abs t; nlinarith [mul_pos hpi hμ])
  have hW_pos : ∀ t, 0 < W t := fun t => div_pos (Real.exp_pos _) (sub_pos.mpr (hE_lt1 t))
  let W0 : ℝ := 1 / (1 - E0)
  have hW0_pos : 0 < W0 := div_pos one_pos (sub_pos.mpr hE0_lt1)
  have hW_exp : ∀ t, W t ≤ W0 * Real.exp (-(2 * π * μ * |t|)) := fun t => by
    dsimp [W, W0]
    rw [div_eq_mul_inv, one_div, mul_comm (1 - E0)⁻¹]
    exact mul_le_mul (hE_exp t) (inv_anti₀ (sub_pos.mpr hE0_lt1) (by linarith [hE_le t]))
      (inv_nonneg.mpr (sub_pos.mpr (hE_lt1 t)).le) (Real.exp_pos _).le
  have hW_bdd : ∀ t, W t ≤ W0 := fun t => (hW_exp t).trans (by
    have : Real.exp (-(2 * π * μ * |t|)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_pos hpi hμ; nlinarith [abs_nonneg t])
    nlinarith)
  have hE_d : ∀ t, HasDerivAt E (-(2 * π * μ) * Tt t * E t) t := fun t => by
    have h1 := ((hasDerivAt_xT t).const_mul (-(4 * π * μ))).exp
    have hfun : (fun s => Real.exp (-(4 * π * μ) * xT s)) = E := by ext s; dsimp [E]; ring_nf
    rw [hfun] at h1
    refine h1.congr_deriv ?_; dsimp [E]; rw [xD_eq_half_tanh]; ring
  let Wp : ℝ → ℝ := fun t => -(2 * π * μ) * Tt t * W t * (1 + W t)
  have hW_d : ∀ t, HasDerivAt W (Wp t) t := fun t => by
    have h1 := (hE_d t).div ((hasDerivAt_const t (1 : ℝ)).sub (hE_d t)) (sub_pos.mpr (hE_lt1 t)).ne'
    refine h1.congr_deriv ?_; dsimp [Wp, W]; field_simp [(sub_pos.mpr (hE_lt1 t)).ne']; ring
  let Wpp : ℝ → ℝ := fun t => -(2 * π * μ) * (Tp t * W t * (1 + W t) + Tt t * Wp t * (1 + 2 * W t))
  have hWp_d : ∀ t, HasDerivAt Wp (Wpp t) t := fun t => by
    have ha := (hasDerivAt_Tt t).mul (hW_d t)
    have hb := ha.mul ((hasDerivAt_const t (1 : ℝ)).add (hW_d t))
    have hc := hb.const_mul (-(2 * π * μ))
    refine (hc.congr_of_eventuallyEq (f₁ := Wp) (Eventually.of_forall fun s => by
      dsimp [Wp, Pi.mul_apply, Pi.add_apply]; ring)).congr_deriv ?_
    dsimp [Wpp, Wp, Pi.mul_apply, Pi.add_apply]; unfold Tp; ring
  let d1 : ℝ → ℝ := fun t => 2 * π * μ * Tt t * W t
  let d2 : ℝ → ℝ := fun t => 2 * π * μ * (Tp t * W t + Tt t * Wp t)
  let d3 : ℝ → ℝ := fun t => 2 * π * μ * (Tpp t * W t + 2 * Tp t * Wp t + Tt t * Wpp t)
  have hd1 : ∀ t, HasDerivAt (fun s => Real.log (1 - E s)) (d1 t) t := fun t => by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hE_d t)).log (sub_pos.mpr (hE_lt1 t)).ne'
    refine h1.congr_deriv ?_; dsimp [d1, W]; ring
  have hd2 : ∀ t, HasDerivAt d1 (d2 t) t := fun t => by
    have h1 := ((hasDerivAt_Tt t).mul (hW_d t)).const_mul (2 * π * μ)
    refine (h1.congr_of_eventuallyEq (f₁ := d1) (Eventually.of_forall fun s => by
      dsimp [d1, Pi.mul_apply]; ring)).congr_deriv ?_
    dsimp [d2]; unfold Tp; ring
  have hd3 : ∀ t, HasDerivAt d2 (d3 t) t := fun t => by
    have ha := (hasDerivAt_Tp t).mul (hW_d t)
    have hb := (hasDerivAt_Tt t).mul (hWp_d t)
    refine ((ha.add hb).const_mul (2 * π * μ)).congr_deriv ?_
    dsimp [d3]; unfold Tp; ring
  have hWp_bd : ∀ t, |Wp t| ≤ 2 * π * μ * (1 + W0) * W t := fun t => by
    have hWt := hW_pos t
    dsimp [Wp]; rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * π * μ),
      abs_of_pos hWt, abs_of_pos (by linarith : 0 < 1 + W t)]
    have h1 : 2 * π * μ * |Tt t| ≤ 2 * π * μ * 1 := mul_le_mul_of_nonneg_left (abs_Tt_le t) (by positivity)
    have h2 : 1 + W t ≤ 1 + W0 := by linarith [hW_bdd t]
    have h12 := mul_le_mul_of_nonneg_right h1 hWt.le
    exact (mul_le_mul h12 h2 (by linarith) (by positivity)).trans_eq (by ring)
  let CWp : ℝ := 2 * π * μ * (1 + W0)
  have hCWp_pos : 0 < CWp := by positivity
  have hWpp_bd : ∀ t, |Wpp t| ≤ 2 * π * μ * (π * (1 + W0) + CWp * (1 + 2 * W0)) * W t := fun t => by
    have hWt := hW_pos t
    dsimp [Wpp]; rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * π * μ)]
    have ht1 : |Tp t * W t * (1 + W t)| ≤ π * (1 + W0) * W t := by
      rw [abs_mul, abs_mul, abs_of_pos hWt, abs_of_pos (by linarith : 0 < 1 + W t)]
      have h1 := mul_le_mul_of_nonneg_right (abs_Tp_le t) hWt.le
      exact (mul_le_mul h1 (by linarith [hW_bdd t] : 1 + W t ≤ 1 + W0) (by linarith)
        (by positivity)).trans_eq (by ring)
    have ht2 : |Tt t * Wp t * (1 + 2 * W t)| ≤ CWp * (1 + 2 * W0) * W t := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 + 2 * W t)]
      have h1 : |Tt t| * |Wp t| ≤ 1 * (CWp * W t) :=
        mul_le_mul (abs_Tt_le t) (hWp_bd t) (abs_nonneg _) zero_le_one
      exact (mul_le_mul h1 (by linarith [hW_bdd t] : 1 + 2 * W t ≤ 1 + 2 * W0)
        (by linarith) (by positivity)).trans_eq (by ring)
    have hsum := (abs_add_le _ _).trans (add_le_add ht1 ht2)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity [Real.pi_pos])).trans_eq (by ring)
  let CWpp : ℝ := 2 * π * μ * (π * (1 + W0) + CWp * (1 + 2 * W0))
  have hCWpp_pos : 0 < CWpp := by positivity [Real.pi_pos]
  let Kexp : ℝ := 2 + 4 / (2 * π * μ) ^ 2
  have hexp_inv : ∀ t, W t ≤ W0 * Kexp / (1 + |t|) ^ 2 := fun t =>
    (hW_exp t).trans ((mul_le_mul_of_nonneg_left (exp_neg_le_inv_sq (by positivity [Real.pi_pos]) t) hW0_pos.le).trans_eq (by dsimp [Kexp]; ring))
  refine ⟨d1, d2, d3, hd1, hd2, hd3,
    2 * π * μ * W0,
    2 * π * μ * (π + CWp) * (W0 * Kexp),
    2 * π * μ * (3 * π ^ 2 + 2 * π * CWp + CWpp) * (W0 * Kexp),
    by positivity [Real.pi_pos], by positivity [Real.pi_pos], by positivity [Real.pi_pos],
    fun t => ?_, fun t => ?_, fun t => ?_⟩
  · dsimp [d1]; rw [abs_mul, abs_mul, abs_of_pos (by positivity [Real.pi_pos]), abs_of_pos (hW_pos t)]
    have h1 := mul_le_mul_of_nonneg_left (abs_Tt_le t) (by positivity [Real.pi_pos] : 0 ≤ 2 * π * μ)
    exact (mul_le_mul h1 (hW_bdd t) (hW_pos t).le (by positivity [Real.pi_pos])).trans_eq (by ring)
  · dsimp [d2]; rw [abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
    have ht1 : |Tp t * W t| ≤ π * W t := by
      rw [abs_mul, abs_of_pos (hW_pos t)]; exact mul_le_mul_of_nonneg_right (abs_Tp_le t) (hW_pos t).le
    have ht2 : |Tt t * Wp t| ≤ CWp * W t := by
      rw [abs_mul]; exact (mul_le_mul (abs_Tt_le t) (hWp_bd t) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h1 : |Tp t * W t + Tt t * Wp t| ≤ (π + CWp) * W t := by
      linarith [abs_add_le (Tp t * W t) (Tt t * Wp t)]
    calc 2 * π * μ * |Tp t * W t + Tt t * Wp t| ≤ 2 * π * μ * ((π + CWp) * W t) :=
          mul_le_mul_of_nonneg_left h1 (by positivity [Real.pi_pos])
      _ ≤ 2 * π * μ * ((π + CWp) * (W0 * Kexp / (1 + |t|) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hexp_inv t) (by positivity [Real.pi_pos]))
            (by positivity [Real.pi_pos])
      _ = _ := by ring
  · dsimp [d3]; rw [abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
    have ht1 : |Tpp t * W t| ≤ 3 * π ^ 2 * W t := by
      rw [abs_mul, abs_of_pos (hW_pos t)]; exact mul_le_mul_of_nonneg_right (abs_Tpp_le t) (hW_pos t).le
    have ht2 : |2 * Tp t * Wp t| ≤ 2 * π * CWp * W t := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
      have h1 := mul_le_mul_of_nonneg_left (abs_Tp_le t) zero_le_two
      exact (mul_le_mul h1 (hWp_bd t) (abs_nonneg _) (by positivity [Real.pi_pos])).trans_eq (by ring)
    have ht3 : |Tt t * Wpp t| ≤ CWpp * W t := by
      rw [abs_mul]; exact (mul_le_mul (abs_Tt_le t) (hWpp_bd t) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h1 : |Tpp t * W t + 2 * Tp t * Wp t + Tt t * Wpp t| ≤ (3 * π ^ 2 + 2 * π * CWp + CWpp) * W t := by
      have ha := abs_add_le (Tpp t * W t + 2 * Tp t * Wp t) (Tt t * Wpp t)
      have hb := abs_add_le (Tpp t * W t) (2 * Tp t * Wp t)
      linarith
    calc 2 * π * μ * |Tpp t * W t + 2 * Tp t * Wp t + Tt t * Wpp t|
        ≤ 2 * π * μ * ((3 * π ^ 2 + 2 * π * CWp + CWpp) * W t) :=
          mul_le_mul_of_nonneg_left h1 (by positivity [Real.pi_pos])
      _ ≤ 2 * π * μ * ((3 * π ^ 2 + 2 * π * CWp + CWpp) * (W0 * Kexp / (1 + |t|) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hexp_inv t) (by positivity [Real.pi_pos]))
            (by positivity [Real.pi_pos])
      _ = _ := by ring

/-! ### 3. Continuous phase branch `thetaOutWAT` for `GoutWA prob.w (nullAmp prob)` -/

/-- Continuous phase branch of `GoutWA prob.w (nullAmp prob) (i tanh(π τ / 4))` on `ℝ`. -/
def thetaOutWAT (prob : FixedWeightProblem) (τ : ℝ) : ℝ :=
  (hbarA (aWA prob.w (nullAmp prob)) ((τ : ℂ) * Complex.I)).im -
    (5 / 2) * Real.arctan (Real.tanh (π * τ / 4)) +
    ((2 * ((prob.w - 1 : ℕ) : ℝ) + 1) / 4) * Real.arctan (2 * vT τ)

private lemma exp_I_arg_goutWA_eq_thetaOutWAT (prob : FixedWeightProblem) {τ : ℝ} (hτ : 0 < τ) :
    Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
        (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ)) =
      Complex.exp (Complex.I * (thetaOutWAT prob τ : ℂ)) := by
  set y : ℝ := Real.tanh (π * τ / 4)
  have hy_mem : y ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [y]; rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr (by positivity [Real.pi_pos])) (Real.cosh_pos _),
      Real.tanh_lt_one _⟩
  have hA := jetAmplitude_nullAmp prob
  have hG_ne : GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ)) ≠ 0 := by
    intro h0
    have hm := goutWA_modulus prob.w prob.hw hA hy_mem
    rw [h0, norm_zero] at hm
    obtain ⟨lo, hlo, hAlo⟩ := hA.lower
    have hW_pos : 0 < WslitWA prob.w (nullAmp prob) y := by
      unfold WslitWA
      have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy_mem.1, hy_mem.2]
      have h2 : 0 < xOf y := xOf_pos hy_mem
      have h3 : 0 < nullAmp prob (xOf y) := lt_of_lt_of_le hlo (hAlo _ (by
        rw [show y = Real.tanh (π * τ / 4) from rfl, xOf_tanh]; exact xiStar_le_xT τ))
      have h4 : 0 < nullAmp prob xiStar := lt_of_lt_of_le hlo (hAlo xiStar le_rfl)
      positivity [xiStar_pos]
    linarith
  -- Both sides equal `GoutWA ... / ‖GoutWA ...‖`!
  have hLHS : GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ)) /
      (‖GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))‖ : ℂ) =
      Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ)) := by
    set G := GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hG_ne)), mul_comm _ (‖G‖ : ℂ),
      show Complex.I * (Complex.arg G : ℂ) = (Complex.arg G : ℂ) * Complex.I by ring]
    exact (Complex.norm_mul_exp_arg_mul_I G).symm
  rw [← hLHS]
  -- Compute polar form of each factor of `GoutWA`:
  have hsτ : slitTau y = τ := by
    unfold slitTau; dsimp [y]; rw [Real.artanh_tanh]; field_simp [Real.pi_pos.ne']
  have hv_eq : vOf y = vT τ := vOf_tanh hτ.le
  set p : ℝ := (2 * ((prob.w - 1 : ℕ) : ℝ) + 1) / 4
  have h1my : (1 : ℂ) - Complex.I * (y : ℂ) =
      (√(1 + y ^ 2) : ℂ) * Complex.exp (Complex.I * ((-(Real.arctan y) : ℝ) : ℂ)) := by
    have hcos : Real.cos (Real.arctan y) = 1 / √(1 + y ^ 2) := Real.cos_arctan y
    have hsin : Real.sin (Real.arctan y) = y / √(1 + y ^ 2) := Real.sin_arctan y
    rw [show Complex.I * ((-(Real.arctan y) : ℝ) : ℂ) = ((-(Real.arctan y) : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hcos, hsin]
    have hs : (√(1 + y ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    push_cast; field_simp [hs]; ring
  have h1py : (1 : ℂ) + Complex.I * (y : ℂ) =
      (√(1 + y ^ 2) : ℂ) * Complex.exp (Complex.I * ((Real.arctan y : ℝ) : ℂ)) := by
    have hcos : Real.cos (Real.arctan y) = 1 / √(1 + y ^ 2) := Real.cos_arctan y
    have hsin : Real.sin (Real.arctan y) = y / √(1 + y ^ 2) := Real.sin_arctan y
    rw [show Complex.I * ((Real.arctan y : ℝ) : ℂ) = ((Real.arctan y : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    have hs : (√(1 + y ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    push_cast; field_simp [hs]
  have hslit_pol : slitVal y = (‖slitVal y‖ : ℂ) * Complex.exp (Complex.I * ((-(Real.arctan (2 * vT τ)) : ℝ) : ℂ)) := by
    have heq := slitVal_eq hy_mem
    have hnorm := norm_slitVal hy_mem
    rw [hv_eq] at heq hnorm
    have hcos : Real.cos (Real.arctan (2 * vT τ)) = 1 / √(1 + (2 * vT τ) ^ 2) := Real.cos_arctan _
    have hsin : Real.sin (Real.arctan (2 * vT τ)) = 2 * vT τ / √(1 + (2 * vT τ) ^ 2) := Real.sin_arctan _
    have hsq : √(1 + (2 * vT τ) ^ 2) = 2 * √(vT τ ^ 2 + 1 / 4) := by
      rw [show (2 : ℝ) * √(vT τ ^ 2 + 1 / 4) = √(4 * (vT τ ^ 2 + 1 / 4)) by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show √4 = 2 by norm_num]]
      congr 1; ring
    rw [hnorm, heq, show Complex.I * ((-(Real.arctan (2 * vT τ)) : ℝ) : ℂ) = ((-(Real.arctan (2 * vT τ)) : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hcos, hsin, hsq]
    have hs : (√(vT τ ^ 2 + 1 / 4) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hx : (xOf y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (xOf_pos hy_mem).ne'
    push_cast
    set S : ℂ := (√(vT τ ^ 2 + 1 / 4) : ℂ)
    field_simp [hs, hx]; ring
  -- Helper: `(r * exp(i θ)) ^ α = r ^ α * exp(i α θ)` for `r > 0`, `θ ∈ (-π, π)`.
  have hcpow_pol : ∀ {r θ α : ℝ}, 0 < r → |θ| < π →
      ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (α : ℂ) =
        ((r ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * ((α * θ : ℝ) : ℂ)) := by
    intro r θ α hr hθ
    have harg_im : (((Real.log r : ℂ) + Complex.I * (θ : ℂ)).im) ∈ Ioc (-π) π := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, one_mul, zero_add]
      exact ⟨(abs_lt.mp hθ).1, (abs_lt.mp hθ).2.le⟩
    have hexp_eq : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp ((Real.log r : ℂ) + Complex.I * (θ : ℂ)) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
    rw [hexp_eq, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp harg_im.1 harg_im.2]
    rw [add_mul, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← Real.rpow_def_of_pos hr]
    congr 2; push_cast; ring
  have harctan_lt : ∀ x : ℝ, |Real.arctan x| < π := fun x =>
    (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩).trans
      (by linarith [Real.pi_pos])
  have h1my_p : ((1 : ℂ) - Complex.I * (y : ℂ)) ^ (1 / 2 : ℂ) =
      ((√(1 + y ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(1 / 2) * Real.arctan y : ℝ) : ℂ)) := by
    rw [h1my, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      hcpow_pol (Real.sqrt_pos.mpr (by positivity)) (by rw [abs_neg]; exact harctan_lt y)]
    congr 2; push_cast; ring
  have h1py_p : ((1 : ℂ) + Complex.I * (y : ℂ)) ^ 2 =
      ((√(1 + y ^ 2) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Real.arctan y : ℝ) : ℂ)) := by
    rw [h1py, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hslit_p : (slitVal y) ^ (-((p : ℝ) : ℂ)) =
      ((‖slitVal y‖ ^ (-p) : ℝ) : ℂ) * Complex.exp (Complex.I * ((p * Real.arctan (2 * vT τ) : ℝ) : ℂ)) := by
    have hsn : 0 < ‖slitVal y‖ := by rw [norm_slitVal hy_mem]; have := xOf_pos hy_mem; positivity
    conv_lhs => rw [hslit_pol]
    rw [show -((p : ℝ) : ℂ) = ((-p : ℝ) : ℂ) by push_cast; ring,
      hcpow_pol hsn (by rw [abs_neg]; exact harctan_lt (2 * vT τ))]
    congr 2; push_cast; ring
  set h := hbarA (aWA prob.w (nullAmp prob)) ((τ : ℂ) * Complex.I)
  have hh_pol : Complex.exp h = ((Real.exp h.re : ℝ) : ℂ) * Complex.exp (Complex.I * (h.im : ℂ)) := by
    conv_lhs => rw [← Complex.re_add_im h]
    rw [Complex.exp_add, ← Complex.ofReal_exp]; congr 2; ring
  have hG_pol : GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ)) =
      ((Real.exp h.re * √(1 + y ^ 2) ^ (1 / 2 : ℝ) / √(1 + y ^ 2) ^ 2 * ‖slitVal y‖ ^ (-p) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (thetaOutWAT prob τ : ℂ)) := by
    unfold GoutWA
    rw [sInv_slit hy_mem, hsτ, qBd_slit hy_mem, hh_pol, h1my_p, h1py_p, hslit_p]
    have hdiv_exp : ∀ a b : ℂ, Complex.exp a / Complex.exp b = Complex.exp (a - b) := fun a b =>
      (Complex.exp_sub a b).symm
    have h1 : ((Real.exp h.re : ℝ) : ℂ) * Complex.exp (Complex.I * (h.im : ℂ)) *
        (((√(1 + y ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(1 / 2) * Real.arctan y : ℝ) : ℂ))) /
        (((√(1 + y ^ 2) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Real.arctan y : ℝ) : ℂ))) *
        (((‖slitVal y‖ ^ (-p) : ℝ) : ℂ) * Complex.exp (Complex.I * ((p * Real.arctan (2 * vT τ) : ℝ) : ℂ))) =
        ((Real.exp h.re * √(1 + y ^ 2) ^ (1 / 2 : ℝ) / √(1 + y ^ 2) ^ 2 * ‖slitVal y‖ ^ (-p) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (h.im : ℂ)) * Complex.exp (Complex.I * ((-(1 / 2) * Real.arctan y : ℝ) : ℂ)) /
          Complex.exp (Complex.I * ((2 * Real.arctan y : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((p * Real.arctan (2 * vT τ) : ℝ) : ℂ))) := by
      push_cast; ring
    rw [h1, ← Complex.exp_add, hdiv_exp, ← Complex.exp_add]
    congr 2; unfold thetaOutWAT; dsimp [h, p, y]; push_cast; ring
  have hR_pos : 0 < Real.exp h.re * √(1 + y ^ 2) ^ (1 / 2 : ℝ) / √(1 + y ^ 2) ^ 2 * ‖slitVal y‖ ^ (-p) := by
    have hsn : 0 < ‖slitVal y‖ := by rw [norm_slitVal hy_mem]; positivity [xOf_pos hy_mem]
    positivity
  have hnorm_G : ‖GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))‖ =
      Real.exp h.re * √(1 + y ^ 2) ^ (1 / 2 : ℝ) / √(1 + y ^ 2) ^ 2 * ‖slitVal y‖ ^ (-p) := by
    rw [hG_pol, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hnorm_G, hG_pol, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hR_pos.ne')]

private lemma im_hbarA_aWA (prob : FixedWeightProblem) (τ : ℝ) :
    (hbarA (aWA prob.w (nullAmp prob)) ((τ : ℂ) * Complex.I)).im =
      bdryF (aWA prob.w (nullAmp prob)) τ := by
  have hA := jetAmplitude_nullAmp prob
  have hamp := amp_aWA prob.w hA
  have hmul : ((τ : ℂ) * Complex.I) = Complex.I * (τ : ℂ) := mul_comm _ _
  rw [hmul]
  -- `|aWA t| ≤ M * wlog t`: combine `exists_aAmp_bounds`, boundedness of `log lamT` and `aRel`, and `|aW t| ≤ C * (1 + |t|)`.
  obtain ⟨⟨m0, hm0⟩, ⟨β0, hβ0⟩⟩ := exists_aAmp_bounds
  obtain ⟨M_amp, hM_amp⟩ := abs_le_wlog_of_bounds (by positivity : (0 : ℝ) ≤ 5 * π / 8) hm0 hβ0
  obtain ⟨lo, hlo, hAlo⟩ := hA.lower
  obtain ⟨hi, hAhi⟩ := hA.upper
  have hAξ : 0 < nullAmp prob xiStar := lt_of_lt_of_le hlo (hAlo xiStar le_rfl)
  obtain ⟨d1W, d2W, _, hd1W, hd2W, _, B1W, _, _, hB1W, _, _, hb1W, _, _⟩ := aW_deriv_data
  -- `|aW t| ≤ |aW 0| + B1W * |t|`
  have haW_lin : ∀ t, |aW t| ≤ |aW 0| + B1W * |t| := fun t => by
    have hcW : Continuous aW := continuous_iff_continuousAt.mpr fun s => (hd1W s).continuousAt
    have hdiff : |aW t - aW 0| ≤ B1W * |t| := by
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · obtain ⟨c, _, hce⟩ := exists_hasDerivAt_eq_slope aW d1W hlt hcW.continuousOn (fun s _ => hd1W s)
        have hne : (0 : ℝ) - t ≠ 0 := by linarith
        have heq : aW t - aW 0 = d1W c * t := by rw [eq_div_iff hne] at hce; linarith
        rw [heq, abs_mul]; exact mul_le_mul_of_nonneg_right (hb1W c) (abs_nonneg t)
      · simp
      · obtain ⟨c, _, hce⟩ := exists_hasDerivAt_eq_slope aW d1W hgt hcW.continuousOn (fun s _ => hd1W s)
        have hne : t - (0 : ℝ) ≠ 0 := by linarith
        have heq : aW t - aW 0 = d1W c * t := by rw [eq_div_iff hne] at hce; linarith
        rw [heq, abs_mul]; exact mul_le_mul_of_nonneg_right (hb1W c) (abs_nonneg t)
    have htri := abs_add_le (aW t - aW 0) (aW 0)
    rw [sub_add_cancel] at htri; linarith
  have hlam_bdd : ∀ t, |Real.log (lamT t)| ≤ |Real.log (1 / (1 - Real.exp (-(4 * π * xiStar))))| := fun t => by
    have hE0 : Real.exp (-(4 * π * xiStar)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, xiStar_pos])
    have h1 : 1 ≤ lamT t := by
      unfold lamT
      rw [one_le_div (sub_pos.mpr hE0)]
      have : Real.exp (-(4 * π * xT t)) ≤ Real.exp (-(4 * π * xiStar)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, xiStar_le_xT t])
      linarith
    have h2 : lamT t ≤ 1 / (1 - Real.exp (-(4 * π * xiStar))) := by
      unfold lamT
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(4 * π * xT t))]) (sub_pos.mpr hE0).le
    have hlog_nn : 0 ≤ Real.log (lamT t) := Real.log_nonneg h1
    rw [abs_of_nonneg hlog_nn]
    exact (Real.log_le_log (by linarith) h2).trans (le_abs_self _)
  have haRel_bdd : ∀ t, |aRel (nullAmp prob) t| ≤ max |Real.log (lo / nullAmp prob xiStar)| |Real.log (hi / nullAmp prob xiStar)| := fun t => by
    have h1 : lo / nullAmp prob xiStar ≤ nullAmp prob (xT t) / nullAmp prob xiStar :=
      div_le_div_of_nonneg_right (hAlo _ (xiStar_le_xT t)) hAξ.le
    have h2 : nullAmp prob (xT t) / nullAmp prob xiStar ≤ hi / nullAmp prob xiStar :=
      div_le_div_of_nonneg_right (hAhi _ (xiStar_le_xT t)) hAξ.le
    have hlog1 : Real.log (lo / nullAmp prob xiStar) ≤ aRel (nullAmp prob) t :=
      Real.log_le_log (div_pos hlo hAξ) h1
    have hlog2 : aRel (nullAmp prob) t ≤ Real.log (hi / nullAmp prob xiStar) :=
      Real.log_le_log (div_pos (lt_of_lt_of_le hlo (hAlo _ (xiStar_le_xT t))) hAξ) h2
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans (by linarith [neg_abs_le (Real.log (lo / nullAmp prob xiStar))]),
      hlog2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have haW_lo : ∀ t, Real.log (1 / (2 * xiStar)) ≤ aW t := fun t => by
    unfold aW
    have hx1 : 0 ≤ Real.log (xT t / xiStar) :=
      Real.log_nonneg ((one_le_div xiStar_pos).mpr (xiStar_le_xT t))
    have hb1 : 1 / (2 * xiStar) ≤ bT t / xiStar := by
      have hb_half : (1 / 2 : ℝ) ≤ bT t := by
        unfold bT; rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg (vT t)]
      rw [div_le_div_iff₀ (by positivity [xiStar_pos]) xiStar_pos]; nlinarith [xiStar_pos]
    have hb_log := Real.log_le_log (by positivity [xiStar_pos]) hb1
    linarith
  let C_const : ℝ := 2 * |Real.log (1 / (1 - Real.exp (-(4 * π * xiStar))))| +
      (((prob.w - 1 : ℕ) : ℝ) / 2) * |aW 0| +
      max |Real.log (lo / nullAmp prob xiStar)| |Real.log (hi / nullAmp prob xiStar)|
  let α_lin : ℝ := 5 * π / 8 + (((prob.w - 1 : ℕ) : ℝ) / 2) * B1W
  have haWA_lo : ∀ t, m0 - C_const + (((prob.w - 1 : ℕ) : ℝ) / 2) * Real.log (1 / (2 * xiStar)) ≤
      aWA prob.w (nullAmp prob) t := fun t => by
    unfold aWA
    have h1 := hm0 t
    have h2 := (abs_le.mp (hlam_bdd t)).2
    have h3 := haW_lo t
    have h4 := (abs_le.mp (haRel_bdd t)).1
    have hw_nn : 0 ≤ (((prob.w - 1 : ℕ) : ℝ) / 2) := by positivity
    have h3' := mul_le_mul_of_nonneg_left h3 hw_nn
    dsimp [C_const]; nlinarith [abs_nonneg (aW 0)]
  have haWA_hi : ∀ t, aWA prob.w (nullAmp prob) t ≤ α_lin * |t| + (β0 + C_const) := fun t => by
    unfold aWA
    have h1 := hβ0 t
    have h2 := (abs_le.mp (hlam_bdd t)).1
    have h3 := (abs_le.mp (haW_lin t)).2
    have h4 := (abs_le.mp (haRel_bdd t)).2
    have hw_nn : 0 ≤ (((prob.w - 1 : ℕ) : ℝ) / 2) := by positivity
    dsimp [α_lin, C_const]; nlinarith
  obtain ⟨M_tot, hM_tot⟩ := abs_le_wlog_of_bounds (by positivity [Real.pi_pos] : 0 ≤ α_lin) haWA_lo haWA_hi
  -- `aWA` is `C¹` on `ℝ`, hence `LocalLip` everywhere.
  have hd_lam : ∀ t, HasDerivAt (fun s => Real.log (lamT s)) (m1 t / 2) t := fun t => by
    have hrew : (fun s => Real.log (lamT s)) = fun s =>
        Real.log (1 - Real.exp (-(4 * π * xT s))) - Real.log (1 - Real.exp (-(4 * π * xiStar))) := by
      ext s; unfold lamT
      have h1 : 0 < 1 - Real.exp (-(4 * π * xT s)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, xT_pos s]))
      have h2 : 0 < 1 - Real.exp (-(4 * π * xiStar)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, xiStar_pos]))
      exact Real.log_div h1.ne' h2.ne'
    rw [hrew]
    have hE_d : HasDerivAt (fun s => 1 - Real.exp (-(4 * π * xT s)))
        (2 * π * Tt t * Et t) t := by
      have h1 := ((hasDerivAt_xT t).const_mul (-(4 * π))).exp
      have hfun : (fun s => Real.exp (-(4 * π) * xT s)) = fun s => Real.exp (-(4 * π * xT s)) := by ext s; ring_nf
      rw [hfun] at h1
      refine ((hasDerivAt_const t (1 : ℝ)).sub h1).congr_deriv ?_
      rw [xD_eq_half_tanh]; unfold Et; ring
    have h1 := hE_d.log (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, xT_pos t]))).ne'
    refine (h1.sub_const _).congr_deriv ?_
    unfold m1 Wt Et; ring
  have hd_rel : ∃ dr : ℝ → ℝ, (∀ t, HasDerivAt (aRel (nullAmp prob)) (dr t) t) ∧ Continuous dr := by
    have hsum : aRel (nullAmp prob) = fun t => ∑ l : Fin prob.m,
        (Real.log (1 - Real.exp (-(4 * π * prob.μ l * xT t))) -
          Real.log (1 - Real.exp (-(4 * π * prob.μ l * xiStar)))) := by
      ext t; unfold aRel
      rw [nullAmp_eq_prod, nullAmp_eq_prod, ← Finset.prod_div_distrib, Real.log_prod]
      · refine Finset.sum_congr rfl fun l _ => ?_
        have h1 : 0 < 1 - Real.exp (-(4 * π * prob.μ l * xT t)) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := mul_pos Real.pi_pos (prob.hμ l); nlinarith [xT_pos t]))
        have h2 : 0 < 1 - Real.exp (-(4 * π * prob.μ l * xiStar)) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := mul_pos Real.pi_pos (prob.hμ l); nlinarith [xiStar_pos]))
        rw [show -4 * π * prob.μ l * xT t = -(4 * π * prob.μ l * xT t) by ring,
          show -4 * π * prob.μ l * xiStar = -(4 * π * prob.μ l * xiStar) by ring]
        exact Real.log_div h1.ne' h2.ne'
      · intro l _
        have h1 : 0 < 1 - Real.exp (-4 * π * prob.μ l * xT t) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := mul_pos Real.pi_pos (prob.hμ l); nlinarith [xT_pos t]))
        have h2 : 0 < 1 - Real.exp (-4 * π * prob.μ l * xiStar) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := mul_pos Real.pi_pos (prob.hμ l); nlinarith [xiStar_pos]))
        exact (div_pos h1 h2).ne'
    have hterm : ∀ l : Fin prob.m, ∃ d : ℝ → ℝ,
        (∀ t, HasDerivAt (fun s => Real.log (1 - Real.exp (-(4 * π * prob.μ l * xT s))) -
            Real.log (1 - Real.exp (-(4 * π * prob.μ l * xiStar)))) (d t) t) ∧ Continuous d := fun l => by
      obtain ⟨d1, d2, _, h1, h2, _, _⟩ := logOneSubExp_deriv_data (prob.hμ l)
      exact ⟨d1, fun t => (h1 t).sub_const _, continuous_iff_continuousAt.mpr fun t => (h2 t).continuousAt⟩
    choose df hdf hcf using hterm
    refine ⟨fun t => ∑ l : Fin prob.m, df l t, fun t => ?_, by fun_prop⟩
    rw [hsum]
    exact HasDerivAt.fun_sum fun l _ => hdf l t
  obtain ⟨dr, hdr, hcdr⟩ := hd_rel
  have hd_aWA : ∀ t, HasDerivAt (aWA prob.w (nullAmp prob))
      (aD t - 2 * (m1 t / 2) + (((prob.w - 1 : ℕ) : ℝ) / 2) * d1W t + dr t) t := fun t => by
    unfold aWA
    exact (((hasDerivAt_aAmp t).sub ((hd_lam t).const_mul 2)).add
      ((hd1W t).const_mul (((prob.w - 1 : ℕ) : ℝ) / 2))).add (hdr t)
  have hc_aWA' : Continuous (fun t => aD t - 2 * (m1 t / 2) + (((prob.w - 1 : ℕ) : ℝ) / 2) * d1W t + dr t) := by
    have hc_m1 : Continuous m1 := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_m1 t).continuousAt
    have hc_d1W : Continuous d1W := continuous_iff_continuousAt.mpr fun t => (hd2W t).continuousAt
    exact (((continuous_aD.sub (continuous_const.mul (hc_m1.div_const 2))).add
      (continuous_const.mul hc_d1W)).add hcdr)
  exact im_hbarA_eq_bdryF hamp hM_tot (fun t => localLip_of_deriv hd_aWA hc_aWA' t) τ

private lemma continuous_thetaOutWA_data (prob : FixedWeightProblem) :
    ∃ C : ℝ, 0 < C ∧ ∃ Θ1 Θ2 : ℝ → ℝ,
      (∀ τ, HasDerivAt (thetaOutWAT prob) (Θ1 τ) τ) ∧
      (∀ τ, HasDerivAt Θ1 (Θ2 τ) τ) ∧
      Continuous Θ2 ∧
      (∀ τ : ℝ, 0 ≤ τ → |Θ1 τ| ≤ C / (1 + τ) ^ 2 ∧ |Θ2 τ| ≤ C / (1 + τ) ^ 2) := by
  -- Decompose `thetaOutWAT prob τ = thetaOutT τ + ((w - 1)/2) * (bdryF aW τ + arctan(2 vT τ)) + bdryF (aRel - 2 log lamT) τ`.
  obtain ⟨C0, hC0, Θ01, Θ02, hth01, hth02, hc02, hbd0⟩ := continuous_thetaOut_data
  -- `aW` piece:
  obtain ⟨d1W, d2W, d3W, hd1W, hd2W, hd3W, B1W, B2W, B3W, hB1W, hB2W, hB3W, hb1W, hb2W, hb3W⟩ := aW_deriv_data
  obtain ⟨CW, hCW, hFW1, hFW2, hcFW2, hbdFW⟩ := bdryF_D2_inv_sq hB1W hB2W hB3W hd1W hd2W hd3W hb1W hb2W hb3W
  -- `arctan(2 vT τ)` piece:
  let at1 : ℝ → ℝ := fun τ => 2 * vD τ / (1 + (2 * vT τ) ^ 2)
  let at2 : ℝ → ℝ := fun τ =>
    (2 * vD2 τ * (1 + (2 * vT τ) ^ 2) - 2 * vD τ * (8 * vT τ * vD τ)) / (1 + (2 * vT τ) ^ 2) ^ 2
  have hat1 : ∀ τ, HasDerivAt (fun t => Real.arctan (2 * vT t)) (at1 τ) τ := fun τ => by
    have h := (Real.hasDerivAt_arctan (2 * vT τ)).comp τ ((hasDerivAt_vT τ).const_mul 2)
    refine h.congr_deriv ?_; dsimp [at1]; ring
  have hat2 : ∀ τ, HasDerivAt at1 (at2 τ) τ := fun τ => by
    have hden : HasDerivAt (fun t => 1 + (2 * vT t) ^ 2) (8 * vT τ * vD τ) τ := by
      exact (((((hasDerivAt_vT τ).const_mul 2).pow 2).const_add 1)).congr_deriv (by ring)
    have h := ((hasDerivAt_vD τ).const_mul 2).div hden (by positivity)
    exact h.congr_deriv (by dsimp [at2])
  have hc_at2 : Continuous at2 := by
    obtain ⟨vD3, hvD3, _⟩ := vD2_hasDerivAt_decay
    have hc_vT : Continuous vT := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_vT t).continuousAt
    have hc_vD : Continuous vD := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_vD t).continuousAt
    have hc_vD2 : Continuous vD2 := continuous_iff_continuousAt.mpr fun t => (hvD3 t).continuousAt
    dsimp [at2]
    refine (((continuous_const.mul hc_vD2).mul (continuous_const.add ((continuous_const.mul hc_vT).pow 2))).sub
      ((continuous_const.mul hc_vD).mul ((continuous_const.mul hc_vT).mul hc_vD))).div
      ((continuous_const.add ((continuous_const.mul hc_vT).pow 2)).pow 2) (fun t => by positivity)
  have h1_4v2 : ∀ τ, (1 / 16 : ℝ) * (1 + |τ|) ^ 2 ≤ 1 + (2 * vT τ) ^ 2 := fun τ => by
    have h1 := bT_lower_linear τ
    have h2 : 1 + (2 * vT τ) ^ 2 = 4 * bT τ ^ 2 := by unfold bT; rw [Real.sq_sqrt (by positivity)]; ring
    rw [h2]
    calc (1 / 16 : ℝ) * (1 + |τ|) ^ 2 = 4 * ((1 / 8) * (1 + |τ|)) ^ 2 := by ring
      _ ≤ 4 * bT τ ^ 2 := by gcongr
  have hat_bd : ∀ τ : ℝ, 0 ≤ τ → |at1 τ| ≤ 32 / (1 + τ) ^ 2 ∧ |at2 τ| ≤ (32 * π + 128) / (1 + τ) ^ 2 := by
    intro τ hτ
    have hden_ge : (1 / 16 : ℝ) * (1 + τ) ^ 2 ≤ 1 + (2 * vT τ) ^ 2 := by
      simpa [abs_of_nonneg hτ] using h1_4v2 τ
    have hden_pos : 0 < 1 + (2 * vT τ) ^ 2 := by positivity
    have h1 : |at1 τ| ≤ 32 / (1 + τ) ^ 2 := by
      dsimp [at1]; rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hden_pos]
      calc 2 * |vD τ| / (1 + (2 * vT τ) ^ 2) ≤ 2 * 1 / ((1 / 16) * (1 + τ) ^ 2) :=
            div_le_div₀ (by norm_num) (by linarith [abs_vD_le τ]) (by positivity) hden_ge
        _ = 32 / (1 + τ) ^ 2 := by field_simp; ring
    have h2 : |at2 τ| ≤ (32 * π + 128) / (1 + τ) ^ 2 := by
      have hrew : at2 τ = 2 * vD2 τ / (1 + (2 * vT τ) ^ 2) -
          16 * vT τ * vD τ ^ 2 / (1 + (2 * vT τ) ^ 2) ^ 2 := by
        dsimp [at2]; field_simp [hden_pos.ne']; ring
      rw [hrew]
      have ha : |2 * vD2 τ / (1 + (2 * vT τ) ^ 2)| ≤ 32 * π / (1 + τ) ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hden_pos]
        calc 2 * |vD2 τ| / (1 + (2 * vT τ) ^ 2) ≤ (2 * π) / ((1 / 16) * (1 + τ) ^ 2) :=
              div_le_div₀ (by positivity [Real.pi_pos]) (by linarith [abs_vD2_le τ]) (by positivity) hden_ge
          _ = 32 * π / (1 + τ) ^ 2 := by field_simp; ring
      have hb : |16 * vT τ * vD τ ^ 2 / (1 + (2 * vT τ) ^ 2) ^ 2| ≤ 128 / (1 + τ) ^ 2 := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_pow,
          abs_of_pos (pow_pos hden_pos 2)]
        have hv_le : 2 * |vT τ| ≤ 1 + (2 * vT τ) ^ 2 := by
          have : 0 ≤ (1 - 2 * |vT τ|) ^ 2 := sq_nonneg _
          have hsq : |vT τ| ^ 2 = vT τ ^ 2 := sq_abs _
          nlinarith
        have hd2 : |vD τ| ^ 2 ≤ 1 := by nlinarith [abs_vD_le τ, abs_nonneg (vD τ)]
        calc 16 * |vT τ| * |vD τ| ^ 2 / (1 + (2 * vT τ) ^ 2) ^ 2
            = 8 * (2 * |vT τ| / (1 + (2 * vT τ) ^ 2)) * |vD τ| ^ 2 / (1 + (2 * vT τ) ^ 2) := by
              field_simp [hden_pos.ne']; ring
          _ ≤ (8 * 1 * 1) / ((1 / 16) * (1 + τ) ^ 2) := by
              have hnum : 8 * (2 * |vT τ| / (1 + (2 * vT τ) ^ 2)) * |vD τ| ^ 2 ≤ 8 * 1 * 1 := by
                have h1' : 2 * |vT τ| / (1 + (2 * vT τ) ^ 2) ≤ 1 := (div_le_one hden_pos).mpr hv_le
                exact mul_le_mul (mul_le_mul_of_nonneg_left h1' (by norm_num)) hd2 (sq_nonneg _) (by norm_num)
              exact div_le_div₀ (by norm_num) hnum (by positivity) hden_ge
          _ = 128 / (1 + τ) ^ 2 := by field_simp; ring
      exact (abs_sub _ _).trans ((add_le_add ha hb).trans_eq (by ring))
    exact ⟨h1, h2⟩
  -- `aRel (nullAmp prob) - 2 log lamT` piece: sum of `log(1 - e^{-4π μ xT})` terms!
  have hrel_piece : ∃ (f1 f2 : ℝ → ℝ) (Cr : ℝ), 0 < Cr ∧
      (∀ τ, HasDerivAt (bdryF (fun t => aRel (nullAmp prob) t - 2 * Real.log (lamT t))) (f1 τ) τ) ∧
      (∀ τ, HasDerivAt f1 (f2 τ) τ) ∧ Continuous f2 ∧
      (∀ τ : ℝ, 0 ≤ τ → |f1 τ| ≤ Cr / (1 + τ) ^ 2 ∧ |f2 τ| ≤ Cr / (1 + τ) ^ 2) ∧
      (∃ D1 : ℝ → ℝ, (∀ t, HasDerivAt (fun s => aRel (nullAmp prob) s - 2 * Real.log (lamT s)) (D1 t) t) ∧
        Continuous D1 ∧ ∃ B : ℝ, ∀ t, |D1 t| ≤ B) := by
    -- Build `C³` inverse-square data for `g_rel t := aRel (nullAmp prob) t - 2 * log (lamT t)`!
    have hterm : ∀ l : Fin prob.m, ∃ d1 d2 d3 : ℝ → ℝ,
        (∀ t, HasDerivAt (fun s => Real.log (1 - Real.exp (-(4 * π * prob.μ l * xT s))) -
            Real.log (1 - Real.exp (-(4 * π * prob.μ l * xiStar)))) (d1 t) t) ∧
        (∀ t, HasDerivAt d1 (d2 t) t) ∧ (∀ t, HasDerivAt d2 (d3 t) t) ∧
        ∃ B1 B2 B3 : ℝ, 0 ≤ B1 ∧ 0 ≤ B2 ∧ 0 ≤ B3 ∧
          (∀ t, |d1 t| ≤ B1) ∧ (∀ t, |d2 t| ≤ B2 / (1 + |t|) ^ 2) ∧ (∀ t, |d3 t| ≤ B3 / (1 + |t|) ^ 2) := fun l => by
      obtain ⟨d1, d2, d3, h1, h2, h3, rest⟩ := logOneSubExp_deriv_data (prob.hμ l)
      exact ⟨d1, d2, d3, fun t => (h1 t).sub_const _, h2, h3, rest⟩
    choose fl1 fl2 fl3 hfl1 hfl2 hfl3 B1l B2l B3l hB1l hB2l hB3l hb1l hb2l hb3l using hterm
    obtain ⟨dl1, dl2, dl3, hdl1, hdl2, hdl3, B1L, B2L, B3L, hB1L, hB2L, hB3L, hb1L, hb2L, hb3L⟩ :=
      logOneSubExp_deriv_data (μ := 1) one_pos
    have hfun_eq : (fun t => aRel (nullAmp prob) t - 2 * Real.log (lamT t)) =
        fun t => (∑ l : Fin prob.m, (Real.log (1 - Real.exp (-(4 * π * prob.μ l * xT t))) -
            Real.log (1 - Real.exp (-(4 * π * prob.μ l * xiStar))))) -
          2 * (Real.log (1 - Real.exp (-(4 * π * 1 * xT t))) -
            Real.log (1 - Real.exp (-(4 * π * 1 * xiStar)))) := by
      ext t; congr 1
      · unfold aRel
        rw [nullAmp_eq_prod, nullAmp_eq_prod, ← Finset.prod_div_distrib, Real.log_prod]
        · refine Finset.sum_congr rfl fun l _ => ?_
          have h1 : 0 < 1 - Real.exp (-(4 * π * prob.μ l * xT t)) :=
            sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := mul_pos Real.pi_pos (prob.hμ l); nlinarith [xT_pos t]))
          have h2 : 0 < 1 - Real.exp (-(4 * π * prob.μ l * xiStar)) :=
            sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := mul_pos Real.pi_pos (prob.hμ l); nlinarith [xiStar_pos]))
          rw [show -4 * π * prob.μ l * xT t = -(4 * π * prob.μ l * xT t) by ring,
            show -4 * π * prob.μ l * xiStar = -(4 * π * prob.μ l * xiStar) by ring]
          exact Real.log_div h1.ne' h2.ne'
        · intro l _
          have h1 : 0 < 1 - Real.exp (-4 * π * prob.μ l * xT t) :=
            sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := mul_pos Real.pi_pos (prob.hμ l); nlinarith [xT_pos t]))
          have h2 : 0 < 1 - Real.exp (-4 * π * prob.μ l * xiStar) :=
            sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := mul_pos Real.pi_pos (prob.hμ l); nlinarith [xiStar_pos]))
          exact (div_pos h1 h2).ne'
      · congr 1; unfold lamT
        have h1 : 0 < 1 - Real.exp (-(4 * π * xT t)) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, xT_pos t]))
        have h2 : 0 < 1 - Real.exp (-(4 * π * xiStar)) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, xiStar_pos]))
        rw [show 4 * π * 1 * xT t = 4 * π * xT t by ring, show 4 * π * 1 * xiStar = 4 * π * xiStar by ring]
        exact Real.log_div h1.ne' h2.ne'
    let D1 : ℝ → ℝ := fun t => (∑ l : Fin prob.m, fl1 l t) - 2 * dl1 t
    let D2 : ℝ → ℝ := fun t => (∑ l : Fin prob.m, fl2 l t) - 2 * dl2 t
    let D3 : ℝ → ℝ := fun t => (∑ l : Fin prob.m, fl3 l t) - 2 * dl3 t
    have hD1 : ∀ t, HasDerivAt (fun s => aRel (nullAmp prob) s - 2 * Real.log (lamT s)) (D1 t) t := fun t => by
      rw [hfun_eq]
      exact (HasDerivAt.fun_sum fun l _ => hfl1 l t).sub (((hdl1 t).sub_const _).const_mul 2)
    have hD2 : ∀ t, HasDerivAt D1 (D2 t) t := fun t =>
      (HasDerivAt.fun_sum fun l _ => hfl2 l t).sub ((hdl2 t).const_mul 2)
    have hD3 : ∀ t, HasDerivAt D2 (D3 t) t := fun t =>
      (HasDerivAt.fun_sum fun l _ => hfl3 l t).sub ((hdl3 t).const_mul 2)
    have hD1_bd : ∀ t, |D1 t| ≤ (∑ l : Fin prob.m, B1l l) + 2 * B1L := fun t => by
      dsimp [D1]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hb1l l t)
      · rw [abs_mul, abs_of_pos zero_lt_two]; exact mul_le_mul_of_nonneg_left (hb1L t) zero_le_two
    have hD2_bd : ∀ t, |D2 t| ≤ ((∑ l : Fin prob.m, B2l l) + 2 * B2L) / (1 + |t|) ^ 2 := fun t => by
      dsimp [D2]
      refine (abs_sub _ _).trans ?_
      have h1 : |∑ l : Fin prob.m, fl2 l t| ≤ (∑ l : Fin prob.m, B2l l) / (1 + |t|) ^ 2 := by
        rw [Finset.sum_div]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hb2l l t)
      have h2 : |2 * dl2 t| ≤ 2 * B2L / (1 + |t|) ^ 2 := by
        rw [abs_mul, abs_of_pos zero_lt_two]
        exact (mul_le_mul_of_nonneg_left (hb2L t) zero_le_two).trans_eq (by ring)
      exact (add_le_add h1 h2).trans_eq (by ring)
    have hD3_bd : ∀ t, |D3 t| ≤ ((∑ l : Fin prob.m, B3l l) + 2 * B3L) / (1 + |t|) ^ 2 := fun t => by
      dsimp [D3]
      refine (abs_sub _ _).trans ?_
      have h1 : |∑ l : Fin prob.m, fl3 l t| ≤ (∑ l : Fin prob.m, B3l l) / (1 + |t|) ^ 2 := by
        rw [Finset.sum_div]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hb3l l t)
      have h2 : |2 * dl3 t| ≤ 2 * B3L / (1 + |t|) ^ 2 := by
        rw [abs_mul, abs_of_pos zero_lt_two]
        exact (mul_le_mul_of_nonneg_left (hb3L t) zero_le_two).trans_eq (by ring)
      exact (add_le_add h1 h2).trans_eq (by ring)
    obtain ⟨Cr, hCr, hFr1, hFr2, hcFr2, hbdFr⟩ := bdryF_D2_inv_sq
      (add_nonneg (Finset.sum_nonneg fun l _ => hB1l l) (by positivity))
      (add_nonneg (Finset.sum_nonneg fun l _ => hB2l l) (by positivity))
      (add_nonneg (Finset.sum_nonneg fun l _ => hB3l l) (by positivity))
      hD1 hD2 hD3 hD1_bd hD2_bd hD3_bd
    exact ⟨bdryF D1, bdryF D2, Cr, hCr, hFr1, hFr2, hcFr2, hbdFr,
      ⟨D1, hD1, continuous_iff_continuousAt.mpr fun t => (hD2 t).continuousAt,
        (∑ l : Fin prob.m, B1l l) + 2 * B1L, hD1_bd⟩⟩
  obtain ⟨fr1, fr2, Cr, hCr, hFr1, hFr2, hcFr2, hbdFr, ⟨Dr1, hDr1, hcDr1, Br1, hBr1⟩⟩ := hrel_piece
  -- Split `bdryF (aWA prob.w (nullAmp prob)) τ = bdryF aAmp τ + ((w-1)/2) * bdryF aW τ + bdryF (aRel - 2 log lamT) τ`.
  have hbdry_split : ∀ τ, thetaOutWAT prob τ =
      thetaOutT τ + (((prob.w - 1 : ℕ) : ℝ) / 2) * (bdryF aW τ + Real.arctan (2 * vT τ)) +
        bdryF (fun t => aRel (nullAmp prob) t - 2 * Real.log (lamT t)) τ := by
    intro τ
    have hsplit_a : ∀ t, aWA prob.w (nullAmp prob) t =
        aAmp t + ((((prob.w - 1 : ℕ) : ℝ) / 2) * aW t + (aRel (nullAmp prob) t - 2 * Real.log (lamT t))) := fun t => by
      unfold aWA; ring
    have h_int_of : ∀ {f f' : ℝ → ℝ}, (∀ t, HasDerivAt f (f' t) t) → Continuous f' →
        (∃ B : ℝ, ∀ t, |f' t| ≤ B) → ∀ τ, Integrable (fun s : ℝ => (f (τ + s) - f τ) / Real.sinh (π * s)) := by
      intro f f' hd hc' ⟨B, hB⟩ τ
      have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
      refine (StripBdry.integrable_majL B).mono' ?_ (Eventually.of_forall fun s => ?_)
      · exact (((hc.comp (continuous_const.add continuous_id)).measurable.sub measurable_const).div
          (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
      · rw [Real.norm_eq_abs]; exact StripBdry.shift_integrand_le_lin hd hB τ s
    have haD_bdd : ∃ B : ℝ, ∀ t, |aD t| ≤ B := by
      refine ⟨(1 / 4) * (1 / (2 * xiStar)) + (1 / 4) * 2 + 4 * π * (1 / (1 - Estar)) +
          (5 / 2) * (π / 4) + (3 / 4) * (π / 2) + (1 / 2) * π, fun t => ?_⟩
      unfold aD
      have h1 : |(1 / 4) * (xD t / xT t)| ≤ (1 / 4) * (1 / (2 * xiStar)) := by
        rw [xD_eq_half_tanh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_div, abs_div,
          abs_of_pos (xT_pos t), show |(2 : ℝ)| = 2 by norm_num]
        have hle : |Tt t| / 2 / xT t ≤ 1 / (2 * xiStar) := by
          rw [div_div]
          exact div_le_div₀ zero_le_one (abs_Tt_le t) (by positivity [xiStar_pos]) (by linarith [xiStar_le_xT t])
        linarith
      have h2 : |(1 / 4) * (vT t * vD t / bT t / bT t)| ≤ (1 / 4) * 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), div_div, abs_div, abs_mul,
          abs_of_pos (mul_pos (bT_pos t) (bT_pos t))]
        have hb_half : (1 / 2 : ℝ) ≤ bT t := by
          unfold bT; rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg (vT t)]
        have hv_le : |vT t| ≤ bT t := by
          unfold bT; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
        have hle : |vT t| * |vD t| / (bT t * bT t) ≤ 2 := by
          rw [div_le_iff₀ (mul_pos (bT_pos t) (bT_pos t))]
          have : |vT t| * |vD t| ≤ bT t * 1 := mul_le_mul hv_le (abs_vD_le t) (abs_nonneg _) (bT_pos t).le
          nlinarith [bT_pos t]
        linarith
      have h3 : |2 * (lD t / lamT t)| ≤ 4 * π * (1 / (1 - Estar)) := by
        have heq : 2 * (lD t / lamT t) = m1 t := by
          unfold lD lamT m1 Wt Et
          rw [xD_eq_half_tanh]
          have h1e : 1 - Real.exp (-(4 * π * xiStar)) ≠ 0 :=
            (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, xiStar_pos]))).ne'
          have h2e : 1 - Real.exp (-(4 * π * xT t)) ≠ 0 :=
            (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, xT_pos t]))).ne'
          field_simp [h1e, h2e]
        rw [heq]; unfold m1
        rw [abs_mul, abs_mul, abs_of_pos (by positivity [Real.pi_pos]), abs_of_pos (Wt_pos t)]
        have h1' := mul_le_mul_of_nonneg_left (abs_Tt_le t) (by positivity [Real.pi_pos] : 0 ≤ 4 * π)
        exact (mul_le_mul h1' (Wt_le_W0 t) (Wt_pos t).le (by positivity [Real.pi_pos])).trans_eq (by ring)
      have hth : ∀ x : ℝ, |Real.sinh x / Real.cosh x| ≤ 1 := fun x => by
        rw [← Real.tanh_eq_sinh_div_cosh]; exact (Real.abs_tanh_lt_one x).le
      have h4 : |(5 / 2) * (Real.sinh (π * t / 4) * (π / 4) / Real.cosh (π * t / 4))| ≤ (5 / 2) * (π / 4) := by
        rw [show (5 / 2) * (Real.sinh (π * t / 4) * (π / 4) / Real.cosh (π * t / 4)) =
          ((5 / 2) * (π / 4)) * (Real.sinh (π * t / 4) / Real.cosh (π * t / 4)) by ring,
          abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
        exact (mul_le_mul_of_nonneg_left (hth _) (by positivity [Real.pi_pos])).trans_eq (mul_one _)
      have h5 : |(3 / 4) * (Real.sinh (π * t / 2) * (π / 2) / Real.cosh (π * t / 2))| ≤ (3 / 4) * (π / 2) := by
        rw [show (3 / 4) * (Real.sinh (π * t / 2) * (π / 2) / Real.cosh (π * t / 2)) =
          ((3 / 4) * (π / 2)) * (Real.sinh (π * t / 2) / Real.cosh (π * t / 2)) by ring,
          abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
        exact (mul_le_mul_of_nonneg_left (hth _) (by positivity [Real.pi_pos])).trans_eq (mul_one _)
      have h6 : |(1 / 2) * (Real.sinh (π * t) * π / Real.cosh (π * t))| ≤ (1 / 2) * π := by
        rw [show (1 / 2) * (Real.sinh (π * t) * π / Real.cosh (π * t)) =
          ((1 / 2) * π) * (Real.sinh (π * t) / Real.cosh (π * t)) by ring,
          abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
        exact (mul_le_mul_of_nonneg_left (hth _) (by positivity [Real.pi_pos])).trans_eq (mul_one _)
      have htri : ∀ a b c d e f : ℝ, |a + b + c + d + e - f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := fun a b c d e f => by
        calc |a + b + c + d + e - f| ≤ |a + b + c + d + e| + |f| := abs_sub _ _
          _ ≤ |a + b + c + d| + |e| + |f| := by gcongr; exact abs_add_le _ _
          _ ≤ |a + b + c| + |d| + |e| + |f| := by gcongr; exact abs_add_le _ _
          _ ≤ |a + b| + |c| + |d| + |e| + |f| := by gcongr; exact abs_add_le _ _
          _ ≤ |a| + |b| + |c| + |d| + |e| + |f| := by gcongr; exact abs_add_le _ _
      exact (htri _ _ _ _ _ _).trans (by linarith)
    have hint_amp : Integrable (fun s : ℝ => (aAmp (τ + s) - aAmp τ) / Real.sinh (π * s)) :=
      h_int_of hasDerivAt_aAmp continuous_aD haD_bdd τ
    have hint_W : Integrable (fun s : ℝ => (aW (τ + s) - aW τ) / Real.sinh (π * s)) :=
      h_int_of hd1W (continuous_iff_continuousAt.mpr fun t => (hd2W t).continuousAt) ⟨B1W, hb1W⟩ τ
    have hint_rel : Integrable (fun s : ℝ => ((aRel (nullAmp prob) (τ + s) - 2 * Real.log (lamT (τ + s))) -
        (aRel (nullAmp prob) τ - 2 * Real.log (lamT τ))) / Real.sinh (π * s)) :=
      h_int_of hDr1 hcDr1 ⟨Br1, hBr1⟩ τ
    have hbdry_eq : bdryF (aWA prob.w (nullAmp prob)) τ =
        bdryF aAmp τ + (((prob.w - 1 : ℕ) : ℝ) / 2) * bdryF aW τ +
          bdryF (fun t => aRel (nullAmp prob) t - 2 * Real.log (lamT t)) τ := by
      rw [bdryF_eq_shift, bdryF_eq_shift, bdryF_eq_shift, bdryF_eq_shift]
      have hcongr : (fun s : ℝ => (aWA prob.w (nullAmp prob) (τ + s) - aWA prob.w (nullAmp prob) τ) / Real.sinh (π * s)) =
          fun s : ℝ => (aAmp (τ + s) - aAmp τ) / Real.sinh (π * s) +
            ((((prob.w - 1 : ℕ) : ℝ) / 2) * ((aW (τ + s) - aW τ) / Real.sinh (π * s)) +
              ((aRel (nullAmp prob) (τ + s) - 2 * Real.log (lamT (τ + s))) -
                (aRel (nullAmp prob) τ - 2 * Real.log (lamT τ))) / Real.sinh (π * s)) := by
        ext s; rw [hsplit_a, hsplit_a]; ring
      have hint_Wr : Integrable (fun s : ℝ =>
          (((prob.w - 1 : ℕ) : ℝ) / 2) * ((aW (τ + s) - aW τ) / Real.sinh (π * s)) +
            ((aRel (nullAmp prob) (τ + s) - 2 * Real.log (lamT (τ + s))) -
              (aRel (nullAmp prob) τ - 2 * Real.log (lamT τ))) / Real.sinh (π * s)) :=
        (hint_W.const_mul _).add hint_rel
      rw [hcongr, integral_add hint_amp hint_Wr,
        integral_add (hint_W.const_mul _) hint_rel, integral_const_mul]
      ring
    unfold thetaOutWAT thetaOutT
    rw [im_hbarA_aWA prob τ, hbdry_eq, show ((τ : ℂ) * Complex.I) = Complex.I * (τ : ℂ) from mul_comm _ _,
      im_hbarA_aAmp τ]
    ring
  -- Combine derivatives and inverse-square bounds!
  let w_half : ℝ := ((prob.w - 1 : ℕ) : ℝ) / 2
  let Θ1 : ℝ → ℝ := fun τ => Θ01 τ + w_half * (bdryF d1W τ + at1 τ) + fr1 τ
  let Θ2 : ℝ → ℝ := fun τ => Θ02 τ + w_half * (bdryF d2W τ + at2 τ) + fr2 τ
  have hfun_eq : thetaOutWAT prob = fun τ =>
      thetaOutT τ + w_half * (bdryF aW τ + Real.arctan (2 * vT τ)) +
        bdryF (fun t => aRel (nullAmp prob) t - 2 * Real.log (lamT t)) τ := funext hbdry_split
  let Kexp0 : ℝ := 2 + 4 / (π / 2) ^ 2
  let Ctot : ℝ := C0 * Kexp0 + w_half * (CW + (32 * π + 128)) + Cr
  refine ⟨Ctot, by positivity [Real.pi_pos], Θ1, Θ2,
    fun τ => by rw [hfun_eq]; exact ((hth01 τ).add (((hFW1 τ).add (hat1 τ)).const_mul w_half)).add (hFr1 τ),
    fun τ => ((hth02 τ).add (((hFW2 τ).add (hat2 τ)).const_mul w_half)).add (hFr2 τ),
    (hc02.add ((hcFW2.add hc_at2).const_mul w_half)).add hcFr2,
    fun τ hτ => ?_⟩
  have hexp0 : Real.exp (-((π / 2) * τ)) ≤ Kexp0 / (1 + τ) ^ 2 := by
    simpa [abs_of_nonneg hτ] using exp_neg_le_inv_sq (by positivity [Real.pi_pos] : 0 < π / 2) τ
  have h0 := hbd0 τ hτ
  have hW := hbdFW τ hτ
  have hat := hat_bd τ hτ
  have hr := hbdFr τ hτ
  have hw_nn : 0 ≤ w_half := by positivity
  refine ⟨?_, ?_⟩
  · dsimp [Θ1]
    have htri : |Θ01 τ + w_half * (bdryF d1W τ + at1 τ) + fr1 τ| ≤
        |Θ01 τ| + w_half * (|bdryF d1W τ| + |at1 τ|) + |fr1 τ| := by
      have ha := abs_add_le (Θ01 τ + w_half * (bdryF d1W τ + at1 τ)) (fr1 τ)
      have hb := abs_add_le (Θ01 τ) (w_half * (bdryF d1W τ + at1 τ))
      rw [abs_mul, abs_of_nonneg hw_nn] at hb
      have hc := abs_add_le (bdryF d1W τ) (at1 τ)
      nlinarith
    have h0' : |Θ01 τ| ≤ C0 * Kexp0 / (1 + τ) ^ 2 :=
      h0.1.trans ((mul_le_mul_of_nonneg_left hexp0 hC0.le).trans_eq (by ring))
    have h1' : |at1 τ| ≤ (32 * π + 128) / (1 + τ) ^ 2 :=
      hat.1.trans (div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity))
    calc _ ≤ C0 * Kexp0 / (1 + τ) ^ 2 + w_half * (CW / (1 + τ) ^ 2 + (32 * π + 128) / (1 + τ) ^ 2) +
            Cr / (1 + τ) ^ 2 := by
          have := add_le_add hW.1 h1'
          have := mul_le_mul_of_nonneg_left this hw_nn
          linarith
      _ = Ctot / (1 + τ) ^ 2 := by dsimp [Ctot]; ring
  · dsimp [Θ2]
    have htri : |Θ02 τ + w_half * (bdryF d2W τ + at2 τ) + fr2 τ| ≤
        |Θ02 τ| + w_half * (|bdryF d2W τ| + |at2 τ|) + |fr2 τ| := by
      have ha := abs_add_le (Θ02 τ + w_half * (bdryF d2W τ + at2 τ)) (fr2 τ)
      have hb := abs_add_le (Θ02 τ) (w_half * (bdryF d2W τ + at2 τ))
      rw [abs_mul, abs_of_nonneg hw_nn] at hb
      have hc := abs_add_le (bdryF d2W τ) (at2 τ)
      nlinarith
    have h0' : |Θ02 τ| ≤ C0 * Kexp0 / (1 + τ) ^ 2 :=
      h0.2.trans ((mul_le_mul_of_nonneg_left hexp0 hC0.le).trans_eq (by ring))
    calc _ ≤ C0 * Kexp0 / (1 + τ) ^ 2 + w_half * (CW / (1 + τ) ^ 2 + (32 * π + 128) / (1 + τ) ^ 2) +
            Cr / (1 + τ) ^ 2 := by
          have := add_le_add hW.2 hat.2
          have := mul_le_mul_of_nonneg_left this hw_nn
          linarith
      _ = Ctot / (1 + τ) ^ 2 := by dsimp [Ctot]; ring

/-! ### 4. `D2` and `OscAmpBound` for `exp(i arg GoutWA)` and `nullAmp prob (edgeF v)` -/

private lemma tauOfV_ge_self {v : ℝ} (hv : 0 ≤ v) : v ≤ tauOfV v := by
  -- `vT (tauOfV v) = v`, and `vT t ≤ t` for `t ≥ 0` since `vT 0 = 0` and `vT' = vD ≤ 1`!
  have h1 : vT (tauOfV v) = v := by
    have hsh : Real.sinh (π * vT (tauOfV v)) = Real.sinh (π * v) := by
      unfold vT tauOfV
      rw [mul_div_cancel₀ _ Real.pi_pos.ne', Real.sinh_arsinh,
        show π * (2 / π * Real.arsinh (Real.sinh (π * v) / √2)) / 2 = Real.arsinh (Real.sinh (π * v) / √2) by
          field_simp [Real.pi_pos.ne'],
        Real.sinh_arsinh, mul_div_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
    exact mul_left_cancel₀ Real.pi_pos.ne' (Real.sinh_injective hsh)
  have hvT_le : ∀ t : ℝ, 0 ≤ t → vT t ≤ t := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [FiveTerm.vT_zero]
    · have hc : Continuous vT := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_vT s).continuousAt
      obtain ⟨c, _, hce⟩ := exists_hasDerivAt_eq_slope vT vD ht_pos hc.continuousOn (fun s _ => hasDerivAt_vT s)
      rw [FiveTerm.vT_zero, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hce
      nlinarith [vD_le c]
  have htau_nn : 0 ≤ tauOfV v := tauOfV_nonneg hv
  linarith [hvT_le (tauOfV v) htau_nn]

private lemma expThetaOutWA_D2_and_osc (prob : FixedWeightProblem) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    (∃ K_th : ℝ, 0 < K_th ∧ ∃ E1 E2 : ℝ → ℂ,
      D2 (Ioi (0 : ℝ))
        (fun v => Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
          (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ))) E1 E2 K_th) ∧
    (∃ E1 E2 : ℝ → ℂ,
      Nonempty (OscAmpBound v₀
        (fun v => Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
          (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ))) E1 E2)) := by
  obtain ⟨C, hC_pos, Θ1, Θ2, hd1, hd2, hc_Θ2, hb⟩ := continuous_thetaOutWA_data prob
  obtain ⟨hd_tau, hd_τ1, hc_τ2, hτ_bd⟩ := tauOfV_derivs
  let τ1 : ℝ → ℝ := fun v => 2 * Real.cosh (π * v) / √(1 + Real.cosh (π * v) ^ 2)
  let τ2 : ℝ → ℝ := fun v => 2 * π * Real.sinh (π * v) / (1 + Real.cosh (π * v) ^ 2) ^ (3 / 2 : ℝ)
  let θ1 : ℝ → ℝ := fun v => Θ1 (tauOfV v) * τ1 v
  let θ2 : ℝ → ℝ := fun v => Θ2 (tauOfV v) * τ1 v ^ 2 + Θ1 (tauOfV v) * τ2 v
  let E : ℝ → ℂ := fun v => Complex.exp (Complex.I * (thetaOutWAT prob (tauOfV v) : ℂ))
  let E1 : ℝ → ℂ := fun v => Complex.I * (θ1 v : ℂ) * E v
  let E2 : ℝ → ℂ := fun v => (Complex.I * (θ2 v : ℂ) - ((θ1 v ^ 2 : ℝ) : ℂ)) * E v
  have hd_th : ∀ v, HasDerivAt (fun t => thetaOutWAT prob (tauOfV t)) (θ1 v) v := fun v =>
    (hd1 (tauOfV v)).comp v (hd_tau v)
  have hd_th1 : ∀ v, HasDerivAt θ1 (θ2 v) v := fun v =>
    (((hd2 (tauOfV v)).comp v (hd_tau v)).mul (hd_τ1 v)).congr_deriv (by dsimp [θ2]; ring)
  have hc_tau : Continuous tauOfV := continuous_iff_continuousAt.mpr fun v => (hd_tau v).continuousAt
  have hc_τ1 : Continuous τ1 := continuous_iff_continuousAt.mpr fun v => (hd_τ1 v).continuousAt
  have hc_Θ1 : Continuous Θ1 := continuous_iff_continuousAt.mpr fun τ => (hd2 τ).continuousAt
  have hc_thT : Continuous (thetaOutWAT prob) := continuous_iff_continuousAt.mpr fun τ => (hd1 τ).continuousAt
  have hc_E : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (hc_thT.comp hc_tau)))
  have hc_θ1 : Continuous θ1 := (hc_Θ1.comp hc_tau).mul hc_τ1
  have hc_θ2 : Continuous θ2 := ((hc_Θ2.comp hc_tau).mul (hc_τ1.pow 2)).add ((hc_Θ1.comp hc_tau).mul hc_τ2)
  have hc_E2 : Continuous E2 := ((continuous_const.mul (Complex.continuous_ofReal.comp hc_θ2)).sub
    (Complex.continuous_ofReal.comp (hc_θ1.pow 2))).mul hc_E
  have hEn : ∀ v, ‖E v‖ = 1 := fun v => by dsimp [E]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hd_E1 : ∀ v, HasDerivAt E (E1 v) v := fun v =>
    (((hd_th v).ofReal_comp.const_mul Complex.I).cexp).congr_deriv (by dsimp [E1, E]; ring)
  have hd_E2 : ∀ v, HasDerivAt E1 (E2 v) v := fun v => by
    have h1 := ((hd_th1 v).ofReal_comp.const_mul Complex.I).mul (hd_E1 v)
    refine h1.congr_deriv ?_
    dsimp [E2, E1, E]; push_cast
    linear_combination ((θ1 v : ℂ) ^ 2 * Complex.exp (Complex.I * (thetaOutWAT prob (tauOfV v) : ℂ))) * Complex.I_sq
  have hinv_le : ∀ v : ℝ, 0 ≤ v → 1 / (1 + tauOfV v) ^ 2 ≤ 1 / (1 + v) ^ 2 := fun v hv =>
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith [tauOfV_ge_self hv]) 2)
  have hθ1_inv : ∀ v : ℝ, 0 ≤ v → |θ1 v| ≤ (2 * C) / (1 + v) ^ 2 := fun v hv => by
    have hbd := (hb (tauOfV v) (tauOfV_nonneg hv)).1
    have hτ := (hτ_bd v hv).1
    dsimp [θ1]; rw [abs_mul]
    calc |Θ1 (tauOfV v)| * |τ1 v| ≤ (C / (1 + tauOfV v) ^ 2) * 2 :=
          mul_le_mul hbd hτ (abs_nonneg _) (by positivity)
      _ = (2 * C) * (1 / (1 + tauOfV v) ^ 2) := by ring
      _ ≤ (2 * C) * (1 / (1 + v) ^ 2) := mul_le_mul_of_nonneg_left (hinv_le v hv) (by positivity)
      _ = (2 * C) / (1 + v) ^ 2 := by ring
  have hθ2_inv : ∀ v : ℝ, 0 ≤ v → |θ2 v| ≤ ((4 + 2 * π) * C) / (1 + v) ^ 2 := fun v hv => by
    have hbd := hb (tauOfV v) (tauOfV_nonneg hv)
    have hτ := hτ_bd v hv
    dsimp [θ2]
    have ht1 : |Θ2 (tauOfV v) * τ1 v ^ 2| ≤ (4 * C) / (1 + v) ^ 2 := by
      rw [abs_mul, abs_pow]
      have hsq : |τ1 v| ^ 2 ≤ 4 := by
        calc |τ1 v| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hτ.1 2
          _ = 4 := by norm_num
      calc |Θ2 (tauOfV v)| * |τ1 v| ^ 2 ≤ (C / (1 + tauOfV v) ^ 2) * 4 :=
            mul_le_mul hbd.2 hsq (sq_nonneg _) (by positivity)
        _ = (4 * C) * (1 / (1 + tauOfV v) ^ 2) := by ring
        _ ≤ (4 * C) * (1 / (1 + v) ^ 2) := mul_le_mul_of_nonneg_left (hinv_le v hv) (by positivity)
        _ = (4 * C) / (1 + v) ^ 2 := by ring
    have ht2 : |Θ1 (tauOfV v) * τ2 v| ≤ (2 * π * C) / (1 + v) ^ 2 := by
      rw [abs_mul]
      calc |Θ1 (tauOfV v)| * |τ2 v| ≤ (C / (1 + tauOfV v) ^ 2) * (2 * π) :=
            mul_le_mul hbd.1 hτ.2 (abs_nonneg _) (by positivity)
        _ = (2 * π * C) * (1 / (1 + tauOfV v) ^ 2) := by ring
        _ ≤ (2 * π * C) * (1 / (1 + v) ^ 2) := mul_le_mul_of_nonneg_left (hinv_le v hv) (by positivity [Real.pi_pos])
        _ = (2 * π * C) / (1 + v) ^ 2 := by ring
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hE1_inv : ∀ v : ℝ, 0 ≤ v → ‖E1 v‖ ≤ (2 * C) / (1 + v) ^ 2 := fun v hv => by
    dsimp [E1]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hEn, mul_one]
    exact hθ1_inv v hv
  let K2 : ℝ := (4 + 2 * π) * C + (2 * C) ^ 2
  have hE2_inv : ∀ v : ℝ, 0 ≤ v → ‖E2 v‖ ≤ K2 / (1 + v) ^ 2 := fun v hv => by
    dsimp [E2]; rw [norm_mul, hEn, mul_one]
    have hsub := norm_sub_le (Complex.I * (θ2 v : ℂ)) ((θ1 v ^ 2 : ℝ) : ℂ)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hsub
    have h1v : 1 ≤ (1 + v) ^ 2 := by nlinarith
    have hsq : |θ1 v| ^ 2 ≤ (2 * C) ^ 2 / (1 + v) ^ 2 := by
      calc |θ1 v| ^ 2 ≤ ((2 * C) / (1 + v) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hθ1_inv v hv) 2
        _ = ((2 * C) ^ 2 / (1 + v) ^ 2) / (1 + v) ^ 2 := by ring
        _ ≤ (2 * C) ^ 2 / (1 + v) ^ 2 := div_le_self (by positivity) h1v
    exact hsub.trans ((add_le_add (hθ2_inv v hv) hsq).trans_eq (by dsimp [K2]; ring))
  have hcongr : ∀ v ∈ Ioi (0 : ℝ),
      Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
        (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ)) = E v := fun v hv => by
    have hv_pos : 0 < v := mem_Ioi.mp hv
    have htau_pos : 0 < tauOfV v := lt_of_lt_of_le hv_pos (tauOfV_ge_self hv_pos.le)
    rw [← tanh_tauOfV_eq_lowerY_edgeF hv_pos.le]
    exact exp_I_arg_goutWA_eq_thetaOutWAT prob htau_pos
  -- Integrability of `1 / (1 + v)^2` on `Ioi v₀`:
  have hinv_int : IntegrableOn (fun v : ℝ => 1 / (1 + v) ^ 2) (Ioi v₀) := by
    have hbase : IntegrableOn (fun v : ℝ => v ^ (-2 : ℝ)) (Ioi v₀) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hv₀
    refine hbase.mono' ?_ ?_
    · exact (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
        fun v hv => by
          simp only [Pi.pow_apply, Pi.add_apply, id_eq]
          exact pow_ne_zero 2 (by linarith [hv₀, mem_Ioi.mp hv])).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv_pos : 0 < v := hv₀.trans hv
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (1 + v) ^ 2),
        Real.rpow_neg hv_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hv_pos) (pow_le_pow_left₀ hv_pos.le (by linarith) 2)
  let K_th : ℝ := max 1 (max (2 * C) K2)
  refine ⟨⟨K_th, by positivity, E1, E2, {
    d1 := fun v hv => (hd_E1 v).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hv) hcongr)
    d2 := fun v _ => hd_E2 v
    c2 := hc_E2.continuousOn
    K0 := by positivity
    b0 := fun v hv => by rw [hcongr v hv, hEn]; exact le_max_left _ _
    b1 := fun v hv => (hE1_inv v (mem_Ioi.mp hv).le).trans <|
      (div_le_self (by positivity) (by nlinarith [(mem_Ioi.mp hv).le])).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    b2 := fun v hv => (hE2_inv v (mem_Ioi.mp hv).le).trans <|
      (div_le_self (by positivity [Real.pi_pos]) (by nlinarith [(mem_Ioi.mp hv).le])).trans
        ((le_max_right _ _).trans (le_max_right _ _)) }⟩,
    ⟨E1, E2, ⟨{
      hd1 := fun v hv => (hd_E1 v).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds (hv₀.trans_le hv)) hcongr)
      hd2 := fun v _ => hd_E2 v
      K0 := 1
      K1 := 2 * C
      K2 := K2
      L1 := (2 * C) * ∫ v in Ioi v₀, 1 / (1 + v) ^ 2
      L2 := K2 * ∫ v in Ioi v₀, 1 / (1 + v) ^ 2
      hK0 := zero_le_one
      hK1 := by positivity
      hK2 := by positivity [Real.pi_pos]
      hL1 := mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun v _ => by positivity)
      hL2 := mul_nonneg (by positivity [Real.pi_pos]) (setIntegral_nonneg measurableSet_Ioi fun v _ => by positivity)
      b0 := fun v hv => by rw [hcongr v (hv₀.trans_le hv), hEn]
      b1 := fun v hv => (hE1_inv v (hv₀.le.trans hv)).trans (div_le_self (by positivity) (by nlinarith [hv₀.le.trans hv]))
      b2 := fun v hv => (hE2_inv v (hv₀.le.trans hv)).trans (div_le_self (by positivity [Real.pi_pos]) (by nlinarith [hv₀.le.trans hv]))
      i1 := (hinv_int.const_mul (2 * C)).mono'
        (((continuous_const.mul (Complex.continuous_ofReal.comp hc_θ1)).mul hc_E).continuousOn.aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv =>
          (hE1_inv v (hv₀.trans hv).le).trans_eq (by ring))
      int1 := by
        have hi1 : IntegrableOn E1 (Ioi v₀) := (hinv_int.const_mul (2 * C)).mono'
          (((continuous_const.mul (Complex.continuous_ofReal.comp hc_θ1)).mul hc_E).continuousOn.aestronglyMeasurable measurableSet_Ioi)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => (hE1_inv v (hv₀.trans hv).le).trans_eq (by ring))
        calc ∫ v in Ioi v₀, ‖E1 v‖ ≤ ∫ v in Ioi v₀, (2 * C) * (1 / (1 + v) ^ 2) :=
              setIntegral_mono_on hi1.norm (hinv_int.const_mul _) measurableSet_Ioi fun v hv =>
                (hE1_inv v (hv₀.trans hv).le).trans_eq (by ring)
          _ = (2 * C) * ∫ v in Ioi v₀, 1 / (1 + v) ^ 2 := integral_const_mul _ _
      i2 := (hinv_int.const_mul K2).mono' (hc_E2.continuousOn.aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv =>
          (hE2_inv v (hv₀.trans hv).le).trans_eq (by ring))
      int2 := by
        have hi2 : IntegrableOn E2 (Ioi v₀) := (hinv_int.const_mul K2).mono'
          (hc_E2.continuousOn.aestronglyMeasurable measurableSet_Ioi)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => (hE2_inv v (hv₀.trans hv).le).trans_eq (by ring))
        calc ∫ v in Ioi v₀, ‖E2 v‖ ≤ ∫ v in Ioi v₀, K2 * (1 / (1 + v) ^ 2) :=
              setIntegral_mono_on hi2.norm (hinv_int.const_mul _) measurableSet_Ioi fun v hv =>
                (hE2_inv v (hv₀.trans hv).le).trans_eq (by ring)
          _ = K2 * ∫ v in Ioi v₀, 1 / (1 + v) ^ 2 := integral_const_mul _ _ }⟩⟩⟩

private lemma oneSubExpMu_D2_and_osc {μ v₀ : ℝ} (hμ : 0 < μ) (hv₀ : 0 < v₀) :
    (∃ K : ℝ, 0 < K ∧ ∃ G1 G2 : ℝ → ℂ,
      D2 (Ici (0 : ℝ)) (fun v => ((1 - Real.exp (-4 * π * μ * edgeF v) : ℝ) : ℂ)) G1 G2 K) ∧
    (∃ G1 G2 : ℝ → ℂ,
      Nonempty (OscAmpBound v₀ (fun v => ((1 - Real.exp (-4 * π * μ * edgeF v) : ℝ) : ℂ)) G1 G2)) := by
  let E : ℝ → ℝ := fun v => Real.exp (-4 * π * μ * edgeF v)
  let f : ℝ → ℝ := fun v => 1 - E v
  let f1 : ℝ → ℝ := fun v => 4 * π * μ * edgeF' v * E v
  let f2 : ℝ → ℝ := fun v => 4 * π * μ * (edgeF'' v - 4 * π * μ * edgeF' v ^ 2) * E v
  have hE_d : ∀ v, HasDerivAt E (-4 * π * μ * edgeF' v * E v) v := fun v => by
    have h1 := ((hasDerivAt_edgeF v).const_mul (-4 * π * μ)).exp
    exact h1.congr_deriv (by dsimp [E]; ring)
  have hf1 : ∀ v, HasDerivAt f (f1 v) v := fun v =>
    ((hasDerivAt_const v (1 : ℝ)).sub (hE_d v)).congr_deriv (by dsimp [f1]; ring)
  have hf2 : ∀ v, HasDerivAt f1 (f2 v) v := fun v => by
    have h1 := (((hasDerivAt_edgeF' v).const_mul (4 * π * μ)).mul (hE_d v))
    exact h1.congr_deriv (by dsimp [f2]; ring)
  have hc_f2 : Continuous f2 := by
    have hcF : Continuous edgeF := continuous_iff_continuousAt.mpr fun v => (hasDerivAt_edgeF v).continuousAt
    have hcF' : Continuous edgeF' := continuous_iff_continuousAt.mpr fun v => (hasDerivAt_edgeF' v).continuousAt
    have hcF'' : Continuous edgeF'' := continuous_iff_continuousAt.mpr fun v => (hasDerivAt_edgeF'' v).continuousAt
    dsimp [f2, E]; fun_prop
  have hpi := Real.pi_pos
  have hE_exp : ∀ v : ℝ, 0 ≤ v → E v ≤ Real.exp (-(4 * π * μ * v)) := fun v hv =>
    Real.exp_le_exp.mpr (by have := (v_lt_edgeF v).le; have := mul_pos hpi hμ; nlinarith)
  have hE_le1 : ∀ v : ℝ, 0 ≤ v → E v ≤ 1 := fun v hv =>
    (hE_exp v hv).trans (Real.exp_le_one_iff.mpr (by have := mul_pos hpi hμ; nlinarith))
  have hf_bd : ∀ v : ℝ, 0 ≤ v → |f v| ≤ 1 := fun v hv => by
    dsimp [f]; rw [abs_le]; exact ⟨by linarith [hE_le1 v hv], by linarith [Real.exp_pos (-4 * π * μ * edgeF v)]⟩
  have hf1_bd : ∀ v : ℝ, 0 ≤ v → |f1 v| ≤ (4 * π * μ) * Real.exp (-(4 * π * μ * v)) := fun v hv => by
    dsimp [f1]; rw [abs_mul, abs_mul, abs_of_pos (by positivity),
      abs_of_nonneg (edgeF'_nonneg hv), abs_of_pos (Real.exp_pos _)]
    have h1 : 4 * π * μ * edgeF' v ≤ 4 * π * μ * 1 :=
      mul_le_mul_of_nonneg_left (edgeF'_le_one v) (by positivity)
    exact (mul_le_mul h1 (hE_exp v hv) (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  let C2 : ℝ := 4 * π * μ * (8 * π + 4 * π * μ)
  have hf2_bd : ∀ v : ℝ, 0 ≤ v → |f2 v| ≤ C2 * Real.exp (-(4 * π * μ * v)) := fun v hv => by
    dsimp [f2]; rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
    have hF'' : |edgeF'' v| ≤ 8 * π := by
      have h := edgeF''_bound hv
      rw [abs_of_pos h.1]
      exact h.2.trans (by
        have : Real.exp (-(2 * π * v)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith)
    have hF'2 : edgeF' v ^ 2 ≤ 1 := by nlinarith [edgeF'_nonneg hv, edgeF'_le_one v]
    have hmid : |edgeF'' v - 4 * π * μ * edgeF' v ^ 2| ≤ 8 * π + 4 * π * μ := by
      refine (abs_sub _ _).trans (add_le_add hF'' ?_)
      rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg (sq_nonneg _)]
      have := mul_pos hpi hμ; nlinarith
    have h1 : 4 * π * μ * |edgeF'' v - 4 * π * μ * edgeF' v ^ 2| ≤ C2 :=
      mul_le_mul_of_nonneg_left hmid (by positivity)
    exact mul_le_mul h1 (hE_exp v hv) (Real.exp_pos _).le (by positivity)
  let K : ℝ := max 1 (max (4 * π * μ) C2)
  refine ⟨⟨K, by positivity, fun v => (f1 v : ℂ), fun v => (f2 v : ℂ), {
    d1 := fun v _ => (hf1 v).ofReal_comp
    d2 := fun v _ => (hf2 v).ofReal_comp
    c2 := Complex.continuous_ofReal.comp_continuousOn hc_f2.continuousOn
    K0 := by positivity
    b0 := fun v hv => by rw [Complex.norm_real, Real.norm_eq_abs]; exact (hf_bd v hv).trans (le_max_left _ _)
    b1 := fun v hv => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hle1 : Real.exp (-(4 * π * μ * v)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := mul_pos hpi hμ; have := mem_Ici.mp hv; nlinarith)
      exact (hf1_bd v hv).trans ((mul_le_of_le_one_right (by positivity) hle1).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    b2 := fun v hv => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hle1 : Real.exp (-(4 * π * μ * v)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := mul_pos hpi hμ; have := mem_Ici.mp hv; nlinarith)
      exact (hf2_bd v hv).trans ((mul_le_of_le_one_right (by positivity) hle1).trans
        ((le_max_right _ _).trans (le_max_right _ _))) }⟩,
    ⟨fun v => (f1 v : ℂ), fun v => (f2 v : ℂ), ⟨OscAmpBound.ofExpDecay hv₀.le
      (fun v _ => (hf1 v).ofReal_comp) (fun v _ => (hf2 v).ofReal_comp)
      ((Complex.continuous_ofReal.comp hc_f2).continuousOn.aestronglyMeasurable measurableSet_Ici |>.mono_set Ioi_subset_Ici_self)
      1 (4 * π * μ) C2 (4 * π * μ) zero_le_one (by positivity) (by positivity) (by positivity)
      (fun v hv => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hf_bd v (hv₀.le.trans hv))
      (fun v hv => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hf1_bd v (hv₀.le.trans hv))
      (fun v hv => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hf2_bd v (hv₀.le.trans hv))⟩⟩⟩

private lemma nullAmp_D2_and_osc (prob : FixedWeightProblem) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    (∃ K : ℝ, 0 < K ∧ ∃ G1 G2 : ℝ → ℂ,
      D2 (Ici (0 : ℝ)) (fun v => (nullAmp prob (edgeF v) : ℂ)) G1 G2 K) ∧
    (∃ G1 G2 : ℝ → ℂ,
      Nonempty (OscAmpBound v₀ (fun v => (nullAmp prob (edgeF v) : ℂ)) G1 G2)) := by
  have hrew : (fun v => (nullAmp prob (edgeF v) : ℂ)) =
      fun v => ∏ l : Fin prob.m, ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ) := by
    ext v; rw [nullAmp_eq_prod, Complex.ofReal_prod]
  rw [hrew]
  have hfac : ∀ l : Fin prob.m,
      (∃ K : ℝ, 0 < K ∧ ∃ G1 G2 : ℝ → ℂ,
        D2 (Ici (0 : ℝ)) (fun v => ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ)) G1 G2 K) ∧
      (∃ G1 G2 : ℝ → ℂ,
        Nonempty (OscAmpBound v₀ (fun v => ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ)) G1 G2)) :=
    fun l => oneSubExpMu_D2_and_osc (prob.hμ l) hv₀
  have hD2 : ∀ (s : Finset (Fin prob.m)), ∃ K : ℝ, 0 < K ∧ ∃ G1 G2 : ℝ → ℂ,
      D2 (Ici (0 : ℝ)) (fun v => ∏ l ∈ s, ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ)) G1 G2 K := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨1, one_pos, fun _ => 0, fun _ => 0, {
        d1 := fun v _ => by simpa using hasDerivAt_const v (1 : ℂ)
        d2 := fun v _ => hasDerivAt_const v (0 : ℂ)
        c2 := continuousOn_const
        K0 := zero_le_one
        b0 := fun _ _ => by simp
        b1 := fun _ _ => by simp
        b2 := fun _ _ => by simp }⟩
    | @insert a s ha ih =>
      obtain ⟨Ka, hKa, Ga1, Ga2, hDa⟩ := (hfac a).1
      obtain ⟨Ks, hKs, Gs1, Gs2, hDs⟩ := ih
      have hmul := D2_mulC hDa hDs
      have heq : (fun v => ((1 - Real.exp (-4 * π * prob.μ a * edgeF v) : ℝ) : ℂ) *
          ∏ l ∈ s, ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ)) =
          (fun v => ∏ l ∈ insert a s, ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ)) := by
        ext v; exact (Finset.prod_insert (f := fun l => ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ)) ha).symm
      rw [heq] at hmul
      exact ⟨4 * Ka * Ks, by positivity, _, _, hmul⟩
  have hOsc : ∀ (s : Finset (Fin prob.m)), ∃ G1 G2 : ℝ → ℂ,
      Nonempty (OscAmpBound v₀ (fun v => ∏ l ∈ s, ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ)) G1 G2) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨fun _ => 0, fun _ => 0, ⟨{
        hd1 := fun v _ => by simpa using hasDerivAt_const v (1 : ℂ)
        hd2 := fun v _ => hasDerivAt_const v (0 : ℂ)
        K0 := 1, K1 := 0, K2 := 0, L1 := 0, L2 := 0
        hK0 := zero_le_one, hK1 := le_rfl, hK2 := le_rfl, hL1 := le_rfl, hL2 := le_rfl
        b0 := fun _ _ => by simp, b1 := fun _ _ => by simp, b2 := fun _ _ => by simp
        i1 := integrableOn_zero, int1 := by simp
        i2 := integrableOn_zero, int2 := by simp }⟩⟩
    | @insert a s ha ih =>
      obtain ⟨Ga1, Ga2, ⟨hOa⟩⟩ := (hfac a).2
      obtain ⟨Gs1, Gs2, ⟨hOs⟩⟩ := ih
      have hmul := hOa.mul hOs
      have heq : (fun v => ((1 - Real.exp (-4 * π * prob.μ a * edgeF v) : ℝ) : ℂ) *
          ∏ l ∈ s, ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ)) =
          (fun v => ∏ l ∈ insert a s, ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ)) := by
        ext v; exact (Finset.prod_insert (f := fun l => ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ)) ha).symm
      rw [heq] at hmul
      exact ⟨_, _, ⟨hmul⟩⟩
  exact ⟨hD2 Finset.univ, hOsc Finset.univ⟩

/-! ### 5. Fixed-`δ_0` stationary phase for `gwKedgeEps` (`cts:Kedge-outer`) -/

/-- Unnormalized amplitude of `gwKedgeEps` (without the `x'`-dependent `(nullAmp prob x')⁻¹` factor). -/
def gwKedgeAmp0 (prob : FixedWeightProblem) (ε v : ℝ) : ℂ :=
  lowerMt ε (Complex.I * (lowerY (edgeF v) : ℂ)) ^ 2 *
    Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
      (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ)) *
    ((nullAmp prob (edgeF v) * √(edgeF' v) : ℝ) : ℂ)

/-- Uniform-in-`ε` `OscAmpBound v₀` package for `gwKedgeAmp0 prob ε` on `[v₀, ∞)` (`v₀ > 0`). -/
lemma gwKedgeAmp0_oscAmpBound (prob : FixedWeightProblem) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∃ K0 K1 K2 L1 L2 : ℝ, 0 ≤ K0 ∧ 0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ L1 ∧ 0 ≤ L2 ∧
      ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 2) → ∃ F1 F2 : ℝ → ℂ,
        ∃ h : OscAmpBound v₀ (gwKedgeAmp0 prob ε) F1 F2, h.HasConsts K0 K1 K2 L1 L2 := by
  obtain ⟨_, ⟨_, _, ⟨hE_osc⟩⟩⟩ := expThetaOutWA_D2_and_osc prob hv₀
  obtain ⟨_, ⟨_, _, ⟨hQ_osc⟩⟩⟩ := nullAmp_D2_and_osc prob hv₀
  obtain ⟨M0_mt, M1_mt, M2_mt, L1_mt, L2_mt, hM0, hM1, hM2, hL1, hL2, hmt_osc⟩ :=
    mtSq_oscAmpBound hv₀
  obtain ⟨_, _, ⟨hS_osc⟩⟩ := sqrtEdgeF'_oscAmpBound hv₀
  have hEQS_osc := (hE_osc.mul hQ_osc).mul hS_osc
  refine ⟨M0_mt * hEQS_osc.K0,
    M1_mt * hEQS_osc.K0 + M0_mt * hEQS_osc.K1,
    M2_mt * hEQS_osc.K0 + 2 * (M1_mt * hEQS_osc.K1) + M0_mt * hEQS_osc.K2,
    hEQS_osc.K0 * L1_mt + M0_mt * hEQS_osc.L1,
    hEQS_osc.K0 * L2_mt + 2 * (M1_mt * hEQS_osc.L1) + M0_mt * hEQS_osc.L2,
    mul_nonneg hM0 hEQS_osc.hK0,
    add_nonneg (mul_nonneg hM1 hEQS_osc.hK0) (mul_nonneg hM0 hEQS_osc.hK1),
    add_nonneg (add_nonneg (mul_nonneg hM2 hEQS_osc.hK0)
      (mul_nonneg zero_le_two (mul_nonneg hM1 hEQS_osc.hK1))) (mul_nonneg hM0 hEQS_osc.hK2),
    add_nonneg (mul_nonneg hEQS_osc.hK0 hL1) (mul_nonneg hM0 hEQS_osc.hL1),
    add_nonneg (add_nonneg (mul_nonneg hEQS_osc.hK0 hL2)
      (mul_nonneg zero_le_two (mul_nonneg hM1 hEQS_osc.hL1))) (mul_nonneg hM0 hEQS_osc.hL2),
    fun {ε} hε => ?_⟩
  obtain ⟨_, _, hMt, hMt_c⟩ := hmt_osc hε
  let hprod0 := hMt.mul hEQS_osc
  have hprod0_c : hprod0.HasConsts
      (M0_mt * hEQS_osc.K0)
      (M1_mt * hEQS_osc.K0 + M0_mt * hEQS_osc.K1)
      (M2_mt * hEQS_osc.K0 + 2 * (M1_mt * hEQS_osc.K1) + M0_mt * hEQS_osc.K2)
      (hEQS_osc.K0 * L1_mt + M0_mt * hEQS_osc.L1)
      (hEQS_osc.K0 * L2_mt + 2 * (M1_mt * hEQS_osc.L1) + M0_mt * hEQS_osc.L2) :=
    ⟨mul_le_mul_of_nonneg_right hMt_c.1 hEQS_osc.hK0,
     add_le_add (mul_le_mul_of_nonneg_right hMt_c.2.1 hEQS_osc.hK0)
       (mul_le_mul_of_nonneg_right hMt_c.1 hEQS_osc.hK1),
     add_le_add
       (add_le_add (mul_le_mul_of_nonneg_right hMt_c.2.2.1 hEQS_osc.hK0)
         (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMt_c.2.1 hEQS_osc.hK1) zero_le_two))
       (mul_le_mul_of_nonneg_right hMt_c.1 hEQS_osc.hK2),
     add_le_add (mul_le_mul_of_nonneg_left hMt_c.2.2.2.1 hEQS_osc.hK0)
       (mul_le_mul_of_nonneg_right hMt_c.1 hEQS_osc.hL1),
     add_le_add
       (add_le_add (mul_le_mul_of_nonneg_left hMt_c.2.2.2.2 hEQS_osc.hK0)
         (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMt_c.2.1 hEQS_osc.hL1) zero_le_two))
       (mul_le_mul_of_nonneg_right hMt_c.1 hEQS_osc.hL2)⟩
  have hEq : (fun v => lowerMt ε (Complex.I * (lowerY (edgeF v) : ℂ)) ^ 2 *
      ((Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
        (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ)) * (nullAmp prob (edgeF v) : ℂ)) * (√(edgeF' v) : ℂ))) =
      gwKedgeAmp0 prob ε := by
    ext v; unfold gwKedgeAmp0; push_cast; ring
  rw [← hEq]
  exact ⟨_, _, hprod0, hprod0_c⟩

/-- Differentiability of `gwKedgeAmp0 prob ε` at every `v > 0` for `ε ∈ (0, 1/2)`. -/
lemma gwKedgeAmp0_differentiableAt (prob : FixedWeightProblem) {ε v : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) (hv : 0 < v) :
    DifferentiableAt ℝ (gwKedgeAmp0 prob ε) v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hspec⟩ := gwKedgeAmp0_oscAmpBound prob (half_pos hv)
  obtain ⟨_, _, h, _⟩ := hspec hε
  exact (h.hd1 v (half_le_self hv.le)).differentiableAt

/-- **Step A6.1 (`generalWeight_kedge_outer_of_delta`, `cts:Kedge-outer`)**:
fixed-`δ_0` outer stationary-phase asymptotic for `gwKedgeEps prob.w (nullAmp prob)` on
`x' ≥ ξ_* + δ_hi`, uniformly in `ε ∈ (0, 1/2)`. -/
theorem generalWeight_kedge_outer_of_delta (prob : FixedWeightProblem) {δ_hi : ℝ} (hδ_hi : 0 < δ_hi) :
    ∃ c₀ C : ℝ, 1 ≤ c₀ ∧ 0 ≤ C ∧
      ∀ {c ε x' : ℝ}, c₀ ≤ c → ε ∈ Ioo (0 : ℝ) (1 / 2) → xiStar + δ_hi ≤ x' →
        |gwKedgeEps prob.w (nullAmp prob) c ε x' -
          lowerWeps ε (lowerY x') *
            Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY x') -
              2 * π * c * cumulN x')| ≤ C / c := by
  let v_min := vTip (xiStar + δ_hi)
  have hv_min_pos : 0 < v_min := vTip_pos (by linarith [xiStar_pos])
  let v₀ := v_min / 2
  have hv₀_pos : 0 < v₀ := half_pos hv_min_pos
  have hpi := Real.pi_pos
  -- 1. Small-`v` bounds on `(0, v₀]` via `mtSq_D2_small_v`, `expThetaOutWA_D2_and_osc`, `nullAmp_D2_and_osc`, `small_v_mul_sqrtEdgeF'`.
  obtain ⟨K_mt, hKmt_pos, hmt_sm⟩ := mtSq_D2_small_v hv₀_pos
  obtain ⟨⟨K_th, hKth_pos, E1, E2, hE_D2⟩, ⟨Eo1, Eo2, ⟨hE_osc⟩⟩⟩ := expThetaOutWA_D2_and_osc prob hv₀_pos
  obtain ⟨⟨K_q, hKq_pos, Q1, Q2, hQ_D2⟩, ⟨Qo1, Qo2, ⟨hQ_osc⟩⟩⟩ := nullAmp_D2_and_osc prob hv₀_pos
  let K_s : ℝ := 4 * K_mt * (4 * K_th * K_q)
  let cF : ℝ := 2 * π / (1 + Real.cosh (π * v₀) ^ 2) ^ (3 / 2 : ℝ)
  have hcF_pos : 0 < cF := by positivity [Real.pi_pos]
  let C0s : ℝ := √(8 * π)
  let C1s : ℝ := 4 * π / √cF
  let C2s : ℝ := 8 * π ^ 2 * v₀ / √cF + 16 * π ^ 2 / cF ^ (3 / 2 : ℝ)
  let M0 : ℝ := K_s * C0s
  let M1 : ℝ := K_s * C0s * v₀ + K_s * C1s
  let M2 : ℝ := K_s * C0s * v₀ ^ 2 + 2 * K_s * C1s * v₀ + K_s * C2s
  have hB_sm : ∀ {ε}, ε ∈ Ioo (0 : ℝ) (1 / 2) → ∃ B1 B2 : ℝ → ℂ,
      (∀ v ∈ Ioc (0 : ℝ) v₀, HasDerivAt (gwKedgeAmp0 prob ε) (B1 v) v ∧ HasDerivAt B1 (B2 v) v) ∧
      ContinuousOn B2 (Ioc (0 : ℝ) v₀) ∧
      (∀ v ∈ Ioc (0 : ℝ) v₀,
        ‖gwKedgeAmp0 prob ε v‖ ≤ M0 * v ^ (1 / 2 : ℝ) ∧
        ‖B1 v‖ ≤ M1 * v ^ (-(1 / 2 : ℝ)) ∧
        ‖B2 v‖ ≤ M2 * v ^ (-(3 / 2 : ℝ))) := by
    intro ε hε
    obtain ⟨Mt1, Mt2, hMt⟩ := hmt_sm hε
    have hE_sm : D2 (Ioc (0 : ℝ) v₀) _ E1 E2 K_th :=
      { d1 := fun v hv => hE_D2.d1 v hv.1, d2 := fun v hv => hE_D2.d2 v hv.1,
        c2 := hE_D2.c2.mono fun v hv => hv.1, K0 := hE_D2.K0,
        b0 := fun v hv => hE_D2.b0 v hv.1, b1 := fun v hv => hE_D2.b1 v hv.1, b2 := fun v hv => hE_D2.b2 v hv.1 }
    have hQ_sm : D2 (Ioc (0 : ℝ) v₀) _ Q1 Q2 K_q :=
      { d1 := fun v hv => hQ_D2.d1 v hv.1.le, d2 := fun v hv => hQ_D2.d2 v hv.1.le,
        c2 := hQ_D2.c2.mono fun v hv => hv.1.le, K0 := hQ_D2.K0,
        b0 := fun v hv => hQ_D2.b0 v hv.1.le, b1 := fun v hv => hQ_D2.b1 v hv.1.le, b2 := fun v hv => hQ_D2.b2 v hv.1.le }
    have hS := D2_mulC hMt (D2_mulC hE_sm hQ_sm)
    obtain ⟨B1, B2, hBd, hBc, hBbd⟩ := small_v_mul_sqrtEdgeF' hv₀_pos (by positivity) hS
    have hEq : ∀ v, gwKedgeAmp0 prob ε v =
        (lowerMt ε (Complex.I * (lowerY (edgeF v) : ℂ)) ^ 2 *
          (Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
            (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ)) *
            (nullAmp prob (edgeF v) : ℂ))) * (√(edgeF' v) : ℂ) := fun v => by
      unfold gwKedgeAmp0; push_cast; ring
    refine ⟨B1, B2, fun v hv => ⟨(hBd v hv).1.congr_of_eventuallyEq (Eventually.of_forall hEq), (hBd v hv).2⟩,
      hBc, fun v hv => by have := hBbd v hv; rwa [← hEq v] at this⟩
  -- 2. `OscAmpBound v₀` and `D2 (Ici v₀)` for `gwKedgeAmp0 prob ε`:
  obtain ⟨M0_mt, M1_mt, M2_mt, L1_mt, L2_mt, _, _, _, _, _, hmt_osc⟩ := mtSq_oscAmpBound hv₀_pos
  obtain ⟨S1, S2, ⟨hS_osc⟩⟩ := sqrtEdgeF'_oscAmpBound hv₀_pos
  have hEQS_osc := (hE_osc.mul hQ_osc).mul hS_osc
  let C0 : ℝ := M0_mt * hEQS_osc.K0
  let C1 : ℝ := M1_mt * hEQS_osc.K0 + M0_mt * hEQS_osc.K1
  let C2 : ℝ := M2_mt * hEQS_osc.K0 + 2 * (M1_mt * hEQS_osc.K1) + M0_mt * hEQS_osc.K2
  let L1 : ℝ := hEQS_osc.K0 * L1_mt + M0_mt * hEQS_osc.L1
  let L2 : ℝ := hEQS_osc.K0 * L2_mt + 2 * (M1_mt * hEQS_osc.L1) + M0_mt * hEQS_osc.L2
  have hB_osc : ∀ {ε}, ε ∈ Ioo (0 : ℝ) (1 / 2) → ∃ F1 F2 : ℝ → ℂ,
      ∃ h : OscAmpBound v₀ (gwKedgeAmp0 prob ε) F1 F2, h.HasConsts C0 C1 C2 L1 L2 := by
    intro ε hε
    obtain ⟨Mt1, Mt2, hMt, hMt_c⟩ := hmt_osc hε
    let hprod0 := hMt.mul hEQS_osc
    have hprod0_c : hprod0.HasConsts C0 C1 C2 L1 L2 :=
      ⟨mul_le_mul_of_nonneg_right hMt_c.1 hEQS_osc.hK0,
       add_le_add (mul_le_mul_of_nonneg_right hMt_c.2.1 hEQS_osc.hK0)
         (mul_le_mul_of_nonneg_right hMt_c.1 hEQS_osc.hK1),
       add_le_add
         (add_le_add (mul_le_mul_of_nonneg_right hMt_c.2.2.1 hEQS_osc.hK0)
           (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMt_c.2.1 hEQS_osc.hK1) zero_le_two))
         (mul_le_mul_of_nonneg_right hMt_c.1 hEQS_osc.hK2),
       add_le_add (mul_le_mul_of_nonneg_left hMt_c.2.2.2.1 hEQS_osc.hK0)
         (mul_le_mul_of_nonneg_right hMt_c.1 hEQS_osc.hL1),
       add_le_add
         (add_le_add (mul_le_mul_of_nonneg_left hMt_c.2.2.2.2 hEQS_osc.hK0)
           (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMt_c.2.1 hEQS_osc.hL1) zero_le_two))
         (mul_le_mul_of_nonneg_right hMt_c.1 hEQS_osc.hL2)⟩
    have hEq : (fun v => lowerMt ε (Complex.I * (lowerY (edgeF v) : ℂ)) ^ 2 *
        ((Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
          (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ)) * (nullAmp prob (edgeF v) : ℂ)) * (√(edgeF' v) : ℂ))) =
        gwKedgeAmp0 prob ε := by
      ext v; unfold gwKedgeAmp0; push_cast; ring
    rw [← hEq]
    exact ⟨_, _, hprod0, hprod0_c⟩
  obtain ⟨K_vir, _, hKvir_pos, _, hVir_D2⟩ := kedgeAmp0_D2_of_ge hv₀_pos
  obtain ⟨K_th0, hKth0_pos, E01, E02, hE0_D2⟩ := expThetaOut_D2_global
  obtain ⟨K_e0, hKe0_pos, G01, G02, hG0_D2⟩ := oneSubExp_D2_global
  have hInv_D2 : ∃ K_inv : ℝ, 0 < K_inv ∧ ∃ I1 I2 : ℝ → ℂ,
      D2 (Ici v₀) (fun v => ((((1 - Real.exp (-(4 * π * edgeF v))) ^ 2)⁻¹ : ℝ) : ℂ)) I1 I2 K_inv := by
    let c0 : ℝ := (1 - Real.exp (-(4 * π * xiStar))) ^ 2
    have hc0_pos : 0 < c0 := sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [xiStar_pos])))
    have hg_ge : ∀ v ∈ Ici (0 : ℝ), c0 ≤ ‖(((1 - Real.exp (-(4 * π * edgeF v))) ^ 2 : ℝ) : ℂ)‖ := fun v hv => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : Real.exp (-(4 * π * edgeF v)) ≤ Real.exp (-(4 * π * xiStar)) :=
        Real.exp_le_exp.mpr (by
          have : xiStar ≤ edgeF v := by rw [← edgeF_zero]; exact (edgeF_strictMonoOn.monotoneOn le_rfl (mem_Ici.mp hv) (mem_Ici.mp hv))
          nlinarith)
      exact pow_le_pow_left₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [xiStar_pos]))).le
        (by linarith) 2
    let g : ℝ → ℂ := fun v => (((1 - Real.exp (-(4 * π * edgeF v))) ^ 2 : ℝ) : ℂ)
    let I1 : ℝ → ℂ := fun v => -(G01 v) / g v ^ 2
    let I2 : ℝ → ℂ := fun v => (-(G02 v) * g v + 2 * G01 v ^ 2) / g v ^ 3
    let K_inv : ℝ := max (1 / c0) (max (K_e0 / c0 ^ 2) ((K_e0 * K_e0 + 2 * K_e0 ^ 2) / c0 ^ 3))
    refine ⟨K_inv, by positivity, I1, I2, {
      d1 := fun v hv => by
        have hv0 : v ∈ Ici (0 : ℝ) := hv₀_pos.le.trans hv
        have hg_ne : g v ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hc0_pos (hg_ge v hv0)).ne'
        have h := (hG0_D2.d1 v hv0).inv hg_ne
        exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp)
      d2 := fun v hv => by
        have hv0 : v ∈ Ici (0 : ℝ) := hv₀_pos.le.trans hv
        have hg_ne : g v ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hc0_pos (hg_ge v hv0)).ne'
        have h := ((hG0_D2.d2 v hv0).neg).div ((hG0_D2.d1 v hv0).pow 2) (pow_ne_zero 2 hg_ne)
        refine h.congr_deriv ?_; dsimp [I2, g]; field_simp [hg_ne]; ring
      c2 := by
        have hc_g : ContinuousOn g (Ici v₀) := hG0_D2.cont0.mono (Ici_subset_Ici.mpr hv₀_pos.le)
        have hc_g1 : ContinuousOn G01 (Ici v₀) := hG0_D2.cont1.mono (Ici_subset_Ici.mpr hv₀_pos.le)
        have hc_g2 : ContinuousOn G02 (Ici v₀) := hG0_D2.c2.mono (Ici_subset_Ici.mpr hv₀_pos.le)
        exact ((hc_g2.neg.mul hc_g).add (continuousOn_const.mul (hc_g1.pow 2))).div (hc_g.pow 3) fun v hv =>
          pow_ne_zero 3 (norm_ne_zero_iff.mp (lt_of_lt_of_le hc0_pos (hg_ge v (hv₀_pos.le.trans hv))).ne')
      K0 := by positivity
      b0 := fun v hv => by
        have hv0 : v ∈ Ici (0 : ℝ) := hv₀_pos.le.trans hv
        rw [Complex.ofReal_inv, norm_inv]
        exact (inv_anti₀ hc0_pos (hg_ge v hv0)).trans ((one_div c0).symm ▸ le_max_left _ _)
      b1 := fun v hv => by
        have hv0 : v ∈ Ici (0 : ℝ) := hv₀_pos.le.trans hv
        dsimp [I1]; rw [norm_div, norm_neg, norm_pow]
        have h1 : ‖G01 v‖ / ‖g v‖ ^ 2 ≤ K_e0 / c0 ^ 2 :=
          div_le_div₀ hKe0_pos.le (hG0_D2.b1 v hv0) (pow_pos hc0_pos 2) (pow_le_pow_left₀ hc0_pos.le (hg_ge v hv0) 2)
        exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      b2 := fun v hv => by
        have hv0 : v ∈ Ici (0 : ℝ) := hv₀_pos.le.trans hv
        dsimp [I2]; rw [norm_div, norm_pow]
        have hnum : ‖-(G02 v) * g v + 2 * G01 v ^ 2‖ ≤ K_e0 * K_e0 + 2 * K_e0 ^ 2 := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_neg]; exact mul_le_mul (hG0_D2.b2 v hv0) (hG0_D2.b0 v hv0) (norm_nonneg _) hKe0_pos.le
          · rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG0_D2.b1 v hv0) 2) zero_le_two
        have h1 : ‖-(G02 v) * g v + 2 * G01 v ^ 2‖ / ‖g v‖ ^ 3 ≤ (K_e0 * K_e0 + 2 * K_e0 ^ 2) / c0 ^ 3 :=
          div_le_div₀ (by positivity) hnum (pow_pos hc0_pos 3) (pow_le_pow_left₀ hc0_pos.le (hg_ge v hv0) 3)
        exact h1.trans ((le_max_right _ _).trans (le_max_right _ _)) }⟩
  obtain ⟨K_inv, hKinv_pos, I1, I2, hI_D2⟩ := hInv_D2
  -- Conjugate of `expThetaOut_D2_global` is `D2 (Ici v₀)` for `exp(-i thetaOut (lowerY (edgeF v)))`!
  have hE0conj_D2 : D2 (Ici v₀)
      (fun v => Complex.exp (-(Complex.I * (thetaOut (lowerY (edgeF v)) : ℂ))))
      (fun v => starRingEnd ℂ (E01 v)) (fun v => starRingEnd ℂ (E02 v)) K_th0 := {
    d1 := fun v hv => by
      have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt v (hE0_D2.d1 v (hv₀_pos.trans_le hv))
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [Function.comp_apply, Complex.conjCLE_apply, ← Complex.exp_conj, map_mul,
        Complex.conj_I, Complex.conj_ofReal]; ring_nf
    d2 := fun v hv => Complex.conjCLE.hasFDerivAt.comp_hasDerivAt v (hE0_D2.d2 v (hv₀_pos.trans_le hv))
    c2 := Complex.continuous_conj.comp_continuousOn (hE0_D2.c2.mono fun v hv => hv₀_pos.trans_le hv)
    K0 := hE0_D2.K0
    b0 := fun v hv => by
      have : Complex.exp (-(Complex.I * (thetaOut (lowerY (edgeF v)) : ℂ))) =
          starRingEnd ℂ (Complex.exp (Complex.I * (thetaOut (lowerY (edgeF v)) : ℂ))) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf
      rw [this, Complex.norm_conj]; exact hE0_D2.b0 v (hv₀_pos.trans_le hv)
    b1 := fun v hv => by rw [Complex.norm_conj]; exact hE0_D2.b1 v (hv₀_pos.trans_le hv)
    b2 := fun v hv => by rw [Complex.norm_conj]; exact hE0_D2.b2 v (hv₀_pos.trans_le hv) }
  have hE_lg : D2 (Ici v₀) _ E1 E2 K_th :=
    { d1 := fun v hv => hE_D2.d1 v (hv₀_pos.trans_le hv), d2 := fun v hv => hE_D2.d2 v (hv₀_pos.trans_le hv),
      c2 := hE_D2.c2.mono fun v hv => hv₀_pos.trans_le hv, K0 := hE_D2.K0,
      b0 := fun v hv => hE_D2.b0 v (hv₀_pos.trans_le hv), b1 := fun v hv => hE_D2.b1 v (hv₀_pos.trans_le hv),
      b2 := fun v hv => hE_D2.b2 v (hv₀_pos.trans_le hv) }
  have hQ_lg : D2 (Ici v₀) _ Q1 Q2 K_q :=
    { d1 := fun v hv => hQ_D2.d1 v (hv₀_pos.le.trans hv), d2 := fun v hv => hQ_D2.d2 v (hv₀_pos.le.trans hv),
      c2 := hQ_D2.c2.mono fun v hv => hv₀_pos.le.trans hv, K0 := hQ_D2.K0,
      b0 := fun v hv => hQ_D2.b0 v (hv₀_pos.le.trans hv), b1 := fun v hv => hQ_D2.b1 v (hv₀_pos.le.trans hv),
      b2 := fun v hv => hQ_D2.b2 v (hv₀_pos.le.trans hv) }
  have hRatio_D2 := D2_mulC (D2_mulC hE0conj_D2 hE_lg) (D2_mulC hI_D2 hQ_lg)
  let K_B : ℝ := 4 * K_vir * (4 * (4 * K_th0 * K_th) * (4 * K_inv * K_q))
  have hB_lg : ∀ {ε}, ε ∈ Ioo (0 : ℝ) (1 / 2) → ∃ B1 B2 : ℝ → ℂ, D2 (Ici v₀) (gwKedgeAmp0 prob ε) B1 B2 K_B := by
    intro ε hε
    obtain ⟨⟨V1, V2, hV⟩, _⟩ := hVir_D2 hε
    have hprod := D2_mulC hV hRatio_D2
    have hEq_Ioi : ∀ t ∈ Ioi (0 : ℝ), kedgeAmp0 ε t *
        ((Complex.exp (-(Complex.I * (thetaOut (lowerY (edgeF t)) : ℂ))) *
          Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
            (Complex.I * (lowerY (edgeF t) : ℂ))) : ℂ))) *
        (((((1 - Real.exp (-(4 * π * edgeF t))) ^ 2)⁻¹ : ℝ) : ℂ) * (nullAmp prob (edgeF t) : ℂ))) =
        gwKedgeAmp0 prob ε t := fun t ht => by
      set E1 := (((1 - Real.exp (-(4 * π * edgeF t))) ^ 2 : ℝ) : ℂ)
      have h1e_ne : E1 ≠ 0 := by
        have hpos : 0 < 1 - Real.exp (-(4 * π * edgeF t)) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
            have : xiStar ≤ edgeF t := by rw [← edgeF_zero]; exact edgeF_strictMonoOn.monotoneOn le_rfl (mem_Ioi.mp ht).le (mem_Ioi.mp ht).le
            nlinarith [Real.pi_pos, xiStar_pos]))
        exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
      have hinv_eq : (((((1 - Real.exp (-(4 * π * edgeF t))) ^ 2)⁻¹ : ℝ) : ℂ)) = E1⁻¹ := by
        dsimp [E1]; exact Complex.ofReal_inv _
      unfold kedgeAmp0 gwKedgeAmp0
      rw [hinv_eq, Complex.ofReal_mul, Complex.ofReal_mul]
      have hexp_c : Complex.exp (Complex.I * (thetaOut (lowerY (edgeF t)) : ℂ)) *
          Complex.exp (-(Complex.I * (thetaOut (lowerY (edgeF t)) : ℂ))) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      calc _ = lowerMt ε (Complex.I * (lowerY (edgeF t) : ℂ)) ^ 2 *
            (Complex.exp (Complex.I * (thetaOut (lowerY (edgeF t)) : ℂ)) *
              Complex.exp (-(Complex.I * (thetaOut (lowerY (edgeF t)) : ℂ)))) *
            (E1 * E1⁻¹) *
            Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY (edgeF t) : ℂ))) : ℂ)) *
            ((nullAmp prob (edgeF t) : ℂ) * (√(edgeF' t) : ℂ)) := by dsimp [E1]; push_cast; ring
        _ = _ := by rw [hexp_c, mul_inv_cancel₀ h1e_ne]; ring
    refine ⟨_, _, {
      d1 := fun v hv =>
        (hprod.d1 v hv).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds (hv₀_pos.trans_le hv)) fun t ht => (hEq_Ioi t ht).symm)
      d2 := hprod.d2
      c2 := hprod.c2
      K0 := hprod.K0
      b0 := fun v hv => by rw [← hEq_Ioi v (hv₀_pos.trans_le hv)]; exact hprod.b0 v hv
      b1 := hprod.b1
      b2 := hprod.b2 }⟩
  -- 3. Integrability on `Ioi 0`: follows immediately from `gwKedgeEps_integrable_and_tau_eq`!
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  have hB_int : ∀ {c' ε x' : ℝ}, 1 ≤ c' → ε ∈ Ioo (0 : ℝ) (1 / 2) → xiStar + δ_hi ≤ x' →
      IntegrableOn (fun v => gwKedgeAmp0 prob ε v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))) (Ioi 0) := by
    intro c' ε x' _ hε hx'
    have hx'_ge : xiStar / 2 ≤ x' := by linarith [xiStar_pos]
    have hqx'_pos : 0 < nullAmp prob x' := lt_of_lt_of_le hq0_pos (hq_bds hx'_ge).1
    have hint : IntegrableOn (fun v => (nullAmp prob x' : ℂ) * gwKedgeEpsIntegrand prob.w (nullAmp prob) c' ε x' v) (Ioi 0) :=
      (gwKedgeEps_integrable_and_tau_eq prob c' hε hx'_ge).1.const_mul (nullAmp prob x' : ℂ)
    refine hint.congr_fun (fun v _ => ?_) measurableSet_Ioi
    unfold gwKedgeEpsIntegrand gwKedgeAmp0
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hqx'_pos.ne']
  -- 4. Apply `virasoro_kedge_outer_kernel_asymp`!
  obtain ⟨c₀, C_ker, hc₀, hCker_nn, hasymp⟩ := virasoro_kedge_outer_kernel_asymp hδ_hi
    (by positivity [Real.pi_pos] : 0 ≤ M0) (by positivity [Real.pi_pos] : 0 ≤ M1)
    (by positivity [Real.pi_pos] : 0 ≤ M2) (by positivity : 0 ≤ K_B)
    (mul_nonneg (by positivity) hEQS_osc.hK0)
    (add_nonneg (mul_nonneg (by positivity) hEQS_osc.hK0) (mul_nonneg (by positivity) hEQS_osc.hK1))
    (add_nonneg (add_nonneg (mul_nonneg (by positivity) hEQS_osc.hK0) (by nlinarith [hEQS_osc.hK1]))
      (mul_nonneg (by positivity) hEQS_osc.hK2))
    (add_nonneg (mul_nonneg hEQS_osc.hK0 (by positivity)) (mul_nonneg (by positivity) hEQS_osc.hL1))
    (add_nonneg (add_nonneg (mul_nonneg hEQS_osc.hK0 (by positivity)) (by nlinarith [hEQS_osc.hL1]))
      (mul_nonneg (by positivity) hEQS_osc.hL2))
    (gwKedgeAmp0 prob) hB_sm hB_lg hB_osc hB_int
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
  refine ⟨c₀, C_ker / q₀, hc₀, div_nonneg hCker_nn hq0_pos.le, fun {c ε x'} hc hε hx' => ?_⟩
  have hx'_ge : xiStar / 2 ≤ x' := by linarith [xiStar_pos]
  have hx'_gt : xiStar < x' := by linarith
  have hqx'_ge : q₀ ≤ nullAmp prob x' := (hq_bds hx'_ge).1
  have hqx'_pos : 0 < nullAmp prob x' := lt_of_lt_of_le hq0_pos hqx'_ge
  have hbd := hasymp hc hε hx'
  -- Identify `-(nullAmp prob x')⁻¹ * Re(LHS)` with `gwKedgeEps`, and `-(nullAmp prob x')⁻¹ * Re(main)` with `lowerWeps * sin(...)`!
  have hK_eq : gwKedgeEps prob.w (nullAmp prob) c ε x' =
      -((nullAmp prob x')⁻¹) * (√(2 * c / 3) * Complex.exp (Complex.I * (π : ℂ) / 4) *
        ∫ v in Ioi (0 : ℝ), gwKedgeAmp0 prob ε v * Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ))).re := by
    unfold gwKedgeEps
    have hint_eq : ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v =
        (((nullAmp prob x')⁻¹ : ℝ) : ℂ) *
          ∫ v in Ioi (0 : ℝ), gwKedgeAmp0 prob ε v * Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      unfold gwKedgeEpsIntegrand gwKedgeAmp0; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hqx'_pos.ne']
    rw [hint_eq]
    have hmul_c : Complex.exp (Complex.I * (π : ℂ) / 4) *
        ((((nullAmp prob x')⁻¹ : ℝ) : ℂ) *
          ∫ v in Ioi (0 : ℝ), gwKedgeAmp0 prob ε v * Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ))) =
        (((nullAmp prob x')⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * (π : ℂ) / 4) *
          ∫ v in Ioi (0 : ℝ), gwKedgeAmp0 prob ε v * Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ))) := by ring
    rw [hmul_c, Complex.re_ofReal_mul, show √(2 * c / 3) * Complex.exp (Complex.I * (π : ℂ) / 4) *
        ∫ v in Ioi (0 : ℝ), gwKedgeAmp0 prob ε v * Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ)) =
        ((√(2 * c / 3) : ℝ) : ℂ) * (Complex.exp (Complex.I * (π : ℂ) / 4) *
          ∫ v in Ioi (0 : ℝ), gwKedgeAmp0 prob ε v * Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ))) by ring,
      Complex.re_ofReal_mul]
    ring
  have hmain_eq : lowerWeps ε (lowerY x') *
        Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY x') - 2 * π * c * cumulN x') =
      -((nullAmp prob x')⁻¹) *
        (Complex.I / (√(edgeF' (vTip x')) : ℂ) * gwKedgeAmp0 prob ε (vTip x') *
          Complex.exp (-Complex.I * ((2 * π * c * cumulN x' : ℝ) : ℂ))).re := by
    have hv_F : edgeF (vTip x') = x' := edgeF_vTip hx'_gt.le
    have hsq_ne : (√(edgeF' (vTip x')) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (edgeF'_pos (vTip_pos hx'_gt))).ne'
    have hmt_pol : lowerMt ε (Complex.I * (lowerY x' : ℂ)) ^ 2 =
        (lowerWeps ε (lowerY x') : ℂ) *
          Complex.exp (Complex.I * ((2 * Complex.arg (lowerMt ε (Complex.I * (lowerY x' : ℂ))) : ℝ) : ℂ)) := by
      set M := lowerMt ε (Complex.I * (lowerY x' : ℂ))
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I M]
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      unfold lowerWeps; congr 1; congr 1; push_cast; ring
    have hsimp : Complex.I / (√(edgeF' (vTip x')) : ℂ) * gwKedgeAmp0 prob ε (vTip x') *
        Complex.exp (-Complex.I * ((2 * π * c * cumulN x' : ℝ) : ℂ)) =
        ((nullAmp prob x' * lowerWeps ε (lowerY x') : ℝ) : ℂ) *
          (Complex.I * Complex.exp (Complex.I *
            ((lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY x') - 2 * π * c * cumulN x' : ℝ) : ℂ))) := by
      unfold gwKedgeAmp0
      rw [hv_F, hmt_pol]
      have harg : Complex.I * ((2 * Complex.arg (lowerMt ε (Complex.I * (lowerY x' : ℂ))) : ℝ) : ℂ) +
          Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY x' : ℂ))) : ℂ) +
          -Complex.I * ((2 * π * c * cumulN x' : ℝ) : ℂ) =
          Complex.I * ((lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY x') - 2 * π * c * cumulN x' : ℝ) : ℂ) := by
        unfold lowerThetaEps; push_cast; ring
      rw [← harg, Complex.exp_add, Complex.exp_add]
      push_cast; field_simp [hsq_ne]
    rw [hsimp, Complex.re_ofReal_mul]
    set θ : ℝ := lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY x') - 2 * π * c * cumulN x'
    have hre_I : (Complex.I * Complex.exp (Complex.I * (θ : ℂ))).re = -Real.sin θ := by
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre_I]; field_simp [hqx'_pos.ne']
  rw [hK_eq, hmain_eq]
  have hdiff : -((nullAmp prob x')⁻¹) * (√(2 * c / 3) * Complex.exp (Complex.I * (π : ℂ) / 4) *
        ∫ v in Ioi (0 : ℝ), gwKedgeAmp0 prob ε v * Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ))).re -
      -((nullAmp prob x')⁻¹) * (Complex.I / (√(edgeF' (vTip x')) : ℂ) * gwKedgeAmp0 prob ε (vTip x') *
        Complex.exp (-Complex.I * ((2 * π * c * cumulN x' : ℝ) : ℂ))).re =
      -((nullAmp prob x')⁻¹) * ((√(2 * c / 3) * Complex.exp (Complex.I * (π : ℂ) / 4) *
        ∫ v in Ioi (0 : ℝ), gwKedgeAmp0 prob ε v * Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ))) -
        (Complex.I / (√(edgeF' (vTip x')) : ℂ) * gwKedgeAmp0 prob ε (vTip x') *
          Complex.exp (-Complex.I * ((2 * π * c * cumulN x' : ℝ) : ℂ)))).re := by
    rw [Complex.sub_re]; ring
  rw [hdiff, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hqx'_pos)]
  calc (nullAmp prob x')⁻¹ * |((√(2 * c / 3) * Complex.exp (Complex.I * (π : ℂ) / 4) *
          ∫ v in Ioi (0 : ℝ), gwKedgeAmp0 prob ε v * Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ))) -
          Complex.I / (√(edgeF' (vTip x')) : ℂ) * gwKedgeAmp0 prob ε (vTip x') *
            Complex.exp (-Complex.I * ((2 * π * c * cumulN x' : ℝ) : ℂ))).re|
      ≤ q₀⁻¹ * (C_ker / c) := mul_le_mul (inv_anti₀ hq0_pos hqx'_ge)
          ((Complex.abs_re_le_norm _).trans hbd) (abs_nonneg _) (inv_nonneg.mpr hq0_pos.le)
    _ = C_ker / q₀ / c := by ring

end

end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_kedge_outer_of_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_kedge_outer_of_delta




