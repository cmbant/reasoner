module

public import FormalResearch.Complex.ArgumentPrinciple

/-!
# Real zeros of even order (sign argument)

A holomorphic function on a disc about a real point `x₀`, real on a real interval around `x₀` and non-negative
there, with a zero at `x₀`, has even analytic order `≥ 2` at `x₀`.  Used by `Rigidity/AiryRigidity` and
`Mixtures/SourceRigidityLater` (the chart blow-up of Theorem R (R3)(ii) at the later nodes).
Moved here from `Rigidity/AiryRigidity` (where it was private) without change of statement or proof.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap

open FormalResearch.ArgPrinciple

/-- Sign argument: a zero at a real point `x₀` of a function holomorphic on `ball x₀ R`, real and non-negative on a real
interval `|x - x₀| < δ`, has even analytic order `≥ 2` (a simple real zero would change sign). -/
lemma even_analyticOrderNatAt_of_nonneg_real {g : ℂ → ℂ} {x₀ R δ : ℝ}
    (hg : DifferentiableOn ℂ g (ball (x₀ : ℂ) R)) (hR : 0 < R) (hδ : 0 < δ)
    (hne : ∃ w ∈ ball (x₀ : ℂ) R, g w ≠ 0)
    (hreal : ∀ x : ℝ, |x - x₀| < δ → (g (x : ℂ)).im = 0)
    (hnn : ∀ x : ℝ, |x - x₀| < δ → 0 ≤ (g (x : ℂ)).re) (hz : g (x₀ : ℂ) = 0) :
    Even (analyticOrderNatAt g (x₀ : ℂ)) ∧ 2 ≤ analyticOrderNatAt g (x₀ : ℂ) := by
  have han := (hg.analyticOnNhd isOpen_ball) (x₀ : ℂ) (mem_ball_self hR)
  obtain ⟨w, hw, hgw⟩ := hne
  have hfin_ord := order_ne_top hg hw hgw (mem_ball_self hR)
  obtain ⟨h, hh_an, hh0, hgh⟩ := han.analyticOrderAt_ne_top.mp hfin_ord
  set m := analyticOrderNatAt g (x₀ : ℂ)
  have hm_pos : 1 ≤ m := by
    have hnz := han.analyticOrderAt_ne_zero.mpr hz
    have : m ≠ 0 := fun h0 => hnz ((ENat.toNat_eq_zero.mp h0).resolve_right hfin_ord)
    omega
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hgh
  have hh_cont := hh_an.continuousAt
  let ρ := min δ ε
  have hρ : 0 < ρ := lt_min hδ hε
  have hh_re_pos : 0 ≤ (h (x₀ : ℂ)).re ∧ (h (x₀ : ℂ)).im = 0 := by
    have hseq : Tendsto (fun k : ℕ => x₀ + ρ / (k + 2 : ℝ)) atTop (nhds x₀) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    have hcomp := hh_cont.tendsto.comp (Complex.continuous_ofReal.tendsto x₀ |>.comp hseq)
    have hval : ∀ k : ℕ, 0 ≤ (h ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ)).re ∧
        (h ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ)).im = 0 := fun k => by
      have hk_pos : 0 < ρ / (k + 2 : ℝ) := div_pos hρ (by positivity)
      have hdist : |x₀ + ρ / (k + 2 : ℝ) - x₀| < ρ := by
        simpa [abs_of_pos hk_pos] using (div_lt_iff₀ (by positivity : (0 : ℝ) < k + 2)).mpr (by nlinarith)
      have hm1 : ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) ∈ ball (x₀ : ℂ) ε := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hdist.trans_le (min_le_right _ _)
      have heq : g ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) =
          (((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) - (x₀ : ℂ)) ^ m * h ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) := by
        simpa [smul_eq_mul] using hball hm1
      have hpow_pos : 0 < (ρ / (k + 2 : ℝ)) ^ m := pow_pos hk_pos m
      have hpow_c : (((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) - (x₀ : ℂ)) ^ m =
          (((ρ / (k + 2 : ℝ)) ^ m : ℝ) : ℂ) := by push_cast; ring
      rw [hpow_c] at heq
      have hne_c : (((ρ / (k + 2 : ℝ)) ^ m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpow_pos.ne'
      have hdiv : h ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) =
          g ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) / (((ρ / (k + 2 : ℝ)) ^ m : ℝ) : ℂ) := by
        rw [heq]; field_simp
      rw [hdiv]
      have him : (g ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ)).im = 0 :=
        hreal _ (hdist.trans_le (min_le_left _ _))
      have hgcast : g ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) =
          ((g ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ)).re : ℂ) :=
        Complex.ext (by simp) (by simpa using him)
      rw [hgcast, ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨div_nonneg (hnn _ (hdist.trans_le (min_le_left _ _))) hpow_pos.le, rfl⟩
    exact ⟨ge_of_tendsto (Complex.continuous_re.tendsto _ |>.comp hcomp) (Eventually.of_forall fun k => (hval k).1),
      tendsto_nhds_unique (Complex.continuous_im.tendsto _ |>.comp hcomp)
        (tendsto_const_nhds.congr fun k => (hval k).2.symm)⟩
  have hh_re_strict : 0 < (h (x₀ : ℂ)).re :=
    lt_of_le_of_ne hh_re_pos.1 fun h0 => hh0 (Complex.ext h0.symm hh_re_pos.2)
  have heven : Even m := by
    by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨ε', hε', hball'⟩ := Metric.mem_nhds_iff.mp
      ((Complex.continuous_re.continuousAt.comp hh_cont).eventually (Ioi_mem_nhds hh_re_strict))
    let η := min (ρ / 2) (ε' / 2)
    have hη_pos : 0 < η := by positivity
    have hdist_ρ : |(x₀ - η) - x₀| < ρ := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hdist_ε' : |(x₀ - η) - x₀| < ε' := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have heq : g ((x₀ - η : ℝ) : ℂ) = (((x₀ - η : ℝ) : ℂ) - (x₀ : ℂ)) ^ m * h ((x₀ - η : ℝ) : ℂ) := by
      have heq0 := hball (by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hdist_ρ.trans_le (min_le_right _ _))
      change g ((x₀ - η : ℝ) : ℂ) = (((x₀ - η : ℝ) : ℂ) - (x₀ : ℂ)) ^ m • h ((x₀ - η : ℝ) : ℂ) at heq0
      rw [smul_eq_mul] at heq0
      exact heq0
    rw [show (((x₀ - η : ℝ) : ℂ) - (x₀ : ℂ)) ^ m = ((((-η) ^ m : ℝ)) : ℂ) by push_cast; ring] at heq
    have hre_g : (g ((x₀ - η : ℝ) : ℂ)).re = (-η) ^ m * (h ((x₀ - η : ℝ) : ℂ)).re := by
      rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hpow_neg : (-η) ^ m < 0 := hodd.pow_neg_iff.mpr (by linarith)
    have hhpos : 0 < (h ((x₀ - η : ℝ) : ℂ)).re := hball' (by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hdist_ε')
    have hgnn := hnn _ (hdist_ρ.trans_le (min_le_left _ _))
    have hgre_neg : (g ((x₀ - η : ℝ) : ℂ)).re < 0 := by
      rw [hre_g]; exact mul_neg_of_neg_of_pos hpow_neg hhpos
    linarith
  obtain ⟨t, ht⟩ := heven; exact ⟨⟨t, ht⟩, by omega⟩

end FormalResearch.ModularBootstrap

/-- info: 'FormalResearch.ModularBootstrap.even_analyticOrderNatAt_of_nonneg_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.even_analyticOrderNatAt_of_nonneg_real
