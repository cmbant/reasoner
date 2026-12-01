module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarE
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Height

/-!
# FIVE-U assembly A4, Mid cells: smallness helpers (`t = c^{-1/3}`)

`cp_le` (`c^{-q} ≤ c^{-p}` for `p ≤ q`, `c ≥ 1`), `clog_le` (`c^{-1} log c ≤ 3 c^{-2/3} ≤ 3 c^{-1/3}`), `t_small` (`c^{-1/3} ≤ ε` for `c ≥ c_0`) and
`E_small`: the `E`-budget of `UpperA4MidFarE.e_sum` is `≤ 1/2` for `n ≥ n_min` (`P_0`-level) and `c ≥ c_0` (`P`-level).
Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidSmall

open UpperA4MidOrd

lemma cp_le {c p q : ℝ} (hc : 1 ≤ c) (hpq : p ≤ q) : c ^ (-q) ≤ c ^ (-p) :=
  Real.rpow_le_rpow_of_exponent_le hc (by linarith)

lemma clog_le {c : ℝ} (hc : 1 ≤ c) : c ^ (-1 : ℝ) * Real.log c ≤ 3 * c ^ (-(1 / 3) : ℝ) := by
  have hc0 : 0 < c := by linarith
  have h1 := UpperA4.log_le_three_rpow hc
  have h2 : c ^ (-1 : ℝ) * c ^ (1 / 3 : ℝ) = c ^ (-(2 / 3) : ℝ) := by
    rw [← Real.rpow_add hc0]; norm_num
  have h3 : c ^ (-(2 / 3) : ℝ) ≤ c ^ (-(1 / 3) : ℝ) := cp_le hc (by norm_num)
  have h4 : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg hc0.le _
  nlinarith only [mul_le_mul_of_nonneg_left h1 h4, h2, h3]

lemma t_small {ε : ℝ} (hε : 0 < ε) : ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → c ^ (-(1 / 3) : ℝ) ≤ ε :=
  UpperE1.exists_rpow_neg_le (by norm_num) hε

theorem E_small (K0e Ke Kl : ℝ) (hK0e : 0 ≤ K0e) (hKe : 0 ≤ Ke) (hKl : 0 ≤ Kl) :
    ∃ nmin : ℝ, 1 ≤ nmin ∧ ∀ Kp Kn M : ℝ, 0 ≤ Kp → 0 ≤ Kn → 0 ≤ M → ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c →
      ∀ nr : ℝ, nmin ≤ nr → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        K0e * epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) + Kp * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) +
          (if nr ≤ M then Kn * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) else 0) + Ke * (nr ^ (-(2 / 3) : ℝ) * δ) ≤ 1 / 2 := by
  -- n-part: (K0e + Ke) nr^{-2/3} ≤ 1/8
  obtain ⟨cn, hcn, hn⟩ := UpperE1.exists_rpow_neg_le (p := 2 / 3) (ε := 1 / (8 * (K0e + Ke + 1))) (by norm_num)
    (by positivity)
  refine ⟨cn, hcn, fun Kp Kn M hKp hKn hM => ?_⟩
  obtain ⟨c1, hc1, ht⟩ := t_small (ε := 1 / (8 * (K0e * (4 + Kl) + 2 * Kp + Kn * M ^ (2 / 3 : ℝ) + 1))) (by positivity)
  refine ⟨max c1 1, le_max_right _ _, fun c hc nr hnr δ hδ hδ1 => ?_⟩
  have hc1' : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have ht' := ht c ((le_max_left _ _).trans hc)
  have hnr1 : 1 ≤ nr := hcn.trans hnr
  have hnr0 : 0 < nr := by linarith
  have hm := hn nr hnr
  set t := c ^ (-(1 / 3) : ℝ) with htd
  have ht0 : 0 ≤ t := Real.rpow_nonneg hc0.le _
  set m := nr ^ (-(2 / 3) : ℝ) with hmd
  have hm0 : 0 ≤ m := Real.rpow_nonneg hnr0.le _
  have e1 : nr ^ (-2 : ℝ) ≤ m := cp_le hnr1 (by norm_num)
  have e2 : c ^ (-1 : ℝ) * Real.log c ≤ 3 * t := clog_le hc1'
  have e3 : c ^ (-(2 / 3) : ℝ) ≤ t := cp_le hc1' (by norm_num)
  have e3' : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  have e4 : c ^ (-1 : ℝ) ≤ t := cp_le hc1' (by norm_num)
  have e5 : nr ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnr1 (by norm_num)
  have e5' : 0 ≤ nr ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hnr0.le _
  have e6 : m ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnr1 (by norm_num)
  have e7 : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg hc0.le _
  have hε : epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) ≤ m + (4 + Kl) * t := by
    unfold epsB
    have h1 : c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ) ≤ t := by
      have := mul_le_mul_of_nonneg_left e6 ht0; nlinarith only [this]
    have h2 : Kl * c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) ≤ Kl * t := by
      have := mul_le_mul_of_nonneg_left e3 hKl
      have h5 := mul_le_mul_of_nonneg_left e5 (mul_nonneg hKl e3')
      nlinarith only [this, h5]
    linarith only [e1, e2, h1, h2]
  have hind : (if nr ≤ M then Kn * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) else 0) ≤ Kn * M ^ (2 / 3 : ℝ) * t := by
    split_ifs with h
    · have h1 : nr ^ (2 / 3 : ℝ) ≤ M ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hnr0.le h (by norm_num)
      have h2 : c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ) ≤ t * M ^ (2 / 3 : ℝ) :=
        mul_le_mul e3 h1 (Real.rpow_nonneg hnr0.le _) ht0
      nlinarith only [mul_le_mul_of_nonneg_left h2 hKn]
    · positivity
  have hpar : Kp * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) ≤ 2 * Kp * t := by
    have h1 : c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) ≤ t := by
      have := mul_le_mul e3 e5 e5' ht0; nlinarith only [this]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h1 e4) hKp]
  have hK : K0e * epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) ≤ K0e * m + K0e * (4 + Kl) * t := by
    nlinarith only [mul_le_mul_of_nonneg_left hε hK0e]
  have hKe' : Ke * (nr ^ (-(2 / 3) : ℝ) * δ) ≤ Ke * m := by
    have : m * δ ≤ m * 1 := mul_le_mul_of_nonneg_left hδ1 hm0
    nlinarith only [mul_le_mul_of_nonneg_left this hKe]
  have hA : (K0e + Ke) * m ≤ 1 / 8 := by
    have h1 : (K0e + Ke) * m ≤ (K0e + Ke + 1) * m := by nlinarith only [hm0]
    have h2 : (K0e + Ke + 1) * m ≤ (K0e + Ke + 1) * (1 / (8 * (K0e + Ke + 1))) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have h3 : (K0e + Ke + 1) * (1 / (8 * (K0e + Ke + 1))) = 1 / 8 := by field_simp
    linarith only [h1, h2, h3]
  have hB : (K0e * (4 + Kl) + 2 * Kp + Kn * M ^ (2 / 3 : ℝ)) * t ≤ 1 / 8 := by
    set S := K0e * (4 + Kl) + 2 * Kp + Kn * M ^ (2 / 3 : ℝ) with hS
    have hS0 : 0 ≤ S := by positivity
    have h1 : S * t ≤ (S + 1) * t := by nlinarith only [ht0]
    have h2 : (S + 1) * t ≤ (S + 1) * (1 / (8 * (S + 1))) := mul_le_mul_of_nonneg_left ht' (by positivity)
    have h3 : (S + 1) * (1 / (8 * (S + 1))) = 1 / 8 := by field_simp
    linarith only [h1, h2, h3]
  nlinarith only [hK, hind, hpar, hKe', hA, hB]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidSmall.E_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms E_small

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidSmall
