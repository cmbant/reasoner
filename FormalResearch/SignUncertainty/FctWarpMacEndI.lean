/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacEndE
public import FormalResearch.SignUncertainty.FctWarpOuterBase

/-!
# Macroscopic band `fct:warp-asymp` (3): symbol class of the endpoint model

`macEndAmp_symbol n`: `macEndAmp c` lies in the shoulder amplitude class (`‖∂^k a‖ ≤ A edgeW^{-k} τ^{-1/2} (1+τ)^{-2}`, `k ≤ n`) with constant
`A (1 + c²)`.  Each monomial `τ^j farModelAmp` is `t^{j-1/2} · g` with `g = (π²/12)(2e^{-t} - e^{-2t})`, whose derivatives are `O(e^{-t})`, and
`τ^j e^{-τ} ≤ C_j (1+τ)^{-2}`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- `|∂^k t^{j - 1/2}| ≤ (j+k)^k t^{j-1/2} edgeW^{-k}` on `t > 0`. -/
lemma rpow_halfint_deriv_bound (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → |iteratedDeriv k (fun t : ℝ => t ^ ((j : ℝ) - 1 / 2)) τ| ≤
      C * τ ^ ((j : ℝ) - 1 / 2) * edgeW τ ^ (-(k : ℤ)) := by
  refine ⟨((j : ℝ) + k) ^ k, by positivity, fun τ hτ => ?_⟩
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, abs_mul]
  have hprod : ∀ m : ℕ, m ≤ k → |(descPochhammer ℝ m).eval ((j : ℝ) - 1 / 2)| ≤ ((j : ℝ) + k) ^ m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_natCast, abs_mul, pow_succ]
      have h : |((j : ℝ) - 1 / 2) - m| ≤ (j : ℝ) + k := by
        have hm' : (m : ℝ) + 1 ≤ k := by exact_mod_cast hm
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul (ih (by omega)) h (abs_nonneg _) (by positivity)
  have hpow : |τ ^ ((j : ℝ) - 1 / 2 - (k : ℝ))| ≤ τ ^ ((j : ℝ) - 1 / 2) * edgeW τ ^ (-(k : ℤ)) := by
    rw [abs_of_pos (Real.rpow_pos_of_pos hτ _), Real.rpow_sub hτ, Real.rpow_natCast, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hτ.le _)
    rw [zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos (edgeW_pos hτ.ne') k) (pow_le_pow_left₀ (edgeW_pos hτ.ne').le
      ((edgeW_le_abs τ).trans (le_of_eq (abs_of_pos hτ))) k)
  calc |(descPochhammer ℝ k).eval ((j : ℝ) - 1 / 2)| * |τ ^ ((j : ℝ) - 1 / 2 - (k : ℝ))|
      ≤ ((j : ℝ) + k) ^ k * (τ ^ ((j : ℝ) - 1 / 2) * edgeW τ ^ (-(k : ℤ))) :=
        mul_le_mul (hprod k le_rfl) hpow (abs_nonneg _) (by positivity)
    _ = ((j : ℝ) + k) ^ k * τ ^ ((j : ℝ) - 1 / 2) * edgeW τ ^ (-(k : ℤ)) := by ring

/-- `|∂^k g| ≤ (π²/12)(2 + 2^k) e^{-t}` for `g = (π²/12)(2e^{-t} - e^{-2t})`, `t > 0`. -/
lemma farModel_exp_deriv_bound' (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ →
      |iteratedDeriv k (fun t : ℝ => (π ^ 2 / 12) * (2 * Real.exp (-t) - Real.exp (-(2 * t)))) τ| ≤
        C * Real.exp (-τ) * edgeW τ ^ (-(k : ℤ)) := by
  refine ⟨(π ^ 2 / 12) * (2 + 2 ^ k), by positivity, fun τ hτ => ?_⟩
  have hc1 : ContDiffAt ℝ k (fun t : ℝ => 2 * Real.exp (-t)) τ :=
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).contDiffAt
  have hc2 : ContDiffAt ℝ k (fun t : ℝ => Real.exp (-(2 * t))) τ :=
    (Real.contDiff_exp.comp (contDiff_neg.comp (contDiff_const.mul contDiff_id))).contDiffAt
  have e1 : iteratedDeriv k (fun t : ℝ => Real.exp (-t)) = fun t => (-1) ^ k * Real.exp (-t) := by
    have := iteratedDeriv_exp_const_mul k (-1 : ℝ)
    simpa using this
  have e2 : iteratedDeriv k (fun t : ℝ => Real.exp (-(2 * t))) = fun t => (-2) ^ k * Real.exp (-(2 * t)) := by
    have := iteratedDeriv_exp_const_mul k (-2 : ℝ)
    simpa [neg_mul] using this
  have hsum : iteratedDeriv k (fun t : ℝ => (π ^ 2 / 12) * (2 * Real.exp (-t) - Real.exp (-(2 * t)))) τ =
      (π ^ 2 / 12) * (2 * ((-1) ^ k * Real.exp (-τ)) - (-2) ^ k * Real.exp (-(2 * τ))) := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hc1 hc2, iteratedDeriv_const_mul_field, e1, e2]
  rw [hsum]
  have hE2 : Real.exp (-(2 * τ)) ≤ Real.exp (-τ) := Real.exp_le_exp.mpr (by linarith)
  have hw1 : 1 ≤ edgeW τ ^ (-(k : ℤ)) := one_le_edgeW_inv hτ.ne' k
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hE0 : 0 < Real.exp (-τ) := Real.exp_pos _
  have habs : |2 * ((-1 : ℝ) ^ k * Real.exp (-τ)) - (-2) ^ k * Real.exp (-(2 * τ))| ≤ (2 + 2 ^ k) * Real.exp (-τ) := by
    have a1 : |2 * ((-1 : ℝ) ^ k * Real.exp (-τ))| = 2 * Real.exp (-τ) := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _), abs_two]
    have a2 : |(-2 : ℝ) ^ k * Real.exp (-(2 * τ))| = 2 ^ k * Real.exp (-(2 * τ)) := by
      rw [abs_mul, abs_pow, abs_neg, abs_two, abs_of_pos (Real.exp_pos _)]
    calc |2 * ((-1 : ℝ) ^ k * Real.exp (-τ)) - (-2) ^ k * Real.exp (-(2 * τ))|
        ≤ |2 * ((-1 : ℝ) ^ k * Real.exp (-τ))| + |(-2 : ℝ) ^ k * Real.exp (-(2 * τ))| := abs_sub _ _
      _ = 2 * Real.exp (-τ) + 2 ^ k * Real.exp (-(2 * τ)) := by rw [a1, a2]
      _ ≤ (2 + 2 ^ k) * Real.exp (-τ) := by nlinarith only [hE2, h2k]
  rw [abs_mul, abs_of_pos (by positivity : 0 < π ^ 2 / 12)]
  calc π ^ 2 / 12 * |2 * ((-1 : ℝ) ^ k * Real.exp (-τ)) - (-2) ^ k * Real.exp (-(2 * τ))|
      ≤ π ^ 2 / 12 * ((2 + 2 ^ k) * Real.exp (-τ)) := mul_le_mul_of_nonneg_left habs (by positivity)
    _ = π ^ 2 / 12 * (2 + 2 ^ k) * Real.exp (-τ) * 1 := by ring
    _ ≤ π ^ 2 / 12 * (2 + 2 ^ k) * Real.exp (-τ) * edgeW τ ^ (-(k : ℤ)) :=
        mul_le_mul_of_nonneg_left hw1 (by positivity)

/-- `τ^j e^{-τ} ≤ (j+2)! e (1+τ)^{-2}` for `τ ≥ 0`. -/
lemma tpow_exp_le (j : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    τ ^ j * Real.exp (-τ) ≤ ((j + 2).factorial * Real.exp 1) * (1 + τ) ^ (-2 : ℤ) := by
  have h1 := Real.pow_div_factorial_le_exp (1 + τ) (by linarith) (j + 2)
  have hf : (0 : ℝ) < ((j + 2).factorial : ℝ) := by positivity
  have h2 : (1 + τ) ^ (j + 2) ≤ ((j + 2).factorial : ℝ) * Real.exp (1 + τ) := by
    rwa [div_le_iff₀ hf, mul_comm] at h1
  have hp : 0 < (1 + τ) ^ 2 := by positivity
  have h3 : τ ^ j * (1 + τ) ^ 2 ≤ (1 + τ) ^ (j + 2) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ (by linarith) j) hp.le
  have hexp : Real.exp (1 + τ) = Real.exp 1 * Real.exp τ := Real.exp_add 1 τ
  have hE := Real.exp_pos τ
  rw [zpow_neg, show (1 + τ) ^ (2 : ℤ) = (1 + τ) ^ 2 by norm_cast, Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ hE hp]
  calc τ ^ j * (1 + τ) ^ 2 ≤ (1 + τ) ^ (j + 2) := h3
    _ ≤ ((j + 2).factorial : ℝ) * Real.exp (1 + τ) := h2
    _ = ((j + 2).factorial : ℝ) * Real.exp 1 * Real.exp τ := by rw [hexp]; ring

/-- Every monomial multiple of the model amplitude is a shoulder amplitude. -/
theorem farModelMono_symbol (j n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ContDiffOn ℝ (n : ℕ) (fun τ : ℝ => ((τ ^ j : ℝ) : ℂ) * farModelAmp τ) (Ioi 0) ∧
      ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
        ‖iteratedDeriv k (fun τ : ℝ => ((τ ^ j : ℝ) : ℂ) * farModelAmp τ) τ‖ ≤
          A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by
  choose Cf hCf0 hCf using rpow_halfint_deriv_bound j
  choose Cg hCg0 hCg using farModel_exp_deriv_bound'
  have hS : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hS0 : ∀ τ ∈ Ioi (0 : ℝ), τ ≠ 0 := fun τ hτ => (mem_Ioi.mp hτ).ne'
  let f : ℝ → ℂ := fun t => ((t ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ)
  let g : ℝ → ℂ := fun t => (((π ^ 2 / 12) * (2 * Real.exp (-t) - Real.exp (-(2 * t))) : ℝ) : ℂ)
  have hfr : ContDiffOn ℝ ∞ (fun t : ℝ => t ^ ((j : ℝ) - 1 / 2)) (Ioi 0) := fun t ht =>
    (Real.contDiffAt_rpow_const_of_ne (n := ∞) (p := (j : ℝ) - 1 / 2) (ne_of_gt (mem_Ioi.mp ht))).contDiffWithinAt
  have hgr : ContDiff ℝ ∞ (fun t : ℝ => (π ^ 2 / 12) * (2 * Real.exp (-t) - Real.exp (-(2 * t)))) :=
    contDiff_const.mul ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).sub
      (Real.contDiff_exp.comp (contDiff_neg.comp (contDiff_const.mul contDiff_id))))
  have hf_cd : ContDiffOn ℝ (n : ℕ) f (Ioi 0) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hfr).of_le (by exact_mod_cast le_top)
  have hg_cd : ContDiffOn ℝ (n : ℕ) g (Ioi 0) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hgr.contDiffOn).of_le (by exact_mod_cast le_top)
  have hf_bd : ∀ k ≤ n, ∀ τ ∈ Ioi (0 : ℝ), ‖iteratedDeriv k f τ‖ ≤
      Cf k * τ ^ ((j : ℝ) - 1 / 2) * edgeW τ ^ (-(k : ℤ)) :=
    farAmp_ofReal_edge_bounds hS hfr (fun k _ τ hτ => hCf k τ hτ)
  have hg_bd : ∀ k ≤ n, ∀ τ ∈ Ioi (0 : ℝ), ‖iteratedDeriv k g τ‖ ≤ Cg k * Real.exp (-τ) * edgeW τ ^ (-(k : ℤ)) :=
    farAmp_ofReal_edge_bounds hS hgr.contDiffOn (fun k _ τ hτ => hCg k τ hτ)
  have hEq : EqOn (fun τ : ℝ => ((τ ^ j : ℝ) : ℂ) * farModelAmp τ) (fun t => f t * g t) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    simp only [f, g]
    unfold farModelAmp
    rw [show t ^ ((j : ℝ) - 1 / 2) = t ^ j * t ^ (-(1 / 2 : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 1]
    push_cast
    ring
  have hmul := iteratedDeriv_mul_edgeW hS hS0 hf_cd hg_cd
    (wf := fun t => t ^ ((j : ℝ) - 1 / 2)) (wg := fun t => Real.exp (-t))
    (fun τ hτ => Real.rpow_nonneg (mem_Ioi.mp hτ).le _) (fun τ _ => (Real.exp_pos _).le)
    (fun k _ => hCf0 k) (fun k _ => hCg0 k) hf_bd hg_bd
  let Kk : ℕ → ℝ := fun k => ∑ i ∈ range (k + 1), (Nat.choose k i : ℝ) * Cf i * Cg (k - i)
  have hKk0 : ∀ k, 0 ≤ Kk k := fun k => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCf0 i)) (hCg0 _)
  set Cj : ℝ := ((j + 2).factorial : ℝ) * Real.exp 1 with hCj
  have hCj0 : 0 ≤ Cj := by positivity
  refine ⟨(∑ k ∈ range (n + 1), Kk k) * Cj, mul_nonneg (Finset.sum_nonneg fun k _ => hKk0 k) hCj0,
    (hf_cd.mul hg_cd).congr hEq, ?_⟩
  intro k hk τ hτ
  have hτ0 : 0 < τ := hτ
  rw [(hEq.iteratedDeriv_of_isOpen hS k) hτ]
  have hle : Kk k ≤ ∑ k ∈ range (n + 1), Kk k :=
    Finset.single_le_sum (fun i _ => hKk0 i) (Finset.mem_range.mpr (by omega))
  have hwk : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ0.ne').le _
  have hw : τ ^ ((j : ℝ) - 1 / 2) * Real.exp (-τ) ≤ Cj * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) := by
    have e : τ ^ ((j : ℝ) - 1 / 2) = τ ^ j * τ ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hτ0]; congr 1
    rw [e]
    calc τ ^ j * τ ^ (-(1 / 2 : ℝ)) * Real.exp (-τ) = τ ^ (-(1 / 2 : ℝ)) * (τ ^ j * Real.exp (-τ)) := by ring
      _ ≤ τ ^ (-(1 / 2 : ℝ)) * (Cj * (1 + τ) ^ (-2 : ℤ)) :=
          mul_le_mul_of_nonneg_left (tpow_exp_le j hτ0.le) (Real.rpow_nonneg hτ0.le _)
      _ = _ := by ring
  have hw0 : 0 ≤ τ ^ ((j : ℝ) - 1 / 2) * Real.exp (-τ) := mul_nonneg (Real.rpow_nonneg hτ0.le _) (Real.exp_pos _).le
  calc ‖iteratedDeriv k (fun t => f t * g t) τ‖
      ≤ Kk k * (τ ^ ((j : ℝ) - 1 / 2) * Real.exp (-τ)) * edgeW τ ^ (-(k : ℤ)) := hmul k hk τ hτ
    _ ≤ (∑ k ∈ range (n + 1), Kk k) * (Cj * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ))) * edgeW τ ^ (-(k : ℤ)) := by
        refine mul_le_mul_of_nonneg_right ?_ hwk
        exact mul_le_mul hle hw hw0 (Finset.sum_nonneg fun k _ => hKk0 k)
    _ = (∑ k ∈ range (n + 1), Kk k) * Cj * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by ring

/-- **`macEndAmp` is a shoulder amplitude**, with constant `A (1 + c²)`. -/
theorem macEndAmp_symbol (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ c : ℝ, ContDiffOn ℝ (n : ℕ) (macEndAmp c) (Ioi 0) ∧
      ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
        ‖iteratedDeriv k (macEndAmp c) τ‖ ≤
          A * (1 + c ^ 2) * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by
  obtain ⟨A0, hA0, hc0, hb0⟩ := farModelMono_symbol 0 n
  obtain ⟨A2, hA2, hc2, hb2⟩ := farModelMono_symbol 2 n
  obtain ⟨A3, hA3, hc3, hb3⟩ := farModelMono_symbol 3 n
  obtain ⟨A6, hA6, hc6, hb6⟩ := farModelMono_symbol 6 n
  refine ⟨A0 + |macB2 + 1| * A2 + A3 + A6, by positivity, fun c => ?_⟩
  set M0 : ℝ → ℂ := fun τ => ((τ ^ 0 : ℝ) : ℂ) * farModelAmp τ with hM0
  set M2 : ℝ → ℂ := fun τ => ((τ ^ 2 : ℝ) : ℂ) * farModelAmp τ with hM2
  set M3 : ℝ → ℂ := fun τ => ((τ ^ 3 : ℝ) : ℂ) * farModelAmp τ with hM3
  set M6 : ℝ → ℂ := fun τ => ((τ ^ 6 : ℝ) : ℂ) * farModelAmp τ with hM6
  set k2 : ℂ := ((macB2 + 1 : ℝ) : ℂ) with hk2
  set k3 : ℂ := -(Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ)) with hk3
  set k6 : ℂ := -(((π ^ 2 / 36) ^ 2 / 2 * c ^ 2 : ℝ) : ℂ) with hk6
  have hF : macEndAmp c = fun τ => M0 τ + (k2 * M2 τ + (k3 * M3 τ + k6 * M6 τ)) := by
    ext τ
    simp only [hM0, hM2, hM3, hM6, hk2, hk3, hk6]
    unfold macEndAmp
    push_cast
    ring
  have hcdF : ContDiffOn ℝ (n : ℕ) (macEndAmp c) (Ioi 0) := by
    rw [hF]
    exact hc0.add ((contDiffOn_const.mul hc2).add ((contDiffOn_const.mul hc3).add (contDiffOn_const.mul hc6)))
  refine ⟨hcdF, fun k hk τ hτ => ?_⟩
  have hτ0 : 0 < τ := hτ
  have cd : ∀ {M : ℝ → ℂ}, ContDiffOn ℝ (n : ℕ) M (Ioi 0) → ContDiffAt ℝ k M τ := fun {M} h =>
    (h.contDiffAt (isOpen_Ioi.mem_nhds hτ)).of_le (by exact_mod_cast hk)
  have e : iteratedDeriv k (macEndAmp c) τ = iteratedDeriv k M0 τ + (k2 * iteratedDeriv k M2 τ +
      (k3 * iteratedDeriv k M3 τ + k6 * iteratedDeriv k M6 τ)) := by
    rw [hF]
    have h1 : ContDiffAt ℝ k (fun τ => k3 * M3 τ + k6 * M6 τ) τ :=
      (contDiffAt_const.mul (cd hc3)).add ((cd hc6).const_smul k6)
    have h2 : ContDiffAt ℝ k (fun τ => k2 * M2 τ + (k3 * M3 τ + k6 * M6 τ)) τ :=
      (contDiffAt_const.mul (cd hc2)).add h1
    rw [iteratedDeriv_fun_add (cd hc0) h2, iteratedDeriv_fun_add (contDiffAt_const.mul (cd hc2)) h1,
      iteratedDeriv_fun_add (contDiffAt_const.mul (cd hc3)) (contDiffAt_const.mul (cd hc6)),
      iteratedDeriv_const_mul k2 (cd hc2), iteratedDeriv_const_mul k3 (cd hc3), iteratedDeriv_const_mul k6 (cd hc6)]
  rw [e]
  have w0 : 0 ≤ edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) :=
    mul_nonneg (mul_nonneg (zpow_nonneg (edgeW_pos hτ0.ne').le _) (Real.rpow_nonneg hτ0.le _))
      (zpow_nonneg (by linarith) _)
  have b0 := hb0 k hk τ hτ0
  have b2 := hb2 k hk τ hτ0
  have b3 := hb3 k hk τ hτ0
  have b6 := hb6 k hk τ hτ0
  have n2 : ‖k2‖ = |macB2 + 1| := by rw [hk2, Complex.norm_real, Real.norm_eq_abs]
  have n3 : ‖k3‖ = π ^ 2 / 36 * |c| := by
    rw [hk3, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < π ^ 2 / 36)]
  have n6 : ‖k6‖ = (π ^ 2 / 36) ^ 2 / 2 * c ^ 2 := by
    rw [hk6, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hπ : π ^ 2 / 36 ≤ 1 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
  have hπ' : (π ^ 2 / 36) ^ 2 / 2 ≤ 1 := by nlinarith only [hπ, (by positivity : 0 ≤ π ^ 2 / 36)]
  have hcc : |c| ≤ 1 + c ^ 2 := by nlinarith only [abs_nonneg c, sq_abs c, sq_nonneg (|c| - 1)]
  have t0 : ‖iteratedDeriv k M0 τ‖ ≤ A0 * (edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) := by
    refine b0.trans (le_of_eq ?_); ring
  have t2 : ‖k2 * iteratedDeriv k M2 τ‖ ≤ |macB2 + 1| * A2 * (edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) := by
    rw [norm_mul, n2, mul_assoc]
    refine mul_le_mul_of_nonneg_left (b2.trans (le_of_eq ?_)) (abs_nonneg _); ring
  have t3 : ‖k3 * iteratedDeriv k M3 τ‖ ≤ A3 * (1 + c ^ 2) * (edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) := by
    rw [norm_mul, n3]
    calc π ^ 2 / 36 * |c| * ‖iteratedDeriv k M3 τ‖ ≤ 1 * (1 + c ^ 2) * (A3 * (edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ))) := by
          refine mul_le_mul (mul_le_mul hπ hcc (abs_nonneg _) zero_le_one) (b3.trans (le_of_eq (by ring))) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have t6 : ‖k6 * iteratedDeriv k M6 τ‖ ≤ A6 * (1 + c ^ 2) * (edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) := by
    rw [norm_mul, n6]
    calc (π ^ 2 / 36) ^ 2 / 2 * c ^ 2 * ‖iteratedDeriv k M6 τ‖ ≤ 1 * (1 + c ^ 2) * (A6 * (edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ))) := by
          refine mul_le_mul (mul_le_mul hπ' (by nlinarith only [sq_nonneg c]) (sq_nonneg c) zero_le_one) (b6.trans (le_of_eq (by ring))) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have s1 := norm_add_le (iteratedDeriv k M0 τ) (k2 * iteratedDeriv k M2 τ +
      (k3 * iteratedDeriv k M3 τ + k6 * iteratedDeriv k M6 τ))
  have s2 := norm_add_le (k2 * iteratedDeriv k M2 τ) (k3 * iteratedDeriv k M3 τ + k6 * iteratedDeriv k M6 τ)
  have s3 := norm_add_le (k3 * iteratedDeriv k M3 τ) (k6 * iteratedDeriv k M6 τ)
  have hc1 : 1 ≤ 1 + c ^ 2 := by nlinarith only [sq_nonneg c]
  have hu0 : ∀ x : ℝ, 0 ≤ x → x ≤ x * (1 + c ^ 2) := fun x hx => by nlinarith only [hx, sq_nonneg c]
  have u0 : A0 * (edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) ≤
      A0 * (1 + c ^ 2) * (edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) :=
    mul_le_mul_of_nonneg_right (hu0 A0 hA0) w0
  have u2 : |macB2 + 1| * A2 * (edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) ≤
      |macB2 + 1| * A2 * (1 + c ^ 2) * (edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) :=
    mul_le_mul_of_nonneg_right (hu0 _ (by positivity)) w0
  nlinarith only [s1, s2, s3, t0, t2, t3, t6, u0, u2]

/-- info: 'FormalResearch.SignUncertainty.macEndAmp_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macEndAmp_symbol

/-- info: 'FormalResearch.SignUncertainty.farModelMono_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farModelMono_symbol

end FormalResearch.SignUncertainty
