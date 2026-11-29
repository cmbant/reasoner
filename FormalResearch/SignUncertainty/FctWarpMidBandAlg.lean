/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidPieces

/-!
# Middle band: algebra of the pieces with the linear part of `J₀` absorbed (`fct:warp-mid`)

Leaf module for `fct:warp-asymp` (2).  On the whole middle band the Jacobian `J₀ = 1 + κ_J u² + R₀` has a
linear-in-`u²` part `κ_J u²` (`|κ_J| ≲ c^{-7/6}`, `mid_J0_decomp`) that is not small against the symbol
classes of `μ`.  It is absorbed into the quadratic model: with `x = κ_J u²`,

* `J0new κ_J R₀ = (1 + x) e^{-x} - 1 + e^{-x} R₀ ∈ 𝒮⁴` (`mid_J0new_class`; `(1+x)e^{-x} - 1 = O(x²)`);
* `mid_band_split`: `μ₁ = muOne(J₀ - 1, δJ; q) = muOne(J0new, 0; q + κ_J) + δJ · e^{Λ}(1 + κ)`;
* `mid_W_class`: `W = e^{Λ}(1 + κ) ∈ 𝒮⁰(64)` (the factor multiplying the two-scale amplitude `δJ`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctSymA FormalResearch.Special

namespace FormalResearch.SignUncertainty
namespace MidPieces

/-- `J0new κ_J R₀ = (1 + κ_J u²) e^{-κ_J u²} - 1 + e^{-κ_J u²} R₀`. -/
noncomputable def J0new (κJ : ℝ) (R0 : ℝ → ℂ) (u : ℝ) : ℂ :=
  (1 + (κJ : ℂ) * (u : ℂ) ^ 2) * Complex.exp (-((κJ : ℂ) * (u : ℂ) ^ 2)) - 1 +
    Complex.exp (-((κJ : ℂ) * (u : ℂ) ^ 2)) * R0 u

/-- `μ₁ = (1 + J0m + δJ) e^{Λ_q}(1 + κ) = muOne(J0new; q + κ_J) + δJ · e^{Λ_q}(1 + κ)`. -/
lemma mid_band_split (Xa Xv Xb Rα J0o δ κ R0 : ℝ → ℂ) (q κJ : ℝ)
    (hR0 : ∀ u : ℝ, J0o u = (κJ : ℂ) * (u : ℂ) ^ 2 + R0 u) (u : ℝ) :
    muOne Xa Xv Xb Rα J0o δ κ q u =
      muOne Xa Xv Xb Rα (J0new κJ R0) (fun _ => 0) κ (q + κJ) u +
        δ u * (Complex.exp (lamE Xa Xv Xb Rα q u) * (1 + κ u)) := by
  have hl : lamE Xa Xv Xb Rα (q + κJ) u = lamE Xa Xv Xb Rα q u + (κJ : ℂ) * (u : ℂ) ^ 2 := by
    unfold lamE; push_cast; ring
  have h1 : Complex.exp (-((κJ : ℂ) * (u : ℂ) ^ 2)) * Complex.exp ((κJ : ℂ) * (u : ℂ) ^ 2) = 1 := by
    rw [← Complex.exp_add]; simp
  unfold muOne J0new
  rw [hl, Complex.exp_add, hR0 u]
  linear_combination (-(Complex.exp (lamE Xa Xv Xb Rα q u) * (1 + κ u) *
    (1 + (κJ : ℂ) * (u : ℂ) ^ 2 + R0 u))) * h1

lemma sq_cls4 {U : ℝ} (hU : 0 < U) :
    FctSymClsOn (Icc 0 U) 4 2 2 (fun u => (u : ℂ) ^ 2) := by
  have hDu := uniqueDiffOn_Icc hU
  have := (powSymN 4 2).mono_set (Icc_subset_Ici_self : Icc (0 : ℝ) U ⊆ Ici 0) hDu
    (uniqueDiffOn_Ici 0)
  have e : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  simpa [e] using this

/-- **The symbol class of the absorbed Jacobian**: `J0new κ_J R₀ ∈ 𝒮⁴(2304 (2|κ_J|)² + 32 B_R)`. -/
lemma mid_J0new_class {U : ℝ} (hU : 0 < U) {κJ BR : ℝ} {R0 : ℝ → ℂ}
    (hR : FctSymClsOn (Icc 0 U) 4 4 BR R0)
    (hBU : 3 * 24 * (2 * |κJ|) * (1 + U) ^ (2 : ℝ) ≤ 1) :
    FctSymClsOn (Icc 0 U) 4 4 (2304 * (2 * |κJ|) ^ 2 + 32 * BR) (J0new κJ R0) := by
  have hDu := uniqueDiffOn_Icc hU
  have hD0 : Icc (0 : ℝ) U ⊆ Ici 0 := Icc_subset_Ici_self
  have h0D : (0 : ℝ) ∈ Icc (0 : ℝ) U := ⟨le_rfl, hU.le⟩
  have hBR := sym_nonneg_B hR h0D hD0
  set BX : ℝ := 2 * |κJ| with hBX
  have hBX0 : 0 ≤ BX := by positivity
  have hBXU : BX * (1 + U) ^ (2 : ℝ) ≤ 1 := by
    have : 0 ≤ BX * (1 + U) ^ (2 : ℝ) := by positivity
    nlinarith only [hBU, this]
  have hX : FctSymClsOn (Icc 0 U) 4 2 BX (fun u => -((κJ : ℂ) * (u : ℂ) ^ 2)) := by
    have := (sq_cls4 hU).const_mul hDu (-(κJ : ℂ))
    refine (this.mono_B hD0 ?_).congr hDu fun u _ => by ring
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, hBX]; exact le_of_eq (by ring)
  have hE1 := hX.cexp_sub_one hU (by norm_num) hBX0 hBXU
  have hE2 := hX.cexp_sub_one_sub hU (by norm_num) (by norm_num) hBX0 hBXU
  have hBE : 0 ≤ 3 * (Nat.factorial 4 : ℝ) * BX := by positivity
  have hprod := hX.mul hD0 hDu hE1
  -- `e^X` in class 0
  have hone := (one_symCls 4).mono_set hD0 hDu (uniqueDiffOn_Ici 0)
  have hE1' := hE1.shrink_p hU.le hBE (by norm_num : (0 : ℝ) ≤ 2)
  have hEx : FctSymClsOn (Icc 0 U) 4 0 2 (fun u => Complex.exp (-((κJ : ℂ) * (u : ℂ) ^ 2))) := by
    have := hone.add hDu hE1'
    refine (this.mono_B hD0 ?_).congr hDu fun u _ => by ring
    have e24 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [e24]
    have e2 : (1 + U) ^ ((2 : ℝ) - 0) = (1 + U) ^ (2 : ℝ) := by norm_num
    rw [e2]; linarith only [hBU]
  have hmain : FctSymClsOn (Icc 0 U) 4 4 (3 * 2 ^ 4 * (Nat.factorial 4 : ℝ) * BX ^ 2 +
      2 ^ 4 * BX * (3 * (Nat.factorial 4 : ℝ) * BX)) (fun u =>
      (Complex.exp (-((κJ : ℂ) * (u : ℂ) ^ 2)) - 1 - (-((κJ : ℂ) * (u : ℂ) ^ 2))) -
        (-((κJ : ℂ) * (u : ℂ) ^ 2)) * (Complex.exp (-((κJ : ℂ) * (u : ℂ) ^ 2)) - 1)) := by
    have h2' : FctSymClsOn (Icc 0 U) 4 4 (2 ^ 4 * BX * (3 * (Nat.factorial 4 : ℝ) * BX))
        (fun u => (-((κJ : ℂ) * (u : ℂ) ^ 2)) * (Complex.exp (-((κJ : ℂ) * (u : ℂ) ^ 2)) - 1)) :=
      hprod.mono_p hD0 (by positivity) (by norm_num)
    have h1' : FctSymClsOn (Icc 0 U) 4 4 (3 * 2 ^ 4 * (Nat.factorial 4 : ℝ) * BX ^ 2)
        (fun u => Complex.exp (-((κJ : ℂ) * (u : ℂ) ^ 2)) - 1 - (-((κJ : ℂ) * (u : ℂ) ^ 2))) :=
      hE2.mono_p hD0 (by positivity) (by norm_num)
    exact h1'.sub hDu h2'
  have hRE := hEx.mul hD0 hDu hR
  have hRE' : FctSymClsOn (Icc 0 U) 4 4 (2 ^ 4 * 2 * BR)
      (fun u => Complex.exp (-((κJ : ℂ) * (u : ℂ) ^ 2)) * R0 u) :=
    hRE.mono_p hD0 (by positivity) (by norm_num)
  have htot := hmain.add hDu hRE'
  refine (htot.mono_B hD0 ?_).congr hDu fun u _ => ?_
  · have e24 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [e24, hBX]; nlinarith only [hBR]
  · unfold J0new
    ring_nf

/-- The factor `W = e^{Λ}(1 + κ) ∈ 𝒮⁰(64)` multiplying `δJ`. -/
lemma mid_W_class {U : ℝ} (hU : 0 < U) {Xa Xv Xb Rα κ : ℝ → ℂ} {q Ba Bv Bb Br Bk : ℝ}
    (hXa : FctSymClsOn (Icc 0 U) 4 4 Ba Xa) (hXv : FctSymClsOn (Icc 0 U) 4 8 Bv Xv)
    (hXb : FctSymClsOn (Icc 0 U) 4 1 Bb Xb) (hRα : FctSymClsOn (Icc 0 U) 4 2 Br Rα)
    (hκ : FctSymClsOn (Icc 0 U) 4 6 Bk κ)
    (hΛ : 72 * (Ba + Bv + Bb + Br + 2 * |q|) * (1 + U) ^ (8 : ℝ) ≤ 1)
    (hκU : Bk * (1 + U) ^ (6 : ℝ) ≤ 1) :
    FctSymClsOn (Icc 0 U) 4 0 64
      (fun u => Complex.exp (lamE Xa Xv Xb Rα q u) * (1 + κ u)) := by
  have hDu : UniqueDiffOn ℝ (Icc 0 U) := uniqueDiffOn_Icc hU
  have hD0 : Icc (0 : ℝ) U ⊆ Ici 0 := Icc_subset_Ici_self
  have h0D : (0 : ℝ) ∈ Icc (0 : ℝ) U := ⟨le_rfl, hU.le⟩
  have hBa := sym_nonneg_B hXa h0D hD0
  have hBv := sym_nonneg_B hXv h0D hD0
  have hBb := sym_nonneg_B hXb h0D hD0
  have hBr := sym_nonneg_B hRα h0D hD0
  have hBk := sym_nonneg_B hκ h0D hD0
  have h1U : 1 ≤ 1 + U := by linarith
  have hq2 : FctSymClsOn (Icc 0 U) 4 2 (|q| * 2) (fun u => (q : ℂ) * (u : ℂ) ^ 2) := by
    have := (sq_cls4 hU).const_mul hDu (q : ℂ)
    simp only [Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  set BΛ : ℝ := Ba + Bv + Bb + Br + 2 * |q| with hBΛ
  have hBΛ0 : 0 ≤ BΛ := by positivity
  have hΛcls : FctSymClsOn (Icc 0 U) 4 8 BΛ (lamE Xa Xv Xb Rα q) := by
    have a1 := hXa.mono_p hD0 hBa (by norm_num : (4 : ℝ) ≤ 8)
    have a3 := hXb.mono_p hD0 hBb (by norm_num : (1 : ℝ) ≤ 8)
    have a4 := hq2.mono_p hD0 (by positivity) (by norm_num : (2 : ℝ) ≤ 8)
    have a5 := hRα.mono_p hD0 hBr (by norm_num : (2 : ℝ) ≤ 8)
    have := ((((a1.add hDu hXv).add hDu a3).add hDu a4).add hDu a5)
    unfold lamE
    refine this.mono_B hD0 (le_of_eq ?_)
    rw [hBΛ]; ring
  have hΛ' : BΛ * (1 + U) ^ (8 : ℝ) ≤ 1 := by
    have : 0 ≤ BΛ * (1 + U) ^ (8 : ℝ) := by positivity
    nlinarith only [hΛ, this]
  have hE1 := hΛcls.cexp_sub_one hU (by norm_num) hBΛ0 hΛ'
  have hE1' := hE1.shrink_p hU.le (by positivity) (by norm_num : (0 : ℝ) ≤ 8)
  have hEB : 3 * (Nat.factorial 4 : ℝ) * BΛ * (1 + U) ^ ((8 : ℝ) - 0) ≤ 1 := by
    have e : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [e, show (8 : ℝ) - 0 = 8 by norm_num]
    nlinarith only [hΛ]
  have hE : FctSymClsOn (Icc 0 U) 4 0 2 (fun u => Complex.exp (lamE Xa Xv Xb Rα q u)) := by
    have hone := (one_symCls 4).mono_set hD0 hDu (uniqueDiffOn_Ici 0)
    have := hone.add hDu hE1'
    refine (this.mono_B hD0 ?_).congr hDu fun u _ => ?_
    · linarith only [hEB]
    · ring
  have hκ' := hκ.shrink_p hU.le hBk (by norm_num : (0 : ℝ) ≤ 6)
  have h1k : FctSymClsOn (Icc 0 U) 4 0 2 (fun u => 1 + κ u) := by
    have hone := (one_symCls 4).mono_set hD0 hDu (uniqueDiffOn_Ici 0)
    have := hone.add hDu hκ'
    refine this.mono_B hD0 ?_
    have e : (1 + U) ^ ((6 : ℝ) - 0) = (1 + U) ^ (6 : ℝ) := by norm_num
    rw [e]; linarith only [hκU]
  have hm := hE.mul hD0 hDu h1k
  exact (hm.mono_B hD0 (le_of_eq (by norm_num))).mono_p hD0 (by norm_num) (by norm_num)

end MidPieces
end FormalResearch.SignUncertainty
