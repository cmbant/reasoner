/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidWJ
public import FormalResearch.SignUncertainty.FctWarpMidModel
public import FormalResearch.SignUncertainty.FctWarpWinMu
public import FormalResearch.SignUncertainty.FctWarpMidCoeff
public import FormalResearch.SignUncertainty.FctWarpInnerBridge

/-!
# Middle band: symbol pieces of the concrete amplitude `winMuMix` (`fct:warp-mid`, step (ii-a))

Leaf module for `fct:warp-asymp` (2).  Factor-by-factor symbol classes of
`μ = J · exp(-K₄T⁴ + v₁(T) + αT² + B_c(iT)) · (1 - L₁ φ_kill/m)` (`T = fctInnerT c V`, `V = concreteInnerV`)
in the *small-`p`* form needed by `MidWJ`:

* `mid_alpha_rho`: `ρ_α = k u² (V(Y)² - V(0)²) ∈ 𝒮²(C c^{-5/3})` (`αT² = q u² + ρ_α`, `q` real, the exact
  quadratic part is absorbed by the model `M₀`);
* `muOne_decomp`, `pcs_classes`, `pcs_zero`: the algebra `μ₁ = J · exp(Λ') · (1 + κ) = 1 + q u² + Σ_{i<7} pcs_i`
  and the symbol classes of the seven pieces `pcs_i` (`p = (8,4,2,2,8,4,6)`);
* `mid_cut_newton`: cut-off by `χ = fctInnerChi outerChiIn c V`, model remainder `cutRem = χ(μ₁ - M₀)`
  and the Newton bound `‖𝒮_{-v}[cutRem]‖ ≤ C (Σ_i B_i u₀^{p_i-8}) (u₀⁴ + (2.95 c^{1/12}+1)^{-1/2})`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctSymA FormalResearch.Special
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
  FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctPhiKill

namespace FormalResearch.SignUncertainty
namespace MidPieces

/-- `(c^{-2/3} 2^{-4/3} α) u² (V(Y(u))² - V(0)²) ∈ 𝒮²(C c^{-5/3})` on `[0, U_c]`. -/
lemma mid_alpha_rho {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c α : ℝ}, 1 ≤ c → K * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) → ∀ {V : ℝ → ℝ}, FctVJets K c V →
        FctSymClsOn (Icc 0 (fctUc c)) 8 2 (C * c ^ (-(5 / 3 : ℝ)))
          (fun u => (((α * 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) * u ^ 2 *
            (V (fctInnerY c u) ^ 2 - V 0 ^ 2) : ℝ) : ℂ)) := by
  obtain ⟨C₂, hC₂0, hV2⟩ := fctInner_V_sq_sub_V0_sym hK
  refine ⟨2 ^ 8 * (2 * C₂ * K), by positivity, fun {c α} hc hη hα {V} hV => ?_⟩
  have hc0 : 0 < c := by linarith
  have hUc0 : 0 < fctUc c := fctUc_pos hc0
  have hDu := uniqueDiffOn_Icc hUc0
  have hsq := hV2 hc hη hV
  have hu2 : FctSymClsOn (Icc 0 (fctUc c)) 8 2 2 (fun u => (u : ℂ) ^ 2) := by
    have := (powSymN 8 2).mono_set (Icc_subset_Ici_self : Icc (0 : ℝ) (fctUc c) ⊆ Ici 0) hDu
      (uniqueDiffOn_Ici 0)
    simpa using this
  set k : ℝ := α * 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) with hk
  have hk_le : |k| ≤ c ^ (-(7 / 6 : ℝ)) := by
    rw [hk, abs_mul, abs_mul]
    have h1 : |(2 : ℝ) ^ (-(4 / 3 : ℝ))| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have h2 : |c ^ (-(2 / 3 : ℝ))| = c ^ (-(2 / 3 : ℝ)) := abs_of_pos (by positivity)
    have h3 : c ^ (-(1 / 2 : ℝ)) * c ^ (-(2 / 3 : ℝ)) = c ^ (-(7 / 6 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    rw [h2]
    calc |α| * |(2 : ℝ) ^ (-(4 / 3 : ℝ))| * c ^ (-(2 / 3 : ℝ))
        ≤ c ^ (-(1 / 2 : ℝ)) * 1 * c ^ (-(2 / 3 : ℝ)) := by gcongr
      _ = c ^ (-(7 / 6 : ℝ)) := by rw [mul_one, h3]
  have hcs := hu2.const_mul hDu ((k : ℝ) : ℂ)
  have hmul := hcs.mul Icc_subset_Ici_self hDu hsq
  refine ((hmul.mono_B Icc_subset_Ici_self ?_).congr hDu fun u _ => ?_).mono_p
    Icc_subset_Ici_self (by positivity) (by norm_num : (2 : ℝ) + 0 ≤ 2)
  · have h1 : ‖((k : ℝ) : ℂ)‖ * 2 ≤ c ^ (-(7 / 6 : ℝ)) * 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; gcongr
    have h5 : c ^ (-(7 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) = c ^ (-(5 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have hnn : 0 ≤ C₂ * K * c ^ (-(1 / 2 : ℝ)) := by positivity
    calc 2 ^ 8 * (‖((k : ℝ) : ℂ)‖ * 2) * (C₂ * K * c ^ (-(1 / 2 : ℝ)))
        ≤ 2 ^ 8 * (c ^ (-(7 / 6 : ℝ)) * 2) * (C₂ * K * c ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = 2 ^ 8 * (2 * C₂ * K) * (c ^ (-(7 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ))) := by ring
      _ = _ := by rw [h5]
  · push_cast; ring

/-! ### The algebra of the seven pieces -/

/-- The exponent `Λ' = X₄ + v̂ + X_b + q u² + ρ_α`. -/
noncomputable def lamE (Xa Xv Xb Rα : ℝ → ℂ) (q : ℝ) (u : ℝ) : ℂ :=
  Xa u + Xv u + Xb u + (q : ℂ) * (u : ℂ) ^ 2 + Rα u

/-- The normalised amplitude `μ₁ = J · exp(Λ') · (1 + κ)`, `J = 1 + J0m + δJ`. -/
noncomputable def muOne (Xa Xv Xb Rα J0m δJ κ : ℝ → ℂ) (q : ℝ) (u : ℝ) : ℂ :=
  (1 + J0m u + δJ u) * Complex.exp (lamE Xa Xv Xb Rα q u) * (1 + κ u)

/-- The seven pieces of `μ₁ - 1 - q u²`: `f₀` is the stiff piece (`p = 8`, `Xv + (δJ - j) E'`),
`f₁ = X₄`, `f₂ = X_b`, `f₃ = ρ_α`, `f₄ = exp(Λ') - 1 - Λ'`, `f₅ = (J0m + j) E'`, `f₆ = J E' κ`. -/
noncomputable def pcs (Xa Xv Xb Rα J0m δJ κ : ℝ → ℂ) (q : ℝ) : Fin 7 → ℝ → ℂ :=
  ![fun u => Xv u + (δJ u - δJ 0) * Complex.exp (lamE Xa Xv Xb Rα q u),
    Xa, Xb, Rα,
    fun u => Complex.exp (lamE Xa Xv Xb Rα q u) - 1 - lamE Xa Xv Xb Rα q u,
    fun u => (J0m u + δJ 0) * Complex.exp (lamE Xa Xv Xb Rα q u),
    fun u => (1 + J0m u + δJ u) * Complex.exp (lamE Xa Xv Xb Rα q u) * κ u]

lemma muOne_decomp (Xa Xv Xb Rα J0m δJ κ : ℝ → ℂ) (q : ℝ) (u : ℝ) :
    muOne Xa Xv Xb Rα J0m δJ κ q u =
      1 + (q : ℂ) * (u : ℂ) ^ 2 + ∑ i, pcs Xa Xv Xb Rα J0m δJ κ q i u := by
  simp only [muOne, pcs, Fin.sum_univ_seven]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  unfold lamE
  ring

lemma sym_nonneg_B {D : Set ℝ} {n : ℕ} {p B : ℝ} {κ : ℝ → ℂ} {u : ℝ} (h : FctSymClsOn D n p B κ)
    (hu : u ∈ D) (hD : D ⊆ Ici 0) : 0 ≤ B := by
  have h0 := h.2 0 (Nat.zero_le _) u hu
  have h1 : 0 < (1 + u) ^ (p - ((0 : ℕ) : ℝ)) := by
    have : (0 : ℝ) ≤ u := hD hu
    exact Real.rpow_pos_of_pos (by linarith) _
  by_contra hneg
  push Not at hneg
  have := mul_neg_of_neg_of_pos hneg h1
  have h2 : 0 ≤ ‖iteratedDerivWithin 0 κ D u‖ := norm_nonneg _
  linarith

lemma sym_zero_norm_le {D : Set ℝ} {n : ℕ} {p B : ℝ} {κ : ℝ → ℂ} (h : FctSymClsOn D n p B κ)
    (h0 : (0 : ℝ) ∈ D) : ‖κ 0‖ ≤ B := by
  have := h.2 0 (Nat.zero_le _) 0 h0
  simpa using this

lemma pcs_classes {U : ℝ} (hU : 0 < U) {Xa Xv Xb Rα J0m δJ κ : ℝ → ℂ}
    {q Ba Bv Bb Br B0 B1 Bk : ℝ}
    (hXa : FctSymClsOn (Icc 0 U) 4 4 Ba Xa) (hXv : FctSymClsOn (Icc 0 U) 4 8 Bv Xv)
    (hXb : FctSymClsOn (Icc 0 U) 4 1 Bb Xb) (hRα : FctSymClsOn (Icc 0 U) 4 2 Br Rα)
    (hJ0 : FctSymClsOn (Icc 0 U) 4 4 B0 J0m) (hδ : FctSymClsOn (Icc 0 U) 4 8 B1 δJ)
    (hκ : FctSymClsOn (Icc 0 U) 4 6 Bk κ)
    (hΛ : 72 * (Ba + Bv + Bb + Br + 2 * |q|) * (1 + U) ^ (8 : ℝ) ≤ 1)
    (hJs : B0 * (1 + U) ^ (4 : ℝ) + B1 * (1 + U) ^ (8 : ℝ) ≤ 1) :
    FctSymClsOn (Icc 0 U) 4 8 (Bv + 64 * B1) (pcs Xa Xv Xb Rα J0m δJ κ q 0) ∧
    FctSymClsOn (Icc 0 U) 4 4 Ba (pcs Xa Xv Xb Rα J0m δJ κ q 1) ∧
    FctSymClsOn (Icc 0 U) 4 2 Bb (pcs Xa Xv Xb Rα J0m δJ κ q 2) ∧
    FctSymClsOn (Icc 0 U) 4 2 Br (pcs Xa Xv Xb Rα J0m δJ κ q 3) ∧
    FctSymClsOn (Icc 0 U) 4 8
      (3 * 2 ^ 4 * (Nat.factorial 4 : ℝ) * (Ba + Bv + Bb + Br + 2 * |q|) ^ 2 * (1 + U) ^ (8 : ℝ))
      (pcs Xa Xv Xb Rα J0m δJ κ q 4) ∧
    FctSymClsOn (Icc 0 U) 4 4 (32 * (B0 + B1)) (pcs Xa Xv Xb Rα J0m δJ κ q 5) ∧
    FctSymClsOn (Icc 0 U) 4 6 (2 ^ 4 * 64 * Bk) (pcs Xa Xv Xb Rα J0m δJ κ q 6) := by
  have hDu : UniqueDiffOn ℝ (Icc 0 U) := uniqueDiffOn_Icc hU
  have hD0 : Icc (0 : ℝ) U ⊆ Ici 0 := Icc_subset_Ici_self
  have h0D : (0 : ℝ) ∈ Icc (0 : ℝ) U := ⟨le_rfl, hU.le⟩
  have hBa := sym_nonneg_B hXa h0D hD0
  have hBv := sym_nonneg_B hXv h0D hD0
  have hBb := sym_nonneg_B hXb h0D hD0
  have hBr := sym_nonneg_B hRα h0D hD0
  have hB0 := sym_nonneg_B hJ0 h0D hD0
  have hB1 := sym_nonneg_B hδ h0D hD0
  have hBk := sym_nonneg_B hκ h0D hD0
  have h1U : 1 ≤ 1 + U := by linarith
  -- the quadratic term
  have hq2 : FctSymClsOn (Icc 0 U) 4 2 (|q| * 2) (fun u => (q : ℂ) * (u : ℂ) ^ 2) := by
    have := ((powSymN 4 2).mono_set (Icc_subset_Ici_self : Icc (0 : ℝ) U ⊆ Ici 0) hDu
      (uniqueDiffOn_Ici 0)).const_mul hDu (q : ℂ)
    simp only [Complex.norm_real, Real.norm_eq_abs] at this
    have e : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [e] at this
    simpa using this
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
  -- `E' - 1`, `E'`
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
  -- `J`, `1 + κ`
  have hJ0' := (hJ0.shrink_p hU.le hB0 (by norm_num : (0 : ℝ) ≤ 4))
  have hδ' := (hδ.shrink_p hU.le hB1 (by norm_num : (0 : ℝ) ≤ 8))
  have hJcls : FctSymClsOn (Icc 0 U) 4 0 2 (fun u => 1 + J0m u + δJ u) := by
    have hone := (one_symCls 4).mono_set hD0 hDu (uniqueDiffOn_Ici 0)
    have := (hone.add hDu hJ0').add hDu hδ'
    refine this.mono_B hD0 ?_
    have e1 : (1 + U) ^ ((4 : ℝ) - 0) = (1 + U) ^ (4 : ℝ) := by norm_num
    have e2 : (1 + U) ^ ((8 : ℝ) - 0) = (1 + U) ^ (8 : ℝ) := by norm_num
    rw [e1, e2]; linarith only [hJs]
  -- zero value bounds
  have hδ0 : ‖δJ 0‖ ≤ B1 := sym_zero_norm_le hδ h0D
  have hδs : FctSymClsOn (Icc 0 U) 4 8 (2 * B1) (fun u => δJ u - δJ 0) := by
    have hc := (FctSymClsOn.const hD0 4 (-(δJ 0))).mono_p hD0 (by positivity) (by norm_num : (0 : ℝ) ≤ 8)
    have := (hδ.add hDu hc)
    refine (this.mono_B hD0 ?_).congr hDu fun u _ => ?_
    · rw [norm_neg]; linarith only [hδ0]
    · ring
  have hJ0s : FctSymClsOn (Icc 0 U) 4 4 (B0 + B1) (fun u => J0m u + δJ 0) := by
    have hc := (FctSymClsOn.const hD0 4 (δJ 0)).mono_p hD0 (by positivity) (by norm_num : (0 : ℝ) ≤ 4)
    have := (hJ0.add hDu hc)
    refine (this.mono_B hD0 ?_)
    linarith only [hδ0]
  refine ⟨?_, hXa, ?_, hRα, ?_, ?_, ?_⟩
  · -- f0
    have hm := (hδs.mul hD0 hDu hE)
    have hm' := hm.mono_B hD0 (le_of_eq (by ring : 2 ^ 4 * (2 * B1) * 2 = 64 * B1))
    have := hXv.add hDu (hm'.mono_p hD0 (by positivity) (by norm_num : (8 : ℝ) + 0 ≤ 8))
    exact this
  · exact hXb.mono_p hD0 hBb (by norm_num)
  · -- f4
    have := hΛcls.cexp_sub_one_sub hU (by norm_num) (by norm_num) hBΛ0 hΛ'
    have h2 := this.shrink_p hU.le (by positivity) (by norm_num : (8 : ℝ) ≤ 2 * 8)
    refine (h2.mono_B hD0 (le_of_eq ?_)).congr hDu fun u _ => rfl
    have e : (2 * (8 : ℝ)) - 8 = 8 := by norm_num
    rw [e]
  · -- f5
    have := hJ0s.mul hD0 hDu hE
    refine (this.mono_B hD0 (le_of_eq ?_)).mono_p hD0 (by positivity) (by norm_num : (4 : ℝ) + 0 ≤ 4)
    ring
  · -- f6
    have hJE := hJcls.mul hD0 hDu hE
    have hJE' := hJE.mono_B hD0 (le_of_eq (by ring : 2 ^ 4 * 2 * 2 = (64 : ℝ)))
    have := (hJE'.mul hD0 hDu hκ)
    refine (this.mono_B hD0 (le_of_eq ?_)).mono_p hD0 (by positivity) (by norm_num : (0 : ℝ) + 0 + 6 ≤ 6)
    ring

lemma pcs_zero {Xa Xv Xb Rα J0m δJ κ : ℝ → ℂ} {q : ℝ}
    (ha : Xa 0 = 0) (hv : Xv 0 = 0) (hb : Xb 0 = 0) (hr : Rα 0 = 0) (hk : κ 0 = 0)
    (hj : J0m 0 + δJ 0 = 0) (i : Fin 7) : pcs Xa Xv Xb Rα J0m δJ κ q i 0 = 0 := by
  have hl : lamE Xa Xv Xb Rα q 0 = 0 := by simp [lamE, ha, hv, hb, hr]
  have hJ : 1 + J0m 0 + δJ 0 = 1 := by linear_combination hj
  fin_cases i <;> simp [pcs, hl, ha, hb, hr, hv, hk, hJ] <;> linear_combination hj

lemma muOne_zero {Xa Xv Xb Rα J0m δJ κ : ℝ → ℂ} {q : ℝ}
    (ha : Xa 0 = 0) (hv : Xv 0 = 0) (hb : Xb 0 = 0) (hr : Rα 0 = 0) (hk : κ 0 = 0)
    (hj : J0m 0 + δJ 0 = 0) : muOne Xa Xv Xb Rα J0m δJ κ q 0 = 1 := by
  have hl : lamE Xa Xv Xb Rα q 0 = 0 := by simp [lamE, ha, hv, hb, hr]
  have hJ : 1 + J0m 0 + δJ 0 = 1 := by linear_combination hj
  simp [muOne, hl, hk, hJ]

/-! ### Cutoff, model remainder and the Newton bound for the pieces -/

lemma modelRem_add (u0 : ℝ) (F₁ F₂ G₂ G₁ : ℝ → ℂ) (u : ℝ) :
    MidWJ.modelRem u0 (fun x => F₁ x + F₂ x) G₂ G₁ u =
      MidWJ.modelRem u0 F₁ G₂ G₁ u + MidWJ.modelRem u0 F₂ G₂ G₁ u := by
  unfold MidWJ.modelRem
  simp only [Complex.add_re, Complex.add_im, add_div]
  push_cast
  ring

lemma modelRem_zero_fun (u0 : ℝ) (G₂ G₁ : ℝ → ℂ) (u : ℝ) :
    MidWJ.modelRem u0 (fun _ => (0 : ℂ)) G₂ G₁ u = 0 := by
  unfold MidWJ.modelRem
  simp

/-- The cut-off piece `u ↦ χ(u) f(u)` extended by zero beyond `U_c`. -/
noncomputable def cutF (c : ℝ) (V : ℝ → ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * f u)

/-- The pieces' cut-off sum, its model remainder `Ã = χ (μ₁ - M₀)`. -/
noncomputable def cutRem (c v : ℝ) (V : ℝ → ℝ) (f : Fin 7 → ℝ → ℂ) : ℝ → ℂ :=
  MidWJ.modelRem (2 * Real.sqrt v) (fun u => ∑ i, cutF c V (f i) u)
    (cutF c V (fun u => (u : ℂ) ^ 2)) (cutF c V (fun u => (u : ℂ)))

/-- The exponents `p_i` of the seven pieces. -/
def pcsP : Fin 7 → ℝ := ![8, 4, 2, 2, 8, 4, 6]

lemma pcsP_ge (i : Fin 7) : 2 ≤ pcsP i := by
  fin_cases i <;> simp [pcsP] <;> norm_num

lemma pcsP_le (i : Fin 7) : pcsP i ≤ 8 := by
  fin_cases i <;> simp [pcsP] <;> norm_num

lemma modelRem_sum7 (u0 : ℝ) (F : Fin 7 → ℝ → ℂ) (G₂ G₁ : ℝ → ℂ) (u : ℝ) :
    MidWJ.modelRem u0 (fun x => ∑ i, F i x) G₂ G₁ u = ∑ i, MidWJ.modelRem u0 (F i) G₂ G₁ u := by
  simp only [Fin.sum_univ_seven, MidWJ.modelRem, Complex.add_re, Complex.add_im, add_div]
  push_cast
  ring

theorem mid_cut_newton (Cχ : ℝ) (hCχ : 0 ≤ Cχ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c v : ℝ} {V : ℝ → ℝ} {f : Fin 7 → ℝ → ℂ} {B : Fin 7 → ℝ},
      1 ≤ c → 100 ≤ v → 2.1 * Real.sqrt v ≤ 2.95 * c ^ ((1 : ℝ) / 12) →
      2 * Real.sqrt v ≤ fctUstar c →
      FctSymClsOn (Icc 0 (fctUc c)) 4 0 Cχ (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ)) →
      (∀ u ∈ Icc (2.95 * c ^ ((1 : ℝ) / 12)) (fctUc c), fctInnerChi outerChiIn c V u = 0) →
      (∀ u ∈ Icc 0 (fctUstar c), fctInnerChi outerChiIn c V u = 1) →
      (∀ i, f i 0 = 0 ∧ FctSymClsOn (Icc 0 (fctUc c)) 4 (pcsP i) (B i) (f i)) →
      (∃ L, FctSLimit (-v) (cutRem c v V f) L) ∧
      ‖fctS (-v) (cutRem c v V f)‖ ≤ C * (∑ i, B i * (2 * Real.sqrt v) ^ (pcsP i - 8)) *
        ((2 * Real.sqrt v) ^ (4 : ℝ) + (2.95 * c ^ ((1 : ℝ) / 12) + 1) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨CN, hCN0, hCN⟩ := MidWJ.midWJ_newton 7 (by norm_num) (by norm_num)
  set Ccut : ℝ := 2 ^ 4 * Cχ with hCcut
  have hCcut0 : 0 ≤ Ccut := by positivity
  set Kp : ℝ := 1 + 2 * (Ccut * 2) + Ccut * 1 with hKp
  have hKp0 : 0 ≤ Kp := by positivity
  refine ⟨CN * (2 ^ 7 * Ccut * Kp), by positivity, ?_⟩
  intro c v V f B hc hv hU hu0s hχs hχz hχ1 hf
  have hc0 : 0 < c := by linarith
  have hUc0 : 0 < fctUc c := fctUc_pos hc0
  have hDu := uniqueDiffOn_Icc hUc0
  have hsv : 10 ≤ Real.sqrt v := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt hv
  set u0 : ℝ := 2 * Real.sqrt v with hu0def
  have hu01 : 1 ≤ u0 := by rw [hu0def]; linarith
  have hu0pos : 0 < u0 := by linarith
  have hx0 : 0 ≤ c ^ ((1 : ℝ) / 12) := by positivity
  have hUstar_le : fctUstar c ≤ fctUc c := by
    unfold fctUstar fctUc; nlinarith only [hx0]
  have hu0Uc : u0 ≤ fctUc c := hu0s.trans hUstar_le
  have hχu0 : fctInnerChi outerChiIn c V u0 = 1 := hχ1 u0 ⟨hu0pos.le, hu0s⟩
  -- the cut-off classes
  have hB : ∀ i, 0 ≤ B i := fun i =>
    sym_nonneg_B (hf i).2 ⟨le_rfl, hUc0.le⟩ Icc_subset_Ici_self
  have hcls : ∀ i, FctSymCls 4 (pcsP i) (Ccut * B i) (cutF c V (f i)) := fun i => by
    have := extUc_chi_symCls (n := 4) hc (hB i) hCχ hχs hχz (hf i).2
    simpa [cutF, hCcut, mul_assoc] using this
  have hu2 : FctSymClsOn (Icc 0 (fctUc c)) 4 2 2 (fun u => (u : ℂ) ^ 2) := by
    have := (powSymN 4 2).mono_set (Icc_subset_Ici_self : Icc (0 : ℝ) (fctUc c) ⊆ Ici 0) hDu
      (uniqueDiffOn_Ici 0)
    have e : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    simpa [e] using this
  have hu1 : FctSymClsOn (Icc 0 (fctUc c)) 4 1 1 (fun u => (u : ℂ)) := by
    have := (powSymN 4 1).mono_set (Icc_subset_Ici_self : Icc (0 : ℝ) (fctUc c) ⊆ Ici 0) hDu
      (uniqueDiffOn_Ici 0)
    simpa using this
  have hG2 : FctSymCls 4 2 (Ccut * 2) (cutF c V (fun u => (u : ℂ) ^ 2)) := by
    have := extUc_chi_symCls (n := 4) hc (by norm_num) hCχ hχs hχz hu2
    simpa [cutF, hCcut, mul_assoc] using this
  have hG1 : FctSymCls 4 1 (Ccut * 1) (cutF c V (fun u => (u : ℂ))) := by
    have := extUc_chi_symCls (n := 4) hc (by norm_num) hCχ hχs hχz hu1
    simpa [cutF, hCcut, mul_assoc] using this
  have hG20 : cutF c V (fun u => (u : ℂ) ^ 2) 0 = 0 := by
    simp [cutF, extUc, hUc0.le]
  have hG10 : cutF c V (fun u => (u : ℂ)) 0 = 0 := by
    simp [cutF, extUc, hUc0.le]
  have hF0 : ∀ i, cutF c V (f i) 0 = 0 := fun i => by
    simp [cutF, extUc, hUc0.le, (hf i).1]
  have hG2u : cutF c V (fun u => (u : ℂ) ^ 2) u0 = ((u0 ^ 2 : ℝ) : ℂ) := by
    simp [cutF, extUc, hu0Uc, hχu0]
  have hG1u : cutF c V (fun u => (u : ℂ)) u0 = (u0 : ℂ) := by
    simp [cutF, extUc, hu0Uc, hχu0]
  -- pieces
  have hpiece : ∀ i, MidWJ.WJ u0 (2 ^ (pcsP i - 1) * (Ccut * B i) * Kp) (pcsP i - 1)
      (MidWJ.modelRem u0 (cutF c V (f i)) (cutF c V (fun u => (u : ℂ) ^ 2))
        (cutF c V (fun u => (u : ℂ)))) := fun i => by
    have := MidWJ.piece_model (u0 := u0) (hcls i) (pcsP_ge i) (by simp [hF0 i]) hG2 hG20 hG1 hG10 hu01
    simpa [hKp, mul_assoc] using this
  have hmono : ∀ i, MidWJ.WJ u0 (2 ^ (pcsP i - 1) * (Ccut * B i) * Kp * u0 ^ ((pcsP i - 1) - 7)) 7
      (MidWJ.modelRem u0 (cutF c V (f i)) (cutF c V (fun u => (u : ℂ) ^ 2))
        (cutF c V (fun u => (u : ℂ)))) := fun i =>
    (hpiece i).mono_q hu0pos (by linarith [pcsP_le i])
  -- sum of the seven pieces
  have hsum : MidWJ.WJ u0 (∑ i, 2 ^ (pcsP i - 1) * (Ccut * B i) * Kp * u0 ^ ((pcsP i - 1) - 7)) 7
      (cutRem c v V f) := by
    have h0 := hmono 0
    have h1 := hmono 1
    have h2 := hmono 2
    have h3 := hmono 3
    have h4 := hmono 4
    have h5 := hmono 5
    have h6 := hmono 6
    have hall := ((((((h0.add h1).add h2).add h3).add h4).add h5).add h6)
    have hfun : cutRem c v V f = fun u => ∑ i, MidWJ.modelRem u0 (cutF c V (f i))
        (cutF c V (fun u => (u : ℂ) ^ 2)) (cutF c V (fun u => (u : ℂ))) u := by
      funext u
      exact modelRem_sum7 u0 (fun i => cutF c V (f i)) _ _ u
    rw [hfun]
    simp only [Fin.sum_univ_seven]
    exact hall
  have hEnn : 0 ≤ ∑ i, 2 ^ (pcsP i - 1) * (Ccut * B i) * Kp * u0 ^ ((pcsP i - 1) - 7) :=
    Finset.sum_nonneg fun i _ => by
      have := hB i
      positivity
  have hA0 : cutRem c v V f u0 = 0 := by
    unfold cutRem
    exact MidWJ.modelRem_u0 hu0pos hG2u hG1u
  have hAU : ∀ u : ℝ, 2.95 * c ^ ((1 : ℝ) / 12) ≤ u → cutRem c v V f u = 0 := by
    intro u hu
    have hz : ∀ g : ℝ → ℂ, (∀ x, x ∈ Icc (2.95 * c ^ ((1 : ℝ) / 12)) (fctUc c) →
        ((fctInnerChi outerChiIn c V x : ℝ) : ℂ) * g x = 0) → cutF c V g u = 0 := by
      intro g hg
      unfold cutF extUc
      by_cases hle : u ≤ fctUc c
      · simp only [hle, ↓reduceIte]; exact hg u ⟨hu, hle⟩
      · simp [hle]
    have hχ0 : ∀ g : ℝ → ℂ, cutF c V g u = 0 := fun g => hz g (fun x hx => by
      rw [hχz x hx]; simp)
    unfold cutRem MidWJ.modelRem
    simp [hχ0]
  obtain ⟨hlim, hbd⟩ := hCN (v := v) (E := ∑ i, 2 ^ (pcsP i - 1) * (Ccut * B i) * Kp *
      u0 ^ ((pcsP i - 1) - 7)) (U := 2.95 * c ^ ((1 : ℝ) / 12)) (A := cutRem c v V f)
    hv hEnn hU hsum hA0 hAU
  refine ⟨hlim, hbd.trans ?_⟩
  have hE_le : (∑ i, 2 ^ (pcsP i - 1) * (Ccut * B i) * Kp * u0 ^ ((pcsP i - 1) - 7)) ≤
      2 ^ 7 * Ccut * Kp * ∑ i, B i * u0 ^ (pcsP i - 8) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 : (2 : ℝ) ^ (pcsP i - 1) ≤ 2 ^ (7 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [pcsP_le i])
    have h27 : (2 : ℝ) ^ (7 : ℝ) = 2 ^ 7 := by norm_num
    rw [h27] at h2
    have e : (pcsP i - 1) - 7 = pcsP i - 8 := by ring
    rw [e]
    have hb := hB i
    have hp : 0 ≤ u0 ^ (pcsP i - 8) := (Real.rpow_pos_of_pos hu0pos _).le
    calc 2 ^ (pcsP i - 1) * (Ccut * B i) * Kp * u0 ^ (pcsP i - 8)
        = (2 ^ (pcsP i - 1)) * (Ccut * Kp * (B i * u0 ^ (pcsP i - 8))) := by ring
      _ ≤ (2 ^ 7) * (Ccut * Kp * (B i * u0 ^ (pcsP i - 8))) := by gcongr
      _ = _ := by ring
  have hu4 : 0 ≤ u0 ^ (7 - 3 : ℝ) + (2.95 * c ^ ((1 : ℝ) / 12) + 1) ^ (7 - 15 / 2 : ℝ) := by positivity
  have e43 : (7 : ℝ) - 3 = 4 := by norm_num
  have e12 : (7 : ℝ) - 15 / 2 = -(1 / 2) := by norm_num
  rw [e43, e12] at hbd ⊢
  calc CN * (∑ i, 2 ^ (pcsP i - 1) * (Ccut * B i) * Kp * u0 ^ ((pcsP i - 1) - 7)) *
        (u0 ^ (4 : ℝ) + (2.95 * c ^ ((1 : ℝ) / 12) + 1) ^ (-(1 / 2 : ℝ)))
      ≤ CN * (2 ^ 7 * Ccut * Kp * ∑ i, B i * u0 ^ (pcsP i - 8)) *
        (u0 ^ (4 : ℝ) + (2.95 * c ^ ((1 : ℝ) / 12) + 1) ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = _ := by ring

/-- info: 'FormalResearch.SignUncertainty.MidPieces.mid_cut_newton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_cut_newton

end MidPieces
end FormalResearch.SignUncertainty
