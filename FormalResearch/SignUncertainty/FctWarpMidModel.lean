/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidAiry
public import FormalResearch.SignUncertainty.FctWarpInnerInts
public import FormalResearch.SignUncertainty.FctInnerSymbolsMono

/-!
# Middle band: Airy-energy lower bound for the cut-off Bleistein model (`fct:warp-mid`)

Leaf module for `fct:warp-asymp` (2).  For the quadratic Bleistein model
`M₀(u) = 1 + α₁ (2^{-4/3} c^{-2/3} u²) + i γ₁ (2^{-2/3} c^{-1/3} u)` and the inner cutoff `chiExt c V`
(with `1 - chiExt` in `𝒮^{20}`, vanishing on `[0, u_*]`, `u_* ≥ 2.1 √v`):

* `midPoly_cls`: `M₀ ∈ 𝒮^2` with an explicit constant;
* `mid_model_lower`: `Re 𝒮_{-v}[chiExt · M₀] ≥ 2π^{3/2}(½ Ai(-v)² + (c_A P/2 - C_A(E₁ + |γ₁ b|)/2) v^{-1/2})
  - C_tail · B · u_*^{-3/2}`, from the exact Bleistein identity and Airy-energy bound
  (`FctWarpMidAiry`), and `mid_abel_tail_ibp` (`n = 8`, `p = 22`) for the cutoff tail.  `C_tail` is absolute.

Class: proved.  The hypotheses on `α₁ b²` (`-α₁ b² ≥ P - E₁`, ...) are the inputs established for the
concrete `winMuMix` in the coefficient step.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctSymA FormalResearch.Special

namespace FormalResearch.SignUncertainty

/-! ### 1. Monomials and the model polynomial in `𝒮^p` with `n = 8` -/

lemma powSymN (n k : ℕ) : FctSymCls n (k : ℝ) (Nat.factorial k : ℝ) (fun u => (u : ℂ) ^ k) := by
  have hpow : ContDiff ℝ ∞ (fun u : ℝ => (u : ℂ) ^ k) :=
    (Complex.ofRealCLM.contDiff (n := ∞)).pow k
  refine ⟨(hpow.of_le (by exact_mod_cast le_top)).contDiffOn, fun r hr u hu => ?_⟩
  have hu0 : 0 ≤ u := hu
  have hf : ContDiffAt ℝ r (fun u : ℝ => (u : ℂ) ^ k) u := hpow.contDiffAt.of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hf hu]
  have e : (fun u : ℝ => (u : ℂ) ^ k) = fun u => (((u ^ k : ℝ)) : ℂ) := by funext u; simp
  have hg : ContDiffAt ℝ r (fun u : ℝ => u ^ k) u :=
    (contDiff_id.pow k).contDiffAt.of_le (by exact_mod_cast le_top)
  rw [e, norm_iteratedDeriv_ofReal (fun u => u ^ k) r u hg, iteratedDeriv_pow]
  have hpos : 0 < (1 + u) ^ ((k : ℝ) - r) := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases Nat.lt_or_ge k r with hlt | hge
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 hlt]; simp; positivity
  · have hd : k.descFactorial r ≤ Nat.factorial k := by
      calc k.descFactorial r = 1 * k.descFactorial r := (one_mul _).symm
        _ ≤ (k - r).factorial * k.descFactorial r := Nat.mul_le_mul_right _ (Nat.factorial_pos _)
        _ = Nat.factorial k := Nat.factorial_mul_descFactorial hge
    have h1 : ((k.descFactorial r : ℕ) : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast hd
    have h2 : u ^ (k - r) ≤ (1 + u) ^ ((k : ℝ) - r) := by
      rw [show ((k : ℝ) - r) = ((k - r : ℕ) : ℝ) by rw [Nat.cast_sub hge], Real.rpow_natCast]
      exact pow_le_pow_left₀ hu0 (by linarith) _
    exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- The quadratic model polynomial `1 + a u² + g u`. -/
noncomputable def midPoly (a g : ℂ) : ℝ → ℂ := fun u => 1 + a * (u : ℂ) ^ 2 + g * (u : ℂ)

lemma midPoly_cls (a g : ℂ) :
    FctSymCls 8 2 (1 + ‖a‖ * 2 + ‖g‖) (midPoly a g) := by
  have hDi := uniqueDiffOn_Ici (0 : ℝ)
  have hsub : (Ici (0 : ℝ)) ⊆ Ici 0 := Subset.rfl
  have h0 : FctSymCls 8 2 1 (fun _ => (1 : ℂ)) := by
    have := (powSymN 8 0).mono_p hsub (by norm_num) (by norm_num : ((0 : ℕ) : ℝ) ≤ 2)
    simpa using this
  have h2 : FctSymCls 8 2 (‖a‖ * 2) (fun u => a * (u : ℂ) ^ 2) := by
    have := (powSymN 8 2).const_mul hDi a
    simpa using this
  have h1 : FctSymCls 8 2 ‖g‖ (fun u => g * (u : ℂ)) := by
    have := ((powSymN 8 1).mono_p hsub (by norm_num) (by norm_num : ((1 : ℕ) : ℝ) ≤ 2)).const_mul hDi g
    simpa using this
  have := (h0.add hDi h2).add hDi h1
  exact this

lemma midPoly_limit (a g : ℂ) (û : ℝ) :
    FctSLimit û (midPoly a g) (gk û 0 + a * gk û 2 + g * gk û 1) := by
  have hDi := uniqueDiffOn_Ici (0 : ℝ)
  have h0 : FctSLimit û (fun _ => (1 : ℂ)) (gk û 0) := by simpa using gk_limit 0 û
  have h2 : FctSLimit û (fun u => a * (u : ℂ) ^ 2) (a * gk û 2) := fctSLimit_const_mul a (gk_limit 2 û)
  have h1 : FctSLimit û (fun u => g * (u : ℂ)) (g * gk û 1) := by
    simpa using fctSLimit_const_mul g (gk_limit 1 û)
  have c0 : FctSymCls 8 2 1 (fun _ => (1 : ℂ)) := by
    have := (powSymN 8 0).mono_p Subset.rfl (by norm_num) (by norm_num : ((0 : ℕ) : ℝ) ≤ 2)
    simpa using this
  have c2 : FctSymCls 8 2 (‖a‖ * 2) (fun u => a * (u : ℂ) ^ 2) := by
    have := (powSymN 8 2).const_mul hDi a
    simpa using this
  have c1 : FctSymCls 8 2 ‖g‖ (fun u => g * (u : ℂ)) := by
    have := ((powSymN 8 1).mono_p Subset.rfl (by norm_num) (by norm_num : ((1 : ℕ) : ℝ) ≤ 2)).const_mul hDi g
    simpa using this
  have s02 := fctSLimit_add (by norm_num) (by positivity) c0 c2 h0 h2
  have c02 := c0.add hDi c2
  exact fctSLimit_add (by positivity) (by positivity) c02 c1 s02 h1

/-! ### 2. The lower bound -/

theorem mid_model_lower_at :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ {cA CA c v b α₁ γ₁ P E₁ Bχ U : ℝ} {V : ℝ → ℝ},
      0 < c → 100 ≤ v → 0 < b → v = 2 ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * b ^ 2 →
      0 < cA → (cA * Real.sqrt v ≤ v * airyAi (-v) ^ 2 + airyAi' (-v) ^ 2 ∧
        v * airyAi (-v) ^ 2 + airyAi' (-v) ^ 2 ≤ CA * Real.sqrt v) →
      P - E₁ ≤ -(α₁ * b ^ 2) → -(1 / 2 : ℝ) ≤ α₁ * b ^ 2 → P ≤ 1 / 2 → 0 ≤ P → 0 ≤ E₁ →
      2.1 * Real.sqrt v ≤ U → 0 ≤ Bχ →
      FctSymCls 8 20 Bχ (fun u => 1 - chiExt c V u) →
      (∀ u ∈ Icc 0 U, (1 : ℂ) - chiExt c V u = 0) →
      2 * π ^ (3 / 2 : ℝ) * (1 / 2 * airyAi (-v) ^ 2 +
          (cA / 2 * P - CA / 2 * (E₁ + |γ₁ * b|)) * v ^ (-(1 / 2 : ℝ))) -
        Ct * (2 ^ 8 * Bχ * (1 + ‖((α₁ * (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)‖ * 2 +
          ‖Complex.I * ((γ₁ * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)‖)) *
          U ^ (22 + 1 / 2 - 3 * (8 : ℕ) : ℝ) ≤
        (fctS (-v) (fun u => chiExt c V u * midPoly
          ((α₁ * (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)
          (Complex.I * ((γ₁ * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)) u)).re := by
  obtain ⟨Ct, hCt0, hCt⟩ := mid_abel_tail_ibp 8 22 (by norm_num)
  refine ⟨Ct, hCt0, ?_⟩
  intro cA CA c v b α₁ γ₁ P E₁ Bχ U V hc hv hb hvb hcA hE hα_lo hα_ge hP_hi hP_nn hE_nn hU hBχ hχ hχ0
  set a : ℂ := ((α₁ * (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) with ha
  set g : ℂ := Complex.I * ((γ₁ * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) with hg
  have hDi := uniqueDiffOn_Ici (0 : ℝ)
  have hBM : 0 ≤ 1 + ‖a‖ * 2 + ‖g‖ := by positivity
  have hM0 := midPoly_cls a g
  have hprod : FctSymCls 8 22 (2 ^ 8 * Bχ * (1 + ‖a‖ * 2 + ‖g‖))
      (fun u => (1 - chiExt c V u) * midPoly a g u) := by
    have := FctSymClsOn.mul (D := Ici (0 : ℝ)) Subset.rfl hDi hχ hM0
    rw [show (20 : ℝ) + 2 = 22 by norm_num] at this
    exact this
  have hzero : ∀ u ∈ Icc 0 U, (fun u => (1 - chiExt c V u) * midPoly a g u) u = 0 := by
    intro u hu
    simp only [hχ0 u hu, zero_mul]
  have hBt : 0 ≤ 2 ^ 8 * Bχ * (1 + ‖a‖ * 2 + ‖g‖) := by positivity
  obtain ⟨⟨Lt, hLt⟩, hnorm⟩ := hCt v U _ _ hv hU hBt hprod hzero
  have hlim := midPoly_limit a g (-v)
  have hsub := fctSLimit_sub hBM hBt hM0 hprod hlim hLt
  have hfun : (fun u => chiExt c V u * midPoly a g u) =
      fun u => midPoly a g u - (1 - chiExt c V u) * midPoly a g u := funext fun u => by ring
  rw [hfun, hsub.fctS_eq]
  have hLt' : fctS (-v) (fun u => (1 - chiExt c V u) * midPoly a g u) = Lt := hLt.fctS_eq
  have hnorm' : ‖Lt‖ ≤ Ct * (2 ^ 8 * Bχ * (1 + ‖a‖ * 2 + ‖g‖)) * U ^ (22 + 1 / 2 - 3 * (8 : ℕ) : ℝ) := by
    rw [← hLt']; simpa [mul_assoc] using hnorm
  have hv0 : 0 < v := by linarith
  have hM0val : (gk (-v) 0 + a * gk (-v) 2 + g * gk (-v) 1).re =
      2 * π ^ (3 / 2 : ℝ) * ((1 + α₁ * b ^ 2 / 2) * airyAi (-v) ^ 2 +
        (-α₁ * b ^ 2 / (2 * v)) * airyAi' (-v) ^ 2 -
        (γ₁ * b / Real.sqrt v) * (airyAi (-v) * airyAi' (-v))) := by
    have := bleistein_airy_energy_id (c := c) (v := v) (b := b) (α₁ := α₁) (γ₁ := γ₁) hc hv0 hb hvb
    rw [ha, hg]
    simpa [gk, mul_assoc] using this
  have hlow := bleistein_airy_energy_lower (cA := cA) (CA := CA) (v := v) (α₁ := α₁) (γ₁ := γ₁)
    (b := b) (P := P) (E₁ := E₁) hcA hE (by linarith) hα_lo hα_ge hP_hi hP_nn hE_nn
  have hpi : 0 < 2 * π ^ (3 / 2 : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hlow hpi.le
  rw [Complex.sub_re]
  have hre : Lt.re ≤ ‖Lt‖ := Complex.re_le_norm Lt
  linarith [hM0val, h1, hnorm', hre]

/-- info: 'FormalResearch.SignUncertainty.mid_model_lower_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_model_lower_at

/-- `mid_model_lower` with the plateau point `u_* = fctUstar c`. -/
theorem mid_model_lower :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ {cA CA c v b α₁ γ₁ P E₁ Bχ : ℝ} {V : ℝ → ℝ},
      0 < c → 100 ≤ v → 0 < b → v = 2 ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * b ^ 2 →
      0 < cA → (cA * Real.sqrt v ≤ v * airyAi (-v) ^ 2 + airyAi' (-v) ^ 2 ∧
        v * airyAi (-v) ^ 2 + airyAi' (-v) ^ 2 ≤ CA * Real.sqrt v) →
      P - E₁ ≤ -(α₁ * b ^ 2) → -(1 / 2 : ℝ) ≤ α₁ * b ^ 2 → P ≤ 1 / 2 → 0 ≤ P → 0 ≤ E₁ →
      2.1 * Real.sqrt v ≤ fctUstar c → 0 ≤ Bχ →
      FctSymCls 8 20 Bχ (fun u => 1 - chiExt c V u) →
      (∀ u ∈ Icc 0 (fctUstar c), (1 : ℂ) - chiExt c V u = 0) →
      2 * π ^ (3 / 2 : ℝ) * (1 / 2 * airyAi (-v) ^ 2 +
          (cA / 2 * P - CA / 2 * (E₁ + |γ₁ * b|)) * v ^ (-(1 / 2 : ℝ))) -
        Ct * (2 ^ 8 * Bχ * (1 + ‖((α₁ * (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)‖ * 2 +
          ‖Complex.I * ((γ₁ * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)‖)) *
          fctUstar c ^ (22 + 1 / 2 - 3 * (8 : ℕ) : ℝ) ≤
        (fctS (-v) (fun u => chiExt c V u * midPoly
          ((α₁ * (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)
          (Complex.I * ((γ₁ * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)) u)).re := by
  obtain ⟨Ct, hCt0, hCt⟩ := mid_model_lower_at
  exact ⟨Ct, hCt0, fun {cA CA c v b α₁ γ₁ P E₁ Bχ V} => hCt (U := fctUstar c)⟩

/-- info: 'FormalResearch.SignUncertainty.mid_model_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_model_lower

end FormalResearch.SignUncertainty
