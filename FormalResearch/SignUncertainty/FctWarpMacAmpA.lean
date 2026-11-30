/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacThetaSharp
public import FormalResearch.SignUncertainty.FctWarpMacMQuad
public import FormalResearch.SignUncertainty.FctWarpFarEndA
public import FormalResearch.SignUncertainty.FctWarpOuterPhase

/-!
# Macroscopic band `fct:warp-asymp` (3): sharp bounds for the exponential factor of the amplitude

The edge amplitude is `exp(binetDiff c (iτ) + v(τ)) · warpAmpScal(τ) · (1 - L₁ φ_kill/m)`.

* `v_sharp`: the compensator `v = vTotal` satisfies `|v^{(k)}(t)| ≤ M_k τ₁² t^{-k}` for every `t > 0` (inner pieces are `O(τ₁^{2-k})` by
  `fct:v-derivs`; `v` vanishes for `t ≥ 10 τ₁`), `τ₁ = c^{-1/4}`;
* `binetImag_sharp`: `g(τ) = binetDiff c (iτ)` satisfies `‖g^{(k)}(τ)‖ ≤ k!/(12c)` for `k ≥ 1` (the existing
  `binetImag_edge_bounds` drops the factor `c⁻¹`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- **Sharp bound for the total compensator** (see the module docstring). -/
lemma v_sharp : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ {K4 c α : ℝ}, 1 ≤ K4 → 0 < c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
    ∀ k : ℕ, ∀ t : ℝ, 0 < t →
      |iteratedDeriv k (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ)))) t| ≤
        M k * (c ^ (-(1 / 4 : ℝ))) ^ 2 * (t ^ k)⁻¹ := by
  obtain ⟨hτpos, hτ20, Cv0b, Cv0m, Cva, Cv1b, Cv1m, Cth0b, Cth0m, Ctha, Cth1b, Cth1m,
    CL0b, CL0m, CLa, CL1b, CL1m, C_tail, C_int, hCv, hCth, hCL, hCt, hmain⟩ :=
    (fct_comp_D_part1 StripKernelChoice.star).choose_spec
  refine ⟨fun k => 10 ^ k * (Cv0b k + Cv0m k + Cva k + Cv1b k + Cv1m k), fun k => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hCv k
    have : 0 ≤ Cv0b k + Cv0m k + Cva k + Cv1b k + Cv1m k := by linarith only [h1, h2, h3, h4, h5]
    positivity
  intro K4 c α hK4 hc hτD hK4τ hα k t ht
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc _
  have hτ₁1 : τ₁ ≤ 1 := by linarith only [hτD, hτ20]
  have hcτ : τ₁ ^ 4 * c = 1 := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num [Real.rpow_neg_one]
    exact inv_mul_cancel₀ hc.ne'
  have hcinv : c⁻¹ = τ₁ ^ 4 := (eq_inv_of_mul_eq_one_left hcτ).symm
  have hK4nn : 0 ≤ K4 := by linarith only [hK4]
  have hmain' := hmain hK4 hc hτ₁ hτD hcτ hα
  obtain ⟨⟨hcd_b0, hcd_m0, hcd_a, hcd_b1, hcd_m1, hcd_v⟩, -, -,
    ⟨_, _, _, _, _, hsupp_v, _, _, _, _, _, _, _, hts_v, _, _, _, _, _, _, _, _⟩,
    -, -, hder, -, -, -, -⟩ := hmain'
  have hcd_v0 : ContDiff ℝ (⊤ : ℕ∞) (v0 StripKernelChoice.star K4 τ₁) := hcd_b0.add (contDiff_const.mul hcd_m0)
  have hcd_v1 : ContDiff ℝ (⊤ : ℕ∞) (v1 StripKernelChoice.star K4 c τ₁) := hcd_b1.add (contDiff_const.mul hcd_m1)
  rcases lt_or_ge t (10 * τ₁) with hlt | hge
  · -- inner region: all five pieces
    have hle_top : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hcdAt : ∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiffAt ℝ k f t := fun hf => hf.contDiffAt.of_le hle_top
    have hfun : vTotal StripKernelChoice.star K4 c α τ₁ =
        ((v0Base StripKernelChoice.star τ₁ + fun s => K4 * v0Marg τ₁ s) +
          (v1Base StripKernelChoice.star c τ₁ + fun s => K4 * v1Marg c τ₁ s)) + vAlpha α τ₁ := by
      funext s; simp only [vTotal, v0, v1, Pi.add_apply]
    have cb0 := hcdAt hcd_b0
    have cm0 : ContDiffAt ℝ k (fun s => K4 * v0Marg τ₁ s) t := hcdAt (contDiff_const.mul hcd_m0)
    have cb1 := hcdAt hcd_b1
    have cm1 : ContDiffAt ℝ k (fun s => K4 * v1Marg c τ₁ s) t := hcdAt (contDiff_const.mul hcd_m1)
    have ca := hcdAt hcd_a
    have c0 : ContDiffAt ℝ k (v0Base StripKernelChoice.star τ₁ + fun s => K4 * v0Marg τ₁ s) t := cb0.add cm0
    have c1 : ContDiffAt ℝ k (v1Base StripKernelChoice.star c τ₁ + fun s => K4 * v1Marg c τ₁ s) t := cb1.add cm1
    have c01 : ContDiffAt ℝ k ((v0Base StripKernelChoice.star τ₁ + fun s => K4 * v0Marg τ₁ s) +
        (v1Base StripKernelChoice.star c τ₁ + fun s => K4 * v1Marg c τ₁ s)) t := c0.add c1
    rw [hfun, iteratedDeriv_add c01 ca, iteratedDeriv_add c0 c1, iteratedDeriv_add cb0 cm0,
      iteratedDeriv_add cb1 cm1, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    obtain ⟨hb0, hm0, ha, hb1, hm1⟩ := hder k t
    set T : ℝ := τ₁ ^ ((2 : ℤ) - k) with hT
    have hT0 : 0 < T := zpow_pos hτ₁ _
    have h4 : τ₁ ^ ((4 : ℤ) - k) = τ₁ ^ 2 * T := by
      rw [hT, show ((4 : ℤ) - k) = (2 : ℤ) + ((2 : ℤ) - k) by ring, zpow_add₀ hτ₁.ne']
      norm_num
    have hm1a : c⁻¹ * τ₁ ^ ((-1 : ℤ) - k) = τ₁ * T := by
      rw [hcinv, hT, show ((-1 : ℤ) - k) = (-3 : ℤ) + ((2 : ℤ) - k) + 0 by ring]
      rw [show ((-3 : ℤ) + ((2 : ℤ) - k) + 0) = (-1 : ℤ) + (-(k : ℤ)) by ring,
        show ((2 : ℤ) - k) = (2 : ℤ) + (-(k : ℤ)) by ring, zpow_add₀ hτ₁.ne', zpow_add₀ hτ₁.ne']
      rw [zpow_neg_one]; field_simp
    have hm1b : c⁻¹ * τ₁ ^ ((1 : ℤ) - k) = τ₁ ^ 3 * T := by
      rw [hcinv, hT, show ((1 : ℤ) - k) = (1 : ℤ) + (-(k : ℤ)) by ring,
        show ((2 : ℤ) - k) = (2 : ℤ) + (-(k : ℤ)) by ring, zpow_add₀ hτ₁.ne', zpow_add₀ hτ₁.ne']
      norm_num; ring
    have hτ2 : τ₁ ^ 2 ≤ 1 := pow_le_one₀ hτ₁.le hτ₁1
    have hτ3 : τ₁ ^ 3 ≤ 1 := pow_le_one₀ hτ₁.le hτ₁1
    have hτ5 : τ₁ ^ 5 ≤ 1 := pow_le_one₀ hτ₁.le hτ₁1
    have hK : K4 * τ₁ ^ 2 ≤ 1 := hK4τ
    have e0 := (hCv k)
    have t0 : |iteratedDeriv k (v0Base StripKernelChoice.star τ₁) t| ≤ Cv0b k * T := hb0
    have t1 : |K4 * iteratedDeriv k (v0Marg τ₁) t| ≤ Cv0m k * T := by
      rw [abs_mul, abs_of_nonneg hK4nn]
      calc K4 * |iteratedDeriv k (v0Marg τ₁) t| ≤ K4 * (Cv0m k * τ₁ ^ ((4 : ℤ) - k)) :=
            mul_le_mul_of_nonneg_left hm0 hK4nn
        _ = (K4 * τ₁ ^ 2) * (Cv0m k * T) := by rw [h4]; ring
        _ ≤ 1 * (Cv0m k * T) := mul_le_mul_of_nonneg_right hK (mul_nonneg e0.2.1 hT0.le)
        _ = _ := one_mul _
    have t2 : |iteratedDeriv k (vAlpha α τ₁) t| ≤ Cva k * T := by
      refine ha.trans ?_
      have : |α| ≤ 1 := by
        have := pow_le_one₀ hτ₁.le hτ₁1 (n := 2)
        linarith only [hα, this]
      calc Cva k * |α| * T ≤ Cva k * 1 * T := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this e0.2.2.1) hT0.le
        _ = _ := by ring
    have t3 : |iteratedDeriv k (v1Base StripKernelChoice.star c τ₁) t| ≤ Cv1b k * T := by
      refine hb1.trans ?_
      calc Cv1b k * c⁻¹ * τ₁ ^ ((-1 : ℤ) - k) = Cv1b k * (τ₁ * T) := by rw [mul_assoc, hm1a]
        _ ≤ Cv1b k * (1 * T) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ₁1 hT0.le) e0.2.2.2.1
        _ = _ := by ring
    have t4 : |K4 * iteratedDeriv k (v1Marg c τ₁) t| ≤ Cv1m k * T := by
      rw [abs_mul, abs_of_nonneg hK4nn]
      calc K4 * |iteratedDeriv k (v1Marg c τ₁) t| ≤ K4 * (Cv1m k * c⁻¹ * τ₁ ^ ((1 : ℤ) - k)) :=
            mul_le_mul_of_nonneg_left hm1 hK4nn
        _ = (K4 * τ₁ ^ 2) * (τ₁ * (Cv1m k * T)) := by rw [mul_assoc, hm1b]; ring
        _ ≤ 1 * (1 * (Cv1m k * T)) :=
            mul_le_mul hK (mul_le_mul hτ₁1 le_rfl (mul_nonneg e0.2.2.2.2 hT0.le) zero_le_one)
              (by have := e0.2.2.2.2; positivity) zero_le_one
        _ = _ := by ring
    have hsum : |iteratedDeriv k (v0Base StripKernelChoice.star τ₁) t + K4 * iteratedDeriv k (v0Marg τ₁) t +
        (iteratedDeriv k (v1Base StripKernelChoice.star c τ₁) t + K4 * iteratedDeriv k (v1Marg c τ₁) t) +
          iteratedDeriv k (vAlpha α τ₁) t| ≤
        (Cv0b k + Cv0m k + Cva k + Cv1b k + Cv1m k) * T := by
      have a1 := abs_add_le (iteratedDeriv k (v0Base StripKernelChoice.star τ₁) t + K4 * iteratedDeriv k (v0Marg τ₁) t +
        (iteratedDeriv k (v1Base StripKernelChoice.star c τ₁) t + K4 * iteratedDeriv k (v1Marg c τ₁) t))
        (iteratedDeriv k (vAlpha α τ₁) t)
      have a2 := abs_add_le (iteratedDeriv k (v0Base StripKernelChoice.star τ₁) t + K4 * iteratedDeriv k (v0Marg τ₁) t)
        (iteratedDeriv k (v1Base StripKernelChoice.star c τ₁) t + K4 * iteratedDeriv k (v1Marg c τ₁) t)
      have a3 := abs_add_le (iteratedDeriv k (v0Base StripKernelChoice.star τ₁) t) (K4 * iteratedDeriv k (v0Marg τ₁) t)
      have a4 := abs_add_le (iteratedDeriv k (v1Base StripKernelChoice.star c τ₁) t) (K4 * iteratedDeriv k (v1Marg c τ₁) t)
      linarith only [a1, a2, a3, a4, t0, t1, t2, t3, t4]
    have hTle : T ≤ 10 ^ k * τ₁ ^ 2 * (t ^ k)⁻¹ := by
      have hk : ((10 : ℝ) * τ₁) ^ k ≥ t ^ k := pow_le_pow_left₀ ht.le hlt.le k
      have hTe : T = τ₁ ^ 2 * (τ₁ ^ k)⁻¹ := by
        rw [hT, show ((2 : ℤ) - k) = (2 : ℤ) + (-(k : ℤ)) by ring, zpow_add₀ hτ₁.ne', zpow_neg, zpow_natCast]
        norm_num
      rw [hTe]
      have h1 : (τ₁ ^ k)⁻¹ ≤ 10 ^ k * (t ^ k)⁻¹ := by
        calc (τ₁ ^ k)⁻¹ = 10 ^ k * (((10 : ℝ) * τ₁) ^ k)⁻¹ := by rw [mul_pow]; field_simp
          _ ≤ 10 ^ k * (t ^ k)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos ht k) hk) (by positivity)
      calc τ₁ ^ 2 * (τ₁ ^ k)⁻¹ ≤ τ₁ ^ 2 * (10 ^ k * (t ^ k)⁻¹) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have hMk : 0 ≤ Cv0b k + Cv0m k + Cva k + Cv1b k + Cv1m k := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hCv k; linarith only [h1, h2, h3, h4, h5]
    calc _ ≤ (Cv0b k + Cv0m k + Cva k + Cv1b k + Cv1m k) * T := hsum
      _ ≤ (Cv0b k + Cv0m k + Cva k + Cv1b k + Cv1m k) * (10 ^ k * τ₁ ^ 2 * (t ^ k)⁻¹) :=
          mul_le_mul_of_nonneg_left hTle hMk
      _ = _ := by ring
  · -- outer region: `v` vanishes
    have hnot : t ∉ tsupport (vTotal StripKernelChoice.star K4 c α τ₁) := fun h => by
      have := hts_v h
      linarith only [this.2, hge]
    have hev := (notMem_tsupport_iff_eventuallyEq.mp hnot)
    rw [hev.iteratedDeriv_eq k]
    have h00 : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) t = 0 := by simp
    simp only [Pi.zero_apply] at h00 ⊢
    rw [show (0 : ℝ → ℝ) = fun _ => 0 from rfl, h00, abs_zero]
    have : 0 ≤ Cv0b k + Cv0m k + Cva k + Cv1b k + Cv1m k := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hCv k; linarith only [h1, h2, h3, h4, h5]
    positivity

/-- **An even smooth function minus its value at `0` is a symbol of weight `t²`** on `(0, 1/8]`. -/
lemma even_sub_symW {f : ℝ → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo (-1 / 4) (1 / 4)))
    (hev : ∀ t : ℝ, |t| < 1 / 4 → f (-t) = f t) :
    ∃ K : ℕ → ℝ, SymW (Ioc (0 : ℝ) (1 / 8)) (fun t => t ^ 2) K (fun t => f t - f 0) := by
  choose B hB using fun j => CtMDeriv.bdd_iter_on_compact (isOpen_Ioo (a := (-1 / 4 : ℝ)) (b := 1 / 4))
    hf (isCompact_Icc (a := (-1 / 5 : ℝ)) (b := 1 / 5))
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) j
  have hB2 : ∀ x : ℝ, |x| < 1 / 5 → |deriv (deriv f) x| ≤ B 2 := fun x hx => by
    have := hB 2 x ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using this
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by
    exact_mod_cast (show ((2 : ℕ) : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have hcd2 : ContDiffOn ℝ 2 f (Ioo (-(1 / 5 : ℝ)) (1 / 5)) :=
    (hf.of_le h2le).mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hev' : ∀ t : ℝ, |t| < 1 / 5 → f (-t) = f t := fun t ht => hev t (by linarith [ht])
  have h0 := even_sub_le hcd2 hev' hB2
  have h1 := even_deriv_le hcd2 hev' hB2
  have hBnn : ∀ j, 0 ≤ B j := fun j => (abs_nonneg _).trans (hB j 0 ⟨by norm_num, by norm_num⟩)
  have hderivc : deriv (fun t => f t - f 0) = deriv f := by
    funext t; exact deriv_sub_const _
  have hit : ∀ n : ℕ, iteratedDeriv (n + 1) (fun t => f t - f 0) = iteratedDeriv (n + 1) f := by
    intro n
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderivc]
  refine ⟨fun r => B 2 + B r, ?_⟩
  refine ⟨fun x hx => hx.1, ⟨Ioo (-1 / 4) (1 / 4), isOpen_Ioo, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    (hf.sub contDiffOn_const)⟩, fun r => add_nonneg (hBnn 2) (hBnn r), fun x hx => sq_nonneg x, ?_⟩
  intro r x hx
  have hx0 : 0 < x := hx.1
  have hx8 : x ≤ 1 / 8 := hx.2
  have hxabs : |x| < 1 / 5 := by rw [abs_of_pos hx0]; linarith
  have hx1 : x ≤ 1 := by linarith
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · interval_cases r
    · -- `r = 0`
      simp only [iteratedDeriv_zero]
      have hh := h0 x hxabs
      calc |f x - f 0| ≤ B 2 * x ^ 2 := hh
        _ ≤ (B 2 + B 0) * x ^ 2 * (x ^ 0)⁻¹ := by
          simp only [pow_zero, inv_one, mul_one]
          nlinarith [hBnn 0, sq_nonneg x]
    · -- `r = 1`
      rw [hit 0]
      simp only [zero_add, iteratedDeriv_one]
      have hh := h1 x hxabs
      rw [abs_of_pos hx0] at hh
      calc |deriv f x| ≤ B 2 * x := hh
        _ ≤ (B 2 + B 1) * x ^ 2 * (x ^ 1)⁻¹ := by
          have : x ^ 2 * (x ^ 1)⁻¹ = x := by field_simp
          rw [mul_assoc, this]
          nlinarith [hBnn 1, hx0]
    · -- `r = 2`
      rw [hit 1]
      have hh := hB 2 x ⟨by linarith, by linarith⟩
      calc |iteratedDeriv (1 + 1) f x| ≤ B 2 := hh
        _ ≤ (B 2 + B 2) * x ^ 2 * (x ^ 2)⁻¹ := by
          have : x ^ 2 * (x ^ 2)⁻¹ = 1 := by field_simp
          rw [mul_assoc, this]
          nlinarith [hBnn 2]
  · -- `r ≥ 3`
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    rw [hit n]
    have hh := hB (n + 1) x ⟨by linarith, by linarith⟩
    have hge : 1 ≤ x ^ 2 * (x ^ (n + 1))⁻¹ := by
      have e : x ^ 2 * (x ^ (n + 1))⁻¹ = (x ^ (n - 1))⁻¹ := by
        have : n + 1 = 2 + (n - 1) := by omega
        rw [this, pow_add]; field_simp
      rw [e]
      exact (one_le_inv₀ (pow_pos hx0 _)).mpr (pow_le_one₀ hx0.le hx1)
    calc |iteratedDeriv (n + 1) f x| ≤ B (n + 1) := hh
      _ ≤ B (n + 1) * (x ^ 2 * (x ^ (n + 1))⁻¹) := le_mul_of_one_le_right (hBnn _) hge
      _ ≤ (B 2 + B (n + 1)) * x ^ 2 * (x ^ (n + 1))⁻¹ := by
          have : 0 ≤ B 2 * (x ^ 2 * (x ^ (n + 1))⁻¹) := mul_nonneg (hBnn 2) (by positivity)
          nlinarith [this]


/-- `warpG - π²/12 ∈ SymW (0, 1/8] (t²)`. -/
lemma warpG_sub_symW : ∃ K : ℕ → ℝ, SymW (Ioc (0 : ℝ) (1 / 8)) (fun t => t ^ 2) K (fun t => warpG t - π ^ 2 / 12) := by
  obtain ⟨K, hK⟩ := even_sub_symW contDiffOn_warpG (fun t ht => warpG_even ht)
  refine ⟨K, ?_⟩
  simpa [warpG_zero] using hK

lemma iteratedDeriv_binetImag' {c : ℝ} (hc : 0 < c) (k : ℕ) (τ : ℝ) :
    iteratedDeriv k (fun t : ℝ => binetDiff c ((t : ℂ) * Complex.I)) τ =
      Complex.I ^ k * iteratedDeriv k (binetDiff c) ((τ : ℂ) * Complex.I) := by
  have hopen : IsOpen {ζ : ℂ | ζ.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hcd_C : ContDiffOn ℂ ⊤ (binetDiff c) {ζ : ℂ | ζ.re < 1} :=
    (binetDiff_differentiableOn hc).contDiffOn hopen
  induction k generalizing τ with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (fun t : ℝ => binetDiff c ((t : ℂ) * Complex.I)) =
        fun t : ℝ => Complex.I ^ k * iteratedDeriv k (binetDiff c) ((t : ℂ) * Complex.I) := funext ih
    rw [iteratedDeriv_succ, hfun]
    have hmem : ((τ : ℂ) * Complex.I) ∈ {ζ : ℂ | ζ.re < 1} := by simp
    have hcd_k : ContDiffOn ℂ ⊤ (iteratedDeriv k (binetDiff c)) {ζ : ℂ | ζ.re < 1} := by
      clear hmem ih hfun τ
      induction k with
      | zero => simpa using hcd_C
      | succ k ihk =>
        rw [show iteratedDeriv (k + 1) (binetDiff c) = deriv (iteratedDeriv k (binetDiff c)) by
          ext z; rw [iteratedDeriv_succ]]
        exact ihk.deriv_of_isOpen hopen (by simp)
    have hd_C : HasDerivAt (iteratedDeriv k (binetDiff c))
        (iteratedDeriv (k + 1) (binetDiff c) ((τ : ℂ) * Complex.I)) ((τ : ℂ) * Complex.I) := by
      rw [iteratedDeriv_succ]
      exact ((hcd_k.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hmem)).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const Complex.I
    have hcomp := (hd_C.scomp τ hlin).const_mul (Complex.I ^ k)
    have hcomp_deriv : deriv (fun t : ℝ => Complex.I ^ k * iteratedDeriv k (binetDiff c) ((t : ℂ) * Complex.I)) τ =
        Complex.I ^ k * (Complex.I * iteratedDeriv (k + 1) (binetDiff c) ((τ : ℂ) * Complex.I)) := by
      simpa [Function.comp, smul_eq_mul] using hcomp.deriv
    rw [hcomp_deriv, pow_succ]
    ring

/-- **Sharp bounds for the imaginary-axis Binet remainder**: `‖g^{(k)}(τ)‖ ≤ k!/(12c)` (`k ≥ 1`) and `‖g(τ)‖ ≤ τ/(12c)` for `τ ≥ 0`,
`g(τ) = binetDiff c (iτ)`. -/
lemma binetImag_sharp {c : ℝ} (hc : 1 ≤ c) :
    ContDiff ℝ ⊤ (fun t : ℝ => binetDiff c (Complex.I * (t : ℂ))) ∧
    (∀ τ : ℝ, 0 ≤ τ → ‖binetDiff c (Complex.I * (τ : ℂ))‖ ≤ τ / (12 * c)) ∧
    (∀ k, 1 ≤ k → ∀ τ : ℝ, ‖iteratedDeriv k (fun t : ℝ => binetDiff c (Complex.I * (t : ℂ))) τ‖ ≤
      (k.factorial : ℝ) / (12 * c)) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨hcd, -, -⟩ := binetImag_edge_bounds 0 hc
  refine ⟨hcd, fun τ hτ => farEnd_binet hc0 hτ, fun k hk τ => ?_⟩
  · have heq_fn : (fun t : ℝ => binetDiff c (Complex.I * (t : ℂ))) =
        fun t : ℝ => binetDiff c ((t : ℂ) * Complex.I) := by ext t; ring_nf
    rw [heq_fn, iteratedDeriv_binetImag' hc0 k τ, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    exact binetDiff_iteratedDeriv_norm_le hc0 (by simp) hk

/-- info: 'FormalResearch.SignUncertainty.warpG_sub_symW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms warpG_sub_symW

/-- info: 'FormalResearch.SignUncertainty.binetImag_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binetImag_sharp

/-- info: 'FormalResearch.SignUncertainty.v_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v_sharp

end FormalResearch.SignUncertainty
