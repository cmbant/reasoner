module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCombData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final

/-!
# FIVE-U package E2, part 1: the explicit logarithm of a generic comb

For sites `s_j ≥ 0` with `∑ e^{-π s_j} < ∞`, widths `|e_j| ≤ 1/8` and a first site `c_1 ≥ 0`, the explicit series
`combLog = iπ + φ_{c_1} + ∑_j (φ_{s_j + i e_j} + φ_{s_j - i e_j})` (`φ_ζ = phiZeta ζ`) is a holomorphic logarithm of
`T_{c_1} ∏_j T_{s_j + i e_j} T_{s_j - i e_j}` on the band `{|Im b - 1/2| < 1/8}` (it is the same series as in Paper I's
`logRefComb`, for an arbitrary comb).  It takes the value `iπ` at `i/2` and has real part `0` on `E_+`.
Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Design

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE2

/-- The explicit logarithm of a comb with first site `c_1`, pair sites `s j`, pair widths `e j`. -/
noncomputable def combLog (c1 : ℝ) (s e : ℕ → ℝ) (b : ℂ) : ℂ :=
  (π : ℂ) * Complex.I + phiZeta (c1 : ℂ) b +
    ∑' j : ℕ, (phiZeta ((s j : ℂ) + (e j : ℂ) * Complex.I) b + phiZeta ((s j : ℂ) - (e j : ℂ) * Complex.I) b)

lemma mem_combZ_add {x y : ℝ} (hx : 0 ≤ x) (hy : |y| ≤ 1 / 8) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ combZ := ⟨by simpa using hx, by simpa using hy⟩

lemma mem_combZ_sub {x y : ℝ} (hx : 0 ≤ x) (hy : |y| ≤ 1 / 8) :
    (x : ℂ) - (y : ℂ) * Complex.I ∈ combZ := ⟨by simpa using hx, by simpa using hy⟩

lemma mem_combZ_real {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) ∈ combZ := ⟨by simpa using hx, by simp⟩

lemma band_sub_combN {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8) : b ∈ combN :=
  (hb.trans (by norm_num : (1 / 8 : ℝ) < 1 / 4)).le

lemma band_sub_combNOpen {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8) : b ∈ combNOpen :=
  hb.trans (by norm_num : (1 / 8 : ℝ) < 9 / 32)

/-- The constant of `norm_phiZeta_le`, in the form `‖φ_ζ(b)‖ ≤ C e^{π|Re b|} e^{-π Re ζ}`. -/
lemma norm_phiZeta_le' : ∃ C > 0, ∀ {ζ b : ℂ}, b ∈ combN → ζ ∈ combZ →
    ‖phiZeta ζ b‖ ≤ C * Real.exp (π * |b.re|) * Real.exp (-(π * ζ.re)) := by
  obtain ⟨C, hC, h⟩ := norm_phiZeta_le
  refine ⟨C, hC, fun {ζ b} hb hζ => ?_⟩
  refine (h hb hζ).trans ?_
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

section generic

variable {c1 : ℝ} {s e : ℕ → ℝ}

lemma pairTerm_bound (hs : ∀ j, 0 ≤ s j) (he : ∀ j, |e j| ≤ 1 / 8) :
    ∃ C > 0, ∀ {b : ℂ}, b ∈ combN → ∀ j : ℕ,
      ‖phiZeta ((s j : ℂ) + (e j : ℂ) * Complex.I) b + phiZeta ((s j : ℂ) - (e j : ℂ) * Complex.I) b‖ ≤
        C * Real.exp (π * |b.re|) * Real.exp (-(π * s j)) := by
  obtain ⟨C, hC, h⟩ := norm_phiZeta_le'
  refine ⟨2 * C, by positivity, fun {b} hb j => ?_⟩
  have h1 := h hb (mem_combZ_add (hs j) (he j))
  have h2 := h hb (mem_combZ_sub (hs j) (he j))
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero,
    Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_re, sub_zero] at h1 h2
  calc _ ≤ ‖phiZeta _ b‖ + ‖phiZeta _ b‖ := norm_add_le _ _
    _ ≤ _ := by linarith only [h1, h2]

lemma summable_pairTerm (hs : ∀ j, 0 ≤ s j) (he : ∀ j, |e j| ≤ 1 / 8)
    (hsum : Summable fun j => Real.exp (-(π * s j))) {b : ℂ} (hb : b ∈ combN) :
    Summable fun j : ℕ => (phiZeta ((s j : ℂ) + (e j : ℂ) * Complex.I) b +
      phiZeta ((s j : ℂ) - (e j : ℂ) * Complex.I) b) := by
  obtain ⟨C, hC, h⟩ := pairTerm_bound hs he
  exact Summable.of_norm_bounded
    (hsum.mul_left (C * Real.exp (π * |b.re|))) fun j => by
      have := h hb j
      calc _ ≤ _ := this
        _ = _ := by ring

/-- `exp (combLog) = T_{c_1} ∏ pairT` on `N`. -/
theorem exp_combLog (hc1 : 0 ≤ c1) (hs : ∀ j, 0 ≤ s j) (he : ∀ j, |e j| ≤ 1 / 8)
    (hsum : Summable fun j => Real.exp (-(π * s j))) {b : ℂ} (hb : b ∈ combN) :
    Complex.exp (combLog c1 s e b) = blaschkeT (c1 : ℂ) b * ∏' j : ℕ, pairT (s j) (e j) b := by
  have hterm := summable_pairTerm hs he hsum hb
  have hexp_tsum : Complex.exp (∑' j : ℕ, (phiZeta ((s j : ℂ) + (e j : ℂ) * Complex.I) b +
      phiZeta ((s j : ℂ) - (e j : ℂ) * Complex.I) b)) = ∏' j : ℕ, pairT (s j) (e j) b := by
    rw [← hterm.hasSum.cexp.tprod_eq]
    refine tprod_congr fun j => ?_
    dsimp only [Function.comp_apply]
    rw [Complex.exp_add, cexp_phiZeta hb (mem_combZ_add (hs j) (he j)),
      cexp_phiZeta hb (mem_combZ_sub (hs j) (he j)), neg_mul_neg]
    rfl
  unfold combLog
  rw [Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, cexp_phiZeta hb (mem_combZ_real hc1),
    hexp_tsum]
  ring

/-- Holomorphy of `combLog` on the band. -/
theorem differentiableOn_combLog (hc1 : 0 ≤ c1) (hs : ∀ j, 0 ≤ s j) (he : ∀ j, |e j| ≤ 1 / 8)
    (hsum : Summable fun j => Real.exp (-(π * s j))) :
    DifferentiableOn ℂ (combLog c1 s e) {b : ℂ | |b.im - 1 / 2| < 1 / 8} := by
  have hphi : ∀ ζ : ℂ, ζ ∈ combZOpen → DifferentiableOn ℂ (fun b => phiZeta ζ b)
      {b : ℂ | |b.im - 1 / 2| < 1 / 8} := fun ζ hζ b hb =>
    (hasDerivAt_phiZeta_b (band_sub_combNOpen hb) hζ).differentiableAt.differentiableWithinAt
  have hz0 : ∀ x y : ℝ, 0 ≤ x → |y| ≤ 1 / 8 → ((x : ℂ) + (y : ℂ) * Complex.I) ∈ combZOpen ∧
      ((x : ℂ) - (y : ℂ) * Complex.I) ∈ combZOpen := by
    intro x y hx hy
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
        mul_zero, Complex.I_im, mul_one, sub_self, add_zero]; linarith
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_add]
      simpa using lt_of_le_of_lt hy (by norm_num : (1 / 8 : ℝ) < 5 / 32)
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
        mul_zero, Complex.I_im, mul_one, sub_self, sub_zero]; linarith
    · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_sub, abs_neg]
      simpa using lt_of_le_of_lt hy (by norm_num : (1 / 8 : ℝ) < 5 / 32)
  have hz1 : (c1 : ℂ) ∈ combZOpen := by
    have := hz0 c1 0 hc1 (by simp)
    simpa using this.1
  intro b₀ hb₀
  -- local uniform summability on the open set `{|Im b - 1/2| < 1/8, |Re b| < R}`
  set R : ℝ := |b₀.re| + 1 with hR
  set U : Set ℂ := {b : ℂ | |b.im - 1 / 2| < 1 / 8} ∩ {b : ℂ | |b.re| < R} with hU
  have hUo : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
    · exact isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hb₀U : b₀ ∈ U := ⟨hb₀, by simp [hR]⟩
  obtain ⟨C, hC, hbd⟩ := pairTerm_bound hs he
  have hdiffU : DifferentiableOn ℂ (fun b => ∑' j : ℕ, (phiZeta ((s j : ℂ) + (e j : ℂ) * Complex.I) b +
      phiZeta ((s j : ℂ) - (e j : ℂ) * Complex.I) b)) U := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun j => C * Real.exp (π * R) * Real.exp (-(π * s j)))
      (hsum.mul_left _) (fun j => ?_) hUo (fun j b hb => ?_)
    · exact ((hphi _ (hz0 _ _ (hs j) (he j)).1).add (hphi _ (hz0 _ _ (hs j) (he j)).2)).mono
        Set.inter_subset_left
    · have h1 := hbd (band_sub_combN hb.1) j
      have h4 : Real.exp (π * |b.re|) ≤ Real.exp (π * R) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb.2.le Real.pi_pos.le)
      have h3 : C * Real.exp (π * |b.re|) ≤ C * Real.exp (π * R) := mul_le_mul_of_nonneg_left h4 hC.le
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
  have h2 := hdiffU.differentiableAt (hUo.mem_nhds hb₀U)
  have hband : IsOpen {b : ℂ | |b.im - 1 / 2| < 1 / 8} :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have h1 : DifferentiableAt ℂ (fun b => phiZeta (c1 : ℂ) b) b₀ :=
    (hphi _ hz1).differentiableAt (hband.mem_nhds hb₀)
  have hd : DifferentiableAt ℂ (combLog c1 s e) b₀ := by
    unfold combLog
    exact DifferentiableAt.add (DifferentiableAt.const_add _ h1) h2
  exact hd.differentiableWithinAt

theorem combLog_half_I (c1 : ℝ) (s e : ℕ → ℝ) : combLog c1 s e (Complex.I / 2) = π * Complex.I := by
  unfold combLog
  simp only [phiZeta_half_I, add_zero, tsum_zero]

/-- `Re combLog = 0` on `E_+`. -/
theorem re_combLog_of_im_half (hc1 : 0 ≤ c1) (hs : ∀ j, 0 ≤ s j) (he : ∀ j, |e j| ≤ 1 / 8)
    (hsum : Summable fun j => Real.exp (-(π * s j))) {b : ℂ} (hb_im : b.im = 1 / 2) :
    (combLog c1 s e b).re = 0 := by
  have hb : b ∈ combN := by change |b.im - 1 / 2| ≤ 1 / 4; rw [hb_im]; norm_num
  have hterm := summable_pairTerm hs he hsum hb
  have hre_pair : ∀ j : ℕ, (phiZeta ((s j : ℂ) + (e j : ℂ) * Complex.I) b +
      phiZeta ((s j : ℂ) - (e j : ℂ) * Complex.I) b).re = 0 := by
    intro j
    have hexp : Real.exp (phiZeta ((s j : ℂ) + (e j : ℂ) * Complex.I) b +
        phiZeta ((s j : ℂ) - (e j : ℂ) * Complex.I) b).re = 1 := by
      rw [← Complex.norm_exp, Complex.exp_add, cexp_phiZeta hb (mem_combZ_add (hs j) (he j)),
        cexp_phiZeta hb (mem_combZ_sub (hs j) (he j)), neg_mul_neg]
      exact norm_pair_blaschkeT_eq_one (s j) (e j) ((he j).trans (by norm_num))
        (by rw [hb_im, abs_of_pos (by norm_num)])
    rwa [Real.exp_eq_one_iff] at hexp
  unfold combLog
  rw [Complex.add_re, Complex.add_re]
  have h1 : ((π : ℂ) * Complex.I).re = 0 := by simp
  have h2 : (phiZeta (c1 : ℂ) b).re = 0 := by
    have hexp : Real.exp (phiZeta (c1 : ℂ) b).re = 1 := by
      rw [← Complex.norm_exp, cexp_phiZeta hb (mem_combZ_real hc1), norm_neg]
      exact norm_blaschkeT_real_eq_one c1 (by rw [hb_im, abs_of_pos (by norm_num)])
    rwa [Real.exp_eq_one_iff] at hexp
  have h3 : (∑' j : ℕ, (phiZeta ((s j : ℂ) + (e j : ℂ) * Complex.I) b +
      phiZeta ((s j : ℂ) - (e j : ℂ) * Complex.I) b)).re = 0 := by
    rw [← Complex.reCLM_apply, ContinuousLinearMap.map_tsum Complex.reCLM hterm]
    simp only [Complex.reCLM_apply, hre_pair, tsum_zero]
  rw [h1, h2, h3]; ring

end generic

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
