/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacAmpD

/-!
# Macroscopic band `fct:warp-asymp` (3): the complex amplitude perturbation `W` of the saddle zone

`scaled_dev_real`: a real function `ψ` smooth on `(0, 1/4)` with `|ψ^{(j)}| ≤ θ A_j s^{-j}` on `[3s/4, 5s/4]` has a global smooth extension
`Z(y) = ψ(s y)` of the rescaled function on `win0` with `|Z^{(j)}| ≤ θ A_j`.
`deviation_W`: for a complex `ζ` (the amplitude factor `1 + ζ` with `ζ = zetaM`) of the same kind and a smooth real `G`, the complex perturbation
`G (1 + ζ(s y))/(1 + ζ(s)) - G = θ W(y)` has `W(1) = 0` and real and imaginary parts in `SymW win0 1 Kw` (`Kw` independent of `s, θ, ζ, G`).
This is the hypothesis on `W` of `saddle_normalised`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Finset
open scoped ContDiff Nat Real

namespace FormalResearch.SignUncertainty.FctSym

/-- Rescaled global extension of a symbol on `[3s/4, 5s/4]`. -/
theorem scaled_dev_real (A : ℕ → ℝ) :
    ∀ {s θ : ℝ} {ψ : ℝ → ℝ}, 0 < s → s ≤ 1 / 10 → 0 ≤ θ → ContDiffOn ℝ ∞ ψ (Ioo 0 (1 / 4)) →
      (∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4), |iteratedDeriv j ψ t| ≤ θ * A j * (s ^ j)⁻¹) →
      ∃ Z : ℝ → ℝ, ContDiff ℝ ∞ Z ∧ (∀ y ∈ win0, Z y = ψ (s * y)) ∧
        ∀ j : ℕ, ∀ y ∈ win0, |iteratedDeriv j Z y| ≤ θ * A j := by
  intro s θ ψ hs hs10 hθ hψcd hψb
  have hs34 : 0 < 3 * s / 4 := by positivity
  obtain ⟨ψ', hψ'cd, hψ'eq⟩ := smooth_ext (h := ψ) (a := 3 * s / 4) (b := 5 * s / 4) (e := 1 / 4) hs34
    (by linarith) (by linarith) hψcd
  have hwin : ∀ y ∈ win0, s * y ∈ Icc (3 * s / 4) (5 * s / 4) := fun y hy =>
    ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  refine ⟨fun y => ψ' (s * y), hψ'cd.comp (contDiff_const.mul contDiff_id), fun y hy =>
    (hψ'eq _ (hwin y hy)).eq_of_nhds, fun j y hy => ?_⟩
  have hsl : 0 < s ^ j := pow_pos hs j
  have hcl : iteratedDeriv j (fun y => ψ' (s * y)) y = s ^ j * iteratedDeriv j ψ' (s * y) := by
    have := congrFun (iteratedDeriv_comp_const_mul (n := j) (f := ψ')
      (hψ'cd.of_le (WithTop.coe_le_coe.mpr le_top)) s) y
    simpa using this
  rw [hcl, abs_mul, abs_of_pos hsl, (hψ'eq _ (hwin y hy)).iteratedDeriv_eq j]
  have hbl := hψb j (s * y) (hwin y hy)
  calc s ^ j * |iteratedDeriv j ψ (s * y)| ≤ s ^ j * (θ * A j * (s ^ j)⁻¹) :=
        mul_le_mul_of_nonneg_left hbl hsl.le
    _ = θ * A j := by field_simp


/-- A real function with derivative bounds `|f^{(j)}| ≤ C j` on `win0` (and global smoothness) is in `SymW win0 1 (C j (5/4)^j)`. -/
lemma symW_of_bdd_win0 {f : ℝ → ℝ} {C : ℕ → ℝ} (hC : ∀ j, 0 ≤ C j) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ j : ℕ, ∀ y ∈ win0, |iteratedDeriv j f y| ≤ C j) :
    SymW win0 (fun _ => (1 : ℝ)) (fun j => C j * (5 / 4) ^ j) f where
  pos := fun x hx => by linarith [hx.1]
  smooth := ⟨univ, isOpen_univ, subset_univ _, hf.contDiffOn⟩
  K_nonneg := fun j => mul_nonneg (hC j) (by positivity)
  w_nonneg := fun _ _ => zero_le_one
  bound := by
    intro r x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hxr : 0 < x ^ r := pow_pos hx0 r
    have hI : x ^ r ≤ (5 / 4 : ℝ) ^ r := pow_le_pow_left₀ hx0.le hx.2 r
    have h1 : 1 ≤ (5 / 4 : ℝ) ^ r * (x ^ r)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hxr, one_mul]; exact hI
    calc |iteratedDeriv r f x| ≤ C r := hb r x hx
      _ = C r * 1 := (mul_one _).symm
      _ ≤ C r * ((5 / 4 : ℝ) ^ r * (x ^ r)⁻¹) := mul_le_mul_of_nonneg_left h1 (hC r)
      _ = _ := by ring


/-- Leibniz bound for a product of globally smooth real functions. -/
lemma iteratedDeriv_mul_le {f g : ℝ → ℝ} {P Q : ℕ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hP : ∀ i, 0 ≤ P i) {y : ℝ} (hfb : ∀ i, |iteratedDeriv i f y| ≤ P i) (hgb : ∀ i, |iteratedDeriv i g y| ≤ Q i)
    (j : ℕ) :
    |iteratedDeriv j (fun y => f y * g y) y| ≤ ∑ i ∈ range (j + 1), (Nat.choose j i : ℝ) * P i * Q (j - i) := by
  have hle : (j : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have h1 : ContDiffAt ℝ j f y := hf.contDiffAt.of_le hle
  have h2 : ContDiffAt ℝ j g y := hg.contDiffAt.of_le hle
  rw [show (fun y => f y * g y) = f * g from rfl, iteratedDeriv_mul h1 h2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_mul, Nat.abs_cast]
  have hch : (0 : ℝ) ≤ (Nat.choose j i : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb i) hch) (hgb (j - i)) (abs_nonneg _) (mul_nonneg hch (hP i))

/-- Derivatives of a shifted function: `|d^i (Z - Z 1)| ≤ θ (A_i + A_0)` on `win0` if `|d^i Z| ≤ θ A_i` there. -/
lemma iteratedDeriv_sub_const_le {Z : ℝ → ℝ} {θ : ℝ} {A : ℕ → ℝ} (_hZ : ContDiff ℝ ∞ Z) (hθ : 0 ≤ θ)
    (hA : ∀ j, 0 ≤ A j) (hb : ∀ j : ℕ, ∀ y ∈ win0, |iteratedDeriv j Z y| ≤ θ * A j) (i : ℕ) {y : ℝ}
    (hy : y ∈ win0) :
    |iteratedDeriv i (fun y => Z y - Z 1) y| ≤ θ * (A i + A 0) := by
  have h1 : (1 : ℝ) ∈ win0 := ⟨by norm_num, by norm_num⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [iteratedDeriv_zero]
    have := hb 0 y hy
    have h0 := hb 0 1 h1
    simp only [iteratedDeriv_zero] at this h0
    calc |Z y - Z 1| ≤ |Z y| + |Z 1| := abs_sub _ _
      _ ≤ θ * A 0 + θ * A 0 := add_le_add this h0
      _ = θ * (A 0 + A 0) := by ring
  · have hd : deriv (fun y => Z y - Z 1) = deriv Z := by funext t; exact deriv_sub_const _
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    rw [iteratedDeriv_succ', hd, ← iteratedDeriv_succ']
    refine (hb (n + 1) y hy).trans ?_
    have := hA 0
    nlinarith [mul_nonneg hθ this]

/-- **The complex amplitude perturbation** (see the module docstring). -/
theorem deviation_W (A Dg : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) (hDg : ∀ j, 0 ≤ Dg j) :
    ∃ Kw : ℕ → ℝ, (∀ j, 0 ≤ Kw j) ∧
      ∀ {s θ : ℝ} {ζ : ℝ → ℂ} {G : ℝ → ℝ}, 0 < s → s ≤ 1 / 10 → 0 < θ → θ * A 0 ≤ 1 / 2 →
        ContDiffOn ℝ ∞ ζ (Ioo 0 (1 / 4)) →
        (∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4), ‖iteratedDeriv j ζ t‖ ≤ θ * A j * (s ^ j)⁻¹) →
        ContDiff ℝ ∞ G → (∀ j : ℕ, ∀ y ∈ win0, |iteratedDeriv j G y| ≤ Dg j) →
        ∃ W : ℝ → ℂ, W 1 = 0 ∧
          SymW win0 (fun _ => (1 : ℝ)) Kw (fun y => (W y).re) ∧
          SymW win0 (fun _ => (1 : ℝ)) Kw (fun y => (W y).im) ∧
          ∀ y ∈ win0, ((G y : ℝ) : ℂ) * ((1 + ζ (s * y)) / (1 + ζ s) - 1) = (θ : ℂ) * W y := by
  set Cw : ℕ → ℝ := fun j => ∑ i ∈ range (j + 1), (Nat.choose j i : ℝ) * Dg i * (4 * (A (j - i) + A 0)) with hCw
  have hCw0 : ∀ j, 0 ≤ Cw j := fun j => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hDg i)) (by have := hA (j - i); have := hA 0; positivity)
  refine ⟨fun j => Cw j * (5 / 4) ^ j, fun j => mul_nonneg (hCw0 j) (by positivity), ?_⟩
  intro s θ ζ G hs hs10 hθ hθA hζcd hζb hGcd hGb
  have hs34 : 0 < 3 * s / 4 := by positivity
  have hsI : s ∈ Icc (3 * s / 4) (5 * s / 4) := ⟨by linarith, by linarith⟩
  have hIcc : Icc (3 * s / 4) (5 * s / 4) ⊆ Ioo (0 : ℝ) (1 / 4) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- real and imaginary parts
  have hre_cd : ContDiffOn ℝ ∞ (fun t => (ζ t).re) (Ioo 0 (1 / 4)) :=
    Complex.reCLM.contDiff.comp_contDiffOn hζcd
  have him_cd : ContDiffOn ℝ ∞ (fun t => (ζ t).im) (Ioo 0 (1 / 4)) :=
    Complex.imCLM.contDiff.comp_contDiffOn hζcd
  have hre_b : ∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4),
      |iteratedDeriv j (fun t => (ζ t).re) t| ≤ θ * A j * (s ^ j)⁻¹ := by
    intro j t ht
    have := iteratedDeriv_clm_comp isOpen_Ioo hζcd Complex.reCLM j t (hIcc ht)
    simp only [Complex.reCLM_apply] at this
    rw [this]
    exact (Complex.abs_re_le_norm _).trans (hζb j t ht)
  have him_b : ∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4),
      |iteratedDeriv j (fun t => (ζ t).im) t| ≤ θ * A j * (s ^ j)⁻¹ := by
    intro j t ht
    have := iteratedDeriv_clm_comp isOpen_Ioo hζcd Complex.imCLM j t (hIcc ht)
    simp only [Complex.imCLM_apply] at this
    rw [this]
    exact (Complex.abs_im_le_norm _).trans (hζb j t ht)
  obtain ⟨Zr, hZr, hZreq, hZrb⟩ := scaled_dev_real A hs hs10 hθ.le hre_cd hre_b
  obtain ⟨Zi, hZi, hZieq, hZib⟩ := scaled_dev_real A hs hs10 hθ.le him_cd him_b
  have h1 : (1 : ℝ) ∈ win0 := ⟨by norm_num, by norm_num⟩
  have hζs : ζ s = ((Zr 1 : ℝ) : ℂ) + ((Zi 1 : ℝ) : ℂ) * Complex.I := by
    rw [hZreq 1 h1, hZieq 1 h1, mul_one]
    apply Complex.ext <;> simp
  have hζy : ∀ y ∈ win0, ζ (s * y) = ((Zr y : ℝ) : ℂ) + ((Zi y : ℝ) : ℂ) * Complex.I := by
    intro y hy
    rw [hZreq y hy, hZieq y hy]
    apply Complex.ext <;> simp
  have hζsn : ‖ζ s‖ ≤ 1 / 2 := by
    have := hζb 0 s hsI
    simp only [iteratedDeriv_zero, pow_zero, inv_one, mul_one] at this
    linarith only [this, hθA]
  have hden : (1 / 2 : ℝ) ≤ ‖1 + ζ s‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-ζ s)
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith only [this, hζsn]
  have hden0 : (1 + ζ s) ≠ 0 := by
    intro h; rw [h, norm_zero] at hden; linarith only [hden]
  set c0 : ℂ := (1 + ζ s)⁻¹ with hc0
  have hc0n : ‖c0‖ ≤ 2 := by
    rw [hc0, norm_inv]
    have : (0 : ℝ) < ‖1 + ζ s‖ := lt_of_lt_of_le (by norm_num) hden
    rw [inv_le_comm₀ this (by norm_num)]; linarith only [hden]
  have hc0r : |c0.re| + |c0.im| ≤ 4 := by
    have h1 := Complex.abs_re_le_norm c0
    have h2 := Complex.abs_im_le_norm c0
    linarith only [h1, h2, hc0n]
  -- the real functions
  set Ur : ℝ → ℝ := fun y => Zr y - Zr 1 with hUr
  set Ui : ℝ → ℝ := fun y => Zi y - Zi 1 with hUi
  set Vr : ℝ → ℝ := fun y => (c0.re / θ) * Ur y + (-c0.im / θ) * Ui y with hVr
  set Vi : ℝ → ℝ := fun y => (c0.re / θ) * Ui y + (c0.im / θ) * Ur y with hVi
  have hUrcd : ContDiff ℝ ∞ Ur := hZr.sub contDiff_const
  have hUicd : ContDiff ℝ ∞ Ui := hZi.sub contDiff_const
  have hVrcd : ContDiff ℝ ∞ Vr := (contDiff_const.mul hUrcd).add (contDiff_const.mul hUicd)
  have hVicd : ContDiff ℝ ∞ Vi := (contDiff_const.mul hUicd).add (contDiff_const.mul hUrcd)
  have hle : ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ ∞ := fun i => WithTop.coe_le_coe.mpr le_top
  have hUrb := fun i y hy => iteratedDeriv_sub_const_le hZr hθ.le hA hZrb i (y := y) hy
  have hUib := fun i y hy => iteratedDeriv_sub_const_le hZi hθ.le hA hZib i (y := y) hy
  have hlin : ∀ (a b : ℝ) (f g : ℝ → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ i y,
      iteratedDeriv i (fun y => a * f y + b * g y) y = a * iteratedDeriv i f y + b * iteratedDeriv i g y := by
    intro a b f g hf hg i y
    rw [iteratedDeriv_fun_add ((hf.const_smul a).contDiffAt.of_le (hle i) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp [smul_eq_mul]))
      ((hg.const_smul b).contDiffAt.of_le (hle i) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp [smul_eq_mul])),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have hVb : ∀ (a b : ℝ) (f g : ℝ → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → |a| + |b| ≤ 4 →
      (∀ i, ∀ y ∈ win0, |iteratedDeriv i f y| ≤ θ * (A i + A 0)) →
      (∀ i, ∀ y ∈ win0, |iteratedDeriv i g y| ≤ θ * (A i + A 0)) →
      ∀ i, ∀ y ∈ win0, |iteratedDeriv i (fun y => (a / θ) * f y + (b / θ) * g y) y| ≤ 4 * (A i + A 0) := by
    intro a b f g hf hg hab hfb hgb i y hy
    rw [hlin (a / θ) (b / θ) f g hf hg i y]
    have hAi : 0 ≤ A i + A 0 := by have := hA i; have := hA 0; linarith
    calc |(a / θ) * iteratedDeriv i f y + (b / θ) * iteratedDeriv i g y|
        ≤ |a / θ| * |iteratedDeriv i f y| + |b / θ| * |iteratedDeriv i g y| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ |a / θ| * (θ * (A i + A 0)) + |b / θ| * (θ * (A i + A 0)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hfb i y hy) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hgb i y hy) (abs_nonneg _))
      _ = (|a| + |b|) * (A i + A 0) := by
          rw [abs_div, abs_div, abs_of_pos hθ]; field_simp
      _ ≤ 4 * (A i + A 0) := mul_le_mul_of_nonneg_right hab hAi
  have hVrb := hVb c0.re (-c0.im) Ur Ui hUrcd hUicd (by rw [abs_neg]; exact hc0r) hUrb hUib
  have hVib := hVb c0.re c0.im Ui Ur hUicd hUrcd hc0r hUib hUrb
  -- the product with `G`
  set Wr : ℝ → ℝ := fun y => G y * Vr y with hWr
  set Wi : ℝ → ℝ := fun y => G y * Vi y with hWi
  have hWrcd : ContDiff ℝ ∞ Wr := hGcd.mul hVrcd
  have hWicd : ContDiff ℝ ∞ Wi := hGcd.mul hVicd
  have hWrb : ∀ j : ℕ, ∀ y ∈ win0, |iteratedDeriv j Wr y| ≤ Cw j := fun j y hy =>
    iteratedDeriv_mul_le hGcd hVrcd hDg (fun i => hGb i y hy) (fun i => hVrb i y hy) j
  have hWib : ∀ j : ℕ, ∀ y ∈ win0, |iteratedDeriv j Wi y| ≤ Cw j := fun j y hy =>
    iteratedDeriv_mul_le hGcd hVicd hDg (fun i => hGb i y hy) (fun i => hVib i y hy) j
  refine ⟨fun y => ((Wr y : ℝ) : ℂ) + ((Wi y : ℝ) : ℂ) * Complex.I, ?_, ?_, ?_, ?_⟩
  · simp [hWr, hWi, hVr, hVi, hUr, hUi]
  · simpa using symW_of_bdd_win0 hCw0 hWrcd hWrb
  · simpa using symW_of_bdd_win0 hCw0 hWicd hWib
  · intro y hy
    have hy1 := hζy y hy
    have hsub : (1 + ζ (s * y)) / (1 + ζ s) - 1 = c0 * (ζ (s * y) - ζ s) := by
      rw [hc0]; field_simp [hden0]; ring
    rw [hsub, hy1, hζs]
    apply Complex.ext
    · simp [hWr, hVr, hUr, hUi, Complex.mul_re, Complex.mul_im]
      field_simp
      ring
    · simp [hWi, hVi, hUr, hUi, Complex.mul_re, Complex.mul_im]
      field_simp


/-- info: 'FormalResearch.SignUncertainty.FctSym.deviation_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deviation_W

end FormalResearch.SignUncertainty.FctSym
