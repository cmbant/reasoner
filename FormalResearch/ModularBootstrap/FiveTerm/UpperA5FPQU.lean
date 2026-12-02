module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQIdent
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-! # A5 defect, `Q` structure: the detuning factor `U` and compactness bounds

`U = |m_δ(i y)| = ((1 + Qt)/(1 + (1-δ)² Qt))^{1/4}` on the slit (`norm_mEps_slit_pow4`), and `δ`-uniform bounds
`|U - 1| ≤ L δ τ`, `|U'| ≤ L δ`, `|U''| ≤ L δ` on `[0, τ₁]`; also the generic compactness bound for a `C²` function on `[0, τ₁]`.
Class: proved. -/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQU

open FiveTerm.UpperDesign UpperA5FPQChart UpperA5FPQIdent FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Upper.Ramped FiveTerm.OuterStrip

/-- Bounds of a `C²` function and its two derivatives on a compact subinterval. -/
theorem bounded_derivs {f : ℝ → ℝ} {ρ τ1 : ℝ} (hf : ContDiffOn ℝ 2 f (Ioo (-ρ) ρ)) (hτ1 : τ1 < ρ) (hρ : 0 < ρ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ τ ∈ Icc 0 τ1, |f τ| ≤ L ∧ |deriv f τ| ≤ L ∧ |deriv (deriv f) τ| ≤ L := by
  have hU : IsOpen (Ioo (-ρ) ρ) := isOpen_Ioo
  have hsub : Icc 0 τ1 ⊆ Ioo (-ρ) ρ := fun τ hτ => ⟨by linarith [hτ.1], lt_of_le_of_lt hτ.2 hτ1⟩
  have hc0 : ContinuousOn f (Ioo (-ρ) ρ) := hf.continuousOn
  have hd : ContDiffOn ℝ 1 (deriv f) (Ioo (-ρ) ρ) := hf.deriv_of_isOpen hU (by norm_num)
  have hc1 : ContinuousOn (deriv f) (Ioo (-ρ) ρ) := hd.continuousOn
  have hdd : ContDiffOn ℝ 0 (deriv (deriv f)) (Ioo (-ρ) ρ) := hd.deriv_of_isOpen hU (by norm_num)
  have hc2 : ContinuousOn (deriv (deriv f)) (Ioo (-ρ) ρ) := hdd.continuousOn
  obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := 0) (b := τ1)).exists_bound_of_continuousOn (hc0.mono hsub)
  obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := 0) (b := τ1)).exists_bound_of_continuousOn (hc1.mono hsub)
  obtain ⟨B2, hB2⟩ := (isCompact_Icc (a := 0) (b := τ1)).exists_bound_of_continuousOn (hc2.mono hsub)
  refine ⟨max 1 (max B0 (max B1 B2)), le_max_left _ _, fun τ hτ => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · have := hB0 τ hτ; rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans ((le_max_right _ _)))
  · have := hB1 τ hτ; rw [Real.norm_eq_abs] at this
    exact this.trans (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _)))
  · have := hB2 τ hτ; rw [Real.norm_eq_abs] at this
    exact this.trans (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _)))

/-- `U` as a function of the strip height. -/
noncomputable def Uf (δ : ℝ) (Qt : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ((1 + Qt τ) / (1 + (1 - δ) ^ 2 * Qt τ)) ^ (1 / 4 : ℝ)

theorem Udet_eq_Uf {Qt : ℝ → ℝ} {ρ : ℝ} (H : ChartHyp Qt ρ) {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : xiStar < x) (hxρ : langerTau x < ρ) :
    UpperA5FPMacro.Udet δ (yOfX x) = Uf δ Qt (langerTau x) := by
  have hy := UpperE1.yOfX_mem hx
  have h4 := norm_mEps_slit_pow4 hy.1 hy.2 hδ0 hδ1
  have hy2 := H.hy x hx.le hxρ
  unfold UpperA5FPMacro.Udet Uf
  rw [← hy2, ← h4]
  have : ((‖mEps δ (Complex.I * (yOfX x : ℂ))‖ ^ 4) : ℝ) ^ (1 / 4 : ℝ) = ‖mEps δ (Complex.I * (yOfX x : ℂ))‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  exact this.symm

theorem rpow_neg_le {R p : ℝ} (hR : 1 / 2 ≤ R) (hp0 : 0 ≤ p) (hp2 : p ≤ 2) : R ^ (-p) ≤ 4 := by
  have hR0 : 0 < R := by linarith
  rw [Real.rpow_neg hR0.le]
  have h1 : R⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hR0 (by norm_num)]; linarith
  calc (R ^ p)⁻¹ = R⁻¹ ^ p := (Real.inv_rpow hR0.le p).symm
    _ ≤ 2 ^ p := Real.rpow_le_rpow (by positivity) h1 hp0
    _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
    _ = 4 := by norm_num

section Uderiv

variable (δ : ℝ) (Qt : ℝ → ℝ)

noncomputable def Nf (τ : ℝ) : ℝ := 1 + (1 - δ) ^ 2 * Qt τ
noncomputable def Rf (τ : ℝ) : ℝ := (1 + Qt τ) / Nf δ Qt τ
noncomputable def Rp (τ : ℝ) : ℝ := (1 - (1 - δ) ^ 2) * deriv Qt τ / Nf δ Qt τ ^ 2
noncomputable def Rpp (τ : ℝ) : ℝ :=
  (1 - (1 - δ) ^ 2) * (deriv (deriv Qt) τ / Nf δ Qt τ ^ 2 - 2 * (1 - δ) ^ 2 * deriv Qt τ ^ 2 / Nf δ Qt τ ^ 3)
noncomputable def Up (τ : ℝ) : ℝ := (1 / 4) * Rf δ Qt τ ^ (-(3 / 4) : ℝ) * Rp δ Qt τ
noncomputable def Upp (τ : ℝ) : ℝ :=
  (1 / 4) * (Rf δ Qt τ ^ (-(3 / 4) : ℝ) * Rpp δ Qt τ - (3 / 4) * Rf δ Qt τ ^ (-(7 / 4) : ℝ) * Rp δ Qt τ ^ 2)

variable {δ Qt}

theorem Uf_derivs {ρ τ : ℝ} (hQ : ContDiffOn ℝ 4 Qt (Ioo (-ρ) ρ)) (hτ : τ ∈ Ioo (-ρ) ρ)
    (hN : Nf δ Qt τ ≠ 0) (hR : 0 < Rf δ Qt τ) :
    HasDerivAt (Uf δ Qt) (Up δ Qt τ) τ ∧ HasDerivAt (Up δ Qt) (Upp δ Qt τ) τ := by
  have hU : IsOpen (Ioo (-ρ) ρ) := isOpen_Ioo
  have hnh := hU.mem_nhds hτ
  have hd1 : ContDiffOn ℝ 3 (deriv Qt) (Ioo (-ρ) ρ) := hQ.deriv_of_isOpen hU (by norm_cast)
  have hd2 : ContDiffOn ℝ 2 (deriv (deriv Qt)) (Ioo (-ρ) ρ) := hd1.deriv_of_isOpen hU (by norm_cast)
  have h0 : HasDerivAt Qt (deriv Qt τ) τ :=
    (((hQ.contDiffAt hnh).differentiableAt (by norm_num))).hasDerivAt
  have h1 : HasDerivAt (deriv Qt) (deriv (deriv Qt) τ) τ :=
    (((hd1.contDiffAt hnh).differentiableAt (by norm_num))).hasDerivAt
  set a := (1 - δ) ^ 2 with ha
  have hNd : HasDerivAt (Nf δ Qt) (a * deriv Qt τ) τ := by
    have := (h0.const_mul a).const_add 1
    exact this
  have hRd : HasDerivAt (Rf δ Qt) (Rp δ Qt τ) τ := by
    have := ((h0.const_add 1).div hNd hN)
    refine this.congr_deriv ?_
    have hNeq : Nf δ Qt τ = 1 + a * Qt τ := rfl
    have : deriv Qt τ * Nf δ Qt τ - (1 + Qt τ) * (a * deriv Qt τ) = (1 - a) * deriv Qt τ := by
      rw [hNeq]; ring
    rw [this]
    rfl
  have hRpd : HasDerivAt (Rp δ Qt) (Rpp δ Qt τ) τ := by
    have h2 : HasDerivAt (fun τ => Nf δ Qt τ ^ 2) (2 * Nf δ Qt τ * (a * deriv Qt τ)) τ := by
      exact (hNd.pow 2).congr_deriv (by simp)
    have := ((h1.const_mul (1 - a)).div h2 (pow_ne_zero 2 hN))
    refine this.congr_deriv ?_
    unfold Rpp
    field_simp
    ring
  have hUd : HasDerivAt (Uf δ Qt) (Up δ Qt τ) τ := by
    have := hRd.rpow_const (p := (1 / 4 : ℝ)) (Or.inl hR.ne')
    refine this.congr_deriv ?_
    unfold Up
    rw [show (1 / 4 : ℝ) - 1 = -(3 / 4) by norm_num]
    ring
  refine ⟨hUd, ?_⟩
  have hp := hRd.rpow_const (p := (-(3 / 4) : ℝ)) (Or.inl hR.ne')
  have := (hp.mul hRpd).const_mul (1 / 4 : ℝ)
  have hfun : Up δ Qt = fun y => (1 / 4 : ℝ) * (Rf δ Qt y ^ (-(3 / 4) : ℝ) * Rp δ Qt y) := by
    funext y; simp only [Up]; ring
  rw [hfun]
  refine this.congr_deriv ?_
  unfold Upp
  rw [show (-(3 / 4) : ℝ) - 1 = -(7 / 4) by norm_num]
  ring

end Uderiv

section Ubounds

variable {δ : ℝ} {Qt : ℝ → ℝ}

theorem range_facts {τ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hq : |Qt τ| ≤ 1 / 4) :
    3 / 4 ≤ Nf δ Qt τ ∧ Nf δ Qt τ ≤ 5 / 4 ∧ 1 / 2 ≤ Rf δ Qt τ := by
  have hq' := abs_le.mp hq
  have ha0 : 0 ≤ (1 - δ) ^ 2 := sq_nonneg _
  have ha1 : (1 - δ) ^ 2 ≤ 1 := by nlinarith only [hδ0, hδ1]
  have hN1 : 3 / 4 ≤ Nf δ Qt τ := by
    unfold Nf; nlinarith only [hq'.1, hq'.2, ha0, ha1, mul_nonneg ha0 (by linarith only [hq'.2] : (0:ℝ) ≤ 1 / 4 - Qt τ),
      mul_nonneg (sub_nonneg.2 ha1) (by linarith only [hq'.1] : (0:ℝ) ≤ Qt τ + 1 / 4)]
  have hN2 : Nf δ Qt τ ≤ 5 / 4 := by
    unfold Nf; nlinarith only [hq'.1, hq'.2, ha0, ha1, mul_nonneg ha0 (by linarith only [hq'.2] : (0:ℝ) ≤ 1 / 4 - Qt τ),
      mul_nonneg (sub_nonneg.2 ha1) (by linarith only [hq'.1] : (0:ℝ) ≤ Qt τ + 1 / 4)]
  refine ⟨hN1, hN2, ?_⟩
  unfold Rf
  rw [le_div_iff₀ (by linarith only [hN1])]
  linarith only [hN2, hq'.1]

theorem inv_pow_bounds {N : ℝ} (hN : 3 / 4 ≤ N) : 1 / N ^ 2 ≤ 2 ∧ 1 / N ^ 3 ≤ 3 := by
  have hN0 : 0 < N := by linarith
  constructor
  · rw [div_le_iff₀ (by positivity)]; nlinarith only [hN]
  · rw [div_le_iff₀ (by positivity)]
    have h2 : 9 / 16 ≤ N ^ 2 := by nlinarith only [hN]
    nlinarith only [hN, h2, mul_le_mul h2 hN (by norm_num) (by positivity)]

theorem Uf_bounds_pt {ρ τ Lq : ℝ} (hQ : ContDiffOn ℝ 4 Qt (Ioo (-ρ) ρ)) (hτ : τ ∈ Ioo (-ρ) ρ)
    (hq : |Qt τ| ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hLq : 1 ≤ Lq)
    (hd1 : |deriv Qt τ| ≤ Lq) (hd2 : |deriv (deriv Qt) τ| ≤ Lq) :
    HasDerivAt (Uf δ Qt) (Up δ Qt τ) τ ∧ HasDerivAt (Up δ Qt) (Upp δ Qt τ) τ ∧
      |Up δ Qt τ| ≤ (4 * Lq + 15 * Lq ^ 2 + 1) * δ ∧ |Upp δ Qt τ| ≤ (4 * Lq + 15 * Lq ^ 2 + 1) * δ := by
  obtain ⟨hN1, hN2, hR⟩ := range_facts hδ0 hδ1 hq
  have hN0 : Nf δ Qt τ ≠ 0 := by linarith
  have hRp : 0 < Rf δ Qt τ := by linarith
  obtain ⟨hA, hB⟩ := Uf_derivs hQ hτ hN0 hRp
  refine ⟨hA, hB, ?_⟩
  have hc1 : 0 ≤ 1 - (1 - δ) ^ 2 := by nlinarith only [hδ0, hδ1]
  have hc2 : 1 - (1 - δ) ^ 2 ≤ 2 * δ := by nlinarith only [hδ0]
  have ha0 : 0 ≤ (1 - δ) ^ 2 := sq_nonneg _
  have ha1 : (1 - δ) ^ 2 ≤ 1 := by nlinarith only [hδ0, hδ1]
  obtain ⟨i2, i3⟩ := inv_pow_bounds hN1
  have hi2 : 0 ≤ 1 / Nf δ Qt τ ^ 2 := by positivity
  have hi3 : 0 ≤ 1 / Nf δ Qt τ ^ 3 := by
    have : 0 < Nf δ Qt τ := by linarith
    positivity
  have hLq0 : 0 ≤ Lq := by linarith
  -- |Rp|
  have hRpb : |Rp δ Qt τ| ≤ 4 * δ * Lq := by
    have e : Rp δ Qt τ = (1 - (1 - δ) ^ 2) * deriv Qt τ * (1 / Nf δ Qt τ ^ 2) := by unfold Rp; ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg hc1, abs_of_nonneg hi2]
    have h1 : (1 - (1 - δ) ^ 2) * |deriv Qt τ| ≤ 2 * δ * Lq :=
      mul_le_mul hc2 hd1 (abs_nonneg _) (by linarith)
    calc (1 - (1 - δ) ^ 2) * |deriv Qt τ| * (1 / Nf δ Qt τ ^ 2) ≤ 2 * δ * Lq * 2 :=
          mul_le_mul h1 i2 hi2 (by positivity)
      _ = 4 * δ * Lq := by ring
  have hRppb : |Rpp δ Qt τ| ≤ δ * (4 * Lq + 12 * Lq ^ 2) := by
    have e : Rpp δ Qt τ = (1 - (1 - δ) ^ 2) * (deriv (deriv Qt) τ * (1 / Nf δ Qt τ ^ 2) -
        2 * (1 - δ) ^ 2 * deriv Qt τ ^ 2 * (1 / Nf δ Qt τ ^ 3)) := by unfold Rpp; ring
    rw [e, abs_mul, abs_of_nonneg hc1]
    have h1 : |deriv (deriv Qt) τ * (1 / Nf δ Qt τ ^ 2) - 2 * (1 - δ) ^ 2 * deriv Qt τ ^ 2 * (1 / Nf δ Qt τ ^ 3)| ≤
        2 * Lq + 6 * Lq ^ 2 := by
      refine (abs_sub _ _).trans ?_
      have a1 : |deriv (deriv Qt) τ * (1 / Nf δ Qt τ ^ 2)| ≤ Lq * 2 := by
        rw [abs_mul, abs_of_nonneg hi2]; exact mul_le_mul hd2 i2 hi2 hLq0
      have a2 : |2 * (1 - δ) ^ 2 * deriv Qt τ ^ 2 * (1 / Nf δ Qt τ ^ 3)| ≤ 2 * 1 * Lq ^ 2 * 3 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hi3, abs_of_nonneg ha0, abs_pow, abs_two]
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha1 (by norm_num))
          (pow_le_pow_left₀ (abs_nonneg _) hd1 2) (by positivity) (by norm_num)) i3 hi3 (by positivity)
      linarith only [a1, a2]
    calc (1 - (1 - δ) ^ 2) * |deriv (deriv Qt) τ * (1 / Nf δ Qt τ ^ 2) -
          2 * (1 - δ) ^ 2 * deriv Qt τ ^ 2 * (1 / Nf δ Qt τ ^ 3)| ≤ 2 * δ * (2 * Lq + 6 * Lq ^ 2) :=
          mul_le_mul hc2 h1 (abs_nonneg _) (by linarith)
      _ = δ * (4 * Lq + 12 * Lq ^ 2) := by ring
  have hr34 : Rf δ Qt τ ^ (-(3 / 4) : ℝ) ≤ 4 := by
    have := rpow_neg_le (R := Rf δ Qt τ) (p := 3 / 4) hR (by norm_num) (by norm_num); exact this
  have hr74 : Rf δ Qt τ ^ (-(7 / 4) : ℝ) ≤ 4 := by
    have := rpow_neg_le (R := Rf δ Qt τ) (p := 7 / 4) hR (by norm_num) (by norm_num); exact this
  have hr34' : 0 ≤ Rf δ Qt τ ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hRp.le _
  have hr74' : 0 ≤ Rf δ Qt τ ^ (-(7 / 4) : ℝ) := Real.rpow_nonneg hRp.le _
  have hδLq : 0 ≤ δ * Lq := by positivity
  constructor
  · unfold Up
    rw [abs_mul, abs_mul, abs_of_nonneg hr34']
    have : (1 / 4 : ℝ) = |(1 / 4 : ℝ)| := by norm_num
    rw [← this]
    calc 1 / 4 * Rf δ Qt τ ^ (-(3 / 4) : ℝ) * |Rp δ Qt τ| ≤ 1 / 4 * 4 * (4 * δ * Lq) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hr34 (by norm_num)) hRpb (abs_nonneg _) (by norm_num)
      _ ≤ _ := by nlinarith only [hδ0, hLq, sq_nonneg Lq, mul_pos hδ0 (by linarith : (0:ℝ) < Lq)]
  · unfold Upp
    have hs1 : |Rf δ Qt τ ^ (-(3 / 4) : ℝ) * Rpp δ Qt τ - 3 / 4 * Rf δ Qt τ ^ (-(7 / 4) : ℝ) * Rp δ Qt τ ^ 2| ≤
        4 * (δ * (4 * Lq + 12 * Lq ^ 2)) + 3 / 4 * 4 * (4 * δ * Lq) ^ 2 := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hr34']
        exact mul_le_mul hr34 hRppb (abs_nonneg _) (by norm_num)
      · rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hr74', abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3 / 4)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hr74 (by norm_num)) (pow_le_pow_left₀ (abs_nonneg _) hRpb 2)
          (by positivity) (by norm_num)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 4)]
    nlinarith only [hs1, hδ1, hδ0, hLq, sq_nonneg Lq, mul_pos hδ0 (by linarith : (0:ℝ) < Lq),
      mul_nonneg (mul_nonneg hδ0.le (sub_nonneg.2 hδ1)) (sq_nonneg Lq)]

theorem Uf_contDiffOn {ρ : ℝ} (hQ : ContDiffOn ℝ 4 Qt (Ioo (-ρ) ρ)) (hq : ∀ τ ∈ Ioo (-ρ) ρ, |Qt τ| ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) : ContDiffOn ℝ 2 (Uf δ Qt) (Ioo (-ρ) ρ) := by
  intro τ hτ
  obtain ⟨hN1, -, hR⟩ := range_facts hδ0 hδ1 (hq τ hτ)
  have hnh := isOpen_Ioo.mem_nhds hτ
  have hQc : ContDiffAt ℝ 2 Qt τ := (hQ.contDiffAt hnh).of_le (by norm_num)
  have hN : ContDiffAt ℝ 2 (Nf δ Qt) τ := contDiffAt_const.add (contDiffAt_const.mul hQc)
  have hRc : ContDiffAt ℝ 2 (Rf δ Qt) τ :=
    (contDiffAt_const.add hQc).div hN (by have : 3 / 4 ≤ Nf δ Qt τ := hN1; linarith)
  exact (hRc.rpow_const_of_ne (p := (1 / 4 : ℝ)) (by linarith)).contDiffWithinAt

/-- **`U` bounds**: uniformly in `δ ∈ (0, 1/4]`, on `[0, τ₁]`. -/
theorem Uf_bounds {ρ τ1 : ℝ} (H : ChartHyp Qt ρ) (hτ1ρ : τ1 < ρ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ContDiffOn ℝ 2 (Uf δ Qt) (Ioo (-ρ) ρ) ∧
      ∀ τ ∈ Icc 0 τ1, |Uf δ Qt τ - 1| ≤ L * δ * τ ∧ |deriv (Uf δ Qt) τ| ≤ L * δ ∧
        |deriv (deriv (Uf δ Qt)) τ| ≤ L * δ := by
  have hQ2 : ContDiffOn ℝ 2 Qt (Ioo (-ρ) ρ) := H.hQ.of_le (by norm_num)
  obtain ⟨Lq, hLq, hb⟩ := bounded_derivs hQ2 hτ1ρ H.hρ
  refine ⟨4 * Lq + 15 * Lq ^ 2 + 1, by nlinarith only [hLq, sq_nonneg Lq], fun δ hδ0 hδ1 => ⟨?_, ?_⟩⟩
  · exact Uf_contDiffOn H.hQ (fun τ hτ => (H.hq τ hτ).2) hδ0 hδ1
  · intro τ hτ
    have hsub : Icc 0 τ1 ⊆ Ioo (-ρ) ρ := fun τ hτ => ⟨by linarith [hτ.1, H.hρ], lt_of_le_of_lt hτ.2 hτ1ρ⟩
    have hpt : ∀ σ ∈ Icc 0 τ1, HasDerivAt (Uf δ Qt) (Up δ Qt σ) σ ∧ HasDerivAt (Up δ Qt) (Upp δ Qt σ) σ ∧
        |Up δ Qt σ| ≤ (4 * Lq + 15 * Lq ^ 2 + 1) * δ ∧ |Upp δ Qt σ| ≤ (4 * Lq + 15 * Lq ^ 2 + 1) * δ := by
      intro σ hσ
      obtain ⟨-, h1, h2⟩ := hb σ hσ
      exact Uf_bounds_pt H.hQ (hsub hσ) (H.hq σ (hsub hσ)).2 hδ0 hδ1 hLq h1 h2
    have hopen : IsOpen (Ioo (-ρ) ρ) := isOpen_Ioo
    have hder : ∀ σ ∈ Icc 0 τ1, deriv (Uf δ Qt) σ = Up δ Qt σ ∧ deriv (deriv (Uf δ Qt)) σ = Upp δ Qt σ := by
      intro σ hσ
      have hσ' := hsub hσ
      refine ⟨(hpt σ hσ).1.deriv, ?_⟩
      have hev : deriv (Uf δ Qt) =ᶠ[𝓝 σ] Up δ Qt := by
        filter_upwards [hopen.mem_nhds hσ'] with σ' hσ''
        obtain ⟨hN1, -, hR⟩ := range_facts hδ0 hδ1 (H.hq σ' hσ'').2
        exact (Uf_derivs H.hQ hσ'' (by linarith) (by linarith)).1.deriv
      rw [hev.deriv_eq]
      exact (hpt σ hσ).2.1.deriv
    refine ⟨?_, ?_, ?_⟩
    · -- mean value from `U 0 = 1`
      have hU0 : Uf δ Qt 0 = 1 := by
        unfold Uf; rw [H.h0]; simp
      have hdiff : ∀ σ ∈ Icc 0 τ, DifferentiableAt ℝ (Uf δ Qt) σ := fun σ hσ =>
        (hpt σ ⟨hσ.1, hσ.2.trans hτ.2⟩).1.differentiableAt
      have hb' : ∀ σ ∈ Icc 0 τ, ‖deriv (Uf δ Qt) σ‖ ≤ (4 * Lq + 15 * Lq ^ 2 + 1) * δ := by
        intro σ hσ
        rw [Real.norm_eq_abs, (hder σ ⟨hσ.1, hσ.2.trans hτ.2⟩).1]
        exact (hpt σ ⟨hσ.1, hσ.2.trans hτ.2⟩).2.2.1
      have hm := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_deriv_le hdiff hb'
        (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hU0, sub_zero, abs_of_nonneg hτ.1] at hm
      linarith only [hm]
    · rw [(hder τ hτ).1]; exact (hpt τ hτ).2.2.1
    · rw [(hder τ hτ).2]; exact (hpt τ hτ).2.2.2

end Ubounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQU.bounded_derivs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_derivs

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQU.Udet_eq_Uf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Udet_eq_Uf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQU.Uf_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Uf_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQU
