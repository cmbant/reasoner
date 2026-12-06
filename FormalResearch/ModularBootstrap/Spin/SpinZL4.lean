module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL4Beff
public import FormalResearch.ModularBootstrap.Spin.SpinZFullPairing
public import FormalResearch.ModularBootstrap.Spin.SpinZL4NuVShift

/-!
# SPIN-Z Part L (L7): Lemma L.4 (`spinnotes:L4`), the sharp Liouville-cone leading slope

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Theorem L.4 (`spinnotes:L4`),
`eq:L22`--`eq:L25`, `eq:L24a`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: `|Φ| ≤ Part I + Part II` on `Ω_0^ℤ` -/

lemma partITerm_add_partIITailTerm (Φ : ℝ × ℝ → ℝ) (Tcut : ℝ) (x : ℝ × ℝ) (n : ℕ × ℕ × ℕ) :
    partITerm Φ Tcut x n + partIITailTerm Φ Tcut x n =
      |h8ShiftOp 6 1 (spinEvalT Φ) (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))
        (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))| := by
  unfold partITerm partIITailTerm
  by_cases h : (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) < Tcut
  · simp only [h, not_le.mpr h, ↓reduceIte]; ring
  · simp only [h, not_lt.mp h, ↓reduceIte]; ring

/-- **Part I + Part II majorise `|Φ|`** (`spinnotes:L4`, the expansion
`Φ = ∑_{p,q,r} H^{(8,6,1)}_{Φ,|j'|}(b')` split at `Tcut`): for `a ≥ 100`,
`Tcut ≥ (κ_* - 0.01) a` and `x ∈ Ω_0^ℤ`,
`|Φ(x)| ≤ ∑_{t' < Tcut} |H| + ∑_{t' ≥ Tcut} |H|` (outward triple telescoping,
`spinEvalT_abs_le_of_triple_sum_bound`, with `eq:L18`'s summability of the tail). -/
theorem abs_spinEvalT_le_partSums {a Tcut : ℝ} (ha : 100 ≤ a) (hTcut : (kappaStar - 0.01) * a ≤ Tcut)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {x : ℝ × ℝ} (hx : x ∈ narOmega) :
    |spinEvalT Φ x| ≤ partISum Φ Tcut x + partIITailSum Φ Tcut x := by
  obtain ⟨C5, -, hL18⟩ := spinZ_eqL18_strong
  have hsumm : Summable (partIITailTerm Φ Tcut x) := (hL18 ha hTcut (T := (kappaStar + 0.01) * a)
      le_rfl hΦ).1 x hx
  have hmain := spinEvalT_abs_le_of_triple_sum_bound (by linarith : 2 ≤ a) hΦ hx.1 hx.2.1
    (B := partISum Φ Tcut x + partIITailSum Φ Tcut x) (fun K => by
      have e1 : (∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K, ∑ r ∈ Finset.range K,
          |h8ShiftOp 6 1 (spinEvalT Φ) (x.1 + 6 * (p : ℝ) + (r : ℝ)) (x.2 + 6 * (q : ℝ) + (r : ℝ))|) =
          ∑ n ∈ Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K),
            (partITerm Φ Tcut x n + partIITailTerm Φ Tcut x n) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
        exact (partITerm_add_partIITailTerm Φ Tcut x (p, q, r)).symm
      rw [e1, Finset.sum_add_distrib]
      refine add_le_add ?_ ?_
      · unfold partISum
        calc ∑ n ∈ Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K), partITerm Φ Tcut x n
            = ∑ n ∈ (Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K)) ∩ partIIdx Tcut,
                partITerm Φ Tcut x n := by
              symm
              refine Finset.sum_subset Finset.inter_subset_left fun n hn hn' => ?_
              exact partITerm_eq_zero_of_notMem hx fun hm => hn' (Finset.mem_inter.2 ⟨hn, hm⟩)
          _ ≤ ∑ n ∈ partIIdx Tcut, partITerm Φ Tcut x n :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                fun n _ _ => partITerm_nonneg Φ Tcut x n
      · unfold partIITailSum
        exact hsumm.sum_le_tsum _ fun n _ => partIITailTerm_nonneg Φ Tcut x n)
  simpa using hmain

/-- Elementary comparison of the three terms of `eqL24a_beff` with
`Q = X (a⁶ L M) E` (`a ≥ 1`, `X, L ≥ 1`, `0 ≤ E' ≤ E`). -/
lemma Q_cmp {a X L M E E' : ℝ} (ha : 1 ≤ a) (hX : 1 ≤ X) (hL : 1 ≤ L) (hM : 0 ≤ M) (hE' : 0 ≤ E')
    (hEE : E' ≤ E) :
    X * (a ^ 5 * L * M) * E ≤ X * (a ^ 6 * L * M) * E ∧
      a ^ 2 * E' * M ≤ X * (a ^ 6 * L * M) * E := by
  have ha0 : 0 ≤ a := by linarith
  have hE : 0 ≤ E := hE'.trans hEE
  have h5 : a ^ 5 ≤ a ^ 6 := pow_le_pow_right₀ ha (by norm_num)
  have h2 : a ^ 2 ≤ a ^ 6 := pow_le_pow_right₀ ha (by norm_num)
  have hL0 : 0 ≤ L := by linarith
  have hX0 : 0 ≤ X := by linarith
  constructor
  · have : a ^ 5 * L * M ≤ a ^ 6 * L * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 hL0) hM
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hX0) hE
  · have h1 : a ^ 2 * E' * M ≤ a ^ 6 * E * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul h2 hEE hE' (by positivity)) hM
    have h6 : 0 ≤ a ^ 6 * E * M := by positivity
    have h3 : a ^ 6 * E * M ≤ (a ^ 6 * E * M) * L := le_mul_of_one_le_right h6 hL
    have h4 : (a ^ 6 * E * M) * L ≤ ((a ^ 6 * E * M) * L) * X :=
      le_mul_of_one_le_right (by positivity) hX
    calc a ^ 2 * E' * M ≤ ((a ^ 6 * E * M) * L) * X := h1.trans (h3.trans h4)
      _ = X * (a ^ 6 * L * M) * E := by ring

/-! ### Section 1b: the `dB_eff` half of `eq:L24a` -/

/-- **The `dB_eff` half of `eq:L24a`** (`spinnotes:L4`): for every energy cutoff
`T_n ≤ (κ_* + 0.01) a` (as in `spinnotes:L5`) and `T_cut ∈ [(κ_* - 0.01) a, (κ - 5ε₀/2) a]`,
`∫_{Ω_0^ℤ ∩ {t < T_n}} |Φ| dB_eff ≤ C (1 + ε₀^{-1/2})^P a⁶ log(2+a) M[Φ] e^{-a/20}`.
Below `T_cut`: `|Φ| ≤` Part I `+` Part II (`partI_beff_bound`, `eq:L18`); on `[T_cut, T_n)`: `eq:L16`
(`spinZ_eqL16_strong`) with the margin `eqL18_margin_gt` (`1.958 > 1.955`) against
`B_eff{t < T_n} ≲ e^{2π T_n + 2γ a}`. -/
theorem eqL24a_beff (E : SpinZAuxEnclosure) : ∃ C P : ℝ, 0 < C ∧ 0 ≤ P ∧
    ∀ {a ε0 κ Tcut Tn : ℝ}, 100 ≤ a → 0 < ε0 → kappaStar - 1 / 10000 ≤ κ → κ ≤ kappaStar →
    Tcut ≤ (κ - 5 / 2 * ε0) * a → (kappaStar - 0.01) * a ≤ Tcut → Tn ≤ (kappaStar + 0.01) * a →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      IntegrableOn (fun x => |spinEvalT Φ x|) (narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < Tn})
        (narainBeff a) ∧
      ∫ x in narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < Tn}, |spinEvalT Φ x| ∂(narainBeff a) ≤
        C * ((1 + (√ε0)⁻¹) ^ P *
          (a ^ 6 * Real.log (2 + a) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
          Real.exp (-(a / 20))) := by
  obtain ⟨Cb, P, hCb, hP, hbeff⟩ := partI_beff_bound E
  obtain ⟨C5, hC5, hL18⟩ := spinZ_eqL18_strong
  obtain ⟨C3, hC3, hL16⟩ := spinZ_eqL16_strong
  have hCS : 0 ≤ CSing := ENNReal.toReal_nonneg
  refine ⟨Cb + C5 + C3 * (2 * CSing + 2), P, by positivity, hP, ?_⟩
  intro a ε0 κ Tcut Tn ha hε hκlo hκhi hTc hTcut_lo hTn Φ hΦ
  have ha0 : 0 < a := by linarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one ha
  set X : ℝ := (1 + (√ε0)⁻¹) ^ P with hX
  have hX1 : 1 ≤ X := by
    have : 0 ≤ (√ε0)⁻¹ := by positivity
    exact Real.one_le_rpow (by linarith) hP
  set Sc : Set (ℝ × ℝ) := narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < Tcut} with hSc
  set R : Set (ℝ × ℝ) :=
    narOmega ∩ ({x : ℝ × ℝ | Tcut ≤ x.1 + x.2} ∩ {x : ℝ × ℝ | x.1 + x.2 < Tn}) with hR
  set Sn : Set (ℝ × ℝ) := narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < Tn} with hSn
  have hlt : ∀ T : ℝ, MeasurableSet {x : ℝ × ℝ | x.1 + x.2 < T} := fun T =>
    measurableSet_lt (measurable_fst.add measurable_snd) measurable_const
  have hScm : MeasurableSet Sc := measurableSet_narOmega.inter (hlt _)
  have hRm : MeasurableSet R :=
    measurableSet_narOmega.inter
      ((measurableSet_le measurable_const (measurable_fst.add measurable_snd)).inter (hlt _))
  have hSnm : MeasurableSet Sn := measurableSet_narOmega.inter (hlt _)
  have hcont : Continuous (spinEvalT Φ) := continuous_spinEvalT hΦ
  have hfm : Measurable fun x : ℝ × ℝ => |spinEvalT Φ x| := hcont.measurable.abs
  have hint_all : Integrable (fun x : ℝ × ℝ => |spinEvalT Φ x|) (narainBeff a) := by
    have h := (spinZ_L0b_part1 (by linarith : 2 ≤ a)).choose_spec.2 hΦ
    exact h.2.1.mono_measure (by unfold muPlus; exact Measure.le_add_left le_rfl)
  have hTcκ : Tcut ≤ kappaStar * a := by
    have : (κ - 5 / 2 * ε0) * a ≤ κ * a := by nlinarith [mul_pos hε ha0]
    nlinarith
  -- below `T_cut`
  obtain ⟨hI1, hI2⟩ := hbeff (a := a) (ε0 := ε0) (κ := κ) (T := Tcut) (Tcut := Tcut) ha hε hκlo hκhi
    hTcκ hTc hΦ
  have hTcut_hi : Tcut ≤ (kappaStar + 0.01) * a := by nlinarith [mul_pos ha0 ha0]
  obtain ⟨-, hII1, hII2⟩ := hL18 (a := a) (Tcut := Tcut) (T := Tcut) ha hTcut_lo hTcut_hi hΦ
  have hFB : IntegrableOn (fun x => partISum Φ Tcut x + partIITailSum Φ Tcut x) Sc (narainBeff a) :=
    hI1.add hII1
  have hSc_le : ∫ x in Sc, |spinEvalT Φ x| ∂(narainBeff a) ≤
      (∫ x in Sc, partISum Φ Tcut x ∂(narainBeff a)) +
        ∫ x in Sc, partIITailSum Φ Tcut x ∂(narainBeff a) := by
    rw [← integral_add hI1 hII1]
    exact setIntegral_mono_on hint_all.integrableOn hFB hScm fun x hx =>
      abs_spinEvalT_le_partSums ha hTcut_lo hΦ hx.1
  -- on `[T_cut, T_n)`
  have hmassR : narainBeff a R ≤
      ENNReal.ofReal ((2 * CSing + 2) * Real.exp (2 * π * Tn + 2 * gammaK * a)) :=
    (measure_mono (fun x hx => hx.2.2 : R ⊆ {x : ℝ × ℝ | x.1 + x.2 < Tn})).trans
      (narainBeff_lt_le ha0 Tn)
  have hμR : narainBeff a R ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmassR
  have hmassRR : (narainBeff a R).toReal ≤
      (2 * CSing + 2) * Real.exp (2 * π * Tn + 2 * gammaK * a) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmassR
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  set q : ℝ := Real.sqrt (2 * (kappaStar - 0.01)) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hpt : ∀ x ∈ R, |spinEvalT Φ x| ≤ C3 * a ^ 2 * Real.exp (-1.958 * (π * q * a)) * M := by
    intro x hx
    have h16 := hL16 ha hΦ hx.1
    refine h16.trans ?_
    have hx1 := hx.1.1
    have hx2 := hx.1.2.1
    have hsum : q * a ≤ √(2 * a * x.1) + √(2 * a * x.2) := by
      have h1 : √(2 * a * (x.1 + x.2)) ≤ √(2 * a * x.1) + √(2 * a * x.2) := by
        rw [Real.sqrt_le_left (by positivity), add_sq]
        have e1 := Real.sq_sqrt (by positivity : 0 ≤ 2 * a * x.1)
        have e2 := Real.sq_sqrt (by positivity : 0 ≤ 2 * a * x.2)
        nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * a * x.1)) (Real.sqrt_nonneg (2 * a * x.2))]
      have h2 : q * a ≤ √(2 * a * (x.1 + x.2)) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hq2 : q ^ 2 = 2 * (kappaStar - 0.01) := Real.sq_sqrt (by linarith [kappaStar_sub_pos])
        have hxx : (kappaStar - 0.01) * a ≤ x.1 + x.2 := hTcut_lo.trans hx.2.1
        have : (q * a) ^ 2 = 2 * ((kappaStar - 0.01) * a) * a := by rw [mul_pow, hq2]; ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left hxx ha0.le]
      exact h2.trans h1
    have hexp : Real.exp (-1.958 * (π * √(2 * a * x.1) + π * √(2 * a * x.2))) ≤
        Real.exp (-1.958 * (π * q * a)) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left hsum Real.pi_pos.le]
    have : 0 ≤ C3 * a ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp this) hM0
  obtain ⟨hRint, hRle⟩ := integrableOn_and_integral_le hRm hμR hfm (fun x _ => abs_nonneg _) hpt
  -- the margin
  have hmarg := eqL18_margin_gt
  have hexpR : Real.exp (-1.958 * (π * q * a)) *
      ((2 * CSing + 2) * Real.exp (2 * π * Tn + 2 * gammaK * a)) ≤
      (2 * CSing + 2) * Real.exp (-(a / 20)) := by
    have e : Real.exp (-1.958 * (π * q * a)) * ((2 * CSing + 2) * Real.exp (2 * π * Tn + 2 * gammaK * a)) =
        (2 * CSing + 2) * Real.exp (-1.958 * (π * q * a) + (2 * π * Tn + 2 * gammaK * a)) := by
      rw [Real.exp_add (-1.958 * (π * q * a))]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 : 2 * π * Tn ≤ 2 * π * ((kappaStar + 0.01) * a) :=
      mul_le_mul_of_nonneg_left hTn (by positivity)
    have h2 : 1.955 * (π * q) - (2 * π * (kappaStar + 0.01) + 2 * gammaK) > 0.8 := by
      have := hmarg
      rw [hq]; linarith only [this]
    have h3 : 0 ≤ π * q * a := by positivity
    have h4 := mul_le_mul_of_nonneg_right h2.le ha0.le
    linarith only [h1, h3, h4, ha0]

  have hR_le : ∫ x in R, |spinEvalT Φ x| ∂(narainBeff a) ≤
      C3 * (2 * CSing + 2) * a ^ 2 * Real.exp (-(a / 20)) * M := by
    refine hRle.trans ?_
    have h0 : 0 ≤ C3 * a ^ 2 * M := by positivity
    calc C3 * a ^ 2 * Real.exp (-1.958 * (π * q * a)) * M * (narainBeff a R).toReal
        ≤ C3 * a ^ 2 * Real.exp (-1.958 * (π * q * a)) * M *
            ((2 * CSing + 2) * Real.exp (2 * π * Tn + 2 * gammaK * a)) :=
          mul_le_mul_of_nonneg_left hmassRR (by positivity)
      _ = C3 * a ^ 2 * M * (Real.exp (-1.958 * (π * q * a)) *
            ((2 * CSing + 2) * Real.exp (2 * π * Tn + 2 * gammaK * a))) := by ring
      _ ≤ C3 * a ^ 2 * M * ((2 * CSing + 2) * Real.exp (-(a / 20))) :=
          mul_le_mul_of_nonneg_left hexpR h0
      _ = _ := by ring
  -- assemble
  have hsub : Sn ≤ᵐ[narainBeff a] Sc ∪ R := by
    refine Eventually.of_forall fun x hx => ?_
    by_cases h : x.1 + x.2 < Tcut
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.1, not_lt.mp h, hx.2⟩
  have hdisj : Disjoint Sc R := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    exact absurd (show x.1 + x.2 < Tcut from hx.2) (not_lt.mpr hx'.2.1)
  have hSnint : IntegrableOn (fun x : ℝ × ℝ => |spinEvalT Φ x|) Sn (narainBeff a) := hint_all.integrableOn
  refine ⟨hSnint, ?_⟩
  have hunion : ∫ x in Sn, |spinEvalT Φ x| ∂(narainBeff a) ≤
      ∫ x in Sc ∪ R, |spinEvalT Φ x| ∂(narainBeff a) :=
    setIntegral_mono_set hint_all.integrableOn (Eventually.of_forall fun _ => abs_nonneg _) hsub
  rw [setIntegral_union hdisj hRm hint_all.integrableOn hint_all.integrableOn] at hunion
  -- numerical comparison of the three terms
  have hE1 : 0 ≤ Real.exp (-(a / 20)) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-0.80 * a) ≤ Real.exp (-(a / 20)) := Real.exp_le_exp.2 (by linarith)
  have hexp_nn : 0 ≤ Real.exp (-0.80 * a) := (Real.exp_pos _).le
  have ha1 : 1 ≤ a := by linarith
  have hQ1 := (Q_cmp ha1 hX1 hL1 hM0 hE1 le_rfl).1
  have hQ2 := (Q_cmp ha1 hX1 hL1 hM0 hexp_nn hexp_le).2
  have hQ3 := (Q_cmp ha1 hX1 hL1 hM0 hE1 le_rfl).2
  have hI2' : ∫ x in Sc, partISum Φ Tcut x ∂(narainBeff a) ≤
      Cb * X * (a ^ 5 * Real.log (2 + a) * M) * Real.exp (-(a / 20)) := hI2
  have hII2' : ∫ x in Sc, partIITailSum Φ Tcut x ∂(narainBeff a) ≤
      C5 * a ^ 2 * Real.exp (-0.80 * a) * M := hII2
  set Q : ℝ := X * (a ^ 6 * Real.log (2 + a) * M) * Real.exp (-(a / 20)) with hQ
  have hT1 : Cb * X * (a ^ 5 * Real.log (2 + a) * M) * Real.exp (-(a / 20)) ≤ Cb * Q := by
    calc Cb * X * (a ^ 5 * Real.log (2 + a) * M) * Real.exp (-(a / 20))
        = Cb * (X * (a ^ 5 * Real.log (2 + a) * M) * Real.exp (-(a / 20))) := by ring
      _ ≤ Cb * Q := mul_le_mul_of_nonneg_left hQ1 hCb.le
  have hT2 : C5 * a ^ 2 * Real.exp (-0.80 * a) * M ≤ C5 * Q := by
    calc C5 * a ^ 2 * Real.exp (-0.80 * a) * M = C5 * (a ^ 2 * Real.exp (-0.80 * a) * M) := by ring
      _ ≤ C5 * Q := mul_le_mul_of_nonneg_left hQ2 hC5.le
  have hT3 : C3 * (2 * CSing + 2) * a ^ 2 * Real.exp (-(a / 20)) * M ≤
      C3 * (2 * CSing + 2) * Q := by
    calc C3 * (2 * CSing + 2) * a ^ 2 * Real.exp (-(a / 20)) * M
        = C3 * (2 * CSing + 2) * (a ^ 2 * Real.exp (-(a / 20)) * M) := by ring
      _ ≤ C3 * (2 * CSing + 2) * Q := mul_le_mul_of_nonneg_left hQ3 (by positivity)
  have hfinal : (Cb + C5 + C3 * (2 * CSing + 2)) * Q = Cb * Q + C5 * Q + C3 * (2 * CSing + 2) * Q := by
    ring
  rw [hfinal]
  linarith only [hunion, hSc_le, hI2', hII2', hR_le, hT1, hT2, hT3]

/-! ### Section 2: the scales of the proof -/

/-- `δ_c = K (log a / a)^{2/3} = K a^{-2/3} (log a)^{2/3}`. -/
noncomputable def l4Delta (K a : ℝ) : ℝ := K * (Real.log a / a) ^ ((2 : ℝ) / 3)

/-- `κ = κ_* - δ_c / 2`. -/
noncomputable def l4Kappa (K a : ℝ) : ℝ := kappaStar - l4Delta K a / 2

/-- `ε₀ = δ_c / 6`. -/
noncomputable def l4Eps (K a : ℝ) : ℝ := l4Delta K a / 6

/-- `T = (κ - 3ε₀) a = κ_* a - K a^{1/3} (log a)^{2/3}` (`l4T_eq`). -/
noncomputable def l4T (K a : ℝ) : ℝ := (l4Kappa K a - 3 * l4Eps K a) * a

/-- `T_cut = (κ - (5/2) ε₀) a`. -/
noncomputable def l4Tcut (K a : ℝ) : ℝ := (l4Kappa K a - 5 / 2 * l4Eps K a) * a

lemma l4T_eq {K a : ℝ} (ha : 0 < a) (hl : 0 ≤ Real.log a) :
    l4T K a = kappaStar * a - K * a ^ ((1 : ℝ) / 3) * Real.log a ^ ((2 : ℝ) / 3) := by
  unfold l4T l4Kappa l4Eps l4Delta
  have h1 : a * (Real.log a / a) ^ ((2 : ℝ) / 3) = a ^ ((1 : ℝ) / 3) * Real.log a ^ ((2 : ℝ) / 3) := by
    rw [Real.div_rpow hl ha.le]
    have h2 : a ^ ((2 : ℝ) / 3) * a ^ ((1 : ℝ) / 3) = a := by
      rw [← Real.rpow_add ha]; norm_num
    have h3 : 0 < a ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos ha _
    field_simp
    linear_combination (Real.log a ^ ((2 : ℝ) / 3)) * (-1 : ℝ) * h2
  linear_combination (-K) * h1

/-! ### Section 3: the named inputs against `ν_V` -/

/-- **Slice-bound form (`spinnotes:L4`, "Part II against `dν_V`" and "Part I against `dν_V`",
cases (a), (b), (c))**: the `ν_V`-integral over `Ω_0^ℤ ∩ {t < T}` of the Part I sum (resp. the Part II
tail sum) is `O(a^{-D}) M[Φ]` once `K` is large.  `F Φ Tcut x` is `partISum` (the regimes
(a) small spin, (b) medium spin, (c) large spin, for the shifted points `t' < T_cut`) or
`partIITailSum` (the Virasoro shift ratio for `t' ≥ T_cut`).

The statement is over the whole region, not only `t_L ≥ t_R`; as `ν_V`, `Φ` and `H^{(8,6,1)}` are
swap symmetric this is twice the paper's quantity.  The Part II instance is proved
(`l4PartIINuV`); the Part I instance `L4PartINuV` is a hypothesis of the theorems in this file, proved from
`SpinZEnclosures` as `l4PartINuV_unconditional` (`SpinZL4BoxSlice`).  The transfer from a pointwise slice bound `|H(b')| e^{12aL(b')} ≤ β` to a `ν_V`
integral is `partISum_nuV_le_of_slice`; the slice bound is proved for case (a) (`l4PartISlice_a`,
`SpinZL4PartIa`), the sub-case `t' < 0.24 a` of case (b) (`l4PartISlice_b1`, `SpinZL4PartIb`) and
case (c) (`l4PartISlice_c`, `SpinZL4PartIc`).  `l4PartINuV_of_box` (`SpinZL4PartI`) proves
`L4PartINuV` from `L4PartIBoxSlice`, the remaining sub-case of (b)
(`0.24 a ≤ t' < T_cut`: the box symbol `M = exp(aQ)` of `K.4`(2)-(3) in `tip_average` with the
monotone-in-`κ̃` argument of `spinnotes:L4` (b)(i)-(iii)); `l4PartIBoxSlice_of_enclosures`
(`SpinZL4BoxSlice`) proves that from `SpinZEnclosures`. -/
def L4SliceBound (F : (ℝ × ℝ → ℝ) → ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ D : ℝ, ∃ K0 C : ℝ, 1 ≤ K0 ∧ 0 ≤ C ∧ ∀ K : ℝ, K0 ≤ K → ∃ a0 : ℝ, ∀ a : ℝ, a0 ≤ a →
    ∀ Φ : ℝ × ℝ → ℝ, SpinTestClass a Φ →
      IntegrableOn (F Φ (l4Tcut K a)) (narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < l4T K a}) (nuV a) ∧
      ∫ x in narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < l4T K a}, F Φ (l4Tcut K a) x ∂(nuV a) ≤
        C * a ^ (-D) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)

/-- Part I against `dν_V` (`spinnotes:L4`, cases (a)-(c)); proved from `SpinZEnclosures` as
`l4PartINuV_unconditional`. -/
def L4PartINuV : Prop := L4SliceBound partISum

/-- Part II against `dν_V` (`spinnotes:L4`, the Virasoro shift ratio); proved as `l4PartIINuV`. -/
def L4PartIINuV : Prop := L4SliceBound partIITailSum

/-! ### Section 4: the `eq:L24` chain at fixed `(a, δ_c)` -/

/-- **The chain `eq:L13`, `eq:L17`, `eq:L24`, `eq:L18`, `dB_eff` of `spinnotes:L4`** at fixed
`a ≥ 100` and `δ_c = δ ≤ 1/5000` (`κ = κ_* - δ/2`, `ε₀ = δ/6`, `T = (κ_* - δ) a`,
`T_cut = (κ_* - 11δ/12) a`).  If `Φ ∈ SpinTestClass a` is `≥ 0` on `Ω_0^ℤ(T)` and the Part I plus
Part II sum has `ν_V`-integral `≤ N_V` on `Ω_0^ℤ ∩ {t < T}`, then
`Φ_vac + M[Φ] ≤ (C₄ a³ e^{-17√a} + 2C_b (1 + (δ/6)^{-1/2})^P a⁵ log(2+a) e^{-a/20}
  + 2C₅ a⁶ e^{-0.8a}) M[Φ] + 2 N_V`.
The `B_eff` terms are proved here: Part II by `eq:L18`, Part I by `partI_beff_bound`
(`isl:eq-F29a`, `eq:L25`, `eq:K-aux`); the left side is `eq:L13` with `eq:L17`; the domination
`|Φ| ≤ Part I + Part II` is `abs_spinEvalT_le_partSums`. -/
theorem l4_core (E : SpinZAuxEnclosure) : ∃ C4 C5 Cb P : ℝ, 0 < C4 ∧ 0 < C5 ∧ 0 < Cb ∧ 0 ≤ P ∧
    ∀ {a δ : ℝ}, 100 ≤ a → 0 < δ → δ ≤ 1 / 5000 →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
    (∀ p ∈ narOmega, (kappaStar - δ) * a ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) →
    ∀ {NV : ℝ},
      IntegrableOn (fun x => partISum Φ ((kappaStar - 11 / 12 * δ) * a) x +
          partIITailSum Φ ((kappaStar - 11 / 12 * δ) * a) x)
        (narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < (kappaStar - δ) * a}) (nuV a) →
      ∫ x in narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < (kappaStar - δ) * a},
        (partISum Φ ((kappaStar - 11 / 12 * δ) * a) x +
          partIITailSum Φ ((kappaStar - 11 / 12 * δ) * a) x) ∂(nuV a) ≤ NV →
      spinPhiVac a Φ + ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) ≤
        (C4 * a ^ 3 * Real.exp (-17 * √a) +
          2 * Cb * (1 + (√(δ / 6))⁻¹) ^ P * (a ^ 5 * Real.log (2 + a)) * Real.exp (-(a / 20)) +
          2 * C5 * a ^ 6 * Real.exp (-0.80 * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) +
        2 * NV := by
  obtain ⟨C4, hC4, hL17⟩ := spinZ_eqL17
  obtain ⟨C5, hC5, hL18⟩ := spinZ_eqL18
  obtain ⟨Cb, P, hCb, hP, hbeff⟩ := partI_beff_bound E
  refine ⟨C4, C5, Cb, P, hC4, hC5, hCb, hP, ?_⟩
  intro a δ ha hδ0 hδ1 Φ hΦ hnonneg NV hFint hFle
  have ha0 : 0 < a := by linarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  set T : ℝ := (kappaStar - δ) * a with hT
  set Tc : ℝ := (kappaStar - 11 / 12 * δ) * a with hTc
  set S : Set (ℝ × ℝ) := narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T} with hS
  have hSm : MeasurableSet S :=
    measurableSet_narOmega.inter (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
  have hTcut_lo : (kappaStar - 0.01) * a ≤ Tc := by
    have : (kappaStar - 0.01) * a ≤ (kappaStar - 11 / 12 * δ) * a :=
      mul_le_mul_of_nonneg_right (by linarith) ha0.le
    exact this
  have hT_hi : T ≤ (kappaStar + 0.01) * a :=
    mul_le_mul_of_nonneg_right (by linarith) ha0.le
  -- (1) `eq:L13` and `eq:L17`
  have h13 := spinZ_eqL13_full (a := a) (T := T) ha hΦ hnonneg
  obtain ⟨-, h17⟩ := hL17 ha hΦ
  -- (2) the `B_eff` integrals
  obtain ⟨hInt2, hII⟩ := (hL18 (a := a) (Tcut := Tc) (T := T) ha hTcut_lo hT_hi hΦ).2
  have hκlo : kappaStar - 1 / 10000 ≤ kappaStar - δ / 2 := by linarith
  obtain ⟨hInt1, hI⟩ := hbeff (a := a) (ε0 := δ / 6) (κ := kappaStar - δ / 2) (T := T) (Tcut := Tc)
    ha (by positivity) hκlo (by linarith)
    (by rw [hT]; exact mul_le_mul_of_nonneg_right (by linarith) ha0.le)
    (by rw [hTc]; exact le_of_eq (by ring)) hΦ
  -- (3) integrability on `S` against `μ_+ = ν_V + B_eff`
  have hFB : IntegrableOn (fun x => partISum Φ Tc x + partIITailSum Φ Tc x) S (narainBeff a) :=
    hInt1.add hInt2
  have hFμ : IntegrableOn (fun x => partISum Φ Tc x + partIITailSum Φ Tc x) S (muPlus a) := by
    unfold muPlus
    exact hFint.add_measure hFB
  -- (4) `Φ_-` is dominated by the sum on `S`
  have hint_abs := (spinZ_L0b_part1 (by linarith : 2 ≤ a)).choose_spec.2 hΦ
  have hnegInt : Integrable (fun p : ℝ × ℝ => max (-spinEvalT Φ p) 0) (muPlus a) := by
    refine hint_abs.2.1.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((continuous_spinEvalT hΦ).neg.max continuous_const).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _)
  have hae : {p : ℝ × ℝ | p.1 + p.2 < T} =ᵐ[muPlus a] S := by
    have hω : ∀ᵐ x ∂(muPlus a), x ∈ narOmega := by
      have := (measure_eq_zero_iff_ae_notMem.1 (muPlus_omega a))
      filter_upwards [this] with x hx
      simpa using hx
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hω] with x hx
    exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  have hrestr : (muPlus a).restrict {p : ℝ × ℝ | p.1 + p.2 < T} = (muPlus a).restrict S :=
    Measure.restrict_congr_set hae
  have hneg_le : ∫ p in {p : ℝ × ℝ | p.1 + p.2 < T}, max (-spinEvalT Φ p) 0 ∂(muPlus a) ≤
      ∫ x in S, (partISum Φ Tc x + partIITailSum Φ Tc x) ∂(muPlus a) := by
    rw [hrestr]
    refine setIntegral_mono_on hnegInt.integrableOn hFμ hSm fun x hx => ?_
    have h1 := abs_spinEvalT_le_partSums ha hTcut_lo hΦ hx.1
    exact max_le ((neg_le_abs _).trans h1) ((abs_nonneg _).trans h1)
  -- (5) split the `μ_+` integral
  have hsplit : ∫ x in S, (partISum Φ Tc x + partIITailSum Φ Tc x) ∂(muPlus a) =
      (∫ x in S, (partISum Φ Tc x + partIITailSum Φ Tc x) ∂(nuV a)) +
        ∫ x in S, (partISum Φ Tc x + partIITailSum Φ Tc x) ∂(narainBeff a) := by
    unfold muPlus
    rw [Measure.restrict_add]
    exact integral_add_measure hFint hFB
  have hBeff_split : ∫ x in S, (partISum Φ Tc x + partIITailSum Φ Tc x) ∂(narainBeff a) =
      (∫ x in S, partISum Φ Tc x ∂(narainBeff a)) +
        ∫ x in S, partIITailSum Φ Tc x ∂(narainBeff a) :=
    integral_add hInt1 hInt2
  have hI' : ∫ x in S, partISum Φ Tc x ∂(narainBeff a) ≤
      Cb * (1 + (√(δ / 6))⁻¹) ^ P * (a ^ 5 * Real.log (2 + a) * M) * Real.exp (-(a / 20)) := hI
  have hII' : ∫ x in S, partIITailSum Φ Tc x ∂(narainBeff a) ≤ C5 * a ^ 6 * Real.exp (-0.80 * a) * M := hII
  have h17' : ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(sigmaErrAbs a) ≤ C4 * a ^ 3 * Real.exp (-17 * √a) * M := h17
  have h13' := h13
  rw [← hM] at h13'
  nlinarith only [h13', h17', hneg_le, hsplit, hBeff_split, hI', hII', hFle]

/-! ### Section 5: asymptotics -/

lemma poly_exp_small (m : ℕ) {c : ℝ} (hc : 0 < c) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, C * (a ^ m * Real.exp (-(c * a))) ≤ ε := by
  have h1 : Tendsto (fun a : ℝ => c * a) atTop atTop := tendsto_id.const_mul_atTop hc
  have h2 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp h1
  have h3 : Tendsto (fun a : ℝ => C * (c ^ m)⁻¹ * ((c * a) ^ m * Real.exp (-(c * a)))) atTop (𝓝 0) := by
    simpa using h2.const_mul (C * (c ^ m)⁻¹)
  have h4 := (h3.eventually (gt_mem_nhds hε))
  filter_upwards [h4] with a ha
  have : C * (c ^ m)⁻¹ * ((c * a) ^ m * Real.exp (-(c * a))) =
      C * (a ^ m * Real.exp (-(c * a))) := by
    rw [mul_pow]; field_simp
  linarith

lemma sq17_small {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, C * (a ^ 3 * Real.exp (-17 * √a)) ≤ ε := by
  have h := (poly_exp_small 6 (c := 17) (by norm_num) C hε)
  have hs : Tendsto (fun a : ℝ => √a) atTop atTop := Real.tendsto_sqrt_atTop
  have h' := hs.eventually h
  filter_upwards [h', eventually_ge_atTop (0 : ℝ)] with a ha ha0
  have e : (√a) ^ 6 = a ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt ha0]
  rw [e] at ha
  have e2 : Real.exp (-17 * √a) = Real.exp (-(17 * √a)) := by ring_nf
  rwa [e2]

lemma delta_tendsto {K : ℝ} : Tendsto (fun a : ℝ => l4Delta K a) atTop (𝓝 0) := by
  have h0 : Tendsto (fun a : ℝ => Real.log a / a) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h1 := h0.rpow_const (p := (2 : ℝ) / 3) (Or.inr (by norm_num))
  simpa [l4Delta, Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)] using h1.const_mul K

lemma delta_lower {K a : ℝ} (hK : 1 ≤ K) (ha : 216 ≤ a) : 6 / a ≤ l4Delta K a := by
  have ha0 : 0 < a := by linarith
  have hlog : 1 ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le ha0]
    have := Real.exp_one_lt_d9
    linarith
  have h1 : (1 / a) ^ ((2 : ℝ) / 3) ≤ (Real.log a / a) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
  set y : ℝ := a ^ ((1 : ℝ) / 3) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos ha0 _
  have hy3 : y ^ 3 = a := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
  have hy2 : a ^ ((2 : ℝ) / 3) = y ^ 2 := by
    rw [hy, show (2 : ℝ) / 3 = 1 / 3 * ((2 : ℕ) : ℝ) by norm_num, Real.rpow_mul ha0.le,
      Real.rpow_natCast]
  have h6 : (6 : ℝ) ≤ y := by
    have h216 : ((6 : ℝ) ^ 3) ^ ((3 : ℕ)⁻¹ : ℝ) = 6 :=
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h' : (216 : ℝ) ^ ((1 : ℝ) / 3) ≤ y :=
      Real.rpow_le_rpow (by norm_num) ha (by norm_num)
    have e : (216 : ℝ) ^ ((1 : ℝ) / 3) = 6 := by
      rw [show (216 : ℝ) = 6 ^ 3 by norm_num]
      simpa [one_div] using h216
    linarith
  have h2 : (1 / a) ^ ((2 : ℝ) / 3) = (y ^ 2)⁻¹ := by
    rw [one_div, Real.inv_rpow ha0.le, hy2]
  have h3 : 6 / a ≤ (y ^ 2)⁻¹ := by
    rw [← hy3, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [h6, hy0]
  unfold l4Delta
  have hX : 0 ≤ (Real.log a / a) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
  calc 6 / a ≤ (y ^ 2)⁻¹ := h3
    _ = (1 / a) ^ ((2 : ℝ) / 3) := h2.symm
    _ ≤ (Real.log a / a) ^ ((2 : ℝ) / 3) := h1
    _ ≤ K * (Real.log a / a) ^ ((2 : ℝ) / 3) := le_mul_of_one_le_left hX hK

lemma pow_bound_eps {K a P : ℝ} (hK : 1 ≤ K) (ha : 216 ≤ a) (hP : 0 ≤ P) :
    (1 + (√(l4Delta K a / 6))⁻¹) ^ P ≤ (2 * a) ^ (⌈P⌉₊ : ℕ) := by
  have ha0 : 0 < a := by linarith
  have hd : 6 / a ≤ l4Delta K a := delta_lower hK ha
  have hδ6 : 1 / a ≤ l4Delta K a / 6 := by
    have e : 1 / a = (6 / a) / 6 := by ring
    rw [e]; exact div_le_div_of_nonneg_right hd (by norm_num)
  have hinv : (√(l4Delta K a / 6))⁻¹ ≤ a := by
    have h1a : 0 < 1 / a := by positivity
    have hpos : 0 < √(l4Delta K a / 6) := Real.sqrt_pos.2 (lt_of_lt_of_le h1a hδ6)
    rw [inv_le_comm₀ hpos ha0]
    have : a⁻¹ ^ 2 ≤ 1 / a := by
      rw [inv_pow, one_div]; apply inv_anti₀ ha0; nlinarith
    exact Real.le_sqrt_of_sq_le (this.trans hδ6)
  have h1 : 1 + (√(l4Delta K a / 6))⁻¹ ≤ 2 * a := by linarith
  calc (1 + (√(l4Delta K a / 6))⁻¹) ^ P ≤ (2 * a) ^ P :=
        Real.rpow_le_rpow (by positivity) h1 hP
    _ ≤ (2 * a) ^ ((⌈P⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil P)
    _ = (2 * a) ^ (⌈P⌉₊ : ℕ) := Real.rpow_natCast _ _

lemma l4_eventually {K : ℝ} (hK : 1 ≤ K) {C4 C5 Cb CV P : ℝ} (hCb : 0 ≤ Cb) (hP : 0 ≤ P) :
    ∀ᶠ a : ℝ in atTop, 216 ≤ a ∧ 0 < l4Delta K a ∧ l4Delta K a ≤ 1 / 5000 ∧
      C4 * a ^ 3 * Real.exp (-17 * √a) +
        2 * Cb * (1 + (√(l4Delta K a / 6))⁻¹) ^ P * (a ^ 5 * Real.log (2 + a)) *
          Real.exp (-(a / 20)) +
        2 * C5 * a ^ 6 * Real.exp (-0.80 * a) + 2 * CV * a ^ (-(5 : ℝ)) ≤ 1 / 2 := by
  set m : ℕ := ⌈P⌉₊ with hm
  have e1 := sq17_small (C := C4) (ε := 1 / 8) (by norm_num)
  have e2 := poly_exp_small (m + 6) (c := 1 / 20) (by norm_num) (2 * Cb * 2 ^ (m + 1))
    (ε := 1 / 8) (by norm_num)
  have e3 := poly_exp_small 6 (c := 0.80) (by norm_num) (2 * C5) (ε := 1 / 8) (by norm_num)
  have e4 : ∀ᶠ a : ℝ in atTop, 2 * CV * a ^ (-(5 : ℝ)) < 1 / 8 := by
    have h0 : Tendsto (fun a : ℝ => 2 * CV * a ^ (-(5 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (y := 5) (by norm_num)).const_mul (2 * CV)
    exact h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have e5 : ∀ᶠ a : ℝ in atTop, l4Delta K a < 1 / 5000 :=
    (delta_tendsto (K := K)).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [e1, e2, e3, e4, e5, eventually_ge_atTop (216 : ℝ)] with a h1 h2 h3 h4 h5 h216
  have ha0 : 0 < a := by linarith
  have hlog : 1 ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le ha0]
    have := Real.exp_one_lt_d9
    linarith
  have hδpos : 0 < l4Delta K a := by
    unfold l4Delta
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos (div_pos (by linarith) ha0) _)
  refine ⟨h216, hδpos, h5.le, ?_⟩
  -- the middle term
  have hlog2 : Real.log (2 + a) ≤ 2 * a := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + a)
    linarith
  have hpow := pow_bound_eps (P := P) hK h216 hP
  have hmid : 2 * Cb * (1 + (√(l4Delta K a / 6))⁻¹) ^ P * (a ^ 5 * Real.log (2 + a)) *
        Real.exp (-(a / 20)) ≤
      (2 * Cb * 2 ^ (m + 1)) * (a ^ (m + 6) * Real.exp (-(1 / 20 * a))) := by
    have hexp : Real.exp (-(a / 20)) = Real.exp (-(1 / 20 * a)) := by ring_nf
    rw [hexp]
    have hE : 0 ≤ Real.exp (-(1 / 20 * a)) := (Real.exp_pos _).le
    have hL0 : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
    have hb0 : 0 ≤ (1 + (√(l4Delta K a / 6))⁻¹) ^ P := Real.rpow_nonneg (by positivity) _
    calc 2 * Cb * (1 + (√(l4Delta K a / 6))⁻¹) ^ P * (a ^ 5 * Real.log (2 + a)) *
          Real.exp (-(1 / 20 * a))
        ≤ 2 * Cb * (2 * a) ^ m * (a ^ 5 * (2 * a)) * Real.exp (-(1 / 20 * a)) := by
          gcongr
      _ = (2 * Cb * 2 ^ (m + 1)) * (a ^ (m + 6) * Real.exp (-(1 / 20 * a))) := by
          rw [mul_pow]; ring
  have h3' : 2 * C5 * a ^ 6 * Real.exp (-0.80 * a) = 2 * C5 * (a ^ 6 * Real.exp (-(0.80 * a))) := by
    ring_nf
  have h1' : C4 * a ^ 3 * Real.exp (-17 * √a) = C4 * (a ^ 3 * Real.exp (-17 * √a)) := by ring
  rw [h1', h3']
  linarith

/-! ### Section 6: Lemma L.4 -/

lemma l4T_eq_kappa (K a : ℝ) : l4T K a = (kappaStar - l4Delta K a) * a := by
  unfold l4T l4Kappa l4Eps; ring

lemma l4Tcut_eq_kappa (K a : ℝ) : l4Tcut K a = (kappaStar - 11 / 12 * l4Delta K a) * a := by
  unfold l4Tcut l4Kappa l4Eps; ring

lemma kappaStar_lt_one : kappaStar < 1 := by
  unfold kappaStar xiStar
  have h1 := arsinh_one_lt_089
  have hpi := Real.pi_gt_three
  have h0 : 0 ≤ Real.arsinh 1 / π :=
    div_nonneg (Real.arsinh_nonneg_iff.2 zero_le_one) Real.pi_pos.le
  have : Real.arsinh 1 / π < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith
  nlinarith

lemma l4Delta_nonneg {K a : ℝ} (hK : 0 ≤ K) (ha : 1 ≤ a) : 0 ≤ l4Delta K a := by
  unfold l4Delta
  exact mul_nonneg hK (Real.rpow_nonneg (div_nonneg (Real.log_nonneg ha) (by linarith)) _)

/-- **Part II against `dν_V` is proved** (`spinnotes:L4`, "Part II ($t' \ge T_{\rm cut}$)": the Virasoro
shift ratio).  For every `D` and every `K ≥ 1` (so `K₀ = 1`) there is `a₀` such that for `a ≥ a₀` and
`Φ ∈ SpinTestClass a`, `∫_{Ω_0^ℤ ∩ {t<T}} Part II dν_V ≤ C a^{-D} M[Φ]` with `C = 16(1 + 48/0.4⁴)³`
absolute.  From `partIITailSum_nuV_le` with `T_cut - T = δ_c a/12 = (K/12) a^{1/3}(log a)^{2/3}` (here
only `≥ a^{1/3}/12` is used). -/
theorem l4PartIINuV : L4PartIINuV := by
  intro D
  refine ⟨1, 16 * (1 + 48 / (0.4 : ℝ) ^ 4) ^ 3, le_rfl, by positivity, fun K hK => ?_⟩
  have hc : 0 < Real.sqrt 2 / 24 / (|D| + 1) := by positivity
  have hlog := (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 3) (by norm_num)).def hc
  have hev : ∀ᶠ a : ℝ in atTop, 216 ≤ a ∧ l4Delta K a < 1 / 100 ∧ 24 ≤ a ^ ((1 : ℝ) / 3) ∧
      Real.log a ≤ Real.sqrt 2 / 24 / (|D| + 1) * a ^ ((1 : ℝ) / 3) := by
    filter_upwards [eventually_ge_atTop (216 : ℝ), (delta_tendsto (K := K)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop 24,
      hlog] with a h1 h2 h3 h4
    refine ⟨h1, h2, h3, ?_⟩
    have ha0 : 0 < a := by linarith
    have : 0 ≤ a ^ ((1 : ℝ) / 3) := Real.rpow_nonneg ha0.le _
    rwa [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg this] at h4
  obtain ⟨a0, ha0⟩ := eventually_atTop.1 hev
  refine ⟨a0, fun a ha Φ hΦ => ?_⟩
  obtain ⟨h216, hδ, hy, hlg⟩ := ha0 a ha
  have ha0' : 0 < a := by linarith
  have hlog0 : 1 ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le ha0']
    have := Real.exp_one_lt_d9
    linarith
  have hδ0 : 0 ≤ l4Delta K a := l4Delta_nonneg (by linarith) (by linarith)
  -- `δ a = K a^{1/3} (log a)^{2/3} ≥ a^{1/3}`
  have hda : l4Delta K a * a = K * a ^ ((1 : ℝ) / 3) * Real.log a ^ ((2 : ℝ) / 3) := by
    have h1 := l4T_eq (K := K) ha0' (by linarith)
    rw [l4T_eq_kappa] at h1
    linarith
  have hda_ge : a ^ ((1 : ℝ) / 3) ≤ l4Delta K a * a := by
    have hl : 1 ≤ Real.log a ^ ((2 : ℝ) / 3) := Real.one_le_rpow hlog0 (by norm_num)
    have hy0 : 0 ≤ a ^ ((1 : ℝ) / 3) := Real.rpow_nonneg ha0'.le _
    rw [hda]
    nlinarith [mul_le_mul hK hl zero_le_one (by linarith), mul_nonneg hy0 (by linarith : (0 : ℝ) ≤ K - 1)]
  set P : ℝ := l4Tcut K a - l4T K a with hP
  have hPeq : P = l4Delta K a * a / 12 := by
    rw [hP, l4T_eq_kappa, l4Tcut_eq_kappa]; ring
  have hκ := kappaStar_sub_pos
  have hκ1 := kappaStar_lt_one
  have hT0 : 0 < l4T K a := by
    rw [l4T_eq_kappa]; exact mul_pos (by linarith) ha0'
  have hTa : l4T K a ≤ a := by
    rw [l4T_eq_kappa]; nlinarith
  have hP2 : 2 ≤ P := by rw [hPeq]; linarith
  have hPa : P ≤ a := by rw [hPeq]; nlinarith
  obtain ⟨hint, hle⟩ := partIITailSum_nuV_le (by linarith) hT0 hTa
    (by rw [← hP]; exact hP2) (by rw [← hP]; exact hPa) hΦ
  refine ⟨hint, hle.trans ?_⟩
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  -- `exp(-(√2/2) P) ≤ a^{-D}`
  have hexp : Real.exp (-(Real.sqrt 2 / 2) * (l4Tcut K a - l4T K a)) ≤ a ^ (-D) := by
    rw [← hP, Real.rpow_def_of_pos ha0']
    refine Real.exp_le_exp.2 ?_
    have hs2 := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
    have hPy : a ^ ((1 : ℝ) / 3) / 12 ≤ P := by rw [hPeq]; linarith
    have hDl : D * Real.log a ≤ |D| * Real.log a :=
      mul_le_mul_of_nonneg_right (le_abs_self D) (by linarith)
    have hD2 : |D| * Real.log a ≤ Real.sqrt 2 / 24 * a ^ ((1 : ℝ) / 3) := by
      have := mul_le_mul_of_nonneg_left hlg (abs_nonneg D)
      have e : |D| * (Real.sqrt 2 / 24 / (|D| + 1) * a ^ ((1 : ℝ) / 3)) =
          (|D| / (|D| + 1)) * (Real.sqrt 2 / 24 * a ^ ((1 : ℝ) / 3)) := by
        field_simp
      rw [e] at this
      have hfrac : |D| / (|D| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hpos : 0 ≤ Real.sqrt 2 / 24 * a ^ ((1 : ℝ) / 3) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hfrac hpos]
    nlinarith [mul_le_mul_of_nonneg_left hPy hs2.le]
  have hC : 0 ≤ 16 * (1 + 48 / (0.4 : ℝ) ^ 4) ^ 3 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC) hM0

/-- **Lemma L.4 (`spinnotes:L4`), the non-existence form** (`eq:L22` before the translation to
`Δ_best`): conditional on `L4PartINuV` (Part I against `dν_V`, proved in `l4PartINuV_unconditional`; Part II is
`l4PartIINuV`) and the certified enclosures `SpinZAuxEnclosure`, there are `K ≥ 1` and `a₀` such that
for every `a ≥ a₀` and every `Φ ∈ Ā_spin` which is `≥ 0` on `Ω_0^ℤ(T)`,
`T = (κ_* - δ_c) a = κ_* a - K a^{1/3} (log a)^{2/3}` (`l4T_eq`),
`Φ_vac + M[Φ]/2 ≤ 0`.  In particular there is no such `Φ` with `Φ_vac ≥ 0` and `M[Φ] > 0`,
nor with `Φ_vac > 0`. -/
theorem spinZ_L4_core (E : SpinZAuxEnclosure) (hI : L4PartINuV) :
    ∃ K c0 : ℝ, 1 ≤ K ∧ ∀ a : ℝ, c0 ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      (∀ p ∈ narOmega, l4T K a ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) →
      spinPhiVac a Φ + (1 / 2) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) ≤ 0 := by
  obtain ⟨C4, C5, Cb, P, hC4, hC5, hCb, hP, hcore⟩ := l4_core E
  obtain ⟨K1, C1, hK1, hC1, hI5⟩ := hI 5
  obtain ⟨K2, C2, hK2, hC2, hII5⟩ := l4PartIINuV 5
  set K : ℝ := max K1 K2 with hKdef
  have hK : 1 ≤ K := le_trans hK1 (le_max_left _ _)
  obtain ⟨aI, haI⟩ := hI5 K (le_max_left _ _)
  obtain ⟨aII, haII⟩ := hII5 K (le_max_right _ _)
  have hev := l4_eventually (K := K) hK (C4 := C4) (C5 := C5) (Cb := Cb) (CV := C1 + C2) (P := P)
    hCb.le hP
  obtain ⟨a1, ha1⟩ := eventually_atTop.1 hev
  refine ⟨K, max (max aI aII) a1, hK, ?_⟩
  intro a ha Φ hΦ hnonneg
  have haI' : aI ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have haII' : aII ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have ha1' : a1 ≤ a := le_trans (le_max_right _ _) ha
  obtain ⟨h216, hδ0, hδ1, hsmall⟩ := ha1 a ha1'
  have ha100 : 100 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨hIint, hIle⟩ := haI a haI' Φ hΦ
  obtain ⟨hIIint, hIIle⟩ := haII a haII' Φ hΦ
  rw [l4T_eq_kappa, l4Tcut_eq_kappa] at hIint hIle hIIint hIIle
  have hnonneg' : ∀ p ∈ narOmega, (kappaStar - l4Delta K a) * a ≤ p.1 + p.2 →
      0 ≤ spinEvalT Φ p := by
    intro p hp h
    exact hnonneg p hp (by rw [l4T_eq_kappa]; exact h)
  have hsum_le : ∫ x in narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < (kappaStar - l4Delta K a) * a},
      (partISum Φ ((kappaStar - 11 / 12 * l4Delta K a) * a) x +
        partIITailSum Φ ((kappaStar - 11 / 12 * l4Delta K a) * a) x) ∂(nuV a) ≤
      (C1 + C2) * a ^ (-(5 : ℝ)) * M := by
    rw [integral_add hIint hIIint]
    nlinarith only [hIle, hIIle]
  have hmain := hcore ha100 hδ0 hδ1 hΦ hnonneg' (NV := (C1 + C2) * a ^ (-(5 : ℝ)) * M)
    (hIint.add hIIint) hsum_le
  have hX := mul_le_mul_of_nonneg_right
    (show (C4 * a ^ 3 * Real.exp (-17 * √a) +
        2 * Cb * (1 + (√(l4Delta K a / 6))⁻¹) ^ P * (a ^ 5 * Real.log (2 + a)) *
          Real.exp (-(a / 20)) +
        2 * C5 * a ^ 6 * Real.exp (-0.80 * a)) + 2 * (C1 + C2) * a ^ (-(5 : ℝ)) ≤ 1 / 2 from hsmall) hM0
  nlinarith only [hmain, hX]

/-- **Lemma L.4 (`spinnotes:L4`)**, in the form of the paper: there is no
`Φ ∈ Ā_spin` with `Φ_vac ≥ 0`, `M[Φ] > 0` and `Φ ≥ 0` on `Ω_0^ℤ(T)`,
`T = κ_* a - K a^{1/3} (log a)^{2/3}`, for all large `a = (c - 1)/12`
(conditional on `L4PartINuV`, `SpinZAuxEnclosure`). -/
theorem spinZ_L4 (E : SpinZAuxEnclosure) (hI : L4PartINuV) :
    ∃ K c0 : ℝ, 1 ≤ K ∧ ∀ a : ℝ, c0 ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      0 ≤ spinPhiVac a Φ → 0 < ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) →
      ¬ ∀ p ∈ narOmega,
        kappaStar * a - K * a ^ ((1 : ℝ) / 3) * Real.log a ^ ((2 : ℝ) / 3) ≤ p.1 + p.2 →
          0 ≤ spinEvalT Φ p := by
  obtain ⟨K, c0, hK, hcore⟩ := spinZ_L4_core E hI
  refine ⟨K, max c0 3, hK, fun a ha Φ hΦ hvac hM hfeas => ?_⟩
  have ha0 : 0 < a := by have := le_max_right c0 3; linarith
  have hlog : 0 ≤ Real.log a := Real.log_nonneg (by have := le_max_right c0 3; linarith)
  have h := hcore a (le_trans (le_max_left _ _) ha) hΦ (fun p hp hT => hfeas p hp (by
    rw [← l4T_eq ha0 hlog]; exact hT))
  linarith

/-- **Lemma L.4 in terms of the optimal integer-spin gap** (`eq:L22`): if the feasibility set
defining `T(Ā_spin; Ω_ℤ)` is non-empty (it is, by `spinThrInf_int_le_certified` of `SpinZAssembly`,
not imported here), `κ_* a - K a^{1/3}(log a)^{2/3} ≤ spinThrInf` for all large `a`
(conditional on `L4PartINuV`, `SpinZAuxEnclosure`). -/
theorem spinZ_L4_thr (E : SpinZAuxEnclosure) (hI : L4PartINuV) :
    ∃ K c0 : ℝ, 1 ≤ K ∧ ∀ a : ℝ, c0 ≤ a →
      {T : ℝ | 0 < T ∧ ∃ Φ, SpinIsFeasible (SpinTestClass a) integerSpinCone a T Φ}.Nonempty →
      kappaStar * a - K * a ^ ((1 : ℝ) / 3) * Real.log a ^ ((2 : ℝ) / 3) ≤
        spinThrInf (SpinTestClass a) integerSpinCone a := by
  obtain ⟨K, c0, hK, hcore⟩ := spinZ_L4_core E hI
  refine ⟨K, max c0 3, hK, fun a ha hne => ?_⟩
  have ha3 : 3 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hlog : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  unfold spinThrInf
  refine le_csInf hne fun T ⟨_, Φ, hΦc, hvac, hnn⟩ => ?_
  by_contra hlt
  have hlt' : T < l4T K a := by rw [l4T_eq ha0 hlog]; exact not_le.mp hlt
  have h := hcore a (le_trans (le_max_left _ _) ha) hΦc (fun p hp hT =>
    hnn p ⟨⟨hp.1, hp.2.1, by linarith⟩, hp.2.2⟩)
  have hM0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
  linarith

/-- `eq:L22` in the variable `c` (`a = (c - 1)/12`, `(1 + κ_*)(c-1)/12 = (c - 1)/Λ_V`):
`spinDeltaInt c ≥ (1 + κ_*) (c - 1)/12 - K ((c-1)/12)^{1/3} (log ((c-1)/12))^{2/3}`
(same hypotheses as `spinZ_L4_thr`). -/
theorem spinZ_L4_gap (E : SpinZAuxEnclosure) (hI : L4PartINuV) :
    ∃ K c0 : ℝ, 1 ≤ K ∧ ∀ c : ℝ, c0 ≤ c →
      {T : ℝ | 0 < T ∧ ∃ Φ, SpinIsFeasible (SpinTestClass ((c - 1) / 12)) integerSpinCone
        ((c - 1) / 12) T Φ}.Nonempty →
      (1 + kappaStar) * ((c - 1) / 12) - K * ((c - 1) / 12) ^ ((1 : ℝ) / 3) *
          Real.log ((c - 1) / 12) ^ ((2 : ℝ) / 3) ≤ spinDeltaInt c := by
  obtain ⟨K, a0, hK, h⟩ := spinZ_L4_thr E hI
  refine ⟨K, 12 * a0 + 1, hK, fun c hc hne => ?_⟩
  have ha : a0 ≤ (c - 1) / 12 := by linarith
  have := h ((c - 1) / 12) ha hne
  unfold spinDeltaInt
  linarith

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartIINuV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartIINuV

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.abs_spinEvalT_le_partSums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.abs_spinEvalT_le_partSums

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eqL24a_beff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eqL24a_beff

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l4_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l4_core

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_core

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_thr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_thr

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_gap

end FormalResearch.ModularBootstrap.Spin.SpinZ
