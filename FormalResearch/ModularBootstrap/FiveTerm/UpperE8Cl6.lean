module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Circ3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Shell

/-!
# FIVE-U package E8, part 24: the local quadrature clause `E8 (iv)` (`cts:Wtip-local`)

`e8cl6 : UniformEstBuf E8Cl6`: the good radius `R_N` (`good_circle_N`) with clearance `N^{-1/3}/3 ≥ N^{-1/3}/C`, the reduction of the
finite-disc quadrature to the angular integrals of `‖W - f_*‖/e` (`wtip_local_of_circle`) and their estimate
`≤ K N^{-4/3} log (2N)/R` (`circle_main`, with `K_d = K_e = C_s` from `site_data` and `K_l = ν_0^{2/3} k_tip^{-2/3}`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `λ ≤ K_l N^{-2/3}` with `K_l = ν_0^{2/3} k_tip^{-2/3}`. -/
lemma lam_le_Kl (P0 : CutoffParams) {c : ℝ} (hc : 0 < c) (hN : 1 ≤ Nsplit P0 c) :
    lam c ≤ (P0.ν0 ^ (2 / 3 : ℝ) * (kTip ^ (2 / 3 : ℝ))⁻¹) * (Nsplit P0 c : ℝ) ^ (-(2 / 3) : ℝ) := by
  have hν := P0.ν0_pos
  have hk := kTip_pos
  have hN0 : (0 : ℝ) < Nsplit P0 c := by exact_mod_cast hN
  have hle : (Nsplit P0 c : ℝ) ≤ P0.ν0 * c := Nat.floor_le (by positivity)
  have h1 : (P0.ν0 * c) ^ (-(2 / 3) : ℝ) ≤ (Nsplit P0 c : ℝ) ^ (-(2 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hN0 hle (by norm_num)
  have h2 : (P0.ν0 * c) ^ (-(2 / 3) : ℝ) = P0.ν0 ^ (-(2 / 3) : ℝ) * (kTip ^ (2 / 3 : ℝ) * lam c) := by
    rw [Real.mul_rpow hν.le hc.le, cpow_eq_lam hc]
  have hp : 0 < P0.ν0 ^ (2 / 3 : ℝ) * (kTip ^ (2 / 3 : ℝ))⁻¹ := by positivity
  have h3 : P0.ν0 ^ (2 / 3 : ℝ) * (kTip ^ (2 / 3 : ℝ))⁻¹ * (P0.ν0 ^ (-(2 / 3) : ℝ) * (kTip ^ (2 / 3 : ℝ) * lam c)) = lam c := by
    rw [Real.rpow_neg hν.le]
    have : kTip ^ (2 / 3 : ℝ) ≠ 0 := by positivity
    have : P0.ν0 ^ (2 / 3 : ℝ) ≠ 0 := by positivity
    field_simp
  calc lam c = _ := h3.symm
    _ ≤ _ := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hp.le

/-- `|d| ≤ D c^{-4/3} log c` is eventually `≤ N_split^{-1/3}`. -/
lemma d_le_Ninv (P0 : CutoffParams) {D : ℝ} (hD : 0 < D) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
      1 ≤ Nsplit P0 c → |d| ≤ (Nsplit P0 c : ℝ) ^ (-(1 / 3) : ℝ) := by
  have hν := P0.ν0_pos
  set y : ℝ := 3 * D * P0.ν0 ^ (1 / 3 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  refine ⟨max 1 (y ^ (3 / 2 : ℝ)), le_max_left _ _, fun c hc d hd hN => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hd1 : |d| ≤ 3 * D * c⁻¹ := by
    have hlog : Real.log c ≤ c ^ (1 / 3 : ℝ) / (1 / 3) := Real.log_le_rpow_div hc0.le (by norm_num)
    have e : c ^ (-(4 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = c⁻¹ := by
      rw [← Real.rpow_add hc0, show (-(4 / 3) : ℝ) + 1 / 3 = -1 by norm_num, Real.rpow_neg_one]
    have hp : 0 ≤ c ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
    calc |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c := hd
      _ ≤ D * c ^ (-(4 / 3) : ℝ) * (c ^ (1 / 3 : ℝ) / (1 / 3)) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg hD.le hp)
      _ = 3 * D * (c ^ (-(4 / 3) : ℝ) * c ^ (1 / 3 : ℝ)) := by ring
      _ = 3 * D * c⁻¹ := by rw [e]
  have hN0 : (0 : ℝ) < Nsplit P0 c := by exact_mod_cast hN
  have hle : (Nsplit P0 c : ℝ) ≤ P0.ν0 * c := Nat.floor_le (by positivity)
  have h1 : (P0.ν0 * c) ^ (-(1 / 3) : ℝ) ≤ (Nsplit P0 c : ℝ) ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hN0 hle (by norm_num)
  refine hd1.trans (le_trans ?_ h1)
  -- `3 D c^{-1} ≤ (ν_0 c)^{-1/3}`
  have hc23 : y ≤ c ^ (2 / 3 : ℝ) := by
    have h1 : y ^ (3 / 2 : ℝ) ≤ c := (le_max_right _ _).trans hc
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hy0 _) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rwa [← Real.rpow_mul hy0, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one] at h2
  have e1 : c⁻¹ = c ^ (-(2 / 3) : ℝ) * c ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_add hc0, show (-(2 / 3) : ℝ) + -(1 / 3) = -1 by norm_num, Real.rpow_neg_one]
  have e2 : (P0.ν0 * c) ^ (-(1 / 3) : ℝ) = P0.ν0 ^ (-(1 / 3) : ℝ) * c ^ (-(1 / 3) : ℝ) :=
    Real.mul_rpow hν.le hc0.le
  have hq : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hnu : 0 < P0.ν0 ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hν _
  have hcm : 0 ≤ c ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  have h3 : 3 * D * c ^ (-(2 / 3) : ℝ) ≤ P0.ν0 ^ (-(1 / 3) : ℝ) := by
    rw [Real.rpow_neg hc0.le, Real.rpow_neg hν.le, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hq hnu]
    nlinarith only [hc23, hnu, hq, hy]
  rw [e1, e2]
  nlinarith only [mul_le_mul_of_nonneg_right h3 hcm]

/-- **`E8 (iv)` over `D : UpperDatum`**: the good Airy radius and the finite-disc quadrature. -/
theorem e8cl6Of (D : OuterStrip.UpperDatum) : UniformEstBuf (E8Cl6Of D) := by
  obtain ⟨r0, hr0, hS⟩ := site_dataOf D
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨R, hR, fun P0 hP0 => ?_⟩
  obtain ⟨Cs, hCs, hP⟩ := hRP P0 hP0
  have hCs0 : 0 ≤ Cs := by linarith
  have hν := P0.ν0_pos
  have hk := kTip_pos
  set Kl : ℝ := P0.ν0 ^ (2 / 3 : ℝ) * (kTip ^ (2 / 3 : ℝ))⁻¹ with hKl
  have hKl0 : 0 ≤ Kl := by positivity
  obtain ⟨K, hK0, hKm⟩ := circle_main Cs Cs Kl
  refine ⟨max 3 (30 * √π * K), le_trans (by norm_num) (le_max_left _ _), fun P hPP hRok => ⟨0, le_rfl, fun Dv hD => ?_⟩⟩
  obtain ⟨c0', hP1c⟩ := hP P hPP hRok Dv hD
  obtain ⟨cl, hcl1, hcl⟩ := lam_le_of_large (ε := 1) one_pos
  subst hPP
  obtain ⟨c1, hc11, hc1d⟩ := d_le_Ninv P.toCutoffParams hD
  refine ⟨max (max c0' cl) (max c1 (11 / P.ν0)), fun c hc d hd => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcc0, hcl'⟩, hcc1, hcν⟩ := hc
  have hc1 : 1 ≤ c := hcl1.trans hcl'
  have hc0 : 0 < c := by linarith
  have hν0 : 11 ≤ P.ν0 * c := by
    have := (div_le_iff₀ hν).mp hcν
    linarith
  have hN10 : 10 ≤ Nsplit P.toCutoffParams c := by
    refine Nat.le_floor ?_
    push_cast
    linarith
  obtain ⟨hδ, hε⟩ := hP1c c hcc0 d hd
  have hlam1 : lam c ≤ 1 := hcl c hcl'
  have hlamN := lam_le_Kl P.toCutoffParams hc0 (by omega)
  have hd' := hc1d c hcc1 d hd (by omega)
  obtain ⟨Rr, h1, h2, h3, h4, -, hDc, hgood⟩ := good_circle_N hN10
  have hCirc : CircHyp (Nsplit P.toCutoffParams c) Rr
      (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c) Cs Cs Kl (lam c) :=
    ⟨hN10, h1, h2, h3, h4, hCs0, hCs0, hKl0, lam_pos' hc0, hlam1, hlamN, hδ, hε, wtip_tail_hypOf D P c⟩
  obtain ⟨hg1, hg2, hI1, hI2⟩ := hKm hCirc d hd'
  dsimp only [E8Cl6Of]
  have hCc : (3 : ℝ) ≤ max 3 (30 * √π * K) := le_max_left _ _
  have hC3 : (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) / max 3 (30 * √π * K) ≤
      (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) / 3 :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num) hCc
  refine ⟨Rr, h1, h2, hC3.trans h3, hC3.trans h4, fun A M ⟨R', hRR', hA⟩ hAM => ?_⟩
  have hRr : 0 < Rr := lt_of_le_of_lt (abs_nonneg _) h1
  have hM0 : 0 ≤ M := by
    have := hAM (Rr : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRr])
    exact (norm_nonneg _).trans this
  have key := wtip_local_of_circleOf D P c d hDc hRR' (fun u hu => (hgood u hu).2.1) (fun u hu => (hgood u hu).2.2) hA hAM
    hg1 hg2 hI1 hI2
  refine key.trans ?_
  set Z := (Nsplit P.toCutoffParams c : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * (Nsplit P.toCutoffParams c : ℝ)) with hZ
  have hlog : 0 ≤ Real.log (2 * (Nsplit P.toCutoffParams c : ℝ)) :=
    Real.log_nonneg (by have : (10 : ℝ) ≤ Nsplit P.toCutoffParams c := by exact_mod_cast hN10
                        linarith)
  have hZ0 : 0 ≤ Z := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlog
  have e : Rr / 2 * (30 * √π * M * (K * (Z / Rr) + K * (Z / Rr))) = 30 * √π * K * M * Z := by
    field_simp
    ring
  rw [e]
  have h30 : 30 * √π * K ≤ max 3 (30 * √π * K) := le_max_right _ _
  calc 30 * √π * K * M * Z = (30 * √π * K) * (M * Z) := by ring
    _ ≤ max 3 (30 * √π * K) * (M * Z) := mul_le_mul_of_nonneg_right h30 (mul_nonneg hM0 hZ0)
    _ = _ := by ring

/-- Virasoro specialisation of `e8cl6Of`. -/
theorem e8cl6_of_virasoro (h : UniformEstBuf (E8Cl6Of OuterStrip.virasoroUpperDatum)) : UniformEstBuf E8Cl6 := by
  obtain ⟨r0, hr0, hS⟩ := h
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨{ R with ν0max := min R.ν0max (kTip / 10) }, lt_min hR (by positivity), fun P0 hP0 => ?_⟩
  have hok0 : R.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hRP P0 hok0
  obtain ⟨cv, -, hvir⟩ := wtipOf_virasoro_eventually P0 hν
  refine ⟨C, hC, fun P hPP hRok => ?_⟩
  obtain ⟨C', hC', hD⟩ := hP P hPP ⟨hPP ▸ hok0, hRok.2.1, hRok.2.2⟩
  refine ⟨C', hC', fun Dv hDv => ?_⟩
  obtain ⟨c0', hP1c⟩ := hD Dv hDv
  refine ⟨max c0' cv, fun c hc d hd => ?_⟩
  have h1 := hP1c c ((le_max_left _ _).trans hc) d hd
  obtain ⟨-, -, hW, -, -, -⟩ := hvir c ((le_max_right _ _).trans hc)
  simpa only [E8Cl6Of, E8Cl6, hW P hPP d] using h1

/-- **`E8 (iv)`**: the good Airy radius and the finite-disc quadrature. -/
theorem e8cl6 : UniformEstBuf E8Cl6 := e8cl6_of_virasoro (e8cl6Of OuterStrip.virasoroUpperDatum)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8cl6Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cl6Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8cl6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cl6

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
