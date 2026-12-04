module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Site

/-!
# FIVE-U package E8, part 7: the amendment clause `E8vi` (first sample of the tapered Airy product)

`e8vi : E8vi` (unconditional, from `site_data`).  `W_D^tip(a_1; d) = -Ai'(a_1)² d R_1` (`first_sample_close`),
`R_1 = ∏_{k ≥ 2} ((a_1 - u_k)² + ε_{k,u}²)/(a_1 - a_k)²`, and every factor satisfies `|p_k - 1| ≤ C λ k^{-4/3}`
(`factor_close`, from `site_data`).  Hence `|R_1 - 1| ≤ e^{S} - 1 ≤ 2 S` with `S = C Z λ`, i.e. the stated `C |d| λ`
(which is `≤ C |d| (λ + c'^{-1} log c')`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Comb

/-- **`E8viOf D`**: the first sample of the tapered Airy product over `D : UpperDatum`
(`cts:Wtip-vac`, `cts:upper-vac`, `ctu:upper-transfer`). -/
def E8viOf (D : OuterStrip.UpperDatum) : Prop := UniformEst fun _ C P c d =>
  |(WtipOf D P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤
    C * |d| * (lam c + c⁻¹ * Real.log c)

/-- **The first sample, deterministic generic form** for any tail-admissible `(u, e)`. -/
theorem x1_close_of_tail {u e : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u e)
    {c d Cs Z : ℝ} (hCs0 : 0 ≤ Cs) (hZ0 : 0 ≤ Z)
    (hZ : ∀ s : Finset ℕ, ∑ m ∈ s, ((1 + 1 + m : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) ≤ Z) (hlam0 : 0 < lam c)
    (hlam : lam c ≤ 1 / (2 * ((3 * Cs + 2 * (Cs ^ 2 + Cs)) * Z + 1)))
    (hδ : ∀ k : ℕ, 2 ≤ k → |airyZero k - u k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hε : ∀ k : ℕ, 2 ≤ k → e k ^ 2 ≤ Cs * lam c) :
    |(airyWindowProd 1 (airyZero 1 - d) u e (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤
      (2 * (3 * Cs + 2 * (Cs ^ 2 + Cs)) * Z) * (|d| * lam c) := by
  set Cp : ℝ := 3 * Cs + 2 * (Cs ^ 2 + Cs) with hCp
  have hCp0 : 0 ≤ Cp := by positivity
  have hlam1 : lam c ≤ 1 := by
    refine hlam.trans ?_
    rw [div_le_one (by positivity)]
    nlinarith only [mul_nonneg hCp0 hZ0]
  have hfac : ∀ s : Finset ℕ, ∑ m ∈ s,
      |((airyZero 1 - u (1 + 1 + m)) ^ 2 + e (1 + 1 + m) ^ 2) /
        (airyZero 1 - airyZero (1 + 1 + m)) ^ 2 - 1| ≤ Cp * Z * lam c := by
    intro s
    calc _ ≤ ∑ m ∈ s, Cp * lam c * ((1 + 1 + m : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) :=
          Finset.sum_le_sum fun m _ => factor_close (k := 1 + 1 + m) (by omega) hlam0.le hlam1 hCs0 hCs0
            (hδ (1 + 1 + m) (by omega)) (hε (1 + 1 + m) (by omega))
      _ = Cp * lam c * ∑ m ∈ s, ((1 + 1 + m : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ Cp * lam c * Z := mul_le_mul_of_nonneg_left (hZ s) (mul_nonneg hCp0 hlam0.le)
      _ = Cp * Z * lam c := by ring
  have hmain := first_sample_close hH d (Cp * Z * lam c) hfac
  have hCZ : 0 ≤ Cp * Z := mul_nonneg hCp0 hZ0
  have hSle : Cp * Z * lam c ≤ 1 / 2 := by
    have h1 : Cp * Z * lam c ≤ Cp * Z * (1 / (2 * (Cp * Z + 1))) := mul_le_mul_of_nonneg_left hlam hCZ
    have h2 : Cp * Z * (1 / (2 * (Cp * Z + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith only [hCZ]
    exact h1.trans h2
  have hexp := exp_sub_one_le (mul_nonneg hCZ hlam0.le) hSle
  calc |(airyWindowProd 1 (airyZero 1 - d) u e (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d|
      ≤ |d| * (Real.exp (Cp * Z * lam c) - 1) := hmain
    _ ≤ |d| * (2 * (Cp * Z * lam c)) := mul_le_mul_of_nonneg_left hexp (abs_nonneg d)
    _ = (2 * Cp * Z) * (|d| * lam c) := by ring

/-- **The first sample, deterministic form over `D : UpperDatum`**. -/
theorem x1_closeOf (D : OuterStrip.UpperDatum) (P : UpperParams) {c d Cs Z : ℝ} (hCs0 : 0 ≤ Cs) (hZ0 : 0 ≤ Z)
    (hZ : ∀ s : Finset ℕ, ∑ m ∈ s, ((1 + 1 + m : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) ≤ Z) (hlam0 : 0 < lam c)
    (hlam : lam c ≤ 1 / (2 * ((3 * Cs + 2 * (Cs ^ 2 + Cs)) * Z + 1)))
    (hδ : ∀ k : ℕ, 2 ≤ k → |airyZero k - uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤
      Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hε : ∀ k : ℕ, 2 ≤ k → epsUOf D P c k ^ 2 ≤ Cs * lam c) :
    |(WtipOf D P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤
      (2 * (3 * Cs + 2 * (Cs ^ 2 + Cs)) * Z) * (|d| * lam c) :=
  x1_close_of_tail (wtip_tail_hypOf D P c) hCs0 hZ0 hZ hlam0 hlam hδ hε

/-- **The first sample, deterministic form**: from the site data (`Cs`) and `λ ≤ 1/(2(C_p Z + 1))`,
`|Re W(a_1; d)/Ai'(a_1)² + d| ≤ 2 C_p Z |d| λ` (`C_p = 3 C_s + 2(C_s² + C_s)`, `Z` a bound for the partial sums of `k^{-4/3}`). -/
theorem x1_close (P : UpperParams) {c d Cs Z : ℝ} (hCs0 : 0 ≤ Cs) (hZ0 : 0 ≤ Z)
    (hZ : ∀ s : Finset ℕ, ∑ m ∈ s, ((1 + 1 + m : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) ≤ Z) (hlam0 : 0 < lam c)
    (hlam : lam c ≤ 1 / (2 * ((3 * Cs + 2 * (Cs ^ 2 + Cs)) * Z + 1)))
    (hδ : ∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hε : ∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) :
    |(Wtip P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤
      (2 * (3 * Cs + 2 * (Cs ^ 2 + Cs)) * Z) * (|d| * lam c) :=
  x1_close_of_tail (wtip_tail_hyp P c) hCs0 hZ0 hZ hlam0 hlam hδ hε

/-- **`E8viOf D`**: the first sample of the tapered Airy product over `D : UpperDatum`
(`|W_D^{tip,(D)}(a_1; d)/Ai'(a_1)² + d| ≤ C |d| (λ + c'^{-1} log c')`). -/
theorem e8viOf (D : OuterStrip.UpperDatum) : E8viOf D := by
  obtain ⟨r0, hr0, hS⟩ := site_dataOf D
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨R, hR, fun P0 hP0 => ?_⟩
  obtain ⟨Cs, hCs, hP⟩ := hRP P0 hP0
  obtain ⟨Z, hZ0, hZ⟩ := sum_rpow_le
  have hCs0 : 0 ≤ Cs := by linarith
  set Cp : ℝ := 3 * Cs + 2 * (Cs ^ 2 + Cs) with hCp
  have hCp0 : 0 ≤ Cp := by positivity
  refine ⟨max 1 (2 * Cp * Z), le_max_left _ _, fun P hPP hRok => ?_⟩
  intro Dv hD
  obtain ⟨c0', hP1c⟩ := hP P hPP hRok Dv hD
  obtain ⟨cl, hcl1, hcl⟩ := lam_le_of_large (ε := 1 / (2 * (Cp * Z + 1))) (by positivity)
  refine ⟨max c0' cl, fun c hc d hd => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hcc0, hcl'⟩ := hc
  have hc1 : 1 ≤ c := hcl1.trans hcl'
  have hc0 : 0 < c := by linarith
  have hlam0 := lam_pos' hc0
  obtain ⟨hδ, hε⟩ := hP1c c hcc0 d hd
  have hmain := x1_closeOf D P (d := d) hCs0 hZ0 hZ hlam0 (hcl c hcl') hδ hε
  have ht : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.mpr hc0.le) (Real.log_nonneg hc1)
  show |(WtipOf D P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤ _
  have hM : 2 * Cp * Z ≤ max 1 (2 * Cp * Z) := le_max_right _ _
  have hM0 : 0 ≤ max 1 (2 * Cp * Z) := le_trans zero_le_one (le_max_left _ _)
  calc |(WtipOf D P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d|
      ≤ (2 * Cp * Z) * (|d| * lam c) := hmain
    _ ≤ max 1 (2 * Cp * Z) * (|d| * lam c) := mul_le_mul_of_nonneg_right hM (mul_nonneg (abs_nonneg d) hlam0.le)
    _ ≤ max 1 (2 * Cp * Z) * (|d| * (lam c + c⁻¹ * Real.log c)) := by
        apply mul_le_mul_of_nonneg_left _ hM0
        exact mul_le_mul_of_nonneg_left (by linarith only [ht]) (abs_nonneg d)
    _ = _ := by ring

/-- Virasoro specialisation of `E8viOf`. -/
theorem e8vi_of_virasoro (h : E8viOf OuterStrip.virasoroUpperDatum) : E8vi := by
  obtain ⟨r0, hr0, hS⟩ := h
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨{ R with ν0max := min R.ν0max (kTip / 10) }, lt_min hR (by positivity), fun P0 hP0 => ?_⟩
  have hok0 : R.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hRP P0 hok0
  obtain ⟨cv, -, hvir⟩ := wtipOf_virasoro_eventually P0 hν
  refine ⟨C, hC, fun P hPP hRok D hD => ?_⟩
  obtain ⟨c0', hP1c⟩ := hP P hPP ⟨hPP ▸ hok0, hRok.2.1, hRok.2.2⟩ D hD
  refine ⟨max c0' cv, fun c hc d hd => ?_⟩
  have h1 := hP1c c ((le_max_left _ _).trans hc) d hd
  obtain ⟨-, -, hW, -, -, -⟩ := hvir c ((le_max_right _ _).trans hc)
  simpa only [hW P hPP d] using h1

/-- **`E8vi`: the first sample of the tapered Airy product** (`|W_D^tip(a_1; d)/Ai'(a_1)² + d| ≤ C |d| (λ + c'^{-1} log c')`). -/
theorem e8vi : E8vi := e8vi_of_virasoro (e8viOf OuterStrip.virasoroUpperDatum)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.x1_closeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms x1_closeOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.x1_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms x1_close

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8viOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8viOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8vi

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
