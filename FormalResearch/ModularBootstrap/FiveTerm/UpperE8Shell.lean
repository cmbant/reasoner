module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8I
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Pos
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Delta

/-!
# FIVE-U package E8, part 9: assembling `E8` from its clauses in the `UniformEstBuf` shell

* `UniformEst.toBuf`: a `UniformEst` statement is a `UniformEstBuf` statement not using the second constant (`C' = 0`);
* `UniformEstBuf.and`: conjunction of two `UniformEstBuf` estimates (constants merged by `max`; each statement must be
  monotone in `C` and `C'`, for `c ≥ 1`, `C ≥ 1`, `C' ≥ 0`); this is `UniformEst.and` (`UpperE3Shell`) with the second constant;
* `E8Cl1 … E8Cl7`: the seven clauses of `E8` (verbatim from `UpperEstimates.lean`: (i) envelope; (ii) vacuum integral;
  (iii-sign) `Π_n(0) ≥ 0`; (ii-`n_0`) `∑_{n ≤ n_0} Π_n(0) ≤ C' c^{-1/3} δ`; (iii) cell asymptotics; (iv) local quadrature;
  (v) tail), each with its monotonicity in `(C, C')`;
* `e8_of_clauses`: `E8` from the seven clause estimates (clause (iii) enters as `E8Cl5P = E8Cl5 ∧ E8Cl5Pos`,
  carrying `coshm1 ≥ 0` on `n_0 < n ≤ 2N`, which makes it monotone in the constants for `c ≥ 1`).

Class: proved (assembly).
-/

@[expose] public section

open Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special

/-! ### 1. Shell combinators -/

/-- A `UniformEst` statement is a `UniformEstBuf` statement with `C' = 0`. -/
theorem UniformEst.toBuf {S : ℝ → ℝ → UpperParams → ℝ → ℝ → Prop} (h : UniformEst S) :
    UniformEstBuf fun rs C _ P c d => S rs C P c d := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, h⟩ := h rs hrs hsr
  refine ⟨R, hR, fun P₀ hP₀ => ?_⟩
  obtain ⟨C, hC, h⟩ := h P₀ hP₀
  refine ⟨C, hC, fun P hP hPR => ⟨0, le_rfl, fun D hD => ?_⟩⟩
  exact h P hP hPR D hD

/-- Weakening of a `UniformEstBuf` statement for `c` large. -/
theorem UniformEstBuf.imp {S T : ℝ → ℝ → ℝ → UpperParams → ℝ → ℝ → Prop} (h : UniformEstBuf S)
    (hST : ∃ c₁ : ℝ, ∀ rs C C' P c d, c₁ ≤ c → S rs C C' P c d → T rs C C' P c d) : UniformEstBuf T := by
  obtain ⟨c₁, hST⟩ := hST
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, h⟩ := h rs hrs hsr
  refine ⟨R, hR, fun P₀ hP₀ => ?_⟩
  obtain ⟨C, hC, h⟩ := h P₀ hP₀
  refine ⟨C, hC, fun P hP hPR => ?_⟩
  obtain ⟨C', hC', h⟩ := h P hP hPR
  refine ⟨C', hC', fun D hD => ?_⟩
  obtain ⟨c₀, h⟩ := h D hD
  exact ⟨max c₀ c₁, fun c hc d hd => hST _ _ _ _ _ _ ((le_max_right _ _).trans hc)
    (h c ((le_max_left _ _).trans hc) d hd)⟩

/-- Conjunction of two `UniformEstBuf` estimates whose statements are monotone in both constants. -/
theorem UniformEstBuf.and {S T : ℝ → ℝ → ℝ → UpperParams → ℝ → ℝ → Prop} (h₁ : UniformEstBuf S)
    (h₂ : UniformEstBuf T)
    (hS : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
      S rs C C' P c d → S rs D D' P c d)
    (hT : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
      T rs C C' P c d → T rs D D' P c d) :
    UniformEstBuf fun rs C C' P c d => S rs C C' P c d ∧ T rs C C' P c d := by
  obtain ⟨r₁, hr₁, h₁⟩ := h₁
  obtain ⟨r₂, hr₂, h₂⟩ := h₂
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun rs hrs hsr => ?_⟩
  obtain ⟨R₁, hR₁, h₁⟩ := h₁ rs hrs (hsr.trans (min_le_left _ _))
  obtain ⟨R₂, hR₂, h₂⟩ := h₂ rs hrs (hsr.trans (min_le_right _ _))
  let R : ParamRange :=
    ⟨min R₁.ν0max R₂.ν0max, fun ν => max (R₁.Kmin ν) (R₂.Kmin ν),
      max R₁.CIlin R₂.CIlin, max R₁.n0min R₂.n0min⟩
  refine ⟨R, lt_min hR₁ hR₂, fun P₀ hP₀ => ?_⟩
  have hP₁ : R₁.ok0 P₀ := ⟨hP₀.1.trans (min_le_left _ _), (le_max_left _ _).trans hP₀.2⟩
  have hP₂ : R₂.ok0 P₀ := ⟨hP₀.1.trans (min_le_right _ _), (le_max_right _ _).trans hP₀.2⟩
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ P₀ hP₁
  obtain ⟨C₂, hC₂, h₂⟩ := h₂ P₀ hP₂
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun P hP hPR => ?_⟩
  have hPR₁ : R₁.ok P :=
    ⟨hP ▸ hP₁, (add_le_add le_rfl (le_max_left _ _)).trans hPR.2.1, (le_max_left _ _).trans hPR.2.2⟩
  have hPR₂ : R₂.ok P :=
    ⟨hP ▸ hP₂, (add_le_add le_rfl (le_max_right _ _)).trans hPR.2.1, (le_max_right _ _).trans hPR.2.2⟩
  obtain ⟨C₁', hC₁', h₁⟩ := h₁ P hP hPR₁
  obtain ⟨C₂', hC₂', h₂⟩ := h₂ P hP hPR₂
  refine ⟨max C₁' C₂', hC₁'.trans (le_max_left _ _), fun D hD => ?_⟩
  obtain ⟨c₁, h₁⟩ := h₁ D hD
  obtain ⟨c₂, h₂⟩ := h₂ D hD
  refine ⟨max (max c₁ c₂) 1, fun c hc d hd => ?_⟩
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc12 : max c₁ c₂ ≤ c := (le_max_left _ _).trans hc
  exact ⟨hS _ _ _ _ _ _ _ _ hc1 hC₁ (le_max_left _ _) hC₁' (le_max_left _ _)
      (h₁ c ((le_max_left _ _).trans hc12) d hd),
    hT _ _ _ _ _ _ _ _ hc1 hC₂ (le_max_right _ _) hC₂' (le_max_right _ _)
      (h₂ c ((le_max_right _ _).trans hc12) d hd)⟩

/-! ### 2. The clauses of `E8` -/

/-- **`E8` (i)**: the envelope. -/
def E8Cl1 (_rs C _C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  ∀ u : ℂ, ‖Wtip P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u

/-- **`E8` (ii)**: integrability and the vacuum integral. -/
def E8Cl2 (_rs C _C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  Integrable (fun u : ℝ => (Wtip P c d (u : ℂ)).re) ∧
    |(∫ u : ℝ, (Wtip P c d (u : ℂ)).re) + d - ∑ n ∈ Finset.Icc 2 (2 * N), Pi0 P c n| ≤
      C * (|d| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ))

/-- **`E8` (iii-sign)**: `Π_n(0) ≥ 0`. -/
def E8Cl3 (_rs _C _C' : ℝ) (P : UpperParams) (c _d : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → 0 ≤ Pi0 P c n

/-- **`E8` (ii), the low cells**: `∑_{n ≤ n_0} Π_n(0) ≤ C' c^{-1/3} δ`. -/
def E8Cl4 (_rs _C C' : ℝ) (P : UpperParams) (c _d : ℝ) : Prop :=
  ∑ n ∈ Finset.Icc 2 P.n0, Pi0 P c n ≤ C' * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c

/-- **`E8` (iii)**: the cell asymptotics. -/
def E8Cl5 (_rs C C' : ℝ) (P : UpperParams) (c _d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  ∀ n : ℕ, P.n0 < n → n ≤ 2 * N →
      |Pi0 P c n - (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
          (coshm1 P c n)| ≤
        (C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
            lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + (if N < n then 1 / ((2 * N - n : ℝ) + 1) else 0)) +
          C' * (c⁻¹ * Real.log c / (|(n : ℝ) - N| + 1))) *
          ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1 P c n) +
        (if N < n then C * (n : ℝ) ^ (-(10 / 3) : ℝ) else 0)

/-- **`E8` (iv)**: the good Airy radius and the finite-disc quadrature. -/
def E8Cl6 (_rs C _C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  ∃ R : ℝ, |airyZero N| < R ∧ R < |airyZero (N + 1)| ∧
      (N : ℝ) ^ (-(1 / 3) : ℝ) / C ≤ R - |airyZero N| ∧ (N : ℝ) ^ (-(1 / 3) : ℝ) / C ≤ |airyZero (N + 1)| - R ∧
      ∀ (A : ℂ → ℂ) (M : ℝ), (∃ R' : ℝ, R < R' ∧ DifferentiableOn ℂ A (ball (0 : ℂ) R')) →
        (∀ u : ℂ, ‖u‖ = R → ‖A u‖ ≤ M) →
        ‖(∫ u : ℝ in (-R)..R, A (u : ℂ) * (Wtip P c d (u : ℂ) - fAiry (u : ℂ))) -
            ∑ k ∈ Finset.Icc 1 N, A (airyZero k : ℂ) * ((Wtip P c d (airyZero k : ℂ)) / (airyAi' (airyZero k) ^ 2 : ℝ))‖ ≤
          C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N)

/-- **`E8` (v)**: the tail beyond `σ_split`. -/
def E8Cl7 (_rs C _C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  let σs := sigmaHat P0 c (xsplit P0 c)
  IntegrableOn (fun s : ℝ => kappaComb * (Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)).re) (Ioi σs) ∧
   |(∫ s in Ioi σs, kappaComb * (Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)).re) -
        (1 / (π * Real.sqrt kappaComb) * σs ^ (-(1 / 2) : ℝ) +
          |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) * σs ^ (-(3 / 2) : ℝ) +
          ∑ n ∈ Finset.Icc (N + 1) (2 * N), Pi0 P c n)| ≤ C * c ^ (-(4 / 3) : ℝ) * Real.log c

/-! ### 3. Monotonicity in the constants -/

lemma lam_nonneg' {c : ℝ} (hc : 1 ≤ c) : 0 ≤ lam c := (lam_pos' (by linarith)).le

lemma E8Cl1_mono : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8Cl1 rs C C' P c d → E8Cl1 rs D D' P c d := by
  intro rs C C' D D' P c d _ _ hCD _ _ h u
  have hnn : 0 ≤ (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (airyEnv_pos u).le
  calc ‖Wtip P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u := h u
    _ = C * ((1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) := by ring
    _ ≤ D * ((1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) := mul_le_mul_of_nonneg_right hCD hnn
    _ = _ := by ring

lemma E8Cl2_mono : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8Cl2 rs C C' P c d → E8Cl2 rs D D' P c d := by
  intro rs C C' D D' P c d hc _ hCD _ _ ⟨hi, h⟩
  refine ⟨hi, h.trans (mul_le_mul_of_nonneg_right hCD ?_)⟩
  have h1 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.log_nonneg hc)
  have h2 := lam_nonneg' hc
  have h3 : 0 ≤ c ^ (-(7 / 3) : ℝ) := Real.rpow_nonneg (by linarith) _
  have := abs_nonneg d
  positivity

lemma E8Cl3_mono : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8Cl3 rs C C' P c d → E8Cl3 rs D D' P c d := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

lemma E8Cl4_mono : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8Cl4 rs C C' P c d → E8Cl4 rs D D' P c d := by
  intro rs C C' D D' P c d hc _ _ _ hCD h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD ?_) ?_)
  · exact Real.rpow_nonneg (by linarith) _
  · have := P.Kδ_pos
    have : 0 ≤ Real.log c := Real.log_nonneg hc
    unfold delta
    have : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg (by linarith) _
    positivity

lemma E8Cl6_mono : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8Cl6 rs C C' P c d → E8Cl6 rs D D' P c d := by
  intro rs C C' D D' P c d hc hC hCD _ _ ⟨R, h1, h2, h3, h4, h5⟩
  have hN : 0 ≤ (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdiv : (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) / D ≤
      (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) / C :=
    div_le_div_of_nonneg_left hN (by linarith) hCD
  refine ⟨R, h1, h2, hdiv.trans h3, hdiv.trans h4, fun A M hA hM => ?_⟩
  refine (h5 A M hA hM).trans ?_
  have hM0 : 0 ≤ M := by
    have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg _) h1
    have := hM (R : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0])
    exact (norm_nonneg _).trans this
  have hlog : 0 ≤ Real.log (2 * (Nsplit P.toCutoffParams c : ℝ)) := by
    rcases Nat.eq_zero_or_pos (Nsplit P.toCutoffParams c) with h0 | h0
    · simp [h0]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ Nsplit P.toCutoffParams c := by exact_mod_cast h0
                                linarith)
  have hq : 0 ≤ M * (Nsplit P.toCutoffParams c : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * (Nsplit P.toCutoffParams c : ℝ)) :=
    mul_nonneg (mul_nonneg hM0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hlog
  calc C * M * (Nsplit P.toCutoffParams c : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))
      = C * (M * (Nsplit P.toCutoffParams c : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) := by ring
    _ ≤ D * (M * (Nsplit P.toCutoffParams c : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) :=
        mul_le_mul_of_nonneg_right hCD hq
    _ = _ := by ring

lemma E8Cl7_mono : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8Cl7 rs C C' P c d → E8Cl7 rs D D' P c d := by
  intro rs C C' D D' P c d hc _ hCD _ _ ⟨hi, h⟩
  refine ⟨hi, h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD ?_) ?_)⟩
  · exact Real.rpow_nonneg (by linarith) _
  · exact Real.log_nonneg hc

/-- Positivity of the heights `cosh(2π η_n) - 1` on the cell range of clause (iii) (a consequence of `E1` for `c` large, but false
for arbitrary `c ≥ 1`; it is what makes `E8Cl5` monotone in `C`). -/
def E8Cl5Pos (P : UpperParams) (c : ℝ) : Prop :=
  ∀ n : ℕ, P.n0 < n → n ≤ 2 * Nsplit P.toCutoffParams c → 0 ≤ coshm1 P c n

/-- Clause (iii) together with the positivity of its main term (the form in which it enters `e8_of_clauses`). -/
def E8Cl5P (rs C C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop := E8Cl5 rs C C' P c d ∧ E8Cl5Pos P c

lemma E8Cl5P_mono : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8Cl5P rs C C' P c d → E8Cl5P rs D D' P c d := by
  intro rs C C' D D' P c d hc _ hCD hC' hCD' ⟨h, hpos⟩
  refine ⟨fun n hn hn2 => ?_, hpos⟩
  have hn1 : 1 ≤ n := by omega
  have h1 := h n hn hn2
  have hlam := lam_nonneg' hc
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hlt : |airyZero 1| ≤ |airyZero n| := by
    rw [abs_of_neg (airyZero_neg 1), abs_of_neg (airyZero_neg n)]
    rcases Nat.eq_or_lt_of_le hn1 with h' | h'
    · rw [← h']
    · have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl h'
      linarith
  have hM : 0 ≤ (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1 P c n :=
    mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by linarith))) (hpos n hn hn2)
  have hrel : 0 ≤ ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
      lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + (if Nsplit P.toCutoffParams c < n then 1 / ((2 * (Nsplit P.toCutoffParams c : ℝ) - n : ℝ) + 1) else 0)) := by
    have h1 : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg hn0 _
    have h2 : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := mul_nonneg hlam (Real.rpow_nonneg hn0 _)
    have h3 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.log_nonneg hc)
    have h4 : 0 ≤ lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) := by
      have hn' : (P.n0 : ℝ) < n := by exact_mod_cast hn
      exact div_nonneg (mul_nonneg hlam (Real.rpow_nonneg hn0 _)) (by linarith)
    have h5 : 0 ≤ (if Nsplit P.toCutoffParams c < n then 1 / ((2 * (Nsplit P.toCutoffParams c : ℝ) - n : ℝ) + 1) else 0) := by
      split_ifs with hN
      · have : (n : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * Nsplit P.toCutoffParams c)
        exact div_nonneg zero_le_one (by linarith)
      · exact le_rfl
    linarith
  refine h1.trans ?_
  have hn10 : 0 ≤ (n : ℝ) ^ (-(10 / 3) : ℝ) := Real.rpow_nonneg hn0 _
  have hloc : 0 ≤ c⁻¹ * Real.log c / (|(n : ℝ) - Nsplit P.toCutoffParams c| + 1) :=
    div_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.log_nonneg hc)) (by positivity)
  have e1 := mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right hCD hrel) (mul_le_mul_of_nonneg_right hCD' hloc)) hM
  have e2 : (if Nsplit P.toCutoffParams c < n then C * (n : ℝ) ^ (-(10 / 3) : ℝ) else 0) ≤
      (if Nsplit P.toCutoffParams c < n then D * (n : ℝ) ^ (-(10 / 3) : ℝ) else 0) := by
    split_ifs
    · exact mul_le_mul_of_nonneg_right hCD hn10
    · exact le_rfl
  exact add_le_add e1 e2

/-! ### 4. Assembly -/

/-- **`E8` from its clauses.**  Clause (iii) enters together with the positivity of its heights (`E8Cl5P`), which makes it monotone in `C`. -/
theorem e8_of_clauses (h1 : UniformEstBuf E8Cl1) (h2 : UniformEstBuf E8Cl2) (h3 : UniformEstBuf E8Cl3)
    (h4 : UniformEstBuf E8Cl4) (h5 : UniformEstBuf E8Cl5P)
    (h6 : UniformEstBuf E8Cl6) (h7 : UniformEstBuf E8Cl7) : E8 := by
  have a67 := UniformEstBuf.and h6 h7 E8Cl6_mono E8Cl7_mono
  have a567 := UniformEstBuf.and h5 a67 E8Cl5P_mono
    (fun rs C C' D D' P c d hc hC hCD hC' hCD' h =>
      ⟨E8Cl6_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.1, E8Cl7_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2⟩)
  have a4567 := UniformEstBuf.and h4 a567 E8Cl4_mono
    (fun rs C C' D D' P c d hc hC hCD hC' hCD' h =>
      ⟨E8Cl5P_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.1,
        E8Cl6_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.1, E8Cl7_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2⟩)
  have a34567 := UniformEstBuf.and h3 a4567 E8Cl3_mono
    (fun rs C C' D D' P c d hc hC hCD hC' hCD' h =>
      ⟨E8Cl4_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.1,
        E8Cl5P_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.1,
        E8Cl6_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.1,
        E8Cl7_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.2⟩)
  have a234567 := UniformEstBuf.and h2 a34567 E8Cl2_mono
    (fun rs C C' D D' P c d hc hC hCD hC' hCD' h =>
      ⟨E8Cl3_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.1,
        E8Cl4_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.1,
        E8Cl5P_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.1,
        E8Cl6_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.2.1,
        E8Cl7_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.2.2⟩)
  have all := UniformEstBuf.and h1 a234567 E8Cl1_mono
    (fun rs C C' D D' P c d hc hC hCD hC' hCD' h =>
      ⟨E8Cl2_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.1,
        E8Cl3_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.1,
        E8Cl4_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.1,
        E8Cl5P_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.2.1,
        E8Cl6_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.2.2.1,
        E8Cl7_mono _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.2.2.2⟩)
  refine UniformEstBuf.imp all ⟨0, fun rs C C' P c d _ h => ?_⟩
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- A statement true for all parameters is a `UniformEst`. -/
theorem UniformEst.of_forall {S : ℝ → ℝ → UpperParams → ℝ → ℝ → Prop} (h : ∀ rs C P c d, S rs C P c d) :
    UniformEst S :=
  ⟨1, one_pos, fun _ _ _ => ⟨⟨1, fun _ => 0, 0, 0⟩, one_pos, fun _ _ =>
    ⟨1, le_rfl, fun _ _ _ _ _ => ⟨0, fun _ _ _ _ => h _ _ _ _ _⟩⟩⟩⟩

/-- **`E8Of D`**: full tapered Airy product contract over `D : OuterStrip.UpperDatum`
(`cts:shifted-langer` (2), `cts:Wtip-vac`, `cts:Wtip-local`, `cts:Wtip-tail`, `ctu:upper-transfer`). -/
def E8Of (D : OuterStrip.UpperDatum) : Prop := UniformEstBuf fun _ C C' P c d =>
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  (∀ u : ℂ, ‖WtipOf D P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) ∧
  (Integrable (fun u : ℝ => (WtipOf D P c d (u : ℂ)).re) ∧
    |(∫ u : ℝ, (WtipOf D P c d (u : ℂ)).re) + d - ∑ n ∈ Finset.Icc 2 (2 * N), Pi0Of D P c n| ≤
      C * (|d| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ))) ∧
  (∀ n : ℕ, 2 ≤ n → 0 ≤ Pi0Of D P c n) ∧
  ∑ n ∈ Finset.Icc 2 P.n0, Pi0Of D P c n ≤ C' * c ^ (-(1 / 3) : ℝ) * delta P0 c ∧
  (∀ n : ℕ, P.n0 < n → n ≤ 2 * N →
      |Pi0Of D P c n - (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
          (OuterStrip.coshm1Of D P c n)| ≤
        (C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
            lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + (if N < n then 1 / ((2 * N - n : ℝ) + 1) else 0)) +
          C' * (c⁻¹ * Real.log c / (|(n : ℝ) - N| + 1))) *
          ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
            OuterStrip.coshm1Of D P c n) +
        (if N < n then C * (n : ℝ) ^ (-(10 / 3) : ℝ) else 0)) ∧
  (∃ R : ℝ, |airyZero N| < R ∧ R < |airyZero (N + 1)| ∧
      (N : ℝ) ^ (-(1 / 3) : ℝ) / C ≤ R - |airyZero N| ∧ (N : ℝ) ^ (-(1 / 3) : ℝ) / C ≤ |airyZero (N + 1)| - R ∧
      ∀ (A : ℂ → ℂ) (M : ℝ), (∃ R' : ℝ, R < R' ∧ DifferentiableOn ℂ A (ball (0 : ℂ) R')) →
        (∀ u : ℂ, ‖u‖ = R → ‖A u‖ ≤ M) →
        ‖(∫ u : ℝ in (-R)..R, A (u : ℂ) * (WtipOf D P c d (u : ℂ) - fAiry (u : ℂ))) -
            ∑ k ∈ Finset.Icc 1 N, A (airyZero k : ℂ) *
              ((WtipOf D P c d (airyZero k : ℂ)) / (airyAi' (airyZero k) ^ 2 : ℝ))‖ ≤
          C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N)) ∧
  (let σs := UpperE1.sigmaHatOf D.toOuterTipDatum P0 c (UpperE1.xsplitOf D.toOuterTipDatum P0 c)
   IntegrableOn (fun s : ℝ => kappaComb * (WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)).re) (Ioi σs) ∧
   |(∫ s in Ioi σs, kappaComb * (WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)).re) -
        (1 / (π * Real.sqrt kappaComb) * σs ^ (-(1 / 2) : ℝ) +
          |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) * σs ^ (-(3 / 2) : ℝ) +
          ∑ n ∈ Finset.Icc (N + 1) (2 * N), Pi0Of D P c n)| ≤ C * c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- **`E8` (i) over `D`**: the envelope. -/
def E8Cl1Of (D : OuterStrip.UpperDatum) (_rs C _C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  ∀ u : ℂ, ‖WtipOf D P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u

/-- **`E8` (ii) over `D`**: integrability and the vacuum integral. -/
def E8Cl2Of (D : OuterStrip.UpperDatum) (_rs C _C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  Integrable (fun u : ℝ => (WtipOf D P c d (u : ℂ)).re) ∧
    |(∫ u : ℝ, (WtipOf D P c d (u : ℂ)).re) + d - ∑ n ∈ Finset.Icc 2 (2 * N), Pi0Of D P c n| ≤
      C * (|d| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ))

/-- **`E8` (iii-sign) over `D`**: `Π_n^{(D)}(0) ≥ 0`. -/
def E8Cl3Of (D : OuterStrip.UpperDatum) (_rs _C _C' : ℝ) (P : UpperParams) (c _d : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → 0 ≤ Pi0Of D P c n

/-- **`E8` (ii), low cells over `D`**: `∑_{n ≤ n_0} Π_n^{(D)}(0) ≤ C' c^{-1/3} δ`. -/
def E8Cl4Of (D : OuterStrip.UpperDatum) (_rs _C C' : ℝ) (P : UpperParams) (c _d : ℝ) : Prop :=
  ∑ n ∈ Finset.Icc 2 P.n0, Pi0Of D P c n ≤ C' * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c

/-- **`E8` (iii) over `D`**: the cell asymptotics. -/
def E8Cl5Of (D : OuterStrip.UpperDatum) (_rs C C' : ℝ) (P : UpperParams) (c _d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  ∀ n : ℕ, P.n0 < n → n ≤ 2 * N →
      |Pi0Of D P c n - (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
          (OuterStrip.coshm1Of D P c n)| ≤
        (C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
            lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + (if N < n then 1 / ((2 * N - n : ℝ) + 1) else 0)) +
          C' * (c⁻¹ * Real.log c / (|(n : ℝ) - N| + 1))) *
          ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
            OuterStrip.coshm1Of D P c n) +
        (if N < n then C * (n : ℝ) ^ (-(10 / 3) : ℝ) else 0)

/-- **`E8` (iv) over `D`**: the good Airy radius and the finite-disc quadrature. -/
def E8Cl6Of (D : OuterStrip.UpperDatum) (_rs C _C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  ∃ R : ℝ, |airyZero N| < R ∧ R < |airyZero (N + 1)| ∧
      (N : ℝ) ^ (-(1 / 3) : ℝ) / C ≤ R - |airyZero N| ∧ (N : ℝ) ^ (-(1 / 3) : ℝ) / C ≤ |airyZero (N + 1)| - R ∧
      ∀ (A : ℂ → ℂ) (M : ℝ), (∃ R' : ℝ, R < R' ∧ DifferentiableOn ℂ A (ball (0 : ℂ) R')) →
        (∀ u : ℂ, ‖u‖ = R → ‖A u‖ ≤ M) →
        ‖(∫ u : ℝ in (-R)..R, A (u : ℂ) * (WtipOf D P c d (u : ℂ) - fAiry (u : ℂ))) -
            ∑ k ∈ Finset.Icc 1 N, A (airyZero k : ℂ) *
              ((WtipOf D P c d (airyZero k : ℂ)) / (airyAi' (airyZero k) ^ 2 : ℝ))‖ ≤
          C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N)

/-- **`E8` (v) over `D`**: the tail beyond `σ_split^{(D)}`. -/
def E8Cl7Of (D : OuterStrip.UpperDatum) (_rs C _C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  let σs := UpperE1.sigmaHatOf D.toOuterTipDatum P0 c (UpperE1.xsplitOf D.toOuterTipDatum P0 c)
  IntegrableOn (fun s : ℝ => kappaComb * (WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)).re) (Ioi σs) ∧
   |(∫ s in Ioi σs, kappaComb * (WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)).re) -
        (1 / (π * Real.sqrt kappaComb) * σs ^ (-(1 / 2) : ℝ) +
          |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) * σs ^ (-(3 / 2) : ℝ) +
          ∑ n ∈ Finset.Icc (N + 1) (2 * N), Pi0Of D P c n)| ≤ C * c ^ (-(4 / 3) : ℝ) * Real.log c

/-- Positivity of the heights `coshm1Of D` on the cell range of clause (iii). -/
def E8Cl5PosOf (D : OuterStrip.UpperDatum) (P : UpperParams) (c : ℝ) : Prop :=
  ∀ n : ℕ, P.n0 < n → n ≤ 2 * Nsplit P.toCutoffParams c → 0 ≤ OuterStrip.coshm1Of D P c n

/-- Clause (iii) over `D` together with the positivity of its main term. -/
def E8Cl5POf (D : OuterStrip.UpperDatum) (rs C C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  E8Cl5Of D rs C C' P c d ∧ E8Cl5PosOf D P c

lemma E8Cl1Of_mono (D0 : OuterStrip.UpperDatum) : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8Cl1Of D0 rs C C' P c d → E8Cl1Of D0 rs D D' P c d := by
  intro rs C C' D D' P c d _ _ hCD _ _ h u
  have hnn : 0 ≤ (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (airyEnv_pos u).le
  calc ‖WtipOf D0 P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u := h u
    _ = C * ((1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) := by ring
    _ ≤ D * ((1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) := mul_le_mul_of_nonneg_right hCD hnn
    _ = _ := by ring

lemma E8Cl2Of_mono (D0 : OuterStrip.UpperDatum) : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8Cl2Of D0 rs C C' P c d → E8Cl2Of D0 rs D D' P c d := by
  intro rs C C' D D' P c d hc _ hCD _ _ ⟨hi, h⟩
  refine ⟨hi, h.trans (mul_le_mul_of_nonneg_right hCD ?_)⟩
  have h1 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.log_nonneg hc)
  have h2 := lam_nonneg' hc
  have h3 : 0 ≤ c ^ (-(7 / 3) : ℝ) := Real.rpow_nonneg (by linarith) _
  have := abs_nonneg d
  positivity

lemma E8Cl3Of_mono (D0 : OuterStrip.UpperDatum) : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8Cl3Of D0 rs C C' P c d → E8Cl3Of D0 rs D D' P c d := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

lemma E8Cl4Of_mono (D0 : OuterStrip.UpperDatum) : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8Cl4Of D0 rs C C' P c d → E8Cl4Of D0 rs D D' P c d := by
  intro rs C C' D D' P c d hc _ _ _ hCD h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD ?_) ?_)
  · exact Real.rpow_nonneg (by linarith) _
  · have := P.Kδ_pos
    have : 0 ≤ Real.log c := Real.log_nonneg hc
    unfold delta
    have : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg (by linarith) _
    positivity

lemma E8Cl6Of_mono (D0 : OuterStrip.UpperDatum) : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8Cl6Of D0 rs C C' P c d → E8Cl6Of D0 rs D D' P c d := by
  intro rs C C' D D' P c d hc hC hCD _ _ ⟨R, h1, h2, h3, h4, h5⟩
  have hN : 0 ≤ (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdiv : (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) / D ≤
      (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) / C :=
    div_le_div_of_nonneg_left hN (by linarith) hCD
  refine ⟨R, h1, h2, hdiv.trans h3, hdiv.trans h4, fun A M hA hM => ?_⟩
  refine (h5 A M hA hM).trans ?_
  have hM0 : 0 ≤ M := by
    have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg _) h1
    have := hM (R : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0])
    exact (norm_nonneg _).trans this
  have hlog : 0 ≤ Real.log (2 * (Nsplit P.toCutoffParams c : ℝ)) := by
    rcases Nat.eq_zero_or_pos (Nsplit P.toCutoffParams c) with h0 | h0
    · simp [h0]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ Nsplit P.toCutoffParams c := by exact_mod_cast h0
                                linarith)
  have hq : 0 ≤ M * (Nsplit P.toCutoffParams c : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * (Nsplit P.toCutoffParams c : ℝ)) :=
    mul_nonneg (mul_nonneg hM0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hlog
  calc C * M * (Nsplit P.toCutoffParams c : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))
      = C * (M * (Nsplit P.toCutoffParams c : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) := by ring
    _ ≤ D * (M * (Nsplit P.toCutoffParams c : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) :=
        mul_le_mul_of_nonneg_right hCD hq
    _ = _ := by ring

lemma E8Cl7Of_mono (D0 : OuterStrip.UpperDatum) : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8Cl7Of D0 rs C C' P c d → E8Cl7Of D0 rs D D' P c d := by
  intro rs C C' D D' P c d hc _ hCD _ _ ⟨hi, h⟩
  refine ⟨hi, h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD ?_) ?_)⟩
  · exact Real.rpow_nonneg (by linarith) _
  · exact Real.log_nonneg hc

lemma E8Cl5POf_mono (D0 : OuterStrip.UpperDatum) : ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' →
    E8Cl5POf D0 rs C C' P c d → E8Cl5POf D0 rs D D' P c d := by
  intro rs C C' D D' P c d hc _ hCD hC' hCD' ⟨h, hpos⟩
  refine ⟨fun n hn hn2 => ?_, hpos⟩
  have hn1 : 1 ≤ n := by omega
  have h1 := h n hn hn2
  have hlam := lam_nonneg' hc
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hlt : |airyZero 1| ≤ |airyZero n| := by
    rw [abs_of_neg (airyZero_neg 1), abs_of_neg (airyZero_neg n)]
    rcases Nat.eq_or_lt_of_le hn1 with h' | h'
    · rw [← h']
    · have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl h'
      linarith
  have hM : 0 ≤ (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
      OuterStrip.coshm1Of D0 P c n :=
    mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by linarith))) (hpos n hn hn2)
  have hrel : 0 ≤ ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
      lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) +
      (if Nsplit P.toCutoffParams c < n then 1 / ((2 * (Nsplit P.toCutoffParams c : ℝ) - n : ℝ) + 1) else 0)) := by
    have h1 : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg hn0 _
    have h2 : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := mul_nonneg hlam (Real.rpow_nonneg hn0 _)
    have h3 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.log_nonneg hc)
    have h4 : 0 ≤ lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) := by
      have hn' : (P.n0 : ℝ) < n := by exact_mod_cast hn
      exact div_nonneg (mul_nonneg hlam (Real.rpow_nonneg hn0 _)) (by linarith)
    have h5 : 0 ≤ (if Nsplit P.toCutoffParams c < n then 1 / ((2 * (Nsplit P.toCutoffParams c : ℝ) - n : ℝ) + 1) else 0) := by
      split_ifs with hN
      · have : (n : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * Nsplit P.toCutoffParams c)
        exact div_nonneg zero_le_one (by linarith)
      · exact le_rfl
    linarith
  refine h1.trans ?_
  have hn10 : 0 ≤ (n : ℝ) ^ (-(10 / 3) : ℝ) := Real.rpow_nonneg hn0 _
  have hloc : 0 ≤ c⁻¹ * Real.log c / (|(n : ℝ) - Nsplit P.toCutoffParams c| + 1) :=
    div_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.log_nonneg hc)) (by positivity)
  have e1 := mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right hCD hrel) (mul_le_mul_of_nonneg_right hCD' hloc)) hM
  have e2 : (if Nsplit P.toCutoffParams c < n then C * (n : ℝ) ^ (-(10 / 3) : ℝ) else 0) ≤
      (if Nsplit P.toCutoffParams c < n then D * (n : ℝ) ^ (-(10 / 3) : ℝ) else 0) := by
    split_ifs
    · exact mul_le_mul_of_nonneg_right hCD hn10
    · exact le_rfl
  exact add_le_add e1 e2

/-- **`E8Of D` from its seven clauses.** -/
theorem e8Of_of_clauses (D0 : OuterStrip.UpperDatum)
    (h1 : UniformEstBuf (E8Cl1Of D0)) (h2 : UniformEstBuf (E8Cl2Of D0)) (h3 : UniformEstBuf (E8Cl3Of D0))
    (h4 : UniformEstBuf (E8Cl4Of D0)) (h5 : UniformEstBuf (E8Cl5POf D0))
    (h6 : UniformEstBuf (E8Cl6Of D0)) (h7 : UniformEstBuf (E8Cl7Of D0)) : E8Of D0 := by
  have a67 := UniformEstBuf.and h6 h7 (E8Cl6Of_mono D0) (E8Cl7Of_mono D0)
  have a567 := UniformEstBuf.and h5 a67 (E8Cl5POf_mono D0)
    (fun rs C C' D D' P c d hc hC hCD hC' hCD' h =>
      ⟨E8Cl6Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.1, E8Cl7Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2⟩)
  have a4567 := UniformEstBuf.and h4 a567 (E8Cl4Of_mono D0)
    (fun rs C C' D D' P c d hc hC hCD hC' hCD' h =>
      ⟨E8Cl5POf_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.1,
        E8Cl6Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.1,
        E8Cl7Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2⟩)
  have a34567 := UniformEstBuf.and h3 a4567 (E8Cl3Of_mono D0)
    (fun rs C C' D D' P c d hc hC hCD hC' hCD' h =>
      ⟨E8Cl4Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.1,
        E8Cl5POf_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.1,
        E8Cl6Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.1,
        E8Cl7Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.2⟩)
  have a234567 := UniformEstBuf.and h2 a34567 (E8Cl2Of_mono D0)
    (fun rs C C' D D' P c d hc hC hCD hC' hCD' h =>
      ⟨E8Cl3Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.1,
        E8Cl4Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.1,
        E8Cl5POf_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.1,
        E8Cl6Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.2.1,
        E8Cl7Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.2.2⟩)
  have all := UniformEstBuf.and h1 a234567 (E8Cl1Of_mono D0)
    (fun rs C C' D D' P c d hc hC hCD hC' hCD' h =>
      ⟨E8Cl2Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.1,
        E8Cl3Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.1,
        E8Cl4Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.1,
        E8Cl5POf_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.2.1,
        E8Cl6Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.2.2.1,
        E8Cl7Of_mono D0 _ _ _ _ _ _ _ _ hc hC hCD hC' hCD' h.2.2.2.2.2⟩)
  refine UniformEstBuf.imp all ⟨0, fun rs C C' P c d _ h => ?_⟩
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Virasoro specialisation of `E8Of`. -/
theorem e8_of_virasoro (h : E8Of OuterStrip.virasoroUpperDatum) : E8 := by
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
  obtain ⟨-, -, hW, hPi, hco, hσ⟩ := hvir c ((le_max_right _ _).trans hc)
  subst hPP
  dsimp only at h1 ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hW P rfl d] using c1
  · simpa only [hW P rfl d, hPi P rfl] using c2
  · simpa only [hPi P rfl] using c3
  · simpa only [hPi P rfl] using c4
  · intro n hn hn2
    have hco_n := (hco P rfl n (by have := P.two_le_n0; omega) hn2).1
    have h5 := c5 n hn hn2
    rwa [hPi P rfl n, hco_n] at h5
  · simpa only [hW P rfl d] using c6
  · rw [hσ] at c7
    simpa only [hW P rfl d, hPi P rfl] using c7

/-- Clause (i) over `D` in the `UniformEstBuf` shell. -/
theorem e8cl1Of (D : OuterStrip.UpperDatum) : UniformEstBuf (E8Cl1Of D) := UniformEst.toBuf (e8iOf D)

/-- Clause (iii-sign) over `D` in the `UniformEstBuf` shell. -/
theorem e8cl3Of (D : OuterStrip.UpperDatum) : UniformEstBuf (E8Cl3Of D) :=
  UniformEst.toBuf (UniformEst.of_forall fun _ _ P c _ n hn => pi0_nonnegOf D P c n hn)

/-- Clause (i) in the `UniformEstBuf` shell. -/
theorem e8cl1 : UniformEstBuf E8Cl1 := UniformEst.toBuf e8i

/-- Clause (iii-sign) in the `UniformEstBuf` shell. -/
theorem e8cl3 : UniformEstBuf E8Cl3 :=
  UniformEst.toBuf (UniformEst.of_forall fun _ _ P c _ n hn => pi0_nonneg P c n hn)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8Of_of_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8Of_of_clauses

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8_of_virasoro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8_of_virasoro

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8_of_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8_of_clauses

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8cl3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cl3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8cl1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cl1

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
