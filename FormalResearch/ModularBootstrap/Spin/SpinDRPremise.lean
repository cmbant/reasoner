module

public import FormalResearch.ModularBootstrap.Spin.SpinDRConcRates
public import FormalResearch.ModularBootstrap.Spin.SpinZPaper

/-!
# `sd:R`: the near-optimality premise from Theorem S4 and `isl:main`

Paper II, `CFT/modular_bootstrap/paper/spinning_dual.tex`, Corollary SD-R (`sd:R`), the paragraph
"The premise holds for any sequence of measures near the certified optimum on closed swap-invariant
`Ω_j ⊂ E_{B_j}` containing the Liouville quadrant or the integer-spin Liouville cone `Ω_0^ℤ`": if
`liminf_j (τ_j - T^𝓑_{Ω_j})/c_j'^{1/3} ≥ 0` then (Gap) holds, `liminf_j (τ_j - T_*(c'_j))/c_j'^{1/3} ≥ 0`.

Proof as in the paper: `T^𝓑_Ω` is monotone in `Ω` (a larger `Ω` has fewer feasible certified tests,
`certifiedThr_mono`), the certified class `𝓑` is contained in `Ā_spin` (`spinThrInf_le_certifiedThr`, on
subsets of the quadrant, where the radial lift is exact), and the two lower bounds `T^{Ā}(Ω_L) ≥
T_* - C_- log c'` (Theorem S4, `spinThrInf_liouville_lower`) and `T^{Ā}(Ω_0^ℤ) ≥ T_* - o(c'^{1/3})`
(`isl:main`, `spinThrInf_int_lower`, from the certificate hypotheses `SpinZAuxEnclosure`,
`SpinZEnclosures`) transfer to every `Ω ⊇ Ω_L`, `Ω ⊇ Ω_0^ℤ`.

Dictionary: `E_0 = spinConeB 0` is the Liouville quadrant, `Ω_0^ℤ = integerSpinCone 0`,
`T^𝓑_Ω = spinCertifiedThr a Ω ∅` with `a = (c - 1)/12`, `c'_j = c_j - 1`.  The hypotheses are stated with
`∀ᶠ`, since only large `j` matter.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ### 1. The sets -/

lemma liouvilleCone_eq_slice : liouvilleCone = spinConeSlice (spinConeB 0) := by
  funext T
  exact (spinConeSlice_quadrant T).symm

lemma integerSpinCone_eq_slice : integerSpinCone = spinConeSlice (integerSpinCone 0) := by
  funext T
  ext p
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, j, hj⟩
    exact ⟨⟨⟨h1, h2, by linarith⟩, j, hj⟩, h3⟩
  · rintro ⟨⟨⟨h1, h2, -⟩, j, hj⟩, h3⟩
    exact ⟨⟨h1, h2, h3⟩, j, hj⟩

lemma integerSpinCone_zero_eq (a : ℝ) : integerSpinCone 0 = spinIntSet a 0 := by
  ext p
  constructor
  · rintro ⟨⟨h1, h2, -⟩, j, hj⟩
    exact ⟨by linarith, by linarith, j, hj⟩
  · rintro ⟨h1, h2, j, hj⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩, j, hj⟩

/-! ### 2. Monotonicity and the class inclusion -/

/-- `T^𝓑_Ω` is monotone in `Ω` (for a closed swap-invariant `Ω₂ ⊆ E_B`, so that the feasible set is
nonempty). -/
lemma certifiedThr_mono {a B : ℝ} (ha : 2 ≤ a) (hB : 0 ≤ B) {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    (hc : IsClosed Ω₂) (hs : IsSwapInvariantSet Ω₂) (hsub : Ω₂ ⊆ spinConeB B) (h : Ω₁ ⊆ Ω₂) :
    spinCertifiedThr a Ω₁ ∅ ≤ spinCertifiedThr a Ω₂ ∅ := by
  unfold spinCertifiedThr
  refine csInf_le_csInf ⟨0, fun T hT => hT.1.le⟩ (certifiedThr_set_nonempty ha hB hc hs hsub) ?_
  rintro T ⟨hT, Φ, hΦ, hvac, hnn⟩
  refine ⟨hT, Φ, hΦ, hvac, fun p hp => hnn p ?_⟩
  rcases hp with hp | ⟨hp1, hp2⟩
  · exact Or.inl hp
  · exact Or.inr ⟨h hp1, hp2⟩

/-- The class inclusion `𝓑 ⊆ Ā_spin` on subsets `Ω₀` of the quadrant: `T^{Ā}(Ω₀) ≤ T^𝓑_{Ω₀}`. -/
lemma spinThrInf_le_certifiedThr {a : ℝ} (ha : 2 ≤ a) {Ω₀ : Set (ℝ × ℝ)} (hc : IsClosed Ω₀)
    (hs : IsSwapInvariantSet Ω₀) (hq : ∀ p ∈ Ω₀, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    spinThrInf (SpinTestClass a) (spinConeSlice Ω₀) a ≤ spinCertifiedThr a Ω₀ ∅ := by
  have hB : 0 ≤ (0 : ℝ) := le_rfl
  have hsub : Ω₀ ⊆ spinConeB 0 := fun p hp => ⟨by linarith [(hq p hp).1], by linarith [(hq p hp).2]⟩
  unfold spinThrInf spinCertifiedThr
  refine csInf_le_csInf ⟨0, fun T hT => hT.1.le⟩ (certifiedThr_set_nonempty ha hB hc hs hsub) ?_
  rintro T ⟨hT, Φ, hΦmem, hΦvac, hΦnn⟩
  refine ⟨hT, spinLiftTToR Φ, ⟨(spinLiftTToR_mem_SpinTestClassJ ha hΦmem).base, hΦvac, fun p hp => ?_⟩⟩
  have hp0 := hq p hp.1
  have heval : spinEvalT (spinLiftTToR Φ) p = Φ p := by
    unfold spinEvalT spinLiftTToR
    have hp1 : (Real.sqrt (2 * p.1)) ^ 2 / 2 = p.1 := by
      rw [Real.sq_sqrt (by linarith [hp0.1])]; ring
    have hp2 : (Real.sqrt (2 * p.2)) ^ 2 / 2 = p.2 := by
      rw [Real.sq_sqrt (by linarith [hp0.2])]; ring
    simp only [hp1, hp2]
  rw [heval]
  exact hΦnn p (Or.inr hp)

/-- `T^{Ā}(Ω_L) ≤ T^𝓑_Ω` for every closed swap-invariant `Ω ⊆ E_B` containing the quadrant. -/
lemma liouville_le_certifiedThr {a B : ℝ} (ha : 2 ≤ a) (hB : 0 ≤ B) {Ω : Set (ℝ × ℝ)}
    (hc : IsClosed Ω) (hs : IsSwapInvariantSet Ω) (hsub : Ω ⊆ spinConeB B)
    (hq : spinConeB 0 ⊆ Ω) :
    spinThrInf (SpinTestClass a) liouvilleCone a ≤ spinCertifiedThr a Ω ∅ := by
  rw [liouvilleCone_eq_slice]
  exact (spinThrInf_le_certifiedThr ha (isClosed_spinConeB 0) (isSwapInvariantSet_spinConeB 0)
    (fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩)).trans
    (certifiedThr_mono ha hB hc hs hsub hq)

/-- `T^{Ā}(Ω_0^ℤ) ≤ T^𝓑_Ω` for every closed swap-invariant `Ω ⊆ E_B` containing `Ω_0^ℤ`. -/
lemma int_le_certifiedThr {a B : ℝ} (ha : 2 ≤ a) (hB : 0 ≤ B) {Ω : Set (ℝ × ℝ)}
    (hc : IsClosed Ω) (hs : IsSwapInvariantSet Ω) (hsub : Ω ⊆ spinConeB B)
    (hq : integerSpinCone 0 ⊆ Ω) :
    spinThrInf (SpinTestClass a) integerSpinCone a ≤ spinCertifiedThr a Ω ∅ := by
  have hZc : IsClosed (integerSpinCone 0) := by
    rw [integerSpinCone_zero_eq a]; exact isClosed_spinIntSet a 0
  have hZs : IsSwapInvariantSet (integerSpinCone 0) := by
    rw [integerSpinCone_zero_eq a]; exact isSwapInvariantSet_spinIntSet a 0
  rw [integerSpinCone_eq_slice]
  exact (spinThrInf_le_certifiedThr ha hZc hZs (fun p hp => ⟨hp.1.1, hp.1.2.1⟩)).trans
    (certifiedThr_mono ha hB hc hs hsub hq)

/-! ### 3. The two lower bounds -/

/-- Theorem S4: for every `ε > 0` there is `c₀ ≥ 25` such that for `c ≥ c₀`,
`T_*(c-1) - ε (c-1)^{1/3} ≤ T^{Ā}(Ω_L)`. -/
theorem spinThrInf_liouville_lower : ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, 25 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
    TStar (c - 1) - ε * (c - 1) ^ ((1 : ℝ) / 3) ≤
      spinThrInf (SpinTestClass ((c - 1) / 12)) liouvilleCone ((c - 1) / 12) := by
  intro ε hε
  obtain ⟨Cm, Cp, c₁, hCm, hCp, hc₁, h⟩ := spinS4
  have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).bound
    (show 0 < ε / Cm by positivity)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hlo
  refine ⟨max c₁ (x₀ + 1), by have := le_max_left c₁ (x₀ + 1); linarith, fun c hc => ?_⟩
  have hc1 : c₁ ≤ c := (le_max_left _ _).trans hc
  have hcx : x₀ ≤ c - 1 := by linarith [(le_max_right c₁ (x₀ + 1)).trans hc]
  have hpos : 0 < c - 1 := by linarith
  have hq : 0 ≤ (c - 1) ^ ((1 : ℝ) / 3) := (Real.rpow_pos_of_pos hpos _).le
  have hj := hx₀ (c - 1) hcx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq] at hj
  have hL := (le_abs_self (Real.log (c - 1))).trans hj
  have h1 : Cm * Real.log (c - 1) ≤ ε * (c - 1) ^ ((1 : ℝ) / 3) := by
    have h2 := mul_le_mul_of_nonneg_left hL hCm.le
    have h3 : Cm * (ε / Cm * (c - 1) ^ ((1 : ℝ) / 3)) = ε * (c - 1) ^ ((1 : ℝ) / 3) := by
      field_simp
    linarith
  obtain ⟨-, hlow, -⟩ := h hc1
  have hTS := TStar_add_div_twelve (c - 1)
  have hdef : spinDeltaL c = (c - 1) / 12 +
      spinThrInf (SpinTestClass ((c - 1) / 12)) liouvilleCone ((c - 1) / 12) := rfl
  linarith only [hlow, hTS, hdef, h1]

/-- `isl:main` (from the certificate hypotheses): for every `ε > 0` there is `c₀ ≥ 25` such that for
`c ≥ c₀`, `T_*(c-1) - ε (c-1)^{1/3} ≤ T^{Ā}(Ω_0^ℤ)`. -/
theorem spinThrInf_int_lower (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, 25 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
      TStar (c - 1) - ε * (c - 1) ^ ((1 : ℝ) / 3) ≤
        spinThrInf (SpinTestClass ((c - 1) / 12)) integerSpinCone ((c - 1) / 12) := by
  intro ε hε
  obtain ⟨⟨Cp, hCp⟩, -⟩ := isl_main_paper E E'
  obtain ⟨c₀, hc₀⟩ := hCp ε hε
  refine ⟨max c₀ 25, le_max_right _ _, fun c hc => ?_⟩
  have h1 := (hc₀ c ((le_max_left _ _).trans hc)).1
  have hTS := TStar_add_div_twelve (c - 1)
  have hdef : spinDeltaInt c = (c - 1) / 12 +
      spinThrInf (SpinTestClass ((c - 1) / 12)) integerSpinCone ((c - 1) / 12) := rfl
  linarith only [h1, hTS, hdef]

/-! ### 4. The premise -/

/-- Transfer of a lower bound `T_j ≥ T_* - o(c'^{1/3})` and a near-optimality `τ_j ≥ T_j - o(c'^{1/3})` to
(Gap). -/
lemma gapCondition_of_lower {c τ T : ℕ → ℝ}
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, TStar (c j) - ε * (c j) ^ ((1 : ℝ) / 3) ≤ T j)
    (hnear : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, T j - δ * (c j) ^ ((1 : ℝ) / 3) ≤ τ j) :
    GapCondition c τ := by
  intro δ hδ
  filter_upwards [hlow (δ / 2) (half_pos hδ), hnear (δ / 2) (half_pos hδ)] with j h1 h2
  linarith

/-- **The premise of `sd:R`, quadrant case:** if `Ω_j ⊆ E_{B_j}` are closed, swap-invariant and contain the
Liouville quadrant `E_0` and `liminf (τ_j - T^𝓑_{Ω_j})/c_j'^{1/3} ≥ 0`, then (Gap) holds (Theorem S4). -/
theorem gapCondition_of_nearOpt_quadrant {c τ B : ℕ → ℝ} {Ω : ℕ → Set (ℝ × ℝ)}
    (hc : Tendsto c atTop atTop) (hB : ∀ j, 0 ≤ B j)
    (hΩ : ∀ᶠ j in atTop, IsClosed (Ω j) ∧ IsSwapInvariantSet (Ω j) ∧ Ω j ⊆ spinConeB (B j))
    (hq : ∀ᶠ j in atTop, spinConeB 0 ⊆ Ω j)
    (hnear : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      spinCertifiedThr ((c j - 1) / 12) (Ω j) ∅ - δ * (c j - 1) ^ ((1 : ℝ) / 3) ≤ τ j) :
    GapCondition (fun j => c j - 1) τ := by
  refine gapCondition_of_lower (T := fun j => spinCertifiedThr ((c j - 1) / 12) (Ω j) ∅)
    (fun ε hε => ?_) hnear
  obtain ⟨c₀, h25, h⟩ := spinThrInf_liouville_lower ε hε
  filter_upwards [hc.eventually_ge_atTop c₀, hΩ, hq] with j hcj ⟨hcl, hs, hsub⟩ hqj
  have ha : 2 ≤ (c j - 1) / 12 := by linarith
  exact (h (c j) hcj).trans (liouville_le_certifiedThr ha (hB j) hcl hs hsub hqj)

/-- **The premise of `sd:R`, integer-spin case:** if `Ω_j ⊆ E_{B_j}` are closed, swap-invariant and contain
`Ω_0^ℤ` and `liminf (τ_j - T^𝓑_{Ω_j})/c_j'^{1/3} ≥ 0`, then (Gap) holds (`isl:main`, from the certificate
hypotheses). -/
theorem gapCondition_of_nearOpt_int (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    {c τ B : ℕ → ℝ} {Ω : ℕ → Set (ℝ × ℝ)}
    (hc : Tendsto c atTop atTop) (hB : ∀ j, 0 ≤ B j)
    (hΩ : ∀ᶠ j in atTop, IsClosed (Ω j) ∧ IsSwapInvariantSet (Ω j) ∧ Ω j ⊆ spinConeB (B j))
    (hq : ∀ᶠ j in atTop, integerSpinCone 0 ⊆ Ω j)
    (hnear : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      spinCertifiedThr ((c j - 1) / 12) (Ω j) ∅ - δ * (c j - 1) ^ ((1 : ℝ) / 3) ≤ τ j) :
    GapCondition (fun j => c j - 1) τ := by
  refine gapCondition_of_lower (T := fun j => spinCertifiedThr ((c j - 1) / 12) (Ω j) ∅)
    (fun ε hε => ?_) hnear
  obtain ⟨c₀, h25, h⟩ := spinThrInf_int_lower E E' ε hε
  filter_upwards [hc.eventually_ge_atTop c₀, hΩ, hq] with j hcj ⟨hcl, hs, hsub⟩ hqj
  have ha : 2 ≤ (c j - 1) / 12 := by linarith
  exact (h (c j) hcj).trans (int_le_certifiedThr ha (hB j) hcl hs hsub hqj)

/-- info: 'FormalResearch.ModularBootstrap.Spin.gapCondition_of_nearOpt_quadrant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gapCondition_of_nearOpt_quadrant

/-- info: 'FormalResearch.ModularBootstrap.Spin.gapCondition_of_nearOpt_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gapCondition_of_nearOpt_int

end FormalResearch.ModularBootstrap.Spin
