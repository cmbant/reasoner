module

public import Mathlib
public import FormalResearch.ModularBootstrap.Integrality.Lattice.LatReserve
public import FormalResearch.ModularBootstrap.Spin.SpinZL8Hardy

/-!
# SPIN-Z Part L (L11, sixth module): the contradiction-sequence skeleton of Theorem L.8

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, proof of Theorem L.8
(`spinnotes:L8`), first paragraph ("Suppose the stronger normalized assertion fails ...").

From the negation of `SpinZSlackL8` at a fixed `ε > 0` we build the contradiction sequence:
`δ_gap = min ε (A_opt / 2)` (so `δ_gap ≤ ε`, and feasibility at `T_ε` gives feasibility at the larger
threshold `T_{δ_gap}`), `u₁ = a₁ + δ_gap / c_tip ∈ (a₁, a₁/2]`, `a_n = (c_n - 1)/12 → ∞`,
`T_n = κ_* a_n - s_a u₁ = ξ̄ (c_n - 1) + (A_opt - δ_gap)(c_n - 1)^{1/3}`, `Φ_n` swap-symmetric,
`M[Φ_n] = 1`, feasible on `Ω_0^ℤ(T_n)` with `Φ_{n,vac} ≥ -a_n^{-42}`, `N = 6K`, `μ = 3K`.
`L8Feasible u₁ s` is exactly this data; `spinZSlackL8_of_signFacts` shows that it is `L8Seq.Admissible`,
applies `L8Seq.rowFacts` and `le_airyZero`, and so proves `SpinZSlackL8` from `SpinZEnclosures` and
the single Prop `L8SignFacts` (the `neg`, `signed`, `nontriv` fields at `u₁`), which `SpinZL8Sign`
(`l8SignFacts_of_localisation`) proves from `SpinZL6Localisation`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.Special
open FormalResearch.ModularBootstrap.Integrality.Lattice

/-- The sign facts of the proof of Theorem L.8 at `u₁` (negative mass on the feasible band, signed
mass, nontriviality): the fields of `L8Limit` beyond `L8RowFacts`. -/
structure L8SignRows (J : ℕ → ℕ) (H : ℕ → ℕ → ℂ → ℂ) (ω : ℕ → ℕ → ℝ) (u₁ : ℝ) : Prop where
  neg : ∀ R : ℝ, -R < u₁ → Tendsto (fun n => ∑ j ∈ Finset.range (J n),
    ω n j * ∫ x in (-R)..u₁, max (-(H n j (x : ℂ)).re) 0) atTop (𝓝 0)
  signed : ∃ C c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R → ∀ ε > 0, ∀ᶠ n in atTop,
    ∫ x in (-R)..R, (rowSum (J n) (ω n) (H n) (x : ℂ)).re ≤ C * Real.exp (-c * R ^ (3 / 2 : ℝ)) + ε
  nontriv : ∃ R₁ : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ᶠ n in atTop,
    1 / 16 ≤ ∑ j ∈ Finset.range (J n), ω n j * ∫ x in (-R)..R, ‖H n j (x : ℂ)‖

/-- **The contradiction sequence of Theorem L.8 at `u₁`**: `a_n → ∞` (`a_n ≥ 100`), `Φ_n ∈ SpinTestClass a_n`
(swap-symmetric), `M[Φ_n] = 1`, `Φ_n ≥ 0` on `Ω_0^ℤ(T_n)` with `T_n = κ_* a_n - s_{a_n} u₁`,
`Φ_{n,vac} ≥ -a_n^{-42}`, and the shifts `N = 6K`, `μ = 3K`, `K = ⌈10 log a⌉`. -/
structure L8Feasible (u₁ : ℝ) (s : L8Seq) : Prop where
  tendsto_a : Tendsto s.a atTop atTop
  a_ge : ∀ n, 100 ≤ s.a n
  N_eq : ∀ n, s.N n = 6 * nuTildeK (s.a n)
  μ_eq : ∀ n, s.μ n = 3 * nuTildeK (s.a n)
  test : ∀ n, SpinTestClass (s.a n) (s.Φ n)
  mass_eq : ∀ n, ∫ p : ℝ × ℝ, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n)) = 1
  feasible : ∀ n, ∀ p : ℝ × ℝ, p ∈ narOmega → kappaStar * s.a n - airyScale (s.a n) * u₁ ≤ p.1 + p.2 →
    0 ≤ spinEvalT (s.Φ n) p
  vac : ∀ n, -(s.a n ^ 42)⁻¹ ≤ spinPhiVac (s.a n) (s.Φ n)

/-- **`L8SignFacts`**, proved in `SpinZL8Sign` (`spinnotes:L8`: the feasibility, signed-mass and nontriviality steps).
For every `u₁ ∈ (a₁, a₁/2]` there is a spin cutoff constant `C₁ > 0` (the `C₁` of `spinnotes:L6`) such
that for every contradiction sequence at `u₁` with this `C₁`, the rows `H̃_j` have: vanishing negative
mass on `[-R, u₁]` (`spinnotes:L5`, `eq:L28`, and the Cardy ratio `cardyRatio_close`), signed mass
`∫_{-R}^R 𝓗_n ≤ C e^{-cR^{3/2}} + o(1)` (`eq:L28`, `spinnotes:L6`, `spinnotes:L7`(4)), and weighted
absolute mass `≥ 1/16` on `[-R, R]` for large `R` (`eq:L29`, `spinnotes:L6`). This is the 2D ↔ 1D slice
dictionary plus `spinZ_L5_eqL28` and `SpinZL6Localisation`. -/
def L8SignFacts : Prop :=
  ∀ u₁ : ℝ, airyZero 1 < u₁ → u₁ ≤ airyZero 1 / 2 →
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ s : L8Seq, s.C1 = C1 → L8Feasible u₁ s → L8SignRows s.J s.H s.ω u₁

theorem L8Limit.ofRowsSign {J : ℕ → ℕ} {H F : ℕ → ℕ → ℂ → ℂ} {ω : ℕ → ℕ → ℝ} {u₁ : ℝ}
    {W : ℕ → ℝ → ℝ} (h : L8RowFacts J H F ω W) (hs : L8SignRows J H ω u₁) :
    L8Limit J H F ω u₁ W :=
  L8Limit.ofRows h hs.neg hs.signed hs.nontriv

/-! ### Arithmetic of the threshold -/

lemma kappaStar_mul_eq (c : ℝ) : kappaStar * ((c - 1) / 12) = xiBar * (c - 1) := by
  unfold kappaStar xiBar; ring

lemma airyScale_eq (c : ℝ) (_hc : 1 ≤ c) : airyScale ((c - 1) / 12) = cStar * (c - 1) ^ (1 / 3 : ℝ) := by
  unfold airyScale
  congr 2
  ring

/-- `κ_* a - s_a u₁ = T_δ(c)` for `u₁ = a₁ + δ/c_tip`, `a = (c-1)/12`. -/
lemma threshold_eq {c δ : ℝ} (hc : 1 ≤ c) :
    kappaStar * ((c - 1) / 12) - airyScale ((c - 1) / 12) * (airyZero 1 + δ / cStar) =
      spinZGapThr c δ := by
  have hcs := cStar_pos
  rw [kappaStar_mul_eq, airyScale_eq c hc]
  unfold spinZGapThr Aopt
  rw [abs_of_neg (airyZero_neg 1)]
  field_simp
  ring

lemma Aopt_pos : 0 < Aopt := by
  unfold Aopt
  exact mul_pos cStar_pos (abs_pos.2 (airyZero_neg 1).ne)

lemma spinZGapThr_mono {c δ ε : ℝ} (hc : 1 ≤ c) (h : δ ≤ ε) : spinZGapThr c ε ≤ spinZGapThr c δ := by
  unfold spinZGapThr
  have : 0 ≤ (c - 1) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  nlinarith

/-! ### The skeleton -/

/-- **Theorem L.8 (`spinnotes:L8`) from `L8SignFacts`**: `SpinZSlackL8` follows from
`SpinZEnclosures` and `L8SignFacts`, by the contradiction sequence, `L8Seq.rowFacts`, `L8Limit.ofRows`
and `L8Limit.le_airyZero`. -/
theorem spinZSlackL8_of_signFacts (E_enc : SpinZEnclosures) (h : L8SignFacts) : SpinZSlackL8 := by
  intro ε hε
  have hA := Aopt_pos
  have hcs := cStar_pos
  set δ : ℝ := min ε (Aopt / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (by linarith)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδA : δ ≤ Aopt / 2 := min_le_right _ _
  set u₁ : ℝ := airyZero 1 + δ / cStar with hu₁
  have hlt : airyZero 1 < u₁ := by rw [hu₁]; have := div_pos hδ0 hcs; linarith
  have hle : u₁ ≤ airyZero 1 / 2 := by
    rw [hu₁]
    have h1 : δ / cStar ≤ Aopt / 2 / cStar := div_le_div_of_nonneg_right hδA hcs.le
    have h2 : Aopt / 2 / cStar = -airyZero 1 / 2 := by
      unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; field_simp
    linarith
  obtain ⟨C1, hC1, hfacts⟩ := h u₁ hlt hle
  by_contra hcon
  have hseq : ∀ c₀ : ℝ, ∃ c : ℝ, c₀ ≤ c ∧ ∃ Φ : ℝ × ℝ → ℝ,
      SpinTestClass ((c - 1) / 12) Φ ∧ spinZMass ((c - 1) / 12) Φ = 1 ∧
      (∀ p ∈ integerSpinCone (spinZGapThr c ε), 0 ≤ spinEvalT Φ p) ∧
      -(((c - 1) / 12) ^ (-42 : ℝ)) ≤ spinPhiVac ((c - 1) / 12) Φ := by
    intro c₀
    by_contra hc
    exact hcon ⟨c₀, fun c hc' hex => hc ⟨c, hc', hex⟩⟩
  choose c hcge Φ hΦ hM hfeas hvac using fun n : ℕ => hseq ((n : ℝ) + 1201)
  have hc1 : ∀ n : ℕ, 1201 ≤ c n := fun n => by
    have := hcge n; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  set s : L8Seq := ⟨C1, fun n => (c n - 1) / 12, Φ, fun n => 6 * nuTildeK ((c n - 1) / 12),
    fun n => 3 * nuTildeK ((c n - 1) / 12)⟩ with hs
  have hca : Tendsto (fun n : ℕ => (c n - 1) / 12) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 12))
    have := hcge n; linarith
  have hfs : L8Feasible u₁ s := by
    refine ⟨hca, fun n => ?_, fun n => rfl, fun n => rfl, hΦ, ?_, ?_, ?_⟩
    · have := hc1 n; show 100 ≤ (c n - 1) / 12; linarith
    · exact hM
    · intro n p hp hT
      refine hfeas n p ⟨⟨hp.1, hp.2.1, ?_⟩, hp.2.2⟩
      have h1 : kappaStar * ((c n - 1) / 12) - airyScale ((c n - 1) / 12) * u₁ = spinZGapThr (c n) δ :=
        threshold_eq (by linarith [hc1 n])
      have h2 := spinZGapThr_mono (c := c n) (by linarith [hc1 n]) hδε
      have hT' : kappaStar * ((c n - 1) / 12) - airyScale ((c n - 1) / 12) * u₁ ≤ p.1 + p.2 := hT
      show spinZGapThr (c n) ε ≤ p.1 + p.2
      linarith
    · intro n
      have hpos : 0 < (c n - 1) / 12 := by linarith [hc1 n]
      have := hvac n
      rw [Real.rpow_neg hpos.le] at this
      have e : ((c n - 1) / 12) ^ (42 : ℝ) = ((c n - 1) / 12) ^ (42 : ℕ) := by
        exact_mod_cast Real.rpow_natCast _ 42
      rw [e] at this
      exact this
  have hadm : s.Admissible 1 := by
    refine ⟨hC1, hca, Eventually.of_forall hΦ, ?_, Eventually.of_forall fun n => (hM n).le⟩
    filter_upwards [hca.eventually eventually_nuTilde_shifts] with n hn
    obtain ⟨h1, h2, h3⟩ := hn
    exact ⟨dvd_mul_right _ _, h1, h2, h3⟩
  obtain ⟨W, -, hrows⟩ := L8Seq.rowFacts E_enc hadm
  have hlim := L8Limit.ofRowsSign hrows (hfacts s rfl hfs)
  have := hlim.le_airyZero
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZSlackL8_of_signFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZSlackL8_of_signFacts

end FormalResearch.ModularBootstrap.Spin.SpinZ
