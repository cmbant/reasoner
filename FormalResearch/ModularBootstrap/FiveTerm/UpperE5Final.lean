module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE5Strip
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE5Decay
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Clause1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE5Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA3

/-!
# FIVE-U package E5 (Lemma C11 (3), `cts:upper-design`): decay, continuity and strip continuation of `h_0`, `ĥ_0`

`e5 : E1 → E2 → E5Tail → E5`.  Everything in `E5` is proved from `E1`, `E2` (through `e3_clause1`) and the real-axis tail of
`h_0` itself, `E5Tail`:

* strip continuation, continuity of `h`, `ĥ`, `DecayBound` for both, and the decay of `ĥ_0` for `x ≥ x_split`
  (`ĥ_0 e^{c'L} = hankelAmp (cos + e)`, `hankelAmp ≤ C_d e^{-2πx}`, `|e| ≤ C/c'`: `E3Clause1`), and the compact range
  `[0, x_split]` by continuity (`UpperE5Decay.e5_clauses`);
* the decay `|h_0(x)| ≤ A e^{-c'L(x) - 2πx}` for `x ≥ x_split` (`E5Tail`) is the upper half of the two-sided asymptotics of
  `h_0 e^{c'L}` of Lemma C12 (1) (`E6`: `h_0 e^{c'L} = combAmp (1 + ε_tip)[cosh 2πη_II - cos(2π M_c + π/2) + E]` with
  `combAmp ≲ e^{-2πx}`); it is not derived from `E1`–`E4` here.  `E9Real` only gives the comb on `x ≤ ξ_* - r_*`.
-/

@[expose] public section

open Real Filter Topology Set Complex MeasureTheory

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open FormalResearch.ModularBootstrap.Upper.Membership FormalResearch.ModularBootstrap.FiveTerm.UpperE5
  FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.ModularBootstrap.FiveTerm

/-- **`E5Tail`: the real-axis tail of `h_0`**, `|h_0(x)| ≤ A(c', d, P) e^{-c'L(x) - 2πx}` for `x ≥ x_split` (the constant may depend on
`c'`, as in `E5`).  Open input of `e5` (a consequence of the two-sided asymptotics `E6`). -/
def E5Tail : Prop := UniformEst fun _ _ P c d =>
  ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, xsplit P.toCutoffParams c ≤ x →
    |uProf P c d x| ≤ A * Real.exp (-(c * Lfun x) - 2 * π * x)

/-- The widths of `E1`, as a shell statement. -/
lemma e1_widths (h1 : E1) : UniformEst fun _ _ P c _ => ∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8 := by
  refine UniformEst.imp h1 ⟨1, fun rs C P c d _ hS => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, hk, -⟩ := hS
  intro k hk2
  obtain ⟨-, -, h0, h8, -⟩ := hk k hk2
  exact abs_le.mpr ⟨by linarith, h8⟩

/-- **`E5`** (Lemma C11 (3)): decay, continuity and strip continuation of `h_0`, `ĥ_0`, from `E1`, `E2` and the tail `E5Tail`. -/
theorem e5 (h1 : E1) (h2 : E2) (ht : E5Tail) : E5 := by
  have hAll := ((e1_widths h1).and (UpperE3.e3_clause1 h1 h2) (fun _ _ _ _ _ _ _ _ _ h => h)
    (fun _ C C' P c d hc hC hCC' h => UpperE3.E3Clause1.mono hc hC hCC' h)).and ht
    (fun _ C C' P c d hc hC hCC' h => ⟨h.1, UpperE3.E3Clause1.mono hc hC hCC' h.2⟩) (fun _ _ _ _ _ _ _ _ _ h => h)
  refine hAll.imp' fun P => ?_
  obtain ⟨c4, hc4⟩ := eventually_atTop.mp ((UpperE3.tendsto_K_log_div (K := P.Kδ)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
  refine ⟨max c4 2, fun rs C c d hc hS => ?_⟩
  obtain ⟨⟨hw, hcl⟩, A, hA0, hu⟩ := hS
  obtain ⟨⟨θ, e, he⟩, ⟨Cd, hCd0, hCd⟩, hsplit⟩ := hcl
  have hc2 : 2 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hδK : delta P.toCutoffParams c = P.Kδ * Real.log c / c := by
    unfold delta; rw [Real.rpow_neg_one]; field_simp
  have hlog : 0 < Real.log c := Real.log_pos (by linarith)
  have hδ0 : 0 < delta P.toCutoffParams c := by
    rw [hδK]; exact div_pos (mul_pos P.Kδ_pos hlog) hc0
  have hδ1 : delta P.toCutoffParams c < 1 / 10 := by
    rw [hδK]; exact hc4 c ((le_max_left _ _).trans hc)
  have hS0 := h0Vir_stripContinuation P hc0 d hδ0 hδ1 hw
  have hX : 0 ≤ xsplit P.toCutoffParams c := (xiStar_pos.trans hsplit).le
  -- decay of `ĥ_0` for `x ≥ x_split`
  have hh : ∀ x : ℝ, xsplit P.toCutoffParams c ≤ x →
      |hhatProf P c d x| ≤ (Cd * (1 + (C : ℝ) * c⁻¹)) * Real.exp (-(c * Lfun x) - 2 * π * x) := by
    intro x hx
    obtain ⟨-, -, hrep, hec⟩ := he x hx
    obtain ⟨hamp0, hampd⟩ := hCd x hx
    have hcos := Real.abs_cos_le_one (2 * π * Mc P.toCutoffParams c x + π / 2 +
      DphiPh (delta P.toCutoffParams c) x + θ x)
    have hexp : hhatProf P c d x = (hankelAmp (delta P.toCutoffParams c) x *
        (Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2 + DphiPh (delta P.toCutoffParams c) x + θ x) + e x)) *
        Real.exp (-(c * Lfun x)) := by
      rw [← hrep, mul_assoc, ← Real.exp_add]; simp
    have hfac : |Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2 + DphiPh (delta P.toCutoffParams c) x + θ x) +
        e x| ≤ 1 + C * c⁻¹ := (abs_add_le _ _).trans (add_le_add hcos hec)
    rw [hexp, abs_mul, abs_mul, abs_of_nonneg hamp0, abs_of_nonneg (Real.exp_pos _).le]
    have hE : Real.exp (-(c * Lfun x) - 2 * π * x) = Real.exp (-(c * Lfun x)) * Real.exp (-(2 * π * x)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hE]
    have hb : 0 ≤ 1 + C * c⁻¹ := (abs_nonneg _).trans hfac
    calc hankelAmp (delta P.toCutoffParams c) x * |Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2 +
          DphiPh (delta P.toCutoffParams c) x + θ x) + e x| * Real.exp (-(c * Lfun x))
        ≤ (Cd * Real.exp (-(2 * π * x))) * (1 + C * c⁻¹) * Real.exp (-(c * Lfun x)) := by
          gcongr
      _ = (Cd * (1 + C * c⁻¹)) * (Real.exp (-(c * Lfun x)) * Real.exp (-(2 * π * x))) := by ring
  obtain ⟨Cc, hC0, hbd, hcont, hcont', hd, hd'⟩ := e5_clauses (P := P) (X := xsplit P.toCutoffParams c)
    hc0 (envProfile_continuousOn P d hS0) hu hh
  exact ⟨Cc, hC0, hbd, hcont, hcont', hd, hd', h0Vir P c d, hS0⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.e5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e5

/-- **A3 from the tail**: `c11_membership` (`g ∈ Ā`) for the comb of every parameter set of the shell, from `E1`, `E2`, `E5Tail`
(`a3_membership` applied to `e5`). -/
theorem membership_of_tail (h1 : E1) (h2 : E2) (ht : E5Tail) :
    UniformEst fun _ _ P c d => TestClass srcVir (c / 12) (upperTest srcVir (h0Vir P c d) c) :=
  a3_membership (e5 h1 h2 ht)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.membership_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms membership_of_tail

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
