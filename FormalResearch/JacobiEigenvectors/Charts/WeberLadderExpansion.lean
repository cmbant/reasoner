module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberFlowExpansion
public import FormalResearch.JacobiEigenvectors.Charts.BSmoothFam

/-!
# Paper J, charts (Phase III, `P3`): the `h`-expansion of the Weber propagators, `weber_symbolExpOn`

The hypothesis `SymbolExpOn I 3 pp qq PiP PiM` of `LocalCorrSetting 0` (`thm:eng-corr`, `engine.tex`: the symbol
expansion `(E_K)` for the Weber ladder `weber_symplecticLadder`) is proved for the model symbols `pp s h = pp₀ s`,
`qq u h = qq₀ u` and the Weber propagators `weberPiP Y`, `weberPiM Y` (`lem:cha-weber-ladder`), from

* `Y ∈ C⁴` with bounded derivatives (`BSmoothOn _ 4 Y`; the end point `s_± = (Y(u ± h) - Y(u))/h` is a
  difference quotient and needs `Y⁗`),
* `pp₀` with three bounded derivatives (`BSmoothOn _ 3`), `qq₀` bounded.

The argument is `weber_flow_paf` (parameter dependence of the fundamental solution `odeFund` of the Weber
ODE to order three in `h`, `WeberFlowExpansion.lean`) together with the expansions of the shifts
`g(u + c h)` and of the difference quotients (`BSmoothFam.lean`), assembled by the closure rules of
`PAF`/`PApproxOn`.

* `weber_symbolExp_family`: the **uniform** statement.  For any family of data with one common smoothness bound,
  the polynomial expansions of all fields of `SymbolExpOn` have common degree, coefficient, remainder and radius
  constants (which depend only on the bound and on `L < a' ≤ b' < R`).  No compactness argument over a parameter
  is needed afterwards.
* `weber_symbolExpOn`: the single-datum statement, `SymbolExpOn (Icc a' b') 3 …`.  Here `Y, pp₀` are smooth on
  the *thickened* interval `[L, R] ⊃ [a', b']`: `SymbolExpOn` evaluates `Y` and `pp₀` at `u ± h/2`.
  For `LocalCorrSetting 0` on `[a, b]` with margin `η` take `[a', b'] = [a - η, b + η]` and `[L, R] = [a - 2η, b + 2η]`.
-/

@[expose] public section

noncomputable section

open Set Finset

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Engine

variable {α : Type*} {S : Set α}

/-! ### Matrix bookkeeping -/

lemma paf_mulM {Φ M : α → ℝ → M2} (hΦ : ∀ i j, PAF S 3 (fun a h => Φ a h i j))
    (hM : ∀ i j, PAF S 3 (fun a h => M a h i j)) (i j : Fin 2) :
    PAF S 3 (fun a h => (Φ a h * M a h) i j) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hΦ i 0).mul (hM 0 j)).add ((hΦ i 1).mul (hM 1 j))

lemma paf_Mup {Zf Uf : α → ℝ → ℝ} (hZ : PAF S 3 Zf) (hU : PAF S 3 Uf) (i j : Fin 2) :
    PAF S 3 (fun a h => weberM_up (Uf a h) h (Zf a h) i j) := by
  fin_cases i <;> fin_cases j
  · exact (PAF.mul_left_const (1 / 2) hZ).congr fun a _ h => by simp [weberM_up]; ring
  · exact (PAF.const 3 (-1)).congr fun a _ h => by simp [weberM_up]
  · exact (((PAF.mul_left_const (-1 / 4) (hZ.pow 2)).add hU).add (PAF.mul_left_const (1 / 2) (PAF.hid 3))).congr
      fun a _ h => by simp [weberM_up]; ring
  · exact (PAF.mul_left_const (1 / 2) hZ).congr fun a _ h => by simp [weberM_up]; ring

lemma paf_Mdn {Zf Uf : α → ℝ → ℝ} (hZ : PAF S 3 Zf) (hU : PAF S 3 Uf) (i j : Fin 2) :
    PAF S 3 (fun a h => weberM_dn (Uf a h) h (Zf a h) i j) := by
  fin_cases i <;> fin_cases j
  · exact (PAF.mul_left_const (1 / 2) hZ).congr fun a _ h => by simp [weberM_dn]; ring
  · exact (PAF.const 3 1).congr fun a _ h => by simp [weberM_dn]
  · exact (((PAF.mul_left_const (1 / 4) (hZ.pow 2)).sub hU).add (PAF.mul_left_const (1 / 2) (PAF.hid 3))).congr
      fun a _ h => by simp [weberM_dn]; ring
  · exact (PAF.mul_left_const (1 / 2) hZ).congr fun a _ h => by simp [weberM_dn]; ring

/-- Propagator entries: flow times the raising matrix. -/
lemma paf_flow_Mup {Zf Vf σf Uf : α → ℝ → ℝ} (hZ : PAF S 3 Zf) (hV : PAF S 3 Vf) (hσ : PAF S 3 σf)
    (hU : PAF S 3 Uf) (i j : Fin 2) :
    PAF S 3 (fun a h => (wFlow (Zf a h) (Vf a h) h (σf a h) * weberM_up (Uf a h) h (Zf a h)) i j) :=
  paf_mulM (fun i j => weber_flow_paf hZ hV hσ i j) (fun i j => paf_Mup hZ hU i j) i j

lemma paf_flow_Mdn {Zf Vf σf Uf : α → ℝ → ℝ} (hZ : PAF S 3 Zf) (hV : PAF S 3 Vf) (hσ : PAF S 3 σf)
    (hU : PAF S 3 Uf) (i j : Fin 2) :
    PAF S 3 (fun a h => (wFlow (Zf a h) (Vf a h) h (σf a h) * weberM_dn (Uf a h) h (Zf a h)) i j) :=
  paf_mulM (fun i j => weber_flow_paf hZ hV hσ i j) (fun i j => paf_Mdn hZ hU i j) i j

/-! ### The difference quotients are the Weber end points -/

lemma weberStepUp_eq (Y : ℝ → ℝ) (u h : ℝ) : weberStepUp Y u h = dquot Y u 1 0 h := by
  unfold weberStepUp dquot
  by_cases h0 : h = 0 <;> simp [h0]

lemma weberStepDn_eq (Y : ℝ → ℝ) (u h : ℝ) : weberStepDn Y u h = dquot Y u (-1) 0 h := by
  unfold weberStepDn dquot
  by_cases h0 : h = 0
  · simp [h0]
  · simp only [h0, ite_false]
    rw [show u - h = u + -1 * h by ring]
    simp

lemma weberStepDn_shift (Y : ℝ → ℝ) (u h : ℝ) :
    weberStepDn Y (u + h / 2) h = dquot Y u (-1 / 2) (1 / 2) h := by
  unfold weberStepDn dquot
  by_cases h0 : h = 0
  · simp [h0]; norm_num
  · simp only [h0, ite_false]
    rw [show u + h / 2 - h = u + -1 / 2 * h by ring, show u + 1 / 2 * h = u + h / 2 by ring]

/-! ### The uniform statement -/

/-- **Uniform `h`-expansion of the Weber propagators and the model symbols** (all fields of `SymbolExpOn`).

For every family `(Y a, pp₀ a, qq₀ a, U a)`, `a ∈ S`, with `Y a` having four and `pp₀ a` three derivatives bounded
by `B` on `[L, R]`, `qq₀ a` bounded by `B` and base points `U a ∈ [a', b'] ⊂ (L, R)`, each of the following
families has a polynomial expansion of order `3` in `h` with degree, coefficient, remainder and radius constants
common to the whole family.  (The six items are the fields `sP, sM, cM, qe, bddP, bddM` of `SymbolExpOn`,
with `pp s h = pp₀ s`, `qq u h = qq₀ u`, evaluated at `u = U a`.) -/
theorem weber_symbolExp_family {L R a' b' B : ℝ} (hL : L < a') (hR : b' < R) (hB : 0 ≤ B)
    (Y pp0 qq0 : α → ℝ → ℝ) (U : α → ℝ) (hY : ∀ a ∈ S, BSB (Icc L R) 4 B (Y a))
    (hpp : ∀ a ∈ S, BSB (Icc L R) 3 B (pp0 a)) (hqq : ∀ a ∈ S, |qq0 a (U a)| ≤ B)
    (hU : ∀ a ∈ S, U a ∈ Icc a' b') :
    (∀ i j, PAF S 3 (fun a h => pp0 a (U a + h / 2) * weberPiP (Y a) (U a) h i j)) ∧
    (∀ i j, PAF S 3 (fun a h => pp0 a (U a - h / 2) * weberPiM (Y a) (U a) h i j)) ∧
    (∀ i j, PAF S 3 (fun a h => pp0 a (U a) * weberPiM (Y a) (U a + h / 2) h i j)) ∧
    PAF S 3 (fun a _ => qq0 a (U a)) ∧
    (∀ i j, PAF S 3 (fun a h => weberPiP (Y a) (U a) h i j)) ∧
    (∀ i j, PAF S 3 (fun a h => weberPiM (Y a) (U a) h i j)) := by
  have hUL : ∀ a ∈ S, U a ∈ Icc L R := fun a ha =>
    ⟨by linarith [(hU a ha).1], by linarith [(hU a ha).2]⟩
  have hY3 : ∀ a ∈ S, BSB (Icc L R) 3 B (Y a) := fun a ha => (hY a ha).mono (by norm_num)
  -- shifted values
  have shY : ∀ c : ℝ, PAF S 3 (fun a h => Y a (U a + c * h)) := fun c => PAF.shift hL hR hB Y U hY3 hU c
  have shP : ∀ c : ℝ, PAF S 3 (fun a h => pp0 a (U a + c * h)) := fun c => PAF.shift hL hR hB pp0 U hpp hU c
  have hY0 : PAF S 3 (fun a h => Y a (U a)) := PAF.of_bdd (fun a => Y a (U a)) (C := B)
    fun a ha => (hY a ha).bdd _ (hUL a ha)
  have hP0 : PAF S 3 (fun a h => pp0 a (U a)) := PAF.of_bdd (fun a => pp0 a (U a)) (C := B)
    fun a ha => (hpp a ha).bdd _ (hUL a ha)
  have hUa : PAF S 3 (fun a h => U a) := PAF.of_bdd U (C := max |a'| |b'|) fun a ha => by
    have := hU a ha
    rw [abs_le]; constructor
    · linarith [neg_abs_le a', le_max_left |a'| |b'|, this.1, le_abs_self a']
    · linarith [le_abs_self b', le_max_right |a'| |b'|, this.2]
  have hVp : PAF S 3 (fun a h => U a + h) := hUa.add (PAF.hid 3)
  have hVm : PAF S 3 (fun a h => U a - h) := hUa.sub (PAF.hid 3)
  have hVh : PAF S 3 (fun a h => U a + h / 2 - h) :=
    (hUa.add (PAF.mul_left_const (-1 / 2) (PAF.hid 3))).congr fun a _ h => by ring
  have hUh : PAF S 3 (fun a h => U a + h / 2) :=
    (hUa.add (PAF.mul_left_const (1 / 2) (PAF.hid 3))).congr fun a _ h => by ring
  have hσp : PAF S 3 (fun a h => weberStepUp (Y a) (U a) h) :=
    (paf_dquot hL hR hB Y U hY hU 1 0).congr fun a _ _ => (weberStepUp_eq _ _ _).symm
  have hσm : PAF S 3 (fun a h => weberStepDn (Y a) (U a) h) :=
    (paf_dquot hL hR hB Y U hY hU (-1) 0).congr fun a _ _ => (weberStepDn_eq _ _ _).symm
  have hσs : PAF S 3 (fun a h => weberStepDn (Y a) (U a + h / 2) h) :=
    (paf_dquot hL hR hB Y U hY hU (-1 / 2) (1 / 2)).congr fun a _ _ => (weberStepDn_shift _ _ _).symm
  have hZh : PAF S 3 (fun a h => Y a (U a + h / 2)) :=
    (shY (1 / 2)).congr fun a _ h => by ring_nf
  -- propagators
  have PiP : ∀ i j, PAF S 3 (fun a h => weberPiP (Y a) (U a) h i j) := fun i j =>
    paf_flow_Mup hY0 hVp hσp hUa i j
  have PiM : ∀ i j, PAF S 3 (fun a h => weberPiM (Y a) (U a) h i j) := fun i j =>
    paf_flow_Mdn hY0 hVm hσm hUa i j
  have PiMs : ∀ i j, PAF S 3 (fun a h => weberPiM (Y a) (U a + h / 2) h i j) := fun i j =>
    paf_flow_Mdn hZh hVh hσs hUh i j
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, ?_, PiP, PiM⟩
  · exact ((shP (1 / 2)).mul (PiP i j)).congr fun a _ h => by ring_nf
  · exact ((shP (-1 / 2)).mul (PiM i j)).congr fun a _ h => by ring_nf
  · exact hP0.mul (PiMs i j)
  · exact PAF.of_bdd (fun a => qq0 a (U a)) (C := B) hqq

lemma BSB.of_le {I : Set ℝ} {N : ℕ} {B B' : ℝ} {g : ℝ → ℝ} (h : BSB I N B g) (hB : B ≤ B') : BSB I N B' g :=
  ⟨h.1, fun n hn x hx => (h.2 n hn x hx).trans hB⟩

/-- **`weber_symbolExpOn`** (Phase III bulk package P3; the hypothesis `LocalCorrSetting.exp` of the corrector
theorem for the Weber ladder, `lem:cha-weber-ladder` and `eq:cha-symbol-exp` of the engine).

`Y ∈ C⁴` and `pp₀ ∈ C³` with bounded derivatives on `[L, R] ⊃ [a', b']`, `qq₀` bounded on `[a', b']`:
the Weber propagators and the model symbols satisfy `SymbolExpOn (Icc a' b') 3`.  The thickening `[L, R]` is
needed because `SymbolExpOn` evaluates `Y` and `pp₀` at `u ± h / 2`; the constants depend only on the smoothness
bounds and on `L, a', b', R` (`weber_symbolExp_family`). -/
theorem weber_symbolExpOn {L R a' b' : ℝ} (hL : L < a') (hR : b' < R) {Y pp0 qq0 : ℝ → ℝ}
    (hY : BSmoothOn (Icc L R) 4 Y) (hpp : BSmoothOn (Icc L R) 3 pp0) (hqq : BSmoothOn (Icc a' b') 0 qq0) :
    SymbolExpOn (Icc a' b') 3 (fun s _ => pp0 s) (fun u _ => qq0 u) (weberPiP Y) (weberPiM Y) := by
  obtain ⟨B1, hB1, h1⟩ := exists_bsb_of_bsmoothOn hY
  obtain ⟨B2, hB2, h2⟩ := exists_bsb_of_bsmoothOn hpp
  obtain ⟨B3, hB3, h3⟩ := exists_bsb_of_bsmoothOn hqq
  set B := max B1 (max B2 B3) with hB
  have hB0 : 0 ≤ B := le_max_of_le_left hB1
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := weber_symbolExp_family (S := Icc a' b') (α := ℝ) hL hR hB0
    (fun _ => Y) (fun _ => pp0) (fun _ => qq0) (fun u => u)
    (fun _ _ => h1.of_le (le_max_left _ _))
    (fun _ _ => h2.of_le ((le_max_left _ _).trans (le_max_right _ _)))
    (fun u hu => (h3.bdd u hu).trans ((le_max_right _ _).trans' (le_max_right _ _)))
    (fun u hu => hu)
  exact
    { sP := fun i j => papproxOn_iff_paf.mpr (F1 i j)
      sM := fun i j => papproxOn_iff_paf.mpr (F2 i j)
      qe := papproxOn_iff_paf.mpr F4
      cM := fun i j => papproxOn_iff_paf.mpr (F3 i j)
      bddP := fun i j => (papproxOn_iff_paf.mpr (F5 i j)).bdd
      bddM := fun i j => (papproxOn_iff_paf.mpr (F6 i j)).bdd }

/-- A single polynomial approximation of order `3` with explicit constants. -/
def PAt (D : ℕ) (C K δ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧ (∀ n, |p.coeff n| ≤ C) ∧ ∀ h : ℝ, |h| < δ → |f h - p.eval h| ≤ K * |h| ^ 3

/-- **Constants depending only on the smoothness bound.**  For `L < a' ≤ b' < R` and `B ≥ 0` there are `D, C, K, δ`
such that for *every* `Y, pp₀, qq₀, u` with `Y` four times and `pp₀` three times `B`-bounded on `[L, R]`,
`|qq₀ u| ≤ B` and `u ∈ [a', b']`, the model-symbol products and propagator entries of `SymbolExpOn` have a
polynomial expansion of order 3 in `h` with these constants (`PAt`).  (Obtained from `weber_symbolExp_family`
for the family of all admissible data.) -/
theorem weber_symbolExp_const {L R a' b' B : ℝ} (hL : L < a') (hR : b' < R) (hB : 0 ≤ B) (i j : Fin 2) :
    (∃ (D : ℕ) (C K δ : ℝ), 0 < δ ∧ ∀ (Y pp0 qq0 : ℝ → ℝ) (u : ℝ), BSB (Icc L R) 4 B Y → BSB (Icc L R) 3 B pp0 →
      |qq0 u| ≤ B → u ∈ Icc a' b' → PAt D C K δ (fun h => pp0 (u + h / 2) * weberPiP Y u h i j)) ∧
    (∃ (D : ℕ) (C K δ : ℝ), 0 < δ ∧ ∀ (Y pp0 qq0 : ℝ → ℝ) (u : ℝ), BSB (Icc L R) 4 B Y → BSB (Icc L R) 3 B pp0 →
      |qq0 u| ≤ B → u ∈ Icc a' b' → PAt D C K δ (fun h => pp0 (u - h / 2) * weberPiM Y u h i j)) ∧
    (∃ (D : ℕ) (C K δ : ℝ), 0 < δ ∧ ∀ (Y pp0 qq0 : ℝ → ℝ) (u : ℝ), BSB (Icc L R) 4 B Y → BSB (Icc L R) 3 B pp0 →
      |qq0 u| ≤ B → u ∈ Icc a' b' → PAt D C K δ (fun h => pp0 u * weberPiM Y (u + h / 2) h i j)) ∧
    (∃ (D : ℕ) (C K δ : ℝ), 0 < δ ∧ ∀ (Y pp0 qq0 : ℝ → ℝ) (u : ℝ), BSB (Icc L R) 4 B Y → BSB (Icc L R) 3 B pp0 →
      |qq0 u| ≤ B → u ∈ Icc a' b' → PAt D C K δ (fun h => weberPiP Y u h i j)) ∧
    (∃ (D : ℕ) (C K δ : ℝ), 0 < δ ∧ ∀ (Y pp0 qq0 : ℝ → ℝ) (u : ℝ), BSB (Icc L R) 4 B Y → BSB (Icc L R) 3 B pp0 →
      |qq0 u| ≤ B → u ∈ Icc a' b' → PAt D C K δ (fun h => weberPiM Y u h i j)) := by
  let A := (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × ℝ
  let T : Set A := {x | BSB (Icc L R) 4 B x.1 ∧ BSB (Icc L R) 3 B x.2.1 ∧ |x.2.2.1 x.2.2.2| ≤ B ∧
    x.2.2.2 ∈ Icc a' b'}
  obtain ⟨F1, F2, F3, -, F5, F6⟩ := weber_symbolExp_family (S := T) (α := A) hL hR hB
    (fun x => x.1) (fun x => x.2.1) (fun x => x.2.2.1) (fun x => x.2.2.2)
    (fun x hx => hx.1) (fun x hx => hx.2.1) (fun x hx => hx.2.2.1) (fun x hx => hx.2.2.2)
  have ex : ∀ {f : A → ℝ → ℝ}, PAF T 3 f → ∃ (D : ℕ) (C K δ : ℝ), 0 < δ ∧
      ∀ (Y pp0 qq0 : ℝ → ℝ) (u : ℝ), BSB (Icc L R) 4 B Y → BSB (Icc L R) 3 B pp0 → |qq0 u| ≤ B →
        u ∈ Icc a' b' → PAt D C K δ (f (Y, pp0, qq0, u)) := by
    intro f hf
    obtain ⟨D, C, K, δ, hδ, H⟩ := hf
    exact ⟨D, C, K, δ, hδ, fun Y pp0 qq0 u h1 h2 h3 h4 => H (Y, pp0, qq0, u) ⟨h1, h2, h3, h4⟩⟩
  exact ⟨ex (F1 i j), ex (F2 i j), ex (F3 i j), ex (F5 i j), ex (F6 i j)⟩

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weber_symbolExpOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.weber_symbolExpOn

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weber_symbolExp_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.weber_symbolExp_family

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weber_symbolExp_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.weber_symbolExp_const

end FormalResearch.JacobiEigenvectors.Charts
