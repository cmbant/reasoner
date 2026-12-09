module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkC4
public import FormalResearch.JacobiEigenvectors.Charts.BSmoothFam
public import FormalResearch.JacobiEigenvectors.Charts.WeberLadderExpansion
public import FormalResearch.JacobiEigenvectors.Charts.WeberLangerV0

/-!
# Paper J, Phase III P4: generic jet-family lemmas for the uniform corrector data

* `JetFam.hestenes4`: the `C^4` Hestenes reflection `hestenes4` of a jet family on `[0, T]` is a jet family on
  `[-(T/16), T]` (the jets below `0` are finite combinations of the jets above, `hestenes4_contDiffOn`).
* `bsb_of_jetFam`: a jet family on a compact parameter set has a *common* `BSB` bound on `[L, R]` (compactness of
  `S × [L, R]` and joint continuity of the jets); this is how every uniform smoothness constant of P4 is obtained.
* `weberV0sym`, `weberLanger0` and the jets of the symbols `V0`, `qq0` of the extended Weber chart.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
open FormalResearch.JacobiEigenvectors.Engine

section Generic

variable {Q : Type*} [TopologicalSpace Q] {S : Set Q}

/-- **The Hestenes reflection of a jet family is a jet family** (`lem:smo-refl`; gap G3 of the bulk package):
`f` of order `4` on `[0, T]` gives `hestenes4 ∘ f` of order `4` on `[-(T/16), T]`. -/
theorem jetFam_hestenes4 {T : ℝ} (hT : 0 < T) {f : Q → ℝ → ℝ} (hf : JetFam S (Icc 0 T) 4 f) :
    JetFam S (Icc (-(T / 16)) T) 4 (fun p => hestenes4 (f p)) := by
  refine ⟨fun p hp => (hestenes4_contDiffOn hT (hf.1 p hp)).1, fun j hj => ?_⟩
  set A : Q × ℝ → ℝ := fun w => iteratedDerivWithin j (f w.1) (Icc 0 T) w.2 with hA
  set Tm : ℝ → Q × ℝ → ℝ := fun κ w => iteratedDerivWithin j (f w.1) (Icc 0 T) (-κ * w.2) with hTm
  set B : Q × ℝ → ℝ := fun w =>
    (51 / 7 : ℝ) * (-1 : ℝ) ^ j * Tm 1 w - (255 / 28 : ℝ) * (-2 : ℝ) ^ j * Tm 2 w +
      (51 / 16 : ℝ) * (-4 : ℝ) ^ j * Tm 4 w - (85 / 224 : ℝ) * (-8 : ℝ) ^ j * Tm 8 w +
      (3 / 224 : ℝ) * (-16 : ℝ) ^ j * Tm 16 w with hB
  have hform : ∀ w ∈ S ×ˢ Icc (-(T / 16)) T,
      iteratedDerivWithin j (hestenes4 (f w.1)) (Icc (-(T / 16)) T) w.2 = if 0 ≤ w.2 then A w else B w := by
    intro w hw
    rw [(hestenes4_contDiffOn hT (hf.1 w.1 hw.1)).2 j hj w.2 hw.2]
    simp only [hA, hB, hTm, neg_one_mul]
  have hterm : ∀ κ : ℝ, 0 < κ → κ ≤ 16 →
      ContinuousOn (Tm κ) (S ×ˢ Icc (-(T / 16)) 0) := by
    intro κ hκ hκ16
    have hmap : MapsTo (fun w : Q × ℝ => (w.1, -κ * w.2)) (S ×ˢ Icc (-(T / 16)) 0) (S ×ˢ Icc 0 T) := by
      intro w hw
      obtain ⟨hw1, hw2, hw3⟩ := hw
      refine ⟨hw1, ?_, ?_⟩
      · nlinarith
      · nlinarith
    exact (hf.2 j hj).comp (by fun_prop : Continuous fun w : Q × ℝ => (w.1, -κ * w.2)).continuousOn hmap
  have hBc : ContinuousOn B (S ×ˢ Icc (-(T / 16)) 0) := by
    have h1 := hterm 1 one_pos (by norm_num)
    have h2 := hterm 2 two_pos (by norm_num)
    have h4 := hterm 4 (by norm_num) (by norm_num)
    have h8 := hterm 8 (by norm_num) (by norm_num)
    have h16 := hterm 16 (by norm_num) le_rfl
    simp only [hB]
    fun_prop
  have hAc : ContinuousOn A (S ×ˢ Icc 0 T) := hf.2 j hj
  have hcoeff : (51 / 7 : ℝ) * (-1 : ℝ) ^ j - (255 / 28 : ℝ) * (-2 : ℝ) ^ j +
      (51 / 16 : ℝ) * (-4 : ℝ) ^ j - (85 / 224 : ℝ) * (-8 : ℝ) ^ j +
      (3 / 224 : ℝ) * (-16 : ℝ) ^ j = 1 := by
    interval_cases j <;> norm_num
  have hcl1 : closure {w : Q × ℝ | 0 ≤ w.2} ⊆ {w : Q × ℝ | 0 ≤ w.2} :=
    closure_minimal (fun _ h => h) (isClosed_le continuous_const continuous_snd)
  have hcl2 : closure {w : Q × ℝ | ¬ 0 ≤ w.2} ⊆ {w : Q × ℝ | w.2 ≤ 0} :=
    closure_minimal (fun w hw => (not_le.mp hw).le) (isClosed_le continuous_snd continuous_const)
  have hcont : ContinuousOn (fun w : Q × ℝ => if 0 ≤ w.2 then A w else B w) (S ×ˢ Icc (-(T / 16)) T) := by
    refine ContinuousOn.if (p := fun w : Q × ℝ => 0 ≤ w.2) ?_ ?_ ?_
    · intro w hw
      have hfr : w ∈ closure {w : Q × ℝ | 0 ≤ w.2} ∩ closure {w : Q × ℝ | 0 ≤ w.2}ᶜ := by
        rw [← frontier_eq_closure_inter_closure]; exact hw.2
      have h1 : 0 ≤ w.2 := hcl1 hfr.1
      have h2 : w.2 ≤ 0 := hcl2 hfr.2
      have h0 : w.2 = 0 := le_antisymm h2 h1
      simp only [hA, hB, hTm]
      rw [h0]
      simp only [mul_zero]
      linear_combination (-(iteratedDerivWithin j (f w.1) (Icc 0 T) 0)) * hcoeff
    · refine hAc.mono ?_
      intro w hw
      exact ⟨hw.1.1, hcl1 hw.2, hw.1.2.2⟩
    · refine hBc.mono ?_
      intro w hw
      exact ⟨hw.1.1, hw.1.2.1, hcl2 hw.2⟩
  exact hcont.congr fun w hw => hform w hw

/-- **A common `BSB` bound from joint continuity of the jets** on a compact parameter set. -/
theorem bsb_of_jetFam {L R : ℝ} (hS : IsCompact S) (hLR : L < R) {N : ℕ} {g : Q → ℝ → ℝ}
    (hJ : JetFam S (Icc L R) N g) (hcd : ∀ p ∈ S, ∀ x ∈ Icc L R, ContDiffAt ℝ (N : WithTop ℕ∞) (g p) x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ S, BSB (Icc L R) N B (g p) := by
  have hUD : UniqueDiffOn ℝ (Icc L R) := uniqueDiffOn_Icc hLR
  obtain ⟨C, hC⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun w : Q × ℝ => ∑ k ∈ Finset.range (N + 1), |iteratedDerivWithin k (g w.1) (Icc L R) w.2|)
    (continuousOn_finsetSum _ fun k hk => (hJ.2 k (by simpa [Nat.lt_succ_iff] using hk)).abs)
  refine ⟨max C 0, le_max_right _ _, fun p hp => ⟨fun n hn x hx => ?_, fun n hn x hx => ?_⟩⟩
  · have hb := exists_bsb_of_bsmoothOn (bsmoothOn_of_contDiffAt isCompact_Icc (hcd p hp))
    obtain ⟨B', -, hB'⟩ := hb
    exact hB'.1 n hn x hx
  · have hcn : ContDiffAt ℝ (n : WithTop ℕ∞) (g p) x :=
      (hcd p hp x hx).of_le (by exact_mod_cast hn)
    have e : deriv^[n] (g p) x = iteratedDerivWithin n (g p) (Icc L R) x := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hUD hcn hx, iteratedDeriv_eq_iterate]
    rw [e]
    have h1 := hC (p, x) ⟨hp, hx⟩
    have h2 : |iteratedDerivWithin n (g p) (Icc L R) x| ≤
        ∑ k ∈ Finset.range (N + 1), |iteratedDerivWithin k (g p) (Icc L R) x| :=
      Finset.single_le_sum (f := fun k => |iteratedDerivWithin k (g p) (Icc L R) x|)
        (fun k _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
    refine h2.trans ((le_abs_self _).trans ?_) |>.trans (le_max_left _ _)
    simpa using h1

/-- `BSB` gives `BSmoothOn`. -/
lemma bsmoothOn_of_bsb : ∀ {N : ℕ} {I : Set ℝ} {B : ℝ} {g : ℝ → ℝ}, BSB I N B g → BSmoothOn I N g
  | 0, _, B, _, h => ⟨B, fun x hx => h.bdd x hx⟩
  | N + 1, _, B, _, h => ⟨⟨B, fun x hx => h.bdd x hx⟩, fun x hx => h.diff x hx, bsmoothOn_of_bsb h.deriv⟩

end Generic

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bsb_of_jetFam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bsb_of_jetFam

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.jetFam_hestenes4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jetFam_hestenes4

end FormalResearch.JacobiEigenvectors.Charts
