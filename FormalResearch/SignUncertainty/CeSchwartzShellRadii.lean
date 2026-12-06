module

public import FormalResearch.SignUncertainty.CeSchwartzSmoothing

/-!
# `cor:ce-schwartz-shells` (1): the chain of shell radii for a compact `X` (Paper I)

Source: `CFT/sign_uncertainty/paper/ce_radius.tex`, `cor:ce-schwartz-shells` (1): for compact `X ⊆ ℝ^d`, with
`R_int^w(X), R_int^s(X)` the continuous-integrable infima with `h ≤ 0` resp. `h < 0` on `X` and
`R_S^w(X), R_S^s(X)` the Schwartz infima (in each case `h ≤ 0` beyond the terminal radius, `h(0) = ĥ(0) > 0`,
`ĥ ≥ 0`),
`R_int^w(X) ≤ R_S^w(X) ≤ R_S^s(X) = R_int^s(X)`, "also with all competitors radial", and for `X = ∅` the
continuous and Schwartz radii agree.

* `ceXWeakIntSet`, `ceXStrictIntSet`, `ceXWeakSchwartzSet`, `ceXStrictSchwartzSet`: the four radius sets
  (admissible terminal radii `r`), each with a flag `rad` requiring radial competitors.
* `ceRadiusInf A`: the infimum of a set of radii in `EReal` (`+∞` for the empty set, as in the paper; Lean's
  real `sInf ∅ = 0` would make the chain false for classes that are empty).
* `ce_schwartz_shells_chain`: the chain, proved from the inclusions of the classes and `ce_schwartz_smoothing`
  (`R_S^s ≤ R_int^s` is the paper's "increase of the terminal radius can be made arbitrarily small").
  It holds for every compact `X` and every integer dimension `d ≥ 1`, with or without radial competitors, and
  needs no nonemptiness hypothesis. Radiality is carried by the smoothing lemma for any compact `X`, so the
  "union of spheres" of the paper's radial clause is not needed for this chain.
* `ce_schwartz_shells_chain_real`: the same chain for Lean's real `sInf`, under the hypothesis that the strict
  continuous class is nonempty (which makes all four classes nonempty).
* `ce_schwartz_shells_empty`: for `X = ∅` the four infima are equal.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform SchwartzMap

namespace FormalResearch.SignUncertainty

open FormalResearch.CohnElkies

/-! ### The four radius sets -/

/-- Terminal radii `r` of continuous integrable Cohn-Elkies pairs (`IsContinuousL1CEAdmissible d r h`: `h, ĥ ∈ L¹`,
`ĥ ≥ 0`, `h(0) = ĥ(0) > 0`, `h ≤ 0` for `‖x‖ ≥ r`) with `h ≤ 0` on `X` (`R_int^w(X)`); with `rad = true` the
competitors are radial. -/
def ceXWeakIntSet (d : ℕ) (rad : Bool) (X : Set (Euc d)) : Set ℝ :=
  {r : ℝ | ∃ h : Euc d → ℝ, IsContinuousL1CEAdmissible d r h ∧ (rad = true → IsRadialFn h) ∧
    ∀ x ∈ X, h x ≤ 0}

/-- As `ceXWeakIntSet`, with `h < 0` on `X` (`R_int^s(X)`). -/
def ceXStrictIntSet (d : ℕ) (rad : Bool) (X : Set (Euc d)) : Set ℝ :=
  {r : ℝ | ∃ h : Euc d → ℝ, IsContinuousL1CEAdmissible d r h ∧ (rad = true → IsRadialFn h) ∧
    ∀ x ∈ X, h x < 0}

/-- As `ceXWeakIntSet`, with Schwartz competitors (`R_S^w(X)`). -/
def ceXWeakSchwartzSet (d : ℕ) (rad : Bool) (X : Set (Euc d)) : Set ℝ :=
  {r : ℝ | ∃ h : Euc d → ℝ, IsSchwartzCEAdmissible d r h ∧ (rad = true → IsRadialFn h) ∧
    ∀ x ∈ X, h x ≤ 0}

/-- As `ceXStrictIntSet`, with Schwartz competitors (`R_S^s(X)`). -/
def ceXStrictSchwartzSet (d : ℕ) (rad : Bool) (X : Set (Euc d)) : Set ℝ :=
  {r : ℝ | ∃ h : Euc d → ℝ, IsSchwartzCEAdmissible d r h ∧ (rad = true → IsRadialFn h) ∧
    ∀ x ∈ X, h x < 0}

/-- The infimum of a set of radii, in `EReal` (`+∞` if the set is empty). -/
noncomputable def ceRadiusInf (A : Set ℝ) : EReal := sInf (((↑) : ℝ → EReal) '' A)

/-! ### Inclusions of the classes -/

theorem ceXStrictSchwartzSet_subset_weakSchwartz (d : ℕ) (rad : Bool) (X : Set (Euc d)) :
    ceXStrictSchwartzSet d rad X ⊆ ceXWeakSchwartzSet d rad X :=
  fun _ ⟨h, H, hr, hs⟩ => ⟨h, H, hr, fun x hx => (hs x hx).le⟩

theorem ceXWeakSchwartzSet_subset_weakInt (d : ℕ) (rad : Bool) (X : Set (Euc d)) :
    ceXWeakSchwartzSet d rad X ⊆ ceXWeakIntSet d rad X :=
  fun _ ⟨h, H, hr, hs⟩ => ⟨h, H.toIsContinuousL1CEAdmissible, hr, hs⟩

theorem ceXStrictSchwartzSet_subset_strictInt (d : ℕ) (rad : Bool) (X : Set (Euc d)) :
    ceXStrictSchwartzSet d rad X ⊆ ceXStrictIntSet d rad X :=
  fun _ ⟨h, H, hr, hs⟩ => ⟨h, H.toIsContinuousL1CEAdmissible, hr, hs⟩

theorem ceXStrictIntSet_subset_weakInt (d : ℕ) (rad : Bool) (X : Set (Euc d)) :
    ceXStrictIntSet d rad X ⊆ ceXWeakIntSet d rad X :=
  fun _ ⟨h, H, hr, hs⟩ => ⟨h, H, hr, fun x hx => (hs x hx).le⟩

/-- `lem:ce-schwartz` in the form used by the corollary: a strict continuous competitor at radius `r` gives a
strict Schwartz competitor at every radius `r + η₀`, `η₀ > 0` (radial if the original is). -/
theorem add_mem_ceXStrictSchwartzSet {d : ℕ} (hd : 1 ≤ d) {rad : Bool} {X : Set (Euc d)} (hX : IsCompact X)
    {r : ℝ} (hr : r ∈ ceXStrictIntSet d rad X) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    r + η₀ ∈ ceXStrictSchwartzSet d rad X := by
  obtain ⟨h, hadm, hrad, hneg⟩ := hr
  obtain ⟨h', hS, hneg', hrad'⟩ := ce_schwartz_smoothing hd hadm hX hneg hη₀
  exact ⟨h', hS, fun hb => hrad' (hrad hb), hneg'⟩

/-! ### Infima -/

/-- If `A ⊆ B` and every `r ∈ B` is approximated from above by elements of `A`, the infima agree. -/
theorem ceRadiusInf_eq_of_approx {A B : Set ℝ} (hAB : A ⊆ B) (happ : ∀ r ∈ B, ∀ η : ℝ, 0 < η → r + η ∈ A) :
    ceRadiusInf A = ceRadiusInf B := by
  refine le_antisymm ?_ (sInf_le_sInf (Set.image_mono hAB))
  refine le_sInf ?_
  rintro _ ⟨r, hr, rfl⟩
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨q, hrq, hqc⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  have hrq' : r < q := EReal.coe_lt_coe_iff.mp hrq
  have hqA : q ∈ A := by
    have := happ r hr (q - r) (by linarith)
    rwa [add_sub_cancel] at this
  exact (sInf_le (Set.mem_image_of_mem ((↑) : ℝ → EReal) hqA)).trans hqc.le

/-- **`cor:ce-schwartz-shells` (1)** (`ce_radius.tex`), integer dimension `d ≥ 1`, compact `X ⊆ ℝ^d`:
`R_int^w(X) ≤ R_S^w(X) ≤ R_S^s(X) = R_int^s(X)`, in `EReal` (infimum of an empty class `= +∞`), with the flag
`rad` for "all competitors radial". The first two inequalities are inclusions of classes; the equality is
`ce_schwartz_smoothing` (the radius increase `η₀` can be made arbitrarily small). Proved (unconditional). -/
theorem ce_schwartz_shells_chain {d : ℕ} (hd : 1 ≤ d) (rad : Bool) {X : Set (Euc d)} (hX : IsCompact X) :
    ceRadiusInf (ceXWeakIntSet d rad X) ≤ ceRadiusInf (ceXWeakSchwartzSet d rad X) ∧
    ceRadiusInf (ceXWeakSchwartzSet d rad X) ≤ ceRadiusInf (ceXStrictSchwartzSet d rad X) ∧
    ceRadiusInf (ceXStrictSchwartzSet d rad X) = ceRadiusInf (ceXStrictIntSet d rad X) :=
  ⟨sInf_le_sInf (Set.image_mono (ceXWeakSchwartzSet_subset_weakInt d rad X)),
   sInf_le_sInf (Set.image_mono (ceXStrictSchwartzSet_subset_weakSchwartz d rad X)),
   ceRadiusInf_eq_of_approx (ceXStrictSchwartzSet_subset_strictInt d rad X) fun _ hr _ hη =>
     add_mem_ceXStrictSchwartzSet hd hX hr hη⟩

/-- `cor:ce-schwartz-shells` (1) for Lean's real `sInf` (`sInf ∅ = 0`), under the hypothesis that the strict
continuous class is nonempty; this makes all four classes nonempty (they contain it up to `η₀`, by
`add_mem_ceXStrictSchwartzSet`). All four classes are bounded below by `0`. The equality needs no hypothesis. -/
theorem ce_schwartz_shells_chain_real {d : ℕ} (hd : 1 ≤ d) (rad : Bool) {X : Set (Euc d)} (hX : IsCompact X)
    (hne : (ceXStrictIntSet d rad X).Nonempty) :
    sInf (ceXWeakIntSet d rad X) ≤ sInf (ceXWeakSchwartzSet d rad X) ∧
    sInf (ceXWeakSchwartzSet d rad X) ≤ sInf (ceXStrictSchwartzSet d rad X) ∧
    sInf (ceXStrictSchwartzSet d rad X) = sInf (ceXStrictIntSet d rad X) := by
  obtain ⟨r₀, hr₀⟩ := hne
  have hSne : (ceXStrictSchwartzSet d rad X).Nonempty := ⟨r₀ + 1, add_mem_ceXStrictSchwartzSet hd hX hr₀ one_pos⟩
  have hbS : ∀ {A : Set ℝ}, (∀ r ∈ A, 0 < r) → BddBelow A := fun h => ⟨0, fun r hr => (h r hr).le⟩
  have pos_wi : ∀ r ∈ ceXWeakIntSet d rad X, 0 < r := fun _ ⟨_, H, _⟩ => H.r_pos
  have pos_ws : ∀ r ∈ ceXWeakSchwartzSet d rad X, 0 < r := fun _ ⟨_, H, _⟩ => H.r_pos
  have pos_ss : ∀ r ∈ ceXStrictSchwartzSet d rad X, 0 < r := fun _ ⟨_, H, _⟩ => H.r_pos
  have pos_si : ∀ r ∈ ceXStrictIntSet d rad X, 0 < r := fun _ ⟨_, H, _⟩ => H.r_pos
  refine ⟨csInf_le_csInf (hbS pos_wi) (hSne.mono (ceXStrictSchwartzSet_subset_weakSchwartz d rad X))
      (ceXWeakSchwartzSet_subset_weakInt d rad X),
    csInf_le_csInf (hbS pos_ws) hSne (ceXStrictSchwartzSet_subset_weakSchwartz d rad X), ?_⟩
  refine le_antisymm ?_ (csInf_le_csInf (hbS pos_si) hSne (ceXStrictSchwartzSet_subset_strictInt d rad X))
  refine le_csInf ⟨r₀, hr₀⟩ fun r hr => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact (csInf_le (hbS pos_ss) (add_mem_ceXStrictSchwartzSet hd hX hr hε))

/-- `cor:ce-schwartz-shells` (1), the case `X = ∅`: the four infima coincide ("with `X = ∅` the continuous and
Schwartz radii agree"; for real `sInf` this is `ce_schwartz_radius_eq_L1_radius`). -/
theorem ce_schwartz_shells_empty {d : ℕ} (hd : 1 ≤ d) (rad : Bool) :
    ceRadiusInf (ceXWeakIntSet d rad ∅) = ceRadiusInf (ceXWeakSchwartzSet d rad ∅) ∧
    ceRadiusInf (ceXWeakSchwartzSet d rad ∅) = ceRadiusInf (ceXStrictSchwartzSet d rad ∅) ∧
    ceRadiusInf (ceXStrictSchwartzSet d rad ∅) = ceRadiusInf (ceXStrictIntSet d rad ∅) := by
  obtain ⟨h1, h2, h3⟩ := ce_schwartz_shells_chain hd rad (isCompact_empty (X := Euc d))
  have e1 : ceXWeakIntSet d rad ∅ = ceXStrictIntSet d rad ∅ := by
    ext r; simp [ceXWeakIntSet, ceXStrictIntSet]
  have e2 : ceXWeakSchwartzSet d rad ∅ = ceXStrictSchwartzSet d rad ∅ := by
    ext r; simp [ceXWeakSchwartzSet, ceXStrictSchwartzSet]
  refine ⟨le_antisymm h1 ?_, le_antisymm h2 ?_, h3⟩
  · rw [e2, h3, ← e1]
  · rw [← e2]

/-- info: 'FormalResearch.SignUncertainty.ce_schwartz_shells_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ce_schwartz_shells_chain

/-- info: 'FormalResearch.SignUncertainty.ce_schwartz_shells_chain_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ce_schwartz_shells_chain_real

/-- info: 'FormalResearch.SignUncertainty.ce_schwartz_shells_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ce_schwartz_shells_empty

end FormalResearch.SignUncertainty
