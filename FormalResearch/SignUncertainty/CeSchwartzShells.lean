module

public import FormalResearch.SignUncertainty.Headlines
public import FormalResearch.SignUncertainty.CeHbLiftStrict
public import FormalResearch.SignUncertainty.CeSchwartzSmoothing

/-!
# `cor:ce-schwartz-shells` (2): the canonical bounded-remainder criterion for Schwartz pairs (Paper I)

Source: `CFT/sign_uncertainty/paper/ce_radius.tex`, `cor:ce-schwartz-shells` (2): "The bounded-remainder criterion of
`thm:ce-canonical-iff` (3) likewise holds with weak or strict Schwartz shell signs", with the radius bookkeeping
`R η₀ + η₀²/2`, `η₀ = d^{-1/2}`, of the proof.

* `IsShellSchwartzAdmissible`, `IsShellStrictSchwartzAdmissible` and their radius sets
  `ceShellSchwartzRadiusSet`, `ceShellStrictSchwartzRadiusSet`: the prescribed-shell class of `Radii.lean` (radial,
  normalised) with Schwartz competitors, with weak (`h ≤ 0`) or strict (`h < 0`) signs at the shells.
* `ShellBoundedRemainderFor D S`: the bounded-remainder statement `(ii)` of `thm:ce-canonical-iff` (3)
  for an arbitrary family `S r d` of admissible radii (`ShellBoundedRemainder D` is the case `ceShellRadiusSet D`).
* `ce_hb_lift_strict_schwartz`: `thm:ce-hb-lift` with Schwartz competitors and strict shell signs, from
  `ce_hb_lift_strict_proved` and `ce_schwartz_smoothing` for the compact shell set `X`, with `η₀ = d^{-1/2}`.
* `thm_ce_canonical_iff_schwartz`: `LaplaceNonneg D ↔ ShellBoundedRemainder` for the strict-Schwartz, the
  weak-Schwartz, the strict continuous and the weak continuous (`thm:ce-canonical-iff` (3)) shell classes.

`cor:ce-schwartz-shells` (1) for every compact `X` (radial or not) is `ce_schwartz_shells_chain` in
`CeSchwartzShellRadii`. Not covered (see `PLAN.md`): the exact-coefficient and uniform-convergence clauses of (2), which
need the Airy-LP leftovers (`par:ce-one-profile` for general `S`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real FourierTransform SchwartzMap

namespace FormalResearch.SignUncertainty

open FormalResearch.CohnElkies FormalResearch.Special

/-! ### Schwartz shell classes -/

/-- The prescribed-shell class (`IsShellAdmissible`) with a Schwartz competitor. -/
structure IsShellSchwartzAdmissible (D : ShellHBData) (r : ℝ → ℕ → ℝ) (d : ℕ) (R : ℝ) (h : Euc d → ℝ) : Prop
    extends IsShellAdmissible D r d R h where
  schwartz : ∃ S : 𝓢(Euc d, ℂ), ∀ x : Euc d, S x = (h x : ℂ)

/-- The strict-shell class (`IsShellStrictAdmissible`) with a Schwartz competitor. -/
structure IsShellStrictSchwartzAdmissible (D : ShellHBData) (r : ℝ → ℕ → ℝ) (d : ℕ) (R : ℝ) (h : Euc d → ℝ) :
    Prop extends IsShellStrictAdmissible D r d R h where
  schwartz : ∃ S : 𝓢(Euc d, ℂ), ∀ x : Euc d, S x = (h x : ℂ)

/-- Admissible radii of the weak-shell Schwartz problem. -/
def ceShellSchwartzRadiusSet (D : ShellHBData) (r : ℝ → ℕ → ℝ) (d : ℕ) : Set ℝ :=
  {R : ℝ | ∃ h : Euc d → ℝ, IsShellSchwartzAdmissible D r d R h}

/-- Admissible radii of the strict-shell Schwartz problem. -/
def ceShellStrictSchwartzRadiusSet (D : ShellHBData) (r : ℝ → ℕ → ℝ) (d : ℕ) : Set ℝ :=
  {R : ℝ | ∃ h : Euc d → ℝ, IsShellStrictSchwartzAdmissible D r d R h}

theorem ceShellStrictSchwartzRadiusSet_subset_schwartz (D : ShellHBData) (r : ℝ → ℕ → ℝ) (d : ℕ) :
    ceShellStrictSchwartzRadiusSet D r d ⊆ ceShellSchwartzRadiusSet D r d :=
  fun _ ⟨_, H⟩ => ⟨_, ⟨H.toIsShellStrictAdmissible.toWeak, H.schwartz⟩⟩

theorem ceShellStrictSchwartzRadiusSet_subset_strict (D : ShellHBData) (r : ℝ → ℕ → ℝ) (d : ℕ) :
    ceShellStrictSchwartzRadiusSet D r d ⊆ ceShellStrictRadiusSet D r d :=
  fun _ ⟨_, H⟩ => ⟨_, H.toIsShellStrictAdmissible⟩

theorem ceShellSchwartzRadiusSet_subset (D : ShellHBData) (r : ℝ → ℕ → ℝ) (d : ℕ) :
    ceShellSchwartzRadiusSet D r d ⊆ ceShellRadiusSet D r d :=
  fun _ ⟨_, H⟩ => ⟨_, H.toIsShellAdmissible⟩

/-- The compact set `X` of the prescribed shells: the union of the spheres `‖x‖²/2 = shellSite t (r t) d`,
`t ∈ D.S`, `t ≠ D.tm` (empty spheres, for a negative site, contribute nothing). -/
def shellSet (D : ShellHBData) (r : ℝ → ℕ → ℝ) (d : ℕ) : Set (Euc d) :=
  ⋃ t ∈ D.S.erase D.tm, {x : Euc d | ‖x‖ ^ 2 / 2 = shellSite t (r t) d}

lemma mem_shellSet {D : ShellHBData} {r : ℝ → ℕ → ℝ} {d : ℕ} {x : Euc d} :
    x ∈ shellSet D r d ↔ ∃ t ∈ D.S, t ≠ D.tm ∧ ‖x‖ ^ 2 / 2 = shellSite t (r t) d := by
  simp only [shellSet, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_erase, exists_prop]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, h3⟩; exact ⟨t, h2, h1, h3⟩
  · rintro ⟨t, h2, h1, h3⟩; exact ⟨t, ⟨h1, h2⟩, h3⟩

lemma isCompact_shellSet (D : ShellHBData) (r : ℝ → ℕ → ℝ) (d : ℕ) : IsCompact (shellSet D r d) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine (D.S.erase D.tm).finite_toSet.isClosed_biUnion fun t _ => ?_
    exact isClosed_eq ((continuous_norm.pow 2).div_const _) continuous_const
  · refine (Bornology.isBounded_biUnion_finset (D.S.erase D.tm)).2 fun t _ => ?_
    refine (Metric.isBounded_closedBall (x := (0 : Euc d)) (r := 1 + 2 * shellSite t (r t) d)).subset
      fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    nlinarith [sq_nonneg (‖x‖ - 1)]

/-- A strict-shell admissible competitor can be replaced by a strict-shell Schwartz competitor at radius
`R + η₀` (`lem:ce-schwartz` with `X` the shell set). -/
theorem IsShellStrictAdmissible.schwartz_radius {D : ShellHBData} {r : ℝ → ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {R : ℝ} {h : Euc d → ℝ} (H : IsShellStrictAdmissible D r d R h) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    R + η₀ ∈ ceShellStrictSchwartzRadiusSet D r d := by
  obtain ⟨h', hS, hneg, hrad⟩ := ce_schwartz_smoothing hd H.toIsContinuousL1CEAdmissible
    (isCompact_shellSet D r d) (fun x hx => by
      obtain ⟨t, ht, htm, hx'⟩ := mem_shellSet.mp hx
      exact H.shells_strict t ht htm x hx') hη₀
  refine ⟨h', ⟨⟨hS.toIsContinuousL1CEAdmissible, hrad H.radial, fun t ht htm x hx => ?_⟩, hS.schwartz⟩⟩
  exact hneg x (mem_shellSet.mpr ⟨t, ht, htm, hx⟩)

/-! ### Bounded remainder for an arbitrary class of radii -/

/-- `thm:ce-canonical-iff` (3)(ii) for the radii `S r d` (`ShellBoundedRemainder D` is the case
`S = ceShellRadiusSet D`): for every offset bound `R_off ≥ 0`, uniformly over offsets `|r t d'| ≤ R_off`, for large
`d` the class is nonempty and `(inf S)²/2 = d/(2π²) - (t_m/β₁)(d/2)^{1/3} + O(1)`. -/
def ShellBoundedRemainderFor (D : ShellHBData) (S : (ℝ → ℕ → ℝ) → ℕ → Set ℝ) : Prop :=
  ∀ R_off : ℝ, 0 ≤ R_off →
    ∃ (C : ℝ) (d₀ : ℕ), ∀ r : ℝ → ℕ → ℝ, (∀ t d', |r t d'| ≤ R_off) →
      ∀ d : ℕ, d₀ ≤ d → (S r d).Nonempty ∧
        |(sInf (S r d)) ^ 2 / 2 -
          ((d : ℝ) / (2 * π ^ 2) - (D.tm / hankelBeta1) * ((d : ℝ) / 2) ^ (1 / 3 : ℝ))| ≤ C

/-- `ShellBoundedRemainder D` is the statement for the weak continuous class. -/
theorem shellBoundedRemainder_iff_for (D : ShellHBData) :
    ShellBoundedRemainder D ↔ ShellBoundedRemainderFor D (ceShellRadiusSet D) := Iff.rfl

/-- Monotonicity: a bounded remainder for a smaller class, sandwiched between `S₁ ⊆ S₂ ⊆ ceShellRadiusSet`, gives
it for the larger class (the lower bound is `shellReduction_proved`). -/
theorem ShellBoundedRemainderFor.mono {D : ShellHBData} {S₁ S₂ : (ℝ → ℕ → ℝ) → ℕ → Set ℝ}
    (h12 : ∀ r d, S₁ r d ⊆ S₂ r d) (h2 : ∀ r d, S₂ r d ⊆ ceShellRadiusSet D r d)
    (H : ShellBoundedRemainderFor D S₁) : ShellBoundedRemainderFor D S₂ := by
  intro R_off hR
  obtain ⟨C, d₀, hC⟩ := H R_off hR
  obtain ⟨C₁, d₁, h₁⟩ := shellReduction_proved D R_off hR
  refine ⟨max C C₁, max d₀ d₁, fun r hr d hd => ?_⟩
  obtain ⟨hne, hb⟩ := hC r hr d (le_trans (le_max_left _ _) hd)
  have hne2 : (S₂ r d).Nonempty := hne.mono (h12 r d)
  refine ⟨hne2, ?_⟩
  have hpos2 : ∀ R ∈ S₂ r d, 0 < R := fun R hR => shell_mem_pos (h2 r d hR)
  have hpos1 : ∀ R ∈ S₁ r d, 0 < R := fun R hR => hpos2 R (h12 r d hR)
  have hlo := sinf_sq_ge hne2 hpos2
    (fun R hR => h₁ d (le_trans (le_max_right _ _) hd) r hr R (h2 r d hR))
  have hle : sInf (S₂ r d) ≤ sInf (S₁ r d) :=
    csInf_le_csInf ⟨0, fun R hR => (hpos2 R hR).le⟩ hne (h12 r d)
  have h0 : 0 ≤ sInf (S₂ r d) := le_csInf hne2 fun R hR => (hpos2 R hR).le
  have hsq : (sInf (S₂ r d)) ^ 2 / 2 ≤ (sInf (S₁ r d)) ^ 2 / 2 := by nlinarith
  rw [abs_le] at hb ⊢
  constructor <;> linarith [le_max_left C C₁, le_max_right C C₁, hb.1, hb.2]

/-! ### `thm:ce-hb-lift` for Schwartz competitors with strict shell signs -/

/-- `thm:ce-hb-lift` (`CeHbLift`) with Schwartz competitors and strict shell signs: the radius in
`ceShellStrictSchwartzRadiusSet D r d`. -/
def CeHbLiftStrictSchwartz (D : ShellHBData) : Prop :=
  (∀ y : ℝ, 0 < y → 0 ≤ airyLaplace (fun u => -(D.G (u : ℂ)).re) y) →
    ∀ R_off : ℝ, 0 ≤ R_off → ∃ (K₀ : ℝ) (d₀ : ℕ), ∀ d : ℕ, d₀ ≤ d →
      ∀ r : ℝ → ℕ → ℝ, (∀ t d', |r t d'| ≤ R_off) →
        ∃ (R : ℝ), R ∈ ceShellStrictSchwartzRadiusSet D r d ∧
          R ^ 2 / 2 ≤ (d : ℝ) / (2 * π ^ 2) - (D.tm / hankelBeta1) * ((d : ℝ) / 2) ^ (1 / 3 : ℝ) + K₀

/-- For `d ≥ 2` the Airy-order term is at most `d`: `(d/2)^{1/3} ≤ d`. -/
lemma rpow_third_le {d : ℕ} (hd : 2 ≤ d) : ((d : ℝ) / 2) ^ (1 / 3 : ℝ) ≤ d := by
  have hx : (1 : ℝ) ≤ (d : ℝ) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  calc ((d : ℝ) / 2) ^ (1 / 3 : ℝ) ≤ ((d : ℝ) / 2) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = (d : ℝ) / 2 := Real.rpow_one _
    _ ≤ d := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith

/-- **`thm:ce-hb-lift` for Schwartz pairs with strict shell signs** (`cor:ce-schwartz-shells` (2)): unconditional.
From `ce_hb_lift_strict_proved`, `ce_schwartz_smoothing` for the shell set `X = shellSet D r d`, and the radius
bookkeeping `(R + η₀)²/2 = R²/2 + R η₀ + η₀²/2` with `η₀ = d^{-1/2}`, `R² = O(d)`. -/
theorem ce_hb_lift_strict_schwartz (D : ShellHBData) : CeHbLiftStrictSchwartz D := by
  intro hL R_off hR
  obtain ⟨K₀, d₀, h₀⟩ := ce_hb_lift_strict_proved D hL R_off hR
  set a : ℝ := -(D.tm / hankelBeta1) with ha
  have htm_neg : D.tm < 0 := lt_of_le_of_lt D.tm_le_airyZero_one (by linarith [airyZero_one.2])
  have ha0 : 0 ≤ a := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg htm_neg.le hankelBeta1_pos.le)
  set B : ℝ := 1 / π ^ 2 + 2 * a + 2 * |K₀| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨K₀ + (B + 1) / 2 + 1 / 2, max d₀ 2, fun d hd r hr => ?_⟩
  have hd0 : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have hd2 : 2 ≤ d := le_trans (le_max_right _ _) hd
  obtain ⟨R, ⟨h, hH⟩, hRle⟩ := h₀ d hd0 r hr
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set η₀ : ℝ := 1 / Real.sqrt d with hη₀
  have hη₀pos : 0 < η₀ := by positivity
  have hη₀sq : η₀ ^ 2 = 1 / d := by
    rw [hη₀, div_pow, Real.sq_sqrt hdpos.le, one_pow]
  have hRpos : 0 < R := hH.toIsContinuousL1CEAdmissible.toIsCohnElkiesAdmissible.r_pos
  refine ⟨R + η₀, hH.schwartz_radius (by omega) hη₀pos, ?_⟩
  -- `R² ≤ B d`
  have hq := rpow_third_le hd2
  have hq0 : 0 ≤ ((d : ℝ) / 2) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hRsq : R ^ 2 ≤ B * d := by
    have h1 : R ^ 2 / 2 ≤ (d : ℝ) / (2 * π ^ 2) + a * ((d : ℝ) / 2) ^ (1 / 3 : ℝ) + K₀ := by
      rw [ha]; linarith
    have h2 : a * ((d : ℝ) / 2) ^ (1 / 3 : ℝ) ≤ a * d := mul_le_mul_of_nonneg_left hq ha0
    have h3 : K₀ ≤ |K₀| * d := by
      calc K₀ ≤ |K₀| := le_abs_self _
        _ ≤ |K₀| * d := le_mul_of_one_le_right (abs_nonneg _) hd1
    have h4 : (d : ℝ) / (2 * π ^ 2) = (1 / π ^ 2) * d / 2 := by field_simp
    rw [hB]; nlinarith [h1, h2, h3, h4]
  -- `R η₀ ≤ (B + 1) / 2`
  have hRη : R * η₀ ≤ (B + 1) / 2 := by
    have : (R * η₀) ^ 2 ≤ B := by
      rw [mul_pow, hη₀sq]
      calc R ^ 2 * (1 / d) ≤ B * d * (1 / d) := by gcongr
        _ = B := by field_simp
    nlinarith [sq_nonneg (R * η₀ - 1)]
  have hη₀small : η₀ ^ 2 / 2 ≤ 1 / 2 := by
    rw [hη₀sq]
    have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hdpos]; exact hd1
    linarith
  have hexp : (R + η₀) ^ 2 / 2 = R ^ 2 / 2 + R * η₀ + η₀ ^ 2 / 2 := by ring
  rw [hexp]
  linarith

/-! ### The bounded-remainder criterion for the four shell classes -/

/-- A lift `∃ R ∈ S r d, R²/2 ≤ model + K₀` into a subclass `S ⊆ ceShellRadiusSet` gives the bounded remainder
(the lower bound is `shellReduction_proved`). -/
theorem ShellBoundedRemainderFor.of_lift {D : ShellHBData} {S : (ℝ → ℕ → ℝ) → ℕ → Set ℝ}
    (hS : ∀ r d, S r d ⊆ ceShellRadiusSet D r d)
    (hlift : ∀ R_off : ℝ, 0 ≤ R_off → ∃ (K₀ : ℝ) (d₀ : ℕ), ∀ d : ℕ, d₀ ≤ d →
      ∀ r : ℝ → ℕ → ℝ, (∀ t d', |r t d'| ≤ R_off) → ∃ R ∈ S r d,
        R ^ 2 / 2 ≤ (d : ℝ) / (2 * π ^ 2) - (D.tm / hankelBeta1) * ((d : ℝ) / 2) ^ (1 / 3 : ℝ) + K₀) :
    ShellBoundedRemainderFor D S := by
  intro R_off hR
  obtain ⟨C₁, d₁, h₁⟩ := shellReduction_proved D R_off hR
  obtain ⟨K₀, d₂, h₂⟩ := hlift R_off hR
  refine ⟨max C₁ K₀, max d₁ d₂, fun r hr d hd => ?_⟩
  obtain ⟨R, hRm, hRle⟩ := h₂ d (le_trans (le_max_right _ _) hd) r hr
  have hne : (S r d).Nonempty := ⟨R, hRm⟩
  refine ⟨hne, ?_⟩
  have hpos : ∀ R ∈ S r d, 0 < R := fun R hR => shell_mem_pos (hS r d hR)
  have hlo := sinf_sq_ge hne hpos
    (fun R hR => h₁ d (le_trans (le_max_left _ _) hd) r hr R (hS r d hR))
  have hup := sinf_sq_le hpos hRm
  rw [abs_le]
  constructor <;> linarith [le_max_left C₁ K₀, le_max_right C₁ K₀]

/-- `LaplaceNonneg D` gives the bounded remainder for the strict-shell Schwartz class. -/
theorem shellBoundedRemainder_strictSchwartz (D : ShellHBData) (hi : LaplaceNonneg D) :
    ShellBoundedRemainderFor D (ceShellStrictSchwartzRadiusSet D) :=
  ShellBoundedRemainderFor.of_lift
    (fun r d => (ceShellStrictSchwartzRadiusSet_subset_strict D r d).trans
      (ceShellStrictRadiusSet_subset D r d))
    (fun R_off hR => ce_hb_lift_strict_schwartz D hi R_off hR)

/-- `thm:ce-canonical-iff` (3), (i) ⇔ (ii) for Schwartz competitors (`cor:ce-schwartz-shells` (2), the
bounded-remainder clause), unconditional: for every `D : ShellHBData`, `ℒ_y(-G_N) ≥ 0` for all `y > 0`
(`LaplaceNonneg D`) is equivalent to the bounded remainder `(inf S)²/2 = d/(2π²) - (t_m/β₁)(d/2)^{1/3} + O(1)`,
uniformly over bounded offsets, for the shell class with Schwartz competitors and strict shell signs
(`ceShellStrictSchwartzRadiusSet`), with Schwartz competitors and weak signs (`ceShellSchwartzRadiusSet`), with
continuous competitors and strict signs (`ceShellStrictRadiusSet`), and (`thm:ce-canonical-iff` (3)) with continuous
competitors and weak signs (`ceShellRadiusSet`). The shell results are in integer dimensions. -/
theorem thm_ce_canonical_iff_schwartz (D : ShellHBData) :
    (LaplaceNonneg D ↔ ShellBoundedRemainderFor D (ceShellStrictSchwartzRadiusSet D)) ∧
    (LaplaceNonneg D ↔ ShellBoundedRemainderFor D (ceShellSchwartzRadiusSet D)) ∧
    (LaplaceNonneg D ↔ ShellBoundedRemainderFor D (ceShellStrictRadiusSet D)) ∧
    (LaplaceNonneg D ↔ ShellBoundedRemainder D) := by
  have hback : ShellBoundedRemainder D → LaplaceNonneg D := fun h =>
    shell_iv_to_i D (shell_ii_to_iii_liminf h)
  have hss := shellBoundedRemainder_strictSchwartz D
  have hsw : ∀ r d, ceShellStrictSchwartzRadiusSet D r d ⊆ ceShellSchwartzRadiusSet D r d :=
    ceShellStrictSchwartzRadiusSet_subset_schwartz D
  have hst : ∀ r d, ceShellStrictSchwartzRadiusSet D r d ⊆ ceShellStrictRadiusSet D r d :=
    ceShellStrictSchwartzRadiusSet_subset_strict D
  have hweak : ∀ r d, ceShellStrictSchwartzRadiusSet D r d ⊆ ceShellRadiusSet D r d :=
    fun r d => (hst r d).trans (ceShellStrictRadiusSet_subset D r d)
  have h4 : ∀ hi : LaplaceNonneg D, ShellBoundedRemainder D := fun hi =>
    ShellBoundedRemainderFor.mono hweak (fun _ _ => subset_rfl) (hss hi)
  refine ⟨⟨hss, fun h => hback (ShellBoundedRemainderFor.mono hweak (fun _ _ => subset_rfl) h)⟩,
    ⟨fun hi => ShellBoundedRemainderFor.mono hsw (ceShellSchwartzRadiusSet_subset D) (hss hi),
      fun h => hback (ShellBoundedRemainderFor.mono (ceShellSchwartzRadiusSet_subset D)
        (fun _ _ => subset_rfl) h)⟩,
    ⟨fun hi => ShellBoundedRemainderFor.mono hst (ceShellStrictRadiusSet_subset D) (hss hi),
      fun h => hback (ShellBoundedRemainderFor.mono (ceShellStrictRadiusSet_subset D)
        (fun _ _ => subset_rfl) h)⟩,
    ⟨h4, hback⟩⟩

/-- info: 'FormalResearch.SignUncertainty.thm_ce_canonical_iff_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.thm_ce_canonical_iff_schwartz

/-- info: 'FormalResearch.SignUncertainty.ce_hb_lift_strict_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ce_hb_lift_strict_schwartz

end FormalResearch.SignUncertainty
