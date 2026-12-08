module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremA.ActionDerivative
public import FormalResearch.JacobiEigenvectors.TheoremA.ActionDerivativeStable
public import FormalResearch.JacobiEigenvectors.TheoremA.ActionDerivativeEdge
public import FormalResearch.JacobiEigenvectors.TheoremA.StepZero
public import FormalResearch.JacobiEigenvectors.TheoremA.Statements

/-!
# Paper J, `lem:tha-global-count` in Lean, part 3: the upper Lipschitz bound of the action, uniform on a compact parameter set

Source: Paper J `app_thmA.tex`, Lemma `lem:tha-global-count`, proof, first paragraph ("Its slope is bounded above and below in absolute value: `-S_0' = int_{u_-}^{u_+} T^{-1/2} du` on the open band ...
uniformly by compactness") and last sentence ("the upper Lipschitz bound on `S_0` gives the asserted distance in energy").

## Proved here (axiom-pinned)

* `integral_inv_sqrt_ab`: `int_a^b du / sqrt((u - a)(b - u)) = pi`.
* `integral_inv_sqrt_le`: if `f <= 0` off `(a, b)` and `f >= c (u - a)(b - u)` on `[a, b]` then `int_0^L f^{-1/2} <= pi / sqrt c`.
* `inv_sqrt_unif_bound`: for `StdAssump F P Kd r` and `[Jlo, Jhi]` in the open band of every `p in P`, `int_0^L T(u; X)^{-1/2} du <= D` for all `p in P`, `X in [Jlo, Jhi]`, with `D` independent of `p`, `X`.
  Proof: `stable_structure` on the parameter space `P x R` (data from `EK`, `base_data`, `E0_data`) gives a neighbourhood and a constant `c` at each point, `integral_inv_sqrt_le` the local bound,
  and a finite subcover of the compact `P x [Jlo, Jhi]` the uniform one.
* `actionS0_lip_on`: `S_0(p; .)` is `Lam`-Lipschitz on `[Jlo, Jhi]`, `Lam` independent of `p in P` (`actionS0_hasDerivAt_sym` and the mean value theorem).

## Differences from the paper

* Only the **upper** bound of `|S_0'|`, and only on an interval inside the open band (`Jlo, Jhi` strictly between the band ends of every `p`).  The paper also asserts the lower bound and the extension across the exceptional energies
  (collisions, soft edges); the gap argument does not use them (the soft windows are handled by the chart field `mu0_slope`).
* The bound is `pi / sqrt c` locally (a Hadamard-type bound from the simple-root structure); the paper obtains finite limits at the collisions by the substitution of its Step 1.

## Not formalised

The lower slope bound `|S_0'| >= c` and the Lipschitz bound across the band ends.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology MeasureTheory FormalResearch.JacobiEigenvectors.Setting
open ActionDeriv

/-- `int_a^b du / sqrt((u - a)(b - u)) = pi` (the general-interval form of `integral_inv_sqrt_unit`). -/
lemma integral_inv_sqrt_ab {a b : ℝ} (hab : a < b) :
    ∫ u in a..b, (Real.sqrt ((u - a) * (b - u)))⁻¹ = Real.pi := by
  have hw : 0 < b - a := sub_pos.mpr hab
  have h := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (f := fun u : ℝ => (Real.sqrt ((u - a) * (b - u)))⁻¹) (b - a) a
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at h
  rw [← h]
  have hfun : ∀ s : ℝ, (Real.sqrt (((b - a) * s + a - a) * (b - ((b - a) * s + a))))⁻¹ =
      (b - a)⁻¹ * (Real.sqrt (s * (1 - s)))⁻¹ := by
    intro s
    have e : ((b - a) * s + a - a) * (b - ((b - a) * s + a)) = (b - a) ^ 2 * (s * (1 - s)) := by ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw.le, mul_inv]
  simp only [hfun]
  rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_unit]
  field_simp

/-- **The `T^{-1/2}` integral is bounded by the Hadamard constant**: if `f <= 0` off `(a, b)` and `f >= c (u - a)(b - u)` on `[a, b]`, then `int_0^L f^{-1/2} <= pi / sqrt c`. -/
lemma integral_inv_sqrt_le {L a b c : ℝ} {f : ℝ → ℝ} (hc0 : 0 < c) (ha0 : 0 ≤ a) (hab : a < b) (hbL : b ≤ L)
    (hfa : f a ≤ 0) (hfb : f b ≤ 0) (hout : ∀ u ∈ Icc 0 L, u ∉ Icc a b → f u ≤ 0)
    (hlow : ∀ u ∈ Icc a b, c * ((u - a) * (b - u)) ≤ f u) :
    ∫ u in (0 : ℝ)..L, (Real.sqrt (f u))⁻¹ ≤ Real.pi / Real.sqrt c := by
  have hL0 : 0 ≤ L := by linarith
  have h1 : ∫ u in (0 : ℝ)..L, (Real.sqrt (f u))⁻¹ = ∫ u in a..b, (Real.sqrt (f u))⁻¹ := by
    rw [intervalIntegral.integral_of_le hL0, intervalIntegral.integral_of_le hab.le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc ha0 hbL) ?_
    intro u hu
    have hle : f u ≤ 0 := by
      by_cases hm : u ∈ Icc a b
      · have hua : u = a := by
          by_contra hne
          exact hu.2 ⟨lt_of_le_of_ne hm.1 (Ne.symm hne), hm.2⟩
        rw [hua]; exact hfa
      · exact hout u ⟨hu.1.1.le, hu.1.2⟩ hm
    rw [Real.sqrt_eq_zero_of_nonpos hle, inv_zero]
  rw [h1, intervalIntegral.integral_of_le hab.le]
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
  have hG : IntegrableOn (fun u => (Real.sqrt c)⁻¹ * (Real.sqrt ((u - a) * (b - u)))⁻¹) (Ioc a b) := by
    have := (intervalIntegrable_inv_sqrt hab).const_mul (Real.sqrt c)⁻¹
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le] at this
  have hmono : ∫ u in Ioc a b, (Real.sqrt (f u))⁻¹ ≤ ∫ u in Ioc a b, (Real.sqrt c)⁻¹ * (Real.sqrt ((u - a) * (b - u)))⁻¹ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun u => inv_nonneg.2 (Real.sqrt_nonneg _)) hG ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun u hu => ?_
    rcases hu.2.lt_or_eq with hub | hub
    · have hP : 0 < (u - a) * (b - u) := mul_pos (by linarith [hu.1]) (by linarith)
      have hsP : 0 < Real.sqrt ((u - a) * (b - u)) := Real.sqrt_pos.2 hP
      have hle : Real.sqrt c * Real.sqrt ((u - a) * (b - u)) ≤ Real.sqrt (f u) := by
        rw [← Real.sqrt_mul hc0.le]
        exact Real.sqrt_le_sqrt (hlow u ⟨hu.1.le, hu.2⟩)
      calc (Real.sqrt (f u))⁻¹ ≤ (Real.sqrt c * Real.sqrt ((u - a) * (b - u)))⁻¹ := inv_anti₀ (by positivity) hle
        _ = (Real.sqrt c)⁻¹ * (Real.sqrt ((u - a) * (b - u)))⁻¹ := mul_inv _ _
    · rw [hub, Real.sqrt_eq_zero_of_nonpos hfb, inv_zero]
      positivity
  refine hmono.trans (le_of_eq ?_)
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hab.le, integral_inv_sqrt_ab hab]
  field_simp

section Lip

variable {Par : Type*} [TopologicalSpace Par]

/-- `C^2` principal symbols and (H1)--(H3) at every parameter of `P` (a local copy of the `StdAssump` projection, which lives in a heavier module). -/
lemma stdAssump_hyp_C2' {F : SymbolFamily Par} {P : Set Par} {Kd r : ℕ} (hr : StdAssump F P Kd r) {p : Par} (hp : p ∈ P) :
    ∃ g : ℝ, Hyp F.L (F.G 0 p) (F.B 0 p) g ∧ ContDiffOn ℝ 2 (F.G 0 p) (Icc 0 F.L) ∧ ContDiffOn ℝ 2 (F.B 0 p) (Icc 0 F.L) := by
  obtain ⟨-, hEK, g, hg⟩ := hr
  have hbud : regBudget (max (2 * Kd - 1) 0) ≤ r := hEK.budget
  have hr2 : (2 : ℕ) ≤ r := le_trans (by unfold regBudget; omega) hbud
  refine ⟨g, hg p hp, ?_, ?_⟩
  · have := (hEK.reg 0 (Nat.zero_le _)).1.1 p hp
    simp only [Nat.mul_zero, Nat.sub_zero] at this
    exact this.of_le (by exact_mod_cast hr2)
  · have := (hEK.reg 0 (Nat.zero_le _)).2.1 p hp
    simp only [Nat.mul_zero, Nat.sub_zero] at this
    exact this.of_le (by exact_mod_cast hr2)

/-- Joint continuity of the order-`0` and order-`1` jets of a `JetReg` family. -/
lemma jet_cont01 {f : Par → ℝ → ℝ} {P : Set Par} {L : ℝ} {r : ℕ} (h : JetReg f P L r) (hr : 1 ≤ r) :
    ContinuousOn (fun q : Par × ℝ => f q.1 q.2) (P ×ˢ Icc 0 L) ∧
      ContinuousOn (fun q : Par × ℝ => derivWithin (f q.1) (Icc 0 L) q.2) (P ×ˢ Icc 0 L) := by
  refine ⟨?_, ?_⟩
  · simpa using h.2 0 (Nat.zero_le _)
  · simpa [iteratedDerivWithin_one] using h.2 1 hr

/-- **Uniform bound of `int_0^L T^{-1/2}`** over a compact parameter set and a compact energy interval inside the open band: the integral of `lem:tha-geom`/`eq:cp-S0p`,
bounded through the stable simple-zero structure (`stable_structure`, a Hadamard-type bound `<= pi / sqrt c` locally) and a finite subcover of `P x [Jlo, Jhi]`. -/
lemma inv_sqrt_unif_bound {F : SymbolFamily Par} {P : Set Par} {Kd r : ℕ} (hs : StdAssump F P Kd r) {Jlo Jhi : ℝ}
    (hband : ∀ p ∈ P, F.bandLo p < Jlo ∧ Jhi < F.bandHi p) :
    ∃ D : ℝ, ∀ p ∈ P, ∀ X ∈ Icc Jlo Jhi,
      ∫ u in (0 : ℝ)..F.L, (Real.sqrt (Tfun F.L (F.G 0 p) (F.B 0 p) X u))⁻¹ ≤ D := by
  have hPc : IsCompact P := hs.1
  have hEK : EK F P Kd r := hs.2.1
  have hr2 : (2 : ℕ) ≤ r := le_trans (by unfold regBudget; omega) hEK.budget
  have hGJ : JetReg (F.G 0) P F.L r := by
    simpa only [Nat.mul_zero, Nat.sub_zero] using (hEK.reg 0 (Nat.zero_le _)).1
  have hBJ : JetReg (F.B 0) P F.L r := by
    simpa only [Nat.mul_zero, Nat.sub_zero] using (hEK.reg 0 (Nat.zero_le _)).2
  obtain ⟨hGc, hGc1⟩ := jet_cont01 hGJ (by omega)
  obtain ⟨hBc, hBc1⟩ := jet_cont01 hBJ (by omega)
  have : CompactSpace P := isCompact_iff_compactSpace.1 hPc
  set L := F.L with hLdef
  have hL : 0 < L := F.L_pos
  -- the parameter space `P x R` and the data `f`, `f1`
  let f : ℝ → ↥P × ℝ → ℝ := fun u l => 4 * E0 L (F.G 0 l.1.1) u - (l.2 - F.B 0 l.1.1 u) ^ 2
  let f1 : ℝ → ↥P × ℝ → ℝ := fun u l =>
    4 * E1G L (F.G 0 l.1.1) u + 2 * (l.2 - F.B 0 l.1.1 u) * derivWithin (F.B 0 l.1.1) (Icc 0 L) u
  have hφ : Continuous (fun q : ℝ × (↥P × ℝ) => ((q.2.1.1 : Par), q.1)) :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).prodMk continuous_fst
  have hmaps : MapsTo (fun q : ℝ × (↥P × ℝ) => ((q.2.1.1 : Par), q.1)) (Icc 0 L ×ˢ univ) (P ×ˢ Icc 0 L) :=
    fun q hq => ⟨q.2.1.2, hq.1⟩
  have cG : ContinuousOn (fun q : ℝ × (↥P × ℝ) => F.G 0 q.2.1.1 q.1) (Icc 0 L ×ˢ univ) := hGc.comp hφ.continuousOn hmaps
  have cG1 : ContinuousOn (fun q : ℝ × (↥P × ℝ) => derivWithin (F.G 0 q.2.1.1) (Icc 0 L) q.1) (Icc 0 L ×ˢ univ) :=
    hGc1.comp hφ.continuousOn hmaps
  have cB : ContinuousOn (fun q : ℝ × (↥P × ℝ) => F.B 0 q.2.1.1 q.1) (Icc 0 L ×ˢ univ) := hBc.comp hφ.continuousOn hmaps
  have cB1 : ContinuousOn (fun q : ℝ × (↥P × ℝ) => derivWithin (F.B 0 q.2.1.1) (Icc 0 L) q.1) (Icc 0 L ×ˢ univ) :=
    hBc1.comp hφ.continuousOn hmaps
  have c1 : ContinuousOn (fun q : ℝ × (↥P × ℝ) => q.1) (Icc 0 L ×ˢ univ) := continuousOn_fst
  have c2 : ContinuousOn (fun q : ℝ × (↥P × ℝ) => q.2.2) (Icc 0 L ×ˢ univ) := continuous_snd.snd.continuousOn
  have hfc : ContinuousOn (fun q : ℝ × (↥P × ℝ) => f q.1 q.2) (Icc 0 L ×ˢ univ) := by
    simp only [f, E0]
    exact (continuousOn_const.mul ((c1.mul (continuousOn_const.sub c1)).mul cG)).sub ((c2.sub cB).pow 2)
  have hf1c : ContinuousOn (fun q : ℝ × (↥P × ℝ) => f1 q.1 q.2) (Icc 0 L ×ˢ univ) := by
    simp only [f1, E1G]
    exact (continuousOn_const.mul (((continuousOn_const.sub (continuousOn_const.mul c1)).mul cG).add
      ((c1.mul (continuousOn_const.sub c1)).mul cG1))).add ((continuousOn_const.mul (c2.sub cB)).mul cB1)
  have key : ∀ l0 : ↥P × ℝ, l0.2 ∈ Icc Jlo Jhi → ∃ V : Set (↥P × ℝ), IsOpen V ∧ l0 ∈ V ∧ ∃ D : ℝ, ∀ l ∈ V,
      ∫ u in (0 : ℝ)..L, (Real.sqrt (f u l))⁻¹ ≤ D := by
    intro l0 hl0
    obtain ⟨g, hyp, hG2, hB2⟩ := stdAssump_hyp_C2' hs l0.1.2
    have hb := hband l0.1.1 l0.1.2
    obtain ⟨a0, b0, ha0, hab, hb0, -, -, hza, hzb, hneg, hpos, hda, hdb⟩ :=
      base_data hL hyp hG2 hB2 (X := l0.2) (by exact lt_of_lt_of_le hb.1 hl0.1) (by exact lt_of_le_of_lt hl0.2 hb.2)
    obtain ⟨hEd, -, hE0, hEL, -⟩ := E0_data hL hyp hG2
    have hfd : ∀ l : ↥P × ℝ, ∀ u ∈ Icc 0 L, HasDerivWithinAt (fun v => f v l) (f1 u l) (Icc 0 L) u := by
      intro l u hu
      obtain ⟨g', hyp', hG2', hB2'⟩ := stdAssump_hyp_C2' hs l.1.2
      obtain ⟨hEd', -, -, -, -⟩ := E0_data hL hyp' hG2'
      obtain ⟨hBd', -⟩ := B_data hL hB2'
      exact ((hEd' u hu).const_mul 4).sub (((hasDerivWithinAt_const u (Icc 0 L) l.2).sub (hBd' u hu)).pow 2) |>.congr_deriv
        (by simp only [f1, Pi.sub_apply]; ring)
    obtain ⟨V, hVo, hl0V, a, b, c, hc0, -, hprop⟩ := stable_structure (f := f) (f1 := f1) (l0 := l0) hfc hfd hf1c
      (fun l => by
        obtain ⟨g', hyp', hG2', -⟩ := stdAssump_hyp_C2' hs l.1.2
        show 4 * E0 L (F.G 0 l.1.1) 0 - (l.2 - F.B 0 l.1.1 0) ^ 2 ≤ 0
        rw [HypMorse.E0_zero]; nlinarith only [sq_nonneg (l.2 - F.B 0 l.1.1 0)])
      (fun l => by
        show 4 * E0 L (F.G 0 l.1.1) L - (l.2 - F.B 0 l.1.1 L) ^ 2 ≤ 0
        rw [HypMorse.E0_L]; nlinarith only [sq_nonneg (l.2 - F.B 0 l.1.1 L)])
      ha0 hab hb0 hza hzb hneg hpos hda hdb
    refine ⟨V, hVo, hl0V, Real.pi / Real.sqrt c, fun l hl => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hprop l hl
    exact integral_inv_sqrt_le (f := fun u => f u l) hc0 h1 h2 h3 h4.le h5.le
      (fun u hu hnu => by
        by_contra hcon
        exact hnu ((h6 u hu).1 (not_le.mp hcon).le)) h7
  choose! V hVo hl0V D hD using key
  have hQc : IsCompact ({l : ↥P × ℝ | l.2 ∈ Icc Jlo Jhi}) := by
    have : ({l : ↥P × ℝ | l.2 ∈ Icc Jlo Jhi}) = (univ : Set ↥P) ×ˢ Icc Jlo Jhi := by
      ext l; simp
    rw [this]
    exact isCompact_univ.prod isCompact_Icc
  obtain ⟨t, htQ, hcov⟩ := hQc.elim_nhds_subcover V (fun l hl => (hVo l hl).mem_nhds (hl0V l hl))
  refine ⟨∑ l ∈ t, |D l|, fun p hp X hX => ?_⟩
  have hmem : ((⟨p, hp⟩ : ↥P), X) ∈ ({l : ↥P × ℝ | l.2 ∈ Icc Jlo Jhi}) := hX
  obtain ⟨l', hl't, hl'V⟩ := Set.mem_iUnion₂.1 (hcov hmem)
  calc ∫ u in (0 : ℝ)..F.L, (Real.sqrt (Tfun F.L (F.G 0 p) (F.B 0 p) X u))⁻¹
      ≤ D l' := hD l' (htQ l' hl't) _ hl'V
    _ ≤ |D l'| := le_abs_self _
    _ ≤ ∑ l ∈ t, |D l| := Finset.single_le_sum (f := fun l => |D l|) (fun l _ => abs_nonneg _) hl't

/-- **The upper Lipschitz bound of the action** (the premise of `eigGapBound_of_labels`; paper: `S_0' = -int T^{-1/2}` bounded, `lem:tha-geom`/`eq:cp-S0p`): under the standing assumptions
on a compact `P`, and an energy interval `[Jlo, Jhi]` in the open band of every `p in P`, `S_0(p; .)` is `Lam`-Lipschitz on `[Jlo, Jhi]` with `Lam` independent of `p`. -/
theorem actionS0_lip_on {F : SymbolFamily Par} {P : Set Par} {Kd r : ℕ} (hs : StdAssump F P Kd r) {Jlo Jhi : ℝ}
    (hband : ∀ p ∈ P, F.bandLo p < Jlo ∧ Jhi < F.bandHi p) :
    ∃ Lam : ℝ, 0 < Lam ∧ ∀ p ∈ P, ∀ x ∈ Icc Jlo Jhi, ∀ y ∈ Icc Jlo Jhi,
      |actionS0 F p x - actionS0 F p y| ≤ Lam * |x - y| := by
  obtain ⟨D, hD⟩ := inv_sqrt_unif_bound hs hband
  refine ⟨max D 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun p hp x hx y hy => ?_⟩
  obtain ⟨g, hyp, hG2, hB2⟩ := stdAssump_hyp_C2' hs hp
  have hder : ∀ X ∈ Icc Jlo Jhi, HasDerivWithinAt (actionS0 F p)
      (-∫ u in (0 : ℝ)..F.L, (Real.sqrt (Tfun F.L (F.G 0 p) (F.B 0 p) X u))⁻¹) (Icc Jlo Jhi) X := by
    intro X hX
    have hb := hband p hp
    exact (actionS0_hasDerivAt_sym F.L_pos hyp hG2 hB2 (X := X) (lt_of_lt_of_le hb.1 hX.1)
      (lt_of_le_of_lt hX.2 hb.2)).hasDerivWithinAt
  have hbd : ∀ X ∈ Icc Jlo Jhi, ‖-∫ u in (0 : ℝ)..F.L, (Real.sqrt (Tfun F.L (F.G 0 p) (F.B 0 p) X u))⁻¹‖ ≤ max D 1 := by
    intro X hX
    have h0 : 0 ≤ ∫ u in (0 : ℝ)..F.L, (Real.sqrt (Tfun F.L (F.G 0 p) (F.B 0 p) X u))⁻¹ :=
      intervalIntegral.integral_nonneg F.L_pos.le (fun u _ => inv_nonneg.2 (Real.sqrt_nonneg _))
    rw [norm_neg, Real.norm_of_nonneg h0]
    exact (hD p hp X hX).trans (le_max_left _ _)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Icc Jlo Jhi) hy hx
  simpa [Real.norm_eq_abs, abs_sub_comm] using this

end Lip

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.actionS0_lip_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.actionS0_lip_on

end FormalResearch.JacobiEigenvectors.TheoremA

end
