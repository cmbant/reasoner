module

public import FormalResearch.SignUncertainty.CeWeightedLimits

/-!
# `prop:ce-finite-attainment`: the limit of a normalised minimising sequence (Paper I)

Source: `CFT/sign_uncertainty/paper/ce_radius.tex`, proof of `prop:ce-finite-attainment`: "take a normalized minimizing sequence
`(h_j, g_j)`, `g_j = ĥ_j ≥ 0`, with terminal thresholds `T_j → T` bounded by `B`.  We have `M[g_j] = 1`, `|h_j| ≤ 1`,
`∫ h_j ρ₀ = 1`, and `(h_j)_+` supported in `[0, B]`.  Consequently `M[h_j] ≤ 2 ∫_0^B ρ₀ - 1`.  The compactness lemma gives a locally
uniform limit `(h, g)` off zero.  Dominated convergence of the positive parts and Fatou for the negative parts give `∫ h ρ₀ ≥ 1`,
while `g ≥ 0` and `M[g] ≤ 1`.  Thus `g(0) = ∫ h ρ₀ ≥ 1 ≥ h(0) = M[g] > 0`.  All the physical signs pass to the limit."

* `ce_normalized_facts`: for a feasible pair with `h(0) = 1`: `g(0) = 1`, `∫ g ρ₀ = M[g] = 1`, `∫ h ρ₀ = 1`, `|h| ≤ 1` on `[0, ∞)`.
* `ce_minimizing_limit`: for feasible pairs `(h n, g n)` at thresholds `T n → Tl`, `h n(0) = 1`, `h n ≤ 0` on a set `S ⊆ (0, ∞)`,
  there are a subsequence and a Hankel pair `(h', g')` with the locally uniform convergence, `h' ≤ 0` on `S ∪ [Tl, ∞)`,
  `g' ≥ 0`, `0 < h'(0) = M[g'] ≤ 1 ≤ g'(0) = ∫ h' ρ₀`, and the convergence of the integrals of the positive parts (used for
  Scheffé in `CeFiniteAttainment`).

Proved (unconditional).  The origin equality `g'(0) = h'(0)` is the buffer step (`CeFiniteBuffer`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.SignUncertainty

/-- A feasible Cohn-Elkies pair is a Hankel pair. -/
lemma IsHankelCEFeasible.toPairFn {c T : ℝ} {h g : ℝ → ℝ} (H : IsHankelCEFeasible c T h g) : IsHankelPairFn c h g :=
  ⟨H.h_cont, H.g_cont, H.h_int, H.g_int, H.g_eq, H.h_eq⟩

/-- Normalised feasible pair: `g(0) = 1`, `∫ g ρ₀ = M[g] = 1`, `∫ h ρ₀ = 1`, `|h| ≤ 1`. -/
lemma ce_normalized_facts {c T : ℝ} (hc : 1 / 2 < c) {h g : ℝ → ℝ} (H : IsHankelCEFeasible c T h g)
    (h0 : h 0 = 1) :
    g 0 = 1 ∧ (∫ s in Ioi (0 : ℝ), g s * hankelRho0 c s) = 1 ∧ hankelMass c g = 1 ∧
      (∫ s in Ioi (0 : ℝ), h s * hankelRho0 c s) = 1 ∧ ∀ Δ : ℝ, 0 ≤ Δ → |h Δ| ≤ 1 := by
  have hc0 : 0 < c := by linarith
  have hg0 : g 0 = 1 := by rw [← H.origin, h0]
  have hIg : (∫ s in Ioi (0 : ℝ), g s * hankelRho0 c s) = 1 := by
    rw [← besselHankelTransform_zero hc0, H.h_eq 0 (mem_Ici.mpr le_rfl), h0]
  have hMg : hankelMass c g = 1 := by
    rw [← hIg]
    unfold hankelMass
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
    rw [abs_of_nonneg (H.g_nonneg s hs.le)]
  refine ⟨hg0, hIg, hMg, ?_, fun Δ hΔ => ?_⟩
  · rw [← besselHankelTransform_zero hc0, H.g_eq 0 (mem_Ici.mpr le_rfl), hg0]
  · rw [← H.h_eq Δ (mem_Ici.mpr hΔ), ← hMg]
    exact abs_besselHankelTransform_le hc H.g_int Δ

lemma integrableOn_pos_part_rho0 {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun s => f s * hankelRho0 c s) (Ioi 0)) :
    IntegrableOn (fun s => max (f s) 0 * hankelRho0 c s) (Ioi 0) := by
  have hp : IntegrableOn (fun s => max (f s * hankelRho0 c s) 0) (Ioi 0) := hf.pos_part
  refine hp.congr_fun (fun s (hs : 0 < s) => ?_) measurableSet_Ioi
  have h0 := hankelRho0_nonneg hc hs.le
  beta_reduce
  rcases le_total (f s) 0 with h | h
  · rw [max_eq_right h, zero_mul, max_eq_right (mul_nonpos_of_nonpos_of_nonneg h h0)]
  · rw [max_eq_left h, max_eq_left (mul_nonneg h h0)]

lemma integrableOn_neg_part_rho0 {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun s => f s * hankelRho0 c s) (Ioi 0)) :
    IntegrableOn (fun s => max (-f s) 0 * hankelRho0 c s) (Ioi 0) :=
  integrableOn_pos_part_rho0 hc (f := fun s => -f s)
    ((hf.neg).congr_fun (fun s _ => by simp only [Pi.neg_apply]; ring) measurableSet_Ioi)

/-- `M[f] = 2 ∫ f₊ ρ₀ - ∫ f ρ₀`. -/
lemma hankelMass_eq_pos_part {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun s => f s * hankelRho0 c s) (Ioi 0)) :
    hankelMass c f = 2 * (∫ s in Ioi (0 : ℝ), max (f s) 0 * hankelRho0 c s) -
      ∫ s in Ioi (0 : ℝ), f s * hankelRho0 c s := by
  unfold hankelMass
  rw [← integral_const_mul, ← integral_sub ((integrableOn_pos_part_rho0 hc hf).const_mul 2) hf]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
  have h0 := hankelRho0_nonneg hc hs.le
  rcases le_total (f s) 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]; ring
  · rw [max_eq_left h, abs_of_nonneg h]; ring

/-- `∫ f₋ ρ₀ = ∫ f₊ ρ₀ - ∫ f ρ₀`. -/
lemma integral_neg_part_rho0 {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun s => f s * hankelRho0 c s) (Ioi 0)) :
    (∫ s in Ioi (0 : ℝ), max (-f s) 0 * hankelRho0 c s) =
      (∫ s in Ioi (0 : ℝ), max (f s) 0 * hankelRho0 c s) - ∫ s in Ioi (0 : ℝ), f s * hankelRho0 c s := by
  rw [← integral_sub (integrableOn_pos_part_rho0 hc hf) hf]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rcases le_total (f s) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- **`prop:ce-finite-attainment`, the limit of a normalised minimising sequence** (see the module docstring).  Real `c > 1/2`,
`S ⊆ (0, ∞)` arbitrary; the `(h n, g n)` are feasible at `T n → Tl` with `h n(0) = 1` and `h n ≤ 0` on `S`.  Proved
(unconditional). -/
theorem ce_minimizing_limit {c Tl : ℝ} (hc : 1 / 2 < c) {S : Set ℝ} (hS : S ⊆ Ioi 0) {T : ℕ → ℝ} {h g : ℕ → ℝ → ℝ}
    (H : ∀ n, IsHankelCEFeasible c (T n) (h n) (g n)) (h0 : ∀ n, h n 0 = 1)
    (hSn : ∀ n, ∀ s ∈ S, h n s ≤ 0) (hT : Tendsto T atTop (𝓝 Tl)) :
    ∃ (φ : ℕ → ℕ) (h' g' : ℝ → ℝ), StrictMono φ ∧ IsHankelPairFn c h' g' ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → TendstoUniformlyOn (fun k => h (φ k)) h' atTop (Icc a b)) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → TendstoUniformlyOn (fun k => g (φ k)) g' atTop (Icc a b)) ∧
      (∀ s ∈ S, h' s ≤ 0) ∧ 0 ≤ Tl ∧ (∀ Δ : ℝ, Tl ≤ Δ → h' Δ ≤ 0) ∧ (∀ Δ : ℝ, 0 ≤ Δ → 0 ≤ g' Δ) ∧
      0 < h' 0 ∧ h' 0 = hankelMass c g' ∧ hankelMass c g' ≤ 1 ∧ 1 ≤ g' 0 ∧
      g' 0 = ∫ s in Ioi (0 : ℝ), h' s * hankelRho0 c s ∧
      Tendsto (fun k => ∫ s in Ioi (0 : ℝ), max (h (φ k) s) 0 * hankelRho0 c s) atTop
        (𝓝 (∫ s in Ioi (0 : ℝ), max (h' s) 0 * hankelRho0 c s)) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨B, hB⟩ := hT.bddAbove_range
  have hTB : ∀ n, T n ≤ B := fun n => hB ⟨n, rfl⟩
  have hB0 : 0 ≤ B := (H 0).T_nonneg.trans (hTB 0)
  have hT0 : 0 ≤ Tl := ge_of_tendsto' hT fun n => (H n).T_nonneg
  have F := fun n => ce_normalized_facts hc (H n) (h0 n)
  -- the dominating function of the positive parts
  set bnd : ℝ → ℝ := (Ioc 0 B).indicator (hankelRho0 c) with hbnd
  have hbnd_int : IntegrableOn bnd (Ioi 0) :=
    ((hankelRho0_integrableOn_Ioc' hc0 hB0).integrable_indicator measurableSet_Ioc).integrableOn
  have hpb : ∀ n s, 0 < s → max (h n s) 0 * hankelRho0 c s ≤ bnd s := fun n s hs => by
    have hρ := hankelRho0_nonneg hc0 hs.le
    by_cases hsB : s ≤ B
    · rw [hbnd, indicator_of_mem (show s ∈ Ioc 0 B from ⟨hs, hsB⟩)]
      exact mul_le_of_le_one_left hρ (max_le ((le_abs_self _).trans ((F n).2.2.2.2 s hs.le)) zero_le_one)
    · rw [max_eq_right ((H n).h_tail s (le_trans (hTB n) (not_le.mp hsB).le)), zero_mul]
      exact indicator_nonneg (fun x (hx : x ∈ Ioc (0 : ℝ) B) => hankelRho0_nonneg hc0 hx.1.le) s
  set R : ℝ := ∫ s in Ioi (0 : ℝ), bnd s with hR
  have hposR : ∀ n, (∫ s in Ioi (0 : ℝ), max (h n s) 0 * hankelRho0 c s) ≤ R := fun n =>
    setIntegral_mono_on (integrableOn_pos_part_rho0 hc0 (H n).h_int) hbnd_int measurableSet_Ioi
      fun s hs => hpb n s hs
  have hM : ∀ n, hankelMass c (h n) + hankelMass c (g n) ≤ 2 * R := fun n => by
    rw [hankelMass_eq_pos_part hc0 (H n).h_int, (F n).2.2.2.1, (F n).2.2.1]
    linarith [hposR n]
  have hR0 : 0 ≤ R := setIntegral_nonneg measurableSet_Ioi fun s hs =>
    indicator_nonneg (fun x (hx : x ∈ Ioc (0 : ℝ) B) => hankelRho0_nonneg hc0 hx.1.le) s
  obtain ⟨φ, h', g', hφ, hpair, hhu, hgu⟩ := ce_pair_compactness hc (by linarith : 0 ≤ 2 * R)
    (fun n => (H n).toPairFn) hM
  have hhl : ∀ s : ℝ, 0 < s → Tendsto (fun k => h (φ k) s) atTop (𝓝 (h' s)) := fun s hs =>
    (hhu s s hs le_rfl).tendsto_at ⟨le_rfl, le_rfl⟩
  have hgl : ∀ s : ℝ, 0 < s → Tendsto (fun k => g (φ k) s) atTop (𝓝 (g' s)) := fun s hs =>
    (hgu s s hs le_rfl).tendsto_at ⟨le_rfl, le_rfl⟩
  have hφT : Tendsto (fun k => T (φ k)) atTop (𝓝 Tl) := hT.comp hφ.tendsto_atTop
  have hh'c : ContinuousOn h' (Ioi 0) := hpair.h_cont.mono Ioi_subset_Ici_self
  have hg'c : ContinuousOn g' (Ioi 0) := hpair.g_cont.mono Ioi_subset_Ici_self
  -- signs
  have hg'nn : ∀ s : ℝ, 0 < s → 0 ≤ g' s := fun s hs =>
    ge_of_tendsto' (hgl s hs) fun k => (H (φ k)).g_nonneg s hs.le
  have hh'tail : ∀ Δ : ℝ, Tl < Δ → h' Δ ≤ 0 := fun Δ hΔ => by
    have hev : ∀ᶠ k in atTop, T (φ k) < Δ := hφT.eventually (gt_mem_nhds hΔ)
    exact le_of_tendsto (hhl Δ (lt_of_le_of_lt hT0 hΔ)) (hev.mono fun k hk => (H (φ k)).h_tail Δ hk.le)
  have hh'tail' : ∀ Δ : ℝ, Tl ≤ Δ → h' Δ ≤ 0 := fun Δ hΔ => by
    rcases hΔ.lt_or_eq with hlt | heq
    · exact hh'tail Δ hlt
    · have hcw : ContinuousWithinAt h' (Ioi Tl) Tl :=
        (hpair.h_cont Tl (mem_Ici.mpr hT0)).mono (Ioi_subset_Ici hT0)
      rw [← heq]
      exact le_of_tendsto hcw (eventually_nhdsWithin_of_forall fun x (hx : Tl < x) => hh'tail x hx)
  have hh'S : ∀ s ∈ S, h' s ≤ 0 := fun s hs =>
    le_of_tendsto' (hhl s (hS hs)) fun k => hSn (φ k) s hs
  -- mass of `g'` and `h'(0)`
  have hIg' : (∫ s in Ioi (0 : ℝ), g' s * hankelRho0 c s) = h' 0 := by
    rw [← besselHankelTransform_zero hc0, hpair.h_eq 0 (mem_Ici.mpr le_rfl)]
  have hMg' : hankelMass c g' = ∫ s in Ioi (0 : ℝ), g' s * hankelRho0 c s := by
    unfold hankelMass
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
    rw [abs_of_nonneg (hg'nn s hs)]
  have hgfat := weighted_fatou hc0 (A := 1) (f := fun k => g (φ k)) (F := g')
    (fun k => (H (φ k)).g_cont.mono Ioi_subset_Ici_self) hg'c
    (fun k s hs => (H (φ k)).g_nonneg s hs.le) (fun k => (H (φ k)).g_int) hgl
    (by simpa only [(F _).2.1] using tendsto_const_nhds)
  have hMg'le : hankelMass c g' ≤ 1 := by rw [hMg']; exact hgfat.2
  -- positive parts: dominated convergence
  have hAlim : Tendsto (fun k => ∫ s in Ioi (0 : ℝ), max (h (φ k) s) 0 * hankelRho0 c s) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), max (h' s) 0 * hankelRho0 c s)) := by
    refine tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ))) bnd
      (fun k => aesm_rho0 (f := fun s => max (h (φ k) s) 0)
        (Continuous.comp_continuousOn (g := fun t : ℝ => max t 0) (by fun_prop)
          ((H (φ k)).h_cont.mono Ioi_subset_Ici_self)))
      hbnd_int (fun k => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s (hs : 0 < s) => ?_))
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (hankelRho0_nonneg hc0 hs.le))]
      exact hpb (φ k) s hs
    · exact (((continuous_id.max continuous_const).tendsto _).comp (hhl s hs)).mul_const _
  -- Fatou for the negative parts
  have hNlim : Tendsto (fun k => ∫ s in Ioi (0 : ℝ), max (-h (φ k) s) 0 * hankelRho0 c s) atTop
      (𝓝 ((∫ s in Ioi (0 : ℝ), max (h' s) 0 * hankelRho0 c s) - 1)) := by
    have := hAlim.sub_const 1
    refine this.congr fun k => ?_
    rw [integral_neg_part_rho0 hc0 (H (φ k)).h_int, (F (φ k)).2.2.2.1]
  have hNfat := weighted_fatou hc0 (f := fun k s => max (-h (φ k) s) 0) (F := fun s => max (-h' s) 0)
    (fun k => ContinuousOn.comp (g := fun t : ℝ => max t 0) (continuous_id.max continuous_const).continuousOn
      ((H (φ k)).h_cont.mono Ioi_subset_Ici_self).neg (Set.mapsTo_univ _ _))
    (ContinuousOn.comp (g := fun t : ℝ => max t 0) (continuous_id.max continuous_const).continuousOn
      hh'c.neg (Set.mapsTo_univ _ _))
    (fun k s _ => le_max_right _ _) (fun k => integrableOn_neg_part_rho0 hc0 (H (φ k)).h_int)
    (fun s hs => ((continuous_id.max continuous_const).tendsto _).comp (hhl s hs).neg) hNlim
  have hIh' : (∫ s in Ioi (0 : ℝ), h' s * hankelRho0 c s) ≥ 1 := by
    have := integral_neg_part_rho0 hc0 hpair.h_int
    linarith [hNfat.2]
  have hg'0 : g' 0 = ∫ s in Ioi (0 : ℝ), h' s * hankelRho0 c s := by
    rw [← besselHankelTransform_zero hc0, hpair.g_eq 0 (mem_Ici.mpr le_rfl)]
  have hh'0 : 0 ≤ h' 0 := by
    rw [← hIg']
    exact setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) =>
      mul_nonneg (hg'nn s hs) (hankelRho0_nonneg hc0 hs.le)
  have hh'pos : 0 < h' 0 := by
    refine lt_of_le_of_ne hh'0 fun hzero => ?_
    have hM0 : hankelMass c g' = 0 := by rw [hMg', hIg', ← hzero]
    have hz : ∀ Δ : ℝ, 0 ≤ Δ → h' Δ = 0 := fun Δ hΔ => by
      have := abs_besselHankelTransform_le hc hpair.g_int Δ
      rw [hpair.h_eq Δ (mem_Ici.mpr hΔ), hM0] at this
      exact abs_nonpos_iff.mp this
    have : (∫ s in Ioi (0 : ℝ), h' s * hankelRho0 c s) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ))
        (fun s (hs : 0 < s) => by simp only; rw [hz s hs.le, zero_mul])]
      simp
    linarith
  have hg'nn0 : ∀ Δ : ℝ, 0 ≤ Δ → 0 ≤ g' Δ := fun Δ hΔ => by
    rcases hΔ.lt_or_eq with hlt | heq
    · exact hg'nn Δ hlt
    · rw [← heq, hg'0]; linarith
  exact ⟨φ, h', g', hφ, hpair, hhu, hgu, hh'S, hT0, hh'tail', hg'nn0, hh'pos, by rw [hMg', hIg'], hMg'le,
    by rw [hg'0]; exact hIh', hg'0, hAlim⟩

/-- info: 'FormalResearch.SignUncertainty.ce_minimizing_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ce_minimizing_limit

end FormalResearch.SignUncertainty
