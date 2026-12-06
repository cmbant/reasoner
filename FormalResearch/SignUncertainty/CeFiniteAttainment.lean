module

public import FormalResearch.SignUncertainty.CeFiniteBuffer

/-!
# `prop:ce-finite-attainment`: attainment of `T_c^CE` and compactness of minimising sequences (Paper I)

Source: `CFT/sign_uncertainty/paper/ce_radius.tex`, `prop:ce-finite-attainment`: "If the weak class is nonempty for some `T`, its
infimal threshold is positive and attained.  In particular `T_c^CE` is finite, positive and attained for every real `c > 1/2`.
Every minimizing sequence normalized by `h(0) = g(0) = 1` has a subsequence converging in weighted `L¹` and uniformly for both
members."  The class: `h, g` continuous mutual Hankel transforms of finite mass, `h(0) = g(0) > 0`, `g ≥ 0` on `[0, ∞)` and
`h ≤ 0` on `S ∪ [T, ∞)` (`IsHankelCEFeasible c T h g` with `h ≤ 0` on `S`); `hankelTCESites c S` is its infimal threshold and
`hankelTCE c = hankelTCESites c ∅`.

* `ce_minimizing_sequence_compact`: a minimising sequence (`T n → hankelTCESites c S`, `h n(0) = 1`) has a subsequence converging
  in weighted `L¹` (`hankelMass c (h n - h') → 0`) and uniformly on `[0, ∞)` to a feasible pair at the infimal threshold with
  `h'(0) = g'(0) = 1`.  Proof of the paper: Fatou / dominated convergence (`ce_minimizing_limit`), the buffer repair
  (`ce_buffer_origin_eq`), Scheffé (`weighted_scheffe`) for `g` and for the positive and negative parts of `h`, and the transform
  relation for the uniform convergence.
* `ce_finite_attainment`: for `S ⊆ (0, ∞)` with a nonempty weak class, `0 < hankelTCESites c S` and the infimum is attained by a
  feasible pair with `h ≤ 0` on `S`.
* `hankelTCE_attained`: `T_c^CE` is finite (`hankelTCE_finite_pos`), positive and attained for every real `c > 1/2`.

Proved (unconditional).  Not covered: the integer-dimension (radial, Schwartz, terminal radius `√(2T)`) clause.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.SignUncertainty

lemma integrableOn_abs_sub_rho0 {c : ℝ} (hc : 0 < c) {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun s => f s * hankelRho0 c s) (Ioi 0))
    (hg : IntegrableOn (fun s => g s * hankelRho0 c s) (Ioi 0)) :
    IntegrableOn (fun s => |f s - g s| * hankelRho0 c s) (Ioi 0) :=
  abs_mul_rho0_integrableOn hc (f := fun s => f s - g s) (integrableOn_rho0_sub hf hg)

/-- Differences of two Hankel pairs: `|h₁ - h₂| ≤ M[g₁ - g₂]` and `|g₁ - g₂| ≤ M[h₁ - h₂]` on `[0, ∞)`. -/
lemma pair_diff_le {c : ℝ} (hc : 1 / 2 < c) {h₁ g₁ h₂ g₂ : ℝ → ℝ} (H₁ : IsHankelPairFn c h₁ g₁)
    (H₂ : IsHankelPairFn c h₂ g₂) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    |h₁ Δ - h₂ Δ| ≤ hankelMass c (fun s => g₁ s - g₂ s) ∧
      |g₁ Δ - g₂ Δ| ≤ hankelMass c (fun s => h₁ s - h₂ s) := by
  have hΔ' : Δ ∈ Ici (0 : ℝ) := mem_Ici.mpr hΔ
  constructor
  · have := abs_besselHankelTransform_le hc (integrableOn_rho0_sub H₁.g_int H₂.g_int) Δ
    rwa [besselHankelTransform_sub hc H₁.g_int H₂.g_int, H₁.h_eq Δ hΔ', H₂.h_eq Δ hΔ'] at this
  · have := abs_besselHankelTransform_le hc (integrableOn_rho0_sub H₁.h_int H₂.h_int) Δ
    rwa [besselHankelTransform_sub hc H₁.h_int H₂.h_int, H₁.g_eq Δ hΔ', H₂.g_eq Δ hΔ'] at this

/-- A positive multiple of a feasible pair is feasible (same threshold, same sign of `h`). -/
lemma IsHankelCEFeasible.smul {c T : ℝ} {h g : ℝ → ℝ} (H : IsHankelCEFeasible c T h g) {k : ℝ}
    (hk : 0 < k) : IsHankelCEFeasible c T (fun s => k * h s) (fun s => k * g s) := by
  have hp := H.toPairFn.smul k
  exact ⟨hp.h_cont, hp.g_cont, hp.h_int, hp.g_int, hp.g_eq, hp.h_eq, by simp only [H.origin],
    mul_pos hk H.pos, fun Δ hΔ => mul_nonneg hk.le (H.g_nonneg Δ hΔ),
    fun Δ hΔ => mul_nonpos_of_nonneg_of_nonpos hk.le (H.h_tail Δ hΔ), H.T_nonneg⟩

/-- **`prop:ce-finite-attainment`, compactness of minimising sequences** (see the module docstring).  Real `c > 1/2`, a set
`S ⊆ (0, ∞)` of sites; the `(h n, g n)` are feasible at thresholds `T n` converging to the infimal threshold `hankelTCESites c S`,
with `h n ≤ 0` on `S` and `h n(0) = 1`.  Proved (unconditional). -/
theorem ce_minimizing_sequence_compact {c : ℝ} (hc : 1 / 2 < c) {S : Set ℝ} (hS : S ⊆ Ioi 0) {T : ℕ → ℝ}
    {h g : ℕ → ℝ → ℝ} (H : ∀ n, IsHankelCEFeasible c (T n) (h n) (g n)) (hSn : ∀ n, ∀ s ∈ S, h n s ≤ 0)
    (h0 : ∀ n, h n 0 = 1) (hT : Tendsto T atTop (𝓝 (hankelTCESites c S))) :
    ∃ (φ : ℕ → ℕ) (h' g' : ℝ → ℝ), StrictMono φ ∧ IsHankelCEFeasible c (hankelTCESites c S) h' g' ∧
      (∀ s ∈ S, h' s ≤ 0) ∧ h' 0 = 1 ∧ g' 0 = 1 ∧
      Tendsto (fun k => hankelMass c (fun s => h (φ k) s - h' s)) atTop (𝓝 0) ∧
      Tendsto (fun k => hankelMass c (fun s => g (φ k) s - g' s)) atTop (𝓝 0) ∧
      TendstoUniformlyOn (fun k => h (φ k)) h' atTop (Ici 0) ∧
      TendstoUniformlyOn (fun k => g (φ k)) g' atTop (Ici 0) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨φ, h', g', hφ, hpair, hhu, hgu, hh'S, hT0, hh'tail, hg'nn, hh'pos, hh'0, hMg', hg'1, hg'0, hAlim⟩ :=
    ce_minimizing_limit hc hS H h0 hSn hT
  set Tl : ℝ := hankelTCESites c S with hTl_def
  have hTlpos : 0 < Tl := lt_of_lt_of_le (ce_feasible_threshold_pos hc (H 0)).1
    (ge_of_tendsto' hT fun n => (ce_feasible_threshold_pos hc (H n)).2)
  obtain ⟨δ, hδ, hSδ⟩ := exists_pos_le_of_ceFeasible (H 0) (hSn 0)
  have hgh : g' 0 = h' 0 := ce_buffer_origin_eq hc hδ (fun s hs => hSδ s hs (hS hs).le) hTlpos hTl_def hpair hg'nn
    hh'S hh'tail hh'pos (by linarith)
  have h1 : h' 0 = 1 := by linarith
  have g1 : g' 0 = 1 := by linarith
  have Hfeas : IsHankelCEFeasible c Tl h' g' :=
    ⟨hpair.h_cont, hpair.g_cont, hpair.h_int, hpair.g_int, hpair.g_eq, hpair.h_eq, hgh.symm, by linarith, hg'nn,
      hh'tail, hT0⟩
  have hIh' : (∫ s in Ioi (0 : ℝ), h' s * hankelRho0 c s) = 1 := by rw [← hg'0, g1]
  have hIg' : (∫ s in Ioi (0 : ℝ), g' s * hankelRho0 c s) = 1 := by
    rw [← besselHankelTransform_zero hc0, hpair.h_eq 0 (mem_Ici.mpr le_rfl), h1]
  have hh'c : ContinuousOn h' (Ioi 0) := hpair.h_cont.mono Ioi_subset_Ici_self
  have hg'c : ContinuousOn g' (Ioi 0) := hpair.g_cont.mono Ioi_subset_Ici_self
  have hhl : ∀ s : ℝ, 0 < s → Tendsto (fun k => h (φ k) s) atTop (𝓝 (h' s)) := fun s hs =>
    (hhu s s hs le_rfl).tendsto_at ⟨le_rfl, le_rfl⟩
  have hgl : ∀ s : ℝ, 0 < s → Tendsto (fun k => g (φ k) s) atTop (𝓝 (g' s)) := fun s hs =>
    (hgu s s hs le_rfl).tendsto_at ⟨le_rfl, le_rfl⟩
  have F := fun k => ce_normalized_facts hc (H (φ k)) (h0 (φ k))
  -- Scheffé for `g`
  have hgS : Tendsto (fun k => hankelMass c (fun s => g (φ k) s - g' s)) atTop (𝓝 0) := by
    have := weighted_scheffe hc0 (f := fun k => g (φ k)) (F := g')
      (fun k => (H (φ k)).g_cont.mono Ioi_subset_Ici_self) hg'c
      (fun k s hs => (H (φ k)).g_nonneg s hs.le) (fun s hs => hg'nn s hs.le) (fun k => (H (φ k)).g_int)
      hpair.g_int hgl (by simpa only [(F _).2.1, hIg'] using tendsto_const_nhds)
    exact this
  -- Scheffé for the positive and negative parts of `h`
  have hHint : ∀ k, IntegrableOn (fun s => h (φ k) s * hankelRho0 c s) (Ioi 0) := fun k => (H (φ k)).h_int
  have hposS := weighted_scheffe hc0 (f := fun k s => max (h (φ k) s) 0) (F := fun s => max (h' s) 0)
    (fun k => ContinuousOn.comp (g := fun t : ℝ => max t 0) (continuous_id.max continuous_const).continuousOn
      ((H (φ k)).h_cont.mono Ioi_subset_Ici_self) (Set.mapsTo_univ _ _))
    (ContinuousOn.comp (g := fun t : ℝ => max t 0) (continuous_id.max continuous_const).continuousOn
      hh'c (Set.mapsTo_univ _ _))
    (fun k s _ => le_max_right _ _) (fun s _ => le_max_right _ _)
    (fun k => integrableOn_pos_part_rho0 hc0 (hHint k)) (integrableOn_pos_part_rho0 hc0 hpair.h_int)
    (fun s hs => ((continuous_id.max continuous_const).tendsto _).comp (hhl s hs)) hAlim
  have hnegS := weighted_scheffe hc0 (f := fun k s => max (-h (φ k) s) 0) (F := fun s => max (-h' s) 0)
    (fun k => ContinuousOn.comp (g := fun t : ℝ => max t 0) (continuous_id.max continuous_const).continuousOn
      ((H (φ k)).h_cont.mono Ioi_subset_Ici_self).neg (Set.mapsTo_univ _ _))
    (ContinuousOn.comp (g := fun t : ℝ => max t 0) (continuous_id.max continuous_const).continuousOn
      hh'c.neg (Set.mapsTo_univ _ _))
    (fun k s _ => le_max_right _ _) (fun s _ => le_max_right _ _)
    (fun k => integrableOn_neg_part_rho0 hc0 (hHint k)) (integrableOn_neg_part_rho0 hc0 hpair.h_int)
    (fun s hs => ((continuous_id.max continuous_const).tendsto _).comp (hhl s hs).neg)
    (by
      have := hAlim.sub_const 1
      rw [integral_neg_part_rho0 hc0 hpair.h_int, hIh']
      refine this.congr fun k => ?_
      rw [integral_neg_part_rho0 hc0 (hHint k), (F k).2.2.2.1])
  have hhS : Tendsto (fun k => hankelMass c (fun s => h (φ k) s - h' s)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => hankelMass_nonneg hc0 _) (fun k => ?_) (by simpa using hposS.add hnegS)
    unfold hankelMass
    rw [← integral_add
      (integrableOn_abs_sub_rho0 hc0 (integrableOn_pos_part_rho0 hc0 (hHint k))
        (integrableOn_pos_part_rho0 hc0 hpair.h_int))
      (integrableOn_abs_sub_rho0 hc0 (integrableOn_neg_part_rho0 hc0 (hHint k))
        (integrableOn_neg_part_rho0 hc0 hpair.h_int))]
    refine setIntegral_mono_on (integrableOn_abs_sub_rho0 hc0 (hHint k) hpair.h_int)
      ((integrableOn_abs_sub_rho0 hc0 (integrableOn_pos_part_rho0 hc0 (hHint k))
        (integrableOn_pos_part_rho0 hc0 hpair.h_int)).add
      (integrableOn_abs_sub_rho0 hc0 (integrableOn_neg_part_rho0 hc0 (hHint k))
        (integrableOn_neg_part_rho0 hc0 hpair.h_int))) measurableSet_Ioi fun s (hs : 0 < s) => ?_
    have h0' := hankelRho0_nonneg hc0 hs.le
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ h0'
    have e1 : h (φ k) s = max (h (φ k) s) 0 - max (-h (φ k) s) 0 := by
      rcases le_total (h (φ k) s) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have e2 : h' s = max (h' s) 0 - max (-h' s) 0 := by
      rcases le_total (h' s) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have := abs_add_le (max (h (φ k) s) 0 - max (h' s) 0) (-(max (-h (φ k) s) 0 - max (-h' s) 0))
    rw [abs_neg] at this
    have e : h (φ k) s - h' s = (max (h (φ k) s) 0 - max (h' s) 0) + -(max (-h (φ k) s) 0 - max (-h' s) 0) := by
      linarith [e1, e2]
    beta_reduce
    rw [e]
    exact this
  have hpair_k : ∀ k, IsHankelPairFn c (h (φ k)) (g (φ k)) := fun k => (H (φ k)).toPairFn
  refine ⟨φ, h', g', hφ, Hfeas, hh'S, h1, g1, hhS, hgS, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [(tendsto_order.mp hgS).2 η hη] with k hk Δ hΔ
    have := (pair_diff_le hc (hpair_k k) hpair hΔ).1
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt this hk
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [(tendsto_order.mp hhS).2 η hη] with k hk Δ hΔ
    have := (pair_diff_le hc (hpair_k k) hpair hΔ).2
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt this hk

/-- info: 'FormalResearch.SignUncertainty.ce_minimizing_sequence_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ce_minimizing_sequence_compact

/-- **`prop:ce-finite-attainment`, attainment of the infimal threshold** (real `c > 1/2`, `S ⊆ (0, ∞)` arbitrary): if the weak
class with `h ≤ 0` on `S` is nonempty for some `T`, its infimal threshold `hankelTCESites c S` is positive and attained by a
feasible pair with `h ≤ 0` on `S`.  Proved (unconditional): a minimising sequence normalised by `h(0) = 1` and
`ce_minimizing_sequence_compact`. -/
theorem ce_finite_attainment {c : ℝ} (hc : 1 / 2 < c) {S : Set ℝ} (hS : S ⊆ Ioi 0)
    (hne : ∃ (T : ℝ) (h g : ℝ → ℝ), IsHankelCEFeasible c T h g ∧ ∀ s ∈ S, h s ≤ 0) :
    0 < hankelTCESites c S ∧
      ∃ h g : ℝ → ℝ, IsHankelCEFeasible c (hankelTCESites c S) h g ∧ ∀ s ∈ S, h s ≤ 0 := by
  set 𝒯 : Set ℝ := {T : ℝ | ∃ h g : ℝ → ℝ, IsHankelCEFeasible c T h g ∧ ∀ s ∈ S, h s ≤ 0} with h𝒯
  have hne' : 𝒯.Nonempty := by
    obtain ⟨T, h, g, H, hS'⟩ := hne
    exact ⟨T, h, g, H, hS'⟩
  have hbdd : BddBelow 𝒯 := ⟨0, fun T ⟨_, _, H', _⟩ => H'.T_nonneg⟩
  have hinf : hankelTCESites c S = sInf 𝒯 := rfl
  have hle : ∀ n : ℕ, ∃ T ∈ 𝒯, T < sInf 𝒯 + 1 / ((n : ℝ) + 1) := fun n =>
    exists_lt_of_csInf_lt hne' (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                                   linarith)
  choose T hT𝒯 hTlt using hle
  have hT𝒯' : ∀ n, ∃ h g : ℝ → ℝ, IsHankelCEFeasible c (T n) h g ∧ ∀ s ∈ S, h s ≤ 0 := hT𝒯
  choose h g H hSn using hT𝒯'
  have hpos : ∀ n, 0 < h n 0 := fun n => by rw [(H n).origin]; exact (H n).pos
  have hTconv : Tendsto T atTop (𝓝 (hankelTCESites c S)) := by
    rw [hinf]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (sInf 𝒯))
      (fun n => csInf_le hbdd (hT𝒯 n)) (fun n => (hTlt n).le)
  obtain ⟨φ, h', g', -, Hfeas, hS', -⟩ := ce_minimizing_sequence_compact hc hS
    (h := fun n s => (1 / h n 0) * h n s) (g := fun n s => (1 / h n 0) * g n s)
    (fun n => (H n).smul (one_div_pos.mpr (hpos n)))
    (fun n s hs => mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr (hpos n)).le (hSn n s hs))
    (fun n => by rw [one_div, inv_mul_cancel₀ (hpos n).ne']) hTconv
  refine ⟨?_, h', g', Hfeas, hS'⟩
  exact lt_of_lt_of_le (ce_feasible_threshold_pos hc (H 0)).1
    (le_csInf hne' fun T ⟨h, g, H', _⟩ => (ce_feasible_threshold_pos hc H').2)

/-- info: 'FormalResearch.SignUncertainty.ce_finite_attainment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ce_finite_attainment

/-- **`prop:ce-finite-attainment`, `T_c^CE` is finite, positive and attained** for every real `c > 1/2` (`S = ∅`).  Proved
(unconditional); finiteness is `hankelTCE_finite_pos`. -/
theorem hankelTCE_attained {c : ℝ} (hc : 1 / 2 < c) :
    0 < hankelTCE c ∧ ∃ h g : ℝ → ℝ, IsHankelCEFeasible c (hankelTCE c) h g := by
  have hset : {T : ℝ | ∃ h g : ℝ → ℝ, IsHankelCEFeasible c T h g ∧ ∀ s ∈ (∅ : Set ℝ), h s ≤ 0} =
      {T : ℝ | ∃ h g, IsHankelCEFeasible c T h g} := by
    ext T; simp
  have hE : hankelTCESites c ∅ = hankelTCE c := by
    unfold hankelTCESites hankelTCE; rw [hset]
  obtain ⟨T₀, h₀, g₀, H₀⟩ := (hankelTCE_finite_pos hc).1
  obtain ⟨hpos, h, g, H, -⟩ := ce_finite_attainment hc (S := ∅) (empty_subset _)
    ⟨T₀, h₀, g₀, H₀, fun s hs => absurd hs (notMem_empty s)⟩
  rw [hE] at hpos H
  exact ⟨hpos, h, g, H⟩

/-- info: 'FormalResearch.SignUncertainty.hankelTCE_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hankelTCE_attained

end FormalResearch.SignUncertainty
