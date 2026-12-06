module

public import FormalResearch.SignUncertainty.CeFiniteAttainment
public import FormalResearch.SignUncertainty.CeRadiusEq

/-!
# `prop:ce-finite-attainment`: the integer-dimension clause (Paper I)

Source: `CFT/sign_uncertainty/paper/ce_radius.tex`, `prop:ce-finite-attainment`: "For integer `d = 2c ≥ 2` this is attainment and
compactness for radial continuous-integrable Cohn--Elkies pairs, with terminal radius `√(2T)`; without shells it attains
`r_CE(d)`."  The Euclidean pair is the radial lift `x ↦ G(‖x‖²/2)` of a Hankel pair (`ceAdmissible_of_hankelPair`), `Δ = ‖x‖²/2`.

* `ce_euclid_attainment`: for `d = n + 1 ≥ 2` and `S ⊆ (0, ∞)` (sites in the `Δ`-coordinate, i.e. the spheres `‖x‖² = 2 s`) with a
  nonempty weak class, there is a profile `G` with `G ≤ 0` on `S` whose radial lift is a normalised continuous-`L¹`
  Cohn--Elkies function of radius `√(2 T*)`, `T* = hankelTCESites (d/2) S`.
* `ce_radius_attained`: for every integer `d ≥ 2` the infimum `r_CE(d) = optimalL1CERadius d` of `IsContinuousL1CEAdmissible` radii is
  attained, and `r_CE(d) = √(2 T_{d/2}^CE)`.

Proved (unconditional).  Not covered: the compactness clause stated for Euclidean `L¹(ℝ^d)` norms (the weighted `L¹` and uniform
convergence of the Hankel profiles is `ce_minimizing_sequence_compact`; the identity between `M[f]` and `‖f(‖·‖²/2)‖_{L¹(ℝ^d)}` is
not in the tree), and the Schwartz class (the packing consequences go through `lem:ce-schwartz`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.CohnElkies

/-- The radial lift of a feasible Hankel pair at `d = n + 1` is a continuous-`L¹` Cohn-Elkies function of radius `√(2T)`. -/
lemma ceAdmissible_of_feasible (n : ℕ) (hn : 1 ≤ n) {T : ℝ} {G Ĝ : ℝ → ℝ}
    (H : IsHankelCEFeasible (((n : ℝ) + 1) / 2) T G Ĝ) (hT : 0 < T) :
    IsContinuousL1CEAdmissible (n + 1) (√(2 * T)) (fun x : Euc (n + 1) => G (‖x‖ ^ 2 / 2)) := by
  refine ceAdmissible_of_hankelPair n hn hT H.h_cont H.h_int (fun Δ hΔ => ?_) ?_ (by rw [H.origin]; exact H.pos)
    (by rw [H.g_eq 0 (mem_Ici.mpr le_rfl), H.origin]) H.h_tail
  · rw [H.g_eq Δ (mem_Ici.mpr hΔ)]; exact H.g_nonneg Δ hΔ
  · refine H.g_int.congr_fun (fun s (hs : 0 < s) => ?_) measurableSet_Ioi
    simp only
    rw [H.g_eq s (mem_Ici.mpr hs.le)]

/-- **`prop:ce-finite-attainment`, integer dimension with shells** (see the module docstring). -/
theorem ce_euclid_attainment (n : ℕ) (hn : 1 ≤ n) {S : Set ℝ} (hS : S ⊆ Ioi 0)
    (hne : ∃ (T : ℝ) (h g : ℝ → ℝ), IsHankelCEFeasible (((n : ℝ) + 1) / 2) T h g ∧ ∀ s ∈ S, h s ≤ 0) :
    0 < hankelTCESites (((n : ℝ) + 1) / 2) S ∧
      ∃ G : ℝ → ℝ, (∀ s ∈ S, G s ≤ 0) ∧
        IsContinuousL1CEAdmissible (n + 1) (√(2 * hankelTCESites (((n : ℝ) + 1) / 2) S))
          (fun x : Euc (n + 1) => G (‖x‖ ^ 2 / 2)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (1 / 2 : ℝ) < ((n : ℝ) + 1) / 2 := by linarith
  obtain ⟨hpos, G, Ĝ, H, hS'⟩ := ce_finite_attainment hc hS hne
  exact ⟨hpos, G, hS', ceAdmissible_of_feasible n hn H hpos⟩

/-- info: 'FormalResearch.SignUncertainty.ce_euclid_attainment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ce_euclid_attainment

/-- **`prop:ce-finite-attainment`, without shells: `r_CE(d)` is attained** (every integer `d ≥ 2`): there is a normalised
continuous-`L¹` Cohn-Elkies function with terminal radius exactly `r_CE(d) = optimalL1CERadius d`, and
`r_CE(d) = √(2 T_{d/2}^CE)`. -/
theorem ce_radius_attained (d : ℕ) (hd : 2 ≤ d) :
    optimalL1CERadius d = √(2 * hankelTCE ((d : ℝ) / 2)) ∧
      ∃ h : Euc d → ℝ, IsContinuousL1CEAdmissible d (optimalL1CERadius d) h := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : (((n + 1 : ℕ) : ℝ) / 2) = ((n : ℝ) + 1) / 2 := by push_cast; ring
  have hc : (1 / 2 : ℝ) < ((n : ℝ) + 1) / 2 := by linarith
  have hrad := ce_radius (n + 1) hd
  rw [hcast] at hrad ⊢
  have hr0 : 0 ≤ optimalL1CERadius (n + 1) := by
    unfold optimalL1CERadius
    exact Real.sInf_nonneg fun r ⟨h, hadm⟩ => hadm.r_pos.le
  have hsq : optimalL1CERadius (n + 1) = √(2 * hankelTCE (((n : ℝ) + 1) / 2)) := by
    have : optimalL1CERadius (n + 1) ^ 2 = 2 * hankelTCE (((n : ℝ) + 1) / 2) := by linarith
    rw [← this]
    exact (Real.sqrt_sq hr0).symm
  obtain ⟨hpos, G, Ĝ, H⟩ := hankelTCE_attained hc
  refine ⟨hsq, fun x : Euc (n + 1) => G (‖x‖ ^ 2 / 2), ?_⟩
  rw [hsq]
  exact ceAdmissible_of_feasible n hn H hpos

/-- info: 'FormalResearch.SignUncertainty.ce_radius_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ce_radius_attained

end FormalResearch.SignUncertainty
