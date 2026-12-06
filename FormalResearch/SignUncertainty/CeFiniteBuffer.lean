module

public import FormalResearch.SignUncertainty.CeFiniteTerminal
public import FormalResearch.SignUncertainty.CeFiniteLimit

/-!
# `prop:ce-finite-attainment`: the buffer repair of `g(0) > h(0)` (Paper I)

Source: `CFT/sign_uncertainty/paper/ce_radius.tex`, proof of `prop:ce-finite-attainment`: "If `g(0) > h(0)`, use the quadratic
Gaussian `h_c` and set `w(Δ) = h_c(b²Δ)` with `b > 1` large enough for its terminal threshold to lie below `T` and all prescribed
sites.  By Hankel scaling, `ŵ ≥ 0` and `w(0) - ŵ(0) = 1 - b^{-2c} > 0`, while `w < 0` at every constrained point.  Adding
`(g(0) - h(0)) w/(1 - b^{-2c})` to `h` restores equal positive origin values, preserves transform positivity and the shell signs,
and makes `h` strictly negative at `T`.  Continuity gives a smaller terminal threshold, a contradiction."

The pair `ceBase c μ` (`ceBaseH`, `ceBaseG`, `CeFiniteNonempty`) replaces the quadratic Gaussian `h_c(b²·)` (`μ = b^{-2}`...
only `ŵ > 0`, `ŵ(0) = μ^{-c} w(0)` with `μ > 1`, and `w < 0` strictly beyond `L/μ` are used, and `ceBaseH_neg` below gives the
strict sign).

* `ceBaseH_neg`: `ceBaseH c μ s < 0` for `s > L/μ`.
* `ce_feasible_threshold_pos`: every threshold of a feasible Cohn-Elkies pair is at least `T_c^{-1} > 0`.
* `ce_buffer_origin_eq`: a Hankel pair `(h, g)` with `g ≥ 0`, `0 < h(0) ≤ g(0)`, `h ≤ 0` on the sites `S ⊆ [δ, ∞)` and on `[T, ∞)`
  with `T = hankelTCESites c S > 0` has `g(0) = h(0)`.

Proved (unconditional).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.SignUncertainty

lemma ceBaseH_neg {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) {s : ℝ} (hs : ceBaseL c / μ < s) :
    ceBaseH c μ s < 0 := by
  rw [ceBaseH_eq]
  have hu := two_rpow_gt_one hc
  set F := Real.exp (-(π * μ * s / 2)) with hF
  have hF0 : 0 < F := Real.exp_pos _
  have hFlt : ((2 : ℝ) ^ c + 1) * F < 1 := by
    have h1 : ceBaseL c < μ * s := by rwa [div_lt_iff₀ hμ, mul_comm] at hs
    have h2 : -(π * μ * s / 2) < -Real.log ((2 : ℝ) ^ c + 1) := by
      have : 2 * Real.log ((2 : ℝ) ^ c + 1) < π * (μ * s) := by
        have := (div_lt_iff₀ Real.pi_pos).mp h1
        linarith
      linarith
    calc ((2 : ℝ) ^ c + 1) * F < ((2 : ℝ) ^ c + 1) * Real.exp (-Real.log ((2 : ℝ) ^ c + 1)) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h2) (by linarith)
      _ = 1 := by rw [Real.exp_neg, Real.exp_log (by linarith)]; field_simp
  have h3 : 0 < (2 : ℝ) ^ c - 1 := by linarith
  have : (((2 : ℝ) ^ c) ^ 2 - 1) * F ^ 2 - ((2 : ℝ) ^ c - 1) * F =
      ((2 : ℝ) ^ c - 1) * F * (((2 : ℝ) ^ c + 1) * F - 1) := by ring
  rw [this]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- Every feasible threshold is at least `T_c^{-1} > 0` (via the negative projection). -/
lemma ce_feasible_threshold_pos {c T : ℝ} (hc : 1 / 2 < c) {h g : ℝ → ℝ} (H : IsHankelCEFeasible c T h g) :
    0 < hankelT (-1) c ∧ hankelT (-1) c ≤ T := by
  obtain ⟨hpos, hlt, -, hleast⟩ := hankelT_thresholds hc
  exact ⟨by linarith, hleast.2 ⟨_, ceFeasible_negProj_feasible hc H (ce_nonzero_neg hc H)⟩⟩

/-- **`prop:ce-finite-attainment`, the buffer step** (see the module docstring): the origin values of the limit pair agree. -/
theorem ce_buffer_origin_eq {c Tl δ : ℝ} (hc : 1 / 2 < c) {S : Set ℝ} (hδ : 0 < δ) (hSδ : ∀ s ∈ S, δ ≤ s)
    (hTl : 0 < Tl) (hinf : Tl = hankelTCESites c S) {h g : ℝ → ℝ} (Hp : IsHankelPairFn c h g)
    (hg : ∀ Δ : ℝ, 0 ≤ Δ → 0 ≤ g Δ) (hS : ∀ s ∈ S, h s ≤ 0) (htail : ∀ Δ : ℝ, Tl ≤ Δ → h Δ ≤ 0)
    (h0 : 0 < h 0) (hle : h 0 ≤ g 0) : g 0 = h 0 := by
  by_contra hne
  have hlt : h 0 < g 0 := lt_of_le_of_ne hle (Ne.symm hne)
  have hc0 : 0 < c := by linarith
  set u : ℝ := (2 : ℝ) ^ c with hu_def
  have hu : 1 < u := two_rpow_gt_one hc0
  have hq : 0 < u ^ 2 - u := by nlinarith only [hu]
  set L : ℝ := ceBaseL c with hL_def
  have hL : 0 ≤ L := ceBaseL_nonneg hc0
  set m : ℝ := min δ Tl with hm_def
  have hm : 0 < m := lt_min hδ hTl
  set μ : ℝ := 2 + L / m with hμ_def
  have hLm : 0 ≤ L / m := by positivity
  have hμ1 : 1 < μ := by linarith
  have hμ0 : 0 < μ := by linarith
  have hLμ : L / μ < m := by
    rw [div_lt_iff₀ hμ0]
    have : m * μ = 2 * m + L := by rw [hμ_def]; field_simp
    linarith
  have hLμδ : L / μ < δ := lt_of_lt_of_le hLμ (min_le_left _ _)
  have hLμT : L / μ < Tl := lt_of_lt_of_le hLμ (min_le_right _ _)
  have hp0 : 0 < μ ^ (-c) := Real.rpow_pos_of_pos hμ0 _
  have hp1 : μ ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hμ1 (by linarith)
  have hden : 0 < (u ^ 2 - u) * (1 - μ ^ (-c)) := mul_pos hq (by linarith)
  set κ : ℝ := (g 0 - h 0) / ((u ^ 2 - u) * (1 - μ ^ (-c))) with hκ_def
  have hκ : 0 < κ := div_pos (by linarith) hden
  have hk : κ * ((u ^ 2 - u) * (1 - μ ^ (-c))) = g 0 - h 0 := div_mul_cancel₀ _ hden.ne'
  have hpair := Hp.add hc ((isHankelPairFn_base hc hμ0).smul κ)
  have hg2 : ∀ Δ : ℝ, 0 ≤ Δ → 0 ≤ g Δ + κ * ceBaseG c μ Δ := fun Δ hΔ =>
    add_nonneg (hg Δ hΔ) (mul_nonneg hκ.le (ceBaseG_pos hc0 hμ0 hΔ).le)
  have hh2S : ∀ s ∈ S, h s + κ * ceBaseH c μ s ≤ 0 := fun s hs => by
    have h1 := ceBaseH_nonpos hc0 hμ0 (s := s) (le_trans hLμδ.le (hSδ s hs))
    nlinarith only [hS s hs, h1, hκ]
  have hh2T : h Tl + κ * ceBaseH c μ Tl < 0 := by
    have h1 := ceBaseH_neg hc0 hμ0 hLμT
    nlinarith only [htail Tl le_rfl, h1, hκ]
  obtain ⟨T', hT'0, hT'T, hneg⟩ := exists_lt_of_neg_continuousOn (F := fun s => h s + κ * ceBaseH c μ s) hTl
    hpair.h_cont hh2T
  have Hfeas : IsHankelCEFeasible c T' (fun s => h s + κ * ceBaseH c μ s) (fun s => g s + κ * ceBaseG c μ s) :=
    ⟨hpair.h_cont, hpair.g_cont, hpair.h_int, hpair.g_int, hpair.g_eq, hpair.h_eq, by
      simp only [ceBaseH_zero, ceBaseG_zero hμ0]
      linear_combination hk, by
      simp only [ceBaseG_zero hμ0]
      have : 0 < g 0 := by linarith
      have h3 : 0 < μ ^ (-c) * (u ^ 2 - u) := mul_pos hp0 hq
      nlinarith only [this, h3, hκ], hg2, fun Δ hΔ => by
      by_cases hΔT : Δ ≤ Tl
      · exact (hneg Δ hΔ hΔT).le
      · have hΔ' : Tl ≤ Δ := (not_le.mp hΔT).le
        have h1 := ceBaseH_nonpos hc0 hμ0 (s := Δ) (le_trans hLμT.le hΔ')
        nlinarith only [htail Δ hΔ', h1, hκ], hT'0.le⟩
  have hbdd : BddBelow {T : ℝ | ∃ h g : ℝ → ℝ, IsHankelCEFeasible c T h g ∧ ∀ s ∈ S, h s ≤ 0} :=
    ⟨0, fun T'' ⟨_, _, H', _⟩ => H'.T_nonneg⟩
  have : Tl ≤ T' := by
    rw [hinf]
    exact csInf_le hbdd ⟨_, _, Hfeas, hh2S⟩
  linarith

/-- info: 'FormalResearch.SignUncertainty.ce_buffer_origin_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ce_buffer_origin_eq

end FormalResearch.SignUncertainty
