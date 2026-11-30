module

public import FormalResearch.ModularBootstrap.Mixtures.SourceHBMain
public import FormalResearch.ModularBootstrap.TwoLevel.A2StarCurve

/-!
# The two-level lower bound `wone:genlower`(2) for a `CommonSource`, at a fixed first level

Source: `CFT/modular_bootstrap/paper/lower_o1_two_edge.tex`, Theorem `W1'` part (2) (`wone:genlower`(2)), the Clark pair
`(P, Q) = (cos α, -sin α)`, `m₀ = 2`, of Theorem `FT-L.FW` (`wone:ftlfw`), for an arbitrary signed common source `C`
(`C.src`), with zero vacuum slack.

* `clarkPQN_zero_iff`: the real zeros of `N = cos α Ai - sin α Ai'` are the zeros of `Ai' - cot α Ai` (`sin α ≠ 0`).
* `shellClark_S_eq`, `shellClark_tm_eq`: for `D = ShellHBData.clark hα` the prescribed top set is
  `D.S = {z₁(α), z₂(α)}` and `D.tm = z₂(α)` (`z_n(α) = clarkNode α n`): the two largest real zeros of `N`.
* `theorem_W1prime_two_fixed_src`: for every `CommonSource C`, `A₁ < A_opt` and `R_off ≥ 0` there are `c₂, D₂` such that
  for `c' ≥ c₂`, every `t₁` with `|t₁ - (ξ̄ c' + A₁ c'^{1/3})| ≤ R_off`, `g(t₁) ≥ 0`, and every weakly feasible `g` of
  `C.src` at `(c'/12, T₂)`: `T₂ ≥ ξ̄ c' + A_2^*(A₁) c'^{1/3} - D₂`.  This is the fixed-`A₁` form of `wone:genlower`(2);
  the constants depend on `A₁` (the uniform form over a compact set of `A₁` is not proved here; see `HB1_DESIGN.md`).  Proof: `ftlfw_hb_commonSource C (ShellHBData.clark hα)` (`wone:ftlfw` pointwise, zero slack) with the
  identification above.

The statement is zero slack (`C_vac = 0`, weak feasibility); the vacuum-slack form `wone:slack` is not covered.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.FoldTip

/-- On the reals, `airyPQN (C cos α) (C (-sin α))` is `cos α Ai(x) - sin α Ai'(x)`. -/
lemma clarkPQN_ofReal (α x : ℝ) :
    airyPQN (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α)) (x : ℂ) =
      ((Real.cos α * airyAi x - Real.sin α * airyAi' x : ℝ) : ℂ) := by
  unfold airyPQN
  rw [airyPQc_C, airyPQc_C, airyAiC_ofReal, deriv_airyAiC_ofReal]
  push_cast
  ring

/-- For `sin α ≠ 0`, the real zeros of `N = cos α Ai - sin α Ai'` are the zeros of `Ai' - cot α Ai`. -/
lemma clarkPQN_zero_iff {α : ℝ} (hα : Real.sin α ≠ 0) (x : ℝ) :
    airyPQN (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α)) (x : ℂ) = 0 ↔
      airyAi' x = (Real.cos α / Real.sin α) * airyAi x := by
  rw [clarkPQN_ofReal, ← combo_airy_eq_zero_iff hα x]
  unfold FormalResearch.Special.SturmAiry.combo
  constructor
  · intro h
    have h' : Real.cos α * airyAi x - Real.sin α * airyAi' x = 0 := by exact_mod_cast h
    exact h'
  · intro h
    rw [h]
    simp

/-- `at47_m` of the Clark pair is `2`. -/
lemma clarkPQ_card_eq (α : ℝ) (hα : Real.sin α ≠ 0) : (ShellHBData.clark hα).S.card = 2 := by
  have hsp := hbTopZeros_spec
    (airyPQHB_C (Real.cos α) (-Real.sin α) (Or.inr (neg_ne_zero.mpr hα)))
    (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr hα))
  change (hbTopZeros
    (airyPQHB_C (Real.cos α) (-Real.sin α) (Or.inr (neg_ne_zero.mpr hα)))
    (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr hα))).card = 2
  rw [hsp.1]
  unfold at47_m
  simp [Polynomial.natDegree_C]

/-- The real zeros of `N` for the Clark pair are the nodes `z_n(α) = clarkNode α n`, `n ≥ 1`. -/
lemma clarkPQN_zero_node {α : ℝ} (hα : Real.sin α ≠ 0) {x : ℝ}
    (hx : airyPQN (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α)) (x : ℂ) = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ x = clarkNode α n := by
  rw [clarkPQN_zero_iff hα] at hx
  obtain ⟨n, hn, hxn⟩ := airyClark_zero_classification hx
  exact ⟨n, hn, hxn⟩

/-- A real zero of `N` for the Clark pair above the node `z₂` is `z₁`. -/
lemma clarkPQN_zero_gt_two {α : ℝ} (hα : Real.sin α ≠ 0) {x : ℝ}
    (hx : airyPQN (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α)) (x : ℂ) = 0)
    (hgt : clarkNode α 2 < x) : x = clarkNode α 1 := by
  obtain ⟨n, hn, rfl⟩ := clarkPQN_zero_node hα hx
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
  · rfl
  · exact absurd hgt (lt_irrefl _)
  · exfalso
    have h1 : clarkNode α n < airyZero (n - 1) :=
      airyClarkNode_lt_airyZero (n := n) (by omega) (Real.cos α / Real.sin α)
    have h2 : airyZero (n - 1) ≤ airyZero 2 := airyZero_le_of_le (by norm_num) (by omega)
    have h3' : airyZero 2 < clarkNode α 2 :=
      airyZero_lt_airyClarkNode (n := 2) (by norm_num) (Real.cos α / Real.sin α)
    linarith

/-- The two largest real zeros of `N`: `z₁(α) > z₂(α)`, and the top set of `ShellHBData.clark hα` is `{z₁, z₂}`. -/
lemma clarkNode_one_gt_two (α : ℝ) : clarkNode α 2 < clarkNode α 1 := by
  have h := airyClarkNode_succ_lt (n := 1) le_rfl (Real.cos α / Real.sin α)
  have h1 : airyZero 1 < clarkNode α 1 :=
    airyZero_lt_airyClarkNode (n := 1) le_rfl (Real.cos α / Real.sin α)
  have h2 : clarkNode α 2 < airyZero 1 := h.1
  linarith

/-- **The Clark-pair top set**: `(ShellHBData.clark hα).S = {z₁(α), z₂(α)}`. -/
theorem shellClark_S_eq {α : ℝ} (hα : Real.sin α ≠ 0) :
    (ShellHBData.clark hα).S = {clarkNode α 1, clarkNode α 2} := by
  have hsp := hbTopZeros_spec
    (airyPQHB_C (Real.cos α) (-Real.sin α) (Or.inr (neg_ne_zero.mpr hα)))
    (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr hα))
  have hS : (ShellHBData.clark hα).S = hbTopZeros
      (airyPQHB_C (Real.cos α) (-Real.sin α) (Or.inr (neg_ne_zero.mpr hα)))
      (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr hα)) := rfl
  set S := (ShellHBData.clark hα).S with hS_def
  have hcard : S.card = 2 := clarkPQ_card_eq α hα
  have hzero : ∀ t ∈ S, airyPQN (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α)) (t : ℂ) = 0 := by
    intro t ht
    rw [hS] at ht
    exact hsp.2.1 t ht
  have hTop : ∀ x : ℝ, airyPQN (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α)) (x : ℂ) = 0 →
      x ∉ S → ∀ t ∈ S, x < t := by
    intro x hx hxS t ht
    rw [hS] at hxS ht
    exact hsp.2.2.1 x hx hxS t ht
  have hz1 : airyPQN (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α))
      ((clarkNode α 1 : ℝ) : ℂ) = 0 := by
    rw [clarkPQN_zero_iff hα]
    exact (airyClarkNode_spec (n := 1) le_rfl _).2
  have hz2 : airyPQN (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α))
      ((clarkNode α 2 : ℝ) : ℂ) = 0 := by
    rw [clarkPQN_zero_iff hα]
    exact (airyClarkNode_spec (n := 2) (by norm_num) _).2
  have h12 := clarkNode_one_gt_two α
  -- `z₂ ∈ S`: otherwise both elements of `S` lie strictly above `z₂`, hence both equal `z₁`
  have hz2S : clarkNode α 2 ∈ S := by
    by_contra hnot
    obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp hcard
    have hx : x ∈ S := by rw [hSxy]; simp
    have hy : y ∈ S := by rw [hSxy]; simp
    have hxgt : clarkNode α 2 < x := hTop _ hz2 hnot x hx
    have hygt : clarkNode α 2 < y := hTop _ hz2 hnot y hy
    exact hxy ((clarkPQN_zero_gt_two hα (hzero x hx) hxgt).trans
      (clarkPQN_zero_gt_two hα (hzero y hy) hygt).symm)
  -- `z₁ ∈ S`: otherwise `z₁ < z₂ ∈ S`
  have hz1S : clarkNode α 1 ∈ S := by
    by_contra hnot
    have := hTop _ hz1 hnot _ hz2S
    linarith
  have hsub : ({clarkNode α 1, clarkNode α 2} : Finset ℝ) ⊆ S := by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz1S
    · exact hz2S
  have hcard2 : ({clarkNode α 1, clarkNode α 2} : Finset ℝ).card = 2 := by
    rw [Finset.card_pair h12.ne']
  exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hcard, hcard2]))).symm

/-- **The Clark-pair terminal node**: `(ShellHBData.clark hα).tm = z₂(α)`. -/
theorem shellClark_tm_eq {α : ℝ} (hα : Real.sin α ≠ 0) :
    (ShellHBData.clark hα).tm = clarkNode α 2 := by
  have hS := shellClark_S_eq hα
  have hmem := (ShellHBData.clark hα).tm_mem
  have hmin := (ShellHBData.clark hα).tm_min
  rw [hS] at hmem hmin
  have h12 := clarkNode_one_gt_two α
  rcases Finset.mem_insert.mp hmem with h | h
  · -- `tm = z₁` would exceed `z₂ ∈ S`
    have := hmin (clarkNode α 2) (by simp)
    linarith
  · rw [Finset.mem_singleton] at h
    exact h

/-- **`wone:genlower`(2) for a `CommonSource`, fixed first level, zero vacuum slack**: for `A₁ < A_opt` and `R_off ≥ 0`
there are `c₂, D₂` such that for every `c' ≥ c₂`, every `t₁` with `|t₁ - (ξ̄ c' + A₁ c'^{1/3})| ≤ R_off` and
`g(t₁) ≥ 0`, and every weakly feasible test `g` of `C.src` at `(c'/12, T₂)`, `T₂ ≥ ξ̄ c' + A_2^*(A₁) c'^{1/3} - D₂`.
The constants depend on `A₁`; the uniform form over compact `A₁`-sets is not proved here. -/
theorem theorem_W1prime_two_fixed_src (C : CommonSource) {A₁ R_off : ℝ} (hA₁ : A₁ < Aopt) (hR_off : 0 ≤ R_off) :
    ∃ c₂ D₂ : ℝ, ∀ c' : ℝ, c₂ ≤ c' → ∀ (T₂ : ℝ) (g : ℝ → ℝ) (t₁ : ℝ),
      |t₁ - (xiBar * c' + A₁ * c' ^ (1 / 3 : ℝ))| ≤ R_off → 0 ≤ g t₁ →
      C.src.IsWeaklyFeasible (c' / 12) T₂ g →
      xiBar * c' + A2star A₁ * c' ^ (1 / 3 : ℝ) - D₂ ≤ T₂ := by
  have hu₁ : airyZero 1 < -A₁ / cStar := mem_gap_one_of_lt_Aopt hA₁
  set u₁ : ℝ := -A₁ / cStar with hu₁_def
  set α : ℝ := clarkAngle u₁ with hα_def
  have hsin : Real.sin α ≠ 0 := sin_clarkAngle_ne_zero hu₁
  have hz1 : clarkNode α 1 = u₁ := (clarkAngle_spec hu₁).2
  have hcS : cStar ≠ 0 := ne_of_gt cStar_pos
  obtain ⟨C₂, D₂, h⟩ := ftlfw_hb_commonSource C (ShellHBData.clark hsin) hR_off
  refine ⟨C₂, D₂, fun c' hc' T₂ g t₁ ht₁ hgt₁ hg => ?_⟩
  have hS := shellClark_S_eq hsin
  have htm := shellClark_tm_eq hsin
  have hsite : ∀ s ∈ (ShellHBData.clark hsin).S.erase (ShellHBData.clark hsin).tm,
      |(fun _ : ℝ => t₁) s - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧
        0 ≤ g ((fun _ : ℝ => t₁) s) := by
    intro s hs
    have hsS := (Finset.mem_erase.mp hs).2
    rw [hS, Finset.mem_insert, Finset.mem_singleton] at hsS
    rcases hsS with rfl | rfl
    · have e : xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * clarkNode α 1 =
          xiBar * c' + A₁ * c' ^ (1 / 3 : ℝ) := by
        rw [hz1, hu₁_def]
        field_simp
        ring
      show |t₁ - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * clarkNode α 1)| ≤ R_off ∧ 0 ≤ g t₁
      rw [e]
      exact ⟨ht₁, hgt₁⟩
    · exfalso
      rw [htm] at hs
      exact (Finset.mem_erase.mp hs).1 rfl
  have h1 := h c' hc' T₂ g (fun _ : ℝ => t₁) hsite hg
  rw [htm] at h1
  have hslope : cStar * |clarkNode α 2| = A2star A₁ := rfl
  rw [hslope] at h1
  exact h1

end FormalResearch.ModularBootstrap.Mixtures

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.theorem_W1prime_two_fixed_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.theorem_W1prime_two_fixed_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.shellClark_S_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.shellClark_S_eq

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.shellClark_tm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.shellClark_tm_eq
