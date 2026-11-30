module

public import FormalResearch.ModularBootstrap.Mixtures.SourceSlack
public import FormalResearch.ModularBootstrap.Duality.Primal.NodeBridge

/-!
# `bl:norm` (Lemma BL-N) for common sources, with the node-data bridge

Source: `CFT/modular_bootstrap/paper/blowup_limit.tex`, Lemma BL-N (`bl:norm`) (a), (b), stated for any
`(w, V)` satisfying `(W1)`-`(W4)` ("in particular any fixed `(w,Q)` or any rebased positive finite
mixture") and any strict Hermite–Biehler pair; `positive_mixtures.tex`, `pmix:weight`(c) supplies
`(W1)`-`(W4)` for a rebased mixture, which is a `CommonSource` (`MixtureData.commonSource`).

**Scope.**  Langer `u`-variable (`chartUT`, `psiTildeSrc C.src`), `C : CommonSource` and
`Q : LemmaQSrcData C` (which exists for every `C`, `LemmaQSrcData.nonempty`; it fixes the chart radius
`r₁ = Q.r_1` in the `L¹` statement).  Tests: `ShiftSource.IsSlackFeasible` (`TestClass`, `0 < M[g_n]`,
`∫₀^∞ g_n V ≤ η_n M[g_n]` with `η_n → 0`, `g_n ≥ 0` on `[T_n, ∞)`), `c'_n → ∞`, and the paper's
"`s(T_n)` bounded above" in the equivalent form `T_n ≤ Δ_{c'_n}(-K)`; the normalisation `M[g_n] = 1`
is irrelevant (the statements are scale invariant).

* `airy_blnorm_src`, `clark_blnorm_src`, `hb_blnorm_src`: (a) `limsup chartUT ≤ z_{m₀}`; (b) under
  `liminf chartUT ≥ z_{m₀}`, the threshold tends to `z_{m₀}`, `psiTildeSrc` converges locally uniformly on `ℂ`
  and in `L¹(ℝ)` to `normProfile G_N` (`G_N/‖G_N‖₁`), and the truncated total mass `∫ Re Ψ_n → 0`; the node
  data are the hypothesis `hnode`.
* `*_src_sites`: the node-data bridge.  `hnode` is replaced by the paper's hypotheses: prescribed sites
  `s_{i,n}` with `u_{c'_n}(s_{i,n}) → z_i` (`uAiry`) and `g_n(s_{i,n}) ≥ 0`
  (`FixedWeight.exists_node_of_site`).  The terminal node `t_m = z_{m₀}` is not prescribed (the ray
  `[T_n, ∞)` gives its nonnegativity side).

Not here: the `s`-variable form `(T_n - ξ̄c')/c'^{1/3}` and the conclusion `M[g_n]⁻¹ ∫₀^∞ g_n V → 0`
(these exist for fixed-weight problems in `NormLimitSVariable`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap
open Crossing WeightAxioms ConcreteBootstrap PoissonJensen TipFront FixedWeightTip
open FormalResearch.ModularBootstrap.Blowup FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.Special FormalResearch.SignUncertainty

/-- **`bl:norm`, `m₀ = 1` (Airy), for a common source** (`airy_blnorm_of` at `slackDensityHyp_src`). -/
theorem airy_blnorm_src (C : CommonSource) (Q : LemmaQSrcData C)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c' n / 12) (T n) (η n) (g n))
    (hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, T n ≤ virasoroDeltaChart (c' n) (-K)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, chartUT (c' n) (T n) ≤ airyZero 1 + ε) ∧
    ((∀ x < airyZero 1, ∀ᶠ n in atTop, x ≤ chartUT (c' n) (T n)) →
      Tendsto (fun n => chartUT (c' n) (T n)) atTop (𝓝 (airyZero 1)) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiTildeSrc C.src (c' n) (g n)) airyProfile atTop
        (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ x : ℝ, ‖(Icc (-(chartAC Q.r_1 (c' n) ^ 2)) (chartAC Q.r_1 (c' n) ^ 2)).indicator
        (fun x : ℝ => psiTildeSrc C.src (c' n) (g n) (x : ℂ)) x - airyProfile (x : ℂ)‖) atTop
        (𝓝 0) ∧
      Tendsto (fun n => ∫ x in (-(chartAC Q.r_1 (c' n) ^ 2))..(chartAC Q.r_1 (c' n) ^ 2),
        (psiTildeSrc C.src (c' n) (g n) (x : ℂ)).re) atTop (𝓝 0)) :=
  airy_blnorm_of (slackDensityHyp_src C Q) hc' hη hη0 hsf hK

/-- **`bl:norm`, `m₀ = 2` (Clark), for a common source**, with the prescribed node
`ũ_n → z₁(α)`, `g_n(Δ_{c'_n}(ũ_n)) ≥ 0`, `sin α ≠ 0`. -/
theorem clark_blnorm_src (C : CommonSource) (Q : LemmaQSrcData C) {α : ℝ}
    (hα : Real.sin α ≠ 0)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c' n / 12) (T n) (η n) (g n))
    (hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, T n ≤ virasoroDeltaChart (c' n) (-K))
    (hnode : ∃ ũ : ℕ → ℝ, Tendsto ũ atTop (𝓝 (clarkNode α 1)) ∧
      ∀ᶠ n in atTop, 0 ≤ g n (virasoroDeltaChart (c' n) (ũ n))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, chartUT (c' n) (T n) ≤ clarkNode α 2 + ε) ∧
    ((∀ x < clarkNode α 2, ∀ᶠ n in atTop, x ≤ chartUT (c' n) (T n)) →
      Tendsto (fun n => chartUT (c' n) (T n)) atTop (𝓝 (clarkNode α 2)) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiTildeSrc C.src (c' n) (g n)) (clarkProfile α) atTop
        (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ x : ℝ, ‖(Icc (-(chartAC Q.r_1 (c' n) ^ 2)) (chartAC Q.r_1 (c' n) ^ 2)).indicator
        (fun x : ℝ => psiTildeSrc C.src (c' n) (g n) (x : ℂ)) x - clarkProfile α (x : ℂ)‖) atTop
        (𝓝 0) ∧
      Tendsto (fun n => ∫ x in (-(chartAC Q.r_1 (c' n) ^ 2))..(chartAC Q.r_1 (c' n) ^ 2),
        (psiTildeSrc C.src (c' n) (g n) (x : ℂ)).re) atTop (𝓝 0)) :=
  clark_blnorm_of (slackDensityHyp_src C Q) hα hc' hη hη0 hsf hK hnode

/-- **`bl:norm` (a), (b), general `m₀` (any strict Hermite–Biehler datum `H`), for a common source.**
The prescribed nodes `t_i ∈ S \ {t_m}` enter as `hnode` (see `hb_blnorm_src_sites`). -/
theorem hb_blnorm_src (C : CommonSource) (Q : LemmaQSrcData C) (H : HermiteBiehlerData)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c' n / 12) (T n) (η n) (g n))
    (hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, T n ≤ virasoroDeltaChart (c' n) (-K))
    (hnode : ∀ i : HbNodes H, ∃ ũ : ℕ → ℝ, Tendsto ũ atTop (𝓝 i.1) ∧
      ∀ᶠ n in atTop, 0 ≤ g n (virasoroDeltaChart (c' n) (ũ n))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, chartUT (c' n) (T n) ≤ H.tm + ε) ∧
    ((∀ x < H.tm, ∀ᶠ n in atTop, x ≤ chartUT (c' n) (T n)) →
      Tendsto (fun n => chartUT (c' n) (T n)) atTop (𝓝 H.tm) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiTildeSrc C.src (c' n) (g n)) (normProfile H.G) atTop
        (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ x : ℝ, ‖(Icc (-(chartAC Q.r_1 (c' n) ^ 2)) (chartAC Q.r_1 (c' n) ^ 2)).indicator
        (fun x : ℝ => psiTildeSrc C.src (c' n) (g n) (x : ℂ)) x - normProfile H.G (x : ℂ)‖) atTop
        (𝓝 0) ∧
      Tendsto (fun n => ∫ x in (-(chartAC Q.r_1 (c' n) ^ 2))..(chartAC Q.r_1 (c' n) ^ 2),
        (psiTildeSrc C.src (c' n) (g n) (x : ℂ)).re) atTop (𝓝 0)) :=
  hb_blnorm_of (slackDensityHyp_src C Q) H hc' hη hη0 hsf hK hnode

/-- **Node-data bridge for `m₀ = 2` (Clark).**  `clark_blnorm_src` with `hnode` replaced by one prescribed
site: `s_n` with `u_{c'_n}(s_n) → z₁(α)` and `g_n(s_n) ≥ 0`. -/
theorem clark_blnorm_src_sites (C : CommonSource) (Q : LemmaQSrcData C) {α : ℝ}
    (hα : Real.sin α ≠ 0)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {s : ℕ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c' n / 12) (T n) (η n) (g n))
    (hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, T n ≤ virasoroDeltaChart (c' n) (-K))
    (hs : Tendsto (fun n => uAiry (c' n) (s n)) atTop (𝓝 (clarkNode α 1)))
    (hg : ∀ᶠ n in atTop, 0 ≤ g n (s n)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, chartUT (c' n) (T n) ≤ clarkNode α 2 + ε) ∧
    ((∀ x < clarkNode α 2, ∀ᶠ n in atTop, x ≤ chartUT (c' n) (T n)) →
      Tendsto (fun n => chartUT (c' n) (T n)) atTop (𝓝 (clarkNode α 2)) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiTildeSrc C.src (c' n) (g n)) (clarkProfile α) atTop
        (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ x : ℝ, ‖(Icc (-(chartAC Q.r_1 (c' n) ^ 2)) (chartAC Q.r_1 (c' n) ^ 2)).indicator
        (fun x : ℝ => psiTildeSrc C.src (c' n) (g n) (x : ℂ)) x - clarkProfile α (x : ℂ)‖) atTop
        (𝓝 0) ∧
      Tendsto (fun n => ∫ x in (-(chartAC Q.r_1 (c' n) ^ 2))..(chartAC Q.r_1 (c' n) ^ 2),
        (psiTildeSrc C.src (c' n) (g n) (x : ℂ)).re) atTop (𝓝 0)) :=
  clark_blnorm_src C Q hα hc' hη hη0 hsf hK (FixedWeight.exists_node_of_site hc' hs hg)

/-- **`bl:norm` (a), (b) for a common source and a strict Hermite–Biehler datum, with the node data
discharged from prescribed sites** (Lemma BL-N verbatim, in the Langer `u`-variable): tests `g_n` with
vacuum slack `η_n → 0`, `g_n ≥ 0` on `[T_n, ∞)` with `T_n ≤ Δ_{c'_n}(-K)`, and `g_n(s_{i,n}) ≥ 0` at
prescribed sites with `u_{c'_n}(s_{i,n}) → t_i` for every node `t_i ∈ S \ {t_m}`. -/
theorem hb_blnorm_src_sites (C : CommonSource) (Q : LemmaQSrcData C) (H : HermiteBiehlerData)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {s : HbNodes H → ℕ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c' n / 12) (T n) (η n) (g n))
    (hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, T n ≤ virasoroDeltaChart (c' n) (-K))
    (hs : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c' n) (s i n)) atTop (𝓝 i.1))
    (hg : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 ≤ g n (s i n)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, chartUT (c' n) (T n) ≤ H.tm + ε) ∧
    ((∀ x < H.tm, ∀ᶠ n in atTop, x ≤ chartUT (c' n) (T n)) →
      Tendsto (fun n => chartUT (c' n) (T n)) atTop (𝓝 H.tm) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiTildeSrc C.src (c' n) (g n)) (normProfile H.G) atTop
        (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ x : ℝ, ‖(Icc (-(chartAC Q.r_1 (c' n) ^ 2)) (chartAC Q.r_1 (c' n) ^ 2)).indicator
        (fun x : ℝ => psiTildeSrc C.src (c' n) (g n) (x : ℂ)) x - normProfile H.G (x : ℂ)‖) atTop
        (𝓝 0) ∧
      Tendsto (fun n => ∫ x in (-(chartAC Q.r_1 (c' n) ^ 2))..(chartAC Q.r_1 (c' n) ^ 2),
        (psiTildeSrc C.src (c' n) (g n) (x : ℂ)).re) atTop (𝓝 0)) :=
  hb_blnorm_src C Q H hc' hη hη0 hsf hK (FixedWeight.exists_nodes_of_sites H hc' hs hg)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.hb_blnorm_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_blnorm_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.hb_blnorm_src_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_blnorm_src_sites

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.airy_blnorm_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_blnorm_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.clark_blnorm_src_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clark_blnorm_src_sites

end FormalResearch.ModularBootstrap.Mixtures
