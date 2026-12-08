module

public import FormalResearch.ModularBootstrap.Mixtures.HBTheorem
public import FormalResearch.ModularBootstrap.Mixtures.SourceO1Lower
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBRigidity
public import FormalResearch.ModularBootstrap.Mixtures.SourceBlnormS

/-!
# Theorem HB (`gt:hb`): the canonical level `m_0 = 1` and the `bl:norm` clause (HB1)

`virasoro_two_level.tex`, Theorem HB (`gt:hb`), for a `CommonSource` `C` (fixed weight: `CommonSource.ofProblem`).

* `gt_hb_one_src` (part (1), canonical Airy level `m_0 = 1`, `D = ShellHBData.airy`, no prescribed site): the two-sided
  `O(1)` law `T_opt = ξ̄ n + A_opt n^{1/3} + O(1)` (`pmix_o1_common`), the strict and weak infima agree at large charge
  (`int:strict-weak`), and the per-`B` clauses of `HBLevelStatement` with `B = T_V`.
* `gt_hb_one_vagueLimit` (part (1), `sr:Sigma`): near-optimal crossing measures have window measures converging
  vaguely to `μ_A = Σ_k δ_{a_k}/Ai'(a_k)²`.
* `gt_hb_blnorm_src` (part (2), last clause, `bl:norm`; also the `L¹` rigidity clause of part (1) at `D = airy`): weakly
  feasible tests nonnegative at the prescribed sites with `τ_j ≤ ξ̄ c_j - c_* t_m c_j^{1/3} + o(c_j^{1/3})` converge
  locally uniformly (with their derivative) and in `L¹` on the chart window to `Φ_N(s) = (β/‖G_N‖₁) G_N(-β s)`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.ModularBootstrap.Integrality FormalResearch.ModularBootstrap.FixedWeightTip

/-! ### The canonical level has no prescribed site -/

/-- At the canonical Airy level `m_0 = 1` there is no prescribed site: `S = {t_m}`. -/
lemma airy_no_site {z : ℝ} (hz : z ∈ ShellHBData.airy.S) (hzt : z ≠ ShellHBData.airy.tm) : False := by
  have hcard : ShellHBData.airy.S.card = 1 :=
    ShellHBData.airy.m_eq.elim (fun h => h.2) (fun h => False.elim (h.1 rfl))
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
  have htm : ShellHBData.airy.tm = a := by
    have := ShellHBData.airy.tm_mem
    rw [ha] at this
    exact Finset.mem_singleton.1 this
  rw [ha, Finset.mem_singleton] at hz
  exact hzt (hz.trans htm.symm)

lemma hbSiteSet_airy (s : ℝ → ℝ) : hbSiteSet ShellHBData.airy s = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨_, ⟨hz, hzt⟩, _⟩ => airy_no_site hz hzt

lemma constrainedThresholdS_empty (src : ShiftSource) (cTilde : ℝ) :
    constrainedThresholdS src cTilde ∅ = src.T_V cTilde := by
  unfold constrainedThresholdS ShiftSource.T_V constrainedGapsS
  simp only [empty_union, isFeasibleOn_Ici_iff_src]

/-- At the canonical level `B(c) = T_V(c)`, whatever the (vacuous) site family. -/
lemma HBSiteFamily.B_airy (C : CommonSource) (F : HBSiteFamily ShellHBData.airy) (c : ℝ) :
    F.B C c = C.src.T_V c := by
  unfold HBSiteFamily.B
  rw [hbSiteSet_airy, constrainedThresholdS_empty]

/-- The strict and weak infima of the test problem coincide at large charge (`int:strict-weak`, `m_0 = 1`). -/
theorem src_T_weak_eq_T_V (C : CommonSource) : ∀ᶠ c : ℝ in atTop, C.src.T_weak c = C.src.T_V c := by
  obtain ⟨F⟩ : Nonempty (HBSiteFamily ShellHBData.airy) :=
    ⟨⟨fun _ _ => 0, fun _ hz hzt => (airy_no_site hz hzt).elim⟩⟩
  filter_upwards [int_hb_reserve_weak C ShellHBData.airy F, src_hb_attained C ShellHBData.airy F] with c hleast hatt
  have hB := F.B_airy C c
  rw [hbSiteSet_airy] at hleast
  have hBpos : 0 < F.B C c := hatt.1
  have key : IsLeast {T : ℝ | 0 < T ∧ ∃ g, C.src.IsWeaklyFeasible (c / 12) T g} (F.B C c) := by
    refine ⟨⟨hBpos, ?_⟩, fun T hT => ?_⟩
    · obtain ⟨g, hg, hne, hnn, hvac⟩ := hleast.1
      exact ⟨g, hg, hne, hvac, fun t ht => hnn t (Or.inr ht)⟩
    · obtain ⟨hT0, g, hg, hne, hvac, hnn⟩ := hT
      exact hleast.2 ⟨g, hg, hne, fun t ht => by
        rcases ht with ht | ht
        · exact absurd ht (notMem_empty t)
        · exact hnn t ht, hvac⟩
  unfold ShiftSource.T_weak
  rw [key.csInf_eq, hB]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_T_weak_eq_T_V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_T_weak_eq_T_V

/-- **`int:strict-weak` for a positive finite mixture in the original parameter**: `T_weak = T_V` for all large
`c̃`, from `src_T_weak_eq_T_V` for the rebased common source and the rebase invariance of both thresholds. -/
theorem mixture_T_weak_eq_T_V (M : MixtureData) {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0) :
    ∀ᶠ c : ℝ in atTop, M.toSource.T_weak c = M.toSource.T_V c := by
  have h := src_T_weak_eq_T_V (M.rebase.commonSource hi₀)
  have ht : Tendsto (fun c : ℝ => c - 12 * M.rmin) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-(12 * M.rmin)) tendsto_id).congr
      (fun c => by simp [sub_eq_add_neg])
  filter_upwards [ht.eventually h] with c hc
  rw [← M.rebase_T_weak, ← M.rebase_T_V]
  exact hc

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mixture_T_weak_eq_T_V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixture_T_weak_eq_T_V

/-- **Theorem HB (`gt:hb`) (1), canonical Airy level `m_0 = 1`, every `CommonSource`** (fixed weight: `CommonSource.ofProblem`):

* the two-sided `O(1)` law `T_*(c) - D_- ≤ T_weak(c) ≤ T_V(c) ≤ T_*(c) + D_+`, `T_* = ξ̄ c + A_opt c^{1/3}`
  (`pmix_o1_common`);
* `T_weak = T_V` for all large `c` (`int:strict-weak`, `src_T_weak_eq_T_V`);
* for every (vacuous) site family, `B = T_V` and `HBLevelStatement C airy F`: `T_V` is attained by locally finite
  atomic crossing measures supported on the zero set of a common analytic weak extremal, equals the infinite-order
  derivative LP limit and the weak infimum, carries the linear ray reserve with the Airy constants, and `T_V = ξ̄ c +
  A_opt c^{1/3} + o(c^{1/3})`.

Not covered (inputs not on master): `sr:single-level` (exact one-level Airy clusters and the unconditional first-atom
asymptotic, PA2); `rig:R` Hurwitz rigidity in its stated form (see `gt_hb_blnorm_src` for the `L¹` and locally
uniform convergence of near-optimal profiles). -/
theorem gt_hb_one_src (C : CommonSource) :
    (∃ c₁ D_m D_p : ℝ, 0 ≤ D_m ∧ 0 ≤ D_p ∧ 12 * C.a₀ ≤ c₁ ∧ ∀ {c : ℝ}, c₁ ≤ c →
      TStar c - D_m ≤ C.src.T_weak c ∧ C.src.T_weak c ≤ C.src.T_V c ∧ C.src.T_V c ≤ TStar c + D_p) ∧
    (∀ᶠ c : ℝ in atTop, C.src.T_weak c = C.src.T_V c) ∧
    ∀ F : HBSiteFamily ShellHBData.airy,
      (∀ c : ℝ, F.B C c = C.src.T_V c) ∧ HBLevelStatement C ShellHBData.airy F := by
  refine ⟨?_, src_T_weak_eq_T_V C, fun F => ⟨F.B_airy C, gt_hb_levels C _ F⟩⟩
  obtain ⟨c₁, D_m, D_p, h1, h2, h3, h⟩ := pmix_o1_common C
  exact ⟨c₁, D_m, D_p, h1, h2, h3, fun {c} hc => ⟨(h hc).1, (h hc).2.1, (h hc).2.2.1⟩⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_one_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_one_src

/-- **Theorem HB (`gt:hb`) (1), vague convergence** (`sr:Sigma`): normalised window measures of crossing measures on
`[τ_j, ∞)` with `τ_j ≥ ξ̄ c_j + A_opt c_j^{1/3} - o(c_j^{1/3})` (`SrcHBSequence C airy`, no prescribed site) converge
vaguely to `μ_A = Σ_k δ_{a_k}/Ai'(a_k)²` (`airyMeasure`). -/
theorem gt_hb_one_vagueLimit (C : CommonSource) (S : SrcHBSequence C ShellHBData.airy) :
    IsVagueLimit atTop S.μ airyMeasure := by
  have h := src_hb_vagueLimit C ShellHBData.airy S
  rwa [hbQuadMeasure_airy_eq] at h

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_one_vagueLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_one_vagueLimit

/-! ### `bl:norm`: convergence of weakly feasible tests to the extremal profile -/

/-- A weakly feasible test of a common source at `c ≥ 12 a₀` is slack-feasible with slack `0`. -/
lemma isSlackFeasible_zero_of_isWeaklyFeasible (C : CommonSource) {c T : ℝ} (hc : 12 * C.a₀ ≤ c) {g : ℝ → ℝ}
    (hg : C.src.IsWeaklyFeasible (c / 12) T g) : C.src.IsSlackFeasible (c / 12) T 0 g := by
  obtain ⟨htc, hne, hvac, hnn⟩ := hg
  have hM : 0 < C.src.cardyNorm (c / 12) g := cardyNorm_pos_of_nonzero_src C (by linarith) htc hne
  refine ⟨htc, hM, ?_, hnn⟩
  have : C.src.gVac (c / 12) g = -2 * Real.pi * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t := rfl
  rw [zero_mul]
  nlinarith [Real.pi_pos]

/-- **Theorem HB (`gt:hb`) (2), last clause (`bl:norm`)**, `CommonSource`, strict Hermite-Biehler datum `D`, zero vacuum
slack.  Let `c_n → ∞` and `g_n` be weakly feasible tests of `C.src` at `(c_n/12, T_n)` that are nonnegative at
prescribed sites `s_{n,z} = ξ̄ c_n - c_* z c_n^{1/3} + o(c_n^{1/3})` (`z ∈ D.S`, `z ≠ t_m`), with
`T_n ≤ ξ̄ c_n - c_* t_m c_n^{1/3} + o(c_n^{1/3})`.  Then (scale-invariantly: `g_n` need not be normalised) the profiles
`ψ_n(s) = β ψ̃(c_n, g_n)(-β s)` converge locally uniformly on `ℂ`, together with their derivatives, to
`Φ_N(s) = (β/‖G_N‖₁) G_N(-β s)` (`normProfileS D.G`), and in `L¹` on the chart window `|s| ≤ A_{c}²/β`.  `Q` is the
chart datum of the source (`LemmaQSrcData.nonempty C`); the window radius `chartAC Q.r₁ c` is the chart radius of `Q`.
(The lower bound `T_n ≥ ξ̄ c_n - c_* t_m c_n^{1/3} - o(c_n^{1/3})` is automatic, `hb_blnorm_s_src_sites` (a).) -/
theorem gt_hb_blnorm_src (C : CommonSource) (Q : LemmaQSrcData C) (D : ShellHBData)
    {c T : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {s : ℕ → ℝ → ℝ}
    (hc : Tendsto c atTop atTop) (hcpos : ∀ n, 0 < c n)
    (hweak : ∀ᶠ n in atTop, C.src.IsWeaklyFeasible (c n / 12) (T n) (g n))
    (hs : ∀ z ∈ D.S, z ≠ D.tm → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s n z - levelTime (-cStar * z) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (hg : ∀ z ∈ D.S, z ≠ D.tm → ∀ᶠ n in atTop, 0 ≤ g n (s n z))
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (T n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤ -cStar * D.tm + ε) :
    (∀ m : ℕ, TendstoUniformlyOn (fun n => psiS (psiTildeSrc C.src) (c n) (g n))
        (normProfileS D.G) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
    (∀ m : ℕ, TendstoUniformlyOn (fun n => deriv (psiS (psiTildeSrc C.src) (c n) (g n)))
        (deriv (normProfileS D.G)) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
    Tendsto (fun n => ∫ x : ℝ,
        ‖(Icc (-(chartAC Q.r_1 (c n) ^ 2 / betaTip)) (chartAC Q.r_1 (c n) ^ 2 / betaTip)).indicator
          (fun x : ℝ => psiS (psiTildeSrc C.src) (c n) (g n) (x : ℂ)) x - normProfileS D.G (x : ℂ)‖)
        atTop (𝓝 0) := by
  set H := shellHBToHermiteBiehlerData D with hH
  have hcs := cStar_pos
  have hsites : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (s n i.1)) atTop (𝓝 i.1) := by
    intro i
    have h := tendsto_uAiry_of_asymp (t := fun n => s n i.1) hc hcpos (hs i.1 i.2.1 i.2.2)
    have e : -(-cStar * i.1) / cStar = i.1 := by field_simp
    rwa [e] at h
  have hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c n / 12) (T n) 0 (g n) := by
    filter_upwards [hweak, (hc.eventually (eventually_ge_atTop (12 * C.a₀)))] with n hn hcn
    exact isSlackFeasible_zero_of_isWeaklyFeasible C hcn hn
  have hgs : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 ≤ g n (s n i.1) := fun i => hg i.1 i.2.1 i.2.2
  have h := hb_blnorm_s_src_sites C Q H (c' := c) (T := T) (η := fun _ => 0) (g := g) hc
    tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) hsf
    ⟨-cStar * D.tm + 1, hup 1 one_pos⟩ hsites hgs
  obtain ⟨-, -, hu, hd, hl1, -, -⟩ := h.2 hup
  exact ⟨hu, hd, hl1⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_blnorm_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_blnorm_src

end FormalResearch.ModularBootstrap.Mixtures
