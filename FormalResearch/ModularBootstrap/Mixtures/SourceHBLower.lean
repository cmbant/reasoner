module

public import FormalResearch.ModularBootstrap.Mixtures.SourceHBThreshold
public import FormalResearch.ModularBootstrap.Mixtures.SourceBlnormS
public import FormalResearch.ModularBootstrap.FoldTip.HankelChartCompactness

/-!
# `pmix:rigidity`(c): the leading lower bound at prescribed sites from `bl:norm`(a)

`positive_mixtures.tex`, Theorem PM.12 (`pmix:rigidity`) (c), proof, "Lower bound and attainment" (arbitrary
`o(n^{1/3})` offsets, `n' = n`): `B(c) ≥ ξ̄ c - c_* t_m c^{1/3} - o(c^{1/3})`, from `hb_blnorm_s_src_sites` (a)
applied to near-optimal tests of the constrained problem (feasible tests are slack-feasible with `η = 0`).
This discharges the hypothesis `hlow` of `src_hb_upper_threshold`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.TwoLevel
  FormalResearch.ModularBootstrap.Rigidity FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.ModularBootstrap.Blowup

/-- A strictly feasible test is slack-feasible with slack `0`. -/
lemma isSlackFeasible_zero_of_isFeasible (C : CommonSource) {c T : ℝ} (hc : 12 * C.a₀ ≤ c) {g : ℝ → ℝ}
    (hg : C.src.IsFeasible (c / 12) T g) : C.src.IsSlackFeasible (c / 12) T 0 g := by
  obtain ⟨htc, hvac, hnn⟩ := hg
  have hAt : C.F.At (c / 12) := C.at_ (by linarith)
  have hI : ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t < 0 := by
    have hv : C.src.gVac (c / 12) g = -2 * Real.pi * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t := rfl
    by_contra h
    push Not at h
    nlinarith [Real.pi_pos]
  have hint : Integrable (fun t => g t * C.src.cardyV (c / 12) t) (volume.restrict (Ioi 0)) := by
    by_contra h
    rw [integral_undef h] at hI
    exact lt_irrefl _ hI
  refine ⟨htc, ?_, by simpa using hI.le, hnn⟩
  have h1 : 0 < ∫ t in Ioi (0 : ℝ), ‖g t * C.src.cardyV (c / 12) t‖ := by
    have := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
      (fun t => g t * C.src.cardyV (c / 12) t)
    rw [Real.norm_eq_abs, abs_of_neg hI] at this
    linarith
  have h2 : ∫ t in Ioi (0 : ℝ), ‖g t * C.src.cardyV (c / 12) t‖ =
      ∫ t in Ioi (0 : ℝ), |g t| * C.src.cardyV (c / 12) t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hAt.nonneg_V (le_of_lt ht))]
  rw [h2] at h1
  exact h1

/-- **Leading lower bound** (`pmix:rigidity`(c), `bl:norm`(a)): `B(c) ≥ ξ̄ c - c_* t_m c^{1/3} - o(c^{1/3})`
for prescribed sites `o(c^{1/3})` from the levels (`CommonSource`, no rebasing). -/
theorem src_hb_lower_threshold (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm - ε) c ≤ F.B C c := by
  by_contra hcon
  have hfreq : ∃ᶠ c : ℝ in atTop, F.B C c < levelTime (-cStar * D.tm - ε) c :=
    (Filter.not_eventually.1 hcon).mono fun c h => not_le.1 h
  have hev : ∀ᶠ c : ℝ in atTop, (0 < c ∧ 12 * C.a₀ ≤ c) ∧
      (constrainedGapsS C.src c (hbSiteSet D (F.s c))).Nonempty := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (12 * C.a₀), F.eventually_pos]
      with c h1 h2 h3
    have h := (pmix_duality_common C h2).some.duality_E_b (hbSiteSet_finite D (F.s c)).isCompact
      (fun t ⟨z, hz, ht⟩ => ht ▸ h3 z hz.1 hz.2)
    exact ⟨⟨h1, h2⟩, h.1.2⟩
  obtain ⟨c, hc, hcp⟩ := Filter.exists_seq_forall_of_frequently (hfreq.and_eventually hev)
  have hT : ∀ j, ∃ T : ℝ, T ∈ constrainedGapsS C.src (c j) (hbSiteSet D (F.s (c j))) ∧
      T < levelTime (-cStar * D.tm - ε / 2) (c j) := fun j => by
    have hlt : sInf (constrainedGapsS C.src (c j) (hbSiteSet D (F.s (c j)))) <
        levelTime (-cStar * D.tm - ε / 2) (c j) := by
      have h1 : F.B C (c j) < levelTime (-cStar * D.tm - ε) (c j) := (hcp j).1
      have h2 : levelTime (-cStar * D.tm - ε) (c j) < levelTime (-cStar * D.tm - ε / 2) (c j) :=
        levelTime_lt (hcp j).2.1.1 (by linarith)
      exact lt_trans h1 h2
    obtain ⟨τ', h, hlt'⟩ := exists_lt_of_csInf_lt (hcp j).2.2 hlt
    exact ⟨τ', h, hlt'⟩
  choose T hTg hTlt using hT
  have hgex : ∀ j, ∃ g : ℝ → ℝ, C.src.IsFeasibleOn (c j / 12)
      (hbSiteSet D (F.s (c j)) ∪ Ici (T j)) g := fun j => (hTg j).2
  choose g hg using hgex
  have hcpos := fun j => (hcp j).2.1.1
  have hQ := (LemmaQSrcData.nonempty C).some
  set H := shellHBToHermiteBiehlerData D with hH
  have hs : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (F.s (c n) i.1)) atTop (𝓝 i.1) := by
    intro i
    have hz := i.2.1
    have hzt := i.2.2
    have h := tendsto_uAiry_of_asymp (t := fun n => F.s (c n) i.1) hc hcpos
      (fun ε' hε' => hc.eventually (F.s_asymp i.1 hz hzt ε' hε'))
    have e : -(-cStar * i.1) / cStar = i.1 := by
      have := cStar_pos; field_simp
    rwa [e] at h
  have hcs := cStar_pos
  have hmain := (hb_blnorm_s_src_sites C hQ H (c' := c) (T := T) (η := fun _ => 0) (g := g) hc
    tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun j => isSlackFeasible_zero_of_isFeasible C (hcp j).2.1.2
      ((isFeasibleOn_Ici_iff_src C.src _ _ _).1 ⟨(hg j).1, (hg j).2.1, fun t ht => (hg j).2.2 t (Or.inr ht)⟩))
    ⟨-cStar * D.tm - ε / 2, Eventually.of_forall fun j => by
      have h3 : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (hcpos j) _
      rw [div_le_iff₀ h3]
      have := hTlt j
      unfold levelTime at this
      linarith⟩
    (s := fun i n => F.s (c n) i.1) hs
    (fun i => Eventually.of_forall fun j => (hg j).2.2 _ (Or.inl ⟨i.1, ⟨i.2.1, i.2.2⟩, rfl⟩))).1 (ε / 4)
    (by positivity)
  obtain ⟨j, hj⟩ := (hmain.and (eventually_ge_atTop 0)).exists
  have h3 : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (hcpos j) _
  have h5 := hj.1
  rw [le_div_iff₀ h3] at h5
  have h6 := hTlt j
  unfold levelTime at h6
  have hHtm : H.tm = D.tm := rfl
  rw [hHtm] at h5
  nlinarith [h3]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_hb_lower_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_hb_lower_threshold

/-- **`pmix:rigidity`(c), threshold** (`CommonSource`, `n' = n`, `o(n^{1/3})` offsets, no hypothesis beyond
the paper's): `B(c) = ξ̄ c - c_* t_m c^{1/3} + o(c^{1/3})`. -/
theorem src_hb_threshold (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm - ε) c ≤ F.B C c ∧
      F.B C c ≤ levelTime (-cStar * D.tm + ε) c := by
  filter_upwards [src_hb_lower_threshold C D F hε,
    src_hb_upper_threshold C D F (fun e he => src_hb_lower_threshold C D F he) hε] with c h1 h2
  exact ⟨h1, h2⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_hb_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_hb_threshold

end FormalResearch.ModularBootstrap.Mixtures
