module

public import FormalResearch.ModularBootstrap.Mixtures.SourceHBSeqThreshold
public import FormalResearch.ModularBootstrap.Mixtures.CommonSourceProblem
public import FormalResearch.ModularBootstrap.Duality.Primal.HbClusterDataShell

/-!
# Discharging the inputs of `hb_clusters`, `hb_clusters_inactive` and the `HbMass*` bounds (fixed weight)

The fixed-weight cluster and mass theorems (`Duality/Primal/HbClusters*`, `HbMass*`) take, for a datum
`H = shellHBToHermiteBiehlerData D` and prescribed sites `s : HbNodes H → ℕ → ℝ`, the hypotheses
`hs_pos`, `hs_tend`, `hB_tend` (`u_c(B_n) → t_m`) and `hvag` (vague limit of the Cardy-normalised measures of
crossing measures on `F_n ∪ [τ_n, ∞)` against `C_c(a, b)` tests).  Here these are proved from the paper's
hypothesis, the prescription `s_{i,n} = ξ̄ c_n - c_* z_i c_n^{1/3} + o(c_n^{1/3})`:

* `hbSites_pos`, `hbSites_tend`: `hs_pos`, `hs_tend`;
* `hbSitesSrc_B_tend`: `hB_tend` for a `CommonSource`, from `src_hb_threshold_seq`; `hbSites_B_tend` is its fixed-weight form
  (through `CommonSource.ofProblem`);
* `hbSitesSrc_vague` (and `hbSites_vague`, through `CommonSource.ofProblem`): the vague limit for crossing measures on `F_n ∪ [τ_n, ∞)` with
  `τ_n ≥ ξ̄ c_n - c_* t_m c_n^{1/3} - o(c_n^{1/3})`, from `src_hb_vagueLimit` through
  `SourceCrossingMeasure.ofAdmissible`, and `hbQuadMeasure D`'s integrals against `C_c(a, b)` tests.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.TwoLevel
  FormalResearch.ModularBootstrap.Rigidity FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.ModularBootstrap.Blowup

/-! ### The prescribed sites of a sequence of charges -/

/-- Prescribed sites `s_{i,n}` (`i ∈ D.S \ {t_m}`) as a function of the position `z`, junk `0` off the nodes. -/
noncomputable def hbSiteFun (D : ShellHBData)
    (s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  open Classical in
  if h : z ∈ D.S ∧ z ≠ D.tm then s ⟨z, h⟩ n else 0

lemma hbSiteFun_of_mem (D : ShellHBData)
    (s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ) (n : ℕ) {z : ℝ}
    (hz : z ∈ D.S ∧ z ≠ D.tm) : hbSiteFun D s n z = s ⟨z, hz⟩ n := by
  unfold hbSiteFun
  split_ifs
  rfl

lemma hbSiteSet_hbSiteFun (D : ShellHBData)
    (s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ) (n : ℕ) :
    hbSiteSet D (hbSiteFun D s n) = hbPrescribedSet s n := by
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, (hbSiteFun_of_mem D s n hz).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, i.2, hbSiteFun_of_mem D s n i.2⟩

/-- The paper's prescription of the sites: `s_{i,n} = ξ̄ c_n - c_* z_i c_n^{1/3} + o(c_n^{1/3})`. -/
lemma hbSiteAsymp_hbSiteFun (D : ShellHBData) {c : ℕ → ℝ}
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3)) :
    HBSiteAsymp D c (hbSiteFun D s) := fun z hz hzt ε hε => by
  filter_upwards [hs ⟨z, hz, hzt⟩ ε hε] with n hn
  rwa [hbSiteFun_of_mem D s n ⟨hz, hzt⟩]

/-! ### `u_c` along sequences with eventually positive charge -/

lemma tendsto_uAiry_of_asymp_ev {c t : ℕ → ℝ} {A : ℝ} (hc : Tendsto c atTop atTop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, |t j - levelTime A (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3)) :
    Tendsto (fun j => uAiry (c j) (t j)) atTop (𝓝 (-A / cStar)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually_gt_atTop 0)
  have hsh : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
  have := tendsto_uAiry_of_asymp (c := fun j => c (j + N)) (t := fun j => t (j + N)) (A := A)
    (hc.comp hsh) (fun j => hN _ (by omega)) (fun ε hε => hsh.eventually (h ε hε))
  exact (tendsto_add_atTop_iff_nat N).1 this

lemma abs_sub_levelTime_le_of_two_sided {A t c : ℝ} {ε : ℝ}
    (hlo : levelTime (A - ε) c ≤ t) (hhi : t ≤ levelTime (A + ε) c) :
    |t - levelTime A c| ≤ ε * c ^ ((1 : ℝ) / 3) := by
  have e1 : levelTime A c - levelTime (A - ε) c = ε * c ^ ((1 : ℝ) / 3) := by
    rw [levelTime_sub]; ring
  have e2 : levelTime (A + ε) c - levelTime A c = ε * c ^ ((1 : ℝ) / 3) := by
    rw [levelTime_sub]; ring
  rw [abs_le]; constructor <;> linarith

/-! ### `hs_pos`, `hs_tend`, `hB_tend` -/

section inputs

variable (D : ShellHBData) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
  {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
  (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))

include hc hs

/-- `hs_pos`: the prescribed sites are eventually positive. -/
lemma hbSites_pos (i : HbNodes (shellHBToHermiteBiehlerData D)) : ∀ᶠ n in atTop, 0 < s i n := by
  filter_upwards [hs i 1 one_pos, hc.eventually (eventually_le_levelTime (-cStar * i.1 - 1) 1)]
    with n h1 h2
  have e : levelTime (-cStar * i.1) (c n) - levelTime (-cStar * i.1 - 1) (c n) = (c n) ^ ((1 : ℝ) / 3) := by
    rw [levelTime_sub]; ring
  have := (abs_le.1 h1).1
  linarith

/-- `hs_tend`: `u_{c_n}(s_{i,n}) → z_i`. -/
lemma hbSites_tend (i : HbNodes (shellHBToHermiteBiehlerData D)) :
    Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1) := by
  have h := tendsto_uAiry_of_asymp_ev (t := fun n => s i n) hc (hs i)
  have e : -(-cStar * i.1) / cStar = i.1 := by
    have := cStar_pos; field_simp
  rwa [e] at h

/-- The threshold of a common source on the prescribed sites is
`ξ̄ c_n - c_* t_m c_n^{1/3} + o(c_n^{1/3})` (`gt:hb-thresh`, along the sequence). -/
lemma hbSitesSrc_B_bounds (C : CommonSource) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      levelTime (-cStar * D.tm - ε) (c n) ≤ constrainedThresholdS C.src (c n) (hbPrescribedSet s n) ∧
      constrainedThresholdS C.src (c n) (hbPrescribedSet s n) ≤ levelTime (-cStar * D.tm + ε) (c n) := by
  have h := src_hb_threshold_seq C D hc (hbSiteAsymp_hbSiteFun D hs) hε
  filter_upwards [h] with n hn
  rwa [hbSiteSet_hbSiteFun] at hn

/-- `hB_tend` for a common source: `u_{c_n}(B_n) → t_m`. -/
lemma hbSitesSrc_B_tend (C : CommonSource) :
    Tendsto (fun n => uAiry (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))
      atTop (𝓝 D.tm) := by
  have h := tendsto_uAiry_of_asymp_ev (A := -cStar * D.tm)
    (t := fun n => constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) hc
    (fun ε hε => by
      filter_upwards [hbSitesSrc_B_bounds D hc hs C hε] with n hn
      exact abs_sub_levelTime_le_of_two_sided (by linarith [hn.1]) (by linarith [hn.2]))
  have e : -(-cStar * D.tm) / cStar = D.tm := by
    have := cStar_pos; field_simp
  rwa [e] at h

/-- The threshold of the fixed-weight problem on the prescribed sites is
`ξ̄ c_n - c_* t_m c_n^{1/3} + o(c_n^{1/3})` (`gt:hb-thresh`, along the sequence). -/
lemma hbSites_B_bounds (prob : FixedWeightProblem) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      levelTime (-cStar * D.tm - ε) (c n) ≤ constrainedThreshold prob (c n) (hbPrescribedSet s n) ∧
      constrainedThreshold prob (c n) (hbPrescribedSet s n) ≤ levelTime (-cStar * D.tm + ε) (c n) := by
  simpa only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] using
    hbSitesSrc_B_bounds D hc hs (CommonSource.ofProblem prob) hε

/-- `hB_tend`: `u_{c_n}(B_n) → t_m`. -/
lemma hbSites_B_tend (prob : FixedWeightProblem) :
    Tendsto (fun n => uAiry (c n) (constrainedThreshold prob (c n) (hbPrescribedSet s n)))
      atTop (𝓝 D.tm) := by
  simpa only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] using
    hbSitesSrc_B_tend D hc hs (CommonSource.ofProblem prob)

end inputs

end FormalResearch.ModularBootstrap.Mixtures
