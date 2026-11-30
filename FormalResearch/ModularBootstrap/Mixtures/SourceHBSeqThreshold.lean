module

public import FormalResearch.ModularBootstrap.Mixtures.SourceHBLower

/-!
# `pmix:rigidity`(c) threshold along sequences of charges (`gt:hb`, `dsl:hb-clusters` input)

`src_hb_threshold` is stated for a site family `F` indexed by the real charge.  The cluster and mass
theorems of `Duality/Primal/HbClusters*` are stated along a sequence `c_n → ∞` with sites `s_{z,n}` that
may repeat a charge with different offsets.  `src_hb_threshold_seq` is the same threshold statement along
such a sequence (`CommonSource`, prescribed sites `ξ̄ c_n - c_* z c_n^{1/3} + o(c_n^{1/3})`), derived from the
real-parameter version: a failing subsequence is thinned to one with strictly increasing charges, where the
sites define an `HBSiteFamily`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.TwoLevel

/-- Sites along a charge sequence `c_n`: `s_n z = ξ̄ c_n - c_* z c_n^{1/3} + o(c_n^{1/3})`. -/
def HBSiteAsymp (D : ShellHBData) (c : ℕ → ℝ) (s : ℕ → ℝ → ℝ) : Prop :=
  ∀ z ∈ D.S, z ≠ D.tm → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    |s n z - levelTime (-cStar * z) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3)

/-- A strictly increasing charge sequence with sites `s_n` gives a site family with
`F.s (c_n) = s_n`. -/
lemma exists_siteFamily_of_strictMono (D : ShellHBData) {c : ℕ → ℝ} (hc : StrictMono c) {s : ℕ → ℝ → ℝ} (hs : HBSiteAsymp D c s) :
    ∃ F : HBSiteFamily D, ∀ n, F.s (c n) = s n := by
  classical
  let f : ℝ → ℝ → ℝ := fun r z =>
    if h : ∃ k, c k = r then s h.choose z else levelTime (-cStar * z) r
  have hf : ∀ n, f (c n) = s n := fun n => by
    have h : ∃ k, c k = c n := ⟨n, rfl⟩
    have hk : h.choose = n := hc.injective h.choose_spec
    funext z
    simp only [f, h, dite_true, hk]
  refine ⟨⟨f, fun z hz hzt ε hε => ?_⟩, hf⟩
  have hev := hs z hz hzt ε hε
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hfin : ∀ᶠ r : ℝ in atTop, ∀ k < N, c k < r := by
    have := (eventually_all_finset (Finset.range N)).2 fun k _ => eventually_gt_atTop (c k)
    filter_upwards [this] with r hr k hk using hr k (Finset.mem_range.2 hk)
  filter_upwards [hfin, eventually_ge_atTop (0 : ℝ)] with r hr h0
  by_cases h : ∃ k, c k = r
  · obtain ⟨k, rfl⟩ := h
    have hkN : N ≤ k := by
      by_contra hlt
      exact lt_irrefl _ (hr k (not_le.mp hlt))
    rw [hf k]
    exact hN k hkN
  · simp only [f, h, dite_false, sub_self, abs_zero]
    exact mul_nonneg hε.le (Real.rpow_nonneg h0 _)

/-- **Threshold along a sequence** (`pmix:rigidity`(c), `CommonSource`): for charges `c_n → ∞` and prescribed sites
with `o(c_n^{1/3})` offsets from the levels, the maximal terminal threshold
`B_n = T(c_n; sites)` satisfies `B_n = ξ̄ c_n - c_* t_m c_n^{1/3} + o(c_n^{1/3})`. -/
theorem src_hb_threshold_seq (C : CommonSource) (D : ShellHBData) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {s : ℕ → ℝ → ℝ} (hs : HBSiteAsymp D c s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      levelTime (-cStar * D.tm - ε) (c n) ≤ constrainedThresholdS C.src (c n) (hbSiteSet D (s n)) ∧
      constrainedThresholdS C.src (c n) (hbSiteSet D (s n)) ≤ levelTime (-cStar * D.tm + ε) (c n) := by
  by_contra hcon
  have hfreq := Filter.not_eventually.1 hcon
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hc1 : Tendsto (c ∘ φ) atTop atTop := hc.comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, hψc⟩ := Filter.strictMono_subseq_of_tendsto_atTop hc1
  set χ : ℕ → ℕ := φ ∘ ψ with hχ
  have hχt : Tendsto χ atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hcχ : StrictMono (c ∘ χ) := hψc
  have hcχt : Tendsto (c ∘ χ) atTop atTop := hc.comp hχt
  have hsχ : HBSiteAsymp D (c ∘ χ) (fun k => s (χ k)) := fun z hz hzt e he =>
    hχt.eventually (hs z hz hzt e he)
  obtain ⟨F, hF⟩ := exists_siteFamily_of_strictMono D hcχ hsχ
  have hth := (hcχt.eventually (src_hb_threshold C D F hε))
  obtain ⟨k, hk⟩ := (hth.and (eventually_ge_atTop 0)).exists
  have hBk : F.B C (c (χ k)) = constrainedThresholdS C.src (c (χ k)) (hbSiteSet D (s (χ k))) := by
    unfold HBSiteFamily.B
    have := hF k
    simp only [Function.comp_apply] at this
    rw [this]
  have hbad := hφP (ψ k)
  have hk1 : _ ∧ _ := hk.1
  simp only [Function.comp_apply] at hk1
  rw [hBk] at hk1
  exact hbad hk1

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_hb_threshold_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_hb_threshold_seq

end FormalResearch.ModularBootstrap.Mixtures
