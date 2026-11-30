module

public import FormalResearch.ModularBootstrap.Mixtures.HbSrcExtras
public import FormalResearch.ModularBootstrap.Mixtures.HbSrcBridge

/-!
# Near-optimal prescribed-site raw masses and inactive windows (`dsl:hb-clusters` (a)–(b))

Fixed-weight forms of the clauses of `Mixtures/HbSrcExtras` (common sources), obtained by
`CommonSource.ofProblem prob` (`Mixtures/HbSrcBridge`):
* `hb_clusters_prescribed_raw`: the `dsl:hb-raw` asymptotic at every prescribed site `s i n` for
  near-optimal crossing measures on `F_n ∪ [τ_n, ∞)` with `τ_n ≥ B_n - η_n`, `η_n = o(c_n^{1/3})`;
* `hb_clusters_inactive` (`dsl:hb-clusters` (b)): additional compact allowed sets `E_n` whose Airy
  images lie in a fixed compact subset of `{u : (normProfile H.G u).re > 0}` are inactive for large `n`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.FixedWeight

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ArgPrinciple
  FormalResearch.ModularBootstrap.Mixtures

/-- **Theorem E'-HB (`dsl:hb-clusters` (a)), near-optimal prescribed sites**: raw mass asymptotic
at every prescribed node `s i n` (`i ∈ H.S \ {H.tm}`), uniformly over crossing measures on
`F_n ∪ [τ_n, ∞)` when `τ_n ≥ B_n - η_n` with `0 ≤ η_n = o(c_n^{1/3})`. -/
theorem hb_clusters_prescribed_raw (prob : FixedWeightProblem) (H : HermiteBiehlerData)
    (CD : HbClusterData H) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes H → ℕ → ℝ} (hs_pos : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 < s i n)
    (hs_tend : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1))
    (hB_tend : Tendsto (fun n => uAiry (c n) (constrainedThreshold prob (c n) (hbPrescribedSet s n)))
      atTop (𝓝 H.tm))
    {τ η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hτ_lb : ∀ᶠ n in atTop, constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n ≤ τ n)
    (hvag_near : ∀ (ν_seq : ℕ → Measure ℝ),
      (∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12),
        ν_seq n = meas.ν ∧
        meas.ν (hbPrescribedSet s n ∪
          Ici (min (τ n) (constrainedThreshold prob (c n) (hbPrescribedSet s n))))ᶜ = 0) →
      ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ Ioo CD.a CD.b →
        Tendsto (fun n => ∫ u, g u ∂(spectralMeasure prob (c n) (ν_seq n))) atTop
          (𝓝 (∑ k : Fin CD.K, CD.ω k * g (CD.z k)))) :
    let amp : ℝ := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (prob.w - 1) *
      prob.nullPoly (Real.exp (-4 * Real.pi * xiStar)) / (Real.sqrt 3 * betaTip)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ meas : AdmissibleCrossingMeasure prob (c n / 12),
        meas.ν (hbPrescribedSet s n ∪ Ici (τ n))ᶜ = 0 →
        ∀ (i : HbNodes H) (k : Fin CD.K), CD.z k = i.1 →
          let bi := s i n - xiBar * c n + cStar * i.1 * (c n) ^ ((1 : ℝ) / 3)
          |(meas.ν {s i n}).toReal / (amp * CD.ω k * (c n) ^ (-(1 / 6 : ℝ)) *
            Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n -
              (2 * Real.pi * i.1 / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
              (Real.pi / xiStar) * bi)) - 1| ≤ ε := by
  have h := hb_clusters_prescribed_raw_src (CommonSource.ofProblem prob) H CD hc hs_pos hs_tend
    (by simpa only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] using hB_tend)
    (τ := τ) (η := η) hη_nn hη_o
    (by simpa only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] using hτ_lb)
    (by
      simp only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS, spectralMeasureSrc_ofProblem]
      intro ν_seq hν g hg hcs hsub
      refine hvag_near ν_seq ?_ g hg hcs hsub
      filter_upwards [hν] with n ⟨meas, h1, h2⟩
      exact ⟨meas.toAdmissible, h1, h2⟩)
  intro amp ε hε
  have h' := h ε hε
  simp only [CommonSource.ofProblem_src, ofProblem_w, ofProblem_ampl] at h'
  filter_upwards [h'] with n hn meas hmeas i k hik
  exact hn (SourceCrossingMeasure.ofAdmissible meas) hmeas i k hik

/-- info: 'FormalResearch.ModularBootstrap.FixedWeight.hb_clusters_prescribed_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FixedWeight.hb_clusters_prescribed_raw

/-- **Theorem E'-HB (`dsl:hb-clusters` (b))**: additional compact sets `E_n ⊂ (0, ∞)` whose
Airy images stay inside a fixed compact subset `K_E ⊆ {u : (normProfile H.G u).re > 0}`
(in particular `K_E ⊆ {u > H.tm : G_N(u) > 0}`) are inactive for large `n`: the threshold on
`F_n ∪ E_n ∪ [τ, ∞)` remains `B_n`, and every attaining measure gives `E_n` zero mass. -/
theorem hb_clusters_inactive (prob : FixedWeightProblem) (H : HermiteBiehlerData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes H → ℕ → ℝ} (hs_pos : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 < s i n)
    (hs_tend : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1))
    (hB_tend : Tendsto (fun n => uAiry (c n) (constrainedThreshold prob (c n) (hbPrescribedSet s n)))
      atTop (𝓝 H.tm))
    {K_E : Set ℝ} (hKE_comp : IsCompact K_E)
    (hKE_pos : ∀ u ∈ K_E, 0 < (normProfile H.G (u : ℂ)).re)
    {E : ℕ → Set ℝ} (hE_comp : ∀ᶠ n in atTop, IsCompact (E n))
    (hE_pos : ∀ᶠ n in atTop, E n ⊆ Ioi 0)
    (hE_img : ∀ᶠ n in atTop, ∀ t ∈ E n, uAiry (c n) t ∈ K_E) :
    ∀ᶠ n in atTop,
      constrainedThreshold prob (c n) (hbPrescribedSet s n ∪ E n) =
        constrainedThreshold prob (c n) (hbPrescribedSet s n) ∧
      ∀ meas : AdmissibleCrossingMeasure prob (c n / 12),
        meas.ν ((hbPrescribedSet s n ∪ E n) ∪
          Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n)))ᶜ = 0 →
        meas.ν (E n) = 0 := by
  have h := hb_clusters_inactive_src (CommonSource.ofProblem prob) H hc hs_pos hs_tend
    (by simpa only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] using hB_tend)
    hKE_comp hKE_pos hE_comp hE_pos hE_img
  simp only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] at h
  filter_upwards [h] with n hn
  exact ⟨hn.1, fun meas hmeas => hn.2 (SourceCrossingMeasure.ofAdmissible meas) hmeas⟩

/-- info: 'FormalResearch.ModularBootstrap.FixedWeight.hb_clusters_inactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FixedWeight.hb_clusters_inactive

end FormalResearch.ModularBootstrap.FixedWeight
