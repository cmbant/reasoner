module

public import FormalResearch.ModularBootstrap.Mixtures.HbSrcClusters
public import FormalResearch.ModularBootstrap.Mixtures.HbSrcBridge

/-!
# Main `dsl:hb-clusters` theorem (`Theorem E'-HB`, part (a))

Fixed-weight form of `hb_clusters_src` (`Mixtures/HbSrcClusters`, common sources) via `CommonSource.ofProblem prob`
(`Mixtures/HbSrcBridge`):
* `hb_clusters` (`dsl:hb-clusters` (a)): measure-independent cluster positions `tStar k n`,
  simple/double multiplicities at every weak extremal, exact window support of every attaining
  measure, uniform normalised weight convergence to `ω k`, and uniform `dsl:hb-raw` asymptotic.

Part (a) near-optimal prescribed-site asymptotics (`hb_clusters_prescribed_raw`) and part (b)
inactivity (`hb_clusters_inactive`) live in `Duality/Primal/HbClustersExtras.lean`.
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

/-- Exact one-level HB cluster structure (`dsl:hb-clusters` (a)). -/
theorem hb_clusters (prob : FixedWeightProblem) (H : HermiteBiehlerData)
    (CD : HbClusterData H) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes H → ℕ → ℝ} (hs_pos : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 < s i n)
    (hs_tend : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1))
    (hB_tend : Tendsto (fun n => uAiry (c n) (constrainedThreshold prob (c n) (hbPrescribedSet s n)))
      atTop (𝓝 H.tm))
    (hvag : ∀ (ν_seq : ℕ → Measure ℝ),
      (∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12),
        ν_seq n = meas.ν ∧
        meas.ν (hbPrescribedSet s n ∪
          Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n)))ᶜ = 0) →
      ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ Ioo CD.a CD.b →
        Tendsto (fun n => ∫ u, g u ∂(spectralMeasure prob (c n) (ν_seq n))) atTop
          (𝓝 (∑ k : Fin CD.K, CD.ω k * g (CD.z k)))) :
    ∃ tStar : Fin CD.K → ℕ → ℝ,
      (∀ k : Fin CD.K, Tendsto (fun n => uAiry (c n) (tStar k n)) atTop (𝓝 (CD.z k)) ∧
        Tendsto (fun n => chartUT (c n) (tStar k n)) atTop (𝓝 (CD.z k))) ∧
      (∀ᶠ n in atTop,
        StrictMono (fun k => tStar k n) ∧
        (∀ k : Fin CD.K, 0 < tStar k n) ∧
        (∀ k : Fin CD.K, CD.z k = H.tm →
          tStar k n = constrainedThreshold prob (c n) (hbPrescribedSet s n)) ∧
        (∀ (k : Fin CD.K) (hmem : CD.z k ∈ H.S ∧ CD.z k ≠ H.tm),
          tStar k n = s ⟨CD.z k, hmem⟩ n)) ∧
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsWeakExtremal prob (c n) (hbPrescribedSet s n)
          (constrainedThreshold prob (c n) (hbPrescribedSet s n)) gs →
        ∀ k : Fin CD.K, gs (tStar k n) = 0 ∧
          analyticOrderNatAt (psiTilde prob (c n) gs) (chartUT (c n) (tStar k n) : ℂ) =
            if CD.z k ∈ H.S then 1 else 2) ∧
      (∀ a' b' : ℝ, CD.a < a' → a' < CD.z ⟨CD.K - 1, Nat.sub_lt CD.hK zero_lt_one⟩ →
        CD.z ⟨0, CD.hK⟩ < b' → b' < CD.b →
        ∀ᶠ n in atTop, ∀ meas : AdmissibleCrossingMeasure prob (c n / 12),
          meas.ν (hbPrescribedSet s n ∪
            Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n)))ᶜ = 0 →
          (∀ k : Fin CD.K, 0 < meas.ν {tStar k n}) ∧
          meas.ν ({t ∈ Ioi (0 : ℝ) | uAiry (c n) t ∈ Icc a' b'} \
            Set.range (fun k => tStar k n)) = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ meas : AdmissibleCrossingMeasure prob (c n / 12),
          meas.ν (hbPrescribedSet s n ∪
            Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n)))ᶜ = 0 →
          ∀ k : Fin CD.K,
            |spectralWeight prob (c n) (tStar k n) * (meas.ν {tStar k n}).toReal - CD.ω k| ≤ ε) ∧
      (let amp : ℝ := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (prob.w - 1) *
        prob.nullPoly (Real.exp (-4 * Real.pi * xiStar)) / (Real.sqrt 3 * betaTip)
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ meas : AdmissibleCrossingMeasure prob (c n / 12),
          meas.ν (hbPrescribedSet s n ∪
            Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n)))ᶜ = 0 →
          ∀ k : Fin CD.K,
            let bk := tStar k n - xiBar * c n + cStar * CD.z k * (c n) ^ ((1 : ℝ) / 3)
            |(meas.ν {tStar k n}).toReal / (amp * CD.ω k * (c n) ^ (-(1 / 6 : ℝ)) *
              Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n -
                (2 * Real.pi * CD.z k / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
                (Real.pi / xiStar) * bk)) - 1| ≤ ε) := by
  have h := hb_clusters_src (CommonSource.ofProblem prob) H CD hc hs_pos hs_tend
    (by simpa only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] using hB_tend)
    (by
      simp only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS, spectralMeasureSrc_ofProblem]
      intro ν_seq hν g hg hcs hsub
      refine hvag ν_seq ?_ g hg hcs hsub
      filter_upwards [hν] with n ⟨meas, h1, h2⟩
      exact ⟨meas.toAdmissible, h1, h2⟩)
  obtain ⟨tStar, h1, h2, h3, h4, h5, h6⟩ := h
  simp only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS, isSourceWeakExtremalOn_ofProblem,
    psiTildeSrc_ofProblem, ofProblem_w, ofProblem_ampl] at h2 h3 h4 h5 h6
  refine ⟨tStar, h1, h2, h3, fun a' b' ha hb hb' hb'' => ?_, fun ε hε => ?_, ?_⟩
  · filter_upwards [h4 a' b' ha hb hb' hb''] with n hn meas hmeas
    simpa only [spectralWeightSrc_ofProblem, spectralMeasureSrc_ofProblem,
      SourceCrossingMeasure.ofAdmissible_ν] using hn (SourceCrossingMeasure.ofAdmissible meas) hmeas
  · filter_upwards [h5 ε hε] with n hn meas hmeas k
    simpa only [spectralWeightSrc_ofProblem, spectralMeasureSrc_ofProblem,
      SourceCrossingMeasure.ofAdmissible_ν] using hn (SourceCrossingMeasure.ofAdmissible meas) hmeas k
  · intro amp ε hε
    filter_upwards [h6 ε hε] with n hn meas hmeas k
    simpa only [spectralWeightSrc_ofProblem, spectralMeasureSrc_ofProblem,
      SourceCrossingMeasure.ofAdmissible_ν] using hn (SourceCrossingMeasure.ofAdmissible meas) hmeas k

/-- info: 'FormalResearch.ModularBootstrap.FixedWeight.hb_clusters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FixedWeight.hb_clusters

end FormalResearch.ModularBootstrap.FixedWeight
