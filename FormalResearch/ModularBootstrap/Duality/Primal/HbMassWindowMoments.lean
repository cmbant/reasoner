module

public import FormalResearch.ModularBootstrap.Mixtures.HbSrcMassOffNode
public import FormalResearch.ModularBootstrap.Mixtures.HbSrcBridge

/-!
# Moment and off-node mass bounds for near-optimal crossing measures (`dsl:hb-mass`)

Moment and off-node concentration clauses of `Proposition E'-HB-M` (`dsl:hb-mass`,
`dual_spectrum_limit.tex`), fixed weight.  Each is the fixed-weight form (`CommonSource.ofProblem prob`,
`Mixtures/HbSrcBridge`) of the corresponding common-source theorem of `Mixtures/HbSrcMassWindow`,
`Mixtures/HbSrcMassOffNode`:
* `hb_mass_first_moment`: `∫_{W_{m0,n}(r)} (t - B_n)_+ dμ_n ≤ C_r η_n` at the simple node `H.tm`;
* `hb_mass_second_moment`: `∫_{W_{k,n}(r)} |t - t^*_{k,n}|^2 dμ_n ≤ C_{k,r} c_n^{1/3} η_n`
  at each double node `CD.z k ∉ H.S`;
* `hb_mass_off_node`: `μ_n(K_off) ≤ C_K η_n / c_n^{1/3}` on compact `K_off ⊆ [CD.a, CD.b] \ {z_k}`.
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

/-- First-moment bound at the simple node `H.tm` (`dsl:hb-mass`, `(t - B_n)_+` moment):
for every isolating radius `r > 0` around `H.tm`, near-optimal crossing measures `ν_n`
supported on `F_n ∪ [B_n - η_n, ∞)` satisfy
`∫_{W_{m0,n}(r)} max (t - B_n) 0 * spectralWeight prob c_n t ∂ν_n ≤ C_r η_n`. -/
theorem hb_mass_first_moment (prob : FixedWeightProblem) (H : HermiteBiehlerData)
    (CD : HbClusterData H) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes H → ℕ → ℝ} (hs_pos : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 < s i n)
    (hs_tend : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1))
    (hB_tend : Tendsto (fun n => uAiry (c n) (constrainedThreshold prob (c n) (hbPrescribedSet s n)))
      atTop (𝓝 H.tm))
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hvag_near : ∀ (ν_seq : ℕ → Measure ℝ),
      (∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12),
        ν_seq n = meas.ν ∧
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
      ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ Ioo CD.a CD.b →
        Tendsto (fun n => ∫ u, g u ∂(spectralMeasure prob (c n) (ν_seq n))) atTop
          (𝓝 (∑ k : Fin CD.K, CD.ω k * g (CD.z k))))
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < H.tm - r) (hr_b : H.tm + r < CD.b)
    (hr_sep : ∀ k : Fin CD.K, CD.z k ≠ H.tm → r < |CD.z k - H.tm|) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ᶠ n in atTop,
      ∀ meas : AdmissibleCrossingMeasure prob (c n / 12),
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
        IntegrableOn (fun t => max (t - constrainedThreshold prob (c n) (hbPrescribedSet s n)) 0 *
            spectralWeight prob (c n) t)
          {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - H.tm| ≤ r} meas.ν ∧
        ∫ t in {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - H.tm| ≤ r},
            max (t - constrainedThreshold prob (c n) (hbPrescribedSet s n)) 0 *
              spectralWeight prob (c n) t ∂meas.ν ≤ C_r * η n := by
  have h := hb_mass_first_moment_src (CommonSource.ofProblem prob) H CD hc hs_pos hs_tend
    (by simpa only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] using hB_tend)
    hη_nn hη_o
    (by
      simp only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS, spectralMeasureSrc_ofProblem]
      intro ν_seq hν g hg hcs hsub
      refine hvag_near ν_seq ?_ g hg hcs hsub
      filter_upwards [hν] with n ⟨meas, h1, h2⟩
      exact ⟨meas.toAdmissible, h1, h2⟩)
    hr_pos hr_a hr_b hr_sep
  simp only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] at h
  obtain ⟨C_r, hCr, hev⟩ := h
  refine ⟨C_r, hCr, ?_⟩
  filter_upwards [hev] with n hn meas hmeas
  simpa only [spectralWeightSrc_ofProblem, spectralMeasureSrc_ofProblem,
      SourceCrossingMeasure.ofAdmissible_ν] using hn (SourceCrossingMeasure.ofAdmissible meas) hmeas

/-- info: 'FormalResearch.ModularBootstrap.FixedWeight.hb_mass_first_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FixedWeight.hb_mass_first_moment

/-- Second-moment bound at a double node `CD.z k ∉ H.S` (`dsl:hb-mass`, `|t - t^*_{k,n}|^2` moment):
for any sequence `tStar` pinning the double zero of weak extremals near `CD.z k` and any isolating
radius `r > 0`, near-optimal crossing measures `ν_n` satisfy
`∫_{W_{k,n}(r)} (t - tStar n)^2 * spectralWeight prob c_n t ∂ν_n ≤ C_{k,r} c_n^{1/3} η_n`. -/
theorem hb_mass_second_moment (prob : FixedWeightProblem) (H : HermiteBiehlerData)
    (CD : HbClusterData H) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes H → ℕ → ℝ} (hs_pos : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 < s i n)
    (hs_tend : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1))
    (hB_tend : Tendsto (fun n => uAiry (c n) (constrainedThreshold prob (c n) (hbPrescribedSet s n)))
      atTop (𝓝 H.tm))
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hvag_near : ∀ (ν_seq : ℕ → Measure ℝ),
      (∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12),
        ν_seq n = meas.ν ∧
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
      ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ Ioo CD.a CD.b →
        Tendsto (fun n => ∫ u, g u ∂(spectralMeasure prob (c n) (ν_seq n))) atTop
          (𝓝 (∑ k : Fin CD.K, CD.ω k * g (CD.z k))))
    (k : Fin CD.K) (hkS : CD.z k ∉ H.S)
    {tStar : ℕ → ℝ} (htStar_tend : Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)))
    (htStar_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsWeakExtremal prob (c n) (hbPrescribedSet s n)
        (constrainedThreshold prob (c n) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTilde prob (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|) :
    ∃ C_kr : ℝ, 0 < C_kr ∧ ∀ᶠ n in atTop,
      ∀ meas : AdmissibleCrossingMeasure prob (c n / 12),
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
        IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeight prob (c n) t)
          {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - CD.z k| ≤ r} meas.ν ∧
        ∫ t in {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - CD.z k| ≤ r},
            (t - tStar n) ^ 2 * spectralWeight prob (c n) t ∂meas.ν ≤
          C_kr * (c n) ^ ((1 : ℝ) / 3) * η n := by
  have h := hb_mass_second_moment_src (CommonSource.ofProblem prob) H CD hc hs_pos hs_tend
    (by simpa only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] using hB_tend)
    hη_nn hη_o
    (by
      simp only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS, spectralMeasureSrc_ofProblem]
      intro ν_seq hν g hg hcs hsub
      refine hvag_near ν_seq ?_ g hg hcs hsub
      filter_upwards [hν] with n ⟨meas, h1, h2⟩
      exact ⟨meas.toAdmissible, h1, h2⟩)
    k hkS htStar_tend
    (by simpa only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS,
      isSourceWeakExtremalOn_ofProblem, psiTildeSrc_ofProblem] using htStar_zero)
    hr_pos hr_a hr_b hr_sep
  simp only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] at h
  obtain ⟨C_kr, hCkr, hev⟩ := h
  refine ⟨C_kr, hCkr, ?_⟩
  filter_upwards [hev] with n hn meas hmeas
  simpa only [spectralWeightSrc_ofProblem, spectralMeasureSrc_ofProblem,
      SourceCrossingMeasure.ofAdmissible_ν] using hn (SourceCrossingMeasure.ofAdmissible meas) hmeas

/-- info: 'FormalResearch.ModularBootstrap.FixedWeight.hb_mass_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FixedWeight.hb_mass_second_moment

/-- Off-node compact normalised mass bound (`dsl:hb-mass`, third clause):
for any compact set `K_off ⊆ [CD.a, CD.b]` avoiding all limit nodes `{CD.z k}`,
near-optimal crossing measures `ν_n` satisfy
`spectralMeasure prob c_n ν_n K_off ≤ C_K η_n / c_n^{1/3}`. -/
theorem hb_mass_off_node (prob : FixedWeightProblem) (H : HermiteBiehlerData)
    (CD : HbClusterData H) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes H → ℕ → ℝ} (hs_pos : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 < s i n)
    (hs_tend : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1))
    (hB_tend : Tendsto (fun n => uAiry (c n) (constrainedThreshold prob (c n) (hbPrescribedSet s n)))
      atTop (𝓝 H.tm))
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hvag_near : ∀ (ν_seq : ℕ → Measure ℝ),
      (∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12),
        ν_seq n = meas.ν ∧
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
      ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ Ioo CD.a CD.b →
        Tendsto (fun n => ∫ u, g u ∂(spectralMeasure prob (c n) (ν_seq n))) atTop
          (𝓝 (∑ k : Fin CD.K, CD.ω k * g (CD.z k))))
    {K_off : Set ℝ} (hK_comp : IsCompact K_off) (hK_sub : K_off ⊆ Icc CD.a CD.b)
    (hK_disj : ∀ k : Fin CD.K, CD.z k ∉ K_off) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ᶠ n in atTop,
      ∀ meas : AdmissibleCrossingMeasure prob (c n / 12),
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
        spectralMeasure prob (c n) meas.ν K_off < ⊤ ∧
        (spectralMeasure prob (c n) meas.ν K_off).toReal ≤ C_K * η n / (c n) ^ ((1 : ℝ) / 3) := by
  have h := hb_mass_off_node_src (CommonSource.ofProblem prob) H CD hc hs_pos hs_tend
    (by simpa only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] using hB_tend)
    hη_nn hη_o
    (by
      simp only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS, spectralMeasureSrc_ofProblem]
      intro ν_seq hν g hg hcs hsub
      refine hvag_near ν_seq ?_ g hg hcs hsub
      filter_upwards [hν] with n ⟨meas, h1, h2⟩
      exact ⟨meas.toAdmissible, h1, h2⟩)
    hK_comp hK_sub hK_disj
  simp only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] at h
  obtain ⟨C_K, hCK, hev⟩ := h
  refine ⟨C_K, hCK, ?_⟩
  filter_upwards [hev] with n hn meas hmeas
  simpa only [spectralWeightSrc_ofProblem, spectralMeasureSrc_ofProblem,
      SourceCrossingMeasure.ofAdmissible_ν] using hn (SourceCrossingMeasure.ofAdmissible meas) hmeas

/-- info: 'FormalResearch.ModularBootstrap.FixedWeight.hb_mass_off_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FixedWeight.hb_mass_off_node

end FormalResearch.ModularBootstrap.FixedWeight
