module

public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassNearBase
public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassNearTerminal
public import FormalResearch.ModularBootstrap.Mixtures.HbSrcBridge
public import FormalResearch.ModularBootstrap.Mixtures.CommonSourceProblem

/-!
# Near-raw masses at double nodes (`dsl:hb-near-raw`, `k > m_0`, fixed weight)

Double-node case of the clause `dsl:hb-near-raw` on the fixed window `W_{k,n} = {t > 0 : |u_n(t) - z_k| < r}`:
with `D_{k,n} = sup_W |t - t*|` and `q_{k,n} = sup_W π/√(3t/n)`, the raw mass satisfies
`ν_n(W_{k,n}) / (2π V(c/12, t*) J(t*)) → ω_k`. The window helpers are in `HBRawMassNearBase`, the terminal
case in `HBRawMassNearTerminal`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ArgPrinciple


/-- **`dsl:hb-near-raw`, double node** (`k > m_0`, `z_k ∉ D.S`, common source, every strict Hermite-Biehler level).
With the double-zero positions `t*_{k,n}` (the common cluster positions, given through `htStar_zero`), `0 ≤ η_n`,
`η_n = o(n^{-1/3})` (i.e. `n^{1/3} η_n → 0`) and `n^{1/3} η_n e^{q D}/D² → 0`, where `D = sup_W |t - t*|` and
`q = sup_W π/√(3t/n)` over the fixed window `W = {|u_n - z_k| < r}`, the raw mass satisfies
`ν_n(W) / (2π V(c/12, t*) J(t*)) → ω_k`. The suprema are finite eventually (proved). -/
theorem gt_hb_near_raw_double_src (C : CommonSource) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η tStar : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hpow : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n) atTop (𝓝 0))
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    (htStar_tend : Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)))
    (htStar_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet s n)
        (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc C.src (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (hnear : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) (CD.z k) r *
        nearD (c n) (CD.z k) r (tStar n)) / (nearD (c n) (CD.z k) r (tStar n)) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
      (2 * Real.pi * C.src.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
      atTop (𝓝 (CD.ω k)) := by
  have hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    have hcr : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
    have h1 := hpow.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hcr)
    refine h1.congr' ?_
    filter_upwards [hc.eventually_gt_atTop 0] with n hn
    have hpos : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn _
    simp only [Function.comp]
    field_simp
  have hTpos : ∀ᶠ n in atTop, 0 < tStar n := eventually_pos_of_uAiry_tendsto hc htStar_tend
  have hTclose : ∀ᶠ n in atTop, |uAiry (c n) (tStar n) - CD.z k| < r := by
    have := htStar_tend.eventually (Metric.ball_mem_nhds (CD.z k) hr_pos)
    filter_upwards [this] with n hn
    rw [Real.dist_eq] at hn
    exact hn
  have hTW : ∀ᶠ n in atTop, tStar n ∈ shrinkW (c n) (CD.z k) r := by
    filter_upwards [hTpos, hTclose] with n h1 h2
    have h3 := abs_sub_lt_iff.mp h2
    exact ⟨h1, by linarith [h3.1], by linarith [h3.2]⟩
  obtain ⟨c₁, hc₁, hfacts⟩ := shrinkW_sup_facts (CD.z k) r hr_pos.le
  obtain ⟨c₂, hQle⟩ := nearQ_le_two_pi (CD.z k) r hr_pos.le
  have hloc := hb_locFin_eventually C D hc hs hη_o ν hν
  have hwin := hb_window_mass_tendsto C D hc hs K hK ha_lo ha_hi hb CD hCD hη_o ν hν k hr_pos
    hr_a hr_b hr_sep
  have hcs : ∀ᶠ n in atTop, 0 < c n ∧ 12 * C.a₀ ≤ c n := by
    filter_upwards [hc.eventually_gt_atTop 0, hc.eventually_ge_atTop (12 * C.a₀)]
      with n h1 h2
    exact ⟨h1, by linarith⟩
  have hA_tend : Tendsto (fun n => ∫ t in shrinkW (c n) (CD.z k) r,
      spectralWeightSrc C.src (c n) t ∂(ν n)) atTop (𝓝 (CD.ω k)) := by
    refine hwin.congr' ?_
    filter_upwards [hcs] with n hn
    exact spectralMeasureSrc_toReal_eq_setIntegral C hn.1 hn.2 (ν n) measurableSet_Ioo
  obtain ⟨C_kr, hCkr, hmomC⟩ := gt_hb_mass_second_moment_src C D hc hs K hK ha_lo ha_hi hb CD
    hCD hη_nn hη_o k hkS htStar_tend htStar_zero hr_pos hr_a hr_b hr_sep
  have hfin : ∀ᶠ n in atTop, ν n (shrinkW (c n) (CD.z k) r) < ⊤ := by
    filter_upwards [hν, hc.eventually_ge_atTop c₁, hTW] with n ⟨meas, hνn, _⟩ hcn hTn
    obtain ⟨_, _, hDm, _, _, _, _⟩ := hfacts hcn hTn
    rw [hνn]
    refine lt_of_le_of_lt (measure_mono ?_) (measure_Icc_lt_top_src meas
      (tStar n + nearD (c n) (CD.z k) r (tStar n)))
    intro t ht
    have h1 := (abs_le.mp (hDm t ht)).2
    exact ⟨le_of_lt ht.1, by linarith⟩
  -- the error terms
  let Dn : ℕ → ℝ := fun n => nearD (c n) (CD.z k) r (tStar n)
  let Qn : ℕ → ℝ := fun n => nearQ (c n) (CD.z k) r
  let Q2 : ℕ → ℝ := fun n => Real.exp (Qn n * Dn n) / (Dn n) ^ 2
  let M1 : ℕ → ℝ := fun n => ∫ t in shrinkW (c n) (CD.z k) r,
    |t - tStar n| * spectralWeightSrc C.src (c n) t ∂(ν n)
  let M2 : ℕ → ℝ := fun n => ∫ t in shrinkW (c n) (CD.z k) r,
    (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t ∂(ν n)
  have hM2_nn : ∀ᶠ n in atTop, 0 ≤ M2 n := by
    filter_upwards [hcs] with n hcn
    refine setIntegral_nonneg (measurableSet_shrinkW _ _ _) ?_
    intro t ht
    exact mul_nonneg (sq_nonneg _) (spectralWeightSrc_pos hcn.1 hcn.2 ht.1).le
  have hM2_le : ∀ᶠ n in atTop, M2 n ≤ C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n) := by
    filter_upwards [hmomC, hν, hcs] with n hm ⟨meas, hνn, hcov⟩ hcn
    obtain ⟨hint, hle⟩ := hm meas hcov
    have hint' : IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t)
        (shrinkWc (c n) (CD.z k) r) (ν n) := by
      rw [hνn]; exact hint
    have h1 : M2 n ≤ ∫ t in shrinkWc (c n) (CD.z k) r,
        (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t ∂(ν n) := by
      refine setIntegral_mono_set hint' ?_ (ae_of_all _ fun t ht => shrinkW_subset_shrinkWc _ _ _ ht)
      exact (ae_restrict_mem (measurableSet_shrinkWc _ _ _)).mono fun t ht =>
        mul_nonneg (sq_nonneg _) (spectralWeightSrc_pos hcn.1 hcn.2 ht.1).le
    have h2 : ∫ t in shrinkWc (c n) (CD.z k) r,
        (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t ∂(ν n) ≤
        C_kr * (c n) ^ ((1 : ℝ) / 3) * η n := by
      rw [hνn]; exact hle
    have h3 : C_kr * (c n) ^ ((1 : ℝ) / 3) * η n = C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n) := by ring
    linarith
  have hM2_tend : Tendsto M2 atTop (𝓝 0) := by
    refine squeeze_zero' hM2_nn hM2_le ?_
    simpa using hpow.const_mul C_kr
  have hM1_nn : ∀ᶠ n in atTop, 0 ≤ M1 n := by
    filter_upwards [hcs] with n hcn
    refine setIntegral_nonneg (measurableSet_shrinkW _ _ _) ?_
    intro t ht
    exact mul_nonneg (abs_nonneg _) (spectralWeightSrc_pos hcn.1 hcn.2 ht.1).le
  have hamgm : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      M1 n ≤ δ / 2 * (∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc C.src (c n) t ∂(ν n)) +
        M2 n / (2 * δ) := by
    intro δ hδ
    filter_upwards [hcs, hloc, hc.eventually_ge_atTop c₁, hTW, hmomC, hν] with n hcn hl hc1n hTWn hm hν_n
    have := hl
    obtain ⟨meas, hνn, hcov⟩ := hν_n
    obtain ⟨hint, _⟩ := hm meas hcov
    have hint2 : IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t)
        (shrinkWc (c n) (CD.z k) r) (ν n) := by
      rw [hνn]; exact hint
    have hD := (hfacts hc1n hTWn).2.2.1
    obtain ⟨hpc1, hpc2, hpc3⟩ := window_integrable_pieces C hcn.1 hcn.2 hr_pos hD hint2
    have hw_nn : ∀ t ∈ shrinkW (c n) (CD.z k) r, 0 ≤ spectralWeightSrc C.src (c n) t :=
      fun t ht => (spectralWeightSrc_pos hcn.1 hcn.2 ht.1).le
    have key := amgm_set_integral (μ := ν n) (measurableSet_shrinkW _ _ _) (T := tStar n) hδ hw_nn
      hpc1 hpc3 hpc2
    have e : M2 n / (2 * δ) = 1 / (2 * δ) * M2 n := by ring
    rw [e]
    exact key
  have hM1_tend : Tendsto M1 atTop (𝓝 0) :=
    tendsto_zero_of_amgm (A := fun n => ∫ t in shrinkW (c n) (CD.z k) r,
      spectralWeightSrc C.src (c n) t ∂(ν n)) hA_tend hM2_tend hM1_nn hamgm
  let f : ℕ → ℝ := fun n => Qn n * M1 n + Q2 n * M2 n
  have hQ_nn : ∀ᶠ n in atTop, 0 ≤ Qn n := by
    filter_upwards [hc.eventually_ge_atTop c₁, hTW] with n hcn hTn
    exact (hfacts hcn hTn).2.2.2.2.2.1
  have hf_nn : ∀ᶠ n in atTop, 0 ≤ f n := by
    filter_upwards [hQ_nn, hM1_nn, hM2_nn] with n hq hm1 hm2
    exact add_nonneg (mul_nonneg hq hm1) (mul_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _)) hm2)
  have hf_le : ∀ᶠ n in atTop, f n ≤ 2 * Real.pi / xiStar * M1 n +
      C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (Qn n * Dn n) / (Dn n) ^ 2) := by
    filter_upwards [hQ_nn, hM1_nn, hM2_le, hc.eventually_ge_atTop c₂, hTW] with n hq hm1 hm2 hcn hTn
    have hqle : Qn n ≤ 2 * Real.pi / xiStar := hQle hcn hTn
    have hQ2 : 0 ≤ Q2 n := div_nonneg (Real.exp_pos _).le (sq_nonneg _)
    calc f n = Qn n * M1 n + Q2 n * M2 n := rfl
      _ ≤ 2 * Real.pi / xiStar * M1 n + Q2 n * (C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n)) :=
          add_le_add (mul_le_mul_of_nonneg_right hqle hm1)
            (mul_le_mul_of_nonneg_left hm2 hQ2)
      _ = 2 * Real.pi / xiStar * M1 n +
          C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (Qn n * Dn n) / (Dn n) ^ 2) := by
          simp only [Q2]; ring
  have hf_tend : Tendsto f atTop (𝓝 0) := by
    refine squeeze_zero' hf_nn hf_le ?_
    have h := (hM1_tend.const_mul (2 * Real.pi / xiStar)).add (hnear.const_mul C_kr)
    simpa using h
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |(ν n (shrinkW (c n) (CD.z k) r)).toReal *
          spectralWeightSrc C.src (c n) (tStar n) -
        ∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc C.src (c n) t ∂(ν n)| ≤
        ε * (∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc C.src (c n) t ∂(ν n)) +
          (ε + 1) * f n := by
    intro ε hε
    obtain ⟨c₀, hc₀, H⟩ := sw_diff_le_window_quad C (M := |CD.z k| + r) (by positivity) hε
    filter_upwards [hc.eventually_ge_atTop (max c₀ c₁), hcs, hloc, hfin, hTW, hν, hTpos, hmomC]
      with n hcn hcs_n hl hfin_n hTW_n hν_n hTp hm_n
    have := hl
    obtain ⟨meas, hνn, hcov⟩ := hν_n
    obtain ⟨hint, _⟩ := hm_n meas hcov
    have hint2 : IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t)
        (shrinkWc (c n) (CD.z k) r) (ν n) := by
      rw [hνn]; exact hint
    have hc0 : c₀ ≤ c n := le_trans (le_max_left _ _) hcn
    have hc1 : c₁ ≤ c n := le_trans (le_max_right _ _) hcn
    obtain ⟨_, _, hDm, hQm, _, hQ0, hQT⟩ := hfacts hc1 hTW_n
    obtain ⟨hpc1, hpc2, hpc3⟩ := window_integrable_pieces C hcs_n.1 hcs_n.2 hr_pos hDm hint2
    have hpt : ∀ t ∈ shrinkW (c n) (CD.z k) r,
        |spectralWeightSrc C.src (c n) (tStar n) - spectralWeightSrc C.src (c n) t| ≤
          (ε + (ε + 1) * (Qn n * |t - tStar n| + Q2 n * (t - tStar n) ^ 2)) *
            spectralWeightSrc C.src (c n) t := fun t ht =>
      H hc0 ht.1 hTp (abs_uAiry_le_of_mem ht) (abs_uAiry_le_of_mem hTW_n) (hDm t ht) hQ0
        (hQm t ht) hQT
    have hconst : (ν n (shrinkW (c n) (CD.z k) r)).toReal * spectralWeightSrc C.src (c n) (tStar n) =
        ∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc C.src (c n) (tStar n) ∂(ν n) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def]
    have hdiff : (ν n (shrinkW (c n) (CD.z k) r)).toReal * spectralWeightSrc C.src (c n) (tStar n) -
        ∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc C.src (c n) t ∂(ν n) =
        ∫ t in shrinkW (c n) (CD.z k) r,
          (spectralWeightSrc C.src (c n) (tStar n) - spectralWeightSrc C.src (c n) t) ∂(ν n) := by
      rw [hconst, integral_sub (integrableOn_const (hfin_n).ne) hpc1]
    have hgeq : (fun t => (ε + (ε + 1) * (Qn n * |t - tStar n| + Q2 n * (t - tStar n) ^ 2)) *
        spectralWeightSrc C.src (c n) t) = fun t => ε * spectralWeightSrc C.src (c n) t +
          ((ε + 1) * Qn n) * (|t - tStar n| * spectralWeightSrc C.src (c n) t) +
          ((ε + 1) * Q2 n) * ((t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t) :=
      funext fun t => by ring
    have hg_int : IntegrableOn (fun t => (ε + (ε + 1) * (Qn n * |t - tStar n| +
        Q2 n * (t - tStar n) ^ 2)) * spectralWeightSrc C.src (c n) t)
        (shrinkW (c n) (CD.z k) r) (ν n) := by
      rw [hgeq]
      exact (((hpc1.const_mul ε).add (hpc2.const_mul _))).add (hpc3.const_mul _)
    have hbound1 : |∫ t in shrinkW (c n) (CD.z k) r,
        (spectralWeightSrc C.src (c n) (tStar n) - spectralWeightSrc C.src (c n) t) ∂(ν n)| ≤
        ∫ t in shrinkW (c n) (CD.z k) r, (ε + (ε + 1) * (Qn n * |t - tStar n| +
          Q2 n * (t - tStar n) ^ 2)) * spectralWeightSrc C.src (c n) t ∂(ν n) := by
      have := norm_integral_le_of_norm_le hg_int
        ((ae_restrict_mem (measurableSet_shrinkW _ _ _)).mono fun t ht => by
          rw [Real.norm_eq_abs]
          exact hpt t ht)
      simpa only [Real.norm_eq_abs] using this
    have hsplit : ∫ t in shrinkW (c n) (CD.z k) r, (ε + (ε + 1) * (Qn n * |t - tStar n| +
          Q2 n * (t - tStar n) ^ 2)) * spectralWeightSrc C.src (c n) t ∂(ν n) =
        ε * (∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc C.src (c n) t ∂(ν n)) +
          (ε + 1) * f n := by
      rw [hgeq, integral_add, integral_add, integral_const_mul, integral_const_mul,
        integral_const_mul]
      · simp only [f, Qn, Q2, M1, M2, Dn]
        ring
      all_goals first
        | exact hpc1.const_mul ε
        | exact hpc2.const_mul _
        | exact hpc3.const_mul _
        | exact (hpc1.const_mul ε).add (hpc2.const_mul _)
    rw [hdiff]
    calc |∫ t in shrinkW (c n) (CD.z k) r, (spectralWeightSrc C.src (c n) (tStar n) -
          spectralWeightSrc C.src (c n) t) ∂(ν n)|
        ≤ _ := hbound1
      _ = _ := hsplit
  have hmain := tendsto_of_ratio_bound_f
    (A := fun n => ∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc C.src (c n) t ∂(ν n))
    (B := fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal *
      spectralWeightSrc C.src (c n) (tStar n))
    (f := f) hA_tend hf_tend hbound
  refine hmain.congr' (Eventually.of_forall fun n => ?_)
  unfold spectralWeightSrc
  rw [mul_one_div]


/-- **`dsl:hb-near-raw` at a double node, with the cluster positions** (`k > m_0`, `z_k ∉ D.S`, common source, every
strict level). The positions `t*_{k,n}` are those of `gt_hb_clusters_src` (taken as an existential, not a
hypothesis). The rate hypothesis `hnear` is quantified over all double-zero position sequences `t*` of the window; these
coincide eventually with the cluster positions, so the hypothesis covers them. -/
theorem gt_hb_near_raw_double_nonS_src (C : CommonSource) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hpow : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n) atTop (𝓝 0))
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (hnear : ∀ tStar : ℕ → ℝ, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) →
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet s n)
          (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) gs →
        gs (tStar n) = 0 ∧
        analyticOrderNatAt (psiTildeSrc C.src (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2) →
      Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) (CD.z k) r *
        nearD (c n) (CD.z k) r (tStar n)) / (nearD (c n) (CD.z k) r (tStar n)) ^ 2) atTop (𝓝 0)) :
    ∃ tStar : ℕ → ℝ, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) ∧
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet s n)
          (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) gs →
        gs (tStar n) = 0 ∧
        analyticOrderNatAt (psiTildeSrc C.src (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2) ∧
      Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
        (2 * Real.pi * C.src.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
        atTop (𝓝 (CD.ω k)) := by
  obtain ⟨tS, hA, -, hC, -, -, -⟩ :=
    gt_hb_clusters_src C D hc hs K hK ha_lo ha_hi hb CD hCD
  have hzero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet s n)
        (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) gs →
      gs (tS k n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc C.src (c n) gs) (chartUT (c n) (tS k n) : ℂ) = 2 := by
    filter_upwards [hC] with n hn gs hgs
    have := hn gs hgs k
    rw [ite_eq_right hkS] at this
    exact this
  have hend : Tendsto (fun n => uAiry (c n) (tS k n)) atTop (𝓝 (CD.z k)) := (hA k).1
  have hrate := hnear (fun n => tS k n) hend hzero
  have hlim := gt_hb_near_raw_double_src C D hc hs K hK ha_lo ha_hi hb CD hCD hη_nn hpow k hkS
    (tStar := fun n => tS k n) hend hzero hr_pos hr_a hr_b hr_sep ν hν hrate
  exact ⟨fun n => tS k n, hend, hzero, hlim⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_double_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_double_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_double_nonS_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_double_nonS_src

/-! ### Fixed-weight forms (the `CommonSource.ofProblem` cases) -/

/-- **`dsl:hb-near-raw` at a double node, fixed weight**: the common-source headline at `CommonSource.ofProblem prob`. -/
theorem gt_hb_near_raw_double_fixedWeight (prob : FixedWeightProblem) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η tStar : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hpow : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n) atTop (𝓝 0))
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    (htStar_tend : Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)))
    (htStar_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsWeakExtremal prob (c n) (hbPrescribedSet s n)
        (constrainedThreshold prob (c n) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTilde prob (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (hnear : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) (CD.z k) r *
        nearD (c n) (CD.z k) r (tStar n)) / (nearD (c n) (CD.z k) r (tStar n)) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
      (2 * Real.pi * prob.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
      atTop (𝓝 (CD.ω k)) := by
  have hν' : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure (ShiftSource.ofProblem prob) (c n / 12),
      ν n = meas.ν ∧ meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 := by
    filter_upwards [hν] with n hn
    rw [ofProblem_constrainedThresholdS]
    exact (exists_admissible_iff prob (c n / 12) (fun μ => ν n = μ ∧
      μ (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)).1 hn
  have htS : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n)
        (constrainedThresholdS (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc (ShiftSource.ofProblem prob) (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2 := by
    filter_upwards [htStar_zero] with n hn gs hgs
    rw [isSourceWeakExtremalOn_ofProblem, ofProblem_constrainedThresholdS] at hgs
    rw [psiTildeSrc_ofProblem]
    exact hn gs hgs
  simpa only [CommonSource.ofProblem_src, ofProblem_cardyV] using
    gt_hb_near_raw_double_src (CommonSource.ofProblem prob) D hc hs K hK ha_lo ha_hi hb CD hCD hη_nn hpow
      k hkS htStar_tend htS hr_pos hr_a hr_b hr_sep ν hν' hnear
/-- **`dsl:hb-near-raw` at a double node, with the cluster positions, fixed weight**: the common-source headline
`gt_hb_near_raw_double_nonS_src` at `CommonSource.ofProblem prob`. The rate hypothesis `hnear` is quantified over
all double-zero position sequences `t*` of the window; these coincide eventually with the cluster positions. -/
theorem gt_hb_near_raw_double_fixedWeight_nonS (prob : FixedWeightProblem) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hpow : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n) atTop (𝓝 0))
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (hnear : ∀ tStar : ℕ → ℝ, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) →
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsWeakExtremal prob (c n) (hbPrescribedSet s n)
          (constrainedThreshold prob (c n) (hbPrescribedSet s n)) gs →
        gs (tStar n) = 0 ∧
        analyticOrderNatAt (psiTilde prob (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2) →
      Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) (CD.z k) r *
        nearD (c n) (CD.z k) r (tStar n)) / (nearD (c n) (CD.z k) r (tStar n)) ^ 2) atTop (𝓝 0)) :
    ∃ tStar : ℕ → ℝ, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) ∧
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsWeakExtremal prob (c n) (hbPrescribedSet s n)
          (constrainedThreshold prob (c n) (hbPrescribedSet s n)) gs →
        gs (tStar n) = 0 ∧
        analyticOrderNatAt (psiTilde prob (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2) ∧
      Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
        (2 * Real.pi * prob.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
        atTop (𝓝 (CD.ω k)) := by
  have hν' : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure (ShiftSource.ofProblem prob) (c n / 12),
      ν n = meas.ν ∧ meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 := by
    filter_upwards [hν] with n hn
    rw [ofProblem_constrainedThresholdS]
    exact (exists_admissible_iff prob (c n / 12) (fun μ => ν n = μ ∧
      μ (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)).1 hn
  have hnear' : ∀ tStar : ℕ → ℝ, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) →
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsSourceWeakExtremalOn (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n)
          (constrainedThresholdS (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n)) gs →
        gs (tStar n) = 0 ∧
        analyticOrderNatAt (psiTildeSrc (ShiftSource.ofProblem prob) (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2) →
      Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) (CD.z k) r *
        nearD (c n) (CD.z k) r (tStar n)) / (nearD (c n) (CD.z k) r (tStar n)) ^ 2) atTop (𝓝 0) := by
    intro tStar htS hz
    refine hnear tStar htS ?_
    simpa only [isSourceWeakExtremalOn_ofProblem, ofProblem_constrainedThresholdS, psiTildeSrc_ofProblem] using hz
  obtain ⟨tStar, h1, h2, h3⟩ := gt_hb_near_raw_double_nonS_src (CommonSource.ofProblem prob) D hc hs K hK
    ha_lo ha_hi hb CD hCD hη_nn hpow k hkS hr_pos hr_a hr_b hr_sep ν hν' hnear'
  refine ⟨tStar, h1, ?_, by simpa only [CommonSource.ofProblem_src, ofProblem_cardyV] using h3⟩
  filter_upwards [h2] with n hn gs hgs
  have hgs' : IsSourceWeakExtremalOn (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n)
      (constrainedThresholdS (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n)) gs := by
    rw [isSourceWeakExtremalOn_ofProblem, ofProblem_constrainedThresholdS]
    exact hgs
  have key : gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc (ShiftSource.ofProblem prob) (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2 :=
    hn gs hgs'
  rw [psiTildeSrc_ofProblem] at key
  exact key

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_double_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_double_fixedWeight

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_double_fixedWeight_nonS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_double_fixedWeight_nonS

end FormalResearch.ModularBootstrap.Mixtures
