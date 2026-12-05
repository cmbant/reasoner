module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl7
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8TailInt

/-! The finite-disc quadrature on the real Airy window in C14 (a). -/

@[expose] public section

open Complex MeasureTheory Set Metric intervalIntegral
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad

open FormalResearch.Special UpperDesign OuterStrip UpperE8
open FormalResearch.ModularBootstrap.Upper.Window

/-- Generic detuning identity at each site `n ≥ 2` for any tail-admissible `(u, e)`. -/
private theorem sample_detuning_exact_of_tail {u e : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u e)
    (d : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    let W := fun d' z => airyWindowProd 1 (airyZero 1 - d') u e z
    (W d (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 =
      (1 - d / (|airyZero n| - |airyZero 1|)) *
        ((W 0 (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2) := by
  obtain ⟨T, -, -, hsample, hzero⟩ := UpperE8.wtip_at_zero_of_tail hH hn
  dsimp only
  rw [hsample d, hzero, abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg 1),
    show -airyZero n - -airyZero 1 = airyZero 1 - airyZero n by ring, mul_comm]

/-- At each site after the first, detuning changes just the explicit linear factor over
`D : UpperDatum` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem sample_detuning_exactOf (D : UpperDatum) (P : UpperParams) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (WtipOf D P c d (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 =
      (1 - d / (|airyZero n| - |airyZero 1|)) * Pi0Of D P c n :=
  sample_detuning_exact_of_tail (wtip_tail_hypOf D P c) d hn

/-- At each site after the first, detuning changes just the explicit linear factor. -/
theorem sample_detuning_exact (P : UpperParams) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (Wtip P c d (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 =
      (1 - d / (|airyZero n| - |airyZero 1|)) * Pi0 P c n :=
  sample_detuning_exact_of_tail (wtip_tail_hyp P c) d hn

/-- A continuous integrand on a positive segment bounded by the Airy envelope. -/
private theorem positive_segment {g : ℝ → ℝ} {a b K : ℝ} (hK : 0 ≤ K) (hmin : 10 ≤ min a b)
    (hg : ContinuousOn g (uIcc a b))
    (hb : ∀ u ∈ uIoc a b, |g u| ≤ K * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ))) :
    |∫ u in a..b, g u| ≤ K * (min a b) ^ (-2 : ℝ) := by
  obtain ⟨hi, hv⟩ := UpperE8.exp_tail hmin
  have hgi : IntervalIntegrable g volume a b := hg.intervalIntegrable
  have hnorm : |∫ u in a..b, g u| ≤ ∫ u in uIoc a b, ‖g u‖ := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have hsub : uIoc a b ⊆ Ioi (min a b) := fun _ hu => hu.1
  have hiK : IntegrableOn (fun u => K * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ))) (Ioi (min a b)) :=
    hi.const_mul K
  refine hnorm.trans ?_
  calc
    (∫ u in uIoc a b, ‖g u‖) ≤
        ∫ u in uIoc a b, K * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) :=
      setIntegral_mono_on hgi.norm.def' (hiK.mono_set hsub) measurableSet_uIoc
        fun u hu => (Real.norm_eq_abs _).trans_le (hb u hu)
    _ ≤ ∫ u in Ioi (min a b), K * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) :=
      setIntegral_mono_set hiK (Filter.Eventually.of_forall fun _ => by positivity)
        (Filter.Eventually.of_forall hsub)
    _ = K * (∫ u in Ioi (min a b), Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ))) :=
      integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hv hK

/-- Generic real-window quadrature for any tail-admissible `(u, e)`. -/
private theorem real_window_quadrature_of_tail : ∃ Cf : ℝ, 0 ≤ Cf ∧
    ∀ {u e : ℕ → ℝ} (_hH : AiryProdTailHypothesis 1 u e) {N : ℕ} {d C M ρ L : ℝ}
      {A : ℂ → ℂ}, 0 ≤ C → 0 ≤ M → 10 ≤ L → L < ρ →
      2 ≤ N → 10 ≤ |airyZero N| → |airyZero (N + 1)| < ρ →
      let W := airyWindowProd 1 (airyZero 1 - d) u e
      (∀ z : ℂ, ‖W z‖ ≤ C * (1 + ‖z‖) ^ (-(3 / 2) : ℝ) * airyEnv z) →
      (∃ R : ℝ, |airyZero N| < R ∧ R < |airyZero (N + 1)| ∧
        (N : ℝ) ^ (-(1 / 3) : ℝ) / C ≤ R - |airyZero N| ∧
        (N : ℝ) ^ (-(1 / 3) : ℝ) / C ≤ |airyZero (N + 1)| - R ∧
        ∀ (A' : ℂ → ℂ) (M' : ℝ), (∃ R' : ℝ, R < R' ∧ DifferentiableOn ℂ A' (ball (0 : ℂ) R')) →
          (∀ z : ℂ, ‖z‖ = R → ‖A' z‖ ≤ M') →
          ‖(∫ v : ℝ in (-R)..R, A' (v : ℂ) * (W (v : ℂ) - fAiry (v : ℂ))) -
              ∑ k ∈ Finset.Icc 1 N, A' (airyZero k : ℂ) *
                (W (airyZero k : ℂ) / (airyAi' (airyZero k) ^ 2 : ℝ))‖ ≤
            C * M' * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N)) →
      DifferentiableOn ℂ A (ball (0 : ℂ) ρ) →
      (∀ z ∈ ball (0 : ℂ) ρ, ‖A z‖ ≤ M) →
      let K := M * (C + Cf)
      |(∫ v : ℝ in (airyZero N)..L, (A (v : ℂ) * (W (v : ℂ) - fAiry (v : ℂ))).re) -
              ∑ k ∈ Finset.Icc 1 N,
                (A (airyZero k : ℂ) * (W (airyZero k : ℂ) / (airyAi' (airyZero k) ^ 2 : ℝ))).re| ≤
            C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N) +
              4 * K * (N : ℝ) ^ (-(4 / 3) : ℝ) + K * L ^ (-2 : ℝ) := by
  obtain ⟨Cf, hCf, hf⟩ := UpperE8.fAiry_env
  refine ⟨Cf, hCf, ?_⟩
  intro u e hH N d C M ρ L A hC hM hL hLρ hN hS hRρ W henv hquad hA hAb
  let S := |airyZero N|
  have haN : airyZero N = -S := by
    rw [show S = |airyZero N| from rfl, abs_of_neg (airyZero_neg N), neg_neg]
  have hS0 : 0 < S := by linarith only [hS]
  obtain ⟨R, hSR, hRnext, -, -, hR⟩ := hquad
  have hR0 : 0 < R := hS0.trans hSR
  have hRρ' : R < ρ := hRnext.trans hRρ
  have hdom : ∀ v ∈ Icc (-R) (max R L), (v : ℂ) ∈ ball (0 : ℂ) ρ := by
    intro v hv
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨(neg_lt_neg hRρ').trans_le hv.1, hv.2.trans_lt (max_lt hRρ' hLρ)⟩
  let g : ℝ → ℂ := fun v => A (v : ℂ) * (W (v : ℂ) - fAiry (v : ℂ))
  have hg : ContinuousOn g (Icc (-R) (max R L)) :=
    (hA.continuousOn.comp Complex.continuous_ofReal.continuousOn hdom).mul
      (((airyWindowProd_differentiable 1 (by decide) _ _ _ hH).continuous.comp Complex.continuous_ofReal).sub
        (UpperE8.fAiry_differentiable.continuous.comp Complex.continuous_ofReal)).continuousOn
  have hgRe : ContinuousOn (fun v => (g v).re) (Icc (-R) (max R L)) :=
    Complex.continuous_re.comp_continuousOn hg
  have hgR : IntervalIntegrable g volume (-R) R :=
    (hg.mono (by rw [uIcc_of_le (by linarith only [hR0])]; exact Icc_subset_Icc_right (le_max_left _ _))).intervalIntegrable
  have hRquad := hR A M ⟨ρ, hRρ', hA⟩
    (fun z hz => hAb z (mem_ball_zero_iff.mpr (hz ▸ hRρ')))
  have hre := (Complex.abs_re_le_norm _).trans hRquad
  have hreal : (∫ v in (-R)..R, g v).re = ∫ v in (-R)..R, (g v).re := by
    have horder : -R ≤ R := by linarith only [hR0]
    rw [intervalIntegral.integral_of_le horder, intervalIntegral.integral_of_le horder]
    exact (integral_re ((intervalIntegrable_iff_integrableOn_Ioc_of_le horder).mp hgR)).symm
  rw [Complex.sub_re, Complex.re_sum, hreal] at hre
  let K := M * (C + Cf)
  have hK : 0 ≤ K := mul_nonneg hM (add_nonneg hC hCf)
  have hgb : ∀ v ∈ Icc (-R) (max R L),
      |(g v).re| ≤ K * (1 + |v|) ^ (-(3 / 2) : ℝ) * airyEnv (v : ℂ) := by
    intro v hv
    have hW := henv (v : ℂ)
    have hF := hf (v : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at hW hF
    calc
      |(g v).re| ≤ ‖g v‖ := Complex.abs_re_le_norm _
      _ ≤ M * (‖W (v : ℂ)‖ + ‖fAiry (v : ℂ)‖) := by
        dsimp only [g]
        rw [norm_mul]
        exact mul_le_mul (hAb _ (hdom v hv)) (norm_sub_le _ _) (norm_nonneg _) hM
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (add_le_add hW hF) hM).trans_eq ?_
        dsimp only [K]
        ring
  have hleft : |∫ v in (-R)..(-S), (g v).re| ≤ 3 * K * (N : ℝ) ^ (-(4 / 3) : ℝ) := by
    obtain ⟨hs, hgap⟩ := UpperE8.zero_geom hN hRnext
    have hlen : |-S - -R| = R - S := by rw [abs_of_nonneg (by linarith only [hSR])]; ring
    calc
      |∫ v in (-R)..(-S), (g v).re| ≤ K * S ^ (-(3 / 2) : ℝ) * |-S - -R| := by
        rw [← Real.norm_eq_abs]
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro v hv
        rw [uIoc_of_le (neg_le_neg hSR.le)] at hv
        have hv0 : v < 0 := hv.2.trans_lt (neg_lt_zero.mpr hS0)
        have hb := hgb v ⟨hv.1.le, hv.2.trans
          ((neg_lt_zero.mpr hS0).le.trans (hR0.le.trans (le_max_left _ _)))⟩
        rw [abs_of_neg hv0, airyEnv_ofReal_neg hv0, mul_one] at hb
        rw [Real.norm_eq_abs]
        refine hb.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hS0 ?_ (by norm_num)) hK)
        linarith only [hv.2]
      _ ≤ _ := by
        rw [hlen, show K * S ^ (-(3 / 2) : ℝ) * (R - S) = K * ((R - S) * S ^ (-(3 / 2) : ℝ)) by ring]
        exact (mul_le_mul_of_nonneg_left (UpperE8.geom_err (by omega : 1 ≤ N) hs hSR.le hgap).1 hK).trans_eq (by ring)
  have hR10 : 10 ≤ R := hS.trans hSR.le
  have hmin : 10 ≤ min R L := le_min hR10 hL
  have hseg : uIcc R L ⊆ Icc (-R) (max R L) := by
    intro v hv
    exact ⟨(show -R ≤ min R L by linarith only [hmin, hR10]).trans hv.1, hv.2⟩
  have hright : |∫ v in R..L, (g v).re| ≤
      K * (N : ℝ) ^ (-(4 / 3) : ℝ) + K * L ^ (-2 : ℝ) := by
    refine (positive_segment hK hmin (hgRe.mono hseg) ?_).trans ?_
    · intro v hv
      have hv0 : 0 ≤ v := by linarith only [hmin, hv.1]
      have hb := hgb v (hseg (uIoc_subset_uIcc hv))
      rw [abs_of_nonneg hv0, airyEnv_ofReal_nonneg hv0] at hb
      exact hb.trans (by
        have hle : (1 + v) ^ (-(3 / 2) : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hv0]) (by norm_num)
        calc
          _ ≤ K * 1 * _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hK) (Real.exp_pos _).le
          _ = _ := by rw [mul_one])
    · rcases le_total R L with h | h
      · rw [min_eq_left h]
        obtain ⟨hs, hgap⟩ := UpperE8.zero_geom hN hRnext
        exact (mul_le_mul_of_nonneg_left (UpperE8.geom_err (by omega : 1 ≤ N) hs hSR.le hgap).2.2 hK).trans
          (le_add_of_nonneg_right (mul_nonneg hK (Real.rpow_nonneg (by linarith only [hL]) _)))
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  have hgi : ∀ {a b}, a ∈ Icc (-R) (max R L) → b ∈ Icc (-R) (max R L) →
      IntervalIntegrable (fun v => (g v).re) volume a b :=
    fun ha hb => (hgRe.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hmR : -R ∈ Icc (-R) (max R L) := ⟨le_rfl, (neg_le_self hR0.le).trans (le_max_left _ _)⟩
  have hmS : -S ∈ Icc (-R) (max R L) :=
    ⟨neg_le_neg hSR.le, (neg_nonpos.mpr hS0.le).trans (hR0.le.trans (le_max_left _ _))⟩
  have hRR : R ∈ Icc (-R) (max R L) := ⟨neg_le_self hR0.le, le_max_left _ _⟩
  have hmL : L ∈ Icc (-R) (max R L) := ⟨by linarith only [hR0, hL], le_max_right _ _⟩
  have he1 := integral_add_adjacent_intervals (hgi hmR hmS) (hgi hmS hRR)
  have he2 := integral_add_adjacent_intervals (hgi hmS hRR) (hgi hRR hmL)
  change |(∫ v in (airyZero N)..L, (g v).re) - _| ≤ _
  rw [haN, ← he2]
  have he3 : (∫ v in (-S)..R, (g v).re) =
      (∫ v in (-R)..R, (g v).re) - (∫ v in (-R)..(-S), (g v).re) := by
    linarith only [he1]
  rw [he3]
  refine (abs_le.mpr ⟨?_, ?_⟩)
  · linarith only [(abs_le.mp hre).1, (abs_le.mp hleft).2, (abs_le.mp hright).1]
  · linarith only [(abs_le.mp hre).2, (abs_le.mp hleft).1, (abs_le.mp hright).2]

/-- Replace the good radius by the split node on the negative axis and the physical lobe endpoint
on the positive axis over `D : UpperDatum` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem real_window_quadratureOf (D : UpperDatum) : ∃ Cf : ℝ, 0 ≤ Cf ∧
    ∀ (P : UpperParams) {c d C rs C' M ρ L : ℝ}
      {A : ℂ → ℂ}, 0 ≤ C → 0 ≤ M → 10 ≤ L → L < ρ →
      2 ≤ Nsplit P.toCutoffParams c → 10 ≤ |airyZero (Nsplit P.toCutoffParams c)| →
      |airyZero (Nsplit P.toCutoffParams c + 1)| < ρ →
      E8Cl1Of D rs C C' P c d → E8Cl6Of D rs C C' P c d →
      DifferentiableOn ℂ A (ball (0 : ℂ) ρ) →
      (∀ z ∈ ball (0 : ℂ) ρ, ‖A z‖ ≤ M) →
      let K := M * (C + Cf)
      let N := Nsplit P.toCutoffParams c
      |(∫ u : ℝ in (airyZero N)..L, (A (u : ℂ) * (WtipOf D P c d (u : ℂ) - fAiry (u : ℂ))).re) -
              ∑ k ∈ Finset.Icc 1 N,
                (A (airyZero k : ℂ) * (WtipOf D P c d (airyZero k : ℂ) / (airyAi' (airyZero k) ^ 2 : ℝ))).re| ≤
            C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N) +
              4 * K * (N : ℝ) ^ (-(4 / 3) : ℝ) + K * L ^ (-2 : ℝ) := by
  obtain ⟨Cf, hCf, hq⟩ := real_window_quadrature_of_tail
  exact ⟨Cf, hCf, fun P {c d C rs C' M ρ L A} hC hM hL hLρ hN hS hRρ henv hquad hA hAb =>
    hq (wtip_tail_hypOf D P c) hC hM hL hLρ hN hS hRρ henv hquad hA hAb⟩

/-- Replace the good radius by the split node on the negative axis and the
physical lobe endpoint on the positive axis. -/
theorem real_window_quadrature : ∃ Cf : ℝ, 0 ≤ Cf ∧
    ∀ (P : UpperParams) {c d C rs C' M ρ L : ℝ}
      {A : ℂ → ℂ}, 0 ≤ C → 0 ≤ M → 10 ≤ L → L < ρ →
      2 ≤ Nsplit P.toCutoffParams c → 10 ≤ |airyZero (Nsplit P.toCutoffParams c)| →
      |airyZero (Nsplit P.toCutoffParams c + 1)| < ρ →
      E8Cl1 rs C C' P c d → E8Cl6 rs C C' P c d →
      DifferentiableOn ℂ A (ball (0 : ℂ) ρ) →
      (∀ z ∈ ball (0 : ℂ) ρ, ‖A z‖ ≤ M) →
      let K := M * (C + Cf)
      let N := Nsplit P.toCutoffParams c
      |(∫ u : ℝ in (airyZero N)..L, (A (u : ℂ) * (Wtip P c d (u : ℂ) - fAiry (u : ℂ))).re) -
              ∑ k ∈ Finset.Icc 1 N,
                (A (airyZero k : ℂ) * (Wtip P c d (airyZero k : ℂ) / (airyAi' (airyZero k) ^ 2 : ℝ))).re| ≤
            C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N) +
              4 * K * (N : ℝ) ^ (-(4 / 3) : ℝ) + K * L ^ (-2 : ℝ) := by
  obtain ⟨Cf, hCf, hq⟩ := real_window_quadrature_of_tail
  exact ⟨Cf, hCf, fun P {c d C rs C' M ρ L A} hC hM hL hLρ hN hS hRρ henv hquad hA hAb =>
    hq (wtip_tail_hyp P c) hC hM hL hLρ hN hS hRρ henv hquad hA hAb⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad.sample_detuning_exactOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample_detuning_exactOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad.real_window_quadratureOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms real_window_quadratureOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad.sample_detuning_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample_detuning_exact

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad.real_window_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms real_window_quadrature

/-- Generic weighted-samples detuning bound for any tail-admissible `(u, e)`. -/
private theorem weighted_samples_detuning_of_tail {u e : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u e)
    {N : ℕ} {C Cvi c d M : ℝ} (hN : 1 ≤ N) (hM : 0 ≤ M)
    (let_W : ∀ d' z, airyWindowProd 1 (airyZero 1 - d') u e z = airyWindowProd 1 (airyZero 1 - d') u e z := fun _ _ => rfl)
    (hV : let W := fun d' z => airyWindowProd 1 (airyZero 1 - d') u e z
      let Pi := fun n => (W 0 (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2
      Integrable (fun v : ℝ => (W d (v : ℂ)).re) ∧
        |(∫ v : ℝ, (W d (v : ℂ)).re) + d - ∑ n ∈ Finset.Icc 2 (2 * N), Pi n| ≤
          C * (|d| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ)))
    (hV0 : let W := fun d' z => airyWindowProd 1 (airyZero 1 - d') u e z
      let Pi := fun n => (W 0 (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2
      Integrable (fun v : ℝ => (W 0 (v : ℂ)).re) ∧
        |(∫ v : ℝ, (W 0 (v : ℂ)).re) + 0 - ∑ n ∈ Finset.Icc 2 (2 * N), Pi n| ≤
          C * (|(0 : ℝ)| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ)))
    (h1 : |(airyWindowProd 1 (airyZero 1 - d) u e (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤
      Cvi * |d| * (lam c + c⁻¹ * Real.log c))
    (h10 : (airyWindowProd 1 (airyZero 1 - 0) u e (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 = 0)
    {g : ℕ → ℝ} (hg : ∀ n ∈ Finset.Icc 2 N, |g n| ≤ M) :
    let W := fun d' z => airyWindowProd 1 (airyZero 1 - d') u e z
    let Pi := fun n => (W 0 (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2
    |(∑ n ∈ Finset.Icc 2 N, g n * ((W d (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2)) -
      ∑ n ∈ Finset.Icc 2 N, g n * Pi n| ≤
      M * ((C + Cvi) * |d| * (lam c + c⁻¹ * Real.log c) + 2 * C * c ^ (-(7 / 3) : ℝ)) := by
  let _ := let_W
  let W := fun d' z => airyWindowProd 1 (airyZero 1 - d') u e z
  let Pi := fun n => (W 0 (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2
  let S := ∑' m : ℕ, Pi (m + 2) / (airyZero 1 - airyZero (m + 2))
  let w (d' : ℝ) (n : ℕ) := g n * ((W d' (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2)
  let I (d' : ℝ) := (∫ v : ℝ, (W d' (v : ℂ)).re) + d' - ∑ n ∈ Finset.Icc 2 (2 * N), Pi n
  let J := (W d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d
  obtain ⟨-, -, hsum, hv⟩ := vac_decomp_of_tail hH d hN
  obtain ⟨-, -, -, hv0⟩ := vac_decomp_of_tail hH 0 hN
  have hvd : d * S = J + I 0 - I d := by
    change I d = J + (∑' m : ℕ, Pi (2 * N + 1 + m)) - d * S at hv
    have hv0' : I 0 = (∑' m : ℕ, Pi (2 * N + 1 + m)) := by
      change I 0 = ((W 0 (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + 0) +
        (∑' m : ℕ, Pi (2 * N + 1 + m)) - 0 * S at hv0
      rw [h10] at hv0
      linarith only [hv0]
    linarith only [hv, hv0']
  have hPi_nn : ∀ n : ℕ, 2 ≤ n → 0 ≤ Pi n := fun n hn => pi0_nonneg_of_tail hH hn
  have hs : ∀ m : ℕ, 0 ≤ Pi (m + 2) / (airyZero 1 - airyZero (m + 2)) := fun m =>
    div_nonneg (hPi_nn _ (by omega)) (sub_nonneg.mpr (airyZero_anti le_rfl (by omega)))
  have hS : 0 ≤ S := tsum_nonneg hs
  have hDS : |d| * S ≤ (C + Cvi) * |d| * (lam c + c⁻¹ * Real.log c) + 2 * C * c ^ (-(7 / 3) : ℝ) := by
    have hV0' : |I 0| ≤ C * c ^ (-(7 / 3) : ℝ) := by
      simpa only [I, abs_zero, zero_mul, zero_add] using hV0.2
    have hVd' : |I d| ≤ C * (|d| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ)) := hV.2
    rw [← abs_of_nonneg hS, ← abs_mul, hvd]
    calc
      |J + I 0 - I d| ≤ |J| + |I 0| + |I d| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith only [h1, hV0', hVd']
  have hsum_bound : ∑ n ∈ Finset.Icc 2 N, Pi n / (airyZero 1 - airyZero n) ≤ S := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [add_comm 2]
    exact hsum.sum_le_tsum _ fun m _ => hs m
  have hdiff : ∀ n ∈ Finset.Icc 2 N,
      |w d n - g n * Pi n| ≤ M * |d| * (Pi n / (airyZero 1 - airyZero n)) := by
    intro n hn
    have h2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn1 : airyZero n < airyZero 1 := airyZero_lt_of_lt le_rfl (by omega)
    have hgap : 0 < airyZero 1 - airyZero n := sub_pos.mpr hn1
    dsimp only [w]
    rw [sample_detuning_exact_of_tail hH d h2, abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg 1),
      show -airyZero n - -airyZero 1 = airyZero 1 - airyZero n by ring,
      show g n * ((1 - d / (airyZero 1 - airyZero n)) * Pi n) - g n * Pi n =
        -(g n * d * (Pi n / (airyZero 1 - airyZero n))) by ring,
      abs_neg, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (hPi_nn n h2) hgap.le)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg n hn) (abs_nonneg _))
      (div_nonneg (hPi_nn n h2) hgap.le)
  change |(∑ n ∈ Finset.Icc 2 N, w d n) - ∑ n ∈ Finset.Icc 2 N, g n * Pi n| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 2 N, |w d n - g n * Pi n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 2 N, M * |d| * (Pi n / (airyZero 1 - airyZero n)) :=
      Finset.sum_le_sum hdiff
    _ ≤ M * (|d| * S) := by
      rw [← Finset.mul_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_bound (mul_nonneg hM (abs_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left hDS hM

/-- The weighted error from the samples with index at least two over `D : UpperDatum`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem weighted_samples_detuningOf (D : UpperDatum) (P : UpperParams) {rs C C' Cvi c d M : ℝ}
    (hN : 1 ≤ Nsplit P.toCutoffParams c) (hM : 0 ≤ M)
    (hV : E8Cl2Of D rs C C' P c d) (hV0 : E8Cl2Of D rs C C' P c 0)
    (h1 : |(WtipOf D P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤
      Cvi * |d| * (lam c + c⁻¹ * Real.log c))
    (h10 : (WtipOf D P c 0 (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 = 0)
    {g : ℕ → ℝ} (hg : ∀ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), |g n| ≤ M) :
    let N := Nsplit P.toCutoffParams c
    |(∑ n ∈ Finset.Icc 2 N, g n * ((WtipOf D P c d (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2)) -
      ∑ n ∈ Finset.Icc 2 N, g n * Pi0Of D P c n| ≤
      M * ((C + Cvi) * |d| * (lam c + c⁻¹ * Real.log c) + 2 * C * c ^ (-(7 / 3) : ℝ)) :=
  weighted_samples_detuning_of_tail (wtip_tail_hypOf D P c) hN hM (fun _ _ => rfl) hV hV0 h1 h10 hg

/-- The weighted error from the samples with index at least two. The two
vacuum estimates at the same charge cancel the tail in the exact sum formula. -/
theorem weighted_samples_detuning (P : UpperParams) {rs C C' Cvi c d M : ℝ}
    (hN : 1 ≤ Nsplit P.toCutoffParams c) (hM : 0 ≤ M)
    (hV : E8Cl2 rs C C' P c d) (hV0 : E8Cl2 rs C C' P c 0)
    (h1 : |(Wtip P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤
      Cvi * |d| * (lam c + c⁻¹ * Real.log c))
    (h10 : (Wtip P c 0 (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 = 0)
    {g : ℕ → ℝ} (hg : ∀ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), |g n| ≤ M) :
    let N := Nsplit P.toCutoffParams c
    |(∑ n ∈ Finset.Icc 2 N, g n * ((Wtip P c d (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2)) -
      ∑ n ∈ Finset.Icc 2 N, g n * Pi0 P c n| ≤
      M * ((C + Cvi) * |d| * (lam c + c⁻¹ * Real.log c) + 2 * C * c ^ (-(7 / 3) : ℝ)) :=
  weighted_samples_detuning_of_tail (wtip_tail_hyp P c) hN hM (fun _ _ => rfl) hV hV0 h1 h10 hg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad.weighted_samples_detuningOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_samples_detuningOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad.weighted_samples_detuning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_samples_detuning

/-- Generic physical-window defect for any tail-admissible `(u, e)`. -/
private theorem real_window_comb_samples_of_tail :
    ∃ Cf : ℝ, 0 ≤ Cf ∧
      ∀ {u e : ℕ → ℝ} (_hH : AiryProdTailHypothesis 1 u e) {N : ℕ} {c d C Cvi M ρ L Δ : ℝ}
        {A : ℂ → ℂ},
        0 ≤ C → 0 ≤ M → 10 ≤ L → L < ρ →
        2 ≤ N → 10 ≤ |airyZero N| → |airyZero (N + 1)| < ρ →
        let W := fun d' z => airyWindowProd 1 (airyZero 1 - d') u e z
        let Pi := fun n => (W 0 (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2
        (∀ z : ℂ, ‖W d z‖ ≤ C * (1 + ‖z‖) ^ (-(3 / 2) : ℝ) * airyEnv z) →
        (∃ R : ℝ, |airyZero N| < R ∧ R < |airyZero (N + 1)| ∧
          (N : ℝ) ^ (-(1 / 3) : ℝ) / C ≤ R - |airyZero N| ∧
          (N : ℝ) ^ (-(1 / 3) : ℝ) / C ≤ |airyZero (N + 1)| - R ∧
          ∀ (A' : ℂ → ℂ) (M' : ℝ), (∃ R' : ℝ, R < R' ∧ DifferentiableOn ℂ A' (ball (0 : ℂ) R')) →
            (∀ z : ℂ, ‖z‖ = R → ‖A' z‖ ≤ M') →
            ‖(∫ v : ℝ in (-R)..R, A' (v : ℂ) * (W d (v : ℂ) - fAiry (v : ℂ))) -
                ∑ k ∈ Finset.Icc 1 N, A' (airyZero k : ℂ) *
                  (W d (airyZero k : ℂ) / (airyAi' (airyZero k) ^ 2 : ℝ))‖ ≤
              C * M' * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N)) →
        (Integrable (fun v : ℝ => (W d (v : ℂ)).re) ∧
          |(∫ v : ℝ, (W d (v : ℂ)).re) + d - ∑ n ∈ Finset.Icc 2 (2 * N), Pi n| ≤
            C * (|d| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ))) →
        (Integrable (fun v : ℝ => (W 0 (v : ℂ)).re) ∧
          |(∫ v : ℝ, (W 0 (v : ℂ)).re) + 0 - ∑ n ∈ Finset.Icc 2 (2 * N), Pi n| ≤
            C * (|(0 : ℝ)| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ))) →
        DifferentiableOn ℂ A (ball (0 : ℂ) ρ) → (∀ z ∈ ball (0 : ℂ) ρ, ‖A z‖ ≤ M) →
        (∀ v ∈ Icc (airyZero N) L, (A (v : ℂ)).im = 0) →
        |(A (airyZero 1 : ℂ)).re - 1| ≤ Δ →
        |(W d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤
          Cvi * |d| * (lam c + c⁻¹ * Real.log c) →
        (W 0 (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 = 0 →
        let K := M * (C + Cf)
        |(∫ v : ℝ in (airyZero N)..L, (A (v : ℂ)).re *
            ((W d (v : ℂ)).re - (fAiry (v : ℂ)).re)) + d -
          ∑ k ∈ Finset.Icc 2 N, (A (airyZero k : ℂ)).re * Pi k| ≤
          C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N) +
            4 * K * (N : ℝ) ^ (-(4 / 3) : ℝ) + K * L ^ (-2 : ℝ) +
            M * ((C + 2 * Cvi) * |d| * (lam c + c⁻¹ * Real.log c) + 2 * C * c ^ (-(7 / 3) : ℝ)) +
            Δ * |d| := by
  obtain ⟨Cf, hCf, hquad⟩ := real_window_quadrature_of_tail
  refine ⟨Cf, hCf, ?_⟩
  intro u e hH N c d C Cvi M ρ L Δ A hC hM hL hLρ hN hS hRρ W Pi henv hq hV hV0 hA hAb hAr hA1 h1 h10
  let K := M * (C + Cf)
  let g (n : ℕ) := (A (airyZero n : ℂ)).re
  let w (n : ℕ) := (W d (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2
  let E := C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N) +
    4 * K * (N : ℝ) ^ (-(4 / 3) : ℝ) + K * L ^ (-2 : ℝ)
  let I := ∫ v : ℝ in (airyZero N)..L,
    (A (v : ℂ)).re * ((W d (v : ℂ)).re - (fAiry (v : ℂ)).re)
  have h18 : 1 ≤ N := by omega
  have horder : airyZero N ≤ L := by linarith only [airyZero_neg N, hL]
  have hsite : ∀ k ∈ Finset.Icc 1 N, airyZero k ∈ Icc (airyZero N) L := by
    intro k hk
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    exact ⟨airyZero_anti hk1 hkN, by linarith only [airyZero_neg k, hL]⟩
  have hsiteM : ∀ k ∈ Finset.Icc 1 N, |g k| ≤ M := by
    intro k hk
    have hx := (hsite k hk).1
    have hnext := airyZero_anti h18 (Nat.le_succ N)
    have hkρ : |airyZero k| < ρ := by
      rw [abs_of_neg (airyZero_neg (N + 1))] at hRρ
      rw [abs_of_neg (airyZero_neg k)]
      linarith only [hx, hnext, hRρ]
    exact (Complex.abs_re_le_norm _).trans
      (hAb (airyZero k : ℂ) (by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]))
  have hq' := hquad hH (A := A) hC hM hL hLρ hN hS hRρ henv hq hA hAb
  have hiEq : I = ∫ v : ℝ in (airyZero N)..L,
      (A (v : ℂ) * (W d (v : ℂ) - fAiry (v : ℂ))).re := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le horder] at hv
    simp only [Complex.mul_re, Complex.sub_re, hAr v hv, zero_mul, sub_zero]
  have hsEq : (∑ k ∈ Finset.Icc 1 N,
      (A (airyZero k : ℂ) * (W d (airyZero k : ℂ) / (airyAi' (airyZero k) ^ 2 : ℝ))).re) =
      ∑ k ∈ Finset.Icc 1 N, g k * w k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [g, w, Complex.mul_re, hAr _ (hsite k hk), zero_mul, sub_zero, Complex.div_ofReal_re]
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  change |(∫ v : ℝ in (airyZero N)..L, (A (v : ℂ) * (W d (v : ℂ) - fAiry (v : ℂ))).re) -
    ∑ k ∈ Finset.Icc 1 N,
      (A (airyZero k : ℂ) * (W d (airyZero k : ℂ) / (airyAi' (airyZero k) ^ 2 : ℝ))).re| ≤ E at hq'
  rw [← hiEq, hsEq, hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hq'
  have hf : |g 1 * w 1 + d| ≤ M * (Cvi * |d| * (lam c + c⁻¹ * Real.log c)) + Δ * |d| := by
    rw [show g 1 * w 1 + d = g 1 * (w 1 + d) - (g 1 - 1) * d by ring]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul]
    exact add_le_add (mul_le_mul (hsiteM 1 (Finset.mem_Icc.mpr ⟨le_rfl, h18⟩)) h1 (abs_nonneg _) hM)
      (mul_le_mul_of_nonneg_right hA1 (abs_nonneg _))
  have hd := weighted_samples_detuning_of_tail hH h18 hM (fun _ _ => rfl) hV hV0 h1 h10
    (g := g) (fun n hn => hsiteM n (Finset.mem_Icc.mpr
      ⟨(le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hn).1), (Finset.mem_Icc.mp hn).2⟩))
  change |I + d - ∑ k ∈ Finset.Icc 2 N, g k * Pi k| ≤ _
  calc
    _ = |(I - (g 1 * w 1 + ∑ k ∈ Finset.Icc 2 N, g k * w k)) + (g 1 * w 1 + d) +
      ((∑ k ∈ Finset.Icc 2 N, g k * w k) - ∑ k ∈ Finset.Icc 2 N, g k * Pi k)| := by ring_nf
    _ ≤ E + (M * (Cvi * |d| * (lam c + c⁻¹ * Real.log c)) + Δ * |d|) +
      M * ((C + Cvi) * |d| * (lam c + c⁻¹ * Real.log c) + 2 * C * c ^ (-(7 / 3) : ℝ)) :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hq' hf)) hd)
    _ = _ := by dsimp only [E, K]; ring

/-- The physical-window defect with the explicit first-sample contribution and the zero-detuning
values at the higher sites over `D : UpperDatum` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem real_window_comb_samplesOf (D : UpperDatum) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧
      ∀ (P : UpperParams) {c d C rs C' Cvi M ρ L Δ : ℝ} {A : ℂ → ℂ},
        0 ≤ C → 0 ≤ M → 10 ≤ L → L < ρ →
        2 ≤ Nsplit P.toCutoffParams c → 10 ≤ |airyZero (Nsplit P.toCutoffParams c)| →
        |airyZero (Nsplit P.toCutoffParams c + 1)| < ρ →
        E8Cl1Of D rs C C' P c d → E8Cl6Of D rs C C' P c d →
        E8Cl2Of D rs C C' P c d → E8Cl2Of D rs C C' P c 0 →
        DifferentiableOn ℂ A (ball (0 : ℂ) ρ) → (∀ z ∈ ball (0 : ℂ) ρ, ‖A z‖ ≤ M) →
        (∀ u ∈ Icc (airyZero (Nsplit P.toCutoffParams c)) L, (A (u : ℂ)).im = 0) →
        |(A (airyZero 1 : ℂ)).re - 1| ≤ Δ →
        |(WtipOf D P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤
          Cvi * |d| * (lam c + c⁻¹ * Real.log c) →
        (WtipOf D P c 0 (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 = 0 →
        let N := Nsplit P.toCutoffParams c
        let K := M * (C + Cf)
        |(∫ u : ℝ in (airyZero N)..L, (A (u : ℂ)).re *
            ((WtipOf D P c d (u : ℂ)).re - (fAiry (u : ℂ)).re)) + d -
          ∑ k ∈ Finset.Icc 2 N, (A (airyZero k : ℂ)).re * Pi0Of D P c k| ≤
          C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N) +
            4 * K * (N : ℝ) ^ (-(4 / 3) : ℝ) + K * L ^ (-2 : ℝ) +
            M * ((C + 2 * Cvi) * |d| * (lam c + c⁻¹ * Real.log c) + 2 * C * c ^ (-(7 / 3) : ℝ)) +
            Δ * |d| := by
  obtain ⟨Cf, hCf, h⟩ := real_window_comb_samples_of_tail
  exact ⟨Cf, hCf, fun P {c d C rs C' Cvi M ρ L Δ A} hC hM hL hLρ hN hS hRρ henv hq hV hV0 hA hAb hAr hA1 h1 h10 =>
    h (wtip_tail_hypOf D P c) hC hM hL hLρ hN hS hRρ henv hq hV hV0 hA hAb hAr hA1 h1 h10⟩

/-- The physical-window defect with the explicit first-sample contribution and
the zero-detuning values at the higher sites. -/
theorem real_window_comb_samples :
    ∃ Cf : ℝ, 0 ≤ Cf ∧
      ∀ (P : UpperParams) {c d C rs C' Cvi M ρ L Δ : ℝ} {A : ℂ → ℂ},
        0 ≤ C → 0 ≤ M → 10 ≤ L → L < ρ →
        2 ≤ Nsplit P.toCutoffParams c → 10 ≤ |airyZero (Nsplit P.toCutoffParams c)| →
        |airyZero (Nsplit P.toCutoffParams c + 1)| < ρ →
        E8Cl1 rs C C' P c d → E8Cl6 rs C C' P c d →
        E8Cl2 rs C C' P c d → E8Cl2 rs C C' P c 0 →
        DifferentiableOn ℂ A (ball (0 : ℂ) ρ) → (∀ z ∈ ball (0 : ℂ) ρ, ‖A z‖ ≤ M) →
        (∀ u ∈ Icc (airyZero (Nsplit P.toCutoffParams c)) L, (A (u : ℂ)).im = 0) →
        |(A (airyZero 1 : ℂ)).re - 1| ≤ Δ →
        |(Wtip P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤
          Cvi * |d| * (lam c + c⁻¹ * Real.log c) →
        (Wtip P c 0 (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 = 0 →
        let N := Nsplit P.toCutoffParams c
        let K := M * (C + Cf)
        |(∫ u : ℝ in (airyZero N)..L, (A (u : ℂ)).re *
            ((Wtip P c d (u : ℂ)).re - (fAiry (u : ℂ)).re)) + d -
          ∑ k ∈ Finset.Icc 2 N, (A (airyZero k : ℂ)).re * Pi0 P c k| ≤
          C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N) +
            4 * K * (N : ℝ) ^ (-(4 / 3) : ℝ) + K * L ^ (-2 : ℝ) +
            M * ((C + 2 * Cvi) * |d| * (lam c + c⁻¹ * Real.log c) + 2 * C * c ^ (-(7 / 3) : ℝ)) +
            Δ * |d| := by
  obtain ⟨Cf, hCf, h⟩ := real_window_comb_samples_of_tail
  exact ⟨Cf, hCf, fun P {c d C rs C' Cvi M ρ L Δ A} hC hM hL hLρ hN hS hRρ henv hq hV hV0 hA hAb hAr hA1 h1 h10 =>
    h (wtip_tail_hyp P c) hC hM hL hLρ hN hS hRρ henv hq hV hV0 hA hAb hAr hA1 h1 h10⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad.real_window_comb_samplesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms real_window_comb_samplesOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad.real_window_comb_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms real_window_comb_samples

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad
