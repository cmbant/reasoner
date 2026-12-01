module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl7
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8TailInt

/-! The finite-disc quadrature on the real Airy window in C14 (a). -/

@[expose] public section

open Complex MeasureTheory Set Metric intervalIntegral
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad

open FormalResearch.Special UpperDesign UpperE8
open FormalResearch.ModularBootstrap.Upper.Window

/-- At each site after the first, detuning changes just the explicit linear factor. -/
theorem sample_detuning_exact (P : UpperParams) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (Wtip P c d (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 =
      (1 - d / (|airyZero n| - |airyZero 1|)) * Pi0 P c n := by
  obtain ⟨T, -, -, hsample, hzero⟩ := UpperE8.wtip_at_zero P c hn
  rw [hsample, hzero, abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg 1),
    show -airyZero n - -airyZero 1 = airyZero 1 - airyZero n by ring, mul_comm]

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
  obtain ⟨Cf, hCf, hf⟩ := UpperE8.fAiry_env
  refine ⟨Cf, hCf, ?_⟩
  intro P c d C rs C' M ρ L A hC hM hL hLρ hN hS hRρ henv hquad hA hAb
  let N := Nsplit P.toCutoffParams c
  let S := |airyZero N|
  have haN : airyZero N = -S := by
    rw [show S = |airyZero N| from rfl, abs_of_neg (airyZero_neg N), neg_neg]
  have hS0 : 0 < S := by linarith only [hS]
  obtain ⟨R, hSR, hRnext, -, -, hR⟩ := hquad
  have hR0 : 0 < R := hS0.trans hSR
  have hRρ' : R < ρ := hRnext.trans hRρ
  have hdom : ∀ u ∈ Icc (-R) (max R L), (u : ℂ) ∈ ball (0 : ℂ) ρ := by
    intro u hu
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨(neg_lt_neg hRρ').trans_le hu.1, hu.2.trans_lt (max_lt hRρ' hLρ)⟩
  let g : ℝ → ℂ := fun u => A (u : ℂ) * (Wtip P c d (u : ℂ) - fAiry (u : ℂ))
  have hg : ContinuousOn g (Icc (-R) (max R L)) :=
    (hA.continuousOn.comp Complex.continuous_ofReal.continuousOn hdom).mul
      (((airyWindowProd_differentiable 1 (by decide) _ _ _
          (UpperE8.wtip_tail_hyp P c)).continuous.comp Complex.continuous_ofReal).sub
        (UpperE8.fAiry_differentiable.continuous.comp Complex.continuous_ofReal)).continuousOn
  have hgRe : ContinuousOn (fun u => (g u).re) (Icc (-R) (max R L)) :=
    Complex.continuous_re.comp_continuousOn hg
  have hgR : IntervalIntegrable g volume (-R) R :=
    (hg.mono (by rw [uIcc_of_le (by linarith only [hR0])]; exact Icc_subset_Icc_right (le_max_left _ _))).intervalIntegrable
  have hRquad := hR A M ⟨ρ, hRρ', hA⟩
    (fun z hz => hAb z (mem_ball_zero_iff.mpr (hz ▸ hRρ')))
  have hre := (Complex.abs_re_le_norm _).trans hRquad
  have hreal : (∫ u in (-R)..R, g u).re = ∫ u in (-R)..R, (g u).re := by
    have horder : -R ≤ R := by linarith only [hR0]
    rw [intervalIntegral.integral_of_le horder, intervalIntegral.integral_of_le horder]
    exact (integral_re ((intervalIntegrable_iff_integrableOn_Ioc_of_le horder).mp hgR)).symm
  rw [Complex.sub_re, Complex.re_sum, hreal] at hre
  let K := M * (C + Cf)
  have hK : 0 ≤ K := mul_nonneg hM (add_nonneg hC hCf)
  have hgb : ∀ u ∈ Icc (-R) (max R L),
      |(g u).re| ≤ K * (1 + |u|) ^ (-(3 / 2) : ℝ) * airyEnv (u : ℂ) := by
    intro u hu
    have hW := henv (u : ℂ)
    have hF := hf (u : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at hW hF
    calc
      |(g u).re| ≤ ‖g u‖ := Complex.abs_re_le_norm _
      _ ≤ M * (‖Wtip P c d (u : ℂ)‖ + ‖fAiry (u : ℂ)‖) := by
        dsimp only [g]
        rw [norm_mul]
        exact mul_le_mul (hAb _ (hdom u hu)) (norm_sub_le _ _) (norm_nonneg _) hM
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (add_le_add hW hF) hM).trans_eq ?_
        dsimp only [K]
        ring
  have hleft : |∫ u in (-R)..(-S), (g u).re| ≤ 3 * K * (N : ℝ) ^ (-(4 / 3) : ℝ) := by
    obtain ⟨hs, hgap⟩ := UpperE8.zero_geom hN hRnext
    have hlen : |-S - -R| = R - S := by rw [abs_of_nonneg (by linarith only [hSR])]; ring
    calc
      |∫ u in (-R)..(-S), (g u).re| ≤ K * S ^ (-(3 / 2) : ℝ) * |-S - -R| := by
        rw [← Real.norm_eq_abs]
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro u hu
        rw [uIoc_of_le (neg_le_neg hSR.le)] at hu
        have hu0 : u < 0 := hu.2.trans_lt (neg_lt_zero.mpr hS0)
        have hb := hgb u ⟨hu.1.le, hu.2.trans
          ((neg_lt_zero.mpr hS0).le.trans (hR0.le.trans (le_max_left _ _)))⟩
        rw [abs_of_neg hu0, airyEnv_ofReal_neg hu0, mul_one] at hb
        rw [Real.norm_eq_abs]
        refine hb.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hS0 ?_ (by norm_num)) hK)
        linarith only [hu.2]
      _ ≤ _ := by
        rw [hlen, show K * S ^ (-(3 / 2) : ℝ) * (R - S) = K * ((R - S) * S ^ (-(3 / 2) : ℝ)) by ring]
        exact (mul_le_mul_of_nonneg_left (UpperE8.geom_err (by omega : 1 ≤ N) hs hSR.le hgap).1 hK).trans_eq (by ring)
  have hR10 : 10 ≤ R := hS.trans hSR.le
  have hmin : 10 ≤ min R L := le_min hR10 hL
  have hseg : uIcc R L ⊆ Icc (-R) (max R L) := by
    intro u hu
    exact ⟨(show -R ≤ min R L by linarith only [hmin, hR10]).trans hu.1, hu.2⟩
  have hright : |∫ u in R..L, (g u).re| ≤
      K * (N : ℝ) ^ (-(4 / 3) : ℝ) + K * L ^ (-2 : ℝ) := by
    refine (positive_segment hK hmin (hgRe.mono hseg) ?_).trans ?_
    · intro u hu
      have hu0 : 0 ≤ u := by linarith only [hmin, hu.1]
      have hb := hgb u (hseg (uIoc_subset_uIcc hu))
      rw [abs_of_nonneg hu0, airyEnv_ofReal_nonneg hu0] at hb
      exact hb.trans (by
        have hle : (1 + u) ^ (-(3 / 2) : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hu0]) (by norm_num)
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
      IntervalIntegrable (fun u => (g u).re) volume a b :=
    fun ha hb => (hgRe.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hmR : -R ∈ Icc (-R) (max R L) := ⟨le_rfl, (neg_le_self hR0.le).trans (le_max_left _ _)⟩
  have hmS : -S ∈ Icc (-R) (max R L) :=
    ⟨neg_le_neg hSR.le, (neg_nonpos.mpr hS0.le).trans (hR0.le.trans (le_max_left _ _))⟩
  have hRR : R ∈ Icc (-R) (max R L) := ⟨neg_le_self hR0.le, le_max_left _ _⟩
  have hmL : L ∈ Icc (-R) (max R L) := ⟨by linarith only [hR0, hL], le_max_right _ _⟩
  have he1 := integral_add_adjacent_intervals (hgi hmR hmS) (hgi hmS hRR)
  have he2 := integral_add_adjacent_intervals (hgi hmS hRR) (hgi hRR hmL)
  change |(∫ u in (airyZero N)..L, (g u).re) - _| ≤ _
  rw [haN, ← he2]
  have he3 : (∫ u in (-S)..R, (g u).re) =
      (∫ u in (-R)..R, (g u).re) - (∫ u in (-R)..(-S), (g u).re) := by
    linarith only [he1]
  rw [he3]
  refine (abs_le.mpr ⟨?_, ?_⟩)
  · linarith only [(abs_le.mp hre).1, (abs_le.mp hleft).2, (abs_le.mp hright).1]
  · linarith only [(abs_le.mp hre).2, (abs_le.mp hleft).1, (abs_le.mp hright).2]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad.sample_detuning_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample_detuning_exact

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad.real_window_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms real_window_quadrature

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
      M * ((C + Cvi) * |d| * (lam c + c⁻¹ * Real.log c) + 2 * C * c ^ (-(7 / 3) : ℝ)) := by
  let N := Nsplit P.toCutoffParams c
  let S := ∑' m : ℕ, Pi0 P c (m + 2) / (airyZero 1 - airyZero (m + 2))
  let w (e : ℝ) (n : ℕ) := g n * ((Wtip P c e (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2)
  let I (e : ℝ) := (∫ u : ℝ, (Wtip P c e (u : ℂ)).re) + e - ∑ n ∈ Finset.Icc 2 (2 * N), Pi0 P c n
  let J := (Wtip P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d
  obtain ⟨-, -, hsum, hv⟩ := vac_decomp P c d hN
  obtain ⟨-, -, -, hv0⟩ := vac_decomp P c 0 hN
  have hvd : d * S = J + I 0 - I d := by
    change I d = J + (∑' m : ℕ, Pi0 P c (2 * N + 1 + m)) - d * S at hv
    have hv0' : I 0 = (∑' m : ℕ, Pi0 P c (2 * N + 1 + m)) := by
      simpa only [I, h10, add_zero, zero_mul, zero_add, sub_zero] using hv0
    linarith only [hv, hv0']
  have hs : ∀ m : ℕ, 0 ≤ Pi0 P c (m + 2) / (airyZero 1 - airyZero (m + 2)) := fun m =>
    div_nonneg (pi0_nonneg _ _ _ (by omega)) (sub_nonneg.mpr (airyZero_anti le_rfl (by omega)))
  have hS : 0 ≤ S := tsum_nonneg hs
  have hI : ∀ e : ℝ, E8Cl2 rs C C' P c e →
      |I e| ≤ C * (|e| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ)) := fun _ he => he.2
  have hDS : |d| * S ≤ (C + Cvi) * |d| * (lam c + c⁻¹ * Real.log c) + 2 * C * c ^ (-(7 / 3) : ℝ) := by
    have hV0' := hI 0 hV0
    rw [abs_zero, zero_mul, zero_add] at hV0'
    rw [← abs_of_nonneg hS, ← abs_mul, hvd]
    calc
      |J + I 0 - I d| ≤ |J| + |I 0| + |I d| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith only [h1, hV0', hI d hV]
  have hsum_bound : ∑ n ∈ Finset.Icc 2 N, Pi0 P c n / (airyZero 1 - airyZero n) ≤ S := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [add_comm 2]
    exact hsum.sum_le_tsum _ fun m _ => hs m
  have hdiff : ∀ n ∈ Finset.Icc 2 N,
      |w d n - g n * Pi0 P c n| ≤ M * |d| * (Pi0 P c n / (airyZero 1 - airyZero n)) := by
    intro n hn
    have h2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn1 : airyZero n < airyZero 1 := airyZero_lt_of_lt le_rfl (by omega)
    have hgap : 0 < airyZero 1 - airyZero n := sub_pos.mpr hn1
    dsimp only [w]
    rw [sample_detuning_exact P c d h2, abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg 1),
      show -airyZero n - -airyZero 1 = airyZero 1 - airyZero n by ring,
      show g n * ((1 - d / (airyZero 1 - airyZero n)) * Pi0 P c n) - g n * Pi0 P c n =
        -(g n * d * (Pi0 P c n / (airyZero 1 - airyZero n))) by ring,
      abs_neg, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (pi0_nonneg _ _ _ h2) hgap.le)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg n hn) (abs_nonneg _))
      (div_nonneg (pi0_nonneg _ _ _ h2) hgap.le)
  change |(∑ n ∈ Finset.Icc 2 N, w d n) - ∑ n ∈ Finset.Icc 2 N, g n * Pi0 P c n| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 2 N, |w d n - g n * Pi0 P c n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 2 N, M * |d| * (Pi0 P c n / (airyZero 1 - airyZero n)) :=
      Finset.sum_le_sum hdiff
    _ ≤ M * (|d| * S) := by
      rw [← Finset.mul_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_bound (mul_nonneg hM (abs_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left hDS hM

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad.weighted_samples_detuning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_samples_detuning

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
  obtain ⟨Cf, hCf, hquad⟩ := real_window_quadrature
  refine ⟨Cf, hCf, ?_⟩
  intro P c d C rs C' Cvi M ρ L Δ A hC hM hL hLρ hN hS hRρ henv hq hV hV0 hA hAb hAr hA1 h1 h10
  let N := Nsplit P.toCutoffParams c
  let K := M * (C + Cf)
  let g (n : ℕ) := (A (airyZero n : ℂ)).re
  let w (n : ℕ) := (Wtip P c d (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2
  let E := C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N) +
    4 * K * (N : ℝ) ^ (-(4 / 3) : ℝ) + K * L ^ (-2 : ℝ)
  let I := ∫ u : ℝ in (airyZero N)..L,
    (A (u : ℂ)).re * ((Wtip P c d (u : ℂ)).re - (fAiry (u : ℂ)).re)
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
      change |airyZero (N + 1)| < ρ at hRρ
      rw [abs_of_neg (airyZero_neg (N + 1))] at hRρ
      rw [abs_of_neg (airyZero_neg k)]
      linarith only [hx, hnext, hRρ]
    exact (Complex.abs_re_le_norm _).trans
      (hAb (airyZero k : ℂ) (by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]))
  have hq' := hquad P (A := A) hC hM hL hLρ hN hS hRρ henv hq hA hAb
  have hiEq : I = ∫ u : ℝ in (airyZero N)..L,
      (A (u : ℂ) * (Wtip P c d (u : ℂ) - fAiry (u : ℂ))).re := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le horder] at hu
    simp only [Complex.mul_re, Complex.sub_re, hAr u hu, zero_mul, sub_zero]
  have hsEq : (∑ k ∈ Finset.Icc 1 N,
      (A (airyZero k : ℂ) * (Wtip P c d (airyZero k : ℂ) / (airyAi' (airyZero k) ^ 2 : ℝ))).re) =
      ∑ k ∈ Finset.Icc 1 N, g k * w k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [g, w, Complex.mul_re, hAr _ (hsite k hk), zero_mul, sub_zero, Complex.div_ofReal_re]
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  change |(∫ u : ℝ in (airyZero N)..L, (A (u : ℂ) * (Wtip P c d (u : ℂ) - fAiry (u : ℂ))).re) -
    ∑ k ∈ Finset.Icc 1 N,
      (A (airyZero k : ℂ) * (Wtip P c d (airyZero k : ℂ) / (airyAi' (airyZero k) ^ 2 : ℝ))).re| ≤ E at hq'
  rw [← hiEq, hsEq, hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hq'
  have hf : |g 1 * w 1 + d| ≤ M * (Cvi * |d| * (lam c + c⁻¹ * Real.log c)) + Δ * |d| := by
    rw [show g 1 * w 1 + d = g 1 * (w 1 + d) - (g 1 - 1) * d by ring]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul]
    exact add_le_add (mul_le_mul (hsiteM 1 (Finset.mem_Icc.mpr ⟨le_rfl, h18⟩)) h1 (abs_nonneg _) hM)
      (mul_le_mul_of_nonneg_right hA1 (abs_nonneg _))
  have hd := weighted_samples_detuning P h18 hM hV hV0 h1 h10
    (g := g) (fun n hn => hsiteM n (Finset.mem_Icc.mpr
      ⟨(le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hn).1), (Finset.mem_Icc.mp hn).2⟩))
  change |I + d - ∑ k ∈ Finset.Icc 2 N, g k * Pi0 P c k| ≤ _
  calc
    _ = |(I - (g 1 * w 1 + ∑ k ∈ Finset.Icc 2 N, g k * w k)) + (g 1 * w 1 + d) +
      ((∑ k ∈ Finset.Icc 2 N, g k * w k) - ∑ k ∈ Finset.Icc 2 N, g k * Pi0 P c k)| := by ring_nf
    _ ≤ E + (M * (Cvi * |d| * (lam c + c⁻¹ * Real.log c)) + Δ * |d|) +
      M * ((C + Cvi) * |d| * (lam c + c⁻¹ * Real.log c) + 2 * C * c ^ (-(7 / 3) : ℝ)) :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hq' hf)) hd)
    _ = _ := by dsimp only [E, N, K]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad.real_window_comb_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms real_window_comb_samples

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad
