module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPWin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPHypA
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFPEq

/-! # A5 defect: the comb integral is the Airy finite part of the chart amplitude

`i1_shifted`: the `x`-integral `∫_{lo}^{hi} w(x) Re f_Airy(-κσ(x)) κσ'(x) dx` of the E10 comb weight (`A(-κσ x) = w x`, `A` holomorphic on `B(0,R)`, Taylor clause) equals
`airyWindowFinitePart Au (Au 0) Au'(0) W` for any `C¹` amplitude `Au` that agrees with `w ↦ Re A(-(w + e w))` on `(0, W]`, up to
`K (pairing error + shift error)` (`window_I1_pairing`, `hyp_of_trace`, `fp_shift_unif`, `fp_eq_of_eq`), with `κσ(hi) = W + e W`.
Class: proved. -/

@[expose] public section

open Set Metric MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI1

open UpperA5WindowAiry UpperA5WindowFinitePart UpperA5FPJet UpperA5FPShift UpperA5FPHypA UpperA5FPFPEq UpperA5FPExt
  UpperA5FPWin UpperDesign FormalResearch.Special

theorem i1_shifted : ∃ K : ℝ, 0 < K ∧ ∀ {A : ℂ → ℂ} {R M D η κ : ℝ} {α β : ℂ} {σ σ' wf e Au : ℝ → ℝ}
    {lo hi W e0 δ1 δ2 : ℝ}, 0 < κ → 0 < R → lo ≤ hi →
    DifferentiableOn ℂ A (ball 0 R) → (∀ z ∈ ball (0 : ℂ) R, ‖A z‖ ≤ M) →
    (∀ u ∈ ball (0 : ℂ) R, ‖A u - α - β * u‖ ≤ D * (1 + ‖u‖ ^ 2) + η) → 0 ≤ D → 0 ≤ η →
    (∀ x ∈ Icc lo hi, HasDerivAt σ (σ' x) x) → ContinuousOn σ' (Icc lo hi) → (∀ x ∈ Icc lo hi, 0 < σ' x) →
    (∀ x ∈ Icc lo hi, A ((-(κ * σ x) : ℝ) : ℂ) = (wf x : ℂ)) → (∀ x ∈ Icc lo hi, |κ * σ x| < R) →
    κ * σ lo ≤ -10 → 10 ≤ κ * σ hi → κ * σ hi ≤ R / 2 →
    2 ≤ W → 2 * W + 2 < R → ContDiff ℝ 2 e → 0 ≤ e0 → e0 ≤ 1 / 4 → 0 ≤ δ1 → δ1 ≤ 1 / 4 → 0 ≤ δ2 →
    (∀ w ∈ Icc (0 : ℝ) W, |e w| ≤ e0 ∧ |deriv e w| ≤ δ1 ∧ |deriv (deriv e) w| ≤ δ2) →
    κ * σ hi = W + e W → ContDiff ℝ 1 Au → (∀ w ∈ Ioc (0 : ℝ) W, Au w = (A ((-(w + e w) : ℝ) : ℂ)).re) →
    |(∫ x in lo..hi, wf x * (fAiry ((-(κ * σ x) : ℝ) : ℂ)).re * (κ * σ' x)) -
        airyWindowFinitePart Au (Au 0) (deriv Au 0) W| ≤
      K * (25 * M / R ^ 2 * (1 + Real.log (κ * σ hi)) + |realTrace A 0| * (κ * σ hi) ^ (-2 : ℝ) +
        |(-(deriv A 0).re)| / (κ * σ hi) + (|realTrace A 0| + |(-(deriv A 0).re)|) / (κ * σ lo) ^ 2 +
        (|realTrace A 0| * e0 * W ^ (-(3 / 2) : ℝ) +
          (|(-(deriv A 0).re)| + 6 * (D * (1 + (2 * W + 1) ^ 2) + η) / W ^ 2) *
            (e0 * W ^ (-(1 / 2) : ℝ) + δ1 * W ^ (1 / 2 : ℝ) + δ2 * W ^ (3 / 2 : ℝ)) +
          6 * (D * (1 + (2 * W + 1) ^ 2) + η) / W ^ 2 * (1 + e0 * W ^ (1 / 2 : ℝ) + δ1 * W ^ (3 / 2 : ℝ)))) := by
  obtain ⟨K1, hK1, hP⟩ := window_I1_pairing
  obtain ⟨K2, hK2, hS⟩ := fp_shift_unif
  refine ⟨K1 + K2 + 1, by positivity, ?_⟩
  intro A R M D η κ α β σ σ' wf e Au lo hi W e0 δ1 δ2 hκ hR hlh hA hM hE hD hη hσ hσ'c hσ'p hw hwin hlo hhi hhiR
    hW hWR he he0 he0' hδ1 hδ1' hδ2 heb hS' hAu1 hAu
  have hpair := hP hκ hR hlh hA hM hσ hσ'c hσ'p hw hwin hlo hhi hhiR
  obtain ⟨Ae, hH, hAe⟩ := hyp_of_trace hA hE hD hW hWR he he0 he0' hδ1 hδ1' hδ2 heb
  have hshift := hS hH
  -- identify the traces
  have hAe0 : ∀ v : ℝ, |v| < W + 2 → Ae v = realTrace A v := hAe
  have hR0 : (0 : ℝ) < W + 2 := by linarith only [hW]
  have hd0 : deriv Ae 0 = -(deriv A 0).re := by
    have hag : ∀ x : ℝ, |x| < W + 2 → Ae x = realTrace A x := hAe
    have hopen : IsOpen {y : ℝ | |y| < W + 2} := isOpen_lt continuous_abs continuous_const
    have : deriv Ae 0 = deriv (realTrace A) 0 :=
      Filter.EventuallyEq.deriv_eq (by
        filter_upwards [hopen.mem_nhds (by simpa using hR0)] with y hy using hag y hy)
    rw [this]
    have := (hasDerivAt_realTrace hA (v := 0) (by rw [abs_zero]; linarith only [hR, hW, hWR])).deriv
    simpa using this
  have hAe00 : Ae 0 = realTrace A 0 := hAe0 0 (by rw [abs_zero]; linarith only [hW])
  -- the finite parts at the hat endpoint
  have hVW : κ * σ hi ≤ W + 1 := by
    have := (abs_le.mp (heb W ⟨by linarith only [hW], le_rfl⟩).1).2
    linarith only [hS', this, he0']
  have hVW' : -(W + 2) < κ * σ hi := by
    have := (abs_le.mp (heb W ⟨by linarith only [hW], le_rfl⟩).1).1
    linarith only [hS', this, he0', hW]
  have hFPeq : airyWindowFinitePart (realTrace A) (realTrace A 0) (-(deriv A 0).re) (κ * σ hi) =
      airyWindowFinitePart Ae (realTrace A 0) (-(deriv A 0).re) (W + e W) := by
    rw [← hS']
    unfold airyWindowFinitePart
    congr 1
    have hVpos : 0 ≤ κ * σ hi := by linarith only [hhi]
    rw [intervalIntegral.integral_of_le hVpos, intervalIntegral.integral_of_le hVpos]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    have hvW : |v| < W + 2 := by
      rw [abs_lt]; constructor <;> linarith only [hv.1, hv.2, hVW]
    rw [hAe0 v hvW]
  -- identify `Au` with the shifted trace
  have hshiftC : ContDiff ℝ 2 (shiftF Ae e) := hH.contDiff_shiftF
  have hAuEq : ∀ w ∈ Ioc (0 : ℝ) W, Au w = shiftF Ae e w := by
    intro w hw
    rw [hAu w hw]
    have hwb := (heb w ⟨hw.1.le, hw.2⟩).1
    have hv : |w + e w| < W + 2 := by
      rw [abs_lt]; have := abs_le.mp hwb; constructor <;> linarith only [this.1, this.2, hw.1, hw.2, he0', hW]
    show _ = Ae (w + e w)
    rw [hAe0 _ hv]
    simp only [realTrace, neg_add_rev, neg_neg]
  have hfpAu := fp_eq_of_eq (by linarith only [hW] : 0 < W) hAu1 (hshiftC.of_le (by norm_num)) hAuEq
  -- assemble
  rw [hfpAu]
  have e1 : airyWindowFinitePart (shiftF Ae e) (shiftF Ae e 0) (deriv (shiftF Ae e) 0) W =
      airyWindowFinitePart (fun w => Ae (w + e w)) (Ae (0 + e 0)) (deriv (fun w => Ae (w + e w)) 0) W := rfl
  rw [e1]
  rw [hAe00, hd0] at hshift
  set X := ∫ x in lo..hi, wf x * (fAiry ((-(κ * σ x) : ℝ) : ℂ)).re * (κ * σ' x) with hX
  set P := 25 * M / R ^ 2 * (1 + Real.log (κ * σ hi)) + |realTrace A 0| * (κ * σ hi) ^ (-2 : ℝ) +
        |(-(deriv A 0).re)| / (κ * σ hi) + (|realTrace A 0| + |(-(deriv A 0).re)|) / (κ * σ lo) ^ 2 with hPdef
  set Q := (|realTrace A 0| * e0 * W ^ (-(3 / 2) : ℝ) +
          (|(-(deriv A 0).re)| + 6 * (D * (1 + (2 * W + 1) ^ 2) + η) / W ^ 2) *
            (e0 * W ^ (-(1 / 2) : ℝ) + δ1 * W ^ (1 / 2 : ℝ) + δ2 * W ^ (3 / 2 : ℝ)) +
          6 * (D * (1 + (2 * W + 1) ^ 2) + η) / W ^ 2 * (1 + e0 * W ^ (1 / 2 : ℝ) + δ1 * W ^ (3 / 2 : ℝ))) with hQdef
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hR))
  have hS0 : 0 < κ * σ hi := by linarith only [hhi]
  have hW0 : 0 < W := by linarith only [hW]
  have hlog : 0 ≤ Real.log (κ * σ hi) := Real.log_nonneg (by linarith only [hhi])
  have hP0 : 0 ≤ P := by
    have := abs_nonneg (realTrace A 0); have := abs_nonneg (-(deriv A 0).re)
    have p1 : 0 ≤ (κ * σ hi) ^ (-2 : ℝ) := Real.rpow_nonneg hS0.le _
    positivity
  have hQ0 : 0 ≤ Q := by
    have := abs_nonneg (realTrace A 0); have := abs_nonneg (-(deriv A 0).re)
    have p1 := Real.rpow_pos_of_pos hW0 (-(3 / 2) : ℝ)
    have p2 := Real.rpow_pos_of_pos hW0 (-(1 / 2) : ℝ)
    have p3 := Real.rpow_pos_of_pos hW0 (1 / 2 : ℝ)
    have p4 := Real.rpow_pos_of_pos hW0 (3 / 2 : ℝ)
    have hB : 0 ≤ 6 * (D * (1 + (2 * W + 1) ^ 2) + η) / W ^ 2 := by positivity
    positivity
  have h1 : |X - airyWindowFinitePart Ae (realTrace A 0) (-(deriv A 0).re) (W + e W)| ≤ K1 * P := by
    rw [← hFPeq]; exact hpair
  have h2 : |airyWindowFinitePart (fun w => Ae (w + e w)) (Ae (0 + e 0)) (deriv (fun w => Ae (w + e w)) 0) W -
      airyWindowFinitePart Ae (realTrace A 0) (-(deriv A 0).re) (W + e W)| ≤ K2 * Q := hshift
  have h3 := abs_sub_comm (airyWindowFinitePart (fun w => Ae (w + e w)) (Ae (0 + e 0)) (deriv (fun w => Ae (w + e w)) 0) W)
    (airyWindowFinitePart Ae (realTrace A 0) (-(deriv A 0).re) (W + e W))
  have h4 : X - airyWindowFinitePart (fun w => Ae (w + e w)) (Ae (0 + e 0)) (deriv (fun w => Ae (w + e w)) 0) W =
      (X - airyWindowFinitePart Ae (realTrace A 0) (-(deriv A 0).re) (W + e W)) +
      (airyWindowFinitePart Ae (realTrace A 0) (-(deriv A 0).re) (W + e W) -
        airyWindowFinitePart (fun w => Ae (w + e w)) (Ae (0 + e 0)) (deriv (fun w => Ae (w + e w)) 0) W) := by ring
  rw [h4]
  refine (abs_add_le _ _).trans ?_
  rw [h3] at h2
  nlinarith only [h1, h2, hP0, hQ0, hK1, hK2]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI1.i1_shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms i1_shifted

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI1
