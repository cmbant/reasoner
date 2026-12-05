module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL5Diff
public import FormalResearch.ModularBootstrap.Spin.SpinZL4
public import FormalResearch.ModularBootstrap.Spin.SpinZFullPairing
public import FormalResearch.ModularBootstrap.Spin.SpinZEqL17

/-!
# SPIN-Z Part L (L8, `spinnotes:L5`(2)): the four displays of `eq:L28`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.5 (`spinnotes:L5`),
part (2), `eq:L28`. With `H_n = nuTildeHn a Φ (6K) (3K)` (`eq:L26`, `K = ⌈10 log a⌉`), `ν̃_V`, the
test `Φ` swap-symmetric (automatic for `SpinTestClass`, `spinEvalT_swap`), feasible on
`Ω_0^ℤ(T)` (`Φ ≥ 0` on `narOmega ∩ {t ≥ T}`), `Φ_vac ≥ -a^{-42}` and the normalisation
`M[Φ] = ∫|Φ| dμ_+ = 1`:

1. `∫_{t≤10a} |H_n| dν̃_V ≤ 1 + C a^{-42}`;
2. `∫_{t≤10a} H_n dν̃_V ≤ C a^{-42}`;
3. `∫_{T≤t≤10a} (H_n)_- dν̃_V ≤ C a^{-42}`;
4. `∫_{t<T} (H_n)_- dν̃_V ≥ 1/2 - C a^{-42}`.

Proof route (the paper's, with each step a Lean lemma):
* `spinZ_eqL28_shift_integral` (`∫_{t≤10a}|H_n - Φ| dν̃_V ≤ 7 a^{-42} ∫_{t≤10a+2(N+M)}|Φ| dν̃_V`);
* `spinZ_diffV_le` (`SpinZL5Diff`: `∫|Φ| d(ν̃_V - ν_V) ≤ C a^{-42} M[Φ]`, the density bound
  `D_0(2u) ≤ 8π²u`);
* the pairing `spinZ_muRef_pairing_full`, `spinZ_eqL17` (`|σ_err|`), `spinZ_eqL13_full` (half mass);
* `eqL24a_beff` (the `dB_eff` half of `eq:L24a`, against `B_eff` only).

The `ν_V`-half of `eq:L24a` (`L4PartIBoxSlice`) is **not used**: the signed `ν_V` bound follows from
the pairing and the `B_eff` bound alone. Named inputs: `SpinZAuxEnclosure` (the certified endpoint
inequalities of `eqL24a_beff`, as in `spinZ_L4`).
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set Filter

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: generic measure-theoretic helpers -/

lemma integrable_of_lintegral_ofReal_lt {μ : Measure (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (h : ∫⁻ p, ENNReal.ofReal |g p| ∂μ < ⊤) : Integrable g μ := by
  refine ⟨hg.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simpa [Real.enorm_eq_ofReal_abs] using h

lemma real_integral_le_of_lintegral {μ : Measure (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} (hg : Integrable g μ)
    (hnn : ∀ p, 0 ≤ g p) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ p, ENNReal.ofReal (g p) ∂μ ≤ ENNReal.ofReal c) : ∫ p, g p ∂μ ≤ c := by
  have h1 := ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hnn)
  rw [← h1] at h
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 h

/-- The support of `ν̃_V` is in `narOmega` (the slices sit on `sliceMap J (Ioi |J|)`). -/
lemma nuTildeV_omega (a : ℝ) : nuTildeV a narOmegaᶜ = 0 := by
  have hmeas : Measurable (narOmegaᶜ.indicator (1 : ℝ × ℝ → ENNReal)) :=
    measurable_one.indicator measurableSet_narOmega.compl
  rw [← lintegral_indicator_one measurableSet_narOmega.compl, lintegral_nuTildeV a hmeas]
  refine ENNReal.tsum_eq_zero.2 fun J => ?_
  refine (setLIntegral_congr_fun measurableSet_Ioi (fun E hE => ?_)).trans lintegral_zero
  have hE' : |(J : ℝ)| < E := hE
  have hmem : sliceMap J E ∈ narOmega := sliceMap_mem_narOmega hE'
  have hnot : sliceMap J E ∉ narOmegaᶜ := by simpa using hmem
  rw [Set.indicator_of_notMem hnot]
  simp

/-- `ν̃_V` is carried by `narOmega`, so its `a.e.` points lie in `narOmega`. -/
lemma ae_nuTildeV_mem (a : ℝ) : ∀ᵐ p ∂(nuTildeV a), p ∈ narOmega := ae_iff.2 (nuTildeV_omega a)

lemma ae_nuV_mem (a : ℝ) : ∀ᵐ p ∂(nuV a), p ∈ narOmega := ae_iff.2 (nuV_omega a)

lemma ae_muPlus_mem (a : ℝ) : ∀ᵐ p ∂(muPlus a), p ∈ narOmega := ae_iff.2 (muPlus_omega a)

lemma ae_narainBeff_mem (a : ℝ) : ∀ᵐ p ∂(narainBeff a), p ∈ narOmega :=
  ae_iff.2 (narainBeff_omega (a := a))

/-- The slice `{t < T}` may be taken inside `narOmega` for any measure carried by `narOmega`. -/
lemma setIntegral_inter_omega {μ : Measure (ℝ × ℝ)} (h : ∀ᵐ p ∂μ, p ∈ narOmega)
    (T : ℝ) (g : ℝ × ℝ → ℝ) :
    ∫ p in {p : ℝ × ℝ | p.1 + p.2 < T}, g p ∂μ =
      ∫ p in narOmega ∩ {p : ℝ × ℝ | p.1 + p.2 < T}, g p ∂μ := by
  have hN : μ narOmegaᶜ = 0 := ae_iff.1 h
  refine setIntegral_congr_set (ae_eq_set.2 ⟨measure_mono_null ?_ hN,
    measure_mono_null (fun p hp => absurd hp.1.2 hp.2) measure_empty⟩)
  intro p hp hpN
  exact hp.2 ⟨hpN, hp.1⟩



/-! ### Section 2: decay constants (`a^{-42}` absorption) -/

/-- `a³ e^{-17√a} ≤ K a^{-42}` for large `a` (`eq:L17` absorbed). -/
lemma decay_L17 : ∃ A K : ℝ, 0 < K ∧ ∀ a : ℝ, A ≤ a →
    a ^ 3 * Real.exp (-17 * Real.sqrt a) ≤ K * (a ^ 42)⁻¹ := by
  obtain ⟨A, hA⟩ := exp_decay_pow 90 (c := (17 : ℝ)) (by norm_num)
  refine ⟨max 1 (A ^ 2), 1 / 17 ^ 90, by positivity, fun a ha => ?_⟩
  have ha1 : (1 : ℝ) ≤ a := le_trans (le_max_left _ _) ha
  have ha2 : A ^ 2 ≤ a := le_trans (le_max_right _ _) ha
  have hsa : A ≤ Real.sqrt a := le_trans (le_abs_self A) (Real.abs_le_sqrt ha2)
  have h := hA (Real.sqrt a) hsa
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by linarith)
  have hpow : Real.sqrt a ^ 90 = a ^ 45 := by
    rw [show (90 : ℕ) = 2 * 45 from rfl, pow_mul, hsq]
  rw [hpow] at h
  have hpos : 0 < a ^ 42 := by positivity
  have e : a ^ 3 * Real.exp (-17 * Real.sqrt a) =
      (a ^ 42)⁻¹ * (a ^ 45 * Real.exp (-(17 * Real.sqrt a))) := by
    rw [show (-17 : ℝ) * Real.sqrt a = -(17 * Real.sqrt a) by ring]
    field_simp
  rw [e]
  calc (a ^ 42)⁻¹ * (a ^ 45 * Real.exp (-(17 * Real.sqrt a)))
      ≤ (a ^ 42)⁻¹ * (1 / 17 ^ 90) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 / 17 ^ 90 * (a ^ 42)⁻¹ := mul_comm _ _

/-- `a⁶ log(2+a) e^{-a/20} ≤ K a^{-42}` for large `a` (the `B_eff` tail of `eq:L24a`). -/
lemma decay_L24 : ∃ A K : ℝ, 0 < K ∧ ∀ a : ℝ, A ≤ a →
    a ^ 6 * Real.log (2 + a) * Real.exp (-(a / 20)) ≤ K * (a ^ 42)⁻¹ := by
  obtain ⟨A, hA⟩ := exp_decay_pow 49 (c := (1 / 20 : ℝ)) (by norm_num)
  refine ⟨max 1 A, 2 * (1 / (1 / 20 : ℝ)) ^ 49, by positivity, fun a ha => ?_⟩
  have ha1 : (1 : ℝ) ≤ a := le_trans (le_max_left _ _) ha
  have haA : A ≤ a := le_trans (le_max_right _ _) ha
  have h := hA a haA
  have hlog : Real.log (2 + a) ≤ 2 * a := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + a by linarith)
    linarith
  have hexp : Real.exp (-(a / 20)) = Real.exp (-((1 / 20 : ℝ) * a)) := by
    congr 1; ring
  have hpos : 0 < a ^ 42 := by positivity
  have h1 : a ^ 6 * Real.log (2 + a) * Real.exp (-(a / 20)) ≤
      (a ^ 42)⁻¹ * (2 * (a ^ 49 * Real.exp (-((1 / 20 : ℝ) * a)))) := by
    have hl0 : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
    have hexp0 : 0 ≤ Real.exp (-(a / 20)) := (Real.exp_pos _).le
    have e : (a ^ 42)⁻¹ * (2 * (a ^ 49 * Real.exp (-((1 / 20 : ℝ) * a)))) =
        2 * a ^ 7 * Real.exp (-(a / 20)) := by
      rw [hexp]
      field_simp
    rw [e]
    have : a ^ 6 * Real.log (2 + a) ≤ 2 * a ^ 7 := by
      have : a ^ 6 * Real.log (2 + a) ≤ a ^ 6 * (2 * a) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hexp0]
  refine h1.trans ?_
  calc (a ^ 42)⁻¹ * (2 * (a ^ 49 * Real.exp (-((1 / 20 : ℝ) * a))))
      ≤ (a ^ 42)⁻¹ * (2 * (1 / (1 / 20 : ℝ)) ^ 49) :=
        mul_le_mul_of_nonneg_left (by linarith [h]) (by positivity)
    _ = 2 * (1 / (1 / 20 : ℝ)) ^ 49 * (a ^ 42)⁻¹ := by ring

/-! ### Section 3: the pairing and the `ν_V`-mass of `Φ` -/

/-- `∫Φ dμ_+ ≤ -Φ_vac + ∫|Φ| d|σ_err|` (signed pairing of `μ_ref = μ_+ + σ_err`). -/
lemma integral_muPlus_le {a : ℝ} (ha : 100 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    ∫ p, spinEvalT Φ p ∂(muPlus a) ≤
      -spinPhiVac a Φ + ∫ p, |spinEvalT Φ p| ∂(sigmaErrAbs a) := by
  obtain ⟨hp, hn, hpair⟩ := spinZ_muRef_pairing_full ha hΦ
  have ha2 : (2 : ℝ) ≤ a := by linarith
  obtain ⟨_, _, hL0b⟩ := spinZ_L0b_part1 ha2
  have hF_mu : Integrable (spinEvalT Φ) (muPlus a) := (hL0b hΦ).1
  have hσp : Integrable (spinEvalT Φ) (sigmaErrPos a) :=
    hp.mono_measure (Measure.le_add_left le_rfl)
  have e1 : ∫ p, spinEvalT Φ p ∂(muRefPos a) =
      ∫ p, spinEvalT Φ p ∂(muPlus a) + ∫ p, spinEvalT Φ p ∂(sigmaErrPos a) :=
    integral_add_measure hF_mu hσp
  have e2 : muRefIntegral a (spinEvalT Φ) =
      ∫ p, spinEvalT Φ p ∂(muRefPos a) - ∫ p, spinEvalT Φ p ∂(sigmaErrNeg a) := rfl
  have e3 : ∫ p, |spinEvalT Φ p| ∂(sigmaErrAbs a) =
      ∫ p, |spinEvalT Φ p| ∂(sigmaErrPos a) + ∫ p, |spinEvalT Φ p| ∂(sigmaErrNeg a) :=
    integral_add_measure hσp.abs hn.abs
  have f1 : ∫ p, spinEvalT Φ p ∂(sigmaErrNeg a) ≤ ∫ p, |spinEvalT Φ p| ∂(sigmaErrNeg a) :=
    integral_mono hn hn.abs (fun p => le_abs_self _)
  have f2 : -∫ p, spinEvalT Φ p ∂(sigmaErrPos a) ≤ ∫ p, |spinEvalT Φ p| ∂(sigmaErrPos a) := by
    rw [← integral_neg]
    exact integral_mono hσp.neg hσp.abs (fun p => neg_le_abs _)
  rw [e2] at hpair
  linarith

/-- The `ν_V`-mass and the `B_eff`-correction: `∫Φ dν_V ≤ ∫Φ dμ_+ + ∫_{t<T}|Φ| dB_eff`,
for `Φ ≥ 0` on `narOmega ∩ {t ≥ T}`. -/
lemma integral_nuV_le {a T : ℝ} (ha : 100 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (hnonneg : ∀ p : ℝ × ℝ, p ∈ narOmega → T ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) :
    ∫ p, spinEvalT Φ p ∂(nuV a) ≤
      ∫ p, spinEvalT Φ p ∂(muPlus a) +
        ∫ p in {p : ℝ × ℝ | p.1 + p.2 < T}, |spinEvalT Φ p| ∂(narainBeff a) := by
  have ha2 : (2 : ℝ) ≤ a := by linarith
  obtain ⟨_, _, hL0b⟩ := spinZ_L0b_part1 ha2
  have hF_mu : Integrable (spinEvalT Φ) (muPlus a) := (hL0b hΦ).1
  have hFν : Integrable (spinEvalT Φ) (nuV a) := hF_mu.mono_measure (Measure.le_add_right le_rfl)
  have hFB : Integrable (spinEvalT Φ) (narainBeff a) :=
    hF_mu.mono_measure (Measure.le_add_left le_rfl)
  have e1 : ∫ p, spinEvalT Φ p ∂(muPlus a) =
      ∫ p, spinEvalT Φ p ∂(nuV a) + ∫ p, spinEvalT Φ p ∂(narainBeff a) :=
    integral_add_measure hFν hFB
  set A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 < T} with hA
  have hAm : MeasurableSet A := measurableSet_lt (measurable_fst.add measurable_snd) measurable_const
  have e2 : ∫ p, spinEvalT Φ p ∂(narainBeff a) =
      ∫ p in A, spinEvalT Φ p ∂(narainBeff a) + ∫ p in Aᶜ, spinEvalT Φ p ∂(narainBeff a) :=
    (integral_add_compl hAm hFB).symm
  have hcompl : 0 ≤ ∫ p in Aᶜ, spinEvalT Φ p ∂(narainBeff a) := by
    refine setIntegral_nonneg_of_ae_restrict ?_
    refine (ae_restrict_iff' hAm.compl).2 ?_
    filter_upwards [ae_narainBeff_mem a] with p hp hpA
    apply hnonneg p hp
    exact not_lt.1 hpA
  have hlow : -∫ p in A, |spinEvalT Φ p| ∂(narainBeff a) ≤ ∫ p in A, spinEvalT Φ p ∂(narainBeff a) := by
    rw [← integral_neg]
    exact integral_mono hFB.abs.neg.restrict (hFB.restrict) (fun p => neg_abs_le _)
  linarith



/-! ### Section 4: the four displays of `eq:L28` -/

/-- Pointwise: for `F ≥ 0`, `(-H)^+ ≤ |H - F|`. -/
lemma max_neg_le_abs_sub {H F : ℝ} (hF : 0 ≤ F) : max (-H) 0 ≤ |H - F| := by
  have h1 := neg_abs_le (H - F)
  have h2 := abs_nonneg (H - F)
  exact max_le (by linarith) h2

/-- Pointwise: `(-F)^+ ≤ (-H)^+ + |H - F|` for all reals. -/
lemma max_neg_le_add_abs_sub (H F : ℝ) : max (-F) 0 ≤ max (-H) 0 + |H - F| := by
  have h1 := le_abs_self (H - F)
  have h2 := le_max_left (-H) 0
  have h3 := le_max_right (-H) 0
  exact max_le (by linarith) (by linarith [abs_nonneg (H - F)])

/-- **`eq:L28`, `spinnotes:L5`(2)**: the four displays. -/
theorem spinZ_L5_eqL28 (E : SpinZAuxEnclosure) :
    ∃ a₀ C : ℝ, 0 < C ∧ 100 ≤ a₀ ∧ ∀ a : ℝ, a₀ ≤ a → ∀ T : ℝ, T ≤ (kappaStar + 1 / 100) * a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      (∀ p : ℝ × ℝ, p ∈ narOmega → T ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) →
      -(a ^ 42)⁻¹ ≤ spinPhiVac a Φ →
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) = 1 →
      (∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a) ≤ ENNReal.ofReal (1 + C * (a ^ 42)⁻¹)) ∧
      (∫ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
          nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p ∂(nuTildeV a)
            ≤ C * (a ^ 42)⁻¹) ∧
      (∫⁻ p in {p : ℝ × ℝ | T ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 10 * a},
          ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p) 0)
            ∂(nuTildeV a) ≤ ENNReal.ofReal (C * (a ^ 42)⁻¹)) ∧
      ENNReal.ofReal (1 / 2 - C * (a ^ 42)⁻¹) ≤
        ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T},
          ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p) 0)
            ∂(nuTildeV a) := by
  obtain ⟨Cd, a₂, hCd, ha₂, hdiff⟩ := spinZ_diffV_le
  obtain ⟨a₁, C₁, hC₁, h28⟩ := spinZ_eqL28_shift_integral
  obtain ⟨C4, hC4, hL17⟩ := spinZ_eqL17
  obtain ⟨Cb, P, hCb, hP, hbeff⟩ := eqL24a_beff E
  obtain ⟨A17, K17, hK17, hd17⟩ := decay_L17
  obtain ⟨A24, K24, hK24, hd24⟩ := decay_L24
  set Q : ℝ := (1 + (√(0.004 : ℝ))⁻¹) ^ P with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set Kb : ℝ := Cb * Q * K24 with hKb
  have hKb0 : 0 ≤ Kb := by rw [hKb]; exact mul_nonneg (mul_nonneg hCb.le hQ0) hK24.le
  set E1 : ℝ := 1 + C4 * K17 + Kb with hE1
  have hE1_nn : 0 ≤ E1 := by
    have : 0 ≤ Kb := by rw [hKb]; have := hCb; positivity
    have : 0 ≤ C4 := hC4.le
    rw [hE1]; positivity
  set Kf : ℝ := (1 + C4 * K17) / 2 + Kb with hKf
  set C : ℝ := E1 + Cd + C₁ + C₁ * Cd + 1 with hC
  have hCpos : 0 < C := by
    have : 0 ≤ Cd := hCd.le
    have : 0 ≤ C₁ := hC₁.le
    rw [hC]; positivity
  set a₀ : ℝ := max (max (max 100 A17) (max A24 1)) (max (max a₁ a₂) (2 * C + 1)) with ha₀def
  have h100a₀ : 100 ≤ a₀ := by simp [ha₀def, le_max_iff]
  have hA17a₀ : A17 ≤ a₀ := by simp [ha₀def, le_max_iff]
  have hA24a₀ : A24 ≤ a₀ := by simp [ha₀def, le_max_iff]
  have h1a₀ : 1 ≤ a₀ := by simp [ha₀def, le_max_iff]
  have ha₁a₀ : a₁ ≤ a₀ := by simp [ha₀def, le_max_iff]
  have ha₂a₀ : a₂ ≤ a₀ := by simp [ha₀def, le_max_iff]
  have h2Ca₀ : 2 * C + 1 ≤ a₀ := by simp [ha₀def, le_max_iff]
  refine ⟨a₀, C, hCpos, h100a₀, fun a ha T hTa Φ hΦ hnonneg hvac hM => ?_⟩
  have h100 : 100 ≤ a := le_trans h100a₀ ha
  have hA17a : A17 ≤ a := le_trans hA17a₀ ha
  have hA24a : A24 ≤ a := le_trans hA24a₀ ha
  have ha1 : (1 : ℝ) ≤ a := le_trans h1a₀ ha
  have ha₁a : a₁ ≤ a := le_trans ha₁a₀ ha
  have ha₂a : a₂ ≤ a := le_trans ha₂a₀ ha
  have h2Ca : 2 * C + 1 ≤ a := le_trans h2Ca₀ ha
  have ha2 : (2 : ℝ) ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hκ1 : kappaStar < 1 := kappaStar_lt_one
  have hT10 : T ≤ 10 * a := hTa.trans (mul_le_mul_of_nonneg_right (by linarith) ha0.le)
  set x : ℝ := (a ^ 42)⁻¹ with hx_def
  have hx0 : 0 < x := by rw [hx_def]; positivity
  have ha42 : a ≤ a ^ 42 := le_self_pow₀ ha1 (by norm_num)
  have hxa : x * a ≤ 1 := by
    rw [hx_def]
    calc (a ^ 42)⁻¹ * a ≤ (a ^ 42)⁻¹ * a ^ 42 := mul_le_mul_of_nonneg_left ha42 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hx1 : x ≤ 1 := (le_mul_of_one_le_right hx0.le ha1).trans hxa
  have hCx : C * x ≤ 1 / 2 := by
    have h2 : 2 * C * x ≤ a * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
    have h3 : a * x = x * a := mul_comm _ _
    linarith
  -- the test function
  have hEval_cont : Continuous (spinEvalT Φ) := continuous_spinEvalT hΦ
  have hF_meas : Measurable (spinEvalT Φ) := hEval_cont.measurable
  set F : ℝ × ℝ → ℝ := spinEvalT Φ with hF_def
  have hswap : ∀ x y : ℝ, F (y, x) = F (x, y) := fun x y => spinEvalT_swap hΦ y x
  have ha2' : (2 : ℝ) ≤ a := ha2
  obtain ⟨_, _, hL0b⟩ := spinZ_L0b_part1 ha2'
  have hF_mu : Integrable F (muPlus a) := (hL0b hΦ).1
  have hFabs_mu : Integrable (fun p => |F p|) (muPlus a) := (hL0b hΦ).2.1
  have hFν : Integrable F (nuV a) := hF_mu.mono_measure (Measure.le_add_right le_rfl)
  have hFB : Integrable F (narainBeff a) := hF_mu.mono_measure (Measure.le_add_left le_rfl)
  have hμ_lin : ∫⁻ p, ENNReal.ofReal |F p| ∂(muPlus a) = ENNReal.ofReal 1 := by
    rw [← hM, ofReal_integral_eq_lintegral_ofReal hFabs_mu (Eventually.of_forall fun _ => abs_nonneg _)]
  have hν_le : ∫⁻ p, ENNReal.ofReal |F p| ∂(nuV a) ≤ ENNReal.ofReal 1 := by
    rw [← hμ_lin]
    exact lintegral_mono' (Measure.le_add_right le_rfl) le_rfl
  have hdiff' : ∫⁻ p, ENNReal.ofReal |F p| ∂(diffV a) ≤ ENNReal.ofReal (Cd * x) := by
    have h := hdiff a ha₂a hΦ
    rw [hM, mul_one] at h
    exact h
  have hα : ∫⁻ p, ENNReal.ofReal |F p| ∂(nuTildeV a) ≤ ENNReal.ofReal (1 + Cd * x) := by
    rw [nuTildeV_eq_add ha2, lintegral_add_measure]
    calc _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (Cd * x) := add_le_add hν_le hdiff'
      _ = ENNReal.ofReal (1 + Cd * x) := (ENNReal.ofReal_add zero_le_one (by positivity)).symm
  -- the `ν_V`-mass of `Φ` on `{t ≤ 10a}`
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a} with hS_def
  have hSm : MeasurableSet S := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hFint_all : ∀ μ : Measure (ℝ × ℝ), ∫⁻ p, ENNReal.ofReal |F p| ∂μ < ⊤ → Integrable F μ :=
    fun μ hμ => integrable_of_lintegral_ofReal_lt hF_meas hμ
  have hFint_tilde : Integrable F (nuTildeV a) := hFint_all _ (lt_of_le_of_lt hα ENNReal.ofReal_lt_top)
  have hFint_diff : Integrable F (diffV a) := hFint_all _ (lt_of_le_of_lt hdiff' ENNReal.ofReal_lt_top)
  -- pairing and `|σ_err|`
  have hpair := integral_muPlus_le h100 hΦ
  have hσ := (hL17 h100 hΦ).2
  rw [hM, mul_one] at hσ
  have hσ' : ∫ p, |F p| ∂(sigmaErrAbs a) ≤ C4 * K17 * x := by
    have hdec := hd17 a hA17a
    calc ∫ p, |F p| ∂(sigmaErrAbs a) ≤ C4 * a ^ 3 * Real.exp (-17 * Real.sqrt a) := by
          simpa using hσ
      _ = C4 * (a ^ 3 * Real.exp (-17 * Real.sqrt a)) := by ring
      _ ≤ C4 * (K17 * x) := mul_le_mul_of_nonneg_left hdec hC4.le
      _ = C4 * K17 * x := by ring
  -- the `B_eff`-tail of `eq:L24a`
  have hB : ∫ p in {p : ℝ × ℝ | p.1 + p.2 < T}, |F p| ∂(narainBeff a) ≤ Kb * x := by
    obtain ⟨_, hbd⟩ := hbeff (a := a) (ε0 := 0.004) (κ := kappaStar) (Tcut := (kappaStar - 0.01) * a)
      (Tn := T) h100 (by norm_num) (by linarith) le_rfl (le_of_eq (by norm_num)) le_rfl
      (le_of_le_of_eq hTa (by norm_num)) hΦ
    rw [setIntegral_inter_omega (ae_narainBeff_mem a) T (fun p => |F p|)]
    rw [hM, mul_one] at hbd
    have hd := hd24 a hA24a
    have hQ0' : 0 ≤ Cb * Q := mul_nonneg hCb.le hQ0
    calc ∫ p in narOmega ∩ {p : ℝ × ℝ | p.1 + p.2 < T}, |F p| ∂(narainBeff a)
        ≤ Cb * (Q * (a ^ 6 * Real.log (2 + a)) * Real.exp (-(a / 20))) := by
          convert hbd using 2
      _ = Cb * Q * (a ^ 6 * Real.log (2 + a) * Real.exp (-(a / 20))) := by ring
      _ ≤ Cb * Q * (K24 * x) := mul_le_mul_of_nonneg_left hd hQ0'
      _ = Kb * x := by rw [hKb]; ring
  -- elementary consequences of the constants
  have hC1Cd : 0 ≤ C₁ * Cd := mul_nonneg hC₁.le hCd.le
  have hCd0 : 0 ≤ Cd := hCd.le
  have hC10 : 0 ≤ C₁ := hC₁.le
  have hx2 : x * x ≤ x := mul_le_of_le_one_right hx0.le hx1
  have hc1 : C₁ * x * (1 + Cd * x) ≤ C₁ * x + C₁ * Cd * x := by
    have e : C₁ * x * (1 + Cd * x) = C₁ * x + C₁ * Cd * (x * x) := by ring
    rw [e]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx2 hC1Cd)
  have hCe : C * x = E1 * x + Cd * x + C₁ * x + C₁ * Cd * x + x := by rw [hC]; ring
  have hE1e : E1 * x = x + C4 * K17 * x + Kb * x := by rw [hE1]; ring
  have hCdx : 0 ≤ Cd * x := mul_nonneg hCd0 hx0.le
  have hC1x : 0 ≤ C₁ * x := mul_nonneg hC10 hx0.le
  have hC1Cdx : 0 ≤ C₁ * Cd * x := mul_nonneg hC1Cd hx0.le
  have hC4Kx : 0 ≤ C4 * K17 * x := mul_nonneg (mul_nonneg hC4.le hK17.le) hx0.le
  have hKbx : 0 ≤ Kb * x := mul_nonneg hKb0 hx0.le
  have hCx' : C₁ * x * (1 + Cd * x) + (E1 + Cd) * x ≤ C * x := by
    have hE : (E1 + Cd) * x = E1 * x + Cd * x := by ring
    linarith
  -- `∫_{t<T} F dν`, the signed `ν_V`-mass (`eq:L13`, `eq:L24a`)
  have hνF : ∫ p, F p ∂(nuV a) ≤ E1 * x := by
    have h := integral_nuV_le h100 hΦ hnonneg
    have hE : E1 * x = x + C4 * K17 * x + Kb * x := by rw [hE1]; ring
    have hpairx : ∫ p, F p ∂(muPlus a) ≤ x + C4 * K17 * x := by
      have hv : -spinPhiVac a Φ ≤ x := by linarith
      linarith
    linarith
  -- `∫_{t ≤ 10a} F dν ≤ ∫ F dν` (`F ≥ 0` on `t ≥ T`, `ν`-a.e. in `narOmega`)
  have hSF_nu : ∫ p in S, F p ∂(nuV a) ≤ ∫ p, F p ∂(nuV a) := by
    have hsplit := integral_add_compl hSm hFν
    have hcompl : 0 ≤ ∫ p in Sᶜ, F p ∂(nuV a) := by
      refine setIntegral_nonneg_of_ae_restrict ?_
      refine (ae_restrict_iff' hSm.compl).2 ?_
      filter_upwards [ae_nuV_mem a] with p hp hpS
      apply hnonneg p hp
      have : 10 * a < p.1 + p.2 := not_le.1 hpS
      linarith
    linarith
  -- `∫_{t ≤ 10a} F dν̃ ≤ (E1 + Cd) x`
  have hSF_diff : ∫ p in S, F p ∂(diffV a) ≤ Cd * x := by
    have hint : Integrable (fun p => |F p|) ((diffV a).restrict S) :=
      (hFint_diff.restrict).abs
    calc ∫ p in S, F p ∂(diffV a) ≤ ∫ p in S, |F p| ∂(diffV a) :=
          integral_mono hFint_diff.restrict hint (fun p => le_abs_self _)
      _ ≤ Cd * x := by
          refine real_integral_le_of_lintegral hint (fun p => abs_nonneg _) (by positivity) ?_
          exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans hdiff'
  have hSF_tilde : ∫ p in S, F p ∂(nuTildeV a) ≤ (E1 + Cd) * x := by
    rw [nuTildeV_eq_add ha2, Measure.restrict_add,
      integral_add_measure hFν.restrict hFint_diff.restrict]
    have hE : (E1 + Cd) * x = E1 * x + Cd * x := by ring
    linarith
  -- the difference `H - F` on `{t ≤ 10a}`, by `eq:L28` (the shift step)
  set Hf : ℝ × ℝ → ℝ := nuTildeHn a F (6 * nuTildeK a) (3 * nuTildeK a) with hHf_def
  have hHF_meas : Measurable (fun p => Hf p - F p) :=
    (measurable_nuTildeHn a _ _ hF_meas).sub hF_meas
  have hsmall_lint : ∫⁻ p in S, ENNReal.ofReal |Hf p - F p| ∂(nuTildeV a) ≤
      ENNReal.ofReal (C₁ * x * (1 + Cd * x)) := by
    have h := h28 a ha₁a F hF_meas hswap
    calc ∫⁻ p in S, ENNReal.ofReal |Hf p - F p| ∂(nuTildeV a)
        ≤ ENNReal.ofReal (C₁ * x) * ∫⁻ q in {q : ℝ × ℝ | q.1 + q.2 ≤ 10 * a + 2 * ((6 * nuTildeK a + 3 * nuTildeK a : ℕ) : ℝ)},
            ENNReal.ofReal |F q| ∂(nuTildeV a) := h
      _ ≤ ENNReal.ofReal (C₁ * x) * ENNReal.ofReal (1 + Cd * x) :=
          by gcongr; exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans hα
      _ = ENNReal.ofReal (C₁ * x * (1 + Cd * x)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  have hint_HF : Integrable (fun p => Hf p - F p) ((nuTildeV a).restrict S) := by
    refine integrable_of_lintegral_ofReal_lt hHF_meas ?_
    exact lt_of_le_of_lt hsmall_lint ENNReal.ofReal_lt_top
  have hsmall_real : ∫ p in S, (Hf p - F p) ∂(nuTildeV a) ≤ C₁ * x * (1 + Cd * x) := by
    calc ∫ p in S, (Hf p - F p) ∂(nuTildeV a) ≤ ∫ p in S, |Hf p - F p| ∂(nuTildeV a) :=
          integral_mono hint_HF hint_HF.abs (fun p => le_abs_self _)
      _ ≤ C₁ * x * (1 + Cd * x) :=
          real_integral_le_of_lintegral hint_HF.abs (fun p => abs_nonneg _) (by positivity) hsmall_lint
  -- display (2): `∫_{t ≤ 10a} H dν̃ ≤ C a^{-42}`
  have hHint_S : Integrable Hf ((nuTildeV a).restrict S) := by
    have h1 : Integrable (fun p => Hf p - F p + F p) ((nuTildeV a).restrict S) :=
      hint_HF.add hFint_tilde.restrict
    simpa using h1
  have hdisp2 : ∫ p in S, Hf p ∂(nuTildeV a) ≤ C * x := by
    have hsplit : ∫ p in S, Hf p ∂(nuTildeV a) =
        ∫ p in S, (Hf p - F p) ∂(nuTildeV a) + ∫ p in S, F p ∂(nuTildeV a) := by
      rw [← integral_add hint_HF hFint_tilde.restrict]
      congr 1
      ext p
      ring
    linarith
  -- display (1): `∫_{t ≤ 10a} |H| dν̃ ≤ 1 + C a^{-42}`
  have hdisp1 : ∫⁻ p in S, ENNReal.ofReal |Hf p| ∂(nuTildeV a) ≤ ENNReal.ofReal (1 + C * x) := by
    have hmeasF : Measurable (fun p => ENNReal.ofReal |F p|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hF_meas)
    calc ∫⁻ p in S, ENNReal.ofReal |Hf p| ∂(nuTildeV a)
        ≤ ∫⁻ p in S, (ENNReal.ofReal |F p| + ENNReal.ofReal |Hf p - F p|) ∂(nuTildeV a) := by
          refine lintegral_mono fun p => ?_
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsplit : Hf p = F p + (Hf p - F p) := by ring
          calc |Hf p| = |F p + (Hf p - F p)| := by rw [← hsplit]
            _ ≤ |F p| + |Hf p - F p| := abs_add_le _ _
      _ = ∫⁻ p in S, ENNReal.ofReal |F p| ∂(nuTildeV a) +
            ∫⁻ p in S, ENNReal.ofReal |Hf p - F p| ∂(nuTildeV a) :=
          lintegral_add_left hmeasF _
      _ ≤ ENNReal.ofReal (1 + Cd * x) + ENNReal.ofReal (C₁ * x * (1 + Cd * x)) :=
          add_le_add ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hα) hsmall_lint
      _ = ENNReal.ofReal (1 + Cd * x + C₁ * x * (1 + Cd * x)) :=
          (ENNReal.ofReal_add (by linarith) (by positivity)).symm
      _ ≤ ENNReal.ofReal (1 + C * x) := ENNReal.ofReal_le_ofReal (by linarith)
  -- display (3): `∫_{T ≤ t ≤ 10a} (H)^- dν̃ ≤ C a^{-42}`
  have hQ3m : MeasurableSet {p : ℝ × ℝ | T ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 10 * a} :=
    (measurableSet_le measurable_const (measurable_fst.add measurable_snd)).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
  have hdisp3 : ∫⁻ p in {p : ℝ × ℝ | T ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 10 * a},
      ENNReal.ofReal (max (-Hf p) 0) ∂(nuTildeV a) ≤ ENNReal.ofReal (C * x) := by
    calc ∫⁻ p in {p : ℝ × ℝ | T ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 10 * a},
          ENNReal.ofReal (max (-Hf p) 0) ∂(nuTildeV a)
        ≤ ∫⁻ p in {p : ℝ × ℝ | T ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 10 * a},
            ENNReal.ofReal |Hf p - F p| ∂(nuTildeV a) := by
          refine lintegral_mono_ae ?_
          refine (ae_restrict_iff' hQ3m).2 ?_
          filter_upwards [ae_nuTildeV_mem a] with p hp hpQ
          exact ENNReal.ofReal_le_ofReal (max_neg_le_abs_sub (hnonneg p hp hpQ.1))
      _ ≤ ∫⁻ p in S, ENNReal.ofReal |Hf p - F p| ∂(nuTildeV a) :=
          lintegral_mono_set (fun p hp => hp.2)
      _ ≤ ENNReal.ofReal (C₁ * x * (1 + Cd * x)) := hsmall_lint
      _ ≤ ENNReal.ofReal (C * x) := ENNReal.ofReal_le_ofReal (by linarith)
  -- display (4): `∫_{t<T} (H)^- dν̃ ≥ 1/2 - C a^{-42}`
  have hneg_int : ∀ μ : Measure (ℝ × ℝ), Integrable F μ → Integrable (fun p => max (-F p) 0) μ := by
    intro μ hμ
    refine Integrable.mono' hμ.abs (hF_meas.neg.max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  -- the pairing `eq:L13` on `{t < T}`
  have h13 := spinZ_eqL13_full (T := T) h100 hΦ hnonneg
  rw [hM] at h13
  have hνA : 1 / 2 - Kf * x ≤ ∫ p in {p : ℝ × ℝ | p.1 + p.2 < T}, max (-F p) 0 ∂(nuV a) := by
    have hsplitμ : ∫ p in {p : ℝ × ℝ | p.1 + p.2 < T}, max (-F p) 0 ∂(muPlus a) =
        ∫ p in {p : ℝ × ℝ | p.1 + p.2 < T}, max (-F p) 0 ∂(nuV a) +
          ∫ p in {p : ℝ × ℝ | p.1 + p.2 < T}, max (-F p) 0 ∂(narainBeff a) := by
      rw [show muPlus a = nuV a + narainBeff a from rfl, Measure.restrict_add]
      exact integral_add_measure (hneg_int _ hFν).restrict (hneg_int _ hFB).restrict
    have hFBneg : ∫ p in {p : ℝ × ℝ | p.1 + p.2 < T}, max (-F p) 0 ∂(narainBeff a) ≤
        ∫ p in {p : ℝ × ℝ | p.1 + p.2 < T}, |F p| ∂(narainBeff a) :=
      integral_mono (hneg_int _ hFB).restrict hFB.abs.restrict
        (fun p => max_le (neg_le_abs _) (abs_nonneg _))
    have hv : -spinPhiVac a Φ ≤ x := by linarith
    have hKfe : Kf * x = x / 2 + C4 * K17 * x / 2 + Kb * x := by rw [hKf]; ring
    linarith
  -- display (4), ENNReal form
  have hKfe : Kf * x = x / 2 + C4 * K17 * x / 2 + Kb * x := by rw [hKf]; ring
  have hENN_A : ENNReal.ofReal (1 / 2 - Kf * x) ≤
      ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, ENNReal.ofReal (max (-F p) 0) ∂(nuV a) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hneg_int _ hFν).restrict
      (Eventually.of_forall fun p => le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal hνA
  have hν_tilde : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, ENNReal.ofReal (max (-F p) 0) ∂(nuV a) ≤
      ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, ENNReal.ofReal (max (-F p) 0) ∂(nuTildeV a) := by
    rw [nuTildeV_eq_add ha2, Measure.restrict_add, lintegral_add_measure]
    exact le_self_add
  have hpt4 : ∀ p : ℝ × ℝ, ENNReal.ofReal (max (-F p) 0) ≤
      ENNReal.ofReal (max (-Hf p) 0) + ENNReal.ofReal |Hf p - F p| := fun p => by
    rw [← ENNReal.ofReal_add (le_max_right _ _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (max_neg_le_add_abs_sub (Hf p) (F p))
  have hHm : Measurable (fun p => ENNReal.ofReal (max (-Hf p) 0)) :=
    ENNReal.measurable_ofReal.comp ((measurable_nuTildeHn a _ _ hF_meas).neg.max measurable_const)
  have hlint4 : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, ENNReal.ofReal (max (-F p) 0) ∂(nuTildeV a) ≤
      ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, ENNReal.ofReal (max (-Hf p) 0) ∂(nuTildeV a) +
        ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, ENNReal.ofReal |Hf p - F p| ∂(nuTildeV a) := by
    rw [← lintegral_add_left hHm]
    exact lintegral_mono fun p => hpt4 p
  have hlint5 : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, ENNReal.ofReal |Hf p - F p| ∂(nuTildeV a) ≤
      ENNReal.ofReal (C₁ * x * (1 + Cd * x)) :=
    (lintegral_mono_set (fun p hp => le_of_lt (lt_of_lt_of_le (show p.1 + p.2 < T from hp) hT10))).trans
      hsmall_lint
  have hk0 : 0 ≤ C₁ * x * (1 + Cd * x) := mul_nonneg hC1x (by linarith)
  have hkey4 : ENNReal.ofReal (1 / 2 - C * x) + ENNReal.ofReal (C₁ * x * (1 + Cd * x)) ≤
      ENNReal.ofReal (1 / 2 - Kf * x) := by
    rw [← ENNReal.ofReal_add (by linarith) hk0]
    apply ENNReal.ofReal_le_ofReal
    linarith [hc1, hCe, hE1e, hKfe, hC4Kx, hKbx, hCdx]
  have hfinal : ENNReal.ofReal (1 / 2 - C * x) + ENNReal.ofReal (C₁ * x * (1 + Cd * x)) ≤
      ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, ENNReal.ofReal (max (-Hf p) 0) ∂(nuTildeV a) +
        ENNReal.ofReal (C₁ * x * (1 + Cd * x)) :=
    calc _ ≤ ENNReal.ofReal (1 / 2 - Kf * x) := hkey4
      _ ≤ ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, ENNReal.ofReal (max (-F p) 0) ∂(nuV a) := hENN_A
      _ ≤ ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, ENNReal.ofReal (max (-F p) 0) ∂(nuTildeV a) := hν_tilde
      _ ≤ _ := hlint4.trans (add_le_add le_rfl hlint5)
  have hdisp4 : ENNReal.ofReal (1 / 2 - C * x) ≤
      ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, ENNReal.ofReal (max (-Hf p) 0) ∂(nuTildeV a) :=
    ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hfinal
  exact ⟨hdisp1, hdisp2, hdisp3, hdisp4⟩

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.integral_muPlus_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_muPlus_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.integral_nuV_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_nuV_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L5_eqL28' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L5_eqL28

end FormalResearch.ModularBootstrap.Spin.SpinZ
