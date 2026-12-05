module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL8Limit
public import FormalResearch.ModularBootstrap.Spin.SpinZL7Average

/-!
# SPIN-Z Part L (L11, third module): row facts of Theorem L.8 for the concrete Airy rows

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, proof of Theorem L.8
(`spinnotes:L8`), the paragraph from "Let `𝓗_n = ∑ ω_j H̃_j`" to the end of the first paragraph
(holomorphy, bound, raw-average matching, `L¹` bound), with Lemma L.7(3)-(5).

For a sequence `(a_n, Φ_n, N_n, μ_n)` (`L8Seq`) the concrete rows of the paper are
`H̃_j = airyHShifted a Φ N μ j 0`, `F̃_{n,j} = airyFTilde a Φ N μ j 0`, with weights
`ω_j = airyOmega C₁ a j` for `j < J = 2 J_max + 1` (`J_1 = 2 J_max`). This module proves the
`L8RowFacts` fields not involving the Hardy control: `ω_nonneg`, `ω_le_one`, `hol`, `conj_symm`,
`bdd`, `l1`, `raw` (`spinZ_L8_rows_core`). The near-slit densities `W n` and the Hardy field are in
`SpinZL8Hardy`.
-/

@[expose] public section

open Real Complex Filter Topology Set Metric MeasureTheory Finset
open scoped Real ENNReal ComplexConjugate

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.Special

/-! ### The concrete rows of the contradiction sequence -/

/-- The data of the contradiction sequence of Theorem L.8: Airy parameters `a_n`, tests `Φ_n`, and
the shifts `N_n`, `μ_n` of `H_n` (the paper's `6K`, `3K`), with the spin cutoff constant `C₁`
(`J_max = ⌈C₁ a^{2/3} (log a)^{1/3}⌉`, `spinnotes:L6`). -/
structure L8Seq where
  C1 : ℝ
  a : ℕ → ℝ
  Φ : ℕ → ℝ × ℝ → ℝ
  N : ℕ → ℕ
  μ : ℕ → ℕ

namespace L8Seq

variable (s : L8Seq)

/-- Number of rows `J = J_1 + 1 = 2 J_max + 1` (spins `j = 0, …, J_1`). -/
noncomputable def J (n : ℕ) : ℕ := 2 * airyJMax s.C1 (s.a n) + 1

/-- The row `H̃_j` (`eq:airy-shifted-test` with `ℓ = 0`), as a function of the Airy coordinate `ũ`. -/
noncomputable def H (n j : ℕ) : ℂ → ℂ := airyHShifted (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0

/-- The multiplied row `F̃_{n,j} = F̃^{(0)}_{n,j}` (`eq:L32`). -/
noncomputable def F (n j : ℕ) : ℂ → ℂ := airyFTilde (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0

/-- The averaging weights `ω_j` of `spinnotes:L7`(5). -/
noncomputable def ω (n j : ℕ) : ℝ := airyOmega s.C1 (s.a n) j

/-- The mass `M[Φ_n] = ∫ |Φ_n| dμ^+_{a_n}`. -/
noncomputable def mass (n : ℕ) : ℝ := ∫ p : ℝ × ℝ, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n))

/-- Admissibility of the sequence: `a_n → ∞`, `Φ_n` in the test class, the shifts `N_n`, `μ_n`
admissible for `eq:L26`-type rows (`6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`; for `N = 6K`, `μ = 3K`,
`K = ⌈10 log a⌉`, true for large `a`), and `M[Φ_n] ≤ M_b` (the paper normalises `M[Φ_n] = 1`).
All conditions are only needed eventually. -/
structure Admissible (Mb : ℝ) : Prop where
  hC1 : 0 < s.C1
  tendsto_a : Tendsto s.a atTop atTop
  test : ∀ᶠ n in atTop, SpinTestClass (s.a n) (s.Φ n)
  shifts : ∀ᶠ n in atTop, 6 ∣ s.N n ∧ 1 ≤ s.N n ∧ 1 ≤ s.μ n ∧ ((s.N n : ℝ) + s.μ n) ≤ s.a n
  mass_le : ∀ᶠ n in atTop, s.mass n ≤ Mb

variable {s} {Mb : ℝ}

/-- Eventually all the standing hypotheses hold and `a_n ≥ a₀`. -/
lemma Admissible.eventually_good (hs : s.Admissible Mb) (a₀ : ℝ) :
    ∀ᶠ n in atTop, a₀ ≤ s.a n ∧ SpinTestClass (s.a n) (s.Φ n) ∧
      (6 ∣ s.N n ∧ 1 ≤ s.N n ∧ 1 ≤ s.μ n ∧ ((s.N n : ℝ) + s.μ n) ≤ s.a n) ∧ s.mass n ≤ Mb := by
  filter_upwards [hs.tendsto_a.eventually_ge_atTop a₀, hs.test, hs.shifts, hs.mass_le] with n h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

lemma ω_nonneg (n j : ℕ) : 0 ≤ s.ω n j := airyOmega_nonneg _ _ _

lemma ω_le_one (n j : ℕ) : s.ω n j ≤ 1 := airyOmega_le_one _ _ _

lemma mass_nonneg (n : ℕ) : 0 ≤ s.mass n := integral_nonneg fun _ => abs_nonneg _

end L8Seq

/-! ### Holomorphy and real symmetry of `H̃_j` on a fixed disc -/

/-- `ũ ↦ b_j(ũ)` commutes with conjugation on the disc `a^{-2/3} ‖ũ‖ ≤ ρ₀`. -/
lemma airyB_conj {a Δ : ℝ} (ha : 0 < a) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2) {u : ℂ}
    (hu : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0) :
    airyB a Δ (starRingEnd ℂ u) = starRingEnd ℂ (airyB a Δ u) := by
  obtain ⟨harg_re, -⟩ := airyB_facts ha hΔ0 hΔ hu
  have hslit : (btOf kappaStar Δ : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * u ∈
      Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (lt_of_lt_of_le (by have := xiStar_pos; positivity) harg_re))
  unfold airyB
  rw [← csqrt_conj hslit]
  congr 1
  simp only [map_sub, map_mul, map_pow, Complex.conj_ofReal]

lemma spinLC_conj {Δ : ℝ} {b : ℂ} (h : b ^ 2 + (Δ : ℂ) ∈ Complex.slitPlane) :
    spinLC Δ (starRingEnd ℂ b) = starRingEnd ℂ (spinLC Δ b) := by
  unfold spinLC
  have hc : (starRingEnd ℂ b) ^ 2 + (Δ : ℂ) = starRingEnd ℂ (b ^ 2 + (Δ : ℂ)) := by
    simp [map_add, map_pow, Complex.conj_ofReal]
  rw [hc, csqrt_conj h]
  simp only [map_mul, map_add, map_div₀, Complex.conj_ofReal, map_ofNat]

/-- Real symmetry `H̃_j(conj ũ) = conj H̃_j(ũ)` on the disc `a^{-2/3} ‖ũ‖ ≤ ρ₀`. -/
lemma airyHShifted_conj {a : ℝ} (ha : 2 ≤ a) {N μ r ℓ : ℕ} (hΔ : (r : ℝ) / (2 * a) ≤ xiStar ^ 2 / 2)
    (Φ : ℝ × ℝ → ℝ) {u : ℂ} (hu : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0) :
    airyHShifted a Φ N μ r ℓ (starRingEnd ℂ u) = starRingEnd ℂ (airyHShifted a Φ N μ r ℓ u) := by
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ (r : ℝ) / (2 * a) := by positivity
  have hB := airyB_conj ha0 hΔ0 hΔ hu
  have hL_slit : airyB a ((r : ℝ) / (2 * a)) u ^ 2 + (((r : ℝ) / (2 * a) : ℝ) : ℂ) ∈
      Complex.slitPlane := by
    obtain ⟨harg_re, -⟩ := airyB_facts ha0 hΔ0 hΔ hu
    have hsq : airyB a ((r : ℝ) / (2 * a)) u ^ 2 =
        (btOf kappaStar ((r : ℝ) / (2 * a)) : ℂ) ^ 2 -
          ((airyScale a / (4 * a) : ℝ) : ℂ) * u := by
      unfold airyB; exact csqrt_sq _
    rw [hsq, Complex.mem_slitPlane_iff]
    left
    simp only [Complex.add_re, Complex.ofReal_re]
    have hξ := xiStar_pos
    nlinarith [harg_re, hΔ0]
  unfold airyHShifted
  simp only
  rw [hB, h8F_conj, spinLC_conj hL_slit, map_mul, map_mul, ← Complex.exp_conj, map_mul]
  simp only [Complex.conj_ofReal]

/-! ### Asymptotic helpers -/

lemma tendsto_rpow_neg_mul_log_rpow {p q : ℝ} (hp : 0 < p) :
    Tendsto (fun a : ℝ => a ^ (-p) * (Real.log a) ^ q) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop q hp).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [Real.rpow_neg ha.le]
  field_simp

/-- `R ≤ K (log a)^{2/3}` for large `a`. -/
lemma eventually_le_log_rpow (K R : ℝ) (hK : 0 < K) :
    ∀ᶠ a : ℝ in atTop, R ≤ K * (Real.log a) ^ (2 / 3 : ℝ) := by
  have h1 : Tendsto (fun a : ℝ => (Real.log a) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  exact (h1.const_mul_atTop hK).eventually_ge_atTop R

/-- `a^{-p} R ≤ ρ` for large `a`. -/
lemma eventually_rpow_neg_mul_le {p : ℝ} (hp : 0 < p) (R ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ a : ℝ in atTop, a ^ (-p) * R ≤ ρ := by
  have h := (tendsto_rpow_neg_atTop hp).mul_const R
  rw [zero_mul] at h
  exact h.eventually (ge_mem_nhds hρ)

/-- Spin steps `Δ_j = j / (2a)` of the rows `j ≤ J_2` are eventually small. -/
lemma eventually_delta_le {C1 Cstar : ℝ} (hC1 : 0 < C1) (hCstar : 0 < Cstar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, ∀ j ≤ airyJ2 C1 Cstar a, (j : ℝ) / (2 * a) ≤ ε := by
  obtain ⟨a₀, CJ, -, hCJ, hJ⟩ := airyJ2_div_two_a_le hC1 hCstar
  have ht : Tendsto (fun a : ℝ => CJ * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_mul_log_rpow (q := 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3)).const_mul CJ
  filter_upwards [eventually_ge_atTop a₀, ht.eventually (ge_mem_nhds hε)] with a ha hb j hj
  exact (hJ ha hj).trans (by linarith [mul_assoc CJ (a ^ (-(1 / 3 : ℝ))) ((Real.log a) ^ (1 / 3 : ℝ))])

lemma airyJMax_two_mul_le_airyJ2 (C1 Cstar a : ℝ) : 2 * airyJMax C1 a ≤ airyJ2 C1 Cstar a := by
  unfold airyJ2; omega

/-! ### Two integral estimates -/

lemma integral_le_band {G : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {J : ℕ} {L R ε : ℝ} (hR : 0 ≤ R) (hRL : R ≤ L)
    (hG : ContinuousOn G (Icc (-R) 0))
    (hf : ∀ j ∈ Finset.range J, IntegrableOn (f j) (Icc (-L) 0)) (hf0 : ∀ j x, 0 ≤ f j x)
    (hb : ∀ x ∈ Icc (-R) 0, G x ≤ ∑ j ∈ Finset.range J, f j x + ε) :
    ∫ x in (-R)..0, G x ≤ (∑ j ∈ Finset.range J, ∫ x in Icc (-L) 0, f j x) + ε * R := by
  have hsub : Icc (-R) 0 ⊆ Icc (-L) 0 := Icc_subset_Icc_left (by linarith)
  have hfI : ∀ j ∈ Finset.range J, IntegrableOn (f j) (Ioc (-R) 0) := fun j hj =>
    ((hf j hj).mono_set hsub).mono_set Ioc_subset_Icc_self
  have hfi : ∀ j ∈ Finset.range J, IntervalIntegrable (f j) volume (-R) 0 := fun j hj =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 (hfI j hj)
  have hGi : IntervalIntegrable G volume (-R) 0 := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by linarith)]
  have hsumI : IntegrableOn (fun x => ∑ j ∈ Finset.range J, f j x) (Ioc (-R) 0) :=
    integrable_finsetSum _ hfI
  have hsumi : IntervalIntegrable (fun x => ∑ j ∈ Finset.range J, f j x) volume (-R) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 hsumI
  have hsum_i : IntervalIntegrable (fun x => ∑ j ∈ Finset.range J, f j x + ε) volume (-R) 0 :=
    hsumi.add intervalIntegrable_const
  calc ∫ x in (-R)..0, G x
      ≤ ∫ x in (-R)..0, (∑ j ∈ Finset.range J, f j x + ε) :=
        intervalIntegral.integral_mono_on (by linarith) hGi hsum_i hb
    _ = ∑ j ∈ Finset.range J, (∫ x in Ioc (-R) 0, f j x) + ε * R := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_add hsumI (integrable_const _),
          integral_finsetSum _ hfI, setIntegral_const]
        simp [max_eq_left hR]
        ring
    _ ≤ (∑ j ∈ Finset.range J, ∫ x in Icc (-L) 0, f j x) + ε * R := by
        refine add_le_add (Finset.sum_le_sum fun j hj => ?_) le_rfl
        exact setIntegral_mono_set (hf j hj) (Eventually.of_forall (hf0 j))
          (Eventually.of_forall fun x hx => hsub (Ioc_subset_Icc_self hx))

lemma integral_le_lobe {G : ℝ → ℝ} {c K R : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hR : 1 ≤ R)
    (hG : ContinuousOn G (Icc 1 R)) (hb : ∀ x ∈ Icc 1 R, G x ≤ K * Real.exp (-c * x ^ (3 / 2 : ℝ))) :
    ∫ x in (1 : ℝ)..R, G x ≤ K / c := by
  have hGi : IntervalIntegrable G volume 1 R := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hR]
  have hexp : ∀ x ∈ Icc (1 : ℝ) R, Real.exp (-c * x ^ (3 / 2 : ℝ)) ≤ Real.exp (-c * x) := by
    intro x hx
    apply Real.exp_le_exp.2
    have : x ≤ x ^ (3 / 2 : ℝ) := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.1 (by norm_num)
    nlinarith
  have hderiv : ∀ x ∈ uIcc (1 : ℝ) R, HasDerivAt (fun x : ℝ => -(K / c) * Real.exp (-c * x))
      (K * Real.exp (-c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -c * x) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have h2 := (h1.exp).const_mul (-(K / c))
    convert h2 using 1
    field_simp
  have hint : IntervalIntegrable (fun x : ℝ => K * Real.exp (-c * x)) volume 1 R :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  calc ∫ x in (1 : ℝ)..R, G x
      ≤ ∫ x in (1 : ℝ)..R, K * Real.exp (-c * x) := by
        refine intervalIntegral.integral_mono_on hR hGi hint fun x hx => (hb x hx).trans ?_
        exact mul_le_mul_of_nonneg_left (hexp x hx) hK
    _ = -(K / c) * Real.exp (-c * R) - (-(K / c) * Real.exp (-c * 1)) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    _ ≤ K / c := by
        have h1 : 0 ≤ K / c * Real.exp (-c * R) := by positivity
        have h2 : K / c * Real.exp (-c * 1) ≤ K / c := by
          have : Real.exp (-c * 1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          calc K / c * Real.exp (-c * 1) ≤ K / c * 1 := by gcongr
            _ = K / c := mul_one _
        linarith

/-! ### Fields `hol` and `conj_symm` -/

namespace L8Seq

variable {s : L8Seq} {Mb : ℝ}

/-- **`L8RowFacts.hol`**: the rows `H̃_j`, `j ≤ J_1`, are holomorphic on every fixed disc, for large `n`
(`airyHShifted_differentiableOn_closedBall`: the chart `b_j(ũ)` stays in the slit strip). -/
theorem hol (hs : s.Admissible Mb) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ j < s.J n, DifferentiableOn ℂ (s.H n j) (ball 0 R) := by
  have hρ := airyChartRho0_pos
  have hδ := eventually_delta_le hs.hC1 one_pos (half_pos (pow_pos xiStar_pos 2))
  have hR := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3) R _ hρ
  filter_upwards [hs.eventually_good 2, hs.tendsto_a.eventually hδ, hs.tendsto_a.eventually hR]
    with n hg hΔ hRn j hj
  obtain ⟨ha2, hΦ, ⟨-, hN1, -, -⟩, -⟩ := hg
  have hj' : j ≤ airyJ2 s.C1 1 (s.a n) :=
    le_trans (by unfold L8Seq.J at hj; omega) (airyJMax_two_mul_le_airyJ2 s.C1 1 (s.a n))
  exact (airyHShifted_differentiableOn_closedBall ha2 hN1 (hΔ j hj') hΦ hRn).mono ball_subset_closedBall

/-- **`L8RowFacts.conj_symm`**: `H̃_j(conj ũ) = conj H̃_j(ũ)` on every fixed disc. -/
theorem conj_symm (hs : s.Admissible Mb) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ j < s.J n, ∀ z ∈ ball (0 : ℂ) R, s.H n j (conj z) = conj (s.H n j z) := by
  have hρ := airyChartRho0_pos
  have hδ := eventually_delta_le hs.hC1 one_pos (half_pos (pow_pos xiStar_pos 2))
  have hR := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3) R _ hρ
  filter_upwards [hs.eventually_good 2, hs.tendsto_a.eventually hδ, hs.tendsto_a.eventually hR]
    with n hg hΔ hRn j hj z hz
  obtain ⟨ha2, -, -, -⟩ := hg
  have hj' : j ≤ airyJ2 s.C1 1 (s.a n) :=
    le_trans (by unfold L8Seq.J at hj; omega) (airyJMax_two_mul_le_airyJ2 s.C1 1 (s.a n))
  have hzn : ‖z‖ ≤ R := (mem_ball_zero_iff.1 hz).le
  have ha0 : 0 < s.a n := by linarith
  exact airyHShifted_conj ha2 (hΔ j hj') (s.Φ n)
    ((mul_le_mul_of_nonneg_left hzn (by positivity)).trans hRn)

/-! ### Uniform bounds of Lemma L.7(3)-(4) along the sequence -/

/-- The uniform bounds of `spinZ_L7_part4` (`eq:L-damped-inverse`, the real lobe, `∑ D_j ≤ C M`) and
`spinZ_L7_band_mass` (`eq:airy-band-mass`) for the rows `j < J = 2 J_max + 1` of the sequence, on a
fixed disc `‖ũ‖ ≤ R`, `R ≥ 1`, for large `n`. One constant `C_*` (`Cs`) and one set of constants for
all `R`. -/
theorem package (E_enc : SpinZEnclosures) (hs : s.Admissible Mb) :
    ∃ Cs C c5 Cb : ℝ, 0 < Cs ∧ 0 < C ∧ 0 < c5 ∧ 0 < Cb ∧ ∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      (∑ j ∈ Finset.range (s.J n), airyD (s.a n) (s.Φ n) (s.N n) (s.μ n) Cs j ≤ C * s.mass n) ∧
      (∀ j < s.J n, ∀ u : ℂ, ‖u‖ ≤ R → ‖s.H n j u‖ ≤
        C * airyD (s.a n) (s.Φ n) (s.N n) (s.μ n) Cs j * Real.exp (C * R ^ (3 / 2 : ℝ))) ∧
      (∀ j < s.J n, ∀ x : ℝ, 1 ≤ x → x ≤ R → ‖s.H n j (x : ℂ)‖ ≤
        C * airyD (s.a n) (s.Φ n) (s.N n) (s.μ n) Cs j * Real.exp (-c5 * x ^ (3 / 2 : ℝ))) ∧
      (∀ j < s.J n, IntegrableOn
        (fun u : ℝ => ‖airyFHatBand (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0 u‖)
        (Icc (-airyLn (s.a n)) 0)) ∧
      (∑ j ∈ Finset.range (s.J n), airyBandMass (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0 ≤
        Cb * s.mass n) ∧
      R ≤ airyLn (s.a n) := by
  obtain ⟨Cs₀, hCs₀, h4⟩ := spinZ_L7_part4 E_enc (K2 := 1) (C1 := s.C1) one_pos hs.hC1
  obtain ⟨a₄, C₄, c, c5, c6, ha₄, hC₄, hc, hc5, hc6, hP4⟩ := h4 (le_refl Cs₀)
  obtain ⟨a_b, Cb, ha_b, hCb, hB⟩ := spinZ_L7_band_mass (C1 := s.C1) (Cstar := Cs₀) hs.hC1 hCs₀
  refine ⟨Cs₀, C₄, c5, Cb, hCs₀, hC₄, hc5, hCb, fun R hR => ?_⟩
  have hlog := eventually_le_log_rpow (1 / 2) R (by norm_num)
  have hLn : ∀ᶠ a : ℝ in atTop, R ≤ airyLn a :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually_ge_atTop R
  filter_upwards [hs.eventually_good (max a₄ a_b), hs.tendsto_a.eventually hlog,
    hs.tendsto_a.eventually hLn] with n hg hlogn hLnn
  obtain ⟨ha, hΦ, ⟨hN6, hN1, hμ1, hNμ⟩, -⟩ := hg
  have ha₄' : a₄ ≤ s.a n := (le_max_left _ _).trans ha
  have hab' : a_b ≤ s.a n := (le_max_right _ _).trans ha
  obtain ⟨hsum, hdisc, hlobe, -⟩ := hP4 ha₄' hN6 hN1 hμ1 hNμ hΦ
  obtain ⟨hint, hbsum⟩ := hB hab' hNμ (k := 0) (Nat.zero_le _) hΦ
  have hjle : ∀ j < s.J n, j ≤ 2 * airyJMax s.C1 (s.a n) + airyKn Cs₀ (s.a n) := by
    intro j hj; unfold L8Seq.J at hj; omega
  have hsub : Finset.range (s.J n) ⊆
      Finset.range (2 * airyJMax s.C1 (s.a n) + airyKn Cs₀ (s.a n) + 1) :=
    Finset.range_mono (by unfold L8Seq.J; omega)
  have ha0 : 0 ≤ s.a n := by linarith [ha, ha₄, ha_b, le_max_left a₄ a_b]
  have hL0 : 0 ≤ (Real.log (s.a n)) ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith [ha, ha₄, le_max_left a₄ a_b])) _
  refine ⟨?_, ?_, ?_, ?_, ?_, hLnn⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => airyD_nonneg ha0 _ _ _ _ j)).trans hsum
  · intro j hj u hu
    refine (hdisc (hjle j hj) hR hlogn hu).trans ?_
    have hD := airyD_nonneg ha0 (s.Φ n) (s.N n) (s.μ n) Cs₀ j
    gcongr
    have : 0 ≤ c * airyLambda (s.a n) j ^ 2 * √R := by positivity
    linarith
  · intro j hj x hx1 hxR
    exact hlobe (hjle j hj) hx1 (by linarith)
  · exact fun j hj => hint j (hjle j hj)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => airyBandMass_nonneg _ _ _ _ _ _)).trans hbsum

/-- **`L8RowFacts.bdd`**: the `ℓ¹` row sum `∑_j |H̃_j|` is bounded on every fixed disc
(`eq:L-damped-inverse` and `∑ D_j ≤ C M[Φ]`, `spinZ_L7_part4`). -/
theorem bdd (E_enc : SpinZEnclosures) (hs : s.Admissible Mb) (R : ℝ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) R, ∑ j ∈ Finset.range (s.J n), ‖s.H n j z‖ ≤ C := by
  obtain ⟨Cs, C, c5, Cb, hCs, hC, hc5, hCb, hpk⟩ := package E_enc hs
  set R' : ℝ := max R 1
  refine ⟨C * Real.exp (C * R' ^ (3 / 2 : ℝ)) * (C * max Mb 0), ?_⟩
  filter_upwards [hpk R' (le_max_right _ _), hs.eventually_good 0] with n hn hg
  obtain ⟨hsum, hdisc, -⟩ := hn
  obtain ⟨-, -, -, hM⟩ := hg
  intro z hz
  have hzR : ‖z‖ ≤ R' := ((mem_ball_zero_iff.1 hz).le).trans (le_max_left _ _)
  have hE : 0 ≤ Real.exp (C * R' ^ (3 / 2 : ℝ)) := (Real.exp_pos _).le
  calc ∑ j ∈ Finset.range (s.J n), ‖s.H n j z‖
      ≤ ∑ j ∈ Finset.range (s.J n), C * airyD (s.a n) (s.Φ n) (s.N n) (s.μ n) Cs j *
          Real.exp (C * R' ^ (3 / 2 : ℝ)) :=
        Finset.sum_le_sum fun j hj => hdisc j (Finset.mem_range.1 hj) z hzR
    _ = C * Real.exp (C * R' ^ (3 / 2 : ℝ)) *
          ∑ j ∈ Finset.range (s.J n), airyD (s.a n) (s.Φ n) (s.N n) (s.μ n) Cs j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ C * Real.exp (C * R' ^ (3 / 2 : ℝ)) * (C * s.mass n) := by gcongr
    _ ≤ C * Real.exp (C * R' ^ (3 / 2 : ℝ)) * (C * max Mb 0) := by
        gcongr; exact hM.trans (le_max_left _ _)

/-- **`L8RowFacts.raw`** (`eq:L-raw-average`, `spinZ_L7_part5`): `Ψ_n - 𝓗_n → 0` uniformly on every
fixed disc, off the slit. -/
theorem raw (E_enc : SpinZEnclosures) (hs : s.Admissible Mb) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) R, z ∈ Complex.slitPlane →
      ‖rowSum (s.J n) (s.ω n) (s.F n) z - rowSum (s.J n) (s.ω n) (s.H n) z‖ ≤ ε := by
  obtain ⟨a₅, C₅, ha₅, hC₅, hP5⟩ := spinZ_L7_part5 E_enc hs.hC1
  set R' : ℝ := max R 1
  have hlog := eventually_le_log_rpow 1 R' one_pos
  have hsmall := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 1 / 3)
    (C₅ * max Mb 0 * Real.exp (C₅ * R' ^ (3 / 2 : ℝ))) ε hε
  filter_upwards [hs.eventually_good a₅, hs.tendsto_a.eventually hlog,
    hs.tendsto_a.eventually hsmall] with n hg hlogn hsm z hz hzs
  obtain ⟨ha, hΦ, ⟨hN6, hN1, hμ1, hNμ⟩, hM⟩ := hg
  have hzR : ‖z‖ ≤ R' := ((mem_ball_zero_iff.1 hz).le).trans (le_max_left _ _)
  obtain ⟨hdisc, -⟩ := hP5 ha hN6 hN1 hμ1 hNμ hΦ (R := R') (le_max_right _ _) (by simpa using hlogn)
  refine (hdisc hzR).trans ?_
  refine le_trans ?_ hsm
  have hE : 0 ≤ Real.exp (C₅ * R' ^ (3 / 2 : ℝ)) := (Real.exp_pos _).le
  have hmass : s.mass n ≤ max Mb 0 := hM.trans (le_max_left _ _)
  have ha0 : 0 ≤ s.a n ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by linarith [ha₅, ha]) _
  calc C₅ * s.a n ^ (-(1 / 3 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n))) *
        Real.exp (C₅ * R' ^ (3 / 2 : ℝ))
      = C₅ * s.a n ^ (-(1 / 3 : ℝ)) * s.mass n * Real.exp (C₅ * R' ^ (3 / 2 : ℝ)) := rfl
    _ ≤ C₅ * s.a n ^ (-(1 / 3 : ℝ)) * max Mb 0 * Real.exp (C₅ * R' ^ (3 / 2 : ℝ)) := by gcongr
    _ = s.a n ^ (-(1 / 3 : ℝ)) * (C₅ * max Mb 0 * Real.exp (C₅ * R' ^ (3 / 2 : ℝ))) := by ring

/-- **`L8RowFacts.l1`** (`∫|𝓗_n| ≤ C` on `[-R, R]`, `C` independent of `R`). On the negative axis the
raw average (`spinZ_L7_part5`, band form) compares `𝓗_n` with `∑ ω_j |F̂^{(0)}_{n,j}|`, whose integral is
the band mass (`spinZ_L7_band_mass`); on `[0, 1]` the damped inverse bound and on `[1, R]` the real
lobe bound `e^{-c₅ x^{3/2}}` (`spinZ_L7_part4`) are summed against `∑ D_j ≤ C M[Φ]`. -/
theorem l1 (E_enc : SpinZEnclosures) (hs : s.Admissible Mb) :
    ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop,
      ∫ x in (-R)..R, ‖rowSum (s.J n) (s.ω n) (s.H n) (x : ℂ)‖ ≤ C := by
  obtain ⟨Cs, C, c5, Cb, hCs, hC, hc5, hCb, hpk⟩ := package E_enc hs
  obtain ⟨a₅, C₅, ha₅, hC₅, hP5⟩ := spinZ_L7_part5 E_enc hs.hC1
  set M' : ℝ := max Mb 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set K1 : ℝ := C * Real.exp (C * 1 ^ (3 / 2 : ℝ)) * (C * M') with hK1
  set K2 : ℝ := C * (C * M') with hK2
  refine ⟨Cb * M' + 1 + K1 + K2 / c5, fun R hR => ?_⟩
  set R' : ℝ := max R 1 with hR'
  have hR'1 : 1 ≤ R' := le_max_right _ _
  have hlog := eventually_le_log_rpow 1 R' one_pos
  have hsmall := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 1 / 3)
    (C₅ * M' * Real.exp (C₅ * R' ^ (3 / 2 : ℝ)) * R') 1 one_pos
  filter_upwards [hpk 1 le_rfl, hpk R' hR'1, hol hs (R' + 1), hs.eventually_good a₅,
    hs.tendsto_a.eventually hlog, hs.tendsto_a.eventually hsmall] with n hn1 hn2 hhol hg hlogn hsm
  obtain ⟨hsum1, hdisc1, -⟩ := hn1
  obtain ⟨hsum2, -, hlobe, hint, hband, hRL⟩ := hn2
  obtain ⟨ha, hΦ, ⟨hN6, hN1, hμ1, hNμ⟩, hM⟩ := hg
  have hmass : s.mass n ≤ M' := hM.trans (le_max_left _ _)
  have hmass0 := s.mass_nonneg n
  set G : ℝ → ℝ := fun x => ‖rowSum (s.J n) (s.ω n) (s.H n) (x : ℂ)‖ with hG
  have hGcont : ContinuousOn G (Icc (-R') R') := by
    have hd : DifferentiableOn ℂ (rowSum (s.J n) (s.ω n) (s.H n)) (ball 0 (R' + 1)) := by
      unfold rowSum
      exact DifferentiableOn.fun_sum fun j hj =>
        (differentiableOn_const _).mul (hhol j (Finset.mem_range.1 hj))
    refine (hd.continuousOn.comp Complex.continuous_ofReal.continuousOn ?_).norm
    intro x hx
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [hx.1], hx.2⟩) (by linarith)
  have hG0 : ∀ x, 0 ≤ G x := fun x => norm_nonneg _
  have hGi : ∀ c d : ℝ, c ∈ Icc (-R') R' → d ∈ Icc (-R') R' → IntervalIntegrable G volume c d :=
    fun c d hc hd => (hGcont.mono (uIcc_subset_Icc hc hd)).intervalIntegrable
  have hGle : ∀ x : ℝ, G x ≤ ∑ j ∈ Finset.range (s.J n), ‖s.H n j (x : ℂ)‖ := by
    intro x
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (s.ω_nonneg n j)]
    exact mul_le_of_le_one_left (norm_nonneg _) (s.ω_le_one n j)
  -- band part
  have hband_pt : ∀ x ∈ Icc (-R') 0, G x ≤
      ∑ j ∈ Finset.range (s.J n), ‖airyFHatBand (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0 x‖ +
        s.a n ^ (-(1 / 3 : ℝ)) * (C₅ * M' * Real.exp (C₅ * R' ^ (3 / 2 : ℝ))) := by
    intro x hx
    obtain ⟨-, hB, -⟩ := hP5 ha hN6 hN1 hμ1 hNμ hΦ (R := R') hR'1 (by simpa using hlogn)
    have h1 := hB hx.1 hx.2
    have ha0 : 0 ≤ s.a n ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by linarith [ha₅, ha]) _
    have hbound : C₅ * s.a n ^ (-(1 / 3 : ℝ)) *
        (∫ p : ℝ × ℝ, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n))) *
        Real.exp (C₅ * R' ^ (3 / 2 : ℝ)) ≤
        s.a n ^ (-(1 / 3 : ℝ)) * (C₅ * M' * Real.exp (C₅ * R' ^ (3 / 2 : ℝ))) := by
      have hE : 0 ≤ Real.exp (C₅ * R' ^ (3 / 2 : ℝ)) := (Real.exp_pos _).le
      calc C₅ * s.a n ^ (-(1 / 3 : ℝ)) * s.mass n * Real.exp (C₅ * R' ^ (3 / 2 : ℝ))
          ≤ C₅ * s.a n ^ (-(1 / 3 : ℝ)) * M' * Real.exp (C₅ * R' ^ (3 / 2 : ℝ)) := by gcongr
        _ = _ := by ring
    set FB : ℂ := ∑ j ∈ Finset.range (s.J n), ((s.ω n j : ℝ) : ℂ) *
      airyFHatBand (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0 x with hFB
    have h2 : G x ≤ ‖FB‖ + ‖FB - rowSum (s.J n) (s.ω n) (s.H n) (x : ℂ)‖ := by
      have := norm_sub_le FB (FB - rowSum (s.J n) (s.ω n) (s.H n) (x : ℂ))
      simpa using this
    have h3 : ‖FB‖ ≤ ∑ j ∈ Finset.range (s.J n),
        ‖airyFHatBand (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0 x‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (s.ω_nonneg n j)]
      exact mul_le_of_le_one_left (norm_nonneg _) (s.ω_le_one n j)
    exact h2.trans (add_le_add h3 (h1.trans hbound))
  have hband_int := integral_le_band (G := G) (J := s.J n)
    (f := fun j x => ‖airyFHatBand (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0 x‖)
    (L := airyLn (s.a n)) (R := R') (ε := s.a n ^ (-(1 / 3 : ℝ)) * (C₅ * M' * Real.exp (C₅ * R' ^ (3 / 2 : ℝ))))
    (by linarith) hRL (hGcont.mono (Icc_subset_Icc_right (by linarith)))
    (fun j hj => hint j (Finset.mem_range.1 hj)) (fun j x => norm_nonneg _) hband_pt
  have hεR : s.a n ^ (-(1 / 3 : ℝ)) * (C₅ * M' * Real.exp (C₅ * R' ^ (3 / 2 : ℝ))) * R' ≤ 1 := by
    calc _ = s.a n ^ (-(1 / 3 : ℝ)) * (C₅ * M' * Real.exp (C₅ * R' ^ (3 / 2 : ℝ)) * R') := by ring
      _ ≤ 1 := hsm
  have hbandsum : (∑ j ∈ Finset.range (s.J n), ∫ x in Icc (-airyLn (s.a n)) 0,
      ‖airyFHatBand (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0 x‖) ≤ Cb * M' := by
    have : (∑ j ∈ Finset.range (s.J n), ∫ x in Icc (-airyLn (s.a n)) 0,
        ‖airyFHatBand (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0 x‖) =
        ∑ j ∈ Finset.range (s.J n), airyBandMass (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0 := rfl
    rw [this]
    exact hband.trans (by gcongr)
  -- middle part `[0, 1]`
  have hmid : ∫ x in (0 : ℝ)..1, G x ≤ K1 := by
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1, G x ≤ K1 := by
      intro x hx
      have hxn : ‖(x : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hx.1], hx.2⟩
      refine (hGle x).trans ?_
      calc ∑ j ∈ Finset.range (s.J n), ‖s.H n j (x : ℂ)‖
          ≤ ∑ j ∈ Finset.range (s.J n), C * airyD (s.a n) (s.Φ n) (s.N n) (s.μ n) Cs j *
              Real.exp (C * 1 ^ (3 / 2 : ℝ)) :=
            Finset.sum_le_sum fun j hj => hdisc1 j (Finset.mem_range.1 hj) _ hxn
        _ = C * Real.exp (C * 1 ^ (3 / 2 : ℝ)) *
              ∑ j ∈ Finset.range (s.J n), airyD (s.a n) (s.Φ n) (s.N n) (s.μ n) Cs j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ K1 := by
            rw [hK1]
            have hE : 0 ≤ Real.exp (C * 1 ^ (3 / 2 : ℝ)) := (Real.exp_pos _).le
            gcongr
            exact hsum1.trans (by gcongr)
    calc ∫ x in (0 : ℝ)..1, G x ≤ ∫ x in (0 : ℝ)..1, K1 :=
          intervalIntegral.integral_mono_on zero_le_one
            (hGi 0 1 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
            intervalIntegrable_const hpt
      _ = K1 := by simp
  -- lobe `[1, R']`
  have hlobe_int : ∫ x in (1 : ℝ)..R', G x ≤ K2 / c5 := by
    refine integral_le_lobe hc5 (by positivity) hR'1 (hGcont.mono (Icc_subset_Icc (by linarith) le_rfl))
      fun x hx => (hGle x).trans ?_
    calc ∑ j ∈ Finset.range (s.J n), ‖s.H n j (x : ℂ)‖
        ≤ ∑ j ∈ Finset.range (s.J n), C * airyD (s.a n) (s.Φ n) (s.N n) (s.μ n) Cs j *
            Real.exp (-c5 * x ^ (3 / 2 : ℝ)) :=
          Finset.sum_le_sum fun j hj => hlobe j (Finset.mem_range.1 hj) x hx.1 hx.2
      _ = C * Real.exp (-c5 * x ^ (3 / 2 : ℝ)) *
            ∑ j ∈ Finset.range (s.J n), airyD (s.a n) (s.Φ n) (s.N n) (s.μ n) Cs j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ K2 * Real.exp (-c5 * x ^ (3 / 2 : ℝ)) := by
          rw [hK2]
          have hE : 0 ≤ Real.exp (-c5 * x ^ (3 / 2 : ℝ)) := (Real.exp_pos _).le
          calc C * Real.exp (-c5 * x ^ (3 / 2 : ℝ)) *
                ∑ j ∈ Finset.range (s.J n), airyD (s.a n) (s.Φ n) (s.N n) (s.μ n) Cs j
              ≤ C * Real.exp (-c5 * x ^ (3 / 2 : ℝ)) * (C * M') := by
                gcongr; exact hsum2.trans (by gcongr)
            _ = _ := by ring
  have hR'mem : R' ∈ Icc (-R') R' := ⟨by linarith, le_rfl⟩
  have h0mem : (0 : ℝ) ∈ Icc (-R') R' := ⟨by linarith, by linarith⟩
  have h1mem : (1 : ℝ) ∈ Icc (-R') R' := ⟨by linarith, hR'1⟩
  have hnegmem : -R' ∈ Icc (-R') R' := ⟨le_rfl, by linarith⟩
  have hsplit : ∫ x in (-R')..R', G x =
      (∫ x in (-R')..0, G x) + (∫ x in (0 : ℝ)..1, G x) + ∫ x in (1 : ℝ)..R', G x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hGi _ _ hnegmem h0mem) (hGi _ _ h0mem h1mem),
      intervalIntegral.integral_add_adjacent_intervals
        ((hGi _ _ hnegmem h0mem).trans (hGi _ _ h0mem h1mem)) (hGi _ _ h1mem hR'mem)]
  have hmono : ∫ x in (-R)..R, G x ≤ ∫ x in (-R')..R', G x :=
    intervalIntegral.integral_mono_interval (by linarith [le_max_left R 1]) (by linarith)
      (le_max_left R 1) (Eventually.of_forall fun x => hG0 x) (hGi _ _ hnegmem hR'mem)
  calc ∫ x in (-R)..R, G x ≤ ∫ x in (-R')..R', G x := hmono
    _ = (∫ x in (-R')..0, G x) + (∫ x in (0 : ℝ)..1, G x) + ∫ x in (1 : ℝ)..R', G x := hsplit
    _ ≤ (Cb * M' + 1) + K1 + K2 / c5 := by
        have := hband_int
        gcongr
        linarith
    _ = Cb * M' + 1 + K1 + K2 / c5 := by ring

end L8Seq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.L8Seq.hol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms L8Seq.hol

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.L8Seq.conj_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms L8Seq.conj_symm

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.L8Seq.bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms L8Seq.bdd

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.L8Seq.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms L8Seq.raw

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.L8Seq.l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms L8Seq.l1

end FormalResearch.ModularBootstrap.Spin.SpinZ
