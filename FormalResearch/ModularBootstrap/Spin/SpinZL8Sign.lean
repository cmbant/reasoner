module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL8Assembly
public import FormalResearch.ModularBootstrap.Spin.SpinZL8Slices
public import FormalResearch.ModularBootstrap.Spin.SpinZL8Inputs
public import FormalResearch.ModularBootstrap.Spin.SpinZL5Sign

/-!
# SPIN-Z Part L (L11): discharging `L8SignFacts` from `SpinZL6Localisation`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, proof of Theorem L.8
(`spinnotes:L8`) and Corollary L.8a (`spinnotes:L8a`), combining `spinnotes:L5` (`eq:L28`),
`spinnotes:L6` (`eq:L29`), `spinnotes:L7`(4) (real-lobe integral bound `spinZ_L7_part4`), and the
2D-to-1D slice dictionary (`SpinZL8Slices`).

This module proves all three sign fields (`neg`, `signed`, `nontriv`) first for any moving-cutoff
feasible sequence `L8MovingFeasible u₁ s` with bounded cutoffs `|u₁ n| ≤ M` (`l8_sign_neg_moving`,
`l8_sign_signed_moving`, `l8_sign_nontriv_moving`), and specialises them to fixed cutoffs
`L8Feasible u₁ s` (`u₁ ∈ (a₁, a₁/2]`):
- `l8_sign_neg`: vanishing negative mass on `[-R, u₁]` from `eq:L28`(3) and `l8_slice_neg_le`;
- `l8_sign_signed`: signed mass `∫_{-R}^R (rowSum ...).re ≤ C exp(-c R^{3/2}) + ε` from
  `eq:L28`(1)–(3), `SpinZL6Localisation`, `spinZ_L7_part4`, `l8_slice_signed_le` (for `R ≥ |u₁|`),
  and `l8_slice_l1_le` (for `1 ≤ R < |u₁|`);
- `l8_sign_nontriv`: weighted absolute mass `≥ 1/16` on `[-R, R]` for `R ≥ R₁` from `eq:L28`(4),
  `SpinZL6Localisation`, `spinZ_L7_part4`, and `l8_slice_eqL29_and_nontriv`;
- `l8SignFacts_of_localisation`: packages these into `L8SignFacts`;
- `spinZSlackL8_of_localisation`: immediate corollary discharging `SpinZSlackL8` from
  `SpinZAuxEnclosure`, `SpinZEnclosures`, and `SpinZL6Localisation`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Finset
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.Special
open FormalResearch.ModularBootstrap.Integrality.Lattice

/-! ### Section 1: Elementary scaling, cutoff, and asymptotic helpers -/

/-- Constant factor `c_* · 12^{1/3}` in `airyScale a = airyScaleFactor * a^{1/3}`. -/
noncomputable def airyScaleFactor : ℝ := cStar * (12 : ℝ) ^ (1 / 3 : ℝ)

private lemma airyScaleFactor_pos : 0 < airyScaleFactor := by
  unfold airyScaleFactor
  exact mul_pos cStar_pos (Real.rpow_pos_of_pos (by norm_num) _)

private lemma airyScale_eq_factor_mul_rpow {a : ℝ} (ha : 0 < a) :
    airyScale a = airyScaleFactor * a ^ (1 / 3 : ℝ) := by
  unfold airyScale airyScaleFactor
  rw [Real.mul_rpow (by norm_num) ha.le, mul_assoc]

private lemma one_le_airyJMax {C1 a : ℝ} (hC1 : 0 < C1) (ha : Real.exp 1 ≤ a) :
    1 ≤ airyJMax C1 a := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hlog1 : 1 ≤ Real.log a := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ha
  have hpos : 0 < C1 * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by positivity
  unfold airyJMax
  have hceil : 0 < ⌈C1 * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ)⌉₊ := Nat.ceil_pos.2 hpos
  omega

private lemma eventually_airyScale_mul_le (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a : ℝ in atTop, airyScale a * M ≤ η * a := by
  have hsmall := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3)
    (airyScaleFactor * M) η hη
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with a ha hsm
  rw [airyScale_eq_factor_mul_rpow ha]
  have hpow : a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ)) * a := by
    calc a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ) + 1) := by congr 1; norm_num
      _ = a ^ (-(2 / 3 : ℝ)) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
      _ = a ^ (-(2 / 3 : ℝ)) * a := by rw [Real.rpow_one]
  calc airyScaleFactor * a ^ (1 / 3 : ℝ) * M
      = (a ^ (-(2 / 3 : ℝ)) * (airyScaleFactor * M)) * a := by rw [hpow]; ring
    _ ≤ η * a := mul_le_mul_of_nonneg_right hsm ha.le

private lemma tendsto_const_mul_inv_pow_atTop (C : ℝ) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun a : ℝ => C * (a ^ k)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun a : ℝ => a ^ k) atTop atTop := tendsto_pow_atTop hk.ne'
  have h2 : Tendsto (fun a : ℝ => (a ^ k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h1
  simpa using h2.const_mul C

private lemma eventually_exp_neg_rpow_le {c C ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → C * Real.exp (-c * R ^ (3 / 2 : ℝ)) ≤ ε := by
  have h1 : Tendsto (fun R : ℝ => c * R ^ (3 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul_atTop hc
  have h2 : Tendsto (fun R : ℝ => Real.exp (-(c * R ^ (3 / 2 : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
  have h3 : Tendsto (fun R : ℝ => C * Real.exp (-c * R ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
    have := h2.const_mul C
    simpa [neg_mul] using this
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (h3.eventually (ge_mem_nhds hε))
  exact ⟨R₀, hR₀⟩

private lemma intervalIntegral_eq_setIntegral_Icc {c d : ℝ} (hcd : c ≤ d) (f : ℝ → ℝ) :
    ∫ u in c..d, f u = ∫ u in Icc c d, f u := by
  rw [intervalIntegral.integral_of_le hcd, setIntegral_congr_set Ioc_ae_eq_Icc]

private lemma sum_airyW_lobe_le (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ J_max : ℕ) {R u_hi : ℝ}
    (hRhi : R ≤ u_hi) :
    ∑ j ∈ Finset.range (J_max + 1), airyW j *
        ∫ u in R..u_hi, ‖airyHShifted a Φ N μ j 0 (u : ℂ)‖ ≤
      ∑ j ∈ Finset.range (J_max + 1),
        ∫ u in Icc R u_hi, ‖airyHShifted a Φ N μ j 0 (u : ℂ)‖ := by
  refine Finset.sum_le_sum fun j _ => ?_
  rw [intervalIntegral_eq_setIntegral_Icc hRhi]
  have hnn : 0 ≤ ∫ u in Icc R u_hi, ‖airyHShifted a Φ N μ j 0 (u : ℂ)‖ :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _
  exact mul_le_of_le_one_left hnn (airyW_le_one j)

private lemma continuousOn_rowSum_real {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M J₁ : ℕ) (ω : ℕ → ℝ) {c d : ℝ}
    (hJκ : (J₁ : ℝ) ≤ kappaStar * a) (hEd : (J₁ : ℝ) ≤ kappaStar * a - airyScale a * d) :
    ContinuousOn (fun u : ℝ => rowSum (J₁ + 1) ω (fun j => airyHShifted a Φ N M j 0) (u : ℂ))
      (Icc c d) := by
  have hsum : ∀ s : Finset ℕ,
      (∀ j ∈ s, ContinuousOn (fun u : ℝ => ((ω j : ℝ) : ℂ) * airyHShifted a Φ N M j 0 (u : ℂ)) (Icc c d)) →
      ContinuousOn (fun u : ℝ => ∑ j ∈ s, ((ω j : ℝ) : ℂ) * airyHShifted a Φ N M j 0 (u : ℂ)) (Icc c d) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using continuousOn_const
    | @insert k s hk ih =>
      intro hs
      have h1 : (fun u : ℝ => ∑ j ∈ insert k s, ((ω j : ℝ) : ℂ) * airyHShifted a Φ N M j 0 (u : ℂ)) =
          fun u : ℝ => ((ω k : ℝ) : ℂ) * airyHShifted a Φ N M k 0 (u : ℂ) +
            ∑ j ∈ s, ((ω j : ℝ) : ℂ) * airyHShifted a Φ N M j 0 (u : ℂ) := by
        ext u; exact Finset.sum_insert hk
      rw [h1]
      exact (hs k (Finset.mem_insert_self k s)).add
        (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
  unfold rowSum
  refine hsum _ fun j hj => ?_
  have hjle : (j : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact continuousOn_const.mul (continuousOn_airyHShifted_real ha hΦ N M j (hjle.trans hJκ) (hjle.trans hEd))

/-! ### Moving-cutoff feasible sequences (`spinnotes:L5`, `spinnotes:L8`, `spinnotes:L8a`) -/

/-- **Moving-cutoff feasible sequence (`spinnotes:L5`, `spinnotes:L8`, `spinnotes:L8a`)**:
`a_n → ∞` (`a_n ≥ 100`), `Φ_n ∈ SpinTestClass a_n` (swap-symmetric), `M[Φ_n] = 1`, `Φ_n ≥ 0` on
`Ω_0^ℤ(T_n)` with `T_n = κ_* a_n - s_{a_n} u₁ n`, `Φ_{n,vac} ≥ -a_n^{-42}`, and the shifts
`N = 6K`, `μ = 3K`, `K = ⌈10 log a⌉`. Constant `u₁` recovers `L8Feasible`. -/
structure L8MovingFeasible (u₁ : ℕ → ℝ) (s : L8Seq) : Prop where
  tendsto_a : Tendsto s.a atTop atTop
  a_ge : ∀ n, 100 ≤ s.a n
  N_eq : ∀ n, s.N n = 6 * nuTildeK (s.a n)
  μ_eq : ∀ n, s.μ n = 3 * nuTildeK (s.a n)
  test : ∀ n, SpinTestClass (s.a n) (s.Φ n)
  mass_eq : ∀ n, ∫ p : ℝ × ℝ, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n)) = 1
  feasible : ∀ n, ∀ p : ℝ × ℝ, p ∈ narOmega →
    kappaStar * s.a n - airyScale (s.a n) * u₁ n ≤ p.1 + p.2 →
    0 ≤ spinEvalT (s.Φ n) p
  vac : ∀ n, -(s.a n ^ 42)⁻¹ ≤ spinPhiVac (s.a n) (s.Φ n)

lemma L8Feasible.toMoving {u₁ : ℝ} {s : L8Seq} (hfs : L8Feasible u₁ s) :
    L8MovingFeasible (fun _ => u₁) s :=
  ⟨hfs.tendsto_a, hfs.a_ge, hfs.N_eq, hfs.μ_eq, hfs.test, hfs.mass_eq, hfs.feasible, hfs.vac⟩

/-! ### Section 2: `L8SignRows.neg` (vanishing negative mass on `[-R, u₁ n]`) -/

/-- **Feasible-band negative mass vanishes for moving cutoffs (`spinnotes:L5` + `spinnotes:L8` +
`spinnotes:L8a`):** for any sequence `u₁ : ℕ → ℝ` with `|u₁ n| ≤ R` eventually and any moving
feasible sequence `L8MovingFeasible u₁ s` with `0 < s.C1`, the weighted negative-part sum on
`[-R, u₁ n]` tends to `0` as `n → ∞`. -/
theorem l8_sign_neg_moving (E : SpinZAuxEnclosure) {u₁ : ℕ → ℝ} {s : L8Seq}
    (hC1 : 0 < s.C1) (hfs : L8MovingFeasible u₁ s) (R : ℝ)
    (hu₁ : ∀ᶠ n in atTop, |u₁ n| ≤ R) :
    Tendsto (fun n => ∑ j ∈ Finset.range (s.J n),
      s.ω n j * ∫ x in (-R)..(u₁ n), max (-(s.H n j (x : ℂ)).re) 0) atTop (𝓝 0) := by
  obtain ⟨a_L5, C_L5, hC_L5, ha_L5, hL5⟩ := spinZ_L5_eqL28 E
  obtain ⟨a_c, C_c, ha_c, _, hCardy⟩ := cardySliceRatio_window_bounds (C1 := s.C1) (K2 := 1) hC1 one_pos
  have hlogR : ∀ᶠ a : ℝ in atTop, R ≤ 1 * (Real.log a) ^ (2 / 3 : ℝ) :=
    eventually_le_log_rpow 1 R one_pos
  have hT_bd : ∀ᶠ a : ℝ in atTop, airyScale a * R ≤ (1 / 100 : ℝ) * a :=
    eventually_airyScale_mul_le R (by norm_num)
  have hER_bd : ∀ᶠ a : ℝ in atTop, airyScale a * R ≤ 9 * a :=
    eventually_airyScale_mul_le R (by norm_num)
  have hup_tendsto : Tendsto (fun n : ℕ => C_L5 * (s.a n ^ 42)⁻¹) atTop (𝓝 0) :=
    (tendsto_const_mul_inv_pow_atTop C_L5 (by norm_num : 0 < 42)).comp hfs.tendsto_a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tendsto ?_ ?_
  · filter_upwards [hu₁] with n hn
    exact Finset.sum_nonneg fun j _ => mul_nonneg (s.ω_nonneg n j)
      (intervalIntegral.integral_nonneg (abs_le.1 hn).1 fun _ _ => le_max_right _ _)
  · filter_upwards [hfs.tendsto_a.eventually_ge_atTop (max a_L5 a_c),
      hfs.tendsto_a.eventually hlogR, hfs.tendsto_a.eventually hT_bd,
      hfs.tendsto_a.eventually hER_bd, hu₁] with n hage hlogRn hTn hERn hn
    have haL5 : a_L5 ≤ s.a n := (le_max_left _ _).trans hage
    have hac : a_c ≤ s.a n := (le_max_right _ _).trans hage
    have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
    have ha0 : 0 < s.a n := by linarith
    have hs_pos : 0 < airyScale (s.a n) := airyScale_pos ha0
    have hRu1 : -R ≤ u₁ n := (abs_le.1 hn).1
    have hu1R : u₁ n ≤ R := (abs_le.1 hn).2
    have hT_le : kappaStar * s.a n - airyScale (s.a n) * u₁ n ≤ (kappaStar + 1 / 100) * s.a n := by
      have h1 : airyScale (s.a n) * (-u₁ n) ≤ airyScale (s.a n) * R :=
        mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
      linarith
    have hEc : kappaStar * s.a n - airyScale (s.a n) * (-R) ≤ 10 * s.a n := by
      have hκ : kappaStar < 1 := kappaStar_lt_one
      nlinarith
    have hneg_L5 := (hL5 (s.a n) haL5 (kappaStar * s.a n - airyScale (s.a n) * u₁ n) hT_le
      (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)).2.2.1
    set J₁ := 2 * airyJMax s.C1 (s.a n)
    have hu₁_abs : |u₁ n| ≤ 1 * (Real.log (s.a n)) ^ (2 / 3 : ℝ) := hn.trans hlogRn
    have hwin_u1 := hCardy hac (j := J₁) (u := u₁ n) le_rfl hu₁_abs
    have hcardy_lo : ∀ j ≤ J₁, ∀ u ∈ Icc (-R) (u₁ n), 1 / 2 ≤ cardySliceRatio (s.a n) j u := by
      intro j hj u hu
      have hu_abs : |u| ≤ 1 * (Real.log (s.a n)) ^ (2 / 3 : ℝ) :=
        (abs_le.2 ⟨hu.1, hu.2.trans hu1R⟩).trans hlogRn
      exact (hCardy hac hj hu_abs).2.2.2.1
    have hres := l8_slice_neg_le ha2 (hfs.test n) (6 * nuTildeK (s.a n)) (3 * nuTildeK (s.a n)) J₁
      hRu1 (by positivity : 0 ≤ C_L5 * (s.a n ^ 42)⁻¹) (by norm_num : (0 : ℝ) < 1 / 2)
      hwin_u1.2.1 hwin_u1.1 hEc
      (airyChi_nonneg s.C1 (s.a n)) (fun j _ => airyChi_le_one s.C1 (s.a n) j)
      hcardy_lo hneg_L5
    have hdiv : C_L5 * (s.a n ^ 42)⁻¹ / (2 * (1 / 2 : ℝ)) = C_L5 * (s.a n ^ 42)⁻¹ := by ring
    rw [hdiv] at hres
    have hEq : ∑ j ∈ Finset.range (s.J n), s.ω n j *
          ∫ x in (-R)..(u₁ n), max (-(s.H n j (x : ℂ)).re) 0 =
        ∑ j ∈ Finset.range (J₁ + 1), (airyW j * airyChi s.C1 (s.a n) j) *
          ∫ u in (-R)..(u₁ n), max (-(airyHShifted (s.a n) (s.Φ n)
            (6 * nuTildeK (s.a n)) (3 * nuTildeK (s.a n)) j 0 (u : ℂ)).re) 0 := by
      unfold L8Seq.J L8Seq.ω L8Seq.H airyOmega
      rw [hfs.N_eq n, hfs.μ_eq n]
    rw [hEq]
    exact hres

/-- **Feasible-band negative mass vanishes (`L8SignRows.neg`, `spinnotes:L5` + `spinnotes:L8`):**
for any `u₁ < 0` and any contradiction sequence `L8Feasible u₁ s` with `0 < s.C1`, the weighted
negative-part sum on `[-R, u₁]` tends to `0` as `n → ∞`. -/
theorem l8_sign_neg (E : SpinZAuxEnclosure) {u₁ : ℝ} (hu₁ : u₁ < 0) {s : L8Seq}
    (hC1 : 0 < s.C1) (hfs : L8Feasible u₁ s) :
    ∀ R : ℝ, -R < u₁ →
      Tendsto (fun n => ∑ j ∈ Finset.range (s.J n),
        s.ω n j * ∫ x in (-R)..u₁, max (-(s.H n j (x : ℂ)).re) 0) atTop (𝓝 0) :=
  fun R hRu₁ => l8_sign_neg_moving E hC1 hfs.toMoving R
    (Eventually.of_forall fun _ => by rw [abs_of_neg hu₁]; linarith)

/-! ### Section 3: `L8SignRows.nontriv` (weighted `L¹` nontriviality `≥ 1/16`) -/

/-- **Weighted `L¹` nontriviality for moving cutoffs (`eq:L29` + `spinnotes:L6` + `spinnotes:L7`(4)):**
given `M > 0`, `|u₁ n| ≤ M` eventually, and the localisation constants `K₁, C₁, C_L6, a_L6` for
`U₀ = airyScaleFactor * M`, there is `R₁` such that for every `R ≥ R₁`, eventually
`1/16 ≤ ∑ ω_j ∫_{-R}^R ‖H̃_j‖`. -/
theorem l8_sign_nontriv_moving (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    {u₁ : ℕ → ℝ} {M K₁ C₁ C_L6 a_L6 : ℝ}
    (hu₁ : ∀ᶠ n in atTop, |u₁ n| ≤ M)
    (hK₁ : 0 < K₁) (hC₁ : 0 < C₁) (hC_L6 : 0 < C_L6)
    (hloc : ∀ {a : ℝ}, a_L6 ≤ a →
      ∀ {T : ℝ}, |T - kappaStar * a| ≤ (airyScaleFactor * M) * a ^ (1 / 3 : ℝ) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      (∀ p : ℝ × ℝ, p ∈ narOmega → T ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) →
      -(a ^ 42)⁻¹ ≤ spinPhiVac a Φ →
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) = 1 →
        ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T ∧
            ¬ (|p.1 - p.2| ≤ (airyJMax C₁ a : ℝ) ∧
                kappaStar * a - K₁ * a ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) ≤ p.1 + p.2)},
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a) ≤ ENNReal.ofReal (C_L6 * (a ^ 20)⁻¹))
    {s : L8Seq} (hsC1 : s.C1 = C₁) (hfs : L8MovingFeasible u₁ s) :
    ∃ R₁ : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ᶠ n in atTop,
      1 / 16 ≤ ∑ j ∈ Finset.range (s.J n), s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ := by
  have hsf := airyScaleFactor_pos
  set K₂ : ℝ := K₁ / airyScaleFactor with hK₂_def
  have hK₂ : 0 < K₂ := div_pos hK₁ hsf
  obtain ⟨a_L5, C_L5, hC_L5, ha_L5, hL5⟩ := spinZ_L5_eqL28 E
  obtain ⟨a_c, _, ha_c, _, hCardy⟩ := cardySliceRatio_window_bounds hC₁ hK₂
  obtain ⟨Cs₀, _, hpart4⟩ := spinZ_L7_part4 E' hK₂ hC₁
  obtain ⟨a_lobe, C_lobe, _, _, c6, ha_lobe, hC_lobe, _, _, hc6, hP4⟩ := hpart4 le_rfl
  obtain ⟨R_tail, hR_tail⟩ := eventually_exp_neg_rpow_le (C := C_lobe) hc6 (by norm_num : (0 : ℝ) < 1 / 32)
  refine ⟨max (max 1 M) R_tail, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := ((le_max_left 1 M).trans (le_max_left _ _)).trans hR
  have hRM : M ≤ R := ((le_max_right 1 M).trans (le_max_left _ _)).trans hR
  have hR_tail' : C_lobe * Real.exp (-c6 * R ^ (3 / 2 : ℝ)) ≤ 1 / 32 :=
    hR_tail R ((le_max_right _ _).trans hR)
  have hlogR : ∀ᶠ a : ℝ in atTop, R ≤ K₂ * (Real.log a) ^ (2 / 3 : ℝ) :=
    eventually_le_log_rpow K₂ R hK₂
  have hT_bd : ∀ᶠ a : ℝ in atTop, airyScale a * M ≤ (1 / 100 : ℝ) * a :=
    eventually_airyScale_mul_le M (by norm_num)
  have herr_tendsto : Tendsto (fun a : ℝ => (C_L5 * (a ^ 42)⁻¹ + C_L6 * (a ^ 20)⁻¹) / 4)
      atTop (𝓝 0) := by
    have h1 := tendsto_const_mul_inv_pow_atTop C_L5 (by norm_num : 0 < 42)
    have h2 := tendsto_const_mul_inv_pow_atTop C_L6 (by norm_num : 0 < 20)
    simpa using (h1.add h2).div_const 4
  have herr_small : ∀ᶠ a : ℝ in atTop, (C_L5 * (a ^ 42)⁻¹ + C_L6 * (a ^ 20)⁻¹) / 4 ≤ 1 / 32 :=
    herr_tendsto.eventually (ge_mem_nhds (by norm_num))
  set a_min : ℝ := max (max (max a_L5 a_L6) (max a_c a_lobe)) (Real.exp 1)
  filter_upwards [hfs.tendsto_a.eventually_ge_atTop a_min,
      hfs.tendsto_a.eventually hlogR, hfs.tendsto_a.eventually hT_bd,
      hfs.tendsto_a.eventually eventually_nuTilde_shifts,
      hfs.tendsto_a.eventually herr_small, hu₁] with n hage hRhi hTn hsh herr hn
  have haL5 : a_L5 ≤ s.a n :=
    (((le_max_left a_L5 a_L6).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hage
  have haL6 : a_L6 ≤ s.a n :=
    (((le_max_right a_L5 a_L6).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hage
  have hac : a_c ≤ s.a n :=
    (((le_max_left a_c a_lobe).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hage
  have halobe : a_lobe ≤ s.a n :=
    (((le_max_right a_c a_lobe).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hage
  have hae : Real.exp 1 ≤ s.a n := (le_max_right _ _).trans hage
  have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
  have ha0 : 0 < s.a n := by linarith
  have hRu1 : -R ≤ u₁ n := by linarith [(abs_le.1 hn).1]
  have hu1R : u₁ n ≤ R := (abs_le.1 hn).2.trans hRM
  set a := s.a n
  set T := kappaStar * a - airyScale a * u₁ n
  set u_hi := K₂ * (Real.log a) ^ (2 / 3 : ℝ)
  set J_max := airyJMax C₁ a
  set J₁ := 2 * J_max
  have hs_pos : 0 < airyScale a := airyScale_pos ha0
  have hElo_eq : airyScale a * u_hi = K₁ * a ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) := by
    dsimp only [u_hi]
    rw [airyScale_eq_factor_mul_rpow ha0, hK₂_def]
    field_simp [hsf.ne']
  have hT_le : T ≤ (kappaStar + 1 / 100) * a := by
    dsimp only [T]
    have h1 : airyScale a * (-u₁ n) ≤ airyScale a * M :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hn).1]) hs_pos.le
    linarith
  have hT_abs : |T - kappaStar * a| ≤ (airyScaleFactor * M) * a ^ (1 / 3 : ℝ) := by
    dsimp only [T]
    have h1 : kappaStar * a - airyScale a * u₁ n - kappaStar * a = -(airyScale a * u₁ n) := by ring
    rw [h1, abs_neg, abs_mul, abs_of_pos hs_pos, airyScale_eq_factor_mul_rpow ha0]
    have h2 : airyScaleFactor * a ^ (1 / 3 : ℝ) * |u₁ n| ≤ airyScaleFactor * a ^ (1 / 3 : ℝ) * M :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    linarith
  have hneg_lo := (hL5 a haL5 T hT_le (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)).2.2.2
  have hout_raw := hloc haL6 hT_abs (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)
  have hout : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T ∧
        ¬ (|p.1 - p.2| ≤ (J_max : ℝ) ∧ kappaStar * a - airyScale a * u_hi ≤ p.1 + p.2)},
      ENNReal.ofReal |nuTildeHn a (spinEvalT (s.Φ n)) (6 * nuTildeK a) (3 * nuTildeK a) p|
        ∂(nuTildeV a) ≤ ENNReal.ofReal (C_L6 * (a ^ 20)⁻¹) := by
    simpa only [hElo_eq] using hout_raw
  have hu_hi_nn : 0 ≤ u_hi := by
    dsimp only [u_hi]
    exact mul_nonneg hK₂.le (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hJ_le : J_max ≤ J₁ := by dsimp only [J₁]; omega
  have hwin_hi := hCardy hac (j := J_max) (u := u_hi) hJ_le (by rw [abs_of_nonneg hu_hi_nn])
  have hcardy_hi : ∀ j ≤ J_max, ∀ u ∈ Icc (u₁ n) u_hi, cardySliceRatio a j u ≤ 2 := by
    intro j hj u hu
    have hu_abs : |u| ≤ u_hi := abs_le.2 ⟨by linarith [hu.1, hRu1, hRhi], hu.2⟩
    exact (hCardy hac (hj.trans hJ_le) hu_abs).2.2.2.2
  have hJ_pos : 1 ≤ J_max := one_le_airyJMax hC₁ hae
  have hnontriv_raw := (l8_slice_eqL29_and_nontriv ha2 (hfs.test n)
    (6 * nuTildeK a) (3 * nuTildeK a) J_max J₁ hJ_le hRu1 hu1R hRhi
    (by positivity : 0 ≤ C_L6 * (a ^ 20)⁻¹) (by norm_num : (0 : ℝ) < 2)
    hwin_hi.2.1 hwin_hi.1
    (airyChi_nonneg C₁ a) (fun j hj => airyChi_eq_one_of_le hJ_pos hj)
    hcardy_hi hneg_lo hout).2.2
  -- Bound the real-lobe tail via `spinZ_L7_part4`
  obtain ⟨hN1, hμ1, hNμ⟩ := hsh
  have hlobe_P4 := (hP4 halobe (dvd_mul_right 6 (nuTildeK a)) hN1 hμ1 hNμ (hfs.test n)).2.2.2 hR1 hRhi
  rw [hfs.mass_eq n, mul_one] at hlobe_P4
  have hlobe_bd : ∑ j ∈ Finset.range (J_max + 1), airyW j *
      ∫ u in R..u_hi, ‖airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0 (u : ℂ)‖ ≤
      1 / 32 :=
    (sum_airyW_lobe_le a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) J_max hRhi).trans
      (hlobe_P4.trans hR_tail')
  have hEq : ∑ j ∈ Finset.range (s.J n), s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ =
      ∑ j ∈ Finset.range (J₁ + 1), (airyW j * airyChi C₁ a j) *
        ∫ u in (-R)..R, ‖airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0 (u : ℂ)‖ := by
    unfold L8Seq.J L8Seq.ω L8Seq.H airyOmega
    rw [hsC1, hfs.N_eq n, hfs.μ_eq n]
  rw [hEq]
  linarith [hnontriv_raw, hlobe_bd, herr]

/-- **Weighted `L¹` nontriviality (`L8SignRows.nontriv`, `eq:L29` + `spinnotes:L6` + `spinnotes:L7`(4)):**
given the localisation constants `K₁, C₁, C_L6, a_L6` for `U₀ = airyScaleFactor * (-u₁)`, there is
`R₁` such that for every `R ≥ R₁`, eventually `1/16 ≤ ∑ ω_j ∫_{-R}^R ‖H̃_j‖`. -/
theorem l8_sign_nontriv (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    {u₁ K₁ C₁ C_L6 a_L6 : ℝ} (hu₁ : u₁ < 0)
    (hK₁ : 0 < K₁) (hC₁ : 0 < C₁) (hC_L6 : 0 < C_L6)
    (hloc : ∀ {a : ℝ}, a_L6 ≤ a →
      ∀ {T : ℝ}, |T - kappaStar * a| ≤ (airyScaleFactor * (-u₁)) * a ^ (1 / 3 : ℝ) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      (∀ p : ℝ × ℝ, p ∈ narOmega → T ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) →
      -(a ^ 42)⁻¹ ≤ spinPhiVac a Φ →
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) = 1 →
        ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T ∧
            ¬ (|p.1 - p.2| ≤ (airyJMax C₁ a : ℝ) ∧
                kappaStar * a - K₁ * a ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) ≤ p.1 + p.2)},
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a) ≤ ENNReal.ofReal (C_L6 * (a ^ 20)⁻¹))
    {s : L8Seq} (hsC1 : s.C1 = C₁) (hfs : L8Feasible u₁ s) :
    ∃ R₁ : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ᶠ n in atTop,
      1 / 16 ≤ ∑ j ∈ Finset.range (s.J n), s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ :=
  l8_sign_nontriv_moving E E' (M := -u₁)
    (Eventually.of_forall fun _ => by rw [abs_of_neg hu₁]) hK₁ hC₁ hC_L6 hloc hsC1 hfs.toMoving

/-! ### Section 4: `L8SignRows.signed` (signed mass `≤ C exp(-c R^{3/2}) + ε`) -/

/-- **Signed mass upper bound for moving cutoffs (`eq:L28`(1)–(3) + `spinnotes:L6` +
`spinnotes:L7`(4)):** given `M > 0`, `|u₁ n| ≤ M` eventually, and the localisation constants for
`U₀ = airyScaleFactor * M`: for `R ≥ M`, uses `l8_slice_signed_le` with `spinZ_L5_eqL28`,
`SpinZL6Localisation`, `cardySliceRatio_window_bounds`, and `spinZ_L7_part4`; for `1 ≤ R < M`,
bounds `∫_{-R}^R (rowSum).re ≤ ∫_{-R}^R ‖rowSum‖ ≤ 2` via `l8_slice_l1_le` and absorbs `2` into
`C exp(-c R^{3/2})`. -/
theorem l8_sign_signed_moving (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    {u₁ : ℕ → ℝ} {M K₁ C₁ C_L6 a_L6 : ℝ}
    (hu₁ : ∀ᶠ n in atTop, |u₁ n| ≤ M)
    (hK₁ : 0 < K₁) (hC₁ : 0 < C₁) (hC_L6 : 0 < C_L6)
    (hloc : ∀ {a : ℝ}, a_L6 ≤ a →
      ∀ {T : ℝ}, |T - kappaStar * a| ≤ (airyScaleFactor * M) * a ^ (1 / 3 : ℝ) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      (∀ p : ℝ × ℝ, p ∈ narOmega → T ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) →
      -(a ^ 42)⁻¹ ≤ spinPhiVac a Φ →
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) = 1 →
        ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T ∧
            ¬ (|p.1 - p.2| ≤ (airyJMax C₁ a : ℝ) ∧
                kappaStar * a - K₁ * a ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) ≤ p.1 + p.2)},
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a) ≤ ENNReal.ofReal (C_L6 * (a ^ 20)⁻¹))
    {s : L8Seq} (hsC1 : s.C1 = C₁) (hfs : L8MovingFeasible u₁ s) :
    ∃ C c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R → ∀ ε > 0, ∀ᶠ n in atTop,
      ∫ x in (-R)..R, (rowSum (s.J n) (s.ω n) (s.H n) (x : ℂ)).re ≤
        C * Real.exp (-c * R ^ (3 / 2 : ℝ)) + ε := by
  have hsf := airyScaleFactor_pos
  set K₂ : ℝ := K₁ / airyScaleFactor with hK₂_def
  have hK₂ : 0 < K₂ := div_pos hK₁ hsf
  obtain ⟨a_L5, C_L5, hC_L5, ha_L5, hL5⟩ := spinZ_L5_eqL28 E
  obtain ⟨a_c, C_c, ha_c, hC_c, hCardy⟩ := cardySliceRatio_window_bounds hC₁ hK₂
  obtain ⟨Cs₀, _, hpart4⟩ := spinZ_L7_part4 E' hK₂ hC₁
  obtain ⟨a_lobe, C_lobe, _, _, c6, ha_lobe, hC_lobe, _, _, hc6, hP4⟩ := hpart4 le_rfl
  set R_cap : ℝ := max 1 M
  set C_signed : ℝ := max (2 * C_lobe) (2 * Real.exp (c6 * R_cap ^ (3 / 2 : ℝ)))
  refine ⟨C_signed, c6, hc6, fun R hR1 ε hε => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hlogR : ∀ᶠ a : ℝ in atTop, R ≤ K₂ * (Real.log a) ^ (2 / 3 : ℝ) :=
    eventually_le_log_rpow K₂ R hK₂
  have hT_bd : ∀ᶠ a : ℝ in atTop, airyScale a * M ≤ (1 / 100 : ℝ) * a :=
    eventually_airyScale_mul_le M (by norm_num)
  have hER_bd : ∀ᶠ a : ℝ in atTop, airyScale a * R ≤ 9 * a :=
    eventually_airyScale_mul_le R (by norm_num)
  by_cases hRu : M ≤ R
  · -- Case 1: `-R ≤ u₁ n ≤ R` eventually, apply `l8_slice_signed_le`
    have herr_tendsto : Tendsto (fun a : ℝ =>
        (C_L5 * (a ^ 42)⁻¹ + C_L5 * (a ^ 42)⁻¹ + C_L6 * (a ^ 20)⁻¹) / 2 +
          (C_c * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ))) * (1 + C_L5 * (a ^ 42)⁻¹))
        atTop (𝓝 0) := by
      have h1 := tendsto_const_mul_inv_pow_atTop C_L5 (by norm_num : 0 < 42)
      have h2 := tendsto_const_mul_inv_pow_atTop C_L6 (by norm_num : 0 < 20)
      have h3 : Tendsto (fun a : ℝ => C_c * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)))
          atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_mul_log_rpow (p := 1 / 3) (q := 2 / 3) (by norm_num)).const_mul C_c
      have h4 : Tendsto (fun a : ℝ => 1 + C_L5 * (a ^ 42)⁻¹) atTop (𝓝 1) := by
        simpa using h1.const_add 1
      have hsum1 : Tendsto (fun a : ℝ => (C_L5 * (a ^ 42)⁻¹ + C_L5 * (a ^ 42)⁻¹ + C_L6 * (a ^ 20)⁻¹) / 2)
          atTop (𝓝 0) := by
        simpa using ((h1.add h1).add h2).div_const 2
      have hprod : Tendsto (fun a : ℝ =>
          (C_c * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ))) * (1 + C_L5 * (a ^ 42)⁻¹))
          atTop (𝓝 0) := by
        simpa using h3.mul h4
      simpa using hsum1.add hprod
    have herr_small : ∀ᶠ a : ℝ in atTop,
        (C_L5 * (a ^ 42)⁻¹ + C_L5 * (a ^ 42)⁻¹ + C_L6 * (a ^ 20)⁻¹) / 2 +
          (C_c * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ))) * (1 + C_L5 * (a ^ 42)⁻¹) ≤ ε :=
      herr_tendsto.eventually (ge_mem_nhds hε)
    set a_min : ℝ := max (max (max a_L5 a_L6) (max a_c a_lobe)) (Real.exp 1)
    filter_upwards [hfs.tendsto_a.eventually_ge_atTop a_min,
        hfs.tendsto_a.eventually hlogR, hfs.tendsto_a.eventually hT_bd,
        hfs.tendsto_a.eventually hER_bd, hfs.tendsto_a.eventually eventually_nuTilde_shifts,
        hfs.tendsto_a.eventually herr_small, hu₁] with n hage hRhi hTn hERn hsh herr hn
    have haL5 : a_L5 ≤ s.a n :=
      (((le_max_left a_L5 a_L6).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hage
    have haL6 : a_L6 ≤ s.a n :=
      (((le_max_right a_L5 a_L6).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hage
    have hac : a_c ≤ s.a n :=
      (((le_max_left a_c a_lobe).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hage
    have halobe : a_lobe ≤ s.a n :=
      (((le_max_right a_c a_lobe).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hage
    have hae : Real.exp 1 ≤ s.a n := (le_max_right _ _).trans hage
    have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
    have ha0 : 0 < s.a n := by linarith
    have hRu1 : -R ≤ u₁ n := by linarith [(abs_le.1 hn).1]
    have hu1R : u₁ n ≤ R := (abs_le.1 hn).2.trans hRu
    set a := s.a n
    set T := kappaStar * a - airyScale a * u₁ n
    set u_hi := K₂ * (Real.log a) ^ (2 / 3 : ℝ)
    set J_max := airyJMax C₁ a
    set J₁ := 2 * J_max
    set δ := C_c * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)
    have hs_pos : 0 < airyScale a := airyScale_pos ha0
    have hElo_eq : airyScale a * u_hi = K₁ * a ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) := by
      dsimp only [u_hi]
      rw [airyScale_eq_factor_mul_rpow ha0, hK₂_def]
      field_simp [hsf.ne']
    have hT_le : T ≤ (kappaStar + 1 / 100) * a := by
      dsimp only [T]
      have h1 : airyScale a * (-u₁ n) ≤ airyScale a * M :=
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hn).1]) hs_pos.le
      linarith
    have hT_abs : |T - kappaStar * a| ≤ (airyScaleFactor * M) * a ^ (1 / 3 : ℝ) := by
      dsimp only [T]
      have h1 : kappaStar * a - airyScale a * u₁ n - kappaStar * a = -(airyScale a * u₁ n) := by ring
      rw [h1, abs_neg, abs_mul, abs_of_pos hs_pos, airyScale_eq_factor_mul_rpow ha0]
      have h2 : airyScaleFactor * a ^ (1 / 3 : ℝ) * |u₁ n| ≤ airyScaleFactor * a ^ (1 / 3 : ℝ) * M :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      linarith
    have hEhi : kappaStar * a + airyScale a * R ≤ 10 * a := by
      have hκ : kappaStar < 1 := kappaStar_lt_one
      nlinarith
    obtain ⟨habs_L5, hsig_L5, hneg_L5, -⟩ :=
      hL5 a haL5 T hT_le (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)
    have hout_raw := hloc haL6 hT_abs (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)
    have hout : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T ∧
          ¬ (|p.1 - p.2| ≤ (J_max : ℝ) ∧ kappaStar * a - airyScale a * u_hi ≤ p.1 + p.2)},
        ENNReal.ofReal |nuTildeHn a (spinEvalT (s.Φ n)) (6 * nuTildeK a) (3 * nuTildeK a) p|
          ∂(nuTildeV a) ≤ ENNReal.ofReal (C_L6 * (a ^ 20)⁻¹) := by
      simpa only [hElo_eq] using hout_raw
    have hu_hi_nn : 0 ≤ u_hi := by
      dsimp only [u_hi]
      exact mul_nonneg hK₂.le (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    have hJ_le : J_max ≤ J₁ := by dsimp only [J₁]; omega
    have hwin_R := hCardy hac (j := J₁) (u := R) le_rfl (by rw [abs_of_pos hR_pos]; exact hRhi)
    have hwin_hi := hCardy hac (j := J_max) (u := u_hi) hJ_le (by rw [abs_of_nonneg hu_hi_nn])
    have hcardy_R : ∀ j ≤ J₁, ∀ u ∈ Icc (-R) R,
        1 / 2 ≤ cardySliceRatio a j u ∧ |cardySliceRatio a j u - 1| ≤ δ := by
      intro j hj u hu
      have hu_abs : |u| ≤ u_hi := (abs_le.2 hu).trans hRhi
      have hw := hCardy hac hj hu_abs
      exact ⟨hw.2.2.2.1, hw.2.2.1⟩
    have hcardy_lobe : ∀ j ≤ J_max, ∀ u ∈ Icc R u_hi, cardySliceRatio a j u ≤ 2 := by
      intro j hj u hu
      have hu_abs : |u| ≤ u_hi := abs_le.2 ⟨by linarith [hu.1, hR_pos], hu.2⟩
      exact (hCardy hac (hj.trans hJ_le) hu_abs).2.2.2.2
    have hJ_pos : 1 ≤ J_max := one_le_airyJMax hC₁ hae
    have hδ0 : 0 ≤ δ := by
      dsimp only [δ]
      exact mul_nonneg (mul_nonneg hC_c.le (Real.rpow_nonneg ha0.le _))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    have hsig_raw := l8_slice_signed_le ha2 (hfs.test n)
      (6 * nuTildeK a) (3 * nuTildeK a) J_max J₁ hJ_le hRu1 hu1R hRhi
      (by positivity : 0 ≤ 1 + C_L5 * (a ^ 42)⁻¹)
      (by positivity : 0 ≤ C_L5 * (a ^ 42)⁻¹)
      (by positivity : 0 ≤ C_L6 * (a ^ 20)⁻¹)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2) hδ0
      hwin_R.2.1 hwin_R.1 hwin_hi.1 hEhi
      (airyChi_nonneg C₁ a) (fun j _ => airyChi_le_one C₁ a j)
      (fun j hj => airyChi_eq_one_of_le hJ_pos hj)
      hcardy_R hcardy_lobe habs_L5 hsig_L5 hneg_L5 hout
    obtain ⟨hN1, hμ1, hNμ⟩ := hsh
    have hlobe_P4 := (hP4 halobe (dvd_mul_right 6 (nuTildeK a)) hN1 hμ1 hNμ (hfs.test n)).2.2.2 hR1 hRhi
    rw [hfs.mass_eq n, mul_one] at hlobe_P4
    have hlobe_bd : 2 * ∑ j ∈ Finset.range (J_max + 1), airyW j *
        ∫ u in R..u_hi, ‖airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0 (u : ℂ)‖ ≤
        C_signed * Real.exp (-c6 * R ^ (3 / 2 : ℝ)) := by
      have h1 := (sum_airyW_lobe_le a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) J_max hRhi).trans hlobe_P4
      calc 2 * ∑ j ∈ Finset.range (J_max + 1), airyW j *
            ∫ u in R..u_hi, ‖airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0 (u : ℂ)‖
          ≤ 2 * (C_lobe * Real.exp (-c6 * R ^ (3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (2 * C_lobe) * Real.exp (-c6 * R ^ (3 / 2 : ℝ)) := by ring
        _ ≤ C_signed * Real.exp (-c6 * R ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    have hδ_eq : δ * ((1 + C_L5 * (a ^ 42)⁻¹) / (2 * (1 / 2 : ℝ))) =
        (C_c * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ))) * (1 + C_L5 * (a ^ 42)⁻¹) := by
      dsimp only [δ]; ring
    have hEq : ∫ x in (-R)..R, (rowSum (s.J n) (s.ω n) (s.H n) (x : ℂ)).re =
        ∫ u in (-R)..R, (rowSum (J₁ + 1) (fun j => airyW j * airyChi C₁ a j)
          (fun j => airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0) (u : ℂ)).re := by
      unfold L8Seq.J L8Seq.ω L8Seq.H airyOmega
      rw [hsC1, hfs.N_eq n, hfs.μ_eq n]
    rw [hEq]
    linarith [hsig_raw, hlobe_bd, hδ_eq, herr]
  · -- Case 2: `1 ≤ R < M`, bound by `L¹` norm `≤ 2 ≤ C_signed * exp(-c6 * R^{3/2})`
    have hRlt : R < M := not_le.1 hRu
    have hRle_cap : R ≤ R_cap := hRlt.le.trans (le_max_right _ _)
    have hpow_le : R ^ (3 / 2 : ℝ) ≤ R_cap ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hR_pos.le hRle_cap (by norm_num)
    have htwo_le : 2 ≤ C_signed * Real.exp (-c6 * R ^ (3 / 2 : ℝ)) := by
      have hexp : Real.exp (-(c6 * R_cap ^ (3 / 2 : ℝ))) ≤ Real.exp (-c6 * R ^ (3 / 2 : ℝ)) := by
        apply Real.exp_le_exp.2; nlinarith
      calc (2 : ℝ) = (2 * Real.exp (c6 * R_cap ^ (3 / 2 : ℝ))) * Real.exp (-(c6 * R_cap ^ (3 / 2 : ℝ))) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ C_signed * Real.exp (-(c6 * R_cap ^ (3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
        _ ≤ C_signed * Real.exp (-c6 * R ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp (lt_of_lt_of_le (by positivity) (le_max_left _ _)).le
    have herr_le1 : ∀ᶠ a : ℝ in atTop, C_L5 * (a ^ 42)⁻¹ ≤ 1 :=
      (tendsto_const_mul_inv_pow_atTop C_L5 (by norm_num : 0 < 42)).eventually (ge_mem_nhds one_pos)
    filter_upwards [hfs.tendsto_a.eventually_ge_atTop (max a_L5 a_c),
        hfs.tendsto_a.eventually hlogR, hfs.tendsto_a.eventually hT_bd,
        hfs.tendsto_a.eventually hER_bd, hfs.tendsto_a.eventually herr_le1, hu₁] with
        n hage hRhi hTn hERn hCL5_1 hn
    have haL5 : a_L5 ≤ s.a n := (le_max_left _ _).trans hage
    have hac : a_c ≤ s.a n := (le_max_right _ _).trans hage
    have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
    have ha0 : 0 < s.a n := by linarith
    set a := s.a n
    set T := kappaStar * a - airyScale a * u₁ n
    set J₁ := 2 * airyJMax C₁ a
    have hs_pos : 0 < airyScale a := airyScale_pos ha0
    have hT_le : T ≤ (kappaStar + 1 / 100) * a := by
      dsimp only [T]
      have h1 : airyScale a * (-u₁ n) ≤ airyScale a * M :=
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hn).1]) hs_pos.le
      linarith
    have hEc : kappaStar * a - airyScale a * (-R) ≤ 10 * a := by
      have hκ : kappaStar < 1 := kappaStar_lt_one
      nlinarith
    have habs_L5 := (hL5 a haL5 T hT_le (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)).1
    have hwin_R := hCardy hac (j := J₁) (u := R) le_rfl (by rw [abs_of_pos hR_pos]; exact hRhi)
    have hcardy_lo : ∀ j ≤ J₁, ∀ u ∈ Icc (-R) R, 1 / 2 ≤ cardySliceRatio a j u := by
      intro j hj u hu
      exact (hCardy hac hj ((abs_le.2 hu).trans hRhi)).2.2.2.1
    have hl1 := (l8_slice_l1_le ha2 (hfs.test n) (6 * nuTildeK a) (3 * nuTildeK a) J₁
      (by linarith : -R ≤ R) (by positivity : 0 ≤ 1 + C_L5 * (a ^ 42)⁻¹)
      (by norm_num : (0 : ℝ) < 1 / 2) hwin_R.2.1 hwin_R.1 hEc
      (airyChi_nonneg C₁ a) (fun j _ => airyChi_le_one C₁ a j)
      hcardy_lo habs_L5).2
    have hcont : ContinuousOn (fun u : ℝ => rowSum (J₁ + 1) (fun j => airyW j * airyChi C₁ a j)
        (fun j => airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0) (u : ℂ)) (Icc (-R) R) :=
      continuousOn_rowSum_real ha0 (hfs.test n) (6 * nuTildeK a) (3 * nuTildeK a) J₁ _
        hwin_R.2.1 hwin_R.1.le
    have hre_le : ∫ u in (-R)..R, (rowSum (J₁ + 1) (fun j => airyW j * airyChi C₁ a j)
          (fun j => airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0) (u : ℂ)).re ≤
        ∫ u in (-R)..R, ‖rowSum (J₁ + 1) (fun j => airyW j * airyChi C₁ a j)
          (fun j => airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0) (u : ℂ)‖ :=
      intervalIntegral.integral_mono_on (by linarith)
        ((Complex.continuous_re.comp_continuousOn hcont).intervalIntegrable_of_Icc (by linarith))
        (hcont.norm.intervalIntegrable_of_Icc (by linarith))
        fun u _ => Complex.re_le_norm _
    have hEq : ∫ x in (-R)..R, (rowSum (s.J n) (s.ω n) (s.H n) (x : ℂ)).re =
        ∫ u in (-R)..R, (rowSum (J₁ + 1) (fun j => airyW j * airyChi C₁ a j)
          (fun j => airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0) (u : ℂ)).re := by
      unfold L8Seq.J L8Seq.ω L8Seq.H airyOmega
      rw [hsC1, hfs.N_eq n, hfs.μ_eq n]
    rw [hEq]
    have hdiv : (1 + C_L5 * (a ^ 42)⁻¹) / (2 * (1 / 2 : ℝ)) = 1 + C_L5 * (a ^ 42)⁻¹ := by ring
    rw [hdiv] at hl1
    linarith [hre_le, hl1, hCL5_1, htwo_le, hε]

/-- **Signed mass upper bound (`L8SignRows.signed`, `eq:L28`(1)–(3) + `spinnotes:L6` + `spinnotes:L7`(4)):**
for `R ≥ |u₁|`, uses `l8_slice_signed_le` with `spinZ_L5_eqL28`, `SpinZL6Localisation`,
`cardySliceRatio_window_bounds`, and `spinZ_L7_part4`; for `1 ≤ R < |u₁|`, bounds
`∫_{-R}^R (rowSum).re ≤ ∫_{-R}^R ‖rowSum‖ ≤ 2` via `l8_slice_l1_le` and absorbs `2` into
`C exp(-c R^{3/2})`. -/
theorem l8_sign_signed (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    {u₁ K₁ C₁ C_L6 a_L6 : ℝ} (hu₁ : u₁ < 0)
    (hK₁ : 0 < K₁) (hC₁ : 0 < C₁) (hC_L6 : 0 < C_L6)
    (hloc : ∀ {a : ℝ}, a_L6 ≤ a →
      ∀ {T : ℝ}, |T - kappaStar * a| ≤ (airyScaleFactor * (-u₁)) * a ^ (1 / 3 : ℝ) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      (∀ p : ℝ × ℝ, p ∈ narOmega → T ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) →
      -(a ^ 42)⁻¹ ≤ spinPhiVac a Φ →
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) = 1 →
        ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T ∧
            ¬ (|p.1 - p.2| ≤ (airyJMax C₁ a : ℝ) ∧
                kappaStar * a - K₁ * a ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) ≤ p.1 + p.2)},
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a) ≤ ENNReal.ofReal (C_L6 * (a ^ 20)⁻¹))
    {s : L8Seq} (hsC1 : s.C1 = C₁) (hfs : L8Feasible u₁ s) :
    ∃ C c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R → ∀ ε > 0, ∀ᶠ n in atTop,
      ∫ x in (-R)..R, (rowSum (s.J n) (s.ω n) (s.H n) (x : ℂ)).re ≤
        C * Real.exp (-c * R ^ (3 / 2 : ℝ)) + ε :=
  l8_sign_signed_moving E E' (M := -u₁)
    (Eventually.of_forall fun _ => by rw [abs_of_neg hu₁]) hK₁ hC₁ hC_L6 hloc hsC1 hfs.toMoving

/-! ### Section 5: Discharging `L8SignFacts` and `SpinZSlackL8` -/

/-- **Headline (`spinnotes:L8`, discharges `L8SignFacts`):**
given the auxiliary enclosures (`SpinZAuxEnclosure`, `SpinZEnclosures`) and the Lemma L.6 box
localisation (`SpinZL6Localisation`), all three sign facts (`neg`, `signed`, `nontriv`) of
`L8SignRows` hold for every `u₁ ∈ (a₁, a₁/2]` and every contradiction sequence `L8Feasible u₁ s`. -/
theorem l8SignFacts_of_localisation (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    (hL6 : SpinZL6Localisation) : L8SignFacts := by
  intro u₁ _ hu₁_le
  have hu₁_neg : u₁ < 0 := lt_of_le_of_lt hu₁_le (by linarith [airyZero_neg 1])
  have hU₀ : 0 < airyScaleFactor * (-u₁) := mul_pos airyScaleFactor_pos (by linarith)
  obtain ⟨K₁, C₁, C_L6, a_L6, hK₁, hC₁, hC_L6, _, hloc⟩ := hL6 hU₀
  refine ⟨C₁, hC₁, fun s hsC1 hfs => ?_⟩
  exact ⟨l8_sign_neg E hu₁_neg (hsC1.symm ▸ hC₁) hfs,
    l8_sign_signed E E' hu₁_neg hK₁ hC₁ hC_L6 hloc hsC1 hfs,
    l8_sign_nontriv E E' hu₁_neg hK₁ hC₁ hC_L6 hloc hsC1 hfs⟩

/-- **Corollary (`spinnotes:L8`):** Theorem L.8 (`SpinZSlackL8`) follows directly from
`SpinZAuxEnclosure`, `SpinZEnclosures`, and `SpinZL6Localisation`. -/
theorem spinZSlackL8_of_localisation (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    (hL6 : SpinZL6Localisation) : SpinZSlackL8 :=
  spinZSlackL8_of_signFacts E' (l8SignFacts_of_localisation E E' hL6)

/-! ### Dependency checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l8_sign_neg_moving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l8_sign_neg_moving

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l8_sign_nontriv_moving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l8_sign_nontriv_moving

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l8_sign_signed_moving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l8_sign_signed_moving

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l8_sign_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l8_sign_neg

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l8_sign_nontriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l8_sign_nontriv

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l8_sign_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l8_sign_signed

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l8SignFacts_of_localisation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l8SignFacts_of_localisation

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZSlackL8_of_localisation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZSlackL8_of_localisation

end FormalResearch.ModularBootstrap.Spin.SpinZ
