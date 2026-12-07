module

public import FormalResearch.ModularBootstrap.Duality.Primal.DominatedAttainment
public import FormalResearch.ModularBootstrap.Duality.Primal.PrimalFull

/-!
# Complete Theorem E′ (`ds:primal`, (a)–(d)) for general dominated sources `(H_{w, λ})`

Closes Gap 4 (together with Gaps 1, 2, 3 and the active-set clause of (b)) for an **arbitrary**
finite real signed Borel measure `λ` on `[0, S_λ]` in the standing class `(H_{w, λ})`
(`DominatedSource`, `dual_spectrum.tex` lines 18–27, 170–191):

* `exists_primal_limit_dom`: Montel compactness + `dsl:compact-mass` + `L¹(t^{w-1} dt)` tail
  control for any `D : DominatedSource`;
* `T_V_pos_dom`: `0 < D.T_V` unconditionally;
* `primal_sequence_strip_convergence_dom`: sequence clause of `ds:primal`(a), with real-analytic
  limit on `(-D.a, ∞)`, locally holomorphic convergence on `openStrip`, uniform convergence on
  `|Im b| ≤ 1/2`, and convergence in `M`;
* `theorem_primal_dom`: the complete statement of Theorem E′ (`ds:primal`, clauses (a)–(d)),
  including real-analyticity on `(-D.a, ∞)`, the sequence clause, the finite active-set reduction
  `F_act`, `T_F ∉ F`, locally finite atomicity with `0 < ν({T_F})`, and inactivity of compact
  `E ⊂ (0, ∞)` where `g_* > 0`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Duality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.WeightAxioms

namespace DominatedSource

variable (D : DominatedSource)

lemma testClass_congr_nonneg {g₁ g₂ : ℝ → ℝ} (h : ∀ t : ℝ, 0 ≤ t → g₁ t = g₂ t)
    (hg : D.TestClass g₁) : D.TestClass g₂ where
  cont := hg.cont.congr fun t ht => (h t ht).symm
  int_lift := by rw [← radialLift_congr_nonneg h]; exact hg.int_lift
  fourier_odd := by rw [← radialLift_congr_nonneg h]; exact hg.fourier_odd
  int_cardy := hg.int_cardy.congr_fun (fun t ht => by dsimp only; rw [h t (le_of_lt ht)])
    measurableSet_Ioi

lemma cardyNorm_congr_nonneg {g₁ g₂ : ℝ → ℝ} (h : ∀ t : ℝ, 0 ≤ t → g₁ t = g₂ t) :
    D.cardyNorm g₁ = D.cardyNorm g₂ := by
  unfold cardyNorm
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [h t (le_of_lt ht)]

lemma gVac_congr_nonneg {g₁ g₂ : ℝ → ℝ} (h : ∀ t : ℝ, 0 ≤ t → g₁ t = g₂ t) :
    D.gVac g₁ = D.gVac g₂ := by
  unfold gVac
  refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
  rw [h t (le_of_lt ht)]

lemma cardyNorm_pos_of_vac_pos {g : ℝ → ℝ} (hg : D.TestClass g) (hvac : 0 < D.gVac g) :
    0 < D.cardyNorm g := by
  by_contra h0
  have hle : D.cardyNorm g ≤ 0 := not_lt.1 h0
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => |g t| * D.cardyV t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (abs_nonneg _) (D.cardyV_nonneg (mem_Ioi.1 ht).le)
  have hzero : ∫ t in Ioi (0 : ℝ), |g t| * D.cardyV t = 0 :=
    le_antisymm hle (integral_nonneg_of_ae hnn_ae)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn_ae hg.int_cardy).1 hzero
  have hae2 : (fun t => g t * D.cardyV t) =ᵐ[volume.restrict (Ioi 0)] 0 := by
    filter_upwards [hae] with t ht
    dsimp only [Pi.zero_apply] at ht ⊢
    rcases mul_eq_zero.1 ht with hgt | hVt
    · rw [abs_eq_zero.1 hgt, zero_mul]
    · rw [hVt, mul_zero]
  have hv0 : D.gVac g = 0 := by unfold gVac; rw [integral_congr_ae hae2]; simp
  linarith only [hvac, hv0]

/-! ### Montel compactness and primal limit for `DominatedSource` -/

theorem exists_montel_limit_dom {g : ℕ → ℝ → ℝ} (hg : ∀ j, D.TestClass (g j))
    (hM : ∀ j, D.cardyNorm (g j) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G openStrip ∧
      TendstoLocallyUniformlyOn (fun k => hankelContinuationW D.w D.cTilde (g (φ k))) G atTop
        openStrip := by
  obtain ⟨K, _, hK⟩ := D.dsl_strip_fixed_a_dom
  refine FormalResearch.Montel.montel isOpen_openStrip (fun j => (hK (hg j)).2.2.1) ?_
  intro Kc hKc _
  refine ⟨2 * π * K, fun j z hz => ?_⟩
  have hbd := (hK (hg j)).2.2.2 (le_of_lt (hKc hz))
  rwa [hM j, mul_one] at hbd

theorem exists_primal_limit_dom {g : ℕ → ℝ → ℝ} (hg : ∀ j, D.TestClass (g j))
    (hM : ∀ j, D.cardyNorm (g j) = 1)
    (hv : ∀ j, ∫ t in Ioi (0 : ℝ), g j t * D.cardyV t ≤ 0) {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) (hneg : ∀ j, ∀ t ≥ R₀, 0 ≤ g j t) :
    ∃ (φ : ℕ → ℕ) (gs : ℝ → ℝ), StrictMono φ ∧ D.TestClass gs ∧
      (∀ t ≥ R₀, 0 ≤ gs t) ∧
      (∀ R : ℝ, TendstoUniformlyOn (fun k => g (φ k)) gs atTop (Icc 0 R)) ∧
      D.cardyNorm gs ≤ 1 ∧ 0 ≤ D.gVac gs ∧
      (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧ (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
      (D.gVac gs ≤ 0 → D.cardyNorm gs = 1 ∧
        Tendsto (fun k => D.cardyNorm (fun t => g (φ k) t - gs t)) atTop (𝓝 0)) := by
  set Vt : ℝ → ℝ := fun t => D.cardyV (max t 0) with hVt
  have hVt_cont : Continuous Vt := D.continuous_cardyV.comp (continuous_id.max continuous_const)
  have hVt0 : ∀ t, 0 ≤ Vt t := fun t => D.cardyV_nonneg (le_max_right _ _)
  have hVt_eq : ∀ t, 0 ≤ t → Vt t = D.cardyV t := fun t ht => by simp [hVt, max_eq_left ht]
  have hcongr : ∀ F : ℝ → ℝ, ∫ t in Ioi (0 : ℝ), F t * Vt t = ∫ t in Ioi (0 : ℝ), F t * D.cardyV t :=
    fun F => setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hVt_eq t (le_of_lt ht)]
  have hcongrI : ∀ F : ℝ → ℝ, IntegrableOn (fun t => F t * Vt t) (Ioi 0) ↔
      IntegrableOn (fun t => F t * D.cardyV t) (Ioi 0) := fun F =>
    integrableOn_congr_fun (fun t ht => by rw [hVt_eq t (le_of_lt ht)]) measurableSet_Ioi
  have hVt_tail : ∀ ε > 0, ∃ R : ℝ, ∀ t ≥ R, t ^ (D.w - 1) ≤ ε * Vt t := fun ε hε => by
    obtain ⟨R, hR⟩ := D.tail_of_dom ε hε
    refine ⟨max R 0, fun t ht => ?_⟩
    rw [hVt_eq t ((le_max_right _ _).trans ht)]
    exact hR t ((le_max_left _ _).trans ht)
  obtain ⟨φ, hφ, G, hGd, hTLU⟩ := D.exists_montel_limit_dom hg hM
  have hTLU_Q₀ : TendstoLocallyUniformlyOn (fun k => hankelContinuationW D.Q₀.w D.cTilde (g (φ k)))
      G atTop openStrip := by rw [D.hQ₀_w]; exact hTLU
  obtain ⟨hunifR, hreal⟩ := limit_converges (prob := D.Q₀) D.cTilde_pos
    (fun j => by rw [D.cTilde_div_12]; exact (D.testClass_toQ₀ (hg j)).1) hTLU_Q₀
  set gs : ℝ → ℝ := limitFn D.cTilde G with hgs
  have hgs_cont : Continuous gs := continuous_limitFn hGd D.cTilde
  have hgint : ∀ k, IntegrableOn (fun t => |g (φ k) t| * Vt t) (Ioi 0) := fun k =>
    (hcongrI _).2 (hg (φ k)).int_cardy
  have hgM : ∀ k, ∫ t in Ioi (0 : ℝ), |g (φ k) t| * Vt t = 1 := fun k => by
    rw [hcongr]; exact hM (φ k)
  have hgv : ∀ k, ∫ t in Ioi (0 : ℝ), g (φ k) t * Vt t ≤ 0 := fun k => by
    rw [hcongr]; exact hv (φ k)
  obtain ⟨hsint, hsM, hsv, ⟨t₀, ht₀, hgt₀⟩, hrest⟩ := limit_mass (V := Vt) hVt_cont hVt0
    (g := fun k => g (φ k)) (gs := gs) (R₀ := R₀) (fun k => (hg (φ k)).cont)
    hgs_cont.continuousOn hgint hgM hgv (fun k t ht => hneg (φ k) t ht) hunifR
  obtain ⟨hI, hlim⟩ := l1_tail_limit hVt_cont hVt0 D.hw hVt_tail (g := fun k => g (φ k))
    (gs := gs) (fun k => (hg (φ k)).cont) hgs_cont.continuousOn hgint (fun k => (hgM k).le)
    hsint hsM hunifR
  have hpt : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => g (φ k) t) atTop (𝓝 (gs t)) := fun t ht =>
    (hunifR t).tendsto_at ⟨ht, le_rfl⟩
  have hGi : Integrable (radialLift D.w gs) := (integrable_radialLift_iff D.hw gs).2 hI
  have htc : D.TestClass gs :=
    { cont := hgs_cont.continuousOn
      int_lift := hGi
      fourier_odd := radialLift_fourier_odd_of_limit D.hw (fun k => (hg (φ k)).int_lift)
        (fun k => (hg (φ k)).fourier_odd) hGi hlim hpt
      int_cardy := (hcongrI _).1 hsint }
  refine ⟨φ, gs, hφ, htc,
    fun t ht => ge_of_tendsto (hpt t (hR₀.trans ht)) (Eventually.of_forall fun k => hneg (φ k) t ht),
    hunifR, ?_, ?_, ⟨t₀, ht₀, hgt₀⟩, ?_, ?_⟩
  · unfold cardyNorm; rw [← hcongr]; exact hsM
  · unfold gVac; rw [← hcongr]; nlinarith only [hsv, Real.pi_pos]
  · exact limitFn_zeros_finite D.cTilde_pos hGd hreal ⟨t₀, ht₀, hgt₀⟩
  · intro hle
    have h0 : 0 ≤ ∫ t in Ioi (0 : ℝ), gs t * Vt t := by
      rw [hcongr]; unfold gVac at hle; nlinarith only [hle, Real.pi_pos]
    obtain ⟨h1, h2⟩ := hrest h0
    refine ⟨by unfold cardyNorm; rw [← hcongr]; exact h1, ?_⟩
    refine h2.congr fun k => ?_
    exact hcongr (fun t => |g (φ k) t - gs t|)

/-! ### Positivity of `T_V` -/

/-- **Positivity of the primal threshold** (`0 < D.T_V`) for any `D : DominatedSource`. -/
theorem T_V_pos_dom : 0 < D.T_V := by
  obtain ⟨T₁, hT₁, g₁, hg₁⟩ := D.exists_feasible_unconstrained
  have hne : {T : ℝ | 0 < T ∧ ∃ g, D.IsFeasible T g}.Nonempty := ⟨T₁, hT₁, g₁, hg₁⟩
  have hTV_nn : 0 ≤ D.T_V := le_csInf hne fun _ h => h.1.le
  by_contra hle0
  have hTV0 : D.T_V = 0 := le_antisymm (not_lt.1 hle0) hTV_nn
  have hmem : ∀ n : ℕ, ∃ τ : ℝ, 0 < τ ∧ τ < 1 / ((n : ℝ) + 1) ∧ ∃ g, D.IsFeasible τ g := fun n => by
    have hlt : D.T_V < 1 / ((n : ℝ) + 1) := by rw [hTV0]; positivity
    obtain ⟨τ, hτmem, hτlt⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨τ, hτmem.1, hτlt, hτmem.2⟩
  choose τ hτpos hτlt g0 hg0 using hmem
  let g : ℕ → ℝ → ℝ := fun n t => (D.cardyNorm (g0 n))⁻¹ * g0 n t
  have htc : ∀ n, D.TestClass (g n) := fun n => D.testClass_smul _ (hg0 n).1
  have hM1 : ∀ n, D.cardyNorm (g n) = 1 := fun n => by
    have hMp := D.cardyNorm_pos_of_vac_pos (hg0 n).1 (hg0 n).2.1
    rw [D.cardyNorm_smul_of_nonneg (inv_nonneg.2 hMp.le), inv_mul_cancel₀ hMp.ne']
  have hv : ∀ n, ∫ t in Ioi (0 : ℝ), g n t * D.cardyV t ≤ 0 := fun n => by
    have hMp := D.cardyNorm_pos_of_vac_pos (hg0 n).1 (hg0 n).2.1
    have hvac_p : 0 < D.gVac (g n) := by
      dsimp [g]; rw [D.gVac_smul]; exact mul_pos (inv_pos.2 hMp) (hg0 n).2.1
    unfold gVac at hvac_p; nlinarith only [hvac_p, Real.pi_pos]
  have hneg1 : ∀ n, ∀ t ≥ (1 : ℝ), 0 ≤ g n t := fun n t ht => by
    have hMp := D.cardyNorm_pos_of_vac_pos (hg0 n).1 (hg0 n).2.1
    have hle1 : τ n ≤ t := by
      have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity)
      linarith only [hτlt n, this, ht]
    exact mul_nonneg (inv_nonneg.2 hMp.le) ((hg0 n).2.2 t hle1)
  obtain ⟨φ, gs, hφ, hgstc, -, hunif, -, hgs_vac, ⟨t₀, ht₀, hgt₀⟩, -, -⟩ :=
    D.exists_primal_limit_dom htc hM1 hv zero_le_one hneg1
  have hgs_nn : ∀ t : ℝ, 0 < t → 0 ≤ gs t := fun t ht => by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht
    have hpt : Tendsto (fun k => g (φ k) t) atTop (𝓝 (gs t)) :=
      (hunif t).tendsto_at ⟨ht.le, le_rfl⟩
    refine ge_of_tendsto hpt (eventually_atTop.2 ⟨N, fun k hk => ?_⟩)
    have hkN : (N : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
      have : N ≤ φ k := hk.trans (hφ.id_le k)
      exact_mod_cast Nat.add_le_add_right this 1
    have hτ_le : τ (φ k) ≤ t := by
      have h1 : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hkN
      linarith only [hτlt (φ k), h1, hN]
    have hMp := D.cardyNorm_pos_of_vac_pos (hg0 (φ k)).1 (hg0 (φ k)).2.1
    exact mul_nonneg (inv_nonneg.2 hMp.le) ((hg0 (φ k)).2.2 t hτ_le)
  have hpos_pt : ∃ t₁ : ℝ, 0 < t₁ ∧ gs t₁ ≠ 0 := by
    rcases ht₀.eq_or_lt with rfl | hpos
    · have hcont0 : ContinuousWithinAt gs (Ici 0) 0 := hgstc.cont 0 (le_rfl : (0 : ℝ) ∈ Ici 0)
      obtain ⟨δ, hδ, hmem⟩ := Metric.continuousWithinAt_iff.1 hcont0 (|gs 0| / 2)
        (half_pos (abs_pos.2 hgt₀))
      refine ⟨δ / 2, half_pos hδ, fun hz => ?_⟩
      have h1 := hmem (x := δ / 2) (mem_Ici.mpr (half_pos hδ).le) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith only [hδ])
      simp only [hz, Real.dist_eq, zero_sub, abs_neg] at h1
      have hpos_abs : 0 < |gs 0| := abs_pos.2 hgt₀
      linarith only [h1, hpos_abs]
    · exact ⟨t₀, hpos, hgt₀⟩
  obtain ⟨t₁, ht₁, hgs1⟩ := hpos_pt
  have hint_pos : 0 < ∫ t in Ioi (0 : ℝ), gs t * D.cardyV t := by
    have hcont_f : ContinuousOn (fun t => gs t * D.cardyV t) (Ioi 0) :=
      (hgstc.cont.mono Ioi_subset_Ici_self).mul D.continuous_cardyV.continuousOn
    have hnonneg_f : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ gs t * D.cardyV t := fun t ht =>
      mul_nonneg (hgs_nn t ht) (D.cardyV_nonneg (le_of_lt ht))
    have hgs1_pos : 0 < gs t₁ := lt_of_le_of_ne (hgs_nn t₁ ht₁) hgs1.symm
    have hgV_hint : IntegrableOn (fun t => gs t * D.cardyV t) (Ioi 0) := by
      refine hgstc.int_cardy.mono' (hcont_f.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.cardyV_nonneg ht.le)]
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnonneg_f)) hgV_hint]
    have hcont_at : ContinuousAt (fun t => gs t * D.cardyV t) t₁ :=
      (hgstc.cont.continuousAt (Ici_mem_nhds ht₁)).mul D.continuous_cardyV.continuousAt
    have hev : ∀ᶠ t in 𝓝 t₁, 0 < gs t * D.cardyV t :=
      hcont_at.eventually (Ioi_mem_nhds (mul_pos hgs1_pos (D.cardyV_pos ht₁)))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and (Ioi_mem_nhds ht₁))
    have hIoo_sub : Ioo (t₁ - ε) (t₁ + ε) ⊆ Function.support (fun t => gs t * D.cardyV t) ∩ Ioi 0 :=
      fun t ht => by
        have hd : dist t t₁ < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [ht.1, ht.2]
        exact ⟨(hball hd).1.ne', (hball hd).2⟩
    have hpos_v : 0 < volume (Ioo (t₁ - ε) (t₁ + ε)) := by rw [Real.volume_Ioo]; simp; linarith only [hε]
    exact lt_of_lt_of_le hpos_v (measure_mono hIoo_sub)
  have hv_neg : D.gVac gs < 0 := by unfold gVac; nlinarith only [hint_pos, Real.pi_pos]
  linarith only [hgs_vac, hv_neg]

/-! ### Sequence clause and full Theorem E′ (`ds:primal`, (a)–(d)) for `(H_{w, λ})` -/

lemma crossing_ae_zero_dom {gs : ℝ → ℝ} (htc : D.TestClass gs) (hvac : D.gVac gs = 0)
    {T : ℝ} (hT : ∀ t ≥ T, 0 ≤ gs t) (meas : D.CrossingMeasure)
    {Y : Set ℝ} (hν : meas.ν Yᶜ = 0) (hY : ∀ t ∈ Y, 0 ≤ gs t) :
    ∀ᵐ t ∂meas.ν, t ∈ Y ∧ gs t = 0 := by
  obtain ⟨hint, hle⟩ := D.lemma_fwX_one_sided_dom meas htc (T := T) hT
  rw [IntegrableOn, D.restrict_Ici_eq_self meas] at hint
  rw [D.restrict_Ici_eq_self meas] at hle
  have hmem : ∀ᵐ t ∂meas.ν, t ∈ Y := by
    have : ∀ᵐ y ∂meas.ν, y ∉ Yᶜ := measure_eq_zero_iff_ae_notMem.1 hν
    exact this.mono fun y hy => Set.notMem_compl_iff.1 hy
  have hae : 0 ≤ᵐ[meas.ν] gs := hmem.mono fun t ht => hY t ht
  have h0 : ∫ t, gs t ∂meas.ν = 0 := le_antisymm (by linarith only [hle, hvac]) (integral_nonneg_of_ae hae)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hae hint).1 h0
  filter_upwards [hmem, hz] with t h1 h2 using ⟨h1, h2⟩

/-- **Sequence convergence clause of Theorem E′ (`ds:primal`(a))** for any general dominated source
`D : DominatedSource` (`(H_{w, λ})`): every strictly feasible minimizing sequence normalized by
`M[g_j] = 1` has a subsequence converging locally holomorphically on `openStrip` (in fact uniformly
on `|Im b| ≤ 1/2`) and in `M` to a real-analytic weak extremal `g_*` on `(-D.a, ∞)`. -/
theorem primal_sequence_strip_convergence_dom {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
    {τ : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hfeas : ∀ k, D.IsFeasibleOn (F ∪ Ici (τ k)) (g k))
    (hτ : Tendsto τ atTop (𝓝 (D.constrainedThreshold F)))
    (hM : ∀ k, D.cardyNorm (g k) = 1) :
    let TF := D.constrainedThreshold F
    ∃ (φ : ℕ → ℕ) (gs : ℝ → ℝ), StrictMono φ ∧ D.TestClass gs ∧
      D.cardyNorm gs = 1 ∧ D.gVac gs = 0 ∧ (∀ t ∈ F ∪ Ici TF, 0 ≤ gs t) ∧
      (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
      AnalyticOnNhd ℝ gs (Ioi (-D.a)) ∧
      (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
      DifferentiableOn ℂ (hankelContinuationW D.w D.cTilde gs) openStrip ∧
      TendstoLocallyUniformlyOn (fun k => hankelContinuationW D.w D.cTilde (g (φ k)))
        (hankelContinuationW D.w D.cTilde gs) atTop openStrip ∧
      TendstoUniformlyOn (fun k => hankelContinuationW D.w D.cTilde (g (φ k)))
        (hankelContinuationW D.w D.cTilde gs) atTop {b : ℂ | |b.im| ≤ 1 / 2} ∧
      Tendsto (fun k => D.cardyNorm (fun t => g (φ k) t - gs t)) atTop (𝓝 0) := by
  classical
  dsimp only
  set TF : ℝ := D.constrainedThreshold F with hTF
  have hTV := D.T_V_pos_dom
  have hne := D.exists_feasible_of_compact hFc hF
  have hTF0 : 0 < TF := lt_of_lt_of_le hTV (D.T_V_le_constrainedThreshold hne)
  have hsh : 12 * D.Q₀.totalShift ≤ D.cTilde := by unfold cTilde; linarith only [D.hQ₀_le]
  have hv : ∀ k, ∫ t in Ioi (0 : ℝ), g k t * D.cardyV t ≤ 0 := fun k => by
    have h1 := (hfeas k).2.1
    unfold gVac at h1; nlinarith only [h1, Real.pi_pos]
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hτ.eventually (eventually_le_nhds (by linarith only : TF < TF + 1)))
  let τ' : ℕ → ℝ := fun k => τ (k + N)
  let g' : ℕ → ℝ → ℝ := fun k => g (k + N)
  have hτ' : Tendsto τ' atTop (𝓝 TF) := hτ.comp (tendsto_add_atTop_nat N)
  have hneg : ∀ k, ∀ t ≥ TF + 1, 0 ≤ g' k t := fun k t ht =>
    (hfeas (k + N)).2.2 t (Or.inr ((hN (k + N) (Nat.le_add_left N k)).trans ht))
  obtain ⟨φ, gs0, hφ, htc0, -, hunif, -, hvac_nn, hne0, hzero0, hrest⟩ :=
    D.exists_primal_limit_dom (fun k => (hfeas (k + N)).1) (fun k => hM (k + N))
      (fun k => hv (k + N)) (by positivity) hneg
  have hpt : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => g' (φ k) t) atTop (𝓝 (gs0 t)) := fun t ht =>
    (hunif t).tendsto_at ⟨ht, le_rfl⟩
  have hnn0 : ∀ t ∈ F ∪ Ici TF, 0 ≤ gs0 t := fun t ht => by
    rcases ht with htF | htT
    · exact ge_of_tendsto (hpt t (hF htF).le)
        (Eventually.of_forall fun k => (hfeas (φ k + N)).2.2 t (Or.inl htF))
    · by_cases hlt : TF < t
      · obtain ⟨K, hK⟩ := eventually_atTop.1 ((hτ'.comp hφ.tendsto_atTop).eventually
          (eventually_le_nhds hlt))
        refine ge_of_tendsto (hpt t (hTF0.le.trans htT)) (eventually_atTop.2 ⟨K, fun k hk => ?_⟩)
        exact (hfeas (φ k + N)).2.2 t (Or.inr (hK k hk))
      · have heq_t : t = TF := le_antisymm (not_lt.1 hlt) htT
        subst heq_t
        have hgs_Ici : ContinuousWithinAt gs0 (Ici 0) TF := htc0.cont TF hTF0.le
        have hseq_gt : ∀ n : ℕ, 0 ≤ gs0 (TF + 1 / ((n : ℝ) + 1)) := fun n => by
          have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hlt' : TF < TF + 1 / ((n : ℝ) + 1) := by linarith only [hpos_n]
          obtain ⟨K, hK⟩ := eventually_atTop.1 ((hτ'.comp hφ.tendsto_atTop).eventually
            (eventually_le_nhds hlt'))
          refine ge_of_tendsto (hpt _ (by linarith only [hTF0, hpos_n]))
            (eventually_atTop.2 ⟨K, fun k hk => ?_⟩)
          exact (hfeas (φ k + N)).2.2 _ (Or.inr (hK k hk))
        have htend_s : Tendsto (fun n : ℕ => TF + 1 / ((n : ℝ) + 1)) atTop (𝓝 TF) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have htend_w : Tendsto (fun n : ℕ => TF + 1 / ((n : ℝ) + 1)) atTop (𝓝[Ici 0] TF) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_s
            (Eventually.of_forall fun n => mem_Ici.mpr (by
              have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              linarith only [hTF0, hpos_n]))
        exact ge_of_tendsto (hgs_Ici.tendsto.comp htend_w) (Eventually.of_forall hseq_gt)
  obtain ⟨meas_TF, hν_TF⟩ := D.exists_crossingMeasure_at_threshold hFc hF hTV
  have hvac_le : D.gVac gs0 ≤ 0 := by
    obtain ⟨_, hle1⟩ := D.lemma_fwX_one_sided_dom meas_TF htc0 (T := TF) fun t ht => hnn0 t (Or.inr ht)
    rw [D.restrict_Ici_eq_self meas_TF] at hle1
    have hae : 0 ≤ᵐ[meas_TF.ν] gs0 :=
      (measure_eq_zero_iff_ae_notMem.1 hν_TF).mono fun t ht => hnn0 t (Set.notMem_compl_iff.1 ht)
    have h0 : 0 ≤ ∫ t, gs0 t ∂meas_TF.ν := integral_nonneg_of_ae hae
    linarith only [hle1, h0]
  have hvac_eq0 : D.gVac gs0 = 0 := le_antisymm hvac_le hvac_nn
  obtain ⟨hM0, hconvM0⟩ := hrest hvac_le
  -- Upgrade `gs0` to its real-analytic representative `gs` on `Ioi (-D.a)`
  have htc0_Q₀ : Crossing.TestClass D.Q₀ (D.cTilde / 12) gs0 := by
    rw [D.cTilde_div_12]; exact (D.testClass_toQ₀ htc0).1
  obtain ⟨-, gs, hgs_an, hgs_eq⟩ := dsl_strip_fixed_a_analytic D.Q₀ D.cTilde_pos hsh htc0_Q₀
  rw [D.cTilde_div_12] at hgs_an
  have hgs_eq' : ∀ t : ℝ, 0 ≤ t → gs0 t = gs t := fun t ht => (hgs_eq t ht).symm
  have htc : D.TestClass gs := D.testClass_congr_nonneg hgs_eq' htc0
  have hXpos : ∀ t ∈ F ∪ Ici TF, 0 ≤ t := fun t ht => by
    rcases ht with ht | ht
    · exact (hF ht).le
    · exact le_trans hTF0.le ht
  have hconvM : Tendsto (fun k => D.cardyNorm (fun t => g (φ k + N) t - gs t)) atTop (𝓝 0) := by
    refine hconvM0.congr fun k => ?_
    exact D.cardyNorm_congr_nonneg fun t ht => by rw [hgs_eq t ht]
  have htc_Q₀ : Crossing.TestClass D.Q₀ (D.cTilde / 12) gs := by
    rw [D.cTilde_div_12]; exact (D.testClass_toQ₀ htc).1
  have hconvM_Q₀ : Tendsto (fun k => D.Q₀.cardyNorm (D.cTilde / 12) (fun t => g (φ k + N) t - gs t))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k => ?_) (fun k => ?_) (by simpa using hconvM.div_const D.d)
    · unfold FixedWeightProblem.cardyNorm
      rw [D.cTilde_div_12]
      exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (abs_nonneg _) (D.Q₀.cardyV_nonneg D.hQ₀_le ht.le)
    · have hsub_dom := D.testClass_sub (hfeas (φ k + N)).1 htc
      have hle_fl := (D.testClass_toQ₀ hsub_dom).2
      rw [D.cTilde_div_12]
      exact (le_div_iff₀ D.hd).2 (by linarith only [hle_fl])
  obtain ⟨hunif_strip, hloc_strip⟩ :=
    tendstoUniformlyOn_hankelContinuationW_of_cardyNorm (prob := D.Q₀) D.cTilde_pos hsh
      (fun k => by rw [D.cTilde_div_12]; exact (D.testClass_toQ₀ (hfeas (φ k + N)).1).1)
      htc_Q₀ hconvM_Q₀
  rw [D.hQ₀_w] at hunif_strip hloc_strip
  have hdiff : DifferentiableOn ℂ (hankelContinuationW D.w D.cTilde gs) openStrip := by
    have := differentiableOn_hankelContinuationW_fixed D.Q₀ D.cTilde_pos hsh htc_Q₀
    rwa [D.hQ₀_w] at this
  refine ⟨fun k => φ k + N, gs, hφ.add_const N, htc,
    by rw [← D.cardyNorm_congr_nonneg hgs_eq']; exact hM0,
    by rw [← D.gVac_congr_nonneg hgs_eq']; exact hvac_eq0,
    fun t ht => by rw [hgs_eq t (hXpos t ht)]; exact hnn0 t ht,
    by obtain ⟨t, ht0, htn⟩ := hne0; exact ⟨t, ht0, by rw [hgs_eq t ht0]; exact htn⟩,
    hgs_an, fun R => by
      have heq : {t ∈ Icc (0 : ℝ) R | gs t = 0} = {t ∈ Icc (0 : ℝ) R | gs0 t = 0} := by
        ext t; constructor <;> rintro ⟨ht, hz⟩ <;> refine ⟨ht, ?_⟩
        · rw [← hgs_eq t ht.1]; exact hz
        · rw [hgs_eq t ht.1]; exact hz
      rw [heq]; exact hzero0 R,
    hdiff, hloc_strip, hunif_strip, hconvM⟩

/-- **Complete Theorem E′ (`ds:primal`, clauses (a)–(d)) for any general dominated source
`D : DominatedSource` (`(H_{w, λ})` of `dual_spectrum.tex`, arbitrary finite signed Borel measure
`λ` on `[0, S_λ]`)** and any compact `F ⊂ (0, ∞)` (possibly empty):

* `0 < T_V ≤ T_F < ∞`;
* **(a)** existence of a nonzero weak extremal `g_* ∈ Ā_w(V)` with `M[g_*] = 1`, `g_{*,vac} = 0`,
  `g_* ≥ 0` on `X_{T_F}`, real-analytic on `(-D.a, ∞)` (`AnalyticOnNhd ℝ g_* (Ioi (-D.a))`),
  locally finite zeros and holomorphic strip continuation; AND every normalized strictly feasible
  minimizing sequence has a subsequence converging locally holomorphically in the strip coordinate
  (in fact uniformly on `|Im b| ≤ 1/2`) and in `M` to such a real-analytic weak extremal;
* **(b)** every crossing measure `ν_*` on `X_{T_F}` is carried by `{t ∈ X_{T_F} | g_* t = 0}`;
  `F_act := F ∩ {g_* = 0} ∩ (0, T_F)` is finite, `T_{F_act} = T_F`, with the exact same attaining
  crossing measures;
* **(c)** `T_F ∉ F`, and every attaining crossing measure `ν_*` on `X_{T_F}` is locally finite
  atomic with `0 < ν_*({T_F})`;
* **(d)** for every compact `E ⊂ (0, ∞)` where `g_* > 0`, `T_{F ∪ E} = T_F` and every attaining
  crossing measure on `F ∪ E ∪ [T_F, ∞)` gives `E` zero mass. -/
theorem theorem_primal_dom {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) :
    let TF := D.constrainedThreshold F
    (0 < D.T_V ∧ D.T_V ≤ TF ∧ (D.constrainedGaps F).Nonempty) ∧
    (∃ gs : ℝ → ℝ,
      -- (a) existence + real-analyticity on `(-a, ∞)`
      (D.TestClass gs ∧ D.cardyNorm gs = 1 ∧ D.gVac gs = 0 ∧
        (∀ t ∈ F ∪ Ici TF, 0 ≤ gs t) ∧ (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
        AnalyticOnNhd ℝ gs (Ioi (-D.a)) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
        DifferentiableOn ℂ (hankelContinuationW D.w D.cTilde gs) openStrip) ∧
      -- (b) carrier + finite active-set reduction
      ((∀ meas : D.CrossingMeasure, meas.ν (F ∪ Ici TF)ᶜ = 0 →
          ∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici TF ∧ gs t = 0) ∧
        (activeSet F gs TF).Finite ∧
        D.constrainedThreshold (activeSet F gs TF) = TF ∧
        ∀ meas : D.CrossingMeasure,
          meas.ν (activeSet F gs TF ∪ Ici TF)ᶜ = 0 ↔ meas.ν (F ∪ Ici TF)ᶜ = 0) ∧
      -- (c) `T_F ∉ F`, locally finite atomicity, positive atom at `T_F`
      (TF ∉ F ∧
        ∀ meas : D.CrossingMeasure, meas.ν (F ∪ Ici TF)ᶜ = 0 →
          (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
          0 < meas.ν {TF}) ∧
      -- (d) inactivity of compact `E ⊂ (0, ∞)` where `g_* > 0`
      (∀ E : Set ℝ, IsCompact E → E ⊆ Ioi 0 → (∀ t ∈ E, 0 < gs t) →
        D.constrainedThreshold (F ∪ E) = TF ∧
        ∀ meas : D.CrossingMeasure, meas.ν ((F ∪ E) ∪ Ici TF)ᶜ = 0 → meas.ν E = 0)) ∧
    -- (a) sequence clause
    (∀ {τ : ℕ → ℝ} {g : ℕ → ℝ → ℝ},
      (∀ k, D.IsFeasibleOn (F ∪ Ici (τ k)) (g k)) →
      Tendsto τ atTop (𝓝 TF) →
      (∀ k, D.cardyNorm (g k) = 1) →
      ∃ (φ : ℕ → ℕ) (gs : ℝ → ℝ), StrictMono φ ∧ D.TestClass gs ∧
        D.cardyNorm gs = 1 ∧ D.gVac gs = 0 ∧ (∀ t ∈ F ∪ Ici TF, 0 ≤ gs t) ∧
        (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
        AnalyticOnNhd ℝ gs (Ioi (-D.a)) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
        DifferentiableOn ℂ (hankelContinuationW D.w D.cTilde gs) openStrip ∧
        TendstoLocallyUniformlyOn (fun k => hankelContinuationW D.w D.cTilde (g (φ k)))
          (hankelContinuationW D.w D.cTilde gs) atTop openStrip ∧
        TendstoUniformlyOn (fun k => hankelContinuationW D.w D.cTilde (g (φ k)))
          (hankelContinuationW D.w D.cTilde gs) atTop {b : ℂ | |b.im| ≤ 1 / 2} ∧
        Tendsto (fun k => D.cardyNorm (fun t => g (φ k) t - gs t)) atTop (𝓝 0)) := by
  classical
  dsimp only
  set TF : ℝ := D.constrainedThreshold F with hTF
  have hTV := D.T_V_pos_dom
  have hne := D.exists_feasible_of_compact hFc hF
  have hle := D.T_V_le_constrainedThreshold hne
  have hTF0 : 0 < TF := lt_of_lt_of_le hTV hle
  -- Construct one normalized strictly feasible minimizing sequence
  obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sInf hne ⟨0, fun t ht => ht.1.le⟩
  choose g0 hg0 using fun k => (hmem k).2
  let gseq : ℕ → ℝ → ℝ := fun k t => (D.cardyNorm (g0 k))⁻¹ * g0 k t
  have hfeas_seq : ∀ k, D.IsFeasibleOn (F ∪ Ici (u k)) (gseq k) := fun k => by
    obtain ⟨htc, hvac, hnn⟩ := hg0 k
    have hM := D.cardyNorm_pos_of_vac_pos htc hvac
    refine ⟨D.testClass_smul _ htc, ?_, fun t ht => mul_nonneg (inv_nonneg.2 hM.le) (hnn t ht)⟩
    dsimp [gseq]; rw [D.gVac_smul]; exact mul_pos (inv_pos.2 hM) hvac
  have hM_seq : ∀ k, D.cardyNorm (gseq k) = 1 := fun k => by
    have hM := D.cardyNorm_pos_of_vac_pos (hg0 k).1 (hg0 k).2.1
    dsimp [gseq]; rw [D.cardyNorm_smul_of_nonneg (inv_nonneg.2 hM.le), inv_mul_cancel₀ hM.ne']
  obtain ⟨-, gs, -, htc, hM1, hvac, hnn, hne0, han, hzero, hdiff, -, -, -⟩ :=
    D.primal_sequence_strip_convergence_dom hFc hF hfeas_seq hu hM_seq
  have hXpos : F ∪ Ici TF ⊆ Ici 0 := union_subset (fun t ht => (hF ht).le) (fun t ht => le_trans hTF0.le ht)
  have hsupp : ∀ meas : D.CrossingMeasure, meas.ν (F ∪ Ici TF)ᶜ = 0 →
      ∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici TF ∧ gs t = 0 := fun meas hν =>
    D.crossing_ae_zero_dom htc hvac (T := TF) (fun t ht => hnn t (Or.inr ht)) meas hν hnn
  -- Active set `F_act`
  set Fact : Set ℝ := activeSet F gs TF with hFact
  have hFact_sub : Fact ⊆ F := fun t ht => ht.1.1
  have hFact_fin : Fact.Finite := by
    obtain ⟨R, hR⟩ := hFc.bddAbove
    refine (hzero (max R 0)).subset fun t ht =>
      ⟨⟨(hF ht.1.1).le, (hR ht.1.1).trans (le_max_left _ _)⟩, ht.1.2⟩
  have hact_iff : ∀ meas : D.CrossingMeasure,
      meas.ν (Fact ∪ Ici TF)ᶜ = 0 ↔ meas.ν (F ∪ Ici TF)ᶜ = 0 := fun meas => by
    constructor
    · intro h; exact measure_mono_null (compl_subset_compl.mpr (union_subset_union_left _ hFact_sub)) h
    · intro h
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hsupp meas h] with t ⟨htX, htz⟩
      rw [mem_compl_iff, not_not]
      rcases lt_or_ge t TF with hlt | hge
      · have htF : t ∈ F := htX.resolve_right fun htIci => absurd (mem_Ici.1 htIci) (not_le.2 hlt)
        exact Or.inl ⟨⟨htF, htz⟩, hF htF, hlt⟩
      · exact Or.inr hge
  have hact_eq : D.constrainedThreshold Fact = TF := by
    have hgap_sub : D.constrainedGaps F ⊆ D.constrainedGaps Fact := fun τ ⟨hτ, g, hg1, hg2, hg3⟩ =>
      ⟨hτ, g, hg1, hg2, fun t ht => hg3 t (ht.elim (fun h => Or.inl (hFact_sub h)) Or.inr)⟩
    have hne_act : (D.constrainedGaps Fact).Nonempty := hne.mono hgap_sub
    obtain ⟨meas₀, hν₀⟩ := D.exists_crossingMeasure_at_threshold hFc hF hTV
    exact le_antisymm (csInf_le_csInf ⟨0, fun t ht => ht.1.le⟩ hne hgap_sub)
      (D.le_constrainedThreshold_of_crossingMeasure_dom hne_act meas₀ ((hact_iff meas₀).2 hν₀))
  -- Helper: isolate `TF` from larger zeros of `gs`
  have hisol : ∃ ε' : ℝ, 0 < ε' ∧ ∀ t ∈ Ioo TF (TF + ε'), gs t ≠ 0 := by
    set Zf : Set ℝ := {t | 0 ≤ t ∧ gs t = 0} ∩ Icc 0 (TF + 1) ∩ Ioi TF with hZf
    have hZfin : Zf.Finite := (hzero (TF + 1)).subset fun t ht => ⟨ht.1.2, ht.1.1.2⟩
    have hTFn : TF ∉ Zf := fun h => lt_irrefl _ (mem_Ioi.1 h.2)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hZfin.isClosed.isOpen_compl TF hTFn
    refine ⟨min ε 1, lt_min hε one_pos, fun t ht hz => ?_⟩
    have hmemZ : t ∈ Zf := ⟨⟨⟨by linarith only [hTF0, ht.1], hz⟩,
      by linarith only [hTF0, ht.1],
      by have := min_le_right ε 1; linarith only [this, ht.2]⟩, ht.1⟩
    have hball_mem : t ∈ Metric.ball TF ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left ε 1
      constructor <;> linarith only [this, ht.1, ht.2]
    exact hball hball_mem hmemZ
  -- `TF ∉ F`
  have hnotmem : TF ∉ F := by
    intro hmemF
    obtain ⟨meas₀, hν₀⟩ := D.exists_crossingMeasure_at_threshold hFc hF hTV
    obtain ⟨ε', hε'pos, hnozero⟩ := hisol
    have hbad : meas₀.ν {t | ¬ (t ∈ F ∪ Ici TF ∧ gs t = 0)} = 0 := ae_iff.1 (hsupp meas₀ hν₀)
    have hIoo : meas₀.ν (Ioo TF (TF + ε')) = 0 :=
      measure_mono_null (fun t ht => by rintro ⟨_, hz⟩; exact hnozero t ht hz) hbad
    have hν2 : meas₀.ν (F ∪ Ici (TF + ε'))ᶜ = 0 := by
      refine measure_mono_null (fun t ht => ?_) (measure_union_null hν₀ hIoo)
      have hnF : t ∉ F := fun h => ht (Or.inl h)
      have hlt : t < TF + ε' := lt_of_not_ge fun h => ht (Or.inr h)
      rcases lt_trichotomy t TF with h | rfl | h
      · exact Or.inl fun hh => hh.elim hnF fun h' => absurd (mem_Ici.1 h') (not_le.2 h)
      · exact absurd hmemF hnF
      · exact Or.inr ⟨h, hlt⟩
    have hle' := D.le_constrainedThreshold_of_crossingMeasure_dom hne meas₀ hν2
    linarith only [hle', hε'pos]
  -- Locally finite carrier + positive atom at `TF`
  have hatom : ∀ meas : D.CrossingMeasure, meas.ν (F ∪ Ici TF)ᶜ = 0 →
      (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧ 0 < meas.ν {TF} := by
    intro meas hν
    have hae := hsupp meas hν
    refine ⟨⟨{t | 0 ≤ t ∧ gs t = 0}, fun R => (hzero R).subset fun t ht => ⟨ht.2, ht.1.2⟩,
      measure_eq_zero_iff_ae_notMem.2 (hae.mono fun t ht =>
        Set.notMem_compl_iff.2 ⟨hXpos ht.1, ht.2⟩)⟩, ?_⟩
    by_contra h0
    have h0' : meas.ν {TF} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    obtain ⟨ε', hε'pos, hnozero⟩ := hisol
    have hbad : meas.ν {t | ¬ (t ∈ F ∪ Ici TF ∧ gs t = 0)} = 0 := ae_iff.1 hae
    have hIoo : meas.ν (Ioo TF (TF + ε')) = 0 :=
      measure_mono_null (fun t ht => by rintro ⟨_, hz⟩; exact hnozero t ht hz) hbad
    have hν2 : meas.ν (F ∪ Ici (TF + ε'))ᶜ = 0 := by
      refine measure_mono_null (fun t ht => ?_)
        (measure_union_null (measure_union_null hν h0') hIoo)
      have hnF : t ∉ F := fun h => ht (Or.inl h)
      have hlt : t < TF + ε' := lt_of_not_ge fun h => ht (Or.inr h)
      rcases lt_trichotomy t TF with h | rfl | h
      · exact Or.inl (Or.inl fun hh => hh.elim hnF fun h' => absurd (mem_Ici.1 h') (not_le.2 h))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨h, hlt⟩
    have hle' := D.le_constrainedThreshold_of_crossingMeasure_dom hne meas hν2
    linarith only [hle', hε'pos]
  -- Inactivity of compact `E ⊂ (0, ∞)` where `gs > 0`
  have hinact : ∀ E : Set ℝ, IsCompact E → E ⊆ Ioi 0 → (∀ t ∈ E, 0 < gs t) →
      D.constrainedThreshold (F ∪ E) = TF ∧
      ∀ meas : D.CrossingMeasure, meas.ν ((F ∪ E) ∪ Ici TF)ᶜ = 0 → meas.ν E = 0 := by
    intro E hEc hE hEpos
    have hFEc : IsCompact (F ∪ E) := hFc.union hEc
    have hFE : F ∪ E ⊆ Ioi 0 := union_subset hF hE
    have hne2 := D.exists_feasible_of_compact hFEc hFE
    obtain ⟨meas', hν'⟩ := D.exists_crossingMeasure_at_threshold hFEc hFE hTV
    set T' : ℝ := D.constrainedThreshold (F ∪ E) with hT'
    have hgap_sub : D.constrainedGaps (F ∪ E) ⊆ D.constrainedGaps F := fun τ ⟨hτ, g, hg1, hg2, hg3⟩ =>
      ⟨hτ, g, hg1, hg2, fun t ht => hg3 t (ht.elim (fun h => Or.inl (Or.inl h)) Or.inr)⟩
    have hTFT' : TF ≤ T' := csInf_le_csInf ⟨0, fun t ht => ht.1.le⟩ hne2 hgap_sub
    have hnnE : ∀ t ∈ (F ∪ E) ∪ Ici TF, 0 ≤ gs t := fun t ht => by
      rcases ht with (ht | ht) | ht
      · exact hnn t (Or.inl ht)
      · exact (hEpos t ht).le
      · exact hnn t (Or.inr ht)
    have hEnull : ∀ meas : D.CrossingMeasure, meas.ν ((F ∪ E) ∪ Ici TF)ᶜ = 0 → meas.ν E = 0 :=
      fun meas hν => by
        have hae := D.crossing_ae_zero_dom htc hvac (T := TF) (fun t ht => hnn t (Or.inr ht)) meas hν hnnE
        exact measure_mono_null (fun t ht => by rintro ⟨_, hz⟩; exact (hEpos t ht).ne' hz)
          (ae_iff.1 hae)
    refine ⟨le_antisymm ?_ hTFT', hEnull⟩
    have hnnE' : ∀ t ∈ (F ∪ E) ∪ Ici T', 0 ≤ gs t := fun t ht => by
      rcases ht with (ht | ht) | ht
      · exact hnn t (Or.inl ht)
      · exact (hEpos t ht).le
      · exact hnn t (Or.inr (le_trans hTFT' ht))
    have hae := D.crossing_ae_zero_dom htc hvac (T := TF) (fun t ht => hnn t (Or.inr ht)) meas' hν' hnnE'
    have hE0 : meas'.ν E = 0 :=
      measure_mono_null (fun t ht => by rintro ⟨_, hz⟩; exact (hEpos t ht).ne' hz) (ae_iff.1 hae)
    have hν'' : meas'.ν (F ∪ Ici T')ᶜ = 0 := by
      refine measure_mono_null (fun t ht => ?_) (measure_union_null hν' hE0)
      by_cases hE' : t ∈ E
      · exact Or.inr hE'
      · refine Or.inl fun hh => ht ?_
        rcases hh with (hh | hh) | hh
        · exact Or.inl hh
        · exact absurd hh hE'
        · exact Or.inr hh
    exact D.le_constrainedThreshold_of_crossingMeasure_dom hne meas' hν''
  exact ⟨⟨hTV, hle, hne⟩,
    ⟨gs, ⟨htc, hM1, hvac, hnn, hne0, han, hzero, hdiff⟩,
      ⟨hsupp, hFact_fin, hact_eq, hact_iff⟩, ⟨hnotmem, hatom⟩, hinact⟩,
    fun hfeas hτ hMg => D.primal_sequence_strip_convergence_dom hFc hF hfeas hτ hMg⟩

lemma constrainedThreshold_empty : D.constrainedThreshold ∅ = D.T_V := by
  unfold constrainedThreshold T_V constrainedGaps IsFeasibleOn IsFeasible
  congr 1; ext τ
  simp only [empty_union, mem_Ici, mem_ofPred_eq, ge_iff_le]

/-- **`ds:primal`(c) for `F = ∅`**: `T_∅ = T_V`, and every attaining crossing measure `ν_*` on
`[T_V, ∞)` has `min supp ν_* = T_V` as a strictly positive atom (`ν_*(Iio T_V) = 0`,
`0 < ν_*({T_V})`, and `∀ ε > 0, 0 < ν_*(Iio (T_V + ε))`). -/
theorem theorem_primal_dom_empty_atom :
    D.constrainedThreshold ∅ = D.T_V ∧
    ∀ meas : D.CrossingMeasure, meas.ν (Iio D.T_V) = 0 →
      (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
      0 < meas.ν {D.T_V} ∧
      ∀ ε : ℝ, 0 < ε → 0 < meas.ν (Iio (D.T_V + ε)) := by
  have he := D.constrainedThreshold_empty
  refine ⟨he, fun meas hν => ?_⟩
  obtain ⟨-, ⟨-, -, -, ⟨-, hatom⟩, -⟩, -⟩ := D.theorem_primal_dom isCompact_empty (empty_subset _)
  rw [he, empty_union, compl_Ici] at hatom
  obtain ⟨hZ, hpos⟩ := hatom meas hν
  refine ⟨hZ, hpos, fun ε hε => lt_of_lt_of_le hpos (measure_mono ?_)⟩
  intro t ht
  rw [mem_singleton_iff] at ht
  rw [mem_Iio, ht]; linarith only [hε]

end DominatedSource

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.T_V_pos_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.T_V_pos_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.primal_sequence_strip_convergence_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.primal_sequence_strip_convergence_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.theorem_primal_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.theorem_primal_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.theorem_primal_dom_empty_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.theorem_primal_dom_empty_atom

end FormalResearch.ModularBootstrap.Duality
