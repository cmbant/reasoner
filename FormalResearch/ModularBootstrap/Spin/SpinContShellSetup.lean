module

public import FormalResearch.ModularBootstrap.Spin.SpinContCellExtract
public import FormalResearch.ModularBootstrap.Integrality.ShellInv

/-!
# Continuous-spin shell setup and aggregated atomisation step (`int:cont-spin`, Step 2)

`CFT/modular_bootstrap/paper/integrality_spin.tex`, Proof of Theorem INT-7 (`int:cont-spin`), Step 2:
* Realizes `ShellSetup ↥(staircaseR T_log)` for scale factor `κ ∈ [1/2, 1]` (`κ = 1` for the
  unrestricted integer theorem, `κ = 1/2` for the swap-invariant half-source construction).
* Rescales each closed `2h × 2h` cell `spinClosedCell h pq` onto `[-1, 1]^2`, applies
  `cheb2d_explicit` (`int:cheb2d-explicit`) to obtain an exact integer-weighted atomic proxy
  matching all bivariate moments up to degree `(M, M)`, and proves the uniform cell comparison.
* Repairs the cell moment differences via `cos2d_repair` (`int:cos2d-repair`) and proves
  `S.AggStep j` using `spinCont_shell_asymp`, `spin_2d_counting_bound`, and `spin_weighted_power_le`.
* Invokes `S.shell_inv_agg` (`int:shell-inv`) and pushes forward to `staircaseT T_log`, producing an
  exact locally finite integer-counting crossing measure (`IsIntegerCounting`).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set Polynomial
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.Integrality

/-! ### Section 1: Staircase exhaustion and `ShellSetup` -/

lemma staircaseR_q0_disjoint {T_log : ℝ} (hT : 1 ≤ T_log) :
    staircaseR T_log ∩ (Iio (spinShellR T_log 0) ×ˢ Iio (spinShellR T_log 0)) = ∅ := by
  have hT0 : 0 < T_log := by linarith
  have hh0 := spinH0_pos hT0
  ext r
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  rintro hrX ⟨hr1, hr2⟩
  rw [spinShellR_zero] at hr1 hr2
  obtain ⟨⟨p, q⟩, hpq, hr_mem⟩ := Set.mem_iUnion₂.mp hrX
  have hp_lt : (p : ℝ) * spinH0 T_log < (spinP0 T_log : ℝ) * spinH0 T_log :=
    hr_mem.1.1.trans_lt hr1
  have hq_lt : (q : ℝ) * spinH0 T_log < (spinP0 T_log : ℝ) * spinH0 T_log :=
    hr_mem.2.1.trans_lt hr2
  have hp_le : p + 1 ≤ spinP0 T_log := by
    have : (p : ℝ) < (spinP0 T_log : ℝ) := (mul_lt_mul_iff_left₀ hh0).mp hp_lt
    have : p < spinP0 T_log := by exact_mod_cast this
    omega
  have hq_le : q + 1 ≤ spinP0 T_log := by
    have : (q : ℝ) < (spinP0 T_log : ℝ) := (mul_lt_mul_iff_left₀ hh0).mp hq_lt
    have : q < spinP0 T_log := by exact_mod_cast this
    omega
  have hp0_bound : ((spinP0 T_log : ℝ) * spinH0 T_log) ^ 2 ≤ T_log := by
    have hp0_le : (spinP0 T_log : ℝ) + 1 ≤ (spinN0 T_log : ℝ) * Real.sqrt T_log := by
      unfold spinP0
      have hfl := Nat.floor_le (by positivity : 0 ≤ (spinN0 T_log : ℝ) * Real.sqrt T_log)
      have hge1 : 1 ≤ Nat.floor ((spinN0 T_log : ℝ) * Real.sqrt T_log) := by
        rw [Nat.one_le_floor_iff]
        have hN : 4 * Real.sqrt (2 * T_log) ≤ (spinN0 T_log : ℝ) := Nat.le_ceil _
        have hsq1 : 1 ≤ Real.sqrt T_log := Real.one_le_sqrt.mpr hT
        have hsq2 : 1 ≤ Real.sqrt (2 * T_log) := Real.one_le_sqrt.mpr (by linarith)
        nlinarith
      have hge1' : (Nat.floor ((spinN0 T_log : ℝ) * Real.sqrt T_log) - 1 : ℕ) + 1 =
          Nat.floor ((spinN0 T_log : ℝ) * Real.sqrt T_log) := by omega
      have hcast : ((Nat.floor ((spinN0 T_log : ℝ) * Real.sqrt T_log) - 1 : ℕ) : ℝ) + 1 =
          ((Nat.floor ((spinN0 T_log : ℝ) * Real.sqrt T_log) : ℕ) : ℝ) := by
        exact_mod_cast hge1'
      linarith only [hfl, hcast]
    have hprod : (spinP0 T_log : ℝ) * spinH0 T_log ≤ Real.sqrt T_log := by
      have hNpos : (0 : ℝ) < spinN0 T_log := Nat.cast_pos.mpr (spinN0_pos hT0)
      change (spinP0 T_log : ℝ) * (1 / (spinN0 T_log : ℝ)) ≤ Real.sqrt T_log
      rw [mul_one_div, div_le_iff₀ hNpos]
      linarith
    have hsq : ((spinP0 T_log : ℝ) * spinH0 T_log) ^ 2 ≤ (Real.sqrt T_log) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hprod 2
    rwa [Real.sq_sqrt hT0.le] at hsq
  have hp1_le : ((p : ℝ) + 1) * spinH0 T_log ≤ (spinP0 T_log : ℝ) * spinH0 T_log := by
    gcongr; exact_mod_cast hp_le
  have hq1_le : ((q : ℝ) + 1) * spinH0 T_log ≤ (spinP0 T_log : ℝ) * spinH0 T_log := by
    gcongr; exact_mod_cast hq_le
  have hs1 : (((p : ℝ) + 1) * spinH0 T_log) ^ 2 ≤ ((spinP0 T_log : ℝ) * spinH0 T_log) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hp1_le 2
  have hs2 : (((q : ℝ) + 1) * spinH0 T_log) ^ 2 ≤ ((spinP0 T_log : ℝ) * spinH0 T_log) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hq1_le 2
  dsimp [staircaseIdx] at hpq
  linarith

lemma spin_finset_sum_measure_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, add_apply, ih]

lemma integrable_comap_subtype {X : Type*} [MeasurableSpace X]
    {S : Set X} (hS : MeasurableSet S) {μ : Measure X} (hμ : μ Sᶜ = 0)
    {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun x : ↥S => f x.1) (μ.comap Subtype.val) := by
  have hemb : MeasurableEmbedding (Subtype.val : ↥S → X) := MeasurableEmbedding.subtype_coe hS
  have hmap : (μ.comap (Subtype.val : ↥S → X)).map Subtype.val = μ := by
    rw [hemb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem
      (measure_eq_zero_iff_ae_notMem.1 hμ |>.mono fun _ hx => not_not.mp hx)
  have hf' : Integrable f ((μ.comap (Subtype.val : ↥S → X)).map Subtype.val) := by rwa [hmap]
  exact (integrable_map_measure hf'.aestronglyMeasurable hemb.measurable.aemeasurable).mp hf'

/-- Positive-pair index type used for both crossing tests `I` and Gaussian envelopes `Γ`. -/
abbrev PosPair : Type := {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2}

/-- Construct the `ShellSetup ↥(staircaseR T_log)` instance for `4096 ≤ a`, `1 ≤ T_log`,
`κ ∈ [1/2, 1]`, and a Step-1 crossing measure `ν₀` dominating `δ(a) rhoStairR`. -/
noncomputable def spinShellSetup {a T_log κ : ℝ} (ha4096 : 4096 ≤ a) (hT : 1 ≤ T_log)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (ν₀ : SpinCrossingMeasureOn a (staircaseT T_log))
    (hres : ENNReal.ofReal (spinDelta a) • ((rhoStairR a T_log).map spinSquareMap) ≤ ν₀.ν) :
    ShellSetup ↥(staircaseR T_log) := by
  have ha0 : 0 < a := by linarith only [ha4096]
  have hT0 : 0 < T_log := by linarith only [hT]
  have hcX : IsClosed (staircaseR T_log) := isClosed_staircaseR hT0
  have hembX : MeasurableEmbedding (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe hcX.measurableSet
  have hΩ_mono : Monotone fun k : ℕ =>
      if k = 0 then (∅ : Set ↥(staircaseR T_log))
      else Subtype.val ⁻¹' (Iio (spinShellR T_log k) ×ˢ Iio (spinShellR T_log k)) := by
    intro i j hij
    by_cases hi : i = 0
    · subst hi; simp
    · have hj : j ≠ 0 := by omega
      simp only [hi, hj, ↓reduceIte]
      intro x hx
      have hm := (spinShellR_strictMono hT).monotone hij
      exact ⟨hx.1.trans_le hm, hx.2.trans_le hm⟩
  have hΩ_cover : (⋃ k : ℕ,
      if k = 0 then (∅ : Set ↥(staircaseR T_log))
      else Subtype.val ⁻¹' (Iio (spinShellR T_log k) ×ˢ Iio (spinShellR T_log k))) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    set m : ℕ := Nat.ceil (max x.1.1 x.1.2) + 1
    set k : ℕ := spinK0 T_log + m
    have hk0 : k ≠ 0 := by dsimp [k, m]; omega
    refine ⟨k, ?_⟩
    simp only [hk0, ↓reduceIte, mem_preimage, mem_prod, mem_Iio]
    have hm_gt : max x.1.1 x.1.2 < (m : ℝ) := by
      have hc := Nat.le_ceil (max x.1.1 x.1.2)
      dsimp [m]; push_cast; linarith
    have hk_shell : spinShellR T_log k = (spinRStar T_log : ℝ) + (m : ℝ) := by
      unfold spinShellR
      have hk_not : ¬ k ≤ spinK0 T_log := by dsimp [k, m]; omega
      simp [hk_not, k]
    have hRstar : (0 : ℝ) ≤ (spinRStar T_log : ℝ) := Nat.cast_nonneg _
    rw [hk_shell]
    exact ⟨(le_max_left _ _).trans_lt (hm_gt.trans_le (by linarith)),
      (le_max_right _ _).trans_lt (hm_gt.trans_le (by linarith))⟩
  have hmap_back :
      ((rhoStairR a T_log).map spinSquareMap).map spinSqrtMap = rhoStairR a T_log := by
    rw [Measure.map_map measurable_spinSqrtMap measurable_spinSquareMap]
    refine (Measure.map_congr ?_).trans Measure.map_id
    have hae : ∀ᵐ r ∂(rhoStairR a T_log), r ∈ staircaseR T_log :=
      measure_eq_zero_iff_ae_notMem.1 (rhoStairR_compl_eq_zero a hT0) |>.mono fun _ hx => not_not.mp hx
    filter_upwards [hae] with r hr
    have hq := staircaseR_subset_quadrant hT0 hr
    exact spinSqrtMap_spinSquareMap hq.1 hq.2
  have hν_sqrt_supp : (ν₀.ν.map spinSqrtMap) (staircaseR T_log)ᶜ = 0 := by
    rw [Measure.map_apply measurable_spinSqrtMap hcX.measurableSet.compl]
    have hsub : spinSqrtMap ⁻¹' (staircaseR T_log)ᶜ ⊆ (staircaseT T_log)ᶜ := by
      rintro t ht ⟨r, hr, rfl⟩
      apply ht
      have hq := staircaseR_subset_quadrant hT0 hr
      simp only [spinSqrtMap_spinSquareMap hq.1 hq.2]
      exact hr
    exact measure_mono_null hsub ν₀.supp
  have hν_int_sqrt : ∀ γ : PosPair, Integrable
      (fun r : ℝ × ℝ => Real.exp (-π * (γ.1.1 * r.1 ^ 2 + γ.1.2 * r.2 ^ 2)))
      (ν₀.ν.map spinSqrtMap) := fun γ => by
    have hcont : Continuous fun r : ℝ × ℝ => Real.exp (-π * (γ.1.1 * r.1 ^ 2 + γ.1.2 * r.2 ^ 2)) := by
      fun_prop
    rw [integrable_map_measure hcont.aestronglyMeasurable measurable_spinSqrtMap.aemeasurable]
    have hbd : Integrable (fun t : ℝ × ℝ => Real.exp (-2 * π * min γ.1.1 γ.1.2 * (t.1 + t.2))) ν₀.ν :=
      ν₀.finite_laplace (lt_min γ.2.1 γ.2.2)
    have hmeas : AEStronglyMeasurable
        ((fun r : ℝ × ℝ => Real.exp (-π * (γ.1.1 * r.1 ^ 2 + γ.1.2 * r.2 ^ 2))) ∘ spinSqrtMap) ν₀.ν :=
      (hcont.comp continuous_spinSqrtMap).aestronglyMeasurable
    refine hbd.mono' hmeas ?_
    have hae : ∀ᵐ t ∂ν₀.ν, t ∈ staircaseT T_log :=
      measure_eq_zero_iff_ae_notMem.1 ν₀.supp |>.mono fun _ hx => not_not.mp hx
    filter_upwards [hae] with t ht
    have htl := staircaseT_subset_liouvilleCone hT ht
    have ht1 : 0 ≤ t.1 := htl.1
    have ht2 : 0 ≤ t.2 := htl.2.1
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    change Real.exp (-π * (γ.1.1 * (Real.sqrt (2 * t.1)) ^ 2 + γ.1.2 * (Real.sqrt (2 * t.2)) ^ 2)) ≤ _
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    refine Real.exp_le_exp.mpr ?_
    have hpi := Real.pi_pos.le
    have hm1 : min γ.1.1 γ.1.2 * t.1 ≤ γ.1.1 * t.1 := mul_le_mul_of_nonneg_right (min_le_left _ _) ht1
    have hm2 : min γ.1.1 γ.1.2 * t.2 ≤ γ.1.2 * t.2 := mul_le_mul_of_nonneg_right (min_le_right _ _) ht2
    nlinarith only [hpi, hm1, hm2]
  exact
    { Ω := fun k => if k = 0 then ∅
        else Subtype.val ⁻¹' (Iio (spinShellR T_log k) ×ˢ Iio (spinShellR T_log k))
      I := PosPair
      Γ := PosPair
      K := fun α x => spinThermalX α.1.1 α.1.2 (x.1.1 ^ 2 / 2) (x.1.2 ^ 2 / 2)
      c := fun α => -κ * spinThermalXVac a α.1.1 α.1.2
      e := fun γ x => Real.exp (-π * (γ.1.1 * x.1.1 ^ 2 + γ.1.2 * x.1.2 ^ 2))
      ρ := (rhoStairR a T_log).comap Subtype.val
      ν0 := ENNReal.ofReal κ • ((ν₀.ν.map spinSqrtMap).comap Subtype.val)
      δ := κ * spinDelta a
      γ' := fun γ => ⟨(γ.1.1 / 2, γ.1.2 / 2), half_pos γ.2.1, half_pos γ.2.2⟩
      C := fun γ => Real.exp (4 * π * (γ.1.1 + γ.1.2))
      Ω_open := fun k => by
        by_cases hk : k = 0
        · subst hk; simp [isOpen_empty]
        · simp only [hk, ↓reduceIte]
          exact (isOpen_Iio.prod isOpen_Iio).preimage continuous_subtype_val
      Ω_mono := hΩ_mono
      Ω_zero := rfl
      Ω_cover := hΩ_cover
      K_cont := fun α => by
        unfold spinThermalX
        fun_prop
      e_cont := fun γ => by fun_prop
      e_pos := fun γ x => Real.exp_pos _
      K_dom := fun α => by
        classical
        let γ₁ : PosPair := α
        let γ₂ : PosPair := ⟨(α.1.1⁻¹, α.1.2⁻¹), inv_pos.mpr α.2.1, inv_pos.mpr α.2.2⟩
        let Cinv : ℝ := (α.1.1 * α.1.2) ^ (-(1 / 2 : ℝ))
        have hCinv : 0 ≤ Cinv := Real.rpow_nonneg (mul_pos α.2.1 α.2.2).le _
        let afn : PosPair → ℝ := fun γ =>
          (if γ = γ₁ then 1 else 0) + (if γ = γ₂ then Cinv else 0)
        refine ⟨{γ₁, γ₂}, afn, fun γ => add_nonneg (by split_ifs <;> norm_num)
          (by split_ifs <;> [exact hCinv; exact le_rfl]), fun x => ?_⟩
        have htri : |spinThermalX α.1.1 α.1.2 (x.1.1 ^ 2 / 2) (x.1.2 ^ 2 / 2)| ≤
            Real.exp (-π * (α.1.1 * x.1.1 ^ 2 + α.1.2 * x.1.2 ^ 2)) +
              Cinv * Real.exp (-π * (α.1.1⁻¹ * x.1.1 ^ 2 + α.1.2⁻¹ * x.1.2 ^ 2)) := by
          unfold spinThermalX
          have hexp1 : -2 * π * (α.1.1 * (x.1.1 ^ 2 / 2) + α.1.2 * (x.1.2 ^ 2 / 2)) =
              -π * (α.1.1 * x.1.1 ^ 2 + α.1.2 * x.1.2 ^ 2) := by ring
          have hexp2 : -2 * π * ((x.1.1 ^ 2 / 2) / α.1.1 + (x.1.2 ^ 2 / 2) / α.1.2) =
              -π * (α.1.1⁻¹ * x.1.1 ^ 2 + α.1.2⁻¹ * x.1.2 ^ 2) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          rw [hexp1, hexp2]
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (Real.exp_pos _).le,
            abs_mul, abs_of_nonneg hCinv, abs_of_nonneg (Real.exp_pos _).le]
        refine htri.trans ?_
        by_cases h12 : γ₁ = γ₂
        · have heq_pair : ({γ₁, γ₂} : Finset PosPair) = {γ₁} := by
            ext g; simp [h12]
          rw [heq_pair, Finset.sum_singleton]
          have h12' : α.1.1 = α.1.1⁻¹ ∧ α.1.2 = α.1.2⁻¹ := Prod.mk.inj (congrArg Subtype.val h12)
          have he_eq : Real.exp (-π * (α.1.1⁻¹ * x.1.1 ^ 2 + α.1.2⁻¹ * x.1.2 ^ 2)) =
              Real.exp (-π * (α.1.1 * x.1.1 ^ 2 + α.1.2 * x.1.2 ^ 2)) := by
            rw [← h12'.1, ← h12'.2]
          dsimp [afn]
          simp only [← h12, ↓reduceIte, he_eq]
          change Real.exp (-π * (α.1.1 * x.1.1 ^ 2 + α.1.2 * x.1.2 ^ 2)) +
              Cinv * Real.exp (-π * (α.1.1 * x.1.1 ^ 2 + α.1.2 * x.1.2 ^ 2)) ≤
            (1 + Cinv) * Real.exp (-π * (α.1.1 * x.1.1 ^ 2 + α.1.2 * x.1.2 ^ 2))
          linarith only [Real.exp_pos (-π * (α.1.1 * x.1.1 ^ 2 + α.1.2 * x.1.2 ^ 2)), hCinv]
        · rw [Finset.sum_pair h12]
          dsimp [afn]
          have hn2 : γ₂ ≠ γ₁ := Ne.symm h12
          simp only [h12, hn2, ↓reduceIte, add_zero, zero_add, one_mul]
          exact le_rfl
      δ_pos := mul_pos hκ0 (spinDelta_pos ha0)
      δ_le := by
        have hδ1 : spinDelta a ≤ 1 := by
          unfold spinDelta
          have ha_pow : (1 : ℝ) ≤ a ^ (6 / 7 : ℝ) := Real.one_le_rpow (by linarith only [ha4096]) (by norm_num)
          rw [div_le_one (by linarith only [ha_pow])]
          linarith only [ha_pow]
        nlinarith only [hκ0, hκ1, hδ1]
      ρ_int := fun γ => integrable_comap_subtype hcX.measurableSet (rhoStairR_compl_eq_zero a hT0)
        (rhoStairR_integrable_exp (T_log := T_log) ha0.le γ.2.1 γ.2.2)
      ν0_int := fun γ => (integrable_comap_subtype hcX.measurableSet hν_sqrt_supp
        (hν_int_sqrt γ)).smul_measure ENNReal.ofReal_ne_top
      ν0_K := fun α => by
        have hcK : Continuous (fun r : ℝ × ℝ => spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2)) := by
          unfold spinThermalX; fun_prop
        rw [integral_smul_measure, ENNReal.toReal_ofReal hκ0.le, smul_eq_mul]
        have hmap_sub : Measure.map (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ)
            ((ν₀.ν.map spinSqrtMap).comap Subtype.val) = ν₀.ν.map spinSqrtMap := by
          rw [hembX.map_comap, Subtype.range_coe]
          exact Measure.restrict_eq_self_of_ae_mem
            (measure_eq_zero_iff_ae_notMem.1 hν_sqrt_supp |>.mono fun _ hx => not_not.mp hx)
        have hintR : Integrable (fun r : ℝ × ℝ => spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2))
            (ν₀.ν.map spinSqrtMap) := by
          let γ₁ : PosPair := α
          let γ₂ : PosPair := ⟨(α.1.1⁻¹, α.1.2⁻¹), inv_pos.mpr α.2.1, inv_pos.mpr α.2.2⟩
          refine ((hν_int_sqrt γ₁).add ((hν_int_sqrt γ₂).const_mul ((α.1.1 * α.1.2) ^ (-(1 / 2 : ℝ))))).mono'
            hcK.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
          unfold spinThermalX
          have hexp1 : -2 * π * (α.1.1 * (r.1 ^ 2 / 2) + α.1.2 * (r.2 ^ 2 / 2)) =
              -π * (α.1.1 * r.1 ^ 2 + α.1.2 * r.2 ^ 2) := by ring
          have hexp2 : -2 * π * ((r.1 ^ 2 / 2) / α.1.1 + (r.2 ^ 2 / 2) / α.1.2) =
              -π * (α.1.1⁻¹ * r.1 ^ 2 + α.1.2⁻¹ * r.2 ^ 2) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          rw [hexp1, hexp2, Real.norm_eq_abs]
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (Real.exp_pos _).le, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (mul_pos α.2.1 α.2.2).le _),
            abs_of_nonneg (Real.exp_pos _).le]
          exact le_rfl
        have hI1 : ∫ x : ↥(staircaseR T_log),
            spinThermalX α.1.1 α.1.2 (x.1.1 ^ 2 / 2) (x.1.2 ^ 2 / 2)
              ∂((ν₀.ν.map spinSqrtMap).comap Subtype.val) =
            ∫ r : ℝ × ℝ, spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2)
              ∂(ν₀.ν.map spinSqrtMap) := by
          have h := integral_map hembX.measurable.aemeasurable
            (by rw [hmap_sub]; exact hcK.aestronglyMeasurable :
              AEStronglyMeasurable (fun r : ℝ × ℝ => spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2))
                (((ν₀.ν.map spinSqrtMap).comap Subtype.val).map Subtype.val))
          rw [hmap_sub] at h
          exact h.symm
        have hI2 : ∫ r : ℝ × ℝ, spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2)
              ∂(ν₀.ν.map spinSqrtMap) =
            ∫ t : ℝ × ℝ, spinThermalX α.1.1 α.1.2 t.1 t.2 ∂ν₀.ν := by
          rw [integral_map measurable_spinSqrtMap.aemeasurable hcK.aestronglyMeasurable]
          refine integral_congr_ae ?_
          have hae : ∀ᵐ t ∂ν₀.ν, t ∈ staircaseT T_log :=
            measure_eq_zero_iff_ae_notMem.1 ν₀.supp |>.mono fun _ hx => not_not.mp hx
          filter_upwards [hae] with t ht
          have htl := staircaseT_subset_liouvilleCone hT ht
          have hsq := spinSquareMap_spinSqrtMap htl.1 htl.2.1
          change spinThermalX α.1.1 α.1.2 ((spinSquareMap (spinSqrtMap t)).1)
            ((spinSquareMap (spinSqrtMap t)).2) = spinThermalX α.1.1 α.1.2 t.1 t.2
          rw [hsq]
        rw [hI1, hI2, ν₀.crossing α.2.1 α.2.2]
        ring
      reserve_le := by
        refine Measure.le_iff.2 fun A hA => ?_
        rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          ENNReal.ofReal_mul hκ0.le, mul_assoc]
        gcongr
        rw [hembX.comap_apply, hembX.comap_apply]
        have hmap := Measure.le_iff.1 (Measure.map_mono hres measurable_spinSqrtMap)
          (Subtype.val '' A) (hembX.measurableSet_image.mpr hA)
        rw [Measure.map_smul, hmap_back] at hmap
        · simpa only [smul_apply, smul_eq_mul] using hmap
        · exact measurable_spinSqrtMap.aemeasurable
      C_nonneg := fun _ => (Real.exp_pos _).le
      b := defaultBudget
      b_nonneg := defaultBudget_nonneg
      b_sum_le := defaultBudget_sum_le }

lemma spinΩ_eq {a T_log κ : ℝ} (ha4096 : 4096 ≤ a) (hT : 1 ≤ T_log)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (ν₀ : SpinCrossingMeasureOn a (staircaseT T_log))
    (hres : ENNReal.ofReal (spinDelta a) • ((rhoStairR a T_log).map spinSquareMap) ≤ ν₀.ν)
    (k : ℕ) :
    (spinShellSetup ha4096 hT hκ0 hκ1 ν₀ hres).Ω k =
      Subtype.val ⁻¹' (Iio (spinShellR T_log k) ×ˢ Iio (spinShellR T_log k)) := by
  by_cases hk : k = 0
  · subst hk
    change (∅ : Set ↥(staircaseR T_log)) = _
    symm
    ext x
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    intro hx
    have hmem : x.1 ∈ staircaseR T_log ∩
        (Iio (spinShellR T_log 0) ×ˢ Iio (spinShellR T_log 0)) := ⟨x.2, hx⟩
    rw [staircaseR_q0_disjoint hT] at hmem
    exact hmem
  · simp [spinShellSetup, hk]

lemma sigmaFinite_spinShellSetup_nu0 {a T_log κ : ℝ} (ha4096 : 4096 ≤ a) (hT : 1 ≤ T_log)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (ν₀ : SpinCrossingMeasureOn a (staircaseT T_log))
    (hres : ENNReal.ofReal (spinDelta a) • ((rhoStairR a T_log).map spinSquareMap) ≤ ν₀.ν) :
    SigmaFinite (spinShellSetup ha4096 hT hκ0 hκ1 ν₀ hres).ν0 := by
  set S := spinShellSetup ha4096 hT hκ0 hκ1 ν₀ hres
  let γ₀ : PosPair := ⟨(1, 1), one_pos, one_pos⟩
  have hint : Integrable (S.e γ₀) S.ν0 := S.ν0_int γ₀
  refine ⟨⟨{
    set := fun n => {x : ↥(staircaseR T_log) | (1 : ℝ) / ((n : ℝ) + 1) ≤ S.e γ₀ x}
    set_mem := fun _ => trivial
    finite := fun n => by
      have hc0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hmul : ENNReal.ofReal (1 / ((n : ℝ) + 1)) * S.ν0 {x | 1 / ((n : ℝ) + 1) ≤ S.e γ₀ x} ≤
          ∫⁻ x, ‖S.e γ₀ x‖ₑ ∂S.ν0 := by
        calc ENNReal.ofReal (1 / ((n : ℝ) + 1)) * S.ν0 {x | 1 / ((n : ℝ) + 1) ≤ S.e γ₀ x}
            = ∫⁻ _ in {x | 1 / ((n : ℝ) + 1) ≤ S.e γ₀ x}, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∂S.ν0 := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ x in {x | 1 / ((n : ℝ) + 1) ≤ S.e γ₀ x}, ‖S.e γ₀ x‖ₑ ∂S.ν0 := by
              refine setLIntegral_mono' (measurableSet_le measurable_const (S.e_cont γ₀).measurable) ?_
              intro x hx
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (S.e_pos γ₀ x).le]
              exact ENNReal.ofReal_le_ofReal hx
          _ ≤ ∫⁻ x, ‖S.e γ₀ x‖ₑ ∂S.ν0 := setLIntegral_le_lintegral _ _
      have htop : ∫⁻ x, ‖S.e γ₀ x‖ₑ ∂S.ν0 < ∞ := hint.hasFiniteIntegral
      by_contra hinf
      rw [not_lt, top_le_iff] at hinf
      have hlt := lt_of_le_of_lt hmul htop
      rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc0).ne'] at hlt
      exact lt_irrefl ⊤ hlt
    spanning := by
      ext x
      simp only [mem_iUnion, Set.mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (S.e_pos γ₀ x)
      exact ⟨n, hn.le⟩ }⟩⟩

lemma spinShellSetup_box_lt_top {a T_log κ : ℝ} (ha4096 : 4096 ≤ a) (hT : 1 ≤ T_log)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (ν₀ : SpinCrossingMeasureOn a (staircaseT T_log))
    (hres : ENNReal.ofReal (spinDelta a) • ((rhoStairR a T_log).map spinSquareMap) ≤ ν₀.ν)
    (R : ℝ) (_hR : 0 ≤ R) :
    (spinShellSetup ha4096 hT hκ0 hκ1 ν₀ hres).ν0
      (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) < ∞ := by
  set S := spinShellSetup ha4096 hT hκ0 hκ1 ν₀ hres
  let γ₀ : PosPair := ⟨(1, 1), one_pos, one_pos⟩
  let B : Set ↥(staircaseR T_log) := Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)
  have hmB : MeasurableSet B := (measurableSet_Icc.prod measurableSet_Icc).preimage measurable_subtype_coe
  have hbot : (0 : ℝ) < Real.exp (-π * (R ^ 2 + R ^ 2)) := Real.exp_pos _
  have hmul : ENNReal.ofReal (Real.exp (-π * (R ^ 2 + R ^ 2))) * S.ν0 B ≤
      ∫⁻ x, ‖S.e γ₀ x‖ₑ ∂S.ν0 := by
    calc ENNReal.ofReal (Real.exp (-π * (R ^ 2 + R ^ 2))) * S.ν0 B
        = ∫⁻ _ in B, ENNReal.ofReal (Real.exp (-π * (R ^ 2 + R ^ 2))) ∂S.ν0 := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in B, ‖S.e γ₀ x‖ₑ ∂S.ν0 := by
          refine setLIntegral_mono' hmB fun x hx => ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (S.e_pos γ₀ x).le]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          change -π * (R ^ 2 + R ^ 2) ≤ -π * (1 * x.1.1 ^ 2 + 1 * x.1.2 ^ 2)
          have h1 : x.1.1 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hx.1.1 hx.1.2 2
          have h2 : x.1.2 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hx.2.1 hx.2.2 2
          nlinarith [Real.pi_pos]
      _ ≤ ∫⁻ x, ‖S.e γ₀ x‖ₑ ∂S.ν0 := setLIntegral_le_lintegral _ _
  have htop : ∫⁻ x, ‖S.e γ₀ x‖ₑ ∂S.ν0 < ∞ := (S.ν0_int γ₀).hasFiniteIntegral
  by_contra hinf
  rw [not_lt, top_le_iff] at hinf
  have hlt := lt_of_le_of_lt hmul htop
  rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hbot).ne'] at hlt
  exact lt_irrefl ⊤ hlt

/-! ### Section 2: Rescaling closed cells to `[-1, 1]²` and moment matching -/

/-- Affine map taking `[p h, (p+2) h] × [q h, (q+2) h]` onto `[-1, 1] × [-1, 1]`. -/
noncomputable def spinCellToBox (h : ℝ) (pq : ℕ × ℕ) (r : ℝ × ℝ) : ℝ × ℝ :=
  ((r.1 - ((pq.1 : ℝ) + 1) * h) / h, (r.2 - ((pq.2 : ℝ) + 1) * h) / h)

/-- Inverse affine map taking `[-1, 1] × [-1, 1]` onto `[p h, (p+2) h] × [q h, (q+2) h]`. -/
noncomputable def spinBoxToCell (h : ℝ) (pq : ℕ × ℕ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (((pq.1 : ℝ) + 1 + q.1) * h, ((pq.2 : ℝ) + 1 + q.2) * h)

lemma continuous_spinCellToBox (h : ℝ) (pq : ℕ × ℕ) : Continuous (spinCellToBox h pq) := by
  unfold spinCellToBox; fun_prop

lemma continuous_spinBoxToCell (h : ℝ) (pq : ℕ × ℕ) : Continuous (spinBoxToCell h pq) := by
  unfold spinBoxToCell; fun_prop

lemma spinBoxToCell_spinCellToBox {h : ℝ} (hh : h ≠ 0) (pq : ℕ × ℕ) (r : ℝ × ℝ) :
    spinBoxToCell h pq (spinCellToBox h pq r) = r := by
  unfold spinBoxToCell spinCellToBox
  ext <;> (field_simp [hh]; ring)

lemma spinCellToBox_spinBoxToCell {h : ℝ} (hh : h ≠ 0) (pq : ℕ × ℕ) (q : ℝ × ℝ) :
    spinCellToBox h pq (spinBoxToCell h pq q) = q := by
  unfold spinBoxToCell spinCellToBox
  ext <;> (field_simp [hh]; ring)

lemma spinBoxToCell_mem_closedCell {h : ℝ} (hh : 0 ≤ h) (pq : ℕ × ℕ)
    {q : ℝ × ℝ} (hq : q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    spinBoxToCell h pq q ∈ spinClosedCell h pq := by
  unfold spinBoxToCell spinClosedCell
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]

lemma spinCellToBox_mem_box {h : ℝ} (hh : 0 < h) (pq : ℕ × ℕ)
    {r : ℝ × ℝ} (hr : r ∈ spinClosedCell h pq) :
    spinCellToBox h pq r ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  unfold spinCellToBox spinClosedCell at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ hh]; linarith [hr.1.1]
  · rw [div_le_iff₀ hh]; linarith [hr.1.2]
  · rw [le_div_iff₀ hh]; linarith [hr.2.1]
  · rw [div_le_iff₀ hh]; linarith [hr.2.2]

private lemma volume_map_affine_1d {h : ℝ} (hh : 0 < h) (c : ℝ) :
    (volume : Measure ℝ).map (fun x => (x - c) / h) = ENNReal.ofReal h • volume := by
  have heq : (fun x : ℝ => (x - c) / h) = (fun x => h⁻¹ * x) ∘ (fun x : ℝ => x + (-c)) := by
    ext x; simp [div_eq_inv_mul, sub_eq_add_neg]
  have hm2 : Measurable (fun x : ℝ => x + (-c)) := measurable_id.add_const (-c)
  rw [heq, ← Measure.map_map (measurable_const_mul h⁻¹) hm2,
    (measurePreserving_add_right volume (-c)).map_eq,
    Real.map_volume_mul_left (inv_ne_zero hh.ne'), inv_inv, abs_of_pos hh]

private lemma volume_map_spinCellToBox {h : ℝ} (hh : 0 < h) (pq : ℕ × ℕ) :
    (volume : Measure (ℝ × ℝ)).map (spinCellToBox h pq) = ENNReal.ofReal (h ^ 2) • volume := by
  let f₁ : ℝ → ℝ := fun x => (x - ((pq.1 : ℝ) + 1) * h) / h
  let f₂ : ℝ → ℝ := fun y => (y - ((pq.2 : ℝ) + 1) * h) / h
  have hf_eq : spinCellToBox h pq = Prod.map f₁ f₂ := rfl
  have hm1 : Measurable f₁ := (measurable_id.sub_const _).div_const h
  have hm2 : Measurable f₂ := (measurable_id.sub_const _).div_const h
  rw [hf_eq, Measure.volume_eq_prod, ← Measure.map_prod_map volume volume hm1 hm2,
    volume_map_affine_1d hh, volume_map_affine_1d hh,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul hh.le, ← sq]

lemma spin_cell_moment_match {a T_log κ : ℝ} (ha4096 : 4096 ≤ a) (hT : 1 ≤ T_log)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (ν₀ : SpinCrossingMeasureOn a (staircaseT T_log))
    (hres : ENNReal.ofReal (spinDelta a) • ((rhoStairR a T_log).map spinSquareMap) ≤ ν₀.ν)
    (_hκ_half : 1 / 2 ≤ κ) {j M : ℕ} (hM : 1 ≤ M)
    {pq : ℕ × ℕ} (hpq : pq ∈ spinShellCells T_log j)
    {μ_X : Measure ↥(staircaseR T_log)} [IsFiniteMeasure μ_X]
    {N_tot : ℕ} (_hN_pos : 1 ≤ N_tot) (hmass : μ_X univ = N_tot)
    (hsupp : μ_X (Subtype.val ⁻¹' spinClosedCell (spinShellH T_log (j + 1)) pq)ᶜ = 0)
    (hfloor : (ENNReal.ofReal ((1 / 16 : ℝ) * (κ * spinDelta a)) •
      ((rhoStairR a T_log).comap Subtype.val)).restrict
        (Subtype.val ⁻¹' spinClosedCell (spinShellH T_log (j + 1)) pq) ≤ μ_X)
    (hW_pt : ∀ r ∈ spinClosedCell (spinShellH T_log (j + 1)) pq,
      32 * ((M : ℝ) + 1) ^ 6 * Real.sqrt ((M : ℝ) + 1) ≤
        (1 / 2 : ℝ) * (spinDelta a * (spinShellH T_log (j + 1)) ^ 2 / 16) * spinW18 a r) :
    let S := spinShellSetup ha4096 hT hκ0 hκ1 ν₀ hres
    let h := spinShellH T_log (j + 1)
    ∃ (κ_i : Type) (_ : Fintype κ_i) (pts : κ_i → ↥(staircaseR T_log)) (d : κ_i → ℕ),
      (∀ i, 1 ≤ d i ∧ pts i ∈ closure (S.Ω (j + 2)) \ S.Ω j ∧
        (pts i).1 ∈ spinClosedCell h pq) ∧
      (∀ P Q : ℝ[X], P.degree ≤ M → Q.degree ≤ M →
        ∫ p : ℝ × ℝ, P.eval p.1 * Q.eval p.2 ∂(∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i).1) =
          ∫ p : ℝ × ℝ, P.eval p.1 * Q.eval p.2 ∂(μ_X.map Subtype.val)) ∧
      (∀ γ : S.Γ,
        ∫⁻ x, ENNReal.ofReal (S.e γ x) ∂(∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i)) ≤
          ENNReal.ofReal (S.C γ) * ∫⁻ x, ENNReal.ofReal (S.e (S.γ' γ) x) ∂μ_X) := by
  intro S h
  have hT0 : 0 < T_log := by linarith only [hT]
  have hh0 : 0 < h := spinShellH_pos hT0 (j + 1)
  have hsub_R : spinClosedCell h pq ⊆ staircaseR T_log :=
    spinClosedCell_subset_staircaseR hT0 (mem_spinShellCells_iff.mp hpq).2 hh0
  let φ : ↥(staircaseR T_log) → ℝ × ℝ := spinCellToBox h pq ∘ Subtype.val
  have hφ_meas : Measurable φ := (continuous_spinCellToBox h pq).measurable.comp measurable_subtype_coe
  let μ_box : Measure (ℝ × ℝ) := μ_X.map φ
  have hfin_box : IsFiniteMeasure μ_box := Measure.isFiniteMeasure_map μ_X φ
  have hsupp_box : μ_box (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply hφ_meas (measurableSet_Icc.prod measurableSet_Icc).compl]
    have hsub : φ ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)ᶜ ⊆
        (Subtype.val ⁻¹' spinClosedCell h pq)ᶜ := by
      intro x hx hC
      exact hx (spinCellToBox_mem_box hh0 pq hC)
    exact measure_mono_null hsub hsupp
  have hN_box : μ_box univ = N_tot := by
    rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, hmass]
  set W0 : ℝ := 32 * ((M : ℝ) + 1) ^ 6 * Real.sqrt ((M : ℝ) + 1)
  have hW0_nn : 0 ≤ W0 := by positivity
  have hfloor_box : ENNReal.ofReal W0 • volume.restrict (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ≤ μ_box := by
    have hcX : IsClosed (staircaseR T_log) := isClosed_staircaseR hT0
    have hembX : MeasurableEmbedding (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) :=
      MeasurableEmbedding.subtype_coe hcX.measurableSet
    refine Measure.le_iff.2 fun A hA => ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hA, Measure.map_apply hφ_meas hA]
    set B : Set (ℝ × ℝ) := A ∩ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    have hBm : MeasurableSet B := hA.inter (measurableSet_Icc.prod measurableSet_Icc)
    have hpreB_sub : spinCellToBox h pq ⁻¹' B ⊆ spinClosedCell h pq := fun r hr => by
      have hr' : spinCellToBox h pq r ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := hr.2
      rw [← spinBoxToCell_spinCellToBox hh0.ne' pq r]
      exact spinBoxToCell_mem_closedCell hh0.le pq hr'
    have hpre_sub : Subtype.val ⁻¹' (spinCellToBox h pq ⁻¹' B) ⊆ φ ⁻¹' A :=
      fun x hx => hx.1
    have hpreB_m : MeasurableSet (spinCellToBox h pq ⁻¹' B) :=
      hBm.preimage (continuous_spinCellToBox h pq).measurable
    have hfl_app := Measure.le_iff.1 hfloor (Subtype.val ⁻¹' (spinCellToBox h pq ⁻¹' B))
      (hpreB_m.preimage measurable_subtype_coe)
    rw [Measure.restrict_apply (hpreB_m.preimage measurable_subtype_coe), smul_apply, smul_eq_mul,
      inter_eq_left.mpr (Set.preimage_mono hpreB_sub), hembX.comap_apply,
      Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hpreB_sub.trans hsub_R)] at hfl_app
    have hW0_eq : ENNReal.ofReal W0 * volume B =
        ENNReal.ofReal (W0 / h ^ 2) * volume (spinCellToBox h pq ⁻¹' B) := by
      have hmap := congrFun (congrArg (fun m : Measure (ℝ × ℝ) => (m : Set (ℝ × ℝ) → ℝ≥0∞))
        (volume_map_spinCellToBox hh0 pq)) B
      rw [Measure.map_apply (continuous_spinCellToBox h pq).measurable hBm, smul_apply, smul_eq_mul] at hmap
      rw [hmap, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hW0_nn (sq_nonneg h)),
        div_mul_cancel₀ _ (pow_ne_zero 2 hh0.ne')]
    have hdens : ENNReal.ofReal (W0 / h ^ 2) * volume (spinCellToBox h pq ⁻¹' B) ≤
        ENNReal.ofReal ((1 / 16 : ℝ) * (κ * spinDelta a)) *
          rhoStairR a T_log (spinCellToBox h pq ⁻¹' B) := by
      rw [← setLIntegral_const (μ := volume) (spinCellToBox h pq ⁻¹' B) (ENNReal.ofReal (W0 / h ^ 2))]
      rw [rhoStairR, withDensity_apply _ hpreB_m, Measure.restrict_restrict hpreB_m,
        inter_eq_left.mpr (hpreB_sub.trans hsub_R), ← lintegral_const_mul _
          (by unfold spinW18; fun_prop : Measurable fun r => ENNReal.ofReal (spinW18 a r))]
      refine setLIntegral_mono' hpreB_m fun r hr => ?_
      have hκδ : 0 ≤ (1 / 16 : ℝ) * (κ * spinDelta a) := by
        have := (spinDelta_pos (by linarith only [ha4096])).le
        positivity
      rw [← ENNReal.ofReal_mul hκδ]
      refine ENNReal.ofReal_le_ofReal ?_
      have hW_r := hW_pt r (hpreB_sub hr)
      rw [div_le_iff₀ (sq_pos_of_pos hh0)]
      have hmul : (1 / 2 : ℝ) * (spinDelta a * h ^ 2 / 16) * spinW18 a r ≤
          ((1 / 16 : ℝ) * (κ * spinDelta a) * spinW18 a r) * h ^ 2 := by
        have hWnn := spinW18_nonneg a r
        have hδnn := (spinDelta_pos (by linarith only [ha4096])).le
        have h1 : (1 / 2 : ℝ) * (spinDelta a * h ^ 2 / 16) * spinW18 a r =
            ((1 / 16 : ℝ) * ((1 / 2 : ℝ) * spinDelta a) * spinW18 a r) * h ^ 2 := by ring
        rw [h1]
        gcongr
      exact hW_r.trans hmul
    exact hW0_eq.trans_le (hdens.trans (hfl_app.trans (measure_mono hpre_sub)))
  obtain ⟨κ_i, _, p_box, d, hp_box, hd_pos, hcheb⟩ :=
    cheb2d_explicit hM hsupp_box hN_box le_rfl hfloor_box
  let pts : κ_i → ↥(staircaseR T_log) := fun i =>
    ⟨spinBoxToCell h pq (p_box i), hsub_R (spinBoxToCell_mem_closedCell hh0.le pq (hp_box i))⟩
  have hpts_spec : ∀ i, 1 ≤ d i ∧ pts i ∈ closure (S.Ω (j + 2)) \ S.Ω j ∧
      (pts i).1 ∈ spinClosedCell h pq := fun i => by
    have hcl := spinClosedCell_closure_spec hT j hpq
    have hmC : (pts i).1 ∈ spinClosedCell h pq :=
      spinBoxToCell_mem_closedCell hh0.le pq (hp_box i)
    have hmem_ω : pts i ∈ closure (S.Ω (j + 2)) \ S.Ω j := by
      have h1 := hcl hmC
      have hΩ2 : S.Ω (j + 2) =
          Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 2)) ×ˢ Iio (spinShellR T_log (j + 2))) :=
        spinΩ_eq ha4096 hT hκ0 hκ1 ν₀ hres (j + 2)
      have hΩ0 : S.Ω j =
          if j = 0 then (∅ : Set ↥(staircaseR T_log))
          else Subtype.val ⁻¹' (Iio (spinShellR T_log j) ×ˢ Iio (spinShellR T_log j)) := rfl
      simpa only [S, spinShellSetup, hΩ2] using h1
    exact ⟨hd_pos i, hmem_ω, hmC⟩
  have hmom_cell : ∀ P Q : ℝ[X], P.degree ≤ M → Q.degree ≤ M →
      ∫ p : ℝ × ℝ, P.eval p.1 * Q.eval p.2 ∂(∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i).1) =
        ∫ p : ℝ × ℝ, P.eval p.1 * Q.eval p.2 ∂(μ_X.map Subtype.val) := by
    intro P Q hP hQ
    let affineL : ℝ[X] := Polynomial.C h * Polynomial.X + Polynomial.C (((pq.1 : ℝ) + 1) * h)
    let affineR : ℝ[X] := Polynomial.C h * Polynomial.X + Polynomial.C (((pq.2 : ℝ) + 1) * h)
    let P' : ℝ[X] := P.comp affineL
    let Q' : ℝ[X] := Q.comp affineR
    have hP'_deg : P'.natDegree ≤ M := by
      refine Polynomial.natDegree_comp_le.trans ?_
      have h1 : P.natDegree ≤ M := Polynomial.natDegree_le_of_degree_le hP
      have h2 : affineL.natDegree ≤ 1 := by dsimp [affineL]; compute_degree!
      calc P.natDegree * affineL.natDegree ≤ M * 1 := Nat.mul_le_mul h1 h2
        _ = M := mul_one M
    have hQ'_deg : Q'.natDegree ≤ M := by
      refine Polynomial.natDegree_comp_le.trans ?_
      have h1 : Q.natDegree ≤ M := Polynomial.natDegree_le_of_degree_le hQ
      have h2 : affineR.natDegree ≤ 1 := by dsimp [affineR]; compute_degree!
      calc Q.natDegree * affineR.natDegree ≤ M * 1 := Nat.mul_le_mul h1 h2
        _ = M := mul_one M
    have hev_PQ : ∀ q : ℝ × ℝ, P'.eval q.1 * Q'.eval q.2 =
        P.eval (spinBoxToCell h pq q).1 * Q.eval (spinBoxToCell h pq q).2 := fun q => by
      dsimp [P', Q', affineL, affineR, spinBoxToCell]
      rw [Polynomial.eval_comp, Polynomial.eval_comp]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      congr 1 <;> (congr 1; ring)
    have hbox_int : ∀ m k : ℕ, m ≤ M → k ≤ M →
        ∫ q : ℝ × ℝ, q.1 ^ m * q.2 ^ k ∂μ_box = ∑ i, (d i : ℝ) * (p_box i).1 ^ m * (p_box i).2 ^ k :=
      fun m k hm hk => hcheb m k hm hk
    have hint_mon : ∀ m k : ℕ, Integrable (fun q : ℝ × ℝ => q.1 ^ m * q.2 ^ k) μ_box := fun m k => by
      have hc : ContinuousOn (fun q : ℝ × ℝ => q.1 ^ m * q.2 ^ k) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
        by fun_prop
      rw [← Measure.restrict_eq_self_of_ae_mem
        (measure_eq_zero_iff_ae_notMem.1 hsupp_box |>.mono fun _ hx => not_not.mp hx)]
      exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hpoly_box : ∫ q : ℝ × ℝ, P'.eval q.1 * Q'.eval q.2 ∂μ_box =
        ∑ i, (d i : ℝ) * P'.eval (p_box i).1 * Q'.eval (p_box i).2 := by
      have hexp : ∀ q : ℝ × ℝ, P'.eval q.1 * Q'.eval q.2 =
          ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
            (P'.coeff m * Q'.coeff k) * (q.1 ^ m * q.2 ^ k) := fun q => by
        have h1 : P'.eval q.1 = ∑ m ∈ Finset.range (M + 1), P'.coeff m * q.1 ^ m := by
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P']
          rw [Polynomial.eval_finsetSum]
          have hsub : Finset.range (P'.natDegree + 1) ⊆ Finset.range (M + 1) :=
            Finset.range_mono (by omega)
          rw [← Finset.sum_subset hsub (fun m _ hm => by
            rw [Finset.mem_range, not_lt] at hm
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp)]
          refine Finset.sum_congr rfl fun m _ => by simp
        have h2 : Q'.eval q.2 = ∑ k ∈ Finset.range (M + 1), Q'.coeff k * q.2 ^ k := by
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow Q']
          rw [Polynomial.eval_finsetSum]
          have hsub : Finset.range (Q'.natDegree + 1) ⊆ Finset.range (M + 1) :=
            Finset.range_mono (by omega)
          rw [← Finset.sum_subset hsub (fun k _ hk => by
            rw [Finset.mem_range, not_lt] at hk
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp)]
          refine Finset.sum_congr rfl fun k _ => by simp
        rw [h1, h2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hexp]
      rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun k _ =>
        (hint_mon m k).const_mul _))]
      calc ∑ m ∈ Finset.range (M + 1), ∫ q : ℝ × ℝ,
              ∑ k ∈ Finset.range (M + 1), (P'.coeff m * Q'.coeff k) * (q.1 ^ m * q.2 ^ k) ∂μ_box
          = ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
              (P'.coeff m * Q'.coeff k) * ∫ q : ℝ × ℝ, q.1 ^ m * q.2 ^ k ∂μ_box := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [integral_finsetSum _ (fun k _ => (hint_mon m k).const_mul _)]
            refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        _ = ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
              (P'.coeff m * Q'.coeff k) * ∑ i, (d i : ℝ) * (p_box i).1 ^ m * (p_box i).2 ^ k := by
            refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk => ?_
            rw [hbox_int m k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
        _ = ∑ i, (d i : ℝ) * ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
              (P'.coeff m * Q'.coeff k) * ((p_box i).1 ^ m * (p_box i).2 ^ k) := by
            simp_rw [Finset.mul_sum]
            conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
              Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i, (d i : ℝ) * P'.eval (p_box i).1 * Q'.eval (p_box i).2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hexp (p_box i), mul_assoc]
    have hσ_eval : ∫ p : ℝ × ℝ, P.eval p.1 * Q.eval p.2 ∂(∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i).1) =
        ∑ i, (d i : ℝ) * P'.eval (p_box i).1 * Q'.eval (p_box i).2 := by
      have hint_d : ∀ i ∈ (Finset.univ : Finset κ_i),
          Integrable (fun p : ℝ × ℝ => P.eval p.1 * Q.eval p.2)
            ((d i : ℝ≥0∞) • Measure.dirac (pts i).1) := fun i _ =>
        (integrable_dirac' (by fun_prop : Continuous fun p : ℝ × ℝ => P.eval p.1 * Q.eval p.2).stronglyMeasurable
          eNorm_lt_top).smul_measure (ENNReal.natCast_ne_top _)
      rw [integral_finsetSum_measure hint_d]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [pts]
      rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul, integral_dirac,
        ← hev_PQ (p_box i), mul_assoc]
    have hμ_eval : ∫ p : ℝ × ℝ, P.eval p.1 * Q.eval p.2 ∂(μ_X.map Subtype.val) =
        ∫ q : ℝ × ℝ, P'.eval q.1 * Q'.eval q.2 ∂μ_box := by
      have hc : Continuous (fun p : ℝ × ℝ => P.eval p.1 * Q.eval p.2) := by fun_prop
      have hc' : Continuous (fun q : ℝ × ℝ => P'.eval q.1 * Q'.eval q.2) := by fun_prop
      have hμR_supp : (μ_X.map Subtype.val) (spinClosedCell h pq)ᶜ = 0 := by
        rw [Measure.map_apply measurable_subtype_coe (measurableSet_spinClosedCell h pq).compl]
        exact hsupp
      have hμR_fin : IsFiniteMeasure (μ_X.map Subtype.val) :=
        Measure.isFiniteMeasure_map μ_X Subtype.val
      have hintR : Integrable (fun p : ℝ × ℝ => P.eval p.1 * Q.eval p.2) (μ_X.map Subtype.val) := by
        rw [← Measure.restrict_eq_self_of_ae_mem
          (measure_eq_zero_iff_ae_notMem.1 hμR_supp |>.mono fun _ hx => not_not.mp hx)]
        exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hint_box : Integrable (fun q : ℝ × ℝ => P'.eval q.1 * Q'.eval q.2) μ_box := by
        rw [← Measure.restrict_eq_self_of_ae_mem
          (measure_eq_zero_iff_ae_notMem.1 hsupp_box |>.mono fun _ hx => not_not.mp hx)]
        exact hc'.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [integral_map measurable_subtype_coe.aemeasurable hc.aestronglyMeasurable,
        show μ_box = μ_X.map φ from rfl,
        integral_map hφ_meas.aemeasurable hc'.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp [φ]
      rw [hev_PQ, spinBoxToCell_spinCellToBox hh0.ne']
    rw [hσ_eval, hμ_eval, hpoly_box]
  have hmass_eq : (∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i)) univ = μ_X univ := by
    have h0 := hmom_cell 1 1 (by simp) (by simp)
    simp only [Polynomial.eval_one, one_mul, integral_const] at h0
    have hσ_fin : IsFiniteMeasure (∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i).1) := by
      have : ∀ i, IsFiniteMeasure ((d i : ℝ≥0∞) • Measure.dirac (pts i).1) := fun i => ⟨by simp⟩
      infer_instance
    have hμR_fin : IsFiniteMeasure (μ_X.map Subtype.val) := Measure.isFiniteMeasure_map μ_X Subtype.val
    have h_eq : (∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i).1) univ = (μ_X.map Subtype.val) univ := by
      rw [← ENNReal.ofReal_toReal (@measure_ne_top _ _ _ hσ_fin univ),
        ← ENNReal.ofReal_toReal (@measure_ne_top _ _ _ hμR_fin univ)]
      congr 1
      simpa [Measure.real, smul_eq_mul] using h0
    have h_lhs : (∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i)) univ =
        (∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i).1) univ := by
      simp only [spin_finset_sum_measure_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply, mul_one]
    have h_rhs : (μ_X.map Subtype.val) univ = μ_X univ := by
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
    rw [h_lhs, h_eq, h_rhs]
  have hcomp_cell : ∀ γ : S.Γ,
      ∫⁻ x, ENNReal.ofReal (S.e γ x) ∂(∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i)) ≤
        ENNReal.ofReal (S.C γ) * ∫⁻ x, ENNReal.ofReal (S.e (S.γ' γ) x) ∂μ_X := fun γ => by
    let p0 : ℝ × ℝ := ((pq.1 : ℝ) * h, (pq.2 : ℝ) * h)
    let e0 : ℝ := Real.exp (-π * (γ.1.1 * p0.1 ^ 2 + γ.1.2 * p0.2 ^ 2))
    have he_le_e0 : ∀ i : κ_i, ENNReal.ofReal (S.e γ (pts i)) ≤ ENNReal.ofReal e0 := fun i => by
      have hmC := (hpts_spec i).2.2
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have h1 : p0.1 ^ 2 ≤ (pts i).1.1 ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hh0.le) hmC.1.1 2
      have h2 : p0.2 ^ 2 ≤ (pts i).1.2 ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hh0.le) hmC.2.1 2
      change -π * (γ.1.1 * (pts i).1.1 ^ 2 + γ.1.2 * (pts i).1.2 ^ 2) ≤
        -π * (γ.1.1 * p0.1 ^ 2 + γ.1.2 * p0.2 ^ 2)
      have hm1 := mul_le_mul_of_nonneg_left h1 (mul_pos Real.pi_pos γ.2.1).le
      have hm2 := mul_le_mul_of_nonneg_left h2 (mul_pos Real.pi_pos γ.2.2).le
      linarith
    have hh1 : h ≤ 1 := spinShellH_le_one hT (j + 1)
    have he0_le_C : ∀ x ∈ Subtype.val ⁻¹' spinClosedCell h pq,
        ENNReal.ofReal e0 ≤ ENNReal.ofReal (S.C γ) * ENNReal.ofReal (S.e (S.γ' γ) x) := fun x hx => by
      rw [← ENNReal.ofReal_mul (S.C_nonneg γ)]
      refine ENNReal.ofReal_le_ofReal ?_
      change Real.exp (-π * (γ.1.1 * p0.1 ^ 2 + γ.1.2 * p0.2 ^ 2)) ≤
        Real.exp (4 * π * (γ.1.1 + γ.1.2)) *
          Real.exp (-π * ((γ.1.1 / 2) * x.1.1 ^ 2 + (γ.1.2 / 2) * x.1.2 ^ 2))
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hx1_le : x.1.1 ≤ p0.1 + 2 := by
        dsimp [p0]; linarith [hx.1.2, hh1]
      have hx2_le : x.1.2 ≤ p0.2 + 2 := by
        dsimp [p0]; linarith [hx.2.2, hh1]
      have hx1_sq : x.1.1 ^ 2 / 2 ≤ p0.1 ^ 2 + 4 := by
        have hp0nn : 0 ≤ p0.1 := mul_nonneg (Nat.cast_nonneg _) hh0.le
        have hx1nn : 0 ≤ x.1.1 := le_trans hp0nn hx.1.1
        nlinarith [sq_nonneg (p0.1 - 2)]
      have hx2_sq : x.1.2 ^ 2 / 2 ≤ p0.2 ^ 2 + 4 := by
        have hp0nn : 0 ≤ p0.2 := mul_nonneg (Nat.cast_nonneg _) hh0.le
        have hx2nn : 0 ≤ x.1.2 := le_trans hp0nn hx.2.1
        nlinarith [sq_nonneg (p0.2 - 2)]
      have hm1 := mul_le_mul_of_nonneg_left hx1_sq (mul_pos Real.pi_pos γ.2.1).le
      have hm2 := mul_le_mul_of_nonneg_left hx2_sq (mul_pos Real.pi_pos γ.2.2).le
      linarith
    have hL : ∫⁻ x, ENNReal.ofReal (S.e γ x) ∂(∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i)) ≤
        ENNReal.ofReal e0 * (∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i)) univ := by
      calc ∫⁻ x, ENNReal.ofReal (S.e γ x) ∂(∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i))
          = ∑ i, (d i : ℝ≥0∞) * ENNReal.ofReal (S.e γ (pts i)) := by
            rw [lintegral_finsetSum_measure]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [lintegral_smul_measure, smul_eq_mul,
              lintegral_dirac' (pts i) (show Measurable fun a => ENNReal.ofReal (S.e γ a) from
                ENNReal.measurable_ofReal.comp (S.e_cont γ).measurable)]
        _ ≤ ∑ i, (d i : ℝ≥0∞) * ENNReal.ofReal e0 := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (he_le_e0 i)
        _ = ENNReal.ofReal e0 * (∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i)) univ := by
            rw [← Finset.sum_mul, spin_finset_sum_measure_apply]
            simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
              mem_univ, indicator_of_mem, Pi.one_apply, mul_one, mul_comm]
    have hR : ENNReal.ofReal e0 * μ_X univ ≤
        ENNReal.ofReal (S.C γ) * ∫⁻ x, ENNReal.ofReal (S.e (S.γ' γ) x) ∂μ_X := by
      have hae : ∀ᵐ x ∂μ_X, x ∈ Subtype.val ⁻¹' spinClosedCell h pq :=
        measure_eq_zero_iff_ae_notMem.1 hsupp |>.mono fun _ hx => not_not.mp hx
      calc ENNReal.ofReal e0 * μ_X univ
          = ∫⁻ _x, ENNReal.ofReal e0 ∂μ_X := (lintegral_const _).symm
        _ ≤ ∫⁻ x, ENNReal.ofReal (S.C γ) * ENNReal.ofReal (S.e (S.γ' γ) x) ∂μ_X :=
            lintegral_mono_ae (hae.mono he0_le_C)
        _ = ENNReal.ofReal (S.C γ) * ∫⁻ x, ENNReal.ofReal (S.e (S.γ' γ) x) ∂μ_X :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (S.e_cont (S.γ' γ)).measurable)
    calc ∫⁻ x, ENNReal.ofReal (S.e γ x) ∂(∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i))
        ≤ ENNReal.ofReal e0 * (∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i)) univ := hL
      _ = ENNReal.ofReal e0 * μ_X univ := by rw [hmass_eq]
      _ ≤ ENNReal.ofReal (S.C γ) * ∫⁻ x, ENNReal.ofReal (S.e (S.γ' γ) x) ∂μ_X := hR
  exact ⟨κ_i, inferInstance, pts, d, hpts_spec, hmom_cell, hcomp_cell⟩


/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.staircaseR_q0_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.staircaseR_q0_disjoint

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinΩ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinΩ_eq

/-- info: 'FormalResearch.ModularBootstrap.Spin.sigmaFinite_spinShellSetup_nu0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.sigmaFinite_spinShellSetup_nu0

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinShellSetup_box_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinShellSetup_box_lt_top

/-- info: 'FormalResearch.ModularBootstrap.Spin.spin_cell_moment_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spin_cell_moment_match

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinBoxToCell_spinCellToBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinBoxToCell_spinCellToBox

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinCellToBox_spinBoxToCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinCellToBox_spinBoxToCell

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinBoxToCell_mem_closedCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinBoxToCell_mem_closedCell

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinCellToBox_mem_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinCellToBox_mem_box

end FormalResearch.ModularBootstrap.Spin
