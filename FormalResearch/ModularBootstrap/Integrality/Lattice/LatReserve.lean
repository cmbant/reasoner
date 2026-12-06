module

public import FormalResearch.ModularBootstrap.Integrality.Lattice.ReserveFloor
public import FormalResearch.ModularBootstrap.Spin.SpinD2Reserve
public import FormalResearch.ModularBootstrap.Spin.SpinZRefCrossing
public import FormalResearch.ModularBootstrap.Spin.SpinZAssembly
public import FormalResearch.ModularBootstrap.Spin.SpinDAssembly
public import FormalResearch.ModularBootstrap.Spin.SpinIntObstruction

/-!
# INT-6: Proposition INT-5 (`int:lat-reserve`) and Theorem INT-6 (`int:int-spin`) from slack `spinnotes:L8`

Paper references:
- `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Theorem L.8 (`spinnotes:L8`, slack
  assertion `Φ_vac ≥ -a^{-42}` for normalized `M[Φ] = 1`).
- `CFT/modular_bootstrap/paper/integrality_lattice.tex`, Proposition INT-5 (`int:lat-reserve`,
  `int:lat-res-eq`) and Theorem INT-6 (`int:int-spin`, `int:int-spin-eq`).
- `CFT/modular_bootstrap/paper/dual_spectrum_limit.tex`, Theorem LP-R (`dsl:reserve`).

## Main contents

1. **Named slack input (`spinnotes:L8`) and implication to `SpinZLowerBound`**:
   - `spinZMass a Φ := ∫ p, |spinEvalT Φ p| ∂(muPlus a)` (`M[Φ]`, `spinnotes:L0b`(1), `eq:L0b`).
   - `spinZGapThr c ε := xiBar * (c - 1) + (Aopt - ε) * (c - 1)^(1/3)` (`T_ε`, `spinnotes:L8`).
   - `SpinZSlackL8 : Prop`: exact paper slack assertion of `spinnotes:L8` (proved from the two enclosure
     structures `SpinZAuxEnclosure`, `SpinZEnclosures` in `Spin/SpinZL8Final`; here it is a hypothesis).
   - `spinZLowerBound_of_slackL8`: proves `SpinZSlackL8 → SpinZLowerBound` unconditionally from
     master (`spinDM`, `spinZ_L0b_part1`, `rhoV_pos`), using the radial majorant `Φ_h` to rule out
     the `M[Φ] = 0` case without needing `eq:L17`.

2. **Proposition INT-5 (`int:lat-reserve`, `int:lat-res-eq`)**:
   - Proves swap invariance of `nuV a`, `narainB a`, `narainBeff a`, and `muPlus a`.
   - Proves diagonal Laplace integrability of `muPlus a` for all `β > 0` (`integrable_exp_muPlus`,
     directly from `integrable_exp_muRef`; the paper's `Φ_h` + `sd:M`(c) + `L.0b`(1) route is also
     available on master).
   - Proves `int5_lat_reserve` from `SpinZSlackL8` and `dslReserve`: produces a swap-invariant
     `SpinCrossingMeasureOn a (integerSpinCone T_ε)` satisfying
     `ENNReal.ofReal (a ^ (-42 : ℝ)) • (muPlus a).restrict (integerSpinCone T_ε) ≤ meas0.ν`
     and the exact majorant budget `∫ hMaj a β₀ (t_L + t_R) dmeas0.ν = dualC0 a β₀` (`sd:P`).

3. **Theorem INT-6 (`int:int-spin`, `int:int-spin-eq`) conditional only on `SpinZSlackL8`** (so, by
   `Spin/SpinZL8Corollaries`, only on the two enclosure structures):
   - `xiBar_gt_one_fortieth` (`1 / 40 < xiBar`, ensuring `T_ε ≥ (3 / 10) a` for large `c`).
   - `int6_exists_int_spectrum` and `int6_exists_swap_int_spectrum`: existence of integer-spin,
     integer-degeneracy `PSL(2, ℤ)` crossing spectra on `Ω_0^ℤ(T_ε)` (unrestricted and
     swap-invariant), via `int5_lat_reserve` + `int6_conditional_virasoro_muPlus` /
     `int6_conditional_virasoro_swap_muPlus`.
   - `int6_int_spin` and `int6_int_spin_tendsto`: full Theorem INT-6 (`int:int-spin-eq`) on both
     `Ω_0^ℤ` and the unitarity cone `Ω_u = Ω_{-1/2}^ℤ` (and in fact any `Ω_{-η}^ℤ`, `η ≥ 0`),
     both unrestricted and swap-invariant, with upper bound (`int:hierarchy` + `spinS4`), asymptotic
     `o(c'^{1/3})` limit, and attainment via `int_obstr_b` and `int_obstr_b_sym`.
   - `int6_airy_quadrature_tower`: existence of sequences along any `c_j → ∞` realizing `GapCondition`
     with swap-invariant integer-counting spectra on `Ω_0^ℤ(τ_j)`, and `SigmaConclusion` via `spinDR`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Real ENNReal FourierTransform RealInnerProductSpace

namespace FormalResearch.ModularBootstrap.Integrality.Lattice

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.LP
open FormalResearch.ModularBootstrap.Integrality
open FormalResearch.ModularBootstrap.Spin
open FormalResearch.ModularBootstrap.Spin.SpinZ
open FormalResearch.ModularBootstrap.Upper.Rigidity

/-! ### Section 1: Named slack input (`spinnotes:L8`) and implication to `SpinZLowerBound` -/

/-- Cardy-weighted lattice `L^1` norm `M[Φ] = ∫_{Ω_0^ℤ} |Φ| d(ν_V + B_eff)` (`spinnotes:L0b`(1),
`eq:L0b`). -/
noncomputable def spinZMass (a : ℝ) (Φ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, |Spin.spinEvalT Φ p| ∂(Spin.SpinZ.muPlus a)

/-- Airy-order gap threshold `T_ε(c) = ξ̄ (c - 1) + (A_opt - ε) (c - 1)^{1/3}` (`spinnotes:L8`,
`int:lat-reserve`). -/
noncomputable def spinZGapThr (c ε : ℝ) : ℝ :=
  xiBar * (c - 1) + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3)

/-- **Named input (`spinnotes:L8`, slack assertion)**: for every fixed `ε > 0` there exists `c₀(ε)`
such that for all `c ≥ c₀(ε)` (with `a = (c - 1) / 12` and
`T_ε = ξ̄ (c - 1) + (A_opt - ε) (c - 1)^{1/3}`), there is no swap-symmetric
`Φ ∈ \overline{\mathcal A}_{\rm spin}` (`SpinTestClass a`, which carries `IsD4Invariant`) with
`M[Φ] = 1`, `Φ ≥ 0` on `Ω_0^ℤ(T_ε)`, and `Φ_vac ≥ -a^{-42}`.

SPIN-Z Part L statement, analogous to `SpinZLowerBound`; as proved in `spinZLowerBound_of_slackL8`
below, `SpinZSlackL8` implies `SpinZLowerBound`. `SpinZSlackL8` is proved from the enclosure structures
`SpinZAuxEnclosure` and `SpinZEnclosures` in `Spin/SpinZL8Final` (`spinZSlackL8_of_enclosures`). -/
def SpinZSlackL8 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
    let a := (c - 1) / 12
    let Tε := spinZGapThr c ε
    ¬ ∃ Φ : ℝ × ℝ → ℝ,
      Spin.SpinTestClass a Φ ∧
      spinZMass a Φ = 1 ∧
      (∀ p ∈ Spin.integerSpinCone Tε, 0 ≤ Spin.spinEvalT Φ p) ∧
      -(a ^ (-42 : ℝ)) ≤ Spin.spinPhiVac a Φ

lemma spinZGapThr_eq_TStar_sub (c ε : ℝ) :
    spinZGapThr c ε = TStar (c - 1) - ε * (c - 1) ^ ((1 : ℝ) / 3) := by
  unfold spinZGapThr TStar
  ring

lemma add_spinZGapThr_eq (c ε : ℝ) :
    (c - 1) / 12 + spinZGapThr c ε =
      (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) := by
  unfold spinZGapThr
  have hinv : 1 / lambdaV = xiBar + 1 / 12 := by rw [xiBar_eq_inv_lambdaV_sub]; ring
  have hlamb : (c - 1) / lambdaV = (c - 1) * (xiBar + 1 / 12) := by
    rw [div_eq_mul_one_div, hinv]
  rw [hlamb]; ring

/-- `SpinTestClass a` is closed under scalar multiplication. -/
lemma spinTestClass_smul {a : ℝ} (r : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : Spin.SpinTestClass a f) : Spin.SpinTestClass a (r • f) := by
  have hfo : 𝓕 (Spin.spinToEuc (r • f)) = -(Spin.spinToEuc (r • f)) := by
    have heq : Spin.spinToEuc (r • f) = (r : ℂ) • Spin.spinToEuc f := by
      ext v; simp [Spin.spinToEuc]
    rw [heq]
    ext w
    simp only [Real.fourier_eq, Pi.smul_apply, Pi.neg_apply]
    simp_rw [smul_comm _ (r : ℂ)]
    rw [integral_smul (r : ℂ), ← Real.fourier_eq, hf.fourier_odd]
    simp
  have hint_M2 : Integrable (fun p : ℝ × ℝ => |(r • f) p| * Spin.spinV1 a p.1 * Spin.spinV1 a p.2) := by
    refine (hf.int_M2.const_mul |r|).congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    ring
  exact ⟨continuous_const.mul hf.cont, hf.int.const_mul r,
    ⟨fun x y => by simp [hf.d4_inv.1],
     fun x y => by simp [hf.d4_inv.2.1],
     fun x y => by simp [hf.d4_inv.2.2]⟩,
    hfo, hint_M2⟩

/-- `SpinTestClass a` is closed under addition (for `a ≥ 2`). -/
lemma spinTestClass_add {a : ℝ} (ha : 2 ≤ a) {f g : ℝ × ℝ → ℝ}
    (hf : Spin.SpinTestClass a f) (hg : Spin.SpinTestClass a g) :
    Spin.SpinTestClass a (f + g) := by
  have hneg : Spin.SpinTestClass a ((-1 : ℝ) • g) := spinTestClass_smul (-1) hg
  have hsub := Spin.SpinZ.spinTestClass_sub ha hf hneg
  have heq : f - (-1 : ℝ) • g = f + g := by ext p; simp
  rwa [heq] at hsub

lemma spinPhiVac_smul (a r : ℝ) (f : ℝ × ℝ → ℝ) :
    Spin.spinPhiVac a (r • f) = r * Spin.spinPhiVac a f := by
  unfold Spin.spinPhiVac
  have hpt : ∀ p : ℝ × ℝ, (r • f) p * Spin.spinV1 a p.1 * Spin.spinV1 a p.2 =
      r * (f p * Spin.spinV1 a p.1 * Spin.spinV1 a p.2) := fun p => by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hpt]
  rw [integral_const_mul]
  ring

lemma spinPhiVac_add {a : ℝ} (ha : 2 ≤ a) {f g : ℝ × ℝ → ℝ}
    (hf : Spin.SpinTestClass a f) (hg : Spin.SpinTestClass a g) :
    Spin.spinPhiVac a (f + g) = Spin.spinPhiVac a f + Spin.spinPhiVac a g := by
  unfold Spin.spinPhiVac
  have hpt : ∀ p : ℝ × ℝ, (f + g) p * Spin.spinV1 a p.1 * Spin.spinV1 a p.2 =
      f p * Spin.spinV1 a p.1 * Spin.spinV1 a p.2 +
      g p * Spin.spinV1 a p.1 * Spin.spinV1 a p.2 := fun p => by
    simp only [Pi.add_apply]; ring
  simp_rw [hpt]
  rw [integral_add (hf.int_vac ha) (hg.int_vac ha)]
  ring

lemma spinZMass_nonneg (a : ℝ) (Φ : ℝ × ℝ → ℝ) : 0 ≤ spinZMass a Φ :=
  integral_nonneg fun _ => abs_nonneg _

lemma spinZMass_smul (a r : ℝ) (Φ : ℝ × ℝ → ℝ) :
    spinZMass a (r • Φ) = |r| * spinZMass a Φ := by
  unfold spinZMass Spin.spinEvalT
  have hpt : ∀ p : ℝ × ℝ, |(r • Φ) (Real.sqrt (2 * p.1), Real.sqrt (2 * p.2))| =
      |r| * |Φ (Real.sqrt (2 * p.1), Real.sqrt (2 * p.2))| := fun p => by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  simp_rw [hpt]
  exact integral_const_mul |r| _

/-- If `Φ ∈ SpinTestClass a` (`a ≥ 2`) has `M[Φ] = 0`, then `spinEvalT Φ` vanishes pointwise on the
entire integer-spin cone `Ω_0^ℤ = integerSpinCone 0`. -/
lemma spinEvalT_eq_zero_on_integerSpinCone_of_spinZMass_eq_zero {a : ℝ} (ha : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : Spin.SpinTestClass a Φ) (hM : spinZMass a Φ = 0) :
    ∀ p ∈ Spin.integerSpinCone 0, Spin.spinEvalT Φ p = 0 := by
  obtain ⟨_, _, hL0b⟩ := Spin.SpinZ.spinZ_L0b_part1 ha
  obtain ⟨_, hΦ_abs_int, _⟩ := hL0b hΦ
  have hEval_cont : Continuous (Spin.spinEvalT Φ) := by
    unfold Spin.spinEvalT
    exact hΦ.cont.comp ((Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).prodMk
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_snd)))
  have hlint_muPlus : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |Spin.spinEvalT Φ p| ∂(Spin.SpinZ.muPlus a) = 0 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hΦ_abs_int (Eventually.of_forall fun _ => abs_nonneg _)]
    change ENNReal.ofReal (spinZMass a Φ) = 0
    rw [hM, ENNReal.ofReal_zero]
  have hlint_nuV : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |Spin.spinEvalT Φ p| ∂(Spin.SpinZ.nuV a) = 0 :=
    le_antisymm
      ((lintegral_mono' (Measure.le_add_right (le_rfl : nuV a ≤ nuV a)) le_rfl).trans_eq hlint_muPlus)
      zero_le
  rw [Spin.SpinZ.lintegral_nuV a (f := fun p => ENNReal.ofReal |Spin.spinEvalT Φ p|)
    (ENNReal.measurable_ofReal.comp hEval_cont.abs.measurable)] at hlint_nuV
  have hslice_zero : ∀ J : ℤ, ∀ E : ℝ, |(J : ℝ)| ≤ E →
      Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J E) = 0 := by
    intro J
    have hJ : ∫⁻ E in Ioi |(J : ℝ)|,
        ENNReal.ofReal |Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J E)| *
          ENNReal.ofReal (Spin.SpinZ.rhoV a E J) = 0 :=
      (tsum_eq_zero_iff.mp hlint_nuV) J
    have hae : ∀ᵐ E ∂(volume.restrict (Ioi |(J : ℝ)|)),
        ENNReal.ofReal |Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J E)| *
          ENNReal.ofReal (Spin.SpinZ.rhoV a E J) = 0 := by
      refine (lintegral_eq_zero_iff ?_).mp hJ
      exact (ENNReal.measurable_ofReal.comp
        (hEval_cont.abs.measurable.comp (Spin.SpinZ.measurable_sliceMap J))).mul
        (ENNReal.measurable_ofReal.comp (Spin.SpinZ.measurable_rhoV a J))
    have hae_eval : ∀ᵐ E ∂(volume.restrict (Ioi |(J : ℝ)|)),
        Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J E) = 0 := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with E hE0 hEgt
      have hρ : 0 < Spin.SpinZ.rhoV a E J := Spin.SpinZ.rhoV_pos ha hEgt
      have hmul : ENNReal.ofReal (|Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J E)| *
          Spin.SpinZ.rhoV a E J) = 0 := by
        rw [ENNReal.ofReal_mul (abs_nonneg _)]; exact hE0
      have hle0 : |Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J E)| * Spin.SpinZ.rhoV a E J ≤ 0 :=
        ENNReal.ofReal_eq_zero.mp hmul
      have habs0 : |Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J E)| = 0 := by
        nlinarith [abs_nonneg (Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J E)), hρ]
      exact abs_eq_zero.mp habs0
    have hcontJ : Continuous (fun E : ℝ => Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J E)) :=
      hEval_cont.comp (by unfold Spin.SpinZ.sliceMap; fun_prop)
    have hopen : ∀ E ∈ Ioi |(J : ℝ)|, Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J E) = 0 := by
      intro E hE
      by_contra hne
      have hpos : 0 < |Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J E)| := abs_pos.mpr hne
      have hnhds : ∀ᶠ x in 𝓝 E, Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J x) ≠ 0 :=
        hcontJ.continuousAt.eventually_ne hne
      have hopen_set : IsOpen (Ioi |(J : ℝ)| ∩ {x : ℝ | Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J x) ≠ 0}) :=
        isOpen_Ioi.inter (isOpen_ne_fun hcontJ continuous_const)
      have hmem : E ∈ Ioi |(J : ℝ)| ∩ {x : ℝ | Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J x) ≠ 0} :=
        ⟨hE, hne⟩
      have hvol_pos : 0 < volume (Ioi |(J : ℝ)| ∩ {x : ℝ | Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J x) ≠ 0}) :=
        hopen_set.measure_pos volume ⟨E, hmem⟩
      have hvol_zero : volume (Ioi |(J : ℝ)| ∩ {x : ℝ | Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J x) ≠ 0}) = 0 := by
        have h1 : volume.restrict (Ioi |(J : ℝ)|) {x : ℝ | Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J x) ≠ 0} = 0 :=
          ae_iff.mp hae_eval
        rw [Measure.restrict_apply (isOpen_ne_fun hcontJ continuous_const).measurableSet, inter_comm] at h1
        exact h1
      exact hvol_pos.ne' hvol_zero
    intro E hE
    have hcl : E ∈ closure (Ioi |(J : ℝ)|) := by
      rw [closure_Ioi]; exact hE
    have hclosed_zero : IsClosed {x : ℝ | Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J x) = 0} :=
      isClosed_eq hcontJ continuous_const
    exact closure_minimal
      (show Ioi |(J : ℝ)| ⊆ {x : ℝ | Spin.spinEvalT Φ (Spin.SpinZ.sliceMap J x) = 0} from hopen)
      hclosed_zero hcl
  rintro p ⟨⟨hp1, hp2, _⟩, J, hJ⟩
  have hEJ : |(J : ℝ)| ≤ p.1 + p.2 := by
    rw [abs_le]; constructor <;> linarith
  have hpeq : Spin.SpinZ.sliceMap J (p.1 + p.2) = p := by
    unfold Spin.SpinZ.sliceMap
    ext <;> dsimp <;> linarith
  rw [← hpeq]
  exact hslice_zero J (p.1 + p.2) hEJ

lemma t0_half_lt_one : Duality.t0 (1 / 2 : ℝ) < 1 := by
  unfold Duality.t0
  have hlog4 : Real.log 4 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hpi : 3 < π := Real.pi_gt_three
  have hdiv : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
  rw [hdiv]
  rw [div_lt_one (by positivity)]
  nlinarith

/-- The radial majorant `Ψ₀ = spinRadialLift (hMaj a (1/2))` at `a ≥ 2` lies in `SpinTestClass a`,
is strictly positive on `Ω_0^ℤ(1)`, and has strictly positive lattice mass `M[Ψ₀] > 0`. -/
lemma radialMaj_half_spinZMass_pos {a : ℝ} (ha : 2 ≤ a) :
    let Ψ₀ := Spin.spinRadialLift (Duality.hMaj a (1 / 2))
    Spin.SpinTestClass a Ψ₀ ∧
    (∀ p ∈ Spin.integerSpinCone 1, 0 < Spin.spinEvalT Ψ₀ p) ∧
    0 < spinZMass a Ψ₀ := by
  intro Ψ₀
  obtain ⟨hDMa, _, _⟩ := Spin.spinDM ha
  obtain ⟨hJ, _, _, _, hw⟩ := hDMa (T₀ := 1) (β₀ := 1 / 2) one_pos (by norm_num) le_rfl t0_half_lt_one.le
  have hTC : Spin.SpinTestClass a Ψ₀ := hJ.base
  have hpos_cone : ∀ p ∈ Spin.integerSpinCone 1, 0 < Spin.spinEvalT Ψ₀ p := by
    rintro p ⟨⟨hp1, hp2, hsum⟩, _⟩
    rw [Spin.spinEvalT_radialLift _ hp1 hp2]
    exact lt_of_lt_of_le (hw p.1 p.2 hsum).1 (hw p.1 p.2 hsum).2
  have hMpos : 0 < spinZMass a Ψ₀ := by
    by_contra hle
    have hM0 : spinZMass a Ψ₀ = 0 := le_antisymm (not_lt.mp hle) (spinZMass_nonneg a Ψ₀)
    have hzero := spinEvalT_eq_zero_on_integerSpinCone_of_spinZMass_eq_zero ha hTC hM0
    have hmem1 : ((1 : ℝ), (0 : ℝ)) ∈ Spin.integerSpinCone 1 :=
      ⟨⟨by norm_num, le_rfl, by norm_num⟩, 1, by norm_num⟩
    have hmem0 : ((1 : ℝ), (0 : ℝ)) ∈ Spin.integerSpinCone 0 :=
      ⟨⟨by norm_num, le_rfl, by norm_num⟩, 1, by norm_num⟩
    have hgt := hpos_cone (1, 0) hmem1
    have heq := hzero (1, 0) hmem0
    linarith
  exact ⟨hTC, hpos_cone, hMpos⟩

/-- Pointwise consequence of the `spinnotes:L8` slack exclusion at `(a, T)` (`a ≥ 2`, `1 ≤ T`):
any `Φ ∈ SpinTestClass a` with `M[Φ] = 0` automatically has `Φ_vac = 0`.
(Uses the radial majorant `Φ_h` at `β₀ = 1/2`, without invoking `eq:L17`.) -/
lemma spinPhiVac_eq_zero_of_spinZMass_eq_zero_of_slack {a T : ℝ} (ha : 2 ≤ a) (hT1 : 1 ≤ T)
    (hNoSlack : ¬ ∃ Φ : ℝ × ℝ → ℝ,
      Spin.SpinTestClass a Φ ∧
      spinZMass a Φ = 1 ∧
      (∀ p ∈ Spin.integerSpinCone T, 0 ≤ Spin.spinEvalT Φ p) ∧
      -(a ^ (-42 : ℝ)) ≤ Spin.spinPhiVac a Φ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : Spin.SpinTestClass a Φ) (hM : spinZMass a Φ = 0) :
    Spin.spinPhiVac a Φ = 0 := by
  have hpos_imp_false : ∀ Ψ : ℝ × ℝ → ℝ,
      Spin.SpinTestClass a Ψ → spinZMass a Ψ = 0 → 0 < Spin.spinPhiVac a Ψ → False := by
    intro Ψ hΨ hMΨ hvacΨ
    obtain ⟨hΨ0_TC, hΨ0_pos, hM0_pos⟩ := radialMaj_half_spinZMass_pos ha
    set Ψ₀ := Spin.spinRadialLift (Duality.hMaj a (1 / 2))
    set M₀ := spinZMass a Ψ₀
    set lam := (M₀⁻¹ * |Spin.spinPhiVac a Ψ₀| + 1) / Spin.spinPhiVac a Ψ
    set Ξ := M₀⁻¹ • Ψ₀ + lam • Ψ
    have hΞ_TC : Spin.SpinTestClass a Ξ :=
      spinTestClass_add ha (spinTestClass_smul M₀⁻¹ hΨ0_TC) (spinTestClass_smul lam hΨ)
    have hΨ_zero := spinEvalT_eq_zero_on_integerSpinCone_of_spinZMass_eq_zero ha hΨ hMΨ
    have hΞ_eval_cone : ∀ p ∈ Spin.integerSpinCone 0,
        Spin.spinEvalT Ξ p = M₀⁻¹ * Spin.spinEvalT Ψ₀ p := by
      intro p hp
      change M₀⁻¹ * Spin.spinEvalT Ψ₀ p + lam * Spin.spinEvalT Ψ p = M₀⁻¹ * Spin.spinEvalT Ψ₀ p
      rw [hΨ_zero p hp, mul_zero, add_zero]
    have hΞ_mass : spinZMass a Ξ = 1 := by
      unfold spinZMass
      have hae : ∀ᵐ p ∂(Spin.SpinZ.muPlus a), p ∈ Spin.integerSpinCone 0 := by
        rw [← Spin.SpinZ.narOmega_eq_integerSpinCone_zero]
        have : ∀ᵐ p ∂(Spin.SpinZ.muPlus a), p ∉ Spin.SpinZ.narOmegaᶜ :=
          measure_eq_zero_iff_ae_notMem.mp (Spin.SpinZ.muPlus_omega a)
        filter_upwards [this] with p hp using not_not.mp hp
      have hcongr : ∫ p : ℝ × ℝ, |Spin.spinEvalT Ξ p| ∂(Spin.SpinZ.muPlus a) =
          ∫ p : ℝ × ℝ, |M₀⁻¹ * Spin.spinEvalT Ψ₀ p| ∂(Spin.SpinZ.muPlus a) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with p hp
        rw [hΞ_eval_cone p hp]
      rw [hcongr]
      have hmul : (fun p : ℝ × ℝ => |M₀⁻¹ * Spin.spinEvalT Ψ₀ p|) =
          fun p => M₀⁻¹ * |Spin.spinEvalT Ψ₀ p| := by
        ext p; rw [abs_mul, abs_of_pos (inv_pos.mpr hM0_pos)]
      rw [hmul, integral_const_mul]
      exact inv_mul_cancel₀ hM0_pos.ne'
    have hΞ_nn : ∀ p ∈ Spin.integerSpinCone T, 0 ≤ Spin.spinEvalT Ξ p := by
      intro p hp
      have hp1 : p ∈ Spin.integerSpinCone 1 :=
        ⟨⟨hp.1.1, hp.1.2.1, hT1.trans hp.1.2.2⟩, hp.2⟩
      have hp0 : p ∈ Spin.integerSpinCone 0 :=
        ⟨⟨hp.1.1, hp.1.2.1, by linarith [hp.1.2.2]⟩, hp.2⟩
      rw [hΞ_eval_cone p hp0]
      exact mul_nonneg (inv_pos.mpr hM0_pos).le (hΨ0_pos p hp1).le
    have hΞ_vac : -(a ^ (-42 : ℝ)) ≤ Spin.spinPhiVac a Ξ := by
      have h1 : Spin.spinPhiVac a Ξ =
          M₀⁻¹ * Spin.spinPhiVac a Ψ₀ + lam * Spin.spinPhiVac a Ψ := by
        dsimp only [Ξ]
        rw [spinPhiVac_add ha (spinTestClass_smul M₀⁻¹ hΨ0_TC) (spinTestClass_smul lam hΨ),
          spinPhiVac_smul, spinPhiVac_smul]
      have h2 : lam * Spin.spinPhiVac a Ψ = M₀⁻¹ * |Spin.spinPhiVac a Ψ₀| + 1 :=
        div_mul_cancel₀ _ hvacΨ.ne'
      have h3 : 0 ≤ M₀⁻¹ * (Spin.spinPhiVac a Ψ₀ + |Spin.spinPhiVac a Ψ₀|) :=
        mul_nonneg (inv_pos.mpr hM0_pos).le (by linarith [neg_le_abs (Spin.spinPhiVac a Ψ₀)])
      have hpow : 0 ≤ a ^ (-42 : ℝ) := Real.rpow_nonneg (by linarith) _
      linarith
    exact hNoSlack ⟨Ξ, hΞ_TC, hΞ_mass, hΞ_nn, hΞ_vac⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hneg_TC := spinTestClass_smul (-1) hΦ
    have hneg_M : spinZMass a ((-1 : ℝ) • Φ) = 0 := by
      rw [spinZMass_smul, hM, mul_zero]
    have hneg_vac : 0 < Spin.spinPhiVac a ((-1 : ℝ) • Φ) := by
      rw [spinPhiVac_smul]; linarith
    exact hpos_imp_false ((-1 : ℝ) • Φ) hneg_TC hneg_M hneg_vac
  · exact hpos_imp_false Φ hΦ hM hgt

/-! ### Section 2: Tight lower bound `1/40 < ξ̄` and asymptotic regime of `T_ε` -/

/-- `1 / 40 < ξ̄` (i.e. `(3 / 10) * (1 / 12) < ξ̄`), so that `T_ε ≥ (3 / 10) a` holds for all
sufficiently large `c` and fixed `ε > 0`. -/
lemma xiBar_gt_one_fortieth : (1 / 40 : ℝ) < xiBar := by
  have hars : (87 / 100 : ℝ) ≤ Real.arsinh 1 := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_eq]
    have h1 : Real.exp (87 / 100 : ℝ) ≤ 24 / 10 := by
      have hb := Real.exp_bound (x := (87 / 100 : ℝ)) (n := 5)
        (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
      have hsum : ∑ m ∈ Finset.range 5, (87 / 100 : ℝ) ^ m / m.factorial +
          |(87 / 100 : ℝ)| ^ 5 * ((5 + 1 : ℕ) / ((5 : ℕ).factorial * (5 : ℕ))) ≤ 24 / 10 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num
      linarith [(abs_sub_le_iff.mp hb).1]
    have h2 : (4 / 10 : ℝ) ≤ Real.exp (-(87 / 100 : ℝ)) := by
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp (87 / 100 : ℝ) := Real.exp_pos _
      rw [show (4 / 10 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ hpos (by linarith)
    linarith
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hx : xiBar = Real.arsinh 1 ^ 2 / (3 * π ^ 2) := by
    unfold xiBar xiStar; field_simp
  rw [hx, lt_div_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- For every `ε : ℝ`, eventually as `c → ∞`:
`(3 / 10) * ((c - 1) / 12) ≤ spinZGapThr c ε` and `1 ≤ spinZGapThr c ε`. -/
lemma eventually_spinZGapThr_ge (ε : ℝ) :
    ∀ᶠ c : ℝ in atTop,
      (3 / 10 : ℝ) * ((c - 1) / 12) ≤ spinZGapThr c ε ∧ 1 ≤ spinZGapThr c ε := by
  have hgap : (0 : ℝ) < xiBar - 1 / 40 := sub_pos.mpr xiBar_gt_one_fortieth
  set m : ℝ := (xiBar - 1 / 40) / 2 with hm_def
  have hm0 : 0 < m := by positivity
  set K : ℝ := |Aopt - ε| + 1 with hK_def
  have hK0 : 0 < K := by positivity
  have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < m / K by positivity))
  have hshift : Tendsto (fun c : ℝ => c - 1) atTop atTop := by
    have : (fun c : ℝ => c - 1) = fun c => c + (-1) := by ext c; ring
    rw [this]; exact tendsto_id.atTop_add tendsto_const_nhds
  filter_upwards [hshift.eventually ht, eventually_ge_atTop (41 : ℝ)] with c hc hc41
  have hn : 40 ≤ c - 1 := by linarith
  have hn0 : 0 < c - 1 := by linarith
  have hrel : (c - 1) ^ ((1 : ℝ) / 3) = (c - 1) * (c - 1) ^ (-(2 / 3 : ℝ)) := by
    conv_lhs => rw [show (1 : ℝ) / 3 = 1 + -(2 / 3 : ℝ) by norm_num]
    rw [Real.rpow_add hn0, Real.rpow_one]
  have hle : (c - 1) ^ (-(2 / 3 : ℝ)) ≤ m / K := hc.le
  have hKbound : |Aopt - ε| * (c - 1) ^ ((1 : ℝ) / 3) ≤ m * (c - 1) := by
    rw [hrel]
    have h1 : |Aopt - ε| ≤ K := by linarith
    have h2 : K * (c - 1) ^ (-(2 / 3 : ℝ)) ≤ m := by
      have := mul_le_mul_of_nonneg_left hle hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    have h3 : |Aopt - ε| * (c - 1) ^ (-(2 / 3 : ℝ)) ≤ m :=
      (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn0.le _)).trans h2
    have h4 : |Aopt - ε| * ((c - 1) * (c - 1) ^ (-(2 / 3 : ℝ))) =
        (c - 1) * (|Aopt - ε| * (c - 1) ^ (-(2 / 3 : ℝ))) := by ring
    rw [h4]
    nlinarith [mul_le_mul_of_nonneg_left h3 hn0.le]
  have hterm : -(m * (c - 1)) ≤ (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) := by
    have hneg : -|Aopt - ε| ≤ Aopt - ε := neg_abs_le _
    have hpow_nn : 0 ≤ (c - 1) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hn0.le _
    have := mul_le_mul_of_nonneg_right hneg hpow_nn
    linarith
  have hmain : (1 / 40 : ℝ) * (c - 1) ≤ spinZGapThr c ε := by
    unfold spinZGapThr
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-- **Headline (`SpinZSlackL8 → SpinZLowerBound`)**: the slack assertion of `spinnotes:L8` implies
the `SpinZLowerBound` hypothesis of `Spin/SpinZAssembly.lean` (hence `isl_main_of_lower`). -/
theorem spinZLowerBound_of_slackL8 (hSlack : SpinZSlackL8) : Spin.SpinZ.SpinZLowerBound := by
  intro ε hε
  obtain ⟨c₁, hc₁⟩ := hSlack ε hε
  obtain ⟨c₂, hc₂⟩ := Filter.eventually_atTop.mp (eventually_spinZGapThr_ge ε)
  refine ⟨max (max c₁ c₂) 25, fun c hc => ?_⟩
  have hcc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcc₂ : c₂ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc25 : 25 ≤ c := le_trans (le_max_right _ _) hc
  set a : ℝ := (c - 1) / 12 with ha_def
  set Tε : ℝ := spinZGapThr c ε with hTε_def
  have ha2 : 2 ≤ a := by rw [ha_def]; linarith
  have hT1 : 1 ≤ Tε := (hc₂ c hcc₂).2
  have hNoSlack := hc₁ c hcc₁
  -- Nonemptiness of the feasible set on `integerSpinCone` (from `certifiedThr_set_nonempty`).
  have hne_cert := Spin.certifiedThr_set_nonempty (B := 0) ha2 le_rfl
    (Spin.SpinZ.isClosed_spinIntSet a 0) (Spin.SpinZ.isSwapInvariantSet_spinIntSet a 0)
    (by simpa using Spin.SpinZ.spinIntSet_subset a 0)
  have hne : {T : ℝ | 0 < T ∧ ∃ Φ, Spin.SpinIsFeasible (Spin.SpinTestClass a)
      Spin.integerSpinCone a T Φ}.Nonempty := by
    obtain ⟨T, hT0, Φ, hΦcert, hΦvac, hΦnn⟩ := hne_cert
    refine ⟨T, hT0, Spin.spinLiftTToR Φ, (Spin.spinLiftTToR_mem_SpinTestClassJ ha2 hΦcert).base,
      hΦvac, fun p hp => ?_⟩
    have hmem : p ∈ (∅ : Set (ℝ × ℝ)) ∪ Spin.spinConeSlice (Spin.SpinZ.spinIntSet a 0) T :=
      Or.inr ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2.1], hp.2⟩, hp.1.2.2⟩
    have heval : Spin.spinEvalT (Spin.spinLiftTToR Φ) p = Φ p := by
      unfold Spin.spinEvalT Spin.spinLiftTToR
      rw [Real.sq_sqrt (by linarith [hp.1.1]), Real.sq_sqrt (by linarith [hp.1.2.1])]
      simp
    rw [heval]; exact hΦnn p hmem
  -- Every feasible `T` satisfies `Tε ≤ T`.
  have hle_inf : Tε ≤ Spin.spinThrInf (Spin.SpinTestClass a) Spin.integerSpinCone a := by
    unfold Spin.spinThrInf
    refine le_csInf hne ?_
    rintro T ⟨_, Φ, hΦTC, hΦvac, hΦnn⟩
    by_contra hlt
    have hTlt : T < Tε := not_le.mp hlt
    have hΦnn_Tε : ∀ p ∈ Spin.integerSpinCone Tε, 0 ≤ Spin.spinEvalT Φ p := fun p hp =>
      hΦnn p ⟨⟨hp.1.1, hp.1.2.1, hTlt.le.trans hp.1.2.2⟩, hp.2⟩
    by_cases hM0 : spinZMass a Φ = 0
    · have hvac0 := spinPhiVac_eq_zero_of_spinZMass_eq_zero_of_slack ha2 hT1 hNoSlack hΦTC hM0
      linarith
    · have hMpos : 0 < spinZMass a Φ := lt_of_le_of_ne (spinZMass_nonneg a Φ) (Ne.symm hM0)
      set M := spinZMass a Φ
      set Ψ := M⁻¹ • Φ
      have hΨTC : Spin.SpinTestClass a Ψ := spinTestClass_smul M⁻¹ hΦTC
      have hΨM : spinZMass a Ψ = 1 := by
        rw [spinZMass_smul, abs_of_pos (inv_pos.mpr hMpos), inv_mul_cancel₀ hMpos.ne']
      have hΨnn : ∀ p ∈ Spin.integerSpinCone Tε, 0 ≤ Spin.spinEvalT Ψ p := fun p hp =>
        mul_nonneg (inv_pos.mpr hMpos).le (hΦnn_Tε p hp)
      have hΨvac : -(a ^ (-42 : ℝ)) ≤ Spin.spinPhiVac a Ψ := by
        rw [spinPhiVac_smul]
        have hpos : 0 < M⁻¹ * Spin.spinPhiVac a Φ := mul_pos (inv_pos.mpr hMpos) hΦvac
        have hpow : 0 ≤ a ^ (-42 : ℝ) := Real.rpow_nonneg (by linarith) _
        linarith
      exact hNoSlack ⟨Ψ, hΨTC, hΨM, hΨnn, hΨvac⟩
  rw [← add_spinZGapThr_eq c ε]
  unfold Spin.spinDeltaInt
  linarith

/-! ### Section 3: Swap invariance & diagonal Laplace bounds of `muPlus`, and Proposition INT-5 -/

lemma rhoV_neg_spin (a E : ℝ) (J : ℤ) :
    Spin.SpinZ.rhoV a E (-J) = Spin.SpinZ.rhoV a E J := by
  unfold Spin.SpinZ.rhoV
  push_cast
  have h1 : E + -(J : ℝ) = E - (J : ℝ) := by ring
  have h2 : E - -(J : ℝ) = E + (J : ℝ) := by ring
  have h3 : (-(J : ℝ)) ^ 2 = (J : ℝ) ^ 2 := neg_sq _
  rw [h1, h2, h3]
  ring

lemma swap_comp_sliceMap (J : ℤ) :
    Prod.swap ∘ Spin.SpinZ.sliceMap J = Spin.SpinZ.sliceMap (-J) := by
  ext E <;> simp [Spin.SpinZ.sliceMap, sub_eq_add_neg]

lemma nuVSlice_neg (a : ℝ) (J : ℤ) :
    Spin.SpinZ.nuVSlice a (-J) = Spin.SpinZ.nuVSlice a J := by
  unfold Spin.SpinZ.nuVSlice Spin.SpinZ.nuVDens
  have habs : |((-J : ℤ) : ℝ)| = |(J : ℝ)| := by push_cast; exact abs_neg _
  rw [habs]
  congr 1
  ext E
  rw [rhoV_neg_spin]

/-- `nuV a` is swap-invariant. -/
lemma isSwapInvariantMeasure_nuV (a : ℝ) : Spin.IsSwapInvariantMeasure (Spin.SpinZ.nuV a) := by
  unfold Spin.IsSwapInvariantMeasure Spin.SpinZ.nuV
  rw [Measure.map_sum measurable_swap.aemeasurable]
  refine Measure.ext fun s hs => ?_
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  have hterm : ∀ J : ℤ,
      (((Spin.SpinZ.nuVSlice a J).map (Spin.SpinZ.sliceMap J)).map Prod.swap) s =
        ((Spin.SpinZ.nuVSlice a (-J)).map (Spin.SpinZ.sliceMap (-J))) s := by
    intro J
    rw [Measure.map_map measurable_swap (Spin.SpinZ.measurable_sliceMap J),
      swap_comp_sliceMap, nuVSlice_neg]
  simp_rw [hterm]
  exact Equiv.tsum_eq (Equiv.neg ℤ) (fun J => ((Spin.SpinZ.nuVSlice a J).map (Spin.SpinZ.sliceMap J)) s)

lemma swap_comp_narVec (mw : ℤ × ℤ) :
    Prod.swap ∘ (fun R : ℝ => Spin.SpinZ.narVec R mw) =
      fun R : ℝ => Spin.SpinZ.narVec R (mw.1, -mw.2) := by
  ext R
  · simp [Spin.SpinZ.narVec, Spin.SpinZ.narTL, Spin.SpinZ.narTR]; ring
  · simp [Spin.SpinZ.narVec, Spin.SpinZ.narTL, Spin.SpinZ.narTR]; ring

/-- `narainB a` is swap-invariant. -/
lemma isSwapInvariantMeasure_narainB (a : ℝ) :
    Spin.IsSwapInvariantMeasure (Spin.SpinZ.narainB a) := by
  unfold Spin.IsSwapInvariantMeasure Spin.SpinZ.narainB
  rw [Measure.map_smul, Measure.map_sum measurable_swap.aemeasurable]
  congr 1
  refine Measure.ext fun s hs => ?_
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  have hterm : ∀ mw : ℤ × ℤ,
      ((Spin.SpinZ.gMeas.map (fun R => Spin.SpinZ.narVec R mw)).map Prod.swap) s =
        (Spin.SpinZ.gMeas.map (fun R => Spin.SpinZ.narVec R (mw.1, -mw.2))) s := by
    intro mw
    rw [Measure.map_map measurable_swap (Spin.SpinZ.measurable_narVec mw), swap_comp_narVec]
  simp_rw [hterm]
  let e : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.refl ℤ).prodCongr (Equiv.neg ℤ)
  exact Equiv.tsum_eq e (fun mw => (Spin.SpinZ.gMeas.map (fun R => Spin.SpinZ.narVec R mw)) s)
  exact measurable_swap.aemeasurable

/-- `narainBeff a` is swap-invariant for `a > 0`. -/
lemma isSwapInvariantMeasure_narainBeff {a : ℝ} (ha : 0 < a) :
    Spin.IsSwapInvariantMeasure (Spin.SpinZ.narainBeff a) := by
  unfold Spin.IsSwapInvariantMeasure Spin.SpinZ.narainBeff
  have hsub_map :
      ((Spin.SpinZ.narainB a - Measure.dirac ((0 : ℝ), (0 : ℝ))).map Prod.swap) =
        Spin.SpinZ.narainB a - Measure.dirac ((0 : ℝ), (0 : ℝ)) := by
    refine Measure.ext fun s hs => ?_
    have hpre : MeasurableSet (Prod.swap ⁻¹' s) := measurable_swap hs
    rw [Measure.map_apply measurable_swap hs,
      Measure.sub_apply hpre (Spin.SpinZ.dirac_le_B ha),
      Measure.sub_apply hs (Spin.SpinZ.dirac_le_B ha)]
    have hB : Spin.SpinZ.narainB a (Prod.swap ⁻¹' s) = Spin.SpinZ.narainB a s := by
      have := congrArg (fun μ : Measure (ℝ × ℝ) => μ s) (isSwapInvariantMeasure_narainB a)
      rwa [Measure.map_apply measurable_swap hs] at this
    have hD : Measure.dirac ((0 : ℝ), (0 : ℝ)) (Prod.swap ⁻¹' s) =
        Measure.dirac ((0 : ℝ), (0 : ℝ)) s := by
      rw [Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hs]
      rfl
    rw [hB, hD]
  have hdir10 : (Measure.dirac ((1 : ℝ), (0 : ℝ))).map Prod.swap =
      Measure.dirac ((0 : ℝ), (1 : ℝ)) :=
    Measure.map_dirac' measurable_swap ((1 : ℝ), (0 : ℝ))
  have hdir01 : (Measure.dirac ((0 : ℝ), (1 : ℝ))).map Prod.swap =
      Measure.dirac ((1 : ℝ), (0 : ℝ)) :=
    Measure.map_dirac' measurable_swap ((0 : ℝ), (1 : ℝ))
  rw [Measure.map_add _ _ measurable_swap, Measure.map_add _ _ measurable_swap, hsub_map,
    hdir10, hdir01]
  rw [add_assoc, add_comm (Measure.dirac ((0 : ℝ), (1 : ℝ))), ← add_assoc]

/-- `muPlus a = nuV a + narainBeff a` is swap-invariant for `a > 0`. -/
lemma isSwapInvariantMeasure_muPlus {a : ℝ} (ha : 0 < a) :
    Spin.IsSwapInvariantMeasure (Spin.SpinZ.muPlus a) := by
  unfold Spin.IsSwapInvariantMeasure Spin.SpinZ.muPlus
  rw [Measure.map_add _ _ measurable_swap,
    isSwapInvariantMeasure_nuV a, isSwapInvariantMeasure_narainBeff ha]

/-- All positive diagonal Laplace transforms of `muPlus a` are finite (`a ≥ 2`, `β > 0`),
directly from `SpinZRefCrossing.integrable_exp_muRef`. -/
lemma integrable_exp_muPlus {a β : ℝ} (ha : 2 ≤ a) (hβ : 0 < β) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) (Spin.SpinZ.muPlus a) :=
  (Spin.SpinZ.integrable_exp_muRef ha hβ).1.mono_measure (Measure.le_add_right le_rfl)

/-- **Strictly positive residual majorant budget (`integrality_lattice.tex`, lines 39–40)**:
under the `spinnotes:L8` slack exclusion at `(a, T)` (`a ≥ 2`, `0 < T`), for every radial majorant
`Φ_h = spinRadialLift (hMaj a β₀)` with `0 < β₀ ≤ 1 / 2` and `t0 β₀ ≤ T`, the reserve measure
`σ = a^{-42} μ_+|_{Ω_0^ℤ(T)}` satisfies `∫ Φ_h dσ < C_0` (i.e. `C_0 - ∫ Φ_h dσ > 0`). -/
lemma residual_majorant_budget_pos {a T β₀ : ℝ} (ha : 2 ≤ a) (hT0 : 0 < T)
    (hβ₀ : 0 < β₀) (hβ₀2 : β₀ ≤ 1 / 2) (ht0 : Duality.t0 β₀ ≤ T)
    (hNoSlack : ¬ ∃ Φ : ℝ × ℝ → ℝ,
      Spin.SpinTestClass a Φ ∧
      spinZMass a Φ = 1 ∧
      (∀ p ∈ Spin.integerSpinCone T, 0 ≤ Spin.spinEvalT Φ p) ∧
      -(a ^ (-42 : ℝ)) ≤ Spin.spinPhiVac a Φ) :
    let σ : Measure (ℝ × ℝ) :=
      ENNReal.ofReal (a ^ (-42 : ℝ)) • (Spin.SpinZ.muPlus a).restrict (Spin.integerSpinCone T)
    ∫ p : ℝ × ℝ, Duality.hMaj a β₀ (p.1 + p.2) ∂σ < Duality.dualC0 a β₀ := by
  intro σ
  have ha0 : 0 < a := by linarith
  have hpow_pos : 0 < a ^ (-42 : ℝ) := Real.rpow_pos_of_pos ha0 _
  obtain ⟨hDMa, _, _⟩ := Spin.spinDM ha
  obtain ⟨hJ, _, hvac, hC0_pos, hw⟩ := hDMa hT0 hβ₀ hβ₀2 ht0
  set Φ := Spin.spinRadialLift (Duality.hMaj a β₀) with hΦ_def
  have hΦ_TC : Spin.SpinTestClass a Φ := hJ.base
  have hΦ_pos_cone : ∀ p ∈ Spin.integerSpinCone T, 0 < Spin.spinEvalT Φ p := by
    rintro p ⟨⟨hp1, hp2, hsum⟩, _⟩
    rw [hΦ_def, Spin.spinEvalT_radialLift _ hp1 hp2]
    exact lt_of_lt_of_le (hw p.1 p.2 hsum).1 (hw p.1 p.2 hsum).2
  have hMpos : 0 < spinZMass a Φ := by
    by_contra hle
    have hM0 : spinZMass a Φ = 0 := le_antisymm (not_lt.mp hle) (spinZMass_nonneg a Φ)
    have hzero := spinEvalT_eq_zero_on_integerSpinCone_of_spinZMass_eq_zero ha hΦ_TC hM0
    let k : ℕ := Nat.ceil T
    have hkT : T ≤ (k : ℝ) := Nat.le_ceil T
    have hmemT : ((k : ℝ), (0 : ℝ)) ∈ Spin.integerSpinCone T :=
      ⟨⟨Nat.cast_nonneg k, le_rfl, by linarith⟩, (k : ℤ), by simp⟩
    have hmem0 : ((k : ℝ), (0 : ℝ)) ∈ Spin.integerSpinCone 0 :=
      ⟨⟨Nat.cast_nonneg k, le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩, (k : ℤ), by simp⟩
    linarith [hΦ_pos_cone (k, 0) hmemT, hzero (k, 0) hmem0]
  set M := spinZMass a Φ
  set Φ' := M⁻¹ • Φ
  have hΦ'_TC : Spin.SpinTestClass a Φ' := spinTestClass_smul M⁻¹ hΦ_TC
  have hΦ'_M : spinZMass a Φ' = 1 := by
    rw [spinZMass_smul, abs_of_pos (inv_pos.mpr hMpos), inv_mul_cancel₀ hMpos.ne']
  have hΦ'_nn : ∀ p ∈ Spin.integerSpinCone T, 0 ≤ Spin.spinEvalT Φ' p := fun p hp =>
    mul_nonneg (inv_pos.mpr hMpos).le (hΦ_pos_cone p hp).le
  have hΦ'_vac_lt : Spin.spinPhiVac a Φ' < -(a ^ (-42 : ℝ)) := by
    by_contra hge
    exact hNoSlack ⟨Φ', hΦ'_TC, hΦ'_M, hΦ'_nn, not_lt.mp hge⟩
  rw [spinPhiVac_smul, hΦ_def, hvac] at hΦ'_vac_lt
  have hmul := mul_lt_mul_of_pos_left hΦ'_vac_lt hMpos
  have hcancel : M * (M⁻¹ * -Duality.dualC0 a β₀) = -Duality.dualC0 a β₀ := by
    rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
  rw [hcancel] at hmul
  have hC0_gt : a ^ (-42 : ℝ) * M < Duality.dualC0 a β₀ := by linarith
  obtain ⟨_, _, hL0b⟩ := Spin.SpinZ.spinZ_L0b_part1 ha
  obtain ⟨hΦ_int, hΦ_abs_int, _⟩ := hL0b hΦ_TC
  have hX_meas : MeasurableSet (Spin.integerSpinCone T) := measurableSet_integerSpinCone T
  have hσ_le : ∫ p : ℝ × ℝ, Duality.hMaj a β₀ (p.1 + p.2) ∂σ ≤ a ^ (-42 : ℝ) * M := by
    dsimp only [σ]
    rw [integral_smul_measure, ENNReal.toReal_ofReal hpow_pos.le, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hpow_pos.le
    have hcongr : ∫ p in Spin.integerSpinCone T, Duality.hMaj a β₀ (p.1 + p.2) ∂(Spin.SpinZ.muPlus a) =
        ∫ p in Spin.integerSpinCone T, Spin.spinEvalT Φ p ∂(Spin.SpinZ.muPlus a) := by
      refine setIntegral_congr_fun hX_meas fun p hp => ?_
      rw [hΦ_def, Spin.spinEvalT_radialLift _ hp.1.1 hp.1.2.1]
    rw [hcongr]
    calc ∫ p in Spin.integerSpinCone T, Spin.spinEvalT Φ p ∂(Spin.SpinZ.muPlus a)
        ≤ ∫ p in Spin.integerSpinCone T, |Spin.spinEvalT Φ p| ∂(Spin.SpinZ.muPlus a) :=
          setIntegral_mono_on hΦ_int.integrableOn hΦ_abs_int.integrableOn hX_meas
            fun p _ => le_abs_self _
      _ ≤ ∫ p : ℝ × ℝ, |Spin.spinEvalT Φ p| ∂(Spin.SpinZ.muPlus a) :=
          setIntegral_le_integral hΦ_abs_int (Eventually.of_forall fun _ => abs_nonneg _)
  exact hσ_le.trans_lt hC0_gt

/-- **Pointwise Proposition INT-5 (`int:lat-reserve`) at fixed `(a, T)`**: given `a ≥ 2`, `1 ≤ T`,
and the slack exclusion of `spinnotes:L8` at `(a, T)`, `dslReserve` yields a swap-invariant
positive `PSL(2, ℤ)` crossing measure `meas0` on `Ω_0^ℤ(T)` satisfying
`a^{-42} μ_+|_{Ω_0^ℤ(T)} ≤ meas0.ν` and exact majorant pairing (`sd:P`). -/
theorem int5_lat_reserve_at {a T : ℝ} (ha : 2 ≤ a) (hT1 : 1 ≤ T)
    (hNoSlack : ¬ ∃ Φ : ℝ × ℝ → ℝ,
      Spin.SpinTestClass a Φ ∧
      spinZMass a Φ = 1 ∧
      (∀ p ∈ Spin.integerSpinCone T, 0 ≤ Spin.spinEvalT Φ p) ∧
      -(a ^ (-42 : ℝ)) ≤ Spin.spinPhiVac a Φ) :
    ∃ meas0 : Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone T),
      Spin.IsSwapInvariantMeasure meas0.ν ∧
      ENNReal.ofReal (a ^ (-42 : ℝ)) •
        (Spin.SpinZ.muPlus a).restrict (Spin.integerSpinCone T) ≤ meas0.ν ∧
      (∀ {β₀ : ℝ}, 0 < β₀ → β₀ ≤ 1 / 2 → Duality.t0 β₀ ≤ T →
        ∫ p : ℝ × ℝ, Duality.hMaj a β₀ (p.1 + p.2) ∂meas0.ν = Duality.dualC0 a β₀) := by
  have ha0 : 0 < a := by linarith
  have hT0 : 0 < T := by linarith
  have hX_eq : Spin.integerSpinCone T = Spin.spinConeSlice (Spin.SpinZ.spinIntSet a 0) T := by
    ext p
    simp only [Spin.integerSpinCone, Spin.liouvilleCone, Spin.spinConeSlice, Spin.SpinZ.spinIntSet,
      zero_mul, neg_zero, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have hXc : IsClosed (Spin.integerSpinCone T) := by
    rw [hX_eq]
    exact Spin.isClosed_spinConeSlice (Spin.SpinZ.isClosed_spinIntSet a 0) T
  have hXs : Spin.IsSwapInvariantSet (Spin.integerSpinCone T) := by
    rw [hX_eq]
    exact Spin.isSwapInvariantSet_spinConeSlice (Spin.SpinZ.isSwapInvariantSet_spinIntSet a 0) T
  have hXsub : Spin.integerSpinCone T ⊆ Spin.spinConeB 0 ∩ {p : ℝ × ℝ | T ≤ p.1 + p.2} := by
    rintro p ⟨⟨hp1, hp2, hsum⟩, _⟩
    exact ⟨⟨by linarith, by linarith⟩, hsum⟩
  let σ : Measure (ℝ × ℝ) :=
    ENNReal.ofReal (a ^ (-42 : ℝ)) • (Spin.SpinZ.muPlus a).restrict (Spin.integerSpinCone T)
  have hσ_supp : σ (Spin.integerSpinCone T)ᶜ = 0 := by
    dsimp [σ]
    rw [smul_apply, Measure.restrict_apply hXc.isOpen_compl.measurableSet,
      Set.compl_inter_self, measure_empty, smul_eq_mul, mul_zero]
  have hσ_swap : Spin.IsSwapInvariantMeasure σ := by
    dsimp [σ]
    unfold Spin.IsSwapInvariantMeasure
    rw [Measure.map_smul]
    · congr 1
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply measurable_swap hs,
        Measure.restrict_apply (measurable_swap hs),
        Measure.restrict_apply hs]
      have hpreX : Prod.swap ⁻¹' Spin.integerSpinCone T = Spin.integerSpinCone T := by
        ext p; constructor
        · intro h; simpa using hXs p.swap h
        · intro h; exact hXs p h
      have hinter : (Prod.swap ⁻¹' s) ∩ Spin.integerSpinCone T =
          Prod.swap ⁻¹' (s ∩ Spin.integerSpinCone T) := by
        rw [Set.preimage_inter, hpreX]
      rw [hinter]
      have hinv := congrArg (fun μ : Measure (ℝ × ℝ) => μ (s ∩ Spin.integerSpinCone T))
        (isSwapInvariantMeasure_muPlus ha0)
      rwa [Measure.map_apply measurable_swap (hs.inter hXc.measurableSet)] at hinv
    · exact measurable_swap.aemeasurable
  have hσ_int : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * (1 / 2 : ℝ) * (p.1 + p.2))) σ := by
    dsimp [σ]
    exact ((integrable_exp_muPlus ha (by norm_num : (0 : ℝ) < 1 / 2)).restrict).smul_measure
      ENNReal.ofReal_ne_top
  -- Apply `dslReserve` with `B = 0`, `T₀ = T`, `s = 1 / 2`.
  obtain ⟨meas0, hmeas0_swap, hσ_le⟩ :=
    (Spin.dslReserve ha le_rfl hT0 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hXc hXs hXsub σ hσ_supp hσ_swap hσ_int).2 (by
      intro N q hq_mem hq_nn
      let Ψ : ℝ × ℝ → ℝ := fun p => Real.exp (-2 * π * (p.1 + p.2)) * q p
      let Φ : ℝ × ℝ → ℝ := Spin.spinLiftTToR Ψ
      have hΨ_cert : Spin.SpinCertifiedT a Ψ := Spin.exp_mul_mem_SpinCertifiedT hq_mem
      have hΦ_TC : Spin.SpinTestClass a Φ := (Spin.spinLiftTToR_mem_SpinTestClassJ ha hΨ_cert).base
      have hEval_eq : ∀ p ∈ Spin.integerSpinCone 0, Spin.spinEvalT Φ p = Ψ p := by
        rintro p ⟨⟨hp1, hp2, _⟩, _⟩
        dsimp only [Φ, Spin.spinEvalT, Spin.spinLiftTToR]
        rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
        simp
      have hΦ_nn : ∀ p ∈ Spin.integerSpinCone T, 0 ≤ Spin.spinEvalT Φ p := by
        intro p hp
        have hp0 : p ∈ Spin.integerSpinCone 0 :=
          ⟨⟨hp.1.1, hp.1.2.1, by linarith [hp.1.2.2]⟩, hp.2⟩
        rw [hEval_eq p hp0]
        exact mul_nonneg (Real.exp_pos _).le (hq_nn p hp)
      obtain ⟨_, _, hL0b⟩ := Spin.SpinZ.spinZ_L0b_part1 ha
      obtain ⟨hΦ_int, hΦ_abs_int, _⟩ := hL0b hΦ_TC
      have hpow_pos : 0 < a ^ (-42 : ℝ) := Real.rpow_pos_of_pos ha0 _
      have hσ_le_mass : ∫ p : ℝ × ℝ, Ψ p ∂σ ≤ a ^ (-42 : ℝ) * spinZMass a Φ := by
        dsimp only [σ]
        rw [integral_smul_measure, ENNReal.toReal_ofReal hpow_pos.le, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ hpow_pos.le
        have hcongr : ∫ p in Spin.integerSpinCone T, Ψ p ∂(Spin.SpinZ.muPlus a) =
            ∫ p in Spin.integerSpinCone T, Spin.spinEvalT Φ p ∂(Spin.SpinZ.muPlus a) := by
          refine setIntegral_congr_fun hXc.measurableSet fun p hp => ?_
          have hp0 : p ∈ Spin.integerSpinCone 0 :=
            ⟨⟨hp.1.1, hp.1.2.1, by linarith [hp.1.2.2]⟩, hp.2⟩
          exact (hEval_eq p hp0).symm
        rw [hcongr]
        calc ∫ p in Spin.integerSpinCone T, Spin.spinEvalT Φ p ∂(Spin.SpinZ.muPlus a)
            ≤ ∫ p in Spin.integerSpinCone T, |Spin.spinEvalT Φ p| ∂(Spin.SpinZ.muPlus a) :=
              setIntegral_mono_on hΦ_int.integrableOn hΦ_abs_int.integrableOn hXc.measurableSet
                fun p _ => le_abs_self _
          _ ≤ ∫ p : ℝ × ℝ, |Spin.spinEvalT Φ p| ∂(Spin.SpinZ.muPlus a) :=
              setIntegral_le_integral hΦ_abs_int (Eventually.of_forall fun _ => abs_nonneg _)
      by_cases hM0 : spinZMass a Φ = 0
      · have hvac0 := spinPhiVac_eq_zero_of_spinZMass_eq_zero_of_slack ha hT1 hNoSlack hΦ_TC hM0
        have hvacT0 : Spin.spinVacT a Ψ = 0 := hvac0
        rw [hvacT0, neg_zero]
        rw [hM0, mul_zero] at hσ_le_mass
        exact hσ_le_mass
      · have hMpos : 0 < spinZMass a Φ :=
          lt_of_le_of_ne (spinZMass_nonneg a Φ) (Ne.symm hM0)
        set M := spinZMass a Φ
        set Φ' := M⁻¹ • Φ
        have hΦ'_TC : Spin.SpinTestClass a Φ' := spinTestClass_smul M⁻¹ hΦ_TC
        have hΦ'_M : spinZMass a Φ' = 1 := by
          rw [spinZMass_smul, abs_of_pos (inv_pos.mpr hMpos), inv_mul_cancel₀ hMpos.ne']
        have hΦ'_nn : ∀ p ∈ Spin.integerSpinCone T, 0 ≤ Spin.spinEvalT Φ' p := fun p hp =>
          mul_nonneg (inv_pos.mpr hMpos).le (hΦ_nn p hp)
        have hΦ'_vac_lt : Spin.spinPhiVac a Φ' < -(a ^ (-42 : ℝ)) := by
          by_contra hge
          exact hNoSlack ⟨Φ', hΦ'_TC, hΦ'_M, hΦ'_nn, not_lt.mp hge⟩
        rw [spinPhiVac_smul] at hΦ'_vac_lt
        have hmul := mul_lt_mul_of_pos_left hΦ'_vac_lt hMpos
        have hcancel : M * (M⁻¹ * Spin.spinPhiVac a Φ) = Spin.spinPhiVac a Φ := by
          rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
        rw [hcancel] at hmul
        have hvac_gt : a ^ (-42 : ℝ) * M < -Spin.spinVacT a Ψ := by
          change a ^ (-42 : ℝ) * M < -Spin.spinPhiVac a Φ
          linarith
        exact hσ_le_mass.trans hvac_gt.le)
  -- Majorant budget `∫ Φ_h dν^{(0)} = C_0` from `sd:P` (`spinDP`) and `sd:M` (`spinDM`).
  have hmaj : ∀ {β₀ : ℝ}, 0 < β₀ → β₀ ≤ 1 / 2 → Duality.t0 β₀ ≤ T →
      ∫ p : ℝ × ℝ, Duality.hMaj a β₀ (p.1 + p.2) ∂meas0.ν = Duality.dualC0 a β₀ := by
    intro β₀ hβ₀ hβ₀2 ht0
    have hcert : Spin.SpinCertifiedT a (fun p : ℝ × ℝ => Duality.hMaj a β₀ (p.1 + p.2)) :=
      Submodule.subset_span (Or.inr ⟨β₀, hβ₀, hβ₀2, rfl⟩)
    have hpair := ((Spin.spinDP ha le_rfl hT0 hXsub meas0).1 _ hcert).2
    obtain ⟨hDMa, _, _⟩ := Spin.spinDM ha
    obtain ⟨_, _, hvac, _, _⟩ := hDMa hT0 hβ₀ hβ₀2 ht0
    have hlift : Spin.spinLiftTToR (fun p : ℝ × ℝ => Duality.hMaj a β₀ (p.1 + p.2)) =
        Spin.spinRadialLift (Duality.hMaj a β₀) := by
      ext r; dsimp only [Spin.spinLiftTToR, Spin.spinRadialLift]; congr 1; ring
    rw [hpair, Spin.spinVacT, hlift, hvac, neg_neg]
  exact ⟨meas0, hmeas0_swap, hσ_le, hmaj⟩

/-- **Proposition INT-5 (`int:lat-reserve`, `int:lat-res-eq`)**: conditional only on `SpinZSlackL8`,
for every `ε > 0` there is `c₀(ε)` such that for all `c ≥ c₀(ε)` (with `a = (c - 1) / 12` and
`T_ε = ξ̄ (c - 1) + (A_opt - ε) (c - 1)^{1/3}`) there exists a swap-invariant positive `PSL(2, ℤ)`
crossing measure `meas0` on `Ω_0^ℤ(T_ε)` dominating `a^{-42} μ_+|_{Ω_0^ℤ(T_ε)}`, with exact majorant
budget `∫ Φ_h dmeas0.ν = C_0`. -/
theorem int5_lat_reserve (hSlack : SpinZSlackL8) :
    ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      let a := (c - 1) / 12
      let Tε := spinZGapThr c ε
      ∃ meas0 : Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone Tε),
        Spin.IsSwapInvariantMeasure meas0.ν ∧
        ENNReal.ofReal (a ^ (-42 : ℝ)) •
          (Spin.SpinZ.muPlus a).restrict (Spin.integerSpinCone Tε) ≤ meas0.ν ∧
        (∀ {β₀ : ℝ}, 0 < β₀ → β₀ ≤ 1 / 2 → Duality.t0 β₀ ≤ Tε →
          ∫ p : ℝ × ℝ, Duality.hMaj a β₀ (p.1 + p.2) ∂meas0.ν = Duality.dualC0 a β₀) := by
  intro ε hε
  obtain ⟨c₁, hc₁⟩ := hSlack ε hε
  obtain ⟨c₂, hc₂⟩ := Filter.eventually_atTop.mp (eventually_spinZGapThr_ge ε)
  refine ⟨max (max c₁ c₂) 25, fun c hc => ?_⟩
  have hcc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcc₂ : c₂ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc25 : 25 ≤ c := le_trans (le_max_right _ _) hc
  exact int5_lat_reserve_at (by linarith) (hc₂ c hcc₂).2 (hc₁ c hcc₁)

/-! ### Section 4: Theorem INT-6 (`int:int-spin`, `int:int-spin-eq`) conditional only on `SpinZSlackL8` -/

/-- **Existence of integer-spin, integer-degeneracy crossing spectra on `Ω_0^ℤ(T_ε)`**:
conditional only on `SpinZSlackL8`, for every `ε > 0` and all sufficiently large `c`, there exists
an integer-counting `PSL(2, ℤ)` crossing spectrum on `Ω_0^ℤ(T_ε)` with finite joint Laplace
transforms. -/
theorem int6_exists_int_spectrum (hSlack : SpinZSlackL8) :
    ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      let a := (c - 1) / 12
      let Tε := spinZGapThr c ε
      ∃ meas : Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone Tε),
        IsIntegerCounting meas.ν ∧
        (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
          Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2))) meas.ν) := by
  intro ε hε
  obtain ⟨c₁, hc₁⟩ := int5_lat_reserve hSlack ε hε
  obtain ⟨c₂, hc₂⟩ := Filter.eventually_atTop.mp (eventually_spinZGapThr_ge ε)
  set aThr : ℝ := int6FullAThreshold int5Bc5 1
  refine ⟨max (max c₁ c₂) (12 * aThr + 1), fun c hc => ?_⟩
  have hcc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcc₂ : c₂ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hca : aThr ≤ (c - 1) / 12 := by
    have : 12 * aThr + 1 ≤ c := le_trans (le_max_right _ _) hc
    linarith
  obtain ⟨meas0, _, hres, _⟩ := hc₁ c hcc₁
  have hres1 : ENNReal.ofReal (1 * ((c - 1) / 12) ^ (-42 : ℝ)) •
      (Spin.SpinZ.muPlus ((c - 1) / 12)).restrict (Spin.integerSpinCone (spinZGapThr c ε)) ≤
        meas0.ν := by
    simpa only [one_mul] using hres
  exact int6_conditional_virasoro_muPlus one_pos hca (hc₂ c hcc₂).1 meas0 hres1

/-- **Existence of swap-invariant integer-spin, integer-degeneracy crossing spectra on `Ω_0^ℤ(T_ε)`**:
conditional only on `SpinZSlackL8`, for every `ε > 0` and all sufficiently large `c`, there exists
a swap-invariant integer-counting `PSL(2, ℤ)` crossing spectrum on `Ω_0^ℤ(T_ε)` with finite joint
Laplace transforms (`integrality_lattice.tex`, line 224). -/
theorem int6_exists_swap_int_spectrum (hSlack : SpinZSlackL8) :
    ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      let a := (c - 1) / 12
      let Tε := spinZGapThr c ε
      ∃ meas : Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone Tε),
        IsIntegerCounting meas.ν ∧ Spin.IsSwapInvariantMeasure meas.ν ∧
        (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
          Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2))) meas.ν) := by
  intro ε hε
  obtain ⟨c₁, hc₁⟩ := int5_lat_reserve hSlack ε hε
  obtain ⟨c₂, hc₂⟩ := Filter.eventually_atTop.mp (eventually_spinZGapThr_ge ε)
  set aThr : ℝ := int6FullAThreshold int5Bc5 (1 / 2)
  refine ⟨max (max c₁ c₂) (12 * aThr + 1), fun c hc => ?_⟩
  have hcc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcc₂ : c₂ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hca : aThr ≤ (c - 1) / 12 := by
    have : 12 * aThr + 1 ≤ c := le_trans (le_max_right _ _) hc
    linarith
  obtain ⟨meas0, _, hres, _⟩ := hc₁ c hcc₁
  have hres1 : ENNReal.ofReal (1 * ((c - 1) / 12) ^ (-42 : ℝ)) •
      (Spin.SpinZ.muPlus ((c - 1) / 12)).restrict (Spin.integerSpinCone (spinZGapThr c ε)) ≤
        meas0.ν := by
    simpa only [one_mul] using hres
  exact int6_conditional_virasoro_swap_muPlus one_pos hca (hc₂ c hcc₂).1 meas0 hres1

/-- Support-inclusion transport for `SpinCrossingMeasureOn` between integer-spin cones
`Ω_0^ℤ(T) ⊆ Ω_{-η}^ℤ(T)` (`η ≥ 0`). -/
private def SpinCrossingMeasureOn.ofIntegerSpinCone {a η T : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η)
    (meas : Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone T)) :
    Spin.SpinCrossingMeasureOn a (Spin.spinConeSlice (Spin.SpinZ.spinIntSet a η) T) where
  ν := meas.ν
  supp := by
    refine measure_mono_null (compl_subset_compl.mpr ?_) meas.supp
    rintro p ⟨⟨hp1, hp2, hsum⟩, hj⟩
    exact ⟨⟨by nlinarith, by nlinarith, hj⟩, hsum⟩
  finite_laplace := meas.finite_laplace
  crossing := meas.crossing

lemma spinConstrainedIntGaps_mono_eta {a η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) :
    Spin.spinConstrainedIntGaps a (Spin.SpinZ.spinIntSet a 0) ⊆
      Spin.spinConstrainedIntGaps a (Spin.SpinZ.spinIntSet a η) := by
  rintro τ ⟨hτ0, meas, hint⟩
  have hsub : Spin.spinConeSlice (Spin.SpinZ.spinIntSet a 0) τ ⊆
      Spin.spinConeSlice (Spin.SpinZ.spinIntSet a η) τ := by
    rintro p ⟨⟨h1, h2, hj⟩, hsum⟩
    exact ⟨⟨by nlinarith, by nlinarith, hj⟩, hsum⟩
  exact ⟨hτ0, ⟨meas.ν, measure_mono_null (compl_subset_compl.mpr hsub) meas.supp,
    meas.finite_laplace, meas.crossing⟩, hint⟩

lemma spinConstrainedSymIntGaps_mono_eta {a η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) :
    Spin.spinConstrainedSymIntGaps a (Spin.SpinZ.spinIntSet a 0) ⊆
      Spin.spinConstrainedSymIntGaps a (Spin.SpinZ.spinIntSet a η) := by
  rintro τ ⟨hτ0, meas, hint, hsw⟩
  have hsub : Spin.spinConeSlice (Spin.SpinZ.spinIntSet a 0) τ ⊆
      Spin.spinConeSlice (Spin.SpinZ.spinIntSet a η) τ := by
    rintro p ⟨⟨h1, h2, hj⟩, hsum⟩
    exact ⟨⟨by nlinarith, by nlinarith, hj⟩, hsum⟩
  exact ⟨hτ0, ⟨meas.ν, measure_mono_null (compl_subset_compl.mpr hsub) meas.supp,
    meas.finite_laplace, meas.crossing⟩, hint, hsw⟩

lemma spinConstrainedSymIntGaps_subset_intGaps (a : ℝ) (Ω : Set (ℝ × ℝ)) :
    Spin.spinConstrainedSymIntGaps a Ω ⊆ Spin.spinConstrainedIntGaps a Ω :=
  fun _ ⟨hτ0, meas, hint, _⟩ => ⟨hτ0, meas, hint⟩

/-- **Theorem INT-6 (`int:int-spin`, `int:int-spin-eq`) conditional only on `SpinZSlackL8`**:
for any `η ≥ 0` (covering both the Liouville lattice cone `Ω_0^ℤ` at `η = 0` and the unitarity
cone `Ω_u = Ω_{-1/2}^ℤ` at `η = 1 / 2`), there is a constant `Cp` (independent of `η`) such that:
1. *(Sandwich and gap asymptotics, unrestricted and swap-invariant)*: for every `ε > 0`, for all
   sufficiently large `c` (with `a = (c - 1) / 12`),
   `(c - 1)/Λ_V + (A_opt - ε)(c - 1)^{1/3} ≤ Δ_best^{ℤ,sym}(Ω_0^ℤ) ≤ Δ_best^{ℤ,sym}(Ω_{-η}^ℤ)`
   `≤ Δ_best^ℤ(Ω_{-η}^ℤ) ≤ Δ_best^ℝ(Ω_{-η}^ℤ) ≤ Δ_best^{spinless}(c) ≤ (c - 1)/Λ_V + A_opt (c - 1)^{1/3} + Cp`,
   and similarly `Δ_best^{ℤ,sym}(Ω_0^ℤ) ≤ Δ_best^ℤ(Ω_0^ℤ) ≤ Δ_best^ℤ(Ω_{-η}^ℤ)`.
2. *(Attainment, `int:obstr`(b))*: for all sufficiently large `c`, both `Δ_best^ℤ(Ω_{-η}^ℤ)` and
   `Δ_best^{ℤ,sym}(Ω_{-η}^ℤ)` are attained (`IsGreatest` via `int_obstr_b` and `int_obstr_b_sym`). -/
theorem int6_int_spin (hSlack : SpinZSlackL8) {η : ℝ} (hη : 0 ≤ η) :
    ∃ Cp : ℝ,
      (∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
        let a := (c - 1) / 12
        let Ω₀ := Spin.SpinZ.spinIntSet a 0
        let Ωη := Spin.SpinZ.spinIntSet a η
        (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤
          Spin.spinDeltaBestSymInt a Ω₀ ∧
        Spin.spinDeltaBestSymInt a Ω₀ ≤ Spin.spinDeltaBestSymInt a Ωη ∧
        Spin.spinDeltaBestSymInt a Ω₀ ≤ Spin.spinDeltaBestInt a Ω₀ ∧
        Spin.spinDeltaBestInt a Ω₀ ≤ Spin.spinDeltaBestInt a Ωη ∧
        Spin.spinDeltaBestSymInt a Ωη ≤ Spin.spinDeltaBestInt a Ωη ∧
        Spin.spinDeltaBestInt a Ωη ≤ Spin.spinDeltaBestReal a Ωη ∧
        Spin.spinDeltaBestReal a Ωη ≤ virasoroProblem.Delta_best (c - 1) ∧
        virasoroProblem.Delta_best (c - 1) ≤
          (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp) ∧
      (∃ c₁ : ℝ, ∀ c : ℝ, c₁ ≤ c →
        let a := (c - 1) / 12
        let Ωη := Spin.SpinZ.spinIntSet a η
        IsGreatest (Spin.spinConstrainedIntGaps a Ωη) (Spin.spinConstrainedIntThreshold a Ωη) ∧
        IsGreatest (Spin.spinConstrainedSymIntGaps a Ωη) (Spin.spinConstrainedSymIntThreshold a Ωη)) := by
  obtain ⟨_, Cp, cS4, _, _, _, hS4⟩ := Spin.spinS4
  -- First build a fixed threshold `c₁` where the gap sets are nonempty, giving attainment.
  obtain ⟨c_ex1, hc_ex1⟩ := int6_exists_swap_int_spectrum hSlack 1 one_pos
  obtain ⟨c_reg1, hc_reg1⟩ := Filter.eventually_atTop.mp (eventually_spinZGapThr_ge 1)
  have hmain_at : ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      let a := (c - 1) / 12
      let Ω₀ := Spin.SpinZ.spinIntSet a 0
      let Ωη := Spin.SpinZ.spinIntSet a η
      (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤
        Spin.spinDeltaBestSymInt a Ω₀ ∧
      Spin.spinDeltaBestSymInt a Ω₀ ≤ Spin.spinDeltaBestSymInt a Ωη ∧
      Spin.spinDeltaBestSymInt a Ω₀ ≤ Spin.spinDeltaBestInt a Ω₀ ∧
      Spin.spinDeltaBestInt a Ω₀ ≤ Spin.spinDeltaBestInt a Ωη ∧
      Spin.spinDeltaBestSymInt a Ωη ≤ Spin.spinDeltaBestInt a Ωη ∧
      Spin.spinDeltaBestInt a Ωη ≤ Spin.spinDeltaBestReal a Ωη ∧
      Spin.spinDeltaBestReal a Ωη ≤ virasoroProblem.Delta_best (c - 1) ∧
      virasoroProblem.Delta_best (c - 1) ≤
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp ∧
      IsGreatest (Spin.spinConstrainedIntGaps a Ωη) (Spin.spinConstrainedIntThreshold a Ωη) ∧
      IsGreatest (Spin.spinConstrainedSymIntGaps a Ωη) (Spin.spinConstrainedSymIntThreshold a Ωη) := by
    intro ε hε
    obtain ⟨c_sp, hc_sp⟩ := int6_exists_swap_int_spectrum hSlack ε hε
    obtain ⟨c_rg, hc_rg⟩ := Filter.eventually_atTop.mp (eventually_spinZGapThr_ge ε)
    refine ⟨max (max c_sp c_rg) (max cS4 40), fun c hc => ?_⟩
    have h1 : c_sp ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
    have h2 : c_rg ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
    have h3 : cS4 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
    have h4 : 40 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
    set a : ℝ := (c - 1) / 12 with ha_def
    set Tε : ℝ := spinZGapThr c ε with hTε_def
    set Ω₀ := Spin.SpinZ.spinIntSet a 0
    set Ωη := Spin.SpinZ.spinIntSet a η
    have ha2 : 2 ≤ a := by rw [ha_def]; linarith
    have ha0 : 0 ≤ a := by linarith
    have hBη : 0 ≤ η * a := mul_nonneg hη ha0
    have hTpos : 0 < Tε := by linarith [(hc_rg c h2).2]
    obtain ⟨meas, hint, hsw, _⟩ := hc_sp c h1
    have hmem_sym0 : Tε ∈ Spin.spinConstrainedSymIntGaps a Ω₀ :=
      ⟨hTpos, SpinCrossingMeasureOn.ofIntegerSpinCone ha0 le_rfl meas, hint, hsw⟩
    have hne_sym0 : (Spin.spinConstrainedSymIntGaps a Ω₀).Nonempty := ⟨Tε, hmem_sym0⟩
    have hne_int0 : (Spin.spinConstrainedIntGaps a Ω₀).Nonempty :=
      hne_sym0.mono (spinConstrainedSymIntGaps_subset_intGaps a Ω₀)
    have hne_symη : (Spin.spinConstrainedSymIntGaps a Ωη).Nonempty :=
      hne_sym0.mono (spinConstrainedSymIntGaps_mono_eta ha0 hη)
    have hne_intη : (Spin.spinConstrainedIntGaps a Ωη).Nonempty :=
      hne_symη.mono (spinConstrainedSymIntGaps_subset_intGaps a Ωη)
    -- Apply `int_obstr_b` and `int_obstr_b_sym` on `Ω₀` and `Ωη`.
    obtain ⟨_, hG_sym0, _⟩ := Spin.int_obstr_b_sym (B := 0) ha2 le_rfl
      (Spin.SpinZ.isClosed_spinIntSet a 0) (Spin.SpinZ.isSwapInvariantSet_spinIntSet a 0)
      (by simpa using Spin.SpinZ.spinIntSet_subset a 0) hne_sym0
    obtain ⟨_, hG_int0, _⟩ := Spin.int_obstr_b (B := 0) ha2 le_rfl
      (Spin.SpinZ.isClosed_spinIntSet a 0) (Spin.SpinZ.isSwapInvariantSet_spinIntSet a 0)
      (by simpa using Spin.SpinZ.spinIntSet_subset a 0) hne_int0
    obtain ⟨_, hG_symη, _⟩ := Spin.int_obstr_b_sym (B := η * a) ha2 hBη
      (Spin.SpinZ.isClosed_spinIntSet a η) (Spin.SpinZ.isSwapInvariantSet_spinIntSet a η)
      (Spin.SpinZ.spinIntSet_subset a η) hne_symη
    obtain ⟨⟨hpos_intη, hle_realη⟩, hG_intη, _⟩ := Spin.int_obstr_b (B := η * a) ha2 hBη
      (Spin.SpinZ.isClosed_spinIntSet a η) (Spin.SpinZ.isSwapInvariantSet_spinIntSet a η)
      (Spin.SpinZ.spinIntSet_subset a η) hne_intη
    have hlow : (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤
        Spin.spinDeltaBestSymInt a Ω₀ := by
      rw [← add_spinZGapThr_eq c ε]
      unfold Spin.spinDeltaBestSymInt
      linarith [hG_sym0.2 hmem_sym0]
    have hsym0_le_symη : Spin.spinDeltaBestSymInt a Ω₀ ≤ Spin.spinDeltaBestSymInt a Ωη := by
      unfold Spin.spinDeltaBestSymInt
      linarith [hG_symη.2 (spinConstrainedSymIntGaps_mono_eta ha0 hη hG_sym0.1)]
    have hsym0_le_int0 : Spin.spinDeltaBestSymInt a Ω₀ ≤ Spin.spinDeltaBestInt a Ω₀ := by
      unfold Spin.spinDeltaBestSymInt Spin.spinDeltaBestInt
      linarith [hG_int0.2 (spinConstrainedSymIntGaps_subset_intGaps a Ω₀ hG_sym0.1)]
    have hint0_le_intη : Spin.spinDeltaBestInt a Ω₀ ≤ Spin.spinDeltaBestInt a Ωη := by
      unfold Spin.spinDeltaBestInt
      linarith [hG_intη.2 (spinConstrainedIntGaps_mono_eta ha0 hη hG_int0.1)]
    have hsymη_le_intη : Spin.spinDeltaBestSymInt a Ωη ≤ Spin.spinDeltaBestInt a Ωη := by
      unfold Spin.spinDeltaBestSymInt Spin.spinDeltaBestInt
      linarith [hG_intη.2 (spinConstrainedSymIntGaps_subset_intGaps a Ωη hG_symη.1)]
    have hintη_le_realη : Spin.spinDeltaBestInt a Ωη ≤ Spin.spinDeltaBestReal a Ωη := by
      unfold Spin.spinDeltaBestInt Spin.spinDeltaBestReal; linarith
    have hBpos : 0 < Spin.spinCertifiedThr a Ωη ∅ := lt_of_lt_of_le hpos_intη hle_realη
    have h12a : 12 * a = c - 1 := by rw [ha_def]; ring
    have hshift : 12 * virasoroProblem.totalShift ≤ 12 * a := by
      rw [virasoroProblem_totalShift]; linarith
    have hreal_le_spinless : Spin.spinDeltaBestReal a Ωη ≤ virasoroProblem.Delta_best (c - 1) := by
      have hup := Spin.SpinZ.certifiedThr_Delta_best_le ha2 hη hBpos hshift
      rwa [h12a] at hup
    obtain ⟨_, _, _, _, hvir, _⟩ := hS4 (c := c) h3
    exact ⟨hlow, hsym0_le_symη, hsym0_le_int0, hint0_le_intη, hsymη_le_intη,
      hintη_le_realη, hreal_le_spinless, hvir, hG_intη, hG_symη⟩
  refine ⟨Cp, fun ε hε => ?_, ?_⟩
  · obtain ⟨c₀, hc₀⟩ := hmain_at ε hε
    exact ⟨c₀, fun c hc => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ := hc₀ c hc
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
  · obtain ⟨c₁, hc₁⟩ := hmain_at 1 one_pos
    exact ⟨c₁, fun c hc => by
      obtain ⟨_, _, _, _, _, _, _, _, h9, h10⟩ := hc₁ c hc
      exact ⟨h9, h10⟩⟩

/-- **Exact `o(c'^{1/3})` limit form of `int:int-spin-eq`**: for every `η ≥ 0` (in particular
`η = 0` for `Ω_0^ℤ` and `η = 1 / 2` for `Ω_u = Ω_{-1/2}^ℤ`), both `Δ_best^ℤ(Ω_{-η}^ℤ)` and
`Δ_best^{ℤ,sym}(Ω_{-η}^ℤ)` satisfy
`(Δ_best - (c'/Λ_V + A_opt c'^{1/3})) / c'^{1/3} → 0` as `c → ∞`. -/
theorem int6_int_spin_tendsto (hSlack : SpinZSlackL8) {η : ℝ} (hη : 0 ≤ η) :
    Tendsto (fun c : ℝ =>
      (Spin.spinDeltaBestInt ((c - 1) / 12) (Spin.SpinZ.spinIntSet ((c - 1) / 12) η) -
        ((c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3))) / (c - 1) ^ ((1 : ℝ) / 3))
      atTop (𝓝 0) ∧
    Tendsto (fun c : ℝ =>
      (Spin.spinDeltaBestSymInt ((c - 1) / 12) (Spin.SpinZ.spinIntSet ((c - 1) / 12) η) -
        ((c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3))) / (c - 1) ^ ((1 : ℝ) / 3))
      atTop (𝓝 0) := by
  obtain ⟨Cp, hsand, _⟩ := int6_int_spin hSlack hη
  have hshift : Tendsto (fun c : ℝ => c - 1) atTop atTop := by
    have : (fun c : ℝ => c - 1) = fun c => c + (-1) := by ext c; ring
    rw [this]; exact tendsto_id.atTop_add tendsto_const_nhds
  have hpow_top : Tendsto (fun c : ℝ => (c - 1) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hshift
  have hprove : ∀ f : ℝ → ℝ,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
        (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤ f c ∧
        f c ≤ (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp) →
      Tendsto (fun c : ℝ =>
        (f c - ((c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3))) / (c - 1) ^ ((1 : ℝ) / 3))
        atTop (𝓝 0) := by
    intro f hf
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have h1 := hf (ε / 2) hε2
    have h2 : ∀ᶠ c : ℝ in atTop, |Cp| / (ε / 2) + 1 ≤ (c - 1) ^ ((1 : ℝ) / 3) :=
      hpow_top.eventually_ge_atTop (|Cp| / (ε / 2) + 1)
    have h3 : ∀ᶠ c : ℝ in atTop, (2 : ℝ) ≤ c := eventually_ge_atTop 2
    obtain ⟨c₀, hc₀⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
    refine ⟨c₀, fun c hc => ?_⟩
    obtain ⟨⟨hlo, hhi⟩, hpow_ge, hc2⟩ := hc₀ c hc
    have hcp : 0 < (c - 1) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hcp, div_lt_iff₀ hcp]
    rw [abs_lt]
    have hCp_lt : Cp < ε * (c - 1) ^ ((1 : ℝ) / 3) := by
      have hle1 : |Cp| / (ε / 2) < (c - 1) ^ ((1 : ℝ) / 3) := by linarith
      have hle2 : |Cp| < (c - 1) ^ ((1 : ℝ) / 3) * (ε / 2) := (div_lt_iff₀ hε2).mp hle1
      have hle3 : Cp ≤ |Cp| := le_abs_self Cp
      nlinarith
    constructor <;> nlinarith
  constructor
  · refine hprove _ fun ε hε => ?_
    obtain ⟨c₀, hc₀⟩ := hsand ε hε
    refine Filter.eventually_atTop.mpr ⟨c₀, fun c hc => ?_⟩
    obtain ⟨h1, _, h3, h4, _, h6, h7, h8⟩ := hc₀ c hc
    exact ⟨by linarith, by linarith⟩
  · refine hprove _ fun ε hε => ?_
    obtain ⟨c₀, hc₀⟩ := hsand ε hε
    refine Filter.eventually_atTop.mpr ⟨c₀, fun c hc => ?_⟩
    obtain ⟨h1, h2, _, _, h5, h6, h7, h8⟩ := hc₀ c hc
    exact ⟨by linarith, by linarith⟩

/-- **Airy quadrature tower marginal (`int:int-spin`, final paragraph, via `sd:R` / `spinDR`)**:
1. *(Unconditional marginal rigidity)*: for any sequence `c_j → ∞` (`c_j ≥ 25`) and integer-spin
   crossing measures `ν_j` on `Ω_0^ℤ(τ_j)` (`τ_j > 0`) satisfying `GapCondition (c_j - 1) τ_j`,
   their dimension marginals `(t_L + t_R)_* ν_j` satisfy `SigmaConclusion` (including vague
   convergence to `airyMeasure`).
2. *(Existence conditional on `SpinZSlackL8`)*: for every sequence `c_j → ∞` (`c_j ≥ 25`), there
   exists a sequence of gaps `τ_j > 0` satisfying `GapCondition (c_j - 1) τ_j` and swap-invariant
   integer-counting `PSL(2, ℤ)` crossing spectra `ν_j` on `Ω_0^ℤ(τ_j)` (whose dimension marginals
   therefore satisfy `SigmaConclusion`). -/
theorem int6_airy_quadrature_tower (hSlack : SpinZSlackL8) :
    (∀ (cSeq τSeq : ℕ → ℝ),
      Tendsto cSeq atTop atTop →
      (∀ j, 25 ≤ cSeq j) →
      (∀ j, 0 < τSeq j) →
      GapCondition (fun j => cSeq j - 1) τSeq →
      ∀ (meas : ∀ j, Spin.SpinCrossingMeasureOn ((cSeq j - 1) / 12) (Spin.integerSpinCone (τSeq j))),
        SigmaConclusion (fun j =>
          spectralMeasure virasoroProblem (cSeq j - 1) (Spin.spinRadMarginal (meas j).ν))) ∧
    (∀ (cSeq : ℕ → ℝ),
      Tendsto cSeq atTop atTop →
      (∀ j, 25 ≤ cSeq j) →
      ∃ (j₀ : ℕ) (τSeq : ℕ → ℝ)
        (meas : ∀ j, Spin.SpinCrossingMeasureOn ((cSeq (j + j₀) - 1) / 12)
          (Spin.integerSpinCone (τSeq j))),
        (∀ j, 0 < τSeq j) ∧
        (∀ j, IsIntegerCounting (meas j).ν ∧ Spin.IsSwapInvariantMeasure (meas j).ν) ∧
        GapCondition (fun j => cSeq (j + j₀) - 1) τSeq ∧
        SigmaConclusion (fun j =>
          spectralMeasure virasoroProblem (cSeq (j + j₀) - 1) (Spin.spinRadMarginal (meas j).ν))) := by
  have hrig : ∀ (cSeq τSeq : ℕ → ℝ),
      Tendsto cSeq atTop atTop →
      (∀ j, 25 ≤ cSeq j) →
      (∀ j, 0 < τSeq j) →
      GapCondition (fun j => cSeq j - 1) τSeq →
      ∀ (meas : ∀ j, Spin.SpinCrossingMeasureOn ((cSeq j - 1) / 12) (Spin.integerSpinCone (τSeq j))),
        SigmaConclusion (fun j =>
          spectralMeasure virasoroProblem (cSeq j - 1) (Spin.spinRadMarginal (meas j).ν)) := by
    intro cSeq τSeq hc hc25 hτ hgap meas
    let meas' : ∀ j, Spin.SpinCrossingMeasureOn ((cSeq j - 1) / 12)
        (Spin.spinConeB 0 ∩ {p : ℝ × ℝ | τSeq j ≤ p.1 + p.2}) := fun j =>
      { ν := (meas j).ν
        supp := by
          refine measure_mono_null (compl_subset_compl.mpr ?_) (meas j).supp
          rintro p ⟨⟨hp1, hp2, hsum⟩, _⟩
          exact ⟨⟨by linarith, by linarith⟩, hsum⟩
        finite_laplace := (meas j).finite_laplace
        crossing := (meas j).crossing }
    exact Spin.spinDR cSeq τSeq (fun _ => 0) hc hc25 hτ (fun _ => le_rfl) hgap meas'
  refine ⟨hrig, ?_⟩
  classical
  intro cSeq hc hc25
  -- For each `k : ℕ`, get a threshold `C k` above which `ε_k = 1 / (k + 1)` gives a swap-invariant
  -- integer spectrum on `Ω_0^ℤ(T_{ε_k})` with `T_{ε_k} ≥ 1`.
  have hex_k : ∀ k : ℕ, ∃ C : ℝ, ∀ c : ℝ, C ≤ c →
      1 ≤ spinZGapThr c (1 / ((k : ℝ) + 1)) ∧
      ∃ meas : Spin.SpinCrossingMeasureOn ((c - 1) / 12)
          (Spin.integerSpinCone (spinZGapThr c (1 / ((k : ℝ) + 1)))),
        IsIntegerCounting meas.ν ∧ Spin.IsSwapInvariantMeasure meas.ν := by
    intro k
    have hεk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨c₁, hc₁⟩ := int6_exists_swap_int_spectrum hSlack (1 / ((k : ℝ) + 1)) hεk
    obtain ⟨c₂, hc₂⟩ := Filter.eventually_atTop.mp (eventually_spinZGapThr_ge (1 / ((k : ℝ) + 1)))
    refine ⟨max c₁ c₂, fun c hc => ?_⟩
    obtain ⟨meas, hint, hsw, _⟩ := hc₁ c (le_trans (le_max_left _ _) hc)
    exact ⟨(hc₂ c (le_trans (le_max_right _ _) hc)).2, meas, hint, hsw⟩
  choose C hC using hex_k
  -- Make `C` nondecreasing via `C' k = max_{i ≤ k} C i`, and pick `N k` with `∀ j ≥ N k, C' k ≤ cSeq j`.
  let C' : ℕ → ℝ := fun k => Nat.rec (C 0) (fun m acc => max acc (C (m + 1))) k
  have hC_le_C' : ∀ k, C k ≤ C' k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hC'_mono : Monotone C' := monotone_nat_of_le_succ fun m => le_max_left _ _
  have hNk : ∀ k : ℕ, ∃ N : ℕ, ∀ j : ℕ, N ≤ j → C' k ≤ cSeq j := fun k =>
    Filter.eventually_atTop.mp (hc.eventually_ge_atTop (C' k))
  choose N hN using hNk
  -- Strictly increasing schedule `M k` with `N k ≤ M k`.
  let M : ℕ → ℕ := fun k => Nat.rec (N 0) (fun m acc => max (acc + 1) (N (m + 1))) k
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun m =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_le_M : ∀ k, N k ≤ M k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  set j₀ := M 0 with hj₀_def
  -- For `j : ℕ`, let `k(j)` be the largest `k` with `M k ≤ j + j₀`.
  have hk_ex : ∀ j : ℕ, ∃ k : ℕ, M k ≤ j + j₀ ∧ ∀ m : ℕ, M m ≤ j + j₀ → m ≤ k := by
    intro j
    have hfin : Set.Finite {m : ℕ | M m ≤ j + j₀} :=
      (Set.finite_Iic (j + j₀)).subset fun m hm => (hM_strict.id_le m).trans hm
    have hne : hfin.toFinset.Nonempty := ⟨0, hfin.mem_toFinset.mpr (Nat.le_add_left j₀ j)⟩
    refine ⟨hfin.toFinset.max' hne, hfin.mem_toFinset.mp (Finset.max'_mem _ hne), fun m hm =>
      Finset.le_max' _ m (hfin.mem_toFinset.mpr hm)⟩
  choose kOf hM_kOf hkOf_ge using hk_ex
  have hkOf_ge' : ∀ k j : ℕ, M k ≤ j + j₀ → k ≤ kOf j := fun k j hMk => hkOf_ge j k hMk
  have hc_ge : ∀ j : ℕ, C (kOf j) ≤ cSeq (j + j₀) := fun j =>
    (hC_le_C' (kOf j)).trans (hN (kOf j) (j + j₀) ((hN_le_M (kOf j)).trans (hM_kOf j)))
  let τSeq : ℕ → ℝ := fun j => spinZGapThr (cSeq (j + j₀)) (1 / ((kOf j : ℝ) + 1))
  have hspec : ∀ j : ℕ, 1 ≤ τSeq j ∧
      ∃ meas : Spin.SpinCrossingMeasureOn ((cSeq (j + j₀) - 1) / 12) (Spin.integerSpinCone (τSeq j)),
        IsIntegerCounting meas.ν ∧ Spin.IsSwapInvariantMeasure meas.ν :=
    fun j => hC (kOf j) (cSeq (j + j₀)) (hc_ge j)
  choose hτ1 meas hmeas_prop using hspec
  have hτpos : ∀ j, 0 < τSeq j := fun j => lt_of_lt_of_le one_pos (hτ1 j)
  have hgap : GapCondition (fun j => cSeq (j + j₀) - 1) τSeq := by
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
    refine Filter.eventually_atTop.mpr ⟨M K, fun j hj => ?_⟩
    have hMk : M K ≤ j + j₀ := hj.trans (Nat.le_add_right j j₀)
    have hK_le : K ≤ kOf j := hkOf_ge' K j hMk
    have hε_le : 1 / ((kOf j : ℝ) + 1) ≤ δ := by
      have hK1 : (1 / δ) < (kOf j : ℝ) + 1 := by
        have : (K : ℝ) ≤ (kOf j : ℝ) := Nat.cast_le.mpr hK_le
        linarith
      have hpos1 : (0 : ℝ) < (kOf j : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hpos1]
      have := (div_lt_iff₀ hδ).mp hK1
      linarith
    have hpow_nn : 0 ≤ (cSeq (j + j₀) - 1) ^ ((1 : ℝ) / 3) :=
      Real.rpow_nonneg (by linarith [hc25 (j + j₀)]) _
    show TStar (cSeq (j + j₀) - 1) - δ * (cSeq (j + j₀) - 1) ^ ((1 : ℝ) / 3) ≤ τSeq j
    dsimp only [τSeq]
    rw [spinZGapThr_eq_TStar_sub]
    have := mul_le_mul_of_nonneg_right hε_le hpow_nn
    linarith
  have hc_shift : Tendsto (fun j => cSeq (j + j₀)) atTop atTop :=
    hc.comp (tendsto_add_atTop_nat j₀)
  refine ⟨j₀, τSeq, meas, hτpos, hmeas_prop, hgap,
    hrig (fun j => cSeq (j + j₀)) τSeq hc_shift (fun j => hc25 (j + j₀)) hτpos hgap meas⟩

/-! ### Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.spinZLowerBound_of_slackL8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.spinZLowerBound_of_slackL8

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.residual_majorant_budget_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.residual_majorant_budget_pos

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int5_lat_reserve_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int5_lat_reserve_at

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int5_lat_reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int5_lat_reserve

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_exists_int_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_exists_int_spectrum

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_exists_swap_int_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_exists_swap_int_spectrum

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_int_spin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_int_spin

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_int_spin_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_int_spin_tendsto

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_airy_quadrature_tower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_airy_quadrature_tower

end FormalResearch.ModularBootstrap.Integrality.Lattice
