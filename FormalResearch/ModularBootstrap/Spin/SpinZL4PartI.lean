module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL4
public import FormalResearch.ModularBootstrap.Spin.SpinZL4NuVShift
public import FormalResearch.ModularBootstrap.Spin.SpinZL4PartIa
public import FormalResearch.ModularBootstrap.Spin.SpinZL4PartIb
public import FormalResearch.ModularBootstrap.Spin.SpinZL4PartIc

/-!
# SPIN-Z Part L (L7): Part I against `dν_V`, the combination of cases (a), (b), (c)

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.4 (`spinnotes:L4`),
Part I against `dν_V`, cases (a) `Δ' ≤ 5·10⁻⁵`, (b) medium spin, (c) `Δ' ≥ 0.072`; the transfer from
the pointwise slice bound to the `ν_V`-integral is `partISum_nuV_le_of_slice` (`SpinZL4NuVShift`).

**Named hypothesis.**  `L4PartIBoxSlice` is the slice bound of case (b)(ii)-(iii), `Δ' ∈
[5·10⁻⁵, 0.072]` and `0.24 a ≤ t' < T_cut`.  It is **not proved in Lean**: the paper obtains it from
the box symbol `e^{aQ}` of `K.4`(2)-(3) (`tip_average` with the circle bound for the polynomial
family), the monotone-in-`κ̃` argument of `spinnotes:L4` (b)(i)-(iii) and the explicit edge
Lipschitz constant `C_{Δ'} = 4 + 4/(3 √Δ')`.  The circle bound is generic (`SpinZL6CircleGen`) and holds
for the `K.4`(2) symbol `P_{K,0}` (`pk0BoxRows`, `SpinZL6CircleBox`, with the slit transport
`isSlitMajCauchy_mono`); the `K.4`(3) polynomial family, the edge transport and the assembly into
the slice bound are not formalised (the explicit edge Lipschitz constant is `lEdgeD_envelope_lipschitz`,
`SpinZL4Edge`, not yet bridged to `edgeQuad`).  The sub-case `t' < 0.24 a` of (b) is proved
(`l4PartISlice_b1`, `SpinZL4PartIb`).

**Proved** (guards `[propext, Classical.choice, Quot.sound]`; assumes `SpinZEnclosures`, and
`L4PartIBoxSlice` where stated):
* `l4PartISlice_all`: the slice bound for all `Δ'`.
* `l4PartINuV_of_box`: `L4PartINuV` from `L4PartIBoxSlice`.
* `spinZ_L4_of_box`, `spinZ_L4_core_of_box`, `spinZ_L4_thr_of_box`, `spinZ_L4_gap_of_box`: Lemma
  L.4 with inputs `SpinZAuxEnclosure`, `SpinZEnclosures` and `L4PartIBoxSlice` only.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- **Case (b)(ii)-(iii) of Part I (named hypothesis, not proved in Lean).**  For every `D` there
are `K₀ ≥ 1`, `C ≥ 0` such that for every `K ≥ K₀` there is `a₀` with: for `a ≥ a₀`,
`Φ ∈ SpinTestClass a`, `x ∈ Ω_0^ℤ` and every shift `n` with `5·10⁻⁵ ≤ Δ' ≤ 0.072` and
`0.24 a ≤ t' < T_cut`, `partITerm Φ T_cut x n ≤ C a^{-D} M[Φ] e^{-2Y(x')}`.  The paper proves this in
`spinnotes:L4` (b)(i)-(iii) from the box symbol of `K.4`(2)-(3), the tip average with the circle
bound for the polynomial family, and the edge Lipschitz bound `C_{Δ'} = 4 + 4/(3√Δ')`
(`lEdgeD_envelope_lipschitz`). -/
def L4PartIBoxSlice : Prop :=
  ∀ D : ℝ, ∃ K0 C : ℝ, 1 ≤ K0 ∧ 0 ≤ C ∧ ∀ K : ℝ, K0 ≤ K → ∃ a0 : ℝ, ∀ a : ℝ, a0 ≤ a →
    ∀ Φ : ℝ × ℝ → ℝ, SpinTestClass a Φ → ∀ x ∈ narOmega, ∀ n : ℕ × ℕ × ℕ,
      5 / 100000 ≤ partIDelta a x n → partIDelta a x n ≤ 72 / 1000 →
      24 / 100 * a ≤ (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) →
      (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) <
        l4Tcut K a →
      partITerm Φ (l4Tcut K a) x n ≤
        (C * a ^ (-D) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
          Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
            √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)))))))

lemma partITerm_eq_zero_of_ge {Φ : ℝ × ℝ → ℝ} {Tcut : ℝ} {x : ℝ × ℝ} {n : ℕ × ℕ × ℕ}
    (h : Tcut ≤ (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))) :
    partITerm Φ Tcut x n = 0 := by
  simp [partITerm, not_lt.2 h]

/-- **The Part I slice bound for all `Δ'`** (`spinnotes:L4`, cases (a)-(c)): the `hslice` bound of
`partISum_nuV_le_of_slice` with `β = C a^{-D} M[Φ]`, from `l4PartISlice_a`, `l4PartISlice_b1`,
`l4PartISlice_c` and the named hypothesis `L4PartIBoxSlice`. -/
theorem l4PartISlice_all (E : SpinZEnclosures) (hB : L4PartIBoxSlice) :
    ∀ D : ℝ, ∃ K0 C : ℝ, 1 ≤ K0 ∧ 0 ≤ C ∧ ∀ K : ℝ, K0 ≤ K → ∃ a0 : ℝ, ∀ a : ℝ, a0 ≤ a →
      ∀ Φ : ℝ × ℝ → ℝ, SpinTestClass a Φ → ∀ x ∈ narOmega, ∀ n : ℕ × ℕ × ℕ,
        partITerm Φ (l4Tcut K a) x n ≤
          (C * a ^ (-D) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
              √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) := by
  intro D
  obtain ⟨Ka, Ca, hKa, hCa, hA⟩ := l4PartISlice_a E D
  obtain ⟨Kc, Cc, hKc, hCc, hCs⟩ := l4PartISlice_c E D
  obtain ⟨Kb, Cb, hKb, hCb, hBs⟩ := hB D
  obtain ⟨C1, c1, q1, hC1, hc1, h1⟩ := l4PartISlice_b1
  set nD : ℕ := ⌈max D 0⌉₊ with hnD
  set Cm : ℝ := max (max (max Ca Cc) Cb) 1 with hCm
  have hCaCm : Ca ≤ Cm := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hCcCm : Cc ≤ Cm :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hCbCm : Cb ≤ Cm := le_trans (le_max_right _ _) (le_max_left _ _)
  have h1Cm : 1 ≤ Cm := le_max_right _ _
  refine ⟨max (max Ka Kc) Kb, Cm, ?_, le_trans zero_le_one h1Cm, ?_⟩
  · exact le_trans hKa (le_trans (le_max_left _ _) (le_max_left _ _))
  intro K hK
  obtain ⟨aA, haA⟩ := hA K (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK)
  obtain ⟨aC, haC⟩ := hCs K (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK)
  obtain ⟨aB, haB⟩ := hBs K (le_trans (le_max_right _ _) hK)
  have e1 := poly_exp_small (q1 + nD) hc1 C1 (ε := 1) one_pos
  obtain ⟨a1, ha1⟩ := eventually_atTop.1 (e1.and (eventually_ge_atTop (100 : ℝ)))
  refine ⟨max (max aA aC) (max aB a1), ?_⟩
  intro a ha Φ hΦ x hx n
  have haA' : aA ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have haC' : aC ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have haB' : aB ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have ha1' : a1 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  obtain ⟨hpe, ha100⟩ := ha1 a ha1'
  have ha0 : 0 < a := by linarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  set Ye : ℝ := Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
    √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) with hYe
  have hYe0 : 0 < Ye := Real.exp_pos _
  have hrp : 0 ≤ a ^ (-D) := Real.rpow_nonneg ha0.le _
  have hmono : ∀ C' : ℝ, C' ≤ Cm → (C' * a ^ (-D) * M) * Ye ≤ (Cm * a ^ (-D) * M) * Ye :=
    fun C' h => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hrp) hM0) hYe0.le
  by_cases hsmall : partIDelta a x n ≤ 5 / 100000
  · exact (haA a haA' Φ hΦ x hx n hsmall).trans (hmono _ hCaCm)
  by_cases hlarge : 72 / 1000 ≤ partIDelta a x n
  · exact (haC a haC' Φ hΦ x hx n hlarge).trans (hmono _ hCcCm)
  rw [not_le] at hsmall hlarge
  by_cases h24 : (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) <
      24 / 100 * a
  · have hinv : (a ^ nD)⁻¹ ≤ a ^ (-D) := rpow_neg_ge_inv_pow (by linarith)
    have hX : C1 * a ^ q1 * Real.exp (-(c1 * a)) ≤ a ^ (-D) := by
      refine le_trans ?_ hinv
      rw [← one_div, le_div_iff₀ (by positivity)]
      have : C1 * a ^ q1 * Real.exp (-(c1 * a)) * a ^ nD =
          C1 * (a ^ (q1 + nD) * Real.exp (-(c1 * a))) := by rw [pow_add]; ring
      rw [this]; exact hpe
    calc partITerm Φ (l4Tcut K a) x n
        ≤ C1 * a ^ q1 * Real.exp (-(c1 * a)) * M * Ye := h1 ha100 hΦ hx n hlarge.le h24
      _ ≤ a ^ (-D) * M * Ye :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX hM0) hYe0.le
      _ ≤ (Cm * a ^ (-D) * M) * Ye := by
          have : a ^ (-D) ≤ Cm * a ^ (-D) := le_mul_of_one_le_left hrp h1Cm
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hM0) hYe0.le
  · by_cases hcut : (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) <
        l4Tcut K a
    · exact (haB a haB' Φ hΦ x hx n hsmall.le hlarge.le (not_lt.1 h24) hcut).trans
        (hmono _ hCbCm)
    · rw [partITerm_eq_zero_of_ge (not_lt.1 hcut)]
      have : 0 ≤ Cm * a ^ (-D) * M := mul_nonneg (mul_nonneg (le_trans zero_le_one h1Cm) hrp) hM0
      exact mul_nonneg this hYe0.le

/-- **`L4PartINuV` from the named case-(b) slice hypothesis `L4PartIBoxSlice`** (`spinnotes:L4`,
Part I against `dν_V`): `l4PartISlice_all` with `D + 6`, transferred by
`partISum_nuV_le_of_slice` (the polynomial factor is `≤ 32 a⁶`). -/
theorem l4PartINuV_of_box (E : SpinZEnclosures) (hB : L4PartIBoxSlice) : L4PartINuV := by
  intro D
  obtain ⟨K0, C, hK0, hC, h⟩ := l4PartISlice_all E hB (D + 6)
  refine ⟨K0, 1024 * π ^ 4 * C, hK0, by positivity, fun K hK => ?_⟩
  obtain ⟨a1, h1⟩ := h K hK
  have hev : ∀ᶠ a : ℝ in atTop, 216 ≤ a ∧ l4Delta K a < 1 / 100 := by
    filter_upwards [eventually_ge_atTop (216 : ℝ), (delta_tendsto (K := K)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))] with a h1 h2 using ⟨h1, h2⟩
  obtain ⟨a2, h2⟩ := eventually_atTop.1 hev
  refine ⟨max a1 a2, fun a ha Φ hΦ => ?_⟩
  obtain ⟨h216, hδ⟩ := h2 a (le_trans (le_max_right _ _) ha)
  have ha0 : 0 < a := by linarith
  have hδ0 : 0 ≤ l4Delta K a := l4Delta_nonneg (by linarith) (by linarith)
  have hκ := kappaStar_sub_pos
  have hκ1 := kappaStar_lt_one
  have hT0 : 0 < l4T K a := by rw [l4T_eq_kappa]; exact mul_pos (by linarith) ha0
  have hTa : l4T K a ≤ a := by rw [l4T_eq_kappa]; nlinarith
  have hTc0 : 0 ≤ l4Tcut K a := by rw [l4Tcut_eq_kappa]; exact mul_nonneg (by linarith) ha0.le
  have hTca : l4Tcut K a ≤ a := by rw [l4Tcut_eq_kappa]; nlinarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hrp : 0 ≤ a ^ (-(D + 6)) := Real.rpow_nonneg ha0.le _
  have hβ : 0 ≤ C * a ^ (-(D + 6)) * M := mul_nonneg (mul_nonneg hC hrp) hM0
  obtain ⟨hint, hle⟩ := partISum_nuV_le_of_slice (a := a) (T := l4T K a) (Tcut := l4Tcut K a)
    (β := C * a ^ (-(D + 6)) * M) (by linarith) hT0 hβ hΦ
    (fun x hx n _ => h1 a (le_trans (le_max_left _ _) ha) Φ hΦ x hx.1 n)
  refine ⟨hint, hle.trans ?_⟩
  -- the polynomial factor
  have hX : ((⌈l4Tcut K a⌉₊ : ℝ) + 1) ≤ 2 * a := by
    have := Nat.ceil_lt_add_one hTc0
    linarith
  have hY : 2 * (⌈l4T K a⌉₊ : ℝ) + 1 ≤ 4 * a := by
    have := Nat.ceil_lt_add_one hT0.le
    linarith
  have hX0 : 0 ≤ ((⌈l4Tcut K a⌉₊ : ℝ) + 1) := by positivity
  have hY0 : 0 ≤ 2 * (⌈l4T K a⌉₊ : ℝ) + 1 := by positivity
  have hP : l4T K a * ((⌈l4Tcut K a⌉₊ : ℝ) + 1) ^ 3 * l4T K a * (2 * (⌈l4T K a⌉₊ : ℝ) + 1) ≤
      32 * a ^ 6 := by
    calc l4T K a * ((⌈l4Tcut K a⌉₊ : ℝ) + 1) ^ 3 * l4T K a * (2 * (⌈l4T K a⌉₊ : ℝ) + 1)
        ≤ a * (2 * a) ^ 3 * a * (4 * a) := by gcongr
      _ = 32 * a ^ 6 := by ring
  have hrpow : a ^ 6 * a ^ (-(D + 6)) = a ^ (-D) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha0]
    congr 1; push_cast; ring
  calc 32 * π ^ 4 * l4T K a * ((⌈l4Tcut K a⌉₊ : ℝ) + 1) ^ 3 * (C * a ^ (-(D + 6)) * M) *
        l4T K a * (2 * (⌈l4T K a⌉₊ : ℝ) + 1)
      = 32 * π ^ 4 * (l4T K a * ((⌈l4Tcut K a⌉₊ : ℝ) + 1) ^ 3 * l4T K a *
          (2 * (⌈l4T K a⌉₊ : ℝ) + 1)) * (C * a ^ (-(D + 6)) * M) := by ring
    _ ≤ 32 * π ^ 4 * (32 * a ^ 6) * (C * a ^ (-(D + 6)) * M) := by gcongr
    _ = 1024 * π ^ 4 * C * (a ^ 6 * a ^ (-(D + 6))) * M := by ring
    _ = 1024 * π ^ 4 * C * a ^ (-D) * M := by rw [hrpow]

/-- **Lemma L.4 (`spinnotes:L4`), non-existence form**, with the named hypothesis
`L4PartIBoxSlice` as the only Part I input beyond `SpinZEnclosures`. -/
theorem spinZ_L4_core_of_box (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    (hB : L4PartIBoxSlice) :
    ∃ K c0 : ℝ, 1 ≤ K ∧ ∀ a : ℝ, c0 ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      (∀ p ∈ narOmega, l4T K a ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) →
      spinPhiVac a Φ + (1 / 2) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) ≤ 0 :=
  spinZ_L4_core E (l4PartINuV_of_box E' hB)

/-- **Lemma L.4 (`spinnotes:L4`) in the form of the paper**, from `SpinZAuxEnclosure`,
`SpinZEnclosures` and `L4PartIBoxSlice`. -/
theorem spinZ_L4_of_box (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) (hB : L4PartIBoxSlice) :
    ∃ K c0 : ℝ, 1 ≤ K ∧ ∀ a : ℝ, c0 ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      0 ≤ spinPhiVac a Φ → 0 < ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) →
      ¬ ∀ p ∈ narOmega,
        kappaStar * a - K * a ^ ((1 : ℝ) / 3) * Real.log a ^ ((2 : ℝ) / 3) ≤ p.1 + p.2 →
          0 ≤ spinEvalT Φ p :=
  spinZ_L4 E (l4PartINuV_of_box E' hB)

/-- `spinZ_L4_thr` from `SpinZAuxEnclosure`, `SpinZEnclosures` and `L4PartIBoxSlice`. -/
theorem spinZ_L4_thr_of_box (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    (hB : L4PartIBoxSlice) :
    ∃ K c0 : ℝ, 1 ≤ K ∧ ∀ a : ℝ, c0 ≤ a →
      {T : ℝ | 0 < T ∧ ∃ Φ, SpinIsFeasible (SpinTestClass a) integerSpinCone a T Φ}.Nonempty →
      kappaStar * a - K * a ^ ((1 : ℝ) / 3) * Real.log a ^ ((2 : ℝ) / 3) ≤
        spinThrInf (SpinTestClass a) integerSpinCone a :=
  spinZ_L4_thr E (l4PartINuV_of_box E' hB)

/-- `spinZ_L4_gap` from `SpinZAuxEnclosure`, `SpinZEnclosures` and `L4PartIBoxSlice`. -/
theorem spinZ_L4_gap_of_box (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    (hB : L4PartIBoxSlice) :
    ∃ K c0 : ℝ, 1 ≤ K ∧ ∀ c : ℝ, c0 ≤ c →
      {T : ℝ | 0 < T ∧ ∃ Φ, SpinIsFeasible (SpinTestClass ((c - 1) / 12)) integerSpinCone
        ((c - 1) / 12) T Φ}.Nonempty →
      (1 + kappaStar) * ((c - 1) / 12) - K * ((c - 1) / 12) ^ ((1 : ℝ) / 3) *
          Real.log ((c - 1) / 12) ^ ((2 : ℝ) / 3) ≤ spinDeltaInt c :=
  spinZ_L4_gap E (l4PartINuV_of_box E' hB)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartISlice_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartISlice_all

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartINuV_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartINuV_of_box

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_core_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_core_of_box

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_of_box

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_thr_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_thr_of_box

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_gap_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_gap_of_box

end FormalResearch.ModularBootstrap.Spin.SpinZ
