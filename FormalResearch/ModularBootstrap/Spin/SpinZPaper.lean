module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL8Corollaries
public import FormalResearch.ModularBootstrap.Spin.SpinZL4BoxSlice
public import FormalResearch.ModularBootstrap.Spin.SpinZK29

/-!
# SPIN-Z: the headline statements of Paper II, in the paper's form, from the certificate hypotheses

Paper II: `CFT/modular_bootstrap/paper/spinning_integer_overview.tex` (`isl:main`, `isl:finite`),
`spinning_integer_liouville.tex` (`spinnotes:L4`), `spinning_integer_exact_slope.tex` (`spinnotes:K4a`).

Every theorem here is a repackaging of declarations proved elsewhere (`SpinZL8Corollaries`,
`SpinZL4BoxSlice`, `SpinZK29`, `SpinZWider`) so that the statement is the paper's.  The only inputs are the
computer-assisted enclosure hypotheses, explicit arguments, not postulated:

* `SpinZEnclosures` (`Spin/SpinZEnclosures.lean`, fields `k1_pos`, `k1_edge`, `k1_slit`, `k2_slit`,
  `k2_edge`, `k2_wiener`, `k3_cover`, `k4a_quad`, `k4a_far`).  Certificate scripts, all in
  `CFT/modular_bootstrap/code/` of QIprojects: `certify_spinning_integer_small_delta.py` (K.4(1): Arb edge
  enclosure, Checks 1-4), `verify_spinning_integer_finite_slit.py` and
  `verify_spinning_integer_slit_tail.py` (exact-rational whole-slit envelope),
  `verify_spinning_integer_pf_unregularized.py` (K.4(2), exact rational),
  `certify_spinning_integer_exact_slope.py` (K.4(3), Arb box cover), and
  `verify_spinning_integer_k4_exact_checks.py` (K.4a, exact rational).
* `SpinZAuxEnclosure` (same file): `verify_spinning_integer_aux_analytic.py` (the sixteen endpoint bounds
  `eq:K-aux3`, exact rational).
* `SpinZK4aPoint` (below): the single point bound `f_kappa(0.072) < -0.005` for every `kappa` in the
  range, which `verify_spinning_integer_k4_exact_checks.py` (Check 6a) certifies and `k4a_far` carries only at
  `kappa_*`; needed only for the literal `spinnotes:K4a`(2).

Statements.
* `isl_main_paper`: `isl:main`, both test classes (`B` for every `eta >= 0`, `Abar` for `0 <= eta < 1/2`), with
  `Cp` and `c0` independent of `eta` (as the paper says "the error bounds are independent of `eta`"), the
  attainment/swap-invariant measure clause and the leading-slope estimate of `spinnotes:L4`.
* `spinZ_L4_paper`: `spinnotes:L4`, including the three wider-cone classes `B`, `Abar`, `Abar^J`.
* `isl_finite_paper`: `isl:finite` (a), (b), (c); (b) and (c) are for the order-`N` programme on the odd Laguerre
  space `spinOddLagPolySpace N`, not for derivative functionals (the paper's Cayley identification of the two is
  not formalised).
* `spinZ_K4a_paper`: `spinnotes:K4a` (1) and (2).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.Spin

/-! ### Feasibility on the integer-spin cone and the wider-cone comparison -/

/-- For `a >= 2` the strict primal problem of `Abar` on the Liouville integer-spin cone is feasible (so its
infimum is not the junk value of an empty `sInf`): a certified test of `B` lifts to `Abar`. -/
theorem spinIntFeasible_nonempty {a : ℝ} (ha : 2 ≤ a) :
    {T : ℝ | 0 < T ∧ ∃ Φ, SpinIsFeasible (SpinTestClass a) integerSpinCone a T Φ}.Nonempty := by
  have hB : 0 ≤ (0 : ℝ) * a := by simp
  obtain ⟨T, hT0, Φ, hΦmem, hΦvac, hΦnn⟩ := certifiedThr_set_nonempty ha hB
    (isClosed_spinIntSet a 0) (isSwapInvariantSet_spinIntSet a 0) (spinIntSet_subset a 0)
  refine ⟨T, hT0, spinLiftTToR Φ, (spinLiftTToR_mem_SpinTestClassJ ha hΦmem).base, hΦvac,
    fun p hp => ?_⟩
  have hmem : p ∈ (∅ : Set (ℝ × ℝ)) ∪ spinConeSlice (spinIntSet a 0) T :=
    Or.inr ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2.1], hp.2⟩, hp.1.2.2⟩
  have heval : spinEvalT (spinLiftTToR Φ) p = Φ p := by
    unfold spinEvalT spinLiftTToR
    have hp1 : (Real.sqrt (2 * p.1)) ^ 2 / 2 = p.1 := by
      rw [Real.sq_sqrt (by linarith [hp.1.1])]; ring
    have hp2 : (Real.sqrt (2 * p.2)) ^ 2 / 2 = p.2 := by
      rw [Real.sq_sqrt (by linarith [hp.1.2.1])]; ring
    simp only [hp1, hp2]
  rw [heval]; exact hΦnn p hmem

/-- `T^{Abar}(Omega_0^Z) <= T^{Abar^J}(Omega_{-eta}^Z)` for `0 <= eta < 1/2` (the class `Abar^J` of `s4:S4`,
with its bistrip continuation, as in `spinWiderIntThr_sandwich`). -/
theorem spinWiderIntThr_J_ge {a η : ℝ} (ha : 2 ≤ a) (hη0 : 0 ≤ η) (hη1 : η < 1 / 2) :
    spinThrInf (SpinTestClass a) integerSpinCone a ≤ spinWiderIntThr (SpinTestClassJ a) a η := by
  have ha0 : 0 ≤ a := by linarith
  have hB : 0 ≤ η * a := mul_nonneg hη0 ha0
  have hSc_ne := certifiedThr_set_nonempty ha hB (isClosed_spinIntSet a η)
    (isSwapInvariantSet_spinIntSet a η) (spinIntSet_subset a η)
  set Sw : Set ℝ := {T : ℝ | 0 < T ∧ ∃ Φ, SpinTestClassJ a Φ ∧ 0 < spinPhiVac a Φ ∧
    ∀ p ∈ widerCone a η T, (∃ j : ℤ, p.1 - p.2 = j) → 0 ≤ spinEvalWider a Φ p} with hSw
  have hSc_sub : {T' : ℝ | 0 < T' ∧ ∃ Φ, SpinCertifiedT a Φ ∧ 0 < spinVacT a Φ ∧
      ∀ p ∈ (∅ : Set (ℝ × ℝ)) ∪ spinConeSlice (spinIntSet a η) T', 0 ≤ Φ p} ⊆ Sw := by
    rintro T ⟨hT, Ψ, hΨ, hvac, hnn⟩
    refine ⟨hT, spinLiftTToR Ψ, spinLiftTToR_mem_SpinTestClassJ ha hΨ, hvac, fun p hp hj => ?_⟩
    rw [spinEvalWider_lift_certified ha hη0 hη1 hΨ ⟨hp.1, hp.2.1⟩]
    exact hnn p (Or.inr ⟨⟨hp.1, hp.2.1, hj⟩, hp.2.2⟩)
  have hSw_ne : Sw.Nonempty := hSc_ne.mono hSc_sub
  have hSw_sub : Sw ⊆ {T : ℝ | 0 < T ∧ ∃ Φ,
      SpinIsFeasible (SpinTestClass a) integerSpinCone a T Φ} := by
    rintro T ⟨hT, Φ, hC, hv, hnn⟩
    refine ⟨hT, Φ, hC.base, hv, fun p hp => ?_⟩
    rw [← spinEvalWider_eq_spinEvalT ha hC.base hp.1.1 hp.1.2.1]
    exact hnn p ⟨by linarith [hp.1.1], by linarith [hp.1.2.1], hp.1.2.2⟩ hp.2
  unfold spinThrInf spinWiderIntThr
  exact csInf_le_csInf ⟨0, fun T hT => hT.1.le⟩ hSw_ne hSw_sub

/-! ### Lemma L.4 (`spinnotes:L4`) -/

/-- `eq:L22` of `spinnotes:L4`, with no nonemptiness hypothesis: there are `K >= 1` and `c0` such that for
`c >= c0`, `(1 + kappa_*) (c-1)/12 - K a^{1/3} (log a)^{2/3} <= Delta^{Abar}(Omega_0^Z)`, `a = (c-1)/12`
(the paper's `C_1 (c-1)^{1/3} (log (c-1))^{2/3}` after changing `K`). -/
theorem spinZ_L4_gap_paper (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ K c₀ : ℝ, 1 ≤ K ∧ ∀ c : ℝ, c₀ ≤ c →
      (1 + kappaStar) * ((c - 1) / 12) - K * ((c - 1) / 12) ^ ((1 : ℝ) / 3) *
          Real.log ((c - 1) / 12) ^ ((2 : ℝ) / 3) ≤ spinDeltaInt c := by
  obtain ⟨K, c0, hK, h⟩ := spinZ_L4_gap_unconditional E E'
  refine ⟨K, max c0 25, hK, fun c hc => ?_⟩
  have hc25 : 25 ≤ c := (le_max_right _ _).trans hc
  exact h c ((le_max_left _ _).trans hc) (spinIntFeasible_nonempty (by linarith))

/-- **`spinnotes:L4` (Theorem L.4), in the paper's form, from the enclosure hypotheses.**
(1) There are `K >= 1` and `c0` such that for every `a >= c0` there is no `Phi in Abar` with `Phi_vac >= 0`,
`M[Phi] = int |Phi| d mu_+ > 0` and `Phi >= 0` on `Omega_0^Z(T)`, `T = kappa_* a - K a^{1/3} (log a)^{2/3}`.
(2) Hence there are `K >= 1` and `c0` such that for all `c >= c0`, with
`g_c := (1 + kappa_*) a - K a^{1/3} (log a)^{2/3}` (`a = (c-1)/12`), one has `g_c <= Delta^{Abar}(Omega_0^Z)`,
and the same bound on every wider cone within the open domain of the test class: `g_c <=
Delta^B(Omega_{-eta}^Z)` for every `eta >= 0`, and `g_c <= a + T^C(Omega_{-eta}^Z)` for `C in {Abar, Abar^J}` and
every `0 <= eta < 1/2` (`spinWiderIntThr`). -/
theorem spinZ_L4_paper (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    (∃ K c₀ : ℝ, 1 ≤ K ∧ ∀ a : ℝ, c₀ ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      0 ≤ spinPhiVac a Φ → 0 < ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) →
      ¬ ∀ p ∈ narOmega,
        kappaStar * a - K * a ^ ((1 : ℝ) / 3) * Real.log a ^ ((2 : ℝ) / 3) ≤ p.1 + p.2 →
          0 ≤ spinEvalT Φ p) ∧
    (∃ K c₀ : ℝ, 1 ≤ K ∧ ∀ c : ℝ, c₀ ≤ c →
      (1 + kappaStar) * ((c - 1) / 12) - K * ((c - 1) / 12) ^ ((1 : ℝ) / 3) *
          Real.log ((c - 1) / 12) ^ ((2 : ℝ) / 3) ≤ spinDeltaInt c ∧
      (∀ η : ℝ, 0 ≤ η →
        (1 + kappaStar) * ((c - 1) / 12) - K * ((c - 1) / 12) ^ ((1 : ℝ) / 3) *
            Real.log ((c - 1) / 12) ^ ((2 : ℝ) / 3) ≤
          spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η)) ∧
      (∀ η : ℝ, 0 ≤ η → η < 1 / 2 →
        (1 + kappaStar) * ((c - 1) / 12) - K * ((c - 1) / 12) ^ ((1 : ℝ) / 3) *
            Real.log ((c - 1) / 12) ^ ((2 : ℝ) / 3) ≤
          (c - 1) / 12 + spinWiderIntThr (SpinTestClass ((c - 1) / 12)) ((c - 1) / 12) η ∧
        (1 + kappaStar) * ((c - 1) / 12) - K * ((c - 1) / 12) ^ ((1 : ℝ) / 3) *
            Real.log ((c - 1) / 12) ^ ((2 : ℝ) / 3) ≤
          (c - 1) / 12 + spinWiderIntThr (SpinTestClassJ ((c - 1) / 12)) ((c - 1) / 12) η)) := by
  refine ⟨spinZ_L4_unconditional E E', ?_⟩
  obtain ⟨K, c₀, hK, h⟩ := spinZ_L4_gap_paper E E'
  refine ⟨K, max c₀ 25, hK, fun c hc => ?_⟩
  have hcc : c₀ ≤ c := (le_max_left _ _).trans hc
  have hc25 : 25 ≤ c := (le_max_right _ _).trans hc
  have ha2 : 2 ≤ (c - 1) / 12 := by linarith
  have hgap := h c hcc
  have hD : spinDeltaInt c = (c - 1) / 12 +
      spinThrInf (SpinTestClass ((c - 1) / 12)) integerSpinCone ((c - 1) / 12) := rfl
  refine ⟨hgap, fun η hη => ?_, fun η hη0 hη1 => ⟨?_, ?_⟩⟩
  · have hle := spinThrInf_int_le_certified (η := η) ha2 hη
    unfold spinDeltaBestReal
    rw [hD] at hgap
    linarith
  · obtain ⟨h1, -⟩ := spinWiderIntThr_sandwich ha2 hη0 hη1
    rw [hD] at hgap
    linarith
  · have h1 := spinWiderIntThr_J_ge ha2 hη0 hη1
    rw [hD] at hgap
    linarith

/-! ### Theorem ISL (`isl:main`) -/

/-- **`isl:main` (Theorem ISL), `spinning_integer_overview.tex`, in the paper's form, from the enclosure
hypotheses** (`n = c - 1`, `a = n/12`, `Omega_{-eta}^Z = spinIntSet a eta`, `Delta_best^{Abar}(Omega_0^Z) =
spinDeltaInt c`, `Delta_best^B(Omega_{-eta}^Z) = spinDeltaBestReal a (spinIntSet a eta)`,
`Delta_best^{Abar}(Omega_{-eta}^Z) = a + spinWiderIntThr (SpinTestClass a) a eta`).  There is `Cp`, independent
of `eta`, such that for every `eps > 0` there is `c0`, independent of `eta`, such that for all `c >= c0`:

* `n/Lambda_V + (A_opt - eps) n^{1/3} <= Delta^{Abar}(Omega_0^Z)` and
  `Delta_best^{spinless}(c) <= n/Lambda_V + A_opt n^{1/3} + Cp`;
* for every `eta >= 0` (class `B`): `Delta^{Abar}(Omega_0^Z) <= Delta^B(Omega_{-eta}^Z) <=
  Delta_best^{spinless}(c)`, the certified threshold `T^B` is the greatest gap `tau > 0` of a positive crossing
  measure on `Omega_{-eta}^Z(tau)`, and it is attained by a swap-invariant measure;
* for every `0 <= eta < 1/2` (class `Abar`): `Delta^{Abar}(Omega_0^Z) <= Delta^{Abar}(Omega_{-eta}^Z) <=
  Delta^B(Omega_{-eta}^Z)`.

The leading slope with lower error `C n^{1/3} (log n)^{2/3}` for all `c >= c0` is `spinZ_L4_paper`, whose
`eq:L22` form is conjoined at the end. -/
theorem isl_main_paper (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    (∃ Cp : ℝ, ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤ spinDeltaInt c ∧
      virasoroProblem.Delta_best (c - 1) ≤
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp ∧
      (∀ η : ℝ, 0 ≤ η →
        spinDeltaInt c ≤
          spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ∧
        spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ≤
          virasoroProblem.Delta_best (c - 1) ∧
        IsGreatest {τ : ℝ | 0 < τ ∧ Nonempty (SpinCrossingMeasureOn ((c - 1) / 12)
            ((∅ : Set (ℝ × ℝ)) ∪ spinConeSlice (spinIntSet ((c - 1) / 12) η) τ))}
          (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ∅) ∧
        ∃ meas : SpinCrossingMeasureOn ((c - 1) / 12) ((∅ : Set (ℝ × ℝ)) ∪
            spinConeSlice (spinIntSet ((c - 1) / 12) η)
              (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ∅)),
          IsSwapInvariantMeasure meas.ν) ∧
      (∀ η : ℝ, 0 ≤ η → η < 1 / 2 →
        spinDeltaInt c ≤
          (c - 1) / 12 + spinWiderIntThr (SpinTestClass ((c - 1) / 12)) ((c - 1) / 12) η ∧
        (c - 1) / 12 + spinWiderIntThr (SpinTestClass ((c - 1) / 12)) ((c - 1) / 12) η ≤
          spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η))) ∧
    (∃ K c₀ : ℝ, 1 ≤ K ∧ ∀ c : ℝ, c₀ ≤ c →
      (1 + kappaStar) * ((c - 1) / 12) - K * ((c - 1) / 12) ^ ((1 : ℝ) / 3) *
          Real.log ((c - 1) / 12) ^ ((2 : ℝ) / 3) ≤ spinDeltaInt c) := by
  refine ⟨?_, spinZ_L4_gap_paper E E'⟩
  have hL := spinZLowerBound_of_enclosures E E'
  obtain ⟨Cm, Cp, c₁, hCm, hCp, hc₁, hS4⟩ := spinS4
  refine ⟨Cp, fun ε hε => ?_⟩
  obtain ⟨c₀, hc₀⟩ := hL ε hε
  obtain ⟨c₀', hc₀'⟩ := hL Aopt FormalResearch.ModularBootstrap.FiveTerm.Aopt_pos
  refine ⟨max (max c₀ c₀') (max c₁ 40), fun c hc => ?_⟩
  have hcc₀ : c₀ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcc₀' : c₀' ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hcc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc40 : 40 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set a : ℝ := (c - 1) / 12 with ha_def
  have ha2 : 2 ≤ a := by rw [ha_def]; linarith
  have hshift : 12 * virasoroProblem.totalShift ≤ 12 * a := by
    rw [virasoroProblem_totalShift]; linarith
  have h12a : 12 * a = c - 1 := by rw [ha_def]; ring
  have hlow0 := hc₀' c hcc₀'
  have hinv : 1 / lambdaV = xiBar + 1 / 12 := by rw [xiBar_eq_inv_lambdaV_sub]; ring
  have hlamb : (c - 1) / lambdaV = (c - 1) * (xiBar + 1 / 12) := by
    rw [div_eq_mul_one_div, hinv]
  have hxi := (xiBar_strict_bounds).1
  have hDint : spinDeltaInt c = a + spinThrInf (SpinTestClass a) integerSpinCone a := rfl
  have hTpos : 0 < spinThrInf (SpinTestClass a) integerSpinCone a := by
    have : (c - 1) / lambdaV ≤ spinDeltaInt c := by simpa using hlow0
    rw [hlamb, hDint, ha_def] at this
    nlinarith
  obtain ⟨-, -, -, -, hvir, -⟩ := hS4 (c := c) hcc₁
  refine ⟨hc₀ c hcc₀, hvir, fun η hη => ?_, fun η hη0 hη1 => ?_⟩
  · have hle := spinThrInf_int_le_certified (η := η) ha2 hη
    have hBpos : 0 < spinCertifiedThr a (spinIntSet a η) ∅ := lt_of_lt_of_le hTpos hle
    have hup := certifiedThr_Delta_best_le ha2 hη hBpos hshift
    rw [h12a] at hup
    have hB : 0 ≤ η * a := mul_nonneg hη (by linarith)
    obtain ⟨hG, hmeas, -⟩ := spinDSD_cone ha2 hB (isClosed_spinIntSet a η)
      (isSwapInvariantSet_spinIntSet a η) (spinIntSet_subset a η) isCompact_empty
      (by intro p hp; exact absurd hp (Set.notMem_empty p)) (Set.empty_subset _) hBpos
    refine ⟨?_, hup, hG, hmeas⟩
    unfold spinDeltaBestReal
    rw [hDint]
    linarith
  · obtain ⟨h1, h2⟩ := spinWiderIntThr_sandwich ha2 hη0 hη1
    refine ⟨?_, ?_⟩
    · rw [hDint]; linarith
    · unfold spinDeltaBestReal; linarith

/-! ### Corollary ISL-F (`isl:finite`) -/

/-- **`isl:finite` (Corollary ISL-F), `spinning_integer_overview.tex`, from the enclosure hypotheses** (`a =
(c-1)/12`, `Omega_u = spinIntSet a (1/2)`, `Omega_0^Z = spinIntSet a 0`).  There is `Cp` such that for every
`eps > 0` there is `c0` such that for all `c >= c0`:

(a) every positive crossing measure on `Omega_u(tau)` has `a + tau <= Delta_best^{spinless}(c)`; the certified
threshold is the greatest such `tau` and is attained by a swap-invariant (full `SL(2, Z)`) crossing measure;
`n/Lambda_V + (A_opt - eps) n^{1/3} <= Delta^B(Omega_u) <= n/Lambda_V + A_opt n^{1/3} + Cp`;
(b) for every order `N`, `a + T^{[N]}_{Omega_0^Z} >= n/Lambda_V + (A_opt - eps) n^{1/3}`, with `eps`, `c0`
independent of `N`;
(c) `a + T^{[N]}_{Omega_0^Z} -> Delta^B(Omega_0^Z)` as `N -> infinity`, and
`n/Lambda_V + (A_opt - eps) n^{1/3} <= Delta^B(Omega_0^Z) <= n/Lambda_V + A_opt n^{1/3} + Cp`.

Scope of (b), (c): the order-`N` programme is `spinLagThrN`, whose functionals are the swap-symmetrised odd
Laguerre polynomials of degree at most `N` (`spinOddLagPolySpace N`); the paper defines it through the derivatives
`partial^k_{beta_L} partial^l_{beta_R}`, `k + l <= P`, at `beta_L = beta_R = 1`, and identifies the two by the Cayley
change of variables, which is not formalised. -/
theorem isl_finite_paper (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ Cp : ℝ, ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      ((∀ τ : ℝ, 0 < τ →
        Nonempty (SpinCrossingMeasureOn ((c - 1) / 12)
          (spinConeSlice (spinIntSet ((c - 1) / 12) (1 / 2)) τ)) →
        (c - 1) / 12 + τ ≤ virasoroProblem.Delta_best (c - 1)) ∧
      IsGreatest {τ : ℝ | 0 < τ ∧ Nonempty (SpinCrossingMeasureOn ((c - 1) / 12)
          (spinConeSlice (spinIntSet ((c - 1) / 12) (1 / 2)) τ))}
        (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) (1 / 2)) ∅) ∧
      (∃ meas : SpinCrossingMeasureOn ((c - 1) / 12)
          (spinConeSlice (spinIntSet ((c - 1) / 12) (1 / 2))
            (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) (1 / 2)) ∅)),
        IsSwapInvariantMeasure meas.ν) ∧
      (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤
        spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) (1 / 2)) ∧
      spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) (1 / 2)) ≤
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp) ∧
      (∀ N : ℕ, ENNReal.ofReal ((c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3)) ≤
        ENNReal.ofReal ((c - 1) / 12) +
          spinLagThrN ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∅ N) ∧
      (Tendsto (fun N : ℕ => ENNReal.ofReal ((c - 1) / 12) +
          spinLagThrN ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∅ N) atTop
        (𝓝 (ENNReal.ofReal (spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0)))) ∧
      (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤
        spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∧
      spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ≤
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp) := by
  obtain ⟨Cpa, ha⟩ := isl_finite_a_of_enclosures E E'
  obtain ⟨Cpc, hc⟩ := isl_finite_c_of_enclosures E E'
  have hb := isl_finite_b_of_enclosures E E'
  refine ⟨max Cpa Cpc, fun ε hε => ?_⟩
  obtain ⟨c₁, h1⟩ := ha ε hε
  obtain ⟨c₂, h2⟩ := hc ε hε
  obtain ⟨c₃, h3⟩ := hb ε hε
  refine ⟨max c₁ (max c₂ c₃), fun c hcc => ?_⟩
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := h1 c ((le_max_left _ _).trans hcc)
  obtain ⟨hc1, hc2, hc3⟩ := h2 c (((le_max_left _ _).trans (le_max_right _ _)).trans hcc)
  refine ⟨⟨ha1, ha2, ha3, ha4, ha5.trans (by linarith [le_max_left Cpa Cpc])⟩,
    h3 c (((le_max_right _ _).trans (le_max_right _ _)).trans hcc), hc1, hc2,
    hc3.trans (by linarith [le_max_right Cpa Cpc])⟩

/-! ### Lemma K.4a (`spinnotes:K4a`) -/

/-- The point bound of the `spinnotes:K4a`(2) certificate at every `kappa` of the range: `f_kappa(0.072) <
-0.005` (`12 C_1^orig(b_t(kappa, 0.072), 0.072) < -0.0061`, Check 6a of
`verify_spinning_integer_k4_exact_checks.py`, exact rational).  `SpinZEnclosures.k4a_far` carries this bound only
at `kappa = kappa_*`.  This is a hypothesis structure, not checked in Lean. -/
structure SpinZK4aPoint : Prop where
  point : ∀ κ ∈ Icc (kappaStar - 1 / 10000) kappaStar, szF12 κ (72 / 1000) < -(5 / 1000)

/-- **`spinnotes:K4a` (Lemma K.4a), `spinning_integer_exact_slope.tex`, from the enclosure hypotheses.**
(1) `f_{kappa_*}'' < -117.6` on `[0, 0.004]` and hence `12 C_1^orig(b_t(kappa_*, Delta), Delta) - d_0 Delta <=
-58.8 Delta^2` there (`eq:K29`).
(2) For `kappa in [kappa_* - 10^{-4}, kappa_*]` and `0.072 <= Delta < kappa/2`: `f_kappa(Delta) < -0.005`;
`f_kappa(Delta) < -0.30` where `b_t <= 0.08`; `f_kappa'(Delta) < -0.5` where `b_t >= 0.08`
(`f_kappa = szF12 kappa = 12 C_1^orig(b_t(kappa, .), .)`). -/
theorem spinZ_K4a_paper (E : SpinZEnclosures) (P : SpinZK4aPoint) :
    ((∀ Δ ∈ Icc (0 : ℝ) (4 / 1000), iteratedDeriv 2 (szF12 kappaStar) Δ < -(1176 / 10)) ∧
      ∀ Δ ∈ Icc (0 : ℝ) (4 / 1000),
        szF12 kappaStar Δ - szD0 * Δ ≤ -(588 / 10) * Δ ^ 2) ∧
    ∀ κ ∈ Icc (kappaStar - 1 / 10000) kappaStar, ∀ Δ : ℝ, 72 / 1000 ≤ Δ → Δ < κ / 2 →
      szF12 κ Δ < -(5 / 1000) ∧ (btOf κ Δ ≤ 8 / 100 → szF12 κ Δ < -(3 / 10)) ∧
        (8 / 100 ≤ btOf κ Δ → deriv (szF12 κ) Δ < -(1 / 2)) := by
  refine ⟨⟨E.k4a_quad, szF12_k29 E⟩, fun κ hκ Δ hΔ1 hΔ2 => ?_⟩
  obtain ⟨-, h3, h4⟩ := E.k4a_far.1 κ hκ Δ hΔ1 hΔ2
  refine ⟨?_, h3, h4⟩
  by_cases hbt : btOf κ Δ ≤ 8 / 100
  · linarith [h3 hbt]
  · push Not at hbt
    have hκ0 : 0 < κ := by linarith [one_sixteenth_lt_kappaStar, hκ.1]
    have hanti : AntitoneOn (szF12 κ) (Icc (72 / 1000 : ℝ) Δ) := by
      refine szF12_k4a_far_antitoneOn E hκ (convex_Icc _ _) (fun s hs => ⟨hs.1, ?_⟩)
        (fun s hs => ?_)
      · exact lt_of_le_of_lt hs.2 hΔ2
      · have hs2 : s ≤ Δ := hs.2
        have hmono : btOf κ Δ ≤ btOf κ s := by
          unfold btOf
          refine Real.sqrt_le_sqrt ?_
          have : κ - 2 * Δ ≤ κ - 2 * s := by linarith
          have h4 : max 0 (κ - 2 * Δ) ≤ max 0 (κ - 2 * s) := max_le_max le_rfl this
          linarith
        linarith
    have hle := hanti ⟨le_rfl, hΔ1⟩ ⟨hΔ1, le_rfl⟩ hΔ1
    have hpt := P.point κ hκ
    linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinIntFeasible_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinIntFeasible_nonempty

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinWiderIntThr_J_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinWiderIntThr_J_ge

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L4_paper

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isl_main_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isl_main_paper

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isl_finite_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isl_finite_paper

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_K4a_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_K4a_paper

end FormalResearch.ModularBootstrap.Spin.SpinZ
