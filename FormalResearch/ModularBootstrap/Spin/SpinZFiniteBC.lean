module

public import FormalResearch.ModularBootstrap.Spin.SpinZFinite
public import FormalResearch.ModularBootstrap.Spin.SpinD2SD

/-!
# SPIN-Z: Corollary ISL-F (`isl:finite`), parts (b) and (c)

Paper II `spinning_integer_overview.tex`, Corollary ISL-F (`isl:finite`), parts (b) and (c), on the
Liouville cone `Omega_0^Z = spinIntSet a 0` (`t_L, t_R >= 0`, `t_L - t_R in Z`), with `a = (c-1)/12`.

The programme of (b) of order `N` is `spinLagThrN a Omega F N` (`SpinDDefs`): its functionals are the
swap-symmetrised odd-Laguerre polynomials `q` of degree at most `N` (`spinOddLagPolySpace N`), feasible
when `q >= 0` on `F ∪ Omega(T)` and the vacuum value is positive. The paper's Cayley change of variables
identifies the derivative span of order `<= P` with this space; that identification is not a separate
declaration here (the Lean programme is defined on `spinOddLagPolySpace` directly).

* `spinLagThrN_ge_certified` (unconditional): each feasible `q` yields the certified test
  `exp(-2 pi (t_L+t_R)) q` (`exp_mul_mem_SpinCertifiedT`), so `T^B <= T^{[N]}` for every `N`.
* `spinLagThrN_antitone` (unconditional): the order-`N` threshold decreases in `N`.
* `isl_finite_b_of_lower` (conditional on `SpinZLowerBound`): for every order `N`,
  `a + T^{[N]} >= n/Lambda_V + (A_opt - eps) n^{1/3}` for all large `c`.
* `spinIntLimit_tendsto` (unconditional given `0 < T^B`): `a + T^{[N]} -> Delta^B_best(Omega_0^Z)` as
  `N -> infinity`, with `inf_N = lim_N`, from `spinDLPii` (`sd:LP`(ii)).
* `isl_finite_c_of_lower` (conditional on `SpinZLowerBound`): the same limit for all large `c`, with the
  two-term sandwich of `isl:main` at `eta = 0`.

Positivity `0 < T^B_{Omega_0^Z}` is not proved unconditionally here; it is derived from `SpinZLowerBound`
at large `c` (the argument of `isl_main_of_lower`, specialised to `eps = A_opt`).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Spin

/-- The finite-order polynomial spaces increase with the order: `Q_N ⊆ Q_M` for `N ≤ M`. -/
lemma spinOddLagPolySpace_mono {N M : ℕ} (h : N ≤ M) :
    spinOddLagPolySpace N ≤ spinOddLagPolySpace M := by
  unfold spinOddLagPolySpace
  refine Submodule.span_mono fun q hq => ?_
  obtain ⟨m, n, hmn, hle, rfl⟩ := hq
  exact ⟨m, n, hmn, le_trans hle h, rfl⟩

/-- **`isl:finite`(b), core (unconditional).** For every finite order `N`, every feasible functional of
the order-`N` programme gives a certified test (`exp_mul_mem_SpinCertifiedT`), so its gap is at least the
certified threshold: `T^B_{Omega,F} <= T^{[N]}_{Omega,F}`. Same argument as the inner step of `spinDLPii`. -/
theorem spinLagThrN_ge_certified (a : ℝ) (Ω F : Set (ℝ × ℝ)) (N : ℕ) :
    ENNReal.ofReal (spinCertifiedThr a Ω F) ≤ spinLagThrN a Ω F N := by
  unfold spinLagThrN
  refine le_iInf₂ fun T hT => ?_
  obtain ⟨hT0, q, hq_mem, hq_nn, hq_vac⟩ := hT
  refine ENNReal.ofReal_le_ofReal ?_
  unfold spinCertifiedThr
  exact csInf_le ⟨0, fun τ hτ => hτ.1.le⟩
    ⟨hT0, fun p => Real.exp (-2 * π * (p.1 + p.2)) * q p,
      exp_mul_mem_SpinCertifiedT hq_mem, hq_vac, hq_nn⟩

/-- **`isl:finite`(c), monotonicity (unconditional).** The order-`N` programme threshold is antitone in
`N`: a larger order has more functionals, so the infimum decreases. -/
theorem spinLagThrN_antitone (a : ℝ) (Ω F : Set (ℝ × ℝ)) : Antitone (spinLagThrN a Ω F) := by
  intro N M hNM
  unfold spinLagThrN
  refine le_iInf₂ fun T hT => ?_
  obtain ⟨hT0, q, hq_mem, hq_nn, hq_vac⟩ := hT
  exact iInf₂_le T ⟨hT0, q, spinOddLagPolySpace_mono hNM hq_mem, hq_nn, hq_vac⟩

/-- **`isl:finite`(b)-(c) limit on the integer-spin cone (unconditional given `0 < T^B`).** For `a >= 2`
with `0 < T^B_{Omega_0^Z}`, the programme values `a + T^{[N]}` decrease to `Delta^B_best(Omega_0^Z)` as
`N -> infinity`, and that limit is the infimum over `N`. This is `sd:LP`(ii) (`spinDLPii`) on the closed
swap-invariant cone `spinIntSet a 0`, with the empty prescribed set `F`. -/
theorem spinIntLimit_tendsto {a : ℝ} (ha : 2 ≤ a)
    (hT : 0 < spinCertifiedThr a (spinIntSet a 0) ∅) :
    Tendsto (fun N : ℕ => ENNReal.ofReal a + spinLagThrN a (spinIntSet a 0) ∅ N) atTop
      (𝓝 (ENNReal.ofReal (spinDeltaBestReal a (spinIntSet a 0)))) := by
  have hF : IsSwapInvariantSet (∅ : Set (ℝ × ℝ)) := fun p hp => absurd hp (Set.notMem_empty p)
  have hinf := (spinDLPii ha (by simp) (isClosed_spinIntSet a 0)
    (isSwapInvariantSet_spinIntSet a 0) (spinIntSet_subset a 0) isCompact_empty hF
    (Set.empty_subset _) hT).1
  have ha0 : 0 ≤ a := by linarith
  have hmono : Antitone (fun N : ℕ => ENNReal.ofReal a + spinLagThrN a (spinIntSet a 0) ∅ N) :=
    fun N M h => add_le_add le_rfl (spinLagThrN_antitone a (spinIntSet a 0) ∅ h)
  have hiInf : (⨅ N : ℕ, ENNReal.ofReal a + spinLagThrN a (spinIntSet a 0) ∅ N) =
      ENNReal.ofReal (spinDeltaBestReal a (spinIntSet a 0)) := by
    rw [← ENNReal.add_iInf]
    change ENNReal.ofReal a + spinLagThrInf a (spinIntSet a 0) ∅ = _
    rw [hinf]
    unfold spinDeltaBestReal
    rw [ENNReal.ofReal_add ha0 hT.le]
  rw [← hiInf]
  exact tendsto_atTop_iInf hmono

/-- **`isl:finite`(b), conditional on `SpinZLowerBound`.** Let `a = (c-1)/12` and `Omega_0^Z = spinIntSet a 0`.
For every `eps > 0` and all large `c`, and for every finite order `N` (every `P`), the programme bound
`a + T^{[N]}` is at least `n/Lambda_V + (A_opt - eps) n^{1/3}`, with `n = c - 1`. The `o(n^{1/3})` of the
paper is the `eps` here. -/
theorem isl_finite_b_of_lower (hL : SpinZLowerBound) :
    ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → ∀ N : ℕ,
      ENNReal.ofReal ((c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3)) ≤
        ENNReal.ofReal ((c - 1) / 12) +
          spinLagThrN ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∅ N := by
  obtain ⟨Cp, hCp⟩ := isl_main_of_lower hL (η := 0) (le_refl 0)
  intro ε hε
  obtain ⟨c₀, hc₀⟩ := hCp ε hε
  refine ⟨c₀, fun c hc N => ?_⟩
  obtain ⟨hlow, hint, -⟩ := hc₀ c hc
  refine le_trans (ENNReal.ofReal_le_ofReal (hlow.trans hint)) ?_
  unfold spinDeltaBestReal
  refine le_trans ENNReal.ofReal_add_le ?_
  exact add_le_add le_rfl (spinLagThrN_ge_certified _ _ _ N)

/-- **`isl:finite`(c), conditional on `SpinZLowerBound`.** For all large `c` (`n = c - 1`, `a = n/12`):
the programme values `a + T^{[N]}` on `Omega_0^Z` converge, as the order `N -> infinity`, to
`Delta^B_best(Omega_0^Z)`; the infimum over `N` equals that limit (`spinIntLimit_tendsto`); and
`Delta^B_best(Omega_0^Z)` satisfies the two-term sandwich of `isl:main` at `eta = 0`, with constant `C_+`
of `isl_main_of_lower`. Positivity `0 < T^B` is derived from `SpinZLowerBound` for `c` large. -/
theorem isl_finite_c_of_lower (hL : SpinZLowerBound) :
    ∃ Cp : ℝ, ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      Tendsto (fun N : ℕ => ENNReal.ofReal ((c - 1) / 12) +
          spinLagThrN ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∅ N) atTop
        (𝓝 (ENNReal.ofReal (spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0)))) ∧
      (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤
        spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∧
      spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ≤
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp := by
  obtain ⟨Cp, hCp⟩ := isl_main_of_lower hL (η := 0) (le_refl 0)
  refine ⟨Cp, fun ε hε => ?_⟩
  obtain ⟨c₀, hc₀⟩ := hCp ε hε
  obtain ⟨c₁, hc₁⟩ := hL Aopt FormalResearch.ModularBootstrap.FiveTerm.Aopt_pos
  refine ⟨max (max c₀ c₁) 40, fun c hc => ?_⟩
  have hcc₀ : c₀ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcc₁ : c₁ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc40 : 40 ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨hlow, hint, hup₃, hup₄, -⟩ := hc₀ c hcc₀
  -- positivity of the certified threshold for large `c`: `T^B >= (c-1) xiBar > 0`
  have hlow₁ := hc₁ c hcc₁
  have hz : (Aopt - Aopt) * (c - 1) ^ ((1 : ℝ) / 3) = 0 := by ring
  rw [hz, add_zero] at hlow₁
  have hdiv : (c - 1) / lambdaV = (c - 1) * (1 / lambdaV) := by ring
  have hinv : 1 / lambdaV = xiBar + 1 / 12 := by rw [xiBar_eq_inv_lambdaV_sub]; ring
  have hmul : (c - 1) * (xiBar + 1 / 12) = (c - 1) * xiBar + (c - 1) / 12 := by ring
  have hxi : 0 < xiBar := by linarith [xiBar_strict_bounds.1]
  have hpos_mul : 0 < (c - 1) * xiBar := mul_pos (by linarith) hxi
  have hB := hlow₁.trans hint
  unfold spinDeltaBestReal at hB
  rw [hdiv, hinv, hmul] at hB
  have hpos : 0 < spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∅ := by
    linarith
  refine ⟨spinIntLimit_tendsto (by linarith) hpos, hlow.trans hint, hup₃.trans hup₄⟩

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinLagThrN_ge_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinLagThrN_ge_certified

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinLagThrN_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinLagThrN_antitone

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinIntLimit_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinIntLimit_tendsto

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isl_finite_b_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.isl_finite_b_of_lower

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isl_finite_c_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.isl_finite_c_of_lower

end FormalResearch.ModularBootstrap.Spin.SpinZ
