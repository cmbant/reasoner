module

public import FormalResearch.ModularBootstrap.Spin.SpinZH8Poincare
public import FormalResearch.ModularBootstrap.Spin.SpinD2SDQuad
public import FormalResearch.ModularBootstrap.Spin.SpinZBeffBound
public import FormalResearch.ModularBootstrap.Spin.SpinZDominanceNarain

/-!
# SPIN-Z Part B (P6b, milestone 3): Closed-strip continuation of `eq:L3` and `M_2`-density extension to `SpinTestClass a`

Paper II, `spinning_integer_poincare.tex`, Section `isl:F1` (`eq:L3`), and
`spinning_integer_liouville.tex`, Lemma `spinnotes:L0b`(3) (first bullet) and `spinnotes:L2`(2).
Design: `FormalResearch/ModularBootstrap/POINCARE_LAYER_DESIGN.md` (§1 table row "SPIN-Z `eq:L3` & 2.1d", §2 P6b, §3a).

1. **Holomorphy of `rhoTot` and `h8Spec` on odd Laguerre basis functions.**
   For fixed `E > |J|`, each `rhoC a N M c j b E J` is entire in `b` via `chiC_differentiable_A`,
   and the `1/c²` bound `norm_rhoC_le` gives local uniform convergence on every ball, so `rhoTot`
   is entire in `b` (`rhoTot_differentiable_b`). For `Φ = spinOddLaguerreBasis m n`, Gaussian decay
   `O(exp(-(2π/3) E))` (`abs_spinOddLaguerreBasis_le` at `θ = 1/2`) dominates `rhoTot`'s
   `O((E/√(E²-J²)) exp(16π√a√E))` growth uniformly on `|Im b| ≤ 2`. Cauchy's derivative estimate on
   spheres of radius `1/2`, dominated differentiation under the `E`-integral, and Weierstrass
   summation over `J ∈ ℤ` prove `h8Spec` is holomorphic on `spinStrip 1 = {|Im b| < 1}`
   (`differentiableOn_h8Spec_oddLagBasis`), hence holomorphic on `spinStrip (1/2)` and continuous on
   `{|Im b| ≤ 1/2}`. Combining with `spinZ_eqL3_oddLagBasis_real` and `eqOn_h8F_closedStrip_of_real`
   proves `h8F = h8Spec` across `{|Im b| ≤ 1/2}` for all `Φ ∈ spinOddLagSpan` (`a ≥ 2`, `1 ≤ N`,
   `spinZ_eqL3_oddLagSpan_strip`).
2. **Slice-bound transfer and `M_2`-continuity of `h8Spec` on `SpinTestClass a`.**
   For `a ≥ 100`, `6 ∣ N`, `1 ≤ N`, `1 ≤ M`, `|Im b| ≤ 1/2`, `spinZ_L11` with the measurable Narain
   density `ρB` (`exists_measurable_narainDominates`) bounds `‖rhoTot‖ ≤ C_L11 * (rhoV + ρB)`.
   Transferring `ρB dE ≤ narainBJ a J` via `lintegral_map`, summing disjoint spin slices
   `{t_L - t_R = J}` into `narainB`, and using `narainBeff_ge` (`B ≤ 2 B_eff`) together with
   `lintegral_nuV` and `spinZ_L0b_part1` gives `∑_J ∫_{|J|}^∞ |spinEvalT Φ| · ‖rhoTot‖ dE ≤ 2 C_L11 M[Φ] ≤ C' M_2[Φ]`
   (`h8Spec_bound_muPlus`).
3. **Full-class `eq:L3` across the closed strip (`spinnotes:L0b`(3)).**
   Using `spinZ_L0a_dense` (`M_2`-density of `spinOddLagSpan` in `SpinTestClass a`) and the
   `M_2`-continuity of both `h8F` (`spinZ_L0b_part2`) and `h8Spec` (`h8Spec_bound_muPlus` +
   `spinZ_L0b_part1`) proves `h8F a Φ N M j b = h8Spec a Φ N M j b` for every `Φ ∈ SpinTestClass a`
   and every `|Im b| ≤ 1/2` (`spinZ_eqL3_strip`), together with the `M[Φ]` strip bound
   (`norm_h8F_le_muPlus`, `spinnotes:L2`(2)).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real BigOperators ENNReal FourierTransform RealInnerProductSpace

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Poincare
open FormalResearch.ModularBootstrap.Spin
open FormalResearch.ModularBootstrap.LP

/-! ## Section 1: Entirety of `rhoTot` in `b` and strip holomorphy of `h8Spec` on `\mathcal L_{\rm odd}` -/

/-- Each chiral product difference `deltaC` is entire in `b`. -/
lemma deltaC_differentiable_b (a : ℝ) (N M : ℕ) (c : ℕ+) (j : ℕ) (E : ℝ) (J : ℤ) (eL eR : ℕ) :
    Differentiable ℂ fun b : ℂ => deltaC a N M c j b E J eL eR := by
  unfold deltaC deltaA
  have h1 : Differentiable ℂ fun b : ℂ =>
      chiC ((c : ℕ) : ℝ) (2 * (a : ℂ) * b ^ 2 + (((j : ℝ) + (N : ℝ) * (eL : ℝ) : ℝ) : ℂ))
        ((((E + (J : ℝ)) : ℝ) : ℂ) / 2) :=
    (chiC_differentiable_A _ _).comp (by fun_prop)
  have h2 : Differentiable ℂ fun b : ℂ =>
      chiC ((c : ℕ) : ℝ) (2 * (a : ℂ) * b ^ 2 + (((N : ℝ) * (eR : ℝ) : ℝ) : ℂ))
        ((((E - (J : ℝ)) : ℝ) : ℂ) / 2) :=
    (chiC_differentiable_A _ _).comp (by fun_prop)
  have h3 : Differentiable ℂ fun b : ℂ =>
      chiC ((c : ℕ) : ℝ) (2 * (a : ℂ) * b ^ 2 + (((j : ℝ) + (N : ℝ) * (eL : ℝ) : ℝ) : ℂ) + ((M : ℝ) : ℂ))
        ((((E + (J : ℝ)) : ℝ) : ℂ) / 2) :=
    (chiC_differentiable_A _ _).comp (by fun_prop)
  have h4 : Differentiable ℂ fun b : ℂ =>
      chiC ((c : ℕ) : ℝ) (2 * (a : ℂ) * b ^ 2 + (((N : ℝ) * (eR : ℝ) : ℝ) : ℂ) + ((M : ℝ) : ℂ))
        ((((E - (J : ℝ)) : ℝ) : ℂ) / 2) :=
    (chiC_differentiable_A _ _).comp (by fun_prop)
  exact (h1.mul h2).sub (h3.mul h4)

/-- Each single-modulus density `rhoC` is entire in `b`. -/
lemma rhoC_differentiable_b (a : ℝ) (N M : ℕ) (c : ℕ+) (j : ℕ) (E : ℝ) (J : ℤ) :
    Differentiable ℂ fun b : ℂ => rhoC a N M c j b E J := by
  unfold rhoC
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hd : ∀ eL eR : ℕ, Differentiable ℂ fun b : ℂ =>
      (-1 : ℂ) ^ (eL + eR) *
        FormalResearch.NumberTheory.kloo (c : ℕ) ((j : ℤ) + (N : ℤ) * ((eL : ℤ) - (eR : ℤ))) J *
        deltaC a N M c j b E J eL eR :=
    fun eL eR => (deltaC_differentiable_b a N M c j E J eL eR).const_mul _
  exact (((hd 0 0).add (hd 0 1)).add ((hd 1 0).add (hd 1 1))).const_mul _

/-- Elementary bound `√(E + J) + √(E - J) ≤ 2 √E` for `|J| ≤ E`. -/
private lemma sqrt_add_add_sqrt_sub_le {E J : ℝ} (hEJ : |J| ≤ E) :
    Real.sqrt (E + J) + Real.sqrt (E - J) ≤ 2 * Real.sqrt E := by
  have hE0 : 0 ≤ E := (abs_nonneg J).trans hEJ
  have h1 : 0 ≤ E + J := by linarith [(abs_le.mp hEJ).1]
  have h2 : 0 ≤ E - J := by linarith [(abs_le.mp hEJ).2]
  have hsq : (Real.sqrt (E + J) + Real.sqrt (E - J)) ^ 2 ≤ (2 * Real.sqrt E) ^ 2 := by
    have hprod : Real.sqrt (E + J) * Real.sqrt (E - J) ≤ E := by
      rw [← Real.sqrt_mul h1]
      calc Real.sqrt ((E + J) * (E - J)) = Real.sqrt (E ^ 2 - J ^ 2) := by ring_nf
        _ ≤ Real.sqrt (E ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg J])
        _ = E := Real.sqrt_sq hE0
    rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_pow, Real.sq_sqrt hE0]
    linarith
  nlinarith [Real.sqrt_nonneg (E + J), Real.sqrt_nonneg (E - J), Real.sqrt_nonneg E]

/-- Uniform horizontal-strip bound on `rhoC` for `|Im b| ≤ R` and `|J| < E`. -/
lemma norm_rhoC_le_strip {a : ℝ} (ha : 0 < a) (N M : ℕ) (c : ℕ+) (j : ℕ) {R : ℝ}
    {b : ℂ} (hb : |b.im| ≤ R) {E : ℝ} {J : ℤ} (hE : |(J : ℝ)| < E) :
    ‖rhoC a N M c j b E J‖ ≤
      ((c : ℝ) ^ 2)⁻¹ *
        ((64 * π ^ 2 * M * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
          Real.exp (8 * π * Real.sqrt a * R * Real.sqrt E)) := by
  have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast c.pos
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (c.pos : 1 ≤ (c : ℕ))
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE.le
  have hR0 : 0 ≤ R := (abs_nonneg b.im).trans hb
  have hZ : zExp a b E J / (c : ℝ) ≤ 8 * π * Real.sqrt a * R * Real.sqrt E := by
    have h1 : zExp a b E J / (c : ℝ) ≤ zExp a b E J := div_le_self (zExp_nonneg a b) hc1
    refine h1.trans ?_
    unfold zExp
    have hsq := sqrt_add_add_sqrt_sub_le hE.le
    calc 4 * π * Real.sqrt a * |b.im| * (Real.sqrt (E + (J : ℝ)) + Real.sqrt (E - (J : ℝ)))
        ≤ 4 * π * Real.sqrt a * R * (2 * Real.sqrt E) := by gcongr
      _ = 8 * π * Real.sqrt a * R * Real.sqrt E := by ring
  refine (norm_rhoC_le ha N M c j b hE.le).trans ?_
  have hmin : min 2 (8 * π ^ 2 * M * E / (c : ℝ) ^ 2) ≤ 8 * π ^ 2 * M * E / (c : ℝ) ^ 2 :=
    min_le_right _ _
  have hexp : Real.exp (zExp a b E J / (c : ℝ)) ≤ Real.exp (8 * π * Real.sqrt a * R * Real.sqrt E) :=
    Real.exp_le_exp.mpr hZ
  calc 8 * (min 2 (8 * π ^ 2 * M * E / (c : ℝ) ^ 2) * Real.exp (zExp a b E J / (c : ℝ))) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)
      ≤ 8 * ((8 * π ^ 2 * M * E / (c : ℝ) ^ 2) *
          Real.exp (8 * π * Real.sqrt a * R * Real.sqrt E)) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by gcongr
    _ = ((c : ℝ) ^ 2)⁻¹ *
        ((64 * π ^ 2 * M * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
          Real.exp (8 * π * Real.sqrt a * R * Real.sqrt E)) := by ring

/-- **Entirety of `rhoTot` in `b`:** for `a > 0` and `|J| < E`, `b ↦ rhoTot a N M j b E J` is
entire on `ℂ` (by `chiC_differentiable_A` and `Complex.differentiableOn_tsum_of_summable_norm`). -/
theorem rhoTot_differentiable_b {a : ℝ} (ha : 0 < a) (N M j : ℕ) {E : ℝ} {J : ℤ}
    (hE : |(J : ℝ)| < E) :
    Differentiable ℂ fun b : ℂ => rhoTot a N M j b E J := by
  intro b₀
  set R : ℝ := |b₀.im| + 1
  set K : ℝ := (64 * π ^ 2 * M * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
    Real.exp (8 * π * Real.sqrt a * R * Real.sqrt E)
  have hu : Summable fun n : ℕ => (1 / ((n : ℝ) + 1) ^ 2) * K :=
    ((by simpa using summable_inv_sq_shift 1 : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2)).mul_right K
  have hdiff : DifferentiableOn ℂ (fun b : ℂ => rhoTot a N M j b E J) (Metric.ball b₀ 1) := by
    unfold rhoTot
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun (n : ℕ) (b : ℂ) => rhoC a N M n.succPNat j b E J)
      (u := fun n : ℕ => (1 / ((n : ℝ) + 1) ^ 2) * K)
      hu (fun n => (rhoC_differentiable_b a N M n.succPNat j E J).differentiableOn)
      Metric.isOpen_ball fun n b hb => ?_
    have him : |b.im| ≤ R := by
      have hdist : ‖b - b₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hb
      have h1 : |b.im - b₀.im| ≤ 1 := by
        have := Complex.abs_im_le_norm (b - b₀)
        rw [Complex.sub_im] at this
        exact this.trans hdist.le
      have h2 := abs_sub_abs_le_abs_sub b.im b₀.im
      dsimp only [R]; linarith
    have hbd := norm_rhoC_le_strip ha N M n.succPNat j him hE
    have hnat : ((n.succPNat : ℕ) : ℝ) = (n : ℝ) + 1 := by simp [Nat.succPNat]
    rw [hnat, ← one_div] at hbd
    exact hbd
  exact hdiff.differentiableAt (Metric.ball_mem_nhds b₀ one_pos)

/-- Uniform horizontal-strip bound on `rhoTot` for `|Im b| ≤ R` and `|J| < E`. -/
lemma norm_rhoTot_le_strip {a : ℝ} (ha : 0 < a) (N M j : ℕ) {R : ℝ}
    {b : ℂ} (hb : |b.im| ≤ R) {E : ℝ} {J : ℤ} (hE : |(J : ℝ)| < E) :
    ‖rhoTot a N M j b E J‖ ≤
      (128 * π ^ 2 * M * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
        Real.exp (8 * π * Real.sqrt a * R * Real.sqrt E) := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE.le
  set K : ℝ := (64 * π ^ 2 * M * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
    Real.exp (8 * π * Real.sqrt a * R * Real.sqrt E)
  have hK0 : 0 ≤ K := by positivity
  let e : ℕ ≃ ℕ+ :=
    { toFun := Nat.succPNat
      invFun := fun c => (c : ℕ) - 1
      left_inv := fun n => by simp [Nat.succPNat]
      right_inv := fun c => PNat.eq (by have := c.pos; simp [Nat.succPNat]; omega) }
  have hsum_inv : ∑' n : ℕ, (((n.succPNat : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have heq : (∑' n : ℕ, (((n.succPNat : ℕ) : ℝ) ^ 2)⁻¹) = ∑' c : ℕ+, ((c : ℝ) ^ 2)⁻¹ :=
      e.tsum_eq (fun c : ℕ+ => ((c : ℝ) ^ 2)⁻¹)
    rw [heq]; exact tsum_pnat_inv_sq_le_two
  have hs_inv : Summable fun n : ℕ => (((n.succPNat : ℕ) : ℝ) ^ 2)⁻¹ :=
    e.summable_iff.mpr summable_pnat_inv_sq
  unfold rhoTot
  calc ‖∑' n : ℕ, rhoC a N M n.succPNat j b E J‖
      ≤ ∑' n : ℕ, ‖rhoC a N M n.succPNat j b E J‖ :=
        norm_tsum_le_tsum_norm (summable_norm_rhoC ha N M j b hE.le)
    _ ≤ ∑' n : ℕ, (((n.succPNat : ℕ) : ℝ) ^ 2)⁻¹ * K :=
        (summable_norm_rhoC ha N M j b hE.le).tsum_le_tsum
          (fun n => norm_rhoC_le_strip ha N M n.succPNat j hb hE) (hs_inv.mul_right K)
    _ = (∑' n : ℕ, (((n.succPNat : ℕ) : ℝ) ^ 2)⁻¹) * K := tsum_mul_right
    _ ≤ 2 * K := mul_le_mul_of_nonneg_right hsum_inv hK0
    _ = (128 * π ^ 2 * M * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
          Real.exp (8 * π * Real.sqrt a * R * Real.sqrt E) := by simp [K]; ring

/-- Completing the square for `16 π √a √E - (2π/3) E ≤ 192 π a - (π/3) E`. -/
private lemma exp_sqrt_absorb_strip {a E : ℝ} (ha : 0 ≤ a) (hE : 0 ≤ E) :
    16 * π * Real.sqrt a * Real.sqrt E - (2 * π / 3) * E ≤ 192 * π * a - (π / 3) * E := by
  have hsq : 0 ≤ (π / 3) * (Real.sqrt E - 24 * Real.sqrt a) ^ 2 := by positivity
  have hE2 : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE
  have ha2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hexp : (π / 3) * (Real.sqrt E - 24 * Real.sqrt a) ^ 2 =
      (π / 3) * E - 16 * π * Real.sqrt a * Real.sqrt E + 192 * π * a := by
    have h1 : (Real.sqrt E - 24 * Real.sqrt a) ^ 2 =
        Real.sqrt E ^ 2 - 48 * Real.sqrt a * Real.sqrt E + 576 * Real.sqrt a ^ 2 := by ring
    rw [h1, hE2, ha2]; ring
  linarith

/-- Summability of `J ↦ exp(-β |J|)` over `J : ℤ` for `β > 0`. -/
private lemma summable_exp_neg_abs_int_strip {β : ℝ} (hβ : 0 < β) :
    Summable fun J : ℤ => Real.exp (-β * |(J : ℝ)|) := by
  set r : ℝ := Real.exp (-β)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one hr0 hr1
  have hcomp : (fun J : ℤ => Real.exp (-β * |(J : ℝ)|)) = fun J : ℤ => r ^ J.natAbs := by
    ext J
    rw [← Real.exp_nat_mul]
    congr 1
    have hna : (J.natAbs : ℝ) = |(J : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
    rw [hna]; ring
  rw [hcomp, summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hgeom, by simpa using hgeom⟩

/-- **Strip holomorphy of `h8Spec` on odd Laguerre basis functions:**
for `a > 0` and any `N, M, j, m, n : ℕ`, `b ↦ h8Spec a (spinOddLaguerreBasis m n) N M j b` is
holomorphic on the wider open strip `spinStrip 1 = {|Im b| < 1}` (hence holomorphic on
`spinStrip (1/2)` and continuous on `{|Im b| ≤ 1/2}`). -/
theorem differentiableOn_h8Spec_oddLagBasis {a : ℝ} (ha : 0 < a) (N M j m n : ℕ) :
    DifferentiableOn ℂ (h8Spec a (spinOddLaguerreBasis m n) N M j) (spinStrip 1) := by
  set Φ := spinOddLaguerreBasis m n
  set K₀ : ℝ := (2 * (2 : ℝ) ^ (m + n)) * (128 * π ^ 2 * M) * Real.exp (192 * π * a)
  have hK₀_nn : 0 ≤ K₀ := by positivity
  -- Uniform bound on `|Im b| ≤ 2`
  have hdom_pt : ∀ (J : ℤ) {b : ℂ}, |b.im| ≤ 2 → ∀ {E : ℝ}, |(J : ℝ)| < E →
      ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J‖ ≤
        K₀ * ((E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(π / 3) * E)) := by
    intro J b hb E hE
    have hE0 : 0 ≤ E := (abs_nonneg _).trans hE.le
    have htL : 0 ≤ (E + (J : ℝ)) / 2 := by linarith [(abs_lt.mp hE).1]
    have htR : 0 ≤ (E - (J : ℝ)) / 2 := by linarith [(abs_lt.mp hE).2]
    have hΦ_bd : |spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2)| ≤
        (2 * (2 : ℝ) ^ (m + n)) * Real.exp (-(2 * π / 3) * E) := by
      unfold spinEvalT
      have h1 := abs_spinOddLaguerreBasis_le (θ := 1 / 2) (by norm_num) (by norm_num) m n
        (Real.sqrt (2 * ((E + (J : ℝ)) / 2)), Real.sqrt (2 * ((E - (J : ℝ)) / 2)))
      have hsqL : Real.sqrt (2 * ((E + (J : ℝ)) / 2)) ^ 2 = E + (J : ℝ) := by
        rw [Real.sq_sqrt (by linarith)]; ring
      have hsqR : Real.sqrt (2 * ((E - (J : ℝ)) / 2)) ^ 2 = E - (J : ℝ) := by
        rw [Real.sq_sqrt (by linarith)]; ring
      have hcoef : ((1 - (1 / 2 : ℝ))⁻¹ * ((1 / 2 : ℝ)⁻¹) ^ (m + n)) = 2 * (2 : ℝ) ^ (m + n) := by
        norm_num
      have hexp : Real.exp (-π * ((1 - (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ))) * (E + (J : ℝ))) *
          Real.exp (-π * ((1 - (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ))) * (E - (J : ℝ))) =
          Real.exp (-(2 * π / 3) * E) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsqL, hsqR, hcoef, mul_assoc (2 * (2 : ℝ) ^ (m + n)), hexp] at h1
      exact h1
    have hrho_bd := norm_rhoTot_le_strip ha N M j hb hE
    have habs : Real.exp (-(2 * π / 3) * E) * Real.exp (8 * π * Real.sqrt a * 2 * Real.sqrt E) ≤
        Real.exp (192 * π * a) * Real.exp (-(π / 3) * E) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [exp_sqrt_absorb_strip ha.le hE0])
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2)| * ‖rhoTot a N M j b E J‖
        ≤ ((2 * (2 : ℝ) ^ (m + n)) * Real.exp (-(2 * π / 3) * E)) *
          ((128 * π ^ 2 * M * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
            Real.exp (8 * π * Real.sqrt a * 2 * Real.sqrt E)) :=
          mul_le_mul hΦ_bd hrho_bd (norm_nonneg _) (by positivity)
      _ = ((2 * (2 : ℝ) ^ (m + n)) * (128 * π ^ 2 * M)) * (E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
          (Real.exp (-(2 * π / 3) * E) * Real.exp (8 * π * Real.sqrt a * 2 * Real.sqrt E)) := by ring
      _ ≤ ((2 * (2 : ℝ) ^ (m + n)) * (128 * π ^ 2 * M)) * (E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
          (Real.exp (192 * π * a) * Real.exp (-(π / 3) * E)) := by gcongr
      _ = K₀ * ((E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(π / 3) * E)) := by
          simp only [K₀]; ring
  -- Differentiability of each spin row `J` on `spinStrip 1`
  have hrow_diff : ∀ J : ℤ, DifferentiableOn ℂ (fun b : ℂ =>
      ∫ E in Ioi |(J : ℝ)|,
        ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J) (spinStrip 1) := by
    intro J b₀ hb₀
    have hb₀_im : |b₀.im| < 1 := hb₀
    let F : ℂ → ℝ → ℂ := fun b E =>
      ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
        rhoTot a N M j b E J
    have hF_meas : ∀ᶠ b in 𝓝 b₀, AEStronglyMeasurable (F b) (volume.restrict (Ioi |(J : ℝ)|)) :=
      Filter.Eventually.of_forall fun b =>
        ((integrable_and_summable_oddLagBasis_rhoTot a N M j b m n).1 J).aestronglyMeasurable
    have hF_int : Integrable (F b₀) (volume.restrict (Ioi |(J : ℝ)|)) :=
      (integrable_and_summable_oddLagBasis_rhoTot a N M j b₀ m n).1 J
    have hF'_meas : AEStronglyMeasurable (fun E => deriv (F · E) b₀)
        (volume.restrict (Ioi |(J : ℝ)|)) := by
      let q : ℕ → ℝ → ℂ := fun k E =>
        (((k : ℝ) + 1 : ℝ) : ℂ) * (F (b₀ + ((((k : ℝ) + 1 : ℝ) : ℂ))⁻¹) E - F b₀ E)
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := q) (fun k => ?_) ?_
      · exact aestronglyMeasurable_const.mul
          (((integrable_and_summable_oddLagBasis_rhoTot a N M j _ m n).1 J).aestronglyMeasurable.sub
            ((integrable_and_summable_oddLagBasis_rhoTot a N M j b₀ m n).1 J).aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
        have hd : HasDerivAt (F · E) (deriv (F · E) b₀) b₀ :=
          ((rhoTot_differentiable_b ha N M j (mem_Ioi.mp hE)).const_mul _ b₀).hasDerivAt
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
        have htend_h : Tendsto (fun k : ℕ => ((((k : ℝ) + 1 : ℝ) : ℂ))⁻¹) atTop (𝓝[≠] (0 : ℂ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hr : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
              (Complex.continuous_ofReal.continuousAt.tendsto.comp hr)
          · exact Filter.Eventually.of_forall fun k => by
              simp only [mem_compl_iff, mem_singleton_iff, inv_eq_zero]
              exact_mod_cast (show (k : ℝ) + 1 ≠ 0 by positivity)
        have hcomp := hslope.comp htend_h
        refine hcomp.congr fun k => ?_
        dsimp only [Function.comp_apply, q]
        rw [smul_eq_mul, inv_inv]
    have hrow_dom := integrableOn_and_integral_Ioi_row_le (lam := π / 3) (by positivity) (J : ℝ)
    have hbound : ∀ᵐ E ∂(volume.restrict (Ioi |(J : ℝ)|)),
        ∀ x ∈ Metric.ball b₀ (1 / 2 : ℝ),
          ‖deriv (F · E) x‖ ≤
            (2 * K₀) * ((E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(π / 3) * E)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE x hx
      have hEv : |(J : ℝ)| < E := mem_Ioi.mp hE
      have hsph : ∀ z ∈ Metric.sphere x (1 / 2 : ℝ),
          ‖F z E‖ ≤ K₀ * ((E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(π / 3) * E)) := by
        intro z hz
        have hzx : |z.im - x.im| ≤ 1 / 2 := by
          have hdist : ‖z - x‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
          have := Complex.abs_im_le_norm (z - x)
          rw [Complex.sub_im] at this
          exact this.trans hdist.le
        have hxb : |x.im - b₀.im| ≤ 1 / 2 := by
          have hdist : ‖x - b₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
          have := Complex.abs_im_le_norm (x - b₀)
          rw [Complex.sub_im] at this
          exact this.trans hdist.le
        have hzim : |z.im| ≤ 2 := by
          have h1 := abs_sub_abs_le_abs_sub z.im x.im
          have h2 := abs_sub_abs_le_abs_sub x.im b₀.im
          linarith
        exact hdom_pt J hzim hEv
      have hent : Differentiable ℂ (F · E) :=
        (rhoTot_differentiable_b ha N M j hEv).const_mul _
      have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 2)
        hent.diffContOnCl hsph
      calc ‖deriv (F · E) x‖
          ≤ K₀ * ((E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(π / 3) * E)) / (1 / 2 : ℝ) := hc
        _ = (2 * K₀) * ((E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(π / 3) * E)) := by ring
    have hdiff_ae : ∀ᵐ E ∂(volume.restrict (Ioi |(J : ℝ)|)),
        ∀ x ∈ Metric.ball b₀ (1 / 2 : ℝ), HasDerivAt (F · E) (deriv (F · E) x) x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE x _
      exact ((rhoTot_differentiable_b ha N M j (mem_Ioi.mp hE)).const_mul _ x).hasDerivAt
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds b₀ (by norm_num : (0 : ℝ) < 1 / 2))
      hF_meas hF_int hF'_meas hbound (hrow_dom.1.const_mul (2 * K₀)) hdiff_ae
    exact hd.2.differentiableAt.differentiableWithinAt
  -- Uniform summable majorant over `J : ℤ` on `spinStrip 1`
  have hopen : IsOpen (spinStrip 1) :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hu_sum : Summable fun J : ℤ => (K₀ * (6 / π)) * Real.exp (-(π / 6) * |(J : ℝ)|) :=
    (summable_exp_neg_abs_int_strip (by positivity : 0 < π / 6)).mul_left _
  have htsum_diff : DifferentiableOn ℂ (fun b : ℂ => ∑' J : ℤ,
      ∫ E in Ioi |(J : ℝ)|,
        ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J) (spinStrip 1) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu_sum hrow_diff hopen fun J b hb => ?_
    have hb2 : |b.im| ≤ 2 := le_trans (le_of_lt hb) (by norm_num)
    have hrow_dom := integrableOn_and_integral_Ioi_row_le (lam := π / 3) (by positivity) (J : ℝ)
    have hint_J := (integrable_and_summable_oddLagBasis_rhoTot a N M j b m n).1 J
    calc ‖∫ E in Ioi |(J : ℝ)|,
          ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j b E J‖
        ≤ ∫ E in Ioi |(J : ℝ)|,
            ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoTot a N M j b E J‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ E in Ioi |(J : ℝ)|,
            K₀ * ((E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(π / 3) * E)) :=
          setIntegral_mono_on hint_J.norm (hrow_dom.1.const_mul K₀) measurableSet_Ioi
            fun E hE => hdom_pt J hb2 (mem_Ioi.mp hE)
      _ = K₀ * ∫ E in Ioi |(J : ℝ)|,
            (E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(π / 3) * E) :=
          integral_const_mul _ _
      _ ≤ K₀ * ((2 / (π / 3)) * Real.exp (-(π / 3 * |(J : ℝ)| / 2))) :=
          mul_le_mul_of_nonneg_left hrow_dom.2 hK₀_nn
      _ = (K₀ * (6 / π)) * Real.exp (-(π / 6) * |(J : ℝ)|) := by
          have harg : -(π / 3 * |(J : ℝ)| / 2) = -(π / 6) * |(J : ℝ)| := by ring
          rw [harg]; ring
  exact htsum_diff.neg

/-- Every `Φ ∈ spinOddLagSpan` belongs to `SpinTestClass a` (for `a ≥ 2`). -/
lemma spinOddLagSpan_subset_SpinTestClass {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ}
    (hΦ : Φ ∈ spinOddLagSpan) : SpinTestClass a Φ := by
  have hΨ : ∃ Ψ : ℝ × ℝ → ℝ, SpinCertifiedT a Ψ ∧ Φ = spinLiftTToR Ψ := by
    refine Submodule.span_induction
      (p := fun f _ => ∃ Ψ : ℝ × ℝ → ℝ, SpinCertifiedT a Ψ ∧ f = spinLiftTToR Ψ)
      ?_ ?_ ?_ ?_ hΦ
    · rintro _ ⟨m, n, hmn, rfl⟩
      exact ⟨spinOddLagBasisT m n, Submodule.subset_span (Or.inl ⟨m, n, hmn, rfl⟩), rfl⟩
    · exact ⟨0, Submodule.zero_mem _, rfl⟩
    · rintro f g _ _ ⟨Ψ₁, h₁, rfl⟩ ⟨Ψ₂, h₂, rfl⟩
      exact ⟨Ψ₁ + Ψ₂, Submodule.add_mem _ h₁ h₂, rfl⟩
    · rintro r f _ ⟨Ψ, hΨ, rfl⟩
      exact ⟨r • Ψ, Submodule.smul_mem _ r hΨ, rfl⟩
  obtain ⟨Ψ, hΨ, rfl⟩ := hΨ
  exact (spinLiftTToR_mem_SpinTestClassJ ha hΨ).base

/-- **Closed-strip `eq:L3` on an odd Laguerre basis function (`isl:F1`(3)):**
for `a ≥ 2`, `1 ≤ N`, `M, j : ℕ`, `Odd (m + n)`, and every `|Im b| ≤ 1/2`,
`h8F a (spinOddLaguerreBasis m n) N M j b = h8Spec a (spinOddLaguerreBasis m n) N M j b`. -/
theorem spinZ_eqL3_oddLagBasis_strip {a : ℝ} (ha : 2 ≤ a) {N : ℕ} (hN : 1 ≤ N) (M j : ℕ)
    {m n : ℕ} (hmn : Odd (m + n)) {b : ℂ} (hb : |b.im| ≤ 1 / 2) :
    h8F a (spinOddLaguerreBasis m n) N M j b = h8Spec a (spinOddLaguerreBasis m n) N M j b := by
  have hΦ : SpinTestClass a (spinOddLaguerreBasis m n) :=
    spinOddLagSpan_subset_SpinTestClass ha (Submodule.subset_span ⟨m, n, hmn, rfl⟩)
  have hhol1 := differentiableOn_h8Spec_oddLagBasis (by linarith : 0 < a) N M j m n
  have hhol : DifferentiableOn ℂ (h8Spec a (spinOddLaguerreBasis m n) N M j) (spinStrip (1 / 2)) :=
    hhol1.mono fun z hz => lt_trans (show |z.im| < 1 / 2 from hz) (by norm_num)
  have hcont : ContinuousOn (h8Spec a (spinOddLaguerreBasis m n) N M j) {z : ℂ | |z.im| ≤ 1 / 2} :=
    hhol1.continuousOn.mono fun z hz => lt_of_le_of_lt (show |z.im| ≤ 1 / 2 from hz) (by norm_num)
  have hreal : ∀ x : ℝ, h8Spec a (spinOddLaguerreBasis m n) N M j (x : ℂ) =
      ((h8Shift a (spinOddLaguerreBasis m n) N M j x : ℝ) : ℂ) :=
    fun x => (spinZ_eqL3_oddLagBasis_real (by linarith) N M j x hmn).symm
  exact (eqOn_h8F_closedStrip_of_real ha hΦ hN M j hhol hcont hreal b hb).symm

/-- Integrability of `h8Integrand` on `ℝ × ℝ` for any `Φ ∈ SpinTestClass a` and `|Im b| ≤ 1/2`. -/
private lemma integrable_h8Integrand_strip {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ}
    (hΦ : SpinTestClass a Φ) {N : ℕ} (hN : 1 ≤ N) (M j : ℕ) {b : ℂ} (hb : |b.im| ≤ 1 / 2) :
    Integrable (h8Integrand a Φ N M j b) := by
  refine (hΦ.int_M2.const_mul (2 * ((4 * a + 8 * π ^ 2) * N) ^ 2)).mono'
    (h8Integrand_continuous_param hΦ.cont N M j b).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => h8Integrand_norm_le ha N M j hN hb p)

/-- **Closed-strip `eq:L3` on `\mathcal L_{\rm odd}` (`isl:F1`(3)):**
for every `a ≥ 2`, `1 ≤ N`, `M, j : ℕ`, `Φ ∈ spinOddLagSpan`, and every `|Im b| ≤ 1/2`,
`h8F a Φ N M j b = h8Spec a Φ N M j b` with absolute convergence of every row integral and the `J`-sum. -/
theorem spinZ_eqL3_oddLagSpan_strip {a : ℝ} (ha : 2 ≤ a) {N : ℕ} (hN : 1 ≤ N) (M j : ℕ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : Φ ∈ spinOddLagSpan) {b : ℂ} (hb : |b.im| ≤ 1 / 2) :
    (∀ J : ℤ, IntegrableOn
      (fun E : ℝ =>
        ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J)
      (Ioi |(J : ℝ)|)) ∧
    (Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J‖) ∧
    h8F a Φ N M j b = h8Spec a Φ N M j b := by
  refine Submodule.span_induction
    (p := fun f hf =>
      (∀ J : ℤ, IntegrableOn
        (fun E : ℝ =>
          ((spinEvalT f ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j b E J)
        (Ioi |(J : ℝ)|)) ∧
      (Summable fun J : ℤ =>
        ∫ E in Ioi |(J : ℝ)|,
          ‖((spinEvalT f ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j b E J‖) ∧
      h8F a f N M j b = h8Spec a f N M j b)
    ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨m, n, hmn, rfl⟩
    obtain ⟨hi, hs⟩ := integrable_and_summable_oddLagBasis_rhoTot a N M j b m n
    exact ⟨hi, hs, spinZ_eqL3_oddLagBasis_strip ha hN M j hmn hb⟩
  · refine ⟨fun J => ?_, ?_, ?_⟩
    · simp only [spinEvalT, Pi.zero_apply, Complex.ofReal_zero, zero_mul]; exact integrableOn_zero
    · simp only [spinEvalT, Pi.zero_apply, Complex.ofReal_zero, zero_mul, norm_zero, integral_zero]
      exact summable_zero
    · simp [h8F, h8Integrand, h8Spec, spinEvalT]
  · rintro f g hf hg ⟨hfi, hfs, hfeq⟩ ⟨hgi, hgs, hgeq⟩
    have hpt : ∀ (J : ℤ) (E : ℝ),
        ((spinEvalT (f + g) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J =
          ((spinEvalT f ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J +
          ((spinEvalT g ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J := by
      intro J E; unfold spinEvalT; simp only [Pi.add_apply]; push_cast; ring
    have hi : ∀ J : ℤ, IntegrableOn
        (fun E : ℝ =>
          ((spinEvalT (f + g) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J)
        (Ioi |(J : ℝ)|) := fun J =>
      IntegrableOn.congr_fun ((hfi J).add (hgi J)) (fun E _ => (hpt J E).symm) measurableSet_Ioi
    have hs : Summable fun J : ℤ =>
        ∫ E in Ioi |(J : ℝ)|,
          ‖((spinEvalT (f + g) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J‖ := by
      refine (hfs.add hgs).of_nonneg_of_le
        (fun J => setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _) fun J => ?_
      calc ∫ E in Ioi |(J : ℝ)|,
            ‖((spinEvalT (f + g) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J‖
          ≤ ∫ E in Ioi |(J : ℝ)|,
              (‖((spinEvalT f ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J‖ +
               ‖((spinEvalT g ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J‖) :=
            setIntegral_mono_on (hi J).norm ((hfi J).norm.add (hgi J).norm) measurableSet_Ioi
              fun E _ => by rw [hpt J E]; exact norm_add_le _ _
        _ = _ := integral_add (hfi J).norm (hgi J).norm
    refine ⟨hi, hs, ?_⟩
    have hfTC := spinOddLagSpan_subset_SpinTestClass ha hf
    have hgTC := spinOddLagSpan_subset_SpinTestClass ha hg
    have hF_add : h8F a (f + g) N M j b = h8F a f N M j b + h8F a g N M j b := by
      unfold h8F
      have h1 := integrable_h8Integrand_strip ha hfTC hN M j hb
      have h2 := integrable_h8Integrand_strip ha hgTC hN M j hb
      have hptF : h8Integrand a (f + g) N M j b = fun p => h8Integrand a f N M j b p + h8Integrand a g N M j b p := by
        ext p; unfold h8Integrand; simp only [Pi.add_apply]; push_cast; ring
      rw [hptF, integral_add h1 h2, neg_add]
    have hf_sum : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
        ((spinEvalT f ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J :=
      Summable.of_norm (hfs.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun _ => norm_integral_le_integral_norm _))
    have hg_sum : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
        ((spinEvalT g ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J :=
      Summable.of_norm (hgs.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun _ => norm_integral_le_integral_norm _))
    rw [hF_add, hfeq, hgeq]
    unfold h8Spec
    rw [← neg_add, ← hf_sum.tsum_add hg_sum]
    congr 1
    refine tsum_congr fun J => ?_
    rw [← integral_add (hfi J) (hgi J)]
    exact setIntegral_congr_fun measurableSet_Ioi fun E _ => (hpt J E).symm
  · rintro r f _ ⟨hfi, hfs, hfeq⟩
    have hpt : ∀ (J : ℤ) (E : ℝ),
        ((spinEvalT (r • f) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J =
          (r : ℂ) * (((spinEvalT f ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J) := by
      intro J E; unfold spinEvalT; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have hi : ∀ J : ℤ, IntegrableOn
        (fun E : ℝ =>
          ((spinEvalT (r • f) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J)
        (Ioi |(J : ℝ)|) := fun J =>
      IntegrableOn.congr_fun ((hfi J).const_mul (r : ℂ)) (fun E _ => (hpt J E).symm) measurableSet_Ioi
    have hs : Summable fun J : ℤ =>
        ∫ E in Ioi |(J : ℝ)|,
          ‖((spinEvalT (r • f) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J‖ := by
      refine (hfs.mul_left |r|).congr fun J => ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
      rw [hpt J E, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine ⟨hi, hs, ?_⟩
    have hF_smul : h8F a (r • f) N M j b = (r : ℂ) * h8F a f N M j b := by
      unfold h8F
      have hptF : h8Integrand a (r • f) N M j b = fun p => (r : ℂ) * h8Integrand a f N M j b p := by
        ext p; unfold h8Integrand; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
      rw [hptF, integral_const_mul, mul_neg]
    rw [hF_smul, hfeq]
    unfold h8Spec
    rw [mul_neg, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun J => ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun E _ => (hpt J E).symm

/-! ## Section 2: Slice transfer via `narainBJ` / `B ≤ 2 B_eff` and `M_2`-continuity of `h8Spec` -/

/-- `SpinTestClass a` is closed under subtraction (for `a ≥ 2`). -/
lemma spinTestClass_sub {a : ℝ} (ha : 2 ≤ a) {f g : ℝ × ℝ → ℝ}
    (hf : SpinTestClass a f) (hg : SpinTestClass a g) : SpinTestClass a (f - g) := by
  have hfo : 𝓕 (spinToEuc (f - g)) = -(spinToEuc (f - g)) := by
    have heq : spinToEuc (f - g) = spinToEuc f - spinToEuc g := by
      ext v; simp [spinToEuc]
    have hfi : Integrable (spinToEuc f) := by
      let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))
      have hmpe : MeasurePreserving e volume volume :=
        (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp (PiLp.volume_preserving_ofLp (Fin 2))
      exact (hmpe.integrable_comp_emb e.measurableEmbedding).mpr hf.int.ofReal
    have hgi : Integrable (spinToEuc g) := by
      let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))
      have hmpe : MeasurePreserving e volume volume :=
        (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp (PiLp.volume_preserving_ofLp (Fin 2))
      exact (hmpe.integrable_comp_emb e.measurableEmbedding).mpr hg.int.ofReal
    rw [heq]
    ext w
    simp only [Real.fourier_eq, Pi.sub_apply, Pi.neg_apply]
    have hi1 : Integrable (fun v : EuclideanSpace ℝ (Fin 2) => 𝐞 (-⟪v, w⟫) • spinToEuc f v) :=
      (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
        (L := innerₗ (EuclideanSpace ℝ (Fin 2))) continuous_inner w).2 hfi
    have hi2 : Integrable (fun v : EuclideanSpace ℝ (Fin 2) => 𝐞 (-⟪v, w⟫) • spinToEuc g v) :=
      (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
        (L := innerₗ (EuclideanSpace ℝ (Fin 2))) continuous_inner w).2 hgi
    simp_rw [smul_sub]
    rw [integral_sub hi1 hi2, ← Real.fourier_eq, ← Real.fourier_eq, hf.fourier_odd, hg.fourier_odd]
    simp; ring
  have hint_M2 : Integrable (fun p : ℝ × ℝ => |(f - g) p| * spinV1 a p.1 * spinV1 a p.2) := by
    refine (hf.int_M2.add hg.int_M2).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hV1 : Continuous (spinV1 a) := by unfold spinV1; fun_prop
      exact (((hf.cont.sub hg.cont).abs.mul (hV1.comp continuous_fst)).mul
        (hV1.comp continuous_snd)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (spinV1_nonneg ha p.1))
          (spinV1_nonneg ha p.2))]
      have htri := abs_sub (f p) (g p)
      have hv := mul_nonneg (spinV1_nonneg ha p.1) (spinV1_nonneg ha p.2)
      dsimp only [Pi.sub_apply, Pi.add_apply]
      nlinarith
  exact ⟨hf.cont.sub hg.cont, hf.int.sub hg.int,
    ⟨fun x y => by simp [hf.d4_inv.1, hg.d4_inv.1],
     fun x y => by simp [hf.d4_inv.2.1, hg.d4_inv.2.1],
     fun x y => by simp [hf.d4_inv.2.2, hg.d4_inv.2.2]⟩, hfo, hint_M2⟩

/-- Measurable version of `exists_narainDominates` (`SpinZNarainDensity`): there exists a
nonnegative density `ρB` whose `ENNReal.ofReal` is measurable on each spin slice `J`, dominates
the Narain fibres (`NarainDominates`), and satisfies `ρB(·, J) dE ≤ narainBJ a J`. -/
lemma exists_measurable_narainDominates (a : ℝ) :
    ∃ ρB : ℝ → ℤ → ℝ, (∀ E J, 0 ≤ ρB E J) ∧
      (∀ J : ℤ, Measurable fun E : ℝ => ENNReal.ofReal (ρB E J)) ∧
      NarainDominates a ρB ∧
      ∀ J : ℤ, volume.withDensity (fun E => ENNReal.ofReal (ρB E J)) ≤ narainBJ a J := by
  let ρ0 : ℝ → ℤ → ℝ := fun E J => ((narainBJ a J).rnDeriv volume E).toReal
  refine ⟨fun E J => max (ρ0 E J) (fibJ a J E), fun _ _ => le_max_of_le_left ENNReal.toReal_nonneg,
    fun J => ?_, ⟨fun E J hJ hE => ?_, fun E hE => ?_⟩, fun J => ?_⟩
  · have hEq : (fun E : ℝ => ENNReal.ofReal (max (ρ0 E J) (fibJ a J E))) =
        fun E => max (ENNReal.ofReal (ρ0 E J)) (fibF a J E) := by
      ext E
      rw [ENNReal.ofReal_max, ofReal_fibJ]
    rw [hEq]
    have hm0 : Measurable fun E : ℝ => ENNReal.ofReal (ρ0 E J) :=
      ENNReal.measurable_ofReal.comp (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _))
    exact hm0.max (measurable_fibF a J)
  · have hJ0 : J ≠ 0 := fun h => by simp [h] at hJ
    have : fibJ a J E = rhoFib (fun E => Rplus E (J : ℝ)) a E := by simp [fibJ, hJ0, hE]
    rw [← this]; exact le_max_right _ _
  · have : fibJ a 0 E = rhoFib Rone a E := by simp [fibJ, hE]
    rw [← this]; exact le_max_right _ _
  · have hae1 := fibF_ae_le a J
    have hae2 := Measure.rnDeriv_lt_top (narainBJ a J) volume
    have hae : ∀ᵐ E ∂(volume : Measure ℝ), fibJ a J E ≤ ρ0 E J := by
      filter_upwards [hae1, hae2] with E h1 h2
      rw [← ofReal_fibJ] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal h2.ne).mp h1
    have heq : (fun E => ENNReal.ofReal (max (ρ0 E J) (fibJ a J E))) =ᵐ[volume]
        (narainBJ a J).rnDeriv volume := by
      filter_upwards [hae, hae2] with E h1 h2
      rw [max_eq_left h1]
      exact ENNReal.ofReal_toReal h2.ne
    rw [withDensity_congr_ae heq]
    exact Measure.withDensity_rnDeriv_le _ _

/-- Combined `c = 1` and `c ≥ 2` constant in `eq:L11` (`spinnotes:L2`(2)):
`‖rhoTot‖ ≤ spinL11Const a N M * (rhoV + ρB)`. -/
noncomputable def spinL11Const (a : ℝ) (N M : ℕ) : ℝ :=
  102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 * a + ((N : ℝ) ^ 2 + (M : ℝ)) * a ^ 2 * Real.exp (-(gammaK * a)))

lemma spinL11Const_nonneg {a : ℝ} (ha : 0 ≤ a) (N M : ℕ) : 0 ≤ spinL11Const a N M := by
  unfold spinL11Const; positivity

/-- Pointwise bound on `‖rhoTot‖` from `spinZ_L11` (`eq:L11`, `a ≥ 100`, `6 ∣ N`, `|Im b| ≤ 1/2`). -/
theorem norm_rhoTot_le_L11 {a E : ℝ} {J : ℤ} (ha : 100 ≤ a) {N : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    {M : ℕ} (hM : 1 ≤ M) (j : ℕ) {b : ℂ} (hb : |b.im| ≤ 1 / 2) (hEJ : |(J : ℝ)| < E)
    {ρB : ℝ → ℤ → ℝ} (hd : NarainDominates a ρB) :
    ‖rhoTot a N M j b E J‖ ≤ spinL11Const a N M * (rhoV a E J + ρB E J) := by
  obtain ⟨hc1, hc2⟩ := spinZ_L11 ha hN hN1 hM j hb hEJ hd
  have hsum := summable_norm_rhoC (a := a) (by linarith : 0 < a) N M j b hEJ.le
  have hsplit : (∑' n : ℕ, ‖rhoC a N M n.succPNat j b E J‖) =
      ‖rhoC a N M 1 j b E J‖ + rhoGe2 a N M j b E J := by
    rw [hsum.tsum_eq_zero_add]
    rfl
  calc ‖rhoTot a N M j b E J‖
      ≤ ∑' n : ℕ, ‖rhoC a N M n.succPNat j b E J‖ := norm_tsum_le_tsum_norm hsum
    _ = ‖rhoC a N M 1 j b E J‖ + rhoGe2 a N M j b E J := hsplit
    _ ≤ 102400 * π ^ 2 / 3 * (N : ℝ) ^ 2 * a * (rhoV a E J + ρB E J) +
          102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + M) * a ^ 2 *
            Real.exp (-(gammaK * a)) * (rhoV a E J + ρB E J) := add_le_add hc1 hc2
    _ = spinL11Const a N M * (rhoV a E J + ρB E J) := by unfold spinL11Const; ring

/-- Slice-bound transfer from `ρB dE ≤ narainBJ a J` and `B ≤ 2 B_eff` (`narainBeff_ge`) to
`∫⁻ f dB_eff` (`POINCARE_LAYER_DESIGN.md` §3a P6b). -/
theorem tsum_lintegral_rhoB_le {a : ℝ} (ha : 0 < a) {ρB : ℝ → ℤ → ℝ}
    (hρB_meas : ∀ J : ℤ, Measurable fun E : ℝ => ENNReal.ofReal (ρB E J))
    (hρB_le : ∀ J : ℤ, volume.withDensity (fun E => ENNReal.ofReal (ρB E J)) ≤ narainBJ a J)
    {f : ℝ × ℝ → ENNReal} (hf : Measurable f) :
    (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J)) ≤
      2 * ∫⁻ p, f p ∂(narainBeff a) := by
  have hslice : ∀ J : ℤ,
      (∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J)) ≤
        ∫⁻ p in {p : ℝ × ℝ | p.1 - p.2 = J}, f p ∂(narainB a) := by
    intro J
    calc ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J)
        ≤ ∫⁻ E, f (sliceMap J E) * ENNReal.ofReal (ρB E J) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ E, ENNReal.ofReal (ρB E J) * f (sliceMap J E) := by
            congr 1; ext E; exact mul_comm _ _
      _ = ∫⁻ E, f (sliceMap J E) ∂(volume.withDensity (fun E => ENNReal.ofReal (ρB E J))) :=
            (lintegral_withDensity_eq_lintegral_mul volume (hρB_meas J)
              (hf.comp (measurable_sliceMap J))).symm
      _ ≤ ∫⁻ E, f (sliceMap J E) ∂(narainBJ a J) := lintegral_mono' (hρB_le J) le_rfl
      _ = ∫⁻ p in {p : ℝ × ℝ | p.1 - p.2 = J}, f (sliceMap J (p.1 + p.2)) ∂(narainB a) := by
            unfold narainBJ
            exact lintegral_map (hf.comp (measurable_sliceMap J)) (measurable_fst.add measurable_snd)
      _ = ∫⁻ p in {p : ℝ × ℝ | p.1 - p.2 = J}, f p ∂(narainB a) := by
            refine setLIntegral_congr_fun (measurableSet_diagJ J) fun p hp => ?_
            have hinv : sliceMap J (p.1 + p.2) = p := by
              have hp' : p.1 - p.2 = (J : ℝ) := hp
              unfold sliceMap
              ext <;> dsimp only <;> linarith
            rw [hinv]
  have hdisj : Pairwise fun J₁ J₂ : ℤ =>
      Disjoint {p : ℝ × ℝ | p.1 - p.2 = J₁} {p : ℝ × ℝ | p.1 - p.2 = J₂} := by
    intro J₁ J₂ hne
    rw [Set.disjoint_left]
    intro p h1 h2
    have h1' : p.1 - p.2 = (J₁ : ℝ) := h1
    have h2' : p.1 - p.2 = (J₂ : ℝ) := h2
    exact hne (Int.cast_injective (α := ℝ) (h1'.symm.trans h2'))
  have hsumB : (∑' J : ℤ, ∫⁻ p in {p : ℝ × ℝ | p.1 - p.2 = J}, f p ∂(narainB a)) ≤
      ∫⁻ p, f p ∂(narainB a) := by
    rw [← lintegral_iUnion measurableSet_diagJ hdisj]
    exact setLIntegral_le_lintegral _ _
  have hB_Beff : ∫⁻ p, f p ∂(narainB a) ≤ 2 * ∫⁻ p, f p ∂(narainBeff a) := by
    have h1 : (2⁻¹ : ENNReal) * ∫⁻ p, f p ∂(narainB a) ≤ ∫⁻ p, f p ∂(narainBeff a) := by
      calc (2⁻¹ : ENNReal) * ∫⁻ p, f p ∂(narainB a)
          = ∫⁻ p, f p ∂((2⁻¹ : ENNReal) • narainB a) := by rw [lintegral_smul_measure, smul_eq_mul]
        _ ≤ ∫⁻ p, f p ∂(narainBeff a) := lintegral_mono' (narainBeff_ge ha) le_rfl
    have h2 : (2 : ENNReal) * ((2⁻¹ : ENNReal) * ∫⁻ p, f p ∂(narainB a)) ≤
        (2 : ENNReal) * ∫⁻ p, f p ∂(narainBeff a) := by gcongr
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at h2
    exact h2
  exact (tsum_le_tsum hslice).trans (hsumB.trans hB_Beff)

/-- **Absolute convergence and `M[Φ]` domination of `h8Spec` on `SpinTestClass a`**
(`spinnotes:L2`(2), `spinnotes:L0b`(3)): for `a ≥ 100`, `6 ∣ N`, `1 ≤ N`, `1 ≤ M`, `j : ℕ`,
`|Im b| ≤ 1/2`, and every `Φ ∈ SpinTestClass a`:
1. Every spin row `E ↦ spinEvalT Φ ((E+J)/2, (E-J)/2) * rhoTot a N M j b E J` is integrable on `Ioi |J|`.
2. The row `L¹` norms are summable over `J : ℤ` with sum `≤ 2 * spinL11Const a N M * ∫ p, |spinEvalT Φ p| ∂(muPlus a)`.
3. Consequently `‖h8Spec a Φ N M j b‖ ≤ 2 * spinL11Const a N M * ∫ p, |spinEvalT Φ p| ∂(muPlus a)`. -/
theorem h8Spec_bound_muPlus {a : ℝ} (ha : 100 ≤ a) {N : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    {M : ℕ} (hM : 1 ≤ M) (j : ℕ) {b : ℂ} (hb : |b.im| ≤ 1 / 2)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    (∀ J : ℤ, IntegrableOn
      (fun E : ℝ =>
        ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J)
      (Ioi |(J : ℝ)|)) ∧
    (Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J‖) ∧
    (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
      ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
        rhoTot a N M j b E J‖) ≤
      2 * spinL11Const a N M * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) ∧
    ‖h8Spec a Φ N M j b‖ ≤
      2 * spinL11Const a N M * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  have ha0 : 0 < a := by linarith
  have ha2 : 2 ≤ a := by linarith
  obtain ⟨ρB, hρB_nn, hρB_meas, hd, hρB_le⟩ := exists_measurable_narainDominates a
  obtain ⟨C_tr, _, htr⟩ := spinZ_L0b_part1 ha2
  obtain ⟨_, hmu_abs_int, _⟩ := htr hΦ
  have hEval_cont : Continuous (spinEvalT Φ) := by
    unfold spinEvalT
    exact hΦ.cont.comp ((Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).prodMk
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_snd)))
  let f : ℝ × ℝ → ENNReal := fun p => ENNReal.ofReal |spinEvalT Φ p|
  have hf_meas : Measurable f := ENNReal.measurable_ofReal.comp (measurable_abs.comp hEval_cont.measurable)
  set K : ℝ := spinL11Const a N M
  have hK0 : 0 ≤ K := spinL11Const_nonneg ha0.le N M
  -- `ENNReal` total bound against `muPlus a`
  have hrow_enn : ∀ J : ℤ,
      (∫⁻ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoTot a N M j b E J‖ₑ) ≤
      ENNReal.ofReal K *
        ((∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (rhoV a E J)) +
         (∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J))) := by
    intro J
    have hm1 : Measurable fun E : ℝ => f (sliceMap J E) * ENNReal.ofReal (rhoV a E J) :=
      (hf_meas.comp (measurable_sliceMap J)).mul (ENNReal.measurable_ofReal.comp (measurable_rhoV a J))
    rw [← lintegral_add_left hm1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    have hEJ : |(J : ℝ)| < E := hE
    have hV_nn : 0 ≤ rhoV a E J := (rhoV_pos ha2 hEJ).le
    have hB_nn : 0 ≤ ρB E J := hρB_nn E J
    have hbd := norm_rhoTot_le_L11 ha hN hN1 hM j hb hEJ hd
    have hnorm : ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoTot a N M j b E J‖ₑ =
        ENNReal.ofReal (|spinEvalT Φ (sliceMap J E)| * ‖rhoTot a N M j b E J‖) := by
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    dsimp only [f]
    rw [← mul_add, ← ENNReal.ofReal_add hV_nn hB_nn,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hK0]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |spinEvalT Φ (sliceMap J E)| * ‖rhoTot a N M j b E J‖
        ≤ |spinEvalT Φ (sliceMap J E)| * (K * (rhoV a E J + ρB E J)) :=
          mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      _ = K * (|spinEvalT Φ (sliceMap J E)| * (rhoV a E J + ρB E J)) := by ring
  have htot_enn :
      (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoTot a N M j b E J‖ₑ) ≤
      ENNReal.ofReal (2 * K * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
    have h1 : (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|,
          ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoTot a N M j b E J‖ₑ) ≤
        ENNReal.ofReal K *
          ((∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (rhoV a E J)) +
           (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J))) := by
      rw [← tsum_add, ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum hrow_enn
    have hnu : (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (rhoV a E J)) =
        ∫⁻ p, f p ∂(nuV a) := (lintegral_nuV a hf_meas).symm
    have hB := tsum_lintegral_rhoB_le ha0 hρB_meas hρB_le hf_meas
    have hmu_eq : ∫⁻ p, f p ∂(muPlus a) =
        ENNReal.ofReal (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
      (ofReal_integral_eq_lintegral_ofReal hmu_abs_int
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)).symm
    have h2 : (∫⁻ p, f p ∂(nuV a)) + 2 * (∫⁻ p, f p ∂(narainBeff a)) ≤
        2 * ∫⁻ p, f p ∂(muPlus a) := by
      unfold muPlus
      rw [lintegral_add_measure, mul_add]
      have hle : ∫⁻ p, f p ∂(nuV a) ≤ 2 * ∫⁻ p, f p ∂(nuV a) := by
        calc ∫⁻ p, f p ∂(nuV a) = 1 * ∫⁻ p, f p ∂(nuV a) := (one_mul _).symm
          _ ≤ 2 * ∫⁻ p, f p ∂(nuV a) := by gcongr; norm_num
      exact add_le_add hle le_rfl
    calc (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|,
            ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoTot a N M j b E J‖ₑ)
        ≤ ENNReal.ofReal K * ((∫⁻ p, f p ∂(nuV a)) + 2 * (∫⁻ p, f p ∂(narainBeff a))) := by
          rw [← hnu]
          refine h1.trans ?_
          gcongr
      _ ≤ ENNReal.ofReal K * (2 * ∫⁻ p, f p ∂(muPlus a)) := by gcongr
      _ = ENNReal.ofReal (2 * K * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
          rw [hmu_eq, show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
            ← mul_assoc, ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have htot_lt_top :
      (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoTot a N M j b E J‖ₑ) < ⊤ :=
    htot_enn.trans_lt ENNReal.ofReal_lt_top
  -- Row integrability
  have hint : ∀ J : ℤ, IntegrableOn
      (fun E : ℝ =>
        ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J)
      (Ioi |(J : ℝ)|) := by
    intro J
    have hmeas : AEStronglyMeasurable
        (fun E : ℝ => ((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoTot a N M j b E J)
        (volume.restrict (Ioi |(J : ℝ)|)) :=
      ((Complex.continuous_ofReal.comp (hEval_cont.comp (by unfold sliceMap; fun_prop))).aestronglyMeasurable).mul
        (aestronglyMeasurable_rhoTot a N M j b J)
    have hfin : HasFiniteIntegral
        (fun E : ℝ => ((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoTot a N M j b E J)
        (volume.restrict (Ioi |(J : ℝ)|)) :=
      (le_tsum (fun J : ℤ => ∫⁻ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoTot a N M j b E J‖ₑ) J).trans_lt htot_lt_top
    exact ⟨hmeas, hfin⟩
  -- Convert `ENNReal` bound to `ℝ` summability and sum bound
  have hrow_eq : ∀ J : ℤ,
      ENNReal.ofReal (∫ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J‖) =
      ∫⁻ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoTot a N M j b E J‖ₑ := by
    intro J
    rw [ofReal_integral_eq_lintegral_ofReal (hint J).norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
    unfold sliceMap
    exact ofReal_norm _
  have hsumm : Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J‖ := by
    refine ENNReal.summable_toReal (ne_of_lt htot_lt_top) |>.congr fun J => ?_
    rw [← hrow_eq J, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _)]
  have hsum_le : (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J‖) ≤
      2 * K * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
    have hnn_rhs : 0 ≤ 2 * K * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
    rw [← ENNReal.ofReal_le_ofReal_iff hnn_rhs,
      ENNReal.ofReal_tsum_of_nonneg
        (fun J => setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _) hsumm]
    have hcongr : (∑' J : ℤ, ENNReal.ofReal (∫ E in Ioi |(J : ℝ)|,
          ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j b E J‖)) =
        ∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|,
          ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoTot a N M j b E J‖ₑ :=
      tsum_congr hrow_eq
    rw [hcongr]
    exact htot_enn
  have hspec_le : ‖h8Spec a Φ N M j b‖ ≤ 2 * K * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
    unfold h8Spec
    rw [norm_neg]
    have hsn : Summable fun J : ℤ =>
        ‖∫ E in Ioi |(J : ℝ)|,
          ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j b E J‖ :=
      hsumm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _)
    calc ‖∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
            ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoTot a N M j b E J‖
        ≤ ∑' J : ℤ, ‖∫ E in Ioi |(J : ℝ)|,
            ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoTot a N M j b E J‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
            ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoTot a N M j b E J‖ :=
          hsn.tsum_le_tsum (fun _ => norm_integral_le_integral_norm _) hsumm
      _ ≤ 2 * K * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := hsum_le
  exact ⟨hint, hsumm, hsum_le, hspec_le⟩

/-! ## Section 3: Full-class `eq:L3` on `SpinTestClass a` across `|Im b| ≤ 1/2` (`spinnotes:L0b`(3)) -/

/-- **Headline (P6b milestone 3, `spinnotes:L0b`(3) first bullet, `isl:F1`(3) / `eq:L3`):**
for `a ≥ 100`, `6 ∣ N`, `1 ≤ N`, `1 ≤ M`, `j : ℕ`, `|Im b| ≤ 1/2`, and every `Φ ∈ SpinTestClass a`:
1. Every spin row `E ↦ spinEvalT Φ ((E+J)/2, (E-J)/2) · rhoTot a N M j b E J` is integrable on `Ioi |J|`;
2. The row `L¹` norms are summable over `J ∈ ℤ`;
3. The eight-term Poincare pairing identity `eq:L3` holds:
   `h8F a Φ N M j b = -∑_{J ∈ ℤ} ∫_{|J|}^∞ spinEvalT Φ ((E+J)/2, (E-J)/2) · rhoTot a N M j b E J dE`. -/
theorem spinZ_eqL3_strip {a : ℝ} (ha : 100 ≤ a) {N : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    {M : ℕ} (hM : 1 ≤ M) (j : ℕ) {b : ℂ} (hb : |b.im| ≤ 1 / 2)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    (∀ J : ℤ, IntegrableOn
      (fun E : ℝ =>
        ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J)
      (Ioi |(J : ℝ)|)) ∧
    (Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J‖) ∧
    h8F a Φ N M j b = h8Spec a Φ N M j b := by
  have ha2 : 2 ≤ a := by linarith
  obtain ⟨hΦ_int, hΦ_sum, _, _⟩ := h8Spec_bound_muPlus ha hN hN1 hM j hb hΦ
  refine ⟨hΦ_int, hΦ_sum, ?_⟩
  obtain ⟨C_tr, hC_tr_pos, htr⟩ := spinZ_L0b_part1 ha2
  set C_H : ℝ := 2 * ((4 * a + 8 * π ^ 2) * (N : ℝ)) ^ 2
  set C_S : ℝ := 2 * spinL11Const a N M * C_tr
  set C_tot : ℝ := C_H + C_S
  have hC_H_pos : 0 < C_H := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    dsimp only [C_H]; positivity
  have hC_S_nn : 0 ≤ C_S := mul_nonneg (mul_nonneg (by norm_num) (spinL11Const_nonneg (by linarith) N M)) hC_tr_pos.le
  have hC_tot_pos : 0 < C_tot := by linarith
  -- Show `‖h8F - h8Spec‖ < ε` for every `ε > 0`
  have hnorm_zero : ‖h8F a Φ N M j b - h8Spec a Φ N M j b‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨Ψ, hΨ_span, hM2_lt⟩ := spinZ_L0a_dense ha2 hΦ (div_pos hε hC_tot_pos)
    have hΨ_TC : SpinTestClass a Ψ := spinOddLagSpan_subset_SpinTestClass ha2 hΨ_span
    have hdiff_TC : SpinTestClass a (Φ - Ψ) := spinTestClass_sub ha2 hΦ hΨ_TC
    obtain ⟨hΨ_int, hΨ_sum, hΨ_eq⟩ := spinZ_eqL3_oddLagSpan_strip ha2 hN1 M j hΨ_span hb
    obtain ⟨_, _, _, hdiff_spec_le⟩ := h8Spec_bound_muPlus ha hN hN1 hM j hb hdiff_TC
    obtain ⟨_, _, hdiff_mu_le⟩ := htr hdiff_TC
    have hdiff_H_le : ‖h8F a (Φ - Ψ) N M j b‖ ≤ C_H * spinM2 a (Φ - Ψ) :=
      (spinZ_L0b_part2 ha2 hdiff_TC hN1 M j).2.2.1 b hb
    have hdiff_S_le : ‖h8Spec a (Φ - Ψ) N M j b‖ ≤ C_S * spinM2 a (Φ - Ψ) := by
      calc ‖h8Spec a (Φ - Ψ) N M j b‖
          ≤ 2 * spinL11Const a N M * ∫ p : ℝ × ℝ, |spinEvalT (Φ - Ψ) p| ∂(muPlus a) := hdiff_spec_le
        _ ≤ 2 * spinL11Const a N M * (C_tr * spinM2 a (Φ - Ψ)) :=
            mul_le_mul_of_nonneg_left hdiff_mu_le
              (mul_nonneg (by norm_num) (spinL11Const_nonneg (by linarith) N M))
        _ = C_S * spinM2 a (Φ - Ψ) := by dsimp only [C_S]; ring
    -- Linearity of `h8F` and `h8Spec` on `Φ - Ψ`
    have hF_sub : h8F a (Φ - Ψ) N M j b = h8F a Φ N M j b - h8F a Ψ N M j b := by
      unfold h8F
      have h1 := integrable_h8Integrand_strip ha2 hΦ hN1 M j hb
      have h2 := integrable_h8Integrand_strip ha2 hΨ_TC hN1 M j hb
      have hpt : h8Integrand a (Φ - Ψ) N M j b =
          fun p => h8Integrand a Φ N M j b p - h8Integrand a Ψ N M j b p := by
        ext p; unfold h8Integrand; simp only [Pi.sub_apply]; push_cast; ring
      rw [hpt, integral_sub h1 h2]; ring
    have hSpec_sub : h8Spec a (Φ - Ψ) N M j b = h8Spec a Φ N M j b - h8Spec a Ψ N M j b := by
      have hΦs : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
          ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J :=
        Summable.of_norm (hΦ_sum.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun _ => norm_integral_le_integral_norm _))
      have hΨs : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
          ((spinEvalT Ψ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J :=
        Summable.of_norm (hΨ_sum.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun _ => norm_integral_le_integral_norm _))
      unfold h8Spec
      have hneg :
          -(∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
              ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J) -
            -(∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
              ((spinEvalT Ψ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J) =
          -((∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
              ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J) -
            (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
              ((spinEvalT Ψ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) * rhoTot a N M j b E J)) := by ring
      rw [hneg, ← hΦs.tsum_sub hΨs]
      congr 1
      refine tsum_congr fun J => ?_
      rw [← integral_sub (hΦ_int J) (hΨ_int J)]
      refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
      unfold spinEvalT; simp only [Pi.sub_apply]; push_cast; ring
    have hEq : h8F a Φ N M j b - h8Spec a Φ N M j b =
        h8F a (Φ - Ψ) N M j b - h8Spec a (Φ - Ψ) N M j b := by
      rw [hF_sub, hSpec_sub, hΨ_eq]; ring
    rw [hEq]
    calc ‖h8F a (Φ - Ψ) N M j b - h8Spec a (Φ - Ψ) N M j b‖
        ≤ ‖h8F a (Φ - Ψ) N M j b‖ + ‖h8Spec a (Φ - Ψ) N M j b‖ := norm_sub_le _ _
      _ ≤ C_H * spinM2 a (Φ - Ψ) + C_S * spinM2 a (Φ - Ψ) := add_le_add hdiff_H_le hdiff_S_le
      _ = C_tot * spinM2 a (Φ - Ψ) := by ring
      _ ≤ C_tot * (ε / C_tot) := mul_le_mul_of_nonneg_left hM2_lt.le hC_tot_pos.le
      _ = ε := mul_div_cancel₀ ε hC_tot_pos.ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-- **Corollary (`spinnotes:L2`(2), `M[Φ]` strip bound on `H^{(8,N,M)}_{Φ,j}`):**
for `a ≥ 100`, `6 ∣ N`, `1 ≤ N`, `1 ≤ M`, `j : ℕ`, `|Im b| ≤ 1/2`, and `Φ ∈ SpinTestClass a`,
`‖h8F a Φ N M j b‖ ≤ 204800 * π² * N² * M * a² * ∫ p, |spinEvalT Φ p| ∂(muPlus a)`. -/
theorem norm_h8F_le_muPlus {a : ℝ} (ha : 100 ≤ a) {N : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    {M : ℕ} (hM : 1 ≤ M) (j : ℕ) {b : ℂ} (hb : |b.im| ≤ 1 / 2)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    ‖h8F a Φ N M j b‖ ≤
      204800 * π ^ 2 * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  rw [(spinZ_eqL3_strip ha hN hN1 hM j hb hΦ).2.2]
  refine (h8Spec_bound_muPlus ha hN hN1 hM j hb hΦ).2.2.2.trans ?_
  have hmu_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ hmu_nn
  have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have ha1' : (1 : ℝ) ≤ a := by linarith
  have hexp : Real.exp (-(gammaK * a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := gammaK_pos; nlinarith)
  have h1 : (N : ℝ) ^ 2 * a ≤ (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 := by
    calc (N : ℝ) ^ 2 * a = (N : ℝ) ^ 2 * 1 * (a * 1) := by ring
      _ ≤ (N : ℝ) ^ 2 * (M : ℝ) * (a * a) := by gcongr
      _ = (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 := by ring
  have h2 : ((N : ℝ) ^ 2 + (M : ℝ)) * a ^ 2 * Real.exp (-(gammaK * a)) ≤
      2 * ((N : ℝ) ^ 2 * (M : ℝ) * a ^ 2) := by
    have hNM : (N : ℝ) ^ 2 + (M : ℝ) ≤ 2 * ((N : ℝ) ^ 2 * (M : ℝ)) := by
      have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc ((N : ℝ) ^ 2 + (M : ℝ)) * a ^ 2 * Real.exp (-(gammaK * a))
        ≤ ((N : ℝ) ^ 2 + (M : ℝ)) * a ^ 2 * 1 := by gcongr
      _ = ((N : ℝ) ^ 2 + (M : ℝ)) * a ^ 2 := mul_one _
      _ ≤ (2 * ((N : ℝ) ^ 2 * (M : ℝ))) * a ^ 2 := by gcongr
      _ = 2 * ((N : ℝ) ^ 2 * (M : ℝ) * a ^ 2) := by ring
  unfold spinL11Const
  have hsum : (N : ℝ) ^ 2 * a + ((N : ℝ) ^ 2 + (M : ℝ)) * a ^ 2 * Real.exp (-(gammaK * a)) ≤
      3 * ((N : ℝ) ^ 2 * (M : ℝ) * a ^ 2) := by linarith
  calc 2 * (102400 * π ^ 2 / 3 *
        ((N : ℝ) ^ 2 * a + ((N : ℝ) ^ 2 + (M : ℝ)) * a ^ 2 * Real.exp (-(gammaK * a))))
      ≤ 2 * (102400 * π ^ 2 / 3 * (3 * ((N : ℝ) ^ 2 * (M : ℝ) * a ^ 2))) := by gcongr
    _ = 204800 * π ^ 2 * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 := by ring

/-! ## Dependency checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoTot_differentiable_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoTot_differentiable_b

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.differentiableOn_h8Spec_oddLagBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.differentiableOn_h8Spec_oddLagBasis

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL3_oddLagBasis_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL3_oddLagBasis_strip

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL3_oddLagSpan_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL3_oddLagSpan_strip

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tsum_lintegral_rhoB_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.tsum_lintegral_rhoB_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.h8Spec_bound_muPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.h8Spec_bound_muPlus

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL3_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL3_strip

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_h8F_le_muPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_h8F_le_muPlus

end FormalResearch.ModularBootstrap.Spin.SpinZ
