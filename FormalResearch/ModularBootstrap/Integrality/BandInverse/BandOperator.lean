module

public import FormalResearch.ModularBootstrap.Integrality.BandInverse.BandMeasure
public import FormalResearch.ModularBootstrap.Integrality.BandRepair.Buffer
public import FormalResearch.ModularBootstrap.Integrality.BandRepair.Neumann
public import FormalResearch.ModularBootstrap.Integrality.Kernel.BasicBound
public import FormalResearch.ModularBootstrap.Integrality.Kernel.MomentBound
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Band operator `T h = (B / E) K R_B(h λ_B)` and Neumann inversion (`int:lat-repair`)

Formalisation of the density-only band operator and Neumann series from Lemma INT-5C
(`int:lat-repair`) in `CFT/modular_bootstrap/paper/integrality_lattice.tex` (lines 156–170) and
`CFT/modular_bootstrap/notes/INT6_LEAN_PATH.md` ("Smaller Lean target: bounded densities on a
finite band measure").

For `B ≥ 2`, we set the paper's exact parameters:
- `bandK0 = 2 π e³ √2 + 2`,
- `bandM B = ⌈bandK0 * B⌉`,
- `bandQ B = 8 exp(4 π e³ √2 B - 2 m)`.

For any bounded measurable density `h : ℤ × ℝ → ℝ` on the band space `(ℤ × ℝ, bandMeasure B)`:
1. On each active source row `J' ∈ bandRows B` (`|J'| < B`), we lift `h` to `E`-coordinates via
   `rowDensityE h J' E' = h (J', √(E'² - J'²))` against `λ_{B,J'} = bandRowMeasureE B J'` and
   construct its averaged Lagrange buffer `rowBuffer B m h J'` on `[B, 2 B)` using
   `BandRepair.bufferDensityOfFunc`.
2. We define `poincBuffered B m h E J = ∑_{|J'| < B} (K R_B(h_{J'} λ_{B,J'}))(E, J)` using
   `Kernel.poincOpAddFunc` on the two-piece measure `h_{J'} λ_{B,J'} + rowBuffer · volume|_{[B,2B)}`.
   Applying `int:K-bound2` (`abs_poincOpAddFunc_le_moment`) with source upper energy `2 B`,
   target upper energy `U = B`, and `r = e³` (where `r^{-2m} = e^{-6m}` beats the buffer TV
   growth `2 e^{4m}`) yields
   `|poincBuffered B m h E J| ≤ bandQ B * (E / B)^m * ∫ |h| ∂λ_B` on `|J| ≤ E ≤ B`,
   while `int:K-bound` (`abs_poincOpAddFunc_le`) gives the global cone bound
   `|poincBuffered B m h E J| ≤ 64 π √(B E) e^{4m} ∫ |h| ∂λ_B`.
3. Restricting to the band and multiplying by `B / E` defines `bandOp B h`. Since `m ≥ 1` and
   `0 < E ≤ B`, `(B / E) * (E / B)^m = (E / B)^{m-1} ≤ 1`, giving the `L¹ → L∞` bound
   `|bandOp B h x| ≤ bandQ B * ∫ |h| ∂λ_B`, together with `bandQ B * (2 B + 1) ≤ 1 / 2` for
   `B ≥ 2`.
4. Invoking `BoundedContraction.neumann_ofL1ToLinf` constructs `g = bandNeumann B f` solving
   `g + bandOp B g = f` pointwise with `sup |g| ≤ 2 sup |f|` and
   `∫ |g| ∂λ_B ≤ 2 ∫ |f| ∂λ_B`.
-/

@[expose] public section

open Real MeasureTheory Set Finset Filter Polynomial
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality.BandInverse

open FormalResearch.ModularBootstrap.Integrality.BandRepair
open FormalResearch.ModularBootstrap.Integrality.Kernel

/-! ## Section 1: Paper constants `K₀`, `m`, `q_B`, and contraction bound `q_B (2B + 1) ≤ 1/2` -/

/-- The absolute constant `K₀ = 2 π e³ √2 + 2` in Lemma INT-5C (`int:lat-repair`, line 156). -/
noncomputable def bandK0 : ℝ :=
  2 * π * Real.exp 3 * Real.sqrt 2 + 2

/-- The moment-cancellation degree `m = ⌈K₀ B⌉` in Lemma INT-5C (`int:lat-repair`, line 156). -/
noncomputable def bandM (B : ℝ) : ℕ :=
  Nat.ceil (bandK0 * B)

/-- The contraction factor `q_B = 8 exp(4 π e³ √2 B - 2 m)` in Lemma INT-5C
(`int:lat-repair`, line 168). -/
noncomputable def bandQ (B : ℝ) : ℝ :=
  8 * Real.exp (4 * π * Real.exp 3 * Real.sqrt 2 * B - 2 * (bandM B : ℝ))

lemma bandK0_gt_128 : 128 < bandK0 := by
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he3 : (2.7 : ℝ) ^ 3 < Real.exp 3 := by
    have hpow : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
  have hsqrt2 : (1.4 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hprod : 2 * (3 : ℝ) * (2.7 : ℝ) ^ 3 * (1.4 : ℝ) < 2 * π * Real.exp 3 * Real.sqrt 2 := by
    have h1 : 2 * (3 : ℝ) < 2 * π := by linarith
    have h2 : 2 * (3 : ℝ) * (2.7 : ℝ) ^ 3 < 2 * π * Real.exp 3 :=
      mul_lt_mul'' h1 he3 (by positivity) (by positivity)
    exact mul_lt_mul'' h2 hsqrt2 (by positivity) (by positivity)
  unfold bandK0
  linarith [show (2 : ℝ) * 3 * (2.7 : ℝ) ^ 3 * 1.4 = 165.3372 by norm_num]

lemma bandK0_pos : 0 < bandK0 := by linarith [bandK0_gt_128]

lemma one_le_bandM {B : ℝ} (hB : 0 < B) : 1 ≤ bandM B := by
  unfold bandM
  exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos bandK0_pos hB))

lemma three_le_bandM {B : ℝ} (hB : 2 ≤ B) : 3 ≤ bandM B := by
  have hle : (256 : ℝ) ≤ (bandM B : ℝ) := by
    have h1 : (256 : ℝ) < bandK0 * B := by nlinarith [bandK0_gt_128]
    exact h1.le.trans (Nat.le_ceil _)
  have hnat : 256 ≤ bandM B := by exact_mod_cast hle
  omega

lemma bandM_ge (B : ℝ) : bandK0 * B ≤ (bandM B : ℝ) :=
  Nat.le_ceil _

lemma bandM_lt_add_one {B : ℝ} (hB : 0 ≤ B) : (bandM B : ℝ) < bandK0 * B + 1 :=
  Nat.ceil_lt_add_one (mul_nonneg bandK0_pos.le hB)

lemma bandQ_nonneg (B : ℝ) : 0 ≤ bandQ B := by
  unfold bandQ; positivity

/-- Exponent trade in Lemma INT-5C (`int:lat-repair`, line 168):
`4 π e³ √2 B - 2 m ≤ -4 B`, hence `q_B ≤ 8 exp(-4 B)`. -/
theorem bandQ_le_eight_exp (B : ℝ) : bandQ B ≤ 8 * Real.exp (-4 * B) := by
  unfold bandQ
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hm := bandM_ge B
  unfold bandK0 at hm
  linarith

/-- Elementary cubic exponential lower bound: `16 (2 B + 1) ≤ exp(4 B)` for all `B ≥ 2`
(Lemma INT-5C, `int:lat-repair`, line 168: `4 B ≥ log(16 (2 B + 1))`). -/
lemma sixteen_mul_le_exp_four_mul {B : ℝ} (hB : 2 ≤ B) :
    16 * (2 * B + 1) ≤ Real.exp (4 * B) := by
  have h4B : 0 ≤ 4 * B := by linarith
  have hsum := Real.sum_le_exp_of_nonneg h4B 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one] at hsum
  have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac3] at hsum
  have hpoly : 16 * (2 * B + 1) ≤ 1 + 4 * B + (4 * B) ^ 2 / 2 + (4 * B) ^ 3 / 6 := by
    nlinarith [sq_nonneg (B - 2), mul_nonneg (by linarith : 0 ≤ B - 2) (sq_nonneg B)]
  linarith

/-- **Paper contraction inequality** (Lemma INT-5C, `int:lat-repair`, line 168):
for `B ≥ 2`, `q_B * (2 B + 1) ≤ 1 / 2`. -/
theorem bandQ_mul_le_half {B : ℝ} (hB : 2 ≤ B) :
    bandQ B * (2 * B + 1) ≤ 1 / 2 := by
  have h2B1 : 0 ≤ 2 * B + 1 := by linarith
  have hexp_pos : 0 < Real.exp (4 * B) := Real.exp_pos _
  have h16 := sixteen_mul_le_exp_four_mul hB
  calc bandQ B * (2 * B + 1)
      ≤ 8 * Real.exp (-4 * B) * (2 * B + 1) :=
        mul_le_mul_of_nonneg_right (bandQ_le_eight_exp B) h2B1
    _ = (16 * (2 * B + 1)) / Real.exp (4 * B) * (1 / 2) := by
        rw [show (-4 : ℝ) * B = -(4 * B) by ring, Real.exp_neg]; field_simp [hexp_pos.ne']; ring
    _ ≤ 1 * (1 / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
        exact (div_le_one hexp_pos).mpr h16
    _ = 1 / 2 := one_mul _

/-- Contraction bound against the actual band measure mass: for `B ≥ 2`,
`q_B * λ_B(univ) ≤ 1 / 2`. -/
theorem bandQ_mul_bandMeasure_le_half {B : ℝ} (hB : 2 ≤ B) :
    bandQ B * (bandMeasure B).real Set.univ ≤ 1 / 2 := by
  calc bandQ B * (bandMeasure B).real Set.univ
      ≤ bandQ B * (2 * B + 1) :=
        mul_le_mul_of_nonneg_left (bandMeasure_real_univ_le (by linarith)) (bandQ_nonneg B)
    _ ≤ 1 / 2 := bandQ_mul_le_half hB

/-! ## Section 2: Row densities, Lagrange buffers, and the buffered Poincaré operator -/

/-- The `E`-coordinate density on spin row `J'` associated to a band function `h : ℤ × ℝ → ℝ`:
`E' ↦ h (J', √(E'² - J'²))`. -/
noncomputable def rowDensityE (h : ℤ × ℝ → ℝ) (J' : ℤ) (E' : ℝ) : ℝ :=
  h (J', tOfEnergy J' E')

/-- The averaged Lagrange buffer Lebesgue density `H_B(h_{J'} λ_{B,J'})` on `[B, 2 B)` for row `J'`
(Lemma INT-5C, `int:lat-repair`, lines 147–155). -/
noncomputable def rowBuffer (B : ℝ) (m : ℕ) (h : ℤ × ℝ → ℝ) (J' : ℤ) (s : ℝ) : ℝ :=
  bufferDensityOfFunc B m (bandRowMeasureE B J') (rowDensityE h J') s

lemma rowDensityE_measurable {h : ℤ × ℝ → ℝ} (hh : Measurable h) (J' : ℤ) :
    Measurable (rowDensityE h J') :=
  (measurable_prod_int_iff.mp hh J').comp (measurable_tOfEnergy J')

lemma rowDensityE_integrable {B : ℝ} {h : ℤ × ℝ → ℝ} (hh : IsBoundedMeasurable h) (J' : ℤ) :
    Integrable (rowDensityE h J') (bandRowMeasureE B J') := by
  obtain ⟨M, _, hM⟩ := hh.exists_nonneg_bound
  exact (integrable_const M).mono' (rowDensityE_measurable hh.1 J').aestronglyMeasurable
    (Eventually.of_forall fun E' => by simpa [Real.norm_eq_abs, rowDensityE] using hM (J', tOfEnergy J' E'))

lemma rowBuffer_integrableOn {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {h : ℤ × ℝ → ℝ} (hh : IsBoundedMeasurable h) {J' : ℤ} (hJ' : |(J' : ℝ)| < B) :
    Integrable (rowBuffer B m h J') (volume.restrict (Ico B (2 * B))) :=
  (bufferDensityOfFunc_integrable hB hm (rowDensityE_integrable hh J')
    (ae_bandRowMeasureE_scaled hJ')).integrableOn

lemma ae_restrict_Ico_buffer_support {B : ℝ} {J' : ℤ} (hJ' : |(J' : ℝ)| < B) :
    ∀ᵐ s ∂(volume.restrict (Ico B (2 * B))), |(J' : ℝ)| ≤ s ∧ s ≤ 2 * B := by
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  exact ⟨hJ'.le.trans hs.1, hs.2.le⟩

lemma rowBuffer_moment_pow {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {h : ℤ × ℝ → ℝ} (hh : IsBoundedMeasurable h) {J' : ℤ} (hJ' : |(J' : ℝ)| < B)
    {j : ℕ} (hj : j < m) :
    (∫ E', E' ^ j * rowDensityE h J' E' ∂(bandRowMeasureE B J')) +
      (∫ s in Ico B (2 * B), s ^ j * rowBuffer B m h J' s) = 0 := by
  have hdeg : ((Polynomial.X : ℝ[X]) ^ j).degree < m := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast hj
  have hmom := bufferDensityOfFunc_moment hB hm (rowDensityE_integrable hh J')
    (ae_bandRowMeasureE_scaled hJ') ((Polynomial.X : ℝ[X]) ^ j) hdeg
  simpa [rowBuffer, Polynomial.eval_pow, Polynomial.eval_X] using hmom

lemma rowBuffer_zero_mass {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {h : ℤ × ℝ → ℝ} (hh : IsBoundedMeasurable h) {J' : ℤ} (hJ' : |(J' : ℝ)| < B) :
    (∫ E', rowDensityE h J' E' ∂(bandRowMeasureE B J')) +
      (∫ s in Ico B (2 * B), rowBuffer B m h J' s) = 0 := by
  simpa using rowBuffer_moment_pow hB hm hh hJ' (show 0 < m by omega)

lemma rowBuffer_total_tv_le {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {h : ℤ × ℝ → ℝ} (hh : IsBoundedMeasurable h) {J' : ℤ} (hJ' : |(J' : ℝ)| < B) :
    (∫ E', |rowDensityE h J' E'| ∂(bandRowMeasureE B J')) +
      (∫ s in Ico B (2 * B), |rowBuffer B m h J' s|) ≤
      2 * Real.exp (4 * (m : ℝ)) * ∫ E', |rowDensityE h J' E'| ∂(bandRowMeasureE B J') :=
  bufferDensityOfFunc_total_tv_le hB hm (rowDensityE_integrable hh J')
    (ae_bandRowMeasureE_scaled hJ')

lemma integral_bandMeasure_abs_eq_sum_rowDensityE {B : ℝ} {h : ℤ × ℝ → ℝ}
    (hh : IsBoundedMeasurable h) :
    ∫ x, |h x| ∂(bandMeasure B) =
      ∑ J' ∈ bandRows B, ∫ E', |rowDensityE h J' E'| ∂(bandRowMeasureE B J') := by
  exact integral_bandMeasure_eq_sum_E (continuous_abs.measurable.comp hh.1) hh.integrable.abs

/-- Single source-row contribution `(K R_B(h_{J'} λ_{B,J'}))(E, J)` using `Kernel.poincOpAddFunc`
on the two-piece buffered measure `h_{J'} λ_{B,J'} + rowBuffer · volume|_{[B, 2B)}`. -/
noncomputable def poincBufferedRow (B : ℝ) (m : ℕ) (h : ℤ × ℝ → ℝ) (J' : ℤ)
    (E : ℝ) (J : ℤ) : ℝ :=
  poincOpAddFunc J' (bandRowMeasureE B J') (rowDensityE h J')
    (volume.restrict (Ico B (2 * B))) (rowBuffer B m h J') E J

/-- Sum over all active source rows `|J'| < B`:
`(K R_B(h λ_B))(E, J) = ∑_{|J'| < B} (K R_B(h_{J'} λ_{B,J'}))(E, J)` (Lemma INT-5C,
`int:lat-repair`, lines 156–161). -/
noncomputable def poincBuffered (B : ℝ) (m : ℕ) (h : ℤ × ℝ → ℝ) (E : ℝ) (J : ℤ) : ℝ :=
  ∑ J' ∈ bandRows B, poincBufferedRow B m h J' E J

/-- **Single-row moment-decay bound on the band** (`int:K-bound2` at source upper energy `2 B`,
target `U = B`, `r = e³`; Lemma INT-5C, `int:lat-repair`, lines 156–160). -/
theorem abs_poincBufferedRow_le_band {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {h : ℤ × ℝ → ℝ} (hh : IsBoundedMeasurable h) {J' : ℤ} (hJ' : |(J' : ℝ)| < B)
    {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) (hEB : E ≤ B) :
    |poincBufferedRow B m h J' E J| ≤
      8 * Real.exp (4 * π * Real.exp 3 * Real.sqrt 2 * B - 2 * (m : ℝ)) * (E / B) ^ m *
        ∫ E', |rowDensityE h J' E'| ∂(bandRowMeasureE B J') := by
  have hr : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
  have hmom := abs_poincOpAddFunc_le_moment J' (rowDensityE_integrable hh J')
    (rowBuffer_integrableOn hB hm hh hJ') (by linarith : 0 ≤ 2 * B)
    (ae_bandRowMeasureE_le_two_mul hJ') (ae_restrict_Ico_buffer_support hJ')
    hm (fun j hj => rowBuffer_moment_pow hB hm hh hJ' hj) hB hr hEJ hEB
  have htv := rowBuffer_total_tv_le hB hm hh hJ'
  have hsqrt : Real.sqrt (2 * B * B) = Real.sqrt 2 * B := by
    rw [show 2 * B * B = 2 * B ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq hB.le]
  have hE_nn : 0 ≤ E := (abs_nonneg _).trans hEJ
  have hfac_nn : 0 ≤ 4 * Real.exp (4 * π * Real.exp 3 * Real.sqrt (2 * B * B)) *
      ((Real.exp 3) ^ (2 * m))⁻¹ * (E / B) ^ m := by
    have : 0 ≤ E / B := div_nonneg hE_nn hB.le
    positivity
  have htrade :
      4 * Real.exp (4 * π * Real.exp 3 * Real.sqrt (2 * B * B)) * ((Real.exp 3) ^ (2 * m))⁻¹ *
        (E / B) ^ m * (2 * Real.exp (4 * (m : ℝ))) =
      8 * Real.exp (4 * π * Real.exp 3 * Real.sqrt 2 * B - 2 * (m : ℝ)) * (E / B) ^ m := by
    rw [hsqrt, ← Real.exp_nat_mul, ← Real.exp_neg]
    have hexp_mul :
        Real.exp (4 * π * Real.exp 3 * (Real.sqrt 2 * B)) * Real.exp (-(((2 * m : ℕ) : ℝ) * 3)) *
          Real.exp (4 * (m : ℝ)) =
        Real.exp (4 * π * Real.exp 3 * Real.sqrt 2 * B - 2 * (m : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    calc 4 * Real.exp (4 * π * Real.exp 3 * (Real.sqrt 2 * B)) *
            Real.exp (-(((2 * m : ℕ) : ℝ) * 3)) * (E / B) ^ m * (2 * Real.exp (4 * (m : ℝ)))
        = 8 * (Real.exp (4 * π * Real.exp 3 * (Real.sqrt 2 * B)) *
            Real.exp (-(((2 * m : ℕ) : ℝ) * 3)) * Real.exp (4 * (m : ℝ))) * (E / B) ^ m := by ring
      _ = 8 * Real.exp (4 * π * Real.exp 3 * Real.sqrt 2 * B - 2 * (m : ℝ)) * (E / B) ^ m := by
          rw [hexp_mul]
  calc |poincBufferedRow B m h J' E J|
      ≤ 4 * Real.exp (4 * π * Real.exp 3 * Real.sqrt (2 * B * B)) * ((Real.exp 3) ^ (2 * m))⁻¹ *
          (E / B) ^ m * ((∫ E', |rowDensityE h J' E'| ∂(bandRowMeasureE B J')) +
            (∫ s in Ico B (2 * B), |rowBuffer B m h J' s|)) := hmom
    _ ≤ 4 * Real.exp (4 * π * Real.exp 3 * Real.sqrt (2 * B * B)) * ((Real.exp 3) ^ (2 * m))⁻¹ *
          (E / B) ^ m * (2 * Real.exp (4 * (m : ℝ)) *
            ∫ E', |rowDensityE h J' E'| ∂(bandRowMeasureE B J')) :=
        mul_le_mul_of_nonneg_left htv hfac_nn
    _ = (4 * Real.exp (4 * π * Real.exp 3 * Real.sqrt (2 * B * B)) * ((Real.exp 3) ^ (2 * m))⁻¹ *
          (E / B) ^ m * (2 * Real.exp (4 * (m : ℝ)))) *
          ∫ E', |rowDensityE h J' E'| ∂(bandRowMeasureE B J') := by ring
    _ = 8 * Real.exp (4 * π * Real.exp 3 * Real.sqrt 2 * B - 2 * (m : ℝ)) * (E / B) ^ m *
          ∫ E', |rowDensityE h J' E'| ∂(bandRowMeasureE B J') := by rw [htrade]

/-- **Band moment-decay bound for `(K R_B(h λ_B))(E, J)`** (Lemma INT-5C, `int:lat-repair`,
lines 158–160): for `B > 0`, `m = bandM B`, `|J| ≤ E ≤ B`,
`|(K R_B(h λ_B))(E, J)| ≤ q_B (E / B)^m ∫ |h| ∂λ_B`. -/
theorem abs_poincBuffered_le_band {B : ℝ} (hB : 0 < B)
    {h : ℤ × ℝ → ℝ} (hh : IsBoundedMeasurable h)
    {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) (hEB : E ≤ B) :
    |poincBuffered B (bandM B) h E J| ≤
      bandQ B * (E / B) ^ (bandM B) * ∫ x, |h x| ∂(bandMeasure B) := by
  have hm : 1 ≤ bandM B := one_le_bandM hB
  unfold poincBuffered
  calc |∑ J' ∈ bandRows B, poincBufferedRow B (bandM B) h J' E J|
      ≤ ∑ J' ∈ bandRows B, |poincBufferedRow B (bandM B) h J' E J| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ J' ∈ bandRows B,
          (bandQ B * (E / B) ^ (bandM B) *
            ∫ E', |rowDensityE h J' E'| ∂(bandRowMeasureE B J')) := by
        refine Finset.sum_le_sum fun J' hJ' => ?_
        exact abs_poincBufferedRow_le_band hB hm hh (mem_bandRows_iff.mp hJ') hEJ hEB
    _ = bandQ B * (E / B) ^ (bandM B) *
          ∑ J' ∈ bandRows B, ∫ E', |rowDensityE h J' E'| ∂(bandRowMeasureE B J') :=
        (Finset.mul_sum _ _ _).symm
    _ = bandQ B * (E / B) ^ (bandM B) * ∫ x, |h x| ∂(bandMeasure B) := by
        rw [integral_bandMeasure_abs_eq_sum_rowDensityE hh]

/-- **Global cone bound for `(K R_B(h λ_B))(E, J)`** (`int:K-bound` at source upper energy `2 B`;
Lemma INT-5C, `int:lat-repair`, line 170): for `B > 0`, `m ≥ 1`, `|J| ≤ E`,
`|(K R_B(h λ_B))(E, J)| ≤ 64 π √(B E) exp(4 m) ∫ |h| ∂λ_B`. -/
theorem abs_poincBuffered_le_global {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {h : ℤ × ℝ → ℝ} (hh : IsBoundedMeasurable h)
    {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    |poincBuffered B m h E J| ≤
      64 * π * Real.sqrt (B * E) * Real.exp (4 * (m : ℝ)) * ∫ x, |h x| ∂(bandMeasure B) := by
  have hE_nn : 0 ≤ E := (abs_nonneg _).trans hEJ
  have hsqrt : Real.sqrt (2 * (2 * B) * E) = 2 * Real.sqrt (B * E) := by
    rw [show 2 * (2 * B) * E = 2 ^ 2 * (B * E) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  unfold poincBuffered
  calc |∑ J' ∈ bandRows B, poincBufferedRow B m h J' E J|
      ≤ ∑ J' ∈ bandRows B, |poincBufferedRow B m h J' E J| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ J' ∈ bandRows B,
          (64 * π * Real.sqrt (B * E) * Real.exp (4 * (m : ℝ)) *
            ∫ E', |rowDensityE h J' E'| ∂(bandRowMeasureE B J')) := by
        refine Finset.sum_le_sum fun J' hJ' => ?_
        have hJ'_lt : |(J' : ℝ)| < B := mem_bandRows_iff.mp hJ'
        have hK := abs_poincOpAddFunc_le J' (rowDensityE_integrable hh J')
          (rowBuffer_integrableOn hB hm hh hJ'_lt) (rowBuffer_zero_mass hB hm hh hJ'_lt)
          (by linarith : 0 ≤ 2 * B) (ae_bandRowMeasureE_le_two_mul hJ'_lt)
          (ae_restrict_Ico_buffer_support hJ'_lt) hEJ
        have htv := rowBuffer_total_tv_le hB hm hh hJ'_lt
        have hfac_nn : 0 ≤ 16 * π * Real.sqrt (2 * (2 * B) * E) := by positivity
        calc |poincBufferedRow B m h J' E J|
            ≤ 16 * π * Real.sqrt (2 * (2 * B) * E) *
                ((∫ E', |rowDensityE h J' E'| ∂(bandRowMeasureE B J')) +
                  (∫ s in Ico B (2 * B), |rowBuffer B m h J' s|)) := hK
          _ ≤ 16 * π * Real.sqrt (2 * (2 * B) * E) *
                (2 * Real.exp (4 * (m : ℝ)) *
                  ∫ E', |rowDensityE h J' E'| ∂(bandRowMeasureE B J')) :=
              mul_le_mul_of_nonneg_left htv hfac_nn
          _ = 64 * π * Real.sqrt (B * E) * Real.exp (4 * (m : ℝ)) *
                ∫ E', |rowDensityE h J' E'| ∂(bandRowMeasureE B J') := by
              rw [hsqrt]; ring
    _ = 64 * π * Real.sqrt (B * E) * Real.exp (4 * (m : ℝ)) *
          ∑ J' ∈ bandRows B, ∫ E', |rowDensityE h J' E'| ∂(bandRowMeasureE B J') :=
        (Finset.mul_sum _ _ _).symm
    _ = 64 * π * Real.sqrt (B * E) * Real.exp (4 * (m : ℝ)) * ∫ x, |h x| ∂(bandMeasure B) := by
        rw [integral_bandMeasure_abs_eq_sum_rowDensityE hh]

/-- Continuity of `E ↦ (K R_B(h λ_B))(E, J)` on `[|J|, ∞)`. -/
theorem continuousOn_poincBuffered {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {h : ℤ × ℝ → ℝ} (hh : IsBoundedMeasurable h) (J : ℤ) :
    ContinuousOn (fun E => poincBuffered B m h E J) (Ici |(J : ℝ)|) := by
  classical
  have hterm : ∀ J' ∈ bandRows B,
      ContinuousOn (fun E => poincBufferedRow B m h J' E J) (Ici |(J : ℝ)|) := by
    intro J' hJ'
    have hJ'_lt : |(J' : ℝ)| < B := mem_bandRows_iff.mp hJ'
    exact continuousOn_poincOpAddFunc J' (rowDensityE_integrable hh J')
      (rowBuffer_integrableOn hB hm hh hJ'_lt) (rowBuffer_zero_mass hB hm hh hJ'_lt)
      (by linarith : 0 ≤ 2 * B) (ae_bandRowMeasureE_le_two_mul hJ'_lt)
      (ae_restrict_Ico_buffer_support hJ'_lt) J
  unfold poincBuffered
  generalize bandRows B = S at hterm ⊢
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hterm a (Finset.mem_insert_self a s)).add
      (ih fun J' hJ' => hterm J' (Finset.mem_insert_of_mem hJ'))

/-- Additivity of `poincBuffered` on bounded measurable densities. -/
theorem poincBuffered_add {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {h₁ h₂ : ℤ × ℝ → ℝ} (hh₁ : IsBoundedMeasurable h₁) (hh₂ : IsBoundedMeasurable h₂)
    {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    poincBuffered B m (h₁ + h₂) E J = poincBuffered B m h₁ E J + poincBuffered B m h₂ E J := by
  unfold poincBuffered
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J' hJ' => ?_
  have hJ'_lt : |(J' : ℝ)| < B := mem_bandRows_iff.mp hJ'
  have hd_add : rowDensityE (h₁ + h₂) J' = rowDensityE h₁ J' + rowDensityE h₂ J' := by
    ext E'; rfl
  have hb_add : rowBuffer B m (h₁ + h₂) J' = rowBuffer B m h₁ J' + rowBuffer B m h₂ J' := by
    ext s
    unfold rowBuffer
    rw [hd_add]
    exact bufferDensityOfFunc_add hB hm (rowDensityE_integrable hh₁ J')
      (rowDensityE_integrable hh₂ J') (ae_bandRowMeasureE_scaled hJ'_lt) s
  have hs₁ : Summable (fun c : ℕ+ => poincTermAddFunc c J' (bandRowMeasureE B J')
      (rowDensityE h₁ J') (volume.restrict (Ico B (2 * B))) (rowBuffer B m h₁ J') E J) :=
    (summable_abs_poincTermAddFunc J' (rowDensityE_integrable hh₁ J')
      (rowBuffer_integrableOn hB hm hh₁ hJ'_lt) (rowBuffer_zero_mass hB hm hh₁ hJ'_lt)
      (by linarith : 0 ≤ 2 * B) (ae_bandRowMeasureE_le_two_mul hJ'_lt)
      (ae_restrict_Ico_buffer_support hJ'_lt) hEJ).of_abs
  have hs₂ : Summable (fun c : ℕ+ => poincTermAddFunc c J' (bandRowMeasureE B J')
      (rowDensityE h₂ J') (volume.restrict (Ico B (2 * B))) (rowBuffer B m h₂ J') E J) :=
    (summable_abs_poincTermAddFunc J' (rowDensityE_integrable hh₂ J')
      (rowBuffer_integrableOn hB hm hh₂ hJ'_lt) (rowBuffer_zero_mass hB hm hh₂ hJ'_lt)
      (by linarith : 0 ≤ 2 * B) (ae_bandRowMeasureE_le_two_mul hJ'_lt)
      (ae_restrict_Ico_buffer_support hJ'_lt) hEJ).of_abs
  unfold poincBufferedRow
  rw [hd_add, hb_add]
  exact poincOpAddFunc_add J' (rowDensityE_integrable hh₁ J') (rowDensityE_integrable hh₂ J')
    (rowBuffer_integrableOn hB hm hh₁ hJ'_lt) (rowBuffer_integrableOn hB hm hh₂ hJ'_lt) hs₁ hs₂

/-- Negation linearity of `poincBuffered`. -/
theorem poincBuffered_neg (B : ℝ) (m : ℕ) (h : ℤ × ℝ → ℝ) (E : ℝ) (J : ℤ) :
    poincBuffered B m (-h) E J = -poincBuffered B m h E J := by
  unfold poincBuffered
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun J' _ => ?_
  have hd_neg : rowDensityE (-h) J' = -rowDensityE h J' := by ext E'; rfl
  have hb_neg : rowBuffer B m (-h) J' = -rowBuffer B m h J' := by
    ext s
    unfold rowBuffer
    rw [hd_neg]
    exact bufferDensityOfFunc_neg B m (bandRowMeasureE B J') (rowDensityE h J') s
  unfold poincBufferedRow
  rw [hd_neg, hb_neg]
  exact poincOpAddFunc_neg J' _ _ _ _ E J

/-! ## Section 3: The band operator `T h = (B / E) K R_B(h λ_B)` restricted to the band -/

/-- The band contraction operator `T h = (B / E) K R_B(h λ_B)` on `(ℤ × ℝ, bandMeasure B)`,
supported on `bandSet B` (Lemma INT-5C, `int:lat-repair`, line 168; `INT6_LEAN_PATH.md`). -/
noncomputable def bandOp (B : ℝ) (h : ℤ × ℝ → ℝ) (x : ℤ × ℝ) : ℝ := by
  classical
  exact if x ∈ bandSet B then
    (B / energyOfT x.1 x.2) * poincBuffered B (bandM B) h (energyOfT x.1 x.2) x.1
  else 0

lemma bandOp_eq_of_mem {B : ℝ} (h : ℤ × ℝ → ℝ) {x : ℤ × ℝ} (hx : x ∈ bandSet B) :
    bandOp B h x =
      (B / energyOfT x.1 x.2) * poincBuffered B (bandM B) h (energyOfT x.1 x.2) x.1 := by
  classical
  simp [bandOp, hx]

lemma bandOp_eq_zero_of_notMem {B : ℝ} (h : ℤ × ℝ → ℝ) {x : ℤ × ℝ} (hx : x ∉ bandSet B) :
    bandOp B h x = 0 := by
  classical
  simp [bandOp, hx]

/-- Measurability of `bandOp B h` for any bounded measurable `h` (using continuity of
`poincBuffered` on `[|J|, ∞)` and `energyOfT J t ≥ |J|`). -/
theorem bandOp_measurable {B : ℝ} (hB : 0 < B) {h : ℤ × ℝ → ℝ} (hh : IsBoundedMeasurable h) :
    Measurable (bandOp B h) := by
  rw [measurable_prod_int_iff]
  intro J
  by_cases hJ : |(J : ℝ)| < B
  · have hEq : (fun t : ℝ => bandOp B h (J, t)) =
        (Ioc 0 (bandTMax B J)).indicator
          (fun t : ℝ => (B / energyOfT J t) * poincBuffered B (bandM B) h (energyOfT J t) J) := by
      ext t
      by_cases ht : t ∈ Ioc 0 (bandTMax B J)
      · have hx : (J, t) ∈ bandSet B := ⟨hJ, ht.1, ht.2⟩
        simp [Set.indicator_of_mem ht, bandOp_eq_of_mem h hx]
      · have hx : (J, t) ∉ bandSet B := fun hmem => ht ⟨hmem.2.1, hmem.2.2⟩
        simp [Set.indicator_of_notMem ht, bandOp_eq_zero_of_notMem h hx]
    rw [hEq]
    have hmaps : ∀ t : ℝ, energyOfT J t ∈ Ici |(J : ℝ)| := fun t => by
      change |(J : ℝ)| ≤ Real.sqrt (t ^ 2 + (J : ℝ) ^ 2)
      calc |(J : ℝ)| = Real.sqrt ((J : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (t ^ 2 + (J : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
    have hcont_poinc : Continuous (fun t : ℝ => poincBuffered B (bandM B) h (energyOfT J t) J) :=
      (continuousOn_poincBuffered hB (one_le_bandM hB) hh J).comp_continuous
        (continuous_energyOfT J) hmaps
    have hmeas_fac : Measurable (fun t : ℝ => B / energyOfT J t) :=
      measurable_const.div (measurable_energyOfT J)
    exact (hmeas_fac.mul hcont_poinc.measurable).indicator measurableSet_Ioc
  · have hEq : (fun t : ℝ => bandOp B h (J, t)) = fun _ => 0 := by
      ext t
      exact bandOp_eq_zero_of_notMem h fun hmem => hJ hmem.1
    rw [hEq]
    exact measurable_const

theorem bandOp_add {B : ℝ} (hB : 0 < B) {h₁ h₂ : ℤ × ℝ → ℝ}
    (hh₁ : IsBoundedMeasurable h₁) (hh₂ : IsBoundedMeasurable h₂) (x : ℤ × ℝ) :
    bandOp B (h₁ + h₂) x = bandOp B h₁ x + bandOp B h₂ x := by
  by_cases hx : x ∈ bandSet B
  · rw [bandOp_eq_of_mem _ hx, bandOp_eq_of_mem _ hx, bandOp_eq_of_mem _ hx]
    have hEJ : |(x.1 : ℝ)| ≤ energyOfT x.1 x.2 := (abs_lt_energyOfT_of_pos hx.2.1).le
    rw [poincBuffered_add hB (one_le_bandM hB) hh₁ hh₂ hEJ]
    ring
  · simp [bandOp_eq_zero_of_notMem _ hx]

theorem bandOp_neg (B : ℝ) (h : ℤ × ℝ → ℝ) (x : ℤ × ℝ) :
    bandOp B (-h) x = -bandOp B h x := by
  by_cases hx : x ∈ bandSet B
  · rw [bandOp_eq_of_mem _ hx, bandOp_eq_of_mem _ hx, poincBuffered_neg]
    ring
  · simp [bandOp_eq_zero_of_notMem _ hx]

/-- **`L¹ → L∞` contraction bound for the band operator `T`** (Lemma INT-5C, `int:lat-repair`,
line 168; `INT6_LEAN_PATH.md`): for `B > 0` and bounded measurable `h`,
`|(T h)(x)| ≤ q_B ∫ |h| ∂λ_B` for every `x : ℤ × ℝ`.
Here `(B / E) * (E / B)^m = (E / B)^{m - 1} ≤ 1` since `m ≥ 1` and `0 < E ≤ B`. -/
theorem bandOp_abs_le {B : ℝ} (hB : 0 < B) {h : ℤ × ℝ → ℝ} (hh : IsBoundedMeasurable h)
    (x : ℤ × ℝ) :
    |bandOp B h x| ≤ bandQ B * ∫ y, |h y| ∂(bandMeasure B) := by
  have hint_nn : 0 ≤ ∫ y, |h y| ∂(bandMeasure B) := integral_nonneg fun _ => abs_nonneg _
  by_cases hx : x ∈ bandSet B
  · rw [bandOp_eq_of_mem h hx, abs_mul]
    set E : ℝ := energyOfT x.1 x.2
    have hE_pos : 0 < E := energyOfT_pos_of_pos hx.2.1
    have hEJ : |(x.1 : ℝ)| ≤ E := (abs_lt_energyOfT_of_pos hx.2.1).le
    have hEB : E ≤ B := energyOfT_le_of_le_bandTMax hx.1.le hx.2.1.le hx.2.2
    have hBE_pos : 0 < B / E := div_pos hB hE_pos
    have hEB_nn : 0 ≤ E / B := div_nonneg hE_pos.le hB.le
    have hEB_le1 : E / B ≤ 1 := (div_le_one hB).mpr hEB
    have hm : 1 ≤ bandM B := one_le_bandM hB
    have hpow_le : (B / E) * (E / B) ^ (bandM B) ≤ 1 := by
      have hsucc : bandM B = (bandM B - 1) + 1 := (Nat.sub_add_cancel hm).symm
      rw [hsucc, pow_succ]
      have hcancel : (B / E) * ((E / B) ^ (bandM B - 1) * (E / B)) = (E / B) ^ (bandM B - 1) := by
        field_simp [hE_pos.ne', hB.ne']
      rw [hcancel]
      exact pow_le_one₀ hEB_nn hEB_le1
    have hpoinc := abs_poincBuffered_le_band hB hh hEJ hEB
    rw [abs_of_pos hBE_pos]
    calc (B / E) * |poincBuffered B (bandM B) h E x.1|
        ≤ (B / E) * (bandQ B * (E / B) ^ (bandM B) * ∫ y, |h y| ∂(bandMeasure B)) :=
          mul_le_mul_of_nonneg_left hpoinc hBE_pos.le
      _ = ((B / E) * (E / B) ^ (bandM B)) * (bandQ B * ∫ y, |h y| ∂(bandMeasure B)) := by ring
      _ ≤ 1 * (bandQ B * ∫ y, |h y| ∂(bandMeasure B)) :=
          mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (bandQ_nonneg B) hint_nn)
      _ = bandQ B * ∫ y, |h y| ∂(bandMeasure B) := one_mul _
  · rw [bandOp_eq_zero_of_notMem h hx, abs_zero]
    exact mul_nonneg (bandQ_nonneg B) hint_nn

/-! ## Section 4: Neumann inversion `g + T g = f` on the band (`int:lat-repair`) -/

/-- The `BoundedContraction` structure for `bandOp B` on `(ℤ × ℝ, bandMeasure B)` with
contraction factor `1 / 2` (for `B ≥ 2`). -/
noncomputable def bandContraction {B : ℝ} (hB : 2 ≤ B) : BoundedContraction (ℤ × ℝ) :=
  BoundedContraction.ofL1ToLinf (bandMeasure B) (bandOp B) (bandQ B) (1 / 2)
    (bandQ_nonneg B) (bandQ_mul_bandMeasure_le_half hB) (by norm_num)
    (fun hh => bandOp_measurable (by linarith) hh)
    (fun hh₁ hh₂ x => bandOp_add (by linarith) hh₁ hh₂ x)
    (fun _ x => bandOp_neg B _ x)
    (fun hh x => bandOp_abs_le (by linarith) hh x)

/-- The Neumann solution `g = ∑_{n ≥ 0} (-T)^n f` of `g + T g = f` on the band
(Lemma INT-5C, `int:lat-repair`, line 170; `INT6_LEAN_PATH.md`). -/
noncomputable def bandNeumann (B : ℝ) (f : ℤ × ℝ → ℝ) : ℤ × ℝ → ℝ :=
  neumannSum (bandOp B) f

/-- **Band Neumann inversion** (Lemma INT-5C, `int:lat-repair`, line 170; `INT6_LEAN_PATH.md`):
for `B ≥ 2` and any measurable `f : ℤ × ℝ → ℝ` with `|f x| ≤ M` (`M ≥ 0`), `g = bandNeumann B f`:
1. is the uniform limit of `∑_{n < N} (-T)^n f`,
2. is measurable,
3. satisfies `|g x| ≤ 2 M` for every `x`,
4. satisfies the total-variation bound `∫ |g| ∂λ_B ≤ 2 ∫ |f| ∂λ_B`,
5. solves `g x + (T g) x = f x` pointwise, and
6. is the unique bounded measurable solution of that equation. -/
theorem bandNeumann_spec {B M : ℝ} (hB : 2 ≤ B) {f : ℤ × ℝ → ℝ}
    (hf_meas : Measurable f) (hM : 0 ≤ M) (hf_bound : ∀ x, |f x| ≤ M) :
    let g := bandNeumann B f
    TendstoUniformly (neumannPartialSum (bandOp B) f) g atTop ∧
    Measurable g ∧
    (∀ x, |g x| ≤ 2 * M) ∧
    (∫ x, |g x| ∂(bandMeasure B) ≤ 2 * ∫ x, |f x| ∂(bandMeasure B)) ∧
    (∀ x, g x + bandOp B g x = f x) ∧
    (∀ g' : ℤ × ℝ → ℝ, IsBoundedMeasurable g' → (∀ x, g' x + bandOp B g' x = f x) → g' = g) := by
  have hN := BoundedContraction.neumann_ofL1ToLinf (bandMeasure B) (bandOp B)
    (κ := bandQ B) (q := 1 / 2) (bandQ_nonneg B) (bandQ_mul_bandMeasure_le_half hB) (by norm_num)
    (fun hh => bandOp_measurable (by linarith) hh)
    (fun hh₁ hh₂ x => bandOp_add (by linarith) hh₁ hh₂ x)
    (fun _ x => bandOp_neg B _ x)
    (fun hh x => bandOp_abs_le (by linarith) hh x)
    hf_meas hM hf_bound
  have h2M : M / (1 - (1 / 2 : ℝ)) = 2 * M := by ring
  have h2I : (∫ x, |f x| ∂(bandMeasure B)) / (1 - (1 / 2 : ℝ)) =
      2 * ∫ x, |f x| ∂(bandMeasure B) := by ring
  simpa only [bandNeumann, h2M, h2I] using hN

/-- Convenience bundle: `bandNeumann B f` is `IsBoundedMeasurable` whenever `f` is. -/
lemma bandNeumann_isBoundedMeasurable {B : ℝ} (hB : 2 ≤ B) {f : ℤ × ℝ → ℝ}
    (hf : IsBoundedMeasurable f) : IsBoundedMeasurable (bandNeumann B f) := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_nonneg_bound
  have hs := bandNeumann_spec hB hf.1 hM0 hM
  exact ⟨hs.2.1, 2 * M, hs.2.2.1⟩

/-- Total-variation bound `∫ |bandNeumann B f| ∂λ_B ≤ 2 ∫ |f| ∂λ_B` for any
`IsBoundedMeasurable f`. -/
theorem bandNeumann_integral_abs_le {B : ℝ} (hB : 2 ≤ B) {f : ℤ × ℝ → ℝ}
    (hf : IsBoundedMeasurable f) :
    ∫ x, |bandNeumann B f x| ∂(bandMeasure B) ≤ 2 * ∫ x, |f x| ∂(bandMeasure B) := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_nonneg_bound
  exact (bandNeumann_spec hB hf.1 hM0 hM).2.2.2.1

/-- Energy-coordinate form of the Neumann equation on the band: for `B ≥ 2`, `|J| < B`,
and `|J| < E ≤ B`, `(E / B) g(J, t) + (K R_B(g λ_B))(E, J) = (E / B) f(J, t)`. -/
theorem bandNeumann_eq_on_band_E {B : ℝ} (hB : 2 ≤ B) {f : ℤ × ℝ → ℝ}
    (hf : IsBoundedMeasurable f) {J : ℤ} (hJ : |(J : ℝ)| < B) {E : ℝ}
    (hEJ : |(J : ℝ)| < E) (hEB : E ≤ B) :
    (E / B) * bandNeumann B f (J, tOfEnergy J E) +
      poincBuffered B (bandM B) (bandNeumann B f) E J =
      (E / B) * f (J, tOfEnergy J E) := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_nonneg_bound
  have hsol := (bandNeumann_spec hB hf.1 hM0 hM).2.2.2.2.1 (J, tOfEnergy J E)
  have ht_mem : tOfEnergy J E ∈ Ioc 0 (bandTMax B J) :=
    (tOfEnergy_mem_Ioc_iff hJ hEJ.le).mpr ⟨hEJ, hEB⟩
  have hx : (J, tOfEnergy J E) ∈ bandSet B := ⟨hJ, ht_mem.1, ht_mem.2⟩
  rw [bandOp_eq_of_mem _ hx] at hsol
  dsimp only at hsol
  rw [energyOfT_tOfEnergy hEJ.le] at hsol
  have hB_pos : 0 < B := by linarith
  have hE_pos : 0 < E := lt_of_le_of_lt (abs_nonneg _) hEJ
  have hmul := congrArg (fun z => (E / B) * z) hsol
  have hcancel : (E / B) * ((B / E) * poincBuffered B (bandM B) (bandNeumann B f) E J) =
      poincBuffered B (bandM B) (bandNeumann B f) E J := by
    field_simp [hB_pos.ne', hE_pos.ne']
  linarith [mul_add (E / B) (bandNeumann B f (J, tOfEnergy J E))
    ((B / E) * poincBuffered B (bandM B) (bandNeumann B f) E J), hcancel, hmul]

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandQ_mul_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandQ_mul_le_half

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandQ_mul_bandMeasure_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandQ_mul_bandMeasure_le_half

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.abs_poincBuffered_le_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.abs_poincBuffered_le_band

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.abs_poincBuffered_le_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.abs_poincBuffered_le_global

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandOp_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandOp_measurable

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandOp_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandOp_abs_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandNeumann_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandNeumann_spec

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandNeumann_eq_on_band_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandNeumann_eq_on_band_E

end FormalResearch.ModularBootstrap.Integrality.BandInverse
