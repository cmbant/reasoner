module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL7Inverse

/-!
# SPIN-Z Part L (L10, third module): averaging bound `eq:L-raw-average` (Lemma L.7(5))

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.7 (`spinnotes:L7`),
part (5) (statement item "(Averaging.)" and display `eq:L-raw-average`, lines 821–845; proof "(5)
Freeze the exact multiplier in each column", lines 1171–1250).

Following `SPINZ_PARTL_PLAN.md` §9 ("L.7(5) linear-jet freezing"), we freeze the complex-disc
linear jet `L_j(qt; u) = -λ_j u (qt - 1)` rather than differentiating `C_j` in real `j`:
1. Averaging weights `airyW`, `airyChi`, `airyOmega`, Gaussian square-completion absorption,
   and exact column reindexing.
2. Generalized `k = 0` multiplied row `airyFTildeAt` (unifying `airyFTilde` on the full disc
   `‖u‖ ≤ R`, including off-slit and the `+i v` slit face, with `airyFHatBand` on the `-i v`
   slit face `-R ≤ x ≤ 0`), normalized forward coefficients `airyFwdCoeff`, linear-jet coefficients
   `airyLinJetCoeff` (`∑' m, p_m(λ, u) = 1` identically), Cauchy estimates on `‖qt‖ = 6`, and the
   elementary frozen-column bracket bound.
3. Small-shift transfer (`spinZ_L7_shifted_row_diff`, via `airyHShifted_chart_ratio_eq`,
   `spinZ_L7_chart_ratio_disc`, Cauchy derivative on `sphere w (1/2)`, and `spinZ_L7_damped_inverse`)
   and forward truncation (`spinZ_L7_forward_truncation`, tail `m > K_n` via
   `spinZ_L7_part2_cauchy_three_halves` + `spinZ_L7_polynomial_circle` with non-circular `C_*`).
4. Column freezing and headline averaging bounds: `spinZ_L7_raw_average_tapered` (with explicit
   `(1 + L_θ)` Lipschitz-taper dependence, matching both off-slit and both slit faces plus summed
   `sSup` bounds), `spinZ_L7_part5` (untapered `eq:L-raw-average`), and the growing-disc corollary
   `spinZ_L7_raw_average_growing_disc`.
-/

@[expose] public section

open Real Complex Filter Topology Set Metric MeasureTheory Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: Averaging weights, series helpers, Gaussian absorption, and column reindexing -/

/-- Spin-0 half-weight `w_0 = 1/2`, `w_j = 1` for `j > 0` (`spinnotes:L7`(5), line 822). -/
noncomputable def airyW (j : ℕ) : ℝ :=
  if j = 0 then 1 / 2 else 1

/-- Smoothly-clipped upper spin taper `χ_j = max(0, min(1, 2 - j / J_max))`
(`spinnotes:L7`(5), line 824). -/
noncomputable def airyChi (C1 a : ℝ) (j : ℕ) : ℝ :=
  max 0 (min 1 (2 - (j : ℝ) / (airyJMax C1 a : ℝ)))

/-- Combined averaging weight `ω_j = w_j χ_j` (`spinnotes:L7`(5), line 824). -/
noncomputable def airyOmega (C1 a : ℝ) (j : ℕ) : ℝ :=
  airyW j * airyChi C1 a j

lemma airyW_zero : airyW 0 = 1 / 2 := rfl

lemma airyW_of_pos {j : ℕ} (hj : 0 < j) : airyW j = 1 := by
  unfold airyW; simp [hj.ne']

lemma airyW_nonneg (j : ℕ) : 0 ≤ airyW j := by
  unfold airyW; split_ifs <;> norm_num

lemma airyW_le_one (j : ℕ) : airyW j ≤ 1 := by
  unfold airyW; split_ifs <;> norm_num

lemma airyChi_nonneg (C1 a : ℝ) (j : ℕ) : 0 ≤ airyChi C1 a j :=
  le_max_left _ _

lemma airyChi_le_one (C1 a : ℝ) (j : ℕ) : airyChi C1 a j ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma airyChi_eq_one_of_le {C1 a : ℝ} {j : ℕ} (hJ : 1 ≤ airyJMax C1 a)
    (hj : j ≤ airyJMax C1 a) : airyChi C1 a j = 1 := by
  unfold airyChi
  have hJp : (0 : ℝ) < (airyJMax C1 a : ℝ) := by exact_mod_cast hJ
  have hdiv : (j : ℝ) / (airyJMax C1 a : ℝ) ≤ 1 := by
    rw [div_le_one hJp]; exact_mod_cast hj
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

lemma airyChi_eq_zero_of_ge {C1 a : ℝ} {j : ℕ} (hJ : 1 ≤ airyJMax C1 a)
    (hj : 2 * airyJMax C1 a ≤ j) : airyChi C1 a j = 0 := by
  unfold airyChi
  have hJp : (0 : ℝ) < (airyJMax C1 a : ℝ) := by exact_mod_cast hJ
  have hdiv : 2 ≤ (j : ℝ) / (airyJMax C1 a : ℝ) := by
    rw [le_div_iff₀ hJp]; exact_mod_cast hj
  have hle : min 1 (2 - (j : ℝ) / (airyJMax C1 a : ℝ)) ≤ 0 :=
    (min_le_right _ _).trans (by linarith)
  exact max_eq_left hle

lemma airyChi_lip {C1 a : ℝ} (hJ : 1 ≤ airyJMax C1 a) (j m : ℕ) :
    |airyChi C1 a (j + m) - airyChi C1 a j| ≤ (m : ℝ) / (airyJMax C1 a : ℝ) := by
  have hJp : (0 : ℝ) < (airyJMax C1 a : ℝ) := by exact_mod_cast hJ
  set x : ℝ := 2 - ((j + m : ℕ) : ℝ) / (airyJMax C1 a : ℝ)
  set y : ℝ := 2 - (j : ℝ) / (airyJMax C1 a : ℝ)
  have hxy : x ≤ y := by
    dsimp only [x, y]
    have hle : (j : ℝ) ≤ ((j + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right j m
    have := div_le_div_of_nonneg_right hle hJp.le
    linarith
  have hdiff : y - x = (m : ℝ) / (airyJMax C1 a : ℝ) := by
    dsimp only [x, y]; push_cast; ring
  have hclip : ∀ u v : ℝ, u ≤ v →
      |max (0 : ℝ) (min 1 u) - max (0 : ℝ) (min 1 v)| ≤ v - u := by
    intro u v huv
    rw [abs_le]
    constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith
  have hres := hclip x y hxy
  rw [hdiff] at hres
  simpa [airyChi, x, y] using hres

lemma airyOmega_nonneg (C1 a : ℝ) (j : ℕ) : 0 ≤ airyOmega C1 a j :=
  mul_nonneg (airyW_nonneg j) (airyChi_nonneg C1 a j)

lemma airyOmega_le_one (C1 a : ℝ) (j : ℕ) : airyOmega C1 a j ≤ 1 := by
  unfold airyOmega
  have h1 := airyW_le_one j
  have h2 := airyChi_le_one C1 a j
  have h3 := airyW_nonneg j
  have h4 := airyChi_nonneg C1 a j
  nlinarith

lemma airyOmega_eq_airyW_of_le {C1 a : ℝ} {j : ℕ} (hJ : 1 ≤ airyJMax C1 a)
    (hj : j ≤ airyJMax C1 a) : airyOmega C1 a j = airyW j := by
  unfold airyOmega; rw [airyChi_eq_one_of_le hJ hj, mul_one]

lemma airyOmega_eq_zero_of_ge {C1 a : ℝ} {j : ℕ} (hJ : 1 ≤ airyJMax C1 a)
    (hj : 2 * airyJMax C1 a ≤ j) : airyOmega C1 a j = 0 := by
  unfold airyOmega; rw [airyChi_eq_zero_of_ge hJ hj, mul_zero]

/-- Step-change bound for the tapered product `g_j = χ_j θ(λ_j)` (`spinnotes:L7`(5), line 1228). -/
lemma airyChi_mul_theta_step {C1 a Lθ : ℝ} (ha : 0 < a) (hJ : 1 ≤ airyJMax C1 a)
    {θ : ℝ → ℝ} (hθ01 : ∀ x : ℝ, 0 ≤ x → 0 ≤ θ x ∧ θ x ≤ 1)
    (hθlip : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |θ x - θ y| ≤ Lθ * |x - y|)
    {r m : ℕ} (hm : m ≤ r) :
    |airyChi C1 a (r - m) * θ (airyLambda a (r - m)) - airyChi C1 a r * θ (airyLambda a r)| ≤
      (m : ℝ) * ((airyJMax C1 a : ℝ)⁻¹ + Lθ * airyEps a) := by
  set j := r - m
  have hjr : j + m = r := Nat.sub_add_cancel hm
  have hlam_j : 0 ≤ airyLambda a j := airyLambda_nonneg ha j
  have hlam_r : 0 ≤ airyLambda a r := airyLambda_nonneg ha r
  have hθj := hθ01 (airyLambda a j) hlam_j
  have hχr0 := airyChi_nonneg C1 a r
  have hχr1 := airyChi_le_one C1 a r
  have hsplit : airyChi C1 a j * θ (airyLambda a j) - airyChi C1 a r * θ (airyLambda a r) =
      (airyChi C1 a j - airyChi C1 a r) * θ (airyLambda a j) +
        airyChi C1 a r * (θ (airyLambda a j) - θ (airyLambda a r)) := by ring
  rw [hsplit]
  have h1 : |(airyChi C1 a j - airyChi C1 a r) * θ (airyLambda a j)| ≤
      (m : ℝ) / (airyJMax C1 a : ℝ) := by
    rw [abs_mul, abs_of_nonneg hθj.1, abs_sub_comm, ← hjr]
    calc |airyChi C1 a (j + m) - airyChi C1 a j| * θ (airyLambda a j)
        ≤ ((m : ℝ) / (airyJMax C1 a : ℝ)) * 1 :=
          mul_le_mul (airyChi_lip hJ j m) hθj.2 hθj.1 (by positivity)
      _ = (m : ℝ) / (airyJMax C1 a : ℝ) := mul_one _
  have hlam_diff : |airyLambda a j - airyLambda a r| = (m : ℝ) * airyEps a := by
    unfold airyLambda
    rw [← hjr]; push_cast
    have hsub : (j : ℝ) * airyEps a - ((j : ℝ) + (m : ℝ)) * airyEps a = -((m : ℝ) * airyEps a) := by
      ring
    rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (airyEps_pos ha).le)]
  have h2 : |airyChi C1 a r * (θ (airyLambda a j) - θ (airyLambda a r))| ≤
      (m : ℝ) * (Lθ * airyEps a) := by
    rw [abs_mul, abs_of_nonneg hχr0]
    have hl := hθlip (airyLambda a j) (airyLambda a r) hlam_j hlam_r
    rw [hlam_diff] at hl
    have hnn : 0 ≤ Lθ * ((m : ℝ) * airyEps a) := (abs_nonneg _).trans hl
    calc airyChi C1 a r * |θ (airyLambda a j) - θ (airyLambda a r)|
        ≤ 1 * (Lθ * ((m : ℝ) * airyEps a)) := mul_le_mul hχr1 hl (abs_nonneg _) zero_le_one
      _ = (m : ℝ) * (Lθ * airyEps a) := by ring
  calc |(airyChi C1 a j - airyChi C1 a r) * θ (airyLambda a j) +
          airyChi C1 a r * (θ (airyLambda a j) - θ (airyLambda a r))|
      ≤ |(airyChi C1 a j - airyChi C1 a r) * θ (airyLambda a j)| +
          |airyChi C1 a r * (θ (airyLambda a j) - θ (airyLambda a r))| := abs_add_le _ _
    _ ≤ (m : ℝ) / (airyJMax C1 a : ℝ) + (m : ℝ) * (Lθ * airyEps a) := add_le_add h1 h2
    _ = (m : ℝ) * ((airyJMax C1 a : ℝ)⁻¹ + Lθ * airyEps a) := by rw [div_eq_mul_inv]; ring

private lemma norm_exp_sub_one_le_mul_exp (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  let g : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * z)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (z * Complex.exp ((t : ℂ) * z)) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) (1 * z) t := h1.mul_const z
    have h3 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * z))
        (Complex.exp ((t : ℂ) * z) * (1 * z)) t := h2.cexp
    simpa [g, mul_comm] using h3
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖z * Complex.exp ((t : ℂ) * z)‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg z)
    calc ((t : ℂ) * z).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
      _ = |t| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = t * ‖z‖ := by rw [abs_of_nonneg ht.1]
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Icc (0 : ℝ) 1)
    (fun t ht => (hd t ht).differentiableAt)
    (fun t ht => by rw [(hd t ht).deriv]; exact hbd t ht)
    (convex_Icc 0 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa [g] using hm

private lemma norm_cexp_sub_cexp_le (w z : ℂ) :
    ‖Complex.exp w - Complex.exp z‖ ≤ ‖w - z‖ * Real.exp (‖w - z‖ + z.re) := by
  have hfac : Complex.exp w - Complex.exp z = Complex.exp z * (Complex.exp (w - z) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
  rw [hfac, norm_mul, Complex.norm_exp, Real.exp_add]
  have h1 := norm_exp_sub_one_le_mul_exp (w - z)
  calc Real.exp z.re * ‖Complex.exp (w - z) - 1‖
      ≤ Real.exp z.re * (‖w - z‖ * Real.exp ‖w - z‖) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = ‖w - z‖ * (Real.exp ‖w - z‖ * Real.exp z.re) := by ring

private lemma sum_inv_six_pow_le (n : ℕ) :
    ∑ m ∈ Finset.range n, (6 : ℝ)⁻¹ ^ m ≤ 6 / 5 := by
  rw [geom_sum_eq (by norm_num : (6 : ℝ)⁻¹ ≠ 1)]
  have hnn : 0 ≤ (6 : ℝ)⁻¹ ^ n := by positivity
  have hden : (6 : ℝ)⁻¹ - 1 = -(5 / 6 : ℝ) := by norm_num
  rw [hden]; linarith

private lemma hasSum_mul_inv_six_pow :
    HasSum (fun m : ℕ => (m : ℝ) * (6 : ℝ)⁻¹ ^ m) (6 / 25 : ℝ) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (6 : ℝ)⁻¹)
    (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
  convert h using 1
  norm_num

private lemma sum_mul_inv_six_pow_le (n : ℕ) :
    ∑ m ∈ Finset.range n, (m : ℝ) * (6 : ℝ)⁻¹ ^ m ≤ 1 := by
  have hle := hasSum_mul_inv_six_pow.summable.sum_le_tsum (Finset.range n)
    (fun m _ => mul_nonneg (Nat.cast_nonneg m) (by positivity))
  rw [hasSum_mul_inv_six_pow.tsum_eq] at hle
  linarith

private lemma tsum_inv_six_pow_tail (K : ℕ) :
    Summable (fun k : ℕ => (6 : ℝ)⁻¹ ^ (K + 1 + k)) ∧
      ∑' k : ℕ, (6 : ℝ)⁻¹ ^ (K + 1 + k) ≤ (6 : ℝ)⁻¹ ^ K := by
  have hgeom : HasSum (fun k : ℕ => (6 : ℝ)⁻¹ ^ k) (6 / 5 : ℝ) := by
    have h := hasSum_geometric_of_lt_one (r := (6 : ℝ)⁻¹) (by norm_num) (by norm_num)
    convert h using 1; norm_num
  have hmul : HasSum (fun k : ℕ => (6 : ℝ)⁻¹ ^ (K + 1 + k)) ((6 : ℝ)⁻¹ ^ (K + 1) * (6 / 5 : ℝ)) := by
    simpa [pow_add] using hgeom.mul_left ((6 : ℝ)⁻¹ ^ (K + 1))
  refine ⟨hmul.summable, ?_⟩
  rw [hmul.tsum_eq, pow_succ]
  have hnn : 0 ≤ (6 : ℝ)⁻¹ ^ K := by positivity
  nlinarith

private lemma hasSum_two_thirds_one_add_avg :
    HasSum (fun k : ℕ => (3 / 2 : ℝ)⁻¹ ^ k * (1 + (k : ℝ))) 9 := by
  have hr0 : (0 : ℝ) ≤ (3 / 2 : ℝ)⁻¹ := by norm_num
  have hr1 : (3 / 2 : ℝ)⁻¹ < 1 := by norm_num
  have h0 : HasSum (fun k : ℕ => (3 / 2 : ℝ)⁻¹ ^ k) 3 := by
    have h := hasSum_geometric_of_lt_one hr0 hr1
    convert h using 1; norm_num
  have h1 : HasSum (fun k : ℕ => (k : ℝ) * (3 / 2 : ℝ)⁻¹ ^ k) 6 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (3 / 2 : ℝ)⁻¹)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    convert h using 1; norm_num
  have hadd := h0.add h1
  convert hadd using 1
  · ext k; ring
  · norm_num

/-- Elementary Gaussian square-completion absorption: for `c > 0`, `R ≥ 1`, `λ ≥ 0`,
`(1 + λ + λ²) exp(A λ R - c λ² √R) ≤ 4 exp(((max A 0 + 1)² / (4 c)) R^{3/2})`. -/
lemma gaussian_absorb_poly {A c R lam : ℝ} (hc : 0 < c) (hR : 1 ≤ R) (hlam : 0 ≤ lam) :
    (1 + lam + lam ^ 2) * Real.exp (A * lam * R - c * lam ^ 2 * √R) ≤
      4 * Real.exp ((max A 0 + 1) ^ 2 / (4 * c) * R ^ (3 / 2 : ℝ)) := by
  set B : ℝ := max A 0 + 1
  have hB_pos : 0 < B := by positivity
  have hlamR : lam ≤ lam * R := by nlinarith
  have hpoly : 1 + lam + lam ^ 2 ≤ 4 * Real.exp (lam * R) := by
    have he1 : 1 + lam ≤ Real.exp lam := by linarith [Real.add_one_le_exp lam]
    have he2 : lam ^ 2 / 2 ≤ Real.exp lam := by
      have := Real.sum_le_exp_of_nonneg hlam 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have he_mono : Real.exp lam ≤ Real.exp (lam * R) := Real.exp_le_exp.2 hlamR
    linarith
  have hR_pos : 0 < R := by linarith
  have hsqrtR_pos : 0 < √R := Real.sqrt_pos.2 hR_pos
  have hR32_eq : R ^ (3 / 2 : ℝ) = R * √R := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hR_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsq_comp : B * lam * R - c * lam ^ 2 * √R ≤ B ^ 2 / (4 * c) * R ^ (3 / 2 : ℝ) := by
    rw [hR32_eq]
    have hsq : 0 ≤ c * √R * (lam - B * √R / (2 * c)) ^ 2 := by positivity
    have hRsq : (√R) ^ 2 = R := Real.sq_sqrt hR_pos.le
    have hexp : c * √R * (lam - B * √R / (2 * c)) ^ 2 =
        c * lam ^ 2 * √R - B * lam * (√R) ^ 2 + (B ^ 2 / (4 * c)) * ((√R) ^ 2 * √R) := by
      field_simp [hc.ne']; ring
    rw [hRsq] at hexp
    linarith
  have hAB : A * lam * R + lam * R ≤ B * lam * R := by
    have hA_le : A + 1 ≤ B := by dsimp only [B]; linarith [le_max_left A 0]
    have : 0 ≤ lam * R := mul_nonneg hlam hR_pos.le
    nlinarith
  calc (1 + lam + lam ^ 2) * Real.exp (A * lam * R - c * lam ^ 2 * √R)
      ≤ (4 * Real.exp (lam * R)) * Real.exp (A * lam * R - c * lam ^ 2 * √R) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = 4 * Real.exp ((A * lam * R + lam * R) - c * lam ^ 2 * √R) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 4 * Real.exp (B * lam * R - c * lam ^ 2 * √R) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
    _ ≤ 4 * Real.exp (B ^ 2 / (4 * c) * R ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hsq_comp) (by norm_num)

/-- Nonnegative diagonal-to-column double-sum inequality:
`∑_{j=0}^{J_1} ∑_{m=0}^K f(j + m, m) ≤ ∑_{r=0}^{J_1 + K} ∑_{m=0}^K f(r, m)`. -/
lemma double_sum_diag_le_column {J1 K : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : ∀ r m, 0 ≤ f r m) :
    ∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1), f (j + m) m ≤
      ∑ r ∈ Finset.range (J1 + K + 1), ∑ m ∈ Finset.range (K + 1), f r m := by
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (J1 + K + 1))]
  refine Finset.sum_le_sum fun m hm => ?_
  have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hshift : ∑ j ∈ Finset.range (J1 + 1), f (j + m) m =
      ∑ r ∈ Finset.Ico m (m + (J1 + 1)), f r m := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_left]
    refine Finset.sum_congr rfl fun j _ => by rw [add_comm]
  rw [hshift]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => hf r m)
  intro r hr
  rw [Finset.mem_Ico] at hr
  rw [Finset.mem_range]
  omega

/-- Exact column reindexing when `g j = 0` for all `j > J_1`:
`∑_{j=0}^{J_1} ∑_{m=0}^K g(j) p(j+m, m) H(j+m) = ∑_{r=0}^{J_1+K} (∑_{m=0}^{min(r, K)} g(r-m) p(r, m)) H(r)`. -/
lemma double_sum_reindex_column {J1 K : ℕ} {g : ℕ → ℂ}
    (hg : ∀ j : ℕ, J1 < j → g j = 0) (p : ℕ → ℕ → ℂ) (H : ℕ → ℂ) :
    ∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
        g j * p (j + m) m * H (j + m) =
      ∑ r ∈ Finset.range (J1 + K + 1),
        (∑ m ∈ Finset.range (min r K + 1), g (r - m) * p r m) * H r := by
  -- Rewrite the RHS using indicator `if m ≤ r` on `Finset.range (K + 1)` and swap sums
  have hrhs :
      ∑ r ∈ Finset.range (J1 + K + 1),
        (∑ m ∈ Finset.range (min r K + 1), g (r - m) * p r m) * H r =
      ∑ r ∈ Finset.range (J1 + K + 1),
        ∑ m ∈ Finset.range (K + 1),
          if m ≤ r then g (r - m) * p r m * H r else 0 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [hrhs, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (J1 + K + 1)).filter (fun r => m ≤ r) =
      Finset.Ico m (J1 + K + 1) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilt, Finset.sum_Ico_eq_sum_range]
  have hlen : J1 + K + 1 - m = (J1 + 1) + (K - m) := by omega
  rw [hlen]
  conv_rhs => rw [Finset.sum_range_add]
  have hzero : ∑ k ∈ Finset.range (K - m),
      g (m + (J1 + 1 + k) - m) * p (m + (J1 + 1 + k)) m * H (m + (J1 + 1 + k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hgt : J1 < m + (J1 + 1 + k) - m := by omega
    rw [hg _ hgt, zero_mul, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : m + j - m = j := by omega
  have hadd : m + j = j + m := by omega
  rw [hsub, hadd]

/-! ### Section 2: Generalized multiplied row, forward/linear-jet coefficients, and Cauchy bounds -/

/-- Generalized `k = 0` Airy-normalized multiplied row `\widetilde{\mathcal F}_{n, j}(u; ζ)`
evaluated at an admissible conformal coordinate `ζ` (`Re ζ ≥ 0`, `ζ² = chartSq b_t (b_t - b_j(u))`).
Unifies `airyFTilde a Φ N μ j 0 u` (when `ζ = airyZeta a Δ_j u`) and the upper-slit-face evaluation
`airyFHatBand a Φ N μ j 0 x` (when `u = (x : ℂ)`, `x ≤ 0`, and `ζ = -i slitV b_t b_j(x)`). -/
noncomputable def airyFTildeAt (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j : ℕ) (u ζ : ℂ) : ℂ :=
  let Δ := (j : ℝ) / (2 * a)
  ∑' m : ℕ,
    (Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
      multCoeff (a * Δ) (p4DataHat ζ).P m) *
    airyHShifted a Φ N μ j m u

/-- Normalized forward multiplier coefficient
`c_{j, m}(ζ) = q_0^m e^{-a Δ_j h_4(ζ)} m_m(ζ)` (`spinnotes:L7`(5), line 1172),
the `m`-th Taylor coefficient in `qt = q / q_0` of
`C_j(qt; ζ) = exp(a Δ_j (P_4(q_0 qt; ζ) - h_4(ζ)))`. -/
noncomputable def airyFwdCoeff (a : ℝ) (j : ℕ) (ζ : ℂ) (m : ℕ) : ℂ :=
  let Δ := (j : ℝ) / (2 * a)
  (q0 : ℂ) ^ m * Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
    multCoeff (a * Δ) (p4DataHat ζ).P m

/-- Linear-jet Taylor coefficient
`p_m(λ, u) = [qt^m] exp(-λ u (qt - 1)) = e^{λ u} (-λ u)^m / m!`
(`SPINZ_PARTL_PLAN.md` §9). Satisfies `∑' m, p_m(λ, u) = 1` identically. -/
noncomputable def airyLinJetCoeff (lam : ℝ) (u : ℂ) (m : ℕ) : ℂ :=
  Complex.exp ((lam : ℂ) * u) * (-((lam : ℂ) * u)) ^ m / (m.factorial : ℂ)

/-- `airyFTilde` at `k = 0` equals `airyFTildeAt` at `ζ = airyZeta a Δ_j u` everywhere on `ℂ`
(covering off-slit points `u ∈ slitPlane`, the tip `u = 0`, and the `+i v` slit face). -/
lemma airyFTilde_eq_airyFTildeAt (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j : ℕ) (u : ℂ) :
    airyFTilde a Φ N μ j 0 u =
      airyFTildeAt a Φ N μ j u (airyZeta a ((j : ℝ) / (2 * a)) u) := by
  unfold airyFTilde airyFTildeAt airyHShifted rowG p4MultSlice multSlice
  dsimp only
  simp only [Nat.add_zero]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  change (airyPrefactor a : ℂ) * Complex.exp (((12 * a : ℝ) : ℂ) * spinLC ((j : ℝ) / (2 * a)) (airyB a ((j : ℝ) / (2 * a)) u)) *
      (Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) * (p4DataHat (airyZeta a ((j : ℝ) / (2 * a)) u)).h)) *
        (multCoeff (a * ((j : ℝ) / (2 * a))) (p4DataHat (airyZeta a ((j : ℝ) / (2 * a)) u)).P m *
          h8F a Φ N μ (j + m) (airyB a ((j : ℝ) / (2 * a)) u))) = _
  have he : -((a * ((j : ℝ) / (2 * a)) : ℝ) : ℂ) * (p4DataHat (airyZeta a ((j : ℝ) / (2 * a)) u)).h =
      -(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) * (p4DataHat (airyZeta a ((j : ℝ) / (2 * a)) u)).h) := by
    push_cast; ring
  rw [he]; ring

/-- `airyFHatBand` at `k = 0` equals `airyFTildeAt` on the `-i v` upper slit face for all `u ≤ 0`. -/
lemma airyFHatBand_zero_eq_airyFTildeAt {a : ℝ} (ha : 0 < a) (Φ : ℝ × ℝ → ℝ) (N μ j : ℕ)
    {u : ℝ} (hu : u ≤ 0) :
    let Δ := (j : ℝ) / (2 * a)
    let bt := btOf kappaStar Δ
    let b := √(bt ^ 2 + (airyScale a / (4 * a)) * (-u))
    airyFHatBand a Φ N μ j 0 u =
      airyFTildeAt a Φ N μ j (u : ℂ) (-Complex.I * (slitV bt b : ℂ)) := by
  intro Δ bt b
  have hsf := airyZeta_realBand_slitFace (Δ := Δ) ha hu
  have hv0 : 0 ≤ slitV bt b := hsf.2.1
  have hv1 : slitV bt b < 1 := hsf.2.2.1
  have hb_eq : airyB a Δ (u : ℂ) = (b : ℂ) := hsf.2.2.2.1
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hΔ0 : 0 ≤ Δ := by positivity
  have hspinL : spinLC Δ (b : ℂ) = ((spinL Δ b : ℝ) : ℂ) := by
    unfold spinLC spinL
    have harg : (b : ℂ) ^ 2 + (Δ : ℂ) = ((b ^ 2 + Δ : ℝ) : ℂ) := by push_cast; ring
    rw [harg, csqrt_ofReal (by positivity), abs_of_nonneg hb0]; push_cast; ring
  unfold airyFHatBand airyFTildeAt airyHShifted slitRow p4SlitSlice multSlice
  dsimp only
  rw [pow_zero, one_mul, hb_eq, hspinL, ← p4DataHat_slit hv0 hv1]
  simp only [Nat.add_zero]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  change (airyPrefactor a : ℂ) * Complex.exp (((12 * a * spinL Δ b : ℝ) : ℂ)) *
      (Complex.exp (-(a : ℂ) * ((Δ : ℂ) * (p4DataHat (-Complex.I * (slitV bt b : ℂ))).h)) *
        (multCoeff (a * Δ) (p4DataHat (-Complex.I * (slitV bt b : ℂ))).P m *
          h8F a Φ N μ (j + m) (b : ℂ))) = _
  have he : -((a * Δ : ℝ) : ℂ) * (p4DataHat (-Complex.I * (slitV bt b : ℂ))).h =
      -(a : ℂ) * ((Δ : ℂ) * (p4DataHat (-Complex.I * (slitV bt b : ℂ))).h) := by push_cast; ring
  have h12 : ((12 * a * spinL Δ b : ℝ) : ℂ) = ((12 * a : ℝ) : ℂ) * ((spinL Δ b : ℝ) : ℂ) := by
    push_cast; ring
  rw [he, h12]
  dsimp only [Δ]
  ring

/-- Rewriting each forward series term using `airyFwdCoeff` and `q_0^{-m}`. -/
lemma airyFwdCoeff_mul_inv_pow (a : ℝ) (j : ℕ) (ζ : ℂ) (m : ℕ) :
    airyFwdCoeff a j ζ m * ((q0 : ℂ)⁻¹ ^ m) =
      Complex.exp (-((a * ((j : ℝ) / (2 * a)) : ℝ) : ℂ) * (p4DataHat ζ).h) *
        multCoeff (a * ((j : ℝ) / (2 * a))) (p4DataHat ζ).P m := by
  have hq0ne : (q0 : ℂ) ≠ 0 := by exact_mod_cast q0_pos.ne'
  unfold airyFwdCoeff
  calc ((q0 : ℂ) ^ m * Complex.exp (-((a * ((j : ℝ) / (2 * a)) : ℝ) : ℂ) * (p4DataHat ζ).h) *
          multCoeff (a * ((j : ℝ) / (2 * a))) (p4DataHat ζ).P m) * (q0 : ℂ)⁻¹ ^ m
      = ((q0 : ℂ) ^ m * (q0 : ℂ)⁻¹ ^ m) *
          (Complex.exp (-((a * ((j : ℝ) / (2 * a)) : ℝ) : ℂ) * (p4DataHat ζ).h) *
            multCoeff (a * ((j : ℝ) / (2 * a))) (p4DataHat ζ).P m) := by ring
    _ = 1 * (Complex.exp (-((a * ((j : ℝ) / (2 * a)) : ℝ) : ℂ) * (p4DataHat ζ).h) *
          multCoeff (a * ((j : ℝ) / (2 * a))) (p4DataHat ζ).P m) := by
          rw [← mul_pow, mul_inv_cancel₀ hq0ne, one_pow]
    _ = _ := one_mul _

lemma airyLinJetCoeff_zero_zero (u : ℂ) : airyLinJetCoeff 0 u 0 = 1 := by
  unfold airyLinJetCoeff; simp

/-- Exact generating-function identity at `qt = 1`: `∑' m, p_m(λ, u) = 1` identically
(`SPINZ_PARTL_PLAN.md` §9). -/
theorem airyLinJetCoeff_hasSum_one (lam : ℝ) (u : ℂ) :
    HasSum (airyLinJetCoeff lam u) 1 := by
  have h1 : HasSum (fun m : ℕ => (-((lam : ℂ) * u)) ^ m / (m.factorial : ℂ))
      (Complex.exp (-((lam : ℂ) * u))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-((lam : ℂ) * u))
  have h2 := h1.mul_left (Complex.exp ((lam : ℂ) * u))
  have hexp : Complex.exp ((lam : ℂ) * u) * Complex.exp (-((lam : ℂ) * u)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [hexp] at h2
  refine h2.congr_fun fun m => ?_
  unfold airyLinJetCoeff; ring

lemma summable_norm_airyLinJetCoeff (lam : ℝ) (u : ℂ) :
    Summable (fun m : ℕ => ‖airyLinJetCoeff lam u m‖) := by
  have h1 : Summable (fun m : ℕ => ‖-((lam : ℂ) * u)‖ ^ m / (m.factorial : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp ‖-((lam : ℂ) * u)‖).summable
  have h2 := h1.mul_left ‖Complex.exp ((lam : ℂ) * u)‖
  refine h2.congr fun m => ?_
  unfold airyLinJetCoeff
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
  ring

/-- Taylor-coefficient identification for `airyLinJetCoeff`. -/
lemma taylorCoeff0_airyLinJetCoeff (lam : ℝ) (u : ℂ) (m : ℕ) :
    iteratedDeriv m (fun qt : ℂ => Complex.exp (-((lam : ℂ) * u) * (qt - 1))) 0 /
        (m.factorial : ℂ) =
      airyLinJetCoeff lam u m := by
  have hsum : ∀ qt ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ => airyLinJetCoeff lam u n * qt ^ n)
        (Complex.exp (-((lam : ℂ) * u) * (qt - 1))) := by
    intro qt _
    have h1 : HasSum (fun n : ℕ => (-((lam : ℂ) * u) * qt) ^ n / (n.factorial : ℂ))
        (Complex.exp (-((lam : ℂ) * u) * qt)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (-((lam : ℂ) * u) * qt)
    have h2 := h1.mul_left (Complex.exp ((lam : ℂ) * u))
    have hexp : Complex.exp ((lam : ℂ) * u) * Complex.exp (-((lam : ℂ) * u) * qt) =
        Complex.exp (-((lam : ℂ) * u) * (qt - 1)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp] at h2
    refine h2.congr_fun fun n => ?_
    unfold airyLinJetCoeff
    rw [mul_pow]; ring
  exact taylorCoeff0_eq_of_hasSum zero_lt_one hsum m

private lemma taylorCoeff0_exp_mul_rescale_avg {c : ℝ} {P : ℂ → ℂ} {h s : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : DifferentiableOn ℂ P (ball 0 ρ)) (m : ℕ) :
    iteratedDeriv m (fun qt => Complex.exp h * Complex.exp ((c : ℂ) * P (s * qt))) 0 /
        (m.factorial : ℂ) =
      s ^ m * Complex.exp h * multCoeff c P m := by
  set r : ℝ := ρ / (‖s‖ + 1) with hr
  have hr_pos : 0 < r := div_pos hρ (by positivity)
  have hsum : ∀ qt ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ => (s ^ n * Complex.exp h * multCoeff c P n) * qt ^ n)
        (Complex.exp h * Complex.exp ((c : ℂ) * P (s * qt))) := by
    intro qt hqt
    rw [mem_ball_zero_iff] at hqt
    have hsq : s * qt ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_mul]
      calc ‖s‖ * ‖qt‖ ≤ ‖s‖ * r := mul_le_mul_of_nonneg_left hqt.le (norm_nonneg s)
        _ < (‖s‖ + 1) * r := by nlinarith [hr_pos]
        _ = ρ := by rw [hr]; field_simp [(by positivity : (0 : ℝ) < ‖s‖ + 1).ne']
    have h1 := (hasSum_multCoeff_ball (a := c) hρ hP hsq).mul_left (Complex.exp h)
    refine h1.congr_fun fun n => ?_
    rw [mul_pow]; ring
  exact taylorCoeff0_eq_of_hasSum hr_pos hsum m

/-- Taylor-coefficient identification for `airyFwdCoeff` when `‖(p4DataHat ζ).w‖ ≤ 1/2`. -/
lemma taylorCoeff0_airyFwdCoeff {a : ℝ} {j : ℕ} {ζ : ℂ}
    (hw : ‖(p4DataHat ζ).w‖ ≤ 1 / 2) (m : ℕ) :
    let Δ := (j : ℝ) / (2 * a)
    iteratedDeriv m
        (fun qt : ℂ => Complex.exp (((a * Δ : ℝ) : ℂ) * ((p4DataHat ζ).P ((q0 : ℂ) * qt) -
          (p4DataHat ζ).h))) 0 / (m.factorial : ℂ) =
      airyFwdCoeff a j ζ m := by
  intro Δ
  have hPdiff : DifferentiableOn ℂ (p4DataHat ζ).P (ball 0 2) := fun q hq => by
    rw [mem_ball_zero_iff] at hq
    exact ((p4DataHat ζ).differentiableAt_P (by
      rw [norm_mul]; nlinarith [norm_nonneg (p4DataHat ζ).w, norm_nonneg q])).differentiableWithinAt
  have hfun : (fun qt : ℂ => Complex.exp (((a * Δ : ℝ) : ℂ) *
        ((p4DataHat ζ).P ((q0 : ℂ) * qt) - (p4DataHat ζ).h))) =
      fun qt : ℂ => Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
        Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).P ((q0 : ℂ) * qt)) := by
    funext qt; rw [← Complex.exp_add]; congr 1; ring
  rw [hfun]
  exact taylorCoeff0_exp_mul_rescale_avg (by norm_num : (0 : ℝ) < 2) hPdiff m

/-- Cauchy bound on `‖qt‖ = 6` for `airyLinJetCoeff`: `‖p_m(λ, u)‖ ≤ 6^{-m} exp(7 λ R)`. -/
lemma norm_airyLinJetCoeff_le {lam R : ℝ} (hlam : 0 ≤ lam) {u : ℂ} (hu : ‖u‖ ≤ R) (m : ℕ) :
    ‖airyLinJetCoeff lam u m‖ ≤ (6 : ℝ)⁻¹ ^ m * Real.exp (7 * lam * R) := by
  set F : ℂ → ℂ := fun qt => Complex.exp (-((lam : ℂ) * u) * (qt - 1))
  have hdiff : DiffContOnCl ℂ F (ball (0 : ℂ) 6) := by
    have hd : Differentiable ℂ F := by dsimp only [F]; fun_prop
    exact hd.differentiableOn.diffContOnCl_ball le_rfl
  have hbd : ∀ qt ∈ sphere (0 : ℂ) 6, ‖F qt‖ ≤ Real.exp (7 * lam * R) := by
    intro qt hqt
    have hqtn : ‖qt‖ = 6 := by simpa using hqt
    have hqt1 : ‖qt - 1‖ ≤ 7 := by
      have := norm_sub_le qt 1; rw [norm_one] at this; linarith
    dsimp only [F]
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    calc (-((lam : ℂ) * u) * (qt - 1)).re
        ≤ ‖-((lam : ℂ) * u) * (qt - 1)‖ := Complex.re_le_norm _
      _ = lam * ‖u‖ * ‖qt - 1‖ := by
          rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam]
      _ ≤ lam * R * 7 := by
          have h1 : lam * ‖u‖ ≤ lam * R := mul_le_mul_of_nonneg_left hu hlam
          have hR0 : 0 ≤ R := (norm_nonneg u).trans hu
          exact mul_le_mul h1 hqt1 (norm_nonneg _) (by positivity)
      _ = 7 * lam * R := by ring
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
    (by norm_num : (0 : ℝ) < 6) hdiff hbd
  rw [← taylorCoeff0_airyLinJetCoeff lam u m, norm_div]
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [Complex.norm_natCast, div_le_iff₀ hfac]
  calc ‖iteratedDeriv m F 0‖
      ≤ m.factorial * Real.exp (7 * lam * R) / (6 : ℝ) ^ m := hC
    _ = (6 : ℝ)⁻¹ ^ m * Real.exp (7 * lam * R) * m.factorial := by rw [inv_pow]; field_simp

/-- Cauchy bound on `‖qt‖ = 6` for `airyLinJetCoeff` at `m ≥ 1` (from `P(qt) - 1`):
`‖p_m(λ, u)‖ ≤ 6^{-m} (7 λ R) exp(7 λ R)`. -/
lemma norm_airyLinJetCoeff_pos_le {lam R : ℝ} (hlam : 0 ≤ lam) {u : ℂ} (hu : ‖u‖ ≤ R)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖airyLinJetCoeff lam u m‖ ≤ (6 : ℝ)⁻¹ ^ m * (7 * lam * R) * Real.exp (7 * lam * R) := by
  have hR0 : 0 ≤ R := (norm_nonneg u).trans hu
  set G : ℂ → ℂ := fun qt => Complex.exp (-((lam : ℂ) * u) * (qt - 1)) - 1
  have hdiff : DiffContOnCl ℂ G (ball (0 : ℂ) 6) := by
    have hd : Differentiable ℂ G := by dsimp only [G]; fun_prop
    exact hd.differentiableOn.diffContOnCl_ball le_rfl
  have hbd : ∀ qt ∈ sphere (0 : ℂ) 6,
      ‖G qt‖ ≤ (7 * lam * R) * Real.exp (7 * lam * R) := by
    intro qt hqt
    have hqtn : ‖qt‖ = 6 := by simpa using hqt
    have hqt1 : ‖qt - 1‖ ≤ 7 := by
      have := norm_sub_le qt 1; rw [norm_one] at this; linarith
    have harg : ‖-((lam : ℂ) * u) * (qt - 1)‖ ≤ 7 * lam * R := by
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam]
      have h1 : lam * ‖u‖ ≤ lam * R := mul_le_mul_of_nonneg_left hu hlam
      calc lam * ‖u‖ * ‖qt - 1‖ ≤ lam * R * 7 :=
            mul_le_mul h1 hqt1 (norm_nonneg _) (by positivity)
        _ = 7 * lam * R := by ring
    exact (norm_exp_sub_one_le_mul_exp _).trans
      (mul_le_mul harg (Real.exp_le_exp.2 harg) (Real.exp_pos _).le (by positivity))
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
    (by norm_num : (0 : ℝ) < 6) hdiff hbd
  have hG_iter : iteratedDeriv m G 0 =
      iteratedDeriv m (fun qt : ℂ => Complex.exp (-((lam : ℂ) * u) * (qt - 1))) 0 := by
    have hsub : G = (fun qt : ℂ => Complex.exp (-((lam : ℂ) * u) * (qt - 1))) - fun _ => (1 : ℂ) :=
      rfl
    have h1 : ContDiffAt ℂ m (fun qt : ℂ => Complex.exp (-((lam : ℂ) * u) * (qt - 1))) 0 := by
      fun_prop
    have h2 : ContDiffAt ℂ m (fun _ : ℂ => (1 : ℂ)) 0 := contDiffAt_const
    have hconst : iteratedDeriv m (fun _ : ℂ => (1 : ℂ)) 0 = 0 := by
      cases m with
      | zero => omega
      | succ k => rw [iteratedDeriv_succ']; simp
    rw [hsub, iteratedDeriv_sub h1 h2, hconst, sub_zero]
  rw [← taylorCoeff0_airyLinJetCoeff lam u m, ← hG_iter, norm_div]
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [Complex.norm_natCast, div_le_iff₀ hfac]
  calc ‖iteratedDeriv m G 0‖
      ≤ m.factorial * ((7 * lam * R) * Real.exp (7 * lam * R)) / (6 : ℝ) ^ m := hC
    _ = (6 : ℝ)⁻¹ ^ m * (7 * lam * R) * Real.exp (7 * lam * R) * m.factorial := by
        rw [inv_pow]; field_simp

/-- Linear-jet spin-shift comparison (`SPINZ_PARTL_PLAN.md` §9):
for `r = j + m`, since `λ_r - λ_j = m ε`,
`‖p_{j, m}(u) - p_{r, m}(u)‖ ≤ 6^{-m} (7 m ε R) exp(7 m ε R + 7 λ_r R)`. -/
lemma norm_airyLinJetCoeff_sub_le {a R : ℝ} (ha : 0 < a) (j m : ℕ) {u : ℂ} (hu : ‖u‖ ≤ R) :
    ‖airyLinJetCoeff (airyLambda a j) u m - airyLinJetCoeff (airyLambda a (j + m)) u m‖ ≤
      (6 : ℝ)⁻¹ ^ m * (7 * (m : ℝ) * airyEps a * R) *
        Real.exp (7 * (m : ℝ) * airyEps a * R + 7 * airyLambda a (j + m) * R) := by
  have hR0 : 0 ≤ R := (norm_nonneg u).trans hu
  have hε0 : 0 < airyEps a := airyEps_pos ha
  have hlam_r : 0 ≤ airyLambda a (j + m) := airyLambda_nonneg ha (j + m)
  set F : ℂ → ℂ := fun qt =>
    Complex.exp (-((airyLambda a j : ℝ) : ℂ) * u * (qt - 1)) -
      Complex.exp (-((airyLambda a (j + m) : ℝ) : ℂ) * u * (qt - 1))
  have hdiff : DiffContOnCl ℂ F (ball (0 : ℂ) 6) := by
    have hd : Differentiable ℂ F := by dsimp only [F]; fun_prop
    exact hd.differentiableOn.diffContOnCl_ball le_rfl
  have hbd : ∀ qt ∈ sphere (0 : ℂ) 6,
      ‖F qt‖ ≤ (7 * (m : ℝ) * airyEps a * R) *
        Real.exp (7 * (m : ℝ) * airyEps a * R + 7 * airyLambda a (j + m) * R) := by
    intro qt hqt
    have hqtn : ‖qt‖ = 6 := by simpa using hqt
    have hqt1 : ‖qt - 1‖ ≤ 7 := by
      have := norm_sub_le qt 1; rw [norm_one] at this; linarith
    have hdiff_exp :
        -((airyLambda a j : ℝ) : ℂ) * u * (qt - 1) -
          (-((airyLambda a (j + m) : ℝ) : ℂ) * u * (qt - 1)) =
          (((m : ℝ) * airyEps a : ℝ) : ℂ) * u * (qt - 1) := by
      unfold airyLambda; push_cast; ring
    have hdn : ‖-((airyLambda a j : ℝ) : ℂ) * u * (qt - 1) -
        (-((airyLambda a (j + m) : ℝ) : ℂ) * u * (qt - 1))‖ ≤
        7 * (m : ℝ) * airyEps a * R := by
      rw [hdiff_exp, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hε0.le)]
      have h1 : (m : ℝ) * airyEps a * ‖u‖ ≤ (m : ℝ) * airyEps a * R :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      calc (m : ℝ) * airyEps a * ‖u‖ * ‖qt - 1‖
          ≤ ((m : ℝ) * airyEps a * R) * 7 := mul_le_mul h1 hqt1 (norm_nonneg _) (by positivity)
        _ = 7 * (m : ℝ) * airyEps a * R := by ring
    have hzre : (-((airyLambda a (j + m) : ℝ) : ℂ) * u * (qt - 1)).re ≤
        7 * airyLambda a (j + m) * R := by
      calc (-((airyLambda a (j + m) : ℝ) : ℂ) * u * (qt - 1)).re
          ≤ ‖-((airyLambda a (j + m) : ℝ) : ℂ) * u * (qt - 1)‖ := Complex.re_le_norm _
        _ = airyLambda a (j + m) * ‖u‖ * ‖qt - 1‖ := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlam_r]
        _ ≤ airyLambda a (j + m) * R * 7 := by
            have h1 := mul_le_mul_of_nonneg_left hu hlam_r
            exact mul_le_mul h1 hqt1 (norm_nonneg _) (by positivity)
        _ = 7 * airyLambda a (j + m) * R := by ring
    exact (norm_cexp_sub_cexp_le _ _).trans
      (mul_le_mul hdn (Real.exp_le_exp.2 (add_le_add hdn hzre)) (Real.exp_pos _).le (by positivity))
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
    (by norm_num : (0 : ℝ) < 6) hdiff hbd
  have hF_iter : iteratedDeriv m F 0 / (m.factorial : ℂ) =
      airyLinJetCoeff (airyLambda a j) u m - airyLinJetCoeff (airyLambda a (j + m)) u m := by
    have h1 : ContDiffAt ℂ m (fun qt : ℂ => Complex.exp (-((airyLambda a j : ℝ) : ℂ) * u * (qt - 1))) 0 := by
      fun_prop
    have h2 : ContDiffAt ℂ m (fun qt : ℂ => Complex.exp (-((airyLambda a (j + m) : ℝ) : ℂ) * u * (qt - 1))) 0 := by
      fun_prop
    have hF_eq : F = (fun qt : ℂ => Complex.exp (-((airyLambda a j : ℝ) : ℂ) * u * (qt - 1))) -
        (fun qt : ℂ => Complex.exp (-((airyLambda a (j + m) : ℝ) : ℂ) * u * (qt - 1))) := rfl
    rw [hF_eq, iteratedDeriv_sub h1 h2, sub_div]
    have ht1 := taylorCoeff0_airyLinJetCoeff (airyLambda a j) u m
    have ht2 := taylorCoeff0_airyLinJetCoeff (airyLambda a (j + m)) u m
    simp only [neg_mul] at ht1 ht2 ⊢
    rw [ht1, ht2]
  rw [← hF_iter, norm_div]
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [Complex.norm_natCast, div_le_iff₀ hfac]
  calc ‖iteratedDeriv m F 0‖
      ≤ m.factorial * ((7 * (m : ℝ) * airyEps a * R) *
          Real.exp (7 * (m : ℝ) * airyEps a * R + 7 * airyLambda a (j + m) * R)) / (6 : ℝ) ^ m := hC
    _ = (6 : ℝ)⁻¹ ^ m * (7 * (m : ℝ) * airyEps a * R) *
          Real.exp (7 * (m : ℝ) * airyEps a * R + 7 * airyLambda a (j + m) * R) * m.factorial := by
        rw [inv_pow]; field_simp

/-- Cauchy bound on `‖qt‖ = 6` comparing the exact forward coefficient `c_{j, m}(ζ)` with the
linear-jet coefficient `p_{j, m}(u)` (`SPINZ_PARTL_PLAN.md` §9):
given `‖(p4DataHat ζ).w‖ ≤ 1/2` and `‖airyRem a j ζ u qt‖ ≤ E_rem` on `‖qt‖ = 6`,
`‖c_{j, m}(ζ) - p_{j, m}(u)‖ ≤ 6^{-m} E_rem exp(E_rem + 7 λ_j R)`. -/
lemma norm_airyFwdCoeff_sub_airyLinJetCoeff_le {a R E_rem : ℝ} (ha : 0 < a) (hE : 0 ≤ E_rem)
    (j : ℕ) {ζ u : ℂ} (hu : ‖u‖ ≤ R) (hw : ‖(p4DataHat ζ).w‖ ≤ 1 / 2)
    (hrem : ∀ qt : ℂ, ‖qt‖ = 6 → ‖airyRem a j ζ u qt‖ ≤ E_rem) (m : ℕ) :
    ‖airyFwdCoeff a j ζ m - airyLinJetCoeff (airyLambda a j) u m‖ ≤
      (6 : ℝ)⁻¹ ^ m * E_rem * Real.exp (E_rem + 7 * airyLambda a j * R) := by
  have hlam : 0 ≤ airyLambda a j := airyLambda_nonneg ha j
  set Δ : ℝ := (j : ℝ) / (2 * a)
  set F1 : ℂ → ℂ := fun qt =>
    Complex.exp (((a * Δ : ℝ) : ℂ) * ((p4DataHat ζ).P ((q0 : ℂ) * qt) - (p4DataHat ζ).h))
  set F2 : ℂ → ℂ := fun qt => Complex.exp (-((airyLambda a j : ℝ) : ℂ) * u * (qt - 1))
  set D : ℂ → ℂ := fun qt => F1 qt - F2 qt
  have hPdiff : DifferentiableOn ℂ (fun qt => (p4DataHat ζ).P ((q0 : ℂ) * qt)) (ball 0 7) := by
    intro qt hqt
    rw [mem_ball_zero_iff] at hqt
    have hwq : ‖(p4DataHat ζ).w * ((q0 : ℂ) * qt)‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q0_pos]
      have h1 : q0 * ‖qt‖ < 7 * q0 := by linarith [mul_lt_mul_of_pos_left hqt q0_pos]
      have h2 : 7 * q0 ≤ 7 / 4 := by linarith [six_mul_q0_le]
      nlinarith [norm_nonneg (p4DataHat ζ).w, norm_nonneg qt, q0_pos]
    exact (((p4DataHat ζ).differentiableAt_P hwq).comp qt
      ((differentiableAt_const _).mul differentiableAt_id)).differentiableWithinAt
  have hF1_diff : DifferentiableOn ℂ F1 (ball 0 7) :=
    (((differentiableOn_const _).mul (hPdiff.sub (differentiableOn_const _))).cexp)
  have hF2_diff : Differentiable ℂ F2 := by dsimp only [F2]; fun_prop
  have hD_diff : DiffContOnCl ℂ D (ball (0 : ℂ) 6) := by
    have hsub : closedBall (0 : ℂ) 6 ⊆ ball (0 : ℂ) 7 := closedBall_subset_ball (by norm_num)
    exact ((hF1_diff.mono hsub).sub hF2_diff.differentiableOn).diffContOnCl_ball le_rfl
  have hD_bd : ∀ qt ∈ sphere (0 : ℂ) 6,
      ‖D qt‖ ≤ E_rem * Real.exp (E_rem + 7 * airyLambda a j * R) := by
    intro qt hqt
    have hqtn : ‖qt‖ = 6 := by simpa using hqt
    have hqt1 : ‖qt - 1‖ ≤ 7 := by
      have := norm_sub_le qt 1; rw [norm_one] at this; linarith
    have hsub_exp :
        ((a * Δ : ℝ) : ℂ) * ((p4DataHat ζ).P ((q0 : ℂ) * qt) - (p4DataHat ζ).h) -
          (-((airyLambda a j : ℝ) : ℂ) * u * (qt - 1)) =
        airyRem a j ζ u qt := by
      unfold airyRem; ring
    have hdn : ‖((a * Δ : ℝ) : ℂ) * ((p4DataHat ζ).P ((q0 : ℂ) * qt) - (p4DataHat ζ).h) -
        (-((airyLambda a j : ℝ) : ℂ) * u * (qt - 1))‖ ≤ E_rem := by
      rw [hsub_exp]; exact hrem qt hqtn
    have hzre : (-((airyLambda a j : ℝ) : ℂ) * u * (qt - 1)).re ≤ 7 * airyLambda a j * R := by
      have hR0 : 0 ≤ R := (norm_nonneg u).trans hu
      calc (-((airyLambda a j : ℝ) : ℂ) * u * (qt - 1)).re
          ≤ ‖-((airyLambda a j : ℝ) : ℂ) * u * (qt - 1)‖ := Complex.re_le_norm _
        _ = airyLambda a j * ‖u‖ * ‖qt - 1‖ := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlam]
        _ ≤ airyLambda a j * R * 7 := by
            have h1 := mul_le_mul_of_nonneg_left hu hlam
            exact mul_le_mul h1 hqt1 (norm_nonneg _) (by positivity)
        _ = 7 * airyLambda a j * R := by ring
    exact (norm_cexp_sub_cexp_le _ _).trans
      (mul_le_mul hdn (Real.exp_le_exp.2 (add_le_add hdn hzre)) (Real.exp_pos _).le hE)
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
    (by norm_num : (0 : ℝ) < 6) hD_diff hD_bd
  have hD_iter : iteratedDeriv m D 0 / (m.factorial : ℂ) =
      airyFwdCoeff a j ζ m - airyLinJetCoeff (airyLambda a j) u m := by
    have h1 : ContDiffAt ℂ m F1 0 :=
      (hF1_diff.contDiffOn isOpen_ball).contDiffAt (Metric.ball_mem_nhds 0 (by norm_num))
    have h2 : ContDiffAt ℂ m F2 0 := hF2_diff.contDiff.contDiffAt
    have hD_eq : D = F1 - F2 := rfl
    rw [hD_eq, iteratedDeriv_sub h1 h2, sub_div]
    have ht1 : iteratedDeriv m F1 0 / (m.factorial : ℂ) = airyFwdCoeff a j ζ m :=
      taylorCoeff0_airyFwdCoeff (a := a) (j := j) hw m
    have ht2 : iteratedDeriv m F2 0 / (m.factorial : ℂ) = airyLinJetCoeff (airyLambda a j) u m := by
      have hF2_eq : F2 = fun qt : ℂ => Complex.exp (-(((airyLambda a j : ℝ) : ℂ) * u) * (qt - 1)) := by
        funext qt; dsimp only [F2]; congr 1; ring
      rw [hF2_eq]
      exact taylorCoeff0_airyLinJetCoeff (airyLambda a j) u m
    rw [ht1, ht2]
  rw [← hD_iter, norm_div]
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [Complex.norm_natCast, div_le_iff₀ hfac]
  calc ‖iteratedDeriv m D 0‖
      ≤ m.factorial * (E_rem * Real.exp (E_rem + 7 * airyLambda a j * R)) / (6 : ℝ) ^ m := hC
    _ = (6 : ℝ)⁻¹ ^ m * E_rem * Real.exp (E_rem + 7 * airyLambda a j * R) * m.factorial := by
        rw [inv_pow]; field_simp

/-- Elementary frozen-column bracket bound (`SPINZ_PARTL_PLAN.md` §9, `spinnotes:L7`(5) lines
1226–1246): for every receiving row `r ≥ 1`, using `∑' m, p_{r, m}(u) = 1` directly. -/
lemma frozen_column_bracket_le {C1 a R Lθ : ℝ} (ha : 0 < a) (hJ : 1 ≤ airyJMax C1 a)
    (hR0 : 0 ≤ R) {θ : ℝ → ℝ} (hθ01 : ∀ x : ℝ, 0 ≤ x → 0 ≤ θ x ∧ θ x ≤ 1)
    (hθlip : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |θ x - θ y| ≤ Lθ * |x - y|)
    {r K : ℕ} (hr : 1 ≤ r) {u : ℂ} (hu : ‖u‖ ≤ R) :
    let g : ℕ → ℝ := fun j => airyChi C1 a j * θ (airyLambda a j)
    ‖(∑ m ∈ Finset.range (min r K + 1),
        ((airyW (r - m) * g (r - m) : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m) -
      ((airyW r * g r : ℝ) : ℂ)‖ ≤
      ((airyJMax C1 a : ℝ)⁻¹ + Lθ * airyEps a + 14 * airyEps a * R + (6 : ℝ)⁻¹ ^ K) *
        Real.exp (7 * airyLambda a r * R) := by
  intro g
  have hr_pos : 0 < r := hr
  have hwr : airyW r = 1 := airyW_of_pos hr_pos
  have hgr0 : 0 ≤ g r := mul_nonneg (airyChi_nonneg C1 a r) (hθ01 _ (airyLambda_nonneg ha r)).1
  have hgr1 : g r ≤ 1 := by
    have hc := airyChi_le_one C1 a r
    have ht := (hθ01 _ (airyLambda_nonneg ha r)).2
    have htn := (hθ01 _ (airyLambda_nonneg ha r)).1
    have hcn := airyChi_nonneg C1 a r
    dsimp only [g]; nlinarith
  have hlam_r : 0 ≤ airyLambda a r := airyLambda_nonneg ha r
  have hε0 : 0 < airyEps a := airyEps_pos ha
  set M : ℕ := min r K
  -- Split `1 = ∑_{m ≤ M} p_{r, m} + ∑'_{k} p_{r, M + 1 + k}`
  have hsum_one := airyLinJetCoeff_hasSum_one (airyLambda a r) u
  have hsplit_one :
      (1 : ℂ) = (∑ m ∈ Finset.range (M + 1), airyLinJetCoeff (airyLambda a r) u m) +
        ∑' k : ℕ, airyLinJetCoeff (airyLambda a r) u (M + 1 + k) := by
    rw [← hsum_one.tsum_eq]
    have hsp := (hsum_one.summable.sum_add_tsum_nat_add (M + 1)).symm
    convert hsp using 2
    exact tsum_congr fun k => by rw [Nat.add_comm]
  -- Rewrite the bracket as taper step + half-weight at `m = r` - missing tail `m > M`
  have hbracket :
      (∑ m ∈ Finset.range (M + 1),
          ((airyW (r - m) * g (r - m) : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m) -
        ((airyW r * g r : ℝ) : ℂ) =
      (∑ m ∈ Finset.range (M + 1),
          ((airyW (r - m) * (g (r - m) - g r) : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m) +
      (∑ m ∈ Finset.range (M + 1),
          (((airyW (r - m) - 1) * g r : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m) -
      ((g r : ℝ) : ℂ) * ∑' k : ℕ, airyLinJetCoeff (airyLambda a r) u (M + 1 + k) := by
    rw [hwr, one_mul]
    have hgr_eq : ((g r : ℝ) : ℂ) =
        (∑ m ∈ Finset.range (M + 1), ((g r : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m) +
          ((g r : ℝ) : ℂ) * ∑' k : ℕ, airyLinJetCoeff (airyLambda a r) u (M + 1 + k) := by
      conv_lhs => rw [← mul_one ((g r : ℝ) : ℂ), hsplit_one]
      rw [mul_add, Finset.mul_sum]
    conv_lhs => rw [hgr_eq]
    rw [← sub_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast; ring
  rw [hbracket]
  -- Bound Part 1: taper step `≤ (J_max⁻¹ + L_θ ε) exp(7 λ_r R)`
  have hpart1 :
      ‖∑ m ∈ Finset.range (M + 1),
          ((airyW (r - m) * (g (r - m) - g r) : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m‖ ≤
        ((airyJMax C1 a : ℝ)⁻¹ + Lθ * airyEps a) * Real.exp (7 * airyLambda a r * R) := by
    have hstep_nn : 0 ≤ (airyJMax C1 a : ℝ)⁻¹ + Lθ * airyEps a := by
      have h1 := airyChi_mul_theta_step (C1 := C1) ha hJ hθ01 hθlip (r := r) (m := 1) hr
      have h2 : (0 : ℝ) ≤ (1 : ℕ) * ((airyJMax C1 a : ℝ)⁻¹ + Lθ * airyEps a) :=
        (abs_nonneg _).trans h1
      simpa using h2
    calc ‖∑ m ∈ Finset.range (M + 1),
            ((airyW (r - m) * (g (r - m) - g r) : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m‖
        ≤ ∑ m ∈ Finset.range (M + 1),
            ‖((airyW (r - m) * (g (r - m) - g r) : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (M + 1),
            ((m : ℝ) * ((airyJMax C1 a : ℝ)⁻¹ + Lθ * airyEps a)) *
              ((6 : ℝ)⁻¹ ^ m * Real.exp (7 * airyLambda a r * R)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hmr : m ≤ r := hmM.trans (min_le_left r K)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (airyW_nonneg _)]
          have hw1 := airyW_le_one (r - m)
          have hglip := airyChi_mul_theta_step (C1 := C1) ha hJ hθ01 hθlip hmr
          have h1 : airyW (r - m) * |g (r - m) - g r| ≤
              (m : ℝ) * ((airyJMax C1 a : ℝ)⁻¹ + Lθ * airyEps a) := by
            calc airyW (r - m) * |g (r - m) - g r|
                ≤ 1 * ((m : ℝ) * ((airyJMax C1 a : ℝ)⁻¹ + Lθ * airyEps a)) :=
                  mul_le_mul hw1 hglip (abs_nonneg _) zero_le_one
              _ = _ := one_mul _
          exact mul_le_mul h1 (norm_airyLinJetCoeff_le hlam_r hu m) (norm_nonneg _) (by positivity)
      _ = (∑ m ∈ Finset.range (M + 1), (m : ℝ) * (6 : ℝ)⁻¹ ^ m) *
            (((airyJMax C1 a : ℝ)⁻¹ + Lθ * airyEps a) * Real.exp (7 * airyLambda a r * R)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ 1 * (((airyJMax C1 a : ℝ)⁻¹ + Lθ * airyEps a) * Real.exp (7 * airyLambda a r * R)) :=
          mul_le_mul_of_nonneg_right (sum_mul_inv_six_pow_le _) (by positivity)
      _ = ((airyJMax C1 a : ℝ)⁻¹ + Lθ * airyEps a) * Real.exp (7 * airyLambda a r * R) := one_mul _
  -- Bound Part 2: half-weight at `m = r` `≤ 7 ε R exp(7 λ_r R)`
  have hpart2 :
      ‖∑ m ∈ Finset.range (M + 1),
          (((airyW (r - m) - 1) * g r : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m‖ ≤
        (7 * airyEps a * R) * Real.exp (7 * airyLambda a r * R) := by
    calc ‖∑ m ∈ Finset.range (M + 1),
            (((airyW (r - m) - 1) * g r : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m‖
        ≤ ∑ m ∈ Finset.range (M + 1),
            ‖(((airyW (r - m) - 1) * g r : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (M + 1),
            if m = r then (7 * airyEps a * R) * Real.exp (7 * airyLambda a r * R) else 0 := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hmr : m ≤ r := hmM.trans (min_le_left r K)
          by_cases hmeq : m = r
          · subst hmeq
            simp only [↓reduceIte, Nat.sub_self, airyW_zero]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have hhalf : |(1 / 2 - 1 : ℝ)| * |g m| ≤ 1 := by
              rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, abs_neg,
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hgr0]
              linarith
            have hpm := norm_airyLinJetCoeff_pos_le hlam_r hu hr
            have hm6 : (m : ℝ) * (6 : ℝ)⁻¹ ^ m ≤ 1 := by
              have h1 := sum_mul_inv_six_pow_le (m + 1)
              have h2 : (m : ℝ) * (6 : ℝ)⁻¹ ^ m ≤
                  ∑ k ∈ Finset.range (m + 1), (k : ℝ) * (6 : ℝ)⁻¹ ^ k :=
                Finset.single_le_sum (f := fun k : ℕ => (k : ℝ) * (6 : ℝ)⁻¹ ^ k)
                  (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
              linarith
            calc |(1 / 2 - 1 : ℝ)| * |g m| * ‖airyLinJetCoeff (airyLambda a m) u m‖
                ≤ 1 * ((6 : ℝ)⁻¹ ^ m * (7 * airyLambda a m * R) * Real.exp (7 * airyLambda a m * R)) :=
                  mul_le_mul hhalf hpm (norm_nonneg _) zero_le_one
              _ = ((m : ℝ) * (6 : ℝ)⁻¹ ^ m) * ((7 * airyEps a * R) * Real.exp (7 * airyLambda a m * R)) := by
                  unfold airyLambda; ring
              _ ≤ 1 * ((7 * airyEps a * R) * Real.exp (7 * airyLambda a m * R)) :=
                  mul_le_mul_of_nonneg_right hm6 (by positivity)
              _ = (7 * airyEps a * R) * Real.exp (7 * airyLambda a m * R) := one_mul _
          · simp only [hmeq, ↓reduceIte]
            have hpos : 0 < r - m := by omega
            rw [airyW_of_pos hpos, sub_self, zero_mul, Complex.ofReal_zero, zero_mul, norm_zero]
      _ ≤ (7 * airyEps a * R) * Real.exp (7 * airyLambda a r * R) := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · positivity
  -- Bound Part 3: missing tail `m > M = min r K` `≤ (7 ε R + 6^{-K}) exp(7 λ_r R)`
  have hpart3 :
      ‖((g r : ℝ) : ℂ) * ∑' k : ℕ, airyLinJetCoeff (airyLambda a r) u (M + 1 + k)‖ ≤
        (7 * airyEps a * R + (6 : ℝ)⁻¹ ^ K) * Real.exp (7 * airyLambda a r * R) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hgr0]
    have htail_sum : Summable (fun k : ℕ => ‖airyLinJetCoeff (airyLambda a r) u (M + 1 + k)‖) :=
      (summable_norm_airyLinJetCoeff (airyLambda a r) u).comp_injective
        (fun _ _ h => Nat.add_left_cancel h)
    have htsum_le : ‖∑' k : ℕ, airyLinJetCoeff (airyLambda a r) u (M + 1 + k)‖ ≤
        ∑' k : ℕ, ‖airyLinJetCoeff (airyLambda a r) u (M + 1 + k)‖ :=
      norm_tsum_le_tsum_norm htail_sum
    have htail_bd :
        ∑' k : ℕ, ‖airyLinJetCoeff (airyLambda a r) u (M + 1 + k)‖ ≤
          (7 * airyEps a * R + (6 : ℝ)⁻¹ ^ K) * Real.exp (7 * airyLambda a r * R) := by
      by_cases hrK : r ≤ K
      · -- Subcase `r ≤ K`: `M = r`, so `m = r + 1 + k ≥ r + 1`, hence `1 ≤ m / r` and `λ_r / r = ε`
        have hMr : M = r := min_eq_left hrK
        have hr_pos_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
        have hdom_sum : Summable (fun k : ℕ =>
            ((M + 1 + k : ℕ) : ℝ) * (6 : ℝ)⁻¹ ^ (M + 1 + k) *
              ((7 * airyEps a * R) * Real.exp (7 * airyLambda a r * R))) :=
          (hasSum_mul_inv_six_pow.summable.comp_injective
            (fun _ _ h => Nat.add_left_cancel h)).mul_right _
        have hterm : ∀ k : ℕ,
            ‖airyLinJetCoeff (airyLambda a r) u (M + 1 + k)‖ ≤
              ((M + 1 + k : ℕ) : ℝ) * (6 : ℝ)⁻¹ ^ (M + 1 + k) *
                ((7 * airyEps a * R) * Real.exp (7 * airyLambda a r * R)) := fun k => by
          have hm1 : 1 ≤ M + 1 + k := by omega
          have hm_ge_r : (r : ℝ) ≤ ((M + 1 + k : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ M + 1 + k)
          have h1 := norm_airyLinJetCoeff_pos_le hlam_r hu hm1
          have h2 : airyLambda a r ≤ ((M + 1 + k : ℕ) : ℝ) * airyEps a := by
            unfold airyLambda; exact mul_le_mul_of_nonneg_right hm_ge_r hε0.le
          calc ‖airyLinJetCoeff (airyLambda a r) u (M + 1 + k)‖
              ≤ (6 : ℝ)⁻¹ ^ (M + 1 + k) * (7 * airyLambda a r * R) *
                  Real.exp (7 * airyLambda a r * R) := h1
            _ ≤ (6 : ℝ)⁻¹ ^ (M + 1 + k) * (7 * (((M + 1 + k : ℕ) : ℝ) * airyEps a) * R) *
                  Real.exp (7 * airyLambda a r * R) := by gcongr
            _ = ((M + 1 + k : ℕ) : ℝ) * (6 : ℝ)⁻¹ ^ (M + 1 + k) *
                  ((7 * airyEps a * R) * Real.exp (7 * airyLambda a r * R)) := by ring
        have htail_le1 : ∑' k : ℕ, ((M + 1 + k : ℕ) : ℝ) * (6 : ℝ)⁻¹ ^ (M + 1 + k) ≤ 1 := by
          have hsp := hasSum_mul_inv_six_pow.summable.sum_add_tsum_nat_add (M + 1)
          rw [hasSum_mul_inv_six_pow.tsum_eq] at hsp
          have hhead : 0 ≤ ∑ m ∈ Finset.range (M + 1), (m : ℝ) * (6 : ℝ)⁻¹ ^ m :=
            Finset.sum_nonneg fun m _ => by positivity
          have hts : ∑' k : ℕ, ((M + 1 + k : ℕ) : ℝ) * (6 : ℝ)⁻¹ ^ (M + 1 + k) =
              ∑' k : ℕ, ((k + (M + 1) : ℕ) : ℝ) * (6 : ℝ)⁻¹ ^ (k + (M + 1)) :=
            tsum_congr fun k => by rw [Nat.add_comm]
          rw [hts]; linarith
        calc ∑' k : ℕ, ‖airyLinJetCoeff (airyLambda a r) u (M + 1 + k)‖
            ≤ ∑' k : ℕ, ((M + 1 + k : ℕ) : ℝ) * (6 : ℝ)⁻¹ ^ (M + 1 + k) *
                ((7 * airyEps a * R) * Real.exp (7 * airyLambda a r * R)) :=
              htail_sum.tsum_le_tsum hterm hdom_sum
          _ = (∑' k : ℕ, ((M + 1 + k : ℕ) : ℝ) * (6 : ℝ)⁻¹ ^ (M + 1 + k)) *
                ((7 * airyEps a * R) * Real.exp (7 * airyLambda a r * R)) := tsum_mul_right
          _ ≤ 1 * ((7 * airyEps a * R) * Real.exp (7 * airyLambda a r * R)) :=
              mul_le_mul_of_nonneg_right htail_le1 (by positivity)
          _ = (7 * airyEps a * R) * Real.exp (7 * airyLambda a r * R) := one_mul _
          _ ≤ (7 * airyEps a * R + (6 : ℝ)⁻¹ ^ K) * Real.exp (7 * airyLambda a r * R) := by
              have hnn : 0 ≤ (6 : ℝ)⁻¹ ^ K := by positivity
              nlinarith [Real.exp_pos (7 * airyLambda a r * R)]
      · -- Subcase `K < r`: `M = K`, so geometric tail `∑_{k ≥ 0} 6^{-(K+1+k)} ≤ 6^{-K}`
        have hMK : M = K := min_eq_right (le_of_not_ge hrK)
        obtain ⟨hgeom_sum, hgeom_le⟩ := tsum_inv_six_pow_tail K
        have hdom_sum : Summable (fun k : ℕ =>
            (6 : ℝ)⁻¹ ^ (K + 1 + k) * Real.exp (7 * airyLambda a r * R)) :=
          hgeom_sum.mul_right _
        have hterm : ∀ k : ℕ,
            ‖airyLinJetCoeff (airyLambda a r) u (M + 1 + k)‖ ≤
              (6 : ℝ)⁻¹ ^ (K + 1 + k) * Real.exp (7 * airyLambda a r * R) := fun k => by
          rw [hMK]; exact norm_airyLinJetCoeff_le hlam_r hu (K + 1 + k)
        calc ∑' k : ℕ, ‖airyLinJetCoeff (airyLambda a r) u (M + 1 + k)‖
            ≤ ∑' k : ℕ, (6 : ℝ)⁻¹ ^ (K + 1 + k) * Real.exp (7 * airyLambda a r * R) :=
              htail_sum.tsum_le_tsum hterm hdom_sum
          _ = (∑' k : ℕ, (6 : ℝ)⁻¹ ^ (K + 1 + k)) * Real.exp (7 * airyLambda a r * R) :=
              tsum_mul_right
          _ ≤ (6 : ℝ)⁻¹ ^ K * Real.exp (7 * airyLambda a r * R) :=
              mul_le_mul_of_nonneg_right hgeom_le (Real.exp_pos _).le
          _ ≤ (7 * airyEps a * R + (6 : ℝ)⁻¹ ^ K) * Real.exp (7 * airyLambda a r * R) := by
              have hnn : 0 ≤ 7 * airyEps a * R := by positivity
              nlinarith [Real.exp_pos (7 * airyLambda a r * R)]
    calc g r * ‖∑' k : ℕ, airyLinJetCoeff (airyLambda a r) u (M + 1 + k)‖
        ≤ 1 * ((7 * airyEps a * R + (6 : ℝ)⁻¹ ^ K) * Real.exp (7 * airyLambda a r * R)) :=
          mul_le_mul hgr1 (htsum_le.trans htail_bd) (norm_nonneg _) zero_le_one
      _ = (7 * airyEps a * R + (6 : ℝ)⁻¹ ^ K) * Real.exp (7 * airyLambda a r * R) := one_mul _
  -- Combine Parts 1, 2, 3
  have htri1 := norm_sub_le
    ((∑ m ∈ Finset.range (M + 1),
        ((airyW (r - m) * (g (r - m) - g r) : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m) +
      ∑ m ∈ Finset.range (M + 1),
        (((airyW (r - m) - 1) * g r : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m)
    (((g r : ℝ) : ℂ) * ∑' k : ℕ, airyLinJetCoeff (airyLambda a r) u (M + 1 + k))
  have htri2 := norm_add_le
    (∑ m ∈ Finset.range (M + 1),
      ((airyW (r - m) * (g (r - m) - g r) : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m)
    (∑ m ∈ Finset.range (M + 1),
      (((airyW (r - m) - 1) * g r : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m)
  linarith

/-! ### Section 3: Small-shift transfer and forward truncation (`spinnotes:L7`(5), lines 1184–1206) -/

/-- Cauchy derivative + convex mean-value bound for the holomorphic shifted row `\widetilde H_r`:
if `‖\widetilde H_r‖ ≤ M` on `closedBall 0 (R + 1)`, then for `‖u‖ ≤ R` and `0 ≤ d ≤ 1/2`,
`‖\widetilde H_r(u - d) - \widetilde H_r(u)‖ ≤ 2 M d`. -/
lemma airyHShifted_shift_deriv_diff_le {a R M d : ℝ} (ha : 2 ≤ a) {N μ r : ℕ} (hN1 : 1 ≤ N)
    (hΔ : (r : ℝ) / (2 * a) ≤ xiStar ^ 2 / 2) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (hS : a ^ (-(2 / 3 : ℝ)) * (R + 1) ≤ airyChartRho0)
    (_hM0 : 0 ≤ M) (hM : ∀ w : ℂ, ‖w‖ ≤ R + 1 → ‖airyHShifted a Φ N μ r 0 w‖ ≤ M)
    {u : ℂ} (hu : ‖u‖ ≤ R) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 2) :
    ‖airyHShifted a Φ N μ r 0 (u - (d : ℂ)) - airyHShifted a Φ N μ r 0 u‖ ≤ 2 * M * d := by
  have hR0 : 0 ≤ R := (norm_nonneg u).trans hu
  have hdiff : DifferentiableOn ℂ (airyHShifted a Φ N μ r 0) (closedBall (0 : ℂ) (R + 1)) :=
    airyHShifted_differentiableOn_closedBall ha hN1 hΔ hΦ hS
  have hdiff_on : ∀ w ∈ closedBall (0 : ℂ) (R + 1 / 2),
      DifferentiableAt ℂ (airyHShifted a Φ N μ r 0) w := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw
    have hmem : closedBall (0 : ℂ) (R + 1) ∈ 𝓝 w :=
      Metric.closedBall_mem_nhds_of_mem (by rw [mem_ball_zero_iff]; linarith)
    exact hdiff.differentiableAt hmem
  have hderiv_bd : ∀ w ∈ closedBall (0 : ℂ) (R + 1 / 2),
      ‖deriv (airyHShifted a Φ N μ r 0) w‖ ≤ 2 * M := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw
    have hsub : closedBall w (1 / 2) ⊆ closedBall (0 : ℂ) (R + 1) := fun z hz => by
      rw [mem_closedBall_zero_iff]
      rw [mem_closedBall, dist_eq_norm] at hz
      have htri := norm_add_le (z - w) w
      rw [sub_add_cancel] at htri
      linarith
    have hdc : DiffContOnCl ℂ (airyHShifted a Φ N μ r 0) (ball w (1 / 2)) :=
      (hdiff.mono hsub).diffContOnCl_ball le_rfl
    have hsph : ∀ z ∈ sphere w (1 / 2), ‖airyHShifted a Φ N μ r 0 z‖ ≤ M := fun z hz =>
      hM z (by have := hsub (sphere_subset_closedBall hz); rwa [mem_closedBall_zero_iff] at this)
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 2) hdc hsph
    linarith
  have hu_mem : u ∈ closedBall (0 : ℂ) (R + 1 / 2) := by
    rw [mem_closedBall_zero_iff]; linarith
  have hud_mem : u - (d : ℂ) ∈ closedBall (0 : ℂ) (R + 1 / 2) := by
    rw [mem_closedBall_zero_iff]
    have htri := norm_sub_le u (d : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hd0] at htri
    linarith
  have hmvt := (convex_closedBall (0 : ℂ) (R + 1 / 2)).norm_image_sub_le_of_norm_deriv_le
    hdiff_on hderiv_bd hu_mem hud_mem
  have hdist : ‖(u - (d : ℂ)) - u‖ = d := by
    rw [sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg hd0]
  rwa [hdist] at hmvt

private lemma log_le_rpow_div_avg {a α : ℝ} (ha : 1 ≤ a) (hα : 0 < α) :
    Real.log a ≤ a ^ α / α := by
  have ha0 : 0 < a := by linarith
  have h1 : α * Real.log a ≤ a ^ α - 1 := by
    rw [Real.rpow_def_of_pos ha0, mul_comm (Real.log a) α]
    linarith [Real.add_one_le_exp (α * Real.log a)]
  rw [le_div_iff₀ hα]
  linarith

private lemma rpow_inv_nat_ge_of_pow_le {a B : ℝ} {n : ℕ} (hB : 0 ≤ B) (hn : 0 < n)
    (ha : B ^ n ≤ a) : B ≤ a ^ ((n : ℝ)⁻¹) := by
  have h1 : (B ^ n) ^ ((n : ℝ)⁻¹) = B := by
    rw [← Real.rpow_natCast B n, ← Real.rpow_mul hB,
      mul_inv_cancel₀ (by exact_mod_cast hn.ne'), Real.rpow_one]
  rw [← h1]
  exact Real.rpow_le_rpow (pow_nonneg hB n) ha (by positivity)

private lemma rpow_three_halves_add_one_le {R : ℝ} (hR1 : 1 ≤ R) :
    (R + 1) ^ (3 / 2 : ℝ) ≤ 3 * R ^ (3 / 2 : ℝ) := by
  have hR0 : 0 ≤ R := by linarith only [hR1]
  have h2R : R + 1 ≤ 2 * R := by linarith only [hR1]
  have hpow := Real.rpow_le_rpow (by linarith only [hR1]) h2R (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [Real.mul_rpow (by norm_num) hR0] at hpow
  have h232 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
    have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith only [hsq, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
  exact hpow.trans (mul_le_mul_of_nonneg_right h232 (Real.rpow_nonneg hR0 _))

/-- **Small-shift transfer bound (`spinnotes:L7`(5), line 1188):**
uniformly for `C_* ≥ C_{*0}`, `a ≥ a₀`, `6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`,
`j ≤ J_1 = 2 J_max`, `m ≤ K_n`, `Φ ∈ SpinTestClass a`, `1 ≤ R ≤ (log a)^{2/3}`, and `‖u‖ ≤ R`:
1. `‖q_0^{-m} \widetilde H_{j, m}(u) - \widetilde H_{j + m}(u)‖ ≤ C m a^{-1/3} (1 + λ_{j+m}) D_{j+m} exp(C R^{3/2} - c λ_{j+m}² √R)`,
2. `‖q_0^{-m} \widetilde H_{j, m}(u)‖ ≤ C D_{j+m} exp(C R^{3/2} - c λ_{j+m}² √R)`. -/
theorem spinZ_L7_shifted_row_diff (E_enc : SpinZEnclosures) {C1 : ℝ} (hC1 : 0 < C1) :
    ∃ Cstar₀ : ℝ, 0 < Cstar₀ ∧
      ∀ {Cstar : ℝ}, Cstar₀ ≤ Cstar →
        ∃ a₀ C c : ℝ, 100 ≤ a₀ ∧ 0 < C ∧ 0 < c ∧
          ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ j m : ℕ},
            6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
            j ≤ 2 * airyJMax C1 a → m ≤ airyKn Cstar a →
          ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
          ∀ {R : ℝ}, 1 ≤ R → R ≤ (Real.log a) ^ (2 / 3 : ℝ) →
          ∀ {u : ℂ}, ‖u‖ ≤ R →
            ‖((q0 : ℂ)⁻¹ ^ m) * airyHShifted a Φ N μ j m u -
                airyHShifted a Φ N μ (j + m) 0 u‖ ≤
              C * (m : ℝ) * a ^ (-(1 / 3 : ℝ)) * (1 + airyLambda a (j + m)) *
                airyD a Φ N μ Cstar (j + m) *
                Real.exp (C * R ^ (3 / 2 : ℝ) - c * airyLambda a (j + m) ^ 2 * √R) ∧
            ‖((q0 : ℂ)⁻¹ ^ m) * airyHShifted a Φ N μ j m u‖ ≤
              C * airyD a Φ N μ Cstar (j + m) *
                Real.exp (C * R ^ (3 / 2 : ℝ) - c * airyLambda a (j + m) ^ 2 * √R) := by
  obtain ⟨Cstar₀, hCstar₀, hDamp⟩ :=
    spinZ_L7_damped_inverse E_enc (by norm_num : (0 : ℝ) < 4) hC1
  obtain ⟨Crat, hCrat, hRat⟩ := spinZ_L7_chart_ratio_disc
  obtain ⟨a_j2, CJ, _, hCJ, hJ2⟩ := airyJ2_div_two_a_le hC1 one_pos
  have hξ := xiStar_pos
  have hscC := airyScaleConst_pos
  have hαC := airyAlphaConst_pos
  have hcg := cg_pos
  have hrho0 := airyChartRho0_pos
  have hcStar := cStar_pos
  refine ⟨Cstar₀, hCstar₀, ?_⟩
  intro Cstar hCstar
  have hCstar_pos : 0 < Cstar := hCstar₀.trans_le hCstar
  obtain ⟨a_inv, C_inv, c_inv, ha_inv100, hC_inv, hc_inv, hDamp_bd⟩ := hDamp hCstar
  -- Thresholds for `a ≥ a₀`
  set K_d : ℝ := 2 * (6 * Cstar + 1) / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ))
  set K_rat : ℝ := (12 * Cstar + 1) * Crat * (2 * CJ + 4)
  set a_1 : ℝ := max (max a_inv a_j2) (max (Real.exp 1) (Cstar ^ 6))
  set a_2 : ℝ := max ((16 * CJ / xiStar ^ 2) ^ 6) ((32 * airyScaleConst / xiStar ^ 2) ^ 3)
  set a_3 : ℝ := max ((8 / airyChartRho0) ^ 3) (max (K_d ^ 6) ((K_rat + 4) ^ 12))
  set a₀ : ℝ := max a_1 (max a_2 a_3)
  have ha₀100 : 100 ≤ a₀ :=
    ha_inv100.trans ((le_max_left a_inv a_j2).trans ((le_max_left _ _).trans (le_max_left _ _)))
  set C_rat_fac : ℝ := 2 * Crat * max ((cg * airyAlphaConst)⁻¹) 1
  set C_shift_fac : ℝ := 2 / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ))
  set C_pre : ℝ := max ((C_rat_fac + C_shift_fac) * C_inv) (3 * C_inv)
  set C : ℝ := max C_pre (3 * C_inv)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right C_pre (3 * C_inv))
  refine ⟨a₀, C, c_inv, ha₀100, hC_pos, hc_inv, ?_⟩
  intro a ha N μ j m hN hN1 hμ hNμ hj hm Φ hΦ R hR1 hR_log u hu
  have ha_inv : a_inv ≤ a :=
    ((le_max_left a_inv a_j2).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ha
  have ha_j2 : a_j2 ≤ a :=
    ((le_max_right a_inv a_j2).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ha
  have hae : Real.exp 1 ≤ a :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ha
  have haC6 : Cstar ^ 6 ≤ a :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ha
  have ha_Δ : (16 * CJ / xiStar ^ 2) ^ 6 ≤ a :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans ha
  have ha_sc : (32 * airyScaleConst / xiStar ^ 2) ^ 3 ≤ a :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans ha
  have ha_rho : (8 / airyChartRho0) ^ 3 ≤ a :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha
  have ha_kd : K_d ^ 6 ≤ a :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans ha
  have ha_krat : (K_rat + 4) ^ 12 ≤ a :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans ha
  have ha100 : 100 ≤ a := ha₀100.trans ha
  have ha_ge1 : 1 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have hlog1 : 1 ≤ Real.log a := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) hae
  have hlog0 : 0 ≤ Real.log a := by linarith
  -- Elementary log-vs-power bounds
  have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
    have := log_le_rpow_div_avg ha_ge1 (by norm_num : (0 : ℝ) < 1 / 2); linarith
  have hlog_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
    norm_num at h1
    have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hlog_23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 4 * a ^ (1 / 3 : ℝ) := by
    have hsq : (Real.log a) ^ (2 / 3 : ℝ) = ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0]; norm_num
    rw [hsq]
    have hsq2 : (2 * a ^ (1 / 6 : ℝ)) ^ 2 = 4 * a ^ (1 / 3 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]; norm_num
    rw [← hsq2]; exact pow_le_pow_left₀ (by positivity) hlog_13 2
  have hlog_16 : Real.log a ≤ 6 * a ^ (1 / 6 : ℝ) := by
    have := log_le_rpow_div_avg ha_ge1 (by norm_num : (0 : ℝ) < 1 / 6); linarith
  have hlog_112 : Real.log a ≤ 12 * a ^ (1 / 12 : ℝ) := by
    have := log_le_rpow_div_avg ha_ge1 (by norm_num : (0 : ℝ) < 1 / 12); linarith
  -- Index bounds: `r = j + m ≤ J_1 + K_n ≤ J_2(C1, 1, a)`
  set r : ℕ := j + m
  have hr_J1K : r ≤ 2 * airyJMax C1 a + airyKn Cstar a := Nat.add_le_add hj hm
  have hr_J2 : r ≤ airyJ2 C1 1 a := hr_J1K.trans (airyJ1Kn_le_airyJ2_one hCstar_pos ha_ge1 haC6)
  set Δr : ℝ := (r : ℝ) / (2 * a)
  have hΔr_bd : Δr ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hJ2 ha_j2 hr_J2
  have hΔr_16 : Δr ≤ 2 * CJ * a ^ (-(1 / 6 : ℝ)) := by
    have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    calc Δr ≤ CJ * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by linarith
      _ ≤ CJ * (a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_13 (by positivity)) hCJ.le
      _ = 2 * CJ * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
      _ = 2 * CJ * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
  have hΔr_xi8 : Δr ≤ xiStar ^ 2 / 8 := by
    have hbase : 16 * CJ / xiStar ^ 2 ≤ a ^ (1 / 6 : ℝ) := by
      rw [one_div]
      exact rpow_inv_nat_ge_of_pow_le (n := 6) (by positivity) (by norm_num) ha_Δ
    rw [div_le_iff₀ (sq_pos_of_pos hξ)] at hbase
    have h2 : 2 * CJ * a ^ (-(1 / 6 : ℝ)) ≤ xiStar ^ 2 / 8 := by
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith only [hbase]
    exact hΔr_16.trans h2
  have hΔr_xi2 : Δr ≤ xiStar ^ 2 / 2 := by nlinarith only [hΔr_xi8, sq_nonneg xiStar]
  have hΔr_2xi : Δr ≤ 2 * xiStar ^ 2 := by nlinarith only [hΔr_xi8, sq_nonneg xiStar]
  -- Disc radius bounds: `R + 1 ≤ 2 (log a)^{2/3}`, `a^{-2/3} (R + 1) ≤ airyChartRho0`, etc.
  have hlog23_ge1 : (1 : ℝ) ≤ (Real.log a) ^ (2 / 3 : ℝ) := Real.one_le_rpow hlog1 (by norm_num)
  have hR1_le : R + 1 ≤ (4 / 2 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) := by linarith only [hR_log, hlog23_ge1]
  have hR1_ge1 : 1 ≤ R + 1 := by linarith only [hR1]
  have ha_23_R1 : a ^ (-(2 / 3 : ℝ)) * (R + 1) ≤ 8 * a ^ (-(1 / 3 : ℝ)) := by
    have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    calc a ^ (-(2 / 3 : ℝ)) * (R + 1)
        ≤ a ^ (-(2 / 3 : ℝ)) * (2 * (Real.log a) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hR1_le]) (by positivity)
      _ ≤ a ^ (-(2 / 3 : ℝ)) * (2 * (4 * a ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_23 (by norm_num)) (by positivity)
      _ = 8 * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
      _ = 8 * a ^ (-(1 / 3 : ℝ)) := by rw [hp]
  have hS_rho0 : a ^ (-(2 / 3 : ℝ)) * (R + 1) ≤ airyChartRho0 := by
    have hbase : 8 / airyChartRho0 ≤ a ^ (1 / 3 : ℝ) := by
      rw [one_div]
      exact rpow_inv_nat_ge_of_pow_le (n := 3) (by positivity) (by norm_num) ha_rho
    rw [div_le_iff₀ hrho0] at hbase
    have h2 : 8 * a ^ (-(1 / 3 : ℝ)) ≤ airyChartRho0 := by
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith only [hbase]
    exact ha_23_R1.trans h2
  have ha_23_u : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 4 * a ^ (-(1 / 3 : ℝ)) := by
    have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    calc a ^ (-(2 / 3 : ℝ)) * ‖u‖
        ≤ a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left (hu.trans hR_log) (by positivity)
      _ ≤ a ^ (-(2 / 3 : ℝ)) * (4 * a ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_23 (by positivity)
      _ = 4 * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
      _ = 4 * a ^ (-(1 / 3 : ℝ)) := by rw [hp]
  have hsu_xi8 : (airyScale a / (4 * a)) * ‖u‖ ≤ xiStar ^ 2 / 8 := by
    rw [airyScale_div_four_a_eq_const ha_pos]
    have hbase : 32 * airyScaleConst / xiStar ^ 2 ≤ a ^ (1 / 3 : ℝ) := by
      rw [one_div]
      exact rpow_inv_nat_ge_of_pow_le (n := 3) (by positivity) (by norm_num) ha_sc
    rw [div_le_iff₀ (sq_pos_of_pos hξ)] at hbase
    have h2 : 4 * airyScaleConst * a ^ (-(1 / 3 : ℝ)) ≤ xiStar ^ 2 / 8 := by
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith only [hbase]
    calc airyScaleConst * a ^ (-(2 / 3 : ℝ)) * ‖u‖
        = airyScaleConst * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by ring
      _ ≤ airyScaleConst * (4 * a ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left ha_23_u hscC.le
      _ = 4 * airyScaleConst * a ^ (-(1 / 3 : ℝ)) := by ring
      _ ≤ xiStar ^ 2 / 8 := h2
  -- Bound `d_m = airyShift a m ≤ 1 / 2`
  have hm_real : (m : ℝ) ≤ Cstar * Real.log a + 1 := by
    have h1 : (m : ℝ) ≤ (airyKn Cstar a : ℝ) := by exact_mod_cast hm
    have h2 : (airyKn Cstar a : ℝ) < Cstar * Real.log a + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hCstar_pos.le hlog0)
    linarith only [h1, h2]
  have hdm_eq : airyShift a m = (m : ℝ) * a ^ (-(1 / 3 : ℝ)) / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ)) := by
    unfold airyShift airyScale
    rw [Real.mul_rpow (by norm_num) ha_pos.le, Real.rpow_neg ha_pos.le]
    have h12 : (12 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have ha3 : a ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
    field_simp [hcStar.ne', h12, ha3]
  have hdm_le_half : airyShift a m ≤ 1 / 2 := by
    have hm16 : (m : ℝ) ≤ (6 * Cstar + 1) * a ^ (1 / 6 : ℝ) := by
      have ha16 : (1 : ℝ) ≤ a ^ (1 / 6 : ℝ) := Real.one_le_rpow ha_ge1 (by norm_num)
      nlinarith only [hm_real, hlog_16, hCstar_pos, ha16]
    have hp : a ^ (1 / 6 : ℝ) * a ^ (-(1 / 3 : ℝ)) = a ^ (-(1 / 6 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have hbase : K_d ≤ a ^ (1 / 6 : ℝ) := by
      rw [one_div]
      exact rpow_inv_nat_ge_of_pow_le (n := 6) (by positivity) (by norm_num) ha_kd
    have hden_pos : 0 < cStar * (12 : ℝ) ^ (1 / 3 : ℝ) := by positivity
    rw [hdm_eq, div_le_iff₀ hden_pos]
    calc (m : ℝ) * a ^ (-(1 / 3 : ℝ))
        ≤ ((6 * Cstar + 1) * a ^ (1 / 6 : ℝ)) * a ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hm16 (by positivity)
      _ = (6 * Cstar + 1) * (a ^ (1 / 6 : ℝ) * a ^ (-(1 / 3 : ℝ))) := by ring
      _ = (6 * Cstar + 1) * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
      _ ≤ (1 / 2) * (cStar * (12 : ℝ) ^ (1 / 3 : ℝ)) := by
          rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
          dsimp only [K_d] at hbase
          rw [div_le_iff₀ hden_pos] at hbase
          linarith only [hbase]
  -- Bound `Crat * m * (Δr + a^{-2/3} ‖u‖) ≤ 1` and `a^{-2/3} R ≤ a^{-1/3}`
  have ha12_ge : K_rat + 4 ≤ a ^ (1 / 12 : ℝ) := by
    rw [one_div]
    exact rpow_inv_nat_ge_of_pow_le (n := 12) (by positivity) (by norm_num) ha_krat
  have ha_23_R_le : a ^ (-(2 / 3 : ℝ)) * R ≤ a ^ (-(1 / 3 : ℝ)) := by
    have h4 : (4 : ℝ) ≤ a ^ (1 / 12 : ℝ) := by
      have : 0 ≤ K_rat := by positivity
      linarith only [ha12_ge, this]
    have hlog_sq : Real.log a ≤ a ^ (1 / 2 : ℝ) := by
      have hlog14 : Real.log a ≤ 4 * a ^ (1 / 4 : ℝ) := by
        have := log_le_rpow_div_avg ha_ge1 (by norm_num : (0 : ℝ) < 1 / 4); linarith
      have h4_le : (4 : ℝ) ≤ a ^ (1 / 4 : ℝ) :=
        h4.trans (Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num))
      have hp : a ^ (1 / 4 : ℝ) * a ^ (1 / 4 : ℝ) = a ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      calc Real.log a ≤ 4 * a ^ (1 / 4 : ℝ) := hlog14
        _ ≤ a ^ (1 / 4 : ℝ) * a ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h4_le (by positivity)
        _ = a ^ (1 / 2 : ℝ) := hp
    have hR_le_a13 : R ≤ a ^ (1 / 3 : ℝ) := by
      calc R ≤ (Real.log a) ^ (2 / 3 : ℝ) := hR_log
        _ ≤ (a ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hlog0 hlog_sq (by norm_num)
        _ = a ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul ha_pos.le]; norm_num
    have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    calc a ^ (-(2 / 3 : ℝ)) * R ≤ a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hR_le_a13 (by positivity)
      _ = a ^ (-(1 / 3 : ℝ)) := hp
  have hrat_le1 : Crat * (m : ℝ) * (Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖) ≤ 1 := by
    have hm112 : (m : ℝ) ≤ (12 * Cstar + 1) * a ^ (1 / 12 : ℝ) := by
      have ha112 : (1 : ℝ) ≤ a ^ (1 / 12 : ℝ) := Real.one_le_rpow ha_ge1 (by norm_num)
      nlinarith only [hm_real, hlog_112, hCstar_pos, ha112]
    have hsum16 : Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ (2 * CJ + 4) * a ^ (-(1 / 6 : ℝ)) := by
      have ha_mon : a ^ (-(1 / 3 : ℝ)) ≤ a ^ (-(1 / 6 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num)
      have h1 : 4 * a ^ (-(1 / 3 : ℝ)) ≤ 4 * a ^ (-(1 / 6 : ℝ)) := by linarith only [ha_mon]
      linarith only [hΔr_16, ha_23_u, h1]
    have hp : a ^ (1 / 12 : ℝ) * a ^ (-(1 / 6 : ℝ)) = a ^ (-(1 / 12 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have hK_le : K_rat ≤ a ^ (1 / 12 : ℝ) := by linarith only [ha12_ge]
    calc Crat * (m : ℝ) * (Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖)
        ≤ Crat * ((12 * Cstar + 1) * a ^ (1 / 12 : ℝ)) * ((2 * CJ + 4) * a ^ (-(1 / 6 : ℝ))) := by
          gcongr
      _ = K_rat * (a ^ (1 / 12 : ℝ) * a ^ (-(1 / 6 : ℝ))) := by dsimp only [K_rat]; ring
      _ = K_rat * a ^ (-(1 / 12 : ℝ)) := by rw [hp]
      _ ≤ 1 := by
          rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos ha_pos _)]
          exact hK_le
  -- Uniform damped inverse bound `M_r` on `‖w‖ ≤ R + 1`
  set D_r : ℝ := airyD a Φ N μ Cstar r
  have hDr0 : 0 ≤ D_r := airyD_nonneg ha_pos.le Φ N μ Cstar r
  set M_r : ℝ := C_inv * D_r *
    Real.exp (3 * C_inv * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a r ^ 2 * √R)
  have hMr0 : 0 ≤ M_r := by positivity
  have hH_M : ∀ w : ℂ, ‖w‖ ≤ R + 1 → ‖airyHShifted a Φ N μ r 0 w‖ ≤ M_r := fun w hw => by
    have h1 := hDamp_bd ha_inv hN hN1 hμ hNμ hr_J1K hΦ hR1_ge1 hR1_le hw
    have hR1_32 : (R + 1) ^ (3 / 2 : ℝ) ≤ 3 * R ^ (3 / 2 : ℝ) := rpow_three_halves_add_one_le hR1
    have hsqrt_le : √R ≤ √(R + 1) := Real.sqrt_le_sqrt (by linarith only [hR1])
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    have hA : C_inv * (R + 1) ^ (3 / 2 : ℝ) ≤ 3 * C_inv * R ^ (3 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hR1_32 hC_inv.le; linarith only [this]
    have hB : c_inv * airyLambda a r ^ 2 * √R ≤ c_inv * airyLambda a r ^ 2 * √(R + 1) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    linarith only [hA, hB]
  -- Apply `airyHShifted_chart_ratio_eq` and `spinZ_L7_chart_ratio_disc`
  have hratio_eq := airyHShifted_chart_ratio_eq ha_pos Φ N μ j m hΔr_2xi u
  have hsmall_disc : Δr + (airyScale a / (4 * a)) * ‖u‖ ≤ xiStar ^ 2 / 4 := by
    linarith only [hΔr_xi8, hsu_xi8]
  have hexp_diff : ‖Complex.exp (airyChartRatioExp a j m u) - 1‖ ≤
      2 * Crat * (m : ℝ) * (Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖) :=
    (hRat ha_pos hsmall_disc).2 hrat_le1
  have hexp_le3 : ‖Complex.exp (airyChartRatioExp a j m u)‖ ≤ 3 := by
    have htri := norm_add_le (1 : ℂ) (Complex.exp (airyChartRatioExp a j m u) - 1)
    rw [add_sub_cancel, norm_one] at htri
    linarith [hexp_diff, hrat_le1]
  have hu_shift_norm : ‖u - (airyShift a m : ℂ)‖ ≤ R + 1 := by
    have htri := norm_sub_le u (airyShift a m : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (airyShift_nonneg ha_pos m)] at htri
    linarith [hu, hdm_le_half]
  have hH_shift_le : ‖airyHShifted a Φ N μ r 0 (u - (airyShift a m : ℂ))‖ ≤ M_r :=
    hH_M _ hu_shift_norm
  have hderiv_diff :
      ‖airyHShifted a Φ N μ r 0 (u - (airyShift a m : ℂ)) - airyHShifted a Φ N μ r 0 u‖ ≤
        2 * M_r * airyShift a m :=
    airyHShifted_shift_deriv_diff_le (by linarith) hN1 hΔr_xi2 hΦ hS_rho0 hMr0 hH_M hu
      (airyShift_nonneg ha_pos m) hdm_le_half
  -- Convert `Δr + a^{-2/3} ‖u‖` into `(1 + λ_r) a^{-1/3}`
  have hΔr_lam : Δr = (cg * airyAlphaConst)⁻¹ * a ^ (-(1 / 3 : ℝ)) * airyLambda a r :=
    airyDelta_eq_lambda ha_pos r
  have hrat_lam : 2 * Crat * (m : ℝ) * (Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖) ≤
      C_rat_fac * (m : ℝ) * a ^ (-(1 / 3 : ℝ)) * (1 + airyLambda a r) := by
    have hlam0 := airyLambda_nonneg ha_pos r
    have hsum : Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤
        max ((cg * airyAlphaConst)⁻¹) 1 * a ^ (-(1 / 3 : ℝ)) * (1 + airyLambda a r) := by
      have hm1 : (cg * airyAlphaConst)⁻¹ ≤ max ((cg * airyAlphaConst)⁻¹) 1 := le_max_left _ _
      have hm2 : (1 : ℝ) ≤ max ((cg * airyAlphaConst)⁻¹) 1 := le_max_right _ _
      have h1 : Δr ≤ max ((cg * airyAlphaConst)⁻¹) 1 * a ^ (-(1 / 3 : ℝ)) * airyLambda a r := by
        rw [hΔr_lam]; gcongr
      have h2 : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ max ((cg * airyAlphaConst)⁻¹) 1 * a ^ (-(1 / 3 : ℝ)) * 1 := by
        have h2a : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ a ^ (-(1 / 3 : ℝ)) :=
          (mul_le_mul_of_nonneg_left hu (by positivity)).trans ha_23_R_le
        calc a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 1 * a ^ (-(1 / 3 : ℝ)) * 1 := by linarith only [h2a]
          _ ≤ max ((cg * airyAlphaConst)⁻¹) 1 * a ^ (-(1 / 3 : ℝ)) * 1 := by gcongr
      linarith only [h1, h2]
    dsimp only [C_rat_fac]
    calc 2 * Crat * (m : ℝ) * (Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖)
        ≤ 2 * Crat * (m : ℝ) * (max ((cg * airyAlphaConst)⁻¹) 1 * a ^ (-(1 / 3 : ℝ)) * (1 + airyLambda a r)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  have hshift_lam : 2 * airyShift a m ≤ C_shift_fac * (m : ℝ) * a ^ (-(1 / 3 : ℝ)) * (1 + airyLambda a r) := by
    have hlam0 := airyLambda_nonneg ha_pos r
    rw [hdm_eq]; dsimp only [C_shift_fac]
    have h1 : 2 * ((m : ℝ) * a ^ (-(1 / 3 : ℝ)) / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ))) =
        (2 / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ))) * (m : ℝ) * a ^ (-(1 / 3 : ℝ)) * 1 := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith only [hlam0]) (by positivity)
  have hR32_nn : 0 ≤ R ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith only [hR1]) _
  have hM_to_C : M_r ≤ C_inv * D_r *
      Real.exp (C * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a r ^ 2 * √R) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hle : 3 * C_inv ≤ C := le_max_right C_pre (3 * C_inv)
    have hmul := mul_le_mul_of_nonneg_right hle hR32_nn
    linarith only [hmul]
  refine ⟨?_, ?_⟩
  · -- First bound: `‖q_0^{-m} H_{j,m}(u) - H_r(u)‖`
    rw [hratio_eq]
    have hsplit : Complex.exp (airyChartRatioExp a j m u) *
          airyHShifted a Φ N μ r 0 (u - (airyShift a m : ℂ)) - airyHShifted a Φ N μ r 0 u =
        (Complex.exp (airyChartRatioExp a j m u) - 1) *
          airyHShifted a Φ N μ r 0 (u - (airyShift a m : ℂ)) +
        (airyHShifted a Φ N μ r 0 (u - (airyShift a m : ℂ)) - airyHShifted a Φ N μ r 0 u) := by
      ring
    rw [hsplit]
    have htri := norm_add_le
      ((Complex.exp (airyChartRatioExp a j m u) - 1) *
        airyHShifted a Φ N μ r 0 (u - (airyShift a m : ℂ)))
      (airyHShifted a Φ N μ r 0 (u - (airyShift a m : ℂ)) - airyHShifted a Φ N μ r 0 u)
    have h1 : ‖(Complex.exp (airyChartRatioExp a j m u) - 1) *
          airyHShifted a Φ N μ r 0 (u - (airyShift a m : ℂ))‖ ≤
        (C_rat_fac * (m : ℝ) * a ^ (-(1 / 3 : ℝ)) * (1 + airyLambda a r)) * M_r := by
      rw [norm_mul]
      exact mul_le_mul (hexp_diff.trans hrat_lam) hH_shift_le (norm_nonneg _)
        (by have := airyLambda_nonneg ha_pos r; positivity)
    have h2 : ‖airyHShifted a Φ N μ r 0 (u - (airyShift a m : ℂ)) - airyHShifted a Φ N μ r 0 u‖ ≤
        (C_shift_fac * (m : ℝ) * a ^ (-(1 / 3 : ℝ)) * (1 + airyLambda a r)) * M_r := by
      calc ‖airyHShifted a Φ N μ r 0 (u - (airyShift a m : ℂ)) - airyHShifted a Φ N μ r 0 u‖
          ≤ 2 * M_r * airyShift a m := hderiv_diff
        _ = (2 * airyShift a m) * M_r := by ring
        _ ≤ (C_shift_fac * (m : ℝ) * a ^ (-(1 / 3 : ℝ)) * (1 + airyLambda a r)) * M_r :=
            mul_le_mul_of_nonneg_right hshift_lam hMr0
    have hC1 : (C_rat_fac + C_shift_fac) * C_inv ≤ C :=
      (le_max_left _ _).trans (le_max_left C_pre (3 * C_inv))
    have hlam0 := airyLambda_nonneg ha_pos r
    calc ‖(Complex.exp (airyChartRatioExp a j m u) - 1) *
            airyHShifted a Φ N μ r 0 (u - (airyShift a m : ℂ)) +
          (airyHShifted a Φ N μ r 0 (u - (airyShift a m : ℂ)) - airyHShifted a Φ N μ r 0 u)‖
        ≤ ((C_rat_fac + C_shift_fac) * (m : ℝ) * a ^ (-(1 / 3 : ℝ)) * (1 + airyLambda a r)) * M_r := by
          linarith only [htri, h1, h2]
      _ ≤ ((C_rat_fac + C_shift_fac) * (m : ℝ) * a ^ (-(1 / 3 : ℝ)) * (1 + airyLambda a r)) *
            (C_inv * D_r * Real.exp (C * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a r ^ 2 * √R)) :=
          mul_le_mul_of_nonneg_left hM_to_C (by positivity)
      _ = ((C_rat_fac + C_shift_fac) * C_inv) * (m : ℝ) * a ^ (-(1 / 3 : ℝ)) * (1 + airyLambda a r) *
            D_r * Real.exp (C * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a r ^ 2 * √R) := by ring
      _ ≤ C * (m : ℝ) * a ^ (-(1 / 3 : ℝ)) * (1 + airyLambda a r) *
            D_r * Real.exp (C * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a r ^ 2 * √R) := by
          gcongr
  · -- Second bound: `‖q_0^{-m} H_{j,m}(u)‖ ≤ C D_r exp(...)`
    rw [hratio_eq, norm_mul]
    have hC2 : 3 * C_inv ≤ C := le_max_right C_pre (3 * C_inv)
    calc ‖Complex.exp (airyChartRatioExp a j m u)‖ *
          ‖airyHShifted a Φ N μ r 0 (u - (airyShift a m : ℂ))‖
        ≤ 3 * M_r := mul_le_mul hexp_le3 hH_shift_le (norm_nonneg _) (by norm_num)
      _ ≤ 3 * (C_inv * D_r * Real.exp (C * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a r ^ 2 * √R)) :=
          mul_le_mul_of_nonneg_left hM_to_C (by norm_num)
      _ = (3 * C_inv) * D_r * Real.exp (C * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a r ^ 2 * √R) := by
          ring
      _ ≤ C * D_r * Real.exp (C * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a r ^ 2 * √R) := by
          gcongr

/-- **Forward tail bound (`spinnotes:L7`(5), lines 1198–1200):**
uniformly for `C_* ≥ C_{*0}` (chosen non-circularly from `P'` and `C_32`), `a ≥ a₀`,
`6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`, `j ≤ J_1`, `Φ ∈ SpinTestClass a`, `‖u‖ ≤ (log a)^{2/3}`,
and ANY admissible `ζ` (`0 ≤ Re ζ`, `ζ² = chartSq b_t (b_t - b_j(u))`):
the forward series for `airyFTildeAt` is absolutely summable and its `m > K_n` tail is at most
`C a^{-3} M[Φ]` per row (so `≤ C a^{-2} M[Φ]` summed over `j ≤ J_1`). -/
theorem spinZ_L7_forward_tail (E_enc : SpinZEnclosures) {C1 : ℝ} (hC1 : 0 < C1) :
    ∃ Cstar₀ : ℝ, 0 < Cstar₀ ∧
      ∀ {Cstar : ℝ}, Cstar₀ ≤ Cstar →
        ∃ a₀ C : ℝ, 100 ≤ a₀ ∧ 0 < C ∧
          ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ j : ℕ},
            6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → j ≤ 2 * airyJMax C1 a →
          ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
          ∀ {u ζ : ℂ}, ‖u‖ ≤ (Real.log a) ^ (2 / 3 : ℝ) →
            0 ≤ ζ.re →
            ζ ^ 2 = chartSq (btOf kappaStar ((j : ℝ) / (2 * a)))
              ((btOf kappaStar ((j : ℝ) / (2 * a)) : ℂ) - airyB a ((j : ℝ) / (2 * a)) u) →
            let Δ := (j : ℝ) / (2 * a)
            let K := airyKn Cstar a
            Summable (fun m : ℕ =>
              ‖(Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
                multCoeff (a * Δ) (p4DataHat ζ).P m) * airyHShifted a Φ N μ j m u‖) ∧
            ‖airyFTildeAt a Φ N μ j u ζ -
              ∑ m ∈ Finset.range (K + 1),
                airyFwdCoeff a j ζ m * (((q0 : ℂ)⁻¹ ^ m) * airyHShifted a Φ N μ j m u)‖ ≤
              C * a ^ (-(3 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
  obtain ⟨a_poly, C_poly, P', ha_poly100, hC_poly, hP'1, hPoly⟩ :=
    spinZ_L7_polynomial_circle E_enc (by norm_num : (0 : ℝ) < 4) hC1 one_pos
  obtain ⟨δ32, ρ32, C32, hδ32, hρ32, hC32, hCauchy32⟩ := spinZ_L7_part2_cauchy_three_halves
  obtain ⟨a_j2, CJ1, _, hCJ1, hJ2⟩ := airyJ2_div_two_a_le hC1 one_pos
  have hcg := cg_pos; have hαC := airyAlphaConst_pos
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  set C_exp32 : ℝ := C32 * cg * airyAlphaConst * CJ1
  set Cstar₀ : ℝ := (P' + C_exp32 + 4) / Real.log (3 / 2 : ℝ) + 1
  have hCstar₀_pos : 0 < Cstar₀ := by positivity
  refine ⟨Cstar₀, hCstar₀_pos, ?_⟩
  intro Cstar hCstar
  have hCstar_pos : 0 < Cstar := hCstar₀_pos.trans_le hCstar
  set a_1 : ℝ := max (max a_poly a_j2) (Real.exp 1)
  set a_2 : ℝ := max ((2 * CJ1 / δ32) ^ 6) ((4 / ρ32) ^ 3)
  set a_3 : ℝ := (2 * Cstar + 3) ^ 2
  set a₀ : ℝ := max a_1 (max a_2 a_3)
  have ha₀100 : 100 ≤ a₀ :=
    ha_poly100.trans ((le_max_left a_poly a_j2).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨a₀, 9 * C_poly, ha₀100, by positivity, ?_⟩
  intro a ha N μ j hN hN1 hμ hNμ hj Φ hΦ u ζ hu hζre hζsq Δ K
  have ha_poly : a_poly ≤ a :=
    ((le_max_left a_poly a_j2).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ha
  have ha_j2 : a_j2 ≤ a :=
    ((le_max_right a_poly a_j2).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ha
  have hae : Real.exp 1 ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
  have ha_δ : (2 * CJ1 / δ32) ^ 6 ≤ a :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans ha
  have ha_ρ : (4 / ρ32) ^ 3 ≤ a :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans ha
  have ha_K : (2 * Cstar + 3) ^ 2 ≤ a :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have ha100 : 100 ≤ a := ha₀100.trans ha
  have ha_ge1 : 1 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have hlog1 : 1 ≤ Real.log a := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) hae
  have hlog0 : 0 ≤ Real.log a := by linarith
  have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
    have := log_le_rpow_div_avg ha_ge1 (by norm_num : (0 : ℝ) < 1 / 2); linarith
  have hlog_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
    norm_num at h1
    have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hlog_23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 4 * a ^ (1 / 3 : ℝ) := by
    have hsq : (Real.log a) ^ (2 / 3 : ℝ) = ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0]; norm_num
    rw [hsq]
    have hsq2 : (2 * a ^ (1 / 6 : ℝ)) ^ 2 = 4 * a ^ (1 / 3 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]; norm_num
    rw [← hsq2]; exact pow_le_pow_left₀ (by positivity) hlog_13 2
  have hj_J2 : j ≤ airyJ2 C1 1 a := by unfold airyJ2; omega
  have hΔ_bd : Δ ≤ CJ1 * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hJ2 ha_j2 hj_J2
  have hΔ_le : Δ ≤ δ32 := by
    have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have h1 : Δ ≤ 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) := by
      calc Δ ≤ CJ1 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by linarith
        _ ≤ CJ1 * (a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_13 (by positivity)) hCJ1.le
        _ = 2 * CJ1 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
        _ = 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
    have hbase : 2 * CJ1 / δ32 ≤ a ^ (1 / 6 : ℝ) := by
      rw [one_div]; exact rpow_inv_nat_ge_of_pow_le (n := 6) (by positivity) (by norm_num) ha_δ
    rw [div_le_iff₀ hδ32] at hbase
    have h2 : 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) ≤ δ32 := by
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith only [hbase]
    exact h1.trans h2
  have hu_ρ32 : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ ρ32 := by
    have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have h1 : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 4 * a ^ (-(1 / 3 : ℝ)) := by
      calc a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hu (by positivity)
        _ ≤ a ^ (-(2 / 3 : ℝ)) * (4 * a ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_23 (by positivity)
        _ = 4 * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
        _ = 4 * a ^ (-(1 / 3 : ℝ)) := by rw [hp]
    have hbase : 4 / ρ32 ≤ a ^ (1 / 3 : ℝ) := by
      rw [one_div]; exact rpow_inv_nat_ge_of_pow_le (n := 3) (by positivity) (by norm_num) ha_ρ
    rw [div_le_iff₀ hρ32] at hbase
    have h2 : 4 * a ^ (-(1 / 3 : ℝ)) ≤ ρ32 := by
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith
    exact h1.trans h2
  -- Bound `exp(C32 * λ_j * ‖u‖) ≤ a ^ C_exp32`
  have hlam_bd : airyLambda a j ≤ cg * airyAlphaConst * CJ1 * (Real.log a) ^ (1 / 3 : ℝ) := by
    have h1 := airy_linear_coeff_eq ha_pos j
    rw [airyAlpha_eq_const ha_pos] at h1
    have hp : a * a ^ (-(2 / 3 : ℝ)) * a ^ (-(1 / 3 : ℝ)) = 1 := by
      calc a * a ^ (-(2 / 3 : ℝ)) * a ^ (-(1 / 3 : ℝ))
          = a ^ (1 : ℝ) * (a ^ (-(2 / 3 : ℝ)) * a ^ (-(1 / 3 : ℝ))) := by rw [Real.rpow_one]; ring
        _ = a ^ ((1 : ℝ) + (-(2 / 3 : ℝ) + -(1 / 3 : ℝ))) := by
            rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]
        _ = 1 := by norm_num
    calc airyLambda a j
        = a * Δ * (cg * (airyAlphaConst * a ^ (-(2 / 3 : ℝ)))) := by
          dsimp only [Δ]; linarith
      _ ≤ a * (CJ1 * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) *
            (cg * (airyAlphaConst * a ^ (-(2 / 3 : ℝ)))) := by gcongr
      _ = cg * airyAlphaConst * CJ1 * (a * a ^ (-(2 / 3 : ℝ)) * a ^ (-(1 / 3 : ℝ))) *
            (Real.log a) ^ (1 / 3 : ℝ) := by ring
      _ = cg * airyAlphaConst * CJ1 * (Real.log a) ^ (1 / 3 : ℝ) := by rw [hp, mul_one]
  have hexp32 : Real.exp (C32 * airyLambda a j * ‖u‖) ≤ a ^ C_exp32 := by
    have hlog_prod : (Real.log a) ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) = Real.log a := by
      rw [← Real.rpow_add (by linarith : 0 < Real.log a)]; norm_num
    have h1 : C32 * airyLambda a j * ‖u‖ ≤ C_exp32 * Real.log a := by
      calc C32 * airyLambda a j * ‖u‖
          ≤ C32 * (cg * airyAlphaConst * CJ1 * (Real.log a) ^ (1 / 3 : ℝ)) *
              (Real.log a) ^ (2 / 3 : ℝ) := by
            have := airyLambda_nonneg ha_pos j; gcongr
        _ = C_exp32 * ((Real.log a) ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ)) := by
            dsimp only [C_exp32]; ring
        _ = C_exp32 * Real.log a := by rw [hlog_prod]
    rw [Real.rpow_def_of_pos ha_pos, mul_comm (Real.log a) C_exp32]
    exact Real.exp_le_exp.2 h1
  set MΦ : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hMΦ0 : 0 ≤ MΦ := integral_nonneg fun _ => abs_nonneg _
  have hu_2log : ‖u‖ ≤ (4 / 2 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) := by
    have : 0 ≤ (Real.log a) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hlog0 _
    linarith
  -- Per-term bound for every `m : ℕ`
  have hterm_all : ∀ m : ℕ,
      ‖(Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
          multCoeff (a * Δ) (p4DataHat ζ).P m) * airyHShifted a Φ N μ j m u‖ ≤
        (C_poly * a ^ (P' + C_exp32) * MΦ) * ((3 / 2 : ℝ)⁻¹ ^ m * (1 + (m : ℝ))) := fun m => by
    rw [norm_mul]
    have hc := (hCauchy32 ha_pos hΔ_le hu_ρ32 hζre hζsq m).1
    have hp := hPoly ha_poly hN hN1 hμ hNμ hj_J2 hΦ hu_2log (ℓ := m)
    have hm_div : 1 + (m : ℝ) / a ≤ 1 + (m : ℝ) := by
      have : (m : ℝ) / a ≤ (m : ℝ) := div_le_self (Nat.cast_nonneg m) ha_ge1
      linarith
    calc ‖Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) * multCoeff (a * Δ) (p4DataHat ζ).P m‖ *
          ‖airyHShifted a Φ N μ j m u‖
        ≤ ((3 / 2 : ℝ)⁻¹ ^ m * Real.exp (C32 * airyLambda a j * ‖u‖)) *
            (C_poly * a ^ P' * (1 + (m : ℝ) / a) * MΦ) :=
          mul_le_mul hc hp (norm_nonneg _) (by positivity)
      _ ≤ ((3 / 2 : ℝ)⁻¹ ^ m * a ^ C_exp32) * (C_poly * a ^ P' * (1 + (m : ℝ)) * MΦ) := by
          gcongr
      _ = (C_poly * (a ^ P' * a ^ C_exp32) * MΦ) * ((3 / 2 : ℝ)⁻¹ ^ m * (1 + (m : ℝ))) := by ring
      _ = (C_poly * a ^ (P' + C_exp32) * MΦ) * ((3 / 2 : ℝ)⁻¹ ^ m * (1 + (m : ℝ))) := by
          rw [← Real.rpow_add ha_pos]
  have hsumm : Summable (fun m : ℕ =>
      ‖(Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
        multCoeff (a * Δ) (p4DataHat ζ).P m) * airyHShifted a Φ N μ j m u‖) :=
    (hasSum_two_thirds_one_add_avg.summable.mul_left _).of_nonneg_of_le
      (fun _ => norm_nonneg _) hterm_all
  refine ⟨hsumm, ?_⟩
  -- Rewrite the difference as the `m ≥ K + 1` tail
  have hsplit : airyFTildeAt a Φ N μ j u ζ -
      ∑ m ∈ Finset.range (K + 1),
        airyFwdCoeff a j ζ m * (((q0 : ℂ)⁻¹ ^ m) * airyHShifted a Φ N μ j m u) =
      ∑' k : ℕ,
        (Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
          multCoeff (a * Δ) (p4DataHat ζ).P (K + 1 + k)) *
        airyHShifted a Φ N μ j (K + 1 + k) u := by
    have hhead : ∑ m ∈ Finset.range (K + 1),
        airyFwdCoeff a j ζ m * (((q0 : ℂ)⁻¹ ^ m) * airyHShifted a Φ N μ j m u) =
        ∑ m ∈ Finset.range (K + 1),
          (Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
            multCoeff (a * Δ) (p4DataHat ζ).P m) * airyHShifted a Φ N μ j m u :=
      Finset.sum_congr rfl fun m _ => by
        rw [← mul_assoc, airyFwdCoeff_mul_inv_pow]
    rw [hhead]
    have hsp := hsumm.of_norm.sum_add_tsum_nat_add (K + 1)
    unfold airyFTildeAt
    dsimp only
    rw [← hsp, add_sub_cancel_left]
    exact tsum_congr fun k => by rw [Nat.add_comm]
  rw [hsplit]
  have htail_summ : Summable (fun k : ℕ =>
      ‖(Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
        multCoeff (a * Δ) (p4DataHat ζ).P (K + 1 + k)) *
      airyHShifted a Φ N μ j (K + 1 + k) u‖) :=
    hsumm.comp_injective (fun _ _ h => Nat.add_left_cancel h)
  -- Bound `(K + 2) ≤ a` and `(3/2)⁻¹^(K + 1) ≤ a^{-(P' + C_exp32 + 4)}`
  have hK2_le_a : ((K + 2 : ℕ) : ℝ) ≤ a := by
    have hK_lt : (K : ℝ) < Cstar * Real.log a + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hCstar_pos.le hlog0)
    have hbase : 2 * Cstar + 3 ≤ a ^ (1 / 2 : ℝ) := by
      rw [one_div]; exact rpow_inv_nat_ge_of_pow_le (n := 2) (by positivity) (by norm_num) ha_K
    have ha12_ge1 : (1 : ℝ) ≤ a ^ (1 / 2 : ℝ) := Real.one_le_rpow ha_ge1 (by norm_num)
    have hp : a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
      rw [← Real.rpow_add ha_pos]; norm_num
    push_cast
    calc (K : ℝ) + 2 ≤ Cstar * Real.log a + 3 := by linarith
      _ ≤ Cstar * (2 * a ^ (1 / 2 : ℝ)) + 3 * a ^ (1 / 2 : ℝ) := by nlinarith [hlog_half, ha12_ge1]
      _ = (2 * Cstar + 3) * a ^ (1 / 2 : ℝ) := by ring
      _ ≤ a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = a := hp
  have hpow_le : (3 / 2 : ℝ)⁻¹ ^ (K + 1) ≤ a ^ (-(P' + C_exp32 + 4)) := by
    have hK_ge : Cstar * Real.log a ≤ (K : ℝ) := Nat.le_ceil _
    have h1 : (3 / 2 : ℝ)⁻¹ ^ (K + 1) ≤ (3 / 2 : ℝ)⁻¹ ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ K)
    have h2 : (3 / 2 : ℝ)⁻¹ ^ K = Real.exp (-((K : ℝ) * Real.log (3 / 2 : ℝ))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < (3 / 2)⁻¹),
        Real.log_inv]; ring_nf
    have h3 : P' + C_exp32 + 4 ≤ Cstar * Real.log (3 / 2 : ℝ) := by
      have : (P' + C_exp32 + 4) / Real.log (3 / 2 : ℝ) ≤ Cstar := by
        dsimp only [Cstar₀] at hCstar; linarith
      rwa [div_le_iff₀ hlog32_pos] at this
    have h4 : (P' + C_exp32 + 4) * Real.log a ≤ (K : ℝ) * Real.log (3 / 2 : ℝ) := by
      calc (P' + C_exp32 + 4) * Real.log a
          ≤ (Cstar * Real.log (3 / 2 : ℝ)) * Real.log a := mul_le_mul_of_nonneg_right h3 hlog0
        _ = (Cstar * Real.log a) * Real.log (3 / 2 : ℝ) := by ring
        _ ≤ (K : ℝ) * Real.log (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right hK_ge hlog32_pos.le
    rw [Real.rpow_def_of_pos ha_pos]
    calc (3 / 2 : ℝ)⁻¹ ^ (K + 1) ≤ Real.exp (-((K : ℝ) * Real.log (3 / 2 : ℝ))) := by rw [← h2]; exact h1
      _ ≤ Real.exp (Real.log a * -(P' + C_exp32 + 4)) := Real.exp_le_exp.2 (by linarith)
  -- Sum the tail using `hasSum_two_thirds_one_add_avg`
  have htail_dom : ∀ k : ℕ,
      ‖(Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
          multCoeff (a * Δ) (p4DataHat ζ).P (K + 1 + k)) *
        airyHShifted a Φ N μ j (K + 1 + k) u‖ ≤
      (C_poly * a ^ (P' + C_exp32) * MΦ * ((K + 2 : ℕ) : ℝ) * (3 / 2 : ℝ)⁻¹ ^ (K + 1)) *
        ((3 / 2 : ℝ)⁻¹ ^ k * (1 + (k : ℝ))) := fun k => by
    have h1 := hterm_all (K + 1 + k)
    have hlin : 1 + ((K + 1 + k : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ) * (1 + (k : ℝ)) := by
      push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) k]
    calc ‖(Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
            multCoeff (a * Δ) (p4DataHat ζ).P (K + 1 + k)) *
          airyHShifted a Φ N μ j (K + 1 + k) u‖
        ≤ (C_poly * a ^ (P' + C_exp32) * MΦ) *
            ((3 / 2 : ℝ)⁻¹ ^ (K + 1 + k) * (1 + ((K + 1 + k : ℕ) : ℝ))) := h1
      _ ≤ (C_poly * a ^ (P' + C_exp32) * MΦ) *
            ((3 / 2 : ℝ)⁻¹ ^ (K + 1 + k) * (((K + 2 : ℕ) : ℝ) * (1 + (k : ℝ)))) := by
          gcongr
      _ = (C_poly * a ^ (P' + C_exp32) * MΦ * ((K + 2 : ℕ) : ℝ) * (3 / 2 : ℝ)⁻¹ ^ (K + 1)) *
            ((3 / 2 : ℝ)⁻¹ ^ k * (1 + (k : ℝ))) := by rw [pow_add]; ring
  have hpow_comb : a ^ (P' + C_exp32) * a * a ^ (-(P' + C_exp32 + 4)) = a ^ (-(3 : ℝ)) := by
    calc a ^ (P' + C_exp32) * a * a ^ (-(P' + C_exp32 + 4))
        = a ^ (P' + C_exp32) * a ^ (1 : ℝ) * a ^ (-(P' + C_exp32 + 4)) := by rw [Real.rpow_one]
      _ = a ^ ((P' + C_exp32) + 1 + -(P' + C_exp32 + 4)) := by
          rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]
      _ = a ^ (-(3 : ℝ)) := by congr 1; ring
  calc ‖∑' k : ℕ,
          (Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
            multCoeff (a * Δ) (p4DataHat ζ).P (K + 1 + k)) *
          airyHShifted a Φ N μ j (K + 1 + k) u‖
      ≤ ∑' k : ℕ,
          ‖(Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
            multCoeff (a * Δ) (p4DataHat ζ).P (K + 1 + k)) *
          airyHShifted a Φ N μ j (K + 1 + k) u‖ := norm_tsum_le_tsum_norm htail_summ
    _ ≤ ∑' k : ℕ, (C_poly * a ^ (P' + C_exp32) * MΦ * ((K + 2 : ℕ) : ℝ) * (3 / 2 : ℝ)⁻¹ ^ (K + 1)) *
          ((3 / 2 : ℝ)⁻¹ ^ k * (1 + (k : ℝ))) :=
        htail_summ.tsum_le_tsum htail_dom (hasSum_two_thirds_one_add_avg.summable.mul_left _)
    _ = (C_poly * a ^ (P' + C_exp32) * MΦ * ((K + 2 : ℕ) : ℝ) * (3 / 2 : ℝ)⁻¹ ^ (K + 1)) * 9 := by
        rw [tsum_mul_left, hasSum_two_thirds_one_add_avg.tsum_eq]
    _ ≤ (C_poly * a ^ (P' + C_exp32) * MΦ * a * a ^ (-(P' + C_exp32 + 4))) * 9 := by
        gcongr
    _ = (9 * C_poly) * (a ^ (P' + C_exp32) * a * a ^ (-(P' + C_exp32 + 4))) * MΦ := by ring
    _ = (9 * C_poly) * a ^ (-(3 : ℝ)) * MΦ := by rw [hpow_comb]

/-! ### Section 4: Column freezing and headline averaging bounds (`eq:L-raw-average`) -/

private lemma sum_mul_factor_r (s : Finset ℕ) (D : ℕ → ℝ) (A B C : ℝ) :
    ∑ r ∈ s, A * (B * D r * C) = A * (B * (∑ r ∈ s, D r) * C) := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]

/-- Pure algebraic/summation core of Lemma L.7(5): given the tail, small-shift, linear-jet,
and damped-inverse bounds, produces simultaneously:
1. the shifted-column truncation error (`spinnotes:L7`(5), line 1201),
2. the per-row `u`-independent majorant `U_j` for `‖F j‖` and its summed bound,
3. the tapered column-frozen matching bound (`eq:L-raw-average`). -/
private lemma average_telescoping_core
    {C1 a R Lθ C_tail C_sh c_sh C_inv c_inv C_jet C_D C_eps C_col MΦ : ℝ}
    (ha : 1 ≤ a) (hR1 : 1 ≤ R) (hLθ : 0 ≤ Lθ) (hJ : 1 ≤ airyJMax C1 a)
    (hC_tail : 0 ≤ C_tail) (hC_sh : 0 < C_sh) (hc_sh : 0 < c_sh)
    (hC_inv : 0 < C_inv) (hc_inv : 0 < c_inv) (hC_jet : 0 < C_jet)
    (hC_D : 0 < C_D) (hC_eps : 0 < C_eps) (hC_col : 0 < C_col) (hMΦ : 0 ≤ MΦ)
    {K : ℕ} {θ : ℝ → ℝ}
    (hθ01 : ∀ x : ℝ, 0 ≤ x → 0 ≤ θ x ∧ θ x ≤ 1)
    (hθlip : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |θ x - θ y| ≤ Lθ * |x - y|)
    {F : ℕ → ℂ} {c : ℕ → ℕ → ℂ} {H : ℕ → ℕ → ℂ} {D : ℕ → ℝ} {u : ℂ} (hu : ‖u‖ ≤ R)
    (hD0 : ∀ r, 0 ≤ D r)
    (hD_sum : ∑ r ∈ Finset.range (2 * airyJMax C1 a + K + 1), D r ≤ C_D * MΦ)
    (hJ1_a : ((2 * airyJMax C1 a + 1 : ℕ) : ℝ) ≤ a)
    (hErem_le1 : ∀ j ≤ 2 * airyJMax C1 a,
      C_jet * a ^ (-(1 / 3 : ℝ)) * (airyLambda a j ^ 2 * R + airyLambda a j * R ^ (3 / 2 : ℝ)) ≤ 1)
    (hshift_eps_le1 : ∀ m ≤ K, 7 * (m : ℝ) * airyEps a * R ≤ 1)
    (heps_le : airyEps a ≤ C_eps * a ^ (-(1 / 3 : ℝ)))
    (hcol_rate : (airyJMax C1 a : ℝ)⁻¹ + Lθ * airyEps a + 14 * airyEps a * R + (6 : ℝ)⁻¹ ^ K ≤
      C_col * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * R)
    (htail : ∀ j ≤ 2 * airyJMax C1 a,
      ‖F j - ∑ m ∈ Finset.range (K + 1), c j m * (((q0 : ℂ)⁻¹ ^ m) * H j m)‖ ≤
        C_tail * a ^ (-(3 : ℝ)) * MΦ)
    (hsh_diff : ∀ j ≤ 2 * airyJMax C1 a, ∀ m ≤ K,
      ‖((q0 : ℂ)⁻¹ ^ m) * H j m - H (j + m) 0‖ ≤
        C_sh * (m : ℝ) * a ^ (-(1 / 3 : ℝ)) * (1 + airyLambda a (j + m)) * D (j + m) *
          Real.exp (C_sh * R ^ (3 / 2 : ℝ) - c_sh * airyLambda a (j + m) ^ 2 * √R))
    (hsh_norm : ∀ j ≤ 2 * airyJMax C1 a, ∀ m ≤ K,
      ‖((q0 : ℂ)⁻¹ ^ m) * H j m‖ ≤
        C_sh * D (j + m) * Real.exp (C_sh * R ^ (3 / 2 : ℝ) - c_sh * airyLambda a (j + m) ^ 2 * √R))
    (hH_inv : ∀ r ≤ 2 * airyJMax C1 a + K,
      ‖H r 0‖ ≤ C_inv * D r * Real.exp (C_inv * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a r ^ 2 * √R))
    (hc_sub_p : ∀ j ≤ 2 * airyJMax C1 a, ∀ m ≤ K,
      ‖c j m - airyLinJetCoeff (airyLambda a j) u m‖ ≤
        (6 : ℝ)⁻¹ ^ m * (C_jet * a ^ (-(1 / 3 : ℝ)) *
          (airyLambda a j ^ 2 * R + airyLambda a j * R ^ (3 / 2 : ℝ))) *
          Real.exp (1 + 7 * airyLambda a j * R)) :
    let J1 := 2 * airyJMax C1 a
    let cmin := min c_sh c_inv
    let E_exp := max C_sh C_inv + 16 / cmin + 1
    let C_trunc := C_tail + 16 * C_sh * C_D
    let C_sup := C_tail + 20 * C_sh * C_D
    let C_avg := C_trunc + (15 * C_jet + 84 * C_eps + 4 * C_col) * C_inv * C_D
    (∑ j ∈ Finset.range (J1 + 1),
      ‖F j - ∑ m ∈ Finset.range (K + 1), c j m * H (j + m) 0‖ ≤
        C_trunc * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) ∧
    (∀ j ≤ J1,
      ‖F j‖ ≤ C_tail * a ^ (-(3 : ℝ)) * MΦ +
        ∑ m ∈ Finset.range (K + 1),
          (6 : ℝ)⁻¹ ^ m * (16 * C_sh * D (j + m) * Real.exp (E_exp * R ^ (3 / 2 : ℝ)))) ∧
    (∑ j ∈ Finset.range (J1 + 1),
      (C_tail * a ^ (-(3 : ℝ)) * MΦ +
        ∑ m ∈ Finset.range (K + 1),
          (6 : ℝ)⁻¹ ^ m * (16 * C_sh * D (j + m) * Real.exp (E_exp * R ^ (3 / 2 : ℝ)))) ≤
        C_sup * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) ∧
    (‖∑ j ∈ Finset.range (J1 + 1), ((airyOmega C1 a j * θ (airyLambda a j) : ℝ) : ℂ) * F j -
      ∑ j ∈ Finset.range (J1 + 1), ((airyOmega C1 a j * θ (airyLambda a j) : ℝ) : ℂ) * H j 0‖ ≤
        C_avg * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) ∧
    (∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ {v : ℕ → ℝ}, (∀ j, 0 ≤ v j ∧ v j ≤ 1) →
      ‖∑ j ∈ Finset.range (J1 + 1),
          (if airyLambda a j ≤ d then ((v j : ℝ) : ℂ) * F j else 0) -
        ∑ j ∈ Finset.range (J1 + 1),
          (if airyLambda a j ≤ d then ((v j : ℝ) : ℂ) * H j 0 else 0)‖ ≤
        (C_trunc + (15 * C_jet + 10) * C_inv * C_D) * (a ^ (-(1 / 3 : ℝ)) + d) * MΦ *
          Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ))) := by
  intro J1 cmin E_exp C_trunc C_sup C_avg
  have ha_pos : 0 < a := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hR32_nn : 0 ≤ R ^ (3 / 2 : ℝ) := Real.rpow_nonneg hR0 _
  have hcmin_pos : 0 < cmin := lt_min hc_sh hc_inv
  have hE_ge1 : (1 : ℝ) ≤ Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
    have hE0 : 0 ≤ E_exp := by positivity
    exact Real.one_le_exp (mul_nonneg hE0 hR32_nn)
  have hexp1_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hR_le_R32 : R ≤ R ^ (3 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  have hR32_le_exp : R ^ (3 / 2 : ℝ) ≤ Real.exp (R ^ (3 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (R ^ (3 / 2 : ℝ))]
  have hR_le_exp : R ≤ Real.exp (R ^ (3 / 2 : ℝ)) := hR_le_R32.trans hR32_le_exp
  have ha_inv2_le_13 : a ^ (-(2 : ℝ)) ≤ a ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have ha_inv2_le1 : a ^ (-(2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg ha_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow ha (by norm_num))
  have hJ1_tail : ((J1 + 1 : ℕ) : ℝ) * a ^ (-(3 : ℝ)) ≤ a ^ (-(2 : ℝ)) := by
    have hp : a * a ^ (-(3 : ℝ)) = a ^ (-(2 : ℝ)) := by
      rw [show a * a ^ (-(3 : ℝ)) = a ^ (1 : ℝ) * a ^ (-(3 : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add ha_pos]; norm_num
    calc ((J1 + 1 : ℕ) : ℝ) * a ^ (-(3 : ℝ))
        ≤ a * a ^ (-(3 : ℝ)) := mul_le_mul_of_nonneg_right hJ1_a (by positivity)
      _ = a ^ (-(2 : ℝ)) := hp
  -- Gaussian absorption specializations for `A = 7`
  have habs_sh : ∀ r : ℕ,
      (1 + airyLambda a r + airyLambda a r ^ 2) *
        Real.exp ((C_sh * R ^ (3 / 2 : ℝ) - c_sh * airyLambda a r ^ 2 * √R) + 7 * airyLambda a r * R) ≤
      4 * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := fun r => by
    have hlam0 := airyLambda_nonneg ha_pos r
    have h1 := gaussian_absorb_poly (A := 7) (c := c_sh) hc_sh hR1 hlam0
    have hCsh_le : C_sh + (max (7 : ℝ) 0 + 1) ^ 2 / (4 * c_sh) ≤ E_exp := by
      have h7 : (max (7 : ℝ) 0 + 1) ^ 2 / (4 * c_sh) = 16 / c_sh := by norm_num; ring
      rw [h7]
      have hdiv : 16 / c_sh ≤ 16 / cmin :=
        div_le_div_of_nonneg_left (by norm_num) hcmin_pos (min_le_left _ _)
      have hmax : C_sh ≤ max C_sh C_inv := le_max_left _ _
      dsimp only [E_exp]; linarith only [hdiv, hmax]
    calc (1 + airyLambda a r + airyLambda a r ^ 2) *
            Real.exp ((C_sh * R ^ (3 / 2 : ℝ) - c_sh * airyLambda a r ^ 2 * √R) + 7 * airyLambda a r * R)
        = Real.exp (C_sh * R ^ (3 / 2 : ℝ)) *
            ((1 + airyLambda a r + airyLambda a r ^ 2) *
              Real.exp (7 * airyLambda a r * R - c_sh * airyLambda a r ^ 2 * √R)) := by
          conv_rhs => rw [mul_left_comm, ← Real.exp_add]
          congr 2; ring
      _ ≤ Real.exp (C_sh * R ^ (3 / 2 : ℝ)) *
            (4 * Real.exp ((max (7 : ℝ) 0 + 1) ^ 2 / (4 * c_sh) * R ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 4 * Real.exp ((C_sh + (max (7 : ℝ) 0 + 1) ^ 2 / (4 * c_sh)) * R ^ (3 / 2 : ℝ)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ 4 * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCsh_le hR32_nn))
            (by norm_num)
  have habs_inv : ∀ r : ℕ,
      (1 + airyLambda a r + airyLambda a r ^ 2) *
        Real.exp ((C_inv * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a r ^ 2 * √R) +
          7 * airyLambda a r * R + R ^ (3 / 2 : ℝ)) ≤
      4 * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := fun r => by
    have hlam0 := airyLambda_nonneg ha_pos r
    have h1 := gaussian_absorb_poly (A := 7) (c := c_inv) hc_inv hR1 hlam0
    have hCinv_le : C_inv + 1 + (max (7 : ℝ) 0 + 1) ^ 2 / (4 * c_inv) ≤ E_exp := by
      have h7 : (max (7 : ℝ) 0 + 1) ^ 2 / (4 * c_inv) = 16 / c_inv := by norm_num; ring
      rw [h7]
      have hdiv : 16 / c_inv ≤ 16 / cmin :=
        div_le_div_of_nonneg_left (by norm_num) hcmin_pos (min_le_right _ _)
      have hmax : C_inv ≤ max C_sh C_inv := le_max_right _ _
      dsimp only [E_exp]; linarith only [hdiv, hmax]
    calc (1 + airyLambda a r + airyLambda a r ^ 2) *
            Real.exp ((C_inv * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a r ^ 2 * √R) +
              7 * airyLambda a r * R + R ^ (3 / 2 : ℝ))
        = Real.exp ((C_inv + 1) * R ^ (3 / 2 : ℝ)) *
            ((1 + airyLambda a r + airyLambda a r ^ 2) *
              Real.exp (7 * airyLambda a r * R - c_inv * airyLambda a r ^ 2 * √R)) := by
          conv_rhs => rw [mul_left_comm, ← Real.exp_add]
          congr 2; ring
      _ ≤ Real.exp ((C_inv + 1) * R ^ (3 / 2 : ℝ)) *
            (4 * Real.exp ((max (7 : ℝ) 0 + 1) ^ 2 / (4 * c_inv) * R ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 4 * Real.exp ((C_inv + 1 + (max (7 : ℝ) 0 + 1) ^ 2 / (4 * c_inv)) * R ^ (3 / 2 : ℝ)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ 4 * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCinv_le hR32_nn))
            (by norm_num)
  -- Coarse bound on `‖c j m‖ ≤ 4 * 6^{-m} * exp(7 λ_{j+m} R)`
  have hc_norm : ∀ j ≤ J1, ∀ m ≤ K,
      ‖c j m‖ ≤ 4 * (6 : ℝ)⁻¹ ^ m * Real.exp (7 * airyLambda a (j + m) * R) := fun j hj m hm => by
    have hlam_j := airyLambda_nonneg ha_pos j
    have hlam_le : airyLambda a j ≤ airyLambda a (j + m) := by
      unfold airyLambda
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right j m) (airyEps_pos ha_pos).le
    have hp := norm_airyLinJetCoeff_le hlam_j hu m
    have hd := hc_sub_p j hj m hm
    have he1 := hErem_le1 j hj
    have hd' : ‖c j m - airyLinJetCoeff (airyLambda a j) u m‖ ≤
        3 * (6 : ℝ)⁻¹ ^ m * Real.exp (7 * airyLambda a j * R) := by
      calc ‖c j m - airyLinJetCoeff (airyLambda a j) u m‖
          ≤ (6 : ℝ)⁻¹ ^ m * 1 * Real.exp (1 + 7 * airyLambda a j * R) := by
            refine hd.trans ?_
            have hnn : 0 ≤ (6 : ℝ)⁻¹ ^ m := by positivity
            have hexp_nn : 0 ≤ Real.exp (1 + 7 * airyLambda a j * R) := (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he1 hnn) hexp_nn
        _ = Real.exp 1 * ((6 : ℝ)⁻¹ ^ m * Real.exp (7 * airyLambda a j * R)) := by
            rw [Real.exp_add]; ring
        _ ≤ 3 * ((6 : ℝ)⁻¹ ^ m * Real.exp (7 * airyLambda a j * R)) :=
            mul_le_mul_of_nonneg_right hexp1_le3 (by positivity)
        _ = 3 * (6 : ℝ)⁻¹ ^ m * Real.exp (7 * airyLambda a j * R) := by ring
    have htri := norm_add_le (airyLinJetCoeff (airyLambda a j) u m)
      (c j m - airyLinJetCoeff (airyLambda a j) u m)
    rw [add_sub_cancel] at htri
    have hexp_mon : Real.exp (7 * airyLambda a j * R) ≤ Real.exp (7 * airyLambda a (j + m) * R) :=
      Real.exp_le_exp.2 (by nlinarith only [hlam_le, hR0])
    calc ‖c j m‖ ≤ 4 * (6 : ℝ)⁻¹ ^ m * Real.exp (7 * airyLambda a j * R) := by linarith only [htri, hp, hd']
      _ ≤ 4 * (6 : ℝ)⁻¹ ^ m * Real.exp (7 * airyLambda a (j + m) * R) :=
          mul_le_mul_of_nonneg_left hexp_mon (by positivity)
  -- (1) Shifted-column truncation bound (`T1 - T2` + tail)
  have hpart_trunc :
      ∑ j ∈ Finset.range (J1 + 1),
        ‖F j - ∑ m ∈ Finset.range (K + 1), c j m * H (j + m) 0‖ ≤
      C_trunc * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
    have hrow : ∀ j ∈ Finset.range (J1 + 1),
        ‖F j - ∑ m ∈ Finset.range (K + 1), c j m * H (j + m) 0‖ ≤
          C_tail * a ^ (-(3 : ℝ)) * MΦ +
          ∑ m ∈ Finset.range (K + 1),
            (m : ℝ) * (6 : ℝ)⁻¹ ^ m *
              (16 * C_sh * a ^ (-(1 / 3 : ℝ)) * D (j + m) * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
      intro j hj_mem
      have hj : j ≤ J1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
      have hsplit : F j - ∑ m ∈ Finset.range (K + 1), c j m * H (j + m) 0 =
          (F j - ∑ m ∈ Finset.range (K + 1), c j m * (((q0 : ℂ)⁻¹ ^ m) * H j m)) +
          ∑ m ∈ Finset.range (K + 1), c j m * (((q0 : ℂ)⁻¹ ^ m) * H j m - H (j + m) 0) := by
        have hsd : ∑ m ∈ Finset.range (K + 1), c j m * (((q0 : ℂ)⁻¹ ^ m) * H j m - H (j + m) 0) =
            (∑ m ∈ Finset.range (K + 1), c j m * (((q0 : ℂ)⁻¹ ^ m) * H j m)) -
              ∑ m ∈ Finset.range (K + 1), c j m * H (j + m) 0 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
        rw [hsd]; ring
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add (htail j hj) ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm_mem => ?_)
      have hm : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
      rw [norm_mul]
      have h1 := hc_norm j hj m hm
      have h2 := hsh_diff j hj m hm
      have h3 := habs_sh (j + m)
      have hlam0 := airyLambda_nonneg ha_pos (j + m)
      have h1lam : 1 + airyLambda a (j + m) ≤ 1 + airyLambda a (j + m) + airyLambda a (j + m) ^ 2 := by
        nlinarith only [sq_nonneg (airyLambda a (j + m))]
      have hDr0 := hD0 (j + m)
      calc ‖c j m‖ * ‖((q0 : ℂ)⁻¹ ^ m) * H j m - H (j + m) 0‖
          ≤ (4 * (6 : ℝ)⁻¹ ^ m * Real.exp (7 * airyLambda a (j + m) * R)) *
              (C_sh * (m : ℝ) * a ^ (-(1 / 3 : ℝ)) * (1 + airyLambda a (j + m)) * D (j + m) *
                Real.exp (C_sh * R ^ (3 / 2 : ℝ) - c_sh * airyLambda a (j + m) ^ 2 * √R)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (4 * (m : ℝ) * (6 : ℝ)⁻¹ ^ m * C_sh * a ^ (-(1 / 3 : ℝ)) * D (j + m)) *
              ((1 + airyLambda a (j + m)) *
                Real.exp ((C_sh * R ^ (3 / 2 : ℝ) - c_sh * airyLambda a (j + m) ^ 2 * √R) +
                  7 * airyLambda a (j + m) * R)) := by
            rw [Real.exp_add]; ring
        _ ≤ (4 * (m : ℝ) * (6 : ℝ)⁻¹ ^ m * C_sh * a ^ (-(1 / 3 : ℝ)) * D (j + m)) *
              (4 * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (mul_le_mul_of_nonneg_right h1lam (Real.exp_pos _).le).trans h3
        _ = (m : ℝ) * (6 : ℝ)⁻¹ ^ m *
              (16 * C_sh * a ^ (-(1 / 3 : ℝ)) * D (j + m) * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
            ring
    calc ∑ j ∈ Finset.range (J1 + 1), ‖F j - ∑ m ∈ Finset.range (K + 1), c j m * H (j + m) 0‖
        ≤ ∑ j ∈ Finset.range (J1 + 1),
            (C_tail * a ^ (-(3 : ℝ)) * MΦ +
              ∑ m ∈ Finset.range (K + 1),
                (m : ℝ) * (6 : ℝ)⁻¹ ^ m *
                  (16 * C_sh * a ^ (-(1 / 3 : ℝ)) * D (j + m) * Real.exp (E_exp * R ^ (3 / 2 : ℝ)))) :=
          Finset.sum_le_sum hrow
      _ = ((J1 + 1 : ℕ) : ℝ) * (C_tail * a ^ (-(3 : ℝ)) * MΦ) +
            ∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
              (m : ℝ) * (6 : ℝ)⁻¹ ^ m *
                (16 * C_sh * a ^ (-(1 / 3 : ℝ)) * D (j + m) * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ C_tail * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) +
            ∑ r ∈ Finset.range (J1 + K + 1), ∑ m ∈ Finset.range (K + 1),
              (m : ℝ) * (6 : ℝ)⁻¹ ^ m *
                (16 * C_sh * a ^ (-(1 / 3 : ℝ)) * D r * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
          refine add_le_add ?_ (double_sum_diag_le_column
            (f := fun r m => (m : ℝ) * (6 : ℝ)⁻¹ ^ m *
              (16 * C_sh * a ^ (-(1 / 3 : ℝ)) * D r * Real.exp (E_exp * R ^ (3 / 2 : ℝ))))
            fun r m => by have := hD0 r; positivity)
          calc ((J1 + 1 : ℕ) : ℝ) * (C_tail * a ^ (-(3 : ℝ)) * MΦ)
              = C_tail * (((J1 + 1 : ℕ) : ℝ) * a ^ (-(3 : ℝ))) * MΦ * 1 := by ring
            _ ≤ C_tail * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
                have hpow := hJ1_tail.trans ha_inv2_le_13
                gcongr
      _ = C_tail * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) +
            (∑ m ∈ Finset.range (K + 1), (m : ℝ) * (6 : ℝ)⁻¹ ^ m) *
              (16 * C_sh * a ^ (-(1 / 3 : ℝ)) * (∑ r ∈ Finset.range (J1 + K + 1), D r) *
                Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
          congr 1
          rw [Finset.sum_comm]
          simp_rw [sum_mul_factor_r, ← Finset.sum_mul]
      _ ≤ C_tail * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) +
            1 * (16 * C_sh * a ^ (-(1 / 3 : ℝ)) * (C_D * MΦ) * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
          have hsumD_nn : 0 ≤ ∑ r ∈ Finset.range (J1 + K + 1), D r :=
            Finset.sum_nonneg fun r _ => hD0 r
          have hsm := sum_mul_inv_six_pow_le (K + 1)
          gcongr
      _ = C_trunc * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
          dsimp only [C_trunc]; ring
  -- (2) Per-row `u`-independent majorant `U_j` for `‖F j‖` and its summed bound
  have hper_row : ∀ j ≤ J1,
      ‖F j‖ ≤ C_tail * a ^ (-(3 : ℝ)) * MΦ +
        ∑ m ∈ Finset.range (K + 1),
          (6 : ℝ)⁻¹ ^ m * (16 * C_sh * D (j + m) * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
    intro j hj
    have htri := norm_add_le
      (F j - ∑ m ∈ Finset.range (K + 1), c j m * (((q0 : ℂ)⁻¹ ^ m) * H j m))
      (∑ m ∈ Finset.range (K + 1), c j m * (((q0 : ℂ)⁻¹ ^ m) * H j m))
    rw [sub_add_cancel] at htri
    refine htri.trans (add_le_add (htail j hj) ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm_mem => ?_)
    have hm : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
    rw [norm_mul]
    have h1 := hc_norm j hj m hm
    have h2 := hsh_norm j hj m hm
    have h3 := habs_sh (j + m)
    have hlam0 := airyLambda_nonneg ha_pos (j + m)
    have h1le : (1 : ℝ) ≤ 1 + airyLambda a (j + m) + airyLambda a (j + m) ^ 2 := by
      nlinarith only [hlam0, sq_nonneg (airyLambda a (j + m))]
    have hDr0 := hD0 (j + m)
    calc ‖c j m‖ * ‖((q0 : ℂ)⁻¹ ^ m) * H j m‖
        ≤ (4 * (6 : ℝ)⁻¹ ^ m * Real.exp (7 * airyLambda a (j + m) * R)) *
            (C_sh * D (j + m) * Real.exp (C_sh * R ^ (3 / 2 : ℝ) - c_sh * airyLambda a (j + m) ^ 2 * √R)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (4 * (6 : ℝ)⁻¹ ^ m * C_sh * D (j + m)) *
            (1 * Real.exp ((C_sh * R ^ (3 / 2 : ℝ) - c_sh * airyLambda a (j + m) ^ 2 * √R) +
              7 * airyLambda a (j + m) * R)) := by rw [Real.exp_add]; ring
      _ ≤ (4 * (6 : ℝ)⁻¹ ^ m * C_sh * D (j + m)) * (4 * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (mul_le_mul_of_nonneg_right h1le (Real.exp_pos _).le).trans h3
      _ = (6 : ℝ)⁻¹ ^ m * (16 * C_sh * D (j + m) * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by ring
  have hsum_U :
      ∑ j ∈ Finset.range (J1 + 1),
        (C_tail * a ^ (-(3 : ℝ)) * MΦ +
          ∑ m ∈ Finset.range (K + 1),
            (6 : ℝ)⁻¹ ^ m * (16 * C_sh * D (j + m) * Real.exp (E_exp * R ^ (3 / 2 : ℝ)))) ≤
      C_sup * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
    calc ∑ j ∈ Finset.range (J1 + 1),
            (C_tail * a ^ (-(3 : ℝ)) * MΦ +
              ∑ m ∈ Finset.range (K + 1),
                (6 : ℝ)⁻¹ ^ m * (16 * C_sh * D (j + m) * Real.exp (E_exp * R ^ (3 / 2 : ℝ))))
        = ((J1 + 1 : ℕ) : ℝ) * (C_tail * a ^ (-(3 : ℝ)) * MΦ) +
            ∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
              (6 : ℝ)⁻¹ ^ m * (16 * C_sh * D (j + m) * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ C_tail * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) +
            ∑ r ∈ Finset.range (J1 + K + 1), ∑ m ∈ Finset.range (K + 1),
              (6 : ℝ)⁻¹ ^ m * (16 * C_sh * D r * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
          refine add_le_add ?_ (double_sum_diag_le_column
            (f := fun r m => (6 : ℝ)⁻¹ ^ m * (16 * C_sh * D r * Real.exp (E_exp * R ^ (3 / 2 : ℝ))))
            fun r m => by have := hD0 r; positivity)
          calc ((J1 + 1 : ℕ) : ℝ) * (C_tail * a ^ (-(3 : ℝ)) * MΦ)
              = C_tail * (((J1 + 1 : ℕ) : ℝ) * a ^ (-(3 : ℝ))) * MΦ * 1 := by ring
            _ ≤ C_tail * 1 * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
                have h1 := hJ1_tail.trans ha_inv2_le1
                gcongr
            _ = C_tail * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by ring
      _ = C_tail * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) +
            (∑ m ∈ Finset.range (K + 1), (6 : ℝ)⁻¹ ^ m) *
              (16 * C_sh * (∑ r ∈ Finset.range (J1 + K + 1), D r) *
                Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
          congr 1
          rw [Finset.sum_comm]
          simp_rw [sum_mul_factor_r, ← Finset.sum_mul]
      _ ≤ C_tail * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) +
            (6 / 5 : ℝ) * (16 * C_sh * (C_D * MΦ) * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
          have hsumD_nn : 0 ≤ ∑ r ∈ Finset.range (J1 + K + 1), D r :=
            Finset.sum_nonneg fun r _ => hD0 r
          have h65 := sum_inv_six_pow_le (K + 1)
          gcongr
      _ ≤ C_sup * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
          dsimp only [C_sup]
          have hnn : 0 ≤ C_sh * C_D * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by positivity
          nlinarith only [hnn]
  -- (3) Tapered column-frozen matching bound: `S_F - T2 + (T2 - T3) + (T3 - T4) + (T4 - S_H)`
  set g : ℕ → ℝ := fun j => airyChi C1 a j * θ (airyLambda a j)
  set wt : ℕ → ℝ := fun j => airyOmega C1 a j * θ (airyLambda a j)
  have hwt_eq : ∀ j : ℕ, wt j = airyW j * g j := fun j => by
    dsimp only [wt, g, airyOmega]; ring
  have hwt01 : ∀ j : ℕ, 0 ≤ wt j ∧ wt j ≤ 1 := fun j => by
    have hw0 := airyOmega_nonneg C1 a j
    have hw1 := airyOmega_le_one C1 a j
    have ht := hθ01 _ (airyLambda_nonneg ha_pos j)
    exact ⟨mul_nonneg hw0 ht.1, by nlinarith only [hw0, hw1, ht.1, ht.2]⟩
  have hwt_zero : ∀ j : ℕ, J1 < j → ((wt j : ℝ) : ℂ) = 0 := fun j hj => by
    dsimp only [wt]
    rw [airyOmega_eq_zero_of_ge hJ (by omega), zero_mul, Complex.ofReal_zero]
  set S_F : ℂ := ∑ j ∈ Finset.range (J1 + 1), ((wt j : ℝ) : ℂ) * F j
  set T2 : ℂ := ∑ j ∈ Finset.range (J1 + 1), ((wt j : ℝ) : ℂ) *
    ∑ m ∈ Finset.range (K + 1), c j m * H (j + m) 0
  set T3 : ℂ := ∑ j ∈ Finset.range (J1 + 1), ((wt j : ℝ) : ℂ) *
    ∑ m ∈ Finset.range (K + 1), airyLinJetCoeff (airyLambda a j) u m * H (j + m) 0
  set T4 : ℂ := ∑ j ∈ Finset.range (J1 + 1), ((wt j : ℝ) : ℂ) *
    ∑ m ∈ Finset.range (K + 1), airyLinJetCoeff (airyLambda a (j + m)) u m * H (j + m) 0
  set S_H : ℂ := ∑ j ∈ Finset.range (J1 + 1), ((wt j : ℝ) : ℂ) * H j 0
  -- Difference A: `‖S_F - T2‖ ≤ C_trunc a^{-1/3} MΦ exp(...)`
  have hdiffA : ‖S_F - T2‖ ≤
      C_trunc * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
    have hsub : S_F - T2 = ∑ j ∈ Finset.range (J1 + 1),
        ((wt j : ℝ) : ℂ) * (F j - ∑ m ∈ Finset.range (K + 1), c j m * H (j + m) 0) := by
      dsimp only [S_F, T2]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsub]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans hpart_trunc)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwt01 j).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hwt01 j).2
  -- Unweighted jet-difference bound: `∑_j ∑_m ‖(c j m - p_m(λ_j, u)) * H (j + m) 0‖ ≤ 15 C_jet C_inv C_D a^{-1/3} MΦ exp(...)`
  have hjet_unwt : ∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
        ‖(c j m - airyLinJetCoeff (airyLambda a j) u m) * H (j + m) 0‖ ≤
      (15 * C_jet * C_inv * C_D) * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
    have hterm : ∀ j ∈ Finset.range (J1 + 1), ∀ m ∈ Finset.range (K + 1),
        ‖(c j m - airyLinJetCoeff (airyLambda a j) u m) * H (j + m) 0‖ ≤
          (6 : ℝ)⁻¹ ^ m *
            (12 * C_jet * C_inv * a ^ (-(1 / 3 : ℝ)) * D (j + m) *
              Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := fun j hj_m m hm_m => by
      have hj : j ≤ J1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_m)
      have hm : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_m)
      have hr : j + m ≤ J1 + K := Nat.add_le_add hj hm
      rw [norm_mul]
      have h1 := hc_sub_p j hj m hm
      have h2 := hH_inv (j + m) hr
      have h3 := habs_inv (j + m)
      have hlam_j := airyLambda_nonneg ha_pos j
      have hlam_r := airyLambda_nonneg ha_pos (j + m)
      have hlam_le : airyLambda a j ≤ airyLambda a (j + m) := by
        unfold airyLambda
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right j m) (airyEps_pos ha_pos).le
      have hpoly : airyLambda a j ^ 2 * R + airyLambda a j * R ^ (3 / 2 : ℝ) ≤
          (1 + airyLambda a (j + m) + airyLambda a (j + m) ^ 2) * Real.exp (R ^ (3 / 2 : ℝ)) := by
        have hsq : airyLambda a j ^ 2 ≤ airyLambda a (j + m) ^ 2 :=
          pow_le_pow_left₀ hlam_j hlam_le 2
        have hsum_lam : airyLambda a j ^ 2 + airyLambda a j ≤
            1 + airyLambda a (j + m) + airyLambda a (j + m) ^ 2 := by linarith only [hsq, hlam_le]
        calc airyLambda a j ^ 2 * R + airyLambda a j * R ^ (3 / 2 : ℝ)
            ≤ airyLambda a j ^ 2 * R ^ (3 / 2 : ℝ) + airyLambda a j * R ^ (3 / 2 : ℝ) := by
              have := mul_le_mul_of_nonneg_left hR_le_R32 (sq_nonneg (airyLambda a j))
              linarith only [this]
          _ = (airyLambda a j ^ 2 + airyLambda a j) * R ^ (3 / 2 : ℝ) := by ring
          _ ≤ (1 + airyLambda a (j + m) + airyLambda a (j + m) ^ 2) * Real.exp (R ^ (3 / 2 : ℝ)) :=
              mul_le_mul hsum_lam hR32_le_exp hR32_nn (by positivity)
      have hexp_j : Real.exp (1 + 7 * airyLambda a j * R) ≤
          3 * Real.exp (7 * airyLambda a (j + m) * R) := by
        rw [Real.exp_add]
        exact mul_le_mul hexp1_le3 (Real.exp_le_exp.2 (by nlinarith only [hlam_le, hR0]))
          (Real.exp_pos _).le (by norm_num)
      have hDr0 := hD0 (j + m)
      calc ‖c j m - airyLinJetCoeff (airyLambda a j) u m‖ * ‖H (j + m) 0‖
          ≤ ((6 : ℝ)⁻¹ ^ m * (C_jet * a ^ (-(1 / 3 : ℝ)) *
                (airyLambda a j ^ 2 * R + airyLambda a j * R ^ (3 / 2 : ℝ))) *
                Real.exp (1 + 7 * airyLambda a j * R)) *
              (C_inv * D (j + m) *
                Real.exp (C_inv * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a (j + m) ^ 2 * √R)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ ≤ ((6 : ℝ)⁻¹ ^ m * (C_jet * a ^ (-(1 / 3 : ℝ)) *
              ((1 + airyLambda a (j + m) + airyLambda a (j + m) ^ 2) * Real.exp (R ^ (3 / 2 : ℝ)))) *
              (3 * Real.exp (7 * airyLambda a (j + m) * R))) *
            (C_inv * D (j + m) *
              Real.exp (C_inv * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a (j + m) ^ 2 * √R)) := by gcongr
        _ = (3 * (6 : ℝ)⁻¹ ^ m * C_jet * C_inv * a ^ (-(1 / 3 : ℝ)) * D (j + m)) *
              ((1 + airyLambda a (j + m) + airyLambda a (j + m) ^ 2) *
                Real.exp ((C_inv * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a (j + m) ^ 2 * √R) +
                  7 * airyLambda a (j + m) * R + R ^ (3 / 2 : ℝ))) := by
            rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ (3 * (6 : ℝ)⁻¹ ^ m * C_jet * C_inv * a ^ (-(1 / 3 : ℝ)) * D (j + m)) *
              (4 * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (6 : ℝ)⁻¹ ^ m *
              (12 * C_jet * C_inv * a ^ (-(1 / 3 : ℝ)) * D (j + m) *
                Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by ring
    calc ∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
            ‖(c j m - airyLinJetCoeff (airyLambda a j) u m) * H (j + m) 0‖
        ≤ ∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
            (6 : ℝ)⁻¹ ^ m *
              (12 * C_jet * C_inv * a ^ (-(1 / 3 : ℝ)) * D (j + m) *
                Real.exp (E_exp * R ^ (3 / 2 : ℝ))) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun m hm => hterm j hj m hm
      _ ≤ ∑ r ∈ Finset.range (J1 + K + 1), ∑ m ∈ Finset.range (K + 1),
            (6 : ℝ)⁻¹ ^ m *
              (12 * C_jet * C_inv * a ^ (-(1 / 3 : ℝ)) * D r *
                Real.exp (E_exp * R ^ (3 / 2 : ℝ))) :=
          double_sum_diag_le_column
            (f := fun r m => (6 : ℝ)⁻¹ ^ m *
              (12 * C_jet * C_inv * a ^ (-(1 / 3 : ℝ)) * D r * Real.exp (E_exp * R ^ (3 / 2 : ℝ))))
            fun r m => by have := hD0 r; positivity
      _ = (∑ m ∈ Finset.range (K + 1), (6 : ℝ)⁻¹ ^ m) *
            (12 * C_jet * C_inv * a ^ (-(1 / 3 : ℝ)) * (∑ r ∈ Finset.range (J1 + K + 1), D r) *
              Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
          rw [Finset.sum_comm]
          simp_rw [sum_mul_factor_r, ← Finset.sum_mul]
      _ ≤ (6 / 5 : ℝ) * (12 * C_jet * C_inv * a ^ (-(1 / 3 : ℝ)) * (C_D * MΦ) *
            Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
          have hsumD_nn : 0 ≤ ∑ r ∈ Finset.range (J1 + K + 1), D r :=
            Finset.sum_nonneg fun r _ => hD0 r
          have h65 := sum_inv_six_pow_le (K + 1)
          gcongr
      _ ≤ (15 * C_jet * C_inv * C_D) * a ^ (-(1 / 3 : ℝ)) * MΦ *
            Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
          have hnn : 0 ≤ C_jet * C_inv * C_D * a ^ (-(1 / 3 : ℝ)) * MΦ *
              Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by positivity
          nlinarith only [hnn]
  -- Difference B: `‖T2 - T3‖ ≤ 15 C_jet C_inv C_D a^{-1/3} MΦ exp(...)`
  have hdiffB : ‖T2 - T3‖ ≤
      (15 * C_jet * C_inv * C_D) * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
    have hsub : T2 - T3 = ∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
        ((wt j : ℝ) : ℂ) * ((c j m - airyLinJetCoeff (airyLambda a j) u m) * H (j + m) 0) := by
      dsimp only [T2, T3]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsub]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_))).trans hjet_unwt
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwt01 j).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hwt01 j).2
  -- Difference C: `‖T3 - T4‖ ≤ 84 C_eps C_inv C_D a^{-1/3} MΦ exp(...)`
  have hdiffC : ‖T3 - T4‖ ≤
      (84 * C_eps * C_inv * C_D) * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
    have hsub : T3 - T4 = ∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
        ((wt j : ℝ) : ℂ) *
          ((airyLinJetCoeff (airyLambda a j) u m - airyLinJetCoeff (airyLambda a (j + m)) u m) *
            H (j + m) 0) := by
      dsimp only [T3, T4]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsub]
    have hterm : ∀ j ∈ Finset.range (J1 + 1), ∀ m ∈ Finset.range (K + 1),
        ‖((wt j : ℝ) : ℂ) *
          ((airyLinJetCoeff (airyLambda a j) u m - airyLinJetCoeff (airyLambda a (j + m)) u m) *
            H (j + m) 0)‖ ≤
          (m : ℝ) * (6 : ℝ)⁻¹ ^ m *
            (84 * C_eps * C_inv * a ^ (-(1 / 3 : ℝ)) * D (j + m) *
              Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := fun j hj_m m hm_m => by
      have hj : j ≤ J1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_m)
      have hm : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_m)
      have hr : j + m ≤ J1 + K := Nat.add_le_add hj hm
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwt01 j).1]
      have h1 := norm_airyLinJetCoeff_sub_le ha_pos j m hu
      have h2 := hH_inv (j + m) hr
      have h3 := habs_inv (j + m)
      have hlam_r := airyLambda_nonneg ha_pos (j + m)
      have h1le : (1 : ℝ) ≤ 1 + airyLambda a (j + m) + airyLambda a (j + m) ^ 2 := by
        nlinarith only [hlam_r, sq_nonneg (airyLambda a (j + m))]
      have hsh1 := hshift_eps_le1 m hm
      have hexp_sh : Real.exp (7 * (m : ℝ) * airyEps a * R + 7 * airyLambda a (j + m) * R) ≤
          3 * Real.exp (7 * airyLambda a (j + m) * R) := by
        rw [Real.exp_add]
        exact mul_le_mul ((Real.exp_le_exp.2 hsh1).trans hexp1_le3) le_rfl (Real.exp_pos _).le (by norm_num)
      have hDr0 := hD0 (j + m)
      have hε0 := airyEps_pos ha_pos
      calc wt j * (‖airyLinJetCoeff (airyLambda a j) u m - airyLinJetCoeff (airyLambda a (j + m)) u m‖ *
              ‖H (j + m) 0‖)
          ≤ 1 * (((6 : ℝ)⁻¹ ^ m * (7 * (m : ℝ) * airyEps a * R) *
                Real.exp (7 * (m : ℝ) * airyEps a * R + 7 * airyLambda a (j + m) * R)) *
              (C_inv * D (j + m) *
                Real.exp (C_inv * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a (j + m) ^ 2 * √R))) := by
            refine mul_le_mul (hwt01 j).2 (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
        _ ≤ ((6 : ℝ)⁻¹ ^ m * (7 * (m : ℝ) * (C_eps * a ^ (-(1 / 3 : ℝ))) * Real.exp (R ^ (3 / 2 : ℝ))) *
              (3 * Real.exp (7 * airyLambda a (j + m) * R))) *
            (C_inv * D (j + m) *
              Real.exp (C_inv * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a (j + m) ^ 2 * √R)) := by
            rw [one_mul]; gcongr
        _ = (21 * (m : ℝ) * (6 : ℝ)⁻¹ ^ m * C_eps * C_inv * a ^ (-(1 / 3 : ℝ)) * D (j + m)) *
              (1 * Real.exp ((C_inv * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a (j + m) ^ 2 * √R) +
                7 * airyLambda a (j + m) * R + R ^ (3 / 2 : ℝ))) := by
            rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ (21 * (m : ℝ) * (6 : ℝ)⁻¹ ^ m * C_eps * C_inv * a ^ (-(1 / 3 : ℝ)) * D (j + m)) *
              (4 * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (mul_le_mul_of_nonneg_right h1le (Real.exp_pos _).le).trans h3
        _ = (m : ℝ) * (6 : ℝ)⁻¹ ^ m *
              (84 * C_eps * C_inv * a ^ (-(1 / 3 : ℝ)) * D (j + m) *
                Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by ring
    calc ‖∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
            ((wt j : ℝ) : ℂ) *
              ((airyLinJetCoeff (airyLambda a j) u m - airyLinJetCoeff (airyLambda a (j + m)) u m) *
                H (j + m) 0)‖
        ≤ ∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
            (m : ℝ) * (6 : ℝ)⁻¹ ^ m *
              (84 * C_eps * C_inv * a ^ (-(1 / 3 : ℝ)) * D (j + m) *
                Real.exp (E_exp * R ^ (3 / 2 : ℝ))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => hterm j hj m hm))
      _ ≤ ∑ r ∈ Finset.range (J1 + K + 1), ∑ m ∈ Finset.range (K + 1),
            (m : ℝ) * (6 : ℝ)⁻¹ ^ m *
              (84 * C_eps * C_inv * a ^ (-(1 / 3 : ℝ)) * D r *
                Real.exp (E_exp * R ^ (3 / 2 : ℝ))) :=
          double_sum_diag_le_column
            (f := fun r m => (m : ℝ) * (6 : ℝ)⁻¹ ^ m *
              (84 * C_eps * C_inv * a ^ (-(1 / 3 : ℝ)) * D r * Real.exp (E_exp * R ^ (3 / 2 : ℝ))))
            fun r m => by have := hD0 r; positivity
      _ = (∑ m ∈ Finset.range (K + 1), (m : ℝ) * (6 : ℝ)⁻¹ ^ m) *
            (84 * C_eps * C_inv * a ^ (-(1 / 3 : ℝ)) * (∑ r ∈ Finset.range (J1 + K + 1), D r) *
              Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
          rw [Finset.sum_comm]
          simp_rw [sum_mul_factor_r, ← Finset.sum_mul]
      _ ≤ 1 * (84 * C_eps * C_inv * a ^ (-(1 / 3 : ℝ)) * (C_D * MΦ) *
            Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
          have hsumD_nn : 0 ≤ ∑ r ∈ Finset.range (J1 + K + 1), D r :=
            Finset.sum_nonneg fun r _ => hD0 r
          have hsm := sum_mul_inv_six_pow_le (K + 1)
          gcongr
      _ = (84 * C_eps * C_inv * C_D) * a ^ (-(1 / 3 : ℝ)) * MΦ *
            Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by ring
  -- Difference D: `‖T4 - S_H‖ ≤ 4 C_col (1 + Lθ) C_inv C_D a^{-1/3} MΦ exp(...)`
  have hdiffD : ‖T4 - S_H‖ ≤
      (4 * C_col * C_inv * C_D) * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * MΦ *
        Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
    have hT4_eq : T4 = ∑ r ∈ Finset.range (J1 + K + 1),
        (∑ m ∈ Finset.range (min r K + 1),
          ((wt (r - m) : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m) * H r 0 := by
      have h1 : T4 = ∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
          ((wt j : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a (j + m)) u m * H (j + m) 0 := by
        dsimp only [T4]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [h1]
      exact double_sum_reindex_column hwt_zero (fun r m => airyLinJetCoeff (airyLambda a r) u m)
        (fun r => H r 0)
    have hSH_eq : S_H = ∑ r ∈ Finset.range (J1 + K + 1), ((wt r : ℝ) : ℂ) * H r 0 := by
      dsimp only [S_H]
      have hlen : J1 + K + 1 = (J1 + 1) + K := by omega
      conv_rhs => rw [hlen, Finset.sum_range_add]
      have hzero : ∑ k ∈ Finset.range K, ((wt (J1 + 1 + k) : ℝ) : ℂ) * H (J1 + 1 + k) 0 = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hwt_zero _ (by omega), zero_mul]
      rw [hzero, add_zero]
    rw [hT4_eq, hSH_eq, ← Finset.sum_sub_distrib]
    have hterm_r : ∀ r ∈ Finset.range (J1 + K + 1),
        ‖(∑ m ∈ Finset.range (min r K + 1),
            ((wt (r - m) : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m) * H r 0 -
          ((wt r : ℝ) : ℂ) * H r 0‖ ≤
        (4 * C_col * C_inv * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) *
          D r := fun r hr_mem => by
      have hr_le : r ≤ J1 + K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
      rw [← sub_mul, norm_mul]
      cases r with
      | zero =>
        have hmin0 : min 0 K = 0 := Nat.min_eq_left (Nat.zero_le K)
        have hlam0 : airyLambda a 0 = 0 := by unfold airyLambda; simp
        rw [hmin0, hlam0, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
          airyLinJetCoeff_zero_zero, mul_one, sub_self, norm_zero, zero_mul]
        have := hD0 0; positivity
      | succ r' =>
        have hr1 : 1 ≤ r' + 1 := Nat.succ_pos r'
        have hbr := frozen_column_bracket_le (C1 := C1) ha_pos hJ hR0 hθ01 hθlip (K := K) hr1 hu
        have hbr' :
            ‖(∑ m ∈ Finset.range (min (r' + 1) K + 1),
                ((wt (r' + 1 - m) : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a (r' + 1)) u m) -
              ((wt (r' + 1) : ℝ) : ℂ)‖ ≤
              (C_col * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * R) *
                Real.exp (7 * airyLambda a (r' + 1) * R) := by
          simp_rw [hwt_eq]
          exact hbr.trans (mul_le_mul_of_nonneg_right hcol_rate (Real.exp_pos _).le)
        have h2 := hH_inv (r' + 1) hr_le
        have h3 := habs_inv (r' + 1)
        have hlam0 := airyLambda_nonneg ha_pos (r' + 1)
        have h1le : (1 : ℝ) ≤ 1 + airyLambda a (r' + 1) + airyLambda a (r' + 1) ^ 2 := by
          nlinarith only [hlam0, sq_nonneg (airyLambda a (r' + 1))]
        have hDr0 := hD0 (r' + 1)
        calc ‖(∑ m ∈ Finset.range (min (r' + 1) K + 1),
                  ((wt (r' + 1 - m) : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a (r' + 1)) u m) -
                ((wt (r' + 1) : ℝ) : ℂ)‖ * ‖H (r' + 1) 0‖
            ≤ ((C_col * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * R) *
                  Real.exp (7 * airyLambda a (r' + 1) * R)) *
                (C_inv * D (r' + 1) *
                  Real.exp (C_inv * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a (r' + 1) ^ 2 * √R)) :=
              mul_le_mul hbr' h2 (norm_nonneg _) (by positivity)
          _ ≤ ((C_col * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * Real.exp (R ^ (3 / 2 : ℝ))) *
                  Real.exp (7 * airyLambda a (r' + 1) * R)) *
                (C_inv * D (r' + 1) *
                  Real.exp (C_inv * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a (r' + 1) ^ 2 * √R)) := by
              gcongr
          _ = (C_col * C_inv * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * D (r' + 1)) *
                (1 * Real.exp ((C_inv * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a (r' + 1) ^ 2 * √R) +
                  7 * airyLambda a (r' + 1) * R + R ^ (3 / 2 : ℝ))) := by
              rw [Real.exp_add, Real.exp_add]; ring
          _ ≤ (C_col * C_inv * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * D (r' + 1)) *
                (4 * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact (mul_le_mul_of_nonneg_right h1le (Real.exp_pos _).le).trans h3
          _ = (4 * C_col * C_inv * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) *
                Real.exp (E_exp * R ^ (3 / 2 : ℝ))) * D (r' + 1) := by ring
    calc ‖∑ r ∈ Finset.range (J1 + K + 1),
            ((∑ m ∈ Finset.range (min r K + 1),
                ((wt (r - m) : ℝ) : ℂ) * airyLinJetCoeff (airyLambda a r) u m) * H r 0 -
              ((wt r : ℝ) : ℂ) * H r 0)‖
        ≤ ∑ r ∈ Finset.range (J1 + K + 1),
            (4 * C_col * C_inv * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) *
              Real.exp (E_exp * R ^ (3 / 2 : ℝ))) * D r :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_r)
      _ = (4 * C_col * C_inv * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) *
            ∑ r ∈ Finset.range (J1 + K + 1), D r := by rw [← Finset.mul_sum]
      _ ≤ (4 * C_col * C_inv * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) *
            (C_D * MΦ) := mul_le_mul_of_nonneg_left hD_sum (by positivity)
      _ = (4 * C_col * C_inv * C_D) * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * MΦ *
            Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by ring
  -- Combine A, B, C, D by triangle inequality
  have hS_match : ‖S_F - S_H‖ ≤
      C_avg * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
    have htele : S_F - S_H = ((S_F - T2) + (T2 - T3)) + ((T3 - T4) + (T4 - S_H)) := by ring
    rw [htele]
    have htri := (norm_add_le ((S_F - T2) + (T2 - T3)) ((T3 - T4) + (T4 - S_H))).trans
      (add_le_add (norm_add_le (S_F - T2) (T2 - T3)) (norm_add_le (T3 - T4) (T4 - S_H)))
    have hL1 : 1 ≤ 1 + Lθ := by linarith
    have hA' : ‖S_F - T2‖ ≤ C_trunc * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
      refine hdiffA.trans ?_
      have hnn : 0 ≤ C_trunc * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by positivity
      nlinarith only [hnn, hL1]
    have hB' : ‖T2 - T3‖ ≤ (15 * C_jet * C_inv * C_D) * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * MΦ *
        Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
      refine hdiffB.trans ?_
      have hnn : 0 ≤ (15 * C_jet * C_inv * C_D) * a ^ (-(1 / 3 : ℝ)) * MΦ *
          Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by positivity
      nlinarith only [hnn, hL1]
    have hC' : ‖T3 - T4‖ ≤ (84 * C_eps * C_inv * C_D) * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * MΦ *
        Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
      refine hdiffC.trans ?_
      have hnn : 0 ≤ (84 * C_eps * C_inv * C_D) * a ^ (-(1 / 3 : ℝ)) * MΦ *
          Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by positivity
      nlinarith only [hnn, hL1]
    have hsum_eq :
        C_trunc * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) +
        (15 * C_jet * C_inv * C_D) * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) +
        ((84 * C_eps * C_inv * C_D) * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) +
        (4 * C_col * C_inv * C_D) * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) =
        C_avg * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
      dsimp only [C_avg]; ring
    linarith only [htri, hA', hB', hC', hdiffD, hsum_eq]
  -- (4) Low-spin (`λ_j ≤ d`) arbitrary-subweight bound (no smooth taper needed; `spinnotes:L8a`)
  have hlow_spin : ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ {v : ℕ → ℝ}, (∀ j, 0 ≤ v j ∧ v j ≤ 1) →
      ‖∑ j ∈ Finset.range (J1 + 1),
          (if airyLambda a j ≤ d then ((v j : ℝ) : ℂ) * F j else 0) -
        ∑ j ∈ Finset.range (J1 + 1),
          (if airyLambda a j ≤ d then ((v j : ℝ) : ℂ) * H j 0 else 0)‖ ≤
        (C_trunc + (15 * C_jet + 10) * C_inv * C_D) * (a ^ (-(1 / 3 : ℝ)) + d) * MΦ *
          Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) := by
    intro d hd hd1 v hv
    let w : ℕ → ℝ := fun j => if airyLambda a j ≤ d then v j else 0
    have hw01 : ∀ j, 0 ≤ w j ∧ w j ≤ 1 := fun j => by
      dsimp only [w]; split_ifs; exact hv j; exact ⟨le_rfl, zero_le_one⟩
    have hEqF : ∑ j ∈ Finset.range (J1 + 1),
        (if airyLambda a j ≤ d then ((v j : ℝ) : ℂ) * F j else 0) =
        ∑ j ∈ Finset.range (J1 + 1), ((w j : ℝ) : ℂ) * F j :=
      Finset.sum_congr rfl fun j _ => by dsimp only [w]; split_ifs <;> simp
    have hEqH : ∑ j ∈ Finset.range (J1 + 1),
        (if airyLambda a j ≤ d then ((v j : ℝ) : ℂ) * H j 0 else 0) =
        ∑ j ∈ Finset.range (J1 + 1), ((w j : ℝ) : ℂ) * H j 0 :=
      Finset.sum_congr rfl fun j _ => by dsimp only [w]; split_ifs <;> simp
    rw [hEqF, hEqH]
    set SFw : ℂ := ∑ j ∈ Finset.range (J1 + 1), ((w j : ℝ) : ℂ) * F j
    set T2w : ℂ := ∑ j ∈ Finset.range (J1 + 1), ((w j : ℝ) : ℂ) *
      ∑ m ∈ Finset.range (K + 1), c j m * H (j + m) 0
    set T3w : ℂ := ∑ j ∈ Finset.range (J1 + 1), ((w j : ℝ) : ℂ) *
      ∑ m ∈ Finset.range (K + 1), airyLinJetCoeff (airyLambda a j) u m * H (j + m) 0
    set SHw : ℂ := ∑ j ∈ Finset.range (J1 + 1), ((w j : ℝ) : ℂ) * H j 0
    have hA : ‖SFw - T2w‖ ≤ C_trunc * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
      have hsub : SFw - T2w = ∑ j ∈ Finset.range (J1 + 1),
          ((w j : ℝ) : ℂ) * (F j - ∑ m ∈ Finset.range (K + 1), c j m * H (j + m) 0) := by
        dsimp only [SFw, T2w]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans hpart_trunc)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw01 j).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw01 j).2
    have hB : ‖T2w - T3w‖ ≤
        (15 * C_jet * C_inv * C_D) * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
      have hsub : T2w - T3w = ∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
          ((w j : ℝ) : ℂ) * ((c j m - airyLinJetCoeff (airyLambda a j) u m) * H (j + m) 0) := by
        dsimp only [T2w, T3w]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [hsub]
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_))).trans hjet_unwt
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw01 j).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw01 j).2
    -- `T3w - SHw`: split `m = 0` (`p_0(λ_j, u) - 1 = exp(λ_j u) - 1`) and `1 ≤ m ≤ K` (`norm_airyLinJetCoeff_pos_le`)
    have hCinv_le_E : C_inv ≤ E_exp := by
      have : 0 ≤ 16 / cmin + 1 := by positivity
      dsimp only [E_exp]; linarith only [le_max_right C_sh C_inv, this]
    have hH_simple : ∀ r ≤ J1 + K, ‖H r 0‖ ≤ C_inv * D r * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := fun r hr => by
      have h1 := hH_inv r hr
      have hsub_le : C_inv * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a r ^ 2 * √R ≤ E_exp * R ^ (3 / 2 : ℝ) := by
        have hnn : 0 ≤ c_inv * airyLambda a r ^ 2 * √R := by positivity
        have h2 := mul_le_mul_of_nonneg_right hCinv_le_E hR32_nn
        linarith only [hnn, h2]
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hsub_le) (mul_nonneg hC_inv.le (hD0 r)))
    have hRexp7 : R * Real.exp (7 * R) ≤ Real.exp (8 * R ^ (3 / 2 : ℝ)) := by
      have h1 : Real.exp (7 * R) ≤ Real.exp (7 * R ^ (3 / 2 : ℝ)) :=
        Real.exp_le_exp.2 (by linarith only [hR_le_R32])
      calc R * Real.exp (7 * R) ≤ Real.exp (R ^ (3 / 2 : ℝ)) * Real.exp (7 * R ^ (3 / 2 : ℝ)) :=
            mul_le_mul hR_le_exp h1 (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (8 * R ^ (3 / 2 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hRexp1 : R * Real.exp R ≤ Real.exp (8 * R ^ (3 / 2 : ℝ)) :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hR0])) hR0).trans hRexp7
    have hsplit3 : T3w - SHw =
        (∑ j ∈ Finset.range (J1 + 1),
          ((w j : ℝ) : ℂ) * ((airyLinJetCoeff (airyLambda a j) u 0 - 1) * H j 0)) +
        (∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
          if m = 0 then (0 : ℂ) else ((w j : ℝ) : ℂ) * (airyLinJetCoeff (airyLambda a j) u m * H (j + m) 0)) := by
      dsimp only [T3w, SHw]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsum_m : ∑ m ∈ Finset.range (K + 1),
            (if m = 0 then (0 : ℂ) else ((w j : ℝ) : ℂ) * (airyLinJetCoeff (airyLambda a j) u m * H (j + m) 0)) =
          ((w j : ℝ) : ℂ) * (∑ m ∈ Finset.range (K + 1), airyLinJetCoeff (airyLambda a j) u m * H (j + m) 0) -
            ((w j : ℝ) : ℂ) * (airyLinJetCoeff (airyLambda a j) u 0 * H j 0) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', mul_add, add_zero, add_sub_cancel_right]
        simp only [↓reduceIte, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [hsum_m]; ring
    have hT3_m0 : ‖∑ j ∈ Finset.range (J1 + 1),
          ((w j : ℝ) : ℂ) * ((airyLinJetCoeff (airyLambda a j) u 0 - 1) * H j 0)‖ ≤
        (1 * C_inv * C_D) * d * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) := by
      have hterm0 : ∀ j ∈ Finset.range (J1 + 1),
          ‖((w j : ℝ) : ℂ) * ((airyLinJetCoeff (airyLambda a j) u 0 - 1) * H j 0)‖ ≤
            (d * C_inv * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ))) * D j := fun j hj_m => by
        have hj : j ≤ J1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_m)
        by_cases hlam : airyLambda a j ≤ d
        · have hlam0 := airyLambda_nonneg ha_pos j
          have hp0 : airyLinJetCoeff (airyLambda a j) u 0 = Complex.exp (((airyLambda a j : ℝ) : ℂ) * u) := by
            unfold airyLinJetCoeff; simp
          have harg : ‖((airyLambda a j : ℝ) : ℂ) * u‖ ≤ d * R := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0]
            exact mul_le_mul hlam hu (norm_nonneg u) hd.le
          have hp0_bd : ‖airyLinJetCoeff (airyLambda a j) u 0 - 1‖ ≤ d * Real.exp (8 * R ^ (3 / 2 : ℝ)) := by
            rw [hp0]
            calc ‖Complex.exp (((airyLambda a j : ℝ) : ℂ) * u) - 1‖
                ≤ ‖((airyLambda a j : ℝ) : ℂ) * u‖ * Real.exp ‖((airyLambda a j : ℝ) : ℂ) * u‖ :=
                  norm_exp_sub_one_le_mul_exp _
              _ ≤ (d * R) * Real.exp (d * R) :=
                  mul_le_mul harg (Real.exp_le_exp.2 harg) (Real.exp_pos _).le (by positivity)
              _ ≤ (d * R) * Real.exp R :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith only [hd1, hR0])) (by positivity)
              _ = d * (R * Real.exp R) := by ring
              _ ≤ d * Real.exp (8 * R ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hRexp1 hd.le
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw01 j).1]
          calc w j * (‖airyLinJetCoeff (airyLambda a j) u 0 - 1‖ * ‖H j 0‖)
              ≤ 1 * ((d * Real.exp (8 * R ^ (3 / 2 : ℝ))) *
                  (C_inv * D j * Real.exp (E_exp * R ^ (3 / 2 : ℝ)))) :=
                mul_le_mul (hw01 j).2 (mul_le_mul hp0_bd (hH_simple j (by omega)) (norm_nonneg _)
                  (by positivity)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
            _ = (d * C_inv * (Real.exp (E_exp * R ^ (3 / 2 : ℝ)) * Real.exp (8 * R ^ (3 / 2 : ℝ)))) * D j := by
                ring
            _ = (d * C_inv * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ))) * D j := by
                rw [← Real.exp_add]; congr 3; ring
        · have hw0 : w j = 0 := by simp [w, hlam]
          rw [hw0, Complex.ofReal_zero, zero_mul, norm_zero]
          have := hD0 j; positivity
      have hsumD_le : ∑ j ∈ Finset.range (J1 + 1), D j ≤ C_D * MΦ := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : J1 + 1 ≤ J1 + K + 1))
          fun r _ _ => hD0 r).trans hD_sum
      calc ‖∑ j ∈ Finset.range (J1 + 1),
              ((w j : ℝ) : ℂ) * ((airyLinJetCoeff (airyLambda a j) u 0 - 1) * H j 0)‖
          ≤ ∑ j ∈ Finset.range (J1 + 1),
              (d * C_inv * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ))) * D j :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hterm0)
        _ = (d * C_inv * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ))) * ∑ j ∈ Finset.range (J1 + 1), D j := by
            rw [← Finset.mul_sum]
        _ ≤ (d * C_inv * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ))) * (C_D * MΦ) :=
            mul_le_mul_of_nonneg_left hsumD_le (by positivity)
        _ = (1 * C_inv * C_D) * d * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) := by ring
    have hT3_mpos : ‖∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
          if m = 0 then (0 : ℂ) else ((w j : ℝ) : ℂ) * (airyLinJetCoeff (airyLambda a j) u m * H (j + m) 0)‖ ≤
        (9 * C_inv * C_D) * d * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) := by
      have hterm1 : ∀ j ∈ Finset.range (J1 + 1), ∀ m ∈ Finset.range (K + 1),
          ‖if m = 0 then (0 : ℂ) else ((w j : ℝ) : ℂ) * (airyLinJetCoeff (airyLambda a j) u m * H (j + m) 0)‖ ≤
            (6 : ℝ)⁻¹ ^ m * (7 * d * C_inv * D (j + m) * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ))) := by
        intro j hj_m m hm_m
        have hj : j ≤ J1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_m)
        have hm : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_m)
        by_cases hm0 : m = 0
        · simp only [hm0, ↓reduceIte, norm_zero]; have := hD0 (j + 0); positivity
        · simp only [hm0, ↓reduceIte]
          by_cases hlam : airyLambda a j ≤ d
          · have hlam0 := airyLambda_nonneg ha_pos j
            have hp_bd := norm_airyLinJetCoeff_pos_le hlam0 hu (Nat.one_le_iff_ne_zero.mpr hm0)
            have hp_bd' : ‖airyLinJetCoeff (airyLambda a j) u m‖ ≤
                (6 : ℝ)⁻¹ ^ m * (7 * d) * Real.exp (8 * R ^ (3 / 2 : ℝ)) := by
              calc ‖airyLinJetCoeff (airyLambda a j) u m‖
                  ≤ (6 : ℝ)⁻¹ ^ m * (7 * airyLambda a j * R) * Real.exp (7 * airyLambda a j * R) := hp_bd
                _ ≤ (6 : ℝ)⁻¹ ^ m * (7 * d * R) * Real.exp (7 * R) := by
                    have h1 : 7 * airyLambda a j * R ≤ 7 * d * R := by nlinarith only [hlam, hR0]
                    have h2 : 7 * airyLambda a j * R ≤ 7 * R := by nlinarith only [hlam, hd1, hR0]
                    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
                      (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (by positivity)
                _ = (6 : ℝ)⁻¹ ^ m * (7 * d) * (R * Real.exp (7 * R)) := by ring
                _ ≤ (6 : ℝ)⁻¹ ^ m * (7 * d) * Real.exp (8 * R ^ (3 / 2 : ℝ)) :=
                    mul_le_mul_of_nonneg_left hRexp7 (by positivity)
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw01 j).1]
            calc w j * (‖airyLinJetCoeff (airyLambda a j) u m‖ * ‖H (j + m) 0‖)
                ≤ 1 * (((6 : ℝ)⁻¹ ^ m * (7 * d) * Real.exp (8 * R ^ (3 / 2 : ℝ))) *
                    (C_inv * D (j + m) * Real.exp (E_exp * R ^ (3 / 2 : ℝ)))) :=
                  mul_le_mul (hw01 j).2 (mul_le_mul hp_bd' (hH_simple (j + m) (Nat.add_le_add hj hm))
                    (norm_nonneg _) (by positivity)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
              _ = (6 : ℝ)⁻¹ ^ m * (7 * d * C_inv * D (j + m) *
                    (Real.exp (E_exp * R ^ (3 / 2 : ℝ)) * Real.exp (8 * R ^ (3 / 2 : ℝ)))) := by ring
              _ = (6 : ℝ)⁻¹ ^ m * (7 * d * C_inv * D (j + m) * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ))) := by
                  rw [← Real.exp_add]; congr 3; ring
          · have hw0 : w j = 0 := by simp [w, hlam]
            rw [hw0, Complex.ofReal_zero, zero_mul, norm_zero]
            have := hD0 (j + m); positivity
      calc ‖∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
              if m = 0 then (0 : ℂ) else ((w j : ℝ) : ℂ) * (airyLinJetCoeff (airyLambda a j) u m * H (j + m) 0)‖
          ≤ ∑ j ∈ Finset.range (J1 + 1), ∑ m ∈ Finset.range (K + 1),
              (6 : ℝ)⁻¹ ^ m * (7 * d * C_inv * D (j + m) * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ))) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => hterm1 j hj m hm))
        _ ≤ ∑ r ∈ Finset.range (J1 + K + 1), ∑ m ∈ Finset.range (K + 1),
              (6 : ℝ)⁻¹ ^ m * (7 * d * C_inv * D r * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ))) :=
            double_sum_diag_le_column
              (f := fun r m => (6 : ℝ)⁻¹ ^ m * (7 * d * C_inv * D r * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ))))
              fun r m => by have := hD0 r; positivity
        _ = (∑ m ∈ Finset.range (K + 1), (6 : ℝ)⁻¹ ^ m) *
              (7 * d * C_inv * (∑ r ∈ Finset.range (J1 + K + 1), D r) *
                Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ))) := by
            rw [Finset.sum_comm]
            simp_rw [sum_mul_factor_r, ← Finset.sum_mul]
        _ ≤ (6 / 5 : ℝ) * (7 * d * C_inv * (C_D * MΦ) * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ))) := by
            have hsumD_nn : 0 ≤ ∑ r ∈ Finset.range (J1 + K + 1), D r := Finset.sum_nonneg fun r _ => hD0 r
            have h65 := sum_inv_six_pow_le (K + 1)
            gcongr
        _ ≤ (9 * C_inv * C_D) * d * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) := by
            have hnn : 0 ≤ C_inv * C_D * d * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) := by positivity
            nlinarith only [hnn]
    have hE_le8 : Real.exp (E_exp * R ^ (3 / 2 : ℝ)) ≤ Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) :=
      Real.exp_le_exp.2 (by nlinarith only [hR32_nn])
    have htele : SFw - SHw = (SFw - T2w) + (T2w - T3w) + (T3w - SHw) := by ring
    rw [htele]
    have hT3_le : ‖T3w - SHw‖ ≤
        (10 * C_inv * C_D) * d * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) := by
      rw [hsplit3]
      have h1 := (norm_add_le _ _).trans (add_le_add hT3_m0 hT3_mpos)
      linarith only [h1]
    have htri : ‖(SFw - T2w) + (T2w - T3w) + (T3w - SHw)‖ ≤
        ‖SFw - T2w‖ + ‖T2w - T3w‖ + ‖T3w - SHw‖ :=
      (norm_add_le ((SFw - T2w) + (T2w - T3w)) (T3w - SHw)).trans
        (add_le_add (norm_add_le (SFw - T2w) (T2w - T3w)) le_rfl)
    have hA' : ‖SFw - T2w‖ ≤ C_trunc * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) :=
      hA.trans (mul_le_mul_of_nonneg_left hE_le8 (by positivity))
    have hB' : ‖T2w - T3w‖ ≤ (15 * C_jet * C_inv * C_D) * a ^ (-(1 / 3 : ℝ)) * MΦ *
        Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) :=
      hB.trans (mul_le_mul_of_nonneg_left hE_le8 (by positivity))
    have hnn1 : 0 ≤ C_trunc * d * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) := by positivity
    have hnn2 : 0 ≤ (15 * C_jet * C_inv * C_D) * d * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) := by
      positivity
    have hnn3 : 0 ≤ (10 * C_inv * C_D) * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) := by
      positivity
    have hrhs : (C_trunc + (15 * C_jet + 10) * C_inv * C_D) * (a ^ (-(1 / 3 : ℝ)) + d) * MΦ *
          Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) =
        C_trunc * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) +
        (15 * C_jet * C_inv * C_D) * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) +
        (10 * C_inv * C_D) * d * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) +
        C_trunc * d * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) +
        (15 * C_jet * C_inv * C_D) * d * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) +
        (10 * C_inv * C_D) * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp ((E_exp + 8) * R ^ (3 / 2 : ℝ)) := by ring
    linarith only [htri, hA', hB', hT3_le, hnn1, hnn2, hnn3, hrhs]
  exact ⟨hpart_trunc, hper_row, hsum_U, hS_match, hlow_spin⟩

/-- Auxiliary version of `spinZ_L7_raw_average_at` also returning the untapered low-spin
arbitrary-subweight matching bound (`spinnotes:L8a`, lines 1503–1516). -/
private theorem spinZ_L7_raw_average_at_aux (E_enc : SpinZEnclosures) {C1 : ℝ} (hC1 : 0 < C1) :
    ∃ a₀ C : ℝ, 100 ≤ a₀ ∧ 0 < C ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ : ℕ},
        6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ (Real.log a) ^ (2 / 3 : ℝ) →
        ∃ U : ℕ → ℝ,
          (∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), U j ≤
            C * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (C * R ^ (3 / 2 : ℝ))) ∧
          ∀ {u : ℂ}, ‖u‖ ≤ R →
          ∀ {ζ : ℕ → ℂ},
            (∀ j ≤ 2 * airyJMax C1 a,
              0 ≤ (ζ j).re ∧
              (ζ j) ^ 2 = chartSq (btOf kappaStar ((j : ℝ) / (2 * a)))
                ((btOf kappaStar ((j : ℝ) / (2 * a)) : ℂ) - airyB a ((j : ℝ) / (2 * a)) u)) →
            (∀ j ≤ 2 * airyJMax C1 a, ‖airyFTildeAt a Φ N μ j u (ζ j)‖ ≤ U j) ∧
            (∀ {θ : ℝ → ℝ} {Lθ : ℝ}, 0 ≤ Lθ →
              (∀ x : ℝ, 0 ≤ x → 0 ≤ θ x ∧ θ x ≤ 1) →
              (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |θ x - θ y| ≤ Lθ * |x - y|) →
              ‖∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
                  ((airyOmega C1 a j * θ (airyLambda a j) : ℝ) : ℂ) *
                    airyFTildeAt a Φ N μ j u (ζ j) -
                ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
                  ((airyOmega C1 a j * θ (airyLambda a j) : ℝ) : ℂ) *
                    airyHShifted a Φ N μ j 0 u‖ ≤
                C * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) *
                  (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
                  Real.exp (C * R ^ (3 / 2 : ℝ))) ∧
            (∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ {v : ℕ → ℝ}, (∀ j, 0 ≤ v j ∧ v j ≤ 1) →
              ‖∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
                  (if airyLambda a j ≤ d then ((v j : ℝ) : ℂ) * airyFTildeAt a Φ N μ j u (ζ j) else 0) -
                ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
                  (if airyLambda a j ≤ d then ((v j : ℝ) : ℂ) * airyHShifted a Φ N μ j 0 u else 0)‖ ≤
                C * (a ^ (-(1 / 3 : ℝ)) + d) *
                  (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
                  Real.exp (C * R ^ (3 / 2 : ℝ))) := by
  obtain ⟨Cs_sh, hCs_sh, hShift⟩ := spinZ_L7_shifted_row_diff E_enc hC1
  obtain ⟨Cs_tl, hCs_tl, hTail⟩ := spinZ_L7_forward_tail E_enc hC1
  obtain ⟨Cs_p4, hCs_p4, hPart4⟩ := spinZ_L7_part4 E_enc (by norm_num : (0 : ℝ) < 4) hC1
  obtain ⟨δ_jet, ρ_jet, C_jet, hδ_jet, hρ_jet, hC_jet, hJet⟩ := spinZ_L7_part2_disc
  obtain ⟨a_j2, CJ1, _, hCJ1, hJ2⟩ := airyJ2_div_two_a_le hC1 one_pos
  have hcg := cg_pos; have hαC := airyAlphaConst_pos
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  -- Pick one fixed `Cstar` satisfying all three L.7 thresholds plus `6^{-K_n} ≤ a^{-1}`
  set Cstar : ℝ := max (max (max Cs_sh Cs_tl) Cs_p4) (1 / Real.log 6 + 1)
  have hCstar_sh : Cs_sh ≤ Cstar :=
    ((le_max_left Cs_sh Cs_tl).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hCstar_tl : Cs_tl ≤ Cstar :=
    ((le_max_right Cs_sh Cs_tl).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hCstar_p4 : Cs_p4 ≤ Cstar :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hCstar_log6 : 1 / Real.log 6 ≤ Cstar :=
    (by linarith : 1 / Real.log 6 ≤ 1 / Real.log 6 + 1).trans (le_max_right _ _)
  have hCstar_pos : 0 < Cstar := hCs_sh.trans_le hCstar_sh
  obtain ⟨a_sh, C_sh, c_sh, ha_sh100, hC_sh, hc_sh, hSh_bd⟩ := hShift hCstar_sh
  obtain ⟨a_tl, C_tail, ha_tl100, hC_tail, hTl_bd⟩ := hTail hCstar_tl
  obtain ⟨a_p4, C_p4, c_inv, _, _, ha_p4100, hC_p4, hc_inv, _, _, hP4_bd⟩ := hPart4 hCstar_p4
  -- Fixed dimensionless constants for `ε`, `λ_j`, `E_rem`, and column error rate
  set C_eps : ℝ := cg * (π * √2 / (2 * betaTip * (12 : ℝ) ^ (2 / 3 : ℝ)))
  have hC_eps : 0 < C_eps := by have := Real.pi_pos; have := betaTip_pos; positivity
  set C_lam : ℝ := cg * airyAlphaConst * CJ1
  have hC_lam : 0 < C_lam := by positivity
  set K_rem : ℝ := C_jet * (C_lam ^ 2 + C_lam) * 16 ^ (4 / 3 : ℝ)
  set K_eps : ℝ := 7 * (12 * Cstar + 1) * C_eps * 4
  set C_col : ℝ := C1⁻¹ + 15 * C_eps + 1
  have hC_col : 0 < C_col := by positivity
  -- Threshold `a₀`
  set a_base : ℝ := max (max a_sh a_tl) (max a_p4 (max a_j2 (Real.exp 1)))
  set a_par1 : ℝ := max ((2 * CJ1 / δ_jet) ^ 6) ((4 / ρ_jet) ^ 3)
  set a_par2 : ℝ := max (64 : ℝ) ((4 * C1 + 3) ^ 6)
  set a_par3 : ℝ := max ((K_rem + 1) ^ 4) ((K_eps + 1) ^ 4)
  set a₀ : ℝ := max (max a_base a_par1) (max a_par2 a_par3)
  have ha₀100 : 100 ≤ a₀ :=
    ha_sh100.trans ((le_max_left a_sh a_tl).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  -- Combined constants from `average_telescoping_core`
  set cmin : ℝ := min c_sh c_inv
  have hcmin_pos : 0 < cmin := lt_min hc_sh hc_inv
  set E_exp : ℝ := max C_sh C_p4 + 16 / cmin + 1
  set C_trunc : ℝ := C_tail + 16 * C_sh * C_p4
  set C_sup : ℝ := C_tail + 20 * C_sh * C_p4
  set C_avg : ℝ := C_trunc + (15 * C_jet + 84 * C_eps + 4 * C_col) * C_p4 * C_p4
  set C_low : ℝ := C_trunc + (15 * C_jet + 10) * C_p4 * C_p4
  set C : ℝ := max (max (max C_sup C_avg) C_low) (E_exp + 8)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < E_exp + 8) (le_max_right _ _)
  refine ⟨a₀, C, ha₀100, hC_pos, ?_⟩
  intro a ha N μ hN hN1 hμ hNμ Φ hΦ R hR1 hR_log
  have ha_base : a_base ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha
  have ha_par1 : a_par1 ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
  have ha_par2 : a_par2 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have ha_par3 : a_par3 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have ha_sh : a_sh ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha_base
  have ha_tl : a_tl ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha_base
  have ha_p4 : a_p4 ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha_base)
  have ha_j2 : a_j2 ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ha_base))
  have hae : Real.exp 1 ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ha_base))
  have ha100 : 100 ≤ a := ha₀100.trans ha
  have ha_ge1 : 1 ≤ a := by linarith only [ha100]
  have ha_pos : 0 < a := by linarith only [ha100]
  have hlog1 : 1 ≤ Real.log a := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) hae
  have hlog0 : 0 ≤ Real.log a := by linarith only [hlog1]
  have hR0 : 0 ≤ R := by linarith only [hR1]
  have hR32_nn : 0 ≤ R ^ (3 / 2 : ℝ) := Real.rpow_nonneg hR0 _
  set MΦ : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hMΦ0 : 0 ≤ MΦ := integral_nonneg fun _ => abs_nonneg _
  -- Elementary log-vs-power inequalities
  have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
    have := log_le_rpow_div_avg ha_ge1 (by norm_num : (0 : ℝ) < 1 / 2); linarith
  have hlog_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
    norm_num at h1
    have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hlog_23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 4 * a ^ (1 / 3 : ℝ) := by
    have hsq : (Real.log a) ^ (2 / 3 : ℝ) = ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0]; norm_num
    rw [hsq]
    have hsq2 : (2 * a ^ (1 / 6 : ℝ)) ^ 2 = 4 * a ^ (1 / 3 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]; norm_num
    rw [← hsq2]; exact pow_le_pow_left₀ (by positivity) hlog_13 2
  have hlog_112 : Real.log a ≤ 12 * a ^ (1 / 12 : ℝ) := by
    have := log_le_rpow_div_avg ha_ge1 (by norm_num : (0 : ℝ) < 1 / 12); linarith
  have hlog_116 : Real.log a ≤ 16 * a ^ (1 / 16 : ℝ) := by
    have := log_le_rpow_div_avg ha_ge1 (by norm_num : (0 : ℝ) < 1 / 16); linarith
  -- `1 ≤ airyJMax C1 a`, `2 * airyJMax C1 a + 1 ≤ a`, and `J_max⁻¹ ≤ C1⁻¹ a^{-2/3}`
  have hJmax_ge : C1 * a ^ (2 / 3 : ℝ) ≤ (airyJMax C1 a : ℝ) := by
    have hlog13_ge1 : (1 : ℝ) ≤ (Real.log a) ^ (1 / 3 : ℝ) := Real.one_le_rpow hlog1 (by norm_num)
    have h1 : C1 * a ^ (2 / 3 : ℝ) ≤ C1 * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by
      have : 0 ≤ C1 * a ^ (2 / 3 : ℝ) := by positivity
      nlinarith only [this, hlog13_ge1]
    exact h1.trans (Nat.le_ceil _)
  have hJ1_ge1 : 1 ≤ airyJMax C1 a := by
    have hpos : (0 : ℝ) < C1 * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by
      have : 0 < Real.log a := by linarith only [hlog1]
      positivity
    unfold airyJMax; exact Nat.ceil_pos.mpr hpos
  have hJ1_le_a : ((2 * airyJMax C1 a + 1 : ℕ) : ℝ) ≤ a := by
    have hJlt : (airyJMax C1 a : ℝ) < C1 * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hbase : 4 * C1 + 3 ≤ a ^ (1 / 6 : ℝ) := by
      rw [one_div]
      exact rpow_inv_nat_ge_of_pow_le (n := 6) (by positivity) (by norm_num)
        ((le_max_right (64 : ℝ) _).trans ha_par2)
    have ha56 : (1 : ℝ) ≤ a ^ (5 / 6 : ℝ) := Real.one_le_rpow ha_ge1 (by norm_num)
    have hp1 : a ^ (2 / 3 : ℝ) * a ^ (1 / 6 : ℝ) = a ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have hp2 : a ^ (1 / 6 : ℝ) * a ^ (5 / 6 : ℝ) = a := by
      rw [← Real.rpow_add ha_pos]; norm_num
    push_cast
    calc 2 * (airyJMax C1 a : ℝ) + 1
        ≤ 2 * (C1 * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) + 1) + 1 := by linarith only [hJlt]
      _ ≤ 2 * (C1 * a ^ (2 / 3 : ℝ) * (2 * a ^ (1 / 6 : ℝ))) + 3 := by
          have : 0 ≤ C1 * a ^ (2 / 3 : ℝ) := by positivity
          nlinarith only [this, hlog_13]
      _ = 4 * C1 * (a ^ (2 / 3 : ℝ) * a ^ (1 / 6 : ℝ)) + 3 := by ring
      _ ≤ 4 * C1 * a ^ (5 / 6 : ℝ) + 3 * a ^ (5 / 6 : ℝ) := by rw [hp1]; nlinarith only [ha56]
      _ = (4 * C1 + 3) * a ^ (5 / 6 : ℝ) := by ring
      _ ≤ a ^ (1 / 6 : ℝ) * a ^ (5 / 6 : ℝ) := mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = a := hp2
  -- Extract Part 4 bounds at `a`
  obtain ⟨hD_sum, hDamp_p4, _, _⟩ := hP4_bd ha_p4 hN hN1 hμ hNμ hΦ
  -- `ε` and column rate bounds
  have heps_eq : airyEps a = C_eps * a ^ (-(2 / 3 : ℝ)) := rfl
  have ha_23_le_13 : a ^ (-(2 / 3 : ℝ)) ≤ a ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num)
  have heps_le : airyEps a ≤ C_eps * a ^ (-(1 / 3 : ℝ)) := by
    rw [heps_eq]; exact mul_le_mul_of_nonneg_left ha_23_le_13 hC_eps.le
  have h6K_le : (6 : ℝ)⁻¹ ^ airyKn Cstar a ≤ a ^ (-(1 / 3 : ℝ)) := by
    have hK_ge : Cstar * Real.log a ≤ (airyKn Cstar a : ℝ) := Nat.le_ceil _
    have h1 : (6 : ℝ)⁻¹ ^ airyKn Cstar a = Real.exp (-((airyKn Cstar a : ℝ) * Real.log 6)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < (6 : ℝ)⁻¹),
        Real.log_inv]; ring_nf
    have h2 : 1 ≤ Cstar * Real.log 6 := (div_le_iff₀ hlog6_pos).mp hCstar_log6
    have h3 : (1 / 3 : ℝ) * Real.log a ≤ (airyKn Cstar a : ℝ) * Real.log 6 := by
      calc (1 / 3 : ℝ) * Real.log a ≤ 1 * Real.log a := by nlinarith only [hlog0]
        _ ≤ (Cstar * Real.log 6) * Real.log a := mul_le_mul_of_nonneg_right h2 hlog0
        _ = (Cstar * Real.log a) * Real.log 6 := by ring
        _ ≤ (airyKn Cstar a : ℝ) * Real.log 6 := mul_le_mul_of_nonneg_right hK_ge hlog6_pos.le
    rw [h1, Real.rpow_def_of_pos ha_pos]
    exact Real.exp_le_exp.2 (by linarith only [h3])
  have hJinv_le : (airyJMax C1 a : ℝ)⁻¹ ≤ C1⁻¹ * a ^ (-(1 / 3 : ℝ)) := by
    have h1 : (airyJMax C1 a : ℝ)⁻¹ ≤ (C1 * a ^ (2 / 3 : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hJmax_ge
    rw [mul_inv, ← Real.rpow_neg ha_pos.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ha_23_le_13 (by positivity))
  -- Parameter smallness for `spinZ_L7_part2_disc`, `hErem_le1`, and `hshift_eps_le1`
  have hΔ_jet : ∀ j ≤ 2 * airyJMax C1 a, (j : ℝ) / (2 * a) ≤ δ_jet := fun j hj => by
    have hj_J2 : j ≤ airyJ2 C1 1 a := by unfold airyJ2; omega
    have hΔ_bd := hJ2 ha_j2 hj_J2
    have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have h1 : (j : ℝ) / (2 * a) ≤ 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) := by
      calc (j : ℝ) / (2 * a) ≤ CJ1 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by
            linarith only [hΔ_bd]
        _ ≤ CJ1 * (a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_13 (by positivity)) hCJ1.le
        _ = 2 * CJ1 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
        _ = 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
    have hbase : 2 * CJ1 / δ_jet ≤ a ^ (1 / 6 : ℝ) := by
      rw [one_div]
      exact rpow_inv_nat_ge_of_pow_le (n := 6) (by positivity) (by norm_num)
        ((le_max_left _ _).trans ha_par1)
    rw [div_le_iff₀ hδ_jet] at hbase
    have h2 : 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) ≤ δ_jet := by
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith only [hbase]
    exact h1.trans h2
  have hR_rho_jet : a ^ (-(2 / 3 : ℝ)) * R ≤ ρ_jet := by
    have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have h1 : a ^ (-(2 / 3 : ℝ)) * R ≤ 4 * a ^ (-(1 / 3 : ℝ)) := by
      calc a ^ (-(2 / 3 : ℝ)) * R ≤ a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hR_log (by positivity)
        _ ≤ a ^ (-(2 / 3 : ℝ)) * (4 * a ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_23 (by positivity)
        _ = 4 * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
        _ = 4 * a ^ (-(1 / 3 : ℝ)) := by rw [hp]
    have hbase : 4 / ρ_jet ≤ a ^ (1 / 3 : ℝ) := by
      rw [one_div]
      exact rpow_inv_nat_ge_of_pow_le (n := 3) (by positivity) (by norm_num)
        ((le_max_right _ _).trans ha_par1)
    rw [div_le_iff₀ hρ_jet] at hbase
    have h2 : 4 * a ^ (-(1 / 3 : ℝ)) ≤ ρ_jet := by
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith only [hbase]
    exact h1.trans h2
  have hR_le_a23 : R ≤ a ^ (2 / 3 : ℝ) := by
    have h64 : (64 : ℝ) ≤ a := (le_max_left (64 : ℝ) _).trans ha_par2
    have h4le : (4 : ℝ) ≤ a ^ (1 / 3 : ℝ) := by
      rw [one_div]
      exact rpow_inv_nat_ge_of_pow_le (n := 3) (by norm_num) (by norm_num)
        (by linarith only [h64] : (4 : ℝ) ^ 3 ≤ a)
    have hp : a ^ (1 / 3 : ℝ) * a ^ (1 / 3 : ℝ) = a ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    calc R ≤ (Real.log a) ^ (2 / 3 : ℝ) := hR_log
      _ ≤ 4 * a ^ (1 / 3 : ℝ) := hlog_23
      _ ≤ a ^ (1 / 3 : ℝ) * a ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right h4le (by positivity)
      _ = a ^ (2 / 3 : ℝ) := hp
  have hlam_J1 : ∀ j ≤ 2 * airyJMax C1 a, airyLambda a j ≤ C_lam * (Real.log a) ^ (1 / 3 : ℝ) := fun j hj => by
    have hj_J2 : j ≤ airyJ2 C1 1 a := by unfold airyJ2; omega
    have hΔ_bd := hJ2 ha_j2 hj_J2
    have h1 := airy_linear_coeff_eq ha_pos j
    rw [airyAlpha_eq_const ha_pos] at h1
    have hp : a * a ^ (-(2 / 3 : ℝ)) * a ^ (-(1 / 3 : ℝ)) = 1 := by
      calc a * a ^ (-(2 / 3 : ℝ)) * a ^ (-(1 / 3 : ℝ))
          = a ^ (1 : ℝ) * (a ^ (-(2 / 3 : ℝ)) * a ^ (-(1 / 3 : ℝ))) := by rw [Real.rpow_one]; ring
        _ = a ^ ((1 : ℝ) + (-(2 / 3 : ℝ) + -(1 / 3 : ℝ))) := by
            rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]
        _ = 1 := by norm_num
    calc airyLambda a j
        = a * ((j : ℝ) / (2 * a)) * (cg * (airyAlphaConst * a ^ (-(2 / 3 : ℝ)))) := by
          linarith only [h1]
      _ ≤ a * (CJ1 * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) *
            (cg * (airyAlphaConst * a ^ (-(2 / 3 : ℝ)))) := by gcongr
      _ = C_lam * (a * a ^ (-(2 / 3 : ℝ)) * a ^ (-(1 / 3 : ℝ))) * (Real.log a) ^ (1 / 3 : ℝ) := by
          dsimp only [C_lam]; ring
      _ = C_lam * (Real.log a) ^ (1 / 3 : ℝ) := by rw [hp, mul_one]
  have hErem_le1 : ∀ j ≤ 2 * airyJMax C1 a,
      C_jet * a ^ (-(1 / 3 : ℝ)) * (airyLambda a j ^ 2 * R + airyLambda a j * R ^ (3 / 2 : ℝ)) ≤ 1 := by
    intro j hj
    have hlam_bd := hlam_J1 j hj
    have hlam0 := airyLambda_nonneg ha_pos j
    have hlog43_1 : ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 * (Real.log a) ^ (2 / 3 : ℝ) = (Real.log a) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0, ← Real.rpow_add (by linarith only [hlog1])]; norm_num
    have hlog43_2 : (Real.log a) ^ (1 / 3 : ℝ) * ((Real.log a) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
        (Real.log a) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_mul hlog0, ← Real.rpow_add (by linarith only [hlog1])]; norm_num
    have hlog43_bd : (Real.log a) ^ (4 / 3 : ℝ) ≤ 16 ^ (4 / 3 : ℝ) * a ^ (1 / 12 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlog0 hlog_116 (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
      norm_num at h1; exact h1
    have hR32_bd : R ^ (3 / 2 : ℝ) ≤ ((Real.log a) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hR0 hR_log (by norm_num)
    have h1 : airyLambda a j ^ 2 * R + airyLambda a j * R ^ (3 / 2 : ℝ) ≤
        (C_lam ^ 2 + C_lam) * (Real.log a) ^ (4 / 3 : ℝ) := by
      have ht1 : airyLambda a j ^ 2 * R ≤ C_lam ^ 2 * (Real.log a) ^ (4 / 3 : ℝ) := by
        calc airyLambda a j ^ 2 * R
            ≤ (C_lam * (Real.log a) ^ (1 / 3 : ℝ)) ^ 2 * (Real.log a) ^ (2 / 3 : ℝ) :=
              mul_le_mul (pow_le_pow_left₀ hlam0 hlam_bd 2) hR_log hR0 (by positivity)
          _ = C_lam ^ 2 * (((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 * (Real.log a) ^ (2 / 3 : ℝ)) := by ring
          _ = C_lam ^ 2 * (Real.log a) ^ (4 / 3 : ℝ) := by rw [hlog43_1]
      have ht2 : airyLambda a j * R ^ (3 / 2 : ℝ) ≤ C_lam * (Real.log a) ^ (4 / 3 : ℝ) := by
        calc airyLambda a j * R ^ (3 / 2 : ℝ)
            ≤ (C_lam * (Real.log a) ^ (1 / 3 : ℝ)) * ((Real.log a) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
              mul_le_mul hlam_bd hR32_bd hR32_nn (by positivity)
          _ = C_lam * ((Real.log a) ^ (1 / 3 : ℝ) * ((Real.log a) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) := by ring
          _ = C_lam * (Real.log a) ^ (4 / 3 : ℝ) := by rw [hlog43_2]
      linarith only [ht1, ht2]
    have hbase : K_rem ≤ a ^ (1 / 4 : ℝ) := by
      have hle : K_rem + 1 ≤ a ^ (1 / 4 : ℝ) := by
        rw [one_div]
        exact rpow_inv_nat_ge_of_pow_le (n := 4) (by positivity) (by norm_num)
          ((le_max_left _ _).trans ha_par3)
      linarith only [hle]
    have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 12 : ℝ) = a ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    calc C_jet * a ^ (-(1 / 3 : ℝ)) * (airyLambda a j ^ 2 * R + airyLambda a j * R ^ (3 / 2 : ℝ))
        ≤ C_jet * a ^ (-(1 / 3 : ℝ)) * ((C_lam ^ 2 + C_lam) * (Real.log a) ^ (4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ C_jet * a ^ (-(1 / 3 : ℝ)) * ((C_lam ^ 2 + C_lam) * (16 ^ (4 / 3 : ℝ) * a ^ (1 / 12 : ℝ))) := by
          gcongr
      _ = K_rem * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 12 : ℝ)) := by dsimp only [K_rem]; ring
      _ = K_rem * a ^ (-(1 / 4 : ℝ)) := by rw [hp]
      _ ≤ 1 := by
          rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos ha_pos _)]
          exact hbase
  have hshift_eps_le1 : ∀ m ≤ airyKn Cstar a, 7 * (m : ℝ) * airyEps a * R ≤ 1 := by
    intro m hm
    have hm_real : (m : ℝ) ≤ (12 * Cstar + 1) * a ^ (1 / 12 : ℝ) := by
      have h1 : (m : ℝ) ≤ (airyKn Cstar a : ℝ) := by exact_mod_cast hm
      have h2 : (airyKn Cstar a : ℝ) < Cstar * Real.log a + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hCstar_pos.le hlog0)
      have ha112 : (1 : ℝ) ≤ a ^ (1 / 12 : ℝ) := Real.one_le_rpow ha_ge1 (by norm_num)
      nlinarith only [h1, h2, hlog_112, hCstar_pos, ha112]
    have hbase : K_eps ≤ a ^ (1 / 4 : ℝ) := by
      have hle : K_eps + 1 ≤ a ^ (1 / 4 : ℝ) := by
        rw [one_div]
        exact rpow_inv_nat_ge_of_pow_le (n := 4) (by positivity) (by norm_num)
          ((le_max_right _ _).trans ha_par3)
      linarith only [hle]
    have hp : a ^ (1 / 12 : ℝ) * a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 4 : ℝ)) := by
      calc a ^ (1 / 12 : ℝ) * a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)
          = a ^ ((1 / 12 : ℝ) + -(2 / 3 : ℝ) + (1 / 3 : ℝ)) := by
            rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]
        _ = a ^ (-(1 / 4 : ℝ)) := by norm_num
    rw [heps_eq]
    calc 7 * (m : ℝ) * (C_eps * a ^ (-(2 / 3 : ℝ))) * R
        ≤ 7 * ((12 * Cstar + 1) * a ^ (1 / 12 : ℝ)) * (C_eps * a ^ (-(2 / 3 : ℝ))) *
            (4 * a ^ (1 / 3 : ℝ)) := by
          have hR_4 := hR_log.trans hlog_23
          gcongr
      _ = K_eps * (a ^ (1 / 12 : ℝ) * a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by
          dsimp only [K_eps]; ring
      _ = K_eps * a ^ (-(1 / 4 : ℝ)) := by rw [hp]
      _ ≤ 1 := by
          rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos ha_pos _)]
          exact hbase
  -- Define the `u`-independent per-row majorant `U`
  set U : ℕ → ℝ := fun j =>
    C_tail * a ^ (-(3 : ℝ)) * MΦ +
      ∑ m ∈ Finset.range (airyKn Cstar a + 1),
        (6 : ℝ)⁻¹ ^ m * (16 * C_sh * airyD a Φ N μ Cstar (j + m) * Real.exp (E_exp * R ^ (3 / 2 : ℝ)))
  -- Prove the summed bound on `U` once (using `average_telescoping_core` or direct calculation)
  have hU_sum : ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), U j ≤
      C * MΦ * Real.exp (C * R ^ (3 / 2 : ℝ)) := by
    have hE_le : E_exp ≤ C := (by linarith : E_exp ≤ E_exp + 8).trans (le_max_right _ _)
    have hCsup_le : C_sup ≤ C :=
      ((le_max_left C_sup C_avg).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hJ1_tail : ((2 * airyJMax C1 a + 1 : ℕ) : ℝ) * a ^ (-(3 : ℝ)) ≤ 1 := by
      have hp : a * a ^ (-(3 : ℝ)) = a ^ (-(2 : ℝ)) := by
        rw [show a * a ^ (-(3 : ℝ)) = a ^ (1 : ℝ) * a ^ (-(3 : ℝ)) by rw [Real.rpow_one],
          ← Real.rpow_add ha_pos]; norm_num
      have h2 : a ^ (-(2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg ha_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow ha_ge1 (by norm_num))
      calc ((2 * airyJMax C1 a + 1 : ℕ) : ℝ) * a ^ (-(3 : ℝ))
          ≤ a * a ^ (-(3 : ℝ)) := mul_le_mul_of_nonneg_right hJ1_le_a (by positivity)
        _ = a ^ (-(2 : ℝ)) := hp
        _ ≤ 1 := h2
    have hE1 : (1 : ℝ) ≤ Real.exp (E_exp * R ^ (3 / 2 : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by positivity) hR32_nn)
    have h1 : ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), U j ≤
        C_sup * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
      dsimp only [U]
      calc ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
              (C_tail * a ^ (-(3 : ℝ)) * MΦ +
                ∑ m ∈ Finset.range (airyKn Cstar a + 1),
                  (6 : ℝ)⁻¹ ^ m * (16 * C_sh * airyD a Φ N μ Cstar (j + m) *
                    Real.exp (E_exp * R ^ (3 / 2 : ℝ))))
          = ((2 * airyJMax C1 a + 1 : ℕ) : ℝ) * (C_tail * a ^ (-(3 : ℝ)) * MΦ) +
              ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), ∑ m ∈ Finset.range (airyKn Cstar a + 1),
                (6 : ℝ)⁻¹ ^ m * (16 * C_sh * airyD a Φ N μ Cstar (j + m) *
                  Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ C_tail * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) +
              ∑ r ∈ Finset.range (2 * airyJMax C1 a + airyKn Cstar a + 1),
                ∑ m ∈ Finset.range (airyKn Cstar a + 1),
                  (6 : ℝ)⁻¹ ^ m * (16 * C_sh * airyD a Φ N μ Cstar r *
                    Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
            refine add_le_add ?_ (double_sum_diag_le_column
              (f := fun r m => (6 : ℝ)⁻¹ ^ m * (16 * C_sh * airyD a Φ N μ Cstar r *
                Real.exp (E_exp * R ^ (3 / 2 : ℝ))))
              fun r m => by have := airyD_nonneg ha_pos.le Φ N μ Cstar r; positivity)
            calc ((2 * airyJMax C1 a + 1 : ℕ) : ℝ) * (C_tail * a ^ (-(3 : ℝ)) * MΦ)
                = C_tail * (((2 * airyJMax C1 a + 1 : ℕ) : ℝ) * a ^ (-(3 : ℝ))) * MΦ * 1 := by ring
              _ ≤ C_tail * 1 * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by gcongr
              _ = C_tail * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by ring
        _ = C_tail * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) +
              (∑ m ∈ Finset.range (airyKn Cstar a + 1), (6 : ℝ)⁻¹ ^ m) *
                (16 * C_sh * (∑ r ∈ Finset.range (2 * airyJMax C1 a + airyKn Cstar a + 1),
                  airyD a Φ N μ Cstar r) * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
            congr 1
            rw [Finset.sum_comm]
            simp_rw [sum_mul_factor_r, ← Finset.sum_mul]
        _ ≤ C_tail * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) +
              (6 / 5 : ℝ) * (16 * C_sh * (C_p4 * MΦ) * Real.exp (E_exp * R ^ (3 / 2 : ℝ))) := by
            have hsumD_nn : 0 ≤ ∑ r ∈ Finset.range (2 * airyJMax C1 a + airyKn Cstar a + 1),
                airyD a Φ N μ Cstar r :=
              Finset.sum_nonneg fun r _ => airyD_nonneg ha_pos.le Φ N μ Cstar r
            have h65 := sum_inv_six_pow_le (airyKn Cstar a + 1)
            gcongr
        _ ≤ C_sup * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by
            dsimp only [C_sup]
            have hnn : 0 ≤ C_sh * C_p4 * MΦ * Real.exp (E_exp * R ^ (3 / 2 : ℝ)) := by positivity
            nlinarith only [hnn]
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCsup_le hMΦ0)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hE_le hR32_nn)) (Real.exp_pos _).le (by positivity))
  refine ⟨U, hU_sum, ?_⟩
  intro u hu ζ hζ
  have hu_log : ‖u‖ ≤ (Real.log a) ^ (2 / 3 : ℝ) := hu.trans hR_log
  have hu_rho_jet : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ ρ_jet :=
    (mul_le_mul_of_nonneg_left hu (by positivity)).trans hR_rho_jet
  have hu_a23 : ‖u‖ ≤ a ^ (2 / 3 : ℝ) := hu.trans hR_le_a23
  -- Verify `hc_sub_p` for `c j m = airyFwdCoeff a j (ζ j) m`
  have hc_sub_p : ∀ j ≤ 2 * airyJMax C1 a, ∀ m ≤ airyKn Cstar a,
      ‖airyFwdCoeff a j (ζ j) m - airyLinJetCoeff (airyLambda a j) u m‖ ≤
        (6 : ℝ)⁻¹ ^ m * (C_jet * a ^ (-(1 / 3 : ℝ)) *
          (airyLambda a j ^ 2 * R + airyLambda a j * R ^ (3 / 2 : ℝ))) *
          Real.exp (1 + 7 * airyLambda a j * R) := fun j hj m _ => by
    obtain ⟨hw, hrem_q⟩ := hJet ha_ge1 (hΔ_jet j hj) hu_rho_jet hu_a23 (hζ j hj).1 (hζ j hj).2
    set E_rem : ℝ := C_jet * a ^ (-(1 / 3 : ℝ)) *
      (airyLambda a j ^ 2 * R + airyLambda a j * R ^ (3 / 2 : ℝ))
    have hE0 : 0 ≤ E_rem := by have := airyLambda_nonneg ha_pos j; positivity
    have hrem_sph : ∀ qt : ℂ, ‖qt‖ = 6 → ‖airyRem a j (ζ j) u qt‖ ≤ E_rem := fun qt hq => by
      have h1 := (hrem_q (le_of_eq hq)).2
      have hu32 : ‖u‖ ^ (3 / 2 : ℝ) ≤ R ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg u) hu (by norm_num)
      have hlam0 := airyLambda_nonneg ha_pos j
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hu32 hlam0)
    have hc := norm_airyFwdCoeff_sub_airyLinJetCoeff_le ha_pos hE0 j hu hw hrem_sph m
    have he1 := hErem_le1 j hj
    exact hc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [he1])) (by positivity))
  have htail_j : ∀ j ≤ 2 * airyJMax C1 a,
      ‖airyFTildeAt a Φ N μ j u (ζ j) -
        ∑ m ∈ Finset.range (airyKn Cstar a + 1),
          airyFwdCoeff a j (ζ j) m * (((q0 : ℂ)⁻¹ ^ m) * airyHShifted a Φ N μ j m u)‖ ≤
        C_tail * a ^ (-(3 : ℝ)) * MΦ := fun j hj =>
    (hTl_bd ha_tl hN hN1 hμ hNμ hj hΦ hu_log (hζ j hj).1 (hζ j hj).2).2
  have hsh_d : ∀ j ≤ 2 * airyJMax C1 a, ∀ m ≤ airyKn Cstar a,
      ‖((q0 : ℂ)⁻¹ ^ m) * airyHShifted a Φ N μ j m u - airyHShifted a Φ N μ (j + m) 0 u‖ ≤
        C_sh * (m : ℝ) * a ^ (-(1 / 3 : ℝ)) * (1 + airyLambda a (j + m)) *
          airyD a Φ N μ Cstar (j + m) *
          Real.exp (C_sh * R ^ (3 / 2 : ℝ) - c_sh * airyLambda a (j + m) ^ 2 * √R) :=
    fun j hj m hm => (hSh_bd ha_sh hN hN1 hμ hNμ hj hm hΦ hR1 hR_log hu).1
  have hsh_n : ∀ j ≤ 2 * airyJMax C1 a, ∀ m ≤ airyKn Cstar a,
      ‖((q0 : ℂ)⁻¹ ^ m) * airyHShifted a Φ N μ j m u‖ ≤
        C_sh * airyD a Φ N μ Cstar (j + m) *
          Real.exp (C_sh * R ^ (3 / 2 : ℝ) - c_sh * airyLambda a (j + m) ^ 2 * √R) :=
    fun j hj m hm => (hSh_bd ha_sh hN hN1 hμ hNμ hj hm hΦ hR1 hR_log hu).2
  have hH_inv_r : ∀ r ≤ 2 * airyJMax C1 a + airyKn Cstar a,
      ‖airyHShifted a Φ N μ r 0 u‖ ≤
        C_p4 * airyD a Φ N μ Cstar r *
          Real.exp (C_p4 * R ^ (3 / 2 : ℝ) - c_inv * airyLambda a r ^ 2 * √R) := fun r hr => by
    have hR_2log : R ≤ (4 / 2 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) := by
      have : 0 ≤ (Real.log a) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hlog0 _
      linarith only [hR_log, this]
    exact hDamp_p4 hr hR1 hR_2log hu
  -- Apply `average_telescoping_core` (with `θ ≡ 1, Lθ = 0` for the per-row bound, and general `(θ, Lθ)` for matching)
  have hcol_0 : (airyJMax C1 a : ℝ)⁻¹ + 0 * airyEps a + 14 * airyEps a * R + (6 : ℝ)⁻¹ ^ airyKn Cstar a ≤
      C_col * (1 + 0) * a ^ (-(1 / 3 : ℝ)) * R := by
    have h1 : (airyJMax C1 a : ℝ)⁻¹ ≤ C1⁻¹ * a ^ (-(1 / 3 : ℝ)) * R := by
      have hnn : 0 ≤ C1⁻¹ * a ^ (-(1 / 3 : ℝ)) := by positivity
      calc (airyJMax C1 a : ℝ)⁻¹ ≤ C1⁻¹ * a ^ (-(1 / 3 : ℝ)) * 1 := by linarith only [hJinv_le]
        _ ≤ C1⁻¹ * a ^ (-(1 / 3 : ℝ)) * R := mul_le_mul_of_nonneg_left hR1 hnn
    have h2 : (6 : ℝ)⁻¹ ^ airyKn Cstar a ≤ 1 * a ^ (-(1 / 3 : ℝ)) * R := by
      have hnn : 0 ≤ a ^ (-(1 / 3 : ℝ)) := by positivity
      calc (6 : ℝ)⁻¹ ^ airyKn Cstar a ≤ a ^ (-(1 / 3 : ℝ)) * 1 := by linarith only [h6K_le]
        _ ≤ a ^ (-(1 / 3 : ℝ)) * R := mul_le_mul_of_nonneg_left hR1 hnn
        _ = 1 * a ^ (-(1 / 3 : ℝ)) * R := by ring
    have h3 : 14 * airyEps a * R ≤ 15 * C_eps * a ^ (-(1 / 3 : ℝ)) * R := by
      have h3a : 14 * airyEps a * R ≤ 14 * (C_eps * a ^ (-(1 / 3 : ℝ))) * R := by gcongr
      have hnn : 0 ≤ C_eps * a ^ (-(1 / 3 : ℝ)) * R := by positivity
      linarith only [h3a, hnn]
    dsimp only [C_col]; linarith only [h1, h2, h3]
  have hcore0 := average_telescoping_core (C1 := C1) (θ := fun _ => 1) (Lθ := 0)
    ha_ge1 hR1 le_rfl hJ1_ge1 hC_tail.le hC_sh hc_sh hC_p4 hc_inv hC_jet hC_p4 hC_eps hC_col hMΦ0
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ _ _ => by simp)
    hu (fun r => airyD_nonneg ha_pos.le Φ N μ Cstar r) hD_sum hJ1_le_a hErem_le1 hshift_eps_le1
    heps_le hcol_0 htail_j hsh_d hsh_n hH_inv_r hc_sub_p
  refine ⟨hcore0.2.1, ?_, ?_⟩
  · intro θ Lθ hLθ hθ01 hθlip
    have hcol_L : (airyJMax C1 a : ℝ)⁻¹ + Lθ * airyEps a + 14 * airyEps a * R +
        (6 : ℝ)⁻¹ ^ airyKn Cstar a ≤ C_col * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * R := by
      have hL1 : 1 ≤ 1 + Lθ := by linarith only [hLθ]
      have h1 : (airyJMax C1 a : ℝ)⁻¹ ≤ C1⁻¹ * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * R := by
        have hnn : 0 ≤ C1⁻¹ * a ^ (-(1 / 3 : ℝ)) := by positivity
        calc (airyJMax C1 a : ℝ)⁻¹ ≤ C1⁻¹ * a ^ (-(1 / 3 : ℝ)) * 1 * 1 := by linarith only [hJinv_le]
          _ ≤ C1⁻¹ * a ^ (-(1 / 3 : ℝ)) * (1 + Lθ) * R := by gcongr
          _ = C1⁻¹ * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * R := by ring
      have h2 : (6 : ℝ)⁻¹ ^ airyKn Cstar a ≤ 1 * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * R := by
        have hnn : 0 ≤ a ^ (-(1 / 3 : ℝ)) := by positivity
        calc (6 : ℝ)⁻¹ ^ airyKn Cstar a ≤ a ^ (-(1 / 3 : ℝ)) * 1 * 1 := by linarith only [h6K_le]
          _ ≤ a ^ (-(1 / 3 : ℝ)) * (1 + Lθ) * R := by gcongr
          _ = 1 * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * R := by ring
      have h3 : Lθ * airyEps a + 14 * airyEps a * R ≤ 15 * C_eps * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) * R := by
        have h3a : Lθ * airyEps a ≤ Lθ * (C_eps * a ^ (-(1 / 3 : ℝ))) * R := by
          have h3a1 : Lθ * airyEps a ≤ Lθ * (C_eps * a ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left heps_le hLθ
          have hnn : 0 ≤ Lθ * (C_eps * a ^ (-(1 / 3 : ℝ))) := by positivity
          nlinarith only [h3a1, hnn, hR1]
        have h3b : 14 * airyEps a * R ≤ 14 * (C_eps * a ^ (-(1 / 3 : ℝ))) * R := by gcongr
        have hnn : 0 ≤ C_eps * a ^ (-(1 / 3 : ℝ)) * R := by positivity
        nlinarith only [h3a, h3b, hnn, hLθ]
      dsimp only [C_col]; linarith only [h1, h2, h3]
    have hcore := average_telescoping_core (C1 := C1) (θ := θ) (Lθ := Lθ)
      ha_ge1 hR1 hLθ hJ1_ge1 hC_tail.le hC_sh hc_sh hC_p4 hc_inv hC_jet hC_p4 hC_eps hC_col hMΦ0
      hθ01 hθlip hu (fun r => airyD_nonneg ha_pos.le Φ N μ Cstar r) hD_sum hJ1_le_a hErem_le1
      hshift_eps_le1 heps_le hcol_L htail_j hsh_d hsh_n hH_inv_r hc_sub_p
    have hCavg_le : C_avg ≤ C := ((le_max_right C_sup C_avg).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hE_le : E_exp ≤ C := (by linarith : E_exp ≤ E_exp + 8).trans (le_max_right _ _)
    exact hcore.2.2.2.1.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCavg_le (by linarith)) (by positivity))
        hMΦ0)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hE_le hR32_nn)) (Real.exp_pos _).le (by positivity))
  · intro d hd hd1 v hv
    have hClow_le : C_low ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hE8_le : E_exp + 8 ≤ C := le_max_right _ _
    exact (hcore0.2.2.2.2 hd hd1 hv).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hClow_le (by positivity)) hMΦ0)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hE8_le hR32_nn)) (Real.exp_pos _).le (by positivity))

/-- **Unified Lemma L.7(5) averaging theorem for arbitrary admissible conformal coordinates `ζ`**
(`spinnotes:L7`(5), `eq:L-raw-average`, lines 821–842 & 1171–1250):
provides a single `a₀ ≥ 100` and `C > 0` (independent of `θ` and `L_θ`), and for every `a ≥ a₀`,
`6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`, `Φ ∈ SpinTestClass a`, `1 ≤ R ≤ (log a)^{2/3}`,
a `u`-independent per-row majorant `U : ℕ → ℝ` with `∑_{j ≤ J_1} U j ≤ C M[Φ] exp(C R^{3/2})`
such that for ANY `u : ℂ` with `‖u‖ ≤ R` and ANY admissible family `ζ : ℕ → ℂ`
(`0 ≤ (ζ j).re`, `(ζ j)² = chartSq b_{t,j} (b_{t,j} - b_j(u))`):
1. `‖airyFTildeAt a Φ N μ j u (ζ j)‖ ≤ U j` for every `j ≤ J_1`;
2. for every Lipschitz taper `θ : ℝ → ℝ` with `0 ≤ θ ≤ 1` on `[0, ∞)` and Lipschitz constant `L_θ ≥ 0`:
   `‖∑_{j ≤ J_1} ω_j θ(λ_j) \widetilde{\mathcal F}_{n, j}(u; ζ j) - ∑_{j ≤ J_1} ω_j θ(λ_j) \widetilde H_j(u)‖ ≤ C (1 + L_θ) a^{-1/3} M[Φ] exp(C R^{3/2})`. -/
theorem spinZ_L7_raw_average_at (E_enc : SpinZEnclosures) {C1 : ℝ} (hC1 : 0 < C1) :
    ∃ a₀ C : ℝ, 100 ≤ a₀ ∧ 0 < C ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ : ℕ},
        6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ (Real.log a) ^ (2 / 3 : ℝ) →
        ∃ U : ℕ → ℝ,
          (∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), U j ≤
            C * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (C * R ^ (3 / 2 : ℝ))) ∧
          ∀ {u : ℂ}, ‖u‖ ≤ R →
          ∀ {ζ : ℕ → ℂ},
            (∀ j ≤ 2 * airyJMax C1 a,
              0 ≤ (ζ j).re ∧
              (ζ j) ^ 2 = chartSq (btOf kappaStar ((j : ℝ) / (2 * a)))
                ((btOf kappaStar ((j : ℝ) / (2 * a)) : ℂ) - airyB a ((j : ℝ) / (2 * a)) u)) →
            (∀ j ≤ 2 * airyJMax C1 a, ‖airyFTildeAt a Φ N μ j u (ζ j)‖ ≤ U j) ∧
            (∀ {θ : ℝ → ℝ} {Lθ : ℝ}, 0 ≤ Lθ →
              (∀ x : ℝ, 0 ≤ x → 0 ≤ θ x ∧ θ x ≤ 1) →
              (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |θ x - θ y| ≤ Lθ * |x - y|) →
              ‖∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
                  ((airyOmega C1 a j * θ (airyLambda a j) : ℝ) : ℂ) *
                    airyFTildeAt a Φ N μ j u (ζ j) -
                ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
                  ((airyOmega C1 a j * θ (airyLambda a j) : ℝ) : ℂ) *
                    airyHShifted a Φ N μ j 0 u‖ ≤
                C * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) *
                  (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
                  Real.exp (C * R ^ (3 / 2 : ℝ))) := by
  obtain ⟨a₀, C, ha₀, hC, haux⟩ := spinZ_L7_raw_average_at_aux E_enc hC1
  refine ⟨a₀, C, ha₀, hC, ?_⟩
  intro a ha N μ hN hN1 hμ hNμ Φ hΦ R hR1 hR_log
  obtain ⟨U, hU_sum, hU_at⟩ := haux ha hN hN1 hμ hNμ hΦ hR1 hR_log
  exact ⟨U, hU_sum, fun {u} hu {ζ} hζ => ⟨(hU_at hu hζ).1, (hU_at hu hζ).2.1⟩⟩

/-- **Lemma L.7(5) with Lipschitz taper (`spinnotes:L7`(5), `eq:L-raw-average`, lines 821–842):**
uniformly for `a ≥ a₀`, `6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`, `Φ ∈ SpinTestClass a`,
and `1 ≤ R ≤ (log a)^{2/3}`, with `M[Φ]` kept explicit:
1. Full-disc tapered matching (`‖u‖ ≤ R`, covering off-slit `u ∈ slitPlane`, `u = 0`, and the `+i v`
   slit face) for every Lipschitz taper `θ : [0, ∞) → [0, 1]` with constant `L_θ ≥ 0`;
2. Upper-slit-face tapered matching (`-R ≤ x ≤ 0`, `airyFHatBand a Φ N μ j 0 x`, i.e. the `-i v`
   slit face);
3. Summed `sSup` bounds on `closedBall 0 R` (for `airyFTilde`) and on `Icc (-R) 0` (for
   `airyFHatBand`). -/
theorem spinZ_L7_raw_average_tapered (E_enc : SpinZEnclosures) {C1 : ℝ} (hC1 : 0 < C1) :
    ∃ a₀ C : ℝ, 100 ≤ a₀ ∧ 0 < C ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ : ℕ},
        6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ (Real.log a) ^ (2 / 3 : ℝ) →
        (∀ {θ : ℝ → ℝ} {Lθ : ℝ}, 0 ≤ Lθ →
          (∀ x : ℝ, 0 ≤ x → 0 ≤ θ x ∧ θ x ≤ 1) →
          (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |θ x - θ y| ≤ Lθ * |x - y|) →
          (∀ {u : ℂ}, ‖u‖ ≤ R →
            ‖∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
                ((airyOmega C1 a j * θ (airyLambda a j) : ℝ) : ℂ) * airyFTilde a Φ N μ j 0 u -
              ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
                ((airyOmega C1 a j * θ (airyLambda a j) : ℝ) : ℂ) * airyHShifted a Φ N μ j 0 u‖ ≤
              C * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) *
                (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (C * R ^ (3 / 2 : ℝ))) ∧
          (∀ {x : ℝ}, -R ≤ x → x ≤ 0 →
            ‖∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
                ((airyOmega C1 a j * θ (airyLambda a j) : ℝ) : ℂ) * airyFHatBand a Φ N μ j 0 x -
              ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
                ((airyOmega C1 a j * θ (airyLambda a j) : ℝ) : ℂ) *
                  airyHShifted a Φ N μ j 0 (x : ℂ)‖ ≤
              C * (1 + Lθ) * a ^ (-(1 / 3 : ℝ)) *
                (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (C * R ^ (3 / 2 : ℝ)))) ∧
        (∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
            sSup ((fun u : ℂ => ‖airyFTilde a Φ N μ j 0 u‖) '' closedBall (0 : ℂ) R) ≤
          C * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (C * R ^ (3 / 2 : ℝ))) ∧
        (∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
            sSup ((fun x : ℝ => ‖airyFHatBand a Φ N μ j 0 x‖) '' Icc (-R) 0) ≤
          C * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (C * R ^ (3 / 2 : ℝ))) := by
  obtain ⟨a₁, C, ha₁100, hC, hAt⟩ := spinZ_L7_raw_average_at E_enc hC1
  obtain ⟨a_j2, CJ1, _, hCJ1, hJ2⟩ := airyJ2_div_two_a_le hC1 one_pos
  have hξ := xiStar_pos
  have hrho0 := airyChartRho0_pos
  set a₀ : ℝ := max (max a₁ a_j2) (max (Real.exp 1) (max ((4 * CJ1 / xiStar ^ 2) ^ 6) ((4 / airyChartRho0) ^ 3)))
  have ha₀100 : 100 ≤ a₀ := ha₁100.trans ((le_max_left a₁ a_j2).trans (le_max_left _ _))
  refine ⟨a₀, C, ha₀100, hC, ?_⟩
  intro a ha N μ hN hN1 hμ hNμ Φ hΦ R hR1 hR_log
  have ha₁ : a₁ ≤ a := ((le_max_left a₁ a_j2).trans (le_max_left _ _)).trans ha
  have ha_j2 : a_j2 ≤ a := ((le_max_right a₁ a_j2).trans (le_max_left _ _)).trans ha
  have hae : Real.exp 1 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have ha_Δ : (4 * CJ1 / xiStar ^ 2) ^ 6 ≤ a :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha
  have ha_ρ : (4 / airyChartRho0) ^ 3 ≤ a :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha
  have ha_ge1 : 1 ≤ a := by linarith only [ha₀100, ha]
  have ha_pos : 0 < a := by linarith only [ha₀100, ha]
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha_ge1
  have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
    have := log_le_rpow_div_avg ha_ge1 (by norm_num : (0 : ℝ) < 1 / 2); linarith
  have hlog_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
    norm_num at h1
    have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hlog_23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 4 * a ^ (1 / 3 : ℝ) := by
    have hsq : (Real.log a) ^ (2 / 3 : ℝ) = ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0]; norm_num
    rw [hsq]
    have hsq2 : (2 * a ^ (1 / 6 : ℝ)) ^ 2 = 4 * a ^ (1 / 3 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]; norm_num
    rw [← hsq2]; exact pow_le_pow_left₀ (by positivity) hlog_13 2
  have hR_rho0 : a ^ (-(2 / 3 : ℝ)) * R ≤ airyChartRho0 := by
    have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have h1 : a ^ (-(2 / 3 : ℝ)) * R ≤ 4 * a ^ (-(1 / 3 : ℝ)) := by
      calc a ^ (-(2 / 3 : ℝ)) * R ≤ a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hR_log (by positivity)
        _ ≤ a ^ (-(2 / 3 : ℝ)) * (4 * a ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_23 (by positivity)
        _ = 4 * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
        _ = 4 * a ^ (-(1 / 3 : ℝ)) := by rw [hp]
    have hbase : 4 / airyChartRho0 ≤ a ^ (1 / 3 : ℝ) := by
      rw [one_div]; exact rpow_inv_nat_ge_of_pow_le (n := 3) (by positivity) (by norm_num) ha_ρ
    rw [div_le_iff₀ hrho0] at hbase
    have h2 : 4 * a ^ (-(1 / 3 : ℝ)) ≤ airyChartRho0 := by
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith only [hbase]
    exact h1.trans h2
  obtain ⟨U, hU_sum, hU_at⟩ := hAt ha₁ hN hN1 hμ hNμ hΦ hR1 hR_log
  -- Admissibility of `ζ_disc j = airyZeta a Δ_j u` for any `u : ℂ` with `‖u‖ ≤ R`
  have hζ_disc : ∀ {u : ℂ}, ‖u‖ ≤ R → ∀ j ≤ 2 * airyJMax C1 a,
      0 ≤ (airyZeta a ((j : ℝ) / (2 * a)) u).re ∧
      (airyZeta a ((j : ℝ) / (2 * a)) u) ^ 2 =
        chartSq (btOf kappaStar ((j : ℝ) / (2 * a)))
          ((btOf kappaStar ((j : ℝ) / (2 * a)) : ℂ) - airyB a ((j : ℝ) / (2 * a)) u) := by
    intro u hu j hj
    refine ⟨?_, by unfold airyZeta; exact zetaB_sq_eq⟩
    by_cases hslit : u ∈ Complex.slitPlane
    · have hj_J2 : j ≤ airyJ2 C1 1 a := by unfold airyJ2; omega
      have hΔ_bd := hJ2 ha_j2 hj_J2
      have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      have hΔ_xi : (j : ℝ) / (2 * a) ≤ xiStar ^ 2 / 2 := by
        have h1 : (j : ℝ) / (2 * a) ≤ 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) := by
          calc (j : ℝ) / (2 * a) ≤ CJ1 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by
                linarith only [hΔ_bd]
            _ ≤ CJ1 * (a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_13 (by positivity)) hCJ1.le
            _ = 2 * CJ1 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
            _ = 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
        have hbase : 4 * CJ1 / xiStar ^ 2 ≤ a ^ (1 / 6 : ℝ) := by
          rw [one_div]; exact rpow_inv_nat_ge_of_pow_le (n := 6) (by positivity) (by norm_num) ha_Δ
        rw [div_le_iff₀ (sq_pos_of_pos hξ)] at hbase
        have h2 : 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) ≤ xiStar ^ 2 / 2 := by
          rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
          linarith only [hbase]
        exact h1.trans h2
      have hu_rho : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0 :=
        (mul_le_mul_of_nonneg_left hu (by positivity)).trans hR_rho0
      have hb_mem := airyB_mem_slitStrip ha_pos (by positivity) hΔ_xi hu_rho hslit
      have hbt_pos : 0 < btOf kappaStar ((j : ℝ) / (2 * a)) := by
        linarith only [btOf_kappaStar_ge hΔ_xi, xiStar_pos]
      exact (zetaB_re_pos hbt_pos hb_mem).le
    · rw [Complex.mem_slitPlane_iff] at hslit
      push Not at hslit
      have hu_eq : u = (u.re : ℂ) := Complex.ext rfl (by simp [hslit.2])
      rw [hu_eq]
      have hsf := airyZeta_realBand_slitFace (Δ := (j : ℝ) / (2 * a)) ha_pos hslit.1
      rw [hsf.2.2.2.2.1]
      exact hsf.2.2.2.2.2.1.1
  -- Admissibility of `ζ_band x j = -I * slitV b_t b_j(x)` for any `x ≤ 0`
  have hζ_band : ∀ {x : ℝ}, x ≤ 0 → ∀ j ≤ 2 * airyJMax C1 a,
      let Δ := (j : ℝ) / (2 * a)
      let bt := btOf kappaStar Δ
      let b := √(bt ^ 2 + (airyScale a / (4 * a)) * (-x))
      0 ≤ (-Complex.I * (slitV bt b : ℂ)).re ∧
      (-Complex.I * (slitV bt b : ℂ)) ^ 2 =
        chartSq bt ((bt : ℂ) - airyB a Δ (x : ℂ)) := fun {x} hx j _ =>
    (airyZeta_realBand_slitFace (Δ := (j : ℝ) / (2 * a)) ha_pos hx).2.2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro θ Lθ hLθ hθ01 hθlip
    refine ⟨?_, ?_⟩
    · intro u hu
      have h1 := (hU_at hu (hζ_disc hu)).2 hLθ hθ01 hθlip
      simpa [airyFTilde_eq_airyFTildeAt] using h1
    · intro x hx_lo hx_hi
      have hxn : ‖(x : ℂ)‖ ≤ R := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨hx_lo, by linarith only [hx_hi, hR1]⟩
      have h1 := (hU_at hxn (hζ_band hx_hi)).2 hLθ hθ01 hθlip
      have hcongr :
          ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
            ((airyOmega C1 a j * θ (airyLambda a j) : ℝ) : ℂ) * airyFHatBand a Φ N μ j 0 x =
          ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
            ((airyOmega C1 a j * θ (airyLambda a j) : ℝ) : ℂ) *
              airyFTildeAt a Φ N μ j (x : ℂ)
                (-Complex.I * (slitV (btOf kappaStar ((j : ℝ) / (2 * a)))
                  (√(btOf kappaStar ((j : ℝ) / (2 * a)) ^ 2 + (airyScale a / (4 * a)) * (-x))) : ℂ)) :=
        Finset.sum_congr rfl fun j _ => by rw [airyFHatBand_zero_eq_airyFTildeAt ha_pos Φ N μ j hx_hi]
      rw [hcongr]; exact h1
  · -- Summed `sSup` bound on `closedBall 0 R` for `airyFTilde`
    refine (Finset.sum_le_sum fun j hj_mem => ?_).trans hU_sum
    have hj : j ≤ 2 * airyJMax C1 a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    refine csSup_le ⟨_, ⟨0, Metric.mem_closedBall_self (by linarith only [hR1]), rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_closedBall_zero_iff] at hu
    dsimp only
    rw [airyFTilde_eq_airyFTildeAt]
    exact (hU_at hu (hζ_disc hu)).1 j hj
  · -- Summed `sSup` bound on `Icc (-R) 0` for `airyFHatBand`
    refine (Finset.sum_le_sum fun j hj_mem => ?_).trans hU_sum
    have hj : j ≤ 2 * airyJMax C1 a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    refine csSup_le ⟨_, ⟨0, ⟨by linarith only [hR1], le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxn : ‖(x : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨hx.1, by linarith only [hx.2, hR1]⟩
    dsimp only
    rw [airyFHatBand_zero_eq_airyFTildeAt ha_pos Φ N μ j hx.2]
    exact (hU_at hxn (hζ_band hx.2)).1 j hj

/-- **Complete Lemma L.7(5) (`spinnotes:L7`(5), `eq:L-raw-average`, lines 821–842):**
untapered specialization (`θ ≡ 1`, `L_θ = 0`) of `spinZ_L7_raw_average_tapered`.
Uniformly for `a ≥ a₀`, `6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`, `Φ ∈ SpinTestClass a`,
and `1 ≤ R ≤ (log a)^{2/3}`, with `M[Φ]` kept explicit:
- `‖∑_{j=0}^{J_1} ω_j \widetilde{\mathcal F}_{n, j}(u) - ∑_{j=0}^{J_1} ω_j \widetilde H_j(u)‖ ≤ C a^{-1/3} M[Φ] exp(C R^{3/2})`
  both on the full closed disc `‖u‖ ≤ R` (off-slit, tip, and `+i v` slit face) and on the `-i v`
  upper slit face `-R ≤ x ≤ 0`;
- `∑_{j=0}^{J_1} sup_{‖u‖ ≤ R} |\widetilde{\mathcal F}_{n, j}(u)| ≤ C M[Φ] exp(C R^{3/2})`
  (for both `airyFTilde` on `closedBall 0 R` and `airyFHatBand` on `Icc (-R) 0`). -/
theorem spinZ_L7_part5 (E_enc : SpinZEnclosures) {C1 : ℝ} (hC1 : 0 < C1) :
    ∃ a₀ C : ℝ, 100 ≤ a₀ ∧ 0 < C ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ : ℕ},
        6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ (Real.log a) ^ (2 / 3 : ℝ) →
        (∀ {u : ℂ}, ‖u‖ ≤ R →
          ‖∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
              ((airyOmega C1 a j : ℝ) : ℂ) * airyFTilde a Φ N μ j 0 u -
            ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
              ((airyOmega C1 a j : ℝ) : ℂ) * airyHShifted a Φ N μ j 0 u‖ ≤
            C * a ^ (-(1 / 3 : ℝ)) *
              (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (C * R ^ (3 / 2 : ℝ))) ∧
        (∀ {x : ℝ}, -R ≤ x → x ≤ 0 →
          ‖∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
              ((airyOmega C1 a j : ℝ) : ℂ) * airyFHatBand a Φ N μ j 0 x -
            ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
              ((airyOmega C1 a j : ℝ) : ℂ) * airyHShifted a Φ N μ j 0 (x : ℂ)‖ ≤
            C * a ^ (-(1 / 3 : ℝ)) *
              (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (C * R ^ (3 / 2 : ℝ))) ∧
        (∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
            sSup ((fun u : ℂ => ‖airyFTilde a Φ N μ j 0 u‖) '' closedBall (0 : ℂ) R) ≤
          C * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (C * R ^ (3 / 2 : ℝ))) ∧
        (∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
            sSup ((fun x : ℝ => ‖airyFHatBand a Φ N μ j 0 x‖) '' Icc (-R) 0) ≤
          C * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (C * R ^ (3 / 2 : ℝ))) := by
  obtain ⟨a₀, C, ha₀100, hC, hTap⟩ := spinZ_L7_raw_average_tapered E_enc hC1
  refine ⟨a₀, C, ha₀100, hC, ?_⟩
  intro a ha N μ hN hN1 hμ hNμ Φ hΦ R hR1 hR_log
  obtain ⟨hMatch, hSup1, hSup2⟩ := hTap ha hN hN1 hμ hNμ hΦ hR1 hR_log
  obtain ⟨hDisc, hBand⟩ := hMatch (θ := fun _ => 1) (Lθ := 0) le_rfl
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ _ _ => by simp)
  refine ⟨?_, ?_, hSup1, hSup2⟩
  · intro u hu; simpa using hDisc hu
  · intro x hx1 hx2; simpa using hBand hx1 hx2

/-- **Growing-disc corollary (`spinnotes:L7`(5), lines 843–845):**
for sufficiently small fixed `γ > 0`, on the growing disc `R = γ (log a)^{2/3}`, the averaging
matching error is `O(a^{-1/6} M[Φ])` (both on the full disc `‖u‖ ≤ R` and on the upper slit face
`-R ≤ x ≤ 0`). -/
theorem spinZ_L7_raw_average_growing_disc (E_enc : SpinZEnclosures) {C1 : ℝ} (hC1 : 0 < C1) :
    ∃ γ a₀ C : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 100 ≤ a₀ ∧ 0 < C ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ : ℕ},
        6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
        let R := γ * (Real.log a) ^ (2 / 3 : ℝ)
        (∀ {u : ℂ}, ‖u‖ ≤ R →
          ‖∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
              ((airyOmega C1 a j : ℝ) : ℂ) * airyFTilde a Φ N μ j 0 u -
            ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
              ((airyOmega C1 a j : ℝ) : ℂ) * airyHShifted a Φ N μ j 0 u‖ ≤
            C * a ^ (-(1 / 6 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))) ∧
        (∀ {x : ℝ}, -R ≤ x → x ≤ 0 →
          ‖∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
              ((airyOmega C1 a j : ℝ) : ℂ) * airyFHatBand a Φ N μ j 0 x -
            ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
              ((airyOmega C1 a j : ℝ) : ℂ) * airyHShifted a Φ N μ j 0 (x : ℂ)‖ ≤
            C * a ^ (-(1 / 6 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))) := by
  obtain ⟨a₁, C, ha₁100, hC, hP5⟩ := spinZ_L7_part5 E_enc hC1
  set γ : ℝ := min 1 ((6 * C)⁻¹ ^ (2 / 3 : ℝ))
  have hγ_pos : 0 < γ := lt_min zero_lt_one (by positivity)
  have hγ_le1 : γ ≤ 1 := min_le_left _ _
  set a₀ : ℝ := max a₁ (Real.exp (γ ^ (-(3 / 2 : ℝ))))
  have ha₀100 : 100 ≤ a₀ := ha₁100.trans (le_max_left _ _)
  refine ⟨γ, a₀, C, hγ_pos, hγ_le1, ha₀100, hC, ?_⟩
  intro a ha N μ hN hN1 hμ hNμ Φ hΦ R
  have ha₁ : a₁ ≤ a := (le_max_left _ _).trans ha
  have ha_exp : Real.exp (γ ^ (-(3 / 2 : ℝ))) ≤ a := (le_max_right _ _).trans ha
  have ha_pos : 0 < a := by linarith only [ha₀100, ha]
  have hlog_ge : γ ^ (-(3 / 2 : ℝ)) ≤ Real.log a := by
    calc γ ^ (-(3 / 2 : ℝ)) = Real.log (Real.exp (γ ^ (-(3 / 2 : ℝ)))) := (Real.log_exp _).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos _) ha_exp
  have hlog0 : 0 ≤ Real.log a := le_trans (Real.rpow_nonneg hγ_pos.le _) hlog_ge
  have hR1 : 1 ≤ R := by
    have h1 : γ⁻¹ ≤ (Real.log a) ^ (2 / 3 : ℝ) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hγ_pos.le _) hlog_ge (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [← Real.rpow_mul hγ_pos.le] at hpow
      norm_num at hpow
      simpa [Real.rpow_neg_one] using hpow
    have h2 := mul_le_mul_of_nonneg_left h1 hγ_pos.le
    rwa [mul_inv_cancel₀ hγ_pos.ne'] at h2
  have hR_log : R ≤ (Real.log a) ^ (2 / 3 : ℝ) := by
    dsimp only [R]
    have hnn : 0 ≤ (Real.log a) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hlog0 _
    calc γ * (Real.log a) ^ (2 / 3 : ℝ) ≤ 1 * (Real.log a) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hγ_le1 hnn
      _ = (Real.log a) ^ (2 / 3 : ℝ) := one_mul _
  have hCγ : C * γ ^ (3 / 2 : ℝ) ≤ 1 / 6 := by
    have h1 : γ ^ (3 / 2 : ℝ) ≤ (6 * C)⁻¹ := by
      have h2 := Real.rpow_le_rpow hγ_pos.le (min_le_right 1 ((6 * C)⁻¹ ^ (2 / 3 : ℝ)))
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [← Real.rpow_mul (by positivity)] at h2
      have hexp : (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 := by norm_num
      rw [hexp, Real.rpow_one] at h2
      exact h2
    calc C * γ ^ (3 / 2 : ℝ) ≤ C * (6 * C)⁻¹ := mul_le_mul_of_nonneg_left h1 hC.le
      _ = 1 / 6 := by field_simp [hC.ne']
  have hexp_comb : a ^ (-(1 / 3 : ℝ)) * Real.exp (C * R ^ (3 / 2 : ℝ)) ≤ a ^ (-(1 / 6 : ℝ)) := by
    have hR32 : R ^ (3 / 2 : ℝ) = γ ^ (3 / 2 : ℝ) * Real.log a := by
      dsimp only [R]
      rw [Real.mul_rpow hγ_pos.le (Real.rpow_nonneg hlog0 _), ← Real.rpow_mul hlog0]
      norm_num
    rw [hR32, Real.rpow_def_of_pos ha_pos, Real.rpow_def_of_pos ha_pos, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : C * (γ ^ (3 / 2 : ℝ) * Real.log a) ≤ (1 / 6 : ℝ) * Real.log a := by
      calc C * (γ ^ (3 / 2 : ℝ) * Real.log a) = (C * γ ^ (3 / 2 : ℝ)) * Real.log a := by ring
        _ ≤ (1 / 6 : ℝ) * Real.log a := mul_le_mul_of_nonneg_right hCγ hlog0
    linarith only [this]
  obtain ⟨hDisc, hBand, _, _⟩ := hP5 ha₁ hN hN1 hμ hNμ hΦ hR1 hR_log
  set MΦ : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hMΦ0 : 0 ≤ MΦ := integral_nonneg fun _ => abs_nonneg _
  refine ⟨fun hu => ?_, fun hx1 hx2 => ?_⟩
  · refine (hDisc hu).trans ?_
    calc C * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (C * R ^ (3 / 2 : ℝ))
        = C * (a ^ (-(1 / 3 : ℝ)) * Real.exp (C * R ^ (3 / 2 : ℝ))) * MΦ := by ring
      _ ≤ C * a ^ (-(1 / 6 : ℝ)) * MΦ := by gcongr
  · refine (hBand hx1 hx2).trans ?_
    calc C * a ^ (-(1 / 3 : ℝ)) * MΦ * Real.exp (C * R ^ (3 / 2 : ℝ))
        = C * (a ^ (-(1 / 3 : ℝ)) * Real.exp (C * R ^ (3 / 2 : ℝ))) * MΦ := by ring
      _ ≤ C * a ^ (-(1 / 6 : ℝ)) * MΦ := by gcongr

/-- **Low-spin arbitrary-subweight forward-vs-original bound (`spinnotes:L8a`, lines 1503–1516):**
uniformly for `a ≥ a₀`, `6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`, `Φ ∈ SpinTestClass a`,
`1 ≤ R ≤ (log a)^{2/3}`, `0 < d ≤ 1`, and ANY weights `0 ≤ v j ≤ 1` (no smooth taper needed),
on `‖u‖ ≤ R`:
`‖∑_{j ≤ 2 J_max, λ_j ≤ d} v_j (F̃_{n,j}(u) - H̃_j(u))‖ ≤ C (a^{-1/3} + d) M[Φ] exp(C R^{3/2})`. -/
theorem spinZ_L7_low_spin_subweight_diff (E_enc : SpinZEnclosures) {C1 : ℝ} (hC1 : 0 < C1) :
    ∃ a₀ C : ℝ, 100 ≤ a₀ ∧ 0 < C ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ : ℕ},
        6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ (Real.log a) ^ (2 / 3 : ℝ) →
      ∀ {d : ℝ}, 0 < d → d ≤ 1 →
      ∀ {v : ℕ → ℝ}, (∀ j, 0 ≤ v j ∧ v j ≤ 1) →
      ∀ {u : ℂ}, ‖u‖ ≤ R →
        ‖∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
            (if airyLambda a j ≤ d then ((v j : ℝ) : ℂ) * airyFTilde a Φ N μ j 0 u else 0) -
          ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
            (if airyLambda a j ≤ d then ((v j : ℝ) : ℂ) * airyHShifted a Φ N μ j 0 u else 0)‖ ≤
          C * (a ^ (-(1 / 3 : ℝ)) + d) *
            (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (C * R ^ (3 / 2 : ℝ)) := by
  obtain ⟨a₁, C, ha₁100, hC, hAt⟩ := spinZ_L7_raw_average_at_aux E_enc hC1
  obtain ⟨a_j2, CJ1, _, hCJ1, hJ2⟩ := airyJ2_div_two_a_le hC1 one_pos
  have hξ := xiStar_pos
  have hrho0 := airyChartRho0_pos
  set a₀ : ℝ := max (max a₁ a_j2) (max (Real.exp 1) (max ((4 * CJ1 / xiStar ^ 2) ^ 6) ((4 / airyChartRho0) ^ 3)))
  have ha₀100 : 100 ≤ a₀ := ha₁100.trans ((le_max_left a₁ a_j2).trans (le_max_left _ _))
  refine ⟨a₀, C, ha₀100, hC, ?_⟩
  intro a ha N μ hN hN1 hμ hNμ Φ hΦ R hR1 hR_log d hd hd1 v hv u hu
  have ha₁ : a₁ ≤ a := ((le_max_left a₁ a_j2).trans (le_max_left _ _)).trans ha
  have ha_j2 : a_j2 ≤ a := ((le_max_right a₁ a_j2).trans (le_max_left _ _)).trans ha
  have ha_Δ : (4 * CJ1 / xiStar ^ 2) ^ 6 ≤ a :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha
  have ha_ρ : (4 / airyChartRho0) ^ 3 ≤ a :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha
  have ha_ge1 : 1 ≤ a := by linarith only [ha₀100, ha]
  have ha_pos : 0 < a := by linarith only [ha₀100, ha]
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha_ge1
  have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
    have := log_le_rpow_div_avg ha_ge1 (by norm_num : (0 : ℝ) < 1 / 2); linarith
  have hlog_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
    norm_num at h1
    have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hlog_23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 4 * a ^ (1 / 3 : ℝ) := by
    have hsq : (Real.log a) ^ (2 / 3 : ℝ) = ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0]; norm_num
    rw [hsq]
    have hsq2 : (2 * a ^ (1 / 6 : ℝ)) ^ 2 = 4 * a ^ (1 / 3 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]; norm_num
    rw [← hsq2]; exact pow_le_pow_left₀ (by positivity) hlog_13 2
  have hR_rho0 : a ^ (-(2 / 3 : ℝ)) * R ≤ airyChartRho0 := by
    have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have h1 : a ^ (-(2 / 3 : ℝ)) * R ≤ 4 * a ^ (-(1 / 3 : ℝ)) := by
      calc a ^ (-(2 / 3 : ℝ)) * R ≤ a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hR_log (by positivity)
        _ ≤ a ^ (-(2 / 3 : ℝ)) * (4 * a ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_23 (by positivity)
        _ = 4 * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
        _ = 4 * a ^ (-(1 / 3 : ℝ)) := by rw [hp]
    have hbase : 4 / airyChartRho0 ≤ a ^ (1 / 3 : ℝ) := by
      rw [one_div]; exact rpow_inv_nat_ge_of_pow_le (n := 3) (by positivity) (by norm_num) ha_ρ
    rw [div_le_iff₀ hrho0] at hbase
    have h2 : 4 * a ^ (-(1 / 3 : ℝ)) ≤ airyChartRho0 := by
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith only [hbase]
    exact h1.trans h2
  obtain ⟨U, _, hU_at⟩ := hAt ha₁ hN hN1 hμ hNμ hΦ hR1 hR_log
  have hζ_disc : ∀ j ≤ 2 * airyJMax C1 a,
      0 ≤ (airyZeta a ((j : ℝ) / (2 * a)) u).re ∧
      (airyZeta a ((j : ℝ) / (2 * a)) u) ^ 2 =
        chartSq (btOf kappaStar ((j : ℝ) / (2 * a)))
          ((btOf kappaStar ((j : ℝ) / (2 * a)) : ℂ) - airyB a ((j : ℝ) / (2 * a)) u) := by
    intro j hj
    refine ⟨?_, by unfold airyZeta; exact zetaB_sq_eq⟩
    by_cases hslit : u ∈ Complex.slitPlane
    · have hj_J2 : j ≤ airyJ2 C1 1 a := by unfold airyJ2; omega
      have hΔ_bd := hJ2 ha_j2 hj_J2
      have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      have hΔ_xi : (j : ℝ) / (2 * a) ≤ xiStar ^ 2 / 2 := by
        have h1 : (j : ℝ) / (2 * a) ≤ 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) := by
          calc (j : ℝ) / (2 * a) ≤ CJ1 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by
                linarith only [hΔ_bd]
            _ ≤ CJ1 * (a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_13 (by positivity)) hCJ1.le
            _ = 2 * CJ1 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
            _ = 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
        have hbase : 4 * CJ1 / xiStar ^ 2 ≤ a ^ (1 / 6 : ℝ) := by
          rw [one_div]; exact rpow_inv_nat_ge_of_pow_le (n := 6) (by positivity) (by norm_num) ha_Δ
        rw [div_le_iff₀ (sq_pos_of_pos hξ)] at hbase
        have h2 : 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) ≤ xiStar ^ 2 / 2 := by
          rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
          linarith only [hbase]
        exact h1.trans h2
      have hu_rho : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0 :=
        (mul_le_mul_of_nonneg_left hu (by positivity)).trans hR_rho0
      have hb_mem := airyB_mem_slitStrip ha_pos (by positivity) hΔ_xi hu_rho hslit
      have hbt_pos : 0 < btOf kappaStar ((j : ℝ) / (2 * a)) := by
        linarith only [btOf_kappaStar_ge hΔ_xi, xiStar_pos]
      exact (zetaB_re_pos hbt_pos hb_mem).le
    · rw [Complex.mem_slitPlane_iff] at hslit
      push Not at hslit
      have hu_eq : u = (u.re : ℂ) := Complex.ext rfl (by simp [hslit.2])
      rw [hu_eq]
      have hsf := airyZeta_realBand_slitFace (Δ := (j : ℝ) / (2 * a)) ha_pos hslit.1
      rw [hsf.2.2.2.2.1]
      exact hsf.2.2.2.2.2.1.1
  have h1 := (hU_at hu hζ_disc).2.2 hd hd1 hv
  simpa [airyFTilde_eq_airyFTildeAt] using h1

/-! ### Dependency guards (`#guard_msgs`) -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_low_spin_subweight_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_low_spin_subweight_diff

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_shifted_row_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_shifted_row_diff

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_forward_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_forward_tail

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_raw_average_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_raw_average_at

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_raw_average_tapered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_raw_average_tapered

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_part5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_part5

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_raw_average_growing_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_raw_average_growing_disc

end FormalResearch.ModularBootstrap.Spin.SpinZ
