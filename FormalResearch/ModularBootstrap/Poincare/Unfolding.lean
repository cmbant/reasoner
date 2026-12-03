module

public import FormalResearch.ModularBootstrap.Poincare.RowIndex
public import FormalResearch.ModularBootstrap.Poincare.CommonShiftInversion
public import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# Unfolding of the elementary common-shift Poincare series (package P4)

Paper II, `spinning_integer_poincare.tex`, `isl:F1`(1) proof (`eq:L1`, `eq:L4`), and
`integrality_lattice.tex`, Lemma INT-5A (`int:poinc`, *Unfolding* paragraph, `int:K-def`).
Design: `FormalResearch/ModularBootstrap/POINCARE_LAYER_DESIGN.md` (§1, §2 row P4, §3a).

For arbitrary complex parameters `A, B : ℂ` with integer spin `A - B = m : ℤ` and real common
shift `s ≥ 0`:

1. **Elementary common-shift seed (`psiAB`).**
   `psiAB A B s m τ = √y · e^{2πi m x} · e^{-2π(A+B)y} · (1 - e^{-4πsy})` for `τ = x + i y ∈ ℍ`.
   We prove `T`-periodicity (`psiAB_T_smul`), the weight-3 seed bound `‖psiAB A B s m τ‖ ≤ C y^{3/2}`
   on every strip `y ≤ R` (`norm_psiAB_le`), hence absolute convergence (`summable_norm_liftSeed_psiAB`),
   local uniform convergence (`tendstoLocallyUniformly_poincareSum_psiAB`), and `SL(2, ℤ)`-invariance
   (`poincareSum_psiAB_smul`) of `poincareSum (psiAB A B s m)`.
2. **Per-block identity and Poisson summation.**
   For each positive bottom row `rowCD c d0 n = (c, d0 + c n)`, using `moebius_eq_sub_inv` and
   `zmod_topLeft_eq_inv`,
   `liftSeed (psiAB A B s m) (rowCD c d0 n) τ = (√y / c) · e(m d0⁻¹ / c) · commonShiftTransform c y A B s (x + d0/c + n)`
   (`liftSeed_psiAB_rowCD`). Applying `Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable` to the
   `n`-sum (`tsum_liftSeed_psiAB_rowCD`) and summing over `d0 : (ZMod c)ˣ` forms the Kloosterman sum
   `kloo c m J` (`sum_units_tsum_liftSeed_psiAB_rowCD`).
3. **Kloosterman/cosine Fourier–Laplace expansion (`elementary_poincare_expansion`).**
   With spectral density `rhoABTerm c A B s m E J = (2 S(m, J; c) / (c √(E² - J²))) Δ_{c,A,B,s}(E, J)`
   and `rhoAB A B s m E J = ∑' c : ℕ+, rhoABTerm c A B s m E J`, we prove explicit pointwise and
   Laplace bounds (valid for arbitrary exponential decay rate `α > 0`, ready for P5), absolute
   convergence of the `c`-sum, `E`-integral, and `J`-sum, and the Fubini interchange (`tsum_comm` +
   `integral_tsum_of_summable_integral_norm`) yielding
   `poincareSum (psiAB A B s m) τ = psiAB A B s m τ + √y ∑' J : ℤ, e^{2πi J x} ∫_{|J|}^∞ e^{-2πyE} rhoAB A B s m E J dE`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology ModularGroup EisensteinSeries
open scoped Real FourierTransform BigOperators MatrixGroups UpperHalfPlane

namespace FormalResearch.ModularBootstrap.Poincare

open FormalResearch.NumberTheory
open FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ## Section 1: Elementary common-shift seed `psiAB` -/

/-- Elementary common-shift Poincare seed (`isl:F1`(1), `int:poinc`, `POINCARE_LAYER_DESIGN.md` §1):
`ψ_{A,B,s,m}(τ) = √y · e^{2πi m x} · e^{-2π(A+B)y} · (1 - e^{-4πsy})` for `τ = x + i y ∈ ℍ`. -/
noncomputable def psiAB (A B : ℂ) (s : ℝ) (m : ℤ) (τ : ℍ) : ℂ :=
  ((Real.sqrt τ.im : ℝ) : ℂ) *
    cexp (2 * π * I * (m : ℂ) * (τ.re : ℂ)) *
    cexp (-(2 * π * (A + B)) * (τ.im : ℂ)) *
    (((1 - Real.exp (-(4 * π * s * τ.im))) : ℝ) : ℂ)

/-- `T`-periodicity of the elementary common-shift seed `psiAB A B s m`. -/
theorem psiAB_T_smul (A B : ℂ) (s : ℝ) (m : ℤ) (τ : ℍ) :
    psiAB A B s m (T • τ) = psiAB A B s m τ := by
  unfold psiAB
  rw [re_T_smul, im_T_smul]
  have hexp : cexp (2 * π * I * (m : ℂ) * ((τ.re + 1 : ℝ) : ℂ)) =
      cexp (2 * π * I * (m : ℂ) * (τ.re : ℂ)) := by
    have hsplit : 2 * π * I * (m : ℂ) * ((τ.re + 1 : ℝ) : ℂ) =
        2 * π * I * (m : ℂ) * (τ.re : ℂ) + (m : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

/-- Chiral exponential form of `psiAB` when `A - B = m`:
`psiAB A B s m τ = √y · exp(2πi A τ - 2πi B τ̄) · (1 - exp(-4πsy))`. -/
lemma psiAB_eq_chiral_exp {A B : ℂ} {m : ℤ} (hm : A - B = (m : ℂ)) (s : ℝ) (τ : ℍ) :
    psiAB A B s m τ =
      ((Real.sqrt τ.im : ℝ) : ℂ) *
        cexp (2 * π * I * A * (τ : ℂ) - 2 * π * I * B * starRingEnd ℂ (τ : ℂ)) *
        (((1 - Real.exp (-(4 * π * s * τ.im))) : ℝ) : ℂ) := by
  unfold psiAB
  have htau : (τ : ℂ) = (τ.re : ℂ) + (τ.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have htauc : starRingEnd ℂ (τ : ℂ) = (τ.re : ℂ) - (τ.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have hexp : 2 * π * I * (m : ℂ) * (τ.re : ℂ) + -(2 * π * (A + B)) * (τ.im : ℂ) =
      2 * π * I * A * (τ : ℂ) - 2 * π * I * B * starRingEnd ℂ (τ : ℂ) := by
    rw [htauc, htau, ← hm]
    linear_combination (-2 * π * (A + B) * (τ.im : ℂ)) * Complex.I_sq
  rw [mul_assoc ((Real.sqrt τ.im : ℝ) : ℂ), ← Complex.exp_add, hexp]

/-- Thermal `(β_L, β_R)` difference form of `psiAB` at the physical slice `β_L = y - ix`,
`β_R = y + ix` (for P5 `CrossingContinuation`):
`psiAB A B s m τ = √y · (exp(-2π(β_L A + β_R B)) - exp(-2π(β_L(A+s) + β_R(B+s))))`. -/
lemma psiAB_eq_beta_sub {A B : ℂ} {m : ℤ} (hm : A - B = (m : ℂ)) (s : ℝ) (τ : ℍ) :
    psiAB A B s m τ =
      ((Real.sqrt τ.im : ℝ) : ℂ) *
        (cexp (-(2 * π) * (((τ.im : ℂ) - (τ.re : ℂ) * I) * A + ((τ.im : ℂ) + (τ.re : ℂ) * I) * B)) -
          cexp (-(2 * π) * (((τ.im : ℂ) - (τ.re : ℂ) * I) * (A + s) +
            ((τ.im : ℂ) + (τ.re : ℂ) * I) * (B + s)))) := by
  unfold psiAB
  have h1 : 2 * π * I * (m : ℂ) * (τ.re : ℂ) + -(2 * π * (A + B)) * (τ.im : ℂ) =
      -(2 * π) * (((τ.im : ℂ) - (τ.re : ℂ) * I) * A + ((τ.im : ℂ) + (τ.re : ℂ) * I) * B) := by
    rw [← hm]; ring
  have h2 : -(2 * π) * (((τ.im : ℂ) - (τ.re : ℂ) * I) * (A + s) +
        ((τ.im : ℂ) + (τ.re : ℂ) * I) * (B + s)) =
      -(2 * π) * (((τ.im : ℂ) - (τ.re : ℂ) * I) * A + ((τ.im : ℂ) + (τ.re : ℂ) * I) * B) +
        ((-(4 * π * s * τ.im) : ℝ) : ℂ) := by
    push_cast; ring
  rw [mul_assoc ((Real.sqrt τ.im : ℝ) : ℂ), ← Complex.exp_add, h1, h2, Complex.exp_add,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
  ring

/-- Weight-3 seed bound on `Im τ ≤ R`:
`‖psiAB A B s m τ‖ ≤ (4πs · exp(2π |Re(A+B)| max(R, 0))) · (Im τ)^(3/2)` for `s ≥ 0`. -/
theorem norm_psiAB_le (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m : ℤ) {R : ℝ} {τ : ℍ} (hτ : τ.im ≤ R) :
    ‖psiAB A B s m τ‖ ≤
      (4 * π * s * Real.exp (2 * π * |(A + B).re| * max R 0)) * τ.im ^ (3 / 2 : ℝ) := by
  have hy : 0 < τ.im := τ.im_pos
  unfold psiAB
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs]
  have hphase : ‖cexp (2 * π * I * (m : ℂ) * (τ.re : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * π * I * (m : ℂ) * (τ.re : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero]
  have hexp : ‖cexp (-(2 * π * (A + B)) * (τ.im : ℂ))‖ ≤
      Real.exp (2 * π * |(A + B).re| * max R 0) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-(2 * π * (A + B)) * (τ.im : ℂ)).re = -(2 * π * (A + B).re) * τ.im := by simp
    rw [hre]
    have h1 : -(A + B).re ≤ |(A + B).re| := neg_le_abs _
    have h2 : τ.im ≤ max R 0 := hτ.trans (le_max_left R 0)
    have h3 : 2 * π * (-(A + B).re) * τ.im ≤ 2 * π * |(A + B).re| * max R 0 := by
      calc 2 * π * (-(A + B).re) * τ.im
          ≤ 2 * π * |(A + B).re| * τ.im := by gcongr
        _ ≤ 2 * π * |(A + B).re| * max R 0 := by gcongr
    linarith
  have h1sub : |1 - Real.exp (-(4 * π * s * τ.im))| ≤ 4 * π * s * τ.im := by
    have hnn : 0 ≤ 4 * π * s * τ.im := by positivity
    have hle1 : Real.exp (-(4 * π * s * τ.im)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonneg (by linarith)]
    linarith [Real.add_one_le_exp (-(4 * π * s * τ.im))]
  have hrpow : Real.sqrt τ.im * τ.im = τ.im ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hy.ne']
    norm_num
  rw [hphase, mul_one]
  calc Real.sqrt τ.im * ‖cexp (-(2 * π * (A + B)) * (τ.im : ℂ))‖ *
        |1 - Real.exp (-(4 * π * s * τ.im))|
      ≤ Real.sqrt τ.im * Real.exp (2 * π * |(A + B).re| * max R 0) * (4 * π * s * τ.im) := by
        gcongr
    _ = (4 * π * s * Real.exp (2 * π * |(A + B).re| * max R 0)) * (Real.sqrt τ.im * τ.im) := by
        ring
    _ = _ := by rw [hrpow]

/-- Strip seed-bound predicate for `psiAB A B s m`, feeding `tendstoLocallyUniformly_poincareSum`. -/
lemma exists_bound_psiAB (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m : ℤ) (R : ℝ) :
    ∃ C : ℝ, ∀ τ' : ℍ, τ'.im ≤ R → ‖psiAB A B s m τ'‖ ≤ C * τ'.im ^ (3 / 2 : ℝ) :=
  ⟨4 * π * s * Real.exp (2 * π * |(A + B).re| * max R 0),
    fun _ hτ' => norm_psiAB_le A B hs m hτ'⟩

/-- **Absolute convergence** of the elementary common-shift Poincare series (`isl:F1`(1), `int:poinc`). -/
theorem summable_norm_liftSeed_psiAB (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m : ℤ) (τ : ℍ) :
    Summable fun v : gammaSet 1 1 0 => ‖liftSeed (psiAB A B s m) v τ‖ :=
  summable_norm_liftSeed (C := 4 * π * s * Real.exp (2 * π * |(A + B).re| * max (max τ.im τ.im⁻¹) 0))
    (fun _ hτ' => norm_psiAB_le A B hs m hτ')

/-- **Local uniform convergence** of the elementary common-shift Poincare series on `ℍ`
(`isl:F1`(1), `int:poinc`). -/
theorem tendstoLocallyUniformly_poincareSum_psiAB (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m : ℤ) :
    TendstoLocallyUniformly
      (fun (F : Finset (gammaSet 1 1 0)) (τ : ℍ) =>
        (1 / 2 : ℂ) * ∑ v ∈ F, liftSeed (psiAB A B s m) v τ)
      (poincareSum (psiAB A B s m)) atTop :=
  tendstoLocallyUniformly_poincareSum (exists_bound_psiAB A B hs m)

/-- **`SL(2, ℤ)`-invariance** of `poincareSum (psiAB A B s m)` (`isl:F1`(1), `int:poinc`). -/
theorem poincareSum_psiAB_smul (A B : ℂ) (s : ℝ) (m : ℤ) (g : SL(2, ℤ)) (τ : ℍ) :
    poincareSum (psiAB A B s m) (g • τ) = poincareSum (psiAB A B s m) τ :=
  poincareSum_smul (psiAB_T_smul A B s m) g τ

/-! ## Section 2: Per-block identity and Poisson summation over `n : ℤ` -/

/-- Phase reduction modulo `c`: for `γ = gammaOfRow (rowCD c d0 n)`, the top-left entry `a = γ 0 0`
satisfies `exp(2πi m a / c) = ZMod.stdAddChar (m * d0⁻¹)`, independent of `n`. -/
private lemma cexp_topLeft_rowCD (c : ℕ+) (d0 : (ZMod c)ˣ) (n m : ℤ) :
    cexp (2 * π * I * (m : ℂ) *
        (((gammaOfRow (rowCD c d0 n) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℂ) / ((c : ℕ) : ℂ)) =
      ZMod.stdAddChar ((m : ZMod c) * ((d0⁻¹ : (ZMod c)ˣ) : ZMod c)) := by
  set γ : SL(2, ℤ) := gammaOfRow (rowCD c d0 n)
  have hγ0 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (c : ℕ) := gammaOfRow_bottom_zero (rowCD c d0 n)
  have hγ1 : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ZMod c) = (d0 : ZMod c) := by
    rw [gammaOfRow_bottom_one, rowCD_one]
    simp
  have ha : (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod c) =
      ((d0⁻¹ : (ZMod c)ˣ) : ZMod c) := zmod_topLeft_eq_inv γ hγ0 d0 hγ1
  have hcast : (((m * (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod c)) =
      (m : ZMod c) * ((d0⁻¹ : (ZMod c)ˣ) : ZMod c) := by
    rw [Int.cast_mul, ha]
  rw [← hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- **Per-block identity** (`isl:F1`(1), `int:poinc`, `POINCARE_LAYER_DESIGN.md` §2 P4):
for `A - B = m : ℤ`, `c : ℕ+`, `d0 : (ZMod c)ˣ`, `n : ℤ`, and `τ = x + i y ∈ ℍ`,
`liftSeed (psiAB A B s m) (rowCD c d0 n) τ = (√y / c) · e(m d0⁻¹ / c) · commonShiftTransform c y A B s (x + d0/c + n)`. -/
theorem liftSeed_psiAB_rowCD {A B : ℂ} {m : ℤ} (hm : A - B = (m : ℂ)) (s : ℝ)
    (c : ℕ+) (d0 : (ZMod c)ˣ) (n : ℤ) (τ : ℍ) :
    liftSeed (psiAB A B s m) (rowCD c d0 n) τ =
      ((Real.sqrt τ.im / (c : ℝ) : ℝ) : ℂ) *
        ZMod.stdAddChar ((m : ZMod c) * ((d0⁻¹ : (ZMod c)ˣ) : ZMod c)) *
        commonShiftTransform (c : ℝ) τ.im A B s
          (τ.re + ((d0 : ZMod c).val : ℝ) / (c : ℝ) + (n : ℝ)) := by
  set γ : SL(2, ℤ) := gammaOfRow (rowCD c d0 n)
  set a : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set d : ℤ := ((d0 : ZMod c).val : ℤ) + ((c : ℕ) : ℤ) * n
  set u : ℝ := τ.re + ((d0 : ZMod c).val : ℝ) / (c : ℝ) + (n : ℝ)
  set y : ℝ := τ.im
  have hy : 0 < y := τ.im_pos
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast c.pos
  have hc_ne : ((c : ℕ) : ℤ) ≠ 0 := by exact_mod_cast c.ne_zero
  have hcC : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
  have hγ0 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = ((c : ℕ) : ℤ) :=
    gammaOfRow_bottom_zero (rowCD c d0 n)
  have hγ1 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = d :=
    gammaOfRow_bottom_one (rowCD c d0 n)
  have htau_shift : (τ : ℂ) + (d : ℂ) / ((c : ℝ) : ℂ) = (u : ℂ) + (y : ℂ) * I := by
    have htau : (τ : ℂ) = (τ.re : ℂ) + (y : ℂ) * I := by apply Complex.ext <;> simp [y]
    rw [htau]
    simp only [d, u]
    push_cast
    field_simp
    ring
  have hmoeb : ((γ • τ : ℍ) : ℂ) =
      (a : ℂ) / ((c : ℝ) : ℂ) - 1 / (((c : ℝ) : ℂ) ^ 2 * ((u : ℂ) + (y : ℂ) * I)) := by
    have h1 := moebius_eq_sub_inv γ τ (by rw [hγ0]; exact hc_ne)
    rw [hγ0, hγ1] at h1
    have h2 : ((γ • τ : ℍ) : ℂ) =
        (a : ℂ) / ((c : ℝ) : ℂ) - 1 / (((c : ℝ) : ℂ) ^ 2 * ((τ : ℂ) + (d : ℂ) / ((c : ℝ) : ℂ))) := by
      simpa only [a, Int.cast_natCast, Complex.ofReal_natCast] using h1
    rwa [htau_shift] at h2
  have hmoeb_conj : starRingEnd ℂ ((γ • τ : ℍ) : ℂ) =
      (a : ℂ) / ((c : ℝ) : ℂ) - 1 / (((c : ℝ) : ℂ) ^ 2 * ((u : ℂ) - (y : ℂ) * I)) := by
    rw [hmoeb]
    simp [map_sub, map_div₀, map_pow, Complex.conj_I]
    ring
  set p : ℂ := (y : ℂ) - (u : ℂ) * I
  set pbar : ℂ := (y : ℂ) + (u : ℂ) * I
  have hp_ne : p ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [p] at this; linarith
  have hpbar_ne : pbar ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [pbar] at this; linarith
  have hIp : (u : ℂ) + (y : ℂ) * I = I * p := by
    simp only [p]; ring_nf; rw [Complex.I_sq]; ring
  have hIpbar : (u : ℂ) - (y : ℂ) * I = -I * pbar := by
    simp only [pbar]; ring_nf; rw [Complex.I_sq]; ring
  have hinv_p : -1 / (((c : ℝ) : ℂ) ^ 2 * ((u : ℂ) + (y : ℂ) * I)) =
      I / (((c : ℝ) : ℂ) ^ 2 * p) := by
    rw [hIp]
    have hI : I ≠ 0 := Complex.I_ne_zero
    field_simp
    rw [Complex.I_sq]
  have hinv_pbar : -1 / (((c : ℝ) : ℂ) ^ 2 * ((u : ℂ) - (y : ℂ) * I)) =
      -I / (((c : ℝ) : ℂ) ^ 2 * pbar) := by
    rw [hIpbar]
    have hI : I ≠ 0 := Complex.I_ne_zero
    field_simp
    rw [Complex.I_sq]
    ring
  have hden_normSq : ‖((rowCD c d0 n).1 0 : ℂ) * (τ : ℂ) + ((rowCD c d0 n).1 1 : ℂ)‖ ^ 2 =
      (c : ℝ) ^ 2 * (y ^ 2 + u ^ 2) := by
    rw [rowCD_zero, rowCD_one]
    have hfac : (((c : ℕ) : ℤ) : ℂ) * (τ : ℂ) + (d : ℂ) =
        ((c : ℝ) : ℂ) * ((u : ℂ) + (y : ℂ) * I) := by
      rw [← htau_shift]
      push_cast
      field_simp
    have hfac' : (((c : ℕ) : ℤ) : ℂ) * (τ : ℂ) +
        ((((d0 : ZMod c).val : ℤ) + ((c : ℕ) : ℤ) * n : ℤ) : ℂ) =
        ((c : ℝ) : ℂ) * ((u : ℂ) + (y : ℂ) * I) := hfac
    rw [hfac', norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    ring
  have him : (γ • τ).im = y / ((c : ℝ) ^ 2 * (y ^ 2 + u ^ 2)) := by
    simpa only [γ, y, hden_normSq] using im_gammaOfRow_smul (rowCD c d0 n) τ
  have hsqrt_im : Real.sqrt (γ • τ).im =
      (Real.sqrt y / (c : ℝ)) * (Real.sqrt (y ^ 2 + u ^ 2))⁻¹ := by
    rw [him, Real.sqrt_div hy.le, Real.sqrt_mul (by positivity), Real.sqrt_sq hc_pos.le]
    ring
  have hexp_shift : -(4 * π * s * (γ • τ).im) = -(4 * π * s * y / ((c : ℝ) ^ 2 * (y ^ 2 + u ^ 2))) := by
    rw [him]; ring
  have hexp_chiral :
      2 * π * I * A * ((γ • τ : ℍ) : ℂ) - 2 * π * I * B * starRingEnd ℂ ((γ • τ : ℍ) : ℂ) =
        2 * π * I * (m : ℂ) * (a : ℂ) / ((c : ℕ) : ℂ) +
          (-(2 * π * A) / (((c : ℝ) : ℂ) ^ 2 * p) - (2 * π * B) / (((c : ℝ) : ℂ) ^ 2 * pbar)) := by
    rw [hmoeb_conj, hmoeb]
    have h1 : (a : ℂ) / ((c : ℝ) : ℂ) - 1 / (((c : ℝ) : ℂ) ^ 2 * ((u : ℂ) + (y : ℂ) * I)) =
        (a : ℂ) / ((c : ℝ) : ℂ) + I / (((c : ℝ) : ℂ) ^ 2 * p) := by
      rw [sub_eq_add_neg, show -(1 / (((c : ℝ) : ℂ) ^ 2 * ((u : ℂ) + (y : ℂ) * I))) =
        -1 / (((c : ℝ) : ℂ) ^ 2 * ((u : ℂ) + (y : ℂ) * I)) by ring, hinv_p]
    have h2 : (a : ℂ) / ((c : ℝ) : ℂ) - 1 / (((c : ℝ) : ℂ) ^ 2 * ((u : ℂ) - (y : ℂ) * I)) =
        (a : ℂ) / ((c : ℝ) : ℂ) + (-I) / (((c : ℝ) : ℂ) ^ 2 * pbar) := by
      rw [sub_eq_add_neg, show -(1 / (((c : ℝ) : ℂ) ^ 2 * ((u : ℂ) - (y : ℂ) * I))) =
        -1 / (((c : ℝ) : ℂ) ^ 2 * ((u : ℂ) - (y : ℂ) * I)) by ring, hinv_pbar]
    rw [h1, h2, ← hm]
    simp only [Complex.ofReal_natCast]
    have hsplit :
        2 * π * I * A * ((a : ℂ) / ((c : ℕ) : ℂ) + I / (((c : ℕ) : ℂ) ^ 2 * p)) -
          2 * π * I * B * ((a : ℂ) / ((c : ℕ) : ℂ) + -I / (((c : ℕ) : ℂ) ^ 2 * pbar)) =
        2 * π * I * (A - B) * (a : ℂ) / ((c : ℕ) : ℂ) +
          (2 * π * A / (((c : ℕ) : ℂ) ^ 2 * p) + 2 * π * B / (((c : ℕ) : ℂ) ^ 2 * pbar)) *
            I ^ 2 := by ring
    rw [hsplit, Complex.I_sq]
    ring
  unfold liftSeed
  change psiAB A B s m (γ • τ) = _
  rw [psiAB_eq_chiral_exp hm s (γ • τ), commonShiftTransform_eq_factor hc_pos hy A B s u,
    hsqrt_im, hexp_shift, hexp_chiral, Complex.exp_add, cexp_topLeft_rowCD c d0 n m]
  push_cast
  ring

/-- Helper: Fourier character on `UnitAddCircle` at a shifted point `x + d0.val / c`. -/
private lemma fourier_add_zmod_div (c : ℕ+) (d0 : (ZMod c)ˣ) (J : ℤ) (x : ℝ) :
    fourier J ((x + ((d0 : ZMod c).val : ℝ) / (c : ℝ) : ℝ) : UnitAddCircle) =
      cexp (2 * π * I * (J : ℂ) * (x : ℂ)) *
        ZMod.stdAddChar ((J : ZMod c) * (d0 : ZMod c)) := by
  rw [fourier_coe_apply]
  have h1 : 2 * π * I * (J : ℂ) * ((x + ((d0 : ZMod c).val : ℝ) / (c : ℝ) : ℝ) : ℂ) / (1 : ℝ) =
      2 * π * I * (J : ℂ) * (x : ℂ) +
        2 * π * I * (((J * ((d0 : ZMod c).val : ℤ) : ℤ) : ℂ)) / ((c : ℕ) : ℂ) := by
    push_cast; ring
  rw [h1, Complex.exp_add]
  congr 1
  have hz : ((J * ((d0 : ZMod c).val : ℤ) : ℤ) : ZMod c) = (J : ZMod c) * (d0 : ZMod c) := by
    simp
  rw [← hz, ZMod.stdAddChar_coe]

/-- **Per-block Poisson summation over `n : ℤ`** (`isl:F1`(1), `int:poinc`):
applying `Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable` to `commonShiftTransform` yields
the `J`-Fourier series of each `(c, d0)` block. -/
theorem tsum_liftSeed_psiAB_rowCD {A B : ℂ} {m : ℤ} (hm : A - B = (m : ℂ)) {s : ℝ} (hs : 0 ≤ s)
    (c : ℕ+) (d0 : (ZMod c)ˣ) (τ : ℍ) :
    ∑' n : ℤ, liftSeed (psiAB A B s m) (rowCD c d0 n) τ =
      ∑' J : ℤ,
        ((Real.sqrt τ.im / (c : ℝ) : ℝ) : ℂ) *
          ZMod.stdAddChar
            ((m : ZMod c) * ((d0⁻¹ : (ZMod c)ˣ) : ZMod c) + (J : ZMod c) * (d0 : ZMod c)) *
          cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
          𝓕 (commonShiftTransform (c : ℝ) τ.im A B s) (J : ℝ) := by
  have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast c.pos
  have hy : 0 < τ.im := τ.im_pos
  simp_rw [liftSeed_psiAB_rowCD hm s c d0 _ τ]
  rw [tsum_mul_left]
  rw [Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (continuous_commonShiftTransform hc hy A B s)
    (by norm_num : (1 : ℝ) < 3)
    (isBigO_commonShiftTransform_rpow hc hy A B hs)
    (summable_fourier_commonShiftTransform_int hc hy A B hs)
    (τ.re + ((d0 : ZMod c).val : ℝ) / (c : ℝ))]
  rw [← tsum_mul_left]
  refine tsum_congr fun J => ?_
  rw [fourier_add_zmod_div c d0 J τ.re, AddChar.map_add_eq_mul]
  ring

/-- Summability over `J : ℤ` of each `(c, d0)` block's Fourier summand. -/
private lemma summable_block_fourier {A B : ℂ} {s : ℝ} (hs : 0 ≤ s)
    (c : ℕ+) (d0 : (ZMod c)ˣ) (m : ℤ) (τ : ℍ) :
    Summable fun J : ℤ =>
      ((Real.sqrt τ.im / (c : ℝ) : ℝ) : ℂ) *
        ZMod.stdAddChar
          ((m : ZMod c) * ((d0⁻¹ : (ZMod c)ˣ) : ZMod c) + (J : ZMod c) * (d0 : ZMod c)) *
        cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
        𝓕 (commonShiftTransform (c : ℝ) τ.im A B s) (J : ℝ) := by
  have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast c.pos
  have hy : 0 < τ.im := τ.im_pos
  have hbase : Summable fun J : ℤ => ‖𝓕 (commonShiftTransform (c : ℝ) τ.im A B s) (J : ℝ)‖ := by
    have h := summable_norm_commonShiftConv_int hc hy A B hs
    refine h.congr fun J => ?_
    rw [fourier_commonShiftTransform_eq hc hy A B hs (J : ℝ)]
  refine Summable.of_norm ((hbase.mul_left (Real.sqrt τ.im / (c : ℝ))).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun J => ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt τ.im / (c : ℝ))]
  have h1 : ‖(ZMod.stdAddChar
      ((m : ZMod c) * ((d0⁻¹ : (ZMod c)ˣ) : ZMod c) + (J : ZMod c) * (d0 : ZMod c)) : ℂ)‖ = 1 := by
    rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
  have h2 : ‖cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [h1, h2, mul_one, mul_one]

/-- **Summing over `d0 : (ZMod c)ˣ` forms the Kloosterman sum `kloo c m J`**
(`isl:F1`(1), `int:poinc`):
`∑ d0 : (ZMod c)ˣ, ∑' n : ℤ, liftSeed (psiAB A B s m) (rowCD c d0 n) τ = ∑' J : ℤ, (√y / c) · S(m, J; c) · e^{2πi J x} · 𝓕(commonShiftTransform c y A B s) J`. -/
theorem sum_units_tsum_liftSeed_psiAB_rowCD {A B : ℂ} {m : ℤ} (hm : A - B = (m : ℂ))
    {s : ℝ} (hs : 0 ≤ s) (c : ℕ+) (τ : ℍ) :
    ∑ d0 : (ZMod c)ˣ, ∑' n : ℤ, liftSeed (psiAB A B s m) (rowCD c d0 n) τ =
      ∑' J : ℤ,
        ((Real.sqrt τ.im : ℝ) : ℂ) * cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
          (((c : ℝ) : ℂ)⁻¹ * kloo c m J *
            𝓕 (commonShiftTransform (c : ℝ) τ.im A B s) (J : ℝ)) := by
  simp_rw [tsum_liftSeed_psiAB_rowCD hm hs c _ τ]
  rw [← Summable.tsum_finsetSum (fun d0 _ => summable_block_fourier hs c d0 m τ)]
  refine tsum_congr fun J => ?_
  unfold kloo
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d0 _ => ?_
  push_cast
  ring

/-! ## Section 3: Spectral density `rhoAB`, bounds, Fubini, and `elementary_poincare_expansion` -/

/-- Single-modulus spectral density (`isl:F1`(1) `eq:L4`, `int:K-def`, `POINCARE_LAYER_DESIGN.md` §1):
`ρ^{(c)}_{A,B,s,m}(E, J) = (2 S(m, J; c) / (c √(E² - J²))) · Δ_{c,A,B,s}(E, J)`. -/
noncomputable def rhoABTerm (c : ℕ+) (A B : ℂ) (s : ℝ) (m : ℤ) (E : ℝ) (J : ℤ) : ℂ :=
  ((2 / ((c : ℝ) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) : ℝ) : ℂ) *
    kloo c m J * commonShiftDelta (c : ℝ) A B s E (J : ℝ)

/-- Total spectral density (`isl:F1`(1), `int:K-def`, `POINCARE_LAYER_DESIGN.md` §1):
`ρ_{A,B,s,m}(E, J) = ∑_{c ≥ 1} ρ^{(c)}_{A,B,s,m}(E, J)`. -/
noncomputable def rhoAB (A B : ℂ) (s : ℝ) (m : ℤ) (E : ℝ) (J : ℤ) : ℂ :=
  ∑' c : ℕ+, rhoABTerm c A B s m E J

/-- Summability of `c ↦ (c : ℝ)⁻²` over `c : ℕ+`. -/
lemma summable_pnat_inv_sq : Summable fun c : ℕ+ => ((c : ℝ) ^ 2)⁻¹ := by
  have hnat : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsub : Summable fun c : ℕ+ => (1 : ℝ) / ((c : ℕ) : ℝ) ^ 2 :=
    hnat.comp_injective PNat.coe_injective
  simpa only [one_div] using hsub

/-- Elementary bound `∑' c : ℕ+, (c : ℝ)⁻² ≤ 2` (by telescoping `1 / (k + 2)² ≤ 1 / ((k + 1)(k + 2))`). -/
lemma tsum_pnat_inv_sq_le_two : ∑' c : ℕ+, ((c : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have heq : ∑' c : ℕ+, ((c : ℝ) ^ 2)⁻¹ = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    let e : ℕ ≃ ℕ+ :=
      { toFun := Nat.succPNat
        invFun := fun c => (c : ℕ) - 1
        left_inv := fun n => by simp [Nat.succPNat]
        right_inv := fun c => PNat.eq (by have := c.pos; simp [Nat.succPNat]; omega) }
    rw [← e.tsum_eq]
    refine tsum_congr fun n => ?_
    simp [e, Nat.succPNat]
  rw [heq]
  have hsum : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      Nat.succ_injective
    simpa only [Function.comp_def, one_div] using h
  refine hsum.tsum_le_of_sum_range_le fun N => ?_
  induction N with
  | zero => simp
  | succ N ih =>
    have hbound : ∑ k ∈ Finset.range (N + 1), (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        2 - 1 / ((N + 1 : ℕ) : ℝ) := by
      clear ih
      induction N with
      | zero => norm_num
      | succ M ihM =>
        rw [Finset.sum_range_succ]
        have hstep : (((M + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
            1 / ((M + 1 : ℕ) : ℝ) - 1 / ((M + 1 + 1 : ℕ) : ℝ) := by
          have h1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
          have h2 : (0 : ℝ) < ((M + 1 + 1 : ℕ) : ℝ) := by positivity
          have hle : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
          have hdiff : 1 / ((M + 1 : ℕ) : ℝ) - 1 / ((M + 1 + 1 : ℕ) : ℝ) =
              1 / (((M + 1 : ℕ) : ℝ) * ((M + 1 + 1 : ℕ) : ℝ)) := by
            field_simp; push_cast; ring
          rw [hdiff, one_div]
          exact inv_anti₀ (by positivity) (by nlinarith)
        linarith
    have hpos : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- Pointwise bound on `rhoABTerm` (`isl:eq-F-common`, `POINCARE_LAYER_DESIGN.md` §3a):
for `ρA² = A`, `ρB² = B`, `s ≥ 0`, and `|J| < E`,
`‖rhoABTerm c A B s m E J‖ ≤ (c²)⁻¹ · (16π²sE / √(E² - J²)) · exp(4π(|Im ρA|+|Im ρB|)√E)`. -/
theorem norm_rhoABTerm_le (c : ℕ+) {A B ρA ρB : ℂ} (hρA : ρA ^ 2 = A) (hρB : ρB ^ 2 = B)
    {s : ℝ} (hs : 0 ≤ s) (m J : ℤ) {E : ℝ} (hE : |(J : ℝ)| < E) :
    ‖rhoABTerm c A B s m E J‖ ≤
      ((c : ℝ) ^ 2)⁻¹ *
        ((16 * π ^ 2 * s * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
          Real.exp (4 * π * (|ρA.im| + |ρB.im|) * Real.sqrt E)) := by
  have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast c.pos
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (c.pos : 1 ≤ (c : ℕ))
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE.le
  have hsq_pos : 0 < Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    have : E ^ 2 - (J : ℝ) ^ 2 = (E + (J : ℝ)) * (E - (J : ℝ)) := by ring
    rw [this]
    have h1 : 0 < E + (J : ℝ) := by linarith [neg_le_abs (J : ℝ)]
    have h2 : 0 < E - (J : ℝ) := by linarith [le_abs_self (J : ℝ)]
    positivity
  unfold rhoABTerm
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / ((c : ℝ) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))]
  have hkloo : ‖kloo c m J‖ ≤ (c : ℝ) := norm_kloo_le c m J
  have hD := (norm_commonShiftDelta_le hc hρA hρB hs hE.le).trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le)
  have hsqrtLR : |ρA.im| * Real.sqrt ((E + (J : ℝ)) / 2) +
      |ρB.im| * Real.sqrt ((E - (J : ℝ)) / 2) ≤ (|ρA.im| + |ρB.im|) * Real.sqrt E := by
    have h1 : Real.sqrt ((E + (J : ℝ)) / 2) ≤ Real.sqrt E :=
      Real.sqrt_le_sqrt (by linarith [le_abs_self (J : ℝ)])
    have h2 : Real.sqrt ((E - (J : ℝ)) / 2) ≤ Real.sqrt E :=
      Real.sqrt_le_sqrt (by linarith [neg_le_abs (J : ℝ)])
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have hexp : Real.exp (4 * π / (c : ℝ) * (|ρA.im| * Real.sqrt ((E + (J : ℝ)) / 2) +
      |ρB.im| * Real.sqrt ((E - (J : ℝ)) / 2))) ≤
      Real.exp (4 * π * (|ρA.im| + |ρB.im|) * Real.sqrt E) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : 4 * π / (c : ℝ) ≤ 4 * π := div_le_self (by positivity) hc1
    calc 4 * π / (c : ℝ) * (|ρA.im| * Real.sqrt ((E + (J : ℝ)) / 2) +
          |ρB.im| * Real.sqrt ((E - (J : ℝ)) / 2))
        ≤ 4 * π * (|ρA.im| * Real.sqrt ((E + (J : ℝ)) / 2) +
          |ρB.im| * Real.sqrt ((E - (J : ℝ)) / 2)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ ≤ 4 * π * ((|ρA.im| + |ρB.im|) * Real.sqrt E) :=
          mul_le_mul_of_nonneg_left hsqrtLR (by positivity)
      _ = 4 * π * (|ρA.im| + |ρB.im|) * Real.sqrt E := by ring
  calc 2 / ((c : ℝ) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * ‖kloo c m J‖ *
        ‖commonShiftDelta (c : ℝ) A B s E (J : ℝ)‖
      ≤ 2 / ((c : ℝ) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * (c : ℝ) *
        ((8 * π ^ 2 * s * E / (c : ℝ) ^ 2) *
          Real.exp (4 * π * (|ρA.im| + |ρB.im|) * Real.sqrt E)) := by
        have hD' : ‖commonShiftDelta (c : ℝ) A B s E (J : ℝ)‖ ≤
            (8 * π ^ 2 * s * E / (c : ℝ) ^ 2) *
              Real.exp (4 * π * (|ρA.im| + |ρB.im|) * Real.sqrt E) :=
          hD.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
        gcongr
    _ = ((c : ℝ) ^ 2)⁻¹ *
        ((16 * π ^ 2 * s * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
          Real.exp (4 * π * (|ρA.im| + |ρB.im|) * Real.sqrt E)) := by
        have hc0 : (c : ℝ) ≠ 0 := hc.ne'
        field_simp
        ring

/-- **Absolute convergence of the `c`-sum** defining `rhoAB` at every `E > |J|`. -/
theorem summable_norm_rhoABTerm (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m J : ℤ) {E : ℝ}
    (hE : |(J : ℝ)| < E) :
    Summable fun c : ℕ+ => ‖rhoABTerm c A B s m E J‖ := by
  obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = A := ⟨A ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow A 2⟩
  obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = B := ⟨B ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow B 2⟩
  exact (summable_pnat_inv_sq.mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun c => norm_rhoABTerm_le c hρA hρB hs m J hE)

/-- **Pointwise bound on the total spectral density `rhoAB`** (consumable directly by P5):
for `ρA² = A`, `ρB² = B`, `s ≥ 0`, and `|J| < E`,
`‖rhoAB A B s m E J‖ ≤ (32π²sE / √(E² - J²)) · exp(4π(|Im ρA|+|Im ρB|)√E)`. -/
theorem norm_rhoAB_le {A B ρA ρB : ℂ} (hρA : ρA ^ 2 = A) (hρB : ρB ^ 2 = B)
    {s : ℝ} (hs : 0 ≤ s) (m J : ℤ) {E : ℝ} (hE : |(J : ℝ)| < E) :
    ‖rhoAB A B s m E J‖ ≤
      (32 * π ^ 2 * s * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
        Real.exp (4 * π * (|ρA.im| + |ρB.im|) * Real.sqrt E) := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE.le
  unfold rhoAB
  set F : ℝ := (16 * π ^ 2 * s * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
    Real.exp (4 * π * (|ρA.im| + |ρB.im|) * Real.sqrt E)
  have hF0 : 0 ≤ F := by positivity
  calc ‖∑' c : ℕ+, rhoABTerm c A B s m E J‖
      ≤ ∑' c : ℕ+, ‖rhoABTerm c A B s m E J‖ :=
        norm_tsum_le_tsum_norm (summable_norm_rhoABTerm A B hs m J hE)
    _ ≤ ∑' c : ℕ+, ((c : ℝ) ^ 2)⁻¹ * F :=
        (summable_norm_rhoABTerm A B hs m J hE).tsum_le_tsum
          (fun c => norm_rhoABTerm_le c hρA hρB hs m J hE) (summable_pnat_inv_sq.mul_right F)
    _ = (∑' c : ℕ+, ((c : ℝ) ^ 2)⁻¹) * F := tsum_mul_right
    _ ≤ 2 * F := mul_le_mul_of_nonneg_right tsum_pnat_inv_sq_le_two hF0
    _ = (32 * π ^ 2 * s * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
          Real.exp (4 * π * (|ρA.im| + |ρB.im|) * Real.sqrt E) := by simp [F]; ring

/-- Measurability of `E ↦ rhoABTerm c A B s m E J` on `(|J|, ∞)`. -/
lemma aestronglyMeasurable_rhoABTerm (c : ℕ+) (A B : ℂ) (s : ℝ) (m J : ℤ) :
    AEStronglyMeasurable (fun E : ℝ => rhoABTerm c A B s m E J)
      (volume.restrict (Ioi |(J : ℝ)|)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  unfold rhoABTerm commonShiftDelta
  have h1 : ContinuousOn (fun E : ℝ =>
      ((2 / ((c : ℝ) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) : ℝ) : ℂ)) (Ioi |(J : ℝ)|) := by
    refine Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.mul ((continuous_pow 2).sub continuous_const).sqrt.continuousOn) ?_
    intro E hE
    have hEv : |(J : ℝ)| < E := mem_Ioi.mp hE
    have hpos : 0 < E ^ 2 - (J : ℝ) ^ 2 := by
      have : E ^ 2 - (J : ℝ) ^ 2 = (E + (J : ℝ)) * (E - (J : ℝ)) := by ring
      rw [this]
      have h1 : 0 < E + (J : ℝ) := by linarith [neg_le_abs (J : ℝ)]
      have h2 : 0 < E - (J : ℝ) := by linarith [le_abs_self (J : ℝ)]
      positivity
    exact mul_ne_zero (by exact_mod_cast c.ne_zero) (Real.sqrt_pos.mpr hpos).ne'
  have hchi : ∀ (Z : ℂ) (v : ℝ), Continuous fun E : ℝ => chiC (c : ℝ) Z (((E + v) / 2 : ℝ) : ℂ) :=
    fun Z v => (continuous_chiC_right (c : ℝ) Z).comp
      ((continuous_id.add continuous_const).div_const 2)
  have hchi' : ∀ (Z : ℂ) (v : ℝ), Continuous fun E : ℝ => chiC (c : ℝ) Z (((E - v) / 2 : ℝ) : ℂ) :=
    fun Z v => (continuous_chiC_right (c : ℝ) Z).comp
      ((continuous_id.sub continuous_const).div_const 2)
  have h2 : Continuous fun E : ℝ =>
      chiC (c : ℝ) A (((E + (J : ℝ)) / 2 : ℝ) : ℂ) * chiC (c : ℝ) B (((E - (J : ℝ)) / 2 : ℝ) : ℂ) -
        chiC (c : ℝ) (A + s) (((E + (J : ℝ)) / 2 : ℝ) : ℂ) *
          chiC (c : ℝ) (B + s) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) :=
    ((hchi A (J : ℝ)).mul (hchi' B (J : ℝ))).sub ((hchi (A + s) (J : ℝ)).mul (hchi' (B + s) (J : ℝ)))
  exact (h1.mul continuousOn_const).mul h2.continuousOn

/-- Measurability of `E ↦ rhoAB A B s m E J` on `(|J|, ∞)` (consumable by P5). -/
lemma aestronglyMeasurable_rhoAB (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m J : ℤ) :
    AEStronglyMeasurable (fun E : ℝ => rhoAB A B s m E J)
      (volume.restrict (Ioi |(J : ℝ)|)) := by
  let e : ℕ ≃ ℕ+ :=
    { toFun := Nat.succPNat
      invFun := fun c => (c : ℕ) - 1
      left_inv := fun n => by simp [Nat.succPNat]
      right_inv := fun c => PNat.eq (by have := c.pos; simp [Nat.succPNat]; omega) }
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N E => ∑ k ∈ Finset.range N, rhoABTerm (e k) A B s m E J)
    (fun N => Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      aestronglyMeasurable_rhoABTerm (e k) A B s m J) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
  have hsum : Summable fun c : ℕ+ => rhoABTerm c A B s m E J :=
    (summable_norm_rhoABTerm A B hs m J (mem_Ioi.mp hE)).of_norm
  have hsum' : HasSum (fun k : ℕ => rhoABTerm (e k) A B s m E J) (rhoAB A B s m E J) := by
    unfold rhoAB
    rw [← e.tsum_eq]
    exact (e.summable_iff.mpr hsum).hasSum
  exact hsum'.tendsto_sum_nat

/-- Completing the square for arbitrary exponential decay rate `α > 0`:
`4π M √E - α E ≤ 8π² M² / α - (α / 2) E` for all `E ≥ 0`. -/
private lemma exp_sqrt_absorb {α M E : ℝ} (hα : 0 < α) (hE : 0 ≤ E) :
    4 * π * M * Real.sqrt E - α * E ≤ 8 * π ^ 2 * M ^ 2 / α - (α / 2) * E := by
  have hsq : 0 ≤ (α / 2) * (Real.sqrt E - 4 * π * M / α) ^ 2 := by positivity
  have hE2 : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE
  have hα0 : α ≠ 0 := hα.ne'
  have hexp : (α / 2) * (Real.sqrt E - 4 * π * M / α) ^ 2 =
      (α / 2) * E - 4 * π * M * Real.sqrt E + 8 * π ^ 2 * M ^ 2 / α := by
    have h1 : (Real.sqrt E - 4 * π * M / α) ^ 2 =
        Real.sqrt E ^ 2 - 8 * π * M / α * Real.sqrt E + 16 * π ^ 2 * M ^ 2 / α ^ 2 := by ring
    rw [h1, hE2]
    field_simp
    ring
  linarith

/-- General exponential-weight row bound for `rhoABTerm` (for any `α > 0`, including `α = 2πy` in
P4 and `α = 2π min(Re β_L, Re β_R)` in P5). -/
theorem integrableOn_and_integral_exp_mul_norm_rhoABTerm_le (c : ℕ+) {A B ρA ρB : ℂ}
    (hρA : ρA ^ 2 = A) (hρB : ρB ^ 2 = B) {s α : ℝ} (hs : 0 ≤ s) (hα : 0 < α) (m J : ℤ) :
    IntegrableOn (fun E : ℝ => Real.exp (-α * E) * ‖rhoABTerm c A B s m E J‖) (Ioi |(J : ℝ)|) ∧
      ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * ‖rhoABTerm c A B s m E J‖ ≤
        ((c : ℝ) ^ 2)⁻¹ *
          ((64 * π ^ 2 * s / α) * Real.exp (8 * π ^ 2 * (|ρA.im| + |ρB.im|) ^ 2 / α)) *
          Real.exp (-(α * |(J : ℝ)| / 4)) := by
  set M : ℝ := |ρA.im| + |ρB.im|
  set K : ℝ := ((c : ℝ) ^ 2)⁻¹ * (16 * π ^ 2 * s) * Real.exp (8 * π ^ 2 * M ^ 2 / α)
  have hK0 : 0 ≤ K := by positivity
  have hrow := integrableOn_and_integral_Ioi_row_le (lam := α / 2) (by positivity) (J : ℝ)
  have hdom : ∀ E ∈ Ioi |(J : ℝ)|,
      Real.exp (-α * E) * ‖rhoABTerm c A B s m E J‖ ≤
        K * ((E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(α / 2) * E)) := by
    intro E hE
    have hEv : |(J : ℝ)| < E := mem_Ioi.mp hE
    have hE0 : 0 ≤ E := (abs_nonneg _).trans hEv.le
    have h1 := norm_rhoABTerm_le c hρA hρB hs m J hEv
    have hExp : Real.exp (-α * E) * Real.exp (4 * π * M * Real.sqrt E) ≤
        Real.exp (8 * π ^ 2 * M ^ 2 / α) * Real.exp (-(α / 2) * E) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [exp_sqrt_absorb (M := M) hα hE0])
    calc Real.exp (-α * E) * ‖rhoABTerm c A B s m E J‖
        ≤ Real.exp (-α * E) *
          (((c : ℝ) ^ 2)⁻¹ *
            ((16 * π ^ 2 * s * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
              Real.exp (4 * π * M * Real.sqrt E))) := by gcongr
      _ = ((c : ℝ) ^ 2)⁻¹ * (16 * π ^ 2 * s) * (E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
          (Real.exp (-α * E) * Real.exp (4 * π * M * Real.sqrt E)) := by ring
      _ ≤ ((c : ℝ) ^ 2)⁻¹ * (16 * π ^ 2 * s) * (E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
          (Real.exp (8 * π ^ 2 * M ^ 2 / α) * Real.exp (-(α / 2) * E)) := by gcongr
      _ = K * ((E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(α / 2) * E)) := by
          simp [K]; ring
  have hmeas : AEStronglyMeasurable
      (fun E : ℝ => Real.exp (-α * E) * ‖rhoABTerm c A B s m E J‖)
      (volume.restrict (Ioi |(J : ℝ)|)) :=
    ((by fun_prop : Continuous fun E : ℝ => Real.exp (-α * E)).aestronglyMeasurable).mul
      (aestronglyMeasurable_rhoABTerm c A B s m J).norm
  have hint : IntegrableOn (fun E : ℝ => Real.exp (-α * E) * ‖rhoABTerm c A B s m E J‖)
      (Ioi |(J : ℝ)|) := by
    refine (hrow.1.const_mul K).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hdom E hE
  refine ⟨hint, ?_⟩
  calc ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * ‖rhoABTerm c A B s m E J‖
      ≤ ∫ E in Ioi |(J : ℝ)|,
          K * ((E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(α / 2) * E)) :=
        setIntegral_mono_on hint (hrow.1.const_mul K) measurableSet_Ioi hdom
    _ = K * ∫ E in Ioi |(J : ℝ)|,
          (E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(α / 2) * E) :=
        integral_const_mul _ _
    _ ≤ K * ((2 / (α / 2)) * Real.exp (-(α / 2 * |(J : ℝ)| / 2))) :=
        mul_le_mul_of_nonneg_left hrow.2 hK0
    _ = ((c : ℝ) ^ 2)⁻¹ *
          ((64 * π ^ 2 * s / α) * Real.exp (8 * π ^ 2 * M ^ 2 / α)) *
          Real.exp (-(α * |(J : ℝ)| / 4)) := by
        simp only [K]
        have hα0 : α ≠ 0 := hα.ne'
        have harg : -(α / 2 * |(J : ℝ)| / 2) = -(α * |(J : ℝ)| / 4) := by ring
        rw [harg]
        field_simp
        ring

/-- General exponential-weight row bound for the total spectral density `rhoAB` (consumable by P5):
for any `α > 0`, `ρA² = A`, `ρB² = B`, `s ≥ 0`, and `J : ℤ`,
`E ↦ exp(-α E) ‖rhoAB A B s m E J‖` is integrable on `(|J|, ∞)` with integral
`≤ (128π²s/α) exp(8π²(|Im ρA|+|Im ρB|)²/α) exp(-α|J|/4)`. -/
theorem integrableOn_and_integral_exp_mul_norm_rhoAB_le {A B ρA ρB : ℂ}
    (hρA : ρA ^ 2 = A) (hρB : ρB ^ 2 = B) {s α : ℝ} (hs : 0 ≤ s) (hα : 0 < α) (m J : ℤ) :
    IntegrableOn (fun E : ℝ => Real.exp (-α * E) * ‖rhoAB A B s m E J‖) (Ioi |(J : ℝ)|) ∧
      ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * ‖rhoAB A B s m E J‖ ≤
        ((128 * π ^ 2 * s / α) * Real.exp (8 * π ^ 2 * (|ρA.im| + |ρB.im|) ^ 2 / α)) *
          Real.exp (-(α * |(J : ℝ)| / 4)) := by
  set M : ℝ := |ρA.im| + |ρB.im|
  set K : ℝ := (32 * π ^ 2 * s) * Real.exp (8 * π ^ 2 * M ^ 2 / α)
  have hK0 : 0 ≤ K := by positivity
  have hrow := integrableOn_and_integral_Ioi_row_le (lam := α / 2) (by positivity) (J : ℝ)
  have hdom : ∀ E ∈ Ioi |(J : ℝ)|,
      Real.exp (-α * E) * ‖rhoAB A B s m E J‖ ≤
        K * ((E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(α / 2) * E)) := by
    intro E hE
    have hEv : |(J : ℝ)| < E := mem_Ioi.mp hE
    have hE0 : 0 ≤ E := (abs_nonneg _).trans hEv.le
    have h1 := norm_rhoAB_le hρA hρB hs m J hEv
    have hExp : Real.exp (-α * E) * Real.exp (4 * π * M * Real.sqrt E) ≤
        Real.exp (8 * π ^ 2 * M ^ 2 / α) * Real.exp (-(α / 2) * E) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [exp_sqrt_absorb (M := M) hα hE0])
    calc Real.exp (-α * E) * ‖rhoAB A B s m E J‖
        ≤ Real.exp (-α * E) *
          ((32 * π ^ 2 * s * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
            Real.exp (4 * π * M * Real.sqrt E)) := by gcongr
      _ = (32 * π ^ 2 * s) * (E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
          (Real.exp (-α * E) * Real.exp (4 * π * M * Real.sqrt E)) := by ring
      _ ≤ (32 * π ^ 2 * s) * (E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
          (Real.exp (8 * π ^ 2 * M ^ 2 / α) * Real.exp (-(α / 2) * E)) := by gcongr
      _ = K * ((E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(α / 2) * E)) := by
          simp [K]; ring
  have hmeas : AEStronglyMeasurable
      (fun E : ℝ => Real.exp (-α * E) * ‖rhoAB A B s m E J‖)
      (volume.restrict (Ioi |(J : ℝ)|)) :=
    ((by fun_prop : Continuous fun E : ℝ => Real.exp (-α * E)).aestronglyMeasurable).mul
      (aestronglyMeasurable_rhoAB A B hs m J).norm
  have hint : IntegrableOn (fun E : ℝ => Real.exp (-α * E) * ‖rhoAB A B s m E J‖)
      (Ioi |(J : ℝ)|) := by
    refine (hrow.1.const_mul K).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hdom E hE
  refine ⟨hint, ?_⟩
  calc ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * ‖rhoAB A B s m E J‖
      ≤ ∫ E in Ioi |(J : ℝ)|,
          K * ((E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(α / 2) * E)) :=
        setIntegral_mono_on hint (hrow.1.const_mul K) measurableSet_Ioi hdom
    _ = K * ∫ E in Ioi |(J : ℝ)|,
          (E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * Real.exp (-(α / 2) * E) :=
        integral_const_mul _ _
    _ ≤ K * ((2 / (α / 2)) * Real.exp (-(α / 2 * |(J : ℝ)| / 2))) :=
        mul_le_mul_of_nonneg_left hrow.2 hK0
    _ = ((128 * π ^ 2 * s / α) * Real.exp (8 * π ^ 2 * M ^ 2 / α)) *
          Real.exp (-(α * |(J : ℝ)| / 4)) := by
        simp only [K]
        have hα0 : α ≠ 0 := hα.ne'
        have harg : -(α / 2 * |(J : ℝ)| / 2) = -(α * |(J : ℝ)| / 4) := by ring
        rw [harg]
        field_simp
        ring

/-- Summability of `J ↦ exp(-β |J|)` over `J : ℤ` for `β > 0`. -/
private lemma summable_exp_neg_abs_int {β : ℝ} (hβ : 0 < β) :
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

/-- Summability over `J : ℤ` of `∫ E in Ioi |J|, exp(-α E) ‖rhoAB A B s m E J‖` for any `α > 0`
(consumable by P5). -/
theorem summable_integral_exp_mul_norm_rhoAB (A B : ℂ) {s α : ℝ} (hs : 0 ≤ s) (hα : 0 < α) (m : ℤ) :
    Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * ‖rhoAB A B s m E J‖ := by
  obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = A := ⟨A ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow A 2⟩
  obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = B := ⟨B ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow B 2⟩
  set C : ℝ := (128 * π ^ 2 * s / α) * Real.exp (8 * π ^ 2 * (|ρA.im| + |ρB.im|) ^ 2 / α)
  have hbase : Summable fun J : ℤ => Real.exp (-(α * |(J : ℝ)| / 4)) := by
    simpa only [show ∀ J : ℤ, -(α * |(J : ℝ)| / 4) = -(α / 4) * |(J : ℝ)| by intro J; ring] using
      summable_exp_neg_abs_int (by positivity : 0 < α / 4)
  exact (hbase.mul_left C).of_nonneg_of_le
    (fun J => setIntegral_nonneg measurableSet_Ioi fun E _ => by positivity)
    (fun J => (integrableOn_and_integral_exp_mul_norm_rhoAB_le hρA hρB hs hα m J).2)

/-- **Absolute convergence of the `E`-integral** for the single-modulus density `rhoABTerm`. -/
theorem integrableOn_laplace_rhoABTerm (c : ℕ+) {y : ℝ} (hy : 0 < y) (A B : ℂ) {s : ℝ}
    (hs : 0 ≤ s) (m J : ℤ) :
    IntegrableOn
      (fun E : ℝ => cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) * rhoABTerm c A B s m E J)
      (Ioi |(J : ℝ)|) := by
  obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = A := ⟨A ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow A 2⟩
  obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = B := ⟨B ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow B 2⟩
  have hreal := (integrableOn_and_integral_exp_mul_norm_rhoABTerm_le c hρA hρB hs
    (by positivity : 0 < 2 * π * y) m J).1
  have hmeas : AEStronglyMeasurable
      (fun E : ℝ => cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) * rhoABTerm c A B s m E J)
      (volume.restrict (Ioi |(J : ℝ)|)) :=
    ((by fun_prop : Continuous fun E : ℝ => cexp (-(2 * π * (y : ℂ)) * (E : ℂ))).aestronglyMeasurable).mul
      (aestronglyMeasurable_rhoABTerm c A B s m J)
  refine hreal.mono' hmeas (Filter.Eventually.of_forall fun E => ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (-(2 * π * (y : ℂ)) * (E : ℂ)).re = -(2 * π * y) * E := by simp
  rw [hre]

/-- **Absolute convergence of the `E`-integral** for the total density `rhoAB`. -/
theorem integrableOn_laplace_rhoAB {y : ℝ} (hy : 0 < y) (A B : ℂ) {s : ℝ}
    (hs : 0 ≤ s) (m J : ℤ) :
    IntegrableOn
      (fun E : ℝ => cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) * rhoAB A B s m E J)
      (Ioi |(J : ℝ)|) := by
  obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = A := ⟨A ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow A 2⟩
  obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = B := ⟨B ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow B 2⟩
  have hreal := (integrableOn_and_integral_exp_mul_norm_rhoAB_le hρA hρB hs
    (by positivity : 0 < 2 * π * y) m J).1
  have hmeas : AEStronglyMeasurable
      (fun E : ℝ => cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) * rhoAB A B s m E J)
      (volume.restrict (Ioi |(J : ℝ)|)) :=
    ((by fun_prop : Continuous fun E : ℝ => cexp (-(2 * π * (y : ℂ)) * (E : ℂ))).aestronglyMeasurable).mul
      (aestronglyMeasurable_rhoAB A B hs m J)
  refine hreal.mono' hmeas (Filter.Eventually.of_forall fun E => ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (-(2 * π * (y : ℂ)) * (E : ℂ)).re = -(2 * π * y) * E := by simp
  rw [hre]

/-- **Absolute convergence of the `J`-sum** in `elementary_poincare_expansion`. -/
theorem summable_norm_fourier_laplace_rhoAB (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m : ℤ) (τ : ℍ) :
    Summable fun J : ℤ =>
      ‖cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
        ∫ E in Ioi |(J : ℝ)|,
          cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) * rhoAB A B s m E J‖ := by
  have hy : 0 < τ.im := τ.im_pos
  have hbase := summable_integral_exp_mul_norm_rhoAB A B hs (by positivity : 0 < 2 * π * τ.im) m
  refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun J => ?_
  rw [norm_mul]
  have hphase : ‖cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [hphase, one_mul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
  rw [norm_mul, Complex.norm_exp]
  have hre : (-(2 * π * (τ.im : ℂ)) * (E : ℂ)).re = -(2 * π * τ.im) * E := by simp
  rw [hre]

/-- Interchanging the `c`-sum and `E`-integral via `integral_tsum_of_summable_integral_norm`. -/
theorem tsum_integral_laplace_rhoABTerm {y : ℝ} (hy : 0 < y) (A B : ℂ) {s : ℝ} (hs : 0 ≤ s)
    (m J : ℤ) :
    ∑' c : ℕ+, ∫ E in Ioi |(J : ℝ)|,
        cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) * rhoABTerm c A B s m E J =
      ∫ E in Ioi |(J : ℝ)|,
        cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) * rhoAB A B s m E J := by
  obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = A := ⟨A ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow A 2⟩
  obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = B := ⟨B ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow B 2⟩
  have hint : ∀ c : ℕ+, Integrable
      (fun E : ℝ => cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) * rhoABTerm c A B s m E J)
      (volume.restrict (Ioi |(J : ℝ)|)) :=
    fun c => integrableOn_laplace_rhoABTerm c hy A B hs m J
  have hsum : Summable fun c : ℕ+ =>
      ∫ E in Ioi |(J : ℝ)|, ‖cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) * rhoABTerm c A B s m E J‖ := by
    set α : ℝ := 2 * π * y
    set C : ℝ := ((64 * π ^ 2 * s / α) * Real.exp (8 * π ^ 2 * (|ρA.im| + |ρB.im|) ^ 2 / α)) *
      Real.exp (-(α * |(J : ℝ)| / 4))
    refine (summable_pnat_inv_sq.mul_right C).of_nonneg_of_le
      (fun _ => setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _) fun c => ?_
    have heq : ∫ E in Ioi |(J : ℝ)|,
          ‖cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) * rhoABTerm c A B s m E J‖ =
        ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * ‖rhoABTerm c A B s m E J‖ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(2 * π * (y : ℂ)) * (E : ℂ)).re = -α * E := by simp [α]
      rw [hre]
    rw [heq]
    have hb := (integrableOn_and_integral_exp_mul_norm_rhoABTerm_le c hρA hρB hs
      (by positivity : 0 < α) m J).2
    simpa only [C, mul_assoc] using hb
  rw [integral_tsum_of_summable_integral_norm hint hsum]
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
  unfold rhoAB
  rw [tsum_mul_left]

/-- Relating the single-modulus Fourier term `(1/c) S(m, J; c) 𝓕(commonShiftTransform)` to
the `E`-integral of `rhoABTerm`. -/
private lemma fourier_term_eq_integral_rhoABTerm {y : ℝ} (hy : 0 < y) (A B : ℂ) {s : ℝ}
    (hs : 0 ≤ s) (m : ℤ) (c : ℕ+) (J : ℤ) :
    ((c : ℝ) : ℂ)⁻¹ * kloo c m J * 𝓕 (commonShiftTransform (c : ℝ) y A B s) (J : ℝ) =
      ∫ E in Ioi |(J : ℝ)|, cexp (-(2 * π * (y : ℂ)) * (E : ℂ)) * rhoABTerm c A B s m E J := by
  have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast c.pos
  rw [fourier_commonShiftTransform_int_eq_integral_Ioi hc hy A B hs J, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
  unfold rhoABTerm
  push_cast
  ring

/-- Single `(c, J)` Fourier term appearing in the `c`-`J` Fubini interchange. -/
private noncomputable def fourierBlockTerm (A B : ℂ) (s : ℝ) (m : ℤ) (τ : ℍ) (c : ℕ+) (J : ℤ) : ℂ :=
  cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
    (((c : ℝ) : ℂ)⁻¹ * kloo c m J *
      𝓕 (commonShiftTransform (c : ℝ) τ.im A B s) (J : ℝ))

/-- Joint `(c, J)` absolute summability for Fubini (`tsum_comm`). -/
private lemma summable_prod_fourier_term (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m : ℤ) (τ : ℍ) :
    Summable (Function.uncurry (fourierBlockTerm A B s m τ)) := by
  have hy : 0 < τ.im := τ.im_pos
  obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = A := ⟨A ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow A 2⟩
  obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = B := ⟨B ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow B 2⟩
  set C : ℝ := (32 * π * s / τ.im) * Real.exp (4 * π * (|ρA.im| + |ρB.im|) ^ 2 / τ.im)
  have hJ : Summable fun J : ℤ => Real.exp (-(π * τ.im * |(J : ℝ)| / 2)) := by
    simpa only [show ∀ J : ℤ, -(π * τ.im * |(J : ℝ)| / 2) = -(π * τ.im / 2) * |(J : ℝ)| by
      intro J; ring] using summable_exp_neg_abs_int (by positivity : 0 < π * τ.im / 2)
  have hprod : Summable fun p : ℕ+ × ℤ =>
      C * (((p.1 : ℝ) ^ 2)⁻¹ * Real.exp (-(π * τ.im * |(p.2 : ℝ)| / 2))) :=
    (summable_pnat_inv_sq.mul_of_nonneg hJ (fun _ => by positivity)
      (fun _ => (Real.exp_pos _).le)).mul_left C
  refine Summable.of_norm (hprod.of_nonneg_of_le (fun _ => norm_nonneg _) fun ⟨c, J⟩ => ?_)
  dsimp only [Function.uncurry_apply_pair, fourierBlockTerm]
  have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast c.pos
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (c.pos : 1 ≤ (c : ℕ))
  rw [norm_mul, norm_mul, norm_mul]
  have hphase : ‖cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [hphase, one_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
    fourier_commonShiftTransform_eq hc hy A B hs (J : ℝ)]
  have hkloo : (c : ℝ)⁻¹ * ‖kloo c m J‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ hc, mul_one]
    exact norm_kloo_le c m J
  have hconv := norm_commonShiftConv_le hc hy hρA hρB hs (J : ℝ)
  have hexp : Real.exp (4 * π * (|ρA.im| + |ρB.im|) ^ 2 / ((c : ℝ) ^ 2 * τ.im)) ≤
      Real.exp (4 * π * (|ρA.im| + |ρB.im|) ^ 2 / τ.im) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq1 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith
    have hle : τ.im ≤ (c : ℝ) ^ 2 * τ.im := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) hy hle
  calc (c : ℝ)⁻¹ * ‖kloo c m J‖ * ‖commonShiftConv (c : ℝ) τ.im A B s (J : ℝ)‖
      ≤ 1 * ((32 * π * s / ((c : ℝ) ^ 2 * τ.im)) *
          Real.exp (4 * π * (|ρA.im| + |ρB.im|) ^ 2 / ((c : ℝ) ^ 2 * τ.im)) *
          Real.exp (-(π * τ.im * |(J : ℝ)| / 2))) :=
        mul_le_mul hkloo hconv (norm_nonneg _) zero_le_one
    _ ≤ 1 * ((32 * π * s / ((c : ℝ) ^ 2 * τ.im)) *
          Real.exp (4 * π * (|ρA.im| + |ρB.im|) ^ 2 / τ.im) *
          Real.exp (-(π * τ.im * |(J : ℝ)| / 2))) := by gcongr
    _ = C * (((c : ℝ) ^ 2)⁻¹ * Real.exp (-(π * τ.im * |(J : ℝ)| / 2))) := by
        simp only [C]; ring

/-- Generic Fubini swap for a summable function on a product `β × γ → ℂ` (keeps `f` abstract so
elaboration does not unfold `f` under `Function.uncurry`). -/
private lemma tsum_comm_of_summable_uncurry {β γ : Type*} (f : β → γ → ℂ)
    (h : Summable (Function.uncurry f)) :
    ∑' b, ∑' c, f b c = ∑' c, ∑' b, f b c :=
  (h.tsum_comm'
    (fun b => h.comp_injective (Prod.mk_right_injective b))
    (fun c => h.comp_injective (Prod.mk_left_injective c))).symm

/-- **`isl:F1`(1), `int:poinc` (elementary common-shift Fourier–Laplace expansion, P4 headline)**:
for arbitrary complex `A, B` with integer spin `A - B = m : ℤ`, real common shift `s ≥ 0`, and
every `τ = x + i y ∈ ℍ`,
`poincareSum (psiAB A B s m) τ = psiAB A B s m τ + √y ∑' J : ℤ, e^{2πi J x} ∫_{|J|}^∞ e^{-2πyE} rhoAB A B s m E J dE`,
with absolute convergence of the `c`-sum (`summable_norm_rhoABTerm`), `E`-integral
(`integrableOn_laplace_rhoAB`), and `J`-sum (`summable_norm_fourier_laplace_rhoAB`). -/
theorem elementary_poincare_expansion {A B : ℂ} {m : ℤ} (hm : A - B = (m : ℂ))
    {s : ℝ} (hs : 0 ≤ s) (τ : ℍ) :
    poincareSum (psiAB A B s m) τ =
      psiAB A B s m τ +
        ((Real.sqrt τ.im : ℝ) : ℂ) *
          ∑' J : ℤ,
            cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
              ∫ E in Ioi |(J : ℝ)|,
                cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) * rhoAB A B s m E J := by
  rw [poincareSum_eq_seed_add_tsum (psiAB_T_smul A B s m)
    (summable_norm_liftSeed_psiAB A B hs m τ)]
  congr 1
  have hstep1 :
      (∑' c : ℕ+, ∑ d0 : (ZMod c)ˣ, ∑' n : ℤ, liftSeed (psiAB A B s m) (rowCD c d0 n) τ) =
        ∑' c : ℕ+, ((Real.sqrt τ.im : ℝ) : ℂ) *
          ∑' J : ℤ, fourierBlockTerm A B s m τ c J := by
    refine tsum_congr fun c => ?_
    rw [sum_units_tsum_liftSeed_psiAB_rowCD hm hs c τ, ← tsum_mul_left]
    refine tsum_congr fun J => ?_
    unfold fourierBlockTerm
    ring
  rw [hstep1, tsum_mul_left]
  congr 1
  rw [tsum_comm_of_summable_uncurry (fourierBlockTerm A B s m τ)
    (summable_prod_fourier_term A B hs m τ)]
  refine tsum_congr fun J => ?_
  simp only [fourierBlockTerm]
  rw [tsum_mul_left]
  congr 1
  have hterm :
      (∑' c : ℕ+, ((c : ℝ) : ℂ)⁻¹ * kloo c m J *
          𝓕 (commonShiftTransform (c : ℝ) τ.im A B s) (J : ℝ)) =
        ∑' c : ℕ+, ∫ E in Ioi |(J : ℝ)|,
          cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) * rhoABTerm c A B s m E J :=
    tsum_congr fun c => fourier_term_eq_integral_rhoABTerm τ.im_pos A B hs m c J
  rw [hterm]
  exact tsum_integral_laplace_rhoABTerm τ.im_pos A B hs m J

/-- Physical-slice `(β_L, β_R)` form of `elementary_poincare_expansion` (`isl:F1`(3) setup, for P5):
dividing by `√(Im τ)` with `β_L = y - ix`, `β_R = y + ix` puts both seed and spectral sides into
joint-Laplace form `exp(-2π(β_L t_L + β_R t_R))` with `t_L = (E + J)/2`, `t_R = (E - J)/2`. -/
theorem elementary_poincare_expansion_beta {A B : ℂ} {m : ℤ} (hm : A - B = (m : ℂ))
    {s : ℝ} (hs : 0 ≤ s) (τ : ℍ) :
    poincareSum (psiAB A B s m) τ / ((Real.sqrt τ.im : ℝ) : ℂ) =
      (cexp (-(2 * π) * (((τ.im : ℂ) - (τ.re : ℂ) * I) * A +
          ((τ.im : ℂ) + (τ.re : ℂ) * I) * B)) -
        cexp (-(2 * π) * (((τ.im : ℂ) - (τ.re : ℂ) * I) * (A + s) +
          ((τ.im : ℂ) + (τ.re : ℂ) * I) * (B + s)))) +
      ∑' J : ℤ,
        ∫ E in Ioi |(J : ℝ)|,
          cexp (-(2 * π) * (((τ.im : ℂ) - (τ.re : ℂ) * I) * (((E + (J : ℝ)) / 2 : ℝ) : ℂ) +
            ((τ.im : ℂ) + (τ.re : ℂ) * I) * (((E - (J : ℝ)) / 2 : ℝ) : ℂ))) *
            rhoAB A B s m E J := by
  have hsq : ((Real.sqrt τ.im : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr τ.im_pos).ne'
  rw [elementary_poincare_expansion hm hs τ, psiAB_eq_beta_sub hm s τ, ← mul_add,
    mul_div_cancel_left₀ _ hsq]
  congr 1
  refine tsum_congr fun J => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Poincare.psiAB_T_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.psiAB_T_smul

/-- info: 'FormalResearch.ModularBootstrap.Poincare.norm_psiAB_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.norm_psiAB_le

/-- info: 'FormalResearch.ModularBootstrap.Poincare.summable_norm_liftSeed_psiAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.summable_norm_liftSeed_psiAB

/-- info: 'FormalResearch.ModularBootstrap.Poincare.tendstoLocallyUniformly_poincareSum_psiAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.tendstoLocallyUniformly_poincareSum_psiAB

/-- info: 'FormalResearch.ModularBootstrap.Poincare.poincareSum_psiAB_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.poincareSum_psiAB_smul

/-- info: 'FormalResearch.ModularBootstrap.Poincare.liftSeed_psiAB_rowCD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.liftSeed_psiAB_rowCD

/-- info: 'FormalResearch.ModularBootstrap.Poincare.tsum_liftSeed_psiAB_rowCD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.tsum_liftSeed_psiAB_rowCD

/-- info: 'FormalResearch.ModularBootstrap.Poincare.sum_units_tsum_liftSeed_psiAB_rowCD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.sum_units_tsum_liftSeed_psiAB_rowCD

/-- info: 'FormalResearch.ModularBootstrap.Poincare.summable_norm_rhoABTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.summable_norm_rhoABTerm

/-- info: 'FormalResearch.ModularBootstrap.Poincare.norm_rhoAB_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.norm_rhoAB_le

/-- info: 'FormalResearch.ModularBootstrap.Poincare.integrableOn_laplace_rhoAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.integrableOn_laplace_rhoAB

/-- info: 'FormalResearch.ModularBootstrap.Poincare.summable_norm_fourier_laplace_rhoAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.summable_norm_fourier_laplace_rhoAB

/-- info: 'FormalResearch.ModularBootstrap.Poincare.elementary_poincare_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.elementary_poincare_expansion

/-- info: 'FormalResearch.ModularBootstrap.Poincare.elementary_poincare_expansion_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.elementary_poincare_expansion_beta

/-- info: 'FormalResearch.ModularBootstrap.Poincare.integrableOn_and_integral_exp_mul_norm_rhoAB_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.integrableOn_and_integral_exp_mul_norm_rhoAB_le

/-- info: 'FormalResearch.ModularBootstrap.Poincare.summable_integral_exp_mul_norm_rhoAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.summable_integral_exp_mul_norm_rhoAB

end FormalResearch.ModularBootstrap.Poincare
