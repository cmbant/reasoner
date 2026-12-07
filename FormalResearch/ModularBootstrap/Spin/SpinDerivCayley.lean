module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinDTensorCayley

/-!
# Cayley change of variables and finite-order derivative functionals (`isl:finite`)

Bridges the paper's finite-order derivative functionals
`∂_{β_L}^k ∂_{β_R}^l X_{β_L, β_R}|_{β_L = β_R = 1}` (`k + l ≤ P`) of
`CFT/modular_bootstrap/paper/spinning_integer_overview.tex` (`isl:finite`) and
`spinning_dual.tex` (Section 1.2) to the Laguerre polynomial space `spinOddLagPolySpace P`.

Pieces:
1. Triangular chain rule via Mathlib's Faà di Bruno formula (`iteratedDeriv_comp_triangular`,
   `faaDiBrunoCoef_diag`), specialized to the Cayley map `φ(ϖ) = (1 + ϖ)/(1 - ϖ)` and its
   inverse `ψ(β) = (β - 1)/(β + 1)`.
2. Real power series derivatives (`hasFPowerSeriesOnBall_of_hasSum_real`,
   `iteratedDeriv_zero_of_hasSum_real`), the `(1 - ϖ)^{±1/2}` prefactor via Leibniz's rule
   (`cayleyToDerivCoef`, `derivToCayleyCoef`, `iteratedDeriv_one_eq_sum_cayley`,
   `cayley_coeff_eq_sum_iteratedDeriv`), and specialization to the 1D thermal factors
   `spinThermE` and `spinThermETilde` via `LP.hasSum_lagL_gen_real`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set Finset
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.LP

/-! ### Piece 1: Triangular chain rule and the Cayley change of variables -/

/-- Forward Cayley map `φ(ϖ) = (1 + ϖ) / (1 - ϖ)` taking `(-1, 1)` to `(0, ∞)`. -/
noncomputable def cayleyBeta (ϖ : ℝ) : ℝ := (1 + ϖ) / (1 - ϖ)

/-- Inverse Cayley map `ψ(β) = (β - 1) / (β + 1)` taking `(0, ∞)` to `(-1, 1)`. -/
noncomputable def cayleyVarpi (β : ℝ) : ℝ := (β - 1) / (β + 1)

lemma cayleyBeta_zero : cayleyBeta 0 = 1 := by
  unfold cayleyBeta; norm_num

lemma cayleyVarpi_one : cayleyVarpi 1 = 0 := by
  unfold cayleyVarpi; norm_num

lemma cayleyBeta_cayleyVarpi {β : ℝ} (hβ : β ≠ -1) : cayleyBeta (cayleyVarpi β) = β := by
  unfold cayleyBeta cayleyVarpi
  have h1 : β + 1 ≠ 0 := by intro h; exact hβ (by linarith only [h])
  field_simp [h1]
  ring

lemma cayleyVarpi_cayleyBeta {ϖ : ℝ} (hϖ : ϖ ≠ 1) : cayleyVarpi (cayleyBeta ϖ) = ϖ := by
  unfold cayleyBeta cayleyVarpi
  have h1 : 1 - ϖ ≠ 0 := sub_ne_zero.mpr hϖ.symm
  field_simp [h1]
  ring

lemma contDiffAt_cayleyBeta {ϖ : ℝ} (hϖ : ϖ ≠ 1) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n cayleyBeta ϖ := by
  unfold cayleyBeta
  exact (contDiffAt_const.add contDiffAt_id).div
    (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.mpr hϖ.symm)

lemma contDiffAt_cayleyVarpi {β : ℝ} (hβ : β ≠ -1) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n cayleyVarpi β := by
  unfold cayleyVarpi
  exact (contDiffAt_id.sub contDiffAt_const).div
    (contDiffAt_id.add contDiffAt_const) (by intro h; exact hβ (by linarith only [h]))

lemma hasDerivAt_cayleyBeta_zero : HasDerivAt cayleyBeta 2 0 := by
  unfold cayleyBeta
  have h1 : HasDerivAt (fun ϖ : ℝ => 1 + ϖ) 1 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id' (0 : ℝ))
  have h2 : HasDerivAt (fun ϖ : ℝ => 1 - ϖ) (-1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))
  exact (h1.fun_div h2 (by norm_num)).congr_deriv (by norm_num)

lemma deriv_cayleyBeta_zero : deriv cayleyBeta 0 = 2 :=
  hasDerivAt_cayleyBeta_zero.deriv

lemma hasDerivAt_cayleyVarpi_one : HasDerivAt cayleyVarpi (1 / 2) 1 := by
  unfold cayleyVarpi
  have h1 : HasDerivAt (fun β : ℝ => β - 1) 1 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).fun_sub (hasDerivAt_const (1 : ℝ) (1 : ℝ))
  have h2 : HasDerivAt (fun β : ℝ => β + 1) 1 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).fun_add (hasDerivAt_const (1 : ℝ) (1 : ℝ))
  exact (h1.fun_div h2 (by norm_num)).congr_deriv (by norm_num)

lemma deriv_cayleyVarpi_one : deriv cayleyVarpi 1 = 1 / 2 :=
  hasDerivAt_cayleyVarpi_one.deriv

/-- Universal Faà di Bruno coefficient for `(F ∘ φ)^{(k)}(x₀)` multiplying `F^{(j)}(φ x₀)`:
sum over ordered finpartitions of `Fin k` of length `j`. Independent of `F`. -/
noncomputable def faaDiBrunoCoef (φ : ℝ → ℝ) (x₀ : ℝ) (k j : ℕ) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition k => c.length = j),
    ∏ m : Fin c.length, iteratedDeriv (c.partSize m) φ x₀

private lemma orderedFinpartition_eq_atomic_of_length_eq {k : ℕ}
    (c : OrderedFinpartition k) (hc : c.length = k) :
    c = OrderedFinpartition.atomic k := by
  rcases c with ⟨len, ps, hps, emb, hemb, hparts, hdisj, hcov⟩
  dsimp only at hc
  subst hc
  have hsum_le : ∑ m : Fin len, ps m ≤ len := by
    have hcard := Fintype.card_le_of_injective _
      (OrderedFinpartition.emb_injective ⟨len, ps, hps, emb, hemb, hparts, hdisj, hcov⟩)
    simpa [Fintype.card_sigma, Fintype.card_fin] using hcard
  have hpart1 : ∀ m : Fin len, ps m = 1 := by
    intro m
    by_contra hne
    have hge2 : 2 ≤ ps m := by
      have hpos := hps m
      omega
    have hsum_ge : len + 1 ≤ ∑ i : Fin len, ps i := by
      have h1 : ∑ i ∈ Finset.univ.erase m, 1 ≤ ∑ i ∈ Finset.univ.erase m, ps i :=
        Finset.sum_le_sum fun i _ => hps i
      have h2 := Finset.add_sum_erase Finset.univ ps (Finset.mem_univ m)
      have h3 : (Finset.univ.erase m).card = len - 1 := by
        simp [Finset.card_erase_of_mem]
      have hpos_len : 0 < len := lt_of_le_of_lt (Nat.zero_le _) m.isLt
      simp only [Finset.sum_const, smul_eq_mul, mul_one, h3] at h1
      omega
    omega
  -- The `StrictMono` map `Fin len → Fin len` given by the single elements of each part is the identity.
  let e : Fin len → Fin len := fun m => emb m ⟨0, by rw [hpart1]; norm_num⟩
  have he_strict : StrictMono e := by
    intro a b hab
    have h1 := hparts hab
    have hcast : ∀ i : Fin len,
        (⟨ps i - 1, Nat.sub_one_lt_of_lt (hps i)⟩ : Fin (ps i)) =
          ⟨0, by rw [hpart1 i]; norm_num⟩ := fun i => by
      ext; simp [hpart1 i]
    simpa only [e, hcast] using h1
  have he_id : ∀ m : Fin len, e m = m := by
    intro m
    have hge : ∀ n : ℕ, ∀ hn : n < len, n ≤ (e ⟨n, hn⟩).val := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have hn' : n < len := Nat.lt_of_succ_lt hn
        have hlt : (e ⟨n, hn'⟩).val < (e ⟨n + 1, hn⟩).val :=
          he_strict (show (⟨n, hn'⟩ : Fin len) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hn') hlt)
    have hle : ∀ d : ℕ, ∀ j : Fin len, len - 1 - j.val = d → (e j).val ≤ j.val := by
      intro d
      induction d with
      | zero =>
        intro j hj
        have hjl := j.isLt
        have he_lt := (e j).isLt
        omega
      | succ d ih =>
        intro j hj
        have hjl := j.isLt
        have hj1 : j.val + 1 < len := by omega
        have hlt : (e j).val < (e ⟨j.val + 1, hj1⟩).val :=
          he_strict (show j < ⟨j.val + 1, hj1⟩ from Nat.lt_succ_self j.val)
        have hle' : (e ⟨j.val + 1, hj1⟩).val ≤ j.val + 1 := ih ⟨j.val + 1, hj1⟩ (by dsimp only; omega)
        omega
    exact Fin.ext (le_antisymm (hle (len - 1 - m.val) m rfl) (hge m.val m.isLt))
  ext
  · rfl
  · refine Function.hfunext rfl fun m₁ m₂ hm => ?_
    cases hm
    exact heq_of_eq (hpart1 m₁)
  · refine Function.hfunext rfl fun m₁ m₂ hm => ?_
    cases hm
    refine Function.hfunext (by dsimp only; rw [hpart1 m₁]; rfl) fun r₁ r₂ hr => ?_
    have hr1 : r₁ = ⟨0, by dsimp only; rw [hpart1 m₁]; norm_num⟩ := by
      ext
      have hlt : r₁.val < 1 := lt_of_lt_of_eq r₁.isLt (hpart1 m₁)
      dsimp only
      omega
    rw [hr1]
    exact heq_of_eq (he_id m₁)

/-- Diagonal Faà di Bruno coefficient: `a_{k,k} = φ'(x₀)^k`. -/
theorem faaDiBrunoCoef_diag (φ : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    faaDiBrunoCoef φ x₀ k k = (deriv φ x₀) ^ k := by
  unfold faaDiBrunoCoef
  have hfilt : Finset.univ.filter (fun c : OrderedFinpartition k => c.length = k) =
      {OrderedFinpartition.atomic k} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨orderedFinpartition_eq_atomic_of_length_eq c, fun h => by rw [h]; rfl⟩
  rw [hfilt, Finset.sum_singleton]
  change ∏ _m : Fin k, iteratedDeriv 1 φ x₀ = (deriv φ x₀) ^ k
  simp [iteratedDeriv_one]

/-- **Piece 1: Triangular chain rule.** For `F` smooth of order `k` at `φ x₀` and `φ` smooth of
order `k` at `x₀`, `(F ∘ φ)^{(k)}(x₀) = ∑_{j ≤ k} a_{k,j} F^{(j)}(φ x₀)` with universal
coefficients `a_{k,j} = faaDiBrunoCoef φ x₀ k j` independent of `F` and diagonal
`a_{k,k} = φ'(x₀)^k`. -/
theorem iteratedDeriv_comp_triangular {F φ : ℝ → ℝ} {x₀ : ℝ} {k : ℕ}
    (hF : ContDiffAt ℝ k F (φ x₀)) (hφ : ContDiffAt ℝ k φ x₀) :
    iteratedDeriv k (F ∘ φ) x₀ =
      ∑ j ∈ Finset.range (k + 1), faaDiBrunoCoef φ x₀ k j * iteratedDeriv j F (φ x₀) := by
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hF hφ le_rfl]
  have hmap : ∀ c ∈ (Finset.univ : Finset (OrderedFinpartition k)),
      c.length ∈ Finset.range (k + 1) := fun c _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le c.length_le)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold faaDiBrunoCoef
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [mul_comm]
  congr 1
  rw [(Finset.mem_filter.mp hc).2]

/-- Specialization of Piece 1 to the forward Cayley map `φ(ϖ) = (1 + ϖ)/(1 - ϖ)` at `ϖ = 0`:
`(F ∘ φ)^{(k)}(0) = ∑_{j ≤ k} a_{k,j} F^{(j)}(1)` with `a_{k,k} = 2^k ≠ 0`. -/
theorem iteratedDeriv_comp_cayleyBeta {F : ℝ → ℝ} {k : ℕ} (hF : ContDiffAt ℝ k F 1) :
    iteratedDeriv k (F ∘ cayleyBeta) 0 =
      ∑ j ∈ Finset.range (k + 1), faaDiBrunoCoef cayleyBeta 0 k j * iteratedDeriv j F 1 := by
  have h := iteratedDeriv_comp_triangular (φ := cayleyBeta) (x₀ := 0)
    (by simpa only [cayleyBeta_zero] using hF) (contDiffAt_cayleyBeta (by norm_num) k)
  simpa only [cayleyBeta_zero] using h

/-- Diagonal coefficient of the forward Cayley chain rule is `2^k ≠ 0`. -/
theorem faaDiBrunoCoef_cayleyBeta_diag (k : ℕ) :
    faaDiBrunoCoef cayleyBeta 0 k k = 2 ^ k ∧ faaDiBrunoCoef cayleyBeta 0 k k ≠ 0 := by
  rw [faaDiBrunoCoef_diag, deriv_cayleyBeta_zero]
  exact ⟨rfl, by positivity⟩

/-- `iteratedDerivWithin` form of the forward Cayley chain rule on `Ioo (-1) 1` / `Ioi 0`. -/
theorem iteratedDerivWithin_comp_cayleyBeta {F : ℝ → ℝ} {k : ℕ}
    (hF : ContDiffOn ℝ k F (Ioi 0)) :
    iteratedDerivWithin k (F ∘ cayleyBeta) (Ioo (-1) 1) 0 =
      ∑ j ∈ Finset.range (k + 1),
        faaDiBrunoCoef cayleyBeta 0 k j * iteratedDerivWithin j F (Ioi 0) 1 := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioo h0]
  have hF1 : ContDiffAt ℝ k F 1 := hF.contDiffAt (isOpen_Ioi.mem_nhds h1)
  rw [iteratedDeriv_comp_cayleyBeta hF1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioi h1]

/-- Specialization of Piece 1 to the inverse Cayley map `ψ(β) = (β - 1)/(β + 1)` at `β = 1`:
`F^{(k)}(1) = ∑_{j ≤ k} b_{k,j} (F ∘ φ)^{(j)}(0)` with `b_{k,k} = (1/2)^k ≠ 0`. -/
theorem iteratedDeriv_eq_sum_cayleyBeta {F : ℝ → ℝ} {k : ℕ} (hF : ContDiffAt ℝ k F 1) :
    iteratedDeriv k F 1 =
      ∑ j ∈ Finset.range (k + 1),
        faaDiBrunoCoef cayleyVarpi 1 k j * iteratedDeriv j (F ∘ cayleyBeta) 0 := by
  have hcomp : ContDiffAt ℝ k (F ∘ cayleyBeta) (cayleyVarpi 1) := by
    rw [cayleyVarpi_one]
    exact (by simpa only [cayleyBeta_zero] using hF : ContDiffAt ℝ k F (cayleyBeta 0)).comp 0
      (contDiffAt_cayleyBeta (by norm_num) k)
  have h := iteratedDeriv_comp_triangular (F := F ∘ cayleyBeta) (φ := cayleyVarpi) (x₀ := 1)
    hcomp (contDiffAt_cayleyVarpi (by norm_num) k)
  have heq : ((F ∘ cayleyBeta) ∘ cayleyVarpi) =ᶠ[𝓝 (1 : ℝ)] F := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi (0 : ℝ))] with β hβ
    simp only [Function.comp_apply]
    rw [cayleyBeta_cayleyVarpi (by linarith only [show (0 : ℝ) < β from hβ])]
  rw [heq.iteratedDeriv_eq k, cayleyVarpi_one] at h
  exact h

/-- Diagonal coefficient of the inverse Cayley chain rule is `(1/2)^k ≠ 0`. -/
theorem faaDiBrunoCoef_cayleyVarpi_diag (k : ℕ) :
    faaDiBrunoCoef cayleyVarpi 1 k k = (1 / 2 : ℝ) ^ k ∧ faaDiBrunoCoef cayleyVarpi 1 k k ≠ 0 := by
  rw [faaDiBrunoCoef_diag, deriv_cayleyVarpi_one]
  exact ⟨rfl, by positivity⟩

/-! ### Piece 2: Real power series derivatives, `(1 - ϖ)^{±1/2}` prefactor, and Laguerre series -/

/-- A real power series summing to `g` on `(-r, r)` (`r > 0`) gives a `HasFPowerSeriesOnBall`
at `0` of radius `ENNReal.ofReal r`. -/
theorem hasFPowerSeriesOnBall_of_hasSum_real {g : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ ϖ : ℝ, |ϖ| < r → HasSum (fun m : ℕ => c m * ϖ ^ m) (g ϖ)) :
    HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℝ c) 0 (ENNReal.ofReal r) := by
  set p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c with hp
  have hrad : ENNReal.ofReal r ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r' hr' => ?_
    have hr'r : (r' : ℝ) < r := by
      rw [← ENNReal.ofReal_coe_nnreal] at hr'
      exact (ENNReal.ofReal_lt_ofReal_iff hr).1 hr'
    refine p.le_radius_of_tendsto (l := 0) ?_
    have hsum := h r' (by rw [NNReal.abs_eq]; exact hr'r)
    have ht : Tendsto (fun m => ‖c m * (r' : ℝ) ^ m‖) atTop (𝓝 0) :=
      hsum.summable.tendsto_atTop_zero.norm.trans (by simp)
    refine ht.congr fun m => ?_
    rw [hp, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul, abs_pow,
      NNReal.abs_eq]
    simp
  refine ⟨hrad, ENNReal.ofReal_pos.2 hr, fun {y} hy => ?_⟩
  have hy' : |y| < r := by
    rw [Metric.mem_eball, edist_zero_right] at hy
    have he : ‖y‖ₑ = ENNReal.ofReal |y| := by simp [Real.eNorm_eq_ofReal_abs]
    rw [he] at hy
    exact (ENNReal.ofReal_lt_ofReal_iff hr).1 hy
  simpa [hp, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using h y hy'

/-- If `g ϖ = ∑ c_m ϖ^m` on `(-r, r)` (`r > 0`), then `g` is smooth at `0` and
`g^{(m)}(0) = m! · c_m`. -/
theorem iteratedDeriv_zero_of_hasSum_real {g : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ ϖ : ℝ, |ϖ| < r → HasSum (fun m : ℕ => c m * ϖ ^ m) (g ϖ)) (m : ℕ) :
    ContDiffAt ℝ m g 0 ∧ iteratedDeriv m g 0 = (m.factorial : ℝ) * c m := by
  have hball := hasFPowerSeriesOnBall_of_hasSum_real hr h
  refine ⟨hball.analyticAt.contDiffAt.of_le le_top, ?_⟩
  have hfs := hball.factorial_smul 1 m
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hfs]
  simp [smul_eq_mul]

private lemma contDiffAt_one_sub_rpow_zero (s : ℝ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun ϖ : ℝ => (1 - ϖ) ^ s) 0 := by
  have h1 : ContDiffAt ℝ n (fun ϖ : ℝ => (1 : ℝ) - ϖ) 0 := contDiffAt_const.sub contDiffAt_id
  exact h1.rpow_const_of_ne (by norm_num : (1 : ℝ) - 0 ≠ 0)

/-- Universal lower-triangular coefficient matrix expressing `F^{(k)}(1)` in terms of the
Cayley power-series coefficients `c_m` when `F(φ(ϖ)) = (1 - ϖ)^{1/2} ∑ c_m ϖ^m`. -/
noncomputable def cayleyToDerivCoef (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc m k,
    faaDiBrunoCoef cayleyVarpi 1 k j *
      ((j.choose m : ℝ) * (m.factorial : ℝ) *
        iteratedDeriv (j - m) (fun ϖ : ℝ => (1 - ϖ) ^ (1 / 2 : ℝ)) 0)

/-- Universal lower-triangular coefficient matrix expressing the Cayley power-series
coefficient `c_m` in terms of `F^{(k)}(1)` when `F(φ(ϖ)) = (1 - ϖ)^{1/2} ∑ c_m ϖ^m`. -/
noncomputable def derivToCayleyCoef (m k : ℕ) : ℝ :=
  ((m.factorial : ℝ)⁻¹) * ∑ j ∈ Finset.Icc k m,
    (m.choose j : ℝ) * iteratedDeriv (m - j) (fun ϖ : ℝ => (1 - ϖ) ^ (-(1 / 2 : ℝ))) 0 *
      faaDiBrunoCoef cayleyBeta 0 j k

/-- Diagonal entry of `cayleyToDerivCoef`: `(1/2)^k · k! ≠ 0`. -/
theorem cayleyToDerivCoef_diag (k : ℕ) :
    cayleyToDerivCoef k k = (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) ∧ cayleyToDerivCoef k k ≠ 0 := by
  have heq : cayleyToDerivCoef k k = (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) := by
    unfold cayleyToDerivCoef
    rw [Finset.Icc_self, Finset.sum_singleton, (faaDiBrunoCoef_cayleyVarpi_diag k).1]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero, sub_zero,
      Real.one_rpow, mul_one]
  exact ⟨heq, by rw [heq]; positivity⟩

/-- Diagonal entry of `derivToCayleyCoef`: `(m!)⁻¹ · 2^m ≠ 0`. -/
theorem derivToCayleyCoef_diag (m : ℕ) :
    derivToCayleyCoef m m = (m.factorial : ℝ)⁻¹ * 2 ^ m ∧ derivToCayleyCoef m m ≠ 0 := by
  have heq : derivToCayleyCoef m m = (m.factorial : ℝ)⁻¹ * 2 ^ m := by
    unfold derivToCayleyCoef
    rw [Finset.Icc_self, Finset.sum_singleton, (faaDiBrunoCoef_cayleyBeta_diag m).1]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero, sub_zero,
      Real.one_rpow, mul_one]
  exact ⟨heq, by rw [heq]; positivity⟩

private lemma sum_range_triangular_swap {N : ℕ} (f : ℕ → ℕ → ℝ) :
    ∑ j ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (j + 1), f j m =
      ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.Icc m N, f j m := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    omega
  · intro p₁ _ p₂ _ h
    rcases p₁ with ⟨j₁, m₁⟩
    rcases p₂ with ⟨j₂, m₂⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
    exact ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
  · intro p _; rfl

/-- **Universal Cayley-to-derivative identity**: if `F` is smooth at `1` and on `(-r, r)`
(`0 < r ≤ 1`) we have `∑ c_m ϖ^m = (1 - ϖ)^{-1/2} F(φ(ϖ))`, then
`F^{(k)}(1) = ∑_{m ≤ k} cayleyToDerivCoef k m · c_m`. -/
theorem iteratedDeriv_one_eq_sum_cayley {F : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {k : ℕ} (hF : ContDiffAt ℝ k F 1)
    (hsum : ∀ ϖ : ℝ, |ϖ| < r →
      HasSum (fun m : ℕ => c m * ϖ ^ m) ((1 - ϖ) ^ (-(1 / 2 : ℝ)) * F (cayleyBeta ϖ))) :
    iteratedDeriv k F 1 =
      ∑ m ∈ Finset.range (k + 1), cayleyToDerivCoef k m * c m := by
  let g : ℝ → ℝ := fun ϖ => (1 - ϖ) ^ (-(1 / 2 : ℝ)) * F (cayleyBeta ϖ)
  have hcomp_eq : (F ∘ cayleyBeta) =ᶠ[𝓝 (0 : ℝ)]
      (fun ϖ => g ϖ * (1 - ϖ) ^ (1 / 2 : ℝ)) := by
    have hmem : Metric.ball (0 : ℝ) r ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr
    filter_upwards [hmem] with ϖ hϖ
    have hϖr : |ϖ| < r := by simpa [Real.dist_eq] using hϖ
    have h1ϖ : 0 < 1 - ϖ := by linarith only [(abs_lt.1 hϖr).2, hr1]
    simp only [Function.comp_apply, g]
    have hmul : (1 - ϖ) ^ (-(1 / 2 : ℝ)) * (1 - ϖ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add h1ϖ]; norm_num
    linear_combination -F (cayleyBeta ϖ) * hmul
  rw [iteratedDeriv_eq_sum_cayleyBeta hF]
  have hinner : ∀ j ∈ Finset.range (k + 1),
      iteratedDeriv j (F ∘ cayleyBeta) 0 =
        ∑ m ∈ Finset.range (j + 1),
          ((j.choose m : ℝ) * (m.factorial : ℝ) *
            iteratedDeriv (j - m) (fun ϖ : ℝ => (1 - ϖ) ^ (1 / 2 : ℝ)) 0) * c m := by
    intro j _
    rw [hcomp_eq.iteratedDeriv_eq j]
    have hg_cd : ContDiffAt ℝ j g 0 := (iteratedDeriv_zero_of_hasSum_real hr hsum j).1
    have hp_cd : ContDiffAt ℝ j (fun ϖ : ℝ => (1 - ϖ) ^ (1 / 2 : ℝ)) 0 :=
      contDiffAt_one_sub_rpow_zero (1 / 2) j
    have hmul := iteratedDeriv_fun_mul hg_cd hp_cd
    rw [hmul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [(iteratedDeriv_zero_of_hasSum_real hr hsum m).2]
    ring
  calc ∑ j ∈ Finset.range (k + 1),
          faaDiBrunoCoef cayleyVarpi 1 k j * iteratedDeriv j (F ∘ cayleyBeta) 0
      = ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (j + 1),
          (faaDiBrunoCoef cayleyVarpi 1 k j *
            ((j.choose m : ℝ) * (m.factorial : ℝ) *
              iteratedDeriv (j - m) (fun ϖ : ℝ => (1 - ϖ) ^ (1 / 2 : ℝ)) 0)) * c m := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hinner j hj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ m ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc m k,
          (faaDiBrunoCoef cayleyVarpi 1 k j *
            ((j.choose m : ℝ) * (m.factorial : ℝ) *
              iteratedDeriv (j - m) (fun ϖ : ℝ => (1 - ϖ) ^ (1 / 2 : ℝ)) 0)) * c m :=
        sum_range_triangular_swap _
    _ = ∑ m ∈ Finset.range (k + 1), cayleyToDerivCoef k m * c m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold cayleyToDerivCoef
        rw [Finset.sum_mul]

/-- **Universal derivative-to-Cayley identity**: under the same hypotheses,
`c_m = ∑_{k ≤ m} derivToCayleyCoef m k · F^{(k)}(1)`. -/
theorem cayley_coeff_eq_sum_iteratedDeriv {F : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hF : ContDiffAt ℝ m F 1)
    (hsum : ∀ ϖ : ℝ, |ϖ| < r →
      HasSum (fun n : ℕ => c n * ϖ ^ n) ((1 - ϖ) ^ (-(1 / 2 : ℝ)) * F (cayleyBeta ϖ))) :
    c m = ∑ k ∈ Finset.range (m + 1), derivToCayleyCoef m k * iteratedDeriv k F 1 := by
  let g : ℝ → ℝ := fun ϖ => (1 - ϖ) ^ (-(1 / 2 : ℝ)) * F (cayleyBeta ϖ)
  have hderiv_g : iteratedDeriv m g 0 = (m.factorial : ℝ) * c m :=
    (iteratedDeriv_zero_of_hasSum_real hr hsum m).2
  have hcomp_cd : ContDiffAt ℝ m (F ∘ cayleyBeta) 0 :=
    (by simpa only [cayleyBeta_zero] using hF : ContDiffAt ℝ m F (cayleyBeta 0)).comp 0
      (contDiffAt_cayleyBeta (by norm_num) m)
  have hp_cd : ContDiffAt ℝ m (fun ϖ : ℝ => (1 - ϖ) ^ (-(1 / 2 : ℝ))) 0 :=
    contDiffAt_one_sub_rpow_zero (-(1 / 2)) m
  have hg_eq : g = fun ϖ => (F ∘ cayleyBeta) ϖ * (1 - ϖ) ^ (-(1 / 2 : ℝ)) := by
    ext ϖ; dsimp only [g, Function.comp_apply]; ring
  have hleib : iteratedDeriv m g 0 =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * iteratedDeriv j (F ∘ cayleyBeta) 0 *
          iteratedDeriv (m - j) (fun ϖ : ℝ => (1 - ϖ) ^ (-(1 / 2 : ℝ))) 0 := by
    rw [hg_eq]
    exact iteratedDeriv_fun_mul hcomp_cd hp_cd
  have hsub : iteratedDeriv m g 0 =
      ∑ k ∈ Finset.range (m + 1),
        (∑ j ∈ Finset.Icc k m,
          (m.choose j : ℝ) * iteratedDeriv (m - j) (fun ϖ : ℝ => (1 - ϖ) ^ (-(1 / 2 : ℝ))) 0 *
            faaDiBrunoCoef cayleyBeta 0 j k) * iteratedDeriv k F 1 := by
    rw [hleib]
    calc ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * iteratedDeriv j (F ∘ cayleyBeta) 0 *
              iteratedDeriv (m - j) (fun ϖ : ℝ => (1 - ϖ) ^ (-(1 / 2 : ℝ))) 0
        = ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1),
            ((m.choose j : ℝ) * iteratedDeriv (m - j) (fun ϖ : ℝ => (1 - ϖ) ^ (-(1 / 2 : ℝ))) 0 *
              faaDiBrunoCoef cayleyBeta 0 j k) * iteratedDeriv k F 1 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hFj : ContDiffAt ℝ j F 1 := hF.of_le (by exact_mod_cast hjm)
          rw [iteratedDeriv_comp_cayleyBeta hFj, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.Icc k m,
            ((m.choose j : ℝ) * iteratedDeriv (m - j) (fun ϖ : ℝ => (1 - ϖ) ^ (-(1 / 2 : ℝ))) 0 *
              faaDiBrunoCoef cayleyBeta 0 j k) * iteratedDeriv k F 1 :=
          sum_range_triangular_swap _
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [hderiv_g] at hsub
  have hc : c m = ((m.factorial : ℝ)⁻¹) * ((m.factorial : ℝ) * c m) := by field_simp [hfac_ne]
  rw [hc, hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold derivToCayleyCoef
  ring

/-! #### Specialization to the 1D thermal factors `E(β, t)` and `Ẽ(β, t)` -/

/-- Direct 1D thermal factor `E(t, β) = exp(-2π β t)`. -/
noncomputable def spinThermE (t β : ℝ) : ℝ :=
  Real.exp (-2 * π * β * t)

/-- Modular-dual 1D thermal factor `Ẽ(t, β) = β^{-1/2} exp(-2π t / β)`. -/
noncomputable def spinThermETilde (t β : ℝ) : ℝ :=
  β ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * π * t / β)

lemma contDiffAt_spinThermE (t : ℝ) {β : ℝ} (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (spinThermE t) β := by
  unfold spinThermE
  exact ((contDiffAt_const.mul contDiffAt_id).mul contDiffAt_const).exp

lemma contDiffAt_spinThermETilde (t : ℝ) {β : ℝ} (hβ : β ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (spinThermETilde t) β := by
  unfold spinThermETilde
  exact (contDiffAt_id.rpow_const_of_ne hβ).mul ((contDiffAt_const.div contDiffAt_id hβ).exp)

/-- 1D Laguerre generating series for `E(t, φ(ϖ))` on `|ϖ| < 1`. -/
lemma hasSum_lagPsi_spinThermE (t : ℝ) {ϖ : ℝ} (hϖ : |ϖ| < 1) :
    HasSum (fun m : ℕ => lagPsi (1 / 2) m t * ϖ ^ m)
      ((1 - ϖ) ^ (-(1 / 2 : ℝ)) * spinThermE t (cayleyBeta ϖ)) := by
  have h1 : 0 < 1 - ϖ := by linarith only [(abs_lt.1 hϖ).2]
  have h := (hasSum_lagL_gen_real (w := 1 / 2) (by norm_num) (4 * π * t) hϖ).mul_left
    (Real.exp (-2 * π * t))
  convert h using 1
  · ext m; unfold lagPsi; ring
  · unfold lagGenReal spinThermE cayleyBeta
    have hexp : Real.exp (-2 * π * t) * Real.exp (-(4 * π * t) * ϖ / (1 - ϖ)) =
        Real.exp (-2 * π * ((1 + ϖ) / (1 - ϖ)) * t) := by
      rw [← Real.exp_add]; congr 1; field_simp [h1.ne']; ring
    rw [← mul_left_comm, hexp]

/-- 1D Laguerre generating series for `Ẽ(t, φ(ϖ))` on `|ϖ| < 1`. -/
lemma hasSum_lagPsi_spinThermETilde (t : ℝ) {ϖ : ℝ} (hϖ : |ϖ| < 1) :
    HasSum (fun m : ℕ => ((-1 : ℝ) ^ m * lagPsi (1 / 2) m t) * ϖ ^ m)
      ((1 - ϖ) ^ (-(1 / 2 : ℝ)) * spinThermETilde t (cayleyBeta ϖ)) := by
  have h1 : 0 < 1 - ϖ := by linarith only [(abs_lt.1 hϖ).2]
  have h2 : 0 < 1 + ϖ := by linarith only [(abs_lt.1 hϖ).1]
  have h := hasSum_lagPsi_spinThermE t (ϖ := -ϖ) (by rwa [abs_neg])
  convert h using 1
  · ext m
    rw [neg_eq_neg_one_mul ϖ, mul_pow]
    ring
  · unfold spinThermETilde spinThermE cayleyBeta
    have hβ_pos : 0 < (1 + ϖ) / (1 - ϖ) := div_pos h2 h1
    have hpow : (1 - -ϖ) ^ (-(1 / 2 : ℝ)) =
        (1 - ϖ) ^ (-(1 / 2 : ℝ)) * ((1 + ϖ) / (1 - ϖ)) ^ (-(1 / 2 : ℝ)) := by
      rw [show 1 - -ϖ = 1 + ϖ by ring, ← Real.mul_rpow h1.le hβ_pos.le]
      congr 1; field_simp [h1.ne']
    have hexp : -2 * π * ((1 + -ϖ) / (1 - -ϖ)) * t = -2 * π * t / ((1 + ϖ) / (1 - ϖ)) := by
      field_simp [h1.ne', h2.ne']; ring
    rw [hpow, hexp]
    ring

/-- Forward 1D expansion of `E^{(k)}(t, 1)` in the Laguerre basis `ψ_m(t)`. -/
theorem iteratedDeriv_spinThermE_one (t : ℝ) (k : ℕ) :
    iteratedDeriv k (spinThermE t) 1 =
      ∑ m ∈ Finset.range (k + 1), cayleyToDerivCoef k m * lagPsi (1 / 2) m t :=
  iteratedDeriv_one_eq_sum_cayley one_pos le_rfl (contDiffAt_spinThermE t k)
    (fun _ hϖ => hasSum_lagPsi_spinThermE t hϖ)

/-- Forward 1D expansion of `Ẽ^{(k)}(t, 1)` in the Laguerre basis `(-1)^m ψ_m(t)`. -/
theorem iteratedDeriv_spinThermETilde_one (t : ℝ) (k : ℕ) :
    iteratedDeriv k (spinThermETilde t) 1 =
      ∑ m ∈ Finset.range (k + 1),
        cayleyToDerivCoef k m * ((-1 : ℝ) ^ m * lagPsi (1 / 2) m t) :=
  iteratedDeriv_one_eq_sum_cayley one_pos le_rfl
    (contDiffAt_spinThermETilde t one_ne_zero k)
    (fun _ hϖ => hasSum_lagPsi_spinThermETilde t hϖ)

/-- Reverse 1D expansion of `ψ_m(t)` in the derivatives `E^{(k)}(t, 1)`. -/
theorem lagPsi_eq_sum_iteratedDeriv_spinThermE (t : ℝ) (m : ℕ) :
    lagPsi (1 / 2) m t =
      ∑ k ∈ Finset.range (m + 1), derivToCayleyCoef m k * iteratedDeriv k (spinThermE t) 1 :=
  cayley_coeff_eq_sum_iteratedDeriv one_pos (contDiffAt_spinThermE t m)
    (fun _ hϖ => hasSum_lagPsi_spinThermE t hϖ)

/-- Reverse 1D expansion of `(-1)^m ψ_m(t)` in the derivatives `Ẽ^{(k)}(t, 1)`. -/
theorem neg_one_pow_mul_lagPsi_eq_sum_iteratedDeriv_spinThermETilde (t : ℝ) (m : ℕ) :
    (-1 : ℝ) ^ m * lagPsi (1 / 2) m t =
      ∑ k ∈ Finset.range (m + 1),
        derivToCayleyCoef m k * iteratedDeriv k (spinThermETilde t) 1 :=
  cayley_coeff_eq_sum_iteratedDeriv one_pos (contDiffAt_spinThermETilde t one_ne_zero m)
    (fun _ hϖ => hasSum_lagPsi_spinThermETilde t hϖ)

/-- info: 'FormalResearch.ModularBootstrap.Spin.iteratedDeriv_comp_triangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iteratedDeriv_comp_triangular

/-- info: 'FormalResearch.ModularBootstrap.Spin.iteratedDeriv_one_eq_sum_cayley' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iteratedDeriv_one_eq_sum_cayley

/-- info: 'FormalResearch.ModularBootstrap.Spin.cayley_coeff_eq_sum_iteratedDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cayley_coeff_eq_sum_iteratedDeriv

/-- info: 'FormalResearch.ModularBootstrap.Spin.iteratedDeriv_spinThermE_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iteratedDeriv_spinThermE_one

/-- info: 'FormalResearch.ModularBootstrap.Spin.lagPsi_eq_sum_iteratedDeriv_spinThermE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lagPsi_eq_sum_iteratedDeriv_spinThermE

end FormalResearch.ModularBootstrap.Spin
