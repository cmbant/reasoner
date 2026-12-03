module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.UniformConvergence
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.IsBoundedAtImInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.NumberTheory.Modular
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Primitive bottom rows and the Poincare sum over `Gamma_infty \ SL(2, Z)` (package P1a)

For a `T`-periodic seed `psi : H -> C` the value `psi (gamma • tau)` depends only on the bottom row
`(c, d)` of `gamma`, a primitive vector, i.e. an element of `EisensteinSeries.gammaSet 1 1 0`.
`poincareSum psi tau = (1/2) * sum over primitive rows` is then `SL(2, Z)`-invariant when the sum is
summable at every point, and converges absolutely and locally uniformly on `H` under the seed bound
`‖psi tau'‖ <= C * (Im tau')^(3/2)` (on `Im tau' <= R`).  Row indexing by `(c, d0 mod c, n)` is
package P1b and is not here.
-/

@[expose] public section

open UpperHalfPlane ModularGroup EisensteinSeries Filter
open scoped MatrixGroups UpperHalfPlane Matrix

namespace FormalResearch.ModularBootstrap.Poincare

/-- A primitive row `v ∈ gammaSet 1 1 0` is a coprime pair. -/
lemma isCoprime_row (v : gammaSet 1 1 0) : IsCoprime (v.1 0) (v.1 1) :=
  (mem_gammaSet_one v.1).1 v.2

/-- An explicit `SL(2, ℤ)` lift of the primitive row `v` (Bezout, `IsCoprime.exists_SL2_row`). -/
noncomputable def gammaOfRow (v : gammaSet 1 1 0) : SL(2, ℤ) :=
  ((isCoprime_row v).exists_SL2_row 1).choose

lemma gammaOfRow_bottom_zero (v : gammaSet 1 1 0) : (gammaOfRow v) 1 0 = v.1 0 :=
  ((isCoprime_row v).exists_SL2_row 1).choose_spec.1

lemma gammaOfRow_bottom_one (v : gammaSet 1 1 0) : (gammaOfRow v) 1 1 = v.1 1 :=
  ((isCoprime_row v).exists_SL2_row 1).choose_spec.2

/-- The bottom row of `gammaOfRow v` is `v`. -/
lemma gammaOfRow_bottom (v : gammaSet 1 1 0) :
    ![(gammaOfRow v : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (gammaOfRow v : Matrix (Fin 2) (Fin 2) ℤ) 1 1]
      = v.1 := by
  ext i; fin_cases i <;> simp [gammaOfRow_bottom_zero, gammaOfRow_bottom_one]

/-- The action of a primitive row on a seed, through its `SL(2, ℤ)` lift. -/
noncomputable def liftSeed (ψ : ℍ → ℂ) (v : gammaSet 1 1 0) (τ : ℍ) : ℂ :=
  ψ (gammaOfRow v • τ)

/-- `T`-periodicity of a seed gives invariance under every power of `T`. -/
lemma seed_T_zpow {ψ : ℍ → ℂ} (hT : ∀ τ : ℍ, ψ (T • τ) = ψ τ) (n : ℤ) (τ : ℍ) :
    ψ (T ^ n • τ) = ψ τ := by
  induction n using Int.induction_on generalizing τ with
  | zero => simp
  | succ n ih =>
    have : T ^ ((n : ℤ) + 1) • τ = T ^ (n : ℤ) • (T • τ) := by
      rw [← mul_smul, ← zpow_add_one]
    rw [this, ih, hT]
  | pred n ih =>
    have h : ψ (T⁻¹ • τ) = ψ τ := by
      have := hT (T⁻¹ • τ)
      rw [smul_inv_smul] at this
      exact this.symm
    have : T ^ (-(n : ℤ) - 1) • τ = T ^ (-(n : ℤ)) • (T⁻¹ • τ) := by
      rw [← mul_smul, ← zpow_sub_one]
    rw [this, ih, h]

/-- Two `SL(2, ℤ)` matrices with the same bottom row differ on the left by a power of `T`. -/
lemma exists_T_zpow_of_bottom_eq {γ γ' : SL(2, ℤ)} (h : γ 1 = γ' 1) :
    ∃ n : ℤ, ∀ τ : ℍ, γ • τ = T ^ n • γ' • τ := by
  have h0 : ((γ * γ'⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
    have h0' := congrFun h 0
    have h1' := congrFun h 1
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.adjugate_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [h0', h1']; ring
  obtain ⟨n, hn⟩ := exists_eq_T_zpow_of_c_eq_zero h0
  refine ⟨n, fun τ => ?_⟩
  have := hn (γ' • τ)
  rwa [mul_smul, inv_smul_smul] at this

/-- For a `T`-periodic seed, `ψ (γ • τ)` depends only on the bottom row of `γ ∈ SL(2, ℤ)`. -/
lemma liftSeed_eq_of_bottom {ψ : ℍ → ℂ} (hT : ∀ τ : ℍ, ψ (T • τ) = ψ τ)
    (γ : SL(2, ℤ)) (v : gammaSet 1 1 0) (hv : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 = v.1) (τ : ℍ) :
    ψ (γ • τ) = liftSeed ψ v τ := by
  have hrow : γ 1 = (gammaOfRow v) 1 := by
    rw [hv]; ext j; fin_cases j
    · exact (gammaOfRow_bottom_zero v).symm
    · exact (gammaOfRow_bottom_one v).symm
  obtain ⟨n, hn⟩ := exists_T_zpow_of_bottom_eq hrow
  rw [hn τ, seed_T_zpow hT]
  rfl

/-- The negative of a primitive row is primitive. -/
def negRow (v : gammaSet 1 1 0) : gammaSet 1 1 0 :=
  ⟨-v.1, (mem_gammaSet_one _).2 (by simpa using (isCoprime_row v).neg_neg)⟩

/-- Evenness: `liftSeed ψ (-v) τ = liftSeed ψ v τ` (`-γ` acts identically on `ℍ`). -/
lemma liftSeed_neg {ψ : ℍ → ℂ} (hT : ∀ τ : ℍ, ψ (T • τ) = ψ τ) (v : gammaSet 1 1 0) (τ : ℍ) :
    liftSeed ψ (negRow v) τ = liftSeed ψ v τ := by
  have h := liftSeed_eq_of_bottom hT (-gammaOfRow v) (negRow v) (by
    ext j; fin_cases j
    · simp [negRow, gammaOfRow_bottom_zero]
    · simp [negRow, gammaOfRow_bottom_one]) τ
  rw [← h, SL_neg_smul]; rfl

/-- The Poincare sum `P[ψ](τ) = (1/2) ∑_{v ∈ gammaSet 1 1 0} ψ(γ_v • τ)`; the `1/2` accounts for
`v ↦ -v` (both `±v` give the same Mobius map). -/
noncomputable def poincareSum (ψ : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (1 / 2 : ℂ) * ∑' v : gammaSet 1 1 0, liftSeed ψ v τ

/-- Right multiplication by `g ∈ SL(2, ℤ)` as a permutation of the primitive rows. -/
noncomputable def rowEquiv (g : SL(2, ℤ)) : gammaSet 1 1 0 ≃ gammaSet 1 1 0 :=
  (gammaSetEquiv (N := 1) (r := 1) 0 g).trans (gammaSet_one_equiv (r := 1) _ _)

lemma rowEquiv_val (g : SL(2, ℤ)) (v : gammaSet 1 1 0) :
    ((rowEquiv g v : gammaSet 1 1 0) : Fin 2 → ℤ) = (v : Fin 2 → ℤ) ᵥ* (g : Matrix (Fin 2) (Fin 2) ℤ) :=
  rfl

/-- **`SL(2, ℤ)`-invariance** of `poincareSum ψ` for a `T`-periodic seed.  No summability is needed:
`Equiv.tsum_eq` reindexes the (possibly non-summable) `tsum`, which is `0` in both cases. -/
theorem poincareSum_smul {ψ : ℍ → ℂ} (hT : ∀ τ : ℍ, ψ (T • τ) = ψ τ) (g : SL(2, ℤ)) (τ : ℍ) :
    poincareSum ψ (g • τ) = poincareSum ψ τ := by
  unfold poincareSum
  congr 1
  rw [← (rowEquiv g).tsum_eq (fun w => liftSeed ψ w τ)]
  refine tsum_congr fun v => ?_
  unfold liftSeed
  rw [← mul_smul]
  exact liftSeed_eq_of_bottom hT (gammaOfRow v * g) (rowEquiv g v) (by
    rw [rowEquiv_val, ← gammaOfRow_bottom v]
    ext j; fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]) τ

/-! ### Convergence -/

/-- `Im (γ_v • τ) = Im τ / |c τ + d|^2` for the bottom row `v = (c, d)` (determinant one, so no
`|det|`; this holds for every row, including `c = 0`). -/
lemma im_gammaOfRow_smul (v : gammaSet 1 1 0) (τ : ℍ) :
    (gammaOfRow v • τ).im = τ.im / ‖(v.1 0 : ℂ) * τ + v.1 1‖ ^ 2 := by
  rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq, denom_apply, gammaOfRow_bottom_zero,
    gammaOfRow_bottom_one]

/-- Splitting off the identity rows `(0, ±1)`: `Im (γ_v • τ) <= max (Im τ) (Im τ)⁻¹`.  For `c ≠ 0`
one has `Im (γ_v • τ) ≤ (Im τ)⁻¹`; for `c = 0` the row is `(0, ±1)` and `Im = Im τ`. -/
lemma im_gammaOfRow_smul_le (v : gammaSet 1 1 0) (τ : ℍ) :
    (gammaOfRow v • τ).im ≤ max τ.im τ.im⁻¹ := by
  have hy := τ.im_pos
  rw [im_gammaOfRow_smul, ← Complex.normSq_eq_norm_sq]
  by_cases hc : v.1 0 = 0
  · have h1 : IsUnit (v.1 1) := by
      have := isCoprime_row v
      rwa [hc, isCoprime_zero_left] at this
    have h2 : (v.1 1) ^ 2 = 1 := by
      rcases Int.isUnit_iff.mp h1 with h | h <;> simp [h]
    have : Complex.normSq ((v.1 0 : ℂ) * τ + v.1 1) = 1 := by
      rw [hc]; simp only [Int.cast_zero, zero_mul, zero_add]
      rw [Complex.normSq_intCast]
      have h2' : ((v.1 1 : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast h2
      nlinarith [h2']
    rw [this, div_one]; exact le_max_left _ _
  · have hc1 : (1 : ℝ) ≤ (v.1 0 : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ (v.1 0) ^ 2 := by
        have := Int.one_le_abs hc
        nlinarith [sq_abs (v.1 0)]
      exact_mod_cast this
    have hN : τ.im ^ 2 ≤ Complex.normSq ((v.1 0 : ℂ) * τ + v.1 1) := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      nlinarith [sq_nonneg ((v.1 0 : ℝ) * τ.re + v.1 1), sq_nonneg τ.im, mul_le_mul_of_nonneg_right hc1 (sq_nonneg τ.im)]
    calc τ.im / Complex.normSq ((v.1 0 : ℂ) * τ + v.1 1) ≤ τ.im / τ.im ^ 2 :=
          div_le_div_of_nonneg_left hy.le (by positivity) hN
      _ = τ.im⁻¹ := by field_simp
      _ ≤ _ := le_max_right _ _

lemma row_ne_zero (v : gammaSet 1 1 0) : (v.1 : Fin 2 → ℤ) ≠ 0 := by
  intro h
  have := isCoprime_row v
  rw [h] at this
  exact not_isUnit_zero (isCoprime_zero_left.mp (by simpa using this))

/-- Seed comparison with an Eisenstein summand: if `‖ψ τ'‖ ≤ C * (Im τ')^(3/2)` on `Im τ' ≤ R`
with `max (Im τ) (Im τ)⁻¹ ≤ R`, then `‖ψ (γ_v • τ)‖ ≤ C * (Im τ)^(3/2) * |c τ + d|^(-3)`. -/
lemma norm_liftSeed_le {ψ : ℍ → ℂ} {C R : ℝ} (hC : ∀ τ' : ℍ, τ'.im ≤ R → ‖ψ τ'‖ ≤ C * τ'.im ^ (3 / 2 : ℝ))
    {τ : ℍ} (hR : max τ.im τ.im⁻¹ ≤ R) (v : gammaSet 1 1 0) :
    ‖liftSeed ψ v τ‖ ≤ C * τ.im ^ (3 / 2 : ℝ) * ‖(v.1 0 : ℂ) * τ + v.1 1‖ ^ (-3 : ℝ) := by
  have h1 := hC _ ((im_gammaOfRow_smul_le v τ).trans hR)
  have hw : 0 < ‖(v.1 0 : ℂ) * τ + v.1 1‖ := by
    exact lt_of_lt_of_le (mul_pos (r_pos τ) (norm_pos_iff.mpr (row_ne_zero v))) (r_mul_max_le τ (row_ne_zero v))
  unfold liftSeed
  refine h1.trans (le_of_eq ?_)
  rw [im_gammaOfRow_smul, Real.div_rpow τ.im_pos.le (by positivity), Real.rpow_neg hw.le]
  have : (‖(v.1 0 : ℂ) * τ + v.1 1‖ ^ 2) ^ (3 / 2 : ℝ) = ‖(v.1 0 : ℂ) * τ + v.1 1‖ ^ (3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le]; norm_num
  rw [this]; ring

/-- The primitive rows are summable against `‖v‖^(-3)`. -/
lemma summable_norm_row_rpow :
    Summable fun v : gammaSet 1 1 0 => ‖v.1‖ ^ (-3 : ℝ) := by
  have h := (summable_one_div_norm_rpow (by norm_num : (2 : ℝ) < 3)).subtype
    (fun v : Fin 2 → ℤ => v ∈ gammaSet 1 1 0)
  refine h.congr fun v => ?_
  simp [Real.rpow_neg (norm_nonneg _)]

/-- Majorant on a vertical strip: for `τ ∈ verticalStrip A B`, `Im τ ≤ Y` and the seed bound on
`Im ≤ max Y B⁻¹` (with `C ≥ 0`), `‖ψ (γ_v • τ)‖ ≤ C Y^(3/2) r^(-3) ‖v‖^(-3)`. -/
lemma norm_liftSeed_le_strip {ψ : ℍ → ℂ} {C Y A B : ℝ} (hB : 0 < B) (hC0 : 0 ≤ C)
    (hC : ∀ τ' : ℍ, τ'.im ≤ max Y B⁻¹ → ‖ψ τ'‖ ≤ C * τ'.im ^ (3 / 2 : ℝ))
    {τ : ℍ} (hτ : τ ∈ verticalStrip A B) (hY : τ.im ≤ Y) (v : gammaSet 1 1 0) :
    ‖liftSeed ψ v τ‖ ≤ C * Y ^ (3 / 2 : ℝ) * (r ⟨⟨A, B⟩, hB⟩ ^ (-3 : ℝ) * ‖v.1‖ ^ (-3 : ℝ)) := by
  have hR : max τ.im τ.im⁻¹ ≤ max Y B⁻¹ := max_le_max hY
    (inv_anti₀ hB hτ.2)
  refine (norm_liftSeed_le hC hR v).trans ?_
  have h2 := summand_bound_of_mem_verticalStrip (k := 3) (by norm_num) v.1 hB hτ
  calc _ ≤ C * Y ^ (3 / 2 : ℝ) * ‖(v.1 0 : ℂ) * τ + v.1 1‖ ^ (-3 : ℝ) := by
        gcongr
    _ ≤ _ := by
        have hY0 : 0 ≤ Y := τ.im_pos.le.trans hY
        gcongr

lemma nonneg_const_bound {ψ : ℍ → ℂ} {C R : ℝ}
    (hC : ∀ τ' : ℍ, τ'.im ≤ R → ‖ψ τ'‖ ≤ C * τ'.im ^ (3 / 2 : ℝ)) :
    ∀ τ' : ℍ, τ'.im ≤ R → ‖ψ τ'‖ ≤ max C 0 * τ'.im ^ (3 / 2 : ℝ) := fun τ' h =>
  (hC τ' h).trans (by gcongr; exact le_max_left _ _)

/-- **Absolute convergence** under the seed bound `‖ψ τ'‖ ≤ C (Im τ')^(3/2)` on the region
`Im τ' ≤ max (Im τ) (Im τ)⁻¹` (which contains `Im (γ • τ)` for every `γ`).  No `T`-periodicity needed. -/
theorem summable_norm_liftSeed {ψ : ℍ → ℂ} {τ : ℍ} {C : ℝ}
    (hC : ∀ τ' : ℍ, τ'.im ≤ max τ.im τ.im⁻¹ → ‖ψ τ'‖ ≤ C * τ'.im ^ (3 / 2 : ℝ)) :
    Summable fun v : gammaSet 1 1 0 => ‖liftSeed ψ v τ‖ := by
  have hB : 0 < τ.im := τ.im_pos
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_)
    ((summable_norm_row_rpow.mul_left (r ⟨⟨|τ.re|, τ.im⟩, hB⟩ ^ (-3 : ℝ))).mul_left
      (max C 0 * τ.im ^ (3 / 2 : ℝ)))
  exact norm_liftSeed_le_strip hB (le_max_right _ _) (nonneg_const_bound hC)
    (by simp [mem_verticalStrip_iff]) le_rfl v

/-- Summability of the Poincare sum summands, from the absolute convergence. -/
theorem summable_liftSeed {ψ : ℍ → ℂ} {τ : ℍ} {C : ℝ}
    (hC : ∀ τ' : ℍ, τ'.im ≤ max τ.im τ.im⁻¹ → ‖ψ τ'‖ ≤ C * τ'.im ^ (3 / 2 : ℝ)) :
    Summable fun v : gammaSet 1 1 0 => liftSeed ψ v τ :=
  (summable_norm_liftSeed hC).of_norm

/-- **Local uniform convergence** of the partial sums over finite sets of primitive rows, under
the seed bound `‖ψ τ'‖ ≤ C_R (Im τ')^(3/2)` on `Im τ' ≤ R` for every `R` (e.g. a global bound).
Weierstrass `M`-test on each compact `K ⊆ ℍ` with the Eisenstein majorant. -/
theorem tendstoLocallyUniformly_liftSeed {ψ : ℍ → ℂ}
    (hC : ∀ R : ℝ, ∃ C : ℝ, ∀ τ' : ℍ, τ'.im ≤ R → ‖ψ τ'‖ ≤ C * τ'.im ^ (3 / 2 : ℝ)) :
    TendstoLocallyUniformly
      (fun (s : Finset (gammaSet 1 1 0)) (τ : ℍ) => ∑ v ∈ s, liftSeed ψ v τ)
      (fun τ : ℍ => ∑' v : gammaSet 1 1 0, liftSeed ψ v τ) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, HABK⟩ := subset_verticalStrip_of_isCompact hK
  obtain ⟨Y, hY⟩ := (hK.image UpperHalfPlane.continuous_im).bddAbove
  obtain ⟨C, hC'⟩ := hC (max Y B⁻¹)
  exact (tendstoUniformlyOn_tsum
    ((summable_norm_row_rpow.mul_left (r ⟨⟨A, B⟩, hB⟩ ^ (-3 : ℝ))).mul_left
      (max C 0 * Y ^ (3 / 2 : ℝ)))
    (fun v τ hτ => norm_liftSeed_le_strip hB (le_max_right _ _) (nonneg_const_bound hC')
      (HABK hτ) (hY ⟨τ, hτ, rfl⟩) v))

/-- The same for `poincareSum` itself: its half-weighted partial sums converge locally uniformly. -/
theorem tendstoLocallyUniformly_poincareSum {ψ : ℍ → ℂ}
    (hC : ∀ R : ℝ, ∃ C : ℝ, ∀ τ' : ℍ, τ'.im ≤ R → ‖ψ τ'‖ ≤ C * τ'.im ^ (3 / 2 : ℝ)) :
    TendstoLocallyUniformly
      (fun (s : Finset (gammaSet 1 1 0)) (τ : ℍ) => (1 / 2 : ℂ) * ∑ v ∈ s, liftSeed ψ v τ)
      (poincareSum ψ) atTop := by
  have h := tendstoLocallyUniformly_liftSeed hC
  rw [Metric.tendstoLocallyUniformly_iff] at h ⊢
  intro ε hε K
  obtain ⟨t, ht, hev⟩ := h (2 * ε) (by positivity) K
  refine ⟨t, ht, hev.mono fun n hn y hy => ?_⟩
  have := hn y hy
  unfold poincareSum
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [dist_eq_norm, ← mul_sub, norm_mul, h2]
  rw [dist_eq_norm] at this
  linarith


/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Poincare.poincareSum_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms poincareSum_smul

/-- info: 'FormalResearch.ModularBootstrap.Poincare.liftSeed_eq_of_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms liftSeed_eq_of_bottom

/-- info: 'FormalResearch.ModularBootstrap.Poincare.liftSeed_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms liftSeed_neg

/-- info: 'FormalResearch.ModularBootstrap.Poincare.summable_norm_liftSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms summable_norm_liftSeed

/-- info: 'FormalResearch.ModularBootstrap.Poincare.tendstoLocallyUniformly_liftSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendstoLocallyUniformly_liftSeed

/-- info: 'FormalResearch.ModularBootstrap.Poincare.tendstoLocallyUniformly_poincareSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendstoLocallyUniformly_poincareSum

end FormalResearch.ModularBootstrap.Poincare
