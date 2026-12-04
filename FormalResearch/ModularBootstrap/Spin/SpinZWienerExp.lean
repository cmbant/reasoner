module

public import FormalResearch.ModularBootstrap.Spin.SpinZMultiplierLocal

/-!
# SPIN-Z: Wiener-algebra `ℓ¹` bound for exponential multipliers (`spinnotes:K1`(2), `eq:K13`)

Paper II, `spinning_integer_exact_slope.tex`, Lemma K.1(2) (`spinnotes:K1`, `eq:K13`) and
`SPINZ_PARTL_PLAN.md` §5 (Simplification 5) / §6 ("H13 / K13 finite-polynomial pass").

If `P` is holomorphic on a disc `Metric.ball 0 ρ` (`0 < ρ`, in particular any `ρ > 1`), vanishes
at `0`, and its Taylor coefficients `p_r = P^{(r)}(0) / r!` satisfy `∑' r, ‖p_r‖ ≤ W`, then for
every real `a`, the multiplier `M(q) = exp(a P(q)) = ∑_n m_n q^n` (`m_n = multCoeff a P n`) has
absolutely summable coefficients with

`∑' n, ‖multCoeff a P n‖ ≤ Real.exp (|a| * W)`.

Proof route (shorter than Cauchy-estimate passage from truncations and valid for every `ρ > 0`):
1. For a single monomial `c q^r` (`1 ≤ r`), `exp(a c q^r) = ∑_k ((a c)^k / k!) q^{k r}` gives
   `∑' n, ‖multCoeff a (c ·^r) n‖ = exp(|a| ‖c‖)` (`hasSum_norm_multCoeff_monomial`).
2. Iterating the Cauchy-product `ℓ¹` inequality (`tsum_norm_cauchyProduct_le`) via the local
   Leibniz rule (`taylorCoeff0_mul`) gives the bound for every finite polynomial `symbolP K g`
   (`tsum_norm_multCoeff_symbolP_le`).
3. For any `P` analytic at `0` with `P 0 = 0`, `exp(a P) = exp(a P_N) * exp(a (P - P_N))` where
   `P_N = symbolP N p` matches `P` to order `N` at `0`, so `multCoeff a P n = multCoeff a P_N n`
   **identically** for every `n ≤ N` (`multCoeff_eq_symbolP_of_le`).
4. Every finite partial sum `∑_{n < N} ‖multCoeff a P n‖` is therefore bounded by
   `exp(|a| * ∑_{1 ≤ r ≤ N} ‖p_r‖) ≤ exp(|a| * W)`, yielding summability and the `tsum` bound
   directly (`summable_norm_multCoeff_wiener`, `tsum_norm_multCoeff_wiener_le`).
-/

@[expose] public section

open Complex Finset Metric Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ### Step 1: Single monomial `exp(a c q^r)` -/

/-- The `n`-th Taylor coefficient of `q ↦ exp(a c q^r)` (`1 ≤ r`) is `(a c)^(n/r) / (n/r)!`
when `r ∣ n` and `0` otherwise. -/
lemma multCoeff_monomial (a : ℝ) (c : ℂ) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    multCoeff a (fun q => c * q ^ r) n =
      if r ∣ n then ((a : ℂ) * c) ^ (n / r) / (n / r).factorial else 0 := by
  have hr0 : r ≠ 0 := by omega
  let b : ℕ → ℂ := fun m => if r ∣ m then ((a : ℂ) * c) ^ (m / r) / (m / r).factorial else 0
  change iteratedDeriv n (fun q => Complex.exp ((a : ℂ) * (c * q ^ r))) 0 / n.factorial = b n
  refine taylorCoeff0_eq_of_hasSum (ρ := 1) one_pos (fun q _ => ?_) n
  have hexp : HasSum (fun k : ℕ => ((a : ℂ) * (c * q ^ r)) ^ k / k.factorial)
      (Complex.exp ((a : ℂ) * (c * q ^ r))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ((a : ℂ) * (c * q ^ r))
  have hinj : Function.Injective (fun k : ℕ => k * r) := mul_left_injective₀ hr0
  have hsupp : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ => k * r) → b m * q ^ m = 0 := by
    intro m hm
    have hndiv : ¬ r ∣ m := by
      rintro ⟨k, rfl⟩
      exact hm ⟨k, mul_comm k r⟩
    simp [b, hndiv]
  refine (hinj.hasSum_iff hsupp).mp ?_
  convert hexp using 1
  ext k
  have hdiv : r ∣ k * r := dvd_mul_left r k
  have hq : k * r / r = k := Nat.mul_div_cancel k (Nat.pos_of_ne_zero hr0)
  simp only [Function.comp_apply, b, hdiv, ↓reduceIte, hq]
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm r k]
  ring

/-- Exact `ℓ¹` sum for a single monomial `exp(a c q^r)` (`1 ≤ r`):
`HasSum (fun n => ‖multCoeff a (fun q => c * q ^ r) n‖) (Real.exp (|a| * ‖c‖))`. -/
lemma hasSum_norm_multCoeff_monomial (a : ℝ) (c : ℂ) {r : ℕ} (hr : 1 ≤ r) :
    HasSum (fun n : ℕ => ‖multCoeff a (fun q => c * q ^ r) n‖) (Real.exp (|a| * ‖c‖)) := by
  have hr0 : r ≠ 0 := by omega
  have hexp : HasSum (fun k : ℕ => (|a| * ‖c‖) ^ k / k.factorial) (Real.exp (|a| * ‖c‖)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (|a| * ‖c‖)
  have hinj : Function.Injective (fun k : ℕ => k * r) := mul_left_injective₀ hr0
  have hsupp : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ => k * r) →
      ‖multCoeff a (fun q => c * q ^ r) m‖ = 0 := by
    intro m hm
    have hndiv : ¬ r ∣ m := by
      rintro ⟨k, rfl⟩
      exact hm ⟨k, mul_comm k r⟩
    rw [multCoeff_monomial a c hr m]
    simp [hndiv]
  refine (hinj.hasSum_iff hsupp).mp ?_
  convert hexp using 1
  ext k
  have hdiv : r ∣ k * r := dvd_mul_left r k
  have hq : k * r / r = k := Nat.mul_div_cancel k (Nat.pos_of_ne_zero hr0)
  simp only [Function.comp_apply, multCoeff_monomial a c hr (k * r), hdiv, ↓reduceIte, hq,
    norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]

/-! ### Step 2: `ℓ¹` Cauchy-product inequality and finite polynomials -/

/-- `ℓ¹` Cauchy-product inequality: if `u, v : ℕ → ℂ` are absolutely summable, then their Cauchy
product is absolutely summable with `ℓ¹` norm at most `(∑' i, ‖u i‖) * (∑' j, ‖v j‖)`. -/
lemma tsum_norm_cauchyProduct_le {u v : ℕ → ℂ}
    (hu : Summable fun i => ‖u i‖) (hv : Summable fun j => ‖v j‖) :
    Summable (fun m => ‖∑ kl ∈ antidiagonal m, u kl.1 * v kl.2‖) ∧
      ∑' m, ‖∑ kl ∈ antidiagonal m, u kl.1 * v kl.2‖ ≤ (∑' i, ‖u i‖) * ∑' j, ‖v j‖ := by
  have hrange : ∀ N : ℕ, ∑ m ∈ range N, ‖∑ kl ∈ antidiagonal m, u kl.1 * v kl.2‖ ≤
      (∑' i, ‖u i‖) * ∑' j, ‖v j‖ := by
    intro N
    have hdisj : Set.PairwiseDisjoint (↑(range N) : Set ℕ) (antidiagonal : ℕ → Finset (ℕ × ℕ)) := by
      intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun kl h1 h2 => hne ?_
      rw [← mem_antidiagonal.mp h1, ← mem_antidiagonal.mp h2]
    have hsub : (range N).biUnion antidiagonal ⊆ range N ×ˢ range N := by
      intro kl hkl
      rcases mem_biUnion.mp hkl with ⟨m, hm, hklm⟩
      have hmN : m < N := mem_range.mp hm
      have hsum : kl.1 + kl.2 = m := mem_antidiagonal.mp hklm
      exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
    have h1 : ∑ m ∈ range N, ‖∑ kl ∈ antidiagonal m, u kl.1 * v kl.2‖ ≤
        ∑ m ∈ range N, ∑ kl ∈ antidiagonal m, ‖u kl.1‖ * ‖v kl.2‖ :=
      Finset.sum_le_sum fun m _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun kl _ => (norm_mul _ _).le)
    have h2 : ∑ m ∈ range N, ∑ kl ∈ antidiagonal m, ‖u kl.1‖ * ‖v kl.2‖ =
        ∑ kl ∈ (range N).biUnion antidiagonal, ‖u kl.1‖ * ‖v kl.2‖ :=
      (Finset.sum_biUnion hdisj).symm
    have h3 : ∑ kl ∈ (range N).biUnion antidiagonal, ‖u kl.1‖ * ‖v kl.2‖ ≤
        ∑ kl ∈ range N ×ˢ range N, ‖u kl.1‖ * ‖v kl.2‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have h4 : ∑ kl ∈ range N ×ˢ range N, ‖u kl.1‖ * ‖v kl.2‖ =
        (∑ i ∈ range N, ‖u i‖) * ∑ j ∈ range N, ‖v j‖ := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    have h5 : (∑ i ∈ range N, ‖u i‖) * ∑ j ∈ range N, ‖v j‖ ≤ (∑' i, ‖u i‖) * ∑' j, ‖v j‖ :=
      mul_le_mul (hu.sum_le_tsum (range N) (fun _ _ => norm_nonneg _))
        (hv.sum_le_tsum (range N) (fun _ _ => norm_nonneg _))
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (tsum_nonneg fun _ => norm_nonneg _)
    linarith
  exact ⟨summable_of_sum_range_le (fun _ => norm_nonneg _) hrange,
    Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hrange⟩

/-- Wiener-algebra `ℓ¹` bound for any finite polynomial symbol `symbolP K g` and any real `a`:
`∑' n, ‖multCoeff a (symbolP K g) n‖ ≤ Real.exp (|a| * ∑ r ∈ Icc 1 K, ‖g r‖)`. -/
theorem summable_and_tsum_norm_multCoeff_symbolP_le (a : ℝ) (K : ℕ) (g : ℕ → ℂ) :
    Summable (fun n => ‖multCoeff a (symbolP K g) n‖) ∧
      ∑' n, ‖multCoeff a (symbolP K g) n‖ ≤ Real.exp (|a| * ∑ r ∈ Icc 1 K, ‖g r‖) := by
  induction K with
  | zero =>
    have h0 : ∀ n, ‖multCoeff a (symbolP 0 g) n‖ = if n = 0 then (1 : ℝ) else 0 := by
      intro n
      have hsym : (fun q => Complex.exp ((a : ℂ) * symbolP 0 g q)) = fun _ => (1 : ℂ) := by
        ext q; simp [symbolP]
      unfold multCoeff
      rw [hsym, iteratedDeriv_const]
      split_ifs with hn
      · subst hn; simp
      · simp
    simp_rw [h0]
    have hs : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
    refine ⟨hs.summable, ?_⟩
    rw [hs.tsum_eq]
    simp
  | succ K ih =>
    have hsplit : ∀ q : ℂ, symbolP (K + 1) g q = symbolP K g q + g (K + 1) * q ^ (K + 1) := by
      intro q
      unfold symbolP
      exact Finset.sum_Icc_succ_top (Nat.succ_pos K) (fun r => g r * q ^ r)
    have hmul : (fun q => Complex.exp ((a : ℂ) * symbolP (K + 1) g q)) =
        (fun q => Complex.exp ((a : ℂ) * symbolP K g q)) *
          (fun q => Complex.exp ((a : ℂ) * (g (K + 1) * q ^ (K + 1)))) := by
      funext q
      simp only [Pi.mul_apply, ← Complex.exp_add, hsplit, mul_add]
    have hcoeff : ∀ m, multCoeff a (symbolP (K + 1) g) m =
        ∑ kl ∈ antidiagonal m,
          multCoeff a (symbolP K g) kl.1 *
            multCoeff a (fun q => g (K + 1) * q ^ (K + 1)) kl.2 := by
      intro m
      have h1 : ContDiffAt ℂ m (fun q => Complex.exp ((a : ℂ) * symbolP K g q)) 0 := by
        have hd : Differentiable ℂ (fun q => Complex.exp ((a : ℂ) * symbolP K g q)) :=
          ((differentiable_const _).mul (differentiable_symbolP K g)).cexp
        exact hd.contDiff.contDiffAt
      have h2 : ContDiffAt ℂ m (fun q => Complex.exp ((a : ℂ) * (g (K + 1) * q ^ (K + 1)))) 0 := by
        have hd : Differentiable ℂ (fun q => Complex.exp ((a : ℂ) * (g (K + 1) * q ^ (K + 1)))) := by
          fun_prop
        exact hd.contDiff.contDiffAt
      unfold multCoeff
      rw [hmul]
      exact taylorCoeff0_mul h1 h2
    have hmono := hasSum_norm_multCoeff_monomial a (g (K + 1)) (Nat.succ_pos K)
    obtain ⟨hsum_cp, hle_cp⟩ := tsum_norm_cauchyProduct_le ih.1 hmono.summable
    simp_rw [hcoeff]
    refine ⟨hsum_cp, ?_⟩
    calc ∑' m, ‖∑ kl ∈ antidiagonal m, multCoeff a (symbolP K g) kl.1 *
            multCoeff a (fun q => g (K + 1) * q ^ (K + 1)) kl.2‖
        ≤ (∑' i, ‖multCoeff a (symbolP K g) i‖) *
            ∑' j, ‖multCoeff a (fun q => g (K + 1) * q ^ (K + 1)) j‖ := hle_cp
      _ ≤ Real.exp (|a| * ∑ r ∈ Icc 1 K, ‖g r‖) * Real.exp (|a| * ‖g (K + 1)‖) := by
          rw [hmono.tsum_eq]
          exact mul_le_mul_of_nonneg_right ih.2 (Real.exp_nonneg _)
      _ = Real.exp (|a| * ∑ r ∈ Icc 1 (K + 1), ‖g r‖) := by
          rw [← Real.exp_add, Finset.sum_Icc_succ_top (Nat.succ_pos K), mul_add]

/-! ### Step 3: Exact jet truncation at `0` -/

/-- If `g` is analytic at `0` and its derivatives up to order `N` vanish at `0`, then
`exp ∘ g` has the same derivatives up to order `N` at `0` as the constant `1`. -/
lemma iteratedDeriv_exp_of_vanish {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {N : ℕ}
    (hvan : ∀ k ≤ N, iteratedDeriv k g 0 = 0) :
    ∀ k ≤ N, iteratedDeriv k (fun q => Complex.exp (g q)) 0 = if k = 0 then 1 else 0 := by
  intro k hk
  cases k with
  | zero =>
    simp only [iteratedDeriv_zero, ↓reduceIte]
    have h0 : g 0 = 0 := by simpa using hvan 0 (Nat.zero_le N)
    rw [h0, Complex.exp_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hderiv_eq : deriv (fun q => Complex.exp (g q)) =ᶠ[𝓝 (0 : ℂ)]
        (fun q => Complex.exp (g q) * deriv g q) := by
      filter_upwards [hg.eventually_analyticAt] with q hq
      exact ((Complex.hasDerivAt_exp (g q)).comp q hq.differentiableAt.hasDerivAt).deriv
    rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq k]
    have hf1 : ContDiffAt ℂ k (fun q => Complex.exp (g q)) 0 :=
      ((Complex.differentiable_exp.analyticAt _).comp hg).contDiffAt.of_le le_top
    have hf2 : ContDiffAt ℂ k (deriv g) 0 := hg.deriv.contDiffAt.of_le le_top
    change iteratedDeriv k ((fun q => Complex.exp (g q)) * deriv g) 0 = 0
    rw [iteratedDeriv_mul hf1 hf2]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hki : k - i + 1 ≤ N := by omega
    have hdg : iteratedDeriv (k - i) (deriv g) 0 = 0 := by
      rw [← iteratedDeriv_succ']
      exact hvan (k - i + 1) hki
    rw [hdg, mul_zero]

/-- Iterated derivatives of `symbolP N p` at `0` up to order `N`. -/
lemma iteratedDeriv_symbolP_zero (N : ℕ) (p : ℕ → ℂ) {k : ℕ} (hk : k ≤ N) :
    iteratedDeriv k (symbolP N p) 0 = if k = 0 then 0 else p k * k.factorial := by
  unfold symbolP
  rw [iteratedDeriv_fun_sum (fun r _ => by fun_prop)]
  have hterm : ∀ r ∈ Finset.Icc 1 N,
      iteratedDeriv k (fun q : ℂ => p r * q ^ r) 0 = if k = r then p r * r.factorial else 0 := by
    intro r _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hk0
  · subst hk0
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    simp [show (0 : ℕ) ≠ r by omega]
  · have hk_mem : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hk⟩
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hrk
      simp [Ne.symm hrk]
    · intro hk_not; exact absurd hk_mem hk_not

/-- Exact jet truncation: for any `P` analytic at `0` with `P 0 = 0` and Taylor coefficients
`p r = iteratedDeriv r P 0 / r!`, the `n`-th multiplier coefficient of `exp(a P)` agrees
identically with that of the `N`-th polynomial truncation `symbolP N p` whenever `n ≤ N`. -/
theorem multCoeff_eq_symbolP_of_le (a : ℝ) {P : ℂ → ℂ} (hP : AnalyticAt ℂ P 0) (hP0 : P 0 = 0)
    {N n : ℕ} (hn : n ≤ N) :
    multCoeff a P n = multCoeff a (symbolP N (fun r => iteratedDeriv r P 0 / r.factorial)) n := by
  let p : ℕ → ℂ := fun r => iteratedDeriv r P 0 / r.factorial
  let g : ℂ → ℂ := fun q => (a : ℂ) * (P q - symbolP N p q)
  have hPN : AnalyticAt ℂ (symbolP N p) 0 := (differentiable_symbolP N p).analyticAt 0
  have hg : AnalyticAt ℂ g 0 := analyticAt_const.mul (hP.sub hPN)
  have hvan : ∀ k ≤ N, iteratedDeriv k g 0 = 0 := by
    intro k hk
    have h1 : ContDiffAt ℂ k P 0 := hP.contDiffAt.of_le le_top
    have h2 : ContDiffAt ℂ k (symbolP N p) 0 := hPN.contDiffAt.of_le le_top
    change iteratedDeriv k (fun q => (a : ℂ) * (P q - symbolP N p q)) 0 = 0
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub h1 h2,
      iteratedDeriv_symbolP_zero N p hk]
    split_ifs with hk0
    · subst hk0; simp [hP0]
    · have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      simp [p, div_mul_cancel₀ _ hfac]
  have hprod : (fun q => Complex.exp ((a : ℂ) * P q)) =
      (fun q => Complex.exp ((a : ℂ) * symbolP N p q)) * (fun q => Complex.exp (g q)) := by
    funext q
    simp only [Pi.mul_apply, ← Complex.exp_add, g]
    congr 1
    ring
  have hf1 : ContDiffAt ℂ n (fun q => Complex.exp ((a : ℂ) * symbolP N p q)) 0 :=
    ((Complex.differentiable_exp.analyticAt _).comp (analyticAt_const.mul hPN)).contDiffAt.of_le le_top
  have hf2 : ContDiffAt ℂ n (fun q => Complex.exp (g q)) 0 :=
    ((Complex.differentiable_exp.analyticAt _).comp hg).contDiffAt.of_le le_top
  change iteratedDeriv n (fun q => Complex.exp ((a : ℂ) * P q)) 0 / n.factorial = _
  rw [hprod, taylorCoeff0_mul hf1 hf2]
  have hterm : ∀ kl ∈ antidiagonal n,
      (iteratedDeriv kl.1 (fun q => Complex.exp ((a : ℂ) * symbolP N p q)) 0 / kl.1.factorial) *
          (iteratedDeriv kl.2 (fun q => Complex.exp (g q)) 0 / kl.2.factorial) =
        if kl = (n, 0) then multCoeff a (symbolP N p) n else 0 := by
    rintro ⟨k, l⟩ hkl
    have hkl_sum : k + l = n := mem_antidiagonal.mp hkl
    have hl_le : l ≤ N := by omega
    dsimp only
    rw [iteratedDeriv_exp_of_vanish hg hvan l hl_le]
    by_cases hl : l = 0
    · subst hl
      have hk : k = n := by omega
      subst hk
      simp [multCoeff]
    · have hne : (k, l) ≠ (n, 0) := fun h => hl (congrArg Prod.snd h)
      simp [hl, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hmem : (n, 0) ∈ antidiagonal n := mem_antidiagonal.mpr (add_zero n)
  simp [hmem, p]

/-! ### Step 4: General Wiener-algebra exponential bound -/

/-- General Wiener-algebra bound (analytic-at-`0` core): if `P` is analytic at `0` with `P 0 = 0`,
and its Taylor coefficients `p_r = P^{(r)}(0) / r!` satisfy `Summable (‖p_r‖)` and
`∑' r, ‖p_r‖ ≤ W`, then for every `a : ℝ`, `Summable (fun n => ‖multCoeff a P n‖)` and
`∑' n, ‖multCoeff a P n‖ ≤ Real.exp (|a| * W)`. -/
theorem summable_and_tsum_norm_multCoeff_wiener_of_analyticAt (a : ℝ) {P : ℂ → ℂ}
    (hP : AnalyticAt ℂ P 0) (hP0 : P 0 = 0) {W : ℝ}
    (hp : Summable fun r => ‖iteratedDeriv r P 0 / r.factorial‖)
    (hW : ∑' r, ‖iteratedDeriv r P 0 / r.factorial‖ ≤ W) :
    Summable (fun n => ‖multCoeff a P n‖) ∧
      ∑' n, ‖multCoeff a P n‖ ≤ Real.exp (|a| * W) := by
  let p : ℕ → ℂ := fun r => iteratedDeriv r P 0 / r.factorial
  have hrange : ∀ N : ℕ, ∑ n ∈ range N, ‖multCoeff a P n‖ ≤ Real.exp (|a| * W) := by
    intro N
    obtain ⟨hsumN, hleN⟩ := summable_and_tsum_norm_multCoeff_symbolP_le a N p
    have hcongr : ∑ n ∈ range N, ‖multCoeff a P n‖ =
        ∑ n ∈ range N, ‖multCoeff a (symbolP N p) n‖ := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [multCoeff_eq_symbolP_of_le a hP hP0 (le_of_lt (mem_range.mp hn))]
    have hpart : ∑ n ∈ range N, ‖multCoeff a (symbolP N p) n‖ ≤
        ∑' n, ‖multCoeff a (symbolP N p) n‖ :=
      hsumN.sum_le_tsum (range N) (fun _ _ => norm_nonneg _)
    have hp_part : ∑ r ∈ Icc 1 N, ‖p r‖ ≤ W :=
      (hp.sum_le_tsum (Icc 1 N) (fun _ _ => norm_nonneg _)).trans hW
    calc ∑ n ∈ range N, ‖multCoeff a P n‖
        = ∑ n ∈ range N, ‖multCoeff a (symbolP N p) n‖ := hcongr
      _ ≤ ∑' n, ‖multCoeff a (symbolP N p) n‖ := hpart
      _ ≤ Real.exp (|a| * ∑ r ∈ Icc 1 N, ‖p r‖) := hleN
      _ ≤ Real.exp (|a| * W) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp_part (abs_nonneg a))
  exact ⟨summable_of_sum_range_le (fun _ => norm_nonneg _) hrange,
    Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hrange⟩

/-- **General Wiener-algebra bound on a disc** (`spinnotes:K1`(2), `eq:K13`): if `P` is holomorphic
on `Metric.ball 0 ρ` (`0 < ρ`, in particular any `ρ > 1`) with `P 0 = 0` and Taylor coefficients
`p_r = P^{(r)}(0) / r!` satisfying `Summable (‖p_r‖)` and `∑' r, ‖p_r‖ ≤ W`, then for every
real `a`, `Summable (fun n => ‖multCoeff a P n‖)`. -/
theorem summable_norm_multCoeff_wiener (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 ρ)) (hP0 : P 0 = 0)
    (hp : Summable fun r => ‖iteratedDeriv r P 0 / r.factorial‖) :
    Summable fun n => ‖multCoeff a P n‖ :=
  (summable_and_tsum_norm_multCoeff_wiener_of_analyticAt a
    (hP.analyticAt (ball_mem_nhds 0 hρ)) hP0 hp le_rfl).1

/-- **General Wiener-algebra `ℓ¹` bound on a disc** (`spinnotes:K1`(2), `eq:K13`): if `P` is
holomorphic on `Metric.ball 0 ρ` (`0 < ρ`, in particular any `ρ > 1`) with `P 0 = 0` and Taylor
coefficients `p_r = P^{(r)}(0) / r!` satisfying `Summable (‖p_r‖)` and `∑' r, ‖p_r‖ ≤ W`, then
for every real `a`, `∑' n, ‖multCoeff a P n‖ ≤ Real.exp (|a| * W)`. -/
theorem tsum_norm_multCoeff_wiener_le (a : ℝ) {ρ W : ℝ} (hρ : 0 < ρ) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 ρ)) (hP0 : P 0 = 0)
    (hp : Summable fun r => ‖iteratedDeriv r P 0 / r.factorial‖)
    (hW : ∑' r, ‖iteratedDeriv r P 0 / r.factorial‖ ≤ W) :
    ∑' n, ‖multCoeff a P n‖ ≤ Real.exp (|a| * W) :=
  (summable_and_tsum_norm_multCoeff_wiener_of_analyticAt a
    (hP.analyticAt (ball_mem_nhds 0 hρ)) hP0 hp hW).2

/-- Convenience form taking an explicit convergent power series `P(q) = ∑' r, p r * q ^ r` on
`Metric.ball 0 ρ` (`0 < ρ`) with `p 0 = 0` and `∑' r, ‖p r‖ ≤ W`. -/
theorem summable_and_tsum_norm_multCoeff_of_hasSum_wiener (a : ℝ) {ρ W : ℝ} (hρ : 0 < ρ)
    {P : ℂ → ℂ} {p : ℕ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 ρ))
    (hsum : ∀ q ∈ ball (0 : ℂ) ρ, HasSum (fun r : ℕ => p r * q ^ r) (P q))
    (hp0 : p 0 = 0) (hp : Summable fun r => ‖p r‖) (hW : ∑' r, ‖p r‖ ≤ W) :
    Summable (fun n => ‖multCoeff a P n‖) ∧
      ∑' n, ‖multCoeff a P n‖ ≤ Real.exp (|a| * W) := by
  have heq : ∀ r, iteratedDeriv r P 0 / r.factorial = p r :=
    taylorCoeff0_eq_of_hasSum hρ hsum
  have hP0 : P 0 = 0 := by
    have h0 := heq 0
    simpa [hp0] using h0
  exact summable_and_tsum_norm_multCoeff_wiener_of_analyticAt a
    (hP.analyticAt (ball_mem_nhds 0 hρ)) hP0 (by simpa [heq] using hp) (by simpa [heq] using hW)

/-- **`isl:eq-H28` / `spinnotes:K1`(4) for Wiener-algebra multipliers**: for any `P` holomorphic on
`Metric.ball 0 ρ` (`0 < ρ`) with `P 0 = 0` and absolutely summable Taylor coefficients at `0`,
`exp(-a P)` inverts `exp(a P)` on every bounded sequence `H`. -/
theorem multiplier_inversion_exp_wiener (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 ρ)) (hP0 : P 0 = 0)
    (hp : Summable fun r => ‖iteratedDeriv r P 0 / r.factorial‖)
    {H : ℕ → ℂ} {B : ℝ} (hB : ∀ n, ‖H n‖ ≤ B) :
    ∑' k, multCoeff (-a) P k * ∑' n, multCoeff a P n * H (k + n) = H 0 :=
  multiplier_inversion_exp_ball hρ hP hB
    (summable_norm_multCoeff_wiener (-a) hρ hP hP0 hp)
    (summable_norm_multCoeff_wiener a hρ hP hP0 hp)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.summable_and_tsum_norm_multCoeff_symbolP_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.summable_and_tsum_norm_multCoeff_symbolP_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.summable_norm_multCoeff_wiener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.summable_norm_multCoeff_wiener

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tsum_norm_multCoeff_wiener_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.tsum_norm_multCoeff_wiener_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.multiplier_inversion_exp_wiener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.multiplier_inversion_exp_wiener

end FormalResearch.ModularBootstrap.Spin.SpinZ
