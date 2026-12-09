module

public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWTCont
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWTUniq

/-!
# Paper J, WP4: Weighted Transport Theorem (`thm:smo-WT2`) & First-Order TPC (`thm:smo-TPC`)

Assembles the polynomial solver (`PCCoordWTAlg`), remainder Green solver (`PCCoordWTGreen`--
`PCCoordWTZero`), joint continuity & `C^1` obstruction (`PCCoordWTCont`), and uniqueness
(`PCCoordWTUniq`) into the three headline theorems:
1. `wt_transport_solve_C1` (`thm:smo-WT2`, `C^1` in `x`, `q = 3`);
2. `wt_transport_solve_C3` (`thm:smo-WT2`, `C^3` in `x`, `q = 5`, with `C^1` in `α` for `c`);
3. `wt_tpc_first_order` (`thm:smo-TPC` at first order, `eq:cha-mu2r`, `eq:cha-weberOlver` with
   `k = 1`, `λ = 1`, `α = 4 μ_0`, `ν = -c / 2`).
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set Filter Topology Finset

namespace FormalResearch.JacobiEigenvectors.Charts

/-! ### 1. Full polynomial + remainder definitions -/

/-- Full obstruction `c(α)` for `(x^2 - α) b' + λ x b = g - c`, splitting `g` at order `q`. -/
noncomputable def wtObs (lam R0 : ℝ) (q : ℕ) (g : ℝ → ℝ) (α : ℝ) : ℝ :=
  (∑ j ∈ range q, (iteratedDerivWithin j g (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α) +
    wtObsR lam (taylorRemAtZero g R0 q) α

/-- Full bounded solution `b(x, α)` for `(x^2 - α) b' + λ x b = g - c`, splitting `g` at order `q`. -/
noncomputable def wtSol (lam R0 : ℝ) (q : ℕ) (g : ℝ → ℝ) (α x : ℝ) : ℝ :=
  (∑ j ∈ range q, (iteratedDerivWithin j g (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j x α) +
    wtSolR lam (taylorRemAtZero g R0 q) α x

/-- Exact value at `α = 0`: `wtObs lam R0 q g 0 = g 0` (for `q ≥ 1`). -/
lemma wtObs_zero_alpha {lam R0 : ℝ} {q : ℕ} (hq : 1 ≤ q) (g : ℝ → ℝ) :
    wtObs lam R0 q g 0 = g 0 := by
  unfold wtObs wtObsR
  simp only [lt_irrefl, ↓reduceIte, add_zero]
  have hterm : ∀ j ∈ range q,
      (iteratedDerivWithin j g (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j 0 =
        if j = 0 then g 0 else 0 := by
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [wtPolyC, iteratedDerivWithin_zero]
    · simp only [hjpos.ne', ↓reduceIte]
      unfold wtPolyC
      split_ifs with hj0 heven
      · omega
      · have hhalf : j / 2 ≠ 0 := by omega
        rw [zero_pow hhalf, mul_zero, mul_zero]
      · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr (by omega : 0 < q)]

private lemma continuousOn_finset_sum' {α ι : Type*} [TopologicalSpace α] {s : Set α}
    (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma wtPolyB_continuous (lam : ℝ) (j : ℕ) :
    Continuous (fun p : ℝ × ℝ => wtPolyB lam j p.2 p.1) := by
  unfold wtPolyB; split_ifs <;> fun_prop

private lemma wtPolyC_continuous (lam : ℝ) (j : ℕ) :
    Continuous (fun α : ℝ => wtPolyC lam j α) := by
  unfold wtPolyC; split_ifs <;> fun_prop

/-- Uniform bound on `|iteratedDerivWithin i (wtPolyB lam j · α) (Icc (-R0) R0) x|` on `[-α0, α0] × [-R0, R0]`. -/
private lemma wtPolyB_iteratedDerivWithin_bound (lam R0 α0 : ℝ) (hR0 : 0 < R0)
    (j i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ α ∈ Icc (-α0) α0, ∀ x ∈ Icc (-R0) R0,
      |iteratedDerivWithin i (fun y => wtPolyB lam j y α) (Icc (-R0) R0) x| ≤ B := by
  have hud : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc (by linarith only [hR0])
  by_cases hj : j = 0
  · refine ⟨0, le_rfl, fun α _ x hx => ?_⟩
    subst hj
    have heq : (fun y : ℝ => wtPolyB lam 0 y α) = fun _ => 0 := by ext y; simp [wtPolyB]
    rw [heq, iteratedDerivWithin_eq_iteratedDeriv hud contDiff_const.contDiffAt hx]
    rcases i with _ | i
    · simp
    · simp
  · set F : ℝ × ℝ → ℝ := fun p =>
      ∑ k ∈ range ((j - 1) / 2 + 1), (wtCoeff lam j k * p.1 ^ k) *
        ((j - 1 - 2 * k).descFactorial i : ℝ) * p.2 ^ (j - 1 - 2 * k - i)
    have hFc : Continuous F := by unfold F; fun_prop
    obtain ⟨B0, hB0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFc.continuousOn
    refine ⟨max B0 0, le_max_right _ _, fun α hα x hx => ?_⟩
    have heq : iteratedDerivWithin i (fun y => wtPolyB lam j y α) (Icc (-R0) R0) x = F (α, x) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hud (wtPolyB_contDiff lam j α i).contDiffAt hx]
      have hfn : (fun y : ℝ => wtPolyB lam j y α) = fun y =>
          ∑ k ∈ range ((j - 1) / 2 + 1), (wtCoeff lam j k * α ^ k) * y ^ (j - 1 - 2 * k) := by
        ext y; simp [wtPolyB, hj, mul_assoc]
      rw [hfn, iteratedDeriv_fun_sum (fun k _ => by fun_prop)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
      ring
    rw [heq]
    have h1 : |F (α, x)| ≤ B0 := by simpa only [Real.norm_eq_abs] using hB0 (α, x) ⟨hα, hx⟩
    exact h1.trans (le_max_left _ _)

/-- Uniform bound on `|wtPolyC lam j α|` on `[-α0, α0]`. -/
private lemma wtPolyC_bound (lam α0 : ℝ) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α ∈ Icc (-α0) α0, |wtPolyC lam j α| ≤ B := by
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn (wtPolyC_continuous lam j).continuousOn
  exact ⟨max B0 0, le_max_right _ _, fun α hα =>
    (by simpa only [Real.norm_eq_abs] using hB0 α hα : |wtPolyC lam j α| ≤ B0).trans (le_max_left _ _)⟩

/-- Uniform bound on `|deriv (wtPolyC lam j) α|` on `[-α0, α0]`. -/
private lemma wtPolyC_deriv_bound (lam α0 : ℝ) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α ∈ Icc (-α0) α0, |deriv (wtPolyC lam j) α| ≤ B := by
  have hcd := (wtPolyC_contDiff lam j ⊤).continuous_deriv (by simp)
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd.continuousOn
  exact ⟨max B0 0, le_max_right _ _, fun α hα =>
    (by simpa only [Real.norm_eq_abs] using hB0 α hα : |deriv (wtPolyC lam j) α| ≤ B0).trans (le_max_left _ _)⟩

/-- Helper: `taylorRemAtZero` derivative bound without the factorial denominator (`≤ M * |x|^(q - j)`). -/
private lemma taylorRemAtZero_deriv_bound' {f : ℝ → ℝ} {R0 M : ℝ} (hR0 : 0 < R0) (hM : 0 ≤ M) {q : ℕ}
    (hf : ContDiffOn ℝ (q : WithTop ℕ∞) f (Icc (-R0) R0))
    (hbd : ∀ s ∈ Icc (-R0) R0, |iteratedDerivWithin q f (Icc (-R0) R0) s| ≤ M)
    {j : ℕ} (hj : j ≤ q) {x : ℝ} (hx : x ∈ Icc (-R0) R0) :
    |iteratedDerivWithin j (taylorRemAtZero f R0 q) (Icc (-R0) R0) x| ≤ M * |x| ^ (q - j) := by
  have h1 := taylorRemAtZero_deriv_bound hR0 hM hf hbd hj hx
  have hfac : (1 : ℝ) ≤ (Nat.factorial (q - j) : ℝ) := by exact_mod_cast Nat.factorial_pos (q - j)
  exact h1.trans (div_le_self (by positivity) hfac)

/-- ODE identity for the polynomial part of `wtSol`. -/
private lemma wtSol_poly_ode {lam R0 : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) (q : ℕ) (g : ℝ → ℝ) (α : ℝ)
    {x : ℝ} (hx : x ∈ Icc (-R0) R0) :
    (x ^ 2 - α) * derivWithin (fun y => ∑ j ∈ range q,
        (iteratedDerivWithin j g (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j y α)
      (Icc (-R0) R0) x +
      lam * x * (∑ j ∈ range q, (iteratedDerivWithin j g (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j x α) =
      taylorPolyAtZero g R0 q x -
        ∑ j ∈ range q, (iteratedDerivWithin j g (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α := by
  have hud : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc (by linarith only [hR0])
  have hcd : ContDiff ℝ 1 (fun y => ∑ j ∈ range q,
      (iteratedDerivWithin j g (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j y α) := by
    exact ContDiff.sum fun j _ => contDiff_const.mul (wtPolyB_contDiff lam j α 1)
  rw [(hcd.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt.derivWithin (hud x hx)]
  have hsum_d : HasDerivAt (fun y => ∑ j ∈ range q,
      (iteratedDerivWithin j g (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j y α)
      (∑ j ∈ range q, (iteratedDerivWithin j g (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) *
        deriv (fun y => wtPolyB lam j y α) x) x :=
    HasDerivAt.fun_sum fun j _ =>
      ((wtPolyB_contDiff lam j α 1).differentiable one_ne_zero x).hasDerivAt.const_mul _
  rw [hsum_d.deriv]
  unfold taylorPolyAtZero
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp := wtPoly_eq (by linarith only [hlam] : 0 < lam) j x α
  set a := iteratedDerivWithin j g (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)
  have h1 : (x ^ 2 - α) * (a * deriv (fun y => wtPolyB lam j y α) x) + lam * x * (a * wtPolyB lam j x α) =
      a * ((x ^ 2 - α) * deriv (fun y => wtPolyB lam j y α) x + lam * x * wtPolyB lam j x α) := by ring
  rw [h1, hp]; ring

/-! ### 2. Headline 1: Weighted Transport Theorem (`thm:smo-WT2`, `C^1` and `C^3`) -/

/-- **Weighted transport theorem (`C^1`, Paper J `thm:smo-WT2` with `q = 3`)**:
for `λ ≥ 1`, `4 α0 ≤ R0^2`, and a family `g(μ, α, x)` that is `C^3` in `x` with uniform bounds
on `|∂_x^j g| ≤ M` (`j ≤ 3`) and jointly continuous `g` and `∂_x^j g(·, ·, 0)` (`j < 3`),
there exist `c(μ, α)` and `b(μ, α, x)` solving
`(x^2 - α) ∂_x b + λ x b = g(μ, α, x) - c(μ, α)` on `[-R0, R0]`, with:
- `C^1` regularity in `x` and uniform bounds `|c| ≤ Cc`, `|b| ≤ Cb`, `|∂_x b| ≤ Cb`;
- joint continuity of `(μ, α) ↦ c(μ, α)` and `(μ, α, x) ↦ b(μ, α, x)`;
- uniqueness of `(c, b)` for `α ≥ 0`;
- exact value `c(μ, 0) = g(μ, 0, 0)`. -/
theorem wt_transport_solve_C1 {P : Type*} [TopologicalSpace P] {K : Set P}
    {lam R0 α0 M : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) (hα0 : 0 ≤ α0) (hM : 0 ≤ M)
    (h4α0 : 4 * α0 ≤ R0 ^ 2) {g : P → ℝ → ℝ → ℝ}
    (hg_cd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ContDiffOn ℝ 3 (g μ α) (Icc (-R0) R0))
    (hg_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ j ≤ 3, ∀ x ∈ Icc (-R0) R0,
      |iteratedDerivWithin j (g μ α) (Icc (-R0) R0) x| ≤ M)
    (hg_cont : ContinuousOn (fun p : P × ℝ × ℝ => g p.1 p.2.1 p.2.2) (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0))
    (hg0_cont : ∀ j < 3, ContinuousOn (fun p : P × ℝ => iteratedDerivWithin j (g p.1 p.2) (Icc (-R0) R0) 0)
      (K ×ˢ Icc (-α0) α0)) :
    ∃ (c : P → ℝ → ℝ) (b : P → ℝ → ℝ → ℝ) (Cc Cb : ℝ), 0 ≤ Cc ∧ 0 ≤ Cb ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ContDiffOn ℝ 1 (b μ α) (Icc (-R0) R0)) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ x ∈ Icc (-R0) R0,
        (x ^ 2 - α) * derivWithin (b μ α) (Icc (-R0) R0) x + lam * x * b μ α x = g μ α x - c μ α) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, |c μ α| ≤ Cc) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ i ≤ 1, ∀ x ∈ Icc (-R0) R0,
        |iteratedDerivWithin i (b μ α) (Icc (-R0) R0) x| ≤ Cb) ∧
      ContinuousOn (fun p : P × ℝ => c p.1 p.2) (K ×ˢ Icc (-α0) α0) ∧
      ContinuousOn (fun p : P × ℝ × ℝ => b p.1 p.2.1 p.2.2) (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) ∧
      (∀ μ ∈ K, c μ 0 = g μ 0 0) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc 0 α0, ∀ (c' : ℝ) (b' : ℝ → ℝ),
        ContinuousOn b' (Icc (-R0) R0) →
        (∀ x ∈ Ioo (-R0) R0, x ^ 2 ≠ α → HasDerivAt b' ((g μ α x - c' - lam * x * b' x) / (x ^ 2 - α)) x) →
        c' = c μ α ∧ ∀ x ∈ Icc (-R0) R0, b' x = b μ α x) := by
  have hud : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc (by linarith only [hR0])
  set c : P → ℝ → ℝ := fun μ α => wtObs lam R0 3 (g μ α) α
  set b : P → ℝ → ℝ → ℝ := fun μ α x => wtSol lam R0 3 (g μ α) α x
  set R : P → ℝ → ℝ → ℝ := fun μ α => taylorRemAtZero (g μ α) R0 3
  have hR_cd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ContDiffOn ℝ 3 (R μ α) (Icc (-R0) R0) :=
    fun μ hμ α hα => taylorRemAtZero_contDiffOn (hg_cd μ hμ α hα)
  have hR_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ j ≤ 3, ∀ s ∈ Icc (-R0) R0,
      |iteratedDerivWithin j (R μ α) (Icc (-R0) R0) s| ≤ M * |s| ^ (3 - j) :=
    fun μ hμ α hα j hj s hs =>
      taylorRemAtZero_deriv_bound' hR0 hM (hg_cd μ hμ α hα) (hg_bd μ hμ α hα 3 le_rfl) hj hs
  have hR_cont : ContinuousOn (fun p : P × ℝ × ℝ => R p.1 p.2.1 p.2.2) (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) := by
    have hpoly_c : ContinuousOn (fun p : P × ℝ × ℝ => taylorPolyAtZero (g p.1 p.2.1) R0 3 p.2.2)
        (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) := by
      unfold taylorPolyAtZero
      refine continuousOn_finset_sum' _ fun j hj => ?_
      have h1 : ContinuousOn (fun p : P × ℝ × ℝ => iteratedDerivWithin j (g p.1 p.2.1) (Icc (-R0) R0) 0)
          (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) :=
        (hg0_cont j (Finset.mem_range.mp hj)).comp (by fun_prop : Continuous fun p : P × ℝ × ℝ => (p.1, p.2.1)).continuousOn
          (fun p hp => ⟨hp.1, hp.2.1⟩)
      exact (h1.div_const _).mul ((continuous_snd.comp continuous_snd).pow j).continuousOn
    exact hg_cont.sub hpoly_c
  -- Uniform bounds on polynomial terms:
  choose Bp hBp_nn hBp using fun j i => wtPolyB_iteratedDerivWithin_bound lam R0 α0 hR0 j i
  choose Bc hBc_nn hBc using fun j => wtPolyC_bound lam α0 j
  set Cc : ℝ := (∑ j ∈ range 3, M * Bc j) + M * (Real.sqrt α0) ^ 3
  set ρmax : ℝ := max R0 (Real.sqrt α0)
  set Cb : ℝ := max ((∑ j ∈ range 3, M * Bp j 0) + wtCd lam 3 0 * M * ρmax ^ 2)
    ((∑ j ∈ range 3, M * Bp j 1) + wtCd lam 3 1 * M * ρmax ^ 1)
  have hCc_nn : 0 ≤ Cc := add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg hM (hBc_nn j)) (by positivity)
  have hCb_nn : 0 ≤ Cb := le_trans (add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg hM (hBp_nn j 0))
    (mul_nonneg (mul_nonneg (wtCd_nonneg hlam 3 0) hM) (pow_nonneg (le_trans hR0.le (le_max_left _ _)) _))) (le_max_left _ _)
  have hsolR : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0,
      ContDiffOn ℝ 1 (wtSolR lam (R μ α) α) (Icc (-R0) R0) ∧
      (∀ x ∈ Icc (-R0) R0, (x ^ 2 - α) * derivWithin (wtSolR lam (R μ α) α) (Icc (-R0) R0) x +
        lam * x * wtSolR lam (R μ α) α x = R μ α x - wtObsR lam (R μ α) α) ∧
      (∀ x ∈ Icc (-R0) R0, |wtSolR lam (R μ α) α x| ≤ wtCd lam 3 0 * M * (max |x| (Real.sqrt |α|)) ^ 2) ∧
      (∀ x ∈ Icc (-R0) R0, |derivWithin (wtSolR lam (R μ α) α) (Icc (-R0) R0) x| ≤
        wtCd lam 3 1 * M * (max |x| (Real.sqrt |α|)) ^ 1) :=
    fun μ hμ α hα => wtSolR_C1 hlam hR0 hM h4α0 le_rfl ((hR_cd μ hμ α hα).of_le (by norm_num))
      (fun j hj => hR_bd μ hμ α hα j (by omega)) hα
  have hb_cd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ContDiffOn ℝ 1 (b μ α) (Icc (-R0) R0) := by
    intro μ hμ α hα
    have hpoly : ContDiffOn ℝ 1 (fun x => ∑ j ∈ range 3,
        (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j x α) (Icc (-R0) R0) :=
      (ContDiff.sum fun j _ => contDiff_const.mul (wtPolyB_contDiff lam j α 1)).contDiffOn
    exact hpoly.add (hsolR μ hμ α hα).1
  have hb_ode : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ x ∈ Icc (-R0) R0,
      (x ^ 2 - α) * derivWithin (b μ α) (Icc (-R0) R0) x + lam * x * b μ α x = g μ α x - c μ α := by
    intro μ hμ α hα x hx
    set P_fn : ℝ → ℝ := fun y => ∑ j ∈ range 3,
      (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j y α
    have hP_diff : DifferentiableWithinAt ℝ P_fn (Icc (-R0) R0) x :=
      ((ContDiff.sum fun j _ => contDiff_const.mul (wtPolyB_contDiff lam j α 1)).differentiable one_ne_zero x).differentiableWithinAt
    have hR_diff : DifferentiableWithinAt ℝ (wtSolR lam (R μ α) α) (Icc (-R0) R0) x :=
      (hsolR μ hμ α hα).1.differentiableOn one_ne_zero x hx
    have hadd_d : derivWithin (b μ α) (Icc (-R0) R0) x =
        derivWithin P_fn (Icc (-R0) R0) x + derivWithin (wtSolR lam (R μ α) α) (Icc (-R0) R0) x :=
      (hP_diff.hasDerivWithinAt.add hR_diff.hasDerivWithinAt).derivWithin (hud x hx)
    rw [hadd_d]
    have h1 := wtSol_poly_ode hlam hR0 3 (g μ α) α hx
    have h2 := (hsolR μ hμ α hα).2.1 x hx
    dsimp only [b, wtSol, c, wtObs, R, taylorRemAtZero, P_fn] at h1 h2 ⊢
    linarith only [h1, h2]
  refine ⟨c, b, Cc, Cb, hCc_nn, hCb_nn, hb_cd, hb_ode, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `|c μ α| ≤ Cc`
    intro μ hμ α hα
    dsimp only [c, wtObs]
    have h1 : |∑ j ∈ range 3, (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α| ≤
        ∑ j ∈ range 3, M * Bc j := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hfac_abs : |(Nat.factorial j : ℝ)| = (Nat.factorial j : ℝ) :=
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))
      rw [abs_mul, abs_div, hfac_abs]
      have hg0 : |iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0| ≤ M :=
        hg_bd μ hμ α hα j (by have := Finset.mem_range.mp hj; omega) 0 ⟨by linarith only [hR0], hR0.le⟩
      have hfac : (1 : ℝ) ≤ (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
      exact mul_le_mul ((div_le_self (abs_nonneg _) hfac).trans hg0) (hBc j α hα) (abs_nonneg _) hM
    have h2 : |wtObsR lam (R μ α) α| ≤ M * (Real.sqrt α0) ^ 3 := by
      unfold wtObsR; split_ifs with hαpos
      · have haR : Real.sqrt α ≤ R0 := by nlinarith only [Real.sq_sqrt hαpos.le, hα.2, h4α0, Real.sqrt_nonneg α, hR0]
        have hRc : ContinuousOn (R μ α) (Icc (-Real.sqrt α) (Real.sqrt α)) :=
          (hR_cd μ hμ α hα).continuousOn.mono (Icc_subset_Icc (by linarith only [haR]) haR)
        have hm := wtMean_abs_le hlam hRc fun s hs =>
          (by simpa only [iteratedDerivWithin_zero, Nat.sub_zero] using
            hR_bd μ hμ α hα 0 (by omega) s ⟨by linarith only [hs.1, haR], by linarith only [hs.2, haR]⟩ :
            |R μ α s| ≤ M * |s| ^ 3).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) 3) hM)
        exact hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hα.2) 3) hM)
      · rw [abs_zero]; positivity
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · -- `|∂_x^i b| ≤ Cb` for `i ≤ 1`
    intro μ hμ α hα i hi x hx
    have hρ_le : max |x| (Real.sqrt |α|) ≤ ρmax :=
      max_le (le_trans (abs_le.mpr hx) (le_max_left _ _)) (le_trans (Real.sqrt_le_sqrt (abs_le.mpr hα)) (le_max_right _ _))
    set P_fn : ℝ → ℝ := fun y => ∑ j ∈ range 3,
      (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j y α
    have hP_cd : ContDiffOn ℝ 1 P_fn (Icc (-R0) R0) :=
      (ContDiff.sum fun j _ => contDiff_const.mul (wtPolyB_contDiff lam j α 1)).contDiffOn
    have hP_bd : ∀ k ≤ 1, |iteratedDerivWithin k P_fn (Icc (-R0) R0) x| ≤ ∑ j ∈ range 3, M * Bp j k := by
      intro k hk
      have hcd_k : ContDiff ℝ (k : WithTop ℕ∞) P_fn :=
        ContDiff.sum fun j _ => contDiff_const.mul (wtPolyB_contDiff lam j α k)
      rw [iteratedDerivWithin_eq_iteratedDeriv hud hcd_k.contDiffAt hx]
      dsimp only [P_fn]
      rw [iteratedDeriv_fun_sum (fun j _ => (contDiff_const.mul (wtPolyB_contDiff lam j α k)).contDiffAt)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hfac_abs : |(Nat.factorial j : ℝ)| = (Nat.factorial j : ℝ) :=
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))
      rw [iteratedDeriv_const_mul_field, ← iteratedDerivWithin_eq_iteratedDeriv hud (wtPolyB_contDiff lam j α k).contDiffAt hx,
        abs_mul, abs_div, hfac_abs]
      have hg0 : |iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0| ≤ M :=
        hg_bd μ hμ α hα j (by have := Finset.mem_range.mp hj; omega) 0 ⟨by linarith only [hR0], hR0.le⟩
      have hfac : (1 : ℝ) ≤ (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
      exact mul_le_mul ((div_le_self (abs_nonneg _) hfac).trans hg0) (hBp j k α hα x hx) (abs_nonneg _) hM
    rcases Nat.le_succ_iff.mp hi with hi0 | rfl
    · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi0
      simp only [iteratedDerivWithin_zero]
      have h1 := hP_bd 0 (by omega); rw [iteratedDerivWithin_zero] at h1
      have h2 := ((hsolR μ hμ α hα).2.2.1 x hx).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans (abs_nonneg x) (le_max_left _ _)) hρ_le 2)
          (mul_nonneg (wtCd_nonneg hlam 3 0) hM))
      exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans (le_max_left _ _)
    · have hadd_d : derivWithin (b μ α) (Icc (-R0) R0) x =
          derivWithin P_fn (Icc (-R0) R0) x + derivWithin (wtSolR lam (R μ α) α) (Icc (-R0) R0) x :=
        ((hP_cd.differentiableOn one_ne_zero x hx).hasDerivWithinAt.add
          ((hsolR μ hμ α hα).1.differentiableOn one_ne_zero x hx).hasDerivWithinAt).derivWithin (hud x hx)
      rw [iteratedDerivWithin_one, hadd_d]
      have h1 := hP_bd 1 le_rfl; rw [iteratedDerivWithin_one] at h1
      have h2 := ((hsolR μ hμ α hα).2.2.2 x hx).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans (abs_nonneg x) (le_max_left _ _)) hρ_le 1)
          (mul_nonneg (wtCd_nonneg hlam 3 1) hM))
      exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans (le_max_right _ _)
  · -- Joint continuity of `c`
    have hpoly : ContinuousOn (fun p : P × ℝ => ∑ j ∈ range 3,
        (iteratedDerivWithin j (g p.1 p.2) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j p.2)
        (K ×ˢ Icc (-α0) α0) :=
      continuousOn_finset_sum' _ fun j hj =>
        ((hg0_cont j (Finset.mem_range.mp hj)).div_const _).mul
          ((wtPolyC_continuous lam j).comp continuous_snd).continuousOn
    have hrem := wtObsR_continuousOn hlam hR0 hM h4α0 le_rfl hR_cont
      (fun μ hμ α hα s hs => by simpa only [iteratedDerivWithin_zero, Nat.sub_zero] using hR_bd μ hμ α hα 0 (by omega) s hs)
    exact hpoly.add hrem
  · -- Joint continuity of `b`
    have hpoly : ContinuousOn (fun p : P × ℝ × ℝ => ∑ j ∈ range 3,
        (iteratedDerivWithin j (g p.1 p.2.1) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j p.2.2 p.2.1)
        (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) :=
      continuousOn_finset_sum' _ fun j hj =>
        (((hg0_cont j (Finset.mem_range.mp hj)).comp (by fun_prop : Continuous fun p : P × ℝ × ℝ => (p.1, p.2.1)).continuousOn
          (fun (p : P × ℝ × ℝ) (hp : p ∈ K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) => ⟨hp.1, hp.2.1⟩)).div_const _).mul
          ((wtPolyB_continuous lam j).comp continuous_snd).continuousOn
    have hrem := wtSolR_continuousOn hlam hR0 hM h4α0 le_rfl hR_cont
      (fun μ hμ α hα s hs => by simpa only [iteratedDerivWithin_zero, Nat.sub_zero] using hR_bd μ hμ α hα 0 (by omega) s hs)
    exact hpoly.add hrem
  · exact fun μ _ => wtObs_zero_alpha (by omega) (g μ 0)
  · -- Uniqueness for `α ≥ 0`
    intro μ hμ α hα c' b' hb'_cont hb'_ode
    have hαI : α ∈ Icc (-α0) α0 := ⟨by linarith only [hα.1, hα0], hα.2⟩
    have hb_ode' : ∀ x ∈ Ioo (-R0) R0, x ^ 2 ≠ α →
        HasDerivAt (b μ α) ((g μ α x - c μ α - lam * x * b μ α x) / (x ^ 2 - α)) x := by
      intro x hx hne
      have hd := ((hb_cd μ hμ α hαI).differentiableOn one_ne_zero x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
      refine hd.congr_deriv ?_
      have h1 := hb_ode μ hμ α hαI x ⟨hx.1.le, hx.2.le⟩
      have hsub : x ^ 2 - α ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hsub]; linarith only [h1]
    exact wt_unique_pos hlam hR0 hα.1 (by linarith only [hα.2, h4α0]) hb'_cont (hb_cd μ hμ α hαI).continuousOn hb'_ode hb_ode'

/-- **Weighted transport theorem (`C^3` with `C^1` obstruction in `α`, Paper J `thm:smo-WT2` with `q = 5`)**:
for `λ ≥ 1`, `0 < α0`, `4 α0 ≤ R0^2`, and a family `g(μ, α, x)` that is `C^5` in `x` (uniformly bounded)
and `C^1` in `α` (with `∂_α g` also `C^5` in `x` uniformly bounded, and `∂_x^j g(μ, ·, 0)` `C^1` in `α`),
there exist `c(μ, α)` and `b(μ, α, x)` solving `(x^2 - α) ∂_x b + λ x b = g - c` on `[-R0, R0]`, with:
- `C^3` regularity in `x` with uniform bounds `|∂_x^i b| ≤ Cb` (`i ≤ 3`);
- `C^1` regularity in `α` for `c(μ, ·)` on `[-α0, α0]` with uniform bound `|∂_α c| ≤ Cc'`;
- joint continuity of `c` and `b`;
- uniqueness of `(c, b)` for `α ≥ 0`;
- exact value `c(μ, 0) = g(μ, 0, 0)`. -/
theorem wt_transport_solve_C3 {P : Type*} [TopologicalSpace P] {K : Set P}
    {lam R0 α0 M Mα : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) (hα0 : 0 < α0) (hM : 0 ≤ M) (hMα : 0 ≤ Mα)
    (h4α0 : 4 * α0 ≤ R0 ^ 2) {g gα : P → ℝ → ℝ → ℝ}
    (hg_cd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ContDiffOn ℝ 5 (g μ α) (Icc (-R0) R0))
    (hg_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ j ≤ 5, ∀ x ∈ Icc (-R0) R0,
      |iteratedDerivWithin j (g μ α) (Icc (-R0) R0) x| ≤ M)
    (hg_cont : ContinuousOn (fun p : P × ℝ × ℝ => g p.1 p.2.1 p.2.2) (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0))
    (hgx_cont : ContinuousOn (fun p : P × ℝ × ℝ => derivWithin (g p.1 p.2.1) (Icc (-R0) R0) p.2.2)
      (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0))
    (hg0_cont : ∀ j < 5, ContinuousOn (fun p : P × ℝ => iteratedDerivWithin j (g p.1 p.2) (Icc (-R0) R0) 0)
      (K ×ˢ Icc (-α0) α0))
    (hgα_cd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ContDiffOn ℝ 5 (gα μ α) (Icc (-R0) R0))
    (hgα_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ j ≤ 5, ∀ x ∈ Icc (-R0) R0,
      |iteratedDerivWithin j (gα μ α) (Icc (-R0) R0) x| ≤ Mα)
    (hgα_cont : ContinuousOn (fun p : P × ℝ × ℝ => gα p.1 p.2.1 p.2.2) (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0))
    (hg_dα : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ x ∈ Icc (-R0) R0,
      HasDerivWithinAt (fun β => g μ β x) (gα μ α x) (Icc (-α0) α0) α)
    (hg0_dα : ∀ μ ∈ K, ∀ j < 5, ∀ α ∈ Icc (-α0) α0,
      HasDerivWithinAt (fun β => iteratedDerivWithin j (g μ β) (Icc (-R0) R0) 0)
        (iteratedDerivWithin j (gα μ α) (Icc (-R0) R0) 0) (Icc (-α0) α0) α)
    (hgα0_cont : ∀ j < 5, ContinuousOn (fun p : P × ℝ => iteratedDerivWithin j (gα p.1 p.2) (Icc (-R0) R0) 0)
      (K ×ˢ Icc (-α0) α0)) :
    ∃ (c : P → ℝ → ℝ) (b : P → ℝ → ℝ → ℝ) (Cc Cc' Cb : ℝ), 0 ≤ Cc ∧ 0 ≤ Cc' ∧ 0 ≤ Cb ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ContDiffOn ℝ 3 (b μ α) (Icc (-R0) R0)) ∧
      (∀ μ ∈ K, ContDiffOn ℝ 1 (c μ) (Icc (-α0) α0)) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ x ∈ Icc (-R0) R0,
        (x ^ 2 - α) * derivWithin (b μ α) (Icc (-R0) R0) x + lam * x * b μ α x = g μ α x - c μ α) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, |c μ α| ≤ Cc) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, |derivWithin (c μ) (Icc (-α0) α0) α| ≤ Cc') ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ i ≤ 3, ∀ x ∈ Icc (-R0) R0,
        |iteratedDerivWithin i (b μ α) (Icc (-R0) R0) x| ≤ Cb) ∧
      ContinuousOn (fun p : P × ℝ => c p.1 p.2) (K ×ˢ Icc (-α0) α0) ∧
      ContinuousOn (fun p : P × ℝ × ℝ => b p.1 p.2.1 p.2.2) (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) ∧
      (∀ μ ∈ K, c μ 0 = g μ 0 0) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc 0 α0, ∀ (c' : ℝ) (b' : ℝ → ℝ),
        ContinuousOn b' (Icc (-R0) R0) →
        (∀ x ∈ Ioo (-R0) R0, x ^ 2 ≠ α → HasDerivAt b' ((g μ α x - c' - lam * x * b' x) / (x ^ 2 - α)) x) →
        c' = c μ α ∧ ∀ x ∈ Icc (-R0) R0, b' x = b μ α x) := by
  have hud : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc (by linarith only [hR0])
  have hudα : UniqueDiffOn ℝ (Icc (-α0) α0) := uniqueDiffOn_Icc (by linarith only [hα0])
  set c : P → ℝ → ℝ := fun μ α => wtObs lam R0 5 (g μ α) α
  set b : P → ℝ → ℝ → ℝ := fun μ α x => wtSol lam R0 5 (g μ α) α x
  set R : P → ℝ → ℝ → ℝ := fun μ α => taylorRemAtZero (g μ α) R0 5
  set Rα : P → ℝ → ℝ → ℝ := fun μ α => taylorRemAtZero (gα μ α) R0 5
  have hR_cd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ContDiffOn ℝ 5 (R μ α) (Icc (-R0) R0) :=
    fun μ hμ α hα => taylorRemAtZero_contDiffOn (hg_cd μ hμ α hα)
  have hR_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ j ≤ 5, ∀ s ∈ Icc (-R0) R0,
      |iteratedDerivWithin j (R μ α) (Icc (-R0) R0) s| ≤ M * |s| ^ (5 - j) :=
    fun μ hμ α hα j hj s hs =>
      taylorRemAtZero_deriv_bound' hR0 hM (hg_cd μ hμ α hα) (hg_bd μ hμ α hα 5 le_rfl) hj hs
  have hRα_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0, |Rα μ α s| ≤ Mα * |s| ^ 5 :=
    fun μ hμ α hα s hs => by
      simpa only [iteratedDerivWithin_zero, Nat.sub_zero] using
        taylorRemAtZero_deriv_bound' hR0 hMα (hgα_cd μ hμ α hα) (hgα_bd μ hμ α hα 5 le_rfl) (Nat.zero_le 5) hs
  have hR_cont : ContinuousOn (fun p : P × ℝ × ℝ => R p.1 p.2.1 p.2.2) (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) := by
    have hpoly_c : ContinuousOn (fun p : P × ℝ × ℝ => taylorPolyAtZero (g p.1 p.2.1) R0 5 p.2.2)
        (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) := by
      unfold taylorPolyAtZero
      refine continuousOn_finset_sum' _ fun j hj => ?_
      have h1 := (hg0_cont j (Finset.mem_range.mp hj)).comp
        (by fun_prop : Continuous fun p : P × ℝ × ℝ => (p.1, p.2.1)).continuousOn
        (fun (p : P × ℝ × ℝ) (hp : p ∈ K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) => ⟨hp.1, hp.2.1⟩)
      exact (h1.div_const _).mul ((continuous_snd.comp continuous_snd).pow j).continuousOn
    exact hg_cont.sub hpoly_c
  have hRα_cont : ContinuousOn (fun p : P × ℝ × ℝ => Rα p.1 p.2.1 p.2.2) (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) := by
    have hpoly_c : ContinuousOn (fun p : P × ℝ × ℝ => taylorPolyAtZero (gα p.1 p.2.1) R0 5 p.2.2)
        (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) := by
      unfold taylorPolyAtZero
      refine continuousOn_finset_sum' _ fun j hj => ?_
      have h1 := (hgα0_cont j (Finset.mem_range.mp hj)).comp
        (by fun_prop : Continuous fun p : P × ℝ × ℝ => (p.1, p.2.1)).continuousOn
        (fun (p : P × ℝ × ℝ) (hp : p ∈ K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) => ⟨hp.1, hp.2.1⟩)
      exact (h1.div_const _).mul ((continuous_snd.comp continuous_snd).pow j).continuousOn
    exact hgα_cont.sub hpoly_c
  -- Bounds on polynomial pieces and their `α`-derivatives:
  choose Bp hBp_nn hBp using fun j i => wtPolyB_iteratedDerivWithin_bound lam R0 α0 hR0 j i
  choose Bc hBc_nn hBc using fun j => wtPolyC_bound lam α0 j
  choose Bc' hBc'_nn hBc' using fun j => wtPolyC_deriv_bound lam α0 j
  set Cc : ℝ := (∑ j ∈ range 5, M * Bc j) + M * (Real.sqrt α0) ^ 5
  set Cc' : ℝ := (∑ j ∈ range 5, (Mα * Bc j + M * Bc' j)) + (Mα * (Real.sqrt α0) ^ 5 + M / 2 * (Real.sqrt α0) ^ 3)
  set ρmax : ℝ := max R0 (Real.sqrt α0)
  set Cb : ℝ := max (max ((∑ j ∈ range 5, M * Bp j 0) + wtCd lam 5 0 * M * ρmax ^ 4)
      ((∑ j ∈ range 5, M * Bp j 1) + wtCd lam 5 1 * M * ρmax ^ 3))
    (max ((∑ j ∈ range 5, M * Bp j 2) + wtCd lam 5 2 * M * ρmax ^ 2)
      ((∑ j ∈ range 5, M * Bp j 3) + wtCd lam 5 3 * M * ρmax ^ 1))
  have hCc_nn : 0 ≤ Cc := add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg hM (hBc_nn j)) (by positivity)
  have hCc'_nn : 0 ≤ Cc' := add_nonneg
    (Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg hMα (hBc_nn j)) (mul_nonneg hM (hBc'_nn j))) (by positivity)
  have hCb_nn : 0 ≤ Cb := le_trans (le_trans (add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg hM (hBp_nn j 0))
    (mul_nonneg (mul_nonneg (wtCd_nonneg hlam 5 0) hM) (pow_nonneg (le_trans hR0.le (le_max_left _ _)) _)))
    (le_max_left _ _)) (le_max_left _ _)
  have hsolR1 : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0,
      ContDiffOn ℝ 1 (wtSolR lam (R μ α) α) (Icc (-R0) R0) ∧
      (∀ x ∈ Icc (-R0) R0, (x ^ 2 - α) * derivWithin (wtSolR lam (R μ α) α) (Icc (-R0) R0) x +
        lam * x * wtSolR lam (R μ α) α x = R μ α x - wtObsR lam (R μ α) α) ∧
      (∀ x ∈ Icc (-R0) R0, |wtSolR lam (R μ α) α x| ≤ wtCd lam 5 0 * M * (max |x| (Real.sqrt |α|)) ^ 4) ∧
      (∀ x ∈ Icc (-R0) R0, |derivWithin (wtSolR lam (R μ α) α) (Icc (-R0) R0) x| ≤
        wtCd lam 5 1 * M * (max |x| (Real.sqrt |α|)) ^ 3) :=
    fun μ hμ α hα => wtSolR_C1 hlam hR0 hM h4α0 (by omega) ((hR_cd μ hμ α hα).of_le (by norm_num))
      (fun j hj => hR_bd μ hμ α hα j (by omega)) hα
  have hsolR3 : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0,
      ContDiffOn ℝ 3 (wtSolR lam (R μ α) α) (Icc (-R0) R0) ∧
      (∀ x ∈ Icc (-R0) R0, |iteratedDerivWithin 2 (wtSolR lam (R μ α) α) (Icc (-R0) R0) x| ≤
        wtCd lam 5 2 * M * (max |x| (Real.sqrt |α|)) ^ 2) ∧
      (∀ x ∈ Icc (-R0) R0, |iteratedDerivWithin 3 (wtSolR lam (R μ α) α) (Icc (-R0) R0) x| ≤
        wtCd lam 5 3 * M * (max |x| (Real.sqrt |α|)) ^ 1) :=
    fun μ hμ α hα => wtSolR_C3 hlam hR0 hM h4α0 le_rfl ((hR_cd μ hμ α hα).of_le (by norm_num))
      (fun j hj => hR_bd μ hμ α hα j (by omega)) hα
  have hb_cd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ContDiffOn ℝ 3 (b μ α) (Icc (-R0) R0) := by
    intro μ hμ α hα
    have hpoly : ContDiffOn ℝ 3 (fun x => ∑ j ∈ range 5,
        (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j x α) (Icc (-R0) R0) :=
      (ContDiff.sum fun j _ => contDiff_const.mul (wtPolyB_contDiff lam j α 3)).contDiffOn
    exact hpoly.add (hsolR3 μ hμ α hα).1
  have hb_ode : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ x ∈ Icc (-R0) R0,
      (x ^ 2 - α) * derivWithin (b μ α) (Icc (-R0) R0) x + lam * x * b μ α x = g μ α x - c μ α := by
    intro μ hμ α hα x hx
    set P_fn : ℝ → ℝ := fun y => ∑ j ∈ range 5,
      (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j y α
    have hP_diff : DifferentiableWithinAt ℝ P_fn (Icc (-R0) R0) x :=
      ((ContDiff.sum fun j _ => contDiff_const.mul (wtPolyB_contDiff lam j α 1)).differentiable one_ne_zero x).differentiableWithinAt
    have hR_diff : DifferentiableWithinAt ℝ (wtSolR lam (R μ α) α) (Icc (-R0) R0) x :=
      (hsolR1 μ hμ α hα).1.differentiableOn one_ne_zero x hx
    rw [show derivWithin (b μ α) (Icc (-R0) R0) x =
        derivWithin P_fn (Icc (-R0) R0) x + derivWithin (wtSolR lam (R μ α) α) (Icc (-R0) R0) x from
      (hP_diff.hasDerivWithinAt.add hR_diff.hasDerivWithinAt).derivWithin (hud x hx)]
    have h1 := wtSol_poly_ode hlam hR0 5 (g μ α) α hx
    have h2 := (hsolR1 μ hμ α hα).2.1 x hx
    dsimp only [b, wtSol, c, wtObs, R, taylorRemAtZero, P_fn] at h1 h2 ⊢
    linarith only [h1, h2]
  -- `C^1` in `α` for `c μ` and its derivative bound:
  have hc_C1 : ∀ μ ∈ K, ContDiffOn ℝ 1 (c μ) (Icc (-α0) α0) ∧
      ∀ α ∈ Icc (-α0) α0, |derivWithin (c μ) (Icc (-α0) α0) α| ≤ Cc' := by
    intro μ hμ
    -- Remainder part via `wtObsR_contDiffOn_alpha`:
    set Rx : ℝ → ℝ → ℝ := fun α s => derivWithin (R μ α) (Icc (-R0) R0) s
    have hRx_cont : ContinuousOn (fun p : ℝ × ℝ => Rx p.1 p.2) (Icc (-α0) α0 ×ˢ Icc (-R0) R0) := by
      have hpoly_dx : ContinuousOn (fun p : ℝ × ℝ => derivWithin (taylorPolyAtZero (g μ p.1) R0 5) (Icc (-R0) R0) p.2)
          (Icc (-α0) α0 ×ˢ Icc (-R0) R0) := by
        have heq : ∀ p ∈ Icc (-α0) α0 ×ˢ Icc (-R0) R0,
            derivWithin (taylorPolyAtZero (g μ p.1) R0 5) (Icc (-R0) R0) p.2 =
              ∑ j ∈ range 5, (iteratedDerivWithin j (g μ p.1) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) *
                ((j : ℝ) * p.2 ^ (j - 1)) := by
          intro p hp
          have hcd : ContDiff ℝ 1 (taylorPolyAtZero (g μ p.1) R0 5) := by unfold taylorPolyAtZero; fun_prop
          rw [(hcd.differentiable one_ne_zero p.2).hasDerivAt.hasDerivWithinAt.derivWithin (hud p.2 hp.2)]
          unfold taylorPolyAtZero
          exact (HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow j p.2).const_mul _).deriv
        refine (continuousOn_finset_sum' _ fun j hj => ?_).congr heq
        have h1 := (hg0_cont j (Finset.mem_range.mp hj)).comp
          (continuousOn_const.prodMk continuousOn_fst)
          (fun (p : ℝ × ℝ) (hp : p ∈ Icc (-α0) α0 ×ˢ Icc (-R0) R0) => ⟨hμ, hp.1⟩)
        exact (h1.div_const _).mul (continuousOn_const.mul (continuousOn_snd.pow (j - 1)))
      have hgx_c : ContinuousOn (fun p : ℝ × ℝ => derivWithin (g μ p.1) (Icc (-R0) R0) p.2) (Icc (-α0) α0 ×ˢ Icc (-R0) R0) :=
        hgx_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun p hp => ⟨hμ, hp.1, hp.2⟩)
      refine (hgx_c.sub hpoly_dx).congr fun p hp => ?_
      dsimp only [Rx, R, taylorRemAtZero]
      exact ((((hg_cd μ hμ p.1 hp.1).of_le (by norm_num)).differentiableOn one_ne_zero p.2 hp.2).hasDerivWithinAt.sub
        (((by unfold taylorPolyAtZero; fun_prop : ContDiff ℝ 1 _).differentiable one_ne_zero p.2).differentiableWithinAt.hasDerivWithinAt)).derivWithin
        (hud p.2 hp.2)
    have hR_dα : ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0,
        HasDerivWithinAt (fun β => R μ β s) (Rα μ α s) (Icc (-α0) α0) α := by
      intro α hα s hs
      dsimp only [R, Rα, taylorRemAtZero, taylorPolyAtZero]
      refine (hg_dα μ hμ α hα s hs).sub ?_
      exact HasDerivWithinAt.fun_sum fun j hj =>
        ((hg0_dα μ hμ j (Finset.mem_range.mp hj) α hα).div_const _).mul_const (s ^ j)
    have hR_dx : ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0,
        HasDerivWithinAt (fun y => R μ α y) (Rx α s) (Icc (-R0) R0) s :=
      fun α hα s hs => (((hR_cd μ hμ α hα).of_le (by norm_num)).differentiableOn one_ne_zero s hs).hasDerivWithinAt
    have hRx_bd : ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0, |Rx α s| ≤ M * |s| ^ 4 := fun α hα s hs => by
      simpa only [Rx, iteratedDerivWithin_one] using hR_bd μ hμ α hα 1 (by omega) s hs
    obtain ⟨hrem_C1, _, hrem_bd⟩ := wtObsR_contDiffOn_alpha (q := 5) hlam hR0 hM hMα hα0 h4α0 (by omega)
      (hR_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun (p : ℝ × ℝ) (hp : p ∈ Icc (-α0) α0 ×ˢ Icc (-R0) R0) => ⟨hμ, hp.1, hp.2⟩))
      (hRα_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun (p : ℝ × ℝ) (hp : p ∈ Icc (-α0) α0 ×ˢ Icc (-R0) R0) => ⟨hμ, hp.1, hp.2⟩))
      hRx_cont hR_dα hR_dx
      (fun α hα s hs => by simpa only [iteratedDerivWithin_zero, Nat.sub_zero] using hR_bd μ hμ α hα 0 (by omega) s hs)
      (hRα_bd μ hμ) hRx_bd
    -- Polynomial part is `C^1` in `α`:
    set Pc : ℝ → ℝ := fun α => ∑ j ∈ range 5,
      (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α
    have hPc_d : ∀ α ∈ Icc (-α0) α0, HasDerivWithinAt Pc
        (∑ j ∈ range 5, ((iteratedDerivWithin j (gα μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α +
          (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * deriv (wtPolyC lam j) α))
        (Icc (-α0) α0) α := fun α hα =>
      HasDerivWithinAt.fun_sum fun j hj =>
        ((hg0_dα μ hμ j (Finset.mem_range.mp hj) α hα).div_const _).mul
          ((wtPolyC_contDiff lam j 1).differentiable one_ne_zero α).hasDerivAt.hasDerivWithinAt
    have hPc_C1 : ContDiffOn ℝ 1 Pc (Icc (-α0) α0) := by
      rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hudα]
      refine ⟨fun α hα => (hPc_d α hα).differentiableWithinAt, by simp, contDiffOn_zero.mpr ?_⟩
      have hdeq : EqOn (derivWithin Pc (Icc (-α0) α0))
          (fun α => ∑ j ∈ range 5, ((iteratedDerivWithin j (gα μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α +
            (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * deriv (wtPolyC lam j) α))
          (Icc (-α0) α0) := fun α hα => (hPc_d α hα).derivWithin (hudα α hα)
      refine (continuousOn_finset_sum' _ fun j hj => ?_).congr hdeq
      have h1 := ((hgα0_cont j (Finset.mem_range.mp hj)).comp (continuousOn_const.prodMk continuousOn_id)
        (fun α hα => ⟨hμ, hα⟩)).div_const (Nat.factorial j : ℝ)
      have h2 := ((hg0_cont j (Finset.mem_range.mp hj)).comp (continuousOn_const.prodMk continuousOn_id)
        (fun α hα => ⟨hμ, hα⟩)).div_const (Nat.factorial j : ℝ)
      exact (h1.mul (wtPolyC_continuous lam j).continuousOn).add
        (h2.mul ((wtPolyC_contDiff lam j ⊤).continuous_deriv (by simp)).continuousOn)
    refine ⟨hPc_C1.add hrem_C1, fun α hα => ?_⟩
    have hadd_d : derivWithin (c μ) (Icc (-α0) α0) α =
        (∑ j ∈ range 5, ((iteratedDerivWithin j (gα μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α +
          (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * deriv (wtPolyC lam j) α)) +
        derivWithin (fun β => wtObsR lam (R μ β) β) (Icc (-α0) α0) α :=
      ((hPc_d α hα).add (hrem_C1.differentiableOn one_ne_zero α hα).hasDerivWithinAt).derivWithin (hudα α hα)
    rw [hadd_d]
    have hPbd : |∑ j ∈ range 5, ((iteratedDerivWithin j (gα μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α +
        (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * deriv (wtPolyC lam j) α)| ≤
        ∑ j ∈ range 5, (Mα * Bc j + M * Bc' j) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hj5 : j ≤ 5 := by have := Finset.mem_range.mp hj; omega
      have hfac : (1 : ℝ) ≤ (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
      have hfac_abs : |(Nat.factorial j : ℝ)| = (Nat.factorial j : ℝ) :=
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))
      have h1 : |(iteratedDerivWithin j (gα μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α| ≤ Mα * Bc j := by
        rw [abs_mul, abs_div, hfac_abs]
        exact mul_le_mul ((div_le_self (abs_nonneg _) hfac).trans (hgα_bd μ hμ α hα j hj5 0 ⟨by linarith only [hR0], hR0.le⟩))
          (hBc j α hα) (abs_nonneg _) hMα
      have h2 : |(iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * deriv (wtPolyC lam j) α| ≤ M * Bc' j := by
        rw [abs_mul, abs_div, hfac_abs]
        exact mul_le_mul ((div_le_self (abs_nonneg _) hfac).trans (hg_bd μ hμ α hα j hj5 0 ⟨by linarith only [hR0], hR0.le⟩))
          (hBc' j α hα) (abs_nonneg _) hM
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    exact (abs_add_le _ _).trans (add_le_add hPbd (hrem_bd α hα))
  refine ⟨c, b, Cc, Cc', Cb, hCc_nn, hCc'_nn, hCb_nn, hb_cd, fun μ hμ => (hc_C1 μ hμ).1, hb_ode, ?_,
    fun μ hμ => (hc_C1 μ hμ).2, ?_, ?_, ?_, ?_, ?_⟩
  · -- `|c μ α| ≤ Cc`
    intro μ hμ α hα
    dsimp only [c, wtObs]
    have h1 : |∑ j ∈ range 5, (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α| ≤
        ∑ j ∈ range 5, M * Bc j := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hfac_abs : |(Nat.factorial j : ℝ)| = (Nat.factorial j : ℝ) :=
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))
      rw [abs_mul, abs_div, hfac_abs]
      have hfac : (1 : ℝ) ≤ (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
      exact mul_le_mul ((div_le_self (abs_nonneg _) hfac).trans
        (hg_bd μ hμ α hα j (by have := Finset.mem_range.mp hj; omega) 0 ⟨by linarith only [hR0], hR0.le⟩))
        (hBc j α hα) (abs_nonneg _) hM
    have h2 : |wtObsR lam (R μ α) α| ≤ M * (Real.sqrt α0) ^ 5 := by
      unfold wtObsR; split_ifs with hαpos
      · have haR : Real.sqrt α ≤ R0 := by nlinarith only [Real.sq_sqrt hαpos.le, hα.2, h4α0, Real.sqrt_nonneg α, hR0]
        have hRc : ContinuousOn (R μ α) (Icc (-Real.sqrt α) (Real.sqrt α)) :=
          (hR_cd μ hμ α hα).continuousOn.mono (Icc_subset_Icc (by linarith only [haR]) haR)
        have hm := wtMean_abs_le hlam hRc fun s hs =>
          (by simpa only [iteratedDerivWithin_zero, Nat.sub_zero] using
            hR_bd μ hμ α hα 0 (by omega) s ⟨by linarith only [hs.1, haR], by linarith only [hs.2, haR]⟩ :
            |R μ α s| ≤ M * |s| ^ 5).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) 5) hM)
        exact hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hα.2) 5) hM)
      · rw [abs_zero]; positivity
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · -- `|∂_x^i b| ≤ Cb` for `i ≤ 3`
    intro μ hμ α hα i hi x hx
    have hρ_le : max |x| (Real.sqrt |α|) ≤ ρmax :=
      max_le (le_trans (abs_le.mpr hx) (le_max_left _ _)) (le_trans (Real.sqrt_le_sqrt (abs_le.mpr hα)) (le_max_right _ _))
    set P_fn : ℝ → ℝ := fun y => ∑ j ∈ range 5,
      (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j y α
    have hP_cd : ContDiffOn ℝ 3 P_fn (Icc (-R0) R0) :=
      (ContDiff.sum fun j _ => contDiff_const.mul (wtPolyB_contDiff lam j α 3)).contDiffOn
    have hP_bd : ∀ k ≤ 3, |iteratedDerivWithin k P_fn (Icc (-R0) R0) x| ≤ ∑ j ∈ range 5, M * Bp j k := by
      intro k _
      have hcd_k : ContDiff ℝ (k : WithTop ℕ∞) P_fn :=
        ContDiff.sum fun j _ => contDiff_const.mul (wtPolyB_contDiff lam j α k)
      rw [iteratedDerivWithin_eq_iteratedDeriv hud hcd_k.contDiffAt hx]
      dsimp only [P_fn]
      rw [iteratedDeriv_fun_sum (fun j _ => (contDiff_const.mul (wtPolyB_contDiff lam j α k)).contDiffAt)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hfac_abs : |(Nat.factorial j : ℝ)| = (Nat.factorial j : ℝ) :=
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))
      rw [iteratedDeriv_const_mul_field, ← iteratedDerivWithin_eq_iteratedDeriv hud (wtPolyB_contDiff lam j α k).contDiffAt hx,
        abs_mul, abs_div, hfac_abs]
      have hfac : (1 : ℝ) ≤ (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
      exact mul_le_mul ((div_le_self (abs_nonneg _) hfac).trans
        (hg_bd μ hμ α hα j (by have := Finset.mem_range.mp hj; omega) 0 ⟨by linarith only [hR0], hR0.le⟩))
        (hBp j k α hα x hx) (abs_nonneg _) hM
    have hadd_iter : iteratedDerivWithin i (b μ α) (Icc (-R0) R0) x =
        iteratedDerivWithin i P_fn (Icc (-R0) R0) x + iteratedDerivWithin i (wtSolR lam (R μ α) α) (Icc (-R0) R0) x :=
      iteratedDerivWithin_add hx hud ((hP_cd.of_le (by exact_mod_cast hi)).contDiffWithinAt hx)
        (((hsolR3 μ hμ α hα).1.of_le (by exact_mod_cast hi)).contDiffWithinAt hx)
    rw [hadd_iter]
    have hρ_nn : 0 ≤ max |x| (Real.sqrt |α|) := le_trans (abs_nonneg x) (le_max_left _ _)
    rcases Nat.le_succ_iff.mp hi with hi2 | rfl
    · rcases Nat.le_succ_iff.mp hi2 with hi1 | rfl
      · rcases Nat.le_succ_iff.mp hi1 with hi0 | rfl
        · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi0
          have h1 := hP_bd 0 (by omega)
          have h2 : |iteratedDerivWithin 0 (wtSolR lam (R μ α) α) (Icc (-R0) R0) x| ≤ wtCd lam 5 0 * M * ρmax ^ 4 := by
            rw [iteratedDerivWithin_zero]
            exact ((hsolR1 μ hμ α hα).2.2.1 x hx).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_nn hρ_le 4) (mul_nonneg (wtCd_nonneg hlam 5 0) hM))
          exact (((abs_add_le _ _).trans (add_le_add h1 h2)).trans (le_max_left _ _)).trans (le_max_left _ _)
        · have h1 := hP_bd 1 (by omega)
          have h2 : |iteratedDerivWithin 1 (wtSolR lam (R μ α) α) (Icc (-R0) R0) x| ≤ wtCd lam 5 1 * M * ρmax ^ 3 := by
            rw [iteratedDerivWithin_one]
            exact ((hsolR1 μ hμ α hα).2.2.2 x hx).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_nn hρ_le 3) (mul_nonneg (wtCd_nonneg hlam 5 1) hM))
          exact (((abs_add_le _ _).trans (add_le_add h1 h2)).trans (le_max_right _ _)).trans (le_max_left _ _)
      · have h1 := hP_bd 2 (by omega)
        have h2 : |iteratedDerivWithin 2 (wtSolR lam (R μ α) α) (Icc (-R0) R0) x| ≤ wtCd lam 5 2 * M * ρmax ^ 2 :=
          ((hsolR3 μ hμ α hα).2.1 x hx).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_nn hρ_le 2) (mul_nonneg (wtCd_nonneg hlam 5 2) hM))
        exact (((abs_add_le _ _).trans (add_le_add h1 h2)).trans (le_max_left _ _)).trans (le_max_right _ _)
    · have h1 := hP_bd 3 le_rfl
      have h2 : |iteratedDerivWithin 3 (wtSolR lam (R μ α) α) (Icc (-R0) R0) x| ≤ wtCd lam 5 3 * M * ρmax ^ 1 :=
        ((hsolR3 μ hμ α hα).2.2 x hx).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_nn hρ_le 1) (mul_nonneg (wtCd_nonneg hlam 5 3) hM))
      exact (((abs_add_le _ _).trans (add_le_add h1 h2)).trans (le_max_right _ _)).trans (le_max_right _ _)
  · -- Joint continuity of `c`
    have hpoly : ContinuousOn (fun p : P × ℝ => ∑ j ∈ range 5,
        (iteratedDerivWithin j (g p.1 p.2) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j p.2)
        (K ×ˢ Icc (-α0) α0) :=
      continuousOn_finset_sum' _ fun j hj =>
        ((hg0_cont j (Finset.mem_range.mp hj)).div_const _).mul
          ((wtPolyC_continuous lam j).comp continuous_snd).continuousOn
    have hrem := wtObsR_continuousOn (q := 5) hlam hR0 hM h4α0 (by omega) hR_cont
      (fun μ hμ α hα s hs => by simpa only [iteratedDerivWithin_zero, Nat.sub_zero] using hR_bd μ hμ α hα 0 (by omega) s hs)
    exact hpoly.add hrem
  · -- Joint continuity of `b`
    have hpoly : ContinuousOn (fun p : P × ℝ × ℝ => ∑ j ∈ range 5,
        (iteratedDerivWithin j (g p.1 p.2.1) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j p.2.2 p.2.1)
        (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) :=
      continuousOn_finset_sum' _ fun j hj =>
        (((hg0_cont j (Finset.mem_range.mp hj)).comp (by fun_prop : Continuous fun p : P × ℝ × ℝ => (p.1, p.2.1)).continuousOn
          (fun (p : P × ℝ × ℝ) (hp : p ∈ K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) => ⟨hp.1, hp.2.1⟩)).div_const _).mul
          ((wtPolyB_continuous lam j).comp continuous_snd).continuousOn
    have hrem := wtSolR_continuousOn (q := 5) hlam hR0 hM h4α0 (by omega) hR_cont
      (fun μ hμ α hα s hs => by simpa only [iteratedDerivWithin_zero, Nat.sub_zero] using hR_bd μ hμ α hα 0 (by omega) s hs)
    exact hpoly.add hrem
  · exact fun μ _ => wtObs_zero_alpha (by omega) (g μ 0)
  · -- Uniqueness for `α ≥ 0`
    intro μ hμ α hα c' b' hb'_cont hb'_ode
    have hαI : α ∈ Icc (-α0) α0 := ⟨by linarith only [hα.1, hα0], hα.2⟩
    have hb_ode' : ∀ x ∈ Ioo (-R0) R0, x ^ 2 ≠ α →
        HasDerivAt (b μ α) ((g μ α x - c μ α - lam * x * b μ α x) / (x ^ 2 - α)) x := by
      intro x hx hne
      have hd := (((hb_cd μ hμ α hαI).of_le (by norm_num)).differentiableOn one_ne_zero x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
      refine hd.congr_deriv ?_
      have h1 := hb_ode μ hμ α hαI x ⟨hx.1.le, hx.2.le⟩
      have hsub : x ^ 2 - α ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hsub]; linarith only [h1]
    exact wt_unique_pos hlam hR0 hα.1 (by linarith only [hα.2, h4α0]) hb'_cont (hb_cd μ hμ α hαI).continuousOn hb'_ode hb_ode'

/-! ### 3. Headline 2: First-Order Transport Theorem (`thm:smo-TPC`, `eq:cha-mu2r`, `eq:cha-weberOlver`) -/

/-- **First-order parabolic-cylinder transport (`thm:smo-TPC` at `k = 1`, `eq:cha-mu2r`,
`eq:cha-weberOlver`)**: given `f₂(μ, μ₀, z)` that is `C^3` in `z ∈ [-R0, R0]` with uniform bounds
on `|∂_z^j f₂| ≤ M` (`j ≤ 3`) and jointly continuous `f₂` and `∂_z^j f₂(·, ·, 0)` (`j < 3`) for
`μ ∈ K` and `μ₀ ∈ [-μ0max, μ0max]` (`16 μ0max ≤ R0^2`), there exist a shift `ν(μ, μ₀)` (corresponding
to `μ₂`) and a bounded corrector `B̂₁(μ, μ₀, z)` solving
`(z^2 - 4 μ₀) ∂_z B̂₁ + z B̂₁ = f₂(μ, μ₀, z) + 2 ν(μ, μ₀)` on `[-R0, R0]`, with:
- `C^1` regularity in `z` and uniform bounds `|ν| ≤ Cν`, `|B̂₁| ≤ CB`, `|∂_z B̂₁| ≤ CB`;
- joint continuity of `(μ, μ₀) ↦ ν(μ, μ₀)` and `(μ, μ₀, z) ↦ B̂₁(μ, μ₀, z)`;
- uniqueness of `(ν, B̂₁)` among bounded solutions for `μ₀ ≥ 0`;
- exact value `2 ν(μ, 0) = -f₂(μ, 0, 0)`. -/
theorem wt_tpc_first_order {P : Type*} [TopologicalSpace P] {K : Set P}
    {R0 μ0max M : ℝ} (hR0 : 0 < R0) (hμ0max : 0 ≤ μ0max) (hM : 0 ≤ M)
    (h16 : 16 * μ0max ≤ R0 ^ 2) {f₂ : P → ℝ → ℝ → ℝ}
    (hf_cd : ∀ μ ∈ K, ∀ μ₀ ∈ Icc (-μ0max) μ0max, ContDiffOn ℝ 3 (f₂ μ μ₀) (Icc (-R0) R0))
    (hf_bd : ∀ μ ∈ K, ∀ μ₀ ∈ Icc (-μ0max) μ0max, ∀ j ≤ 3, ∀ z ∈ Icc (-R0) R0,
      |iteratedDerivWithin j (f₂ μ μ₀) (Icc (-R0) R0) z| ≤ M)
    (hf_cont : ContinuousOn (fun p : P × ℝ × ℝ => f₂ p.1 p.2.1 p.2.2) (K ×ˢ Icc (-μ0max) μ0max ×ˢ Icc (-R0) R0))
    (hf0_cont : ∀ j < 3, ContinuousOn (fun p : P × ℝ => iteratedDerivWithin j (f₂ p.1 p.2) (Icc (-R0) R0) 0)
      (K ×ˢ Icc (-μ0max) μ0max)) :
    ∃ (ν : P → ℝ → ℝ) (B₁ : P → ℝ → ℝ → ℝ) (Cν CB : ℝ), 0 ≤ Cν ∧ 0 ≤ CB ∧
      (∀ μ ∈ K, ∀ μ₀ ∈ Icc (-μ0max) μ0max, ContDiffOn ℝ 1 (B₁ μ μ₀) (Icc (-R0) R0)) ∧
      (∀ μ ∈ K, ∀ μ₀ ∈ Icc (-μ0max) μ0max, ∀ z ∈ Icc (-R0) R0,
        (z ^ 2 - 4 * μ₀) * derivWithin (B₁ μ μ₀) (Icc (-R0) R0) z + z * B₁ μ μ₀ z = f₂ μ μ₀ z + 2 * ν μ μ₀) ∧
      (∀ μ ∈ K, ∀ μ₀ ∈ Icc (-μ0max) μ0max, |ν μ μ₀| ≤ Cν) ∧
      (∀ μ ∈ K, ∀ μ₀ ∈ Icc (-μ0max) μ0max, ∀ i ≤ 1, ∀ z ∈ Icc (-R0) R0,
        |iteratedDerivWithin i (B₁ μ μ₀) (Icc (-R0) R0) z| ≤ CB) ∧
      ContinuousOn (fun p : P × ℝ => ν p.1 p.2) (K ×ˢ Icc (-μ0max) μ0max) ∧
      ContinuousOn (fun p : P × ℝ × ℝ => B₁ p.1 p.2.1 p.2.2) (K ×ˢ Icc (-μ0max) μ0max ×ˢ Icc (-R0) R0) ∧
      (∀ μ ∈ K, 2 * ν μ 0 = -f₂ μ 0 0) ∧
      (∀ μ ∈ K, ∀ μ₀ ∈ Icc 0 μ0max, ∀ (ν' : ℝ) (B' : ℝ → ℝ),
        ContinuousOn B' (Icc (-R0) R0) →
        (∀ z ∈ Ioo (-R0) R0, z ^ 2 ≠ 4 * μ₀ → HasDerivAt B' ((f₂ μ μ₀ z + 2 * ν' - z * B' z) / (z ^ 2 - 4 * μ₀)) z) →
        ν' = ν μ μ₀ ∧ ∀ z ∈ Icc (-R0) R0, B' z = B₁ μ μ₀ z) := by
  set α0 := 4 * μ0max
  set g : P → ℝ → ℝ → ℝ := fun μ α z => f₂ μ (α / 4) z
  have hα0 : 0 ≤ α0 := by dsimp only [α0]; linarith only [hμ0max]
  have h4α0 : 4 * α0 ≤ R0 ^ 2 := by dsimp only [α0]; linarith only [h16]
  have hmem4 : ∀ {α : ℝ}, α ∈ Icc (-α0) α0 → α / 4 ∈ Icc (-μ0max) μ0max :=
    fun hα => ⟨by dsimp only [α0] at hα; linarith only [hα.1], by dsimp only [α0] at hα; linarith only [hα.2]⟩
  obtain ⟨c, b, Cc, Cb, hCc_nn, hCb_nn, hb_cd, hb_ode, hc_bd, hb_bd, hc_cont, hb_cont, hc0, huniq⟩ :=
    wt_transport_solve_C1 (lam := 1) (R0 := R0) (α0 := α0) (M := M) le_rfl hR0 hα0 hM h4α0
      (fun μ hμ α hα => hf_cd μ hμ (α / 4) (hmem4 hα))
      (fun μ hμ α hα j hj z hz => hf_bd μ hμ (α / 4) (hmem4 hα) j hj z hz)
      (hf_cont.comp (by fun_prop : Continuous fun p : P × ℝ × ℝ => (p.1, p.2.1 / 4, p.2.2)).continuousOn
        (fun p hp => ⟨hp.1, hmem4 hp.2.1, hp.2.2⟩))
      (fun j hj => (hf0_cont j hj).comp (by fun_prop : Continuous fun p : P × ℝ => (p.1, p.2 / 4)).continuousOn
        (fun p hp => ⟨hp.1, hmem4 hp.2⟩))
  refine ⟨fun μ μ₀ => -(c μ (4 * μ₀)) / 2, fun μ μ₀ z => b μ (4 * μ₀) z, Cc / 2, Cb,
    by linarith only [hCc_nn], hCb_nn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ μ₀ hμ₀
    exact hb_cd μ hμ (4 * μ₀) ⟨by dsimp only [α0]; linarith only [hμ₀.1], by dsimp only [α0]; linarith only [hμ₀.2]⟩
  · intro μ hμ μ₀ hμ₀ z hz
    have h1 := hb_ode μ hμ (4 * μ₀) ⟨by dsimp only [α0]; linarith only [hμ₀.1], by dsimp only [α0]; linarith only [hμ₀.2]⟩ z hz
    rw [show 4 * μ₀ / 4 = μ₀ by ring] at h1
    linarith only [h1]
  · intro μ hμ μ₀ hμ₀
    have h1 := hc_bd μ hμ (4 * μ₀) ⟨by dsimp only [α0]; linarith only [hμ₀.1], by dsimp only [α0]; linarith only [hμ₀.2]⟩
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1]
  · intro μ hμ μ₀ hμ₀ i hi z hz
    exact hb_bd μ hμ (4 * μ₀) ⟨by dsimp only [α0]; linarith only [hμ₀.1], by dsimp only [α0]; linarith only [hμ₀.2]⟩ i hi z hz
  · exact ((hc_cont.comp (by fun_prop : Continuous fun p : P × ℝ => (p.1, 4 * p.2)).continuousOn
      (fun (p : P × ℝ) (hp : p ∈ K ×ˢ Icc (-μ0max) μ0max) =>
        ⟨hp.1, ⟨by dsimp only [α0]; linarith only [hp.2.1], by dsimp only [α0]; linarith only [hp.2.2]⟩⟩)).neg).div_const 2
  · exact hb_cont.comp (by fun_prop : Continuous fun p : P × ℝ × ℝ => (p.1, 4 * p.2.1, p.2.2)).continuousOn
      (fun (p : P × ℝ × ℝ) (hp : p ∈ K ×ˢ Icc (-μ0max) μ0max ×ˢ Icc (-R0) R0) =>
        ⟨hp.1, ⟨by dsimp only [α0]; linarith only [hp.2.1.1], by dsimp only [α0]; linarith only [hp.2.1.2]⟩, hp.2.2⟩)
  · intro μ hμ
    have h1 := hc0 μ hμ; norm_num at h1 ⊢; linarith only [h1]
  · intro μ hμ μ₀ hμ₀ ν' B' hB'_cont hB'_ode
    have h1 := huniq μ hμ (4 * μ₀) ⟨by linarith only [hμ₀.1], by dsimp only [α0]; linarith only [hμ₀.2]⟩ (-2 * ν') B' hB'_cont
      (fun z hz hne => (hB'_ode z hz hne).congr_deriv (by rw [show 4 * μ₀ / 4 = μ₀ by ring]; ring))
    exact ⟨by linarith only [h1.1], h1.2⟩

/-! ### 4. Axiom guards -/

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.wt_transport_solve_C1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wt_transport_solve_C1

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.wt_transport_solve_C3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wt_transport_solve_C3

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.wt_tpc_first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wt_tpc_first_order

end FormalResearch.JacobiEigenvectors.Charts
