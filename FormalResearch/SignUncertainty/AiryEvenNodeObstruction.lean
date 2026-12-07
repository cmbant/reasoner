module

public import FormalResearch.SignUncertainty.AiryNodeCovering
public import FormalResearch.SignUncertainty.AiryLaplaceMoments
public import FormalResearch.SignUncertainty.AiryExpTaylor

/-!
# Parity Obstruction and Threshold Corollaries (`ce_airy_lp_proofs.tex`, `lem:airy-even-node-obstruction`)

Source: `CFT/sign_uncertainty/paper/ce_airy_lp_proofs.tex`, **Lemma (Node-covering test and parity
obstruction)** (`lem:airy-even-node-obstruction`, lines 702–794), second and third paragraphs.

Main results:
* `airy_even_node_obstruction`: if a nonzero `H ∈ 𝒢` is nonpositive on a left ray `(-∞, v₀]` and at
  every node of `N = P Ai + Q Ai'` (`AiryPQHB P Q`), with `L_H(y) ≥ 0` for all `y > 0`, and
  `H(z) ∏_{s ∈ J} (z - s) = N(z)² R(z)` for a finite set `J` of nodes of `N`, then with
  `r = |J|`, `m = hbLevel P Q`, `d_R = deg R`, `M = r - m - d_R`:
  1. `R ≠ 0` and `m + d_R ≤ r` (`M ≥ 0`);
  2. `M` is even and `m` is odd;
  3. `L_H` (and `airyLaplace`, and `analyticOrderNatAt` of `laplaceC`) has at most `m + 2 d_R - 1`
     positive zeros counted with multiplicity.
* `airy_even_node_obstruction_exists_rep`: existence-bundled version without passing `(J, R)` in.
* `airy_even_node_not_exists`: at any even Hermite–Biehler level `m`, no such `H` exists.
* `airy_node_covering_uLP_lt`: in the node-covering test, if `r < m` or `m` is even then
  `u_LP(S) < v`.
* `airy_even_level_cover_uLP_lt`: covering the first `p - 1` nodes of an even-level rule gives
  `u_LP(S) < t_p`.
-/

@[expose] public section

open Complex Polynomial MeasureTheory Filter Topology Metric Set intervalIntegral
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.Special

/-! ### Part 1: Parity obstruction and Laplace zero-multiplicity bound -/

/-- **Parity obstruction and Laplace zero count (`lem:airy-even-node-obstruction`, second paragraph)**
for any representation `H(z) ∏_{s ∈ J} (z - s) = N(z)² R(z)` coming from `lem:hb-uniqueness`:
with `r = |J|`, `m = hbLevel P Q`, `d_R = deg R`, and `M = r - m - d_R`, we have `R ≠ 0`,
`m + d_R ≤ r` (`M ≥ 0`), `Even M`, `Odd m`, and `L_H` (as well as `airyLaplace` and `laplaceC`)
has at most `m + 2 d_R - 1` positive zeros counted with multiplicity. -/
theorem airy_even_node_obstruction {P Q : ℝ[X]} (hHB : AiryPQHB P Q)
    {H : ℂ → ℂ} (hH : InAiryClass H) (hHnz : ∃ z : ℂ, H z ≠ 0)
    {v₀ : ℝ} (hHray : ∀ u : ℝ, u ≤ v₀ → (H (u : ℂ)).re ≤ 0)
    (hHnodes : ∀ x : ℝ, airyPQN P Q (x : ℂ) = 0 → (H (x : ℂ)).re ≤ 0)
    (hHL : ∀ y : ℝ, 0 < y → 0 ≤ laplaceL (fun u => (H (u : ℂ)).re) y)
    (J : Finset ℝ) (hJz : ∀ s ∈ J, airyPQN P Q (s : ℂ) = 0)
    (R : ℝ[X]) (hHeq : ∀ z : ℂ, H z * ∏ s ∈ J, (z - (s : ℂ)) = airyPQN P Q z ^ 2 * Polynomial.aeval z R) :
    let r := J.card
    let m := hbLevel P Q
    let dR := R.natDegree
    let M := r - m - dR
    R ≠ 0 ∧
      m + dR ≤ r ∧
      Even M ∧
      Odd m ∧
      (∀ (Z : Finset ℝ), (∀ z ∈ Z, 0 < z) → ∀ (mult : ℝ → ℕ),
        (∀ z ∈ Z, ∀ k < mult z, iteratedDeriv k (laplaceL (fun u => (H (u : ℂ)).re)) z = 0) →
        ∑ z ∈ Z, mult z ≤ m + 2 * dR - 1) ∧
      (∀ (Z : Finset ℝ), (∀ z ∈ Z, 0 < z) → ∀ (mult : ℝ → ℕ),
        (∀ z ∈ Z, ∀ k < mult z, iteratedDeriv k (airyLaplace (fun u => (H (u : ℂ)).re)) z = 0) →
        ∑ z ∈ Z, mult z ≤ m + 2 * dR - 1) ∧
      (∀ (Z : Finset ℝ), (∀ z ∈ Z, 0 < z) →
        ∑ z ∈ Z, analyticOrderNatAt (laplaceC (fun u => (H (u : ℂ)).re)) (z : ℂ) ≤ m + 2 * dR - 1) := by
  classical
  dsimp only
  set r := J.card
  set m := hbLevel P Q
  set dR := R.natDegree
  set M := r - m - dR
  -- Step 1: Continuity at 0 gives `∫ H ≥ 0`; `lem:hb-uniqueness` gives `R ≠ 0` and `m + dR ≤ r`.
  have hHint : 0 ≤ ∫ u : ℝ, (H (u : ℂ)).re := integral_nonneg_of_laplaceL_pos_nonneg hH hHL
  have hRne : R ≠ 0 := by
    intro h0
    obtain ⟨z₀, hz₀⟩ := hHnz
    have hH0 : H = 0 := funext fun z => by
      refine eq_of_mul_prod_sub_eq (J := J) hH.1.continuous continuous_const (fun w => ?_) z
      have h := hHeq w
      rw [h0, map_zero, mul_zero] at h
      rw [hb_prod_sub_flip J w, Pi.zero_apply, zero_mul]
      linear_combination ((((-1 : ℝ) ^ r : ℝ) : ℂ)) * h
    exact hz₀ (by rw [hH0]; rfl)
  -- `H'(x) = 0` at every zero `x ∉ J` follows directly from `H(z) ∏(z - s) = N(z)² R(z)`.
  have hHderiv_off : ∀ x : ℝ, airyPQN P Q (x : ℂ) = 0 → x ∉ J → deriv H (x : ℂ) = 0 := by
    intro x hx hxJ
    have hprod_ne : ∏ s ∈ J, ((x : ℂ) - (s : ℂ)) ≠ 0 := at47_pr_ne_zero hxJ
    have hHx : H (x : ℂ) = 0 := by
      have h := hHeq (x : ℂ); rw [hx, zero_pow two_ne_zero, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_right hprod_ne
    have hRdiff : Differentiable ℂ (fun z : ℂ => Polynomial.aeval z R) := by
      have heq : (fun z : ℂ => Polynomial.aeval z R) = fun z : ℂ => (R.map (algebraMap ℝ ℂ)).eval z := by
        funext z; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      rw [heq]; exact Polynomial.differentiable _
    have hL : deriv (fun z => H z * at47_pr J z) (x : ℂ) =
        deriv H (x : ℂ) * at47_pr J (x : ℂ) + H (x : ℂ) * deriv (at47_pr J) (x : ℂ) :=
      ((hH.1 _).hasDerivAt.mul ((at47_pr_differentiable J _).hasDerivAt)).deriv
    have hNd := differentiable_airyPQN P Q
    have hN2d : HasDerivAt (fun z => airyPQN P Q z ^ 2) 0 (x : ℂ) := by
      have h := (hNd (x : ℂ)).hasDerivAt.pow 2
      convert h using 1; rw [hx]; ring
    have hR : deriv (fun z => airyPQN P Q z ^ 2 * Polynomial.aeval z R) (x : ℂ) = 0 := by
      have hd := (hN2d.fun_mul (hRdiff (x : ℂ)).hasDerivAt).deriv
      rw [hx] at hd; simpa using hd
    have hfn : (fun z => H z * at47_pr J z) = fun z => airyPQN P Q z ^ 2 * Polynomial.aeval z R :=
      funext hHeq
    rw [hfn, hR, hHx, zero_mul, add_zero] at hL
    exact (mul_eq_zero.mp hL.symm).resolve_right hprod_ne
  obtain ⟨-, R₁, hR₁deg, hHeq₁⟩ := (hb_finite_exception hHB J hJz H).mp
    ⟨hH, hHint, hHnodes, hHderiv_off⟩
  have hR_eq_sign : ∀ x : ℝ, R.eval x = (-1 : ℝ) ^ r * R₁.eval x := by
    have hzero_on : ∀ x : ℝ, at47_Nf P Q x ≠ 0 → R.eval x = (-1 : ℝ) ^ r * R₁.eval x := by
      intro x hNx
      have h1 := hHeq (x : ℂ)
      have h2 := hHeq₁ (x : ℂ)
      rw [hb_prod_sub_flip J (x : ℂ)] at h2
      have hcomb : airyPQN P Q (x : ℂ) ^ 2 * (Polynomial.aeval (x : ℂ) R₁ -
          (((-1 : ℝ) ^ r : ℝ) : ℂ) * Polynomial.aeval (x : ℂ) R) = 0 := by
        linear_combination -h2 + ((((-1 : ℝ) ^ r : ℝ) : ℂ)) * h1
      have hNne : airyPQN P Q (x : ℂ) ^ 2 ≠ 0 := by
        rw [airyPQN_ofReal]; exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hNx)
      have hdiff0 := (mul_eq_zero.mp hcomb).resolve_left hNne
      have hre := congrArg Complex.re hdiff0
      have hRx : Polynomial.aeval (x : ℂ) R = ((R.eval x : ℝ) : ℂ) := by
        simpa using Polynomial.aeval_algebraMap_apply ℂ x R
      have hR₁x : Polynomial.aeval (x : ℂ) R₁ = ((R₁.eval x : ℝ) : ℂ) := by
        simpa using Polynomial.aeval_algebraMap_apply ℂ x R₁
      rw [hRx, hR₁x, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re,
        Complex.zero_re] at hre
      have hε : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; simp
      linear_combination -((-1 : ℝ) ^ r) * hre - R.eval x * hε
    intro x
    have hcont : Continuous (fun u : ℝ => R.eval u - (-1 : ℝ) ^ r * R₁.eval u) :=
      (Polynomial.continuous R).sub (continuous_const.mul (Polynomial.continuous R₁))
    obtain ⟨y, -, hyN, hlim⟩ := hb_exists_approx_ne_zero hHB x
    have h0 : R.eval x - (-1 : ℝ) ^ r * R₁.eval x = 0 :=
      tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hlim)
        (tendsto_const_nhds.congr fun k => by
          change 0 = R.eval (y k) - (-1 : ℝ) ^ r * R₁.eval (y k)
          rw [hzero_on (y k) (hyN k), sub_self])
    linarith only [h0]
  have hR_poly_eq : R = Polynomial.C ((-1 : ℝ) ^ r) * R₁ :=
    Polynomial.funext fun x => by simp [hR_eq_sign x]
  have hR₁ne : R₁ ≠ 0 := fun h0 => hRne (by rw [hR_poly_eq, h0, mul_zero])
  have hm_dR_le : m + dR ≤ r := by
    have h1 : R₁.natDegree + m ≤ r := hR₁deg.resolve_left hR₁ne
    have h2 : dR ≤ R₁.natDegree := by
      rw [show dR = R.natDegree from rfl, hR_poly_eq]; exact Polynomial.natDegree_C_mul_le _ _
    omega
  have hH_real_eq : ∀ u : ℝ, (H (u : ℂ)).re * ∏ s ∈ J, (u - s) = at47_Nf P Q u ^ 2 * R.eval u :=
    airy_real_eq_of_rep hH.2.2.2 hHeq
  -- Step 2: Leading coefficient of `R` is strictly positive, hence `r - dR = m + M` is odd.
  have hlc_pos : 0 < R.leadingCoeff := airy_rep_leadingCoeff_pos hHB hH hHL hRne hHeq
  -- Deduce `Odd (r - dR)` from the left-ray sign `H(-x) ≤ 0`.
  have hodd_sub : Odd (r - dR) := by
    have hR_neg_sign : ∃ S₁ : ℝ, 1 ≤ S₁ ∧ ∀ s : ℝ, S₁ ≤ s → 0 < (-1 : ℝ) ^ dR * R.eval (-s) := by
      have hcomp_lc : (R.comp (-Polynomial.X)).leadingCoeff = (-1 : ℝ) ^ dR * R.leadingCoeff := by
        rw [Polynomial.leadingCoeff_comp (by simp : (-Polynomial.X : ℝ[X]).natDegree ≠ 0)]
        simp [dR, mul_comm]
      have heq := (Polynomial.isEquivalent_atTop_lead (R.comp (-Polynomial.X))).isLittleO.def
        (c := 1 / 2) (by norm_num)
      obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp (heq.and (Filter.eventually_ge_atTop (1 : ℝ)))
      refine ⟨max S₁ 1, le_max_right _ _, fun s hs => ?_⟩
      obtain ⟨h1, hs1⟩ := hS₁ s ((le_max_left _ _).trans hs)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.sub_apply] at h1
      have hev : (R.comp (-Polynomial.X)).eval s = R.eval (-s) := by simp
      have hdeg_c : (R.comp (-Polynomial.X)).natDegree = dR := by
        rw [Polynomial.natDegree_comp]; simp [dR]
      rw [hev, hdeg_c, hcomp_lc] at h1
      have hε : (-1 : ℝ) ^ dR * (-1 : ℝ) ^ dR = 1 := by rw [← mul_pow]; simp
      have hmul_abs : |(-1 : ℝ) ^ dR * R.eval (-s) - R.leadingCoeff * s ^ dR| ≤
          1 / 2 * (R.leadingCoeff * s ^ dR) := by
        have hrew : |(-1 : ℝ) ^ dR * R.eval (-s) - R.leadingCoeff * s ^ dR| =
            |R.eval (-s) - (-1 : ℝ) ^ dR * R.leadingCoeff * s ^ dR| := by
          have : (-1 : ℝ) ^ dR * R.eval (-s) - R.leadingCoeff * s ^ dR =
              (-1 : ℝ) ^ dR * (R.eval (-s) - (-1 : ℝ) ^ dR * R.leadingCoeff * s ^ dR) := by
            linear_combination (R.leadingCoeff * s ^ dR) * hε
          rw [this, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rw [hrew]
        refine h1.trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos hlc_pos, abs_of_pos (pow_pos (by linarith only [hs1]) dR)]
      have h2 := (abs_le.mp hmul_abs).1
      have hspos : 0 < R.leadingCoeff * s ^ dR := mul_pos hlc_pos (pow_pos (by linarith only [hs1]) dR)
      linarith only [h2, hspos]
    obtain ⟨S₁, -, hR_sgn⟩ := hR_neg_sign
    set TJ : ℝ := ∑ s ∈ J, |s|
    obtain ⟨x₁, hx₁lt, hx₁ne⟩ := at47_exists_real_ne_zero hHB (min v₀ (-(max S₁ (TJ + 1))))
    have hx₁v₀ : x₁ ≤ v₀ := (hx₁lt.trans_le (min_le_left _ _)).le
    have hx₁S₁ : S₁ ≤ -x₁ := by
      have h := hx₁lt.trans_le (min_le_right _ _)
      linarith only [h, le_max_left S₁ (TJ + 1)]
    have hx₁J : TJ + 1 ≤ -x₁ := by
      have h := hx₁lt.trans_le (min_le_right _ _)
      linarith only [h, le_max_right S₁ (TJ + 1)]
    have hD_sgn : 0 < (-1 : ℝ) ^ r * ∏ s ∈ J, (x₁ - s) := by
      have hrew : (-1 : ℝ) ^ r * ∏ s ∈ J, (x₁ - s) = ∏ s ∈ J, (s - x₁) := by
        rw [← Finset.prod_const (b := (-1 : ℝ)) (s := J), ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun s _ => by ring
      rw [hrew]
      refine Finset.prod_pos fun s hs => ?_
      have hsT : |s| ≤ TJ := Finset.single_le_sum (f := fun a => |a|) (fun _ _ => abs_nonneg _) hs
      linarith only [neg_abs_le s, hsT, hx₁J]
    have hR1 : 0 < (-1 : ℝ) ^ dR * R.eval x₁ := by
      simpa using hR_sgn (-x₁) hx₁S₁
    have hN1 : at47_Nf P Q x₁ ≠ 0 := fun h0 =>
      hx₁ne (by rw [airyPQN_ofReal]; exact Complex.ofReal_eq_zero.mpr h0)
    have hEq := hH_real_eq x₁
    have hprod_neg : (-1 : ℝ) ^ (r - dR) * (((-1 : ℝ) ^ dR * R.eval x₁) * at47_Nf P Q x₁ ^ 2) =
        (H (x₁ : ℂ)).re * ((-1 : ℝ) ^ r * ∏ s ∈ J, (x₁ - s)) := by
      have hpow : (-1 : ℝ) ^ (r - dR) * (-1 : ℝ) ^ dR = (-1 : ℝ) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : dR ≤ r)]
      calc (-1 : ℝ) ^ (r - dR) * (((-1 : ℝ) ^ dR * R.eval x₁) * at47_Nf P Q x₁ ^ 2)
          = ((-1 : ℝ) ^ (r - dR) * (-1 : ℝ) ^ dR) * (at47_Nf P Q x₁ ^ 2 * R.eval x₁) := by ring
        _ = (-1 : ℝ) ^ r * ((H (x₁ : ℂ)).re * ∏ s ∈ J, (x₁ - s)) := by rw [hpow, ← hEq]
        _ = _ := by ring
    have hrhs_le : (H (x₁ : ℂ)).re * ((-1 : ℝ) ^ r * ∏ s ∈ J, (x₁ - s)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hHray x₁ hx₁v₀) hD_sgn.le
    have hpos_fac : 0 < ((-1 : ℝ) ^ dR * R.eval x₁) * at47_Nf P Q x₁ ^ 2 :=
      mul_pos hR1 (sq_pos_of_ne_zero hN1)
    by_contra hnot_odd
    have heven : Even (r - dR) := Nat.not_odd_iff_even.mp hnot_odd
    have h1 : (-1 : ℝ) ^ (r - dR) = 1 := heven.neg_one_pow
    rw [h1, one_mul] at hprod_neg
    linarith only [hprod_neg, hrhs_le, hpos_fac]
  -- Step 3: Vanishing moments `∫ u^ℓ H(u) du = 0` for `0 ≤ ℓ ≤ M` via converse of `lem:hb-uniqueness`.
  have hmoments : ∀ ℓ ≤ M,
      Integrable (fun u : ℝ => u ^ ℓ * (H (u : ℂ)).re) ∧
      ∫ u : ℝ, u ^ ℓ * (H (u : ℂ)).re = 0 := by
    intro ℓ hℓ
    let Rℓ : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ r) * (Polynomial.X ^ ℓ * R)
    have hRℓdeg : Rℓ = 0 ∨ Rℓ.natDegree + hbLevel P Q ≤ J.card := by
      refine Or.inr ?_
      have h1 : Rℓ.natDegree ≤ (Polynomial.X ^ ℓ * R).natDegree := Polynomial.natDegree_C_mul_le _ _
      have h2 : (Polynomial.X ^ ℓ * R).natDegree ≤ ℓ + dR :=
        Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_pow])
      omega
    obtain ⟨Hℓ, ⟨hHℓd, hHℓeq, hHℓin, hHℓint, -, -⟩, -⟩ :=
      hb_finite_exception_exists hHB J hJz Rℓ hRℓdeg
    have hHℓ_eq : ∀ z : ℂ, Hℓ z = z ^ ℓ * H z := fun z =>
      eq_of_mul_prod_sub_eq hHℓd.continuous ((continuous_pow ℓ).mul hH.1.continuous) (fun w => by
        have hRℓe : Polynomial.aeval w Rℓ = (((-1 : ℝ) ^ r : ℝ) : ℂ) * (w ^ ℓ * Polynomial.aeval w R) := by
          simp [Rℓ]
        dsimp only [Pi.mul_apply]
        rw [hHℓeq w, hRℓe, hb_prod_sub_flip J w]
        linear_combination -((((-1 : ℝ) ^ r : ℝ) : ℂ) * w ^ ℓ) * hHeq w) z
    have hre_eq : (fun u : ℝ => (Hℓ (u : ℂ)).re) = fun u : ℝ => u ^ ℓ * (H (u : ℂ)).re := by
      funext u
      rw [hHℓ_eq (u : ℂ), ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    refine ⟨?_, ?_⟩
    · rw [← hre_eq]; exact hHℓin.2.1.re
    · rw [← hre_eq]; exact hHℓint
  -- Step 4: Laplace zero multiplicity bound `≤ m + 2 dR - 1`.
  obtain ⟨LR, Qpos, hLR_len, hQpos, hRfac⟩ := real_poly_factor_pos_part dR R le_rfl hlc_pos
  let L : List ℝ := J.toList ++ LR
  have hL_len : L.length ≤ r + dR := by
    simp only [L, List.length_append, Finset.length_toList]; omega
  have hL_prod_eq : ∀ u : ℝ, (L.map (fun s => u - s)).prod * (H (u : ℂ)).re =
      at47_Nf P Q u ^ 2 * Qpos.eval u * ((LR.map (fun s => u - s)).prod) ^ 2 := by
    intro u
    have hJprod : (J.toList.map (fun s => u - s)).prod = ∏ s ∈ J, (u - s) := by
      rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList J, Multiset.map_coe, Multiset.prod_coe]
    have hsplit : (L.map (fun s => u - s)).prod =
        (∏ s ∈ J, (u - s)) * (LR.map (fun s => u - s)).prod := by
      simp only [L, List.map_append, List.prod_append, hJprod]
    rw [hsplit]
    calc (∏ s ∈ J, (u - s)) * (LR.map (fun s => u - s)).prod * (H (u : ℂ)).re
        = ((H (u : ℂ)).re * ∏ s ∈ J, (u - s)) * (LR.map (fun s => u - s)).prod := by ring
      _ = (at47_Nf P Q u ^ 2 * R.eval u) * (LR.map (fun s => u - s)).prod := by rw [hH_real_eq u]
      _ = (at47_Nf P Q u ^ 2 * ((LR.map (fun s => u - s)).prod * Qpos.eval u)) *
            (LR.map (fun s => u - s)).prod := by rw [hRfac u]
      _ = _ := by ring
  have hL_nn : ∀ u : ℝ, 0 ≤ (L.map (fun s => u - s)).prod * (H (u : ℂ)).re := fun u => by
    rw [hL_prod_eq u]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hQpos u).le) (sq_nonneg _)
  have hL_pos : ∃ u₀ : ℝ, 0 < (L.map (fun s => u₀ - s)).prod * (H (u₀ : ℂ)).re := by
    obtain ⟨u₀, hu₀lt, hu₀ne⟩ := at47_exists_real_ne_zero hHB (-(∑ s ∈ LR.toFinset, |s| + 1))
    have hNu₀ : at47_Nf P Q u₀ ≠ 0 := fun h0 =>
      hu₀ne (by rw [airyPQN_ofReal]; exact Complex.ofReal_eq_zero.mpr h0)
    have hLR_ne : (LR.map (fun s => u₀ - s)).prod ≠ 0 := by
      intro h0
      obtain ⟨a, ha, ha0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
      have hsT : |a| ≤ ∑ b ∈ LR.toFinset, |b| :=
        Finset.single_le_sum (f := fun b => |b|) (fun _ _ => abs_nonneg _) (List.mem_toFinset.mpr ha)
      linarith only [sub_eq_zero.mp ha0, neg_abs_le a, hsT, hu₀lt]
    refine ⟨u₀, ?_⟩
    rw [hL_prod_eq u₀]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hNu₀) (hQpos u₀)) (sq_pos_of_ne_zero hLR_ne)
  have hlen_bound : L.length - (M + 1) ≤ m + 2 * dR - 1 := by omega
  have hzero_L := (laplace_zero_multiplicity_le_of_moments hH.to_polyLeftAiryRightBound L
    hL_nn hL_pos M (fun ℓ hℓ => (hmoments ℓ hℓ).1) (fun ℓ hℓ => (hmoments ℓ hℓ).2)).2
  have hzero_airy := airyLaplace_zero_multiplicity_le_of_moments hH.to_polyLeftAiryRightBound L
    hL_nn hL_pos M (fun ℓ hℓ => (hmoments ℓ hℓ).1) (fun ℓ hℓ => (hmoments ℓ hℓ).2)
  have hzero_C := laplaceC_zero_analyticOrder_le_of_moments hH.to_polyLeftAiryRightBound L
    hL_nn hL_pos M (fun ℓ hℓ => (hmoments ℓ hℓ).1) (fun ℓ hℓ => (hmoments ℓ hℓ).2)
  -- Step 5: Parity of `M` — suppose `Odd M`, deduce `laplaceL H y < 0` for small `y > 0`.
  have hM_even : Even M := by
    by_contra hnot_even
    have hM_odd : Odd M := Nat.not_even_iff_odd.mp hnot_even
    obtain ⟨c₀, X₀, hc₀, hX₀, hblock⟩ := hb_neg_block_integral_lower hHB
    obtain ⟨c_r, S_r, hc_r, hS_r, hpoly_lo⟩ := at47_poly_lower hRne
    set TJ : ℝ := ∑ s ∈ J, |s|
    set v₁ : ℝ := min v₀ 0
    have hv₁_v₀ : v₁ ≤ v₀ := min_le_left _ _
    have hv₁_0 : v₁ ≤ 0 := min_le_right _ _
    set X₁ : ℝ := max (max X₀ S_r) (max (TJ + 1) (-v₁ + 1))
    set c₁ : ℝ := c_r * c₀ / 3 ^ r
    have hc₁ : 0 < c₁ := by positivity
    have hH_block : ∀ X : ℝ, X₁ ≤ X →
        c₁ * X ^ (-((M : ℝ) + 1 / 2)) ≤ ∫ u in (-(2 * X))..(-X), -(H (u : ℂ)).re := by
      intro X hX
      have hXX₀ : X₀ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
      have hXSr : S_r ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
      have hXTJ : TJ + 1 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
      have hXv₁ : -v₁ + 1 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
      have hX1 : 1 ≤ X := hX₀.trans hXX₀
      have hX0 : 0 < X := by linarith only [hX1]
      have hab : -(2 * X) ≤ -X := by linarith only [hX0]
      set K : ℝ := c_r * X ^ dR / (3 * X) ^ r
      have hK_pos : 0 < K := by positivity
      have hpt : ∀ u ∈ Icc (-(2 * X)) (-X), K * at47_Nf P Q u ^ 2 ≤ -(H (u : ℂ)).re := by
        intro u hu
        have hu_neg : -u ≥ X := by linarith only [hu.2]
        have hu_2X : -u ≤ 2 * X := by linarith only [hu.1]
        have hu_v₀ : u ≤ v₀ := by linarith only [hu.2, hXv₁, hv₁_v₀]
        have hH_nonpos : (H (u : ℂ)).re ≤ 0 := hHray u hu_v₀
        have hR_lo : c_r * X ^ dR ≤ |R.eval u| := by
          have h := hpoly_lo (-u) (hXSr.trans hu_neg)
          rw [neg_neg] at h
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0.le hu_neg dR) hc_r.le).trans h
        have hD_hi : |∏ s ∈ J, (u - s)| ≤ (3 * X) ^ r := by
          rw [Finset.abs_prod]
          calc ∏ s ∈ J, |u - s| ≤ ∏ _s ∈ J, (3 * X) := by
                gcongr with s hs
                have hsT : |s| ≤ TJ := Finset.single_le_sum (f := fun a => |a|) (fun _ _ => abs_nonneg _) hs
                have htri := abs_sub u s
                have habsu : |u| = -u := abs_of_nonpos (by linarith only [hu_neg, hX0])
                linarith only [htri, habsu, hsT, hXTJ, hu_2X]
            _ = (3 * X) ^ r := by rw [Finset.prod_const]
        have hD_pos : 0 < |∏ s ∈ J, (u - s)| := by
          rw [abs_pos, Finset.prod_ne_zero_iff]
          intro s hs h0
          have hsT : |s| ≤ TJ := Finset.single_le_sum (f := fun a => |a|) (fun _ _ => abs_nonneg _) hs
          have hsu : u = s := sub_eq_zero.mp h0
          linarith only [neg_abs_le s, hsT, hXTJ, hu_neg, hsu]
        have habs_eq := congrArg abs (hH_real_eq u)
        rw [abs_mul, abs_mul, abs_of_nonpos hH_nonpos, abs_of_nonneg (sq_nonneg (at47_Nf P Q u))] at habs_eq
        have h1 : K * at47_Nf P Q u ^ 2 * |∏ s ∈ J, (u - s)| ≤
            (-(H (u : ℂ)).re) * |∏ s ∈ J, (u - s)| := by
          rw [habs_eq]
          calc K * at47_Nf P Q u ^ 2 * |∏ s ∈ J, (u - s)|
              ≤ K * at47_Nf P Q u ^ 2 * (3 * X) ^ r :=
                mul_le_mul_of_nonneg_left hD_hi (by positivity)
            _ = at47_Nf P Q u ^ 2 * (c_r * X ^ dR) := by
                dsimp [K]; field_simp [pow_ne_zero r (by linarith only [hX0] : (3 * X) ≠ 0)]
            _ ≤ at47_Nf P Q u ^ 2 * |R.eval u| :=
                mul_le_mul_of_nonneg_left hR_lo (sq_nonneg _)
        exact le_of_mul_le_mul_right h1 hD_pos
      have hcontN : Continuous (fun u : ℝ => at47_Nf P Q u ^ 2) := by
        unfold at47_Nf
        exact ((Polynomial.continuous P).mul continuous_airyAi |>.add
          ((Polynomial.continuous Q).mul continuous_airyAi')).pow 2
      have hcontH : Continuous (fun u : ℝ => -(H (u : ℂ)).re) :=
        (Complex.continuous_re.comp (hH.1.continuous.comp Complex.continuous_ofReal)).neg
      have hmono : ∫ u in (-(2 * X))..(-X), K * at47_Nf P Q u ^ 2 ≤
          ∫ u in (-(2 * X))..(-X), -(H (u : ℂ)).re :=
        intervalIntegral.integral_mono_on hab
          ((continuous_const.mul hcontN).intervalIntegrable _ _)
          (hcontH.intervalIntegrable _ _) hpt
      rw [intervalIntegral.integral_const_mul] at hmono
      have hblk := hblock X hXX₀
      have hpow_id : K * (c₀ * X ^ ((m : ℝ) - 1 / 2)) = c₁ * X ^ (-((M : ℝ) + 1 / 2)) := by
        dsimp [K, c₁]
        rw [mul_pow]
        have h1 : X ^ dR * X ^ ((m : ℝ) - 1 / 2) / X ^ r = X ^ (-((M : ℝ) + 1 / 2)) := by
          rw [← Real.rpow_natCast X dR, ← Real.rpow_natCast X r, ← Real.rpow_add hX0,
            ← Real.rpow_sub hX0]
          congr 1
          have hM_eq : (M : ℝ) + (m : ℝ) + (dR : ℝ) = (r : ℝ) := by
            have : M + m + dR = r := by omega
            exact_mod_cast this
          linarith only [hM_eq]
        calc c_r * X ^ dR / (3 ^ r * X ^ r) * (c₀ * X ^ ((m : ℝ) - 1 / 2))
            = (c_r * c₀ / 3 ^ r) * (X ^ dR * X ^ ((m : ℝ) - 1 / 2) / X ^ r) := by ring
          _ = c_r * c₀ / 3 ^ r * X ^ (-((M : ℝ) + 1 / 2)) := by rw [h1]
      rw [← hpow_id]
      exact (mul_le_mul_of_nonneg_left hblk hK_pos.le).trans hmono
    have hL_rem : ∀ y : ℝ, 0 < y →
        laplaceL (fun u => (H (u : ℂ)).re) y =
          ∫ u : ℝ, (H (u : ℂ)).re * expTaylorRem M (y * u) := by
      intro y hy
      have hi_exp : Integrable (fun u : ℝ => (H (u : ℂ)).re * Real.exp (y * u)) :=
        hH.integrable_exp_nonneg hy.le
      have hpoly_int : Integrable (fun u : ℝ =>
          (H (u : ℂ)).re * ∑ ℓ ∈ Finset.range (M + 1), (y * u) ^ ℓ / (ℓ.factorial : ℝ)) := by
        have heq : (fun u : ℝ => (H (u : ℂ)).re * ∑ ℓ ∈ Finset.range (M + 1), (y * u) ^ ℓ / (ℓ.factorial : ℝ)) =
            fun u : ℝ => ∑ ℓ ∈ Finset.range (M + 1), (y ^ ℓ / (ℓ.factorial : ℝ)) * (u ^ ℓ * (H (u : ℂ)).re) := by
          funext u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => ?_; rw [mul_pow]; ring
        rw [heq]
        exact integrable_finsetSum _ fun ℓ hℓ =>
          (hmoments ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))).1.const_mul _
      have hpoly_zero : ∫ u : ℝ, (H (u : ℂ)).re * ∑ ℓ ∈ Finset.range (M + 1), (y * u) ^ ℓ / (ℓ.factorial : ℝ) = 0 := by
        have heq : (fun u : ℝ => (H (u : ℂ)).re * ∑ ℓ ∈ Finset.range (M + 1), (y * u) ^ ℓ / (ℓ.factorial : ℝ)) =
            fun u : ℝ => ∑ ℓ ∈ Finset.range (M + 1), (y ^ ℓ / (ℓ.factorial : ℝ)) * (u ^ ℓ * (H (u : ℂ)).re) := by
          funext u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => ?_; rw [mul_pow]; ring
        rw [heq, integral_finsetSum _ fun ℓ hℓ =>
          (hmoments ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))).1.const_mul _]
        refine Finset.sum_eq_zero fun ℓ hℓ => ?_
        rw [MeasureTheory.integral_const_mul,
          (hmoments ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))).2, mul_zero]
      have hsub_eq : (fun u : ℝ => (H (u : ℂ)).re * expTaylorRem M (y * u)) =
          fun u : ℝ => (H (u : ℂ)).re * Real.exp (y * u) -
            (H (u : ℂ)).re * ∑ ℓ ∈ Finset.range (M + 1), (y * u) ^ ℓ / (ℓ.factorial : ℝ) := by
        funext u; unfold expTaylorRem; ring
      rw [hsub_eq, MeasureTheory.integral_sub hi_exp hpoly_int, hpoly_zero, sub_zero]
      rfl
    have hright_dom : IntegrableOn (fun u : ℝ =>
        |(H (u : ℂ)).re| * |u| ^ (M + 1) * Real.exp (max u 0) / ((M + 1).factorial : ℝ)) (Ioi v₁) := by
      obtain ⟨C_H, ν_H, hC_H, hHenv⟩ := hH.2.2.1
      have hcont_m : Continuous (fun u : ℝ =>
          |(H (u : ℂ)).re| * |u| ^ (M + 1) * Real.exp (max u 0) / ((M + 1).factorial : ℝ)) :=
        (((Complex.continuous_re.comp (hH.1.continuous.comp Complex.continuous_ofReal)).abs.mul
          (continuous_abs.pow (M + 1))).mul (Real.continuous_exp.comp (continuous_id.max continuous_const))).div_const _
      have h1 : IntegrableOn (fun u : ℝ =>
          |(H (u : ℂ)).re| * |u| ^ (M + 1) * Real.exp (max u 0) / ((M + 1).factorial : ℝ)) (Icc v₁ 0) :=
        hcont_m.continuousOn.integrableOn_Icc
      have h2 : IntegrableOn (fun u : ℝ =>
          |(H (u : ℂ)).re| * |u| ^ (M + 1) * Real.exp (max u 0) / ((M + 1).factorial : ℝ)) (Ioi 0) := by
        have hdom := (integrableOn_airyEnv_Ici C_H (ν_H + (M + 1 : ℕ)) 1 0 hC_H).mono_set Ioi_subset_Ici_self
        refine Integrable.mono' (hdom.div_const ((M + 1).factorial : ℝ))
          hcont_m.aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := mem_Ioi.mp hu
        have h1u : 0 < 1 + u := by linarith only [hu0]
        rw [Real.norm_of_nonneg (by positivity)]
        have hH_le : |(H (u : ℂ)).re| ≤ C_H * (1 + u) ^ ν_H * airyEnv (u : ℂ) := by
          have h := (Complex.abs_re_le_norm (H (u : ℂ))).trans (hHenv (u : ℂ))
          rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0] at h
        have hu_pow : u ^ (M + 1) ≤ (1 + u) ^ (M + 1) := pow_le_pow_left₀ hu0.le (by linarith only) _
        have hexp_add : (1 + u) ^ ν_H * (1 + u) ^ (M + 1) = (1 + u) ^ (ν_H + (M + 1 : ℕ)) := by
          rw [Real.rpow_add h1u, Real.rpow_natCast]
        rw [abs_of_pos hu0, max_eq_left hu0.le, one_mul]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        calc |(H (u : ℂ)).re| * u ^ (M + 1) * Real.exp u
            ≤ (C_H * (1 + u) ^ ν_H * airyEnv (u : ℂ)) * (1 + u) ^ (M + 1) * Real.exp u := by
              have henv0 := (airyEnv_pos (u : ℂ)).le
              gcongr
          _ = C_H * ((1 + u) ^ ν_H * (1 + u) ^ (M + 1)) * airyEnv (u : ℂ) * Real.exp u := by ring
          _ = C_H * (1 + u) ^ (ν_H + (M + 1 : ℕ)) * airyEnv (u : ℂ) * Real.exp u := by rw [hexp_add]
      have hunion : Icc v₁ 0 ∪ Ioi 0 = Ici v₁ := Icc_union_Ioi_eq_Ici hv₁_0
      exact ((h1.union h2).congr_set_ae (by rw [hunion])).mono_set Ioi_subset_Ici_self
    set C₂ : ℝ := ∫ u in Ioi v₁,
      |(H (u : ℂ)).re| * |u| ^ (M + 1) * Real.exp (max u 0) / ((M + 1).factorial : ℝ)
    have hC₂_nn : 0 ≤ C₂ := setIntegral_nonneg measurableSet_Ioi fun _ _ => by positivity
    set c_rem : ℝ := Real.exp (-2) / ((M + 1).factorial : ℝ) * c₁
    have hc_rem : 0 < c_rem := by positivity
    set y : ℝ := min (min 1 (1 / X₁)) ((c_rem / (2 * (C₂ + 1))) ^ 2)
    have hX₁_pos : 0 < X₁ := by
      have h2 : X₀ ≤ X₁ := (le_max_left _ _).trans (le_max_left _ _)
      linarith only [hX₀, h2]
    have hy_pos : 0 < y := lt_min (lt_min one_pos (one_div_pos.mpr hX₁_pos)) (by positivity)
    have hy_le1 : y ≤ 1 := (le_min_iff.mp (min_le_left _ _)).1
    have h1y_ge : X₁ ≤ 1 / y := by
      have hyX : y ≤ 1 / X₁ := (le_min_iff.mp (min_le_left _ _)).2
      rw [le_div_iff₀ hy_pos]
      have := (le_div_iff₀ hX₁_pos).mp hyX
      linarith only [this]
    have hsqrt_y : √y ≤ c_rem / (2 * (C₂ + 1)) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, min_le_right _ _⟩
    have hi_rem : Integrable (fun u : ℝ => (H (u : ℂ)).re * expTaylorRem M (y * u)) := by
      have hi_exp := hH.integrable_exp_nonneg hy_pos.le
      have hpoly_int : Integrable (fun u : ℝ =>
          (H (u : ℂ)).re * ∑ ℓ ∈ Finset.range (M + 1), (y * u) ^ ℓ / (ℓ.factorial : ℝ)) := by
        have heq : (fun u : ℝ => (H (u : ℂ)).re * ∑ ℓ ∈ Finset.range (M + 1), (y * u) ^ ℓ / (ℓ.factorial : ℝ)) =
            fun u : ℝ => ∑ ℓ ∈ Finset.range (M + 1), (y ^ ℓ / (ℓ.factorial : ℝ)) * (u ^ ℓ * (H (u : ℂ)).re) := by
          funext u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => ?_; rw [mul_pow]; ring
        rw [heq]
        exact integrable_finsetSum _ fun ℓ hℓ =>
          (hmoments ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))).1.const_mul _
      refine (hi_exp.sub hpoly_int).congr (Eventually.of_forall fun u => ?_)
      dsimp only [Pi.sub_apply]; unfold expTaylorRem; ring
    have hsp := integral_add_compl (measurableSet_Iic (a := v₁)) hi_rem
    rw [compl_Iic] at hsp
    have hleft_ub : ∫ u in Iic v₁, (H (u : ℂ)).re * expTaylorRem M (y * u) ≤
        -(c_rem * y ^ ((M : ℝ) + 1 / 2)) := by
      have hsub : Ioc (-(2 * (1 / y))) (-(1 / y)) ⊆ Iic v₁ := by
        intro u hu
        have hXv₁ : -v₁ + 1 ≤ 1 / y := ((le_max_right _ _).trans (le_max_right _ _)).trans h1y_ge
        exact mem_Iic.mpr (by linarith only [hu.2, hXv₁])
      have hneg_mono : ∫ u in Ioc (-(2 * (1 / y))) (-(1 / y)), -(H (u : ℂ)).re * expTaylorRem M (y * u) ≤
          ∫ u in Iic v₁, -(H (u : ℂ)).re * expTaylorRem M (y * u) := by
        refine setIntegral_mono_set ?_ ?_ (Eventually.of_forall hsub)
        · exact (hi_rem.neg.integrableOn (s := Iic v₁)).congr_fun
            (fun u _ => by simp only [Pi.neg_apply]; ring) measurableSet_Iic
        · exact ae_restrict_of_forall_mem measurableSet_Iic fun u hu =>
            mul_nonneg (neg_nonneg.mpr (hHray u ((mem_Iic.mp hu).trans hv₁_v₀)))
              (expTaylorRem_nonneg_of_odd hM_odd _)
      have hab : -(2 * (1 / y)) ≤ -(1 / y) := by
        have : 0 < 1 / y := one_div_pos.mpr hy_pos; linarith only [this]
      have hbox_lo : Real.exp (-2) / ((M + 1).factorial : ℝ) *
            ∫ u in (-(2 * (1 / y)))..(-(1 / y)), -(H (u : ℂ)).re ≤
          ∫ u in Ioc (-(2 * (1 / y))) (-(1 / y)), -(H (u : ℂ)).re * expTaylorRem M (y * u) := by
        rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_const_mul]
        have hcontH : Continuous (fun u : ℝ => -(H (u : ℂ)).re) :=
          (Complex.continuous_re.comp (hH.1.continuous.comp Complex.continuous_ofReal)).neg
        have hcontE : Continuous (fun u : ℝ => expTaylorRem M (y * u)) := by
          unfold expTaylorRem
          fun_prop
        refine intervalIntegral.integral_mono_on hab
          ((continuous_const.mul hcontH).intervalIntegrable _ _)
          ((hcontH.mul hcontE).intervalIntegrable _ _) fun u hu => ?_
        have ht1 : -2 ≤ y * u := by
          have h := mul_le_mul_of_nonneg_left hu.1 hy_pos.le
          have heq : y * -(2 * (1 / y)) = -2 := by field_simp [hy_pos.ne']
          linarith only [h, heq]
        have ht2 : y * u ≤ -1 := by
          have h := mul_le_mul_of_nonneg_left hu.2 hy_pos.le
          have heq : y * -(1 / y) = -1 := by field_simp [hy_pos.ne']
          linarith only [h, heq]
        have hE_lo := expTaylorRem_lower_of_odd hM_odd ht1 ht2
        have hXv₁ : -v₁ + 1 ≤ 1 / y := ((le_max_right _ _).trans (le_max_right _ _)).trans h1y_ge
        have hHnn : 0 ≤ -(H (u : ℂ)).re := neg_nonneg.mpr (hHray u (by linarith only [hu.2, hXv₁, hv₁_v₀]))
        have hmul := mul_le_mul_of_nonneg_left hE_lo hHnn
        linarith only [hmul]
      have hblk := hH_block (1 / y) h1y_ge
      have hpow_y : (1 / y) ^ (-((M : ℝ) + 1 / 2)) = y ^ ((M : ℝ) + 1 / 2) := by
        rw [one_div, Real.inv_rpow hy_pos.le, Real.rpow_neg hy_pos.le, inv_inv]
      rw [hpow_y] at hblk
      have hneg_int : ∫ u in Iic v₁, -(H (u : ℂ)).re * expTaylorRem M (y * u) =
          -(∫ u in Iic v₁, (H (u : ℂ)).re * expTaylorRem M (y * u)) := by
        simp_rw [neg_mul]; rw [MeasureTheory.integral_neg]
      have hstep := (mul_le_mul_of_nonneg_left hblk (by positivity : 0 ≤ Real.exp (-2) / ((M + 1).factorial : ℝ))).trans
        (hbox_lo.trans hneg_mono)
      have hrew : Real.exp (-2) / ((M + 1).factorial : ℝ) * (c₁ * y ^ ((M : ℝ) + 1 / 2)) =
          c_rem * y ^ ((M : ℝ) + 1 / 2) := by dsimp [c_rem]; ring
      linarith only [hstep, hrew, hneg_int]
    have hright_ub : ∫ u in Ioi v₁, (H (u : ℂ)).re * expTaylorRem M (y * u) ≤
        C₂ * y ^ (M + 1) := by
      have h1 : ∫ u in Ioi v₁, (H (u : ℂ)).re * expTaylorRem M (y * u) ≤
          ∫ u in Ioi v₁, y ^ (M + 1) *
            (|(H (u : ℂ)).re| * |u| ^ (M + 1) * Real.exp (max u 0) / ((M + 1).factorial : ℝ)) := by
        refine setIntegral_mono_on hi_rem.integrableOn (hright_dom.const_mul _) measurableSet_Ioi fun u _ => ?_
        have hE_le := expTaylorRem_le_of_odd hM_odd (y * u)
        have hE_nn := expTaylorRem_nonneg_of_odd hM_odd (y * u)
        have hmax_le : max (y * u) 0 ≤ max u 0 := by
          rcases le_or_gt 0 u with hu0 | hu0
          · rw [max_eq_left (mul_nonneg hy_pos.le hu0), max_eq_left hu0]
            exact mul_le_of_le_one_left hu0 hy_le1
          · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hy_pos.le hu0.le), max_eq_right hu0.le]
        have h2 : (H (u : ℂ)).re * expTaylorRem M (y * u) ≤
            |(H (u : ℂ)).re| * (|y * u| ^ (M + 1) * Real.exp (max u 0) / ((M + 1).factorial : ℝ)) := by
          calc (H (u : ℂ)).re * expTaylorRem M (y * u)
              ≤ |(H (u : ℂ)).re| * expTaylorRem M (y * u) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) hE_nn
            _ ≤ |(H (u : ℂ)).re| * (|y * u| ^ (M + 1) * Real.exp (max (y * u) 0) / ((M + 1).factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hE_le (abs_nonneg _)
            _ ≤ |(H (u : ℂ)).re| * (|y * u| ^ (M + 1) * Real.exp (max u 0) / ((M + 1).factorial : ℝ)) := by
                gcongr
        refine h2.trans (le_of_eq ?_)
        rw [abs_mul, abs_of_pos hy_pos, mul_pow]; ring
      rw [MeasureTheory.integral_const_mul] at h1
      linarith only [h1]
    have hy_pow_split : y ^ (M + 1) = y ^ ((M : ℝ) + 1 / 2) * √y := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast y (M + 1), ← Real.rpow_add hy_pos]
      congr 1; push_cast; ring
    have hneg_tot : -(c_rem * y ^ ((M : ℝ) + 1 / 2)) + C₂ * y ^ (M + 1) < 0 := by
      rw [hy_pow_split]
      have hy_rpow_pos : 0 < y ^ ((M : ℝ) + 1 / 2) := Real.rpow_pos_of_pos hy_pos _
      have hC_lt : C₂ * √y < c_rem := by
        have h1 : C₂ * √y ≤ C₂ * (c_rem / (2 * (C₂ + 1))) := mul_le_mul_of_nonneg_left hsqrt_y hC₂_nn
        have h2 : C₂ * (c_rem / (2 * (C₂ + 1))) < c_rem := by
          have hden : 0 < 2 * (C₂ + 1) := by linarith only [hC₂_nn]
          rw [← mul_div_assoc, div_lt_iff₀ hden]
          nlinarith only [hC₂_nn, hc_rem]
        linarith only [h1, h2]
      nlinarith only [hy_rpow_pos, hC_lt]
    have hLy_neg : laplaceL (fun u => (H (u : ℂ)).re) y < 0 := by
      rw [hL_rem y hy_pos, ← hsp]; linarith only [hleft_ub, hright_ub, hneg_tot]
    linarith only [hLy_neg, hHL y hy_pos]
  -- Step 6: Since `r - dR = m + M` is odd and `M` is even, `m` is odd.
  have hm_odd : Odd m := by
    have heq : m + M = r - dR := by omega
    obtain ⟨k, hk⟩ := hM_even
    obtain ⟨j, hj⟩ := hodd_sub
    refine ⟨j - k, ?_⟩
    omega
  exact ⟨hRne, hm_dR_le, hM_even, hm_odd,
    fun Z hZ mult hmult => (hzero_L Z hZ mult hmult).trans hlen_bound,
    fun Z hZ mult hmult => (hzero_airy Z hZ mult hmult).trans hlen_bound,
    fun Z hZ => (hzero_C Z hZ).trans hlen_bound⟩

/-- Existence-bundled form of `airy_even_node_obstruction`: under the hypotheses of the second
paragraph of `lem:airy-even-node-obstruction`, there exists a finite exceptional node set `J` and a
nonzero real polynomial `R` satisfying all parity and Laplace zero-count conclusions. -/
theorem airy_even_node_obstruction_exists_rep {P Q : ℝ[X]} (hHB : AiryPQHB P Q)
    {H : ℂ → ℂ} (hH : InAiryClass H) (hHnz : ∃ z : ℂ, H z ≠ 0)
    {v₀ : ℝ} (hHray : ∀ u : ℝ, u ≤ v₀ → (H (u : ℂ)).re ≤ 0)
    (hHnodes : ∀ x : ℝ, airyPQN P Q (x : ℂ) = 0 → (H (x : ℂ)).re ≤ 0)
    (hHL : ∀ y : ℝ, 0 < y → 0 ≤ laplaceL (fun u => (H (u : ℂ)).re) y) :
    ∃ (J : Finset ℝ) (R : ℝ[X]),
      (∀ s ∈ J, airyPQN P Q (s : ℂ) = 0) ∧
      (∀ z : ℂ, H z * ∏ s ∈ J, (z - (s : ℂ)) = airyPQN P Q z ^ 2 * Polynomial.aeval z R) ∧
      R ≠ 0 ∧
      hbLevel P Q + R.natDegree ≤ J.card ∧
      Even (J.card - hbLevel P Q - R.natDegree) ∧
      Odd (hbLevel P Q) ∧
      (∀ (Z : Finset ℝ), (∀ z ∈ Z, 0 < z) → ∀ (mult : ℝ → ℕ),
        (∀ z ∈ Z, ∀ k < mult z, iteratedDeriv k (laplaceL (fun u => (H (u : ℂ)).re)) z = 0) →
        ∑ z ∈ Z, mult z ≤ hbLevel P Q + 2 * R.natDegree - 1) := by
  classical
  have hfin := hb_zeroSet_finite_above hHB v₀
  let J : Finset ℝ := hfin.toFinset
  have hJz : ∀ s ∈ J, airyPQN P Q (s : ℂ) = 0 := by
    intro s hs
    have h1 := (Set.Finite.mem_toFinset hfin).mp hs
    rw [airyPQN_ofReal]; exact Complex.ofReal_eq_zero.mpr h1.1
  have hHint : 0 ≤ ∫ u : ℝ, (H (u : ℂ)).re := integral_nonneg_of_laplaceL_pos_nonneg hH hHL
  obtain ⟨w, hw_pos, hquad⟩ := airyPQN_positive_quadrature hHB
  obtain ⟨-, hHvan⟩ := airy_finite_exception_vanish hw_pos hquad hH hHint hHnodes
  have hHderiv : ∀ x : ℝ, airyPQN P Q (x : ℂ) = 0 → x ∉ J → deriv H (x : ℂ) = 0 := by
    intro x hx hxJ
    have hlt : x < v₀ := by
      by_contra hge
      apply hxJ
      rw [Set.Finite.mem_toFinset]
      exact ⟨by rw [airyPQN_ofReal] at hx; exact Complex.ofReal_eq_zero.mp hx, not_lt.mp hge⟩
    refine deriv_eq_zero_of_isLocalMax_zero hH.1 hH.2.2.2 (hHvan x hx) ?_
    filter_upwards [Iio_mem_nhds hlt] with u hu
    exact hHray u (le_of_lt hu)
  obtain ⟨-, R₀, -, hHeq₀⟩ := (hb_finite_exception hHB J hJz H).mp ⟨hH, hHint, hHnodes, hHderiv⟩
  let R : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ J.card) * R₀
  have hHeq : ∀ z : ℂ, H z * ∏ s ∈ J, (z - (s : ℂ)) = airyPQN P Q z ^ 2 * Polynomial.aeval z R := by
    intro z
    have hε : ((((-1 : ℝ) ^ J.card : ℝ) : ℂ)) ^ 2 = 1 := by
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h := hHeq₀ z
    rw [hb_prod_sub_flip J z] at h
    have hRe : Polynomial.aeval z R = (((-1 : ℝ) ^ J.card : ℝ) : ℂ) * Polynomial.aeval z R₀ := by
      simp [R]
    rw [hRe]
    linear_combination ((((-1 : ℝ) ^ J.card : ℝ) : ℂ)) * h - (H z * ∏ s ∈ J, (z - (s : ℂ))) * hε
  obtain ⟨hRne, hle, hMe, hmo, hzc, -, -⟩ :=
    airy_even_node_obstruction hHB hH hHnz hHray hHnodes hHL J hJz R hHeq
  exact ⟨J, R, hJz, hHeq, hRne, hle, hMe, hmo, hzc⟩

/-- **Even-level nonexistence (`lem:airy-even-node-obstruction`, third paragraph)**:
at any even Hermite–Biehler level `m = hbLevel P Q`, no nonzero `H ∈ 𝒢` can be nonpositive on a
left ray and at every node of `N` with `L_H(y) ≥ 0` for all `y > 0`. -/
theorem airy_even_node_not_exists {P Q : ℝ[X]} (hHB : AiryPQHB P Q) (heven : Even (hbLevel P Q))
    {H : ℂ → ℂ} (hH : InAiryClass H) (hHnz : ∃ z : ℂ, H z ≠ 0)
    {v₀ : ℝ} (hHray : ∀ u : ℝ, u ≤ v₀ → (H (u : ℂ)).re ≤ 0)
    (hHnodes : ∀ x : ℝ, airyPQN P Q (x : ℂ) = 0 → (H (x : ℂ)).re ≤ 0)
    (hHL : ∀ y : ℝ, 0 < y → 0 ≤ laplaceL (fun u => (H (u : ℂ)).re) y) : False := by
  obtain ⟨-, -, -, -, -, -, -, hodd, -⟩ :=
    airy_even_node_obstruction_exists_rep hHB hH hHnz hHray hHnodes hHL
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-! ### Part 2: Paragraph 3 — Threshold corollaries for `u_LP(S)` -/

/-- **Node-covering strict upper bound (`lem:airy-even-node-obstruction`, third paragraph)**:
if `S` contains all nodes strictly above `v` and `r = #{n | v ≤ t n}` satisfies `r < m` or `m` is
even, then `u_LP(S) < v`. -/
theorem airy_node_covering_uLP_lt {P Q : ℝ[X]} (hHB : AiryPQHB P Q) {t : ℕ → ℝ}
    (ht : IsHbZeroEnum P Q t) {S : Set ℝ} {v : ℝ}
    (hcover : ∀ n : ℕ, v < t n → t n ∈ S)
    {r : ℕ} (hr : ∀ n : ℕ, v ≤ t n ↔ n < r)
    (hcond : r < hbLevel P Q ∨ Even (hbLevel P Q)) :
    airyULP S < (v : EReal) := by
  refine airyULP_lt_of_no_witness_ge S v fun v' hv' ⟨H, hHw⟩ => ?_
  have hcover' : ∀ n : ℕ, v' < t n → t n ∈ S := fun n hn => hcover n (hv'.trans_lt hn)
  obtain ⟨r', hr'⟩ := exists_hbNodesGeCount hHB ht v'
  have hr'_le : r' ≤ r := by
    by_contra hgt
    have hmem : r < r' := by omega
    have hv'_le : v' ≤ t r := (hr' r).mpr hmem
    have hv_le : v ≤ t r := hv'.trans hv'_le
    exact (lt_irrefl r) ((hr r).mp hv_le)
  obtain ⟨-, R, -, hRdeg, -, -, -, hHL⟩ := (airy_node_covering_iff hHB ht hcover' hr' H).mp hHw
  rcases hcond with hlt | heven
  · omega
  · have hHnodes : ∀ x : ℝ, airyPQN P Q (x : ℂ) = 0 → (H (x : ℂ)).re ≤ 0 := by
      intro x hx
      obtain ⟨n, rfl⟩ := (ht.2 x).mp (by rw [airyPQN_ofReal] at hx; exact Complex.ofReal_eq_zero.mp hx)
      rcases lt_or_ge v' (t n) with hgt | hle
      · exact hHw.2.2.1 (t n) (hcover' n hgt)
      · exact hHw.2.2.2.1 (t n) hle
    exact airy_even_node_not_exists hHB heven hHw.1 hHw.2.1 hHw.2.2.2.1 hHnodes hHL

/-- **Even-level covering corollary (`lem:airy-even-node-obstruction`, last sentence)**:
covering the first `p - 1` nodes (`t_1, …, t_{p-1}`, i.e. `t 0, …, t (p - 2)`) of an even-level
Hermite–Biehler rule gives `u_LP(S) < t_p` (`t (p - 1)`). -/
theorem airy_even_level_cover_uLP_lt {P Q : ℝ[X]} (hHB : AiryPQHB P Q) (heven : Even (hbLevel P Q))
    {t : ℕ → ℝ} (ht : IsHbZeroEnum P Q t) {S : Set ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hcover : ∀ j : ℕ, j < p - 1 → t j ∈ S) :
    airyULP S < (t (p - 1) : EReal) := by
  have hcov : ∀ n : ℕ, t (p - 1) < t n → t n ∈ S := fun n hn => by
    have hlt : n < p - 1 := by
      by_contra hge
      exact (not_lt.mpr (ht.1.antitone (by omega : p - 1 ≤ n))) hn
    exact hcover n hlt
  have hr : ∀ n : ℕ, t (p - 1) ≤ t n ↔ n < p := fun n => by
    constructor
    · intro hle
      by_contra hge
      have hlt : t n < t (p - 1) := ht.1 (by omega : p - 1 < n)
      linarith only [hle, hlt]
    · intro hlt
      exact ht.1.antitone (by omega : n ≤ p - 1)
  exact airy_node_covering_uLP_lt hHB ht hcov hr (Or.inr heven)

/-- info: 'FormalResearch.SignUncertainty.airy_even_node_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.airy_even_node_obstruction

/-- info: 'FormalResearch.SignUncertainty.airy_even_node_obstruction_exists_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.airy_even_node_obstruction_exists_rep

/-- info: 'FormalResearch.SignUncertainty.airy_even_node_not_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.airy_even_node_not_exists

/-- info: 'FormalResearch.SignUncertainty.airy_node_covering_uLP_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.airy_node_covering_uLP_lt

/-- info: 'FormalResearch.SignUncertainty.airy_even_level_cover_uLP_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.airy_even_level_cover_uLP_lt

end FormalResearch.SignUncertainty
