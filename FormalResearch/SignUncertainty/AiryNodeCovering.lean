module

public import FormalResearch.SignUncertainty.HermiteBiehlerGeneral
public import FormalResearch.SignUncertainty.AiryLPAttainment
public import FormalResearch.SignUncertainty.HbZeroEnum

/-!
# Node-Covering Test for Hermite–Biehler Rules (`ce_airy_lp_proofs.tex`, `lem:airy-even-node-obstruction`)

Source: `CFT/sign_uncertainty/paper/ce_airy_lp_proofs.tex`, **Lemma (Node-covering test and parity
obstruction)** (`lem:airy-even-node-obstruction`, lines 702–794), first paragraph and `r = m`
rigidity, together with the negative-axis dyadic block lower bound for arbitrary `AiryPQHB P Q`.

Main results:
* `hb_neg_block_integral_lower`: negative-axis dyadic block integral lower bound for `N²` for all
  `AiryPQHB P Q` (including both `Q ≠ 0` and `Q = 0`).
* `airy_node_covering_iff`: if `S` contains all nodes strictly above `v` and `r = #{n | v ≤ t n}`,
  then weak witnesses at `v` are precisely the nonzero entire functions `H = N² R / ∏_{j<r}(u - t_j)`
  with `deg R + m ≤ r`, `(-1)^r R ≤ 0` on `(-∞, v]`, `R(s) D_r(s) ≤ 0` on `S` off nodes, and
  `L_H(y) ≥ 0` for `y > 0`.
* `airy_node_covering_zero_mass_and_nodes`: every weak witness has zero mass and vanishes at every
  node, so no strict-site witness exists if `S` contains any node.
* `airy_node_covering_eq_m`: when `r = m`, every weak witness at `v` is a positive multiple of
  `-G_N`.
-/

@[expose] public section

open Complex Polynomial MeasureTheory Filter Topology Metric Set intervalIntegral
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.Special

/-! ### Part 1: Shared algebraic, density, and dyadic-block helpers -/

/-- Sign flip for finite products `∏_{s ∈ J} (s - z) = (-1)^{|J|} ∏_{s ∈ J} (z - s)`. -/
lemma hb_prod_sub_flip (J : Finset ℝ) (z : ℂ) :
    ∏ s ∈ J, ((s : ℂ) - z) = (((-1 : ℝ) ^ J.card : ℝ) : ℂ) * ∏ s ∈ J, (z - (s : ℂ)) := by
  push_cast
  rw [← Finset.prod_const (b := (-1 : ℂ)) (s := J), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => by ring

/-- Sign flip for finite range products `∏_{j < r} (t j - z) = (-1)^r ∏_{j < r} (z - t j)`. -/
lemma hb_range_prod_sub_flip (t : ℕ → ℝ) (r : ℕ) (z : ℂ) :
    ∏ j ∈ Finset.range r, ((t j : ℂ) - z) =
      (((-1 : ℝ) ^ r : ℝ) : ℂ) * ∏ j ∈ Finset.range r, (z - (t j : ℂ)) := by
  push_cast
  have h1 : (-1 : ℂ) ^ r = ∏ _j ∈ Finset.range r, (-1 : ℂ) := by simp
  rw [h1, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by ring

/-- Real-axis restriction of `H(z) ∏_{s ∈ J} (z - s) = N(z)² R(z)`. -/
lemma airy_real_eq_of_rep {P Q : ℝ[X]} {H : ℂ → ℂ} (hReal : ∀ u : ℝ, (H (u : ℂ)).im = 0)
    {J : Finset ℝ} {R : ℝ[X]}
    (hHeq : ∀ z : ℂ, H z * ∏ s ∈ J, (z - (s : ℂ)) = airyPQN P Q z ^ 2 * Polynomial.aeval z R)
    (u : ℝ) :
    (H (u : ℂ)).re * ∏ s ∈ J, (u - s) = at47_Nf P Q u ^ 2 * R.eval u := by
  have hEq := congrArg Complex.re (hHeq (u : ℂ))
  have hHu : H (u : ℂ) = (((H (u : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (hReal u)
  have hPr : ∏ s ∈ J, ((u : ℂ) - (s : ℂ)) = ((∏ s ∈ J, (u - s) : ℝ) : ℂ) := by push_cast; rfl
  have hRu : Polynomial.aeval (u : ℂ) R = ((R.eval u : ℝ) : ℂ) := by
    simpa using Polynomial.aeval_algebraMap_apply ℂ u R
  rw [hHu, hPr, airyPQN_ofReal, hRu, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at hEq
  exact hEq

/-- Every real point `u` can be approached strictly from below by points where `N(x) ≠ 0`. -/
lemma hb_exists_approx_ne_zero {P Q : ℝ[X]} (hHB : AiryPQHB P Q) (u : ℝ) :
    ∃ x : ℕ → ℝ, (∀ k : ℕ, x k < u) ∧ (∀ k : ℕ, at47_Nf P Q (x k) ≠ 0) ∧
      Tendsto x atTop (𝓝 u) := by
  have happrox : ∀ k : ℕ, ∃ x : ℝ, u - 1 / ((k : ℝ) + 1) < x ∧ x < u ∧ at47_Nf P Q x ≠ 0 := by
    intro k
    have hlt : u - 1 / ((k : ℝ) + 1) < u := by
      linarith only [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    by_contra hall
    push Not at hall
    have hfin := airyPQ_zeros_finite hHB (|u| + 2)
    have hsub : (fun x : ℝ => (x : ℂ)) '' Ioo (u - 1 / ((k : ℝ) + 1)) u ⊆
        {z : ℂ | airyPQN P Q z = 0 ∧ ‖z‖ ≤ |u| + 2} := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨by rw [airyPQN_ofReal]; exact Complex.ofReal_eq_zero.mpr (hall x hx.1 hx.2), ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      constructor <;> linarith only [hx.1, hx.2, hk1, neg_abs_le u, le_abs_self u]
    exact ((Set.Ioo_infinite hlt).image Complex.ofReal_injective.injOn) (hfin.subset hsub)
  choose x hx1 hx2 hxN using happrox
  have hlo : Tendsto (fun k : ℕ => u - 1 / ((k : ℝ) + 1)) atTop (𝓝 u) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := u)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨x, hx2, hxN,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun k => (hx1 k).le) (fun k => (hx2 k).le)⟩

/-- For a strictly decreasing zero enumeration `t` of a Hermite–Biehler pair `(P, Q)` and any
threshold `v : ℝ`, the nodes `≥ v` form an initial segment `{0, …, r - 1}`. -/
lemma exists_hbNodesGeCount {P Q : ℝ[X]} (hHB : AiryPQHB P Q) {t : ℕ → ℝ}
    (ht : IsHbZeroEnum P Q t) (v : ℝ) :
    ∃ r : ℕ, ∀ n : ℕ, v ≤ t n ↔ n < r := by
  classical
  have hex : ∃ k : ℕ, t k < v := by
    by_contra hall
    push Not at hall
    have hfin := hb_zeroSet_finite_above hHB v
    have hinf : (Set.range t).Infinite := Set.infinite_range_of_injective ht.1.injective
    refine hinf (hfin.subset ?_)
    rintro x ⟨n, rfl⟩
    exact ⟨(ht.2 (t n)).2 ⟨n, rfl⟩, hall n⟩
  let r : ℕ := Nat.find hex
  have hr_lt : t r < v := Nat.find_spec hex
  refine ⟨r, fun n => ⟨fun hge => ?_, fun hlt => ?_⟩⟩
  · by_contra hge_r
    have hle : t n ≤ t r := ht.1.antitone (by omega)
    linarith only [hge, hle, hr_lt]
  · exact not_lt.mp (Nat.find_min hex hlt)

/-- Negative-axis dyadic block lower bound for `N²` for EVERY Hermite–Biehler pair `(P, Q)`
(both `Q ≠ 0` via `at47_block_integral` and `Q = 0` via `at47_ker_neg_lower`). -/
lemma hb_neg_block_integral_lower {P Q : ℝ[X]} (hHB : AiryPQHB P Q) :
    ∃ c₀ X₀ : ℝ, 0 < c₀ ∧ 1 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        c₀ * X ^ ((hbLevel P Q : ℝ) - 1 / 2) ≤ ∫ x in (-(2 * X))..(-X), at47_Nf P Q x ^ 2 := by
  by_cases hQ : Q = 0
  · obtain ⟨c, hc, rfl⟩ := hb_eq_C_of_Q_eq_zero hHB hQ
    have hm1 : hbLevel (Polynomial.C c) Q = 1 := hbLevel_eq_one_of_Q_eq_zero hHB hQ
    subst hQ
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    refine ⟨c ^ 2 / (16 * π), max 4 ((152 * π) ^ 2 + 1), by positivity,
      le_trans (by norm_num) (le_max_left _ _), fun X hX => ?_⟩
    have hX4 : 4 ≤ X := (le_max_left _ _).trans hX
    have hXbig : (152 * π) ^ 2 + 1 ≤ X := (le_max_right _ _).trans hX
    have hX0 : 0 < X := by linarith only [hX4]
    have hab : -(2 * X) ≤ -X := by linarith only [hX0]
    have hN_eq : ∀ x : ℝ, at47_Nf (Polynomial.C c) 0 x ^ 2 = c ^ 2 * airyAi x ^ 2 := fun x => by
      simp [at47_Nf]; ring
    simp_rw [hN_eq, intervalIntegral.integral_const_mul]
    -- Use `2 (-x) Ai(x)² = K(x, x) - (Ai · Ai')'(x)` on `[-2X, -X]`.
    have hident : ∀ x : ℝ, 2 * (-x) * airyAi x ^ 2 =
        airyKer x x - (airyAi' x ^ 2 + x * airyAi x ^ 2) := fun x => by
      rw [airyKer_self]; ring
    have hderiv : ∀ x ∈ Set.uIcc (-(2 * X)) (-X),
        HasDerivAt (fun u : ℝ => airyAi u * airyAi' u) (airyAi' x ^ 2 + x * airyAi x ^ 2) x := by
      intro x _
      exact ((hasDerivAt_airyAi x).mul (hasDerivAt_airyAi' x)).congr_deriv (by ring)
    have hcontA2 : Continuous (fun x : ℝ => airyAi x ^ 2) := continuous_airyAi.pow 2
    have hcontK : Continuous (fun x : ℝ => airyKer x x) := by
      have heq : (fun x : ℝ => airyKer x x) = fun x => airyAi' x ^ 2 - x * airyAi x ^ 2 :=
        funext fun x => airyKer_self x
      rw [heq]; exact (continuous_airyAi'.pow 2).sub (continuous_id.mul (continuous_airyAi.pow 2))
    have hcontD : Continuous (fun x : ℝ => airyAi' x ^ 2 + x * airyAi x ^ 2) :=
      (continuous_airyAi'.pow 2).add (continuous_id.mul (continuous_airyAi.pow 2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcontD.intervalIntegrable _ _)
    have hAB_bound : ∀ s : ℝ, 1 ≤ s → |airyAi (-s) * airyAi' (-s)| ≤ 19 := by
      intro s hs1
      obtain ⟨hA, hB⟩ := at47_neg_bounds hs1
      have hsr : 0 < √s := Real.sqrt_pos.mpr (by linarith only [hs1])
      have h1 : √s * (airyAi (-s) ^ 2 * airyAi' (-s) ^ 2) ≤ √s * 342 := by
        calc √s * (airyAi (-s) ^ 2 * airyAi' (-s) ^ 2)
            = (√s * airyAi (-s) ^ 2) * airyAi' (-s) ^ 2 := by ring
          _ ≤ 9 * airyAi' (-s) ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
          _ ≤ 9 * (38 * √s) := mul_le_mul_of_nonneg_left hB (by norm_num)
          _ = √s * 342 := by ring
      have h2 : (airyAi (-s) * airyAi' (-s)) ^ 2 ≤ 19 ^ 2 := by
        rw [mul_pow]
        have h342 := le_of_mul_le_mul_left h1 hsr
        linarith only [h342]
      exact abs_le.mpr (abs_le_of_sq_le_sq' h2 (by norm_num))
    have hAB1 := hAB_bound X (by linarith only [hX4])
    have hAB2 := hAB_bound (2 * X) (by linarith only [hX4])
    have hK_lo : X * (√X / (2 * π)) ≤ ∫ x in (-(2 * X))..(-X), airyKer x x := by
      have h1 : ∫ x in (-(2 * X))..(-X), √X / (2 * π) ≤ ∫ x in (-(2 * X))..(-X), airyKer x x :=
        intervalIntegral.integral_mono_on hab intervalIntegrable_const (hcontK.intervalIntegrable _ _)
          fun x hx => by
            have hs : X ≤ -x := by linarith only [hx.2]
            have hK := at47_ker_neg_lower (s := -x) (by linarith only [hX4, hs])
            rw [neg_neg] at hK
            exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hs) (by positivity)).trans hK
      have hconst : ∫ _x in (-(2 * X))..(-X), √X / (2 * π) = X * (√X / (2 * π)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      linarith only [h1, hconst]
    have hmono_x : ∫ x in (-(2 * X))..(-X), 2 * (-x) * airyAi x ^ 2 ≤
        4 * X * ∫ x in (-(2 * X))..(-X), airyAi x ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab
        (((continuous_const.mul continuous_neg).mul hcontA2).intervalIntegrable _ _)
        ((continuous_const.mul hcontA2).intervalIntegrable _ _) fun x hx => ?_
      have hx2 : 2 * (-x) ≤ 4 * X := by linarith only [hx.1]
      exact mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
    have hsplit : ∫ x in (-(2 * X))..(-X), 2 * (-x) * airyAi x ^ 2 =
        (∫ x in (-(2 * X))..(-X), airyKer x x) -
          (airyAi (-X) * airyAi' (-X) - airyAi (-(2 * X)) * airyAi' (-(2 * X))) := by
      simp_rw [hident]
      rw [intervalIntegral.integral_sub (hcontK.intervalIntegrable _ _) (hcontD.intervalIntegrable _ _),
        hftc]
    have hdiff_le : airyAi (-X) * airyAi' (-X) - airyAi (-(2 * X)) * airyAi' (-(2 * X)) ≤ 38 := by
      have h1 := (abs_le.mp hAB1).2
      have h2 := (abs_le.mp hAB2).1
      linarith only [h1, h2]
    have hsqrt_big : 152 * π ≤ √X :=
      Real.le_sqrt_of_sq_le (by linarith only [hXbig])
    have h38 : 38 ≤ X * (√X / (4 * π)) := by
      have hpi := Real.pi_pos
      have h1 : 38 * (4 * π) ≤ X * √X := by nlinarith only [hX4, hsqrt_big, hpi]
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith only [h1]
    have hAi_lo : √X / (16 * π) ≤ ∫ x in (-(2 * X))..(-X), airyAi x ^ 2 := by
      have h4X : 0 < 4 * X := by linarith only [hX0]
      have hcomb : X * (√X / (4 * π)) ≤ 4 * X * ∫ x in (-(2 * X))..(-X), airyAi x ^ 2 := by
        have hhalf : X * (√X / (2 * π)) - X * (√X / (4 * π)) = X * (√X / (4 * π)) := by ring
        linarith only [hmono_x, hsplit, hK_lo, hdiff_le, h38, hhalf]
      have hrew : X * (√X / (4 * π)) = (4 * X) * (√X / (16 * π)) := by ring
      rw [hrew] at hcomb
      exact le_of_mul_le_mul_left hcomb h4X
    have hexp : X ^ ((hbLevel (Polynomial.C c) 0 : ℝ) - 1 / 2) = √X := by
      rw [hm1, Real.sqrt_eq_rpow]; norm_num
    rw [hexp]
    have hmul := mul_le_mul_of_nonneg_left hAi_lo hc2.le
    have hassoc : c ^ 2 / (16 * π) * √X = c ^ 2 * (√X / (16 * π)) := by ring
    linarith only [hmul, hassoc]
  · obtain ⟨c, R1, hc, hR1, hblock⟩ := at47_block_integral P Q hQ
    refine ⟨c, R1, hc, hR1, fun X hX => ?_⟩
    have hX0 : 0 < X := by linarith only [hR1, hX]
    have hm : hbLevel P Q = at47_e P Q + 2 := (hbLevel_eq_at47_m P Q hQ).trans (at47_m_eq P Q)
    have hexp : X ^ ((hbLevel P Q : ℝ) - 1 / 2) = X ^ (at47_e P Q + 1) * √X := by
      rw [hm, Real.sqrt_eq_rpow, ← Real.rpow_natCast X (at47_e P Q + 1), ← Real.rpow_add hX0]
      congr 1; push_cast; ring
    rw [hexp]
    exact hblock X hX

/-! ### Part 2: Paragraph 1 — Node-covering test (`lem:airy-even-node-obstruction`) -/

/-- **Node-covering test (`lem:airy-even-node-obstruction`, first paragraph)**:
if `S` contains all nodes of `N = P Ai + Q Ai'` strictly above `v`, and `r = #{n | v ≤ t n}`
(`hr : ∀ n, v ≤ t n ↔ n < r`), then `H` is a weak witness at `v` iff `H` is nonzero entire and
`H(z) ∏_{j < r} (z - t j) = N(z)² R(z)` for a nonzero real polynomial `R` with `deg R + m ≤ r`,
`(-1)^r R ≤ 0` on `(-∞, v]`, `R(s) ∏_{j < r} (s - t j) ≤ 0` for `s ∈ S` with `N(s) ≠ 0`, and
`L_H(y) ≥ 0` for all `y > 0`. -/
theorem airy_node_covering_iff {P Q : ℝ[X]} (hHB : AiryPQHB P Q) {t : ℕ → ℝ}
    (ht : IsHbZeroEnum P Q t) {S : Set ℝ} {v : ℝ}
    (hcover : ∀ n : ℕ, v < t n → t n ∈ S)
    {r : ℕ} (hr : ∀ n : ℕ, v ≤ t n ↔ n < r) (H : ℂ → ℂ) :
    IsAiryWeakWitness S v H ↔
      (Differentiable ℂ H ∧
        ∃ R : ℝ[X], R ≠ 0 ∧ R.natDegree + hbLevel P Q ≤ r ∧
          (∀ z : ℂ, H z * ∏ j ∈ Finset.range r, (z - (t j : ℂ)) =
            airyPQN P Q z ^ 2 * Polynomial.aeval z R) ∧
          (∀ u : ℝ, u ≤ v → (-1 : ℝ) ^ r * R.eval u ≤ 0) ∧
          (∀ s ∈ S, at47_Nf P Q s ≠ 0 → R.eval s * ∏ j ∈ Finset.range r, (s - t j) ≤ 0) ∧
          (∀ y : ℝ, 0 < y → 0 ≤ laplaceL (fun u => (H (u : ℂ)).re) y)) := by
  classical
  let J : Finset ℝ := (Finset.range r).image t
  have hJ_card : J.card = r := by
    rw [Finset.card_image_of_injective _ ht.1.injective, Finset.card_range]
  have hJ_mem : ∀ x : ℝ, x ∈ J ↔ ∃ j < r, t j = x := by
    intro x; simp [J]
  have hJ_z : ∀ x ∈ J, airyPQN P Q (x : ℂ) = 0 := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := (hJ_mem x).mp hx
    rw [airyPQN_ofReal]
    exact Complex.ofReal_eq_zero.mpr ((ht.2 (t j)).mpr ⟨j, rfl⟩)
  have hprod_c : ∀ z : ℂ, ∏ s ∈ J, ((s : ℂ) - z) =
      (((-1 : ℝ) ^ r : ℝ) : ℂ) * ∏ j ∈ Finset.range r, (z - (t j : ℂ)) := fun z => by
    rw [Finset.prod_image (fun a _ b _ h => ht.1.injective h)]
    exact hb_range_prod_sub_flip t r z
  have hprod_J_r : ∀ u : ℝ, ∏ s ∈ J, (u - s) = ∏ j ∈ Finset.range r, (u - t j) := fun u =>
    Finset.prod_image (fun a _ b _ h => ht.1.injective h)
  have hprod_r : ∀ u : ℝ, ∏ s ∈ J, (s - u) = (-1 : ℝ) ^ r * ∏ j ∈ Finset.range r, (u - t j) := by
    intro u
    rw [Finset.prod_image (fun a _ b _ h => ht.1.injective h)]
    have h1 : (-1 : ℝ) ^ r = ∏ _j ∈ Finset.range r, (-1 : ℝ) := by simp
    rw [h1, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  have hDr_sign_lt : ∀ u : ℝ, u < v → 0 < (-1 : ℝ) ^ r * ∏ j ∈ Finset.range r, (u - t j) := by
    intro u hu
    rw [← hprod_r u]
    refine Finset.prod_pos fun s hs => ?_
    obtain ⟨j, hj, rfl⟩ := (hJ_mem s).mp hs
    exact sub_pos.mpr (hu.trans_le ((hr j).mpr hj))
  constructor
  · rintro ⟨hH, hHnz, hHS, hHray, hHL⟩
    have hHint : 0 ≤ ∫ u : ℝ, (H (u : ℂ)).re := by
      have h0 := hHL 0 le_rfl
      unfold airyLaplace at h0
      simpa using nonneg_of_mul_nonneg_right h0 (Real.exp_pos _)
    have hHnodes : ∀ x : ℝ, airyPQN P Q (x : ℂ) = 0 → (H (x : ℂ)).re ≤ 0 := by
      intro x hx
      have hx_r : at47_Nf P Q x = 0 := by
        rw [airyPQN_ofReal] at hx; exact Complex.ofReal_eq_zero.mp hx
      obtain ⟨n, rfl⟩ := (ht.2 x).mp hx_r
      rcases lt_or_ge v (t n) with hgt | hle
      · exact hHS (t n) (hcover n hgt)
      · exact hHray (t n) hle
    obtain ⟨w, hw_pos, hquad⟩ := airyPQN_positive_quadrature hHB
    obtain ⟨-, hHvan⟩ := airy_finite_exception_vanish hw_pos hquad hH hHint hHnodes
    have hHderiv : ∀ x : ℝ, airyPQN P Q (x : ℂ) = 0 → x ∉ J → deriv H (x : ℂ) = 0 := by
      intro x hx hxJ
      have hx_r : at47_Nf P Q x = 0 := by
        rw [airyPQN_ofReal] at hx; exact Complex.ofReal_eq_zero.mp hx
      obtain ⟨n, rfl⟩ := (ht.2 x).mp hx_r
      have hlt : t n < v := by
        by_contra hge
        exact hxJ ((hJ_mem (t n)).mpr ⟨n, (hr n).mp (not_lt.mp hge), rfl⟩)
      refine deriv_eq_zero_of_isLocalMax_zero hH.1 hH.2.2.2 (hHvan (t n) hx) ?_
      filter_upwards [Iio_mem_nhds hlt] with u hu
      exact hHray u (le_of_lt hu)
    obtain ⟨hHd, R₀, hdeg₀, hHeq₀⟩ := (hb_finite_exception hHB J hJ_z H).mp
      ⟨hH, hHint, hHnodes, hHderiv⟩
    let R : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ r) * R₀
    have hHeq : ∀ z : ℂ, H z * ∏ j ∈ Finset.range r, (z - (t j : ℂ)) =
        airyPQN P Q z ^ 2 * Polynomial.aeval z R := by
      intro z
      have h := hHeq₀ z
      rw [hprod_c z] at h
      have hε : ((((-1 : ℝ) ^ r : ℝ) : ℂ)) ^ 2 = 1 := by
        push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hRe : Polynomial.aeval z R = (((-1 : ℝ) ^ r : ℝ) : ℂ) * Polynomial.aeval z R₀ := by
        simp [R]
      rw [hRe]
      linear_combination ((((-1 : ℝ) ^ r : ℝ) : ℂ)) * h -
        (H z * ∏ j ∈ Finset.range r, (z - (t j : ℂ))) * hε
    have hHeq_J : ∀ z : ℂ, H z * ∏ s ∈ J, (z - (s : ℂ)) = airyPQN P Q z ^ 2 * Polynomial.aeval z R :=
      fun z => by rw [Finset.prod_image (fun a _ b _ h => ht.1.injective h)]; exact hHeq z
    have hRne : R ≠ 0 := by
      intro h0
      obtain ⟨z₀, hz₀⟩ := hHnz
      have hH0 : H = 0 := funext fun z => by
        refine eq_of_mul_prod_sub_eq (J := J) hHd.continuous continuous_const (fun w => ?_) z
        have h := hHeq w
        rw [h0, map_zero, mul_zero] at h
        rw [hprod_c w, Pi.zero_apply, zero_mul]
        linear_combination ((((-1 : ℝ) ^ r : ℝ) : ℂ)) * h
      exact hz₀ (by rw [hH0]; rfl)
    have hRdeg : R.natDegree + hbLevel P Q ≤ r := by
      have hR₀ne : R₀ ≠ 0 := fun h0 => hRne (by simp [R, h0])
      have hle0 : R₀.natDegree + hbLevel P Q ≤ r := by
        rw [← hJ_card]; exact hdeg₀.resolve_left hR₀ne
      have hdegR : R.natDegree ≤ R₀.natDegree := Polynomial.natDegree_C_mul_le _ _
      omega
    have hRray_lt : ∀ u : ℝ, u < v → at47_Nf P Q u ≠ 0 → (-1 : ℝ) ^ r * R.eval u ≤ 0 := by
      intro u hu hNu
      have hEq := airy_real_eq_of_rep hH.2.2.2 hHeq_J u
      rw [hprod_J_r u] at hEq
      have hNsq : 0 < at47_Nf P Q u ^ 2 := sq_pos_of_ne_zero hNu
      have hDpos := hDr_sign_lt u hu
      have hmul : (H (u : ℂ)).re * ((-1 : ℝ) ^ r * ∏ j ∈ Finset.range r, (u - t j)) =
          at47_Nf P Q u ^ 2 * ((-1 : ℝ) ^ r * R.eval u) := by
        linear_combination (-1 : ℝ) ^ r * hEq
      have hlhs : (H (u : ℂ)).re * ((-1 : ℝ) ^ r * ∏ j ∈ Finset.range r, (u - t j)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hHray u hu.le) hDpos.le
      nlinarith only [hmul, hlhs, hNsq]
    have hRray : ∀ u : ℝ, u ≤ v → (-1 : ℝ) ^ r * R.eval u ≤ 0 := by
      intro u hu
      have hcont : Continuous (fun x : ℝ => (-1 : ℝ) ^ r * R.eval x) :=
        continuous_const.mul (Polynomial.continuous R)
      obtain ⟨x, hxlt, hxN, hlim⟩ := hb_exists_approx_ne_zero hHB u
      exact le_of_tendsto (hcont.continuousAt.tendsto.comp hlim)
        (Eventually.of_forall fun k => hRray_lt (x k) ((hxlt k).trans_le hu) (hxN k))
    have hRS : ∀ s ∈ S, at47_Nf P Q s ≠ 0 → R.eval s * ∏ j ∈ Finset.range r, (s - t j) ≤ 0 := by
      intro s hs hNs
      have hEq := airy_real_eq_of_rep hH.2.2.2 hHeq_J s
      rw [hprod_J_r s] at hEq
      have hmul : (H (s : ℂ)).re * (∏ j ∈ Finset.range r, (s - t j)) ^ 2 =
          at47_Nf P Q s ^ 2 * (R.eval s * ∏ j ∈ Finset.range r, (s - t j)) := by
        linear_combination (∏ j ∈ Finset.range r, (s - t j)) * hEq
      have hlhs : (H (s : ℂ)).re * (∏ j ∈ Finset.range r, (s - t j)) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hHS s hs) (sq_nonneg _)
      have hNsq : 0 < at47_Nf P Q s ^ 2 := sq_pos_of_ne_zero hNs
      nlinarith only [hmul, hlhs, hNsq]
    have hHL' : ∀ y : ℝ, 0 < y → 0 ≤ laplaceL (fun u => (H (u : ℂ)).re) y := by
      intro y hy
      have h := hHL y hy.le
      unfold airyLaplace at h
      exact nonneg_of_mul_nonneg_right h (Real.exp_pos _)
    exact ⟨hHd, R, hRne, hRdeg, hHeq, hRray, hRS, hHL'⟩
  · rintro ⟨hHd, R, hRne, hRdeg, hHeq, hRray, hRS, hHL⟩
    let R₀ : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ r) * R
    have hR₀deg : R₀ = 0 ∨ R₀.natDegree + hbLevel P Q ≤ J.card := by
      refine Or.inr ?_
      have h1 : R₀.natDegree ≤ R.natDegree := Polynomial.natDegree_C_mul_le _ _
      omega
    have hHeq₀ : ∀ z : ℂ, H z * ∏ s ∈ J, ((s : ℂ) - z) = airyPQN P Q z ^ 2 * Polynomial.aeval z R₀ := by
      intro z
      rw [hprod_c z]
      have hR₀e : Polynomial.aeval z R₀ = (((-1 : ℝ) ^ r : ℝ) : ℂ) * Polynomial.aeval z R := by
        simp [R₀]
      rw [hR₀e]
      linear_combination ((((-1 : ℝ) ^ r : ℝ) : ℂ)) * hHeq z
    obtain ⟨H₀, ⟨hH₀d, hH₀eq, hH₀in, hH₀int, hH₀van, -⟩, -⟩ :=
      hb_finite_exception_exists hHB J hJ_z R₀ hR₀deg
    have hHH₀ : H = H₀ := funext fun z =>
      eq_of_mul_prod_sub_eq hHd.continuous hH₀d.continuous (fun w => by rw [hHeq₀ w, hH₀eq w]) z
    have hHin : InAiryClass H := hHH₀ ▸ hH₀in
    have hHint : ∫ u : ℝ, (H (u : ℂ)).re = 0 := hHH₀ ▸ hH₀int
    have hHvan : ∀ x : ℝ, airyPQN P Q (x : ℂ) = 0 → H (x : ℂ) = 0 := hHH₀ ▸ hH₀van
    have hHeq_J : ∀ z : ℂ, H z * ∏ s ∈ J, (z - (s : ℂ)) = airyPQN P Q z ^ 2 * Polynomial.aeval z R :=
      fun z => by rw [Finset.prod_image (fun a _ b _ h => ht.1.injective h)]; exact hHeq z
    have hHnz : ∃ z : ℂ, H z ≠ 0 := by
      by_contra h0
      push Not at h0
      have hRzero : ∀ x : ℝ, at47_Nf P Q x ≠ 0 → R.eval x = 0 := by
        intro x hNx
        have h := airy_real_eq_of_rep hHin.2.2.2 hHeq_J x
        rw [h0 (x : ℂ), Complex.zero_re, zero_mul] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hNx)
      have hfinR := R.roots.toFinset.finite_toSet
      have hfinN : {x : ℝ | at47_Nf P Q x = 0 ∧ 0 ≤ x ∧ x ≤ 1}.Finite :=
        (hb_zeroSet_finite_above hHB 0).subset fun x hx => ⟨hx.1, hx.2.1⟩
      have hinf : (Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite zero_lt_one
      obtain ⟨x, hxIcc, hxNot⟩ := (hinf.sdiff (hfinR.union hfinN)).nonempty
      have hxN : at47_Nf P Q x ≠ 0 := fun hN0 => hxNot (Or.inr ⟨hN0, hxIcc.1, hxIcc.2⟩)
      exact hxNot (Or.inl (by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hRne]; exact hRzero x hxN))
    have hHS : ∀ s ∈ S, (H (s : ℂ)).re ≤ 0 := by
      intro s hs
      by_cases hNs : at47_Nf P Q s = 0
      · have h0 := hHvan s (by rw [airyPQN_ofReal]; exact Complex.ofReal_eq_zero.mpr hNs)
        rw [h0]; simp
      · have hDr_ne : ∏ j ∈ Finset.range r, (s - t j) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro j _ h0
          exact hNs ((sub_eq_zero.mp h0) ▸ (ht.2 (t j)).mpr ⟨j, rfl⟩)
        have hEq := airy_real_eq_of_rep hHin.2.2.2 hHeq_J s
        rw [hprod_J_r s] at hEq
        have hmul : (H (s : ℂ)).re * (∏ j ∈ Finset.range r, (s - t j)) ^ 2 =
            at47_Nf P Q s ^ 2 * (R.eval s * ∏ j ∈ Finset.range r, (s - t j)) := by
          linear_combination (∏ j ∈ Finset.range r, (s - t j)) * hEq
        have hrhs : at47_Nf P Q s ^ 2 * (R.eval s * ∏ j ∈ Finset.range r, (s - t j)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hRS s hs hNs)
        have hDsq : 0 < (∏ j ∈ Finset.range r, (s - t j)) ^ 2 := sq_pos_of_ne_zero hDr_ne
        nlinarith only [hmul, hrhs, hDsq]
    have hHray_lt : ∀ u : ℝ, u < v → (H (u : ℂ)).re ≤ 0 := by
      intro u hu
      have hEq := airy_real_eq_of_rep hHin.2.2.2 hHeq_J u
      rw [hprod_J_r u] at hEq
      have hDpos := hDr_sign_lt u hu
      have hmul : (H (u : ℂ)).re * ((-1 : ℝ) ^ r * ∏ j ∈ Finset.range r, (u - t j)) =
          at47_Nf P Q u ^ 2 * ((-1 : ℝ) ^ r * R.eval u) := by
        linear_combination (-1 : ℝ) ^ r * hEq
      have hrhs : at47_Nf P Q u ^ 2 * ((-1 : ℝ) ^ r * R.eval u) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hRray u hu.le)
      nlinarith only [hmul, hrhs, hDpos]
    have hHray : ∀ u : ℝ, u ≤ v → (H (u : ℂ)).re ≤ 0 := by
      intro u hu
      rcases hu.lt_or_eq with hlt | rfl
      · exact hHray_lt u hlt
      · have hcont : Continuous (fun x : ℝ => (H (x : ℂ)).re) :=
          Complex.continuous_re.comp (hHd.continuous.comp Complex.continuous_ofReal)
        have hseq : Tendsto (fun k : ℕ => u - 1 / ((k : ℝ) + 1)) atTop (𝓝 u) := by
          simpa only [sub_zero] using
            (tendsto_const_nhds (x := u)).sub tendsto_one_div_add_atTop_nhds_zero_nat
        exact le_of_tendsto (hcont.continuousAt.tendsto.comp hseq)
          (Eventually.of_forall fun k =>
            hHray_lt _ (by linarith only [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]))
    have hHL_nn : ∀ y : ℝ, 0 ≤ y → 0 ≤ airyLaplace (fun u => (H (u : ℂ)).re) y := by
      intro y hy
      unfold airyLaplace
      refine mul_nonneg (Real.exp_pos _).le ?_
      rcases hy.eq_or_lt with rfl | hypos
      · simp [hHint]
      · exact hHL y hypos
    exact ⟨hHin, hHnz, hHS, hHray, hHL_nn⟩

/-- **Zero mass and node vanishing (`lem:airy-even-node-obstruction`, first paragraph)**:
every weak witness in the node-covering test has zero mass and vanishes at every node; hence no
strict-site witness exists at such a cutoff if `S` contains any node. -/
theorem airy_node_covering_zero_mass_and_nodes {P Q : ℝ[X]} (hHB : AiryPQHB P Q) {t : ℕ → ℝ}
    (ht : IsHbZeroEnum P Q t) {S : Set ℝ} {v : ℝ}
    (hcover : ∀ n : ℕ, v < t n → t n ∈ S) :
    (∀ H : ℂ → ℂ, IsAiryWeakWitness S v H →
      (∫ u : ℝ, (H (u : ℂ)).re) = 0 ∧ ∀ n : ℕ, H (t n : ℂ) = 0) ∧
    ((∃ n : ℕ, t n ∈ S) → ¬∃ H : ℂ → ℂ, IsAiryStrictWitness S v H) := by
  have h1 : ∀ H : ℂ → ℂ, IsAiryWeakWitness S v H →
      (∫ u : ℝ, (H (u : ℂ)).re) = 0 ∧ ∀ n : ℕ, H (t n : ℂ) = 0 := by
    rintro H ⟨hH, -, hHS, hHray, hHL⟩
    have hHint : 0 ≤ ∫ u : ℝ, (H (u : ℂ)).re := by
      have h0 := hHL 0 le_rfl
      unfold airyLaplace at h0
      simpa using nonneg_of_mul_nonneg_right h0 (Real.exp_pos _)
    have hHnodes : ∀ x : ℝ, airyPQN P Q (x : ℂ) = 0 → (H (x : ℂ)).re ≤ 0 := by
      intro x hx
      obtain ⟨n, rfl⟩ := (ht.2 x).mp (by rw [airyPQN_ofReal] at hx; exact Complex.ofReal_eq_zero.mp hx)
      rcases lt_or_ge v (t n) with hgt | hle
      · exact hHS (t n) (hcover n hgt)
      · exact hHray (t n) hle
    obtain ⟨w, hw_pos, hquad⟩ := airyPQN_positive_quadrature hHB
    obtain ⟨h0, hvan⟩ := airy_finite_exception_vanish hw_pos hquad hH hHint hHnodes
    exact ⟨h0, fun n => hvan (t n) (by rw [airyPQN_ofReal]; exact Complex.ofReal_eq_zero.mpr ((ht.2 (t n)).mpr ⟨n, rfl⟩))⟩
  refine ⟨h1, fun ⟨n, hnS⟩ ⟨H, hHw, hHstr⟩ => ?_⟩
  have h0 := (h1 H hHw).2 n
  have hlt := hHstr (t n) hnS
  rw [h0, Complex.zero_re] at hlt
  exact lt_irrefl 0 hlt

/-- **Node-covering `r = m` rigidity (`lem:airy-even-node-obstruction`, third paragraph)**:
when `r = m = hbLevel P Q`, every weak witness at `v` is a positive multiple of `-G_N`. -/
theorem airy_node_covering_eq_m {P Q : ℝ[X]} (hHB : AiryPQHB P Q) {t : ℕ → ℝ}
    (ht : IsHbZeroEnum P Q t) {S : Set ℝ} {v : ℝ}
    (hcover : ∀ n : ℕ, v < t n → t n ∈ S)
    {r : ℕ} (hr : ∀ n : ℕ, v ≤ t n ↔ n < r) (hrm : r = hbLevel P Q)
    {G_N : ℂ → ℂ} (hGd : Differentiable ℂ G_N)
    (hGeq : ∀ z : ℂ, G_N z * ∏ j ∈ Finset.range r, ((t j : ℂ) - z) = airyPQN P Q z ^ 2)
    {H : ℂ → ℂ} (hHw : IsAiryWeakWitness S v H) :
    ∃ b : ℝ, 0 < b ∧ ∀ z : ℂ, H z = -((b : ℂ) * G_N z) := by
  obtain ⟨hHd, R, hRne, hRdeg, hHeq, hRray, -, -⟩ := (airy_node_covering_iff hHB ht hcover hr H).mp hHw
  have hd0 : R.natDegree = 0 := by omega
  set c : ℝ := R.coeff 0
  have hReq : R = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hc_ne : c ≠ 0 := fun h0 => hRne (by rw [hReq, h0, map_zero])
  have hsign : (-1 : ℝ) ^ r * c ≤ 0 := by
    have h := hRray v le_rfl
    rwa [hReq, Polynomial.eval_C] at h
  set b : ℝ := -((-1 : ℝ) ^ r * c)
  have hb_pos : 0 < b := by
    have hne : (-1 : ℝ) ^ r * c ≠ 0 := mul_ne_zero (pow_ne_zero r (by norm_num)) hc_ne
    have hlt : (-1 : ℝ) ^ r * c < 0 := lt_of_le_of_ne hsign hne
    linarith only [hlt]
  refine ⟨b, hb_pos, fun z => ?_⟩
  let J : Finset ℝ := (Finset.range r).image t
  refine eq_of_mul_prod_sub_eq (J := J) hHd.continuous (continuous_const.mul hGd.continuous).neg (fun w => ?_) z
  have hJprod : ∏ s ∈ J, ((s : ℂ) - w) = ∏ j ∈ Finset.range r, ((t j : ℂ) - w) :=
    Finset.prod_image (fun a _ b _ h => ht.1.injective h)
  have hJprod' : ∏ s ∈ J, ((s : ℂ) - w) =
      (((-1 : ℝ) ^ r : ℝ) : ℂ) * ∏ j ∈ Finset.range r, (w - (t j : ℂ)) := by
    rw [hJprod]; exact hb_range_prod_sub_flip t r w
  have h1 := hHeq w
  rw [hReq, Polynomial.aeval_C, Complex.coe_algebraMap] at h1
  have h2 := hGeq w
  rw [← hJprod] at h2
  dsimp [b]
  push_cast
  calc H w * ∏ s ∈ J, ((s : ℂ) - w)
      = (-1 : ℂ) ^ r * (H w * ∏ j ∈ Finset.range r, (w - (t j : ℂ))) := by
        rw [hJprod']; push_cast; ring
    _ = (-1 : ℂ) ^ r * (airyPQN P Q w ^ 2 * (c : ℂ)) := by rw [h1]
    _ = -((-((-1 : ℂ) ^ r * (c : ℂ))) * airyPQN P Q w ^ 2) := by ring
    _ = -((-((-1 : ℂ) ^ r * (c : ℂ))) * (G_N w * ∏ s ∈ J, ((s : ℂ) - w))) := by rw [← h2]
    _ = -(-((-1 : ℂ) ^ r * (c : ℂ)) * G_N w) * ∏ s ∈ J, ((s : ℂ) - w) := by ring

/-- If `H ∈ 𝒢` satisfies `H(z) ∏_{s ∈ J} (z - s) = N(z)² R(z)` with `R ≠ 0` and
`L_H(y) ≥ 0` for all `y > 0`, then `R` has strictly positive leading coefficient. -/
lemma airy_rep_leadingCoeff_pos {P Q : ℝ[X]} (hHB : AiryPQHB P Q)
    {H : ℂ → ℂ} (hH : InAiryClass H)
    (hHL : ∀ y : ℝ, 0 < y → 0 ≤ laplaceL (fun u => (H (u : ℂ)).re) y)
    {J : Finset ℝ} {R : ℝ[X]} (hRne : R ≠ 0)
    (hHeq : ∀ z : ℂ, H z * ∏ s ∈ J, (z - (s : ℂ)) = airyPQN P Q z ^ 2 * Polynomial.aeval z R) :
    0 < R.leadingCoeff := by
  have hH_real_eq := airy_real_eq_of_rep hH.2.2.2 hHeq
  have hlc_ne : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hRne
  by_contra hle
  have hlc_neg : R.leadingCoeff < 0 := lt_of_le_of_ne (not_lt.mp hle) hlc_ne
  obtain ⟨T_N, hT_N1, hT_N⟩ := airyPQ_no_zero_sector P Q (airyPQHB_P_ne_zero_or_Q_ne_zero hHB)
  have hR_neg_large : ∃ U₁ : ℝ, ∀ u : ℝ, U₁ ≤ u → R.eval u < 0 := by
    have hneg_lc : 0 < (-R).leadingCoeff := by rw [Polynomial.leadingCoeff_neg]; linarith only [hlc_neg]
    rcases Nat.eq_zero_or_pos (-R).natDegree with hd0 | hdpos
    · refine ⟨0, fun u _ => ?_⟩
      have h : (-R).eval u = (-R).leadingCoeff := by
        rw [Polynomial.leadingCoeff, hd0]
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
        simp
      simp only [Polynomial.eval_neg] at h; linarith only [h, hneg_lc]
    · have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := -R) (by
        rw [Polynomial.degree_eq_natDegree (neg_ne_zero.mpr hRne)]; exact_mod_cast hdpos) hneg_lc.le
      obtain ⟨U₁, hU₁⟩ := Filter.eventually_atTop.mp (htend.eventually (eventually_gt_atTop (0 : ℝ)))
      exact ⟨U₁, fun u hu => by have h := hU₁ u hu; simp only [Polynomial.eval_neg] at h; linarith only [h]⟩
  obtain ⟨U₁, hU₁⟩ := hR_neg_large
  set TJ : ℝ := ∑ s ∈ J, |s|
  set U : ℝ := max (max T_N U₁) (TJ + 1)
  have hH_neg_ge : ∀ u : ℝ, U ≤ u → (H (u : ℂ)).re < 0 := by
    intro u hu
    have huT : T_N ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
    have hu1 : U₁ ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
    have huJ : TJ + 1 ≤ u := (le_max_right _ _).trans hu
    have hu0 : 0 < u := by linarith only [hT_N1, huT]
    have hNu : at47_Nf P Q u ≠ 0 := by
      intro h0
      apply hT_N (u : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]; exact huT)
        (by rw [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]; linarith only [hu0])
      rw [airyPQN_ofReal]; exact Complex.ofReal_eq_zero.mpr h0
    have hDpos : 0 < ∏ s ∈ J, (u - s) := Finset.prod_pos fun s hs => by
      have hsT : |s| ≤ TJ := Finset.single_le_sum (f := fun a => |a|) (fun _ _ => abs_nonneg _) hs
      linarith only [le_abs_self s, hsT, huJ]
    have hEq := hH_real_eq u
    have hrhs : at47_Nf P Q u ^ 2 * R.eval u < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hNu) (hU₁ u hu1)
    nlinarith only [hEq, hDpos, hrhs]
  have hneg_cont : Continuous (fun u : ℝ => -(H (u : ℂ)).re) :=
    (Complex.continuous_re.comp (hH.1.continuous.comp Complex.continuous_ofReal)).neg
  have hI₀_pos : 0 < ∫ u in Icc (U + 1) (U + 2), -(H (u : ℂ)).re := by
    have hne_c : (Icc (U + 1) (U + 2)).Nonempty := ⟨U + 1, le_rfl, by linarith only⟩
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne_c hneg_cont.continuousOn
    have hmin_pos : 0 < -(H (x₀ : ℂ)).re := neg_pos.mpr (hH_neg_ge x₀ (by linarith only [hx₀.1]))
    have hmono : ∫ _x in Icc (U + 1) (U + 2), (-(H (x₀ : ℂ)).re) ≤
        ∫ u in Icc (U + 1) (U + 2), -(H (u : ℂ)).re :=
      setIntegral_mono_on continuousOn_const.integrableOn_Icc
        hneg_cont.continuousOn.integrableOn_Icc measurableSet_Icc fun x hx => hmin hx
    have hval : ∫ _x in Icc (U + 1) (U + 2), (-(H (x₀ : ℂ)).re) = -(H (x₀ : ℂ)).re := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith only)]; ring
    linarith only [hmono, hval, hmin_pos]
  set I₀ : ℝ := ∫ u in Icc (U + 1) (U + 2), -(H (u : ℂ)).re
  set N₁ : ℝ := ∫ u : ℝ, ‖H (u : ℂ)‖
  set y : ℝ := Real.log ((N₁ + 1) / I₀ + 1) + 1
  have hN₁0 : 0 ≤ N₁ := integral_nonneg fun _ => norm_nonneg _
  have hy_pos : 0 < y := by
    have h1 : 1 ≤ (N₁ + 1) / I₀ + 1 := by
      linarith only [show (0 : ℝ) ≤ (N₁ + 1) / I₀ by positivity]
    have hlog : 0 ≤ Real.log ((N₁ + 1) / I₀ + 1) := Real.log_nonneg h1
    linarith only [hlog]
  have hey_gt : (N₁ + 1) / I₀ < Real.exp y := by
    have hpos_arg : 0 < (N₁ + 1) / I₀ + 1 := by positivity
    calc (N₁ + 1) / I₀ < (N₁ + 1) / I₀ + 1 := by linarith only
      _ = Real.exp (Real.log ((N₁ + 1) / I₀ + 1)) := (Real.exp_log hpos_arg).symm
      _ ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith only)
  have hLy_neg : laplaceL (fun u => (H (u : ℂ)).re) y < 0 := by
    have hi : Integrable (fun u : ℝ => (H (u : ℂ)).re * Real.exp (y * u)) :=
      hH.integrable_exp_nonneg hy_pos.le
    have hsp := integral_add_compl (measurableSet_Iic (a := U)) hi
    rw [compl_Iic] at hsp
    have hleft : ∫ u in Iic U, (H (u : ℂ)).re * Real.exp (y * u) ≤ Real.exp (y * U) * N₁ := by
      have h1 : ∫ u in Iic U, (H (u : ℂ)).re * Real.exp (y * u) ≤
          ∫ u in Iic U, ‖H (u : ℂ)‖ * Real.exp (y * U) :=
        setIntegral_mono_on hi.integrableOn (hH.2.1.norm.mul_const _).integrableOn
          measurableSet_Iic fun u hu =>
            mul_le_mul ((le_abs_self _).trans (Complex.abs_re_le_norm _))
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_Iic.mp hu) hy_pos.le))
              (Real.exp_pos _).le (norm_nonneg _)
      rw [MeasureTheory.integral_mul_const] at h1
      have h2 := setIntegral_le_integral (s := Iic U) hH.2.1.norm (Eventually.of_forall fun _ => norm_nonneg _)
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (y * U)).le
      linarith only [h1, h3]
    have hright : ∫ u in Ioi U, (H (u : ℂ)).re * Real.exp (y * u) ≤
        -(Real.exp (y * (U + 1)) * I₀) := by
      have hsub : Icc (U + 1) (U + 2) ⊆ Ioi U := fun u hu => mem_Ioi.mpr (by linarith only [hu.1])
      have hle_neg : ∫ u in Icc (U + 1) (U + 2), -(H (u : ℂ)).re * Real.exp (y * u) ≤
          ∫ u in Ioi U, -(H (u : ℂ)).re * Real.exp (y * u) := by
        refine setIntegral_mono_set ?_ ?_ (Eventually.of_forall hsub)
        · exact (hi.neg.integrableOn (s := Ioi U)).congr_fun
            (fun u _ => by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
        · exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
            mul_nonneg (neg_nonneg.mpr (hH_neg_ge u (mem_Ioi.mp hu).le).le) (Real.exp_pos _).le
      have hbox : Real.exp (y * (U + 1)) * I₀ ≤
          ∫ u in Icc (U + 1) (U + 2), -(H (u : ℂ)).re * Real.exp (y * u) := by
        have h1 : ∫ u in Icc (U + 1) (U + 2), -(H (u : ℂ)).re * Real.exp (y * (U + 1)) ≤
            ∫ u in Icc (U + 1) (U + 2), -(H (u : ℂ)).re * Real.exp (y * u) :=
          setIntegral_mono_on (hneg_cont.mul continuous_const).continuousOn.integrableOn_Icc
            (hneg_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc
            measurableSet_Icc fun u hu =>
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.1 hy_pos.le))
                (neg_nonneg.mpr (hH_neg_ge u (by linarith only [hu.1])).le)
        rw [MeasureTheory.integral_mul_const] at h1
        linarith only [h1]
      have hneg_int : ∫ u in Ioi U, -(H (u : ℂ)).re * Real.exp (y * u) =
          -(∫ u in Ioi U, (H (u : ℂ)).re * Real.exp (y * u)) := by
        simp_rw [neg_mul]; rw [MeasureTheory.integral_neg]
      linarith only [hle_neg, hbox, hneg_int]
    have hexp_mul : Real.exp (y * (U + 1)) = Real.exp (y * U) * Real.exp y := by
      rw [← Real.exp_add]; congr 1; ring
    have hgt_prod : N₁ + 1 < Real.exp y * I₀ := by
      have := (div_lt_iff₀ hI₀_pos).mp hey_gt; linarith only [this]
    have htot : Real.exp (y * U) * N₁ - Real.exp (y * (U + 1)) * I₀ < 0 := by
      rw [hexp_mul]
      have heU : 0 < Real.exp (y * U) := Real.exp_pos _
      nlinarith only [heU, hgt_prod]
    change ∫ u : ℝ, (H (u : ℂ)).re * Real.exp (y * u) < 0
    linarith only [hsp, hleft, hright, htot]
  linarith only [hLy_neg, hHL y hy_pos]

/-- info: 'FormalResearch.SignUncertainty.airy_node_covering_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.airy_node_covering_iff

/-- info: 'FormalResearch.SignUncertainty.airy_node_covering_zero_mass_and_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.airy_node_covering_zero_mass_and_nodes

/-- info: 'FormalResearch.SignUncertainty.airy_node_covering_eq_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.airy_node_covering_eq_m

end FormalResearch.SignUncertainty
