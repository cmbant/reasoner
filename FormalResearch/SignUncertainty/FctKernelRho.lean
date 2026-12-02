/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctEdgeIbp
public import FormalResearch.SignUncertainty.FctSymCal
public import FormalResearch.SignUncertainty.FctExpDecay
public import FormalResearch.SignUncertainty.CtMDeriv

/-!
# The CE/star modulus ratio `ρ` on the imaginary axis (Paper I, `fct:main-ce`)

For `τ > 0`, `|H_CE(iτ)| = |H_*(iτ)| · ρ(τ)` with
`ρ(τ) := cosh²(πτ/2) / cosh(πτ) = 1/2 + 1/(2 cosh(πτ))`.
Indeed `|H_CE(iτ)| = π²/(4 sinh²(πτ/2))` and `|H_*(iτ)| = π² cosh(πτ)/sinh²(πτ)`, and
`sinh(πτ) = 2 sinh(πτ/2) cosh(πτ/2)`.

This leaf proves the properties of `ρ` used to transport the star symbol bounds to the CE kernel:
* `rhoCE_eq_half_add`: `ρ(τ) = 1/2 + Φ(e^{-πτ})` with `Φ(y) = y/(1+y²)`, so `ρ ∈ [1/2, 1]`, `ρ(0) = 1`;
* `rhoCE_contDiff`: `ρ` is `C^∞` on `ℝ`;
* `rhoCE_symW_Ioi`: `|ρ^{(k)}(τ)| ≤ K_k (τ^k)^{-1}` for `τ > 0` (bounded derivatives on `(0, ∞)`);
* `rhoCE_edge_bound`: the edge form `|ρ^{(k)}(τ)| ≤ K_k edgeW(τ)^{-k}`;
* `iteratedDeriv_mul_rhoCE_edge`: the real-valued Leibniz rule: a product `f · ρ` inherits any edge
  bound of `f`, with weight unchanged.

Class: proved, no hypotheses.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctSym

/-- The CE/star modulus ratio `ρ(τ) = cosh²(πτ/2) / cosh(πτ)`. -/
noncomputable def rhoCE (τ : ℝ) : ℝ := Real.cosh (π * τ / 2) ^ 2 / Real.cosh (π * τ)

/-- `Φ(y) = y / (1 + y²)`, so `Φ(e^{-πτ}) = 1/(2 cosh(πτ))`. -/
noncomputable def rhoPhi (y : ℝ) : ℝ := y / (1 + y ^ 2)

lemma rhoPhi_contDiff : ContDiff ℝ ∞ rhoPhi := by
  unfold rhoPhi
  exact contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) (fun y => by positivity)

lemma rhoCE_eq_half_add (τ : ℝ) : rhoCE τ = 1 / 2 + rhoPhi (Real.exp (-π * τ)) := by
  set y := Real.exp (-π * τ) with hy_def
  set E := Real.exp (π * τ) with hE_def
  have hyE : y * E = 1 := by
    rw [hy_def, hE_def, ← Real.exp_add]; ring_nf; simp
  have hEpos : 0 < E := Real.exp_pos _
  have hypos : 0 < y := Real.exp_pos _
  have hcosh_def : Real.cosh (π * τ) = (E + y) / 2 := by
    rw [Real.cosh_eq, hE_def, hy_def]; ring_nf
  have hsq : Real.cosh (π * τ / 2) ^ 2 = (Real.cosh (π * τ) + 1) / 2 := by
    have h2 := Real.cosh_two_mul (π * τ / 2)
    have h3 := Real.cosh_sq (π * τ / 2)
    rw [show 2 * (π * τ / 2) = π * τ by ring] at h2
    linarith
  have key : rhoPhi y = 1 / (E + y) := by
    unfold rhoPhi
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination hyE
  have hEy : E + y ≠ 0 := by positivity
  unfold rhoCE
  rw [hsq, hcosh_def, key]
  field_simp

lemma rhoCE_contDiff : ContDiff ℝ ∞ rhoCE := by
  have hexp : ContDiff ℝ ∞ (fun τ : ℝ => Real.exp (-π * τ)) := by fun_prop
  have hfun : rhoCE = fun τ => 1 / 2 + rhoPhi (Real.exp (-π * τ)) :=
    funext rhoCE_eq_half_add
  rw [hfun]
  exact contDiff_const.add (rhoPhi_contDiff.comp hexp)

/-- `ρ` is bounded by `1` in absolute value (it lies in `[1/2, 1]`). -/
lemma rhoCE_abs_le_one (τ : ℝ) : |rhoCE τ| ≤ 1 := by
  rw [rhoCE_eq_half_add]
  have hy : 0 < Real.exp (-π * τ) := Real.exp_pos _
  have h0 : 0 ≤ rhoPhi (Real.exp (-π * τ)) := by unfold rhoPhi; positivity
  have h1 : rhoPhi (Real.exp (-π * τ)) ≤ 1 / 2 := by
    unfold rhoPhi
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.exp (-π * τ) - 1)]
  rw [abs_le]; constructor <;> linarith

lemma rhoCE_symW_Ici : ∃ K : ℕ → ℝ, SymW (Ici (1 / 8 : ℝ)) (fun _ => 1) K rhoCE := by
  have hΦ : ContDiffOn ℝ ∞ rhoPhi (Ioo (-1) 1) := rhoPhi_contDiff.contDiffOn
  have hΦL : ∀ y ∈ Icc (0 : ℝ) (Real.exp (-π / 8)), |rhoPhi y| ≤ 1 * y := by
    intro y hy
    have h0 : 0 ≤ y := hy.1
    unfold rhoPhi
    rw [abs_of_nonneg (by positivity), one_mul, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg y]
  obtain ⟨K1, h1⟩ := symW_comp_expNeg (Φ := rhoPhi) hΦ (L := 1) zero_le_one hΦL
  have hpos : ∀ x ∈ Ici (1 / 8 : ℝ), 0 < x := fun x hx =>
    lt_of_lt_of_le (by norm_num) (show (1 / 8 : ℝ) ≤ x from hx)
  have hc : SymW (Ici (1 / 8 : ℝ)) (fun _ => 1) SymW.Kone (fun _ => 1 / 2) :=
    (SymW.const hpos (1 / 2)).of_le (fun x _ => by norm_num) (fun r => le_refl _)
  have hphi : SymW (Ici (1 / 8 : ℝ)) (fun _ => 1) K1 (fun x => rhoPhi (Real.exp (-π * x))) :=
    h1.of_le (fun x hx => by
      have hx' : (1 / 8 : ℝ) ≤ x := hx
      have := Real.pi_pos
      exact Real.exp_le_one_iff.mpr (by nlinarith)) (fun r => le_refl _)
  refine ⟨fun r => SymW.Kone r + K1 r, (hc.add hphi).congr (U := Ioi 0) isOpen_Ioi
    (fun x hx => lt_of_lt_of_le (by norm_num) (show (1 / 8 : ℝ) ≤ x from hx))
    (fun x _ => (rhoCE_eq_half_add x).symm)⟩

lemma rhoCE_symW_Ioi : ∃ K : ℕ → ℝ, SymW (Ioi (0 : ℝ)) (fun _ => 1) K rhoCE := by
  obtain ⟨KI, hI⟩ := rhoCE_symW_Ici
  have hB : ∀ r : ℕ, ∃ B : ℝ, ∀ x ∈ Icc (0 : ℝ) (1 / 8), |iteratedDeriv r rhoCE x| ≤ B :=
    fun r => CtMDeriv.bdd_iter_on_compact isOpen_univ rhoCE_contDiff.contDiffOn
      (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 8)) (subset_univ _) r
  choose B hBr using hB
  refine ⟨fun r => |B r| + KI r, {
    pos := fun x hx => hx
    smooth := ⟨univ, isOpen_univ, subset_univ _, rhoCE_contDiff.contDiffOn⟩
    K_nonneg := fun r => add_nonneg (abs_nonneg _) (hI.K_nonneg r)
    w_nonneg := fun _ _ => zero_le_one
    bound := ?_ }⟩
  intro r x hx
  have hxpos : 0 < x := hx
  have hinv : 0 ≤ (x ^ r)⁻¹ := inv_nonneg.mpr (pow_nonneg hxpos.le r)
  have hK0 : 0 ≤ |B r| + KI r := add_nonneg (abs_nonneg _) (hI.K_nonneg r)
  rcases le_total x (1 / 8) with h | h
  · have hb := hBr r x ⟨hxpos.le, h⟩
    have hx1 : x ^ r ≤ 1 := pow_le_one₀ hxpos.le (by linarith)
    have hge : 1 ≤ (x ^ r)⁻¹ := (one_le_inv₀ (pow_pos hxpos r)).mpr hx1
    calc |iteratedDeriv r rhoCE x| ≤ B r := hb
      _ ≤ |B r| := le_abs_self _
      _ ≤ (|B r| + KI r) * (x ^ r)⁻¹ := by nlinarith [hI.K_nonneg r, abs_nonneg (B r)]
      _ = (|B r| + KI r) * 1 * (x ^ r)⁻¹ := by ring
  · have hb := hI.bound r x h
    calc |iteratedDeriv r rhoCE x| ≤ KI r * 1 * (x ^ r)⁻¹ := hb
      _ ≤ (|B r| + KI r) * 1 * (x ^ r)⁻¹ :=
            mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg (B r)]) hinv
      _ = _ := rfl

/-- Edge form of the bounded derivatives of `ρ`, with the constants of `rhoCE_symW_Ioi`. -/
lemma rhoCE_edge_bound (K : ℕ → ℝ) (hK : SymW (Ioi (0 : ℝ)) (fun _ => 1) K rhoCE) (k : ℕ) {τ : ℝ}
    (hτ : 0 < τ) : |iteratedDeriv k rhoCE τ| ≤ K k * 1 * edgeW τ ^ (-(k : ℤ)) := by
  have hb := hK.bound k τ hτ
  have hτ0 : τ ≠ 0 := hτ.ne'
  have htau_inv : (τ ^ k)⁻¹ ≤ edgeW τ ^ (-(k : ℤ)) := by
    rw [show (τ ^ k)⁻¹ = |τ| ^ (-(k : ℤ)) by rw [abs_of_pos hτ, zpow_neg, zpow_natCast]]
    exact abs_inv_le_edgeW_inv hτ0 k
  calc |iteratedDeriv k rhoCE τ| ≤ K k * 1 * (τ ^ k)⁻¹ := hb
    _ ≤ K k * 1 * edgeW τ ^ (-(k : ℤ)) :=
          mul_le_mul_of_nonneg_left htau_inv (mul_nonneg (hK.K_nonneg k) zero_le_one)

/-- Real-valued Leibniz rule with edge weights (the real version of `iteratedDeriv_mul_edgeW`). -/
lemma iteratedDeriv_mul_real_edgeW {S : Set ℝ} (hS : IsOpen S) (hS0 : ∀ τ ∈ S, τ ≠ 0)
    {n : ℕ} {f g : ℝ → ℝ} {wf : ℝ → ℝ} {Cf Cg : ℕ → ℝ}
    (hf_cd : ContDiffOn ℝ n f S) (hg_cd : ContDiffOn ℝ n g S)
    (hwf : ∀ τ ∈ S, 0 ≤ wf τ)
    (hCf : ∀ k ≤ n, 0 ≤ Cf k) (_hCg : ∀ k ≤ n, 0 ≤ Cg k)
    (hf_bd : ∀ k ≤ n, ∀ τ ∈ S, |iteratedDeriv k f τ| ≤ Cf k * wf τ * edgeW τ ^ (-(k : ℤ)))
    (hg_bd : ∀ k ≤ n, ∀ τ ∈ S, |iteratedDeriv k g τ| ≤ Cg k * edgeW τ ^ (-(k : ℤ))) :
    ∀ k ≤ n, ∀ τ ∈ S,
      |iteratedDeriv k (fun t => f t * g t) τ| ≤
        (∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * Cf j * Cg (k - j)) *
          wf τ * edgeW τ ^ (-(k : ℤ)) := by
  intro k hk τ hτ
  have hτ0 : τ ≠ 0 := hS0 τ hτ
  have hfa : ContDiffAt ℝ k f τ := (hf_cd.contDiffAt (hS.mem_nhds hτ)).of_le (by exact_mod_cast hk)
  have hga : ContDiffAt ℝ k g τ := (hg_cd.contDiffAt (hS.mem_nhds hτ)).of_le (by exact_mod_cast hk)
  rw [show (fun t => f t * g t) = f * g from rfl, iteratedDeriv_mul hfa hga]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hf1 := hf_bd j (hj_le.trans hk) τ hτ
  have hg1 := hg_bd (k - j) (by omega) τ hτ
  rw [abs_mul, abs_mul, Nat.abs_cast]
  have hch_nn : (0 : ℝ) ≤ (Nat.choose k j : ℝ) := Nat.cast_nonneg _
  have hw_eq : edgeW τ ^ (-(j : ℤ)) * edgeW τ ^ (-((k - j : ℕ) : ℤ)) = edgeW τ ^ (-(k : ℤ)) := by
    rw [edgeW_zpow_mul hτ0]; congr 2; omega
  calc (Nat.choose k j : ℝ) * |iteratedDeriv j f τ| * |iteratedDeriv (k - j) g τ|
      ≤ (Nat.choose k j : ℝ) * (Cf j * wf τ * edgeW τ ^ (-(j : ℤ))) *
          (Cg (k - j) * edgeW τ ^ (-((k - j : ℕ) : ℤ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hf1 hch_nn) hg1 (abs_nonneg _)
          (mul_nonneg hch_nn (mul_nonneg (mul_nonneg (hCf j (hj_le.trans hk)) (hwf τ hτ))
            (zpow_nonneg (edgeW_pos hτ0).le _)))
    _ = (Nat.choose k j : ℝ) * Cf j * Cg (k - j) * wf τ *
          (edgeW τ ^ (-(j : ℤ)) * edgeW τ ^ (-((k - j : ℕ) : ℤ))) := by ring
    _ = _ := by rw [hw_eq]

/-- **Edge bound transport through `ρ`.** If `f` has the edge bound with weight `wf`, so does
`f · ρ`, with the same weight (`ρ` has bounded derivatives on `(0, ∞)`). -/
lemma iteratedDeriv_mul_rhoCE_edge {S : Set ℝ} (hS : IsOpen S) (hSpos : ∀ τ ∈ S, 0 < τ)
    {f : ℝ → ℝ} {wf : ℝ → ℝ} {Cf : ℕ → ℝ} {n : ℕ}
    (hf_cd : ContDiffOn ℝ n f S) (hwf : ∀ τ ∈ S, 0 ≤ wf τ)
    (hCf : ∀ k ≤ n, 0 ≤ Cf k)
    (hf_bd : ∀ k ≤ n, ∀ τ ∈ S, |iteratedDeriv k f τ| ≤ Cf k * wf τ * edgeW τ ^ (-(k : ℤ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ n, ∀ τ ∈ S,
      |iteratedDeriv k (fun t => f t * rhoCE t) τ| ≤ C * wf τ * edgeW τ ^ (-(k : ℤ)) := by
  obtain ⟨K, hK⟩ := rhoCE_symW_Ioi
  have hK_nn : ∀ r, 0 ≤ K r := hK.K_nonneg
  have hg_cd : ContDiffOn ℝ n rhoCE S := (rhoCE_contDiff.of_le (by exact_mod_cast le_top)).contDiffOn
  have hg_bd : ∀ k ≤ n, ∀ τ ∈ S, |iteratedDeriv k rhoCE τ| ≤ K k * edgeW τ ^ (-(k : ℤ)) := by
    intro k _ τ hτ
    have := rhoCE_edge_bound K hK k (hSpos τ hτ)
    rwa [mul_one] at this
  have hS0 : ∀ τ ∈ S, τ ≠ 0 := fun τ hτ => (hSpos τ hτ).ne'
  -- one uniform constant: the largest of the Leibniz constants up to order `n`
  let T : ℕ → ℝ := fun k => ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * Cf j * K (k - j)
  have hT_nn : ∀ k ≤ n, 0 ≤ T k := fun k hk => Finset.sum_nonneg fun j hj =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCf j (by
      have := Finset.mem_range.mp hj; omega)))
      (hK_nn _)
  have hTnn' : ∀ k ∈ range (n + 1), 0 ≤ T k := fun k hk =>
    hT_nn k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  refine ⟨∑ k ∈ range (n + 1), T k, Finset.sum_nonneg hTnn', fun k hk τ hτ => ?_⟩
  have hleib := iteratedDeriv_mul_real_edgeW hS hS0 hf_cd hg_cd hwf hCf
    (fun r hr => hK_nn r) hf_bd hg_bd k hk τ hτ
  have hsingle : T k ≤ ∑ k ∈ range (n + 1), T k :=
    Finset.single_le_sum hTnn' (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hw : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos (hS0 τ hτ)).le _
  calc |iteratedDeriv k (fun t => f t * rhoCE t) τ|
      ≤ T k * wf τ * edgeW τ ^ (-(k : ℤ)) := hleib
    _ ≤ (∑ k ∈ range (n + 1), T k) * wf τ * edgeW τ ^ (-(k : ℤ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsingle (hwf τ hτ)) hw

/-- info: 'FormalResearch.SignUncertainty.rhoCE_eq_half_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rhoCE_eq_half_add

/-- info: 'FormalResearch.SignUncertainty.rhoCE_symW_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rhoCE_symW_Ioi

/-- info: 'FormalResearch.SignUncertainty.iteratedDeriv_mul_rhoCE_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iteratedDeriv_mul_rhoCE_edge


/-- `ρ(τ) - 1 = (cosh(πτ)⁻¹ - 1)/2`, hence `|ρ(τ) - 1| ≤ π² τ²/4`: the CE modulus is `1 + O(τ²)` at the origin. -/
lemma rhoCE_sub_one_eq (τ : ℝ) : rhoCE τ - 1 = (1 / Real.cosh (π * τ) - 1) / 2 := by
  have hdouble : Real.cosh (π * τ) = 2 * Real.cosh (π * τ / 2) ^ 2 - 1 := by
    have h := Real.cosh_two_mul (π * τ / 2)
    rw [show 2 * (π * τ / 2) = π * τ by ring] at h
    nlinarith [Real.cosh_sq (π * τ / 2)]
  have hc1 : 1 ≤ Real.cosh (π * τ) := Real.one_le_cosh _
  have hcpos : 0 < Real.cosh (π * τ) := by linarith
  unfold rhoCE
  have hsq : Real.cosh (π * τ / 2) ^ 2 = (Real.cosh (π * τ) + 1) / 2 := by linarith
  rw [hsq]
  field_simp
  ring

lemma rhoCE_abs_sub_one_le (τ : ℝ) : |rhoCE τ - 1| ≤ π ^ 2 * τ ^ 2 / 4 := by
  have hc1 : 1 ≤ Real.cosh (π * τ) := Real.one_le_cosh _
  have hcpos : 0 < Real.cosh (π * τ) := by linarith
  have hup : Real.cosh (π * τ) ≤ Real.exp ((π * τ) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
  have hlow : -((π * τ) ^ 2 / 2) ≤ 1 / Real.cosh (π * τ) - 1 := by
    have h1 : Real.exp (-((π * τ) ^ 2 / 2)) ≤ 1 / Real.cosh (π * τ) := by
      rw [le_div_iff₀ hcpos]
      calc Real.exp (-((π * τ) ^ 2 / 2)) * Real.cosh (π * τ)
          ≤ Real.exp (-((π * τ) ^ 2 / 2)) * Real.exp ((π * τ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have h2 := Real.add_one_le_exp (-((π * τ) ^ 2 / 2))
    linarith
  have hhi : 1 / Real.cosh (π * τ) - 1 ≤ 0 := by
    have : 1 / Real.cosh (π * τ) ≤ 1 := by rw [div_le_one hcpos]; exact hc1
    linarith
  rw [rhoCE_sub_one_eq, abs_le]
  constructor
  · nlinarith [sq_nonneg (π * τ)]
  · nlinarith [sq_nonneg (π * τ)]

/-- info: 'FormalResearch.SignUncertainty.rhoCE_abs_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rhoCE_abs_sub_one_le

end FormalResearch.SignUncertainty
