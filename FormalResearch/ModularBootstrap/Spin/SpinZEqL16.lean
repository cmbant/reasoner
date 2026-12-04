module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZEqL21

/-!
# SPIN-Z Part L (L2, part iii): outward triple telescoping and the pointwise bound `eq:L16`

Paper III, `spinning_integer_liouville.tex`, Lemma `spinnotes:L3`(1), equation `eq:L16`.

Proved:
* `h8ShiftOp_triple_sum_eq`: exact finite outward triple telescoping identity for
  `(1 - S_L^N)(1 - S_R^N)(1 - S_L^M S_R^M)` over `p, q, r ∈ Finset.range K`.
* `spinEvalT_abs_le_of_triple_sum_bound`: passing `K → ∞` via `spinTestClass_exp_decay`
  (`eq:L0c`, `SpinZBeffBound`) bounds `|spinEvalT Φ (tL, tR)|` by any uniform bound on the
  finite triple sums of `|h8ShiftOp 6 1 (spinEvalT Φ) (tL + 6p + r) (tR + 6q + r)|`.
* `spinZ_eqL16_strong`: using `spinZ_eqL21` (`SpinZEqL21`) and the positive margin
  `2 * slitMass (1 / 100) - 1.958 > 0.001` (`two_mul_slitMass_gt`), we absorb the polynomial
  prefactor `(1 + |b'| + √Δ')` and sum over `p, q, r ≥ 0` to obtain
  `|spinEvalT Φ (tL, tR)| ≤ C₃ * a² * exp(-1.958 * (Y_L + Y_R)) * M[Φ]` for all `a ≥ 100`,
  `Φ ∈ SpinTestClass a`, and `(tL, tR) ∈ narOmega`.
* **`spinZ_eqL16`** (`eq:L16`): the paper's stated bound with `(1 + tL/a)^(3/2) * (1 + tR/a)^(3/2)`,
  immediate corollary of `spinZ_eqL16_strong`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: Finite outward triple telescoping for `h8ShiftOp` -/

/-- Exact finite outward triple telescoping identity for
`h8ShiftOp N M f = (1 - S_L^N)(1 - S_R^N)(1 - S_L^M S_R^M) f` (`spinnotes:L3`(1)). -/
theorem h8ShiftOp_triple_sum_eq (N M : ℕ) (f : ℝ × ℝ → ℝ) (tL tR : ℝ) (K : ℕ) :
    (∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K, ∑ r ∈ Finset.range K,
      h8ShiftOp N M f (tL + (N : ℝ) * p + (M : ℝ) * r) (tR + (N : ℝ) * q + (M : ℝ) * r)) =
    f (tL, tR)
    - f (tL + (N : ℝ) * K, tR)
    - f (tL, tR + (N : ℝ) * K)
    + f (tL + (N : ℝ) * K, tR + (N : ℝ) * K)
    - f (tL + (M : ℝ) * K, tR + (M : ℝ) * K)
    + f (tL + (N : ℝ) * K + (M : ℝ) * K, tR + (M : ℝ) * K)
    + f (tL + (M : ℝ) * K, tR + (N : ℝ) * K + (M : ℝ) * K)
    - f (tL + (N : ℝ) * K + (M : ℝ) * K, tR + (N : ℝ) * K + (M : ℝ) * K) := by
  let g1 : ℝ → ℝ → ℝ := fun u v =>
    f (u, v) - f (u + N, v) - f (u, v + N) + f (u + N, v + N)
  let g2 : ℝ → ℝ → ℝ := fun u v => f (u, v) - f (u + N, v)
  -- Step 1: telescope inner sum over `r`
  have hr : ∀ u v : ℝ,
      (∑ r ∈ Finset.range K, h8ShiftOp N M f (u + (M : ℝ) * r) (v + (M : ℝ) * r)) =
        g1 u v - g1 (u + (M : ℝ) * K) (v + (M : ℝ) * K) := by
    intro u v
    have hstep : ∀ r : ℕ, h8ShiftOp N M f (u + (M : ℝ) * r) (v + (M : ℝ) * r) =
        g1 (u + (M : ℝ) * r) (v + (M : ℝ) * r) -
          g1 (u + (M : ℝ) * ((r + 1 : ℕ) : ℝ)) (v + (M : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
      intro r
      simp only [h8ShiftOp, g1, Nat.cast_add, Nat.cast_one]
      have e1 : u + (M : ℝ) * r + (M : ℝ) = u + (M : ℝ) * (r + 1) := by ring
      have e2 : v + (M : ℝ) * r + (M : ℝ) = v + (M : ℝ) * (r + 1) := by ring
      rw [e1, e2]
    simp_rw [hstep]
    have htel := Finset.sum_range_sub'
      (fun r : ℕ => g1 (u + (M : ℝ) * r) (v + (M : ℝ) * r)) K
    simpa using htel
  -- Step 2: telescope middle sum over `q`
  have hq : ∀ u v : ℝ,
      (∑ q ∈ Finset.range K, g1 u (v + (N : ℝ) * q)) = g2 u v - g2 u (v + (N : ℝ) * K) := by
    intro u v
    have hstep : ∀ q : ℕ, g1 u (v + (N : ℝ) * q) =
        g2 u (v + (N : ℝ) * q) - g2 u (v + (N : ℝ) * ((q + 1 : ℕ) : ℝ)) := by
      intro q
      simp only [g1, g2, Nat.cast_add, Nat.cast_one]
      have e : v + (N : ℝ) * q + (N : ℝ) = v + (N : ℝ) * (q + 1) := by ring
      rw [e]; ring
    simp_rw [hstep]
    have htel := Finset.sum_range_sub' (fun q : ℕ => g2 u (v + (N : ℝ) * q)) K
    simpa using htel
  -- Step 3: telescope outer sum over `p`
  have hp : ∀ u v : ℝ,
      (∑ p ∈ Finset.range K, g2 (u + (N : ℝ) * p) v) = f (u, v) - f (u + (N : ℝ) * K, v) := by
    intro u v
    have hstep : ∀ p : ℕ, g2 (u + (N : ℝ) * p) v =
        f (u + (N : ℝ) * p, v) - f (u + (N : ℝ) * ((p + 1 : ℕ) : ℝ), v) := by
      intro p
      simp only [g2, Nat.cast_add, Nat.cast_one]
      have e : u + (N : ℝ) * p + (N : ℝ) = u + (N : ℝ) * (p + 1) := by ring
      rw [e]
    simp_rw [hstep]
    have htel := Finset.sum_range_sub' (fun p : ℕ => f (u + (N : ℝ) * p, v)) K
    simpa using htel
  -- Combine the three telescoping steps
  simp_rw [hr, Finset.sum_sub_distrib]
  have hshift_q : ∀ u : ℝ,
      (∑ q ∈ Finset.range K, g1 u (tR + (N : ℝ) * q + (M : ℝ) * K)) =
        g2 u (tR + (M : ℝ) * K) - g2 u (tR + (M : ℝ) * K + (N : ℝ) * K) := by
    intro u
    have heq : ∀ q : ℕ, tR + (N : ℝ) * q + (M : ℝ) * K = (tR + (M : ℝ) * K) + (N : ℝ) * q :=
      fun q => by ring
    simp_rw [heq]
    exact hq u (tR + (M : ℝ) * K)
  simp_rw [hq, hshift_q, Finset.sum_sub_distrib]
  have hshift_p : ∀ v : ℝ,
      (∑ p ∈ Finset.range K, g2 (tL + (N : ℝ) * p + (M : ℝ) * K) v) =
        f (tL + (M : ℝ) * K, v) - f (tL + (M : ℝ) * K + (N : ℝ) * K, v) := by
    intro v
    have heq : ∀ p : ℕ, tL + (N : ℝ) * p + (M : ℝ) * K = (tL + (M : ℝ) * K) + (N : ℝ) * p :=
      fun p => by ring
    simp_rw [heq]
    exact hp (tL + (M : ℝ) * K) v
  simp_rw [hp, hshift_p]
  have eL : tL + (M : ℝ) * K + (N : ℝ) * K = tL + (N : ℝ) * K + (M : ℝ) * K := by ring
  have eR : tR + (M : ℝ) * K + (N : ℝ) * K = tR + (N : ℝ) * K + (M : ℝ) * K := by ring
  rw [eL, eR]
  ring

/-! ### Section 2: Boundary decay via `eq:L0c` and limit bound -/

lemma tendsto_spinEvalT_boundary {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {u v : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hgrow : Tendsto (fun k : ℕ => u k + v k) atTop atTop) :
    Tendsto (fun k : ℕ => spinEvalT Φ (u k, v k)) atTop (𝓝 0) := by
  obtain ⟨C3, hC3, hdec⟩ := spinTestClass_exp_decay ha
  have ha0 : 0 < a := by linarith
  have hM2_nn : 0 ≤ spinM2 a Φ := spinM2_nonneg ha Φ
  let α : ℝ := (π / 6) * √a
  have hα : 0 < α := by dsimp [α]; positivity
  have hbound : ∀ k : ℕ, |spinEvalT Φ (u k, v k)| ≤
      C3 * spinM2 a Φ * Real.exp (-α * √(2 * (u k + v k))) := by
    intro k
    have h1 := hdec hΦ (√(2 * u k), √(2 * v k))
    have hsq_ge : √(2 * (u k + v k)) ≤ |√(2 * u k)| + |√(2 * v k)| := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ √(2 * u k) + √(2 * v k))]
      refine Real.sqrt_le_sqrt ?_
      rw [add_sq, Real.sq_sqrt (by linarith [hu k]), Real.sq_sqrt (by linarith [hv k])]
      nlinarith [Real.sqrt_nonneg (2 * u k), Real.sqrt_nonneg (2 * v k)]
    have hexp : Real.exp (-(π / 6) * √a * (|√(2 * u k)| + |√(2 * v k)|)) ≤
        Real.exp (-α * √(2 * (u k + v k))) := by
      refine Real.exp_le_exp.mpr ?_
      have heq : -(π / 6) * √a = -α := by dsimp [α]; ring
      rw [heq]
      nlinarith [hα, hsq_ge]
    exact h1.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg hC3.le hM2_nn))
  have hsqrt_top : Tendsto (fun k : ℕ => √(2 * (u k + v k))) atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun B => ?_
    filter_upwards [Filter.tendsto_atTop.mp hgrow ((max B 0) ^ 2 / 2)] with k hk
    have hB : max B 0 ≤ √(2 * (u k + v k)) := by
      rw [← Real.sqrt_sq (le_max_right B 0)]
      exact Real.sqrt_le_sqrt (by linarith)
    exact (le_max_left B 0).trans hB
  have hneg_bot : Tendsto (fun k : ℕ => -α * √(2 * (u k + v k))) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) hsqrt_top
  have hexp0 : Tendsto (fun k : ℕ => C3 * spinM2 a Φ * Real.exp (-α * √(2 * (u k + v k))))
      atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hneg_bot).const_mul (C3 * spinM2 a Φ)
  have hnorm0 : Tendsto (fun k : ℕ => ‖spinEvalT Φ (u k, v k)‖) atTop (𝓝 0) :=
    squeeze_zero (fun k => norm_nonneg _) (fun k => by simpa [Real.norm_eq_abs] using hbound k) hexp0
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0

/-- Outward triple telescoping limit bound (`spinnotes:L3`(1)): if the finite `K × K × K`
absolute sums of `h8ShiftOp 6 1 (spinEvalT Φ)` are uniformly bounded by `B`, then
`|spinEvalT Φ (tL, tR)| ≤ B`. -/
theorem spinEvalT_abs_le_of_triple_sum_bound {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ}
    (hΦ : SpinTestClass a Φ) {tL tR B : ℝ} (htL : 0 ≤ tL) (htR : 0 ≤ tR)
    (hsum : ∀ K : ℕ,
      (∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K, ∑ r ∈ Finset.range K,
        |h8ShiftOp 6 1 (spinEvalT Φ) (tL + 6 * (p : ℝ) + (r : ℝ)) (tR + 6 * (q : ℝ) + (r : ℝ))|) ≤ B) :
    |spinEvalT Φ (tL, tR)| ≤ B := by
  let S : ℕ → ℝ := fun K =>
    ∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K, ∑ r ∈ Finset.range K,
      h8ShiftOp 6 1 (spinEvalT Φ) (tL + 6 * (p : ℝ) + (r : ℝ)) (tR + 6 * (q : ℝ) + (r : ℝ))
  have hgrow_lin : ∀ c0 c1 : ℝ, 0 < c1 → Tendsto (fun k : ℕ => c0 + c1 * (k : ℝ)) atTop atTop := by
    intro c0 c1 hc1
    refine Filter.tendsto_atTop.mpr fun M => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ((M - c0) / c1)
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : (M - c0) / c1 ≤ (k : ℝ) := hN.trans hk'
    have h2 := (div_le_iff₀ hc1).mp h1
    linarith
  have hb1 : Tendsto (fun K : ℕ => spinEvalT Φ (tL + 6 * (K : ℝ), tR)) atTop (𝓝 0) :=
    tendsto_spinEvalT_boundary ha hΦ (fun _ => by positivity) (fun _ => htR)
      (by simpa [add_assoc, add_comm, add_left_comm] using hgrow_lin (tL + tR) 6 (by norm_num))
  have hb2 : Tendsto (fun K : ℕ => spinEvalT Φ (tL, tR + 6 * (K : ℝ))) atTop (𝓝 0) :=
    tendsto_spinEvalT_boundary ha hΦ (fun _ => htL) (fun _ => by positivity)
      (by simpa [add_assoc, add_comm, add_left_comm] using hgrow_lin (tL + tR) 6 (by norm_num))
  have hb3 : Tendsto (fun K : ℕ => spinEvalT Φ (tL + 6 * (K : ℝ), tR + 6 * (K : ℝ))) atTop (𝓝 0) :=
    tendsto_spinEvalT_boundary ha hΦ (fun _ => by positivity) (fun _ => by positivity)
      (by
        have h := hgrow_lin (tL + tR) 12 (by norm_num)
        exact h.congr fun k => by ring)
  have hb4 : Tendsto (fun K : ℕ => spinEvalT Φ (tL + (K : ℝ), tR + (K : ℝ))) atTop (𝓝 0) :=
    tendsto_spinEvalT_boundary ha hΦ (fun _ => by positivity) (fun _ => by positivity)
      (by
        have h := hgrow_lin (tL + tR) 2 (by norm_num)
        exact h.congr fun k => by ring)
  have hb5 : Tendsto (fun K : ℕ => spinEvalT Φ (tL + 6 * (K : ℝ) + (K : ℝ), tR + (K : ℝ))) atTop (𝓝 0) :=
    tendsto_spinEvalT_boundary ha hΦ (fun _ => by positivity) (fun _ => by positivity)
      (by
        have h := hgrow_lin (tL + tR) 8 (by norm_num)
        exact h.congr fun k => by ring)
  have hb6 : Tendsto (fun K : ℕ => spinEvalT Φ (tL + (K : ℝ), tR + 6 * (K : ℝ) + (K : ℝ))) atTop (𝓝 0) :=
    tendsto_spinEvalT_boundary ha hΦ (fun _ => by positivity) (fun _ => by positivity)
      (by
        have h := hgrow_lin (tL + tR) 8 (by norm_num)
        exact h.congr fun k => by ring)
  have hb7 : Tendsto (fun K : ℕ => spinEvalT Φ (tL + 6 * (K : ℝ) + (K : ℝ), tR + 6 * (K : ℝ) + (K : ℝ)))
      atTop (𝓝 0) :=
    tendsto_spinEvalT_boundary ha hΦ (fun _ => by positivity) (fun _ => by positivity)
      (by
        have h := hgrow_lin (tL + tR) 14 (by norm_num)
        exact h.congr fun k => by ring)
  have hS_lim : Tendsto S atTop (𝓝 (spinEvalT Φ (tL, tR))) := by
    have hcomb := ((((((tendsto_const_nhds (x := spinEvalT Φ (tL, tR))).sub hb1).sub hb2).add hb3).sub hb4).add
      hb5).add hb6 |>.sub hb7
    simp only [sub_zero, add_zero] at hcomb
    refine hcomb.congr fun K => ?_
    have htel := h8ShiftOp_triple_sum_eq 6 1 (spinEvalT Φ) tL tR K
    simpa [S] using htel.symm
  refine le_of_tendsto hS_lim.abs (Eventually.of_forall fun K => ?_)
  have habs : |S K| ≤ ∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K, ∑ r ∈ Finset.range K,
      |h8ShiftOp 6 1 (spinEvalT Φ) (tL + 6 * (p : ℝ) + (r : ℝ)) (tR + 6 * (q : ℝ) + (r : ℝ))| := by
    calc |S K| ≤ ∑ p ∈ Finset.range K, |∑ q ∈ Finset.range K, ∑ r ∈ Finset.range K,
            h8ShiftOp 6 1 (spinEvalT Φ) (tL + 6 * (p : ℝ) + (r : ℝ)) (tR + 6 * (q : ℝ) + (r : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K, |∑ r ∈ Finset.range K,
            h8ShiftOp 6 1 (spinEvalT Φ) (tL + 6 * (p : ℝ) + (r : ℝ)) (tR + 6 * (q : ℝ) + (r : ℝ))| :=
          Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
  exact habs.trans (hsum K)

/-! ### Section 3: Swap symmetry and identification with `h8F` -/

lemma spinEvalT_swap {a : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) (u v : ℝ) :
    spinEvalT Φ (u, v) = spinEvalT Φ (v, u) := by
  unfold spinEvalT
  exact (hΦ.d4_inv.2.2 _ _).symm

lemma h8ShiftOp_swap {a : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) (N M : ℕ) (u v : ℝ) :
    h8ShiftOp N M (spinEvalT Φ) u v = h8ShiftOp N M (spinEvalT Φ) v u := by
  unfold h8ShiftOp
  rw [spinEvalT_swap hΦ u v, spinEvalT_swap hΦ (u + N) v, spinEvalT_swap hΦ u (v + N),
    spinEvalT_swap hΦ (u + N) (v + N), spinEvalT_swap hΦ (u + M) (v + M),
    spinEvalT_swap hΦ (u + M + N) (v + M), spinEvalT_swap hΦ (u + M) (v + M + N),
    spinEvalT_swap hΦ (u + M + N) (v + M + N)]
  ring

/-- Pointwise `eq:L21` bound on `|h8ShiftOp 6 1 (spinEvalT Φ) tL' tR'|` at any point
`(tL', tR') ∈ narOmega`. -/
lemma abs_h8ShiftOp_6_1_le {a C21 : ℝ} (ha : 100 ≤ a) (hC21_nn : 0 ≤ C21)
    (hL21 : ∀ {N M j' : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ M → (N + M : ℝ) ≤ a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ b' : ℝ,
      ‖h8F a Φ N M j' (b' : ℂ)‖ ≤
        C21 * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * (1 + |b'| + √((j' : ℝ) / (2 * a))) *
          Real.exp (-(12 * a * slitMass (1 / 100) * spinL ((j' : ℝ) / (2 * a)) b')) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {tL' tR' : ℝ}
    (htL' : 0 ≤ tL') (htR' : 0 ≤ tR') (hk : ∃ k : ℤ, tL' - tR' = k) :
    |h8ShiftOp 6 1 (spinEvalT Φ) tL' tR'| ≤
      (36 * C21) * a ^ 2 * (1 + 2 * (√tL' + √tR')) *
        Real.exp (-(2 * slitMass (1 / 100) * (π * √(2 * a * tL') + π * √(2 * a * tR')))) *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨k, hk_eq⟩ := hk
  set tMin : ℝ := min tL' tR'
  set tMax : ℝ := max tL' tR'
  have htMin : 0 ≤ tMin := le_min htL' htR'
  have htMax : 0 ≤ tMax := le_max_of_le_left htL'
  set j' : ℕ := k.natAbs
  have hj'_eq : (j' : ℝ) = tMax - tMin := by
    have habs : (j' : ℝ) = |(k : ℝ)| := by simp [j']
    rw [habs, ← hk_eq]
    dsimp only [tMin, tMax]
    rcases le_total tL' tR' with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
  set b' : ℝ := √(tMin / (2 * a))
  have hb'_nn : 0 ≤ b' := Real.sqrt_nonneg _
  have h2ab2 : 2 * a * b' ^ 2 = tMin := by
    dsimp [b']; rw [Real.sq_sqrt (div_nonneg htMin (by positivity))]; field_simp [ha0.ne']
  have h2ab2j : 2 * a * b' ^ 2 + (j' : ℝ) = tMax := by rw [h2ab2, hj'_eq]; ring
  have hnorm_eq : |h8ShiftOp 6 1 (spinEvalT Φ) tL' tR'| = ‖h8F a Φ 6 1 j' (b' : ℂ)‖ := by
    rw [h8F_eq_shift_real ha0 hΦ 6 1 j' b', Complex.norm_real, Real.norm_eq_abs]
    unfold h8Shift
    rw [h2ab2j, h2ab2]
    dsimp only [tMin, tMax]
    rcases le_total tL' tR' with h | h
    · rw [min_eq_left h, max_eq_right h, h8ShiftOp_swap hΦ 6 1 tL' tR']
    · rw [min_eq_right h, max_eq_left h]
  rw [hnorm_eq]
  have hbd := hL21 (N := 6) (M := 1) (j' := j') (dvd_refl 6) (by norm_num) (by norm_num)
    (by norm_num; linarith) hΦ b'
  -- Identify `12 a spinL (j'/(2a)) b' = 2 (Y_{L'} + Y_{R'})`
  have hspin_eq : 12 * a * spinL ((j' : ℝ) / (2 * a)) b' =
      2 * (π * √(2 * a * tL') + π * √(2 * a * tR')) := by
    rw [twelve_mul_spinL, abs_of_nonneg hb'_nn]
    have h1 : b' ^ 2 + (j' : ℝ) / (2 * a) = tMax / (2 * a) := by
      have : 2 * a * (b' ^ 2 + (j' : ℝ) / (2 * a)) = tMax := by
        calc 2 * a * (b' ^ 2 + (j' : ℝ) / (2 * a)) = 2 * a * b' ^ 2 + (j' : ℝ) := by field_simp [ha0.ne']
          _ = tMax := h2ab2j
      field_simp [ha0.ne']; linarith
    have h2 : 2 * a * √(tMax / (2 * a)) = √(2 * a * tMax) := by
      rw [Real.sqrt_div htMax, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a)]
      have hsq : 0 < √(2 * a) := Real.sqrt_pos.mpr (by positivity)
      have hsq2 : √(2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
      field_simp [hsq.ne']; rw [hsq2]; ring
    have h3 : 2 * a * b' = √(2 * a * tMin) := by
      dsimp [b']
      rw [Real.sqrt_div htMin, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a)]
      have hsq : 0 < √(2 * a) := Real.sqrt_pos.mpr (by positivity)
      have hsq2 : √(2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
      field_simp [hsq.ne']; rw [hsq2]; ring
    have hsymm : √(2 * a * tMax) + √(2 * a * tMin) = √(2 * a * tL') + √(2 * a * tR') := by
      dsimp only [tMin, tMax]
      rcases le_total tL' tR' with h | h
      · rw [min_eq_left h, max_eq_right h]; ring
      · rw [min_eq_right h, max_eq_left h]
    rw [h1]
    calc 4 * π * a * (√(tMax / (2 * a)) + b')
        = 2 * π * (2 * a * √(tMax / (2 * a)) + 2 * a * b') := by ring
      _ = 2 * π * (√(2 * a * tMax) + √(2 * a * tMin)) := by rw [h2, h3]
      _ = 2 * π * (√(2 * a * tL') + √(2 * a * tR')) := by rw [hsymm]
      _ = 2 * (π * √(2 * a * tL') + π * √(2 * a * tR')) := by ring
  -- Bound `1 + |b'| + √(j'/(2a)) ≤ 1 + 2 (√tL' + √tR')`
  have hpoly_le : 1 + |b'| + √((j' : ℝ) / (2 * a)) ≤ 1 + 2 * (√tL' + √tR') := by
    rw [abs_of_nonneg hb'_nn]
    have hmin_le : tMin / (2 * a) ≤ tL' + tR' := by
      have h1 : tMin ≤ tL' + tR' := (min_le_left tL' tR').trans (by linarith)
      exact (div_le_self htMin (by linarith)).trans h1
    have hj_le : (j' : ℝ) / (2 * a) ≤ tL' + tR' := by
      have h1 : tMax - tMin ≤ tL' + tR' := by
        dsimp only [tMin, tMax]
        rcases le_total tL' tR' with h | h
        · rw [min_eq_left h, max_eq_right h]; linarith
        · rw [min_eq_right h, max_eq_left h]; linarith
      rw [hj'_eq]
      exact (div_le_self (by linarith [min_le_max (a := tL') (b := tR')]) (by linarith)).trans h1
    have hsum_sq : √(tL' + tR') ≤ √tL' + √tR' := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ √tL' + √tR')]
      exact Real.sqrt_le_sqrt (by
        rw [add_sq, Real.sq_sqrt htL', Real.sq_sqrt htR']
        nlinarith [Real.sqrt_nonneg tL', Real.sqrt_nonneg tR'])
    have h1 : b' ≤ √tL' + √tR' := (Real.sqrt_le_sqrt hmin_le).trans hsum_sq
    have h2 : √((j' : ℝ) / (2 * a)) ≤ √tL' + √tR' := (Real.sqrt_le_sqrt hj_le).trans hsum_sq
    linarith
  have hμ_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  rw [show -(12 * a * slitMass (1 / 100) * spinL ((j' : ℝ) / (2 * a)) b') =
      -(2 * slitMass (1 / 100) * (π * √(2 * a * tL') + π * √(2 * a * tR'))) by
    have : 12 * a * slitMass (1 / 100) * spinL ((j' : ℝ) / (2 * a)) b' =
        slitMass (1 / 100) * (12 * a * spinL ((j' : ℝ) / (2 * a)) b') := by ring
    rw [this, hspin_eq]; ring] at hbd
  refine hbd.trans ?_
  have heq_const : C21 * ((6 : ℕ) : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * a ^ 2 = (36 * C21) * a ^ 2 := by
    push_cast; ring
  rw [heq_const]
  gcongr

/-! ### Section 4: Elementary convergent sum `∑_{n < K} exp(-c √n)` -/

/-- Elementary partial-sum bound: `∑ n ∈ range K, exp(-c √n) ≤ 1 + 48 / c^4` for all `c > 0`, `K : ℕ`. -/
theorem sum_range_exp_neg_mul_sqrt_le {c : ℝ} (hc : 0 < c) (K : ℕ) :
    (∑ n ∈ Finset.range K, Real.exp (-c * √(n : ℝ))) ≤ 1 + 48 / c ^ 4 := by
  have hinv_sq : ∀ m : ℕ, (∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m _ =>
      -- Telescope `1 / (k + 1)^2 ≤ 1 / k - 1 / (k + 1)` for `k ≥ 1`
      cases m with
      | zero => norm_num
      | succ m =>
        rw [Finset.sum_range_succ']
        simp only [zero_add, Nat.cast_one, one_pow, div_one]
        have hstep : ∀ k ∈ Finset.range (m + 1),
            (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤
              1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
          intro k _
          have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
          have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
          have heq : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
              1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
            field_simp [hk1.ne', hk2.ne']
            push_cast; ring
          rw [heq]
          exact div_le_div_of_nonneg_left zero_le_one (mul_pos hk1 hk2)
            (by push_cast; nlinarith)
        have hsum_le : (∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) ≤
            ∑ k ∈ Finset.range (m + 1), (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hstep
        have htel := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) (m + 1)
        simp only [zero_add, Nat.cast_one, div_one] at htel
        have hpos : (0 : ℝ) ≤ 1 / ((m + 1 + 1 : ℕ) : ℝ) := by positivity
        linarith
  cases K with
  | zero => simp; positivity
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, Real.exp_zero]
    have hterm : ∀ k ∈ Finset.range m,
        Real.exp (-c * √((k + 1 : ℕ) : ℝ)) ≤ (24 / c ^ 4) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      intro k _
      set t : ℝ := c * √((k + 1 : ℕ) : ℝ)
      have ht0 : 0 ≤ t := by positivity
      have hexp_ge : t ^ 4 / 24 ≤ Real.exp t := by
        have h := Real.sum_le_exp_of_nonneg ht0 5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        have h0 : 0 ≤ (1 : ℝ) := by norm_num
        have h1 : 0 ≤ t / 1 := by positivity
        have h2 : 0 ≤ t ^ 2 / 2 := by positivity
        have h3 : 0 ≤ t ^ 3 / 6 := by positivity
        norm_num at h
        linarith
      have ht4 : t ^ 4 = c ^ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        dsimp [t]
        rw [mul_pow, show √((k + 1 : ℕ) : ℝ) ^ 4 = (√((k + 1 : ℕ) : ℝ) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by positivity)]
      rw [ht4] at hexp_ge
      have hpos_l : 0 < c ^ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 / 24 := by positivity
      have hinv := inv_anti₀ hpos_l hexp_ge
      rw [show Real.exp (-c * √((k + 1 : ℕ) : ℝ)) = (Real.exp t)⁻¹ by
        dsimp [t]; rw [← Real.exp_neg, neg_mul]]
      refine hinv.trans_eq ?_
      have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hc.ne', hk]
    have hsum_le : (∑ k ∈ Finset.range m, Real.exp (-c * √((k + 1 : ℕ) : ℝ))) ≤
        (24 / c ^ 4) * ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have h2 := hinv_sq m
    have hc4 : 0 ≤ 24 / c ^ 4 := by positivity
    have h48 : 24 / c ^ 4 * 2 = 48 / c ^ 4 := by ring
    nlinarith

/-! ### Section 5: Pointwise bounds `spinZ_eqL16_strong` and `spinZ_eqL16` -/

lemma sqrt_three_add_ge {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (√x + √y + √z) / 3 ≤ √(x + y + z) := by
  have hsq : (√x + √y + √z) ^ 2 ≤ 9 * (x + y + z) := by
    have hcs : (√x + √y + √z) ^ 2 ≤ 3 * (√x ^ 2 + √y ^ 2 + √z ^ 2) := by
      nlinarith [sq_nonneg (√x - √y), sq_nonneg (√y - √z), sq_nonneg (√z - √x)]
    rw [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt hz] at hcs
    linarith
  have h1 : ((√x + √y + √z) / 3) ^ 2 ≤ x + y + z := by nlinarith
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (√x + √y + √z) / 3)]
  exact Real.sqrt_le_sqrt h1

lemma sqrt_three_add_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    √(x + y + z) ≤ √x + √y + √z := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ √x + √y + √z)]
  refine Real.sqrt_le_sqrt ?_
  have h := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  have h3 := Real.sq_sqrt hz
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y, Real.sqrt_nonneg z]

/-- Strengthened global pointwise bound on `Ω_0^ℤ` (`spinnotes:L3`(1), `eq:L16` without the
polynomial factor `(1 + tL/a)^(3/2) (1 + tR/a)^(3/2)`):
for all `a ≥ 100`, `Φ ∈ SpinTestClass a`, and `(tL, tR) ∈ narOmega`,
`|spinEvalT Φ (tL, tR)| ≤ C₃ * a² * exp(-1.958 * (π √(2a tL) + π √(2a tR))) * M[Φ]`. -/
theorem spinZ_eqL16_strong : ∃ C3 : ℝ, 0 < C3 ∧ ∀ {a : ℝ}, 100 ≤ a →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
    ∀ {p : ℝ × ℝ}, p ∈ narOmega →
    |spinEvalT Φ p| ≤
      C3 * a ^ 2 * Real.exp (-1.958 * (π * √(2 * a * p.1) + π * √(2 * a * p.2))) *
        ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) := by
  obtain ⟨C21, hC21_pos, hL21⟩ := spinZ_eqL21
  set S1 : ℝ := 1 + 48 / (0.005 : ℝ) ^ 4
  set S2 : ℝ := 1 + 48 / (0.01 : ℝ) ^ 4
  have hS1 : 0 < S1 := by dsimp [S1]; positivity
  have hS2 : 0 < S2 := by dsimp [S2]; positivity
  refine ⟨36 * C21 * 401 * (S1 * S1 * S2), by positivity, fun {a} ha {Φ} hΦ {p} hp => ?_⟩
  rcases p with ⟨tL, tR⟩
  obtain ⟨htL, htR, ⟨k0, hk0⟩⟩ := hp
  have ha0 : 0 < a := by linarith
  have ha2 : 2 ≤ a := by linarith
  set μM : ℝ := ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a)
  have hμM_nn : 0 ≤ μM := integral_nonneg fun _ => abs_nonneg _
  set Y0 : ℝ := π * √(2 * a * tL) + π * √(2 * a * tR)
  refine spinEvalT_abs_le_of_triple_sum_bound ha2 hΦ htL htR fun K => ?_
  -- Bound each `(p, q, r)` term
  have hm_slack : (0.001 : ℝ) < 2 * slitMass (1 / 100) - 1.958 := by
    linarith [two_mul_slitMass_gt]
  have hpi_sq2a : (0.01 : ℝ) ≤ 0.001 * π * √(2 * a) / 3 := by
    have hsq2a : (14 : ℝ) ≤ √(2 * a) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith [Real.pi_gt_three]
  have hterm : ∀ p q r : ℕ,
      |h8ShiftOp 6 1 (spinEvalT Φ) (tL + 6 * (p : ℝ) + (r : ℝ)) (tR + 6 * (q : ℝ) + (r : ℝ))| ≤
        (36 * C21 * 401 * a ^ 2 * Real.exp (-1.958 * Y0) * μM) *
          (Real.exp (-0.005 * √(p : ℝ)) * Real.exp (-0.005 * √(q : ℝ)) * Real.exp (-0.01 * √(r : ℝ))) := by
    intro p q r
    set tL' : ℝ := tL + 6 * (p : ℝ) + (r : ℝ)
    set tR' : ℝ := tR + 6 * (q : ℝ) + (r : ℝ)
    have htL' : 0 ≤ tL' := by dsimp [tL']; positivity
    have htR' : 0 ≤ tR' := by dsimp [tR']; positivity
    have hk' : ∃ k : ℤ, tL' - tR' = k := by
      refine ⟨k0 + 6 * (p : ℤ) - 6 * (q : ℤ), ?_⟩
      dsimp [tL', tR']; push_cast; linarith
    have hpt := abs_h8ShiftOp_6_1_le ha hC21_pos.le (hL21 ha) hΦ htL' htR' hk'
    set Y' : ℝ := π * √(2 * a * tL') + π * √(2 * a * tR')
    have hY0_le : Y0 ≤ Y' := by
      dsimp only [Y0, Y', tL', tR']
      have h1 : √(2 * a * tL) ≤ √(2 * a * (tL + 6 * (p : ℝ) + (r : ℝ))) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have h2 : √(2 * a * tR) ≤ √(2 * a * (tR + 6 * (q : ℝ) + (r : ℝ))) :=
        Real.sqrt_le_sqrt (by nlinarith)
      nlinarith [Real.pi_pos]
    set X : ℝ := √tL + √tR + √(6 * (p : ℝ)) + √(6 * (q : ℝ)) + 2 * √(r : ℝ)
    have hX_nn : 0 ≤ X := by dsimp [X]; positivity
    have hY'_ge : 0.01 * X ≤ 0.001 * Y' := by
      have hL_ge := sqrt_three_add_ge htL (by positivity : 0 ≤ 6 * (p : ℝ)) (by positivity : 0 ≤ (r : ℝ))
      have hR_ge := sqrt_three_add_ge htR (by positivity : 0 ≤ 6 * (q : ℝ)) (by positivity : 0 ≤ (r : ℝ))
      have hY'_eq : Y' = π * √(2 * a) * (√tL' + √tR') := by
        dsimp only [Y']
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * a), Real.sqrt_mul (by positivity : 0 ≤ 2 * a)]
        ring
      rw [hY'_eq]
      have hsum_ge : X / 3 ≤ √tL' + √tR' := by dsimp [X, tL', tR']; linarith
      calc 0.01 * X ≤ (0.001 * π * √(2 * a) / 3) * X :=
            mul_le_mul_of_nonneg_right hpi_sq2a hX_nn
        _ = 0.001 * (π * √(2 * a)) * (X / 3) := by ring
        _ ≤ 0.001 * (π * √(2 * a)) * (√tL' + √tR') :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
        _ = 0.001 * (π * √(2 * a) * (√tL' + √tR')) := by ring
    have hpoly : 1 + 2 * (√tL' + √tR') ≤ 401 * Real.exp (0.005 * X) := by
      have hL_le := sqrt_three_add_le htL (by positivity : 0 ≤ 6 * (p : ℝ)) (by positivity : 0 ≤ (r : ℝ))
      have hR_le := sqrt_three_add_le htR (by positivity : 0 ≤ 6 * (q : ℝ)) (by positivity : 0 ≤ (r : ℝ))
      have hle_X : √tL' + √tR' ≤ X := by dsimp [X, tL', tR']; linarith
      have hexp_ge : 1 + 0.005 * X ≤ Real.exp (0.005 * X) := by
        linarith [Real.add_one_le_exp (0.005 * X)]
      have hexp_ge1 : 1 ≤ Real.exp (0.005 * X) := Real.one_le_exp (by positivity)
      linarith
    have hexp_main : Real.exp (-(2 * slitMass (1 / 100) * Y')) ≤
        Real.exp (-1.958 * Y0) * Real.exp (-0.01 * X) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hY'_nn : 0 ≤ Y' := by dsimp [Y']; positivity
      nlinarith [hm_slack, hY0_le, hY'_ge, hY'_nn]
    have hX_split : Real.exp (0.005 * X) * Real.exp (-0.01 * X) ≤
        Real.exp (-0.005 * √(p : ℝ)) * Real.exp (-0.005 * √(q : ℝ)) * Real.exp (-0.01 * √(r : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hp_le : √(p : ℝ) ≤ √(6 * (p : ℝ)) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) p])
      have hq_le : √(q : ℝ) ≤ √(6 * (q : ℝ)) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) q])
      dsimp only [X]
      linarith [Real.sqrt_nonneg tL, Real.sqrt_nonneg tR, hp_le, hq_le]
    have hprod_bound : (1 + 2 * (√tL' + √tR')) * Real.exp (-(2 * slitMass (1 / 100) * Y')) ≤
        401 * Real.exp (-1.958 * Y0) *
          (Real.exp (-0.005 * √(p : ℝ)) * Real.exp (-0.005 * √(q : ℝ)) * Real.exp (-0.01 * √(r : ℝ))) := by
      calc (1 + 2 * (√tL' + √tR')) * Real.exp (-(2 * slitMass (1 / 100) * Y'))
          ≤ (401 * Real.exp (0.005 * X)) * (Real.exp (-1.958 * Y0) * Real.exp (-0.01 * X)) :=
            mul_le_mul hpoly hexp_main (Real.exp_pos _).le (by positivity)
        _ = 401 * Real.exp (-1.958 * Y0) * (Real.exp (0.005 * X) * Real.exp (-0.01 * X)) := by ring
        _ ≤ 401 * Real.exp (-1.958 * Y0) *
            (Real.exp (-0.005 * √(p : ℝ)) * Real.exp (-0.005 * √(q : ℝ)) * Real.exp (-0.01 * √(r : ℝ))) :=
            mul_le_mul_of_nonneg_left hX_split (by positivity)
    calc |h8ShiftOp 6 1 (spinEvalT Φ) tL' tR'|
        ≤ (36 * C21) * a ^ 2 * (1 + 2 * (√tL' + √tR')) * Real.exp (-(2 * slitMass (1 / 100) * Y')) * μM := hpt
      _ = (36 * C21 * a ^ 2) * ((1 + 2 * (√tL' + √tR')) * Real.exp (-(2 * slitMass (1 / 100) * Y'))) * μM := by ring
      _ ≤ (36 * C21 * a ^ 2) * (401 * Real.exp (-1.958 * Y0) *
            (Real.exp (-0.005 * √(p : ℝ)) * Real.exp (-0.005 * √(q : ℝ)) * Real.exp (-0.01 * √(r : ℝ)))) * μM := by
          gcongr
      _ = (36 * C21 * 401 * a ^ 2 * Real.exp (-1.958 * Y0) * μM) *
            (Real.exp (-0.005 * √(p : ℝ)) * Real.exp (-0.005 * √(q : ℝ)) * Real.exp (-0.01 * √(r : ℝ))) := by ring
  -- Sum over `p, q, r ∈ Finset.range K`
  have hsum_le :
      (∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K, ∑ r ∈ Finset.range K,
        |h8ShiftOp 6 1 (spinEvalT Φ) (tL + 6 * (p : ℝ) + (r : ℝ)) (tR + 6 * (q : ℝ) + (r : ℝ))|) ≤
      (36 * C21 * 401 * a ^ 2 * Real.exp (-1.958 * Y0) * μM) *
        ((∑ p ∈ Finset.range K, Real.exp (-0.005 * √(p : ℝ))) *
          (∑ q ∈ Finset.range K, Real.exp (-0.005 * √(q : ℝ))) *
          (∑ r ∈ Finset.range K, Real.exp (-0.01 * √(r : ℝ)))) := by
    calc _ ≤ ∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K, ∑ r ∈ Finset.range K,
            (36 * C21 * 401 * a ^ 2 * Real.exp (-1.958 * Y0) * μM) *
              (Real.exp (-0.005 * √(p : ℝ)) * Real.exp (-0.005 * √(q : ℝ)) * Real.exp (-0.01 * √(r : ℝ))) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => hterm p q r
      _ = (36 * C21 * 401 * a ^ 2 * Real.exp (-1.958 * Y0) * μM) *
            ((∑ p ∈ Finset.range K, Real.exp (-0.005 * √(p : ℝ))) *
              (∑ q ∈ Finset.range K, Real.exp (-0.005 * √(q : ℝ))) *
              (∑ r ∈ Finset.range K, Real.exp (-0.01 * √(r : ℝ)))) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have hs1 := sum_range_exp_neg_mul_sqrt_le (c := 0.005) (by norm_num) K
  have hs2 := sum_range_exp_neg_mul_sqrt_le (c := 0.01) (by norm_num) K
  have hprod_S :
      (∑ p ∈ Finset.range K, Real.exp (-0.005 * √(p : ℝ))) *
        (∑ q ∈ Finset.range K, Real.exp (-0.005 * √(q : ℝ))) *
        (∑ r ∈ Finset.range K, Real.exp (-0.01 * √(r : ℝ))) ≤ S1 * S1 * S2 := by
    have hnn1 : 0 ≤ ∑ p ∈ Finset.range K, Real.exp (-0.005 * √(p : ℝ)) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    have hnn2 : 0 ≤ ∑ r ∈ Finset.range K, Real.exp (-0.01 * √(r : ℝ)) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    exact mul_le_mul (mul_le_mul hs1 hs1 hnn1 hS1.le) hs2 hnn2 (mul_nonneg hS1.le hS1.le)
  calc _ ≤ (36 * C21 * 401 * a ^ 2 * Real.exp (-1.958 * Y0) * μM) * (S1 * S1 * S2) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hprod_S (by positivity))
    _ = 36 * C21 * 401 * (S1 * S1 * S2) * a ^ 2 * Real.exp (-1.958 * Y0) * μM := by ring

/-- **`eq:L16`** (`spinnotes:L3`(1), global pointwise bound on `Ω_0^ℤ`):
for all `a ≥ 100`, `Φ ∈ SpinTestClass a`, and `(tL, tR) ∈ narOmega`,
`|spinEvalT Φ (tL, tR)| ≤ C₃ * a² * (1 + tL/a)^(3/2) * (1 + tR/a)^(3/2) * exp(-1.958 (Y_L + Y_R)) * M[Φ]`. -/
theorem spinZ_eqL16 : ∃ C3 : ℝ, 0 < C3 ∧ ∀ {a : ℝ}, 100 ≤ a →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
    ∀ {p : ℝ × ℝ}, p ∈ narOmega →
    |spinEvalT Φ p| ≤
      C3 * a ^ 2 * (1 + p.1 / a) ^ ((3 : ℝ) / 2) * (1 + p.2 / a) ^ ((3 : ℝ) / 2) *
        Real.exp (-1.958 * (π * √(2 * a * p.1) + π * √(2 * a * p.2))) *
        ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) := by
  obtain ⟨C3, hC3, hstrong⟩ := spinZ_eqL16_strong
  refine ⟨C3, hC3, fun {a} ha {Φ} hΦ {p} hp => ?_⟩
  have ha0 : 0 < a := by linarith
  have h1 : (1 : ℝ) ≤ (1 + p.1 / a) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by linarith [div_nonneg hp.1 ha0.le]) (by norm_num)
  have h2 : (1 : ℝ) ≤ (1 + p.2 / a) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by linarith [div_nonneg hp.2.1 ha0.le]) (by norm_num)
  have hμ_nn : 0 ≤ ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  calc |spinEvalT Φ p|
      ≤ C3 * a ^ 2 * Real.exp (-1.958 * (π * √(2 * a * p.1) + π * √(2 * a * p.2))) *
          ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) := hstrong ha hΦ hp
    _ = C3 * a ^ 2 * 1 * 1 *
          Real.exp (-1.958 * (π * √(2 * a * p.1) + π * √(2 * a * p.2))) *
          ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) := by ring
    _ ≤ C3 * a ^ 2 * (1 + p.1 / a) ^ ((3 : ℝ) / 2) * (1 + p.2 / a) ^ ((3 : ℝ) / 2) *
          Real.exp (-1.958 * (π * √(2 * a * p.1) + π * √(2 * a * p.2))) *
          ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) := by gcongr

/-! ### Verification checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.h8ShiftOp_triple_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.h8ShiftOp_triple_sum_eq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL16_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL16_strong

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL16

end FormalResearch.ModularBootstrap.Spin.SpinZ
