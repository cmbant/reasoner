/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHomotopyJets

/-!
# Middle band: two-scale chain rule for a function of `Y = b u²` (`fct:warp-mid`, `fct:dJ-jets`)

Leaf module for `fct:warp-asymp` (2).  `wj_chain4`: if `g ∈ C⁴(Y_int)`, `g(0) = 0` and
`|g^{(k)}(y)| ≤ B max(y, A)^{4-k}` (`k ≤ 4`, `0 ≤ y`), then for `Y(u) = b u²` with `b Y`-range inside `Y_int`
`|(g ∘ Y)^{(r)}(u)| ≤ 76 B b max(A, b u²)³ u^{2-r}` (`0 < u`, `r ≤ 4`).
This is the two-scale form (`A` independent of `u`) of the jets of `δJ = J₁ - J₀` used by the weighted-jet
class `MidWJ.WJ` on the whole middle band.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace FormalResearch.SignUncertainty

lemma cd_iter_open {g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (h : ContDiffOn ℝ 4 g s) :
    ∀ k : ℕ, k ≤ 4 → ContDiffOn ℝ ((4 - k : ℕ) : WithTop ℕ∞) (iteratedDeriv k g) s := by
  intro k
  induction k with
  | zero => intro _; simpa using h
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    have hsplit : ((4 - k : ℕ) : WithTop ℕ∞) = (((4 - (k + 1) : ℕ) : ℕ∞) + 1 : ℕ∞) := by
      have hn : 4 - k = (4 - (k + 1)) + 1 := by omega
      rw [hn]; push_cast; rfl
    rw [hsplit] at hprev
    have hd := hprev.derivWithin (m := ((4 - (k + 1) : ℕ) : ℕ∞)) hs.uniqueDiffOn
      (by rw [← WithTop.coe_one, ← WithTop.coe_add])
    have hcongr : EqOn (derivWithin (iteratedDeriv k g) s) (iteratedDeriv (k + 1) g) s :=
      fun z hz => by rw [iteratedDeriv_succ, derivWithin_of_isOpen hs hz]
    exact (hd.congr fun z hz => (hcongr hz).symm).of_le (by norm_cast)

lemma hasDerivAt_iter_open {g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (h : ContDiffOn ℝ 4 g s)
    {k : ℕ} (hk : k ≤ 3) {y : ℝ} (hy : y ∈ s) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g y) y := by
  have hc := (cd_iter_open hs h k (by omega)).contDiffAt (hs.mem_nhds hy)
  have := (hc.differentiableAt (by exact_mod_cast (by omega : 4 - k ≠ 0))).hasDerivAt
  rwa [← iteratedDeriv_succ] at this

/-- Pointwise bound on `g` itself from `g(0) = 0` and the bound on `g'`. -/
lemma chain_g0_bound {g : ℝ → ℝ} {B A y : ℝ} (hB : 0 ≤ B) (hA : 0 < A) (hy0 : 0 ≤ y)
    (hcd : ContDiffOn ℝ 4 g (Ioo (-(1 / 5) : ℝ) (36 / 10))) (hy : y ∈ Ioo (-(1 / 5) : ℝ) (36 / 10))
    (hg0 : g 0 = 0)
    (hg_bd : ∀ k : ℕ, k ≤ 4 → ∀ y ∈ Ioo (-(1 / 5) : ℝ) (36 / 10), 0 ≤ y →
      |iteratedDeriv k g y| ≤ B * max y A ^ (4 - k)) :
    |g y| ≤ B * max y A ^ 3 * y := by
  have hopen : IsOpen (Ioo (-(1 / 5) : ℝ) (36 / 10)) := isOpen_Ioo
  have hder : ∀ x ∈ Icc (0 : ℝ) y, HasDerivAt g (iteratedDeriv 1 g x) x := by
    intro x hx
    have hxI : x ∈ Ioo (-(1 / 5) : ℝ) (36 / 10) := ⟨by linarith [hx.1], by linarith [hx.2, hy.2]⟩
    have := hasDerivAt_iter_open hopen hcd (k := 0) (by norm_num) hxI
    simpa using this
  have hbd : ∀ x ∈ Icc (0 : ℝ) y, ‖iteratedDeriv 1 g x‖ ≤ B * max y A ^ 3 := by
    intro x hx
    have hxI : x ∈ Ioo (-(1 / 5) : ℝ) (36 / 10) := ⟨by linarith [hx.1], by linarith [hx.2, hy.2]⟩
    rw [Real.norm_eq_abs]
    refine (hg_bd 1 (by norm_num) x hxI hx.1).trans ?_
    have : max x A ≤ max y A := max_le_max hx.2 le_rfl
    have hm : 0 ≤ max x A := le_trans hA.le (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm this 3) hB
  have hmv := (convex_Icc (0 : ℝ) y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hder x hx).hasDerivWithinAt) hbd (left_mem_Icc.mpr hy0) (right_mem_Icc.mpr hy0)
  rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have : |y - 0| = y := by rw [sub_zero]; exact abs_of_nonneg hy0
  rw [this] at hmv
  linarith [hmv]

/-- **Two-scale chain rule** (see the module docstring). -/
theorem wj_chain4 {g : ℝ → ℝ} {B A b : ℝ} (hb : 0 < b) (hA : 0 < A) (hB : 0 ≤ B)
    (hcd : ContDiffOn ℝ 4 g (Ioo (-(1 / 5) : ℝ) (36 / 10))) (hg0 : g 0 = 0)
    (hg_bd : ∀ k : ℕ, k ≤ 4 → ∀ y ∈ Ioo (-(1 / 5) : ℝ) (36 / 10), 0 ≤ y →
      |iteratedDeriv k g y| ≤ B * max y A ^ (4 - k))
    {u : ℝ} (hu : 0 < u) (hbu : b * u ^ 2 < 36 / 10) {r : ℕ} (hr : r ≤ 4) :
    |iteratedDeriv r (fun u => g (b * u ^ 2)) u| ≤
      76 * B * b * max A (b * u ^ 2) ^ 3 * u ^ ((2 : ℝ) - r) := by
  have hopen : IsOpen (Ioo (-(1 / 5) : ℝ) (36 / 10)) := isOpen_Ioo
  set O : Set ℝ := {x : ℝ | b * x ^ 2 ∈ Ioo (-(1 / 5) : ℝ) (36 / 10)} with hO
  have hOopen : IsOpen O := hopen.preimage (by fun_prop)
  have huO : u ∈ O := ⟨by nlinarith [sq_nonneg u], hbu⟩
  set M : ℝ := max A (b * u ^ 2) with hM
  have hY0 : 0 ≤ b * u ^ 2 := by positivity
  have hMA : A ≤ M := le_max_left _ _
  have hMY : b * u ^ 2 ≤ M := le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le hA hMA
  -- the explicit derivative formulas
  let gk : ℕ → ℝ → ℝ := fun k => iteratedDeriv k g
  let G0 : ℝ → ℝ := fun x => g (b * x ^ 2)
  let G1 : ℝ → ℝ := fun x => gk 1 (b * x ^ 2) * (2 * b * x)
  let G2 : ℝ → ℝ := fun x => gk 2 (b * x ^ 2) * (2 * b * x) ^ 2 + gk 1 (b * x ^ 2) * (2 * b)
  let G3 : ℝ → ℝ := fun x => gk 3 (b * x ^ 2) * (2 * b * x) ^ 3 + gk 2 (b * x ^ 2) * (12 * b ^ 2 * x)
  let G4 : ℝ → ℝ := fun x => gk 4 (b * x ^ 2) * (2 * b * x) ^ 4 + gk 3 (b * x ^ 2) * (48 * b ^ 3 * x ^ 2) +
    gk 2 (b * x ^ 2) * (12 * b ^ 2)
  have hY : ∀ x : ℝ, HasDerivAt (fun x : ℝ => b * x ^ 2) (2 * b * x) x := fun x => by
    simpa [mul_comm, mul_assoc, mul_left_comm] using ((hasDerivAt_pow 2 x).const_mul b)
  have hcomp : ∀ k : ℕ, k ≤ 3 → ∀ x ∈ O,
      HasDerivAt (fun x : ℝ => gk k (b * x ^ 2)) (gk (k + 1) (b * x ^ 2) * (2 * b * x)) x := by
    intro k hk x hx
    exact (hasDerivAt_iter_open hopen hcd hk hx).comp x (hY x)
  have hd0 : ∀ x ∈ O, HasDerivAt G0 (G1 x) x := fun x hx => by
    simpa [G0, G1, gk] using hcomp 0 (by norm_num) x hx
  have h2b : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 2 * b * x) (2 * b) x := fun x => by
    simpa using (hasDerivAt_id x).const_mul (2 * b)
  have hd1 : ∀ x ∈ O, HasDerivAt G1 (G2 x) x := fun x hx => by
    have h1 := (hcomp 1 (by norm_num) x hx).mul (h2b x)
    refine h1.congr_deriv ?_
    simp only [G2, gk]; ring
  have hp : ∀ (n : ℕ) (x : ℝ), HasDerivAt (fun x : ℝ => (2 * b * x) ^ (n + 1))
      ((n + 1 : ℕ) * (2 * b * x) ^ n * (2 * b)) x := fun n x => by
    have := (hasDerivAt_pow (n + 1) (2 * b * x)).comp x (h2b x)
    simpa [Function.comp_def] using this
  have hd2 : ∀ x ∈ O, HasDerivAt G2 (G3 x) x := fun x hx => by
    have a1 := (hcomp 2 (by norm_num) x hx).mul (hp 1 x)
    have a2 := (hcomp 1 (by norm_num) x hx).mul_const (2 * b)
    refine (a1.add a2).congr_deriv ?_
    simp only [G3, gk]; push_cast; ring
  have hd3 : ∀ x ∈ O, HasDerivAt G3 (G4 x) x := fun x hx => by
    have a1 := (hcomp 3 (by norm_num) x hx).mul (hp 2 x)
    have h12 : HasDerivAt (fun x : ℝ => 12 * b ^ 2 * x) (12 * b ^ 2) x := by
      simpa using (hasDerivAt_id x).const_mul (12 * b ^ 2)
    have a2 := (hcomp 2 (by norm_num) x hx).mul h12
    refine (a1.add a2).congr_deriv ?_
    simp only [G4, gk]; push_cast; ring
  have hstep : ∀ (F F' : ℝ → ℝ) (k : ℕ), (∀ x ∈ O, HasDerivAt F (F' x) x) →
      (∀ x ∈ O, iteratedDeriv k G0 x = F x) → ∀ x ∈ O, iteratedDeriv (k + 1) G0 x = F' x := by
    intro F F' k hF hk x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k G0 =ᶠ[𝓝 x] F := by
      filter_upwards [hOopen.mem_nhds hx] with y hy using hk y hy
    rw [hev.deriv_eq]
    exact (hF x hx).deriv
  have e0 : ∀ x ∈ O, iteratedDeriv 0 G0 x = G0 x := fun x _ => by simp
  have e1 := hstep G0 G1 0 hd0 e0
  have e2 := hstep G1 G2 1 hd1 e1
  have e3 := hstep G2 G3 2 hd2 e2
  have e4 := hstep G3 G4 3 hd3 e3
  have hbd : ∀ k : ℕ, k ≤ 4 → |gk k (b * u ^ 2)| ≤ B * M ^ (4 - k) := by
    intro k hk
    simpa [gk, hM, max_comm] using hg_bd k hk (b * u ^ 2) ⟨huO.1, hbu⟩ hY0
  have hb0 : |gk 0 (b * u ^ 2)| ≤ B * M ^ 4 := by simpa using hbd 0 (by norm_num)
  have hb1 : |gk 1 (b * u ^ 2)| ≤ B * M ^ 3 := by simpa using hbd 1 (by norm_num)
  have hb2 : |gk 2 (b * u ^ 2)| ≤ B * M ^ 2 := by simpa using hbd 2 (by norm_num)
  have hb3 : |gk 3 (b * u ^ 2)| ≤ B * M := by simpa using hbd 3 (by norm_num)
  have hb4 : |gk 4 (b * u ^ 2)| ≤ B := by simpa using hbd 4 (by norm_num)
  have hBM : ∀ n : ℕ, 0 ≤ B * M ^ n := fun n => by positivity
  set t : ℝ := b * u ^ 2 with ht
  have ht0 : 0 ≤ t := hY0
  have htM : t ≤ M := hMY
  have hu1 : u⁻¹ * u = 1 := inv_mul_cancel₀ hu.ne'
  have hrpow : ∀ n : ℕ, (n : ℝ) ≤ 2 → u ^ ((2 : ℝ) - n) = u ^ (2 - n) := by
    intro n hn
    rw [← Real.rpow_natCast, Nat.cast_sub (by exact_mod_cast hn)]
    norm_num
  have hbM3 : 0 ≤ B * b * M ^ 3 := by positivity
  interval_cases r
  · -- r = 0
    rw [show iteratedDeriv 0 (fun u => g (b * u ^ 2)) u = G0 u by simp [G0]]
    have h0 := chain_g0_bound hB hA hY0 hcd ⟨huO.1, hbu⟩ hg0 hg_bd
    have : max t A = M := by rw [hM, max_comm]
    rw [this] at h0
    have e : u ^ ((2 : ℝ) - ((0 : ℕ) : ℝ)) = u ^ 2 := by norm_num
    rw [e]
    calc |G0 u| ≤ B * M ^ 3 * t := h0
      _ = B * b * M ^ 3 * u ^ 2 := by rw [ht]; ring
      _ ≤ 76 * B * b * M ^ 3 * u ^ 2 := by nlinarith [mul_nonneg hbM3 (sq_nonneg u)]
  · -- r = 1
    rw [show iteratedDeriv 1 (fun u => g (b * u ^ 2)) u = G1 u from e1 u huO]
    have e : u ^ ((2 : ℝ) - ((1 : ℕ) : ℝ)) = u := by norm_num
    rw [e]
    simp only [G1]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * b * u)]
    calc |gk 1 t| * (2 * b * u) ≤ B * M ^ 3 * (2 * b * u) := by gcongr
      _ ≤ 76 * B * b * M ^ 3 * u := by nlinarith [mul_nonneg hbM3 hu.le]
  · -- r = 2
    rw [show iteratedDeriv 2 (fun u => g (b * u ^ 2)) u = G2 u from e2 u huO]
    have e : u ^ ((2 : ℝ) - ((2 : ℕ) : ℝ)) = 1 := by norm_num
    rw [e, mul_one]
    simp only [G2]
    have s1 : |gk 2 t * (2 * b * u) ^ 2| ≤ B * M ^ 2 * (4 * b * t) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * b * u) ^ 2)]
      calc |gk 2 t| * (2 * b * u) ^ 2 ≤ B * M ^ 2 * (2 * b * u) ^ 2 := by gcongr
        _ = B * M ^ 2 * (4 * b * t) := by rw [ht]; ring
    have s2 : |gk 1 t * (2 * b)| ≤ B * M ^ 3 * (2 * b) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * b)]
      gcongr
    calc |gk 2 t * (2 * b * u) ^ 2 + gk 1 t * (2 * b)| ≤ _ := abs_add_le _ _
      _ ≤ B * M ^ 2 * (4 * b * t) + B * M ^ 3 * (2 * b) := add_le_add s1 s2
      _ ≤ B * M ^ 2 * (4 * b * M) + B * M ^ 3 * (2 * b) := by gcongr
      _ ≤ 76 * B * b * M ^ 3 := by nlinarith [hbM3]
  · -- r = 3
    rw [show iteratedDeriv 3 (fun u => g (b * u ^ 2)) u = G3 u from e3 u huO]
    have e : u ^ ((2 : ℝ) - ((3 : ℕ) : ℝ)) = u⁻¹ := by
      rw [show (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [e]
    simp only [G3]
    have s1 : |gk 3 t * (2 * b * u) ^ 3| ≤ B * M * (8 * b ^ 2 * u * t) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * b * u) ^ 3)]
      calc |gk 3 t| * (2 * b * u) ^ 3 ≤ B * M * (2 * b * u) ^ 3 := by gcongr
        _ = B * M * (8 * b ^ 2 * u * t) := by rw [ht]; ring
    have s2 : |gk 2 t * (12 * b ^ 2 * u)| ≤ B * M ^ 2 * (12 * b ^ 2 * u) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 12 * b ^ 2 * u)]
      gcongr
    have key : b ^ 2 * u * M ^ 2 ≤ b * M ^ 3 * u⁻¹ := by
      have : b ^ 2 * u * M ^ 2 = (b * M ^ 2 * t) * u⁻¹ := by
        rw [ht]; field_simp
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc b * M ^ 2 * t ≤ b * M ^ 2 * M := by gcongr
        _ = b * M ^ 3 := by ring
    calc |gk 3 t * (2 * b * u) ^ 3 + gk 2 t * (12 * b ^ 2 * u)| ≤ _ := abs_add_le _ _
      _ ≤ B * M * (8 * b ^ 2 * u * t) + B * M ^ 2 * (12 * b ^ 2 * u) := add_le_add s1 s2
      _ ≤ B * M * (8 * b ^ 2 * u * M) + B * M ^ 2 * (12 * b ^ 2 * u) := by gcongr
      _ = 20 * B * (b ^ 2 * u * M ^ 2) := by ring
      _ ≤ 20 * B * (b * M ^ 3 * u⁻¹) := by gcongr
      _ ≤ 76 * B * b * M ^ 3 * u⁻¹ := by
          have : 0 ≤ B * b * M ^ 3 * u⁻¹ := by positivity
          nlinarith [this]
  · -- r = 4
    rw [show iteratedDeriv 4 (fun u => g (b * u ^ 2)) u = G4 u from e4 u huO]
    have e : u ^ ((2 : ℝ) - ((4 : ℕ) : ℝ)) = (u ^ 2)⁻¹ := by
      rw [show (2 : ℝ) - ((4 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.le,
        Real.rpow_natCast]
    rw [e]
    simp only [G4]
    have s1 : |gk 4 t * (2 * b * u) ^ 4| ≤ B * (16 * b ^ 2 * t ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * b * u) ^ 4)]
      calc |gk 4 t| * (2 * b * u) ^ 4 ≤ B * (2 * b * u) ^ 4 := by gcongr
        _ = B * (16 * b ^ 2 * t ^ 2) := by rw [ht]; ring
    have s2 : |gk 3 t * (48 * b ^ 3 * u ^ 2)| ≤ B * M * (48 * b ^ 2 * t) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 48 * b ^ 3 * u ^ 2)]
      calc |gk 3 t| * (48 * b ^ 3 * u ^ 2) ≤ B * M * (48 * b ^ 3 * u ^ 2) := by gcongr
        _ = B * M * (48 * b ^ 2 * t) := by rw [ht]; ring
    have s3 : |gk 2 t * (12 * b ^ 2)| ≤ B * M ^ 2 * (12 * b ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 12 * b ^ 2)]
      gcongr
    have key : b ^ 2 * M ^ 2 ≤ b * M ^ 3 * (u ^ 2)⁻¹ := by
      have : b ^ 2 * M ^ 2 = (b * M ^ 2 * t) * (u ^ 2)⁻¹ := by
        rw [ht]; field_simp
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc b * M ^ 2 * t ≤ b * M ^ 2 * M := by gcongr
        _ = b * M ^ 3 := by ring
    calc |gk 4 t * (2 * b * u) ^ 4 + gk 3 t * (48 * b ^ 3 * u ^ 2) + gk 2 t * (12 * b ^ 2)|
        ≤ |gk 4 t * (2 * b * u) ^ 4| + |gk 3 t * (48 * b ^ 3 * u ^ 2)| + |gk 2 t * (12 * b ^ 2)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ B * (16 * b ^ 2 * t ^ 2) + B * M * (48 * b ^ 2 * t) + B * M ^ 2 * (12 * b ^ 2) :=
          add_le_add (add_le_add s1 s2) s3
      _ ≤ B * (16 * b ^ 2 * M ^ 2) + B * M * (48 * b ^ 2 * M) + B * M ^ 2 * (12 * b ^ 2) := by
          gcongr
      _ = 76 * B * (b ^ 2 * M ^ 2) := by ring
      _ ≤ 76 * B * (b * M ^ 3 * (u ^ 2)⁻¹) := by gcongr
      _ = 76 * B * b * M ^ 3 * (u ^ 2)⁻¹ := by ring

/-- info: 'FormalResearch.SignUncertainty.wj_chain4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wj_chain4

end FormalResearch.SignUncertainty
