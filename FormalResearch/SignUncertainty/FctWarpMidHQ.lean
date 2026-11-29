/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidHQNear

/-!
# Middle band: the Hadamard quotient is a symbol-type amplitude (`fct:warp-mid`, quotient step)

Leaf module for `fct:warp-asymp` (2).  For `A ∈ C⁴((0,∞))` with `A(u₀) = 0` and
`‖A^{(r)}(u)‖ ≤ E u^{a-r} max(u,u₀)^q` (`r ≤ 4`, `q ≥ 2`):

* `midHQ_jets`: the Hadamard quotient `B = A/(u² - u₀²)` (removable singularity at `u₀`, filled in by
  `B(u) = [∫₀¹ A'(u₀ + t(u-u₀)) dt]/(u+u₀)`) is `C³` and `‖B^{(r)}‖ ≤ C E u^{a-r} max(u,u₀)^{q-2}`
  (`r ≤ 3`), with `C = C(a,q)` independent of `u₀, E, A` (the bound is linear in `E`, so `K₄`-independent leading
  constants of `A` pass through);
* `midHQ_amp`: `u^{-1/2} B` is a `MidRem.MidAmp` amplitude with `σ = a - 1/2`.

Near `u₀` the integral representation is used, away from `u₀` (`u < u₀/2` or `u > 2u₀`) the closed-form
derivatives of `(u²-u₀²)⁻¹`.  Class: proved.  The jets of `μ - M₀` themselves are not here.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff


namespace FormalResearch.SignUncertainty
namespace MidHQ

lemma Rfrac {P d m : ℝ} {c : ℝ} {k s e : ℕ} (hm : 0 < m) (hc : 0 ≤ c) (hP : |P| ≤ c * m ^ k)
    (hd : 3 / 4 * m ^ 2 ≤ |d|) (hks : k + s = 2 * e) :
    |P * (d ^ e)⁻¹| ≤ c * (4 / 3) ^ e * (m ^ s)⁻¹ := by
  have hpos : 0 < 3 / 4 * m ^ 2 := by positivity
  have h1 : (|d| ^ e)⁻¹ ≤ ((3 / 4 * m ^ 2) ^ e)⁻¹ :=
    inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hd e)
  have h2 : ((3 / 4 * m ^ 2) ^ e)⁻¹ = (4 / 3) ^ e * (m ^ (k + s))⁻¹ := by
    have : m ^ (k + s) = (m ^ 2) ^ e := by rw [hks, pow_mul]
    rw [this, mul_pow]; field_simp; rw [← mul_pow]; norm_num
  rw [abs_mul, abs_inv, abs_pow]
  calc |P| * (|d| ^ e)⁻¹ ≤ (c * m ^ k) * ((4 / 3) ^ e * (m ^ (k + s))⁻¹) := by
        rw [← h2]; exact mul_le_mul hP h1 (by positivity) (by positivity)
    _ = c * (4 / 3) ^ e * (m ^ s)⁻¹ := by
        rw [pow_add]; field_simp

lemma Rseq_bound {u0 u m : ℝ} (hm : 0 < m) (hu : 0 < u) (hu0 : 0 < u0) (h1 : u ≤ m) (h2 : u0 ≤ m)
    (hd : 3 / 4 * m ^ 2 ≤ |u ^ 2 - u0 ^ 2|) (j : ℕ) (hj : j ≤ 3) :
    |Rseq u0 j u| ≤ 160 * (m ^ (j + 2))⁻¹ := by
  interval_cases j
  · have := Rfrac (P := 1) (d := u ^ 2 - u0 ^ 2) (c := 1) (k := 0) (s := 2) (e := 1) hm (by norm_num)
      (by simp) hd (by norm_num)
    simp only [Rseq, one_mul, pow_one] at this ⊢
    calc |(u ^ 2 - u0 ^ 2)⁻¹| ≤ 4 / 3 * (m ^ 2)⁻¹ := by simpa using this
      _ ≤ 160 * (m ^ (0 + 2))⁻¹ := by
        have : 0 < (m ^ 2)⁻¹ := by positivity
        simp only [zero_add]; nlinarith
  · have := Rfrac (P := -2 * u) (d := u ^ 2 - u0 ^ 2) (c := 2) (k := 1) (s := 3) (e := 2) hm
      (by norm_num) (by rw [pow_one]; exact abs_le.2 ⟨by linarith, by linarith⟩) hd (by norm_num)
    simp only [Rseq]
    calc _ ≤ 2 * (4 / 3) ^ 2 * (m ^ 3)⁻¹ := this
      _ ≤ 160 * (m ^ (1 + 2))⁻¹ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · have hu2 : u ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hu.le h1 2
    have hv2 : u0 ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hu0.le h2 2
    have := Rfrac (P := 6 * u ^ 2 + 2 * u0 ^ 2) (d := u ^ 2 - u0 ^ 2) (c := 8) (k := 2) (s := 4) (e := 3)
      hm (by norm_num) (by rw [abs_of_nonneg (by positivity)]; nlinarith) hd (by norm_num)
    simp only [Rseq]
    calc _ ≤ 8 * (4 / 3) ^ 3 * (m ^ 4)⁻¹ := this
      _ ≤ 160 * (m ^ (2 + 2))⁻¹ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · have hu3 : u ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ hu.le h1 3
    have hv2 : u0 ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hu0.le h2 2
    have hP : |(-24 * u ^ 3 - 24 * u * u0 ^ 2)| ≤ 48 * m ^ 3 := by
      rw [show (-24 * u ^ 3 - 24 * u * u0 ^ 2) = -(24 * u ^ 3 + 24 * u * u0 ^ 2) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
      nlinarith [mul_le_mul h1 hv2 (by positivity) hm.le]
    have := Rfrac (P := -24 * u ^ 3 - 24 * u * u0 ^ 2) (d := u ^ 2 - u0 ^ 2) (c := 48) (k := 3) (s := 5)
      (e := 4) hm (by norm_num) hP hd (by norm_num)
    simp only [Rseq]
    calc _ ≤ 48 * (4 / 3) ^ 4 * (m ^ 5)⁻¹ := this
      _ ≤ 160 * (m ^ (3 + 2))⁻¹ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end MidHQ
end FormalResearch.SignUncertainty

namespace FormalResearch.SignUncertainty
namespace MidHQ

lemma far_ineq {u0 u : ℝ} (hu0 : 0 < u0) (hu : 0 < u) (hfar : u < u0 / 2 ∨ 2 * u0 < u) :
    3 / 4 * (max u u0) ^ 2 ≤ |u ^ 2 - u0 ^ 2| := by
  rcases hfar with h | h
  · rw [max_eq_right (by linarith), abs_of_neg (by nlinarith)]; nlinarith
  · rw [max_eq_left (by linarith), abs_of_pos (by nlinarith)]; nlinarith

lemma far_term_ineq {a q m u : ℝ} (hm : 0 < m) (hu : 0 < u) (hum : u ≤ m) {r i : ℕ} (hir : i ≤ r) :
    u ^ (a - (i : ℝ)) * m ^ q * (m ^ (r - i + 2))⁻¹ ≤ u ^ (a - (r : ℝ)) * m ^ (q - 2) := by
  have h1 : u ^ (a - (i : ℝ)) = u ^ (a - (r : ℝ)) * u ^ ((r - i : ℕ) : ℝ) := by
    rw [← Real.rpow_add hu]; congr 1; rw [Nat.cast_sub hir]; ring
  have h2 : u ^ ((r - i : ℕ) : ℝ) ≤ m ^ (r - i) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hu.le hum _
  have h3 : m ^ q * (m ^ (r - i + 2))⁻¹ * m ^ (r - i) = m ^ (q - 2) := by
    rw [Real.rpow_sub hm, Real.rpow_two, pow_add]; field_simp
  calc u ^ (a - (i : ℝ)) * m ^ q * (m ^ (r - i + 2))⁻¹
      = u ^ (a - (r : ℝ)) * u ^ ((r - i : ℕ) : ℝ) * (m ^ q * (m ^ (r - i + 2))⁻¹) := by rw [h1]; ring
    _ ≤ u ^ (a - (r : ℝ)) * m ^ (r - i) * (m ^ q * (m ^ (r - i + 2))⁻¹) := by
        gcongr
    _ = u ^ (a - (r : ℝ)) * (m ^ q * (m ^ (r - i + 2))⁻¹ * m ^ (r - i)) := by ring
    _ = _ := by rw [h3]

end MidHQ
end FormalResearch.SignUncertainty

namespace FormalResearch.SignUncertainty
namespace MidHQ

lemma far_bound (a q : ℝ) {u0 E : ℝ} (hu0 : 0 < u0) (hE : 0 ≤ E) {A : ℝ → ℂ}
    (hA : ContDiffOn ℝ 4 A (Ioi 0))
    (hbd : ∀ r : ℕ, r ≤ 4 → ∀ u : ℝ, 0 < u →
      ‖iteratedDeriv r A u‖ ≤ E * u ^ (a - r) * max u u0 ^ q)
    (hid : ∀ x : ℝ, 0 < x → A x = ((x ^ 2 - u0 ^ 2 : ℝ) : ℂ) * hqB u0 A x)
    {u : ℝ} (hu : 0 < u) (hfar : u < u0 / 2 ∨ 2 * u0 < u) {r : ℕ} (hr : r ≤ 3) :
    ‖iteratedDeriv r (hqB u0 A) u‖ ≤ 1280 * E * (u ^ (a - r) * max u u0 ^ (q - 2)) := by
  set m : ℝ := max u u0 with hmdef
  have hm : 0 < m := lt_max_of_lt_left hu
  have hum : u ≤ m := le_max_left _ _
  have hu0m : u0 ≤ m := le_max_right _ _
  have hd := far_ineq hu0 hu hfar
  have hVopen : IsOpen {x : ℝ | 0 < x ∧ (x < u0 / 2 ∨ 2 * u0 < x)} := by
    have h1 : IsOpen {x : ℝ | x < u0 / 2} := isOpen_Iio
    have h2 : IsOpen {x : ℝ | 2 * u0 < x} := isOpen_Ioi
    have h3 : IsOpen {x : ℝ | 0 < x} := isOpen_Ioi
    exact h3.inter (h1.union h2)
  have huV : u ∈ {x : ℝ | 0 < x ∧ (x < u0 / 2 ∨ 2 * u0 < x)} := ⟨hu, hfar⟩
  set Rc : ℝ → ℂ := fun x => (((x ^ 2 - u0 ^ 2)⁻¹ : ℝ) : ℂ) with hRc
  have hev : hqB u0 A =ᶠ[𝓝 u] fun x => A x * Rc x := by
    filter_upwards [hVopen.mem_nhds huV] with x hx
    have hxd : x ^ 2 - u0 ^ 2 ≠ 0 := by
      have := far_ineq hu0 hx.1 hx.2
      intro h0
      rw [h0, abs_zero] at this
      have hmx : 0 < max x u0 := lt_max_of_lt_left hx.1
      nlinarith [pow_pos hmx 2]
    have h1 := hid x hx.1
    have hxd' : (((x ^ 2 - u0 ^ 2 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hxd
    show hqB u0 A x = A x * Rc x
    rw [hRc]; simp only []
    rw [Complex.ofReal_inv, h1]
    field_simp
  rw [hev.iteratedDeriv_eq]
  have hfA : ContDiffAt ℝ r A u :=
    ((hA.contDiffAt (isOpen_Ioi.mem_nhds hu)).of_le (by exact_mod_cast (by omega : r ≤ 4)))
  have hdne : u ^ 2 - u0 ^ 2 ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hd
    nlinarith [pow_pos hm 2]
  have hR0 : ContDiffAt ℝ r (fun x : ℝ => (x ^ 2 - u0 ^ 2)⁻¹) u :=
    ((contDiffAt_id.pow 2).sub contDiffAt_const).inv hdne
  have hfR : ContDiffAt ℝ r Rc u :=
    (Complex.ofRealCLM.contDiff (n := r)).contDiffAt.comp u hR0
  rw [show (fun x => A x * Rc x) = A * Rc from rfl, iteratedDeriv_mul hfA hfR]
  have hterm : ∀ i ∈ Finset.range (r + 1),
      ‖(r.choose i : ℂ) * iteratedDeriv i A u * iteratedDeriv (r - i) Rc u‖ ≤
        (r.choose i : ℝ) * (160 * E * (u ^ (a - (r : ℝ)) * m ^ (q - 2))) := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hAi := hbd i (by omega) u hu
    have hRi : ‖iteratedDeriv (r - i) Rc u‖ ≤ 160 * (m ^ (r - i + 2))⁻¹ := by
      have hcd : ContDiffAt ℝ ((r - i : ℕ)) (fun x : ℝ => (x ^ 2 - u0 ^ 2)⁻¹) u :=
        ((contDiffAt_id.pow 2).sub contDiffAt_const).inv hdne
      have h1 := FctSymA.norm_iteratedDeriv_ofReal (fun x : ℝ => (x ^ 2 - u0 ^ 2)⁻¹) (r - i) u hcd
      have h2 := Rseq_iteratedDeriv u0 (r - i) (by omega) u hdne
      rw [hRc, h1, h2, Real.norm_eq_abs]
      exact Rseq_bound hm hu hu0 hum hu0m hd (r - i) (by omega)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hk := far_term_ineq (a := a) (q := q) hm hu hum hir
    calc (r.choose i : ℝ) * ‖iteratedDeriv i A u‖ * ‖iteratedDeriv (r - i) Rc u‖
        ≤ (r.choose i : ℝ) * (E * u ^ (a - (i : ℝ)) * m ^ q) * (160 * (m ^ (r - i + 2))⁻¹) := by
          gcongr
      _ = (r.choose i : ℝ) * (160 * E * (u ^ (a - (i : ℝ)) * m ^ q * (m ^ (r - i + 2))⁻¹)) := by ring
      _ ≤ (r.choose i : ℝ) * (160 * E * (u ^ (a - (r : ℝ)) * m ^ (q - 2))) := by gcongr
  calc _ ≤ ∑ i ∈ Finset.range (r + 1), ‖(r.choose i : ℂ) * iteratedDeriv i A u *
        iteratedDeriv (r - i) Rc u‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (160 * E * (u ^ (a - (r : ℝ)) * m ^ (q - 2))) :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ r * (160 * E * (u ^ (a - (r : ℝ)) * m ^ (q - 2))) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    _ ≤ 8 * (160 * E * (u ^ (a - (r : ℝ)) * m ^ (q - 2))) := by
        have : (2 : ℝ) ^ r ≤ 8 := by
          calc (2 : ℝ) ^ r ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hr
            _ = 8 := by norm_num
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = 1280 * E * (u ^ (a - r) * m ^ (q - 2)) := by ring

end MidHQ
end FormalResearch.SignUncertainty

namespace FormalResearch.SignUncertainty
namespace MidHQ

/-- **Hadamard quotient jets** (`fct:warp-mid`, Newton remainder, quotient step).  Let `A ∈ C⁴((0,∞))`
vanish at `u₀ > 0` with `‖A^{(r)}(u)‖ ≤ E u^{a-r} max(u,u₀)^q` (`r ≤ 4`, `q ≥ 2`).  Then there is a
`C³` function `B` with `A(u) = (u² - u₀²) B(u)` on `(0,∞)` (the removable singularity at `u₀` is filled in) and
`‖B^{(r)}(u)‖ ≤ C E u^{a-r} max(u,u₀)^{q-2}` (`r ≤ 3`) with `C = C(a,q)` independent of `u₀`, `E`, `A`.
Class: proved. -/
theorem midHQ_jets (a q : ℝ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u0 E : ℝ} {A : ℝ → ℂ}, 0 < u0 → 0 ≤ E → ContDiffOn ℝ 4 A (Ioi 0) →
      A u0 = 0 →
      (∀ r : ℕ, r ≤ 4 → ∀ u : ℝ, 0 < u → ‖iteratedDeriv r A u‖ ≤ E * u ^ (a - r) * max u u0 ^ q) →
      ∃ B : ℝ → ℂ, ContDiffOn ℝ 3 B (Ioi 0) ∧
        (∀ u : ℝ, 0 < u → A u = ((u ^ 2 - u0 ^ 2 : ℝ) : ℂ) * B u) ∧
        ∀ r : ℕ, r ≤ 3 → ∀ u : ℝ, 0 < u →
          ‖iteratedDeriv r B u‖ ≤ C * E * (u ^ (a - r) * max u u0 ^ (q - 2)) := by
  refine ⟨max (24 * (2 : ℝ) ^ (|a| + 4 + q) * (2 : ℝ) ^ (|a| + 3)) 1280, le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro u0 E A hu0 hE hA hA0 hbd
  have hcdΦ : ContDiffOn ℝ 3 (phiInt u0 0 (deriv A)) (Ioi 0) := by
    have hd : ContDiffOn ℝ 3 (deriv A) (Ioi 0) := hA.deriv_of_isOpen isOpen_Ioi (m := 3) (by norm_num)
    exact_mod_cast phiInt_contDiffOn hu0 3 0 (deriv A) (by exact_mod_cast hd)
  have hcdS : ContDiffOn ℝ 3 (hqS u0) (Ioi 0) := fun x hx =>
    (hqS_contDiffAt hu0 hx 3).contDiffWithinAt
  have hid : ∀ x : ℝ, 0 < x → A x = ((x ^ 2 - u0 ^ 2 : ℝ) : ℂ) * hqB u0 A x := by
    intro x hx
    rw [hq_ftc hu0 hA hA0 hx]
    unfold hqB hqS
    have hne : ((x + u0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : x + u0 ≠ 0)
    push_cast at hne ⊢
    field_simp
    ring
  refine ⟨hqB u0 A, hcdΦ.mul hcdS, hid, ?_⟩
  intro r hr u hu
  have hpos : 0 ≤ E * (u ^ (a - (r : ℝ)) * max u u0 ^ (q - 2)) := by positivity
  rcases le_or_gt (u0 / 2) u with h1 | h1
  · rcases le_or_gt u (2 * u0) with h2 | h2
    · have := near_bound a q hq hu0 hE hA hbd h1 h2 hr
      calc _ ≤ 24 * (2 : ℝ) ^ (|a| + 4 + q) * (2 : ℝ) ^ (|a| + 3) * E *
            (u ^ (a - r) * max u u0 ^ (q - 2)) := this
        _ = (24 * (2 : ℝ) ^ (|a| + 4 + q) * (2 : ℝ) ^ (|a| + 3)) * (E * (u ^ (a - r) * max u u0 ^ (q - 2))) := by ring
        _ ≤ max (24 * (2 : ℝ) ^ (|a| + 4 + q) * (2 : ℝ) ^ (|a| + 3)) 1280 * (E * (u ^ (a - r) * max u u0 ^ (q - 2))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
        _ = _ := by ring
    · have := far_bound a q hu0 hE hA hbd hid hu (Or.inr h2) hr
      calc _ ≤ 1280 * E * (u ^ (a - r) * max u u0 ^ (q - 2)) := this
        _ = 1280 * (E * (u ^ (a - r) * max u u0 ^ (q - 2))) := by ring
        _ ≤ max (24 * (2 : ℝ) ^ (|a| + 4 + q) * (2 : ℝ) ^ (|a| + 3)) 1280 * (E * (u ^ (a - r) * max u u0 ^ (q - 2))) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hpos
        _ = _ := by ring
  · have := far_bound a q hu0 hE hA hbd hid hu (Or.inl h1) hr
    calc _ ≤ 1280 * E * (u ^ (a - r) * max u u0 ^ (q - 2)) := this
      _ = 1280 * (E * (u ^ (a - r) * max u u0 ^ (q - 2))) := by ring
      _ ≤ max (24 * (2 : ℝ) ^ (|a| + 4 + q) * (2 : ℝ) ^ (|a| + 3)) 1280 * (E * (u ^ (a - r) * max u u0 ^ (q - 2))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hpos
      _ = _ := by ring

/-- info: 'FormalResearch.SignUncertainty.MidHQ.midHQ_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midHQ_jets

end MidHQ
end FormalResearch.SignUncertainty

namespace FormalResearch.SignUncertainty
namespace MidHQ

/-- Coefficients of the derivatives of `x ↦ x^{-1/2}`. -/
noncomputable def cseq : ℕ → ℝ
  | 0 => 1
  | j + 1 => cseq j * (-(1 / 2 : ℝ) - j)

lemma cseq_abs_le (j : ℕ) (hj : j ≤ 3) : |cseq j| ≤ 2 := by
  interval_cases j <;> norm_num [cseq]

lemma wseq_hasDeriv (j : ℕ) : ∀ x ∈ Ioi (0 : ℝ),
    HasDerivAt (fun x : ℝ => cseq j * x ^ (-(1 / 2 : ℝ) - j))
      (cseq (j + 1) * x ^ (-(1 / 2 : ℝ) - (j + 1 : ℕ))) x := by
  intro x hx
  have hx0 : 0 < x := hx
  have h := (Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2 : ℝ) - j) (Or.inl hx0.ne')).const_mul (cseq j)
  refine h.congr_deriv ?_
  simp only [cseq]
  rw [show -(1 / 2 : ℝ) - j - 1 = -(1 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ) by push_cast; ring]
  ring

lemma wseq_iteratedDeriv (j : ℕ) (hj : j ≤ 3) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) x = cseq j * x ^ (-(1 / 2 : ℝ) - j) := by
  have := iterD_seq (U := Ioi (0 : ℝ)) isOpen_Ioi (fun j x => cseq j * x ^ (-(1 / 2 : ℝ) - j)) 3
    (fun j _ x hx => by simpa using wseq_hasDeriv j x hx) j hj x hx
  simpa [cseq] using this

lemma wseq_contDiffAt {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ContDiffAt ℝ n (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) x :=
  (Real.contDiffAt_rpow_const_of_ne hx.ne')

end MidHQ
end FormalResearch.SignUncertainty

namespace FormalResearch.SignUncertainty
namespace MidHQ

/-- Multiplying a Hadamard quotient by `u^{-1/2}` gives a `MidAmp` amplitude. -/
theorem midHQ_amp (a p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u0 D : ℝ} {B : ℝ → ℂ}, 0 ≤ D → ContDiffOn ℝ 3 B (Ioi 0) →
      (∀ r : ℕ, r ≤ 3 → ∀ u : ℝ, 0 < u →
        ‖iteratedDeriv r B u‖ ≤ D * (u ^ (a - r) * max u u0 ^ p)) →
      MidRem.MidAmp u0 (C * D) p (a - 1 / 2) (fun u => ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * B u) := by
  refine ⟨16, by norm_num, ?_⟩
  intro u0 D B hD hB hbd
  have hcdW : ContDiffOn ℝ 3 (fun u : ℝ => ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) (Ioi 0) := fun x hx =>
    ((Complex.ofRealCLM.contDiff (n := 3)).contDiffAt.comp x (wseq_contDiffAt hx 3)).contDiffWithinAt
  refine ⟨hcdW.mul hB, ?_⟩
  intro r hr u hu
  have hfW : ContDiffAt ℝ r (fun u : ℝ => ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) u :=
    (Complex.ofRealCLM.contDiff (n := r)).contDiffAt.comp u (wseq_contDiffAt hu r)
  have hfB : ContDiffAt ℝ r B u :=
    (hB.contDiffAt (isOpen_Ioi.mem_nhds hu)).of_le (by exact_mod_cast hr)
  rw [iteratedDeriv_fun_mul hfW hfB]
  set m : ℝ := max u u0
  have hterm : ∀ i ∈ Finset.range (r + 1),
      ‖(r.choose i : ℂ) * iteratedDeriv i (fun u : ℝ => ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) u *
        iteratedDeriv (r - i) B u‖ ≤
        (r.choose i : ℝ) * (2 * D * (u ^ (a - 1 / 2 - (r : ℝ)) * m ^ p)) := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcd : ContDiffAt ℝ i (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) u := wseq_contDiffAt hu i
    have h1 := FctSymA.norm_iteratedDeriv_ofReal (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) i u hcd
    have h2 := wseq_iteratedDeriv i (by omega) hu
    have hW : ‖iteratedDeriv i (fun u : ℝ => ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) u‖ ≤
        2 * u ^ (-(1 / 2 : ℝ) - i) := by
      rw [h1, h2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.le _)]
      exact mul_le_mul_of_nonneg_right (cseq_abs_le i (by omega)) (Real.rpow_nonneg hu.le _)
    have hBi := hbd (r - i) (by omega) u hu
    have hexp : u ^ (-(1 / 2 : ℝ) - i) * u ^ (a - ((r - i : ℕ) : ℝ)) = u ^ (a - 1 / 2 - (r : ℝ)) := by
      rw [← Real.rpow_add hu]; congr 1; rw [Nat.cast_sub hir]; ring
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    calc (r.choose i : ℝ) * ‖iteratedDeriv i (fun u : ℝ => ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) u‖ *
          ‖iteratedDeriv (r - i) B u‖
        ≤ (r.choose i : ℝ) * (2 * u ^ (-(1 / 2 : ℝ) - i)) * (D * (u ^ (a - ((r - i : ℕ) : ℝ)) * m ^ p)) := by
          gcongr
      _ = (r.choose i : ℝ) * (2 * D * ((u ^ (-(1 / 2 : ℝ) - i) * u ^ (a - ((r - i : ℕ) : ℝ))) * m ^ p)) := by ring
      _ = _ := by rw [hexp]
  calc _ ≤ ∑ i ∈ Finset.range (r + 1), ‖(r.choose i : ℂ) *
        iteratedDeriv i (fun u : ℝ => ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) u * iteratedDeriv (r - i) B u‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (2 * D * (u ^ (a - 1 / 2 - (r : ℝ)) * m ^ p)) :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ r * (2 * D * (u ^ (a - 1 / 2 - (r : ℝ)) * m ^ p)) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    _ ≤ 8 * (2 * D * (u ^ (a - 1 / 2 - (r : ℝ)) * m ^ p)) := by
        have : (2 : ℝ) ^ r ≤ 8 := by
          calc (2 : ℝ) ^ r ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hr
            _ = 8 := by norm_num
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = 16 * D * u ^ (a - 1 / 2 - (r : ℝ)) * m ^ p := by ring

/-- info: 'FormalResearch.SignUncertainty.MidHQ.midHQ_amp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midHQ_amp

end MidHQ
end FormalResearch.SignUncertainty
