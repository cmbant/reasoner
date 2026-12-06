module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6LogReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Cut

/-!
# FIVE-U package E8, part 69: logarithmic interpolation of two `LogReg` functions with a scaled cutoff

`logReg_interp`: if `L_m`, `L_s` are `LogReg` (constant `C`) and `|L_m - L_s| ≤ B_D` on `[M, 2M]`, then
`L = L_s + θ(a/M)(L_m - L_s)` (`θ = thetaCut`, `= 1` for `a ≤ M`, `= 0` for `a ≥ 2M`; `L` is a convex combination of `L_m`, `L_s` pointwise) is `LogReg` with constant `3C + B B_D + 4 B C`
(`B` an absolute constant from `thetaScale_jet`), equal to `L_m` on `a ≤ M` and to `L_s` on `a ≥ 2M`.
The log-ratio is only needed on the join region, as a bound (not a smallness).  Class: proved.
-/

@[expose] public section

open Set Filter

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperE1 UpperE6

lemma thS1_eq_zero {N : ℝ} (_hN : 0 < N) {a : ℝ} (h : a < N ∨ 2 * N < a)
    (hd : HasDerivAt (UpperE1.thS N) (UpperE1.thS1 N a) a)
    (h1 : ∀ a : ℝ, a ≤ N → UpperE1.thS N a = 1) (h2 : ∀ a : ℝ, 2 * N ≤ a → UpperE1.thS N a = 0) :
    UpperE1.thS1 N a = 0 := by
  rcases h with h | h
  · have hev : UpperE1.thS N =ᶠ[nhds a] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with x hx using h1 x hx.le
    exact hd.unique (hasDerivAt_const a (1 : ℝ) |>.congr_of_eventuallyEq hev)
  · have hev : UpperE1.thS N =ᶠ[nhds a] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with x hx using h2 x hx.le
    exact hd.unique (hasDerivAt_const a (0 : ℝ) |>.congr_of_eventuallyEq hev)

theorem logReg_interp : ∃ B : ℝ, 0 < B ∧ ∀ (Lm Lm1 Lm2 Ls Ls1 Ls2 : ℝ → ℝ) (C BD M : ℝ), LogReg Lm Lm1 Lm2 C →
    LogReg Ls Ls1 Ls2 C → 0 < M → (∀ a : ℝ, M ≤ a → a ≤ 2 * M → |Lm a - Ls a| ≤ BD) →
      ∃ L L1 L2 : ℝ → ℝ, LogReg L L1 L2 (3 * C + B * BD + 4 * B * C) ∧ (∀ a : ℝ, a ≤ M → L a = Lm a) ∧
        (∀ a : ℝ, 2 * M ≤ a → L a = Ls a) ∧
        (∀ a : ℝ, ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ L a = Ls a + α * (Lm a - Ls a)) := by
  obtain ⟨B, hB, hj⟩ := UpperE1.thetaScale_jet
  refine ⟨B, hB, fun Lm Lm1 Lm2 Ls Ls1 Ls2 C BD M hm hs hM hD => ?_⟩
  obtain ⟨hd, hmem, hb, hone, hzero⟩ := hj M hM
  have hC := hm.c0
  have hBD : 0 ≤ BD := (abs_nonneg _).trans (hD M le_rfl (by linarith))
  -- derivatives of θ vanish off `[M, 2M]`
  have z1 : ∀ a : ℝ, (a < M ∨ 2 * M < a) → UpperE1.thS1 M a = 0 := fun a h =>
    thS1_eq_zero hM h (hd a).1 hone hzero
  have z2 : ∀ a : ℝ, (a < M ∨ 2 * M < a) → UpperE1.thS2 M a = 0 := fun a h => by
    have hev : UpperE1.thS1 M =ᶠ[nhds a] fun _ => (0 : ℝ) := by
      rcases h with h | h
      · filter_upwards [Iio_mem_nhds h] with x hx using z1 x (Or.inl hx)
      · filter_upwards [Ioi_mem_nhds h] with x hx using z1 x (Or.inr hx)
    exact (hd a).2.1.unique (hasDerivAt_const a (0 : ℝ) |>.congr_of_eventuallyEq hev)
  set D : ℝ → ℝ := fun a => Lm a - Ls a with hDdef
  set D1 : ℝ → ℝ := fun a => Lm1 a - Ls1 a with hD1
  set D2 : ℝ → ℝ := fun a => Lm2 a - Ls2 a with hD2
  have hDd : ∀ a : ℝ, 1 ≤ a → HasDerivAt D (D1 a) a := fun a ha => (hm.d0 a ha).sub (hs.d0 a ha)
  have hD1d : ∀ a : ℝ, 1 ≤ a → HasDerivAt D1 (D2 a) a := fun a ha => (hm.d1 a ha).sub (hs.d1 a ha)
  have hDb1 : ∀ a : ℝ, 1 ≤ a → |D1 a| ≤ 2 * C / a := fun a ha => by
    refine (abs_sub _ _).trans ?_
    have := add_le_add (hm.b1 a ha) (hs.b1 a ha)
    exact this.trans (le_of_eq (by ring))
  have hDb2 : ∀ a : ℝ, 1 ≤ a → |D2 a| ≤ 2 * C / a ^ 2 := fun a ha => by
    refine (abs_sub _ _).trans ?_
    have := add_le_add (hm.b2 a ha) (hs.b2 a ha)
    exact this.trans (le_of_eq (by ring))
  -- the terms `θ^{(j)} D`
  have tD1 : ∀ a : ℝ, 0 < a → |UpperE1.thS1 M a * D a| ≤ B * BD / a := fun a ha => by
    by_cases h : a < M ∨ 2 * M < a
    · rw [z1 a h]; simp; positivity
    · push Not at h
      rw [abs_mul]
      have := hb a ha
      calc |UpperE1.thS1 M a| * |D a| ≤ (B / a) * BD :=
            mul_le_mul this.1 (hD a h.1 h.2) (abs_nonneg _) (by positivity)
        _ = B * BD / a := by ring
  have tD2 : ∀ a : ℝ, 0 < a → |UpperE1.thS2 M a * D a| ≤ B * BD / a ^ 2 := fun a ha => by
    by_cases h : a < M ∨ 2 * M < a
    · rw [z2 a h]; simp; positivity
    · push Not at h
      rw [abs_mul]
      have := hb a ha
      calc |UpperE1.thS2 M a| * |D a| ≤ (B / a ^ 2) * BD :=
            mul_le_mul this.2.1 (hD a h.1 h.2) (abs_nonneg _) (by positivity)
        _ = B * BD / a ^ 2 := by ring
  have t01 : ∀ a : ℝ, |UpperE1.thS M a| ≤ 1 := fun a => by
    rw [abs_of_nonneg (hmem a).1]; exact (hmem a).2
  refine ⟨fun a => Ls a + UpperE1.thS M a * D a,
    fun a => Ls1 a + (UpperE1.thS1 M a * D a + UpperE1.thS M a * D1 a),
    fun a => Ls2 a + ((UpperE1.thS2 M a * D a + UpperE1.thS1 M a * D1 a) +
      (UpperE1.thS1 M a * D1 a + UpperE1.thS M a * D2 a)), ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩,
    fun a ha => ?_, fun a ha => ?_, fun a => ⟨UpperE1.thS M a, (hmem a).1, (hmem a).2, rfl⟩⟩
  · exact (hs.d0 a ha).add (((hd a).1).mul (hDd a ha))
  · exact (hs.d1 a ha).add ((((hd a).2.1).mul (hDd a ha)).add (((hd a).1).mul (hD1d a ha)))
  · have ha0 : 0 < a := by linarith
    have h1 := hs.b1 a ha
    have h2 := tD1 a ha0
    have h3 : |UpperE1.thS M a * D1 a| ≤ 2 * C / a := by
      rw [abs_mul]
      exact (mul_le_mul (t01 a) (hDb1 a ha) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have h4 : |Ls1 a + (UpperE1.thS1 M a * D a + UpperE1.thS M a * D1 a)| ≤ C / a + (B * BD / a + 2 * C / a) :=
      (abs_add_le _ _).trans (add_le_add h1 ((abs_add_le _ _).trans (add_le_add h2 h3)))
    refine h4.trans ?_
    have e : C / a + (B * BD / a + 2 * C / a) = (3 * C + B * BD) / a := by ring
    rw [e]
    apply div_le_div_of_nonneg_right _ ha0.le
    nlinarith only [mul_nonneg hB.le hC]
  · have ha0 : 0 < a := by linarith
    have h1 := hs.b2 a ha
    have h2 := tD2 a ha0
    have h3 : |UpperE1.thS1 M a * D1 a| ≤ 2 * B * C / a ^ 2 := by
      rw [abs_mul]
      have := (hb a ha0).1
      calc |UpperE1.thS1 M a| * |D1 a| ≤ (B / a) * (2 * C / a) :=
            mul_le_mul this (hDb1 a ha) (abs_nonneg _) (by positivity)
        _ = 2 * B * C / a ^ 2 := by field_simp
    have h4 : |UpperE1.thS M a * D2 a| ≤ 2 * C / a ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (t01 a) (hDb2 a ha) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have h5 : |Ls2 a + ((UpperE1.thS2 M a * D a + UpperE1.thS1 M a * D1 a) +
        (UpperE1.thS1 M a * D1 a + UpperE1.thS M a * D2 a))| ≤
        C / a ^ 2 + ((B * BD / a ^ 2 + 2 * B * C / a ^ 2) + (2 * B * C / a ^ 2 + 2 * C / a ^ 2)) :=
      (abs_add_le _ _).trans (add_le_add h1 ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add h2 h3)) ((abs_add_le _ _).trans (add_le_add h3 h4)))))
    refine h5.trans (le_of_eq ?_)
    ring
  · show Ls a + UpperE1.thS M a * D a = Lm a
    rw [hone a ha, hDdef]; ring
  · show Ls a + UpperE1.thS M a * D a = Ls a
    rw [hzero a (by linarith)]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.logReg_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms logReg_interp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
