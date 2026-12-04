module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Site
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Reg

/-!
# FIVE-U package E8, part 49: the site curve `s(a) = r/(χ̃(a) - ξ_*)` (step C5.2d, step 6)

`wOn_comp_inv`: if `u > 0` has `0 ≤ u' ≤ C_x u/a`, `|u''| ≤ C_0 u'/a` and `r/B ≤ u ≤ r` on `[1, A]`, then `f (r/u)` is `WOn A`
whenever `f` is `WOn B`; the constant `C_f K + C_f K² + C_f K` depends on `C_x, C_0` only (`K = C_x + C_0 C_x + 2 C_x²`).
`chiTilde_comp`: the case `u = χ̃ - ξ_*` (`tilde_log_deriv`, `chiTilde_scaleHyp`), with `C_x, C_0` depending on `P` only.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign OuterStrip UpperE1 UpperE6

/-- **Composition of a `WOn` function of `s` with `s = r/u`.** -/
lemma wOn_comp_inv {A B r Cf Cx C0 : ℝ} (hr : 0 < r) (hB : 0 < B) {f : ℝ → ℝ} (hf : WOn B f Cf) (hCx : 0 ≤ Cx)
    (hC0 : 0 ≤ C0) {u u1 u2 : ℝ → ℝ}
    (hu0 : ∀ a : ℝ, 1 ≤ a → HasDerivAt u (u1 a) a) (hu1 : ∀ a : ℝ, 1 ≤ a → HasDerivAt u1 (u2 a) a)
    (hpos : ∀ a : ℝ, 1 ≤ a → 0 < u a) (hb0 : ∀ a : ℝ, 1 ≤ a → 0 ≤ u1 a)
    (hb1 : ∀ a : ℝ, 1 ≤ a → u1 a ≤ Cx * u a / a) (hb2 : ∀ a : ℝ, 1 ≤ a → |u2 a| ≤ C0 * u1 a / a)
    (hrange : ∀ a : ℝ, 1 ≤ a → a ≤ A → r / B ≤ u a ∧ u a ≤ r) :
    WOn A (fun a => f (r / u a))
      (Cf * (Cx + C0 * Cx + 2 * Cx ^ 2) + Cf * (Cx + C0 * Cx + 2 * Cx ^ 2) ^ 2
        + Cf * (Cx + C0 * Cx + 2 * Cx ^ 2)) := by
  set K := Cx + C0 * Cx + 2 * Cx ^ 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hK1 : Cx ≤ K := by nlinarith only [mul_nonneg hC0 hCx, sq_nonneg Cx]
  have hK2 : C0 * Cx + 2 * Cx ^ 2 ≤ K := by linarith only [hCx]
  have hKK : ∀ a : ℝ, 1 ≤ a → u1 a / u a ≤ Cx / a := fun a ha => by
    rw [div_le_div_iff₀ (hpos a ha) (by linarith)]
    have := hb1 a ha
    rw [le_div_iff₀ (by linarith)] at this
    linarith only [this]
  refine WOn.comp (x := fun a => r / u a) (x1 := fun a => (-r) * u1 a / u a ^ 2)
    (x2 := fun a => (-r) * u2 a / u a ^ 2 + 2 * (r * u1 a ^ 2) / u a ^ 3) hf hK0 (fun a ha haA => ?_)
    (fun a ha _ => ?_) (fun a ha _ => ?_) (fun a ha _ => ?_) (fun a ha _ => ?_)
  · obtain ⟨h1, h2⟩ := hrange a ha haA
    have hu := hpos a ha
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hu]; linarith only [h2]
    · rw [div_le_iff₀ hu]; rw [div_le_iff₀ hB] at h1; linarith only [h1]
  · have hu := hpos a ha
    have := (hasDerivAt_const a r).div (hu0 a ha) hu.ne'
    refine this.congr_deriv ?_
    field_simp
    ring
  · have hu := hpos a ha
    have h1 := ((hu1 a ha).const_mul (-r)).div ((hu0 a ha).pow 2) (by simp [hu.ne'])
    refine h1.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  · have hu := hpos a ha
    have ha0 : 0 < a := by linarith
    have hk := hKK a ha
    have hk0 : 0 ≤ u1 a / u a := div_nonneg (hb0 a ha) hu.le
    have e : |(-r) * u1 a / u a ^ 2| = r / u a * (u1 a / u a) := by
      have h0 : 0 ≤ r * u1 a / u a ^ 2 := by have := hb0 a ha; positivity
      rw [show (-r) * u1 a / u a ^ 2 = -(r * u1 a / u a ^ 2) by ring, abs_neg, abs_of_nonneg h0]
      field_simp
    rw [e]
    calc r / u a * (u1 a / u a) ≤ r / u a * (Cx / a) := by gcongr
      _ ≤ r / u a * (K / a) := by gcongr
      _ = K * (r / u a) / a := by ring
  · have hu := hpos a ha
    have ha0 : 0 < a := by linarith
    have hk := hKK a ha
    have hq0 : 0 ≤ u1 a / u a := div_nonneg (hb0 a ha) hu.le
    have hx0 : 0 < r / u a := div_pos hr hu
    set q := u1 a / u a with hq
    set x := r / u a with hxd
    have h1 : |(-r) * u2 a / u a ^ 2| ≤ C0 * Cx * x / a ^ 2 := by
      have e : |(-r) * u2 a / u a ^ 2| = x * (|u2 a| / u a) := by
        rw [abs_div, abs_mul, abs_neg, abs_of_pos hr, abs_of_pos (pow_pos hu 2), hxd]
        field_simp
      rw [e]
      have h2 : |u2 a| / u a ≤ C0 * q / a := by
        rw [div_le_iff₀ hu]
        have := hb2 a ha
        have e2 : C0 * q / a * u a = C0 * u1 a / a := by rw [hq]; field_simp
        rw [e2]; exact this
      have h3 : C0 * q / a ≤ C0 * (Cx / a) / a := by gcongr
      calc x * (|u2 a| / u a) ≤ x * (C0 * (Cx / a) / a) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) hx0.le
        _ = C0 * Cx * x / a ^ 2 := by field_simp
    have h4 : 2 * (r * u1 a ^ 2) / u a ^ 3 ≤ 2 * Cx ^ 2 * x / a ^ 2 := by
      have e : 2 * (r * u1 a ^ 2) / u a ^ 3 = 2 * x * q ^ 2 := by rw [hq, hxd]; field_simp
      rw [e]
      have : q ^ 2 ≤ (Cx / a) ^ 2 := by gcongr
      calc 2 * x * q ^ 2 ≤ 2 * x * (Cx / a) ^ 2 := by gcongr
        _ = 2 * Cx ^ 2 * x / a ^ 2 := by field_simp
    have h5 : 0 ≤ 2 * (r * u1 a ^ 2) / u a ^ 3 := by have := hb0 a ha; positivity
    calc |(-r) * u2 a / u a ^ 2 + 2 * (r * u1 a ^ 2) / u a ^ 3|
        ≤ |(-r) * u2 a / u a ^ 2| + |2 * (r * u1 a ^ 2) / u a ^ 3| := abs_add_le _ _
      _ ≤ C0 * Cx * x / a ^ 2 + 2 * Cx ^ 2 * x / a ^ 2 := by
          rw [abs_of_nonneg h5]; linarith only [h1, h4]
      _ ≤ K * x / a ^ 2 := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith only [hK2, hx0]

/-- **The taper curve over `D : OuterTipDatum`.** -/
theorem chiTildeOf_comp (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ (A B r Cf : ℝ) (f : ℝ → ℝ), 0 < r → 0 < B → WOn B f Cf →
      (∀ a : ℝ, 1 ≤ a → a ≤ A → r / B ≤ chiTildeOf D P c a - xiStar ∧ chiTildeOf D P c a - xiStar ≤ r) →
      WOn A (fun a => f (r / (chiTildeOf D P c a - xiStar))) (Cf * K + Cf * K ^ 2 + Cf * K) := by
  obtain ⟨Cx, c1a, hCx, hc1a, hlog⟩ := UpperE6.tilde_log_derivOf D P hν
  obtain ⟨C0, c1b, hc1b, hsc⟩ := UpperE6.chiTildeOf_scaleHyp D P hν
  refine ⟨Cx + C0 * Cx + 2 * Cx ^ 2, max c1a c1b, ?_, le_trans hc1a (le_max_left _ _), fun c hc A B r Cf f hr hB hf hrange => ?_⟩
  · have : 0 ≤ C0 := (hsc (max c1a c1b) (le_max_right _ _)).c0
    positivity
  have hs := hsc c (le_trans (le_max_right _ _) hc)
  have hl := hlog c (le_trans (le_max_left _ _) hc)
  exact wOn_comp_inv (u := fun a => chiTildeOf D P c a - xiStar) hr hB hf hCx hs.c0
    (fun a ha => (hs.d0 a ha).sub_const _) hs.d1 (fun a ha => sub_pos.2 (hl a ha).1)
    (fun a ha => (hs.pos a ha).le) (fun a ha => (hl a ha).2) hs.b2 hrange

/-- **The taper curve.**  For `ν_0 ≤ k_tip/10` there are `K ≥ 0`, `c₁` (depending on `P` only) such that for `c ≥ c₁`, every `r > 0`,
`B > 0` and every `f` that is `WOn B` with constant `C_f`, the function `a ↦ f (r/(χ̃_a - ξ_*))` is `WOn A` with constant
`C_f K + C_f K² + C_f K` as soon as `r/B ≤ χ̃_a - ξ_* ≤ r` on `[1, A]` (the range condition `1 ≤ s ≤ B`). -/
theorem chiTilde_comp (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ (A B r Cf : ℝ) (f : ℝ → ℝ), 0 < r → 0 < B → WOn B f Cf →
      (∀ a : ℝ, 1 ≤ a → a ≤ A → r / B ≤ chiTilde P c a - xiStar ∧ chiTilde P c a - xiStar ≤ r) →
      WOn A (fun a => f (r / (chiTilde P c a - xiStar))) (Cf * K + Cf * K ^ 2 + Cf * K) := by
  obtain ⟨K, c1, hK, hc1, hc⟩ := chiTildeOf_comp virasoroOuterTipDatum P hν
  refine ⟨K, c1, hK, hc1, fun c hcc A B r Cf f hr hB hf hrange => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  have h1 := hc c hcc A B r Cf f hr hB hf (by intro a ha haA; rw [hfun]; exact hrange a ha haA)
  simpa only [hfun] using h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.wOn_comp_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wOn_comp_inv

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.chiTilde_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiTilde_comp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
