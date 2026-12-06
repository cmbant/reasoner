module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6S5Tilde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HoleSize
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperDeriv

/-!
# FIVE-U package E6, step S8 (N4): `χ̃'/xj1 = 1 + O(1/c)` for `a ≥ N_split`

`tilde_ratio_sharp`: `|χ̃'(a)/xj1(a) - 1| ≤ C_r/c` for every `a ≥ N_split`
(`taper_deriv` on `[N, 2N]`, `a^{-2} + c^{-2/3} a^{-4/3} ≤ 2/a ≤ 4/(ν₀ c)`; `χ̃' = xj1` beyond `2N`).
Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open UpperDesign UpperE1 OuterStrip FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb

theorem tilde_ratio_sharpOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Cr c1 : ℝ, 0 ≤ Cr ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, (Nsplit P c : ℝ) ≤ a →
      0 < xj1Of D.toOuterStripDatum P c a ∧ |deriv (chiTildeOf D P c) a / xj1Of D.toOuterStripDatum P c a - 1| ≤ Cr / c := by
  obtain ⟨Cd, hCd, c1d, hc1d, hd⟩ := taper_derivOf D P hν
  obtain ⟨c1j, hc1j, hjet⟩ := chiShOf_jet D.toOuterStripDatum P
  obtain ⟨A, c1z, hA, hc1z, hsize⟩ := s1_size_lowOf D P hν
  have hν0 := P.ν0_pos
  refine ⟨4 * Cd / P.ν0, max (max c1d c1j) (max c1z (2 / P.ν0)), by positivity,
    le_trans hc1d (le_trans (le_max_left _ _) (le_max_left _ _)), fun c hc a ha => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcd, hcj⟩, hcz, hcn⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1d hcd
  have hc0 : 0 < c := by linarith
  have hNge := nsplit_ge P hcn
  have haN2 : P.ν0 * c / 2 ≤ a := le_trans hNge.2 ha
  have ha1 : 1 ≤ a := le_trans hNge.1 ha
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < xj1Of D.toOuterStripDatum P c a := (hsize c hcz a (by linarith)).1
  refine ⟨hx0, ?_⟩
  by_cases h2 : a ≤ 2 * (Nsplit P c : ℝ)
  · obtain ⟨-, hratio, -, -⟩ := hd c hcd a ha1 h2
    have hders : deriv (chiShOf D.toOuterStripDatum P c) a = xj1Of D.toOuterStripDatum P c a := (hjet c hcj a (by linarith)).1.deriv
    have hsum : a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ 2 / a := by
      have e1 := rpow_le_inv_of_le ha1 (e := -2) (by norm_num)
      have e2 := rpow_le_inv_of_le ha1 (e := -(4 / 3)) (by norm_num)
      have e3 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
      have e5 : 0 ≤ a ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg ha0.le _
      have : c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ a⁻¹ := by
        calc c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ 1 * a⁻¹ := mul_le_mul e3 e2 e5 zero_le_one
          _ = a⁻¹ := one_mul _
      have h2' : 2 / a = a⁻¹ + a⁻¹ := by field_simp; ring
      rw [h2']; linarith
    rw [hders] at hratio
    refine hratio.trans ((mul_le_mul_of_nonneg_left hsum hCd.le).trans ?_)
    have : 2 / a ≤ 4 / (P.ν0 * c) := by
      rw [div_le_div_iff₀ ha0 (by positivity)]; nlinarith only [haN2]
    calc Cd * (2 / a) ≤ Cd * (4 / (P.ν0 * c)) := mul_le_mul_of_nonneg_left this hCd.le
      _ = 4 * Cd / P.ν0 / c := by field_simp
  · push Not at h2
    have hev : chiTildeOf D P c =ᶠ[nhds a] chiShOf D.toOuterStripDatum P c := by
      filter_upwards [Ioi_mem_nhds h2] with y hy
      unfold chiTildeOf
      rw [ite_eq_right (not_le.mpr hy)]
    rw [hev.deriv_eq, (hjet c hcj a (by linarith)).1.deriv, div_self hx0.ne', sub_self, abs_zero]
    positivity

theorem tilde_ratio_sharp (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Cr c1 : ℝ, 0 ≤ Cr ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, (Nsplit P c : ℝ) ≤ a →
      0 < xj1 P c a ∧ |deriv (chiTilde P c) a / xj1 P c a - 1| ≤ Cr / c := by
  obtain ⟨Cr, c1, hCr, hc1, h⟩ := tilde_ratio_sharpOf virasoroOuterTipDatum P hν
  refine ⟨Cr, c1, hCr, hc1, fun c hc a ha => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  have h1 := h c hc a ha
  rw [hfun] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tilde_ratio_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tilde_ratio_sharp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
