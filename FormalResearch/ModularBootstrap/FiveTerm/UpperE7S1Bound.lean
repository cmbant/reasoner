module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Central

/-!
# FIVE-U package E7, part 33: the size of the site spacing `s'(n)` in the `σ̂` chart (E7.8c)

`scale_s1_le`: if `s` is a `ScaleHyp` function with `s a = σ̂(χ̃ a)` on `[1, 2N]` (as produced by `e7_interp`), then for
`2 ≤ n`, `n + 1 ≤ 2N`: `s'(n) ≤ B_s n^{-1/3}` (`s = τ̂(χ̃)/λ`, `τ̂' ≤ B`, `a χ̃'(a) ≤ U λ a^{2/3}`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.FiveTerm.UpperE6

theorem scale_s1_le (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Bs c1 : ℝ, 0 ≤ Bs ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (s s1 s2 s3 : ℝ → ℝ) (C0 : ℝ), ScaleHyp s s1 s2 s3 C0 →
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) → s a = sigmaHat P c (chiTilde P c a)) →
      ∀ n : ℕ, 2 ≤ n → n + 1 ≤ 2 * Nsplit P c → s1 n ≤ Bs * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivs P hν
  obtain ⟨L, U, c1d, hL, hU, hc1d, hd⟩ := chiTilde_deriv_two_sided P hν
  obtain ⟨C0', c1s, hc1s, hs'⟩ := chiTilde_scaleHyp P hν
  refine ⟨B * U, max (max c1t c1d) c1s, by positivity, le_trans hc1t ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc s s1 s2 s3 C0 hs hsig n hn hnN => ?_⟩
  have hct : c1t ≤ c := (le_max_left _ _).trans (le_max_left _ _) |>.trans hc
  have hcd : c1d ≤ c := (le_max_right _ _).trans (le_max_left _ _) |>.trans hc
  have hcs : c1s ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1t]
  have hl := lam_pos7 hc0
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hct
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnN' : (n : ℝ) + 1 ≤ 2 * Nsplit P c := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hy0, hy1, -, -⟩ := hk' (n : ℝ) (by linarith) (by linarith)
  set y := chiTilde P c (n : ℝ) with hy
  have hKc : 0 < Kw / c := by positivity
  have hτ : HasDerivAt (tauHat P c) (t1 y) y := (hCh y (by linarith)).1
  have hχ : HasDerivAt (chiTilde P c) (deriv (chiTilde P c) n) n := ((hs' c hcs).d0 n (by linarith))
  have hcomp : HasDerivAt (fun a => tauHat P c (chiTilde P c a) / lam c) (t1 y * deriv (chiTilde P c) n / lam c) n :=
    (HasDerivAt.comp (n : ℝ) (h₂ := tauHat P c) (h := chiTilde P c) hτ hχ).div_const (lam c)
  have hev : s =ᶠ[𝓝 (n : ℝ)] fun a => tauHat P c (chiTilde P c a) / lam c := by
    have : Icc (1 : ℝ) (2 * Nsplit P c) ∈ 𝓝 (n : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [this] with a ha
    rw [hsig a ha.1 ha.2]; rfl
  have hder : HasDerivAt s (t1 y * deriv (chiTilde P c) n / lam c) n := hcomp.congr_of_eventuallyEq hev
  have hs1 : s1 n = t1 y * deriv (chiTilde P c) n / lam c := (hs.d0 n (by linarith)).unique hder
  obtain ⟨ht1l, ht1u, -⟩ := hbd y (by linarith) hy1
  obtain ⟨h0, h2⟩ := hd c hcd (n : ℝ) (by linarith) (by linarith)
  have hc'0 : 0 ≤ deriv (chiTilde P c) n := ((hs' c hcs).pos n (by linarith)).le
  have hr : (n : ℝ) ^ (2 / 3 : ℝ) = n * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_one_add' hn0.le (by norm_num)]; norm_num
  have h3 : (n : ℝ) * deriv (chiTilde P c) n ≤ (n : ℝ) * (U * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ))) := by
    have := h2; rw [hr] at this; nlinarith only [this]
  have h4 : deriv (chiTilde P c) n ≤ U * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) := le_of_mul_le_mul_left h3 hn0
  have hq : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  rw [hs1, div_le_iff₀ hl]
  have ht1B : t1 y ≤ B := (le_abs_self _).trans ht1u
  calc t1 y * deriv (chiTilde P c) n ≤ B * (U * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ))) :=
        mul_le_mul ht1B h4 hc'0 (by linarith)
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.scale_s1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scale_s1_le

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem scale_s1_leOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Bs c1 : ℝ, 0 ≤ Bs ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (s s1 s2 s3 : ℝ → ℝ) (C0 : ℝ), ScaleHyp s s1 s2 s3 C0 →
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) → s a = sigmaHatOf D P c (chiTildeOf D P c a)) →
      ∀ n : ℕ, 2 ≤ n → n + 1 ≤ 2 * Nsplit P c → s1 n ≤ Bs * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivsOf D P hν
  obtain ⟨L, U, c1d, hL, hU, hc1d, hd⟩ := chiTilde_deriv_two_sidedOf D P hν
  obtain ⟨C0', c1s, hc1s, hs'⟩ := chiTildeOf_scaleHyp D P hν
  refine ⟨B * U, max (max c1t c1d) c1s, by positivity, le_trans hc1t ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc s s1 s2 s3 C0 hs hsig n hn hnN => ?_⟩
  have hct : c1t ≤ c := (le_max_left _ _).trans (le_max_left _ _) |>.trans hc
  have hcd : c1d ≤ c := (le_max_right _ _).trans (le_max_left _ _) |>.trans hc
  have hcs : c1s ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1t]
  have hl := lam_pos7 hc0
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hct
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnN' : (n : ℝ) + 1 ≤ 2 * Nsplit P c := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hy0, hy1, -, -⟩ := hk' (n : ℝ) (by linarith) (by linarith)
  set y := chiTildeOf D P c (n : ℝ) with hy
  have hKc : 0 < Kw / c := by positivity
  have hτ : HasDerivAt (tauHatOf D P c) (t1 y) y := (hCh y (by linarith)).1
  have hχ : HasDerivAt (chiTildeOf D P c) (deriv (chiTildeOf D P c) n) n := ((hs' c hcs).d0 n (by linarith))
  have hcomp : HasDerivAt (fun a => tauHatOf D P c (chiTildeOf D P c a) / lam c) (t1 y * deriv (chiTildeOf D P c) n / lam c) n :=
    (HasDerivAt.comp (n : ℝ) (h₂ := tauHatOf D P c) (h := chiTildeOf D P c) hτ hχ).div_const (lam c)
  have hev : s =ᶠ[𝓝 (n : ℝ)] fun a => tauHatOf D P c (chiTildeOf D P c a) / lam c := by
    have : Icc (1 : ℝ) (2 * Nsplit P c) ∈ 𝓝 (n : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [this] with a ha
    rw [hsig a ha.1 ha.2]; rfl
  have hder : HasDerivAt s (t1 y * deriv (chiTildeOf D P c) n / lam c) n := hcomp.congr_of_eventuallyEq hev
  have hs1 : s1 n = t1 y * deriv (chiTildeOf D P c) n / lam c := (hs.d0 n (by linarith)).unique hder
  obtain ⟨ht1l, ht1u, -⟩ := hbd y (by linarith) hy1
  obtain ⟨h0, h2⟩ := hd c hcd (n : ℝ) (by linarith) (by linarith)
  have hc'0 : 0 ≤ deriv (chiTildeOf D P c) n := ((hs' c hcs).pos n (by linarith)).le
  have hr : (n : ℝ) ^ (2 / 3 : ℝ) = n * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_one_add' hn0.le (by norm_num)]; norm_num
  have h3 : (n : ℝ) * deriv (chiTildeOf D P c) n ≤ (n : ℝ) * (U * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ))) := by
    have := h2; rw [hr] at this; nlinarith only [this]
  have h4 : deriv (chiTildeOf D P c) n ≤ U * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) := le_of_mul_le_mul_left h3 hn0
  have hq : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  rw [hs1, div_le_iff₀ hl]
  have ht1B : t1 y ≤ B := (le_abs_self _).trans ht1u
  calc t1 y * deriv (chiTildeOf D P c) n ≤ B * (U * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ))) :=
        mul_le_mul ht1B h4 hc'0 (by linarith)
    _ = _ := by ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.scale_s1_leOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scale_s1_leOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
