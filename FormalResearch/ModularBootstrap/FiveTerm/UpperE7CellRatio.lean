module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7S1Bound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7SiteData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Interp

/-!
# FIVE-U package E7, part 34: the width-to-spacing ratio on the interpolated curve (E7.8c)

`eps_le_spacing`: if `s` is a `ScaleHyp` function with `s = σ̂ ∘ χ̃` on `[1, 2N]` (as produced by `e7_interp`) then for
`2 ≤ n`, `n + 1 ≤ 2N`: `ε̂_n² ≤ W_b s'(n)²` with `W_b = (K L / 4)²` depending only on the cutoff parameters
(`ε'_n = η_n (χ^sh)'_n`, `n (χ^sh)'_n ≤ K λ n^{2/3}`, `λ n^{2/3} ≤ L n χ̃'_n`, `η_n < 1/4`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.FiveTerm.UpperE6

/-- `s'(n) = τ̂'(χ̃_n) χ̃'(n) / λ` for a scale function with `s = σ̂ ∘ χ̃` on `[1, 2N]`. -/
lemma s1_eq_of_chart (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (s s1 s2 s3 : ℝ → ℝ) (C0 : ℝ), ScaleHyp s s1 s2 s3 C0 →
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) → s a = sigmaHat P c (chiTilde P c a)) →
      ∀ n : ℕ, 2 ≤ n → n + 1 ≤ 2 * Nsplit P c →
        s1 n = deriv (tauHat P c) (chiTilde P c n) * deriv (chiTilde P c) n / lam c ∧
        1 / 2 ≤ deriv (tauHat P c) (chiTilde P c n) := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivs P hν
  obtain ⟨C0', c1s, hc1s, hs'⟩ := chiTilde_scaleHyp P hν
  refine ⟨max c1t c1s, le_trans hc1t (le_max_left _ _), fun c hc s s1 s2 s3 C0 hs hsig n hn hnN => ?_⟩
  have hct : c1t ≤ c := (le_max_left _ _).trans hc
  have hcs : c1s ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1t]
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hct
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnN' : (n : ℝ) + 1 ≤ 2 * Nsplit P c := by exact_mod_cast hnN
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
  rw [hτ.deriv]
  exact ⟨hs1, (hbd y (by linarith) hy1).1⟩

theorem eps_le_spacing (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Wb c1 : ℝ, 0 ≤ Wb ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) →
      ∀ (s s1 s2 s3 : ℝ → ℝ) (C0 : ℝ), ScaleHyp s s1 s2 s3 C0 →
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) →
        s a = sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c a)) →
      ∀ n : ℕ, 2 ≤ n → n + 1 ≤ 2 * Nsplit P.toCutoffParams c →
        epsHat P c n ^ 2 ≤ Wb * s1 n ^ 2 := by
  obtain ⟨c1a, hc1a, ha⟩ := s1_eq_of_chart P.toCutoffParams hν
  obtain ⟨L, U, c1d, hL, hU, hc1d, hd⟩ := chiTilde_deriv_two_sided P.toCutoffParams hν
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiSh_sizes P.toCutoffParams
  obtain ⟨C0', c1s, hc1s, hs'⟩ := chiTilde_scaleHyp P.toCutoffParams hν
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨(K * L / 4) ^ 2, max (max (max c1a c1d) (max c1x c1s)) (2 / P.ν0), by positivity, ?_, fun c hc hE s s1 s2 s3 C0 hs hsig n hn hnN => ?_⟩
  · have := le_max_left c1a c1d
    have := le_max_left (max c1a c1d) (max c1x c1s)
    linarith [le_max_left (max (max c1a c1d) (max c1x c1s)) (2 / P.ν0), hc1a]
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hca, hcd⟩, hcx, hcs⟩, hcν⟩ := hc
  have hc0 : 0 < c := by linarith [hc1a]
  have hl := lam_pos7 hc0
  obtain ⟨hs1, hD⟩ := ha c hca s s1 s2 s3 C0 hs hsig n hn hnN
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN' : (n : ℝ) + 1 ≤ 2 * Nsplit P.toCutoffParams c := by exact_mod_cast hnN
  obtain ⟨hcoshm, hη4, he0, he8⟩ := hE n hn
  have hη0 : 0 ≤ eta P c n := UpperE6.eta_nonneg P c n
  have hep : epsPrime P c n = eta P c n * xj1 P.toCutoffParams c (n : ℝ) := by
    unfold epsPrime xj1; rw [div_eq_mul_inv]
  -- n ≤ kTip/4 c
  have hNle : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hn4 : (n : ℝ) ≤ kTip / 4 * c := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    nlinarith only [hnN', hNle, this, hc0, hk]
  obtain ⟨-, -, -, -, -, hx0, -, hxK, -, -⟩ := hsz c hcx (n : ℝ) (by linarith) hn4
  obtain ⟨h0, -⟩ := hd c hcd (n : ℝ) (by linarith) (by linarith)
  have hc'0 : 0 ≤ deriv (chiTilde P.toCutoffParams c) n := ((hs' c hcs).pos n (by linarith)).le
  have hxj : xj1 P.toCutoffParams c (n : ℝ) ≤ K * L * deriv (chiTilde P.toCutoffParams c) n := by
    have h1 : (n : ℝ) * xj1 P.toCutoffParams c (n : ℝ) ≤ K * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) := hxK
    have h2 : K * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ K * (L * ((n : ℝ) * deriv (chiTilde P.toCutoffParams c) n)) :=
      mul_le_mul_of_nonneg_left h0 (by linarith)
    have h3 : (n : ℝ) * xj1 P.toCutoffParams c (n : ℝ) ≤ (n : ℝ) * (K * L * deriv (chiTilde P.toCutoffParams c) n) := by
      nlinarith only [h1, h2]
    exact le_of_mul_le_mul_left h3 hn0
  have hε : epsPrime P c n ≤ K * L / 4 * deriv (chiTilde P.toCutoffParams c) n := by
    rw [hep]
    have hx0' := hx0.le
    calc eta P c n * xj1 P.toCutoffParams c (n : ℝ) ≤ (1 / 4) * (K * L * deriv (chiTilde P.toCutoffParams c) n) :=
          mul_le_mul hη4.le hxj hx0' (by norm_num)
      _ = _ := by ring
  have hε0 : 0 ≤ epsPrime P c n := he0
  have hεt := epsTil_eq P hc0 n
  have hεhat : epsHat P c n = deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c n) * epsPrime P c n / lam c := by
    have : lam c * epsHat P c n = epsTil P c n := rfl
    rw [hεt] at this
    field_simp
    linarith
  rw [hεhat, hs1]
  set D := deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c n)
  have hD0 : 0 < D := by linarith
  have e1 : (D * epsPrime P c n / lam c) ^ 2 = (D / lam c) ^ 2 * epsPrime P c n ^ 2 := by ring
  have e2 : (D * deriv (chiTilde P.toCutoffParams c) n / lam c) ^ 2 =
      (D / lam c) ^ 2 * deriv (chiTilde P.toCutoffParams c) n ^ 2 := by ring
  rw [e1, e2]
  have : epsPrime P c n ^ 2 ≤ (K * L / 4) ^ 2 * deriv (chiTilde P.toCutoffParams c) n ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hε0 hε 2
  calc (D / lam c) ^ 2 * epsPrime P c n ^ 2 ≤ (D / lam c) ^ 2 * ((K * L / 4) ^ 2 * deriv (chiTilde P.toCutoffParams c) n ^ 2) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.eps_le_spacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eps_le_spacing

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `s'(n) = τ̂'(χ̃_n) χ̃'(n) / λ` for a scale function with `s = σ̂ ∘ χ̃` on `[1, 2N]`. -/
lemma s1_eq_of_chartOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (s s1 s2 s3 : ℝ → ℝ) (C0 : ℝ), ScaleHyp s s1 s2 s3 C0 →
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) → s a = sigmaHatOf D P c (chiTildeOf D P c a)) →
      ∀ n : ℕ, 2 ≤ n → n + 1 ≤ 2 * Nsplit P c →
        s1 n = deriv (tauHatOf D P c) (chiTildeOf D P c n) * deriv (chiTildeOf D P c) n / lam c ∧
        1 / 2 ≤ deriv (tauHatOf D P c) (chiTildeOf D P c n) := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivsOf D P hν
  obtain ⟨C0', c1s, hc1s, hs'⟩ := chiTildeOf_scaleHyp D P hν
  refine ⟨max c1t c1s, le_trans hc1t (le_max_left _ _), fun c hc s s1 s2 s3 C0 hs hsig n hn hnN => ?_⟩
  have hct : c1t ≤ c := (le_max_left _ _).trans hc
  have hcs : c1s ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1t]
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hct
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnN' : (n : ℝ) + 1 ≤ 2 * Nsplit P c := by exact_mod_cast hnN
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
  rw [hτ.deriv]
  exact ⟨hs1, (hbd y (by linarith) hy1).1⟩




/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem eps_le_spacingOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Wb c1 : ℝ, 0 ≤ Wb ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) →
      ∀ (s s1 s2 s3 : ℝ → ℝ) (C0 : ℝ), ScaleHyp s s1 s2 s3 C0 →
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) →
        s a = sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c a)) →
      ∀ n : ℕ, 2 ≤ n → n + 1 ≤ 2 * Nsplit P.toCutoffParams c →
        epsHatOf D P c n ^ 2 ≤ Wb * s1 n ^ 2 := by
  obtain ⟨c1a, hc1a, ha⟩ := s1_eq_of_chartOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨L, U, c1d, hL, hU, hc1d, hd⟩ := chiTilde_deriv_two_sidedOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P.toCutoffParams
  obtain ⟨C0', c1s, hc1s, hs'⟩ := chiTildeOf_scaleHyp D.toOuterTipDatum P.toCutoffParams hν
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨(K * L / 4) ^ 2, max (max (max c1a c1d) (max c1x c1s)) (2 / P.ν0), by positivity, ?_, fun c hc hE s s1 s2 s3 C0 hs hsig n hn hnN => ?_⟩
  · have := le_max_left c1a c1d
    have := le_max_left (max c1a c1d) (max c1x c1s)
    linarith [le_max_left (max (max c1a c1d) (max c1x c1s)) (2 / P.ν0), hc1a]
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hca, hcd⟩, hcx, hcs⟩, hcν⟩ := hc
  have hc0 : 0 < c := by linarith [hc1a]
  have hl := lam_pos7 hc0
  obtain ⟨hs1, hD⟩ := ha c hca s s1 s2 s3 C0 hs hsig n hn hnN
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN' : (n : ℝ) + 1 ≤ 2 * Nsplit P.toCutoffParams c := by exact_mod_cast hnN
  obtain ⟨hcoshm, hη4, he0, he8⟩ := hE n hn
  have hη0 : 0 ≤ etaOf D P c n := UpperE6.etaOf_nonneg D P c n
  have hep : epsPrimeOf D P c n = etaOf D P c n * xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ) := by
    unfold epsPrimeOf xj1Of; rw [div_eq_mul_inv]
  -- n ≤ kTip/4 c
  have hNle : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hn4 : (n : ℝ) ≤ kTip / 4 * c := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    nlinarith only [hnN', hNle, this, hc0, hk]
  obtain ⟨-, -, -, -, -, hx0, -, hxK, -, -⟩ := hsz c hcx (n : ℝ) (by linarith) hn4
  obtain ⟨h0, -⟩ := hd c hcd (n : ℝ) (by linarith) (by linarith)
  have hc'0 : 0 ≤ deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n := ((hs' c hcs).pos n (by linarith)).le
  have hxj : xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ) ≤ K * L * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n := by
    have h1 : (n : ℝ) * xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ) ≤ K * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) := hxK
    have h2 : K * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ K * (L * ((n : ℝ) * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n)) :=
      mul_le_mul_of_nonneg_left h0 (by linarith)
    have h3 : (n : ℝ) * xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ) ≤ (n : ℝ) * (K * L * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n) := by
      nlinarith only [h1, h2]
    exact le_of_mul_le_mul_left h3 hn0
  have hε : epsPrimeOf D P c n ≤ K * L / 4 * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n := by
    rw [hep]
    have hx0' := hx0.le
    calc etaOf D P c n * xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ) ≤ (1 / 4) * (K * L * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n) :=
          mul_le_mul hη4.le hxj hx0' (by norm_num)
      _ = _ := by ring
  have hε0 : 0 ≤ epsPrimeOf D P c n := he0
  have hεt := epsTil_eqOf D P hc0 n
  have hεhat : epsHatOf D P c n = deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) * epsPrimeOf D P c n / lam c := by
    have : lam c * epsHatOf D P c n = epsTilOf D P c n := rfl
    rw [hεt] at this
    field_simp
    linarith
  rw [hεhat, hs1]
  set Dd := deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n)
  have hD0 : 0 < Dd := by linarith
  have e1 : (Dd * epsPrimeOf D P c n / lam c) ^ 2 = (Dd / lam c) ^ 2 * epsPrimeOf D P c n ^ 2 := by ring
  have e2 : (Dd * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n / lam c) ^ 2 =
      (Dd / lam c) ^ 2 * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n ^ 2 := by ring
  rw [e1, e2]
  have : epsPrimeOf D P c n ^ 2 ≤ (K * L / 4) ^ 2 * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hε0 hε 2
  calc (Dd / lam c) ^ 2 * epsPrimeOf D P c n ^ 2 ≤ (Dd / lam c) ^ 2 * ((K * L / 4) ^ 2 * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n ^ 2) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.eps_le_spacingOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eps_le_spacingOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
