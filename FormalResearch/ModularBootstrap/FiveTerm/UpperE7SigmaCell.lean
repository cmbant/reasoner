module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Central
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tilde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1XSize
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Cut

/-!
# FIVE-U package E7, part 31: `σ̂` on an x-cell of a site is `O(n^{2/3})`

For a site `n` (`2 ≤ n`, the cell `[χ̃_{n-1/2}, χ̃_{n+1/2}]`, with the cell inside the tapered range `n + 1/2 ≤ 2 N_split`),
`σ̂(x) ≤ C n^{2/3}` for every `x` in the cell.  Route: `σ̂` is increasing on the window (`sigmaHat_le_iff`), so it suffices
to bound `σ̂(χ̃_a)` at the right endpoint `a = n + 1/2`.  There `τ̂(χ̃_a) = S(a)` (`tilde_derivs`), and `S(a)/λ = (1 - θ) σ̂(χ^sh_a)
+ θ s_Ai(a)` with `θ ∈ [0,1]`; both terms are `≤ a^{2/3} + C` (`sigmaHat_site_error`, `airySite_close`, `airySitePhi_le_rpow`).
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- **`σ̂` on the x-cell of site `n`.**  There are `C, c1` such that for `c ≥ c1`, every site `n ≥ 2` with
`n + 1/2 ≤ 2 N_split` (so the cell lies in the tapered range), and every `x` with
`χ̃_{n-1/2} ≤ x ≤ χ̃_{n+1/2}`: `σ̂(x) ≤ C n^{2/3}`.  `C` depends only on `P` (through the E1 constants). -/
theorem sigmaHat_cell_le (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) + 1 / 2 ≤ 2 * (Nsplit P c : ℝ) → ∀ x : ℝ,
        chiTilde P c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P c ((n : ℝ) + 1 / 2) →
        sigmaHat P c x ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivs P hν
  obtain ⟨ρ, c1m, hρ, hρξ, hc1m, hmono⟩ := sigmaHat_le_iff P
  obtain ⟨Cs, hCs, c1e, hc1e, herr⟩ := sigmaHat_site_error P
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = Cs + 50000 := ⟨_, rfl⟩
  have hC00 : 0 ≤ C0 := by linarith
  refine ⟨2 + C0, max (max c1t c1m) (max c1e 1), by linarith,
    hc1t.trans ((le_max_left c1t c1m).trans (le_max_left _ _)), fun c hc n hn2 hnN x hxl hxu => ?_⟩
  have hct : c1t ≤ c := (le_max_left c1t c1m).trans ((le_max_left _ _).trans hc)
  have hcm : c1m ≤ c := (le_max_right c1t c1m).trans ((le_max_left _ _).trans hc)
  have hce : c1e ≤ c := (le_max_left c1e 1).trans ((le_max_right _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_right c1e 1).trans ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := lam_pos7 hc0
  obtain ⟨t1, t2, t3, -, -, hchi⟩ := htd c hct
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hKc : 0 < Kw / c := div_pos (by linarith) hc0
  obtain ⟨hlo1, -, -, -⟩ := hchi ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
  obtain ⟨hup1, hup2, hup3, -⟩ := hchi ((n : ℝ) + 1 / 2) (by linarith) hnN
  have hxs : xiStar < x := by linarith
  have hy_w : chiTilde P c ((n : ℝ) + 1 / 2) ∈ Icc (xiStar - ρ) (xiStar + 2) :=
    ⟨by linarith, by linarith⟩
  have hx_w : x ∈ Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  refine le_trans ((hmono c hcm x hx_w _ hy_w).1 hxu) ?_
  -- the bound at the right endpoint `a = n + 1/2`
  have ha1 : 1 ≤ (n : ℝ) + 1 / 2 := by linarith
  have ha2 : (n : ℝ) + 1 / 2 ≤ 2 * n := by linarith
  have hθ0 : 0 ≤ thS (Nsplit P c : ℝ) ((n : ℝ) + 1 / 2) := (thetaCut_mem' _).1
  have hθ1 : thS (Nsplit P c : ℝ) ((n : ℝ) + 1 / 2) ≤ 1 := (thetaCut_mem' _).2
  have hyS : sigmaHat P c (chiTilde P c ((n : ℝ) + 1 / 2)) =
      sigmaHat P c (chiSh P c ((n : ℝ) + 1 / 2)) + thS (Nsplit P c : ℝ) ((n : ℝ) + 1 / 2) *
        (airySite ((n : ℝ) + 1 / 2) - sigmaHat P c (chiSh P c ((n : ℝ) + 1 / 2))) := by
    have hlne : lam c ≠ 0 := hl0.ne'
    rw [sigmaHat, hup3]
    unfold Sfun Rfun Gfun sigmaHat
    field_simp
    unfold Rfun
    ring
  -- `σ̂(χ^sh_a) ≤ a^{2/3} + C0`
  have hp : c ^ (-(2 / 3) : ℝ) * ((n : ℝ) + 1 / 2) ^ (-(2 / 3) : ℝ) ≤ 1 := by
    have h1 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have h2 : ((n : ℝ) + 1 / 2) ^ (-(2 / 3) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
    have h3 := mul_le_mul h1 h2 (Real.rpow_pos_of_pos (by linarith) _).le zero_le_one
    linarith
  have hu : sigmaHat P c (chiSh P c ((n : ℝ) + 1 / 2)) ≤ ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) + C0 := by
    have h1 := (herr c hce _ ha1).2
    have h2 := le_abs_self (sigmaHat P c (chiSh P c ((n : ℝ) + 1 / 2)) - airySitePhi ((n : ℝ) + 1 / 2))
    have h3 := airySitePhi_le_rpow ha1
    have h4 : Cs * (c ^ (-(2 / 3) : ℝ) * ((n : ℝ) + 1 / 2) ^ (-(2 / 3) : ℝ)) ≤ Cs :=
      mul_le_of_le_one_right hCs.le hp
    rw [hC0]
    nlinarith only [h1, h2, h3, h4]
  -- `s_Ai(a) ≤ a^{2/3} + C0`
  have hs : airySite ((n : ℝ) + 1 / 2) ≤ ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) + C0 := by
    have h1 := (airySite_close ha1).1
    have h2 := le_abs_self (airySite ((n : ℝ) + 1 / 2) - airySitePhi ((n : ℝ) + 1 / 2))
    have h3 := airySitePhi_le_rpow ha1
    have h4 : ((n : ℝ) + 1 / 2) ^ (-(4 / 3) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
    have h5 : 50000 * ((n : ℝ) + 1 / 2) ^ (-(4 / 3) : ℝ) ≤ 50000 := by linarith
    rw [hC0]
    nlinarith only [h1, h2, h3, h5, hCs]
  -- convex combination
  have hconv : sigmaHat P c (chiSh P c ((n : ℝ) + 1 / 2)) + thS (Nsplit P c : ℝ) ((n : ℝ) + 1 / 2) *
      (airySite ((n : ℝ) + 1 / 2) - sigmaHat P c (chiSh P c ((n : ℝ) + 1 / 2))) ≤
      ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) + C0 := by
    nlinarith only [mul_nonneg hθ0 (sub_nonneg.2 hs), mul_nonneg (sub_nonneg.2 hθ1) (sub_nonneg.2 hu)]
  -- `a^{2/3} ≤ 2 n^{2/3}` for `n ≤ a ≤ 2n`
  have hpow : ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1 / 2) ha2 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (by norm_num) hn0] at h1
    have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 / 3 : ℝ) ≤ 1)
      simpa using this
    have h3 : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hn0 _
    nlinarith only [h1, h2, h3]
  have hn23 : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hC0n : C0 ≤ C0 * (n : ℝ) ^ (2 / 3 : ℝ) := le_mul_of_one_le_right hC00 hn23
  rw [hyS]
  nlinarith only [hconv, hpow, hC0n]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_cell_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_cell_le

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`σ̂` on the x-cell of site `n`.**  There are `C, c1` such that for `c ≥ c1`, every site `n ≥ 2` with
`n + 1/2 ≤ 2 N_split` (so the cell lies in the tapered range), and every `x` with
`χ̃_{n-1/2} ≤ x ≤ χ̃_{n+1/2}`: `σ̂(x) ≤ C n^{2/3}`.  `C` depends only on `P` (through the E1 constants). -/
theorem sigmaHat_cell_leOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) + 1 / 2 ≤ 2 * (Nsplit P c : ℝ) → ∀ x : ℝ,
        chiTildeOf D P c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTildeOf D P c ((n : ℝ) + 1 / 2) →
        sigmaHatOf D P c x ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivsOf D P hν
  obtain ⟨ρ, c1m, hρ, hρξ, hc1m, hmono⟩ := sigmaHat_le_iffOf D P
  obtain ⟨Cs, hCs, c1e, hc1e, herr⟩ := sigmaHatOf_site_error D P
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = Cs + 50000 := ⟨_, rfl⟩
  have hC00 : 0 ≤ C0 := by linarith
  refine ⟨2 + C0, max (max c1t c1m) (max c1e 1), by linarith,
    hc1t.trans ((le_max_left c1t c1m).trans (le_max_left _ _)), fun c hc n hn2 hnN x hxl hxu => ?_⟩
  have hct : c1t ≤ c := (le_max_left c1t c1m).trans ((le_max_left _ _).trans hc)
  have hcm : c1m ≤ c := (le_max_right c1t c1m).trans ((le_max_left _ _).trans hc)
  have hce : c1e ≤ c := (le_max_left c1e 1).trans ((le_max_right _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_right c1e 1).trans ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := lam_pos7 hc0
  obtain ⟨t1, t2, t3, -, -, hchi⟩ := htd c hct
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hKc : 0 < Kw / c := div_pos (by linarith) hc0
  obtain ⟨hlo1, -, -, -⟩ := hchi ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
  obtain ⟨hup1, hup2, hup3, -⟩ := hchi ((n : ℝ) + 1 / 2) (by linarith) hnN
  have hxs : xiStar < x := by linarith
  have hy_w : chiTildeOf D P c ((n : ℝ) + 1 / 2) ∈ Icc (xiStar - ρ) (xiStar + 2) :=
    ⟨by linarith, by linarith⟩
  have hx_w : x ∈ Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  refine le_trans ((hmono c hcm x hx_w _ hy_w).1 hxu) ?_
  -- the bound at the right endpoint `a = n + 1/2`
  have ha1 : 1 ≤ (n : ℝ) + 1 / 2 := by linarith
  have ha2 : (n : ℝ) + 1 / 2 ≤ 2 * n := by linarith
  have hθ0 : 0 ≤ thS (Nsplit P c : ℝ) ((n : ℝ) + 1 / 2) := (thetaCut_mem' _).1
  have hθ1 : thS (Nsplit P c : ℝ) ((n : ℝ) + 1 / 2) ≤ 1 := (thetaCut_mem' _).2
  have hyS : sigmaHatOf D P c (chiTildeOf D P c ((n : ℝ) + 1 / 2)) =
      sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c ((n : ℝ) + 1 / 2)) + thS (Nsplit P c : ℝ) ((n : ℝ) + 1 / 2) *
        (airySite ((n : ℝ) + 1 / 2) - sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c ((n : ℝ) + 1 / 2))) := by
    have hlne : lam c ≠ 0 := hl0.ne'
    rw [sigmaHatOf, hup3]
    unfold SfunOf RfunOf GfunOf sigmaHatOf
    field_simp
    unfold RfunOf
    ring
  -- `σ̂(χ^sh_a) ≤ a^{2/3} + C0`
  have hp : c ^ (-(2 / 3) : ℝ) * ((n : ℝ) + 1 / 2) ^ (-(2 / 3) : ℝ) ≤ 1 := by
    have h1 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have h2 : ((n : ℝ) + 1 / 2) ^ (-(2 / 3) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
    have h3 := mul_le_mul h1 h2 (Real.rpow_pos_of_pos (by linarith) _).le zero_le_one
    linarith
  have hu : sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c ((n : ℝ) + 1 / 2)) ≤ ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) + C0 := by
    have h1 := (herr c hce _ ha1).2
    have h2 := le_abs_self (sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c ((n : ℝ) + 1 / 2)) - airySitePhi ((n : ℝ) + 1 / 2))
    have h3 := airySitePhi_le_rpow ha1
    have h4 : Cs * (c ^ (-(2 / 3) : ℝ) * ((n : ℝ) + 1 / 2) ^ (-(2 / 3) : ℝ)) ≤ Cs :=
      mul_le_of_le_one_right hCs.le hp
    rw [hC0]
    nlinarith only [h1, h2, h3, h4]
  -- `s_Ai(a) ≤ a^{2/3} + C0`
  have hs : airySite ((n : ℝ) + 1 / 2) ≤ ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) + C0 := by
    have h1 := (airySite_close ha1).1
    have h2 := le_abs_self (airySite ((n : ℝ) + 1 / 2) - airySitePhi ((n : ℝ) + 1 / 2))
    have h3 := airySitePhi_le_rpow ha1
    have h4 : ((n : ℝ) + 1 / 2) ^ (-(4 / 3) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
    have h5 : 50000 * ((n : ℝ) + 1 / 2) ^ (-(4 / 3) : ℝ) ≤ 50000 := by linarith
    rw [hC0]
    nlinarith only [h1, h2, h3, h5, hCs]
  -- convex combination
  have hconv : sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c ((n : ℝ) + 1 / 2)) + thS (Nsplit P c : ℝ) ((n : ℝ) + 1 / 2) *
      (airySite ((n : ℝ) + 1 / 2) - sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c ((n : ℝ) + 1 / 2))) ≤
      ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) + C0 := by
    nlinarith only [mul_nonneg hθ0 (sub_nonneg.2 hs), mul_nonneg (sub_nonneg.2 hθ1) (sub_nonneg.2 hu)]
  -- `a^{2/3} ≤ 2 n^{2/3}` for `n ≤ a ≤ 2n`
  have hpow : ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1 / 2) ha2 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (by norm_num) hn0] at h1
    have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 / 3 : ℝ) ≤ 1)
      simpa using this
    have h3 : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hn0 _
    nlinarith only [h1, h2, h3]
  have hn23 : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hC0n : C0 ≤ C0 * (n : ℝ) ^ (2 / 3 : ℝ) := le_mul_of_one_le_right hC00 hn23
  rw [hyS]
  nlinarith only [hconv, hpow, hC0n]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_cell_leOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_cell_leOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
