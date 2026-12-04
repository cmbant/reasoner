module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell1

/-!
# FIVE-U assembly A4, cells `2 ≤ n ≤ n_0`: the pointwise comparison

As `UpperA4Cell1` (`cell1_arith`, `cell1_pt`) with the floor of `E8cellLow`, `Re W ≥ C⁻¹ n_0⁻¹ C_I² c^{-1/3} δ`, in place of
the slope bound of `E8cellFirst`.  With `δ = K_δ c^{-1} log c`, `U ≥ ½ cS c · floor = (cS K_δ C_I²/(2 C n_0)) c^{-1/3} log c`
and the negative side is `≤ N_0 c^{-1/3} log c`, `N_0 = K(1+V)(C_τ K_δ + 1)`, `V = (|a_{n_0}| + |a_{n_0+1}|)/2`
(the constant `K` of `neg_bdd_pt` has no `V`-dependence).  The comparison holds as soon as
`C_I ≥ M + 1`, `M = 2 C n_0 N_0/(cS K_δ)` (`C_I² ≥ C_I ≥ 1`): this is the low-cell threshold `C_I^{low}` of `A4Core`, chosen after `n_0`.

Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4LowCmp

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped UpperA4Cell1 UpperA4Pref

/-- The low-cell threshold for `C_I` (after `n_0`): `M + 1`, `M = 2 C n_0 K(1+V)(C_τ K_δ + 1)/(cS K_δ)`. -/
noncomputable def ciLow (cS C n0 K V Cτ Kδ : ℝ) : ℝ :=
  2 * C * n0 * (K * (1 + V) * (Cτ * Kδ + 1)) / (cS * Kδ) + 1

/-- **Low cells, pointwise arithmetic.** -/
theorem low_arith {cS C n0 CI K V Cτ Kδ : ℝ} (hcS : 0 < cS) (hC : 0 < C) (hn0 : 0 < n0) (hCI : 1 ≤ CI)
    (hK : 0 ≤ K) (hV : 0 ≤ V) (hCτ : 0 ≤ Cτ) (hKδ : 0 < Kδ)
    {c W Pref U H τ : ℝ} (hc : 3 ≤ c) (hU : 1 / 2 * Pref * W ≤ U) (hPref : cS * c ≤ Pref)
    (hW : C⁻¹ / n0 * (CI ^ 2 * c ^ (-(1 / 3) : ℝ) * (Kδ * c ^ (-1 : ℝ) * Real.log c)) ≤ W)
    (hH : -(K * (1 + V)) * (c ^ (1 / 3 : ℝ) * τ + c ^ (-(1 / 3) : ℝ)) ≤ H)
    (hτ : τ ≤ Cτ * c ^ (1 / 3 : ℝ) * (Kδ * c ^ (-1 : ℝ) * Real.log c))
    (hM : ciLow cS C n0 K V Cτ Kδ ≤ CI) : 0 ≤ U + H := by
  have hc0 : 0 < c := by linarith
  have hlog := log_ge_one hc
  have hlog0 : 0 ≤ Real.log c := by linarith
  set N0 : ℝ := K * (1 + V) * (Cτ * Kδ + 1) with hN0
  have hN00 : 0 ≤ N0 := by positivity
  have hg : 0 < c ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have p1 : c * (c ^ (-(1 / 3) : ℝ) * c ^ (-1 : ℝ)) = c ^ (-(1 / 3) : ℝ) := by
    have h : c ^ (1 : ℝ) * (c ^ (-(1 / 3) : ℝ) * c ^ (-1 : ℝ)) = c ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
    rwa [Real.rpow_one] at h
  have p2 : c ^ (1 / 3 : ℝ) * (c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ)) = c ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
  -- the floor
  set F : ℝ := C⁻¹ / n0 * (CI ^ 2 * c ^ (-(1 / 3) : ℝ) * (Kδ * c ^ (-1 : ℝ) * Real.log c)) with hF
  have hF0 : 0 ≤ F := by
    have : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg hc0.le _
    rw [hF]; positivity
  have hP0 : 0 ≤ Pref := le_trans (by positivity) hPref
  have hU1 : 1 / 2 * (cS * c) * F ≤ U := by
    refine le_trans ?_ hU
    have := mul_le_mul hPref hW hF0 hP0
    nlinarith only [this]
  have eU : 1 / 2 * (cS * c) * F = (cS * Kδ * CI ^ 2 / (2 * C * n0)) * (c ^ (-(1 / 3) : ℝ) * Real.log c) := by
    rw [hF]
    have : 1 / 2 * (cS * c) * (C⁻¹ / n0 * (CI ^ 2 * c ^ (-(1 / 3) : ℝ) * (Kδ * c ^ (-1 : ℝ) * Real.log c))) =
        (cS * Kδ * CI ^ 2 / (2 * C * n0)) * (c * (c ^ (-(1 / 3) : ℝ) * c ^ (-1 : ℝ)) * Real.log c) := by
      field_simp
    rw [this, p1]
  -- M < CI ≤ CI²
  have hMCI : 2 * C * n0 * N0 / (cS * Kδ) ≤ CI ^ 2 := by
    have h1 : 2 * C * n0 * N0 / (cS * Kδ) + 1 ≤ CI := hM
    nlinarith only [h1, hCI]
  have hcoef : N0 ≤ cS * Kδ * CI ^ 2 / (2 * C * n0) := by
    rw [le_div_iff₀ (by positivity)]
    have := (div_le_iff₀ (by positivity : 0 < cS * Kδ)).1 hMCI
    nlinarith only [this]
  have hpos : 0 ≤ c ^ (-(1 / 3) : ℝ) * Real.log c := mul_nonneg hg.le hlog0
  have hU2 : N0 * (c ^ (-(1 / 3) : ℝ) * Real.log c) ≤ U := by
    rw [eU] at hU1
    exact le_trans (mul_le_mul_of_nonneg_right hcoef hpos) hU1
  -- the negative side
  have hτ1 : c ^ (1 / 3 : ℝ) * τ ≤ Cτ * Kδ * (c ^ (-(1 / 3) : ℝ) * Real.log c) := by
    have h1 := mul_le_mul_of_nonneg_left hτ (Real.rpow_nonneg hc0.le (1 / 3 : ℝ))
    have e : c ^ (1 / 3 : ℝ) * (Cτ * c ^ (1 / 3 : ℝ) * (Kδ * c ^ (-1 : ℝ) * Real.log c)) =
        Cτ * Kδ * (c ^ (1 / 3 : ℝ) * (c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ)) * Real.log c) := by ring
    rw [e, p2] at h1
    exact h1
  have hKV : 0 ≤ K * (1 + V) := by positivity
  have hneg : K * (1 + V) * (c ^ (1 / 3 : ℝ) * τ + c ^ (-(1 / 3) : ℝ)) ≤ N0 * (c ^ (-(1 / 3) : ℝ) * Real.log c) := by
    have h1 : c ^ (1 / 3 : ℝ) * τ + c ^ (-(1 / 3) : ℝ) ≤
        (Cτ * Kδ + 1) * (c ^ (-(1 / 3) : ℝ) * Real.log c) := by
      nlinarith only [hτ1, mul_le_mul_of_nonneg_left hlog hg.le, hg]
    have := mul_le_mul_of_nonneg_left h1 hKV
    rw [hN0]; nlinarith only [this]
  linarith only [hU2, hneg, hH]

/-- **Low cells, the comparison core** (real values at `x`): the `E7` window bound `hE7` (valid for `W ≥ 0`), `Pref ≥ c_* c'`,
the floor `hW`, the negative-side bound `hH` and `τ_reg ≤ C_τ c'^{1/3} δ`, and `C_I ≥ C_I^{low}`, give `ĥ(x) ≤ u(x)`.
The Virasoro and datum statements instantiate it (`low_pt`, `low_ptOf`). -/
theorem low_core_real {cS C n0 CI K V Cτ Kδ : ℝ} (hcS : 0 < cS) (hC : 0 < C) (hn0 : 0 < n0) (hCI : 1 ≤ CI)
    (hK : 0 ≤ K) (hV : 0 ≤ V) (hCτ : 0 ≤ Cτ) (hKδ : 0 < Kδ)
    {c W Pr u hh ex τ : ℝ} (hc : 3 ≤ c) (hE7 : 0 ≤ W → 1 / 2 * Pr * W ≤ u * ex) (hex : 0 < ex)
    (hPref : cS * c ≤ Pr)
    (hW : C⁻¹ / n0 * (CI ^ 2 * c ^ (-(1 / 3) : ℝ) * (Kδ * c ^ (-1 : ℝ) * Real.log c)) ≤ W)
    (hH : -(K * (1 + V)) * (c ^ (1 / 3 : ℝ) * τ + c ^ (-(1 / 3) : ℝ)) ≤ -hh * ex)
    (hτ : τ ≤ Cτ * c ^ (1 / 3 : ℝ) * (Kδ * c ^ (-1 : ℝ) * Real.log c))
    (hM : ciLow cS C n0 K V Cτ Kδ ≤ CI) : hh ≤ u := by
  have hc0 : 0 < c := by linarith
  have hlog0 : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
  have hWre : 0 ≤ W := le_trans (mul_nonneg (div_nonneg (inv_nonneg.2 hC.le) hn0.le)
    (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hc0.le _))
      (mul_nonneg (mul_nonneg hKδ.le (Real.rpow_nonneg hc0.le _)) hlog0))) hW
  have hle := hE7 hWre
  have hmain := low_arith hcS hC hn0 hCI hK hV hCτ hKδ hc hle hPref hW hH hτ hM
  have : 0 ≤ (u - hh) * ex := by
    have e : (u - hh) * ex = u * ex + -hh * ex := by ring
    rw [e]; exact hmain
  have := nonneg_of_mul_nonneg_left this hex
  linarith only [this]

open UpperA4Pref in
/-- **Low cells, the comparison lemma** (pointwise in `x`, Virasoro form): `ĥ_0(x) ≤ u(x)`; instance of `low_core_real`. -/
theorem low_pt {cS C n0 K V Cτ : ℝ} (hcS : 0 < cS) (hC : 0 < C) (hn0 : 0 < n0) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hCτ : 0 ≤ Cτ) {P : UpperParams} {c d x Esm Xi τ : ℝ} (hc : 3 ≤ c)
    (hid : uProf P c d x * Real.exp (c * Lfun x) =
      (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
        kappaComb * (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
          Fexact P.toCutoffParams c x *
          Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar) + (Esm + Xi)))
    (hE : |Esm + Xi| ≤ Real.log 2)
    (hPref : cS * c ≤ PrefA4 P.toCutoffParams c x)
    (hW : C⁻¹ / n0 * (P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c) ≤
      (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re)
    (hH : -(K * (1 + V)) * (c ^ (1 / 3 : ℝ) * τ + c ^ (-(1 / 3) : ℝ)) ≤
      -hhatProf P c d x * Real.exp (c * Lfun x))
    (hτ : τ ≤ Cτ * c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c)
    (hM : ciLow cS C n0 K V Cτ P.Kδ ≤ P.CI) :
    hhatProf P c d x ≤ uProf P c d x :=
  low_core_real hcS hC hn0 P.one_le_CI hK hV hCτ P.Kδ_pos hc (fun hWr => e7_window_lower (by linarith) hid hE hWr)
    (Real.exp_pos _) hPref (by simpa [delta] using hW) hH (by simpa [delta] using hτ) hM

open UpperA4Pref in
/-- **Low cells over `D : UpperDatum`** (`low_pt` with the `Of` objects; instance of `low_core_real` at `e7_window_lowerOf`). -/
theorem low_ptOf (D : OuterStrip.UpperDatum) {cS C n0 K V Cτ : ℝ} (hcS : 0 < cS) (hC : 0 < C) (hn0 : 0 < n0)
    (hK : 0 ≤ K) (hV : 0 ≤ V) (hCτ : 0 ≤ Cτ) {P : UpperParams} {c d x Esm Xi τ : ℝ} (hc : 3 ≤ c)
    (hid : OuterStrip.uProfOf D P c d x * Real.exp (c * Lfun x) =
      (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
        kappaComb * (UpperE8.WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
          UpperE10.FexactOf D.toOuterTipDatum P.toCutoffParams c x *
          Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar) + (Esm + Xi)))
    (hE : |Esm + Xi| ≤ Real.log 2)
    (hPref : cS * c ≤ PrefA4Of D.toOuterTipDatum P.toCutoffParams c x)
    (hW : C⁻¹ / n0 * (P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c) ≤
      (UpperE8.WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re)
    (hH : -(K * (1 + V)) * (c ^ (1 / 3 : ℝ) * τ + c ^ (-(1 / 3) : ℝ)) ≤
      -OuterStrip.hhatProfOf D P c d x * Real.exp (c * Lfun x))
    (hτ : τ ≤ Cτ * c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c)
    (hM : ciLow cS C n0 K V Cτ P.Kδ ≤ P.CI) :
    OuterStrip.hhatProfOf D P c d x ≤ OuterStrip.uProfOf D P c d x :=
  low_core_real hcS hC hn0 P.one_le_CI hK hV hCτ P.Kδ_pos hc (fun hWr => e7_window_lowerOf D (by linarith) hid hE hWr)
    (Real.exp_pos _) hPref (by simpa [delta] using hW) hH (by simpa [delta] using hτ) hM

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4LowCmp.low_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms low_pt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4LowCmp.low_ptOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms low_ptOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4LowCmp
