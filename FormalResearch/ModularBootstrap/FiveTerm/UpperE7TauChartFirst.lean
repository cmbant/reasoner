module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartDecomp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartRatio
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceGeo
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Tred
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartD2

/-!
# FIVE-U package E7, part 94: `TauChartFirst` (the first-site chart defect)

`tauChartFirst = log T_red - 𝒦(x, χ'_1) - log λ = log dslope τ χ'_1 x - log dslope τ̂ χ'_1 x` (`tauChartFirst_eq_log_dslope`, exact, on the window), and
`τ̂ = τ + h`, `h = c⁻¹ Ψ_δ ∘ τ`: on the tip window `h' = O(1/c)`, `h'' = O(1/c)` by `psiDelta_d2`, so `dslope_ratio` gives `|F| + |F'| ≤ C/c` (`tauChartFirst_reg`).
Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Ramped

/-- `dslope (tanhShift a) a x = langerT (x - a)`. -/
theorem dslope_tanhShift_eq (a x : ℝ) : dslope (tanhShift a) a x = langerT (x - a) := by
  by_cases hx : x = a
  · subst hx
    rw [dslope_same, (hasDerivAt_tanhShift x).deriv, sub_self, langerT_zero]
  · rw [dslope_of_ne _ hx, slope_def_field, langerT_of_ne (sub_ne_zero.2 hx)]
    have h0 : tanhShift a a = 0 := by unfold tanhShift; simp
    rw [h0, sub_zero]
    rfl

/-- `dslope (f / l) a = dslope f a / l`. -/
theorem dslope_div_const' {f : ℝ → ℝ} {a : ℝ} (hf : DifferentiableAt ℝ f a) (l : ℝ) :
    dslope (fun t => f t / l) a = fun x => dslope f a x / l := by
  funext x
  by_cases hx : x = a
  · subst hx
    rw [dslope_same, dslope_same]
    exact deriv_div_const l
  · rw [dslope_of_ne _ hx, dslope_of_ne _ hx, slope_def_field, slope_def_field]
    field_simp

/-- `tauChartFirst` as a log divided-slope ratio, at every `x > 0` where the slopes are positive. -/
theorem tauChartFirst_eq_log_dslope (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) {x : ℝ} (hx : 0 < x)
    (hy : 0 < chi1 P.toCutoffParams c d)
    (hτ : 0 < dslope langerTau (chi1 P.toCutoffParams c d) x)
    (hB : 0 < dslope (tauHat P.toCutoffParams c) (chi1 P.toCutoffParams c d) x)
    (hdτ : DifferentiableAt ℝ (tauHat P.toCutoffParams c) (chi1 P.toCutoffParams c d)) :
    tauChartFirst P c d x = Real.log (dslope langerTau (chi1 P.toCutoffParams c d) x) -
      Real.log (dslope (tauHat P.toCutoffParams c) (chi1 P.toCutoffParams c d) x) := by
  set a := chi1 P.toCutoffParams c d with ha
  have hl : 0 < lam c := lam_pos7 hc
  have hσ : dslope (sigmaHat P.toCutoffParams c) a x = dslope (tauHat P.toCutoffParams c) a x / lam c := by
    have := dslope_div_const' hdτ (lam c)
    unfold sigmaHat
    rw [this]
  have hT : 0 < Real.tanh (π * (x + a) / 2) := tanh_sign (by nlinarith [Real.pi_pos])
  have hA : 0 < langerT (x - a) := langerT_pos _
  have hQ : langerK x a = Real.log (langerT (x - a)) - Real.log (dslope langerTau a x) + Real.log (Real.tanh (π * (x + a) / 2)) := by
    unfold langerK langerQ2 langerD
    rw [dslope_comm' langerTau x a]
    rw [Real.log_div hA.ne' hτ.ne']
  unfold tauChartFirst Tred
  rw [hQ, hσ, dslope_tanhShift_eq]
  rw [Real.log_div (mul_pos hA hT).ne' (div_pos hB hl).ne', Real.log_mul hA.ne' hT.ne',
    Real.log_div hB.ne' hl.ne']
  ring

/-- **The chart ratio on the tip window** (uniform in the base point `a`): for `[lo, hi] ⊆ [ξ_* - ρ, ξ_* + ρ]` and `a ∈ [lo, hi]`, the log ratio
`log dslope τ a x - log dslope τ̂ a x` is `C¹` on `[lo, hi]`, of size `≤ M₀/c`, with derivative of size `≤ M₀/c`. -/
theorem tauHat_ratio_tip : ∃ ρ M0 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < M0 ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ lo hi a : ℝ, xiStar - ρ ≤ lo → hi ≤ xiStar + ρ → a ∈ Icc lo hi →
      DifferentiableAt ℝ (tauHat P c) a ∧ ∃ D : ℝ → ℝ, ContinuousOn D (Icc lo hi) ∧ ∀ x ∈ Icc lo hi,
        0 < dslope langerTau a x ∧ 0 < dslope (tauHat P c) a x ∧
        |Real.log (dslope langerTau a x) - Real.log (dslope (tauHat P c) a x)| ≤ M0 / c ∧
        HasDerivAt (fun y => Real.log (dslope langerTau a y) - Real.log (dslope (tauHat P c) a y)) (D x) x ∧
        |D x| ≤ M0 / c := by
  obtain ⟨τ0, M, hτ0, hM, hψ⟩ := psiDelta_d2
  obtain ⟨ρ1, hρ1, hρ1ξ, hnear⟩ := langerTau_near_tip (τ0 := τ0 / 2) (by positivity)
  have hxs := xiStar_pos
  set ρ : ℝ := ρ1 / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  obtain ⟨B0, hB0⟩ := langerTau_deriv_bound_compact3 (a := xiStar - ρ1) (b := xiStar + ρ1) (by linarith)
  set B : ℝ := |B0| with hBdef
  have hB : 0 ≤ B := abs_nonneg _
  set Mh : ℝ := M * (B ^ 2 + B + 1) with hMh
  have hMh0 : 0 < Mh := by positivity
  refine ⟨ρ, 16 * (B + 1) * Mh + 4 * Mh, hρ, by linarith, by positivity, fun P => ?_⟩
  have hKd := P.Kδ_pos
  refine ⟨max ((16 * P.Kδ) ^ 2 + 1) (4 * Mh), by
    have := le_max_left ((16 * P.Kδ) ^ 2 + 1) (4 * Mh); nlinarith [sq_nonneg (16 * P.Kδ)], ?_⟩
  intro c hc lo hi a hlo hhi haS
  simp only [max_le_iff] at hc
  obtain ⟨hc4, hcM⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hc4
  set U : Set ℝ := Ioo (xiStar - ρ1) (xiStar + ρ1) with hUdef
  have hUo : IsOpen U := isOpen_Ioo
  have hSU : Icc lo hi ⊆ U := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hUτ : ∀ t ∈ U, 0 < t ∧ -(τ0 / 4) < langerTau t := by
    intro t ht
    have h1 : |t - xiStar| ≤ ρ1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    obtain ⟨h2, -⟩ := hnear t h1
    have := (abs_lt.1 h2).1
    exact ⟨by linarith [ht.1], by linarith⟩
  have hUb : ∀ t ∈ U, |deriv langerTau t| ≤ B ∧ |deriv (deriv langerTau) t| ≤ B ∧ 1 / 2 ≤ deriv langerTau t := by
    intro t ht
    have h1 : |t - xiStar| ≤ ρ1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hm : t ∈ Icc (xiStar - ρ1) (xiStar + ρ1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨b1, b2, -⟩ := hB0 t hm
    exact ⟨b1.trans (le_abs_self _), b2.trans (le_abs_self _), (hnear t h1).2⟩
  have hf1 : ∀ t ∈ U, HasDerivAt langerTau (deriv langerTau t) t := fun t ht => hasDerivAt_langerTau_pos (hUτ t ht).1
  have hf2 : ∀ t ∈ U, HasDerivAt (deriv langerTau) (deriv (deriv langerTau) t) t :=
    fun t ht => hasDerivAt_deriv_langerTau (hUτ t ht).1
  have hhd1 : ∀ t ∈ U, HasDerivAt (fun t => c⁻¹ * psiDelta (delta P c) (langerTau t))
      (c⁻¹ * (deriv (psiDelta (delta P c)) (langerTau t) * deriv langerTau t)) t := by
    intro t ht
    obtain ⟨h0, hτt⟩ := hUτ t ht
    obtain ⟨hd1, -, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau t) hτt
    exact (hd1.hasDerivAt.comp t (hasDerivAt_langerTau_pos h0)).const_mul c⁻¹
  have hhd2 : ∀ t ∈ U, HasDerivAt (fun t => c⁻¹ * (deriv (psiDelta (delta P c)) (langerTau t) * deriv langerTau t))
      (c⁻¹ * (deriv (deriv (psiDelta (delta P c))) (langerTau t) * deriv langerTau t * deriv langerTau t +
        deriv (psiDelta (delta P c)) (langerTau t) * deriv (deriv langerTau) t)) t := by
    intro t ht
    obtain ⟨h0, hτt⟩ := hUτ t ht
    obtain ⟨hd1, hd2, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau t) hτt
    have e1 := hd2.hasDerivAt.comp t (hasDerivAt_langerTau_pos h0)
    have e2 := e1.mul (hasDerivAt_deriv_langerTau h0)
    exact e2.const_mul c⁻¹
  have hinv : 0 < c⁻¹ := inv_pos.2 hc0
  have hb3 : ∀ t ∈ Icc lo hi, |c⁻¹ * (deriv (psiDelta (delta P c)) (langerTau t) * deriv langerTau t)| ≤ c⁻¹ * Mh := by
    intro t ht
    have htU := hSU ht
    obtain ⟨h0, hτt⟩ := hUτ t htU
    obtain ⟨-, -, hb1, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau t) hτt
    obtain ⟨b1, -, -⟩ := hUb t htU
    rw [abs_mul, abs_of_pos hinv, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ hinv.le
    calc _ ≤ M * B := mul_le_mul hb1 b1 (abs_nonneg _) hM.le
      _ ≤ Mh := by rw [hMh]; nlinarith [mul_nonneg hM.le (sq_nonneg B), mul_nonneg hM.le hB]
  have hb4 : ∀ t ∈ Icc lo hi, |c⁻¹ * (deriv (deriv (psiDelta (delta P c))) (langerTau t) * deriv langerTau t * deriv langerTau t +
        deriv (psiDelta (delta P c)) (langerTau t) * deriv (deriv langerTau) t)| ≤ c⁻¹ * Mh := by
    intro t ht
    have htU := hSU ht
    obtain ⟨h0, hτt⟩ := hUτ t htU
    obtain ⟨-, -, hb1, hb2⟩ := hψ (delta P c) hδ0 hδ1 (langerTau t) hτt
    obtain ⟨b1, b2, -⟩ := hUb t htU
    have e1 : |deriv (deriv (psiDelta (delta P c))) (langerTau t) * deriv langerTau t * deriv langerTau t| ≤ M * B * B := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hb2 b1 (abs_nonneg _) hM.le) b1 (abs_nonneg _) (by positivity)
    have e2 : |deriv (psiDelta (delta P c)) (langerTau t) * deriv (deriv langerTau) t| ≤ M * B := by
      rw [abs_mul]; exact mul_le_mul hb1 b2 (abs_nonneg _) hM.le
    rw [abs_mul, abs_of_pos hinv]
    refine mul_le_mul_of_nonneg_left (((abs_add_le _ _).trans (add_le_add e1 e2)).trans ?_) hinv.le
    rw [hMh]; nlinarith [mul_nonneg hM.le (sq_nonneg B), mul_nonneg hM.le hB]
  have hε : c⁻¹ * Mh ≤ 1 / 2 / 2 := by
    rw [inv_mul_le_iff₀ hc0]; linarith
  obtain ⟨D, hDc, hDall⟩ := dslope_ratio (U := U) (S := Icc lo hi) hUo hSU (convex_Icc _ _) hf1 hf2 hhd1 hhd2
    (m := 1 / 2) (M1 := B) (M2 := B) (ε := c⁻¹ * Mh) (by norm_num) hε
    (fun t ht => (hUb t (hSU ht)).2.2) (fun t ht => (hUb t (hSU ht)).1)
    (fun t ht => (hUb t (hSU ht)).2.1) hb3 hb4 haS
  have hTH : (fun t => langerTau t + c⁻¹ * psiDelta (delta P c) (langerTau t)) = tauHat P c := rfl
  rw [hTH] at hDall
  refine ⟨((hf1 a (hSU haS)).differentiableAt.add (hhd1 a (hSU haS)).differentiableAt), D, hDc, fun x hx => ?_⟩
  obtain ⟨hp1, hp2, h1, h2, h3⟩ := hDall x hx
  have e1 : 2 * (c⁻¹ * Mh) / (1 / 2) = 4 * Mh / c := by field_simp; norm_num
  have e2 : 2 * (B + B) * (c⁻¹ * Mh) / (1 / 2) ^ 2 = 16 * B * Mh / c := by field_simp; ring
  refine ⟨hp1, hp2, ?_, h2, ?_⟩
  · refine h1.trans ?_
    rw [e1]; exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hB hMh0.le]) hc0.le
  · refine h3.trans ?_
    rw [e2]; exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hB hMh0.le]) hc0.le

/-- **`TauChartFirst`**: the first-site chart defect is `O_{C¹}(1/c)` on the tip window. -/
theorem tauChartFirst_reg : TauChartFirst := by
  obtain ⟨ρ, M0, hρ, hρξ, hM0, hR⟩ := tauHat_ratio_tip
  obtain ⟨rg, hrg, hrgξ, hU⟩ := window_geo_unif
  have hxs := xiStar_pos
  refine ⟨min ρ rg, lt_min hρ hrg, min (kTip / 10) (ρ ^ 2 / 24),
    lt_min (by have := kTip_pos; positivity) (by positivity), fun ρ₂ hρ₂ P hP Ce Cs _ => ?_⟩
  have hρ2a : ρ₂ ≤ ρ := hρ₂.trans (min_le_left _ _)
  have hρ2g : ρ₂ ≤ rg := hρ₂.trans (min_le_right _ _)
  have hν : P.ν0 ≤ kTip / 10 := hP.trans (min_le_left _ _)
  have hνρ : P.ν0 ≤ ρ ^ 2 / 24 := hP.trans (min_le_right _ _)
  obtain ⟨Bg, c1g, hBg, hc1g, hgeo⟩ := hU P hν
  obtain ⟨c1x, hc1x, hxl⟩ := xsplit_lt P.toCutoffParams hν hρ hνρ
  obtain ⟨rg', hrg', c1e, hc1e, hge⟩ := xsplit_ge P.toCutoffParams hν
  obtain ⟨Q, c1c, hQ, hc1c, hcl⟩ := UpperE6.chi1_close P.toCutoffParams
  obtain ⟨c1d, hc1d, hlam⟩ := UpperE1.lam_le_of_large (ε := rg' / (Q + 1)) (by positivity)
  obtain ⟨c1R, hc1R, hRc⟩ := hR P.toCutoffParams
  have hKd := P.Kδ_pos
  have hν0 := P.ν0_pos
  refine ⟨2 * M0, max (max (max (max c1g c1x) (max c1e c1c)) (max c1d c1R)) (max ((16 * P.Kδ) ^ 2 + 1) (2 / P.ν0)),
    by positivity, le_trans hc1g ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))), ?_⟩
  intro c d hc hH hdisp heps hd hd3 lo hlo1 hlo2
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcg, hcx⟩, hce, hcc⟩, hcd, hcR⟩, hc4, hcν⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  obtain ⟨hN2, hgeo'⟩ := hgeo c hcg
  obtain ⟨hmono, -, -, hgeN⟩ := hgeo' lo (by linarith [min_le_right ρ rg]) hlo2
  have hxsl : xsplit P.toCutoffParams c < xiStar + ρ := hxl c hcx
  have hxsge : xiStar + rg' ≤ xsplit P.toCutoffParams c := hge c hce
  obtain ⟨hξa, hQa⟩ := hcl c hcc d hd
  have hlamc := hlam c hcd
  have hQl : Q * lam c ≤ rg' := by
    have h1 : lam c * (Q + 1) ≤ rg' := by
      have := mul_le_mul_of_nonneg_right hlamc (show (0 : ℝ) ≤ Q + 1 by linarith)
      rwa [div_mul_cancel₀ _ (by linarith : Q + 1 ≠ 0)] at this
    nlinarith only [h1, lam_pos7 hc0, hQ]
  have haS : chi1 P.toCutoffParams c d ∈ Icc lo (xsplit P.toCutoffParams c) := ⟨by linarith, by linarith⟩
  obtain ⟨hdiff, D, hDc, hDall⟩ := hRc c hcR lo (xsplit P.toCutoffParams c) _ (by linarith [min_le_left ρ rg]) hxsl.le haS
  have hfin := bad7_window_finite P c lo (by omega) hmono hgeN
  have hGF : ∀ x ∈ Icc lo (xsplit P.toCutoffParams c), tauChartFirst P c d x =
      Real.log (dslope langerTau (chi1 P.toCutoffParams c d) x) -
        Real.log (dslope (tauHat P.toCutoffParams c) (chi1 P.toCutoffParams c d) x) := by
    intro x hx
    obtain ⟨h1, h2, -⟩ := hDall x hx
    exact tauChartFirst_eq_log_dslope P hc0 d (by linarith [hx.1, xiStar_pos, min_le_left ρ rg]) (by linarith) h1 h2 hdiff
  refine ⟨fun x => Real.log (dslope langerTau (chi1 P.toCutoffParams c d) x) -
      Real.log (dslope (tauHat P.toCutoffParams c) (chi1 P.toCutoffParams c d) x), D,
    {x : ℝ | x ∈ Icc lo (xsplit P.toCutoffParams c) ∧ Bad7 P c x}, hfin, fun x hx hb => ⟨hx, hb⟩,
    fun x hx => (hDall x hx).2.2.2.1.hasDerivWithinAt, hDc, fun x hx _ => (hGF x hx).symm, ?_⟩
  intro x hx _
  have hxI : x ∈ Icc lo (xsplit P.toCutoffParams c) := Ioo_subset_Icc_self hx
  have hev : tauChartFirst P c d =ᶠ[𝓝 x] fun y => Real.log (dslope langerTau (chi1 P.toCutoffParams c d) y) -
      Real.log (dslope (tauHat P.toCutoffParams c) (chi1 P.toCutoffParams c d) y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hGF y (Ioo_subset_Icc_self hy)
  have hder : deriv (tauChartFirst P c d) x = D x := by
    rw [hev.deriv_eq]; exact (hDall x hxI).2.2.2.1.deriv
  obtain ⟨-, -, h3, -, h5⟩ := hDall x hxI
  rw [hder, hGF x hxI]
  have : 2 * M0 / c = M0 / c + M0 / c := by ring
  rw [this]
  exact add_le_add (by simpa [hGF x hxI] using h3) h5

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartFirst_eq_log_dslope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartFirst_eq_log_dslope

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_ratio_tip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_ratio_tip

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartFirst_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartFirst_reg

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `tauChartFirst` as a log divided-slope ratio, at every `x > 0` where the slopes are positive. -/
theorem tauChartFirst_eq_log_dslopeOf (D : OuterTipDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) {x : ℝ} (hx : 0 < x)
    (hy : 0 < chi1Of D P.toCutoffParams c d)
    (hτ : 0 < dslope langerTau (chi1Of D P.toCutoffParams c d) x)
    (hB : 0 < dslope (tauHatOf D P.toCutoffParams c) (chi1Of D P.toCutoffParams c d) x)
    (hdτ : DifferentiableAt ℝ (tauHatOf D P.toCutoffParams c) (chi1Of D P.toCutoffParams c d)) :
    tauChartFirstOf D P c d x = Real.log (dslope langerTau (chi1Of D P.toCutoffParams c d) x) -
      Real.log (dslope (tauHatOf D P.toCutoffParams c) (chi1Of D P.toCutoffParams c d) x) := by
  set a := chi1Of D P.toCutoffParams c d with ha
  have hl : 0 < lam c := lam_pos7 hc
  have hσ : dslope (sigmaHatOf D P.toCutoffParams c) a x = dslope (tauHatOf D P.toCutoffParams c) a x / lam c := by
    have := dslope_div_const' hdτ (lam c)
    unfold sigmaHatOf
    rw [this]
  have hT : 0 < Real.tanh (π * (x + a) / 2) := tanh_sign (by nlinarith [Real.pi_pos])
  have hA : 0 < langerT (x - a) := langerT_pos _
  have hQ : langerK x a = Real.log (langerT (x - a)) - Real.log (dslope langerTau a x) + Real.log (Real.tanh (π * (x + a) / 2)) := by
    unfold langerK langerQ2 langerD
    rw [dslope_comm' langerTau x a]
    rw [Real.log_div hA.ne' hτ.ne']
  unfold tauChartFirstOf TredOf
  rw [hQ, hσ, dslope_tanhShift_eq]
  rw [Real.log_div (mul_pos hA hT).ne' (div_pos hB hl).ne', Real.log_mul hA.ne' hT.ne',
    Real.log_div hB.ne' hl.ne']
  ring


/-- **The chart ratio on the tip window** (uniform in the base point `a`): for `[lo, hi] ⊆ [ξ_* - ρ, ξ_* + ρ]` and `a ∈ [lo, hi]`, the log ratio
`log dslope τ a x - log dslope τ̂ a x` is `C¹` on `[lo, hi]`, of size `≤ M₀/c`, with derivative of size `≤ M₀/c`. -/
theorem tauHat_ratio_tipOf (D : OuterTipDatum) : ∃ ρ M0 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < M0 ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ lo hi a : ℝ, xiStar - ρ ≤ lo → hi ≤ xiStar + ρ → a ∈ Icc lo hi →
      DifferentiableAt ℝ (tauHatOf D P c) a ∧ ∃ Dd : ℝ → ℝ, ContinuousOn Dd (Icc lo hi) ∧ ∀ x ∈ Icc lo hi,
        0 < dslope langerTau a x ∧ 0 < dslope (tauHatOf D P c) a x ∧
        |Real.log (dslope langerTau a x) - Real.log (dslope (tauHatOf D P c) a x)| ≤ M0 / c ∧
        HasDerivAt (fun y => Real.log (dslope langerTau a y) - Real.log (dslope (tauHatOf D P c) a y)) (Dd x) x ∧
        |Dd x| ≤ M0 / c := by
  obtain ⟨τ0, M, hτ0, hM, hψ⟩ := psiDeltaOf_d2 D
  obtain ⟨ρ1, hρ1, hρ1ξ, hnear⟩ := langerTau_near_tip (τ0 := τ0 / 2) (by positivity)
  have hxs := xiStar_pos
  set ρ : ℝ := ρ1 / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  obtain ⟨B0, hB0⟩ := langerTau_deriv_bound_compact3 (a := xiStar - ρ1) (b := xiStar + ρ1) (by linarith)
  set B : ℝ := |B0| with hBdef
  have hB : 0 ≤ B := abs_nonneg _
  set Mh : ℝ := M * (B ^ 2 + B + 1) with hMh
  have hMh0 : 0 < Mh := by positivity
  refine ⟨ρ, 16 * (B + 1) * Mh + 4 * Mh, hρ, by linarith, by positivity, fun P => ?_⟩
  have hKd := P.Kδ_pos
  refine ⟨max ((16 * P.Kδ) ^ 2 + 1) (4 * Mh), by
    have := le_max_left ((16 * P.Kδ) ^ 2 + 1) (4 * Mh); nlinarith [sq_nonneg (16 * P.Kδ)], ?_⟩
  intro c hc lo hi a hlo hhi haS
  simp only [max_le_iff] at hc
  obtain ⟨hc4, hcM⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hc4
  set U : Set ℝ := Ioo (xiStar - ρ1) (xiStar + ρ1) with hUdef
  have hUo : IsOpen U := isOpen_Ioo
  have hSU : Icc lo hi ⊆ U := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hUτ : ∀ t ∈ U, 0 < t ∧ -(τ0 / 4) < langerTau t := by
    intro t ht
    have h1 : |t - xiStar| ≤ ρ1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    obtain ⟨h2, -⟩ := hnear t h1
    have := (abs_lt.1 h2).1
    exact ⟨by linarith [ht.1], by linarith⟩
  have hUb : ∀ t ∈ U, |deriv langerTau t| ≤ B ∧ |deriv (deriv langerTau) t| ≤ B ∧ 1 / 2 ≤ deriv langerTau t := by
    intro t ht
    have h1 : |t - xiStar| ≤ ρ1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hm : t ∈ Icc (xiStar - ρ1) (xiStar + ρ1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨b1, b2, -⟩ := hB0 t hm
    exact ⟨b1.trans (le_abs_self _), b2.trans (le_abs_self _), (hnear t h1).2⟩
  have hf1 : ∀ t ∈ U, HasDerivAt langerTau (deriv langerTau t) t := fun t ht => hasDerivAt_langerTau_pos (hUτ t ht).1
  have hf2 : ∀ t ∈ U, HasDerivAt (deriv langerTau) (deriv (deriv langerTau) t) t :=
    fun t ht => hasDerivAt_deriv_langerTau (hUτ t ht).1
  have hhd1 : ∀ t ∈ U, HasDerivAt (fun t => c⁻¹ * UpperE0.psiDeltaOf D (delta P c) (langerTau t))
      (c⁻¹ * (deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau t) * deriv langerTau t)) t := by
    intro t ht
    obtain ⟨h0, hτt⟩ := hUτ t ht
    obtain ⟨hd1, -, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau t) hτt
    exact (hd1.hasDerivAt.comp t (hasDerivAt_langerTau_pos h0)).const_mul c⁻¹
  have hhd2 : ∀ t ∈ U, HasDerivAt (fun t => c⁻¹ * (deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau t) * deriv langerTau t))
      (c⁻¹ * (deriv (deriv (UpperE0.psiDeltaOf D (delta P c))) (langerTau t) * deriv langerTau t * deriv langerTau t +
        deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau t) * deriv (deriv langerTau) t)) t := by
    intro t ht
    obtain ⟨h0, hτt⟩ := hUτ t ht
    obtain ⟨hd1, hd2, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau t) hτt
    have e1 := hd2.hasDerivAt.comp t (hasDerivAt_langerTau_pos h0)
    have e2 := e1.mul (hasDerivAt_deriv_langerTau h0)
    exact e2.const_mul c⁻¹
  have hinv : 0 < c⁻¹ := inv_pos.2 hc0
  have hb3 : ∀ t ∈ Icc lo hi, |c⁻¹ * (deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau t) * deriv langerTau t)| ≤ c⁻¹ * Mh := by
    intro t ht
    have htU := hSU ht
    obtain ⟨h0, hτt⟩ := hUτ t htU
    obtain ⟨-, -, hb1, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau t) hτt
    obtain ⟨b1, -, -⟩ := hUb t htU
    rw [abs_mul, abs_of_pos hinv, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ hinv.le
    calc _ ≤ M * B := mul_le_mul hb1 b1 (abs_nonneg _) hM.le
      _ ≤ Mh := by rw [hMh]; nlinarith [mul_nonneg hM.le (sq_nonneg B), mul_nonneg hM.le hB]
  have hb4 : ∀ t ∈ Icc lo hi, |c⁻¹ * (deriv (deriv (UpperE0.psiDeltaOf D (delta P c))) (langerTau t) * deriv langerTau t * deriv langerTau t +
        deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau t) * deriv (deriv langerTau) t)| ≤ c⁻¹ * Mh := by
    intro t ht
    have htU := hSU ht
    obtain ⟨h0, hτt⟩ := hUτ t htU
    obtain ⟨-, -, hb1, hb2⟩ := hψ (delta P c) hδ0 hδ1 (langerTau t) hτt
    obtain ⟨b1, b2, -⟩ := hUb t htU
    have e1 : |deriv (deriv (UpperE0.psiDeltaOf D (delta P c))) (langerTau t) * deriv langerTau t * deriv langerTau t| ≤ M * B * B := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hb2 b1 (abs_nonneg _) hM.le) b1 (abs_nonneg _) (by positivity)
    have e2 : |deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau t) * deriv (deriv langerTau) t| ≤ M * B := by
      rw [abs_mul]; exact mul_le_mul hb1 b2 (abs_nonneg _) hM.le
    rw [abs_mul, abs_of_pos hinv]
    refine mul_le_mul_of_nonneg_left (((abs_add_le _ _).trans (add_le_add e1 e2)).trans ?_) hinv.le
    rw [hMh]; nlinarith [mul_nonneg hM.le (sq_nonneg B), mul_nonneg hM.le hB]
  have hε : c⁻¹ * Mh ≤ 1 / 2 / 2 := by
    rw [inv_mul_le_iff₀ hc0]; linarith
  obtain ⟨Dd, hDc, hDall⟩ := dslope_ratio (U := U) (S := Icc lo hi) hUo hSU (convex_Icc _ _) hf1 hf2 hhd1 hhd2
    (m := 1 / 2) (M1 := B) (M2 := B) (ε := c⁻¹ * Mh) (by norm_num) hε
    (fun t ht => (hUb t (hSU ht)).2.2) (fun t ht => (hUb t (hSU ht)).1)
    (fun t ht => (hUb t (hSU ht)).2.1) hb3 hb4 haS
  have hTH : (fun t => langerTau t + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) (langerTau t)) = tauHatOf D P c := rfl
  rw [hTH] at hDall
  refine ⟨((hf1 a (hSU haS)).differentiableAt.add (hhd1 a (hSU haS)).differentiableAt), Dd, hDc, fun x hx => ?_⟩
  obtain ⟨hp1, hp2, h1, h2, h3⟩ := hDall x hx
  have e1 : 2 * (c⁻¹ * Mh) / (1 / 2) = 4 * Mh / c := by field_simp; norm_num
  have e2 : 2 * (B + B) * (c⁻¹ * Mh) / (1 / 2) ^ 2 = 16 * B * Mh / c := by field_simp; ring
  refine ⟨hp1, hp2, ?_, h2, ?_⟩
  · refine h1.trans ?_
    rw [e1]; exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hB hMh0.le]) hc0.le
  · refine h3.trans ?_
    rw [e2]; exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hB hMh0.le]) hc0.le


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartFirst_eq_log_dslopeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartFirst_eq_log_dslopeOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_ratio_tipOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_ratio_tipOf

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`TauChartFirst`**: the first-site chart defect is `O_{C¹}(1/c)` on the tip window. -/
theorem tauChartFirst_regOf (D : UpperDatum) : TauChartFirstOf D := by
  obtain ⟨ρ, M0, hρ, hρξ, hM0, hR⟩ := tauHat_ratio_tipOf D.toOuterTipDatum
  obtain ⟨rg, hrg, hrgξ, hU⟩ := window_geo_unifOf D.toOuterTipDatum
  have hxs := xiStar_pos
  refine ⟨min ρ rg, lt_min hρ hrg, min (kTip / 10) (ρ ^ 2 / 24),
    lt_min (by have := kTip_pos; positivity) (by positivity), fun ρ₂ hρ₂ P hP Ce Cs _ => ?_⟩
  have hρ2a : ρ₂ ≤ ρ := hρ₂.trans (min_le_left _ _)
  have hρ2g : ρ₂ ≤ rg := hρ₂.trans (min_le_right _ _)
  have hν : P.ν0 ≤ kTip / 10 := hP.trans (min_le_left _ _)
  have hνρ : P.ν0 ≤ ρ ^ 2 / 24 := hP.trans (min_le_right _ _)
  obtain ⟨Bg, c1g, hBg, hc1g, hgeo⟩ := hU P hν
  obtain ⟨c1x, hc1x, hxl⟩ := xsplit_ltOf D.toOuterTipDatum P.toCutoffParams hν hρ hνρ
  obtain ⟨rg', hrg', c1e, hc1e, hge⟩ := xsplit_geOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨Q, c1c, hQ, hc1c, hcl⟩ := UpperE6.chi1Of_close D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1d, hc1d, hlam⟩ := UpperE1.lam_le_of_large (ε := rg' / (Q + 1)) (by positivity)
  obtain ⟨c1R, hc1R, hRc⟩ := hR P.toCutoffParams
  have hKd := P.Kδ_pos
  have hν0 := P.ν0_pos
  refine ⟨2 * M0, max (max (max (max c1g c1x) (max c1e c1c)) (max c1d c1R)) (max ((16 * P.Kδ) ^ 2 + 1) (2 / P.ν0)),
    by positivity, le_trans hc1g ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))), ?_⟩
  intro c d hc hH hdisp heps hd hd3 lo hlo1 hlo2
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcg, hcx⟩, hce, hcc⟩, hcd, hcR⟩, hc4, hcν⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  obtain ⟨hN2, hgeo'⟩ := hgeo c hcg
  obtain ⟨hmono, -, -, hgeN⟩ := hgeo' lo (by linarith [min_le_right ρ rg]) hlo2
  have hxsl : xsplitOf D.toOuterTipDatum P.toCutoffParams c < xiStar + ρ := hxl c hcx
  have hxsge : xiStar + rg' ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c := hge c hce
  obtain ⟨hξa, hQa⟩ := hcl c hcc d hd
  have hlamc := hlam c hcd
  have hQl : Q * lam c ≤ rg' := by
    have h1 : lam c * (Q + 1) ≤ rg' := by
      have := mul_le_mul_of_nonneg_right hlamc (show (0 : ℝ) ≤ Q + 1 by linarith)
      rwa [div_mul_cancel₀ _ (by linarith : Q + 1 ≠ 0)] at this
    nlinarith only [h1, lam_pos7 hc0, hQ]
  have haS : chi1Of D.toOuterTipDatum P.toCutoffParams c d ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c) := ⟨by linarith, by linarith⟩
  obtain ⟨hdiff, Dd, hDc, hDall⟩ := hRc c hcR lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c) _ (by linarith [min_le_left ρ rg]) hxsl.le haS
  have hfin := bad7_window_finiteOf D.toOuterTipDatum P c lo (by omega) hmono hgeN
  have hGF : ∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), tauChartFirstOf D.toOuterTipDatum P c d x =
      Real.log (dslope langerTau (chi1Of D.toOuterTipDatum P.toCutoffParams c d) x) -
        Real.log (dslope (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chi1Of D.toOuterTipDatum P.toCutoffParams c d) x) := by
    intro x hx
    obtain ⟨h1, h2, -⟩ := hDall x hx
    exact tauChartFirst_eq_log_dslopeOf D.toOuterTipDatum P hc0 d (by linarith [hx.1, xiStar_pos, min_le_left ρ rg]) (by linarith) h1 h2 hdiff
  refine ⟨fun x => Real.log (dslope langerTau (chi1Of D.toOuterTipDatum P.toCutoffParams c d) x) -
      Real.log (dslope (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chi1Of D.toOuterTipDatum P.toCutoffParams c d) x), Dd,
    {x : ℝ | x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ∧ Bad7Of D.toOuterTipDatum P c x}, hfin, fun x hx hb => ⟨hx, hb⟩,
    fun x hx => (hDall x hx).2.2.2.1.hasDerivWithinAt, hDc, fun x hx _ => (hGF x hx).symm, ?_⟩
  intro x hx _
  have hxI : x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c) := Ioo_subset_Icc_self hx
  have hev : tauChartFirstOf D.toOuterTipDatum P c d =ᶠ[𝓝 x] fun y => Real.log (dslope langerTau (chi1Of D.toOuterTipDatum P.toCutoffParams c d) y) -
      Real.log (dslope (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chi1Of D.toOuterTipDatum P.toCutoffParams c d) y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hGF y (Ioo_subset_Icc_self hy)
  have hder : deriv (tauChartFirstOf D.toOuterTipDatum P c d) x = Dd x := by
    rw [hev.deriv_eq]; exact (hDall x hxI).2.2.2.1.deriv
  obtain ⟨-, -, h3, -, h5⟩ := hDall x hxI
  rw [hder, hGF x hxI]
  have : 2 * M0 / c = M0 / c + M0 / c := by ring
  rw [this]
  exact add_le_add (by simpa [hGF x hxI] using h3) h5


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartFirst_regOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartFirst_regOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
