module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartKernel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartCongr
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Spacing
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Amp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipClose
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit

/-!
# FIVE-U package E7, part 97: `TauCoreChart` from `TauChartKernel` and `TauChartCont`

On the window `[lo, x_split]` off `Bad7`, all site slopes of `τ` and `τ̂` are positive (`tauHat_ratio_tip` with base point a site, all sites lying in
`(ξ_*, ξ_* + ρ]` for `ν_0` small), the sites `χ̃_m`, `N < m ≤ 2N`, lie strictly to the right of `x_split` (`chiTilde_gap`), and
`Bad7` already contains the sites `χ̃_m`, `2 ≤ m ≤ N`.  So `core_sub_airy_eq_pieceL_add_cont` holds on the window off `Bad7`, and
`pieceReg_congr_window` turns `PieceReg (pieceL g_x) + PieceReg tauChartCont` into `TauCoreChart`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Ramped

/-- **`TauCoreChart` from the two continuum/kernel inputs.** -/
theorem tauCoreChart_of_kernel_cont (hK : TauChartKernel) (hC : TauChartCont) : TauCoreChart := by
  obtain ⟨r₁, hr₁, ν₁, hν₁, H₁⟩ := hK
  obtain ⟨r₂, hr₂, ν₂, hν₂, H₂⟩ := hC
  obtain ⟨ρ, M0, hρ, hρξ, hM0, hR⟩ := tauHat_ratio_tip
  obtain ⟨rg, hrg, hrgξ, hU⟩ := window_geo_unif
  have hxs := xiStar_pos
  have hk := kTip_pos
  refine ⟨min (min r₁ r₂) (min ρ rg), lt_min (lt_min hr₁ hr₂) (lt_min hρ hrg),
    min (min ν₁ ν₂) (min (kTip / 16) (min (ρ ^ 2 / 24) (kTip / 3 * (2 * ρ / 5) ^ (3 / 2 : ℝ)))),
    lt_min (lt_min hν₁ hν₂) (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
    fun ρ₂ hρ₂ P hP Ce Cs hCs => ?_⟩
  have hρ1 : ρ₂ ≤ r₁ := hρ₂.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ2 : ρ₂ ≤ r₂ := hρ₂.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρρ : ρ₂ ≤ ρ := hρ₂.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hP1 : P.ν0 ≤ ν₁ := hP.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hP2 : P.ν0 ≤ ν₂ := hP.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hP16 : P.ν0 ≤ kTip / 16 := hP.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hPρ : P.ν0 ≤ ρ ^ 2 / 24 := hP.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hPw : P.ν0 ≤ kTip / 3 * (2 * ρ / 5) ^ (3 / 2 : ℝ) :=
    hP.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hν10 : P.ν0 ≤ kTip / 10 := by linarith
  have hν0 := P.ν0_pos
  have hsum := pieceReg_add (H₁ ρ₂ hρ1 P hP1 Ce Cs hCs) (H₂ ρ₂ hρ2 P hP2 Ce Cs hCs)
  -- window size of the sites
  have hwin : (5 / 2 : ℝ) * (3 * P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ ρ := by
    have h1 : 3 * P.ν0 / kTip ≤ (2 * ρ / 5) ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hk]; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at h2
    have : (3 / 2 : ℝ) * (2 / 3) = 1 := by norm_num
    rw [this, Real.rpow_one] at h2
    linarith
  obtain ⟨c1x, hc1x, hxl⟩ := UpperE1.xsplit_lt P.toCutoffParams hν10 hρ hPρ
  obtain ⟨c1R, hc1R, hRc⟩ := hR P.toCutoffParams
  obtain ⟨Q, c1c, hQ, hc1c, hcl⟩ := UpperE6.chi1_close P.toCutoffParams
  obtain ⟨c1d, hc1d, hlam⟩ := UpperE1.lam_le_of_large (ε := ρ / (Q + 1)) (by positivity)
  obtain ⟨c1m, hc1m, hmo⟩ := UpperE8.chiTilde_mono P.toCutoffParams hν10
  obtain ⟨L, c1g, hL, hc1g, hgap⟩ := chiTilde_gap P.toCutoffParams hν10
  obtain ⟨c1w, hc1w, hcw⟩ := UpperE8.chiTilde_window P.toCutoffParams hP16
  obtain ⟨Bg, c1G, hBg, hc1G, hgeo⟩ := hU P hν10
  have hKd := P.Kδ_pos
  refine pieceReg_congr_window hsum ⟨max (max (max (max c1x c1R) (max c1c c1d)) (max c1m c1g)) (max (max c1w c1G)
    (max ((16 * P.Kδ) ^ 2 + 1) (2 / P.ν0))), fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 x hx hbad => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcx, hcR⟩, hcc, hcd⟩, hcm, hcg⟩, ⟨hcwi, hcG⟩, hc4, hcν⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hl := lam_pos7 hc0
  obtain ⟨hN2, -⟩ := hgeo c hcG
  have hN : 1 ≤ Nsplit P.toCutoffParams c := by omega
  have hNr : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hN
  have hρg : ρ₂ ≤ rg := hρ₂.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlo' : xiStar - ρ ≤ lo := by linarith
  have hxsl : xsplit P.toCutoffParams c < xiStar + ρ := hxl c hcx
  have hxI : x ∈ Icc lo (xiStar + ρ) := ⟨hx.1, by linarith [hx.2]⟩
  have hx0 : 0 < x := by
    have : xiStar - rg ≤ lo := by linarith
    linarith [hx.1, hrgξ]
  have hmono := hmo c hcm
  -- sites lie in `(ξ_*, ξ_* + ρ]`
  have hsite : ∀ m : ℕ, 2 ≤ m → m ≤ 2 * Nsplit P.toCutoffParams c →
      xiStar < chiTilde P.toCutoffParams c (m : ℝ) ∧ chiTilde P.toCutoffParams c (m : ℝ) ≤ xiStar + ρ := by
    intro m hm2 hmN
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hmN' : (m : ℝ) ≤ 3 * (Nsplit P.toCutoffParams c : ℝ) := by
      have : (m : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hmN
      linarith
    refine ⟨hmono.2 _ hm1, ?_⟩
    have := hcw c hcwi (m : ℝ) hm1 hmN'
    linarith
  have hrat : ∀ a : ℝ, xiStar < a → a ≤ xiStar + ρ → DifferentiableAt ℝ (tauHat P.toCutoffParams c) a ∧
      0 < dslope langerTau a x ∧ 0 < dslope (tauHat P.toCutoffParams c) a x := by
    intro a ha1 ha2
    obtain ⟨hdiff, D, hDc, hDall⟩ := hRc c hcR lo (xiStar + ρ) a hlo' le_rfl ⟨by linarith, ha2⟩
    obtain ⟨h1, h2, -⟩ := hDall x hxI
    exact ⟨hdiff, h1, h2⟩
  have hxsN : xsplit P.toCutoffParams c = chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ) := rfl
  have hne : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      x ≠ chiTilde P.toCutoffParams c (((j + 2 : ℕ) : ℝ)) := by
    intro j hj hxeq
    have hj' := Finset.mem_range.1 hj
    by_cases hmN : j + 2 ≤ Nsplit P.toCutoffParams c
    · exact hbad (Or.inr ⟨j + 2, by omega, hmN, hxeq⟩)
    · have hlt : Nsplit P.toCutoffParams c < j + 2 := by omega
      have hltr : (Nsplit P.toCutoffParams c : ℝ) < ((j + 2 : ℕ) : ℝ) := by exact_mod_cast hlt
      have hb : ((j + 2 : ℕ) : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by
        have : j + 2 ≤ 2 * Nsplit P.toCutoffParams c := by omega
        exact_mod_cast this
      have hg := hgap c hcg (Nsplit P.toCutoffParams c : ℝ) ((j + 2 : ℕ) : ℝ) hNr hltr.le hb
      have hb0 : 0 < ((j + 2 : ℕ) : ℝ) := by linarith
      have hp : 0 < L * ((j + 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := mul_pos hL (Real.rpow_pos_of_pos hb0 _)
      have hpos : 0 < chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ) -
          chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ) := by
        by_contra hneg
        rw [not_lt] at hneg
        generalize chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ) -
          chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ) = dd at hneg hg
        generalize L * ((j + 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) = pp at hp hg
        have h1 := mul_nonneg hp.le (neg_nonneg.2 hneg)
        have h2 := mul_pos hl (sub_pos.2 hltr)
        linarith [h1, h2, hg]
      have := hx.2
      rw [hxsN] at this
      linarith
  have hsj : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      xiStar < chiTilde P.toCutoffParams c (((j + 2 : ℕ) : ℝ)) ∧
        chiTilde P.toCutoffParams c (((j + 2 : ℕ) : ℝ)) ≤ xiStar + ρ := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    exact hsite (j + 2) (by omega) (by omega)
  have hA : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      0 < dslope langerTau (chiTilde P.toCutoffParams c (((j + 2 : ℕ) : ℝ))) x :=
    fun j hj => (hrat _ (hsj j hj).1 (hsj j hj).2).2.1
  have hB : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      0 < dslope (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (((j + 2 : ℕ) : ℝ))) x :=
    fun j hj => (hrat _ (hsj j hj).1 (hsj j hj).2).2.2
  -- the first site
  obtain ⟨hξa, hQa⟩ := hcl c hcc d hd
  have hlamc := hlam c hcd
  have hQl : Q * lam c ≤ ρ := by
    have h1 : lam c * (Q + 1) ≤ ρ := by
      have := mul_le_mul_of_nonneg_right hlamc (show (0 : ℝ) ≤ Q + 1 by linarith)
      rwa [div_mul_cancel₀ _ (by linarith : Q + 1 ≠ 0)] at this
    nlinarith only [h1, hl, hQ]
  obtain ⟨hd1, hA1, hB1⟩ := hrat _ hξa (by linarith)
  have hsplit := core_sub_airy_eq_pieceL_add_cont P hc0 hN d hx0 hne hA hB (by linarith) hA1 hB1 hd1
  exact hsplit.symm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauCoreChart_of_kernel_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauCoreChart_of_kernel_cont

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`TauCoreChart` from the two continuum/kernel inputs.** -/
theorem tauCoreChart_of_kernel_contOf (D : UpperDatum) (hK : TauChartKernelOf D) (hC : TauChartContOf D) : TauCoreChartOf D := by
  obtain ⟨r₁, hr₁, ν₁, hν₁, H₁⟩ := hK
  obtain ⟨r₂, hr₂, ν₂, hν₂, H₂⟩ := hC
  obtain ⟨ρ, M0, hρ, hρξ, hM0, hR⟩ := tauHat_ratio_tipOf D.toOuterTipDatum
  obtain ⟨rg, hrg, hrgξ, hU⟩ := window_geo_unifOf D.toOuterTipDatum
  have hxs := xiStar_pos
  have hk := kTip_pos
  refine ⟨min (min r₁ r₂) (min ρ rg), lt_min (lt_min hr₁ hr₂) (lt_min hρ hrg),
    min (min ν₁ ν₂) (min (kTip / 16) (min (ρ ^ 2 / 24) (kTip / 3 * (2 * ρ / 5) ^ (3 / 2 : ℝ)))),
    lt_min (lt_min hν₁ hν₂) (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
    fun ρ₂ hρ₂ P hP Ce Cs hCs => ?_⟩
  have hρ1 : ρ₂ ≤ r₁ := hρ₂.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ2 : ρ₂ ≤ r₂ := hρ₂.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρρ : ρ₂ ≤ ρ := hρ₂.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hP1 : P.ν0 ≤ ν₁ := hP.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hP2 : P.ν0 ≤ ν₂ := hP.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hP16 : P.ν0 ≤ kTip / 16 := hP.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hPρ : P.ν0 ≤ ρ ^ 2 / 24 := hP.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hPw : P.ν0 ≤ kTip / 3 * (2 * ρ / 5) ^ (3 / 2 : ℝ) :=
    hP.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hν10 : P.ν0 ≤ kTip / 10 := by linarith
  have hν0 := P.ν0_pos
  have hsum := pieceReg_addOf D (H₁ ρ₂ hρ1 P hP1 Ce Cs hCs) (H₂ ρ₂ hρ2 P hP2 Ce Cs hCs)
  -- window size of the sites
  have hwin : (5 / 2 : ℝ) * (3 * P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ ρ := by
    have h1 : 3 * P.ν0 / kTip ≤ (2 * ρ / 5) ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hk]; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at h2
    have : (3 / 2 : ℝ) * (2 / 3) = 1 := by norm_num
    rw [this, Real.rpow_one] at h2
    linarith
  obtain ⟨c1x, hc1x, hxl⟩ := UpperE1.xsplit_ltOf D.toOuterTipDatum P.toCutoffParams hν10 hρ hPρ
  obtain ⟨c1R, hc1R, hRc⟩ := hR P.toCutoffParams
  obtain ⟨Q, c1c, hQ, hc1c, hcl⟩ := UpperE6.chi1Of_close D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1d, hc1d, hlam⟩ := UpperE1.lam_le_of_large (ε := ρ / (Q + 1)) (by positivity)
  obtain ⟨c1m, hc1m, hmo⟩ := UpperE8.chiTildeOf_mono D.toOuterTipDatum P.toCutoffParams hν10
  obtain ⟨L, c1g, hL, hc1g, hgap⟩ := chiTilde_gapOf D.toOuterTipDatum P.toCutoffParams hν10
  obtain ⟨c1w, hc1w, hcw⟩ := UpperE8.chiTildeOf_window D.toOuterTipDatum P.toCutoffParams hP16
  obtain ⟨Bg, c1G, hBg, hc1G, hgeo⟩ := hU P hν10
  have hKd := P.Kδ_pos
  refine pieceReg_congr_windowOf D hsum ⟨max (max (max (max c1x c1R) (max c1c c1d)) (max c1m c1g)) (max (max c1w c1G)
    (max ((16 * P.Kδ) ^ 2 + 1) (2 / P.ν0))), fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 x hx hbad => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcx, hcR⟩, hcc, hcd⟩, hcm, hcg⟩, ⟨hcwi, hcG⟩, hc4, hcν⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hl := lam_pos7 hc0
  obtain ⟨hN2, -⟩ := hgeo c hcG
  have hN : 1 ≤ Nsplit P.toCutoffParams c := by omega
  have hNr : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hN
  have hρg : ρ₂ ≤ rg := hρ₂.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlo' : xiStar - ρ ≤ lo := by linarith
  have hxsl : xsplitOf D.toOuterTipDatum P.toCutoffParams c < xiStar + ρ := hxl c hcx
  have hxI : x ∈ Icc lo (xiStar + ρ) := ⟨hx.1, by linarith [hx.2]⟩
  have hx0 : 0 < x := by
    have : xiStar - rg ≤ lo := by linarith
    linarith [hx.1, hrgξ]
  have hmono := hmo c hcm
  -- sites lie in `(ξ_*, ξ_* + ρ]`
  have hsite : ∀ m : ℕ, 2 ≤ m → m ≤ 2 * Nsplit P.toCutoffParams c →
      xiStar < chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ) ∧ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ) ≤ xiStar + ρ := by
    intro m hm2 hmN
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hmN' : (m : ℝ) ≤ 3 * (Nsplit P.toCutoffParams c : ℝ) := by
      have : (m : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hmN
      linarith
    refine ⟨hmono.2 _ hm1, ?_⟩
    have := hcw c hcwi (m : ℝ) hm1 hmN'
    linarith
  have hrat : ∀ a : ℝ, xiStar < a → a ≤ xiStar + ρ → DifferentiableAt ℝ (tauHatOf D.toOuterTipDatum P.toCutoffParams c) a ∧
      0 < dslope langerTau a x ∧ 0 < dslope (tauHatOf D.toOuterTipDatum P.toCutoffParams c) a x := by
    intro a ha1 ha2
    obtain ⟨hdiff, Dd, hDc, hDall⟩ := hRc c hcR lo (xiStar + ρ) a hlo' le_rfl ⟨by linarith, ha2⟩
    obtain ⟨h1, h2, -⟩ := hDall x hxI
    exact ⟨hdiff, h1, h2⟩
  have hxsN : xsplitOf D.toOuterTipDatum P.toCutoffParams c = chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ) := rfl
  have hne : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + 2 : ℕ) : ℝ)) := by
    intro j hj hxeq
    have hj' := Finset.mem_range.1 hj
    by_cases hmN : j + 2 ≤ Nsplit P.toCutoffParams c
    · exact hbad (Or.inr ⟨j + 2, by omega, hmN, hxeq⟩)
    · have hlt : Nsplit P.toCutoffParams c < j + 2 := by omega
      have hltr : (Nsplit P.toCutoffParams c : ℝ) < ((j + 2 : ℕ) : ℝ) := by exact_mod_cast hlt
      have hb : ((j + 2 : ℕ) : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by
        have : j + 2 ≤ 2 * Nsplit P.toCutoffParams c := by omega
        exact_mod_cast this
      have hg := hgap c hcg (Nsplit P.toCutoffParams c : ℝ) ((j + 2 : ℕ) : ℝ) hNr hltr.le hb
      have hb0 : 0 < ((j + 2 : ℕ) : ℝ) := by linarith
      have hp : 0 < L * ((j + 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := mul_pos hL (Real.rpow_pos_of_pos hb0 _)
      have hpos : 0 < chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ) -
          chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ) := by
        by_contra hneg
        rw [not_lt] at hneg
        generalize chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ) -
          chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ) = dd at hneg hg
        generalize L * ((j + 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) = pp at hp hg
        have h1 := mul_nonneg hp.le (neg_nonneg.2 hneg)
        have h2 := mul_pos hl (sub_pos.2 hltr)
        linarith [h1, h2, hg]
      have := hx.2
      rw [hxsN] at this
      linarith
  have hsj : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      xiStar < chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + 2 : ℕ) : ℝ)) ∧
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + 2 : ℕ) : ℝ)) ≤ xiStar + ρ := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    exact hsite (j + 2) (by omega) (by omega)
  have hA : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      0 < dslope langerTau (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + 2 : ℕ) : ℝ))) x :=
    fun j hj => (hrat _ (hsj j hj).1 (hsj j hj).2).2.1
  have hB : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      0 < dslope (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + 2 : ℕ) : ℝ))) x :=
    fun j hj => (hrat _ (hsj j hj).1 (hsj j hj).2).2.2
  -- the first site
  obtain ⟨hξa, hQa⟩ := hcl c hcc d hd
  have hlamc := hlam c hcd
  have hQl : Q * lam c ≤ ρ := by
    have h1 : lam c * (Q + 1) ≤ ρ := by
      have := mul_le_mul_of_nonneg_right hlamc (show (0 : ℝ) ≤ Q + 1 by linarith)
      rwa [div_mul_cancel₀ _ (by linarith : Q + 1 ≠ 0)] at this
    nlinarith only [h1, hl, hQ]
  obtain ⟨hd1, hA1, hB1⟩ := hrat _ hξa (by linarith)
  have hsplit := core_sub_airy_eq_pieceL_add_contOf D P hc0 hN d hx0 hne hA hB (by linarith) hA1 hB1 hd1
  exact hsplit.symm


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauCoreChart_of_kernel_contOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauCoreChart_of_kernel_contOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
