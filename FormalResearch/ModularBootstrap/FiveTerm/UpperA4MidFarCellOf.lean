module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarR
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidX
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidLin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidMono
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearBk
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidEta
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidWin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperB0Limit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeSaddleData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4SaddleLowerOf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBodies
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAiLow
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNegPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefSharp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBridge
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBk
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfE4b
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TwoPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Prelim
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCancel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPts
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarCell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGeoOf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidShell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Of
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tau

/-!
# FIVE-U assembly A4, far Mid cells over the datum `Dt`: `far_cellOf`

The datum form of `UpperA4MidFarCell.far_cell`: the same proof with `E4BodyOf Dt`, `E7BodyOf Dt`, `E8cellMidOf Dt`,
`ETauBodyOf Dt`, `chi1Of`, `xsplitOf`, `sigmaHatOf`, `WtipOf`, `hhatProfOf`, `uProfOf`, `qSubOf`, `PrefA4Of` and the
geometry `MidGeoConclOf Dt`, `CpreLowerAtOf Dt`.  The datum variable is `Dt` (the real `D` of the statement is unchanged).
Class: proved (assembly of the scalar lemmas).
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarCellOf

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped UpperA4MidFarPt
  UpperA4MidFarR UpperA4MidCmp UpperE7 UpperE6 UpperA4Pref UpperA4MidNegPt UpperA4MidBridge UpperA4MidBk UpperA4Neg
  UpperA4MidPts UpperA4MidBud UpperA4MidSmall UpperA4MidOrd UpperA4MidData UpperA4MidCancel UpperA4MidFarCell
  UpperA4MidGeoOf UpperA4MidShell

/-- `bridge_mid_lowerOf` over the datum `D` (the lower Mid bridge with `combAmpOf`, `PrefA4Of`, `sigmaHatOf`): the lower
Mid bridge, through `bridge_midOf` and the datum-free `rho_lower`. -/
theorem bridge_mid_lowerOf (Dt : UpperDatum) (P0 : CutoffParams) {c x d η : ℝ} (hc : 0 < c) (hx : xiStar < x) {n : ℕ}
    (hn : 2 ≤ n) (hδ0 : 0 < delta P0 c) (hδ1 : delta P0 c < 1)
    (hσ : 0 < UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x)
    (hη : |UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x - langerTau x / lam c| ≤ η * UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x) (hη1 : η ≤ 1 / 2)
    (hva : |airyZero 1| < kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x)
    (he1 : |airyZero 1| * abs (kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x - |airyZero n|) /
        (|airyZero n| * (kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x - |airyZero 1|)) ≤ 1 / 2)
    (he2 : |d| / (kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x - |airyZero 1|) ≤ 1 / 2) :
    2 * combAmpOf Dt.toOuterStripDatum (delta P0 c) x *
        (1 - 3 / 2 * η - |airyZero 1| * abs (kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x - |airyZero n|) /
          (|airyZero n| * (kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x - |airyZero 1|)) -
          |d| / (kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x - |airyZero 1|)) ≤
      PrefA4Of Dt.toOuterTipDatum P0 c x * AbaseWtip d (kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x) * Upsilon c x n := by
  have hamp : 0 ≤ combAmpOf Dt.toOuterStripDatum (delta P0 c) x := (combAmpOf_pos Dt hδ0 hδ1 hx).le
  rw [bridge_midOf Dt.toOuterTipDatum P0 hc hx hn hσ]
  have han : 0 < |airyZero n| := lt_trans (abs_pos.mpr (airyZero_neg 1).ne) (UpperE1.abs_airyZero_lt hn)
  have := rho_lower (σ := langerTau x / lam c) (s := UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x) (v := kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x)
    (a1 := |airyZero 1|) (an := |airyZero n|) (d := d) hσ hη hη1 (abs_pos.mpr (airyZero_neg 1).ne) han hva he1 he2
  exact mul_le_mul_of_nonneg_left this (by linarith [hamp])

/-- The `lip_of_derivWithin_le` argument for `x ↦ τ_reg(a(x))` with an arbitrary right endpoint `b` (the datum window `xsplitOf`). -/
lemma tauReg_lip_gen (P0 : CutoffParams) (c rs M b : ℝ)
    (hf : ContDiffOn ℝ 2 (fun x => tauReg P0 c (aOfX x)) (Icc (xiStar - rs) b))
    (hd : ∀ x ∈ Icc (xiStar - rs) b,
      |derivWithin (fun x => tauReg P0 c (aOfX x)) (Icc (xiStar - rs) b) x| ≤ M)
    {x y : ℝ} (hx : x ∈ Icc (xiStar - rs) b) (hy : y ∈ Icc (xiStar - rs) b) :
    |tauReg P0 c (aOfX x) - tauReg P0 c (aOfX y)| ≤ M * |x - y| :=
  UpperA4MidPts.lip_of_derivWithin_le hf hd hx hy

set_option maxHeartbeats 4000000 in
theorem far_cellOf (Dt : UpperDatum) (P0 : CutoffParams) (r c0p e0p : ℝ) (_hr0 : 0 < r) (hr1 : r ≤ 1) (hc0p : 0 < c0p) (he0p : 0 < e0p)
    (hcpl : CpreLowerAtOf Dt r c0p e0p) (hgeo : MidGeoConclOf Dt P0 r) (hν1 : P0.ν0 ≤ 1)
    (rs C4 Cτ CF : ℝ) (hrs : 0 < rs) (hC4 : 1 ≤ C4) (hCτ : 1 ≤ Cτ) (hCF : 1 ≤ CF) :
    ∃ nmin CIfar : ℝ, ∀ P : UpperParams, P.toCutoffParams = P0 → CIfar ≤ P.CI → nmin ≤ (P.n0 : ℝ) →
      ∀ C7 C' : ℝ, 0 ≤ C7 → 0 ≤ C' → ∀ D : ℝ, 0 < D → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
        |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
        E4BodyOf Dt rs C4 P c d → E7BodyOf Dt rs C7 P c d → E8cellMidOf Dt rs CF C' P c d → ETauBodyOf Dt.toOuterTipDatum rs Cτ P c d →
        ∀ (x : ℝ) (n : ℕ), UpperE1.chi1Of Dt.toOuterTipDatum P0 c d ≤ x → x ≤ UpperE1.xsplitOf Dt.toOuterTipDatum P0 c → P.n0 < n → n ≤ Nsplit P0 c →
          4 * n ≤ 3 * Nsplit P0 c → AiryCell n (kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x) →
          OuterStrip.hhatProfOf Dt P c d x ≤ OuterStrip.uProfOf Dt P c d x := by
  unfold MidGeoConclOf at hgeo
  obtain ⟨K1, K2, Kθ, Lc, Cs, KR, CΨ, k, K, nT, c1, hc1, hK1, hK2, hKθ, hLc, hCs, hKR, hCΨ, hk, hK, hG⟩ := hgeo
  obtain ⟨Kv, hKv, hcellK⟩ := UpperA4MidZ.cell_two_sided
  obtain ⟨Kz, hKz, hz⟩ := UpperA4MidZ.zero_two_sided
  obtain ⟨g, hg, n1, hair⟩ := UpperA4MidAiLow.airy_sq_lower_node
  have hκ := kappaComb_pos
  have hkT := kTip_pos
  have hKδ := P0.Kδ_pos
  have ha1 : 0 < |airyZero 1| := by
    have := airyZero_one.2; rw [abs_of_neg (by linarith)]; linarith
  set Kl : ℝ := kTip ^ (-(2 / 3) : ℝ) with hKl
  have hKl0 : 0 < Kl := Real.rpow_pos_of_pos hkT _
  set kt : ℝ := P0.Kδ / Cτ with hkt
  set Kt : ℝ := Cτ * P0.Kδ with hKt
  have hkt0 : 0 < kt := by positivity
  have hKt0 : 0 ≤ Kt := by positivity
  set Kη : ℝ := CΨ * kappaComb / Kl with hKη
  set Ke1 : ℝ := |airyZero 1| with hKe1
  set G0 : ℝ := π * g / 2 with hG0
  have hG00 : 0 < G0 := by positivity
  obtain ⟨nfp, CIfp, hnfp1, hfp⟩ := far_point Kv K1 K2 Kθ Lc Cs C4 CF c0p Cτ kt Kt Kl (kappaComb ^ (1 / 2 : ℝ)) Kη Ke1 G0 hKv hK1 hK2 hKθ
    hLc hCs hC4 hCF hc0p (by linarith) hkt0 hKt0 hKl0.le (by positivity) (by positivity) ha1.le hG00
  obtain ⟨nρ, hnρ⟩ := rho_scalar CΨ kappaComb Kl |airyZero 1| hCΨ hκ hKl0 ha1
  obtain ⟨L, hL, hcp⟩ := UpperA4Neg.cpre_upperOf Dt
  obtain ⟨C4b, hC4b, hb⟩ := e4b
  have hξ := xiStar_pos
  set Sx : ℝ := Real.sqrt (2 * π / (3 * xiStar)) with hSx
  have hSx0 : 0 ≤ Sx := Real.sqrt_nonneg _
  set Cp : ℝ := (1 + 2 * C4) * (2 * Real.sqrt (2 / (3 * xiStar)) * L) + C4 * 1 with hCp
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  set Kc : ℝ := c0p * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π) with hKc
  have hπ : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hKc0 : 0 < Kc := by rw [hKc]; positivity
  set KR' : ℝ := 3 / 2 * KR * K * Kl with hKR'
  have hKR'0 : 0 < KR' := by rw [hKR']; positivity
  set Kamp : ℝ := 2 / 3 * Kc / (Kv ^ (1 / 2 : ℝ) * KR') with hKamp
  have hKamp0 : 0 < Kamp := by
    have : 0 < Kv ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    rw [hKamp]; positivity
  set num : ℝ := Cp * C4b + 36 * Cp * C4b * Kt ^ 2 + Cs * C4b +
    (4 * π * Sx * C4) ^ 2 * 25 / (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * c0p) * (1 + Kv) ^ (1 / 2 : ℝ) + 2 * C4 +
    C4 * (1 + Kv) ^ (1 / 2 : ℝ) * (1 + 6 / (2 ^ (2 / 3 : ℝ) * kt) ^ 3) with hnum
  set CIe : ℝ := 4 * (Kt / kt) * (num / Kamp) with hCIe
  -- the n-threshold
  have hK0g := UpperA4MidGeom.K0g_pos
  obtain ⟨cd, hcd, hdn⟩ := UpperE1.exists_rpow_neg_le (p := 1 / 3) (ε := 1 / (1 + 5 / 8 * kappaComb * 50002)) (by norm_num)
    (by positivity)
  obtain ⟨cA, hcA, hA⟩ := UpperE1.exists_rpow_neg_le (p := 2 / 3) (ε := 1 / (1 + (|airyZero 1| + 1) ^ (3 / 2 : ℝ))) (by norm_num)
    (by positivity)
  obtain ⟨hnρ1, hρ⟩ := hnρ
  refine ⟨max (max (max nfp (nT : ℝ)) (max n1 nρ)) (max (max cd cA) (max 2 (4 * UpperA4MidGeom.K0g))), max CIfp CIe, ?_⟩
  intro P hP hCI hn C7 C' hC7 hC' D hD
  subst hP
  simp only [max_le_iff] at hn
  obtain ⟨⟨⟨hnfp, hnT⟩, hn1, hnρ'⟩, ⟨hncd, hncA⟩, hn2', hnK⟩ := hn
  have hCIfp : CIfp ≤ P.CI := le_trans (le_max_left _ _) hCI
  have hCIe : CIe ≤ P.CI := le_trans (le_max_right _ _) hCI
  have hν0 := P.ν0_pos
  obtain ⟨c0fp, hc0fp, hfpc⟩ := hfp (P.n0 : ℝ) C7 C' P.ν0 (3 * D) P.CI (by positivity) hC7 hC' hν0 (by positivity) hCIfp
  obtain ⟨c0ρ, hc0ρ, hρ_⟩ := hρ D hD
  set tε : ℝ := min (min (e0p / (C4 * (3 * P.Kδ + 1) + 1)) (1 / (4 * C4))) (1 / (6 * Kt + 1)) with htε
  have htε0 : 0 < tε := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨ct, hct, htt⟩ := t_small htε0
  obtain ⟨c1s, hc1s, hs⟩ := UpperE1.chi1Of_spec Dt.toOuterTipDatum P.toCutoffParams
  refine ⟨max (max (max c0fp c0ρ) (max c1 c1s)) (max (max ct ((8 * P.Kδ) ^ 2 + 1)) (max (300 * D + 1) 3)), ?_⟩
  intro c hc d hd h4 h7 hF hT x n hx1 hx2 hn0 hnN h4n hcell
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcfp, hcρ⟩, hcg, hcs⟩, ⟨hct', hcδ⟩, hcD, hc3⟩ := hc
  have hc0 : 0 < c := by linarith
  have hc1p : 1 ≤ c := by linarith
  have hdsm : |d| ≤ 1 / 100 := UpperA4.d_small hD hcD hd
  obtain ⟨hξ1, -⟩ := hs c hcs d hdsm
  have hxξ : xiStar < x := lt_of_lt_of_le hξ1 hx1
  have hn2 : 2 ≤ n := by have := P.two_le_n0; omega
  have hnr1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnrP : (P.n0 : ℝ) + 1 ≤ n := by exact_mod_cast hn0
  have hn0r : (0 : ℝ) ≤ P.n0 := by positivity
  have hnT' : nT ≤ n := by
    have : (nT : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hn1' : n1 ≤ (n : ℝ) := by linarith
  have hnN' : (n : ℝ) ≤ Nsplit P.toCutoffParams c := by exact_mod_cast hnN
  -- geometry
  obtain ⟨hnode, hxl, hmono, hups, hcsb, hRR, heta⟩ := hG c hcg n hn2 hnT' hnN
  obtain ⟨hχ1, hχ2, hκχ, hlow, hup, hlam⟩ := hnode
  have hxspl : UpperE1.xsplitOf Dt.toOuterTipDatum P.toCutoffParams c ≤ xiStar + r := by
    have hN2 : 2 ≤ Nsplit P.toCutoffParams c := le_trans hn2 hnN
    have hNT : nT ≤ Nsplit P.toCutoffParams c := le_trans hnT' hnN
    exact (hG c hcg _ hN2 hNT le_rfl).1.2.1
  have hxr : x ≤ xiStar + r := hx2.trans hxspl
  -- the cell
  set v : ℝ := kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x with hv
  set an : ℝ := |airyZero n| with han
  obtain ⟨hvlo, hvhi⟩ := hcellK n hn2 v hcell
  obtain ⟨hzlo, -⟩ := hz n hn2
  have hnr0 : (0 : ℝ) < n := by linarith
  have hδ1 : |v - an| ≤ 1 := by
    have h1 := UpperA4MidGeom.cell_near hn2 (by linarith) hcell
    have h2 := UpperE1.airySite1_upper hnr1
    have h3 : (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 / (1 + 5 / 8 * kappaComb * 50002) := hdn (n : ℝ) (by linarith)
    have h4 : 5 / 8 * (kappaComb * airySite1 (n : ℝ)) ≤ 5 / 8 * kappaComb * 50002 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 5 / 8 * kappaComb)]
    have h5 : 5 / 8 * kappaComb * 50002 * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 5 / 8 * kappaComb * 50002)
      have h6 : 5 / 8 * kappaComb * 50002 * (1 / (1 + 5 / 8 * kappaComb * 50002)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      linarith only [this, h6]
    linarith only [h1, h4, h5]
  have hv1 : 1 ≤ v := le_trans (Real.one_le_rpow hnr1 (by norm_num)) hvlo
  have hva : |airyZero 1| + 1 ≤ v := by
    have h3 : (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ 1 / (1 + (|airyZero 1| + 1) ^ (3 / 2 : ℝ)) := hA (n : ℝ) (by linarith)
    have hq : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ) = 1 := by rw [← Real.rpow_add hnr0]; norm_num
    have hm : 0 < (n : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hnr0 _
    have hX0 : 0 < 1 + (|airyZero 1| + 1) ^ (3 / 2 : ℝ) := by positivity
    have h4 : (n : ℝ) ^ (-(2 / 3) : ℝ) * (1 + (|airyZero 1| + 1) ^ (3 / 2 : ℝ)) ≤ 1 := by
      rw [le_div_iff₀ hX0] at h3; linarith only [h3]
    have h5 : 1 + (|airyZero 1| + 1) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hm
      nlinarith only [h4, hq]
    have h6 : |airyZero 1| + 1 ≤ (|airyZero 1| + 1) ^ (3 / 2 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ |airyZero 1| + 1 by linarith [abs_nonneg (airyZero 1)])
        (show (1 : ℝ) ≤ 3 / 2 by norm_num)
      simpa using this
    linarith only [hvlo, h5, h6]
  -- E4 clauses
  unfold E4BodyOf at h4
  obtain ⟨Cpre, B1, hCC1, hBC1, hH⟩ := h4
  have hxm : xiStar - rs ≤ x := by linarith
  have hχm : xiStar - rs ≤ UpperE1.chiTildeOf Dt.toOuterTipDatum P.toCutoffParams c (n : ℝ) := by linarith
  obtain ⟨hchis, hchic⟩ := hmono
  have hchiχ : UpperE1.chi1Of Dt.toOuterTipDatum P.toCutoffParams c d ≤ UpperE1.chiTildeOf Dt.toOuterTipDatum P.toCutoffParams c (n : ℝ) :=
    hchic d hdsm x hx1 (by linarith [hxr, hr1])
  obtain ⟨hCposx, -, hBBx, hclx, hbandx, hEtx⟩ := hH x hxm hx2
  obtain ⟨hCposχ, -, -, hclχ, hbandχ, -⟩ := hH _ hχm hchis
  have hderiv : ∀ y ∈ Icc (xiStar - rs) (UpperE1.xsplitOf Dt.toOuterTipDatum P.toCutoffParams c), |deriv Cpre y| ≤ C4 :=
    fun y hy => (hH y hy.1 hy.2).2.1
  have hδq : delta P.toCutoffParams c ≤ 1 / 4 := UpperE1.delta_le_quarter P.toCutoffParams hcδ
  have hδ0 : 0 < delta P.toCutoffParams c := by
    unfold delta
    have : 0 < c ^ (-1 : ℝ) := Real.rpow_pos_of_pos hc0 _
    have : 0 < Real.log c := Real.log_pos (by linarith)
    have := P.Kδ_pos
    positivity
  have hsm : C4 * (delta P.toCutoffParams c + c⁻¹) ≤ e0p := by
    have h1 := delta_le_rpow P.toCutoffParams hc1p
    have h2 : c ^ (-(2 / 3) : ℝ) ≤ c ^ (-(1 / 3) : ℝ) := cp_le hc1p (by norm_num)
    have h3 : c⁻¹ ≤ c ^ (-(1 / 3) : ℝ) := by rw [← Real.rpow_neg_one]; exact cp_le hc1p (by norm_num)
    have h4 : c ^ (-(1 / 3) : ℝ) ≤ tε := htt c hct'
    have h5 : tε ≤ e0p / (C4 * (3 * P.Kδ + 1) + 1) :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hK := P.Kδ_pos
    have h6 : delta P.toCutoffParams c + c⁻¹ ≤ (3 * P.Kδ + 1) * c ^ (-(1 / 3) : ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * P.Kδ), h1, h3]
    have h7 : C4 * ((3 * P.Kδ + 1) * c ^ (-(1 / 3) : ℝ)) ≤ e0p := by
      have h8 : c ^ (-(1 / 3) : ℝ) ≤ e0p / (C4 * (3 * P.Kδ + 1) + 1) := h4.trans h5
      rw [le_div_iff₀ (by positivity)] at h8
      nlinarith only [h8, he0p, hC4, hK, Real.rpow_nonneg hc0.le (-(1 / 3) : ℝ)]
    nlinarith only [mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ C4), h7]
  have hCx : c0p ≤ Cpre x := hcpl Cpre C4 _ c x hsm hxξ.le hxr (hclx hxξ.le)
  have hCn : c0p ≤ Cpre (UpperE1.chiTildeOf Dt.toOuterTipDatum P.toCutoffParams c (n : ℝ)) := hcpl Cpre C4 _ c _ hsm hχ1.le hχ2 (hclχ hχ1.le)
  have hCxu : Cpre x ≤ Cp := hcp Cpre C4 _ c x 1 hCC1 (by linarith) hδ0.le (by linarith) hc1p hxξ.le
    (by linarith [hxr, hr1]) (fun y hy => hderiv y ⟨by linarith [hy.1], hy.2.trans hx2⟩)
    ((hH xiStar (by linarith) (by linarith)).2.2.2.1 le_rfl)
  have hxI : x ∈ Icc (xiStar - rs) (UpperE1.xsplitOf Dt.toOuterTipDatum P.toCutoffParams c) := ⟨hxm, hx2⟩
  have hχI : UpperE1.chiTildeOf Dt.toOuterTipDatum P.toCutoffParams c (n : ℝ) ∈ Icc (xiStar - rs) (UpperE1.xsplitOf Dt.toOuterTipDatum P.toCutoffParams c) := ⟨hχm, hchis⟩
  have hCC : |Cpre (UpperE1.chiTildeOf Dt.toOuterTipDatum P.toCutoffParams c (n : ℝ)) - Cpre x| ≤ C4 * |x - UpperE1.chiTildeOf Dt.toOuterTipDatum P.toCutoffParams c (n : ℝ)| := by
    rw [abs_sub_comm]; exact lip_of_deriv hCC1 hderiv hxI hχI
  -- tau
  unfold ETauBodyOf at hT
  obtain ⟨hσb, hcdiff, hder2⟩ := hT
  have hc13 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hid1 : c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c = P.Kδ * (c ^ (-(2 / 3) : ℝ) * Real.log c) := by
    unfold delta
    have : c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ) = c ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    rw [← this]; ring
  have htau : ∀ y ∈ Icc (xiStar - rs) (UpperE1.xsplitOf Dt.toOuterTipDatum P.toCutoffParams c),
      kt * (c ^ (-(2 / 3) : ℝ) * Real.log c) ≤ tauReg P.toCutoffParams c (aOfX y) ∧
        tauReg P.toCutoffParams c (aOfX y) ≤ Kt * (c ^ (-(2 / 3) : ℝ) * Real.log c) := by
    intro y hy
    obtain ⟨h1, h2⟩ := hσb y hy
    unfold tauReg
    constructor
    · have e1 : c ^ (1 / 3 : ℝ) * (delta P.toCutoffParams c / Cτ) = kt * (c ^ (-(2 / 3) : ℝ) * Real.log c) := by
        rw [← mul_div_assoc, hid1, hkt]; ring
      rw [← e1]; exact mul_le_mul_of_nonneg_left h1 hc13.le
    · have e1 : c ^ (1 / 3 : ℝ) * (Cτ * delta P.toCutoffParams c) = Kt * (c ^ (-(2 / 3) : ℝ) * Real.log c) := by
        have : c ^ (1 / 3 : ℝ) * (Cτ * delta P.toCutoffParams c) = Cτ * (c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c) := by ring
        rw [this, hid1, hKt]; ring
      rw [← e1]; exact mul_le_mul_of_nonneg_left h2 hc13.le
  have hlogc : 0 < Real.log c := Real.log_pos (by linarith)
  have hτx0 : 0 < tauReg P.toCutoffParams c (aOfX x) :=
    lt_of_lt_of_le (by positivity) (htau x hxI).1
  have hτn0 : 0 < tauReg P.toCutoffParams c (aOfX (UpperE1.chiTildeOf Dt.toOuterTipDatum P.toCutoffParams c (n : ℝ))) :=
    lt_of_lt_of_le (by positivity) (htau _ hχI).1
  have hτlip : |tauReg P.toCutoffParams c (aOfX x) - tauReg P.toCutoffParams c (aOfX (UpperE1.chiTildeOf Dt.toOuterTipDatum P.toCutoffParams c (n : ℝ)))| ≤
      Cτ * (c ^ (-(2 / 3) : ℝ) * Real.log c) * |x - UpperE1.chiTildeOf Dt.toOuterTipDatum P.toCutoffParams c (n : ℝ)| := by
    have := tauReg_lip_gen P.toCutoffParams c rs (Cτ * c ^ (-(2 / 3) : ℝ) * Real.log c)
      (UpperE1.xsplitOf Dt.toOuterTipDatum P.toCutoffParams c) hcdiff
      (fun y hy => (hder2 y hy).1) hxI hχI
    exact this.trans (le_of_eq (by ring))
  -- E7
  unfold E7BodyOf E7BodyG at h7
  beta_reduce at h7
  obtain ⟨Esm, Xi, -, -, -, hid, hbd, -, -⟩ := h7
  have hE7 := (hbd x hxm hx2).2.2
  -- positive side
  set l : ℝ := lam c with hld
  have hl : l = Kl * c ^ (-(2 / 3) : ℝ) := UpperE1.lam_eq hc0
  have hl0 : 0 < l := by rw [hl]; positivity
  have hUx : (0 ≤ (UpperE8.WtipOf Dt P c d ((-v : ℝ) : ℂ)).re → (1 - C7 * (c⁻¹ + l * (1 + |UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ))) *
      PrefA4Of Dt.toOuterTipDatum P.toCutoffParams c x * (UpperE8.WtipOf Dt P c d ((-v : ℝ) : ℂ)).re ≤ OuterStrip.uProfOf Dt P c d x * Real.exp (c * Lfun x)) :=
    fun hW => e7_window_lower_sharpOf Dt hc0 (hid x hxm hx2) hE7 hW
  have hσ0 : 0 < UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x := by
    have : 0 < kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x := by linarith
    exact pos_of_mul_pos_right this hκ.le
  have hebd : C7 * (c⁻¹ + l * (1 + |UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ)) ≤
      C7 * (c ^ (-1 : ℝ) + kappaComb ^ (1 / 2 : ℝ) * l * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by
    have h1 := e7_n hnr1 hvlo
    have h2 := mul_le_mul_of_nonneg_left h1 hl0.le
    refine mul_le_mul_of_nonneg_left ?_ hC7
    rw [Real.rpow_neg_one]
    nlinarith only [h2]
  -- E8
  have hdv : |airyZero 1| + d ≤ v := by
    have := (abs_le.1 hdsm).2
    linarith only [hva, this]
  have hAmp := combAmpOf_pos Dt hδ0 (by linarith only [hδq]) hxξ
  have hAmpn := combAmpOf_pos Dt hδ0 (by linarith only [hδq]) hχ1
  -- the node objects and the buffer
  set χ : ℝ := UpperE1.chiTildeOf Dt.toOuterTipDatum P.toCutoffParams c (n : ℝ) with hχd
  set τx : ℝ := tauReg P.toCutoffParams c (aOfX x) with hτxd
  set τn : ℝ := tauReg P.toCutoffParams c (aOfX χ) with hτnd
  set Rx : ℝ := Rdel (delta P.toCutoffParams c) x with hRxd
  set Rn : ℝ := Rdel (delta P.toCutoffParams c) χ with hRnd
  set Zb : ℝ := c ^ (-(2 / 3) : ℝ) * τn * (n : ℝ) ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) +
    c ^ (-(5 / 3) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * (n : ℝ) with hZb
  set Bk : ℝ := Rn * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τn * |airyZero n|))) * (1 + P.CI * epsB c (n : ℝ) l) -
    qSubOf Dt P.toCutoffParams c χ + P.CI * Zb with hBkd
  have hcosh : OuterStrip.coshm1Of Dt P c n = Upsilon c χ n * Bk := UpperA4MidBk.coshm1Of_far_eq Dt P c n hn0 hnN
  have hWfun : 0 ≤ Upsilon c χ n * Bk →
      (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
        1 / 2 * AbaseWtip d v * (Upsilon c χ n * Bk)) * (1 - cellRelErr CF C' P c n v) ≤
      (UpperE8.WtipOf Dt P c d ((-v : ℝ) : ℂ)).re := by
    intro h
    have h' : 0 ≤ OuterStrip.coshm1Of Dt P c n := by rw [hcosh]; exact h
    have := hF n hn0 hnN v hcell hdv h'
    rw [hcosh] at this; exact this
  -- the bridge
  obtain ⟨hη1, hη2, he1a, he1b, he2a, he2b⟩ := hρ_ c (by linarith) (n : ℝ) (by linarith) v an d |v - an| (UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x) l
    hl rfl hvlo hzlo hva rfl hδ1 hd
  have hv0 : 0 < v := by linarith
  have hηeq : |UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x - langerTau x / lam c| ≤ (CΨ / (c * l * UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x)) *
      UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x := by
    have h := heta x hxξ
    have e : CΨ / (c * l * UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x) * UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x = CΨ / (c * l) := by
      field_simp
    rw [e]; exact h
  have hbr := bridge_mid_lowerOf Dt P.toCutoffParams hc0 hxξ hn2 hδ0 (by linarith only [hδq]) hσ0 hηeq hη2 (by linarith [hva]) he1b he2b
  -- ranges
  have hRx := hRR x hxξ (by linarith [hxr, hr1])
  have hRn := hRR χ hχ1 (by linarith [hχ2, hr1])
  obtain ⟨hdx, u, hu0, hu3, hu2, hRu1, hRu2⟩ := hxl x hxξ.le hxr hδ1
  obtain ⟨hUpx0, -, hUps0, hUpr⟩ := hups x hxξ.le hxr
  obtain ⟨hcsl, hCsx, hCsn⟩ := hcsb x hxξ hxr
  have hbx := hbandx hx1
  have hbn := hbandχ hchiχ
  rw [hκχ] at hbn
  have hqx := csubOf_term_eq Dt P.toCutoffParams c (x := x) hAmp
  have hqn := csubOf_term_eq Dt P.toCutoffParams c (x := χ) hAmpn
  rw [hκχ] at hqn
  have hexp1 : ∀ w : ℝ, 0 ≤ w → Real.exp (-w) ≤ 1 := fun w hw => Real.exp_le_one_iff.2 (by linarith)
  have hτ1 : τx < 1 := by
    have h1 := (htau x hxI).2
    have h2 := tau_small hc1p
    have h4 : c ^ (-(1 / 3) : ℝ) ≤ tε := htt c hct'
    have h5 : tε ≤ 1 / (6 * Kt + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h5
    have h6 : 0 ≤ c ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
    nlinarith only [mul_le_mul_of_nonneg_left h2 hKt0, h1, mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 6 * Kt + 1), h5, hKt0, h6]
  set amp : ℝ := combAmpOf Dt.toOuterStripDatum (delta P.toCutoffParams c) x with hampd
  set ann : ℝ := combAmpOf Dt.toOuterStripDatum (delta P.toCutoffParams c) χ with hannd
  -- the n-side order facts
  have hnc : (n : ℝ) ≤ c := by
    have h1 : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    nlinarith only [hnN', h1, mul_nonneg (sub_nonneg.2 hν1) hc0.le]
  have hν : P.ν0 * c ≤ 8 * (|(n : ℝ) - (Nsplit P.toCutoffParams c : ℝ)| + 1) := by
    have h1 : P.ν0 * c < (Nsplit P.toCutoffParams c : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : 4 * (n : ℝ) ≤ 3 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast h4n
    have h3 : |(n : ℝ) - (Nsplit P.toCutoffParams c : ℝ)| = (Nsplit P.toCutoffParams c : ℝ) - n := by
      rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [h3]; nlinarith only [h1, h2]
  have hL1 : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).2 (by have := Real.exp_one_lt_d9; linarith)
  have hb1 : 1 ≤ c ^ (1 / 3 : ℝ) := Real.one_le_rpow hc1p (by norm_num)
  have hlsq : Real.log c ^ 2 ≤ 36 * c ^ (1 / 3 : ℝ) := by
    have h := log_sq_le hb1
    have e : (c ^ (1 / 3 : ℝ)) ^ 3 = c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rwa [e] at h
  have hKtp : 0 < Kt := by rw [hKt]; exact mul_pos (by linarith) hKδ
  have hktKt : kt ≤ Kt := by
    rw [hkt, hKt, div_le_iff₀ (by linarith)]
    nlinarith only [mul_nonneg hKδ.le (mul_nonneg (sub_nonneg.2 hCτ) (sub_nonneg.2 hCτ)), mul_nonneg hKδ.le (sub_nonneg.2 hCτ)]
  have hrat : 1 ≤ Kt / kt := (one_le_div hkt0).2 hktKt
  -- the amplitude lower bound
  have hεc : C4 * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * v⁻¹) ≤ 1 / 2 := by
    have h1 : c ^ (-(1 / 3) : ℝ) ≤ tε := htt c hct'
    have h2 : tε ≤ 1 / (4 * C4) := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : c⁻¹ ≤ c ^ (-(1 / 3) : ℝ) := by rw [← Real.rpow_neg_one]; exact cp_le hc1p (by norm_num)
    have h4 : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1
    have h5 : c ^ (-(1 / 3) : ℝ) * v⁻¹ ≤ c ^ (-(1 / 3) : ℝ) := by
      nlinarith only [h4, Real.rpow_nonneg hc0.le (-(1 / 3) : ℝ)]
    rw [le_div_iff₀ (by linarith)] at h2
    nlinarith only [h1, h2, h3, h5, hC4]
  have hΦlow : Kc * (c ^ (1 / 3 : ℝ) * v ^ (-(1 / 2) : ℝ)) ≤
      Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ)) := by
    have h1 : 0 < c ^ (1 / 3 : ℝ) * v ^ (-(1 / 2) : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π) := by
      have := Real.rpow_pos_of_pos hv0 (-(1 / 2) : ℝ); positivity
    have : Kc * (c ^ (1 / 3 : ℝ) * v ^ (-(1 / 2) : ℝ)) =
        c0p * (c ^ (1 / 3 : ℝ) * v ^ (-(1 / 2) : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π)) := by rw [hKc]; ring
    rw [this]
    have h2 := mul_le_mul_of_nonneg_right hCx h1.le
    nlinarith only [h2]
  have hRxle : Rx ≤ KR' * (c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) := by
    have hu' : Real.exp u ≤ 3 / 2 := by
      have h1 := Real.add_one_le_exp (-u)
      have h2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
      nlinarith only [h1, h2, Real.exp_pos u, hu3]
    have h1 : Rx ≤ 3 / 2 * Rn := by nlinarith only [hRu1, hu', hRn.1]
    have h2 : Rn ≤ KR * (K * (l * (n : ℝ) ^ (2 / 3 : ℝ))) :=
      hRn.2.trans (mul_le_mul_of_nonneg_left (by linarith [hup]) hKR.le)
    rw [hl] at h2
    have h3 : c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) ≥ 0 := by positivity
    have e : KR' * (c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) =
        3 / 2 * (KR * (K * (Kl * c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)))) := by rw [hKR']; ring
    rw [e]; nlinarith only [h1, h2]
  have hampl : Kamp * (c / (n : ℝ)) ≤ amp := by
    have hΦup : Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ)) ≤
        (1 + C4 * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * v⁻¹)) * (amp * Rx) := by
      have := (abs_le.1 hbx).2; nlinarith only [this]
    exact amp_lower hc0 hnr0 hεc (by positivity) hΦup hΦlow hvhi hv0 (by linarith) hRxle hRx.1 hKR'0 hKc0
  -- the remainder
  have hCIe' : num / Kamp ≤ (P.CI * kt / Kt) / 4 := by
    have h1 : 4 * (Kt / kt) * (num / Kamp) ≤ P.CI := hCIe
    have h2 : num / Kamp = (4 * (Kt / kt) * (num / Kamp)) * (kt / (4 * Kt)) := by field_simp
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ kt / (4 * Kt))
    calc _ ≤ P.CI * (kt / (4 * Kt)) := h3
      _ = _ := by field_simp
  have hτxb := (htau x hxI).2
  have hτxa := (htau x hxI).1
  have hτnb := (htau χ hχI).1
  have hCx0 : 0 ≤ Cpre x := (lt_of_lt_of_le hc0p hCx).le
  have hErem := erem_far (Cs := Cs) (CB := C4) (CE := C4) (C4 := C4b) (c0 := c0p) (S := Sx) (Cp := Cp) (Cpre := Cpre x)
    (c := c) (v := v) (τ := τx) (nr := (n : ℝ)) (Kv := Kv) (kt := kt) (Kt := Kt) (Kamp := Kamp)
    (CI := P.CI * kt / Kt) (amp := amp) hc1p hnr1 hnc hL1 hlsq hvlo hvhi (by linarith) hτxa hτxb hkt0 hKt0 hampl hKamp0 hCx0
    hCxu hCp0 hC4b.le hCs (by linarith) hSx0 (by linarith) hc0p hCIe'
  have hZle : P.CI * kt / Kt * (c ^ (-(2 / 3) : ℝ) * τx * (n : ℝ) ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) +
        c ^ (-(5 / 3) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * (n : ℝ)) ≤ P.CI * Zb := by
    have h1 : τx ≤ Kt / kt * τn := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hkt0]
      nlinarith only [mul_le_mul_of_nonneg_right hτxb hkt0.le, mul_le_mul_of_nonneg_left hτnb hKt0, hKt0, hkt0]
    have hP0 : 0 ≤ c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ) := by positivity
    have hT2 : 0 ≤ c ^ (-(4 / 3) : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have hT3 : 0 ≤ c ^ (-(5 / 3) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have hT4 : 0 ≤ c ^ (-2 : ℝ) * (n : ℝ) := by positivity
    have hX : c ^ (-(2 / 3) : ℝ) * τx * (n : ℝ) ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) +
        c ^ (-(5 / 3) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * (n : ℝ) ≤ Kt / kt * Zb := by
      rw [hZb]
      nlinarith only [mul_le_mul_of_nonneg_left h1 hP0, mul_le_mul_of_nonneg_left hrat hT2, mul_le_mul_of_nonneg_left hrat hT3,
        mul_le_mul_of_nonneg_left hrat hT4, hrat, hT2, hT3, hT4]
    have hcoef : 0 ≤ P.CI * kt / Kt := by
      have : 0 ≤ P.CI := le_trans (by positivity) hCIe
      positivity
    calc _ ≤ P.CI * kt / Kt * (Kt / kt * Zb) := mul_le_mul_of_nonneg_left hX hcoef
      _ = P.CI * Zb := by field_simp
  have hEremZ : Erem Cs C4 C4 C4b c0p Sx (Cpre x) c v τx ≤ amp * (P.CI * Zb / 4) := by
    refine hErem.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [hZle]) hAmp.le
  -- the negative side
  have hτ1' : τx < 1 := hτ1
  obtain ⟨hI3, hJ3⟩ : _ := And.intro (hb τx hτx0 hτ1).2.2.1 (hb τx hτx0 hτ1).2.2.2.1
  have hEt1 := hEtx.1 (by linarith)
  have hB1 : |B1 (aOfX x)| ≤ C4 * c ^ (-(2 / 3) : ℝ) := by
    have := abs_nonneg (deriv B1 (aOfX x)); linarith only [hBBx, this]
  have hSxle : Real.sqrt (2 * π / (3 * x)) ≤ Sx := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hneg := neg_side (Cs := Cs) (CB := C4) (CE := C4) (C4 := C4b) (c0 := c0p) (S := Sx) hC4b.le hc0p hSx0 c v τx x
    (-OuterStrip.hhatProfOf Dt P c d x * Real.exp (c * Lfun x)) (Cpre x) (Dt.CsubUp x) (B1 (aOfX x))
    (-OuterStrip.hhatProfOf Dt P c d x * Real.exp (c * Lfun x) - Cpre x * c ^ (1 / 3 : ℝ) * Ihalf (-v) τx -
      Dt.CsubUp x * c ^ (-(1 / 3) : ℝ) * J32 v τx -
      4 * π * Real.sqrt (2 * π / (3 * x)) * B1 (aOfX x) * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0))
    amp Rx (C4 * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * v⁻¹)) (qSubOf Dt P.toCutoffParams c x) hc1p hv1 hτx0 hτ1 hSxle hCx hCsx hB1
    hEt1 (hI3 v hv1) (hJ3 v hv1) (by ring) hbx hqx
  -- scalar identities
  have h23 : (2 : ℝ) ^ (2 / 3 : ℝ) = 2 * 2 ^ (-(1 / 3) : ℝ) := by
    have : (2 : ℝ) ^ (2 / 3 : ℝ) = 2 ^ (1 : ℝ) * 2 ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    rw [this, Real.rpow_one]
  have hπ32 : π ^ (3 / 2 : ℝ) = π * Real.sqrt π := by
    have : π ^ (3 / 2 : ℝ) = π ^ (1 : ℝ) * π ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add Real.pi_pos]; norm_num
    rw [this, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hvm : v ^ (-(1 / 2) : ℝ) = (Real.sqrt v)⁻¹ := by
    rw [Real.rpow_neg hv0.le, ← Real.sqrt_eq_rpow]
  have hGt : G0 * (Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ))) *
      (n : ℝ) ^ (2 / 3 : ℝ) * (|v - an|) ^ 2 ≤
      1 / 4 * (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ)) * Cpre x * c ^ (1 / 3 : ℝ) * airyAi (-v) ^ 2 := by
    have h1 := hair (n) hn1' v hcell
    have hgA : 0 ≤ 1 / 4 * (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ)) * Cpre x * c ^ (1 / 3 : ℝ) := by
      have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 / 3 : ℝ)
      have := Real.rpow_nonneg Real.pi_pos.le (3 / 2 : ℝ)
      have := Real.rpow_nonneg hc0.le (1 / 3 : ℝ)
      positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hgA
    have e : G0 * (Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ))) *
        (n : ℝ) ^ (2 / 3 : ℝ) * (|v - an|) ^ 2 =
        1 / 4 * (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ)) * Cpre x * c ^ (1 / 3 : ℝ) *
          (g * (n : ℝ) ^ (2 / 3 : ℝ) * (v - an) ^ 2 / Real.sqrt v) := by
      rw [hG0, hvm, h23, hπ32, sq_abs]; field_simp; ring
    rw [e]; exact h2
  have hGtpos : 0 < G0 * (Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ))) *
      (n : ℝ) ^ (2 / 3 : ℝ) := by
    have : 0 < Cpre x := lt_of_lt_of_le hc0p hCx
    have := Real.rpow_pos_of_pos hv0 (-(1 / 2) : ℝ)
    positivity
  have hρnn : 0 ≤ 3 / 2 * (CΨ / (c * l * UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x)) + |airyZero 1| * |v - an| / (an * (v - |airyZero 1|)) +
      |d| / (v - |airyZero 1|) := by
    have : 0 < v - |airyZero 1| := by linarith
    have : 0 < an := by linarith [hzlo, Real.rpow_pos_of_pos hnr0 (2 / 3 : ℝ)]
    positivity
  have han0 : 0 < an := by linarith [hzlo, Real.rpow_pos_of_pos hnr0 (2 / 3 : ℝ)]
  have hmid17 : 0 ≤ cellRelErr CF C' P c n v := by
    unfold cellRelErr
    have h1 : 0 < (n : ℝ) - P.n0 := by linarith
    have h2 : 0 < |(n : ℝ) - (Nsplit P.toCutoffParams c : ℝ)| + 1 := by positivity
    have := hl0
    have := Real.log_pos (by linarith : (1 : ℝ) < c)
    positivity
  have hAiT : 0 ≤ airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) := by
    have : 0 ≤ v - |airyZero 1| - d := by linarith only [hdv]
    positivity
  have hAb : 0 ≤ AbaseWtip d v := by
    unfold AbaseWtip
    have : 0 ≤ v - |airyZero 1| - d := by linarith only [hdv]
    have := Real.rpow_nonneg hv0.le (-(1 / 2) : ℝ)
    positivity
  have herr : cellRelErr CF C' P c n v ≤ CF * ((n : ℝ) ^ (-2 : ℝ) + l * (n : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c +
      l * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + |v - an| * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
      C' * (c ^ (-1 : ℝ) * Real.log c / (|(n : ℝ) - (Nsplit P.toCutoffParams c : ℝ)| + 1)) := by
    unfold cellRelErr; simp only [Real.rpow_neg_one]; exact le_of_eq rfl
  have hρbd : 3 / 2 * (CΨ / (c * l * UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x)) + |airyZero 1| * |v - an| / (an * (v - |airyZero 1|)) +
      |d| / (v - |airyZero 1|) ≤
      3 / 2 * (Kη * (c ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ))) + Ke1 * (|v - an| * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
        3 * D * c ^ (-1 : ℝ) := by
    rw [hKη, hKe1]; linarith only [hη1, he1a, he2a]
  have hbr' := hbr
  rw [← hv, ← han] at hbr'
  have hρbr : 2 * amp * (1 - (3 / 2 * (CΨ / (c * l * UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x)) +
      |airyZero 1| * |v - an| / (an * (v - |airyZero 1|)) + |d| / (v - |airyZero 1|))) ≤
      PrefA4Of Dt.toOuterTipDatum P.toCutoffParams c x * AbaseWtip d v * Upsilon c x n := by
    refine le_trans (le_of_eq (by ring)) hbr'
  have hrn0 : 0 ≤ Rn * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τn * an))) :=
    mul_nonneg hRn.1.le (sub_nonneg.2 (hexp1 _ (by have := hτn0; positivity)))
  have hZ0 : 0 ≤ Zb := by rw [hZb]; have := hτn0; positivity
  have hfin := hfpc c hcfp (n : ℝ) (by linarith) (Nf := (Nsplit P.toCutoffParams c : ℝ))
    (U := OuterStrip.uProfOf Dt P c d x * Real.exp (c * Lfun x)) (H := -OuterStrip.hhatProfOf Dt P c d x * Real.exp (c * Lfun x))
    (Ps := PrefA4Of Dt.toOuterTipDatum P.toCutoffParams c x) (ReW := (UpperE8.WtipOf Dt P c d ((-v : ℝ) : ℂ)).re)
    (e := C7 * (c⁻¹ + l * (1 + |UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ)))
    (err := cellRelErr CF C' P c n v)
    (ρ := 3 / 2 * (CΨ / (c * l * UpperE1.sigmaHatOf Dt.toOuterTipDatum P.toCutoffParams c x)) + |airyZero 1| * |v - an| / (an * (v - |airyZero 1|)) +
      |d| / (v - |airyZero 1|))
    (AiT := airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2)) (Abase := AbaseWtip d v)
    (Ups := Upsilon c χ n) (Upx := Upsilon c x n) (amp := amp) (ann := ann) (Rx := Rx) (Rn := Rn) (τx := τx) (τn := τn)
    (Cx := Cpre x) (Cn := Cpre χ) (Csx := Dt.CsubUp x) (Csn := Dt.CsubUp χ) (rn := Rn * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τn * an))))
    (qx := qSubOf Dt P.toCutoffParams c x) (qn := qSubOf Dt P.toCutoffParams c χ)
    (Nx := qSubOf Dt P.toCutoffParams c x * amp) (Nn := qSubOf Dt P.toCutoffParams c χ * ann)
    (v := v) (an := an) (δ := |v - an|) (dxn := |x - χ|) (u := u) (l := l) (Z := Zb) (Ai2 := airyAi (-v) ^ 2)
    (gA := 1 / 4 * (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ)) * Cpre x * c ^ (1 / 3 : ℝ))
    (Gt := G0 * (Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ))) * (n : ℝ) ^ (2 / 3 : ℝ))
    (Bk := Bk) (P1 := (1 + C4 * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * v⁻¹)) * (Rx * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τx * v)))))
    (Erem := Erem Cs C4 C4 C4b c0p Sx (Cpre x) c v τx)
    (Φ := Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ)))
    hnc hnrP hν hvlo hvhi hzlo rfl hδ1 (abs_nonneg _) hdx hu0 hu3 hu2 hl
    (PrefA4Of_nonneg Dt.toOuterTipDatum _ hc0 x)
    (by have := hl0; positivity) hmid17 hρnn hAiT hAb hUps0.le hUpx0 hUx hWfun hρbr hebd herr hρbd hUpr hτx0 hAmp hAmpn hRx.1 hRn.1 hRu1 hRu2
    hτnb (htau χ hχI).2 hτlip hCx hCn hCC hcsl hCsn hbx hbn rfl rfl hqx hqn rfl hrn0 hZ0 rfl rfl rfl hGtpos hGt hEremZ hneg rfl
  have hfin' : OuterStrip.hhatProfOf Dt P c d x * Real.exp (c * Lfun x) ≤ OuterStrip.uProfOf Dt P c d x * Real.exp (c * Lfun x) := by linarith only [hfin]
  exact le_of_mul_le_mul_right hfin' (Real.exp_pos _)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarCellOf.far_cellOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms far_cellOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarCellOf
