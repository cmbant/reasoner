module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidX
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidLin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidMono
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearBk
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidEta
public import FormalResearch.ModularBootstrap.FiveTerm.UpperB0Limit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeSaddleData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4SaddleLowerOf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidWin

/-!
# FIVE-U assembly A4, Mid cells: the `P_0`-level geometry over the datum `D`

`MidGeoConclOf Dt P0 r` and `CpreLowerAtOf Dt r c0 e0` are the datum statements
(`chiTildeOf`, `sigmaHatOf`, `chi1Of`, `xsplitOf`, `Dt.CsubUp`, `Dt.B0ev`), and `mid_geo_allOf Dt` is the geometry lemma over `Dt`
(the datum lemmas `mid_geoOf`, `x_linOf`, `node_memOf`, `eta_absOf`, `csub_lipOf`, `window_constOf`, `cpre_lowerOf`; the
datum-free `ups_le_two`, `theta_bound`, `Rdel_upper` are reused). Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGeoOf

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped UpperA4MidLin
  UpperA4MidMono UpperA4MidNearBk UpperA4MidData UpperA4MidEta
open FormalResearch.ModularBootstrap.FiveTerm

def MidGeoConclOf (Dt : UpperDatum) (P0 : CutoffParams) (r : ℝ) : Prop :=
    ∃ K1 K2 Kθ Lc Cs KR CΨ k K : ℝ, ∃ nT : ℕ, ∃ c1 : ℝ, 1 ≤ c1 ∧ 0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ Kθ ∧ 0 ≤ Lc ∧ 0 ≤ Cs ∧ 0 < KR ∧
      0 < CΨ ∧ 0 < k ∧ 0 < K ∧
      ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, 2 ≤ n → nT ≤ n → n ≤ Nsplit P0 c →
        (xiStar < UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ) ∧ UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ) ≤ xiStar + r ∧
          kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c (UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ)) = |airyZero n| ∧
          k * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ) - xiStar ∧
          UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ) - xiStar ≤ K * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) ∧
          lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (P0.ν0 / kTip) ^ (2 / 3 : ℝ)) ∧
        (∀ x : ℝ, xiStar ≤ x → x ≤ xiStar + r → abs (kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x - |airyZero n|) ≤ 1 →
          |x - UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ)| ≤ K1 * (abs (kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) ∧
          ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 / 3 ∧
            u ≤ K2 * (abs (kappaComb * UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c x - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) ∧
            Rdel (delta P0 c) x ≤ Rdel (delta P0 c) (UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ)) * Real.exp u ∧
            Rdel (delta P0 c) (UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ)) ≤ Rdel (delta P0 c) x * Real.exp u) ∧
        (UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ) ≤ UpperE1.xsplitOf Dt.toOuterTipDatum P0 c ∧ ∀ d : ℝ, |d| ≤ 1 / 100 → ∀ x : ℝ, UpperE1.chi1Of Dt.toOuterTipDatum P0 c d ≤ x →
          x ≤ xiStar + 1 → UpperE1.chi1Of Dt.toOuterTipDatum P0 c d ≤ UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ)) ∧
        (∀ x : ℝ, xiStar ≤ x → x ≤ xiStar + r → 0 < Upsilon c x n ∧ Upsilon c x n ≤ 2 ∧
          0 < Upsilon c (UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ)) n ∧
          |Upsilon c (UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ)) n / Upsilon c x n - 1| ≤ Kθ * |x - UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ)|) ∧
        (∀ x : ℝ, xiStar < x → x ≤ xiStar + r →
          |Dt.CsubUp x - Dt.CsubUp (UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ))| ≤ Lc * |x - UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ)| ∧ |Dt.CsubUp x| ≤ Cs ∧
          |Dt.CsubUp (UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ))| ≤ Cs) ∧
        (∀ y : ℝ, xiStar < y → y ≤ xiStar + 1 → 0 < Rdel (delta P0 c) y ∧ Rdel (delta P0 c) y ≤ KR * (y - xiStar)) ∧
        (∀ y : ℝ, xiStar < y → |UpperE1.sigmaHatOf Dt.toOuterTipDatum P0 c y - langerTau y / lam c| ≤ CΨ / (c * lam c))


def CpreLowerAtOf (Dt : UpperDatum) (r c0 e0 : ℝ) : Prop :=
  ∀ (Cpre : ℝ → ℝ) (C δ c x : ℝ), C * (δ + c⁻¹) ≤ e0 → xiStar ≤ x → x ≤ xiStar + r →
      |Cpre x - 2 * Real.sqrt (2 / (3 * x)) * (Dt.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
        C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * x)) * |(Dt.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|) →
      c0 ≤ Cpre x



theorem mid_geo_allOf (Dt : UpperDatum) : ∃ cap r c0p e0p : ℝ, 0 < cap ∧ 0 < r ∧ r ≤ 1 ∧ 0 < c0p ∧ 0 < e0p ∧ CpreLowerAtOf Dt r c0p e0p ∧
    ∀ P0 : CutoffParams, P0.ν0 ≤ cap → MidGeoConclOf Dt P0 r := by
  obtain ⟨ru, hru, cu, hcu, hups⟩ : ∃ r : ℝ, 0 < r ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ,
      x ∈ Icc xiStar (xiStar + r) → ∀ k : ℕ, 2 ≤ k → 0 < Upsilon c x k ∧ Upsilon c x k ≤ 2 := ups_le_two
  obtain ⟨rt, Kθ, hrt, hKθ, ct, hct, htheta⟩ := theta_bound
  obtain ⟨r0, Lc, hr0, hLc, hlip⟩ := csub_lipOf Dt
  obtain ⟨rW, δ0, Cσ, Cs, hrW, hrW1, hδ0, hCσ, hCs, hwin⟩ := UpperE1.window_constOf Dt
  obtain ⟨KR, hKR, hRup⟩ := Rdel_upper
  obtain ⟨X, e0p, c0p, hX, he0p, hc0p, hcpl⟩ := cpre_lowerOf Dt
  have hkT := kTip_pos
  set r : ℝ := min (min (min (min 1 ru) (min rt r0)) (rW / 2)) X with hr
  have hr0' : 0 < r := lt_min (lt_min (lt_min (lt_min one_pos hru) (lt_min hrt hr0)) (by linarith)) hX
  have hr1 : r ≤ 1 := ((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hrru : r ≤ ru := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hrrt : r ≤ rt := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrr0 : r ≤ r0 := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hrrW : r ≤ rW / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hrrX : r ≤ X := min_le_right _ _
  refine ⟨min (kTip / 10) (kTip * (r / 4) ^ (3 / 2 : ℝ)), r, c0p, e0p, lt_min (by positivity) (by positivity), hr0', hr1, hc0p, he0p,
    fun Cpre C δ c x h1 h2 h3 h4 => hcpl Cpre C δ c x h1 h2 (h3.trans (by linarith)) h4, ?_⟩
  intro P0 hν
  have hν1 : P0.ν0 ≤ kTip / 10 := hν.trans (min_le_left _ _)
  have hν2 : 4 * (P0.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ r := by
    have h1 : P0.ν0 / kTip ≤ (r / 4) ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hkT]; have := hν.trans (min_le_right _ _); linarith
    have h2 : (P0.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ r / 4 := by
      calc (P0.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ ((r / 4) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow (by have := P0.ν0_pos; positivity) h1 (by norm_num)
        _ = r / 4 := by rw [← Real.rpow_mul (by positivity)]; norm_num
    linarith
  obtain ⟨cg, hcg, k, K, hk, hK, hgeo⟩ := mid_geoOf Dt.toOuterTipDatum P0 hν1 hν2
  obtain ⟨cx, hcx, K1, K2, T, hK1, hK2, hxl⟩ := x_linOf Dt.toOuterTipDatum P0 hν1 hν2 hr1
  obtain ⟨cm, hcm, hnm⟩ := node_memOf Dt.toOuterTipDatum P0 hν1 hν2 hr1
  obtain ⟨CΨ, hCΨ, ce, hce, heta⟩ := eta_absOf Dt.toOuterTipDatum P0
  have hδ4 := P0.Kδ_pos
  unfold MidGeoConclOf
  refine ⟨K1, K2, Kθ, Lc, Cs, KR, CΨ, k, K, ⌈(max T 0) ^ (3 / 2 : ℝ)⌉₊,
    max (max (max cu ct) (max cg cx)) (max (max cm ce) ((8 * P0.Kδ) ^ 2 + 1)), ?_, hK1, hK2, hKθ, hLc, hCs.le, hKR, hCΨ, hk, hK, ?_⟩
  · exact le_trans hcu ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  intro c hc n hn2 hnT hnN
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hc1, hc2⟩, hc3, hc4⟩, ⟨hc5, hc6⟩, hc7⟩ := hc
  have hc0 : 0 < c := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hTn : T ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : (max T 0) ^ (3 / 2 : ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnT)
    have h2 : max T 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      calc max T 0 = ((max T 0) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_mul (le_max_right _ _)]; norm_num
        _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    exact (le_max_left _ _).trans h2
  have hgeo' := hgeo c hc3 n hn2 hnN
  have hδq : delta P0 c ≤ 1 / 4 := UpperE1.delta_le_quarter P0 hc7
  have hc1' : 1 < c := by have := pow_pos (by positivity : 0 < 8 * P0.Kδ) 2; linarith
  have hlog : 0 < Real.log c := Real.log_pos hc1'
  have hδpos : 0 < delta P0 c := by
    unfold delta
    have : 0 < c ^ (-1 : ℝ) := Real.rpow_pos_of_pos hc0 _
    positivity
  refine ⟨hgeo', fun x hx hxr hd => hxl c hc4 n hn2 hnN x hx hxr hTn hd, hnm c hc5 n hn2 hnN, ?_, ?_, ?_, ?_⟩
  · intro x hx hxr
    have hxm : x ∈ Icc xiStar (xiStar + ru) := ⟨hx, by linarith⟩
    obtain ⟨hu1, hu2⟩ := hups c hc1 x hxm n hn2
    have hnode := hgeo'
    obtain ⟨g1, g2, -⟩ := hnode
    have hxn : UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ) ∈ Icc xiStar (xiStar + ru) := ⟨g1.le, by linarith [g1]⟩
    exact ⟨hu1, hu2, (hups c hc1 _ hxn n hn2).1, htheta c hc2 x _ ⟨hx, by linarith⟩ ⟨g1.le, by linarith⟩ n hn2⟩
  · intro x hx hxr
    obtain ⟨g1, g2, -⟩ := hgeo'
    have hxm : x ∈ Icc (xiStar - r0) (xiStar + r0) := ⟨by linarith, by linarith⟩
    have hxn : UpperE1.chiTildeOf Dt.toOuterTipDatum P0 c (n : ℝ) ∈ Icc (xiStar - r0) (xiStar + r0) := ⟨by linarith, by linarith⟩
    exact ⟨hlip x _ hxm hxn, (hwin x hx (by linarith)).2.1, (hwin _ g1 (by linarith)).2.1⟩
  · intro y hy hy1
    exact ⟨(UpperE1.Rdel_facts hy hδpos hδq).1, hRup _ y hδpos hδq hy hy1⟩
  · intro y hy
    exact heta c hc6 y hy

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGeoOf.mid_geo_allOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_geo_allOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGeoOf
