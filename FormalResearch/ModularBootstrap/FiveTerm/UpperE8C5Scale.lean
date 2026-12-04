module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Ext
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl7
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1SSize
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tilde

/-!
# FIVE-U package E8, part 35: the scale function of the comb sum of clause (iii) (step C5.2)

`scale_site`: for `ν_0 ≤ k_tip/16` there are `C_0, c_1` (depending only on the cutoff parameters) such that for `c ≥ c_1` a global
`ScaleHyp` function `t` (the hypothesis of `pair_drift`) interpolates the site curve:
`t k = -u_k` for every site `1 ≤ k ≤ 2 N_split` (the Airy zeros `|a_k|` for `k ≤ N_split`, the tapered sites `κ σ̂(χ̃_k)` for
`N_split < k ≤ 2 N_split`) and `t a = κ σ̂(χ̃_a)` for real `1 ≤ a ≤ 2 N_split`.

Proof: `κ σ̂(χ̃_a) = (κ/λ) S(a)` for `a ≤ 2N` (`tilde_derivs`: `τ̂(χ̃_a) = S(a)`), the jets of `S = R + θ G` are `Ch_S`
with the bounds `S_sizes` on `[1, k_tip c/4]`, and `scaleHyp_extend` (`UpperE8C5Ext`) makes it global (`2N ≤ k_tip c/8`).

Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1 FormalResearch.Special

/-- **The scale of the comb sum over `D : OuterTipDatum` is a `ScaleHyp` function.** -/
theorem scale_siteOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 16) :
    ∃ C0 c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∃ t t1 t2 t3 : ℝ → ℝ, ScaleHyp t t1 t2 t3 C0 ∧
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) → t a = kappaComb * sigmaHatOf D P c (chiTildeOf D P c a)) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P c → t k = -uSiteOf D P c k := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, ht⟩ := tilde_derivsOf D P (by linarith [kTip_pos])
  obtain ⟨L, Cc, hL, hCc, c1s, hc1s, hS⟩ := S_sizesOf D P hB hKw
  obtain ⟨c1c, hc1c, hCh⟩ := Ch_SOf D P
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  obtain ⟨K1, hK1, hext⟩ := scaleHyp_extend
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨extC K1 Cc, max (max (max c1t c1s) (max c1c c1x)) (max (2 / P.ν0) (8 / kTip)), ?_, fun c hc => ?_⟩
  · exact le_trans hc1t (le_trans ((le_max_left _ _).trans (le_max_left _ _)) (le_max_left _ _))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hct, hcs⟩, hcc, hcx⟩, hcN, hck⟩ := hc
  have hc0 : 0 < c := by linarith [hc1t]
  have hlam := lam_pos' hc0
  have hkap : 0 < kappaComb := by unfold kappaComb; positivity
  obtain ⟨t1, t2, t3, hchain, hwin, hv⟩ := ht c hct
  set A : ℝ := kTip / 4 * c with hA
  have hA2 : 2 ≤ A := by
    rw [hA]; have := (div_le_iff₀ hk).mp hck; nlinarith only [this, hk, hc0]
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have h2N : 2 * (Nsplit P c : ℝ) ≤ A / 2 := by
    rw [hA]; nlinarith only [hNle, hν, hc0, hk]
  set μ : ℝ := kappaComb / lam c with hμ
  have hμ0 : 0 < μ := by positivity
  have hxs : ∀ a : ℝ, 1 ≤ a → a ≤ A → xiStar < chiShOf D.toOuterStripDatum P c a := fun a ha haA => (hsz c hcx a ha haA).1
  have hdata : ∀ a : ℝ, 1 ≤ a → a ≤ A →
      HasDerivAt (fun a => μ * SfunOf D P c a) (μ * sj1Of D P c t1 a) a ∧
      HasDerivAt (fun a => μ * sj1Of D P c t1 a) (μ * sj2Of D P c t1 t2 a) a ∧
      HasDerivAt (fun a => μ * sj2Of D P c t1 t2 a) (μ * sj3Of D P c t1 t2 t3 a) a ∧ 0 < μ * sj1Of D P c t1 a ∧
      |μ * sj2Of D P c t1 t2 a| ≤ Cc * (μ * sj1Of D P c t1 a) / a ∧
      |μ * sj3Of D P c t1 t2 t3 a| ≤ Cc * (μ * sj1Of D P c t1 a) / a ^ 2 := by
    intro a ha haA
    have ha0 : 0 < a := by linarith
    obtain ⟨d0, d1, d2⟩ := hCh c hcc t1 t2 t3 a (by linarith) (hchain (chiShOf D.toOuterStripDatum P c a) (hxs a ha haA))
    obtain ⟨hp, -, -, h2, h3⟩ := hS c hcs t1 t2 t3 hwin a ha haA
    refine ⟨d0.const_mul μ, d1.const_mul μ, d2.const_mul μ, by positivity, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hμ0, le_div_iff₀ ha0]
      nlinarith only [mul_le_mul_of_nonneg_left h2 hμ0.le]
    · rw [abs_mul, abs_of_pos hμ0, le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left h3 hμ0.le]
  obtain ⟨t, tt1, tt2, tt3, hsh, heq⟩ := hext A (fun a => μ * SfunOf D P c a) (fun a => μ * sj1Of D P c t1 a)
    (fun a => μ * sj2Of D P c t1 t2 a) (fun a => μ * sj3Of D P c t1 t2 t3 a) Cc hA2 hdata
  have hreal : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) → t a = kappaComb * sigmaHatOf D P c (chiTildeOf D P c a) := by
    intro a ha ha2
    rw [heq a ha (ha2.trans h2N)]
    have h3 := (hv a ha ha2).2.2.1
    show μ * SfunOf D P c a = _
    rw [← h3, tauHatOf_eq_lam_mul D P hc0, hμ]
    field_simp
  refine ⟨t, tt1, tt2, tt3, hsh, hreal, fun k hk1 hk2 => ?_⟩
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2' : (k : ℝ) ≤ 2 * (Nsplit P c : ℝ) := by exact_mod_cast hk2
  by_cases hkN : k ≤ Nsplit P c
  · obtain ⟨Bθ, hBθ, hth⟩ := thetaScale_jet
    have hN0 : (0 : ℝ) < Nsplit P c := by linarith [(nsplit_ge P hcN).1]
    have hθ1 : thS (Nsplit P c : ℝ) (k : ℝ) = 1 := (hth _ hN0).2.2.2.1 _ (by exact_mod_cast hkN)
    rw [heq k hk1' (hk2'.trans h2N)]
    show μ * SfunOf D P c (k : ℝ) = _
    have hS1 : SfunOf D P c (k : ℝ) = lam c * airySite (k : ℝ) := by
      unfold SfunOf GfunOf
      rw [hθ1]; ring
    unfold uSiteOf
    simp only [hkN, ↓reduceIte]; rw [hS1, hμ, airySite_nodes hk1, abs_of_neg (airyZero_neg k)]
    field_simp
  · rw [hreal k hk1' hk2']
    unfold uSiteOf
    simp only [hkN, hk2, ↓reduceIte]
    ring

/-- **The scale of the comb sum is a `ScaleHyp` function.** -/
theorem scale_site (P : CutoffParams) (hν : P.ν0 ≤ kTip / 16) : ∃ C0 c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∃ t t1 t2 t3 : ℝ → ℝ, ScaleHyp t t1 t2 t3 C0 ∧
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) → t a = kappaComb * sigmaHat P c (chiTilde P c a)) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P c → t k = -uSite P c k := by
  obtain ⟨C0, c1, hc1, hsc⟩ := scale_siteOf OuterStrip.virasoroOuterTipDatum P hν
  obtain ⟨c1v, hc1v, hvir⟩ := wtipOf_virasoro_eventually P (by linarith [kTip_pos])
  obtain ⟨B, Kw, -, hKw, c1l, hc1l, htd⟩ := tilde_derivs P (by linarith [kTip_pos])
  refine ⟨C0, max c1 (max c1v c1l), le_trans hc1 (le_max_left _ _), fun c hc => ?_⟩
  have hc0 : 0 < c := by linarith [hc1, (le_max_left c1 (max c1v c1l)).trans hc]
  obtain ⟨t, t1, t2, t3, hS, hreal, hnod⟩ := hsc c ((le_max_left _ _).trans hc)
  obtain ⟨hu, -, -, -, -, -⟩ := hvir c (((le_max_left _ _).trans (le_max_right _ _)).trans hc)
  obtain ⟨_, _, _, _, _, hat⟩ := htd c (((le_max_right _ _).trans (le_max_right _ _)).trans hc)
  refine ⟨t, t1, t2, t3, hS, fun a ha ha2 => ?_, fun k hk1 hk2 => ?_⟩
  · have h1 := hreal a ha ha2
    have hct : chiTildeOf OuterStrip.virasoroOuterTipDatum P c a = chiTilde P c a :=
      chiTildeOf_virasoro P c a (chiSh_spec_half P hc0 (by linarith)).1.le
    have hxi : xiStar < chiTilde P c a := by
      have hpos : 0 < Kw / c := div_pos (by linarith) hc0
      linarith [(hat a ha ha2).1]
    rwa [hct, sigmaHatOf_virasoro P c hxi.le] at h1
  · have h1 := hnod k hk1 hk2
    change t k = -uSiteOf OuterStrip.virasoroUpperDatum.toOuterTipDatum P c k at h1
    rwa [hu k] at h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.scale_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scale_site

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
