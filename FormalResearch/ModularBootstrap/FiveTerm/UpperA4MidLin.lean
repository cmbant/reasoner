module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidX
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidPoint
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidQsub
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPts

/-!
# FIVE-U assembly A4, Mid cells: the geometry of the node `χ̃_n` (`P_0`-level)

`mid_geo`: for `2 ≤ n ≤ N_split` and `c ≥ c_1(P_0)`: `ξ_* < χ̃_n ≤ ξ_* + r`, `κσ̂(χ̃_n) = |a_n|`,
`k λ n^{2/3} ≤ χ̃_n - ξ_* ≤ K λ n^{2/3}` and `λ n^{2/3} ≤ (ν_0/k_tip)^{2/3}`; `|a_n| ∈ [2.3, 3] n^{2/3}` is a library lemma.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidLin

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.Upper.Comb UpperA4MidPts

theorem mid_geoOf (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) {r : ℝ} (hr : 4 * (P0.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ r) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, 2 ≤ n → n ≤ Nsplit P0 c →
      xiStar < UpperE1.chiTildeOf D P0 c (n : ℝ) ∧ UpperE1.chiTildeOf D P0 c (n : ℝ) ≤ xiStar + r ∧
      kappaComb * UpperE1.sigmaHatOf D P0 c (UpperE1.chiTildeOf D P0 c (n : ℝ)) = |airyZero n| ∧
      k * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ UpperE1.chiTildeOf D P0 c (n : ℝ) - xiStar ∧
      UpperE1.chiTildeOf D P0 c (n : ℝ) - xiStar ≤ K * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) ∧
      lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (P0.ν0 / kTip) ^ (2 / 3 : ℝ) := by
  obtain ⟨c1m, hc1m, hm⟩ := UpperE1.mid_pointOf D P0 hν
  obtain ⟨cs, Cs, hcs, hCs, hsite⟩ := UpperE1.airySite_two_sided
  have hκ := kappaComb_pos
  refine ⟨c1m, hc1m, 1 / (2 * (1 + c1K0)) * cs, 2 * Cs, ?_, ?_, fun c hc n hn hnN => ?_⟩
  · have := c1K0_pos; positivity
  · positivity
  have hc0 : 0 < c := by linarith [hc1m]
  obtain ⟨h1, ht, h2, h3, h4, -⟩ := hm c hc n hn hnN
  obtain ⟨hs1, hs2⟩ := hsite n hn
  have hl := UpperE7.lam_pos' hc0
  have hnode : kappaComb * UpperE1.sigmaHatOf D P0 c (UpperE1.chiTildeOf D P0 c (n : ℝ)) = |airyZero n| := by
    unfold UpperE1.sigmaHatOf
    rw [ht, airySite_nodes (by omega)]
    field_simp
  have hp : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨h1, ?_, hnode, ?_, ?_, UpperE1.lam_mul_rpow_le P0 hc0 hnN⟩
  · nlinarith only [h2, h4, hr]
  · have hlc : 0 ≤ lam c := hl.le
    have : 1 / (2 * (1 + c1K0)) * (lam c * airySite n) ≤ UpperE1.chiTildeOf D P0 c (n : ℝ) - xiStar := by
      have := h3; rw [div_eq_mul_inv] at this ⊢; nlinarith only [this]
    refine le_trans ?_ this
    have : lam c * ((n : ℝ) ^ (2 / 3 : ℝ) * cs) ≤ lam c * airySite n := by
      apply mul_le_mul_of_nonneg_left _ hlc; nlinarith only [hs1]
    have hq : 0 ≤ 1 / (2 * (1 + c1K0)) := by have := c1K0_pos; positivity
    nlinarith only [this, hq]
  · have : lam c * airySite n ≤ lam c * (Cs * (n : ℝ) ^ (2 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hs2 hl.le
    nlinarith only [h2, this]



theorem mid_geo (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) {r : ℝ} (hr : 4 * (P0.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ r) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, 2 ≤ n → n ≤ Nsplit P0 c →
      xiStar < chiTilde P0 c (n : ℝ) ∧ chiTilde P0 c (n : ℝ) ≤ xiStar + r ∧
      kappaComb * sigmaHat P0 c (chiTilde P0 c (n : ℝ)) = |airyZero n| ∧
      k * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ chiTilde P0 c (n : ℝ) - xiStar ∧
      chiTilde P0 c (n : ℝ) - xiStar ≤ K * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) ∧
      lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (P0.ν0 / kTip) ^ (2 / 3 : ℝ) := by
  obtain ⟨c1, hc1, k, K, hk, hK, h⟩ := mid_geoOf OuterStrip.virasoroOuterTipDatum P0 hν hr
  refine ⟨c1, hc1, k, K, hk, hK, fun c hc n hn hnN => ?_⟩
  have hc0 : 0 < c := by linarith
  have hn1 : (1 : ℝ) / 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hct := UpperE1.chiTildeOf_virasoro P0 c (n : ℝ) (UpperE1.chiSh_spec_half P0 hc0 hn1).1.le
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h c hc n hn hnN
  rw [hct] at h1 h2 h3 h4 h5
  have hsg := UpperE1.sigmaHatOf_virasoro P0 c h1.le
  rw [hsg] at h3
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **The point `x` against the node**: for `n^{2/3} ≥ T`, `δ = |κσ̂(x) - |a_n|| ≤ 1`:
`|x - χ̃_n| ≤ K₁ δ n^{-2/3}` and `R_δ(x) ≤ R_δ(χ̃_n) e^u`, `R_δ(χ̃_n) ≤ R_δ(x) e^u` with `0 ≤ u ≤ K₂ δ n^{-2/3}`, `u ≤ 1/3`. -/
theorem x_linOf (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) {r : ℝ} (hr : 4 * (P0.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ r)
    (hr1 : r ≤ 1) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∃ K1 K2 T : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧ ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, 2 ≤ n → n ≤ Nsplit P0 c →
      ∀ x : ℝ, xiStar ≤ x → x ≤ xiStar + r → T ≤ (n : ℝ) ^ (2 / 3 : ℝ) →
      abs (kappaComb * UpperE1.sigmaHatOf D P0 c x - |airyZero n|) ≤ 1 →
      |x - UpperE1.chiTildeOf D P0 c (n : ℝ)| ≤ K1 * (abs (kappaComb * UpperE1.sigmaHatOf D P0 c x - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) ∧
      ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 / 3 ∧ u ≤ K2 * (abs (kappaComb * UpperE1.sigmaHatOf D P0 c x - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) ∧
        Rdel (delta P0 c) x ≤ Rdel (delta P0 c) (UpperE1.chiTildeOf D P0 c (n : ℝ)) * Real.exp u ∧
        Rdel (delta P0 c) (UpperE1.chiTildeOf D P0 c (n : ℝ)) ≤ Rdel (delta P0 c) x * Real.exp u := by
  obtain ⟨c1g, hc1g, k, K, hk, hK, hg⟩ := mid_geoOf D P0 hν hr
  obtain ⟨c1d, hc1d, hd⟩ := UpperA4MidX.node_distOf D P0 hν
  have hκ := kappaComb_pos
  refine ⟨max (max c1g c1d) ((16 * P0.Kδ) ^ 2 + 1), ?_, 4 / kappaComb * (P0.ν0 / kTip) ^ (2 / 3 : ℝ),
    24 / (kappaComb * k), 72 / (kappaComb * k),
    mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg P0.ν0_pos.le kTip_pos.le) _), by positivity,
    fun c hc n hn hnN x hx0 hxr hT hδ1 => ?_⟩
  · exact le_trans hc1g ((le_max_left _ _).trans (le_max_left _ _))
  have hcg : c1g ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcd : c1d ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcq : (16 * P0.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1g]
  have hl := UpperE7.lam_pos' hc0
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩ := hg c hcg n hn hnN
  have hxd := hd c hcd n hn hnN x hx0 (by linarith) hg1.le (by linarith)
  set δ : ℝ := abs (kappaComb * UpperE1.sigmaHatOf D P0 c x - |airyZero n|) with hδ
  set χ : ℝ := UpperE1.chiTildeOf D P0 c (n : ℝ) with hχ
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hp : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
  have hpn : (n : ℝ) ^ (-(2 / 3) : ℝ) = ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ := Real.rpow_neg (Nat.cast_nonneg _) _
  rw [hpn]
  -- λ ≤ (ν0/kTip)^{2/3} n^{-2/3}
  have hlam : lam c ≤ (P0.ν0 / kTip) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hp]; exact hg6
  have hlin : |x - χ| ≤ 4 / kappaComb * (P0.ν0 / kTip) ^ (2 / 3 : ℝ) * (δ * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹) := by
    have e : 4 * lam c / kappaComb * δ = 4 / kappaComb * (lam c * δ) := by ring
    have h1 : lam c * δ ≤ (P0.ν0 / kTip) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ * δ :=
      mul_le_mul_of_nonneg_right hlam hδ0
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / kappaComb by positivity)
    calc |x - χ| ≤ 4 * lam c / kappaComb * δ := hxd
      _ = 4 / kappaComb * (lam c * δ) := e
      _ ≤ _ := h2
      _ = 4 / kappaComb * (P0.ν0 / kTip) ^ (2 / 3 : ℝ) * (δ * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹) := by ring
  refine ⟨hlin, ?_⟩
  -- the ratio of R
  have hKδ2 : 0 < (16 * P0.Kδ) ^ 2 := by have := P0.Kδ_pos; positivity
  have hδP0 : 0 < delta P0 c := UpperE1.delta_pos P0 (by linarith only [hcq, hKδ2])
  have hδP1 : delta P0 c ≤ 1 / 4 := UpperE1.delta_le_quarter P0 (by nlinarith [sq_nonneg (8 * P0.Kδ)])
  have hkk : 72 ≤ kappaComb * k * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : 72 / (kappaComb * k) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := hT
    rw [div_le_iff₀ (by positivity)] at h1
    linarith only [h1]
  have hxd2 : |x - χ| ≤ 4 * lam c / kappaComb * δ := hxd
  have h4 : |x - χ| ≤ (χ - xiStar) / 2 := by
    refine hxd2.trans ?_
    have h8 : 4 * lam c / kappaComb * δ ≤ 4 * lam c / kappaComb := by
      have : 0 ≤ 4 * lam c / kappaComb := by positivity
      nlinarith only [hδ1, this]
    have h9 : 4 * lam c / kappaComb ≤ k * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) / 2 := by
      rw [div_le_iff₀ hκ]
      have : 0 ≤ lam c := hl.le
      nlinarith only [hkk, this, mul_nonneg this (mul_nonneg hk.le hp.le)]
    linarith only [h8, h9, hg4]
  have hmin : (χ - xiStar) / 2 ≤ min x χ - xiStar := by
    have := abs_le.mp h4
    rcases le_total x χ with h | h
    · rw [min_eq_left h]; linarith only [this.1]
    · rw [min_eq_right h]; linarith only [hg1]
  have hmin0 : 0 < min x χ - xiStar := by linarith only [hmin, hg1]
  have hxξ : xiStar < x := by
    have := min_le_left x χ
    linarith only [hmin0, this]
  set u : ℝ := 3 / (min x χ - xiStar) * |x - χ| with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 24 / (kappaComb * k) * (δ * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹) := by
    have h1 : u ≤ 3 / ((χ - xiStar) / 2) * |x - χ| := by
      rw [hu]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [hg1]) hmin
    have h2 : 3 / ((χ - xiStar) / 2) * |x - χ| ≤ 3 / ((k * (lam c * (n : ℝ) ^ (2 / 3 : ℝ))) / 2) * (4 * lam c / kappaComb * δ) := by
      apply mul_le_mul _ hxd2 (abs_nonneg _) (by positivity)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hg4])
    refine h1.trans (h2.trans (le_of_eq ?_))
    field_simp
    ring
  have hI : ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ ≤ kappaComb * k / 72 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hp (by norm_num)]; nlinarith only [hkk]
  refine ⟨u, hu0, ?_, hu1, ?_, ?_⟩
  · refine hu1.trans ?_
    have h1 : δ * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ ≤ kappaComb * k / 72 := by
      have : 0 ≤ ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by positivity
      nlinarith only [hδ1, hI, this, hδ0]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 24 / (kappaComb * k) by positivity)
    refine h2.trans (le_of_eq ?_)
    field_simp; norm_num
  · exact Rdel_le_mul_exp hxξ hg1 hδP0 hδP1
  · have h := Rdel_ge_mul_exp hxξ hg1 hδP0 hδP1
    have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos u).le
    have e : Rdel (delta P0 c) χ * Real.exp (-(3 / (min x χ - xiStar) * |x - χ|)) * Real.exp u =
        Rdel (delta P0 c) χ := by
      rw [mul_assoc, ← Real.exp_add, hu]; simp
    linarith only [h2, e]


/-- **The point `x` against the node**: for `n^{2/3} ≥ T`, `δ = |κσ̂(x) - |a_n|| ≤ 1`:
`|x - χ̃_n| ≤ K₁ δ n^{-2/3}` and `R_δ(x) ≤ R_δ(χ̃_n) e^u`, `R_δ(χ̃_n) ≤ R_δ(x) e^u` with `0 ≤ u ≤ K₂ δ n^{-2/3}`, `u ≤ 1/3`. -/
theorem x_lin (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) {r : ℝ} (hr : 4 * (P0.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ r)
    (hr1 : r ≤ 1) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∃ K1 K2 T : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧ ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, 2 ≤ n → n ≤ Nsplit P0 c →
      ∀ x : ℝ, xiStar ≤ x → x ≤ xiStar + r → T ≤ (n : ℝ) ^ (2 / 3 : ℝ) →
      abs (kappaComb * sigmaHat P0 c x - |airyZero n|) ≤ 1 →
      |x - chiTilde P0 c (n : ℝ)| ≤ K1 * (abs (kappaComb * sigmaHat P0 c x - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) ∧
      ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 / 3 ∧ u ≤ K2 * (abs (kappaComb * sigmaHat P0 c x - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) ∧
        Rdel (delta P0 c) x ≤ Rdel (delta P0 c) (chiTilde P0 c (n : ℝ)) * Real.exp u ∧
        Rdel (delta P0 c) (chiTilde P0 c (n : ℝ)) ≤ Rdel (delta P0 c) x * Real.exp u := by
  obtain ⟨c1, hc1, K1, K2, T, hK1, hK2, h⟩ := x_linOf OuterStrip.virasoroOuterTipDatum P0 hν hr hr1
  refine ⟨c1, hc1, K1, K2, T, hK1, hK2, fun c hc n hn hnN x hx0 hxr hT hδ1 => ?_⟩
  have hc0 : 0 < c := by linarith
  have hn1 : (1 : ℝ) / 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hct := UpperE1.chiTildeOf_virasoro P0 c (n : ℝ) (UpperE1.chiSh_spec_half P0 hc0 hn1).1.le
  have hsg := UpperE1.sigmaHatOf_virasoro P0 c hx0
  have key := h c hc n hn hnN x hx0 hxr hT (by rw [hsg]; exact hδ1)
  rw [hct, hsg] at key
  exact key

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidLin.mid_geo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_geo

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidLin.x_lin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms x_lin

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidLin
