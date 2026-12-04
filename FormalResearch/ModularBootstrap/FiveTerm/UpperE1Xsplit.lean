module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperBound

/-!
# FIVE-U package E1, `x_split` is bounded away from the tip (Lemma C11 (1))

`x_split = χ̃_{N_split} ≥ ξ_* + r_ν` with `r_ν > 0` depending on `ν_0` only (and not on `c`, `K_δ`): the quantile
`χ^sh_N` has `c' N(χ^sh_N) ≥ (N - 1/4)/2 ≥ ν_0 c'/8`, `N(ξ_* + r) ≤ r ρ_U(ξ_*+r)/2 ≤ K r^{3/2}/2`, and the taper moves
the site by at most `2 C λ`.  Together with `UpperXsplitNear.xsplit_lt_of_E1` (the upper bound) this is the ray
hypothesis of `ray_bounds`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

lemma nsplit_ge (P : CutoffParams) {c : ℝ} (hc : 2 / P.ν0 ≤ c) :
    1 ≤ (Nsplit P c : ℝ) ∧ P.ν0 * c / 2 ≤ (Nsplit P c : ℝ) := by
  have hν := P.ν0_pos
  have h2 : 2 ≤ P.ν0 * c := by
    rwa [div_le_iff₀ hν, mul_comm] at hc
  have h1 : P.ν0 * c - 1 < (Nsplit P c : ℝ) := by
    unfold Nsplit
    exact Nat.sub_one_lt_floor _
  constructor <;> linarith

/-- **`x_split ≥ ξ_* + r`** for some `r > 0` depending only on `ν_0` (`ν_0 ≤ k_tip/10`, `c` large), over `D : OuterTipDatum`. -/
theorem xsplit_geOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ r : ℝ, 0 < r ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → xiStar + r ≤ xsplitOf D P c := by
  obtain ⟨C, hC, c1t, hc1t, hT⟩ := taperOf_zeroth D P hν
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_boundsOf D.toOuterStripDatum P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  set K : ℝ := 3 * kTip + 4 / 3 with hK
  have hK0 : 0 < K := by positivity
  set s : ℝ := min 1 (P.ν0 / (8 * K)) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsν : s ≤ P.ν0 / (8 * K) := min_le_right _ _
  set r1 : ℝ := s ^ 2 with hr1
  have hr10 : 0 < r1 := by positivity
  obtain ⟨cl, hcl, hL⟩ := lam_le_of_large (show 0 < r1 / (4 * C) by positivity)
  refine ⟨r1 / 2, by positivity, max (max (max c1t c1q) cl) (2 / P.ν0 + 1), ?_, fun c hc => ?_⟩
  · exact le_trans hc1t (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
  have hct : c1t ≤ c := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hc))
  have hcq : c1q ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hc))
  have hcl' : cl ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hc)
  have hcν : 2 / P.ν0 ≤ c := by
    have := (le_max_right _ _).trans hc
    linarith
  have hc1 : 1 ≤ c := hc1t.trans hct
  have hc0 : 0 < c := by linarith
  obtain ⟨hN1, hN2⟩ := nsplit_ge P hcν
  set N : ℝ := (Nsplit P c : ℝ) with hN
  obtain ⟨hxs, hM, hlo, -⟩ := hq c hcq N hN1
  -- chiSh N ≥ ξ* + r1
  have hsh : xiStar + r1 ≤ chiShOf D.toOuterStripDatum P c N := by
    by_contra hlt
    push Not at hlt
    have hmono := cumulN_strictMonoOn.monotoneOn (mem_Ici.mpr hxs.le) (mem_Ici.mpr (by linarith : xiStar ≤ xiStar + r1))
      hlt.le
    have hcum : cumulN (xiStar + r1) ≤ r1 * rhoU (xiStar + r1) / 2 := by
      have := cumulN_le_half_mul (x := xiStar + r1) (by linarith)
      simpa using this
    have hrho : rhoU (xiStar + r1) ≤ K * √r1 := by
      have := rhoU_le_sqrt (x := xiStar + r1) (by linarith) (by
        rw [add_sub_cancel_left]; nlinarith only [hs1, hs0, hr1])
      simpa using this
    have hsq : √r1 = s := by rw [hr1]; exact Real.sqrt_sq hs0.le
    rw [hsq] at hrho
    have hcum2 : cumulN (xiStar + r1) ≤ K * s / 2 := by
      have h1 : r1 * rhoU (xiStar + r1) ≤ r1 * (K * s) := mul_le_mul_of_nonneg_left hrho hr10.le
      have h2 : r1 * (K * s) ≤ K * s := by
        have : r1 ≤ 1 := by rw [hr1]; nlinarith only [hs1, hs0]
        nlinarith only [this, mul_pos hK0 hs0]
      linarith only [hcum, h1, h2]
    have hKs : K * s ≤ P.ν0 / 8 := by
      calc K * s ≤ K * (P.ν0 / (8 * K)) := mul_le_mul_of_nonneg_left hsν hK0.le
        _ = P.ν0 / 8 := by field_simp
    have hupper : cumulN (chiShOf D.toOuterStripDatum P c N) ≤ P.ν0 / 16 := by
      linarith only [hmono, hcum2, hKs]
    have hNn : N - 1 / 4 ≥ P.ν0 * c / 4 := by
      have : 1 / 4 ≤ P.ν0 * c / 4 := by
        have h2 : 2 ≤ P.ν0 * c := by rwa [div_le_iff₀ hν0, mul_comm] at hcν
        linarith
      linarith
    have hlo' : (N - 1 / 4) / 2 ≤ c * cumulN (chiShOf D.toOuterStripDatum P c N) := hlo
    have : c * cumulN (chiShOf D.toOuterStripDatum P c N) ≤ c * (P.ν0 / 16) := mul_le_mul_of_nonneg_left hupper hc0.le
    nlinarith only [hlo', this, hNn, hν0, hc0]
  have htap := hT c hct N hN1 (by linarith)
  have hlam := hL c hcl'
  have hN43 : N ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hN23 : N ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hc23 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hsum : N ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ) ≤ 2 := by
    have : c ^ (-(2 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ) ≤ 1 * 1 :=
      mul_le_mul hc23 hN23 (by positivity) (by norm_num)
    linarith
  have herr : |chiTildeOf D P c N - chiShOf D.toOuterStripDatum P c N| ≤ r1 / 2 := by
    refine htap.trans ?_
    have h1 : C * lam c * (N ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ)) ≤ C * lam c * 2 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h2 : C * lam c ≤ r1 / 4 := by
      have := mul_le_mul_of_nonneg_left hlam hC.le
      calc C * lam c ≤ C * (r1 / (4 * C)) := this
        _ = r1 / 4 := by field_simp
    linarith only [h1, h2]
  have hx : xsplitOf D P c = chiTildeOf D P c N := rfl
  rw [hx]
  have := (abs_le.mp herr).1
  linarith only [this, hsh]

/-- **`x_split ≥ ξ_* + r`**, Virasoro instance of `xsplit_geOf`. -/
theorem xsplit_ge (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ r : ℝ, 0 < r ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → xiStar + r ≤ xsplit P c := by
  obtain ⟨r, hr, c1, hc1, h⟩ := xsplit_geOf virasoroOuterTipDatum P hν
  refine ⟨r, hr, max (max c1 (2 / P.ν0 + 1)) 1, hc1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun c hc => ?_⟩
  have hν0 := P.ν0_pos
  have hcν : 2 / P.ν0 ≤ c := by
    have := (le_max_right _ _).trans ((le_max_left _ _).trans hc); linarith
  have hc0 : 0 < c := by have := (le_max_right _ _).trans hc; linarith
  obtain ⟨hN1, -⟩ := nsplit_ge P hcν
  have := h c ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  rwa [xsplitOf_virasoro P c (chiSh_spec_half P hc0 (by linarith)).1.le] at this

/-- **`x_split - ξ_* → 0` in the form used by `E4`**: for every `r > 0` with `ν_0 ≤ r²/24` (and `ν_0 ≤ k_tip/10`), `x_split < ξ_* + r`
for `c` large.  This is `xsplit_lt_of_E1` with its `E1` hypotheses discharged. -/
theorem xsplit_ltOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) {r : ℝ} (hr : 0 < r) (hνr : P.ν0 ≤ r ^ 2 / 24) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → xsplitOf D P c < xiStar + r := by
  obtain ⟨C₀, hC₀, hxs⟩ := xsplit_lt_of_E1Of D.toOuterStripDatum
  obtain ⟨C, hC, c1t, hc1t, hT⟩ := taperOf_zeroth D P hν
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_boundsOf D.toOuterStripDatum P
  have hν0 := P.ν0_pos
  have hpi := Real.pi_pos
  obtain ⟨cl, hcl, hL⟩ := lam_le_of_large (show 0 < r / (4 * C) by positivity)
  refine ⟨max (max (max c1t c1q) cl) (max (2 / P.ν0 + 1) (12 * C₀ / (π * r ^ 2) + 1)), ?_, fun c hc => ?_⟩
  · exact le_trans hc1t (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
  have hct : c1t ≤ c := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hc))
  have hcq : c1q ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hc))
  have hcl' : cl ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hc)
  have hcν : 2 / P.ν0 ≤ c := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
    linarith
  have hcC : 12 * C₀ / (π * r ^ 2) < c := by
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
    linarith
  have hc1 : 1 ≤ c := hc1t.trans hct
  obtain ⟨hN1, -⟩ := nsplit_ge P hcν
  have hN1' : 1 ≤ Nsplit P c := by exact_mod_cast hN1
  obtain ⟨-, hM, -, -⟩ := hq c hcq (Nsplit P c : ℝ) hN1
  have hlam := hL c hcl'
  refine hxs P c r C _ _ hr hC.le hνr hc1 hN1' ?_ hcC hM (hT c hct _ hN1 (by linarith))
  have h2 := mul_le_mul_of_nonneg_left hlam (by positivity : (0 : ℝ) ≤ 2 * C)
  calc 2 * C * lam c ≤ 2 * C * (r / (4 * C)) := h2
    _ = r / 2 := by field_simp; ring

/-- **`x_split - ξ_* → 0`**, Virasoro instance of `xsplit_ltOf`. -/
theorem xsplit_lt (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) {r : ℝ} (hr : 0 < r) (hνr : P.ν0 ≤ r ^ 2 / 24) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → xsplit P c < xiStar + r := by
  obtain ⟨c1, hc1, h⟩ := xsplit_ltOf virasoroOuterTipDatum P hν hr hνr
  refine ⟨max (max c1 (2 / P.ν0 + 1)) 1, hc1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun c hc => ?_⟩
  have hν0 := P.ν0_pos
  have hcν : 2 / P.ν0 ≤ c := by
    have := (le_max_right _ _).trans ((le_max_left _ _).trans hc); linarith
  have hc0 : 0 < c := by have := (le_max_right _ _).trans hc; linarith
  obtain ⟨hN1, -⟩ := nsplit_ge P hcν
  have := h c ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  rwa [xsplitOf_virasoro P c (chiSh_spec_half P hc0 (by linarith)).1.le] at this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.xsplit_geOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xsplit_geOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.xsplit_ltOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xsplit_ltOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.xsplit_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xsplit_ge

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.xsplit_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xsplit_lt

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
