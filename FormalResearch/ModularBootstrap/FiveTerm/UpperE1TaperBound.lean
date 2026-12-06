module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Taper
public import FormalResearch.Special.AirySiteCurve

/-!
# FIVE-U package E1, the taper bound `|χ̃_a - χ^sh_a| ≤ Cλ(a^{-4/3} + c^{-2/3}a^{-2/3})` (Lemma C11 (1))

For `1 ≤ a ≤ 2N_split`, `ν_0 ≤ k_tip/10` and `c` large, `χ̃_a = τ̂^{-1}(s')` with `s' = θλ s_Ai(a) + (1-θ)τ̂(χ^sh_a)`
(`θ = thetaCut(a/N) ∈ [0,1]`); by `tauHatInv_spec` the root lies in the window where `τ̂` is bi-Lipschitz
(`tauHat_lip_below`), so `|χ̃_a - χ^sh_a| ≤ 2|s' - τ̂(χ^sh_a)| ≤ 2λ|s_Ai(a) - σ̂(χ^sh_a)|`, and
`|s_Ai - Φ| ≤ 50000 a^{-4/3}` (`exists_airySiteCurve`), `|σ̂(χ^sh_a) - Φ| ≤ C c^{-2/3}a^{-2/3}` (`sigmaHat_site_error`).
This is the `j = 0` part of the taper clause of `E1` (the derivative parts need `δφ_δ'''`, see the notes).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

lemma thetaCut_mem (t : ℝ) : 0 ≤ thetaCut t ∧ thetaCut t ≤ 1 := by
  unfold thetaCut
  have h0 := Real.smoothTransition.nonneg (t - 1)
  have h1 := Real.smoothTransition.le_one (t - 1)
  constructor <;> linarith

/-- `airySite a ≥ |a_1|/κ_comb ≥ 3/4` for `a ≥ 1`. -/
lemma airySite_ge {a : ℝ} (ha : 1 ≤ a) : 3 / 4 ≤ airySite a := by
  have hH := airySite_scaleHyp
  have hmono : MonotoneOn airySite (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro x hx
      exact (hH.d0 x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hH.d0 x hx.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hH.d0 x hx.le).deriv]
      exact (hH.pos x hx.le).le
  have h1 : airySite 1 = |airyZero 1| / kappaComb := by
    simpa using (airySite_nodes (k := 1) le_rfl)
  obtain ⟨ha1, ha2⟩ := airyZero_one
  obtain ⟨hκ1, hκ2⟩ := kappaComb_bounds
  have habs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
  have h2 : 3 / 4 ≤ |airyZero 1| / kappaComb := by
    rw [le_div_iff₀ kappaComb_pos, habs]; nlinarith
  exact h2.trans (h1 ▸ hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha) ha)

lemma lam_le_of_large {ε : ℝ} (hε : 0 < ε) : ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → lam c ≤ ε := by
  have hk := kTip_pos
  refine ⟨max 1 (1 / (kTip ^ 2 * ε ^ 3)), le_max_left _ _, fun c hc => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have h : lam c ^ 3 ≤ ε ^ 3 := by
    rw [show lam c = lambdaComb c from rfl, lambdaComb_cube hc0, div_le_iff₀ (by positivity)]
    have h1 : 1 / (kTip ^ 2 * ε ^ 3) ≤ c := (le_max_right _ _).trans hc
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith
  exact (pow_le_pow_iff_left₀ hlam0.le hε.le (by norm_num)).mp h

/-- `χ^sh_a - ξ_* ≤ (5/2) λ Φ_a` (`a ≥ 1`, `c` large), over `D : OuterStripDatum`. -/
lemma radiusOf_le (D : OuterStripDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
    chiShOf D P c a - xiStar ≤ 5 / 2 * lam c * airySitePhi a := by
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_boundsOf D P
  have hk := kTip_pos
  refine ⟨c1q, hc1q, fun c hc a ha => ?_⟩
  have hc0 : 0 < c := by linarith
  obtain ⟨hlt, hM, hNlo, hNhi⟩ := hq c hc a ha
  set x := chiShOf D P c a with hx
  set A : ℝ := a - 1 / 4 with hA
  have hA0 : 3 / 4 ≤ A := by rw [hA]; linarith
  set Φ := airySitePhi a with hΦ
  have hΦ0 : 0 < Φ := by rw [hΦ]; unfold airySitePhi; apply Real.rpow_pos_of_pos; linarith
  have hΦ3 : Φ ^ 3 = A ^ 2 := airySitePhi_cube (by linarith)
  have hτ0 := langerTau_pos_of_gt hlt
  have hτ3 : langerTau x ^ 3 = (cumulN x / kTip) ^ 2 := langerTau_cube hlt
  have hlam3 : lam c ^ 3 = 1 / (kTip * c) ^ 2 := lambdaComb_cube hc0
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hτle : langerTau x ≤ 2 * lam c * Φ := by
    have h1 : cumulN x ≤ 3 / 2 * A / c := by rw [le_div_iff₀ hc0]; linarith
    have h2 : langerTau x ^ 3 ≤ (2 * lam c * Φ) ^ 3 := by
      rw [hτ3, mul_pow, mul_pow, hlam3, hΦ3]
      have h3 : cumulN x / kTip ≤ 3 / 2 * A / c / kTip := div_le_div_of_nonneg_right h1 hk.le
      have h4 : (cumulN x / kTip) ^ 2 ≤ (3 / 2 * A / c / kTip) ^ 2 :=
        pow_le_pow_left₀ (by have := cumulN_pos hlt; positivity) h3 2
      refine h4.trans ?_
      have e : (3 / 2 * A / c / kTip) ^ 2 = 9 / 4 * (A ^ 2 / (kTip * c) ^ 2) := by
        field_simp; ring
      rw [e]
      have : 0 ≤ A ^ 2 / (kTip * c) ^ 2 := by positivity
      have e2 : (2 : ℝ) ^ 3 * (1 / (kTip * c) ^ 2) * A ^ 2 = 8 * (A ^ 2 / (kTip * c) ^ 2) := by ring
      rw [e2]; linarith
    exact (pow_le_pow_iff_left₀ hτ0.le (by positivity) (by norm_num)).mp h2
  have hτr := langerTau_ge_lin hlt.le
  have e : 5 / 2 * lam c * Φ = 5 / 4 * (2 * lam c * Φ) := by ring
  rw [e]; linarith only [hτr, hτle]

lemma radius_le (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
    chiSh P c a - xiStar ≤ 5 / 2 * lam c * airySitePhi a :=
  radiusOf_le virasoroOuterStripDatum P

/-- **Taper bound, `j = 0`** (`E1`, `|χ̃_a - χ^sh_a| ≤ Cλ(a^{-4/3} + c^{-2/3}a^{-2/3})` on `1 ≤ a ≤ 2N_split`), for
`ν_0 ≤ k_tip/10` and `c` large, over `D : OuterTipDatum`.  Class: proved. -/
theorem taperOf_zeroth (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) →
      |chiTildeOf D P c a - chiShOf D.toOuterStripDatum P c a| ≤
        C * lam c * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) := by
  obtain ⟨Cs, hCs, c1s, hc1s, hs⟩ := sigmaHatOf_site_error D P
  obtain ⟨Kw, c1w, hKw, hc1w, hlip⟩ := tauHatOf_lip_below D P
  obtain ⟨c1t, hc1t, htinv⟩ := tauHatInvOf_spec D P
  obtain ⟨c1r, hc1r, hrad⟩ := radiusOf_le D.toOuterStripDatum P
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_boundsOf D.toOuterStripDatum P
  obtain ⟨c2, hc2, hrc⟩ := rc_large Kw
  have hk := kTip_pos
  have hC1 := c1K0_pos
  obtain ⟨cL, hcL, hL⟩ := lam_mul_large (4 * (1 + c1K0) * Kw)
  set M : ℝ := max 50000 Cs with hM
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨cs, hcs, hsm⟩ := lam_le_of_large (show 0 < 1 / (10 * M) by positivity)
  refine ⟨2 * M, by positivity, max (max (max (max c1s c1w) (max c1t c1r)) (max c1q c2)) (max cL cs), ?_,
    fun c hc a ha haN => ?_⟩
  · exact le_trans hc1s (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hc_s, hc_w⟩, hc_t, hc_r⟩, hc_q, hc_2⟩, hc_L, hc_sm⟩ := hc
  have hc1 : 1 ≤ c := hc1s.trans hc_s
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hlamM : lam c * M ≤ 1 / 10 := by
    have := hsm c hc_sm
 
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  have hcL' : 4 * (1 + c1K0) * Kw ≤ c * lam c := hL c hc_L
  -- the data at `a`
  obtain ⟨hlt, hMc, hNlo, hNhi⟩ := hq c hc_q a ha
  set y := chiShOf D.toOuterStripDatum P c a with hy
  set A : ℝ := a - 1 / 4 with hA
  have hA0 : 3 / 4 ≤ A := by rw [hA]; linarith
  set Φ := airySitePhi a with hΦ
  have hΦ0 : 0 < Φ := by rw [hΦ]; unfold airySitePhi; apply Real.rpow_pos_of_pos; linarith
  have hΦ3 : Φ ^ 3 = A ^ 2 := airySitePhi_cube (by linarith)
  have hΦ34 : 3 / 4 ≤ Φ := by
    have : (3 / 4 : ℝ) ^ 3 ≤ Φ ^ 3 := by rw [hΦ3]; nlinarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hΦ0.le (by norm_num)).mp this
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by have := P.ν0_pos; positivity)
  have haK : a ≤ kTip / 5 * c := by
    have h1 : P.ν0 * c ≤ kTip / 10 * c := mul_le_mul_of_nonneg_right hν hc0.le
    linarith
  have hlamΦ : lam c * Φ ≤ 2 / 5 := by
    have h1 : (lam c * Φ) ^ 3 ≤ (2 / 5) ^ 3 := by
      rw [mul_pow, show lam c = lambdaComb c from rfl, lambdaComb_cube hc0, hΦ3, one_div_mul_eq_div,
        div_le_iff₀ (by positivity)]
      have h2 : A ≤ kTip * c / 5 := by linarith
      have h3 : A ^ 2 ≤ (kTip * c / 5) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
      nlinarith [h3]
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h1
  have hrle : y - xiStar ≤ 5 / 2 * lam c * Φ := hrad c hc_r a ha
  have hr1 : y - xiStar ≤ 1 := by nlinarith
  have hcr : Kw ≤ c * (y - xiStar) := hrc c hc_2 y hlt (by linarith)
  have hKc : Kw / c ≤ y - xiStar := by rw [div_le_iff₀ hc0]; linarith
  -- the site error and the Airy site
  obtain ⟨hsl, hsu⟩ := hs c hc_s a ha
  have ha0 : 0 < a := by linarith
  have hr43 : a ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  have hr23 : a ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  have hc23 : 0 ≤ c ^ (-(2 / 3) : ℝ) := (Real.rpow_pos_of_pos hc0 _).le
  have hrp43 : 0 ≤ a ^ (-(4 / 3) : ℝ) := (Real.rpow_pos_of_pos ha0 _).le
  have hrp23 : 0 ≤ a ^ (-(2 / 3) : ℝ) := (Real.rpow_pos_of_pos ha0 _).le
  obtain ⟨hAi, -⟩ := airySite_close ha
  have hsA34 := airySite_ge ha
  set sA := airySite a with hsA
  set σ := sigmaHatOf D P c y with hσ
  have hŝ : tauHatOf D P c y = lam c * σ := by
    rw [hσ]; unfold sigmaHatOf; field_simp
  obtain ⟨hθ0, hθ1⟩ := thetaCut_mem (a / (Nsplit P c : ℝ))
  set θ := thetaCut (a / (Nsplit P c : ℝ)) with hθ
  set s' := θ * (lam c * sA) + (1 - θ) * tauHatOf D P c y with hs'
  have hct : chiTildeOf D P c a = tauHatInvOf D P c s' := by
    unfold chiTildeOf; rw [ite_eq_left haN]
  have hΦσ : Φ ≤ σ := by linarith
  have hlow : 3 / 4 * lam c ≤ s' := by
    have h1 : 3 / 4 * lam c ≤ lam c * sA := by
      have := mul_le_mul_of_nonneg_left hsA34 hlam0.le
      linarith only [this]
    have h2 : 3 / 4 * lam c ≤ tauHatOf D P c y := by
      rw [hŝ]
      have := mul_le_mul_of_nonneg_left (hΦ34.trans hΦσ) hlam0.le
      linarith only [this]
    rw [hs']
    linarith only [mul_le_mul_of_nonneg_left h1 hθ0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hθ1)]
  have hCsM : Cs ≤ M := le_max_right _ _
  have hsA_le : sA ≤ Φ + M := by
    have : sA - Φ ≤ 50000 * a ^ (-(4 / 3) : ℝ) := (le_abs_self _).trans hAi
    have h50 : 50000 * a ^ (-(4 / 3) : ℝ) ≤ M := by
      calc 50000 * a ^ (-(4 / 3) : ℝ) ≤ 50000 * 1 := mul_le_mul_of_nonneg_left hr43 (by norm_num)
        _ ≤ M := by linarith [le_max_left (50000 : ℝ) Cs]
    linarith
  have hσ_le : σ ≤ Φ + M := by
    have h1 : σ - Φ ≤ Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) := (le_abs_self _).trans hsu
    have h2 : Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) ≤ Cs * 1 * 1 := by
      have hcc : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
      have := mul_le_mul_of_nonneg_left hcc hCs.le
      have := mul_le_mul this hr23 hrp23 (by positivity)
      linarith
    linarith
  have hup : s' ≤ 1 / 2 := by
    have h1 : lam c * sA ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hsA_le hlam0.le
      linarith only [this, hlamΦ, hlamM]
    have h2 : tauHatOf D P c y ≤ 1 / 2 := by
      rw [hŝ]
      have := mul_le_mul_of_nonneg_left hσ_le hlam0.le
      linarith only [this, hlamΦ, hlamM]
    rw [hs']
    linarith only [mul_le_mul_of_nonneg_left h1 hθ0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hθ1)]
  obtain ⟨hx0lo, hx0hi, hx0⟩ := htinv c hc_t s' hlow hup
  rw [hct]
  set x0 := tauHatInvOf D P c s' with hx0def
  have hKw : Kw / c ≤ lam c / (4 * (1 + c1K0)) := by
    rw [div_le_div_iff₀ hc0 (by positivity)]; linarith only [hcL']
  have hx0w : xiStar + Kw / c ≤ x0 := by linarith
  have hlip' : |x0 - y| ≤ 2 * |s' - tauHatOf D P c y| := by
    rcases le_total y x0 with hle | hle
    · have h1 := hlip c hc_w y x0 (by linarith only [hKc]) hle hx0hi
      rw [hx0] at h1
      rw [abs_of_nonneg (by linarith only [hle] : 0 ≤ x0 - y)]
      have h2 : s' - tauHatOf D P c y ≤ |s' - tauHatOf D P c y| := le_abs_self _
      linarith only [h1, h2]
    · have h1 := hlip c hc_w x0 y hx0w hle (by linarith only [hr1])
      rw [hx0] at h1
      rw [abs_of_nonpos (by linarith only [hle] : x0 - y ≤ 0)]
      have h2 : -(s' - tauHatOf D P c y) ≤ |s' - tauHatOf D P c y| := neg_le_abs _
      linarith only [h1, h2]
  have hdiff : |s' - tauHatOf D P c y| ≤ lam c * M * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) := by
    have e : s' - tauHatOf D P c y = θ * (lam c * (sA - σ)) := by
      rw [hs', hŝ]; ring
    rw [e, abs_mul, abs_of_nonneg hθ0, abs_mul, abs_of_pos hlam0]
    have h1 : |sA - σ| ≤ |sA - Φ| + |σ - Φ| := by
      calc |sA - σ| = |(sA - Φ) - (σ - Φ)| := by ring_nf
        _ ≤ |sA - Φ| + |σ - Φ| := abs_sub _ _
    have h2 : |sA - Φ| + |σ - Φ| ≤ M * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) := by
      have a1 : 50000 * a ^ (-(4 / 3) : ℝ) ≤ M * a ^ (-(4 / 3) : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hrp43
      have a2 : Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) ≤ M * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hCsM (mul_nonneg hc23 hrp23)
        linarith only [this]
      have hu1 : |σ - Φ| ≤ Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) := hsu
      have e : M * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) =
          M * a ^ (-(4 / 3) : ℝ) + M * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) := by ring
      rw [e]
      linarith only [hAi, hu1, a1, a2]
    have h3 : θ * (lam c * |sA - σ|) ≤ lam c * |sA - σ| := by
      have h4 := mul_nonneg hlam0.le (abs_nonneg (sA - σ))
      nlinarith only [h4, hθ1]
    calc θ * (lam c * |sA - σ|) ≤ lam c * |sA - σ| := h3
      _ ≤ lam c * (M * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hlam0.le
      _ = _ := by ring
  calc |x0 - y| ≤ 2 * |s' - tauHatOf D P c y| := hlip'
    _ ≤ 2 * (lam c * M * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) := by linarith only [hdiff]
    _ = _ := by ring

/-- **Taper bound, `j = 0`**, Virasoro instance of `taperOf_zeroth`. -/
theorem taper_zeroth (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) →
      |chiTilde P c a - chiSh P c a| ≤
        C * lam c * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) := by
  obtain ⟨C, hC, c1, hc1, h⟩ := taperOf_zeroth virasoroOuterTipDatum P hν
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_bounds P
  refine ⟨C, hC, max c1 c1q, hc1.trans (le_max_left _ _), fun c hc a ha haN => ?_⟩
  rw [← chiTildeOf_virasoro P c a (hq c ((le_max_right _ _).trans hc) a ha).1.le]
  exact h c ((le_max_left _ _).trans hc) a ha haN

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.taperOf_zeroth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms taperOf_zeroth

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.taper_zeroth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms taper_zeroth

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
