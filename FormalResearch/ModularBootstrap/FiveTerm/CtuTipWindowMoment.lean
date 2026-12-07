module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowBase
public import FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowMomentCore
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartPsi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Tip

/-!
# `ctu:tip-window` (4): the first moment `∫_{ξ_*}^{χ_1^sh} (y - ξ_*) dM_c = λ m(s₀(0)) + O(λ² + λ/c)`

The tip expansion of the slit phase `δφ_δ(ξ_* + r) = 3π k_tip Ψ_δ(0) √r + O(r^{3/2})` (`dphi_tip_expansion`, from the Langer chart
`τ = r + O(r²)` and the bounds of `Ψ_δ` on `|τ| < τ_0/2`), the same for the unshifted count `c N`, and the abstract moment core
`CtuTipWindowMomentCore.moment_core` give the statement for `M_c` and for `c N` with its equal-count cut.  Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowFrozen
  FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowStatement

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowMoment

lemma rpow_three_half_eq {r : ℝ} (hr : 0 ≤ r) : r ^ (3 / 2 : ℝ) = r * √r := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hr (by norm_num)]
  norm_num

set_option maxHeartbeats 1000000 in
/-- **Tip expansion of the slit phase.** -/
theorem dphi_tip_expansion (D : OuterTipDatum) : ∃ C0 Kd r1 : ℝ, 0 < C0 ∧ 0 < Kd ∧ 0 < r1 ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → |UpperE0.psiDeltaOf D δ 0| ≤ C0 ∧ ∀ r : ℝ, 0 < r → r ≤ r1 →
      |D.dphi δ (xiStar + r) - 3 * π * kTip * UpperE0.psiDeltaOf D δ 0 * r ^ (1 / 2 : ℝ)| ≤ Kd * r ^ (3 / 2 : ℝ) := by
  obtain ⟨τ0, M, hτ0, hM, hψ⟩ := UpperE7.psiDeltaOf_near_zero D (UpperE0.e0Of D)
  obtain ⟨-, τ1, C, hτ1, hC, hE⟩ := UpperE0.e0Of D
  have hk := kTip_pos
  have hpi := Real.pi_pos
  have hc1 := c1K0_pos
  set a : ℝ := 2 * c1K0 / 3 with ha
  have ha0 : 0 < a := by positivity
  set τ' : ℝ := min (τ0 / 4) (1 / (4 * a)) with hτ'
  have hτ'0 : 0 < τ' := lt_min (by positivity) (by positivity)
  have hτ'1 : τ' ≤ τ0 / 4 := min_le_left _ _
  have hτ'2 : a * τ' ≤ 1 / 4 := by
    have : τ' ≤ 1 / (4 * a) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hbound : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → |UpperE0.psiDeltaOf D δ 0| ≤ C := by
    intro δ hδ0 hδ1
    obtain ⟨⟨Ψc, -, hreal, hbd, -⟩, -⟩ := hE δ hδ0 hδ1
    have h0 := hbd 0 (by simpa using hτ1)
    have := hreal 0 (by simpa using hτ1)
    simp only [Complex.ofReal_zero] at this
    rw [this] at h0
    simpa [Complex.norm_real] using h0
  refine ⟨C, 3 * π * kTip * (8 / 3 * M + C * a) + 1, 3 / 4 * τ', hC, by positivity, by positivity,
    fun δ hδ0 hδ1 => ⟨hbound δ hδ0 hδ1, fun r hr0 hrr => ?_⟩⟩
  · obtain ⟨hcont, hder⟩ := hψ δ hδ0 hδ1
    set Ψ := UpperE0.psiDeltaOf D δ with hΨ
    have hx : xiStar < xiStar + r := by linarith
    set τ := langerTau (xiStar + r) with hτdef
    have hτ0' : 0 < τ := langerTau_pos_of_gt hx
    have hinv : langerTauInv τ = xiStar + r := langerTauInv_langerTau hx.le
    obtain ⟨he1, he2⟩ := langerTauInv_expansion hτ0'.le
    rw [hinv] at he1 he2
    have hτr : r ≤ τ := by linarith
    have hτa : τ - r ≤ a * τ ^ 2 := by rw [ha]; linarith
    -- `τ ≤ τ'`
    have hτle : τ ≤ τ' := by
      by_contra hcon
      push Not at hcon
      have hlt : langerTauInv τ' < langerTauInv τ :=
        langerTauInv_strictMonoOn (Set.mem_Ici.2 hτ'0.le) (Set.mem_Ici.2 hτ0'.le) hcon
      obtain ⟨-, hup⟩ := langerTauInv_expansion hτ'0.le
      rw [hinv] at hlt
      have : xiStar + 3 / 4 * τ' ≤ langerTauInv τ' := by nlinarith [mul_pos ha0 hτ'0]
      linarith
    have hτ43 : τ ≤ 4 / 3 * r := by nlinarith [mul_pos ha0 hτ0']
    have hτ2 : τ < τ0 / 2 := by linarith
    -- the phase in the chart
    have hphase : D.dphi δ (xiStar + r) = 3 * π * kTip * √τ * Ψ τ := by
      have h1 : Ψ τ = D.dphi δ (langerTauInv τ) / (3 * π * kTip * √τ) := by
        simp only [hΨ, UpperE0.psiDeltaOf, hτ0', ↓reduceIte]
      rw [h1, hinv]
      have : 3 * π * kTip * √τ ≠ 0 := by
        have := Real.sqrt_pos.mpr hτ0'; positivity
      field_simp
    -- `Ψ τ - Ψ 0`
    have hΨ0 : |Ψ τ - Ψ 0| ≤ M * τ := by
      have hd : ∀ y ∈ Icc (0 : ℝ) τ, HasDerivWithinAt Ψ (deriv Ψ y) (Icc 0 τ) y := by
        intro y hy
        obtain ⟨d, hd, -⟩ := hder y (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2])
        exact (hd.differentiableAt.hasDerivAt.hasDerivWithinAt).congr_deriv (by rw [hd.deriv])
      have hb : ∀ y ∈ Icc (0 : ℝ) τ, ‖deriv Ψ y‖ ≤ M := by
        intro y hy
        obtain ⟨d, hd, hdM⟩ := hder y (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2])
        rw [hd.deriv, Real.norm_eq_abs]; exact hdM
      have := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
        (left_mem_Icc.2 hτ0'.le) (right_mem_Icc.2 hτ0'.le)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hτ0'] at this
      linarith
    have hΨb : |Ψ 0| ≤ C := hbound δ hδ0 hδ1
    have hsr : √r ≤ √τ := Real.sqrt_le_sqrt hτr
    have hsr0 : 0 < √r := Real.sqrt_pos.mpr hr0
    have hst : √τ ≤ 2 * √r := by
      have : √τ ≤ √(4 * r) := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
      exact this
    have hdiff : √τ - √r ≤ a * r * √r := by
      obtain ⟨u, hu0, hru⟩ : ∃ u : ℝ, 0 < u ∧ r = u ^ 2 := ⟨√r, hsr0, (Real.sq_sqrt hr0.le).symm⟩
      have hu : √r = u := by rw [hru, Real.sqrt_sq hu0.le]
      have e : (√τ - √r) * (√τ + √r) = τ - r := by
        have h1 := Real.sq_sqrt hτ0'.le
        have h2 := Real.sq_sqrt hr0.le
        nlinarith
      have hq : τ - r ≤ a * (16 / 9) * r ^ 2 := by
        have h4 : a * τ ^ 2 ≤ a * (4 / 3 * r) ^ 2 := by gcongr
        nlinarith
      have h3 : (√τ - √r) * (2 * √r) ≤ τ - r := by
        rw [← e]
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [hu] at h3 ⊢
      rw [hru] at hq ⊢
      have h5 : (√τ - u) * (2 * u) ≤ (a * (8 / 9) * u ^ 3) * (2 * u) := by
        nlinarith
      have := le_of_mul_le_mul_right h5 (by positivity)
      nlinarith [mul_pos ha0 (pow_pos hu0 3)]
    rw [hphase, rpow_three_half_eq hr0.le, ← Real.sqrt_eq_rpow]
    have e1 : 3 * π * kTip * √τ * Ψ τ - 3 * π * kTip * Ψ 0 * √r =
        3 * π * kTip * (√τ * (Ψ τ - Ψ 0) + Ψ 0 * (√τ - √r)) := by ring
    rw [e1, abs_mul, abs_of_pos (by positivity : 0 < 3 * π * kTip)]
    have e2 : |√τ * (Ψ τ - Ψ 0) + Ψ 0 * (√τ - √r)| ≤ (8 / 3 * M + C * a) * (r * √r) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg τ)]
      have t1 : √τ * |Ψ τ - Ψ 0| ≤ (2 * √r) * (M * (4 / 3 * r)) := by
        apply mul_le_mul hst (hΨ0.trans (by nlinarith)) (abs_nonneg _) (by positivity)
      have t2 : |Ψ 0| * |√τ - √r| ≤ C * (a * r * √r) := by
        apply mul_le_mul hΨb (by rw [abs_of_nonneg (by linarith)]; exact hdiff) (abs_nonneg _) hC.le
      nlinarith [t1, t2, mul_pos hsr0 hr0]
    have : 3 * π * kTip * (8 / 3 * M + C * a) ≤ 3 * π * kTip * (8 / 3 * M + C * a) + 1 := by linarith
    calc 3 * π * kTip * |√τ * (Ψ τ - Ψ 0) + Ψ 0 * (√τ - √r)|
        ≤ 3 * π * kTip * ((8 / 3 * M + C * a) * (r * √r)) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = 3 * π * kTip * (8 / 3 * M + C * a) * (r * √r) := by ring
      _ ≤ (3 * π * kTip * (8 / 3 * M + C * a) + 1) * (r * √r) :=
          mul_le_mul_of_nonneg_right this (by positivity)

/-- `m` is Lipschitz at `0`: `|m(h) - m(0)| ≤ 230 |h|` for `|h| ≤ 1/6`. -/
lemma frozenMoment_lip {h : ℝ} (hh : |h| ≤ 1 / 6) : |frozenMoment h - frozenMoment 0| ≤ 230 * |h| := by
  have h0 : |(0 : ℝ)| ≤ 1 / 6 := by simp
  obtain ⟨s, hs1, hs2, hse, hcut⟩ := frozenCut_spec hh
  obtain ⟨s0, hs01, hs02, hse0, hcut0⟩ := frozenCut_spec h0
  have hm : frozenMoment h = 3 / 4 * s ^ 2 - 2 / 5 * s ^ 5 - h * s ^ 3 := by
    unfold frozenMoment; rw [hcut, frozenMom_sq h (by linarith)]
  have hm0 : frozenMoment 0 = 3 / 4 * s0 ^ 2 - 2 / 5 * s0 ^ 5 - 0 * s0 ^ 3 := by
    unfold frozenMoment; rw [hcut0, frozenMom_sq 0 (by linarith)]
  -- `|s - s0| ≤ 6 |h|`
  have hss : |s - s0| ≤ 6 * |h| := by
    have e : s ^ 3 - s0 ^ 3 = -(3 / 2 * h * s) := by
      have : s0 ^ 3 = 3 / 4 := by linarith [hse0]
      linarith
    have habs : |s ^ 3 - s0 ^ 3| ≤ 3 * |h| := by
      rw [e, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos (by linarith : 0 < s)]
      nlinarith [abs_nonneg h]
    rcases le_total s0 s with hle | hle
    · have := CtuTipWindowMomentCore.cubic_mono' h0 hs01 hle
      rw [abs_of_nonneg (by linarith : 0 ≤ s - s0)]
      have h2 : s ^ 3 - s0 ^ 3 ≤ |s ^ 3 - s0 ^ 3| := le_abs_self _
      linarith
    · have := CtuTipWindowMomentCore.cubic_mono' h0 hs1 hle
      rw [abs_of_nonpos (by linarith : s - s0 ≤ 0)]
      have h2 : -(s ^ 3 - s0 ^ 3) ≤ |s ^ 3 - s0 ^ 3| := neg_le_abs _
      linarith
  have hb := CtuTipWindowMomentCore.bracket_bound h0 hs1 hs2 hs01 hs02
  have e1 : (3 / 4 * s ^ 2 - 2 / 5 * s ^ 5 - h * s ^ 3) - (3 / 4 * s0 ^ 2 - 2 / 5 * s0 ^ 5 - 0 * s0 ^ 3) =
      -(h * s ^ 3) + ((3 / 4 * s ^ 2 - 2 / 5 * s ^ 5 - 0 * s ^ 3) - (3 / 4 * s0 ^ 2 - 2 / 5 * s0 ^ 5 - 0 * s0 ^ 3)) := by
    ring
  rw [hm, hm0, e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_pos (pow_pos (by linarith : 0 < s) 3)]
  have : s ^ 3 ≤ 8 := by nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ s) hs2 3]
  nlinarith [abs_nonneg h, abs_nonneg (s - s0), mul_le_mul_of_nonneg_left this (abs_nonneg h)]

lemma sqrt_cube_eq {x : ℝ} (hx : 0 < x) : (√x) ^ 3 = x ^ (3 / 2 : ℝ) := by
  have h2 : x = (√x) ^ 2 := (Real.sq_sqrt hx.le).symm
  conv_rhs => rw [h2]
  rw [sq_rpow_three_half (Real.sqrt_nonneg x)]

/-- `c k L³ = 1` for `L = √λ`. -/
lemma sqrt_lam_scaling {c : ℝ} (hc : 0 < c) : c * kTip * (√(lam c)) ^ 3 = 1 := by
  rw [sqrt_cube_eq (lam_pos hc), lam_rpow_three_half hc]
  have := kTip_pos
  field_simp

set_option maxHeartbeats 1000000 in
/-- **The first moment against `dM_c` and the frozen model** (`ctu:tip-window` (4)), over `D : OuterTipDatum`. -/
theorem tip_moment_shifted (D : OuterTipDatum) (P : CutoffParams) : ∃ K c1 : ℝ, 0 < K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    |(∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), (y - xiStar) * deriv (McOf D.toOuterStripDatum P c) y) -
        lam c * frozenMoment (UpperE0.psiDeltaOf D (delta P c) 0 / (lam c * c))| ≤ K * (lam c ^ 2 + lam c / c) := by
  obtain ⟨C0, Kd, r1, hC0, hKd, hr1, hdp⟩ := dphi_tip_expansion D
  obtain ⟨c1a, hc1a, hchi⟩ := tipWindow_chi1 D.toOuterStripDatum P
  have hk := kTip_pos
  have hpi := Real.pi_pos
  have hc1K := c1K0_pos
  have hKδ := P.Kδ_pos
  set K : ℝ := 2500 * c1K0 + 2500 * (Kd / (2 * π)) / kTip + 1 with hK
  have e1 : ∀ᶠ c : ℝ in atTop, lam c < r1 / 4 := tendsto_lam.eventually (gt_mem_nhds (by positivity))
  have e2 : ∀ᶠ c : ℝ in atTop, C0 * kTip * √(lam c) ≤ 1 / 6 := by
    have : Tendsto (fun c : ℝ => C0 * kTip * √(lam c)) atTop (𝓝 (C0 * kTip * √0)) :=
      ((Real.continuous_sqrt.tendsto 0).comp tendsto_lam).const_mul _
    rw [Real.sqrt_zero, mul_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨c2, hc2⟩ := eventually_atTop.mp (e1.and e2)
  refine ⟨K, max c1a (max c2 ((16 * P.Kδ) ^ 2 + 1)), by positivity,
    le_trans hc1a (le_max_left _ _), fun c hc => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hc2' : c2 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  obtain ⟨hlr1, hlC⟩ := hc2 c hc2'
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hcK
  obtain ⟨hΨ0b, hdexp⟩ := hdp (delta P c) hδ0 hδ1
  obtain ⟨hlo, hhi⟩ := hchi c hca
  obtain ⟨hlt, hM1, -⟩ := chiShOf_spec D.toOuterStripDatum P hc0 (le_refl (1 : ℝ))
  have hl0 := lam_pos hc0
  set L := √(lam c) with hL
  have hL0 : 0 < L := Real.sqrt_pos.mpr hl0
  have hL2 : L ^ 2 = lam c := Real.sq_sqrt hl0.le
  have hcl := sqrt_lam_scaling hc0
  rw [← hL] at hcl
  set Ψ0 := UpperE0.psiDeltaOf D (delta P c) 0 with hΨ0
  set R := chiShOf D.toOuterStripDatum P c 1 - xiStar with hR
  have hxR : xiStar + R = chiShOf D.toOuterStripDatum P c 1 := by rw [hR]; ring
  have hh : |Ψ0 * kTip * L| ≤ 1 / 6 := by
    rw [abs_mul, abs_mul, abs_of_pos hk, abs_of_pos hL0]
    calc |Ψ0| * kTip * L ≤ C0 * kTip * L := by gcongr
      _ ≤ 1 / 6 := hlC
  have hden : lam c * c ≠ 0 := by positivity
  have hhE : Ψ0 / (lam c * c) = Ψ0 * kTip * L := by
    rw [← hL2]
    have : c * kTip * L ^ 3 = 1 := hcl
    field_simp
    linear_combination (-Ψ0) * this
  have hcore := CtuTipWindowMomentCore.moment_core (k := kTip) (c := c) (L := L) (R := R) (Ψ0 := Ψ0)
    (A := kTip * c1K0) (B := Kd / (2 * π)) (ξ := xiStar) (M := McOf D.toOuterStripDatum P c)
    (M' := deriv (McOf D.toOuterStripDatum P c)) hk hc0 hL0 hcl hh (by rw [hL2]; linarith) (by rw [hL2]; linarith)
    (by positivity) (by positivity)
    (by
      refine (continuousOn_McOf D.toOuterStripDatum P c).mono (fun y hy => ?_)
      exact hy.1)
    (fun y hy => (hasDerivAt_McOf D.toOuterStripDatum P c hy.1).differentiableAt.hasDerivAt)
    (by rw [hxR]; exact UpperE2.integrableOn_deriv_McOf_Ioc D.toOuterStripDatum P rfl hδ0 hδ1)
    (by rw [hxR]; rw [hM1]; norm_num)
    (fun r hr => by
      obtain ⟨hr0, hrR⟩ := hr
      have hrr1 : r ≤ r1 := by rw [hR] at hrR; linarith
      have hb := hdexp r hr0 hrr1
      obtain ⟨hN1, hN2⟩ := cumulN_bounds hr0.le
      have h32 : r ^ (3 / 2 : ℝ) * r = r ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_add_one hr0.ne']; norm_num
      unfold McOf
      have e : c * cumulN (xiStar + r) + D.dphi (delta P c) (xiStar + r) / (2 * π) -
          (c * kTip * r ^ (3 / 2 : ℝ) + 3 / 2 * kTip * Ψ0 * r ^ (1 / 2 : ℝ)) =
          (c * cumulN (xiStar + r) - c * kTip * r ^ (3 / 2 : ℝ)) +
            (D.dphi (delta P c) (xiStar + r) - 3 * π * kTip * Ψ0 * r ^ (1 / 2 : ℝ)) / (2 * π) := by
        field_simp; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have t1 : |c * cumulN (xiStar + r) - c * kTip * r ^ (3 / 2 : ℝ)| ≤ kTip * c1K0 * c * r ^ (5 / 2 : ℝ) := by
        rw [abs_of_nonneg (by nlinarith [hN1])]
        have := mul_le_mul_of_nonneg_left hN2 hc0.le
        rw [← h32]
        nlinarith [this]
      have t2 : |(D.dphi (delta P c) (xiStar + r) - 3 * π * kTip * Ψ0 * r ^ (1 / 2 : ℝ)) / (2 * π)| ≤
          Kd / (2 * π) * r ^ (3 / 2 : ℝ) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hb (by positivity)
      linarith)
  rw [hhE, ← hxR, ← hL2]
  refine hcore.trans ?_
  have hLc : 0 ≤ L ^ 2 / c := by positivity
  have e : 2500 / kTip * (kTip * c1K0 * L ^ 4 + Kd / (2 * π) * L ^ 2 / c) =
      2500 * c1K0 * L ^ 4 + 2500 * (Kd / (2 * π)) / kTip * (L ^ 2 / c) := by
    field_simp
  rw [e]
  have h4 : 0 ≤ L ^ 4 := by positivity
  have hk1 : 0 ≤ 2500 * (Kd / (2 * π)) / kTip := by positivity
  have : (L ^ 2) ^ 2 = L ^ 4 := by ring
  rw [this, hK]
  nlinarith [mul_nonneg hc1K.le h4, mul_nonneg hk1 hLc, mul_nonneg h4 (by norm_num : (0 : ℝ) ≤ 1), hLc]

/-- **The unshifted moment** `∫_{ξ_*}^{y_0} (y - ξ_*) d(cN) = λ m(0) + O(λ²)` with the equal-count cut `c N(y_0) = 3/4`. -/
theorem tip_moment_unshifted : ∃ K c1 : ℝ, 0 < K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∃ y0 : ℝ, xiStar < y0 ∧
    c * cumulN y0 = 3 / 4 ∧
    |(∫ y in Ioc xiStar y0, (y - xiStar) * (c * rhoU y / 2)) - lam c * frozenMoment 0| ≤ K * lam c ^ 2 := by
  have hk := kTip_pos
  have hc1K := c1K0_pos
  have e1 : ∀ᶠ c : ℝ in atTop, lam c < 1 / (2 * c1K0) :=
    tendsto_lam.eventually (gt_mem_nhds (by positivity))
  obtain ⟨c2, hc2⟩ := eventually_atTop.mp e1
  refine ⟨2500 * c1K0 + 1, max c2 1, by positivity, le_max_right _ _, fun c hc => ?_⟩
  have hcc2 : c2 ≤ c := (le_max_left _ _).trans hc
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos hc0
  have hlc := hc2 c hcc2
  have hl32 := lam_rpow_three_half hc0
  obtain ⟨hy0, hy1⟩ := chiQuantile_spec hc0 (by norm_num : (1 / 4 : ℝ) ≤ 1)
  set y0 := chiQuantile c 1 with hy0def
  have hy1' : c * cumulN y0 = 3 / 4 := by rw [hy1]; norm_num
  have hgt : xiStar < y0 := by
    refine lt_of_le_of_ne hy0 fun h => ?_
    rw [← h, cumulN_xiStar] at hy1'
    linarith
  set R := y0 - xiStar with hR
  have hR0 : 0 < R := sub_pos.mpr hgt
  have hy0R : y0 = xiStar + R := by rw [hR]; ring
  obtain ⟨hN1, hN2⟩ := cumulN_bounds hR0.le
  rw [← hy0R] at hN1 hN2
  have hckl : c * kTip * lam c ^ (3 / 2 : ℝ) = 1 := by
    rw [hl32]; field_simp
  -- `R ≤ λ`
  have hRle : R ≤ lam c := by
    have h1 : c * kTip * R ^ (3 / 2 : ℝ) ≤ 3 / 4 := by
      have := mul_le_mul_of_nonneg_left hN1 hc0.le
      nlinarith [this]
    have h2 : R ^ (3 / 2 : ℝ) ≤ lam c ^ (3 / 2 : ℝ) := by
      have hck : 0 < c * kTip := by positivity
      have : c * kTip * R ^ (3 / 2 : ℝ) ≤ c * kTip * lam c ^ (3 / 2 : ℝ) := by rw [hckl]; linarith
      exact le_of_mul_le_mul_left this hck
    exact (Real.rpow_le_rpow_iff hR0.le hl0.le (by norm_num)).mp h2
  -- `λ/4 ≤ R`
  have hRge : lam c / 4 ≤ R := by
    have hfac : 1 + c1K0 * R ≤ 3 / 2 := by
      have : c1K0 * R ≤ c1K0 * lam c := mul_le_mul_of_nonneg_left hRle hc1K.le
      have h3 : c1K0 * lam c < 1 / 2 := by
        have := mul_lt_mul_of_pos_left hlc hc1K
        calc c1K0 * lam c < c1K0 * (1 / (2 * c1K0)) := this
          _ = 1 / 2 := by field_simp
      linarith
    have h1 : 3 / 4 ≤ c * kTip * R ^ (3 / 2 : ℝ) * (3 / 2) := by
      have h2 := mul_le_mul_of_nonneg_left hN2 hc0.le
      have h3 : c * (kTip * R ^ (3 / 2 : ℝ) * (1 + c1K0 * R)) ≤ c * (kTip * R ^ (3 / 2 : ℝ) * (3 / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac (by positivity)) hc0.le
      nlinarith [h2, h3]
    have h4 : (lam c / 4) ^ (3 / 2 : ℝ) ≤ R ^ (3 / 2 : ℝ) := by
      have h8 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          show (2 : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      rw [Real.div_rpow hl0.le (by norm_num), h8]
      have hck : 0 < c * kTip := by positivity
      have : c * kTip * (lam c ^ (3 / 2 : ℝ) / 8) ≤ c * kTip * R ^ (3 / 2 : ℝ) := by
        rw [mul_div_assoc', hckl] at *
        nlinarith [h1, hckl]
      exact le_of_mul_le_mul_left this hck
    exact (Real.rpow_le_rpow_iff (by positivity) hR0.le (by norm_num)).mp h4
  -- the core
  set L := √(lam c) with hL
  have hL0 : 0 < L := Real.sqrt_pos.mpr hl0
  have hL2 : L ^ 2 = lam c := Real.sq_sqrt hl0.le
  have hcl := sqrt_lam_scaling hc0
  rw [← hL] at hcl
  refine ⟨y0, hgt, hy1', ?_⟩
  have hcore := CtuTipWindowMomentCore.moment_core (k := kTip) (c := c) (L := L) (R := R) (Ψ0 := 0)
    (A := kTip * c1K0) (B := 0) (ξ := xiStar) (M := fun y => c * cumulN y)
    (M' := fun y => c * rhoU y / 2) hk hc0 hL0 hcl (by simp) (by rw [hL2]; exact hRge)
    (by rw [hL2]; linarith) (by positivity) le_rfl
    (by
      refine (continuousOn_const.mul continuousOn_cumulN).mono (fun y hy => ?_)
      exact hy.1)
    (fun y hy => ((hasDerivAt_cumulN hy.1).const_mul c).congr_deriv (by ring))
    (by
      have h0 : IntegrableOn rhoU (Icc xiStar (xiStar + R)) :=
        (continuousOn_rhoU.mono (fun y (hy : y ∈ Icc xiStar (xiStar + R)) =>
          show y ∈ Ici xiStar from hy.1)).integrableOn_Icc
      exact (((h0.mono_set Ioc_subset_Icc_self).const_mul c).div_const 2))
    (by show c * cumulN (xiStar + R) = 3 / 4; rw [← hy0R]; exact hy1')
    (fun r hr => by
      obtain ⟨hr0, hrR⟩ := hr
      obtain ⟨hN1, hN2⟩ := cumulN_bounds hr0.le
      have h32 : r ^ (3 / 2 : ℝ) * r = r ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_add_one hr0.ne']; norm_num
      have : |c * cumulN (xiStar + r) - c * kTip * r ^ (3 / 2 : ℝ)| ≤ kTip * c1K0 * c * r ^ (5 / 2 : ℝ) := by
        rw [abs_of_nonneg (by nlinarith [hN1])]
        have := mul_le_mul_of_nonneg_left hN2 hc0.le
        rw [← h32]
        nlinarith [this]
      simpa using this.trans (by linarith))
  simp only [zero_mul] at hcore
  rw [← hy0R] at hcore
  rw [← hL2]
  refine hcore.trans ?_
  have e : 2500 / kTip * (kTip * c1K0 * L ^ 4 + 0 / c) = 2500 * c1K0 * L ^ 4 := by
    rw [zero_div, add_zero]; field_simp
  rw [e]
  have : (L ^ 2) ^ 2 = L ^ 4 := by ring
  rw [this]
  nlinarith [pow_nonneg hL0.le 4]

/-- **`ctu:tip-window` (4), the first moment** (shifted versus frozen model, and versus the unshifted moment), over
`D : OuterTipDatum`: with `h = s₀(0) = Ψ_δ(0)/(λ c)`,
`|∫_{ξ_*}^{χ_1^sh} (y - ξ_*) dM_c - λ m(h)| ≤ K (λ² + λ/c)`, and for the equal-count cut `y_0` of `c N`
(`c N(y_0) = 3/4`) `|∫_{ξ_*}^{χ_1^sh} (y - ξ_*) dM_c - ∫_{ξ_*}^{y_0} (y - ξ_*) d(c N)| ≤ K/c`. -/
theorem tip_moment_clauses (D : OuterTipDatum) (P : CutoffParams) : ∃ K c1 : ℝ, 0 < K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    |(∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), (y - xiStar) * deriv (McOf D.toOuterStripDatum P c) y) -
        lam c * frozenMoment (UpperE0.psiDeltaOf D (delta P c) 0 / (lam c * c))| ≤ K * (lam c ^ 2 + lam c / c) ∧
    ∃ y0 : ℝ, xiStar < y0 ∧ c * cumulN y0 = 3 / 4 ∧
      |(∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), (y - xiStar) * deriv (McOf D.toOuterStripDatum P c) y) -
          ∫ y in Ioc xiStar y0, (y - xiStar) * (c * rhoU y / 2)| ≤ K / c := by
  obtain ⟨K1, c1a, hK1, hc1a, h1⟩ := tip_moment_shifted D P
  obtain ⟨K2, c1b, hK2, hc1b, h2⟩ := tip_moment_unshifted
  obtain ⟨C0, Kd, r1, hC0, hKd, hr1, hdp⟩ := dphi_tip_expansion D
  have hk := kTip_pos
  have hKδ := P.Kδ_pos
  have e1 : ∀ᶠ c : ℝ in atTop, lam c ≤ 1 := tendsto_lam.eventually (ge_mem_nhds (by norm_num))
  have e2 : ∀ᶠ c : ℝ in atTop, C0 * kTip * √(lam c) ≤ 1 / 6 := by
    have : Tendsto (fun c : ℝ => C0 * kTip * √(lam c)) atTop (𝓝 (C0 * kTip * √0)) :=
      ((Real.continuous_sqrt.tendsto 0).comp tendsto_lam).const_mul _
    rw [Real.sqrt_zero, mul_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨c3, hc3⟩ := eventually_atTop.mp (e1.and e2)
  refine ⟨K1 + K1 * (1 / kTip + 1) + 230 * C0 + K2 / kTip + 1,
    max (max c1a c1b) (max c3 ((16 * P.Kδ) ^ 2 + 1)), by positivity,
    le_trans hc1a ((le_max_left _ _).trans (le_max_left _ _)), fun c hc => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcb : c1b ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc3' : c3 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  obtain ⟨hl1, hlC⟩ := hc3 c hc3'
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hcK
  obtain ⟨hΨ0b, -⟩ := hdp (delta P c) hδ0 hδ1
  have hl0 := lam_pos hc0
  set L := √(lam c) with hL
  have hL0 : 0 < L := Real.sqrt_pos.mpr hl0
  have hL2 : L ^ 2 = lam c := Real.sq_sqrt hl0.le
  have hcl : c * kTip * L ^ 3 = 1 := sqrt_lam_scaling hc0
  have hL1 : L ≤ 1 := by rw [hL]; exact Real.sqrt_le_one.mpr hl1 |>.trans_eq rfl
  set Ψ0 := UpperE0.psiDeltaOf D (delta P c) 0 with hΨ0
  set h := Ψ0 / (lam c * c) with hh
  have hhE : h = Ψ0 * kTip * L := by
    rw [hh, ← hL2]
    field_simp
    linear_combination (-Ψ0) * hcl
  have hhb : |h| ≤ 1 / 6 := by
    rw [hhE, abs_mul, abs_mul, abs_of_pos hk, abs_of_pos hL0]
    calc |Ψ0| * kTip * L ≤ C0 * kTip * L := by gcongr
      _ ≤ 1 / 6 := hlC
  obtain ⟨y0, hy0, hcy0, hI0⟩ := h2 c ((le_max_right _ _).trans (le_max_left _ _) |>.trans hc |> fun _ => hcb)
  have hI := h1 c hca
  have hlh : lam c * |h| ≤ C0 / c := by
    rw [hh, abs_div, abs_of_pos (mul_pos hl0 hc0)]
    have : lam c * (|Ψ0| / (lam c * c)) = |Ψ0| / c := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hΨ0b hc0.le
  have hlip := frozenMoment_lip hhb
  -- `λ² ≤ 1/(k c)` and `λ/c ≤ 1/c`
  have hl2 : lam c ^ 2 ≤ 1 / (kTip * c) := by
    have : L ^ 4 ≤ L ^ 3 := pow_le_pow_of_le_one hL0.le hL1 (by norm_num)
    have h3 : L ^ 3 = 1 / (kTip * c) := by field_simp; linarith
    rw [← hL2]
    calc (L ^ 2) ^ 2 = L ^ 4 := by ring
      _ ≤ L ^ 3 := this
      _ = _ := h3
  have hlc : lam c / c ≤ 1 / c := div_le_div_of_nonneg_right hl1 hc0.le
  have hKpos : 0 ≤ K1 * (1 / kTip + 1) + 230 * C0 + K2 / kTip := by positivity
  refine ⟨hI.trans ?_, y0, hy0, hcy0, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ K1 * (1 / kTip + 1) + 230 * C0 + K2 / kTip + 1 := by positivity
    linarith
  · have hsum : lam c ^ 2 + lam c / c ≤ 1 / (kTip * c) + 1 / c := add_le_add hl2 hlc
    have t1 : K1 * (lam c ^ 2 + lam c / c) ≤ K1 * (1 / kTip + 1) / c := by
      have e : K1 * (1 / (kTip * c) + 1 / c) = K1 * (1 / kTip + 1) / c := by field_simp
      rw [← e]; exact mul_le_mul_of_nonneg_left hsum hK1.le
    have t2 : K2 * lam c ^ 2 ≤ K2 / kTip / c := by
      have e : K2 * (1 / (kTip * c)) = K2 / kTip / c := by field_simp
      rw [← e]; exact mul_le_mul_of_nonneg_left hl2 hK2.le
    have t3 : lam c * (230 * |h|) ≤ 230 * C0 / c := by
      have := mul_le_mul_of_nonneg_left hlh (by norm_num : (0 : ℝ) ≤ 230)
      calc lam c * (230 * |h|) = 230 * (lam c * |h|) := by ring
        _ ≤ 230 * (C0 / c) := this
        _ = 230 * C0 / c := by ring
    have hmm : |lam c * frozenMoment h - lam c * frozenMoment 0| ≤ lam c * (230 * |h|) := by
      rw [← mul_sub, abs_mul, abs_of_pos hl0]
      exact mul_le_mul_of_nonneg_left hlip hl0.le
    have htri : |(∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), (y - xiStar) * deriv (McOf D.toOuterStripDatum P c) y) -
          ∫ y in Ioc xiStar y0, (y - xiStar) * (c * rhoU y / 2)| ≤
        |(∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), (y - xiStar) * deriv (McOf D.toOuterStripDatum P c) y) -
            lam c * frozenMoment h| +
          |lam c * frozenMoment h - lam c * frozenMoment 0| +
          |(∫ y in Ioc xiStar y0, (y - xiStar) * (c * rhoU y / 2)) - lam c * frozenMoment 0| := by
      have e : (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), (y - xiStar) * deriv (McOf D.toOuterStripDatum P c) y) -
          ∫ y in Ioc xiStar y0, (y - xiStar) * (c * rhoU y / 2) =
        ((∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), (y - xiStar) * deriv (McOf D.toOuterStripDatum P c) y) -
            lam c * frozenMoment h) +
          (lam c * frozenMoment h - lam c * frozenMoment 0) -
          ((∫ y in Ioc xiStar y0, (y - xiStar) * (c * rhoU y / 2)) - lam c * frozenMoment 0) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have := abs_add_le ((∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), (y - xiStar) * deriv (McOf D.toOuterStripDatum P c) y) -
            lam c * frozenMoment h) (lam c * frozenMoment h - lam c * frozenMoment 0)
      linarith
    have hK1c : 0 ≤ K1 / c := by positivity
    have e4 : (K1 + K1 * (1 / kTip + 1) + 230 * C0 + K2 / kTip + 1) / c =
        K1 * (1 / kTip + 1) / c + 230 * C0 / c + K2 / kTip / c + (K1 + 1) / c := by ring
    have hpos : 0 ≤ (K1 + 1) / c := by positivity
    linarith [htri, hI, t1, t2, t3, hmm, hI0, e4, hpos]

end FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowMoment
