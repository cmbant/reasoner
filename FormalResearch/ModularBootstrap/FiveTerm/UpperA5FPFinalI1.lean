module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPBudget3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPSizes
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPAJet
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRange
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSiteModel

/-! # A5 assembly: the `I1` bound from the site model

`i1_shifted` with `A`, `M = C_m`, `D = C_m λ²`, `η = C_m/c`, `α = 1 + λ c_Sm`, `β = -λ g₁/κ` and the size lemma `i1_budget`:
for `c` large and any `C²` amplitude `Au` equal to the comb weight on `(0,W]`, `|I1 - FP(Au, W)| ≤ K_I log c / c^{4/3}`.
Class: proved. -/

@[expose] public section

open Set Metric MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinalI1

open UpperA5FPBudget3 UpperA5FPI1 UpperA5FPJet UpperA5WindowFinitePart UpperDesign UpperA5WindowCombQuad
  FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

theorem i1_site_gen : ∃ K1 : ℝ, 0 < K1 ∧ ∀ (τ0 Cm wr B0 B1 B2 rs : ℝ), 0 < τ0 → 0 ≤ Cm → 0 < wr → 0 < B0 → 0 ≤ B1 → 0 ≤ B2 →
    0 < rs → ∃ KI c0 : ℝ, 0 ≤ KI ∧ ∀ (P : CutoffParams) {c W : ℝ} {e G : ℝ → ℝ} {A : ℂ → ℂ} {g1 Mw : ℝ} {σ cw : ℝ → ℝ} {hi : ℝ}, c0 ≤ c →
      wr * c ^ (2 / 3 : ℝ) ≤ W → W ≤ 7 * c ^ (2 / 3 : ℝ) → 3 ≤ W → ContDiff ℝ 2 e →
      B0 / (c * (lam c / kappaComb)) ≤ 1 / 4 → B1 / c ≤ 1 / 4 →
      (∀ w : ℝ, |w| ≤ W → |e w| ≤ B0 / (c * (lam c / kappaComb)) ∧ |deriv e w| ≤ B1 / c ∧
        |deriv (deriv e) w| ≤ B2 * (lam c / kappaComb) / c) →
      kappaComb * σ hi = W + e W → kappaComb * σ hi ≤ kappaComb * τ0 / (2 * lam c) / 8 →
      (∀ x ∈ Icc (xiStar - rs) (hi), HasDerivAt (σ) (deriv (σ) x) x ∧
        1 / (4 * lam c) ≤ deriv (σ) x) →
      ContinuousOn (deriv (σ)) (Icc (xiStar - rs) (hi)) →
      kappaComb * σ (xiStar - rs) ≤ -10 → 10 ≤ kappaComb * σ hi →
      kappaComb * rs / (8 * lam c) ≤ -(kappaComb * σ (xiStar - rs)) → xiStar - rs ≤ hi →
      0 ≤ Mw → Mw ≤ Cm → delta P c ≤ 1 →
      DifferentiableOn ℂ A (ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c))) →
      (∀ u ∈ ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)), ‖A u‖ ≤ Mw) →
      (∀ x ∈ Icc (xiStar - rs) (hi), A ((-(kappaComb * σ x) : ℝ) : ℂ) = ((cw x : ℝ) : ℂ)) →
      (∀ x ∈ Icc (xiStar - rs) (hi), |kappaComb * σ x| < kappaComb * τ0 / (2 * lam c)) →
      |g1 - g1GeoZero| ≤ Mw * delta P c →
      (∀ u ∈ ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)),
        ‖A u - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * u / (kappaComb : ℂ))‖ ≤ Mw * (lam c ^ 2 * (1 + ‖u‖ ^ 2) + c⁻¹)) →
      (∀ w ∈ Ioc (0 : ℝ) W, ∃ x ∈ Icc (xiStar - rs) (hi), x = langerTauInv (lam c / kappaComb * w) ∧
        kappaComb * σ x = w + e w) →
      ∀ Au : ℝ → ℝ, ContDiff ℝ 2 Au → (∀ w ∈ Ioc (0 : ℝ) W, Au w = cw (langerTauInv (lam c / kappaComb * w))) →
      |(∫ x in (xiStar - rs)..(hi), cw x * (fAiry ((-(kappaComb * σ x) : ℝ) : ℂ)).re *
            (kappaComb * deriv (σ) x)) - airyWindowFinitePart Au (Au 0) (deriv Au 0) W| ≤
        KI * (Real.log c / (c ^ (1 / 3 : ℝ)) ^ 4) := by
  obtain ⟨K1, hK1, hi1⟩ := i1_shifted
  refine ⟨K1, hK1, fun τ0 Cm wr B0 B1 B2 rs hτ0 hCm hwr hB0 hB1 hB2 hrs => ?_⟩
  have hβ := betaTip_pos
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  set Num : ℝ := 50 * Cm * kappaComb ^ 2 / betaTip ^ 2 + Cm with hNum
  set Dd0 : ℝ := 257 * Cm * kappaComb ^ 2 / betaTip ^ 2 + Cm with hDd0
  set Ab : ℝ := (|g1GeoZero| + Cm) / betaTip + Num / wr with hAbdef
  set Db : ℝ := 6 * Dd0 / wr ^ 2 with hDb
  obtain ⟨Kb, hKb0, hbud⟩ := i1_budget (M := Cm) (Rc := τ0 * betaTip / 2) (T0 := Cm) (Ab := Ab) (vlo := wr / 2)
    (Llo := (rs * betaTip / 8) ^ 2) (wlo := wr) (Db := Db) (Ke := B0 * betaTip) (B1 := B1) (B2 := B2 / betaTip) hCm (by positivity) hCm
    (by positivity) (by positivity) (by positivity) hwr (by positivity) (by positivity) hB1 (by positivity)
  have hev : ∀ᶠ c : ℝ in Filter.atTop, 8 ≤ 1 * c ^ (1 / 3 : ℝ) ∧ Real.log c ≤ c ^ (1 / 3 : ℝ) ∧
      1 / 4 ≤ wr / 2 * c ^ (2 / 3 : ℝ) ∧ 3 ≤ c := by
    filter_upwards [UpperA5FPSizes.rpow_ge (M := 8) (a := 1) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3),
      UpperA5FPSizes.log_le_rpow (by norm_num : (0 : ℝ) < 1 / 3),
      UpperA5FPSizes.rpow_ge (M := 1 / 4) (a := wr / 2) (by positivity) (by norm_num : (0 : ℝ) < 2 / 3),
      Filter.eventually_ge_atTop (3 : ℝ)] with c h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨c0, hc0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨K1 * Kb, c0, by positivity, ?_⟩
  intro P c W e G A g1 Mw σ cw hi hc hWlo hWhi hW3 he2 he0 hB1c heb hVhi hRb hσd hσc hσlo hσhi hLrs hlohi hMw0 hMwCm hδ1 hAd hAb
    hAid hσR hg1 hTay hX Au hAu2 hAuw
  obtain ⟨h8, hℓt, hw4, hc3⟩ := hc0 c hc
  rw [one_mul] at h8
  have hc0' : 0 < c := by linarith only [hc3]
  set t : ℝ := c ^ (1 / 3 : ℝ) with ht
  have ht1 : 1 ≤ t := by linarith only [h8]
  have ht0 : 0 < t := by linarith only [ht1]
  have hct : c = t ^ 3 := by rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hc0'.le]; norm_num
  have hct2 : c ^ (2 / 3 : ℝ) = t ^ 2 := by rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hc0'.le]; norm_num
  have hs : lam c / kappaComb = (betaTip * t ^ 2)⁻¹ := by rw [UpperA5FPRange.lam_div_kappa hc0', hct2]
  have hs0 : 0 < lam c / kappaComb := by rw [hs]; positivity
  have hl : lam c = kappaComb * (lam c / kappaComb) := by field_simp
  have hRpos : 0 < kappaComb * τ0 / (2 * lam c) := by
    have : 0 < lam c := by rw [hl]; positivity
    positivity
  have hRe : kappaComb * τ0 / (2 * lam c) = τ0 * betaTip / 2 * t ^ 2 := by
    rw [hl, hs]; field_simp
  have hlam : lam c = kappaComb / (betaTip * t ^ 2) := by rw [hl, hs]; field_simp
  have hWlo' : wr * t ^ 2 ≤ W := by rw [← hct2]; exact hWlo
  have hWhi' : W ≤ 7 * t ^ 2 := by rw [← hct2]; exact hWhi
  have hW0 : 0 < W := by linarith only [hW3]
  have hcs : c * (lam c / kappaComb) = t / betaTip := by rw [hs, hct]; field_simp
  have he0e : B0 / (c * (lam c / kappaComb)) = B0 * betaTip / t := by rw [hcs]; field_simp
  have hδ1e : B1 / c = B1 / t ^ 3 := by rw [← hct]
  have hδ2e : B2 * (lam c / kappaComb) / c = B2 / betaTip / t ^ 5 := by
    rw [hs, hct]; field_simp
  have he00 : 0 ≤ B0 / (c * (lam c / kappaComb)) := by positivity
  have heW : |e W| ≤ B0 / (c * (lam c / kappaComb)) := (heb W (by rw [abs_of_pos hW0])).1
  have heW4 : |e W| ≤ 1 / 4 := heW.trans he0
  have hVW : W - 1 / 4 ≤ kappaComb * σ hi ∧ kappaComb * σ hi ≤ W + 1 / 4 := by
    have := abs_le.mp heW4
    constructor <;> linarith only [hVhi, this.1, this.2]
  have hRa : 8 * (kappaComb * σ hi) ≤ kappaComb * τ0 / (2 * lam c) := by linarith only [hRb]
  have hTay' : ∀ u ∈ ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)),
      ‖A u - (((1 + lam c * cSmTip : ℝ) : ℂ)) - (((-(lam c * g1 / kappaComb) : ℝ) : ℂ)) * u‖ ≤ Cm * lam c ^ 2 * (1 + ‖u‖ ^ 2) + Cm / c := by
    intro u hu
    have h1 := hTay u hu
    have e1 : A u - (((1 + lam c * cSmTip : ℝ) : ℂ)) - (((-(lam c * g1 / kappaComb) : ℝ) : ℂ)) * u =
        A u - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * u / (kappaComb : ℂ)) := by
      push_cast; ring
    rw [e1]
    refine h1.trans ?_
    have hX : 0 ≤ lam c ^ 2 * (1 + ‖u‖ ^ 2) + c⁻¹ := by positivity
    calc Mw * (lam c ^ 2 * (1 + ‖u‖ ^ 2) + c⁻¹) ≤ Cm * (lam c ^ 2 * (1 + ‖u‖ ^ 2) + c⁻¹) :=
          mul_le_mul_of_nonneg_right hMwCm hX
      _ = Cm * lam c ^ 2 * (1 + ‖u‖ ^ 2) + Cm / c := by ring
  have hAuw' : ∀ w ∈ Ioc (0 : ℝ) W, Au w = (A ((-(w + e w) : ℝ) : ℂ)).re := by
    intro w hw
    obtain ⟨x, hx, hxinv, hxv⟩ := hX w hw
    rw [hAuw w hw, ← hxinv, ← hxv]
    have := hAid x hx
    rw [this]; simp
  have hmain := hi1 (A := A) (R := kappaComb * τ0 / (2 * lam c)) (M := Cm) (D := Cm * lam c ^ 2) (η := Cm / c) (κ := kappaComb)
    (α := (((1 + lam c * cSmTip : ℝ) : ℂ))) (β := (((-(lam c * g1 / kappaComb) : ℝ) : ℂ)))
    (σ := σ) (σ' := deriv σ) (wf := cw) (e := e) (Au := Au)
    (lo := xiStar - rs) (hi := hi) (W := W) (e0 := B0 / (c * (lam c / kappaComb))) (δ1 := B1 / c)
    (δ2 := B2 * (lam c / kappaComb) / c) hκ hRpos hlohi hAd (fun z hz => (hAb z hz).trans hMwCm) hTay'
    (by positivity) (by positivity) (fun x hx => (hσd x hx).1) hσc
    (fun x hx => lt_of_lt_of_le (by have : 0 < lam c := by rw [hl]; positivity
                                    positivity) (hσd x hx).2) hAid hσR hσlo hσhi (by linarith only [hRa, hσhi])
    (by linarith only [hW3]) (by linarith only [hVW.1, hRa, hσhi]) he2 he00 he0 (by positivity) hB1c (by positivity) (fun w hw => heb w (by rw [abs_of_nonneg hw.1]; exact hw.2))
    hVhi (hAu2.of_le (by norm_num)) hAuw'
  have hlog1 : 1 ≤ Real.log c := UpperA5FPSizes.one_le_log hc3
  have hVpos : 0 < kappaComb * σ hi := by linarith only [hσhi]
  have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht1]
  have hlam0 : 0 < lam c := by rw [hl]; positivity
  have hVlo : wr / 2 * t ^ 2 ≤ kappaComb * σ hi := by
    have h4 : 1 / 4 ≤ wr / 2 * t ^ 2 := by rw [← hct2]; exact hw4
    linarith only [hVW.1, hWlo', h4]
  have hVhi8 : kappaComb * σ hi ≤ 8 * t ^ 2 := by linarith only [hVW.2, hWhi', ht2]
  have hlogV : Real.log (kappaComb * σ hi) ≤ Real.log c := by
    refine Real.log_le_log hVpos ?_
    calc kappaComb * σ hi ≤ 8 * t ^ 2 := hVhi8
      _ ≤ t ^ 3 := by nlinarith only [h8, mul_nonneg (sub_nonneg.2 h8) (sq_nonneg t)]
      _ = c := hct.symm
  have hrt : |realTrace A 0| ≤ Cm := by
    have h1 : ‖A 0‖ ≤ Mw := by
      have := hAb 0 (mem_ball_self hRpos)
      exact this
    have h2 : |realTrace A 0| ≤ ‖A 0‖ := by
      unfold realTrace
      simpa using Complex.abs_re_le_norm (A 0)
    linarith only [h1, h2, hMwCm]
  have hWR : W < kappaComb * τ0 / (2 * lam c) := by linarith only [hVW.1, hRa, hσhi]
  obtain ⟨-, hjet⟩ := UpperA5FPAJet.A_jet (A := A) (R := kappaComb * τ0 / (2 * lam c)) (D := Cm * lam c ^ 2) (η := Cm / c) (W := W)
    (α := (((1 + lam c * cSmTip : ℝ) : ℂ))) (β := (((-(lam c * g1 / kappaComb) : ℝ) : ℂ))) hAd hTay' hW0 hWR
  have hA1 : |-(deriv A 0).re| ≤ Ab / t ^ 2 := by
    rw [abs_neg]
    have h1 : |(deriv A 0).re| ≤ ‖deriv A 0‖ := Complex.abs_re_le_norm _
    have h2 : ‖deriv A 0‖ ≤ ‖(((-(lam c * g1 / kappaComb) : ℝ) : ℂ))‖ + (Cm * lam c ^ 2 * (1 + W ^ 2) + Cm / c) / W := by
      have := norm_add_le (deriv A 0 - (((-(lam c * g1 / kappaComb) : ℝ) : ℂ))) (((-(lam c * g1 / kappaComb) : ℝ) : ℂ))
      rw [sub_add_cancel] at this
      linarith only [this, hjet]
    have hg : |g1| ≤ |g1GeoZero| + Cm := by
      have h5 := abs_sub_abs_le_abs_sub g1 g1GeoZero
      have h6 : Mw * delta P c ≤ Cm := (mul_le_of_le_one_right hMw0 hδ1).trans hMwCm
      linarith only [h5, hg1, h6]
    have h3 : ‖(((-(lam c * g1 / kappaComb) : ℝ) : ℂ))‖ ≤ (|g1GeoZero| + Cm) / betaTip / t ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_pos hlam0, abs_of_pos hκ]
      have e1 : lam c * |g1| / kappaComb = (lam c / kappaComb) * |g1| := by ring
      rw [e1, hs]
      calc (betaTip * t ^ 2)⁻¹ * |g1| ≤ (betaTip * t ^ 2)⁻¹ * (|g1GeoZero| + Cm) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
        _ = _ := by field_simp
    have hlam2 : lam c ^ 2 = kappaComb ^ 2 / (betaTip ^ 2 * t ^ 4) := by rw [hlam]; field_simp
    have hn : Cm * lam c ^ 2 * (1 + W ^ 2) + Cm / c ≤ Num := by
      have hW2 : 1 + W ^ 2 ≤ 50 * t ^ 4 := by nlinarith only [hWhi', hW0, pow_pos ht0 4, ht2, sq_nonneg (t ^ 2)]
      have h1 : Cm * lam c ^ 2 * (1 + W ^ 2) ≤ Cm * lam c ^ 2 * (50 * t ^ 4) :=
        mul_le_mul_of_nonneg_left hW2 (by positivity)
      have h2 : Cm * lam c ^ 2 * (50 * t ^ 4) = 50 * Cm * kappaComb ^ 2 / betaTip ^ 2 := by rw [hlam2]; field_simp
      have h3' : Cm / c ≤ Cm := div_le_self hCm (by linarith only [hc3])
      rw [hNum]; linarith only [h1, h2, h3']
    have h4 : (Cm * lam c ^ 2 * (1 + W ^ 2) + Cm / c) / W ≤ Num / wr / t ^ 2 := by
      have hNum0 : 0 ≤ Num := by positivity
      calc (Cm * lam c ^ 2 * (1 + W ^ 2) + Cm / c) / W ≤ Num / (wr * t ^ 2) :=
            div_le_div₀ hNum0 hn (by positivity) hWlo'
        _ = _ := by field_simp
    have e2 : Ab / t ^ 2 = (|g1GeoZero| + Cm) / betaTip / t ^ 2 + Num / wr / t ^ 2 := by rw [hAbdef]; ring
    linarith only [h1, h2, h3, h4, e2]
  have hLsq : (rs * betaTip / 8) ^ 2 * t ^ 4 ≤ (kappaComb * σ (xiStar - rs)) ^ 2 := by
    have e1 : kappaComb * rs / (8 * lam c) = rs * betaTip * t ^ 2 / 8 := by rw [hlam]; field_simp
    rw [e1] at hLrs
    have := pow_le_pow_left₀ (by positivity) hLrs 2
    calc (rs * betaTip / 8) ^ 2 * t ^ 4 = (rs * betaTip * t ^ 2 / 8) ^ 2 := by ring
      _ ≤ (-(kappaComb * σ (xiStar - rs))) ^ 2 := this
      _ = _ := by ring
  have hDd : 6 * (Cm * lam c ^ 2 * (1 + (2 * W + 1) ^ 2) + Cm / c) / W ^ 2 ≤ Db / t ^ 4 := by
    have hlam2 : lam c ^ 2 = kappaComb ^ 2 / (betaTip ^ 2 * t ^ 4) := by rw [hlam]; field_simp
    have hW2 : 1 + (2 * W + 1) ^ 2 ≤ 257 * t ^ 4 := by nlinarith only [hWhi', hW0, pow_pos ht0 4, ht2, sq_nonneg (t ^ 2)]
    have h1 : Cm * lam c ^ 2 * (1 + (2 * W + 1) ^ 2) ≤ Cm * lam c ^ 2 * (257 * t ^ 4) :=
      mul_le_mul_of_nonneg_left hW2 (by positivity)
    have h2 : Cm * lam c ^ 2 * (257 * t ^ 4) = 257 * Cm * kappaComb ^ 2 / betaTip ^ 2 := by rw [hlam2]; field_simp
    have h3' : Cm / c ≤ Cm := div_le_self hCm (by linarith only [hc3])
    have hn : Cm * lam c ^ 2 * (1 + (2 * W + 1) ^ 2) + Cm / c ≤ Dd0 := by rw [hDd0]; linarith only [h1, h2, h3']
    have hW2' : wr ^ 2 * t ^ 4 ≤ W ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hWlo' 2
      calc wr ^ 2 * t ^ 4 = (wr * t ^ 2) ^ 2 := by ring
        _ ≤ _ := this
    have hDd00 : 0 ≤ Dd0 := by positivity
    calc 6 * (Cm * lam c ^ 2 * (1 + (2 * W + 1) ^ 2) + Cm / c) / W ^ 2 ≤ 6 * Dd0 / (wr ^ 2 * t ^ 4) :=
          div_le_div₀ (by positivity) (by linarith only [hn]) (by positivity) hW2'
      _ = Db / t ^ 4 := by rw [hDb]; field_simp
  have hDd0' : 0 ≤ 6 * (Cm * lam c ^ 2 * (1 + (2 * W + 1) ^ 2) + Cm / c) / W ^ 2 := by positivity
  have hbr := hbud (t := t) (ℓ := Real.log c) (R := kappaComb * τ0 / (2 * lam c))
    (V := kappaComb * σ hi) (W := W) (rt := realTrace A 0) (A1 := -(deriv A 0).re)
    (Lsq := (kappaComb * σ (xiStar - rs)) ^ 2)
    (Dd6 := 6 * (Cm * lam c ^ 2 * (1 + (2 * W + 1) ^ 2) + Cm / c) / W ^ 2)
    (e0 := B0 / (c * (lam c / kappaComb))) (δ1 := B1 / c) (δ2 := B2 * (lam c / kappaComb) / c)
    ht1 hlog1 hRe hVlo hVhi8 hlogV (by linarith only [hσhi]) hrt hA1 hLsq hWlo' hWhi' hW0 hDd hDd0' he0e hδ1e hδ2e
  have hfin := hmain.trans (mul_le_mul_of_nonneg_left hbr hK1.le)
  refine hfin.trans (le_of_eq ?_)
  ring


theorem i1_site : ∃ K1 : ℝ, 0 < K1 ∧ ∀ (τ0 Cm wr B0 B1 B2 rs : ℝ), 0 < τ0 → 0 ≤ Cm → 0 < wr → 0 < B0 → 0 ≤ B1 → 0 ≤ B2 →
    0 < rs → ∃ KI c0 : ℝ, 0 ≤ KI ∧ ∀ (P : CutoffParams) {c W : ℝ} {e G : ℝ → ℝ} {A : ℂ → ℂ} {g1 Mw : ℝ}, c0 ≤ c →
      wr * c ^ (2 / 3 : ℝ) ≤ W → W ≤ 7 * c ^ (2 / 3 : ℝ) → 3 ≤ W → ContDiff ℝ 2 e →
      B0 / (c * (lam c / kappaComb)) ≤ 1 / 4 → B1 / c ≤ 1 / 4 →
      (∀ w : ℝ, |w| ≤ W → |e w| ≤ B0 / (c * (lam c / kappaComb)) ∧ |deriv e w| ≤ B1 / c ∧
        |deriv (deriv e) w| ≤ B2 * (lam c / kappaComb) / c) →
      kappaComb * sigmaHat P c (xsplit P c) = W + e W → kappaComb * sigmaHat P c (xsplit P c) ≤ kappaComb * τ0 / (2 * lam c) / 8 →
      (∀ x ∈ Icc (xiStar - rs) (xsplit P c), HasDerivAt (sigmaHat P c) (deriv (sigmaHat P c) x) x ∧
        1 / (4 * lam c) ≤ deriv (sigmaHat P c) x) →
      ContinuousOn (deriv (sigmaHat P c)) (Icc (xiStar - rs) (xsplit P c)) →
      kappaComb * sigmaHat P c (xiStar - rs) ≤ -10 → 10 ≤ kappaComb * sigmaHat P c (xsplit P c) →
      kappaComb * rs / (8 * lam c) ≤ -(kappaComb * sigmaHat P c (xiStar - rs)) → xiStar - rs ≤ xsplit P c →
      0 ≤ Mw → Mw ≤ Cm → delta P c ≤ 1 →
      DifferentiableOn ℂ A (ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c))) →
      (∀ u ∈ ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)), ‖A u‖ ≤ Mw) →
      (∀ x ∈ Icc (xiStar - rs) (xsplit P c), A ((-(kappaComb * sigmaHat P c x) : ℝ) : ℂ) = ((windowCombWeight P c x : ℝ) : ℂ)) →
      (∀ x ∈ Icc (xiStar - rs) (xsplit P c), |kappaComb * sigmaHat P c x| < kappaComb * τ0 / (2 * lam c)) →
      |g1 - g1GeoZero| ≤ Mw * delta P c →
      (∀ u ∈ ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)),
        ‖A u - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * u / (kappaComb : ℂ))‖ ≤ Mw * (lam c ^ 2 * (1 + ‖u‖ ^ 2) + c⁻¹)) →
      (∀ w ∈ Ioc (0 : ℝ) W, ∃ x ∈ Icc (xiStar - rs) (xsplit P c), x = langerTauInv (lam c / kappaComb * w) ∧
        kappaComb * sigmaHat P c x = w + e w) →
      ∀ Au : ℝ → ℝ, ContDiff ℝ 2 Au → (∀ w ∈ Ioc (0 : ℝ) W, Au w = windowCombWeight P c (langerTauInv (lam c / kappaComb * w))) →
      |(∫ x in (xiStar - rs)..(xsplit P c), windowCombWeight P c x * (fAiry ((-(kappaComb * sigmaHat P c x) : ℝ) : ℂ)).re *
            (kappaComb * deriv (sigmaHat P c) x)) - airyWindowFinitePart Au (Au 0) (deriv Au 0) W| ≤
        KI * (Real.log c / (c ^ (1 / 3 : ℝ)) ^ 4) := by
  obtain ⟨K1, hK1, h⟩ := i1_site_gen
  refine ⟨K1, hK1, fun τ0 Cm wr B0 B1 B2 rs hτ0 hCm hwr hB0 hB1 hB2 hrs => ?_⟩
  obtain ⟨KI, c0, hKI, hh⟩ := h τ0 Cm wr B0 B1 B2 rs hτ0 hCm hwr hB0 hB1 hB2 hrs
  exact ⟨KI, c0, hKI, fun P {c W e G A g1 Mw} => hh P (c := c) (W := W) (e := e) (G := G) (A := A) (g1 := g1)
    (Mw := Mw) (σ := sigmaHat P c) (cw := windowCombWeight P c) (hi := xsplit P c)⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinalI1.i1_site_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms i1_site_gen

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinalI1.i1_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms i1_site

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinalI1
