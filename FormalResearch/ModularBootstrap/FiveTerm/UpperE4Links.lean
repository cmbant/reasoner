module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4KLink
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4BC
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCWindow
public import FormalResearch.ModularBootstrap.FiveTerm.UpperB1Global
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCpreSmooth

/-!
# The three links of the `Ẽ` assembly: `C_pre`, `C^up_sub`, `B_1` at the Hankel parameter `k` (`cts:regI-vdC`; `E4`)

At a point `x` of the tip chart, `a = a(x)`, `σ = σ_δ(a)`, `â = a + ψ/c` (`ψ = ψt(a)` real), and the explicit amplitude `ampB^k` with *any*
Hankel parameter `k > 0` (the Hankel identity of `E4` has `k = 4π c x/3`; the objects `C_pre`, `C^up_sub`, `B_1` of `E4` are built with `k = c`):

* (P) `|2√(2/(3x)) Re C_0^{(k)} - C_pre^{(c)}(x)| ≤ 2√(2/(3x)) C e^{M+ΨR}(1/k + 1/c)`;
* (S) `|-2√(2π/(3x)) Re C_1^{(k)} - C^up_sub(x)| ≤ C(δ + 1/c + M² + Ψ/c) + 2√(2π/(3x)) · 3 C e^{M+ΨR}(1/k+1/c)/rs²`;
* (B) `|Re B_1^{(k)} - b1Exp(a)| ≤ 2 C e^{M+ΨR}(1/k + 1/c)/rs`,

where `C_0, C_1, B_1` are the secant data `secC0, secC1, secB1` of `ampB^k(·, a)` at the radius `rs`, and `C_pre^{(c)} = cpreExp δ c c`, `b1Exp = Re Γ₁`.
(S) combines `csubUp_precision_of_E0` (at `k = c`, radius `(rs/2)²`), the independence of the Cauchy radius (`divQ_radius_eq`) and the `k`-link.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.FineOrderSigned

noncomputable section

/-- **The three links.**  Class: proved from `E0`, `E0ii'`. -/
theorem e4_links (h0 : E0) (h0' : E0ii') : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r₀ →
    ∃ C Ck Rk rw δ₁ : ℝ, 0 < C ∧ 0 < Ck ∧ 0 < Rk ∧ 0 < rw ∧ 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
      ∀ (c M Ψ α : ℝ) (F ψt : ℂ → ℂ), 1 ≤ c → 0 ≤ M → M ≤ 1 → 0 < α → Ψ ≤ c * gammaRad rs →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
        (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
        DifferentiableOn ℂ ψt (ball (0 : ℂ) rs) → (∀ a ∈ ball (0 : ℂ) rs, ‖ψt a‖ ≤ Ψ) →
        (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUp δ a : ℝ) : ℂ)) →
        ∀ x : ℝ, |x - xiStar| < rw → ∀ (ψ k : ℝ), 0 < k → ψt ((aOfX x : ℝ) : ℂ) = (ψ : ℂ) → |aOfX x| < rs →
          ‖-ahat (aOfX x) ψ c‖ ≤ rs ^ 2 / 8 → ‖-((sigmaDelta δ (aOfX x) : ℝ) : ℂ) ^ 2‖ ≤ rs ^ 2 / 8 →
          |2 * Real.sqrt (2 / (3 * x)) * (secC0 (ampBa δ k F ψt (aOfX x)) (ahat (aOfX x) ψ c)).re - cpreExp δ c c F ψt x| ≤
              2 * Real.sqrt (2 / (3 * x)) * (Ck * Real.exp (M + Ψ * Rk) * (1 / k + 1 / c)) ∧
          |-2 * Real.sqrt (2 * π / (3 * x)) *
                (secC1 (ampBa δ k F ψt (aOfX x)) rs (ahat (aOfX x) ψ c) (sigmaDelta δ (aOfX x) : ℂ)).re - CsubUp x| ≤
              C * (δ + 1 / c + M ^ 2 + Ψ / c) +
                2 * Real.sqrt (2 * π / (3 * x)) * (3 * (Ck * Real.exp (M + Ψ * Rk) * (1 / k + 1 / c)) / rs ^ 2) ∧
          |(secB1 (ampBa δ k F ψt (aOfX x)) (ahat (aOfX x) ψ c)).re - b1Exp δ c c F ψt (aOfX x)| ≤
              2 * (Ck * Real.exp (M + Ψ * Rk) * (1 / k + 1 / c)) / rs := by
  obtain ⟨r₀cs, hr₀cs, Hcs⟩ := csubUp_precision_of_E0 h0 h0'
  obtain ⟨rk, δk, Ck, Rk, hrk, hδk, hCk, hRk, Hk⟩ := secants_k_close
  obtain ⟨rh, δh, hrh, hδh, Hh⟩ := ampBa_holo
  refine ⟨min (min r₀cs rk) rh, lt_min (lt_min hr₀cs hrk) hrh, fun rs hrs hrsr => ?_⟩
  have hrs1 : rs ≤ r₀cs := hrsr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrs2 : rs ≤ rk := hrsr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrs3 : rs ≤ rh := hrsr.trans (min_le_right _ _)
  obtain ⟨C, rw, δ₁, hC, hrw, hδ₁, Hrs⟩ := Hcs rs hrs hrs1
  refine ⟨C, Ck, Rk, rw, min (min δ₁ δk) δh, hC, hCk, hRk, hrw, lt_min (lt_min hδ₁ hδk) hδh, ?_⟩
  intro δ hδ hδδ c M Ψ α F ψt hc1 hM0 hM1 hα hΨc hFd hFb hFh hFre hψd hψb hψα x hx ψ k hk hψ haR hah hσ2
  have hδ1 : δ < δ₁ := hδδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδk' : δ < δk := hδδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδh' : δ < δh := hδδ.trans_le (min_le_right _ _)
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc1
  set a : ℝ := aOfX x with ha
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hrs))
  have hFd' := hFd
  -- the amplitude is holomorphic on `ball 0 rs`
  have hhol : ∀ k₀ : ℝ, 0 < k₀ → DifferentiableOn ℂ (ampBa δ k₀ F ψt a) (ball (0 : ℂ) rs) := fun k₀ hk₀ =>
    Hh rs hrs hrs3 δ k₀ M Ψ F ψt a hδ hδh' hk₀ hFd hFb hψd hψb haR
  have hkk := Hk rs hrs hrs2 δ k c M Ψ F ψt a (ahat a ψ c) (sigmaDelta δ a : ℂ) hδ hδk' hk hc0
    hFd hFb hψd hψb haR hah hσ2
  refine ⟨?_, ?_, ?_⟩
  · -- (P)
    obtain ⟨hk0, -, -⟩ := hkk
    have e : cpreExp δ c c F ψt x = 2 * Real.sqrt (2 / (3 * x)) * (secC0 (ampBa δ c F ψt a) (ahat a ψ c)).re := by
      unfold cpreExp cpreScale gammaFun secC0 ahat
      rw [← ha, hψ]
      rfl
    rw [e, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (2 / (3 * x)))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hk0
  · -- (S)
    obtain ⟨-, hk1, -⟩ := hkk
    have hψc : ‖ψt (a : ℂ)‖ ≤ Ψ := hψb _ (mem_ball_zero_iff.mpr (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact haR))
    have h1 := Hrs δ hδ hδ1 c M Ψ α F ψt hc1 hM0 hM1 hα hΨc hFd hFb hFh (fun v _ => hFre v) hψd hψb hψα x hx
    -- change of the Cauchy radius
    have hB := hhol c hc0
    have hev := differentiableOn_evenPart hrs hB
    have hq1 : -((a : ℂ) + ψt (a : ℂ) / (c : ℂ)) = -ahat a ψ c := by
      unfold ahat; rw [hψ]
    have hnode1 : ‖-ahat a ψ c‖ ≤ rs ^ 2 / 8 := hah
    have hrad := divQ_radius_eq (h := evenPart (ampBa δ c F ψt a)) (R₁ := (rs / 2) ^ 2) (R₂ := secS rs) (ρ := rs ^ 2)
      (by positivity) (by unfold secS; positivity) (by nlinarith only [hrs]) (secS_lt_sq hrs) hev
      (c := -ahat a ψ c) (q := -((sigmaDelta δ a : ℝ) : ℂ) ^ 2)
      (by rw [mem_ball_zero_iff]; nlinarith only [hnode1, hrs]) (by rw [mem_ball_zero_iff]; unfold secS; nlinarith only [hnode1, hrs])
      (by rw [mem_ball_zero_iff]; nlinarith only [hσ2, hrs]) (by rw [mem_ball_zero_iff]; unfold secS; nlinarith only [hσ2, hrs])
    have hS0 : -2 * Real.sqrt (2 * π / (3 * x)) *
          (secC1 (ampBa δ c F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re =
        -2 * Real.sqrt (2 * π / (3 * x)) *
          (divQ (evenPart (fun s => ampB δ c F ψt s ((aOfX x : ℝ) : ℂ))) ((rs / 2) ^ 2)
            (-(((aOfX x : ℝ) : ℂ) + ψt ((aOfX x : ℝ) : ℂ) / (c : ℂ))) (-(((sigmaDelta δ (aOfX x) : ℝ) : ℂ) ^ 2))).re := by
      unfold secC1
      rw [← hrad, hq1]
      rfl
    have hsq : 0 ≤ Real.sqrt (2 * π / (3 * x)) := Real.sqrt_nonneg _
    have hd : |-2 * Real.sqrt (2 * π / (3 * x)) *
          (secC1 (ampBa δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re -
        -2 * Real.sqrt (2 * π / (3 * x)) *
          (secC1 (ampBa δ c F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re| ≤
        2 * Real.sqrt (2 * π / (3 * x)) * (3 * (Ck * Real.exp (M + Ψ * Rk) * (1 / k + 1 / c)) / rs ^ 2) := by
      have e : -2 * Real.sqrt (2 * π / (3 * x)) * (secC1 (ampBa δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re -
          -2 * Real.sqrt (2 * π / (3 * x)) * (secC1 (ampBa δ c F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re =
          -(2 * Real.sqrt (2 * π / (3 * x))) *
            (secC1 (ampBa δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ) -
              secC1 (ampBa δ c F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re := by
        simp only [Complex.sub_re]; ring
      rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (2 * π / (3 * x)))]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hk1) (by positivity)
    have h1' : |-2 * Real.sqrt (2 * π / (3 * x)) *
          (secC1 (ampBa δ c F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re - CsubUp x| ≤
        C * (δ + 1 / c + M ^ 2 + Ψ / c) := by
      rw [hS0]; exact h1
    have h2 := abs_sub_le (-2 * Real.sqrt (2 * π / (3 * x)) *
          (secC1 (ampBa δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re)
      (-2 * Real.sqrt (2 * π / (3 * x)) * (secC1 (ampBa δ c F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re) (CsubUp x)
    linarith only [h2, hd, h1']
  · -- (B)
    obtain ⟨-, -, hk2⟩ := hkk
    have e : b1Exp δ c c F ψt a = (secB1 (ampBa δ c F ψt a) (ahat a ψ c)).re := by
      unfold b1Exp gamma1Fun secB1 ahat
      rw [hψ]
      rfl
    rw [e, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hk2

/-- **General-weight three links** (`ctu:upper-transfer`, `cts:regI-vdC`), for `c, k ≥ k₀(D)`. -/
theorem e4_linksOf (D : UpperDatum) (h0 : UpperE0.E0Of D.toOuterTipDatum) (h0' : UpperE0.E0ii'Of D.toOuterTipDatum) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r₀ →
      ∃ C Ck Rk rw δ₁ k₀ : ℝ, 0 < C ∧ 0 < Ck ∧ 0 < Rk ∧ 0 < rw ∧ 0 < δ₁ ∧ 8 ≤ k₀ ∧
        ∀ δ : ℝ, 0 < δ → δ < δ₁ →
          ∀ (c M Ψ α : ℝ) (F ψt : ℂ → ℂ), k₀ ≤ c → 0 ≤ M → M ≤ 1 → 0 < α → Ψ ≤ c * gammaRad rs →
            DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
            (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
            (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
            DifferentiableOn ℂ ψt (ball (0 : ℂ) rs) → (∀ a ∈ ball (0 : ℂ) rs, ‖ψt a‖ ≤ Ψ) →
            (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUpOf D.toOuterStripDatum δ a : ℝ) : ℂ)) →
            ∀ x : ℝ, |x - xiStar| < rw → ∀ (ψ k : ℝ), k₀ ≤ k → ψt ((aOfX x : ℝ) : ℂ) = (ψ : ℂ) → |aOfX x| < rs →
              ‖-ahat (aOfX x) ψ c‖ ≤ rs ^ 2 / 8 → ‖-((sigmaDelta δ (aOfX x) : ℝ) : ℂ) ^ 2‖ ≤ rs ^ 2 / 8 →
              |2 * Real.sqrt (2 / (3 * x)) * (secC0 (ampBaOf D δ k F ψt (aOfX x)) (ahat (aOfX x) ψ c)).re -
                  cpreExpOf D δ c c F ψt x| ≤
                  2 * Real.sqrt (2 / (3 * x)) * (Ck * Real.exp (M + Ψ * Rk) * (1 / k + 1 / c)) ∧
              |-2 * Real.sqrt (2 * π / (3 * x)) *
                    (secC1 (ampBaOf D δ k F ψt (aOfX x)) rs (ahat (aOfX x) ψ c) (sigmaDelta δ (aOfX x) : ℂ)).re -
                  D.CsubUp x| ≤
                  C * (δ + 1 / c + M ^ 2 + Ψ / c) +
                    2 * Real.sqrt (2 * π / (3 * x)) * (3 * (Ck * Real.exp (M + Ψ * Rk) * (1 / k + 1 / c)) / rs ^ 2) ∧
              |(secB1 (ampBaOf D δ k F ψt (aOfX x)) (ahat (aOfX x) ψ c)).re - b1ExpOf D δ c c F ψt (aOfX x)| ≤
                  2 * (Ck * Real.exp (M + Ψ * Rk) * (1 / k + 1 / c)) / rs := by
  obtain ⟨r₀cs, kcs, hr₀cs, hkcs, Hcs⟩ := csubUp_precision_of_E0Of D h0 h0'
  obtain ⟨rk, δk, kk, Ck, Rk, hrk, hδk, hkk, hCk, hRk, Hk⟩ := secants_k_closeOf D
  obtain ⟨rh, δh, kh, hrh, hδh, hkh, Hh⟩ := ampBaOf_holo D
  refine ⟨min (min r₀cs rk) rh, lt_min (lt_min hr₀cs hrk) hrh, fun rs hrs hrsr => ?_⟩
  have hrs1 : rs ≤ r₀cs := hrsr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrs2 : rs ≤ rk := hrsr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrs3 : rs ≤ rh := hrsr.trans (min_le_right _ _)
  obtain ⟨C, rw, δ₁, hC, hrw, hδ₁, Hrs⟩ := Hcs rs hrs hrs1
  set k₀ : ℝ := max (max kcs kk) kh with hk₀def
  have hk₀8 : 8 ≤ k₀ := hkcs.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C, Ck, Rk, rw, min (min δ₁ δk) δh, k₀, hC, hCk, hRk, hrw, lt_min (lt_min hδ₁ hδk) hδh, hk₀8, ?_⟩
  intro δ hδ hδδ c M Ψ α F ψt hc0k hM0 hM1 hα hΨc hFd hFb hFh hFre hψd hψb hψα x hx ψ k hk0k hψ haR hah hσ2
  have hδ1 : δ < δ₁ := hδδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδk' : δ < δk := hδδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδh' : δ < δh := hδδ.trans_le (min_le_right _ _)
  have hccs : kcs ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc0k
  have hckk : kk ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc0k
  have hckh : kh ≤ c := (le_max_right _ _).trans hc0k
  have hkkk : kk ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk0k
  set a : ℝ := aOfX x with ha
  have hhol : ∀ k₁ : ℝ, kh ≤ k₁ → DifferentiableOn ℂ (ampBaOf D δ k₁ F ψt a) (ball (0 : ℂ) rs) := fun k₁ hk₁ =>
    Hh rs hrs hrs3 δ k₁ M Ψ F ψt a hδ hδh' hk₁ hFd hFb hψd hψb haR
  have hkk' := Hk rs hrs hrs2 δ k c M Ψ F ψt a (ahat a ψ c) (sigmaDelta δ a : ℂ) hδ hδk' hkkk hckk
    hFd hFb hψd hψb haR hah hσ2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hk0, -, -⟩ := hkk'
    have e : cpreExpOf D δ c c F ψt x = 2 * Real.sqrt (2 / (3 * x)) * (secC0 (ampBaOf D δ c F ψt a) (ahat a ψ c)).re := by
      unfold cpreExpOf cpreScale gammaFunOf secC0 ahat; rw [← ha, hψ]; rfl
    rw [e, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (2 / (3 * x)))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hk0
  · obtain ⟨-, hk1, -⟩ := hkk'
    have h1 := Hrs δ hδ hδ1 c M Ψ α F ψt hccs hM0 hM1 hα hΨc hFd hFb hFh (fun v _ => hFre v) hψd hψb hψα x hx
    have hev := differentiableOn_evenPart hrs (hhol c hckh)
    have hq1 : -((a : ℂ) + ψt (a : ℂ) / (c : ℂ)) = -ahat a ψ c := by unfold ahat; rw [hψ]
    have hrad := divQ_radius_eq (h := evenPart (ampBaOf D δ c F ψt a)) (R₁ := (rs / 2) ^ 2) (R₂ := secS rs) (ρ := rs ^ 2)
      (by positivity) (by unfold secS; positivity) (by nlinarith only [hrs]) (secS_lt_sq hrs) hev
      (c := -ahat a ψ c) (q := -((sigmaDelta δ a : ℝ) : ℂ) ^ 2)
      (by rw [mem_ball_zero_iff]; nlinarith only [hah, hrs]) (by rw [mem_ball_zero_iff]; unfold secS; nlinarith only [hah, hrs])
      (by rw [mem_ball_zero_iff]; nlinarith only [hσ2, hrs]) (by rw [mem_ball_zero_iff]; unfold secS; nlinarith only [hσ2, hrs])
    have hS0 : -2 * Real.sqrt (2 * π / (3 * x)) *
          (secC1 (ampBaOf D δ c F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re =
        -2 * Real.sqrt (2 * π / (3 * x)) *
          (divQ (evenPart (fun s => ampBOf D δ c F ψt s ((aOfX x : ℝ) : ℂ))) ((rs / 2) ^ 2)
            (-(((aOfX x : ℝ) : ℂ) + ψt ((aOfX x : ℝ) : ℂ) / (c : ℂ))) (-(((sigmaDelta δ (aOfX x) : ℝ) : ℂ) ^ 2))).re := by
      unfold secC1; rw [← hrad, hq1]; rfl
    have hd : |-2 * Real.sqrt (2 * π / (3 * x)) *
          (secC1 (ampBaOf D δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re -
        -2 * Real.sqrt (2 * π / (3 * x)) *
          (secC1 (ampBaOf D δ c F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re| ≤
        2 * Real.sqrt (2 * π / (3 * x)) * (3 * (Ck * Real.exp (M + Ψ * Rk) * (1 / k + 1 / c)) / rs ^ 2) := by
      have e : -2 * Real.sqrt (2 * π / (3 * x)) * (secC1 (ampBaOf D δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re -
          -2 * Real.sqrt (2 * π / (3 * x)) * (secC1 (ampBaOf D δ c F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re =
          -(2 * Real.sqrt (2 * π / (3 * x))) *
            (secC1 (ampBaOf D δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ) -
              secC1 (ampBaOf D δ c F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re := by
        simp only [Complex.sub_re]; ring
      rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (2 * π / (3 * x)))]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hk1) (by positivity)
    have h1' : |-2 * Real.sqrt (2 * π / (3 * x)) *
          (secC1 (ampBaOf D δ c F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re - D.CsubUp x| ≤
        C * (δ + 1 / c + M ^ 2 + Ψ / c) := by rw [hS0]; exact h1
    have h2 := abs_sub_le (-2 * Real.sqrt (2 * π / (3 * x)) *
          (secC1 (ampBaOf D δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re)
      (-2 * Real.sqrt (2 * π / (3 * x)) * (secC1 (ampBaOf D δ c F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re) (D.CsubUp x)
    linarith only [h2, hd, h1']
  · obtain ⟨-, -, hk2⟩ := hkk'
    have e : b1ExpOf D δ c c F ψt a = (secB1 (ampBaOf D δ c F ψt a) (ahat a ψ c)).re := by
      unfold b1ExpOf gamma1FunOf secB1 ahat; rw [hψ]; rfl
    rw [e, ← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hk2

end

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.e4_links' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4_links

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.e4_linksOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4_linksOf

end FormalResearch.ModularBootstrap.FiveTerm
