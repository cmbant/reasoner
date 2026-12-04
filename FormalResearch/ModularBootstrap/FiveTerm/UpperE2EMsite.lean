module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Sites
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Summable
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Comb

/-!
# FIVE-U package E2, part 8: the Euler--Maclaurin comparison for the shifted quantile sites

`‖2 ∑_{k ≥ 1} φ_{χ^sh_k}(b) - ∫_1^∞ 2 φ_{χ^sh_a}(b) da - φ_{χ^sh_1}(b)‖ ≤ C λ` (`em_sites`), from the trapezoid
comparison (`trapezoid_tsum`) and the bound on `∫_1^∞ ‖F''‖` (`integral_Fpp_le`).  Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE2
open UpperDesign OuterStrip UpperE1

lemma summable_exp_chiShOf (D : OuterStripDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-(π * chiShOf D P c (1 + n)))) := by
  obtain ⟨M0, hM0, hq⟩ := chiQuantile_le_chiShOf_shift D P
  obtain ⟨N, hN⟩ := exists_nat_ge (M0 + 1)
  apply (summable_nat_add_iff N).mp
  refine (summable_exp_neg_pi_chiQuantile hc 1).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : chiQuantile c ((1 + 1 + n : ℕ) : ℝ) ≤ chiShOf D P c (1 + ((n + N : ℕ) : ℝ)) := by
    refine hq c hc _ _ (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  rw [neg_mul]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le))

lemma summable_exp_chiSh (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-(π * chiSh P c (1 + n)))) :=
  summable_exp_chiShOf virasoroOuterStripDatum P hc

/-- **Euler--Maclaurin for the sites** over `D : OuterStripDatum`. -/
theorem em_sitesOf (D : OuterStripDatum) (P : CutoffParams) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 →
      Summable (fun n : ℕ => (2 : ℂ) * phiZeta (chiShOf D P c (1 + n) : ℂ) b) ∧
      IntegrableOn (fun a : ℝ => (2 : ℂ) * phiZeta (chiShOf D P c a : ℂ) b) (Ioi 1) ∧
      ‖(∑' n : ℕ, (2 : ℂ) * phiZeta (chiShOf D P c (1 + n) : ℂ) b) -
          (∫ a in Ioi (1 : ℝ), (2 : ℂ) * phiZeta (chiShOf D P c a : ℂ) b) -
          (2 : ℂ) * phiZeta (chiShOf D P c 1 : ℂ) b / 2‖ ≤ C * lam c := by
  obtain ⟨K, M, hK, hM, c1s, hc1s, hsite⟩ := chiShOf_site_bounds D P
  obtain ⟨c1c, hc1c, hcal⟩ := chiShOf_calculus D P
  obtain ⟨c1i, hc1i, hint⟩ := integral_F_eqOf D P
  obtain ⟨Cφ, hCφ, hdom⟩ := F2_domOf D P
  obtain ⟨Cs, hCs, hCsb⟩ := norm_phiZeta_le'
  refine ⟨1 / 8 * (Cφ * (6 * K ^ 2 + 2 * M)), by positivity,
    max (max c1s c1c) (max c1i ((16 * P.Kδ) ^ 2 + 1)), ?_, fun c hc b hb => ?_⟩
  · exact hc1s.trans ((le_max_left c1s c1c).trans (le_max_left _ _))
  have hcs : c1s ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcc : c1c ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hci : c1i ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc4 : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hKd := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  obtain ⟨hA, hr1, hr2, hratio, hMc, hlamA, hlamA2, hclam⟩ := hsite c hcs
  obtain ⟨hj, hpos⟩ := hcal c hcc
  have hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiShOf D P c) (xj1Of D P c a) a := fun a ha => (hj a ha).1
  have hmono := chiShOf_strictMonoOn hjet hpos
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  obtain ⟨hFi, hFeq⟩ := hint c hci b hb
  obtain ⟨hF2c, hF2d⟩ := hdom c hc0 hj hb
  have hbd := integral_Fpp_le (χ := chiShOf D P c) (χ1 := xj1Of D P c) (χ2 := xj2Of D P c)
    (Fn := fun a => ‖F2cOf D P c b a‖) (g := gX |b.re|) (c := c) (lam := lam c) (A0 := kTip / 4 * c - 1)
    (K := K) (M := M) (Cφ := Cφ) hjet hpos hmono hF2c.norm (fun a => norm_nonneg _) (gX_nonneg _)
    (gX_le_one _) (integrable_gX _) (by rw [integral_gX, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three])
    (fun a ha => hF2d a ha) hCφ.le hK (by linarith) hc0 hlam0 hA (fun a ha haA => hr1 a ha (by linarith)) hr2 hlamA hclam
  obtain ⟨hF2i, hF2int⟩ := hbd
  -- summability of `F(1+n)`
  have hsumm : Summable (fun n : ℕ => (2 : ℂ) * phiZeta (chiShOf D P c (1 + n) : ℂ) b) := by
    have hbN : b ∈ combN := (hb.trans (by norm_num : (1 / 8 : ℝ) < 1 / 4)).le
    refine Summable.of_norm_bounded
      ((summable_exp_chiShOf D P hc0).mul_left (2 * Cs * Real.exp (π * |b.re|))) fun n => ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨hlt, -, -⟩ := chiShOf_spec D P hc0 (show (1 : ℝ) ≤ 1 + n by linarith)
    have hζ : (chiShOf D P c (1 + n) : ℂ) ∈ combZ := ⟨by simpa using (xiStar_pos.trans hlt).le, by simp⟩
    have := hCsb hbN hζ
    simp only [Complex.ofReal_re] at this
    rw [norm_mul, Complex.norm_ofNat]
    calc 2 * ‖phiZeta (chiShOf D P c (1 + n) : ℂ) b‖ ≤
          2 * (Cs * Real.exp (π * |b.re|) * Real.exp (-(π * chiShOf D P c (1 + n)))) :=
          mul_le_mul_of_nonneg_left this (by norm_num)
      _ = _ := by ring
  refine ⟨hsumm, hFi, ?_⟩
  have hcal3 : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiShOf D P c) (xj1Of D P c a) a ∧
      HasDerivAt (xj1Of D P c) (xj2Of D P c a) a ∧
      HasDerivAt (xj2Of D P c) (xj3Of D P c a) a := hj
  have htrap := trapezoid_tsum (F := FcOf D P c b) (F1 := F1cOf D P c b) (F2 := F2cOf D P c b) (a := 1)
    (fun t ht => (F_derivsOf hc0 hb hcal3 (by linarith)).1)
    (fun t ht => (F_derivsOf hc0 hb hcal3 (by linarith)).2)
    hF2c (by simpa [FcOf_eq] using hsumm)
    (by rw [show FcOf D P c b = fun a => (2 : ℂ) * phiZeta (chiShOf D P c a : ℂ) b from funext (FcOf_eq D P c b)]; exact hFi)
    hF2i
  simp only [FcOf_eq] at htrap
  refine htrap.trans ?_
  calc 1 / 8 * ∫ t in Ioi (1 : ℝ), ‖F2cOf D P c b t‖ ≤ 1 / 8 * (Cφ * (6 * K ^ 2 + 2 * M) * lam c) :=
        mul_le_mul_of_nonneg_left hF2int (by norm_num)
    _ = 1 / 8 * (Cφ * (6 * K ^ 2 + 2 * M)) * lam c := by ring

/-- **Euler--Maclaurin for the sites**. -/
theorem em_sites (P : CutoffParams) : ∃ C : ℝ, 0 ≤ C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 →
      Summable (fun n : ℕ => (2 : ℂ) * phiZeta (chiSh P c (1 + n) : ℂ) b) ∧
      IntegrableOn (fun a : ℝ => (2 : ℂ) * phiZeta (chiSh P c a : ℂ) b) (Ioi 1) ∧
      ‖(∑' n : ℕ, (2 : ℂ) * phiZeta (chiSh P c (1 + n) : ℂ) b) -
          (∫ a in Ioi (1 : ℝ), (2 : ℂ) * phiZeta (chiSh P c a : ℂ) b) -
          (2 : ℂ) * phiZeta (chiSh P c 1 : ℂ) b / 2‖ ≤ C * lam c :=
  em_sitesOf virasoroOuterStripDatum P

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
