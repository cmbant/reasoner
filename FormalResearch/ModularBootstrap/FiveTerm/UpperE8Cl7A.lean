module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8TailGeom
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Vac
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Shell

/-!
# FIVE-U package E8, part 29: the analytic core of `E8 (v)` (`cts:Wtip-tail`)

`cl7_analytic`: for `N = N_split ≥ 32` with `κ σ̂(x_split) = |a_N|`, the envelope (`E8 (i)`) with constant `C_1` and the local
quadrature (`E8 (iv)`) with constant `C_6`: the integral `J = ∫_{σ_s}^∞ κ Re W(-κ s) ds` of the tail satisfies

`|J - ((π √κ)^{-1} σ_s^{-1/2} + |a_1|/(3 π κ^{3/2}) σ_s^{-3/2} + ∑'_m Re W(a_{N+1+m})/Ai'(a_{N+1+m})²)|
   ≤ C_6 N^{-4/3} log (2N) + B_0 (1 + C_1) N^{-4/3}`

with an absolute `B_0`.  The proof: the change of variables `u = -κ s` (`J = ∫_{(-∞,-|a_N|]} Re W`), the shift to the good radius `R`
(`|a_N| < R < |a_{N+1}|`), `neg_tail_red` and `fstar_tail`, and the mean-value bounds of `zero_geom`/`geom_err`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set intervalIntegral
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Window

/-- The tail integral over `σ ≥ σ_s` is the integral of `Re W` over `(-∞, -κ σ_s]`. -/
lemma tail_change_of_var {F : ℝ → ℝ} (hF : Integrable F) {κ σ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun s : ℝ => κ * F (-(κ * s))) (Ioi σ) ∧
      ∫ s in Ioi σ, κ * F (-(κ * s)) = ∫ u in Iic (-(κ * σ)), F u := by
  have hG : Integrable (fun s : ℝ => F ((-κ) * s)) := hF.comp_mul_left' (by linarith)
  have e : (fun s : ℝ => κ * F (-(κ * s))) = fun s => κ * F ((-κ) * s) := by
    funext s; rw [neg_mul]
  refine ⟨?_, ?_⟩
  · rw [e]; exact (hG.const_mul κ).integrableOn
  · rw [e, MeasureTheory.integral_const_mul]
    have h1 := integral_comp_mul_left_Ioi (fun v : ℝ => F (-v)) σ hκ
    simp only [neg_mul, smul_eq_mul] at h1 ⊢
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
    exact integral_comp_neg_Ioi (κ * σ) F

/-- The two-term power at `x/κ` is the two-term power at `x` (`κ > 0`). -/
lemma power_scale {κ x a : ℝ} (hκ : 0 < κ) (hx : 0 < x) :
    1 / (π * √κ) * (x / κ) ^ (-(1 / 2) : ℝ) + a / (3 * π * κ ^ (3 / 2 : ℝ)) * (x / κ) ^ (-(3 / 2) : ℝ) =
      1 / π * x ^ (-(1 / 2) : ℝ) + a / (3 * π) * x ^ (-(3 / 2) : ℝ) := by
  have hpi := Real.pi_pos
  have h1 : (x / κ) ^ (-(1 / 2) : ℝ) = x ^ (-(1 / 2) : ℝ) * κ ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow hx.le hκ.le, Real.rpow_neg hκ.le, div_inv_eq_mul]
  have h2 : (x / κ) ^ (-(3 / 2) : ℝ) = x ^ (-(3 / 2) : ℝ) * κ ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow hx.le hκ.le, Real.rpow_neg hκ.le, div_inv_eq_mul]
  have h3 : √κ = κ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow κ
  have hk1 : 0 < κ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hκ _
  have hk2 : 0 < κ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hκ _
  rw [h1, h2, h3]
  field_simp

/-- **The analytic core of `E8 (v)` over `D : UpperDatum`.** -/
theorem cl7_analyticOf (D : OuterStrip.UpperDatum) : ∃ B0 : ℝ, 0 ≤ B0 ∧
    ∀ (P : UpperParams) (c d rs C1 C6 C6' : ℝ), 0 ≤ C1 →
    32 ≤ Nsplit P.toCutoffParams c →
    kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c
        (UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c) = |airyZero (Nsplit P.toCutoffParams c)| →
    E8Cl1Of D rs C1 C6' P c d → E8Cl6Of D rs C6 C6' P c d →
    IntegrableOn (fun s : ℝ => kappaComb * (WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)).re)
        (Ioi (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c
          (UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c))) ∧
      |(∫ s in Ioi (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c
            (UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c)),
            kappaComb * (WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)).re) -
        ((1 / (π * Real.sqrt kappaComb) *
            (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c
              (UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c)) ^ (-(1 / 2) : ℝ) +
          |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) *
            (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c
              (UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c)) ^ (-(3 / 2) : ℝ)) +
          ∑' m : ℕ, (WtipOf D P c d (airyZero (Nsplit P.toCutoffParams c + 1 + m) : ℂ)).re /
            airyAi' (airyZero (Nsplit P.toCutoffParams c + 1 + m)) ^ 2)| ≤
        C6 * (Nsplit P.toCutoffParams c : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * Nsplit P.toCutoffParams c) +
          B0 * (1 + C1) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(4 / 3) : ℝ) := by
  obtain ⟨Cf, hCf0, hft⟩ := fstar_tail
  obtain ⟨hα0, hα⟩ := alpha_bounds
  refine ⟨Cf + 20, by linarith, fun P c d rs C1 C6 C6' hC1 hN hσ h1 h6 => ?_⟩
  set N := Nsplit P.toCutoffParams c with hNdef
  set σs := UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c
    (UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c) with hσs
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hint, hq⟩ := wtip_quadratureOf D P c d
  have hH := wtip_tail_hypOf D P c
  have hWc : Continuous (WtipOf D P c d) :=
    (airyWindowProd_differentiable 1 le_rfl (airyZero 1 - d) _ _ hH).continuous
  dsimp only [E8Cl6Of] at h6
  obtain ⟨R, hR1, hR2, -, -, hloc⟩ := h6
  obtain ⟨hxN, hRx⟩ := zero_geom (N := N) (by omega) hR2
  set x := |airyZero N| with hx
  have hx10 : 10 ≤ x := by
    refine le_trans ?_ hxN
    have h32 : (32 : ℝ) ≤ N := by exact_mod_cast hN
    have hp : 0 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hN0.le _
    have hcube : ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (N : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
    by_contra hc
    have hc := not_le.mp hc
    have : ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 3 < 10 ^ 3 := pow_lt_pow_left₀ hc hp (by norm_num)
    nlinarith only [this, hcube, h32]
  have hR10 : 10 ≤ R := by linarith
  have hx0 : 0 < x := by linarith
  have hl := hloc (fun _ => 1) 1 ⟨R + 1, by linarith, differentiableOn_const _⟩ (fun u _ => by simp)
  simp only [one_mul, mul_one] at hl
  have hb : ∀ u : ℝ, R ≤ u → |(WtipOf D P c d (u : ℂ)).re| ≤ C1 * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) := by
    intro u hu
    have hu0 : 0 < u := by linarith
    have h := h1 (u : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, airyEnv_ofReal_nonneg hu0.le] at h
    have hp : (1 + u) ^ (-(3 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have he := Real.exp_pos (-(4 / 3) * u ^ (3 / 2 : ℝ))
    refine (abs_re_le_norm _).trans (h.trans ?_)
    calc C1 * (1 + u) ^ (-(3 / 2) : ℝ) * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ))
        ≤ C1 * 1 * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) := by gcongr
      _ = _ := by ring
  have hred := neg_tail_red hWc hC1 hR10 hint hq hb hl
  have hF : Integrable (fun u : ℝ => (WtipOf D P c d (u : ℂ)).re) := hint
  obtain ⟨hJi, hJ⟩ := tail_change_of_var hF (σ := σs) hκ
  rw [hσ] at hJ
  refine ⟨hJi, ?_⟩
  rw [hJ]
  have hxR : x ≤ R := hR1.le
  have hσs' : σs = x / kappaComb := by rw [eq_div_iff hκ.ne']; linarith only [hσ, mul_comm σs kappaComb]
  rw [hσs', power_scale hκ hx0]
  have hiI : ∀ b : ℝ, IntegrableOn (fun u : ℝ => (WtipOf D P c d (u : ℂ)).re) (Iic b) := fun b => hF.integrableOn
  have hmid := intervalIntegral.integral_Iic_sub_Iic (hiI (-R)) (hiI (-x))
  have hmidb : |∫ u in (-R)..(-x), (WtipOf D P c d (u : ℂ)).re| ≤ C1 * x ^ (-(3 / 2) : ℝ) * (R - x) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := -x) (C := C1 * x ^ (-(3 / 2) : ℝ))
      (f := fun u : ℝ => (WtipOf D P c d (u : ℂ)).re) (fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        obtain ⟨hy1, hy2⟩ := hy
        have hyneg : y < 0 := by linarith
        have h := h1 (y : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hyneg, airyEnv_ofReal_neg hyneg, mul_one] at h
        have hp : (1 + -y) ^ (-(3 / 2) : ℝ) ≤ x ^ (-(3 / 2) : ℝ) := by
          refine Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by norm_num)
        rw [Real.norm_eq_abs]
        exact (abs_re_le_norm _).trans (h.trans (mul_le_mul_of_nonneg_left hp hC1)))
    rw [Real.norm_eq_abs] at this
    have e : |-x - -R| = R - x := by rw [abs_of_nonneg (by linarith)]; ring
    rwa [e] at this
  obtain ⟨-, hfb⟩ := hft R hR10
  have d1 : |R ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))| ≤ 1 / 2 * (R - x) * x ^ (-(3 / 2) : ℝ) := by
    have := rpow_neg_sub hx0 hxR (p := 1 / 2) (by norm_num)
    rwa [show (-(1 / 2 : ℝ) - 1) = -(3 / 2) by norm_num] at this
  have d2 : |R ^ (-(3 / 2 : ℝ)) - x ^ (-(3 / 2 : ℝ))| ≤ 3 / 2 * (R - x) * x ^ (-(5 / 2) : ℝ) := by
    have := rpow_neg_sub hx0 hxR (p := 3 / 2) (by norm_num)
    rwa [show (-(3 / 2 : ℝ) - 1) = -(5 / 2) by norm_num] at this
  obtain ⟨g1, g2, g3⟩ := geom_err hN1 hxN hxR hRx
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hα' : |airyZero 1| = -airyZero 1 := abs_of_neg (airyZero_neg 1)
  rw [hα']
  set Z : ℝ := (N : ℝ) ^ (-(4 / 3) : ℝ) with hZ
  have hZ0 : 0 ≤ Z := Real.rpow_nonneg hN0.le _
  have hN32 : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  set A := ∫ u in Iic (-R), (WtipOf D P c d (u : ℂ)).re with hA
  set Af := ∫ t in Ioi R, airyAi (-t) ^ 2 / (t - -airyZero 1) with hAf
  set Tt := ∑' m : ℕ, (WtipOf D P c d (airyZero (N + 1 + m) : ℂ)).re /
      airyAi' (airyZero (N + 1 + m)) ^ 2 with hTt
  set Mi := ∫ u in (-R)..(-x), (WtipOf D P c d (u : ℂ)).re with hMi
  have hRp : 0 ≤ R ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hxp3 : 0 ≤ x ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
  have hxp5 : 0 ≤ x ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
  have hRx0 : 0 ≤ R - x := by linarith
  have s1 : |1 / π * R ^ (-(1 / 2) : ℝ) - 1 / π * x ^ (-(1 / 2) : ℝ)| ≤ 1 / 3 * (1 / 2 * (R - x) * x ^ (-(3 / 2) : ℝ)) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have : 1 / π ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hpi3.le
    exact mul_le_mul this d1 (abs_nonneg _) (by norm_num)
  have s2 : |-airyZero 1 / (3 * π) * R ^ (-(3 / 2) : ℝ) - -airyZero 1 / (3 * π) * x ^ (-(3 / 2) : ℝ)| ≤
      1 * (3 / 2 * (R - x) * x ^ (-(5 / 2) : ℝ)) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have : -airyZero 1 / (3 * π) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith only [hα, hpi3]
    exact mul_le_mul this d2 (abs_nonneg _) (by norm_num)
  rw [abs_le] at hmidb hred hfb s1 s2 ⊢
  have p1 := mul_le_mul_of_nonneg_left g1 hC1
  have p3 := mul_le_mul_of_nonneg_left g3 (by linarith : 0 ≤ C1 + 9 + Cf)
  have hC1Z : 0 ≤ C1 * Z := mul_nonneg hC1 hZ0
  have hCfZ : 0 ≤ Cf * Z := mul_nonneg hCf0.le hZ0
  have hq1 : 0 ≤ (R - x) * x ^ (-(3 / 2) : ℝ) := mul_nonneg hRx0 hxp3
  have hq2 : 0 ≤ (R - x) * x ^ (-(5 / 2) : ℝ) := mul_nonneg hRx0 hxp5
  have hq3 : 0 ≤ R ^ (-2 : ℝ) := hRp
  constructor <;> nlinarith only [hmid, hmidb, hred, hfb, s1, s2, g1, g2, g3, p1, p3, hZ0, hC1Z, hCfZ, hq1, hq2, hq3, hC1]

/-- **The analytic core of `E8 (v)`.** -/
theorem cl7_analytic : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ (P : UpperParams) (c d rs C1 C6 C6' : ℝ), 0 ≤ C1 →
    32 ≤ Nsplit P.toCutoffParams c →
    kappaComb * sigmaHat P.toCutoffParams c (xsplit P.toCutoffParams c) = |airyZero (Nsplit P.toCutoffParams c)| →
    E8Cl1 rs C1 C6' P c d → E8Cl6 rs C6 C6' P c d →
    IntegrableOn (fun s : ℝ => kappaComb * (Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)).re)
        (Ioi (sigmaHat P.toCutoffParams c (xsplit P.toCutoffParams c))) ∧
      |(∫ s in Ioi (sigmaHat P.toCutoffParams c (xsplit P.toCutoffParams c)),
            kappaComb * (Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)).re) -
        ((1 / (π * Real.sqrt kappaComb) * (sigmaHat P.toCutoffParams c (xsplit P.toCutoffParams c)) ^ (-(1 / 2) : ℝ) +
          |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) *
            (sigmaHat P.toCutoffParams c (xsplit P.toCutoffParams c)) ^ (-(3 / 2) : ℝ)) +
          ∑' m : ℕ, (Wtip P c d (airyZero (Nsplit P.toCutoffParams c + 1 + m) : ℂ)).re /
            airyAi' (airyZero (Nsplit P.toCutoffParams c + 1 + m)) ^ 2)| ≤
        C6 * (Nsplit P.toCutoffParams c : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * Nsplit P.toCutoffParams c) +
          B0 * (1 + C1) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(4 / 3) : ℝ) := by
  obtain ⟨Cf, hCf0, hft⟩ := fstar_tail
  obtain ⟨hα0, hα⟩ := alpha_bounds
  refine ⟨Cf + 20, by linarith, fun P c d rs C1 C6 C6' hC1 hN hσ h1 h6 => ?_⟩
  set N := Nsplit P.toCutoffParams c with hNdef
  set σs := sigmaHat P.toCutoffParams c (xsplit P.toCutoffParams c) with hσs
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hint, hq⟩ := wtip_quadrature P c d
  have hH := wtip_tail_hyp P c
  have hWc : Continuous (Wtip P c d) :=
    (airyWindowProd_differentiable 1 le_rfl (airyZero 1 - d) _ _ hH).continuous
  dsimp only [E8Cl6] at h6
  obtain ⟨R, hR1, hR2, -, -, hloc⟩ := h6
  obtain ⟨hxN, hRx⟩ := zero_geom (N := N) (by omega) hR2
  set x := |airyZero N| with hx
  have hx10 : 10 ≤ x := by
    refine le_trans ?_ hxN
    have h32 : (32 : ℝ) ≤ N := by exact_mod_cast hN
    have hp : 0 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hN0.le _
    have hcube : ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (N : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
    by_contra hc
    have hc := not_le.mp hc
    have : ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 3 < 10 ^ 3 := pow_lt_pow_left₀ hc hp (by norm_num)
    nlinarith only [this, hcube, h32]
  have hR10 : 10 ≤ R := by linarith
  have hx0 : 0 < x := by linarith
  have hl := hloc (fun _ => 1) 1 ⟨R + 1, by linarith, differentiableOn_const _⟩ (fun u _ => by simp)
  simp only [one_mul, mul_one] at hl
  have hb : ∀ u : ℝ, R ≤ u → |(Wtip P c d (u : ℂ)).re| ≤ C1 * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) := by
    intro u hu
    have hu0 : 0 < u := by linarith
    have h := h1 (u : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, airyEnv_ofReal_nonneg hu0.le] at h
    have hp : (1 + u) ^ (-(3 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have he := Real.exp_pos (-(4 / 3) * u ^ (3 / 2 : ℝ))
    refine (abs_re_le_norm _).trans (h.trans ?_)
    calc C1 * (1 + u) ^ (-(3 / 2) : ℝ) * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ))
        ≤ C1 * 1 * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) := by gcongr
      _ = _ := by ring
  have hred := neg_tail_red hWc hC1 hR10 hint hq hb hl
  have hF : Integrable (fun u : ℝ => (Wtip P c d (u : ℂ)).re) := hint
  obtain ⟨hJi, hJ⟩ := tail_change_of_var hF (σ := σs) hκ
  rw [hσ] at hJ
  refine ⟨hJi, ?_⟩
  rw [hJ]
  have hxR : x ≤ R := hR1.le
  have hσs' : σs = x / kappaComb := by rw [eq_div_iff hκ.ne']; linarith only [hσ, mul_comm σs kappaComb]
  rw [hσs', power_scale hκ hx0]
  have hiI : ∀ b : ℝ, IntegrableOn (fun u : ℝ => (Wtip P c d (u : ℂ)).re) (Iic b) := fun b => hF.integrableOn
  have hmid := intervalIntegral.integral_Iic_sub_Iic (hiI (-R)) (hiI (-x))
  have hmidb : |∫ u in (-R)..(-x), (Wtip P c d (u : ℂ)).re| ≤ C1 * x ^ (-(3 / 2) : ℝ) * (R - x) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := -x) (C := C1 * x ^ (-(3 / 2) : ℝ))
      (f := fun u : ℝ => (Wtip P c d (u : ℂ)).re) (fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        obtain ⟨hy1, hy2⟩ := hy
        have hyneg : y < 0 := by linarith
        have h := h1 (y : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hyneg, airyEnv_ofReal_neg hyneg, mul_one] at h
        have hp : (1 + -y) ^ (-(3 / 2) : ℝ) ≤ x ^ (-(3 / 2) : ℝ) := by
          refine Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by norm_num)
        rw [Real.norm_eq_abs]
        exact (abs_re_le_norm _).trans (h.trans (mul_le_mul_of_nonneg_left hp hC1)))
    rw [Real.norm_eq_abs] at this
    have e : |-x - -R| = R - x := by rw [abs_of_nonneg (by linarith)]; ring
    rwa [e] at this
  obtain ⟨-, hfb⟩ := hft R hR10
  have d1 : |R ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))| ≤ 1 / 2 * (R - x) * x ^ (-(3 / 2) : ℝ) := by
    have := rpow_neg_sub hx0 hxR (p := 1 / 2) (by norm_num)
    rwa [show (-(1 / 2 : ℝ) - 1) = -(3 / 2) by norm_num] at this
  have d2 : |R ^ (-(3 / 2 : ℝ)) - x ^ (-(3 / 2 : ℝ))| ≤ 3 / 2 * (R - x) * x ^ (-(5 / 2) : ℝ) := by
    have := rpow_neg_sub hx0 hxR (p := 3 / 2) (by norm_num)
    rwa [show (-(3 / 2 : ℝ) - 1) = -(5 / 2) by norm_num] at this
  obtain ⟨g1, g2, g3⟩ := geom_err hN1 hxN hxR hRx
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hα' : |airyZero 1| = -airyZero 1 := abs_of_neg (airyZero_neg 1)
  rw [hα']
  set Z : ℝ := (N : ℝ) ^ (-(4 / 3) : ℝ) with hZ
  have hZ0 : 0 ≤ Z := Real.rpow_nonneg hN0.le _
  have hN32 : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  set A := ∫ u in Iic (-R), (Wtip P c d (u : ℂ)).re with hA
  set Af := ∫ t in Ioi R, airyAi (-t) ^ 2 / (t - -airyZero 1) with hAf
  set Tt := ∑' m : ℕ, (Wtip P c d (airyZero (N + 1 + m) : ℂ)).re /
      airyAi' (airyZero (N + 1 + m)) ^ 2 with hTt
  set Mi := ∫ u in (-R)..(-x), (Wtip P c d (u : ℂ)).re with hMi
  have hRp : 0 ≤ R ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hxp3 : 0 ≤ x ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
  have hxp5 : 0 ≤ x ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
  have hRx0 : 0 ≤ R - x := by linarith
  have s1 : |1 / π * R ^ (-(1 / 2) : ℝ) - 1 / π * x ^ (-(1 / 2) : ℝ)| ≤ 1 / 3 * (1 / 2 * (R - x) * x ^ (-(3 / 2) : ℝ)) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have : 1 / π ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hpi3.le
    exact mul_le_mul this d1 (abs_nonneg _) (by norm_num)
  have s2 : |-airyZero 1 / (3 * π) * R ^ (-(3 / 2) : ℝ) - -airyZero 1 / (3 * π) * x ^ (-(3 / 2) : ℝ)| ≤
      1 * (3 / 2 * (R - x) * x ^ (-(5 / 2) : ℝ)) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have : -airyZero 1 / (3 * π) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith only [hα, hpi3]
    exact mul_le_mul this d2 (abs_nonneg _) (by norm_num)
  rw [abs_le] at hmidb hred hfb s1 s2 ⊢
  have p1 := mul_le_mul_of_nonneg_left g1 hC1
  have p3 := mul_le_mul_of_nonneg_left g3 (by linarith : 0 ≤ C1 + 9 + Cf)
  have hC1Z : 0 ≤ C1 * Z := mul_nonneg hC1 hZ0
  have hCfZ : 0 ≤ Cf * Z := mul_nonneg hCf0.le hZ0
  have hq1 : 0 ≤ (R - x) * x ^ (-(3 / 2) : ℝ) := mul_nonneg hRx0 hxp3
  have hq2 : 0 ≤ (R - x) * x ^ (-(5 / 2) : ℝ) := mul_nonneg hRx0 hxp5
  have hq3 : 0 ≤ R ^ (-2 : ℝ) := hRp
  constructor <;> nlinarith only [hmid, hmidb, hred, hfb, s1, s2, g1, g2, g3, p1, p3, hZ0, hC1Z, hCfZ, hq1, hq2, hq3, hC1]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.cl7_analyticOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cl7_analyticOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.cl7_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cl7_analytic

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
