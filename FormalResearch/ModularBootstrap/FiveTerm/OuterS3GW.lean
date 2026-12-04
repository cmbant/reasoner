module

public import FormalResearch.ModularBootstrap.FiveTerm.OuterDeltaPhiBdry
public import FormalResearch.ModularBootstrap.FiveTerm.OuterStripGW
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Assembly

/-!
# General-weight stripped envelope `gwEeExt` on `{|Im b| < 1/2 + η_δ}` (`ctu:strip`, `cts:smooth-env` (2))

Constructs the even, holomorphic, zero-free stripped envelope `gwEeExt prob δ` for every
`prob : FixedWeightProblem` (`w ≥ 1`, `Q(q) = ∏_{l=1}^m (1 - q^{μ_l})`, `μ_l > 0`) via the
`δ`-independent holomorphic ratio `R_ext prob` on `{|Im b| < 5/8}`:

* `goutWA_eq_gout_mul_halfDisc`: on `halfDisc`,
  `GoutWA prob.w (nullAmp prob) z = Gout z * R4c z ^ (2 * (prob.w - 1)) * exp (hbarA (fQ prob) (sInv z))`,
  where `fQ prob t = aRel (nullAmp prob) t - 2 log (lamT t)` is uniformly bounded on `ℝ`;
* `DeltaPhi_diff prob`: `δ`-independent phase difference `DeltaPhi_Vir δ - DeltaPhi_GW δ`,
  holomorphic on `imStrip` and uniformly bounded on `bandUpper (1/4)` and `0 < Im b ≤ 7/16`;
* `R_ext prob`: even, zero-free, holomorphic on `{|Im b| < 5/8}`, real and positive on `ℝ`,
  uniformly bounded on `{|Im b| ≤ 1/2 + 1/16}`, constructed by Schwarz reflection across `ℝ`
  (`R_symm prob`) and prescribed-real-part reflection across `E_+` (`L_Q_Refl prob` with
  explicit holomorphic boundary potential `uQ prob`, glued into `R_upper prob`);
* `gwEeExt prob δ b := EeExt δ b * R_ext prob b`: agrees with `EstrippedOf (gwOuterStripDatum prob) δ`
  on `0 < Im b < 1/2`, is even, holomorphic, zero-free on `{|Im b| < 1/2 + η_δ}`, real and
  positive on `ℝ`, and satisfies the global strip bound `norm_gwEeExt_strip_le`.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.Complex
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter

namespace FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-! ### 1. General-datum stripped envelope `EstrippedOf` and bounded ratio amplitude `fQ` -/

/-- General-datum stripped envelope `ℰ_δ^{(D)}(b) = F_δ^{(D)}(ζ_D(b)) exp(-ΔΦ_δ^{(D)}(b))`
on `0 < Im b < 1/2`. -/
noncomputable def EstrippedOf (D : OuterStripDatum) (δ : ℝ) (b : ℂ) : ℂ :=
  fDelta D.Gout δ (zetaD b) * Complex.exp (-D.DeltaPhi δ b)

/-- Uniformly bounded log-ratio amplitude `f_Q(t) = aRel (nullAmp prob) t - 2 log (lamT t)`. -/
noncomputable def fQ (prob : FixedWeightProblem) (t : ℝ) : ℝ :=
  aRel (nullAmp prob) t - 2 * Real.log (lamT t)

private lemma amp_add'' {a b : ℝ → ℝ} (ha : Amp a) (hb : Amp b) :
    Amp (fun t => a t + b t) := by
  refine ⟨ha.cont.add hb.cont, fun t => by simp [ha.even t, hb.even t], ?_, fun y₀ => ?_⟩
  · obtain ⟨Ca, hCa⟩ := ha.bdd
    obtain ⟨Cb, hCb⟩ := hb.bdd
    refine ⟨max Ca 0 + max Cb 0, fun t => ?_⟩
    have := (Real.exp_pos |t|).le
    calc |a t + b t| ≤ |a t| + |b t| := abs_add_le _ _
      _ ≤ Ca * Real.exp |t| + Cb * Real.exp |t| := add_le_add (hCa t) (hCb t)
      _ ≤ (max Ca 0 + max Cb 0) * Real.exp |t| := by nlinarith [le_max_left Ca 0, le_max_left Cb 0]
  · obtain ⟨Ra, hRa, va, hva, hva_eq⟩ := ha.loc y₀
    obtain ⟨Rb, hRb, vb, hvb, hvb_eq⟩ := hb.loc y₀
    refine ⟨min Ra Rb, lt_min hRa hRb, fun ζ => va ζ + vb ζ,
      (hva.mono (Metric.ball_subset_ball (min_le_left _ _))).add
        (hvb.mono (Metric.ball_subset_ball (min_le_right _ _))), fun t ht => ?_⟩
    dsimp only
    rw [hva_eq t (lt_of_lt_of_le ht (min_le_left _ _)), hvb_eq t (lt_of_lt_of_le ht (min_le_right _ _))]
    push_cast; rfl

private lemma amp_smul'' (c : ℝ) {a : ℝ → ℝ} (ha : Amp a) :
    Amp (fun t => c * a t) := by
  refine ⟨continuous_const.mul ha.cont, fun t => by simp [ha.even t], ?_, fun y₀ => ?_⟩
  · obtain ⟨C, hC⟩ := ha.bdd
    refine ⟨|c| * max C 0, fun t => ?_⟩
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hC t).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.exp_pos _).le)) (abs_nonneg c)
  · obtain ⟨R, hR, v, hv, hv_eq⟩ := ha.loc y₀
    refine ⟨R, hR, fun ζ => (c : ℂ) * v ζ, (differentiableOn_const _).mul hv, fun t ht => ?_⟩
    dsimp only; rw [hv_eq t ht]; push_cast; rfl

private lemma hbarA_add'' {a b : ℝ → ℝ} (ha : Amp a) (hb : Amp b)
    {ζ : ℂ} (hζ : ζ ∈ closedStrip) :
    hbarA (fun t => a t + b t) ζ = hbarA a ζ + hbarA b ζ := by
  have := neBot_nhdsWithin_strip hζ
  have h1 := hbarA_tendsto (amp_add'' ha hb) hζ
  have h2 := (hbarA_tendsto ha hζ).add (hbarA_tendsto hb hζ)
  have heq : (fun w => genH (fun t => a t + b t) w) =ᶠ[𝓝[strip] ζ] fun w => genH a w + genH b w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    unfold genH
    rw [← integral_add (integrable_genH_integrand ha hw) (integrable_genH_integrand hb hw)]
    refine integral_congr_ae (Eventually.of_forall fun t => by push_cast; ring)
  exact tendsto_nhds_unique (h1.congr' heq) h2

private lemma hbarA_smul'' (c : ℝ) {a : ℝ → ℝ} (ha : Amp a)
    {ζ : ℂ} (hζ : ζ ∈ closedStrip) :
    hbarA (fun t => c * a t) ζ = (c : ℂ) * hbarA a ζ := by
  have := neBot_nhdsWithin_strip hζ
  have h1 := hbarA_tendsto (amp_smul'' c ha) hζ
  have h2 := (hbarA_tendsto ha hζ).const_mul (c : ℂ)
  have heq : (fun w => genH (fun t => c * a t) w) =ᶠ[𝓝[strip] ζ] fun w => (c : ℂ) * genH a w := by
    filter_upwards [self_mem_nhdsWithin] with w _
    unfold genH
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => by push_cast; ring)
  exact tendsto_nhds_unique (h1.congr' heq) h2

lemma amp_fQ (prob : FixedWeightProblem) : Amp (fQ prob) := by
  have heq : fQ prob = fun t => aRel (nullAmp prob) t + (-2) * Real.log (lamT t) := by
    ext t; unfold fQ; ring
  rw [heq]
  exact amp_add'' (amp_aRel (jetAmplitude_nullAmp prob)) (amp_smul'' (-2) amp_lamLog)

lemma fQ_even (prob : FixedWeightProblem) (t : ℝ) : fQ prob (-t) = fQ prob t :=
  (amp_fQ prob).even t

lemma fQ_bounds (prob : FixedWeightProblem) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |fQ prob t| ≤ M := by
  obtain ⟨lo, hlo, hAlo⟩ := (jetAmplitude_nullAmp prob).lower
  obtain ⟨hi, hAhi⟩ := (jetAmplitude_nullAmp prob).upper
  have hAξ : 0 < nullAmp prob xiStar := lt_of_lt_of_le hlo (hAlo xiStar le_rfl)
  have hM1 : 0 ≤ max |Real.log (lo / nullAmp prob xiStar)| |Real.log (hi / nullAmp prob xiStar)| :=
    le_trans (abs_nonneg _) (le_max_left _ _)
  have h1e : 0 < 1 - Real.exp (-(4 * π * xiStar)) := by
    rw [sub_pos, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos, xiStar_pos]
  have hM2 : 0 ≤ Real.log (1 / (1 - Real.exp (-(4 * π * xiStar)))) :=
    Real.log_nonneg ((one_le_div h1e).mpr (by linarith [Real.exp_pos (-(4 * π * xiStar))]))
  refine ⟨max |Real.log (lo / nullAmp prob xiStar)| |Real.log (hi / nullAmp prob xiStar)| +
      2 * Real.log (1 / (1 - Real.exp (-(4 * π * xiStar)))) + 1, by linarith, fun t => ?_⟩
  have hApos : 0 < nullAmp prob (xT t) := lt_of_lt_of_le hlo (hAlo _ (xiStar_le_xT t))
  have hrel : |aRel (nullAmp prob) t| ≤
      max |Real.log (lo / nullAmp prob xiStar)| |Real.log (hi / nullAmp prob xiStar)| := by
    unfold aRel
    rw [abs_le]
    have hlo' : Real.log (lo / nullAmp prob xiStar) ≤ Real.log (nullAmp prob (xT t) / nullAmp prob xiStar) :=
      Real.log_le_log (div_pos hlo hAξ) (div_le_div_of_nonneg_right (hAlo _ (xiStar_le_xT t)) hAξ.le)
    have hhi' : Real.log (nullAmp prob (xT t) / nullAmp prob xiStar) ≤ Real.log (hi / nullAmp prob xiStar) :=
      Real.log_le_log (div_pos hApos hAξ) (div_le_div_of_nonneg_right (hAhi _ (xiStar_le_xT t)) hAξ.le)
    constructor
    · linarith [neg_abs_le (Real.log (lo / nullAmp prob xiStar)),
        le_max_left |Real.log (lo / nullAmp prob xiStar)| |Real.log (hi / nullAmp prob xiStar)|]
    · linarith [le_abs_self (Real.log (hi / nullAmp prob xiStar)),
        le_max_right |Real.log (lo / nullAmp prob xiStar)| |Real.log (hi / nullAmp prob xiStar)|]
  have hlam := lamLog_bounds t
  have hlam' : |Real.log (lamT t)| ≤ Real.log (1 / (1 - Real.exp (-(4 * π * xiStar)))) := by
    rw [abs_of_nonneg hlam.1]; exact hlam.2
  unfold fQ
  calc |aRel (nullAmp prob) t - 2 * Real.log (lamT t)|
      ≤ |aRel (nullAmp prob) t| + |2 * Real.log (lamT t)| := abs_sub _ _
    _ = |aRel (nullAmp prob) t| + 2 * |Real.log (lamT t)| := by
        rw [abs_mul (2 : ℝ), show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
    _ ≤ _ := by linarith

lemma abs_re_hbarA_fQ_le (prob : FixedWeightProblem) :
    ∃ M : ℝ, 0 < M ∧ ∀ s ∈ closedStrip, |(hbarA (fQ prob) s).re| ≤ M := by
  obtain ⟨M, hMpos, hM⟩ := fQ_bounds prob
  obtain ⟨κ, hκ⟩ := re_hbarA_le (amp_fQ prob) (α := 0) (β := M) le_rfl
    (fun t => by rw [zero_mul, zero_add]; exact (abs_le.mp (hM t)).2)
  refine ⟨M, hMpos, fun s hs => abs_le.mpr ⟨?_, ?_⟩⟩
  · exact re_hbarA_ge (amp_fQ prob) (fun t => (abs_le.mp (hM t)).1) hs
  · have := hκ s hs; simpa using this

/-! ### 2. Exact `halfDisc` factorisation `GoutWA = Gout * R4c^{2p} * exp(hbarA fQ ∘ sInv)` -/

private lemma convex_halfDisc : Convex ℝ halfDisc := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * 1 + b * 1 := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith [hy.1]
          · rcases eq_or_lt_of_le hb with rfl | hb'
            · have ha1 : a = 1 := by linarith
              subst ha1; linarith [hx.1]
            · linarith [mul_lt_mul_of_pos_left hx.1 ha', mul_lt_mul_of_pos_left hy.1 hb']
      _ = 1 := by linarith
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy.2
    · nlinarith [hx.2, hy.2]

private lemma exp_two_Hxb_mul_qHat_eq_R4c_sq {z : ℂ} (hz : z ∈ halfDisc) :
    Complex.exp ((2 : ℂ) * Hxb (sInv z)) * (qHat z) ^ (-(1 / 2 : ℂ)) = R4c z ^ 2 := by
  set F : ℂ → ℂ := fun w =>
    Complex.exp ((2 : ℂ) * Hxb (sInv w)) * (qHat w) ^ (-(1 / 2 : ℂ)) / R4c w ^ 2
  have hsq : ∀ w ∈ halfDisc, F w ^ 2 = 1 := by
    intro w hw
    have hs : sInv w ∈ unitStrip := sInv_mem_strip hw
    have hscl : sInv w ∈ unitStripCl := unitStrip_subset_cl hs
    have hstan : sTan (sInv w) = w := sTan_sInv (halfDisc_ne_pm_I hw).1 (halfDisc_ne_pm_I hw).2
    have hq_ne : qHat w ≠ 0 := Complex.slitPlane_ne_zero (qHat_mem_slit hw)
    have hR4_ne : R4c w ≠ 0 := R4c_ne_zero hw
    have h4 : Complex.exp ((4 : ℂ) * Hxb (sInv w)) = Kfun (sInv w) := by
      rw [exp_four_Hxb hscl, Kb_of_mem hs]
    have hK_eq : Kfun (sInv w) = qHat w * R4c w ^ 4 := by
      rw [Kfun_eq_qHat hs, hstan]
      have hu : Complex.cos ((π : ℂ) * sInv w) = uC w :=
        calc Complex.cos ((π : ℂ) * sInv w) = cC (sInv w) := rfl
          _ = uC (sTan (sInv w)) := (uC_sTan hscl).symm
          _ = uC w := by rw [hstan]
      have hH3 : H3 w = R4c w ^ 4 := (R4c_pow_four (z := w)).symm
      rw [← hH3]; unfold H3 gS; rw [hu]; ring
    have hpow_exp : Complex.exp ((2 : ℂ) * Hxb (sInv w)) ^ 2 = Complex.exp ((4 : ℂ) * Hxb (sInv w)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hpow_q : ((qHat w) ^ (-(1 / 2 : ℂ))) ^ 2 = (qHat w)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_nat_mul]
      push_cast
      rw [show (2 : ℂ) * (Complex.log (qHat w) * (-(1 / 2 : ℂ))) = -Complex.log (qHat w) by ring,
        Complex.exp_neg, Complex.exp_log hq_ne]
    dsimp only [F]
    rw [div_pow, mul_pow, hpow_exp, hpow_q, h4, hK_eq]
    have hR4_4 : (R4c w ^ 2) ^ 2 = R4c w ^ 4 := by ring
    rw [hR4_4]
    field_simp [hq_ne, pow_ne_zero 4 hR4_ne]
  have hF_cont : ContinuousOn F halfDisc := by
    intro w hw
    have hs : sInv w ∈ strip := sInv_mem_strip hw
    have h12 := halfDisc_ne_special hw
    have hs_diff : DifferentiableAt ℂ sInv w := differentiableAt_sInv (subset_closure hw) h12.1 h12.2.1
    have hH_diff : DifferentiableAt ℂ Hxb (sInv w) :=
      differentiableOn_Hxb.differentiableAt (isOpen_strip.mem_nhds hs)
    have h1 : DifferentiableAt ℂ (fun x => Complex.exp ((2 : ℂ) * Hxb (sInv x))) w :=
      ((differentiableAt_const _).mul (hH_diff.comp w hs_diff)).cexp
    have h2 : DifferentiableAt ℂ (fun x => (qHat x) ^ (-(1 / 2 : ℂ))) w :=
      (differentiableOn_qHat.differentiableAt (isOpen_halfDisc.mem_nhds hw)).cpow_const (qHat_mem_slit hw)
    have h3 : DifferentiableAt ℂ (fun x => R4c x ^ 2) w :=
      (differentiableOn_R4c.differentiableAt (isOpen_halfDisc.mem_nhds hw)).pow 2
    exact ((h1.mul h2).div h3 (pow_ne_zero 2 (R4c_ne_zero hw))).continuousAt.continuousWithinAt
  -- Evaluate at z₀ = zetaD (I/4) ∈ halfDisc ∩ ℝ_{>0}
  set b0 : ℂ := ((1 / 4 : ℝ) : ℂ) * Complex.I
  have hb0_im : 0 < b0.im ∧ b0.im < 1 / 2 := by simp [b0]; norm_num
  set z0 : ℂ := zetaD b0
  have hz0 : z0 ∈ halfDisc := zetaD_mem_halfDisc hb0_im.1 hb0_im.2
  have hz0_real : starRingEnd ℂ z0 = z0 := by
    have hb0_strip : b0 ∈ imStrip := ⟨hb0_im.1, by linarith [hb0_im.2]⟩
    have hcosh : Complex.cosh ((π : ℂ) * b0) = ((Real.cos (π / 4) : ℝ) : ℂ) := by
      rw [show (π : ℂ) * b0 = ((π / 4 : ℝ) : ℂ) * Complex.I by simp [b0]; ring,
        Complex.cosh_mul_I, ← Complex.ofReal_cos]
    have hcos_lt : Real.cos (π / 4) < √2 := by
      have : Real.cos (π / 4) ≤ 1 := Real.cos_le_one _
      have : (1 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      linarith
    have hcos_pos : 0 < Real.cos (π / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hrat_pos : 0 < (√2 - Real.cos (π / 4)) / (√2 + Real.cos (π / 4)) :=
      div_pos (by linarith) (by linarith)
    have hz0_eq : z0 = (((√((√2 - Real.cos (π / 4)) / (√2 + Real.cos (π / 4)))) : ℝ) : ℂ) := by
      unfold z0 zetaD
      rw [hcosh, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div,
        show (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hrat_pos.le, ← Real.sqrt_eq_rpow]
    rw [hz0_eq, Complex.conj_ofReal]
  have hF_z0_re_pos : 0 < (F z0).re := by
    have hs0_conj : starRingEnd ℂ (sInv z0) = sInv z0 := by
      rw [← sInv_conj hz0, hz0_real]
    have hH0_im : (Hxb (sInv z0)).im = 0 :=
      im_Hxb_real (strip_subset_closedStrip (sInv_mem_strip hz0)) hs0_conj
    have hexp0 : Complex.exp ((2 : ℂ) * Hxb (sInv z0)) =
        ((Real.exp (2 * (Hxb (sInv z0)).re) : ℝ) : ℂ) := by
      have harg : (2 : ℂ) * Hxb (sInv z0) = ((2 * (Hxb (sInv z0)).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hH0_im]
      rw [harg, Complex.ofReal_exp]
    have hq0_conj : starRingEnd ℂ (qHat z0) = qHat z0 := by
      rw [← qHat_conj hz0, hz0_real]
    have hq0_im : (qHat z0).im = 0 := Complex.conj_eq_iff_im.mp hq0_conj
    have hq0_re : 0 < (qHat z0).re := by
      rcases Complex.mem_slitPlane_iff.mp (qHat_mem_slit hz0) with h | h
      · exact h
      · exact absurd hq0_im h
    have hq0_pow : (qHat z0) ^ (-(1 / 2 : ℂ)) = (((qHat z0).re ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      have hq0_eq : qHat z0 = (((qHat z0).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hq0_im])
      conv_lhs => rw [hq0_eq]
      rw [show -(1 / 2 : ℂ) = (((-(1 / 2 : ℝ)) : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hq0_re.le]
    -- Show R4c z0 ^ 2 is positive real via R4c_zetaD_sq_eq
    have hR4_sq : ∃ r : ℝ, 0 < r ∧ R4c z0 ^ 2 = (r : ℂ) := by
      have hsq0 := R4c_zetaD_sq_eq hb0_im.1 hb0_im.2
      have hzd_re : 0 < z0.re := hz0.2
      have hzd_im : z0.im = 0 := Complex.conj_eq_iff_im.mp hz0_real
      have hzd_lt1 : z0.re < 1 := by
        have h1 := hz0.1
        rw [Complex.norm_def, Complex.normSq_apply, hzd_im, mul_zero, add_zero, ← sq,
          Real.sqrt_sq hzd_re.le] at h1
        exact h1
      have hzd_eq : z0 = ((z0.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hzd_im])
      have h1 : (1 + 2 * z0 - z0 ^ 2) / (1 + z0 ^ 2) =
          (((1 + 2 * z0.re - z0.re ^ 2) / (1 + z0.re ^ 2) : ℝ) : ℂ) := by
        conv_lhs => rw [hzd_eq]
        push_cast; ring
      have h1_pos : 0 < (1 + 2 * z0.re - z0.re ^ 2) / (1 + z0.re ^ 2) :=
        div_pos (by nlinarith) (by positivity)
      have hsh : Complex.sinh ((π : ℂ) * b0) = ((Real.sin (π / 4) : ℝ) : ℂ) * Complex.I := by
        rw [show (π : ℂ) * b0 = ((π / 4 : ℝ) : ℂ) * Complex.I by simp [b0]; ring,
          Complex.sinh_mul_I, ← Complex.ofReal_sin]
      have h2 : (π : ℂ) * b0 / Complex.sinh ((π : ℂ) * b0) =
          (((π / 4) / Real.sin (π / 4) : ℝ) : ℂ) := by
        rw [hsh, show (π : ℂ) * b0 = ((π / 4 : ℝ) : ℂ) * Complex.I by simp [b0]; ring]
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        push_cast; field_simp
      have h2_pos : 0 < (π / 4) / Real.sin (π / 4) :=
        div_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
      refine ⟨(1 + 2 * z0.re - z0.re ^ 2) / (1 + z0.re ^ 2) * ((π / 4) / Real.sin (π / 4)) / kap ^ 2,
        div_pos (mul_pos h1_pos h2_pos) (pow_pos kap_pos 2), ?_⟩
      change R4c (zetaD b0) ^ 2 = _
      rw [hsq0]
      change (1 + 2 * z0 - z0 ^ 2) / (1 + z0 ^ 2) * ((π : ℂ) * b0 / Complex.sinh ((π : ℂ) * b0)) / (kap : ℂ) ^ 2 = _
      rw [h1, h2]; push_cast; ring
    obtain ⟨r, hr_pos, hr_eq⟩ := hR4_sq
    dsimp only [F]
    rw [hexp0, hq0_pow, hr_eq, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    positivity
  have hF_z0 : F z0 = 1 := by
    rcases sq_eq_one_iff.mp (hsq z0 hz0) with h | h
    · exact h
    · exfalso; rw [h] at hF_z0_re_pos; simp at hF_z0_re_pos; linarith
  have hF_one : ∀ w ∈ halfDisc, F w = 1 := by
    have hpre := convex_halfDisc.isPreconnected
    have hU : IsOpen {w : ℂ | ‖w - 1‖ < 1} := isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have hV : IsOpen {w : ℂ | ‖w + 1‖ < 1} := isOpen_lt (continuous_id.add continuous_const).norm continuous_const
    have hsub : halfDisc ⊆ (F ⁻¹' {w : ℂ | ‖w - 1‖ < 1}) ∪ (F ⁻¹' {w : ℂ | ‖w + 1‖ < 1}) := by
      intro w hw
      rcases sq_eq_one_iff.mp (hsq w hw) with h | h
      · left; simp [h]
      · right; simp [h]
    have hdisj : Disjoint (halfDisc ∩ (F ⁻¹' {w : ℂ | ‖w - 1‖ < 1})) (halfDisc ∩ (F ⁻¹' {w : ℂ | ‖w + 1‖ < 1})) := by
      rw [Set.disjoint_left]
      intro w hw1 hw2
      have h1 : ‖F w - 1‖ < 1 := hw1.2
      have h2 : ‖F w + 1‖ < 1 := hw2.2
      have htri : (2 : ℝ) = ‖(F w + 1) - (F w - 1)‖ := by
        rw [show (F w + 1) - (F w - 1) = (2 : ℂ) by ring]; norm_num
      linarith [norm_sub_le (F w + 1) (F w - 1)]
    -- Use ContinuousOn.isPreconnected_image to show F '' halfDisc is preconnected
    have himg : IsPreconnected (F '' halfDisc) := hpre.image F hF_cont
    intro w hw
    by_contra hne
    have hFw : F w = -1 := (sq_eq_one_iff.mp (hsq w hw)).resolve_left hne
    have hne_inter := himg {x : ℂ | ‖x - 1‖ < 1} {x : ℂ | ‖x + 1‖ < 1} hU hV
      (fun x hx => by
        rcases hx with ⟨y, hy, rfl⟩
        exact hsub hy)
      ⟨1, ⟨z0, hz0, hF_z0⟩, by simp⟩
      ⟨-1, ⟨w, hw, hFw⟩, by simp⟩
    obtain ⟨x, -, hx1, hx2⟩ := hne_inter
    have h1 : ‖x - 1‖ < 1 := hx1
    have h2 : ‖x + 1‖ < 1 := hx2
    have htri : (2 : ℝ) = ‖(x + 1) - (x - 1)‖ := by
      rw [show (x + 1) - (x - 1) = (2 : ℂ) by ring]; norm_num
    linarith [norm_sub_le (x + 1) (x - 1)]
  have h1 := hF_one z hz
  dsimp only [F] at h1
  exact (div_eq_one_iff_eq (pow_ne_zero 2 (R4c_ne_zero hz))).mp h1

/-- Exact `halfDisc` factorisation of `GoutWA prob.w (nullAmp prob)` against Virasoro `Gout`:
`GoutWA prob.w (nullAmp prob) z = Gout z * R4c z ^ (2 * (prob.w - 1)) * exp (hbarA (fQ prob) (sInv z))`. -/
theorem goutWA_eq_gout_mul_halfDisc (prob : FixedWeightProblem) {z : ℂ} (hz : z ∈ halfDisc) :
    GoutWA prob.w (nullAmp prob) z =
      Gout z * R4c z ^ (2 * (prob.w - 1)) * Complex.exp (hbarA (fQ prob) (sInv z)) := by
  have hs : sInv z ∈ closedStrip := strip_subset_closedStrip (sInv_mem_strip hz)
  have hq_ne : qHat z ≠ 0 := Complex.slitPlane_ne_zero (qHat_mem_slit hz)
  have haXb_eq : aXb = fun t => (1 / 4 : ℝ) * aW t := by
    ext t; unfold aXb aW
    rw [Real.log_div (xT_pos t).ne' xiStar_pos.ne', Real.log_div (bT_pos t).ne' xiStar_pos.ne']; ring
  have hamp_aXb : Amp aXb := by rw [haXb_eq]; exact amp_smul'' (1 / 4) amp_aW
  have hHxb : hbarA aXb (sInv z) = Hxb (sInv z) := by
    have hsum : aAmp = fun t => aXb t + aRest t := funext aAmp_eq_aXb_add_aRest
    have hbar_sum : hbarA aAmp (sInv z) = hbarA aXb (sInv z) + hbarA aRest (sInv z) := by
      conv_lhs => rw [hsum]
      exact hbarA_add'' hamp_aXb amp_aRest hs
    unfold Hxb; linear_combination -hbar_sum
  set p : ℕ := prob.w - 1
  have haWA_eq : aWA prob.w (nullAmp prob) =
      fun t => (aAmp t + (2 * (p : ℝ)) * aXb t) + fQ prob t := by
    ext t; unfold aWA fQ
    have h2 : aW t = 4 * aXb t := by have := congrFun haXb_eq t; linarith
    rw [h2]; ring
  have hbar_eq : hbarA (aWA prob.w (nullAmp prob)) (sInv z) =
      hbarA aAmp (sInv z) + ((2 * (p : ℝ) : ℝ) : ℂ) * Hxb (sInv z) + hbarA (fQ prob) (sInv z) := by
    rw [haWA_eq,
      hbarA_add'' (amp_add'' amp_aAmp (amp_smul'' (2 * (p : ℝ)) hamp_aXb)) (amp_fQ prob) hs,
      hbarA_add'' amp_aAmp (amp_smul'' (2 * (p : ℝ)) hamp_aXb) hs,
      hbarA_smul'' (2 * (p : ℝ)) hamp_aXb hs, hHxb]
  have hexp_p : Complex.exp (((2 * (p : ℝ) : ℝ) : ℂ) * Hxb (sInv z)) *
      (qHat z) ^ (-((p : ℝ) / 2 : ℝ) : ℂ) = R4c z ^ (2 * p) := by
    have hbase := exp_two_Hxb_mul_qHat_eq_R4c_sq hz
    have h1 : Complex.exp (((2 * (p : ℝ) : ℝ) : ℂ) * Hxb (sInv z)) =
        Complex.exp ((2 : ℂ) * Hxb (sInv z)) ^ p := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h2 : (qHat z) ^ (-(((p : ℝ) / 2 : ℝ) : ℂ)) = ((qHat z) ^ (-(1 / 2 : ℂ))) ^ p := by
      rw [Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [h1, show (-((p : ℝ) / 2 : ℝ) : ℂ) = -(((p : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, h2,
      ← mul_pow, hbase, ← pow_mul]
  have hq_split : (qBd z) ^ (-(((2 * (p : ℝ) + 1) / 4 : ℝ) : ℂ)) =
      (qBd z) ^ (-(1 / 4 : ℂ)) * (qHat z) ^ (-((p : ℝ) / 2 : ℝ) : ℂ) := by
    rw [qBd_of_mem hz, Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne,
      Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_add]
    congr 1; push_cast; ring
  unfold GoutWA Gout
  rw [hbar_eq, Complex.exp_add, Complex.exp_add, hq_split]
  calc Complex.exp (hbarA aAmp (sInv z)) * Complex.exp (((2 * (p : ℝ) : ℝ) : ℂ) * Hxb (sInv z)) *
        Complex.exp (hbarA (fQ prob) (sInv z)) * (1 - z) ^ (1 / 2 : ℂ) / (1 + z) ^ 2 *
        ((qBd z) ^ (-(1 / 4 : ℂ)) * (qHat z) ^ (-((p : ℝ) / 2 : ℝ) : ℂ))
      = (Complex.exp (hbarA aAmp (sInv z)) * (1 - z) ^ (1 / 2 : ℂ) / (1 + z) ^ 2 *
          (qBd z) ^ (-(1 / 4 : ℂ))) *
        (Complex.exp (((2 * (p : ℝ) : ℝ) : ℂ) * Hxb (sInv z)) * (qHat z) ^ (-((p : ℝ) / 2 : ℝ) : ℂ)) *
        Complex.exp (hbarA (fQ prob) (sInv z)) := by ring
    _ = _ := by rw [hexp_p]

/-! ### 3. `δ`-independent phase difference `DeltaPhi_diff prob` -/

/-- Reference `δ` inside both the Virasoro and general-weight `OuterS4b` ranges. -/
noncomputable def deltaRef (prob : FixedWeightProblem) : ℝ :=
  min (1 / 16) (min (Classical.choose outerS4b) (Classical.choose (outerS4bOf (gwOuterStripDatum prob)))) / 2

private lemma deltaRef_bounds (prob : FixedWeightProblem) :
    0 < deltaRef prob ∧ deltaRef prob < 1 / 10 ∧
      deltaRef prob < Classical.choose outerS4b ∧
      deltaRef prob < Classical.choose (outerS4bOf (gwOuterStripDatum prob)) := by
  have h1 := (Classical.choose_spec outerS4b).1
  have h2 := (Classical.choose_spec (outerS4bOf (gwOuterStripDatum prob))).1
  have hpos : 0 < deltaRef prob := by unfold deltaRef; positivity
  have hle1 : deltaRef prob ≤ (1 / 16 : ℝ) / 2 :=
    div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
  have hlt2 : deltaRef prob < Classical.choose outerS4b := by
    have : deltaRef prob ≤ Classical.choose outerS4b / 2 :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) two_pos.le
    linarith
  have hlt3 : deltaRef prob < Classical.choose (outerS4bOf (gwOuterStripDatum prob)) := by
    have : deltaRef prob ≤ Classical.choose (outerS4bOf (gwOuterStripDatum prob)) / 2 :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) two_pos.le
    linarith
  exact ⟨hpos, by linarith, hlt2, hlt3⟩

/-- `δ`-independent phase potential difference `ΔΦ_δ^{Vir} - ΔΦ_δ^{(w,Q)}`. -/
noncomputable def DeltaPhi_diff (prob : FixedWeightProblem) (b : ℂ) : ℂ :=
  virasoroOuterStripDatum.DeltaPhi (deltaRef prob) b -
    (gwOuterStripDatum prob).DeltaPhi (deltaRef prob) b

lemma DeltaPhi_sub_eq_diff (prob : FixedWeightProblem) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {b : ℂ} (hb : b ∈ imStrip) :
    virasoroOuterStripDatum.DeltaPhi δ b - (gwOuterStripDatum prob).DeltaPhi δ b =
      DeltaPhi_diff prob b := by
  have href := deltaRef_bounds prob
  have href4 : deltaRef prob < 1 / 4 := by linarith [href.2.1]
  have hint_fn : ∀ (D : OuterStripDatum) {d : ℝ}, 0 < d → d < 1 / 4 →
      IntegrableOn (fun y => ((deriv (D.dphi d) y : ℝ) : ℂ) * phiY y b) (Ioi xiStar) := by
    intro D d hd0 hd1
    set ε := min (b.im / 2) ((1 - b.im) / 2)
    have hε0 : 0 < ε := lt_min (by linarith [hb.1]) (by linarith [hb.2])
    have hε1 : ε < 1 / 2 := by
      have := min_le_left (b.im / 2) ((1 - b.im) / 2)
      have := min_le_right (b.im / 2) ((1 - b.im) / 2)
      linarith
    have hbε : b ∈ stripEps ε := ⟨by linarith [min_le_left (b.im / 2) ((1 - b.im) / 2)],
      by linarith [min_le_right (b.im / 2) ((1 - b.im) / 2)]⟩
    exact integrable_param (integrableOn_dphiOf_deriv D hd0 hd1) (continuous_phiY_y hb)
      (fun y => norm_phiY_le_of_stripEps hε0 hε1 hbε)
  have hderiv_diff : ∀ {d : ℝ} {y : ℝ}, xiStar < y →
      deriv (virasoroOuterStripDatum.dphi d) y - deriv ((gwOuterStripDatum prob).dphi d) y =
      deriv (fun x => (gwOuterStripDatum prob).thetaOutX x - virasoroOuterStripDatum.thetaOutX x) y := by
    intro d y hy
    have h1 : DifferentiableAt ℝ (virasoroOuterStripDatum.dphi d) y := by
      have hev : ∀ᶠ w in 𝓝 y, xiStar < w := Ioi_mem_nhds hy
      have hF : virasoroOuterStripDatum.dphi d =ᶠ[𝓝 y]
          fun w => -virasoroOuterStripDatum.thetaOutT (tauOfX w) + gfun (1 - d) (tauOfX w) :=
        hev.mono fun w hw => dphiOf_eq virasoroOuterStripDatum hw
      obtain ⟨_, -, Θ1, _, hd1, -, -⟩ := virasoroOuterStripDatum.thetaOutT_data
      exact (((hd1 (tauOfX y)).neg.add (hasDerivAt_gfun _ (tauOfX y))).scomp y
        (hasDerivAt_tauOfX hy)).congr_of_eventuallyEq hF |>.differentiableAt
    have h2 : DifferentiableAt ℝ ((gwOuterStripDatum prob).dphi d) y := by
      have hev : ∀ᶠ w in 𝓝 y, xiStar < w := Ioi_mem_nhds hy
      have hF : (gwOuterStripDatum prob).dphi d =ᶠ[𝓝 y]
          fun w => -(gwOuterStripDatum prob).thetaOutT (tauOfX w) + gfun (1 - d) (tauOfX w) :=
        hev.mono fun w hw => dphiOf_eq (gwOuterStripDatum prob) hw
      obtain ⟨_, -, Θ1, _, hd1, -, -⟩ := (gwOuterStripDatum prob).thetaOutT_data
      exact (((hd1 (tauOfX y)).neg.add (hasDerivAt_gfun _ (tauOfX y))).scomp y
        (hasDerivAt_tauOfX hy)).congr_of_eventuallyEq hF |>.differentiableAt
    rw [← deriv_sub h1 h2]
    congr 1; ext x; dsimp only [Pi.sub_apply]; unfold OuterStripDatum.dphi; ring
  have hdiff_eq : ∀ {d : ℝ}, 0 < d → d < 1 / 4 →
      virasoroOuterStripDatum.DeltaPhi d b - (gwOuterStripDatum prob).DeltaPhi d b =
        (1 / (π : ℂ)) * ∫ y in Ioi xiStar,
          ((deriv (fun x => (gwOuterStripDatum prob).thetaOutX x - virasoroOuterStripDatum.thetaOutX x) y : ℝ) : ℂ) *
            phiY y b := by
    intro d hd0 hd1
    unfold OuterStripDatum.DeltaPhi
    rw [← mul_sub, ← integral_sub (hint_fn virasoroOuterStripDatum hd0 hd1)
      (hint_fn (gwOuterStripDatum prob) hd0 hd1)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [← sub_mul, ← Complex.ofReal_sub, hderiv_diff hy]
  unfold DeltaPhi_diff
  rw [hdiff_eq hδ0 hδ1, hdiff_eq href.1 href4]

lemma differentiableOn_DeltaPhi_diff (prob : FixedWeightProblem) :
    DifferentiableOn ℂ (DeltaPhi_diff prob) imStrip := by
  have href := deltaRef_bounds prob
  have href4 : deltaRef prob < 1 / 4 := by linarith [href.2.1]
  unfold DeltaPhi_diff
  exact (differentiableOn_DeltaPhiOf_imStrip virasoroOuterStripDatum href.1 href4).sub
    (differentiableOn_DeltaPhiOf_imStrip (gwOuterStripDatum prob) href.1 href4)

lemma norm_DeltaPhi_diff_band_le (prob : FixedWeightProblem) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ bandUpper (1 / 4), ‖DeltaPhi_diff prob b‖ ≤ C := by
  have href := deltaRef_bounds prob
  obtain ⟨-, -, -, C1, hC1, h1⟩ := Classical.choose_spec outerS4b
  obtain ⟨-, -, -, C2, hC2, h2⟩ := Classical.choose_spec (outerS4bOf (gwOuterStripDatum prob))
  refine ⟨C1 + C2, by positivity, fun b hb => ?_⟩
  unfold DeltaPhi_diff
  calc ‖virasoroOuterStripDatum.DeltaPhi (deltaRef prob) b -
          (gwOuterStripDatum prob).DeltaPhi (deltaRef prob) b‖
      ≤ ‖virasoroOuterStripDatum.DeltaPhi (deltaRef prob) b‖ +
          ‖(gwOuterStripDatum prob).DeltaPhi (deltaRef prob) b‖ := norm_sub_le _ _
    _ ≤ C1 + C2 := add_le_add ((h1 (deltaRef prob) href.1 href.2.2.1).2.2 b hb).1
        ((h2 (deltaRef prob) href.1 href.2.2.2).2.2 b hb).1

lemma abs_re_DeltaPhi_diff_interior_le (prob : FixedWeightProblem) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℂ, 0 < b.im → b.im ≤ 7 / 16 → |(DeltaPhi_diff prob b).re| ≤ C := by
  have href := deltaRef_bounds prob
  have href4 : deltaRef prob < 1 / 4 := by linarith [href.2.1]
  obtain ⟨C1, hC1, h1⟩ := abs_re_DeltaPhiOf_interior_le virasoroOuterStripDatum
  obtain ⟨C2, hC2, h2⟩ := abs_re_DeltaPhiOf_interior_le (gwOuterStripDatum prob)
  refine ⟨C1 + C2, by positivity, fun b hb0 hb1 => ?_⟩
  unfold DeltaPhi_diff
  rw [Complex.sub_re]
  exact (abs_sub _ _).trans (add_le_add (h1 (deltaRef prob) href.1 href4 b hb0 hb1)
    (h2 (deltaRef prob) href.1 href4 b hb0 hb1))

/-! ### 4. Positive real boundary limits of `EstrippedOf (gwOuterStripDatum prob)` on `ℝ` -/

private lemma fDelta_gw_slit_dphi (prob : FixedWeightProblem) {δ x : ℝ} (_hδ0 : 0 < δ) (_hδ1 : δ < 1)
    (hx : xiStar < x) :
    ∃ ρ : ℝ, 0 < ρ ∧ fDelta (gwOuterStripDatum prob).Gout δ (Complex.I * (yOfX x : ℂ)) =
      (ρ : ℂ) * Complex.exp (Complex.I * ((gwOuterStripDatum prob).dphi δ x : ℂ)) := by
  have hy := yOfX_mem hx
  set y : ℝ := yOfX x
  have hW : 0 < (gwOuterStripDatum prob).Wslit y := by
    change 0 < WslitWA prob.w (nullAmp prob) y
    obtain ⟨lo, hlo, hAlo⟩ := (jetAmplitude_nullAmp prob).lower
    have hxi := xiStar_pos
    have hAξ : 0 < nullAmp prob xiStar := lt_of_lt_of_le hlo (hAlo xiStar le_rfl)
    have hxge : xiStar ≤ xOf y := by
      rw [← tanh_slitTau hy, xOf_tanh]; exact xiStar_le_xT (slitTau y)
    have hAx : 0 < nullAmp prob (xOf y) := lt_of_lt_of_le hlo (hAlo _ hxge)
    have hxp : 0 < xOf y := xOf_pos hy
    have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have h2 : 0 < 1 + 6 * y ^ 2 + y ^ 4 := by positivity
    unfold WslitWA; positivity
  have hm_polar : mEps δ (Complex.I * (y : ℂ)) =
      ((((1 + y ^ 2) / (1 + ((1 - δ) * y) ^ 2)) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((1 / 2) * (Real.arctan ((1 - δ) * y) - Real.arctan y) : ℝ) : ℂ)) := by
    have h1 : (1 : ℂ) - Complex.I * (y : ℂ) =
        ((√(1 + y ^ 2) : ℝ) : ℂ) * Complex.exp (((-Real.arctan y : ℝ) : ℂ) * Complex.I) := by
      have := polar_re_pos (a := 1) one_pos (-y)
      rw [div_one, Real.arctan_neg] at this
      rw [show (1 : ℂ) - Complex.I * (y : ℂ) = ((1 : ℝ) : ℂ) + (((-y : ℝ)) : ℂ) * Complex.I by push_cast; ring]
      convert this using 3; ring_nf
    have h2 : (1 : ℂ) - ((1 - δ : ℝ) : ℂ) * (Complex.I * (y : ℂ)) =
        ((√(1 + ((1 - δ) * y) ^ 2) : ℝ) : ℂ) * Complex.exp (((-Real.arctan ((1 - δ) * y) : ℝ) : ℂ) * Complex.I) := by
      have := polar_re_pos (a := 1) one_pos (-((1 - δ) * y))
      rw [div_one, Real.arctan_neg] at this
      rw [show (1 : ℂ) - ((1 - δ : ℝ) : ℂ) * (Complex.I * (y : ℂ)) =
          ((1 : ℝ) : ℂ) + (((-((1 - δ) * y) : ℝ)) : ℂ) * Complex.I by push_cast; ring]
      convert this using 3; ring_nf
    have hs1 : 0 < √(1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : 0 < √(1 + ((1 - δ) * y) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have ha1 := abs_lt.mp (show |Real.arctan y| < π / 2 from abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩)
    have ha2 := abs_lt.mp (show |Real.arctan ((1 - δ) * y)| < π / 2 from abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩)
    have hlog1 : Complex.log ((1 : ℂ) - Complex.I * (y : ℂ)) =
        ((Real.log (√(1 + y ^ 2)) : ℝ) : ℂ) + (((-Real.arctan y : ℝ) : ℂ) * Complex.I) := by
      have he : (1 : ℂ) - Complex.I * (y : ℂ) =
          Complex.exp (((Real.log (√(1 + y ^ 2)) : ℝ) : ℂ) + (((-Real.arctan y : ℝ) : ℂ) * Complex.I)) := by
        rw [h1, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hs1]
      rw [he, Complex.log_exp]
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]; linarith
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]; linarith
    have hlog2 : Complex.log ((1 : ℂ) - ((1 - δ : ℝ) : ℂ) * (Complex.I * (y : ℂ))) =
        ((Real.log (√(1 + ((1 - δ) * y) ^ 2)) : ℝ) : ℂ) + (((-Real.arctan ((1 - δ) * y) : ℝ) : ℂ) * Complex.I) := by
      have he : (1 : ℂ) - ((1 - δ : ℝ) : ℂ) * (Complex.I * (y : ℂ)) =
          Complex.exp (((Real.log (√(1 + ((1 - δ) * y) ^ 2)) : ℝ) : ℂ) +
            (((-Real.arctan ((1 - δ) * y) : ℝ) : ℂ) * Complex.I)) := by
        rw [h2, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hs2]
      rw [he, Complex.log_exp]
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]; linarith
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]; linarith
    unfold mEps
    rw [hlog1, hlog2]
    have harg : (1 / 2 : ℂ) * (((Real.log (√(1 + y ^ 2)) : ℝ) : ℂ) + ((-Real.arctan y : ℝ) : ℂ) * Complex.I -
        (((Real.log (√(1 + ((1 - δ) * y) ^ 2)) : ℝ) : ℂ) + ((-Real.arctan ((1 - δ) * y) : ℝ) : ℂ) * Complex.I)) =
        ((((1 / 2) * (Real.log (√(1 + y ^ 2)) - Real.log (√(1 + ((1 - δ) * y) ^ 2))) : ℝ) : ℂ)) +
          Complex.I * (((1 / 2) * (Real.arctan ((1 - δ) * y) - Real.arctan y) : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp]
    congr 2
    rw [← Real.log_div hs1.ne' hs2.ne', ← Real.sqrt_div (by positivity), Real.sqrt_eq_rpow,
      Real.log_rpow (by positivity), show (1 / 2) * ((1 / 2) * Real.log ((1 + y ^ 2) / (1 + ((1 - δ) * y) ^ 2))) =
        Real.log (((1 + y ^ 2) / (1 + ((1 - δ) * y) ^ 2)) ^ ((1 : ℝ) / 4)) by
        rw [Real.log_rpow (by positivity)]; ring,
      Real.exp_log (by positivity)]
  have hG := (gwOuterStripDatum prob).gout_polar y hy
  have h1y : (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 = ((1 - y ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [mul_pow, Complex.I_sq]; ring
  have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hτ : slitTau y = tauOfX x := by
    unfold slitTau
    have := yOfX_eq hx
    unfold tt at this
    rw [show y = Real.tanh (π * tauOfX x / 4) from this, Real.artanh_tanh]
    field_simp [Real.pi_ne_zero]
  refine ⟨((1 + y ^ 2) / (1 + ((1 - δ) * y) ^ 2)) ^ ((1 : ℝ) / 4) * ((1 - y ^ 2) / (gwOuterStripDatum prob).Wslit y),
    by positivity, ?_⟩
  unfold fDelta fStar
  rw [hm_polar, h1y, hG, hτ]
  have hWne : ((gwOuterStripDatum prob).Wslit y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW.ne'
  have hene : Complex.exp (Complex.I * ((gwOuterStripDatum prob).thetaOutT (tauOfX x) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hdphi : ((gwOuterStripDatum prob).dphi δ x : ℂ) =
      -((gwOuterStripDatum prob).thetaOutT (tauOfX x) : ℂ) +
        (((1 / 2) * (Real.arctan ((1 - δ) * y) - Real.arctan y) : ℝ) : ℂ) := by
    unfold OuterStripDatum.dphi OuterStripDatum.thetaOutX; push_cast; rfl
  rw [hdphi, mul_add, mul_neg, Complex.exp_add, Complex.exp_neg]
  push_cast; field_simp [hWne, hene]

private lemma hev_zetaD_mem_halfDisc' (x : ℝ) :
    ∀ᶠ b in 𝓝[upperHalf] (x : ℂ), zetaD b ∈ closure halfDisc \ singPts := by
  have h2 : ∀ᶠ b in 𝓝[upperHalf] (x : ℂ), b.im < 1 / 2 :=
    nhdsWithin_le_nhds ((Complex.continuous_im.tendsto (x : ℂ)).eventually (gt_mem_nhds (by simp : (x : ℂ).im < 1 / 2)))
  filter_upwards [self_mem_nhdsWithin, h2] with b hb0 hb1
  have hm := zetaD_mem_halfDisc hb0 hb1
  exact ⟨subset_closure hm, not_mem_singPts_of_halfDisc hm⟩

private lemma fDelta_gw_slit_conj (prob : FixedWeightProblem) {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : xiStar < x) :
    fDelta (gwOuterStripDatum prob).Gout δ (-Complex.I * (yOfX x : ℂ)) =
      starRingEnd ℂ (fDelta (gwOuterStripDatum prob).Gout δ (Complex.I * (yOfX x : ℂ))) := by
  have hy := yOfX_mem hx
  have hO := goutWA_outerDatum_g1OutWA prob.w prob.hw (jetAmplitude_nullAmp prob)
  have h1 : Complex.I * (yOfX x : ℂ) ∈ closure halfDisc \ singPts := slit_mem_diff hy
  have h2 : -Complex.I * (yOfX x : ℂ) ∈ closure halfDisc \ singPts := by
    refine ⟨mem_closure_halfDisc (by simp [abs_of_pos hy.1]; exact hy.2.le) (by simp), ?_⟩
    rw [mem_singPts_iff]; intro h; rcases h with h | h | h
    · have := congrArg Complex.im h; simp at this; linarith [hy.1, hy.2]
    · have := congrArg Complex.im h; simp at this; linarith [hy.1, hy.2]
    · have := congrArg Complex.re h; simp at this
  have hcont := (fDelta_hAdm hO hδ0 hδ1).cont
  have hlim_pos : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      Tendsto (fun t : ℝ => fDelta (gwOuterStripDatum prob).Gout δ ((t : ℂ) + ((s : ℝ) : ℂ) * Complex.I * (yOfX x : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (fDelta (gwOuterStripDatum prob).Gout δ (((s : ℝ) : ℂ) * Complex.I * (yOfX x : ℂ)))) := by
    intro s hs
    have hmem_pt : ((s : ℝ) : ℂ) * Complex.I * (yOfX x : ℂ) ∈ closure halfDisc \ singPts := by
      rcases hs with rfl | rfl
      · simpa using h1
      · simpa using h2
    refine (hcont _ hmem_pt).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa using ((Complex.continuous_ofReal.tendsto 0).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · have ht_small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < √(1 - yOfX x ^ 2) :=
        nhdsWithin_le_nhds (gt_mem_nhds (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])))
      filter_upwards [self_mem_nhdsWithin, ht_small] with t ht0 ht1
      have ht0' : 0 < t := mem_Ioi.mp ht0
      have hmem : ((t : ℂ) + ((s : ℝ) : ℂ) * Complex.I * (yOfX x : ℂ)) ∈ halfDisc := by
        refine ⟨?_, by simp [ht0']⟩
        rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
        have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
        have ht2 : t ^ 2 < 1 - yOfX x ^ 2 := by
          have := pow_lt_pow_left₀ ht1 ht0'.le (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt (by nlinarith [hy.1, hy.2])] at this
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        nlinarith [hs2]
      exact ⟨subset_closure hmem, not_mem_singPts_of_halfDisc hmem⟩
  have hlim1 := Complex.continuous_conj.continuousAt.tendsto.comp (by simpa using hlim_pos 1 (Or.inl rfl))
  have hlim3 : Tendsto (fun t : ℝ => fDelta (gwOuterStripDatum prob).Gout δ ((t : ℂ) - Complex.I * (yOfX x : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (fDelta (gwOuterStripDatum prob).Gout δ (-Complex.I * (yOfX x : ℂ)))) := by
    have := hlim_pos (-1) (Or.inr rfl)
    simpa [sub_eq_add_neg] using this
  refine tendsto_nhds_unique hlim3 (hlim1.congr' ?_)
  have ht_small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < √(1 - yOfX x ^ 2) :=
    nhdsWithin_le_nhds (gt_mem_nhds (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])))
  filter_upwards [self_mem_nhdsWithin, ht_small] with t ht0 ht1
  have ht0' : 0 < t := mem_Ioi.mp ht0
  have hmem : ((t : ℂ) + Complex.I * (yOfX x : ℂ)) ∈ halfDisc := by
    refine ⟨?_, by simp [ht0']⟩
    rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
    have ht2 : t ^ 2 < 1 - yOfX x ^ 2 := by
      have := pow_lt_pow_left₀ ht1 ht0'.le (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by nlinarith [hy.1, hy.2])] at this
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    linarith
  have hc := fDelta_conj hO hδ0 hδ1 hmem
  have hconj : starRingEnd ℂ ((t : ℂ) + Complex.I * (yOfX x : ℂ)) = (t : ℂ) - Complex.I * (yOfX x : ℂ) := by
    simp [Complex.conj_ofReal]; ring
  rw [hconj] at hc; exact hc.symm

private lemma EstrippedOf_gw_neg_conj (prob : FixedWeightProblem) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {b : ℂ} (hb0 : 0 < b.im) (hb1 : b.im < 1 / 2) :
    EstrippedOf (gwOuterStripDatum prob) δ (-starRingEnd ℂ b) =
      starRingEnd ℂ (EstrippedOf (gwOuterStripDatum prob) δ b) := by
  have hO := goutWA_outerDatum_g1OutWA prob.w prob.hw (jetAmplitude_nullAmp prob)
  have hhd := zetaD_mem_halfDisc hb0 hb1
  have hzeta_conj : zetaD (-starRingEnd ℂ b) = starRingEnd ℂ (zetaD b) := by
    have hb_strip : b ∈ imStrip := ⟨hb0, by linarith⟩
    have hcosh : Complex.cosh ((π : ℂ) * (-starRingEnd ℂ b)) = starRingEnd ℂ (Complex.cosh ((π : ℂ) * b)) := by
      rw [show (π : ℂ) * (-starRingEnd ℂ b) = -(starRingEnd ℂ ((π : ℂ) * b)) by
          rw [map_mul, Complex.conj_ofReal]; ring, Complex.cosh_neg]
      apply Complex.ext <;> simp [re_cosh', im_cosh']
    obtain ⟨_, hw_slit⟩ := zetaD_w_mem_slitPlane_imStrip hb_strip
    have harg := Complex.slitPlane_arg_ne_pi hw_slit
    unfold zetaD
    rw [hcosh, ← Complex.conj_ofReal √2, ← map_sub, ← map_add, ← map_div₀]
    have hc := Complex.cpow_conj (((√2 : ℂ) - Complex.cosh ((π : ℂ) * b)) /
      ((√2 : ℂ) + Complex.cosh ((π : ℂ) * b))) (1 / 2 : ℂ) harg
    rw [show starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) by rw [one_div, map_inv₀, map_ofNat]] at hc
    simpa using (congrArg (starRingEnd ℂ) hc).symm
  unfold EstrippedOf
  change fDelta (GoutWA prob.w (nullAmp prob)) δ (zetaD (-starRingEnd ℂ b)) *
      Complex.exp (-(gwOuterStripDatum prob).DeltaPhi δ (-starRingEnd ℂ b)) =
    starRingEnd ℂ (fDelta (GoutWA prob.w (nullAmp prob)) δ (zetaD b) *
      Complex.exp (-(gwOuterStripDatum prob).DeltaPhi δ b))
  rw [hzeta_conj, fDelta_conj hO hδ0 (by linarith) hhd,
    DeltaPhiOf_neg_conj (gwOuterStripDatum prob) hδ0 hδ1 hb0 (by linarith),
    ← map_neg, Complex.exp_conj, map_mul]

private lemma tendsto_EstrippedOf_gw_real_pos (prob : FixedWeightProblem) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (x : ℝ) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (EstrippedOf (gwOuterStripDatum prob) δ) (𝓝[upperHalf] (x : ℂ)) (𝓝 (r : ℂ)) := by
  have hO := goutWA_outerDatum_g1OutWA prob.w prob.hw (jetAmplitude_nullAmp prob)
  have hcont := (fDelta_hAdm hO hδ0 (by linarith)).cont
  have hge_case : ∀ y : ℝ, xiStar ≤ y → ∃ r : ℝ, 0 < r ∧
      Tendsto (EstrippedOf (gwOuterStripDatum prob) δ) (𝓝[upperHalf] (y : ℂ)) (𝓝 (r : ℂ)) := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hy_gt
    · have h0 : (0 : ℂ) ∈ closure halfDisc \ singPts := by
        refine ⟨mem_closure_halfDisc (by simp) (by simp), ?_⟩
        rw [mem_singPts_iff]; norm_num [Complex.ext_iff]
      have hf_lim : Tendsto (fun b => fDelta (gwOuterStripDatum prob).Gout δ (zetaD b)) (𝓝[upperHalf] (xiStar : ℂ))
          (𝓝 (fDelta (gwOuterStripDatum prob).Gout δ 0)) :=
        (hcont _ h0).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_zetaD_xiStar, hev_zetaD_mem_halfDisc' xiStar⟩)
      have hexp_lim := Complex.continuous_exp.continuousAt.tendsto.comp
        (tendsto_DeltaPhiOf_real (gwOuterStripDatum prob) hδ0 hδ1 xiStar).neg
      have hmul := hf_lim.mul hexp_lim
      have hf0 : fDelta (gwOuterStripDatum prob).Gout δ 0 = 1 := fDelta_zero hO hδ0 (by linarith)
      have him0 : ((gwOuterStripDatum prob).DeltaPhi δ (xiStar : ℂ)).im = 0 := by
        rw [im_DeltaPhiOf_real_ge (gwOuterStripDatum prob) hδ0 hδ1 le_rfl, dphiOf_xiStar, neg_zero]
      have h_prod : fDelta (gwOuterStripDatum prob).Gout δ 0 *
          Complex.exp (-(gwOuterStripDatum prob).DeltaPhi δ (xiStar : ℂ)) =
          ((Real.exp (-((gwOuterStripDatum prob).DeltaPhi δ (xiStar : ℂ)).re) : ℝ) : ℂ) := by
        rw [hf0, one_mul, show -(gwOuterStripDatum prob).DeltaPhi δ (xiStar : ℂ) =
          ((-((gwOuterStripDatum prob).DeltaPhi δ (xiStar : ℂ)).re : ℝ) : ℂ) by apply Complex.ext <;> simp [him0],
          ← Complex.ofReal_exp]
      rw [h_prod] at hmul
      exact ⟨Real.exp (-((gwOuterStripDatum prob).DeltaPhi δ (xiStar : ℂ)).re), Real.exp_pos _, hmul⟩
    · have hy_m := yOfX_mem hy_gt
      have h2 : -Complex.I * (yOfX y : ℂ) ∈ closure halfDisc \ singPts := by
        refine ⟨mem_closure_halfDisc (by simp [abs_of_pos hy_m.1]; exact hy_m.2.le) (by simp), ?_⟩
        rw [mem_singPts_iff]; intro h; rcases h with h | h | h
        · have := congrArg Complex.im h; simp at this; linarith [hy_m.1, hy_m.2]
        · have := congrArg Complex.im h; simp at this; linarith [hy_m.1, hy_m.2]
        · have := congrArg Complex.re h; simp at this
      have hf_lim : Tendsto (fun b => fDelta (gwOuterStripDatum prob).Gout δ (zetaD b)) (𝓝[upperHalf] (y : ℂ))
          (𝓝 (fDelta (gwOuterStripDatum prob).Gout δ (-Complex.I * (yOfX y : ℂ)))) :=
        (hcont _ h2).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_zetaD_slit hy_gt, hev_zetaD_mem_halfDisc' y⟩)
      have hexp_lim := Complex.continuous_exp.continuousAt.tendsto.comp
        (tendsto_DeltaPhiOf_real (gwOuterStripDatum prob) hδ0 hδ1 y).neg
      have hmul := hf_lim.mul hexp_lim
      obtain ⟨ρ, hρ0, hρeq⟩ := fDelta_gw_slit_dphi prob hδ0 (by linarith) hy_gt
      have hf_conj := fDelta_gw_slit_conj prob hδ0 (by linarith) hy_gt
      rw [hρeq] at hf_conj
      have h_star : starRingEnd ℂ ((ρ : ℂ) * Complex.exp (Complex.I * ((gwOuterStripDatum prob).dphi δ y : ℂ))) =
          (ρ : ℂ) * Complex.exp (-Complex.I * ((gwOuterStripDatum prob).dphi δ y : ℂ)) := by
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
      rw [h_star] at hf_conj
      have h_delta : -(gwOuterStripDatum prob).DeltaPhi δ (y : ℂ) =
          ((-((gwOuterStripDatum prob).DeltaPhi δ (y : ℂ)).re : ℝ) : ℂ) +
            (((gwOuterStripDatum prob).dphi δ y : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [im_DeltaPhiOf_real_ge (gwOuterStripDatum prob) hδ0 hδ1 hy_gt.le]
      have h_prod : fDelta (gwOuterStripDatum prob).Gout δ (-Complex.I * (yOfX y : ℂ)) *
          Complex.exp (-(gwOuterStripDatum prob).DeltaPhi δ (y : ℂ)) =
          ((ρ * Real.exp (-((gwOuterStripDatum prob).DeltaPhi δ (y : ℂ)).re) : ℝ) : ℂ) := by
        rw [hf_conj, h_delta, Complex.exp_add, ← Complex.ofReal_exp]
        have : (ρ : ℂ) * Complex.exp (-Complex.I * ((gwOuterStripDatum prob).dphi δ y : ℂ)) *
            ((Real.exp (-((gwOuterStripDatum prob).DeltaPhi δ (y : ℂ)).re) : ℂ) *
              Complex.exp (((gwOuterStripDatum prob).dphi δ y : ℂ) * Complex.I)) =
            (ρ : ℂ) * (Real.exp (-((gwOuterStripDatum prob).DeltaPhi δ (y : ℂ)).re) : ℂ) *
            (Complex.exp (-Complex.I * ((gwOuterStripDatum prob).dphi δ y : ℂ)) *
              Complex.exp (((gwOuterStripDatum prob).dphi δ y : ℂ) * Complex.I)) := by ring
        rw [this, ← Complex.exp_add, show -Complex.I * ((gwOuterStripDatum prob).dphi δ y : ℂ) +
            ((gwOuterStripDatum prob).dphi δ y : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, mul_one]
        push_cast; rfl
      rw [h_prod] at hmul
      exact ⟨ρ * Real.exp (-((gwOuterStripDatum prob).DeltaPhi δ (y : ℂ)).re), mul_pos hρ0 (Real.exp_pos _), hmul⟩
  by_cases h1 : xiStar ≤ x
  · exact hge_case x h1
  · push Not at h1
    by_cases h2 : -xiStar < x
    · have habs : |x| < xiStar := abs_lt.mpr ⟨h2, h1⟩
      have hzr := zetaDReal_mem habs
      have hzr_mem : (zetaDReal x : ℂ) ∈ halfDisc :=
        ⟨by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzr.1]; exact hzr.2, by simpa using hzr.1⟩
      have hzr_diff : (zetaDReal x : ℂ) ∈ closure halfDisc \ singPts :=
        ⟨subset_closure hzr_mem, not_mem_singPts_of_halfDisc hzr_mem⟩
      have hf_lim : Tendsto (fun b => fDelta (gwOuterStripDatum prob).Gout δ (zetaD b)) (𝓝[upperHalf] (x : ℂ))
          (𝓝 (fDelta (gwOuterStripDatum prob).Gout δ (zetaDReal x : ℂ))) :=
        (hcont _ hzr_diff).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_zetaD_real habs, hev_zetaD_mem_halfDisc' x⟩)
      have hexp_lim := Complex.continuous_exp.continuousAt.tendsto.comp
        (tendsto_DeltaPhiOf_real (gwOuterStripDatum prob) hδ0 hδ1 x).neg
      have hmul := hf_lim.mul hexp_lim
      -- fDelta at real zetaDReal x ∈ (0, 1) is positive real
      have hf_pos : 0 < (fDelta (gwOuterStripDatum prob).Gout δ (zetaDReal x : ℂ)).re ∧
          (fDelta (gwOuterStripDatum prob).Gout δ (zetaDReal x : ℂ)).im = 0 := by
        have hGpos : 0 < ((gwOuterStripDatum prob).Gout (zetaDReal x : ℂ)).re ∧
            ((gwOuterStripDatum prob).Gout (zetaDReal x : ℂ)).im = 0 := by
          change 0 < (GoutWA prob.w (nullAmp prob) (zetaDReal x : ℂ)).re ∧
            (GoutWA prob.w (nullAmp prob) (zetaDReal x : ℂ)).im = 0
          have hs_conj : starRingEnd ℂ (sInv (zetaDReal x : ℂ)) = sInv (zetaDReal x : ℂ) := by
            rw [← sInv_conj hzr_mem, Complex.conj_ofReal]
          have hbar_im : (hbarA (aWA prob.w (nullAmp prob)) (sInv (zetaDReal x : ℂ))).im = 0 := by
            have hc := hbarA_conj (amp_aWA prob.w (jetAmplitude_nullAmp prob))
              (strip_subset_closedStrip (sInv_mem_strip hzr_mem))
            rw [hs_conj] at hc
            exact Complex.conj_eq_iff_im.mp hc.symm
          have hq_im : (qHat (zetaDReal x : ℂ)).im = 0 := by
            have hc := qHat_conj hzr_mem; rw [Complex.conj_ofReal] at hc
            exact Complex.conj_eq_iff_im.mp hc.symm
          have hq_re : 0 < (qHat (zetaDReal x : ℂ)).re := by
            rcases Complex.mem_slitPlane_iff.mp (qHat_mem_slit hzr_mem) with h | h
            · exact h
            · exact absurd hq_im h
          have hexp_eq : Complex.exp (hbarA (aWA prob.w (nullAmp prob)) (sInv (zetaDReal x : ℂ))) =
              ((Real.exp (hbarA (aWA prob.w (nullAmp prob)) (sInv (zetaDReal x : ℂ))).re : ℝ) : ℂ) := by
            conv_lhs =>
              rw [show hbarA (aWA prob.w (nullAmp prob)) (sInv (zetaDReal x : ℂ)) =
                (((hbarA (aWA prob.w (nullAmp prob)) (sInv (zetaDReal x : ℂ))).re : ℝ) : ℂ) from
                Complex.ext rfl (by simp [hbar_im])]
            rw [Complex.ofReal_exp]
          have h1m_eq : ((1 : ℂ) - (zetaDReal x : ℂ)) ^ (1 / 2 : ℂ) = (((1 - zetaDReal x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
            rw [show (1 : ℂ) - (zetaDReal x : ℂ) = ((1 - zetaDReal x : ℝ) : ℂ) by push_cast; ring,
              show (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) by norm_num, ← Complex.ofReal_cpow (by linarith [hzr.2])]
          have hq_pow : (qBd (zetaDReal x : ℂ)) ^ (-(((2 * ((prob.w - 1 : ℕ) : ℝ) + 1) / 4 : ℝ) : ℂ)) =
              (((qHat (zetaDReal x : ℂ)).re ^ (-((2 * ((prob.w - 1 : ℕ) : ℝ) + 1) / 4 : ℝ)) : ℝ) : ℂ) := by
            rw [qBd_of_mem hzr_mem]
            have hqeq : qHat (zetaDReal x : ℂ) = (((qHat (zetaDReal x : ℂ)).re : ℝ) : ℂ) :=
              Complex.ext rfl (by simp [hq_im])
            conv_lhs => rw [hqeq]
            rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hq_re.le]
          unfold GoutWA
          rw [hexp_eq, h1m_eq, hq_pow,
            show ((1 : ℂ) + (zetaDReal x : ℂ)) ^ 2 = (((1 + zetaDReal x) ^ 2 : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_mul]
          refine ⟨by
            rw [Complex.ofReal_re]
            have h1m : 0 < 1 - zetaDReal x := by linarith [hzr.2]
            have h1p : 0 < 1 + zetaDReal x := by linarith [hzr.1]
            exact mul_pos (div_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h1m _)) (sq_pos_of_pos h1p))
              (Real.rpow_pos_of_pos hq_re _),
            by rw [Complex.ofReal_im]⟩
        have hGeq : (gwOuterStripDatum prob).Gout (zetaDReal x : ℂ) =
            (((gwOuterStripDatum prob).Gout (zetaDReal x : ℂ)).re : ℂ) :=
          Complex.ext rfl (by simp [hGpos.2])
        have h1z : (1 : ℂ) + ((zetaDReal x : ℝ) : ℂ) ^ 2 = ((1 + zetaDReal x ^ 2 : ℝ) : ℂ) := by push_cast; ring
        have hm_eq : mEps δ (zetaDReal x : ℂ) =
            ((((1 - zetaDReal x) / (1 - (1 - δ) * zetaDReal x)) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
          have ha : 0 < 1 - zetaDReal x := by linarith [hzr.2]
          have hb : 0 < 1 - (1 - δ) * zetaDReal x := by nlinarith [hzr.1, hzr.2]
          unfold mEps
          rw [show (1 : ℂ) - (zetaDReal x : ℂ) = ((1 - zetaDReal x : ℝ) : ℂ) by push_cast; ring,
            show (1 : ℂ) - ((1 - δ : ℝ) : ℂ) * (zetaDReal x : ℂ) = ((1 - (1 - δ) * zetaDReal x : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le, ← Complex.ofReal_sub,
            show (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
            ← Real.log_div ha.ne' hb.ne', show (1 / 2 : ℝ) * Real.log ((1 - zetaDReal x) / (1 - (1 - δ) * zetaDReal x)) =
              Real.log (((1 - zetaDReal x) / (1 - (1 - δ) * zetaDReal x)) ^ ((1 : ℝ) / 2)) by
              rw [Real.log_rpow (div_pos ha hb)],
            Real.exp_log (Real.rpow_pos_of_pos (div_pos ha hb) _)]
        have ha : 0 < 1 - zetaDReal x := by linarith [hzr.2]
        have hb : 0 < 1 - (1 - δ) * zetaDReal x := by nlinarith [hzr.1, hzr.2]
        unfold fDelta fStar
        rw [hm_eq, h1z, hGeq, ← Complex.ofReal_div, ← Complex.ofReal_mul]
        exact ⟨by rw [Complex.ofReal_re]; exact mul_pos (Real.rpow_pos_of_pos (div_pos ha hb) _) (div_pos (by positivity) hGpos.1),
          by rw [Complex.ofReal_im]⟩
      have him0 := im_DeltaPhiOf_real_abs_lt (gwOuterStripDatum prob) hδ0 hδ1 habs
      have h_prod : fDelta (gwOuterStripDatum prob).Gout δ (zetaDReal x : ℂ) *
          Complex.exp (-(gwOuterStripDatum prob).DeltaPhi δ (x : ℂ)) =
          (((fDelta (gwOuterStripDatum prob).Gout δ (zetaDReal x : ℂ)).re *
            Real.exp (-((gwOuterStripDatum prob).DeltaPhi δ (x : ℂ)).re) : ℝ) : ℂ) := by
        conv_lhs =>
          rw [show fDelta (gwOuterStripDatum prob).Gout δ (zetaDReal x : ℂ) =
              (((fDelta (gwOuterStripDatum prob).Gout δ (zetaDReal x : ℂ)).re : ℝ) : ℂ) from
                Complex.ext rfl (by simp [hf_pos.2]),
            show -(gwOuterStripDatum prob).DeltaPhi δ (x : ℂ) =
              ((-((gwOuterStripDatum prob).DeltaPhi δ (x : ℂ)).re : ℝ) : ℂ) by apply Complex.ext <;> simp [him0]]
        rw [← Complex.ofReal_exp, ← Complex.ofReal_mul]
      rw [h_prod] at hmul
      exact ⟨(fDelta (gwOuterStripDatum prob).Gout δ (zetaDReal x : ℂ)).re *
          Real.exp (-((gwOuterStripDatum prob).DeltaPhi δ (x : ℂ)).re),
        mul_pos hf_pos.1 (Real.exp_pos _), hmul⟩
    · push Not at h2
      obtain ⟨r, hr, hlim⟩ := hge_case (-x) (by linarith)
      refine ⟨r, hr, ?_⟩
      have hmap : Tendsto (fun b : ℂ => -starRingEnd ℂ b) (𝓝[upperHalf] (x : ℂ)) (𝓝[upperHalf] ((-x : ℝ) : ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous (fun b : ℂ => -starRingEnd ℂ b) := Complex.continuous_conj.neg
          have h0 : -starRingEnd ℂ (x : ℂ) = ((-x : ℝ) : ℂ) := by simp
          rw [← h0]; exact (hc.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with b hb; simpa [upperHalf] using hb
      have hconj := (Complex.continuous_conj.continuousAt.tendsto.comp (hlim.comp hmap))
      rw [Complex.conj_ofReal] at hconj
      refine hconj.congr' ?_
      have hb_lt : ∀ᶠ b in 𝓝[upperHalf] (x : ℂ), b.im < 1 / 2 :=
        nhdsWithin_le_nhds ((Complex.continuous_im.tendsto (x : ℂ)).eventually (gt_mem_nhds (by simp : (x : ℂ).im < 1 / 2)))
      filter_upwards [self_mem_nhdsWithin, hb_lt] with b hb0 hb1
      simp only [Function.comp_apply]
      rw [EstrippedOf_gw_neg_conj prob hδ0 hδ1 hb0 hb1, starRingEnd_self_apply]

/-! ### 5. The ratio `R_half prob` and its Schwarz reflection `R_symm prob` across `ℝ` -/

/-- The `δ`-independent ratio `R_half prob b = R4c(ζ_D(b))^{-2(w-1)} exp(-hbarA fQ (sInv (ζ_D b)) + DeltaPhi_diff prob b)`
on `0 < Im b < 1/2`. -/
noncomputable def R_half (prob : FixedWeightProblem) (b : ℂ) : ℂ :=
  (R4c (zetaD b) ^ (2 * (prob.w - 1)))⁻¹ *
    Complex.exp (-hbarA (fQ prob) (sInv (zetaD b)) + DeltaPhi_diff prob b)

lemma Estripped_mul_R_half (prob : FixedWeightProblem) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {b : ℂ} (hb0 : 0 < b.im) (hb1 : b.im < 1 / 2) :
    Estripped δ b * R_half prob b = EstrippedOf (gwOuterStripDatum prob) δ b := by
  have hhd := zetaD_mem_halfDisc hb0 hb1
  have hb_strip : b ∈ imStrip := ⟨hb0, by linarith⟩
  have hG_ne : Gout (zetaD b) ≠ 0 := gout_outerDatum_g1Out.ne_zero (zetaD b)
    ⟨subset_closure hhd, not_mem_singPts_of_halfDisc hhd⟩
  have hR4_ne : R4c (zetaD b) ^ (2 * (prob.w - 1)) ≠ 0 := pow_ne_zero _ (R4c_ne_zero hhd)
  have hexp_ne : Complex.exp (hbarA (fQ prob) (sInv (zetaD b))) ≠ 0 := Complex.exp_ne_zero _
  have hG_eq : (gwOuterStripDatum prob).Gout (zetaD b) =
      Gout (zetaD b) * R4c (zetaD b) ^ (2 * (prob.w - 1)) * Complex.exp (hbarA (fQ prob) (sInv (zetaD b))) :=
    goutWA_eq_gout_mul_halfDisc prob hhd
  have hdp := DeltaPhi_sub_eq_diff prob hδ0 hδ1 hb_strip
  unfold Estripped EstrippedOf R_half fDelta fStar
  rw [hG_eq, ← hdp]
  have he1 : Complex.exp (-DeltaPhi δ b) *
      Complex.exp (-hbarA (fQ prob) (sInv (zetaD b)) +
        (virasoroOuterStripDatum.DeltaPhi δ b - (gwOuterStripDatum prob).DeltaPhi δ b)) =
      (Complex.exp (hbarA (fQ prob) (sInv (zetaD b))))⁻¹ *
        Complex.exp (-(gwOuterStripDatum prob).DeltaPhi δ b) := by
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; change -DeltaPhi δ b + (-hbarA (fQ prob) (sInv (zetaD b)) +
      (DeltaPhi δ b - (gwOuterStripDatum prob).DeltaPhi δ b)) = _; ring
  calc mEps δ (zetaD b) * ((1 + zetaD b ^ 2) / Gout (zetaD b)) * Complex.exp (-DeltaPhi δ b) *
        ((R4c (zetaD b) ^ (2 * (prob.w - 1)))⁻¹ *
          Complex.exp (-hbarA (fQ prob) (sInv (zetaD b)) +
            (virasoroOuterStripDatum.DeltaPhi δ b - (gwOuterStripDatum prob).DeltaPhi δ b)))
      = mEps δ (zetaD b) * ((1 + zetaD b ^ 2) / Gout (zetaD b)) * (R4c (zetaD b) ^ (2 * (prob.w - 1)))⁻¹ *
          (Complex.exp (-DeltaPhi δ b) *
            Complex.exp (-hbarA (fQ prob) (sInv (zetaD b)) +
              (virasoroOuterStripDatum.DeltaPhi δ b - (gwOuterStripDatum prob).DeltaPhi δ b))) := by ring
    _ = mEps δ (zetaD b) * ((1 + zetaD b ^ 2) / Gout (zetaD b)) * (R4c (zetaD b) ^ (2 * (prob.w - 1)))⁻¹ *
          ((Complex.exp (hbarA (fQ prob) (sInv (zetaD b))))⁻¹ *
            Complex.exp (-(gwOuterStripDatum prob).DeltaPhi δ b)) := by rw [he1]
    _ = mEps δ (zetaD b) * ((1 + zetaD b ^ 2) /
          (Gout (zetaD b) * R4c (zetaD b) ^ (2 * (prob.w - 1)) * Complex.exp (hbarA (fQ prob) (sInv (zetaD b))))) *
          Complex.exp (-(gwOuterStripDatum prob).DeltaPhi δ b) := by
        field_simp [hG_ne, hR4_ne, hexp_ne]

lemma R_half_eq_div (prob : FixedWeightProblem) {b : ℂ} (hb0 : 0 < b.im) (hb1 : b.im < 1 / 2) :
    R_half prob b = EstrippedOf (gwOuterStripDatum prob) (deltaRef prob) b / Estripped (deltaRef prob) b := by
  have href := deltaRef_bounds prob
  have href4 : deltaRef prob < 1 / 4 := by linarith [href.2.1]
  have hne := Estripped_ne_zero_outerS3HalfStrip href.1 href4 hb0 hb1
  rw [← Estripped_mul_R_half prob href.1 href4 hb0 hb1, mul_div_cancel_left₀ _ hne]

lemma differentiableOn_R_half (prob : FixedWeightProblem) :
    DifferentiableOn ℂ (R_half prob) outerS3HalfStrip := by
  intro b hb
  have hb_strip : b ∈ imStrip := ⟨hb.1, by linarith [hb.2]⟩
  have hhd := zetaD_mem_halfDisc hb.1 hb.2
  have hzd : DifferentiableAt ℂ zetaD b :=
    differentiableOn_zetaD_imStrip.differentiableAt (isOpen_imStrip.mem_nhds hb_strip)
  have hR4 : DifferentiableAt ℂ R4c (zetaD b) :=
    differentiableOn_R4c.differentiableAt (isOpen_halfDisc.mem_nhds hhd)
  have h12 := halfDisc_ne_special hhd
  have hsInv : DifferentiableAt ℂ sInv (zetaD b) :=
    differentiableAt_sInv (subset_closure hhd) h12.1 h12.2.1
  have hfQ : DifferentiableAt ℂ (hbarA (fQ prob)) (sInv (zetaD b)) :=
    (differentiableOn_hbarA_strip (amp_fQ prob)).differentiableAt
      (isOpen_strip.mem_nhds (sInv_mem_strip hhd))
  have hdp : DifferentiableAt ℂ (DeltaPhi_diff prob) b :=
    (differentiableOn_DeltaPhi_diff prob).differentiableAt (isOpen_imStrip.mem_nhds hb_strip)
  unfold R_half
  exact ((((hR4.comp b hzd).pow (2 * (prob.w - 1))).inv (pow_ne_zero _ (R4c_ne_zero hhd))).mul
    (((hfQ.comp b (hsInv.comp b hzd)).neg.add hdp).cexp)).differentiableWithinAt

lemma R_half_ne_zero (prob : FixedWeightProblem) {b : ℂ} (hb0 : 0 < b.im) (hb1 : b.im < 1 / 2) :
    R_half prob b ≠ 0 := by
  unfold R_half
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (R4c_ne_zero (zetaD_mem_halfDisc hb0 hb1))))
    (Complex.exp_ne_zero _)

lemma R_half_neg_conj (prob : FixedWeightProblem) {b : ℂ} (hb0 : 0 < b.im) (hb1 : b.im < 1 / 2) :
    R_half prob (-starRingEnd ℂ b) = starRingEnd ℂ (R_half prob b) := by
  have href := deltaRef_bounds prob
  have href4 : deltaRef prob < 1 / 4 := by linarith [href.2.1]
  have hnb0 : 0 < (-starRingEnd ℂ b).im := by simpa using hb0
  have hnb1 : (-starRingEnd ℂ b).im < 1 / 2 := by simpa using hb1
  rw [R_half_eq_div prob hnb0 hnb1, R_half_eq_div prob hb0 hb1,
    EstrippedOf_gw_neg_conj prob href.1 href4 hb0 hb1,
    Estripped_neg_conj href.1 href4 hb0 hb1, map_div₀]

/-- Boundary limit `R_bdry prob x` of `R_half prob` on `ℝ`. -/
noncomputable def R_bdry (prob : FixedWeightProblem) (x : ℝ) : ℂ :=
  limUnder (𝓝[upperHalf] (x : ℂ)) (R_half prob)

lemma tendsto_R_half_real (prob : FixedWeightProblem) (x : ℝ) :
    Tendsto (R_half prob) (𝓝[upperHalf] (x : ℂ)) (𝓝 (R_bdry prob x)) ∧
      0 < (R_bdry prob x).re ∧ (R_bdry prob x).im = 0 := by
  have href := deltaRef_bounds prob
  have href4 : deltaRef prob < 1 / 4 := by linarith [href.2.1]
  obtain ⟨r, hr, hlim_gw⟩ := tendsto_EstrippedOf_gw_real_pos prob href.1 href4 x
  have hlim_vir := tendsto_Estripped_real_all href.1 href4 x
  have hpos_vir := EeBdry_pos_real href.1 href4 x
  have hvir_ne : EeBdry (deltaRef prob) x ≠ 0 := by
    intro h0; have := hpos_vir.1; rw [h0, Complex.zero_re] at this; linarith
  have hdiv : Tendsto (fun b => EstrippedOf (gwOuterStripDatum prob) (deltaRef prob) b /
      Estripped (deltaRef prob) b) (𝓝[upperHalf] (x : ℂ)) (𝓝 ((r : ℂ) / EeBdry (deltaRef prob) x)) :=
    hlim_gw.div hlim_vir hvir_ne
  have hlim_R : Tendsto (R_half prob) (𝓝[upperHalf] (x : ℂ)) (𝓝 ((r : ℂ) / EeBdry (deltaRef prob) x)) := by
    refine hdiv.congr' ?_
    have hb_lt : ∀ᶠ b in 𝓝[upperHalf] (x : ℂ), b.im < 1 / 2 :=
      nhdsWithin_le_nhds ((Complex.continuous_im.tendsto (x : ℂ)).eventually (gt_mem_nhds (by simp : (x : ℂ).im < 1 / 2)))
    filter_upwards [self_mem_nhdsWithin, hb_lt] with b hb0 hb1
    exact (R_half_eq_div prob hb0 hb1).symm
  have hnebot : NeBot (𝓝[upperHalf] (x : ℂ)) := by
    refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    exact ⟨(x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I, by simp [upperHalf]; positivity,
      by rw [dist_eq_norm]; simp; rw [abs_of_pos hε]; exact half_lt_self hε⟩
  have hval : R_bdry prob x = (r : ℂ) / EeBdry (deltaRef prob) x := hlim_R.limUnder_eq
  have hvir_eq : EeBdry (deltaRef prob) x = (((EeBdry (deltaRef prob) x).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [hpos_vir.2])
  rw [hvir_eq, ← Complex.ofReal_div] at hval
  refine ⟨by rwa [hval, Complex.ofReal_div, ← hvir_eq], ?_, ?_⟩
  · rw [hval, Complex.ofReal_re]; exact div_pos hr hpos_vir.1
  · rw [hval, Complex.ofReal_im]

/-- Continuous extension of `R_half prob` to `{0 ≤ Im b < 1/2}`. -/
noncomputable def R_extHalf (prob : FixedWeightProblem) (b : ℂ) : ℂ :=
  if 0 < b.im then R_half prob b else R_bdry prob b.re

/-- Even zero-free holomorphic extension `R_symm prob` on `{|Im b| < 1/2}` by Schwarz reflection. -/
noncomputable def R_symm (prob : FixedWeightProblem) (b : ℂ) : ℂ :=
  if |b.im| < 1 / 2 then schwarzReflect 0 (R_extHalf prob) b else 0

private lemma continuousOn_R_extHalf (prob : FixedWeightProblem) :
    ContinuousOn (R_extHalf prob) (symmStrip ∩ {b : ℂ | 0 ≤ b.im}) := by
  intro b₀ hb₀
  rcases lt_or_eq_of_le (show (0 : ℝ) ≤ b₀.im from hb₀.2) with hb_pos | hb_zero
  · have hmem : b₀ ∈ outerS3HalfStrip := ⟨hb_pos, (abs_lt.mp hb₀.1).2⟩
    have hcont : ContinuousAt (R_half prob) b₀ :=
      (differentiableOn_R_half prob).continuousOn.continuousAt (isOpen_outerS3HalfStrip.mem_nhds hmem)
    have hev : R_half prob =ᶠ[𝓝 b₀] R_extHalf prob := by
      filter_upwards [isOpen_outerS3HalfStrip.mem_nhds hmem] with b hb; simp [R_extHalf, hb.1]
    exact (hcont.congr hev).continuousWithinAt
  · have hx_eq : b₀ = (b₀.re : ℂ) := Complex.ext rfl hb_zero.symm
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨r, hr0, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_R_half_real prob b₀.re).1 (ε / 2) (half_pos hε)
    refine ⟨r / 2, half_pos hr0, fun b hb_mem hdist => ?_⟩
    rw [← hx_eq] at hr
    have hE0 : R_extHalf prob b₀ = R_bdry prob b₀.re := by simp [R_extHalf, ← hb_zero]
    rw [hE0]
    rcases lt_or_eq_of_le (show (0 : ℝ) ≤ b.im from hb_mem.2) with hb_pos | hb_zero'
    · rw [show R_extHalf prob b = R_half prob b by simp [R_extHalf, hb_pos]]
      exact (hr hb_pos (lt_trans hdist (half_lt_self hr0))).trans (half_lt_self hε)
    · rw [show R_extHalf prob b = R_bdry prob b.re by simp [R_extHalf, ← hb_zero']]
      obtain ⟨s, hs0, hs⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_R_half_real prob b.re).1 (ε / 2) (half_pos hε)
      set t : ℝ := min (s / 2) (r / 4)
      have ht0 : 0 < t := lt_min (half_pos hs0) (by positivity)
      set w : ℂ := (b.re : ℂ) + (t : ℂ) * Complex.I
      have hw_uh : w ∈ upperHalf := by simp [w, upperHalf, ht0]
      have hw_b : dist w (b.re : ℂ) < s := by
        rw [dist_eq_norm, show w - (b.re : ℂ) = (t : ℂ) * Complex.I by simp [w],
          norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
        exact (min_le_left (s / 2) (r / 4)).trans_lt (half_lt_self hs0)
      have hw_b0 : dist w b₀ < r := by
        have h1' : dist w b ≤ r / 4 := by
          have hb_eq : b = (b.re : ℂ) := Complex.ext rfl hb_zero'.symm
          rw [hb_eq, dist_eq_norm, show w - (b.re : ℂ) = (t : ℂ) * Complex.I by simp [w],
            norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
          exact min_le_right (s / 2) (r / 4)
        linarith [dist_triangle w b b₀]
      calc dist (R_bdry prob b.re) (R_bdry prob b₀.re)
          ≤ dist (R_bdry prob b.re) (R_half prob w) + dist (R_half prob w) (R_bdry prob b₀.re) := dist_triangle _ _ _
        _ = dist (R_half prob w) (R_bdry prob b.re) + dist (R_half prob w) (R_bdry prob b₀.re) := by rw [dist_comm]
        _ < ε / 2 + ε / 2 := add_lt_add (hs hw_uh hw_b) (hr hw_uh hw_b0)
        _ = ε := add_halves ε

lemma differentiableOn_R_symm (prob : FixedWeightProblem) :
    DifferentiableOn ℂ (R_symm prob) symmStrip := by
  have hsymm : ∀ z ∈ symmStrip, reflHoriz 0 z ∈ symmStrip := fun z hz => by
    change |(reflHoriz 0 z).im| < 1 / 2
    rw [reflHoriz_im, two_mul, zero_add, zero_sub, abs_neg]; exact hz
  have h_holo : DifferentiableOn ℂ (R_extHalf prob) (symmStrip ∩ {z : ℂ | 0 < z.im}) := by
    have hsub : symmStrip ∩ {z : ℂ | 0 < z.im} ⊆ outerS3HalfStrip := fun z hz => ⟨hz.2, (abs_lt.mp hz.1).2⟩
    refine ((differentiableOn_R_half prob).mono hsub).congr fun z hz => ?_
    have hz2 : 0 < z.im := hz.2
    simp only [R_extHalf, hz2, ↓reduceIte]
  have h_real : ∀ z ∈ symmStrip, z.im = 0 → (R_extHalf prob z).im = 0 := fun z _ hzim => by
    simp only [R_extHalf, hzim, lt_self_iff_false, ↓reduceIte]; exact (tendsto_R_half_real prob z.re).2.2
  have hrefl := schwarzReflection isOpen_symmStrip hsymm (continuousOn_R_extHalf prob) h_holo h_real
  refine hrefl.congr fun z hz => ?_
  have hz' : |z.im| < 1 / 2 := hz
  simp only [R_symm, hz', ↓reduceIte]

lemma R_symm_ne_zero (prob : FixedWeightProblem) {b : ℂ} (hb : |b.im| < 1 / 2) : R_symm prob b ≠ 0 := by
  simp only [R_symm, hb, ↓reduceIte, schwarzReflect]
  rcases lt_trichotomy b.im 0 with hlt | heq | hgt
  · simp only [not_le.mpr hlt, ↓reduceIte]
    have hp : 0 < (reflHoriz 0 b).im := by rw [reflHoriz_im]; linarith
    have hl : (reflHoriz 0 b).im < 1 / 2 := by rw [reflHoriz_im]; linarith [(abs_lt.mp hb).1]
    simp only [R_extHalf, hp, ↓reduceIte]
    exact (map_ne_zero (starRingEnd ℂ)).mpr (R_half_ne_zero prob hp hl)
  · simp only [heq, le_refl, ↓reduceIte, R_extHalf, lt_self_iff_false]
    intro h0; have := (tendsto_R_half_real prob b.re).2.1; rw [h0, Complex.zero_re] at this; linarith
  · simp only [hgt.le, ↓reduceIte, R_extHalf, hgt]
    exact R_half_ne_zero prob hgt (abs_lt.mp hb).2

lemma R_symm_eq_R_half (prob : FixedWeightProblem) {b : ℂ} (hb0 : 0 < b.im) (hb1 : b.im < 1 / 2) :
    R_symm prob b = R_half prob b := by
  have habs : |b.im| < 1 / 2 := abs_lt.mpr ⟨by linarith, hb1⟩
  simp only [R_symm, habs, ↓reduceIte, schwarzReflect, hb0.le, R_extHalf, hb0]

lemma R_symm_real_pos (prob : FixedWeightProblem) (x : ℝ) :
    0 < (R_symm prob (x : ℂ)).re ∧ (R_symm prob (x : ℂ)).im = 0 := by
  have h := tendsto_R_half_real prob x
  have heq : R_symm prob (x : ℂ) = R_bdry prob x := by
    simp [R_symm, schwarzReflect, R_extHalf]
  rw [heq]; exact h.2

lemma R_symm_neg (prob : FixedWeightProblem) (b : ℂ) : R_symm prob (-b) = R_symm prob b := by
  by_cases hb : |b.im| < 1 / 2
  · have hnb : |(-b).im| < 1 / 2 := by simpa using hb
    simp only [R_symm, hb, hnb, ↓reduceIte, schwarzReflect]
    rcases lt_trichotomy b.im 0 with hlt | heq | hgt
    · have h1 : ¬ (0 ≤ b.im) := not_le.mpr hlt
      have h2 : 0 ≤ (-b).im := by simp; linarith
      have h3 : 0 < (-b).im := by simp; linarith
      simp only [h1, h2, h3, ↓reduceIte, R_extHalf]
      have hrefl : reflHoriz 0 b = starRingEnd ℂ b := by unfold reflHoriz; simp
      have hp : 0 < (starRingEnd ℂ b).im := by simp; linarith
      have hl : (starRingEnd ℂ b).im < 1 / 2 := by simp; linarith [(abs_lt.mp hb).1]
      rw [hrefl]; simp only [hp, ↓reduceIte]
      have hsym := R_half_neg_conj prob hp hl
      rw [starRingEnd_self_apply] at hsym; exact hsym
    · have h1 : 0 ≤ (-b).im := by simp [heq]
      have h2 : ¬ 0 < (-b).im := by simp [heq]
      simp only [heq, le_refl, h1, h2, lt_self_iff_false, ↓reduceIte, R_extHalf, Complex.neg_re]
      have hmap : Tendsto (fun w : ℂ => -starRingEnd ℂ w) (𝓝[upperHalf] ((-b.re : ℝ) : ℂ)) (𝓝[upperHalf] (b.re : ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h0 : -starRingEnd ℂ ((-b.re : ℝ) : ℂ) = (b.re : ℂ) := by simp
          rw [← h0]; exact (Complex.continuous_conj.neg.tendsto _).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw; simpa [upperHalf] using hw
      have h1' := (tendsto_R_half_real prob (-b.re)).1
      have h2' := Complex.continuous_conj.continuousAt.tendsto.comp ((tendsto_R_half_real prob b.re).1.comp hmap)
      have hcon : Tendsto (R_half prob) (𝓝[upperHalf] ((-b.re : ℝ) : ℂ)) (𝓝 (starRingEnd ℂ (R_bdry prob b.re))) := by
        refine h2'.congr' ?_
        have hlt' : ∀ᶠ w in 𝓝[upperHalf] ((-b.re : ℝ) : ℂ), w.im < 1 / 2 :=
          nhdsWithin_le_nhds ((Complex.continuous_im.tendsto _).eventually (gt_mem_nhds (by simp : ((-b.re : ℝ) : ℂ).im < 1 / 2)))
        filter_upwards [self_mem_nhdsWithin, hlt'] with w hw0 hw1
        simp only [Function.comp_apply]
        rw [R_half_neg_conj prob hw0 hw1, starRingEnd_self_apply]
      have hnebot : NeBot (𝓝[upperHalf] ((-b.re : ℝ) : ℂ)) := by
        refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε => ?_)
        exact ⟨((-b.re : ℝ) : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I, by simp [upperHalf]; positivity,
          by rw [dist_eq_norm]; simp; rw [abs_of_pos hε]; exact half_lt_self hε⟩
      have heq_bdry := tendsto_nhds_unique h1' hcon
      rw [heq_bdry, Complex.conj_eq_iff_im.mpr (tendsto_R_half_real prob b.re).2.2]
    · have h1 : ¬ (0 ≤ (-b).im) := by simp; linarith
      simp only [hgt.le, h1, ↓reduceIte, R_extHalf, hgt]
      have hrefl : reflHoriz 0 (-b) = -starRingEnd ℂ b := by unfold reflHoriz; simp
      have hp : 0 < (-starRingEnd ℂ b).im := by simp; linarith
      have hl : (-starRingEnd ℂ b).im < 1 / 2 := by simp; linarith [(abs_lt.mp hb).2]
      rw [hrefl]; simp only [hp, ↓reduceIte]
      rw [R_half_neg_conj prob hgt (abs_lt.mp hb).2, starRingEnd_self_apply]
  · have hnb : ¬ |(-b).im| < 1 / 2 := by simpa using hb
    simp only [R_symm, hb, hnb, ↓reduceIte]

/-! ### 6. Prescribed-real-part reflection `L_Q_Refl prob` across `E_+` -/

/-- Single-shift holomorphic boundary potential on `{|Im w| < 1/8}`. -/
noncomputable def uMu (μ : ℝ) (w : ℂ) : ℂ :=
  Complex.log ((1 - Complex.exp (-(4 * π * μ : ℂ) * FcUE w)) /
    ((1 - Real.exp (-(4 * π * μ * xiStar)) : ℝ) : ℂ))

/-- Holomorphic boundary potential `u_Q(w)` on `{|Im w| < 1/8}` matching `Re hbarA fQ (sInv (ζ_D (v + i/2)))`. -/
noncomputable def uQ (prob : FixedWeightProblem) (w : ℂ) : ℂ :=
  (∑ l : Fin prob.m, uMu (prob.μ l) w) - 2 * uMu 1 w

private lemma cosh_re_pos_eighth' {w : ℂ} (hw : |w.im| < 1 / 8) :
    1 / 2 < (Complex.cosh ((π : ℂ) * w)).re := by
  have hpi := Real.pi_pos
  rw [re_cosh']
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
  have h1 : 1 ≤ Real.cosh (π * w.re) := Real.one_le_cosh _
  have hcos : 1 / 2 < Real.cos (π * w.im) := by
    have hlt : |π * w.im| < π / 3 := by rw [abs_mul, abs_of_pos hpi]; nlinarith
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨by positivity, by linarith⟩ hlt
  nlinarith

private lemma one_add_cosh_sq_re_pos_eighth' {w : ℂ} (hw : |w.im| < 1 / 8) :
    1 < (1 + Complex.cosh ((π : ℂ) * w) ^ 2).re := by
  have hpi := Real.pi_pos
  have hre : (1 + Complex.cosh ((π : ℂ) * w) ^ 2).re =
      1 + (Complex.cosh ((π : ℂ) * w)).re ^ 2 - (Complex.cosh ((π : ℂ) * w)).im ^ 2 := by simp [sq]; ring
  rw [hre, re_cosh', im_cosh']
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
  have hcos2 : 0 < Real.cos (2 * (π * w.im)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [(abs_lt.mp hw).1], by nlinarith [(abs_lt.mp hw).2]⟩
  have halg : (Real.cosh (π * w.re) * Real.cos (π * w.im)) ^ 2 -
      (Real.sinh (π * w.re) * Real.sin (π * w.im)) ^ 2 =
      Real.cosh (π * w.re) ^ 2 * Real.cos (2 * (π * w.im)) + Real.sin (π * w.im) ^ 2 := by
    nlinarith [Real.cosh_sq (π * w.re), Real.sin_sq_add_cos_sq (π * w.im), Real.cos_two_mul (π * w.im)]
  linarith [halg, sq_nonneg (Real.sin (π * w.im)), mul_pos (sq_pos_of_pos (Real.cosh_pos (π * w.re))) hcos2]

private lemma sqrt_one_add_cosh_sq_re_pos_eighth' {w : ℂ} (hw : |w.im| < 1 / 8) :
    1 / 2 < ((1 + Complex.cosh ((π : ℂ) * w) ^ 2) ^ (1 / 2 : ℂ)).re := by
  set z := 1 + Complex.cosh ((π : ℂ) * w) ^ 2
  have hz_re : 1 < z.re := one_add_cosh_sq_re_pos_eighth' hw
  have hz_ne : z ≠ 0 := by intro h; rw [h] at hz_re; simp at hz_re; linarith
  have hz_norm : 1 < ‖z‖ := lt_of_lt_of_le hz_re (Complex.re_le_norm z)
  have harg : -π / 2 < z.arg ∧ z.arg < π / 2 := by
    have hcos : 0 < Real.cos z.arg := by
      rw [Complex.cos_arg hz_ne]; exact div_pos (by linarith) (norm_pos_iff.mpr hz_ne)
    have hle := Complex.arg_le_pi z
    have hgt := Complex.neg_pi_lt_arg z
    constructor
    · by_contra h; push Not at h
      have : Real.cos z.arg ≤ 0 := by
        rw [show Real.cos z.arg = -Real.cos (z.arg + π) by rw [Real.cos_add_pi]; ring, neg_nonpos]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      linarith
    · by_contra h; push Not at h
      have : Real.cos z.arg ≤ 0 := by
        rw [show Real.cos z.arg = -Real.cos (z.arg - π) by rw [Real.cos_sub_pi]; ring, neg_nonpos]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      linarith
  rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.exp_re]
  have him : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by simp [Complex.log_im]; ring
  have hre : (Complex.log z * (1 / 2 : ℂ)).re = Real.log ‖z‖ / 2 := by simp [Complex.log_re]; ring
  rw [him, hre]
  have hexp : 1 < Real.exp (Real.log ‖z‖ / 2) := Real.one_lt_exp_iff.mpr (div_pos (Real.log_pos hz_norm) two_pos)
  have hcos : 1 / 2 < Real.cos (z.arg / 2) := by
    have hlt : |z.arg / 2| < π / 3 := by rw [abs_lt]; constructor <;> linarith [harg.1, harg.2, Real.pi_pos]
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt
  nlinarith

private lemma re_FcUE_pos_eighth {w : ℂ} (hw : |w.im| < 1 / 8) : 0 < (FcUE w).re := by
  set A := Complex.cosh ((π : ℂ) * w) + (1 + Complex.cosh ((π : ℂ) * w) ^ 2) ^ (1 / 2 : ℂ)
  have hA_re : 1 < A.re := by
    simp only [A, Complex.add_re]; linarith [cosh_re_pos_eighth' hw, sqrt_one_add_cosh_sq_re_pos_eighth' hw]
  have hA_norm : 1 < ‖A‖ := lt_of_lt_of_le hA_re (Complex.re_le_norm A)
  unfold FcUE
  rw [div_eq_mul_inv, show ((π : ℂ))⁻¹ = (((π⁻¹ : ℝ)) : ℂ) by push_cast; rfl,
    mul_comm, Complex.re_ofReal_mul, Complex.log_re]
  exact mul_pos (inv_pos.mpr Real.pi_pos) (Real.log_pos hA_norm)

private lemma re_FcUE_ge_sixteenth {w : ℂ} (hw : |w.im| ≤ 1 / 16) :
    Real.log (5 / 4) / π ≤ (FcUE w).re := by
  have hw8 : |w.im| < 1 / 8 := by linarith
  have hpi := Real.pi_pos
  have hc_re : 3 / 4 ≤ (Complex.cosh ((π : ℂ) * w)).re := by
    rw [re_cosh']
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
    have h1 : 1 ≤ Real.cosh (π * w.re) := Real.one_le_cosh _
    have hcos : 3 / 4 ≤ Real.cos (π * w.im) := by
      have hle : |π * w.im| ≤ π / 6 := by rw [abs_mul, abs_of_pos hpi]; nlinarith
      have h2 : Real.cos (π / 6) ≤ Real.cos (π * w.im) := by
        rw [← Real.cos_abs (π * w.im)]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith⟩ ⟨by positivity, by linarith⟩ hle
      rw [Real.cos_pi_div_six] at h2
      have hsq3 : (3 / 2 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    nlinarith
  set A := Complex.cosh ((π : ℂ) * w) + (1 + Complex.cosh ((π : ℂ) * w) ^ 2) ^ (1 / 2 : ℂ)
  have hA_re : 5 / 4 ≤ A.re := by
    simp only [A, Complex.add_re]; linarith [sqrt_one_add_cosh_sq_re_pos_eighth' hw8]
  have hA_norm : 5 / 4 ≤ ‖A‖ := le_trans hA_re (Complex.re_le_norm A)
  unfold FcUE
  rw [div_eq_mul_inv (Complex.log _), show ((π : ℂ))⁻¹ = (((π⁻¹ : ℝ)) : ℂ) by push_cast; rfl,
    mul_comm, Complex.re_ofReal_mul, Complex.log_re, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hA_norm) (inv_nonneg.mpr hpi.le)

private lemma differentiableOn_FcUE : DifferentiableOn ℂ FcUE {w : ℂ | |w.im| < 1 / 8} := by
  intro w hw
  have hhw : |w.im| < 1 / 8 := hw
  have hc_diff : DifferentiableAt ℂ (fun z => Complex.cosh ((π : ℂ) * z)) w :=
    Complex.differentiableAt_cosh.comp w ((differentiableAt_const _).mul differentiableAt_id)
  have h1c_diff : DifferentiableAt ℂ (fun z => 1 + Complex.cosh ((π : ℂ) * z) ^ 2) w :=
    (differentiableAt_const _).add (hc_diff.pow 2)
  have h1c_slit : 1 + Complex.cosh ((π : ℂ) * w) ^ 2 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [one_add_cosh_sq_re_pos_eighth' hhw]))
  have hsq_diff : DifferentiableAt ℂ (fun z => (1 + Complex.cosh ((π : ℂ) * z) ^ 2) ^ (1 / 2 : ℂ)) w :=
    h1c_diff.cpow_const h1c_slit
  have hA_slit : Complex.cosh ((π : ℂ) * w) + (1 + Complex.cosh ((π : ℂ) * w) ^ 2) ^ (1 / 2 : ℂ) ∈
      Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by
      simp only [Complex.add_re]; linarith [cosh_re_pos_eighth' hhw, sqrt_one_add_cosh_sq_re_pos_eighth' hhw]))
  exact (((hc_diff.add hsq_diff).clog hA_slit).div_const _).differentiableWithinAt

private lemma differentiableOn_uMu {μ : ℝ} (hμ : 0 < μ) :
    DifferentiableOn ℂ (uMu μ) {w : ℂ | |w.im| < 1 / 8} := by
  intro w hw
  have hhw : |w.im| < 1 / 8 := hw
  have hopen : IsOpen {z : ℂ | |z.im| < 1 / 8} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hFc : DifferentiableAt ℂ FcUE w := differentiableOn_FcUE.differentiableAt (hopen.mem_nhds hhw)
  have hden_pos : 0 < 1 - Real.exp (-(4 * π * μ * xiStar)) := by
    rw [sub_pos, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos, xiStar_pos, mul_pos Real.pi_pos hμ]
  have hnorm_lt : ‖Complex.exp (-(4 * π * μ : ℂ) * FcUE w)‖ < 1 := by
    rw [Complex.norm_exp, show -(4 * π * μ : ℂ) = ((-(4 * π * μ) : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul, Real.exp_lt_one_iff]
    nlinarith [re_FcUE_pos_eighth hhw, mul_pos Real.pi_pos hμ]
  have hre_pos : 0 < ((1 - Complex.exp (-(4 * π * μ : ℂ) * FcUE w)) /
      ((1 - Real.exp (-(4 * π * μ * xiStar)) : ℝ) : ℂ)).re := by
    rw [div_eq_mul_inv, show (((1 - Real.exp (-(4 * π * μ * xiStar)) : ℝ) : ℂ))⁻¹ =
        (((1 - Real.exp (-(4 * π * μ * xiStar)))⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      mul_comm, Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.mpr hden_pos) (by simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm (Complex.exp (-(4 * π * μ : ℂ) * FcUE w))])
  have hnum : DifferentiableAt ℂ (fun z => (1 - Complex.exp (-(4 * π * μ : ℂ) * FcUE z)) /
      ((1 - Real.exp (-(4 * π * μ * xiStar)) : ℝ) : ℂ)) w :=
    ((differentiableAt_const _).sub (((differentiableAt_const _).mul hFc).cexp)).div_const _
  exact (hnum.clog (Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos))).differentiableWithinAt

lemma differentiableOn_uQ (prob : FixedWeightProblem) :
    DifferentiableOn ℂ (uQ prob) {w : ℂ | |w.im| < 1 / 8} := by
  unfold uQ
  exact (DifferentiableOn.fun_sum fun l _ => differentiableOn_uMu (prob.hμ l)).sub
    ((differentiableOn_const _).mul (differentiableOn_uMu one_pos))

lemma uQ_neg (prob : FixedWeightProblem) (w : ℂ) : uQ prob (-w) = uQ prob w := by
  unfold uQ uMu FcUE
  simp only [mul_neg, Complex.cosh_neg]

private lemma uMu_real {μ : ℝ} (hμ : 0 < μ) (v : ℝ) :
    uMu μ (v : ℂ) = ((Real.log ((1 - Real.exp (-(4 * π * μ * (Real.arsinh (Real.cosh (π * v)) / π)))) /
      (1 - Real.exp (-(4 * π * μ * xiStar)))) : ℝ) : ℂ) := by
  have hF_pos : 0 < Real.arsinh (Real.cosh (π * v)) / π :=
    div_pos (Real.arsinh_pos_iff.mpr (Real.cosh_pos _)) Real.pi_pos
  have h1 : 0 < 1 - Real.exp (-(4 * π * μ * (Real.arsinh (Real.cosh (π * v)) / π))) := by
    rw [sub_pos, Real.exp_lt_one_iff]; nlinarith [mul_pos Real.pi_pos hμ]
  have h2 : 0 < 1 - Real.exp (-(4 * π * μ * xiStar)) := by
    rw [sub_pos, Real.exp_lt_one_iff]; nlinarith [mul_pos Real.pi_pos hμ, xiStar_pos]
  unfold uMu
  rw [FcUE_real, show -(4 * π * μ : ℂ) * ((Real.arsinh (Real.cosh (π * v)) / π : ℝ) : ℂ) =
      ((-(4 * π * μ * (Real.arsinh (Real.cosh (π * v)) / π)) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
    ← Complex.ofReal_log (div_pos h1 h2).le]

lemma im_uQ_real (prob : FixedWeightProblem) (v : ℝ) : (uQ prob (v : ℂ)).im = 0 := by
  unfold uQ
  simp only [Complex.sub_im, Complex.im_sum, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
  rw [uMu_real one_pos v, Complex.ofReal_im, mul_zero, sub_zero]
  exact Finset.sum_eq_zero fun l _ => by rw [uMu_real (prob.hμ l) v, Complex.ofReal_im]

private lemma abs_re_uMu_le_sixteenth {μ : ℝ} (hμ : 0 < μ) :
    ∃ M : ℝ, 0 < M ∧ ∀ w : ℂ, |w.im| ≤ 1 / 16 → |(uMu μ w).re| ≤ M := by
  have hden_pos : 0 < 1 - Real.exp (-(4 * π * μ * xiStar)) := by
    rw [sub_pos, Real.exp_lt_one_iff]; nlinarith [mul_pos Real.pi_pos hμ, xiStar_pos]
  set r : ℝ := Real.exp (-(4 * μ * Real.log (5 / 4)))
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by have := Real.log_pos (by norm_num : (1 : ℝ) < 5 / 4); nlinarith)
  have hlo_pos : 0 < (1 - r) / (1 - Real.exp (-(4 * π * μ * xiStar))) := div_pos (by linarith) hden_pos
  have hhi_pos : 0 < 2 / (1 - Real.exp (-(4 * π * μ * xiStar))) := div_pos two_pos hden_pos
  refine ⟨max |Real.log ((1 - r) / (1 - Real.exp (-(4 * π * μ * xiStar))))|
      |Real.log (2 / (1 - Real.exp (-(4 * π * μ * xiStar))))| + 1, by positivity, fun w hw => ?_⟩
  have hnorm_e : ‖Complex.exp (-(4 * π * μ : ℂ) * FcUE w)‖ ≤ r := by
    rw [Complex.norm_exp, show -(4 * π * μ : ℂ) = ((-(4 * π * μ) : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
    apply Real.exp_le_exp.mpr
    have hFc := re_FcUE_ge_sixteenth hw
    have h1 : 4 * μ * Real.log (5 / 4) = 4 * π * μ * (Real.log (5 / 4) / π) := by
      field_simp [Real.pi_ne_zero]
    rw [h1]
    nlinarith [mul_pos Real.pi_pos hμ]
  have hlo_norm : (1 - r) / (1 - Real.exp (-(4 * π * μ * xiStar))) ≤
      ‖(1 - Complex.exp (-(4 * π * μ : ℂ) * FcUE w)) / ((1 - Real.exp (-(4 * π * μ * xiStar)) : ℝ) : ℂ)‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
    apply div_le_div_of_nonneg_right _ hden_pos.le
    have hre : 1 - r ≤ (1 - Complex.exp (-(4 * π * μ : ℂ) * FcUE w)).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm (Complex.exp (-(4 * π * μ : ℂ) * FcUE w))]
    exact hre.trans (Complex.re_le_norm _)
  have hhi_norm : ‖(1 - Complex.exp (-(4 * π * μ : ℂ) * FcUE w)) / ((1 - Real.exp (-(4 * π * μ * xiStar)) : ℝ) : ℂ)‖ ≤
      2 / (1 - Real.exp (-(4 * π * μ * xiStar))) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
    apply div_le_div_of_nonneg_right _ hden_pos.le
    calc ‖1 - Complex.exp (-(4 * π * μ : ℂ) * FcUE w)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(4 * π * μ : ℂ) * FcUE w)‖ := norm_sub_le _ _
      _ ≤ 1 + r := by rw [norm_one]; linarith
      _ ≤ 2 := by linarith
  unfold uMu; rw [Complex.log_re, abs_le]
  have h1 := Real.log_le_log hlo_pos hlo_norm
  have h2 := Real.log_le_log (lt_of_lt_of_le hlo_pos hlo_norm) hhi_norm
  constructor
  · linarith [neg_abs_le (Real.log ((1 - r) / (1 - Real.exp (-(4 * π * μ * xiStar))))),
      le_max_left |Real.log ((1 - r) / (1 - Real.exp (-(4 * π * μ * xiStar))))|
        |Real.log (2 / (1 - Real.exp (-(4 * π * μ * xiStar))))|]
  · linarith [le_abs_self (Real.log (2 / (1 - Real.exp (-(4 * π * μ * xiStar))))),
      le_max_right |Real.log ((1 - r) / (1 - Real.exp (-(4 * π * μ * xiStar))))|
        |Real.log (2 / (1 - Real.exp (-(4 * π * μ * xiStar))))|]

lemma abs_re_uQ_le_sixteenth (prob : FixedWeightProblem) :
    ∃ M : ℝ, 0 < M ∧ ∀ w : ℂ, |w.im| ≤ 1 / 16 → |(uQ prob w).re| ≤ M := by
  choose Ml hMl_pos hMl using fun l : Fin prob.m => abs_re_uMu_le_sixteenth (prob.hμ l)
  obtain ⟨M1, hM1_pos, hM1⟩ := abs_re_uMu_le_sixteenth one_pos
  have hsum_nn : 0 ≤ ∑ l : Fin prob.m, Ml l := Finset.sum_nonneg fun l _ => (hMl_pos l).le
  refine ⟨(∑ l : Fin prob.m, Ml l) + 2 * M1, by positivity, fun w hw => ?_⟩
  unfold uQ
  simp only [Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  calc |(∑ l : Fin prob.m, (uMu (prob.μ l) w).re) - 2 * (uMu 1 w).re|
      ≤ |∑ l : Fin prob.m, (uMu (prob.μ l) w).re| + |2 * (uMu 1 w).re| := abs_sub _ _
    _ ≤ (∑ l : Fin prob.m, |(uMu (prob.μ l) w).re|) + 2 * |(uMu 1 w).re| := by
        rw [abs_mul (2 : ℝ), show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
        exact add_le_add (Finset.abs_sum_le_sum_abs (fun l : Fin prob.m => (uMu (prob.μ l) w).re) Finset.univ) le_rfl
    _ ≤ (∑ l : Fin prob.m, Ml l) + 2 * M1 :=
        add_le_add (Finset.sum_le_sum fun l _ => hMl l w hw) (mul_le_mul_of_nonneg_left (hM1 w hw) two_pos.le)

private lemma continuousOn_hbarA_fQ_lower (prob : FixedWeightProblem) :
    ContinuousOn (fun b => hbarA (fQ prob) (sInv (zetaD b))) (bandUpper (1 / 8) ∩ {b : ℂ | b.im ≤ 1 / 2}) := by
  set S : Set ℂ := bandUpper (1 / 8) ∩ {b : ℂ | b.im ≤ 1 / 2}
  have hS_strip : S ⊆ imStrip := fun b hb =>
    ⟨by linarith [(abs_lt.mp (show |b.im - 1 / 2| < 1 / 8 from hb.1)).1],
     by linarith [(abs_lt.mp (show |b.im - 1 / 2| < 1 / 8 from hb.1)).2]⟩
  have hzeta_cont : ContinuousOn zetaD S := (differentiableOn_zetaD_imStrip.continuousOn).mono hS_strip
  have hzeta_mem : MapsTo zetaD S (closure halfDisc \ {Complex.I, -Complex.I}) := fun b hb => by
    rcases lt_or_eq_of_le (show b.im ≤ 1 / 2 from hb.2) with hlt | heq
    · have hhd := zetaD_mem_halfDisc (hS_strip hb).1 hlt
      exact ⟨subset_closure hhd, fun h => by
        simp only [mem_insert_iff, mem_singleton_iff] at h; obtain ⟨h1, h2⟩ := halfDisc_ne_pm_I hhd; tauto⟩
    · rw [show b = (b.re : ℂ) + Complex.I / 2 by apply Complex.ext <;> simp [heq]]
      exact zetaD_edge_mem_closure b.re
  have hsInv : ContinuousOn (fun b => sInv (zetaD b)) S := continuousOn_sInv.comp hzeta_cont hzeta_mem
  refine (continuousOn_hbarA (amp_fQ prob)).comp hsInv fun b hb => ?_
  have hm := hzeta_mem hb
  exact sInv_mem_closedStrip hm.1 (ne_of_mem_diff hm).1 (ne_of_mem_diff hm).2

private lemma differentiableOn_hbarA_fQ_lower (prob : FixedWeightProblem) :
    DifferentiableOn ℂ (fun b => hbarA (fQ prob) (sInv (zetaD b))) (bandUpper (1 / 8) ∩ {b : ℂ | b.im < 1 / 2}) := by
  intro b hb
  have hb_strip : b ∈ imStrip :=
    ⟨by linarith [(abs_lt.mp (show |b.im - 1 / 2| < 1 / 8 from hb.1)).1],
     by linarith [(abs_lt.mp (show |b.im - 1 / 2| < 1 / 8 from hb.1)).2]⟩
  have hhd := zetaD_mem_halfDisc hb_strip.1 hb.2
  have h12 := halfDisc_ne_special hhd
  have hzd : DifferentiableAt ℂ zetaD b :=
    differentiableOn_zetaD_imStrip.differentiableAt (isOpen_imStrip.mem_nhds hb_strip)
  have hsInv : DifferentiableAt ℂ sInv (zetaD b) :=
    differentiableAt_sInv (subset_closure hhd) h12.1 h12.2.1
  have hfQ : DifferentiableAt ℂ (hbarA (fQ prob)) (sInv (zetaD b)) :=
    (differentiableOn_hbarA_strip (amp_fQ prob)).differentiableAt
      (isOpen_strip.mem_nhds (sInv_mem_strip hhd))
  exact (hfQ.comp b (hsInv.comp b hzd)).differentiableWithinAt

private lemma exists_vOf_eq' {v : ℝ} (hv : 0 < v) : ∃ y ∈ Ioo (0 : ℝ) 1, vOf y = v := by
  set s := Real.sinh (π * v)
  have hs : 0 < s := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hv)
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : 0 < √(2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set y := s / (√2 + √(2 + s ^ 2))
  have hy0 : 0 < y := div_pos hs (by positivity)
  have hlt : s < √(2 + s ^ 2) := by rw [Real.lt_sqrt hs.le]; linarith
  have hy1 : y < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨y, ⟨hy0, hy1⟩, ?_⟩
  have h1y : 0 < 1 - y ^ 2 := by nlinarith
  have hratio : 2 * √2 * y / (1 - y ^ 2) = s := by
    have hden : √2 + √(2 + s ^ 2) ≠ 0 := by positivity
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2s : √(2 + s ^ 2) ^ 2 = 2 + s ^ 2 := Real.sq_sqrt (by positivity)
    rw [div_eq_iff h1y.ne']; simp only [y]; field_simp; nlinarith [hsq2, hsq2s]
  have hu : uSlit y - 1 = s ^ 2 := by
    rw [← hratio]; unfold uSlit
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp; nlinarith [hsq2]
  unfold vOf
  rw [hu, Real.sqrt_sq hs.le, show s = Real.sinh (π * v) from rfl, Real.arsinh_sinh,
    mul_div_cancel_left₀ _ Real.pi_ne_zero]

private lemma re_hbarA_fQ_edge (prob : FixedWeightProblem) (v : ℝ) :
    (hbarA (fQ prob) (sInv (zetaD ((v : ℂ) + Complex.I / 2)))).re = (uQ prob (v : ℂ)).re := by
  have hpos : ∀ w : ℝ, 0 < w →
      (hbarA (fQ prob) (sInv (zetaD ((w : ℂ) + Complex.I / 2)))).re = (uQ prob (w : ℂ)).re := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := exists_vOf_eq' hw
    have hzd : zetaD ((vOf y : ℂ) + Complex.I / 2) = starRingEnd ℂ (wPt y) := zetaD_edge_eq_conj_wPt hy
    have hsInv : sInv (starRingEnd ℂ (wPt y)) = 1 + Complex.I * ((-slitTau y : ℝ) : ℂ) := by
      have htan : sTan (1 + Complex.I * ((-slitTau y : ℝ) : ℂ)) = starRingEnd ℂ (wPt y) := by
        have h1 : 1 + Complex.I * ((-slitTau y : ℝ) : ℂ) = starRingEnd ℂ (1 + ((slitTau y : ℝ) : ℂ) * Complex.I) := by
          simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
        rw [h1, sTan_conj, sTan_one_add_eq_wPt, tanh_slitTau hy]
      rw [← htan]; exact sInv_sTan ⟨by simp, by simp⟩
    rw [hzd, hsInv, re_hbarA_right (amp_fQ prob), fQ_even prob]
    have hxT : xT (slitTau y) = xOf y := by rw [← xOf_tanh (slitTau y), tanh_slitTau hy]
    have hch_eq : Real.cosh (π * vOf y) = √(uSlit y) := by
      have hsh : Real.sinh (π * vOf y) = √(uSlit y - 1) := by
        unfold vOf; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
      have hsq : Real.cosh (π * vOf y) ^ 2 = uSlit y := by
        have hu1 := uSlit_gt_one hy.1 hy.2
        have := Real.cosh_sq (π * vOf y); rw [hsh, Real.sq_sqrt (by linarith)] at this; linarith
      rw [← Real.sqrt_sq (Real.cosh_pos _).le, hsq]
    have hF_eq : Real.arsinh (Real.cosh (π * vOf y)) / π = xOf y := by rw [hch_eq]; rfl
    unfold fQ aRel uQ lamT
    simp only [Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    rw [uMu_real one_pos (vOf y), Complex.ofReal_re, hF_eq, hxT]
    have hsum_eq : Real.log (nullAmp prob (xOf y) / nullAmp prob xiStar) =
        ∑ l : Fin prob.m, (uMu (prob.μ l) (vOf y : ℂ)).re := by
      rw [nullAmp_eq_prod, nullAmp_eq_prod, ← Finset.prod_div_distrib, Real.log_prod]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [uMu_real (prob.hμ l) (vOf y), Complex.ofReal_re, hF_eq]
        congr 2 <;> ring_nf
      · intro l _
        have h1 : 0 < 1 - Real.exp (-4 * π * prob.μ l * xOf y) := by
          rw [sub_pos, Real.exp_lt_one_iff]; nlinarith [mul_pos Real.pi_pos (prob.hμ l), xOf_pos hy]
        have h2 : 0 < 1 - Real.exp (-4 * π * prob.μ l * xiStar) := by
          rw [sub_pos, Real.exp_lt_one_iff]; nlinarith [mul_pos Real.pi_pos (prob.hμ l), xiStar_pos]
        exact (div_pos h1 h2).ne'
    rw [hsum_eq]; simp only [mul_one]
  have heven : ∀ w : ℝ, (hbarA (fQ prob) (sInv (zetaD (((-w : ℝ) : ℂ) + Complex.I / 2)))).re =
      (hbarA (fQ prob) (sInv (zetaD ((w : ℂ) + Complex.I / 2)))).re := by
    intro w
    have hcont_line : ∀ u : ℝ, Tendsto (fun t : ℝ => (hbarA (fQ prob) (sInv (zetaD ((u : ℂ) + ((1 / 2 - t : ℝ) : ℂ) * Complex.I)))).re)
        (𝓝[>] (0 : ℝ)) (𝓝 (hbarA (fQ prob) (sInv (zetaD ((u : ℂ) + Complex.I / 2)))).re) := by
      intro u
      have hu_mem : ((u : ℂ) + Complex.I / 2) ∈ bandUpper (1 / 8) ∩ {b : ℂ | b.im ≤ 1 / 2} :=
        ⟨by change |((u : ℂ) + Complex.I / 2).im - 1 / 2| < 1 / 8; simp, by simp⟩
      refine Complex.continuous_re.continuousAt.tendsto.comp
        ((continuousOn_hbarA_fQ_lower prob _ hu_mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩))
      · have hc : Continuous (fun t : ℝ => (u : ℂ) + ((1 / 2 - t : ℝ) : ℂ) * Complex.I) := by fun_prop
        have h0 : (u : ℂ) + ((1 / 2 - (0 : ℝ) : ℝ) : ℂ) * Complex.I = (u : ℂ) + Complex.I / 2 := by push_cast; ring
        rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with t ht0 ht1
        have ht0' : 0 < t := mem_Ioi.mp ht0
        refine ⟨?_, ?_⟩
        · change |((u : ℂ) + ((1 / 2 - t : ℝ) : ℂ) * Complex.I).im - 1 / 2| < 1 / 8
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          rw [abs_lt]; constructor <;> linarith
        · change ((u : ℂ) + ((1 / 2 - t : ℝ) : ℂ) * Complex.I).im ≤ 1 / 2
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]; linarith
    refine tendsto_nhds_unique (hcont_line (-w)) ((hcont_line w).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with t ht0 ht1
    have ht0' : 0 < t := mem_Ioi.mp ht0
    set b := (w : ℂ) + ((1 / 2 - t : ℝ) : ℂ) * Complex.I
    have hb_im : 0 < b.im ∧ b.im < 1 / 2 := by
      simp only [b, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact ⟨by linarith, by linarith⟩
    have hnb : -starRingEnd ℂ b = ((-w : ℝ) : ℂ) + ((1 / 2 - t : ℝ) : ℂ) * Complex.I := by
      simp only [b, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    have hzeta_conj : zetaD (-starRingEnd ℂ b) = starRingEnd ℂ (zetaD b) := by
      have hb_strip : b ∈ imStrip := ⟨hb_im.1, by linarith [hb_im.2]⟩
      have hcosh : Complex.cosh ((π : ℂ) * (-starRingEnd ℂ b)) = starRingEnd ℂ (Complex.cosh ((π : ℂ) * b)) := by
        rw [show (π : ℂ) * (-starRingEnd ℂ b) = -(starRingEnd ℂ ((π : ℂ) * b)) by
            rw [map_mul, Complex.conj_ofReal]; ring, Complex.cosh_neg]
        apply Complex.ext <;> simp [re_cosh', im_cosh']
      obtain ⟨_, hw_slit⟩ := zetaD_w_mem_slitPlane_imStrip hb_strip
      unfold zetaD
      rw [hcosh, ← Complex.conj_ofReal √2, ← map_sub, ← map_add, ← map_div₀]
      have hc := Complex.cpow_conj (((√2 : ℂ) - Complex.cosh ((π : ℂ) * b)) /
        ((√2 : ℂ) + Complex.cosh ((π : ℂ) * b))) (1 / 2 : ℂ) (Complex.slitPlane_arg_ne_pi hw_slit)
      rw [show starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) by rw [one_div, map_inv₀, map_ofNat]] at hc
      simpa using (congrArg (starRingEnd ℂ) hc).symm
    have hhd := zetaD_mem_halfDisc hb_im.1 hb_im.2
    rw [← hnb, hzeta_conj, sInv_conj hhd, hbarA_conj (amp_fQ prob) (strip_subset_closedStrip (sInv_mem_strip hhd)),
      Complex.conj_re]
  rcases lt_trichotomy v 0 with hlt | rfl | hgt
  · have h1 := heven (-v); rw [neg_neg] at h1
    rw [h1, hpos (-v) (by linarith), show ((-v : ℝ) : ℂ) = -(v : ℂ) by push_cast; ring, uQ_neg]
  · have hcont_L : Tendsto (fun w : ℝ => (hbarA (fQ prob) (sInv (zetaD ((w : ℂ) + Complex.I / 2)))).re)
        (𝓝[>] (0 : ℝ)) (𝓝 (hbarA (fQ prob) (sInv (zetaD (((0 : ℝ) : ℂ) + Complex.I / 2)))).re) := by
      have h0_mem : (((0 : ℝ) : ℂ) + Complex.I / 2) ∈ bandUpper (1 / 8) ∩ {b : ℂ | b.im ≤ 1 / 2} :=
        ⟨by change |(((0 : ℝ) : ℂ) + Complex.I / 2).im - 1 / 2| < 1 / 8; simp, by simp⟩
      refine Complex.continuous_re.continuousAt.tendsto.comp
        ((continuousOn_hbarA_fQ_lower prob _ h0_mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩))
      · exact ((Complex.continuous_ofReal.add continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      · filter_upwards with w
        exact ⟨by change |((w : ℂ) + Complex.I / 2).im - 1 / 2| < 1 / 8; simp, by simp⟩
    have hcont_R : Tendsto (fun w : ℝ => (uQ prob (w : ℂ)).re) (𝓝[>] (0 : ℝ)) (𝓝 (uQ prob ((0 : ℝ) : ℂ)).re) := by
      have hopen : IsOpen {w : ℂ | |w.im| < 1 / 8} :=
        isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
      have hc : ContinuousAt (uQ prob) ((0 : ℝ) : ℂ) :=
        (differentiableOn_uQ prob).continuousOn.continuousAt (hopen.mem_nhds (by simp))
      exact (Complex.continuous_re.continuousAt.tendsto.comp
        (hc.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto)).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hcont_L (hcont_R.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw; exact (hpos w (mem_Ioi.mp hw)).symm))
  · exact hpos v hgt

/-- Holomorphic reflection of `hbarA (fQ prob) ∘ sInv ∘ zetaD` across `E_+` onto `bandUpper (1/8)`. -/
noncomputable def L_Q_Refl (prob : FixedWeightProblem) (b : ℂ) : ℂ :=
  schwarzReflectPrescribedRe 0 (fun w => hbarA (fQ prob) (sInv (zetaD (-w + Complex.I / 2))))
    (uQ prob) (Complex.I / 2 - b)

lemma differentiableOn_L_Q_Refl (prob : FixedWeightProblem) :
    DifferentiableOn ℂ (L_Q_Refl prob) (bandUpper (1 / 8)) := by
  set U : Set ℂ := {w : ℂ | |w.im| < 1 / 8}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hU_symm : ∀ w ∈ U, reflHoriz 0 w ∈ U := fun w hw => by
    change |(reflHoriz 0 w).im| < 1 / 8
    rw [reflHoriz_im, two_mul, zero_add, zero_sub, abs_neg]; exact hw
  have hf_cont : ContinuousOn (fun w => hbarA (fQ prob) (sInv (zetaD (-w + Complex.I / 2))))
      (U ∩ {w : ℂ | 0 ≤ w.im}) :=
    (continuousOn_hbarA_fQ_lower prob).comp (by fun_prop) fun w hw =>
      ⟨by change |(-w + Complex.I / 2).im - 1 / 2| < 1 / 8
          rw [show (-w + Complex.I / 2).im - 1 / 2 = -w.im by simp, abs_neg]; exact hw.1,
       by change (-w + Complex.I / 2).im ≤ 1 / 2; have : 0 ≤ w.im := hw.2; simp; linarith⟩
  have hf_holo : DifferentiableOn ℂ (fun w => hbarA (fQ prob) (sInv (zetaD (-w + Complex.I / 2))))
      (U ∩ {w : ℂ | 0 < w.im}) :=
    (differentiableOn_hbarA_fQ_lower prob).comp (by fun_prop) fun w hw =>
      ⟨by change |(-w + Complex.I / 2).im - 1 / 2| < 1 / 8
          rw [show (-w + Complex.I / 2).im - 1 / 2 = -w.im by simp, abs_neg]; exact hw.1,
       by change (-w + Complex.I / 2).im < 1 / 2; have : 0 < w.im := hw.2; simp; linarith⟩
  have hf_re : ∀ w ∈ U, w.im = 0 →
      (hbarA (fQ prob) (sInv (zetaD (-w + Complex.I / 2)))).re = (uQ prob w).re := fun w _ hwim => by
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hwim)
    rw [hw_eq, show -(w.re : ℂ) + Complex.I / 2 = ((-w.re : ℝ) : ℂ) + Complex.I / 2 by push_cast; ring,
      re_hbarA_fQ_edge prob (-w.re), show ((-w.re : ℝ) : ℂ) = -(w.re : ℂ) by push_cast; ring, uQ_neg]
  have hrefl := schwarzReflection_prescribed_re hU_open hU_symm (differentiableOn_uQ prob)
    (fun w _ hwim => by
      have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hwim)
      rw [hw_eq]; exact im_uQ_real prob w.re)
    hf_cont hf_holo hf_re
  unfold L_Q_Refl
  exact hrefl.comp (by fun_prop) fun b hb => by
    change |(Complex.I / 2 - b).im| < 1 / 8
    rw [show (Complex.I / 2 - b).im = -(b.im - 1 / 2) by simp, abs_neg]; exact hb

lemma L_Q_Refl_eq_lower (prob : FixedWeightProblem) {b : ℂ} (hb : b.im ≤ 1 / 2) :
    L_Q_Refl prob b = hbarA (fQ prob) (sInv (zetaD b)) := by
  have hge : 0 ≤ (Complex.I / 2 - b).im := by simp; linarith
  simp only [L_Q_Refl, schwarzReflectPrescribedRe, hge, ↓reduceIte]
  congr 3; ring

lemma abs_re_L_Q_Refl_le (prob : FixedWeightProblem) :
    ∃ M : ℝ, 0 < M ∧ ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 → |(L_Q_Refl prob b).re| ≤ M := by
  obtain ⟨M1, hM1_pos, hM1⟩ := abs_re_hbarA_fQ_le prob
  obtain ⟨M2, hM2_pos, hM2⟩ := abs_re_uQ_le_sixteenth prob
  refine ⟨2 * M2 + M1, by positivity, fun b hb => ?_⟩
  have hb_im := abs_le.mp hb
  rcases le_or_gt b.im (1 / 2) with hle | hgt
  · rw [L_Q_Refl_eq_lower prob hle]
    have hcl : sInv (zetaD b) ∈ closedStrip := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact strip_subset_closedStrip (sInv_mem_strip (zetaD_mem_halfDisc (by linarith) hlt))
      · have hmem := zetaD_edge_mem_closure b.re
        rw [show b = (b.re : ℂ) + Complex.I / 2 by apply Complex.ext <;> simp [heq]]
        exact sInv_mem_closedStrip hmem.1 (ne_of_mem_diff hmem).1 (ne_of_mem_diff hmem).2
    linarith [hM1 _ hcl]
  · have hlt : ¬ (0 ≤ (Complex.I / 2 - b).im) := by simp; linarith
    unfold L_Q_Refl schwarzReflectPrescribedRe
    simp only [hlt, ↓reduceIte, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, Complex.conj_re]
    set z := -reflHoriz 0 (Complex.I / 2 - b) + Complex.I / 2
    have hz_im : 0 < z.im ∧ z.im < 1 / 2 := by
      have : z.im = 1 - b.im := by
        dsimp only [z]
        rw [Complex.add_im, Complex.neg_im, reflHoriz_im]
        simp only [Complex.sub_im, Complex.div_ofNat_im, Complex.I_im]
        ring
      rw [this]; constructor <;> linarith
    have hz_cl : sInv (zetaD z) ∈ closedStrip :=
      strip_subset_closedStrip (sInv_mem_strip (zetaD_mem_halfDisc hz_im.1 hz_im.2))
    have hIm_le : |(Complex.I / 2 - b).im| ≤ 1 / 16 := by
      rw [show (Complex.I / 2 - b).im = -(b.im - 1 / 2) by simp, abs_neg]; exact hb
    calc |2 * (uQ prob (Complex.I / 2 - b)).re - (hbarA (fQ prob) (sInv (zetaD z))).re|
        ≤ |2 * (uQ prob (Complex.I / 2 - b)).re| + |(hbarA (fQ prob) (sInv (zetaD z))).re| := abs_sub _ _
      _ = 2 * |(uQ prob (Complex.I / 2 - b)).re| + |(hbarA (fQ prob) (sInv (zetaD z))).re| := by
          rw [abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * M2 + M1 := add_le_add (mul_le_mul_of_nonneg_left (hM2 _ hIm_le) two_pos.le) (hM1 _ hz_cl)

/-! ### 7. Interior lower bound on `‖R4c (zetaD b)‖`, glued `R_ext prob`, and `gwEeExt prob` -/

private lemma norm_sinh_le_cosh_pi_mul_norm' {b : ℂ} (hb_re : |b.re| ≤ 1) :
    ‖Complex.sinh ((π : ℂ) * b)‖ ≤ Real.cosh π * (π * ‖b‖) := by
  have hpi := Real.pi_pos
  set S : Set ℂ := {z : ℂ | |z.re| ≤ π}
  have hS_conv : Convex ℝ S := convex_iff_segment_subset.mpr fun x hx y hy z hz => by
    rw [segment_eq_image] at hz; rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    change |((1 - t) • x + t • y).re| ≤ π
    simp only [Complex.add_re, Complex.smul_re]
    calc |(1 - t) * x.re + t * y.re| ≤ |(1 - t) * x.re| + |t * y.re| := abs_add_le _ _
      _ = (1 - t) * |x.re| + t * |y.re| := by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
      _ ≤ (1 - t) * π + t * π := by have hx' : |x.re| ≤ π := hx; have hy' : |y.re| ≤ π := hy; nlinarith
      _ = π := by ring
  have hbound : ∀ z ∈ S, ‖Complex.cosh z‖ ≤ Real.cosh π := fun z hz => by
    have hcosh_le : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Real.cosh_pos _).le
      rw [norm_cosh_sq]
      nlinarith [Real.cosh_sq_sub_sinh_sq z.re, Real.cos_sq_le_one z.im]
    exact hcosh_le.trans (Real.cosh_le_cosh.mpr (by rw [abs_of_pos hpi]; exact hz))
  have h0_mem : (0 : ℂ) ∈ S := by simp [S, hpi.le]
  have hb_mem : (π : ℂ) * b ∈ S := by
    change |((π : ℂ) * b).re| ≤ π
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [abs_mul, abs_of_pos hpi]; nlinarith
  have hmvt := hS_conv.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (Complex.hasDerivAt_sinh z).differentiableAt)
    (fun z hz => by rw [(Complex.hasDerivAt_sinh z).deriv]; exact hbound z hz)
    h0_mem hb_mem
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi] using hmvt

lemma norm_R4c_zetaD_interior_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ b : ℂ, 0 < b.im → b.im ≤ 7 / 16 → c ≤ ‖R4c (zetaD b)‖ := by
  have hpi := Real.pi_pos
  have hkap := kap_pos
  have hs2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2_gt1 : (1 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  set c_c : ℝ := Real.cos (7 * π / 16)
  have hcc_pos : 0 < c_c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set csq : ℝ := (2 - √2) * c_c * min π (Real.cosh π)⁻¹ / (2 * √2 * kap ^ 2)
  have hcsq_pos : 0 < csq := by
    have : 0 < 2 - √2 := by linarith
    have : 0 < (Real.cosh π)⁻¹ := inv_pos.mpr (Real.cosh_pos _)
    positivity
  refine ⟨√csq, Real.sqrt_pos.mpr hcsq_pos, fun b hb0 hb1 => ?_⟩
  have hb_half : b.im < 1 / 2 := by linarith
  have hb_strip : b ∈ imStrip := ⟨hb0, by linarith⟩
  have hhd := zetaD_mem_halfDisc hb0 hb_half
  -- ‖1 + 2 z - z^2‖ ≥ 2 - √2 on halfDisc
  have hpoly : 2 - √2 ≤ ‖1 + 2 * zetaD b - zetaD b ^ 2‖ := by
    have hfac : (1 : ℂ) + 2 * zetaD b - zetaD b ^ 2 =
        (((1 + √2 : ℝ) : ℂ) - zetaD b) * (zetaD b - ((1 - √2 : ℝ) : ℂ)) := by
      have hs2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      push_cast; linear_combination -hs2
    rw [hfac, norm_mul]
    have h1 : √2 ≤ ‖((1 + √2 : ℝ) : ℂ) - zetaD b‖ := by
      have := norm_sub_norm_le (((1 + √2 : ℝ) : ℂ)) (zetaD b)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
      linarith [hhd.1]
    have h2 : √2 - 1 ≤ ‖zetaD b - ((1 - √2 : ℝ) : ℂ)‖ := by
      have hre : √2 - 1 ≤ (zetaD b - ((1 - √2 : ℝ) : ℂ)).re := by simp; linarith [hhd.2]
      exact hre.trans (Complex.re_le_norm _)
    have hprod : 2 - √2 = √2 * (√2 - 1) := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hprod]
    exact mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
  -- ‖√2 + cosh(π b)‖ ≥ c_c * cosh(π b.re)
  have hden_ge : c_c * Real.cosh (π * b.re) ≤ ‖(√2 : ℂ) + Complex.cosh ((π : ℂ) * b)‖ := by
    have hcos_ge : c_c ≤ Real.cos (π * b.im) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by nlinarith⟩ ⟨by positivity, by nlinarith⟩ (by nlinarith)
    have hre : c_c * Real.cosh (π * b.re) ≤ ((√2 : ℂ) + Complex.cosh ((π : ℂ) * b)).re := by
      rw [Complex.add_re, Complex.ofReal_re, re_cosh']
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
      nlinarith [Real.cosh_pos (π * b.re)]
    exact hre.trans (Complex.re_le_norm _)
  -- ‖√2 + cosh(π b)‖ * ‖π b / sinh(π b)‖ ≥ c_c * min π (cosh π)⁻¹
  have hsh_ne : Complex.sinh ((π : ℂ) * b) ≠ 0 := by
    intro h0; exact Complex.slitPlane_ne_zero (pi_mul_div_sinh_mem_slitPlane hb_strip) (by rw [h0, div_zero])
  have hprod_ge : c_c * min π (Real.cosh π)⁻¹ ≤
      ‖(√2 : ℂ) + Complex.cosh ((π : ℂ) * b)‖ * ‖(π : ℂ) * b / Complex.sinh ((π : ℂ) * b)‖ := by
    by_cases hre1 : |b.re| ≤ 1
    · have h1 : (Real.cosh π)⁻¹ ≤ ‖(π : ℂ) * b / Complex.sinh ((π : ℂ) * b)‖ := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
        have hbn : 0 < ‖b‖ := norm_pos_iff.mpr (by intro h0; rw [h0] at hb0; simp at hb0)
        rw [inv_eq_one_div, div_le_div_iff₀ (Real.cosh_pos _) (norm_pos_iff.mpr hsh_ne)]
        have := norm_sinh_le_cosh_pi_mul_norm' hre1
        linarith
      have h2 : c_c ≤ ‖(√2 : ℂ) + Complex.cosh ((π : ℂ) * b)‖ :=
        (le_mul_of_one_le_right hcc_pos.le (Real.one_le_cosh _)).trans hden_ge
      calc c_c * min π (Real.cosh π)⁻¹ ≤ c_c * (Real.cosh π)⁻¹ :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hcc_pos.le
        _ ≤ _ := mul_le_mul h2 h1 (inv_nonneg.mpr (Real.cosh_pos _).le) (norm_nonneg _)
    · push Not at hre1
      have hsh_le : ‖Complex.sinh ((π : ℂ) * b)‖ ≤ Real.cosh (π * b.re) := by
        apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Real.cosh_pos _).le
        rw [norm_sinh_sq]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
        nlinarith [Real.cosh_sq_sub_sinh_sq (π * b.re), Real.sin_sq_le_one (π * b.im)]
      have hpb : π ≤ ‖(π : ℂ) * b‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
        have : 1 ≤ ‖b‖ := le_trans hre1.le (Complex.abs_re_le_norm b)
        nlinarith
      have h1 : π / Real.cosh (π * b.re) ≤ ‖(π : ℂ) * b / Complex.sinh ((π : ℂ) * b)‖ := by
        rw [norm_div]
        exact div_le_div₀ (by positivity) hpb (norm_pos_iff.mpr hsh_ne) hsh_le
      calc c_c * min π (Real.cosh π)⁻¹ ≤ c_c * π :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hcc_pos.le
        _ = (c_c * Real.cosh (π * b.re)) * (π / Real.cosh (π * b.re)) := by
            field_simp [(Real.cosh_pos _).ne']
        _ ≤ _ := mul_le_mul hden_ge h1 (by positivity) (norm_nonneg _)
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _)
  rw [Real.sq_sqrt hcsq_pos.le, ← norm_pow, R4c_zetaD_sq_eq hb0 hb_half,
    one_add_zetaD_sq_eq hb_strip, norm_div, norm_mul, norm_div, norm_div, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs2_pos,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkap]
  have h1 : ‖1 + 2 * zetaD b - zetaD b ^ 2‖ / (2 * √2 / ‖(√2 : ℂ) + Complex.cosh ((π : ℂ) * b)‖) *
      ‖(π : ℂ) * b / Complex.sinh ((π : ℂ) * b)‖ / kap ^ 2 =
      ‖1 + 2 * zetaD b - zetaD b ^ 2‖ *
        (‖(√2 : ℂ) + Complex.cosh ((π : ℂ) * b)‖ * ‖(π : ℂ) * b / Complex.sinh ((π : ℂ) * b)‖) /
        (2 * √2 * kap ^ 2) := by
    have hden_ne : ‖(√2 : ℂ) + Complex.cosh ((π : ℂ) * b)‖ ≠ 0 :=
      (lt_of_lt_of_le (mul_pos hcc_pos (Real.cosh_pos _)) hden_ge).ne'
    field_simp [hden_ne]
  rw [h1]
  dsimp only [csq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_assoc]
  exact mul_le_mul hpoly hprod_ge (by have : 0 < (Real.cosh π)⁻¹ := inv_pos.mpr (Real.cosh_pos _); positivity)
    (norm_nonneg _)

/-- Upper-band formula for the ratio `R_ext prob` on `bandUpper (1/8)`. -/
noncomputable def R_upper (prob : FixedWeightProblem) (b : ℂ) : ℂ :=
  (R4cStrip b ^ (2 * (prob.w - 1)))⁻¹ * Complex.exp (-L_Q_Refl prob b + DeltaPhi_diff prob b)

lemma differentiableOn_R_upper (prob : FixedWeightProblem) :
    DifferentiableOn ℂ (R_upper prob) (bandUpper (1 / 8)) := by
  intro b hb
  have hopen8 : IsOpen (bandUpper (1 / 8)) :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hb_q : b ∈ bandUpper (1 / 4) := lt_trans (show |b.im - 1 / 2| < 1 / 8 from hb) (by norm_num)
  have hb_strip : b ∈ imStrip :=
    ⟨by linarith [(abs_lt.mp (show |b.im - 1 / 2| < 1 / 8 from hb)).1],
     by linarith [(abs_lt.mp (show |b.im - 1 / 2| < 1 / 8 from hb)).2]⟩
  have hR4 : DifferentiableAt ℂ R4cStrip b := differentiableOn_R4cStrip.differentiableAt (isOpen_band.mem_nhds hb_q)
  have hLQ : DifferentiableAt ℂ (L_Q_Refl prob) b := (differentiableOn_L_Q_Refl prob).differentiableAt (hopen8.mem_nhds hb)
  have hdp : DifferentiableAt ℂ (DeltaPhi_diff prob) b :=
    (differentiableOn_DeltaPhi_diff prob).differentiableAt (isOpen_imStrip.mem_nhds hb_strip)
  unfold R_upper
  exact (((hR4.pow (2 * (prob.w - 1))).inv (pow_ne_zero _ (R4cStrip_ne_zero hb_q))).mul
    ((hLQ.neg.add hdp).cexp)).differentiableWithinAt

lemma R_upper_ne_zero (prob : FixedWeightProblem) {b : ℂ} (hb : b ∈ bandUpper (1 / 8)) :
    R_upper prob b ≠ 0 := by
  have hb_q : b ∈ bandUpper (1 / 4) := lt_trans (show |b.im - 1 / 2| < 1 / 8 from hb) (by norm_num)
  unfold R_upper
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (R4cStrip_ne_zero hb_q))) (Complex.exp_ne_zero _)

lemma R_upper_eq_R_half (prob : FixedWeightProblem) {b : ℂ} (hb : b ∈ bandUpper (1 / 8)) (hb_lt : b.im < 1 / 2) :
    R_upper prob b = R_half prob b := by
  have hb_q : b ∈ bandUpper (1 / 4) := lt_trans (show |b.im - 1 / 2| < 1 / 8 from hb) (by norm_num)
  unfold R_upper R_half
  rw [R4cStrip_eq_R4c hb_q hb_lt, L_Q_Refl_eq_lower prob hb_lt.le]

/-- Even, zero-free, holomorphic ratio `R_ext prob` on `{|Im b| < 5/8}`. -/
noncomputable def R_ext (prob : FixedWeightProblem) (b : ℂ) : ℂ :=
  if |b.im| < 1 / 2 then R_symm prob b
  else if 0 < b.im then R_upper prob b
  else R_upper prob (-b)

lemma R_ext_eq_R_symm (prob : FixedWeightProblem) {b : ℂ} (hb : |b.im| < 1 / 2) :
    R_ext prob b = R_symm prob b := by simp only [R_ext, hb, ↓reduceIte]

lemma R_ext_eq_R_upper (prob : FixedWeightProblem) {b : ℂ} (hb : b ∈ bandUpper (1 / 8)) :
    R_ext prob b = R_upper prob b := by
  have hb_im := abs_lt.mp (show |b.im - 1 / 2| < 1 / 8 from hb)
  have hb_pos : 0 < b.im := by linarith
  by_cases hmid : |b.im| < 1 / 2
  · rw [R_ext_eq_R_symm prob hmid, R_symm_eq_R_half prob hb_pos (abs_lt.mp hmid).2,
      R_upper_eq_R_half prob hb (abs_lt.mp hmid).2]
  · simp only [R_ext, hmid, hb_pos, ↓reduceIte]

lemma R_ext_neg (prob : FixedWeightProblem) (b : ℂ) : R_ext prob (-b) = R_ext prob b := by
  by_cases hmid : |b.im| < 1 / 2
  · have hmid' : |(-b).im| < 1 / 2 := by simpa using hmid
    rw [R_ext_eq_R_symm prob hmid', R_ext_eq_R_symm prob hmid, R_symm_neg]
  · have hmid' : ¬ |(-b).im| < 1 / 2 := by simpa using hmid
    have hne : b.im ≠ 0 := by intro h0; exact hmid (by rw [h0, abs_zero]; norm_num)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : ¬ (0 < b.im) := not_lt.mpr hlt.le
      have h2 : 0 < (-b).im := by simp; linarith
      simp only [R_ext, hmid, hmid', h1, h2, ↓reduceIte]
    · have h1 : ¬ (0 < (-b).im) := by simp; linarith
      simp only [R_ext, hmid, hmid', h1, hgt, ↓reduceIte, neg_neg]

lemma R_ext_real_pos (prob : FixedWeightProblem) (x : ℝ) :
    0 < (R_ext prob (x : ℂ)).re ∧ (R_ext prob (x : ℂ)).im = 0 := by
  rw [R_ext_eq_R_symm prob (by simp)]
  exact R_symm_real_pos prob x

lemma R_ext_eq_R_half (prob : FixedWeightProblem) {b : ℂ} (hb0 : 0 < b.im) (hb1 : b.im < 1 / 2) :
    R_ext prob b = R_half prob b := by
  rw [R_ext_eq_R_symm prob (abs_lt.mpr ⟨by linarith, hb1⟩), R_symm_eq_R_half prob hb0 hb1]

lemma differentiableOn_R_ext (prob : FixedWeightProblem) :
    DifferentiableOn ℂ (R_ext prob) {b : ℂ | |b.im| < 5 / 8} := by
  intro b hb
  have hbim : |b.im| < 5 / 8 := hb
  by_cases hmid : |b.im| < 1 / 2
  · have hd := (differentiableOn_R_symm prob).differentiableAt (isOpen_symmStrip.mem_nhds hmid)
    have hev : R_symm prob =ᶠ[𝓝 b] R_ext prob :=
      Filter.eventuallyEq_of_mem (isOpen_symmStrip.mem_nhds hmid) fun w hw => (R_ext_eq_R_symm prob hw).symm
    exact (hd.congr_of_eventuallyEq hev.symm).differentiableWithinAt
  · have hopen8 : IsOpen (bandUpper (1 / 8)) :=
      isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
    have hge : 1 / 2 ≤ |b.im| := not_lt.mp hmid
    rcases le_or_gt 0 b.im with hpos | hneg
    · have hb8 : b ∈ bandUpper (1 / 8) := by
        change |b.im - 1 / 2| < 1 / 8
        rw [abs_of_nonneg hpos] at hge hbim
        rw [abs_lt]; constructor <;> linarith
      have hd := (differentiableOn_R_upper prob).differentiableAt (hopen8.mem_nhds hb8)
      have hev : R_upper prob =ᶠ[𝓝 b] R_ext prob :=
        Filter.eventuallyEq_of_mem (hopen8.mem_nhds hb8) fun w hw => (R_ext_eq_R_upper prob hw).symm
      exact (hd.congr_of_eventuallyEq hev.symm).differentiableWithinAt
    · have hnb8 : -b ∈ bandUpper (1 / 8) := by
        change |(-b).im - 1 / 2| < 1 / 8
        rw [abs_of_neg hneg] at hge hbim
        simp only [Complex.neg_im]; rw [abs_lt]; constructor <;> linarith
      have hcomp : DifferentiableAt ℂ (fun w => R_upper prob (-w)) b :=
        ((differentiableOn_R_upper prob).differentiableAt (hopen8.mem_nhds hnb8)).comp b differentiableAt_id.neg
      have hopen_neg : IsOpen {w : ℂ | -w ∈ bandUpper (1 / 8)} := hopen8.preimage continuous_neg
      have hev : (fun w => R_upper prob (-w)) =ᶠ[𝓝 b] R_ext prob :=
        Filter.eventuallyEq_of_mem (hopen_neg.mem_nhds hnb8) fun w hw => by
          rw [← R_ext_neg prob w, R_ext_eq_R_upper prob hw]
      exact (hcomp.congr_of_eventuallyEq hev.symm).differentiableWithinAt

lemma R_ext_ne_zero (prob : FixedWeightProblem) {b : ℂ} (hb : |b.im| < 5 / 8) :
    R_ext prob b ≠ 0 := by
  by_cases hmid : |b.im| < 1 / 2
  · rw [R_ext_eq_R_symm prob hmid]; exact R_symm_ne_zero prob hmid
  · have hge : 1 / 2 ≤ |b.im| := not_lt.mp hmid
    rcases le_or_gt 0 b.im with hpos | hneg
    · have hb8 : b ∈ bandUpper (1 / 8) := by
        change |b.im - 1 / 2| < 1 / 8; rw [abs_of_nonneg hpos] at hge hb; rw [abs_lt]; constructor <;> linarith
      rw [R_ext_eq_R_upper prob hb8]; exact R_upper_ne_zero prob hb8
    · have hnb8 : -b ∈ bandUpper (1 / 8) := by
        change |(-b).im - 1 / 2| < 1 / 8; rw [abs_of_neg hneg] at hge hb; simp only [Complex.neg_im]; rw [abs_lt]; constructor <;> linarith
      rw [← R_ext_neg prob b, R_ext_eq_R_upper prob hnb8]; exact R_upper_ne_zero prob hnb8

lemma norm_R_ext_strip_le (prob : FixedWeightProblem) :
    ∃ M : ℝ, 0 < M ∧ ∀ b : ℂ, |b.im| ≤ 1 / 2 + 1 / 16 → ‖R_ext prob b‖ ≤ M := by
  obtain ⟨c1, hc1_pos, hc1⟩ := norm_R4c_zetaD_interior_ge
  obtain ⟨c2, _, hc2_pos, hc2⟩ := norm_R4cStrip_bounds_32
  obtain ⟨MQ, hMQ_pos, hMQ⟩ := abs_re_hbarA_fQ_le prob
  obtain ⟨ML, hML_pos, hML⟩ := abs_re_L_Q_Refl_le prob
  obtain ⟨Cint, hCint_pos, hCint⟩ := abs_re_DeltaPhi_diff_interior_le prob
  obtain ⟨Cband, hCband_pos, hCband⟩ := norm_DeltaPhi_diff_band_le prob
  set M1 : ℝ := (c1 ^ (2 * (prob.w - 1)))⁻¹ * Real.exp (MQ + Cint)
  set M2 : ℝ := (c2 ^ (2 * (prob.w - 1)))⁻¹ * Real.exp (ML + Cband)
  set M : ℝ := max M1 M2
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hpos_half : ∀ b : ℂ, 0 < b.im → b.im ≤ 1 / 2 + 1 / 16 → ‖R_ext prob b‖ ≤ M := by
    intro b hb0 hb_hi
    rcases le_or_gt b.im (7 / 16) with hb7 | hb7
    · rw [R_ext_eq_R_half prob hb0 (by linarith)]
      unfold R_half
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_exp, Complex.add_re, Complex.neg_re]
      have hR4_pow : (‖R4c (zetaD b)‖ ^ (2 * (prob.w - 1)))⁻¹ ≤ (c1 ^ (2 * (prob.w - 1)))⁻¹ :=
        inv_anti₀ (pow_pos hc1_pos _) (pow_le_pow_left₀ hc1_pos.le (hc1 b hb0 hb7) _)
      have hre1 := (abs_le.mp (hMQ _ (strip_subset_closedStrip (sInv_mem_strip (zetaD_mem_halfDisc hb0 (by linarith)))))).1
      have hre2 := (abs_le.mp (hCint b hb0 hb7)).2
      calc (‖R4c (zetaD b)‖ ^ (2 * (prob.w - 1)))⁻¹ *
            Real.exp (-(hbarA (fQ prob) (sInv (zetaD b))).re + (DeltaPhi_diff prob b).re)
          ≤ (c1 ^ (2 * (prob.w - 1)))⁻¹ * Real.exp (MQ + Cint) :=
            mul_le_mul hR4_pow (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
        _ ≤ M := le_max_left _ _
    · have hb8 : b ∈ bandUpper (1 / 8) := by change |b.im - 1 / 2| < 1 / 8; rw [abs_lt]; constructor <;> linarith
      have hb32 : b ∈ bandUpper (3 / 32) := by change |b.im - 1 / 2| < 3 / 32; rw [abs_lt]; constructor <;> linarith
      have hb16 : |b.im - 1 / 2| ≤ 1 / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hb4 : b ∈ bandUpper (1 / 4) := lt_trans (show |b.im - 1 / 2| < 1 / 8 from hb8) (by norm_num)
      rw [R_ext_eq_R_upper prob hb8]
      unfold R_upper
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_exp, Complex.add_re, Complex.neg_re]
      have hR4_ge : c2 ≤ ‖R4cStrip b‖ := by
        have h1 := (hc2 b hb32).1
        have h2 : (1 : ℝ) ≤ (1 + |b.re|) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg b.re]) (by norm_num)
        nlinarith
      have hR4_pow : (‖R4cStrip b‖ ^ (2 * (prob.w - 1)))⁻¹ ≤ (c2 ^ (2 * (prob.w - 1)))⁻¹ :=
        inv_anti₀ (pow_pos hc2_pos _) (pow_le_pow_left₀ hc2_pos.le hR4_ge _)
      have hre1 := (abs_le.mp (hML b hb16)).1
      have hre2 := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hCband b hb4))).2
      calc (‖R4cStrip b‖ ^ (2 * (prob.w - 1)))⁻¹ *
            Real.exp (-(L_Q_Refl prob b).re + (DeltaPhi_diff prob b).re)
          ≤ (c2 ^ (2 * (prob.w - 1)))⁻¹ * Real.exp (ML + Cband) :=
            mul_le_mul hR4_pow (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
        _ ≤ M := le_max_right _ _
  refine ⟨M, hMpos, fun b hb => ?_⟩
  rcases lt_trichotomy 0 b.im with hb0 | hb0 | hb0
  · exact hpos_half b hb0 ((le_abs_self _).trans hb)
  · have hopen : IsOpen {w : ℂ | |w.im| < 5 / 8} := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hc : ContinuousAt (fun t : ℝ => ‖R_ext prob (b + (t : ℂ) * Complex.I)‖) 0 := by
      have hcR : ContinuousAt (R_ext prob) b :=
        (differentiableOn_R_ext prob).continuousOn.continuousAt (hopen.mem_nhds (by change |b.im| < 5 / 8; rw [← hb0, abs_zero]; norm_num))
      have h0 : b + ((0 : ℝ) : ℂ) * Complex.I = b := by simp
      exact (ContinuousAt.comp (f := fun t : ℝ => b + (t : ℂ) * Complex.I) (g := R_ext prob)
        (by rwa [h0]) (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).norm
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖R_ext prob (b + (t : ℂ) * Complex.I)‖ ≤ M := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
      exact hpos_half (b + (t : ℂ) * Complex.I) (by simp [← hb0, ht.1]) (by simp [← hb0]; linarith [ht.2])
    simpa using le_of_tendsto hc.continuousWithinAt hev
  · rw [← R_ext_neg prob b]
    exact hpos_half (-b) (by simp [hb0]) (by rw [abs_of_neg hb0] at hb; simpa using hb)

/-! ### 8. General-weight stripped envelope `gwEeExt prob` and its strip contract -/

/-- General-weight stripped envelope `ℰ_δ^{(w,Q)}(b) = EeExt δ b * R_ext prob b` on
`{|Im b| < 1/2 + η_δ}` (`ctu:strip`, `cts:smooth-env` (2)). -/
noncomputable def gwEeExt (prob : FixedWeightProblem) (δ : ℝ) (b : ℂ) : ℂ :=
  EeExt δ b * R_ext prob b

theorem differentiableOn_gwEeExt (prob : FixedWeightProblem) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    DifferentiableOn ℂ (gwEeExt prob δ) {b : ℂ | |b.im| < 1 / 2 + etaDelta δ} := by
  have hη : etaDelta δ < 1 / 16 := etaDelta_lt_one_sixteenth hδ0 hδ1.le
  exact (differentiableOn_EeExt hδ0 hδ1).mul
    ((differentiableOn_R_ext prob).mono fun b hb => by change |b.im| < 5 / 8; have : |b.im| < 1 / 2 + etaDelta δ := hb; linarith)

theorem gwEeExt_ne_zero (prob : FixedWeightProblem) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    {b : ℂ} (hb : |b.im| < 1 / 2 + etaDelta δ) : gwEeExt prob δ b ≠ 0 := by
  have hη : etaDelta δ < 1 / 16 := etaDelta_lt_one_sixteenth hδ0 hδ1.le
  exact mul_ne_zero (EeExt_ne_zero hδ0 hδ1 hb) (R_ext_ne_zero prob (by linarith))

theorem gwEeExt_neg (prob : FixedWeightProblem) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (b : ℂ) :
    gwEeExt prob δ (-b) = gwEeExt prob δ b := by
  unfold gwEeExt; rw [EeExt_neg hδ0 hδ4, R_ext_neg]

theorem gwEeExt_real_pos (prob : FixedWeightProblem) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (x : ℝ) :
    0 < (gwEeExt prob δ (x : ℂ)).re ∧ (gwEeExt prob δ (x : ℂ)).im = 0 := by
  have h1 := EeExt_real_pos hδ0 hδ4 x
  have h2 := R_ext_real_pos prob x
  unfold gwEeExt
  exact ⟨by rw [Complex.mul_re, h1.2, h2.2]; nlinarith, by rw [Complex.mul_im, h1.2, h2.2]; ring⟩

theorem gwEeExt_eq_EstrippedOf (prob : FixedWeightProblem) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {b : ℂ} (hb0 : 0 < b.im) (hb1 : b.im < 1 / 2) :
    gwEeExt prob δ b = EstrippedOf (gwOuterStripDatum prob) δ b := by
  unfold gwEeExt
  rw [EeExt_eq_Estripped hδ0 hδ4 hb0 hb1, R_ext_eq_R_half prob hb0 hb1, Estripped_mul_R_half prob hδ0 hδ4 hb0 hb1]

/-- **Global strip bound for `gwEeExt prob`** (`ctu:strip`, `cts:smooth-env` (2)):
for every `prob : FixedWeightProblem`, there exist `δ0 ∈ (0, 1/10)` and `C > 0` such that
`‖gwEeExt prob δ b‖ ≤ C (min 1 (min ‖b - i/2‖ ‖b + i/2‖) + δ)^{-1/2} (1 + |Re b|)^{-1/2} e^{-2π|Re b|}`
on `{|Im b| ≤ 1/2 + η_δ/2}`. -/
theorem norm_gwEeExt_strip_le (prob : FixedWeightProblem) :
    ∃ δ0 C : ℝ, 0 < δ0 ∧ δ0 < 1 / 10 ∧ etaDelta δ0 < 1 / 16 ∧ 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ < δ0 →
        ∀ b : ℂ, |b.im| ≤ 1 / 2 + etaDelta δ / 2 →
          ‖gwEeExt prob δ b‖ ≤ C * (min 1 (min ‖b - Complex.I / 2‖ ‖b + Complex.I / 2‖) + δ) ^ (-(1 : ℝ) / 2) *
            ((1 + |b.re|) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π * |b.re|))) := by
  obtain ⟨δ0_v, C_v, hδ0_p, hδ0_4, _, hCv_pos, hEe⟩ := norm_EeExt_strip_le
  obtain ⟨M_R, hMR_pos, hR⟩ := norm_R_ext_strip_le prob
  set δ0 : ℝ := min (1 / 20) δ0_v
  have hδ0_pos : 0 < δ0 := lt_min (by norm_num) hδ0_p
  have hδ0_10 : δ0 < 1 / 10 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη0 : etaDelta δ0 < 1 / 16 := etaDelta_lt_one_sixteenth hδ0_pos hδ0_10.le
  refine ⟨δ0, C_v * M_R, hδ0_pos, hδ0_10, hη0, mul_pos hCv_pos hMR_pos, fun δ hδ0 hδ1 b hb => ?_⟩
  have hδv : δ < δ0_v := lt_of_lt_of_le hδ1 (min_le_right _ _)
  have hδ10 : δ < 1 / 10 := lt_trans hδ1 hδ0_10
  have hη : etaDelta δ < 1 / 16 := etaDelta_lt_one_sixteenth hδ0 hδ10.le
  unfold gwEeExt
  rw [norm_mul]
  calc ‖EeExt δ b‖ * ‖R_ext prob b‖
      ≤ (C_v * (min 1 (min ‖b - Complex.I / 2‖ ‖b + Complex.I / 2‖) + δ) ^ (-(1 : ℝ) / 2) *
          ((1 + |b.re|) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π * |b.re|)))) * M_R :=
        mul_le_mul (hEe δ hδ0 hδv b hb) (hR b (by linarith)) (norm_nonneg _) (by positivity)
    _ = (C_v * M_R) * (min 1 (min ‖b - Complex.I / 2‖ ‖b + Complex.I / 2‖) + δ) ^ (-(1 : ℝ) / 2) *
          ((1 + |b.re|) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π * |b.re|))) := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.goutWA_eq_gout_mul_halfDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms goutWA_eq_gout_mul_halfDisc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.differentiableOn_gwEeExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms differentiableOn_gwEeExt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gwEeExt_eq_EstrippedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gwEeExt_eq_EstrippedOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.norm_gwEeExt_strip_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_gwEeExt_strip_le

end FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
