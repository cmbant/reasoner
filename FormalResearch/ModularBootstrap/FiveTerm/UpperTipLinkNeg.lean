module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipLink
public import FormalResearch.ModularBootstrap.Upper.Ramped.LangerTauSpec

/-!
# The tip link below the tip (`x < ξ_*`; `a > 0`)

`TipLink`: near `ξ_*`, `a(x) = -K τ(x)` with `K = 2^{2/3} β_tip`, `τ = langerTau`.  For `x ≥ ξ_*` this is `upperTip_chart`.
For `x < ξ_*` (so `a > 0` and the saddle sits on the imaginary axis `v = i t`, `β = -t²`) the same cubic identity
`φ(v(s); x') = a s + s³/3` at `s = i √a` gives `slitDeficit(ξ_* - x') = (2/3) a^{3/2}`, and `langerTau_eq_of_lt` closes it.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign FormalResearch.SignUncertainty.CtChart
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- The edge frequency along the imaginary axis: `F(i u) = arsinh(cos(π u))/π`. -/
noncomputable def tipImagEdge (u : ℝ) : ℝ := Real.arsinh (Real.cos (π * u)) / π

lemma virEdgeFC_I_mul (u : ℝ) : virEdgeFC (Complex.I * (u : ℂ)) = (tipImagEdge u : ℂ) := by
  unfold virEdgeFC tipImagEdge Real.arsinh
  have hch : Complex.cosh ((π : ℂ) * (Complex.I * (u : ℂ))) = ((Real.cos (π * u) : ℝ) : ℂ) := by
    rw [show (π : ℂ) * (Complex.I * (u : ℂ)) = (((π * u : ℝ)) : ℂ) * Complex.I by push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos]
  have h1 : 1 + ((Real.cos (π * u) : ℝ) : ℂ) ^ 2 = ((1 + Real.cos (π * u) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hpos1 : 0 ≤ 1 + Real.cos (π * u) ^ 2 := by positivity
  have hsqrt : ((1 + Real.cos (π * u) ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((√(1 + Real.cos (π * u) ^ 2) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hpos1,
      ← Real.sqrt_eq_rpow]
  have hpos_sum : 0 < Real.cos (π * u) + √(1 + Real.cos (π * u) ^ 2) := by
    have h2 : |Real.cos (π * u)| < √(1 + Real.cos (π * u) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have := neg_abs_le (Real.cos (π * u))
    linarith
  rw [hch, h1, hsqrt, ← Complex.ofReal_add, ← Complex.ofReal_log hpos_sum.le]
  push_cast; rfl

lemma tipImagEdge_zero : tipImagEdge 0 = xiStar := by
  simp [tipImagEdge, xiStar]

lemma continuous_tipImagEdge : Continuous tipImagEdge := by
  unfold tipImagEdge
  exact (Real.continuous_arsinh.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const _

lemma differentiable_tipImagEdge : Differentiable ℝ tipImagEdge := by
  unfold tipImagEdge
  exact (Real.differentiable_arsinh.comp (Real.differentiable_cos.comp
    ((differentiable_const _).mul differentiable_id))).div_const _

lemma sinh_pi_mul_tipImagEdge (u : ℝ) : Real.sinh (π * tipImagEdge u) = Real.cos (π * u) := by
  unfold tipImagEdge
  rw [mul_div_cancel₀ _ Real.pi_pos.ne', Real.sinh_arsinh]

lemma tipImagEdge_pos {t : ℝ} (ht : t < 1 / 2) (ht0 : 0 ≤ t) : 0 < tipImagEdge t := by
  unfold tipImagEdge
  have hc : 0 < Real.cos (π * t) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  have := Real.arsinh_pos_iff.mpr hc
  positivity

lemma tipImagEdge_lt {t : ℝ} (ht : t < 1 / 2) (ht0 : 0 < t) : tipImagEdge t < xiStar := by
  unfold tipImagEdge xiStar
  have hc : Real.cos (π * t) < 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : Real.cos (π * t) = 1 := le_antisymm (Real.cos_le_one _) hcon
    rw [Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])] at h1
    nlinarith [Real.pi_pos]
  have := Real.arsinh_lt_arsinh.mpr hc
  exact div_lt_div_of_pos_right this Real.pi_pos

/-- `slitDeficit(ξ_* - F(i t)) = (4π/3) (∫₀ᵗ F(i u) du - t F(i t))`, `0 ≤ t ≤ 1`. -/
lemma slitDeficit_tipImagEdge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    slitDeficit (xiStar - tipImagEdge t) =
      (4 * π / 3) * ((∫ u in (0 : ℝ)..t, tipImagEdge u) - t * tipImagEdge t) := by
  set f := tipImagEdge with hf
  set g : ℝ → ℝ := fun s => Real.arccos (Real.sinh (π * s)) with hg
  have hgc : Continuous g := by
    unfold g
    exact Real.continuous_arccos.comp (Real.continuous_sinh.comp (continuous_const.mul continuous_id))
  have hfc : Continuous f := continuous_tipImagEdge
  have hfd : ∀ u, HasDerivAt f (deriv f u) u := fun u => (differentiable_tipImagEdge u).hasDerivAt
  let E : ℝ → ℝ := fun u => (∫ s in (f u)..xiStar, g s) + π * (u * f u - ∫ w in (0 : ℝ)..u, f w)
  have hE : ∀ u, HasDerivAt E (deriv f u * (π * u - g (f u))) u := by
    intro u
    have h1 : HasDerivAt (fun u => ∫ s in xiStar..(f u), g s) (g (f u) * deriv f u) u :=
      (hgc.integral_hasStrictDerivAt xiStar (f u)).hasDerivAt.comp u (hfd u)
    have h1' : HasDerivAt (fun u => ∫ s in (f u)..xiStar, g s) (-(g (f u) * deriv f u)) u := by
      have := h1.neg
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_) |>.congr_deriv rfl
      simp only [Pi.neg_apply]
      rw [intervalIntegral.integral_symm]
    have h2 : HasDerivAt (fun u => ∫ w in (0 : ℝ)..u, f w) (f u) u :=
      (hfc.integral_hasStrictDerivAt 0 u).hasDerivAt
    have h3 : HasDerivAt (fun u => u * f u) (1 * f u + u * deriv f u) u := (hasDerivAt_id u).mul (hfd u)
    have h4 := h1'.add ((h3.sub h2).const_mul π)
    refine h4.congr_deriv ?_
    ring
  have hE0 : E 0 = 0 := by
    simp only [E, hf, tipImagEdge_zero]; simp
  have hcont : ContinuousOn E (Icc 0 1) := fun u _ => (hE u).continuousAt.continuousWithinAt
  have hder : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivWithinAt E 0 (Ici u) u := by
    intro u hu
    have hgf : g (f u) = π * u := by
      simp only [g, hf, sinh_pi_mul_tipImagEdge]
      exact Real.arccos_cos (by nlinarith [Real.pi_pos, hu.1]) (by nlinarith [Real.pi_pos, hu.2])
    have := (hE u).hasDerivWithinAt (s := Ici u)
    rwa [hgf, sub_self, mul_zero] at this
  have hconst := constant_of_has_deriv_right_zero hcont hder t ⟨ht0, ht1⟩
  rw [hE0] at hconst
  unfold slitDeficit
  have : xiStar - (xiStar - f t) = f t := by ring
  rw [this]
  have hE' : (∫ s in (f t)..xiStar, g s) = -π * (t * f t - ∫ w in (0 : ℝ)..t, f w) := by
    simp only [E] at hconst; linarith
  simp only [g] at hE'
  rw [hE']; ring

/-- The dual phase on the imaginary axis: `φ(i t; F(i t)) = i (4π/3) (∫₀ᵗ F(i u) du - t F(i t))`. -/
lemma virPhiDualC_I_mul {t : ℝ} (ht : t ≠ 0) :
    virPhiDualC (Complex.I * (t : ℂ)) (tipImagEdge t : ℂ) =
      Complex.I * (((4 * π / 3) * ((∫ u in (0 : ℝ)..t, tipImagEdge u) - t * tipImagEdge t) : ℝ) : ℂ) := by
  unfold virPhiDualC virPhi0C
  have hint : ∫ τ in (0 : ℝ)..1, (virEdgeFC ((τ : ℂ) * (Complex.I * (t : ℂ))) - (xiStar : ℂ)) * (Complex.I * (t : ℂ)) =
      (((∫ τ in (0 : ℝ)..1, (tipImagEdge (t * τ) - xiStar)) : ℝ) : ℂ) * (Complex.I * (t : ℂ)) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [show (τ : ℂ) * (Complex.I * (t : ℂ)) = Complex.I * ((t * τ : ℝ) : ℂ) by push_cast; ring,
      virEdgeFC_I_mul]
    push_cast; ring
  have hI : ∫ τ in (0 : ℝ)..1, (tipImagEdge (t * τ) - xiStar) =
      t⁻¹ * (∫ u in (0 : ℝ)..t, tipImagEdge u) - xiStar := by
    have hi : IntervalIntegrable (fun τ : ℝ => tipImagEdge (t * τ)) volume 0 1 := by
      have := continuous_tipImagEdge
      exact (by fun_prop : Continuous fun τ : ℝ => tipImagEdge (t * τ)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_comp_mul_left (fun u => tipImagEdge u) ht]
    simp
  rw [hint, hI]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  push_cast
  field_simp
  ring

/-- **The saddle below the tip (`a > 0`).**  For small `a > 0` the saddle `v = V(i√a; a)` lies on the imaginary axis,
`v = i t` with `0 < t < 1/4`, `F(i t) = x'(a)`, and the cubic identity gives `φ(i t; x'(a)) = (2/3) i a √a`. -/
lemma virV_saddle_real_pos : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), 0 < a →
    ∃ t : ℝ, 0 < t ∧ t < 1 / 4 ∧ virEdgeFC (Complex.I * (t : ℂ)) = virXPrime (a : ℂ) ∧
      virPhiDualC (Complex.I * (t : ℂ)) (virXPrime (a : ℂ)) = (2 / 3 : ℂ) * Complex.I * ((a * √a : ℝ) : ℂ) := by
  have hta : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝 0) (𝓝 0) :=
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  have htb : Tendsto (fun a : ℝ => virBetaOfA (a : ℂ)) (𝓝 0) (𝓝 0) := by
    have := contDiffAt_virBetaOfA.continuousAt.tendsto
    rw [virBetaOfA_zero] at this
    exact this.comp hta
  have hrB : ∀ᶠ a : ℝ in 𝓝 0, (virBetaOfA (a : ℂ)).im = 0 := by
    filter_upwards [hta.eventually virBetaOfA_conj] with a hc
    rw [Complex.conj_ofReal] at hc
    exact Complex.conj_eq_iff_im.mp hc.symm
  have hrD : ∀ᶠ a : ℝ in 𝓝 0, 0 < (virDC (virBetaOfA (a : ℂ))).re ∧
      (virDC (virBetaOfA (a : ℂ))).im = 0 := by
    have htd : Tendsto (fun a : ℝ => virDC (virBetaOfA (a : ℂ))) (𝓝 0) (𝓝 ((virD0 : ℝ) : ℂ)) := by
      have := contDiffAt_virDC.continuousAt.tendsto
      rw [virDC_zero] at this
      exact this.comp htb
    have hre_set : {z : ℂ | 0 < z.re} ∈ 𝓝 ((virD0 : ℝ) : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp [virD0_pos])
    filter_upwards [hta.eventually virBetaOfA_conj, htb.eventually virDC_conj, htd.eventually hre_set] with a hc hd hre
    rw [Complex.conj_ofReal] at hc
    have hbc : starRingEnd ℂ (virBetaOfA (a : ℂ)) = virBetaOfA (a : ℂ) := hc.symm
    rw [hbc] at hd
    exact ⟨hre, Complex.conj_eq_iff_im.mp hd.symm⟩
  -- the small imaginary-axis point `i √(max (-β) 0)`
  have htt : Tendsto (fun a : ℝ => √(max (-(virBetaOfA (a : ℂ)).re) 0)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hcr : ContinuousAt (fun a : ℝ => (virBetaOfA (a : ℂ)).re) (0 : ℝ) :=
      Complex.continuous_re.continuousAt.comp
        (contDiffAt_virBetaOfA.continuousAt.comp_of_eq
          (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))) Complex.ofReal_zero)
    have hcm : ContinuousAt (fun a : ℝ => √(max (-(virBetaOfA (a : ℂ)).re) 0)) (0 : ℝ) :=
      Real.continuous_sqrt.continuousAt.comp ((hcr.neg).max continuousAt_const)
    simpa [virBetaOfA_zero] using hcm.tendsto
  have htz : Tendsto (fun a : ℝ => Complex.I * ((√(max (-(virBetaOfA (a : ℂ)).re) 0) : ℝ) : ℂ))
      (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp htt
    simpa using (tendsto_const_nhds (x := Complex.I)).mul this
  have hts : Tendsto (fun a : ℝ => Complex.I * ((√(max a 0) : ℝ) : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hc : Continuous fun a : ℝ => Complex.I * ((√(max a 0) : ℝ) : ℂ) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.max continuous_const).sqrt)
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hpair : Tendsto (fun a : ℝ => (Complex.I * ((√(max a 0) : ℝ) : ℂ), (a : ℂ))) (𝓝 0) (𝓝 (0, 0)) :=
    hts.prodMk_nhds hta
  filter_upwards [hrB, hrD, hta.eventually virAC_virBetaOfA, htb.eventually vir_saddle_Z,
    htz.eventually virEdgeFC_sub_xiStar_eq, hpair.eventually virPhiDualC_virV_eq,
    htt.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with a hB hD ha_ac hz_sad hz_sub hphi_v ht_small ha_pos
  set β : ℝ := (virBetaOfA (a : ℂ)).re with hβdef
  have hB_c : virBetaOfA (a : ℂ) = (β : ℂ) := Complex.ext rfl hB
  have hD_re_pos : 0 < (virDC (β : ℂ)).re := by rw [← hB_c]; exact hD.1
  have hD_c : virDC (β : ℂ) = (((virDC (β : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (by rw [← hB_c]; exact hD.2)
  set d := (virDC (β : ℂ)).re with hddef
  have h_ac_r : -d ^ 2 * β = a := by
    have h1 := ha_ac
    rw [hB_c] at h1
    unfold virAC at h1
    rw [hD_c] at h1
    have h2 : (-((d : ℂ) ^ 2) * (β : ℂ)).re = (a : ℂ).re := congrArg Complex.re h1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_re] at h2
    exact h2
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hD_re_pos
  have hβ_neg : β < 0 := by
    by_contra hcon
    push Not at hcon
    nlinarith only [h_ac_r, ha_pos, hd2, hcon]
  have ha_eq : a = d ^ 2 * (-β) := by linarith only [h_ac_r]
  have hsqa : √a = d * √(-β) := by
    rw [ha_eq, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hD_re_pos.le]
  set t : ℝ := √(-β) with htdef
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht_sq : t ^ 2 = -β := Real.sq_sqrt (by linarith)
  have hmax : max (-(virBetaOfA (a : ℂ)).re) 0 = -β := max_eq_left (by linarith)
  rw [hmax] at ht_small hz_sub
  -- the saddle `V(i√a; a) = i t`
  have hs2 : (Complex.I * ((√a : ℝ) : ℂ)) ^ 2 = ((-a : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt ha_pos.le]; push_cast; ring
  have h_sq_eq : ((-a : ℝ) : ℂ) = virDC (β : ℂ) ^ 2 * (β : ℂ) := by
    rw [hD_c]
    exact_mod_cast (by linarith only [h_ac_r] : -a = d ^ 2 * β)
  have hZ_val : virZf (((-a : ℝ) : ℂ), (β : ℂ)) = (β : ℂ) := by
    rw [h_sq_eq]; simpa [hB_c] using hz_sad
  have hV_val : virV (Complex.I * ((√a : ℝ) : ℂ)) (a : ℂ) = Complex.I * (t : ℂ) := by
    unfold virV virTf virUf
    rw [hB_c, hs2, hZ_val, virVf_diag, hD_c, hsqa]
    have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_re_pos.ne'
    push_cast
    field_simp
  have hz2 : (Complex.I * (t : ℂ)) ^ 2 = (β : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, ht_sq]; push_cast; ring
  have hedge : virEdgeFC (Complex.I * (t : ℂ)) = virXPrime (a : ℂ) := by
    have hs_eq := hz_sub
    rw [show (Complex.I * ((√(-β) : ℝ) : ℂ)) = Complex.I * (t : ℂ) from rfl, hz2] at hs_eq
    unfold virXPrime virXPrimeOfBeta
    rw [hB_c]
    linear_combination hs_eq
  refine ⟨t, ht_pos, ht_small, hedge, ?_⟩
  have hp := hphi_v
  rw [max_eq_left ha_pos.le, hV_val] at hp
  rw [hp]
  have hs3 : (√a : ℝ) ^ 2 = a := Real.sq_sqrt ha_pos.le
  push_cast
  have : (Complex.I * (√a : ℂ)) ^ 3 = -(Complex.I * (a : ℂ) * (√a : ℂ)) := by
    have h3 : (√a : ℂ) ^ 2 = (a : ℂ) := by exact_mod_cast hs3
    calc (Complex.I * (√a : ℂ)) ^ 3 = Complex.I ^ 2 * Complex.I * ((√a : ℂ) ^ 2 * (√a : ℂ)) := by ring
      _ = _ := by rw [Complex.I_sq, h3]; ring
  rw [this]; ring

/-- **The Langer link below the tip (`a > 0`)**: `τ(Re x'(a)) = -a/K`, `K = 2^{2/3} β_tip`, for small `a > 0`. -/
lemma langerTau_virXPrime_pos : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), 0 < a →
    0 < (virXPrime (a : ℂ)).re ∧ (virXPrime (a : ℂ)).re < xiStar ∧
      langerTau (virXPrime (a : ℂ)).re = -a / ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) := by
  filter_upwards [virV_saddle_real_pos] with a H ha
  obtain ⟨t, ht0, ht4, hedge, hphi⟩ := H ha
  have hx : virXPrime (a : ℂ) = (tipImagEdge t : ℂ) := by rw [← hedge, virEdgeFC_I_mul]
  have hre : (virXPrime (a : ℂ)).re = tipImagEdge t := by rw [hx, Complex.ofReal_re]
  have hpos : 0 < tipImagEdge t := tipImagEdge_pos (by linarith) ht0.le
  have hlt : tipImagEdge t < xiStar := tipImagEdge_lt (by linarith) ht0
  refine ⟨by rw [hre]; exact hpos, by rw [hre]; exact hlt, ?_⟩
  rw [hre]
  have hP := virPhiDualC_I_mul ht0.ne'
  rw [← hx, hphi] at hP
  have hP' : (2 / 3 : ℝ) * (a * √a) = (4 * π / 3) * ((∫ u in (0 : ℝ)..t, tipImagEdge u) - t * tipImagEdge t) := by
    have h1 : Complex.I * (((2 / 3 : ℝ) * (a * √a) : ℝ) : ℂ) = Complex.I * ((((4 * π / 3) * ((∫ u in (0 : ℝ)..t, tipImagEdge u) - t * tipImagEdge t)) : ℝ) : ℂ) := by
      rw [← hP]; push_cast; ring
    have h2 := mul_left_cancel₀ Complex.I_ne_zero h1
    exact_mod_cast h2
  have hD := slitDeficit_tipImagEdge ht0.le (by linarith : t ≤ 1)
  rw [← hP'] at hD
  have hpos' : 0 < tipImagEdge t := hpos
  rw [langerTau_eq_of_lt hpos hlt, hD]
  have hk := kTip_pos
  have hbt := betaTip_pos
  have hpi := Real.pi_pos
  have hkt : (3 * π * kTip) = 2 * betaTip ^ (3 / 2 : ℝ) := by
    have hb := four_thirds_betaTip_rpow
    have hkt' : KTip = 2 * π * kTip := rfl
    linarith only [hb, hkt']
  have hs3 : a * √a = a ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one, Real.sqrt_eq_rpow]
  have hbase : (2 / 3 : ℝ) * (a * √a) / (2 * π * kTip) = a ^ (3 / 2 : ℝ) / (2 * betaTip ^ (3 / 2 : ℝ)) := by
    rw [hs3, ← hkt]; field_simp
  have hden_pos : 0 ≤ 2 * betaTip ^ (3 / 2 : ℝ) := by positivity
  rw [hbase, Real.div_rpow (Real.rpow_nonneg ha.le _) hden_pos,
    Real.mul_rpow (by norm_num) (Real.rpow_nonneg hbt.le _),
    ← Real.rpow_mul ha.le, ← Real.rpow_mul hbt.le]
  norm_num
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.langerTau_virXPrime_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms langerTau_virXPrime_pos

/-- **The tip link through the turning point.**  There is `r > 0` such that for `|x - ξ_*| < r`,
`a(x) = -K τ(x)`, `K = 2^{2/3} β_tip`, `τ = langerTau`: `x ≥ ξ_*` is `upperTip_chart`; for `x < ξ_*` (`a(x) > 0`) it is
`langerTau_virXPrime_pos`.  Class: proved. -/
theorem upperTip_link : ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, |x - xiStar| < r →
    aOfX x = -((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) * langerTau x := by
  obtain ⟨r1, κ1, a1, hr1, hκ1, ha1, H1⟩ := upperTip_chart
  obtain ⟨a₁, κ, r2, ha₁, hκ, hr2, -, hanti, Hx⟩ := aOfX_chart
  obtain ⟨ε, hε, Hε⟩ := Metric.eventually_nhds_iff.mp langerTau_virXPrime_pos
  have hK : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip := by
    have := betaTip_pos; positivity
  refine ⟨min r1 (min r2 (κ * ε)), lt_min hr1 (lt_min hr2 (mul_pos hκ hε)), fun x hx => ?_⟩
  have hx1 : |x - xiStar| < r1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : |x - xiStar| < r2 := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
  have hx3 : |x - xiStar| < κ * ε := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
  rcases le_or_gt xiStar x with hge | hlt
  · exact (H1 x hx1).2.2.2.2.2.2 hge
  · obtain ⟨h1, h2, -, h4, -⟩ := Hx x hx2
    set a := aOfX x with ha
    have hapos : 0 < a := by
      by_contra hcon
      push Not at hcon
      have h0 : (0 : ℝ) ∈ Ioo (-a₁) a₁ := ⟨by linarith, ha₁⟩
      have hai : a ∈ Ioo (-a₁) a₁ := abs_lt.mp h1
      rcases hcon.lt_or_eq with hneg | heq
      · have := hanti hai h0 hneg
        rw [virXPrimeRe_zero, h2] at this
        linarith
      · rw [heq, virXPrimeRe_zero] at h2
        linarith
    have hae : |a| < ε := by
      by_contra hcon
      push Not at hcon
      nlinarith only [h4, hx3, hcon, hκ]
    have hre : (virXPrime (a : ℂ)).re = x := h2
    obtain ⟨-, -, hτ⟩ := Hε (y := a) (by rw [Real.dist_eq, sub_zero]; exact hae) hapos
    rw [hre] at hτ
    rw [hτ]
    have hb : betaTip ≠ 0 := betaTip_pos.ne'
    have h2' : (2 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := by positivity
    field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperTip_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperTip_link

end FormalResearch.ModularBootstrap.FiveTerm
