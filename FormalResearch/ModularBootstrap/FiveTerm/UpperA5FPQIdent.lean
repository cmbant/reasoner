module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPConst
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMacro

/-! # A5 defect, `Q` structure: identification of the window objects with the chart data

For `x > ξ_*` with `τ(x) < ρ`: `G_geo(x) = Gτ(τ(x)) · U` (`U = |m_δ(i y)|`) and the tip exponent `E(c, x) = |a₁| (λ/κ) X_h(τ(x))`.
Class: proved. -/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQIdent

open FiveTerm.UpperDesign UpperA5Slit UpperA5FPQChart UpperA5FPConst UpperA5FPMacro FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Upper.Comb UpperA5Density UpperA5BandMean FormalResearch.ModularBootstrap.Upper.Ramped
  FiveTerm.OuterStrip FormalResearch.Special

/-- `slitBandScale · π · (κ/λ)^{1/2} = √q₀`: the amplitude `Gτ(0) = 1` normalisation. -/
theorem scale_const {c : ℝ} (hc : 0 < c) :
    slitBandScale c * π * (kappaComb / lam c) ^ (1 / 2 : ℝ) = √q0 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hξ := xiStar_pos
  have hβ := betaTip_pos
  have hP2 := P2
  have hb32 := beta_three_halves
  have hb : betaTip ^ (3 / 2 : ℝ) = betaTip * betaTip ^ (1 / 2 : ℝ) := beta_three_halves'
  have hcc : c ^ (-(1 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hc]; norm_num
  rw [kl_half hc]
  unfold slitBandScale cStar alphaC
  have hs : 0 < betaTip ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hβ _
  have hπ := Real.pi_pos
  have e1 : c ^ (-(1 / 3) : ℝ) / (2 * xiStar / (3 * betaTip)) * (xiStar / (2 * √2 * π)) * π *
      (betaTip ^ (1 / 2 : ℝ) * c ^ (1 / 3 : ℝ)) =
      (c ^ (-(1 / 3) : ℝ) * c ^ (1 / 3 : ℝ)) * (3 * (betaTip * betaTip ^ (1 / 2 : ℝ)) / (4 * √2)) := by
    field_simp
    norm_num
  rw [e1, hcc, ← hb, hb32]
  field_simp
  nlinarith only [hP2]

/-- The hypotheses on the chart function `Qt = y(x(τ))²` (`qt_data`). -/
structure ChartHyp (Qt : ℝ → ℝ) (ρ : ℝ) : Prop where
  hρ : 0 < ρ
  hQ : ContDiffOn ℝ 4 Qt (Ioo (-ρ) ρ)
  h0 : Qt 0 = 0
  hder : deriv Qt 0 = π / (2 * √2)
  hq : ∀ τ ∈ Ioo (-ρ) ρ, π / (4 * √2) < dslope Qt 0 τ ∧ |Qt τ| ≤ 1 / 4
  hy : ∀ x, xiStar ≤ x → langerTau x < ρ → yOfX x ^ 2 = Qt (langerTau x)

theorem qt_factor {Qt : ℝ → ℝ} {ρ : ℝ} (H : ChartHyp Qt ρ) {τ : ℝ} :
    Qt τ = τ * dslope Qt 0 τ := by
  have := sub_smul_dslope Qt 0 τ
  rw [smul_eq_mul, sub_zero, H.h0, sub_zero] at this
  exact this.symm

theorem q_factor {Qt : ℝ → ℝ} {ρ : ℝ} (H : ChartHyp Qt ρ) {τ : ℝ} :
    dslope Qt 0 τ = π / (2 * √2) + τ * dslope (dslope Qt 0) 0 τ := by
  have := sub_smul_dslope (dslope Qt 0) 0 τ
  rw [smul_eq_mul, sub_zero, dslope_same, H.hder] at this
  linarith only [this]

theorem tipE_eq_Xh {Qt : ℝ → ℝ} {ρ : ℝ} (H : ChartHyp Qt ρ) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x)
    (hxρ : langerTau x < ρ) :
    UpperDesign.tipE c x = |airyZero 1| * (lam c / kappaComb) * Xh Qt (langerTau x) := by
  have hτ := langerTau_pos_of_gt hx
  have hτρ : langerTau x ∈ Ioo (-ρ) ρ := ⟨by linarith only [hτ, H.hρ], hxρ⟩
  have hy2 := H.hy x hx.le hxρ
  have hqf := qt_factor H (τ := langerTau x)
  have hqp : 0 < dslope Qt 0 (langerTau x) := lt_trans (by positivity) (H.hq _ hτρ).1
  have hqq := q_factor H (τ := langerTau x)
  set τ := langerTau x with hτdef
  set q := dslope Qt 0 τ with hqdef
  set d := dslope (dslope Qt 0) 0 τ with hddef
  have hQp : 0 < Qt τ := by rw [hqf]; positivity
  have hkl : betaTip * c ^ (2 / 3 : ℝ) = kappaComb / lam c := betaTip_mul_rpow hc
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  have hβc : 0 < betaTip * c ^ (2 / 3 : ℝ) := mul_pos betaTip_pos (Real.rpow_pos_of_pos hc _)
  unfold UpperDesign.tipE epsTip Xh
  rw [zpow_neg, zpow_ofNat, hy2, hkl]
  rw [← hqdef, ← hddef]
  have hq0 : (π / (2 * √2)) = q - τ * d := by linarith only [hqq]
  have hq0' : 0 < π / (2 * √2) := by positivity
  rw [hqf]
  have hτne := hτ.ne'
  have hqne := hqp.ne'
  have hκl : kappaComb / lam c ≠ 0 := by positivity
  rw [← hτdef]
  field_simp
  have hπ : π = 2 * √2 * (q - τ * d) := by
    have h2 : (0 : ℝ) < √2 := by positivity
    field_simp at hq0
    linarith only [hq0]
  rw [hπ]
  ring

theorem hasDerivAt_langerTau_pos {x : ℝ} (hx : xiStar < x) :
    HasDerivAt langerTau (deriv langerTau x) x := by
  have : ContDiffAt ℝ 1 langerTau x := ((contDiffOn_langerTau 1).contDiffAt (Ioi_mem_nhds (xiStar_pos.trans hx)))
  exact (this.differentiableAt (by norm_num)).hasDerivAt

/-- `2 y y' = Qt'(τ) τ'` along the slit (`y² = Qt ∘ τ`). -/
theorem jacobian_rel {Qt : ℝ → ℝ} {ρ : ℝ} (H : ChartHyp Qt ρ) {x : ℝ} (hx : xiStar < x) (hxρ : langerTau x < ρ) :
    2 * yOfX x * slitJacobian (yOfX x) = deriv Qt (langerTau x) * deriv langerTau x := by
  have hτ := langerTau_pos_of_gt hx
  have hτρ : langerTau x ∈ Ioo (-ρ) ρ := ⟨by linarith only [hτ, H.hρ], hxρ⟩
  have hJ := hasDerivAt_yOfX_a5 hx
  have h1 : HasDerivAt (fun x => yOfX x ^ 2) (2 * yOfX x * slitJacobian (yOfX x)) x := by
    have := hJ.mul hJ
    convert this using 1
    · funext y; simp [pow_two]
    · ring
  have hQd : DifferentiableAt ℝ Qt (langerTau x) :=
    ((H.hQ.contDiffAt (isOpen_Ioo.mem_nhds hτρ)).differentiableAt (by norm_num))
  have h2 : HasDerivAt (fun x => Qt (langerTau x)) (deriv Qt (langerTau x) * deriv langerTau x) x :=
    hQd.hasDerivAt.comp x (hasDerivAt_langerTau_pos hx)
  have hev : (fun x => yOfX x ^ 2) =ᶠ[𝓝 x] fun x => Qt (langerTau x) := by
    have hc : ContinuousAt langerTau x := (hasDerivAt_langerTau_pos hx).continuousAt
    filter_upwards [Ioi_mem_nhds hx, hc.eventually (gt_mem_nhds hxρ)] with y hy hyρ
    exact H.hy y (le_of_lt hy) hyρ
  exact h1.unique (h2.congr_of_eventuallyEq hev)

theorem rp32_sq {a : ℝ} (ha : 0 < a) : (a ^ 2) ^ (3 / 2 : ℝ) = a ^ 3 := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le, ← Real.rpow_natCast a 3]; norm_num

/-- **`G_geo = Gτ(τ) · U`**: the geometric amplitude in the chart. -/
theorem ggeo_eq (P : CutoffParams) {Qt : ℝ → ℝ} {ρ : ℝ} (H : ChartHyp Qt ρ) {c x : ℝ} (hc : 0 < c)
    (hx : xiStar < x) (hxρ : langerTau x < ρ) :
    Ggeo P c x = Gt Qt (langerTau x) * Udet (delta P c) (yOfX x) := by
  have hτ := langerTau_pos_of_gt hx
  have hτρ : langerTau x ∈ Ioo (-ρ) ρ := ⟨by linarith only [hτ, H.hρ], hxρ⟩
  have hmac := macro_identity P hc hx
  have hjr := jacobian_rel H hx hxρ
  have hy := UpperE1.yOfX_mem hx
  have hy2 := H.hy x hx.le hxρ
  have hqf := qt_factor H (τ := langerTau x)
  have hqp : 0 < dslope Qt 0 (langerTau x) := lt_trans (by positivity) (H.hq _ hτρ).1
  have hsc := scale_const hc
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  have hT' : 0 < deriv langerTau x := deriv_langerTau_pos (xiStar_pos.trans hx)
  have e1 : kappaComb * (langerTau x / lam c) = kappaComb / lam c * langerTau x := by ring
  have e2 : kappaComb * deriv langerTau x / lam c = kappaComb / lam c * deriv langerTau x := by ring
  rw [e1, e2] at hmac
  have hKp : 0 < kappaComb / lam c := by positivity
  unfold Gt
  generalize kappaComb / lam c = K at hmac hKp hsc
  generalize slitBandScale c = S at hmac hsc
  generalize Udet (delta P c) (yOfX x) = U at hmac ⊢
  generalize slitJacobian (yOfX x) = J at hmac hjr
  generalize deriv Qt (langerTau x) = Q' at hjr ⊢
  generalize dslope Qt 0 (langerTau x) = q at hqf hqp ⊢
  generalize Qt (langerTau x) = Qv at hqf hy2 ⊢
  generalize deriv langerTau x = T' at hmac hjr hT'
  generalize yOfX x = y at hmac hjr hy hy2 ⊢
  generalize Ggeo P c x = Gg at hmac ⊢
  generalize langerTau x = τ at hmac hjr hqf hτ
  obtain ⟨sτ, hsτ, hτeq⟩ : ∃ s, 0 < s ∧ τ = s ^ 2 := ⟨√τ, Real.sqrt_pos.2 hτ, (Real.sq_sqrt hτ.le).symm⟩
  obtain ⟨sq, hsq, hqeq⟩ : ∃ s, 0 < s ∧ q = s ^ 2 := ⟨√q, Real.sqrt_pos.2 hqp, (Real.sq_sqrt hqp.le).symm⟩
  obtain ⟨sK, hsK, hKeq⟩ : ∃ s, 0 < s ∧ K = s ^ 2 := ⟨√K, Real.sqrt_pos.2 hKp, (Real.sq_sqrt hKp.le).symm⟩
  have hyv : y = sτ * sq := by
    have h : y ^ 2 = (sτ * sq) ^ 2 := by rw [hy2, hqf, hτeq, hqeq]; ring
    exact (sq_eq_sq₀ hy.1.le (mul_pos hsτ hsq).le).mp h
  subst hτeq hqeq hKeq
  have hq0 : S * π * sK = √(π / (2 * √2)) := by
    have := hsc
    unfold q0 at this
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hsK.le] at this
    exact this
  have hrp : (sK ^ 2 * sτ ^ 2) ^ (3 / 2 : ℝ) = (sK * sτ) ^ 3 := by
    rw [← mul_pow]; exact rp32_sq (mul_pos hsK hsτ)
  rw [hrp] at hmac
  have hπ := Real.pi_pos
  have hden : 2 * π * (sK * sτ) ^ 3 ≠ 0 := by positivity
  rw [div_eq_iff hden] at hmac
  have hJ : J = Q' * T' / (2 * y) := by
    have : 2 * y ≠ 0 := by have := hy.1; positivity
    rw [eq_div_iff this]; linarith only [hjr]
  rw [Real.sqrt_sq hsq.le, ← hq0]
  have hyp := hy.1
  rw [← hy2]
  apply mul_right_cancel₀ (show sK ^ 2 * T' ≠ 0 by positivity)
  rw [hmac, hJ, hyv]
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQIdent.scale_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scale_const

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQIdent.tipE_eq_Xh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipE_eq_Xh

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQIdent.jacobian_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jacobian_rel

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQIdent.ggeo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ggeo_eq

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQIdent
