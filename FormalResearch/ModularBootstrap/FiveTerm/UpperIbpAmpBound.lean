module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpAmpReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpAmpCauchy
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuAmplitude
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Assembly

/-!
# C11 tail: amplitude bound `|∂_u^j Ã| ≤ C e^{-2π|Re u|}` (`j ≤ 2`) on the edge ray

C11 (2), `cts:regI-vdC`, hypothesis (i) of the tail estimate: for the concrete amplitude `A = upperAmp δ F k`
(`Ã(u) = conj A(ū + i/2)`, here at real `u = v`), uniformly in `δ ∈ (0,1/40)`, `k > 0` and in comb remainders `F`
holomorphic on `bandUpper (1/8)` with `|F| ≤ M` on `{|Im b - 1/2| < 1/16}`, and for `v ≥ v₀ > ρ₀ + 2r` (`0 < r ≤ 1/64` the Cauchy radius):
`|Ã^{(j)}(v)| ≤ C r⁻² e^{-2π v}`, packaged as an `OscAmpBound` (`K0, K1, K2, L1, L2 ≤ C r⁻² e^{-2π v₀}`).

**Proved.**  Route: on the outer half strip `U = {|Im b - 1/2| < 1/16, Re b > ρ₀}`, `A` equals the holomorphic function
`upperAmpOut = (1 - (1-δ) ζ_D)^{-1/2} · smoothAmp F k` (`upperAmp_eq` on the edge, where the regulariser is nonsingular),
whose sup bound `W e^{-2π Re b}` follows from `|ampFix| ≲ (1+|Re b|)^{-1/2} e^{-2π|Re b|}` (via `EsmExt` at a fixed `δ`, `ΔΦ`
and `φ_{ξ_*}` bounded on `7/16 < Im b < 9/16`), `|b^{1/2}| ≤ (1+|Re b|)^{1/2}`, `|1 + ε_H| ≤ 1`,
`|e^F| ≤ e^M` and the lower bound `upperIbp_reg_lower` for the regulariser.  The derivatives follow by Cauchy
(`upper_oscAmpBound_of_weight`, `r = 1/64`).  The left half strip is handled by reflection (`upperAmp_edge_oscAmpBound_left`).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip
open FormalResearch.ModularBootstrap.Upper.Hankel

noncomputable section

/-- The holomorphic continuation of the amplitude to the outer half strips: regulariser times the smooth part. -/
noncomputable def upperAmpOut (δ : ℝ) (F : ℂ → ℂ) (k : ℝ) (b : ℂ) : ℂ :=
  (1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ)) * smoothAmp F k b

/-- On the edge `Im b = 1/2` the amplitude is `upperAmpOut`. -/
lemma upperAmp_eq_upperAmpOut {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) (F : ℂ → ℂ) (k : ℝ) (v : ℝ) :
    upperAmp δ F k ((v : ℂ) + Complex.I / 2) = upperAmpOut δ F k ((v : ℂ) + Complex.I / 2) := by
  have hδ4 : δ < 1 / 4 := by linarith
  have hb : ((v : ℂ) + Complex.I / 2) ∈ bandUpper (1 / 16) := by
    change |((v : ℂ) + Complex.I / 2).im - 1 / 2| < 1 / 16
    simp
  have hlt : ((v : ℂ) + Complex.I / 2).im < 1 / 2 + etaDelta δ := by
    have := (etaDelta_mem hδ0 hδ4).1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im, zero_add]
    linarith
  rw [upperAmp_eq hδ0 hδ1 F k hb hlt]
  rfl

/-- `ampFix` is bounded by `Cf (1+|Re b|)^{-1/2} e^{-2π|Re b|}` on the band `|Im b - 1/2| < 1/16`, with `Cf` absolute. -/
lemma ampFix_bound :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ b ∈ bandUpper (1 / 16),
      ‖ampFix b‖ ≤ Cf * ((1 + |b.re|) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π * |b.re|))) := by
  obtain ⟨δ0, C, hδ0, hδ04, _, hC, hbd⟩ := norm_EsmExt_bounds
  set δf : ℝ := δ0 / 2 with hδf
  have hδf0 : 0 < δf := by positivity
  have hδf1 : δf < δ0 := by linarith
  obtain ⟨CΔ, hCΔ, hΔ⟩ := norm_DeltaPhi_le_of_stripEps (δ := δf) hδf0 (by linarith) (ε := 7 / 16)
    (by norm_num) (by norm_num)
  have hKphi := fun (b : ℂ) (hb : b ∈ stripEps (7 / 16)) =>
    norm_phiY_le_of_stripEps (y := xiStar) (by norm_num) (by norm_num) hb
  set K : ℝ := 2 * (-Real.log (Real.sin (π * (7 / 16) / 2))) + π with hK
  refine ⟨C * Real.exp (CΔ + 3 / 2 * K), by positivity, fun b hb => ?_⟩
  have hbs : b ∈ stripEps (7 / 16) := by
    have h := abs_lt.mp (show |b.im - 1 / 2| < 1 / 16 from hb)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hE := (hbd δf hδf0 hδf1 b hb).2
  have hD : ‖DeltaPhi δf b‖ ≤ CΔ := (hΔ b hbs).1
  have hP : ‖phiY xiStar b‖ ≤ K := hKphi b hbs
  rw [ampFix_eq δf b, norm_mul, norm_mul]
  have e1 : ‖Complex.exp (DeltaPhi δf b)‖ ≤ Real.exp CΔ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hD)
  have e2 : ‖Complex.exp (-((3 / 2 : ℂ) * phiY xiStar b))‖ ≤ Real.exp (3 / 2 * K) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_neg, norm_mul]
    have : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by simp
    rw [this]
    nlinarith only [hP]
  have hnn1 := norm_nonneg (EsmExt δf b)
  calc ‖EsmExt δf b‖ * ‖Complex.exp (DeltaPhi δf b)‖ * ‖Complex.exp (-((3 / 2 : ℂ) * phiY xiStar b))‖
      ≤ (C * ((1 + |b.re|) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π * |b.re|)))) * Real.exp CΔ *
          Real.exp (3 / 2 * K) := by gcongr
    _ = C * Real.exp (CΔ + 3 / 2 * K) * ((1 + |b.re|) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π * |b.re|))) := by
        rw [Real.exp_add]; ring

/-- The open outer half strip `{|Im b - 1/2| < 1/16, Re b > ρ₀}`. -/
def outerStripR (ρ₀ : ℝ) : Set ℂ := {b : ℂ | |b.im - 1 / 2| < 1 / 16 ∧ ρ₀ < b.re}

lemma isOpen_outerStripR (ρ₀ : ℝ) : IsOpen (outerStripR ρ₀) :=
  (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_re)

/-- The two outer half strips `{|Im b - 1/2| < 1/16, |Re b| > ρ₀}`. -/
def outerStrip (ρ₀ : ℝ) : Set ℂ := {b : ℂ | |b.im - 1 / 2| < 1 / 16 ∧ ρ₀ < |b.re|}

lemma outerStripR_subset (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) : outerStripR ρ₀ ⊆ outerStrip ρ₀ := by
  intro b ⟨h1, h2⟩
  exact ⟨h1, by rwa [abs_of_pos (lt_trans hρ₀ h2)]⟩

private lemma im_pos_of_band {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 16) : 0 < b.im := by
  have h := abs_lt.mp hb
  linarith [h.1]

/-- Holomorphy of the continued amplitude on the outer half strip. -/
lemma differentiableOn_upperAmpOut {ρ₀ δ : ℝ} (hρ₀ : 0 < ρ₀) (hδ0 : 0 < δ) (hδ40 : δ < 1 / 40)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (bandUpper (1 / 8))) {k : ℝ} (hk : 0 < k) :
    DifferentiableOn ℂ (upperAmpOut δ F k) (outerStrip ρ₀) := by
  obtain ⟨c, hc, hreg⟩ := upperIbp_reg_lower hρ₀
  intro b hb
  obtain ⟨hbim, hbre⟩ := hb
  have hbim0 := im_pos_of_band hbim
  have hb16 : b ∈ bandUpper (1 / 16) := hbim
  have hb8 : b ∈ bandUpper (1 / 8) := by
    change |b.im - 1 / 2| < 1 / 8
    linarith
  have hopen8 : IsOpen (bandUpper (1 / 8)) :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hstrip : b ∈ imStrip := by
    have h := abs_lt.mp hbim
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hζ : DifferentiableAt ℂ zetaD b :=
    differentiableOn_zetaD_imStrip.differentiableAt (isOpen_imStrip.mem_nhds hstrip)
  have hslit : (1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr ((hreg δ hδ0 hδ40 b hb16 hbre.le).1))
  have hreg_d : DifferentiableAt ℂ (fun w : ℂ => (1 - ((1 - δ : ℝ) : ℂ) * zetaD w) ^ (-(1 / 2 : ℂ))) b :=
    (((differentiableAt_const _).sub ((differentiableAt_const _).mul hζ)).cpow (differentiableAt_const _) hslit)
  have h1 : DifferentiableAt ℂ ampFix b :=
    differentiableOn_ampFix.differentiableAt (hopen8.mem_nhds hb8)
  have h2 : DifferentiableAt ℂ F b := hF.differentiableAt (hopen8.mem_nhds hb8)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => w ^ (1 / 2 : ℂ)) b :=
    differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inr hbim0.ne'))
  have h4 : DifferentiableAt ℂ (fun w : ℂ => hankelEps ((k : ℂ) * w)) b := by
    refine (differentiableOn_hankelEps.differentiableAt ?_).comp b (by fun_prop)
    refine (isOpen_lt continuous_const Complex.continuous_im).mem_nhds ?_
    show 0 < ((k : ℂ) * b).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hk hbim0
  unfold upperAmpOut smoothAmp
  exact (hreg_d.mul ((h1.mul h2.cexp).mul h3 |>.mul ((differentiableAt_const _).add h4))).differentiableWithinAt

/-- Sup bound of the continued amplitude on the outer half strip: `‖upperAmpOut b‖ ≤ W e^{-2π Re b}`. -/
lemma norm_upperAmpOut_le {ρ₀ M : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 40 → ∀ (F : ℂ → ℂ) (k : ℝ), 0 < k →
      (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
      ∀ b ∈ outerStrip ρ₀, ‖upperAmpOut δ F k b‖ ≤ W * Real.exp (M) * Real.exp (-(2 * π * |b.re|)) := by
  obtain ⟨c, hc, hreg⟩ := upperIbp_reg_lower hρ₀
  obtain ⟨Cf, hCf, hfix⟩ := ampFix_bound
  refine ⟨c ^ (-(1 : ℝ) / 2) * Cf, by positivity, fun δ hδ0 hδ40 F k hk hFb b hb => ?_⟩
  obtain ⟨hbim, hbre⟩ := hb
  have hbim0 := im_pos_of_band hbim
  have hb16 : b ∈ bandUpper (1 / 16) := hbim
  obtain ⟨_, hwlow⟩ := hreg δ hδ0 hδ40 b hb16 hbre.le
  set w : ℂ := 1 - ((1 - δ : ℝ) : ℂ) * zetaD b with hw
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le hc hwlow
  have e1 : ‖w ^ (-(1 / 2 : ℂ))‖ ≤ c ^ (-(1 : ℝ) / 2) := by
    have : (-(1 / 2 : ℂ)) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow_of_nonpos hc hwlow (by norm_num)
  have e2 : ‖ampFix b‖ ≤ Cf * ((1 + |b.re|) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π * |b.re|))) :=
    hfix b hb16
  have e3 : ‖Complex.exp (F b)‖ ≤ Real.exp M := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hFb b hbim))
  have hb1 : ‖b‖ ≤ 1 + |b.re| := by
    have h1 : ‖b‖ ≤ |b.re| + |b.im| := Complex.norm_le_abs_re_add_abs_im b
    have h2 : |b.im| ≤ 1 := by
      have h := abs_lt.mp hbim
      rw [abs_le]; constructor <;> linarith [h.1, h.2]
    linarith
  have e4 : ‖b ^ (1 / 2 : ℂ)‖ ≤ (1 + |b.re|) ^ (1 / 2 : ℝ) := by
    have hbne : b ≠ 0 := fun h => by rw [h] at hbim0; simp at hbim0
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (norm_nonneg _) hb1 (by norm_num)
  have e5 : ‖1 + hankelEps ((k : ℂ) * b)‖ ≤ 1 := by
    refine norm_one_add_hankelEps_le ?_
    show 0 < ((k : ℂ) * b).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hk hbim0
  have hx : 0 < 1 + |b.re| := by positivity
  have hpow : (1 + |b.re|) ^ (-(1 : ℝ) / 2) * (1 + |b.re|) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hx]; norm_num
  unfold upperAmpOut smoothAmp
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have hnn : 0 ≤ ‖w ^ (-(1 / 2 : ℂ))‖ := norm_nonneg _
  calc ‖w ^ (-(1 / 2 : ℂ))‖ * (‖ampFix b‖ * ‖Complex.exp (F b)‖ * ‖b ^ (1 / 2 : ℂ)‖ * ‖1 + hankelEps ((k : ℂ) * b)‖)
      ≤ c ^ (-(1 : ℝ) / 2) * ((Cf * ((1 + |b.re|) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π * |b.re|)))) *
          Real.exp M * (1 + |b.re|) ^ (1 / 2 : ℝ) * 1) := by gcongr
    _ = c ^ (-(1 : ℝ) / 2) * Cf * Real.exp M * Real.exp (-(2 * π * |b.re|)) *
          ((1 + |b.re|) ^ (-(1 : ℝ) / 2) * (1 + |b.re|) ^ (1 / 2 : ℝ)) := by ring
    _ = c ^ (-(1 : ℝ) / 2) * Cf * Real.exp M * Real.exp (-(2 * π * |b.re|)) := by rw [hpow, mul_one]

lemma isOpen_outerStrip (ρ₀ : ℝ) : IsOpen (outerStrip ρ₀) :=
  (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const).inter
    (isOpen_lt continuous_const (continuous_abs.comp Complex.continuous_re))

/-- The constants of `upper_oscAmpBound_of_weight` at `κ = 2π`, radius `r ≤ 1/64`, `C = W e^M` are bounded by one
`W e^M e^{π/16} r⁻² e^{-2π v₀}`. -/
private lemma osc_consts_le {W M v₀ r K0 K1 K2 L1 L2 : ℝ} (hW : 0 ≤ W) (hr : 0 < r) (hr1 : r ≤ 1 / 64)
    (hK0 : K0 = W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v₀))
    (hK1 : K1 = W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v₀) / r)
    (hK2 : K2 = W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v₀) / r / r)
    (hL1 : L1 = W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v₀) / r / (2 * π))
    (hL2 : L2 = W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v₀) / r / r / (2 * π)) :
    K0 ≤ W * Real.exp M * Real.exp (π / 16) / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
    K1 ≤ W * Real.exp M * Real.exp (π / 16) / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
    K2 ≤ W * Real.exp M * Real.exp (π / 16) / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
    L1 ≤ W * Real.exp M * Real.exp (π / 16) / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
    L2 ≤ W * Real.exp M * Real.exp (π / 16) / r ^ 2 * Real.exp (-(2 * π * v₀)) := by
  have hpi := Real.pi_pos
  have hr1' : r ≤ 1 := hr1.trans (by norm_num)
  set Y : ℝ := W * Real.exp M * Real.exp (π / 16) * Real.exp (-(2 * π * v₀)) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hK0Y : W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v₀) ≤ Y := by
    have e1 : Real.exp (2 * (2 * π) * r) ≤ Real.exp (π / 16) :=
      Real.exp_le_exp.mpr (by nlinarith only [hr1, hpi])
    have e2 : Real.exp (-(2 * π) * v₀) = Real.exp (-(2 * π * v₀)) := by rw [neg_mul]
    rw [e2, hY]
    have : 0 ≤ W * Real.exp M := by positivity
    have h3 : W * Real.exp M * Real.exp (2 * (2 * π) * r) ≤ W * Real.exp M * Real.exp (π / 16) :=
      mul_le_mul_of_nonneg_left e1 this
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  set K : ℝ := W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v₀) with hK
  have hK0nn : 0 ≤ K := by positivity
  have hr2 : r ^ 2 ≤ r := by nlinarith only [hr, hr1']
  have hr2' : r ^ 2 ≤ 1 := by nlinarith only [hr, hr1']
  have hYr : Y ≤ Y / r ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hY0, hr2']
  have hYr1 : Y / r ≤ Y / r ^ 2 := div_le_div_of_nonneg_left hY0 (by positivity) hr2
  have hYr2 : Y / r / r = Y / r ^ 2 := by field_simp
  have hT : W * Real.exp M * Real.exp (π / 16) / r ^ 2 * Real.exp (-(2 * π * v₀)) = Y / r ^ 2 := by
    rw [hY]; ring
  rw [hT]
  have c0 : K ≤ Y / r ^ 2 := hK0Y.trans hYr
  have c1 : K / r ≤ Y / r ^ 2 := (div_le_div_of_nonneg_right hK0Y hr.le).trans hYr1
  have c2 : K / r / r ≤ Y / r ^ 2 := by
    rw [← hYr2]; exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hK0Y hr.le) hr.le
  have h2pi : (1 : ℝ) ≤ 2 * π := by nlinarith only [Real.pi_gt_three]
  refine ⟨hK0 ▸ c0, hK1 ▸ c1, hK2 ▸ c2, ?_, ?_⟩
  · rw [hL1]
    exact (div_le_self (by positivity) h2pi).trans c1
  · rw [hL2]
    exact (div_le_self (by positivity) h2pi).trans c2

private lemma pt_const_le {W M r : ℝ} (hW : 0 ≤ W) (hr : 0 < r) (hr1 : r ≤ 1 / 64) (v : ℝ) :
    W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v) ≤
      W * Real.exp M * Real.exp (π / 16) / r ^ 2 * Real.exp (-(2 * π * v)) := by
  have hpi := Real.pi_pos
  have hr1' : r ≤ 1 := hr1.trans (by norm_num)
  have e1 : Real.exp (2 * (2 * π) * r) ≤ Real.exp (π / 16) :=
    Real.exp_le_exp.mpr (by nlinarith only [hr1, hpi])
  have e2 : Real.exp (-(2 * π) * v) = Real.exp (-(2 * π * v)) := by rw [neg_mul]
  rw [e2]
  have hb : 0 ≤ W * Real.exp M := by positivity
  have h3 : W * Real.exp M * Real.exp (2 * (2 * π) * r) ≤ W * Real.exp M * Real.exp (π / 16) :=
    mul_le_mul_of_nonneg_left e1 hb
  have h4 : W * Real.exp M * Real.exp (π / 16) ≤ W * Real.exp M * Real.exp (π / 16) / r ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ W * Real.exp M * Real.exp (π / 16) := by positivity
    have hr2' : r ^ 2 ≤ 1 := by nlinarith only [hr, hr1']
    nlinarith only [mul_le_mul_of_nonneg_left hr2' this]
  exact mul_le_mul_of_nonneg_right (h3.trans h4) (Real.exp_pos _).le

/-- **C11 tail, hypothesis (i): the amplitude on the real edge ray.**  Class: proved (all inputs are in the repository).
Fix `ρ₀ > 0`, `M ≥ 0`.  There is an absolute `C` such that for all `δ ∈ (0,1/40)`, `k > 0` and `F` holomorphic on
`bandUpper (1/8)` with `‖F‖ ≤ M` on `{|Im b - 1/2| < 1/16}`, every `0 < r ≤ 1/64` and every `v₀ > ρ₀ + 2r`, the real function
`B(v) = conj (upperAmp δ F k (v + i/2))` (`= Ã(v)`) with `B' = conj A'`, `B'' = conj A''` is an `OscAmpBound` on `[v₀, ∞)`
(`HasDerivAt` data of the real-line double IBP) with `K0, K1, K2, L1, L2 ≤ C r⁻² e^{-2π v₀}`.  The constant `C` does not
depend on `δ, k, F, v₀`.  Scope: the right half; `upperAmp_edge_oscAmpBound_left` is the mirror. -/
theorem upperAmp_edge_oscAmpBound {ρ₀ M : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 40 → ∀ (F : ℂ → ℂ) (k : ℝ), 0 < k →
      DifferentiableOn ℂ F (bandUpper (1 / 8)) → (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 64 → ∀ v₀ : ℝ, ρ₀ + 2 * r < v₀ →
        ∃ (B1 B2 : ℝ → ℂ)
          (h : OscAmpBound v₀ (fun v : ℝ => starRingEnd ℂ (upperAmp δ F k ((v : ℂ) + Complex.I / 2))) B1 B2),
          h.K0 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧ h.K1 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
          h.K2 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧ h.L1 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
          h.L2 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
          ∀ v : ℝ, v₀ ≤ v → ‖upperAmp δ F k ((v : ℂ) + Complex.I / 2)‖ ≤ C / r ^ 2 * Real.exp (-(2 * π * v)) := by
  have hpi := Real.pi_pos
  obtain ⟨W, hW, hWb⟩ := norm_upperAmpOut_le (ρ₀ := ρ₀) (M := M) hρ₀
  refine ⟨W * Real.exp M * Real.exp (π / 16), by positivity, ?_⟩
  intro δ hδ0 hδ40 F k hk hFd hFb r hr0 hr1 v₀ hv₀
  have hδ10 : δ < 1 / 10 := by linarith
  have hOpen := isOpen_outerStripR ρ₀
  have hhol := (differentiableOn_upperAmpOut hρ₀ hδ0 hδ40 hFd hk).mono (outerStripR_subset ρ₀ hρ₀)
  have hsub : ∀ v : ℝ, v₀ ≤ v → closedBall ((v : ℂ) + Complex.I / 2) (2 * r) ⊆ outerStripR ρ₀ := by
    intro v hv w hw
    rw [mem_closedBall, Complex.dist_eq] at hw
    have h1 : |(w - ((v : ℂ) + Complex.I / 2)).im| ≤ 2 * r :=
      (Complex.abs_im_le_norm _).trans hw
    have h2 : |(w - ((v : ℂ) + Complex.I / 2)).re| ≤ 2 * r :=
      (Complex.abs_re_le_norm _).trans hw
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im,
      zero_add, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re,
      zero_div, add_zero] at h1 h2
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    refine ⟨?_, ?_⟩
    · change |w.im - 1 / 2| < 1 / 16
      rw [abs_lt]; constructor <;> linarith [h1'.1, h1'.2]
    · linarith [h2'.1]
  have hB : ∀ w ∈ outerStripR ρ₀, ‖upperAmpOut δ F k w‖ ≤ (W * Real.exp M) * Real.exp (-(2 * π) * w.re) := by
    intro w hw
    have := hWb δ hδ0 hδ40 F k hk hFb w (outerStripR_subset ρ₀ hρ₀ hw)
    rw [abs_of_pos (lt_trans hρ₀ hw.2)] at this
    calc _ ≤ W * Real.exp M * Real.exp (-(2 * π * w.re)) := this
      _ = _ := by rw [neg_mul]
  obtain ⟨B1, B2, h, hK0, hK1, hK2, hL1, hL2, -, -, hpt⟩ := upper_oscAmpBound_of_weight hOpen hhol
    (v₀ := v₀) (r := r) (C := W * Real.exp M) (κ := 2 * π) hr0 (by positivity) (by positivity)
    hsub hB
  have hfun : (fun v : ℝ => starRingEnd ℂ (upperAmp δ F k ((v : ℂ) + Complex.I / 2))) =
      (fun v : ℝ => starRingEnd ℂ (upperAmpOut δ F k ((v : ℂ) + Complex.I / 2))) :=
    funext fun v => by rw [upperAmp_eq_upperAmpOut hδ0 hδ10 F k v]
  rw [hfun]
  obtain ⟨c0, c1, c2, c3, c4⟩ := osc_consts_le (M := M) (v₀ := v₀) hW hr0 hr1 hK0 hK1 hK2 hL1 hL2
  refine ⟨B1, B2, h, c0, c1, c2, c3, c4, fun v hv => ?_⟩
  rw [upperAmp_eq_upperAmpOut hδ0 hδ10 F k v]
  exact (hpt v hv).trans (pt_const_le hW hr0 hr1 v)

/-- **C11 tail, hypothesis (i), left mirror.**  Class: proved.  Same hypotheses and constant as
`upperAmp_edge_oscAmpBound`; the function is `t ↦ A(-t + i/2) = conj Ã(-t)` (the left tail `u = -t` after the substitution
and conjugation of `∫_{-∞}^{-u₁} Ã e^{icφ} du`, `φ` odd). -/
theorem upperAmp_edge_oscAmpBound_left {ρ₀ M : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 40 → ∀ (F : ℂ → ℂ) (k : ℝ), 0 < k →
      DifferentiableOn ℂ F (bandUpper (1 / 8)) → (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 64 → ∀ v₀ : ℝ, ρ₀ + 2 * r < v₀ →
        ∃ (B1 B2 : ℝ → ℂ)
          (h : OscAmpBound v₀ (fun t : ℝ => upperAmp δ F k (-(t : ℂ) + Complex.I / 2)) B1 B2),
          h.K0 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧ h.K1 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
          h.K2 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧ h.L1 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
          h.L2 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
          ∀ v : ℝ, v₀ ≤ v → ‖upperAmp δ F k (-(v : ℂ) + Complex.I / 2)‖ ≤ C / r ^ 2 * Real.exp (-(2 * π * v)) := by
  have hpi := Real.pi_pos
  obtain ⟨W, hW, hWb⟩ := norm_upperAmpOut_le (ρ₀ := ρ₀) (M := M) hρ₀
  refine ⟨W * Real.exp M * Real.exp (π / 16), by positivity, ?_⟩
  intro δ hδ0 hδ40 F k hk hFd hFb r hr0 hr1 v₀ hv₀
  have hδ10 : δ < 1 / 10 := by linarith
  have hOpen := isOpen_outerStripR ρ₀
  have hmem : ∀ z ∈ outerStripR ρ₀, -(starRingEnd ℂ z) ∈ outerStrip ρ₀ := by
    intro z ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · change |(-(starRingEnd ℂ z)).im - 1 / 2| < 1 / 16
      simpa using h1
    · simp only [Complex.neg_re, Complex.conj_re, abs_neg]
      rwa [abs_of_pos (lt_trans hρ₀ h2)]
  have hholO := differentiableOn_upperAmpOut hρ₀ hδ0 hδ40 hFd hk
  set G : ℂ → ℂ := fun z => starRingEnd ℂ (upperAmpOut δ F k (-(starRingEnd ℂ z))) with hG
  have hhol : DifferentiableOn ℂ G (outerStripR ρ₀) := by
    intro z hz
    have hd : DifferentiableAt ℂ (fun w : ℂ => upperAmpOut δ F k (-w)) (starRingEnd ℂ z) := by
      have h1 : DifferentiableAt ℂ (upperAmpOut δ F k) (-(starRingEnd ℂ z)) :=
        (hholO.differentiableAt ((isOpen_outerStrip ρ₀).mem_nhds (hmem z hz)))
      exact h1.comp (starRingEnd ℂ z) differentiableAt_id.neg
    exact (differentiableAt_conj_conj hd).differentiableWithinAt
  have hsub : ∀ v : ℝ, v₀ ≤ v → closedBall ((v : ℂ) + Complex.I / 2) (2 * r) ⊆ outerStripR ρ₀ := by
    intro v hv w hw
    rw [mem_closedBall, Complex.dist_eq] at hw
    have h1 : |(w - ((v : ℂ) + Complex.I / 2)).im| ≤ 2 * r :=
      (Complex.abs_im_le_norm _).trans hw
    have h2 : |(w - ((v : ℂ) + Complex.I / 2)).re| ≤ 2 * r :=
      (Complex.abs_re_le_norm _).trans hw
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im,
      zero_add, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re,
      zero_div, add_zero] at h1 h2
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    refine ⟨?_, ?_⟩
    · change |w.im - 1 / 2| < 1 / 16
      rw [abs_lt]; constructor <;> linarith [h1'.1, h1'.2]
    · linarith [h2'.1]
  have hB : ∀ w ∈ outerStripR ρ₀, ‖G w‖ ≤ (W * Real.exp M) * Real.exp (-(2 * π) * w.re) := by
    intro w hw
    have := hWb δ hδ0 hδ40 F k hk hFb _ (hmem w hw)
    have hre : |(-(starRingEnd ℂ w)).re| = w.re := by
      simp only [Complex.neg_re, Complex.conj_re, abs_neg]
      exact abs_of_pos (lt_trans hρ₀ hw.2)
    rw [hre] at this
    calc ‖G w‖ = ‖upperAmpOut δ F k (-(starRingEnd ℂ w))‖ := by simp only [hG, RCLike.norm_conj]
      _ ≤ W * Real.exp M * Real.exp (-(2 * π * w.re)) := this
      _ = _ := by rw [neg_mul]
  obtain ⟨B1, B2, h, hK0, hK1, hK2, hL1, hL2, -, -, hpt⟩ := upper_oscAmpBound_of_weight hOpen hhol
    (v₀ := v₀) (r := r) (C := W * Real.exp M) (κ := 2 * π) hr0 (by positivity) (by positivity)
    hsub hB
  have hfun : (fun v : ℝ => starRingEnd ℂ (G ((v : ℂ) + Complex.I / 2))) =
      (fun t : ℝ => upperAmp δ F k (-(t : ℂ) + Complex.I / 2)) := by
    funext v
    have e : -(starRingEnd ℂ ((v : ℂ) + Complex.I / 2)) = (((-v : ℝ) : ℂ) + Complex.I / 2) := by
      have hc : starRingEnd ℂ (Complex.I / 2) = -Complex.I / 2 := by
        rw [map_div₀, Complex.conj_I, map_ofNat]
      rw [map_add, Complex.conj_ofReal, hc]
      push_cast
      ring
    simp only [hG, Complex.conj_conj, e]
    rw [← upperAmp_eq_upperAmpOut hδ0 hδ10 F k (-v)]
    push_cast; rfl
  rw [← hfun]
  obtain ⟨c0, c1, c2, c3, c4⟩ := osc_consts_le (M := M) (v₀ := v₀) hW hr0 hr1 hK0 hK1 hK2 hL1 hL2
  refine ⟨B1, B2, h, c0, c1, c2, c3, c4, fun v hv => ?_⟩
  have e : ‖upperAmp δ F k (-(v : ℂ) + Complex.I / 2)‖ = ‖G ((v : ℂ) + Complex.I / 2)‖ := by
    have := congrFun hfun v
    rw [← RCLike.norm_conj (G ((v : ℂ) + Complex.I / 2)), show starRingEnd ℂ (G ((v : ℂ) + Complex.I / 2)) =
      upperAmp δ F k (-(v : ℂ) + Complex.I / 2) from this]
  rw [e]
  exact (hpt v hv).trans (pt_const_le hW hr0 hr1 v)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperAmp_edge_oscAmpBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperAmp_edge_oscAmpBound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperAmp_edge_oscAmpBound_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperAmp_edge_oscAmpBound_left

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperAmp_eq_upperAmpOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperAmp_eq_upperAmpOut

end

end FormalResearch.ModularBootstrap.FiveTerm
