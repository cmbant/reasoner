module

public import FormalResearch.ModularBootstrap.Upper.Hankel.EdgeRepresentation
public import FormalResearch.ModularBootstrap.Upper.Hankel.EdgeRepresentationP
public import FormalResearch.ModularBootstrap.Upper.Hankel.HankelOrderPAsym
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates

/-!
# FIVE-U package E9, part 3: the Hankel representation on a lowered edge

`SD_H` with `E_+` lowered to `Im b = η ∈ (0, 1/2]` (TeX, proof of C14, first bullet):
`ĥ(c' x²/3) = (2π c'/3) ∫_ℝ h(v + iη) H_0^{(1)}(k (v+iη)) (v+iη) dv`, `k = 4π c' x/3`, and the bound
`|ĥ| ≤ (2π c'/3) K √(2/π) k^{-1/2} (1 + 2/a) e^{-kη} ∫ e^{-(a/2)|v|}` when `|h(v + iη)| ≤ K e^{-a|v|}`.
Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Nat
open FormalResearch.ModularBootstrap.Upper.Hankel

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE9

/-! ### 1. Order-`p` lowered-edge Hankel representation and decay (`fw:e1.2a`, `ctu:upper-transfer`) -/

/-- Order-`p` edge integrand `h(b) (b / x)^p H_p^{(1)}(k b) b` as a function of `b : ℂ`. -/
noncomputable def edgeIntegrandPLine (p : ℕ) (h : ℂ → ℂ) (k x : ℝ) (b : ℂ) : ℂ :=
  h b * (b / (x : ℂ)) ^ p * hankelOrd p ((k : ℂ) * b) * b

/-- Lowering the order-`p` edge integral from `Im b = 1/2` to `Im b = η ∈ (0, 1/2]` by Cauchy's
theorem (`integral_horizontal_shift`). -/
theorem integral_edgeP_eq_line {h : ℂ → ℂ} {a C : ℝ} (ha : 0 < a) (hh : EdgeHankelHyp h a C)
    (p : ℕ) {k x η : ℝ} (hk : 0 < k) (hx : 0 < x) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∫ v : ℝ, edgeIntegrandPLine p h k x ((v : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) =
      ∫ v : ℝ, edgeIntegrandPLine p h k x ((v : ℂ) + (η : ℂ) * I) := by
  have hC0 : 0 ≤ C := hh.C_nonneg
  have hρ0 : 0 < k * η := mul_pos hk hη0
  have hB0 : 0 ≤ (2 / π) * hankelBoundR p (k * η) := by
    have : 0 ≤ hankelBoundR p (k * η) := integral_nonneg fun _ => by positivity
    positivity
  set M : ℝ := C * (1 / x) ^ p * ((2 / π) * hankelBoundR p (k * η)) *
    (((p + 1) ! : ℝ) * (2 / a) ^ (p + 1) * Real.exp (a / 2)) with hM
  have hcont : ContinuousOn (edgeIntegrandPLine p h k x) {b : ℂ | η ≤ b.im ∧ b.im ≤ 1 / 2} := by
    have h1 : ContinuousOn h {b : ℂ | η ≤ b.im ∧ b.im ≤ 1 / 2} :=
      hh.cont.mono fun b hb => ⟨hη0.le.trans hb.1, hb.2⟩
    have h2 : ContinuousOn (fun b : ℂ => (b / (x : ℂ)) ^ p) {b : ℂ | η ≤ b.im ∧ b.im ≤ 1 / 2} := by
      fun_prop
    have h3 : ContinuousOn (fun b : ℂ => hankelOrd p ((k : ℂ) * b)) {b : ℂ | η ≤ b.im ∧ b.im ≤ 1 / 2} :=
      (differentiableOn_hankelOrd p).continuousOn.comp (by fun_prop) fun b hb => by
        show 0 < ((k : ℂ) * b).im
        rw [Complex.im_ofReal_mul]; exact mul_pos hk (lt_of_lt_of_le hη0 hb.1)
    exact ((h1.mul h2).mul h3).mul continuousOn_id
  have hdiff : DifferentiableOn ℂ (edgeIntegrandPLine p h k x) {b : ℂ | η < b.im ∧ b.im < 1 / 2} := by
    have h1 : DifferentiableOn ℂ h {b : ℂ | η < b.im ∧ b.im < 1 / 2} :=
      hh.holo.mono fun b hb => ⟨hη0.trans hb.1, hb.2⟩
    have h2 : DifferentiableOn ℂ (fun b : ℂ => (b / (x : ℂ)) ^ p) {b : ℂ | η < b.im ∧ b.im < 1 / 2} :=
      (differentiableOn_id.div_const (x : ℂ)).pow p
    have h3 : DifferentiableOn ℂ (fun b : ℂ => hankelOrd p ((k : ℂ) * b)) {b : ℂ | η < b.im ∧ b.im < 1 / 2} :=
      (differentiableOn_hankelOrd p).comp (differentiableOn_id.const_mul (k : ℂ)) fun b hb => by
        show 0 < ((k : ℂ) * b).im
        rw [Complex.im_ofReal_mul]; exact mul_pos hk (hη0.trans hb.1)
    exact ((h1.mul h2).mul h3).mul differentiableOn_id
  have hGint : Integrable (fun v : ℝ => M * Real.exp (-(a / 2) * |v|)) :=
    (integrable_exp_neg_abs (c := a / 2) (by positivity)).const_mul M
  have hG0 : Tendsto (fun v : ℝ => M * Real.exp (-(a / 2) * |v|)) (cocompact ℝ) (𝓝 0) := by
    simpa [mul_zero] using (tendsto_exp_neg_abs (c := a / 2) (by positivity)).const_mul M
  have hbd : ∀ b : ℂ, η ≤ b.im → b.im ≤ 1 / 2 →
      ‖edgeIntegrandPLine p h k x b‖ ≤ M * Real.exp (-(a / 2) * |b.re|) := by
    intro b hb1 hb2
    have hb0 : 0 ≤ b.im := hη0.le.trans hb1
    have h1 : ‖h b‖ ≤ C * Real.exp (-a * |b.re|) := hh.decay b hb0 hb2
    have hnb : ‖b‖ ≤ 1 + |b.re| := by
      have := Complex.norm_le_abs_re_add_abs_im b
      rw [abs_of_nonneg hb0] at this; linarith
    have h2 : ‖(b / (x : ℂ)) ^ p‖ ≤ (1 + |b.re|) ^ p * (1 / x) ^ p := by
      rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, ← mul_pow, one_div,
        ← div_eq_mul_inv]
      gcongr
    have h3 : ‖hankelOrd p ((k : ℂ) * b)‖ ≤ (2 / π) * hankelBoundR p (k * η) := by
      refine norm_hankelOrd_le p hρ0 ?_
      rw [Complex.im_ofReal_mul]; exact mul_le_mul_of_nonneg_left hb1 hk.le
    have h4 := pow_one_add_mul_exp_le (p + 1) ha (abs_nonneg b.re)
    unfold edgeIntegrandPLine
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖h b‖ * ‖(b / (x : ℂ)) ^ p‖ * ‖hankelOrd p ((k : ℂ) * b)‖ * ‖b‖
        ≤ (C * Real.exp (-a * |b.re|)) * ((1 + |b.re|) ^ p * (1 / x) ^ p) *
            ((2 / π) * hankelBoundR p (k * η)) * (1 + |b.re|) := by gcongr
      _ = C * (1 / x) ^ p * ((2 / π) * hankelBoundR p (k * η)) *
            ((1 + |b.re|) ^ (p + 1) * Real.exp (-a * |b.re|)) := by rw [pow_succ]; ring
      _ ≤ C * (1 / x) ^ p * ((2 / π) * hankelBoundR p (k * η)) *
            ((((p + 1) ! : ℝ) * (2 / a) ^ (p + 1) * Real.exp (a / 2)) *
              Real.exp (-(a / 2) * |b.re|)) := by gcongr
      _ = M * Real.exp (-(a / 2) * |b.re|) := by rw [hM]; ring
  exact (integral_horizontal_shift hη1 hcont hdiff hGint hG0 hbd).symm

/-- Order-`p` upper-edge Hankel representation lowered to `Im b = η ∈ (0, 1/2]` (`fw:e1.2a`, `ctu:upper-transfer`). -/
theorem edgeHankelP_lowered {h : ℂ → ℂ} {a C : ℝ} (ha : 0 < a) (hh : EdgeHankelHyp h a C)
    (p : ℕ) {c x η : ℝ} (hc : 0 < c) (hx : 0 < x) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    edgeHankelP p c h (c * x ^ 2 / 3) =
      (2 * π * c / 3 : ℂ) * ∫ v : ℝ,
        edgeIntegrandPLine p h (4 * π * c * x / 3) x ((v : ℂ) + (η : ℂ) * I) := by
  have hk : 0 < 4 * π * c * x / 3 := by positivity
  rw [edge_hankel_representation_P ha hh p hc hx]
  congr 1
  have h1 : edgeIntegralP p c h x =
      ∫ v : ℝ, edgeIntegrandPLine p h (4 * π * c * x / 3) x ((v : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) := by
    unfold edgeIntegralP edgeIntegrandP edgeIntegrandPLine
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    have heq : ((v : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) = (v : ℂ) + I / 2 := by push_cast; ring
    rw [heq]
  rw [h1, integral_edgeP_eq_line ha hh p hk hx hη0 hη1]

/-- **Order-`p` lowered-edge decay bound** (`ctu:upper-transfer`, WP-U1(c)): for every `p : ℕ`, there
exists `C_p > 0` depending only on `p` such that whenever `1/2 ≤ (4π c x / 3) η` (`0 < η ≤ 1/2`)
and `‖h(v + iη)‖ ≤ K e^{-a|v|}`,
`‖edgeHankelP p c h (c x²/3)‖ ≤ C_p (2π c/3) K k^{-1/2} (1/x)^p e^{-k η} ((2/a)^{p+1} e^{a/2} ∫ e^{-(a/2)|v|})`. -/
theorem exists_norm_edgeHankelP_lowered_le (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ {h : ℂ → ℂ} {a C K : ℝ}, 0 < a → EdgeHankelHyp h a C →
      ∀ {c x η : ℝ}, 0 < c → 0 < x → 0 < η → η ≤ 1 / 2 → 1 / 2 ≤ (4 * π * c * x / 3) * η →
        0 ≤ K → (∀ v : ℝ, ‖h ((v : ℂ) + (η : ℂ) * I)‖ ≤ K * Real.exp (-a * |v|)) →
        ‖edgeHankelP p c h (c * x ^ 2 / 3)‖ ≤
          Cp * (2 * π * c / 3) * K * (4 * π * c * x / 3) ^ (-(1 / 2 : ℝ)) * (1 / x) ^ p *
            Real.exp (-((4 * π * c * x / 3) * η)) *
            ((2 / a) ^ (p + 1) * Real.exp (a / 2) * ∫ v : ℝ, Real.exp (-(a / 2) * |v|)) := by
  obtain ⟨CH, hCH0, hH⟩ := exists_norm_hankelOrd_le p
  refine ⟨(CH + 1) * ((p + 1) ! : ℝ), by positivity, fun {h a C K} ha hh {c x η} hc hx hη0 hη1 hkh hK hdec => ?_⟩
  set k : ℝ := 4 * π * c * x / 3 with hkdef
  have hk : 0 < k := by rw [hkdef]; positivity
  rw [edgeHankelP_lowered ha hh p hc hx hη0 hη1, norm_mul]
  have hpre : ‖(2 * π * c / 3 : ℂ)‖ = 2 * π * c / 3 := by
    rw [show (2 * π * c / 3 : ℂ) = ((2 * π * c / 3 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hpre]
  set B : ℝ := (CH + 1) * ((p + 1) ! : ℝ) * K * k ^ (-(1 / 2 : ℝ)) * (1 / x) ^ p *
    Real.exp (-(k * η)) * ((2 / a) ^ (p + 1) * Real.exp (a / 2)) with hB
  have hbd : ∀ v : ℝ, ‖edgeIntegrandPLine p h k x ((v : ℂ) + (η : ℂ) * I)‖ ≤
      B * Real.exp (-(a / 2) * |v|) := by
    intro v
    set b : ℂ := (v : ℂ) + (η : ℂ) * I with hbdef
    have hbim : b.im = η := by simp [hbdef]
    have hbre : b.re = v := by simp [hbdef]
    have hb_ne : b ≠ 0 := by intro h0; rw [h0] at hbim; simp at hbim; linarith
    have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
    have hkb_im : 0 < ((k : ℂ) * b).im := by rw [Complex.im_ofReal_mul, hbim]; exact mul_pos hk hη0
    have hkb_norm : 1 / 2 ≤ ‖(k : ℂ) * b‖ := by
      have him : ((k : ℂ) * b).im ≤ ‖(k : ℂ) * b‖ := Complex.im_le_norm _
      rw [Complex.im_ofReal_mul, hbim] at him
      exact hkh.trans him
    have hHbd := hH ((k : ℂ) * b) hkb_im hkb_norm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le, Complex.im_ofReal_mul, hbim] at hHbd
    have hnb : ‖b‖ ≤ |v| + 1 / 2 := by
      have := Complex.norm_le_abs_re_add_abs_im b
      rw [hbre, hbim, abs_of_pos hη0] at this; linarith
    have hnb1 : ‖b‖ ≤ 1 + |v| := by linarith
    have hsq : ‖b‖ ^ (1 / 2 : ℝ) ≤ 1 + |v| := by
      refine (Real.rpow_le_rpow hbn.le hnb (by norm_num)).trans ?_
      have := rpow_half_le (y := |v| + 1 / 2) (by positivity)
      linarith [abs_nonneg v]
    have hkb' : (k * ‖b‖) ^ (-(1 / 2 : ℝ)) * ‖b‖ = k ^ (-(1 / 2 : ℝ)) * ‖b‖ ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow hk.le hbn.le]
      have : ‖b‖ ^ (1 / 2 : ℝ) = ‖b‖ ^ (-(1 / 2 : ℝ)) * ‖b‖ := by
        rw [← Real.rpow_add_one hbn.ne']; norm_num
      rw [this]; ring
    have hbp : ‖(b / (x : ℂ)) ^ p‖ ≤ (1 + |v|) ^ p * (1 / x) ^ p := by
      rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, ← mul_pow, one_div,
        ← div_eq_mul_inv]
      gcongr
    have hCHle : CH ≤ CH + 1 := by linarith
    have hexp_b := pow_one_add_mul_exp_le (p + 1) ha (abs_nonneg v)
    unfold edgeIntegrandPLine
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖h b‖ * ‖(b / (x : ℂ)) ^ p‖ * ‖hankelOrd p ((k : ℂ) * b)‖ * ‖b‖
        ≤ (K * Real.exp (-a * |v|)) * ((1 + |v|) ^ p * (1 / x) ^ p) *
            ((CH + 1) * (k * ‖b‖) ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * η))) * ‖b‖ := by
          have hH2 : ‖hankelOrd p ((k : ℂ) * b)‖ ≤
              (CH + 1) * (k * ‖b‖) ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * η)) :=
            hHbd.trans (by gcongr)
          have hdec' : ‖h b‖ ≤ K * Real.exp (-a * |v|) := hdec v
          gcongr
      _ = (CH + 1) * K * (1 / x) ^ p * Real.exp (-(k * η)) *
            ((k * ‖b‖) ^ (-(1 / 2 : ℝ)) * ‖b‖) * ((1 + |v|) ^ p * Real.exp (-a * |v|)) := by ring
      _ = (CH + 1) * K * k ^ (-(1 / 2 : ℝ)) * (1 / x) ^ p * Real.exp (-(k * η)) *
            (‖b‖ ^ (1 / 2 : ℝ) * (1 + |v|) ^ p * Real.exp (-a * |v|)) := by rw [hkb']; ring
      _ ≤ (CH + 1) * K * k ^ (-(1 / 2 : ℝ)) * (1 / x) ^ p * Real.exp (-(k * η)) *
            ((1 + |v|) ^ (p + 1) * Real.exp (-a * |v|)) := by
          have hprod : ‖b‖ ^ (1 / 2 : ℝ) * (1 + |v|) ^ p ≤ (1 + |v|) ^ (p + 1) := by
            rw [pow_succ]; nlinarith [hsq, pow_nonneg (by positivity : 0 ≤ 1 + |v|) p]
          gcongr
      _ ≤ (CH + 1) * K * k ^ (-(1 / 2 : ℝ)) * (1 / x) ^ p * Real.exp (-(k * η)) *
            ((((p + 1) ! : ℝ) * (2 / a) ^ (p + 1) * Real.exp (a / 2)) *
              Real.exp (-(a / 2) * |v|)) := by gcongr
      _ = B * Real.exp (-(a / 2) * |v|) := by rw [hB]; ring
  have hint : Integrable fun v : ℝ => B * Real.exp (-(a / 2) * |v|) :=
    (integrable_exp_neg_abs (c := a / 2) (by positivity)).const_mul B
  have hint_le : ‖∫ v : ℝ, edgeIntegrandPLine p h k x ((v : ℂ) + (η : ℂ) * I)‖ ≤
      B * ∫ v : ℝ, Real.exp (-(a / 2) * |v|) := by
    refine (norm_integral_le_of_norm_le hint (Eventually.of_forall hbd)).trans (le_of_eq ?_)
    rw [integral_const_mul]
  calc (2 * π * c / 3) * ‖∫ v : ℝ, edgeIntegrandPLine p h k x ((v : ℂ) + (η : ℂ) * I)‖
      ≤ (2 * π * c / 3) * (B * ∫ v : ℝ, Real.exp (-(a / 2) * |v|)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = _ := by rw [hB]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.edgeHankelP_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeHankelP_lowered

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.exists_norm_edgeHankelP_lowered_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_edgeHankelP_lowered_le

/-! ### 2. Order-zero lowered-edge bound (exact original signatures preserved) -/

/-- `SD_H` on the line `Im b = η`. -/
theorem edgeHankel_lowered {h : ℂ → ℂ} {a C : ℝ} (ha : 0 < a) (hh : EdgeHankelHyp h a C)
    {c x η : ℝ} (hc : 0 < c) (hx : 0 < x) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    edgeHankel c h (c * x ^ 2 / 3) =
      (2 * π * c / 3 : ℂ) * ∫ v : ℝ, h ((v : ℂ) + (η : ℂ) * I) *
        hankel0 (((4 * π * c * x / 3 : ℝ) : ℂ) * ((v : ℂ) + (η : ℂ) * I)) * ((v : ℂ) + (η : ℂ) * I) := by
  have hk : 0 < 4 * π * c * x / 3 := by positivity
  have h1 := edge_hankel_representation ha hh hc hx
  have h2 : ∀ v : ℝ, h ((v : ℂ) + I / 2) *
        hankel0 (((4 * π * c * x / 3 : ℝ) : ℂ) * ((v : ℂ) + I / 2)) * ((v : ℂ) + I / 2) =
      edgeIntegrand h (4 * π * c * x / 3) ((v : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) := by
    intro v
    unfold edgeIntegrand
    have : ((v : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) = (v : ℂ) + I / 2 := by push_cast; ring
    rw [this]
  simp only [h2] at h1
  rw [h1, integral_edge_eq_line ha hh hk hη0 hη1]
  rfl

/-- The pointwise bound of the integrand on `0 < Im b ≤ 1/2` from a decaying bound on `h`, keeping `e^{-k Im b}`. -/
theorem norm_edgeIntegrand_le_decay {h : ℂ → ℂ} {a K k : ℝ} (ha : 0 < a) (hk : 0 < k) (hK : 0 ≤ K)
    {b : ℂ} (hb0 : 0 < b.im) (hb1 : b.im ≤ 1 / 2) (hdec : ‖h b‖ ≤ K * Real.exp (-a * |b.re|)) :
    ‖edgeIntegrand h k b‖ ≤
      K * √(2 / π) * k ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * b.im)) *
        ((1 + 2 / a) * Real.exp (-(a / 2) * |b.re|)) := by
  have hb : b ≠ 0 := by intro h; rw [h] at hb0; simp at hb0
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hkb : (k : ℂ) * b ∈ {z : ℂ | 0 < z.im} := by
    show 0 < ((k : ℂ) * b).im
    rw [Complex.im_ofReal_mul]; positivity
  have hH := norm_hankel0_le (z := (k : ℂ) * b) hkb
  have hn : ‖(k : ℂ) * b‖ = k * ‖b‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
  rw [hn] at hH
  have him : ((k : ℂ) * b).im = k * b.im := Complex.im_ofReal_mul k b
  rw [him] at hH
  unfold edgeIntegrand
  rw [norm_mul, norm_mul]
  have hnb : ‖b‖ ≤ |b.re| + 1 / 2 := by
    have := Complex.norm_le_abs_re_add_abs_im b
    rw [abs_of_pos hb0] at this
    linarith
  have hsq : ‖b‖ ^ (1 / 2 : ℝ) ≤ 1 + |b.re| := by
    refine (Real.rpow_le_rpow hbn.le hnb (by norm_num)).trans ?_
    have := rpow_half_le (y := |b.re| + 1 / 2) (by positivity)
    linarith [abs_nonneg b.re]
  have hkb' : (k * ‖b‖) ^ (-(1 / 2 : ℝ)) * ‖b‖ = k ^ (-(1 / 2 : ℝ)) * ‖b‖ ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow hk.le hbn.le]
    have : ‖b‖ ^ (1 / 2 : ℝ) = ‖b‖ ^ (-(1 / 2 : ℝ)) * ‖b‖ := by
      rw [← Real.rpow_add_one hbn.ne']; norm_num
    rw [this]; ring
  have hk12 : 0 < k ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hk _
  have hs2 : 0 ≤ √(2 / π) := Real.sqrt_nonneg _
  have hex : 0 ≤ Real.exp (-(k * b.im)) := (Real.exp_pos _).le
  calc ‖h b‖ * ‖hankel0 ((k : ℂ) * b)‖ * ‖b‖
      ≤ (K * Real.exp (-a * |b.re|)) * (√(2 / π) * (k * ‖b‖) ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * b.im))) * ‖b‖ := by
        gcongr
    _ = K * √(2 / π) * Real.exp (-(k * b.im)) * Real.exp (-a * |b.re|) *
          ((k * ‖b‖) ^ (-(1 / 2 : ℝ)) * ‖b‖) := by ring
    _ = K * √(2 / π) * k ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * b.im)) *
          (Real.exp (-a * |b.re|) * ‖b‖ ^ (1 / 2 : ℝ)) := by
        rw [hkb']; ring
    _ ≤ K * √(2 / π) * k ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * b.im)) *
          (Real.exp (-a * |b.re|) * (1 + |b.re|)) := by
        gcongr
    _ ≤ K * √(2 / π) * k ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * b.im)) *
          ((1 + 2 / a) * Real.exp (-(a / 2) * |b.re|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact one_add_mul_exp_le ha _ (abs_nonneg _)

/-- **The lowered-edge bound**: if `|h(v + iη)| ≤ K e^{-a|v|}` (`0 < η ≤ 1/2`, `EdgeHankelHyp h a C`), then
`‖ĥ(c' x²/3)‖ ≤ (2π c'/3) K √(2/π) k^{-1/2} (1 + 2/a) e^{-kη} ∫ e^{-(a/2)|v|} dv`. -/
theorem norm_edgeHankel_lowered_le {h : ℂ → ℂ} {a C K : ℝ} (ha : 0 < a) (hh : EdgeHankelHyp h a C)
    {c x η : ℝ} (hc : 0 < c) (hx : 0 < x) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hK : 0 ≤ K)
    (hdec : ∀ v : ℝ, ‖h ((v : ℂ) + (η : ℂ) * I)‖ ≤ K * Real.exp (-a * |v|)) :
    ‖edgeHankel c h (c * x ^ 2 / 3)‖ ≤
      (2 * π * c / 3) * (K * √(2 / π) * (4 * π * c * x / 3) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((4 * π * c * x / 3) * η)) * ((1 + 2 / a) * ∫ v : ℝ, Real.exp (-(a / 2) * |v|))) := by
  have hk : 0 < 4 * π * c * x / 3 := by positivity
  rw [edgeHankel_lowered ha hh hc hx hη0 hη1, norm_mul]
  have hpre : ‖(2 * π * c / 3 : ℂ)‖ = 2 * π * c / 3 := by
    rw [show (2 * π * c / 3 : ℂ) = ((2 * π * c / 3 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hpre]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set B : ℝ := K * √(2 / π) * (4 * π * c * x / 3) ^ (-(1 / 2 : ℝ)) * Real.exp (-((4 * π * c * x / 3) * η)) with hB
  have hbd : ∀ v : ℝ, ‖h ((v : ℂ) + (η : ℂ) * I) * hankel0 (((4 * π * c * x / 3 : ℝ) : ℂ) *
        ((v : ℂ) + (η : ℂ) * I)) * ((v : ℂ) + (η : ℂ) * I)‖ ≤ B * ((1 + 2 / a) * Real.exp (-(a / 2) * |v|)) := by
    intro v
    have := norm_edgeIntegrand_le_decay (h := h) (a := a) (K := K) (k := 4 * π * c * x / 3) ha hk hK
      (b := (v : ℂ) + (η : ℂ) * I) (by simpa using hη0) (by simpa using hη1)
      (by simpa using hdec v)
    simpa [edgeIntegrand, hB] using this
  have hint : Integrable fun v : ℝ => B * ((1 + 2 / a) * Real.exp (-(a / 2) * |v|)) :=
    ((integrable_exp_neg_abs (c := a / 2) (by positivity)).const_mul (1 + 2 / a)).const_mul B
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall hbd)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_const_mul]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.norm_edgeHankel_lowered_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_edgeHankel_lowered_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE9
