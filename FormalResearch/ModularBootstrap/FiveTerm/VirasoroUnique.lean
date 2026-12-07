module

public import FormalResearch.ModularBootstrap.FiveTerm.OuterEndpointI
public import FormalResearch.ModularBootstrap.FiveTerm.OuterPL
public import FormalResearch.ModularBootstrap.FiveTerm.VirasoroDatum

/-!
# Arc modulus `W_edge` and uniqueness of the Virasoro outer function `Gout` (`cts:involution` (1))

`constant_term_slit_strip.tex`, Lemma C3 (`cts:involution` (1)):
* `Wedge`, `gout_edge_modulus`: `|G_outer(e^{-iψ})| = W_edge(y)` for `y ∈ (0, 1)`.
* `gout_unique`: any holomorphic zero-free function `G` on `Ω`, continuous on `closure Ω ∖ {±i, 1}`,
  normalized by `G(0) = 1` and `G(z̄) = conj(G(z))`, having boundary moduli `W_slit` and `W_edge`
  and outer endpoint growth (`log|G| - (1/2)log|1-z| = O(1)` near `1` and `|log|G|| ≤ M(1 + |log|1+z²||)`
  near `±i`), coincides with `Gout` on `Ω`.

Proof of uniqueness: in the strip coordinate `s ∈ (0, 1) × ℝ`, the ratios `G(sTan s)/Gout(sTan s)` and
`Gout(sTan s)/G(sTan s)` have modulus `1` on the boundary away from `s = 1`, are bounded near `s = 1`,
and grow at most single-exponentially in `|Im s|`; damping at `s = 1` by `((1 - s)/(2 - s))^δ` (`δ > 0`)
and applying `OuterStrip.pl_unit_strip` gives modulus `1` identically, hence constancy by
`Complex.eqOn_of_isPreconnected_of_isMaxOn_norm`.

All results are proved unconditionally.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter

namespace FormalResearch.ModularBootstrap.FiveTerm

/-! ### 1. The arc modulus `W_edge` (`cts:Wedge`, `cts:Gmod`) -/

/-- The Virasoro arc modulus `W_edge(y)` (`cts:Wedge`). -/
noncomputable def Wedge (y : ℝ) : ℝ :=
  √(√(vOf y ^ 2 + 1 / 4) / xiStar) *
    ((1 - Real.exp (-(4 * π * xOf y))) / (1 - Real.exp (-(4 * π * xiStar)))) ^ 2 *
    (√y * (1 + y ^ 2) ^ (3 / 2 : ℝ)) /
    (2 * √2 * (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4))

private lemma norm_Kedge_eq {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ‖Kedge y‖ = √(√(vOf y ^ 2 + 1 / 4) / (xOf y * (2 * y / (1 + y ^ 2)))) * y ^ 3 := by
  obtain ⟨hy0, hy1⟩ := hy
  have hx := xOf_pos ⟨hy0, hy1⟩
  have hden : 0 < xOf y * (2 * y / (1 + y ^ 2)) := by positivity
  have hbn : ‖((vOf y : ℝ) : ℂ) + Complex.I / 2‖ = √(vOf y ^ 2 + 1 / 4) := by
    rw [show ((vOf y : ℝ) : ℂ) + Complex.I / 2 =
        ((vOf y : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_add_mul_I]
    congr 2; ring
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  unfold Kedge
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_wPt, one_pow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hy0.le, h12, Complex.norm_cpow_real, norm_div, hbn, Complex.norm_real,
    Real.norm_of_nonneg hden.le, ← Real.sqrt_eq_rpow]

private lemma sqrt_alg_edge_vir {x ξ β y : ℝ} (hx : 0 < x) (hξ : 0 < ξ) (hβ : 0 < β) (hy : 0 < y) :
    √(x / ξ) * √(β / (x * (2 * y / (1 + y ^ 2)))) * y ^ 3 * (1 + y ^ 2) / (2 * y ^ 2) =
      √(β / ξ) * √y * ((1 + y ^ 2) * √(1 + y ^ 2)) / (2 * √2) := by
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  have s1 : √(x / ξ) ^ 2 = x / ξ := Real.sq_sqrt (by positivity)
  have s2 : √(β / (x * (2 * y / (1 + y ^ 2)))) ^ 2 = β / (x * (2 * y / (1 + y ^ 2))) :=
    Real.sq_sqrt (by positivity)
  have s3 : √(β / ξ) ^ 2 = β / ξ := Real.sq_sqrt (by positivity)
  have s4 : √y ^ 2 = y := Real.sq_sqrt hy.le
  have s5 : √(1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt hy2.le
  have s6 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e1 : (√(x / ξ) * √(β / (x * (2 * y / (1 + y ^ 2)))) * y ^ 3 * (1 + y ^ 2) / (2 * y ^ 2)) ^ 2 =
      √(x / ξ) ^ 2 * √(β / (x * (2 * y / (1 + y ^ 2)))) ^ 2 * y ^ 6 * (1 + y ^ 2) ^ 2 / (2 * y ^ 2) ^ 2 := by
    field_simp
  have e2 : (√(β / ξ) * √y * ((1 + y ^ 2) * √(1 + y ^ 2)) / (2 * √2)) ^ 2 =
      √(β / ξ) ^ 2 * √y ^ 2 * ((1 + y ^ 2) ^ 2 * √(1 + y ^ 2) ^ 2) / (2 ^ 2 * √2 ^ 2) := by
    field_simp
  rw [e1, e2, s1, s2, s3, s4, s5, s6]
  field_simp

/-- **`cts:Gmod` (second half)**: `|G_outer(e^{-iψ})| = W_edge(y)` for `y ∈ (0, 1)`. -/
theorem gout_edge_modulus {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ‖Gout (starRingEnd ℂ (wPt y))‖ = Wedge y := by
  obtain ⟨hy0, hy1⟩ := hy
  have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨hy0, hy1⟩
  have hx := xOf_pos hyI
  have hξ := xiStar_pos
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  have hy3 : 0 < 1 - y ^ 2 := by nlinarith only [hy0, hy1]
  have hP : 0 < 1 + 6 * y ^ 2 + y ^ 4 := by positivity
  have hcoup := congrArg norm (gout_coupling hyI)
  rw [norm_mul, norm_mul, norm_mul, gout_modulus hyI, norm_Kedge_eq hyI, norm_wPt, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * y ^ 2 / (1 + y ^ 2))] at hcoup
  have hnorm : ‖Gout (starRingEnd ℂ (wPt y))‖ =
      Wslit y * (√(√(vOf y ^ 2 + 1 / 4) / (xOf y * (2 * y / (1 + y ^ 2)))) * y ^ 3) *
        (1 + y ^ 2) / (2 * y ^ 2) := by
    field_simp at hcoup ⊢
    linarith only [hcoup]
  rw [hnorm]
  unfold Wslit Wedge
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy2, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have key := sqrt_alg_edge_vir hx hξ (Real.sqrt_pos.mpr (by positivity : 0 < vOf y ^ 2 + 1 / 4)) hy0
  set K : ℝ := ((1 - Real.exp (-(4 * π * xOf y))) / (1 - Real.exp (-(4 * π * xiStar)))) ^ 2 /
      ((1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4)) with hK
  have h1 : √(xOf y / xiStar) * ((1 - Real.exp (-(4 * π * xOf y))) /
        (1 - Real.exp (-(4 * π * xiStar)))) ^ 2 / ((1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4)) *
      (√(√(vOf y ^ 2 + 1 / 4) / (xOf y * (2 * y / (1 + y ^ 2)))) * y ^ 3) * (1 + y ^ 2) / (2 * y ^ 2) =
      K * (√(xOf y / xiStar) * √(√(vOf y ^ 2 + 1 / 4) / (xOf y * (2 * y / (1 + y ^ 2)))) *
        y ^ 3 * (1 + y ^ 2) / (2 * y ^ 2)) := by
    rw [hK]; ring
  rw [h1, key, hK]
  field_simp

/-! ### 2. Punctured-boundary Phragmén-Lindelöf on the unit strip -/

private lemma one_sub_div_two_sub_slit {s : ℂ} (hs : s ∈ unitStripCl) (hs1 : s ≠ 1) :
    (1 - s) / (2 - s) ∈ Complex.slitPlane ∧ ‖(1 - s) / (2 - s)‖ ≤ 1 ∧
      ‖(1 - s) / (2 - s)‖ ≤ ‖1 - s‖ := by
  have h2re : 1 ≤ (2 - s).re := by simp; linarith only [hs.2]
  have h2ne : 2 - s ≠ 0 := by intro h; rw [h] at h2re; simp at h2re; linarith
  have h2norm : 1 ≤ ‖2 - s‖ := h2re.trans (Complex.re_le_norm _)
  have hre_pos : 0 < ((1 - s) / (2 - s)).re := by
    rw [Complex.div_re, ← add_div]
    have hnum : (1 - s).re * (2 - s).re + (1 - s).im * (2 - s).im =
        (1 - s.re) * (2 - s.re) + s.im ^ 2 := by simp; ring
    rw [hnum]
    refine div_pos ?_ (Complex.normSq_pos.mpr h2ne)
    by_cases h1 : s.re = 1
    · have him : s.im ≠ 0 := fun him => hs1 (Complex.ext (by simpa using h1) (by simpa using him))
      nlinarith only [sq_pos_of_ne_zero him, h1]
    · have h1' : 0 < 1 - s.re := sub_pos.mpr (lt_of_le_of_ne hs.2 h1)
      have h2' : 0 < 2 - s.re := by linarith only [hs.2]
      nlinarith only [mul_pos h1' h2', sq_nonneg s.im]
  have hle1 : ‖(1 - s) / (2 - s)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr h2ne)]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
      Complex.re_ofNat, Complex.im_ofNat]
    nlinarith only [hs.1, hs.2]
  have hle2 : ‖(1 - s) / (2 - s)‖ ≤ ‖1 - s‖ := by
    rw [norm_div]
    exact div_le_self (norm_nonneg _) h2norm
  exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos), hle1, hle2⟩

/-- Phragmén-Lindelöf on the unit strip with one isolated bounded boundary singularity at `s = 1`. -/
lemma pl_unit_strip_punctured_one {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f unitStrip)
    (hc : ContinuousOn f (unitStripCl \ {1}))
    {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (h1 : ∀ s ∈ unitStripCl \ {1}, ‖s - 1‖ < r → ‖f s‖ ≤ M)
    {a b : ℝ} (ha : 0 ≤ a)
    (hg : ∀ s ∈ unitStrip, 4 ≤ |s.im| → ‖f s‖ ≤ Real.exp (a * |s.im| + b))
    (hl : ∀ t : ℝ, ‖f ((t : ℂ) * Complex.I)‖ ≤ 1)
    (hr_edge : ∀ t : ℝ, t ≠ 0 → ‖f (1 + (t : ℂ) * Complex.I)‖ ≤ 1) :
    ∀ s ∈ unitStrip, ‖f s‖ ≤ 1 := by
  intro s₀ hs₀
  have hstep : ∀ δ : ℝ, 0 < δ → ‖f s₀‖ * ‖(1 - s₀) / (2 - s₀)‖ ^ δ ≤ 1 := by
    intro δ hδ
    let g : ℂ → ℂ := fun s => if s = 1 then 0 else f s * ((1 - s) / (2 - s)) ^ (δ : ℂ)
    have hgd : DifferentiableOn ℂ g unitStrip := by
      have hraw : DifferentiableOn ℂ (fun s => f s * ((1 - s) / (2 - s)) ^ (δ : ℂ)) unitStrip := by
        intro s hs
        have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp [unitStrip] at hs
        have h2ne : 2 - s ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith only [this, hs.2]
        have hq : DifferentiableAt ℂ (fun w : ℂ => (1 - w) / (2 - w)) s :=
          DifferentiableAt.div (by fun_prop) (by fun_prop) h2ne
        have hslit := (one_sub_div_two_sub_slit (unitStrip_subset_cl hs) hs1).1
        exact (hd s hs).mul (hq.cpow_const hslit).differentiableWithinAt
      refine hraw.congr fun s hs => ?_
      have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp [unitStrip] at hs
      simp [g, hs1]
    have hgc : ContinuousOn g unitStripCl := by
      intro s hs
      by_cases hs1 : s = 1
      · subst hs1
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hδr : 0 < (ε / (M + 1)) ^ (δ⁻¹) := Real.rpow_pos_of_pos (by positivity) _
        refine ⟨min r ((ε / (M + 1)) ^ (δ⁻¹)), lt_min hr hδr, fun w hw hwd => ?_⟩
        rw [dist_eq_norm] at hwd ⊢
        simp only [g, ↓reduceIte, sub_zero]
        by_cases hw1 : w = 1
        · simp [hw1, hε]
        · simp only [hw1, ↓reduceIte]
          have hwr : ‖w - 1‖ < r := hwd.trans_le (min_le_left _ _)
          have hwδ : ‖w - 1‖ < (ε / (M + 1)) ^ (δ⁻¹) := hwd.trans_le (min_le_right _ _)
          have hfw : ‖f w‖ ≤ M := h1 w ⟨hw, hw1⟩ hwr
          obtain ⟨-, -, hqle⟩ := one_sub_div_two_sub_slit hw hw1
          have hpow : ‖((1 - w) / (2 - w)) ^ (δ : ℂ)‖ ≤ ‖w - 1‖ ^ δ := by
            rw [Complex.norm_cpow_real, norm_sub_rev w 1]
            exact Real.rpow_le_rpow (norm_nonneg _) hqle hδ.le
          have hpow_lt : ‖w - 1‖ ^ δ < ε / (M + 1) := by
            calc ‖w - 1‖ ^ δ < ((ε / (M + 1)) ^ (δ⁻¹)) ^ δ :=
                  Real.rpow_lt_rpow (norm_nonneg _) hwδ hδ
              _ = ε / (M + 1) := by
                  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hδ.ne', Real.rpow_one]
          rw [norm_mul]
          calc ‖f w‖ * ‖((1 - w) / (2 - w)) ^ (δ : ℂ)‖
              ≤ M * ‖w - 1‖ ^ δ := mul_le_mul hfw hpow (norm_nonneg _) hM
            _ ≤ (M + 1) * ‖w - 1‖ ^ δ := by nlinarith only [Real.rpow_nonneg (norm_nonneg (w - 1)) δ]
            _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hpow_lt (by linarith only [hM])
            _ = ε := by field_simp
      · have hraw_cont : ContinuousWithinAt (fun w => f w * ((1 - w) / (2 - w)) ^ (δ : ℂ))
            (unitStripCl \ {1}) s := by
          have h2ne : 2 - s ≠ 0 := by
            intro h; have := congrArg Complex.re h; simp at this; linarith only [this, hs.2]
          have hq : DifferentiableAt ℂ (fun w : ℂ => (1 - w) / (2 - w)) s :=
            DifferentiableAt.div (by fun_prop) (by fun_prop) h2ne
          have hslit := (one_sub_div_two_sub_slit hs hs1).1
          have hcp : ContinuousAt (fun w : ℂ => ((1 - w) / (2 - w)) ^ (δ : ℂ)) s :=
            (hq.cpow_const hslit).continuousAt
          exact (hc s ⟨hs, hs1⟩).mul hcp.continuousWithinAt
        have hnhds : unitStripCl \ {1} ∈ 𝓝[unitStripCl] s := by
          rw [mem_nhdsWithin]
          refine ⟨{1}ᶜ, isOpen_compl_singleton, hs1, fun w ⟨hw1, hw2⟩ => ⟨hw2, hw1⟩⟩
        have hraw_cl : ContinuousWithinAt (fun w => f w * ((1 - w) / (2 - w)) ^ (δ : ℂ)) unitStripCl s :=
          hraw_cont.mono_of_mem_nhdsWithin hnhds
        refine hraw_cl.congr_of_eventuallyEq ?_ (by simp [g, hs1])
        filter_upwards [hnhds] with w hw
        have hw1 : w ≠ 1 := hw.2
        simp [g, hw1]
    have hbound := OuterStrip.pl_unit_strip hgd hgc ha
      (fun s hs h4 => by
        have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp [unitStrip] at hs
        have hq := (one_sub_div_two_sub_slit (unitStrip_subset_cl hs) hs1).2.1
        simp only [g, hs1, ↓reduceIte, norm_mul, Complex.norm_cpow_real]
        have hpow : ‖(1 - s) / (2 - s)‖ ^ δ ≤ 1 := Real.rpow_le_one (norm_nonneg _) hq hδ.le
        calc ‖f s‖ * ‖(1 - s) / (2 - s)‖ ^ δ ≤ ‖f s‖ * 1 :=
              mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
          _ = ‖f s‖ := mul_one _
          _ ≤ Real.exp (a * |s.im| + b) := hg s hs h4)
      (fun t => by
        have hs : (t : ℂ) * Complex.I ∈ unitStripCl := ⟨by simp, by simp⟩
        have hs1 : (t : ℂ) * Complex.I ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this
        have hq := (one_sub_div_two_sub_slit hs hs1).2.1
        simp only [g, hs1, ↓reduceIte, norm_mul, Complex.norm_cpow_real]
        have hpow : ‖(1 - (t : ℂ) * Complex.I) / (2 - (t : ℂ) * Complex.I)‖ ^ δ ≤ 1 :=
          Real.rpow_le_one (norm_nonneg _) hq hδ.le
        calc ‖f ((t : ℂ) * Complex.I)‖ * ‖(1 - (t : ℂ) * Complex.I) / (2 - (t : ℂ) * Complex.I)‖ ^ δ
            ≤ 1 * 1 := mul_le_mul (hl t) hpow (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one
          _ = 1 := one_mul 1)
      (fun t => by
        by_cases ht : t = 0
        · subst ht; simp [g]
        · have hs : 1 + (t : ℂ) * Complex.I ∈ unitStripCl := ⟨by simp, by simp⟩
          have hs1 : 1 + (t : ℂ) * Complex.I ≠ 1 := by
            intro h; have := congrArg Complex.im h; simp at this; exact ht this
          have hq := (one_sub_div_two_sub_slit hs hs1).2.1
          simp only [g, hs1, ↓reduceIte, norm_mul, Complex.norm_cpow_real]
          have hpow : ‖(1 - (1 + (t : ℂ) * Complex.I)) / (2 - (1 + (t : ℂ) * Complex.I))‖ ^ δ ≤ 1 :=
            Real.rpow_le_one (norm_nonneg _) hq hδ.le
          calc ‖f (1 + (t : ℂ) * Complex.I)‖ *
                ‖(1 - (1 + (t : ℂ) * Complex.I)) / (2 - (1 + (t : ℂ) * Complex.I))‖ ^ δ
              ≤ 1 * 1 := mul_le_mul (hr_edge t ht) hpow (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one
            _ = 1 := one_mul 1)
      s₀ (unitStrip_subset_cl hs₀)
    have hs₀1 : s₀ ≠ 1 := fun h => by rw [h] at hs₀; simp [unitStrip] at hs₀
    simpa [g, hs₀1, norm_mul, Complex.norm_cpow_real] using hbound
  have hs₀1 : s₀ ≠ 1 := fun h => by rw [h] at hs₀; simp [unitStrip] at hs₀
  have hqpos : 0 < ‖(1 - s₀) / (2 - s₀)‖ :=
    norm_pos_iff.mpr (Complex.slitPlane_ne_zero (one_sub_div_two_sub_slit (unitStrip_subset_cl hs₀) hs₀1).1)
  have htend : Tendsto (fun δ : ℝ => ‖f s₀‖ * ‖(1 - s₀) / (2 - s₀)‖ ^ δ) (𝓝[>] (0 : ℝ)) (𝓝 ‖f s₀‖) := by
    have hc' : ContinuousAt (fun δ : ℝ => ‖f s₀‖ * ‖(1 - s₀) / (2 - s₀)‖ ^ δ) 0 :=
      continuousAt_const.mul (continuousAt_const.rpow continuousAt_id (Or.inl hqpos.ne'))
    simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (by filter_upwards [self_mem_nhdsWithin] with δ hδ using hstep δ hδ)

/-! ### 3. Uniqueness of `Gout` (`cts:involution` (1)) -/

private lemma conj_on_closure_of_halfDisc {G : ℂ → ℂ}
    (hcont : ContinuousOn G (closure halfDisc \ singPts))
    (hconj : ∀ z ∈ halfDisc, G (starRingEnd ℂ z) = starRingEnd ℂ (G z))
    {z : ℂ} (hz : z ∈ closure halfDisc \ singPts) :
    G (starRingEnd ℂ z) = starRingEnd ℂ (G z) := by
  have hne : (𝓝[halfDisc] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz.1
  have hz_bar : starRingEnd ℂ z ∈ closure halfDisc \ singPts := by
    refine ⟨?_, ?_⟩
    · have hsub : starRingEnd ℂ '' halfDisc ⊆ halfDisc := by
        rintro _ ⟨w, hw, rfl⟩; exact halfDisc_conj hw
      exact closure_mono hsub (mem_closure_image Complex.continuous_conj.continuousAt hz.1)
    · intro h
      have h1 : z ∈ singPts := by
        simp only [singPts, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
        rcases h with h | h | h
        · right; left; have := congrArg (starRingEnd ℂ) h; simpa using this
        · left; have := congrArg (starRingEnd ℂ) h; simpa using this
        · right; right; have := congrArg (starRingEnd ℂ) h; simpa using this
      exact hz.2 h1
  have hmaps : MapsTo (starRingEnd ℂ) halfDisc (closure halfDisc \ singPts) := fun w hw =>
    ⟨subset_closure (halfDisc_conj hw), not_mem_singPts_of_halfDisc (halfDisc_conj hw)⟩
  have ht1 : Tendsto (fun w => G (starRingEnd ℂ w)) (𝓝[halfDisc] z) (𝓝 (G (starRingEnd ℂ z))) := by
    have h1 := (hcont (starRingEnd ℂ z) hz_bar).tendsto
    have h2 : Tendsto (starRingEnd ℂ) (𝓝[halfDisc] z) (𝓝[closure halfDisc \ singPts] (starRingEnd ℂ z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with w hw using hmaps hw⟩
    exact h1.comp h2
  have ht2 : Tendsto (fun w => starRingEnd ℂ (G w)) (𝓝[halfDisc] z) (𝓝 (starRingEnd ℂ (G z))) :=
    Complex.continuous_conj.continuousAt.tendsto.comp
      ((hcont z hz).tendsto.mono_left (nhdsWithin_mono z fun w hw =>
        ⟨subset_closure hw, not_mem_singPts_of_halfDisc hw⟩))
  exact tendsto_nhds_unique ht1 (ht2.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using (hconj w hw).symm))

private lemma tanh_pos_of_pos' {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

/-- **`cts:involution` (1), uniqueness of `G_outer`**: any holomorphic zero-free function `G` on `Ω`,
continuous on `closure Ω ∖ {±i, 1}`, normalized by `G(0) = 1` and `G(z̄) = conj G(z)`, having boundary
moduli `W_slit` and `W_edge` on `∂Ω ∖ {±i, 1}` and outer endpoint growth (`log|G| - (1/2)log|1-z| = O(1)`
near `1` and `|log|G|| ≤ M(1 + |log|1+z²||)` near `±i`), coincides with `Gout` on `Ω`. -/
theorem gout_unique {G : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ G halfDisc)
    (hcont : ContinuousOn G (closure halfDisc \ singPts))
    (hne : ∀ z ∈ halfDisc, G z ≠ 0)
    (h0 : G 0 = 1)
    (hconj : ∀ z ∈ halfDisc, G (starRingEnd ℂ z) = starRingEnd ℂ (G z))
    (hmod_slit : ∀ y ∈ Ioo (0 : ℝ) 1, ‖G (Complex.I * (y : ℂ))‖ = Wslit y)
    (hmod_edge : ∀ y ∈ Ioo (0 : ℝ) 1, ‖G (starRingEnd ℂ (wPt y))‖ = Wedge y)
    (hnear1 : ∃ M r : ℝ, 0 < r ∧ ∀ z ∈ halfDisc, ‖z - 1‖ < r →
      |Real.log ‖G z‖ - (1 / 2 : ℝ) * Real.log ‖1 - z‖| ≤ M)
    (hnearI : ∃ M r : ℝ, 0 < r ∧ ∀ z ∈ halfDisc,
      (‖z - Complex.I‖ < r ∨ ‖z + Complex.I‖ < r) →
      |Real.log ‖G z‖| ≤ M * (1 + |Real.log ‖1 + z ^ 2‖|)) :
    ∀ z ∈ halfDisc, G z = Gout z := by
  have hsTan_mem : ∀ s ∈ unitStripCl \ ({1} : Set ℂ), sTan s ∈ closure halfDisc \ singPts := by
    intro s ⟨hs, hs1⟩
    refine ⟨sTan_mem_closure hs, fun h => ?_⟩
    simp only [singPts, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h
    · have hne_cos := cos_ne_zero_of_cl hs
      have hsq := one_add_sTan_sq hs
      rw [h, Complex.I_sq] at hsq
      simp only [add_neg_cancel] at hsq
      exact inv_ne_zero (pow_ne_zero 2 hne_cos) hsq.symm
    · have hne_cos := cos_ne_zero_of_cl hs
      have hsq := one_add_sTan_sq hs
      rw [h, neg_sq, Complex.I_sq] at hsq
      simp only [add_neg_cancel] at hsq
      exact inv_ne_zero (pow_ne_zero 2 hne_cos) hsq.symm
    · apply hs1
      rw [← sInv_sTan hs, h, sInv_one]
      exact Set.mem_singleton 1
  have hmod_left : ∀ t : ℝ, ‖G (sTan ((t : ℂ) * Complex.I))‖ = ‖Gout (sTan ((t : ℂ) * Complex.I))‖ := by
    intro t
    rw [sTan_I_mul]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · set y : ℝ := Real.tanh (π * (-t) / 4)
      have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨tanh_pos_of_pos' (by have := Real.pi_pos; nlinarith only [this, ht]),
        by have := tanh_sq_lt_one (π * (-t) / 4); nlinarith only [this]⟩
      have heq : Complex.I * (Real.tanh (π * t / 4) : ℂ) = starRingEnd ℂ (Complex.I * (y : ℂ)) := by
        have hth : Real.tanh (π * t / 4) = -y := by
          dsimp only [y]; rw [← Real.tanh_neg]; congr 1; ring
        rw [hth]; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [heq, conj_on_closure_of_halfDisc hcont hconj (slit_mem_diff hy),
        conj_on_closure_of_halfDisc gout_cont (fun z hz => gout_conj hz) (slit_mem_diff hy),
        Complex.norm_conj, Complex.norm_conj, hmod_slit y hy, gout_modulus hy]
    · simp [h0, gout_zero]
    · set y : ℝ := Real.tanh (π * t / 4)
      have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨tanh_pos_of_pos' (by have := Real.pi_pos; nlinarith only [this, ht]),
        by have := tanh_sq_lt_one (π * t / 4); nlinarith only [this]⟩
      rw [hmod_slit y hy, gout_modulus hy]
  have hmod_right : ∀ t : ℝ, t ≠ 0 →
      ‖G (sTan (1 + (t : ℂ) * Complex.I))‖ = ‖Gout (sTan (1 + (t : ℂ) * Complex.I))‖ := by
    intro t ht
    rw [sTan_one_add]
    rcases lt_or_gt_of_ne ht with htn | htp
    · set y : ℝ := Real.tanh (π * (-t) / 4)
      have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨tanh_pos_of_pos' (by have := Real.pi_pos; nlinarith only [this, htn]),
        by have := tanh_sq_lt_one (π * (-t) / 4); nlinarith only [this]⟩
      have hth : Real.tanh (π * t / 4) = -y := by
        dsimp only [y]; rw [← Real.tanh_neg]; congr 1; ring
      have heq : (1 + Complex.I * (Real.tanh (π * t / 4) : ℂ)) /
          (1 - Complex.I * (Real.tanh (π * t / 4) : ℂ)) = starRingEnd ℂ (wPt y) := by
        rw [hth, conj_wPt]; push_cast; ring
      rw [heq, hmod_edge y hy, gout_edge_modulus hy]
    · set y : ℝ := Real.tanh (π * t / 4)
      have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨tanh_pos_of_pos' (by have := Real.pi_pos; nlinarith only [this, htp]),
        by have := tanh_sq_lt_one (π * t / 4); nlinarith only [this]⟩
      have heq : (1 + Complex.I * (Real.tanh (π * t / 4) : ℂ)) /
          (1 - Complex.I * (Real.tanh (π * t / 4) : ℂ)) = starRingEnd ℂ (starRingEnd ℂ (wPt y)) := by
        rw [Complex.conj_conj, wPt_eq]
      have hwbar : starRingEnd ℂ (wPt y) ∈ closure halfDisc \ singPts := wbar_mem_cont hy.1 hy.2
      rw [heq, conj_on_closure_of_halfDisc hcont hconj hwbar,
        conj_on_closure_of_halfDisc gout_cont (fun z hz => gout_conj hz) hwbar,
        Complex.norm_conj, Complex.norm_conj, hmod_edge y hy, gout_edge_modulus hy]
  have hGne_all : ∀ s ∈ unitStripCl \ ({1} : Set ℂ), G (sTan s) ≠ 0 := by
    intro s hs
    by_cases hre : s.re = 0 ∨ s.re = 1
    · have hGout_ne : Gout (sTan s) ≠ 0 := gout_ne_zero (hsTan_mem s hs)
      rcases hre with h0' | h1'
      · have hs_eq : s = (s.im : ℂ) * Complex.I := Complex.ext (by simpa using h0') (by simp)
        rw [hs_eq] at hGout_ne ⊢
        intro h; have := hmod_left s.im; rw [h, norm_zero] at this
        exact hGout_ne (norm_eq_zero.mp this.symm)
      · have him : s.im ≠ 0 := fun him => hs.2 (Complex.ext (by simpa using h1') (by simpa using him))
        have hs_eq : s = 1 + (s.im : ℂ) * Complex.I := Complex.ext (by simpa using h1') (by simp)
        rw [hs_eq] at hGout_ne ⊢
        intro h; have := hmod_right s.im him; rw [h, norm_zero] at this
        exact hGout_ne (norm_eq_zero.mp this.symm)
    · push Not at hre
      have hopen : s ∈ unitStrip := ⟨lt_of_le_of_ne hs.1.1 (Ne.symm hre.1), lt_of_le_of_ne hs.1.2 hre.2⟩
      exact hne _ (sTan_mem_halfDisc hopen)
  obtain ⟨M1, r1, hr1, h1G⟩ := hnear1
  obtain ⟨M10, r10, hr10, h10⟩ := gout_near_one_log_O1
  obtain ⟨MI, rI, hrI, hIG⟩ := hnearI
  obtain ⟨MI0, rI0, hrI0, hI0⟩ := gout_near_I_log_O1
  have hsTan_c1 : ContinuousAt sTan (1 : ℂ) := by
    have hc : Complex.cos ((π : ℂ) * (1 : ℂ) / 4) ≠ 0 := cos_ne_zero_of_cl ⟨by simp, by simp⟩
    have hd1 : DifferentiableAt ℂ (fun s : ℂ => (π : ℂ) * s / 4) (1 : ℂ) := by fun_prop
    exact ((Complex.differentiableAt_tan.2 hc).comp (1 : ℂ) hd1).continuousAt
  obtain ⟨ρ1, hρ1, hρ1_map⟩ := Metric.continuousAt_iff.mp hsTan_c1 (min r1 r10) (lt_min hr1 hr10)
  have hnear1_ratio : ∀ s ∈ unitStrip, ‖s - 1‖ < ρ1 →
      ‖G (sTan s) / Gout (sTan s)‖ ≤ Real.exp (M1 + M10) ∧
      ‖Gout (sTan s) / G (sTan s)‖ ≤ Real.exp (M1 + M10) := by
    intro s hs hsr
    have hz : sTan s ∈ halfDisc := sTan_mem_halfDisc hs
    have hzd : ‖sTan s - 1‖ < min r1 r10 := by
      have := hρ1_map (by simpa [dist_eq_norm] using hsr)
      rwa [sTan_one, dist_eq_norm] at this
    have hz1 : sTan s ≠ 1 := (halfDisc_ne_special hz).2.2
    have e1 := h1G (sTan s) hz (hzd.trans_le (min_le_left _ _))
    have e2 := h10 (sTan s) (subset_closure hz) hz1 (hzd.trans_le (min_le_right _ _))
    have hGpos : 0 < ‖G (sTan s)‖ := norm_pos_iff.mpr (hne _ hz)
    have h0pos : 0 < ‖Gout (sTan s)‖ :=
      norm_pos_iff.mpr (gout_ne_zero ⟨subset_closure hz, not_mem_singPts_of_halfDisc hz⟩)
    have hdiff_log : |Real.log ‖G (sTan s)‖ - Real.log ‖Gout (sTan s)‖| ≤ M1 + M10 := by
      rw [abs_le] at e1 e2 ⊢
      exact ⟨by linarith only [e1.1, e2.2], by linarith only [e1.2, e2.1]⟩
    rw [abs_le] at hdiff_log
    constructor
    · rw [norm_div, ← Real.exp_log (div_pos hGpos h0pos), Real.log_div hGpos.ne' h0pos.ne']
      exact Real.exp_le_exp.mpr hdiff_log.2
    · rw [norm_div, ← Real.exp_log (div_pos h0pos hGpos), Real.log_div h0pos.ne' hGpos.ne']
      exact Real.exp_le_exp.mpr (by linarith only [hdiff_log.1])
  have hlarge : ∃ T0 : ℝ, 4 ≤ T0 ∧ ∀ s ∈ unitStrip, T0 ≤ |s.im| →
      ‖sTan s - Complex.I‖ < min rI rI0 ∨ ‖sTan s + Complex.I‖ < min rI rI0 := by
    set rmin : ℝ := min rI rI0
    have hrmin : 0 < rmin := lt_min hrI hrI0
    set T0 : ℝ := max 4 ((2 / π) * Real.log (4 / rmin ^ 2) + 1)
    refine ⟨T0, le_max_left _ _, fun s hs hT => ?_⟩
    have hb := norm_one_add_sTan_sq_le (unitStrip_subset_cl hs)
    have h1 : 4 * Real.exp (-(π * |s.im| / 2)) < rmin ^ 2 := by
      have hT1 : (2 / π) * Real.log (4 / rmin ^ 2) < |s.im| := by
        have : (2 / π) * Real.log (4 / rmin ^ 2) + 1 ≤ T0 := le_max_right _ _
        linarith only [this, hT]
      have hpi := Real.pi_pos
      have h2 : Real.log (4 / rmin ^ 2) < π * |s.im| / 2 := by
        have := mul_lt_mul_of_pos_left hT1 (by positivity : 0 < π / 2)
        have heq : π / 2 * ((2 / π) * Real.log (4 / rmin ^ 2)) = Real.log (4 / rmin ^ 2) := by
          field_simp
        linarith only [this, heq]
      have h3 : 4 / rmin ^ 2 < Real.exp (π * |s.im| / 2) := by
        rw [← Real.exp_log (by positivity : 0 < 4 / rmin ^ 2)]
        exact Real.exp_lt_exp.mpr h2
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
      rw [div_lt_iff₀ (sq_pos_of_pos hrmin)] at h3
      linarith only [h3]
    have hprod : ‖sTan s - Complex.I‖ * ‖sTan s + Complex.I‖ < rmin ^ 2 := by
      rw [← norm_one_add_sq_eq]; exact lt_of_le_of_lt hb h1
    by_contra hcon
    push Not at hcon
    nlinarith only [hcon.1, hcon.2, hprod, hrmin]
  obtain ⟨T0, hT04, hT0⟩ := hlarge
  have hgrowth_tail : ∃ a b : ℝ, 0 ≤ a ∧ ∀ s ∈ unitStrip, T0 ≤ |s.im| →
      ‖G (sTan s) / Gout (sTan s)‖ ≤ Real.exp (a * |s.im| + b) ∧
      ‖Gout (sTan s) / G (sTan s)‖ ≤ Real.exp (a * |s.im| + b) := by
    refine ⟨(|MI| + 2) * 3, (|MI| + 2) * 3 + |MI0| + 1, by positivity, fun s hs hT => ?_⟩
    have hz : sTan s ∈ halfDisc := sTan_mem_halfDisc hs
    obtain ⟨hzI, hzI', _⟩ := halfDisc_ne_special hz
    have hnear := hT0 s hs hT
    have h1 := hIG (sTan s) hz (hnear.imp (fun h => h.trans_le (min_le_left _ _))
      (fun h => h.trans_le (min_le_left _ _)))
    have h2 := hI0 (sTan s) (subset_closure hz) hzI hzI'
      (hnear.imp (fun h => h.trans_le (min_le_right _ _)) (fun h => h.trans_le (min_le_right _ _)))
    have hL : 1 + |Real.log ‖1 + (sTan s) ^ 2‖| ≤ 3 * (1 + |s.im|) := by
      have := (one_add_strip_im_equiv_log (subset_closure hz) hzI hzI').1
      rw [sInv_sTan (unitStrip_subset_cl hs)] at this
      linarith only [this]
    have hlogL : |Real.log (1 + |Real.log ‖1 + (sTan s) ^ 2‖|)| ≤ 1 + |Real.log ‖1 + (sTan s) ^ 2‖| := by
      rw [abs_of_nonneg (Real.log_nonneg (by linarith only [abs_nonneg (Real.log ‖1 + (sTan s) ^ 2‖)]))]
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |Real.log ‖1 + (sTan s) ^ 2‖|)
      linarith only [this]
    have hGout_abs : |Real.log ‖Gout (sTan s)‖| ≤ 2 * (1 + |Real.log ‖1 + (sTan s) ^ 2‖|) + |MI0| := by
      rw [abs_le] at h2 hlogL ⊢
      have habsN : 0 ≤ |Real.log ‖1 + (sTan s) ^ 2‖| := abs_nonneg _
      have hN1 : -|Real.log ‖1 + (sTan s) ^ 2‖| ≤ Real.log ‖1 + (sTan s) ^ 2‖ := neg_abs_le _
      have hN2 : Real.log ‖1 + (sTan s) ^ 2‖ ≤ |Real.log ‖1 + (sTan s) ^ 2‖| := le_abs_self _
      constructor <;> linarith only [h2.1, h2.2, hlogL.1, hlogL.2, hN1, hN2, le_abs_self MI0, habsN]
    have hdiff_log : |Real.log ‖G (sTan s)‖ - Real.log ‖Gout (sTan s)‖| ≤
        (|MI| + 2) * (3 * (1 + |s.im|)) + |MI0| := by
      calc |Real.log ‖G (sTan s)‖ - Real.log ‖Gout (sTan s)‖|
          ≤ |Real.log ‖G (sTan s)‖| + |Real.log ‖Gout (sTan s)‖| := abs_sub _ _
        _ ≤ MI * (1 + |Real.log ‖1 + (sTan s) ^ 2‖|) +
            (2 * (1 + |Real.log ‖1 + (sTan s) ^ 2‖|) + |MI0|) := add_le_add h1 hGout_abs
        _ ≤ (|MI| + 2) * (1 + |Real.log ‖1 + (sTan s) ^ 2‖|) + |MI0| := by
            have := mul_le_mul_of_nonneg_right (le_abs_self MI)
              (by positivity : 0 ≤ 1 + |Real.log ‖1 + (sTan s) ^ 2‖|)
            linarith only [this]
        _ ≤ (|MI| + 2) * (3 * (1 + |s.im|)) + |MI0| := by gcongr
    have hGpos : 0 < ‖G (sTan s)‖ := norm_pos_iff.mpr (hne _ hz)
    have h0pos : 0 < ‖Gout (sTan s)‖ :=
      norm_pos_iff.mpr (gout_ne_zero ⟨subset_closure hz, not_mem_singPts_of_halfDisc hz⟩)
    rw [abs_le] at hdiff_log
    constructor
    · rw [norm_div, ← Real.exp_log (div_pos hGpos h0pos), Real.log_div hGpos.ne' h0pos.ne']
      exact Real.exp_le_exp.mpr (by linarith only [hdiff_log.2])
    · rw [norm_div, ← Real.exp_log (div_pos h0pos hGpos), Real.log_div h0pos.ne' hGpos.ne']
      exact Real.exp_le_exp.mpr (by linarith only [hdiff_log.1])
  obtain ⟨a, b, ha, hgt⟩ := hgrowth_tail
  set K : Set ℂ := ({s : ℂ | (0 : ℝ) ≤ s.re} ∩ {s : ℂ | s.re ≤ 1}) ∩
    ({s : ℂ | (4 : ℝ) ≤ |s.im|} ∩ {s : ℂ | |s.im| ≤ T0})
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) (1 + T0)).of_isClosed_subset ?_ (fun s hs => ?_)
    · refine ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const)).inter ?_
      exact (isClosed_le continuous_const (continuous_abs.comp Complex.continuous_im)).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
    · rw [mem_closedBall, dist_zero_right]
      have hre0 : 0 ≤ s.re := hs.1.1
      have hre1 : s.re ≤ 1 := hs.1.2
      have himT : |s.im| ≤ T0 := hs.2.2
      have hre : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith only [hre0], hre1⟩
      have hnorm : ‖s‖ ≤ |s.re| + |s.im| := by
        calc ‖s‖ = ‖(s.re : ℂ) + (s.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
          _ ≤ ‖(s.re : ℂ)‖ + ‖(s.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |s.re| + |s.im| := by simp [Complex.norm_real]
      linarith only [hnorm, hre, himT]
  have hKsub : K ⊆ unitStripCl \ {1} := fun s hs => ⟨hs.1, fun h => by
    have h4 : (4 : ℝ) ≤ |s.im| := hs.2.1
    rw [h] at h4; simp at h4; linarith only [h4]⟩
  have hcF1 : ContinuousOn (fun s => G (sTan s) / Gout (sTan s)) (unitStripCl \ {1}) :=
    (hcont.comp (continuousOn_sTan.mono sdiff_subset) hsTan_mem).div
      (gout_cont.comp (continuousOn_sTan.mono sdiff_subset) hsTan_mem)
      (fun s hs => gout_ne_zero (hsTan_mem s hs))
  have hcF2 : ContinuousOn (fun s => Gout (sTan s) / G (sTan s)) (unitStripCl \ {1}) :=
    (gout_cont.comp (continuousOn_sTan.mono sdiff_subset) hsTan_mem).div
      (hcont.comp (continuousOn_sTan.mono sdiff_subset) hsTan_mem) hGne_all
  obtain ⟨MK1, hMK1⟩ := hKc.exists_bound_of_continuousOn (hcF1.mono hKsub)
  obtain ⟨MK2, hMK2⟩ := hKc.exists_bound_of_continuousOn (hcF2.mono hKsub)
  set B : ℝ := max b (Real.log (max (max MK1 MK2) 1))
  have hnear1_cl : ∀ s ∈ unitStripCl \ ({1} : Set ℂ), ‖s - 1‖ < ρ1 →
      ‖G (sTan s) / Gout (sTan s)‖ ≤ Real.exp (M1 + M10) ∧
      ‖Gout (sTan s) / G (sTan s)‖ ≤ Real.exp (M1 + M10) := by
    intro s hs hsr
    have hne_nhds : (𝓝[unitStrip] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (unitStripCl_subset_closure hs.1)
    have hsub : unitStrip ⊆ unitStripCl \ {1} := fun w hw =>
      ⟨unitStrip_subset_cl hw, fun h => by rw [h] at hw; simp [unitStrip] at hw⟩
    have ht1 : Tendsto (fun w => ‖G (sTan w) / Gout (sTan w)‖) (𝓝[unitStrip] s)
        (𝓝 ‖G (sTan s) / Gout (sTan s)‖) :=
      ((hcF1 s hs).norm.tendsto).mono_left (nhdsWithin_mono s hsub)
    have ht2 : Tendsto (fun w => ‖Gout (sTan w) / G (sTan w)‖) (𝓝[unitStrip] s)
        (𝓝 ‖Gout (sTan s) / G (sTan s)‖) :=
      ((hcF2 s hs).norm.tendsto).mono_left (nhdsWithin_mono s hsub)
    have hev : ∀ᶠ w in 𝓝[unitStrip] s, w ∈ ball (1 : ℂ) ρ1 :=
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (show s ∈ ball (1 : ℂ) ρ1 by simpa [dist_eq_norm] using hsr))
    exact ⟨le_of_tendsto ht1 (by filter_upwards [self_mem_nhdsWithin, hev] with w hw hwr using
        (hnear1_ratio w hw (by simpa [dist_eq_norm] using hwr)).1),
      le_of_tendsto ht2 (by filter_upwards [self_mem_nhdsWithin, hev] with w hw hwr using
        (hnear1_ratio w hw (by simpa [dist_eq_norm] using hwr)).2)⟩
  have hdF1 : DifferentiableOn ℂ (fun s => G (sTan s) / Gout (sTan s)) unitStrip :=
    (hdiff.comp (differentiableOn_sTan.mono unitStrip_subset_cl) (fun _ hs => sTan_mem_halfDisc hs)).div
      (gout_diff.comp (differentiableOn_sTan.mono unitStrip_subset_cl) (fun _ hs => sTan_mem_halfDisc hs))
      (fun _ hs => gout_ne_zero ⟨subset_closure (sTan_mem_halfDisc hs),
        not_mem_singPts_of_halfDisc (sTan_mem_halfDisc hs)⟩)
  have hdF2 : DifferentiableOn ℂ (fun s => Gout (sTan s) / G (sTan s)) unitStrip :=
    (gout_diff.comp (differentiableOn_sTan.mono unitStrip_subset_cl) (fun _ hs => sTan_mem_halfDisc hs)).div
      (hdiff.comp (differentiableOn_sTan.mono unitStrip_subset_cl) (fun _ hs => sTan_mem_halfDisc hs))
      (fun _ hs => hne _ (sTan_mem_halfDisc hs))
  have hle1 : ∀ s ∈ unitStrip, ‖G (sTan s) / Gout (sTan s)‖ ≤ 1 :=
    pl_unit_strip_punctured_one hdF1 hcF1 (Real.exp_pos _).le hρ1 (fun s hs hsr => (hnear1_cl s hs hsr).1)
      (b := B) ha (fun s hs h4 => by
        by_cases hT : T0 ≤ |s.im|
        · exact (hgt s hs hT).1.trans (Real.exp_le_exp.mpr
            (by linarith only [le_max_left b (Real.log (max (max MK1 MK2) 1))]))
        · push Not at hT
          have h1 := hMK1 s ⟨unitStrip_subset_cl hs, h4, hT.le⟩
          have h2 : MK1 ≤ Real.exp (a * |s.im| + B) := by
            have hleB : Real.log (max (max MK1 MK2) 1) ≤ a * |s.im| + B := by
              have : 0 ≤ a * |s.im| := mul_nonneg ha (abs_nonneg _)
              linarith only [this, le_max_right b (Real.log (max (max MK1 MK2) 1))]
            calc MK1 ≤ max (max MK1 MK2) 1 := (le_max_left _ _).trans (le_max_left _ _)
              _ = Real.exp (Real.log (max (max MK1 MK2) 1)) := (Real.exp_log (by positivity)).symm
              _ ≤ Real.exp (a * |s.im| + B) := Real.exp_le_exp.mpr hleB
          exact h1.trans h2)
      (fun t => by
        rw [norm_div, hmod_left t]
        have hpos : 0 < ‖Gout (sTan ((t : ℂ) * Complex.I))‖ :=
          norm_pos_iff.mpr (gout_ne_zero (hsTan_mem _ ⟨⟨by simp, by simp⟩,
            fun h => by have := congrArg Complex.re h; simp at this⟩))
        rw [div_self hpos.ne'])
      (fun t ht => by
        rw [norm_div, hmod_right t ht]
        have hpos : 0 < ‖Gout (sTan (1 + (t : ℂ) * Complex.I))‖ :=
          norm_pos_iff.mpr (gout_ne_zero (hsTan_mem _ ⟨⟨by simp, by simp⟩,
            fun h => by have := congrArg Complex.im h; simp at this; exact ht this⟩))
        rw [div_self hpos.ne'])
  have hle2 : ∀ s ∈ unitStrip, ‖Gout (sTan s) / G (sTan s)‖ ≤ 1 :=
    pl_unit_strip_punctured_one hdF2 hcF2 (Real.exp_pos _).le hρ1 (fun s hs hsr => (hnear1_cl s hs hsr).2)
      (b := B) ha (fun s hs h4 => by
        by_cases hT : T0 ≤ |s.im|
        · exact (hgt s hs hT).2.trans (Real.exp_le_exp.mpr
            (by linarith only [le_max_left b (Real.log (max (max MK1 MK2) 1))]))
        · push Not at hT
          have h1 := hMK2 s ⟨unitStrip_subset_cl hs, h4, hT.le⟩
          have h2 : MK2 ≤ Real.exp (a * |s.im| + B) := by
            have hleB : Real.log (max (max MK1 MK2) 1) ≤ a * |s.im| + B := by
              have : 0 ≤ a * |s.im| := mul_nonneg ha (abs_nonneg _)
              linarith only [this, le_max_right b (Real.log (max (max MK1 MK2) 1))]
            calc MK2 ≤ max (max MK1 MK2) 1 := (le_max_right _ _).trans (le_max_left _ _)
              _ = Real.exp (Real.log (max (max MK1 MK2) 1)) := (Real.exp_log (by positivity)).symm
              _ ≤ Real.exp (a * |s.im| + B) := Real.exp_le_exp.mpr hleB
          exact h1.trans h2)
      (fun t => by
        rw [norm_div, hmod_left t]
        have hpos : 0 < ‖Gout (sTan ((t : ℂ) * Complex.I))‖ :=
          norm_pos_iff.mpr (gout_ne_zero (hsTan_mem _ ⟨⟨by simp, by simp⟩,
            fun h => by have := congrArg Complex.re h; simp at this⟩))
        rw [div_self hpos.ne'])
      (fun t ht => by
        rw [norm_div, hmod_right t ht]
        have hpos : 0 < ‖Gout (sTan (1 + (t : ℂ) * Complex.I))‖ :=
          norm_pos_iff.mpr (gout_ne_zero (hsTan_mem _ ⟨⟨by simp, by simp⟩,
            fun h => by have := congrArg Complex.im h; simp at this; exact ht this⟩))
        rw [div_self hpos.ne'])
  have hnorm_eq_one : ∀ s ∈ unitStrip, ‖G (sTan s) / Gout (sTan s)‖ = 1 := by
    intro s hs
    have h1 := hle1 s hs
    have h2 := hle2 s hs
    rw [norm_div] at h1 h2 ⊢
    have hGpos : 0 < ‖G (sTan s)‖ := norm_pos_iff.mpr (hne _ (sTan_mem_halfDisc hs))
    have h0pos : 0 < ‖Gout (sTan s)‖ :=
      norm_pos_iff.mpr (gout_ne_zero ⟨subset_closure (sTan_mem_halfDisc hs),
        not_mem_singPts_of_halfDisc (sTan_mem_halfDisc hs)⟩)
    rw [div_le_one h0pos] at h1
    rw [div_le_one hGpos] at h2
    rw [le_antisymm h1 h2, div_self h0pos.ne']
  have hc0 : (1 / 2 : ℂ) ∈ unitStrip := ⟨by simp, by simp; norm_num⟩
  have hmax : IsMaxOn (norm ∘ fun s => G (sTan s) / Gout (sTan s)) unitStrip (1 / 2 : ℂ) := by
    intro s hs; simp only [Function.comp, mem_ofPred_eq]; rw [hnorm_eq_one s hs, hnorm_eq_one _ hc0]
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm OuterStrip.convex_unitStrip.isPreconnected
    isOpen_unitStrip hdF1 hc0 hmax
  have h0_mem : (0 : ℂ) ∈ unitStripCl \ ({1} : Set ℂ) := ⟨⟨by simp, by simp⟩, by norm_num⟩
  have hne_0 : (𝓝[unitStrip] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (unitStripCl_subset_closure h0_mem.1)
  have ht0 : Tendsto (fun s => G (sTan s) / Gout (sTan s)) (𝓝[unitStrip] (0 : ℂ)) (𝓝 (G (sTan 0) / Gout (sTan 0))) :=
    ((hcF1 0 h0_mem).tendsto).mono_left (nhdsWithin_mono 0 fun w hw =>
      ⟨unitStrip_subset_cl hw, fun h => by rw [h] at hw; simp [unitStrip] at hw⟩)
  have htc : Tendsto (fun _ : ℂ => G (sTan (1 / 2 : ℂ)) / Gout (sTan (1 / 2 : ℂ))) (𝓝[unitStrip] (0 : ℂ))
      (𝓝 (G (sTan (1 / 2 : ℂ)) / Gout (sTan (1 / 2 : ℂ)))) := tendsto_const_nhds
  have hval : G (sTan (1 / 2 : ℂ)) / Gout (sTan (1 / 2 : ℂ)) = 1 := by
    have h1 := tendsto_nhds_unique (ht0.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using hconst hs)) htc
    rw [sTan_zero, h0, gout_zero, div_one] at h1
    exact h1.symm
  intro z hz
  have hs : sInv z ∈ unitStrip := sInv_mem_strip hz
  have h1 := hconst hs
  simp only [Function.const_apply] at h1
  rw [hval, sTan_sInv (halfDisc_ne_pm_I hz).1 (halfDisc_ne_pm_I hz).2] at h1
  have h0ne : Gout z ≠ 0 := gout_ne_zero ⟨subset_closure hz, not_mem_singPts_of_halfDisc hz⟩
  exact (div_eq_one_iff_eq h0ne).mp h1

end FormalResearch.ModularBootstrap.FiveTerm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gout_edge_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.gout_edge_modulus

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gout_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.gout_unique
