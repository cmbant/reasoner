module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Final
public import FormalResearch.ModularBootstrap.Upper.Saddle.EdgePhaseZero
public import FormalResearch.ModularBootstrap.PoissonJensen.HarmonicMajorant
public import FormalResearch.ModularBootstrap.SlitStrip.Majorant

/-!
# FIVE-U package E9, part 2: `Re Φ_0` below the edge

For `0 < h ≤ 1/16` and every `v`: `Re Φ_0(v + i(1/2 - h)) ≤ -(4π/3) h (ξ_* - h)` (`re_Phi0_le`).  Proof: `Re Φ_0 = 0` on `E_+`, the
vertical derivative of `Re Φ_0` is `(4π/3) Re p` (`p = pMap`, `Φ_0' = -(4πi/3) p`), and `Re p(v + iy) ≥ ξ_* - h` for
`1/2 - h ≤ y < 1/2`: `sinh(π p) = -i sinh(π b)` has real part `cosh(πv) sin(πy) ≥ sin(πy)`, while `|Im p| ≤ 1/2`.
Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen
open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.Upper.Comb

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE9

open UpperDesign OuterStrip

lemma sinh_complexArsinh' {w : ℂ} (hw : w ∈ arsinhDomain) :
    Complex.sinh (complexArsinh w) = w := by
  unfold complexArsinh
  set s : ℂ := (w ^ 2 + 1) ^ (1 / 2 : ℂ)
  have hdom : w + s ∈ slitPlane := arsinhDomain_add_sqrt_mem_slitPlane hw
  have hne : w + s ≠ 0 := slitPlane_ne_zero hdom
  have hw0 : w ^ 2 + 1 ≠ 0 := slitPlane_ne_zero hw
  have hs_sq : s ^ 2 = w ^ 2 + 1 := by
    dsimp [s]
    rw [pow_two, Complex.cpow_def_of_ne_zero hw0, ← Complex.exp_add]
    have hadd : Complex.log (w ^ 2 + 1) * (1 / 2 : ℂ) + Complex.log (w ^ 2 + 1) * (1 / 2 : ℂ) =
        Complex.log (w ^ 2 + 1) := by ring
    rw [hadd, Complex.exp_log hw0]
  have hprod : (w + s) * (s - w) = 1 := by linear_combination hs_sq
  have hinv : (w + s)⁻¹ = s - w := inv_eq_of_mul_eq_one_right hprod
  rw [Complex.sinh, Complex.exp_log hne, Complex.exp_neg, Complex.exp_log hne, hinv]
  ring

lemma sinh_pi_pMap' {b : ℂ} (hb : b ∈ slitStrip) :
    Complex.sinh ((π : ℂ) * pMap b) = -Complex.I * Complex.sinh ((π : ℂ) * b) := by
  unfold pMap
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [show (π : ℂ) * ((π : ℂ)⁻¹ * complexArsinh (-Complex.I * Complex.sinh ((π : ℂ) * b))) =
      complexArsinh (-Complex.I * Complex.sinh ((π : ℂ) * b)) by field_simp [hpi]]
  exact sinh_complexArsinh' (mem_arsinhDomain_of_slitStrip hb)

/-- `sinh(π α) cos(π β) = Re(-i sinh(π b))` for `p = α + iβ`. -/
lemma sinh_re_mul_cos_pMap {b : ℂ} (hb : b ∈ slitStrip) :
    Real.sinh (π * (pMap b).re) * Real.cos (π * (pMap b).im) =
      Real.cosh (π * b.re) * Real.sin (π * b.im) := by
  set p := pMap b
  have h := sinh_pi_pMap' hb
  have hpp : (π : ℂ) * p = ((π * p.re : ℝ) : ℂ) + ((π * p.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hre := congrArg Complex.re h
  rw [(neg_I_mul_sinh_pi_re_im b).1] at hre
  rw [← hre, hpp, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

/-- `Re p(v + iy) ≥ ξ_* - h` for `1/2 - h ≤ y < 1/2`, `0 < h ≤ 1/16`. -/
lemma re_pMap_ge {v y h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1 / 16) (hy1 : 1 / 2 - h ≤ y) (hy2 : y < 1 / 2) :
    xiStar - h ≤ (pMap ((v : ℂ) + (y : ℂ) * Complex.I)).re := by
  have hpi := Real.pi_pos
  set b : ℂ := (v : ℂ) + (y : ℂ) * Complex.I with hb
  have hbre : b.re = v := by simp [b]
  have hbim : b.im = y := by simp [b]
  have hy0 : 0 < y := by linarith
  have hbs : b ∈ slitStrip :=
    ⟨show |b.im| < 1 / 2 by rw [hbim, abs_of_pos hy0]; exact hy2,
      fun ⟨h0, _⟩ => by rw [hbim] at h0; exact hy0.ne' h0⟩
  have hid := sinh_re_mul_cos_pMap hbs
  rw [hbre, hbim] at hid
  have hβ : |(pMap b).im| ≤ 1 / 2 := pMap_im_abs_le_half hbs
  have hcos0 : 0 ≤ Real.cos (π * (pMap b).im) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · have := (abs_le.mp hβ).1; nlinarith
    · have := (abs_le.mp hβ).2; nlinarith
  have hcos1 : Real.cos (π * (pMap b).im) ≤ 1 := Real.cos_le_one _
  have hsiny : 0 < Real.sin (π * y) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    nlinarith
  have hcosh : 1 ≤ Real.cosh (π * v) := Real.one_le_cosh _
  have hA : Real.sin (π * y) ≤ Real.cosh (π * v) * Real.sin (π * y) := by nlinarith
  have hApos : 0 < Real.cosh (π * v) * Real.sin (π * y) := by positivity
  -- `sinh(π α) ≥ A`
  have hsinhpos : 0 < Real.sinh (π * (pMap b).re) := by
    by_contra hneg
    push Not at hneg
    have : Real.sinh (π * (pMap b).re) * Real.cos (π * (pMap b).im) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg hcos0
    linarith only [this, hid, hApos]
  have hsinhA : Real.sin (π * y) ≤ Real.sinh (π * (pMap b).re) := by
    have : Real.sinh (π * (pMap b).re) * Real.cos (π * (pMap b).im) ≤ Real.sinh (π * (pMap b).re) :=
      mul_le_of_le_one_right hsinhpos.le hcos1
    linarith only [this, hid, hA]
  -- `sinh(π(ξ_* - h)) ≤ 1 - π h ≤ cos(π h) = sin(π(1/2 - h)) ≤ sin(π y)`
  have hu : π * h ≤ 1 := by nlinarith [Real.pi_lt_four]
  have hsx : Real.sinh (π * (xiStar - h)) ≤ 1 - π * h := by
    have h1 : Real.sinh (π * xiStar) = 1 := sinh_pi_mul_xiStar
    -- mean value: sinh a - sinh (a - u) = u cosh ξ ≥ u
    have hmono : MonotoneOn Real.sinh (Set.univ) := fun _ _ _ _ hxy => Real.sinh_le_sinh.mpr hxy
    have hcosh_ge : ∀ t : ℝ, π * (xiStar - h) ≤ t → 1 ≤ Real.cosh t := fun t _ => Real.one_le_cosh t
    have hle : Real.sinh (π * xiStar) - Real.sinh (π * (xiStar - h)) ≥ π * h := by
      obtain ⟨ζ, hζ, hζd⟩ := exists_deriv_eq_slope Real.sinh
        (show π * (xiStar - h) < π * xiStar by nlinarith)
        Real.continuous_sinh.continuousOn (Real.differentiable_sinh.differentiableOn)
      have hd : deriv Real.sinh ζ = Real.cosh ζ := by
        rw [Real.deriv_sinh]
      rw [hd] at hζd
      have hco : 1 ≤ Real.cosh ζ := Real.one_le_cosh ζ
      have hne : π * xiStar - π * (xiStar - h) = π * h := by ring
      rw [hne] at hζd
      have hph : 0 < π * h := by positivity
      have : Real.cosh ζ * (π * h) = Real.sinh (π * xiStar) - Real.sinh (π * (xiStar - h)) := by
        rw [hζd]; field_simp
      nlinarith [this, hco, hph]
    linarith only [hle, h1]
  have hcosh_h : 1 - π * h ≤ Real.cos (π * h) := by
    have := Real.one_sub_sq_div_two_le_cos (x := π * h)
    nlinarith [this, hu, show 0 < π * h from by positivity]
  have hsin_mono : Real.sin (π * (1 / 2 - h)) ≤ Real.sin (π * y) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith
    · nlinarith
    · nlinarith
  have hcs : Real.sin (π * (1 / 2 - h)) = Real.cos (π * h) := by
    rw [show π * (1 / 2 - h) = π / 2 - π * h by ring, Real.sin_pi_div_two_sub]
  have hfin : Real.sinh (π * (xiStar - h)) ≤ Real.sinh (π * (pMap b).re) := by
    linarith only [hsx, hcosh_h, hsin_mono, hcs, hsinhA]
  have := Real.sinh_le_sinh.mp hfin
  nlinarith


lemma Phi0_eq_edge {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8) : Phi0 b = edgePhi0Blaschke b := by
  unfold Phi0 edgePhi0Blaschke
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy => by
    rw [UpperE2.phiY_eq_phiZeta (xiStar_pos.trans hy) hb]

private lemma band_nhds {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8) :
    {z : ℂ | |z.im - 1 / 2| < 1 / 8} ∈ 𝓝 b :=
  (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const).mem_nhds hb

lemma hasDerivAt_Phi0_lower {b : ℂ} (h1 : 7 / 16 ≤ b.im) (h2 : b.im < 1 / 2) :
    HasDerivAt Phi0 (-Complex.I * ((4 * π / 3 : ℝ) : ℂ) * pMap b) b := by
  have hb : |b.im - 1 / 2| < 1 / 8 := by rw [abs_lt]; constructor <;> linarith
  have hd := hasDerivAt_edgePhi0Blaschke_lower (b := b) (by linarith) h2
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [band_nhds hb] with z hz using Phi0_eq_edge hz

lemma continuousAt_Phi0_edge (v : ℝ) : ContinuousAt Phi0 ((v : ℂ) + Complex.I / 2) := by
  have hb : |((v : ℂ) + Complex.I / 2).im - 1 / 2| < 1 / 8 := by simp
  have hmid : ((v : ℂ) + Complex.I / 2) ∈ combNMid := by
    change |((v : ℂ) + Complex.I / 2).im - 1 / 2| < 17 / 64
    simp
  have hc : ContinuousAt edgePhi0Blaschke ((v : ℂ) + Complex.I / 2) :=
    (edgePhi0Blaschke_differentiableOn.differentiableAt
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
        |>.mem_nhds hmid)).continuousAt
  refine hc.congr ?_
  filter_upwards [band_nhds hb] with z hz using (Phi0_eq_edge hz).symm

/-- **`Re Φ_0` below the edge.** -/
theorem re_Phi0_le {v h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1 / 16) :
    (Phi0 ((v : ℂ) + ((1 / 2 - h : ℝ) : ℂ) * Complex.I)).re ≤ -(4 * π / 3 * h * (xiStar - h)) := by
  have hpi := Real.pi_pos
  set G : ℝ → ℝ := fun y => (Phi0 ((v : ℂ) + (y : ℂ) * Complex.I)).re with hG
  have hline : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (v : ℂ) + (y : ℂ) * Complex.I) Complex.I y := by
    intro y
    simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (v : ℂ)
  have hGd : ∀ y ∈ Ico (1 / 2 - h) (1 / 2 : ℝ),
      HasDerivAt G (4 * π / 3 * (pMap ((v : ℂ) + (y : ℂ) * Complex.I)).re) y := by
    intro y hy
    have hbim : ((v : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    have hd := hasDerivAt_Phi0_lower (b := (v : ℂ) + (y : ℂ) * Complex.I)
      (by rw [hbim]; linarith [hy.1]) (by rw [hbim]; exact hy.2)
    have hc := hd.scomp y (hline y)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hc
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply, smul_eq_mul]
    have : I * (-Complex.I * ((4 * π / 3 : ℝ) : ℂ) * pMap ((v : ℂ) + (y : ℂ) * Complex.I)) =
        (((4 * π / 3 : ℝ) : ℂ) * pMap ((v : ℂ) + (y : ℂ) * Complex.I)) := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-(((4 * π / 3 : ℝ) : ℂ)) * pMap ((v : ℂ) + (y : ℂ) * Complex.I)) * hI
    rw [this, Complex.re_ofReal_mul]
  have hGc : ContinuousOn G (Icc (1 / 2 - h) (1 / 2)) := by
    intro y hy
    rcases eq_or_lt_of_le hy.2 with hy2 | hy2
    · rw [hy2]
      have h1 : ContinuousAt Phi0 ((v : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) := by
        have := continuousAt_Phi0_edge v
        convert this using 2
        push_cast; ring
      have hlc : Continuous fun y : ℝ => (v : ℂ) + (y : ℂ) * Complex.I := by fun_prop
      exact (Complex.continuous_re.continuousAt.comp (h1.comp_of_eq hlc.continuousAt rfl)).continuousWithinAt
    · exact (hGd y ⟨hy.1, hy2⟩).continuousAt.continuousWithinAt
  obtain ⟨ζ, hζ, hζd⟩ := exists_hasDerivAt_eq_slope G (fun y => 4 * π / 3 * (pMap ((v : ℂ) + (y : ℂ) * Complex.I)).re)
    (show (1 / 2 - h : ℝ) < 1 / 2 by linarith) hGc (fun y hy => hGd y ⟨hy.1.le, hy.2⟩)
  have hge := re_pMap_ge (v := v) (y := ζ) (h := h) hh0 hh hζ.1.le hζ.2
  have hG1 : G (1 / 2) = 0 := by
    have := UpperE2.re_Phi0_edge v
    simp only [hG]
    convert this using 3
    push_cast; ring
  have hlow : G (1 / 2 - h) = (Phi0 ((v : ℂ) + ((1 / 2 - h : ℝ) : ℂ) * Complex.I)).re := rfl
  rw [← hlow]
  rw [hG1] at hζd
  have hh1 : (1 / 2 : ℝ) - (1 / 2 - h) = h := by ring
  rw [hh1] at hζd
  have hmul : G (1 / 2 - h) = -(h * (4 * π / 3 * (pMap ((v : ℂ) + (ζ : ℂ) * Complex.I)).re)) := by
    rw [eq_div_iff hh0.ne'] at hζd
    linarith
  rw [hmul]
  have : 4 * π / 3 * (xiStar - h) ≤ 4 * π / 3 * (pMap ((v : ℂ) + (ζ : ℂ) * Complex.I)).re :=
    mul_le_mul_of_nonneg_left hge (by positivity)
  nlinarith [this, hh0]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.re_Phi0_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms re_Phi0_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE9
