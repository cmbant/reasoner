module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZSlitPJ

/-!
# SPIN-Z Part L (L3b): the boundary Poisson expansion `eq:L30`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, `eq:L30` (Section "A common
tip-average estimate", before Lemma L.3a).

For an integrable edge excess `E` and a slit excess `S` with `|S(v)| ≤ B₁ v²` on `0 < v ≤ v₀` and
`∫₀¹ |S| / v² < ∞` (so `B_S = B₁ + ∫₀¹ |S| / v²`), the folded Poisson integrals at `ζ` (`Re ζ > 0`)
satisfy, uniformly up to the slit as `ζ → 0` (`2 |ζ| ≤ v₀`),
`P[E] + P[S] = (2/π) Re ζ (∫₀¹ E + ∫₀¹ S / v²) + O(|ζ|³ ‖E‖₁ + |ζ|² B_S)`
with explicit constants (`tip_poisson_expansion`).  The proof is the paper's: the folded edge kernel
differs from `(2/π) Re ζ` by `O(|ζ|³)`; on the slit, `v ≤ 2|ζ|` uses mass `≤ 1` and
`|S| ≤ B₁ v²`, and for `v > 2|ζ|` the folded kernel differs from `(2/π) Re ζ / v²` by
`O(|ζ|³ / v⁴)`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen

lemma two_div_pi_le : (2 : ℝ) / π ≤ 2 / 3 := by
  rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]
  nlinarith [Real.pi_gt_three]

/-- The folded edge kernel differs from `(2/π) Re ζ` by at most `‖ζ‖³` for `‖ζ‖ ≤ 1/2`. -/
lemma foldedEdgeKernel_sub_le {ζ : ℂ} (hζ : 0 < ζ.re) (hn : ‖ζ‖ ≤ 1 / 2) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) : |foldedEdgeKernel ζ s - 2 / π * ζ.re| ≤ ‖ζ‖ ^ 3 := by
  rw [foldedEdgeKernel_eq_re hζ hs0.ne']
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hden : (3 : ℝ) / 4 ≤ ‖1 + ζ ^ 2 * (s : ℂ) ^ 2‖ := by
    have h1 : ‖ζ ^ 2 * (s : ℂ) ^ 2‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      have h2 : ‖ζ‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg ζ]
      calc ‖ζ‖ ^ 2 * s ^ 2 ≤ ‖ζ‖ ^ 2 * 1 := by gcongr
        _ ≤ 1 / 4 := by linarith
    have h3 := norm_sub_norm_le (1 : ℂ) (-(ζ ^ 2 * (s : ℂ) ^ 2))
    rw [sub_neg_eq_add, norm_neg, norm_one] at h3
    linarith
  have hne : (1 + ζ ^ 2 * (s : ℂ) ^ 2) ≠ 0 := by
    intro h; rw [h, norm_zero] at hden; norm_num at hden
  have hid : ζ / (1 + ζ ^ 2 * (s : ℂ) ^ 2) - ζ =
      -(ζ ^ 3 * (s : ℂ) ^ 2) / (1 + ζ ^ 2 * (s : ℂ) ^ 2) := by
    field_simp; ring
  have hre : 2 / π * (ζ / (1 + ζ ^ 2 * (s : ℂ) ^ 2)).re - 2 / π * ζ.re =
      2 / π * (ζ / (1 + ζ ^ 2 * (s : ℂ) ^ 2) - ζ).re := by
    rw [Complex.sub_re]; ring
  rw [hre, hid, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
  have hb : |(-(ζ ^ 3 * (s : ℂ) ^ 2) / (1 + ζ ^ 2 * (s : ℂ) ^ 2)).re| ≤ 4 / 3 * ‖ζ‖ ^ 3 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, norm_neg, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hs0.le, div_le_iff₀ (by linarith)]
    have h0 : 0 ≤ ‖ζ‖ ^ 3 := by positivity
    calc ‖ζ‖ ^ 3 * s ^ 2 ≤ ‖ζ‖ ^ 3 * 1 := by gcongr
      _ ≤ ‖ζ‖ ^ 3 * (4 / 3 * ‖1 + ζ ^ 2 * (s : ℂ) ^ 2‖) := by gcongr; linarith
      _ = 4 / 3 * ‖ζ‖ ^ 3 * ‖1 + ζ ^ 2 * (s : ℂ) ^ 2‖ := by ring
  have h2 := two_div_pi_le
  have h0 : 0 ≤ ‖ζ‖ ^ 3 := by positivity
  calc 2 / π * |(-(ζ ^ 3 * (s : ℂ) ^ 2) / (1 + ζ ^ 2 * (s : ℂ) ^ 2)).re|
      ≤ 2 / 3 * (4 / 3 * ‖ζ‖ ^ 3) := by
        apply mul_le_mul h2 hb (abs_nonneg _) (by norm_num)
    _ ≤ ‖ζ‖ ^ 3 := by nlinarith

/-- Away from the tip the folded slit kernel is `(2/π) Re ζ / v²` up to `‖ζ‖³ / v⁴` for
`2 ‖ζ‖ ≤ v`. -/
lemma foldedSlitKernel_sub_le {ζ : ℂ} (hζ : 0 < ζ.re) {v : ℝ} (hv0 : 0 < v) (hv : 2 * ‖ζ‖ ≤ v) :
    |foldedSlitKernel ζ v - 2 / π * ζ.re / v ^ 2| ≤ ‖ζ‖ ^ 3 / v ^ 4 := by
  rw [foldedSlitKernel_eq_re hζ v]
  have hv2 : 0 < v ^ 2 := by positivity
  have hden : (3 : ℝ) / 4 * v ^ 2 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ := by
    have h1 : ‖ζ ^ 2‖ ≤ v ^ 2 / 4 := by
      rw [norm_pow]
      have : ‖ζ‖ ≤ v / 2 := by linarith
      nlinarith [norm_nonneg ζ]
    have h3 := norm_sub_norm_le ((v : ℂ) ^ 2) (-(ζ ^ 2))
    rw [sub_neg_eq_add, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv0.le,
      add_comm] at h3
    linarith
  have hne : ζ ^ 2 + (v : ℂ) ^ 2 ≠ 0 := by
    intro h; rw [h, norm_zero] at hden; nlinarith
  have hvC0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv0.ne'
  have hvC : (v : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hv2.ne'
  have hid : ζ / (ζ ^ 2 + (v : ℂ) ^ 2) - ζ / (v : ℂ) ^ 2 =
      -(ζ ^ 3) / ((v : ℂ) ^ 2 * (ζ ^ 2 + (v : ℂ) ^ 2)) := by
    field_simp; ring
  have hre : 2 / π * (ζ / (ζ ^ 2 + (v : ℂ) ^ 2)).re - 2 / π * ζ.re / v ^ 2 =
      2 / π * (ζ / (ζ ^ 2 + (v : ℂ) ^ 2) - ζ / (v : ℂ) ^ 2).re := by
    have : (ζ / (v : ℂ) ^ 2).re = ζ.re / v ^ 2 := by
      have h' : ((v : ℂ) ^ 2) = ((v ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h', Complex.div_ofReal_re]
    rw [Complex.sub_re, this]; ring
  rw [hre, hid, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
  have hb : |(-(ζ ^ 3) / ((v : ℂ) ^ 2 * (ζ ^ 2 + (v : ℂ) ^ 2))).re| ≤ 4 / 3 * (‖ζ‖ ^ 3 / v ^ 4) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, norm_neg, norm_pow, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hv0.le]
    have hpos : 0 < v ^ 2 * ‖ζ ^ 2 + (v : ℂ) ^ 2‖ := by
      have : 0 < ‖ζ ^ 2 + (v : ℂ) ^ 2‖ := by nlinarith
      positivity
    rw [div_le_iff₀ hpos]
    have h0 : 0 ≤ ‖ζ‖ ^ 3 := by positivity
    have h4 : v ^ 4 = v ^ 2 * v ^ 2 := by ring
    have hq : 4 / 3 * (‖ζ‖ ^ 3 / v ^ 4) * (v ^ 2 * ‖ζ ^ 2 + (v : ℂ) ^ 2‖) =
        4 / 3 * ‖ζ‖ ^ 3 * ‖ζ ^ 2 + (v : ℂ) ^ 2‖ / v ^ 2 := by
      rw [h4]; field_simp
    rw [hq, le_div_iff₀ hv2]
    nlinarith
  have h2 := two_div_pi_le
  have h0 : 0 ≤ ‖ζ‖ ^ 3 / v ^ 4 := by positivity
  calc 2 / π * |(-(ζ ^ 3) / ((v : ℂ) ^ 2 * (ζ ^ 2 + (v : ℂ) ^ 2))).re|
      ≤ 2 / 3 * (4 / 3 * (‖ζ‖ ^ 3 / v ^ 4)) := by
        apply mul_le_mul h2 hb (abs_nonneg _) (by norm_num)
    _ ≤ ‖ζ‖ ^ 3 / v ^ 4 := by nlinarith

lemma integrableOn_mul_bdd {f g : ℝ → ℝ} {C : ℝ} (hf : IntegrableOn f (Ioo 0 1))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1)))
    (hC : ∀ x ∈ Ioo (0 : ℝ) 1, |g x| ≤ C) : IntegrableOn (fun x => f x * g x) (Ioo 0 1) := by
  refine Integrable.mono' (hf.norm.mul_const C) (hf.aestronglyMeasurable.mul hg) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun x hx => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg _)

/-- Edge part of `eq:L30`. -/
lemma tip_poisson_edge {E : ℝ → ℝ} (hE : IntegrableOn E (Ioo 0 1)) {ζ : ℂ} (hζ : 0 < ζ.re)
    (hn : ‖ζ‖ ≤ 1 / 2) :
    |(∫ s in Ioo (0 : ℝ) 1, E s * foldedEdgeKernel ζ s) - 2 / π * ζ.re * ∫ s in Ioo (0 : ℝ) 1, E s|
      ≤ ‖ζ‖ ^ 3 * ∫ s in Ioo (0 : ℝ) 1, |E s| := by
  set c := 2 / π * ζ.re with hc
  have hmeas : AEStronglyMeasurable (foldedEdgeKernel ζ) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (continuousOn_foldedEdgeKernel hζ).aestronglyMeasurable measurableSet_Ioo
  have hbd : ∀ x ∈ Ioo (0 : ℝ) 1, |foldedEdgeKernel ζ x - c| ≤ ‖ζ‖ ^ 3 := fun x hx =>
    foldedEdgeKernel_sub_le hζ hn hx.1 hx.2
  have hint1 : IntegrableOn (fun s => E s * (foldedEdgeKernel ζ s - c)) (Ioo 0 1) :=
    integrableOn_mul_bdd hE (hmeas.sub aestronglyMeasurable_const) hbd
  have hint2 : IntegrableOn (fun s => c * E s) (Ioo 0 1) := hE.const_mul c
  have heq : (∫ s in Ioo (0 : ℝ) 1, E s * foldedEdgeKernel ζ s) - c * ∫ s in Ioo (0 : ℝ) 1, E s =
      ∫ s in Ioo (0 : ℝ) 1, E s * (foldedEdgeKernel ζ s - c) := by
    rw [← integral_const_mul, ← integral_sub]
    · refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      ring
    · have := hint1.add hint2
      refine this.congr_fun (fun s _ => ?_) measurableSet_Ioo
      simp only [Pi.add_apply]; ring
    · exact hint2
  rw [heq]
  have h := norm_integral_le_of_norm_le (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (f := fun s => E s * (foldedEdgeKernel ζ s - c)) (g := fun s => ‖ζ‖ ^ 3 * |E s|)
    (hE.abs.const_mul _) ?_
  · rw [Real.norm_eq_abs, integral_const_mul] at h
    exact h
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun x hx => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd x hx) (abs_nonneg _)

/-- `∫_{(0,1) ∩ (-∞,T]} k ≤ 1` for the folded slit kernel. -/
lemma setIntegral_foldedSlitKernel_le_one {ζ : ℂ} (hζ : 0 < ζ.re) (T : ℝ) :
    ∫ v in Ioo (0 : ℝ) 1 ∩ Iic T, foldedSlitKernel ζ v ≤ 1 := by
  obtain ⟨hk, _, _⟩ := slitHarmonicMass_add_edge hζ
  calc ∫ v in Ioo (0 : ℝ) 1 ∩ Iic T, foldedSlitKernel ζ v
      ≤ ∫ v in Ioo (0 : ℝ) 1, foldedSlitKernel ζ v :=
        setIntegral_mono_set hk (Eventually.of_forall fun v => foldedSlitKernel_nonneg hζ.le v)
          (Eventually.of_forall inter_subset_left)
    _ = slitHarmonicMass ζ := rfl
    _ ≤ 1 := (slitHarmonicMass_lt_one hζ).le

lemma integral_inv_sq_Ioo_le {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) :
    ∫ v in Ioo T 1, ((v : ℝ) ^ 2)⁻¹ ≤ T⁻¹ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT1]
  have h : ∫ v in T..1, ((v : ℝ) ^ 2)⁻¹ = T⁻¹ - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ => -v⁻¹)]
    · simp; ring
    · intro v hv
      rw [uIcc_of_le hT1] at hv
      exact (hasDerivAt_inv (by linarith [hv.1])).neg.congr_deriv (by simp)
    · refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.inv₀ (by fun_prop) fun v hv => ?_
      rw [uIcc_of_le hT1] at hv
      have : 0 < v := lt_of_lt_of_le hT hv.1
      positivity
  rw [h]; linarith

/-- Slit part of `eq:L30`. -/
lemma tip_poisson_slit {v0 B1 : ℝ} (hv0 : 0 < v0) (hv01 : v0 ≤ 1) (hB1 : 0 ≤ B1) {S : ℝ → ℝ}
    (hS : IntegrableOn (fun v => S v / v ^ 2) (Ioo 0 1))
    (hSB : ∀ v ∈ Ioc (0 : ℝ) v0, |S v| ≤ B1 * v ^ 2) {ζ : ℂ} (hζ : 0 < ζ.re)
    (hn : 2 * ‖ζ‖ ≤ v0) :
    |(∫ v in Ioo (0 : ℝ) 1, S v * foldedSlitKernel ζ v) -
        2 / π * ζ.re * ∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2| ≤
      6 * B1 * ‖ζ‖ ^ 2 + ‖ζ‖ ^ 3 / v0 ^ 2 * ∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2 := by
  set q := ‖ζ‖ with hq
  have hq0 : 0 < q := by
    have : ζ ≠ 0 := fun h => by rw [h] at hζ; simp at hζ
    exact norm_pos_iff.2 this
  set T := 2 * q with hT
  have hTpos : 0 < T := by positivity
  have hTv0 : T ≤ v0 := hn
  set c := 2 / π * ζ.re with hc
  have hcpos : 0 < c := by positivity
  have hcle : c ≤ 2 / 3 * q := by
    have h1 : ζ.re ≤ q := Complex.re_le_norm ζ
    calc c = 2 / π * ζ.re := rfl
      _ ≤ 2 / 3 * q := mul_le_mul two_div_pi_le h1 hζ.le (by norm_num)
  -- integrability
  have hSint : IntegrableOn S (Ioo 0 1) := by
    have h1 : AEStronglyMeasurable S (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have h2 : AEStronglyMeasurable (fun v : ℝ => S v / v ^ 2 * v ^ 2)
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        hS.aestronglyMeasurable.mul (by fun_prop : Measurable fun v : ℝ => v ^ 2).aestronglyMeasurable
      refine h2.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have : v ≠ 0 := hv.1.ne'
      field_simp
    refine Integrable.mono' hS.norm h1 ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun v hv => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by have := hv.1; positivity : (0:ℝ) < v ^ 2)]
    rw [le_div_iff₀ (by have := hv.1; positivity)]
    have : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
    nlinarith [abs_nonneg (S v)]
  have hSabs : IntegrableOn (fun v => |S v| / v ^ 2) (Ioo 0 1) := by
    have h0 : IntegrableOn (fun v => |S v / v ^ 2|) (Ioo 0 1) := hS.abs
    refine IntegrableOn.congr_fun h0 (fun v hv => ?_) measurableSet_Ioo
    have : 0 < v ^ 2 := by have := hv.1; positivity
    rw [abs_div, abs_of_pos this]
  have hk : IntegrableOn (foldedSlitKernel ζ) (Ioo 0 1) := (slitHarmonicMass_add_edge hζ).1
  have hSk : IntegrableOn (fun v => S v * foldedSlitKernel ζ v) (Ioo 0 1) := by
    refine integrableOn_mul_bdd hSint (continuous_foldedSlitKernel hζ).aestronglyMeasurable
      (C := 2 / (π * ζ.re)) fun v _ => ?_
    rw [abs_of_nonneg (foldedSlitKernel_nonneg hζ.le v)]
    exact foldedSlitKernel_le hζ v
  have hSc : IntegrableOn (fun v => S v * (c / v ^ 2)) (Ioo 0 1) := by
    refine IntegrableOn.congr_fun (hS.const_mul c) (fun v _ => ?_) measurableSet_Ioo
    ring
  have hD : IntegrableOn (fun v => S v * (foldedSlitKernel ζ v - c / v ^ 2)) (Ioo 0 1) := by
    refine IntegrableOn.congr_fun (hSk.sub hSc) (fun v _ => ?_) measurableSet_Ioo
    simp only [Pi.sub_apply]; ring
  have heq : (∫ v in Ioo (0 : ℝ) 1, S v * foldedSlitKernel ζ v) -
      c * ∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2 =
      ∫ v in Ioo (0 : ℝ) 1, S v * (foldedSlitKernel ζ v - c / v ^ 2) := by
    rw [← integral_const_mul, ← integral_sub hSk (hS.const_mul c)]
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
    ring
  rw [heq]
  refine (abs_integral_le_integral_abs).trans ?_
  have hnormD : IntegrableOn (fun v => |S v * (foldedSlitKernel ζ v - c / v ^ 2)|) (Ioo 0 1) := hD.abs
  rw [← integral_inter_add_sdiff (measurableSet_Iic (a := T)) hnormD]
  -- near part
  have hnear : ∫ v in Ioo (0 : ℝ) 1 ∩ Iic T, |S v * (foldedSlitKernel ζ v - c / v ^ 2)| ≤
      B1 * T ^ 2 + B1 * c * T := by
    have hmeasn : MeasurableSet (Ioo (0 : ℝ) 1 ∩ Iic T) := measurableSet_Ioo.inter measurableSet_Iic
    have hbk : IntegrableOn (fun v => B1 * T ^ 2 * foldedSlitKernel ζ v + B1 * c) (Ioo 0 1 ∩ Iic T) :=
      ((hk.mono_set inter_subset_left).const_mul _).add (integrableOn_const (by
        refine ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_left)) (by simp))))
    calc _ ≤ ∫ v in Ioo (0 : ℝ) 1 ∩ Iic T, (B1 * T ^ 2 * foldedSlitKernel ζ v + B1 * c) := by
          refine setIntegral_mono_on (hnormD.mono_set inter_subset_left) hbk hmeasn fun v hv => ?_
          obtain ⟨⟨hv1, hv2⟩, hv3⟩ := hv
          have hvT : v ≤ T := hv3
          have hv2' : 0 < v ^ 2 := by positivity
          have hSv : |S v| ≤ B1 * v ^ 2 := hSB v ⟨hv1, hvT.trans hTv0⟩
          have hk0 := foldedSlitKernel_nonneg hζ.le v
          have hcv : 0 ≤ c / v ^ 2 := by positivity
          rw [abs_mul]
          have h1 : |foldedSlitKernel ζ v - c / v ^ 2| ≤ foldedSlitKernel ζ v + c / v ^ 2 := by
            rw [abs_le]; constructor <;> linarith
          have h3 : |S v| * (c / v ^ 2) ≤ B1 * c := by
            calc |S v| * (c / v ^ 2) ≤ B1 * v ^ 2 * (c / v ^ 2) := by gcongr
              _ = B1 * c := by field_simp
          have h4 : |S v| * foldedSlitKernel ζ v ≤ B1 * T ^ 2 * foldedSlitKernel ζ v := by
            have : v ^ 2 ≤ T ^ 2 := by nlinarith
            have : |S v| ≤ B1 * T ^ 2 := hSv.trans (by gcongr)
            exact mul_le_mul_of_nonneg_right this hk0
          calc |S v| * |foldedSlitKernel ζ v - c / v ^ 2|
              ≤ |S v| * (foldedSlitKernel ζ v + c / v ^ 2) := by gcongr
            _ = |S v| * foldedSlitKernel ζ v + |S v| * (c / v ^ 2) := by ring
            _ ≤ _ := by linarith
      _ = B1 * T ^ 2 * (∫ v in Ioo (0 : ℝ) 1 ∩ Iic T, foldedSlitKernel ζ v) +
            B1 * c * (volume (Ioo (0 : ℝ) 1 ∩ Iic T)).toReal := by
          rw [integral_add ((hk.mono_set inter_subset_left).const_mul _) (integrableOn_const (by
            refine ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_left)) (by simp)))),
            integral_const_mul, setIntegral_const, smul_eq_mul]
          simp only [Measure.real]; ring
      _ ≤ B1 * T ^ 2 * 1 + B1 * c * T := by
          have h1 := setIntegral_foldedSlitKernel_le_one hζ T
          have h2 : (volume (Ioo (0 : ℝ) 1 ∩ Iic T)).toReal ≤ T := by
            have hsub : Ioo (0 : ℝ) 1 ∩ Iic T ⊆ Ioc 0 T := fun v hv => ⟨hv.1.1, hv.2⟩
            calc _ ≤ (volume (Ioc (0 : ℝ) T)).toReal :=
                  ENNReal.toReal_mono (by simp) (measure_mono hsub)
              _ = T := by rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
          have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ B1 * T ^ 2)
          have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ B1 * c)
          linarith
      _ = _ := by ring
  -- far part
  have hfar : ∫ v in Ioo (0 : ℝ) 1 \ Iic T, |S v * (foldedSlitKernel ζ v - c / v ^ 2)| ≤
      q ^ 3 * B1 * T⁻¹ + q ^ 3 / v0 ^ 2 * ∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2 := by
    have hset : Ioo (0 : ℝ) 1 \ Iic T = Ioo T 1 := by
      ext v; simp only [Set.mem_sdiff, mem_Ioo, mem_Iic, not_le]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
    rw [hset]
    have hTI : T < 1 ∨ T = 1 := by rcases lt_or_eq_of_le (hTv0.trans hv01) with h | h <;> simp [h]
    have hsubS : IntegrableOn (fun v => |S v| / v ^ 2) (Ioo T 1) :=
      IntegrableOn.mono_set hSabs (Ioo_subset_Ioo hTpos.le le_rfl)
    have hinvint : IntegrableOn (fun v : ℝ => ((v ^ 2)⁻¹)) (Ioo T 1) := by
      rw [← integrableOn_Icc_iff_integrableOn_Ioo]
      refine ContinuousOn.integrableOn_Icc (ContinuousOn.inv₀ (by fun_prop) fun v hv => ?_)
      have : 0 < v := lt_of_lt_of_le hTpos hv.1
      positivity
    have hbg : IntegrableOn (fun v : ℝ => q ^ 3 * B1 * ((v ^ 2)⁻¹) + q ^ 3 / v0 ^ 2 * (|S v| / v ^ 2))
        (Ioo T 1) := (hinvint.const_mul _).add (hsubS.const_mul _)
    calc ∫ v in Ioo T 1, |S v * (foldedSlitKernel ζ v - c / v ^ 2)|
        ≤ ∫ v in Ioo T 1, (q ^ 3 * B1 * ((v ^ 2)⁻¹) + q ^ 3 / v0 ^ 2 * (|S v| / v ^ 2)) := by
          refine setIntegral_mono_on (hnormD.mono_set ?_) hbg measurableSet_Ioo fun v hv => ?_
          · exact fun v hv => ⟨by linarith [hv.1], hv.2⟩
          · have hv0' : 0 < v := by linarith [hv.1]
            have hv2' : 0 < v ^ 2 := by positivity
            have hk := foldedSlitKernel_sub_le hζ hv0' (by linarith [hv.1])
            rw [abs_mul]
            have h5 : |S v| * (q ^ 3 / v ^ 4) ≤
                q ^ 3 * B1 * ((v ^ 2)⁻¹) + q ^ 3 / v0 ^ 2 * (|S v| / v ^ 2) := by
              have e : |S v| * (q ^ 3 / v ^ 4) = q ^ 3 * (|S v| / v ^ 2) * ((v ^ 2)⁻¹) := by
                field_simp
              rw [e]
              by_cases hvv : v ≤ v0
              · have : |S v| / v ^ 2 ≤ B1 := by
                  rw [div_le_iff₀ hv2']; exact hSB v ⟨hv0', hvv⟩
                have h6 : q ^ 3 * (|S v| / v ^ 2) * ((v ^ 2)⁻¹) ≤ q ^ 3 * B1 * ((v ^ 2)⁻¹) := by gcongr
                have : 0 ≤ q ^ 3 / v0 ^ 2 * (|S v| / v ^ 2) := by positivity
                linarith
              · have hvv' : v0 < v := not_le.1 hvv
                have : ((v ^ 2)⁻¹) ≤ (v0 ^ 2)⁻¹ := by
                  apply inv_anti₀ (by positivity); nlinarith
                have h6 : q ^ 3 * (|S v| / v ^ 2) * ((v ^ 2)⁻¹) ≤ q ^ 3 * (|S v| / v ^ 2) * (v0 ^ 2)⁻¹ := by
                  gcongr
                have : 0 ≤ q ^ 3 * B1 * ((v ^ 2)⁻¹) := by positivity
                have e2 : q ^ 3 * (|S v| / v ^ 2) * (v0 ^ 2)⁻¹ = q ^ 3 / v0 ^ 2 * (|S v| / v ^ 2) := by
                  field_simp
                linarith
            calc |S v| * |foldedSlitKernel ζ v - c / v ^ 2| ≤ |S v| * (q ^ 3 / v ^ 4) := by gcongr
              _ ≤ _ := h5
      _ = q ^ 3 * B1 * (∫ v in Ioo T 1, ((v ^ 2)⁻¹)) +
            q ^ 3 / v0 ^ 2 * ∫ v in Ioo T 1, |S v| / v ^ 2 := by
          rw [integral_add (hinvint.const_mul _) (hsubS.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ q ^ 3 * B1 * T⁻¹ + q ^ 3 / v0 ^ 2 * ∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2 := by
          have h1 := integral_inv_sq_Ioo_le hTpos (hTv0.trans hv01)
          have h2 : ∫ v in Ioo T 1, |S v| / v ^ 2 ≤ ∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2 := by
            refine setIntegral_mono_set hSabs (Eventually.of_forall fun v => by positivity)
              (Eventually.of_forall (Ioo_subset_Ioo hTpos.le le_rfl))
          have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ q ^ 3 * B1)
          have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ q ^ 3 / v0 ^ 2)
          linarith
  -- combine
  have hq3 : q ^ 3 * B1 * T⁻¹ = B1 * q ^ 2 / 2 := by rw [hT]; field_simp
  have hnearB : B1 * T ^ 2 + B1 * c * T ≤ 6 * B1 * q ^ 2 - B1 * q ^ 2 / 2 := by
    have : B1 * c * T ≤ B1 * (2 / 3 * q) * T := by gcongr
    have e : B1 * T ^ 2 + B1 * (2 / 3 * q) * T = 16 / 3 * B1 * q ^ 2 := by rw [hT]; ring
    nlinarith [mul_nonneg hB1 (sq_nonneg q)]
  linarith


/-- **`eq:L30`.**  For an integrable edge excess `E` and a slit excess `S` with `|S(v)| ≤ B₁ v²` on
`0 < v ≤ v₀` and `∫₀¹ |S| / v² < ∞` (so `B_S = B₁ + ∫₀¹ |S|/v²`), uniformly in `ζ` with
`Re ζ > 0` and `2 |ζ| ≤ v₀ ≤ 1`:
`P[E] + P[S] = (2/π) Re ζ (∫₀¹ E + ∫₀¹ S/v²) + O(|ζ|³ ‖E‖₁ + |ζ|² B_S)`,
with the explicit error `|ζ|³ ‖E‖₁ + (6/v₀²) |ζ|² B_S`.  Here `P[E] = ∫ E · foldedEdgeKernel ζ`
and `P[S] = ∫ S · foldedSlitKernel ζ` are the folded Poisson integrals of `slitHarmonicExt`. -/
theorem tip_poisson_expansion {v0 B1 : ℝ} (hv0 : 0 < v0) (hv01 : v0 ≤ 1) (hB1 : 0 ≤ B1)
    {E S : ℝ → ℝ} (hE : IntegrableOn E (Ioo 0 1))
    (hS : IntegrableOn (fun v => S v / v ^ 2) (Ioo 0 1))
    (hSB : ∀ v ∈ Ioc (0 : ℝ) v0, |S v| ≤ B1 * v ^ 2) {ζ : ℂ} (hζ : 0 < ζ.re)
    (hn : 2 * ‖ζ‖ ≤ v0) :
    |((∫ s in Ioo (0 : ℝ) 1, E s * foldedEdgeKernel ζ s) +
        ∫ v in Ioo (0 : ℝ) 1, S v * foldedSlitKernel ζ v) -
      2 / π * ζ.re * ((∫ s in Ioo (0 : ℝ) 1, E s) + ∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2)| ≤
    ‖ζ‖ ^ 3 * (∫ s in Ioo (0 : ℝ) 1, |E s|) +
      6 / v0 ^ 2 * ‖ζ‖ ^ 2 * (B1 + ∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2) := by
  have hq : ‖ζ‖ ≤ 1 / 2 := by linarith
  have h1 := tip_poisson_edge hE hζ hq
  have h2 := tip_poisson_slit hv0 hv01 hB1 hS hSB hζ hn
  set q := ‖ζ‖ with hqdef
  have hq0 : 0 ≤ q := norm_nonneg ζ
  have hI : 0 ≤ ∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun v hv => by
      have := hv.1; positivity
  have hv2 : 1 ≤ 1 / v0 ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hq3 : q ^ 3 ≤ q ^ 2 / 2 := by nlinarith [sq_nonneg q]
  have hrw : ((∫ s in Ioo (0 : ℝ) 1, E s * foldedEdgeKernel ζ s) +
        ∫ v in Ioo (0 : ℝ) 1, S v * foldedSlitKernel ζ v) -
      2 / π * ζ.re * ((∫ s in Ioo (0 : ℝ) 1, E s) + ∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2) =
      ((∫ s in Ioo (0 : ℝ) 1, E s * foldedEdgeKernel ζ s) -
        2 / π * ζ.re * ∫ s in Ioo (0 : ℝ) 1, E s) +
      ((∫ v in Ioo (0 : ℝ) 1, S v * foldedSlitKernel ζ v) -
        2 / π * ζ.re * ∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2) := by ring
  rw [hrw]
  refine (abs_add_le _ _).trans ?_
  have h3 : q ^ 3 / v0 ^ 2 * (∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2) ≤
      6 / v0 ^ 2 * q ^ 2 * (∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2) := by
    have : q ^ 3 / v0 ^ 2 ≤ 6 / v0 ^ 2 * q ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      nlinarith [sq_nonneg q]
    exact mul_le_mul_of_nonneg_right this hI
  have h4 : 6 * B1 * q ^ 2 ≤ 6 / v0 ^ 2 * q ^ 2 * B1 := by
    have : 6 * B1 * q ^ 2 = 6 * q ^ 2 * B1 := by ring
    rw [this]
    have h6 : 0 ≤ 6 * q ^ 2 * B1 := by positivity
    calc 6 * q ^ 2 * B1 = 6 * q ^ 2 * B1 * 1 := by ring
      _ ≤ 6 * q ^ 2 * B1 * (1 / v0 ^ 2) := by gcongr
      _ = _ := by ring
  have h5 : (6 / v0 ^ 2 * q ^ 2 * (B1 + ∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2)) =
      6 / v0 ^ 2 * q ^ 2 * B1 + 6 / v0 ^ 2 * q ^ 2 * (∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2) := by ring
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_poisson_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_poisson_expansion

end FormalResearch.ModularBootstrap.Spin.SpinZ
