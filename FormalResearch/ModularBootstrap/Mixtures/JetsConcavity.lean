module

public import FormalResearch.ModularBootstrap.Mixtures.PmixJets

/-!
# Strict concavity of `j(w, A)` on the slice `A(ξ_*) = 1` (`pmix:jets`, Proposition PM.13)

`positive_mixtures.tex`, Proposition PM.13 (`pmix:jets`): on the convex slice of amplitudes normalised by `A(ξ_*) = 1`
the boundary minimum `j(w, A) = α_tip g₁(w, A)` is strictly concave.

Proof here (no second-variation formula): `j(w, A) = α_tip (2w - 3 - 2/π) + (8 α_tip / π) I₁(A)` (`jMinWA_eq`),
`I₁(A) = ∫ log A(x(t)) dt / t²` (`integral_logAmp_div_sq_eq_I1Amp`), and the integrated Jensen inequality
`jensen_integral` for the weights `(a, b)` and the components `log A`, `log B` with the strict case when `A ≠ B` somewhere on
`[ξ_*, ∞)` (the chart `x(t)` is onto, `xChart_surj`).

* `JetAmplitude.add_smul`: convex combinations of amplitudes are amplitudes.
* `I1Amp_lt_combo`: `a I₁(A) + b I₁(B) < I₁(a A + b B)` for normalised `A ≠ B`.
* `jMinWA_lt_combo`: the same for `j(w, ·)`.
* `jMinWA_strictConcaveOn`: `s ↦ α_tip (2w - 3 - 2/π) + (8 α_tip/π) I₁(A_s)`, `A_s = (1-s) A₀ + s A₁`, is strictly concave on `[0,1]`,
  and equals `j(w, A_s)` there (`jMinWA_segment`).

Not here: the second-derivative formula `d²/ds² j(w, A_s) = -(8 α_tip/π) ∫ (A₁ - A₀)²/A_s² dt/t²` (a separate clause of the paper).
All results proved unconditionally.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap.FiveTerm (alphaTip)

/-- The segment `A_s = (1 - s) A₀ + s A₁`. -/
def segAmp (A0 A1 : ℝ → ℝ) (s : ℝ) : ℝ → ℝ := fun x => (1 - s) * A0 x + s * A1 x

/-- Convex combinations of amplitudes (`JetAmplitude`) are amplitudes. -/
theorem JetAmplitude.add_smul {A B : ℝ → ℝ} (hA : JetAmplitude A) (hB : JetAmplitude B) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : JetAmplitude (fun x => a * A x + b * B x) := by
  obtain ⟨loA, hloA, hlA⟩ := hA.lower
  obtain ⟨loB, hloB, hlB⟩ := hB.lower
  obtain ⟨hiA, huA⟩ := hA.upper
  obtain ⟨hiB, huB⟩ := hB.upper
  obtain ⟨DA, hDA⟩ := hA.deriv_bdd
  obtain ⟨DB, hDB⟩ := hB.deriv_bdd
  refine ⟨?_, ⟨min loA loB, lt_min hloA hloB, fun x hx => ?_⟩, ⟨max hiA hiB, fun x hx => ?_⟩,
    ⟨max DA DB, fun x hx => ?_⟩⟩
  · exact ((analyticOnNhd_const.mul hA.analytic).add (analyticOnNhd_const.mul hB.analytic))
  · have e : a * min loA loB + b * min loA loB = min loA loB := by rw [← add_mul, hab, one_mul]
    linarith only [mul_le_mul_of_nonneg_left (hlA x hx) ha, mul_le_mul_of_nonneg_left (hlB x hx) hb,
      mul_le_mul_of_nonneg_left (min_le_left loA loB) ha, mul_le_mul_of_nonneg_left (min_le_right loA loB) hb, e]
  · have e : a * max hiA hiB + b * max hiA hiB = max hiA hiB := by rw [← add_mul, hab, one_mul]
    linarith only [mul_le_mul_of_nonneg_left (huA x hx) ha, mul_le_mul_of_nonneg_left (huB x hx) hb,
      mul_le_mul_of_nonneg_left (le_max_left hiA hiB) ha, mul_le_mul_of_nonneg_left (le_max_right hiA hiB) hb, e]
  · have h1 : DifferentiableAt ℝ A x := (hA.analytic x hx).differentiableAt
    have h2 : DifferentiableAt ℝ B x := (hB.analytic x hx).differentiableAt
    have hd : deriv (fun x => a * A x + b * B x) x = a * deriv A x + b * deriv B x := by
      exact ((h1.hasDerivAt.const_mul a).add (h2.hasDerivAt.const_mul b)).deriv
    rw [hd]
    have e1 := hDA x hx
    have e2 := hDB x hx
    have e1' : |deriv A x| ≤ max DA DB := e1.trans (le_max_left _ _)
    have e2' : |deriv B x| ≤ max DA DB := e2.trans (le_max_right _ _)
    calc |a * deriv A x + b * deriv B x| ≤ |a * deriv A x| + |b * deriv B x| := abs_add_le _ _
      _ = a * |deriv A x| + b * |deriv B x| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * max DA DB + b * max DA DB :=
          add_le_add (mul_le_mul_of_nonneg_left e1' ha) (mul_le_mul_of_nonneg_left e2' hb)
      _ = max DA DB := by rw [← add_mul, hab, one_mul]

/-- **Strict concavity of `I₁` on the slice `A(ξ_*) = 1`** (`pmix:jets`): for normalised `A, B` that differ somewhere on
`[ξ_*, ∞)` and `a, b > 0`, `a + b = 1`, one has `a I₁(A) + b I₁(B) < I₁(a A + b B)`. -/
theorem I1Amp_lt_combo {A B : ℝ → ℝ} (hA : JetAmplitude A) (hB : JetAmplitude B)
    (hAn : A xiStar = 1) (hBn : B xiStar = 1) (hne : ∃ x, xiStar ≤ x ∧ A x ≠ B x) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * I1Amp A + b * I1Amp B < I1Amp (fun x => a * A x + b * B x) := by
  have hC := hA.add_smul hB ha.le hb.le hab
  set C : ℝ → ℝ := fun x => a * A x + b * B x with hCdef
  have hCn : C xiStar = 1 := by simp only [hCdef, hAn, hBn]; linarith
  obtain ⟨loA, hloA, hlA⟩ := hA.lower
  obtain ⟨loB, hloB, hlB⟩ := hB.lower
  have hApos : ∀ t, 0 < A (xChart t) := fun t => hloA.trans_le (hlA _ (xiStar_le_xChart t))
  have hBpos : ∀ t, 0 < B (xChart t) := fun t => hloB.trans_le (hlB _ (xiStar_le_xChart t))
  have hlogA : ∀ t, logAmp A t = Real.log (A (xChart t)) := fun t => by simp [logAmp, hAn]
  have hlogB : ∀ t, logAmp B t = Real.log (B (xChart t)) := fun t => by simp [logAmp, hBn]
  have hlogC : ∀ t, logAmp C t = Real.log (C (xChart t)) := fun t => by simp [logAmp, hCn]
  let p : Fin 2 → ℝ := ![a, b]
  let f : Fin 2 → ℝ → ℝ := ![logAmp A, logAmp B]
  have hmix : ∀ t, Real.log (∑ i, p i * Real.exp (f i t)) = logAmp C t := fun t => by
    simp only [Fin.sum_univ_two, p, f, Matrix.cons_val_zero, Matrix.cons_val_one, hlogA, hlogB, hlogC,
      Real.exp_log (hApos t), Real.exp_log (hBpos t)]
    rfl
  have hcont : ContinuousOn (logAmp A) (Ioi 0) ∧ ContinuousOn (logAmp B) (Ioi 0) := by
    refine ⟨?_, ?_⟩
    · have : Continuous (logAmp A) := by
        unfold logAmp
        refine Continuous.log ?_ ?_
        · exact (hA.analytic.continuousOn.comp_continuous continuous_xChart
            (fun t => xiStar_le_xChart t)).div_const _
        · intro t; exact (div_pos (hApos t) (by rw [hAn]; exact one_pos)).ne'
      exact this.continuousOn
    · have : Continuous (logAmp B) := by
        unfold logAmp
        refine Continuous.log ?_ ?_
        · exact (hB.analytic.continuousOn.comp_continuous continuous_xChart
            (fun t => xiStar_le_xChart t)).div_const _
        · intro t; exact (div_pos (hBpos t) (by rw [hBn]; exact one_pos)).ne'
      exact this.continuousOn
  have hJ := jensen_integral (ι := Fin 2) (p := p) (f := f) (wt := fun t => (t ^ 2)⁻¹)
    (fun i => by fin_cases i <;> simp [p, ha, hb]) (by simp [p, Fin.sum_univ_two, hab])
    (fun i => by fin_cases i; exacts [hcont.1, hcont.2]) (fun t ht => by positivity)
    ((continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero 2 (ne_of_gt ht))
    (fun i => by
      fin_cases i
      · exact (integrableOn_logAmp_div_sq hA).congr_fun (fun t _ => by simp [f, div_eq_mul_inv])
          measurableSet_Ioi
      · exact (integrableOn_logAmp_div_sq hB).congr_fun (fun t _ => by simp [f, div_eq_mul_inv])
          measurableSet_Ioi)
    (by
      refine (integrableOn_logAmp_div_sq hC).congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp only [hmix, div_eq_mul_inv])
  have hI : ∀ {D : ℝ → ℝ}, JetAmplitude D →
      ∫ t in Ioi (0 : ℝ), logAmp D t * (t ^ 2)⁻¹ = I1Amp D := fun hD => by
    rw [← integral_logAmp_div_sq_eq_I1Amp hD]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp [div_eq_mul_inv]
  have hIC : ∫ t in Ioi (0 : ℝ), Real.log (∑ i, p i * Real.exp (f i t)) * (t ^ 2)⁻¹ = I1Amp C := by
    rw [← hI hC]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp only [hmix]
  obtain ⟨hle, hiff⟩ := hJ
  rw [hIC] at hle hiff
  simp only [Fin.sum_univ_two, p, f, Matrix.cons_val_zero, Matrix.cons_val_one, hI hA, hI hB] at hle hiff
  refine lt_of_le_of_ne hle fun heq => ?_
  have hall := hiff.1 heq
  obtain ⟨x, hx, hxne⟩ := hne
  obtain ⟨t, ht, rfl⟩ := xChart_surj hx
  rcases ht.eq_or_lt with h0 | hpos
  · apply hxne
    rw [← h0, xChart_zero, hAn, hBn]
  · have h := hall 0 1 t hpos
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hlogA, hlogB] at h
    exact hxne (Real.log_injOn_pos (Set.mem_Ioi.2 (hApos t)) (Set.mem_Ioi.2 (hBpos t)) h)

/-- **`pmix:jets`, strict concavity of `j(w, ·)` on the normalised slice**: for normalised `A ≠ B` on `[ξ_*, ∞)` and
`a, b > 0`, `a + b = 1`: `a j(w, A) + b j(w, B) < j(w, a A + b B)`. -/
theorem jMinWA_lt_combo (w : ℕ) (hw : 1 ≤ w) {A B : ℝ → ℝ} (hA : JetAmplitude A) (hB : JetAmplitude B)
    (hAn : A xiStar = 1) (hBn : B xiStar = 1) (hne : ∃ x, xiStar ≤ x ∧ A x ≠ B x) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * jMinWA w hw hA + b * jMinWA w hw hB <
      jMinWA w hw (hA.add_smul hB ha.le hb.le hab) := by
  have hI := I1Amp_lt_combo hA hB hAn hBn hne ha hb hab
  have hk : 0 < 8 * alphaTip / π := by
    unfold alphaTip; have := xiStar_pos; have := Real.pi_pos; positivity
  rw [jMinWA_eq w hw hA, jMinWA_eq w hw hB, jMinWA_eq w hw (hA.add_smul hB ha.le hb.le hab)]
  have e : a * (alphaTip * (2 * (w : ℝ) - 3 - 2 / π)) + b * (alphaTip * (2 * (w : ℝ) - 3 - 2 / π)) =
      alphaTip * (2 * (w : ℝ) - 3 - 2 / π) := by rw [← add_mul, hab, one_mul]
  nlinarith only [mul_lt_mul_of_pos_left hI hk, e]

/-- The boundary minimum along the segment, written through `I₁` (so that it is defined for every `s`):
`j_seg(s) = α_tip (2w - 3 - 2/π) + (8 α_tip/π) I₁(A_s)`. -/
noncomputable def jSeg (w : ℕ) (A0 A1 : ℝ → ℝ) (s : ℝ) : ℝ :=
  alphaTip * (2 * (w : ℝ) - 3 - 2 / π) + (8 * alphaTip / π) * I1Amp (segAmp A0 A1 s)

/-- `jSeg` is `j(w, A_s)` whenever `A_s` is an amplitude. -/
theorem jMinWA_segment (w : ℕ) (hw : 1 ≤ w) {A0 A1 : ℝ → ℝ} {s : ℝ} (hs : JetAmplitude (segAmp A0 A1 s)) :
    jMinWA w hw hs = jSeg w A0 A1 s := jMinWA_eq w hw hs

/-- **`pmix:jets`: strict concavity of `s ↦ j(w, (1-s) A₀ + s A₁)` on `[0,1]`** for normalised amplitudes
`A₀(ξ_*) = A₁(ξ_*) = 1` that differ somewhere on `[ξ_*, ∞)`; `jSeg w A₀ A₁ s = j(w, A_s)` there
(`jMinWA_segment`, `JetAmplitude.add_smul`). -/
theorem jMinWA_strictConcaveOn (w : ℕ) {A0 A1 : ℝ → ℝ} (h0 : JetAmplitude A0) (h1 : JetAmplitude A1)
    (hn0 : A0 xiStar = 1) (hn1 : A1 xiStar = 1) (hne : ∃ x, xiStar ≤ x ∧ A0 x ≠ A1 x) :
    StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (jSeg w A0 A1) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hax : JetAmplitude (segAmp A0 A1 x) := by
    exact h0.add_smul h1 (sub_nonneg.2 hx.2) hx.1 (by ring)
  have hay : JetAmplitude (segAmp A0 A1 y) := by
    exact h0.add_smul h1 (sub_nonneg.2 hy.2) hy.1 (by ring)
  have hnx : segAmp A0 A1 x xiStar = 1 := by simp only [segAmp, hn0, hn1]; ring
  have hny : segAmp A0 A1 y xiStar = 1 := by simp only [segAmp, hn0, hn1]; ring
  have hne' : ∃ z, xiStar ≤ z ∧ segAmp A0 A1 x z ≠ segAmp A0 A1 y z := by
    obtain ⟨z, hz, hz'⟩ := hne
    refine ⟨z, hz, fun h => hz' ?_⟩
    simp only [segAmp] at h
    have : (x - y) * (A0 z - A1 z) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hxy
    · exact sub_eq_zero.1 h
  have hI := I1Amp_lt_combo hax hay hnx hny hne' ha hb hab
  have hcomb : segAmp A0 A1 (a • x + b • y) = fun z => a * segAmp A0 A1 x z + b * segAmp A0 A1 y z := by
    funext z
    simp only [segAmp, smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this
    ring
  have hk : 0 < 8 * alphaTip / π := by
    unfold alphaTip; have := xiStar_pos; have := Real.pi_pos; positivity
  unfold jSeg
  rw [hcomb]
  have e : a • (alphaTip * (2 * (w : ℝ) - 3 - 2 / π)) + b • (alphaTip * (2 * (w : ℝ) - 3 - 2 / π)) =
      alphaTip * (2 * (w : ℝ) - 3 - 2 / π) := by
    simp only [smul_eq_mul]; rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul] at e ⊢
  nlinarith only [mul_lt_mul_of_pos_left hI hk, e]

end FormalResearch.ModularBootstrap.Mixtures

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.I1Amp_lt_combo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.I1Amp_lt_combo

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.jMinWA_lt_combo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.jMinWA_lt_combo

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.jMinWA_strictConcaveOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.jMinWA_strictConcaveOn
