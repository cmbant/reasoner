module

public import FormalResearch.ModularBootstrap.Mixtures.JetsG3
public import FormalResearch.ModularBootstrap.Mixtures.NullAmp

/-!
# Product amplitudes and boundary minima `j(w, A)` (`ctu:g13`, `pmix:jets`; the source-free part)

Split from `Mixtures/PmixJets` so that `GeneralWeight` and `FiveTerm` do not import the `Mixtures`
source chain.

* `jetAmplitude_nullAmp` and product additivity `I1Amp_nullAmp`, `I3Amp_nullAmp` (`ctu:g13`, `ctu:jets` (b));
* `jMinWA`, `c0StarOf`, `jMinWA_eq`.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.Crossing

namespace FormalResearch.ModularBootstrap.Mixtures

/-! ### 1. Elementary product factors `1 - e^{-4πμx}` and `FixedWeightProblem.nullPoly` -/

lemma jetAmplitude_one_sub_exp {μ : ℝ} (hμ : 0 < μ) :
    JetAmplitude (fun x => 1 - Real.exp (-4 * π * μ * x)) := by
  have hpi := Real.pi_pos
  have hxi := xiStar_pos
  refine ⟨fun x _ => analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).rexp),
    ⟨1 - Real.exp (-4 * π * μ * xiStar), ?_, fun x hx => ?_⟩,
    ⟨1, fun x _ => sub_le_self _ (Real.exp_pos _).le⟩,
    ⟨4 * π * μ, fun x hx => ?_⟩⟩
  · rw [sub_pos, Real.exp_lt_one_iff]
    nlinarith [mul_pos hpi hμ]
  · simp only [sub_le_sub_iff_left, Real.exp_le_exp]
    nlinarith [mul_pos hpi hμ]
  · have hd : HasDerivAt (fun t => 1 - Real.exp (-4 * π * μ * t))
        (4 * π * μ * Real.exp (-4 * π * μ * x)) x := by
      have h1 : HasDerivAt (fun t : ℝ => -4 * π * μ * t) (-4 * π * μ) x := by
        simpa using (hasDerivAt_id x).const_mul (-4 * π * μ)
      exact (h1.exp.const_sub 1).congr_deriv (by ring)
    rw [hd.deriv, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity)]
    have hexp_le : Real.exp (-4 * π * μ * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hpi hμ])
    nlinarith [mul_pos hpi hμ]

private lemma jetAmplitude_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ l ∈ s, JetAmplitude (f l)) :
    JetAmplitude (fun x => ∏ l ∈ s, f l x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using jetAmplitude_one
  | insert a s ha ih =>
      have ha' : JetAmplitude (f a) := hf a (Finset.mem_insert_self a s)
      have hs' : JetAmplitude (fun x => ∏ l ∈ s, f l x) :=
        ih fun l hl => hf l (Finset.mem_insert_of_mem hl)
      simpa [Finset.prod_insert ha] using ha'.mul hs'

/-- Every fixed-weight product amplitude `Q(e^{-4πx})` satisfies `JetAmplitude` (`ctu:jets`). -/
theorem jetAmplitude_nullAmp (prob : FixedWeightProblem) : JetAmplitude (nullAmp prob) := by
  have heq : nullAmp prob = fun x => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) :=
    funext (nullAmp_eq_prod prob)
  rw [heq]
  exact jetAmplitude_finset_prod Finset.univ _ fun l _ => jetAmplitude_one_sub_exp (prob.hμ l)

private lemma I1Amp_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ l ∈ s, JetAmplitude (f l)) :
    I1Amp (fun x => ∏ l ∈ s, f l x) = ∑ l ∈ s, I1Amp (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [I1Amp_one]
  | insert a s ha ih =>
      have ha' : JetAmplitude (f a) := hf a (Finset.mem_insert_self a s)
      have hs' : JetAmplitude (fun x => ∏ l ∈ s, f l x) :=
        jetAmplitude_finset_prod s f fun l hl => hf l (Finset.mem_insert_of_mem hl)
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      rw [I1Amp_mul ha' hs', ih fun l hl => hf l (Finset.mem_insert_of_mem hl)]

private lemma I3Amp_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ l ∈ s, JetAmplitude (f l)) :
    I3Amp (fun x => ∏ l ∈ s, f l x) = ∑ l ∈ s, I3Amp (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [I3Amp_one]
  | insert a s ha ih =>
      have ha' : JetAmplitude (f a) := hf a (Finset.mem_insert_self a s)
      have hs' : JetAmplitude (fun x => ∏ l ∈ s, f l x) :=
        jetAmplitude_finset_prod s f fun l hl => hf l (Finset.mem_insert_of_mem hl)
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      rw [I3Amp_mul ha' hs', ih fun l hl => hf l (Finset.mem_insert_of_mem hl)]

/-- Product additivity for `I₁(Q)` (`ctu:g13`, `ctu:jets` (b)). -/
theorem I1Amp_nullAmp (prob : FixedWeightProblem) :
    I1Amp (nullAmp prob) = ∑ l : Fin prob.m, I1Amp (fun x => 1 - Real.exp (-4 * π * prob.μ l * x)) := by
  have heq : nullAmp prob = fun x => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) :=
    funext (nullAmp_eq_prod prob)
  rw [heq]
  exact I1Amp_finset_prod Finset.univ _ fun l _ => jetAmplitude_one_sub_exp (prob.hμ l)

/-- Product additivity for `I₃(Q)` (`ctu:g13`, `ctu:jets` (b)). -/
theorem I3Amp_nullAmp (prob : FixedWeightProblem) :
    I3Amp (nullAmp prob) = ∑ l : Fin prob.m, I3Amp (fun x => 1 - Real.exp (-4 * π * prob.μ l * x)) := by
  have heq : nullAmp prob = fun x => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) :=
    funext (nullAmp_eq_prod prob)
  rw [heq]
  exact I3Amp_finset_prod Finset.univ _ fun l _ => jetAmplitude_one_sub_exp (prob.hμ l)

/-! ### 2. `pmix:jets` common-source boundary minimum and jets -/

/-- Exact minimum `j(w, A) := α_tip g₁(w, A)` of the conjugated boundary functional `𝒥_{w,A}`
(`pmix:jets`, `ctu:common-functional`). -/
noncomputable def jMinWA (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) : ℝ :=
  alphaTip * g1OutWA w hw hA

/-- Product constant `c₀^*(w, Q) := j(w, Q)` for a product amplitude `Q` (`ctu:common-functional`,
`pmix:jets`). -/
noncomputable def c0StarOf (w : ℕ) (hw : 1 ≤ w) (prob : FixedWeightProblem) : ℝ :=
  jMinWA w hw (jetAmplitude_nullAmp prob)

lemma jMinWA_eq (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    jMinWA w hw hA = alphaTip * (2 * (w : ℝ) - 3 - 2 / π) + (8 * alphaTip / π) * I1Amp A := by
  unfold jMinWA
  rw [g1OutWA_eq hw hA]
  ring

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.jetAmplitude_nullAmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jetAmplitude_nullAmp

end FormalResearch.ModularBootstrap.Mixtures
