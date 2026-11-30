module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Double integration by parts for `∫_γ g(z) e^{iλφ(z)} dz` along complex paths

Generic helper (used for the C11 tail estimate beyond `±u₁`, `cts:regI-vdC`).  **Proved.**

For a path `γ : ℝ → ℂ` with `HasDerivAt γ (γ' t) t` and holomorphic data `g, φ` (given with their complex
derivatives `g', g'', φ', φ'', φ'''` as functions `ℂ → ℂ`), write `E = e^{iλφ}`, `H = (g/φ')' = (g'φ' - gφ'')/φ'²`,
`Q = g''/φ'² - 3g'φ''/φ'³ - gφ'''/φ'³ + 3gφ''²/φ'⁴` (the same `Q` as `CtOsc.ibpQ`).  Then
`∫_γ gE dz = (iλ)⁻¹[gE/φ']_γ - (iλ)⁻²[HE/φ']_γ + (iλ)⁻² ∫_γ QE dz`.
Only the holomorphic data is differentiated: `γ` needs no second derivative, so segments, arcs and rays are all covered.
Because the boundary functionals `gE/φ'` and `HE/φ'` are functions of the point `z` alone, the boundary terms at every
interior junction of a concatenation of paths cancel (`path_ibp_twice_chain`), and for a final ray with decaying
boundary terms only the starting point survives (`path_ibp_twice_chain_ray`).  A pointwise bound
`‖Q‖ ≤ K·w` gives the `O(λ⁻²)` remainder (`norm_oscQ_le`, `norm_integral_oscQ_le`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace FormalResearch.Analysis.OscIbp

noncomputable section

/-- The oscillating factor `e^{iλφ(z)}`. -/
def oscE (lam : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ := Complex.exp (Complex.I * (lam : ℂ) * φ z)

/-- `(g/φ')' = (g'φ' - gφ'')/φ'²`. -/
def oscH (g g1 φ1 φ2 : ℂ → ℂ) (z : ℂ) : ℂ := (g1 z * φ1 z - g z * φ2 z) / φ1 z ^ 2

/-- The second-order integrand `Q = g''/φ'² - 3g'φ''/φ'³ - gφ'''/φ'³ + 3gφ''²/φ'⁴`. -/
def oscQ (g g1 g2 φ1 φ2 φ3 : ℂ → ℂ) (z : ℂ) : ℂ :=
  g2 z / φ1 z ^ 2 - 3 * g1 z * φ2 z / φ1 z ^ 3 - g z * φ3 z / φ1 z ^ 3 + 3 * g z * φ2 z ^ 2 / φ1 z ^ 4

/-- The boundary functional `g e^{iλφ}/φ'` (a function of the point only). -/
def oscBd (lam : ℝ) (g φ1 φ : ℂ → ℂ) (z : ℂ) : ℂ := g z / φ1 z * oscE lam φ z

/-- The derivative of `oscH`. -/
def oscH1 (g g1 g2 φ1 φ2 φ3 : ℂ → ℂ) (z : ℂ) : ℂ :=
  g2 z / φ1 z - 2 * g1 z * φ2 z / φ1 z ^ 2 - g z * φ3 z / φ1 z ^ 2 + 2 * g z * φ2 z ^ 2 / φ1 z ^ 3

/-- Hypotheses along a `C¹` path `γ` on a parameter set `T`: the holomorphic data and its derivatives at the
path points, and `φ' ≠ 0` on the path. -/
structure PathData (T : Set ℝ) (γ γ' : ℝ → ℂ) (g g1 g2 φ φ1 φ2 φ3 : ℂ → ℂ) : Prop where
  hγ : ∀ t ∈ T, HasDerivAt γ (γ' t) t
  cγ' : ContinuousOn γ' T
  hg : ∀ t ∈ T, HasDerivAt g (g1 (γ t)) (γ t)
  hg1 : ∀ t ∈ T, HasDerivAt g1 (g2 (γ t)) (γ t)
  hφ : ∀ t ∈ T, HasDerivAt φ (φ1 (γ t)) (γ t)
  hφ1 : ∀ t ∈ T, HasDerivAt φ1 (φ2 (γ t)) (γ t)
  hφ2 : ∀ t ∈ T, HasDerivAt φ2 (φ3 (γ t)) (γ t)
  hne : ∀ t ∈ T, φ1 (γ t) ≠ 0
  cg2 : ContinuousOn (fun t => g2 (γ t)) T
  cφ3 : ContinuousOn (fun t => φ3 (γ t)) T

theorem PathData.mono {T S : Set ℝ} {γ γ' : ℝ → ℂ} {g g1 g2 φ φ1 φ2 φ3 : ℂ → ℂ}
    (h : PathData T γ γ' g g1 g2 φ φ1 φ2 φ3) (hS : S ⊆ T) : PathData S γ γ' g g1 g2 φ φ1 φ2 φ3 :=
  ⟨fun t ht => h.hγ t (hS ht), h.cγ'.mono hS, fun t ht => h.hg t (hS ht), fun t ht => h.hg1 t (hS ht),
    fun t ht => h.hφ t (hS ht), fun t ht => h.hφ1 t (hS ht), fun t ht => h.hφ2 t (hS ht),
    fun t ht => h.hne t (hS ht), h.cg2.mono hS, h.cφ3.mono hS⟩

/-- Chain rule along the path for a function with a complex derivative at the path points. -/
private lemma hasDerivAt_comp_path {γ γ' : ℝ → ℂ} {f f1 : ℂ → ℂ} {t : ℝ}
    (hγ : HasDerivAt γ (γ' t) t) (hf : HasDerivAt f (f1 (γ t)) (γ t)) :
    HasDerivAt (fun s => f (γ s)) (γ' t * f1 (γ t)) t := by
  simpa only [Function.comp_def, smul_eq_mul] using hf.scomp t hγ

/-- Continuity along the path of a function with a complex derivative at the path points. -/
private lemma continuousOn_comp_path {T : Set ℝ} {γ γ' : ℝ → ℂ} {f f1 : ℂ → ℂ}
    (hγ : ∀ t ∈ T, HasDerivAt γ (γ' t) t) (hf : ∀ t ∈ T, HasDerivAt f (f1 (γ t)) (γ t)) :
    ContinuousOn (fun s => f (γ s)) T := fun t ht =>
  ((hf t ht).continuousAt.comp (hγ t ht).continuousAt).continuousWithinAt

/-- One integration by parts along a path: `∫_γ gE dz = (iλ)⁻¹[gE/φ']_γ - (iλ)⁻¹ ∫_γ H E dz`. -/
theorem path_ibp_once {a b : ℝ} (hab : a ≤ b) {lam : ℝ} (hlam : lam ≠ 0)
    {γ γ' : ℝ → ℂ} {g g1 φ φ1 φ2 : ℂ → ℂ}
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t) (cγ' : ContinuousOn γ' (Icc a b))
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g1 (γ t)) (γ t))
    (hφ : ∀ t ∈ Icc a b, HasDerivAt φ (φ1 (γ t)) (γ t))
    (hφ1 : ∀ t ∈ Icc a b, HasDerivAt φ1 (φ2 (γ t)) (γ t))
    (hne : ∀ t ∈ Icc a b, φ1 (γ t) ≠ 0)
    (cg1 : ContinuousOn (fun t => g1 (γ t)) (Icc a b))
    (cφ2 : ContinuousOn (fun t => φ2 (γ t)) (Icc a b)) :
    ∫ t in a..b, g (γ t) * γ' t * oscE lam φ (γ t) =
      (1 / (Complex.I * lam)) * (oscBd lam g φ1 φ (γ b) - oscBd lam g φ1 φ (γ a)) -
        (1 / (Complex.I * lam)) * ∫ t in a..b, oscH g g1 φ1 φ2 (γ t) * γ' t * oscE lam φ (γ t) := by
  have hlamC : (Complex.I * (lam : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hlam)
  have hF : ∀ t ∈ Icc a b, HasDerivAt (fun s => oscBd lam g φ1 φ (γ s))
      (oscH g g1 φ1 φ2 (γ t) * γ' t * oscE lam φ (γ t) +
        Complex.I * lam * (g (γ t) * γ' t * oscE lam φ (γ t))) t := by
    intro t ht
    have h1 := hasDerivAt_comp_path (hγ t ht) (hg t ht)
    have h2 := hasDerivAt_comp_path (hγ t ht) (hφ1 t ht)
    have h3 := hasDerivAt_comp_path (hγ t ht) (hφ t ht)
    have h4 : HasDerivAt (fun s => oscE lam φ (γ s))
        (oscE lam φ (γ t) * (Complex.I * lam * (γ' t * φ1 (γ t)))) t := by
      have := (h3.const_mul (Complex.I * lam)).cexp
      exact this
    have h5 := (h1.div h2 (hne t ht)).mul h4
    refine h5.congr_deriv ?_
    have hn := hne t ht
    unfold oscH
    simp only [Pi.div_apply]
    field_simp
  have hcγ := continuousOn_comp_path hγ hg
  have hcφ := continuousOn_comp_path hγ hφ
  have hcφ1 := continuousOn_comp_path hγ hφ1
  have hcE : ContinuousOn (fun t => oscE lam φ (γ t)) (Icc a b) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hcφ)
  have hnC : ∀ n : ℕ, ∀ t ∈ Icc a b, φ1 (γ t) ^ n ≠ 0 := fun n t ht => pow_ne_zero n (hne t ht)
  have hH_c : ContinuousOn (fun t => oscH g g1 φ1 φ2 (γ t) * γ' t * oscE lam φ (γ t)) (Icc a b) := by
    have : ContinuousOn (fun t => oscH g g1 φ1 φ2 (γ t)) (Icc a b) :=
      ((cg1.mul hcφ1).sub (hcγ.mul cφ2)).div (hcφ1.pow 2) (hnC 2)
    exact (this.mul cγ').mul hcE
  have hG_c : ContinuousOn (fun t => Complex.I * lam * (g (γ t) * γ' t * oscE lam φ (γ t))) (Icc a b) :=
    continuousOn_const.mul ((hcγ.mul cγ').mul hcE)
  have hFtc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (by rw [uIcc_of_le hab]; exact hF)
    ((hH_c.add hG_c).intervalIntegrable_of_Icc hab)
  simp only [Pi.add_apply] at hFtc
  rw [intervalIntegral.integral_add (hH_c.intervalIntegrable_of_Icc hab) (hG_c.intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_const_mul] at hFtc
  have e1 : (Complex.I * (lam : ℂ)) * ∫ t in a..b, g (γ t) * γ' t * oscE lam φ (γ t) =
      (oscBd lam g φ1 φ (γ b) - oscBd lam g φ1 φ (γ a)) -
        ∫ t in a..b, oscH g g1 φ1 φ2 (γ t) * γ' t * oscE lam φ (γ t) := by
    linear_combination -hFtc.symm
  calc ∫ t in a..b, g (γ t) * γ' t * oscE lam φ (γ t)
      = (Complex.I * lam)⁻¹ * ((Complex.I * lam) * ∫ t in a..b, g (γ t) * γ' t * oscE lam φ (γ t)) :=
        (inv_mul_cancel_left₀ hlamC _).symm
    _ = _ := by rw [e1]; field_simp

/-- The derivative of `oscH` at the path points. -/
private lemma hasDerivAt_oscH {z : ℂ} {g g1 g2 φ1 φ2 φ3 : ℂ → ℂ}
    (hg : HasDerivAt g (g1 z) z) (hg1 : HasDerivAt g1 (g2 z) z) (hφ1 : HasDerivAt φ1 (φ2 z) z)
    (hφ2 : HasDerivAt φ2 (φ3 z) z) (hne : φ1 z ≠ 0) :
    HasDerivAt (oscH g g1 φ1 φ2) (oscH1 g g1 g2 φ1 φ2 φ3 z) z := by
  have num : HasDerivAt (fun y => g1 y * φ1 y - g y * φ2 y)
      (g2 z * φ1 z + g1 z * φ2 z - (g1 z * φ2 z + g z * φ3 z)) z :=
    (hg1.mul hφ1).sub (hg.mul hφ2)
  have := num.div (hφ1.pow 2) (pow_ne_zero 2 hne)
  unfold oscH oscH1
  refine this.congr_deriv ?_
  norm_num
  field_simp
  ring

/-- `(H' φ' - H φ'')/φ'² = Q`. -/
private lemma oscH1_quot {g g1 g2 φ1 φ2 φ3 : ℂ → ℂ} {z : ℂ} (hne : φ1 z ≠ 0) :
    (oscH1 g g1 g2 φ1 φ2 φ3 z * φ1 z - oscH g g1 φ1 φ2 z * φ2 z) / φ1 z ^ 2 =
      oscQ g g1 g2 φ1 φ2 φ3 z := by
  unfold oscH1 oscH oscQ
  field_simp
  ring

/-- **Double integration by parts along a path.**  Class: proved.
`∫_γ gE dz = (iλ)⁻¹[gE/φ']_γ - (iλ)⁻²[HE/φ']_γ + (iλ)⁻² ∫_γ QE dz` for `γ` `C¹` on `[a,b]`, `g, φ` holomorphic
near the path, `φ' ≠ 0` on the path, `λ ≠ 0`. -/
theorem path_ibp_twice {a b : ℝ} (hab : a ≤ b) {lam : ℝ} (hlam : lam ≠ 0)
    {γ γ' : ℝ → ℂ} {g g1 g2 φ φ1 φ2 φ3 : ℂ → ℂ}
    (d : PathData (Icc a b) γ γ' g g1 g2 φ φ1 φ2 φ3) :
    ∫ t in a..b, g (γ t) * γ' t * oscE lam φ (γ t) =
      (1 / (Complex.I * lam)) * (oscBd lam g φ1 φ (γ b) - oscBd lam g φ1 φ (γ a)) -
        (1 / (Complex.I * lam)) ^ 2 *
          (oscBd lam (oscH g g1 φ1 φ2) φ1 φ (γ b) - oscBd lam (oscH g g1 φ1 φ2) φ1 φ (γ a)) +
        (1 / (Complex.I * lam)) ^ 2 *
          ∫ t in a..b, oscQ g g1 g2 φ1 φ2 φ3 (γ t) * γ' t * oscE lam φ (γ t) := by
  have cg1 : ContinuousOn (fun t => g1 (γ t)) (Icc a b) := continuousOn_comp_path d.hγ d.hg1
  have cφ2 : ContinuousOn (fun t => φ2 (γ t)) (Icc a b) := continuousOn_comp_path d.hγ d.hφ2
  have h1 := path_ibp_once hab hlam d.hγ d.cγ' d.hg d.hφ d.hφ1 d.hne cg1 cφ2
  have hH : ∀ t ∈ Icc a b, HasDerivAt (oscH g g1 φ1 φ2) (oscH1 g g1 g2 φ1 φ2 φ3 (γ t)) (γ t) :=
    fun t ht => hasDerivAt_oscH (d.hg t ht) (d.hg1 t ht) (d.hφ1 t ht) (d.hφ2 t ht) (d.hne t ht)
  have cH1 : ContinuousOn (fun t => oscH1 g g1 g2 φ1 φ2 φ3 (γ t)) (Icc a b) := by
    have c0 := continuousOn_comp_path d.hγ d.hg
    have c1 := cg1
    have c2 := d.cg2
    have cp1 := continuousOn_comp_path d.hγ d.hφ1
    have cp2 := cφ2
    have cp3 := d.cφ3
    have hn : ∀ n : ℕ, ∀ t ∈ Icc a b, φ1 (γ t) ^ n ≠ 0 := fun n t ht => pow_ne_zero n (d.hne t ht)
    have hn1 : ∀ t ∈ Icc a b, φ1 (γ t) ≠ 0 := d.hne
    unfold oscH1
    exact (((c2.div cp1 hn1).sub (((continuousOn_const.mul c1).mul cp2).div (cp1.pow 2) (hn 2))).sub
      ((c0.mul cp3).div (cp1.pow 2) (hn 2))).add
      (((continuousOn_const.mul c0).mul (cp2.pow 2)).div (cp1.pow 3) (hn 3))
  have h2 := path_ibp_once hab hlam d.hγ d.cγ' hH d.hφ d.hφ1 d.hne cH1 cφ2
  have hq : ∫ t in a..b, oscH g g1 φ1 φ2 (γ t) * γ' t * oscE lam φ (γ t) =
      (1 / (Complex.I * lam)) * (oscBd lam (oscH g g1 φ1 φ2) φ1 φ (γ b) -
        oscBd lam (oscH g g1 φ1 φ2) φ1 φ (γ a)) -
      (1 / (Complex.I * lam)) * ∫ t in a..b, oscQ g g1 g2 φ1 φ2 φ3 (γ t) * γ' t * oscE lam φ (γ t) := by
    rw [h2]
    congr 2
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    exact congrArg (fun q => q * γ' t * oscE lam φ (γ t)) (oscH1_quot (d.hne t ht))
  rw [h1, hq]
  ring

/-- **Chain of paths with cancelling junction terms.**  Class: proved.  Paths `γ_k : [a_k, b_k] → ℂ`
(`k < n`) joined end to start at the points `P_k`: the boundary terms at the interior junctions cancel, as they are
values of the same functionals at the same point. -/
theorem path_ibp_twice_chain {lam : ℝ} (hlam : lam ≠ 0) {g g1 g2 φ φ1 φ2 φ3 : ℂ → ℂ} (n : ℕ)
    {a b : ℕ → ℝ} {γ γ' : ℕ → ℝ → ℂ} {P : ℕ → ℂ}
    (hab : ∀ k < n, a k ≤ b k)
    (d : ∀ k < n, PathData (Icc (a k) (b k)) (γ k) (γ' k) g g1 g2 φ φ1 φ2 φ3)
    (hPa : ∀ k < n, γ k (a k) = P k) (hPb : ∀ k < n, γ k (b k) = P (k + 1)) :
    ∑ k ∈ Finset.range n, ∫ t in a k..b k, g (γ k t) * γ' k t * oscE lam φ (γ k t) =
      (1 / (Complex.I * lam)) * (oscBd lam g φ1 φ (P n) - oscBd lam g φ1 φ (P 0)) -
        (1 / (Complex.I * lam)) ^ 2 *
          (oscBd lam (oscH g g1 φ1 φ2) φ1 φ (P n) - oscBd lam (oscH g g1 φ1 φ2) φ1 φ (P 0)) +
        (1 / (Complex.I * lam)) ^ 2 *
          ∑ k ∈ Finset.range n, ∫ t in a k..b k,
            oscQ g g1 g2 φ1 φ2 φ3 (γ k t) * γ' k t * oscE lam φ (γ k t) := by
  set A : ℕ → ℂ := fun k => (1 / (Complex.I * lam)) * oscBd lam g φ1 φ (P k) -
      (1 / (Complex.I * lam)) ^ 2 * oscBd lam (oscH g g1 φ1 φ2) φ1 φ (P k) with hA
  have hk : ∀ k ∈ Finset.range n, ∫ t in a k..b k, g (γ k t) * γ' k t * oscE lam φ (γ k t) =
      (A (k + 1) - A k) +
      (1 / (Complex.I * lam)) ^ 2 *
        ∫ t in a k..b k, oscQ g g1 g2 φ1 φ2 φ3 (γ k t) * γ' k t * oscE lam φ (γ k t) := by
    intro k hkn
    have hk' := Finset.mem_range.mp hkn
    rw [path_ibp_twice (hab k hk') hlam (d k hk'), hPa k hk', hPb k hk']
    simp only [hA]
    ring
  rw [Finset.sum_congr rfl hk, Finset.sum_add_distrib, Finset.sum_range_sub A n, ← Finset.mul_sum]
  simp only [hA]
  ring

/-- **Double integration by parts along a ray with decaying boundary terms.**  Class: proved.
For `γ` `C¹` on `[a, ∞)`, integrable integrands on `(a, ∞)` and boundary functionals tending to `0` along the
path, `∫_{(a,∞)} gE = -(iλ)⁻¹ F_g(γ a) + (iλ)⁻² F_H(γ a) + (iλ)⁻² ∫_{(a,∞)} QE`. -/
theorem path_ibp_twice_ray {a : ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    {γ γ' : ℝ → ℂ} {g g1 g2 φ φ1 φ2 φ3 : ℂ → ℂ}
    (d : PathData (Ici a) γ γ' g g1 g2 φ φ1 φ2 φ3)
    (hint : IntegrableOn (fun t => g (γ t) * γ' t * oscE lam φ (γ t)) (Ioi a))
    (hintQ : IntegrableOn (fun t => oscQ g g1 g2 φ1 φ2 φ3 (γ t) * γ' t * oscE lam φ (γ t)) (Ioi a))
    (hF0 : Tendsto (fun t => oscBd lam g φ1 φ (γ t)) atTop (𝓝 0))
    (hFH : Tendsto (fun t => oscBd lam (oscH g g1 φ1 φ2) φ1 φ (γ t)) atTop (𝓝 0)) :
    ∫ t in Ioi a, g (γ t) * γ' t * oscE lam φ (γ t) =
      -(1 / (Complex.I * lam)) * oscBd lam g φ1 φ (γ a) +
        (1 / (Complex.I * lam)) ^ 2 * oscBd lam (oscH g g1 φ1 φ2) φ1 φ (γ a) +
        (1 / (Complex.I * lam)) ^ 2 *
          ∫ t in Ioi a, oscQ g g1 g2 φ1 φ2 φ3 (γ t) * γ' t * oscE lam φ (γ t) := by
  have hL := intervalIntegral_tendsto_integral_Ioi a hint tendsto_id
  have hQ := intervalIntegral_tendsto_integral_Ioi a hintQ tendsto_id
  have hR : Tendsto (fun b : ℝ =>
      (1 / (Complex.I * lam)) * (oscBd lam g φ1 φ (γ b) - oscBd lam g φ1 φ (γ a)) -
        (1 / (Complex.I * lam)) ^ 2 *
          (oscBd lam (oscH g g1 φ1 φ2) φ1 φ (γ b) - oscBd lam (oscH g g1 φ1 φ2) φ1 φ (γ a)) +
        (1 / (Complex.I * lam)) ^ 2 *
          ∫ t in a..b, oscQ g g1 g2 φ1 φ2 φ3 (γ t) * γ' t * oscE lam φ (γ t)) atTop
      (𝓝 ((1 / (Complex.I * lam)) * (0 - oscBd lam g φ1 φ (γ a)) -
        (1 / (Complex.I * lam)) ^ 2 * (0 - oscBd lam (oscH g g1 φ1 φ2) φ1 φ (γ a)) +
        (1 / (Complex.I * lam)) ^ 2 *
          ∫ t in Ioi a, oscQ g g1 g2 φ1 φ2 φ3 (γ t) * γ' t * oscE lam φ (γ t))) :=
    (((hF0.sub tendsto_const_nhds).const_mul _).sub
      ((hFH.sub tendsto_const_nhds).const_mul _)).add (hQ.const_mul _)
  have heq : (fun b : ℝ => ∫ t in a..b, g (γ t) * γ' t * oscE lam φ (γ t)) =ᶠ[atTop] fun b =>
      (1 / (Complex.I * lam)) * (oscBd lam g φ1 φ (γ b) - oscBd lam g φ1 φ (γ a)) -
        (1 / (Complex.I * lam)) ^ 2 *
          (oscBd lam (oscH g g1 φ1 φ2) φ1 φ (γ b) - oscBd lam (oscH g g1 φ1 φ2) φ1 φ (γ a)) +
        (1 / (Complex.I * lam)) ^ 2 *
          ∫ t in a..b, oscQ g g1 g2 φ1 φ2 φ3 (γ t) * γ' t * oscE lam φ (γ t) := by
    filter_upwards [eventually_ge_atTop a] with b hb
    exact path_ibp_twice hb hlam (d.mono Icc_subset_Ici_self)
  have := tendsto_nhds_unique (hL.congr' heq) hR
  rw [this]
  ring

/-- **Chain plus ray.**  Class: proved.  A concatenation `γ_0, …, γ_{n-1}` followed by a ray `γ_ray` starting at
`P_n`: all junction terms cancel, the ray's far end contributes `0`, and only the starting point `P_0` survives:
`Σ_k ∫_{γ_k} gE + ∫_ray gE = -(iλ)⁻¹F_g(P_0) + (iλ)⁻² F_H(P_0) + (iλ)⁻²(Σ_k ∫_{γ_k} QE + ∫_ray QE)`. -/
theorem path_ibp_twice_chain_ray {lam : ℝ} (hlam : lam ≠ 0) {g g1 g2 φ φ1 φ2 φ3 : ℂ → ℂ} (n : ℕ)
    {a b : ℕ → ℝ} {γ γ' : ℕ → ℝ → ℂ} {P : ℕ → ℂ}
    (hab : ∀ k < n, a k ≤ b k)
    (d : ∀ k < n, PathData (Icc (a k) (b k)) (γ k) (γ' k) g g1 g2 φ φ1 φ2 φ3)
    (hPa : ∀ k < n, γ k (a k) = P k) (hPb : ∀ k < n, γ k (b k) = P (k + 1))
    {r : ℝ} {ρ ρ' : ℝ → ℂ} (dr : PathData (Ici r) ρ ρ' g g1 g2 φ φ1 φ2 φ3) (hρ : ρ r = P n)
    (hint : IntegrableOn (fun t => g (ρ t) * ρ' t * oscE lam φ (ρ t)) (Ioi r))
    (hintQ : IntegrableOn (fun t => oscQ g g1 g2 φ1 φ2 φ3 (ρ t) * ρ' t * oscE lam φ (ρ t)) (Ioi r))
    (hF0 : Tendsto (fun t => oscBd lam g φ1 φ (ρ t)) atTop (𝓝 0))
    (hFH : Tendsto (fun t => oscBd lam (oscH g g1 φ1 φ2) φ1 φ (ρ t)) atTop (𝓝 0)) :
    (∑ k ∈ Finset.range n, ∫ t in a k..b k, g (γ k t) * γ' k t * oscE lam φ (γ k t)) +
        ∫ t in Ioi r, g (ρ t) * ρ' t * oscE lam φ (ρ t) =
      -(1 / (Complex.I * lam)) * oscBd lam g φ1 φ (P 0) +
        (1 / (Complex.I * lam)) ^ 2 * oscBd lam (oscH g g1 φ1 φ2) φ1 φ (P 0) +
        (1 / (Complex.I * lam)) ^ 2 *
          ((∑ k ∈ Finset.range n, ∫ t in a k..b k,
            oscQ g g1 g2 φ1 φ2 φ3 (γ k t) * γ' k t * oscE lam φ (γ k t)) +
            ∫ t in Ioi r, oscQ g g1 g2 φ1 φ2 φ3 (ρ t) * ρ' t * oscE lam φ (ρ t)) := by
  rw [path_ibp_twice_chain hlam n hab d hPa hPb, path_ibp_twice_ray hlam dr hint hintQ hF0 hFH, hρ]
  ring

/-- Pointwise bound of `Q`: with `‖φ'‖ ≥ m > 0`, `‖φ''‖ ≤ P₂`, `‖φ'''‖ ≤ P₃` and `‖g‖, ‖g'‖, ‖g''‖ ≤ w`,
`‖Q‖ ≤ (m⁻² + 3P₂m⁻³ + P₃m⁻³ + 3P₂²m⁻⁴)·w`. -/
theorem norm_oscQ_le {g g1 g2 φ1 φ2 φ3 : ℂ → ℂ} {z : ℂ} {m P₂ P₃ w : ℝ} (hm : 0 < m)
    (hφ1 : m ≤ ‖φ1 z‖) (hφ2 : ‖φ2 z‖ ≤ P₂) (hφ3 : ‖φ3 z‖ ≤ P₃)
    (hg : ‖g z‖ ≤ w) (hg1 : ‖g1 z‖ ≤ w) (hg2 : ‖g2 z‖ ≤ w) :
    ‖oscQ g g1 g2 φ1 φ2 φ3 z‖ ≤
      (1 / m ^ 2 + 3 * P₂ / m ^ 3 + P₃ / m ^ 3 + 3 * P₂ ^ 2 / m ^ 4) * w := by
  have hw : 0 ≤ w := (norm_nonneg _).trans hg
  have hP₂ : 0 ≤ P₂ := (norm_nonneg _).trans hφ2
  have hP₃ : 0 ≤ P₃ := (norm_nonneg _).trans hφ3
  have hn : ∀ n : ℕ, m ^ n ≤ ‖φ1 z‖ ^ n := fun n => pow_le_pow_left₀ hm.le hφ1 n
  have hpos : ∀ n : ℕ, 0 < m ^ n := fun n => pow_pos hm n
  have hdiv : ∀ (x : ℝ) (n : ℕ), 0 ≤ x → x / ‖φ1 z‖ ^ n ≤ x / m ^ n := fun x n hx =>
    div_le_div_of_nonneg_left hx (hpos n) (hn n)
  unfold oscQ
  have t1 : ‖g2 z / φ1 z ^ 2‖ ≤ w / m ^ 2 := by
    rw [norm_div, norm_pow]
    exact (div_le_div_of_nonneg_right hg2 (by positivity)).trans (hdiv w 2 hw)
  have t2 : ‖3 * g1 z * φ2 z / φ1 z ^ 3‖ ≤ 3 * w * P₂ / m ^ 3 := by
    rw [norm_div, norm_pow, norm_mul, norm_mul]
    have : ‖(3 : ℂ)‖ = 3 := by simp
    rw [this]
    calc 3 * ‖g1 z‖ * ‖φ2 z‖ / ‖φ1 z‖ ^ 3 ≤ 3 * w * P₂ / ‖φ1 z‖ ^ 3 := by
          gcongr
      _ ≤ _ := hdiv _ 3 (by positivity)
  have t3 : ‖g z * φ3 z / φ1 z ^ 3‖ ≤ w * P₃ / m ^ 3 := by
    rw [norm_div, norm_pow, norm_mul]
    calc ‖g z‖ * ‖φ3 z‖ / ‖φ1 z‖ ^ 3 ≤ w * P₃ / ‖φ1 z‖ ^ 3 := by gcongr
      _ ≤ _ := hdiv _ 3 (by positivity)
  have t4 : ‖3 * g z * φ2 z ^ 2 / φ1 z ^ 4‖ ≤ 3 * w * P₂ ^ 2 / m ^ 4 := by
    rw [norm_div, norm_pow, norm_mul, norm_mul, norm_pow]
    have : ‖(3 : ℂ)‖ = 3 := by simp
    rw [this]
    calc 3 * ‖g z‖ * ‖φ2 z‖ ^ 2 / ‖φ1 z‖ ^ 4 ≤ 3 * w * P₂ ^ 2 / ‖φ1 z‖ ^ 4 := by gcongr
      _ ≤ _ := hdiv _ 4 (by positivity)
  have hsum := norm_add_le (g2 z / φ1 z ^ 2 - 3 * g1 z * φ2 z / φ1 z ^ 3 - g z * φ3 z / φ1 z ^ 3)
    (3 * g z * φ2 z ^ 2 / φ1 z ^ 4)
  have hsum2 := norm_sub_le (g2 z / φ1 z ^ 2 - 3 * g1 z * φ2 z / φ1 z ^ 3) (g z * φ3 z / φ1 z ^ 3)
  have hsum3 := norm_sub_le (g2 z / φ1 z ^ 2) (3 * g1 z * φ2 z / φ1 z ^ 3)
  have e : (1 / m ^ 2 + 3 * P₂ / m ^ 3 + P₃ / m ^ 3 + 3 * P₂ ^ 2 / m ^ 4) * w =
      w / m ^ 2 + 3 * w * P₂ / m ^ 3 + w * P₃ / m ^ 3 + 3 * w * P₂ ^ 2 / m ^ 4 := by
    field_simp
  rw [e]
  linarith only [hsum, hsum2, hsum3, t1, t2, t3, t4]

/-- **Remainder bound.**  Class: proved.  If `‖E‖ ≤ 1` on the path (e.g. `λ > 0`, `Im φ ≥ 0`) and the pointwise
bound of `norm_oscQ_le` holds with a weight `w` along `γ`, then
`‖∫_γ QE dz‖ ≤ K ∫ w(γ(t))‖γ'(t)‖ dt`, `K = m⁻² + 3P₂m⁻³ + P₃m⁻³ + 3P₂²m⁻⁴`. -/
theorem norm_integral_oscQ_le {a b : ℝ} (hab : a ≤ b) {lam : ℝ}
    {γ γ' : ℝ → ℂ} {g g1 g2 φ φ1 φ2 φ3 : ℂ → ℂ} {m P₂ P₃ : ℝ} {w : ℂ → ℝ} (hm : 0 < m)
    (hE : ∀ t ∈ Icc a b, ‖oscE lam φ (γ t)‖ ≤ 1)
    (hφ1 : ∀ t ∈ Icc a b, m ≤ ‖φ1 (γ t)‖) (hφ2 : ∀ t ∈ Icc a b, ‖φ2 (γ t)‖ ≤ P₂)
    (hφ3 : ∀ t ∈ Icc a b, ‖φ3 (γ t)‖ ≤ P₃)
    (hg : ∀ t ∈ Icc a b, ‖g (γ t)‖ ≤ w (γ t)) (hg1 : ∀ t ∈ Icc a b, ‖g1 (γ t)‖ ≤ w (γ t))
    (hg2 : ∀ t ∈ Icc a b, ‖g2 (γ t)‖ ≤ w (γ t))
    (hwi : IntervalIntegrable (fun t => w (γ t) * ‖γ' t‖) volume a b) :
    ‖∫ t in a..b, oscQ g g1 g2 φ1 φ2 φ3 (γ t) * γ' t * oscE lam φ (γ t)‖ ≤
      (1 / m ^ 2 + 3 * P₂ / m ^ 3 + P₃ / m ^ 3 + 3 * P₂ ^ 2 / m ^ 4) *
        ∫ t in a..b, w (γ t) * ‖γ' t‖ := by
  set K : ℝ := 1 / m ^ 2 + 3 * P₂ / m ^ 3 + P₃ / m ^ 3 + 3 * P₂ ^ 2 / m ^ 4 with hK
  have hpt : ∀ t ∈ Ioc a b, ‖oscQ g g1 g2 φ1 φ2 φ3 (γ t) * γ' t * oscE lam φ (γ t)‖ ≤
      K * (w (γ t) * ‖γ' t‖) := by
    intro t ht
    have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    have hq := norm_oscQ_le (g := g) (g1 := g1) (g2 := g2) hm (hφ1 t ht') (hφ2 t ht') (hφ3 t ht')
      (hg t ht') (hg1 t ht') (hg2 t ht')
    rw [norm_mul, norm_mul]
    have hn0 := norm_nonneg (γ' t)
    have hK0 : 0 ≤ K := by
      have hp : 0 ≤ P₂ := (norm_nonneg _).trans (hφ2 t ht')
      have hp3 : 0 ≤ P₃ := (norm_nonneg _).trans (hφ3 t ht')
      rw [hK]; positivity
    have hw0 : 0 ≤ w (γ t) := (norm_nonneg _).trans (hg t ht')
    have h1 : ‖oscQ g g1 g2 φ1 φ2 φ3 (γ t)‖ * ‖γ' t‖ ≤ (K * w (γ t)) * ‖γ' t‖ :=
      mul_le_mul_of_nonneg_right hq hn0
    calc ‖oscQ g g1 g2 φ1 φ2 φ3 (γ t)‖ * ‖γ' t‖ * ‖oscE lam φ (γ t)‖
        ≤ (K * w (γ t) * ‖γ' t‖) * 1 :=
          mul_le_mul h1 (hE t ht') (norm_nonneg _) (by positivity)
      _ = K * (w (γ t) * ‖γ' t‖) := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall hpt) (hwi.const_mul K)
  rwa [intervalIntegral.integral_const_mul] at this

/-- info: 'FormalResearch.Analysis.OscIbp.path_ibp_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms path_ibp_once

/-- info: 'FormalResearch.Analysis.OscIbp.path_ibp_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms path_ibp_twice

/-- info: 'FormalResearch.Analysis.OscIbp.path_ibp_twice_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms path_ibp_twice_chain

/-- info: 'FormalResearch.Analysis.OscIbp.path_ibp_twice_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms path_ibp_twice_ray

/-- info: 'FormalResearch.Analysis.OscIbp.path_ibp_twice_chain_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms path_ibp_twice_chain_ray

/-- info: 'FormalResearch.Analysis.OscIbp.norm_oscQ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_oscQ_le

/-- info: 'FormalResearch.Analysis.OscIbp.norm_integral_oscQ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_integral_oscQ_le

end

end FormalResearch.Analysis.OscIbp
