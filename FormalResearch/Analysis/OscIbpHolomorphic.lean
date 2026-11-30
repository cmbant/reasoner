module

public import FormalResearch.Analysis.OscIbpComplexPath
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Double integration by parts for holomorphic data: Cauchy bounds and the tail theorem

Generic helper (C11 tail beyond `±u₁`, `cts:regI-vdC`).  **Proved.**  Builds on `OscIbpComplexPath`.

* `PathData.of_holomorphic`: for `g, φ` holomorphic on an open `U ⊇` path, all `PathData` hypotheses hold with
  `g' = deriv g`, `g'' = deriv (deriv g)`, `φ' = deriv φ`, … .
* `norm_deriv_deriv_le_of_closedBall`: Cauchy estimates `‖g'(z)‖ ≤ B/r`, `‖g''(z)‖ ≤ B/r²` from `‖g‖ ≤ B` on
  `closedBall z (2r) ⊆ U`; `cauchy_weighted_bounds`: with an exponential weight.
* `osc_tail_theorem`: a chain of `C¹` paths `P_0 → … → P_n` followed by a ray `P_n + t`, `t ≥ 0`, with `Im φ ≥ 0`,
  `‖φ'‖ ≥ m`, bounded `φ'', φ'''`, and `‖g^{(j)}‖ ≤ w(z)` (`j ≤ 2`, `w` integrable and decaying along the ray):
  `∫_{chain ∪ ray} g e^{iλφ} dz = -(iλ)⁻¹[g/φ' E](P_0) + (iλ)⁻²[(g/φ')'/φ' E](P_0) + R`,
  `‖R‖ ≤ λ⁻² K (Σ_k ∫_{γ_k} w|dz| + ∫_ray w)`; all junction terms (the corner `P_n` between the last path and the ray
  included) cancel.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Interval

namespace FormalResearch.Analysis.OscIbp

noncomputable section

/-- `PathData` for holomorphic `g, φ` on an open set containing the path. -/
theorem PathData.of_holomorphic {T : Set ℝ} {U : Set ℂ} (hU : IsOpen U) {γ γ' : ℝ → ℂ} {g φ : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hφ : DifferentiableOn ℂ φ U)
    (hγ : ∀ t ∈ T, HasDerivAt γ (γ' t) t) (cγ' : ContinuousOn γ' T)
    (hγU : ∀ t ∈ T, γ t ∈ U) (hne : ∀ t ∈ T, deriv φ (γ t) ≠ 0) :
    PathData T γ γ' g (deriv g) (deriv (deriv g)) φ (deriv φ) (deriv (deriv φ))
      (deriv (deriv (deriv φ))) := by
  have hg1 := hg.deriv hU
  have hg2 := hg1.deriv hU
  have hφ1 := hφ.deriv hU
  have hφ2 := hφ1.deriv hU
  have hφ3 := hφ2.deriv hU
  have hd : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f U → ∀ t ∈ T, HasDerivAt f (deriv f (γ t)) (γ t) :=
    fun hf t ht => (hf.differentiableAt (hU.mem_nhds (hγU t ht))).hasDerivAt
  have hc : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f U → ContinuousOn (fun t => f (γ t)) T :=
    fun hf => hf.continuousOn.comp (fun t ht => (hγ t ht).continuousAt.continuousWithinAt) hγU
  exact ⟨hγ, cγ', hd hg, hd hg1, hd hφ, hd hφ1, hd hφ2, hne, hc hg2, hc hφ3⟩

/-- Cauchy estimates for the first two derivatives from a sup bound on `closedBall z (2r) ⊆ U`. -/
theorem norm_deriv_deriv_le_of_closedBall {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) {z : ℂ} {r B : ℝ} (hr : 0 < r) (hsub : closedBall z (2 * r) ⊆ U)
    (hB : ∀ w ∈ closedBall z (2 * r), ‖g w‖ ≤ B) :
    ‖deriv g z‖ ≤ B / r ∧ ‖deriv (deriv g) z‖ ≤ B / r / r := by
  have hfirst : ∀ w ∈ closedBall z r, ‖deriv g w‖ ≤ B / r := by
    intro w hw
    have hsub' : closedBall w r ⊆ closedBall z (2 * r) := by
      intro y hy
      rw [mem_closedBall] at hy hw ⊢
      calc dist y z ≤ dist y w + dist w z := dist_triangle _ _ _
        _ ≤ r + r := add_le_add hy hw
        _ = 2 * r := by ring
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hg.diffContOnCl_ball (hsub'.trans hsub))
      (fun y hy => hB y (hsub' (sphere_subset_closedBall hy)))
  refine ⟨hfirst z (mem_closedBall_self hr.le), ?_⟩
  have hsub1 : closedBall z r ⊆ U :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    ((hg.deriv hU).diffContOnCl_ball hsub1)
    (fun y hy => hfirst y (sphere_subset_closedBall hy))

/-- Cauchy bounds from an exponential weight: if `‖g w‖ ≤ C e^{-κ Re w}` on `closedBall z (2r) ⊆ U`, then with
`W = C e^{2κr} e^{-κ Re z}`: `‖g z‖ ≤ W`, `‖g' z‖ ≤ W/r`, `‖g'' z‖ ≤ W/r/r`. -/
theorem cauchy_weighted_bounds {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) {z : ℂ} {r C κ : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hsub : closedBall z (2 * r) ⊆ U)
    (hB : ∀ w ∈ closedBall z (2 * r), ‖g w‖ ≤ C * Real.exp (-κ * w.re)) :
    ‖g z‖ ≤ C * Real.exp (2 * κ * r) * Real.exp (-κ * z.re) ∧
      ‖deriv g z‖ ≤ C * Real.exp (2 * κ * r) * Real.exp (-κ * z.re) / r ∧
      ‖deriv (deriv g) z‖ ≤ C * Real.exp (2 * κ * r) * Real.exp (-κ * z.re) / r / r := by
  have hbd : ∀ w ∈ closedBall z (2 * r),
      ‖g w‖ ≤ C * Real.exp (2 * κ * r) * Real.exp (-κ * z.re) := by
    intro w hw
    refine (hB w hw).trans ?_
    have hdist : |w.re - z.re| ≤ 2 * r := by
      have := Complex.abs_re_le_norm (w - z)
      rw [mem_closedBall, Complex.dist_eq] at hw
      simpa only [Complex.sub_re] using this.trans hw
    have hle : -κ * w.re ≤ 2 * κ * r + -κ * z.re := by
      have h1 := (abs_le.mp hdist).1
      nlinarith only [mul_le_mul_of_nonneg_left h1 hκ]
    calc C * Real.exp (-κ * w.re) ≤ C * Real.exp (2 * κ * r + -κ * z.re) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hC
      _ = _ := by rw [Real.exp_add]; ring
  obtain ⟨h1, h2⟩ := norm_deriv_deriv_le_of_closedBall hU hg hr hsub hbd
  exact ⟨hbd z (mem_closedBall_self (by linarith)), h1, h2⟩

/-- `‖e^{iλφ}‖ ≤ 1` when `λ ≥ 0` and `Im φ ≥ 0`. -/
theorem norm_oscE_le_one {lam : ℝ} (hlam : 0 ≤ lam) {φ : ℂ → ℂ} {z : ℂ} (h : 0 ≤ (φ z).im) :
    ‖oscE lam φ z‖ ≤ 1 := by
  unfold oscE
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith only [mul_nonneg hlam h]

/-- Bound of the first boundary functional. -/
theorem norm_oscBd_le {lam : ℝ} {g φ1 φ : ℂ → ℂ} {z : ℂ} {m W : ℝ} (hm : 0 < m)
    (hφ1 : m ≤ ‖φ1 z‖) (hg : ‖g z‖ ≤ W) (hE : ‖oscE lam φ z‖ ≤ 1) :
    ‖oscBd lam g φ1 φ z‖ ≤ W / m := by
  unfold oscBd
  rw [norm_mul, norm_div]
  have h0 : 0 ≤ W := (norm_nonneg _).trans hg
  calc ‖g z‖ / ‖φ1 z‖ * ‖oscE lam φ z‖ ≤ (W / m) * 1 := by
        apply mul_le_mul _ hE (norm_nonneg _) (by positivity)
        exact (div_le_div_of_nonneg_right hg (hm.trans_le hφ1).le).trans
          (div_le_div_of_nonneg_left h0 hm hφ1)
    _ = W / m := mul_one _

/-- Bound of `H = (g/φ')'`. -/
theorem norm_oscH_le {g g1 φ1 φ2 : ℂ → ℂ} {z : ℂ} {m P₂ w : ℝ} (hm : 0 < m)
    (hφ1 : m ≤ ‖φ1 z‖) (hφ2 : ‖φ2 z‖ ≤ P₂) (hg : ‖g z‖ ≤ w) (hg1 : ‖g1 z‖ ≤ w) :
    ‖oscH g g1 φ1 φ2 z‖ ≤ w / m + w * P₂ / m ^ 2 := by
  have hw : 0 ≤ w := (norm_nonneg _).trans hg
  have hP : 0 ≤ P₂ := (norm_nonneg _).trans hφ2
  have hpos : 0 < ‖φ1 z‖ := hm.trans_le hφ1
  have e : oscH g g1 φ1 φ2 z = g1 z / φ1 z - g z * φ2 z / φ1 z ^ 2 := by
    unfold oscH
    have : φ1 z ≠ 0 := norm_pos_iff.mp hpos
    field_simp
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div]
    exact (div_le_div_of_nonneg_right hg1 hpos.le).trans (div_le_div_of_nonneg_left hw hm hφ1)
  · rw [norm_div, norm_pow, norm_mul]
    calc ‖g z‖ * ‖φ2 z‖ / ‖φ1 z‖ ^ 2 ≤ w * P₂ / ‖φ1 z‖ ^ 2 := by gcongr
      _ ≤ w * P₂ / m ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hm.le hφ1 2)

/-- **Tail theorem.**  Class: proved.  Let `g, φ` be holomorphic on an open `U`, `λ > 0`, and `γ_0, …, γ_{n-1}` be
`C¹` paths (`γ_k : [a_k, b_k] → S`) joined at `P_0, …, P_n`, followed by the ray `P_n + t` (`t ≥ 0`) inside
`S ⊆ U`.  Suppose on `S`: `Im φ ≥ 0`, `‖φ'‖ ≥ m > 0`, `‖φ''‖ ≤ P₂`, `‖φ'''‖ ≤ P₃`, `‖g‖, ‖g'‖, ‖g''‖ ≤ w`, with
`w` integrable along the paths and the ray and `w(P_n + t) → 0`.  Then
`Σ_k ∫_{γ_k} gE dz + ∫_{ray} gE dz = -(iλ)⁻¹ F_g(P_0) + (iλ)⁻² F_H(P_0) + R`, `F_g = gE/φ'`, `F_H = HE/φ'`,
`H = (g/φ')'`, `‖R‖ ≤ λ⁻² K (Σ_k ∫_{γ_k} w|dz| + ∫_ray w)`, `K = m⁻² + 3P₂m⁻³ + P₃m⁻³ + 3P₂²m⁻⁴`.
No term at any interior junction survives, in particular none at the corner `P_n` between the last path and the
ray. -/
theorem osc_tail_theorem {lam : ℝ} (hlam : 0 < lam) {U : Set ℂ} (hU : IsOpen U) {g φ : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hφ : DifferentiableOn ℂ φ U) (n : ℕ)
    {a b : ℕ → ℝ} {γ γ' : ℕ → ℝ → ℂ} {P : ℕ → ℂ}
    (hab : ∀ k < n, a k ≤ b k)
    (hγ : ∀ k < n, ∀ t ∈ Icc (a k) (b k), HasDerivAt (γ k) (γ' k t) t)
    (cγ' : ∀ k < n, ContinuousOn (γ' k) (Icc (a k) (b k)))
    (hPa : ∀ k < n, γ k (a k) = P k) (hPb : ∀ k < n, γ k (b k) = P (k + 1))
    {S : Set ℂ} (hSU : S ⊆ U)
    (hγS : ∀ k < n, ∀ t ∈ Icc (a k) (b k), γ k t ∈ S) (hrS : ∀ t : ℝ, 0 ≤ t → P n + (t : ℂ) ∈ S)
    {m P₂ P₃ : ℝ} {w : ℂ → ℝ} (hm : 0 < m)
    (hIm : ∀ z ∈ S, 0 ≤ (φ z).im)
    (hφ1 : ∀ z ∈ S, m ≤ ‖deriv φ z‖) (hφ2 : ∀ z ∈ S, ‖deriv (deriv φ) z‖ ≤ P₂)
    (hφ3 : ∀ z ∈ S, ‖deriv (deriv (deriv φ)) z‖ ≤ P₃)
    (hg0 : ∀ z ∈ S, ‖g z‖ ≤ w z) (hg1 : ∀ z ∈ S, ‖deriv g z‖ ≤ w z)
    (hg2 : ∀ z ∈ S, ‖deriv (deriv g) z‖ ≤ w z)
    (hwi : ∀ k < n, IntervalIntegrable (fun t => w (γ k t) * ‖γ' k t‖) volume (a k) (b k))
    (hwr : IntegrableOn (fun t : ℝ => w (P n + (t : ℂ))) (Ioi 0))
    (hw0 : Tendsto (fun t : ℝ => w (P n + (t : ℂ))) atTop (𝓝 0)) :
    ∃ R : ℂ,
      (∑ k ∈ Finset.range n, ∫ t in a k..b k, g (γ k t) * γ' k t * oscE lam φ (γ k t)) +
          ∫ t in Ioi (0 : ℝ), g (P n + (t : ℂ)) * oscE lam φ (P n + (t : ℂ)) =
        -(1 / (Complex.I * lam)) * oscBd lam g (deriv φ) φ (P 0) +
          (1 / (Complex.I * lam)) ^ 2 *
            oscBd lam (oscH g (deriv g) (deriv φ) (deriv (deriv φ))) (deriv φ) φ (P 0) + R ∧
      ‖R‖ ≤ (1 / lam ^ 2) *
        ((1 / m ^ 2 + 3 * P₂ / m ^ 3 + P₃ / m ^ 3 + 3 * P₂ ^ 2 / m ^ 4) *
          ((∑ k ∈ Finset.range n, ∫ t in a k..b k, w (γ k t) * ‖γ' k t‖) +
            ∫ t in Ioi (0 : ℝ), w (P n + (t : ℂ)))) := by
  set K : ℝ := 1 / m ^ 2 + 3 * P₂ / m ^ 3 + P₃ / m ^ 3 + 3 * P₂ ^ 2 / m ^ 4 with hK
  have hne : ∀ z ∈ S, deriv φ z ≠ 0 := fun z hz =>
    norm_pos_iff.mp (hm.trans_le (hφ1 z hz))
  have hE : ∀ z ∈ S, ‖oscE lam φ z‖ ≤ 1 := fun z hz => norm_oscE_le_one hlam.le (hIm z hz)
  have hw0' : ∀ z ∈ S, 0 ≤ w z := fun z hz => (norm_nonneg _).trans (hg0 z hz)
  have hP₂ : 0 ≤ P₂ := (norm_nonneg _).trans (hφ2 (P n + ((0 : ℝ) : ℂ)) (hrS 0 le_rfl))
  have hP₃ : 0 ≤ P₃ := (norm_nonneg _).trans (hφ3 (P n + ((0 : ℝ) : ℂ)) (hrS 0 le_rfl))
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  -- path data
  have dk : ∀ k < n, PathData (Icc (a k) (b k)) (γ k) (γ' k) g (deriv g) (deriv (deriv g)) φ (deriv φ)
      (deriv (deriv φ)) (deriv (deriv (deriv φ))) := fun k hk =>
    PathData.of_holomorphic hU hg hφ (hγ k hk) (cγ' k hk)
      (fun t ht => hSU (hγS k hk t ht)) (fun t ht => hne _ (hγS k hk t ht))
  set ρ : ℝ → ℂ := fun t => P n + (t : ℂ) with hρ
  have hρd : ∀ t : ℝ, HasDerivAt ρ ((fun _ => (1 : ℂ)) t) t := fun t => by
    exact ((hasDerivAt_id (t : ℂ)).const_add (P n)).comp_ofReal
  have dr : PathData (Ici (0 : ℝ)) ρ (fun _ => (1 : ℂ)) g (deriv g) (deriv (deriv g)) φ (deriv φ)
      (deriv (deriv φ)) (deriv (deriv (deriv φ))) :=
    PathData.of_holomorphic hU hg hφ (fun t _ => hρd t) continuousOn_const
      (fun t ht => hSU (hrS t ht)) (fun t ht => hne _ (hrS t ht))
  have hρ0 : ρ 0 = P n := by simp [hρ]
  -- continuity of the ray integrands on `Ici 0`
  have cg : ContinuousOn (fun t => g (ρ t)) (Ici 0) := fun t ht =>
    (((dr.hg t ht).continuousAt).comp (dr.hγ t ht).continuousAt).continuousWithinAt
  have cE : ContinuousOn (fun t => oscE lam φ (ρ t)) (Ici 0) := fun t ht =>
    ((Complex.continuous_exp.continuousAt.comp
      ((continuousAt_const.mul ((dr.hφ t ht).continuousAt.comp (dr.hγ t ht).continuousAt))))
      ).continuousWithinAt
  have cQ : ContinuousOn (fun t => oscQ g (deriv g) (deriv (deriv g)) (deriv φ) (deriv (deriv φ))
      (deriv (deriv (deriv φ))) (ρ t)) (Ici 0) := by
    have c1 : ContinuousOn (fun t => deriv g (ρ t)) (Ici 0) := fun t ht =>
      (((dr.hg1 t ht).continuousAt).comp (dr.hγ t ht).continuousAt).continuousWithinAt
    have c2 := dr.cg2
    have cp1 : ContinuousOn (fun t => deriv φ (ρ t)) (Ici 0) := fun t ht =>
      (((dr.hφ1 t ht).continuousAt).comp (dr.hγ t ht).continuousAt).continuousWithinAt
    have cp2 : ContinuousOn (fun t => deriv (deriv φ) (ρ t)) (Ici 0) := fun t ht =>
      (((dr.hφ2 t ht).continuousAt).comp (dr.hγ t ht).continuousAt).continuousWithinAt
    have cp3 := dr.cφ3
    have hn : ∀ n : ℕ, ∀ t ∈ Ici (0 : ℝ), deriv φ (ρ t) ^ n ≠ 0 := fun n t ht => pow_ne_zero n (dr.hne t ht)
    have hn1 := dr.hne
    unfold oscQ
    have h3 : ContinuousOn (fun _ : ℝ => (3 : ℂ)) (Ici 0) := continuousOn_const
    exact (((c2.div (cp1.pow 2) (hn 2)).sub (((h3.mul c1).mul cp2).div (cp1.pow 3) (hn 3))).sub
      ((cg.mul cp3).div (cp1.pow 3) (hn 3))).add
      (((h3.mul cg).mul (cp2.pow 2)).div (cp1.pow 4) (hn 4))
  -- integrability on the ray
  have hint : IntegrableOn (fun t => g (ρ t) * (fun _ => (1 : ℂ)) t * oscE lam φ (ρ t)) (Ioi 0) := by
    refine Integrable.mono' hwr ?_ ?_
    · exact (((cg.mul continuousOn_const).mul cE).mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : (0 : ℝ) ≤ t := le_of_lt ht
      simp only [norm_mul, mul_one]
      calc ‖g (ρ t)‖ * ‖oscE lam φ (ρ t)‖ ≤ w (ρ t) * 1 :=
            mul_le_mul (hg0 _ (hrS t ht')) (hE _ (hrS t ht')) (norm_nonneg _) (hw0' _ (hrS t ht'))
        _ = w (ρ t) := mul_one _
  have hintQ : IntegrableOn (fun t => oscQ g (deriv g) (deriv (deriv g)) (deriv φ) (deriv (deriv φ))
      (deriv (deriv (deriv φ))) (ρ t) * (fun _ => (1 : ℂ)) t * oscE lam φ (ρ t)) (Ioi 0) := by
    refine Integrable.mono' (hwr.const_mul K) ?_ ?_
    · exact (((cQ.mul continuousOn_const).mul cE).mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : (0 : ℝ) ≤ t := le_of_lt ht
      have hz := hrS t ht'
      have hq := norm_oscQ_le (g := g) (g1 := deriv g) (g2 := deriv (deriv g)) hm (hφ1 _ hz)
        (hφ2 _ hz) (hφ3 _ hz) (hg0 _ hz) (hg1 _ hz) (hg2 _ hz)
      simp only [norm_mul, mul_one]
      calc ‖oscQ g (deriv g) (deriv (deriv g)) (deriv φ) (deriv (deriv φ)) (deriv (deriv (deriv φ))) (ρ t)‖ *
            ‖oscE lam φ (ρ t)‖ ≤ (K * w (ρ t)) * 1 :=
            mul_le_mul hq (hE _ hz) (norm_nonneg _) (mul_nonneg hK0 (hw0' _ hz))
        _ = K * w (ρ t) := mul_one _
  -- decay of the boundary functionals
  have hF0 : Tendsto (fun t => oscBd lam g (deriv φ) φ (ρ t)) atTop (𝓝 0) := by
    have := hw0.div_const m
    rw [zero_div] at this
    refine squeeze_zero_norm' ?_ this
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact norm_oscBd_le hm (hφ1 _ (hrS t ht)) (hg0 _ (hrS t ht)) (hE _ (hrS t ht))
  have hFH : Tendsto (fun t => oscBd lam (oscH g (deriv g) (deriv φ) (deriv (deriv φ))) (deriv φ) φ (ρ t))
      atTop (𝓝 0) := by
    have := (hw0.mul_const (1 / m + P₂ / m ^ 2)).div_const m
    simp only [zero_mul, zero_div] at this
    refine squeeze_zero_norm' ?_ this
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hz := hrS t ht
    have hH := norm_oscH_le (g := g) (g1 := deriv g) (φ2 := deriv (deriv φ)) hm (hφ1 _ hz) (hφ2 _ hz)
      (hg0 _ hz) (hg1 _ hz)
    have e : w (ρ t) / m + w (ρ t) * P₂ / m ^ 2 = w (ρ t) * (1 / m + P₂ / m ^ 2) := by ring
    exact norm_oscBd_le hm (hφ1 _ hz) (e ▸ hH) (hE _ hz)
  have key := path_ibp_twice_chain_ray hlam.ne' n hab dk hPa hPb dr hρ0 hint hintQ hF0 hFH
  simp only [mul_one] at key
  refine ⟨(1 / (Complex.I * lam)) ^ 2 *
    ((∑ k ∈ Finset.range n, ∫ t in a k..b k,
        oscQ g (deriv g) (deriv (deriv g)) (deriv φ) (deriv (deriv φ)) (deriv (deriv (deriv φ))) (γ k t) *
          γ' k t * oscE lam φ (γ k t)) +
      ∫ t in Ioi (0 : ℝ), oscQ g (deriv g) (deriv (deriv g)) (deriv φ) (deriv (deriv φ))
        (deriv (deriv (deriv φ))) (ρ t) * oscE lam φ (ρ t)), key, ?_⟩
  -- norm bound
  have hnorm2 : ‖(1 / (Complex.I * (lam : ℂ))) ^ 2‖ = 1 / lam ^ 2 := by
    rw [norm_pow, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hlam.le]
    simp
  have hchain : ∀ k ∈ Finset.range n, ‖∫ t in a k..b k,
      oscQ g (deriv g) (deriv (deriv g)) (deriv φ) (deriv (deriv φ)) (deriv (deriv (deriv φ))) (γ k t) *
        γ' k t * oscE lam φ (γ k t)‖ ≤ K * ∫ t in a k..b k, w (γ k t) * ‖γ' k t‖ := by
    intro k hk'
    have hk := Finset.mem_range.mp hk'
    exact norm_integral_oscQ_le (hab k hk) hm (fun t ht => hE _ (hγS k hk t ht))
      (fun t ht => hφ1 _ (hγS k hk t ht)) (fun t ht => hφ2 _ (hγS k hk t ht))
      (fun t ht => hφ3 _ (hγS k hk t ht)) (fun t ht => hg0 _ (hγS k hk t ht))
      (fun t ht => hg1 _ (hγS k hk t ht)) (fun t ht => hg2 _ (hγS k hk t ht)) (hwi k hk)
  have hray : ‖∫ t in Ioi (0 : ℝ), oscQ g (deriv g) (deriv (deriv g)) (deriv φ) (deriv (deriv φ))
      (deriv (deriv (deriv φ))) (ρ t) * oscE lam φ (ρ t)‖ ≤ K * ∫ t in Ioi (0 : ℝ), w (ρ t) := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hwr.const_mul K) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hz := hrS t (le_of_lt ht)
    have hq := norm_oscQ_le (g := g) (g1 := deriv g) (g2 := deriv (deriv g)) hm (hφ1 _ hz)
      (hφ2 _ hz) (hφ3 _ hz) (hg0 _ hz) (hg1 _ hz) (hg2 _ hz)
    rw [norm_mul]
    calc ‖oscQ g (deriv g) (deriv (deriv g)) (deriv φ) (deriv (deriv φ)) (deriv (deriv (deriv φ))) (ρ t)‖ *
          ‖oscE lam φ (ρ t)‖ ≤ (K * w (ρ t)) * 1 :=
          mul_le_mul hq (hE _ hz) (norm_nonneg _) (mul_nonneg hK0 (hw0' _ hz))
      _ = K * w (ρ t) := mul_one _
  rw [norm_mul, hnorm2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hchain)) hray).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  ring

/-- info: 'FormalResearch.Analysis.OscIbp.osc_tail_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms osc_tail_theorem

/-- info: 'FormalResearch.Analysis.OscIbp.cauchy_weighted_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_weighted_bounds

end

end FormalResearch.Analysis.OscIbp
