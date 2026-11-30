module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubSecant
public import FormalResearch.ModularBootstrap.FiveTerm.UpperAmpLimitB0

/-!
# Hermitian structure of the comb remainder in the amplitude: `conj e^{F(b̄)} = e^{iθ₁}` with `θ₁` odd (`E4`; TeX 966-975)

For the comb remainder `F = Φ̃_1` of `upperCfu_comb_data` (`F(i/2) = 0`, `F(-b̄) = conj F(b)`, `Re F = 0` on the edge) the function
`G(w) = F(w + i/2)` is **odd** (identity theorem: `G(-v) = conj G(v) = -G(v)` for real `v`).  Consequently, on the amplitude chart
`‖V(s, a)‖ < 1/32`:

* `conj (e^{F(V̄ + i/2)}) = e^{-F(V + i/2)} = e^{iθ₁}`, `θ₁(s, a) = i F(V(s, a) + i/2)` (`conj_exp_F_chart`);
* `ampB δ k F ψ s a = ampB δ k 0 ψ s a · e^{iθ₁(s, a)}` (`ampB_factor`): the comb remainder multiplies the `F = 0` amplitude by a pure
  phase factor (the TeX factorisation `B_δ = B_δ^{env} e^{iθ₁}`);
* `θ₁(·, a)` is odd in `s` (`virV_neg`), holomorphic, `‖θ₁‖ ≤ M` for `‖F‖ ≤ M`, and `θ₁(s) = s ϑ₁(s²)` with `ϑ₁` holomorphic in `q`,
  `‖ϑ₁‖ ≤ M/ρ` on `‖q‖ ≤ ρ²` (`thetaChart_split`).

Class: proved.  (`ϑ₁` is holomorphic in `q` for each fixed `a`; joint holomorphy in `(q, a)` is not needed for the secant estimate of
`UpperBCSecant` and is not proved here.)
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit

/-- Identity theorem on a ball: a holomorphic function vanishing on the real diameter vanishes. -/
lemma zero_of_real_zero {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) ρ))
    (h0 : ∀ x : ℝ, |x| < ρ → f (x : ℂ) = 0) : ∀ z ∈ ball (0 : ℂ) ρ, f z = 0 := by
  have han : AnalyticOnNhd ℂ f (ball (0 : ℂ) ρ) := hf.analyticOnNhd isOpen_ball
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    have hmap : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
        rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        show (x : ℂ) ≠ 0
        exact_mod_cast hx
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), f (x : ℂ) = 0 := by
      have hnb : Ioo (-ρ) ρ ∈ 𝓝[≠] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) hρ)
      filter_upwards [hnb] with x hx
      exact h0 x (abs_lt.mpr hx)
    exact hmap.frequently hev.frequently
  intro z hz
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball (0 : ℂ) ρ).isPreconnected
    (mem_ball_self hρ) hfreq hz

/-- **`G(w) = F(w + i/2)` is odd** for a comb remainder with the Hermitian symmetry and purely imaginary values on the edge.
Class: proved. -/
theorem hermitian_odd {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)))
    (hFh : ∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b))
    (hFre : ∀ v : ℝ, |v| < 1 / 32 → (F ((v : ℂ) + Complex.I / 2)).re = 0) :
    ∀ w : ℂ, ‖w‖ < 1 / 32 → F (-w + Complex.I / 2) = -F (w + Complex.I / 2) := by
  have hmem : ∀ w : ℂ, ‖w‖ < 1 / 32 → w + Complex.I / 2 ∈ ball (Complex.I / 2) (1 / 32) := fun w hw => by
    rw [mem_ball_iff_norm, add_sub_cancel_right]; exact hw
  have hf : DifferentiableOn ℂ (fun w => F (-w + Complex.I / 2) + F (w + Complex.I / 2)) (ball (0 : ℂ) (1 / 32)) := by
    intro w hw
    have hw' : ‖w‖ < 1 / 32 := mem_ball_zero_iff.mp hw
    have h1 : DifferentiableAt ℂ F (-w + Complex.I / 2) :=
      hFd.differentiableAt (isOpen_ball.mem_nhds (by
        rw [mem_ball_iff_norm, add_sub_cancel_right, norm_neg]; exact hw'))
    have h2 : DifferentiableAt ℂ F (w + Complex.I / 2) := hFd.differentiableAt (isOpen_ball.mem_nhds (hmem w hw'))
    have h1' := h1.comp w ((differentiableAt_id.neg).add_const (Complex.I / 2))
    have h2' := h2.comp w (differentiableAt_id.add_const (Complex.I / 2))
    exact (h1'.add h2').differentiableWithinAt
  have h0 : ∀ x : ℝ, |x| < 1 / 32 → (fun w => F (-w + Complex.I / 2) + F (w + Complex.I / 2)) (x : ℂ) = 0 := by
    intro x hx
    have hxn : ‖(x : ℂ)‖ < 1 / 32 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have h1 := hFh ((x : ℂ) + Complex.I / 2) (hmem _ hxn)
    have e : -starRingEnd ℂ ((x : ℂ) + Complex.I / 2) = -(x : ℂ) + Complex.I / 2 := by
      simp only [map_add, Complex.conj_ofReal, map_div₀, Complex.conj_I, map_ofNat]
      ring
    rw [e] at h1
    have hre := hFre x hx
    have hconj : starRingEnd ℂ (F ((x : ℂ) + Complex.I / 2)) = -F ((x : ℂ) + Complex.I / 2) := by
      apply Complex.ext <;> simp [hre]
    simp only [h1, hconj]
    ring
  intro w hw
  have h : F (-w + Complex.I / 2) + F (w + Complex.I / 2) = 0 :=
    zero_of_real_zero (by norm_num : (0 : ℝ) < 1 / 32) hf h0 w (mem_ball_zero_iff.mpr hw)
  linear_combination h

/-- **The conjugated exponential of `F` on the chart.**  For `‖V‖ < 1/32`:
`conj (e^{F(conj V + i/2)}) = e^{-F(V + i/2)}`.  Class: proved. -/
theorem conj_exp_F_chart {F : ℂ → ℂ}
    (hFh : ∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b))
    (hodd : ∀ w : ℂ, ‖w‖ < 1 / 32 → F (-w + Complex.I / 2) = -F (w + Complex.I / 2)) {V : ℂ} (hV : ‖V‖ < 1 / 32) :
    starRingEnd ℂ (Complex.exp (F (starRingEnd ℂ V + Complex.I / 2))) = Complex.exp (-F (V + Complex.I / 2)) := by
  have hb := mem_ball_of_conj_chart hV
  have h1 := hFh _ hb
  have e : -starRingEnd ℂ (starRingEnd ℂ V + Complex.I / 2) = -V + Complex.I / 2 := by
    simp only [map_add, Complex.conj_conj, map_div₀, Complex.conj_I, map_ofNat]
    ring
  rw [e, hodd V hV] at h1
  rw [← Complex.exp_conj, ← h1]

/-- **The factorisation `ampB = ampB⁰ · e^{iθ₁}`** (TeX 966): the comb remainder multiplies the `F = 0` amplitude by the pure phase
`e^{-F(V + i/2)}`, on the amplitude chart `‖V(s, a)‖ < 1/32`.  Class: proved. -/
theorem ampB_factor {F : ℂ → ℂ} (δ k : ℝ) (ψ : ℂ → ℂ)
    (hFh : ∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b))
    (hodd : ∀ w : ℂ, ‖w‖ < 1 / 32 → F (-w + Complex.I / 2) = -F (w + Complex.I / 2)) {s a : ℂ}
    (hV : ‖virV s a‖ < 1 / 32) :
    ampB δ k F ψ s a = ampB δ k (fun _ => 0) ψ s a * Complex.exp (-F (virV s a + Complex.I / 2)) := by
  unfold ampB
  have hs : ∀ b : ℂ, smoothAmp F k b = smoothAmp (fun _ => (0 : ℂ)) k b * Complex.exp (F b) := by
    intro b; unfold smoothAmp; simp only [Complex.exp_zero]; ring
  rw [hs, map_mul, conj_exp_F_chart hFh hodd hV]
  ring

/-- The phase `θ₁(s, a) = i F(V(s, a) + i/2)` of the chart, so that `e^{iθ₁} = e^{-F(V + i/2)}`. -/
noncomputable def thetaChart (F : ℂ → ℂ) (s a : ℂ) : ℂ := Complex.I * F (virV s a + Complex.I / 2)

lemma exp_I_thetaChart (F : ℂ → ℂ) (s a : ℂ) :
    Complex.exp (Complex.I * thetaChart F s a) = Complex.exp (-F (virV s a + Complex.I / 2)) := by
  unfold thetaChart
  congr 1
  rw [← mul_assoc, Complex.I_mul_I]
  ring

/-- `θ₁(·, a)` is odd in `s`. -/
theorem thetaChart_neg {F : ℂ → ℂ}
    (hodd : ∀ w : ℂ, ‖w‖ < 1 / 32 → F (-w + Complex.I / 2) = -F (w + Complex.I / 2)) {s a : ℂ}
    (hV : ‖virV s a‖ < 1 / 32) : thetaChart F (-s) a = -thetaChart F s a := by
  unfold thetaChart
  rw [virV_neg, hodd _ hV]
  ring

/-- `‖θ₁‖ ≤ M` on the chart when `‖F‖ ≤ M` near `i/2`. -/
theorem norm_thetaChart_le {F : ℂ → ℂ} {M : ℝ} (hFb : ∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) {s a : ℂ}
    (hV : ‖virV s a‖ < 1 / 32) : ‖thetaChart F s a‖ ≤ M := by
  unfold thetaChart
  rw [norm_mul, Complex.norm_I, one_mul]
  exact hFb _ (by rw [mem_ball_iff_norm, add_sub_cancel_right]; exact hV)

/-- **`θ₁ = s ϑ₁(s²)`:** an odd function, holomorphic and bounded by `M` on `ball 0 r`, is `s ϑ(s²)` with `ϑ = oddPart θ` holomorphic
on `ball 0 (r²)` and `‖ϑ q‖ ≤ M/ρ` for `‖q‖ ≤ ρ²`, `0 < ρ < r`.  Class: proved. -/
theorem oddFun_split {θ : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ θ (ball (0 : ℂ) r))
    (hodd : ∀ s ∈ ball (0 : ℂ) r, θ (-s) = -θ s) (hb : ∀ s ∈ ball (0 : ℂ) r, ‖θ s‖ ≤ M) :
    DifferentiableOn ℂ (oddPart θ) (ball (0 : ℂ) (r ^ 2)) ∧
      (∀ s ∈ ball (0 : ℂ) r, θ s = s * oddPart θ (s ^ 2)) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ q : ℂ, ‖q‖ ≤ ρ ^ 2 → ‖oddPart θ q‖ ≤ M / ρ := by
  refine ⟨differentiableOn_oddPart hr hd, fun s hs => ?_, fun ρ hρ hρr q hq => norm_oddPart_le hρ hρr hd hb hq⟩
  have h := split_eq θ s
  have hse : evenPart θ (s ^ 2) = 0 := by
    rw [evenPart_sq]
    unfold evenKernel
    rw [hodd s hs]
    ring
  rw [hse, zero_add] at h
  exact h

/-- The amplitude chart: `‖V(s, a)‖ < 1/32` and `V(·, a)` is holomorphic at `s`, for `‖s‖, ‖a‖ < R`. -/
lemma exists_virV_chart : ∃ R : ℝ, 0 < R ∧ ∀ s a : ℂ, ‖s‖ < R → ‖a‖ < R →
    ‖virV s a‖ < 1 / 32 ∧ DifferentiableAt ℂ (fun t => virV t a) s := by
  obtain ⟨R₂, Dmax, hR₂, hDmax, hchart⟩ := exists_ampChart
  refine ⟨R₂, hR₂, fun s a hs ha => ?_⟩
  have hp : ‖(s, a)‖ < R₂ := by rw [Prod.norm_def, max_lt_iff]; exact ⟨hs, ha⟩
  obtain ⟨hVn, hVcd, -, -⟩ := hchart (s, a) hp
  refine ⟨hVn, ?_⟩
  have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => virV p.1 p.2) (s, a) := hVcd.differentiableAt (by simp)
  have hi : DifferentiableAt ℂ (fun t : ℂ => (t, a)) s := differentiableAt_id.prodMk (differentiableAt_const _)
  exact DifferentiableAt.comp (g := fun p : ℂ × ℂ => virV p.1 p.2) (f := fun t : ℂ => (t, a)) s hd hi

/-- `θ₁(·, a)` is holomorphic on a disc where `‖V(s, a)‖ < 1/32`. -/
theorem differentiableOn_thetaChart {F : ℂ → ℂ} {r : ℝ} {a : ℂ}
    (hFd : DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)))
    (hVd : DifferentiableOn ℂ (fun s => virV s a) (ball (0 : ℂ) r))
    (hV : ∀ s ∈ ball (0 : ℂ) r, ‖virV s a‖ < 1 / 32) :
    DifferentiableOn ℂ (fun s => thetaChart F s a) (ball (0 : ℂ) r) := by
  intro s hs
  have h1 : DifferentiableAt ℂ F (virV s a + Complex.I / 2) :=
    hFd.differentiableAt (isOpen_ball.mem_nhds (by
      rw [mem_ball_iff_norm, add_sub_cancel_right]; exact hV s hs))
  have h2 : DifferentiableAt ℂ (fun s => virV s a) s := (hVd.differentiableAt (isOpen_ball.mem_nhds hs))
  exact ((differentiableAt_const _).mul (h1.comp s (h2.add_const _))).differentiableWithinAt

/-- **`θ₁ = s ϑ₁(s²)` on the amplitude chart.**  For fixed `a`, on a disc where `‖V(s, a)‖ < 1/32`, `F` is holomorphic near `i/2` and
Hermitian/imaginary on the edge: `θ₁(·, a)` is holomorphic and odd, and `ϑ₁ = oddPart θ₁(·, a)` is holomorphic on `ball 0 (r²)` with
`‖ϑ₁‖ ≤ M/ρ` on `‖q‖ ≤ ρ²`.  Class: proved. -/
theorem thetaChart_split {F : ℂ → ℂ} {M r : ℝ} {a : ℂ} (hr : 0 < r)
    (hFd : DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32))) (hFb : ∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M)
    (hodd : ∀ w : ℂ, ‖w‖ < 1 / 32 → F (-w + Complex.I / 2) = -F (w + Complex.I / 2))
    (hVd : DifferentiableOn ℂ (fun s => virV s a) (ball (0 : ℂ) r))
    (hV : ∀ s ∈ ball (0 : ℂ) r, ‖virV s a‖ < 1 / 32) :
    DifferentiableOn ℂ (oddPart (fun s => thetaChart F s a)) (ball (0 : ℂ) (r ^ 2)) ∧
      (∀ s ∈ ball (0 : ℂ) r, thetaChart F s a = s * oddPart (fun s => thetaChart F s a) (s ^ 2)) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ q : ℂ, ‖q‖ ≤ ρ ^ 2 → ‖oddPart (fun s => thetaChart F s a) q‖ ≤ M / ρ :=
  oddFun_split hr (differentiableOn_thetaChart hFd hVd hV) (fun s hs => thetaChart_neg hodd (hV s hs))
    (fun s hs => norm_thetaChart_le hFb (hV s hs))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.hermitian_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hermitian_odd

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampB_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampB_factor

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.thetaChart_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thetaChart_split

end FormalResearch.ModularBootstrap.FiveTerm
