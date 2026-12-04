module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Chart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Main
public import FormalResearch.ModularBootstrap.FiveTerm.UpperFexactOf

/-!
# FIVE-U package E7, part 4: `Ψ_δ` across `τ = 0` (the tip lobe) and `σ̂' > 0` on `[ξ_* - r, ξ_* + 1]`

From `E0 (ii)` (the holomorphic extension `Ψ_c` of `Ψ_δ` on `|τ| < τ_0`, `‖Ψ_c‖ ≤ C`) we get, uniformly in `δ ∈ (0,1/4)`:
`Ψ_δ` is continuous on `(-τ_0, ∞)`, differentiable on `|τ| < τ_0/2` with `|Ψ_δ'| ≤ 2C/τ_0` (Cauchy).  With
`τ' ≥ 1/2` near `ξ_*` this gives `τ̂' = τ'(1 + Ψ_δ'(τ)/c) > 0` on the lobe and the tip, and the earlier jet gives it up to
`ξ_* + 1`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- **`Ψ_δ` near `0`, abstract form**: if for every `δ ∈ (0, 1/4)` the real function `ψ δ` is continuous on `τ > 0` and
agrees on `|τ| < τ_0` with the restriction of a holomorphic `Ψ_c` on `ball 0 τ_0` with `‖Ψ_c‖ ≤ C`, then `ψ δ` is continuous on
`(-τ_0, ∞)` and differentiable on `|τ| < τ_0/2` with `|ψ δ'| ≤ 2C/τ_0`.  Instances: `psiDelta` (Virasoro, `psiDelta_near_zero`) and
`psiDeltaOf D` (`psiDeltaOf_near_zero`). -/
theorem psi_near_zero_of_ext {ψ : ℝ → ℝ → ℝ} {τ0 C : ℝ} (hτ0 : 0 < τ0)
    (hcont : ∀ δ τ : ℝ, 0 < τ → ContinuousAt (ψ δ) τ)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∃ Ψc : ℂ → ℂ, DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0) ∧
      (∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (ψ δ τ : ℂ)) ∧ ∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ C)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ContinuousOn (ψ δ) (Ioi (-τ0)) ∧
      ∀ τ : ℝ, |τ| < τ0 / 2 → ∃ d : ℝ, HasDerivAt (ψ δ) d τ ∧ |d| ≤ 2 * C / τ0 := by
  obtain ⟨Ψc, hdiff, hreal, hbd⟩ := h δ hδ0 hδ1
  have hder : ∀ τ : ℝ, |τ| < τ0 → HasDerivAt (ψ δ) (deriv Ψc (τ : ℂ)).re τ := by
    intro τ hτ
    have hmem : (τ : ℂ) ∈ ball (0 : ℂ) τ0 := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hτ
    have hd : HasDerivAt Ψc (deriv Ψc (τ : ℂ)) (τ : ℂ) :=
      ((hdiff.differentiableAt (isOpen_ball.mem_nhds hmem))).hasDerivAt
    have h1 := hd.real_of_complex
    have heq : (fun x : ℝ => (Ψc (x : ℂ)).re) =ᶠ[𝓝 τ] ψ δ := by
      have : ∀ᶠ x in 𝓝 τ, |x| < τ0 := by
        have : IsOpen {x : ℝ | |x| < τ0} := isOpen_lt continuous_abs continuous_const
        exact this.mem_nhds hτ
      filter_upwards [this] with x hx
      rw [hreal x hx, Complex.ofReal_re]
    exact h1.congr_of_eventuallyEq heq.symm
  refine ⟨?_, fun τ hτ => ⟨(deriv Ψc (τ : ℂ)).re, hder τ (by linarith [(abs_lt.1 hτ).1]) , ?_⟩⟩
  · intro τ hτ
    rcases lt_or_ge 0 τ with h0 | h0
    · exact (hcont δ τ h0).continuousWithinAt
    · have : |τ| < τ0 := by
        rw [abs_lt]; constructor <;> [linarith [mem_Ioi.1 hτ]; linarith]
      exact (hder τ this).continuousAt.continuousWithinAt
  · have hR : 0 < τ0 / 2 := by positivity
    have hsub : closedBall (τ : ℂ) (τ0 / 2) ⊆ ball (0 : ℂ) τ0 := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball, dist_zero_right]
      calc ‖z‖ = ‖(z - τ) + τ‖ := by ring_nf
        _ ≤ ‖z - τ‖ + ‖(τ : ℂ)‖ := norm_add_le _ _
        _ < τ0 := by
          rw [Complex.norm_real, Real.norm_eq_abs]; linarith [(abs_lt.1 hτ).1]
    have hdc : DiffContOnCl ℂ Ψc (ball (τ : ℂ) (τ0 / 2)) :=
      (hdiff.mono (by rwa [closure_ball _ hR.ne'])).diffContOnCl
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdc (C := C)
      (fun z hz => hbd z (hsub (sphere_subset_closedBall hz)))
    calc |(deriv Ψc (τ : ℂ)).re| ≤ ‖deriv Ψc (τ : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ C / (τ0 / 2) := this
      _ = 2 * C / τ0 := by field_simp

/-- **`Ψ_δ^{(D)}` near `0`** (over `D : OuterTipDatum`, from `E0Of D`): continuity of `psiDeltaOf D δ` on `(-τ_0, ∞)` and a derivative
of size `≤ M` on `|τ| < τ_0/2`, uniformly in `δ`.  Class: proved (input: `E0Of D`). -/
theorem psiDeltaOf_near_zero (D : OuterTipDatum) (h : UpperE0.E0Of D) :
    ∃ τ0 M : ℝ, 0 < τ0 ∧ 0 < M ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ContinuousOn (UpperE0.psiDeltaOf D δ) (Ioi (-τ0)) ∧
        ∀ τ : ℝ, |τ| < τ0 / 2 → ∃ d : ℝ, HasDerivAt (UpperE0.psiDeltaOf D δ) d τ ∧ |d| ≤ M := by
  obtain ⟨-, τ0, C, hτ0, hC, h⟩ := h
  exact ⟨τ0, 2 * C / τ0, hτ0, by positivity, fun δ hδ0 hδ1 =>
    psi_near_zero_of_ext hτ0 (fun δ τ hτ => (UpperE0.psiDeltaOf_hasDerivAt D δ hτ).1.continuousAt)
      (fun δ hδ0 hδ1 => by
        obtain ⟨⟨Ψc, hdiff, hreal, hbd, -⟩, -⟩ := h δ hδ0 hδ1
        exact ⟨Ψc, hdiff, hreal, hbd⟩) hδ0 hδ1⟩

/-- **`Ψ_δ` near `0`**: continuity on `(-τ_0, ∞)` and a derivative of size `≤ M` on `|τ| < τ_0/2`, uniformly in `δ`
(Virasoro instance of `psi_near_zero_of_ext`). -/
theorem psiDelta_near_zero : ∃ τ0 M : ℝ, 0 < τ0 ∧ 0 < M ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    ContinuousOn (psiDelta δ) (Ioi (-τ0)) ∧
      ∀ τ : ℝ, |τ| < τ0 / 2 → ∃ d : ℝ, HasDerivAt (psiDelta δ) d τ ∧ |d| ≤ M := by
  obtain ⟨-, τ0, C, hτ0, hC, h⟩ := FormalResearch.ModularBootstrap.FiveTerm.UpperE0.e0
  exact ⟨τ0, 2 * C / τ0, hτ0, by positivity, fun δ hδ0 hδ1 =>
    psi_near_zero_of_ext hτ0
      (fun δ τ hτ => (FormalResearch.ModularBootstrap.FiveTerm.UpperE0.psiDelta_hasDerivAt δ hτ).1.continuousAt)
      (fun δ hδ0 hδ1 => by
        obtain ⟨⟨Ψc, hdiff, hreal, hbd, -⟩, -⟩ := h δ hδ0 hδ1
        exact ⟨Ψc, hdiff, hreal, hbd⟩) hδ0 hδ1⟩

/-- Near the tip: `|τ| < τ_0/2` and `τ' ≥ 1/2` on `|x - ξ_*| ≤ ρ`, `ρ > 0`, `ρ < ξ_*`. -/
lemma langerTau_near_tip {τ0 : ℝ} (hτ0 : 0 < τ0) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ x : ℝ, |x - xiStar| ≤ ρ →
    |langerTau x| < τ0 / 2 ∧ 1 / 2 ≤ deriv langerTau x := by
  have hxs := xiStar_pos
  have h1 : ContinuousAt langerTau xiStar :=
    (contDiffOn_langerTau 1).continuousOn.continuousAt (Ioi_mem_nhds hxs)
  have h2 : ContinuousAt (deriv langerTau) xiStar :=
    ((contDiffOn_langerTau 1).continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).continuousAt (Ioi_mem_nhds hxs)
  have e1 : ∀ᶠ x in 𝓝 xiStar, |langerTau x| < τ0 / 2 := by
    have := h1.eventually (Metric.ball_mem_nhds (langerTau xiStar) (half_pos hτ0))
    filter_upwards [this] with x hx
    rw [Real.dist_eq, langerTau_xiStar, sub_zero] at hx; exact hx
  have e2 : ∀ᶠ x in 𝓝 xiStar, 1 / 2 ≤ deriv langerTau x := by
    have := h2.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < deriv langerTau xiStar by
      rw [deriv_langerTau_xiStar]; norm_num))
    filter_upwards [this] with x hx using hx.le
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and e2)
  refine ⟨min (ε / 2) (xiStar / 2), by positivity, by
    have := min_le_right (ε / 2) (xiStar / 2); linarith, fun x hx => hball x ?_⟩
  rw [mem_ball, Real.dist_eq]
  have := min_le_left (ε / 2) (xiStar / 2)
  linarith

/-- **`τ̂^{(D)}' ≥ 1/4` on `[ξ_* - r_1, ξ_* + 1]`** over `D : OuterTipDatum`, including the tip lobe `x < ξ_*` (`FIVE-W` U9). -/
theorem tauHatOf_deriv_quarter (D : OuterTipDatum) (P : CutoffParams) : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar - r1 ≤ x → x ≤ xiStar + 1 →
      ∃ d : ℝ, HasDerivAt (tauHatOf D P c) d x ∧ 1 / 4 ≤ d := by
  obtain ⟨τ0, M, hτ0, hM, hψ⟩ := psiDeltaOf_near_zero D (UpperE0.e0Of D)
  obtain ⟨ρ, hρ, hρξ, hnear⟩ := langerTau_near_tip hτ0
  obtain ⟨B, Kw, hB, hKw, c1', hc1', hj⟩ := tauHatOf_jet2 D P
  refine ⟨ρ, hρ, hρξ, max (max c1' (2 * M)) (max (Kw / ρ + 1) ((16 * P.Kδ) ^ 2 + 1)), ?_, fun c hc x hx1 hx2 => ?_⟩
  · have := le_max_left c1' (2 * M)
    have := le_max_left (max c1' (2 * M)) (max (Kw / ρ + 1) ((16 * P.Kδ) ^ 2 + 1))
    linarith
  have hcA : c1' ≤ c := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hc)
  have hcM : 2 * M ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hc)
  have hcK : Kw / ρ + 1 ≤ c := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hc)
  have hcD : (16 * P.Kδ) ^ 2 + 1 ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc)
  have hKd := P.Kδ_pos
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1
  have hδ1 := delta_lt_quarter P hcD
  by_cases hnr : x ≤ xiStar + ρ
  · obtain ⟨hτ, hτ'⟩ := hnear x (by rw [abs_le]; constructor <;> linarith)
    obtain ⟨d, hd, hdM⟩ := (hψ (delta P c) hδ0 hδ1).2 (langerTau x) (by linarith)
    have hx0 : 0 < x := by linarith [xiStar_pos]
    have hτd : HasDerivAt langerTau (deriv langerTau x) x :=
      (((contDiffOn_langerTau 1).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hx0)).hasDerivAt
    have hcomp := (hd.comp x hτd)
    have hsum := hτd.add (hcomp.const_mul c⁻¹)
    refine ⟨_, hsum, ?_⟩
    have hcc : 0 < c⁻¹ := inv_pos.2 hc0
    have hdc : |c⁻¹ * d| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hcc]
      calc c⁻¹ * |d| ≤ c⁻¹ * M := mul_le_mul_of_nonneg_left hdM hcc.le
        _ ≤ 1 / 2 := by rw [inv_mul_le_iff₀ hc0]; linarith
    have hge : -(1 / 2) ≤ c⁻¹ * d := by linarith [(abs_le.1 hdc).1]
    show 1 / 4 ≤ deriv langerTau x + c⁻¹ * (d * deriv langerTau x)
    nlinarith only [hge, hτ']
  · push Not at hnr
    obtain ⟨t1, t2, t3, hch, hb⟩ := hj c hcA
    have hKc : Kw / c ≤ ρ := by
      rw [div_le_iff₀ hc0]
      have : Kw / ρ * ρ = Kw := by field_simp
      nlinarith only [this, hcK, hρ]
    have := (hb x (by linarith) hx2).1
    exact ⟨t1 x, (hch x (by linarith [xiStar_pos, hρ, hKc, show 0 < Kw / c by positivity])).1, by linarith⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHatOf_deriv_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHatOf_deriv_quarter

/-- Near the tip (including the lobe `x < ξ_*`), the Virasoro `τ̂` and `F_even^exact` over `virasoroOuterTipDatum` agree with the
original objects: on `x > ξ_* - ρ`, uniformly in `(P, c)`. -/
lemma virasoro_tip_window_eq : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (P : CutoffParams) (c x : ℝ), xiStar - ρ < x →
    tauHatOf virasoroOuterTipDatum P c x = tauHat P c x ∧ UpperE10.FexactOf virasoroOuterTipDatum P c x = Fexact P c x := by
  obtain ⟨ρ0, hρ0, heq⟩ := UpperE0.psiDeltaOf_virasoro_eq_near
  obtain ⟨ρ, hρ, -, hnear⟩ := langerTau_near_tip (τ0 := 2 * ρ0) (by positivity)
  refine ⟨ρ, hρ, fun P c x hx => ?_⟩
  rcases le_or_gt xiStar x with h | h
  · exact ⟨tauHatOf_virasoro P c h, UpperE10.FexactOf_virasoro_ge P c h⟩
  · have hτ : |langerTau x| < ρ0 := by
      have := (hnear x (by rw [abs_le]; constructor <;> linarith)).1
      linarith
    have hψ := heq (delta P c) (langerTau x) hτ
    refine ⟨?_, ?_⟩
    · unfold tauHatOf tauHat
      rw [hψ]
    · unfold UpperE10.FexactOf Fexact
      rw [hψ]
      rfl

/-- **`τ̂' ≥ 1/4` on `[ξ_* - r_1, ξ_* + 1]`**, including the tip lobe `x < ξ_*` (Virasoro instance of `tauHatOf_deriv_quarter`,
through `virasoro_tip_window_eq`). -/
theorem tauHat_deriv_quarter (P : CutoffParams) : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar - r1 ≤ x → x ≤ xiStar + 1 →
      ∃ d : ℝ, HasDerivAt (tauHat P c) d x ∧ 1 / 4 ≤ d := by
  obtain ⟨r, hr, hrξ, c1, hc1, h⟩ := tauHatOf_deriv_quarter virasoroOuterTipDatum P
  obtain ⟨ρ, hρ, hwin⟩ := virasoro_tip_window_eq
  refine ⟨min r (ρ / 2), lt_min hr (half_pos hρ), (min_le_left _ _).trans_lt hrξ, c1, hc1, fun c hc x hx1 hx2 => ?_⟩
  obtain ⟨d, hd, h4⟩ := h c hc x (by linarith [min_le_left r (ρ / 2)]) hx2
  refine ⟨d, hd.congr_of_eventuallyEq ?_, h4⟩
  filter_upwards [Ioi_mem_nhds (show xiStar - ρ < x by linarith [min_le_right r (ρ / 2)])] with y hy
  exact (hwin P c y hy).1.symm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_deriv_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_deriv_quarter

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.psiDelta_near_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psiDelta_near_zero

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.psiDeltaOf_near_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psiDeltaOf_near_zero

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
