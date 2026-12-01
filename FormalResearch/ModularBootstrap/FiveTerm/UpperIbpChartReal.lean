module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipLink
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuAmplitude

/-!
# The real chart `V(s) = Re virV(s, a)` for the C11 tail estimate

C11 (2), `cts:regI-vdC`.  **Proved.**  For real `a` near `0` the exact CFU chart `v = virV s a` is real for real `s`, odd, with
`V' > m > 0`, `C²` (derivatives are the real parts of the complex ones), and satisfies the cubic identity
`phiDual (V s) x'(a) = a s + s³/3` with `x'(a) = Re virXPrime a`.  If moreover `√(max(-a,0)) < s₁ < ρ`, then
`V(s₁) > 0` and `x'(a) < edgeF (V s₁)` (for `a < 0` the saddle `s = √(-a)` is the edge point `edgeF (V s) = x'`, for `a ≥ 0`
use `x'(a) ≤ ξ_* = edgeF 0`).  These discharge the chart hypotheses of `upperIbp_c11_tail`.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real ContDiff
open FormalResearch.ModularBootstrap.Upper.Saddle

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The real chart `s ↦ Re virV(s, a)`. -/
def virVr (a s : ℝ) : ℝ := (virV (s : ℂ) (a : ℂ)).re

/-- Its first derivative (real part of `∂_s virV`). -/
def virV1r (a s : ℝ) : ℝ := (deriv (fun t => virV t (a : ℂ)) (s : ℂ)).re

/-- Its second derivative. -/
def virV2r (a s : ℝ) : ℝ := (deriv (fun t => deriv (fun σ => virV σ (a : ℂ)) t) (s : ℂ)).re

private lemma virChartBall : ∃ R m : ℝ, 0 < R ∧ 0 < m ∧ ∀ p : ℂ × ℂ, ‖p‖ < R →
    ContDiffAt ℂ 2 (fun q : ℂ × ℂ => virV q.1 q.2) p ∧
    ContDiffAt ℂ 1 (fun q : ℂ × ℂ => deriv (fun σ => virV σ q.2) q.1) p ∧
    virV (starRingEnd ℂ p.1) (starRingEnd ℂ p.2) = starRingEnd ℂ (virV p.1 p.2) ∧
    virPhiDualC (virV p.1 p.2) (virXPrime p.2) = p.2 * p.1 + p.1 ^ 3 / 3 ∧
    m < (deriv (fun σ => virV σ p.2) p.1).re := by
  have hDc : ContDiffAt ℂ ∞' (fun p : ℂ × ℂ => deriv (fun σ => virV σ p.2) p.1) (0, 0) :=
    contDiffAt_virDerivS
  have hDev : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)),
      ContDiffAt ℂ 1 (fun p : ℂ × ℂ => deriv (fun σ => virV σ p.2) p.1) p :=
    (hDc.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞')).eventually (by simp)
  set κ : ℝ := 1 / virD0 with hκdef
  have hκ : 0 < κ := one_div_pos.mpr virD0_pos
  have hcont : ContinuousAt (fun p : ℂ × ℂ => (deriv (fun z => virV z p.2) p.1).re) (0, 0) :=
    Complex.continuous_re.continuousAt.comp hDc.continuousAt
  have hval : (deriv (fun z => virV z 0) 0).re = κ := by
    rw [virDerivS_zero_zero, ← ofReal_one, ← ofReal_div, ofReal_re]
  have hder : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), κ / 2 < (deriv (fun z => virV z p.2) p.1).re :=
    continuousAt_const.eventually_lt hcont (by simpa only [hval] using half_lt_self hκ)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (contDiffAt2_virV.and (hDev.and (virV_conj.and (virPhiDualC_virV_eq.and hder))))
  refine ⟨R, κ / 2, hR, half_pos hκ, fun p hp => ?_⟩
  have := hball p (by rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl]; exact mem_ball_zero_iff.mpr hp)
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩

private lemma virV_im_zero {a s : ℝ} (hc : virV (starRingEnd ℂ (s : ℂ)) (starRingEnd ℂ (a : ℂ)) =
    starRingEnd ℂ (virV (s : ℂ) (a : ℂ))) : (virV (s : ℂ) (a : ℂ)).im = 0 := by
  rw [Complex.conj_ofReal, Complex.conj_ofReal] at hc
  exact Complex.conj_eq_iff_im.mp hc.symm

private lemma norm_pair_lt {R a s : ℝ} (ha : |a| < R) (hs : |s| < R) : ‖((s : ℂ), (a : ℂ))‖ < R := by
  rw [Prod.norm_def, max_lt_iff, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨hs, ha⟩

/-- The chart facts on `|s| < ρ` for a fixed real `a`. -/
def VirChartOK (a ρ m : ℝ) : Prop := ∀ s : ℝ, |s| < ρ →
    (virV (s : ℂ) (a : ℂ) = ((virVr a s : ℝ) : ℂ)) ∧
    (deriv (fun t => virV t (a : ℂ)) (s : ℂ) = ((virV1r a s : ℝ) : ℂ)) ∧
    HasDerivAt (virVr a) (virV1r a s) s ∧ HasDerivAt (virV1r a) (virV2r a s) s ∧ m < virV1r a s ∧
    virVr a (-s) = -virVr a s ∧
    (virXPrime (a : ℂ) = (((virXPrime (a : ℂ)).re : ℝ) : ℂ)) ∧
    phiDual (virVr a s) (virXPrime (a : ℂ)).re = a * s + s ^ 3 / 3

lemma VirChartOK.mono {a ρ ρ' m : ℝ} (h : VirChartOK a ρ m) (hρ : ρ' ≤ ρ) : VirChartOK a ρ' m :=
  fun s hs => h s (hs.trans_le hρ)

/-- **The real chart: derivatives, positivity, oddness, the cubic identity.**  Class: proved. -/
theorem upperIbp_virChartReal : ∃ ρ m : ℝ, 0 < ρ ∧ 0 < m ∧ ∀ a : ℝ, |a| < ρ → VirChartOK a ρ m := by
  obtain ⟨R, m, hR, hm, hball⟩ := virChartBall
  obtain ⟨ε, hε, hxr⟩ := Metric.eventually_nhds_iff.mp virXPrime_real_eventually
  refine ⟨min R ε, m, lt_min hR hε, hm, fun a ha s hs => ?_⟩
  have haR : |a| < R := ha.trans_le (min_le_left _ _)
  have hsR : |s| < R := hs.trans_le (min_le_left _ _)
  have haε : |a| < ε := ha.trans_le (min_le_right _ _)
  obtain ⟨hcd, hDcd, hconj, hphi, hder⟩ := hball _ (norm_pair_lt haR hsR)
  have hVim : (virV (s : ℂ) (a : ℂ)).im = 0 := virV_im_zero hconj
  have hVeq : virV (s : ℂ) (a : ℂ) = ((virVr a s : ℝ) : ℂ) := Complex.ext rfl (by simpa [virVr] using hVim)
  have hx_im : (virXPrime (a : ℂ)).im = 0 := hxr (by rw [Real.dist_eq, sub_zero]; exact haε)
  have hxeq : virXPrime (a : ℂ) = (((virXPrime (a : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hx_im)
  -- slice differentiability
  have hslice : DifferentiableAt ℂ (fun σ : ℂ => virV σ (a : ℂ)) (s : ℂ) :=
    (contDiffAt2_virV_slice hcd).differentiableAt (by norm_num)
  have hDslice : DifferentiableAt ℂ (fun σ : ℂ => deriv (fun τ => virV τ (a : ℂ)) σ) (s : ℂ) := by
    have h := ContDiffAt.comp (g := fun q : ℂ × ℂ => deriv (fun σ => virV σ q.2) q.1)
      (f := fun σ : ℂ => (σ, (a : ℂ))) (s : ℂ) hDcd (contDiff_id.prodMk contDiff_const).contDiffAt
    exact h.differentiableAt (by norm_num)
  have hd1 : HasDerivAt (virVr a) (virV1r a s) s := hslice.hasDerivAt.real_of_complex
  -- the derivative is real: V is real on a real neighbourhood
  have hVevreal : ∀ᶠ t : ℝ in 𝓝 s, (virV (t : ℂ) (a : ℂ)).im = 0 := by
    have hlt : ∀ᶠ t : ℝ in 𝓝 s, |t| < R := by
      have hc : Continuous fun t : ℝ => |t| := continuous_abs
      exact hc.continuousAt.eventually_lt continuousAt_const hsR
    filter_upwards [hlt] with t ht
    obtain ⟨-, -, hc', -, -⟩ := hball _ (norm_pair_lt haR ht)
    exact virV_im_zero hc'
  have hd1c : deriv (fun t => virV t (a : ℂ)) (s : ℂ) = ((virV1r a s : ℝ) : ℂ) := by
    refine Complex.ext (by simp [virV1r]) ?_
    simpa using deriv_im_eq_zero_of_real hslice hVevreal
  refine ⟨hVeq, hd1c, hd1, ?_, ?_, ?_, ?_, ?_⟩
  · exact hDslice.hasDerivAt.real_of_complex
  · exact hder
  · simp only [virVr, Complex.ofReal_neg, virV_neg, Complex.neg_re]
  · exact hxeq
  · have h : virPhiDualC (virV (s : ℂ) (a : ℂ)) (virXPrime (a : ℂ)) = (a : ℂ) * (s : ℂ) + (s : ℂ) ^ 3 / 3 := hphi
    rw [hVeq, hxeq, virPhiDualC_ofReal] at h
    have h' : ((phiDual (virVr a s) (virXPrime (a : ℂ)).re : ℝ) : ℂ) = ((a * s + s ^ 3 / 3 : ℝ) : ℂ) := by
      push_cast; exact h
    exact_mod_cast h'

/-- The real chart is strictly increasing. -/
lemma VirChartOK.strictMonoOn {a ρ m : ℝ} (h : VirChartOK a ρ m) (hm : 0 < m) :
    StrictMonoOn (virVr a) (Ioo (-ρ) ρ) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
  · intro s hs
    exact (h s (abs_lt.mpr hs)).2.2.1.continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioo] at hs
    obtain ⟨-, -, hd, -, hpos, -⟩ := h s (abs_lt.mpr hs)
    rw [hd.deriv]
    exact hm.trans hpos

lemma VirChartOK.zero {a ρ m : ℝ} (h : VirChartOK a ρ m) (hρ : 0 < ρ) : virVr a 0 = 0 := by
  have := (h 0 (by rwa [abs_zero])).2.2.2.2.2.1
  rw [neg_zero] at this
  linarith only [this]

/-- Quantitative monotonicity: `m (t - s) ≤ V t - V s` for `-ρ < s ≤ t < ρ`. -/
lemma VirChartOK.sub_ge {a ρ m : ℝ} (h : VirChartOK a ρ m) {s t : ℝ} (hs : -ρ < s) (hst : s ≤ t) (ht : t < ρ) :
    m * (t - s) ≤ virVr a t - virVr a s := by
  have hmono : MonotoneOn (fun x => virVr a x - m * x) (Ioo (-ρ) ρ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) ?_ ?_ ?_
    · intro x hx
      exact ((h x (abs_lt.mpr hx)).2.2.1.continuousAt.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact ((h x (abs_lt.mpr hx)).2.2.1.sub ((hasDerivAt_id x).const_mul m)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      obtain ⟨-, -, hd, -, hpos, -⟩ := h x (abs_lt.mpr hx)
      have h2 : HasDerivAt (fun x => virVr a x - m * x) (virV1r a x - m * 1) x :=
        hd.sub ((hasDerivAt_id x).const_mul m)
      rw [h2.deriv]
      linarith only [hpos]
  have := hmono ⟨hs, hst.trans_lt ht⟩ ⟨by linarith, ht⟩ hst
  simp only at this
  linarith only [this]

lemma VirChartOK.lin_le {a ρ m : ℝ} (h : VirChartOK a ρ m) (hρ : 0 < ρ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < ρ) :
    m * t ≤ virVr a t := by
  have := h.sub_ge (s := 0) (by linarith) ht0 ht
  rwa [h.zero hρ, sub_zero, sub_zero] at this

/-- **The edge condition on the chart.**  For `|a| < ρ` and `√(max(-a,0)) < s₁ < ρ`:
`V(s₁) > 0`, `V(-s₁) < 0` and `x'(a) < edgeF (V s₁)`.  Class: proved. -/
theorem upperIbp_virChart : ∃ ρ m : ℝ, 0 < ρ ∧ 0 < m ∧ ∀ a : ℝ, |a| < ρ → VirChartOK a ρ m ∧
    ∀ s₁ : ℝ, √(max (-a) 0) < s₁ → s₁ < ρ →
      0 < virVr a s₁ ∧ virVr a (-s₁) < 0 ∧ 0 < virV1r a s₁ ∧ 0 < virV1r a (-s₁) ∧
      (virXPrime (a : ℂ)).re < edgeF (virVr a s₁) ∧
      ∀ t : ℝ, √(max (-a) 0) ≤ t → t < ρ → (virXPrime (a : ℂ)).re ≤ edgeF (virVr a t) := by
  obtain ⟨ρ₁, m, hρ₁, hm, hOK⟩ := upperIbp_virChartReal
  obtain ⟨ε, hε, hsad⟩ := Metric.eventually_nhds_iff.mp virV_saddle_real
  obtain ⟨a₁, κ, ha₁, hκ, hanti⟩ := virXPrimeRe_strictAntiOn
  refine ⟨min ρ₁ (min ε a₁), m, lt_min hρ₁ (lt_min hε ha₁), hm, fun a ha => ?_⟩
  have haρ : |a| < ρ₁ := ha.trans_le (min_le_left _ _)
  have haε : |a| < ε := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have haa : |a| < a₁ := ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hO := hOK a haρ
  refine ⟨hO.mono (min_le_left _ _), fun s₁ hs₁ hs₁ρ => ?_⟩
  have hs₁ρ₁ : s₁ < ρ₁ := hs₁ρ.trans_le (min_le_left _ _)
  have hs₁pos : 0 < s₁ := lt_of_le_of_lt (Real.sqrt_nonneg _) hs₁
  have hmono := hO.strictMonoOn hm
  have h0 := hO.zero hρ₁
  have hs₁mem : s₁ ∈ Ioo (-ρ₁) ρ₁ := ⟨by linarith, hs₁ρ₁⟩
  have h0mem : (0 : ℝ) ∈ Ioo (-ρ₁) ρ₁ := ⟨by linarith, hρ₁⟩
  have hVpos : 0 < virVr a s₁ := by
    have := hmono h0mem hs₁mem hs₁pos
    rwa [h0] at this
  have hgap : ∀ t : ℝ, √(max (-a) 0) ≤ t → t < min ρ₁ (min ε a₁) → (virXPrime (a : ℂ)).re ≤ edgeF (virVr a t) := by
    intro t ht htρ
    have ht0 : 0 ≤ t := (Real.sqrt_nonneg _).trans ht
    have htρ₁ : t < ρ₁ := htρ.trans_le (min_le_left _ _)
    have htmem : t ∈ Ioo (-ρ₁) ρ₁ := ⟨by linarith, htρ₁⟩
    have hVt : 0 ≤ virVr a t := by
      have := hO.lin_le hρ₁ ht0 htρ₁
      nlinarith only [this, hm, ht0]
    rcases lt_or_ge a 0 with han | han
    · obtain ⟨-, hV, hedge, -⟩ := (hsad (y := a) (by rw [Real.dist_eq, sub_zero]; exact haε)) han
      set β : ℝ := (virBetaOfA (a : ℂ)).re
      have hVs : virVr a (√(-a)) = √β := by
        have := congrArg Complex.re hV
        simpa [virVr] using this
      have hx' : (virXPrime (a : ℂ)).re = edgeF (√β) := by
        rw [← hedge, virEdgeFC_ofReal, Complex.ofReal_re]
      have hsq : √(-a) ≤ t := by simpa [max_eq_left (neg_nonneg.mpr han.le)] using ht
      have hsqmem : √(-a) ∈ Ioo (-ρ₁) ρ₁ := ⟨by linarith [Real.sqrt_nonneg (-a)], lt_of_le_of_lt hsq htρ₁⟩
      have hle : √β ≤ virVr a t := by
        have := hmono.monotoneOn hsqmem htmem hsq
        rwa [hVs] at this
      rw [hx']
      exact edgeF_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (Real.sqrt_nonneg _)) (Set.mem_Ici.mpr hVt) hle
    · have hle : (virXPrime (a : ℂ)).re ≤ xiStar := by
        have hmem : a ∈ Ioo (-a₁) a₁ := ⟨by linarith [abs_lt.mp haa], (abs_lt.mp haa).2⟩
        have h0m : (0 : ℝ) ∈ Ioo (-a₁) a₁ := ⟨by linarith, ha₁⟩
        have := hanti.antitoneOn h0m hmem han
        rwa [virXPrimeRe_zero] at this
      calc (virXPrime (a : ℂ)).re ≤ xiStar := hle
        _ = edgeF 0 := edgeF_zero.symm
        _ ≤ edgeF (virVr a t) :=
          edgeF_strictMonoOn.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hVt) hVt
  refine ⟨hVpos, ?_, ?_, ?_, ?_, hgap⟩
  · have := (hO s₁ (by rwa [abs_of_pos hs₁pos])).2.2.2.2.2.1
    linarith only [this, hVpos]
  · exact hm.trans (hO s₁ (by rwa [abs_of_pos hs₁pos])).2.2.2.2.1
  · exact hm.trans (hO (-s₁) (by rw [abs_neg, abs_of_pos hs₁pos]; exact hs₁ρ₁)).2.2.2.2.1
  · set t₀ : ℝ := √(max (-a) 0) with ht₀
    have ht₀0 : 0 ≤ t₀ := Real.sqrt_nonneg _
    have ht₀s : t₀ < s₁ := hs₁
    have ht₀mem : t₀ ∈ Ioo (-ρ₁) ρ₁ := ⟨by linarith, ht₀s.trans hs₁ρ₁⟩
    have hVt₀ : 0 ≤ virVr a t₀ := by
      have := hO.lin_le hρ₁ ht₀0 ht₀mem.2
      nlinarith only [this, hm, ht₀0]
    have hlt : virVr a t₀ < virVr a s₁ := hmono ht₀mem hs₁mem ht₀s
    calc (virXPrime (a : ℂ)).re ≤ edgeF (virVr a t₀) := hgap t₀ le_rfl (ht₀s.trans hs₁ρ)
      _ < edgeF (virVr a s₁) :=
        edgeF_strictMonoOn (Set.mem_Ici.mpr hVt₀) (Set.mem_Ici.mpr hVpos.le) hlt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_virChartReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_virChartReal

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_virChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_virChart

end

end FormalResearch.ModularBootstrap.FiveTerm
