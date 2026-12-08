module

public import FormalResearch.ModularBootstrap.Mixtures.SourceCardyJacobian
public import FormalResearch.ModularBootstrap.Mixtures.RampedSource

/-!
# Uniform Cardy-Jacobian window ratio for a common source (`dsl:hb-shrinking-raw`, `dsl:hb-near-raw`)

The uniform prefactor ratio of `Duality/Primal/ClusterZerosAndBounds.cardyV_mul_jAiry_window_ratio`, proved
once for an arbitrary amplitude `A` and Cardy weight `V` satisfying the three inputs the argument uses: the
real asymptote `V(c'/12, c' x²/3) ≈ (2x)^{w-1} β_s(c' (2πx/3)) A(x)` uniformly for `x ≥ ξ_*/2`, continuity of `A`
at `ξ_*` with `A(ξ_*) > 0`, and positivity of `V`. It is then instantiated for every `CommonSource` (the
amplitude `C.src.ampl`, the real asymptote `ShiftSource.real_asymp`), giving
`src_cardyV_mul_jAiry_window_ratio`; the spectral-weight ratio `sw_ratio_near_one` is in `HBRawMassTools`.

Scope: all statements are for `CommonSource`; no hypothesis beyond the common-source data.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.SignUncertainty

/-- The pointwise Cardy prefactor `A(y) (2y)^{w-1} √y` of an amplitude `A`. -/
noncomputable def ampPref (A : ℝ → ℝ) (w : ℕ) (y : ℝ) : ℝ := A y * (2 * y) ^ (w - 1) * Real.sqrt y

lemma ampPref_continuousAt {A : ℝ → ℝ} (w : ℕ) (hA : ContinuousAt A xiStar) :
    ContinuousAt (ampPref A w) xiStar :=
  (hA.mul (((continuous_const.mul continuous_id).pow _).continuousAt)).mul
    Real.continuous_sqrt.continuousAt

/-- Pointwise band: for `u` near `ξ_*` the Cardy density at `y = c u²/3` is within `η` of the prefactor. -/
private lemma amp_pt_band {V : ℝ → ℝ → ℝ} {A : ℝ → ℝ} {w : ℕ} {C_V c y u η δ : ℝ}
    (hcpos : 0 < c)
    (hV_c : ∀ {x : ℝ}, xiStar / 2 ≤ x → |V (c / 12) (c * x ^ 2 / 3) /
      ((2 * x) ^ (w - 1) * besselAs (c * (2 * Real.pi * x / 3))) - A x| ≤ C_V / c)
    (hq_loc : ∀ {x : ℝ}, dist x xiStar < δ → A xiStar / 2 ≤ A x)
    (hCV : C_V / c ≤ A xiStar / 2 * η)
    (hη_pos : 0 < η) (hη_lt : η ≤ 1 / 4)
    (hδf : ∀ ⦃x : ℝ⦄, dist x xiStar < δ →
      dist (ampPref A w x) (ampPref A w xiStar) < η * ampPref A w xiStar)
    (hy : 0 < y) (hu_half : xiStar / 2 ≤ u) (hu_δ : |u - xiStar| < δ) (huy : u ^ 2 * c / 3 = y) :
    (1 - η) * (1 - η) * (2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
      c ^ ((1 : ℝ) / 3) * ampPref A w xiStar * Real.exp (c * (2 * Real.pi * u / 3))) ≤
    V (c / 12) y * jAiry c y ∧
    V (c / 12) y * jAiry c y ≤
    (1 + η) * (1 + η) * (2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
      c ^ ((1 : ℝ) / 3) * ampPref A w xiStar * Real.exp (c * (2 * Real.pi * u / 3))) := by
  have hu_pos : 0 < u := lt_of_lt_of_le (half_pos xiStar_pos) hu_half
  have hf_close : |ampPref A w u - ampPref A w xiStar| < η * ampPref A w xiStar := by
    simpa only [Real.dist_eq] using hδf (by rw [Real.dist_eq]; exact hu_δ)
  have hf_bounds : (1 - η) * ampPref A w xiStar ≤ ampPref A w u ∧
      ampPref A w u ≤ (1 + η) * ampPref A w xiStar := by
    have h := abs_lt.mp hf_close
    constructor <;> nlinarith
  have hV := hV_c hu_half
  rw [show c * u ^ 2 / 3 = y by linarith] at hV
  have hq_u : A xiStar / 2 ≤ A u := hq_loc (by rw [Real.dist_eq]; exact hu_δ)
  have hV_rel : (1 - η) * A u ≤
      V (c / 12) y / ((2 * u) ^ (w - 1) * besselAs (c * (2 * Real.pi * u / 3))) ∧
      V (c / 12) y / ((2 * u) ^ (w - 1) * besselAs (c * (2 * Real.pi * u / 3))) ≤
      (1 + η) * A u := by
    have hCV' : C_V / c ≤ η * A u :=
      hCV.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hq_u hη_pos.le)
    have hlo : -(C_V / c) ≤
        V (c / 12) y / ((2 * u) ^ (w - 1) * besselAs (c * (2 * Real.pi * u / 3))) -
          A u := (abs_le.mp hV).1
    have hhi :
        V (c / 12) y / ((2 * u) ^ (w - 1) * besselAs (c * (2 * Real.pi * u / 3))) -
          A u ≤ C_V / c := (abs_le.mp hV).2
    refine ⟨?_, ?_⟩
    · have h1 := (neg_le_neg hCV').trans hlo; linarith only [h1]
    · have h2 := hhi.trans hCV'; linarith only [h2]
  have hbessel : besselAs (c * (2 * Real.pi * u / 3)) =
      Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * Real.sqrt u) * Real.exp (c * (2 * Real.pi * u / 3)) := by
    unfold besselAs
    have hsq : Real.sqrt (2 * Real.pi * (c * (2 * Real.pi * u / 3))) =
        2 * Real.pi * Real.sqrt c * Real.sqrt u / Real.sqrt 3 := by
      have e1 : 2 * Real.pi * (c * (2 * Real.pi * u / 3)) = (2 * Real.pi) ^ 2 * (c * u) / 3 := by ring
      have hdiv := Real.sqrt_div (mul_nonneg (sq_nonneg (2 * Real.pi)) (mul_nonneg hcpos.le hu_pos.le)) 3
      rw [e1, hdiv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul hcpos.le]
      ring
    rw [hsq]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have hJ : jAiry c y = 2 * u * c ^ ((1 : ℝ) / 3) / (3 * betaTip) := by
    have hsq : Real.sqrt (3 * y / c) = u := by
      have h3y : 3 * y / c = u ^ 2 := by rw [← huy]; field_simp [hcpos.ne']
      rw [h3y, Real.sqrt_sq hu_pos.le]
    have hj : jAiry c y = 2 * Real.sqrt (3 * y / c) * c ^ ((1 : ℝ) / 3) / (3 * betaTip) := rfl
    rw [hj, hsq]
  have hden_pos : 0 < (2 * u) ^ (w - 1) * besselAs (c * (2 * Real.pi * u / 3)) :=
    mul_pos (pow_pos (by positivity) _) (besselAs_pos (by positivity))
  have hV_eq : V (c / 12) y * jAiry c y =
      (V (c / 12) y / ((2 * u) ^ (w - 1) * besselAs (c * (2 * Real.pi * u / 3)))) *
      ((2 * u) ^ (w - 1) * besselAs (c * (2 * Real.pi * u / 3)) * jAiry c y) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
  have hfac_eq : (2 * u) ^ (w - 1) * besselAs (c * (2 * Real.pi * u / 3)) * jAiry c y =
      2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
        c ^ ((1 : ℝ) / 3) * ((2 * u) ^ (w - 1) * Real.sqrt u) * Real.exp (c * (2 * Real.pi * u / 3)) := by
    rw [hbessel, hJ]
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
    have hu_div : u / Real.sqrt u = Real.sqrt u :=
      (div_eq_iff (Real.sqrt_pos.mpr hu_pos).ne').mpr hsq.symm
    calc (2 * u) ^ (w - 1) *
          (Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * Real.sqrt u) * Real.exp (c * (2 * Real.pi * u / 3))) *
          (2 * u * c ^ ((1 : ℝ) / 3) / (3 * betaTip))
        = (2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) * c ^ ((1 : ℝ) / 3)) *
            ((2 * u) ^ (w - 1) * (u / Real.sqrt u)) * Real.exp (c * (2 * Real.pi * u / 3)) := by ring
      _ = 2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
            c ^ ((1 : ℝ) / 3) * ((2 * u) ^ (w - 1) * Real.sqrt u) * Real.exp (c * (2 * Real.pi * u / 3)) := by
          rw [hu_div]
  have htail_nn : 0 ≤ 2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
      c ^ ((1 : ℝ) / 3) * ((2 * u) ^ (w - 1) * Real.sqrt u) * Real.exp (c * (2 * Real.pi * u / 3)) := by
    rw [← hfac_eq]; exact (mul_pos hden_pos (jAiry_pos hcpos hy)).le
  have hbase_nn : 0 ≤ 2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
      c ^ ((1 : ℝ) / 3) * Real.exp (c * (2 * Real.pi * u / 3)) := by
    have := betaTip_pos
    exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (by positivity))
      (Real.rpow_nonneg hcpos.le _)) (Real.exp_pos _).le
  have hf_def : A u * (2 * u) ^ (w - 1) * Real.sqrt u =
      ampPref A w u := rfl
  rw [hV_eq, hfac_eq]
  constructor
  · calc (1 - η) * (1 - η) * (2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
            c ^ ((1 : ℝ) / 3) * ampPref A w xiStar * Real.exp (c * (2 * Real.pi * u / 3)))
        = 2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
            c ^ ((1 : ℝ) / 3) * Real.exp (c * (2 * Real.pi * u / 3)) * ((1 - η) * ((1 - η) * ampPref A w xiStar)) := by ring
      _ ≤ 2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
            c ^ ((1 : ℝ) / 3) * Real.exp (c * (2 * Real.pi * u / 3)) * ((1 - η) * ampPref A w u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf_bounds.1 (by linarith)) hbase_nn
      _ = ((1 - η) * A u) *
            (2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
              c ^ ((1 : ℝ) / 3) * ((2 * u) ^ (w - 1) * Real.sqrt u) * Real.exp (c * (2 * Real.pi * u / 3))) := by
          rw [← hf_def]; ring
      _ ≤ (V (c / 12) y / ((2 * u) ^ (w - 1) * besselAs (c * (2 * Real.pi * u / 3)))) *
            (2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
              c ^ ((1 : ℝ) / 3) * ((2 * u) ^ (w - 1) * Real.sqrt u) * Real.exp (c * (2 * Real.pi * u / 3))) :=
          mul_le_mul_of_nonneg_right hV_rel.1 htail_nn
  · calc (V (c / 12) y / ((2 * u) ^ (w - 1) * besselAs (c * (2 * Real.pi * u / 3)))) *
          (2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
            c ^ ((1 : ℝ) / 3) * ((2 * u) ^ (w - 1) * Real.sqrt u) * Real.exp (c * (2 * Real.pi * u / 3)))
        ≤ ((1 + η) * A u) *
            (2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
              c ^ ((1 : ℝ) / 3) * ((2 * u) ^ (w - 1) * Real.sqrt u) * Real.exp (c * (2 * Real.pi * u / 3))) :=
          mul_le_mul_of_nonneg_right hV_rel.2 htail_nn
      _ = 2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
            c ^ ((1 : ℝ) / 3) * Real.exp (c * (2 * Real.pi * u / 3)) * ((1 + η) * ampPref A w u) := by
          rw [← hf_def]; ring
      _ ≤ 2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
            c ^ ((1 : ℝ) / 3) * Real.exp (c * (2 * Real.pi * u / 3)) * ((1 + η) * ((1 + η) * ampPref A w xiStar)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf_bounds.2 (by linarith)) hbase_nn
      _ = (1 + η) * (1 + η) * (2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
            c ^ ((1 : ℝ) / 3) * ampPref A w xiStar * Real.exp (c * (2 * Real.pi * u / 3))) := by ring

/-- **Uniform Cardy-Jacobian window ratio, for an amplitude.** Under the real asymptote of the Cardy weight
`V` to the amplitude `A` on `x ≥ ξ_*/2`, continuity of `A` at `ξ_*` with `A(ξ_*) > 0`, and positivity of `V`,
the prefactor ratio `(V J)(t)/(V J)(t₀)` is within `ε` of the exponential `exp(-c (2π/3)(x - x₀))` on windows
`|u_c| ≤ M` (`x = √(3t/c)`, `x₀ = √(3t₀/c)`, `q = π/min(x, x₀)`). Proved once here; the common-source
instance is `src_cardyV_mul_jAiry_window_ratio`. -/
theorem cardyV_window_ratio_of_amp {V : ℝ → ℝ → ℝ} {A : ℝ → ℝ} {w : ℕ} {c0 M : ℝ} (hc0 : 1 ≤ c0)
    (hA_cont : ContinuousAt A xiStar) (hA_pos : 0 < A xiStar)
    (hV_ex : ∃ C_V : ℝ, ∀ {c' x : ℝ}, c0 ≤ c' → xiStar / 2 ≤ x →
      |V (c' / 12) (c' * x ^ 2 / 3) /
        ((2 * x) ^ (w - 1) * besselAs (c' * (2 * Real.pi * x / 3))) - A x| ≤ C_V / c')
    (hVpos : ∀ {c t : ℝ}, c0 ≤ c → 0 < t → 0 < V (c / 12) t) :
    ∀ ε > 0, ∃ c₀ : ℝ, c0 ≤ c₀ ∧
      ∀ {c t t₀ : ℝ}, c₀ ≤ c → 0 < t → 0 < t₀ → |uAiry c t| ≤ M → |uAiry c t₀| ≤ M →
        let x := Real.sqrt (3 * t / c)
        let x₀ := Real.sqrt (3 * t₀ / c)
        let q := Real.pi / min x x₀
        xiStar / 2 ≤ x ∧ xiStar / 2 ≤ x₀ ∧
        |(V (c / 12) t * jAiry c t) / (V (c / 12) t₀ * jAiry c t₀) *
            Real.exp (-(c * (2 * Real.pi / 3) * (x - x₀))) - 1| ≤ ε ∧
        |c * (2 * Real.pi / 3) * (x - x₀)| ≤ q * |t - t₀| ∧
        |q - Real.pi / xiStar| ≤ ε := by
  intro ε hε
  obtain ⟨C_V, hV_as⟩ := hV_ex
  let q₀ := A xiStar / 2
  have hq0_pos : 0 < q₀ := half_pos hA_pos
  have hf_pos : 0 < ampPref A w xiStar := by
    have hxi := xiStar_pos
    have hpow : 0 < (2 * xiStar) ^ (w - 1) := pow_pos (by positivity) _
    have hrt : 0 < Real.sqrt xiStar := Real.sqrt_pos.mpr hxi
    dsimp [ampPref]; exact mul_pos (mul_pos hA_pos hpow) hrt
  -- Choose `δ₁` so that `|a / b - 1| ≤ ε` whenever `|a - 1| ≤ δ₁`, `|b - 1| ≤ δ₁`, and `|u - 1| ≤ δ₁`, `|v - 1| ≤ δ₁`.
  -- Specifically `(a * u) / (b * v) - 1`: if `1 - η ≤ a, u, b, v ≤ 1 + η` with `η < 1/4`,
  -- then `(1 - η)² / (1 + η)² ≤ (a*u)/(b*v) ≤ (1 + η)² / (1 - η)²`.
  -- Pick `η ∈ (0, 1/4]` with `max (1 - (1 - η)²/(1 + η)²) ((1 + η)²/(1 - η)² - 1) ≤ ε`.
  have hratio_cont : ContinuousAt (fun η : ℝ => ((1 + η) / (1 - η)) ^ 2 - 1) 0 := by
    have h1 : ContinuousAt (fun η : ℝ => (1 + η) / (1 - η)) 0 :=
      (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) (by norm_num)
    exact ((h1.pow 2).sub continuousAt_const)
  have hratio_cont2 : ContinuousAt (fun η : ℝ => 1 - ((1 - η) / (1 + η)) ^ 2) 0 := by
    have h1 : ContinuousAt (fun η : ℝ => (1 - η) / (1 + η)) 0 :=
      (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id) (by norm_num)
    exact continuousAt_const.sub (h1.pow 2)
  obtain ⟨η, hη_pos, hη_lt, hη_up, hη_lo⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧
      ((1 + η) / (1 - η)) ^ 2 - 1 ≤ ε ∧ 1 - ((1 - η) / (1 + η)) ^ 2 ≤ ε := by
    have h1 := Metric.continuousAt_iff.mp hratio_cont ε hε
    have h2 := Metric.continuousAt_iff.mp hratio_cont2 ε hε
    obtain ⟨d₁, hd₁, hd₁p⟩ := h1
    obtain ⟨d₂, hd₂, hd₂p⟩ := h2
    let η := min (1 / 4) (min (d₁ / 2) (d₂ / 2))
    have hη_pos : 0 < η := by positivity
    refine ⟨η, hη_pos, min_le_left _ _, ?_, ?_⟩
    · have hh1 := hd₁p (show dist η 0 < d₁ by
        rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
        exact (min_le_right _ _ |>.trans (min_le_left _ _)).trans_lt (by linarith))
      rw [Real.dist_eq] at hh1; simp at hh1; linarith [(abs_lt.mp hh1).2]
    · have hh2 := hd₂p (show dist η 0 < d₂ by
        rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
        exact (min_le_right _ _ |>.trans (min_le_right _ _)).trans_lt (by linarith))
      rw [Real.dist_eq] at hh2; simp at hh2; linarith [(abs_lt.mp hh2).2]
  obtain ⟨δ, hδf_pos, hδf₀⟩ := Metric.continuousAt_iff.mp (ampPref_continuousAt w hA_cont)
    (η * ampPref A w xiStar) (by positivity)
  obtain ⟨δ_A, hδA_pos, hδA⟩ := Metric.continuousAt_iff.mp hA_cont (A xiStar / 2) (half_pos hA_pos)
  obtain ⟨δ, hδ_pos, hδf, hq_loc⟩ : ∃ δ : ℝ, 0 < δ ∧
      (∀ ⦃x : ℝ⦄, dist x xiStar < δ → dist (ampPref A w x) (ampPref A w xiStar) < η * ampPref A w xiStar) ∧
      (∀ {x : ℝ}, dist x xiStar < δ → A xiStar / 2 ≤ A x) :=
    ⟨min δ δ_A, lt_min hδf_pos hδA_pos,
      fun x hx => hδf₀ (lt_of_lt_of_le hx (min_le_left _ _)),
      fun {x} hx => by
        have h := hδA (lt_of_lt_of_le hx (min_le_right _ _))
        rw [Real.dist_eq] at h
        linarith [(abs_lt.mp h).1]⟩
  have hx_tend : Tendsto (fun c : ℝ => M / (betaTip * c ^ ((2 : ℝ) / 3))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul (M / betaTip)).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc; rw [Real.rpow_neg hc.le]; ring)
  have h1 : ∀ᶠ c : ℝ in atTop, M / (betaTip * c ^ ((2 : ℝ) / 3)) < min (xiStar / 2) δ :=
    hx_tend.eventually (gt_mem_nhds (lt_min (half_pos xiStar_pos) hδ_pos))
  have h2 : ∀ᶠ c : ℝ in atTop, C_V / c ≤ q₀ * η :=
    ((tendsto_const_nhds (x := C_V)).div_atTop tendsto_id).eventually
      (ge_mem_nhds (mul_pos hq0_pos hη_pos))
  have h3 : ∀ᶠ c : ℝ in atTop,
      Real.pi / (xiStar - M / (betaTip * c ^ ((2 : ℝ) / 3))) - Real.pi / xiStar ≤ ε ∧
      Real.pi / xiStar - Real.pi / (xiStar + M / (betaTip * c ^ ((2 : ℝ) / 3))) ≤ ε := by
    have hlo : Tendsto (fun c : ℝ => Real.pi / (xiStar - M / (betaTip * c ^ ((2 : ℝ) / 3))) -
        Real.pi / xiStar) atTop (𝓝 0) := by
      have hd : Tendsto (fun c : ℝ => Real.pi / (xiStar - M / (betaTip * c ^ ((2 : ℝ) / 3))))
          atTop (𝓝 (Real.pi / xiStar)) :=
        tendsto_const_nhds.div (by simpa only [sub_zero] using tendsto_const_nhds.sub hx_tend)
          xiStar_pos.ne'
      simpa only [sub_self] using hd.sub_const (Real.pi / xiStar)
    have hhi : Tendsto (fun c : ℝ => Real.pi / xiStar -
        Real.pi / (xiStar + M / (betaTip * c ^ ((2 : ℝ) / 3)))) atTop (𝓝 0) := by
      have hd : Tendsto (fun c : ℝ => Real.pi / (xiStar + M / (betaTip * c ^ ((2 : ℝ) / 3))))
          atTop (𝓝 (Real.pi / xiStar)) :=
        tendsto_const_nhds.div (by simpa only [add_zero] using tendsto_const_nhds.add hx_tend)
          xiStar_pos.ne'
      simpa only [sub_self] using (tendsto_const_nhds (x := Real.pi / xiStar)).sub hd
    exact (hlo.eventually (ge_mem_nhds hε)).and (hhi.eventually (ge_mem_nhds hε))
  obtain ⟨c₁, hc₁⟩ := eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨max c₁ c0, le_max_right _ _,
    fun {c t t₀} hc ht ht₀ hut hut₀ => ?_⟩
  have hcm : c0 ≤ c := (le_max_right _ _).trans hc
  have hc1 : c₁ ≤ c := (le_max_left _ _).trans hc
  have hcpos : 0 < c := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hc0) hcm
  obtain ⟨hMx, hCV, hpi_lo, hpi_hi⟩ := hc₁ c hc1
  let x := Real.sqrt (3 * t / c)
  let x₀ := Real.sqrt (3 * t₀ / c)
  let q := Real.pi / min x x₀
  have hbd_x : ∀ {y u : ℝ}, u = Real.sqrt (3 * y / c) → |uAiry c y| ≤ M →
      |u - xiStar| ≤ M / (betaTip * c ^ ((2 : ℝ) / 3)) := fun {y u} hyu hy => by
    subst hyu
    have heq : Real.sqrt (3 * y / c) - xiStar = -uAiry c y / (betaTip * c ^ ((2 : ℝ) / 3)) := by
      unfold uAiry
      have hp : c ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hcpos _).ne'
      field_simp [betaTip_pos.ne', hp]
    rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos betaTip_pos (Real.rpow_pos_of_pos hcpos _))]
    exact div_le_div_of_nonneg_right hy (mul_pos betaTip_pos (Real.rpow_pos_of_pos hcpos _)).le
  have hx_err := hbd_x rfl hut
  have hx₀_err := hbd_x rfl hut₀
  have hx_half : xiStar / 2 ≤ x := by linarith [(abs_le.mp hx_err).1, min_le_left (xiStar / 2) δ]
  have hx₀_half : xiStar / 2 ≤ x₀ := by linarith [(abs_le.mp hx₀_err).1, min_le_left (xiStar / 2) δ]
  have hx_pos : 0 < x := lt_of_lt_of_le (half_pos xiStar_pos) hx_half
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (half_pos xiStar_pos) hx₀_half
  -- Bound `q - π/ξ_*`
  have hmin_lo : xiStar - M / (betaTip * c ^ ((2 : ℝ) / 3)) ≤ min x x₀ :=
    le_min (by linarith [(abs_le.mp hx_err).1]) (by linarith [(abs_le.mp hx₀_err).1])
  have hmin_hi : min x x₀ ≤ xiStar + M / (betaTip * c ^ ((2 : ℝ) / 3)) :=
    (min_le_left x x₀).trans (by linarith [(abs_le.mp hx_err).2])
  have hmin_pos : 0 < min x x₀ := lt_min hx_pos hx₀_pos
  have hsub_pos : 0 < xiStar - M / (betaTip * c ^ ((2 : ℝ) / 3)) := by
    linarith [min_le_left (xiStar / 2) δ, xiStar_pos]
  have hq_bd : |q - Real.pi / xiStar| ≤ ε := by
    rw [abs_le]
    have hup : q ≤ Real.pi / (xiStar - M / (betaTip * c ^ ((2 : ℝ) / 3))) :=
      div_le_div_of_nonneg_left Real.pi_pos.le hsub_pos hmin_lo
    have hlo : Real.pi / (xiStar + M / (betaTip * c ^ ((2 : ℝ) / 3))) ≤ q :=
      div_le_div_of_nonneg_left Real.pi_pos.le hmin_pos hmin_hi
    exact ⟨by linarith, by linarith⟩
  -- Exponential log-difference bound: `|c (2π/3) (x - x₀)| ≤ q |t - t₀|`
  have hexp_diff : |c * (2 * Real.pi / 3) * (x - x₀)| ≤ q * |t - t₀| := by
    have hmul : (x - x₀) * (x + x₀) = 3 * (t - t₀) / c := by
      have h1 : x ^ 2 = 3 * t / c := Real.sq_sqrt (by positivity)
      have h2 : x₀ ^ 2 = 3 * t₀ / c := Real.sq_sqrt (by positivity)
      calc (x - x₀) * (x + x₀) = x ^ 2 - x₀ ^ 2 := by ring
        _ = 3 * t / c - 3 * t₀ / c := by rw [h1, h2]
        _ = 3 * (t - t₀) / c := by ring
    have hsum_pos : 0 < x + x₀ := by linarith
    have heq : c * (2 * Real.pi / 3) * (x - x₀) = (2 * Real.pi / (x + x₀)) * (t - t₀) := by
      have := eq_div_of_mul_eq hsum_pos.ne' hmul
      rw [this]; field_simp [hcpos.ne', hsum_pos.ne']
    have h2pi : 2 * Real.pi / (x + x₀) ≤ q := by
      have hm : 2 * min x x₀ ≤ x + x₀ := by linarith [min_le_left x x₀, min_le_right x x₀]
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.pi)
        (by positivity : 0 < 2 * min x x₀) hm
      rwa [show 2 * Real.pi / (2 * min x x₀) = q by dsimp [q]; field_simp] at hdiv
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / (x + x₀))]
    exact mul_le_mul_of_nonneg_right h2pi (abs_nonneg _)
  -- Prefactor and asymptotic error control
  have h1 := amp_pt_band hcpos (fun {x} hx => hV_as hcm hx) hq_loc hCV hη_pos hη_lt hδf ht hx_half
    (hx_err.trans_lt (hMx.trans_le (min_le_right _ _)))
    (by rw [Real.sq_sqrt (by positivity)]; field_simp [hcpos.ne'])
  have h0 := amp_pt_band hcpos (fun {x} hx => hV_as hcm hx) hq_loc hCV hη_pos hη_lt hδf ht₀ hx₀_half
    (hx₀_err.trans_lt (hMx.trans_le (min_le_right _ _)))
    (by rw [Real.sq_sqrt (by positivity)]; field_simp [hcpos.ne'])
  let B := 2 * Real.sqrt 3 / (2 * Real.pi * Real.sqrt c * 3 * betaTip) *
    c ^ ((1 : ℝ) / 3) * ampPref A w xiStar
  have hB_pos : 0 < B := by have := betaTip_pos; positivity
  have hden_pos : 0 < V (c / 12) t₀ * jAiry c t₀ :=
    mul_pos (hVpos hcm ht₀) (jAiry_pos hcpos ht₀)
  have hnum_pos : 0 < V (c / 12) t * jAiry c t :=
    mul_pos (hVpos hcm ht) (jAiry_pos hcpos ht)
  have hlo_ratio : ((1 - η) / (1 + η)) ^ 2 ≤
      (V (c / 12) t * jAiry c t) / (V (c / 12) t₀ * jAiry c t₀) *
        Real.exp (-(c * (2 * Real.pi / 3) * (x - x₀))) := by
    have hnum_l : (1 - η) * (1 - η) * (B * Real.exp (c * (2 * Real.pi * x / 3))) ≤
        V (c / 12) t * jAiry c t := h1.1
    have hden_u : V (c / 12) t₀ * jAiry c t₀ ≤
        (1 + η) * (1 + η) * (B * Real.exp (c * (2 * Real.pi * x₀ / 3))) := h0.2
    have he1 : ((1 - η) / (1 + η)) ^ 2 =
        ((1 - η) * (1 - η) * (B * Real.exp (c * (2 * Real.pi * x / 3)))) /
        ((1 + η) * (1 + η) * (B * Real.exp (c * (2 * Real.pi * x₀ / 3)))) *
        Real.exp (-(c * (2 * Real.pi / 3) * (x - x₀))) := by
      have hexp : Real.exp (c * (2 * Real.pi * x / 3)) / Real.exp (c * (2 * Real.pi * x₀ / 3)) *
          Real.exp (-(c * (2 * Real.pi / 3) * (x - x₀))) = 1 := by
        rw [← Real.exp_sub, ← Real.exp_add,
          show c * (2 * Real.pi * x / 3) - c * (2 * Real.pi * x₀ / 3) + -(c * (2 * Real.pi / 3) * (x - x₀)) = 0 by ring,
          Real.exp_zero]
      calc ((1 - η) / (1 + η)) ^ 2
          = ((1 - η) / (1 + η)) ^ 2 *
              (Real.exp (c * (2 * Real.pi * x / 3)) / Real.exp (c * (2 * Real.pi * x₀ / 3)) *
                Real.exp (-(c * (2 * Real.pi / 3) * (x - x₀)))) := by rw [hexp, mul_one]
        _ = ((1 - η) * (1 - η) * (B * Real.exp (c * (2 * Real.pi * x / 3)))) /
              ((1 + η) * (1 + η) * (B * Real.exp (c * (2 * Real.pi * x₀ / 3)))) *
              Real.exp (-(c * (2 * Real.pi / 3) * (x - x₀))) := by
            field_simp [hB_pos.ne', (show 1 + η ≠ 0 by linarith)]
    rw [he1]
    exact mul_le_mul_of_nonneg_right
      (div_le_div₀ (by positivity) hnum_l hden_pos hden_u) (Real.exp_pos _).le
  have hup_ratio : (V (c / 12) t * jAiry c t) / (V (c / 12) t₀ * jAiry c t₀) *
      Real.exp (-(c * (2 * Real.pi / 3) * (x - x₀))) ≤ ((1 + η) / (1 - η)) ^ 2 := by
    have hnum_u : V (c / 12) t * jAiry c t ≤
        (1 + η) * (1 + η) * (B * Real.exp (c * (2 * Real.pi * x / 3))) := h1.2
    have hden_l : (1 - η) * (1 - η) * (B * Real.exp (c * (2 * Real.pi * x₀ / 3))) ≤
        V (c / 12) t₀ * jAiry c t₀ := h0.1
    have he1 : ((1 + η) / (1 - η)) ^ 2 =
        ((1 + η) * (1 + η) * (B * Real.exp (c * (2 * Real.pi * x / 3)))) /
        ((1 - η) * (1 - η) * (B * Real.exp (c * (2 * Real.pi * x₀ / 3)))) *
        Real.exp (-(c * (2 * Real.pi / 3) * (x - x₀))) := by
      have hexp : Real.exp (c * (2 * Real.pi * x / 3)) / Real.exp (c * (2 * Real.pi * x₀ / 3)) *
          Real.exp (-(c * (2 * Real.pi / 3) * (x - x₀))) = 1 := by
        rw [← Real.exp_sub, ← Real.exp_add,
          show c * (2 * Real.pi * x / 3) - c * (2 * Real.pi * x₀ / 3) + -(c * (2 * Real.pi / 3) * (x - x₀)) = 0 by ring,
          Real.exp_zero]
      calc ((1 + η) / (1 - η)) ^ 2
          = ((1 + η) / (1 - η)) ^ 2 *
              (Real.exp (c * (2 * Real.pi * x / 3)) / Real.exp (c * (2 * Real.pi * x₀ / 3)) *
                Real.exp (-(c * (2 * Real.pi / 3) * (x - x₀)))) := by rw [hexp, mul_one]
        _ = ((1 + η) * (1 + η) * (B * Real.exp (c * (2 * Real.pi * x / 3)))) /
              ((1 - η) * (1 - η) * (B * Real.exp (c * (2 * Real.pi * x₀ / 3)))) *
              Real.exp (-(c * (2 * Real.pi / 3) * (x - x₀))) := by
            field_simp [hB_pos.ne', (show 1 - η ≠ 0 by linarith)]
    rw [he1]
    have hden_pos' : 0 < (1 - η) * (1 - η) * (B * Real.exp (c * (2 * Real.pi * x₀ / 3))) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos hB_pos (Real.exp_pos _))
    exact mul_le_mul_of_nonneg_right
      (div_le_div₀ (by positivity) hnum_u hden_pos' hden_l) (Real.exp_pos _).le
  exact ⟨hx_half, hx₀_half, abs_le.mpr ⟨by linarith, by linarith⟩, hexp_diff, hq_bd⟩


/-- **Uniform Cardy-Jacobian window ratio, common source** (`pmix:weight` asymptote, `ShiftSource.real_asymp`):
the window ratio of `cardyV_window_ratio_of_amp` for the Cardy weight and amplitude of a `CommonSource`. -/
theorem src_cardyV_mul_jAiry_window_ratio (C : CommonSource) {M : ℝ} :
    ∀ ε > 0, ∃ c₀ : ℝ, max (max 1 (24 * C.a₀)) (12 * C.a₀) ≤ c₀ ∧
      ∀ {c t t₀ : ℝ}, c₀ ≤ c → 0 < t → 0 < t₀ → |uAiry c t| ≤ M → |uAiry c t₀| ≤ M →
        let x := Real.sqrt (3 * t / c)
        let x₀ := Real.sqrt (3 * t₀ / c)
        let q := Real.pi / min x x₀
        xiStar / 2 ≤ x ∧ xiStar / 2 ≤ x₀ ∧
        |(C.src.cardyV (c / 12) t * jAiry c t) / (C.src.cardyV (c / 12) t₀ * jAiry c t₀) *
            Real.exp (-(c * (2 * Real.pi / 3) * (x - x₀))) - 1| ≤ ε ∧
        |c * (2 * Real.pi / 3) * (x - x₀)| ≤ q * |t - t₀| ∧
        |q - Real.pi / xiStar| ≤ ε := by
  obtain ⟨K, c₁, -, -, hK⟩ := C.src.real_asymp (S := C.a₀) (C.at_ (le_refl C.a₀)).shift
    (half_pos xiStar_pos)
  have hc0 : (1 : ℝ) ≤ max (max (max 1 (24 * C.a₀)) (12 * C.a₀)) c₁ :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hV_ex : ∃ C_V : ℝ, ∀ {c' x : ℝ}, max (max (max 1 (24 * C.a₀)) (12 * C.a₀)) c₁ ≤ c' →
      xiStar / 2 ≤ x →
      |C.src.cardyV (c' / 12) (c' * x ^ 2 / 3) /
        ((2 * x) ^ (C.src.w - 1) * besselAs (c' * (2 * Real.pi * x / 3))) - C.src.ampl x| ≤ C_V / c' :=
    ⟨K, fun {c' x} hc' hx => hK (le_trans (le_max_right _ _) hc') hx⟩
  have hVpos : ∀ {c t : ℝ}, max (max (max 1 (24 * C.a₀)) (12 * C.a₀)) c₁ ≤ c → 0 < t →
      0 < C.src.cardyV (c / 12) t := by
    intro c t hc ht
    have h12 : C.a₀ ≤ c / 12 := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
      linarith
    exact (C.at_ h12).pos_V ht
  intro ε hε
  obtain ⟨c₀, hc₀, h⟩ := cardyV_window_ratio_of_amp (V := fun a t => C.src.cardyV a t)
    (A := C.src.ampl) (w := C.src.w) (M := M) hc0 C.src.continuous_ampl.continuousAt
    (C.ampl_pos xiStar_pos) hV_ex hVpos ε hε
  exact ⟨c₀, (le_max_left _ _).trans hc₀, h⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_cardyV_mul_jAiry_window_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_cardyV_mul_jAiry_window_ratio

end FormalResearch.ModularBootstrap.Mixtures
