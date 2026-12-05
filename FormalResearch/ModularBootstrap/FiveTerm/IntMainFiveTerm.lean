module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperGWUncond
public import FormalResearch.ModularBootstrap.Integrality.IntMain
public import FormalResearch.ModularBootstrap.Integrality.IntegerObstruction
public import FormalResearch.ModularBootstrap.FiveTerm.SingleLevelC0Star

/-!
# `int:main`, five-term corollary at fixed weight (wiring of FIVE-W `ctu:main`)

Source: `CFT/modular_bootstrap/paper/integrality.tex`, Theorem INT-3 (`int:main`), the sentence "for fixed `(w,Q)`,
`Δ_best^{(w,Q),ℤ}(c̃)` has the same five-term expansion as `Δ_best^{(w,Q),ℝ}(c̃)` (`ctu:main`), with the same `c_0^*`,
and the two agree to every power-law order in `c̃^{-1/3}`".

* `int_main_gap_all_orders`: for every `k : ℕ` the gap bound of `Integrality.IntMain.int_main_gap` is `O(c^{-k})`;
* `int_main_gap_exp_small`: the gap is eventually `≤ exp(-γ c^{1/3})` for every `γ`;
* `int_optimiser_first_cluster_c0`: crossing measures supported on `[T_ℤ, ∞)` (the integer optimisers of `int:obstr`
  among them, `int_optimiser_exists`) have the first-cluster mass asymptotics of `sr:single-level` (b) with `b = c_0^*`;
* `int_main_five_term`: the integer optimum `Δ_best^ℤ = c̃/12 + T_ℤ` obeys the two-sided five-term expansion of
  `UpperGWUncond.ctu_main_gw_uncond` (same constants, `-C_- c^{-1} ≤ remainder ≤ C_+ c^{-1} log c`).

Class: proved. General mixtures and dominated sources claim no five-term expansion (`pmix:nonscope`), as in the paper.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.IntMainFiveTerm

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.Integrality
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Rigidity

/-- **`int:main` gap, every power-law order**: for every `k : ℕ` there are `C, c₀` with
`0 ≤ Δ_best^ℝ(c) - Δ_best^ℤ(c) ≤ C c^{-k}` for `c ≥ c₀`. -/
theorem int_main_gap_all_orders (prob : FixedWeightProblem) (k : ℕ) :
    ∃ C c₀ : ℝ, 0 < C ∧ 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
      0 ≤ prob.Delta_best c - constrainedDeltaBestInt prob c ∅ ∧
      prob.Delta_best c - constrainedDeltaBestInt prob c ∅ ≤ C * c ^ (-(k : ℝ)) := by
  obtain ⟨C, c₂, hC, hc₂, h⟩ := int_main_gap prob
  set L : ℝ := 2 / 3 * Real.arsinh 1 with hL
  have hLpos : 0 < L := by
    have : 0 < Real.arsinh 1 := Real.arsinh_pos_iff.mpr one_pos
    rw [hL]; positivity
  set N : ℕ := k + 3 with hN
  refine ⟨C * (N.factorial / L ^ N), max (max c₂ 1) (Real.exp 1), by positivity, ?_, fun c hc => ?_⟩
  · exact (le_max_right _ _).trans (le_max_left _ _)
  have hc2 : c₂ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hce : Real.exp 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  obtain ⟨h0, h1⟩ := h hc2
  refine ⟨h0, h1.trans ?_⟩
  -- the three factors
  have hlog : 1 ≤ Real.log c := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hce
  have hpow : c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2 ≤ c ^ ((17 : ℝ) / 6) := by
    apply div_le_self (Real.rpow_nonneg hc0.le _)
    nlinarith only [hlog]
  have hG : 0 ≤ Real.pi * Aopt / xiStar * c ^ ((1 : ℝ) / 3) := by
    have := Aopt_pos; have := xiStar_pos
    positivity
  have hexp : Real.exp (-((2 / 3 * Real.arsinh 1) * c + (Real.pi * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) ≤
      N.factorial / (L * c) ^ N := by
    have h1 : Real.exp (-((2 / 3 * Real.arsinh 1) * c + (Real.pi * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) ≤
        Real.exp (-(L * c)) := by
      apply Real.exp_le_exp.mpr
      rw [hL]; linarith only [hG]
    have h2 := Real.pow_div_factorial_le_exp (L * c) (by positivity) N
    have h3 : Real.exp (-(L * c)) = (Real.exp (L * c))⁻¹ := Real.exp_neg _
    have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
    have hp : (0 : ℝ) < (L * c) ^ N := by positivity
    refine h1.trans ?_
    rw [h3]
    calc (Real.exp (L * c))⁻¹ ≤ ((L * c) ^ N / N.factorial)⁻¹ :=
          inv_anti₀ (by positivity) h2
      _ = N.factorial / (L * c) ^ N := by rw [inv_div]
  have hcN : c ^ ((17 : ℝ) / 6) / c ^ N ≤ c ^ (-(k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hc0]
    apply Real.rpow_le_rpow_of_exponent_le hc1
    rw [hN]; push_cast; linarith
  have hE : 0 ≤ Real.exp (-((2 / 3 * Real.arsinh 1) * c + (Real.pi * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) :=
    (Real.exp_pos _).le
  have hP : 0 ≤ c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2 := by
    have : 0 < Real.log c := by linarith
    positivity
  calc C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
        Real.exp (-((2 / 3 * Real.arsinh 1) * c + (Real.pi * Aopt / xiStar) * c ^ ((1 : ℝ) / 3)))
      ≤ C * c ^ ((17 : ℝ) / 6) * (N.factorial / (L * c) ^ N) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hexp hE (by positivity)
    _ = C * (N.factorial / L ^ N) * (c ^ ((17 : ℝ) / 6) / c ^ N) := by
        rw [mul_pow]; field_simp
    _ ≤ C * (N.factorial / L ^ N) * c ^ (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_left hcN (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.IntMainFiveTerm.int_main_gap_all_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_gap_all_orders

/-- **The `int:main` gap is eventually `≤ exp(-γ c^{1/3})`, for every `γ`** (the gap is `exp(-L c)` up to a power). -/
theorem int_main_gap_exp_small (prob : FixedWeightProblem) (γ : ℝ) :
    ∀ᶠ c : ℝ in atTop, 0 ≤ prob.Delta_best c - constrainedDeltaBestInt prob c ∅ ∧
      prob.Delta_best c - constrainedDeltaBestInt prob c ∅ ≤ Real.exp (-γ * c ^ ((1 : ℝ) / 3)) := by
  obtain ⟨C, c₂, hC, hc₂, h⟩ := int_main_gap prob
  set L : ℝ := 2 / 3 * Real.arsinh 1 with hL
  have hLpos : 0 < L := by
    have : 0 < Real.arsinh 1 := Real.arsinh_pos_iff.mpr one_pos
    rw [hL]; positivity
  have hx : Tendsto (fun c : ℝ => c ^ ((1 : ℝ) / 3)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hpoly := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (17 / 2 : ℝ) 1 one_pos).comp hx).const_mul C
  have hsmall : ∀ᶠ c : ℝ in atTop, C * ((c ^ ((1 : ℝ) / 3)) ^ (17 / 2 : ℝ) *
      Real.exp (-1 * c ^ ((1 : ℝ) / 3))) < 1 :=
    hpoly.eventually (gt_mem_nhds (by simp))
  filter_upwards [hsmall, hx.eventually_ge_atTop (max 1 ((|γ| + 1) / L)), eventually_ge_atTop c₂,
    eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (1 : ℝ)] with c hs hxc hc2 hce hc1
  obtain ⟨h0, h1⟩ := h hc2
  refine ⟨h0, h1.trans ?_⟩
  have hc0 : 0 < c := by linarith
  set x : ℝ := c ^ ((1 : ℝ) / 3) with hxdef
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hxc
  have hxL : (|γ| + 1) / L ≤ x := (le_max_right _ _).trans hxc
  have hc3 : c = x ^ 3 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have h176 : c ^ ((17 : ℝ) / 6) = x ^ (17 / 2 : ℝ) := by
    rw [hxdef, ← Real.rpow_mul hc0.le]; norm_num
  have hlog : 1 ≤ Real.log c := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hce
  have hG : 0 ≤ Real.pi * Aopt / xiStar * x := by
    have := Aopt_pos; have := xiStar_pos
    positivity
  have hpow : c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2 ≤ c ^ ((17 : ℝ) / 6) := by
    apply div_le_self (Real.rpow_nonneg hc0.le _)
    nlinarith only [hlog]
  have hLx : (γ + 1) * x ≤ L * c := by
    have h1 : (|γ| + 1) ≤ L * x := by
      have := (div_le_iff₀ hLpos).mp hxL; linarith only [this]
    have h2 : (γ + 1) ≤ |γ| + 1 := by linarith only [le_abs_self γ]
    rw [hc3]
    have hx0 : 0 ≤ x := by linarith
    have h3 : (|γ| + 1) * x ≤ (L * x) * x := mul_le_mul_of_nonneg_right h1 hx0
    have h4 : (L * x) * x * 1 ≤ (L * x) * x * x :=
      mul_le_mul_of_nonneg_left hx1 (by nlinarith only [h1, abs_nonneg γ, hx0])
    have h5 : (γ + 1) * x ≤ (|γ| + 1) * x := mul_le_mul_of_nonneg_right h2 hx0
    have h6 : L * x ^ 3 = (L * x) * x * x := by ring
    rw [h6]
    nlinarith only [h3, h4, h5]
  have hexp1 : Real.exp (-((2 / 3 * Real.arsinh 1) * c + (Real.pi * Aopt / xiStar) * x)) ≤
      Real.exp (-γ * x) * Real.exp (-1 * x) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← hL]; nlinarith only [hLx, hG]
  have hE0 : 0 ≤ Real.exp (-γ * x) := (Real.exp_pos _).le
  have hP : 0 ≤ c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2 := by
    have : 0 < Real.log c := by linarith
    positivity
  calc C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
        Real.exp (-((2 / 3 * Real.arsinh 1) * c + (Real.pi * Aopt / xiStar) * x))
      ≤ C * c ^ ((17 : ℝ) / 6) * (Real.exp (-γ * x) * Real.exp (-1 * x)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hexp1 (Real.exp_pos _).le (by positivity)
    _ = (C * (x ^ (17 / 2 : ℝ) * Real.exp (-1 * x))) * Real.exp (-γ * x) := by rw [h176]; ring
    _ ≤ 1 * Real.exp (-γ * x) := mul_le_mul_of_nonneg_right hs.le hE0
    _ = Real.exp (-γ * x) := one_mul _

/-- Integer-counting crossing measures supported on `[T_ℤ, ∞)` exist for all large `c` (the integer optimisers of
`int:obstr` (a)). -/
theorem int_optimiser_exists (prob : FixedWeightProblem) :
    ∀ᶠ c : ℝ in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c / 12),
      meas.ν (Ici (constrainedIntThreshold prob c ∅))ᶜ = 0 ∧ IsIntegerCounting meas.ν := by
  obtain ⟨c₀, B₀, hc₀, -, hbd⟩ := fixedWeight_T_V_sub_TStar_bounded prob
  filter_upwards [int_main_gap_exp_small prob 0, eventually_ge_atTop c₀,
    eventually_ge_atTop (max 1 ((B₀ + 1) / xiBar + 1))] with c hg hc hc'
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc'
  have hpos : 0 < TStar c - (B₀ + 1) := TStar_sub_pos_of_large (D_minus := B₀ + 1) (by
    have : (B₀ + 1) / xiBar + 1 ≤ c := (le_max_right _ _).trans hc'
    exact max_le hc1 this)
  have hTV : TStar c - B₀ ≤ prob.T_V c := by linarith [(abs_le.mp (hbd hc)).1]
  have hshift : 12 * prob.totalShift ≤ c := (le_max_right _ _).trans hc₀ |>.trans hc
  have hne : (constrainedIntGaps prob c ∅).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hT0 : constrainedIntThreshold prob c ∅ = 0 := by
      unfold constrainedIntThreshold; rw [hemp]; exact Real.sSup_empty
    have hD : constrainedDeltaBestInt prob c ∅ = c / 12 := by
      unfold constrainedDeltaBestInt; rw [hT0]; ring
    have hR : prob.Delta_best c = c / 12 + prob.T_V c := rfl
    have := hg.2
    rw [hD, hR] at this
    simp at this
    linarith
  obtain ⟨-, ⟨⟨-, meas, hν, hint⟩, -⟩, -, -⟩ := int_obstr_a prob (by linarith) hshift
    isCompact_empty (Set.empty_subset _) hne
  exact ⟨meas, by simpa using hν, hint⟩

/-- **Integer spectra and `sr:single-level` (b) with `b = c_0^*`** (`integrality.tex` `int:main`, last sentences:
"the first-cluster prefactor is that of `dsl:near-opt-mass`"; `sr:ed1-asym`). For every `prob : FixedWeightProblem`,
`r ∈ (0, |a_1 - a_2|)`, `γ > 2π r/(3β)`, `c_n → ∞` and crossing measures `ν_n` at `c_n/12` supported on
`[T_ℤ(c_n), ∞)` (in particular the integer optimisers, which exist for all large `c` by `int_optimiser_exists`), the raw
first-cluster mass `ν_n({|u_{c_n}(t) - a_1| < r})` is asymptotic to
`amp · Ai'(a_1)^{-2} · c_n^{-1/6} · exp[(2/3) arsinh(1) c_n + (2π|a_1|/(3β)) c_n^{1/3} + (π/ξ_*) c_0^*(w,Q)]`. -/
theorem int_optimiser_first_cluster_c0 (prob : FixedWeightProblem) {r γ : ℝ}
    (hr_pos : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) (ν_seq : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12),
      ν_seq n = meas.ν ∧ meas.ν (Ici (constrainedIntThreshold prob (c n) ∅))ᶜ = 0) :
    let amp : ℝ := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (prob.w - 1) *
      prob.nullPoly (Real.exp (-4 * Real.pi * xiStar)) / (Real.sqrt 3 * betaTip)
    Tendsto (fun n => (ν_seq n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
        (amp * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
          Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
            (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
            (Real.pi / xiStar) * Mixtures.c0StarOf prob.w prob.hw prob)))
      atTop (𝓝 1) := by
  intro amp
  have hγ' : (0 : ℝ) < γ := lt_of_le_of_lt (by have := betaTip_pos; positivity) hγ
  have hg := hc.eventually (int_main_gap_exp_small prob γ)
  refine SingleLevelC0Star.one_level_near_opt_mass_c0 prob hr_pos hr_sep hγ hc
    (η := fun n => prob.T_V (c n) - constrainedIntThreshold prob (c n) ∅) ?_ ν_seq ?_
  · filter_upwards [hg] with n hn
    have hD : prob.Delta_best (c n) - constrainedDeltaBestInt prob (c n) ∅ =
        prob.T_V (c n) - constrainedIntThreshold prob (c n) ∅ := by
      unfold constrainedDeltaBestInt; rw [show prob.Delta_best (c n) = c n / 12 + prob.T_V (c n) from rfl]; ring
    rw [hD] at hn
    exact hn
  · filter_upwards [hν] with n ⟨meas, h1, h2⟩
    exact ⟨meas, h1, by simpa using h2⟩

/-- **`int:main`, five-term expansion of the integer optimum at fixed `(w,Q)`** (`integrality.tex` Theorem INT-3,
"in particular" clause, with `ctu:main`): for every `prob : FixedWeightProblem` there are `C₋, C₊ > 0` and `c₀` such that for
all `c ≥ c₀`, with `Δ_best^ℤ = c̃/12 + T_ℤ` (`constrainedDeltaBestInt prob c ∅`), the five terms are those of `ctu:main`
(`c₀* = c0StarOf g₁`, `d₂* = d2StarOf g₁ g₃`, `g₁ = g1OutWA`, `g₃ = g3OutWA` of `jetAmplitude_nullAmp prob`):
`c/Λ_V + A_opt c^{1/3} + c₀* + c₁^Langer c^{-1/3} + d₂* c^{-2/3} - C₋ c^{-1} ≤ Δ_best^ℤ(c)` and
`Δ_best^ℤ(c) ≤ c/Λ_V + A_opt c^{1/3} + c₀* + c₁^Langer c^{-1/3} + d₂* c^{-2/3} + C₊ c^{-1} log c`. -/
theorem int_main_five_term (prob : FixedWeightProblem) :
    let g1 := Mixtures.g1OutWA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob)
    let g3 := Mixtures.g3OutWA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob)
    ∃ Cm Cp c₀ : ℝ, 0 < Cm ∧ 0 < Cp ∧ ∀ c : ℝ, c₀ ≤ c →
      c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + FiveTerm.c0StarOf g1 + c1Langer * c ^ (-(1 / 3) : ℝ) +
            FiveTerm.d2StarOf g1 g3 * c ^ (-(2 / 3) : ℝ) - Cm * c ^ (-1 : ℝ) ≤
          constrainedDeltaBestInt prob c ∅ ∧
      constrainedDeltaBestInt prob c ∅ ≤
        c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + FiveTerm.c0StarOf g1 + c1Langer * c ^ (-(1 / 3) : ℝ) +
            FiveTerm.d2StarOf g1 g3 * c ^ (-(2 / 3) : ℝ) + Cp * c ^ (-1 : ℝ) * Real.log c := by
  intro g1 g3
  obtain ⟨Cm, Cp, c₁, hCm, hCp, hmain⟩ := UpperGWUncond.ctu_main_gw_uncond prob
  obtain ⟨C, c₂, hC, hc₂, hgap⟩ := int_main_gap_all_orders prob 1
  refine ⟨Cm + C, Cp, max c₁ c₂, by positivity, hCp, fun c hc => ?_⟩
  have hc1 : c₁ ≤ c := (le_max_left _ _).trans hc
  have hc2' : c₂ ≤ c := (le_max_right _ _).trans hc
  obtain ⟨hL, hU⟩ := hmain c hc1
  obtain ⟨hg0, hg1⟩ := hgap c hc2'
  have hneg : c ^ (-((1 : ℕ) : ℝ)) = c ^ (-1 : ℝ) := by norm_num
  rw [hneg] at hg1
  refine ⟨?_, ?_⟩
  · nlinarith only [hL, hg1, hg0]
  · linarith only [hU, hg0]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.IntMainFiveTerm.int_main_five_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_five_term

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.IntMainFiveTerm.int_main_gap_exp_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_gap_exp_small

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.IntMainFiveTerm.int_optimiser_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_optimiser_exists

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.IntMainFiveTerm.int_optimiser_first_cluster_c0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_optimiser_first_cluster_c0

end FormalResearch.ModularBootstrap.FiveTerm.IntMainFiveTerm
