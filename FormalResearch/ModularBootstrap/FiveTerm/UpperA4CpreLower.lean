module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperB0Limit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeSaddleData

/-!
# FIVE-U assembly A4, step (δ): the lower bound `C_pre ≥ c_0` near the tip

From the `E4` closeness clause at `x ∈ [ξ_*, ξ_* + X]`,
`|C_pre(x) - 2√(2/(3x)) R(x)| ≤ λ · 2√(2/(3x)) |R(x)|` with `R(x) = Re B_{0,ev}(-a(x); a(x))` and `λ = C(δ + c⁻¹) ≤ 1/2`,
one gets `C_pre(x) ≥ (1/2) · 2√(2/(3x)) R(x)`. The real part of the saddle value is bounded below,
`R(x) ≥ L/2` for `a(x) ≤ 0` small (`B0ev_saddle_re_lower`, from `B0raw → L > 0` at the saddle, as in
`B0ev_saddle_norm_lower`), and `a(x)` is small and `≤ 0` on `[ξ_*, ξ_* + X]` by the tip chart (`upperTip_chart`).
The constants `X`, `e0 = 1/2`, `c_0 = (1/2)(L/2) 2√(2/(3(ξ_*+1)))` are absolute (independent of `c`, `δ`, `C`, `Cpre`).
Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4CpreLower

open UpperDesign

/-- **Real part at the saddle**: there are `L > 0`, `ε > 0` with `Re B_{0,ev}(-a; a) ≥ L/2` for every `a ≤ 0`
with `|a| < ε` (`L = B_0(0;0)`).  Class: proved. -/
lemma B0ev_saddle_re_lower : ∃ L ε : ℝ, 0 < L ∧ 0 < ε ∧
    ∀ a : ℝ, a ≤ 0 → |a| < ε → L / 2 ≤ (B0ev (-(a : ℂ)) (a : ℂ)).re := by
  obtain ⟨L, hL, -, hBev, ht⟩ := B0_zero_zero_pos
  have hmap : Tendsto (fun a : ℝ => (((√(-a) : ℝ) : ℂ), (a : ℂ))) (𝓝[<] (0 : ℝ)) sNeZeroNhds := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hts : Tendsto (fun a : ℝ => ((√(-a) : ℝ) : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
        have hc : Continuous fun a : ℝ => ((√(-a) : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp (continuous_neg.sqrt)
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
      have hta : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
      exact (hts.prodMk_nhds hta).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have ha' : a < 0 := ha
      have : 0 < √(-a) := Real.sqrt_pos.mpr (by linarith)
      exact_mod_cast this.ne'
  have hball : ∀ᶠ a : ℝ in 𝓝[<] (0 : ℝ),
      dist (B0raw (((√(-a) : ℝ) : ℂ)) (a : ℂ)) (L : ℂ) < L / 2 := by
    have := (ht.comp hmap).eventually (Metric.ball_mem_nhds (L : ℂ) (half_pos hL))
    simpa only [Function.comp_def] using this
  have h1 := (eventually_nhdsWithin_iff).mp hball
  have h2 : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), a < 0 → L / 2 ≤ (B0ev (-(a : ℂ)) (a : ℂ)).re := by
    filter_upwards [h1, saddle_data] with a hb hsd ha
    obtain ⟨v, -, hV, -, hexp, -⟩ := hsd ha
    rw [B0ev_eq_B0raw_saddle ha hV hexp]
    have hd := hb (Set.mem_Iio.mpr ha)
    rw [dist_eq_norm] at hd
    have hn := Complex.abs_re_le_norm (B0raw (((√(-a) : ℝ) : ℂ)) (a : ℂ) - (L : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at hn
    have hlt := lt_of_le_of_lt hn hd
    linarith [neg_abs_le ((B0raw (((√(-a) : ℝ) : ℂ)) (a : ℂ)).re - L), (abs_lt.mp hlt).1]
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp h2
  refine ⟨L, ε, hL, hε, fun a ha haε => ?_⟩
  rcases ha.lt_or_eq with ha' | ha'
  · exact H (by rw [Real.dist_eq, sub_zero]; exact haε) ha'
  · rw [ha']
    simp only [Complex.ofReal_zero, neg_zero]
    rw [hBev, Complex.ofReal_re]
    linarith

/-- **Lower bound for `C_pre` near the tip** (`E4` closeness clause, `λ = C(δ+c⁻¹) ≤ 1/2`): there are absolute
`X, e0, c_0 > 0` such that, for `ξ_* ≤ x ≤ ξ_* + X` and `C(δ + c⁻¹) ≤ e0`, the closeness clause
`|C_pre x - 2√(2/(3x)) Re B_{0,ev}(-a;a)| ≤ C(δ+c⁻¹) · 2√(2/(3x)) |Re B_{0,ev}(-a;a)|` (`a = a(x)`) implies
`c_0 ≤ C_pre(x)`.  Here `e0 = 1/2`.  Class: proved. -/
theorem cpre_lower : ∃ X e0 c0 : ℝ, 0 < X ∧ 0 < e0 ∧ 0 < c0 ∧
    ∀ (Cpre : ℝ → ℝ) (C δ c x : ℝ), C * (δ + c⁻¹) ≤ e0 → xiStar ≤ x → x ≤ xiStar + X →
      |Cpre x - 2 * Real.sqrt (2 / (3 * x)) * (B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
        C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * x)) * |(B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|) →
      c0 ≤ Cpre x := by
  obtain ⟨L, ε, hL, hε, hRe⟩ := B0ev_saddle_re_lower
  obtain ⟨r, κ, a₁, hr, hκ, -, H⟩ := upperTip_chart
  have hξ := xiStar_pos
  have hX1 : min 1 (min (r / 2) (κ * ε / 2)) ≤ 1 := min_le_left _ _
  have hXr : min 1 (min (r / 2) (κ * ε / 2)) ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hXe : min 1 (min (r / 2) (κ * ε / 2)) ≤ κ * ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hX : 0 < min 1 (min (r / 2) (κ * ε / 2)) := lt_min one_pos (lt_min (by linarith) (by positivity))
  refine ⟨min 1 (min (r / 2) (κ * ε / 2)), 1 / 2, 1 / 2 * (L / 2) * (2 * Real.sqrt (2 / (3 * (xiStar + 1)))),
    hX, by norm_num, by positivity, ?_⟩
  intro Cpre C δ c x hlam hx hxX hcl
  have hxpos : 0 < x := by linarith
  have hxr : |x - xiStar| < r := by
    rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨-, hκA, -, hsign, -, -, -⟩ := H x hxr
  have ha_nonpos : aOfX x ≤ 0 := by
    rcases eq_or_lt_of_le hx with h | h
    · exact le_of_eq (by rw [← h, UpperA4Neg.aOfX_xiStar])
    · exact (hsign h).le
  have ha_small : |aOfX x| < ε := by
    rw [abs_of_nonneg (sub_nonneg.2 hx)] at hκA
    have h1 : κ * |aOfX x| ≤ κ * (ε / 2) := by linarith
    have h2 : |aOfX x| ≤ ε / 2 := le_of_mul_le_mul_left h1 hκ
    linarith
  have hRe' := hRe (aOfX x) ha_nonpos (by rw [abs_of_nonpos ha_nonpos] at ha_small ⊢; exact ha_small)
  have hR0 : |(B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| = (B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re :=
    abs_of_pos (by linarith [hRe', hL])
  rw [hR0] at hcl
  have hs0 : 0 ≤ 2 * Real.sqrt (2 / (3 * x)) := by positivity
  have hmul : C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * x)) * (B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re) ≤
      1 / 2 * (2 * Real.sqrt (2 / (3 * x)) * (B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re) :=
    mul_le_mul_of_nonneg_right hlam (mul_nonneg hs0 (by linarith [hRe', hL]))
  have h3 := (abs_le.mp (hcl.trans hmul)).1
  -- comparison of the square root at x with its value at ξ_* + 1
  have hq : 2 / (3 * (xiStar + 1)) ≤ 2 / (3 * x) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hsq : Real.sqrt (2 / (3 * (xiStar + 1))) ≤ Real.sqrt (2 / (3 * x)) := Real.sqrt_le_sqrt hq
  have hprod : (2 * Real.sqrt (2 / (3 * (xiStar + 1)))) * (L / 2) ≤
      (2 * Real.sqrt (2 / (3 * x))) * (B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re :=
    mul_le_mul (by linarith) hRe' (by linarith) (by positivity)
  linarith only [h3, hprod]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4CpreLower.cpre_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cpre_lower

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4CpreLower.B0ev_saddle_re_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0ev_saddle_re_lower

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4CpreLower
