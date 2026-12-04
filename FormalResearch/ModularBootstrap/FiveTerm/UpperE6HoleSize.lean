module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6S5Tilde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Low

/-!
# FIVE-U package E6, step S8 (D3): sizes of `χ̃'` at the hole

`s1_size_low`: for `a ≥ ν₀ c/4` (`s1_size`: `a ≥ N_split`) and `c` large, `xj1 a / 2 ≤ χ̃'(a) ≤ (3/2) xj1 a`, `χ̃'(a) ≤ A/c` and `a χ̃'(a)² ≤ A/c`.
Inputs: `ray_bounds` (`C⁻¹ c (1+x) ≤ M_c' ≤ C c (1+x)` for `x ≥ ξ_* + r₀`), `chiSh_sizes`/`epsA_ge` (`χ^sh_a ≥ ξ_* + r₀`
for `a ≥ ν₀ c/2`) and the mean-value growth `a ≤ (2ν₀ + C) c (1+χ^sh_a)²` (from `M_c(χ^sh_a) = a - 1/4`).
These are the `n σ²` and `σ` terms of `s3_chiTilde`/`hole_glue`.  Class: proved.
-/

@[expose] public section

open Set Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1 FormalResearch.ModularBootstrap.Upper.Comb

/-- Mean-value upper growth of `M_c` on a ray where `0 < M_c' ≤ C c (1 + y)` on `[u, y]`. -/
lemma mc_growth_upOf (D : OuterStrip.OuterStripDatum) (P : CutoffParams) {c C y0 : ℝ} (hC : 0 < C) (hc : 0 < c) (hy0 : 0 ≤ y0)
    (hr : ∀ x : ℝ, y0 ≤ x → C⁻¹ * (c * (1 + x)) ≤ deriv (McOf D P c) x)
    (hu : ∀ x : ℝ, y0 ≤ x → deriv (McOf D P c) x ≤ C * (c * (1 + x))) {v : ℝ} (hv : y0 ≤ v) :
    McOf D P c v - McOf D P c y0 ≤ C * (c * (1 + v)) * (v - y0) := by
  have hpos : ∀ x : ℝ, y0 ≤ x → 0 < C⁻¹ * (c * (1 + x)) := fun x hx => by
    have : 0 < 1 + x := by linarith
    positivity
  have hd : ∀ x : ℝ, y0 ≤ x → DifferentiableAt ℝ (McOf D P c) x := fun x hx =>
    differentiableAt_of_deriv_ne_zero (ne_of_gt (lt_of_lt_of_le (hpos x hx) (hr x hx)))
  refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc y0 v) (f := McOf D P c) ?_ ?_ ?_
    y0 (left_mem_Icc.mpr hv) v (right_mem_Icc.mpr hv) hv
  · exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd x hx.1.le).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    refine (hu x hx.1.le).trans ?_
    have : 0 ≤ C * c := by positivity
    nlinarith only [this, hx.2]

lemma mc_growth_up (P : CutoffParams) {c C y0 : ℝ} (hC : 0 < C) (hc : 0 < c) (hy0 : 0 ≤ y0)
    (hr : ∀ x : ℝ, y0 ≤ x → C⁻¹ * (c * (1 + x)) ≤ deriv (Mc P c) x)
    (hu : ∀ x : ℝ, y0 ≤ x → deriv (Mc P c) x ≤ C * (c * (1 + x))) {v : ℝ} (hv : y0 ≤ v) :
    Mc P c v - Mc P c y0 ≤ C * (c * (1 + v)) * (v - y0) :=
  mc_growth_upOf OuterStrip.virasoroOuterStripDatum P hC hc hy0 hr hu hv

theorem s1_size_lowOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ A c1 : ℝ, 0 ≤ A ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, P.ν0 * c / 4 ≤ a →
      0 < xj1Of D.toOuterStripDatum P c a ∧ xj1Of D.toOuterStripDatum P c a / 2 ≤ deriv (chiTildeOf D P c) a ∧ deriv (chiTildeOf D P c) a ≤ 3 / 2 * xj1Of D.toOuterStripDatum P c a ∧
      deriv (chiTildeOf D P c) a ≤ A / c ∧ a * deriv (chiTildeOf D P c) a ^ 2 ≤ A / c := by
  obtain ⟨Cr, c1r', hCr, hc1r', hrat⟩ := tilde_ratioOf D P hν
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  have hxi := xiStar_pos
  have hνh : 0 < P.ν0 / 4 := by positivity
  set r0 : ℝ := K⁻¹ * min 1 ((P.ν0 / 4 / kTip) ^ 2) with hr0
  have hr00 : 0 < r0 := by
    have : 0 < min 1 ((P.ν0 / 4 / kTip) ^ 2) := lt_min one_pos (by positivity)
    positivity
  obtain ⟨C, hC, c1r, hc1r, hray⟩ := ray_boundsOf D.toOuterStripDatum P hr00
  have hC0 : 0 < C := by linarith
  refine ⟨3 * ((2 * P.ν0 + C) * C ^ 2) + 3 * C,
    max (max (max c1r' c1x) c1r) (max (4 / P.ν0) (4 * Cr / P.ν0)), by positivity,
    le_trans hc1x (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun c hc a haN => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcr', hcx⟩, hcr⟩, hcN, hcCr⟩ := hc
  have hc0 : 0 < c := by linarith [hc1x]
  have hNge := nsplit_ge P (le_trans (div_le_div_of_nonneg_right (by norm_num) hν0.le) hcN)
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  set N : ℝ := (Nsplit P c : ℝ) with hN
  have h2N : 2 * N ≤ kTip / 5 * c := by nlinarith only [hNle, hν, hc0]
  have hCra : Cr ≤ a := by
    have := (div_le_iff₀ hν0).mp hcCr
    nlinarith only [this, haN]
  have hc4 : 1 ≤ P.ν0 * c / 4 := by
    have := (div_le_iff₀ hν0).mp hcN
    linarith
  have ha1 : 1 ≤ a := le_trans hc4 haN
  have ha0 : 0 < a := by linarith
  have h2N1 : 1 ≤ 2 * N := by linarith [hNge.1]
  -- `χ^sh_b ≥ ξ_* + r₀` for N ≤ b ≤ 2N
  have hlow : ∀ b : ℝ, P.ν0 * c / 4 ≤ b → b ≤ 2 * N → xiStar + r0 ≤ chiShOf D.toOuterStripDatum P c b := by
    intro b hb1 hb2
    have hb1' : 1 ≤ b := le_trans hc4 hb1
    obtain ⟨-, hlo, -⟩ := hsz c hcx b hb1' (by nlinarith only [hb2, h2N, hk, hc0])
    have heps := epsA_ge hνh hc0 (show P.ν0 / 4 * c ≤ b by nlinarith only [hb1])
    have : K⁻¹ * min 1 ((P.ν0 / 4 / kTip) ^ 2) ≤ K⁻¹ * epsA c b :=
      mul_le_mul_of_nonneg_left heps (by positivity)
    linarith
  obtain ⟨hy0sp, hy0M, hy0min⟩ := chiShOf_spec D.toOuterStripDatum P hc0 h2N1
  set y0 := chiShOf D.toOuterStripDatum P c (2 * N) with hy0
  have hy0r : xiStar + r0 ≤ y0 := hlow (2 * N) (by linarith [hNge.2]) le_rfl
  obtain ⟨hysp, hyM, hymin⟩ := chiShOf_spec D.toOuterStripDatum P hc0 ha1
  set y := chiShOf D.toOuterStripDatum P c a with hy
  have hyr : xiStar + r0 ≤ y := by
    by_cases h : a ≤ 2 * N
    · exact hlow a haN h
    · have h' := not_le.mp h
      have hy0y : y0 ≤ y := by
        by_contra hh
        have := hy0min y (by linarith) (not_le.mp hh)
        linarith
      linarith
  obtain ⟨hMlow, hMup, -⟩ := hray c hcr y hyr
  have hy1 : 0 < 1 + y := by linarith
  have hMp : 0 < deriv (McOf D.toOuterStripDatum P c) y := lt_of_lt_of_le (by positivity) hMlow
  have hxj : xj1Of D.toOuterStripDatum P c a = (deriv (McOf D.toOuterStripDatum P c) y)⁻¹ := rfl
  have hxj0 : 0 < xj1Of D.toOuterStripDatum P c a := by rw [hxj]; exact inv_pos.mpr hMp
  -- `xj1Of D.toOuterStripDatum ≤ C / c`
  have hxjC : xj1Of D.toOuterStripDatum P c a ≤ C / c := by
    rw [hxj]
    have h1 : C⁻¹ * c ≤ deriv (McOf D.toOuterStripDatum P c) y := by
      refine le_trans ?_ hMlow
      have : 0 ≤ C⁻¹ * c := by positivity
      nlinarith only [this, hy1, hyr, hr00, hxi]
    have h2 : 0 < C⁻¹ * c := by positivity
    calc (deriv (McOf D.toOuterStripDatum P c) y)⁻¹ ≤ (C⁻¹ * c)⁻¹ := inv_anti₀ h2 h1
      _ = C / c := by field_simp
  -- `a ≤ (2ν₀ + C) c (1+y)²`
  have haM : a ≤ (2 * P.ν0 + C) * c * (1 + y) ^ 2 := by
    have hy1' : 1 ≤ (1 + y) ^ 2 := by nlinarith only [hyr, hr00, hxi]
    have hc2 : 0 ≤ c * (1 + y) ^ 2 := by positivity
    by_cases h : a ≤ 2 * N
    · have e1 : c ≤ c * (1 + y) ^ 2 := le_mul_of_one_le_right hc0.le hy1'
      have e2 : 0 ≤ C * (c * (1 + y) ^ 2) := by positivity
      nlinarith only [h, hNle, e1, e2, hν0]
    · have h' := not_le.mp h
      have hy0y : y0 ≤ y := by
        by_contra hh
        have := hy0min y (by linarith) (not_le.mp hh)
        linarith
      have hr' : ∀ x : ℝ, y0 ≤ x → C⁻¹ * (c * (1 + x)) ≤ deriv (McOf D.toOuterStripDatum P c) x := fun x hx =>
        (hray c hcr x (by linarith)).1
      have hu' : ∀ x : ℝ, y0 ≤ x → deriv (McOf D.toOuterStripDatum P c) x ≤ C * (c * (1 + x)) := fun x hx =>
        (hray c hcr x (by linarith)).2.1
      have hg := mc_growth_upOf D.toOuterStripDatum P hC0 hc0 (by linarith) hr' hu' hy0y
      rw [hyM, hy0M] at hg
      have h3 : C * (c * (1 + y)) * (y - y0) ≤ C * (c * (1 + y) ^ 2) := by
        have : y - y0 ≤ 1 + y := by linarith
        have h4 : 0 ≤ C * (c * (1 + y)) := by positivity
        nlinarith only [mul_le_mul_of_nonneg_left this h4]
      have h5 : 2 * N ≤ 2 * P.ν0 * c := by linarith
      have e1 : c ≤ c * (1 + y) ^ 2 := le_mul_of_one_le_right hc0.le hy1'
      nlinarith only [hg, h3, h5, e1, hν0]
  -- `a xj1² ≤ B / c`
  have hB : a * xj1Of D.toOuterStripDatum P c a ^ 2 ≤ (2 * P.ν0 + C) * C ^ 2 / c := by
    have hxj2 : xj1Of D.toOuterStripDatum P c a ≤ C / (c * (1 + y)) := by
      rw [hxj]
      have h2 : 0 < C⁻¹ * (c * (1 + y)) := by positivity
      calc (deriv (McOf D.toOuterStripDatum P c) y)⁻¹ ≤ (C⁻¹ * (c * (1 + y)))⁻¹ := inv_anti₀ h2 hMlow
        _ = C / (c * (1 + y)) := by field_simp
    have h3 : xj1Of D.toOuterStripDatum P c a ^ 2 ≤ (C / (c * (1 + y))) ^ 2 := pow_le_pow_left₀ hxj0.le hxj2 2
    calc a * xj1Of D.toOuterStripDatum P c a ^ 2 ≤ ((2 * P.ν0 + C) * c * (1 + y) ^ 2) * (C / (c * (1 + y))) ^ 2 :=
          mul_le_mul haM h3 (sq_nonneg _) (by positivity)
      _ = (2 * P.ν0 + C) * C ^ 2 / c := by field_simp
  -- the derivative of the taper
  have hder : xj1Of D.toOuterStripDatum P c a / 2 ≤ deriv (chiTildeOf D P c) a ∧ deriv (chiTildeOf D P c) a ≤ 3 / 2 * xj1Of D.toOuterStripDatum P c a := by
    by_cases h : a ≤ 2 * N
    · obtain ⟨-, h1, h2⟩ := (hrat c hcr').1 a hCra h
      exact ⟨h1, h2⟩
    · rw [(hrat c hcr').2 a (not_le.mp h)]
      constructor <;> linarith
  obtain ⟨hd1, hd2⟩ := hder
  have hd0 : 0 ≤ deriv (chiTildeOf D P c) a := by linarith
  refine ⟨hxj0, hd1, hd2, ?_, ?_⟩
  · have h1 : 3 / 2 * xj1Of D.toOuterStripDatum P c a ≤ 3 / 2 * (C / c) := by linarith
    have h2 : 3 * C / c = 3 * C / c := rfl
    have : 3 / 2 * (C / c) ≤ (3 * ((2 * P.ν0 + C) * C ^ 2) + 3 * C) / c := by
      rw [show (3 * ((2 * P.ν0 + C) * C ^ 2) + 3 * C) / c = 3 * ((2 * P.ν0 + C) * C ^ 2) / c + 3 * C / c by ring,
        show 3 / 2 * (C / c) = 3 / 2 * C / c by ring]
      have : 0 ≤ 3 * ((2 * P.ν0 + C) * C ^ 2) / c := by positivity
      have : 3 / 2 * C / c ≤ 3 * C / c := div_le_div_of_nonneg_right (by linarith) hc0.le
      linarith
    linarith
  · have h1 : deriv (chiTildeOf D P c) a ^ 2 ≤ (3 / 2 * xj1Of D.toOuterStripDatum P c a) ^ 2 := pow_le_pow_left₀ hd0 hd2 2
    have h2 : a * deriv (chiTildeOf D P c) a ^ 2 ≤ a * (3 / 2 * xj1Of D.toOuterStripDatum P c a) ^ 2 := mul_le_mul_of_nonneg_left h1 ha0.le
    have h3 : a * (3 / 2 * xj1Of D.toOuterStripDatum P c a) ^ 2 = 9 / 4 * (a * xj1Of D.toOuterStripDatum P c a ^ 2) := by ring
    have h4 : 9 / 4 * (a * xj1Of D.toOuterStripDatum P c a ^ 2) ≤ 9 / 4 * ((2 * P.ν0 + C) * C ^ 2 / c) := by linarith
    have h5 : 9 / 4 * ((2 * P.ν0 + C) * C ^ 2 / c) ≤ (3 * ((2 * P.ν0 + C) * C ^ 2) + 3 * C) / c := by
      rw [show (3 * ((2 * P.ν0 + C) * C ^ 2) + 3 * C) / c = 3 * ((2 * P.ν0 + C) * C ^ 2) / c + 3 * C / c by ring,
        show 9 / 4 * ((2 * P.ν0 + C) * C ^ 2 / c) = 9 / 4 * ((2 * P.ν0 + C) * C ^ 2) / c by ring]
      have : 0 ≤ 3 * C / c := by positivity
      have : 9 / 4 * ((2 * P.ν0 + C) * C ^ 2) / c ≤ 3 * ((2 * P.ν0 + C) * C ^ 2) / c :=
        div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg (by positivity : (0:ℝ) ≤ 2 * P.ν0 + C) (sq_nonneg C)]) hc0.le
      linarith
    linarith

theorem s1_size_low (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ A c1 : ℝ, 0 ≤ A ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, P.ν0 * c / 4 ≤ a →
      0 < xj1 P c a ∧ xj1 P c a / 2 ≤ deriv (chiTilde P c) a ∧ deriv (chiTilde P c) a ≤ 3 / 2 * xj1 P c a ∧
      deriv (chiTilde P c) a ≤ A / c ∧ a * deriv (chiTilde P c) a ^ 2 ≤ A / c := by
  obtain ⟨A, c1, hA, hc1, h⟩ := s1_size_lowOf OuterStrip.virasoroOuterTipDatum P hν
  refine ⟨A, c1, hA, hc1, fun c hc a ha => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  have h1 := h c hc a ha
  rw [hfun] at h1
  exact h1

theorem s1_sizeOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ A c1 : ℝ, 0 ≤ A ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, (Nsplit P c : ℝ) ≤ a →
      0 < xj1Of D.toOuterStripDatum P c a ∧ xj1Of D.toOuterStripDatum P c a / 2 ≤ deriv (chiTildeOf D P c) a ∧ deriv (chiTildeOf D P c) a ≤ 3 / 2 * xj1Of D.toOuterStripDatum P c a ∧
      deriv (chiTildeOf D P c) a ≤ A / c ∧ a * deriv (chiTildeOf D P c) a ^ 2 ≤ A / c := by
  obtain ⟨A, c1, hA, hc1, h⟩ := s1_size_lowOf D P hν
  have hν0 := P.ν0_pos
  refine ⟨A, max c1 (2 / P.ν0), hA, le_trans hc1 (le_max_left _ _), fun c hc a ha => ?_⟩
  have hc' := max_le_iff.mp hc
  have := nsplit_ge P hc'.2
  exact h c hc'.1 a (by linarith [this.2])

theorem s1_size (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ A c1 : ℝ, 0 ≤ A ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, (Nsplit P c : ℝ) ≤ a →
      0 < xj1 P c a ∧ xj1 P c a / 2 ≤ deriv (chiTilde P c) a ∧ deriv (chiTilde P c) a ≤ 3 / 2 * xj1 P c a ∧
      deriv (chiTilde P c) a ≤ A / c ∧ a * deriv (chiTilde P c) a ^ 2 ≤ A / c := by
  obtain ⟨A, c1, hA, hc1, h⟩ := s1_sizeOf OuterStrip.virasoroOuterTipDatum P hν
  refine ⟨A, c1, hA, hc1, fun c hc a ha => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  have h1 := h c hc a ha
  rw [hfun] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.s1_size_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s1_size_low

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.s1_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s1_size

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
