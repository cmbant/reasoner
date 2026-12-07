module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatumGW

/-!
# `ctu:tip-window` (Lemma ctu.4a) as a standalone statement

Clauses (1), (2), (3) and the `χ₁^sh - ξ_* ≍ λ` half of (4), for every `FixedWeightProblem`, at the
general-weight datum `gwUpperDatum prob`; `M_c = McOf`, `χ_a^sh = chiShOf`, `λ = lam c`, `Ψ_δ = psiDeltaOf`.
-/

@[expose] public section

open Filter Topology Set
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Comb

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowStatement

lemma lam_pos {c : ℝ} (hc : 0 < c) : 0 < lam c := by
  unfold lam lambdaComb
  exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _

lemma lam_rpow_three_half {c : ℝ} (hc : 0 < c) : lam c ^ (3 / 2 : ℝ) = (kTip * c)⁻¹ := by
  unfold lam lambdaComb
  rw [← Real.rpow_mul (mul_pos kTip_pos hc).le, show (-(2 / 3 : ℝ)) * (3 / 2) = -1 by norm_num,
    Real.rpow_neg_one]

lemma tendsto_lam : Tendsto lam atTop (𝓝 0) := by
  unfold lam lambdaComb
  have h1 : Tendsto (fun c : ℝ => kTip * c) atTop atTop :=
    tendsto_id.const_mul_atTop kTip_pos
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp h1

lemma tendsto_c_mul_lam : Tendsto (fun c : ℝ => c * lam c) atTop atTop := by
  have h : Tendsto (fun c : ℝ => kTip ^ (-(2 / 3 : ℝ)) * c ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_atTop
      (Real.rpow_pos_of_pos kTip_pos _)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  unfold lam lambdaComb
  rw [Real.mul_rpow kTip_pos.le hc.le]
  calc kTip ^ (-(2 / 3 : ℝ)) * c ^ (1 / 3 : ℝ)
      = kTip ^ (-(2 / 3 : ℝ)) * (c ^ (1 : ℝ) * c ^ (-(2 / 3 : ℝ))) := by
        rw [← Real.rpow_add hc]; norm_num
    _ = c * (kTip ^ (-(2 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) := by rw [Real.rpow_one]; ring

/-- `c N(ξ_* + r) ≤ 1/4 · (1 + C₁ r)` for `0 ≤ r ≤ λ/4`. -/
lemma c_cumulN_le {c r : ℝ} (hc : 0 < c) (hr0 : 0 ≤ r) (hr : r ≤ lam c / 4) :
    c * cumulN (xiStar + r) ≤ 1 / 4 * (1 + c1K0 * r) := by
  obtain ⟨-, hup⟩ := cumulN_bounds hr0
  have hl := lam_pos hc
  have hk := kTip_pos
  have h1 : r ^ (3 / 2 : ℝ) ≤ lam c ^ (3 / 2 : ℝ) * (1 / 4) := by
    have hq : r / lam c ≤ 1 / 4 := by rw [div_le_iff₀ hl]; linarith
    have e : r = lam c * (r / lam c) := by field_simp
    have h2 : (r / lam c) ^ (3 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (div_nonneg hr0 hl.le) hq (by norm_num)
    have h3 : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h3
    calc r ^ (3 / 2 : ℝ) = (lam c * (r / lam c)) ^ (3 / 2 : ℝ) := by rw [← e]
      _ = lam c ^ (3 / 2 : ℝ) * (r / lam c) ^ (3 / 2 : ℝ) := Real.mul_rpow hl.le (div_nonneg hr0 hl.le)
      _ ≤ lam c ^ (3 / 2 : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
  rw [lam_rpow_three_half hc] at h1
  have hfac : 0 ≤ 1 + c1K0 * r := by have := c1K0_pos; positivity
  calc c * cumulN (xiStar + r) ≤ c * (kTip * r ^ (3 / 2 : ℝ) * (1 + c1K0 * r)) :=
        mul_le_mul_of_nonneg_left hup hc.le
    _ = (c * kTip * r ^ (3 / 2 : ℝ)) * (1 + c1K0 * r) := by ring
    _ ≤ (1 / 4) * (1 + c1K0 * r) := by
        apply mul_le_mul_of_nonneg_right _ hfac
        calc c * kTip * r ^ (3 / 2 : ℝ) ≤ c * kTip * ((kTip * c)⁻¹ * (1 / 4)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / 4 := by field_simp


/-- `ctu:tip-window` (2) for any `OuterStripDatum`: `M_c < 1/2` on `[ξ_*, ξ_* + λ/4]` and `M_c', M_c'' > 0` on
`[ξ_* + λ/4, ∞)` for `c` large (`c_♭ = 1/4`, `r_* = ∞`). -/
lemma tipWindow_Mc (D : OuterStripDatum) (P : CutoffParams) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ x : ℝ, xiStar ≤ x → x ≤ xiStar + lam c / 4 → McOf D P c x < 1 / 2) ∧
      (∀ x : ℝ, xiStar + lam c / 4 ≤ x →
        0 < deriv (McOf D P c) x ∧ 0 < deriv (deriv (McOf D P c)) x) := by
  obtain ⟨C1, hC1, hs⟩ := dphiOf_abs_le_sqrt D
  obtain ⟨C4, hC4, h4⟩ := outerS4aOf D
  have hk := kTip_pos
  have hpi := Real.pi_pos
  have hc1K := c1K0_pos
  set R0 : ℝ := max (2 * C4 / (3 * π * kTip)) (max (3 * C4 / (2 * π))
        (4 * (3 * kTip + 4 / 3) * C4 / (9 * π * kTip ^ 2))) with hR0
  set ε : ℝ := min (4 / (5 * c1K0)) (4 * (π / (5 * C1)) ^ 2) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have e1 : ∀ᶠ c : ℝ in atTop, lam c < ε := tendsto_lam.eventually (gt_mem_nhds hε0)
  have e2 : ∀ᶠ c : ℝ in atTop, R0 ≤ c * lam c / 4 :=
    (tendsto_c_mul_lam.atTop_div_const (by norm_num : (0 : ℝ) < 4)).eventually (eventually_ge_atTop R0)
  have e3 : ∀ᶠ c : ℝ in atTop, R0 ≤ c := eventually_ge_atTop R0
  have e4 : ∀ᶠ c : ℝ in atTop, (16 * P.Kδ) ^ 2 + 1 ≤ c := eventually_ge_atTop _
  obtain ⟨c1, hc1⟩ := eventually_atTop.mp (e1.and (e2.and (e3.and e4)))
  refine ⟨max c1 1, le_max_right _ _, fun c hc => ?_⟩
  obtain ⟨h1, h2, h3, h4'⟩ := hc1 c ((le_max_left _ _).trans hc)
  have hc1' : 1 ≤ c := (le_max_right _ _).trans hc
  have hK := P.Kδ_pos
  have hcK1 : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hcK1
  have hδ1 := delta_lt_quarter P h4'
  have hl := lam_pos hc0
  constructor
  · intro x hx0 hx1
    rcases hx0.eq_or_lt with rfl | hlt
    · rw [McOf_xiStar]; norm_num
    · set r := x - xiStar with hr
      have hr0 : 0 < r := sub_pos.mpr hlt
      have hrl : r ≤ lam c / 4 := by linarith
      have hx : x = xiStar + r := by rw [hr]; ring
      have hN := c_cumulN_le hc0 hr0.le hrl
      have hε1 : lam c < 4 / (5 * c1K0) := h1.trans_le (min_le_left _ _)
      have hε2 : lam c < 4 * (π / (5 * C1)) ^ 2 := h1.trans_le (min_le_right _ _)
      have hcr : c1K0 * r ≤ 1 / 5 := by
        have : lam c * (5 * c1K0) < 4 := by rwa [lt_div_iff₀ (by positivity)] at hε1
        nlinarith
      have hsq : √r ≤ π / (5 * C1) := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        nlinarith
      have hd := hs (delta P c) (x := x) hδ0.le (by linarith) hlt
      have hd2 : |D.dphi (delta P c) x| / (2 * π) ≤ 1 / 10 := by
        rw [div_le_iff₀ (by positivity)]
        calc |D.dphi (delta P c) x| ≤ C1 * √(x - xiStar) := hd
          _ ≤ C1 * (π / (5 * C1)) := mul_le_mul_of_nonneg_left hsq hC1.le
          _ = 1 / 10 * (2 * π) := by field_simp; ring
      unfold McOf
      have hle : D.dphi (delta P c) x / (2 * π) ≤ |D.dphi (delta P c) x| / (2 * π) :=
        div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      rw [hx] at hle ⊢
      rw [hx] at hd2
      nlinarith [hN, hcr, hle, hd2]
  · intro x hx
    have hlt : xiStar < x := by linarith
    have hcr : R0 ≤ c * (x - xiStar) := by
      calc R0 ≤ c * lam c / 4 := h2
        _ = c * (lam c / 4) := by ring
        _ ≤ c * (x - xiStar) := mul_le_mul_of_nonneg_left (by linarith) hc0.le
    obtain ⟨b1, -, b3, -⟩ := McOf_derivs_compare D P hc0 hlt hδ0 hδ1 hC4 h4 hcr h3
    have hρ := rhoU_pos hlt
    have hρ'pos : 0 < rhoUDeriv x := by have := rhoUDeriv_ge hlt; linarith
    exact ⟨lt_of_lt_of_le (by positivity) b1, lt_of_lt_of_le (by positivity) b3⟩


/-- `ctu:tip-window` (3), uniqueness part, for any `OuterStripDatum`: for `c` large and every `a ≥ 1` the equation
`M_c(x) = a - 1/4` has exactly one solution `x ≥ ξ_*` (namely `χ_a^sh`). -/
lemma tipWindow_unique (D : OuterStripDatum) (P : CutoffParams) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
      ∃! x : ℝ, xiStar ≤ x ∧ McOf D P c x = a - 1 / 4 := by
  obtain ⟨c1, hc1, hM⟩ := tipWindow_Mc D P
  refine ⟨c1, hc1, fun c hc a ha => ?_⟩
  have hc0 : 0 < c := by linarith [hc1.trans hc]
  obtain ⟨hlt, hspec, -⟩ := chiShOf_spec D P hc0 ha
  obtain ⟨hM1, hM2⟩ := hM c hc
  have hstrict : StrictMonoOn (McOf D P c) (Ici (xiStar + lam c / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      ((continuousOn_McOf D P c).mono (Ici_subset_Ici.mpr (by have := lam_pos hc0; linarith))) ?_
    intro x hx
    rw [interior_Ici] at hx
    exact (hM2 x (le_of_lt hx)).1
  have hbig : ∀ y : ℝ, xiStar ≤ y → McOf D P c y = a - 1 / 4 → xiStar + lam c / 4 ≤ y := by
    intro y hy hMy
    by_contra hcon
    have := hM1 y hy (by linarith)
    linarith
  refine ⟨chiShOf D P c a, ⟨hlt.le, hspec⟩, fun y ⟨hy, hMy⟩ => ?_⟩
  exact hstrict.injOn (hbig y hy hMy) (hbig _ hlt.le hspec) (by rw [hMy, hspec])

/-- `ctu:tip-window` (4), first half, for any `OuterStripDatum`: `χ_1^sh - ξ_* ≍ λ` (constant `4`). -/
lemma tipWindow_chi1 (D : OuterStripDatum) (P : CutoffParams) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      lam c / 4 ≤ chiShOf D P c 1 - xiStar ∧ chiShOf D P c 1 - xiStar ≤ 4 * lam c := by
  obtain ⟨c0, hc0, hq⟩ := quantile_N_boundsOf D P
  have hk := kTip_pos
  have hc1K := c1K0_pos
  have e1 : ∀ᶠ c : ℝ in atTop, lam c < 1 / (2 * (4 * c1K0)) :=
    tendsto_lam.eventually (gt_mem_nhds (by positivity))
  obtain ⟨c2, hc2⟩ := eventually_atTop.mp e1
  refine ⟨max c0 (max c2 1), le_trans hc0 (le_max_left _ _), fun c hc => ?_⟩
  have hcc0 : c0 ≤ c := (le_max_left _ _).trans hc
  have hcc2 : c2 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hcp : 0 < c := by linarith
  have hl := lam_pos hcp
  obtain ⟨hlt, -, hNlo, hNhi⟩ := hq c hcc0 1 le_rfl
  set r := chiShOf D P c 1 - xiStar with hr
  have hr0 : 0 < r := sub_pos.mpr hlt
  have hx : chiShOf D P c 1 = xiStar + r := by rw [hr]; ring
  rw [hx] at hNlo hNhi
  obtain ⟨hb1, hb2⟩ := cumulN_bounds hr0.le
  have hlam32 := lam_rpow_three_half hcp
  have hr32 : 0 < r ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hr0 _
  have h8 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  -- upper bound
  have hup : r ≤ 4 * lam c := by
    have h1 : c * kTip * r ^ (3 / 2 : ℝ) ≤ 9 / 8 := by
      have := mul_le_mul_of_nonneg_left hb1 hcp.le
      nlinarith [this, hNhi]
    have h2 : r ^ (3 / 2 : ℝ) ≤ (4 * lam c) ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hl.le, hlam32]
      have h5 : r ^ (3 / 2 : ℝ) ≤ 9 / 8 * (kTip * c)⁻¹ := by
        rw [le_mul_inv_iff₀ (by positivity)]; nlinarith [h1]
      rw [h8]
      calc r ^ (3 / 2 : ℝ) ≤ 9 / 8 * (kTip * c)⁻¹ := h5
        _ ≤ 8 * (kTip * c)⁻¹ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact (Real.rpow_le_rpow_iff hr0.le (by positivity) (by norm_num)).mp h2
  refine ⟨?_, hup⟩
  -- lower bound
  have hfac : 1 + c1K0 * r ≤ 2 := by
    have := hc2 c hcc2
    have : lam c * (2 * (4 * c1K0)) < 1 := by rwa [lt_div_iff₀ (by positivity)] at this
    nlinarith
  have h1 : 3 / 8 ≤ c * kTip * r ^ (3 / 2 : ℝ) * 2 := by
    have h3 : c * cumulN (xiStar + r) ≤ c * (kTip * r ^ (3 / 2 : ℝ) * (1 + c1K0 * r)) :=
      mul_le_mul_of_nonneg_left hb2 hcp.le
    have h4 : kTip * r ^ (3 / 2 : ℝ) * (1 + c1K0 * r) ≤ kTip * r ^ (3 / 2 : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h4 hcp.le]
  have h2 : (lam c / 4) ^ (3 / 2 : ℝ) ≤ r ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow hl.le (by norm_num), hlam32]
    rw [h8]
    have hkc : 0 < (kTip * c)⁻¹ := by positivity
    have h9 : 1 / 8 ≤ c * kTip * r ^ (3 / 2 : ℝ) := by linarith
    calc (kTip * c)⁻¹ / 8 = (kTip * c)⁻¹ * (1 / 8) := by ring
      _ ≤ (kTip * c)⁻¹ * (c * kTip * r ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h9 hkc.le
      _ = r ^ (3 / 2 : ℝ) := by field_simp
  exact (Real.rpow_le_rpow_iff (by positivity) hr0.le (by norm_num)).mp h2


lemma c_mul_lam_eq {c : ℝ} (hc : 0 < c) :
    c * lam c = kTip ^ (-(2 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) := by
  unfold lam lambdaComb
  rw [Real.mul_rpow kTip_pos.le hc.le]
  calc c * (kTip ^ (-(2 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)))
      = kTip ^ (-(2 / 3 : ℝ)) * (c ^ (1 : ℝ) * c ^ (-(2 / 3 : ℝ))) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hc]; norm_num

/-- **`ctu:tip-window` (Lemma ctu.4a)**, for every `prob : FixedWeightProblem`, at `D = gwUpperDatum prob`
(`M_c = McOf`, `χ_a^sh = chiShOf`, `λ = lam c = (k_tip c)^{-2/3}`, `Ψ_δ = psiDeltaOf`, `s₀(σ) = Ψ_δ(λσ)/(λ c)`,
`c₁ = D.c1Delta δ = -g₁ - δ/2`, `δ = delta P c` for the cutoff parameters `P`):
1. `Ψ_δ(0) = 3 c₁/(8√2)` (so `λ s₀(0) = 3 c₁/(8√2 c)`), `|c₁| ≤ C`, and `|s₀| ≤ C' c^{-1/3}` on `|τ| < τ₀`;
2. with `c_♭ = 1/4`: `M_c < 1/2` on `[ξ_*, ξ_* + c_♭ λ]` and `M_c', M_c'' > 0` on `[ξ_* + c_♭ λ, ∞)`
   (the paper's `r_*` is any finite radius; here it is `∞`);
3. for `a ≥ 1` the equation `M_c(x) = a - 1/4` has exactly one solution `x ≥ ξ_*`, and `E1Of D` holds (the full
   `cts:upper-design` (1) conclusions with constants depending on `(w, Q)`);
4. (first half) `λ/4 ≤ χ_1^sh - ξ_* ≤ 4 λ`.

Missing relative to the paper: the second half of (4), the Stieltjes identity
`2 ∫ φ_y(b) dM_c(y) = (3/2) φ_{χ_1^sh}(b) - 2 ∫ M_c ∂_yφ_y(b) dy = (3/2) φ_{ξ_*}(b) + O(λ)` and the first-moment
comparison `∫(y - ξ_*) dM_c = λ m(s₀(0)) + O(λ² + λ/c)` with the frozen-model moment `m(h)`; the Lean cutoff `δ`
is the design cutoff `K_δ c^{-1} log c` (the paper's `δ`).  Class: proved. -/
theorem ctu_tip_window (prob : FixedWeightProblem) :
    let D := gwUpperDatum prob
    (∃ τ0 C Cs : ℝ, 0 < τ0 ∧ 0 < C ∧ 0 < Cs ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      UpperE0.psiDeltaOf D.toOuterTipDatum δ 0 = 3 * D.c1Delta δ / (8 * √2) ∧ |D.c1Delta δ| ≤ C ∧
      ∀ τ : ℝ, |τ| < τ0 → ∀ c : ℝ, 1 ≤ c →
        |UpperE0.psiDeltaOf D.toOuterTipDatum δ τ| / (c * lam c) ≤ Cs * c ^ (-(1 / 3) : ℝ)) ∧
    (∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      ((∀ x : ℝ, xiStar ≤ x → x ≤ xiStar + lam c / 4 → McOf D.toOuterStripDatum P c x < 1 / 2) ∧
        (∀ x : ℝ, xiStar + lam c / 4 ≤ x →
          0 < deriv (McOf D.toOuterStripDatum P c) x ∧ 0 < deriv (deriv (McOf D.toOuterStripDatum P c)) x)) ∧
      (∀ a : ℝ, 1 ≤ a → ∃! x : ℝ, xiStar ≤ x ∧ McOf D.toOuterStripDatum P c x = a - 1 / 4) ∧
      (lam c / 4 ≤ chiShOf D.toOuterStripDatum P c 1 - xiStar ∧
        chiShOf D.toOuterStripDatum P c 1 - xiStar ≤ 4 * lam c)) ∧
    E1Of D := by
  intro D
  refine ⟨?_, fun P => ?_, gw_e1 prob⟩
  · obtain ⟨-, τ0, C, hτ0, hC, hδ⟩ := UpperE0.e0Of D.toOuterTipDatum
    have hg : ∃ Cg : ℝ, 0 < Cg ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → |D.c1Delta δ| ≤ Cg :=
      ⟨|D.g1| + 1, by positivity, fun δ h0 h1 => by
        rw [D.c1Delta_eq h0 (by linarith)]
        calc |-D.g1 - δ / 2| ≤ |-D.g1| + |δ / 2| := abs_sub _ _
          _ ≤ |D.g1| + 1 := by
            rw [abs_neg, abs_of_pos (by linarith : 0 < δ / 2)]; linarith⟩
    obtain ⟨Cg, hCg, hcg⟩ := hg
    have hk := kTip_pos
    refine ⟨τ0, Cg, C * kTip ^ (2 / 3 : ℝ), hτ0, hCg, by positivity, fun δ h0 h1 => ⟨?_, hcg δ h0 h1, ?_⟩⟩
    · simp [UpperE0.psiDeltaOf]
    · intro τ hτ c hc
      have hc0 : 0 < c := by linarith
      obtain ⟨Ψc, -, htr, hbd, -⟩ := (hδ δ h0 h1).1
      have hb : |UpperE0.psiDeltaOf D.toOuterTipDatum δ τ| ≤ C := by
        have hmem : (τ : ℂ) ∈ Metric.ball (0 : ℂ) τ0 := by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hτ
        have := hbd _ hmem
        rw [htr τ hτ, Complex.norm_real, Real.norm_eq_abs] at this
        exact this
      rw [c_mul_lam_eq hc0]
      have hcp : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
      have hkp : 0 < kTip ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hk _
      rw [div_le_iff₀ (by positivity)]
      have e : c ^ (-(1 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add hc0]; norm_num
      have e2 : kTip ^ (2 / 3 : ℝ) * kTip ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add hk]; norm_num
      calc |UpperE0.psiDeltaOf D.toOuterTipDatum δ τ| ≤ C := hb
        _ = C * (kTip ^ (2 / 3 : ℝ) * kTip ^ (-(2 / 3 : ℝ))) * (c ^ (-(1 / 3) : ℝ) * c ^ (1 / 3 : ℝ)) := by
          rw [e, e2]; ring
        _ = _ := by ring
  · obtain ⟨c1, hc1, h1⟩ := tipWindow_Mc D.toOuterStripDatum P
    obtain ⟨c2, hc2, h2⟩ := tipWindow_unique D.toOuterStripDatum P
    obtain ⟨c3, hc3, h3⟩ := tipWindow_chi1 D.toOuterStripDatum P
    refine ⟨max c1 (max c2 c3), hc1.trans (le_max_left _ _), fun c hc => ?_⟩
    exact ⟨h1 c ((le_max_left _ _).trans hc),
      h2 c (((le_max_left _ _).trans (le_max_right _ _)).trans hc),
      h3 c (((le_max_right _ _).trans (le_max_right _ _)).trans hc)⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowStatement.ctu_tip_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctu_tip_window

end FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowStatement
