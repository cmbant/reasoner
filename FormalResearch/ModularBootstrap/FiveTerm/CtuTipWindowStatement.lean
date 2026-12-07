module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowBase
public import FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowStieltjes
public import FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowMoment

/-!
# `ctu:tip-window` (Lemma ctu.4a) as a standalone statement

Clauses (1), (2), (3) and (4), for every `FixedWeightProblem`, at the general-weight datum `gwUpperDatum prob`;
`M_c = McOf`, `χ_a^sh = chiShOf`, `λ = lam c`, `Ψ_δ = psiDeltaOf`.
-/

@[expose] public section

open Filter Topology Set
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowFrozen

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowStatement

/-- **`ctu:tip-window` (Lemma ctu.4a)**, for every `prob : FixedWeightProblem`, at `D = gwUpperDatum prob`
(`M_c = McOf`, `χ_a^sh = chiShOf`, `λ = lam c = (k_tip c)^{-2/3}`, `Ψ_δ = psiDeltaOf`, `s₀(σ) = Ψ_δ(λσ)/(λ c)`,
`c₁ = D.c1Delta δ = -g₁ - δ/2`, `δ = delta P c` for the cutoff parameters `P`):
1. `Ψ_δ(0) = 3 c₁/(8√2)` (so `λ s₀(0) = 3 c₁/(8√2 c)`), `|c₁| ≤ C`, and `|s₀| ≤ C' c^{-1/3}` on `|τ| < τ₀`;
2. with `c_♭ = 1/4`: `M_c < 1/2` on `[ξ_*, ξ_* + c_♭ λ]` and `M_c', M_c'' > 0` on `[ξ_* + c_♭ λ, ∞)`
   (the paper's `r_*` is any finite radius; here it is `∞`);
3. for `a ≥ 1` the equation `M_c(x) = a - 1/4` has exactly one solution `x ≥ ξ_*`, and `E1Of D` holds (the full
   `cts:upper-design` (1) conclusions with constants depending on `(w, Q)`);
4. `λ/4 ≤ χ_1^sh - ξ_* ≤ 4 λ`; with `φ_y(b) = phiZeta y b` (`= log(-T_y(b))`, equal to `phiY y b` on the band) and `𝒩_0 = {|Im b - 1/2| ≤ 1/16}`:
   `|∂_yφ_y(b)| ≤ C_φ` (`K1(d)`), the Stieltjes identity
   `2 ∫_{(ξ_*, χ_1^sh]} φ_y(b) M_c'(y) dy = (3/2) φ_{χ_1^sh}(b) - 2 ∫_{ξ_*}^{χ_1^sh} M_c(y) ∂_yφ_y(b) dy` (integration by parts, `M_c(ξ_*) = 0`,
   `M_c(χ_1^sh) = 3/4`, no inversion of `M_c` and no sign of `c₁`), the common value is `(3/2) φ_{ξ_*}(b) + O(λ)`, and the first moment
   `∫_{ξ_*}^{χ_1^sh} (y - ξ_*) M_c'(y) dy = λ m(s₀(0)) + O(λ² + λ/c)` with `s₀(0) = Ψ_δ(0)/(λ c)` and the frozen-model moment
   `m(h) = (3/4) b(h) - (2/5) b(h)^{5/2} - h b(h)^{3/2}`, `b(h)^{3/2} + (3/2) h b(h)^{1/2} = 3/4` (`frozenMoment`, `frozenCut`), which differs
   from the unshifted moment `∫_{ξ_*}^{y_0} (y - ξ_*) d(c N)` (equal-count cut `c N(y_0) = 3/4`) by `O(1/c)`.

`∫ … dM_c` is the Lebesgue integral against `M_c'` (`M_c` is continuous on `[ξ_*, ∞)`, `C²` on `(ξ_*, ∞)`, `M_c' ∈ L¹` near `ξ_*`).  The
Lean cutoff `δ` is the design cutoff `K_δ c^{-1} log c` (the paper's `δ`), the constants `C, K` depend on `P`.  Class: proved. -/
theorem ctu_tip_window (prob : FixedWeightProblem) :
    let D := gwUpperDatum prob
    (∃ τ0 C Cs : ℝ, 0 < τ0 ∧ 0 < C ∧ 0 < Cs ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      UpperE0.psiDeltaOf D.toOuterTipDatum δ 0 = 3 * D.c1Delta δ / (8 * √2) ∧ |D.c1Delta δ| ≤ C ∧
      ∀ τ : ℝ, |τ| < τ0 → ∀ c : ℝ, 1 ≤ c →
        |UpperE0.psiDeltaOf D.toOuterTipDatum δ τ| / (c * lam c) ≤ Cs * c ^ (-(1 / 3) : ℝ)) ∧
    (∃ Cφ : ℝ, 0 < Cφ ∧ ∀ y : ℝ, 0 < y → ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
      ‖deriv (fun t : ℝ => phiZeta (t : ℂ) b) y‖ ≤ Cφ) ∧
    (∀ P : CutoffParams, ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      ((∀ x : ℝ, xiStar ≤ x → x ≤ xiStar + lam c / 4 → McOf D.toOuterStripDatum P c x < 1 / 2) ∧
        (∀ x : ℝ, xiStar + lam c / 4 ≤ x →
          0 < deriv (McOf D.toOuterStripDatum P c) x ∧ 0 < deriv (deriv (McOf D.toOuterStripDatum P c)) x)) ∧
      (∀ a : ℝ, 1 ≤ a → ∃! x : ℝ, xiStar ≤ x ∧ McOf D.toOuterStripDatum P c x = a - 1 / 4) ∧
      (lam c / 4 ≤ chiShOf D.toOuterStripDatum P c 1 - xiStar ∧
        chiShOf D.toOuterStripDatum P c 1 - xiStar ≤ 4 * lam c) ∧
      (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
        (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1),
            ((2 * deriv (McOf D.toOuterStripDatum P c) y : ℝ) : ℂ) * phiZeta (y : ℂ) b) =
          (3 / 2 : ℂ) * phiZeta ((chiShOf D.toOuterStripDatum P c 1 : ℝ) : ℂ) b -
            2 * ∫ y in xiStar..chiShOf D.toOuterStripDatum P c 1,
              ((McOf D.toOuterStripDatum P c y : ℝ) : ℂ) * deriv (fun t : ℝ => phiZeta (t : ℂ) b) y ∧
        ‖((3 / 2 : ℂ) * phiZeta ((chiShOf D.toOuterStripDatum P c 1 : ℝ) : ℂ) b -
            2 * ∫ y in xiStar..chiShOf D.toOuterStripDatum P c 1,
              ((McOf D.toOuterStripDatum P c y : ℝ) : ℂ) * deriv (fun t : ℝ => phiZeta (t : ℂ) b) y) -
          (3 / 2 : ℂ) * phiZeta (xiStar : ℂ) b‖ ≤ C * lam c) ∧
      |(∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1),
            (y - xiStar) * deriv (McOf D.toOuterStripDatum P c) y) -
          lam c * frozenMoment (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c) 0 / (lam c * c))| ≤
        K * (lam c ^ 2 + lam c / c) ∧
      ∃ y0 : ℝ, xiStar < y0 ∧ c * cumulN y0 = 3 / 4 ∧
        |(∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1),
              (y - xiStar) * deriv (McOf D.toOuterStripDatum P c) y) -
            ∫ y in Ioc xiStar y0, (y - xiStar) * (c * rhoU y / 2)| ≤ K / c) ∧
    E1Of D := by
  intro D
  refine ⟨?_, ?_, fun P => ?_, gw_e1 prob⟩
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
  · obtain ⟨C, hC, hbd⟩ := UpperE2.deriv_phiZeta_real_bound
    exact ⟨C, hC, fun y hy b hb => hbd y hy b (lt_of_le_of_lt hb (by norm_num))⟩
  · obtain ⟨c1, hc1, h1⟩ := tipWindow_Mc D.toOuterStripDatum P
    obtain ⟨c2, hc2, h2⟩ := tipWindow_unique D.toOuterStripDatum P
    obtain ⟨c3, hc3, h3⟩ := tipWindow_chi1 D.toOuterStripDatum P
    obtain ⟨Ct, hCt, c4, hc4, h4⟩ := UpperE2.tip_boundOf D.toOuterStripDatum P
    obtain ⟨c5, hc5, h5⟩ := UpperE2.stieltjes_ibp D.toOuterStripDatum P
    obtain ⟨K, c6, hK, hc6, h6⟩ := CtuTipWindowMoment.tip_moment_clauses D.toOuterTipDatum P
    refine ⟨Ct + 1, K, by positivity, hK, max c1 (max c2 (max c3 (max c4 (max c5 c6)))),
      hc1.trans (le_max_left _ _), fun c hc => ?_⟩
    have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
    have hc2' : c2 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
    have hc3' : c3 ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc
    have hc4' : c4 ≤ c :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hc
    have hc5' : c5 ≤ c :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hc
    have hc6' : c6 ≤ c :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hc
    have hc0 : 0 < c := by linarith [hc1.trans hc1']
    obtain ⟨h6a, y0, hy0, hcy0, h6b⟩ := h6 c hc6'
    refine ⟨h1 c hc1', h2 c hc2', h3 c hc3', fun b hb => ?_, h6a, y0, hy0, hcy0, h6b⟩
    have hb8 : |b.im - 1 / 2| < 1 / 8 := lt_of_le_of_lt hb (by norm_num)
    have hid := h5 c hc5' b hb8
    refine ⟨hid, ?_⟩
    rw [← hid]
    have := h4 c hc4' b (hb.trans (by norm_num))
    have hl := lam_pos hc0
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1) hl.le, this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowStatement.ctu_tip_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctu_tip_window

end FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowStatement
