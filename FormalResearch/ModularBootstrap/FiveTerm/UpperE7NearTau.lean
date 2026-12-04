module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiMVT
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiSite
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Tred

/-!
# FIVE-U package E7, part 64: `σ̂` is bi-Lipschitz on `[ξ_*, ξ_* + 1]` with constants `1/λ`

`tauHat_deriv_le`: `τ̂' ≤ B_d` on `[ξ_*, ξ_* + 1]` (`τ̂'` is `M`-Lipschitz, `τ̂'(ξ_* + 1) = t_1 ≤ B`).
`sigmaHat_bilip`: for `x, y ∈ [ξ_*, ξ_* + 1]`, `|x - y| ≤ 4 λ |σ̂(x) - σ̂(y)|` and `|σ̂(x) - σ̂(y)| ≤ (B_d/λ) |x - y|`;
pointwise `0 ≤ σ̂'(t) ≤ B_d/λ`.  These convert the `σ̂`-cell of an Airy cell into an `x`-interval of length `O(λ n^{-1/3})`.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem tauHat_deriv_le (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Bd c1 : ℝ, 1 ≤ Bd ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc xiStar (xiStar + 1),
      DifferentiableAt ℝ (tauHat P c) t ∧ 1 / 4 ≤ deriv (tauHat P c) t ∧ deriv (tauHat P c) t ≤ Bd := by
  obtain ⟨ρ, M, c1a, hρ, hρξ, hM, hc1a, hlip⟩ := tauHat_lip P
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivs P hν
  refine ⟨B + 2 * M, max (max c1a c1t) (Kw + 1), by linarith, le_trans hc1a ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc t ht => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hca, hct⟩, hcK⟩ := hc
  have hc0 : 0 < c := by linarith
  obtain ⟨t1, t2, t3, hCh, hbd, -⟩ := htd c hct
  have hs : xiStar + Kw / c < xiStar + 1 := by
    have : Kw / c < 1 := by rw [div_lt_one hc0]; linarith
    linarith
  have hmem : ∀ y ∈ Icc xiStar (xiStar + 1), y ∈ Icc (xiStar - ρ) (xiStar + 2) := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨hd, hq, hLp⟩ := hlip c hca t (hmem t ht)
  refine ⟨hd, hq, ?_⟩
  have hs1 := hbd (xiStar + 1) hs le_rfl
  have hder : deriv (tauHat P c) (xiStar + 1) = t1 (xiStar + 1) := (hCh (xiStar + 1) (by linarith)).1.deriv
  have h2 := hLp (xiStar + 1) (hmem _ ⟨by linarith, le_rfl⟩)
  have h3 : |t - (xiStar + 1)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have h4 : |deriv (tauHat P c) t - deriv (tauHat P c) (xiStar + 1)| ≤ M * 1 :=
    h2.trans (mul_le_mul_of_nonneg_left h3 hM.le)
  have h5 := (abs_le.1 h4).2
  rw [hder] at h5
  have h6 := (abs_le.1 hs1.2.1).2
  nlinarith only [h5, h6, hM]

theorem sigmaHat_bilip (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Bd c1 : ℝ, 1 ≤ Bd ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c →
      (∀ x ∈ Icc xiStar (xiStar + 1), ∀ y ∈ Icc xiStar (xiStar + 1),
        |x - y| ≤ 4 * lam c * |sigmaHat P c x - sigmaHat P c y| ∧
        |sigmaHat P c x - sigmaHat P c y| ≤ Bd / lam c * |x - y|) ∧
      ∀ t ∈ Icc xiStar (xiStar + 1), HasDerivAt (sigmaHat P c) (deriv (tauHat P c) t / lam c) t ∧
        1 / (4 * lam c) ≤ deriv (tauHat P c) t / lam c ∧ deriv (tauHat P c) t / lam c ≤ Bd / lam c := by
  obtain ⟨Bd, c1a, hBd, hc1a, hbd⟩ := tauHat_deriv_le P hν
  obtain ⟨ρ, c1b, hρ, hρξ, hc1b, hge⟩ := tauHat_sub_ge P
  refine ⟨Bd, max c1a c1b, hBd, le_trans hc1a (le_max_left _ _), fun c hc => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcb : c1b ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hl := lam_pos7 hc0
  have hmem : ∀ y ∈ Icc xiStar (xiStar + 1), y ∈ Icc (xiStar - ρ) (xiStar + 2) := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨fun x hx y hy => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · have h := hge c hcb x (hmem x hx) y (hmem y hy)
    have e : sigmaHat P c x - sigmaHat P c y = (tauHat P c x - tauHat P c y) / lam c := by
      unfold sigmaHat; ring
    rw [e, abs_div, abs_of_pos hl, ← mul_div_assoc, le_div_iff₀ hl] 
    · nlinarith only [h, hl]
  · have e : sigmaHat P c x - sigmaHat P c y = (tauHat P c x - tauHat P c y) / lam c := by
      unfold sigmaHat; ring
    rw [e, abs_div, abs_of_pos hl, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl]
    rcases le_total y x with hyx | hxy
    · have := mvt_of_deriv_le (f := tauHat P c) hyx (fun s hs => (hbd c hca s ⟨by linarith [hy.1, hs.1], by linarith [hx.2, hs.2]⟩).1)
        (fun s hs => by
          obtain ⟨-, h1, h2⟩ := hbd c hca s ⟨by linarith [hy.1, hs.1], by linarith [hx.2, hs.2]⟩
          rw [abs_of_nonneg (by linarith)]; exact h2) 
      rw [abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ x - y)]
      rw [abs_sub_comm] at this
      linarith [this]
    · have := mvt_of_deriv_le (f := tauHat P c) hxy (fun s hs => (hbd c hca s ⟨by linarith [hx.1, hs.1], by linarith [hy.2, hs.2]⟩).1)
        (fun s hs => by
          obtain ⟨-, h1, h2⟩ := hbd c hca s ⟨by linarith [hx.1, hs.1], by linarith [hy.2, hs.2]⟩
          rw [abs_of_nonneg (by linarith)]; exact h2)
      rw [abs_of_nonpos (by linarith : x - y ≤ 0), neg_sub, abs_sub_comm]
      linarith [this]
  · obtain ⟨hd, -, -⟩ := hbd c hca t ht
    have : HasDerivAt (fun y => tauHat P c y / lam c) (deriv (tauHat P c) t / lam c) t := hd.hasDerivAt.div_const _
    exact this
  · obtain ⟨-, h1, -⟩ := hbd c hca t ht
    rw [show 1 / (4 * lam c) = (1 / 4) / lam c by field_simp]
    exact div_le_div_of_nonneg_right h1 hl.le
  · obtain ⟨-, -, h2⟩ := hbd c hca t ht
    exact div_le_div_of_nonneg_right h2 hl.le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_bilip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_bilip

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem tauHat_deriv_leOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Bd c1 : ℝ, 1 ≤ Bd ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc xiStar (xiStar + 1),
      DifferentiableAt ℝ (tauHatOf D P c) t ∧ 1 / 4 ≤ deriv (tauHatOf D P c) t ∧ deriv (tauHatOf D P c) t ≤ Bd := by
  obtain ⟨ρ, M, c1a, hρ, hρξ, hM, hc1a, hlip⟩ := tauHat_lipOf D P
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivsOf D P hν
  refine ⟨B + 2 * M, max (max c1a c1t) (Kw + 1), by linarith, le_trans hc1a ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc t ht => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hca, hct⟩, hcK⟩ := hc
  have hc0 : 0 < c := by linarith
  obtain ⟨t1, t2, t3, hCh, hbd, -⟩ := htd c hct
  have hs : xiStar + Kw / c < xiStar + 1 := by
    have : Kw / c < 1 := by rw [div_lt_one hc0]; linarith
    linarith
  have hmem : ∀ y ∈ Icc xiStar (xiStar + 1), y ∈ Icc (xiStar - ρ) (xiStar + 2) := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨hd, hq, hLp⟩ := hlip c hca t (hmem t ht)
  refine ⟨hd, hq, ?_⟩
  have hs1 := hbd (xiStar + 1) hs le_rfl
  have hder : deriv (tauHatOf D P c) (xiStar + 1) = t1 (xiStar + 1) := (hCh (xiStar + 1) (by linarith)).1.deriv
  have h2 := hLp (xiStar + 1) (hmem _ ⟨by linarith, le_rfl⟩)
  have h3 : |t - (xiStar + 1)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have h4 : |deriv (tauHatOf D P c) t - deriv (tauHatOf D P c) (xiStar + 1)| ≤ M * 1 :=
    h2.trans (mul_le_mul_of_nonneg_left h3 hM.le)
  have h5 := (abs_le.1 h4).2
  rw [hder] at h5
  have h6 := (abs_le.1 hs1.2.1).2
  nlinarith only [h5, h6, hM]


theorem sigmaHat_bilipOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Bd c1 : ℝ, 1 ≤ Bd ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c →
      (∀ x ∈ Icc xiStar (xiStar + 1), ∀ y ∈ Icc xiStar (xiStar + 1),
        |x - y| ≤ 4 * lam c * |sigmaHatOf D P c x - sigmaHatOf D P c y| ∧
        |sigmaHatOf D P c x - sigmaHatOf D P c y| ≤ Bd / lam c * |x - y|) ∧
      ∀ t ∈ Icc xiStar (xiStar + 1), HasDerivAt (sigmaHatOf D P c) (deriv (tauHatOf D P c) t / lam c) t ∧
        1 / (4 * lam c) ≤ deriv (tauHatOf D P c) t / lam c ∧ deriv (tauHatOf D P c) t / lam c ≤ Bd / lam c := by
  obtain ⟨Bd, c1a, hBd, hc1a, hbd⟩ := tauHat_deriv_leOf D P hν
  obtain ⟨ρ, c1b, hρ, hρξ, hc1b, hge⟩ := tauHat_sub_geOf D P
  refine ⟨Bd, max c1a c1b, hBd, le_trans hc1a (le_max_left _ _), fun c hc => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcb : c1b ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hl := lam_pos7 hc0
  have hmem : ∀ y ∈ Icc xiStar (xiStar + 1), y ∈ Icc (xiStar - ρ) (xiStar + 2) := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨fun x hx y hy => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · have h := hge c hcb x (hmem x hx) y (hmem y hy)
    have e : sigmaHatOf D P c x - sigmaHatOf D P c y = (tauHatOf D P c x - tauHatOf D P c y) / lam c := by
      unfold sigmaHatOf; ring
    rw [e, abs_div, abs_of_pos hl, ← mul_div_assoc, le_div_iff₀ hl] 
    · nlinarith only [h, hl]
  · have e : sigmaHatOf D P c x - sigmaHatOf D P c y = (tauHatOf D P c x - tauHatOf D P c y) / lam c := by
      unfold sigmaHatOf; ring
    rw [e, abs_div, abs_of_pos hl, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl]
    rcases le_total y x with hyx | hxy
    · have := mvt_of_deriv_le (f := tauHatOf D P c) hyx (fun s hs => (hbd c hca s ⟨by linarith [hy.1, hs.1], by linarith [hx.2, hs.2]⟩).1)
        (fun s hs => by
          obtain ⟨-, h1, h2⟩ := hbd c hca s ⟨by linarith [hy.1, hs.1], by linarith [hx.2, hs.2]⟩
          rw [abs_of_nonneg (by linarith)]; exact h2) 
      rw [abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ x - y)]
      rw [abs_sub_comm] at this
      linarith [this]
    · have := mvt_of_deriv_le (f := tauHatOf D P c) hxy (fun s hs => (hbd c hca s ⟨by linarith [hx.1, hs.1], by linarith [hy.2, hs.2]⟩).1)
        (fun s hs => by
          obtain ⟨-, h1, h2⟩ := hbd c hca s ⟨by linarith [hx.1, hs.1], by linarith [hy.2, hs.2]⟩
          rw [abs_of_nonneg (by linarith)]; exact h2)
      rw [abs_of_nonpos (by linarith : x - y ≤ 0), neg_sub, abs_sub_comm]
      linarith [this]
  · obtain ⟨hd, -, -⟩ := hbd c hca t ht
    have : HasDerivAt (fun y => tauHatOf D P c y / lam c) (deriv (tauHatOf D P c) t / lam c) t := hd.hasDerivAt.div_const _
    exact this
  · obtain ⟨-, h1, -⟩ := hbd c hca t ht
    rw [show 1 / (4 * lam c) = (1 / 4) / lam c by field_simp]
    exact div_le_div_of_nonneg_right h1 hl.le
  · obtain ⟨-, -, h2⟩ := hbd c hca t ht
    exact div_le_div_of_nonneg_right h2 hl.le


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_deriv_leOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_deriv_leOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_bilipOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_bilipOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
