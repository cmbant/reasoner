module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceDecomp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceSites
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceFKReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauLip
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauLip2

/-!
# FIVE-U package E7, part 88: `PieceL2Bound` (item (B), proved) and the unconditional `pieceReg_FK`

`g2_jet`: for `g` `C²` near `[ξ_*, ξ_* + 1]` with `|g'|, |g''| ≤ Cg` there, the second-order remainder
`g₂ = g - g(ξ_*) - (g'(ξ_*)/τ̂'(ξ_*)) (τ̂ - τ̂(ξ_*))` has `g₂(ξ_*) = g₂'(ξ_*) = 0`, `|g₂'| ≤ A (y - ξ_*)`, `|g₂''| ≤ A`,
`|g₂| ≤ A (y - ξ_*)²` on `[ξ_*, ξ_* + 1]`, `A = Cg (1 + 4M)` (from `tauHat_lip`, `tauHat_lip2`).
`pieceL2Bound`: `|L g₂| ≤ B Cg / c`: `pieceL_decomp` splits `L g₂` into the comb-minus-cell defects of `piece_sites`
(`O(A/c)`), the tip integral `O(A λ²)`, the half cell `[1, 3/2]` `O(A λ²)` and `g₂(χ'_1) = O(A λ²)`, `λ² ≤ k_tip^{-4/3} / c`.
`pieceL2BoundAll`, `pieceReg_FK_unconditional`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE2 FormalResearch.ModularBootstrap.Upper.Comb

/-- The second-order remainder `g₂` (as in `PieceL2Bound`). -/
noncomputable def g2fun (P : CutoffParams) (c : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := fun y =>
  g y - g xiStar - deriv g xiStar / deriv (tauHat P c) xiStar * (tauHat P c y - tauHat P c xiStar)

/-- `g₂'`. -/
noncomputable def g2d1 (P : CutoffParams) (c : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := fun y =>
  deriv g y - deriv g xiStar / deriv (tauHat P c) xiStar * deriv (tauHat P c) y

/-- `g₂''`. -/
noncomputable def g2d2 (P : CutoffParams) (c : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := fun y =>
  deriv (deriv g) y - deriv g xiStar / deriv (tauHat P c) xiStar * deriv (deriv (tauHat P c)) y

/-- **The jet of `g₂`** on `[ξ_*, ξ_* + 1]`. -/
theorem g2_jet (P : CutoffParams) : ∃ M c1 : ℝ, 0 ≤ M ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ (g : ℝ → ℝ) (Cg : ℝ), 0 ≤ Cg →
    ContDiffOn ℝ 2 g kerWin → (∀ y ∈ Icc xiStar (xiStar + 1), |deriv g y| ≤ Cg ∧ |deriv (deriv g) y| ≤ Cg) →
    g2fun P c g xiStar = 0 ∧ deriv (g2fun P c g) xiStar = 0 ∧
      ∀ y ∈ Icc xiStar (xiStar + 1), HasDerivAt (g2fun P c g) (g2d1 P c g y) y ∧
        HasDerivAt (g2d1 P c g) (g2d2 P c g y) y ∧ |g2d1 P c g y| ≤ Cg * (1 + 4 * M) * (y - xiStar) ∧
        |g2d2 P c g y| ≤ Cg * (1 + 4 * M) ∧ |g2fun P c g y| ≤ Cg * (1 + 4 * M) * (y - xiStar) ^ 2 := by
  obtain ⟨ρ, M1, c1a, hρ, hρξ, hM1, hc1a, hlip⟩ := tauHat_lip P
  obtain ⟨ρ', M2, c1b, hρ', hρξ', hM2, hc1b, hlip2⟩ := tauHat_lip2 P
  have hxs := xiStar_pos
  set M : ℝ := max M1 M2 with hMdef
  have hM1' : M1 ≤ M := le_max_left _ _
  have hM2' : M2 ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := hM1.le.trans hM1'
  refine ⟨M, max c1a c1b, hM0, le_trans hc1a (le_max_left _ _), fun c hc g Cg hCg hg hgb => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcb : c1b ≤ c := (le_max_right _ _).trans hc
  have hmem1 : ∀ y ∈ Icc xiStar (xiStar + 1), y ∈ Icc (xiStar - ρ) (xiStar + 2) := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hmem2 : ∀ y ∈ Icc xiStar (xiStar + 1), y ∈ Icc (xiStar - ρ') (xiStar + 1) := fun y hy =>
    ⟨by linarith [hy.1], hy.2⟩
  have hxm : xiStar ∈ Icc xiStar (xiStar + 1) := ⟨le_rfl, by linarith⟩
  obtain ⟨-, ht4, -⟩ := hlip c hca xiStar (hmem1 _ hxm)
  set t := deriv (tauHat P c) xiStar with htdef
  set k := deriv g xiStar / t with hkdef
  have ht0 : 0 < t := by linarith
  have hgb0 := hgb xiStar hxm
  have hk4 : |k| ≤ 4 * Cg := by
    rw [hkdef, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    nlinarith only [hgb0.1, ht4, hCg]
  have hkt : k * t = deriv g xiStar := by rw [hkdef]; field_simp
  -- `g` is `C²` on the open window
  have hgd : ∀ y ∈ kerWin, HasDerivAt g (deriv g y) y := fun y hy =>
    ((hg.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
  have hg1 : ContDiffOn ℝ 1 (deriv g) kerWin :=
    hg.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hgdd : ∀ y ∈ kerWin, HasDerivAt (deriv g) (deriv (deriv g) y) y := fun y hy =>
    ((hg1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
  have hI : ∀ y ∈ Icc xiStar (xiStar + 1), y ∈ kerWin := fun y hy => xiStar_mem_kerWin hy.1 hy.2
  -- `g'` is Lipschitz with constant `Cg`
  have hgl : ∀ y ∈ Icc xiStar (xiStar + 1), |deriv g y - deriv g xiStar| ≤ Cg * (y - xiStar) := by
    intro y hy
    have := (convex_Icc xiStar (xiStar + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := deriv g)
      (f' := deriv (deriv g)) (C := Cg) (fun z hz => (hgdd z (hI z hz)).hasDerivWithinAt)
      (fun z hz => by simpa using (hgb z hz).2) hxm hy
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hy.1), abs_sub_comm] using this
  have hG1 : ∀ y ∈ Icc xiStar (xiStar + 1), |g2d1 P c g y| ≤ Cg * (1 + 4 * M) * (y - xiStar) := by
    intro y hy
    obtain ⟨-, -, hl⟩ := hlip c hca y (hmem1 y hy)
    have hl' := hl xiStar (hmem1 _ hxm)
    have hyx : 0 ≤ y - xiStar := sub_nonneg.2 hy.1
    rw [abs_of_nonneg hyx] at hl'
    have hl'' : |deriv (tauHat P c) y - t| ≤ M * (y - xiStar) :=
      hl'.trans (mul_le_mul_of_nonneg_right (hM1') hyx)
    have e : g2d1 P c g y = (deriv g y - deriv g xiStar) - k * (deriv (tauHat P c) y - t) := by
      unfold g2d1; rw [← hkdef]; rw [mul_sub, ← hkt]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h1 := hgl y hy
    have h2 : |k * (deriv (tauHat P c) y - t)| ≤ 4 * Cg * (M * (y - xiStar)) := by
      rw [abs_mul]
      exact mul_le_mul hk4 hl'' (abs_nonneg _) (by positivity)
    nlinarith only [h1, h2]
  have hG2 : ∀ y ∈ Icc xiStar (xiStar + 1), |g2d2 P c g y| ≤ Cg * (1 + 4 * M) := by
    intro y hy
    obtain ⟨-, -, hb2, -⟩ := hlip2 c hcb y (hmem2 y hy)
    have hb2' : |deriv (deriv (tauHat P c)) y| ≤ M := hb2.trans hM2'
    have e : g2d2 P c g y = deriv (deriv g) y - k * deriv (deriv (tauHat P c)) y := rfl
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h2 : |k * deriv (deriv (tauHat P c)) y| ≤ 4 * Cg * M := by
      rw [abs_mul]
      exact mul_le_mul hk4 hb2' (abs_nonneg _) (by positivity)
    nlinarith only [(hgb y hy).2, h2]
  have hD1 : ∀ y ∈ Icc xiStar (xiStar + 1), HasDerivAt (g2fun P c g) (g2d1 P c g y) y := by
    intro y hy
    obtain ⟨hd, -, -⟩ := hlip c hca y (hmem1 y hy)
    have := ((hgd y (hI y hy)).sub_const (g xiStar)).sub
      ((((hd.hasDerivAt).sub_const (tauHat P c xiStar)).const_mul k))
    exact this
  have hD2 : ∀ y ∈ Icc xiStar (xiStar + 1), HasDerivAt (g2d1 P c g) (g2d2 P c g y) y := by
    intro y hy
    obtain ⟨hd2, -, -⟩ := hlip2 c hcb y (hmem2 y hy)
    exact (hgdd y (hI y hy)).sub (hd2.hasDerivAt.const_mul k)
  have hz0 : g2fun P c g xiStar = 0 := by simp [g2fun]
  have hz1 : g2d1 P c g xiStar = 0 := by
    unfold g2d1; rw [← htdef, ← hkdef, hkt]; ring
  refine ⟨hz0, by rw [(hD1 xiStar hxm).deriv, hz1], fun y hy => ⟨hD1 y hy, hD2 y hy, hG1 y hy, hG2 y hy, ?_⟩⟩
  have hyx : 0 ≤ y - xiStar := sub_nonneg.2 hy.1
  have hA0 : 0 ≤ Cg * (1 + 4 * M) := by positivity
  have := (convex_Icc xiStar y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g2fun P c g) (f' := g2d1 P c g)
    (C := Cg * (1 + 4 * M) * (y - xiStar))
    (fun z (hz : z ∈ Icc xiStar y) => (hD1 z ⟨hz.1, hz.2.trans hy.2⟩).hasDerivWithinAt)
    (fun z (hz : z ∈ Icc xiStar y) => by
      rw [Real.norm_eq_abs]
      refine (hG1 z ⟨hz.1, hz.2.trans hy.2⟩).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith [hz.2]) hA0)
    (show xiStar ∈ Icc xiStar y from ⟨le_rfl, hy.1⟩) (show y ∈ Icc xiStar y from ⟨hy.1, le_rfl⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hz0, sub_zero, abs_of_nonneg hyx] at this
  nlinarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.g2_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g2_jet

/-- A bounded-integrand estimate against `2 M_c'`. -/
lemma abs_setIntegral_mul_le {f g : ℝ → ℝ} {s : Set ℝ} {S Ca : ℝ} (hs : MeasurableSet s)
    (hf : IntegrableOn f s) (hg : ∀ y ∈ s, |g y| ≤ S) (hS : 0 ≤ S) (hCa : ∫ y in s, |f y| ≤ Ca) :
    |∫ y in s, f y * g y| ≤ S * Ca := by
  have h1 : ‖∫ y in s, f y * g y‖ ≤ ∫ y in s, S * |f y| := by
    refine MeasureTheory.norm_integral_le_of_norm_le (hf.norm.const_mul S) ?_
    refine (ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg y hy) (abs_nonneg _)
  rw [Real.norm_eq_abs, integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hCa hS)

/-- **Second-order Euler-Maclaurin bound**: `PieceL2Bound P` for `ν_0 ≤ k_tip/10`. -/
theorem pieceL2Bound (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) : PieceL2Bound P := by
  obtain ⟨M, c1g, hM, hc1g, hjet⟩ := g2_jet P.toCutoffParams
  obtain ⟨c1D, hc1D, hdec⟩ := pieceL_decomp P hν
  obtain ⟨c1w, hc1w, hwin⟩ := chiSh_window P.toCutoffParams hν
  obtain ⟨Ks, c1s, hKs, hc1s, hsites⟩ := piece_sites P.toCutoffParams hν
  obtain ⟨Ca, c1a, hCa, hc1a, hbasic⟩ := tip_basic P.toCutoffParams
  obtain ⟨Q, c1q, hQ, hc1q, hchi1⟩ := UpperE6.chi1_close P.toCutoffParams
  obtain ⟨K0, hK0, c1z, hc1z, hsz⟩ := chiSh_sizes P.toCutoffParams
  obtain ⟨Bt, Kw, hBt, hKw, c1t, hc1t, htd⟩ := tilde_derivs P.toCutoffParams hν
  obtain ⟨c1l, hc1l, hlams⟩ := UpperE1.lam_le_of_large (ε := 1 / (Q + 1)) (by positivity)
  have hk := kTip_pos
  have hKd := P.Kδ_pos
  set k43 : ℝ := kTip ^ (-(4 / 3) : ℝ) with hk43
  have hk43p : 0 < k43 := Real.rpow_pos_of_pos hk _
  refine ⟨(1 + 4 * M) * (2 * Ks + 25 / 4 * Ca * k43 + 16 * k43 + Q ^ 2 * k43),
    max (max (max c1g c1D) (max c1w c1s)) (max (max c1a c1q) (max (max c1z c1t) (max c1l (max (20 / kTip) 1)))),
    by positivity, ?_, fun c hc d hd hd3 g Cg hCg hg hgb => ?_⟩
  · exact le_trans hc1g ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcg, hcD⟩, hcw, hcs⟩, ⟨hca, hcq⟩, ⟨hcz, hct⟩, hcl, hc20, hc1⟩ := hc
  have hc0 : 0 < c := by linarith
  have hkc20 : 20 ≤ kTip * c := by rw [div_le_iff₀ hk] at hc20; linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  obtain ⟨hz0, hz1, hz⟩ := hjet c hcg g Cg hCg hg hgb
  set A : ℝ := Cg * (1 + 4 * M) with hA
  have hA0 : 0 ≤ A := by positivity
  have hcont : ContinuousOn (g2fun P.toCutoffParams c g) (Icc xiStar (xiStar + 1)) := fun y hy =>
    (hz y hy).1.continuousAt.continuousWithinAt
  have hdc := hdec c hcD d hd (g2fun P.toCutoffParams c g) hcont hz0 hz1
  obtain ⟨hN1', hw⟩ := hwin c hcw
  set N := Nsplit P.toCutoffParams c with hNdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  have hl2 : lam c ^ 2 ≤ k43 * c⁻¹ := by
    have h1 := lam_sq_mul_cbrt hc0
    have h2 : 1 ≤ c ^ (1 / 3 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
    have h3 : 0 ≤ lam c ^ 2 := sq_nonneg _
    nlinarith only [h1, h2, h3]
  have hl2b : lam c ^ 2 ≤ k43 * c⁻¹ := hl2
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  -- the sites
  have hsite : |∑ k ∈ Finset.Icc 2 (2 * N), (g2fun P.toCutoffParams c g (chiTilde P.toCutoffParams c k) -
      ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), g2fun P.toCutoffParams c g (chiSh P.toCutoffParams c t))| ≤
      A * Ks * c⁻¹ := by
    refine hsites c hcs (2 * N) le_rfl (g2fun P.toCutoffParams c g) (g2d1 P.toCutoffParams c g)
      (g2d2 P.toCutoffParams c g) A (xiStar + 1) hA0 (fun t ht => ?_) (fun k hk' => ?_) (fun y hy => ?_)
    · have h2 : (2 * N : ℕ) = 2 * N := rfl
      have : t ≤ 2 * (N : ℝ) + 1 / 2 := by have := ht.2; push_cast at this; exact this
      exact (hw t (by linarith [ht.1]) this).2
    · obtain ⟨t1, t2, t3, -, -, hchi⟩ := htd c hct
      have hk2 := (Finset.mem_Icc.mp hk').1
      have hk2N : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk').2
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      exact (hchi (k : ℝ) hk1 hk2N).2.1
    · obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨h1, h2, h3, h4, h5⟩ := hz y ⟨hy1.le, hy2⟩
      refine ⟨h1, h2, h3.trans ?_, h4⟩
      have : 0 ≤ y - xiStar := by linarith
      nlinarith only [hA0, hci, this]
  -- the tip integral
  obtain ⟨hlt1, hr5, hr1, -, hmint, -, habs⟩ := hbasic c hca
  have hgbd : ∀ y ∈ Ioc xiStar (chiSh P.toCutoffParams c 1),
      |g2fun P.toCutoffParams c g y| ≤ A * (5 / 2 * lam c) ^ 2 := by
    intro y hy
    have hy1 : y ∈ Icc xiStar (xiStar + 1) := ⟨hy.1.le, by linarith [hy.2]⟩
    have h1 := (hz y hy1).2.2.2.2
    have h2 : y - xiStar ≤ 5 / 2 * lam c := by linarith [hy.2]
    have h3 : 0 ≤ y - xiStar := by linarith [hy.1]
    refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 2) hA0)
  have htip := abs_setIntegral_mul_le (f := fun y => 2 * deriv (Mc P.toCutoffParams c) y)
    (g := g2fun P.toCutoffParams c g) measurableSet_Ioc hmint hgbd (by positivity) habs
  -- the half cell
  have hhalf : |∫ t in (1 : ℝ)..(3 / 2), g2fun P.toCutoffParams c g (chiSh P.toCutoffParams c t)| ≤
      A * (4 * lam c) ^ 2 * (1 / 2) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := 3 / 2)
      (f := fun t => g2fun P.toCutoffParams c g (chiSh P.toCutoffParams c t)) (C := A * (4 * lam c) ^ 2)
      (fun t ht => by
        rw [uIoc_of_le (by norm_num)] at ht
        obtain ⟨ht1, ht2⟩ := ht
        obtain ⟨hl, hu⟩ := hw t ht1.le (by linarith)
        obtain ⟨-, -, hsh, -⟩ := hsz c hcz t ht1.le (by nlinarith only [ht2, hkc20, hk])
        have hep : chiSh P.toCutoffParams c t - xiStar ≤ 4 * lam c := by
          have h1 : t ^ (2 / 3 : ℝ) ≤ 3 / 2 := by
            calc t ^ (2 / 3 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le (by norm_num)
              _ = t := Real.rpow_one t
              _ ≤ 3 / 2 := ht2
          have h2 : epsA c t = lam c * t ^ (2 / 3 : ℝ) := rfl
          rw [h2] at hsh
          nlinarith only [hsh, h1, hlam0]
        have := (hz _ ⟨hl.le, hu⟩).2.2.2.2
        rw [Real.norm_eq_abs]
        refine this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hep 2) hA0))
    rw [Real.norm_eq_abs] at this
    have h32 : |(3 / 2 : ℝ) - 1| = 1 / 2 := by norm_num [abs_of_pos]
    rw [h32] at this
    exact this
  -- the first site
  obtain ⟨hch1, hch2⟩ := hchi1 c hcq d hd
  have hQl : Q * lam c ≤ 1 := by
    have := hlams c hcl
    calc Q * lam c ≤ Q * (1 / (Q + 1)) := mul_le_mul_of_nonneg_left this hQ
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hchi1b : |g2fun P.toCutoffParams c g (chi1 P.toCutoffParams c d)| ≤ A * (Q * lam c) ^ 2 := by
    have h1 := (hz _ ⟨hch1.le, by linarith⟩).2.2.2.2
    have h3 : 0 ≤ chi1 P.toCutoffParams c d - xiStar := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 hch2 2) hA0)
  show |pieceL P c d (g2fun P.toCutoffParams c g)| ≤ _
  rw [hdc]
  have e1 := abs_le.1 hsite
  have e2 := abs_le.1 htip
  have e3 := abs_le.1 hhalf
  have e4 := abs_le.1 hchi1b
  have hfin : |2 * ∑ k ∈ Finset.Icc 2 (2 * N), (g2fun P.toCutoffParams c g (chiTilde P.toCutoffParams c k) -
      ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), g2fun P.toCutoffParams c g (chiSh P.toCutoffParams c t)) -
      (∫ y in Ioc xiStar (chiSh P.toCutoffParams c 1), 2 * deriv (Mc P.toCutoffParams c) y *
        g2fun P.toCutoffParams c g y) -
      2 * (∫ t in (1 : ℝ)..(3 / 2), g2fun P.toCutoffParams c g (chiSh P.toCutoffParams c t)) +
      g2fun P.toCutoffParams c g (chi1 P.toCutoffParams c d)| ≤
      2 * (A * Ks * c⁻¹) + A * (5 / 2 * lam c) ^ 2 * Ca + 2 * (A * (4 * lam c) ^ 2 * (1 / 2)) +
        A * (Q * lam c) ^ 2 := by
    rw [abs_le]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  refine hfin.trans ?_
  have hAl : 0 ≤ A * lam c ^ 2 := by positivity
  have m1 : A * lam c ^ 2 ≤ A * (k43 * c⁻¹) := mul_le_mul_of_nonneg_left hl2 hA0
  have m2 : A * lam c ^ 2 * Ca ≤ A * (k43 * c⁻¹) * Ca := mul_le_mul_of_nonneg_right m1 hCa
  have m3 : A * lam c ^ 2 * Q ^ 2 ≤ A * (k43 * c⁻¹) * Q ^ 2 := mul_le_mul_of_nonneg_right m1 (sq_nonneg _)
  have key : (1 + 4 * M) * (2 * Ks + 25 / 4 * Ca * k43 + 16 * k43 + Q ^ 2 * k43) * Cg / c =
      A * (2 * Ks + 25 / 4 * Ca * k43 + 16 * k43 + Q ^ 2 * k43) * c⁻¹ := by
    rw [hA, div_eq_mul_inv]; ring
  rw [key]
  nlinarith only [m1, m2, m3]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL2Bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL2Bound

/-- **`PieceL2BoundAll`** (item (B) discharged). -/
theorem pieceL2BoundAll : PieceL2BoundAll := fun P hν => pieceL2Bound P hν

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL2BoundAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL2BoundAll

/-- **`PieceReg` for `F_K`, unconditional** (absolute radius). -/
theorem pieceReg_FK_unconditional : ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧
    ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs → ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceReg ρ₂ P Ce Cs (pieceFK P) :=
  pieceReg_FK pieceL2BoundAll

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_FK_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_FK_unconditional

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The second-order remainder `g₂` (as in `PieceL2Bound`). -/
noncomputable def g2funOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := fun y =>
  g y - g xiStar - deriv g xiStar / deriv (tauHatOf D P c) xiStar * (tauHatOf D P c y - tauHatOf D P c xiStar)


/-- `g₂'`. -/
noncomputable def g2d1Of (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := fun y =>
  deriv g y - deriv g xiStar / deriv (tauHatOf D P c) xiStar * deriv (tauHatOf D P c) y


/-- `g₂''`. -/
noncomputable def g2d2Of (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := fun y =>
  deriv (deriv g) y - deriv g xiStar / deriv (tauHatOf D P c) xiStar * deriv (deriv (tauHatOf D P c)) y


/-- **The jet of `g₂`** on `[ξ_*, ξ_* + 1]`. -/
theorem g2_jetOf (D : OuterTipDatum) (P : CutoffParams) : ∃ M c1 : ℝ, 0 ≤ M ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ (g : ℝ → ℝ) (Cg : ℝ), 0 ≤ Cg →
    ContDiffOn ℝ 2 g kerWin → (∀ y ∈ Icc xiStar (xiStar + 1), |deriv g y| ≤ Cg ∧ |deriv (deriv g) y| ≤ Cg) →
    g2funOf D P c g xiStar = 0 ∧ deriv (g2funOf D P c g) xiStar = 0 ∧
      ∀ y ∈ Icc xiStar (xiStar + 1), HasDerivAt (g2funOf D P c g) (g2d1Of D P c g y) y ∧
        HasDerivAt (g2d1Of D P c g) (g2d2Of D P c g y) y ∧ |g2d1Of D P c g y| ≤ Cg * (1 + 4 * M) * (y - xiStar) ∧
        |g2d2Of D P c g y| ≤ Cg * (1 + 4 * M) ∧ |g2funOf D P c g y| ≤ Cg * (1 + 4 * M) * (y - xiStar) ^ 2 := by
  obtain ⟨ρ, M1, c1a, hρ, hρξ, hM1, hc1a, hlip⟩ := tauHat_lipOf D P
  obtain ⟨ρ', M2, c1b, hρ', hρξ', hM2, hc1b, hlip2⟩ := tauHat_lip2Of D P
  have hxs := xiStar_pos
  set M : ℝ := max M1 M2 with hMdef
  have hM1' : M1 ≤ M := le_max_left _ _
  have hM2' : M2 ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := hM1.le.trans hM1'
  refine ⟨M, max c1a c1b, hM0, le_trans hc1a (le_max_left _ _), fun c hc g Cg hCg hg hgb => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcb : c1b ≤ c := (le_max_right _ _).trans hc
  have hmem1 : ∀ y ∈ Icc xiStar (xiStar + 1), y ∈ Icc (xiStar - ρ) (xiStar + 2) := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hmem2 : ∀ y ∈ Icc xiStar (xiStar + 1), y ∈ Icc (xiStar - ρ') (xiStar + 1) := fun y hy =>
    ⟨by linarith [hy.1], hy.2⟩
  have hxm : xiStar ∈ Icc xiStar (xiStar + 1) := ⟨le_rfl, by linarith⟩
  obtain ⟨-, ht4, -⟩ := hlip c hca xiStar (hmem1 _ hxm)
  set t := deriv (tauHatOf D P c) xiStar with htdef
  set k := deriv g xiStar / t with hkdef
  have ht0 : 0 < t := by linarith
  have hgb0 := hgb xiStar hxm
  have hk4 : |k| ≤ 4 * Cg := by
    rw [hkdef, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    nlinarith only [hgb0.1, ht4, hCg]
  have hkt : k * t = deriv g xiStar := by rw [hkdef]; field_simp
  -- `g` is `C²` on the open window
  have hgd : ∀ y ∈ kerWin, HasDerivAt g (deriv g y) y := fun y hy =>
    ((hg.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
  have hg1 : ContDiffOn ℝ 1 (deriv g) kerWin :=
    hg.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hgdd : ∀ y ∈ kerWin, HasDerivAt (deriv g) (deriv (deriv g) y) y := fun y hy =>
    ((hg1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
  have hI : ∀ y ∈ Icc xiStar (xiStar + 1), y ∈ kerWin := fun y hy => xiStar_mem_kerWin hy.1 hy.2
  -- `g'` is Lipschitz with constant `Cg`
  have hgl : ∀ y ∈ Icc xiStar (xiStar + 1), |deriv g y - deriv g xiStar| ≤ Cg * (y - xiStar) := by
    intro y hy
    have := (convex_Icc xiStar (xiStar + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := deriv g)
      (f' := deriv (deriv g)) (C := Cg) (fun z hz => (hgdd z (hI z hz)).hasDerivWithinAt)
      (fun z hz => by simpa using (hgb z hz).2) hxm hy
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hy.1), abs_sub_comm] using this
  have hG1 : ∀ y ∈ Icc xiStar (xiStar + 1), |g2d1Of D P c g y| ≤ Cg * (1 + 4 * M) * (y - xiStar) := by
    intro y hy
    obtain ⟨-, -, hl⟩ := hlip c hca y (hmem1 y hy)
    have hl' := hl xiStar (hmem1 _ hxm)
    have hyx : 0 ≤ y - xiStar := sub_nonneg.2 hy.1
    rw [abs_of_nonneg hyx] at hl'
    have hl'' : |deriv (tauHatOf D P c) y - t| ≤ M * (y - xiStar) :=
      hl'.trans (mul_le_mul_of_nonneg_right (hM1') hyx)
    have e : g2d1Of D P c g y = (deriv g y - deriv g xiStar) - k * (deriv (tauHatOf D P c) y - t) := by
      unfold g2d1Of; rw [← hkdef]; rw [mul_sub, ← hkt]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h1 := hgl y hy
    have h2 : |k * (deriv (tauHatOf D P c) y - t)| ≤ 4 * Cg * (M * (y - xiStar)) := by
      rw [abs_mul]
      exact mul_le_mul hk4 hl'' (abs_nonneg _) (by positivity)
    nlinarith only [h1, h2]
  have hG2 : ∀ y ∈ Icc xiStar (xiStar + 1), |g2d2Of D P c g y| ≤ Cg * (1 + 4 * M) := by
    intro y hy
    obtain ⟨-, -, hb2, -⟩ := hlip2 c hcb y (hmem2 y hy)
    have hb2' : |deriv (deriv (tauHatOf D P c)) y| ≤ M := hb2.trans hM2'
    have e : g2d2Of D P c g y = deriv (deriv g) y - k * deriv (deriv (tauHatOf D P c)) y := rfl
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h2 : |k * deriv (deriv (tauHatOf D P c)) y| ≤ 4 * Cg * M := by
      rw [abs_mul]
      exact mul_le_mul hk4 hb2' (abs_nonneg _) (by positivity)
    nlinarith only [(hgb y hy).2, h2]
  have hD1 : ∀ y ∈ Icc xiStar (xiStar + 1), HasDerivAt (g2funOf D P c g) (g2d1Of D P c g y) y := by
    intro y hy
    obtain ⟨hd, -, -⟩ := hlip c hca y (hmem1 y hy)
    have := ((hgd y (hI y hy)).sub_const (g xiStar)).sub
      ((((hd.hasDerivAt).sub_const (tauHatOf D P c xiStar)).const_mul k))
    exact this
  have hD2 : ∀ y ∈ Icc xiStar (xiStar + 1), HasDerivAt (g2d1Of D P c g) (g2d2Of D P c g y) y := by
    intro y hy
    obtain ⟨hd2, -, -⟩ := hlip2 c hcb y (hmem2 y hy)
    exact (hgdd y (hI y hy)).sub (hd2.hasDerivAt.const_mul k)
  have hz0 : g2funOf D P c g xiStar = 0 := by simp [g2funOf]
  have hz1 : g2d1Of D P c g xiStar = 0 := by
    unfold g2d1Of; rw [← htdef, ← hkdef, hkt]; ring
  refine ⟨hz0, by rw [(hD1 xiStar hxm).deriv, hz1], fun y hy => ⟨hD1 y hy, hD2 y hy, hG1 y hy, hG2 y hy, ?_⟩⟩
  have hyx : 0 ≤ y - xiStar := sub_nonneg.2 hy.1
  have hA0 : 0 ≤ Cg * (1 + 4 * M) := by positivity
  have := (convex_Icc xiStar y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g2funOf D P c g) (f' := g2d1Of D P c g)
    (C := Cg * (1 + 4 * M) * (y - xiStar))
    (fun z (hz : z ∈ Icc xiStar y) => (hD1 z ⟨hz.1, hz.2.trans hy.2⟩).hasDerivWithinAt)
    (fun z (hz : z ∈ Icc xiStar y) => by
      rw [Real.norm_eq_abs]
      refine (hG1 z ⟨hz.1, hz.2.trans hy.2⟩).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith [hz.2]) hA0)
    (show xiStar ∈ Icc xiStar y from ⟨le_rfl, hy.1⟩) (show y ∈ Icc xiStar y from ⟨hy.1, le_rfl⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hz0, sub_zero, abs_of_nonneg hyx] at this
  nlinarith only [this]


/-- **Second-order Euler-Maclaurin bound**: `PieceL2Bound P` for `ν_0 ≤ k_tip/10`. -/
theorem pieceL2BoundOf (D : OuterTipDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) : PieceL2BoundOf D P := by
  obtain ⟨M, c1g, hM, hc1g, hjet⟩ := g2_jetOf D P.toCutoffParams
  obtain ⟨c1D, hc1D, hdec⟩ := pieceL_decompOf D P hν
  obtain ⟨c1w, hc1w, hwin⟩ := chiSh_windowOf D P.toCutoffParams hν
  obtain ⟨Ks, c1s, hKs, hc1s, hsites⟩ := piece_sitesOf D P.toCutoffParams hν
  obtain ⟨Ca, c1a, hCa, hc1a, hbasic⟩ := tip_basicOf D.toOuterStripDatum P.toCutoffParams
  obtain ⟨Q, c1q, hQ, hc1q, hchi1⟩ := UpperE6.chi1Of_close D P.toCutoffParams
  obtain ⟨K0, hK0, c1z, hc1z, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P.toCutoffParams
  obtain ⟨Bt, Kw, hBt, hKw, c1t, hc1t, htd⟩ := tilde_derivsOf D P.toCutoffParams hν
  obtain ⟨c1l, hc1l, hlams⟩ := UpperE1.lam_le_of_large (ε := 1 / (Q + 1)) (by positivity)
  have hk := kTip_pos
  have hKd := P.Kδ_pos
  set k43 : ℝ := kTip ^ (-(4 / 3) : ℝ) with hk43
  have hk43p : 0 < k43 := Real.rpow_pos_of_pos hk _
  refine ⟨(1 + 4 * M) * (2 * Ks + 25 / 4 * Ca * k43 + 16 * k43 + Q ^ 2 * k43),
    max (max (max c1g c1D) (max c1w c1s)) (max (max c1a c1q) (max (max c1z c1t) (max c1l (max (20 / kTip) 1)))),
    by positivity, ?_, fun c hc d hd hd3 g Cg hCg hg hgb => ?_⟩
  · exact le_trans hc1g ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcg, hcD⟩, hcw, hcs⟩, ⟨hca, hcq⟩, ⟨hcz, hct⟩, hcl, hc20, hc1⟩ := hc
  have hc0 : 0 < c := by linarith
  have hkc20 : 20 ≤ kTip * c := by rw [div_le_iff₀ hk] at hc20; linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  obtain ⟨hz0, hz1, hz⟩ := hjet c hcg g Cg hCg hg hgb
  set A : ℝ := Cg * (1 + 4 * M) with hA
  have hA0 : 0 ≤ A := by positivity
  have hcont : ContinuousOn (g2funOf D P.toCutoffParams c g) (Icc xiStar (xiStar + 1)) := fun y hy =>
    (hz y hy).1.continuousAt.continuousWithinAt
  have hdc := hdec c hcD d hd (g2funOf D P.toCutoffParams c g) hcont hz0 hz1
  obtain ⟨hN1', hw⟩ := hwin c hcw
  set N := Nsplit P.toCutoffParams c with hNdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  have hl2 : lam c ^ 2 ≤ k43 * c⁻¹ := by
    have h1 := lam_sq_mul_cbrt hc0
    have h2 : 1 ≤ c ^ (1 / 3 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
    have h3 : 0 ≤ lam c ^ 2 := sq_nonneg _
    nlinarith only [h1, h2, h3]
  have hl2b : lam c ^ 2 ≤ k43 * c⁻¹ := hl2
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  -- the sites
  have hsite : |∑ k ∈ Finset.Icc 2 (2 * N), (g2funOf D P.toCutoffParams c g (chiTildeOf D P.toCutoffParams c k) -
      ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), g2funOf D P.toCutoffParams c g (chiShOf D.toOuterStripDatum P.toCutoffParams c t))| ≤
      A * Ks * c⁻¹ := by
    refine hsites c hcs (2 * N) le_rfl (g2funOf D P.toCutoffParams c g) (g2d1Of D P.toCutoffParams c g)
      (g2d2Of D P.toCutoffParams c g) A (xiStar + 1) hA0 (fun t ht => ?_) (fun k hk' => ?_) (fun y hy => ?_)
    · have h2 : (2 * N : ℕ) = 2 * N := rfl
      have : t ≤ 2 * (N : ℝ) + 1 / 2 := by have := ht.2; push_cast at this; exact this
      exact (hw t (by linarith [ht.1]) this).2
    · obtain ⟨t1, t2, t3, -, -, hchi⟩ := htd c hct
      have hk2 := (Finset.mem_Icc.mp hk').1
      have hk2N : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk').2
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      exact (hchi (k : ℝ) hk1 hk2N).2.1
    · obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨h1, h2, h3, h4, h5⟩ := hz y ⟨hy1.le, hy2⟩
      refine ⟨h1, h2, h3.trans ?_, h4⟩
      have : 0 ≤ y - xiStar := by linarith
      nlinarith only [hA0, hci, this]
  -- the tip integral
  obtain ⟨hlt1, hr5, hr1, -, hmint, -, habs⟩ := hbasic c hca
  have hgbd : ∀ y ∈ Ioc xiStar (chiShOf D.toOuterStripDatum P.toCutoffParams c 1),
      |g2funOf D P.toCutoffParams c g y| ≤ A * (5 / 2 * lam c) ^ 2 := by
    intro y hy
    have hy1 : y ∈ Icc xiStar (xiStar + 1) := ⟨hy.1.le, by linarith [hy.2]⟩
    have h1 := (hz y hy1).2.2.2.2
    have h2 : y - xiStar ≤ 5 / 2 * lam c := by linarith [hy.2]
    have h3 : 0 ≤ y - xiStar := by linarith [hy.1]
    refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 2) hA0)
  have htip := abs_setIntegral_mul_le (f := fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y)
    (g := g2funOf D P.toCutoffParams c g) measurableSet_Ioc hmint hgbd (by positivity) habs
  -- the half cell
  have hhalf : |∫ t in (1 : ℝ)..(3 / 2), g2funOf D P.toCutoffParams c g (chiShOf D.toOuterStripDatum P.toCutoffParams c t)| ≤
      A * (4 * lam c) ^ 2 * (1 / 2) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := 3 / 2)
      (f := fun t => g2funOf D P.toCutoffParams c g (chiShOf D.toOuterStripDatum P.toCutoffParams c t)) (C := A * (4 * lam c) ^ 2)
      (fun t ht => by
        rw [uIoc_of_le (by norm_num)] at ht
        obtain ⟨ht1, ht2⟩ := ht
        obtain ⟨hl, hu⟩ := hw t ht1.le (by linarith)
        obtain ⟨-, -, hsh, -⟩ := hsz c hcz t ht1.le (by nlinarith only [ht2, hkc20, hk])
        have hep : chiShOf D.toOuterStripDatum P.toCutoffParams c t - xiStar ≤ 4 * lam c := by
          have h1 : t ^ (2 / 3 : ℝ) ≤ 3 / 2 := by
            calc t ^ (2 / 3 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le (by norm_num)
              _ = t := Real.rpow_one t
              _ ≤ 3 / 2 := ht2
          have h2 : epsA c t = lam c * t ^ (2 / 3 : ℝ) := rfl
          rw [h2] at hsh
          nlinarith only [hsh, h1, hlam0]
        have := (hz _ ⟨hl.le, hu⟩).2.2.2.2
        rw [Real.norm_eq_abs]
        refine this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hep 2) hA0))
    rw [Real.norm_eq_abs] at this
    have h32 : |(3 / 2 : ℝ) - 1| = 1 / 2 := by norm_num [abs_of_pos]
    rw [h32] at this
    exact this
  -- the first site
  obtain ⟨hch1, hch2⟩ := hchi1 c hcq d hd
  have hQl : Q * lam c ≤ 1 := by
    have := hlams c hcl
    calc Q * lam c ≤ Q * (1 / (Q + 1)) := mul_le_mul_of_nonneg_left this hQ
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hchi1b : |g2funOf D P.toCutoffParams c g (chi1Of D P.toCutoffParams c d)| ≤ A * (Q * lam c) ^ 2 := by
    have h1 := (hz _ ⟨hch1.le, by linarith⟩).2.2.2.2
    have h3 : 0 ≤ chi1Of D P.toCutoffParams c d - xiStar := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 hch2 2) hA0)
  show |pieceLOf D P c d (g2funOf D P.toCutoffParams c g)| ≤ _
  rw [hdc]
  have e1 := abs_le.1 hsite
  have e2 := abs_le.1 htip
  have e3 := abs_le.1 hhalf
  have e4 := abs_le.1 hchi1b
  have hfin : |2 * ∑ k ∈ Finset.Icc 2 (2 * N), (g2funOf D P.toCutoffParams c g (chiTildeOf D P.toCutoffParams c k) -
      ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), g2funOf D P.toCutoffParams c g (chiShOf D.toOuterStripDatum P.toCutoffParams c t)) -
      (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P.toCutoffParams c 1), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y *
        g2funOf D P.toCutoffParams c g y) -
      2 * (∫ t in (1 : ℝ)..(3 / 2), g2funOf D P.toCutoffParams c g (chiShOf D.toOuterStripDatum P.toCutoffParams c t)) +
      g2funOf D P.toCutoffParams c g (chi1Of D P.toCutoffParams c d)| ≤
      2 * (A * Ks * c⁻¹) + A * (5 / 2 * lam c) ^ 2 * Ca + 2 * (A * (4 * lam c) ^ 2 * (1 / 2)) +
        A * (Q * lam c) ^ 2 := by
    rw [abs_le]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  refine hfin.trans ?_
  have hAl : 0 ≤ A * lam c ^ 2 := by positivity
  have m1 : A * lam c ^ 2 ≤ A * (k43 * c⁻¹) := mul_le_mul_of_nonneg_left hl2 hA0
  have m2 : A * lam c ^ 2 * Ca ≤ A * (k43 * c⁻¹) * Ca := mul_le_mul_of_nonneg_right m1 hCa
  have m3 : A * lam c ^ 2 * Q ^ 2 ≤ A * (k43 * c⁻¹) * Q ^ 2 := mul_le_mul_of_nonneg_right m1 (sq_nonneg _)
  have key : (1 + 4 * M) * (2 * Ks + 25 / 4 * Ca * k43 + 16 * k43 + Q ^ 2 * k43) * Cg / c =
      A * (2 * Ks + 25 / 4 * Ca * k43 + 16 * k43 + Q ^ 2 * k43) * c⁻¹ := by
    rw [hA, div_eq_mul_inv]; ring
  rw [key]
  nlinarith only [m1, m2, m3]


/-- **`PieceL2BoundAll`** (item (B) discharged). -/
theorem pieceL2BoundAllOf (D : OuterTipDatum) : PieceL2BoundAllOf D := fun P hν => pieceL2BoundOf D P hν


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.g2_jetOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g2_jetOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL2BoundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL2BoundOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL2BoundAllOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL2BoundAllOf

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`PieceReg` for `F_K`, unconditional** (absolute radius). -/
theorem pieceReg_FK_unconditionalOf (D : UpperDatum) : ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧
    ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs → ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (pieceFKOf D.toOuterTipDatum P) :=
  pieceReg_FKOf D (pieceL2BoundAllOf D.toOuterTipDatum)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_FK_unconditionalOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_FK_unconditionalOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
