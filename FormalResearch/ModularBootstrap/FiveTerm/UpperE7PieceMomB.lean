module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceMomA
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TipArg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartPsi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Cov
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Tip

/-!
# FIVE-U package E7, part 84: `L(τ̂) = O(1/c)` (item (A), complete)

`chiSh_cov_Ioc`: change of variables `y = χ^sh_a`: for `g` continuous on `(ξ_*, ∞)` and `b ≥ 1`,
`∫_{(χ^sh_1, χ^sh_b]} 2 M_c' g = 2 ∫_1^b g(χ^sh_a) da` (both sides integrable).
`tauHat_deriv_xiStar`: `τ̂'(ξ_*) = 1 + O(1/c)`.
`pieceL_tau`: `|L τ̂| ≤ C/c` for `|d| ≤ c^{-1/3}` (`L = pieceL`), together with the integrability of `2 M_c' τ̂`, `2 M_c'` on `(ξ_*, Y_c]`
needed by `pieceL_taylor`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE2 FormalResearch.ModularBootstrap.Upper.Comb

lemma abs_add4 (x y z w : ℝ) : |x + y + z + w| ≤ |x| + |y| + |z| + |w| := by
  have h1 := abs_add_le (x + y + z) w
  have h2 := abs_add_le (x + y) z
  have h3 := abs_add_le x y
  linarith

/-- **Change of variables** `y = χ^sh_a` on `(1, b]`. -/
theorem chiSh_cov_Ioc (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ b : ℝ, 1 ≤ b →
    ∀ g : ℝ → ℝ, ContinuousOn g (Ioi xiStar) → chiSh P c 1 ≤ chiSh P c b ∧
      IntegrableOn (fun y => 2 * deriv (Mc P c) y * g y) (Ioc (chiSh P c 1) (chiSh P c b)) ∧
      (∫ y in Ioc (chiSh P c 1) (chiSh P c b), 2 * deriv (Mc P c) y * g y) =
        2 * ∫ a in (1 : ℝ)..b, g (chiSh P c a) := by
  obtain ⟨c1, hc1, hcal⟩ := chiSh_calculus P
  have hKd := P.Kδ_pos
  refine ⟨max c1 ((16 * P.Kδ) ^ 2 + 1), le_trans hc1 (le_max_left _ _), fun c hc b hb g hg => ?_⟩
  have hcc : c1 ≤ c := (le_max_left _ _).trans hc
  have hc4 : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hc4
  obtain ⟨hj, hpos⟩ := hcal c hcc
  have hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiSh P c) (xj1 P c a) a := fun a ha => (hj a ha).1
  have hmono := chiSh_strictMonoOn hjet hpos
  have hcont : ∀ a : ℝ, 1 ≤ a → ContinuousAt (chiSh P c) a := fun a ha =>
    (hjet a (by linarith)).continuousAt
  obtain ⟨hlt1, -, -⟩ := chiSh_spec P hc0 (le_refl (1 : ℝ))
  have hle1b : chiSh P c 1 ≤ chiSh P c b := hmono.monotoneOn (show (1 : ℝ) ∈ Ici 1 from le_rfl)
    (show b ∈ Ici 1 from hb) hb
  have hm : IntegrableOn (fun y => 2 * deriv (Mc P c) y) (Ioc xiStar (chiSh P c b)) :=
    (integrableOn_deriv_Mc_Ioc P (x := chiSh P c b) rfl hδ0 hδ1).const_mul 2
  have hm' : IntegrableOn (fun y => 2 * deriv (Mc P c) y) (Icc (chiSh P c 1) (chiSh P c b)) := by
    refine (integrableOn_Icc_iff_integrableOn_Ioc (ha := eNorm_ne_top)).mpr (hm.mono_set ?_)
    intro y hy; exact ⟨lt_trans hlt1 hy.1, hy.2⟩
  have hgc : ContinuousOn g (Icc (chiSh P c 1) (chiSh P c b)) := hg.mono (fun y hy => lt_of_lt_of_le hlt1 hy.1)
  have hint : IntegrableOn (fun y => 2 * deriv (Mc P c) y * g y) (Ioc (chiSh P c 1) (chiSh P c b)) :=
    (hm'.mul_continuousOn hgc isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨hle1b, hint, ?_⟩
  have hder : ∀ a ∈ Ioc (1 : ℝ) b, HasDerivWithinAt (chiSh P c) (xj1 P c a) (Ioc 1 b) a := fun a ha =>
    (hjet a (by have := ha.1; linarith)).hasDerivWithinAt
  have hinj : InjOn (chiSh P c) (Ioc 1 b) := hmono.injOn.mono (fun a ha => le_of_lt ha.1)
  have himg : chiSh P c '' Ioc 1 b = Ioc (chiSh P c 1) (chiSh P c b) := by
    ext y
    simp only [mem_image, mem_Ioc]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨hmono (show (1 : ℝ) ∈ Ici 1 from le_rfl) (show a ∈ Ici 1 from ha.1.le) ha.1,
        hmono.monotoneOn (show a ∈ Ici 1 from ha.1.le) (show b ∈ Ici 1 from hb) ha.2⟩
    · rintro ⟨hy1, hy2⟩
      have hcon : ContinuousOn (chiSh P c) (Icc 1 b) := fun a ha => (hcont a ha.1).continuousWithinAt
      obtain ⟨a, ha, hay⟩ := intermediate_value_Icc hb hcon ⟨hy1.le, hy2⟩
      refine ⟨a, ⟨?_, ha.2⟩, hay⟩
      rcases ha.1.eq_or_lt with h | h
      · exfalso; rw [← h] at hay; linarith
      · exact h
  set G : ℝ → ℝ := fun y => 2 * deriv (Mc P c) y * g y with hG
  have heq : ∀ a ∈ Ioc (1 : ℝ) b, |xj1 P c a| • G (chiSh P c a) = 2 * g (chiSh P c a) := by
    intro a ha
    have ha1 : 1 ≤ a := le_of_lt ha.1
    have hx : 0 < xj1 P c a := hpos a ha1
    have hM : deriv (Mc P c) (chiSh P c a) ≠ 0 := by
      intro h0
      have : xj1 P c a = 0 := by unfold xj1; rw [h0]; simp
      exact hx.ne' this
    rw [abs_of_pos hx, smul_eq_mul]
    simp only [hG]
    have hone : xj1 P c a * deriv (Mc P c) (chiSh P c a) = 1 := by
      unfold xj1; exact inv_mul_cancel₀ hM
    calc xj1 P c a * (2 * deriv (Mc P c) (chiSh P c a) * g (chiSh P c a)) =
        2 * (xj1 P c a * deriv (Mc P c) (chiSh P c a)) * g (chiSh P c a) := by ring
      _ = _ := by rw [hone]; ring
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hder hinj G
  rw [himg] at h2
  rw [h2, setIntegral_congr_fun measurableSet_Ioc heq, integral_const_mul,
    intervalIntegral.integral_of_le hb]

/-- `τ̂'(ξ_*) = 1 + O(1/c)`. -/
theorem tauHat_deriv_xiStar (P : CutoffParams) : ∃ M c1 : ℝ, 0 < M ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    DifferentiableAt ℝ (tauHat P c) xiStar ∧ |deriv (tauHat P c) xiStar - 1| ≤ M / c := by
  obtain ⟨τ0, M, hτ0, hM, h⟩ := psiDelta_near_zero
  have hKd := P.Kδ_pos
  refine ⟨M, (16 * P.Kδ) ^ 2 + 1, hM, by nlinarith [sq_nonneg (16 * P.Kδ)], fun c hc => ?_⟩
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hc
  obtain ⟨-, hd⟩ := h (delta P c) hδ0 hδ1
  obtain ⟨d, hdd, hdM⟩ := hd 0 (by rw [abs_zero]; linarith)
  have hdd' : HasDerivAt (psiDelta (delta P c)) d (langerTau xiStar) := by rw [langerTau_xiStar]; exact hdd
  have h1 := hdd'.comp xiStar hasDerivAt_langerTau_xiStar
  have h2 : HasDerivAt (tauHat P c) (1 + c⁻¹ * (d * 1)) xiStar :=
    hasDerivAt_langerTau_xiStar.add (h1.const_mul c⁻¹)
  refine ⟨h2.differentiableAt, ?_⟩
  rw [h2.deriv]
  have : 1 + c⁻¹ * (d * 1) - 1 = d / c := by rw [div_eq_mul_inv]; ring
  rw [this, abs_div, abs_of_pos hc0]
  exact div_le_div_of_nonneg_right hdM hc0.le

/-- **`L(τ̂) = O(1/c)`** (with the integrability facts used by `pieceL_taylor`). -/
theorem pieceL_tau (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) : ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y) (Ioc xiStar (pieceYc P.toCutoffParams c)) ∧
      IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y * tauHat P.toCutoffParams c y)
        (Ioc xiStar (pieceYc P.toCutoffParams c)) ∧
      |pieceL P c d (tauHat P.toCutoffParams c)| ≤ C * c⁻¹ := by
  obtain ⟨Cl, c1l, hCl, hc1l, hmom⟩ := tip_linear_moment_ext P.toCutoffParams hν
  obtain ⟨c1v, hc1v, hcov⟩ := chiSh_cov_Ioc P.toCutoffParams
  obtain ⟨Ct, c1t, hCt, hc1t, htip⟩ := tip_tauhat P.toCutoffParams
  obtain ⟨Bx, c1x, hBx, hc1x, hxs⟩ := tauHat_xiStar_le P.toCutoffParams
  obtain ⟨Md, c1d, hMd, hc1d, hder⟩ := tauHat_deriv_xiStar P.toCutoffParams
  obtain ⟨c1ls, hc1ls, hlams⟩ := UpperE1.lam_le_of_large (ε := 1 / 2) (by norm_num)
  have hKd := P.Kδ_pos
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  obtain ⟨hκ1, hκ2⟩ := kappaComb_bounds
  have hκ := kappaComb_pos
  set k23 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk23
  obtain ⟨ha1, ha2⟩ := airyZero_one
  refine ⟨Cl + k23 / kappaComb + 3 / 2 * Bx + |airyZero 1| / kappaComb * Md / 2,
    max (max (max c1l c1v) (max c1t c1x)) (max c1d (max c1ls (max ((16 * P.Kδ) ^ 2 + 1) (2 / P.ν0)))), by positivity, ?_,
    fun c hc d hd hd3 => ?_⟩
  · exact hc1l.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcl, hcv⟩, hct, hcx⟩, hcd, hcls, hc4, hcν⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hlam1 : lam c ≤ 1 / 2 := hlams c hcls
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδ1 := delta_lt_quarter P.toCutoffParams hc4
  have hNg := nsplit_ge_half P.toCutoffParams hcν
  have hN1 : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have h2 : 2 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcν; linarith
    have : P.toCutoffParams.ν0 = P.ν0 := rfl
    rw [this] at hNg
    linarith
  have hN1' : 1 ≤ Nsplit P.toCutoffParams c := by exact_mod_cast hN1
  set N := Nsplit P.toCutoffParams c with hNdef
  have hb : (1 : ℝ) ≤ 2 * (N : ℝ) + 1 / 2 := by linarith
  obtain ⟨hlt1, -, -⟩ := chiSh_spec P.toCutoffParams hc0 (le_refl (1 : ℝ))
  have hτc : ContinuousOn (tauHat P.toCutoffParams c) (Ioi xiStar) := continuousOn_tauHat _ c
  obtain ⟨hle, hIc1', hIc2'⟩ := hcov c hcv (2 * (N : ℝ) + 1 / 2) hb _ hτc
  have hIc1 : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y * tauHat P.toCutoffParams c y)
      (Ioc (chiSh P.toCutoffParams c 1) (pieceYc P.toCutoffParams c)) := hIc1'
  have hIc2 : (∫ y in Ioc (chiSh P.toCutoffParams c 1) (pieceYc P.toCutoffParams c),
      2 * deriv (Mc P.toCutoffParams c) y * tauHat P.toCutoffParams c y) =
        2 * ∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), tauHat P.toCutoffParams c (chiSh P.toCutoffParams c a) := hIc2'
  obtain ⟨-, hIc1m0, -⟩ := hcov c hcv (2 * (N : ℝ) + 1 / 2) hb (fun _ => 1) continuousOn_const
  have hIc1m : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y)
      (Ioc (chiSh P.toCutoffParams c 1) (pieceYc P.toCutoffParams c)) := by
    refine hIc1m0.congr_fun (fun y _ => by simp) measurableSet_Ioc
  obtain ⟨htipI, -⟩ := htip c hct
  have hmtip : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y) (Ioc xiStar (chiSh P.toCutoffParams c 1)) :=
    (integrableOn_deriv_Mc_Ioc P.toCutoffParams (x := chiSh P.toCutoffParams c 1) rfl hδ0 hδ1).const_mul 2
  have hYc : pieceYc P.toCutoffParams c = chiSh P.toCutoffParams c (2 * (N : ℝ) + 1 / 2) := rfl
  have hU : Ioc xiStar (chiSh P.toCutoffParams c 1) ∪ Ioc (chiSh P.toCutoffParams c 1) (pieceYc P.toCutoffParams c) =
      Ioc xiStar (pieceYc P.toCutoffParams c) := Ioc_union_Ioc_eq_Ioc hlt1.le (by rw [hYc]; exact hle)
  have hDj : Disjoint (Ioc xiStar (chiSh P.toCutoffParams c 1)) (Ioc (chiSh P.toCutoffParams c 1) (pieceYc P.toCutoffParams c)) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hm1 : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y) (Ioc xiStar (pieceYc P.toCutoffParams c)) := by
    rw [← hU]; exact hmtip.union hIc1m
  have hm2 : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y * tauHat P.toCutoffParams c y)
      (Ioc xiStar (pieceYc P.toCutoffParams c)) := by
    rw [← hU]; exact htipI.union hIc1
  refine ⟨hm1, hm2, ?_⟩
  have hint_eq : ∫ y in Ioc xiStar (pieceYc P.toCutoffParams c), 2 * deriv (Mc P.toCutoffParams c) y * tauHat P.toCutoffParams c y =
      (∫ y in Ioc xiStar (chiSh P.toCutoffParams c 1), 2 * deriv (Mc P.toCutoffParams c) y * tauHat P.toCutoffParams c y) +
        2 * ∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), tauHat P.toCutoffParams c (chiSh P.toCutoffParams c a) := by
    rw [← hU, setIntegral_union hDj measurableSet_Ioc htipI hIc1, hIc2]
  have hsum := sum_Icc_two_eq_range (fun k : ℕ => tauHat P.toCutoffParams c (chiTilde P.toCutoffParams c (k : ℝ))) N hN1'
  have hΛ := hmom c hcl d hd
  have hform : pieceL P c d (tauHat P.toCutoffParams c) =
      ((tauHat P.toCutoffParams c (chi1 P.toCutoffParams c d) +
          2 * ∑ k ∈ Finset.Icc 2 (2 * N), tauHat P.toCutoffParams c (chiTilde P.toCutoffParams c k) -
          (∫ y in Ioc xiStar (chiSh P.toCutoffParams c 1), 2 * deriv (Mc P.toCutoffParams c) y * tauHat P.toCutoffParams c y) -
          2 * ∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), tauHat P.toCutoffParams c (chiSh P.toCutoffParams c a)) -
        (-(lam c * |airyZero 1| / kappaComb) + lam c * d / kappaComb)) +
      (lam c / kappaComb) * d + 3 / 2 * tauHat P.toCutoffParams c xiStar +
        |airyZero 1| * lam c / kappaComb * (deriv (tauHat P.toCutoffParams c) xiStar - 1) := by
    unfold pieceL
    rw [hint_eq]
    simp only [hsum]
    ring
  rw [hform]
  have b1 := hΛ
  have b2 : |(lam c / kappaComb) * d| ≤ k23 / kappaComb * c⁻¹ := by
    rw [abs_mul, abs_of_pos (div_pos hlam0 hκ)]
    have := mul_le_mul_of_nonneg_left hd3 (div_pos hlam0 hκ).le
    have e := lam_mul_cm13 hc0
    calc lam c / kappaComb * |d| ≤ lam c / kappaComb * c ^ (-(1 / 3) : ℝ) := this
      _ = k23 / kappaComb * c⁻¹ := by rw [div_mul_eq_mul_div, e]; ring
  have b3 : |3 / 2 * tauHat P.toCutoffParams c xiStar| ≤ 3 / 2 * Bx * c⁻¹ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have := hxs c hcx
    rw [div_eq_mul_inv] at this
    nlinarith only [this]
  have b4 : |(|airyZero 1| * lam c / kappaComb * (deriv (tauHat P.toCutoffParams c) xiStar - 1))| ≤
      |airyZero 1| / kappaComb * Md / 2 * c⁻¹ := by
    have hder' := (hder c hcd).2
    have hnn : 0 ≤ |airyZero 1| * lam c / kappaComb := by positivity
    rw [abs_mul, abs_of_nonneg hnn]
    calc |airyZero 1| * lam c / kappaComb * |deriv (tauHat P.toCutoffParams c) xiStar - 1|
        ≤ |airyZero 1| * lam c / kappaComb * (Md / c) := mul_le_mul_of_nonneg_left hder' hnn
      _ ≤ |airyZero 1| * (1 / 2) / kappaComb * (Md / c) := by gcongr
      _ = _ := by rw [div_eq_mul_inv Md c]; ring
  refine (abs_add4 _ _ _ _).trans ?_
  linarith only [b1, b2, b3, b4]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chiSh_cov_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiSh_cov_Ioc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_deriv_xiStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_deriv_xiStar

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_tau

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Change of variables** `y = χ^sh_a` on `(1, b]`. -/
theorem chiSh_cov_IocOf (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ b : ℝ, 1 ≤ b →
    ∀ g : ℝ → ℝ, ContinuousOn g (Ioi xiStar) → chiShOf D.toOuterStripDatum P c 1 ≤ chiShOf D.toOuterStripDatum P c b ∧
      IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * g y) (Ioc (chiShOf D.toOuterStripDatum P c 1) (chiShOf D.toOuterStripDatum P c b)) ∧
      (∫ y in Ioc (chiShOf D.toOuterStripDatum P c 1) (chiShOf D.toOuterStripDatum P c b), 2 * deriv (McOf D.toOuterStripDatum P c) y * g y) =
        2 * ∫ a in (1 : ℝ)..b, g (chiShOf D.toOuterStripDatum P c a) := by
  obtain ⟨c1, hc1, hcal⟩ := chiShOf_calculus D.toOuterStripDatum P
  have hKd := P.Kδ_pos
  refine ⟨max c1 ((16 * P.Kδ) ^ 2 + 1), le_trans hc1 (le_max_left _ _), fun c hc b hb g hg => ?_⟩
  have hcc : c1 ≤ c := (le_max_left _ _).trans hc
  have hc4 : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hc4
  obtain ⟨hj, hpos⟩ := hcal c hcc
  have hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiShOf D.toOuterStripDatum P c) (xj1Of D.toOuterStripDatum P c a) a := fun a ha => (hj a ha).1
  have hmono := UpperE2.chiShOf_strictMonoOn hjet hpos
  have hcont : ∀ a : ℝ, 1 ≤ a → ContinuousAt (chiShOf D.toOuterStripDatum P c) a := fun a ha =>
    (hjet a (by linarith)).continuousAt
  obtain ⟨hlt1, -, -⟩ := chiShOf_spec D.toOuterStripDatum P hc0 (le_refl (1 : ℝ))
  have hle1b : chiShOf D.toOuterStripDatum P c 1 ≤ chiShOf D.toOuterStripDatum P c b := hmono.monotoneOn (show (1 : ℝ) ∈ Ici 1 from le_rfl)
    (show b ∈ Ici 1 from hb) hb
  have hm : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y) (Ioc xiStar (chiShOf D.toOuterStripDatum P c b)) :=
    (integrableOn_deriv_McOf_Ioc D.toOuterStripDatum P (x := chiShOf D.toOuterStripDatum P c b) rfl hδ0 hδ1).const_mul 2
  have hm' : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y) (Icc (chiShOf D.toOuterStripDatum P c 1) (chiShOf D.toOuterStripDatum P c b)) := by
    refine (integrableOn_Icc_iff_integrableOn_Ioc (ha := eNorm_ne_top)).mpr (hm.mono_set ?_)
    intro y hy; exact ⟨lt_trans hlt1 hy.1, hy.2⟩
  have hgc : ContinuousOn g (Icc (chiShOf D.toOuterStripDatum P c 1) (chiShOf D.toOuterStripDatum P c b)) := hg.mono (fun y hy => lt_of_lt_of_le hlt1 hy.1)
  have hint : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * g y) (Ioc (chiShOf D.toOuterStripDatum P c 1) (chiShOf D.toOuterStripDatum P c b)) :=
    (hm'.mul_continuousOn hgc isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨hle1b, hint, ?_⟩
  have hder : ∀ a ∈ Ioc (1 : ℝ) b, HasDerivWithinAt (chiShOf D.toOuterStripDatum P c) (xj1Of D.toOuterStripDatum P c a) (Ioc 1 b) a := fun a ha =>
    (hjet a (by have := ha.1; linarith)).hasDerivWithinAt
  have hinj : InjOn (chiShOf D.toOuterStripDatum P c) (Ioc 1 b) := hmono.injOn.mono (fun a ha => le_of_lt ha.1)
  have himg : chiShOf D.toOuterStripDatum P c '' Ioc 1 b = Ioc (chiShOf D.toOuterStripDatum P c 1) (chiShOf D.toOuterStripDatum P c b) := by
    ext y
    simp only [mem_image, mem_Ioc]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨hmono (show (1 : ℝ) ∈ Ici 1 from le_rfl) (show a ∈ Ici 1 from ha.1.le) ha.1,
        hmono.monotoneOn (show a ∈ Ici 1 from ha.1.le) (show b ∈ Ici 1 from hb) ha.2⟩
    · rintro ⟨hy1, hy2⟩
      have hcon : ContinuousOn (chiShOf D.toOuterStripDatum P c) (Icc 1 b) := fun a ha => (hcont a ha.1).continuousWithinAt
      obtain ⟨a, ha, hay⟩ := intermediate_value_Icc hb hcon ⟨hy1.le, hy2⟩
      refine ⟨a, ⟨?_, ha.2⟩, hay⟩
      rcases ha.1.eq_or_lt with h | h
      · exfalso; rw [← h] at hay; linarith
      · exact h
  set G : ℝ → ℝ := fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * g y with hG
  have heq : ∀ a ∈ Ioc (1 : ℝ) b, |xj1Of D.toOuterStripDatum P c a| • G (chiShOf D.toOuterStripDatum P c a) = 2 * g (chiShOf D.toOuterStripDatum P c a) := by
    intro a ha
    have ha1 : 1 ≤ a := le_of_lt ha.1
    have hx : 0 < xj1Of D.toOuterStripDatum P c a := hpos a ha1
    have hM : deriv (McOf D.toOuterStripDatum P c) (chiShOf D.toOuterStripDatum P c a) ≠ 0 := by
      intro h0
      have : xj1Of D.toOuterStripDatum P c a = 0 := by unfold xj1Of; rw [h0]; simp
      exact hx.ne' this
    rw [abs_of_pos hx, smul_eq_mul]
    simp only [hG]
    have hone : xj1Of D.toOuterStripDatum P c a * deriv (McOf D.toOuterStripDatum P c) (chiShOf D.toOuterStripDatum P c a) = 1 := by
      unfold xj1Of; exact inv_mul_cancel₀ hM
    calc xj1Of D.toOuterStripDatum P c a * (2 * deriv (McOf D.toOuterStripDatum P c) (chiShOf D.toOuterStripDatum P c a) * g (chiShOf D.toOuterStripDatum P c a)) =
        2 * (xj1Of D.toOuterStripDatum P c a * deriv (McOf D.toOuterStripDatum P c) (chiShOf D.toOuterStripDatum P c a)) * g (chiShOf D.toOuterStripDatum P c a) := by ring
      _ = _ := by rw [hone]; ring
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hder hinj G
  rw [himg] at h2
  rw [h2, setIntegral_congr_fun measurableSet_Ioc heq, integral_const_mul,
    intervalIntegral.integral_of_le hb]


/-- `τ̂'(ξ_*) = 1 + O(1/c)`. -/
theorem tauHat_deriv_xiStarOf (D : OuterTipDatum) (P : CutoffParams) : ∃ M c1 : ℝ, 0 < M ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    DifferentiableAt ℝ (tauHatOf D P c) xiStar ∧ |deriv (tauHatOf D P c) xiStar - 1| ≤ M / c := by
  obtain ⟨τ0, M, hτ0, hM, h⟩ := psiDeltaOf_near_zero D (UpperE0.e0Of D)
  have hKd := P.Kδ_pos
  refine ⟨M, (16 * P.Kδ) ^ 2 + 1, hM, by nlinarith [sq_nonneg (16 * P.Kδ)], fun c hc => ?_⟩
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hc
  obtain ⟨-, hd⟩ := h (delta P c) hδ0 hδ1
  obtain ⟨d, hdd, hdM⟩ := hd 0 (by rw [abs_zero]; linarith)
  have hdd' : HasDerivAt (UpperE0.psiDeltaOf D (delta P c)) d (langerTau xiStar) := by rw [langerTau_xiStar]; exact hdd
  have h1 := hdd'.comp xiStar hasDerivAt_langerTau_xiStar
  have h2 : HasDerivAt (tauHatOf D P c) (1 + c⁻¹ * (d * 1)) xiStar :=
    hasDerivAt_langerTau_xiStar.add (h1.const_mul c⁻¹)
  refine ⟨h2.differentiableAt, ?_⟩
  rw [h2.deriv]
  have : 1 + c⁻¹ * (d * 1) - 1 = d / c := by rw [div_eq_mul_inv]; ring
  rw [this, abs_div, abs_of_pos hc0]
  exact div_le_div_of_nonneg_right hdM hc0.le


/-- **`L(τ̂) = O(1/c)`** (with the integrability facts used by `pieceL_taylor`). -/
theorem pieceL_tauOf (D : OuterTipDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) : ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y) (Ioc xiStar (pieceYcOf D P.toCutoffParams c)) ∧
      IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * tauHatOf D P.toCutoffParams c y)
        (Ioc xiStar (pieceYcOf D P.toCutoffParams c)) ∧
      |pieceLOf D P c d (tauHatOf D P.toCutoffParams c)| ≤ C * c⁻¹ := by
  obtain ⟨Cl, c1l, hCl, hc1l, hmom⟩ := tip_linear_moment_extOf D P.toCutoffParams hν
  obtain ⟨c1v, hc1v, hcov⟩ := chiSh_cov_IocOf D P.toCutoffParams
  obtain ⟨Ct, c1t, hCt, hc1t, htip⟩ := tip_tauhatOf D P.toCutoffParams
  obtain ⟨Bx, c1x, hBx, hc1x, hxs⟩ := tauHat_xiStar_leOf D P.toCutoffParams
  obtain ⟨Md, c1d, hMd, hc1d, hder⟩ := tauHat_deriv_xiStarOf D P.toCutoffParams
  obtain ⟨c1ls, hc1ls, hlams⟩ := UpperE1.lam_le_of_large (ε := 1 / 2) (by norm_num)
  have hKd := P.Kδ_pos
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  obtain ⟨hκ1, hκ2⟩ := kappaComb_bounds
  have hκ := kappaComb_pos
  set k23 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk23
  obtain ⟨ha1, ha2⟩ := airyZero_one
  refine ⟨Cl + k23 / kappaComb + 3 / 2 * Bx + |airyZero 1| / kappaComb * Md / 2,
    max (max (max c1l c1v) (max c1t c1x)) (max c1d (max c1ls (max ((16 * P.Kδ) ^ 2 + 1) (2 / P.ν0)))), by positivity, ?_,
    fun c hc d hd hd3 => ?_⟩
  · exact hc1l.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcl, hcv⟩, hct, hcx⟩, hcd, hcls, hc4, hcν⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hlam1 : lam c ≤ 1 / 2 := hlams c hcls
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδ1 := delta_lt_quarter P.toCutoffParams hc4
  have hNg := nsplit_ge_half P.toCutoffParams hcν
  have hN1 : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have h2 : 2 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcν; linarith
    have : P.toCutoffParams.ν0 = P.ν0 := rfl
    rw [this] at hNg
    linarith
  have hN1' : 1 ≤ Nsplit P.toCutoffParams c := by exact_mod_cast hN1
  set N := Nsplit P.toCutoffParams c with hNdef
  have hb : (1 : ℝ) ≤ 2 * (N : ℝ) + 1 / 2 := by linarith
  obtain ⟨hlt1, -, -⟩ := chiShOf_spec D.toOuterStripDatum P.toCutoffParams hc0 (le_refl (1 : ℝ))
  have hτc : ContinuousOn (tauHatOf D P.toCutoffParams c) (Ioi xiStar) := continuousOn_tauHatOf D _ c
  obtain ⟨hle, hIc1', hIc2'⟩ := hcov c hcv (2 * (N : ℝ) + 1 / 2) hb _ hτc
  have hIc1 : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * tauHatOf D P.toCutoffParams c y)
      (Ioc (chiShOf D.toOuterStripDatum P.toCutoffParams c 1) (pieceYcOf D P.toCutoffParams c)) := hIc1'
  have hIc2 : (∫ y in Ioc (chiShOf D.toOuterStripDatum P.toCutoffParams c 1) (pieceYcOf D P.toCutoffParams c),
      2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * tauHatOf D P.toCutoffParams c y) =
        2 * ∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), tauHatOf D P.toCutoffParams c (chiShOf D.toOuterStripDatum P.toCutoffParams c a) := hIc2'
  obtain ⟨-, hIc1m0, -⟩ := hcov c hcv (2 * (N : ℝ) + 1 / 2) hb (fun _ => 1) continuousOn_const
  have hIc1m : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y)
      (Ioc (chiShOf D.toOuterStripDatum P.toCutoffParams c 1) (pieceYcOf D P.toCutoffParams c)) := by
    refine hIc1m0.congr_fun (fun y _ => by simp) measurableSet_Ioc
  obtain ⟨htipI, -⟩ := htip c hct
  have hmtip : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y) (Ioc xiStar (chiShOf D.toOuterStripDatum P.toCutoffParams c 1)) :=
    (integrableOn_deriv_McOf_Ioc D.toOuterStripDatum P.toCutoffParams (x := chiShOf D.toOuterStripDatum P.toCutoffParams c 1) rfl hδ0 hδ1).const_mul 2
  have hYc : pieceYcOf D P.toCutoffParams c = chiShOf D.toOuterStripDatum P.toCutoffParams c (2 * (N : ℝ) + 1 / 2) := rfl
  have hU : Ioc xiStar (chiShOf D.toOuterStripDatum P.toCutoffParams c 1) ∪ Ioc (chiShOf D.toOuterStripDatum P.toCutoffParams c 1) (pieceYcOf D P.toCutoffParams c) =
      Ioc xiStar (pieceYcOf D P.toCutoffParams c) := Ioc_union_Ioc_eq_Ioc hlt1.le (by rw [hYc]; exact hle)
  have hDj : Disjoint (Ioc xiStar (chiShOf D.toOuterStripDatum P.toCutoffParams c 1)) (Ioc (chiShOf D.toOuterStripDatum P.toCutoffParams c 1) (pieceYcOf D P.toCutoffParams c)) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hm1 : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y) (Ioc xiStar (pieceYcOf D P.toCutoffParams c)) := by
    rw [← hU]; exact hmtip.union hIc1m
  have hm2 : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * tauHatOf D P.toCutoffParams c y)
      (Ioc xiStar (pieceYcOf D P.toCutoffParams c)) := by
    rw [← hU]; exact htipI.union hIc1
  refine ⟨hm1, hm2, ?_⟩
  have hint_eq : ∫ y in Ioc xiStar (pieceYcOf D P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * tauHatOf D P.toCutoffParams c y =
      (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P.toCutoffParams c 1), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * tauHatOf D P.toCutoffParams c y) +
        2 * ∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), tauHatOf D P.toCutoffParams c (chiShOf D.toOuterStripDatum P.toCutoffParams c a) := by
    rw [← hU, setIntegral_union hDj measurableSet_Ioc htipI hIc1, hIc2]
  have hsum := sum_Icc_two_eq_range (fun k : ℕ => tauHatOf D P.toCutoffParams c (chiTildeOf D P.toCutoffParams c (k : ℝ))) N hN1'
  have hΛ := hmom c hcl d hd
  have hform : pieceLOf D P c d (tauHatOf D P.toCutoffParams c) =
      ((tauHatOf D P.toCutoffParams c (chi1Of D P.toCutoffParams c d) +
          2 * ∑ k ∈ Finset.Icc 2 (2 * N), tauHatOf D P.toCutoffParams c (chiTildeOf D P.toCutoffParams c k) -
          (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P.toCutoffParams c 1), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * tauHatOf D P.toCutoffParams c y) -
          2 * ∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), tauHatOf D P.toCutoffParams c (chiShOf D.toOuterStripDatum P.toCutoffParams c a)) -
        (-(lam c * |airyZero 1| / kappaComb) + lam c * d / kappaComb)) +
      (lam c / kappaComb) * d + 3 / 2 * tauHatOf D P.toCutoffParams c xiStar +
        |airyZero 1| * lam c / kappaComb * (deriv (tauHatOf D P.toCutoffParams c) xiStar - 1) := by
    unfold pieceLOf
    rw [hint_eq]
    simp only [hsum]
    ring
  rw [hform]
  have b1 := hΛ
  have b2 : |(lam c / kappaComb) * d| ≤ k23 / kappaComb * c⁻¹ := by
    rw [abs_mul, abs_of_pos (div_pos hlam0 hκ)]
    have := mul_le_mul_of_nonneg_left hd3 (div_pos hlam0 hκ).le
    have e := lam_mul_cm13 hc0
    calc lam c / kappaComb * |d| ≤ lam c / kappaComb * c ^ (-(1 / 3) : ℝ) := this
      _ = k23 / kappaComb * c⁻¹ := by rw [div_mul_eq_mul_div, e]; ring
  have b3 : |3 / 2 * tauHatOf D P.toCutoffParams c xiStar| ≤ 3 / 2 * Bx * c⁻¹ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have := hxs c hcx
    rw [div_eq_mul_inv] at this
    nlinarith only [this]
  have b4 : |(|airyZero 1| * lam c / kappaComb * (deriv (tauHatOf D P.toCutoffParams c) xiStar - 1))| ≤
      |airyZero 1| / kappaComb * Md / 2 * c⁻¹ := by
    have hder' := (hder c hcd).2
    have hnn : 0 ≤ |airyZero 1| * lam c / kappaComb := by positivity
    rw [abs_mul, abs_of_nonneg hnn]
    calc |airyZero 1| * lam c / kappaComb * |deriv (tauHatOf D P.toCutoffParams c) xiStar - 1|
        ≤ |airyZero 1| * lam c / kappaComb * (Md / c) := mul_le_mul_of_nonneg_left hder' hnn
      _ ≤ |airyZero 1| * (1 / 2) / kappaComb * (Md / c) := by gcongr
      _ = _ := by rw [div_eq_mul_inv Md c]; ring
  refine (abs_add4 _ _ _ _).trans ?_
  linarith only [b1, b2, b3, b4]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chiSh_cov_IocOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiSh_cov_IocOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_deriv_xiStarOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_deriv_xiStarOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_tauOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_tauOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7

