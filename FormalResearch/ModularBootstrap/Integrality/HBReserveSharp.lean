module

public import FormalResearch.ModularBootstrap.Integrality.HBReserveUpperBound

/-!
# `int:hb-reserve`(c) and the sharp reserve `R`

`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`) at a general strict Hermite-Biehler datum `D` and
`CommonSource` `C`:

* `int_hb_reserve_weak`: (c), the constrained weak infimum equals `B(c)`: the set of `τ` admitting a nonzero test
  nonnegative on `F_c ∪ [τ, ∞)` with `g_vac ≥ 0` has least element `B(c)`.
* `int_hb_reserve_sharp_R`: the second line of `int:hb-res-sharp`:
  `R(B(c) - η; F_c) = (κ_N^res / p_N + o(1)) c^{-1/3} η`, uniformly for `0 < η ≤ H(c)`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.ModularBootstrap.Mixtures ConcreteBootstrap FixedWeightTip FixedWeightBand
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.TwoLevel
  FormalResearch.ModularBootstrap.Rigidity

/-- **`int:hb-reserve`(c)**: for all large `c`, the weak constrained threshold on
`X_τ = F_c ∪ [τ, ∞)` is `B(c)`: `B(c)` is the least `τ` for which some nonzero test `g ≥ 0` on `X_τ` has
`g_vac ≥ 0`. -/
theorem int_hb_reserve_weak (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop, IsLeast
      {τ : ℝ | ∃ g : ℝ → ℝ, TestClass C.src (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
        (∀ t ∈ hbSiteSet D (F.s c) ∪ Ici τ, 0 ≤ g t) ∧ 0 ≤ C.src.gVac (c / 12) g}
      (F.B C c) := by
  have hone : (fun _ : ℝ => (1 : ℝ)) =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3) :=
    (Asymptotics.isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)))))
  filter_upwards [int_hb_reserve_lower C D F (half_pos one_pos) (by norm_num) hone,
    hbGood_eventually C D F, eventually_gt_atTop (0 : ℝ)] with c ha hgood hc0
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hg, hM, hvac, hnn, -⟩ := hb_gstar C D F hgood
    refine ⟨g, hg, ?_, hnn, hvac.ge⟩
    by_contra hall
    push Not at hall
    have : C.src.cardyNorm (c / 12) g = 0 := by
      unfold ShiftSource.cardyNorm
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      simp [hall t ht.le]
    rw [hM] at this
    exact one_ne_zero this
  · rintro τ ⟨g, hg, hne, hnn, hvac⟩
    by_contra hlt
    push Not at hlt
    set η : ℝ := min 1 (F.B C c - τ) with hη
    have hη0 : 0 < η := lt_min one_pos (by linarith)
    have hηB : F.B C c - η ≥ τ := by
      have := min_le_right 1 (F.B C c - τ)
      linarith
    have hM : 0 < C.src.cardyNorm (c / 12) g := by
      obtain ⟨hc, hc12, -⟩ := hgood
      exact cardyNorm_pos_of_nonzero_src C (by linarith) hg hne
    have h1 := ha η hη0 (min_le_left _ _) g hg hne
      (fun z hz hzt => hnn _ (Or.inl ⟨z, ⟨hz, hzt⟩, rfl⟩))
      (fun t ht => hnn t (Or.inr (le_trans hηB ht)))
    have hκ := hbKappa_pos D
    have hpos : 0 < (1 - 1 / 2 : ℝ) * hbKappa D * c ^ (-(1 / 3 : ℝ)) * η *
        C.src.cardyNorm (c / 12) g := by
      have := Real.rpow_pos_of_pos hc0 (-(1 / 3 : ℝ))
      positivity
    unfold ShiftSource.gVac at hvac
    have := Real.pi_pos
    nlinarith

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_weak

/-- **Sharp maximal reserve** (`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`), second line of
`int:hb-res-sharp`): for `ε > 0` and `H = o(c^{1/3})`, for all large `c` and `0 < η ≤ H c` the maximal ray reserve
`R = R(B(c) - η; F_c)` of crossing measures on `F_c ∪ [B(c) - η, ∞)` exists and
`|R - (κ_N^res / p_N) c^{-1/3} η| ≤ ε c^{-1/3} η`. -/
theorem int_hb_reserve_sharp_R (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ}
    (hε0 : 0 < ε) {H : ℝ → ℝ} (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∃ R : ℝ,
      IsGreatest {r : ℝ | 0 ≤ r ∧ ∃ meas : SourceCrossingMeasure C.src (c / 12),
          meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c - η))ᶜ = 0 ∧
            ENNReal.ofReal r • sourceRayMeasure C.src (c / 12) (F.B C c - η) ≤ meas.ν} R ∧
      |R - hbKappa D / hbPN D * (c ^ (-(1 / 3 : ℝ)) * η)| ≤ ε * (c ^ (-(1 / 3 : ℝ)) * η) := by
  have hκ := hbKappa_pos D
  have hpN := hbPN_pos D
  set ε₁ : ℝ := min (1 / 2) (ε * hbPN D / hbKappa D) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁1 : ε₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε₁c : ε₁ * (hbKappa D / hbPN D) ≤ ε := by
    have h := min_le_right (1 / 2 : ℝ) (ε * hbPN D / hbKappa D)
    calc ε₁ * (hbKappa D / hbPN D) ≤ ε * hbPN D / hbKappa D * (hbKappa D / hbPN D) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = ε := by field_simp
  filter_upwards [int_hb_reserve_R_ge C D F hε₁0 hε₁1 hHo, int_hb_reserve_upper C D F hε0 hHo,
    eventually_gt_atTop (0 : ℝ)] with c hlow hup hc0 η hη hηH
  obtain ⟨-, R, hRg, -, hRlow⟩ := hlow η hη hηH
  refine ⟨R, hRg, ?_⟩
  obtain ⟨hR0, meas, hsupp, hray⟩ := hRg.1
  have hRup := hup η hη hηH R hR0 meas hsupp hray
  have hx : 0 ≤ c ^ (-(1 / 3 : ℝ)) * η := by
    have : 0 ≤ c ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hc0.le _
    positivity
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hε₁c hx]
  · nlinarith

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_sharp_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_sharp_R

end FormalResearch.ModularBootstrap.Integrality
