module

public import FormalResearch.ModularBootstrap.Integrality.HBReserveSharp

/-!
# `int:hb-reserve`: the test side of the sharp infimum (first line of `int:hb-res-sharp`)

`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`), "test side": take a test `g ≥ 0` on `X_T` with
`I/P ≤ R + θ` from the variational formula `int:reserve-var`; the slack is small, `P/M → p_N` by `bl:norm`, and
`R ≤ (κ/p_N + o(1)) c^{-1/3} η`, so `I/M ≤ (κ + o(1)) c^{-1/3} η`.

* `int_hb_reserve_test`: the existence of a near-optimal test.
* `int_hb_reserve_sharp_inf`: the infimum of `I/M` over nonzero tests nonnegative on `X_T` is
  `(κ_N^res + o(1)) c^{-1/3} η`.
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

/-- Real-number step of the test side. -/
lemma hb_test_alg {κ pN ε εU ε₂ : ℝ} (hκ : 0 < κ) (hpN : 0 < pN) (hε : 0 < ε)
    (hεU : εU = min (1 / 2) (ε * pN / (4 * κ))) (hε₂ : ε₂ = ε / (8 * (pN + 1))) :
    (κ / pN + 2 * ε₂) * (pN + εU) ≤ κ + ε := by
  have hεU0 : 0 < εU := by rw [hεU]; exact lt_min (by norm_num) (by positivity)
  have h1 : εU ≤ 1 / 2 := hεU ▸ min_le_left _ _
  have h2 : εU ≤ ε * pN / (4 * κ) := hεU ▸ min_le_right _ _
  have h3 : κ * εU / pN ≤ ε / 4 := by
    rw [div_le_iff₀ hpN]
    have := (le_div_iff₀ (by positivity : 0 < 4 * κ)).1 h2
    nlinarith
  have h4 : 2 * ε₂ * pN ≤ ε / 4 := by
    rw [hε₂]
    have : 2 * (ε / (8 * (pN + 1))) * pN = ε / 4 * (pN / (pN + 1)) := by field_simp; ring
    rw [this]
    have : pN / (pN + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have h5 : 2 * ε₂ * εU ≤ ε / 8 := by
    have : ε₂ ≤ ε / 8 := by
      rw [hε₂, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have : 0 ≤ ε₂ := by rw [hε₂]; positivity
    nlinarith
  calc (κ / pN + 2 * ε₂) * (pN + εU) = κ + κ * εU / pN + 2 * ε₂ * pN + 2 * ε₂ * εU := by
        field_simp; ring
    _ ≤ κ + ε := by linarith

/-- **Near-optimal test** (`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`), test side of
`int:hb-res-sharp`): for `ε > 0`, all large `c` and `0 < η ≤ H c`, there is a nonzero test nonnegative at the
prescribed sites and on `[B(c) - η, ∞)` with `∫_0^∞ g V ≤ (κ_N^res + ε) c^{-1/3} η M[g]`. -/
theorem int_hb_reserve_test (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ}
    (hε0 : 0 < ε) {H : ℝ → ℝ} (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∃ g : ℝ → ℝ, TestClass C.src (c / 12) g ∧
      (∃ t ≥ 0, g t ≠ 0) ∧ (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) ∧
      (∀ t, F.B C c - η ≤ t → 0 ≤ g t) ∧
      (∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t) ≤
        (hbKappa D + ε) * (c ^ (-(1 / 3 : ℝ)) * η) * C.src.cardyNorm (c / 12) g := by
  have hκ := hbKappa_pos D
  have hpN := hbPN_pos D
  set εU : ℝ := min (1 / 2) (ε * hbPN D / (4 * hbKappa D)) with hεU
  have hεU0 : 0 < εU := lt_min (by norm_num) (by positivity)
  have hεU1 : εU < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set ε₂ : ℝ := ε / (8 * (hbPN D + 1)) with hε₂
  have hε₂0 : 0 < ε₂ := by positivity
  have halg := hb_test_alg hκ hpN hε0 hεU hε₂
  obtain ⟨s₀, hs₀, hev⟩ := hb_uniform_core C D F hHo hεU0 hεU1
  set Λ : ℝ := hbKappa D / hbPN D + 2 * ε₂ with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hone : (1 / 2 : ℝ) < 1 := by norm_num
  filter_upwards [hev, int_hb_reserve_R_ge C D F (half_pos one_pos) hone hHo,
    int_hb_reserve_upper C D F hε₂0 hHo, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (12 * C.a₀),
    (tendsto_neg_third_mul_H hHo).eventually (ge_mem_nhds (show 0 < s₀ / Λ by positivity))]
    with c hcore hRge hup hc0 hc12 hsmall η hη hηH
  obtain ⟨hTpos, R, hRg, hRinf, -⟩ := hRge η hη hηH
  have hAt : C.F.At (c / 12) := C.at_ (by linarith)
  obtain ⟨hR0, meas, hsupp, hray⟩ := hRg.1
  have hRup := hup η hη hηH R hR0 meas hsupp hray
  set x : ℝ := c ^ (-(1 / 3 : ℝ)) * η with hx
  have hx0 : 0 < x := mul_pos (Real.rpow_pos_of_pos hc0 _) hη
  set θ : ℝ := ε₂ * x with hθ
  have hθ0 : 0 < θ := by positivity
  have hRθ : R + θ ≤ Λ * x := by rw [hθ, hΛ]; nlinarith
  have hlt : ENNReal.ofReal R < ENNReal.ofReal (R + θ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  rw [hRinf] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨g, hg, hnn, hpos, hlt⟩ := hlt
  rw [src_ray_lintegral C hAt hTpos hg (fun t ht => hnn t (Or.inr ht))] at hpos hlt
  have h2π : 0 < 2 * Real.pi := by positivity
  have hP : 0 < ∫ t in Ioi (F.B C c - η), g t * C.src.cardyV (c / 12) t :=
    (mul_pos_iff_of_pos_left h2π).1 (ENNReal.ofReal_pos.1 hpos)
  have hvac : -C.src.gVac (c / 12) g = 2 * Real.pi * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t := by
    unfold ShiftSource.gVac; ring
  rw [hvac, ← ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by linarith)] at hlt
  set I := ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t with hI
  set P := ∫ t in Ioi (F.B C c - η), g t * C.src.cardyV (c / 12) t with hPdef
  set M := C.src.cardyNorm (c / 12) g with hMdef
  have hPM : P ≤ M := ray_integral_le_cardyNorm C hAt hTpos hg (fun t ht => hnn t (Or.inr ht))
  have hM : 0 < M := hP.trans_le hPM
  have hIP : I < (R + θ) * P := by
    rw [div_lt_iff₀ (by positivity)] at hlt
    nlinarith
  have hsites : ∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z) := fun z hz hzt =>
    hnn _ (Or.inl ⟨z, ⟨hz, hzt⟩, rfl⟩)
  have hge : ∀ t, F.B C c - η ≤ t → 0 ≤ g t := fun t ht => hnn t (Or.inr ht)
  refine ⟨g, hg, ?_, hsites, hge, ?_⟩
  · by_contra hall
    push Not at hall
    have : P = 0 := by
      rw [hPdef]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      simp [hall t (le_of_lt (lt_trans hTpos ht))]
    linarith
  · -- slack bound
    have hxH : x ≤ c ^ (-(1 / 3 : ℝ)) * H c := mul_le_mul_of_nonneg_left hηH (Real.rpow_nonneg hc0.le _)
    have hxs : Λ * x ≤ s₀ := by
      have := (le_div_iff₀ hΛ0).1 (hxH.trans hsmall)
      linarith
    have hI0 : I ≤ s₀ * M := by
      calc I ≤ (R + θ) * P := hIP.le
        _ ≤ (Λ * x) * M := mul_le_mul hRθ hPM hP.le (by positivity)
        _ ≤ s₀ * M := mul_le_mul_of_nonneg_right hxs hM.le
    obtain ⟨-, hPM'⟩ := hcore η hη hηH g hg hM hsites hge hI0
    have hPle : P ≤ (hbPN D + εU) * M := by
      have h := (abs_le.1 hPM').2
      have : M⁻¹ * P ≤ hbPN D + εU := by linarith
      rw [inv_mul_le_iff₀ hM] at this
      linarith
    calc I ≤ (R + θ) * P := hIP.le
      _ ≤ (Λ * x) * ((hbPN D + εU) * M) := mul_le_mul hRθ hPle hP.le (by positivity)
      _ = (Λ * (hbPN D + εU)) * x * M := by ring
      _ ≤ (hbKappa D + ε) * x * M := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hx0.le) hM.le
          rw [hΛ]
          have := halg
          linarith

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_test

/-- **Sharp infimum** (`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`), first line of `int:hb-res-sharp`):
for `ε > 0`, all large `c` and `0 < η ≤ H c`, the infimum of `∫_0^∞ g V / M[g]` over nonzero tests nonnegative at
the prescribed sites and on `[B(c) - η, ∞)` exists and lies within `ε c^{-1/3} η` of `κ_N^res c^{-1/3} η`. -/
theorem int_hb_reserve_sharp_inf (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ}
    (hε0 : 0 < ε) {H : ℝ → ℝ} (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∃ m : ℝ,
      IsGLB {s : ℝ | ∃ g : ℝ → ℝ, TestClass C.src (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
        (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) ∧ (∀ t, F.B C c - η ≤ t → 0 ≤ g t) ∧
        s = (C.src.cardyNorm (c / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t} m ∧
      |m - hbKappa D * (c ^ (-(1 / 3 : ℝ)) * η)| ≤ ε * (c ^ (-(1 / 3 : ℝ)) * η) := by
  have hκ := hbKappa_pos D
  set ε₁ : ℝ := min (1 / 2) (ε / hbKappa D) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁1 : ε₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε₁c : ε₁ * hbKappa D ≤ ε := by
    calc ε₁ * hbKappa D ≤ ε / hbKappa D * hbKappa D :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hκ.le
      _ = ε := by field_simp
  filter_upwards [int_hb_reserve_lower C D F hε₁0 hε₁1 hHo, int_hb_reserve_test C D F hε0 hHo,
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (12 * C.a₀)] with c ha htest hc0 hc12 η hη hηH
  set x : ℝ := c ^ (-(1 / 3 : ℝ)) * η with hx
  have hx0 : 0 < x := mul_pos (Real.rpow_pos_of_pos hc0 _) hη
  set S : Set ℝ := {s : ℝ | ∃ g : ℝ → ℝ, TestClass C.src (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
        (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) ∧ (∀ t, F.B C c - η ≤ t → 0 ≤ g t) ∧
        s = (C.src.cardyNorm (c / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t}
    with hS
  have hlow : ∀ s ∈ S, (1 - ε₁) * hbKappa D * x ≤ s := by
    rintro s ⟨g, hg, hne, hsites, hge, rfl⟩
    have hM : 0 < C.src.cardyNorm (c / 12) g := cardyNorm_pos_of_nonzero_src C (by linarith) hg hne
    have h := ha η hη hηH g hg hne hsites hge
    rw [le_inv_mul_iff₀ hM]
    calc C.src.cardyNorm (c / 12) g * ((1 - ε₁) * hbKappa D * x)
        = (1 - ε₁) * hbKappa D * c ^ (-(1 / 3 : ℝ)) * η * C.src.cardyNorm (c / 12) g := by
          rw [hx]; ring
      _ ≤ _ := h
  obtain ⟨g₀, hg₀, hne₀, hsites₀, hge₀, hI₀⟩ := htest η hη hηH
  have hM₀ : 0 < C.src.cardyNorm (c / 12) g₀ := cardyNorm_pos_of_nonzero_src C (by linarith) hg₀ hne₀
  set s₀ : ℝ := (C.src.cardyNorm (c / 12) g₀)⁻¹ * ∫ t in Ioi (0 : ℝ), g₀ t * C.src.cardyV (c / 12) t
    with hs₀
  have hs₀S : s₀ ∈ S := ⟨g₀, hg₀, hne₀, hsites₀, hge₀, rfl⟩
  have hs₀le : s₀ ≤ (hbKappa D + ε) * x := by
    rw [hs₀, inv_mul_le_iff₀ hM₀]
    calc _ ≤ (hbKappa D + ε) * x * C.src.cardyNorm (c / 12) g₀ := by rw [hx]; exact hI₀
      _ = _ := by ring
  have hbdd : BddBelow S := ⟨(1 - ε₁) * hbKappa D * x, hlow⟩
  have hglb : IsGLB S (sInf S) := isGLB_csInf ⟨s₀, hs₀S⟩ hbdd
  refine ⟨sInf S, hglb, ?_⟩
  have h1 : (1 - ε₁) * hbKappa D * x ≤ sInf S := hglb.2 hlow
  have h2 : sInf S ≤ s₀ := hglb.1 hs₀S
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hε₁c hx0.le]
  · nlinarith

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_sharp_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_sharp_inf

end FormalResearch.ModularBootstrap.Integrality
