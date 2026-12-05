module

public import FormalResearch.ModularBootstrap.Spin.SpinZL4EdgeTransport
public import FormalResearch.ModularBootstrap.Spin.SpinZL6CircleGen

/-!
# SPIN-Z Part L (L7e): the transported edge integral and `σ(κ') ≥ c_box`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Theorem L.4 (`spinnotes:L4`),
case (b), items (i)-(iii) (lines ~527-615): for `κ' ∈ [0.24, κ_*]` the effective linear coefficient
`12 C₁^eff(κ', Δ') = 12 C₁^orig + (2/π)∫ S̃_eff/v² + (2/π)∫ Ẽ_eff` is at most its value at `κ_*`
(plain slope `> 0.9 coth/b_t` against the edge loss `< 0.9`), hence `≤ -c_box`.

`SpinZL4BoxSlope.effLinearCoeff_le_of_cert` states this for abstract functionals `Sl`, `Ed` with the
slit and edge endpoint links as hypotheses.  Here the links are made concrete for the circle bound:

* `transEh F Δ κ' Eh`: the edge integrand at `κ'`, `Eh + 2 W C_Δ (u_*(s) - u_{κ'}(s))`
  (the transported majorant of `isEdgeMaj_transport`), measurable when `Eh` is;
* `box_sigma_transport`: with the endpoint certificate
  `12 C₁^orig(κ_*, Δ) + (2/π)∫ Eh + (2/π)∫ Sm/v² ≤ -c_box` (the form `k2_*`, `k3_cover` give), the
  loss constant `Y/8 ≤ 9/10` (`(2/π)∫ C_Δ W tanh(π u_0) ≤ Y`), one gets `σ = -12 C₁^eff ≥ c_box`
  for `circleSigma (b_t(κ', Δ)) Δ Sm (transEh ..)`, from `plain_gain_integrated` (item (i)) and the
  pointwise `edgeShift_le` (item (iii)); the slit majorant `Sm` is unchanged (item (ii),
  `isSlitMajCauchy_mono`);
* `transEh_L1_le`, `transEh_cap`: the `L¹` norm and the pointwise growth of the transported
  integrand (uniform, from `G(κ_*) - G(κ') ≤ 22`).

Class: proved.  Named inputs are arguments: the unit-disc Wiener bound `‖P(q)‖ ≤ W`, the
certificate, the loss constant `Y`.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ### Section 1: measurability and the size of `G(κ_*) - G(κ')` -/

lemma measurable_edgeU0 : Measurable edgeU0 := by
  unfold edgeU0
  have : Measurable fun s : ℝ => √2 * s / √(1 - s ^ 2) := by fun_prop
  exact (Real.continuous_arsinh.measurable.comp this).div_const _

lemma measurable_edgeU (A : ℝ) : Measurable (edgeU A) := by
  unfold edgeU
  have h : Measurable fun s : ℝ => √((1 + A) / 2) * Real.sinh (π * edgeU0 s) :=
    measurable_const.mul (Real.continuous_sinh.measurable.comp (measurable_const.mul measurable_edgeU0))
  exact (Real.continuous_arsinh.measurable.comp h).div_const _

lemma kappaStar_le_one : kappaStar ≤ 1 := by
  have hpi : π * xiStar = Real.arsinh 1 := by unfold xiStar; field_simp
  have h1 : Real.arsinh 1 ≤ π / 2 := by
    have := (Real.self_le_sinh_iff (x := π / 2)).2 (by positivity)
    have h3 := Real.pi_gt_three
    have h4 : (1 : ℝ) ≤ Real.sinh (π / 2) := by linarith
    calc Real.arsinh 1 ≤ Real.arsinh (Real.sinh (π / 2)) := Real.arsinh_le_arsinh.2 h4
      _ = π / 2 := Real.arsinh_sinh _
  have h2 : xiStar ≤ 1 / 2 := by
    have := Real.pi_pos
    rw [← hpi] at h1
    nlinarith
  have h3 : 0 ≤ xiStar := xiStar_pos.le
  unfold kappaStar
  nlinarith

/-- `coth x ≤ 1 + 1/x` for `x > 0`. -/
lemma coth_le_one_add_inv {x : ℝ} (hx : 0 < x) :
    Real.cosh x / Real.sinh x ≤ 1 + 1 / x := by
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
  rw [div_le_iff₀ hs]
  have h1 : x ≤ Real.sinh x := Real.self_le_sinh_iff.2 hx.le
  have h2 : Real.cosh x = Real.sinh x + Real.exp (-x) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : Real.exp (-x) * x ≤ x := by nlinarith
  have : (1 + 1 / x) * Real.sinh x = Real.sinh x + Real.sinh x / x := by ring
  rw [this, h2]
  have h5 : Real.exp (-x) ≤ Real.sinh x / x := by
    rw [le_div_iff₀ hx]; linarith
  linarith

lemma boxWeight_le_22 {κ Δ : ℝ} (hκ : kLo ≤ κ) (hΔ : Δ ≤ 0.072) : boxWeight κ Δ ≤ 22 := by
  have hb := boxBtOf_gt_three_twentieths hκ hΔ
  unfold boxWeight
  have hx : 0 < π * btOf κ Δ := by have := Real.pi_pos; positivity
  have h1 := coth_le_one_add_inv hx
  have hpi := Real.pi_gt_three
  have h2 : 1 / (π * btOf κ Δ) ≤ 1 / (3 * (3 / 20)) := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have h3 : Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ) ≤ 1 + 1 / (3 * (3 / 20)) := by linarith
  rw [div_le_iff₀ (by linarith)]
  have h4 : 1 + 1 / (3 * (3 / 20) : ℝ) ≤ 22 * (3 / 20) := by norm_num
  nlinarith

lemma boxWeightInt_diff_le {Δ : ℝ} (hΔ : Δ ≤ 0.072) {k1 k2 : ℝ}
    (hk1 : k1 ∈ Icc kLo kappaStar) (hk2 : k2 ∈ Icc kLo kappaStar) (h12 : k1 ≤ k2) :
    boxWeightInt Δ k2 - boxWeightInt Δ k1 ≤ 22 := by
  have hmono : MonotoneOn (fun k => 22 * k - boxWeightInt Δ k) (Icc kLo kappaStar) := by
    refine monotoneOn_of_hasDerivAt_nonneg (f' := fun k => 22 - boxWeight k Δ) ?_ ?_
    · intro k hk
      have hk' : kLo ≤ k := hk.1
      have h1 := hasDerivAt_boxWeightInt (Δ := Δ) (κ := k) hΔ (by unfold kLo at hk'; linarith)
      exact (((hasDerivAt_id k).const_mul (22 : ℝ)).sub h1).congr_deriv (by simp)
    · intro k hk
      have := boxWeight_le_22 hk.1 hΔ
      linarith
  have h := hmono hk1 hk2 h12
  dsimp only at h
  have h1 := kappaStar_le_one
  have h2 : kLo = 24 / 100 := rfl
  have h3 := hk1.1
  have h4 := hk2.2
  nlinarith

/-! ### Section 2: the transported edge integrand -/

/-- `W` on `(0,1)` and `0` elsewhere. -/
noncomputable def edgeWi (F : Fam) (s : ℝ) : ℝ := if s ∈ Ioo (0 : ℝ) 1 then F.edgeW s else 0

/-- The edge integrand at `κ'` obtained from the one at `κ_*` (`Eh`) by the transport of
`isEdgeMaj_transport`: `Eh + 2 W C_Δ (u_*(s) - u_{κ'}(s))` on `(0,1)`, `0` elsewhere. -/
noncomputable def transEh (F : Fam) (Δ κ' : ℝ) (Eh : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ∈ Ioo (0 : ℝ) 1 then
    Eh s + 2 * edgeWi F s * lEdgeC Δ * (edgeU (AOf kappaStar Δ) s - edgeU (AOf κ' Δ) s)
  else 0

/-- The increment `X(s) = 2 W C_Δ (u_*(s) - u_{κ'}(s))`. -/
noncomputable def transX (F : Fam) (Δ κ' : ℝ) (s : ℝ) : ℝ :=
  2 * edgeWi F s * lEdgeC Δ * (edgeU (AOf kappaStar Δ) s - edgeU (AOf κ' Δ) s)

lemma edgeWi_of_mem (F : Fam) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : edgeWi F s = F.edgeW s := by
  simp [edgeWi, hs]

lemma transEh_of_mem (F : Fam) (Δ κ' : ℝ) (Eh : ℝ → ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    transEh F Δ κ' Eh s = Eh s + transX F Δ κ' s := by
  simp [transEh, transX, hs]

lemma measurable_transX {F : Fam} (hWm : Measurable (edgeWi F)) (Δ κ' : ℝ) :
    Measurable (transX F Δ κ') := by
  unfold transX
  exact ((measurable_const.mul hWm).mul_const _).mul
    ((measurable_edgeU _).sub (measurable_edgeU _))

lemma measurable_transEh {F : Fam} (hWm : Measurable (edgeWi F)) (Δ κ' : ℝ) {Eh : ℝ → ℝ}
    (hEh : Measurable Eh) : Measurable (transEh F Δ κ' Eh) := by
  unfold transEh
  exact Measurable.ite measurableSet_Ioo
    (hEh.add (measurable_transX hWm Δ κ')) measurable_const

lemma lEdgeC_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < lEdgeC Δ := by
  unfold lEdgeC
  have : 0 < 4 / (3 * √Δ) := by positivity
  linarith

/-- The pointwise bound of the increment: on `(0,1)`,
`0 ≤ X(s) ≤ (G(κ_*) - G(κ'))/8 · C_Δ W tanh(π u_0(s))` and `X(s) ≤ (11/4) C_Δ W`. -/
lemma transX_bounds {F : Fam} {Δ κ' : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072)
    (hκ' : κ' ∈ Icc kLo kappaStar) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hW : 0 ≤ F.edgeW s) :
    0 ≤ transX F Δ κ' s ∧
      transX F Δ κ' s ≤ (boxWeightInt Δ kappaStar - boxWeightInt Δ κ') / 8 *
        (lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)) ∧
      transX F Δ κ' s ≤ 11 / 4 * (lEdgeC Δ * F.edgeW s) := by
  obtain ⟨h0, h1⟩ := edgeShift_le hΔ.le hΔ1 hκ' hs.1.le
  have hC := lEdgeC_pos hΔ
  have hGd := boxWeightInt_diff_le hΔ1 hκ' ⟨hκ'.1.trans hκ'.2, le_rfl⟩ hκ'.2
  have htanh : Real.tanh (π * edgeU0 s) ≤ 1 := (Real.tanh_lt_one _).le
  have htanh0 := tanh_pi_edgeU0_nonneg hs.1.le
  have hG0 : 0 ≤ boxWeightInt Δ kappaStar - boxWeightInt Δ κ' :=
    sub_nonneg.2 (boxWeightInt_monotoneOn hΔ1 hκ' ⟨hκ'.1.trans hκ'.2, le_rfl⟩ hκ'.2)
  have hX : transX F Δ κ' s = 2 * F.edgeW s * lEdgeC Δ *
      (edgeU (AOf kappaStar Δ) s - edgeU (AOf κ' Δ) s) := by
    simp [transX, edgeWi, hs]
  have hWC : 0 ≤ F.edgeW s * lEdgeC Δ := mul_nonneg hW hC.le
  refine ⟨?_, ?_, ?_⟩
  · rw [hX]; positivity
  · rw [hX]
    have h2 : 2 * F.edgeW s * lEdgeC Δ * (edgeU (AOf kappaStar Δ) s - edgeU (AOf κ' Δ) s) ≤
        2 * F.edgeW s * lEdgeC Δ * (1 / 16 * Real.tanh (π * edgeU0 s) *
          (boxWeightInt Δ kappaStar - boxWeightInt Δ κ')) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans (le_of_eq ?_)
    ring
  · rw [hX]
    have h3 : edgeU (AOf kappaStar Δ) s - edgeU (AOf κ' Δ) s ≤ 11 / 8 := by
      have : 1 / 16 * Real.tanh (π * edgeU0 s) * (boxWeightInt Δ kappaStar - boxWeightInt Δ κ') ≤
          1 / 16 * 1 * 22 := by
        have h5 : Real.tanh (π * edgeU0 s) * (boxWeightInt Δ kappaStar - boxWeightInt Δ κ') ≤ 1 * 22 :=
          mul_le_mul htanh hGd hG0 zero_le_one
        linarith
      linarith
    calc 2 * F.edgeW s * lEdgeC Δ * (edgeU (AOf kappaStar Δ) s - edgeU (AOf κ' Δ) s)
        ≤ 2 * F.edgeW s * lEdgeC Δ * (11 / 8) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 11 / 4 * (lEdgeC Δ * F.edgeW s) := by ring

/-! ### Section 3: the σ transport -/

lemma integral_Ioo_eq_interval (f : ℝ → ℝ) :
    ∫ s in Ioo (0 : ℝ) 1, f s = ∫ s in (0 : ℝ)..1, f s := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

lemma lEdgeC_W_tanh_nonneg {F : Fam} {Δ : ℝ} (hΔ : 0 < Δ)
    (hW : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ F.edgeW s) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 ≤ lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s) :=
  mul_nonneg (mul_nonneg (lEdgeC_pos hΔ).le (hW s hs)) (tanh_pi_edgeU0_nonneg hs.1.le)

/-- `X` is integrable on `(0,1)` and `∫_{(0,1)} X ≤ (G(κ_*) - G(κ'))/8 · ∫ C W tanh`. -/
lemma transX_integral_le {F : Fam} {Δ κ' : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072)
    (hκ' : κ' ∈ Icc kLo kappaStar) (hWm : Measurable (edgeWi F))
    (hW : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ F.edgeW s)
    (hWint : IntervalIntegrable (fun s => lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)) volume 0 1) :
    IntegrableOn (transX F Δ κ') (Ioo 0 1) ∧
      ∫ s in Ioo (0 : ℝ) 1, transX F Δ κ' s ≤
        (boxWeightInt Δ kappaStar - boxWeightInt Δ κ') / 8 *
          ∫ s in (0 : ℝ)..1, lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s) := by
  set G := boxWeightInt Δ kappaStar - boxWeightInt Δ κ' with hG
  have hWI : IntegrableOn (fun s => lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)) (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hWint)
  have hgi : IntegrableOn (fun s => G / 8 * (lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)))
      (Ioo 0 1) := hWI.const_mul _
  have hbd : ∀ s ∈ Ioo (0 : ℝ) 1, transX F Δ κ' s ≤
      G / 8 * (lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)) := fun s hs =>
    (transX_bounds hΔ hΔ1 hκ' hs (hW s hs)).2.1
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' hgi (measurable_transX hWm Δ κ').aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => ?_)
    have := transX_bounds hΔ hΔ1 hκ' hs (hW s hs)
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2.1
  · have hI : IntegrableOn (transX F Δ κ') (Ioo 0 1) := by
      refine Integrable.mono' hgi (measurable_transX hWm Δ κ').aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => ?_)
      have := transX_bounds hΔ hΔ1 hκ' hs (hW s hs)
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]
      exact this.2.1
    calc ∫ s in Ioo (0 : ℝ) 1, transX F Δ κ' s
        ≤ ∫ s in Ioo (0 : ℝ) 1, G / 8 * (lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)) :=
          setIntegral_mono_on hI hgi measurableSet_Ioo hbd
      _ = G / 8 * ∫ s in (0 : ℝ)..1, lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s) := by
          rw [integral_const_mul, integral_Ioo_eq_interval]

/-- **`σ(κ') ≥ c_box`** (`spinnotes:L4`(b), items (i)-(iii)): from the endpoint certificate at `κ_*`
and the edge loss `Y/8 ≤ 9/10` one gets, for `κ' ∈ [0.24, κ_*]`, `0 < Δ ≤ 0.072`,
`c_box ≤ circleSigma (b_t(κ', Δ)) Δ Sm (transEh F Δ κ' Eh)`, together with the measurability and
integrability of the transported integrand `transEh`.  The slit side is `Sm` unchanged
(`isSlitMajCauchy_mono`).  Inputs: `hP`-independent; `hY` is the paper's `(2/π)∫ C_Δ W tanh(π u_0) ≤ Y`. -/
theorem box_sigma_transport {F : Fam} {Δ κ' cbox Y : ℝ} {Eh Sm : ℝ → ℝ}
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (hκ' : κ' ∈ Icc kLo kappaStar)
    (hWm : Measurable (edgeWi F)) (hW : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ F.edgeW s)
    (hEhm : Measurable Eh) (hEhi : IntegrableOn Eh (Ioo 0 1))
    (hWint : IntervalIntegrable (fun s => lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)) volume 0 1)
    (hY : 2 / π * ∫ s in (0 : ℝ)..1, lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s) ≤ Y)
    (hlam : Y / 8 ≤ 9 / 10)
    (hcert : szF12 kappaStar Δ + 2 / π * (∫ s in Ioo (0 : ℝ) 1, Eh s) +
      2 / π * (∫ v in Ioo (0 : ℝ) 1, Sm v / v ^ 2) ≤ -cbox) :
    Measurable (transEh F Δ κ' Eh) ∧ IntegrableOn (transEh F Δ κ' Eh) (Ioo 0 1) ∧
      cbox ≤ circleSigma (btOf κ' Δ) Δ Sm (transEh F Δ κ' Eh) := by
  obtain ⟨hXi, hXle⟩ := transX_integral_le hΔ hΔ1 hκ' hWm hW hWint
  have hmeas := measurable_transEh hWm Δ κ' hEhm
  have hTi : IntegrableOn (transEh F Δ κ' Eh) (Ioo 0 1) := by
    refine (hEhi.add hXi).congr_fun (fun s hs => ?_) measurableSet_Ioo
    simp only [Pi.add_apply]
    rw [transEh_of_mem F Δ κ' Eh hs]
  refine ⟨hmeas, hTi, ?_⟩
  have hint : ∫ s in Ioo (0 : ℝ) 1, transEh F Δ κ' Eh s =
      (∫ s in Ioo (0 : ℝ) 1, Eh s) + ∫ s in Ioo (0 : ℝ) 1, transX F Δ κ' s := by
    rw [← integral_add hEhi hXi]
    exact setIntegral_congr_fun measurableSet_Ioo (fun s hs => transEh_of_mem F Δ κ' Eh hs)
  have hk2 : kappaStar ∈ Icc kLo kappaStar := ⟨hκ'.1.trans hκ'.2, le_rfl⟩
  have hplain := plain_gain_integrated hΔ.le hΔ1 hκ' hk2 hκ'.2
  have hG0 : 0 ≤ boxWeightInt Δ kappaStar - boxWeightInt Δ κ' :=
    sub_nonneg.2 (boxWeightInt_monotoneOn hΔ1 hκ' hk2 hκ'.2)
  set G := boxWeightInt Δ kappaStar - boxWeightInt Δ κ' with hG
  have hpi : 0 < 2 / π := by positivity
  have hloss : 2 / π * ∫ s in Ioo (0 : ℝ) 1, transX F Δ κ' s ≤ Y / 8 * G := by
    have h1 := mul_le_mul_of_nonneg_left hXle hpi.le
    have h2 : 2 / π * (G / 8 * ∫ s in (0 : ℝ)..1, lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)) =
        G / 8 * (2 / π * ∫ s in (0 : ℝ)..1, lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)) := by
      ring
    have h3 : G / 8 * (2 / π * ∫ s in (0 : ℝ)..1, lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)) ≤
        G / 8 * Y := mul_le_mul_of_nonneg_left hY (by positivity)
    linarith
  unfold circleSigma
  rw [hint]
  have e1 : szF12 κ' Δ = 12 * szC1 (btOf κ' Δ) Δ := rfl
  have hplain' : 9 / 10 * G ≤ szF12 kappaStar Δ - szF12 κ' Δ := hplain
  rw [← e1]
  have hkey : (Y / 8) * G ≤ 9 / 10 * G := mul_le_mul_of_nonneg_right hlam hG0
  have hmul : 2 / π * ((∫ s in Ioo (0 : ℝ) 1, Eh s) + ∫ s in Ioo (0 : ℝ) 1, transX F Δ κ' s) =
      2 / π * (∫ s in Ioo (0 : ℝ) 1, Eh s) + 2 / π * ∫ s in Ioo (0 : ℝ) 1, transX F Δ κ' s := by
    ring
  rw [mul_add, hmul]
  nlinarith [hloss, hkey, hplain', hcert]


/-- **The `L¹` norm of the transported integrand** is at most `‖Eh‖₁ + 10π`. -/
theorem transEh_L1_le {F : Fam} {Δ κ' Y : ℝ} {Eh : ℝ → ℝ}
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (hκ' : κ' ∈ Icc kLo kappaStar)
    (hWm : Measurable (edgeWi F)) (hW : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ F.edgeW s)
    (hEhi : IntegrableOn Eh (Ioo 0 1))
    (hWint : IntervalIntegrable (fun s => lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)) volume 0 1)
    (hY : 2 / π * ∫ s in (0 : ℝ)..1, lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s) ≤ Y)
    (hlam : Y / 8 ≤ 9 / 10) :
    ∫ s in Ioo (0 : ℝ) 1, |transEh F Δ κ' Eh s| ≤ (∫ s in Ioo (0 : ℝ) 1, |Eh s|) + 10 * π := by
  obtain ⟨hXi, hXle⟩ := transX_integral_le hΔ hΔ1 hκ' hWm hW hWint
  have hTi : IntegrableOn (transEh F Δ κ' Eh) (Ioo 0 1) := by
    refine (hEhi.add hXi).congr_fun (fun s hs => ?_) measurableSet_Ioo
    simp only [Pi.add_apply]
    rw [transEh_of_mem F Δ κ' Eh hs]
  have hpt : ∀ s ∈ Ioo (0 : ℝ) 1, |transEh F Δ κ' Eh s| ≤ |Eh s| + transX F Δ κ' s := by
    intro s hs
    rw [transEh_of_mem F Δ κ' Eh hs]
    have := (transX_bounds hΔ hΔ1 hκ' hs (hW s hs)).1
    calc |Eh s + transX F Δ κ' s| ≤ |Eh s| + |transX F Δ κ' s| := abs_add_le _ _
      _ = |Eh s| + transX F Δ κ' s := by rw [abs_of_nonneg this]
  have h1 := setIntegral_mono_on hTi.abs (hEhi.abs.add hXi) measurableSet_Ioo hpt
  simp only [Pi.add_apply] at h1
  rw [integral_add hEhi.abs hXi] at h1
  have hG := boxWeightInt_diff_le hΔ1 hκ' ⟨hκ'.1.trans hκ'.2, le_rfl⟩ hκ'.2
  have hG0 : 0 ≤ boxWeightInt Δ kappaStar - boxWeightInt Δ κ' :=
    sub_nonneg.2 (boxWeightInt_monotoneOn hΔ1 hκ' ⟨hκ'.1.trans hκ'.2, le_rfl⟩ hκ'.2)
  set I : ℝ := ∫ s in (0 : ℝ)..1, lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s) with hI
  have hpi := Real.pi_pos
  have hY7 : Y ≤ 36 / 5 := by linarith
  have hI0 : 0 ≤ I := by
    rw [hI, ← integral_Ioo_eq_interval]
    exact setIntegral_nonneg measurableSet_Ioo (fun s hs => lEdgeC_W_tanh_nonneg hΔ hW hs)
  have hI' : I ≤ π / 2 * Y := by
    have : I = π / 2 * (2 / π * I) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hY (by positivity)
  set G := boxWeightInt Δ kappaStar - boxWeightInt Δ κ' with hGdef
  have hGI : G / 8 * I ≤ 22 / 8 * (π / 2 * (36 / 5)) := by
    have h2 : I ≤ π / 2 * (36 / 5) := hI'.trans (mul_le_mul_of_nonneg_left hY7 (by positivity))
    exact mul_le_mul (by linarith) h2 hI0 (by norm_num)
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.box_sigma_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.box_sigma_transport

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.transEh_L1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.transEh_L1_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.boxWeightInt_diff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.boxWeightInt_diff_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
