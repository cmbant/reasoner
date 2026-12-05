module

public import FormalResearch.ModularBootstrap.Spin.SpinZL4BoxK42

/-!
# SPIN-Z Part L (L7h): the `K.4`(3) boxes, `0.0038 ≤ Δ' ≤ 0.072`, tip bound at `κ' ∈ [0.24, κ_*]`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Theorem L.4 (`spinnotes:L4`), case
(b) with the polynomial box symbols `σ φ₃(ζ) p_r(τ(ζ))` of `spinnotes:K4`(3) (a finite cover of
`[0.0038, 0.072]`, `SpinZEnclosures.k3_cover`, through the clamped witnesses `k3_cover_clamped`).

* `k43_witness_of_data`: the `BoxWitness` bundle for one box from the clamped data.  The uniform
  constants are explicit in `Wm = ∑_{r ≤ K} ∑_{k ≤ d} |coef_{r,k}|`: `|g_r(-iv)| ≤ σ|φ₃| Wm`,
  `|φ₃(-iv)| ≤ (v/0.15)³` give the near-tip cap `Sm ≤ 297 Wm v²`, `∫ Sm/v² ≤ 149 Wm`, the linear
  cap `Sm ≤ Wm` (`spinnotes:L4` (b)(ii): "`S_slit ≤ sup|Q| = O(v³)` ... bounded globally by the
  bounded polynomial coefficients"); the edge loss `Y = 0.38 (4·0.925 + (4/3)·9.25)` with the
  paper's common bounds `W_abs ≤ 0.925`, `W_abs/√Δ ≤ 9.25`.
* `box_tip_k43`: the tip bound over the whole cover.

Class: proved from `SpinZEnclosures` (`k3_cover`; no further named input).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: size of the slit amplitude `polySlitW` -/

/-- `∑_{r<K} ∑_{k≤d} |coef_{r+1,k}|`. -/
noncomputable def polyWm (K d : ℕ) (coef : ℕ → ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range K, ∑ k ∈ Finset.range (d + 1), |coef (r + 1) k|

lemma polyWm_nonneg (K d : ℕ) (coef : ℕ → ℕ → ℝ) : 0 ≤ polyWm K d coef :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma norm_polyG_le_phi3 (d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) (r : ℕ) {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    ‖polyG d coef σ ζ r‖ ≤ |σ| * ‖phi3 ζ‖ * ∑ k ∈ Finset.range (d + 1), |coef r k| := by
  unfold polyG
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_aeval_le_sum (norm_tauC_le_one hζ)) (by positivity)

lemma polySlitW_le_phi3 (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) {Δ v : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ1 : Δ ≤ 1) :
    polySlitW K d coef isDelta Δ v ≤ polyWm K d coef * ‖phi3 (-Complex.I * (v : ℂ))‖ := by
  have hζ : 0 ≤ (-Complex.I * (v : ℂ)).re := by simp
  have hσ : |(if isDelta then Δ else 1 : ℝ)| ≤ 1 := by
    split_ifs
    · rw [abs_of_nonneg hΔ0]; exact hΔ1
    · simp
  unfold polySlitW polyWm
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  refine (norm_polyG_le_phi3 d coef _ (r + 1) hζ).trans ?_
  have h1 : 0 ≤ ‖phi3 (-Complex.I * (v : ℂ))‖ * ∑ k ∈ Finset.range (d + 1), |coef (r + 1) k| := by
    positivity
  nlinarith [mul_le_mul_of_nonneg_right hσ h1]

lemma polySlitW_le_Wm (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) {Δ v : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ1 : Δ ≤ 1) : polySlitW K d coef isDelta Δ v ≤ polyWm K d coef := by
  have hζ : 0 ≤ (-Complex.I * (v : ℂ)).re := by simp
  refine (polySlitW_le_phi3 K d coef isDelta hΔ0 hΔ1).trans ?_
  exact mul_le_of_le_one_right (polyWm_nonneg K d coef) (norm_phi3_le_one hζ)

lemma polySlitW_le_cube (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) {Δ v : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ1 : Δ ≤ 1) (hv : 0 ≤ v) :
    polySlitW K d coef isDelta Δ v ≤ polyWm K d coef * (v / (15 / 100)) ^ 3 := by
  have hζ : 0 ≤ (-Complex.I * (v : ℂ)).re := by simp
  refine (polySlitW_le_phi3 K d coef isDelta hΔ0 hΔ1).trans ?_
  have h := norm_phi3_le hζ
  have hn : ‖-Complex.I * (v : ℂ)‖ = v := by simp [Complex.norm_real, abs_of_nonneg hv]
  rw [hn] at h
  exact mul_le_mul_of_nonneg_left h (polyWm_nonneg K d coef)

/-! ### Section 2: the envelope integrability and the loss for `W ≤ 0.925`, `W/√Δ ≤ 9.25` -/

lemma measurable_tanh_pi_edgeU0 : Measurable fun s => Real.tanh (π * edgeU0 s) :=
  by
  have : (fun s => Real.tanh (π * edgeU0 s)) =
      fun s => Real.sinh (π * edgeU0 s) / Real.cosh (π * edgeU0 s) := by
    funext s; exact Real.tanh_eq_sinh_div_cosh _
  rw [this]
  exact (Real.continuous_sinh.measurable.comp (measurable_const.mul measurable_edgeU0)).div
    (Real.continuous_cosh.measurable.comp (measurable_const.mul measurable_edgeU0))

/-- `∫_0^1 C_Δ W tanh(π u_0) ≤ M ∫ tanh` when `C_Δ W ≤ M` on `(0,1)` (only `(0,1)`, `W` zeroed
measurable). -/
lemma envelope_Ioo {F : Fam} {Δ M : ℝ} (hΔ : 0 < Δ) (hWm : Measurable (edgeWi F))
    (hWb : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ F.edgeW s ∧ lEdgeC Δ * F.edgeW s ≤ M) :
    IntervalIntegrable (fun s => lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)) volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s) ≤ M * (2 - √2) := by
  have hC := lEdgeC_pos hΔ
  have hg : IntegrableOn (fun s => M * Real.tanh (π * edgeU0 s)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegrable_tanh_pi_edgeU0.const_mul M)
  have hfm : Measurable (fun s => lEdgeC Δ * edgeWi F s * Real.tanh (π * edgeU0 s)) :=
    (measurable_const.mul hWm).mul measurable_tanh_pi_edgeU0
  have hfi : IntegrableOn (fun s => lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)) (Ioo 0 1) := by
    have h1 : IntegrableOn (fun s => lEdgeC Δ * edgeWi F s * Real.tanh (π * edgeU0 s)) (Ioo 0 1) := by
      refine Integrable.mono' hg hfm.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => ?_)
      rw [edgeWi_of_mem F hs]
      obtain ⟨h0, hM⟩ := hWb s hs
      have ht := tanh_pi_edgeU0_nonneg hs.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hC.le h0) ht)]
      exact mul_le_mul_of_nonneg_right hM ht
    exact h1.congr_fun (fun s hs => by simp only [edgeWi_of_mem F hs]) measurableSet_Ioo
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hfi, ?_⟩
  rw [← integral_Ioo_eq_interval]
  calc ∫ s in Ioo (0 : ℝ) 1, lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)
      ≤ ∫ s in Ioo (0 : ℝ) 1, M * Real.tanh (π * edgeU0 s) := by
        refine setIntegral_mono_on hfi hg measurableSet_Ioo (fun s hs => ?_)
        obtain ⟨h0, hM⟩ := hWb s hs
        exact mul_le_mul_of_nonneg_right hM (tanh_pi_edgeU0_nonneg hs.1.le)
    _ = M * (2 - √2) := by
        rw [integral_const_mul, integral_Ioo_eq_interval, integral_tanh_pi_edgeU0]

/-! ### Section 3: the witness bundle of one `K.4`(3) box -/

/-- **`BoxWitness` for one `K.4`(3) box** from the clamped data of `k3_cover_clamped`
(`h ≡ 0`, `Eh = Em`): constants `E1 = 1`, `S1 = 149 Wm`, `B1 = 297 Wm`, `v₀ = 1/2`, `KS = Wm`, `CW = 1`. -/
theorem k43_witness_of_data {K d : ℕ} {coef : ℕ → ℕ → ℝ} {isDelta : Bool} {Δ cbox : ℝ}
    (hΔ0 : 38 / 10000 ≤ Δ) (hΔ1 : Δ ≤ 72 / 1000) {Em Sm : ℝ → ℝ}
    (hEm_m : Measurable Em) (hSm_m : Measurable Sm)
    (hEm : IsEdgeMaj (polyFam K d coef isDelta Δ) kappaStar Δ Em)
    (hSm : IsSlitMajCauchy (polyFam K d coef isDelta Δ) kappaStar Δ Sm)
    (hbd : ∀ s ∈ Ioo (0 : ℝ) 1, |Em s| ≤ (polyFam K d coef isDelta Δ).edgeW s ∧
      (polyFam K d coef isDelta Δ).edgeW s - gammaK ≤ Em s ∧
      edgeG (polyFam K d coef isDelta Δ) Em (fun _ => 0) s = Em s)
    (hcap : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Sm v ∧ Sm v ≤ polySlitW K d coef isDelta Δ v)
    (hIntE : IntervalIntegrable (edgeG (polyFam K d coef isDelta Δ) Em (fun _ => 0)) volume 0 1)
    (hIntS : IntervalIntegrable (fun v => Sm v / v ^ 2) volume 0 1)
    (hcert : szF12 kappaStar Δ +
      2 / π * (∫ s in (0 : ℝ)..1, edgeG (polyFam K d coef isDelta Δ) Em (fun _ => 0) s) +
      2 / π * (∫ v in (0 : ℝ)..1, Sm v / v ^ 2) ≤ -cbox)
    (hW1 : ∀ s ∈ Ioo (0 : ℝ) 1, (polyFam K d coef isDelta Δ).edgeW s ≤
      (if Δ ≤ 125 / 10000 then 925 / 1000 else 76 / 100))
    (hW2 : ∀ s ∈ Ioo (0 : ℝ) 1, (polyFam K d coef isDelta Δ).edgeW s ≤
      (if Δ ≤ 125 / 10000 then 925 / 100 else 58 / 10) * √Δ) :
    BoxWitness (polyFam K d coef isDelta Δ) Δ cbox 1 (149 * polyWm K d coef)
      (297 * polyWm K d coef) (1 / 2) (polyWm K d coef) 1 Em Em Sm := by
  set F : Fam := polyFam K d coef isDelta Δ with hF
  have hΔpos : 0 < Δ := by linarith
  have hπ := Real.pi_pos
  have hWm0 := polyWm_nonneg K d coef
  have hW925 : ∀ s ∈ Ioo (0 : ℝ) 1, F.edgeW s ≤ 925 / 1000 := fun s hs => by
    have := hW1 s hs
    split_ifs at this <;> linarith
  have hW925' : ∀ s ∈ Ioo (0 : ℝ) 1, F.edgeW s ≤ 925 / 100 * √Δ := fun s hs => by
    have := hW2 s hs
    have hs0 := Real.sqrt_nonneg Δ
    split_ifs at this <;> nlinarith
  have hWnn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ F.edgeW s := fun s hs => by
    show 0 ≤ ∑ r ∈ Finset.range K,
      ‖polyG d coef (if isDelta then Δ else 1) (-Complex.I / (s : ℂ)) (r + 1)‖
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcube : ∀ v ∈ Ioo (0 : ℝ) 1, Sm v ≤ polyWm K d coef * (v / (15 / 100)) ^ 3 := fun v hv =>
    (hcap v hv).2.trans (polySlitW_le_cube K d coef isDelta (Δ := Δ) hΔpos.le (by linarith) hv.1.le)
  have hWmeas : Measurable (edgeWi F) := measurable_polyFam_edgeW_Ioo K d coef isDelta Δ
  have hGint : IntegrableOn (edgeG F Em (fun _ => 0)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hIntE
  have hEi : IntegrableOn Em (Ioo 0 1) :=
    hGint.congr_fun (fun s hs => (hbd s hs).2.2) measurableSet_Ioo
  have hSi : IntegrableOn (fun v => Sm v / v ^ 2) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hIntS
  -- the envelope
  have hWb : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ F.edgeW s ∧
      lEdgeC Δ * F.edgeW s ≤ 4 * (925 / 1000) + 4 / 3 * (925 / 100) := by
    intro s hs
    refine ⟨hWnn s hs, ?_⟩
    have hsq : 0 < √Δ := Real.sqrt_pos.2 hΔpos
    have e : lEdgeC Δ * F.edgeW s = 4 * F.edgeW s + 4 / 3 * (F.edgeW s / √Δ) := by
      unfold lEdgeC; field_simp
    rw [e]
    have h1 := hW925 s hs
    have h2 : F.edgeW s / √Δ ≤ 925 / 100 := by
      rw [div_le_iff₀ hsq]; exact hW925' s hs
    linarith
  obtain ⟨hWint, hWI⟩ := envelope_Ioo (F := F) hΔpos hWmeas hWb
  refine ⟨hEm, fun s hs q hq => polyFam_edgeP_norm_le_edgeW K d coef isDelta Δ s hq, hWmeas,
    fun {A} hA s hs => ?_, hEm_m, hEi, fun s hs => ?_, fun s hs => ?_, ?_, hSm, hSm_m,
    fun v hv => (hcap v hv).1, hSi, ?_, ?_, fun {κ'} hbt x hx => ?_, hWint, ?_, ?_⟩
  · -- Wgrow
    have hu : 0 ≤ edgeU A s := edgeU_nonneg_of_mem_Ioo hA hs
    have := hW925 s hs
    nlinarith
  · -- Eh_dom
    have h1 := (hbd s hs).2.1
    have : (F.edgeH s).re = 0 := by simp [hF, polyFam]
    rw [this, max_eq_left h1, sub_zero]
  · -- Eh_W
    have := (hbd s hs).1
    have h2 := hWnn s hs
    linarith
  · -- Eh_L1
    have h1 : ‖∫ s in Ioo (0 : ℝ) 1, |Em s|‖ ≤ 1 * (volume.real (Ioo (0 : ℝ) 1)) :=
      norm_setIntegral_le_of_norm_le_const (by simp) (fun s hs => by
        rw [Real.norm_eq_abs, abs_abs]
        have := (hbd s hs).1
        have h3 := hW925 s hs
        linarith)
    simp only [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one,
      mul_one, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  · -- Sm_L1
    have hpt : ∀ v ∈ Ioo (0 : ℝ) 1, Sm v / v ^ 2 ≤ 297 * polyWm K d coef * v := by
      intro v hv
      have h2 := hcube v hv
      rw [div_le_iff₀ (by have := hv.1; positivity)]
      have hv0 := hv.1
      have : polyWm K d coef * (v / (15 / 100)) ^ 3 ≤
          297 * polyWm K d coef * v * v ^ 2 := by
        have e : polyWm K d coef * (v / (15 / 100)) ^ 3 =
            polyWm K d coef * v ^ 2 * v * (1 / (15 / 100) ^ 3) := by field_simp
        rw [e]
        have : (1 : ℝ) / (15 / 100) ^ 3 ≤ 297 := by norm_num
        have h4 : 0 ≤ polyWm K d coef * v ^ 2 * v := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h4]
      linarith
    have hr : IntegrableOn (fun v : ℝ => 297 * polyWm K d coef * v) (Ioo 0 1) :=
      (continuous_const.mul continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h1 := setIntegral_mono_on hSi hr measurableSet_Ioo hpt
    have e : ∫ v in Ioo (0 : ℝ) 1, 297 * polyWm K d coef * v = 297 * polyWm K d coef / 2 := by
      rw [integral_Ioo_eq_interval, intervalIntegral.integral_const_mul, integral_id]
      ring
    rw [e] at h1
    linarith
  · -- Sm_tip
    intro v hv
    have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, by linarith [hv.2]⟩
    have h0 := (hcap v hv1).1
    rw [abs_of_nonneg h0]
    have h2 := hcube v hv1
    have hv0 := hv.1
    have e : polyWm K d coef * (v / (15 / 100)) ^ 3 =
        polyWm K d coef * v ^ 2 * v * (1 / (15 / 100) ^ 3) := by field_simp
    have h4 : 0 ≤ polyWm K d coef * v ^ 2 := by positivity
    have h5 : v * (1 / (15 / 100) ^ 3) ≤ 297 := by
      have : (1 : ℝ) / (15 / 100) ^ 3 ≤ 297 := by norm_num
      nlinarith [hv.2]
    rw [e] at h2
    nlinarith [mul_le_mul_of_nonneg_left h5 h4]
  · -- Sm_lin
    have hbt0 : 0 < btOf κ' Δ := by linarith
    have hv := slitV_mem_Ioo hbt0 hx
    obtain ⟨h0, h1⟩ := hcap _ hv
    rw [abs_of_nonneg h0]
    have h2 := h1.trans (polySlitW_le_Wm K d coef isDelta (Δ := Δ) (v := slitV (btOf κ' Δ) x)
      hΔpos.le (by linarith))
    have : 0 ≤ polyWm K d coef * |x| := mul_nonneg hWm0 (abs_nonneg _)
    nlinarith
  · -- loss
    refine ⟨0.38 * (4 * 0.925 + 4 / 3 * 9.25), ?_, edge_lam_K43.le⟩
    have hk := edge_loss_k4c.2
    have hMpos : (0 : ℝ) ≤ 4 * 0.925 + 4 / 3 * 9.25 := by norm_num
    have hWI' : ∫ s in (0 : ℝ)..1, lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s) ≤
        (4 * 0.925 + 4 / 3 * 9.25) * (2 - √2) := by
      have := hWI; norm_num at this ⊢; linarith
    have hpi : (2 / π) * ((4 * 0.925 + 4 / 3 * 9.25) * (2 - √2)) =
        (4 * 0.925 + 4 / 3 * 9.25) * ((4 - 2 * √2) / π) := by
      field_simp; ring
    calc 2 / π * ∫ s in (0 : ℝ)..1, lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)
        ≤ 2 / π * ((4 * 0.925 + 4 / 3 * 9.25) * (2 - √2)) :=
          mul_le_mul_of_nonneg_left hWI' (by positivity)
      _ = (4 * 0.925 + 4 / 3 * 9.25) * ((4 - 2 * √2) / π) := hpi
      _ ≤ (4 * 0.925 + 4 / 3 * 9.25) * 0.38 := mul_le_mul_of_nonneg_left hk.le hMpos
      _ = 0.38 * (4 * 0.925 + 4 / 3 * 9.25) := by ring
  · -- cert
    have e1 : ∫ s in Ioo (0 : ℝ) 1, Em s = ∫ s in (0 : ℝ)..1, edgeG F Em (fun _ => 0) s := by
      rw [← integral_Ioo_eq_interval]
      exact setIntegral_congr_fun measurableSet_Ioo (fun s hs => ((hbd s hs).2.2).symm)
    rw [e1, integral_Ioo_eq_interval]
    exact hcert

/-! ### Section 4: the tip bound over the cover -/

lemma polyFam_zero (d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) (Δ : ℝ) :
    polyFam 0 d coef isDelta Δ = polyFam 1 d (fun _ _ => 0) isDelta Δ := by
  have h1 : ∀ σ : ℝ, ∀ ζ : ℂ, polyG d (fun _ _ => (0 : ℝ)) σ ζ 1 = 0 := by
    intro σ ζ; simp [polyG]
  simp [polyFam, h1]

/-- `box_tip_poly` on a disc (`box_tip_bound_disc`). -/
theorem box_tip_poly_disc {K d : ℕ} (hK : 1 ≤ K) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) {cbox : ℝ}
    (hcbox : 0 < cbox) :
    ∃ C c R : ℝ, 0 < C ∧ 0 < c ∧ 0 < R ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ} {Em Eh Sm : ℝ → ℝ} {b' : ℂ},
        100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → SpinTestClass a Φ →
        Δ = (j : ℝ) / (2 * a) → 38 / 10000 ≤ Δ → Δ ≤ 72 / 1000 →
        κ' ∈ Icc kLo kappaStar →
        BoxWitness (polyFam K d coef isDelta Δ) Δ cbox 1 (149 * polyWm K d coef)
          (297 * polyWm K d coef) (1 / 2) (polyWm K d coef) 1 Em Eh Sm →
        ‖b' - ((btOf κ' Δ : ℝ) : ℂ)‖ ≤ R / 4 →
        ‖tipRow a Φ N μ j Δ b'‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  have hWm0 := polyWm_nonneg K d coef
  obtain ⟨C, c, R, hC, hc, hR, h⟩ := box_tip_bound_disc (polyBoxRows hK d coef isDelta (Δ₀ := 38 / 10000)
    (by norm_num)) (Fm := polyFam K d coef isDelta) (Δ0 := 38 / 10000) (cbox := cbox) (E1 := 1)
    (S1 := 149 * polyWm K d coef) (B1 := 297 * polyWm K d coef) (v0 := 1 / 2)
    (KS := polyWm K d coef) (CW := 1) (by norm_num) hcbox zero_le_one (by positivity)
    (by positivity) (by norm_num) (by norm_num) hWm0 zero_le_one
    (fun {κ Δ Em Eh Tm} hΔ0 hΔ1 hE hD hS => polySym_of_polyFam (Δ₀ := 38 / 10000)
      (by linarith) (Or.inr hΔ0) hE (fun s hs => by
        have := hD s hs
        have e : ((polyFam K d coef isDelta Δ).edgeH s).re = 0 := by simp [polyFam]
        rw [e, sub_zero] at this
        exact this) hS)
  exact ⟨C, c, R, hC, hc, hR, fun {a N μ j Φ Δ κ' Em Eh Sm b'} ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' hW hb' =>
    h ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 (by linarith) hκ' hW hb'⟩


/-- The tip bound for one family `polyFam K d coef isDelta`, `K ≥ 1`, over a `Δ`-range, from the
box witnesses. -/
theorem box_tip_poly {K d : ℕ} (hK : 1 ≤ K) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) {cbox : ℝ}
    (hcbox : 0 < cbox) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ} {Em Eh Sm : ℝ → ℝ},
        100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → SpinTestClass a Φ →
        Δ = (j : ℝ) / (2 * a) → 38 / 10000 ≤ Δ → Δ ≤ 72 / 1000 →
        κ' ∈ Icc kLo kappaStar →
        BoxWitness (polyFam K d coef isDelta Δ) Δ cbox 1 (149 * polyWm K d coef)
          (297 * polyWm K d coef) (1 / 2) (polyWm K d coef) 1 Em Eh Sm →
        ‖tipRow a Φ N μ j Δ ((btOf κ' Δ : ℝ) : ℂ)‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, c, R, hC, hc, hR, h⟩ := box_tip_poly_disc hK coef isDelta hcbox
  refine ⟨C, c, hC, hc, fun {a N μ j Φ Δ κ' Em Eh Sm} ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' hW => ?_⟩
  exact h ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' hW (by rw [sub_self, norm_zero]; linarith)

/-- `box_tip_poly'` on a disc. -/
theorem box_tip_poly'_disc (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) {cbox : ℝ}
    (hcbox : 0 < cbox) :
    ∃ C c R : ℝ, 0 < C ∧ 0 < c ∧ 0 < R ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ} {Em Eh Sm : ℝ → ℝ} {b' : ℂ},
        100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → SpinTestClass a Φ →
        Δ = (j : ℝ) / (2 * a) → 38 / 10000 ≤ Δ → Δ ≤ 72 / 1000 →
        κ' ∈ Icc kLo kappaStar →
        BoxWitness (polyFam K d coef isDelta Δ) Δ cbox 1 (149 * polyWm K d coef)
          (297 * polyWm K d coef) (1 / 2) (polyWm K d coef) 1 Em Eh Sm →
        ‖b' - ((btOf κ' Δ : ℝ) : ℂ)‖ ≤ R / 4 →
        ‖tipRow a Φ N μ j Δ b'‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · obtain ⟨C, c, R, hC, hc, hR, h⟩ := box_tip_poly_disc (K := 1) (d := d) le_rfl (fun _ _ => 0) isDelta hcbox
    have e : polyWm 0 d coef = polyWm 1 d (fun _ _ => 0) := by simp [polyWm]
    refine ⟨C, c, R, hC, hc, hR, fun {a N μ j Φ Δ κ' Em Eh Sm b'} ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' hW hb' => ?_⟩
    rw [polyFam_zero, e] at hW
    exact h ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' hW hb'
  · exact box_tip_poly_disc hK coef isDelta hcbox


/-- `box_tip_poly` for every `K` (the case `K = 0` is the zero family `polyFam 1 d 0`). -/
theorem box_tip_poly' (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) {cbox : ℝ}
    (hcbox : 0 < cbox) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ} {Em Eh Sm : ℝ → ℝ},
        100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → SpinTestClass a Φ →
        Δ = (j : ℝ) / (2 * a) → 38 / 10000 ≤ Δ → Δ ≤ 72 / 1000 →
        κ' ∈ Icc kLo kappaStar →
        BoxWitness (polyFam K d coef isDelta Δ) Δ cbox 1 (149 * polyWm K d coef)
          (297 * polyWm K d coef) (1 / 2) (polyWm K d coef) 1 Em Eh Sm →
        ‖tipRow a Φ N μ j Δ ((btOf κ' Δ : ℝ) : ℂ)‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, c, R, hC, hc, hR, h⟩ := box_tip_poly'_disc K d coef isDelta hcbox
  refine ⟨C, c, hC, hc, fun {a N μ j Φ Δ κ' Em Eh Sm} ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' hW => ?_⟩
  exact h ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' hW (by rw [sub_self, norm_zero]; linarith)

/-- **`box_tip_k43_gen` on a disc**: the same bound at any `b'` with `‖b' - b_t(κ', Δ)‖ ≤ R/4`. -/
theorem box_tip_k43_disc (E : SpinZEnclosures) :
    ∃ C c R : ℝ, 0 < C ∧ 0 < c ∧ 0 < R ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ} {b' : ℂ},
        100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → SpinTestClass a Φ →
        Δ = (j : ℝ) / (2 * a) → 38 / 10000 ≤ Δ → Δ ≤ 72 / 1000 →
        κ' ∈ Icc kLo kappaStar →
        ‖b' - ((btOf κ' Δ : ℝ) : ℂ)‖ ≤ R / 4 →
        ‖tipRow a Φ N μ j Δ b'‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨n, lo, hi, K, d, coef, isDelta, cbox, hcbox, hcov, hbox⟩ := k3_cover_clamped E
  have hcb : 0 < cbox := lt_of_lt_of_le (by norm_num) hcbox
  have hex : ∀ i : Fin n, ∃ C c R : ℝ, 0 < C ∧ 0 < c ∧ 0 < R ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ} {Em Eh Sm : ℝ → ℝ} {b' : ℂ},
        100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → SpinTestClass a Φ →
        Δ = (j : ℝ) / (2 * a) → 38 / 10000 ≤ Δ → Δ ≤ 72 / 1000 →
        κ' ∈ Icc kLo kappaStar →
        BoxWitness (polyFam K d (coef i) (isDelta i) Δ) Δ cbox 1 (149 * polyWm K d (coef i))
          (297 * polyWm K d (coef i)) (1 / 2) (polyWm K d (coef i)) 1 Em Eh Sm →
        ‖b' - ((btOf κ' Δ : ℝ) : ℂ)‖ ≤ R / 4 →
        ‖tipRow a Φ N μ j Δ b'‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    fun i => box_tip_poly'_disc K d (coef i) (isDelta i) hcb
  choose C c R hC hc hR h using hex
  have hsC : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
  have hsc : 0 ≤ ∑ i, 1 / c i := Finset.sum_nonneg fun i _ => (one_div_pos.2 (hc i)).le
  have hsR : 0 ≤ ∑ i, 1 / R i := Finset.sum_nonneg fun i _ => (one_div_pos.2 (hR i)).le
  refine ⟨∑ i, C i + 1, 1 / (1 + ∑ i, 1 / c i), 1 / (1 + ∑ i, 1 / R i), by linarith,
    by positivity, by positivity, ?_⟩
  intro a N μ j Φ Δ κ' b' ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' hbR
  obtain ⟨i, hlo, hhi⟩ := hcov Δ ⟨hΔ0, hΔ1⟩
  obtain ⟨Em, Sm, hEm_m, hSm_m, hEm, hSm, hbd, hcap, hIntE, hIntS, hcert, hWb⟩ :=
    hbox i Δ ⟨hlo, hhi⟩ ⟨hΔ0, hΔ1⟩
  have hW := k43_witness_of_data hΔ0 hΔ1 hEm_m hSm_m hEm hSm hbd hcap hIntE hIntS hcert (fun s hs => (hWb s hs).1) (fun s hs => (hWb s hs).2)
  have hRi : 1 / (1 + ∑ i, 1 / R i) ≤ R i := by
    have hs : 1 / R i ≤ ∑ k, 1 / R k :=
      Finset.single_le_sum (f := fun k => 1 / R k) (fun k _ => (one_div_pos.2 (hR k)).le)
        (Finset.mem_univ i)
    have : 0 < 1 / R i := one_div_pos.2 (hR i)
    rw [div_le_iff₀ (by linarith)]
    have e : R i * (1 / R i) = 1 := by field_simp [(hR i).ne']
    nlinarith [hR i]
  have hbR' : ‖b' - ((btOf κ' Δ : ℝ) : ℂ)‖ ≤ R i / 4 := hbR.trans (by linarith)
  have h1 := h i ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' hW hbR'
  have ha0 : 0 < a := by linarith
  have hI : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have hCi : C i ≤ ∑ i, C i + 1 := by
    have := Finset.single_le_sum (f := C) (fun k _ => (hC k).le) (Finset.mem_univ i)
    linarith
  have hci : 1 / (1 + ∑ i, 1 / c i) ≤ c i := by
    have hs : 1 / c i ≤ ∑ k, 1 / c k :=
      Finset.single_le_sum (f := fun k => 1 / c k) (fun k _ => (one_div_pos.2 (hc k)).le)
        (Finset.mem_univ i)
    have : 0 < 1 / c i := one_div_pos.2 (hc i)
    rw [div_le_iff₀ (by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) =>
      (one_div_pos.2 (hc k)).le])]
    have e : c i * (1 / c i) = 1 := by field_simp [(hc i).ne']
    nlinarith [hc i]
  have hexp : Real.exp (-(c i * a)) ≤ Real.exp (-(1 / (1 + ∑ i, 1 / c i) * a)) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc _ ≤ C i * a ^ 6 * Real.exp (-(c i * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := h1
    _ ≤ _ := by
      gcongr


/-- **Theorem L.4 (b), `K.4`(3) range**: the tip bound `‖tipRow‖ ≤ C a⁶ e^{-ca} ∫|spinEvalT Φ| dμ₊`
for `κ' ∈ [0.24, κ_*]`, `Δ = j/(2a) ∈ [0.0038, 0.072]`, from `SpinZEnclosures.k3_cover`. -/
theorem box_tip_k43_gen (E : SpinZEnclosures) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ},
        100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → SpinTestClass a Φ →
        Δ = (j : ℝ) / (2 * a) → 38 / 10000 ≤ Δ → Δ ≤ 72 / 1000 →
        κ' ∈ Icc kLo kappaStar →
        ‖tipRow a Φ N μ j Δ ((btOf κ' Δ : ℝ) : ℂ)‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, c, R, hC, hc, hR, h⟩ := box_tip_k43_disc E
  refine ⟨C, c, hC, hc, fun {a N μ j Φ Δ κ'} ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' => ?_⟩
  exact h ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' (by rw [sub_self, norm_zero]; linarith)

/-- **Theorem L.4 (b), `K.4`(3) range**, the `(N, μ) = (6, 1)` instance of `box_tip_k43_gen`:
`‖tipRow‖ ≤ C a⁶ e^{-ca} ∫|spinEvalT Φ| dμ₊` for `κ' ∈ [0.24, κ_*]`, `Δ = j/(2a) ∈ [0.0038, 0.072]`,
from `SpinZEnclosures.k3_cover`. -/
theorem box_tip_k43 (E : SpinZEnclosures) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {a : ℝ} {j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ},
        100 ≤ a → SpinTestClass a Φ → Δ = (j : ℝ) / (2 * a) → 38 / 10000 ≤ Δ → Δ ≤ 72 / 1000 →
        κ' ∈ Icc kLo kappaStar →
        ‖tipRow a Φ 6 1 j Δ ((btOf κ' Δ : ℝ) : ℂ)‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, c, hC, hc, h⟩ := box_tip_k43_gen E
  refine ⟨C, c, hC, hc, fun {a j Φ Δ κ'} ha hΦ hΔ hΔ0 hΔ1 hκ' =>
    h ha (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith) hΦ hΔ hΔ0 hΔ1 hκ'⟩

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k43_witness_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k43_witness_of_data

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_k43_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_k43_disc

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_k43' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_k43


/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_k43_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_k43_gen

end FormalResearch.ModularBootstrap.Spin.SpinZ
