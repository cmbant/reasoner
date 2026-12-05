module

public import FormalResearch.ModularBootstrap.Spin.SpinZL4BoxTip

/-!
# SPIN-Z Part L (L7g): the `K.4`(2) box, `5·10⁻⁵ ≤ Δ' ≤ 0.0038`, tip bound at `κ' ∈ [0.24, κ_*]`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Theorem L.4 (`spinnotes:L4`), case
(b) with the symbol `P_{4,0}` of `spinnotes:K4`(2) (`K = 4`, `d = 2`, `p40Coef`).

From the enclosures `k2_edge`, `k2_slit` (through the measurable clamped witnesses
`k2_edge_clamped`, `k2_slit_clamped`) and `k4a_quad` (`eq:K29`, `f_{κ_*}(Δ) ≤ d₀Δ - 58.8Δ²`) the
endpoint certificate is `12 C₁^eff(κ_*, Δ) ≤ -37.2Δ² + 0.00165Δ ≤ -10⁻⁸` for `Δ ≥ 5·10⁻⁵`; the edge
loss is `Y = 70(4Δ + (4/3)√Δ)` (`k2_wiener`), `Y/8 < 9/10` (`edge_lam_K42`).  The result is
`box_tip_k42`: for `a ≥ 100`, `Δ = j/(2a) ∈ [5·10⁻⁵, 0.0038]`, `κ' ∈ [0.24, κ_*]`,
`‖H_j(b_t(κ',Δ)) e^{12 a L_Δ}‖ ≤ C a⁶ e^{-c a} M[Φ]`.

Class: proved from `SpinZEnclosures` (no further named input).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: congruence of `IsEdgeMaj`, `IsSlitMajCauchy` on `(0,1)` -/

lemma isEdgeMaj_congr_P {F G : Fam} {κ Δ : ℝ} {Em : ℝ → ℝ}
    (h : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q : ℂ, F.edgeP s q = G.edgeP s q) (hF : IsEdgeMaj F κ Δ Em) :
    IsEdgeMaj G κ Δ Em := by
  intro s hs r hr θ hθ
  rw [← h s hs]
  exact hF s hs r hr θ hθ

lemma isSlitMajCauchy_congr {F G : Fam} {κ Δ : ℝ} {Sm : ℝ → ℝ}
    (hP : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ q : ℂ, F.slitP v q = G.slitP v q)
    (hH : ∀ v ∈ Ioo (0 : ℝ) 1, F.slitH v = G.slitH v) (hF : IsSlitMajCauchy F κ Δ Sm) :
    IsSlitMajCauchy G κ Δ Sm := by
  intro v hv
  obtain ⟨h0, hu⟩ := hF v hv
  refine ⟨h0, fun u hu0 => ?_⟩
  obtain ⟨ρ, hρ, hθ⟩ := hu u hu0
  refine ⟨ρ, hρ, fun θ => ?_⟩
  have := hθ θ
  rwa [hP v hv, hH v hv] at this

lemma p40Fam_slitP_eq {Δ v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (q : ℂ) :
    (p40Fam Δ).slitP v q = (pk0Fam 4 2 p40Coef Δ).slitP v q := by
  dsimp only [p40Fam, pk0Fam]
  rw [pk0P_p40_slit hv.1.le hv.2]

lemma p40Fam_slitH_eq {Δ v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    (p40Fam Δ).slitH v = (pk0Fam 4 2 p40Coef Δ).slitH v := by
  dsimp only [p40Fam, pk0Fam]
  rw [pk0H_p40_slit hv.1.le hv.2]

lemma p40Fam_edgeP_eq {Δ s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (q : ℂ) :
    (p40Fam Δ).edgeP s q = (pk0Fam 4 2 p40Coef Δ).edgeP s q := by
  dsimp only [p40Fam, pk0Fam]
  rw [pk0P_p40_edge hs.1 hs.2]

/-- The majorant predicate `pk0Sym` of the `P_{4,0}` circle-bound instance from the majorants of
`p40Fam` (`SpinZEnclosures.k2_*`). -/
lemma pk0Sym_of_p40Fam {κ Δ : ℝ} {Em Eh Tm : ℝ → ℝ}
    (hEm : IsEdgeMaj (p40Fam Δ) κ Δ Em)
    (hEh : ∀ s ∈ Ioo (0 : ℝ) 1, max (Em s) ((p40Fam Δ).edgeW s - gammaK) -
      ((p40Fam Δ).edgeH s).re ≤ Eh s)
    (hTm : IsSlitMajCauchy (p40Fam Δ) κ Δ Tm) :
    pk0Sym 4 2 p40Coef κ Δ Em Eh Tm := by
  refine ⟨isEdgeMaj_congr_P (fun s hs q => p40Fam_edgeP_eq hs q) hEm, fun s hs => ?_,
    isSlitMajCauchy_congr (fun v hv q => p40Fam_slitP_eq hv q) (fun v hv => p40Fam_slitH_eq hv) hTm⟩
  have h := hEh s hs
  have e1 : (p40Fam Δ).edgeW s = Δ * pk0W 4 2 p40Coef (-Complex.I / (s : ℂ)) := by
    dsimp only [p40Fam]; rw [pk0W_p40_edge hs.1 hs.2]
  have e2 : ((p40Fam Δ).edgeH s).re = Δ * (pk0H 4 2 p40Coef (-Complex.I / (s : ℂ))).re := by
    dsimp only [p40Fam]; rw [← pk0H_p40_edge hs.1 hs.2, Complex.re_ofReal_mul]
  rw [e1, e2] at h
  exact h

/-! ### Section 2: the witness at `κ_*` -/

lemma gammaK_nonneg : 0 ≤ gammaK := by
  unfold gammaK
  have := Real.log_nonneg (show (1 : ℝ) ≤ 1728 by norm_num)
  positivity

lemma lEdgeC_mul_self {Δ : ℝ} (hΔ : 0 < Δ) : lEdgeC Δ * Δ = 4 * Δ + 4 / 3 * √Δ := by
  unfold lEdgeC
  have h := Real.sq_sqrt hΔ.le
  have hs : 0 < √Δ := Real.sqrt_pos.2 hΔ
  field_simp
  nlinarith [h]

lemma abs_le_add_two_gamma {x : ℝ} (h : -gammaK ≤ x) : |x| ≤ x + 2 * gammaK := by
  have := gammaK_nonneg
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0]; linarith
  · rw [abs_of_nonpos h0]; linarith

lemma rStar_nonneg' (u : ℝ) : 0 ≤ rStar u := by
  unfold rStar
  have h1 : 0 ≤ Real.arsinh (Real.cosh (π * u)) := Real.arsinh_nonneg_iff.mpr (Real.cosh_pos _).le
  positivity

/-- **The `K.4`(2) witness bundle**: uniform constants and, for every `Δ ∈ [5·10⁻⁵, 0.0038]`, the
witness data of `BoxWitness` for `p40Fam Δ`. -/
theorem k42_witness (E : SpinZEnclosures) :
    ∃ E1 S1 B1 KS CW : ℝ, 0 ≤ E1 ∧ 0 ≤ S1 ∧ 0 ≤ B1 ∧ 0 ≤ KS ∧ 0 ≤ CW ∧
      ∀ {Δ : ℝ}, 1 / 20000 ≤ Δ → Δ ≤ 38 / 10000 →
        ∃ Em Eh Sm : ℝ → ℝ,
          BoxWitness (p40Fam Δ) Δ (1 / 100000000) E1 S1 B1 (1 / 2) KS CW Em Eh Sm := by
  obtain ⟨Ctip, hCtip, hcost⟩ := pk0_tip_inversion_and_reinstatement_cost (K := 4) (by norm_num) 2
    p40Coef (r₀ := 1 / 2) (by norm_num)
  obtain ⟨KSk, hKSk, hKS⟩ := k2_slit_linear_growth
  obtain ⟨Cw, hCw, hCwg⟩ := pk0W_edge_le_edgeU 4 2 p40Coef
  have hγ := gammaK_nonneg
  refine ⟨1 + 2 * gammaK, 1, 2 * (38 / 10000) * Ctip, KSk * (38 / 10000), (38 / 10000) * Cw,
    by positivity, by norm_num, by positivity, by positivity, by positivity, ?_⟩
  intro Δ hΔ0 hΔ1
  have hΔpos : 0 < Δ := by linarith
  have hπ := Real.pi_pos
  obtain ⟨Em, Ecorr, hEm_m, hEc_m, hEm_maj, hbd, hIntG, hbud⟩ := k2_edge_clamped E hΔ0 hΔ1
  obtain ⟨Sm, hSm_m, hSm_maj, hSm_cap, hSm_int, hSm_bud⟩ := k2_slit_clamped E hΔ0 hΔ1
  obtain ⟨hWint0, hWlt⟩ := E.k2_wiener Δ hΔ0 hΔ1
  have hΔnn : 0 ≤ Δ := hΔpos.le
  -- integrability on `(0,1)`
  have hGint : IntegrableOn (edgeG (p40Fam Δ) Em (fun s => Δ * rStar (edgeU0 s))) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hIntG
  have hshI : IntervalIntegrable (fun s => Δ * rStar (edgeU0 s)) volume 0 1 :=
    rStar_edgeU0_intervalIntegrable.const_mul Δ
  have hshint : IntegrableOn (fun s => Δ * rStar (edgeU0 s)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hshI
  have hEc_eq : ∀ s ∈ Ioo (0 : ℝ) 1,
      Ecorr s = edgeG (p40Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s - Δ * rStar (edgeU0 s) := by
    intro s hs
    have := (hbd s hs).2.2.1
    unfold edgeG
    linarith
  have hEi : IntegrableOn Ecorr (Ioo 0 1) :=
    (hGint.sub hshint).congr_fun (fun s hs => (hEc_eq s hs).symm) measurableSet_Ioo
  have hSi : IntegrableOn (fun v => Sm v / v ^ 2) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hSm_int
  -- the integrals
  have hint_eq : ∫ s in Ioo (0 : ℝ) 1, Ecorr s =
      (∫ s in (0 : ℝ)..1, edgeG (p40Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) -
        ∫ s in (0 : ℝ)..1, Δ * rStar (edgeU0 s) := by
    rw [← integral_Ioo_eq_interval, ← integral_Ioo_eq_interval,
      ← integral_sub hGint hshint]
    exact setIntegral_congr_fun measurableSet_Ioo (fun s hs => hEc_eq s hs)
  have hr := rStar_edgeU0_integral_eq Δ
  have hsh_nn : 0 ≤ ∫ s in (0 : ℝ)..1, Δ * rStar (edgeU0 s) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun s _ => ?_
    exact mul_nonneg hΔnn (rStar_nonneg' _)
  have hGle : ∫ s in (0 : ℝ)..1, edgeG (p40Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s ≤
      π / 2 * (84 / 10 * Δ ^ 2 + 165 / 100000 * Δ) := by
    have h1 := mul_le_mul_of_nonneg_left hbud.le (by positivity : (0 : ℝ) ≤ π / 2)
    have : π / 2 * (2 / π * ∫ s in (0 : ℝ)..1,
        edgeG (p40Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) =
        ∫ s in (0 : ℝ)..1, edgeG (p40Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s := by
      field_simp
    rwa [this] at h1
  have hSle : ∫ v in Ioo (0 : ℝ) 1, Sm v / v ^ 2 ≤ π / 2 * (132 / 10 * Δ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hSm_bud.le (by positivity : (0 : ℝ) ≤ π / 2)
    have : π / 2 * (2 / π * ∫ v in (0 : ℝ)..1, Sm v / v ^ 2) = ∫ v in (0 : ℝ)..1, Sm v / v ^ 2 := by
      field_simp
    rw [this, ← integral_Ioo_eq_interval] at h1
    exact h1
  have hΔ4 : Δ ≤ 4 / 1000 := by linarith
  have hnumE : π / 2 * (84 / 10 * Δ ^ 2 + 165 / 100000 * Δ) ≤ 1 := by
    have hp4 : π ≤ 4 := Real.pi_lt_four.le
    have : 84 / 10 * Δ ^ 2 + 165 / 100000 * Δ ≤ 1 / 100 := by nlinarith
    nlinarith
  have hnumS : π / 2 * (132 / 10 * Δ ^ 2) ≤ 1 := by
    have hp4 : π ≤ 4 := Real.pi_lt_four.le
    have : 132 / 10 * Δ ^ 2 ≤ 1 / 100 := by nlinarith
    nlinarith
  refine ⟨Em, Ecorr, Sm, ?_⟩
  refine ⟨hEm_maj, ?_, measurable_p40Edge_W_Ioo Δ, ?_, hEc_m, hEi, ?_, ?_, ?_, hSm_maj, hSm_m, ?_,
    hSi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- wiener
    intro s hs q hq
    dsimp only [p40Fam]
    rw [← pk0P_p40_edge hs.1 hs.2, ← pk0W_p40_edge hs.1 hs.2,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔnn]
    exact mul_le_mul_of_nonneg_left (pk0P_norm_le_pk0W (by norm_num) 2 p40Coef _ hq) hΔnn
  · -- Wgrow
    intro A hA s hs
    have e1 : (p40Fam Δ).edgeW s = Δ * pk0W 4 2 p40Coef (-Complex.I / (s : ℂ)) := by
      dsimp only [p40Fam]; rw [pk0W_p40_edge hs.1 hs.2]
    rw [e1]
    have h2 := hCwg hA s hs
    calc Δ * pk0W 4 2 p40Coef (-Complex.I / (s : ℂ)) ≤ Δ * (Cw * (1 + edgeU A s)) :=
          mul_le_mul_of_nonneg_left h2 hΔnn
      _ ≤ 38 / 10000 * Cw * (1 + edgeU A s) := by
          have hu : 0 ≤ edgeU A s := edgeU_nonneg_of_mem_Ioo hA hs
          have : Δ * (Cw * (1 + edgeU A s)) = Δ * Cw * (1 + edgeU A s) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΔ1 hCw.le) (by linarith)
  · -- Eh_dom
    intro s hs
    exact ((hbd s hs).2.2.1).le
  · -- Eh_W
    intro s hs
    exact (hbd s hs).2.2.2.1
  · -- Eh_L1
    have hpt : ∀ s ∈ Ioo (0 : ℝ) 1, |Ecorr s| ≤ Ecorr s + 2 * gammaK := fun s hs =>
      abs_le_add_two_gamma (hbd s hs).2.2.2.2
    have hcI : IntegrableOn (fun _ : ℝ => 2 * gammaK) (Ioo (0 : ℝ) 1) := integrableOn_const (by simp)
    have h1 := setIntegral_mono_on hEi.abs (hEi.add hcI) measurableSet_Ioo
      (fun s hs => by simpa using hpt s hs)
    simp only [Pi.add_apply] at h1
    rw [integral_add hEi hcI] at h1
    have hcval : ∫ s in Ioo (0 : ℝ) 1, (2 * gammaK) = 2 * gammaK := by simp
    rw [hcval, hint_eq] at h1
    have hszD0 : 0 ≤ Δ * szD0 := by rw [← hr]; positivity
    have hsh : ∫ s in (0 : ℝ)..1, Δ * rStar (edgeU0 s) = π / 2 * (Δ * szD0) := by
      rw [← hr]; field_simp
    rw [hsh] at h1
    have hnn : 0 ≤ π / 2 * (Δ * szD0) := by positivity
    linarith
  · -- Sm_nn
    intro v hv
    exact (hSm_cap v hv).1
  · -- Sm_L1
    exact hSle.trans hnumS
  · -- Sm_tip
    intro v hv
    have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, by linarith [hv.2]⟩
    obtain ⟨h0, h1⟩ := hSm_cap v hv1
    rw [abs_of_nonneg h0]
    have hζ : (0 : ℝ) ≤ (-Complex.I * (v : ℂ)).re := by simp
    have hn : ‖-Complex.I * (v : ℂ)‖ = v := by
      simp [Complex.norm_real, abs_of_pos hv.1]
    have hW := (hcost hζ (by rw [hn]; exact hv.2)).1
    rw [hn] at hW
    calc Sm v ≤ 2 * Δ * pk0W 4 2 p40Coef (-Complex.I * (v : ℂ)) := h1
      _ ≤ 2 * Δ * (Ctip * v ^ 2) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ ≤ 2 * (38 / 10000) * Ctip * v ^ 2 := by
          have : 2 * Δ * (Ctip * v ^ 2) = (2 * Δ) * Ctip * v ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hCtip.le)
            (by positivity)
  · -- Sm_lin
    intro κ' hbt x hx
    have h := hKS hΔnn hbt (Sm' := Sm) hSm_cap x hx
    calc |Sm (slitV (btOf κ' Δ) x)| ≤ KSk * Δ * (1 + |x|) := h
      _ ≤ KSk * (38 / 10000) * (1 + |x|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ1 hKSk.le) (by positivity)
  · -- Wint
    have : (fun s => lEdgeC Δ * (p40Fam Δ).edgeW s * Real.tanh (π * edgeU0 s)) =
        fun s => (lEdgeC Δ * Δ) * ((p40Fam Δ).edgeW s / Δ * Real.tanh (π * edgeU0 s)) := by
      funext s; field_simp
    rw [this]
    exact hWint0.const_mul _
  · -- loss
    refine ⟨lEdgeC Δ * Δ * 70, ?_, ?_⟩
    · have : (∫ s in (0 : ℝ)..1, lEdgeC Δ * (p40Fam Δ).edgeW s * Real.tanh (π * edgeU0 s)) =
          (lEdgeC Δ * Δ) * ∫ s in (0 : ℝ)..1, (p40Fam Δ).edgeW s / Δ * Real.tanh (π * edgeU0 s) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => ?_
        field_simp
      rw [this]
      have hC : 0 ≤ lEdgeC Δ * Δ := mul_nonneg (lEdgeC_pos hΔpos).le hΔnn
      have h2 := mul_le_mul_of_nonneg_left hWlt.le (by positivity : (0 : ℝ) ≤ lEdgeC Δ * Δ)
      calc 2 / π * ((lEdgeC Δ * Δ) * ∫ s in (0 : ℝ)..1,
            (p40Fam Δ).edgeW s / Δ * Real.tanh (π * edgeU0 s))
          = (lEdgeC Δ * Δ) * (2 / π * ∫ s in (0 : ℝ)..1,
            (p40Fam Δ).edgeW s / Δ * Real.tanh (π * edgeU0 s)) := by ring
        _ ≤ (lEdgeC Δ * Δ) * 70 := h2
    · rw [lEdgeC_mul_self hΔpos]
      have := edge_lam_K42 (Δ := Δ) (by norm_num at hΔ1 ⊢; linarith)
      linarith
  · -- cert
    have h29 := szF12_k29_of_curvature E.k4a_quad Δ ⟨hΔnn, hΔ4⟩
    have hEcI : 2 / π * ∫ s in Ioo (0 : ℝ) 1, Ecorr s =
        2 / π * (∫ s in (0 : ℝ)..1, edgeG (p40Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) -
          Δ * szD0 := by
      rw [hint_eq, mul_sub, hr]
    rw [hEcI]
    have hSI : 2 / π * ∫ v in Ioo (0 : ℝ) 1, Sm v / v ^ 2 < 132 / 10 * Δ ^ 2 := by
      rw [integral_Ioo_eq_interval]; exact hSm_bud
    have hlow : 1 / 100000000 ≤ 372 / 10 * Δ ^ 2 - 165 / 100000 * Δ := by
      nlinarith [sq_nonneg (Δ - 1 / 20000)]
    nlinarith [hbud, hSI, h29, hlow]

/-! ### Section 3: the tip bound for the `K.4`(2) box -/

/-- **`box_tip_k42_gen` on a disc**: the same bound at any `b'` with `‖b' - b_t(κ', Δ)‖ ≤ R/4`
(`box_tip_bound_disc`). -/
theorem box_tip_k42_disc (E : SpinZEnclosures) :
    ∃ C c R : ℝ, 0 < C ∧ 0 < c ∧ 0 < R ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ} {b' : ℂ},
        100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → SpinTestClass a Φ →
        Δ = (j : ℝ) / (2 * a) → 1 / 20000 ≤ Δ → Δ ≤ 38 / 10000 →
        κ' ∈ Icc kLo kappaStar →
        ‖b' - ((btOf κ' Δ : ℝ) : ℂ)‖ ≤ R / 4 →
        ‖tipRow a Φ N μ j Δ b'‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨E1, S1, B1, KS, CW, hE1, hS1, hB1, hKS, hCW, hw⟩ := k42_witness E
  obtain ⟨C, c, R, hC, hc, hR, h⟩ := box_tip_bound_disc (pk0BoxRows (K := 4) (by norm_num) 2 p40Coef)
    (Fm := p40Fam) (Δ0 := 1 / 20000) (cbox := 1 / 100000000) (E1 := E1) (S1 := S1) (B1 := B1)
    (v0 := 1 / 2) (KS := KS) (CW := CW) (by norm_num) (by norm_num) hE1 hS1 hB1 (by norm_num)
    (by norm_num) hKS hCW
    (fun _ _ hE hD hS => pk0Sym_of_p40Fam hE hD hS)
  refine ⟨C, c, R, hC, hc, hR, ?_⟩
  intro a N μ j Φ Δ κ' b' ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' hb'
  obtain ⟨Em, Eh, Sm, hW⟩ := hw hΔ0 hΔ1
  exact h ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 (by linarith) hκ' hW hb'


/-- **`spinnotes:L4`(b), `K.4`(2) box** (`5·10⁻⁵ ≤ Δ' ≤ 0.0038`): for `a ≥ 100`, `Φ ∈ SpinTestClass a`,
`Δ = j/(2a)` and `κ' ∈ [0.24, κ_*]`, the averaged tip bound at `b_t(κ', Δ)`,
`‖H_j(b_t) e^{12 a L_Δ(b_t)}‖ ≤ C a⁶ e^{-c a} M[Φ]`, from `SpinZEnclosures` alone. -/
theorem box_tip_k42_gen (E : SpinZEnclosures) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ},
        100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → SpinTestClass a Φ →
        Δ = (j : ℝ) / (2 * a) → 1 / 20000 ≤ Δ → Δ ≤ 38 / 10000 →
        κ' ∈ Icc kLo kappaStar →
        ‖tipRow a Φ N μ j Δ ((btOf κ' Δ : ℝ) : ℂ)‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, c, R, hC, hc, hR, h⟩ := box_tip_k42_disc E
  refine ⟨C, c, hC, hc, fun {a N μ j Φ Δ κ'} ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' => ?_⟩
  exact h ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' (by rw [sub_self, norm_zero]; linarith)

/-- **`spinnotes:L4`(b), `K.4`(2) box** (`5·10⁻⁵ ≤ Δ' ≤ 0.0038`), the `(N, μ) = (6, 1)` instance of
`box_tip_k42_gen`: `‖H_j(b_t) e^{12 a L_Δ(b_t)}‖ ≤ C a⁶ e^{-c a} M[Φ]`, from `SpinZEnclosures`. -/
theorem box_tip_k42 (E : SpinZEnclosures) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {a : ℝ} {j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ},
        100 ≤ a → SpinTestClass a Φ → Δ = (j : ℝ) / (2 * a) → 1 / 20000 ≤ Δ → Δ ≤ 38 / 10000 →
        κ' ∈ Icc kLo kappaStar →
        ‖tipRow a Φ 6 1 j Δ ((btOf κ' Δ : ℝ) : ℂ)‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, c, hC, hc, h⟩ := box_tip_k42_gen E
  refine ⟨C, c, hC, hc, fun {a j Φ Δ κ'} ha hΦ hΔ hΔ0 hΔ1 hκ' =>
    h ha (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith) hΦ hΔ hΔ0 hΔ1 hκ'⟩

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k42_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k42_witness

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_k42_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_k42_disc

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_k42' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_k42


/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_k42_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_k42_gen

end FormalResearch.ModularBootstrap.Spin.SpinZ
