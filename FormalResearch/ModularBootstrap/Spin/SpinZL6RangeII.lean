module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL4BoxSlice
public import FormalResearch.ModularBootstrap.Spin.SpinZL6RangeIII
public import FormalResearch.ModularBootstrap.Spin.SpinZL6Localisation

/-!
# SPIN-Z Part L (L8, `spinnotes:L6`): range (ii), and `L6OutsideMissing` from the low-energy input

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.6 (`spinnotes:L6`),
range (ii): `5·10⁻⁵ ≤ Δ ≤ 0.072`, "the symbols of `spinnotes:K4`(2)-(3) have strictly negative linear
slopes ... and `eq:L29c` gives `e^{-ca}` at fixed `r > 0`".

* Section 1: `box_tip_bound_disc` ... `box_tip_all_disc`: copies of Haiku's `box_tip_bound`,
  `box_tip_k42_gen`, `box_tip_poly(')`, `box_tip_k43_gen`, `box_tip_all_gen` (`SpinZL4BoxTip`,
  `K42`, `K43`, `BoxSlice`) with the evaluation point `b_t(κ', Δ)` replaced by any `b'` with
  `‖b' - b_t(κ', Δ)‖ ≤ R/4` (`R` a fixed constant, `R = t²` of `finish_fixed`).  The point statements
  do not cover the slices of `l6RegII` with `t > κ_* a` (there `b' > b_t(κ_*, Δ)`, i.e. `κ' > κ_*`),
  so the disc form (`tip_average_gen` at `b'`) is needed; the proofs are those of the point versions
  with `hb'` the disc hypothesis instead of `b' = b_t`.
* Section 2: `l6_rangeII : L6RangeII CT K1 ρ` for every `ρ`, `K₁ > 0`, `CT`.
* Section 3: `L6OutsideMissing CT`, `L6OutsideBox CT` and `SpinZL6Localisation` from the single
  low-energy input `∃ K₁ > 0, L6LowE K₁`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: the box tip bound on a disc -/

variable {Sym : ℝ → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop}
  {Grow : ℝ → ℝ → (ℝ × ℝ → ℝ) → ℕ → ℕ → ℕ → ℕ → ℂ → ℂ}
  {Srow Erow : ℝ → ℝ → (ℝ × ℝ → ℝ) → ℕ → ℕ → ℕ → ℕ → ℝ → ℂ}

set_option maxHeartbeats 1600000 in
/-- **`box_tip_bound` on a disc** (copy of `box_tip_bound` of `SpinZL4BoxTip` with the evaluation
point `b_t(κ', Δ)` replaced by any `b'` with `‖b' - b_t(κ', Δ)‖ ≤ R/4`, `R = t²` the fixed radius of
`finish_fixed`: the proof applies `tip_average_gen` at `b'` instead of at the centre). -/
theorem box_tip_bound_disc (BR : BoxRows Sym Grow Srow Erow) {Fm : ℝ → Fam}
    {Δ0 cbox E1 S1 B1 v0 KS CW : ℝ} (hΔ0 : 0 < Δ0) (hcbox : 0 < cbox) (hE1 : 0 ≤ E1)
    (hS1 : 0 ≤ S1) (hB1 : 0 ≤ B1) (hv0 : 0 < v0) (hv01 : v0 ≤ 1) (hKS : 0 ≤ KS) (hCW : 0 ≤ CW)
    (hSym : ∀ {κ Δ : ℝ} {Em Eh Tm : ℝ → ℝ}, Δ0 ≤ Δ → Δ ≤ 0.072 → IsEdgeMaj (Fm Δ) κ Δ Em →
      (∀ s ∈ Ioo (0 : ℝ) 1, max (Em s) ((Fm Δ).edgeW s - gammaK) - ((Fm Δ).edgeH s).re ≤ Eh s) →
      IsSlitMajCauchy (Fm Δ) κ Δ Tm → Sym κ Δ Em Eh Tm) :
    ∃ C c R : ℝ, 0 < C ∧ 0 < c ∧ 0 < R ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ} {Em Eh Sm : ℝ → ℝ} {b' : ℂ},
        100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → SpinTestClass a Φ →
        Δ = (j : ℝ) / (2 * a) → Δ0 ≤ Δ → Δ ≤ 0.072 →
        κ' ∈ Icc kLo kappaStar → BoxWitness (Fm Δ) Δ cbox E1 S1 B1 v0 KS CW Em Eh Sm →
        ‖b' - ((btOf κ' Δ : ℝ) : ℂ)‖ ≤ R / 4 →
        ‖tipRow a Φ N μ j Δ b'‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨r, Mt, Nt, Cc, hr, hr1, hCc, hTU⟩ :=
    tip_uniform_compact (A₁ := 1 / 9) (A₂ := 1) (Δ₂ := 72 / 1000) (by norm_num) (by norm_num)
      (by norm_num)
  have hξ := xiStar_pos
  obtain ⟨CA, PA, ζA, K', hCA, hPA, hζA, hK', hA⟩ := tip_average_gen BR
    (bt_lo := 1 / 9) (B0 := xiStar) (r := r) (Mt := Mt) (Nt := Nt) (v0 := v0) (by norm_num)
    hξ.le hr hv0 hv01
  have hπ := Real.pi_pos
  set vc : ℝ := 2 * π * Real.tanh (π / 9) with hvcdef
  have hvc : 0 < vc := by
    have := tanh_pos_of_pos (show 0 < π / 9 by positivity)
    positivity
  set Mc : ℝ := 48 * π with hMcdef
  have hMc : 0 < Mc := by positivity
  have hCb0 : 0 ≤ tipCbound r Mt Nt := by
    have h1 := (hTU 1 0 (by norm_num) le_rfl le_rfl (by norm_num)).1
    exact tipCbound_nonneg h1
  set D3m : ℝ := Cc + tipCbound r Mt Nt + (E1 + 10 * π) with hD3mdef
  have hD3m : 0 ≤ D3m := by positivity
  set D2m : ℝ := 6 / v0 ^ 2 * (B1 + S1) + K' * (72 / 1000) with hD2mdef
  have hD2m : 0 ≤ D2m := by positivity
  obtain ⟨t, c0, ht0, ht5, hc0, ht2, htζ, hfin⟩ :=
    finish_fixed (vc := vc) (Mc := Mc) (ζ0 := ζA) hvc hMc hζA hD3m hD2m hcbox
  set m : ℕ := ⌈max 1 PA⌉₊ with hmdef
  have hm : max 1 PA ≤ (m : ℝ) := Nat.le_ceil _
  set Qc : ℝ := (2 + (√vc / 2 * t / 2)⁻¹) / (1 - 1 / 4) with hQc
  have hQc0 : 0 ≤ Qc := by positivity
  set KE : ℝ := (2 + 11 / 4 * lEdgeC Δ0) * CW with hKE
  have hKE0 : 0 ≤ KE := by have := lEdgeC_pos hΔ0; positivity
  refine ⟨2 * CA * Qc ^ m, c0, t ^ 2, by positivity, hc0, by positivity, ?_⟩
  intro a N μ j Φ Δ κ' Em Eh Sm b' ha hN6 hN1 hμ hNμ hΦ hΔdef hΔlo hΔhi hκ' hW hbd
  subst hΔdef
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔ
  have ha0 : 0 < a := by linarith
  have hΔpos : 0 < Δ := lt_of_lt_of_le hΔ0 hΔlo
  have hΔ0' : 0 ≤ Δ := hΔpos.le
  have hΔ2 : Δ ≤ 2 / 25 := by linarith
  have hκL : kLo ≤ κ' := hκ'.1
  have hκ2 : 0 < κ' - 2 * Δ := by unfold kLo at hκL; linarith
  have hbt3 : 3 / 20 < btOf κ' Δ := boxBtOf_gt_three_twentieths hκL hΔhi
  have hbt0 : 0 < btOf κ' Δ := by linarith
  have hbt19 : 1 / 9 ≤ btOf κ' Δ := by linarith
  have hbtx : btOf κ' Δ ≤ xiStar := edgeBtOf_le_xiStar (by unfold kLo at hκL; linarith) hΔ0' hκ'.2
  set bt : ℝ := btOf κ' Δ with hbtdef
  have hAle : aOfBt bt ≤ 1 := aOfBt_le_one hbt0 hbtx
  have hAge : 1 / 9 ≤ aOfBt bt := aOfBt_ge_ninth hbt19
  obtain ⟨hH, hc3n⟩ := hTU (aOfBt bt) Δ hAge hAle hΔ0' (by linarith)
  -- the transported data
  obtain ⟨Y, hY, hlam⟩ := hW.loss
  set F : Fam := Fm Δ with hF
  have hWnn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ F.edgeW s := fun s hs =>
    (norm_nonneg _).trans (hW.wiener s hs 1 (by simp))
  obtain ⟨hmeasT, hintT, hσ⟩ := box_sigma_transport (F := F) (Δ := Δ) (κ' := κ') (cbox := cbox)
    (Y := Y) (Eh := Eh) (Sm := Sm) hΔpos hΔhi hκ' hW.Wm hWnn hW.Eh_meas hW.Eh_int hW.Wint hY hlam
    hW.cert
  have hL1 := transEh_L1_le (F := F) (Δ := Δ) (κ' := κ') (Y := Y) (Eh := Eh) hΔpos hΔhi hκ' hW.Wm hWnn
    hW.Eh_int hW.Wint hY hlam
  have hEm'' := isEdgeMaj_transport (F := F) hΔpos hΔhi hκ' hW.wiener hW.edgeMaj
  have hdom : ∀ s ∈ Ioo (0 : ℝ) 1, max (Em s + 2 * F.edgeW s * lEdgeC Δ *
      (edgeU (AOf kappaStar Δ) s - edgeU (AOf κ' Δ) s)) (F.edgeW s - gammaK) - (F.edgeH s).re ≤
      transEh F Δ κ' Eh s := by
    intro s hs
    rw [transEh_of_mem F Δ κ' Eh hs]
    have hX := (transX_bounds hΔpos hΔhi hκ' hs (hWnn s hs)).1
    have hXe : transX F Δ κ' s = 2 * F.edgeW s * lEdgeC Δ *
        (edgeU (AOf kappaStar Δ) s - edgeU (AOf κ' Δ) s) := by simp [transX, edgeWi, hs]
    rw [← hXe]
    have h1 := hW.Eh_dom s hs
    have h2 : max (Em s + transX F Δ κ' s) (F.edgeW s - gammaK) ≤
        max (Em s) (F.edgeW s - gammaK) + transX F Δ κ' s := by
      refine max_le (by linarith [le_max_left (Em s) (F.edgeW s - gammaK)]) ?_
      linarith [le_max_right (Em s) (F.edgeW s - gammaK)]
    linarith
  have hSlit := isSlitMajCauchy_mono F hΔ0' hκ'.2 hW.slitMaj
  have hsym := hSym hΔlo hΔhi hEm'' hdom hSlit
  -- the circle base
  have hCapE : ∀ u : ℝ, 0 < u → |transEh F Δ κ' Eh (edgeS bt u)| ≤ KE * (1 + |u|) := by
    intro u hu
    obtain ⟨hs0, hs1, hsu, -⟩ := zetaB_tendsto_edge_quarter hbt0 hu
    have hs : edgeS bt u ∈ Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
    rw [transEh_of_mem F Δ κ' Eh hs]
    obtain ⟨hX0, -, hX2⟩ := transX_bounds hΔpos hΔhi hκ' hs (hWnn _ hs)
    have hC := lEdgeC_le hΔ0 hΔlo
    have hWs := hW.Wgrow (A := aOfBt bt) (by unfold aOfBt; positivity) _ hs
    have hsu' : edgeU (aOfBt bt) (edgeS bt u) = u := hsu
    rw [hsu'] at hWs
    have hWn := hWnn _ hs
    have hu1 : 0 ≤ 1 + |u| := by positivity
    rw [abs_of_pos hu]
    have h1 : |Eh (edgeS bt u) + transX F Δ κ' (edgeS bt u)| ≤ 2 * F.edgeW (edgeS bt u) +
        11 / 4 * (lEdgeC Δ * F.edgeW (edgeS bt u)) :=
      (abs_add_le _ _).trans (by
        rw [abs_of_nonneg hX0]
        linarith [hW.Eh_W _ hs])
    have h2 : 2 * F.edgeW (edgeS bt u) + 11 / 4 * (lEdgeC Δ * F.edgeW (edgeS bt u)) ≤
        (2 + 11 / 4 * lEdgeC Δ0) * F.edgeW (edgeS bt u) := by
      have := mul_le_mul_of_nonneg_right hC hWn
      nlinarith
    have h3 : (2 + 11 / 4 * lEdgeC Δ0) * F.edgeW (edgeS bt u) ≤
        (2 + 11 / 4 * lEdgeC Δ0) * (CW * (1 + u)) :=
      mul_le_mul_of_nonneg_left hWs (by have := lEdgeC_pos hΔ0; positivity)
    calc |Eh (edgeS bt u) + transX F Δ κ' (edgeS bt u)| ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ _ := h3
      _ = KE * (1 + u) := by rw [hKE]; ring
  have hD : CircleBase κ' a N μ j Φ (transEh F Δ κ' Eh) Sm KS KE :=
    ⟨ha, hN6, hN1, hμ, hNμ, hΔ2, hκ2, hΦ, hW.Sm_meas, hmeasT, hKS,
      hKE0, fun x hx => hW.Sm_lin hbt19 x hx, fun u hu => hCapE u hu⟩
  -- the circle bound
  have hvc' : vc ≤ 2 * π * Real.tanh (π * bt) :=
    mul_le_mul_of_nonneg_left (tanh_pi_ninth_le hbt19) (by positivity)
  have hM' : 24 * π * (1 + aOfBt bt) ≤ Mc := by
    rw [hMcdef]; nlinarith only [mul_nonneg hπ.le (sub_nonneg.2 hAle)]
  have hρ : 0 < t ^ 2 := by positivity
  have hρbt : 2 * t ^ 2 < bt := by nlinarith
  have hρζ : √Mc * √(t ^ 2) ≤ ζA := by rw [Real.sqrt_sq ht0.le]; exact htζ
  have hσ0 : 0 ≤ circleSigma bt Δ Sm (transEh F Δ κ' Eh) := by linarith
  have h1 := hA (vc := vc) (Mc := Mc) (ρ := t ^ 2) (m := m) hD hsym hbt19 hbtx hH hB1 hW.Sm_int hintT
    hW.Sm_tip hvc hvc' hM' hρ ht2 hρbt hρζ hσ0 hm hbd
  rw [Real.sqrt_sq ht0.le] at h1
  -- the exponent
  have hD3 : 0 ≤ circleD3 r Mt Nt bt Δ (transEh F Δ κ' Eh) := by
    unfold circleD3
    have h2 : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, |transEh F Δ κ' Eh s| :=
      integral_nonneg fun _ => abs_nonneg _
    exact add_nonneg (add_nonneg (norm_nonneg _) hCb0) h2
  have hD3le : circleD3 r Mt Nt bt Δ (transEh F Δ κ' Eh) ≤ D3m := by
    unfold circleD3
    rw [hD3mdef]
    linarith [hc3n, hL1, hW.Eh_L1]
  have hD2 : 0 ≤ circleD2 v0 B1 K' Δ Sm := by
    unfold circleD2
    have h2 : 0 ≤ ∫ v in Ioo (0 : ℝ) 1, |Sm v| / v ^ 2 :=
      integral_nonneg fun v => by positivity
    positivity
  have hD2le : circleD2 v0 B1 K' Δ Sm ≤ D2m := by
    unfold circleD2
    rw [hD2mdef]
    have e1 : (∫ v in Ioo (0 : ℝ) 1, |Sm v| / v ^ 2) = ∫ v in Ioo (0 : ℝ) 1, Sm v / v ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioo (fun v hv => by
        show |Sm v| / v ^ 2 = Sm v / v ^ 2
        rw [abs_of_nonneg (hW.Sm_nn v hv)])
    rw [e1]
    have h3 : 6 / v0 ^ 2 * (B1 + ∫ v in Ioo (0 : ℝ) 1, Sm v / v ^ 2) ≤ 6 / v0 ^ 2 * (B1 + S1) :=
      mul_le_mul_of_nonneg_left (by linarith [hW.Sm_L1]) (by positivity)
    nlinarith
  have hexp := hfin (a := a) (D3 := circleD3 r Mt Nt bt Δ (transEh F Δ κ' Eh))
    (D2 := circleD2 v0 B1 K' Δ Sm) (σ := circleSigma bt Δ Sm (transEh F Δ κ' Eh)) ha0.le hD3 hD3le hD2
    hD2le hσ
  have hM0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
  have hpre := prefactor_le_a_pow (a := a) (N := N) (μ := μ) ha hNμ
  refine h1.trans ?_
  have h4 : CA * (((N : ℕ) : ℝ) ^ 2 * ((μ : ℕ) : ℝ) * a ^ 2 * Real.log (2 + a) *
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Qc ^ m ≤
      CA * (2 * a ^ 6 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Qc ^ m := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCA.le) (by positivity)
    exact mul_le_mul_of_nonneg_right hpre hM0
  have h5 := mul_le_mul h4 hexp (Real.exp_pos _).le (by positivity)
  refine h5.trans (le_of_eq ?_)
  ring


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



theorem box_tip_all_disc (E : SpinZEnclosures) :
    ∃ C c R : ℝ, 0 < C ∧ 0 < c ∧ 0 < R ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ} {b' : ℂ},
        100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → SpinTestClass a Φ →
        Δ = (j : ℝ) / (2 * a) → 1 / 20000 ≤ Δ → Δ ≤ 72 / 1000 →
        κ' ∈ Icc kLo kappaStar →
        ‖b' - ((btOf κ' Δ : ℝ) : ℂ)‖ ≤ R / 4 →
        ‖tipRow a Φ N μ j Δ b'‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C1, c1, R1, hC1, hc1, hR1, h1⟩ := box_tip_k42_disc E
  obtain ⟨C2, c2, R2, hC2, hc2, hR2, h2⟩ := box_tip_k43_disc E
  refine ⟨C1 + C2, min c1 c2, min R1 R2, by positivity, lt_min hc1 hc2, lt_min hR1 hR2, ?_⟩
  intro a N μ j Φ Δ κ' b' ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' hb'
  have ha0 : 0 < a := by linarith
  have hI : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
  have hpa : 0 ≤ a ^ 6 := by positivity
  rcases le_total Δ (38 / 10000) with hs | hs
  · refine (h1 ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hs hκ' (hb'.trans (by have := min_le_left R1 R2; linarith))).trans ?_
    have e : Real.exp (-(c1 * a)) ≤ Real.exp (-(min c1 c2 * a)) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left c1 c2])
    have : C1 * a ^ 6 * Real.exp (-(c1 * a)) ≤ (C1 + C2) * a ^ 6 * Real.exp (-(min c1 c2 * a)) := by
      gcongr
      linarith
    exact mul_le_mul_of_nonneg_right this hI
  · refine (h2 ha hN6 hN1 hμ hNμ hΦ hΔ hs hΔ1 hκ' (hb'.trans (by have := min_le_right R1 R2; linarith))).trans ?_
    have e : Real.exp (-(c2 * a)) ≤ Real.exp (-(min c1 c2 * a)) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_right c1 c2])
    have : C2 * a ^ 6 * Real.exp (-(c2 * a)) ≤ (C1 + C2) * a ^ 6 * Real.exp (-(min c1 c2 * a)) := by
      gcongr
      linarith
    exact mul_le_mul_of_nonneg_right this hI



/-! ### Section 2: range (ii) -/

lemma kLo_le_kappaStar : kLo ≤ kappaStar := by
  unfold kLo kappaStar xiStar
  have h1 : (0.88 : ℝ) < Real.arsinh 1 := arsinh_one_gt_088
  have hpi : π < 3.15 := Real.pi_lt_d2
  have h2 : (0.27 : ℝ) < Real.arsinh 1 / π := by
    rw [lt_div_iff₀ Real.pi_pos]; linarith
  nlinarith

lemma measurableSet_l6RegII (K1 ρ a T : ℝ) : MeasurableSet (l6RegII K1 ρ a T) := by
  have hn : Measurable (fun p : ℝ × ℝ => (((round (p.1 - p.2)).natAbs : ℕ) : ℝ)) :=
    measurable_natAbs_round_sub
  have hsq : Measurable (fun p : ℝ × ℝ => Real.sqrt (min p.1 p.2 / (2 * a))) := by fun_prop
  have hEq : l6RegII K1 ρ a T =
      {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 < T} ∩
      {p : ℝ × ℝ | 2 ≤ p.1 + p.2} ∩ {p : ℝ × ℝ | ρ < Real.sqrt (min p.1 p.2 / (2 * a))} ∩
      {p : ℝ × ℝ | 1 / 20000 < (((round (p.1 - p.2)).natAbs : ℕ) : ℝ) / (2 * a)} ∩
      {p : ℝ × ℝ | (((round (p.1 - p.2)).natAbs : ℕ) : ℝ) / (2 * a) ≤ 72 / 1000} := by
    ext p
    simp only [l6RegII, Set.mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [hEq]
  exact (((((measurableSet_le measurable_const (measurable_fst.add measurable_snd)).inter
    (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)).inter
    (measurableSet_le measurable_const (measurable_fst.add measurable_snd))).inter
    (measurableSet_lt measurable_const hsq)).inter
    (measurableSet_lt measurable_const (hn.div_const _))).inter
    (measurableSet_le (hn.div_const _) measurable_const)

/-- **Range (ii) of Lemma L.6 (proved from `box_tip_all_disc`).**  For every `ρ` and `K₁ > 0` the
absolute mass of `H_n = nuTildeHn a Φ (6K) (3K)` against `dν̃_V` on `l6RegII K1 ρ a T`
(`5·10⁻⁵ < Δ = j/(2a) ≤ 0.072`, `l6Low ≤ t < T`) is `O(a^{-20}) M[Φ]`, for `T` in the window
`|T - κ_* a| ≤ C_T a^{1/3}`. -/
theorem l6_rangeII (E : SpinZEnclosures) {CT K1 ρ : ℝ} (hK1 : 0 < K1) :
    L6RangeII CT K1 ρ := by
  set CT' : ℝ := max CT 0 with hCT'def
  have hCT0 : 0 ≤ CT' := le_max_right _ _
  obtain ⟨C, c, R, hC, hc, hR, hbox⟩ := box_tip_all_disc E
  obtain ⟨a1, ha1, hK⟩ := l6_eventually_K
  obtain ⟨a2, ha2, hwin⟩ := l6_window hCT0
  obtain ⟨a3, ha3, hexp⟩ := l6_exp_pow_le 29 hc
  set θ : ℝ := 3 * R / 20 with hθdef
  have hθ : 0 < θ := by positivity
  obtain ⟨a4, ha4, hsm⟩ := l6_window_small (K1 := K1) (CT := CT') hK1.le hθ
  refine ⟨max (max a1 a2) (max a3 a4), 1792 * π ^ 4 * C, by positivity, ?_⟩
  intro a ha T hTw Φ hΦ
  have ha1' : a1 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha2' : a2 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have ha3' : a3 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have ha4' : a4 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  have ha100 : (100 : ℝ) ≤ a := le_trans ha1 ha1'
  have ha0 : 0 < a := by linarith
  have ha1le : (1 : ℝ) ≤ a := by linarith
  have hA2 : (2 : ℝ) ≤ a := by linarith
  obtain ⟨hK1N, h9⟩ := hK a ha1'
  have hTw' : |T - kappaStar * a| ≤ CT' * a ^ ((1 : ℝ) / 3) :=
    hTw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha0.le _))
  obtain ⟨hT0, hT2⟩ := hwin a ha2' T hTw'
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha1le
  set t : ℝ := a ^ ((1 : ℝ) / 3) with htdef
  set s : ℝ := (Real.log a) ^ ((1 : ℝ) / 3) with hsdef
  have ht3 : t ^ 3 = a := l6_cube_root ha0.le
  have ht0 : 0 ≤ t := Real.rpow_nonneg ha0.le _
  have hL2 : (Real.log a) ^ ((2 : ℝ) / 3) = s ^ 2 := l6_rpow_two_thirds hlog0
  have hLow : l6Low K1 a = kappaStar * a - K1 * t * s ^ 2 := by
    unfold l6Low
    rw [hL2, ← htdef]
  have hsm' : K1 * s ^ 2 + CT' ≤ θ * t ^ 2 := hsm a ha4'
  have hWθ : (K1 * s ^ 2 + CT') * t ≤ θ * a := by
    calc (K1 * s ^ 2 + CT') * t ≤ θ * t ^ 2 * t := mul_le_mul_of_nonneg_right hsm' ht0
      _ = θ * t ^ 3 := by ring
      _ = θ * a := by rw [ht3]
  have hM0 : 0 ≤ ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have hΦc : Continuous (spinEvalT Φ) := continuous_spinEvalT hΦ
  set M : ℝ := ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) with hMdef
  set Bnd : ℝ := C * a ^ 6 * Real.exp (-(c * a)) * M with hBnd
  have hBnd0 : 0 ≤ Bnd := by rw [hBnd]; positivity
  have hNμ : (((6 * nuTildeK a : ℕ) : ℝ) + ((3 * nuTildeK a : ℕ) : ℝ)) ≤ a := by
    push_cast; linarith
  have hS2 : l6RegII K1 ρ a T ⊆ {p : ℝ × ℝ | 2 ≤ p.1 + p.2} := fun p hp => hp.2.2.1
  have hST : l6RegII K1 ρ a T ⊆ {p : ℝ × ℝ | p.1 + p.2 < T} := fun p hp => hp.2.1
  have key := l6_transfer (a := a) (T := T) hA2 hT0 (N := 6 * nuTildeK a) (μ := 3 * nuTildeK a)
    hΦc (measurableSet_l6RegII K1 ρ a T) hST hS2 hBnd0 (fun J E hJE hET hmem => by
      have hmem0 := hmem
      simp only [l6RegII, Set.mem_ofPred_eq] at hmem0
      obtain ⟨hlow, _, h2, _, hΔ20k, hΔ72⟩ := hmem0
      have hsumE : (sliceMap J E).1 + (sliceMap J E).2 = E := by
        simp only [sliceMap]; ring
      have hm0 : 0 ≤ (E - |(J : ℝ)|) / 2 := by linarith
      have hminEq : min (sliceMap J E).1 (sliceMap J E).2 = (E - |(J : ℝ)|) / 2 := by
        simp only [sliceMap]
        rcases abs_cases (J : ℝ) with ⟨habs, hJnn⟩ | ⟨habs, hJneg⟩
        · rw [habs]; exact min_eq_right (by linarith)
        · rw [habs]
          have e : (E - -(J : ℝ)) / 2 = (E + (J : ℝ)) / 2 := by ring
          rw [e]; exact min_eq_left (by linarith)
      have hnat : (round ((sliceMap J E).1 - (sliceMap J E).2)).natAbs = J.natAbs := by
        have h1 : (sliceMap J E).1 - (sliceMap J E).2 = (J : ℝ) := by
          simp only [sliceMap]; ring
        rw [h1, round_intCast]
      have hDj : ((J.natAbs : ℕ) : ℝ) = |(J : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [hnat, hDj] at hΔ20k hΔ72
      set x : ℝ := |(J : ℝ)| with hxdef
      have hx0 : 0 ≤ x := abs_nonneg _
      set Δ : ℝ := (J.natAbs : ℝ) / (2 * a) with hΔdef
      have hΔx : Δ = x / (2 * a) := by rw [hΔdef, hDj]
      have hΔ0 : 0 ≤ Δ := by rw [hΔx]; positivity
      have hΔ20k' : 1 / 20000 ≤ Δ := by rw [hΔx]; exact hΔ20k.le
      have hΔ72' : Δ ≤ 72 / 1000 := by rw [hΔx]; exact hΔ72
      set b : ℝ := Real.sqrt ((E - x) / 2 / (2 * a)) with hbdef
      have hb0 : 0 ≤ b := Real.sqrt_nonneg _
      have hb2 : b ^ 2 = (E - x) / 2 / (2 * a) :=
        Real.sq_sqrt (div_nonneg hm0 (by positivity))
      have hElow : kappaStar * a - K1 * t * s ^ 2 ≤ E := by
        rw [hsumE] at hlow; rw [← hLow]; exact hlow
      have hEup : E - kappaStar * a ≤ CT' * t := by
        have := (abs_le.1 hTw').2
        linarith
      have hEabs : |E - kappaStar * a| ≤ (K1 * s ^ 2 + CT') * t := by
        have e1 : (K1 * s ^ 2 + CT') * t = K1 * t * s ^ 2 + CT' * t := by ring
        have f1 : 0 ≤ CT' * t := mul_nonneg hCT0 ht0
        have f2 : 0 ≤ K1 * t * s ^ 2 := mul_nonneg (mul_nonneg hK1.le ht0) (sq_nonneg s)
        rw [abs_le]
        constructor <;> linarith
      have hEθ : |E - kappaStar * a| ≤ θ * a := hEabs.trans hWθ
      have hEθ' := abs_le.1 hEθ
      have hkL : kLo ≤ kappaStar := kLo_le_kappaStar
      have hκΔ0 : 0 ≤ kappaStar - 2 * Δ := by unfold kLo at hkL; linarith
      set bt : ℝ := btOf kappaStar Δ with hbtdef
      have hbt3 : 3 / 20 < bt := boxBtOf_gt_three_twentieths hkL (by linarith)
      have hbt0 : 0 < bt := by linarith
      have hbt2 : bt = Real.sqrt ((kappaStar - 2 * Δ) / 4) := by
        rw [hbtdef]; unfold btOf; rw [max_eq_right hκΔ0]
      have hbt2' : bt ^ 2 = (kappaStar - 2 * Δ) / 4 := by
        rw [hbt2]; exact Real.sq_sqrt (by linarith)
      have hdiff : b ^ 2 - bt ^ 2 = (E - kappaStar * a) / (4 * a) := by
        rw [hb2, hbt2', hΔx]; field_simp; ring
      have hprod : |b - bt| * (b + bt) = |(E - kappaStar * a) / (4 * a)| := by
        rw [← hdiff, ← abs_of_nonneg (add_nonneg hb0 hbt0.le), ← abs_mul]
        congr 1; ring
      have hwin1 : |b - bt| * (3 / 20) ≤ θ / 4 := by
        have h1 : |b - bt| * (3 / 20) ≤ |b - bt| * (b + bt) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        rw [hprod, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * a)] at h1
        refine h1.trans ?_
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hwin : |b - bt| ≤ R / 4 := by
        have h2 : |b - bt| * (3 / 20) ≤ (R / 4) * (3 / 20) := by rw [hθdef] at hwin1; linarith
        exact le_of_mul_le_mul_right h2 (by norm_num)
      have hbR : ‖(b : ℂ) - ((btOf kappaStar Δ : ℝ) : ℂ)‖ ≤ R / 4 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hwin
      have hfx := hbox (a := a) (N := 6 * nuTildeK a) (μ := 3 * nuTildeK a) (j := J.natAbs)
        (Φ := Φ) (Δ := Δ) (κ' := kappaStar) (b' := (b : ℂ)) ha100 (dvd_mul_right 6 _) (by omega)
        (by omega) hNμ hΦ hΔdef hΔ20k' hΔ72' ⟨hkL, le_rfl⟩ hbR
      rw [norm_tipRow] at hfx
      have hlc : (spinLC Δ (b : ℂ)).re = spinL Δ b := spinLC_ofReal hΔ0 hb0
      rw [hlc, h8F_eq_shift_real ha0 hΦ, Complex.norm_real, Real.norm_eq_abs] at hfx
      have hW := l6_weight_identity (a := a) (m := (E - x) / 2) (D := x) ha0 hm0 hx0
      rw [hΔx, hW] at hfx
      have hnu : nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E) =
          h8Shift a Φ (6 * nuTildeK a) (3 * nuTildeK a) J.natAbs b := by
        rw [nuTildeHn_spinEvalT, hnat, hminEq]
      have hexp_eq : 2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
          2 * π * Real.sqrt (2 * a * ((E - J) / 2)) =
          2 * π * (Real.sqrt (2 * a * ((E - x) / 2 + x)) +
            Real.sqrt (2 * a * ((E - x) / 2))) := by
        rcases abs_cases (J : ℝ) with ⟨habs, hJnn⟩ | ⟨habs, hJneg⟩
        · rw [hxdef, habs]
          have e1 : (E - (J : ℝ)) / 2 + (J : ℝ) = (E + (J : ℝ)) / 2 := by ring
          rw [e1]; ring
        · rw [hxdef, habs]
          have e1 : (E - -(J : ℝ)) / 2 + -(J : ℝ) = (E - (J : ℝ)) / 2 := by ring
          have e2 : (E - -(J : ℝ)) / 2 = (E + (J : ℝ)) / 2 := by ring
          rw [e1, e2]; ring
      rw [hexp_eq, hnu]
      exact hfx)
  -- the arithmetic
  have hceil : (⌈T⌉₊ : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one hT0.le).le
  have hP : 2 * (⌈T⌉₊ : ℝ) + 1 ≤ 7 * a := by linarith
  have hTT : T * T ≤ 4 * a ^ 2 := by nlinarith
  have hq : a ^ 9 * Real.exp (-(c * a)) ≤ (a ^ 20)⁻¹ := by
    have h1 : a ^ 9 * Real.exp (-(c * a)) =
        (a ^ 29 * Real.exp (-c * a)) * (a ^ 20)⁻¹ := by
      rw [show (29 : ℕ) = 9 + 20 from rfl, pow_add, neg_mul]
      field_simp
    rw [h1]
    exact mul_le_of_le_one_left (by positivity) (hexp a ha3')
  have hE0 := (Real.exp_pos (-(c * a))).le
  have hnum : 64 * π ^ 4 * T * Bnd * T * (2 * (⌈T⌉₊ : ℝ) + 1) ≤
      1792 * π ^ 4 * C * (a ^ 20)⁻¹ * M := by
    have hX : 0 ≤ Real.exp (-(c * a)) := hE0
    calc 64 * π ^ 4 * T * Bnd * T * (2 * (⌈T⌉₊ : ℝ) + 1)
        = (64 * π ^ 4 * Bnd) * (T * T) * (2 * (⌈T⌉₊ : ℝ) + 1) := by ring
      _ ≤ (64 * π ^ 4 * (C * a ^ 6 * Real.exp (-(c * a)) * M)) * (4 * a ^ 2) * (7 * a) := by
          rw [hBnd]; gcongr
      _ = 1792 * π ^ 4 * C * M * (a ^ 9 * Real.exp (-(c * a))) := by ring
      _ ≤ 1792 * π ^ 4 * C * M * (a ^ 20)⁻¹ :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 1792 * π ^ 4 * C * (a ^ 20)⁻¹ * M := by ring
  exact key.trans (ENNReal.ofReal_le_ofReal hnum)


/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6_rangeII' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l6_rangeII

/-! ### Section 3: assembly from the low-energy input -/

/-- **`L6OutsideMissing` from the low-energy input alone.**  Ranges (i) (`l6_rangeI`), (ii)
(`l6_rangeII`), (iii) (`l6_rangeIII`) and (iv) (`l6_rangeIV`) hold for every `K₁ > 0` (range (iv) and
(iii) at the common `ρ` of `l6_rangeIII_iv`, range (ii) for every `ρ`), so the one `K₁` of
`L6OutsideMissing` is the `K₁` of the low-energy input. -/
theorem l6OutsideMissing_of_lowE (E : SpinZEnclosures) (CT : ℝ)
    (hLow : ∃ K1 : ℝ, 0 < K1 ∧ L6LowE K1) : L6OutsideMissing CT := by
  obtain ⟨K1, hK1, hL⟩ := hLow
  obtain ⟨ρ, hρ, hIV, hIII⟩ := l6_rangeIII_iv E
  exact ⟨K1, ρ, hK1, hρ, hIV, hL, l6_rangeII E hK1, hIII CT K1 hK1⟩

lemma l6OutsideBox_mono {CT CT' : ℝ} (h : CT ≤ CT') (hO : L6OutsideBox CT') : L6OutsideBox CT := by
  obtain ⟨K1, C1, hK1, hC1, a0, C, hC, hb⟩ := hO
  refine ⟨K1, C1, hK1, hC1, max a0 1, C, hC, fun a ha T hT Φ hΦ => ?_⟩
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
  have hpow : 0 ≤ a ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  exact hb a (le_trans (le_max_left _ _) ha) T
    (hT.trans (mul_le_mul_of_nonneg_right h hpow)) hΦ

/-- **Lemma L.6(a) from the low-energy input alone** (`l6_outside_of_missing` with
`l6OutsideMissing_of_lowE`). -/
theorem l6OutsideBox_of_lowE (E : SpinZEnclosures) (hLow : ∃ K1 : ℝ, 0 < K1 ∧ L6LowE K1)
    (CT : ℝ) : L6OutsideBox CT := by
  refine l6OutsideBox_mono (le_max_left CT 0) ?_
  exact l6_outside_of_missing E (le_max_right CT 0) (l6OutsideMissing_of_lowE E (max CT 0) hLow)

/-- **`SpinZL6Localisation` from the low-energy input alone.** -/
theorem spinZL6Localisation_of_lowE (E : SpinZEnclosures) (hLow : ∃ K1 : ℝ, 0 < K1 ∧ L6LowE K1) :
    SpinZL6Localisation :=
  spinZL6Localisation_of_outsideBox (l6OutsideBox_of_lowE E hLow)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_all_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms box_tip_all_disc

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6OutsideMissing_of_lowE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l6OutsideMissing_of_lowE

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6OutsideBox_of_lowE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l6OutsideBox_of_lowE

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZL6Localisation_of_lowE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZL6Localisation_of_lowE

end FormalResearch.ModularBootstrap.Spin.SpinZ
