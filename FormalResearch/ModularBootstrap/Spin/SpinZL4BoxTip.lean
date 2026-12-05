module

public import FormalResearch.ModularBootstrap.Spin.SpinZL4BoxSigma
public import FormalResearch.ModularBootstrap.Spin.SpinZL6ScaledFull
public import FormalResearch.ModularBootstrap.Spin.SpinZL6CircleBox
public import FormalResearch.ModularBootstrap.Spin.SpinZL6CirclePoly

/-!
# SPIN-Z Part L (L7f): the averaged tip bound at `κ'` for a box symbol (Lemma L.4(b))

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Theorem L.4 (`spinnotes:L4`),
case (b), `κ' ∈ (0.24, κ_*)`: "place the tip at `b_tip = b'` (`κ_loc = κ'`, `b_t > 0.15`) and apply
`spinnotes:L3a` with the polynomial box symbol" together with `12 C₁^eff(κ', Δ') ≤ -c_box`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- **Exponent bookkeeping at a fixed radius.**  For `D₃ ≤ D₃ᵐ`, `D₂ ≤ D₂ᵐ`, `σ ≥ c₀ > 0` there is a
radius `t = √ρ` (depending only on `v_c, M_c, ζ₀, D₃ᵐ, D₂ᵐ, c₀`) and `c > 0` with
`B Q^m exp(a(D₃(√M_c t)³ + D₂(√M_c t)²) - a σ η (3/4)) ≤ B Q^m exp(-c a)`, `η = (√v_c/2) t/2`. -/
lemma finish_fixed {vc Mc ζ0 D3m D2m c0 : ℝ} (hvc : 0 < vc) (hMc : 0 < Mc) (hζ0 : 0 < ζ0)
    (hD3m : 0 ≤ D3m) (hD2m : 0 ≤ D2m) (hc0 : 0 < c0) :
    ∃ t c : ℝ, 0 < t ∧ t ≤ 1 / 5 ∧ 0 < c ∧ t ^ 2 ≤ vc / (64 * Mc) ∧ √Mc * t ≤ ζ0 ∧
      ∀ {a D3 D2 σ : ℝ}, 0 ≤ a → 0 ≤ D3 → D3 ≤ D3m → 0 ≤ D2 → D2 ≤ D2m → c0 ≤ σ →
        Real.exp (a * (D3 * (√Mc * t) ^ 3 + D2 * (√Mc * t) ^ 2) -
          a * σ * (√vc / 2 * t / 2) * (1 - 1 / 4)) ≤ Real.exp (-(c * a)) := by
  have hq : 0 < √Mc := Real.sqrt_pos.2 hMc
  have hsv : 0 < √vc := Real.sqrt_pos.2 hvc
  set q : ℝ := √Mc with hqdef
  set sv : ℝ := √vc with hsvdef
  set Qq : ℝ := D3m * q ^ 3 + D2m * q ^ 2 + 1 with hQq
  have hQpos : 0 < Qq := by positivity
  set t : ℝ := min (min (1 / 5) (c0 * sv * 3 / (32 * Qq))) (min (√(vc / (64 * Mc))) (ζ0 / q))
    with htdef
  have ht1 : 0 < c0 * sv * 3 / (32 * Qq) := by positivity
  have ht2 : 0 < √(vc / (64 * Mc)) := Real.sqrt_pos.2 (by positivity)
  have ht3 : 0 < ζ0 / q := by positivity
  have htpos : 0 < t := lt_min (lt_min (by norm_num) ht1) (lt_min ht2 ht3)
  have htle5 : t ≤ 1 / 5 := (min_le_left _ _).trans (min_le_left _ _)
  have htle1 : t ≤ c0 * sv * 3 / (32 * Qq) := (min_le_left _ _).trans (min_le_right _ _)
  have htle2 : t ≤ √(vc / (64 * Mc)) := (min_le_right _ _).trans (min_le_left _ _)
  have htle3 : t ≤ ζ0 / q := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t, t * c0 * sv * 3 / 32, htpos, htle5, by positivity, ?_, ?_, ?_⟩
  · have := pow_le_pow_left₀ htpos.le htle2 2
    rwa [Real.sq_sqrt (by positivity)] at this
  · have := mul_le_mul_of_nonneg_left htle3 hq.le
    rwa [mul_div_cancel₀ _ hq.ne'] at this
  · intro a D3 D2 σ ha hD3 hD3le hD2 hD2le hσ
    apply Real.exp_le_exp.2
    have h32 : t * (32 * Qq) ≤ c0 * sv * 3 := (le_div_iff₀ (by positivity)).1 htle1
    have htQ : t * Qq ≤ c0 * sv * 3 / 32 := by linarith
    have ht1' : t ≤ 1 := by linarith
    have hq3 : 0 ≤ q ^ 3 * t ^ 2 := by positivity
    have e1 : D3 * (q * t) ^ 3 ≤ D3m * q ^ 3 * t ^ 2 := by
      have h1 : (q * t) ^ 3 ≤ q ^ 3 * t ^ 2 := by
        have : (q * t) ^ 3 = q ^ 3 * t ^ 2 * t := by ring
        rw [this]
        exact mul_le_of_le_one_right hq3 ht1'
      calc D3 * (q * t) ^ 3 ≤ D3 * (q ^ 3 * t ^ 2) := mul_le_mul_of_nonneg_left h1 hD3
        _ ≤ D3m * (q ^ 3 * t ^ 2) := mul_le_mul_of_nonneg_right hD3le hq3
        _ = D3m * q ^ 3 * t ^ 2 := by ring
    have e2 : D2 * (q * t) ^ 2 ≤ D2m * q ^ 2 * t ^ 2 := by
      calc D2 * (q * t) ^ 2 = D2 * (q ^ 2 * t ^ 2) := by ring
        _ ≤ D2m * (q ^ 2 * t ^ 2) := mul_le_mul_of_nonneg_right hD2le (by positivity)
        _ = D2m * q ^ 2 * t ^ 2 := by ring
    have e3 : D3 * (q * t) ^ 3 + D2 * (q * t) ^ 2 ≤ t * (c0 * sv * 3 / 32) := by
      have h4 : t ^ 2 * (D3m * q ^ 3 + D2m * q ^ 2) ≤ t ^ 2 * Qq :=
        mul_le_mul_of_nonneg_left (by rw [hQq]; linarith) (by positivity)
      have h5 : t ^ 2 * Qq = t * (t * Qq) := by ring
      have h6 : t * (t * Qq) ≤ t * (c0 * sv * 3 / 32) := mul_le_mul_of_nonneg_left htQ htpos.le
      nlinarith [e1, e2, h4, h5, h6]
    have e4 : a * σ * (sv / 2 * t / 2) * (1 - 1 / 4) ≥ a * c0 * (sv / 2 * t / 2) * (1 - 1 / 4) := by
      have : 0 ≤ a * (sv / 2 * t / 2) * (1 - 1 / 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hσ this]
    have e5 := mul_le_mul_of_nonneg_left e3 ha
    nlinarith [e4, e5]

/-! ### Section 2: the witness bundle -/

/-- **The witness data at `κ_*` for a box symbol** (one `Δ`): the objects the enclosures provide
(`k2_*_clamped`, `k3_cover_clamped`) in the form the circle bound consumes.  Constants
`(cbox, E1, S1, B1, v0, KS, CW)` are the uniform parameters:

* edge: `Em` an edge majorant of `F` at `κ_*`, the unit-disc Wiener bound `‖P(q)‖ ≤ W`, `W` measurable
  (zeroed off `(0,1)`) with linear growth `W ≤ CW (1 + u_A(s))` for every `A ≥ 0`, an integrable
  measurable `Eh` dominating `max(Em, W - γ) - Re h`, `|Eh| ≤ 2W`, `‖Eh‖₁ ≤ E1`;
* slit: `Sm` a measurable Cauchy-radius majorant, `0 ≤ Sm`, integrable `Sm/v²` with `∫ ≤ S1`, the
  near-tip cap `Sm ≤ B1 v²` on `(0, v0]`, and the linear cap `|Sm(v(x))| ≤ KS (1 + |x|)`;
* the edge loss (`Y/8 ≤ 9/10`, `(2/π)∫ C_Δ W tanh(π u_0) ≤ Y`) and the endpoint certificate
  `12 C₁^orig(κ_*, Δ) + (2/π)∫ Eh + (2/π)∫ Sm/v² ≤ -cbox`. -/
structure BoxWitness (F : Fam) (Δ cbox E1 S1 B1 v0 KS CW : ℝ) (Em Eh Sm : ℝ → ℝ) : Prop where
  edgeMaj : IsEdgeMaj F kappaStar Δ Em
  wiener : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q : ℂ, ‖q‖ ≤ 1 → ‖F.edgeP s q‖ ≤ F.edgeW s
  Wm : Measurable (edgeWi F)
  Wgrow : ∀ {A : ℝ}, 0 ≤ A → ∀ s ∈ Ioo (0 : ℝ) 1, F.edgeW s ≤ CW * (1 + edgeU A s)
  Eh_meas : Measurable Eh
  Eh_int : IntegrableOn Eh (Ioo 0 1)
  Eh_dom : ∀ s ∈ Ioo (0 : ℝ) 1, max (Em s) (F.edgeW s - gammaK) - (F.edgeH s).re ≤ Eh s
  Eh_W : ∀ s ∈ Ioo (0 : ℝ) 1, |Eh s| ≤ 2 * F.edgeW s
  Eh_L1 : ∫ s in Ioo (0 : ℝ) 1, |Eh s| ≤ E1
  slitMaj : IsSlitMajCauchy F kappaStar Δ Sm
  Sm_meas : Measurable Sm
  Sm_nn : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Sm v
  Sm_int : IntegrableOn (fun v => Sm v / v ^ 2) (Ioo 0 1)
  Sm_L1 : ∫ v in Ioo (0 : ℝ) 1, Sm v / v ^ 2 ≤ S1
  Sm_tip : ∀ v ∈ Ioc (0 : ℝ) v0, |Sm v| ≤ B1 * v ^ 2
  Sm_lin : ∀ {κ' : ℝ}, 1 / 9 ≤ btOf κ' Δ → ∀ x : ℝ, btOf κ' Δ < x →
    |Sm (slitV (btOf κ' Δ) x)| ≤ KS * (1 + |x|)
  Wint : IntervalIntegrable (fun s => lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)) volume 0 1
  loss : ∃ Y : ℝ, 2 / π * (∫ s in (0 : ℝ)..1, lEdgeC Δ * F.edgeW s * Real.tanh (π * edgeU0 s)) ≤ Y ∧
    Y / 8 ≤ 9 / 10
  cert : szF12 kappaStar Δ + 2 / π * (∫ s in Ioo (0 : ℝ) 1, Eh s) +
    2 / π * (∫ v in Ioo (0 : ℝ) 1, Sm v / v ^ 2) ≤ -cbox

lemma lEdgeC_le {Δ0 Δ : ℝ} (hΔ0 : 0 < Δ0) (h : Δ0 ≤ Δ) : lEdgeC Δ ≤ lEdgeC Δ0 := by
  unfold lEdgeC
  have h1 : √Δ0 ≤ √Δ := Real.sqrt_le_sqrt h
  have h2 : 0 < √Δ0 := Real.sqrt_pos.2 hΔ0
  have : 4 / (3 * √Δ) ≤ 4 / (3 * √Δ0) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  linarith

/-! ### Section 3: the averaged tip bound at `κ'` -/

variable {Sym : ℝ → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop}
  {Grow : ℝ → ℝ → (ℝ × ℝ → ℝ) → ℕ → ℕ → ℕ → ℕ → ℂ → ℂ}
  {Srow Erow : ℝ → ℝ → (ℝ × ℝ → ℝ) → ℕ → ℕ → ℕ → ℕ → ℝ → ℂ}

set_option maxHeartbeats 1600000 in
/-- **`box_tip_bound` on a disc**: `box_tip_bound` with the evaluation point `b_t(κ', Δ)` replaced by
any `b'` with `‖b' - b_t(κ', Δ)‖ ≤ R/4`, `R = t²` the fixed radius of `finish_fixed`.  The proof
applies `tip_average_gen` at `b'` (the exponent does not depend on the point).  The point form
`box_tip_bound` is the corollary `b' = b_t`. -/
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


set_option maxHeartbeats 1600000 in
/-- **The tip bound for a box symbol at `κ'`** (`spinnotes:L4`(b), "place the tip at `b_tip = b'`
and apply `spinnotes:L3a`").  Let `BR` be a circle-bound instance with majorant predicate `Sym`
that holds for `(Em'', Eh'', Sm)` whenever `Em''` is an edge majorant of the family `Fm Δ`,
`Eh''` dominates `max(Em'', W - γ) - Re h` and `Sm` is a Cauchy slit majorant (`hSym`).  For the
uniform parameters of `BoxWitness` there are `C, c > 0` such that for `a ≥ 100`, `Φ ∈ SpinTestClass a`,
`Δ = j/(2a) ∈ [Δ₀, 0.072]`, `κ' ∈ [0.24, κ_*]` and a witness at `κ_*`,
`‖H_j(b_t(κ', Δ)) e^{12 a L_Δ}‖ ≤ C a⁶ e^{-c a} M[Φ]` for every shift pair `(N, μ)` with `6 ∣ N`, `1 ≤ μ`, `N + μ ≤ a`; the constant is uniform in
`(N, μ)` since `N² μ a² log(2+a) ≤ 2a⁶` (`prefactor_le_a_pow`). -/
theorem box_tip_bound (BR : BoxRows Sym Grow Srow Erow) {Fm : ℝ → Fam}
    {Δ0 cbox E1 S1 B1 v0 KS CW : ℝ} (hΔ0 : 0 < Δ0) (hcbox : 0 < cbox) (hE1 : 0 ≤ E1)
    (hS1 : 0 ≤ S1) (hB1 : 0 ≤ B1) (hv0 : 0 < v0) (hv01 : v0 ≤ 1) (hKS : 0 ≤ KS) (hCW : 0 ≤ CW)
    (hSym : ∀ {κ Δ : ℝ} {Em Eh Tm : ℝ → ℝ}, Δ0 ≤ Δ → Δ ≤ 0.072 → IsEdgeMaj (Fm Δ) κ Δ Em →
      (∀ s ∈ Ioo (0 : ℝ) 1, max (Em s) ((Fm Δ).edgeW s - gammaK) - ((Fm Δ).edgeH s).re ≤ Eh s) →
      IsSlitMajCauchy (Fm Δ) κ Δ Tm → Sym κ Δ Em Eh Tm) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ} {Em Eh Sm : ℝ → ℝ},
        100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → SpinTestClass a Φ →
        Δ = (j : ℝ) / (2 * a) → Δ0 ≤ Δ → Δ ≤ 0.072 →
        κ' ∈ Icc kLo kappaStar → BoxWitness (Fm Δ) Δ cbox E1 S1 B1 v0 KS CW Em Eh Sm →
        ‖tipRow a Φ N μ j Δ ((btOf κ' Δ : ℝ) : ℂ)‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, c, R, hC, hc, hR, h⟩ := box_tip_bound_disc BR (Fm := Fm) (Δ0 := Δ0) (cbox := cbox)
    (E1 := E1) (S1 := S1) (B1 := B1) (v0 := v0) (KS := KS) (CW := CW) hΔ0 hcbox hE1 hS1 hB1 hv0 hv01
    hKS hCW hSym
  refine ⟨C, c, hC, hc, fun {a N μ j Φ Δ κ' Em Eh Sm} ha hN6 hN1 hμ hNμ hΦ hΔ hΔlo hΔhi hκ' hW => ?_⟩
  exact h ha hN6 hN1 hμ hNμ hΦ hΔ hΔlo hΔhi hκ' hW (by rw [sub_self, norm_zero]; linarith)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_bound_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_bound_disc

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_bound

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.finish_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.finish_fixed

end FormalResearch.ModularBootstrap.Spin.SpinZ
