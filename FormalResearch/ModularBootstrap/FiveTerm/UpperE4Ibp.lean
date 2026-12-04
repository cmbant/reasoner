module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Amp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Comb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Decay
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpS5
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpAmpBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpAmpHol
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpC11Tail
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpFullLine
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpHankel

/-!
# General-weight IBP tail estimate, S5 decomposition, and Hankel link (`ctu:upper-transfer`, `cts:regI-vdC`)

Generalises `UpperIbpAmpBound`, `UpperIbpEdgeCont`, `UpperIbpAmpHol`, `UpperIbpC11Tail`, `UpperIbpFullLine`,
`UpperIbpS5`, and `UpperIbpHankel` to any `D : UpperDatum`:

* `edgePiecesOf D δ k lam a s₁ F`: `((1 / (virXPrime a).re ^ (D.prob.w - 1) : ℝ) : ℂ)` times the three real-line
  pieces of `∫ conj (upperAmpOf D δ F k (u + i/2)) e^{i lam φ(u; x')} du` split at `V(±s₁)`;
* `ampBOf_edge`: on the real edge `|s|, |a| < r`, `ampBOf D · (s + iσ)^{-1/2}` equals
  `((1 / (virXPrime a).re ^ (D.prob.w - 1) : ℝ) : ℂ) · conj (upperAmpOf D (V(s;a) + i/2)) · ∂_s V(s;a) · e^{-iψ s}`;
* `upperIbp_s5Of D`: `edgePiecesOf D = modelIntOf D + remIntOf D + E` for `k ≥ k₀(D)` with `‖E‖ ≤ C_R/λ² + C_E e^{-λ c}`
  and the horizontal-line and saddle bounds for `remIntOf D`;
* `upperIbp_hHankOf D`: connects `e3_comb_repOf D` to `edgePiecesOf D` with the exact same prefactor
  `√(2c/(3x)) e^{iπ/4}` as the Virasoro pipeline.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval
open FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.FineOrderSigned
open FormalResearch.Analysis.OscIbp FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.Upper.Hankel

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

noncomputable section

/-! ### 1. Definitions -/

/-- General-weight three real-line pieces of the C11 tail theorem, carrying the `1 / x'^{w - 1}` weight factor
so that `upperIbp_hHankOf D` has the exact same `√(2c/(3x)) e^{iπ/4}` prefactor as Virasoro. -/
def edgePiecesOf (D : UpperDatum) (δ k lam a s₁ : ℝ) (F : ℂ → ℂ) : ℂ :=
  ((1 / (virXPrime (a : ℂ)).re ^ (D.prob.w - 1) : ℝ) : ℂ) *
    ((∫ u in Iic (virVr a (-s₁)), starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((u : ℂ) + Complex.I / 2)) *
        Complex.exp (Complex.I * ((lam * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ))) +
      (∫ u in virVr a (-s₁)..virVr a s₁, starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((u : ℂ) + Complex.I / 2)) *
        Complex.exp (Complex.I * ((lam * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ))) +
      ∫ u in Ioi (virVr a s₁), starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((u : ℂ) + Complex.I / 2)) *
        Complex.exp (Complex.I * ((lam * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ)))

/-- General-weight full-line model integral on `Im s = s₁/2`. -/
def modelIntOf (D : UpperDatum) (δ k lam a ψ s₁ rs : ℝ) (F ψt : ℂ → ℂ) : ℂ :=
  ∫ x : ℝ, modelAmp (sigmaDelta δ a) ψ (ahat a ψ lam)
    (secC0 (ampBaOf D δ k F ψt a) (ahat a ψ lam))
    (secC1 (ampBaOf D δ k F ψt a) rs (ahat a ψ lam) (sigmaDelta δ a : ℂ))
    (secB1 (ampBaOf D δ k F ψt a) (ahat a ψ lam))
    ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x

/-- General-weight segment remainder integral on `Im s = s₁/2`. -/
def remIntOf (D : UpperDatum) (δ k lam a ψ s₁ rs : ℝ) (F ψt : ℂ → ℂ) : ℂ :=
  ∫ x in (-s₁)..s₁, remAmp (sigmaDelta δ a) ψ (ahat a ψ lam)
    (secRev (ampBaOf D δ k F ψt a) rs (ahat a ψ lam) (sigmaDelta δ a : ℂ))
    (secQodd (ampBaOf D δ k F ψt a) rs (ahat a ψ lam))
    ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x

/-- General-weight `s`-chart amplitude `g(s) = ampBOf D(s, a) · (s + iσ)^{-1/2} · e^{iψ s}`. -/
def ampGOf (D : UpperDatum) (δ k : ℝ) (F ψt : ℂ → ℂ) (a σ : ℝ) (s : ℂ) : ℂ :=
  ampBOf D δ k F ψt s (a : ℂ) * sqrtInvDown σ s * Complex.exp (Complex.I * ψt (a : ℂ) * s)

/-- Unweighted `s`-chart amplitude `((virXPrime a).re ^ (w - 1)) · ampGOf D`, matching `conj (upperAmpOf D) · V'`. -/
def ampGOfRaw (D : UpperDatum) (δ k : ℝ) (F ψt : ℂ → ℂ) (a σ : ℝ) (s : ℂ) : ℂ :=
  (((virXPrime (a : ℂ)).re ^ (D.prob.w - 1) : ℝ) : ℂ) * ampGOf D δ k F ψt a σ s

/-! ### 2. Real-edge amplitude decay, continuity, and `OscAmpBound` for `upperAmpOf D` -/

lemma upperAmpOf_eq_AampOf (D : UpperDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (F : ℂ → ℂ) (k : ℝ) (v : ℝ) :
    UpperE3.upperAmpOf D δ F k ((v : ℂ) + Complex.I / 2) =
      UpperE3.AampOf D δ F k ((v : ℂ) + Complex.I / 2) := by
  have hδ4 : δ < 1 / 4 := by linarith
  have hb : ((v : ℂ) + Complex.I / 2) ∈ bandUpper (1 / 16) := by
    change |((v : ℂ) + Complex.I / 2).im - 1 / 2| < 1 / 16; simp
  have hlt : ((v : ℂ) + Complex.I / 2).im < 1 / 2 + etaDelta δ := by
    have := (etaDelta_mem hδ0 hδ4).1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im, zero_add]
    linarith
  exact (UpperE3.AampOf_eq_upperAmpOf D hδ0 hδ1 hb hlt).symm

lemma differentiableOn_AampOf (D : UpperDatum) {ρ₀ δ : ℝ} (hρ₀ : 0 < ρ₀) (hδ0 : 0 < δ) (hδ40 : δ < 1 / 40)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (bandUpper (1 / 8))) {k : ℝ} (hk : 0 < k) :
    DifferentiableOn ℂ (UpperE3.AampOf D δ F k) (outerStrip ρ₀) := by
  obtain ⟨c, hc, hreg⟩ := upperIbp_reg_lower hρ₀
  have hopen8 : IsOpen (bandUpper (1 / 8)) :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  intro b hb
  obtain ⟨hbim, hbre⟩ := hb
  have hbim0 : 0 < b.im := by linarith [(abs_lt.mp (show |b.im - 1 / 2| < 1 / 16 from hbim)).1]
  have hb8 : b ∈ bandUpper (1 / 8) := by change |b.im - 1 / 2| < 1 / 8; linarith [show |b.im - 1 / 2| < 1 / 16 from hbim]
  have hstrip : b ∈ imStrip := band_sub_strip (lt_trans (show |b.im - 1 / 2| < 1 / 16 from hbim) (by norm_num))
  have hζ : DifferentiableAt ℂ zetaD b :=
    differentiableOn_zetaD_imStrip.differentiableAt (isOpen_imStrip.mem_nhds hstrip)
  have hslit : (1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (hreg δ hδ0 hδ40 b hbim hbre.le).1)
  have hreg_d : DifferentiableAt ℂ (fun w : ℂ => (1 - ((1 - δ : ℝ) : ℂ) * zetaD w) ^ (-(1 / 2 : ℂ))) b :=
    (((differentiableAt_const _).sub ((differentiableAt_const _).mul hζ)).cpow (differentiableAt_const _) hslit)
  have h1 : DifferentiableAt ℂ D.ampFix b := D.hampFix_diff.differentiableAt (hopen8.mem_nhds hb8)
  have h2 : DifferentiableAt ℂ F b := hF.differentiableAt (hopen8.mem_nhds hb8)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => (-Complex.I * w) ^ (D.prob.w - 1)) b := by fun_prop
  have h4 : DifferentiableAt ℂ (fun w : ℂ => w ^ (1 / 2 : ℂ)) b :=
    differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inr hbim0.ne'))
  have h5 : DifferentiableAt ℂ (fun w : ℂ => hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * w)) b := by
    refine ((differentiableOn_hankelEpsOrd (D.prob.w - 1)).differentiableAt ?_).comp b (by fun_prop)
    refine (isOpen_lt continuous_const Complex.continuous_im).mem_nhds ?_
    show 0 < ((k : ℂ) * b).im; rw [Complex.im_ofReal_mul]; exact mul_pos hk hbim0
  unfold UpperE3.AampOf UpperE3.gSlit UpperE3.smoothAmpOf UpperE3.ampF4Ord
  exact (hreg_d.mul ((((h1.mul h2.cexp).mul h3).mul h4).mul ((differentiableAt_const _).add h5))).differentiableWithinAt

lemma norm_AampOf_le (D : UpperDatum) {ρ₀ M : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ k₀ W : ℝ, 8 ≤ k₀ ∧ 0 ≤ W ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 40 → ∀ (F : ℂ → ℂ) (k : ℝ), k₀ ≤ k →
      (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
      ∀ b ∈ outerStrip ρ₀, ‖UpperE3.AampOf D δ F k b‖ ≤ W * Real.exp M * Real.exp (-(2 * π * |b.re|)) := by
  obtain ⟨c, hc, hreg⟩ := upperIbp_reg_lower hρ₀
  obtain ⟨k₀, K₀, hk₀, hK₀, hsm⟩ := UpperE3.norm_smoothAmpOf_le D
  refine ⟨k₀, c ^ (-(1 : ℝ) / 2) * K₀, hk₀, by positivity, fun δ hδ0 hδ40 F k hk hF b hb => ?_⟩
  obtain ⟨hbim, hbre⟩ := hb
  have hregb := (hreg δ hδ0 hδ40 b hbim hbre.le).2
  have hM0 : 0 ≤ M := (norm_nonneg (F b)).trans (hF b hbim)
  set F' : ℂ → ℂ := fun w => if |w.im - 1 / 2| < 1 / 16 then F w else 0 with hF'def
  have hF'b : ∀ w : ℂ, |w.im - 1 / 2| ≤ 1 / 16 → ‖F' w‖ ≤ M := fun w _ => by
    dsimp only [F']; split_ifs with h
    · exact hF w h
    · simpa using hM0
  have hF'eq : F' b = F b := by
    dsimp only [F']; exact ite_eq_left_iff.mpr fun h => (h hbim).elim
  have hsm_eq : UpperE3.smoothAmpOf D F k b = UpperE3.smoothAmpOf D F' k b := by
    unfold UpperE3.smoothAmpOf; rw [hF'eq]
  have hsmb : ‖UpperE3.smoothAmpOf D F k b‖ ≤ K₀ * Real.exp M * Real.exp (-(2 * π * |b.re|)) := by
    rw [hsm_eq]; exact hsm hk hF'b b hbim
  have hpow : ‖(1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ))‖ ≤ c ^ (-(1 : ℝ) / 2) := by
    have h2 : (-(1 / 2 : ℂ)) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow_of_nonpos hc hregb (by norm_num)
  unfold UpperE3.AampOf UpperE3.gSlit
  rw [norm_mul]
  calc ‖(1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ))‖ * ‖UpperE3.smoothAmpOf D F k b‖
      ≤ c ^ (-(1 : ℝ) / 2) * (K₀ * Real.exp M * Real.exp (-(2 * π * |b.re|))) := by gcongr
    _ = c ^ (-(1 : ℝ) / 2) * K₀ * Real.exp M * Real.exp (-(2 * π * |b.re|)) := by ring

private lemma osc_consts_le' {W M v₀ r K0 K1 K2 L1 L2 : ℝ} (hW : 0 ≤ W) (hr : 0 < r) (hr1 : r ≤ 1 / 64)
    (hK0 : K0 = W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v₀))
    (hK1 : K1 = W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v₀) / r)
    (hK2 : K2 = W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v₀) / r / r)
    (hL1 : L1 = W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v₀) / r / (2 * π))
    (hL2 : L2 = W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v₀) / r / r / (2 * π)) :
    K0 ≤ W * Real.exp M * Real.exp (π / 16) / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
    K1 ≤ W * Real.exp M * Real.exp (π / 16) / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
    K2 ≤ W * Real.exp M * Real.exp (π / 16) / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
    L1 ≤ W * Real.exp M * Real.exp (π / 16) / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
    L2 ≤ W * Real.exp M * Real.exp (π / 16) / r ^ 2 * Real.exp (-(2 * π * v₀)) := by
  have hpi := Real.pi_pos
  have hr1' : r ≤ 1 := hr1.trans (by norm_num)
  set Y : ℝ := W * Real.exp M * Real.exp (π / 16) * Real.exp (-(2 * π * v₀)) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hK0Y : W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v₀) ≤ Y := by
    have e1 : Real.exp (2 * (2 * π) * r) ≤ Real.exp (π / 16) := Real.exp_le_exp.mpr (by nlinarith only [hr1, hpi])
    rw [show -(2 * π) * v₀ = -(2 * π * v₀) by ring, hY]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 (by positivity)) (Real.exp_pos _).le
  set K : ℝ := W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v₀) with hK
  have hK0nn : 0 ≤ K := by positivity
  have hr2 : r ^ 2 ≤ r := by nlinarith only [hr, hr1']
  have hr2' : r ^ 2 ≤ 1 := by nlinarith only [hr, hr1']
  have hYr : Y ≤ Y / r ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith only [hY0, hr2']
  have hYr1 : Y / r ≤ Y / r ^ 2 := div_le_div_of_nonneg_left hY0 (by positivity) hr2
  have hYr2 : Y / r / r = Y / r ^ 2 := by field_simp
  rw [show W * Real.exp M * Real.exp (π / 16) / r ^ 2 * Real.exp (-(2 * π * v₀)) = Y / r ^ 2 by rw [hY]; ring]
  have c0 : K ≤ Y / r ^ 2 := hK0Y.trans hYr
  have c1 : K / r ≤ Y / r ^ 2 := (div_le_div_of_nonneg_right hK0Y hr.le).trans hYr1
  have c2 : K / r / r ≤ Y / r ^ 2 := by rw [← hYr2]; exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hK0Y hr.le) hr.le
  have h2pi : (1 : ℝ) ≤ 2 * π := by nlinarith only [Real.pi_gt_three]
  exact ⟨hK0 ▸ c0, hK1 ▸ c1, hK2 ▸ c2, by rw [hL1]; exact (div_le_self (by positivity) h2pi).trans c1,
    by rw [hL2]; exact (div_le_self (by positivity) h2pi).trans c2⟩

private lemma pt_const_le' {W M r : ℝ} (hW : 0 ≤ W) (hr : 0 < r) (hr1 : r ≤ 1 / 64) (v : ℝ) :
    W * Real.exp M * Real.exp (2 * (2 * π) * r) * Real.exp (-(2 * π) * v) ≤
      W * Real.exp M * Real.exp (π / 16) / r ^ 2 * Real.exp (-(2 * π * v)) := by
  have hpi := Real.pi_pos
  have hr1' : r ≤ 1 := hr1.trans (by norm_num)
  have e1 : Real.exp (2 * (2 * π) * r) ≤ Real.exp (π / 16) := Real.exp_le_exp.mpr (by nlinarith only [hr1, hpi])
  rw [show -(2 * π) * v = -(2 * π * v) by ring]
  have h3 : W * Real.exp M * Real.exp (2 * (2 * π) * r) ≤ W * Real.exp M * Real.exp (π / 16) :=
    mul_le_mul_of_nonneg_left e1 (by positivity)
  have h4 : W * Real.exp M * Real.exp (π / 16) ≤ W * Real.exp M * Real.exp (π / 16) / r ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ W * Real.exp M * Real.exp (π / 16) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left (by nlinarith only [hr, hr1'] : r ^ 2 ≤ 1) this]
  exact mul_le_mul_of_nonneg_right (h3.trans h4) (Real.exp_pos _).le

/-- Right-ray `OscAmpBound` for `upperAmpOf D` (`k ≥ k₀(D)`). -/
theorem upperAmpOf_edge_oscAmpBound (D : UpperDatum) {ρ₀ M : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ k₀ C : ℝ, 8 ≤ k₀ ∧ 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 40 → ∀ (F : ℂ → ℂ) (k : ℝ), k₀ ≤ k →
      DifferentiableOn ℂ F (bandUpper (1 / 8)) → (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 64 → ∀ v₀ : ℝ, ρ₀ + 2 * r < v₀ →
        ∃ (B1 B2 : ℝ → ℂ)
          (h : OscAmpBound v₀ (fun v : ℝ => starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((v : ℂ) + Complex.I / 2))) B1 B2),
          h.K0 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧ h.K1 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
          h.K2 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧ h.L1 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
          h.L2 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
          ∀ v : ℝ, v₀ ≤ v → ‖UpperE3.upperAmpOf D δ F k ((v : ℂ) + Complex.I / 2)‖ ≤ C / r ^ 2 * Real.exp (-(2 * π * v)) := by
  obtain ⟨k₀, W, hk₀, hW, hWb⟩ := norm_AampOf_le D (ρ₀ := ρ₀) (M := M) hρ₀
  refine ⟨k₀, W * Real.exp M * Real.exp (π / 16), hk₀, by positivity, ?_⟩
  intro δ hδ0 hδ40 F k hk hFd hFb r hr0 hr1 v₀ hv₀
  have hδ10 : δ < 1 / 10 := by linarith
  have hk0 : 0 < k := by linarith
  have hOpen := isOpen_outerStripR ρ₀
  have hhol := (differentiableOn_AampOf D hρ₀ hδ0 hδ40 hFd hk0).mono (outerStripR_subset ρ₀ hρ₀)
  have hsub : ∀ v : ℝ, v₀ ≤ v → closedBall ((v : ℂ) + Complex.I / 2) (2 * r) ⊆ outerStripR ρ₀ := by
    intro v hv w hw
    rw [mem_closedBall, Complex.dist_eq] at hw
    have h1 : |(w - ((v : ℂ) + Complex.I / 2)).im| ≤ 2 * r := (Complex.abs_im_le_norm _).trans hw
    have h2 : |(w - ((v : ℂ) + Complex.I / 2)).re| ≤ 2 * r := (Complex.abs_re_le_norm _).trans hw
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im,
      zero_add, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re,
      zero_div, add_zero] at h1 h2
    refine ⟨?_, by linarith [(abs_le.mp h2).1]⟩
    change |w.im - 1 / 2| < 1 / 16; rw [abs_lt]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
  have hB : ∀ w ∈ outerStripR ρ₀, ‖UpperE3.AampOf D δ F k w‖ ≤ (W * Real.exp M) * Real.exp (-(2 * π) * w.re) := by
    intro w hw
    have := hWb δ hδ0 hδ40 F k hk hFb w (outerStripR_subset ρ₀ hρ₀ hw)
    rw [abs_of_pos (lt_trans hρ₀ hw.2)] at this
    calc _ ≤ W * Real.exp M * Real.exp (-(2 * π * w.re)) := this
      _ = _ := by rw [neg_mul]
  obtain ⟨B1, B2, h, hK0, hK1, hK2, hL1, hL2, -, -, hpt⟩ := upper_oscAmpBound_of_weight hOpen hhol
    (v₀ := v₀) (r := r) (C := W * Real.exp M) (κ := 2 * π) hr0 (by positivity) (by positivity) hsub hB
  have hfun : (fun v : ℝ => starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((v : ℂ) + Complex.I / 2))) =
      (fun v : ℝ => starRingEnd ℂ (UpperE3.AampOf D δ F k ((v : ℂ) + Complex.I / 2))) :=
    funext fun v => by rw [upperAmpOf_eq_AampOf D hδ0 hδ10 F k v]
  rw [hfun]
  obtain ⟨c0, c1, c2, c3, c4⟩ := osc_consts_le' (M := M) (v₀ := v₀) hW hr0 hr1 hK0 hK1 hK2 hL1 hL2
  refine ⟨B1, B2, h, c0, c1, c2, c3, c4, fun v hv => ?_⟩
  rw [upperAmpOf_eq_AampOf D hδ0 hδ10 F k v]
  exact (hpt v hv).trans (pt_const_le' hW hr0 hr1 v)

/-- Left-ray `OscAmpBound` for `upperAmpOf D` (`k ≥ k₀(D)`). -/
theorem upperAmpOf_edge_oscAmpBound_left (D : UpperDatum) {ρ₀ M : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ k₀ C : ℝ, 8 ≤ k₀ ∧ 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 40 → ∀ (F : ℂ → ℂ) (k : ℝ), k₀ ≤ k →
      DifferentiableOn ℂ F (bandUpper (1 / 8)) → (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 64 → ∀ v₀ : ℝ, ρ₀ + 2 * r < v₀ →
        ∃ (B1 B2 : ℝ → ℂ)
          (h : OscAmpBound v₀ (fun t : ℝ => UpperE3.upperAmpOf D δ F k (-(t : ℂ) + Complex.I / 2)) B1 B2),
          h.K0 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧ h.K1 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
          h.K2 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧ h.L1 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
          h.L2 ≤ C / r ^ 2 * Real.exp (-(2 * π * v₀)) ∧
          ∀ v : ℝ, v₀ ≤ v → ‖UpperE3.upperAmpOf D δ F k (-(v : ℂ) + Complex.I / 2)‖ ≤ C / r ^ 2 * Real.exp (-(2 * π * v)) := by
  obtain ⟨k₀, W, hk₀, hW, hWb⟩ := norm_AampOf_le D (ρ₀ := ρ₀) (M := M) hρ₀
  refine ⟨k₀, W * Real.exp M * Real.exp (π / 16), hk₀, by positivity, ?_⟩
  intro δ hδ0 hδ40 F k hk hFd hFb r hr0 hr1 v₀ hv₀
  have hδ10 : δ < 1 / 10 := by linarith
  have hk0 : 0 < k := by linarith
  have hOpen := isOpen_outerStripR ρ₀
  have hmem : ∀ z ∈ outerStripR ρ₀, -(starRingEnd ℂ z) ∈ outerStrip ρ₀ := fun z ⟨h1, h2⟩ =>
    ⟨by change |(-(starRingEnd ℂ z)).im - 1 / 2| < 1 / 16; simpa using h1,
     by simp only [Complex.neg_re, Complex.conj_re, abs_neg]; rwa [abs_of_pos (lt_trans hρ₀ h2)]⟩
  have hholO := differentiableOn_AampOf D hρ₀ hδ0 hδ40 hFd hk0
  set G : ℂ → ℂ := fun z => starRingEnd ℂ (UpperE3.AampOf D δ F k (-(starRingEnd ℂ z))) with hG
  have hhol : DifferentiableOn ℂ G (outerStripR ρ₀) := fun z hz => by
    have hd : DifferentiableAt ℂ (fun w : ℂ => UpperE3.AampOf D δ F k (-w)) (starRingEnd ℂ z) :=
      (hholO.differentiableAt ((isOpen_outerStrip ρ₀).mem_nhds (hmem z hz))).comp _ differentiableAt_id.neg
    exact (differentiableAt_conj_conj hd).differentiableWithinAt
  have hsub : ∀ v : ℝ, v₀ ≤ v → closedBall ((v : ℂ) + Complex.I / 2) (2 * r) ⊆ outerStripR ρ₀ := by
    intro v hv w hw
    rw [mem_closedBall, Complex.dist_eq] at hw
    have h1 : |(w - ((v : ℂ) + Complex.I / 2)).im| ≤ 2 * r := (Complex.abs_im_le_norm _).trans hw
    have h2 : |(w - ((v : ℂ) + Complex.I / 2)).re| ≤ 2 * r := (Complex.abs_re_le_norm _).trans hw
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im,
      zero_add, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re,
      zero_div, add_zero] at h1 h2
    refine ⟨?_, by linarith [(abs_le.mp h2).1]⟩
    change |w.im - 1 / 2| < 1 / 16; rw [abs_lt]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
  have hB : ∀ w ∈ outerStripR ρ₀, ‖G w‖ ≤ (W * Real.exp M) * Real.exp (-(2 * π) * w.re) := by
    intro w hw
    have := hWb δ hδ0 hδ40 F k hk hFb _ (hmem w hw)
    have hre : |(-(starRingEnd ℂ w)).re| = w.re := by
      simp only [Complex.neg_re, Complex.conj_re, abs_neg]; exact abs_of_pos (lt_trans hρ₀ hw.2)
    rw [hre] at this
    calc ‖G w‖ = ‖UpperE3.AampOf D δ F k (-(starRingEnd ℂ w))‖ := by simp only [hG, RCLike.norm_conj]
      _ ≤ W * Real.exp M * Real.exp (-(2 * π * w.re)) := this
      _ = _ := by rw [neg_mul]
  obtain ⟨B1, B2, h, hK0, hK1, hK2, hL1, hL2, -, -, hpt⟩ := upper_oscAmpBound_of_weight hOpen hhol
    (v₀ := v₀) (r := r) (C := W * Real.exp M) (κ := 2 * π) hr0 (by positivity) (by positivity) hsub hB
  have hfun : (fun v : ℝ => starRingEnd ℂ (G ((v : ℂ) + Complex.I / 2))) =
      (fun t : ℝ => UpperE3.upperAmpOf D δ F k (-(t : ℂ) + Complex.I / 2)) := by
    funext v
    have e : -(starRingEnd ℂ ((v : ℂ) + Complex.I / 2)) = (((-v : ℝ) : ℂ) + Complex.I / 2) := by
      have hc : starRingEnd ℂ (Complex.I / 2) = -Complex.I / 2 := by rw [map_div₀, Complex.conj_I, map_ofNat]
      rw [map_add, Complex.conj_ofReal, hc]; push_cast; ring
    simp only [hG, Complex.conj_conj, e]
    rw [← upperAmpOf_eq_AampOf D hδ0 hδ10 F k (-v)]; push_cast; rfl
  rw [← hfun]
  obtain ⟨c0, c1, c2, c3, c4⟩ := osc_consts_le' (M := M) (v₀ := v₀) hW hr0 hr1 hK0 hK1 hK2 hL1 hL2
  refine ⟨B1, B2, h, c0, c1, c2, c3, c4, fun v hv => ?_⟩
  have e : ‖UpperE3.upperAmpOf D δ F k (-(v : ℂ) + Complex.I / 2)‖ = ‖G ((v : ℂ) + Complex.I / 2)‖ := by
    have := congrFun hfun v
    rw [← RCLike.norm_conj (G ((v : ℂ) + Complex.I / 2)), show starRingEnd ℂ (G ((v : ℂ) + Complex.I / 2)) =
      UpperE3.upperAmpOf D δ F k (-(v : ℂ) + Complex.I / 2) from this]
  rw [e]
  exact (hpt v hv).trans (pt_const_le' hW hr0 hr1 v)

lemma differentiableAt_AampOf_edge (D : UpperDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (bandUpper (1 / 8))) {k : ℝ} (hk : 0 < k) (v : ℝ) :
    DifferentiableAt ℂ (UpperE3.AampOf D δ F k) ((v : ℂ) + Complex.I / 2) := by
  have hδ4 : δ < 1 / 4 := by linarith
  set b : ℂ := (v : ℂ) + Complex.I / 2 with hb
  have hbim : b.im = 1 / 2 := by simp [hb]
  have hbim0 : 0 < b.im := by rw [hbim]; norm_num
  have hbη : b.im < 1 / 2 + etaDelta δ := by have := (etaDelta_mem hδ0 hδ4).1; rw [hbim]; linarith
  have hb8 : b ∈ bandUpper (1 / 8) := by change |b.im - 1 / 2| < 1 / 8; rw [hbim]; norm_num
  have hopen8 : IsOpen (bandUpper (1 / 8)) :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hstrip : b ∈ imStrip := ⟨hbim0, by rw [hbim]; norm_num⟩
  have hζ : DifferentiableAt ℂ zetaD b := differentiableOn_zetaD_imStrip.differentiableAt (isOpen_imStrip.mem_nhds hstrip)
  have hslit : (1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ∈ Complex.slitPlane :=
    one_sub_one_sub_delta_zetaD_mem_slitPlane hδ0 hδ4 hbim0 hbη
  have hreg_d : DifferentiableAt ℂ (fun w : ℂ => (1 - ((1 - δ : ℝ) : ℂ) * zetaD w) ^ (-(1 / 2 : ℂ))) b :=
    (((differentiableAt_const _).sub ((differentiableAt_const _).mul hζ)).cpow (differentiableAt_const _) hslit)
  have h1 : DifferentiableAt ℂ D.ampFix b := D.hampFix_diff.differentiableAt (hopen8.mem_nhds hb8)
  have h2 : DifferentiableAt ℂ F b := hF.differentiableAt (hopen8.mem_nhds hb8)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => (-Complex.I * w) ^ (D.prob.w - 1)) b := by fun_prop
  have h4 : DifferentiableAt ℂ (fun w : ℂ => w ^ (1 / 2 : ℂ)) b :=
    differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inr hbim0.ne'))
  have h5 : DifferentiableAt ℂ (fun w : ℂ => hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * w)) b := by
    refine ((differentiableOn_hankelEpsOrd (D.prob.w - 1)).differentiableAt ?_).comp b (by fun_prop)
    refine (isOpen_lt continuous_const Complex.continuous_im).mem_nhds ?_
    show 0 < ((k : ℂ) * b).im; rw [Complex.im_ofReal_mul]; exact mul_pos hk hbim0
  unfold UpperE3.AampOf UpperE3.gSlit UpperE3.smoothAmpOf UpperE3.ampF4Ord
  exact hreg_d.mul ((((h1.mul h2.cexp).mul h3).mul h4).mul ((differentiableAt_const _).add h5))

/-- Continuity of `v ↦ conj (upperAmpOf D δ F k (v + i/2))` on `ℝ`. -/
theorem continuous_upperAmpOf_edge (D : UpperDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (bandUpper (1 / 8))) {k : ℝ} (hk : 0 < k) :
    Continuous fun v : ℝ => starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((v : ℂ) + Complex.I / 2)) := by
  have hfun : (fun v : ℝ => starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((v : ℂ) + Complex.I / 2))) =
      fun v : ℝ => starRingEnd ℂ (UpperE3.AampOf D δ F k ((v : ℂ) + Complex.I / 2)) :=
    funext fun v => by rw [upperAmpOf_eq_AampOf D hδ0 hδ1 F k v]
  rw [hfun]
  refine Complex.continuous_conj.comp (continuous_iff_continuousAt.mpr fun v => ?_)
  exact (differentiableAt_AampOf_edge D hδ0 hδ1 hF hk v).continuousAt.comp
    (f := fun v : ℝ => (v : ℂ) + Complex.I / 2) (by fun_prop)

/-! ### 3. Edge link `ampBOf_edge` and `s`-chart amplitude data `upperIbp_ampGOf_data` -/

lemma virXPrime_real_bounds :
    ∃ rX : ℝ, 0 < rX ∧ ∀ a : ℝ, |a| < rX →
      virXPrime (a : ℂ) = ((virXPrime (a : ℂ)).re : ℂ) ∧
      xiStar / 2 ≤ (virXPrime (a : ℂ)).re ∧ (virXPrime (a : ℂ)).re ≤ 2 * xiStar := by
  have hta : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  have hcont : ContinuousAt (fun a : ℝ => (virXPrime (a : ℂ)).re) 0 :=
    Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (g := virXPrime) (f := fun a : ℝ => (a : ℂ))
        (by simpa using contDiffAt_virXPrime.continuousAt) (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))))
  have h0 : (virXPrime ((0 : ℝ) : ℂ)).re = xiStar := by simp [virXPrime_zero]
  have hlo : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), xiStar / 2 < (virXPrime (a : ℂ)).re :=
    hcont.eventually (isOpen_Ioi.mem_nhds (by change xiStar / 2 < (virXPrime ((0 : ℝ) : ℂ)).re; rw [h0]; linarith [xiStar_pos]))
  have hhi : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), (virXPrime (a : ℂ)).re < 2 * xiStar :=
    hcont.eventually (isOpen_Iio.mem_nhds (by change (virXPrime ((0 : ℝ) : ℂ)).re < 2 * xiStar; rw [h0]; linarith [xiStar_pos]))
  obtain ⟨rX, hrX, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hta.eventually virXPrime_conj).and (hlo.and hhi))
  refine ⟨rX, hrX, fun a ha => ?_⟩
  obtain ⟨hconj, h1, h2⟩ := hball a (by rwa [mem_ball_zero_iff, Real.norm_eq_abs])
  have him : (virXPrime (a : ℂ)).im = 0 := by
    rw [← Complex.conj_eq_iff_im]; simpa [Complex.conj_ofReal] using hconj.symm
  exact ⟨Complex.ext rfl (by simpa using him), h1.le, h2.le⟩

/-- **General-weight real-edge identity for `ampBOf D`** (`ctu:upper-transfer`, `cts:regI-vdC`). -/
theorem ampBOf_edge (D : UpperDatum) :
    ∃ r m δ₀ : ℝ, 0 < r ∧ 0 < m ∧ 0 < δ₀ ∧
      ∀ (a δ k ψ : ℝ) (F ψt : ℂ → ℂ), |a| < r → 0 < δ → δ < δ₀ → etaDelta δ < m * r → 0 < k → ψt (a : ℂ) = (ψ : ℂ) →
        ∀ s : ℝ, |s| < r →
          ampBOf D δ k F ψt (s : ℂ) (a : ℂ) * ((s : ℂ) + (sigmaDelta δ a : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) =
            ((1 / (virXPrime (a : ℂ)).re ^ (D.prob.w - 1) : ℝ) : ℂ) *
              starRingEnd ℂ (UpperE3.upperAmpOf D δ F k (virV (s : ℂ) (a : ℂ) + Complex.I / 2)) *
              deriv (fun t => virV t (a : ℂ)) (s : ℂ) * Complex.exp (-(Complex.I * ψ * s)) := by
  obtain ⟨r₁, δ₁, C₁, hr₁, hδ₁, -, -, hroot⟩ := regRoot_explicit
  obtain ⟨R₂, Dmax, hR₂, -, hchart⟩ := exists_ampChart
  obtain ⟨r₃, m₃, δ₃, hr₃, hm₃, hδ₃, hσ⟩ := sigmaDelta_eq_sigmaHol
  obtain ⟨r₅, m₅, M₅, hr₅, hm₅, -, hpre⟩ := sigmaDelta_virV_preimage
  obtain ⟨R₄, hR₄, hconj⟩ := Metric.eventually_nhds_iff_ball.mp virV_conj
  obtain ⟨rX, hrX, hXreal⟩ := virXPrime_real_bounds
  set rr : ℝ := min (min (min r₁ R₂) rX) (min (min r₃ R₄) r₅) with hrr
  have hrrpos : 0 < rr := lt_min (lt_min (lt_min hr₁ hR₂) hrX) (lt_min (lt_min hr₃ hR₄) hr₅)
  have hrr₁ : rr ≤ r₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hrrR₂ : rr ≤ R₂ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hrrX : rr ≤ rX := (min_le_left _ _).trans (min_le_right _ _)
  have hrr₃ : rr ≤ r₃ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hrrR₄ : rr ≤ R₄ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hrr₅ : rr ≤ r₅ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨rr, min m₃ m₅, min (min δ₁ δ₃) (1 / 20), hrrpos, lt_min hm₃ hm₅,
    lt_min (lt_min hδ₁ hδ₃) (by norm_num), ?_⟩
  intro a δ k ψ F ψt ha hδ hδδ hη hk hψ s hs
  have hδ1 : δ < δ₁ := hδδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ3 : δ < δ₃ := hδδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ20 : δ < 1 / 20 := hδδ.trans_le (min_le_right _ _)
  have hsC : ‖(s : ℂ)‖ < rr := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have haC : ‖(a : ℂ)‖ < rr := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hpR₄ : ((s : ℂ), (a : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) R₄ := by
    rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl]
    exact mem_ball_zero_iff.mpr (by rw [Prod.norm_def, max_lt_iff]; exact ⟨hsC.trans_le hrrR₄, haC.trans_le hrrR₄⟩)
  have hVcj := hconj _ hpR₄
  simp only [Complex.conj_ofReal] at hVcj
  have hVim : (virV (s : ℂ) (a : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hVcj.symm
  have hVc : starRingEnd ℂ (virV (s : ℂ) (a : ℂ)) = virV (s : ℂ) (a : ℂ) := hVcj.symm
  have hη₃ : etaDelta δ < m₃ * r₃ := hη.trans_le (mul_le_mul (min_le_left _ _) hrr₃ hrrpos.le hm₃.le)
  have hη₅ : etaDelta δ < m₅ * r₅ := hη.trans_le (mul_le_mul (min_le_right _ _) hrr₅ hrrpos.le hm₅.le)
  have hσeq := hσ a δ (ha.trans_le hrr₃) hδ hδ3 hη₃
  have hδ4 : δ < 1 / 4 := by linarith
  have hδ10 : δ < 1 / 10 := by linarith
  have hη0 : 0 < etaDelta δ := (etaDelta_mem hδ hδ4).1
  obtain ⟨hσpos, -, -, -, -⟩ := hpre a δ (ha.trans_le hrr₅) hη0 hη₅
  obtain ⟨-, hqim, -, -, hz1, -, -⟩ := hroot δ hδ hδ1 (s : ℂ) (a : ℂ) (hsC.trans_le hrr₁) (haC.trans_le hrr₁)
  rw [← hσeq] at hz1
  have hfac := regR_factor (σ := sigmaDelta δ a) (δ := δ) (s := (s : ℂ)) (a := (a : ℂ))
    (by simpa using neg_lt_zero.mpr hσpos) (by linarith only [hqim, regKappa_pos]) hz1
  set V := virV (s : ℂ) (a : ℂ) with hVdef
  have hb16 : V + Complex.I / 2 ∈ bandUpper (1 / 16) := by
    change |(V + Complex.I / 2).im - 1 / 2| < 1 / 16; simp [hVim]
  have hb0 : 0 < (V + Complex.I / 2).im := by simp [hVim]
  have hbη : (V + Complex.I / 2).im < 1 / 2 + etaDelta δ := by simp [hVim]; linarith
  have hup : UpperE3.upperAmpOf D δ F k (V + Complex.I / 2) =
      (1 - ((1 - δ : ℝ) : ℂ) * zetaD (V + Complex.I / 2)) ^ (-(1 / 2 : ℂ)) *
        UpperE3.smoothAmpOf D F k (V + Complex.I / 2) :=
    (UpperE3.AampOf_eq_upperAmpOf D hδ hδ10 hb16 hbη).symm
  have hslit := one_sub_one_sub_delta_zetaD_mem_slitPlane hδ hδ4 hb0 hbη
  have hconjp : starRingEnd ℂ ((1 - ((1 - δ : ℝ) : ℂ) * zetaD (V + Complex.I / 2)) ^ (-(1 / 2 : ℂ))) =
      (1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl V) ^ (-(1 / 2 : ℂ)) := by
    have h12 : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by rw [map_neg, map_div₀, map_one, map_ofNat]
    have h := Complex.cpow_conj _ (-(1 / 2 : ℂ)) (Complex.mem_slitPlane_iff_arg.mp hslit).1
    rw [h12] at h; rw [h, Complex.conj_conj]; congr 1
    unfold zetaDRefl; rw [hVc]; simp only [map_sub, map_one, map_mul, Complex.conj_ofReal]
  obtain ⟨hXeq, -, -⟩ := hXreal a (ha.trans_le hrrX)
  have hXpow : (1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1) = ((1 / (virXPrime (a : ℂ)).re ^ (D.prob.w - 1) : ℝ) : ℂ) := by
    conv_lhs => rw [hXeq]
    rw [one_div, one_div, inv_pow, Complex.ofReal_inv, Complex.ofReal_pow]
  unfold ampBOf
  rw [hXpow, hψ, hVc, hup, map_mul, hconjp, hfac]
  ring

/-- General-weight `s`-chart amplitude data (`ampGOf D` and `ampGOfRaw D`) for `upperIbp_c11_tail`. -/
theorem upperIbp_ampGOf_data (D : UpperDatum) :
    ∃ r m δ₀ k₀ C : ℝ, 0 < r ∧ 0 < m ∧ 0 < δ₀ ∧ 8 ≤ k₀ ∧ 0 < C ∧
      ∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ (δ k M Ψ : ℝ) (F ψt : ℂ → ℂ) (a ψ s₁ d : ℝ),
        0 < δ → δ < δ₀ → etaDelta δ < m * r → k₀ ≤ k →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        DifferentiableOn ℂ ψt (ball (0 : ℂ) r') → (∀ a' ∈ ball (0 : ℂ) r', ‖ψt a'‖ ≤ Ψ) →
        |a| < r' → ψt (a : ℂ) = (ψ : ℂ) → 0 < s₁ → 0 ≤ d → d ≤ s₁ / 2 → 2 * s₁ < r' →
        xiStar / 2 ≤ (virXPrime (a : ℂ)).re ∧ (virXPrime (a : ℂ)).re ≤ 2 * xiStar ∧
        ∃ U : Set ℂ, IsOpen U ∧ DifferentiableOn ℂ (ampGOfRaw D δ k F ψt a (sigmaDelta δ a)) U ∧
          uIcc (-s₁) s₁ ×ℂ uIcc (0 : ℝ) d ⊆ U ∧
          (∀ s : ℝ, |s| < r' → ampGOfRaw D δ k F ψt a (sigmaDelta δ a) (s : ℂ) =
            starRingEnd ℂ (UpperE3.upperAmpOf D δ F k (virV (s : ℂ) (a : ℂ) + Complex.I / 2)) *
              deriv (fun t => virV t (a : ℂ)) (s : ℂ)) ∧
          (∀ t ∈ Icc (0 : ℝ) d,
            ‖ampGOfRaw D δ k F ψt a (sigmaDelta δ a) ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              (2 * xiStar) ^ (D.prob.w - 1) * ampGBound C M Ψ r' s₁ ∧
            ‖deriv (ampGOfRaw D δ k F ψt a (sigmaDelta δ a)) ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              (2 * xiStar) ^ (D.prob.w - 1) * ampGBound C M Ψ r' s₁ ∧
            ‖deriv (deriv (ampGOfRaw D δ k F ψt a (sigmaDelta δ a))) ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              (2 * xiStar) ^ (D.prob.w - 1) * ampGBound C M Ψ r' s₁) ∧
          (∀ t ∈ Icc (0 : ℝ) d,
            ‖ampGOfRaw D δ k F ψt a (sigmaDelta δ a) (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              (2 * xiStar) ^ (D.prob.w - 1) * ampGBound C M Ψ r' s₁ ∧
            ‖deriv (ampGOfRaw D δ k F ψt a (sigmaDelta δ a)) (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              (2 * xiStar) ^ (D.prob.w - 1) * ampGBound C M Ψ r' s₁ ∧
            ‖deriv (deriv (ampGOfRaw D δ k F ψt a (sigmaDelta δ a))) (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              (2 * xiStar) ^ (D.prob.w - 1) * ampGBound C M Ψ r' s₁) := by
  obtain ⟨r₁, δ₁, k₁, C₁, hr₁, hδ₁, hk₁, hC₁, hsm⟩ := ampBOf_smooth_le D
  obtain ⟨r₂, m₂, δ₂, hr₂, hm₂, hδ₂, hedge⟩ := ampBOf_edge D
  obtain ⟨r₅, m₅, M₅, hr₅, hm₅, -, hpre⟩ := sigmaDelta_virV_preimage
  obtain ⟨rX, hrX, hXreal⟩ := virXPrime_real_bounds
  set r := min (min r₁ rX) (min r₂ r₅) with hrdef
  have hr : 0 < r := lt_min (lt_min hr₁ hrX) (lt_min hr₂ hr₅)
  have hrr₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrrX : r ≤ rX := (min_le_left _ _).trans (min_le_right _ _)
  have hrr₂ : r ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hrr₅ : r ≤ r₅ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, min m₂ m₅, min (min δ₁ δ₂) (1 / 20), k₁, C₁, hr, lt_min hm₂ hm₅,
    lt_min (lt_min hδ₁ hδ₂) (by norm_num), hk₁, hC₁, ?_⟩
  intro r' hr' hr'r δ k M Ψ F ψt a ψ s₁ d hδ hδδ hη hk hFd hFb hψd hψb ha hψ hs₁ hd0 hd hs₁r
  have hδ₁' : δ < δ₁ := hδδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₂' : δ < δ₂ := hδδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ20 : δ < 1 / 20 := hδδ.trans_le (min_le_right _ _)
  have hk0 : 0 < k := by linarith
  have hη₂ : etaDelta δ < m₂ * r₂ := hη.trans_le (mul_le_mul (min_le_left _ _) hrr₂ hr.le hm₂.le)
  have hη₅ : etaDelta δ < m₅ * r₅ := hη.trans_le (mul_le_mul (min_le_right _ _) hrr₅ hr.le hm₅.le)
  have hδ4 : δ < 1 / 4 := by linarith
  have hη0 : 0 < etaDelta δ := (etaDelta_mem hδ hδ4).1
  have ha₅ : |a| < r₅ := ha.trans_le (hr'r.trans hrr₅)
  obtain ⟨hσpos, -, -, -, -⟩ := hpre a δ ha₅ hη0 hη₅
  set σ : ℝ := sigmaDelta δ a with hσ
  have hr'₁ : r' ≤ r₁ := hr'r.trans hrr₁
  have haC : ‖(a : ℂ)‖ < r' := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have haball : (a : ℂ) ∈ ball (0 : ℂ) r' := mem_ball_zero_iff.mpr haC
  have hψn : ‖ψt (a : ℂ)‖ ≤ Ψ := hψb _ haball
  have hΨ : 0 ≤ Ψ := (norm_nonneg _).trans hψn
  obtain ⟨-, hXlo, hXhi⟩ := hXreal a (ha.trans_le (hr'r.trans hrrX))
  have hXpos : 0 < (virXPrime (a : ℂ)).re := lt_of_lt_of_le (by linarith [xiStar_pos]) hXlo
  have hXpow_le : |(virXPrime (a : ℂ)).re ^ (D.prob.w - 1)| ≤ (2 * xiStar) ^ (D.prob.w - 1) := by
    rw [abs_of_pos (pow_pos hXpos _)]
    exact pow_le_pow_left₀ hXpos.le hXhi _
  have hsmw : ∀ w : ℂ, ‖w‖ < r' → ‖ampBOf D δ k F ψt w (a : ℂ)‖ ≤ C₁ * Real.exp (M + Ψ * r') ∧
      ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampBOf D δ k F ψt p.1 p.2) (w, (a : ℂ)) :=
    fun w hw => hsm r' hr' hr'₁ δ k M Ψ F ψt hδ hδ₁' hk hFd hFb hψd hψb w (a : ℂ) hw haC
  have hdiffG : DifferentiableOn ℂ (ampGOf D δ k F ψt a σ) (ampGDom r' σ) := fun s hs => by
    have hsr : ‖s‖ < r' := mem_ball_zero_iff.mp hs.1
    have h1 := ampBOf_diffAt_s (hsmw s hsr).2
    have h2 := differentiableAt_sqrtInvDown (σ := σ) hs.2
    have h3 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Complex.I * ψt (a : ℂ) * w)) s := by fun_prop
    exact ((h1.mul h2).mul h3).differentiableWithinAt
  have hdiffRaw : DifferentiableOn ℂ (ampGOfRaw D δ k F ψt a σ) (ampGDom r' σ) :=
    hdiffG.const_mul _
  refine ⟨hXlo, hXhi, ampGDom r' σ, isOpen_ampGDom r' σ, hdiffRaw, ?_, ?_, ?_⟩
  · intro z hz
    rw [Complex.mem_reProdIm] at hz; obtain ⟨hzre, hzim⟩ := hz
    rw [Set.uIcc_of_le (by linarith)] at hzre; rw [Set.uIcc_of_le hd0] at hzim
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      have h2 : |z.re| ≤ s₁ := abs_le.mpr ⟨hzre.1, hzre.2⟩
      have h3 : |z.im| ≤ d := by rw [abs_of_nonneg hzim.1]; exact hzim.2
      linarith
    · left; have : ((σ : ℂ) - Complex.I * z).re = σ + z.im := by simp
      rw [this]; linarith [hzim.1]
  · intro s hs
    have hs₂ : |s| < r₂ := hs.trans_le (hr'r.trans hrr₂)
    have he := hedge a δ k ψ F ψt (ha.trans_le (hr'r.trans hrr₂)) hδ hδ₂' hη₂ hk0 hψ s hs₂
    rw [← hσ] at he
    unfold ampGOfRaw ampGOf
    rw [sqrtInvDown_real hσpos s, hψ, he]
    have hcancel : (((virXPrime (a : ℂ)).re ^ (D.prob.w - 1) : ℝ) : ℂ) *
        ((1 / (virXPrime (a : ℂ)).re ^ (D.prob.w - 1) : ℝ) : ℂ) = 1 := by
      have hXne : ((virXPrime (a : ℂ)).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hXpos.ne'
      push_cast; field_simp [pow_ne_zero _ hXne]
    calc (((virXPrime (a : ℂ)).re ^ (D.prob.w - 1) : ℝ) : ℂ) *
          (((1 / (virXPrime (a : ℂ)).re ^ (D.prob.w - 1) : ℝ) : ℂ) *
            starRingEnd ℂ (UpperE3.upperAmpOf D δ F k (virV (s : ℂ) (a : ℂ) + Complex.I / 2)) *
            deriv (fun t => virV t (a : ℂ)) (s : ℂ) * Complex.exp (-(Complex.I * ψ * s)) *
            Complex.exp (Complex.I * ψ * s))
        = ((((virXPrime (a : ℂ)).re ^ (D.prob.w - 1) : ℝ) : ℂ) *
            ((1 / (virXPrime (a : ℂ)).re ^ (D.prob.w - 1) : ℝ) : ℂ)) *
          (starRingEnd ℂ (UpperE3.upperAmpOf D δ F k (virV (s : ℂ) (a : ℂ) + Complex.I / 2)) *
            deriv (fun t => virV t (a : ℂ)) (s : ℂ)) *
          (Complex.exp (-(Complex.I * ψ * s)) * Complex.exp (Complex.I * ψ * s)) := by ring
      _ = _ := by rw [hcancel, ← Complex.exp_add]; simp
  · set W0 : ℝ := C₁ * Real.exp (M + Ψ * r') * Real.exp (Ψ * r') * (s₁ / 2) ^ (-(1 : ℝ) / 2) with hW0def
    have hW0 : 0 ≤ W0 := by positivity
    have hbound : ∀ w : ℂ, w ∈ ampGDom r' σ → s₁ / 2 ≤ |w.re| → ‖ampGOfRaw D δ k F ψt a σ w‖ ≤
        (2 * xiStar) ^ (D.prob.w - 1) * W0 := by
      intro w hw hre
      have hwr : ‖w‖ < r' := mem_ball_zero_iff.mp hw.1
      unfold ampGOfRaw ampGOf
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := (hsmw w hwr).1
      have h2 : ‖sqrtInvDown σ w‖ ≤ (s₁ / 2) ^ (-(1 : ℝ) / 2) := by
        rw [norm_sqrtInvDown]
        have hge : s₁ / 2 ≤ ‖(σ : ℂ) - Complex.I * w‖ := hre.trans (by
          have := Complex.abs_im_le_norm ((σ : ℂ) - Complex.I * w)
          have him : ((σ : ℂ) - Complex.I * w).im = -w.re := by simp
          rwa [him, abs_neg] at this)
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hge (by norm_num)
      have h3 : ‖Complex.exp (Complex.I * ψt (a : ℂ) * w)‖ ≤ Real.exp (Ψ * r') := by
        rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
        have hre' : (Complex.I * ψt (a : ℂ) * w).re ≤ ‖ψt (a : ℂ)‖ * ‖w‖ := by
          calc (Complex.I * ψt (a : ℂ) * w).re ≤ ‖Complex.I * ψt (a : ℂ) * w‖ := Complex.re_le_norm _
            _ = ‖ψt (a : ℂ)‖ * ‖w‖ := by rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
        exact hre'.trans (mul_le_mul hψn hwr.le (norm_nonneg _) hΨ)
      have h2ξ : 0 ≤ (2 * xiStar) ^ (D.prob.w - 1) := by have := xiStar_pos; positivity
      calc |(virXPrime (a : ℂ)).re ^ (D.prob.w - 1)| *
            (‖ampBOf D δ k F ψt w (a : ℂ)‖ * ‖sqrtInvDown σ w‖ * ‖Complex.exp (Complex.I * ψt (a : ℂ) * w)‖)
          ≤ (2 * xiStar) ^ (D.prob.w - 1) *
            ((C₁ * Real.exp (M + Ψ * r')) * ((s₁ / 2) ^ (-(1 : ℝ) / 2)) * Real.exp (Ψ * r')) := by gcongr
        _ = (2 * xiStar) ^ (D.prob.w - 1) * W0 := by rw [hW0def]; ring
    set W0' : ℝ := (2 * xiStar) ^ (D.prob.w - 1) * W0 with hW0'def
    have hW0' : 0 ≤ W0' := by have := xiStar_pos; positivity
    have side : ∀ z : ℂ, |z.re| = s₁ → 0 ≤ z.im → z.im ≤ d →
        ‖ampGOfRaw D δ k F ψt a σ z‖ ≤ (2 * xiStar) ^ (D.prob.w - 1) * ampGBound C₁ M Ψ r' s₁ ∧
        ‖deriv (ampGOfRaw D δ k F ψt a σ) z‖ ≤ (2 * xiStar) ^ (D.prob.w - 1) * ampGBound C₁ M Ψ r' s₁ ∧
        ‖deriv (deriv (ampGOfRaw D δ k F ψt a σ)) z‖ ≤ (2 * xiStar) ^ (D.prob.w - 1) * ampGBound C₁ M Ψ r' s₁ := by
      intro z hzre hzim0 hzim1
      have hre : ∀ w ∈ closedBall z (2 * (s₁ / 4)), s₁ / 2 ≤ |w.re| := fun w hw => by
        rw [mem_closedBall, dist_eq_norm] at hw
        have h1 : |w.re - z.re| ≤ s₁ / 2 := by
          have := Complex.abs_re_le_norm (w - z); rw [Complex.sub_re] at this; linarith
        have h2 := abs_sub_abs_le_abs_sub z.re w.re; rw [abs_sub_comm z.re w.re] at h2; linarith
      have hsub : closedBall z (2 * (s₁ / 4)) ⊆ ampGDom r' σ := fun w hw => by
        have hwre := hre w hw
        refine ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff]; rw [mem_closedBall, dist_eq_norm] at hw
          have h1 := Complex.norm_le_abs_re_add_abs_im z
          have h3 : |z.im| ≤ d := by rw [abs_of_nonneg hzim0]; exact hzim1
          have h4 : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by have := norm_add_le z (w - z); rwa [add_sub_cancel] at this
          linarith
        · show ((σ : ℂ) - Complex.I * w) ∈ Complex.slitPlane
          right
          have him : ((σ : ℂ) - Complex.I * w).im = -w.re := by simp
          rw [him]
          intro h0
          have hw0 : w.re = 0 := by linarith
          rw [hw0, abs_zero] at hwre
          linarith
      obtain ⟨h1, h2⟩ := norm_deriv_deriv_le_of_closedBall (isOpen_ampGDom r' σ) hdiffRaw (z := z) (by positivity) hsub
        (fun w hw => hbound w (hsub hw) (hre w hw))
      have hz0 := hbound z (hsub (mem_closedBall_self (by positivity))) (by rw [hzre]; linarith)
      have hP : 0 ≤ 16 / s₁ ^ 2 := by positivity
      have hP1 : 0 ≤ 4 / s₁ := by positivity
      have e1 : W0' / (s₁ / 4) = W0' * (4 / s₁) := by field_simp
      have e2 : W0' / (s₁ / 4) / (s₁ / 4) = W0' * (16 / s₁ ^ 2) := by field_simp; ring
      have hWa : (2 * xiStar) ^ (D.prob.w - 1) * ampGBound C₁ M Ψ r' s₁ = W0' * (1 + 4 / s₁ + 16 / s₁ ^ 2) := by
        unfold ampGBound; rw [hW0'def, hW0def]; ring
      rw [hWa]
      refine ⟨hz0.trans (by nlinarith only [hW0', hP, hP1]), ?_, ?_⟩
      · rw [e1] at h1; exact h1.trans (by nlinarith only [hW0', hP, hP1])
      · rw [e2] at h2; exact h2.trans (by nlinarith only [hW0', hP, hP1])
    exact ⟨fun t ht => side _ (by simp [abs_of_pos hs₁]) (by simpa using ht.1) (by simpa using ht.2),
      fun t ht => side _ (by simp [abs_of_pos hs₁]) (by simpa using ht.1) (by simpa using ht.2)⟩

/-! ### 4. Concrete C11 tail, full-line Airy transfer, S5 decomposition, and Hankel link -/

/-- General-weight concrete C11 tail estimate (`k ≥ k₀(D)`). -/
theorem upperIbp_c11_tail_concreteOf (D : UpperDatum) (M Ψ : ℝ) :
    ∃ rbar η₀ δ₀ : ℝ, 0 < rbar ∧ 0 < η₀ ∧ 0 < δ₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ rbar → ∀ s₁ : ℝ, 0 < s₁ → s₁ ≤ 1 → 2 * s₁ < r →
      ∃ k₀ CR CP c : ℝ, 8 ≤ k₀ ∧ 0 ≤ CR ∧ 0 ≤ CP ∧ c = 5 / 12 * (s₁ / 2) * s₁ ^ 2 ∧
      ∀ (δ k lam a ψ : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → etaDelta δ < η₀ → k₀ ≤ k → 0 < lam →
        |a| ≤ s₁ ^ 2 / 4 → DifferentiableOn ℂ F (bandUpper (1 / 8)) →
        (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
        DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a' ∈ ball (0 : ℂ) r, ‖ψt a'‖ ≤ Ψ) →
        ψt (a : ℂ) = (ψ : ℂ) →
        ∃ E : ℂ,
          edgePiecesOf D δ k lam a s₁ F =
            (∫ x in (-s₁)..s₁, ampGOf D δ k F ψt a (sigmaDelta δ a) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (Complex.I * lam * ((a : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
                ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3))) + E ∧
          ‖E‖ ≤ CR / lam ^ 2 + CP * (1 / lam + 1 / lam ^ 2) * Real.exp (-(lam * c)) := by
  obtain ⟨ρc, mc, hρc, hmc, hchart⟩ := upperIbp_virChart
  obtain ⟨rA, mA, δA, kA, CA, hrA, hmA, hδA, hkA, hCA, hG⟩ := upperIbp_ampGOf_data D
  refine ⟨min rA ρc, mA * rA, min δA (1 / 40), lt_min hrA hρc, mul_pos hmA hrA, lt_min hδA (by norm_num), ?_⟩
  intro r hr0 hrle s₁ hs₁ hs₁1 hs₁r
  have hrA' : r ≤ rA := hrle.trans (min_le_left _ _)
  have hrρ : r ≤ ρc := hrle.trans (min_le_right _ _)
  have hρ₀ : 0 < mc * s₁ / 4 := by positivity
  obtain ⟨kR, C₂, hkR, hC₂, hR⟩ := upperAmpOf_edge_oscAmpBound D (ρ₀ := mc * s₁ / 4) (M := M) hρ₀
  obtain ⟨kL, C₃, hkL, hC₃, hLf⟩ := upperAmpOf_edge_oscAmpBound_left D (ρ₀ := mc * s₁ / 4) (M := M) hρ₀
  set k₀ : ℝ := max kA (max kR kL) with hk₀def
  have hk₀8 : 8 ≤ k₀ := hkA.trans (le_max_left _ _)
  obtain ⟨rr, hrr, hrr1, hrr2⟩ : ∃ rr : ℝ, 0 < rr ∧ rr ≤ 1 / 64 ∧ rr ≤ mc * s₁ / 8 :=
    ⟨min (1 / 64) (mc * s₁ / 8), lt_min (by norm_num) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨Km, hKm0, hKm⟩ : ∃ Km : ℝ, 0 ≤ Km ∧ Km = max C₂ C₃ / rr ^ 2 := ⟨_, by positivity, rfl⟩
  have hKm2 : C₂ / rr ^ 2 ≤ Km := by rw [hKm]; gcongr; exact le_max_left _ _
  have hKm3 : C₃ / rr ^ 2 ≤ Km := by rw [hKm]; gcongr; exact le_max_right _ _
  have hmcs : 0 < mc * (s₁ / 2) := by positivity
  obtain ⟨f₀, hf₀def⟩ : ∃ f₀ : ℝ, f₀ = edgeF' (mc * (s₁ / 2)) := ⟨_, rfl⟩
  have hf₀ : 0 < f₀ := by rw [hf₀def]; exact edgeF'_pos hmcs
  obtain ⟨Dm, hDm0, hDm⟩ : ∃ Dm : ℝ, 0 < Dm ∧ Dm = 4 * π / 3 * (f₀ * (mc * (s₁ / 2))) :=
    ⟨_, by have := Real.pi_pos; positivity, rfl⟩
  have hξpos : 0 < xiStar := xiStar_pos
  obtain ⟨Wa, hWa0, hWa⟩ : ∃ Wa : ℝ, 0 < Wa ∧ Wa = (2 * xiStar) ^ (D.prob.w - 1) * ampGBound CA M Ψ r s₁ :=
    ⟨_, by unfold ampGBound; positivity, rfl⟩
  obtain ⟨arcK, harcK0, harcK⟩ : ∃ arcK : ℝ, 0 ≤ arcK ∧ arcK = (1 / (s₁ ^ 2 / 4) ^ 2 +
      3 * (2 * (3 * s₁ / 2)) / (s₁ ^ 2 / 4) ^ 3 + 2 / (s₁ ^ 2 / 4) ^ 3 +
      3 * (2 * (3 * s₁ / 2)) ^ 2 / (s₁ ^ 2 / 4) ^ 4) := ⟨_, by positivity, rfl⟩
  obtain ⟨Gb, hGb0, hGb⟩ : ∃ Gb : ℝ, 0 ≤ Gb ∧ Gb = Wa / (s₁ ^ 2 / 4) := ⟨_, by positivity, rfl⟩
  obtain ⟨Hb, hHb0, hHb⟩ : ∃ Hb : ℝ, 0 ≤ Hb ∧
      Hb = (Wa / (s₁ ^ 2 / 4) + Wa * (3 * s₁) / (s₁ ^ 2 / 4) ^ 2) / (s₁ ^ 2 / 4) := ⟨_, by positivity, rfl⟩
  obtain ⟨c, hc0, hcdef⟩ : ∃ c : ℝ, 0 < c ∧ c = 5 / 12 * (s₁ / 2) * s₁ ^ 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨CRraw, hCRraw⟩ : ∃ CRraw : ℝ, CRraw = 2 * (arcK * (Wa * (s₁ / 2)) + (Km / Dm ^ 2 + (3 / 2 : ℝ) * Km / Dm ^ 2 +
      (1 / 2 : ℝ) * Km * ((2 * π) / f₀) / Dm ^ 2 + (4 * π / 3) * Km / Dm ^ 3)) := ⟨_, rfl⟩
  have hCRraw0 : 0 ≤ CRraw := by rw [hCRraw]; have := Real.pi_pos; positivity
  set Sw : ℝ := (2 / xiStar) ^ (D.prob.w - 1) with hSwdef
  have hSw0 : 0 ≤ Sw := by positivity
  refine ⟨k₀, Sw * CRraw, Sw * (2 * max Gb Hb), c, hk₀8, by positivity, by positivity, hcdef, ?_⟩
  intro δ k lam a ψ F ψt hδ hδδ hη hk hlam ha hFd hFb hψd hψb hψ
  have hkA' : kA ≤ k := (le_max_left _ _).trans hk
  have hkR' : kR ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hkL' : kL ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have hk0 : 0 < k := by linarith [hk₀8]
  have hδA' : δ < δA := hδδ.trans_le (min_le_left _ _)
  have hδ40 : δ < 1 / 40 := hδδ.trans_le (min_le_right _ _)
  have hδ10 : δ < 1 / 10 := by linarith
  have hs₁s : s₁ ^ 2 / 4 ≤ s₁ / 4 := by nlinarith only [hs₁, hs₁1]
  have hars : |a| < r := by linarith only [ha, hs₁s, hs₁r, hs₁]
  have haρ : |a| < ρc := hars.trans_le hrρ
  have hs₁ρ : s₁ < ρc := by linarith only [hs₁r, hrρ, hs₁]
  obtain ⟨hOK, hedge⟩ := hchart a haρ
  have hmaxle : max (-a) 0 ≤ (s₁ / 2) ^ 2 := by
    refine max_le ?_ (by positivity)
    have := neg_abs_le a; nlinarith only [this, ha]
  have hsqh : √(max (-a) 0) ≤ s₁ / 2 := by rw [Real.sqrt_le_iff]; exact ⟨by positivity, hmaxle⟩
  have hsq : √(max (-a) 0) < s₁ := by linarith only [hsqh, hs₁]
  obtain ⟨hVpos, hVneg, hV1R, hV1L, hxR', hgap⟩ := hedge s₁ hsq hs₁ρ
  have hodd : virVr a (-s₁) = -virVr a s₁ := (hOK s₁ (by rw [abs_of_pos hs₁]; exact hs₁ρ)).2.2.2.2.2.1
  have hodd' : -virVr a (-s₁) = virVr a s₁ := by rw [hodd]; ring
  have hlin : mc * s₁ ≤ virVr a s₁ := hOK.lin_le hρc hs₁.le hs₁ρ
  have hFd' : DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) := hFd.mono ball_sub_bandUpper
  have hFb' : ∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M := fun b hb => hFb b (ball_sub_band16 hb)
  have hd0 : (0 : ℝ) ≤ s₁ / 2 := by positivity
  have hdd : s₁ / 2 ≤ s₁ / 2 := le_rfl
  obtain ⟨hXlo, -, U, hU, hg, hRect, hlink, hWR, hWL⟩ :=
    hG r hr0 hrA' δ k M Ψ F ψt a ψ s₁ (s₁ / 2) hδ hδA' hη hkA' hFd' hFb' hψd hψb hars hψ hs₁ hd0 hdd hs₁r
  have hXpos : 0 < (virXPrime (a : ℂ)).re := lt_of_lt_of_le (by positivity) hXlo
  have hWR' : ∀ t ∈ Icc (0 : ℝ) (s₁ / 2),
      ‖ampGOfRaw D δ k F ψt a (sigmaDelta δ a) ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧
      ‖deriv (ampGOfRaw D δ k F ψt a (sigmaDelta δ a)) ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧
      ‖deriv (deriv (ampGOfRaw D δ k F ψt a (sigmaDelta δ a))) ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa := by
    rw [hWa]; exact hWR
  have hWL' : ∀ t ∈ Icc (0 : ℝ) (s₁ / 2),
      ‖ampGOfRaw D δ k F ψt a (sigmaDelta δ a) (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧
      ‖deriv (ampGOfRaw D δ k F ψt a (sigmaDelta δ a)) (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧
      ‖deriv (deriv (ampGOfRaw D δ k F ψt a (sigmaDelta δ a))) (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa := by
    rw [hWa]; exact hWL
  have hv₀R : mc * s₁ / 4 + 2 * rr < virVr a s₁ := by linarith only [hlin, hrr2, hmc, hs₁, mul_pos hmc hs₁]
  have hv₀L : mc * s₁ / 4 + 2 * rr < -virVr a (-s₁) := by rw [hodd']; exact hv₀R
  obtain ⟨B1, B2, hBR, hK0R, hK1R, hK2R, hL1R, hL2R, hptR⟩ :=
    hR δ hδ hδ40 F k hkR' hFd hFb rr hrr hrr1 (virVr a s₁) hv₀R
  obtain ⟨B1t, B2t, hBLraw, hK0L, hK1L, hK2L, hL1L, hL2L, hptL⟩ :=
    hLf δ hδ hδ40 F k hkL' hFd hFb rr hrr hrr1 (-virVr a (-s₁)) hv₀L
  obtain ⟨hBL, eK0, eK1, eL2⟩ := oscAmpBound_congr (G := fun t : ℝ =>
      starRingEnd ℂ (starRingEnd ℂ (UpperE3.upperAmpOf D δ F k (((-t : ℝ) : ℂ) + Complex.I / 2)))) hBLraw
    (fun t => by rw [Complex.conj_conj]; push_cast; rfl)
  have hexpR : Real.exp (-(2 * π * virVr a s₁)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [Real.pi_pos, hVpos])
  have hexpL : Real.exp (-(2 * π * -virVr a (-s₁))) ≤ 1 := by rw [hodd']; exact hexpR
  have toKm : ∀ {C K E : ℝ}, 0 ≤ C → C / rr ^ 2 ≤ Km → 0 ≤ E → E ≤ 1 → K ≤ C / rr ^ 2 * E → K ≤ Km := by
    intro C K E hC hCK hE hE1 hK
    have : C / rr ^ 2 * E ≤ C / rr ^ 2 := mul_le_of_le_one_right (by positivity) hE1
    linarith only [hK, this, hCK]
  have hE0R : 0 ≤ Real.exp (-(2 * π * virVr a s₁)) := (Real.exp_pos _).le
  have hE0L : 0 ≤ Real.exp (-(2 * π * -virVr a (-s₁))) := (Real.exp_pos _).le
  have kR0 : hBR.K0 ≤ Km := toKm hC₂ hKm2 hE0R hexpR hK0R
  have kR1 : hBR.K1 ≤ Km := toKm hC₂ hKm2 hE0R hexpR hK1R
  have kR2 : hBR.L2 ≤ Km := toKm hC₂ hKm2 hE0R hexpR hL2R
  have kL0 : hBL.K0 ≤ Km := by rw [eK0]; exact toKm hC₃ hKm3 hE0L hexpL hK0L
  have kL1 : hBL.K1 ≤ Km := by rw [eK1]; exact toKm hC₃ hKm3 hE0L hexpL hK1L
  have kL2 : hBL.L2 ≤ Km := by rw [eL2]; exact toKm hC₃ hKm3 hE0L hexpL hL2L
  have hDelta : Dm ≤ 4 * π / 3 * (edgeF (virVr a s₁) - (virXPrime (a : ℂ)).re) := by
    have hp : mc * (s₁ / 2) ≤ virVr a (s₁ / 2) := hOK.lin_le hρc (by positivity) (by linarith only [hs₁ρ, hs₁])
    have hqp : mc * (s₁ - s₁ / 2) ≤ virVr a s₁ - virVr a (s₁ / 2) :=
      hOK.sub_ge (s := s₁ / 2) (by linarith only [hs₁ρ, hs₁, hρc]) (by linarith only [hs₁]) hs₁ρ
    have hx : (virXPrime (a : ℂ)).re ≤ edgeF (virVr a (s₁ / 2)) := hgap (s₁ / 2) hsqh (by linarith only [hs₁ρ, hs₁])
    have := edge_gap_lower hmc hs₁ hp hqp hx
    rw [hDm, hf₀def]; have hpi := Real.pi_pos; nlinarith only [this, hpi]
  have hF'ge : f₀ ≤ edgeF' (virVr a s₁) := by
    rw [hf₀def]; exact edgeF'_strictMono.monotone (by nlinarith only [hlin, hmc, hs₁])
  obtain ⟨RemL, RemR, hid, hRL, hRR⟩ := upperIbp_c11_tail (lam := lam) (ah := a) (s₁ := s₁) (s₂ := r)
    (d := s₁ / 2) (x' := (virXPrime (a : ℂ)).re) (Wa := Wa) (V := virVr a) (V1 := virV1r a) (V2 := virV2r a)
    (g := ampGOfRaw D δ k F ψt a (sigmaDelta δ a)) (U := U)
    (B := fun u : ℝ => starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((u : ℂ) + Complex.I / 2)))
    (B1 := B1) (B2 := B2) hlam hs₁ (by linarith only [hs₁r, hs₁]) hd0 hdd
    (by have := neg_abs_le a; nlinarith only [this, ha, sq_nonneg s₁])
    (fun s hs => (hOK s ((abs_lt.mpr hs).trans_le hrρ)).2.2.1)
    (fun s hs => (hOK s ((abs_lt.mpr hs).trans_le hrρ)).2.2.2.1)
    (fun s hs => (hOK s ((abs_lt.mpr hs).trans_le hrρ)).2.2.2.2.2.2.2)
    hV1R hV1L hVpos hVneg hxR' (by rw [hodd']; exact hxR')
    (continuous_upperAmpOf_edge D hδ hδ10 hFd hk0).continuousOn hBR
    (hint_of_bound (κ := 2 * π) (C := C₂ / rr ^ 2) (by positivity) hBR.hd1 (fun v hv => by
      rw [Complex.norm_conj]; exact hptR v hv))
    hBL
    (hint_of_bound (κ := 2 * π) (C := C₃ / rr ^ 2) (by positivity) hBL.hd1 (fun v hv => by
      have h := hptL v hv; simp only [Complex.norm_conj]; push_cast; exact h))
    hU hg hRect (fun s hs => by
      have hs' : |s| < r := abs_lt.mpr hs
      have h1 := hlink s hs'
      rw [(hOK s (hs'.trans_le hrρ)).1, (hOK s (hs'.trans_le hrρ)).2.1] at h1
      exact h1) hWR' hWL'
  rw [← harcK] at hRL hRR
  have e1 : edgeF (-virVr a (-s₁)) = edgeF (virVr a s₁) := by rw [hodd']
  have e2 : edgeF' (-virVr a (-s₁)) = edgeF' (virVr a s₁) := by rw [hodd']
  rw [e1, e2] at hRL
  have hbig : ∀ {L2 K1 K0 : ℝ}, L2 ≤ Km → K1 ≤ Km → K0 ≤ Km → 0 ≤ K0 → ∀ F' : ℝ, f₀ ≤ F' →
      L2 / (4 * π / 3 * (edgeF (virVr a s₁) - (virXPrime (a : ℂ)).re)) ^ 2 +
        (3 / 2 : ℝ) * K1 / (4 * π / 3 * (edgeF (virVr a s₁) - (virXPrime (a : ℂ)).re)) ^ 2 +
        (1 / 2 : ℝ) * K0 * ((2 * π) / F') / (4 * π / 3 * (edgeF (virVr a s₁) - (virXPrime (a : ℂ)).re)) ^ 2 +
        (4 * π / 3) * K0 / (4 * π / 3 * (edgeF (virVr a s₁) - (virXPrime (a : ℂ)).re)) ^ 3 ≤
      Km / Dm ^ 2 + (3 / 2 : ℝ) * Km / Dm ^ 2 + (1 / 2 : ℝ) * Km * ((2 * π) / f₀) / Dm ^ 2 +
        (4 * π / 3) * Km / Dm ^ 3 :=
    fun h1 h2 h3 h4 F' hF' => rem_const_le h1 h2 h3 h4 hDm0 hDelta hf₀ hF'
  have hCRhalf : ∀ X : ℝ, X ≤ Km / Dm ^ 2 + (3 / 2 : ℝ) * Km / Dm ^ 2 + (1 / 2 : ℝ) * Km * ((2 * π) / f₀) / Dm ^ 2 +
        (4 * π / 3) * Km / Dm ^ 3 → 1 / lam ^ 2 * (arcK * (Wa * (s₁ / 2)) + X) ≤ CRraw / 2 / lam ^ 2 := by
    intro X hX
    have : 1 / lam ^ 2 * (arcK * (Wa * (s₁ / 2)) + X) ≤ 1 / lam ^ 2 * (arcK * (Wa * (s₁ / 2)) +
        (Km / Dm ^ 2 + (3 / 2 : ℝ) * Km / Dm ^ 2 + (1 / 2 : ℝ) * Km * ((2 * π) / f₀) / Dm ^ 2 +
          (4 * π / 3) * Km / Dm ^ 3)) := by gcongr
    refine this.trans (le_of_eq (by rw [hCRraw]; ring))
  have hRRb : ‖RemR‖ ≤ CRraw / 2 / lam ^ 2 := hRR.trans (hCRhalf _ (hbig kR2 kR1 kR0 hBR.hK0 _ hF'ge))
  have hRLb : ‖RemL‖ ≤ CRraw / 2 / lam ^ 2 := hRL.trans (hCRhalf _ (hbig kL2 kL1 kL0 hBL.hK0 _ hF'ge))
  obtain ⟨gR0, gR1, -⟩ := hWR' (s₁ / 2) ⟨hd0, le_rfl⟩
  obtain ⟨gL0, gL1, -⟩ := hWL' (s₁ / 2) ⟨hd0, le_rfl⟩
  have hah : -(s₁ ^ 2 / 2) ≤ a := by have := neg_abs_le a; nlinarith only [this, ha, sq_nonneg s₁]
  have pR := upperIbp_P0_small (lam := lam) (ah := a) (s₁ := s₁) (d := s₁ / 2) (y := s₁) (Wa := Wa)
    (g := ampGOfRaw D δ k F ψt a (sigmaDelta δ a)) (g1 := deriv (ampGOfRaw D δ k F ψt a (sigmaDelta δ a)))
    hlam hs₁ hd0 hdd hah rfl gR0 gR1
  have pL := upperIbp_P0_small (lam := lam) (ah := a) (s₁ := s₁) (d := s₁ / 2) (y := -s₁) (Wa := Wa)
    (g := ampGOfRaw D δ k F ψt a (sigmaDelta δ a)) (g1 := deriv (ampGOfRaw D δ k F ψt a (sigmaDelta δ a)))
    hlam hs₁ hd0 hdd hah (neg_sq s₁) gL0 gL1
  rw [← hGb, ← hcdef] at pR pL
  have hHb' : Hb = (Gb + Wa * (3 * s₁) / (s₁ ^ 2 / 4) ^ 2) / (s₁ ^ 2 / 4) := by rw [hHb, hGb]
  rw [← hHb'] at pR pL
  -- Multiply the raw tail identity by `Ca = 1 / (virXPrime a).re ^ (w - 1)`
  set Ca : ℂ := ((1 / (virXPrime (a : ℂ)).re ^ (D.prob.w - 1) : ℝ) : ℂ) with hCadef
  have hCa_norm : ‖Ca‖ ≤ Sw := by
    rw [hCadef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hSwdef, one_div, ← inv_pow]
    have hinv : ((virXPrime (a : ℂ)).re)⁻¹ ≤ 2 / xiStar := by
      rw [inv_eq_one_div, div_le_div_iff₀ hXpos hξpos]; linarith
    exact pow_le_pow_left₀ (by positivity) hinv _
  have hCa_top : Ca * (∫ x in (-s₁)..s₁, ampGOfRaw D δ k F ψt a (sigmaDelta δ a) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * lam * ((a : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
          ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3))) =
      ∫ x in (-s₁)..s₁, ampGOf D δ k F ψt a (sigmaDelta δ a) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * lam * ((a : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
          ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    unfold ampGOfRaw
    rw [hCadef, ← mul_assoc, ← mul_assoc]
    have hcancel : ((1 / (virXPrime (a : ℂ)).re ^ (D.prob.w - 1) : ℝ) : ℂ) *
        (((virXPrime (a : ℂ)).re ^ (D.prob.w - 1) : ℝ) : ℂ) = 1 := by
      have hXne : ((virXPrime (a : ℂ)).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hXpos.ne'
      push_cast; field_simp [pow_ne_zero _ hXne]
    rw [hcancel, one_mul]
  have hEraw_bd := tail_error_norm hlam pL.1 pR.1 pL.2 pR.2 hRLb hRRb
  refine ⟨Ca * ?Eraw, ?eq, ?bd⟩
  case bd =>
    rw [norm_mul]
    refine (mul_le_mul hCa_norm hEraw_bd (norm_nonneg _) hSw0).trans (le_of_eq ?_)
    ring
  case eq =>
    unfold edgePiecesOf
    rw [← hCadef, ← hCa_top]
    linear_combination Ca * hid

/-- General-weight C11 tail on the full Airy line (`k ≥ k₀(D)`). -/
theorem upperIbp_c11_tail_fullLineOf (D : UpperDatum) (M Ψ : ℝ) :
    ∃ rbar η₀ δ₀ : ℝ, 0 < rbar ∧ 0 < η₀ ∧ 0 < δ₀ ∧ ∀ r : ℝ, 0 < r → r ≤ rbar → ∀ s₁ : ℝ, 0 < s₁ → s₁ ≤ 1 → 2 * s₁ < r →
      ∃ k₀ CR CP c : ℝ, 8 ≤ k₀ ∧ 0 ≤ CR ∧ 0 ≤ CP ∧ 0 < c ∧
      ∀ (δ k lam a ψ Wg : ℝ) (F ψt G : ℂ → ℂ), 0 < δ → δ < δ₀ → etaDelta δ < η₀ → k₀ ≤ k → 0 < lam →
        |a| ≤ s₁ ^ 2 / 4 → DifferentiableOn ℂ F (bandUpper (1 / 8)) →
        (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
        DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a' ∈ ball (0 : ℂ) r, ‖ψt a'‖ ≤ Ψ) →
        ψt (a : ℂ) = (ψ : ℂ) → 0 ≤ Wg →
        Continuous (fun x : ℝ => G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I)) →
        (∀ x : ℝ, ‖G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ Wg * (1 + x ^ 2)) →
        (∀ x ∈ Icc (-s₁) s₁, G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) =
          ampGOf D δ k F ψt a (sigmaDelta δ a) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I)) →
        ∃ E : ℂ,
          edgePiecesOf D δ k lam a s₁ F =
          (∫ x : ℝ, G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (Complex.I * lam * ((a : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
                ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3))) + E ∧
          ‖E‖ ≤ CR / lam ^ 2 + (CP * (1 / lam + 1 / lam ^ 2) +
              2 * Wg * ((1 + 2 * s₁ ^ 2 + 4 / (lam * (s₁ / 2))) * √(π / (lam * (s₁ / 2) / 2)))) *
            Real.exp (-(lam * c)) := by
  obtain ⟨rbar, η₀, δ₀, hr, hη₀, hδ₀, H⟩ := upperIbp_c11_tail_concreteOf D M Ψ
  refine ⟨rbar, η₀, δ₀, hr, hη₀, hδ₀, fun r hr0 hrle s₁ hs₁ hs₁1 hs₁r => ?_⟩
  obtain ⟨k₀, CR, CP, c, hk₀, hCR, hCP, hcdef, H2⟩ := H r hr0 hrle s₁ hs₁ hs₁1 hs₁r
  have hc0 : 0 < c := by rw [hcdef]; positivity
  refine ⟨k₀, CR, CP, c, hk₀, hCR, hCP, hc0, ?_⟩
  intro δ k lam a ψ Wg F ψt G hδ hδδ hη hk hlam ha hFd hFb hψd hψb hψ hWg hGc hGb hGg
  obtain ⟨E, hEeq, hEb⟩ := H2 δ k lam a ψ F ψt hδ hδδ hη hk hlam ha hFd hFb hψd hψb hψ
  have hah : -(s₁ ^ 2 / 2) ≤ a := by have := neg_abs_le a; nlinarith only [this, ha, sq_nonneg s₁]
  have hb : 0 < lam * (s₁ / 2) / 2 := by positivity
  set Φ : ℝ → ℂ := fun x : ℝ => G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (Complex.I * lam * ((a : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
        ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3)) with hΦ
  have hΦc : Continuous Φ := hGc.mul (by fun_prop)
  obtain ⟨K, hK0, hKdef⟩ : ∃ K : ℝ, 0 ≤ K ∧ K = Wg * Real.exp (-(lam * (s₁ / 2) * (5 / 12 * s₁ ^ 2))) *
      (1 + 2 * s₁ ^ 2 + 4 / (lam * (s₁ / 2))) := ⟨_, by positivity, rfl⟩
  have hpt : ∀ x : ℝ, s₁ ≤ |x| → ‖Φ x‖ ≤ K * Real.exp (-(lam * (s₁ / 2) / 2 * (|x| - s₁) ^ 2)) := fun x hx => by
    rw [hKdef]; exact line_tail_pointwise hlam hs₁ hah hx hWg (hGb x)
  have hR := gauss_majorant (Φ := Φ) (S := Ioi s₁) (K := K) (b := lam * (s₁ / 2) / 2) (t := s₁) hb hK0
    measurableSet_Ioi hΦc.aestronglyMeasurable.restrict (fun x hx => by
      have hx' : s₁ < x := hx
      have := hpt x (by rw [abs_of_pos (hs₁.trans hx')]; exact hx'.le)
      rwa [abs_of_pos (hs₁.trans hx')] at this)
  have hL := gauss_majorant (Φ := Φ) (S := Iic (-s₁)) (K := K) (b := lam * (s₁ / 2) / 2) (t := -s₁) hb hK0
    measurableSet_Iic hΦc.aestronglyMeasurable.restrict (fun x hx => by
      have hx' : x ≤ -s₁ := hx
      have := hpt x (by rw [abs_of_neg (by linarith only [hx', hs₁])]; linarith only [hx'])
      rw [abs_of_neg (by linarith only [hx', hs₁])] at this
      rwa [show (-x - s₁) ^ 2 = (x - -s₁) ^ 2 by ring] at this)
  have hmid : IntegrableOn Φ (Ioc (-s₁) s₁) := hΦc.integrableOn_Ioc
  have hIoi : IntegrableOn Φ (Ioi (-s₁)) := by
    have := hmid.union hR.1; rwa [Ioc_union_Ioi_eq_Ioi (by linarith only [hs₁])] at this
  have h1 := intervalIntegral.integral_Iic_add_Ioi hL.1 hIoi
  have h2 := intervalIntegral.integral_interval_add_Ioi hIoi hR.1
  have hTop : (∫ x in (-s₁)..s₁, ampGOf D δ k F ψt a (sigmaDelta δ a) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (Complex.I * lam * ((a : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
        ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3))) = ∫ x in (-s₁)..s₁, Φ x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith only [hs₁])] at hx; simp only [hΦ]; rw [hGg x hx]
  refine ⟨E - (∫ x in Iic (-s₁), Φ x) - ∫ x in Ioi s₁, Φ x, ?_, ?_⟩
  · rw [hEeq, hTop]; linear_combination h1 + h2
  · have hn1 := norm_sub_le (E - ∫ x in Iic (-s₁), Φ x) (∫ x in Ioi s₁, Φ x)
    have hn2 := norm_sub_le E (∫ x in Iic (-s₁), Φ x)
    have hexp : Real.exp (-(lam * (s₁ / 2) * (5 / 12 * s₁ ^ 2))) = Real.exp (-(lam * c)) := by
      rw [hcdef]; congr 1; ring
    have hKb : K * √(π / (lam * (s₁ / 2) / 2)) =
        Wg * ((1 + 2 * s₁ ^ 2 + 4 / (lam * (s₁ / 2))) * √(π / (lam * (s₁ / 2) / 2))) * Real.exp (-(lam * c)) := by
      rw [hKdef, hexp]; ring
    have hLn := hL.2; have hRn := hR.2; rw [hKb] at hLn hRn
    linarith only [hn1, hn2, hEb, hLn, hRn]

/-- **General-weight S5 decomposition** (`ctu:upper-transfer`, `cts:regI-vdC`):
`edgePiecesOf D = modelIntOf D + remIntOf D + E` for `k ≥ k₀(D)` with `‖E‖ ≤ CR/λ² + CE e^{-λ c}` and
the horizontal-line and saddle bounds on `remIntOf D`. -/
theorem upperIbp_s5Of (D : UpperDatum) (M Ψ : ℝ) :
    ∃ rbar : ℝ, 0 < rbar ∧ ∀ rs : ℝ, 0 < rs → rs ≤ rbar → ∃ η₀ δ₀ : ℝ, 0 < η₀ ∧ 0 < δ₀ ∧
      ∀ s₁ : ℝ, 0 < s₁ → s₁ ≤ 1 → 20 * s₁ ^ 2 ≤ rs ^ 2 →
        ∃ k₀ CR CE c CK CV CS : ℝ, 8 ≤ k₀ ∧ 0 ≤ CR ∧ 0 ≤ CE ∧ 0 < c ∧ 0 ≤ CK ∧ 0 ≤ CV ∧ 0 ≤ CS ∧
        ∀ (δ k lam a ψ : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → etaDelta δ < η₀ → k₀ ≤ k → 1 ≤ lam →
          |a| ≤ s₁ ^ 2 / 4 → Ψ ≤ lam * (s₁ ^ 2 / 4) → DifferentiableOn ℂ F (bandUpper (1 / 8)) →
          (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
          DifferentiableOn ℂ ψt (ball (0 : ℂ) rs) → (∀ a' ∈ ball (0 : ℂ) rs, ‖ψt a'‖ ≤ Ψ) →
          ψt (a : ℂ) = (ψ : ℂ) →
          ∃ E : ℂ, edgePiecesOf D δ k lam a s₁ F =
              modelIntOf D δ k lam a ψ s₁ rs F ψt + remIntOf D δ k lam a ψ s₁ rs F ψt + E ∧
            ‖E‖ ≤ CR / lam ^ 2 + CE * Real.exp (-(lam * c)) ∧
            (∀ h : ℝ, 0 < h → h ≤ s₁ / 2 → ‖remIntOf D δ k lam a ψ s₁ rs F ψt‖ ≤
              lam⁻¹ * ((CK * h ^ (-(1 : ℝ) / 2)) *
                (Real.exp (-(lam * (5 / 12 * h * s₁ ^ 2))) * (2 + 2 * (s₁ / 2 - h)) +
                  Real.exp (-(lam * (h * ((a + ψ / lam) - h ^ 2 / 3)))) * Real.sqrt (π / (lam * h))))) ∧
            ∀ s₀ : ℝ, 0 < s₀ → a + ψ / lam = -(s₀ ^ 2) → 2 ≤ lam * s₀ ^ 3 →
              ‖remIntOf D δ k lam a ψ s₁ rs F ψt‖ ≤ saddleRHS CV CS s₁ lam s₀ := by
  obtain ⟨rf, ηf, δf, hrf, hηf, hδf, Hf⟩ := upperIbp_c11_tail_fullLineOf D M Ψ
  obtain ⟨rB, δB, kB, CB, hrB, hδB, hkB, hCB, hsm⟩ := ampBOf_smooth_le D
  obtain ⟨r5, m5, M5, hr5, hm5, -, hpre⟩ := sigmaDelta_virV_preimage
  refine ⟨min rf (min rB r5), lt_min hrf (lt_min hrB hr5), fun rs hrs hrsbar => ?_⟩
  have hrsf : rs ≤ rf := hrsbar.trans (min_le_left _ _)
  have hrsB : rs ≤ rB := hrsbar.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrs5 : rs ≤ r5 := hrsbar.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨min ηf (m5 * rs / 3), min δf (min δB (1 / 5)), lt_min hηf (by positivity),
    lt_min hδf (lt_min hδB (by norm_num)), ?_⟩
  intro s₁ hs₁ hs₁1 hs20
  have hs2rs : 2 * s₁ < rs := by by_contra h; push Not at h; nlinarith only [h, hs20, hs₁, hrs]
  obtain ⟨kf, CRf, CPf, cf, hkf, hCR, hCP, hcf, H2⟩ := Hf rs hrs hrsf s₁ hs₁ hs₁1 hs2rs
  set k₀ : ℝ := max kf kB with hk₀def
  have hk₀8 : 8 ≤ k₀ := hkf.trans (le_max_left _ _)
  set d : ℝ := s₁ / 2 with hd
  have hd0 : 0 < d := by rw [hd]; positivity
  set b : ℝ := 3 * s₁ / 2 with hb
  set K : ℝ := CB * Real.exp (M + Ψ * rs) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set Wm : ℝ := (K + 3 * K / rs ^ 2 * (d ^ 2 + s₁ ^ 2 / 2 + 1) + 2 * K / rs * (d + 1)) * d ^ (-(1 : ℝ) / 2) *
    Real.exp (Ψ * d) with hWm
  have hWm0 : 0 ≤ Wm := by rw [hWm]; positivity
  set Wg : ℝ := K * d ^ (-(1 : ℝ) / 2) * Real.exp (Ψ * d) with hWg
  have hWg0 : 0 ≤ Wg := by rw [hWg]; positivity
  set Wgl : ℝ := 2 * Wm * (1 + b ^ 2) + Wg with hWgl
  have hWgl0 : 0 ≤ Wgl := by rw [hWgl]; positivity
  set Dbd : ℝ := Wg + Wm * (1 + b ^ 2) with hDbd
  have hDbd0 : 0 ≤ Dbd := by rw [hDbd]; positivity
  set c₂ : ℝ := 5 / 12 * (s₁ / 2) * s₁ ^ 2 with hc₂
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  set cmin : ℝ := min cf c₂ with hcmin
  have hcmin0 : 0 < cmin := lt_min hcf hc₂0
  set CE : ℝ := 2 * CPf + 2 * Wgl * ((1 + 2 * s₁ ^ 2 + 4 / d) * √(2 * π / d)) + s₁ * Dbd with hCE
  have hCE0 : 0 ≤ CE := by rw [hCE]; have := Real.pi_pos; positivity
  have hCK0 : 0 ≤ remHK (rs ^ 2 / 16) (93 * K / rs ^ 4) (4 * K / rs ^ 3) rs :=
    remHK_nonneg (by positivity) (by positivity) (by positivity) hrs.le
  have hKc1 : 0 ≤ remKc rs K 1 := remKc_nonneg hrs hK0 zero_le_one
  have hKc5 : 0 ≤ remKc rs K 5 := remKc_nonneg hrs hK0 (by norm_num)
  refine ⟨k₀, CRf, CE, cmin, remHK (rs ^ 2 / 16) (93 * K / rs ^ 4) (4 * K / rs ^ 3) rs, remKc rs K 1 * s₁ ^ (-(1 : ℝ) / 2),
    remKc rs K 1 + 20 * remKc rs K 5, hk₀8, hCR, hCE0, hcmin0, hCK0, mul_nonneg hKc1 (Real.rpow_nonneg hs₁.le _),
    by positivity, ?_⟩
  intro δ k lam a ψ F ψt hδ hδδ hη hk hlam ha hΨlam hFd hFb hψd hψb hψ
  have hkf' : kf ≤ k := (le_max_left _ _).trans hk
  have hkB' : kB ≤ k := (le_max_right _ _).trans hk
  have hlam0 : 0 < lam := by linarith only [hlam]
  have hδf' : δ < δf := hδδ.trans_le (min_le_left _ _)
  have hδB' : δ < δB := hδδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ5 : δ < 1 / 5 := hδδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hηf' : etaDelta δ < ηf := hη.trans_le (min_le_left _ _)
  have hη3 : etaDelta δ < m5 * rs / 3 := hη.trans_le (min_le_right _ _)
  have hη0 : 0 < etaDelta δ := (etaDelta_mem hδ (by linarith only [hδ5])).1
  have hs₁s : s₁ ^ 2 / 4 ≤ s₁ / 4 := by nlinarith only [hs₁, hs₁1]
  have ha_rs : |a| < rs / 8 := by linarith only [ha, hs₁s, hs2rs]
  have haC : ‖(a : ℂ)‖ < rs := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [ha_rs, hrs]
  have haball : (a : ℂ) ∈ ball (0 : ℂ) rs := mem_ball_zero_iff.mpr haC
  have hψn : ‖ψt (a : ℂ)‖ ≤ Ψ := hψb _ haball
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans hψn
  have hψabs : |ψ| ≤ Ψ := by rw [hψ, Complex.norm_real, Real.norm_eq_abs] at hψn; exact hψn
  obtain ⟨hσpos, -, -, -, hσle⟩ := hpre a δ (ha_rs.trans (by linarith only [hrs5, hrs])) hη0
    (hη3.trans_le (by nlinarith only [hrs5, hm5, hrs]))
  set σ : ℝ := sigmaDelta δ a with hσ
  have hσrs : σ < rs / 3 := by
    have h2 : etaDelta δ / m5 < rs / 3 := by rw [div_lt_iff₀ hm5]; nlinarith only [hη3]
    linarith only [hσle, h2]
  have hσ2 : ‖-(σ : ℂ) ^ 2‖ ≤ rs ^ 2 / 8 := by
    rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσpos]
    nlinarith only [hσrs, hσpos, hrs]
  have hah : ‖ahat a ψ lam‖ ≤ s₁ ^ 2 / 2 := by
    unfold ahat
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hlam0]
    have : |ψ| / lam ≤ s₁ ^ 2 / 4 := by rw [div_le_iff₀ hlam0]; nlinarith only [hψabs, hΨlam]
    linarith only [ha, this]
  have hah8 : ‖-ahat a ψ lam‖ ≤ rs ^ 2 / 8 := by rw [norm_neg]; nlinarith only [hah, hs20]
  have hFd' : DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) := hFd.mono ball_sub_bandUpper
  have hFb' : ∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M := fun b hb => hFb b (ball_sub_band16 hb)
  have hsmw : ∀ w : ℂ, ‖w‖ < rs → ‖ampBOf D δ k F ψt w (a : ℂ)‖ ≤ K ∧
      ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampBOf D δ k F ψt p.1 p.2) (w, (a : ℂ)) :=
    fun w hw => hsm rs hrs hrsB δ k M Ψ F ψt hδ hδB' hkB' hFd' hFb' hψd hψb w (a : ℂ) hw haC
  have hBd : DifferentiableOn ℂ (ampBaOf D δ k F ψt a) (ball (0 : ℂ) rs) := fun s hs =>
    (ampBOf_diffAt_s (hsmw s (mem_ball_zero_iff.mp hs)).2).differentiableWithinAt
  have hBM : ∀ w ∈ ball (0 : ℂ) rs, ‖ampBaOf D δ k F ψt a w‖ ≤ K := fun w hw => (hsmw w (mem_ball_zero_iff.mp hw)).1
  obtain ⟨hC0, hC1, hB1⟩ := sec_coeff_bounds hrs hBd hBM hah8 hσ2
  have hσ0 : 0 ≤ σ := hσpos.le
  have hmc := continuous_modelAmp_line (σ := σ) (ψ := ψ) (d := d) hσ0 hd0 (ahat a ψ lam)
    (secC0 (ampBaOf D δ k F ψt a) (ahat a ψ lam)) (secC1 (ampBaOf D δ k F ψt a) rs (ahat a ψ lam) (σ : ℂ))
    (secB1 (ampBaOf D δ k F ψt a) (ahat a ψ lam))
  have hmb : ∀ x : ℝ, ‖modelAmp σ ψ (ahat a ψ lam) (secC0 (ampBaOf D δ k F ψt a) (ahat a ψ lam))
      (secC1 (ampBaOf D δ k F ψt a) rs (ahat a ψ lam) (σ : ℂ)) (secB1 (ampBaOf D δ k F ψt a) (ahat a ψ lam))
      ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤ Wm * (1 + x ^ 2) := fun x =>
    model_line_bound hσ0 hd0 hψabs hC0 hC1 hB1 hah x
  have hseg : ∀ x : ℝ, |x| ≤ b → ‖(x : ℂ) + (d : ℂ) * Complex.I‖ < rs ∧
      (((x : ℂ) + (d : ℂ) * Complex.I) ^ 2 ∈ ball (0 : ℂ) (secR rs)) := fun x hx => by
    have h := line_seg_norm_sq hs₁ hs20 hx
    refine ⟨by by_contra hcon; push Not at hcon; nlinarith only [h, hcon, hrs], ?_⟩
    rw [mem_ball_zero_iff, norm_pow]; unfold secR; nlinarith only [h, hrs]
  set g : ℂ → ℂ := ampGOf D δ k F ψt a σ with hg
  have hgform : ∀ s : ℂ, g s = ampBaOf D δ k F ψt a s * sqrtInvDown σ s * Complex.exp (Complex.I * (ψ : ℂ) * s) :=
    fun s => by simp only [hg, ampGOf, ampBaOf, hψ]
  have hgc : ContinuousOn (fun x : ℝ => g ((x : ℂ) + (d : ℂ) * Complex.I)) (Icc (-b) b) := fun x hx => by
    have hsx := (hseg x (abs_le.mpr hx)).1
    have h1 : DifferentiableAt ℂ (ampBaOf D δ k F ψt a) ((x : ℂ) + (d : ℂ) * Complex.I) :=
      ampBOf_diffAt_s (hsmw _ hsx).2
    have h2 := differentiableAt_sqrtInvDown (σ := σ) (s := (x : ℂ) + (d : ℂ) * Complex.I) (slit_line hσ0 hd0 x)
    have h3 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Complex.I * (ψ : ℂ) * w)) ((x : ℂ) + (d : ℂ) * Complex.I) := by
      fun_prop
    have h4 : DifferentiableAt ℂ g ((x : ℂ) + (d : ℂ) * Complex.I) := by
      rw [show g = fun s => ampBaOf D δ k F ψt a s * sqrtInvDown σ s * Complex.exp (Complex.I * (ψ : ℂ) * s) from funext hgform]
      exact (h1.mul h2).mul h3
    exact (h4.continuousAt.comp (f := fun y : ℝ => (y : ℂ) + (d : ℂ) * Complex.I) (by fun_prop)).continuousWithinAt
  have hgb : ∀ x ∈ Icc (-b) b, ‖g ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤ Wg := fun x hx => by
    have hsx := (hseg x (abs_le.mpr hx)).1
    rw [hgform, norm_mul, norm_mul, norm_exp_phase_line]
    have h1 := (hsmw _ hsx).1
    have h2 := norm_sqrtInvDown_line_le hσ0 hd0 x
    have h3 : Real.exp (-(ψ * d)) ≤ Real.exp (Ψ * d) := Real.exp_le_exp.mpr (by nlinarith only [(abs_le.mp hψabs).1, hd0])
    calc ‖ampBaOf D δ k F ψt a ((x : ℂ) + (d : ℂ) * Complex.I)‖ * ‖sqrtInvDown σ ((x : ℂ) + (d : ℂ) * Complex.I)‖ *
          Real.exp (-(ψ * d)) ≤ K * d ^ (-(1 : ℝ) / 2) * Real.exp (Ψ * d) :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hK0) h3 (Real.exp_pos _).le (by positivity)
      _ = Wg := by rw [hWg]
  obtain ⟨G, hGc, hGb, hGg, hGm, hGd⟩ := exists_cutoff_extension (m := modelAmp σ ψ (ahat a ψ lam)
      (secC0 (ampBaOf D δ k F ψt a) (ahat a ψ lam)) (secC1 (ampBaOf D δ k F ψt a) rs (ahat a ψ lam) (σ : ℂ))
      (secB1 (ampBaOf D δ k F ψt a) (ahat a ψ lam))) (g := g) (s₁ := s₁) (d := d) (Wm := Wm) (Wg := Wg)
    hs₁ hWm0 hmc hmb hgc hgb
  obtain ⟨E₁, hE₁eq, hE₁b⟩ := H2 δ k lam a ψ Wgl F ψt G hδ hδf' hηf' hkf' hlam0 ha hFd hFb hψd hψb hψ hWgl0 hGc hGb
    (fun x hx => by rw [hGg x (abs_le.mpr hx)])
  have hah_a : -(s₁ ^ 2 / 2) ≤ a := by have := neg_abs_le a; nlinarith only [this, ha, sq_nonneg s₁]
  obtain ⟨E₂, hsplit, hint, hE₂⟩ := integral_cutoff_split (m := modelAmp σ ψ (ahat a ψ lam)
      (secC0 (ampBaOf D δ k F ψt a) (ahat a ψ lam)) (secC1 (ampBaOf D δ k F ψt a) rs (ahat a ψ lam) (σ : ℂ))
      (secB1 (ampBaOf D δ k F ψt a) (ahat a ψ lam))) (g := g) (G := G) (lam := lam) (a := a) (s₁ := s₁) (Wm := Wm) (D := Dbd)
    hlam0 hs₁ hah_a hWm0 hmc hmb hGc hGd hGm hGg
  have hrem : remIntOf D δ k lam a ψ s₁ rs F ψt = ∫ x in (-s₁)..s₁, (g ((x : ℂ) + (d : ℂ) * Complex.I) -
      modelAmp σ ψ (ahat a ψ lam) (secC0 (ampBaOf D δ k F ψt a) (ahat a ψ lam))
        (secC1 (ampBaOf D δ k F ψt a) rs (ahat a ψ lam) (σ : ℂ)) (secB1 (ampBaOf D δ k F ψt a) (ahat a ψ lam))
        ((x : ℂ) + (d : ℂ) * Complex.I)) * linePhase lam a s₁ x := by
    unfold remIntOf; rw [← hσ]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith only [hs₁])] at hx
    have hx' : |x| ≤ b := by have := abs_le.mpr hx; rw [hb]; linarith only [this, hs₁]
    obtain ⟨hsn, hsq⟩ := hseg x hx'
    have := ampG_eq_model_add_rem (B := ampBaOf D δ k F ψt a) (r := rs) (ah := ahat a ψ lam) (σc := (σ : ℂ)) (σ := σ) (ψ := ψ)
      hrs hBd (by rw [mem_ball_zero_iff]; unfold secR; nlinarith only [hah8, hrs])
      (by rw [mem_ball_zero_iff]; unfold secR; nlinarith only [hσ2, hrs]) rfl hsq
    simp only [hgform]; rw [this]; simp only [add_sub_cancel_left]; rfl
  have h0 : edgePiecesOf D δ k lam a s₁ F = (∫ x : ℝ, G ((x : ℂ) + (d : ℂ) * Complex.I) * linePhase lam a s₁ x) + E₁ := hE₁eq
  refine ⟨E₁ + E₂, ?_, ?_, ?_, ?_⟩
  · rw [h0, hsplit, hrem]; unfold modelIntOf; ring
  · have hcf1 : Real.exp (-(lam * cf)) ≤ Real.exp (-(lam * cmin)) := Real.exp_le_exp.mpr (by nlinarith only [min_le_left cf c₂, hlam0])
    have hc21 : Real.exp (-(lam * c₂)) ≤ Real.exp (-(lam * cmin)) := Real.exp_le_exp.mpr (by nlinarith only [min_le_right cf c₂, hlam0])
    have hE₂' : ‖E₂‖ ≤ s₁ * Dbd * Real.exp (-(lam * cmin)) := hE₂.trans (mul_le_mul_of_nonneg_left hc21 (by positivity))
    have hq1 : 1 / lam + 1 / lam ^ 2 ≤ 2 := by
      have a1 : 1 / lam ≤ 1 := by rw [div_le_one hlam0]; exact hlam
      have a2 : 1 / lam ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hlam]
      linarith only [a1, a2]
    have hq2 : (1 + 2 * s₁ ^ 2 + 4 / (lam * d)) * √(π / (lam * d / 2)) ≤ (1 + 2 * s₁ ^ 2 + 4 / d) * √(2 * π / d) := by
      have hl1 : 4 / (lam * d) ≤ 4 / d := by rw [div_le_div_iff₀ (by positivity) hd0]; nlinarith only [hlam, hd0]
      have hl2 : √(π / (lam * d / 2)) ≤ √(2 * π / d) := Real.sqrt_le_sqrt (by
        rw [show π / (lam * d / 2) = 2 * π / (lam * d) by field_simp, div_le_div_iff₀ (by positivity) hd0]
        nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le hd0.le) (sub_nonneg.mpr hlam)])
      exact mul_le_mul (by linarith only [hl1]) hl2 (Real.sqrt_nonneg _) (by positivity)
    have hE₁' : ‖E₁‖ ≤ CRf / lam ^ 2 + (2 * CPf + 2 * Wgl * ((1 + 2 * s₁ ^ 2 + 4 / d) * √(2 * π / d))) *
        Real.exp (-(lam * cmin)) := by
      refine hE₁b.trans ?_
      have hcoef : CPf * (1 / lam + 1 / lam ^ 2) + 2 * Wgl * ((1 + 2 * s₁ ^ 2 + 4 / (lam * d)) * √(π / (lam * d / 2))) ≤
          2 * CPf + 2 * Wgl * ((1 + 2 * s₁ ^ 2 + 4 / d) * √(2 * π / d)) := by
        have := mul_le_mul_of_nonneg_left hq1 hCP
        have h2 := mul_le_mul_of_nonneg_left hq2 (by positivity : (0 : ℝ) ≤ 2 * Wgl)
        linarith only [this, h2]
      have hnn : 0 ≤ CPf * (1 / lam + 1 / lam ^ 2) + 2 * Wgl * ((1 + 2 * s₁ ^ 2 + 4 / (lam * d)) * √(π / (lam * d / 2))) := by positivity
      have step := mul_le_mul hcoef hcf1 (Real.exp_pos _).le (hnn.trans hcoef)
      linarith only [step]
    calc ‖E₁ + E₂‖ ≤ ‖E₁‖ + ‖E₂‖ := norm_add_le _ _
      _ ≤ CRf / lam ^ 2 + (2 * CPf + 2 * Wgl * ((1 + 2 * s₁ ^ 2 + 4 / d) * √(2 * π / d))) * Real.exp (-(lam * cmin)) +
          s₁ * Dbd * Real.exp (-(lam * cmin)) := add_le_add hE₁' hE₂'
      _ = CRf / lam ^ 2 + CE * Real.exp (-(lam * cmin)) := by rw [hCE]; ring
  · intro h hh hhd
    have hahe : (((a + ψ / lam : ℝ)) : ℂ) = ahat a ψ lam := by unfold ahat; push_cast; ring
    have hah' : -(s₁ ^ 2 / 2) ≤ a + ψ / lam := by
      have h1 : |a + ψ / lam| ≤ s₁ ^ 2 / 2 := by have := hah; rw [← hahe, Complex.norm_real, Real.norm_eq_abs] at this; exact this
      linarith only [neg_abs_le (a + ψ / lam), h1]
    have hmain := remLine_bound (B := ampBaOf D δ k F ψt a) (rs := rs) (M := K) (σ := σ) (ψ := ψ) (a := a) (lam := lam)
      (s₁ := s₁) (h := h) hrs hBd hBM (by rw [hahe]; exact hah8) hσ2 hσ0 hlam0 hs₁ hs20 hah' hh hhd
    rw [hahe] at hmain; unfold remIntOf; rw [← hσ]; exact hmain
  · intro s₀ hs₀ hahs hμ
    have hahe : (((a + ψ / lam : ℝ)) : ℂ) = ahat a ψ lam := by unfold ahat; push_cast; ring
    have hah' : -(s₁ ^ 2 / 2) ≤ a + ψ / lam := by
      have h1 : |a + ψ / lam| ≤ s₁ ^ 2 / 2 := by have := hah; rw [← hahe, Complex.norm_real, Real.norm_eq_abs] at this; exact this
      linarith only [neg_abs_le (a + ψ / lam), h1]
    have hs₀s₁ : s₀ ^ 2 ≤ s₁ ^ 2 / 2 := by linarith only [hah', hahs]
    have hmain := remSaddle_bound (B := ampBaOf D δ k F ψt a) (rs := rs) (M := K) (σ := σ) (ψ := ψ) (a := a) (lam := lam)
      (s₁ := s₁) (s₀ := s₀) hrs hBd hBM (by rw [hahe]; exact hah8) hσ2 hσpos hlam0 hs₁ hs20 hs₀ hahs hs₀s₁ hμ
    rw [hahe] at hmain; unfold remIntOf; rw [← hσ]; exact hmain

/-- Integrability of the general-weight edge integrand on `ℝ` (`k ≥ k₀(D)`). -/
theorem upperAmpOf_edge_integrable (D : UpperDatum) (M : ℝ) :
    ∃ k₀ : ℝ, 8 ≤ k₀ ∧ ∀ {δ : ℝ}, 0 < δ → δ < 1 / 40 → ∀ {F : ℂ → ℂ},
      DifferentiableOn ℂ F (bandUpper (1 / 8)) → (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
      ∀ {k : ℝ}, k₀ ≤ k → ∀ lam x' : ℝ,
      Integrable (fun u : ℝ => starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((u : ℂ) + Complex.I / 2)) *
        Complex.exp (Complex.I * ((lam * phiDual u x' : ℝ) : ℂ))) := by
  obtain ⟨kR, C₂, hkR, hC₂, hR⟩ := upperAmpOf_edge_oscAmpBound D (ρ₀ := 1) (M := M) one_pos
  obtain ⟨kL, C₃, hkL, hC₃, hL⟩ := upperAmpOf_edge_oscAmpBound_left D (ρ₀ := 1) (M := M) one_pos
  refine ⟨max kR kL, hkR.trans (le_max_left _ _), fun {δ} hδ hδ40 {F} hFd hFb {k} hk lam x' => ?_⟩
  have hδ10 : δ < 1 / 10 := by linarith
  have hkR' : kR ≤ k := (le_max_left _ _).trans hk
  have hkL' : kL ≤ k := (le_max_right _ _).trans hk
  have hk0 : 0 < k := by linarith [hkR, hkR']
  obtain ⟨B1, B2, hBR, -, -, -, -, -, hptR⟩ := hR δ hδ hδ40 F k hkR' hFd hFb (1 / 64) (by norm_num) le_rfl 3 (by norm_num)
  obtain ⟨B1', B2', hBL, -, -, -, -, -, hptL⟩ := hL δ hδ hδ40 F k hkL' hFd hFb (1 / 64) (by norm_num) le_rfl 3 (by norm_num)
  set Φ : ℝ → ℂ := fun u : ℝ => starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((u : ℂ) + Complex.I / 2)) *
      Complex.exp (Complex.I * ((lam * phiDual u x' : ℝ) : ℂ)) with hΦ
  have hcϕ : Continuous (fun v : ℝ => phiDual v x') :=
    continuous_iff_continuousAt.mpr fun v => (hasDerivAt_phiDual_real v x').continuousAt
  have hcΦ : Continuous Φ := (continuous_upperAmpOf_edge D hδ hδ10 hFd hk0).mul (by fun_prop)
  have h1 : ∀ u : ℝ, ‖Complex.exp (Complex.I * ((lam * phiDual u x' : ℝ) : ℂ))‖ = 1 := fun u => by rw [Complex.norm_exp]; simp
  have hnorm : ∀ u : ℝ, ‖Φ u‖ = ‖UpperE3.upperAmpOf D δ F k ((u : ℂ) + Complex.I / 2)‖ := fun u => by
    rw [hΦ]; simp only [norm_mul, h1, mul_one, Complex.norm_conj]
  have hRi : IntegrableOn Φ (Ioi 3) := by
    have hexp : IntegrableOn (fun v : ℝ => C₂ / (1 / 64) ^ 2 * Real.exp (-(2 * π) * v)) (Ioi 3) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 3).const_mul _
    refine Integrable.mono' hexp hcΦ.aestronglyMeasurable.restrict
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_))
    rw [hnorm]; have := hptR v hv.le; rwa [show -(2 * π * v) = -(2 * π) * v by ring] at this
  have hLi : IntegrableOn Φ (Iic (-3)) := by
    have hexp : IntegrableOn (fun u : ℝ => C₃ / (1 / 64) ^ 2 * Real.exp ((2 * π) * u)) (Iic (-3)) :=
      (integrableOn_exp_mul_Iic (by positivity) (-3)).const_mul _
    refine Integrable.mono' hexp hcΦ.aestronglyMeasurable.restrict
      ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun u hu => ?_))
    rw [hnorm]; have := hptL (-u) (by have : u ≤ -3 := hu; linarith)
    rw [show (-((-u : ℝ) : ℂ) + Complex.I / 2) = (u : ℂ) + Complex.I / 2 by push_cast; ring] at this
    rwa [show -(2 * π * -u) = (2 * π) * u by ring] at this
  have hmid : IntegrableOn Φ (Icc (-3) 3) := hcΦ.integrableOn_Icc
  have hall : IntegrableOn Φ univ := by
    have e : (univ : Set ℝ) = Iic (-3) ∪ Icc (-3) 3 ∪ Ioi 3 := by
      ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ioi, true_iff]
      by_cases h : x ≤ -3
      · exact Or.inl (Or.inl h)
      · by_cases h' : x ≤ 3
        · exact Or.inl (Or.inr ⟨by linarith, h'⟩)
        · exact Or.inr (by linarith)
    rw [e]; exact (hLi.union hmid).union hRi
  exact integrableOn_univ.mp hall

/-- **General-weight Hankel link** (`ctu:upper-transfer`, `cts:regI-vdC`): connects the order-`p` Hankel
representation of `e3_comb_repOf D` to `edgePiecesOf D` with the exact same `√(2c/(3x)) e^{iπ/4}` prefactor. -/
theorem upperIbp_hHankOf (D : UpperDatum) (M : ℝ) :
    ∃ k₀ : ℝ, 8 ≤ k₀ ∧ ∀ {δ k c a s₁ x : ℝ} {F : ℂ → ℂ} {Hval : ℝ},
      0 < δ → δ < 1 / 40 → k₀ ≤ k →
      DifferentiableOn ℂ F (bandUpper (1 / 8)) → (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
      (virXPrime (a : ℂ)).re = x →
      (Hval : ℂ) = ((Real.sqrt (2 * c / (3 * x)) / x ^ (D.prob.w - 1) : ℝ) : ℂ) *
          Complex.exp ((π : ℂ) * Complex.I / 4) *
          ∫ u : ℝ, starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((u : ℂ) + Complex.I / 2)) *
            Complex.exp (Complex.I * ((c * phiDual u x : ℝ) : ℂ)) →
      (Hval : ℂ) = (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
        edgePiecesOf D δ k c a s₁ F := by
  obtain ⟨k₀, hk₀, hInt⟩ := upperAmpOf_edge_integrable D M
  refine ⟨k₀, hk₀, fun {δ k c a s₁ x F Hval} hδ hδ40 hk hFd hFb hx hfull => ?_⟩
  have hI := hInt hδ hδ40 hFd hFb hk c (virXPrime (a : ℂ)).re
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := virVr a (-s₁)) hI.integrableOn hI.integrableOn
  have h2 := intervalIntegral.integral_interval_add_Ioi (a := virVr a (-s₁)) (b := virVr a s₁)
    hI.integrableOn hI.integrableOn
  have hpieces : edgePiecesOf D δ k c a s₁ F =
      ((1 / x ^ (D.prob.w - 1) : ℝ) : ℂ) *
        ∫ u : ℝ, starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((u : ℂ) + Complex.I / 2)) *
          Complex.exp (Complex.I * ((c * phiDual u x : ℝ) : ℂ)) := by
    unfold edgePiecesOf
    have hsum : (∫ u in Iic (virVr a (-s₁)), starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((u : ℂ) + Complex.I / 2)) *
          Complex.exp (Complex.I * ((c * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ))) +
        (∫ u in virVr a (-s₁)..virVr a s₁, starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((u : ℂ) + Complex.I / 2)) *
          Complex.exp (Complex.I * ((c * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ))) +
        (∫ u in Ioi (virVr a s₁), starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((u : ℂ) + Complex.I / 2)) *
          Complex.exp (Complex.I * ((c * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ))) =
        ∫ u : ℝ, starRingEnd ℂ (UpperE3.upperAmpOf D δ F k ((u : ℂ) + Complex.I / 2)) *
          Complex.exp (Complex.I * ((c * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ)) := by
      linear_combination h1 + h2
    rw [hsum, hx]
  rw [hpieces, hfull]
  push_cast
  ring

end

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_s5Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_s5Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_hHankOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_hHankOf

end FormalResearch.ModularBootstrap.FiveTerm
