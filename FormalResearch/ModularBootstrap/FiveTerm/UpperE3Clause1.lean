module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Err
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3AmpDecay
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Xsplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Comb
public import FormalResearch.ModularBootstrap.Bessel.VCorollaries

/-!
# `E3`, first clause: the Region-II descent `ĥ_0(c'x²/3) e^{c'L(x)} = hankelAmp (cos Θ_x + e)` (`cts:SDV-upper`)

Assembly of the comb representation (`e3_comb_rep`), the descent with `O(1/n)` error (`e3_descent_clean`, `K_δ ≥ K_*(gap(ν_0))`),
the explicit gap of `x_split` (`xsplit_ge_explicit`) and the saddle phase/modulus identities (`clause1_point`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.Upper.Hankel
  FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Ramped

/-- `|arg (1 + ε)| ≤ 2 ‖ε‖` for `‖ε‖ ≤ 1/2`. -/
lemma abs_arg_one_add_le {ε : ℂ} (h : ‖ε‖ ≤ 1 / 2) : |Complex.arg (1 + ε)| ≤ 2 * ‖ε‖ := by
  have hre : 1 / 2 ≤ (1 + ε).re := by
    have := Complex.abs_re_le_norm ε
    rw [Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp this).1]
  have him : |(1 + ε).im| ≤ ‖ε‖ := by
    have := Complex.abs_im_le_norm ε
    simpa using this
  rw [arg_eq_arctan_of_re_pos' (by linarith)]
  refine Real.abs_arctan_le_abs.trans ?_
  rw [abs_div, abs_of_pos (by linarith : 0 < (1 + ε).re), div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg ε, abs_nonneg (1 + ε).im]

/-- The correction phase `θ` is `O(λ + 1/k)`. -/
lemma abs_thetaPh_le {F : ℂ → ℂ} {c x B : ℝ} (_hx : xiStar < x) (_hc : 0 < c) (hk : 1 ≤ 4 * π * c * x / 3)
    (hF : ‖F (bX x)‖ ≤ B) : |thetaPh F c x| ≤ B + 1 / (4 * π * c * x / 3) := by
  set k : ℝ := 4 * π * c * x / 3 with hkdef
  have hk0 : 0 < k := by linarith
  have hε := norm_hankelEps_edge_le hk0 (edgeV x)
  have hb : bX x = (edgeV x : ℂ) + Complex.I / 2 := rfl
  rw [← hb] at hε
  have h2 : 1 / (2 * k) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have harg := abs_arg_one_add_le (ε := hankelEps ((k : ℂ) * bX x)) (hε.1.trans h2)
  unfold thetaPh
  calc |(F (bX x)).im + Complex.arg (1 + hankelEps (((4 * π * c * x / 3 : ℝ) : ℂ) * bX x))|
      ≤ |(F (bX x)).im| + |Complex.arg (1 + hankelEps ((k : ℂ) * bX x))| := abs_add_le _ _
    _ ≤ ‖F (bX x)‖ + 2 * ‖hankelEps ((k : ℂ) * bX x)‖ := add_le_add (Complex.abs_im_le_norm _) harg
    _ ≤ B + 1 / k := by
        have : 2 * ‖hankelEps ((k : ℂ) * bX x)‖ ≤ 1 / k := by
          have := hε.1
          rw [one_div] at this ⊢
          have e : 2 * (2 * k)⁻¹ = k⁻¹ := by field_simp
          linarith
        linarith

lemma one_le_k {c x : ℝ} (hc : 1 ≤ c) (hx : xiStar < x) : c ≤ 4 * π * c * x / 3 := by
  have h := Bessel.three_quarters_le_pi_mul_xiStar
  have : 1 ≤ 4 * π * x / 3 := by nlinarith [Real.pi_pos]
  have hc0 : 0 < c := by linarith
  calc c = c * 1 := (mul_one c).symm
    _ ≤ c * (4 * π * x / 3) := mul_le_mul_of_nonneg_left this hc0.le
    _ = 4 * π * c * x / 3 := by ring

/-- The statement of `e3_clause1` (a named predicate, so that its monotonicity in `C` can be used in the assembly). -/
def E3Clause1 (C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  (∃ θ e : ℝ → ℝ, ∀ x : ℝ, xsplit P.toCutoffParams c ≤ x →
    |θ x| ≤ C * c ^ (-(2 / 3) : ℝ) ∧ |e x| ≤ C * ((c * cumulN x)⁻¹ + c⁻¹) ∧
    hhatProf P c d x * Real.exp (c * Lfun x) =
      hankelAmp (delta P.toCutoffParams c) x *
        (Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2 + DphiPh (delta P.toCutoffParams c) x + θ x) + e x) ∧
    |e x| ≤ C * c⁻¹) ∧
  (∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ x : ℝ, xsplit P.toCutoffParams c ≤ x →
    0 ≤ hankelAmp (delta P.toCutoffParams c) x ∧
      hankelAmp (delta P.toCutoffParams c) x ≤ Cd * Real.exp (-(2 * π * x))) ∧
  xiStar < xsplit P.toCutoffParams c

/-- `E3Clause1` is monotone in the constant (for `c ≥ 1`, so that `c ^ (-2/3) ≥ 0`, and `(c N)⁻¹ ≥ 0` needs `N ≥ 0`). -/
lemma E3Clause1.mono {C C' : ℝ} {P : UpperParams} {c d : ℝ} (hc : 1 ≤ c) (hC1 : 1 ≤ C) (hC : C ≤ C')
    (h : E3Clause1 C P c d) :
    E3Clause1 C' P c d := by
  obtain ⟨⟨θ, e, he⟩, hd, hs⟩ := h
  refine ⟨⟨θ, e, fun x hx => ?_⟩, hd, hs⟩
  obtain ⟨h1, h2, h3, h4⟩ := he x hx
  have hc0 : 0 < c := by linarith
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hc0.le _)), ?_, h3,
    h4.trans (mul_le_mul_of_nonneg_right hC (inv_nonneg.mpr hc0.le))⟩
  refine h2.trans (mul_le_mul_of_nonneg_right hC ?_)
  have hs : 0 ≤ (c * cumulN x)⁻¹ + c⁻¹ :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h2) (by linarith : 0 < C)
  exact hs

/-- **`E3`, first clause** (`cts:SDV-upper`, Lemma C11 (2)): uniformly for `x ≥ x_split`,
`ĥ_0(c'x²/3) e^{c'L(x)} = hankelAmp δ x (cos(2π M_c + π/2 + Δφ_δ + θ) + e)`, `|θ| ≤ C c'^{-2/3}`, `|e| ≤ C((c'N(x))^{-1} + c'^{-1})`.
`θ = Im F(b_x)` for the comb remainder `F` (the `arg(1 + ε_H)` part is absorbed in `e`).  Also exported: `|e| ≤ C/c'`,
`0 ≤ hankelAmp ≤ Cd e^{-2πx}` (`Cd` depends on `c'`, through `δ^{-1/2}`).  Class: proved from `E1`, `E2`; `K_δ ≥ K_min(ν_0)` of
the shell is what makes the exponentially small tails of the descent `O(1/c')`. -/
theorem e3_clause1 (h₁ : E1) (h₂ : E2) : UniformEst fun _ C P c d => E3Clause1 C P c d := by
  obtain ⟨rc, hrc, hcomb⟩ := e3_comb_rep h₁ h₂
  choose! Kst Cer hKst using e3_descent_clean
  obtain ⟨C₃, C₄, hΦall⟩ := edgePhaseData_blaschke
  have hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke := hΦall _ (by norm_num) (by norm_num)
  refine ⟨rc, hrc, fun rs hrs hsr => ?_⟩
  obtain ⟨Rc, hRc, hcP⟩ := hcomb rs hrs hsr
  refine ⟨⟨min Rc.ν0max (kTip / 10), fun ν => max (Rc.Kmin ν) (Kst (xsplitGap ν)), Rc.CIlin, Rc.n0min⟩,
    lt_min hRc (by have := kTip_pos; positivity), fun P0 hP0 => ?_⟩
  have hPc : Rc.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), (le_max_left _ _).trans hP0.2⟩
  have hν10 : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  have hKδ : Kst (xsplitGap P0.ν0) ≤ P0.Kδ := (le_max_right _ _).trans hP0.2
  obtain ⟨C_c, hC_c, hcP'⟩ := hcP P0 hPc
  have hr : 0 < xsplitGap P0.ν0 := xsplitGap_pos P0.ν0_pos
  obtain ⟨-, hCer0, hdesc⟩ := hKst (xsplitGap P0.ν0) hr
  obtain ⟨n₀, hn₀1, hn₀⟩ := hdesc P0.Kδ hKδ
  obtain ⟨c₃, hc₃1, hc₃⟩ := xsplit_ge_explicit P0 hν10
  have hCc0 : 0 < C_c := by linarith
  obtain ⟨cl, hcl1, hcl⟩ := UpperE1.lam_le_of_large (show 0 < 1 / C_c by positivity)
  have hkt := kTip_pos
  obtain ⟨Kd, hKd, hdec⟩ := hankelAmp_le (xsplitGap P0.ν0) 1 hr
  obtain ⟨c₄, hc₄⟩ := eventually_atTop.mp ((tendsto_K_log_div (K := P0.Kδ)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40)))
  refine ⟨max 1 (max (C_c * kTip ^ (-(2 / 3 : ℝ)) + 1) (3 / 2 + Cer (xsplitGap P0.ν0))), le_max_left _ _,
    fun P hP hPR D hD => ?_⟩
  subst hP
  obtain ⟨c₂, hc₂⟩ := hcP' P rfl ⟨hPc, hPR.2.1, hPR.2.2⟩ D hD
  refine ⟨max (max (max c₂ c₃) c₄) (max (max n₀ cl) 1), fun c hc d hd => ?_⟩
  have hc2 : c₂ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hc3 : c₃ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hc4 : c₄ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcn : n₀ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hc))
  have hccl : cl ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hc))
  have hc1 : 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith
  obtain ⟨-, hδ0, hδ10, hlam1, F, hF, hFb, hFherm, hFre, hrep⟩ := hc₂ c hc2 d hd
  have hδK : delta P.toCutoffParams c = P.Kδ * Real.log c / c := by
    unfold delta; rw [Real.rpow_neg_one]; field_simp
  have hsmall : C_c * lam c ≤ 1 := by
    have := hcl c hccl
    calc C_c * lam c ≤ C_c * (1 / C_c) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 1 := by
          have : C_c ≠ 0 := by linarith
          field_simp
  have hFD := combData_of_small hF hFb hFherm hsmall
  have key : ∀ x : ℝ, xsplit P.toCutoffParams c ≤ x → ∃ e : ℝ, |e| ≤ (3 / 2 + Cer (xsplitGap P.ν0)) / c ∧
      hhatProf P c d x * Real.exp (c * Lfun x) =
        hankelAmp (delta P.toCutoffParams c) x *
          (Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2 + DphiPh (delta P.toCutoffParams c) x +
            (F (bX x)).im) + e) := by
    intro x hx
    have hrx : xiStar + xsplitGap P.ν0 ≤ x := (hc₃ c hc3).trans hx
    have hxs : xiStar < x := by linarith
    have hx0 : 0 < x := lt_trans xiStar_pos hxs
    have hk1 : 1 ≤ 4 * π * c * x / 3 := hc1.trans (one_le_k hc1 hxs)
    obtain ⟨err, herr, hedge⟩ := hn₀ (δ := delta P.toCutoffParams c) (n := c) (x := x) (k := 4 * π * c * x / 3)
      (F := F) hcn hδK hrx rfl hFD
    have hrep' := hrep x hx0
    have hI : (∫ v : ℝ, starRingEnd ℂ (upperAmp (delta P.toCutoffParams c) F (4 * π * c * x / 3)
          ((v : ℂ) + Complex.I / 2)) * Complex.exp (Complex.I * ((c * phiDual v x : ℝ) : ℂ))) =
        ∫ v : ℝ, starRingEnd ℂ (Aamp (delta P.toCutoffParams c) F (4 * π * c * x / 3)
          ((v : ℂ) + Complex.I / 2)) * Complex.exp (Complex.I * ((c * phiDual v x : ℝ) : ℂ)) := by
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hb : ((v : ℂ) + Complex.I / 2) ∈ bandUpper (1 / 16) := by
        change |((v : ℂ) + Complex.I / 2).im - 1 / 2| < 1 / 16; simp
      have hlt : ((v : ℂ) + Complex.I / 2).im < 1 / 2 + etaDelta (delta P.toCutoffParams c) := by
        have := (etaDelta_mem hδ0 (by linarith : delta P.toCutoffParams c < 1 / 4)).1
        simp only [Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im, zero_add]
        linarith
      simp only [Aamp_eq_upperAmp hδ0 hδ10 hb hlt]
    have hrep'' := hrep'
    rw [hI] at hrep''
    have hR := rep_eq_of_real hΦ (by norm_num : (0 : ℝ) ≤ 1 / 32) hrep'' hedge
    have hH : -(hhatProf P c d x * Real.exp (c * Lfun x)) = Real.sqrt (2 * c / (3 * x)) *
        (2 * ‖Aamp (delta P.toCutoffParams c) F (4 * π * c * x / 3) (bX x)‖ * √(2 * π / (c * alphaX x)) *
          (Real.cos (c * (edgePhi0Blaschke (bX x)).im + (4 * π * c * x / 3) * edgeV x - π / 2 +
            Complex.arg (Aamp (delta P.toCutoffParams c) F (4 * π * c * x / 3) (bX x))) + err)) := by
      rw [← neg_mul]; exact hR
    obtain ⟨e, he1, he2⟩ := clause1_point hΦ hδ0 hδ10 hxs hc0 hk1 (hFre _) hH rfl
    have hkc : c ≤ 4 * π * c * x / 3 := one_le_k hc1 hxs
    have hk0 : 0 < 4 * π * c * x / 3 := by linarith
    have hε := norm_hankelEps_edge_le hk0 (edgeV x)
    have hbX : bX x = (edgeV x : ℂ) + Complex.I / 2 := rfl
    rw [← hbX] at hε
    have hh2 : 1 / (2 * (4 * π * c * x / 3)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have harg := abs_arg_one_add_le (ε := hankelEps ((((4 * π * c * x / 3 : ℝ)) : ℂ) * bX x)) (hε.1.trans hh2)
    have hargc : |Complex.arg (1 + hankelEps ((((4 * π * c * x / 3 : ℝ)) : ℂ) * bX x))| ≤ 1 / c := by
      refine harg.trans ?_
      have := hε.1
      calc 2 * ‖hankelEps ((((4 * π * c * x / 3 : ℝ)) : ℂ) * bX x)‖ ≤ 2 * (1 / (2 * (4 * π * c * x / 3))) := by linarith
        _ = 1 / (4 * π * c * x / 3) := by field_simp
        _ ≤ 1 / c := one_div_le_one_div_of_le hc0 hkc
    set T0 : ℝ := 2 * π * Mc P.toCutoffParams c x + π / 2 + DphiPh (delta P.toCutoffParams c) x + (F (bX x)).im with hT0
    have hcos : |Real.cos (T0 + Complex.arg (1 + hankelEps ((((4 * π * c * x / 3 : ℝ)) : ℂ) * bX x))) - Real.cos T0| ≤ 1 / c := by
      have := Real.abs_cos_sub_cos_le (T0 + Complex.arg (1 + hankelEps ((((4 * π * c * x / 3 : ℝ)) : ℂ) * bX x))) T0
      rw [add_sub_cancel_left] at this
      exact this.trans hargc
    refine ⟨e + (Real.cos (T0 + Complex.arg (1 + hankelEps ((((4 * π * c * x / 3 : ℝ)) : ℂ) * bX x))) - Real.cos T0), ?_, ?_⟩
    · have h1 : 1 / (2 * (4 * π * c * x / 3)) ≤ 1 / (2 * c) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      calc |e + (Real.cos (T0 + Complex.arg (1 + hankelEps ((((4 * π * c * x / 3 : ℝ)) : ℂ) * bX x))) - Real.cos T0)|
          ≤ |e| + |Real.cos (T0 + Complex.arg (1 + hankelEps ((((4 * π * c * x / 3 : ℝ)) : ℂ) * bX x))) - Real.cos T0| := abs_add_le _ _
        _ ≤ (1 / (2 * (4 * π * c * x / 3)) + |err|) + 1 / c := add_le_add he1 hcos
        _ ≤ (1 / (2 * c) + Cer (xsplitGap P.ν0) / c) + 1 / c := by
            have := herr
            linarith
        _ = (3 / 2 + Cer (xsplitGap P.ν0)) / c := by field_simp; ring
    · unfold Mc at *
      have e1 : thetaPh F c x = (F (bX x)).im + Complex.arg (1 + hankelEps ((((4 * π * c * x / 3 : ℝ)) : ℂ) * bX x)) := rfl
      rw [e1] at he2
      have e2 : 2 * π * (c * cumulN x + OuterStrip.dphi (delta P.toCutoffParams c) x / (2 * π)) + π / 2 +
          DphiPh (delta P.toCutoffParams c) x + ((F (bX x)).im + Complex.arg (1 + hankelEps ((((4 * π * c * x / 3 : ℝ)) : ℂ) * bX x))) =
          T0 + Complex.arg (1 + hankelEps ((((4 * π * c * x / 3 : ℝ)) : ℂ) * bX x)) := by
        rw [hT0]; ring
      rw [e2] at he2
      rw [he2]
      ring
  choose! e he using key
  unfold E3Clause1
  have hCmax : ∀ x, xsplit P.toCutoffParams c ≤ x →
      |e x| ≤ max 1 (max (C_c * kTip ^ (-(2 / 3 : ℝ)) + 1) (3 / 2 + Cer (xsplitGap P.ν0))) * c⁻¹ := by
    intro x hx
    obtain ⟨h1, -⟩ := he x hx
    have hCe : 3 / 2 + Cer (xsplitGap P.ν0) ≤
        max 1 (max (C_c * kTip ^ (-(2 / 3 : ℝ)) + 1) (3 / 2 + Cer (xsplitGap P.ν0))) :=
      (le_max_right _ _).trans' (le_max_right _ _)
    calc |e x| ≤ (3 / 2 + Cer (xsplitGap P.ν0)) / c := h1
      _ ≤ _ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hCe (inv_nonneg.mpr hc0.le)
  refine ⟨⟨fun x => (F (bX x)).im, e, fun x hx => ⟨?_, ?_, ?_, hCmax x hx⟩⟩, ?_, ?_⟩
  · have hFx : ‖F (bX x)‖ ≤ C_c * lam c := (hFb (bX x) (by simp [bX])).1
    have hcp : 0 ≤ c ^ (-(2 / 3 : ℝ)) := (Real.rpow_pos_of_pos hc0 _).le
    rw [lam_eq c hc0] at hFx
    calc |(F (bX x)).im| ≤ ‖F (bX x)‖ := Complex.abs_im_le_norm _
      _ ≤ (C_c * kTip ^ (-(2 / 3 : ℝ))) * c ^ (-(2 / 3 : ℝ)) := by linarith
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hcp
          have hCm : C_c * kTip ^ (-(2 / 3 : ℝ)) + 1 ≤
              max 1 (max (C_c * kTip ^ (-(2 / 3 : ℝ)) + 1) (3 / 2 + Cer (xsplitGap P.ν0))) :=
            (le_max_left _ _).trans (le_max_right _ _)
          linarith
  · have hrx : xiStar + xsplitGap P.ν0 ≤ x := (hc₃ c hc3).trans hx
    have hxs : xiStar < x := by linarith
    have hN : 0 ≤ (c * cumulN x)⁻¹ := inv_nonneg.mpr (mul_nonneg hc0.le (cumulN_nonneg hxs.le))
    obtain ⟨h1, -⟩ := he x hx
    set Cmax := max 1 (max (C_c * kTip ^ (-(2 / 3 : ℝ)) + 1) (3 / 2 + Cer (xsplitGap P.ν0))) with hCmax
    have hCe : 3 / 2 + Cer (xsplitGap P.ν0) ≤ Cmax := (le_max_right _ _).trans' (le_max_right _ _)
    have hC0 : 0 ≤ Cmax := (zero_le_one).trans (le_max_left _ _)
    calc |e x| ≤ (3 / 2 + Cer (xsplitGap P.ν0)) / c := h1
      _ ≤ Cmax * c⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hCe (inv_nonneg.mpr hc0.le)
      _ ≤ _ := by nlinarith [mul_nonneg hC0 hN]
  · exact (he x hx).2
  · refine ⟨Kd * delta P.toCutoffParams c ^ (-(1 / 2 : ℝ)), by positivity, fun x hx => ⟨?_, ?_⟩⟩
    · have hrx : xiStar + xsplitGap P.ν0 ≤ x := (hc₃ c hc3).trans hx
      have hxs : xiStar < x := by linarith
      have hx0 : 0 < x := lt_trans xiStar_pos hxs
      have hF' := edgeF'_edgeV_pos hxs
      rw [hankelAmp_eq hxs]
      positivity
    have hrx : xiStar + xsplitGap P.ν0 ≤ x := (hc₃ c hc3).trans hx
    have hxs : xiStar < x := by linarith
    have hk1 : 1 ≤ 4 * π * c * x / 3 := hc1.trans (one_le_k hc1 hxs)
    have hδ40 : delta P.toCutoffParams c < 1 / 40 := by rw [hδK]; exact hc₄ c hc4
    have := hdec (δ := delta P.toCutoffParams c) (x := x) (k := 4 * π * c * x / 3) (F := F) hδ0 hδ40 hrx hk1
      (fun b hb => (hFD.bd b hb).1) (hFre _)
    simpa [mul_assoc] using this
  · exact lt_of_lt_of_le (by linarith [hr]) (hc₃ c hc3)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_clause1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_clause1

/-! ### General-weight first clause (`D : UpperDatum`) -/

/-- General-weight version of `rep_eq_of_real` with the `x^{-p}` factor from order-`p` Hankel. -/
lemma rep_eq_of_real_div_pow (p : ℕ) {δ C₃ C₄ : ℝ} (hΦ : EdgePhaseData δ C₃ C₄ edgePhi0Blaschke)
    (hδ : 0 ≤ δ) {x n R r : ℝ} {A : ℂ → ℂ} (hx : 0 < x)
    (hrep : (R : ℂ) = ((Real.sqrt (2 * n / (3 * x)) / x ^ p : ℝ) : ℂ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
      ∫ v : ℝ, starRingEnd ℂ (A ((v : ℂ) + Complex.I / 2)) *
        Complex.exp (Complex.I * ((n * phiDual v x : ℝ) : ℂ)))
    (hE : edgeIntegral edgePhi0Blaschke x n A = (r : ℂ)) :
    R = (Real.sqrt (2 * n / (3 * x)) / x ^ p) * r := by
  have hxp : x ^ p ≠ 0 := pow_ne_zero p hx.ne'
  have hrep' : ((R * x ^ p : ℝ) : ℂ) = (Real.sqrt (2 * n / (3 * x)) : ℝ) *
      Complex.exp ((π : ℂ) * Complex.I / 4) *
      ∫ v : ℝ, starRingEnd ℂ (A ((v : ℂ) + Complex.I / 2)) *
        Complex.exp (Complex.I * ((n * phiDual v x : ℝ) : ℂ)) := by
    have hmul : ((Real.sqrt (2 * n / (3 * x)) / x ^ p : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ) =
        ((Real.sqrt (2 * n / (3 * x)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hxp]
    rw [Complex.ofReal_mul, hrep]
    generalize (∫ v : ℝ, starRingEnd ℂ (A ((v : ℂ) + Complex.I / 2)) *
        Complex.exp (Complex.I * ((n * phiDual v x : ℝ) : ℂ))) = Ival
    calc (((Real.sqrt (2 * n / (3 * x)) / x ^ p : ℝ) : ℂ) * Complex.exp ((π : ℂ) * Complex.I / 4) * Ival) *
          ((x ^ p : ℝ) : ℂ)
        = (((Real.sqrt (2 * n / (3 * x)) / x ^ p : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ)) *
            Complex.exp ((π : ℂ) * Complex.I / 4) * Ival := by ring
      _ = _ := by rw [hmul]
  have h1 := rep_eq_of_real hΦ hδ hrep' hE
  rw [div_mul_eq_mul_div, eq_div_iff hxp]
  exact h1

/-- General-weight statement of `e3_clause1Of` (monotone in `C`). -/
def E3Clause1Of (D : UpperDatum) (C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  (∃ θ e : ℝ → ℝ, ∀ x : ℝ, UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x →
    |θ x| ≤ C * c ^ (-(2 / 3) : ℝ) ∧ |e x| ≤ C * ((c * cumulN x)⁻¹ + c⁻¹) ∧
    hhatProfOf D P c d x * Real.exp (c * Lfun x) =
      hankelAmpOf D (delta P.toCutoffParams c) x *
        (Real.cos (2 * π * UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c x + π / 2 +
          DphiPh (delta P.toCutoffParams c) x + θ x) + e x) ∧
    |e x| ≤ C * c⁻¹) ∧
  (∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ x : ℝ, UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x →
    0 ≤ hankelAmpOf D (delta P.toCutoffParams c) x ∧
      hankelAmpOf D (delta P.toCutoffParams c) x ≤ Cd * Real.exp (-(2 * π * x))) ∧
  xiStar < UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c

lemma E3Clause1Of.mono {D : UpperDatum} {C C' : ℝ} {P : UpperParams} {c d : ℝ} (hc : 1 ≤ c)
    (hC1 : 1 ≤ C) (hC : C ≤ C') (h : E3Clause1Of D C P c d) :
    E3Clause1Of D C' P c d := by
  obtain ⟨⟨θ, e, he⟩, hd, hs⟩ := h
  refine ⟨⟨θ, e, fun x hx => ?_⟩, hd, hs⟩
  obtain ⟨h1, h2, h3, h4⟩ := he x hx
  have hc0 : 0 < c := by linarith
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hc0.le _)), ?_, h3,
    h4.trans (mul_le_mul_of_nonneg_right hC (inv_nonneg.mpr hc0.le))⟩
  refine h2.trans (mul_le_mul_of_nonneg_right hC ?_)
  exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h2) (by linarith : 0 < C)

/-- **`E3`, first clause at general weight** (`cts:SDV-upper`, `ctu:upper-transfer`, Lemma C11 (2)). -/
theorem e3_clause1Of (D : UpperDatum) (h₁ : UpperE1.E1Of D) (h₂ : UpperE2.E2Of D) :
    UniformEst fun _ C P c d => E3Clause1Of D C P c d := by
  obtain ⟨rc, hrc, hcomb⟩ := e3_comb_repOf D h₁ h₂
  choose! Kst Cer hKst using e3_descent_cleanOf D
  obtain ⟨C₃, C₄, hΦall⟩ := edgePhaseData_blaschke
  have hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke := hΦall _ (by norm_num) (by norm_num)
  set p : ℕ := D.prob.w - 1 with hp
  obtain ⟨Cε, hCε, hεall⟩ := exists_norm_hankelEpsOrd_le p
  refine ⟨rc, hrc, fun rs hrs hsr => ?_⟩
  obtain ⟨Rc, hRc, hcP⟩ := hcomb rs hrs hsr
  refine ⟨⟨min Rc.ν0max (kTip / 10), fun ν => max (Rc.Kmin ν) (Kst (xsplitGap ν)), Rc.CIlin, Rc.n0min⟩,
    lt_min hRc (by have := kTip_pos; positivity), fun P0 hP0 => ?_⟩
  have hPc : Rc.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), (le_max_left _ _).trans hP0.2⟩
  have hν10 : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  have hKδ : Kst (xsplitGap P0.ν0) ≤ P0.Kδ := (le_max_right _ _).trans hP0.2
  obtain ⟨C_c, hC_c, hcP'⟩ := hcP P0 hPc
  have hr : 0 < xsplitGap P0.ν0 := xsplitGap_pos P0.ν0_pos
  obtain ⟨-, hCer0, hdesc⟩ := hKst (xsplitGap P0.ν0) hr
  obtain ⟨n₀, hn₀1, hn₀⟩ := hdesc P0.Kδ hKδ
  obtain ⟨c₃, hc₃1, hc₃⟩ := xsplitOf_ge_explicit D.toOuterTipDatum P0 hν10
  have hCc0 : 0 < C_c := by linarith
  obtain ⟨cl, hcl1, hcl⟩ := UpperE1.lam_le_of_large (show 0 < 1 / C_c by positivity)
  have hkt := kTip_pos
  obtain ⟨k₀, Kd, hk₀8, hKd, hdec⟩ := hankelAmpOf_le D (xsplitGap P0.ν0) 1 hr
  obtain ⟨c₄, hc₄⟩ := eventually_atTop.mp ((tendsto_K_log_div (K := P0.Kδ)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40)))
  set Cmain : ℝ := 6 * Cε + (3 / 2) * Cer (xsplitGap P0.ν0) with hCmain
  refine ⟨max 1 (max (C_c * kTip ^ (-(2 / 3 : ℝ)) + 1) Cmain), le_max_left _ _,
    fun P hP hPR Dom hDom => ?_⟩
  subst hP
  obtain ⟨c₂, hc₂⟩ := hcP' P rfl ⟨hPc, hPR.2.1, hPR.2.2⟩ Dom hDom
  refine ⟨max (max (max c₂ c₃) c₄) (max (max n₀ cl) (max k₀ (max (4 * Cε + 1) 8))), fun c hc d hd => ?_⟩
  have hc2 : c₂ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hc3 : c₃ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hc4 : c₄ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcn : n₀ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hc))
  have hccl : cl ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hc))
  have hck0 : k₀ ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hcCε : 4 * Cε + 1 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc)))
  have hc8 : 8 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc)))
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨-, hδ0, hδ10, hlam1, F, hF, hFb, hFherm, hFre, hrep⟩ := hc₂ c hc2 d hd
  have hδK : delta P.toCutoffParams c = P.Kδ * Real.log c / c := by
    unfold delta; rw [Real.rpow_neg_one]; field_simp
  have hsmall : C_c * lam c ≤ 1 := by
    have := hcl c hccl
    calc C_c * lam c ≤ C_c * (1 / C_c) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 1 := mul_one_div_cancel (by linarith)
  have hFD := combData_of_small hF hFb hFherm hsmall
  have key : ∀ x : ℝ, UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x →
      ∃ e : ℝ, |e| ≤ Cmain / c ∧
        hhatProfOf D P c d x * Real.exp (c * Lfun x) =
          hankelAmpOf D (delta P.toCutoffParams c) x *
            (Real.cos (2 * π * UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c x + π / 2 +
              DphiPh (delta P.toCutoffParams c) x + (F (bX x)).im) + e) := by
    intro x hx
    have hrx : xiStar + xsplitGap P.ν0 ≤ x := (hc₃ c hc3).trans hx
    have hxs : xiStar < x := by linarith
    have hx0 : 0 < x := lt_trans xiStar_pos hxs
    have hkc : c ≤ 4 * π * c * x / 3 := one_le_k hc1 hxs
    set k : ℝ := 4 * π * c * x / 3 with hkdef
    have hk0 : 0 < k := by linarith
    have hbim : (bX x).im = 1 / 2 := by simp [bX]
    have hkim : 0 < ((k : ℂ) * bX x).im := by rw [Complex.im_ofReal_mul, hbim]; positivity
    have hnk : k / 2 ≤ ‖(k : ℂ) * bX x‖ := by
      have h1 := Complex.abs_im_le_norm ((k : ℂ) * bX x)
      rw [Complex.im_ofReal_mul, hbim, abs_of_pos (by positivity)] at h1; linarith
    have hε_le : ‖hankelEpsOrd p ((k : ℂ) * bX x)‖ ≤ (2 * Cε) / k := by
      refine (hεall ((k : ℂ) * bX x) hkim (by linarith)).trans ?_
      calc Cε / ‖(k : ℂ) * bX x‖ ≤ Cε / (k / 2) := div_le_div_of_nonneg_left hCε (by positivity) hnk
        _ = 2 * Cε / k := by field_simp
    have hε_half : ‖hankelEpsOrd p ((k : ℂ) * bX x)‖ ≤ 1 / 2 := by
      refine hε_le.trans ?_
      rw [div_le_iff₀ hk0]; linarith
    obtain ⟨err, herr, hedge⟩ := hn₀ (δ := delta P.toCutoffParams c) (n := c) (x := x) (k := k)
      (F := F) hcn hδK hrx rfl hFD
    have hrep' := hrep x hx0
    have hI : (∫ v : ℝ, starRingEnd ℂ (upperAmpOf D (delta P.toCutoffParams c) F k
          ((v : ℂ) + Complex.I / 2)) * Complex.exp (Complex.I * ((c * phiDual v x : ℝ) : ℂ))) =
        ∫ v : ℝ, starRingEnd ℂ (AampOf D (delta P.toCutoffParams c) F k
          ((v : ℂ) + Complex.I / 2)) * Complex.exp (Complex.I * ((c * phiDual v x : ℝ) : ℂ)) := by
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hb : ((v : ℂ) + Complex.I / 2) ∈ bandUpper (1 / 16) := by
        change |((v : ℂ) + Complex.I / 2).im - 1 / 2| < 1 / 16; simp
      have hlt : ((v : ℂ) + Complex.I / 2).im < 1 / 2 + etaDelta (delta P.toCutoffParams c) := by
        have := (etaDelta_mem hδ0 (by linarith : delta P.toCutoffParams c < 1 / 4)).1
        simp only [Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im, zero_add]
        linarith
      simp only [AampOf_eq_upperAmpOf D hδ0 hδ10 hb hlt]
    rw [hI] at hrep'
    have hR := rep_eq_of_real_div_pow p hΦ (by norm_num : (0 : ℝ) ≤ 1 / 32) hx0 hrep' hedge
    have hH : -(hhatProfOf D P c d x * Real.exp (c * Lfun x)) =
        (Real.sqrt (2 * c / (3 * x)) / x ^ p) *
          (2 * ‖AampOf D (delta P.toCutoffParams c) F k (bX x)‖ * √(2 * π / (c * alphaX x)) *
            (Real.cos (c * (edgePhi0Blaschke (bX x)).im + k * edgeV x - π / 2 +
              Complex.arg (AampOf D (delta P.toCutoffParams c) F k (bX x))) + err)) := by
      rw [← neg_mul]; exact hR
    obtain ⟨e, he1, he2⟩ := clause1_pointOf D (Cε := 2 * Cε) hΦ hδ0 hδ10 hxs hc0 (by positivity)
      hε_le hε_half (hFre _) hH rfl
    have harg := abs_arg_one_add_le (ε := hankelEpsOrd p ((k : ℂ) * bX x)) hε_half
    have hargc : |Complex.arg (ampF4Ord p k (bX x))| ≤ 4 * Cε / c := by
      unfold ampF4Ord
      refine harg.trans ?_
      calc 2 * ‖hankelEpsOrd p ((k : ℂ) * bX x)‖ ≤ 2 * (2 * Cε / k) := by linarith
        _ = 4 * Cε / k := by ring
        _ ≤ 4 * Cε / c := div_le_div_of_nonneg_left (by positivity) hc0 hkc
    set T0 : ℝ := 2 * π * UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c x + π / 2 +
        DphiPh (delta P.toCutoffParams c) x + (F (bX x)).im with hT0
    have hcos : |Real.cos (T0 + Complex.arg (ampF4Ord p k (bX x))) - Real.cos T0| ≤ 4 * Cε / c := by
      have := Real.abs_cos_sub_cos_le (T0 + Complex.arg (ampF4Ord p k (bX x))) T0
      rw [add_sub_cancel_left] at this
      exact this.trans hargc
    refine ⟨e + (Real.cos (T0 + Complex.arg (ampF4Ord p k (bX x))) - Real.cos T0), ?_, ?_⟩
    · have h1 : 2 * Cε / k ≤ 2 * Cε / c := div_le_div_of_nonneg_left (by positivity) hc0 hkc
      calc |e + (Real.cos (T0 + Complex.arg (ampF4Ord p k (bX x))) - Real.cos T0)|
          ≤ |e| + |Real.cos (T0 + Complex.arg (ampF4Ord p k (bX x))) - Real.cos T0| := abs_add_le _ _
        _ ≤ (2 * Cε / k + (3 / 2) * |err|) + 4 * Cε / c := add_le_add he1 hcos
        _ ≤ (2 * Cε / c + (3 / 2) * (Cer (xsplitGap P.ν0) / c)) + 4 * Cε / c := by
            have := herr; linarith
        _ = Cmain / c := by rw [hCmain]; ring
    · unfold UpperE1.McOf at *
      have e1 : thetaPhOf p F c x = (F (bX x)).im + Complex.arg (ampF4Ord p k (bX x)) := rfl
      rw [e1] at he2
      have e2 : 2 * π * (c * cumulN x + D.dphi (delta P.toCutoffParams c) x / (2 * π)) + π / 2 +
          DphiPh (delta P.toCutoffParams c) x + ((F (bX x)).im + Complex.arg (ampF4Ord p k (bX x))) =
          T0 + Complex.arg (ampF4Ord p k (bX x)) := by rw [hT0]; ring
      rw [e2] at he2
      rw [he2]; ring
  choose! e he using key
  unfold E3Clause1Of
  have hCmax : ∀ x, UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x →
      |e x| ≤ max 1 (max (C_c * kTip ^ (-(2 / 3 : ℝ)) + 1) Cmain) * c⁻¹ := by
    intro x hx
    obtain ⟨h1, -⟩ := he x hx
    have hCe : Cmain ≤ max 1 (max (C_c * kTip ^ (-(2 / 3 : ℝ)) + 1) Cmain) :=
      (le_max_right _ _).trans' (le_max_right _ _)
    calc |e x| ≤ Cmain / c := h1
      _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hCe (inv_nonneg.mpr hc0.le)
  refine ⟨⟨fun x => (F (bX x)).im, e, fun x hx => ⟨?_, ?_, ?_, hCmax x hx⟩⟩, ?_, ?_⟩
  · have hFx : ‖F (bX x)‖ ≤ C_c * lam c := (hFb (bX x) (by simp [bX])).1
    have hcp : 0 ≤ c ^ (-(2 / 3 : ℝ)) := (Real.rpow_pos_of_pos hc0 _).le
    rw [lam_eq c hc0] at hFx
    calc |(F (bX x)).im| ≤ ‖F (bX x)‖ := Complex.abs_im_le_norm _
      _ ≤ (C_c * kTip ^ (-(2 / 3 : ℝ))) * c ^ (-(2 / 3 : ℝ)) := by linarith
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hcp
          have hCm : C_c * kTip ^ (-(2 / 3 : ℝ)) + 1 ≤
              max 1 (max (C_c * kTip ^ (-(2 / 3 : ℝ)) + 1) Cmain) :=
            (le_max_left _ _).trans (le_max_right _ _)
          linarith
  · have hrx : xiStar + xsplitGap P.ν0 ≤ x := (hc₃ c hc3).trans hx
    have hxs : xiStar < x := by linarith
    have hN : 0 ≤ (c * cumulN x)⁻¹ := inv_nonneg.mpr (mul_nonneg hc0.le (cumulN_nonneg hxs.le))
    obtain ⟨h1, -⟩ := he x hx
    set Cmax := max 1 (max (C_c * kTip ^ (-(2 / 3 : ℝ)) + 1) Cmain) with hCmax_def
    have hCe : Cmain ≤ Cmax := (le_max_right _ _).trans' (le_max_right _ _)
    have hC0 : 0 ≤ Cmax := zero_le_one.trans (le_max_left _ _)
    calc |e x| ≤ Cmain / c := h1
      _ ≤ Cmax * c⁻¹ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hCe (inv_nonneg.mpr hc0.le)
      _ ≤ _ := by nlinarith [mul_nonneg hC0 hN]
  · exact (he x hx).2
  · refine ⟨Kd * delta P.toCutoffParams c ^ (-(1 / 2 : ℝ)), by positivity, fun x hx => ⟨?_, ?_⟩⟩
    · have hrx : xiStar + xsplitGap P.ν0 ≤ x := (hc₃ c hc3).trans hx
      have hxs : xiStar < x := by linarith
      have hx0 : 0 < x := lt_trans xiStar_pos hxs
      have hF' := edgeF'_edgeV_pos hxs
      rw [hankelAmpOf_eq D hxs]
      positivity
    · have hrx : xiStar + xsplitGap P.ν0 ≤ x := (hc₃ c hc3).trans hx
      have hxs : xiStar < x := by linarith
      have hk_ge : k₀ ≤ 4 * π * c * x / 3 := hck0.trans (one_le_k hc1 hxs)
      have hδ40 : delta P.toCutoffParams c < 1 / 40 := by rw [hδK]; exact hc₄ c hc4
      have := hdec (δ := delta P.toCutoffParams c) (x := x) (k := 4 * π * c * x / 3) (F := F) hδ0 hδ40 hrx hk_ge
        (fun b hb => (hFD.bd b hb).1) (hFre _)
      simpa [mul_assoc] using this
  · exact lt_of_lt_of_le (by linarith [hr]) (hc₃ c hc3)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_clause1Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_clause1Of

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
