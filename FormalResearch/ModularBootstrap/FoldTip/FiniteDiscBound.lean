module

public import FormalResearch.ModularBootstrap.FoldTip.HBQuadratureLinear

/-!
# Finite-Disc Bound at Fixed Hermite–Biehler Levels (`ft:riesz`, Lemma FT-R)

Formalises Lemma FT-R (`ft:riesz`, `CFT/sign_uncertainty/paper/fold_tip_universality.tex`,
lines 207–274) for every polynomial Hermite–Biehler level `D : ShellHBData` (both `D.Q = 0`
and `D.Q ≠ 0`), split cleanly into three modular bounds:

* `ft_riesz_node_lower`: lower bound on the real part of the tapered quadrature node sum;
* `ft_riesz_line_upper`: upper bound on the real part of the tapered line integral on `[-R, R]`;
* `ft_riesz_arc_bound`: exponential arc-error bound via `hb_defect_ball_split`;
* `ft_riesz`: **Lemma FT-R (`ft:riesz`)** — finite-disc gap bound
  `x ≤ C' * (d + υ + Real.log W / W + η + W ^ 2 * r)`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set Polynomial
open scoped Real

namespace FormalResearch.ModularBootstrap.FoldTip

open FormalResearch.Special FormalResearch.SignUncertainty
  FormalResearch.ModularBootstrap.ConcreteBootstrap

private lemma ft_riesz_node_lower (D : ShellHBData) {M s θ C_w W R x d r : ℝ} {k : ℕ}
    {p : ℂ → ℂ} {vSite : ℝ → ℝ}
    (hM : 0 ≤ M) (hs : 0 < s) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 2)
    (hθ_bal : 2 * M * θ * hbTopWeights D ≤ s * hbWeight D (D.tm : ℂ) / 4)
    (hC_w : ∀ R' : ℝ, 1 ≤ R' → ∑ z ∈ hbZerosInDisc D R', hbWeight D z ≤ C_w * R')
    (hR_ge8 : 8 ≤ R) (hR_le_W2 : R ≤ W ^ 2)
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hd1 : d ≤ 1 / 2) (hr0 : 0 ≤ r)
    (hMS_le_R : D.S.sup' D.S_nonempty (fun t => |t|) + 2 ≤ R)
    (hk1_div_R : ((k : ℝ) + 1) * (D.S.sup' D.S_nonempty (fun t => |t|) + 4) / R ≤ 1 / 2)
    (hp_hol : AnalyticOnNhd ℂ p (closedBall (0 : ℂ) (W ^ 2)))
    (hp_band : ∀ u ∈ Icc (-W ^ 2) (D.tm + x), -r ≤ (p (u : ℂ)).re)
    (hp_sites : ∀ t ∈ D.S.erase D.tm, |vSite t - t| ≤ d ∧ -r ≤ (p (vSite t : ℂ)).re ∧
      ∀ u ∈ Icc (t - 1) (t + 1), ‖deriv p (u : ℂ)‖ ≤ M)
    (hp_term : s * x - r ≤ (p (((D.tm + θ * x : ℝ) : ℂ))).re) :
    s * hbWeight D (D.tm : ℂ) / 4 * x - 2 * M * hbTopWeights D * d - 2 * C_w * R * r ≤
      (∑ z ∈ hbZerosInDisc D R,
        ((1 + z / (R : ℂ)) ^ (k + 1) * p (z + ((θ * x : ℝ) : ℂ))) *
          (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2)).re := by
  classical
  let M_S : ℝ := D.S.sup' D.S_nonempty (fun t => |t|)
  let ℓ : ℝ := θ * x
  have hR_pos : 0 < R := by linarith only [hR_ge8]
  have hℓ_pos : 0 < ℓ := mul_pos hθ_pos hx0
  have hℓ_le : ℓ ≤ 1 / 4 := by dsimp only [ℓ]; nlinarith only [hθ_le, hx1, hθ_pos, hx0]
  have hℓ_le_x : ℓ ≤ x := by dsimp only [ℓ]; nlinarith only [hθ_le, hx0]
  have htm_neg : D.tm < -2 := by
    have h1 := D.tm_le_airyZero_one
    have h2 := airyZero_one.2
    linarith only [h1, h2]
  rw [Complex.re_sum]
  have hS_sub : D.S.image (fun t : ℝ => (t : ℂ)) ⊆ hbZerosInDisc D R := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨t, htS, rfl⟩ := hz
    refine (mem_hbZerosInDisc D).mpr ⟨D.S_zero htS, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : |t| ≤ M_S := Finset.le_sup' (fun s => |s|) htS
    linarith only [h1, hMS_le_R]
  have htaper_S : ∀ t ∈ D.S, (1 / 2 : ℝ) ≤ (1 + t / R) ^ (k + 1) ∧ (1 + t / R) ^ (k + 1) ≤ 2 := by
    intro t ht
    have ht_abs : |t| ≤ M_S := Finset.le_sup' (fun s => |s|) ht
    have ht_lo : -M_S / R ≤ t / R := div_le_div_of_nonneg_right (abs_le.mp ht_abs).1 hR_pos.le
    have ht_hi : t / R ≤ M_S / R := div_le_div_of_nonneg_right (abs_le.mp ht_abs).2 hR_pos.le
    have hMR_le : M_S / R ≤ 1 := (div_le_one hR_pos).mpr (by linarith only [hMS_le_R])
    have hneg_MR : -M_S / R = -(M_S / R) := by ring
    have hkMR_le : ((k : ℝ) + 1) * M_S / R ≤ 1 / 2 := by
      have h1 : M_S ≤ M_S + 4 := by linarith only []
      have h2 : ((k : ℝ) + 1) * M_S / R ≤ ((k : ℝ) + 1) * (M_S + 4) / R := by gcongr
      exact h2.trans hk1_div_R
    constructor
    · have hbern := one_add_mul_le_pow (a := -M_S / R) (by linarith only [hMR_le, hneg_MR]) (k + 1)
      have hmono : (1 + -M_S / R) ^ (k + 1) ≤ (1 + t / R) ^ (k + 1) :=
        pow_le_pow_left₀ (by linarith only [hMR_le, hneg_MR]) (by linarith only [ht_lo]) (k + 1)
      have heq : 1 + ((k + 1 : ℕ) : ℝ) * (-M_S / R) = 1 - ((k : ℝ) + 1) * M_S / R := by push_cast; ring
      linarith only [hbern, hmono, heq, hkMR_le]
    · have h1 : (1 + t / R) ^ (k + 1) ≤ (Real.exp (M_S / R)) ^ (k + 1) :=
        pow_le_pow_left₀ (by linarith only [ht_lo, hMR_le, hneg_MR])
          (le_trans (by linarith only [ht_hi]) (Real.add_one_le_exp (M_S / R))) (k + 1)
      rw [← Real.exp_nat_mul] at h1
      have h2 : Real.exp (((k + 1 : ℕ) : ℝ) * (M_S / R)) ≤ Real.exp (1 / 2) := by
        apply Real.exp_le_exp.mpr
        have : ((k + 1 : ℕ) : ℝ) * (M_S / R) = ((k : ℝ) + 1) * M_S / R := by push_cast; ring
        linarith only [this, hkMR_le]
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [hsq, this, Real.exp_pos (1 / 2 : ℝ)]
      exact h1.trans (h2.trans hexp_half)
  have hterm : ∀ z ∈ hbZerosInDisc D R,
      (if z.re = D.tm then s * hbWeight D z / 2 * x - 2 * hbWeight D z * r
       else if z.re ∈ D.S then -(2 * M * (ℓ + d) * hbWeight D z) - 2 * hbWeight D z * r
       else -(hbWeight D z * r)) ≤
      (((1 + z / (R : ℂ)) ^ (k + 1) * p (z + (ℓ : ℂ))) *
        (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2)).re := by
    intro z hz
    obtain ⟨hz0, hzR⟩ := (mem_hbZerosInDisc D).mp hz
    have hzr := airyPQ_zero_eq_ofReal D.hHB hz0
    have hwt := hbWeight_real_of_zero D hz0
    have hwt_nn := hbWeight_nonneg_of_zero D hz0
    have hre_eq : (((1 + z / (R : ℂ)) ^ (k + 1) * p (z + (ℓ : ℂ))) *
        (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2)).re =
        (1 + z.re / R) ^ (k + 1) * (p (((z.re + ℓ : ℝ) : ℂ))).re * hbWeight D z := by
      have hpow : (1 + z / (R : ℂ)) ^ (k + 1) = (((1 + z.re / R) ^ (k + 1) : ℝ) : ℂ) := by
        rw [hzr]; simp only [Complex.ofReal_re, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div]
      have harg : z + (ℓ : ℂ) = (((z.re + ℓ : ℝ) : ℂ)) := by
        rw [hzr]; simp only [Complex.ofReal_re, Complex.ofReal_add]
      rw [hpow, harg, hwt, Complex.re_mul_ofReal, Complex.re_ofReal_mul]
    rw [hre_eq]
    by_cases hztm : z.re = D.tm
    · simp only [hztm, ↓reduceIte]
      obtain ⟨ht_lo, ht_hi⟩ := htaper_S D.tm D.tm_mem
      have h1 : (1 + D.tm / R) ^ (k + 1) * (s * x - r) ≤
          (1 + D.tm / R) ^ (k + 1) * (p (((D.tm + ℓ : ℝ) : ℂ))).re :=
        mul_le_mul_of_nonneg_left hp_term (by linarith only [ht_lo])
      have h_sx := mul_le_mul_of_nonneg_right ht_lo (mul_nonneg hs.le hx0.le)
      have h_r := mul_le_mul_of_nonneg_right ht_hi hr0
      have h2 : s / 2 * x - 2 * r ≤ (1 + D.tm / R) ^ (k + 1) * (s * x - r) := by
        nlinarith only [h_sx, h_r]
      nlinarith only [h1, h2, hwt_nn]
    · simp only [hztm, ↓reduceIte]
      by_cases hzS : z.re ∈ D.S
      · simp only [hzS, ↓reduceIte]
        obtain ⟨ht_lo, ht_hi⟩ := htaper_S z.re hzS
        have hz_er : z.re ∈ D.S.erase D.tm := Finset.mem_erase.mpr ⟨hztm, hzS⟩
        obtain ⟨hv_diff, hv_sign, hder_bd⟩ := hp_sites z.re hz_er
        let a_mv := min (vSite z.re) (z.re + ℓ)
        let b_mv := max (vSite z.re) (z.re + ℓ)
        have hsub_1 : Icc a_mv b_mv ⊆ Icc (z.re - 1) (z.re + 1) := by
          intro u hu
          have hv_lo : z.re - 1 ≤ vSite z.re := by linarith only [(abs_le.mp hv_diff).1, hd1]
          have hv_hi : vSite z.re ≤ z.re + 1 := by linarith only [(abs_le.mp hv_diff).2, hd1]
          exact ⟨le_trans (le_min hv_lo (by linarith only [hℓ_pos])) hu.1,
            le_trans hu.2 (max_le hv_hi (by linarith only [hℓ_le]))⟩
        have hmv : |(p (((z.re + ℓ : ℝ) : ℂ))).re - (p (vSite z.re : ℂ)).re| ≤ M * (ℓ + d) := by
          have hdiff_mv : ∀ u ∈ Icc a_mv b_mv,
              HasDerivAt (fun t : ℝ => (p (t : ℂ)).re) (deriv p (u : ℂ)).re u := by
            intro u hu
            have hu_W2 : |u| ≤ W ^ 2 := by
              have hu1 := hsub_1 hu
              have hzM : |z.re| ≤ M_S := Finset.le_sup' (fun s => |s|) hzS
              exact abs_le.mpr ⟨by linarith only [hu1.1, (abs_le.mp hzM).1, hMS_le_R, hR_le_W2],
                by linarith only [hu1.2, (abs_le.mp hzM).2, hMS_le_R, hR_le_W2]⟩
            have hball : (u : ℂ) ∈ closedBall (0 : ℂ) (W ^ 2) := by
              rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hu_W2
            exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
              (hp_hol (u : ℂ) hball).differentiableAt.hasDerivAt.comp_ofReal
          have hlip : ∀ u ∈ Icc a_mv b_mv, ‖(deriv p (u : ℂ)).re‖ ≤ M := fun u hu =>
            (Complex.abs_re_le_norm _).trans (hder_bd u (hsub_1 hu))
          have hdist := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun t : ℝ => (p (t : ℂ)).re) (f' := fun u => (deriv p (u : ℂ)).re)
            (fun u hu => (hdiff_mv u hu).hasDerivWithinAt) hlip (convex_Icc a_mv b_mv)
            (⟨min_le_left _ _, le_max_left _ _⟩ : vSite z.re ∈ Icc a_mv b_mv)
            (⟨min_le_right _ _, le_max_right _ _⟩ : z.re + ℓ ∈ Icc a_mv b_mv)
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hdist
          have hgap : |z.re + ℓ - vSite z.re| ≤ ℓ + d := by
            calc |z.re + ℓ - vSite z.re| = |ℓ - (vSite z.re - z.re)| := by ring_nf
              _ ≤ |ℓ| + |vSite z.re - z.re| := abs_sub _ _
              _ ≤ ℓ + d := by rw [abs_of_pos hℓ_pos]; linarith only [hv_diff]
          exact hdist.trans (mul_le_mul_of_nonneg_left hgap hM)
        have hp_lb : -(M * (ℓ + d)) - r ≤ (p (((z.re + ℓ : ℝ) : ℂ))).re := by
          linarith only [(abs_le.mp hmv).1, hv_sign]
        have h1 : (1 + z.re / R) ^ (k + 1) * (-(M * (ℓ + d)) - r) ≤
            (1 + z.re / R) ^ (k + 1) * (p (((z.re + ℓ : ℝ) : ℂ))).re :=
          mul_le_mul_of_nonneg_left hp_lb (by linarith only [ht_lo])
        have h2 : -(2 * M * (ℓ + d)) - 2 * r ≤ (1 + z.re / R) ^ (k + 1) * (-(M * (ℓ + d)) - r) := by
          have hnn : 0 ≤ M * (ℓ + d) + r := by
            have hd_nn : 0 ≤ d := le_trans (abs_nonneg _) hv_diff
            positivity
          nlinarith only [ht_hi, hnn]
        nlinarith only [h1, h2, hwt_nn]
      · simp only [hzS, ↓reduceIte]
        have hlt_tm : z.re < D.tm := D.S_top z.re (hzr ▸ hz0) hzS D.tm D.tm_mem
        have hz_abs : |z.re| ≤ R := by
          have := hzR; rw [hzr, Complex.norm_real, Real.norm_eq_abs] at this; exact this
        have h1z_nn : 0 ≤ 1 + z.re / R := by
          have : -1 ≤ z.re / R := (le_div_iff₀ hR_pos).mpr (by linarith only [(abs_le.mp hz_abs).1])
          linarith only [this]
        have h1z_le1 : 1 + z.re / R ≤ 1 := by
          have : z.re < 0 := lt_trans hlt_tm (by linarith only [htm_neg])
          have : z.re / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg this.le hR_pos.le
          linarith only [this]
        have hpow_nn : 0 ≤ (1 + z.re / R) ^ (k + 1) := pow_nonneg h1z_nn _
        have hpow_le1 : (1 + z.re / R) ^ (k + 1) ≤ 1 := pow_le_one₀ h1z_nn h1z_le1
        have hband_z : -r ≤ (p (((z.re + ℓ : ℝ) : ℂ))).re :=
          hp_band (z.re + ℓ) ⟨by linarith only [(abs_le.mp hz_abs).1, hR_le_W2, hℓ_pos],
            by linarith only [hlt_tm, hℓ_le_x]⟩
        have h1 : -r ≤ (1 + z.re / R) ^ (k + 1) * (p (((z.re + ℓ : ℝ) : ℂ))).re :=
          calc -r ≤ (1 + z.re / R) ^ (k + 1) * (-r) := by nlinarith only [hpow_le1, hr0]
            _ ≤ (1 + z.re / R) ^ (k + 1) * (p (((z.re + ℓ : ℝ) : ℂ))).re :=
                mul_le_mul_of_nonneg_left hband_z hpow_nn
        nlinarith only [h1, hwt_nn]
  have hsum_term := Finset.sum_le_sum hterm
  have htm_in : (D.tm : ℂ) ∈ hbZerosInDisc D R := hS_sub (Finset.mem_image_of_mem _ D.tm_mem)
  have hterm2 : ∀ z ∈ hbZerosInDisc D R,
      (if z.re = D.tm then s * hbWeight D z / 2 * x else 0) -
      (if z.re ∈ D.S.erase D.tm then 2 * M * (ℓ + d) * hbWeight D z else 0) -
      2 * hbWeight D z * r ≤
      (if z.re = D.tm then s * hbWeight D z / 2 * x - 2 * hbWeight D z * r
       else if z.re ∈ D.S then -(2 * M * (ℓ + d) * hbWeight D z) - 2 * hbWeight D z * r
       else -(hbWeight D z * r)) := by
    intro z hz
    have hwt_nn := hbWeight_nonneg_of_zero D ((mem_hbZerosInDisc D).mp hz).1
    by_cases hztm : z.re = D.tm
    · rw [hztm]; simp only [↓reduceIte, Finset.notMem_erase]; linarith only []
    · by_cases hzS : z.re ∈ D.S
      · have hmem : z.re ∈ D.S.erase D.tm := Finset.mem_erase.mpr ⟨hztm, hzS⟩
        simp only [hztm, hzS, hmem, ↓reduceIte]; linarith only []
      · have hnot : z.re ∉ D.S.erase D.tm := fun h => hzS (Finset.mem_of_mem_erase h)
        simp only [hztm, hzS, hnot, ↓reduceIte]
        nlinarith only [hwt_nn, hr0]
  refine le_trans ?_ ((Finset.sum_le_sum hterm2).trans hsum_term)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hsum_tm : ∑ z ∈ hbZerosInDisc D R, (if z.re = D.tm then s * hbWeight D z / 2 * x else 0) =
      s * hbWeight D (D.tm : ℂ) / 2 * x := by
    rw [Finset.sum_eq_single (D.tm : ℂ)]
    · simp
    · intro z hz hne
      have hzr := airyPQ_zero_eq_ofReal D.hHB ((mem_hbZerosInDisc D).mp hz).1
      have hre_ne : z.re ≠ D.tm := fun h => hne (by rw [hzr, h])
      simp [hre_ne]
    · intro hnot; exact absurd htm_in hnot
  have hsum_top : ∑ z ∈ hbZerosInDisc D R,
      (if z.re ∈ D.S.erase D.tm then 2 * M * (ℓ + d) * hbWeight D z else 0) =
      2 * M * (ℓ + d) * hbTopWeights D := by
    unfold hbTopWeights
    rw [Finset.mul_sum]
    have h1 : ∑ z ∈ hbZerosInDisc D R,
        (if z.re ∈ D.S.erase D.tm then 2 * M * (ℓ + d) * hbWeight D z else 0) =
        ∑ z ∈ (D.S.erase D.tm).image (fun t : ℝ => (t : ℂ)), (2 * M * (ℓ + d) * hbWeight D z) := by
      rw [← Finset.sum_filter]
      congr 1; ext z
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · intro ⟨hz, hre⟩
        exact ⟨z.re, hre, (airyPQ_zero_eq_ofReal D.hHB ((mem_hbZerosInDisc D).mp hz).1).symm⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨hS_sub (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase ht)), by simpa using ht⟩
    rw [h1, Finset.sum_image (fun a _ b _ h => Complex.ofReal_injective h)]
  have hsum_w : ∑ z ∈ hbZerosInDisc D R, (2 * hbWeight D z * r) ≤ 2 * C_w * R * r := by
    have heq : ∑ z ∈ hbZerosInDisc D R, (2 * hbWeight D z * r) =
        (2 * r) * ∑ z ∈ hbZerosInDisc D R, hbWeight D z := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    have hCwR := hC_w R (by linarith only [hR_ge8])
    nlinarith only [hCwR, hr0]
  rw [hsum_tm, hsum_top]
  have hbal : 2 * M * ℓ * hbTopWeights D ≤ s * hbWeight D (D.tm : ℂ) / 4 * x := by
    dsimp only [ℓ]
    have heq : 2 * M * (θ * x) * hbTopWeights D = (2 * M * θ * hbTopWeights D) * x := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hθ_bal hx0.le
  nlinarith only [hsum_w, hbal]

private lemma ft_riesz_line_upper (D : ShellHBData) {C B q M₀ M₁ W R υ x ℓ r η : ℝ} {k : ℕ}
    {p : ℂ → ℂ}
    (hC : 0 < C) (hq : 0 ≤ q) (hM₀ : 0 < M₀) (hM₁_pos : 0 < M₁)
    (hM₀_def : M₀ = C * Real.exp ((4 / 3 : ℝ) * (|D.tm| + 1) ^ (3 / 2 : ℝ)) *
      Real.exp (4 * √(|D.tm| + 1 + 1) + 1 * √(|D.tm| + 1 + 1)) * (2 + (|D.tm| + 1)) ^ (max B 0) *
      (4 * √(|D.tm| + 1 + 1)) ^ q)
    (hM₁ : ∀ v : ℝ, 1 ≤ v → ftEtaIntegrand 1 (max B 0) q v * (1 + v * Real.exp (v / 2)) ≤ M₁ * Real.exp (-v))
    (hR_ge8 : 8 ≤ R) (hR1_lt_W2 : R + 1 < W ^ 2)
    (hυ1 : υ ≤ 1) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2)
    (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ 1 / 4) (hr0 : 0 ≤ r) (hη0 : 0 ≤ η)
    (hMS_le_R : D.S.sup' D.S_nonempty (fun t => |t|) + 2 ≤ R)
    (hr0_le_W2 : |D.tm| + 1 + 2 ≤ W ^ 2)
    (hk1_R_le_half : ((k : ℝ) + 1) / R ≤ 1 / 2)
    (hp_hol : AnalyticOnNhd ℂ p (closedBall (0 : ℂ) (W ^ 2)))
    (hp_env : ∀ u ∈ closedBall (0 : ℂ) (W ^ 2), ¬ (u.im = 0 ∧ u.re ≤ 0) →
      ‖p u‖ ≤ C * airyEnv u * Real.exp (υ * airySqrtRe u) *
        (1 + ‖u‖) ^ B * (airySqrtRe u) ^ (-q))
    (hp_band : ∀ u ∈ Icc (-W ^ 2) (D.tm + x), -r ≤ (p (u : ℂ)).re)
    (hp_int : (∫ v in (-R + ℓ)..(R + ℓ), (p (v : ℂ)).re) ≤ η) :
    (∫ u in (-R)..R, (1 + (u : ℂ) / (R : ℂ)) ^ (k + 1) * p ((u : ℂ) + (ℓ : ℂ))).re ≤
      η + R * r + 2 * (M₀ * (1 - D.tm) * (|D.tm| + 3) + C * (|D.tm| + 1) * M₁) * (((k : ℝ) + 1) / R) := by
  let B_nn : ℝ := max B 0
  have hB_nn : 0 ≤ B_nn := le_max_right B 0
  have hB_le : B ≤ B_nn := le_max_left B 0
  let M_S : ℝ := D.S.sup' D.S_nonempty (fun t => |t|)
  have hR_pos : 0 < R := by linarith only [hR_ge8]
  have hR_le_W2 : R ≤ W ^ 2 := by linarith only [hR1_lt_W2]
  have htm_neg : D.tm < -2 := by
    have h1 := D.tm_le_airyZero_one
    have h2 := airyZero_one.2
    linarith only [h1, h2]
  let Wf : ℝ → ℝ := fun v => (1 + (v - ℓ) / R) ^ (k + 1)
  have hH_real_eq : ∀ u : ℝ, u ∈ uIcc (-R) R →
      ((1 + (u : ℂ) / (R : ℂ)) ^ (k + 1) * p ((u : ℂ) + (ℓ : ℂ))).re = Wf (u + ℓ) * (p (((u + ℓ : ℝ) : ℂ))).re := by
    intro u _
    have hpow : (1 + (u : ℂ) / (R : ℂ)) ^ (k + 1) = ((Wf (u + ℓ) : ℝ) : ℂ) := by
      dsimp only [Wf]
      simp only [add_sub_cancel_right, Complex.ofReal_pow, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_div]
    have harg : (u : ℂ) + (ℓ : ℂ) = (((u + ℓ : ℝ) : ℂ)) := by simp only [Complex.ofReal_add]
    rw [hpow, harg, Complex.re_ofReal_mul]
  have hH_cont_R : ContinuousOn (fun u : ℝ => (1 + (u : ℂ) / (R : ℂ)) ^ (k + 1) * p ((u : ℂ) + (ℓ : ℂ))) (Icc (-R) R) := by
    have h1 : ContinuousOn (fun u : ℝ => (1 + (u : ℂ) / (R : ℂ)) ^ (k + 1)) (Icc (-R) R) :=
      ((continuous_const.add (Complex.continuous_ofReal.div_const (R : ℂ))).pow (k + 1)).continuousOn
    have h2 : ContinuousOn (fun u : ℝ => p ((u : ℂ) + (ℓ : ℂ))) (Icc (-R) R) :=
      hp_hol.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn fun u hu => by
        rw [mem_closedBall_zero_iff]
        calc ‖(u : ℂ) + (ℓ : ℂ)‖ ≤ ‖(u : ℂ)‖ + ‖(ℓ : ℂ)‖ := norm_add_le _ _
          _ = |u| + ℓ := by rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hℓ_pos.le]
          _ ≤ R + ℓ := by linarith only [(abs_le.mpr hu : |u| ≤ R)]
          _ ≤ W ^ 2 := by linarith only [hR1_lt_W2, hℓ_le]
    exact h1.mul h2
  have hre_int : (∫ u in (-R)..R, (1 + (u : ℂ) / (R : ℂ)) ^ (k + 1) * p ((u : ℂ) + (ℓ : ℂ))).re =
      ∫ v in (-R + ℓ)..(R + ℓ), Wf v * (p (v : ℂ)).re := by
    have h1 : (∫ u in (-R)..R, (1 + (u : ℂ) / (R : ℂ)) ^ (k + 1) * p ((u : ℂ) + (ℓ : ℂ))).re =
        ∫ u in (-R)..R, ((1 + (u : ℂ) / (R : ℂ)) ^ (k + 1) * p ((u : ℂ) + (ℓ : ℂ))).re :=
      (Complex.reCLM.intervalIntegral_comp_comm (hH_cont_R.intervalIntegrable_of_Icc (by linarith only [hR_pos]))).symm
    rw [h1, intervalIntegral.integral_congr hH_real_eq]
    exact intervalIntegral.integral_comp_add_right (fun v => Wf v * (p (v : ℂ)).re) ℓ
  rw [hre_int]
  let vstar : ℝ := D.tm + x
  have hvstar_lo : -R + ℓ ≤ vstar := by
    have htm_abs : |D.tm| ≤ M_S := Finset.le_sup' (fun s => |s|) D.tm_mem
    linarith only [(abs_le.mp htm_abs).1, hMS_le_R, hℓ_le, hx0]
  have hvstar_lt1 : vstar < -1 := by linarith only [htm_neg, hx1]
  have h1_le_R : 1 ≤ R + ℓ := by linarith only [hR_ge8, hℓ_pos]
  have hvstar_le_R : vstar ≤ R + ℓ := by linarith only [hvstar_lt1, h1_le_R]
  have hR_le_R : -R + ℓ ≤ R + ℓ := by linarith only [hR_pos]
  have hWf_mono : ∀ v₁ v₂ : ℝ, -R + ℓ ≤ v₁ → v₁ ≤ v₂ → Wf v₁ ≤ Wf v₂ := by
    intro v₁ v₂ hv₁ hle
    have hnn : 0 ≤ 1 + (v₁ - ℓ) / R := by
      have : -1 ≤ (v₁ - ℓ) / R := (le_div_iff₀ hR_pos).mpr (by linarith only [hv₁])
      linarith only [this]
    exact pow_le_pow_left₀ hnn (by gcongr) (k + 1)
  have hWf_vstar_bounds : 0 ≤ Wf vstar ∧ Wf vstar ≤ 1 := by
    have hnn : 0 ≤ 1 + (vstar - ℓ) / R := by
      have : -1 ≤ (vstar - ℓ) / R := (le_div_iff₀ hR_pos).mpr (by linarith only [hvstar_lo])
      linarith only [this]
    have hle1 : 1 + (vstar - ℓ) / R ≤ 1 := by
      have : (vstar - ℓ) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hvstar_lt1, hℓ_pos]) hR_pos.le
      linarith only [this]
    exact ⟨pow_nonneg hnn _, pow_le_one₀ hnn hle1⟩
  have hp_cont_R : ContinuousOn (fun v : ℝ => (p (v : ℂ)).re) (Icc (-R + ℓ) (R + ℓ)) :=
    Complex.continuous_re.comp_continuousOn <|
      hp_hol.continuousOn.comp Complex.continuous_ofReal.continuousOn fun v hv => by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith only [hv.1, hR_le_W2, hℓ_pos], by linarith only [hv.2, hR1_lt_W2, hℓ_le]⟩
  have hWf_cont : Continuous Wf :=
    (continuous_const.add ((continuous_id.sub continuous_const).div_const R)).pow (k + 1)
  have hp_ii : IntervalIntegrable (fun v : ℝ => (p (v : ℂ)).re) volume (-R + ℓ) (R + ℓ) :=
    hp_cont_R.intervalIntegrable_of_Icc hR_le_R
  have hdecomp : ∫ v in (-R + ℓ)..(R + ℓ), Wf v * (p (v : ℂ)).re =
      Wf vstar * (∫ v in (-R + ℓ)..(R + ℓ), (p (v : ℂ)).re) +
      (∫ v in (-R + ℓ)..vstar, (Wf v - Wf vstar) * (p (v : ℂ)).re) +
      ∫ v in vstar..(R + ℓ), (Wf v - Wf vstar) * (p (v : ℂ)).re := by
    have hdiff_ii : IntervalIntegrable (fun v : ℝ => (Wf v - Wf vstar) * (p (v : ℂ)).re)
        volume (-R + ℓ) (R + ℓ) :=
      ((hWf_cont.sub continuous_const).continuousOn.mul hp_cont_R).intervalIntegrable_of_Icc hR_le_R
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hdiff_ii.mono_set (by rw [uIcc_of_le hvstar_lo, uIcc_of_le hR_le_R]; exact Icc_subset_Icc le_rfl hvstar_le_R))
      (hdiff_ii.mono_set (by rw [uIcc_of_le hvstar_le_R, uIcc_of_le hR_le_R]; exact Icc_subset_Icc hvstar_lo le_rfl))
    rw [← intervalIntegral.integral_const_mul, add_assoc, hsp,
      ← intervalIntegral.integral_add (hp_ii.const_mul _) hdiff_ii]
    exact intervalIntegral.integral_congr fun v _ => by ring
  have hL_le : ∫ v in (-R + ℓ)..vstar, (Wf v - Wf vstar) * (p (v : ℂ)).re ≤ R * r := by
    have h1 : ∫ v in (-R + ℓ)..vstar, (Wf v - Wf vstar) * (p (v : ℂ)).re ≤ ∫ _v in (-R + ℓ)..vstar, r := by
      refine intervalIntegral.integral_mono_on hvstar_lo ?_ intervalIntegrable_const fun v hv => ?_
      · exact ((hWf_cont.sub continuous_const).continuousOn.mul
          (hp_cont_R.mono (Icc_subset_Icc le_rfl hvstar_le_R))).intervalIntegrable_of_Icc hvstar_lo
      · have hW_le := hWf_mono v vstar hv.1 hv.2
        have hW_nn : 0 ≤ Wf v := pow_nonneg (by
          have : -1 ≤ (v - ℓ) / R := (le_div_iff₀ hR_pos).mpr (by linarith only [hv.1])
          linarith only [this]) _
        have hp_b : -r ≤ (p (v : ℂ)).re := hp_band v ⟨by linarith only [hv.1, hR_le_W2, hℓ_pos], hv.2⟩
        nlinarith only [hW_le, hW_nn, hWf_vstar_bounds.2, hp_b, hr0]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen : vstar - (-R + ℓ) ≤ R := by linarith only [hvstar_lt1, hℓ_pos]
    nlinarith only [h1, hlen, hr0]
  have hWf_vstar_lb : 1 - ((k : ℝ) + 1) * (|D.tm| + 1) / R ≤ Wf vstar := by
    have htm_abs : |D.tm| ≤ M_S := Finset.le_sup' (fun s => |s|) D.tm_mem
    have ha_ge : -(|D.tm| + 1) / R ≤ (vstar - ℓ) / R :=
      div_le_div_of_nonneg_right (by linarith only [(abs_le.mp htm_abs).1, neg_abs_le D.tm, hx0, hℓ_le]) hR_pos.le
    have ha_ge_neg1 : -1 ≤ -(|D.tm| + 1) / R :=
      (le_div_iff₀ hR_pos).mpr (by linarith only [htm_abs, hMS_le_R])
    have hbern := one_add_mul_le_pow (a := -(|D.tm| + 1) / R) (by linarith only [ha_ge_neg1]) (k + 1)
    have hmono : (1 + -(|D.tm| + 1) / R) ^ (k + 1) ≤ Wf vstar :=
      pow_le_pow_left₀ (by linarith only [ha_ge_neg1]) (by linarith only [ha_ge]) (k + 1)
    have heq : 1 + ((k + 1 : ℕ) : ℝ) * (-(|D.tm| + 1) / R) = 1 - ((k : ℝ) + 1) * (|D.tm| + 1) / R := by
      push_cast; ring
    linarith only [hbern, hmono, heq]
  have hR1_le : ∫ v in vstar..(1 : ℝ), (Wf v - Wf vstar) * (p (v : ℂ)).re ≤
      M₀ * (1 - D.tm) * (|D.tm| + 3) * (((k : ℝ) + 1) / R) := by
    have hW1_ub : Wf 1 ≤ 1 + 2 * (((k : ℝ) + 1) / R) := by
      have h1m : 1 + (1 - ℓ) / R ≤ 1 + 1 / R := by
        have := div_le_div_of_nonneg_right (by linarith only [hℓ_pos] : 1 - ℓ ≤ 1) hR_pos.le
        linarith only [this]
      have h1 : Wf 1 ≤ (Real.exp (1 / R)) ^ (k + 1) :=
        pow_le_pow_left₀ (by
          have : -1 ≤ (1 - ℓ) / R := (le_div_iff₀ hR_pos).mpr (by linarith only [hR_ge8, hℓ_le])
          linarith only [this])
          (h1m.trans (by linarith only [Real.add_one_le_exp (1 / R)])) (k + 1)
      rw [← Real.exp_nat_mul] at h1
      have ht_le : ((k + 1 : ℕ) : ℝ) * (1 / R) ≤ 1 / 2 := by
        have : ((k + 1 : ℕ) : ℝ) * (1 / R) = ((k : ℝ) + 1) / R := by push_cast; ring
        linarith only [this, hk1_R_le_half]
      have hexp_lin : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → Real.exp t ≤ 1 + 2 * t := by
        intro t ht0 ht1
        have h1' : 1 - t ≤ Real.exp (-t) := by linarith only [Real.add_one_le_exp (-t)]
        have h2' : Real.exp t * (1 - t) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left h1' (Real.exp_pos t).le
          rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
        nlinarith only [h2', ht0, ht1]
      have h2 := hexp_lin (((k + 1 : ℕ) : ℝ) * (1 / R)) (by positivity) ht_le
      have heq : ((k + 1 : ℕ) : ℝ) * (1 / R) = ((k : ℝ) + 1) / R := by push_cast; ring
      linarith only [h1, h2, heq]
    have hp_M0 : ∀ v ∈ Icc vstar (1 : ℝ), |(p (v : ℂ)).re| ≤ M₀ := by
      intro v hv
      have hr₀_pos : (0 : ℝ) < |D.tm| + 1 := by positivity
      have hv_ball : (v : ℂ) ∈ closedBall (0 : ℂ) (|D.tm| + 1) := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith only [hv.1, hx0, neg_abs_le D.tm], by linarith only [hv.2, abs_nonneg D.tm]⟩
      have hsub_r0 : closedBall (0 : ℂ) (|D.tm| + 1 + 1) ⊆ closedBall (0 : ℂ) (W ^ 2) :=
        closedBall_subset_closedBall (by linarith only [hr0_le_W2])
      have hbd := slit_compact_bound hr₀_pos.le hC zero_le_one hB_nn hq (hp_hol.mono hsub_r0)
        (fun w hw hcut => by
          have h1 := hp_env w (hsub_r0 hw) hcut
          have h1w : 1 ≤ 1 + ‖w‖ := by linarith only [norm_nonneg w]
          have hpowB : (1 + ‖w‖) ^ B ≤ (1 + ‖w‖) ^ B_nn := Real.rpow_le_rpow_of_exponent_le h1w hB_le
          have hexp_υ : Real.exp (υ * airySqrtRe w) ≤ Real.exp (1 * airySqrtRe w) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hυ1 (airySqrtRe_nonneg w))
          have hnn1 := (airyEnv_pos w).le
          have hnn2 : 0 ≤ (airySqrtRe w) ^ (-q) := Real.rpow_nonneg (airySqrtRe_nonneg w) (-q)
          exact h1.trans (by gcongr)) (v : ℂ) hv_ball
      rw [← hM₀_def] at hbd
      exact (Complex.abs_re_le_norm _).trans hbd
    have h1 : ∫ v in vstar..(1 : ℝ), (Wf v - Wf vstar) * (p (v : ℂ)).re ≤
        ∫ _v in vstar..(1 : ℝ), ((|D.tm| + 3) * (((k : ℝ) + 1) / R) * M₀) := by
      refine intervalIntegral.integral_mono_on (by linarith only [hvstar_lt1]) ?_ intervalIntegrable_const fun v hv => ?_
      · exact ((hWf_cont.sub continuous_const).continuousOn.mul
          (hp_cont_R.mono (Icc_subset_Icc hvstar_lo h1_le_R))).intervalIntegrable_of_Icc
            (by linarith only [hvstar_lt1])
      · have hW_nn : 0 ≤ Wf v - Wf vstar := sub_nonneg.mpr (hWf_mono vstar v hvstar_lo hv.1)
        have hW_ub : Wf v - Wf vstar ≤ (|D.tm| + 3) * (((k : ℝ) + 1) / R) := by
          have hle1 := hWf_mono v 1 (hvstar_lo.trans hv.1) hv.2
          have heq : ((k : ℝ) + 1) * (|D.tm| + 1) / R = (|D.tm| + 1) * (((k : ℝ) + 1) / R) := by ring
          linarith only [hle1, hW1_ub, hWf_vstar_lb, heq]
        have hp_le := (abs_le.mp (hp_M0 v hv)).2
        calc (Wf v - Wf vstar) * (p (v : ℂ)).re
            ≤ (Wf v - Wf vstar) * M₀ := mul_le_mul_of_nonneg_left hp_le hW_nn
          _ ≤ (|D.tm| + 3) * (((k : ℝ) + 1) / R) * M₀ := mul_le_mul_of_nonneg_right hW_ub hM₀.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen : 1 - vstar ≤ 1 - D.tm := by linarith only [hx0]
    have hnn : 0 ≤ (|D.tm| + 3) * (((k : ℝ) + 1) / R) * M₀ := by positivity
    have h2 := mul_le_mul_of_nonneg_right hlen hnn
    linarith only [h1, h2]
  have hR2_le : ∫ v in (1 : ℝ)..(R + ℓ), (Wf v - Wf vstar) * (p (v : ℂ)).re ≤
      C * (|D.tm| + 1) * M₁ * (((k : ℝ) + 1) / R) := by
    have hpt : ∀ v ∈ Icc (1 : ℝ) (R + ℓ),
        (Wf v - Wf vstar) * (p (v : ℂ)).re ≤
          C * (|D.tm| + 1) * (((k : ℝ) + 1) / R) * (M₁ * Real.exp (-v)) := by
      intro v hv
      have hv_pos : 0 < v := by linarith only [hv.1]
      have hW_nn : 0 ≤ Wf v - Wf vstar := sub_nonneg.mpr (hWf_mono vstar v hvstar_lo (by linarith only [hvstar_lt1, hv.1]))
      have hWv_le : Wf v ≤ Real.exp ((((k : ℝ) + 1) / R) * v) := by
        have hvm : 1 + (v - ℓ) / R ≤ 1 + v / R := by
          have := div_le_div_of_nonneg_right (by linarith only [hℓ_pos] : v - ℓ ≤ v) hR_pos.le
          linarith only [this]
        have h1 : Wf v ≤ (Real.exp (v / R)) ^ (k + 1) :=
          pow_le_pow_left₀ (by
            have : -1 ≤ (v - ℓ) / R := (le_div_iff₀ hR_pos).mpr (by linarith only [hv.1, hR_ge8, hℓ_le])
            linarith only [this])
            (hvm.trans (by linarith only [Real.add_one_le_exp (v / R)])) (k + 1)
        rw [← Real.exp_nat_mul] at h1
        have heq : ((k + 1 : ℕ) : ℝ) * (v / R) = (((k : ℝ) + 1) / R) * v := by push_cast; ring
        rwa [heq] at h1
      have hexp_sub1 : Real.exp ((((k : ℝ) + 1) / R) * v) - 1 ≤
          (((k : ℝ) + 1) / R) * v * Real.exp (v / 2) := by
        set t : ℝ := (((k : ℝ) + 1) / R) * v
        have ht_nn : 0 ≤ t := by positivity
        have ht_le : t ≤ v / 2 := by
          have := mul_le_mul_of_nonneg_right hk1_R_le_half hv_pos.le
          dsimp only [t]; linarith only [this]
        have h1' : 1 - t ≤ Real.exp (-t) := by linarith only [Real.add_one_le_exp (-t)]
        have h2' : Real.exp t - 1 ≤ t * Real.exp t := by
          have := mul_le_mul_of_nonneg_left h1' (Real.exp_pos t).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
          linarith only [this]
        exact h2'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht_le) ht_nn)
      have hW_diff : Wf v - Wf vstar ≤
          (|D.tm| + 1) * (((k : ℝ) + 1) / R) * (1 + v * Real.exp (v / 2)) := by
        have heq : ((k : ℝ) + 1) * (|D.tm| + 1) / R = (|D.tm| + 1) * (((k : ℝ) + 1) / R) := by ring
        have h1 : 1 ≤ |D.tm| + 1 := by linarith only [abs_nonneg D.tm]
        have hnn : 0 ≤ (((k : ℝ) + 1) / R) * v * Real.exp (v / 2) := by positivity
        nlinarith only [hWv_le, hexp_sub1, hWf_vstar_lb, heq, h1, hnn]
      have hp_v : |(p (v : ℂ)).re| ≤ C * ftEtaIntegrand 1 B_nn q v := by
        have hnotcut : ¬ ((v : ℂ).im = 0 ∧ (v : ℂ).re ≤ 0) := by
          simp only [Complex.ofReal_re, not_and, not_le]; intro _; exact hv_pos
        have hbd := hp_env (v : ℂ) (by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
          linarith only [hv.2, hR1_lt_W2, hℓ_le]) hnotcut
        refine (Complex.abs_re_le_norm _).trans (hbd.trans ?_)
        rw [(airyEnv_ofReal_pos hv_pos).1, (airyEnv_ofReal_pos hv_pos).2,
          Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
        unfold ftEtaIntegrand
        have hpow_q : (√v) ^ (-q) = v ^ (-(q / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hv_pos.le]; congr 1; ring
        have hpowB : (1 + v) ^ B ≤ (1 + v) ^ B_nn :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hv.1]) hB_le
        have hexp_υ : Real.exp (υ * √v) ≤ Real.exp (1 * √v) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hυ1 (Real.sqrt_nonneg v))
        rw [hpow_q, Real.exp_add]
        have hnn1 : 0 ≤ Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ)) := (Real.exp_pos _).le
        have hnn2 : 0 ≤ (1 + v) ^ B_nn := by positivity
        have hnn3 : 0 ≤ v ^ (-(q / 2)) := by positivity
        have hmul : C * Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ)) * Real.exp (υ * √v) *
            (1 + v) ^ B * v ^ (-(q / 2)) ≤
            C * Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ)) * Real.exp (1 * √v) *
            (1 + v) ^ B_nn * v ^ (-(q / 2)) := by gcongr
        linarith only [hmul]
      have hdom := hM₁ v hv.1
      calc (Wf v - Wf vstar) * (p (v : ℂ)).re
          ≤ (Wf v - Wf vstar) * (C * ftEtaIntegrand 1 B_nn q v) :=
            mul_le_mul_of_nonneg_left ((abs_le.mp hp_v).2) hW_nn
        _ ≤ ((|D.tm| + 1) * (((k : ℝ) + 1) / R) * (1 + v * Real.exp (v / 2))) *
              (C * ftEtaIntegrand 1 B_nn q v) :=
            mul_le_mul_of_nonneg_right hW_diff (mul_nonneg hC.le (ftEtaIntegrand_nonneg hv_pos))
        _ = C * (|D.tm| + 1) * (((k : ℝ) + 1) / R) *
              (ftEtaIntegrand 1 B_nn q v * (1 + v * Real.exp (v / 2))) := by ring
        _ ≤ C * (|D.tm| + 1) * (((k : ℝ) + 1) / R) * (M₁ * Real.exp (-v)) :=
            mul_le_mul_of_nonneg_left hdom (by positivity)
    have h1 : ∫ v in (1 : ℝ)..(R + ℓ), (Wf v - Wf vstar) * (p (v : ℂ)).re ≤
        ∫ v in (1 : ℝ)..(R + ℓ), C * (|D.tm| + 1) * (((k : ℝ) + 1) / R) * (M₁ * Real.exp (-v)) :=
      intervalIntegral.integral_mono_on (μ := volume) h1_le_R
        (((hWf_cont.sub continuous_const).continuousOn.mul
          (hp_cont_R.mono (Icc_subset_Icc (by linarith only [hvstar_lo, hvstar_lt1]) le_rfl))).intervalIntegrable_of_Icc h1_le_R)
        ((continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).intervalIntegrable 1 (R + ℓ))
        hpt
    have hexp_int : ∫ v in (1 : ℝ)..(R + ℓ), Real.exp (-v) ≤ 1 := by
      have hder : ∀ x ∈ uIcc (1 : ℝ) (R + ℓ), HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-x)) x := by
        intro x _
        have h := ((hasDerivAt_id x).fun_neg.exp).fun_neg
        simpa using h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 1 (R + ℓ))]
      have h0 : Real.exp (-(R + ℓ)) ≥ 0 := (Real.exp_pos _).le
      have h1' : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith only [h0, h1']
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    have hnn : 0 ≤ C * (|D.tm| + 1) * (((k : ℝ) + 1) / R) * M₁ := by positivity
    have h2 := mul_le_mul_of_nonneg_left hexp_int hnn
    linarith only [h1, h2]
  have hsp_R : ∫ v in vstar..(R + ℓ), (Wf v - Wf vstar) * (p (v : ℂ)).re =
      (∫ v in vstar..(1 : ℝ), (Wf v - Wf vstar) * (p (v : ℂ)).re) +
      ∫ v in (1 : ℝ)..(R + ℓ), (Wf v - Wf vstar) * (p (v : ℂ)).re := by
    have hi1 : IntervalIntegrable (fun v : ℝ => (Wf v - Wf vstar) * (p (v : ℂ)).re) volume vstar 1 :=
      ((hWf_cont.sub continuous_const).continuousOn.mul
        (hp_cont_R.mono (Icc_subset_Icc hvstar_lo h1_le_R))).intervalIntegrable_of_Icc
          (by linarith only [hvstar_lt1])
    have hi2 : IntervalIntegrable (fun v : ℝ => (Wf v - Wf vstar) * (p (v : ℂ)).re) volume 1 (R + ℓ) :=
      ((hWf_cont.sub continuous_const).continuousOn.mul
        (hp_cont_R.mono (Icc_subset_Icc (by linarith only [hvstar_lo, hvstar_lt1]) le_rfl))).intervalIntegrable_of_Icc h1_le_R
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hη_mul : Wf vstar * (∫ v in (-R + ℓ)..(R + ℓ), (p (v : ℂ)).re) ≤ η := by
    have h1 := mul_le_mul_of_nonneg_left hp_int hWf_vstar_bounds.1
    exact h1.trans (mul_le_of_le_one_left hη0 hWf_vstar_bounds.2)
  have h1mD : 0 ≤ 1 - D.tm := by linarith only [htm_neg]
  have hCline_nn : 0 ≤ (M₀ * (1 - D.tm) * (|D.tm| + 3) + C * (|D.tm| + 1) * M₁) * (((k : ℝ) + 1) / R) := by
    positivity
  linarith only [hdecomp, hη_mul, hL_le, hsp_R, hR1_le, hR2_le, hCline_nn]

private lemma ft_riesz_arc_bound (D : ShellHBData) {C B q W R υ ℓ : ℝ} {k : ℕ}
    {p : ℂ → ℂ}
    (hC : 0 < C) (hq : 0 ≤ q) (hW4 : 4 ≤ W) (hR_ge8 : 8 ≤ R) (hR1_lt_W2 : R + 1 < W ^ 2)
    (hgc : HBGoodCircleLoose D R) (hυ0 : 0 ≤ υ) (hυ1 : υ ≤ 1)
    (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ 1 / 4) (h2ℓ_sub_υ : ℓ ≤ 2 * ℓ - υ)
    (hlogW_ge2 : 2 ≤ Real.log W) (hk_ge_log : Real.log W ≤ (k : ℝ))
    (hk_ge_q : Nat.ceil q + 1 ≤ k)
    (hγ_ge : Real.exp (2 * max B 0 + 8) * (((k + 1 - Nat.ceil q) + 1 : ℕ) : ℝ) ≤ ℓ * √R / π)
    (hp_hol : AnalyticOnNhd ℂ p (closedBall (0 : ℂ) (W ^ 2)))
    (hp_env : ∀ u ∈ closedBall (0 : ℂ) (W ^ 2), ¬ (u.im = 0 ∧ u.re ≤ 0) →
      ‖p u‖ ≤ C * airyEnv u * Real.exp (υ * airySqrtRe u) *
        (1 + ‖u‖) ^ B * (airySqrtRe u) ^ (-q)) :
    let B_nn : ℝ := max B 0
    let q_ceil : ℕ := Nat.ceil q
    let M_arc : ℝ := 2 * B_nn + 8
    let H : ℂ → ℂ := fun u => (1 + u / (R : ℂ)) ^ (k + 1) * p (u + (ℓ : ℂ))
    ‖(∑ z ∈ hbZerosInDisc D R, H z * (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2)) -
        ∫ u in (-R)..R, H (u : ℂ)‖ ≤
      (168 * √π * C * Real.exp 1 * (4 : ℝ) ^ B_nn * (2 * π) ^ q * π ^ (q_ceil : ℝ) *
        Real.exp (M_arc * (q_ceil : ℝ))) * (Real.log W / W) := by
  intro B_nn q_ceil M_arc H
  have hB_nn : 0 ≤ B_nn := le_max_right B 0
  have hB_le : B ≤ B_nn := le_max_left B 0
  have hW_pos : 0 < W := by linarith only [hW4]
  have hR_pos : 0 < R := by linarith only [hR_ge8]
  have hR_le_W2 : R ≤ W ^ 2 := by linarith only [hR1_lt_W2]
  have hMarc_pos : 0 < M_arc := by dsimp only [M_arc]; positivity
  let m : ℕ := k + 1 - q_ceil
  let γ : ℝ := ℓ * √R / π
  have hγ_pos : 0 < γ := by positivity
  have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) (R + 1 / 2)) := by
    have hshift_sub : (fun u : ℂ => u + (ℓ : ℂ)) '' ball (0 : ℂ) (R + 1 / 2) ⊆ closedBall (0 : ℂ) (W ^ 2) := by
      rintro _ ⟨u, hu, rfl⟩
      rw [mem_ball_zero_iff] at hu
      rw [mem_closedBall_zero_iff]
      calc ‖u + (ℓ : ℂ)‖ ≤ ‖u‖ + ‖(ℓ : ℂ)‖ := norm_add_le _ _
        _ = ‖u‖ + ℓ := by rw [Complex.norm_real, Real.norm_of_nonneg hℓ_pos.le]
        _ ≤ R + 1 := by linarith only [hu, hℓ_le]
        _ ≤ W ^ 2 := hR1_lt_W2.le
    have hp_comp : DifferentiableOn ℂ (fun u : ℂ => p (u + (ℓ : ℂ))) (ball (0 : ℂ) (R + 1 / 2)) :=
      (hp_hol.differentiableOn.comp (differentiableOn_id.add (differentiableOn_const _))
        (fun u hu => hshift_sub ⟨u, hu, rfl⟩))
    exact (((differentiableOn_const 1).add (differentiableOn_id.div_const (R : ℂ))).pow (k + 1)).mul hp_comp
  let K_arc : ℝ := C * Real.exp 1 * (1 + R + 1) ^ B_nn * (π / √R) ^ q * π ^ (q_ceil : ℝ)
  let B_arc : ℝ → ℝ := fun θ_a => K_arc * (π - |θ_a|) ^ m * Real.exp (-γ * (π - |θ_a|))
  have hB_arc_cont : Continuous B_arc :=
    (continuous_const.mul ((continuous_const.sub continuous_abs).pow m)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_abs)))
  have hB_arc_bd : ∀ θ_a ∈ Icc (-π) π,
      ‖H (circleMap 0 R θ_a)‖ / airyEnv (circleMap 0 R θ_a) ≤ B_arc θ_a := by
    intro θ_a hθa
    set w := circleMap 0 R θ_a
    have hwn : ‖w‖ = R := by simp [w, norm_circleMap_zero, abs_of_pos hR_pos]
    by_cases hend : θ_a = -π ∨ θ_a = π
    · have hzero : 1 + w / (R : ℂ) = 0 := by
        have h1 := norm_one_add_circleMap_div hR_pos hθa
        have hcos : Real.cos (θ_a / 2) = 0 := by
          rcases hend with rfl | rfl
          · rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
          · exact Real.cos_pi_div_two
        rw [hcos, mul_zero] at h1
        exact norm_eq_zero.mp h1
      have hH0 : H w = 0 := by dsimp only [H]; rw [hzero, zero_pow (Nat.succ_ne_zero k), zero_mul]
      rw [hH0, norm_zero, zero_div]
      have hψ_nn : 0 ≤ π - |θ_a| := by linarith only [abs_le.mpr hθa]
      dsimp only [B_arc, K_arc]; positivity
    · push Not at hend
      have hθ_Ioo : θ_a ∈ Ioo (-π) π := ⟨lt_of_le_of_ne hθa.1 hend.1.symm, lt_of_le_of_ne hθa.2 hend.2⟩
      have hw_slit : w ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_cases him : w.im = 0
        · left
          have hsin0 : Real.sin θ_a = 0 := by
            have h1 : w.im = R * Real.sin θ_a := by
              simp [w, circleMap, Complex.exp_mul_I, Complex.mul_im,
                Complex.sin_ofReal_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.cos_ofReal_re]
            rw [h1] at him
            exact (mul_eq_zero.mp him).resolve_left hR_pos.ne'
          have hθ0 : θ_a = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : Real.sin (-θ_a) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith only [hlt]) (by linarith only [hθ_Ioo.1])
              rw [Real.sin_neg] at this; linarith only [this, hsin0]
            · exact (Real.sin_pos_of_pos_of_lt_pi hgt hθ_Ioo.2).ne' hsin0
          simpa [w, hθ0, circleMap] using hR_pos
        · exact Or.inr him
      have hwl_slit : w + (ℓ : ℂ) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hw_slit ⊢
        rcases hw_slit with hre | him
        · left; simp only [Complex.add_re, Complex.ofReal_re]; linarith only [hre, hℓ_pos]
        · right; simp only [Complex.add_im, Complex.ofReal_im, add_zero]; exact him
      have hwl_notcut : ¬ ((w + (ℓ : ℂ)).im = 0 ∧ (w + (ℓ : ℂ)).re ≤ 0) := by
        intro ⟨him, hre⟩
        rw [Complex.mem_slitPlane_iff] at hwl_slit
        rcases hwl_slit with h | h; linarith only [h, hre]; exact h him
      have hwl_ball : w + (ℓ : ℂ) ∈ closedBall (0 : ℂ) (W ^ 2) := by
        rw [mem_closedBall_zero_iff]
        calc ‖w + (ℓ : ℂ)‖ ≤ ‖w‖ + ‖(ℓ : ℂ)‖ := norm_add_le _ _
          _ = R + ℓ := by rw [hwn, Complex.norm_real, Real.norm_of_nonneg hℓ_pos.le]
          _ ≤ W ^ 2 := by linarith only [hR1_lt_W2, hℓ_le]
      let ψ : ℝ := π - |θ_a|
      have hψ_pos : 0 < ψ := by
        have : |θ_a| < π := abs_lt.mpr hθ_Ioo
        linarith only [this]
      have hψ_le_π : ψ ≤ π := by linarith only [abs_nonneg θ_a]
      have hcos_eq : Real.cos (θ_a / 2) = Real.sin (ψ / 2) := by
        have habs : Real.cos (θ_a / 2) = Real.cos (|θ_a| / 2) := by
          rcases le_or_gt 0 θ_a with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, neg_div, Real.cos_neg]
        rw [habs, ← Real.cos_pi_div_two_sub]
        congr 1; dsimp only [ψ]; ring
      have hcos_lo : ψ / π ≤ Real.cos (θ_a / 2) := by
        rw [hcos_eq]
        have h1 := Real.mul_le_sin (x := ψ / 2) (by linarith only [hψ_pos]) (by linarith only [hψ_le_π])
        have h2 : 2 / π * (ψ / 2) = ψ / π := by ring
        linarith only [h1, h2]
      have hcos_hi : 2 * Real.cos (θ_a / 2) ≤ ψ := by
        rw [hcos_eq]
        have h1 := Real.sin_le (x := ψ / 2) (by linarith only [hψ_pos])
        linarith only [h1]
      have hre_w : airySqrtRe w = √R * Real.cos (θ_a / 2) := re_cpow_half_circleMap hR_pos hθ_Ioo
      have hre_wl := re_cpow_half_add_real_bounds hw_slit hℓ_pos.le
      have hre_wl_lo : √R * (ψ / π) ≤ airySqrtRe (w + (ℓ : ℂ)) :=
        (mul_le_mul_of_nonneg_left hcos_lo (Real.sqrt_nonneg R)).trans (hre_w ▸ hre_wl.1)
      have hre_wl_hi : airySqrtRe (w + (ℓ : ℂ)) ≤ airySqrtRe w + 1 := by
        have hsqℓ : √ℓ ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [hℓ_le])
        have h2 : airySqrtRe (w + (ℓ : ℂ)) ≤ airySqrtRe w + √ℓ := hre_wl.2
        linarith only [h2, hsqℓ]
      have henv_shift := airyEnv_add_real_le hw_slit hℓ_pos.le
      have hnorm_H : ‖H w‖ = (2 * Real.cos (θ_a / 2)) ^ (k + 1) * ‖p (w + (ℓ : ℂ))‖ := by
        dsimp only [H]; rw [norm_mul, norm_pow, norm_one_add_circleMap_div hR_pos hθa]
      have hp_bd := hp_env (w + (ℓ : ℂ)) hwl_ball hwl_notcut
      have h1w_le : (1 + ‖w + (ℓ : ℂ)‖) ^ B ≤ (1 + R + 1) ^ B_nn := by
        have h1 : 1 + ‖w + (ℓ : ℂ)‖ ≤ 1 + R + 1 := by
          have := norm_add_le w (ℓ : ℂ)
          rw [hwn, Complex.norm_real, Real.norm_of_nonneg hℓ_pos.le] at this
          linarith only [this, hℓ_le]
        calc (1 + ‖w + (ℓ : ℂ)‖) ^ B ≤ (1 + ‖w + (ℓ : ℂ)‖) ^ B_nn :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [norm_nonneg (w + (ℓ : ℂ))]) hB_le
          _ ≤ (1 + R + 1) ^ B_nn := Real.rpow_le_rpow (by linarith only [norm_nonneg (w + (ℓ : ℂ))]) h1 hB_nn
      have hq_bd : (airySqrtRe (w + (ℓ : ℂ))) ^ (-q) ≤ (π / √R) ^ q * ψ ^ (-q) := by
        have hpos1 : 0 < √R * (ψ / π) := by positivity
        have h1 := Real.rpow_le_rpow_of_nonpos hpos1 hre_wl_lo (neg_nonpos.mpr hq)
        refine h1.trans_eq ?_
        have hnn_div : 0 ≤ √R / π := by positivity
        rw [show √R * (ψ / π) = (√R / π) * ψ by ring, Real.mul_rpow hnn_div hψ_pos.le,
          Real.rpow_neg hnn_div, ← Real.inv_rpow hnn_div, inv_div]
      have hexp_bd : airyEnv (w + (ℓ : ℂ)) * Real.exp (υ * airySqrtRe (w + (ℓ : ℂ))) ≤
          airyEnv w * (Real.exp 1 * Real.exp (-γ * ψ)) := by
        have h1 : Real.exp (υ * airySqrtRe (w + (ℓ : ℂ))) ≤ Real.exp 1 * Real.exp (υ * airySqrtRe w) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith only [hre_wl_hi, hυ0, hυ1]
        have h2 : Real.exp (-2 * ℓ * airySqrtRe w) * Real.exp (υ * airySqrtRe w) ≤ Real.exp (-γ * ψ) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have h3 : γ * ψ ≤ ℓ * airySqrtRe w := by
            rw [hre_w]; dsimp only [γ]
            have hmul := mul_le_mul_of_nonneg_left hcos_lo (mul_nonneg hℓ_pos.le (Real.sqrt_nonneg R))
            have heq : ℓ * √R / π * ψ = ℓ * √R * (ψ / π) := by ring
            linarith only [hmul, heq]
          have h4 : ℓ * airySqrtRe w ≤ (2 * ℓ - υ) * airySqrtRe w :=
            mul_le_mul_of_nonneg_right h2ℓ_sub_υ (airySqrtRe_nonneg w)
          linarith only [h3, h4]
        calc airyEnv (w + (ℓ : ℂ)) * Real.exp (υ * airySqrtRe (w + (ℓ : ℂ)))
            ≤ (airyEnv w * Real.exp (-2 * ℓ * airySqrtRe w)) * (Real.exp 1 * Real.exp (υ * airySqrtRe w)) :=
              mul_le_mul henv_shift h1 (Real.exp_pos _).le (mul_nonneg (airyEnv_pos w).le (Real.exp_pos _).le)
          _ = airyEnv w * Real.exp 1 * (Real.exp (-2 * ℓ * airySqrtRe w) * Real.exp (υ * airySqrtRe w)) := by ring
          _ ≤ airyEnv w * Real.exp 1 * Real.exp (-γ * ψ) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg (airyEnv_pos w).le (Real.exp_pos _).le)
          _ = airyEnv w * (Real.exp 1 * Real.exp (-γ * ψ)) := by ring
      have hψ_pow : ψ ^ (k + 1) * ψ ^ (-q) ≤ π ^ (q_ceil : ℝ) * ψ ^ m := by
        have h1 : ψ ^ (k + 1) * ψ ^ (-q) = ψ ^ ((k + 1 : ℕ) - q) := by
          rw [← Real.rpow_natCast ψ (k + 1), ← Real.rpow_add hψ_pos, sub_eq_add_neg]
        have h2 : ψ ^ ((k + 1 : ℕ) - q) = ψ ^ ((q_ceil : ℝ) - q) * ψ ^ m := by
          rw [← Real.rpow_natCast ψ m, ← Real.rpow_add hψ_pos]
          congr 1
          have hm_eq : (m : ℝ) = ((k + 1 : ℕ) : ℝ) - (q_ceil : ℝ) := by
            dsimp only [m, q_ceil]; rw [Nat.cast_sub (by omega)]
          linarith only [hm_eq]
        have h3 : ψ ^ ((q_ceil : ℝ) - q) ≤ π ^ (q_ceil : ℝ) := by
          have hexp_nn : 0 ≤ (q_ceil : ℝ) - q := sub_nonneg.mpr (Nat.le_ceil q)
          calc ψ ^ ((q_ceil : ℝ) - q) ≤ π ^ ((q_ceil : ℝ) - q) := Real.rpow_le_rpow hψ_pos.le hψ_le_π hexp_nn
            _ ≤ π ^ (q_ceil : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [Real.pi_gt_three])
                (by linarith only [hq])
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_right h3 (pow_nonneg hψ_pos.le m)
      rw [div_le_iff₀ (airyEnv_pos w), hnorm_H]
      have hcos_pow : (2 * Real.cos (θ_a / 2)) ^ (k + 1) ≤ ψ ^ (k + 1) := by
        have hψ_pi : 0 < ψ / π := div_pos hψ_pos Real.pi_pos
        exact pow_le_pow_left₀ (by linarith only [hcos_lo, hψ_pi]) hcos_hi (k + 1)
      calc (2 * Real.cos (θ_a / 2)) ^ (k + 1) * ‖p (w + (ℓ : ℂ))‖
          ≤ ψ ^ (k + 1) * (C * (airyEnv (w + (ℓ : ℂ)) * Real.exp (υ * airySqrtRe (w + (ℓ : ℂ)))) *
              (1 + ‖w + (ℓ : ℂ)‖) ^ B * (airySqrtRe (w + (ℓ : ℂ))) ^ (-q)) := by
            refine mul_le_mul hcos_pow (by linarith only [hp_bd]) (norm_nonneg _) (pow_nonneg hψ_pos.le _)
        _ ≤ ψ ^ (k + 1) * (C * (airyEnv w * (Real.exp 1 * Real.exp (-γ * ψ))) *
              (1 + R + 1) ^ B_nn * ((π / √R) ^ q * ψ ^ (-q))) := by
            have hnn_a : 0 ≤ airyEnv w * (Real.exp 1 * Real.exp (-γ * ψ)) := by
              have := airyEnv_pos w; positivity
            have hnn_b : 0 ≤ (1 + ‖w + (ℓ : ℂ)‖) ^ B := by positivity
            have hnn_c : 0 ≤ (airySqrtRe (w + (ℓ : ℂ))) ^ (-q) :=
              Real.rpow_nonneg (airySqrtRe_nonneg (w + (ℓ : ℂ))) (-q)
            gcongr
        _ = C * Real.exp 1 * (1 + R + 1) ^ B_nn * (π / √R) ^ q *
              (ψ ^ (k + 1) * ψ ^ (-q)) * Real.exp (-γ * ψ) * airyEnv w := by ring
        _ ≤ C * Real.exp 1 * (1 + R + 1) ^ B_nn * (π / √R) ^ q *
              (π ^ (q_ceil : ℝ) * ψ ^ m) * Real.exp (-γ * ψ) * airyEnv w := by
            have := airyEnv_pos w; gcongr
        _ = B_arc θ_a * airyEnv w := by dsimp only [B_arc, K_arc, ψ]; ring
  have hdef := hb_defect_ball_split D hgc (by linarith only [] : R < R + 1 / 2) hH_diff
    (hB_arc_cont.intervalIntegrable (-π) π) hB_arc_bd
  have hB_int_ub : ∫ θ_a in (-π)..π, B_arc θ_a ≤ 2 * K_arc * ((m.factorial : ℝ) / γ ^ (m + 1)) := by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hB_arc_cont.intervalIntegrable (-π) 0) (hB_arc_cont.intervalIntegrable 0 π)).symm
    have hneg : ∫ θ_a in (-π)..(0 : ℝ), B_arc θ_a = ∫ θ_a in (0 : ℝ)..π, B_arc θ_a := by
      have h1 := intervalIntegral.integral_comp_neg B_arc (a := -π) (b := 0)
      simp only [neg_zero, neg_neg] at h1
      rw [← h1]
      exact intervalIntegral.integral_congr fun θ_a _ => by dsimp only [B_arc]; rw [abs_neg]
    have hpos : ∫ θ_a in (0 : ℝ)..π, B_arc θ_a = K_arc * ∫ ψ in (0 : ℝ)..π, ψ ^ m * Real.exp (-γ * ψ) := by
      have h1 : ∫ θ_a in (0 : ℝ)..π, B_arc θ_a =
          ∫ θ_a in (0 : ℝ)..π, K_arc * (π - θ_a) ^ m * Real.exp (-γ * (π - θ_a)) :=
        intervalIntegral.integral_congr fun θ_a hθa => by
          rw [uIcc_of_le Real.pi_pos.le] at hθa
          dsimp only [B_arc]; rw [abs_of_nonneg hθa.1]
      rw [h1, show (fun θ_a => K_arc * (π - θ_a) ^ m * Real.exp (-γ * (π - θ_a))) =
          fun θ_a => K_arc * ((π - θ_a) ^ m * Real.exp (-γ * (π - θ_a))) by ext; ring,
        intervalIntegral.integral_const_mul]
      congr 1
      have hsub := intervalIntegral.integral_comp_sub_left (fun ψ => ψ ^ m * Real.exp (-γ * ψ)) π (a := 0) (b := π)
      simpa only [sub_self, sub_zero] using hsub
    rw [hsp, hneg, hpos]
    have hm_int := integral_pow_mul_exp_neg_le m hγ_pos
    have hK_nn : 0 ≤ K_arc := by dsimp only [K_arc]; positivity
    nlinarith only [hm_int, hK_nn]
  have hfac_ratio : (m.factorial : ℝ) / γ ^ (m + 1) ≤ Real.exp (-M_arc * (m : ℝ)) := by
    have hf := factorial_le_succ_pow m
    have h1 : (m.factorial : ℝ) / γ ^ (m + 1) ≤ (((m + 1 : ℕ) : ℝ) / γ) ^ m * γ⁻¹ :=
      calc (m.factorial : ℝ) / γ ^ (m + 1)
          = ((m.factorial : ℝ) / γ ^ m) * γ⁻¹ := by rw [pow_succ, ← div_div, div_eq_mul_inv]
        _ ≤ (((m + 1 : ℕ) : ℝ) ^ m / γ ^ m) * γ⁻¹ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hf (pow_nonneg hγ_pos.le m))
              (inv_nonneg.mpr hγ_pos.le)
        _ = (((m + 1 : ℕ) : ℝ) / γ) ^ m * γ⁻¹ := by rw [← div_pow (((m + 1 : ℕ) : ℝ)) γ m]
    have hratio : ((m + 1 : ℕ) : ℝ) / γ ≤ Real.exp (-M_arc) := by
      rw [div_le_iff₀ hγ_pos]
      have hge' : Real.exp M_arc * ((m + 1 : ℕ) : ℝ) ≤ γ := hγ_ge
      have hmul := mul_le_mul_of_nonneg_left hge' (Real.exp_pos (-M_arc)).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul
    have hγ_ge1 : 1 ≤ γ := by
      have h1' : (1 : ℝ) ≤ Real.exp M_arc := Real.one_le_exp hMarc_pos.le
      have h2' : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos m)
      nlinarith only [hγ_ge, h1', h2']
    have hinv_le1 : γ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hγ_ge1
    have hpow_le : (((m + 1 : ℕ) : ℝ) / γ) ^ m ≤ (Real.exp (-M_arc)) ^ m :=
      pow_le_pow_left₀ (by positivity) hratio m
    rw [← Real.exp_nat_mul] at hpow_le
    have heq : (m : ℝ) * (-M_arc) = -M_arc * (m : ℝ) := by ring
    rw [heq] at hpow_le
    exact h1.trans ((mul_le_of_le_one_right (by positivity) hinv_le1).trans hpow_le)
  have hexp_W : Real.exp (-M_arc * (m : ℝ)) ≤ Real.exp (M_arc * (q_ceil : ℝ)) * W ^ (-M_arc) := by
    have hm_lb : Real.log W - (q_ceil : ℝ) ≤ (m : ℝ) := by
      have hm_eq : (m : ℝ) = (k : ℝ) + 1 - (q_ceil : ℝ) := by
        dsimp only [m, q_ceil]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      linarith only [hm_eq, hk_ge_log]
    rw [Real.rpow_def_of_pos hW_pos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [hm_lb, hMarc_pos]
  have hR_pow : R * (1 + R + 1) ^ B_nn * (π / √R) ^ q * W ^ (-M_arc) ≤
      (4 : ℝ) ^ B_nn * (2 * π) ^ q * (Real.log W / W) := by
    have h1R1 : (1 + R + 1) ^ B_nn ≤ (4 : ℝ) ^ B_nn * W ^ (2 * B_nn) := by
      have h1 : 1 + R + 1 ≤ 4 * W ^ 2 := by nlinarith only [hR_le_W2, hW4]
      calc (1 + R + 1) ^ B_nn ≤ (4 * W ^ 2) ^ B_nn := Real.rpow_le_rpow (by positivity) h1 hB_nn
        _ = (4 : ℝ) ^ B_nn * (W ^ 2) ^ B_nn := Real.mul_rpow (by norm_num) (sq_nonneg W)
        _ = (4 : ℝ) ^ B_nn * W ^ (2 * B_nn) := by
            rw [← Real.rpow_natCast W 2, ← Real.rpow_mul hW_pos.le]; push_cast; ring_nf
    have hπq : (π / √R) ^ q ≤ (2 * π) ^ q := by
      have h1 : 1 ≤ √R := Real.one_le_sqrt.mpr (by linarith only [hR_ge8])
      have h2 : π / √R ≤ 2 * π := by
        calc π / √R ≤ π / 1 := div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_one h1
          _ ≤ 2 * π := by linarith only [Real.pi_pos]
      exact Real.rpow_le_rpow (by positivity) h2 hq
    have hW_tail : R * W ^ (2 * B_nn) * W ^ (-M_arc) ≤ Real.log W / W := by
      have h1 : R * W ^ (2 * B_nn) * W ^ (-M_arc) ≤ W ^ 2 * W ^ (2 * B_nn) * W ^ (-M_arc) := by gcongr
      have h2 : W ^ 2 * W ^ (2 * B_nn) * W ^ (-M_arc) = W ^ (-6 : ℝ) := by
        rw [← Real.rpow_natCast W 2, ← Real.rpow_add hW_pos, ← Real.rpow_add hW_pos]
        congr 1; dsimp only [M_arc]; push_cast; ring
      have h3 : W ^ (-6 : ℝ) ≤ W ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hW4]) (by norm_num)
      have h4 : W ^ (-1 : ℝ) ≤ Real.log W / W := by
        rw [Real.rpow_neg_one, div_eq_mul_inv]
        nlinarith only [hlogW_ge2, inv_pos.mpr hW_pos]
      linarith only [h1, h2, h3, h4]
    calc R * (1 + R + 1) ^ B_nn * (π / √R) ^ q * W ^ (-M_arc)
        ≤ R * ((4 : ℝ) ^ B_nn * W ^ (2 * B_nn)) * (2 * π) ^ q * W ^ (-M_arc) := by gcongr
      _ = (4 : ℝ) ^ B_nn * (2 * π) ^ q * (R * W ^ (2 * B_nn) * W ^ (-M_arc)) := by ring
      _ ≤ (4 : ℝ) ^ B_nn * (2 * π) ^ q * (Real.log W / W) := by gcongr
  refine hdef.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hB_int_ub (by positivity : 0 ≤ 168 * √π / 2 * R)
  have h2 : (168 * √π / 2 * R) * (2 * K_arc * ((m.factorial : ℝ) / γ ^ (m + 1))) ≤
      (168 * √π / 2 * R) * (2 * K_arc * (Real.exp (M_arc * (q_ceil : ℝ)) * W ^ (-M_arc))) := by
    have hK_nn : 0 ≤ K_arc := by dsimp only [K_arc]; positivity
    gcongr
    exact hfac_ratio.trans hexp_W
  have h3 : (168 * √π / 2 * R) * (2 * K_arc * (Real.exp (M_arc * (q_ceil : ℝ)) * W ^ (-M_arc))) =
      168 * √π * C * Real.exp 1 * π ^ (q_ceil : ℝ) * Real.exp (M_arc * (q_ceil : ℝ)) *
        (R * (1 + R + 1) ^ B_nn * (π / √R) ^ q * W ^ (-M_arc)) := by
    dsimp only [K_arc]; ring
  have h4 := mul_le_mul_of_nonneg_left hR_pow
    (by positivity : 0 ≤ 168 * √π * C * Real.exp 1 * π ^ (q_ceil : ℝ) * Real.exp (M_arc * (q_ceil : ℝ)))
  have h5 := (h1.trans h2).trans (h3.le.trans h4)
  linarith only [h5]

/-- **Lemma FT-R (`ft:riesz`, `lem:finite-airy-bound`)**: finite-disc gap bound at any fixed
Hermite–Biehler level `D : ShellHBData` (both `D.Q = 0` and `D.Q ≠ 0`).

Given envelope constants `(C, B, q)`, slope bound `M ≥ 0`, terminal slope `s > 0`, and shift
parameter `θ ∈ (0, 1/2]` satisfying `2 M θ ∑_{j<m} ω_j ≤ s ω_m / 4`, there exist `W₀ ≥ 4` and
`C' > 0` depending only on `(D, C, B, q, M, s, θ)` such that for every `W ≥ W₀`, good radius
`R ∈ [W²/2, W²/2 + 2]`, `0 ≤ υ ≤ 1`, `0 < x ≤ 1/2`, `0 ≤ d ≤ 1/2`, `0 ≤ r`, `0 ≤ η`, and
every `p` holomorphic on `closedBall 0 (W²)` satisfying the envelope, band sign, site sign,
terminal slope, and line-integral bounds, one has:
`x ≤ C' * (d + υ + Real.log W / W + η + W ^ 2 * r)`. -/
theorem ft_riesz (D : ShellHBData) {C B q M s θ : ℝ}
    (hC : 0 < C) (hq : 0 ≤ q) (hM : 0 ≤ M) (hs : 0 < s) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 2)
    (hθ_bal : 2 * M * θ * hbTopWeights D ≤ s * hbWeight D (D.tm : ℂ) / 4) :
    ∃ W₀ C' : ℝ, 4 ≤ W₀ ∧ 0 < C' ∧
      ∀ (W R υ x d r η : ℝ) (p : ℂ → ℂ) (vSite : ℝ → ℝ),
        W₀ ≤ W → W ^ 2 / 2 ≤ R → R ≤ W ^ 2 / 2 + 2 → HBGoodCircleLoose D R →
        0 ≤ υ → υ ≤ 1 → 0 < x → x ≤ 1 / 2 → 0 ≤ d → d ≤ 1 / 2 → 0 ≤ r → 0 ≤ η →
        AnalyticOnNhd ℂ p (closedBall (0 : ℂ) (W ^ 2)) →
        (∀ u : ℝ, |u| ≤ W ^ 2 → (p (u : ℂ)).im = 0) →
        (∀ u ∈ closedBall (0 : ℂ) (W ^ 2), ¬ (u.im = 0 ∧ u.re ≤ 0) →
          ‖p u‖ ≤ C * airyEnv u * Real.exp (υ * airySqrtRe u) *
            (1 + ‖u‖) ^ B * (airySqrtRe u) ^ (-q)) →
        (∀ u ∈ Icc (-W ^ 2) (D.tm + x), -r ≤ (p (u : ℂ)).re) →
        (∀ t ∈ D.S.erase D.tm, |vSite t - t| ≤ d ∧ -r ≤ (p (vSite t : ℂ)).re ∧
          ∀ u ∈ Icc (t - 1) (t + 1), ‖deriv p (u : ℂ)‖ ≤ M) →
        s * x - r ≤ (p (((D.tm + θ * x : ℝ) : ℂ))).re →
        (∫ v in (-R + θ * x)..(R + θ * x), (p (v : ℂ)).re) ≤ η →
        x ≤ C' * (d + υ + Real.log W / W + η + W ^ 2 * r) := by
  classical
  let B_nn : ℝ := max B 0
  have hB_nn : 0 ≤ B_nn := le_max_right B 0
  let M_S : ℝ := D.S.sup' D.S_nonempty (fun t => |t|)
  have hM_S_nn : 0 ≤ M_S := le_trans (abs_nonneg D.tm) (Finset.le_sup' (fun t => |t|) D.tm_mem)
  have htm_neg : D.tm < -2 := by
    have h1 := D.tm_le_airyZero_one
    have h2 := airyZero_one.2
    linarith only [h1, h2]
  have hωm_pos : 0 < hbWeight D (D.tm : ℂ) := (hbWeight_eq_real D (D.S_zero D.tm_mem)).2
  obtain ⟨C_w, hC_w_pos, hC_w⟩ := hb_weight_sum_linear D
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := ftEtaIntegrand_mul_exp_half_dom hB_nn hq
  let r₀ : ℝ := |D.tm| + 1
  let M₀ : ℝ := C * Real.exp ((4 / 3 : ℝ) * r₀ ^ (3 / 2 : ℝ)) *
      Real.exp (4 * √(r₀ + 1) + 1 * √(r₀ + 1)) * (2 + r₀) ^ B_nn * (4 * √(r₀ + 1)) ^ q
  have hM₀_pos : 0 < M₀ := by positivity
  let q_ceil : ℕ := Nat.ceil q
  let M_arc : ℝ := 2 * B_nn + 8
  have hMarc_pos : 0 < M_arc := by positivity
  let C_θ : ℝ := max (2 / θ) (4 * π * Real.exp M_arc / θ)
  have hCθ_pos : 0 < C_θ := by positivity
  have hlog_sub : Tendsto (fun W : ℝ => (Real.log W + 2) / (W ^ 2 / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun W : ℝ => Real.log W / W) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    refine squeeze_zero' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with W hW
      have : 0 ≤ Real.log W := Real.log_nonneg hW; positivity) ?_
      (by simpa [mul_zero] using (h1.add (tendsto_inv_atTop_zero.const_mul 2)).const_mul 2)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with W hW
    have hW_pos : 0 < W := by linarith only [hW]
    have hW2 : W ≤ W ^ 2 := by nlinarith only [hW]
    have hnum : 0 ≤ Real.log W + 2 := by linarith only [Real.log_nonneg hW]
    have hle1 : (Real.log W + 2) / (W ^ 2 / 2) ≤ (Real.log W + 2) / (W / 2) :=
      div_le_div_of_nonneg_left hnum (by positivity) (by linarith only [hW2])
    refine hle1.trans_eq ?_; field_simp [hW_pos.ne']
  have hev_W : ∀ᶠ W : ℝ in atTop,
      max 4 (max (√(r₀ + 3)) (max (√(2 * (M_S + 4))) (Real.exp ((q_ceil : ℝ) + 3)))) ≤ W ∧
      (Real.log W + 2) / (W ^ 2 / 2) ≤ 1 / (2 * (M_S + 4)) :=
    (eventually_ge_atTop _).and
      (hlog_sub.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (M_S + 4)))))
  obtain ⟨W₀_raw, hW₀_raw⟩ := eventually_atTop.mp hev_W
  let W₀ : ℝ := max W₀_raw 4
  let C_line1 : ℝ := M₀ * (1 - D.tm) * (|D.tm| + 3)
  let C_line2 : ℝ := C * (|D.tm| + 1) * M₁
  let C_arc : ℝ := 168 * √π * C * Real.exp 1 * (4 : ℝ) ^ B_nn * (2 * π) ^ q * π ^ (q_ceil : ℝ) *
      Real.exp (M_arc * (q_ceil : ℝ))
  let C_num : ℝ := 2 * M * hbTopWeights D + (2 * C_w + 1) + 1 + 4 * (C_line1 + C_line2) + C_arc
  let C' : ℝ := max C_θ (C_num / (s * hbWeight D (D.tm : ℂ) / 4))
  refine ⟨W₀, C', le_max_right _ _, lt_of_lt_of_le hCθ_pos (le_max_left _ _), ?_⟩
  intro W R υ x d r η p vSite hW hR_lo hR_hi hgc hυ0 hυ1 hx0 hx1 hd0 hd1 hr0 hη0
    hp_hol _ hp_env hp_band hp_sites hp_term hp_int
  have hW_props := hW₀_raw W ((le_max_left _ _).trans hW)
  have hW4 : 4 ≤ W := (le_max_right _ _).trans hW
  have hW_pos : 0 < W := by linarith only [hW4]
  have hR_ge8 : 8 ≤ R := by nlinarith only [hW4, hR_lo]
  have hR_pos : 0 < R := by linarith only [hR_ge8]
  have hR_le_W2 : R ≤ W ^ 2 := by nlinarith only [hW4, hR_hi]
  have hR1_lt_W2 : R + 1 < W ^ 2 := by nlinarith only [hW4, hR_hi]
  have hlogW_ge : (q_ceil : ℝ) + 3 ≤ Real.log W := by
    have h1 : Real.exp ((q_ceil : ℝ) + 3) ≤ W :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hW_props.1
    calc (q_ceil : ℝ) + 3 = Real.log (Real.exp ((q_ceil : ℝ) + 3)) := (Real.log_exp _).symm
      _ ≤ Real.log W := Real.log_le_log (Real.exp_pos _) h1
  have hlogW_ge3 : 3 ≤ Real.log W := by
    have : (0 : ℝ) ≤ (q_ceil : ℝ) := Nat.cast_nonneg q_ceil
    linarith only [hlogW_ge, this]
  have hlogW_ge2 : 2 ≤ Real.log W := by linarith only [hlogW_ge3]
  by_cases hx_small : x ≤ C_θ * (υ + Real.log W / W)
  · have hCθ_le : C_θ ≤ C' := le_max_left _ _
    have hnn_extra : 0 ≤ d + η + W ^ 2 * r := by positivity
    have hnn_uv : 0 ≤ υ + Real.log W / W := by positivity
    calc x ≤ C_θ * (υ + Real.log W / W) := hx_small
      _ ≤ C' * (υ + Real.log W / W) := mul_le_mul_of_nonneg_right hCθ_le hnn_uv
      _ ≤ C' * (d + υ + Real.log W / W + η + W ^ 2 * r) :=
          mul_le_mul_of_nonneg_left (by linarith only [hnn_extra]) (lt_of_lt_of_le hCθ_pos hCθ_le).le
  push Not at hx_small
  let ℓ : ℝ := θ * x
  let k : ℕ := Nat.ceil (Real.log W)
  have hℓ_pos : 0 < ℓ := mul_pos hθ_pos hx0
  have hℓ_le : ℓ ≤ 1 / 4 := by dsimp only [ℓ]; nlinarith only [hθ_le, hx1, hθ_pos, hx0]
  have hk_ge_log : Real.log W ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt_log1 : (k : ℝ) < Real.log W + 1 := Nat.ceil_lt_add_one (by linarith only [hlogW_ge2])
  have hk1_le_2log : ((k : ℝ) + 1) ≤ 2 * Real.log W := by linarith only [hk_lt_log1, hlogW_ge2]
  have hk_ge_q : q_ceil + 1 ≤ k := by
    have h1 : ((q_ceil + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith only [hlogW_ge, hk_ge_log]
    exact_mod_cast h1
  have hk1_div_R : ((k : ℝ) + 1) * (M_S + 4) / R ≤ 1 / 2 := by
    have h1 : ((k : ℝ) + 1) / R ≤ (Real.log W + 2) / (W ^ 2 / 2) :=
      div_le_div₀ (by positivity) (by linarith only [hk_lt_log1]) (by positivity) hR_lo
    have h2 := h1.trans hW_props.2
    have h3 : (M_S + 4) * (((k : ℝ) + 1) / R) ≤ (M_S + 4) * (1 / (2 * (M_S + 4))) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (M_S + 4) * (1 / (2 * (M_S + 4))) = 1 / 2 := by field_simp [(by positivity : (0 : ℝ) < M_S + 4).ne']
    have heq : ((k : ℝ) + 1) * (M_S + 4) / R = (M_S + 4) * (((k : ℝ) + 1) / R) := by ring
    linarith only [h3, h4, heq]
  have hk1_R_le_half : ((k : ℝ) + 1) / R ≤ 1 / 2 := by
    have h4 : 1 ≤ M_S + 4 := by linarith only [hM_S_nn]
    have hnn : 0 ≤ ((k : ℝ) + 1) / R := by positivity
    have heq : ((k : ℝ) + 1) * (M_S + 4) / R = (M_S + 4) * (((k : ℝ) + 1) / R) := by ring
    nlinarith only [hk1_div_R, heq, h4, hnn]
  have hMS_le_R : M_S + 2 ≤ R := by
    have h1 : √(2 * (M_S + 4)) ≤ W :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hW_props.1
    have h2 : 2 * (M_S + 4) ≤ W ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    linarith only [h2, hR_lo]
  have hr0_le_W2 : r₀ + 2 ≤ W ^ 2 := by
    have h1 : √(r₀ + 3) ≤ W := ((le_max_left _ _).trans (le_max_right _ _)).trans hW_props.1
    have h2 : r₀ + 3 ≤ W ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    linarith only [h2]
  have h2ℓ_sub_υ : ℓ ≤ 2 * ℓ - υ := by
    have h1 : 2 / θ ≤ C_θ := le_max_left _ _
    have hlog_nn : 0 ≤ Real.log W / W := by positivity
    have h2 : 2 / θ * υ ≤ x :=
      calc 2 / θ * υ ≤ C_θ * υ := mul_le_mul_of_nonneg_right h1 hυ0
        _ ≤ C_θ * (υ + Real.log W / W) := mul_le_mul_of_nonneg_left (by linarith only [hlog_nn]) hCθ_pos.le
        _ ≤ x := hx_small.le
    have h3 : 2 * υ ≤ θ * x := by
      have := mul_le_mul_of_nonneg_left h2 hθ_pos.le
      have heq : θ * (2 / θ * υ) = 2 * υ := by field_simp [hθ_pos.ne']
      linarith only [this, heq]
    dsimp only [ℓ]; linarith only [h3, hυ0]
  have hγ_ge : Real.exp M_arc * (((k + 1 - q_ceil) + 1 : ℕ) : ℝ) ≤ ℓ * √R / π := by
    have h1 : 4 * π * Real.exp M_arc / θ ≤ C_θ := le_max_right _ _
    have hlog_nn : 0 ≤ Real.log W / W := by positivity
    have h3 : 4 * π * Real.exp M_arc / θ * (Real.log W / W) ≤ x :=
      calc 4 * π * Real.exp M_arc / θ * (Real.log W / W)
          ≤ C_θ * (Real.log W / W) := mul_le_mul_of_nonneg_right h1 hlog_nn
        _ ≤ C_θ * (υ + Real.log W / W) := mul_le_mul_of_nonneg_left (by linarith only [hυ0]) hCθ_pos.le
        _ ≤ x := hx_small.le
    have h2 : 4 * π * Real.exp M_arc * (Real.log W / W) ≤ ℓ := by
      have h4 := mul_le_mul_of_nonneg_left h3 hθ_pos.le
      have heq : θ * (4 * π * Real.exp M_arc / θ * (Real.log W / W)) =
          4 * π * Real.exp M_arc * (Real.log W / W) := by field_simp [hθ_pos.ne']
      dsimp only [ℓ]; linarith only [h4, heq]
    have hsqR : W / 2 ≤ √R := by
      have h1' : (W / 2) ^ 2 ≤ R := by nlinarith only [hR_lo]
      have := Real.sqrt_le_sqrt h1'
      rwa [Real.sqrt_sq (by linarith only [hW_pos])] at this
    have hm1_le : (((k + 1 - q_ceil) + 1 : ℕ) : ℝ) ≤ 2 * Real.log W := by
      have hle : (k + 1 - q_ceil) + 1 ≤ k + 2 := Nat.add_le_add_right (Nat.sub_le (k + 1) q_ceil) 1
      have hle' : (((k + 1 - q_ceil) + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hle
      linarith only [hle', hk_lt_log1, hlogW_ge3]
    have hγ_lb : 2 * Real.exp M_arc * Real.log W ≤ ℓ * √R / π := by
      rw [le_div_iff₀ Real.pi_pos]
      have hprod := mul_le_mul h2 hsqR (by positivity) hℓ_pos.le
      have heq : 4 * π * Real.exp M_arc * (Real.log W / W) * (W / 2) =
          2 * Real.exp M_arc * Real.log W * π := by field_simp [hW_pos.ne']; ring
      linarith only [hprod, heq]
    nlinarith only [hγ_lb, hm1_le, Real.exp_pos M_arc]
  have hNode_lb := ft_riesz_node_lower D hM hs hθ_pos hθ_le hθ_bal hC_w hR_ge8 hR_le_W2
    hx0 hx1 hd1 hr0 hMS_le_R hk1_div_R hp_hol hp_band hp_sites hp_term
  have hLine_ub := ft_riesz_line_upper D hC hq hM₀_pos hM₁_pos rfl hM₁ hR_ge8 hR1_lt_W2
    hυ1 hx0 hx1 hℓ_pos hℓ_le hr0 hη0 hMS_le_R hr0_le_W2 hk1_R_le_half hp_hol hp_env hp_band hp_int
  have hArc_ub := ft_riesz_arc_bound D hC hq hW4 hR_ge8 hR1_lt_W2 hgc hυ0 hυ1 hℓ_pos hℓ_le
    h2ℓ_sub_υ hlogW_ge2 hk_ge_log hk_ge_q hγ_ge hp_hol hp_env
  have hcombine :
      (∑ z ∈ hbZerosInDisc D R, ((1 + z / (R : ℂ)) ^ (k + 1) * p (z + (ℓ : ℂ))) *
        (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2)).re ≤
      (∫ u in (-R)..R, (1 + (u : ℂ) / (R : ℂ)) ^ (k + 1) * p ((u : ℂ) + (ℓ : ℂ))).re +
        C_arc * (Real.log W / W) := by
    have hre := Complex.abs_re_le_norm
      ((∑ z ∈ hbZerosInDisc D R, ((1 + z / (R : ℂ)) ^ (k + 1) * p (z + (ℓ : ℂ))) *
          (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2)) -
        ∫ u in (-R)..R, (1 + (u : ℂ) / (R : ℂ)) ^ (k + 1) * p ((u : ℂ) + (ℓ : ℂ)))
    rw [Complex.sub_re] at hre
    linarith only [(abs_le.mp (hre.trans hArc_ub)).2]
  have hk1_R_log : ((k : ℝ) + 1) / R ≤ 2 * (Real.log W / W) := by
    have h1 : ((k : ℝ) + 1) / R ≤ (2 * Real.log W) / (W ^ 2 / 2) :=
      div_le_div₀ (by positivity) hk1_le_2log (by positivity) hR_lo
    have h2 : (2 * Real.log W) / (W ^ 2 / 2) ≤ 2 * (Real.log W / W) := by
      have heq : (2 * Real.log W) / (W ^ 2 / 2) = (4 / W) * (Real.log W / W) := by
        field_simp [hW_pos.ne']; ring
      rw [heq]
      have h4W : 4 / W ≤ 1 := (div_le_one hW_pos).mpr hW4
      have hnn : 0 ≤ Real.log W / W := by positivity
      nlinarith only [h4W, hnn]
    exact h1.trans h2
  have h1mD : 0 ≤ 1 - D.tm := by linarith only [htm_neg]
  have hCline_nn : 0 ≤ C_line1 + C_line2 := by dsimp only [C_line1, C_line2]; positivity
  have hline_log : 2 * (C_line1 + C_line2) * (((k : ℝ) + 1) / R) ≤
      4 * (C_line1 + C_line2) * (Real.log W / W) := by nlinarith only [hk1_R_log, hCline_nn]
  have hRr : (2 * C_w + 1) * R * r ≤ (2 * C_w + 1) * W ^ 2 * r := by
    have : 0 ≤ (2 * C_w + 1) * r := by positivity
    nlinarith only [hR_le_W2, this]
  have h_step : s * hbWeight D (D.tm : ℂ) / 4 * x ≤
      2 * M * hbTopWeights D * d + (2 * C_w + 1) * W ^ 2 * r + η +
        (4 * (C_line1 + C_line2) + C_arc) * (Real.log W / W) := by
    dsimp only [C_line1, C_line2] at hline_log ⊢
    linarith only [hNode_lb, hcombine, hLine_ub, hline_log, hRr]
  have hCtop_nn : 0 ≤ 2 * M * hbTopWeights D := mul_nonneg (by positivity) (hbTopWeights_nonneg D)
  have hCarc_nn : 0 ≤ C_arc := by dsimp only [C_arc]; positivity
  have h1 : 2 * M * hbTopWeights D ≤ C_num := by dsimp only [C_num]; linarith only [hCline_nn, hC_w_pos, hCarc_nn]
  have h2 : 2 * C_w + 1 ≤ C_num := by dsimp only [C_num]; linarith only [hCline_nn, hCtop_nn, hCarc_nn]
  have h3 : 1 ≤ C_num := by dsimp only [C_num]; linarith only [hCline_nn, hCtop_nn, hC_w_pos, hCarc_nn]
  have h4 : 4 * (C_line1 + C_line2) + C_arc ≤ C_num := by dsimp only [C_num]; linarith only [hCtop_nn, hC_w_pos]
  have hCnum_nn : 0 ≤ C_num := by linarith only [h3]
  have hlog_nn : 0 ≤ Real.log W / W := by positivity
  have hW2r_nn : 0 ≤ W ^ 2 * r := by positivity
  have hRHS_all : s * hbWeight D (D.tm : ℂ) / 4 * x ≤
      C_num * (d + υ + Real.log W / W + η + W ^ 2 * r) := by
    nlinarith only [h_step, h1, h2, h3, h4, hCnum_nn, hd0, hυ0, hlog_nn, hη0, hW2r_nn]
  have hden_pos : 0 < s * hbWeight D (D.tm : ℂ) / 4 := by positivity
  have hx_le1 : x ≤ (C_num / (s * hbWeight D (D.tm : ℂ) / 4)) *
      (d + υ + Real.log W / W + η + W ^ 2 * r) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]; linarith only [hRHS_all]
  exact hx_le1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_riesz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_riesz

end FormalResearch.ModularBootstrap.FoldTip
