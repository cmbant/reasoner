/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatMacFamily
public import FormalResearch.SignUncertainty.FctWarpOuterPhiK
public import FormalResearch.SignUncertainty.FctWarpSqOuterK

/-!
# Amplitude-generic outer-tail IBP on the middle band (`fct:ce-band`, `fct:warp-asymp` (2))

Proves the outer-tail integration-by-parts bound on `τ > 1.85 τ₁` (`τ₁ = c^{-1/4}`) for an arbitrary
edge-amplitude family `EdgeAmpFamily kind n adm amp` and any `L` with `concreteEll1 ε c L < 2.55`:

* `outerTailInt`: `∫ τ in Ioi 0, outerChiOut c τ * e^{i(c Φ_L(τ) - π/4)} * amp τ`.
* `outerTail_ibp_generic`: for `n ≥ 1`, `outerTailInt` is integrable and bounded by
  `C * c ^ (-(n : ℝ) / 4 - 1 / 8)` uniformly in `(K₄, ε, c, L₁, α, L)` whenever `amp` is an
  `EdgeAmpFamily kind n adm amp` and `concreteEll1 ε c L < 2.55`. (Specialising to `kind = .star`,
  `n = 15`, `amp = concreteEdgeAmpK .star` gives the `O(c^{-31/8})` bound of `warpSqOutComplex_bounds`.)
* `hhatOuterTail_bound`: specialisation to `kind = .ce`, `ε = -1`, `amp = hhatMacAmp`, `n = 12`
  (via `hhatEdgeAmpFamily hK4 h 12`), giving `O(c^{-25/8})` for the raw tail and `O(c^{-29/8}) ≤ O(c^{-5/2})`
  after multiplying by the `c^{-1/2}` prefactor of `h_norm^{ĥ,warp}(L)`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

/-- The outer tail of `warpPhaseIntegralAmp` cut off by `outerChiOut c` (`1 - χ_in(τ / τ₁)`). -/
noncomputable def outerTailInt (kind : StripKernelChoice) (K4 ε c L1 α L : ℝ) (amp : ℝ → ℂ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ),
    ((outerChiOut c τ : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
    amp τ

/-- Adding `(L - L₁) τ` to `concretePhiTildeK ... (L₁, α)` shifts the first parameter to `L`. -/
lemma concretePhiTildeK_shift (kind : StripKernelChoice) (K4 ε c L1 α L τ : ℝ) :
    concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ =
      concretePhiTildeK kind K4 ε c τ (L, α) := by
  unfold concretePhiTildeK concretePhiLambdaK concretePhiPh
  ring

private lemma ofReal_iteratedDeriv_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => (f s : ℂ)) t = ((iteratedDeriv k f t : ℝ) : ℂ) := by
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv m (fun s : ℝ => (f s : ℂ)) = fun s => ((iteratedDeriv m f s : ℝ) : ℂ) :=
        funext ih
      rw [hfun]
      have hdiff : DifferentiableAt ℝ (iteratedDeriv m f) t :=
        (hf.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).differentiableAt
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv

private lemma outer_shoulder_ibp_amp {n : ℕ} {κ_Phi : ℝ} {K_Phi C_χ : ℕ → ℝ} {C_ibp : ℝ}
    {c A_f : ℝ} {f : ℝ → ℂ} {Φ : ℝ → ℝ}
    (hc0 : 0 < c) (hAf_nn : 0 ≤ A_f) (hCχ0 : ∀ k, 0 ≤ C_χ k)
    (hibp : ∀ {u r A : ℝ} {a : ℝ → ℂ},
      0 < u → 0 < r → r ≤ 1 → 0 ≤ A →
      ContDiff ℝ (n : ℕ) a →
      (∀ τ : ℝ, |τ| < r → a τ = 0) →
      (∀ k ≤ n, ∀ τ : ℝ, r < |τ| →
        ‖iteratedDeriv k a τ‖ ≤ A * edgeW τ ^ (-(k : ℤ)) * |τ| ^ (-(1 / 2 : ℝ)) * (1 + |τ|) ^ (-2 : ℤ)) →
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) Φ {τ : ℝ | r < |τ|} →
      (∀ τ : ℝ, r < |τ| → κ_Phi * u ≤ |deriv Φ τ|) →
      (∀ k, 1 ≤ k → k ≤ n → ∀ τ : ℝ, r < |τ| →
        |iteratedDeriv (k + 1) Φ τ| ≤ K_Phi k * edgeW τ ^ (-(k : ℤ)) * |deriv Φ τ|) →
      Integrable (fun τ : ℝ => a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ))) ∧
      ‖∫ τ : ℝ, a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ))‖ ≤
        C_ibp * A * ((c * u) ^ n)⁻¹ * r ^ (1 / 2 - (n : ℝ)))
    (hc16 : (16 : ℝ) ≤ c)
    (hΦ_cd : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) Φ {τ : ℝ | 1.85 * c ^ (-(1 / 4 : ℝ)) < |τ|})
    (hΦ'_lb : ∀ τ : ℝ, 1.85 * c ^ (-(1 / 4 : ℝ)) < |τ| → κ_Phi * c ^ (-(1 / 2 : ℝ)) ≤ |deriv Φ τ|)
    (hΦ_bd : ∀ k, 1 ≤ k → k ≤ n → ∀ τ : ℝ, 1.85 * c ^ (-(1 / 4 : ℝ)) < |τ| →
      |iteratedDeriv (k + 1) Φ τ| ≤ K_Phi k * edgeW τ ^ (-(k : ℤ)) * |deriv Φ τ|)
    (hχ_cd : ContDiff ℝ ∞ (outerChiOut c))
    (hχ_zero : ∀ τ : ℝ, |τ| ≤ 1.85 * c ^ (-(1 / 4 : ℝ)) → outerChiOut c τ = 0)
    (hχ_bd : ∀ k ≤ n, ∀ τ : ℝ, 0 < τ → |iteratedDeriv k (outerChiOut c) τ| ≤ C_χ k * edgeW τ ^ (-(k : ℤ)))
    (hf_cd : ContDiffOn ℝ (n : ℕ) f (Ioi 0))
    (hf_bd : ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
      ‖iteratedDeriv k f τ‖ ≤ A_f * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) :
    let B_chi := (2 : ℝ) ^ n * ∑ j ∈ range (n + 1), C_χ j
    IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((c * Φ τ - π / 4 : ℝ) : ℂ)) * f τ) (Ioi 0) ∧
    ‖∫ τ in Ioi (0 : ℝ), ((outerChiOut c τ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((c * Φ τ - π / 4 : ℝ) : ℂ)) * f τ‖ ≤
      C_ibp * (B_chi * A_f) * ((c * c ^ (-(1 / 2 : ℝ))) ^ n)⁻¹ *
        (1.85 * c ^ (-(1 / 4 : ℝ))) ^ (1 / 2 - (n : ℝ)) := by
  intro B_chi
  set τ₁ := c ^ (-(1 / 4 : ℝ))
  set r := 1.85 * τ₁
  set u := c ^ (-(1 / 2 : ℝ))
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hu : 0 < u := Real.rpow_pos_of_pos hc0 _
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    have hτ₁_le : τ₁ ≤ (1 / 2 : ℝ) := by
      rw [show (1 / 2 : ℝ) = ((16 : ℝ) ^ (-(1 / 4 : ℝ))) by
        rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hc16 (by norm_num)
    dsimp only [r]; linarith only [hτ₁_le]
  let a : ℝ → ℂ := fun τ => if 0 < τ then ((outerChiOut c τ : ℝ) : ℂ) * f τ else 0
  have ha_zero : ∀ τ : ℝ, |τ| < r → a τ = 0 := fun τ hτ => by
    by_cases hpos : 0 < τ
    · dsimp only [a]; rw [ite_eq_left_iff.mpr fun h => absurd hpos h, hχ_zero τ hτ.le, Complex.ofReal_zero, zero_mul]
    · dsimp only [a]; exact ite_eq_right_iff.mpr fun h => absurd h hpos
  have ha_prod_cd : ContDiffOn ℝ (n : ℕ) (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) * f τ) (Ioi 0) :=
    ((Complex.ofRealCLM.contDiff.comp (hχ_cd.of_le (WithTop.coe_le_coe.mpr le_top))).contDiffOn.of_le
      (by exact_mod_cast le_top)).mul hf_cd
  have ha_cd : ContDiff ℝ (n : ℕ) a := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    rcases lt_or_ge τ r with hlt | hge
    · have hev : a =ᶠ[𝓝 τ] (0 : ℝ → ℂ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        by_cases hpos : 0 < s
        · exact ha_zero s (by rw [abs_of_pos hpos]; exact hs)
        · dsimp only [a]; exact ite_eq_right_iff.mpr fun h => absurd h hpos
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
    · have hpos : 0 < τ := lt_of_lt_of_le hr hge
      have hev : a =ᶠ[𝓝 τ] fun s => ((outerChiOut c s : ℝ) : ℂ) * f s := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
        dsimp only [a]; exact ite_eq_left_iff.mpr fun h => absurd hs h
      exact (ha_prod_cd.contDiffAt (isOpen_Ioi.mem_nhds hpos)).congr_of_eventuallyEq hev
  have hBχ_nn : 0 ≤ B_chi := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hCχ0 j)
  have hBA_nn : 0 ≤ B_chi * A_f := mul_nonneg hBχ_nn hAf_nn
  have ha_bd : ∀ k ≤ n, ∀ τ : ℝ, r < |τ| →
      ‖iteratedDeriv k a τ‖ ≤
        (B_chi * A_f) * edgeW τ ^ (-(k : ℤ)) * |τ| ^ (-(1 / 2 : ℝ)) * (1 + |τ|) ^ (-2 : ℤ) := by
    intro k hk τ hτ
    have hτ0 : τ ≠ 0 := abs_pos.mp (lt_trans hr hτ)
    have hwk_nn : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ0).le _
    have hrp_nn : 0 ≤ |τ| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
    have h1t_nn : 0 ≤ (1 + |τ|) ^ (-2 : ℤ) := zpow_nonneg (by linarith only [abs_nonneg τ]) _
    rcases lt_or_gt_of_ne hτ0 with hneg | hpos
    · have hev : a =ᶠ[𝓝 τ] (0 : ℝ → ℂ) := by
        filter_upwards [isOpen_Iio.mem_nhds hneg] with s hs
        dsimp only [a]; exact ite_eq_right_iff.mpr fun h => absurd h (not_lt_of_gt hs)
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hBA_nn hwk_nn) hrp_nn) h1t_nn
    · have hτr : r < τ := by simpa [abs_of_pos hpos] using hτ
      have hev : a =ᶠ[𝓝 τ] fun s => ((outerChiOut c s : ℝ) : ℂ) * f s := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
        dsimp only [a]; exact ite_eq_left_iff.mpr fun h => absurd hs h
      rw [hev.iteratedDeriv_eq k]
      have hSr : IsOpen (Ioi r) := isOpen_Ioi
      have hSr0 : ∀ t ∈ Ioi r, t ≠ 0 := fun t ht => (lt_trans hr ht).ne'
      have hχ_C : ContDiffOn ℝ (n : ℕ) (fun t : ℝ => ((outerChiOut c t : ℝ) : ℂ)) (Ioi r) :=
        ((Complex.ofRealCLM.contDiff.comp (hχ_cd.of_le (WithTop.coe_le_coe.mpr le_top))).contDiffOn.of_le
          (by exact_mod_cast le_top)).mono fun t _ => mem_univ t
      have hχ_C_bd : ∀ j ≤ n, ∀ t ∈ Ioi r,
          ‖iteratedDeriv j (fun s : ℝ => ((outerChiOut c s : ℝ) : ℂ)) t‖ ≤
            C_χ j * (1 : ℝ) * edgeW t ^ (-(j : ℤ)) := fun j hj t ht => by
        rw [ofReal_iteratedDeriv_eq hχ_cd, Complex.norm_real, Real.norm_eq_abs, mul_one]
        exact hχ_bd j hj t (lt_trans hr ht)
      have hf_Sr : ContDiffOn ℝ (n : ℕ) f (Ioi r) := hf_cd.mono fun t ht => lt_trans hr ht
      have hf_Sr_bd : ∀ j ≤ n, ∀ t ∈ Ioi r,
          ‖iteratedDeriv j f t‖ ≤ A_f * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-2 : ℤ)) * edgeW t ^ (-(j : ℤ)) :=
        fun j hj t ht => by
          have := hf_bd j hj t (lt_trans hr ht)
          linarith only [this, show A_f * edgeW t ^ (-(j : ℤ)) * t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-2 : ℤ) =
            A_f * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-2 : ℤ)) * edgeW t ^ (-(j : ℤ)) by ring]
      have hmul := iteratedDeriv_mul_edgeW hSr hSr0 hχ_C hf_Sr
        (fun _ _ => zero_le_one)
        (fun t ht => mul_nonneg (Real.rpow_nonneg (lt_trans hr ht).le _)
          (zpow_nonneg (by linarith only [lt_trans hr ht]) _))
        (fun j _ => hCχ0 j) (fun _ _ => hAf_nn) hχ_C_bd hf_Sr_bd k hk τ hτr
      have hsum_le : ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * C_χ j * A_f ≤ B_chi * A_f := by
        have h1 : ∀ j ∈ range (k + 1), (Nat.choose k j : ℝ) * C_χ j ≤ (2 : ℝ) ^ n * C_χ j := fun j hj => by
          have hj_le : Nat.choose k j ≤ 2 ^ k := by
            calc Nat.choose k j ≤ ∑ i ∈ range (k + 1), Nat.choose k i :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
              _ = 2 ^ k := Nat.sum_range_choose k
          have h2kn : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hk
          have hch : (Nat.choose k j : ℝ) ≤ (2 : ℝ) ^ n := le_trans (by exact_mod_cast hj_le) h2kn
          exact mul_le_mul_of_nonneg_right hch (hCχ0 j)
        have h2 : ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * C_χ j ≤
            ∑ j ∈ range (k + 1), (2 : ℝ) ^ n * C_χ j := Finset.sum_le_sum h1
        have h3 : ∑ j ∈ range (k + 1), (2 : ℝ) ^ n * C_χ j ≤ B_chi := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
              fun j _ _ => hCχ0 j) (by positivity)
        calc ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * C_χ j * A_f
            = (∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * C_χ j) * A_f := by rw [Finset.sum_mul]
          _ ≤ B_chi * A_f := mul_le_mul_of_nonneg_right (h2.trans h3) hAf_nn
      rw [one_mul] at hmul
      rw [abs_of_pos hpos] at hrp_nn h1t_nn ⊢
      refine hmul.trans ?_
      calc (∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * C_χ j * A_f) *
            (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * edgeW τ ^ (-(k : ℤ))
          ≤ (B_chi * A_f) * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * edgeW τ ^ (-(k : ℤ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le (mul_nonneg hrp_nn h1t_nn)) hwk_nn
        _ = (B_chi * A_f) * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by ring
  obtain ⟨hint_R, hbd_R⟩ := hibp hu hr hr1 hBA_nn ha_cd ha_zero ha_bd hΦ_cd hΦ'_lb hΦ_bd
  set ζ : ℂ := Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ)))
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    rw [show -(Complex.I * ((π / 4 : ℝ) : ℂ)) = ((-(π / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hfn_eq_Ioi : EqOn
      (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) * Complex.exp (Complex.I * ((c * Φ τ - π / 4 : ℝ) : ℂ)) * f τ)
      (fun τ : ℝ => ζ * (a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)))) (Ioi 0) := fun τ hτ => by
    have hpos : 0 < τ := hτ
    have ha_τ : a τ = ((outerChiOut c τ : ℝ) : ℂ) * f τ := ite_eq_left_iff.mpr fun h => absurd hpos h
    dsimp only
    rw [ha_τ]
    have hexp : Complex.exp (Complex.I * ((c * Φ τ - π / 4 : ℝ) : ℂ)) =
        ζ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) := by
      dsimp only [ζ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  have hint_Ioi : IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((c * Φ τ - π / 4 : ℝ) : ℂ)) * f τ) (Ioi 0) := by
    have hbase : IntegrableOn (fun τ : ℝ => ζ * (a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)))) (Ioi 0) :=
      hint_R.integrableOn.const_mul ζ
    exact hbase.congr_fun hfn_eq_Ioi.symm measurableSet_Ioi
  have hint_eq : ∫ τ in Ioi (0 : ℝ), ((outerChiOut c τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((c * Φ τ - π / 4 : ℝ) : ℂ)) * f τ =
      ζ * ∫ τ : ℝ, a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfn_eq_Ioi, integral_const_mul]
    congr 1
    have hzero : ∀ τ ∈ (Ioi (0 : ℝ))ᶜ, a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) = 0 := fun τ hτ => by
      have hnot : ¬ (0 < τ) := hτ
      have : a τ = 0 := ite_eq_right_iff.mpr fun h => absurd h hnot
      rw [this, zero_mul]
    exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero)
  refine ⟨hint_Ioi, ?_⟩
  rw [hint_eq, norm_mul, hζ_norm, one_mul]
  exact hbd_R

private lemma outer_rpow_simplify {c : ℝ} (hc0 : 0 < c) (n : ℕ) :
    ((c * c ^ (-(1 / 2 : ℝ))) ^ n)⁻¹ * (1.85 * c ^ (-(1 / 4 : ℝ))) ^ (1 / 2 - (n : ℝ)) =
      (1.85 : ℝ) ^ (1 / 2 - (n : ℝ)) * c ^ (-(n : ℝ) / 4 - 1 / 8) := by
  have hc12 : c * c ^ (-(1 / 2 : ℝ)) = c ^ (1 / 2 : ℝ) := by
    calc c * c ^ (-(1 / 2 : ℝ)) = c ^ (1 : ℝ) * c ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = c ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hc0 _ _).symm
      _ = c ^ (1 / 2 : ℝ) := by norm_num
  rw [hc12, ← Real.rpow_natCast (c ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul hc0.le, ← Real.rpow_neg hc0.le,
    Real.mul_rpow (by norm_num) (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le]
  calc c ^ (-((1 / 2 : ℝ) * (n : ℝ))) * ((1.85 : ℝ) ^ (1 / 2 - (n : ℝ)) * c ^ (-(1 / 4 : ℝ) * (1 / 2 - (n : ℝ))))
      = (1.85 : ℝ) ^ (1 / 2 - (n : ℝ)) * (c ^ (-((1 / 2 : ℝ) * (n : ℝ))) * c ^ (-(1 / 4 : ℝ) * (1 / 2 - (n : ℝ)))) := by ring
    _ = (1.85 : ℝ) ^ (1 / 2 - (n : ℝ)) * c ^ (-((1 / 2 : ℝ) * (n : ℝ)) + -(1 / 4 : ℝ) * (1 / 2 - (n : ℝ))) := by
        rw [← Real.rpow_add hc0]
    _ = (1.85 : ℝ) ^ (1 / 2 - (n : ℝ)) * c ^ (-(n : ℝ) / 4 - 1 / 8) := by congr 2; ring

/-- **Amplitude-generic outer-tail IBP** on `τ > 1.85 τ₁`: for any `EdgeAmpFamily kind n adm amp`
with `n ≥ 1`, whenever `concreteEll1 ε c L < 2.55` and the standard parameter size bounds hold,
the outer tail `outerTailInt kind K4 ε c L1 α L (amp K4 c L1 α)` is integrable and bounded by
`C * c ^ (-(n : ℝ) / 4 - 1 / 8)`. -/
theorem outerTail_ibp_generic (kind : StripKernelChoice) (n : ℕ) (hn : 1 ≤ n)
    (adm : ℝ → ℝ → ℝ → ℝ → Prop) (amp : ℝ → ℝ → ℝ → ℝ → ℝ → ℂ)
    (hamp : EdgeAmpFamily kind n adm amp) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 16 ≤ c₀ ∧
      ∀ {K4 ε c L1 α L : ℝ}, adm K4 c L1 α → 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
        |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
        |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        concreteEll1 ε c L < 2.55 →
        IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
          amp K4 c L1 α τ) (Ioi 0) ∧
        ‖outerTailInt kind K4 ε c L1 α L (amp K4 c L1 α)‖ ≤ C * c ^ (-(n : ℝ) / 4 - 1 / 8) := by
  obtain ⟨A, cA, hA0, hcA16, hA⟩ := hamp
  obtain ⟨κ_Phi, cPhi, K_Phi, hκ_pos, hcPhi1, hK_nn, hPhi_sh⟩ := outerPhi_shoulder_boundsK kind n hn
  obtain ⟨C_ibp, hCibp_nn, hibp⟩ := fct_edge_ibp_shoulder (n := n) hn hκ_pos hK_nn
  obtain ⟨C_χ, hCχ0, hχ_all⟩ := outerChiOut_edge_bounds_pub n
  let B_chi : ℝ := (2 : ℝ) ^ n * ∑ j ∈ range (n + 1), C_χ j
  have hBχ_nn : 0 ≤ B_chi := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hCχ0 j)
  let C_fin : ℝ := C_ibp * (B_chi * A) * (1.85 : ℝ) ^ (1 / 2 - (n : ℝ))
  have hCfin : 0 ≤ C_fin := mul_nonneg (mul_nonneg hCibp_nn (mul_nonneg hBχ_nn hA0))
    (Real.rpow_nonneg (by norm_num) _)
  refine ⟨C_fin, max cA cPhi, hCfin, le_trans hcA16 (le_max_left _ _),
    fun {K4 ε c L1 α L} hadm hK4 hε hc hτD hK4τ hL1 hα hell => ?_⟩
  have hcA : cA ≤ c := (le_max_left _ _).trans hc
  have hcPhi : cPhi ≤ c := (le_max_right _ _).trans hc
  have hc16 : (16 : ℝ) ≤ c := hcA16.trans hcA
  have hc0 : 0 < c := by linarith only [hc16]
  obtain ⟨hf_cd, hf_bd⟩ := hA hadm hK4 hcA hτD hK4τ hL1 hα
  obtain ⟨hΦ_cd, hΦ'_lb, hΦ_bd⟩ := hPhi_sh hK4 hε hcPhi hτD hK4τ hell hα
  obtain ⟨hχ_cd, hχ_zero, hχ_bd⟩ := hχ_all hc0
  obtain ⟨hint_outer, hbd_outer⟩ := outer_shoulder_ibp_amp hc0 hA0 hCχ0 (hibp hc0) hc16
    hΦ_cd hΦ'_lb hΦ_bd hχ_cd hχ_zero hχ_bd hf_cd hf_bd
  have hcongr : EqOn
      (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
        amp K4 c L1 α τ)
      (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((c * outerPhiK kind K4 ε c L α τ - π / 4 : ℝ) : ℂ)) *
        amp K4 c L1 α τ) (Ioi 0) := fun τ hτ => by
    dsimp only
    rw [concretePhiTildeK_shift, outerPhi_eq_concretePhiTildeK kind hτ]
  refine ⟨hint_outer.congr_fun hcongr.symm measurableSet_Ioi, ?_⟩
  unfold outerTailInt
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  refine hbd_outer.trans_eq ?_
  rw [mul_assoc, outer_rpow_simplify hc0 n]
  dsimp only [C_fin, B_chi]
  ring

/-- **Outer-tail bound for `ĥ`** on the middle band (`n = 12` integrations by parts):
for any `L` with `concreteEll1 (-1) c L < 2.55` (in particular all `L ≤ 3 * physDelta c`),
the outer tail of `hhatPhaseInt` is integrable and bounded by `C * c ^ (-(25 / 8 : ℝ))`,
hence after multiplying by the `c^{-1/2}` prefactor of `h_norm^{ĥ,warp}(L)` is `O(c^{-29/8}) ≤ O(c^{-5/2})`. -/
theorem hhatOuterTail_bound {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 16 ≤ c₀ ∧
      ∀ {c L : ℝ}, c₀ ≤ c → concreteEll1 (-1) c L < 2.55 →
        let L1 := fctWarpL1K .ce h (-1) c
        let α := fctWarpAlphaK .ce h (-1) c
        IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
          hhatMacAmp K4 c L1 α τ) (Ioi 0) ∧
        ‖outerTailInt .ce K4 (-1) c L1 α L (hhatMacAmp K4 c L1 α)‖ ≤ C * c ^ (-(25 / 8 : ℝ)) := by
  obtain ⟨C, c_ibp, hC0, hcibp16, hibp⟩ :=
    outerTail_ibp_generic .ce 12 (by norm_num) (hhatAdm h) hhatMacAmp (hhatEdgeAmpFamily hK4 h 12)
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve .ce h
  obtain ⟨c_sz, hc_sz1, hsz⟩ := hhat_size_conditions .ce hK4 Cz
  obtain ⟨KL, cL, _, hL1_bd⟩ := FctSym.physL1_leK .ce (fctWarpT1K .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).1⟩
  have hev : ∀ᶠ c : ℝ in atTop,
      c_ibp ≤ c ∧ cz ≤ c ∧ c_sz ≤ c ∧ cL ≤ c ∧
      KL * c ^ (-(1 / 6 : ℝ)) ≤ 3 := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _) ?_)))
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul KL
    rw [mul_zero] at ht
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 3))
  obtain ⟨c₁, hc₁⟩ := eventually_atTop.mp hev
  refine ⟨C, max 16 c₁, hC0, le_max_left _ _, fun {c L} hc hell => ?_⟩
  obtain ⟨hc_ibp, hc_z, hc_sz, hc_L, hKL_le⟩ := hc₁ c ((le_max_right _ _).trans hc)
  have hc16 : (16 : ℝ) ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc16]
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  obtain ⟨-, hα_z⟩ := hCz (-1) c hε hc_z
  obtain ⟨hτD, hK4τ, hα2⟩ := hsz hc_sz hα_z
  have hL1_le : |fctWarpL1K .ce h (-1) c| ≤ 3 * c ^ (-(1 / 2 : ℝ)) := by
    have hL1eq : FctSym.physL1 (fctWarpT1K .ce h) (-1) c = fctWarpL1K .ce h (-1) c := by
      unfold FctSym.physL1
      exact physL1_fctWarpT1K .ce h hc0
    have h1 : |fctWarpL1K .ce h (-1) c| ≤ KL * c ^ (-(2 / 3 : ℝ)) := by
      rw [← hL1eq]; exact hL1_bd (-1) c hε hc_L
    have he : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    calc |fctWarpL1K .ce h (-1) c| ≤ KL * c ^ (-(2 / 3 : ℝ)) := h1
      _ = (KL * c ^ (-(1 / 6 : ℝ))) * c ^ (-(1 / 2 : ℝ)) := by rw [he]; ring
      _ ≤ 3 * c ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hKL_le (Real.rpow_nonneg hc0.le _)
  have hres := hibp ⟨rfl, rfl, rfl⟩ hK4 (Or.inr rfl) hc_ibp hτD hK4τ hL1_le hα2 hell
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  congr 2; norm_num

/-- info: 'FormalResearch.SignUncertainty.outerTail_ibp_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTail_ibp_generic

/-- info: 'FormalResearch.SignUncertainty.hhatOuterTail_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatOuterTail_bound

end FormalResearch.SignUncertainty
