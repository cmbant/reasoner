module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL4PartIc
public import FormalResearch.ModularBootstrap.Spin.SpinZL6ScaledFull

/-!
# SPIN-Z Part L (L7): Part I against `dν_V`, case (a) (small spin `Δ' ≤ 5·10⁻⁵`)

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.4 (`spinnotes:L4`),
Part I against `dν_V`, "(a) Small spin ($0 ≤ Δ' ≤ 5×10^{-5}$)":

* `κ' ≥ κ_* - 10⁻⁴` (`κ' = t'/a`): the slit tip is placed at the evaluation point,
  `b_t(κ', Δ') = b'`, and `eq:L-scaled-tip` (`spinZ_scaledTip_poly_full`) gives
  `|H(b')| e^{12aL} ≤ C a⁶ d^{-m} e^{-c a d^{3/2}} M[Φ]` with `d = κ_* - κ' + Δ'² ≥ (11/12) δ_c`,
  `a d^{3/2} ≳ K^{3/2} log a`; the factor `a^{-c K/2}` beats `a^{6+2m+D}` once `K ≥ K₀(D)`.
* `κ' < κ_* - 10⁻⁴`: the plain tip is placed at `κ_p = κ_* - 5·10⁻⁵`; `12 C₁^orig(b_t, Δ') ≤ -10⁻⁴`
  (`szF12_small_spin`, `d₀ ≤ 5`), and `b_t² - b'² ≥ 1.25·10⁻⁵` gives the uniform deficit
  `tip_deficit_uniform` (replacing the paper's continuity-plus-compactness argument, see
  `SpinZL4TipNeg`) and `partITerm_le_of_deficit` with `ε₀ = 2·10⁻⁵`.

**Proved** (guards `[propext, Classical.choice, Quot.sound]`; assumes `SpinZEnclosures`):
`l4PartISlice_a1`, `l4PartISlice_a2`, and the packaged `l4PartISlice_a`: the slice bound
`partITerm ≤ C a^{-D} M[Φ] e^{-2Y(x')}` for `Δ' ≤ 5·10⁻⁵`, `K ≥ K₀(D)`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: the plain tip at `κ_p = κ_* - 5·10⁻⁵` -/

/-- **Part I slice bound, case (a), `κ' < κ_* - 10⁻⁴`**: there are `C, c > 0`, `q ∈ ℕ` such that for
`a ≥ 100`, every cut `T_cut`, `x ∈ Ω_0^ℤ` and shift `n` with `Δ' ≤ 5·10⁻⁵` and
`t' < (κ_* - 10⁻⁴) a`, `partITerm ≤ C a^q e^{-ca} M[Φ] e^{-2Y(x')}`. -/
theorem l4PartISlice_a2 (E : SpinZEnclosures) : ∃ C c : ℝ, ∃ q : ℕ, 0 < C ∧ 0 < c ∧
    ∀ {a Tcut : ℝ}, 100 ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {x : ℝ × ℝ},
      x ∈ narOmega → ∀ n : ℕ × ℕ × ℕ, partIDelta a x n ≤ 5 / 100000 →
      (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) <
        (kappaStar - 1 / 10000) * a →
      partITerm Φ Tcut x n ≤
        C * a ^ q * Real.exp (-(c * a)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
          Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
            √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) := by
  obtain ⟨C0, P0, hC0, hP0, hdefl⟩ := partITerm_le_of_deficit
  set κp : ℝ := kappaStar - 5 / 100000 with hκp
  set ε0 : ℝ := 2 / 100000 with hε0
  have hκpI : κp ∈ Icc (kappaStar - 1 / 10000) kappaStar := ⟨by rw [hκp]; linarith, by rw [hκp]; linarith⟩
  obtain ⟨ξ₀, θ, hξ₀, hξ₀1, hθ, htip⟩ := tip_deficit_uniform (A₁ := 1 / 9) (A₂ := 1)
    (Δ₂ := 1 / 20000) (γ := 1 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hε0pos : 0 < ε0 := by rw [hε0]; norm_num
  have hsqε : 0 < √ε0 := Real.sqrt_pos.2 hε0pos
  set μ : ℝ := min (√ε0) ξ₀ with hμ
  have hμpos : 0 < μ := lt_min hsqε hξ₀
  have hdef : ∀ {Δ b : ℝ}, Δ ∈ Iic (1 / 20000 : ℝ) → 0 ≤ Δ → 2 * Δ < κp → 0 ≤ b →
      b < btOf κp Δ →
      12 * (uOrig (btOf κp Δ) Δ (b : ℂ) + spinL Δ b) ≤ -θ * min (xiChart (btOf κp Δ) b) ξ₀ := by
    intro Δ b hΔS hΔ0 hΔκ hb0 hb
    have hΔS' : Δ ≤ 1 / 20000 := hΔS
    obtain ⟨hbt0, hbtx, hsq1, hsq⟩ := btOf_facts hκpI.1 hκpI.2 hΔ0 hΔS'
    have hbt19 : 1 / 9 ≤ btOf κp Δ := by
      by_contra h
      rw [not_le] at h
      nlinarith
    have hA1 : 1 / 9 ≤ aOfBt (btOf κp Δ) := aOfBt_ge_ninth hbt19
    have hA2 : aOfBt (btOf κp Δ) ≤ 1 := by
      have hsb : Real.sinh (π * btOf κp Δ) ≤ 1 := by
        rw [← sinh_pi_mul_xiStar]
        exact Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hbtx Real.pi_pos.le)
      have hs0 : 0 ≤ Real.sinh (π * btOf κp Δ) := Real.sinh_nonneg_iff.mpr (by positivity)
      unfold aOfBt
      nlinarith
    have hc1 : 12 * szC1 (btOf κp Δ) Δ ≤ -(1 / 10000) := by
      have h := szF12_small_spin E.k4a_quad (δ := 5 / 100000) (Δ := Δ) (by norm_num) (by norm_num)
        hΔ0 hΔS'
      have h5 := szD0_le_five
      have h6 := mul_le_mul_of_nonneg_right h5 hΔ0
      unfold szF12 at h
      rw [← hκp] at h
      nlinarith [sq_nonneg Δ]
    exact htip hbt0 hA1 hA2 hΔ0 hΔS' hc1 hb0 hb
  refine ⟨C0 * (1 + (√ε0)⁻¹) ^ P0 * 2, θ * μ, 3, by positivity, by positivity, ?_⟩
  intro a Tcut ha Φ hΦ x hx n hΔ hlt
  have ha0 : 0 < a := by linarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hT2 : (κp - 5 / 2 * ε0) * a = (kappaStar - 1 / 10000) * a := by rw [hκp, hε0]; ring
  have hlt2 : (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) <
      (κp - 5 / 2 * ε0) * a := by rw [hT2]; exact hlt
  have hmono := partITerm_le_of_lt (Φ := Φ) (T₁ := Tcut) (x := x) (n := n) hlt2
  have hbound := hdefl (a := a) (ε0 := ε0) (κ := κp) (Tcut := (κp - 5 / 2 * ε0) * a)
    (θ := θ) (ξ₀ := ξ₀) (S := Iic (1 / 20000 : ℝ)) ha hε0pos hκpI.2 le_rfl hθ.le hdef hΦ hx n
    (by show partIDelta a x n ≤ 1 / 20000; linarith)
  have hlog : Real.log (2 + a) ≤ 2 * a := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + a)
    linarith
  have hlog0 : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  set Ye : ℝ := Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
    √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) with hYe
  have hYe0 : 0 < Ye := Real.exp_pos _
  have hpow0 : 0 ≤ (1 + (√ε0)⁻¹) ^ P0 := Real.rpow_nonneg (by positivity) _
  have hexp : Real.exp (-(a * θ * min (√ε0) ξ₀)) = Real.exp (-(θ * μ * a)) := by
    rw [hμ]; congr 1; ring
  rw [hexp] at hbound
  have hE0 := (Real.exp_pos (-(θ * μ * a))).le
  calc partITerm Φ Tcut x n ≤ partITerm Φ ((κp - 5 / 2 * ε0) * a) x n := hmono
    _ ≤ C0 * (1 + (√ε0)⁻¹) ^ P0 * (a ^ 2 * Real.log (2 + a) * M) *
          Real.exp (-(θ * μ * a)) * Ye := hbound
    _ ≤ C0 * (1 + (√ε0)⁻¹) ^ P0 * (a ^ 2 * (2 * a) * M) * Real.exp (-(θ * μ * a)) * Ye := by
        have hX : a ^ 2 * Real.log (2 + a) * M ≤ a ^ 2 * (2 * a) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) hM0
        have h1 := mul_le_mul_of_nonneg_left hX (mul_nonneg hC0.le hpow0)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hE0) hYe0.le
    _ = C0 * (1 + (√ε0)⁻¹) ^ P0 * 2 * a ^ 3 * Real.exp (-(θ * μ * a)) * M * Ye := by ring

/-! ### Section 2: the tip at the evaluation point, `κ' ≥ κ_* - 10⁻⁴` -/

lemma l4Delta_eq_sq {K a : ℝ} (ha : 3 ≤ a) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s ^ 3 = Real.log a / a ∧ l4Delta K a = K * s ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hlog0 : 0 < Real.log a := Real.log_pos (by linarith)
  have hu0 : 0 < Real.log a / a := div_pos hlog0 ha0
  have hu1 : Real.log a / a ≤ 1 := by
    rw [div_le_one ha0]
    have := Real.log_le_sub_one_of_pos ha0
    linarith
  set u : ℝ := Real.log a / a with hu
  refine ⟨u ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos hu0 _, Real.rpow_le_one hu0.le hu1 (by norm_num),
    ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    norm_num
  · unfold l4Delta
    rw [← hu, ← Real.rpow_natCast (u ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hu0.le]
    norm_num

lemma tL_add_tR_sub_abs {tL tR : ℝ} : tL + tR - |tL - tR| = 2 * min tL tR := by
  rcases le_total tL tR with h | h
  · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
  · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring

/-- The quantitative core of case (a1): `C a⁶ d^{-m} e^{-c a d^{3/2}} ≤ C (12/11)^m a^{-D}` for
`d ≥ (11/12) K s²`, `s³ = log a / a`, `K ≥ 2(6 + 2m + D⁺)/c`. -/
lemma a1_quant {a K s c d D Cs : ℝ} {m : ℕ} (hCs : 0 < Cs) (ha : 216 ≤ a) (hK1 : 1 ≤ K)
    (hc : 0 < c) (hKc : 2 * (6 + 2 * (m : ℝ) + max D 0) / c ≤ K) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hs3 : s ^ 3 = Real.log a / a) (hd0' : 11 / 12 * (K * s ^ 2) ≤ d) :
    Cs * a ^ 6 * (d ^ m)⁻¹ * Real.exp (-(c * a * (d * √d))) ≤ Cs * (12 / 11) ^ m * a ^ (-D) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hlog1 : 1 ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le ha0]
    have := Real.exp_one_lt_d9
    linarith
  have hKs : s ^ 2 ≤ K * s ^ 2 := le_mul_of_one_le_left (sq_nonneg s) hK1
  have hs_a : 1 / a ≤ s := by
    have h1 : 1 / a ≤ s ^ 3 := by
      rw [hs3]; exact div_le_div_of_nonneg_right hlog1 ha0.le
    have h2 : s ^ 3 ≤ s := by
      calc s ^ 3 = s * s ^ 2 := by ring
        _ ≤ s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hs0.le hs1) hs0.le
        _ = s := mul_one s
    linarith only [h1, h2]
  have hdlow : 11 / 12 * (1 / a) ^ 2 ≤ d := by
    have : (1 / a) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hs_a 2
    linarith only [this, hd0', hKs]
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hdlow
  have hpowd : ((d ^ m)⁻¹ : ℝ) ≤ (12 / 11) ^ m * a ^ (2 * m) := by
    have h1 : (11 / 12 * (1 / a) ^ 2) ^ m ≤ d ^ m := pow_le_pow_left₀ (by positivity) hdlow m
    have h2 : ((d ^ m)⁻¹ : ℝ) ≤ ((11 / 12 * (1 / a) ^ 2) ^ m)⁻¹ := inv_anti₀ (by positivity) h1
    refine h2.trans (le_of_eq ?_)
    have e : (11 / 12 * (1 / a) ^ 2)⁻¹ = (12 / 11) * a ^ 2 := by field_simp
    rw [← inv_pow, e, mul_pow, ← pow_mul]
  have hsqrt : 9 / 10 * s ≤ √d := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith only [hd0', hKs, sq_nonneg s]
  have hdsd : K / 2 * s ^ 3 ≤ d * √d := by
    have h1 : 11 / 12 * (K * s ^ 2) * (9 / 10 * s) ≤ d * √d :=
      mul_le_mul hd0' hsqrt (by positivity) hd0.le
    have h2 : K / 2 * s ^ 3 ≤ 11 / 12 * (K * s ^ 2) * (9 / 10 * s) := by
      have : 0 ≤ K * s ^ 3 := by positivity
      nlinarith only [this]
    exact h2.trans h1
  have hexp1 : Real.exp (-(c * a * (d * √d))) ≤ a ^ (-(c * K / 2)) := by
    rw [Real.rpow_def_of_pos ha0]
    apply Real.exp_le_exp.2
    have h1 : c * a * (K / 2 * s ^ 3) ≤ c * a * (d * √d) :=
      mul_le_mul_of_nonneg_left hdsd (by positivity)
    have h2 : c * a * (K / 2 * s ^ 3) = Real.log a * (c * K / 2) := by
      have : a * s ^ 3 = Real.log a := by rw [hs3]; field_simp
      calc c * a * (K / 2 * s ^ 3) = c * K / 2 * (a * s ^ 3) := by ring
        _ = _ := by rw [this]; ring
    linarith only [h1, h2]
  have hcK : 6 + 2 * (m : ℝ) + max D 0 ≤ c * K / 2 := by
    have := (div_le_iff₀ hc).1 hKc
    linarith only [this]
  have hpoly : a ^ 6 * ((12 / 11) ^ m * a ^ (2 * m)) * a ^ (-(c * K / 2)) ≤
      (12 / 11) ^ m * a ^ (-D) := by
    have h1 : a ^ 6 * a ^ (2 * m) = a ^ (((6 + 2 * m : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast, ← pow_add]
    have h2 : a ^ (((6 + 2 * m : ℕ) : ℝ)) * a ^ (-(c * K / 2)) =
        a ^ (((6 + 2 * m : ℕ) : ℝ) + -(c * K / 2)) := (Real.rpow_add ha0 _ _).symm
    have h3 : a ^ (((6 + 2 * m : ℕ) : ℝ) + -(c * K / 2)) ≤ a ^ (-D) := by
      apply Real.rpow_le_rpow_of_exponent_le ha1
      push_cast
      have : D ≤ max D 0 := le_max_left D 0
      linarith only [this, hcK]
    calc a ^ 6 * ((12 / 11) ^ m * a ^ (2 * m)) * a ^ (-(c * K / 2))
        = (12 / 11) ^ m * (a ^ 6 * a ^ (2 * m) * a ^ (-(c * K / 2))) := by ring
      _ = (12 / 11) ^ m * (a ^ (((6 + 2 * m : ℕ) : ℝ)) * a ^ (-(c * K / 2))) := by rw [h1]
      _ = (12 / 11) ^ m * a ^ (((6 + 2 * m : ℕ) : ℝ) + -(c * K / 2)) := by rw [h2]
      _ ≤ (12 / 11) ^ m * a ^ (-D) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hE0 := (Real.exp_pos (-(c * a * (d * √d)))).le
  have h1 := mul_le_mul_of_nonneg_left hpowd (by positivity : (0 : ℝ) ≤ Cs * a ^ 6)
  have h2 := mul_le_mul h1 hexp1 hE0 (by positivity)
  calc Cs * a ^ 6 * (d ^ m)⁻¹ * Real.exp (-(c * a * (d * √d)))
      ≤ Cs * a ^ 6 * ((12 / 11) ^ m * a ^ (2 * m)) * a ^ (-(c * K / 2)) := h2
    _ = Cs * (a ^ 6 * ((12 / 11) ^ m * a ^ (2 * m)) * a ^ (-(c * K / 2))) := by ring
    _ ≤ Cs * ((12 / 11) ^ m * a ^ (-D)) := mul_le_mul_of_nonneg_left hpoly hCs.le
    _ = Cs * (12 / 11) ^ m * a ^ (-D) := by ring

set_option maxHeartbeats 1000000 in
/-- **Part I slice bound, case (a), `κ' ≥ κ_* - 10⁻⁴`** (`eq:L-scaled-tip` at `b_t(κ', Δ') = b'`).
For every `D` there are `K₀ ≥ 1` and `C ≥ 0` such that for `K ≥ K₀` there is `a₀` with:
for `a ≥ a₀`, `x ∈ Ω_0^ℤ`, shifts `n` with `Δ' ≤ 5·10⁻⁵` and `t' ≥ (κ_* - 10⁻⁴) a`,
`partITerm Φ T_cut x n ≤ C a^{-D} M[Φ] e^{-2Y(x')}`, `T_cut = l4Tcut K a`
(`d = κ_* - κ' + Δ'² ≥ (11/12) δ_c`, `a d^{3/2} ≥ (K/2) log a`). -/
theorem l4PartISlice_a1 (E : SpinZEnclosures) :
    ∀ D : ℝ, ∃ K0 C : ℝ, 1 ≤ K0 ∧ 0 ≤ C ∧ ∀ K : ℝ, K0 ≤ K → ∃ a0 : ℝ, ∀ a : ℝ, a0 ≤ a →
      ∀ Φ : ℝ × ℝ → ℝ, SpinTestClass a Φ → ∀ x ∈ narOmega, ∀ n : ℕ × ℕ × ℕ,
        partIDelta a x n ≤ 5 / 100000 →
        (kappaStar - 1 / 10000) * a ≤
          (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) →
        partITerm Φ (l4Tcut K a) x n ≤
          (C * a ^ (-D) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
              √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) := by
  intro D
  obtain ⟨Cs, ε, c, m, hCs, hε, hc, hsc⟩ := spinZ_scaledTip_poly_full E
  set Dp : ℝ := max D 0 with hDp
  refine ⟨max 1 (2 * (6 + 2 * (m : ℝ) + Dp) / c), Cs * (12 / 11) ^ m, le_max_left _ _,
    by positivity, ?_⟩
  intro K hK
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
  have hKc : 2 * (6 + 2 * (m : ℝ) + Dp) / c ≤ K := le_trans (le_max_right _ _) hK
  refine ⟨216, ?_⟩
  intro a ha Φ hΦ x hx n hΔ hκ'
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  set Ye : ℝ := Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
    √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) with hYe
  have hYe0 : 0 < Ye := Real.exp_pos _
  have hRHS0 : 0 ≤ (Cs * (12 / 11) ^ m * a ^ (-D) * M) * Ye :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ha0.le _)) hM0) hYe0.le
  set tL : ℝ := x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ) with htL
  set tR : ℝ := x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ) with htR
  by_cases hlt : tL + tR < l4Tcut K a
  swap
  · have : partITerm Φ (l4Tcut K a) x n = 0 := by
      unfold partITerm; simp only [← htL, ← htR, hlt, ↓reduceIte]
    rw [this]; exact hRHS0
  have htL0 : 0 ≤ tL := by
    have := Nat.cast_nonneg (α := ℝ) n.1; have := Nat.cast_nonneg (α := ℝ) n.2.2
    linarith [hx.1]
  have htR0 : 0 ≤ tR := by
    have := Nat.cast_nonneg (α := ℝ) n.2.1; have := Nat.cast_nonneg (α := ℝ) n.2.2
    linarith [hx.2.1]
  -- scales
  obtain ⟨s, hs0, hs1, hs3, hδs⟩ := l4Delta_eq_sq (K := K) (a := a) (by linarith)
  set δc : ℝ := l4Delta K a with hδc
  have hδcpos : 0 < δc := by rw [hδs]; positivity
  have hlog1 : 1 ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le ha0]
    have := Real.exp_one_lt_d9
    linarith
  have hκle : l4Kappa K a ≤ kappaStar := by unfold l4Kappa; linarith
  have hε0 : 0 < l4Eps K a := by unfold l4Eps; positivity
  have hTcut : l4Tcut K a ≤ (l4Kappa K a - 5 / 2 * l4Eps K a) * a := le_of_eq rfl
  obtain ⟨j', b', habs, hjΔ, hΔ0, hΔκ, hΔ1, hb'0, hb'lt, hbt_pos, hbtx, hξ_ge, hξ_le_one, hY,
    hb'def⟩ := partI_geom (a := a) (by linarith) hε0 hκle hTcut hx n hlt
  -- the geometry of `κ'`
  set Δ : ℝ := partIDelta a x n with hΔdef
  have hΔeq : Δ = |tL - tR| / (2 * a) := rfl
  set δ : ℝ := kappaStar - (tL + tR) / a with hδdef
  have hlt' : tL + tR < (kappaStar - 11 / 12 * δc) * a := by
    have := l4Tcut_eq_kappa K a
    rw [← hδc] at this
    rw [← this]; exact hlt
  have hδgt : 11 / 12 * δc < δ := by
    rw [hδdef]
    have : (tL + tR) / a < kappaStar - 11 / 12 * δc := by rw [div_lt_iff₀ ha0]; exact hlt'
    linarith
  have hδle : δ ≤ 1 / 10000 := by
    rw [hδdef]
    have : kappaStar - 1 / 10000 ≤ (tL + tR) / a := by rw [le_div_iff₀ ha0]; exact hκ'
    linarith
  have hδ0 : 0 ≤ δ := by linarith
  have hΔ2 : Δ ≤ 1 / 20000 := by linarith
  have hd0 : 0 < δ + Δ ^ 2 := by have := sq_nonneg Δ; linarith
  -- the tip is at the evaluation point
  have hκ'eq : kappaStar - δ = (tL + tR) / a := by rw [hδdef]; ring
  have hb'eq : b' = btOf (kappaStar - δ) Δ := by
    rw [hb'def, hκ'eq]
    unfold btOf
    have h2 : (tL + tR) / a - 2 * Δ = 2 * min tL tR / a := by
      rw [hΔeq]
      have := tL_add_tR_sub_abs (tL := tL) (tR := tR)
      field_simp
      linarith
    rw [h2, max_eq_right (div_nonneg (mul_nonneg two_pos.le (le_min htL0 htR0)) ha0.le)]
    congr 1
    field_simp
    ring
  have hnorm : ‖(b' : ℂ) - ((btOf (kappaStar - δ) Δ : ℝ) : ℂ)‖ ≤ ε ^ 2 * (δ + Δ ^ 2) / 4 := by
    rw [hb'eq, sub_self, norm_zero]; positivity
  have hscaled := hsc (a := a) (N := 6) (μ := 1) (j := j') (Φ := Φ) (δ := δ) (Δ := Δ)
    (d := δ + Δ ^ 2) (by linarith) (by norm_num) (by norm_num) le_rfl (by norm_num; linarith) hΦ
    hjΔ.symm hδ0 hδle hΔ2 rfl hd0 hnorm
  -- from the tip row to `‖h8F‖`
  have hrow : ‖tipRow a Φ 6 1 j' Δ (b' : ℂ)‖ = ‖h8F a Φ 6 1 j' (b' : ℂ)‖ * Real.exp (12 * a * spinL Δ b') := by
    rw [norm_tipRow, spinLC_ofReal hΔ0 hb'0]
  have hYΔ : Real.exp (12 * a * spinL Δ b') = (Ye)⁻¹ := by
    rw [hY, hYe, ← Real.exp_neg, neg_neg]
  have hh8 : ‖h8F a Φ 6 1 j' (b' : ℂ)‖ = ‖tipRow a Φ 6 1 j' Δ (b' : ℂ)‖ * Ye := by
    rw [hrow, hYΔ]; field_simp
  have hpart : partITerm Φ (l4Tcut K a) x n = ‖h8F a Φ 6 1 j' (b' : ℂ)‖ := by
    unfold partITerm
    simp only [← htL, ← htR, hlt, ↓reduceIte]
    exact habs hΦ
  have hd0' : 11 / 12 * (K * s ^ 2) ≤ δ + Δ ^ 2 := by
    rw [hδs] at hδgt; have := sq_nonneg Δ; linarith only [hδgt, this]
  have hrowle : ‖tipRow a Φ 6 1 j' Δ (b' : ℂ)‖ ≤ Cs * (12 / 11) ^ m * a ^ (-D) * M := by
    have hq := a1_quant (m := m) (D := D) hCs ha hK1 hc hKc hs0 hs1 hs3 hd0'
    calc ‖tipRow a Φ 6 1 j' Δ (b' : ℂ)‖
        ≤ Cs * a ^ 6 * ((δ + Δ ^ 2) ^ m)⁻¹ * Real.exp (-(c * a * ((δ + Δ ^ 2) * √(δ + Δ ^ 2)))) * M :=
          hscaled
      _ ≤ Cs * (12 / 11) ^ m * a ^ (-D) * M := mul_le_mul_of_nonneg_right hq hM0
  rw [hpart, hh8]
  exact mul_le_mul_of_nonneg_right hrowle hYe0.le

/-! ### Section 3: case (a) -/

/-- **Part I against `dν_V`, case (a)** (`spinnotes:L4`; small spin `Δ' ≤ 5·10⁻⁵`).  For every `D`
there are `K₀ ≥ 1`, `C ≥ 0` such that for every `K ≥ K₀` there is `a₀` with: for `a ≥ a₀`,
`Φ ∈ SpinTestClass a`, `x ∈ Ω_0^ℤ` and every shift `n` with spin `Δ' = |j'|/(2a) ≤ 5·10⁻⁵`,
`partITerm Φ T_cut x n ≤ C a^{-D} M[Φ] e^{-2Y(x')}`, `T_cut = l4Tcut K a`, `2Y(x') = 12 a L_{Δ'}(b')`.
This is the `hslice` bound of `partISum_nuV_le_of_slice` restricted to `Δ' ≤ 5·10⁻⁵`
(`β = C a^{-D} M[Φ]`): `l4PartISlice_a1` for `κ' ≥ κ_* - 10⁻⁴` and `l4PartISlice_a2` otherwise. -/
theorem l4PartISlice_a (E : SpinZEnclosures) :
    ∀ D : ℝ, ∃ K0 C : ℝ, 1 ≤ K0 ∧ 0 ≤ C ∧ ∀ K : ℝ, K0 ≤ K → ∃ a0 : ℝ, ∀ a : ℝ, a0 ≤ a →
      ∀ Φ : ℝ × ℝ → ℝ, SpinTestClass a Φ → ∀ x ∈ narOmega, ∀ n : ℕ × ℕ × ℕ,
        partIDelta a x n ≤ 5 / 100000 →
        partITerm Φ (l4Tcut K a) x n ≤
          (C * a ^ (-D) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
              √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) := by
  intro D
  obtain ⟨K0, C1, hK0, hC1, h1⟩ := l4PartISlice_a1 E D
  obtain ⟨C2, c2, q2, hC2, hc2, h2⟩ := l4PartISlice_a2 E
  set nD : ℕ := ⌈max D 0⌉₊ with hnD
  refine ⟨K0, max C1 1, hK0, le_trans hC1 (le_max_left _ _), ?_⟩
  intro K hK
  obtain ⟨a1, ha1⟩ := h1 K hK
  have e2 := poly_exp_small (q2 + nD) hc2 C2 (ε := 1) one_pos
  obtain ⟨a2, ha2⟩ := eventually_atTop.1 (e2.and (eventually_ge_atTop (100 : ℝ)))
  refine ⟨max a1 a2, ?_⟩
  intro a ha Φ hΦ x hx n hΔ
  have ha1' : a1 ≤ a := le_trans (le_max_left _ _) ha
  have ha2' : a2 ≤ a := le_trans (le_max_right _ _) ha
  obtain ⟨hpe, ha100⟩ := ha2 a ha2'
  have ha0 : 0 < a := by linarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  set Ye : ℝ := Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
    √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) with hYe
  have hYe0 : 0 < Ye := Real.exp_pos _
  have hrp : 0 ≤ a ^ (-D) := Real.rpow_nonneg ha0.le _
  by_cases hκ : (kappaStar - 1 / 10000) * a ≤
      (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))
  · calc partITerm Φ (l4Tcut K a) x n ≤ (C1 * a ^ (-D) * M) * Ye := ha1 a ha1' Φ hΦ x hx n hΔ hκ
      _ ≤ (max C1 1 * a ^ (-D) * M) * Ye := by
          refine mul_le_mul_of_nonneg_right ?_ hYe0.le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hrp) hM0
  · rw [not_le] at hκ
    have hinv : (a ^ nD)⁻¹ ≤ a ^ (-D) := rpow_neg_ge_inv_pow (by linarith)
    have hX : C2 * a ^ q2 * Real.exp (-(c2 * a)) ≤ a ^ (-D) := by
      refine le_trans ?_ hinv
      rw [← one_div, le_div_iff₀ (by positivity)]
      have : C2 * a ^ q2 * Real.exp (-(c2 * a)) * a ^ nD =
          C2 * (a ^ (q2 + nD) * Real.exp (-(c2 * a))) := by rw [pow_add]; ring
      rw [this]; exact hpe
    calc partITerm Φ (l4Tcut K a) x n ≤ C2 * a ^ q2 * Real.exp (-(c2 * a)) * M * Ye :=
          h2 ha100 hΦ hx n hΔ hκ
      _ ≤ a ^ (-D) * M * Ye := by
          refine mul_le_mul_of_nonneg_right ?_ hYe0.le
          exact mul_le_mul_of_nonneg_right hX hM0
      _ ≤ (max C1 1 * a ^ (-D) * M) * Ye := by
          refine mul_le_mul_of_nonneg_right ?_ hYe0.le
          have : a ^ (-D) ≤ max C1 1 * a ^ (-D) :=
            le_mul_of_one_le_left hrp (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right this hM0

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartISlice_a2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartISlice_a2

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartISlice_a1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartISlice_a1

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartISlice_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartISlice_a

end FormalResearch.ModularBootstrap.Spin.SpinZ
