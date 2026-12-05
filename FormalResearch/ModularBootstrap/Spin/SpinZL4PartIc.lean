module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL4
public import FormalResearch.ModularBootstrap.Spin.SpinZL4PartISlice
public import FormalResearch.ModularBootstrap.Spin.SpinZK29
public import FormalResearch.ModularBootstrap.Spin.SpinZF3Mono

/-!
# SPIN-Z Part L (L7): Part I against `dν_V`, case (c) (large spin `Δ' ≥ 0.072`)

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.4 (`spinnotes:L4`),
Part I against `dν_V`, "(c) Large spin ($0.072 ≤ Δ' < κ/2$)": for `b_t ≥ r/8` the deficit quotient
`12(U_orig + L_{Δ'})/ξ'` is negative on a compact set (`eq:L29a`, `K.4a`(2), `isl:F3`(2)); for
`b_t < r/8`, `eq:L18a`.

**Route.**  The compactness argument is replaced by `tip_deficit_uniform` (`SpinZL4TipNeg`): the
uniform `O(ξ⁵)` tip expansion on `A ∈ [A₁, A₂]` and monotonicity of `U_orig + L_Δ` on `[0, b_t)`;
only `12 C₁^orig(b_t, Δ) ≤ -1/200` is needed at the tip (`szF12_far_le`, from `K.4a`(2)).  The slice
bound is then `partITerm_le_of_deficit` with `θ = c`, `S = {Δ' ≥ 0.072, b_t > r/4}`, and
`partITerm_le_of_corner` (`eq:L18a`) for `b_t ≤ r/4`.  `ξ' ≥ √ε₀` (`eq:L25`) and `ε₀ ≥ 1/a` give
`a θ min(√ε₀, ξ₀) ≥ θ √a`, which beats every polynomial prefactor; any `K ≥ 1` suffices.

**Proved** (guards `[propext, Classical.choice, Quot.sound]`; assumes `SpinZEnclosures`):
* `szF12_far_le`: `12 C₁^orig(b_t(κ, Δ), Δ) ≤ -1/200` for `κ ∈ [κ_* - 10⁻⁴, κ_*]`, `Δ ∈ [0.072, κ/2)`.
* `l4PartISlice_c`: the slice bound `partITerm ≤ a^{-D} M[Φ] e^{-2Y(x')}` for `Δ' ≥ 0.072`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: `K.4a`(2), uniform tip coefficient for `Δ ≥ 0.072` -/

lemma btOf_mono_kappa {κ₁ κ₂ Δ : ℝ} (h : κ₁ ≤ κ₂) : btOf κ₁ Δ ≤ btOf κ₂ Δ := by
  unfold btOf
  refine Real.sqrt_le_sqrt ?_
  have : max 0 (κ₁ - 2 * Δ) ≤ max 0 (κ₂ - 2 * Δ) := max_le_max le_rfl (by linarith)
  linarith

/-- **`K.4a`(2), uniform form**: `12 C₁^orig(b_t(κ, Δ), Δ) = f_κ(Δ) ≤ -1/200` for
`κ ∈ [κ_* - 10⁻⁴, κ_*]` and `Δ ∈ [0.072, κ/2)`.  For `b_t ≤ 0.08` the enclosure gives `< -0.3`; for
`b_t ≥ 0.08`, `f_κ` is antitone in `Δ` there, so `f_κ(Δ) ≤ f_κ(0.072) ≤ f_{κ_*}(0.072) < -0.005`
(`szC1` is increasing in `b_t`). -/
theorem szF12_far_le (E : SpinZEnclosures) {κ Δ : ℝ}
    (hκ : κ ∈ Icc (kappaStar - 1 / 10000) kappaStar) (hΔ : 72 / 1000 ≤ Δ) (hΔκ : Δ < κ / 2) :
    szF12 κ Δ ≤ -(5 / 1000) := by
  have hmain := E.k4a_far.1 κ hκ Δ hΔ hΔκ
  by_cases hb : btOf κ Δ ≤ 8 / 100
  · have := hmain.2.1 hb
    linarith
  · rw [not_le] at hb
    have hbt2 : (8 / 100 : ℝ) ^ 2 ≤ (κ - 2 * Δ) / 4 := by
      rw [btOf_eq_sqrt hΔκ] at hb
      have h0 : 0 ≤ (κ - 2 * Δ) / 4 := by linarith
      have := (Real.lt_sqrt (by norm_num)).1 hb
      linarith
    have hΔup : Δ ≤ (κ - 4 * (8 / 100) ^ 2) / 2 := by linarith
    have hanti := szF12_k4a_far_antitoneOn_Icc E hκ
    have h1 : szF12 κ Δ ≤ szF12 κ (72 / 1000) :=
      hanti ⟨le_rfl, by linarith⟩ ⟨hΔ, hΔup⟩ hΔ
    -- compare with `κ_*`
    have hκpos : 0 < κ := by linarith
    have hΔ72 : (72 / 1000 : ℝ) < κ / 2 := by linarith
    have hbt1 : 0 < btOf κ (72 / 1000) := btOf_pos hΔ72
    have hbt2 : btOf κ (72 / 1000) ≤ btOf kappaStar (72 / 1000) := btOf_mono_kappa hκ.2
    have h2 : szC1 (btOf κ (72 / 1000)) (72 / 1000) ≤ szC1 (btOf kappaStar (72 / 1000)) (72 / 1000) :=
      (szC1_strictMonoOn (by norm_num : (0 : ℝ) ≤ 72 / 1000)).monotoneOn hbt1
        (lt_of_lt_of_le hbt1 hbt2) hbt2
    have h3 : szF12 κ (72 / 1000) ≤ szF12 kappaStar (72 / 1000) := by
      unfold szF12; linarith
    have h4 := E.k4a_far.2
    linarith

/-! ### Section 2: asymptotic helpers -/

lemma poly_exp_sqrt_small (m : ℕ) {c : ℝ} (hc : 0 < c) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, C * (a ^ m * Real.exp (-(c * √a))) ≤ ε := by
  have h := poly_exp_small (2 * m) hc C hε
  have hs : Tendsto (fun a : ℝ => √a) atTop atTop := Real.tendsto_sqrt_atTop
  have h' := hs.eventually h
  filter_upwards [h', eventually_ge_atTop (0 : ℝ)] with a ha ha0
  have e : (√a) ^ (2 * m) = a ^ m := by
    rw [pow_mul, Real.sq_sqrt ha0]
  rw [e] at ha
  exact ha

/-- `a^{-D} ≥ (a^n)⁻¹` for `n = ⌈max D 0⌉` and `a ≥ 1`. -/
lemma rpow_neg_ge_inv_pow {D a : ℝ} (ha : 1 ≤ a) :
    ((a ^ (⌈max D 0⌉₊ : ℕ))⁻¹ : ℝ) ≤ a ^ (-D) := by
  have ha0 : 0 < a := by linarith
  have h1 : -((⌈max D 0⌉₊ : ℕ) : ℝ) ≤ -D := by
    have : D ≤ ((⌈max D 0⌉₊ : ℕ) : ℝ) := (le_max_left D 0).trans (Nat.le_ceil _)
    linarith
  have h2 := Real.rpow_le_rpow_of_exponent_le ha h1
  have e : a ^ (-((⌈max D 0⌉₊ : ℕ) : ℝ)) = (a ^ (⌈max D 0⌉₊ : ℕ))⁻¹ := by
    rw [Real.rpow_neg ha0.le, Real.rpow_natCast]
  rw [← e]; exact h2

set_option maxHeartbeats 1000000 in
/-- **Part I against `dν_V`, case (c)** (`spinnotes:L4`; large spin `Δ' ≥ 0.072`).  For every `D`
and every `K ≥ 1` (so `K₀ = 1`) there is `a₀` such that for `a ≥ a₀`, `Φ ∈ SpinTestClass a`,
`x ∈ Ω_0^ℤ` and every shift `n` whose spin is `Δ' = |j'|/(2a) ≥ 0.072`,
`partITerm Φ T_cut x n ≤ a^{-D} M[Φ] e^{-2Y(x')}`, `T_cut = l4Tcut K a`,
`2Y(x') = 12 a L_{Δ'}(b')`.  This is the `hslice` bound of `partISum_nuV_le_of_slice` restricted to
`Δ' ≥ 0.072` (with `β = a^{-D} M[Φ]`). -/
theorem l4PartISlice_c (E : SpinZEnclosures) :
    ∀ D : ℝ, ∃ K0 C : ℝ, 1 ≤ K0 ∧ 0 ≤ C ∧ ∀ K : ℝ, K0 ≤ K → ∃ a0 : ℝ, ∀ a : ℝ, a0 ≤ a →
      ∀ Φ : ℝ × ℝ → ℝ, SpinTestClass a Φ → ∀ x ∈ narOmega, ∀ n : ℕ × ℕ × ℕ,
        72 / 1000 ≤ partIDelta a x n →
        partITerm Φ (l4Tcut K a) x n ≤
          (C * a ^ (-D) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
              √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) := by
  intro D
  obtain ⟨r, c18, C18, p18, hr, hc18, hC18, hcorner⟩ := partITerm_le_of_corner
  obtain ⟨C0, P0, hC0, hP0, hdefl⟩ := partITerm_le_of_deficit
  set A₁ : ℝ := Real.sinh (π * (r / 4)) ^ 2 with hA₁
  have hA₁pos : 0 < A₁ := by
    have := Real.sinh_pos_iff.2 (by positivity : 0 < π * (r / 4))
    positivity
  obtain ⟨ξ₀, θ, hξ₀, hξ₀1, hθ, htip⟩ := tip_deficit_uniform (A₁ := A₁) (A₂ := max 1 A₁)
    (Δ₂ := 1) (γ := 1 / 200) hA₁pos (le_max_right _ _) zero_le_one (by norm_num)
  refine ⟨1, 1, le_rfl, zero_le_one, ?_⟩
  intro K hK
  set m0 : ℕ := ⌈P0⌉₊ with hm0
  set nD : ℕ := ⌈max D 0⌉₊ with hnD
  have e1 := poly_exp_sqrt_small (m0 + 3 + nD) hθ (C0 * 2 ^ (m0 + 1)) (ε := 1) one_pos
  have e2 := poly_exp_small (p18 + nD) hc18 C18 (ε := 1) one_pos
  have e3 : ∀ᶠ a : ℝ in atTop, l4Delta K a < 1 / 5000 :=
    (delta_tendsto (K := K)).eventually (gt_mem_nhds (by norm_num))
  have e4 : ∀ᶠ a : ℝ in atTop, ξ₀⁻¹ ^ 2 ≤ a := eventually_ge_atTop _
  obtain ⟨a0, ha0⟩ := eventually_atTop.1
    (e1.and (e2.and (e3.and (e4.and (eventually_ge_atTop (216 : ℝ))))))
  refine ⟨a0, ?_⟩
  intro a ha Φ hΦ x hx n hΔ
  obtain ⟨h1, h2, h3, h4, h216⟩ := ha0 a ha
  have ha1 : 1 ≤ a := by linarith
  have ha0' : 0 < a := by linarith
  set δ : ℝ := l4Delta K a with hδ
  have hδlow : 6 / a ≤ δ := delta_lower hK h216
  have hδpos : 0 < δ := lt_of_lt_of_le (by positivity) hδlow
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  set Ye : ℝ := Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
    √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) with hYe
  have hYe0 : 0 < Ye := Real.exp_pos _
  have hκ : l4Kappa K a ∈ Icc (kappaStar - 1 / 10000) kappaStar := by
    unfold l4Kappa; rw [← hδ]; constructor <;> linarith
  have hinv : (a ^ nD)⁻¹ ≤ a ^ (-D) := rpow_neg_ge_inv_pow ha1
  have hTc : l4Tcut K a ≤ (l4Kappa K a - 5 / 2 * (δ / 6)) * a := by
    unfold l4Tcut l4Eps; rw [← hδ]
  have hε0 : 0 < δ / 6 := by positivity
  by_cases hbt : btOf (l4Kappa K a) (partIDelta a x n) ≤ r / 4
  · -- corner: `eq:L18a`
    have hc := hcorner (a := a) (ε0 := δ / 6) (κ := l4Kappa K a) (Tcut := l4Tcut K a)
      (by linarith) hε0 hκ.2 hTc hΦ hx n hbt
    have hX : C18 * a ^ p18 * Real.exp (-c18 * a) ≤ a ^ (-D) := by
      refine le_trans ?_ hinv
      rw [← one_div, le_div_iff₀ (by positivity)]
      have : C18 * a ^ p18 * Real.exp (-c18 * a) * a ^ nD =
          C18 * (a ^ (p18 + nD) * Real.exp (-(c18 * a))) := by
        rw [pow_add, neg_mul]; ring
      rw [this]; exact h2
    calc partITerm Φ (l4Tcut K a) x n
        ≤ C18 * a ^ p18 * Real.exp (-c18 * a) * M * Ye := hc
      _ ≤ a ^ (-D) * M * Ye := by gcongr
      _ = (1 * a ^ (-D) * M) * Ye := by ring
  · -- deficit: `tip_deficit_uniform`
    rw [not_le] at hbt
    have hdef : ∀ {Δ b : ℝ}, Δ ∈ {Δ : ℝ | 72 / 1000 ≤ Δ ∧ r / 4 < btOf (l4Kappa K a) Δ} → 0 ≤ Δ →
        2 * Δ < l4Kappa K a → 0 ≤ b → b < btOf (l4Kappa K a) Δ →
        12 * (uOrig (btOf (l4Kappa K a) Δ) Δ (b : ℂ) + spinL Δ b) ≤
          -θ * min (xiChart (btOf (l4Kappa K a) Δ) b) ξ₀ := by
      intro Δ b hΔS hΔ0 hΔκ hb0 hb
      have hΔ' : Δ < l4Kappa K a / 2 := by linarith
      have hbtpos : 0 < btOf (l4Kappa K a) Δ := btOf_pos hΔ'
      have hbtx : btOf (l4Kappa K a) Δ ≤ xiStar := btOf_le_xiStar hκ.2 hΔ0
      have hsb : Real.sinh (π * btOf (l4Kappa K a) Δ) ≤ 1 := by
        rw [← sinh_pi_mul_xiStar]
        exact Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hbtx Real.pi_pos.le)
      have hs0 : 0 ≤ Real.sinh (π * btOf (l4Kappa K a) Δ) :=
        Real.sinh_nonneg_iff.mpr (by positivity)
      have hA1 : A₁ ≤ aOfBt (btOf (l4Kappa K a) Δ) := by
        have h0 : 0 ≤ Real.sinh (π * (r / 4)) :=
          Real.sinh_nonneg_iff.mpr (by positivity)
        have h1 : Real.sinh (π * (r / 4)) ≤ Real.sinh (π * btOf (l4Kappa K a) Δ) :=
          Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hΔS.2.le Real.pi_pos.le)
        exact pow_le_pow_left₀ h0 h1 2
      have hA2 : aOfBt (btOf (l4Kappa K a) Δ) ≤ max 1 A₁ := by
        refine le_trans ?_ (le_max_left _ _)
        unfold aOfBt
        nlinarith
      have hΔ1 : Δ ≤ 1 := by
        have := kappaStar_lt_one
        have := hκ.2
        linarith
      have hc1 : 12 * szC1 (btOf (l4Kappa K a) Δ) Δ ≤ -(1 / 200) := by
        have := szF12_far_le E hκ hΔS.1 hΔ'
        unfold szF12 at this
        linarith
      exact htip hbtpos hA1 hA2 hΔ0 hΔ1 hc1 hb0 hb
    have hbound := hdefl (a := a) (ε0 := δ / 6) (κ := l4Kappa K a) (Tcut := l4Tcut K a)
      (θ := θ) (ξ₀ := ξ₀)
      (S := {Δ : ℝ | 72 / 1000 ≤ Δ ∧ r / 4 < btOf (l4Kappa K a) Δ})
      (by linarith) hε0 hκ.2 hTc hθ.le hdef hΦ hx n ⟨hΔ, hbt⟩
    -- the arithmetic
    have hlog : Real.log (2 + a) ≤ 2 * a := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + a)
      linarith
    have hlog0 : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
    have hpow := pow_bound_eps (K := K) (a := a) (P := P0) hK h216 hP0
    have hpow0 : 0 ≤ (1 + (√(δ / 6))⁻¹) ^ P0 := Real.rpow_nonneg (by positivity) _
    -- `a θ min(√ε₀, ξ₀) ≥ θ √a`
    have hsa : 0 < √a := Real.sqrt_pos.2 ha0'
    have hsa2 : √a * √a = a := Real.mul_self_sqrt ha0'.le
    have hmin : (√a)⁻¹ ≤ min (√(δ / 6)) ξ₀ := by
      refine le_min ?_ ?_
      · refine Real.le_sqrt_of_sq_le ?_
        rw [inv_pow, Real.sq_sqrt ha0'.le]
        calc a⁻¹ = (6 / a) / 6 := by field_simp
          _ ≤ δ / 6 := by gcongr
      · rw [inv_le_comm₀ hsa hξ₀]
        refine Real.le_sqrt_of_sq_le ?_
        have : ξ₀⁻¹ ^ 2 ≤ a := h4
        exact this
    have hexp : Real.exp (-(a * θ * min (√(δ / 6)) ξ₀)) ≤ Real.exp (-(θ * √a)) := by
      apply Real.exp_le_exp.2
      have hsa_eq : a * (√a)⁻¹ = √a := by
        calc a * (√a)⁻¹ = (√a * √a) * (√a)⁻¹ := by rw [hsa2]
          _ = √a := by field_simp
      have h6 : √a ≤ a * min (√(δ / 6)) ξ₀ := by
        have := mul_le_mul_of_nonneg_left hmin ha0'.le
        rwa [hsa_eq] at this
      have h5 : θ * √a ≤ a * θ * min (√(δ / 6)) ξ₀ := by
        calc θ * √a ≤ θ * (a * min (√(δ / 6)) ξ₀) := mul_le_mul_of_nonneg_left h6 hθ.le
          _ = a * θ * min (√(δ / 6)) ξ₀ := by ring
      linarith
    have hE0 := (Real.exp_pos (-(a * θ * min (√(δ / 6)) ξ₀))).le
    have hA : C0 * (1 + (√(δ / 6))⁻¹) ^ P0 ≤ C0 * (2 * a) ^ m0 :=
      mul_le_mul_of_nonneg_left hpow hC0.le
    have hB : a ^ 2 * Real.log (2 + a) * M ≤ a ^ 2 * (2 * a) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) hM0
    have hAB : C0 * (1 + (√(δ / 6))⁻¹) ^ P0 * (a ^ 2 * Real.log (2 + a) * M) ≤
        C0 * (2 * a) ^ m0 * (a ^ 2 * (2 * a) * M) :=
      mul_le_mul hA hB (by positivity) (by positivity)
    have hfac : C0 * (1 + (√(δ / 6))⁻¹) ^ P0 * (a ^ 2 * Real.log (2 + a) * M) *
        Real.exp (-(a * θ * min (√(δ / 6)) ξ₀)) ≤ a ^ (-D) * M := by
      calc C0 * (1 + (√(δ / 6))⁻¹) ^ P0 * (a ^ 2 * Real.log (2 + a) * M) *
            Real.exp (-(a * θ * min (√(δ / 6)) ξ₀))
          ≤ C0 * (2 * a) ^ m0 * (a ^ 2 * (2 * a) * M) * Real.exp (-(θ * √a)) :=
            mul_le_mul hAB hexp hE0 (by positivity)
        _ = ((C0 * 2 ^ (m0 + 1)) * (a ^ (m0 + 3 + nD) * Real.exp (-(θ * √a)))) *
              (M / a ^ nD) := by
            rw [mul_pow]
            field_simp
            ring
        _ ≤ 1 * (M / a ^ nD) := by
            have : 0 ≤ M / a ^ nD := by positivity
            exact mul_le_mul_of_nonneg_right h1 this
        _ = (a ^ nD)⁻¹ * M := by ring
        _ ≤ a ^ (-D) * M := mul_le_mul_of_nonneg_right hinv hM0
    calc partITerm Φ (l4Tcut K a) x n
        ≤ C0 * (1 + (√(δ / 6))⁻¹) ^ P0 * (a ^ 2 * Real.log (2 + a) * M) *
          Real.exp (-(a * θ * min (√(δ / 6)) ξ₀)) * Ye := hbound
      _ ≤ (a ^ (-D) * M) * Ye := mul_le_mul_of_nonneg_right hfac hYe0.le
      _ = (1 * a ^ (-D) * M) * Ye := by ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szF12_far_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.szF12_far_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartISlice_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartISlice_c

end FormalResearch.ModularBootstrap.Spin.SpinZ
