module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL4Beff
public import FormalResearch.ModularBootstrap.Spin.SpinZL4TipNeg
public import FormalResearch.ModularBootstrap.Spin.SpinZEqL18a

/-!
# SPIN-Z Part L (L7): the Part I slice bound from a deficit bound at the shifted point

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.4 (`spinnotes:L4`),
"Part I against `dν_V`": for a Part I term `|H^{(8,6,1)}_{Φ,|j'|}(b')|` the slice bound needed by
`partISum_nuV_le_of_slice` is `|H(b')| e^{12 a L_{Δ'}(b')} ≤ β`.  Cases (a) (second half) and (c)
obtain `β` from a negative bound on the exponent
`12 (U_orig^{(b_t)} + L_{Δ'})(b')` at the evaluation point.

**Proved, unconditional** (guards `[propext, Classical.choice, Quot.sound]`):
* `slitHarmonicExt_eq_twelve_uOrig`: on the real chart, `slitHarmonicExt (A, Δ, 0, 0) (ξ) =
  12 U_orig^{(b_t)}(b')` for `ξ = ζ_{b_t}(b')`.
* `twelve_mul_spinL_eq`: `12 a L_{Δ'}(b') = 2π(√(2a t_L') + √(2a t_R'))` (`= 2Y(x')`).
* `partITerm_le_of_deficit`: if `12(U_orig + L_Δ)(b') ≤ -θ min(ξ, ξ₀)` for the shifted points
  of the spin class `S` (slit tip at `κ ≤ κ_*`, `T_cut ≤ (κ - 5ε₀/2) a`), then
  `partITerm ≤ C (1 + ε₀^{-1/2})^P a² log(2+a) M[Φ] e^{-aθ min(√ε₀, ξ₀)} e^{-2Y(x')}` (`eq:L25`,
  `plainRow_bound_all`).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- The spin `Δ' = |j'|/(2a) = |t_L' - t_R'|/(2a)` of the shifted point `x' = x + (6p + r, 6q + r)`
of Part I. -/
noncomputable def partIDelta (a : ℝ) (x : ℝ × ℝ) (n : ℕ × ℕ × ℕ) : ℝ :=
  |(x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) - (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))| / (2 * a)

/-- A Part I term with a smaller cut `T₂` bounds the one with a larger cut `T₁` at the points with
`t' < T₂` (both are `|H|` or `0`). -/
lemma partITerm_le_of_lt {Φ : ℝ × ℝ → ℝ} {T₁ T₂ : ℝ} {x : ℝ × ℝ} {n : ℕ × ℕ × ℕ}
    (h : (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) < T₂) :
    partITerm Φ T₁ x n ≤ partITerm Φ T₂ x n := by
  unfold partITerm
  simp only [h, ↓reduceIte]
  split_ifs <;> simp

/-- On the real chart, the harmonic extension of the zero-edge-data slit potential is
`12 U_orig^{(b_t)}(b')`. -/
lemma slitHarmonicExt_eq_twelve_uOrig {bt Δ b : ℝ} (hΔ : 0 ≤ Δ) (hb0 : 0 ≤ b) (hb : b < bt) :
    slitHarmonicExt (aOfBt bt) Δ (fun _ => 0) (fun _ => 0) ((xiChart bt b : ℝ) : ℂ) =
      12 * uOrig bt Δ (b : ℂ) := by
  have hre : 0 < ((xiChart bt b : ℝ) : ℂ).re := by simpa using xiChart_pos hb0 hb
  rw [← twelve_mul_uOrigHolo_re_eq_slitHarmonicExt hΔ hre]
  unfold uOrig uOrigB
  rw [zetaB_ofReal_eq_xiChart hb0 hb.le]

/-- `12 a L_{Δ'}(b') = 2π(√(2a t_L) + √(2a t_R))` for `Δ' = |t_L - t_R|/(2a)`,
`b' = √(min(t_L, t_R)/(2a))`. -/
lemma twelve_mul_spinL_eq {a tL tR : ℝ} (ha : 0 < a) (htL : 0 ≤ tL) (htR : 0 ≤ tR) :
    12 * a * spinL (|tL - tR| / (2 * a)) (√(min tL tR / (2 * a))) =
      2 * (π * (√(2 * a * tL) + √(2 * a * tR))) := by
  have h2a : 0 < 2 * a := by positivity
  have hs : 0 < √(2 * a) := Real.sqrt_pos.2 h2a
  have hss : √(2 * a) * √(2 * a) = 2 * a := Real.mul_self_sqrt h2a.le
  have hmin0 : 0 ≤ min tL tR := le_min htL htR
  have hΔ0 : 0 ≤ |tL - tR| / (2 * a) := by positivity
  have hb0 : 0 ≤ √(min tL tR / (2 * a)) := Real.sqrt_nonneg _
  unfold spinL
  rw [abs_of_nonneg hb0, Real.sq_sqrt (div_nonneg hmin0 h2a.le)]
  have hmaxmin : min tL tR / (2 * a) + |tL - tR| / (2 * a) = max tL tR / (2 * a) := by
    rcases le_total tL tR with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_left h, max_eq_right h]; ring
    · rw [abs_of_nonneg (by linarith), min_eq_right h, max_eq_left h]; ring
  rw [hmaxmin, Real.sqrt_div (le_max_of_le_left htL) (2 * a), Real.sqrt_div hmin0 (2 * a)]
  have hsym : √(2 * a * tL) + √(2 * a * tR) = √(2 * a) * (√(max tL tR) + √(min tL tR)) := by
    rw [Real.sqrt_mul h2a.le, Real.sqrt_mul h2a.le]
    rcases le_total tL tR with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]; ring
  rw [hsym]
  have h12 : 12 * a = 6 * (√(2 * a) * √(2 * a)) := by rw [hss]; ring
  rw [h12]
  field_simp
  ring

set_option maxHeartbeats 800000 in
/-- **Part I geometry** (`spinnotes:L4`, "Part I geometry", `eq:L25`).  Let `κ ≤ κ_*`, `ε₀ > 0`,
`T_cut ≤ (κ - 5ε₀/2) a`, `x ∈ Ω_0^ℤ` and `n = (p, q, r)` with `t' < T_cut` (`t' = t_L' + t_R'`).
With `j' = |t_L' - t_R'|` (`natAbs ⌊t_L' - t_R'⌋`), `Δ' = j'/(2a)`, `b' = √(min(t_L', t_R')/(2a))` and the slit
tip `b_t = b_t(κ, Δ')`: `2Δ' < κ`, `0 ≤ b' < b_t ≤ ξ_*`, `ξ' = ζ_{b_t}(b') ∈ [√ε₀, 1]`,
`12 a L_{Δ'}(b') = 2Y(x')`, and `|H^{(8,6,1)}| = ‖h8F a Φ 6 1 j' b'‖` for every test `Φ`. -/
theorem partI_geom {a ε0 κ Tcut : ℝ} (ha : 100 ≤ a) (hε : 0 < ε0) (hκ : κ ≤ kappaStar)
    (hTcut : Tcut ≤ (κ - 5 / 2 * ε0) * a) {x : ℝ × ℝ} (hx : x ∈ narOmega) (n : ℕ × ℕ × ℕ)
    (hlt : (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) < Tcut) :
    ∃ (j' : ℕ) (b' : ℝ),
      (∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
        |h8ShiftOp 6 1 (spinEvalT Φ) (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))
          (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))| = ‖h8F a Φ 6 1 j' (b' : ℂ)‖) ∧
      (j' : ℝ) / (2 * a) = partIDelta a x n ∧ 0 ≤ partIDelta a x n ∧
      2 * partIDelta a x n < κ ∧ (j' : ℝ) / (2 * a) ≤ 1 ∧
      0 ≤ b' ∧ b' < btOf κ (partIDelta a x n) ∧ 0 < btOf κ (partIDelta a x n) ∧
      btOf κ (partIDelta a x n) ≤ xiStar ∧
      √ε0 ≤ xiChart (btOf κ (partIDelta a x n)) b' ∧
      xiChart (btOf κ (partIDelta a x n)) b' ≤ 1 ∧
      12 * a * spinL (partIDelta a x n) b' =
        2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
          √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))) ∧
      b' = √(min (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) / (2 * a)) := by
  have ha0 : 0 < a := by linarith
  set tL : ℝ := x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ) with htL
  set tR : ℝ := x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ) with htR
  set j' : ℕ := (Int.floor (tL - tR)).natAbs with hj'
  have hjcast : (j' : ℝ) = |tL - tR| := natAbs_floor_shift_cast hx n
  have htL0 : 0 ≤ tL := by
    have := Nat.cast_nonneg (α := ℝ) n.1; have := Nat.cast_nonneg (α := ℝ) n.2.2
    linarith [hx.1]
  have htR0 : 0 ≤ tR := by
    have := Nat.cast_nonneg (α := ℝ) n.2.1; have := Nat.cast_nonneg (α := ℝ) n.2.2
    linarith [hx.2.1]
  have hmin0 : 0 ≤ min tL tR := le_min htL0 htR0
  have hsum : tL + tR = max tL tR + min tL tR := by linarith [min_add_max tL tR]
  have habs : |tL - tR| = max tL tR - min tL tR := by
    rcases le_total tL tR with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right h, min_eq_left h]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left h, min_eq_right h]
  set Δ : ℝ := (j' : ℝ) / (2 * a) with hΔ
  have hΔp : partIDelta a x n = Δ := by rw [hΔ, hjcast]; rfl
  set b' : ℝ := √(min tL tR / (2 * a)) with hb'
  have hb'sq : b' ^ 2 = min tL tR / (2 * a) := Real.sq_sqrt (div_nonneg hmin0 (by positivity))
  have hb'0 : 0 ≤ b' := Real.sqrt_nonneg _
  have hΔ0 : 0 ≤ Δ := by positivity
  have h2Δ : 2 * Δ = (max tL tR - min tL tR) / a := by
    rw [hΔ, hjcast, habs]; field_simp
  have hmaxmin : max tL tR - min tL tR ≤ tL + tR := by linarith
  have hεa : 0 < ε0 * a := mul_pos hε ha0
  have hTcut' : Tcut ≤ κ * a - 5 / 2 * (ε0 * a) := by
    have e : (κ - 5 / 2 * ε0) * a = κ * a - 5 / 2 * (ε0 * a) := by ring
    linarith
  have hΔκ : 2 * Δ < κ := by
    rw [h2Δ, div_lt_iff₀ ha0]
    linarith
  have hκ12 : κ ≤ 1 / 2 := by
    have h1 : xiStar ^ 2 < (3 / 10) ^ 2 :=
      pow_lt_pow_left₀ xiStar_lt_three_tenths xiStar_pos.le (by norm_num)
    have h2 : kappaStar = 4 * xiStar ^ 2 := rfl
    linarith
  have hΔ1 : Δ ≤ 1 := by linarith
  set bt : ℝ := btOf κ Δ with hbt
  have hbt_sq : bt ^ 2 = (κ - 2 * Δ) / 4 := by
    rw [hbt]; unfold btOf
    rw [max_eq_right (by linarith), Real.sq_sqrt (by linarith)]
  have hbt_pos : 0 < bt := by
    rw [hbt]; unfold btOf
    exact Real.sqrt_pos.2 (by rw [max_eq_right (by linarith)]; linarith)
  have hgap_eq : bt ^ 2 - b' ^ 2 = (κ * a - (tL + tR)) / (4 * a) := by
    rw [hbt_sq, hb'sq, h2Δ]; field_simp; linarith
  have hgap : 5 / 8 * ε0 ≤ bt ^ 2 - b' ^ 2 := by
    rw [hgap_eq, le_div_iff₀ (by positivity)]
    have e : 5 / 8 * ε0 * (4 * a) = 5 / 2 * (ε0 * a) := by ring
    linarith
  have hgap_pos : 0 < bt ^ 2 - b' ^ 2 := by
    have : 0 < 5 / 8 * ε0 := by positivity
    linarith
  have hb'lt : b' < bt :=
    (pow_lt_pow_iff_left₀ hb'0 hbt_pos.le (two_ne_zero (α := ℕ))).1 (by linarith)
  have hbtx : bt ≤ xiStar := by
    have : bt ^ 2 ≤ xiStar ^ 2 := by
      rw [hbt_sq]
      have h2 : kappaStar = 4 * xiStar ^ 2 := rfl
      linarith
    exact (pow_le_pow_iff_left₀ hbt_pos.le xiStar_pos.le (by norm_num)).1 this
  have hb'x : b' ≤ xiStar := (hb'lt.trans_le hbtx).le
  have hξlow : π * √5 / 4 * √ε0 ≤ xiChart bt b' := eqL25_xi_lower hbt_pos.le hb'0 hb'x hε.le hgap
  have hπ5 : 1 ≤ π * √5 / 4 := by
    have h5 : (2 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
    have : 6 ≤ π * √5 := by nlinarith [Real.pi_gt_three]
    linarith
  have hsqε : 0 < √ε0 := Real.sqrt_pos.2 hε
  have hξ_ge : √ε0 ≤ xiChart bt b' :=
    calc √ε0 = 1 * √ε0 := (one_mul _).symm
      _ ≤ π * √5 / 4 * √ε0 := mul_le_mul_of_nonneg_right hπ5 hsqε.le
      _ ≤ xiChart bt b' := hξlow
  have hξ_le_one : xiChart bt b' ≤ 1 := by
    have hsb : Real.sinh (π * bt) ≤ 1 := by
      rw [← sinh_pi_mul_xiStar]
      exact Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hbtx Real.pi_pos.le)
    have hc1 : 1 ≤ Real.cosh (π * b') := Real.one_le_cosh _
    have hs0 : 0 ≤ Real.sinh (π * bt) := Real.sinh_nonneg_iff.mpr (by positivity)
    unfold xiChart
    calc √(Real.sinh (π * bt) ^ 2 - Real.sinh (π * b') ^ 2) / Real.cosh (π * b')
        ≤ √(Real.sinh (π * bt) ^ 2 - Real.sinh (π * b') ^ 2) :=
          div_le_self (Real.sqrt_nonneg _) hc1
      _ ≤ √(Real.sinh (π * bt) ^ 2) := Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
      _ = Real.sinh (π * bt) := Real.sqrt_sq hs0
      _ ≤ 1 := hsb
  have hY : 12 * a * spinL Δ b' = 2 * (π * (√(2 * a * tL) + √(2 * a * tR))) := by
    have hΔ' : Δ = |tL - tR| / (2 * a) := by rw [hΔ, hjcast]
    rw [hΔ']; exact twelve_mul_spinL_eq ha0 htL0 htR0
  rw [hΔp]
  refine ⟨j', b', fun {Φ} hΦ => abs_h8ShiftOp_eq_norm_h8F ha0 hΦ hx n, ?_, hΔ0, hΔκ, ?_, hb'0,
    hb'lt, hbt_pos, hbtx, hξ_ge, hξ_le_one, hY, rfl⟩
  · exact hΔ.symm
  · exact hΔ1
/-- **The Part I slice bound from a deficit bound** (`spinnotes:L4`, Part I against `dν_V`,
`isl:eq-F29a` with `eq:L25`).  Let `κ ≤ κ_*`, `ε₀ > 0`, `T_cut ≤ (κ - 5ε₀/2) a`, `θ ≥ 0`,
`ξ₀ > 0` and a set `S` of spins.  Suppose that for every `Δ ∈ S`, `Δ ≥ 0`, `2Δ < κ` and every
`0 ≤ b' < b_t = b_t(κ, Δ)`,
`12 (U_orig^{(b_t)}(b') + L_Δ(b')) ≤ -θ min(ζ_{b_t}(b'), ξ₀)`.
Then for every `x ∈ Ω_0^ℤ`, every shift `n = (p, q, r)` whose spin `Δ' = |j'|/(2a)` lies in `S`,
`|H^{(8,6,1)}_{Φ,|j'|}(b')| ≤ C (1 + ε₀^{-1/2})^P a² log(2+a) M[Φ] e^{-aθ min(√ε₀, ξ₀)} e^{-2Y(x')}`
(or the term is `0`), `2Y(x') = 2π(√(2a t_L') + √(2a t_R')) = 12 a L_{Δ'}(b')`. -/
theorem partITerm_le_of_deficit : ∃ C P : ℝ, 0 < C ∧ 0 ≤ P ∧
    ∀ {a ε0 κ Tcut θ ξ₀ : ℝ} {S : Set ℝ}, 100 ≤ a → 0 < ε0 → κ ≤ kappaStar →
    Tcut ≤ (κ - 5 / 2 * ε0) * a → 0 ≤ θ →
    (∀ {Δ b : ℝ}, Δ ∈ S → 0 ≤ Δ → 2 * Δ < κ → 0 ≤ b → b < btOf κ Δ →
      12 * (uOrig (btOf κ Δ) Δ (b : ℂ) + spinL Δ b) ≤ -θ * min (xiChart (btOf κ Δ) b) ξ₀) →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {x : ℝ × ℝ}, x ∈ narOmega → ∀ n : ℕ × ℕ × ℕ,
      partIDelta a x n ∈ S →
      partITerm Φ Tcut x n ≤
        C * (1 + (√ε0)⁻¹) ^ P *
          (a ^ 2 * Real.log (2 + a) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
          Real.exp (-(a * θ * min (√ε0) ξ₀)) *
          Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
            √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) := by
  obtain ⟨CF, PF, hCF, hPF, hF⟩ := plainRow_bound_all (B0 := xiStar) (Z := 1)
    xiStar_pos.le one_pos
  refine ⟨CF * 36, PF, by positivity, hPF, ?_⟩
  intro a ε0 κ Tcut θ ξ₀ S ha hε hκ hTcut hθ hdef Φ hΦ x hx n hS
  have ha0 : 0 < a := by linarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one ha
  have hsqε : 0 < √ε0 := Real.sqrt_pos.2 hε
  have hLpos : 0 ≤ Real.log (2 + a) := by linarith
  have hpowpos : 0 ≤ (1 + (√ε0)⁻¹) ^ PF := Real.rpow_nonneg (by positivity) _
  have hRHS_nn : 0 ≤ CF * 36 * (1 + (√ε0)⁻¹) ^ PF *
      (a ^ 2 * Real.log (2 + a) * M) * Real.exp (-(a * θ * min (√ε0) ξ₀)) := by positivity
  unfold partITerm
  split_ifs with hlt
  swap
  · exact mul_nonneg hRHS_nn (Real.exp_pos _).le
  obtain ⟨j', b', habs, hjΔ, hΔ0, hΔκ, hΔ1, hb'0, hb'lt, hbt_pos, hbtx, hξ_ge, hξ_le_one, hY, -⟩ :=
    partI_geom ha hε hκ hTcut hx n hlt
  rw [habs hΦ]
  set Δ : ℝ := partIDelta a x n with hΔdef
  set bt : ℝ := btOf κ Δ with hbt
  set ξ : ℝ := xiChart bt b' with hξ
  have hξpos : 0 < ξ := lt_of_lt_of_le hsqε hξ_ge
  have hstrip : (b' : ℂ) ∈ slitStrip bt := by
    refine ⟨by simp, ?_⟩
    rintro ⟨-, h⟩
    simp only [Complex.ofReal_re] at h
    rw [abs_of_nonneg hb'0] at h
    linarith
  have hζ : zetaB (aOfBt bt) (b' : ℂ) = (ξ : ℂ) := zetaB_ofReal_eq_xiChart hb'0 hb'lt.le
  have hζnorm : ‖zetaB (aOfBt bt) (b' : ℂ)‖ ≤ 1 := by
    rw [hζ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξpos]
    exact hξ_le_one
  have hN6 : (6 : ℕ) ∣ 6 := dvd_refl _
  have hNμ : ((6 : ℕ) + (1 : ℕ) : ℝ) ≤ a := by norm_num; linarith
  have hmain := hF (a := a) (N := 6) (μ := 1) (j := j') (Φ := Φ) ha hN6 (by norm_num) le_rfl hNμ
    hΔ1 hΦ hbt_pos hbtx hstrip hζnorm
  rw [hζ, Complex.ofReal_re, hjΔ, slitHarmonicExt_eq_twelve_uOrig hΔ0 hb'0 hb'lt] at hmain
  have hdef' := hdef hS hΔ0 hΔκ hb'0 hb'lt
  have hexp : Real.exp (a * (12 * uOrig bt Δ (b' : ℂ))) ≤
      Real.exp (-(a * θ * min (√ε0) ξ₀)) *
        Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
          √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hmin : θ * min (√ε0) ξ₀ ≤ θ * min ξ ξ₀ :=
      mul_le_mul_of_nonneg_left (min_le_min hξ_ge le_rfl) hθ
    have h3 := mul_le_mul_of_nonneg_left hdef' ha0.le
    nlinarith [h3, hmin, ha0, hY]
  have hpow : (1 + ξ⁻¹) ^ PF ≤ (1 + (√ε0)⁻¹) ^ PF := by
    apply Real.rpow_le_rpow (by positivity) _ hPF
    have : ξ⁻¹ ≤ (√ε0)⁻¹ := inv_anti₀ hsqε hξ_ge
    linarith only [this]
  calc ‖h8F a Φ 6 1 j' (b' : ℂ)‖
      ≤ CF * (1 + ξ⁻¹) ^ PF * (((6 : ℕ) : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
          Real.exp (a * (12 * uOrig bt Δ (b' : ℂ))) := hmain
    _ ≤ CF * (1 + (√ε0)⁻¹) ^ PF * (((6 : ℕ) : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
          Real.exp (a * (12 * uOrig bt Δ (b' : ℂ))) := by
        push_cast
        gcongr
    _ = (CF * 36 * (1 + (√ε0)⁻¹) ^ PF * (a ^ 2 * Real.log (2 + a) * M)) *
          Real.exp (a * (12 * uOrig bt Δ (b' : ℂ))) := by push_cast; ring
    _ ≤ (CF * 36 * (1 + (√ε0)⁻¹) ^ PF * (a ^ 2 * Real.log (2 + a) * M)) *
          (Real.exp (-(a * θ * min (√ε0) ξ₀)) *
            Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
              √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)))))))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

/-- **The Part I slice bound near the corner `b_t ≤ r/4`** (`spinnotes:L4`, case (c) for
`b_t < r/8`: `eq:L18a`).  There are `r, c, C > 0`, `p ∈ ℕ` such that for `κ ≤ κ_*`, `ε₀ > 0`,
`T_cut ≤ (κ - 5ε₀/2) a`, every `x ∈ Ω_0^ℤ` and shift `n` with `b_t(κ, Δ') ≤ r/4`,
`|H^{(8,6,1)}_{Φ,|j'|}(b')| ≤ C a^p e^{-ca} M[Φ] e^{-2Y(x')}` (or the term is `0`). -/
theorem partITerm_le_of_corner : ∃ r c C : ℝ, ∃ p : ℕ, 0 < r ∧ 0 < c ∧ 0 < C ∧
    ∀ {a ε0 κ Tcut : ℝ}, 100 ≤ a → 0 < ε0 → κ ≤ kappaStar → Tcut ≤ (κ - 5 / 2 * ε0) * a →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {x : ℝ × ℝ}, x ∈ narOmega → ∀ n : ℕ × ℕ × ℕ,
      btOf κ (partIDelta a x n) ≤ r / 4 →
      partITerm Φ Tcut x n ≤
        C * a ^ p * Real.exp (-c * a) * (∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a)) *
          Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
            √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) := by
  obtain ⟨r, c, C, p, hr, hc, hC, hL⟩ := spinZ_eqL18a 1 zero_le_one
  refine ⟨r, c, C, p, hr, hc, hC, ?_⟩
  intro a ε0 κ Tcut ha hε hκ hTcut Φ hΦ x hx n hbtr
  have ha0 : 0 < a := by linarith
  set M : ℝ := ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  unfold partITerm
  split_ifs with hlt
  swap
  · positivity
  obtain ⟨j', b', habs, hjΔ, hΔ0, hΔκ, hΔ1, hb'0, hb'lt, hbt_pos, hbtx, hξ_ge, hξ_le_one, hY, -⟩ :=
    partI_geom ha hε hκ hTcut hx n hlt
  rw [habs hΦ]
  have hb'r : b' ≤ r / 4 := (hb'lt.trans_le hbtr).le
  have hNμ : ((6 : ℕ) + (1 : ℕ) : ℝ) ≤ a := by norm_num; linarith
  have h1 := hL (a := a) ha (N := 6) (M := 1) (j := j') (by norm_num) (by norm_num) le_rfl hNμ hΔ1
    hΦ hb'0 hb'r
  rw [hjΔ] at h1
  have hexp : Real.exp (12 * a * spinL (partIDelta a x n) b') =
      Real.exp (2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
        √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)))))) := by rw [hY]
  rw [hexp] at h1
  have hep := Real.exp_pos (2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
        √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))
  have hneg : Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
        √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) =
      (Real.exp (2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
        √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) ⁻¹ := Real.exp_neg _
  rw [hneg]
  rw [← div_eq_mul_inv, le_div_iff₀ hep]
  simpa [mul_assoc, mul_comm, mul_left_comm] using h1

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.partI_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.partI_geom

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.partITerm_le_of_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.partITerm_le_of_deficit

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.partITerm_le_of_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.partITerm_le_of_corner

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.twelve_mul_spinL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.twelve_mul_spinL_eq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.slitHarmonicExt_eq_twelve_uOrig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.slitHarmonicExt_eq_twelve_uOrig

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.partITerm_le_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.partITerm_le_of_lt

end FormalResearch.ModularBootstrap.Spin.SpinZ
