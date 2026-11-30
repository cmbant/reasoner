module

public import FormalResearch.ModularBootstrap.Integrality.AtomBounds
public import FormalResearch.ModularBootstrap.Integrality.IntMainAnalysis

/-!
# Shell floors and first-shell estimate for the integrality gap (`int:main`, Theorem INT-3)

`CFT/modular_bootstrap/paper/integrality.tex`, Theorem INT-3 (`int:main`), proof.  The theorem
applies `int:atom` (Theorem INT-1) at gap `T = T_V - η` with the quadratic density floor
`W(M) = 640 (M+1)²` (`int:cheb`).  This file proves the two quantitative inputs, with no measures:

* `shell_floor`: if the first-shell inequality
  `5120 (K+3)² S(T)² ≤ δ c_v ρ(T) log(aT)²` holds (`S(T) = a + T + 2 + log(1/δ) + w`), then the
  density floor `640 (M_k+1)² ≤ (δ/8) ρ(s)` of `int:atom` holds for every shell `k ≥ 1` and every
  `s ≥ B_{k-1}`, for the moment orders `M_k = ⌈K H_k / log P_k⌉ + 1`.  The paper compares
  logarithmic derivatives of the Cardy envelope and of `M(t) = C_K S(t)/log S(t)`; here the
  elementary monotonicity `ρ_core(s)/s²` nondecreasing (`rhoLowerCore_sq_mono`, from
  `exp (y - x) ≥ (y/x)^{9/2}`) replaces the derivative.
* `first_shell_arith`: with `η = C c̃^{17/6} (log c̃)^{-2} exp(-L(ξ_*) c̃ - Γ_* c̃^{1/3})` and the
  reserve `δ = κ c̃^{-1/3} η`, the first-shell inequality holds for `C` and `c̃` large, from the
  `O(1)` law `T_V = T_* + O(1)` (an input hypothesis `hTv`), the Cardy exponent expansion
  `four_pi_sqrt_ge` and `log(1/δ) ≤ L c̃ + Γ_* c̃^{1/3}`.

All statements are **proved**.
-/

@[expose] public section

open Real Filter Topology

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap

/-- `ρ_core(s)/s²` is nondecreasing for `s ≥ T` once `4π√(aT) ≥ 9/2`. -/
lemma rhoLowerCore_sq_mono {w : ℕ} {a T s : ℝ} (ha : 0 < a) (hT : 0 < T) (hs : T ≤ s)
    (hx : 9 / 2 ≤ 4 * π * Real.sqrt (a * T)) :
    rhoLowerCore w a T * s ^ 2 ≤ rhoLowerCore w a s * T ^ 2 := by
  have hs0 : 0 < s := hT.trans_le hs
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = s / T := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr]; exact (one_le_div hT).2 hs
  have hr0 : 0 < r := by linarith
  have hsr : s = T * r := by rw [hr]; field_simp
  have hp : 0 ≤ ((w - 1 : ℕ) : ℝ) / 2 := by positivity
  have h1 : (T / a) ^ (((w - 1 : ℕ) : ℝ) / 2) ≤ (s / a) ^ (((w - 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hs ha.le) hp
  have h2 : (a * s) ^ (-(1 / 4 : ℝ)) = (a * T) ^ (-(1 / 4 : ℝ)) * r ^ (-(1 / 4 : ℝ)) := by
    rw [hsr, show a * (T * r) = a * T * r by ring, Real.mul_rpow (by positivity) hr0.le]
  have hxpos : 0 < 4 * π * Real.sqrt (a * T) := by linarith
  have hxy : 4 * π * Real.sqrt (a * T) ≤ 4 * π * Real.sqrt (a * s) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs ha.le)) (by positivity)
  have hsq : Real.sqrt (a * s) = Real.sqrt (a * T) * Real.sqrt r := by
    rw [← Real.sqrt_mul (by positivity), hsr]; congr 1; ring
  have hsqT : 0 < Real.sqrt (a * T) := Real.sqrt_pos.2 (by positivity)
  have hyx : 4 * π * Real.sqrt (a * s) / (4 * π * Real.sqrt (a * T)) = Real.sqrt r := by
    rw [hsq]; field_simp
  have h3 : Real.exp (4 * π * Real.sqrt (a * T)) * (Real.sqrt r) ^ (9 / 2 : ℝ) ≤
      Real.exp (4 * π * Real.sqrt (a * s)) := by
    have := exp_sub_ge_rpow hxpos hxy (by norm_num : (0 : ℝ) ≤ 9 / 2) hx
    rw [hyx] at this
    calc Real.exp (4 * π * Real.sqrt (a * T)) * (Real.sqrt r) ^ (9 / 2 : ℝ)
        ≤ Real.exp (4 * π * Real.sqrt (a * T)) *
            Real.exp (4 * π * Real.sqrt (a * s) - 4 * π * Real.sqrt (a * T)) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = Real.exp (4 * π * Real.sqrt (a * s)) := by rw [← Real.exp_add]; congr 1; ring
  have h4 : r ^ (-(1 / 4 : ℝ)) * (Real.sqrt r) ^ (9 / 2 : ℝ) = r ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0,
      show (-(1 / 4 : ℝ) + 1 / 2 * (9 / 2)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcore : rhoLowerCore w a T * r ^ 2 ≤ rhoLowerCore w a s := by
    unfold rhoLowerCore
    rw [h2, ← h4]
    have e1 : 0 ≤ (T / a) ^ (((w - 1 : ℕ) : ℝ) / 2) := by positivity
    have e2 : 0 ≤ (a * T) ^ (-(1 / 4 : ℝ)) * r ^ (-(1 / 4 : ℝ)) := by positivity
    calc (T / a) ^ (((w - 1 : ℕ) : ℝ) / 2) * (a * T) ^ (-(1 / 4 : ℝ)) *
          Real.exp (4 * π * Real.sqrt (a * T)) *
          (r ^ (-(1 / 4 : ℝ)) * (Real.sqrt r) ^ (9 / 2 : ℝ))
        = (T / a) ^ (((w - 1 : ℕ) : ℝ) / 2) *
          ((a * T) ^ (-(1 / 4 : ℝ)) * r ^ (-(1 / 4 : ℝ))) *
          (Real.exp (4 * π * Real.sqrt (a * T)) * (Real.sqrt r) ^ (9 / 2 : ℝ)) := by ring
      _ ≤ (s / a) ^ (((w - 1 : ℕ) : ℝ) / 2) *
          ((a * T) ^ (-(1 / 4 : ℝ)) * r ^ (-(1 / 4 : ℝ))) *
          Real.exp (4 * π * Real.sqrt (a * s)) := by
        gcongr
  calc rhoLowerCore w a T * s ^ 2 = (rhoLowerCore w a T * r ^ 2) * T ^ 2 := by rw [hsr]; ring
    _ ≤ rhoLowerCore w a s * T ^ 2 := mul_le_mul_of_nonneg_right hcore (sq_nonneg T)

/-- Integer moment order used in the shells. -/
noncomputable def shellOrder (K a T δ : ℝ) (w : ℕ) (k : ℕ) : ℕ :=
  ⌈K * (a + (T + ((k + 1 : ℕ) : ℝ)) + Real.log (1 / δ) + (w : ℝ)) /
      Real.log (a * (T + ((k - 1 : ℕ) : ℝ)))⌉₊ + 1

/-- **Density floors of all shells from the first one** (`int:main`, proof, "later shells").
Given the first-shell inequality `h1` at the gap `T`, the floor `640 (M_k+1)² ≤ (δ/8) ρ(s)` of
`int:atom` holds for all `k ≥ 1` and `s ≥ T + (k-1)`, with `M_k = shellOrder K a T δ w k`. -/
theorem shell_floor (w : ℕ) {a T δ K cv : ℝ} {ρ : ℝ → ℝ}
    (ha : 0 < a) (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hK : 0 ≤ K) (hcv : 0 ≤ cv)
    (hρ : ∀ s, T ≤ s → cv * rhoLowerCore w a s ≤ ρ s)
    (hx : 9 / 2 ≤ 4 * π * Real.sqrt (a * T)) (hlm : 0 < Real.log (a * T))
    (h1 : 5120 * (K + 3) ^ 2 * (a + T + 2 + Real.log (1 / δ) + (w : ℝ)) ^ 2 ≤
      δ * cv * rhoLowerCore w a T * (Real.log (a * T)) ^ 2) :
    ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, T + ((k - 1 : ℕ) : ℝ) ≤ s →
      640 * (((shellOrder K a T δ w k : ℕ) : ℝ) + 1) ^ 2 ≤ (δ / 8) * ρ s := by
  intro k hk s hs
  have hLδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hkc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hTs : T ≤ s := by
    have : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hs0 : 0 < s := hT.trans_le hTs
  set lam := Real.log (a * T) with hlam
  set Lδ := Real.log (1 / δ) with hLδdef
  set ST := a + T + 2 + Lδ + (w : ℝ) with hST
  set SS := a + s + 2 + Lδ + (w : ℝ) with hSS
  have hST0 : 0 < ST := by rw [hST]; linarith
  have hSS0 : 0 < SS := by rw [hSS]; linarith
  have hSTS : ST ≤ SS := by rw [hST, hSS]; linarith
  -- bound the moment order
  have hH : a + (T + ((k + 1 : ℕ) : ℝ)) + Lδ + (w : ℝ) ≤ SS := by
    push_cast
    rw [hSS]
    have : (k : ℝ) - 1 ≤ s - T := by rw [hkc] at hs; linarith
    linarith
  have hH0 : 0 ≤ a + (T + ((k + 1 : ℕ) : ℝ)) + Lδ + (w : ℝ) := by positivity
  have hP : a * T ≤ a * (T + ((k - 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (by have : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith) ha.le
  have hlogP : lam ≤ Real.log (a * (T + ((k - 1 : ℕ) : ℝ))) :=
    Real.log_le_log (mul_pos ha hT) hP
  set y := K * (a + (T + ((k + 1 : ℕ) : ℝ)) + Lδ + (w : ℝ)) /
      Real.log (a * (T + ((k - 1 : ℕ) : ℝ))) with hy
  have hy0 : 0 ≤ y := by
    rw [hy]; exact div_nonneg (mul_nonneg hK hH0) (hlm.le.trans hlogP)
  have hy_le : y ≤ K * SS / lam := by
    rw [hy]
    exact div_le_div₀ (mul_nonneg hK hSS0.le) (mul_le_mul_of_nonneg_left hH hK) hlm hlogP
  have hlam_le : lam ≤ SS := by
    rw [hlam, Real.log_mul ha.ne' hT.ne']
    have h1' := Real.log_le_self ha.le
    have h2' := Real.log_le_self hT.le
    rw [hSS]; linarith
  have hceil : (Nat.ceil y : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  have hN : (((shellOrder K a T δ w k : ℕ) : ℝ) + 1) ≤ (K + 3) * SS / lam := by
    have : (((shellOrder K a T δ w k : ℕ) : ℝ) + 1) = (Nat.ceil y : ℝ) + 2 := by
      unfold shellOrder; rw [← hy]; push_cast; ring
    rw [this]
    have h3 : (K + 3) * SS / lam = K * SS / lam + 3 * (SS / lam) := by ring
    have h4 : 1 ≤ SS / lam := (one_le_div hlm).2 hlam_le
    rw [h3]; linarith
  have hN0 : 0 ≤ (((shellOrder K a T δ w k : ℕ) : ℝ) + 1) := by positivity
  -- floor of the density at `s`
  have hcs := hρ s hTs
  have hmono := rhoLowerCore_sq_mono (w := w) ha hT hTs hx
  have hcT := rhoLowerCore_pos (w := w) ha hT
  have hSST : SS * T ≤ s * ST := by rw [hSS, hST]; nlinarith only [hTs, ha, hLδ, hw0, hT]
  -- core(s) ≥ core(T) SS²/ST²
  have hcore : rhoLowerCore w a T * SS ^ 2 ≤ rhoLowerCore w a s * ST ^ 2 := by
    have e1 : (SS * T) ^ 2 ≤ (s * ST) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) hSST
    have e2 : rhoLowerCore w a T * (SS * T) ^ 2 ≤ rhoLowerCore w a s * T ^ 2 * ST ^ 2 := by
      calc rhoLowerCore w a T * (SS * T) ^ 2 ≤ rhoLowerCore w a T * (s * ST) ^ 2 :=
            mul_le_mul_of_nonneg_left e1 hcT.le
        _ = (rhoLowerCore w a T * s ^ 2) * ST ^ 2 := by ring
        _ ≤ (rhoLowerCore w a s * T ^ 2) * ST ^ 2 :=
            mul_le_mul_of_nonneg_right hmono (sq_nonneg _)
    have hT2 : 0 < T ^ 2 := by positivity
    have e2' : T ^ 2 * (rhoLowerCore w a T * SS ^ 2) ≤ T ^ 2 * (rhoLowerCore w a s * ST ^ 2) := by
      linarith only [e2]
    exact le_of_mul_le_mul_left e2' hT2
  -- final
  have e3 : 5120 * (K + 3) ^ 2 * SS ^ 2 ≤ lam ^ 2 * (δ * cv * rhoLowerCore w a s) := by
    have f1 : δ * cv * rhoLowerCore w a T * SS ^ 2 ≤ δ * cv * rhoLowerCore w a s * ST ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcore (mul_nonneg hδ.le hcv)
      linarith only [this]
    have f2 : 5120 * (K + 3) ^ 2 * SS ^ 2 * ST ^ 2 ≤
        lam ^ 2 * (δ * cv * rhoLowerCore w a s) * ST ^ 2 := by
      have g1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg SS)
      have g2 := mul_le_mul_of_nonneg_left f1 (sq_nonneg lam)
      linarith only [g1, g2]
    exact le_of_mul_le_mul_right f2 (by positivity)
  have hfin : 640 * ((K + 3) * SS / lam) ^ 2 ≤ (δ / 8) * (cv * rhoLowerCore w a s) := by
    have : 640 * ((K + 3) * SS / lam) ^ 2 = (5120 * (K + 3) ^ 2 * SS ^ 2) / lam ^ 2 / 8 := by
      field_simp; ring
    rw [this, div_div, div_le_iff₀ (by positivity)]
    linarith only [e3]
  calc 640 * (((shellOrder K a T δ w k : ℕ) : ℝ) + 1) ^ 2
      ≤ 640 * ((K + 3) * SS / lam) ^ 2 := by
        gcongr
    _ ≤ (δ / 8) * (cv * rhoLowerCore w a s) := hfin
    _ ≤ (δ / 8) * ρ s := mul_le_mul_of_nonneg_left hcs (by positivity)


/-- The target defect `η(c̃) = C c̃^{17/6} (log c̃)^{-2} exp(-L(ξ_*) c̃ - Γ_* c̃^{1/3})` of `int:main`. -/
noncomputable def intEta (C c : ℝ) : ℝ :=
  C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
    Real.exp (-(intL * c + intGamma * c ^ ((1 : ℝ) / 3)))

/-- The reserve `δ = κ c̃^{-1/3} η` (with `κ = 2(1-ε) κ_*^{res}`, `ε = 1/2`). -/
noncomputable def intDelta (κ C c : ℝ) : ℝ := κ * c ^ (-(1 / 3 : ℝ)) * intEta C c

lemma rpow_third_cube {c : ℝ} (hc : 0 ≤ c) : (c ^ ((1 : ℝ) / 3)) ^ 3 = c := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num

lemma rpow_exponent_combine {c : ℝ} (hc : 0 < c) :
    c ^ (-(1 / 3 : ℝ)) * c ^ ((17 : ℝ) / 6) * c ^ (-(1 / 2 : ℝ)) = c ^ 2 := by
  rw [← Real.rpow_add hc, ← Real.rpow_add hc,
    show (-(1 / 3 : ℝ) + (17 : ℝ) / 6 + -(1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **First-shell estimate** (`int:main`, proof): with `η = intEta C c`, `δ = intDelta κ C c`,
`T = T_V(c) - η` and `a = c/12`, for `C` large and `c` large the density floor of the first shell
holds, `5120 (K+3)² S(T)² ≤ δ c_v ρ_core(T) log(aT)²`, together with the side conditions of
`shell_floor`. -/
theorem first_shell_arith (w : ℕ) {κ cv K B₀ c₀ : ℝ} (hκ : 0 < κ) (hcv : 0 < cv) (hK : 0 ≤ K)
    (hB₀ : 0 ≤ B₀) {Tv : ℝ → ℝ}
    (hTv : ∀ {c : ℝ}, c₀ ≤ c →
      |Tv c - (xiBar * c + Aopt * c ^ ((1 : ℝ) / 3))| ≤ B₀) :
    ∃ C c₂ : ℝ, 0 < C ∧ c₀ ≤ c₂ ∧ 1152 ≤ c₂ ∧ ∀ {c : ℝ}, c₂ ≤ c →
      0 < intEta C c ∧ intEta C c ≤ 1 ∧ 0 < intDelta κ C c ∧ intDelta κ C c ≤ 1 ∧
      c / 12 / 8 ≤ Tv c - intEta C c ∧
      9 / 2 ≤ 4 * π * Real.sqrt (c / 12 * (Tv c - intEta C c)) ∧
      0 < Real.log (c / 12 * (Tv c - intEta C c)) ∧
      5120 * (K + 3) ^ 2 *
        (c / 12 + (Tv c - intEta C c) + 2 + Real.log (1 / intDelta κ C c) + (w : ℝ)) ^ 2 ≤
        intDelta κ C c * cv * rhoLowerCore w (c / 12) (Tv c - intEta C c) *
          (Real.log (c / 12 * (Tv c - intEta C c))) ^ 2 := by
  have hA := Aopt_pos'
  have hL := intL_pos
  have hG := intGamma_pos
  obtain ⟨D, r₀, hr₀, hD⟩ := four_pi_sqrt_ge (B := B₀ + 1) (by linarith)
  obtain ⟨cw, hcw⟩ : ∃ cw : ℝ, cw = (1 / 8 : ℝ) ^ (((w - 1 : ℕ) : ℝ) / 2) := ⟨_, rfl⟩
  have hcw0 : 0 < cw := by rw [hcw]; positivity
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 4 + (w : ℝ) + intL + intGamma := ⟨_, rfl⟩
  have hK₂0 : 0 < K₂ := by rw [hK₂]; positivity
  have hexpD : 0 < Real.exp (-D) := Real.exp_pos _
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = max (1 / κ)
      (5120 * (K + 3) ^ 2 * K₂ ^ 2 / (κ * cv * cw * Real.exp (-D))) := ⟨_, rfl⟩
  have hC0 : 0 < Cc := by
    rw [hCc]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hκC : 1 ≤ κ * Cc := by
    have : 1 / κ ≤ Cc := by rw [hCc]; exact le_max_left _ _
    rw [div_le_iff₀ hκ] at this; linarith
  have hCbig : 5120 * (K + 3) ^ 2 * K₂ ^ 2 ≤ Cc * (κ * cv * cw * Real.exp (-D)) := by
    have : 5120 * (K + 3) ^ 2 * K₂ ^ 2 / (κ * cv * cw * Real.exp (-D)) ≤ Cc := by
      rw [hCc]; exact le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at this; exact this
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = min 1 (1 / κ) := ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := by rw [hε₀]; exact lt_min one_pos (by positivity)
  have hev3 : ∀ᶠ c : ℝ in atTop, Cc * (c ^ ((17 : ℝ) / 6) * Real.exp (-intL * c)) < ε₀ := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((17 : ℝ) / 6) intL hL).const_mul Cc
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds hε₀0)
  have hev2 : ∀ᶠ c : ℝ in atTop, max r₀ (2 * (Aopt + B₀)) ≤ c ^ ((1 : ℝ) / 3) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop _
  have hev1 : ∀ᶠ c : ℝ in atTop,
      max (max (max c₀ 1152) 3) (max (1440 * (B₀ + 1)) ((9 / 2 + |D|) / intL)) ≤ c :=
    eventually_ge_atTop _
  obtain ⟨c₂, hc₂⟩ := eventually_atTop.1 (hev1.and (hev2.and hev3))
  refine ⟨Cc, max c₂ (max c₀ 1152), hC0, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), fun {c} hc => ?_⟩
  obtain ⟨hcbig, hr, h3⟩ := hc₂ c ((le_max_left _ _).trans hc)
  rw [max_le_iff, max_le_iff, max_le_iff, max_le_iff] at hcbig
  obtain ⟨⟨⟨hc0, hc1152⟩, hc3⟩, h1440, hcL⟩ := hcbig
  rw [max_le_iff] at hr
  obtain ⟨hrr₀, hr2A⟩ := hr
  have hc_pos : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = c ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  rw [← hr_def] at hrr₀ hr2A
  have hr0 : 0 ≤ r := by rw [hr_def]; exact Real.rpow_nonneg hc_pos.le _
  have hr3 : r ^ 3 = c := by rw [hr_def]; exact rpow_third_cube hc_pos.le
  have hr1 : 1 ≤ r := hr₀.trans hrr₀
  have hrc : r ≤ c := by
    have h := mul_nonneg (mul_nonneg hr0 (sub_nonneg.2 hr1)) (by linarith : (0 : ℝ) ≤ r + 1)
    nlinarith only [h, hr3]
  have hℓ : 1 ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc_pos]
    have := Real.exp_one_lt_d9
    linarith
  have hℓ0 : 0 < Real.log c := by linarith
  have hℓc : Real.log c ≤ c := Real.log_le_self hc_pos.le
  have hGr : 0 ≤ intGamma * r := by positivity
  have hE'0 : 0 < Real.exp (-(intL * c + intGamma * r)) := Real.exp_pos _
  have hηdef : intEta Cc c = Cc * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
      Real.exp (-(intL * c + intGamma * r)) := by unfold intEta; rw [hr_def]
  have hℓ2 : 0 < (Real.log c) ^ 2 := pow_pos hℓ0 2
  have hη0 : 0 < intEta Cc c := by rw [hηdef]; positivity
  have hηle : intEta Cc c ≤ Cc * (c ^ ((17 : ℝ) / 6) * Real.exp (-intL * c)) := by
    rw [hηdef]
    have e1 : Real.exp (-(intL * c + intGamma * r)) ≤ Real.exp (-intL * c) :=
      Real.exp_le_exp.2 (by linarith)
    have e2 : c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2 ≤ c ^ ((17 : ℝ) / 6) :=
      div_le_self (by positivity) (by nlinarith only [hℓ])
    calc Cc * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) * Real.exp (-(intL * c + intGamma * r))
        ≤ Cc * c ^ ((17 : ℝ) / 6) * Real.exp (-intL * c) := by gcongr
      _ = _ := by ring
  have hη1 : intEta Cc c < ε₀ := lt_of_le_of_lt hηle h3
  have hη_le1 : intEta Cc c ≤ 1 := hη1.le.trans (by rw [hε₀]; exact min_le_left _ _)
  have hκη : κ * intEta Cc c ≤ 1 := by
    have : intEta Cc c ≤ 1 / κ := hη1.le.trans (by rw [hε₀]; exact min_le_right _ _)
    rw [le_div_iff₀ hκ] at this; linarith
  have hcm13 : c ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hcm13pos : 0 < c ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc_pos _
  have hδ0 : 0 < intDelta κ Cc c := by unfold intDelta; positivity
  have hδ1 : intDelta κ Cc c ≤ 1 := by
    unfold intDelta
    calc κ * c ^ (-(1 / 3 : ℝ)) * intEta Cc c ≤ κ * 1 * intEta Cc c := by gcongr
      _ ≤ 1 := by linarith
  -- bounds on T
  have hTv' := abs_le.1 (hTv hc0)
  have hT_low : xiBar * c + Aopt * r - (B₀ + 1) ≤ Tv c - intEta Cc c := by
    rw [hr_def]; linarith [hTv'.1]
  have hAr : 0 ≤ Aopt * r := by positivity
  have hxc : 1 / 90 * c ≤ xiBar * c := mul_le_mul_of_nonneg_right xiBar_ge hc_pos.le
  have hxc' : xiBar * c ≤ 1 / 27 * c := mul_le_mul_of_nonneg_right xiBar_lt.le hc_pos.le
  have hT_a8 : c / 12 / 8 ≤ Tv c - intEta Cc c := by linarith
  have hT_up : Tv c - intEta Cc c ≤ c := by
    have h1 : (Aopt + B₀) * r ≤ r ^ 2 / 2 := by nlinarith only [hr2A, hr0]
    have h2 : r ^ 2 ≤ r ^ 3 := by nlinarith only [hr1, hr0]
    have h3' : Aopt * r + B₀ ≤ (Aopt + B₀) * r := by nlinarith only [hr1, hB₀]
    have h4 := hTv'.2
    rw [← hr_def] at h4
    linarith
  have hTpos : 0 < Tv c - intEta Cc c := by linarith
  have haT : c / 12 * (c / 96) ≤ c / 12 * (Tv c - intEta Cc c) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hcaT : c ≤ c / 12 * (Tv c - intEta Cc c) := by nlinarith only [haT, hc1152, hc_pos]
  have hlam : Real.log c ≤ Real.log (c / 12 * (Tv c - intEta Cc c)) :=
    Real.log_le_log hc_pos hcaT
  have hlam0 : 0 < Real.log (c / 12 * (Tv c - intEta Cc c)) := lt_of_lt_of_le hℓ0 hlam
  -- exponent
  have hex := hD (T := Tv c - intEta Cc c) hc_pos.le (by rw [← hr_def]; exact hrr₀)
    (by rw [← hr_def]; exact hT_low)
  rw [← hr_def] at hex
  have h9 : 9 / 2 ≤ 4 * π * Real.sqrt (c / 12 * (Tv c - intEta Cc c)) := by
    have h1 : (9 / 2 + |D|) ≤ c * intL := by rwa [div_le_iff₀ hL] at hcL
    have h2 := le_abs_self D
    linarith only [hex, hGr, h1, h2]
  -- δ lower bound and log(1/δ)
  have hδE : Real.exp (-(intL * c + intGamma * r)) ≤ intDelta κ Cc c := by
    have hcc : c ^ (-(1 / 3 : ℝ)) * c ^ ((17 : ℝ) / 6) = c ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_add hc_pos]; norm_num
    have h52 : c ^ 2 ≤ c ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have hℓ2c : (Real.log c) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hℓ0.le hℓc 2
    have : intDelta κ Cc c = (κ * Cc) * (c ^ ((5 : ℝ) / 2) / (Real.log c) ^ 2) *
        Real.exp (-(intL * c + intGamma * r)) := by
      unfold intDelta; rw [hηdef, ← hcc]; ring
    rw [this]
    have h1 : 1 ≤ c ^ ((5 : ℝ) / 2) / (Real.log c) ^ 2 := by
      rw [le_div_iff₀ hℓ2]; linarith
    have h2 : 1 ≤ (κ * Cc) * (c ^ ((5 : ℝ) / 2) / (Real.log c) ^ 2) := by nlinarith only [h1, hκC]
    nlinarith only [h2, hE'0]
  have hlogδ : Real.log (1 / intDelta κ Cc c) ≤ intL * c + intGamma * r := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hE'0 hδE
    rw [Real.log_exp] at this
    linarith
  have hlogδ0 : 0 ≤ Real.log (1 / intDelta κ Cc c) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hS : c / 12 + (Tv c - intEta Cc c) + 2 + Real.log (1 / intDelta κ Cc c) + (w : ℝ) ≤
      K₂ * c := by
    have e1 : intL * c + intGamma * r ≤ intL * c + intGamma * c := by
      have := mul_le_mul_of_nonneg_left hrc hG.le; linarith
    have e2 : (w : ℝ) ≤ w * c := by nlinarith only [hc1, hw0]
    rw [hK₂]
    nlinarith only [hlogδ, e1, e2, hT_up, hc1]
  have hS0 : 0 ≤ c / 12 + (Tv c - intEta Cc c) + 2 + Real.log (1 / intDelta κ Cc c) + (w : ℝ) := by
    positivity
  -- lower bound for the Cardy core
  have hcore : cw * c ^ (-(1 / 2 : ℝ)) * Real.exp (intL * c + intGamma * r - D) ≤
      rhoLowerCore w (c / 12) (Tv c - intEta Cc c) := by
    unfold rhoLowerCore
    have ha12 : (0 : ℝ) < c / 12 := by positivity
    have e1 : cw ≤ ((Tv c - intEta Cc c) / (c / 12)) ^ (((w - 1 : ℕ) : ℝ) / 2) := by
      rw [hcw]
      refine Real.rpow_le_rpow (by norm_num) ?_ (by positivity)
      rw [le_div_iff₀ ha12]; linarith
    have e2 : c ^ (-(1 / 2 : ℝ)) ≤ (c / 12 * (Tv c - intEta Cc c)) ^ (-(1 / 4 : ℝ)) := by
      have hle : c / 12 * (Tv c - intEta Cc c) ≤ c ^ 2 := by
        have : c / 12 * (Tv c - intEta Cc c) ≤ c / 12 * c :=
          mul_le_mul_of_nonneg_left hT_up (by positivity)
        nlinarith only [this, hc_pos]
      have := Real.rpow_le_rpow_of_nonpos (mul_pos ha12 hTpos) hle (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      calc c ^ (-(1 / 2 : ℝ)) = (c ^ 2) ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]; norm_num
        _ ≤ _ := this
    have e3 : Real.exp (intL * c + intGamma * r - D) ≤
        Real.exp (4 * π * Real.sqrt (c / 12 * (Tv c - intEta Cc c))) := Real.exp_le_exp.2 hex
    have n1 : 0 ≤ ((Tv c - intEta Cc c) / (c / 12)) ^ (((w - 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_nonneg (div_nonneg hTpos.le ha12.le) _
    have n2 : 0 ≤ (c / 12 * (Tv c - intEta Cc c)) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_nonneg (mul_nonneg ha12.le hTpos.le) _
    exact mul_le_mul (mul_le_mul e1 e2 (Real.rpow_nonneg hc_pos.le _) n1) e3
      (Real.exp_pos _).le (mul_nonneg n1 n2)
  -- the key identity
  have hkey : intDelta κ Cc c * (cw * c ^ (-(1 / 2 : ℝ)) * Real.exp (intL * c + intGamma * r - D)) =
      κ * Cc * cw * Real.exp (-D) * c ^ 2 / (Real.log c) ^ 2 := by
    have hexp : Real.exp (-(intL * c + intGamma * r)) * Real.exp (intL * c + intGamma * r - D) =
        Real.exp (-D) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcomb := rpow_exponent_combine hc_pos
    unfold intDelta; rw [hηdef]
    calc κ * c ^ (-(1 / 3 : ℝ)) * (Cc * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
          Real.exp (-(intL * c + intGamma * r))) *
          (cw * c ^ (-(1 / 2 : ℝ)) * Real.exp (intL * c + intGamma * r - D))
        = κ * Cc * cw * (c ^ (-(1 / 3 : ℝ)) * c ^ ((17 : ℝ) / 6) * c ^ (-(1 / 2 : ℝ))) *
          (Real.exp (-(intL * c + intGamma * r)) * Real.exp (intL * c + intGamma * r - D)) /
          (Real.log c) ^ 2 := by ring
      _ = _ := by rw [hcomb, hexp]; ring
  refine ⟨hη0, hη_le1, hδ0, hδ1, hT_a8, h9, hlam0, ?_⟩
  have hcorepos : 0 < rhoLowerCore w (c / 12) (Tv c - intEta Cc c) :=
    rhoLowerCore_pos (by positivity) hTpos
  have hlam2 : (Real.log c) ^ 2 ≤ (Real.log (c / 12 * (Tv c - intEta Cc c))) ^ 2 :=
    pow_le_pow_left₀ hℓ0.le hlam 2
  calc 5120 * (K + 3) ^ 2 *
        (c / 12 + (Tv c - intEta Cc c) + 2 + Real.log (1 / intDelta κ Cc c) + (w : ℝ)) ^ 2
      ≤ 5120 * (K + 3) ^ 2 * (K₂ * c) ^ 2 := by gcongr
    _ = (5120 * (K + 3) ^ 2 * K₂ ^ 2) * c ^ 2 := by ring
    _ ≤ (Cc * (κ * cv * cw * Real.exp (-D))) * c ^ 2 :=
        mul_le_mul_of_nonneg_right hCbig (sq_nonneg c)
    _ = cv * (κ * Cc * cw * Real.exp (-D) * c ^ 2 / (Real.log c) ^ 2) * (Real.log c) ^ 2 := by
        field_simp
    _ = cv * (intDelta κ Cc c * (cw * c ^ (-(1 / 2 : ℝ)) *
          Real.exp (intL * c + intGamma * r - D))) * (Real.log c) ^ 2 := by rw [hkey]
    _ ≤ cv * (intDelta κ Cc c * rhoLowerCore w (c / 12) (Tv c - intEta Cc c)) *
          (Real.log (c / 12 * (Tv c - intEta Cc c))) ^ 2 := by
        gcongr
    _ = intDelta κ Cc c * cv * rhoLowerCore w (c / 12) (Tv c - intEta Cc c) *
          (Real.log (c / 12 * (Tv c - intEta Cc c))) ^ 2 := by ring

/-- info: 'FormalResearch.ModularBootstrap.Integrality.shell_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shell_floor

/-- info: 'FormalResearch.ModularBootstrap.Integrality.first_shell_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_shell_arith

end FormalResearch.ModularBootstrap.Integrality
