module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Height

/-!
# FIVE-U package E6, step S1h (upper half): `η_k² - η_II(χ̃_k)² ≤ C c⁻¹ log c`

`upsilon_upper`: `Υ_k ≤ (1 + 4 u t)/(1 + ε_tip)` when `τ(x) ≥ λ(|a_k|/κ)(1 - t)` (`u = |a_1|/|a_k|`),
by `(1-u) e^u ≤ 1`, `e^y ≤ 1 + 2y` and `e^{-ε} ≤ 1/(1+ε)`.  `height_alg_up`: the real arithmetic giving
`Υ (RΘ - q + C_I RΘ S_1 + C_I S_2) ≤ R/(1+ε) + C ℓ`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1

lemma exp_le_one_add_two {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) : Real.exp z ≤ 1 + 2 * z := by
  have h := Real.add_one_le_exp (-z)
  have hp : 0 < 1 - z := by linarith
  have : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
  have hez := Real.exp_pos z
  nlinarith only [h, this, hez, hp, h0, h1, mul_le_mul_of_nonneg_left h hez.le]

theorem upsilon_upper {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (hτ : lam c * (|airyZero k| / kappaComb) * (1 - t) ≤ langerTau x)
    (hut : |airyZero 1| / |airyZero k| * t ≤ 1 / 4) :
    Upsilon c x k ≤ (1 + 4 * (|airyZero 1| / |airyZero k| * t)) / (1 + epsTip c x) := by
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have ha1 : 0 < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
  have hlt := UpperE1.abs_airyZero_lt hk
  have hak : 0 < |airyZero k| := lt_trans ha1 hlt
  set u : ℝ := |airyZero 1| / |airyZero k| with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by rw [hu, div_lt_one hak]; exact hlt
  have hε0 := epsTip_nonneg hx hc
  set ε := epsTip c x with hεdef
  have hE := tip_exponent_eq hc hx
  set w : ℝ := |airyZero 1| * lam c / (kappaComb * langerTau x) with hw
  have hexp : |airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar = -ε + w := by
    rw [← hεdef] at hE; linarith only [hE]
  have h1t : 0 < 1 - t := by linarith
  have hτ0 : 0 < lam c * (|airyZero k| / kappaComb) * (1 - t) := by positivity
  have hwu : w ≤ u / (1 - t) := by
    rw [hw, hu]
    have e : |airyZero 1| / |airyZero k| / (1 - t) =
        |airyZero 1| * lam c / (kappaComb * (lam c * (|airyZero k| / kappaComb) * (1 - t))) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hτ hκ.le)
  set y : ℝ := u * t / (1 - t) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyle : y ≤ 2 * (u * t) := by
    rw [hy, div_le_iff₀ h1t]; nlinarith only [mul_nonneg hu0.le ht0, ht1]
  have hwy : w ≤ u + y := by
    have : u / (1 - t) = u + y := by rw [hy]; field_simp; ring
    linarith only [hwu, this]
  unfold Upsilon
  rw [← hu, hexp]
  have h3 : Real.exp (-ε + w) ≤ Real.exp (-ε) * (Real.exp u * Real.exp y) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hwy])
  have hA : (1 - u) * Real.exp u ≤ 1 := by
    have h := Real.add_one_le_exp (-u)
    have : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    nlinarith only [h, this, Real.exp_pos u, mul_le_mul_of_nonneg_left h (Real.exp_pos u).le]
  have hB : Real.exp y ≤ 1 + 4 * (u * t) := by
    have := exp_le_one_add_two hy0 (by linarith only [hyle, hut])
    linarith only [this, hyle]
  have hC : Real.exp (-ε) ≤ 1 / (1 + ε) := by
    rw [le_div_iff₀ (by linarith)]
    have h := Real.add_one_le_exp ε
    have : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
    nlinarith only [h, this, Real.exp_pos (-ε), mul_le_mul_of_nonneg_left h (Real.exp_pos (-ε)).le]
  have hu1' : 0 ≤ 1 - u := by linarith
  calc (1 - u) * Real.exp (-ε + w) ≤ (1 - u) * (Real.exp (-ε) * (Real.exp u * Real.exp y)) :=
        mul_le_mul_of_nonneg_left h3 hu1'
    _ = ((1 - u) * Real.exp u) * Real.exp (-ε) * Real.exp y := by ring
    _ ≤ 1 * (1 / (1 + ε)) * (1 + 4 * (u * t)) := by
        gcongr
    _ = _ := by ring

/-- `Υ (RΘ - q + C_I RΘ S_1 + C_I S_2) ≤ R/(1+ε) + C ℓ`. -/
lemma height_alg_up {R Υ ε η Θ q CI ℓ S1 S2 θ' A1 A2 : ℝ} (hR : 0 ≤ R) (hR2 : R ≤ 2) (hCI : 0 ≤ CI) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hε : 0 ≤ ε) (hΥ : Υ ≤ (1 + η) / (1 + ε)) (hΥ0 : 0 ≤ Υ) (hη0 : 0 ≤ η) (hηℓ : η ≤ ℓ)
    (hΘ : Θ ≤ 1) (hq : |q| ≤ θ' * R) (hθ'ℓ : θ' ≤ ℓ) (hθ'0 : 0 ≤ θ')
    (hS1 : S1 ≤ A1 * ℓ) (hS10 : 0 ≤ S1) (hS2 : S2 ≤ A2 * ℓ) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) :
    Υ * (R * Θ - q + CI * R * Θ * S1 + CI * S2) ≤ R / (1 + ε) + (2 + 2 * (2 + 2 * CI * A1 + CI * A2)) * ℓ := by
  have hq' := (abs_le.mp hq).1
  have hB : R * Θ - q + CI * R * Θ * S1 + CI * S2 ≤ R + (2 + 2 * CI * A1 + CI * A2) * ℓ := by
    have h1 : R * Θ ≤ R := by nlinarith only [hR, hΘ]
    have h2 : θ' * R ≤ ℓ * 2 := by nlinarith only [hθ'ℓ, hR, hR2, hθ'0, hℓ]
    have h3 : CI * R * Θ * S1 ≤ CI * 2 * (A1 * ℓ) := by
      have a1 : R * Θ ≤ 2 := by nlinarith only [h1, hR2]
      have : CI * (R * Θ) * S1 ≤ CI * 2 * S1 := by
        have := mul_le_mul_of_nonneg_left a1 hCI
        nlinarith only [this, hS10]
      have h4 := mul_le_mul_of_nonneg_left hS1 (by positivity : 0 ≤ CI * 2)
      nlinarith only [this, h4]
    have h5 : CI * S2 ≤ CI * (A2 * ℓ) := mul_le_mul_of_nonneg_left hS2 hCI
    nlinarith only [h1, h2, h3, h5, hq']
  have hεp : 0 < 1 + ε := by linarith
  set D : ℝ := (2 + 2 * CI * A1 + CI * A2) * ℓ with hD
  have hD0 : 0 ≤ D := by positivity
  have h1 : Υ * (R * Θ - q + CI * R * Θ * S1 + CI * S2) ≤ Υ * (R + D) := mul_le_mul_of_nonneg_left hB hΥ0
  have h2 : Υ * (R + D) ≤ (1 + η) / (1 + ε) * (R + D) := mul_le_mul_of_nonneg_right hΥ (by positivity)
  have h3 : (1 + η) / (1 + ε) * (R + D) ≤ R / (1 + ε) + (η * 2 + (1 + η) * D) := by
    have e : (1 + η) / (1 + ε) * (R + D) = R / (1 + ε) + (η * R + (1 + η) * D) / (1 + ε) := by
      field_simp; ring
    rw [e]
    have : (η * R + (1 + η) * D) / (1 + ε) ≤ η * R + (1 + η) * D :=
      div_le_self (by positivity) (by linarith)
    nlinarith only [this, mul_le_mul_of_nonneg_left hR2 hη0]
  have h4 : η * 2 + (1 + η) * D ≤ (2 + 2 * (2 + 2 * CI * A1 + CI * A2)) * ℓ := by
    have hη1 : η ≤ 1 := hηℓ.trans hℓ1
    have e : (2 + 2 * (2 + 2 * CI * A1 + CI * A2)) * ℓ = 2 * ℓ + 2 * D := by rw [hD]; ring
    rw [e]
    nlinarith only [hη1, hD0, hηℓ]
  linarith only [h1, h2, h3, h4]

/-- **Absolute size of `S_1` and `S_2`** on `ν_0 c/3 ≤ k ≤ c`: both are `O(c⁻¹ log c)`. -/
lemma S12_upper {t0 T1 : ℝ} (ht0 : 0 < t0) (hT1 : 0 ≤ T1) :
    ∃ A1 A2 : ℝ, 0 ≤ A1 ∧ 0 ≤ A2 ∧ ∀ c k τ : ℝ, Real.exp 1 ≤ c → 1 ≤ k → t0 * c ≤ k → k ≤ c → 0 ≤ τ →
      τ ≤ T1 * Real.log c * c ^ (-(2 / 3) : ℝ) →
      ((k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ) + lam c * k ^ (-(1 / 3) : ℝ) +
          c ^ (-1 : ℝ) * Real.log c ≤ A1 * (c ^ (-1 : ℝ) * Real.log c)) ∧
      (c ^ (-(2 / 3) : ℝ) * τ * k ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * k ^ (1 / 3 : ℝ) +
          c ^ (-(5 / 3) : ℝ) * k ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * k ≤ A2 * (c ^ (-1 : ℝ) * Real.log c)) := by
  have hkt := kTip_pos
  set m0 : ℝ := t0 ^ (-(1 / 3) : ℝ) with hm0
  have hm00 : 0 < m0 := Real.rpow_pos_of_pos ht0 _
  set Kl : ℝ := kTip ^ (-(2 / 3) : ℝ) with hKl
  have hKl0 : 0 < Kl := Real.rpow_pos_of_pos hkt _
  refine ⟨m0 ^ 6 + m0 ^ 2 + Kl * m0 + 1, T1 * m0 ^ 2 + 3, by positivity, by positivity, ?_⟩
  intro c k τ hc hk hkt0 hkc hτ0 hτ
  have hc1 : 1 < c := lt_of_lt_of_le (by have := Real.exp_one_gt_d9; linarith) hc
  have hc0 : 0 < c := by linarith
  have hk0 : 0 < k := by linarith
  have hlog1 : 1 ≤ Real.log c := by rw [Real.le_log_iff_exp_le hc0]; exact hc
  have hlogc : Real.log c ≤ c := by have := Real.log_le_sub_one_of_pos hc0; linarith
  set z : ℝ := c ^ (-(1 / 3) : ℝ) with hz
  have hz0 : 0 < z := Real.rpow_pos_of_pos hc0 _
  have hz1 : z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1.le (by norm_num)
  have e1 : c ^ (-1 : ℝ) = z ^ 3 := rpow_eq_pow hc0.le _ 3 _ (by norm_num)
  have e2 : c ^ (-(2 / 3) : ℝ) = z ^ 2 := rpow_eq_pow hc0.le _ 2 _ (by norm_num)
  have e4 : c ^ (-(4 / 3) : ℝ) = z ^ 4 := rpow_eq_pow hc0.le _ 4 _ (by norm_num)
  have e6 : c ^ (-2 : ℝ) = z ^ 6 := rpow_eq_pow hc0.le _ 6 _ (by norm_num)
  have e5 : c ^ (-(5 / 3) : ℝ) = z ^ 5 := rpow_eq_pow hc0.le _ 5 _ (by norm_num)
  have ecz : c * z ^ 3 = 1 := by rw [← e1, Real.rpow_neg_one]; exact mul_inv_cancel₀ hc0.ne'
  set Z : ℝ := c ^ (1 / 3 : ℝ) with hZ
  have hZ0 : 0 < Z := Real.rpow_pos_of_pos hc0 _
  have eZz : Z * z = 1 := by rw [hZ, hz, ← Real.rpow_add hc0]; norm_num
  have hz3 : z ^ 3 ≤ c ^ (-1 : ℝ) * Real.log c := by
    rw [e1]; nlinarith only [hlog1, pow_pos hz0 3]
  set ℓ : ℝ := c ^ (-1 : ℝ) * Real.log c with hℓ
  have hz3' : 0 < z ^ 3 := pow_pos hz0 3
  have hz6 : z ^ 6 ≤ z ^ 3 := by
    have : z ^ 6 = z ^ 3 * z ^ 3 := by ring
    have h5 : z ^ 3 ≤ 1 := pow_le_one₀ hz0.le hz1
    rw [this]; nlinarith only [h5, hz3']
  have hz5 : z ^ 5 ≤ z ^ 3 := by
    have : z ^ 5 = z ^ 3 * z ^ 2 := by ring
    have h5 : z ^ 2 ≤ 1 := pow_le_one₀ hz0.le hz1
    rw [this]; nlinarith only [h5, hz3']
  -- k powers
  set wk : ℝ := k ^ (-(1 / 3) : ℝ) with hwk
  have hwk0 : 0 < wk := Real.rpow_pos_of_pos hk0 _
  have ek2 : k ^ (-2 : ℝ) = wk ^ 6 := rpow_eq_pow hk0.le _ 6 _ (by norm_num)
  have ek23 : k ^ (-(2 / 3) : ℝ) = wk ^ 2 := rpow_eq_pow hk0.le _ 2 _ (by norm_num)
  have hwkle : wk ≤ m0 * z := by
    have h1 : k ^ (-(1 / 3) : ℝ) ≤ (t0 * c) ^ (-(1 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hkt0 (by norm_num)
    rwa [Real.mul_rpow ht0.le hc0.le] at h1
  have hwk2 : wk ^ 2 ≤ (m0 * z) ^ 2 := pow_le_pow_left₀ hwk0.le hwkle 2
  have hwk6 : wk ^ 6 ≤ (m0 * z) ^ 6 := pow_le_pow_left₀ hwk0.le hwkle 6
  have hlam : lam c * wk ≤ Kl * z ^ 2 * (m0 * z) := by
    rw [lam_eq hc0, e2]
    exact mul_le_mul_of_nonneg_left hwkle (by positivity)
  constructor
  · rw [ek2, ek23]
    have h1 : z * wk ^ 2 ≤ z * (m0 * z) ^ 2 := mul_le_mul_of_nonneg_left hwk2 hz0.le
    have h2 : wk ^ 6 ≤ m0 ^ 6 * z ^ 3 := by
      have : (m0 * z) ^ 6 = m0 ^ 6 * z ^ 6 := by ring
      nlinarith only [hwk6, this, hz6, pow_pos hm00 6]
    have h3 : z * (m0 * z) ^ 2 = m0 ^ 2 * z ^ 3 := by ring
    have h4 : Kl * z ^ 2 * (m0 * z) = Kl * m0 * z ^ 3 := by ring
    have h5 : (m0 ^ 6 + m0 ^ 2 + Kl * m0) * z ^ 3 ≤ (m0 ^ 6 + m0 ^ 2 + Kl * m0) * ℓ :=
      mul_le_mul_of_nonneg_left hz3 (by positivity)
    nlinarith only [h1, h2, h3, h4, h5, hlam, hz3, hℓ]
  · rw [ek23, e2, e4, e5, e6]
    have hk13 : k ^ (1 / 3 : ℝ) ≤ Z := Real.rpow_le_rpow hk0.le hkc (by norm_num)
    have hk23 : k ^ (2 / 3 : ℝ) ≤ Z ^ 2 := by
      have : k ^ (2 / 3 : ℝ) = (k ^ (1 / 3 : ℝ)) ^ 2 := rpow_eq_pow hk0.le _ 2 _ (by norm_num)
      rw [this]; exact pow_le_pow_left₀ (Real.rpow_pos_of_pos hk0 _).le hk13 2
    have t1 : z ^ 2 * τ * wk ^ 2 ≤ T1 * m0 ^ 2 * z ^ 3 := by
      have a1 : z ^ 2 * τ * wk ^ 2 ≤ z ^ 2 * (T1 * Real.log c * z ^ 2) * (m0 * z) ^ 2 := by
        rw [e2] at hτ
        gcongr
      have a2 : z ^ 2 * (T1 * Real.log c * z ^ 2) * (m0 * z) ^ 2 = T1 * m0 ^ 2 * Real.log c * (z ^ 3 * z ^ 3) := by ring
      have a3 : Real.log c * (z ^ 3 * z ^ 3) ≤ z ^ 3 := by
        have : Real.log c * (z ^ 3 * z ^ 3) ≤ c * (z ^ 3 * z ^ 3) :=
          mul_le_mul_of_nonneg_right hlogc (by positivity)
        have e : c * (z ^ 3 * z ^ 3) = z ^ 3 := by rw [← mul_assoc, ecz, one_mul]
        linarith only [this, e]
      have a4 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ T1 * m0 ^ 2)
      nlinarith only [a1, a2, a4]
    have t2 : z ^ 4 * k ^ (1 / 3 : ℝ) ≤ z ^ 3 := by
      have : z ^ 4 * k ^ (1 / 3 : ℝ) ≤ z ^ 4 * Z := mul_le_mul_of_nonneg_left hk13 (by positivity)
      have e : z ^ 4 * Z = z ^ 3 := by
        have : z ^ 4 * Z = z ^ 3 * (Z * z) := by ring
        rw [this, eZz, mul_one]
      linarith only [this, e]
    have t3 : z ^ 5 * k ^ (2 / 3 : ℝ) ≤ z ^ 3 := by
      have : z ^ 5 * k ^ (2 / 3 : ℝ) ≤ z ^ 5 * Z ^ 2 := mul_le_mul_of_nonneg_left hk23 (by positivity)
      have e : z ^ 5 * Z ^ 2 = z ^ 3 := by
        have : z ^ 5 * Z ^ 2 = z ^ 3 * (Z * z) ^ 2 := by ring
        rw [this, eZz]; ring
      linarith only [this, e]
    have t4 : z ^ 6 * k ≤ z ^ 3 := by
      have : z ^ 6 * k ≤ z ^ 6 * c := mul_le_mul_of_nonneg_left hkc (by positivity)
      have e : z ^ 6 * c = z ^ 3 := by
        have : z ^ 6 * c = z ^ 3 * (c * z ^ 3) := by ring
        rw [this, ecz, mul_one]
      linarith only [this, e]
    have h5 : (T1 * m0 ^ 2 + 3) * z ^ 3 ≤ (T1 * m0 ^ 2 + 3) * ℓ :=
      mul_le_mul_of_nonneg_left hz3 (by positivity)
    nlinarith only [t1, t2, t3, t4, h5]

/-- **The height comparison, upper half** (`S1h`): `cosh(2πη_k) - 1 - (cosh(2πη_II(χ̃_k)) - 1) ≤ C c⁻¹ log c`
for `N_split < 2k`, `k ≤ N_split` (same hypotheses as `coshm1_ge_II`). -/
theorem coshm1Of_le_II (D : UpperDatum) :
    ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
      2 * P.Cbuf + 8 ≤ P.CI → ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
        Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
        coshm1Of D P c k - coshm1II P c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) ≤ C * (c ^ (-1 : ℝ) * Real.log c) := by
  obtain ⟨Q, B3, B4, rW, hQ, hB3, hB4, hrW, hrW1, Cσ, hCσ, hfacts⟩ := mid_factsOf D
  have hkt := kTip_pos
  refine ⟨min (kTip / 10) (kTip * (rW / 8) ^ (3 / 2 : ℝ)), lt_min (by positivity) (by positivity),
    fun ν => 3 / (B3 * ((ν / 3) ^ (1 / 3 : ℝ)) ^ 2), fun P hνP hKP hCIP => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνP.trans (min_le_left _ _)
  have hu : (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ rW / 8 := by
    have h1 : P.ν0 / kTip ≤ (rW / 8) ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hkt]; have := hνP.trans (min_le_right _ _); linarith
    calc (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ ((rW / 8) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by have := P.ν0_pos; positivity) h1 (by norm_num)
      _ = rW / 8 := by rw [← Real.rpow_mul (by positivity)]; norm_num
  have hν2 : (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ 1 / 8 := by linarith only [hu, hrW1]
  have hsm : 4 * (P.ν0 / kTip) ^ (2 / 3 : ℝ) < rW := by linarith only [hu, hrW]
  obtain ⟨U0, T0, E1, c1s, hU0, hT0, hE1, hc1s, hsite⟩ := site_inputsOf D.toOuterTipDatum P.toCutoffParams hν hν2
  obtain ⟨c1a, hc1a, hf⟩ := hfacts P.toCutoffParams hν hsm
  have hν0 := P.ν0_pos
  have hK := P.Kδ_pos
  have hCb := P.one_le_Cbuf
  have hCI0 : 0 < P.CI := by linarith
  obtain ⟨A1, A2, hA1, hA2, hS12⟩ := S12_upper (t0 := P.ν0 / 3) (T1 := Cσ * P.Kδ) (by positivity) (by positivity)
  set ε0 : ℝ := min (1 / 2) (min (1 / (8 * Q + 1)) (min (1 / (4 * T0 + 1)) (1 / (4 * U0 * T0 + 1)))) with hε0
  have hε00 : 0 < ε0 := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨c1z, hc1z, hz⟩ := exists_rpow_neg_le (p := 1 / 3) (ε := ε0) (by norm_num) hε00
  refine ⟨2 + 2 * (2 + 2 * P.CI * A1 + P.CI * A2), max (max (max c1s c1a) (max c1z ((8 * P.Kδ) ^ 2 + 1))) (max (Real.exp 1 + 1) (3 * ((P.n0 : ℝ) + 1) / P.ν0)),
    by positivity, ?_, fun c hc k h2k hkN => ?_⟩
  · exact le_trans hc1s ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcs, hca⟩, hcz, hc8⟩, hcE, hcn⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (8 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  obtain ⟨hk2, hkc, hxi, hxr, hu1, hτ, hε, hτl⟩ := hsite c hcs k h2k hkN
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hn0 : ¬ k ≤ P.n0 := by
    intro h
    have h3 : 3 * ((P.n0 : ℝ) + 1) ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcn; linarith
    have : (k : ℝ) ≤ P.n0 := by exact_mod_cast h
    nlinarith only [hkc, h3, this]
  have hlog1 : 1 ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc0]; linarith
  set zc : ℝ := c ^ (-(1 / 3) : ℝ) with hzc
  have hzc0 : 0 < zc := Real.rpow_pos_of_pos hc0 _
  have hzcε : zc ≤ ε0 := hz c hcz
  have hzc12 : zc ≤ 1 / 2 := hzcε.trans (min_le_left _ _)
  have hzc1 : zc ≤ 1 := by linarith
  have hzcQ : zc ≤ 1 / (8 * Q + 1) := hzcε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hzcT : zc ≤ 1 / (4 * T0 + 1) :=
    hzcε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hzcU : zc ≤ 1 / (4 * U0 * T0 + 1) :=
    hzcε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have e1 : c ^ (-1 : ℝ) = zc ^ 3 := rpow_eq_pow hc0.le _ 3 _ (by norm_num)
  have e2 : c ^ (-(2 / 3) : ℝ) = zc ^ 2 := rpow_eq_pow hc0.le _ 2 _ (by norm_num)
  have e3 : c ^ (-3 : ℝ) = zc ^ 9 := rpow_eq_pow hc0.le _ 9 _ (by norm_num)
  have e4 : c⁻¹ = zc ^ 3 := by rw [← e1, Real.rpow_neg_one]
  set ℓ : ℝ := c ^ (-1 : ℝ) * Real.log c with hℓ
  have hℓ3 : zc ^ 3 ≤ ℓ := by
    rw [hℓ, e1]; nlinarith only [hlog1, pow_pos hzc0 3]
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (pow_pos hzc0 3) hℓ3
  have hℓ2 : ℓ ≤ 3 * zc ^ 2 := by
    have := log_zc_le hc0
    rw [← hzc] at this
    rw [hℓ, e1]
    nlinarith only [this, hzc0]
  have hℓ1 : ℓ ≤ 1 := by
    have : zc ^ 2 ≤ 1 / 4 := by nlinarith only [hzc0, hzc12]
    linarith only [hℓ2, this]
  obtain ⟨⟨hxi', hxW⟩, ⟨hτr0, hτru⟩, hq, hAlo, hAhi⟩ := hf c hca k hk2 hkN
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδ4 := delta_le_quarter P.toCutoffParams hc8
  obtain ⟨hR0, hR2, -⟩ := Rdel_facts hxi hδ0 hδ4
  set x := chiTildeOf D.toOuterTipDatum P.toCutoffParams c k with hxdef
  set R := Rdel (delta P.toCutoffParams c) x with hRdef
  set A : ℝ := 2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c (aOfX x) * |airyZero k| with hA
  set zk : ℝ := (k : ℝ) ^ (1 / 3 : ℝ) with hzk
  have hzk0 : 0 < zk := Real.rpow_pos_of_pos hk0 _
  set g : ℝ := zc * zk with hg
  have hg0 : 0 < g := mul_pos hzc0 hzk0
  have hg3 : g ^ 3 = zc ^ 3 * (k : ℝ) := by
    have : zk ^ 3 = k := by
      rw [← rpow_eq_pow hk0.le (1 / 3 : ℝ) 3 1 (by norm_num), Real.rpow_one]
    rw [hg, mul_pow, this]
  have hkc' : (k : ℝ) ≤ c := by
    have := (Nat.cast_le (α := ℝ)).mpr hkN
    have h2 : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    have h3 : P.ν0 * c ≤ c := by have := P.ν0_lt_one; nlinarith only [this, hc0]
    linarith only [this, h2, h3]
  have hg1 : g ≤ 1 := by
    have h4 : zc ^ 3 * c = 1 := by rw [← e4, inv_mul_cancel₀ hc0.ne']
    have h5 : g ^ 3 ≤ 1 := by rw [hg3]; nlinarith only [hkc', h4, pow_pos hzc0 3]
    by_contra h6; push Not at h6
    have : 1 < g ^ 3 := one_lt_pow₀ h6 (by norm_num)
    linarith
  set g0 : ℝ := (P.ν0 / 3) ^ (1 / 3 : ℝ) with hg0def
  have hg00 : 0 < g0 := Real.rpow_pos_of_pos (by positivity) _
  have hg03 : g0 ^ 3 = P.ν0 / 3 := by
    rw [hg0def, ← rpow_eq_pow (by positivity) (1 / 3 : ℝ) 3 1 (by norm_num), Real.rpow_one]
  have hgg0 : g0 ≤ g := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hg0.le ?_
    rw [hg03, hg3]
    have h4 : zc ^ 3 * c = 1 := by rw [← e4, inv_mul_cancel₀ hc0.ne']
    have h5 := mul_le_mul_of_nonneg_left hkc (pow_pos hzc0 3).le
    have h6 : zc ^ 3 * (P.ν0 / 3 * c) = P.ν0 / 3 * (zc ^ 3 * c) := by ring
    rw [h6, h4, mul_one] at h5
    exact h5
  have hAlo' : 3 * Real.log c ≤ A := by
    have h1 : B3 * (P.Kδ * Real.log c) * g ^ 2 ≤ A := hAlo
    have h2 : 3 ≤ B3 * P.Kδ * g0 ^ 2 := by
      have h5 : 3 / (B3 * g0 ^ 2) ≤ P.Kδ := hKP
      rw [div_le_iff₀ (by positivity)] at h5; linarith only [h5]
    have h3 : g0 ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ hg00.le hgg0 2
    have h4 : 3 ≤ B3 * P.Kδ * g ^ 2 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have hl0 : 0 ≤ Real.log c := Real.log_nonneg hc1'.le
    nlinarith only [h1, h4, hl0]
  have hex : Real.exp (-A) ≤ zc ^ 9 := by
    calc Real.exp (-A) ≤ Real.exp (Real.log c * (-3)) := Real.exp_le_exp.mpr (by linarith only [hAlo'])
      _ = c ^ (-3 : ℝ) := by rw [Real.rpow_def_of_pos hc0]
      _ = zc ^ 9 := e3
  have hex0 : 0 < Real.exp (-A) := Real.exp_pos _
  set Θ : ℝ := 1 - Real.exp (-A) with hΘ
  have hθ' : Q * zc ^ 9 ≤ ℓ := by
    have h1 : Q * zc ≤ 1 / 8 := by
      have : zc * (8 * Q + 1) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hzcQ; linarith only [hzcQ]
      nlinarith only [this, hzc0, hQ]
    have h2 : zc ^ 6 ≤ zc := by
      have : zc ^ 6 = zc * zc ^ 5 := by ring
      have h5 : zc ^ 5 ≤ 1 := pow_le_one₀ hzc0.le hzc1
      rw [this]; nlinarith only [h5, hzc0]
    have : Q * zc ^ 9 = zc ^ 3 * (Q * zc ^ 6) := by ring
    rw [this]
    have h3 : Q * zc ^ 6 ≤ Q * zc := mul_le_mul_of_nonneg_left h2 hQ.le
    nlinarith only [h1, h3, hℓ3, pow_pos hzc0 3]
  have hq' : |qSubOf D P.toCutoffParams c x| ≤ Q * zc ^ 9 * R := by
    refine hq.trans ?_
    have h1 : g ^ 2 ≤ 1 := by nlinarith only [hg1, hg0]
    have h2 : Q * g ^ 2 * Real.exp (-A) ≤ Q * 1 * zc ^ 9 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left h1 hQ.le) hex hex0.le (by positivity)
      linarith only [this]
    have := mul_le_mul_of_nonneg_right h2 hR0.le
    simpa using this
  -- the factor Υ
  have ha1 : 0 < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
  have hlt := UpperE1.abs_airyZero_lt hk2
  have hak : 0 < |airyZero k| := lt_trans ha1 hlt
  set u : ℝ := |airyZero 1| / |airyZero k| with hudef
  have hu0 : 0 < u := by positivity
  have hu1' : u < 1 := by rw [hudef, div_lt_one hak]; exact hlt
  set ε : ℝ := epsTip c x with hεdef
  have hε0' : 0 ≤ ε := epsTip_nonneg hxi hc0
  have huU : u ≤ U0 * zc ^ 2 := by rw [← e2]; exact hu1
  have hzc3 : zc ^ 3 ≤ zc := by
    have : zc ^ 3 = zc * zc ^ 2 := by ring
    have h5 : zc ^ 2 ≤ 1 := pow_le_one₀ hzc0.le hzc1
    rw [this]; nlinarith only [h5, hzc0]
  have ht0 : 0 ≤ T0 * zc ^ 3 := by positivity
  have ht4 : T0 * zc ^ 3 ≤ 1 / 4 := by
    have h1 : T0 * zc ≤ 1 / 4 := by
      have : zc * (4 * T0 + 1) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hzcT; linarith only [hzcT]
      nlinarith only [this, hzc0, hT0]
    nlinarith only [mul_le_mul_of_nonneg_left hzc3 hT0.le, h1]
  have hut : u * (T0 * zc ^ 3) ≤ 1 / 4 := by nlinarith only [hu1', ht4, ht0, hu0]
  have hτ' : lam c * (|airyZero k| / kappaComb) * (1 - T0 * zc ^ 3) ≤ langerTau x := by
    rw [← e4]; exact hτl
  have hΥ := upsilon_upper hc0 hxi hk2 ht0 (by linarith only [ht4]) hτ' hut
  have hΥ0 : 0 ≤ Upsilon c x k := by
    unfold Upsilon
    exact mul_nonneg (by rw [sub_nonneg, div_le_one hak]; exact hlt.le) (Real.exp_pos _).le
  have hηℓ : 4 * (u * (T0 * zc ^ 3)) ≤ ℓ := by
    have h1 : u * (T0 * zc ^ 3) ≤ U0 * zc ^ 2 * (T0 * zc ^ 3) := mul_le_mul_of_nonneg_right huU ht0
    have e : 4 * (U0 * zc ^ 2 * (T0 * zc ^ 3)) = (4 * U0 * T0 * zc) * zc ^ 4 := by ring
    have h2 : 4 * U0 * T0 * zc ≤ 1 := by
      have : zc * (4 * U0 * T0 + 1) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hzcU; linarith only [hzcU]
      nlinarith only [this, hzc0, hU0, hT0, mul_pos hU0 hT0]
    have h4 : zc ^ 4 ≤ zc ^ 3 := by
      have : zc ^ 4 = zc * zc ^ 3 := by ring
      have h5 : zc ^ 3 ≤ 1 := pow_le_one₀ hzc0.le hzc1
      rw [this]; nlinarith only [h5, pow_pos hzc0 3, hzc1]
    have h5 : (4 * U0 * T0 * zc) * zc ^ 4 ≤ 1 * zc ^ 4 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith only [h1, e, h5, h4, hℓ3]
  have hη0 : 0 ≤ 4 * (u * (T0 * zc ^ 3)) := by positivity
  -- S1, S2
  have hτreg0 : 0 ≤ tauReg P.toCutoffParams c (aOfX x) := hτr0.le
  have hexp1 : Real.exp 1 ≤ c := by linarith
  obtain ⟨hS1, hS2⟩ := hS12 c k (tauReg P.toCutoffParams c (aOfX x)) hexp1 hk1 hkc hkc' hτreg0
    (by have := hτru; calc _ ≤ _ := this
                           _ = _ := by ring)
  have hS10 : 0 ≤ (k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
      lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c := by
    have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
    have := Real.rpow_pos_of_pos hk0 (-2 : ℝ)
    have := Real.rpow_pos_of_pos hk0 (-(2 / 3) : ℝ)
    have := Real.rpow_pos_of_pos hk0 (-(1 / 3) : ℝ)
    positivity
  -- assemble
  have hcosh := coshm1Of_mid_eq D P c k hn0 hkN
  rw [← hxdef] at hcosh
  rw [← hRdef, ← hA, ← hΘ] at hcosh
  unfold coshm1II
  rw [← hRdef, ← hεdef]
  rw [hcosh]
  have hfin := height_alg_up (R := R) (Υ := Upsilon c x k) (ε := ε) (η := 4 * (u * (T0 * zc ^ 3))) (Θ := Θ)
    (q := qSubOf D P.toCutoffParams c x) (CI := P.CI) (ℓ := ℓ) (θ' := Q * zc ^ 9) hR0.le (hR2.trans (by
      have : (√2 : ℝ) < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      exact this.le)) hCI0.le hℓ0.le hℓ1 hε0' hΥ hΥ0 hη0 hηℓ (by rw [hΘ]; linarith only [hex0]) hq' hθ' (by positivity) hS1 hS10 hS2 hA1 hA2
  have hcb : 0 ≤ P.Cbuf * R * c ^ (-1 : ℝ) * Real.log c := by
    have : 0 ≤ Real.log c := Real.log_nonneg hc1'.le
    have := Real.rpow_pos_of_pos hc0 (-1 : ℝ)
    positivity
  linarith only [hfin, hcb]

/-- **The height comparison, upper half** (Virasoro specialisation). -/
theorem coshm1_le_II :
    ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
      2 * P.Cbuf + 8 ≤ P.CI → ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
        Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
        coshm1 P c k - coshm1II P c (chiTilde P.toCutoffParams c k) ≤ C * (c ^ (-1 : ℝ) * Real.log c) := by
  obtain ⟨νs, hνs, Km, h⟩ := coshm1Of_le_II virasoroUpperDatum
  refine ⟨min νs (kTip / 10), lt_min hνs (by have := kTip_pos; positivity), Km, fun P hν hK hCI => ?_⟩
  obtain ⟨C, c1, hC, hc1, hc⟩ := h P (hν.trans (min_le_left _ _)) hK hCI
  obtain ⟨c1m, hc1m, hm⟩ := mid_point P.toCutoffParams (hν.trans (min_le_right _ _))
  refine ⟨C, max (max c1 c1m) (6 / P.ν0), hC, le_trans hc1 ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hcc k h2k hkN => ?_⟩
  have hc1' : c1 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hcc
  have hcm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hcc
  have hc6 : 6 / P.ν0 ≤ c := (le_max_right _ _).trans hcc
  have hc0 : 0 < c := by linarith
  have hk2 : 2 ≤ k := by
    have hν0 := P.ν0_pos
    have h3 : 6 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc6; linarith
    have h1 : P.ν0 * c < (Nsplit P.toCutoffParams c : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((Nsplit P.toCutoffParams c : ℕ) : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast h2k
    have : (2 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hsh : xiStar ≤ chiSh P.toCutoffParams c (k : ℝ) :=
    (chiSh_spec_half P.toCutoffParams hc0 (by linarith)).1.le
  have hct : xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) := (hm c hcm k hk2 hkN).1.le
  have h1 := hc c hc1' k h2k hkN
  rw [virasoroUpperDatum_toOuterTipDatum, chiTildeOf_virasoro P.toCutoffParams c (k : ℝ) hsh,
    coshm1Of_virasoro_mid P c hsh hct] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.upsilon_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upsilon_upper

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.height_alg_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms height_alg_up

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.S12_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S12_upper

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.coshm1_le_II' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coshm1_le_II

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
