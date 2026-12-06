module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNegPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOrd

/-!
# FIVE-U assembly A4, Mid cells (far): the remainder `Erem` is absorbed by `amp · C_I Z`

With `a = n^{1/3}`, `b = c^{1/3}`, `L = log c`: `n^{2/3} ≤ v ≤ K_v n^{2/3}`, `k_t b^{-2} L ≤ τ ≤ K_t b^{-2} L`, `C_pre ≤ C_p`,
`amp ≥ K_amp b³ a^{-3}`, `a ≤ b`, `b ≥ b_0`: every piece of `Erem` is `≤ K amp Z_i` (`Z₁ = b^{-2}τ a^{-2}`, `Z₂ = b^{-4} a`,
`Z₃ = b^{-5} a²`, `Z₄ = b^{-6} a³`, the absolute buffer of `coshm1`), with the exponential piece handled by `exp_pow_le`.
`erem_far`: `Erem ≤ amp C_I Z/4` once `C_I ≥ C_I^*(P_0)`.  Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBud

open UpperA4MidOrd UpperA4MidNegPt

lemma rpow_half_le {a v : ℝ} (ha : 0 < a) (hv : a ^ 2 ≤ v) (k : ℕ) :
    v ^ (-(k / 2 : ℝ)) ≤ a⁻¹ ^ k := by
  have h1 : v ^ (-(k / 2 : ℝ)) ≤ (a ^ 2) ^ (-(k / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hv (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  refine h1.trans (le_of_eq ?_)
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
  have : ((2 : ℕ) : ℝ) * -((k : ℝ) / 2) = -(k : ℝ) := by push_cast; ring
  rw [this, Real.rpow_neg ha.le, Real.rpow_natCast, inv_pow]

lemma sqrt_one_add_le {a v Kv : ℝ} (ha : 1 ≤ a) (hv : v ≤ Kv * a ^ 2) (hv0 : 0 ≤ v) (hK : 0 ≤ Kv) :
    (1 + v) ^ (1 / 2 : ℝ) ≤ (1 + Kv) ^ (1 / 2 : ℝ) * a := by
  have h1 : 1 + v ≤ (1 + Kv) * a ^ 2 := by nlinarith only [hv, ha, hK]
  have h2 : (1 + v) ^ (1 / 2 : ℝ) ≤ ((1 + Kv) * a ^ 2) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) h1 (by norm_num)
  refine h2.trans (le_of_eq ?_)
  rw [Real.mul_rpow (by linarith) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul (by linarith)]
  norm_num

/-- `L² ≤ 36 b` for `L = log (b³)`, `b ≥ 1`. -/
lemma log_sq_le {b : ℝ} (hb : 1 ≤ b) : Real.log (b ^ 3) ^ 2 ≤ 36 * b := by
  have hb0 : 0 < b := by linarith
  have h := Real.log_le_rpow_div hb0.le (show (0 : ℝ) < 1 / 2 by norm_num)
  have hl : Real.log (b ^ 3) = 3 * Real.log b := by rw [Real.log_pow]; norm_num
  rw [hl]
  have h2 : Real.log b ≤ 2 * b ^ (1 / 2 : ℝ) := by
    have : Real.log b ≤ b ^ (1 / 2 : ℝ) / (1 / 2) := h
    linarith
  have hs : (b ^ (1 / 2 : ℝ)) ^ 2 = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]; norm_num
  have hlog0 : 0 ≤ Real.log b := Real.log_nonneg hb
  nlinarith only [h2, hs, hlog0, Real.rpow_nonneg hb0.le (1 / 2 : ℝ)]


/-- **The far remainder against the absolute buffer.**  All pieces of `Erem` are `≤ M · amp · Z_i`. -/
theorem erem_far_core {a b L τ v amp CI Cp C4 Cs Kc CE Kv kt Kt Kamp : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hL1 : 1 ≤ L) (hL2 : L ^ 2 ≤ 36 * b)
    (hv1 : a ^ 2 ≤ v) (hv2 : v ≤ Kv * a ^ 2) (hKv : 0 ≤ Kv)
    (hτ0 : kt * (b⁻¹ ^ 2 * L) ≤ τ) (hτ1 : τ ≤ Kt * (b⁻¹ ^ 2 * L)) (hkt : 0 < kt) (_hKt : 0 ≤ Kt)
    (hamp : Kamp * (b ^ 3 * a⁻¹ ^ 3) ≤ amp) (hKamp : 0 < Kamp)
    (hCp : 0 ≤ Cp) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cs) (hKc : 0 ≤ Kc) (hCE : 0 ≤ CE)
    (hCI : (Cp * C4 + 36 * Cp * C4 * Kt ^ 2 + Cs * C4 + Kc * (1 + Kv) ^ (1 / 2 : ℝ) + 2 * CE +
      CE * (1 + Kv) ^ (1 / 2 : ℝ) * (1 + 6 / (2 ^ (2 / 3 : ℝ) * kt) ^ 3)) / Kamp ≤ CI / 4) :
    Cp * b * (C4 * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2) : ℝ))) + Cs * C4 * b⁻¹ / v +
        Kc * b⁻¹ ^ 5 * (1 + v) ^ (1 / 2 : ℝ) +
        CE * (b⁻¹ ^ 2 * (1 + v) ^ (-(1 / 2) : ℝ) + b⁻¹ ^ 3 +
          b⁻¹ ^ 4 * L * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) ≤
      amp * (CI * (b⁻¹ ^ 2 * τ * a⁻¹ ^ 2 + b⁻¹ ^ 4 * a + b⁻¹ ^ 5 * a ^ 2 + b⁻¹ ^ 6 * a ^ 3) / 4) := by
  have ha0 : 0 < a := by linarith
  have hb1 : 1 ≤ b := le_trans ha hab
  have hb0 : 0 < b := by linarith
  have hv0 : 0 < v := by nlinarith only [hv1, ha]
  have hτ0' : 0 < τ := lt_of_lt_of_le (by positivity) hτ0
  have hamp0 : 0 ≤ amp := le_trans (by positivity) hamp
  have hbi : 0 < b⁻¹ := inv_pos.2 hb0
  have hai : 0 < a⁻¹ := inv_pos.2 ha0
  set Ks : ℝ := (1 + Kv) ^ (1 / 2 : ℝ) with hKs
  have hKs0 : 0 ≤ Ks := Real.rpow_nonneg (by linarith) _
  -- v-powers
  have e52 : v ^ (-(5 / 2) : ℝ) ≤ a⁻¹ ^ 5 := by
    have := rpow_half_le ha0 hv1 5; norm_num at this; rw [inv_pow]; exact this
  have e32 : v ^ (-(3 / 2) : ℝ) ≤ a⁻¹ ^ 3 := by
    have := rpow_half_le ha0 hv1 3; norm_num at this; rw [inv_pow]; exact this
  have e12 : (1 + v) ^ (-(1 / 2) : ℝ) ≤ a⁻¹ := by
    have h1 : (1 + v) ^ (-(1 / 2) : ℝ) ≤ v ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hv0 (by linarith) (by norm_num)
    have := rpow_half_le ha0 hv1 1; norm_num at this
    exact h1.trans this
  have es : (1 + v) ^ (1 / 2 : ℝ) ≤ Ks * a := sqrt_one_add_le ha hv2 hv0.le hKv
  have ev : v⁻¹ ≤ a⁻¹ ^ 2 := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) hv1
  -- amp Z_i
  have hZ1 : Kamp * (b * τ * a⁻¹ ^ 5) ≤ amp * (b⁻¹ ^ 2 * τ * a⁻¹ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hamp (show 0 ≤ b⁻¹ ^ 2 * τ * a⁻¹ ^ 2 by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hZ2 : Kamp * (b⁻¹ * a⁻¹ ^ 2) ≤ amp * (b⁻¹ ^ 4 * a) := by
    have := mul_le_mul_of_nonneg_right hamp (show 0 ≤ b⁻¹ ^ 4 * a by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hZ3 : Kamp * (b⁻¹ ^ 2 * a⁻¹) ≤ amp * (b⁻¹ ^ 5 * a ^ 2) := by
    have := mul_le_mul_of_nonneg_right hamp (show 0 ≤ b⁻¹ ^ 5 * a ^ 2 by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hZ4 : Kamp * b⁻¹ ^ 3 ≤ amp * (b⁻¹ ^ 6 * a ^ 3) := by
    have := mul_le_mul_of_nonneg_right hamp (show 0 ≤ b⁻¹ ^ 6 * a ^ 3 by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  -- pieces
  have P1 : Cp * b * (C4 * (τ * v ^ (-(5 / 2) : ℝ))) ≤ Cp * C4 / Kamp * (amp * (b⁻¹ ^ 2 * τ * a⁻¹ ^ 2)) := by
    have h1 : Cp * b * (C4 * (τ * v ^ (-(5 / 2) : ℝ))) ≤ Cp * C4 * (b * τ * a⁻¹ ^ 5) := by
      have : τ * v ^ (-(5 / 2) : ℝ) ≤ τ * a⁻¹ ^ 5 := mul_le_mul_of_nonneg_left e52 hτ0'.le
      have h2 := mul_le_mul_of_nonneg_left this (mul_nonneg hCp hb0.le)
      have h2' := mul_le_mul_of_nonneg_left h2 hC4
      calc Cp * b * (C4 * (τ * v ^ (-(5 / 2) : ℝ))) = C4 * (Cp * b * (τ * v ^ (-(5 / 2) : ℝ))) := by ring
        _ ≤ C4 * (Cp * b * (τ * a⁻¹ ^ 5)) := h2'
        _ = _ := by ring
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left hZ1 (show 0 ≤ Cp * C4 / Kamp by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have P2 : Cp * b * (C4 * (τ ^ 2 * v ^ (-(3 / 2) : ℝ))) ≤
      36 * Cp * C4 * Kt ^ 2 / Kamp * (amp * (b⁻¹ ^ 5 * a ^ 2)) := by
    have hτ2 : τ ^ 2 ≤ Kt ^ 2 * (b⁻¹ ^ 4 * L ^ 2) := by
      have : τ ^ 2 ≤ (Kt * (b⁻¹ ^ 2 * L)) ^ 2 := pow_le_pow_left₀ hτ0'.le hτ1 2
      calc τ ^ 2 ≤ _ := this
        _ = _ := by ring
    have h1 : b * τ ^ 2 * a⁻¹ ^ 3 ≤ 36 * Kt ^ 2 * (b⁻¹ ^ 2 * a⁻¹) := by
      have h2 : b * τ ^ 2 ≤ b * (Kt ^ 2 * (b⁻¹ ^ 4 * L ^ 2)) := mul_le_mul_of_nonneg_left hτ2 hb0.le
      have h3 : b * (Kt ^ 2 * (b⁻¹ ^ 4 * L ^ 2)) ≤ b * (Kt ^ 2 * (b⁻¹ ^ 4 * (36 * b))) := by
        apply mul_le_mul_of_nonneg_left _ hb0.le
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left hL2 (by positivity)
      have h4 : b * (Kt ^ 2 * (b⁻¹ ^ 4 * (36 * b))) = 36 * Kt ^ 2 * b⁻¹ ^ 2 := by field_simp
      have h5 : a⁻¹ ^ 3 ≤ a⁻¹ := by
        have : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
        nlinarith only [this, hai, pow_nonneg hai.le 2]
      calc b * τ ^ 2 * a⁻¹ ^ 3 ≤ (36 * Kt ^ 2 * b⁻¹ ^ 2) * a⁻¹ ^ 3 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); linarith only [h2, h3, h4]
        _ ≤ (36 * Kt ^ 2 * b⁻¹ ^ 2) * a⁻¹ := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by ring
    have h2 : Cp * b * (C4 * (τ ^ 2 * v ^ (-(3 / 2) : ℝ))) ≤ Cp * C4 * (b * τ ^ 2 * a⁻¹ ^ 3) := by
      have : τ ^ 2 * v ^ (-(3 / 2) : ℝ) ≤ τ ^ 2 * a⁻¹ ^ 3 := mul_le_mul_of_nonneg_left e32 (sq_nonneg _)
      have h6 := mul_le_mul_of_nonneg_left this (mul_nonneg hCp hb0.le)
      have h6' := mul_le_mul_of_nonneg_left h6 hC4
      calc Cp * b * (C4 * (τ ^ 2 * v ^ (-(3 / 2) : ℝ))) = C4 * (Cp * b * (τ ^ 2 * v ^ (-(3 / 2) : ℝ))) := by ring
        _ ≤ C4 * (Cp * b * (τ ^ 2 * a⁻¹ ^ 3)) := h6'
        _ = _ := by ring
    have h3 : Cp * C4 * (b * τ ^ 2 * a⁻¹ ^ 3) ≤ Cp * C4 * (36 * Kt ^ 2 * (b⁻¹ ^ 2 * a⁻¹)) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hCp hC4)
    -- b⁻² a⁻¹ ≤ amp Z3 / Kamp ; the bound is already of the Z3 shape with b⁻⁵a² ≥ b⁻²a⁻¹·(b⁻³ a³) ... use hZ3
    refine h2.trans (h3.trans ?_)
    have := mul_le_mul_of_nonneg_left hZ3 (show 0 ≤ 36 * Cp * C4 * Kt ^ 2 / Kamp by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have P3 : Cs * C4 * b⁻¹ / v ≤ Cs * C4 / Kamp * (amp * (b⁻¹ ^ 4 * a)) := by
    have h1 : Cs * C4 * b⁻¹ / v ≤ Cs * C4 * (b⁻¹ * a⁻¹ ^ 2) := by
      rw [div_eq_mul_inv]
      have : b⁻¹ * v⁻¹ ≤ b⁻¹ * a⁻¹ ^ 2 := mul_le_mul_of_nonneg_left ev hbi.le
      nlinarith only [this, mul_nonneg hCs hC4]
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left hZ2 (show 0 ≤ Cs * C4 / Kamp by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have P4 : Kc * b⁻¹ ^ 5 * (1 + v) ^ (1 / 2 : ℝ) ≤ Kc * Ks / Kamp * (amp * (b⁻¹ ^ 5 * a ^ 2)) := by
    have h1 : Kc * b⁻¹ ^ 5 * (1 + v) ^ (1 / 2 : ℝ) ≤ Kc * Ks * (b⁻¹ ^ 2 * a⁻¹) := by
      have h2 : Kc * b⁻¹ ^ 5 * (1 + v) ^ (1 / 2 : ℝ) ≤ Kc * b⁻¹ ^ 5 * (Ks * a) :=
        mul_le_mul_of_nonneg_left es (by positivity)
      refine h2.trans ?_
      -- b⁻⁵ a ≤ b⁻² a⁻¹  ⟸ a² ≤ b³
      have hb3 : a ^ 2 ≤ b ^ 3 := by nlinarith only [hab, ha, hb1, mul_le_mul hab hab ha0.le hb0.le]
      have : b⁻¹ ^ 5 * a ≤ b⁻¹ ^ 2 * a⁻¹ := by
        rw [← sub_nonneg]
        have e : b⁻¹ ^ 2 * a⁻¹ - b⁻¹ ^ 5 * a = (b ^ 3 - a ^ 2) / (b ^ 5 * a) := by field_simp
        rw [e]; exact div_nonneg (by linarith) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left this (show 0 ≤ Kc * Ks by positivity)
      nlinarith only [h3]
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left hZ3 (show 0 ≤ Kc * Ks / Kamp by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have P5 : CE * (b⁻¹ ^ 2 * (1 + v) ^ (-(1 / 2) : ℝ)) ≤ CE / Kamp * (amp * (b⁻¹ ^ 5 * a ^ 2)) := by
    have h1 : CE * (b⁻¹ ^ 2 * (1 + v) ^ (-(1 / 2) : ℝ)) ≤ CE * (b⁻¹ ^ 2 * a⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e12 (by positivity)) hCE
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left hZ3 (show 0 ≤ CE / Kamp by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have P6 : CE * b⁻¹ ^ 3 ≤ CE / Kamp * (amp * (b⁻¹ ^ 6 * a ^ 3)) := by
    have := mul_le_mul_of_nonneg_left hZ4 (show 0 ≤ CE / Kamp by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have P7 : CE * (b⁻¹ ^ 4 * L * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) ≤
      CE * Ks * (1 + 6 / (2 ^ (2 / 3 : ℝ) * kt) ^ 3) / Kamp * (amp * (b⁻¹ ^ 4 * a)) := by
    set κ' : ℝ := 2 ^ (2 / 3 : ℝ) * kt with hκ'
    have hκ'0 : 0 < κ' := by positivity
    have hA : κ' * ((a / b) ^ 2 * L) ≤ 2 ^ (2 / 3 : ℝ) * τ * v := by
      have h1 : kt * (b⁻¹ ^ 2 * L) * a ^ 2 ≤ τ * v := mul_le_mul hτ0 hv1 (by positivity) hτ0'.le
      have h2 : 2 ^ (2 / 3 : ℝ) * (kt * (b⁻¹ ^ 2 * L) * a ^ 2) ≤ 2 ^ (2 / 3 : ℝ) * (τ * v) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have e : κ' * ((a / b) ^ 2 * L) = 2 ^ (2 / 3 : ℝ) * (kt * (b⁻¹ ^ 2 * L) * a ^ 2) := by
        rw [hκ']; field_simp
      rw [e]; linarith only [h2]
    have hexp : Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) ≤ Real.exp (-(κ' * ((a / b) ^ 2 * L))) :=
      Real.exp_le_exp.2 (by linarith only [hA])
    have hkey := exp_pow_le (κ := κ') (A := a / b) (L := L) hκ'0 (by positivity) hL1
    have h1 : CE * (b⁻¹ ^ 4 * L * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) ≤
        CE * Ks * (b⁻¹ * a⁻¹ ^ 2) * ((a / b) ^ 3 * L * Real.exp (-(κ' * ((a / b) ^ 2 * L)))) := by
      have hs : 0 ≤ (1 + v) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
      have hE0 : 0 ≤ Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) := (Real.exp_pos _).le
      have h2 : (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) ≤
          (Ks * a) * Real.exp (-(κ' * ((a / b) ^ 2 * L))) := mul_le_mul es hexp hE0 (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ CE * (b⁻¹ ^ 4 * L) by positivity)
      refine le_trans (le_of_eq (by ring)) (h3.trans (le_of_eq ?_))
      field_simp
    have h2 : (a / b) ^ 3 * L * Real.exp (-(κ' * ((a / b) ^ 2 * L))) ≤ 1 + 6 / κ' ^ 3 := by
      have := hkey
      calc (a / b) ^ 3 * L * Real.exp (-(κ' * ((a / b) ^ 2 * L))) = _ := rfl
        _ ≤ _ := this
    have h3 : CE * Ks * (b⁻¹ * a⁻¹ ^ 2) * ((a / b) ^ 3 * L * Real.exp (-(κ' * ((a / b) ^ 2 * L)))) ≤
        CE * Ks * (b⁻¹ * a⁻¹ ^ 2) * (1 + 6 / κ' ^ 3) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    refine h1.trans (h3.trans ?_)
    have := mul_le_mul_of_nonneg_left hZ2 (show 0 ≤ CE * Ks * (1 + 6 / κ' ^ 3) / Kamp by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  -- assemble
  set Z1 := amp * (b⁻¹ ^ 2 * τ * a⁻¹ ^ 2)
  set Z2 := amp * (b⁻¹ ^ 4 * a)
  set Z3 := amp * (b⁻¹ ^ 5 * a ^ 2)
  set Z4 := amp * (b⁻¹ ^ 6 * a ^ 3)
  have hZ10 : 0 ≤ Z1 := by positivity
  have hZ20 : 0 ≤ Z2 := by positivity
  have hZ30 : 0 ≤ Z3 := by positivity
  have hZ40 : 0 ≤ Z4 := by positivity
  have hMn : (Cp * C4 + 36 * Cp * C4 * Kt ^ 2 + Cs * C4 + Kc * Ks + 2 * CE + CE * Ks * (1 + 6 / (2 ^ (2 / 3 : ℝ) * kt) ^ 3)) / Kamp
      ≤ CI / 4 := hCI
  set M : ℝ := CI / 4 with hM
  have eT : amp * (CI * (b⁻¹ ^ 2 * τ * a⁻¹ ^ 2 + b⁻¹ ^ 4 * a + b⁻¹ ^ 5 * a ^ 2 + b⁻¹ ^ 6 * a ^ 3) / 4) =
      M * (Z1 + Z2 + Z3 + Z4) := by rw [hM]; ring
  rw [eT]
  have hsum : Cp * b * (C4 * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2) : ℝ))) =
      Cp * b * (C4 * (τ * v ^ (-(5 / 2) : ℝ))) + Cp * b * (C4 * (τ ^ 2 * v ^ (-(3 / 2) : ℝ))) := by ring
  rw [hsum]
  have hMi : 0 ≤ Cp * C4 / Kamp ∧ 0 ≤ 36 * Cp * C4 * Kt ^ 2 / Kamp ∧ 0 ≤ Cs * C4 / Kamp ∧ 0 ≤ Kc * Ks / Kamp ∧
      0 ≤ CE / Kamp ∧ 0 ≤ CE * Ks * (1 + 6 / (2 ^ (2 / 3 : ℝ) * kt) ^ 3) / Kamp := by
    refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  obtain ⟨m1, m2, m3, m4, m5, m7⟩ := hMi
  set M1 := Cp * C4 / Kamp
  set M2 := 36 * Cp * C4 * Kt ^ 2 / Kamp
  set M3 := Cs * C4 / Kamp
  set M4 := Kc * Ks / Kamp
  set M5 := CE / Kamp
  set M7 := CE * Ks * (1 + 6 / (2 ^ (2 / 3 : ℝ) * kt) ^ 3) / Kamp
  have hSM : M1 + M2 + M3 + M4 + M5 + M5 + M7 ≤ M := by
    refine le_trans (le_of_eq ?_) hMn
    simp only [M1, M2, M3, M4, M5, M7]
    field_simp
    ring
  have hLHS : Cp * b * (C4 * (τ * v ^ (-(5 / 2) : ℝ))) + Cp * b * (C4 * (τ ^ 2 * v ^ (-(3 / 2) : ℝ))) +
      Cs * C4 * b⁻¹ / v + Kc * b⁻¹ ^ 5 * (1 + v) ^ (1 / 2 : ℝ) +
      CE * (b⁻¹ ^ 2 * (1 + v) ^ (-(1 / 2) : ℝ) + b⁻¹ ^ 3 +
        b⁻¹ ^ 4 * L * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) ≤
      M1 * Z1 + (M3 + M7) * Z2 + (M2 + M4 + M5) * Z3 + M5 * Z4 := by
    have e : CE * (b⁻¹ ^ 2 * (1 + v) ^ (-(1 / 2) : ℝ) + b⁻¹ ^ 3 +
        b⁻¹ ^ 4 * L * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) =
        CE * (b⁻¹ ^ 2 * (1 + v) ^ (-(1 / 2) : ℝ)) + CE * b⁻¹ ^ 3 +
        CE * (b⁻¹ ^ 4 * L * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) := by ring
    rw [e]
    linarith only [P1, P2, P3, P4, P5, P6, P7]
  refine hLHS.trans ?_
  have hMS : 0 ≤ M - (M1 + M2 + M3 + M4 + M5 + M5 + M7) := by linarith only [hSM]
  have hZ : 0 ≤ Z1 + Z2 + Z3 + Z4 := by positivity
  nlinarith only [mul_nonneg hMS hZ, mul_nonneg m1 hZ20, mul_nonneg m1 hZ30, mul_nonneg m1 hZ40,
    mul_nonneg m2 hZ10, mul_nonneg m2 hZ20, mul_nonneg m2 hZ40, mul_nonneg m3 hZ10, mul_nonneg m3 hZ30,
    mul_nonneg m3 hZ40, mul_nonneg m4 hZ10, mul_nonneg m4 hZ20, mul_nonneg m4 hZ40, mul_nonneg m5 hZ10,
    mul_nonneg m5 hZ20, mul_nonneg m5 hZ30, mul_nonneg m5 hZ40, mul_nonneg m7 hZ10, mul_nonneg m7 hZ30, mul_nonneg m7 hZ40]


lemma rp_inv {c : ℝ} (hc : 0 < c) (m : ℕ) : c ^ (-((m : ℝ) / 3)) = (c ^ (1 / 3 : ℝ))⁻¹ ^ m := by
  rw [Real.rpow_neg hc.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  congr 2; ring

lemma rp_pos {c : ℝ} (hc : 0 < c) (m : ℕ) : c ^ ((m : ℝ) / 3) = (c ^ (1 / 3 : ℝ)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  congr 1; ring

/-- `Erem ≤ amp C_I Z/4` for the far cells, in the original exponents. -/
theorem erem_far {Cs CB CE C4 c0 S Cp Cpre c v τ nr Kv kt Kt Kamp CI amp : ℝ}
    (hc : 1 ≤ c) (hnr : 1 ≤ nr) (hnc : nr ≤ c) (hL1 : 1 ≤ Real.log c) (hc3 : Real.log c ^ 2 ≤ 36 * c ^ (1 / 3 : ℝ))
    (hv1 : nr ^ (2 / 3 : ℝ) ≤ v) (hv2 : v ≤ Kv * nr ^ (2 / 3 : ℝ)) (hKv : 0 ≤ Kv)
    (hτ0 : kt * (c ^ (-(2 / 3) : ℝ) * Real.log c) ≤ τ) (hτ1 : τ ≤ Kt * (c ^ (-(2 / 3) : ℝ) * Real.log c))
    (hkt : 0 < kt) (hKt : 0 ≤ Kt) (hamp : Kamp * (c / nr) ≤ amp) (hKamp : 0 < Kamp)
    (_hCpre0 : 0 ≤ Cpre) (hCpre : Cpre ≤ Cp) (hCp : 0 ≤ Cp) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cs) (hCE : 0 ≤ CE)
    (_hS : 0 ≤ S) (_hCB : 0 ≤ CB) (hc0 : 0 < c0)
    (hCI : (Cp * C4 + 36 * Cp * C4 * Kt ^ 2 + Cs * C4 +
        (4 * π * S * CB) ^ 2 * 25 / (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * c0) * (1 + Kv) ^ (1 / 2 : ℝ) + 2 * CE +
        CE * (1 + Kv) ^ (1 / 2 : ℝ) * (1 + 6 / (2 ^ (2 / 3 : ℝ) * kt) ^ 3)) / Kamp ≤ CI / 4) :
    Erem Cs CB CE C4 c0 S Cpre c v τ ≤
      amp * (CI * (c ^ (-(2 / 3) : ℝ) * τ * nr ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * nr ^ (1 / 3 : ℝ) +
        c ^ (-(5 / 3) : ℝ) * nr ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * nr) / 4) := by
  have hc0' : 0 < c := by linarith
  have hnr0 : 0 < nr := by linarith
  set a : ℝ := nr ^ (1 / 3 : ℝ) with ha
  set b : ℝ := c ^ (1 / 3 : ℝ) with hb
  have ha1 : 1 ≤ a := Real.one_le_rpow hnr (by norm_num)
  have hb1 : 1 ≤ b := Real.one_le_rpow hc (by norm_num)
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab : a ≤ b := Real.rpow_le_rpow hnr0.le hnc (by norm_num)
  have ea3 : nr = a ^ 3 := by rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hnr0.le]; norm_num
  have eb3 : c = b ^ 3 := by rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hc0'.le]; norm_num
  have ea2 : nr ^ (2 / 3 : ℝ) = a ^ 2 := by
    have := rp_pos hnr0 2; norm_num at this; exact this
  have ea1 : nr ^ (-(2 / 3) : ℝ) = a⁻¹ ^ 2 := by
    have := rp_inv hnr0 2; norm_num at this; rw [inv_pow]; exact this
  have eb1 : c ^ (-(1 / 3) : ℝ) = b⁻¹ := by rw [hb, Real.rpow_neg hc0'.le]
  have eb2 : c ^ (-(2 / 3) : ℝ) = b⁻¹ ^ 2 := by
    have := rp_inv hc0' 2; norm_num at this; rw [inv_pow]; exact this
  have eb4 : c ^ (-(4 / 3) : ℝ) = b⁻¹ ^ 4 := by
    have := rp_inv hc0' 4; norm_num at this; rw [inv_pow]; exact this
  have eb5 : c ^ (-(5 / 3) : ℝ) = b⁻¹ ^ 5 := by
    have := rp_inv hc0' 5; norm_num at this; rw [inv_pow]; exact this
  have eb6 : c ^ (-2 : ℝ) = b⁻¹ ^ 6 := by
    rw [Real.rpow_neg hc0'.le, inv_pow, Real.rpow_two]
    congr 1; rw [eb3]; ring
  have eb3' : c⁻¹ = b⁻¹ ^ 3 := by rw [inv_pow]; congr 1
  have hL2 : Real.log c ^ 2 ≤ 36 * b := hc3
  have hv1' : a ^ 2 ≤ v := by rw [← ea2]; exact hv1
  have hv2' : v ≤ Kv * a ^ 2 := by rw [← ea2]; exact hv2
  have hτ0' : kt * (b⁻¹ ^ 2 * Real.log c) ≤ τ := by rw [← eb2]; exact hτ0
  have hτ1' : τ ≤ Kt * (b⁻¹ ^ 2 * Real.log c) := by rw [← eb2]; exact hτ1
  have hamp' : Kamp * (b ^ 3 * a⁻¹ ^ 3) ≤ amp := by
    have : c / nr = b ^ 3 * a⁻¹ ^ 3 := by rw [eb3, ea3, inv_pow]; field_simp
    rw [← this]; exact hamp
  have hπ : 0 < 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * c0 := by positivity
  set Kc : ℝ := (4 * π * S * CB) ^ 2 * 25 / (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * c0) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have key := erem_far_core (a := a) (b := b) (L := Real.log c) (τ := τ) (v := v) (amp := amp) (CI := CI)
    (Cp := Cp) (C4 := C4) (Cs := Cs) (Kc := Kc) (CE := CE) (Kv := Kv) (kt := kt) (Kt := Kt) (Kamp := Kamp)
    ha1 hab hL1 hL2 hv1' hv2' hKv hτ0' hτ1' hkt hKt hamp' hKamp hCp hC4 hCs hKc0 hCE hCI
  -- unfold Erem
  have hE : Erem Cs CB CE C4 c0 S Cpre c v τ ≤
      Cp * b * (C4 * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2) : ℝ))) + Cs * C4 * b⁻¹ / v +
        Kc * b⁻¹ ^ 5 * (1 + v) ^ (1 / 2 : ℝ) +
        CE * (b⁻¹ ^ 2 * (1 + v) ^ (-(1 / 2) : ℝ) + b⁻¹ ^ 3 +
          b⁻¹ ^ 4 * Real.log c * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) := by
    unfold Erem
    have e1 : (4 * π * S * CB * c ^ (-(2 / 3) : ℝ)) ^ 2 * 25 * (1 + v) ^ (1 / 2 : ℝ) /
        (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * c0 * c ^ (1 / 3 : ℝ)) =
        Kc * b⁻¹ ^ 5 * (1 + v) ^ (1 / 2 : ℝ) := by
      rw [eb2, ← hb, hKc]; field_simp
    have h1 : Cpre * c ^ (1 / 3 : ℝ) * (C4 * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2) : ℝ))) ≤
        Cp * b * (C4 * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2) : ℝ))) := by
      have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv1'
      have : 0 ≤ C4 * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2) : ℝ)) := by
        have : 0 ≤ τ := le_trans (by positivity) hτ0'
        positivity
      rw [← hb]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpre hb0.le) this
    have e2 : Cs * C4 * c ^ (-(1 / 3) : ℝ) / v = Cs * C4 * b⁻¹ / v := by rw [eb1]
    have e3 : c ^ (-(2 / 3) : ℝ) * (1 + v) ^ (-(1 / 2) : ℝ) + c⁻¹ +
        c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) =
        b⁻¹ ^ 2 * (1 + v) ^ (-(1 / 2) : ℝ) + b⁻¹ ^ 3 +
          b⁻¹ ^ 4 * Real.log c * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) := by
      rw [eb2, eb3', eb4]
    rw [e1, e2, e3]
    linarith only [h1]
  refine hE.trans (key.trans (le_of_eq ?_))
  rw [eb2, eb4, eb5, eb6, ea1, ea2]
  have h3 : nr = a ^ 3 := ea3
  rw [h3]


/-- **H2** (the AM-GM remainder): `amp rn a₁² ≤ Gt C_I ε_b/2` with `Gt = G₀ Φ n^{2/3}`, `amp rn ≤ K_φ Φ`, `a₁ ≤ K_a n^{-2/3}`,
`n^{-2} ≤ ε_b`, `C_I ≥ 2 K_φ K_a²/G₀` (`Φ > 0` cancels). -/
theorem budget_H2 {amp rn a1 Gt Φ Kφ Ka G0 CI nr eb : ℝ} (hΦ : 0 < Φ) (hamprn : amp * rn ≤ Kφ * Φ)
    (_hamp0 : 0 ≤ amp * rn) (ha1 : 0 ≤ a1) (ha1b : a1 ≤ Ka * nr ^ (-(2 / 3) : ℝ))
    (hGt : Gt = G0 * Φ * nr ^ (2 / 3 : ℝ)) (hG0 : 0 < G0) (hnr : 0 < nr) (heb : nr ^ (-2 : ℝ) ≤ eb)
    (hCI : 2 * Kφ * Ka ^ 2 / G0 ≤ CI) (hKφ : 0 ≤ Kφ) (_hKa : 0 ≤ Ka) :
    amp * rn * a1 ^ 2 ≤ Gt * (CI * eb) / 2 := by
  set t : ℝ := nr ^ (-(2 / 3) : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hnr _
  have hp : nr ^ (2 / 3 : ℝ) * t = 1 := by
    rw [ht, ← Real.rpow_add hnr]; norm_num
  have h3 : nr ^ (-2 : ℝ) = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hnr.le]; norm_num
  have hCI0 : 0 ≤ CI := le_trans (by positivity) hCI
  have h1 : a1 ^ 2 ≤ Ka ^ 2 * t ^ 2 := by
    have := pow_le_pow_left₀ ha1 ha1b 2
    calc a1 ^ 2 ≤ (Ka * t) ^ 2 := this
      _ = _ := by ring
  have h2 : amp * rn * a1 ^ 2 ≤ Kφ * Φ * (Ka ^ 2 * t ^ 2) :=
    mul_le_mul hamprn h1 (sq_nonneg _) (by positivity)
  have h4 : Gt * (CI * (t ^ 3)) / 2 ≤ Gt * (CI * eb) / 2 := by
    have hGt0 : 0 ≤ Gt := by rw [hGt]; positivity
    have : t ^ 3 ≤ eb := by rw [← h3]; exact heb
    have := mul_le_mul_of_nonneg_left this hCI0
    have := mul_le_mul_of_nonneg_left this hGt0
    linarith only [this]
  have h5 : Gt * (CI * t ^ 3) / 2 = G0 * Φ * CI * t ^ 2 / 2 := by
    rw [hGt]
    have : G0 * Φ * nr ^ (2 / 3 : ℝ) * (CI * t ^ 3) = G0 * Φ * CI * t ^ 2 * (nr ^ (2 / 3 : ℝ) * t) := by ring
    rw [this, hp]; ring
  have h6 : Kφ * Φ * (Ka ^ 2 * t ^ 2) ≤ G0 * Φ * CI * t ^ 2 / 2 := by
    have hc : 2 * Kφ * Ka ^ 2 ≤ G0 * CI := by
      rw [div_le_iff₀ hG0] at hCI; linarith only [hCI]
    have : 0 ≤ Φ * t ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hc this]
  linarith only [h2, h4, h5, h6]


/-- **H1** (the constant mismatches): `T₀ ≤ K₀ ε_b + K_p (c^{-2/3} n^{-1/3} + c^{-1}) + 1_{n ≤ M} K_n c^{-2/3} n^{2/3}`
(`K₀` a `P₀`-constant, `K_p, K_n` constants depending on `P`, `n_0`) gives `T₀ ≤ C_I ε_b/8` for `c ≥ c_0`, `C_I ≥ 16 K₀`. -/
theorem budget_H1 (K0 Kp Kn M CI : ℝ) (hCI : 16 * K0 ≤ CI) (hCIp : 0 < CI) :
    ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → ∀ nr T0 eb : ℝ, 1 ≤ nr →
      c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c ≤ eb →
      T0 ≤ K0 * eb + Kp * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) +
        (if nr ≤ M then Kn * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) else 0) →
      T0 ≤ CI * eb / 8 := by
  obtain ⟨c1, hc1, h1⟩ := absorb_lam Kp (CI / 48) (by positivity)
  obtain ⟨c2, hc2, h2⟩ := absorb_c Kp (CI / 48) (by positivity)
  obtain ⟨c3, hc3, h3⟩ := absorb_n0 Kn (CI / 48) M (by positivity)
  refine ⟨max c1 (max c2 c3), le_trans hc1 (le_max_left _ _), fun c hc nr T0 eb hnr hE hT => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hcc2 : c2 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hcc3 : c3 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith [hc1, hcc1]
  have hnr0 : 0 < nr := by linarith
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg (by linarith [hc1, hcc1])
  have hp1 : 0 ≤ c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ) := by positivity
  have hp2 : 0 ≤ c ^ (-1 : ℝ) * Real.log c := by positivity
  have a1 := h1 c hcc1 nr hnr0
  have a2 := h2 c hcc2
  have eb0 : 0 ≤ eb := by linarith only [hE, hp1, hp2]
  have b1 : Kp * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ)) ≤ CI / 48 * eb := by
    refine a1.trans ?_
    nlinarith only [hE, hp2, show 0 < CI / 48 by positivity]
  have b2 : Kp * c ^ (-1 : ℝ) ≤ CI / 48 * eb := by
    refine a2.trans ?_
    nlinarith only [hE, hp1, show 0 < CI / 48 by positivity]
  have b3 : (if nr ≤ M then Kn * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) else 0) ≤ CI / 48 * eb := by
    split_ifs with h
    · refine (h3 c hcc3 nr hnr h).trans ?_
      nlinarith only [hE, hp2, show 0 < CI / 48 by positivity]
    · positivity
  have b0 : K0 * eb ≤ CI / 16 * eb := mul_le_mul_of_nonneg_right (by linarith only [hCI]) eb0
  nlinarith only [hT, b0, b1, b2, b3, eb0]


/-- **`amp ≥ K_amp c/n`**: from the band clause `Φ ≤ (1+ε) amp R` (`ε ≤ 1/2`), `Φ ≥ K_c c^{1/3} v^{-1/2}`, `v ≤ K_v n^{2/3}` and
`R ≤ K_R c^{-2/3} n^{2/3}`. -/
theorem amp_lower {amp R Φ ε Kc c v nr Kv KR : ℝ} (hc : 0 < c) (hnr : 0 < nr) (hε : ε ≤ 1 / 2) (hε0 : 0 ≤ ε)
    (hΦ : Φ ≤ (1 + ε) * (amp * R)) (hΦ0 : Kc * (c ^ (1 / 3 : ℝ) * v ^ (-(1 / 2) : ℝ)) ≤ Φ)
    (hv : v ≤ Kv * nr ^ (2 / 3 : ℝ)) (hv0 : 0 < v) (hKv : 0 < Kv) (hR : R ≤ KR * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)))
    (hR0 : 0 < R) (hKR : 0 < KR) (hKc : 0 < Kc) :
    (2 / 3 * Kc / (Kv ^ (1 / 2 : ℝ) * KR)) * (c / nr) ≤ amp := by
  set a : ℝ := nr ^ (1 / 3 : ℝ) with ha
  set b : ℝ := c ^ (1 / 3 : ℝ) with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos hnr _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hc _
  have ea3 : nr = a ^ 3 := by rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hnr.le]; norm_num
  have eb3 : c = b ^ 3 := by rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have ea2 : nr ^ (2 / 3 : ℝ) = a ^ 2 := by
    have := rp_pos hnr 2; norm_num at this; exact this
  have eb2 : c ^ (-(2 / 3) : ℝ) = b⁻¹ ^ 2 := by
    have := rp_inv hc 2; norm_num at this; rw [inv_pow]; exact this
  have hKs : 0 < Kv ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hKv _
  -- v^{-1/2} ≥ Kv^{-1/2} a⁻¹
  have hv12 : Kv ^ (-(1 / 2) : ℝ) * a⁻¹ ≤ v ^ (-(1 / 2) : ℝ) := by
    have h1 : (Kv * a ^ 2) ^ (-(1 / 2) : ℝ) ≤ v ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hv0 (by rw [← ea2]; exact hv) (by norm_num)
    refine le_trans (le_of_eq ?_) h1
    rw [Real.mul_rpow hKv.le (by positivity)]
    congr 1
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha0.le]
    have e : ((2 : ℕ) : ℝ) * (-(1 / 2)) = -1 := by norm_num
    rw [e, Real.rpow_neg_one]
  have hKneg : Kv ^ (-(1 / 2) : ℝ) = (Kv ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hKv.le _
  have hR' : R ≤ KR * (b⁻¹ ^ 2 * a ^ 2) := by rw [← eb2, ← ea2]; exact hR
  have hΦ1 : Kc * (b * ((Kv ^ (1 / 2 : ℝ))⁻¹ * a⁻¹)) ≤ Φ := by
    refine le_trans ?_ hΦ0
    apply mul_le_mul_of_nonneg_left _ hKc.le
    apply mul_le_mul_of_nonneg_left _ hb0.le
    rw [← hKneg]; exact hv12
  have hΦpos : 0 < Φ := lt_of_lt_of_le (by positivity) hΦ1
  have hamRpos : 0 < amp * R := by
    by_contra h; push Not at h
    have : (1 + ε) * (amp * R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith only [hΦ, this, hΦpos]
  have hamR : 2 / 3 * Φ ≤ amp * R := by nlinarith only [hΦ, hε, hε0, hamRpos]
  have hamp0 : 0 < amp := pos_of_mul_pos_left hamRpos hR0.le
  have h1 : 2 / 3 * (Kc * (b * ((Kv ^ (1 / 2 : ℝ))⁻¹ * a⁻¹))) ≤ amp * (KR * (b⁻¹ ^ 2 * a ^ 2)) := by
    calc 2 / 3 * (Kc * (b * ((Kv ^ (1 / 2 : ℝ))⁻¹ * a⁻¹))) ≤ 2 / 3 * Φ := by linarith only [hΦ1]
      _ ≤ amp * R := hamR
      _ ≤ amp * (KR * (b⁻¹ ^ 2 * a ^ 2)) := mul_le_mul_of_nonneg_left hR' hamp0.le
  have e : c / nr = b ^ 3 * a⁻¹ ^ 3 := by rw [eb3, ea3, inv_pow]; field_simp
  rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Kv ^ (1 / 2 : ℝ) * (b ^ 2 * a⁻¹ ^ 2) by positivity)
  have e1 : 2 / 3 * (Kc * (b * ((Kv ^ (1 / 2 : ℝ))⁻¹ * a⁻¹))) * (Kv ^ (1 / 2 : ℝ) * (b ^ 2 * a⁻¹ ^ 2)) =
      2 / 3 * Kc * (b ^ 3 * a⁻¹ ^ 3) := by field_simp
  have e2 : amp * (KR * (b⁻¹ ^ 2 * a ^ 2)) * (Kv ^ (1 / 2 : ℝ) * (b ^ 2 * a⁻¹ ^ 2)) = amp * (Kv ^ (1 / 2 : ℝ) * KR) := by
    field_simp
  rw [e1, e2] at h2
  exact h2


/-- **Near cells** (`n ≥ μ³ c`): `Erem ≤ K_E c^{-1} log c`, `K_E` a `P₀`-constant. -/
theorem erem_near {Cs CB CE C4 c0 S Cp Cpre c v τ nr Kv Kt μ : ℝ}
    (hc : 1 ≤ c) (hnr : 1 ≤ nr) (hnc : nr ≤ c) (hμ : 0 < μ) (hμn : μ * c ^ (1 / 3 : ℝ) ≤ nr ^ (1 / 3 : ℝ))
    (hL1 : 1 ≤ Real.log c) (hc3 : Real.log c ^ 2 ≤ 36 * c ^ (1 / 3 : ℝ))
    (hv1 : nr ^ (2 / 3 : ℝ) ≤ v) (hv2 : v ≤ Kv * nr ^ (2 / 3 : ℝ)) (hKv : 0 ≤ Kv)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ Kt * (c ^ (-(2 / 3) : ℝ) * Real.log c)) (hKt : 0 ≤ Kt)
    (_hCpre0 : 0 ≤ Cpre) (hCpre : Cpre ≤ Cp) (hCp : 0 ≤ Cp) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cs) (hCE : 0 ≤ CE)
    (_hS : 0 ≤ S) (_hCB : 0 ≤ CB) (hc0 : 0 < c0) :
    Erem Cs CB CE C4 c0 S Cpre c v τ ≤
      (Cp * C4 * Kt * μ⁻¹ ^ 5 + 36 * Cp * C4 * Kt ^ 2 * μ⁻¹ ^ 3 + Cs * C4 * μ⁻¹ ^ 2 +
        (4 * π * S * CB) ^ 2 * 25 / (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * c0) * (1 + Kv) ^ (1 / 2 : ℝ) +
        CE * μ⁻¹ + CE + CE * (1 + Kv) ^ (1 / 2 : ℝ)) * (c ^ (-1 : ℝ) * Real.log c) := by
  have hc0' : 0 < c := by linarith
  have hnr0 : 0 < nr := by linarith
  set a : ℝ := nr ^ (1 / 3 : ℝ) with ha
  set b : ℝ := c ^ (1 / 3 : ℝ) with hb
  have ha1 : 1 ≤ a := Real.one_le_rpow hnr (by norm_num)
  have hb1 : 1 ≤ b := Real.one_le_rpow hc (by norm_num)
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab : a ≤ b := Real.rpow_le_rpow hnr0.le hnc (by norm_num)
  have ea2 : nr ^ (2 / 3 : ℝ) = a ^ 2 := by
    have := rp_pos hnr0 2; norm_num at this; exact this
  have eb1 : c ^ (-(1 / 3) : ℝ) = b⁻¹ := by rw [hb, Real.rpow_neg hc0'.le]
  have eb2 : c ^ (-(2 / 3) : ℝ) = b⁻¹ ^ 2 := by
    have := rp_inv hc0' 2; norm_num at this; rw [inv_pow]; exact this
  have eb4 : c ^ (-(4 / 3) : ℝ) = b⁻¹ ^ 4 := by
    have := rp_inv hc0' 4; norm_num at this; rw [inv_pow]; exact this
  have eb3 : c = b ^ 3 := by rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hc0'.le]; norm_num
  have eb3' : c⁻¹ = b⁻¹ ^ 3 := by rw [inv_pow]; congr 1
  have eb3'' : c ^ (-1 : ℝ) = b⁻¹ ^ 3 := by rw [Real.rpow_neg_one]; exact eb3'
  have hv1' : a ^ 2 ≤ v := by rw [← ea2]; exact hv1
  have hv2' : v ≤ Kv * a ^ 2 := by rw [← ea2]; exact hv2
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv1'
  have hτ1' : τ ≤ Kt * (b⁻¹ ^ 2 * Real.log c) := by rw [← eb2]; exact hτ1
  have hL2 : Real.log c ^ 2 ≤ 36 * b := hc3
  set L := Real.log c with hL
  set Ks : ℝ := (1 + Kv) ^ (1 / 2 : ℝ) with hKs
  have hKs0 : 0 ≤ Ks := Real.rpow_nonneg (by linarith) _
  set Kc : ℝ := (4 * π * S * CB) ^ 2 * 25 / (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * c0) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hbi : 0 < b⁻¹ := inv_pos.2 hb0
  have hai : 0 < a⁻¹ := inv_pos.2 ha0
  have hai' : a⁻¹ ≤ μ⁻¹ * b⁻¹ := by
    rw [← mul_inv]; exact inv_anti₀ (by positivity) hμn
  have e52 : v ^ (-(5 / 2) : ℝ) ≤ a⁻¹ ^ 5 := by
    have := rpow_half_le ha0 hv1' 5; norm_num at this; rw [inv_pow]; exact this
  have e32 : v ^ (-(3 / 2) : ℝ) ≤ a⁻¹ ^ 3 := by
    have := rpow_half_le ha0 hv1' 3; norm_num at this; rw [inv_pow]; exact this
  have e12 : (1 + v) ^ (-(1 / 2) : ℝ) ≤ a⁻¹ := by
    have h1 : (1 + v) ^ (-(1 / 2) : ℝ) ≤ v ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hv0 (by linarith) (by norm_num)
    have := rpow_half_le ha0 hv1' 1; norm_num at this
    exact h1.trans this
  have es : (1 + v) ^ (1 / 2 : ℝ) ≤ Ks * a := sqrt_one_add_le ha1 hv2' hv0.le hKv
  have ev : v⁻¹ ≤ a⁻¹ ^ 2 := by rw [inv_pow]; exact inv_anti₀ (by positivity) hv1'
  have hE1 : Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    have : 0 ≤ 2 ^ (2 / 3 : ℝ) * τ * v := by positivity
    linarith
  have hμb : 0 ≤ μ⁻¹ := by positivity
  -- unfold Erem
  unfold Erem
  have e1 : (4 * π * S * CB * c ^ (-(2 / 3) : ℝ)) ^ 2 * 25 * (1 + v) ^ (1 / 2 : ℝ) /
      (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * c0 * c ^ (1 / 3 : ℝ)) = Kc * b⁻¹ ^ 5 * (1 + v) ^ (1 / 2 : ℝ) := by
    rw [eb2, ← hb, hKc]; field_simp
  rw [e1, eb1, eb2, eb3', eb4, eb3'', ← hb]
  -- the pieces
  have hbb : ∀ j : ℕ, b⁻¹ ^ (j + 3) ≤ b⁻¹ ^ 3 := fun j => by
    have : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
    exact pow_le_pow_of_le_one hbi.le this (by omega)
  have hLL : 0 ≤ L := by linarith
  have hbL : b⁻¹ ^ 3 ≤ b⁻¹ ^ 3 * L := by nlinarith only [pow_pos hbi 3, hL1]
  have hτ0' := hτ0.le
  have A1 : Cpre * b * (C4 * (τ * v ^ (-(5 / 2) : ℝ))) ≤ Cp * C4 * Kt * μ⁻¹ ^ 5 * (b⁻¹ ^ 3 * L) := by
    have h1 : τ * v ^ (-(5 / 2) : ℝ) ≤ (Kt * (b⁻¹ ^ 2 * L)) * (μ⁻¹ * b⁻¹) ^ 5 := by
      apply mul_le_mul hτ1' _ (by positivity) (by positivity)
      exact e52.trans (pow_le_pow_left₀ hai.le hai' 5)
    have h2 : Cpre * b * (C4 * (τ * v ^ (-(5 / 2) : ℝ))) ≤ Cp * b * (C4 * ((Kt * (b⁻¹ ^ 2 * L)) * (μ⁻¹ * b⁻¹) ^ 5)) := by
      have := mul_le_mul_of_nonneg_left h1 hC4
      exact mul_le_mul (mul_le_mul_of_nonneg_right hCpre hb0.le) this (by positivity) (by positivity)
    refine h2.trans ?_
    have e : Cp * b * (C4 * ((Kt * (b⁻¹ ^ 2 * L)) * (μ⁻¹ * b⁻¹) ^ 5)) =
        (Cp * C4 * Kt * μ⁻¹ ^ 5 * L) * b⁻¹ ^ 6 := by field_simp
    rw [e]
    have h6 : b⁻¹ ^ 6 ≤ b⁻¹ ^ 3 := by have := hbb 3; simpa using this
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ Cp * C4 * Kt * μ⁻¹ ^ 5 * L by positivity)
    nlinarith only [h7]
  have A2 : Cpre * b * (C4 * (τ ^ 2 * v ^ (-(3 / 2) : ℝ))) ≤ 36 * Cp * C4 * Kt ^ 2 * μ⁻¹ ^ 3 * (b⁻¹ ^ 3 * L) := by
    have hτ2 : τ ^ 2 ≤ Kt ^ 2 * (b⁻¹ ^ 4 * L ^ 2) := by
      have : τ ^ 2 ≤ (Kt * (b⁻¹ ^ 2 * L)) ^ 2 := pow_le_pow_left₀ hτ0' hτ1' 2
      calc τ ^ 2 ≤ _ := this
        _ = _ := by ring
    have h1 : τ ^ 2 * v ^ (-(3 / 2) : ℝ) ≤ (Kt ^ 2 * (b⁻¹ ^ 4 * L ^ 2)) * (μ⁻¹ * b⁻¹) ^ 3 :=
      mul_le_mul hτ2 (e32.trans (pow_le_pow_left₀ hai.le hai' 3)) (by positivity) (by positivity)
    have h2 : Cpre * b * (C4 * (τ ^ 2 * v ^ (-(3 / 2) : ℝ))) ≤
        Cp * b * (C4 * ((Kt ^ 2 * (b⁻¹ ^ 4 * L ^ 2)) * (μ⁻¹ * b⁻¹) ^ 3)) := by
      have := mul_le_mul_of_nonneg_left h1 hC4
      exact mul_le_mul (mul_le_mul_of_nonneg_right hCpre hb0.le) this (by positivity) (by positivity)
    refine h2.trans ?_
    have h3 : b * (b⁻¹ ^ 4 * L ^ 2) * b⁻¹ ^ 3 ≤ 36 * b⁻¹ ^ 3 * L := by
      -- L² ≤ 36 b  and  L ≥ 1 ... use L² ≤ 36 b ⇒ L ≤ 36 b · (1/L) ; direct: b b⁻⁴ L² b⁻³ = L² b⁻⁶ ≤ 36 b⁻⁵ ≤ 36 b⁻³ ≤ 36 b⁻³ L
      have e : b * (b⁻¹ ^ 4 * L ^ 2) * b⁻¹ ^ 3 = L ^ 2 * b⁻¹ ^ 6 := by field_simp
      rw [e]
      have : L ^ 2 * b⁻¹ ^ 6 ≤ 36 * b * b⁻¹ ^ 6 := mul_le_mul_of_nonneg_right hL2 (by positivity)
      have e2 : 36 * b * b⁻¹ ^ 6 = 36 * b⁻¹ ^ 5 := by field_simp
      have h5 : b⁻¹ ^ 5 ≤ b⁻¹ ^ 3 := by have := hbb 2; simpa using this
      nlinarith only [this, e2, h5, hbL, pow_pos hbi 3]
    have : Cp * b * (C4 * ((Kt ^ 2 * (b⁻¹ ^ 4 * L ^ 2)) * (μ⁻¹ * b⁻¹) ^ 3)) =
        Cp * C4 * Kt ^ 2 * μ⁻¹ ^ 3 * (b * (b⁻¹ ^ 4 * L ^ 2) * b⁻¹ ^ 3) := by ring
    rw [this]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Cp * C4 * Kt ^ 2 * μ⁻¹ ^ 3 by positivity)
    nlinarith only [h4]
  have A3 : Cs * C4 * b⁻¹ / v ≤ Cs * C4 * μ⁻¹ ^ 2 * (b⁻¹ ^ 3 * L) := by
    have h1 : b⁻¹ * v⁻¹ ≤ b⁻¹ * (μ⁻¹ * b⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_left (ev.trans (pow_le_pow_left₀ hai.le hai' 2)) hbi.le
    rw [div_eq_mul_inv]
    have h2 : Cs * C4 * b⁻¹ * v⁻¹ ≤ Cs * C4 * (b⁻¹ * (μ⁻¹ * b⁻¹) ^ 2) := by
      nlinarith only [h1, mul_nonneg hCs hC4]
    refine h2.trans ?_
    have : Cs * C4 * (b⁻¹ * (μ⁻¹ * b⁻¹) ^ 2) = Cs * C4 * μ⁻¹ ^ 2 * b⁻¹ ^ 3 := by ring
    rw [this]
    nlinarith only [hbL, mul_nonneg (mul_nonneg hCs hC4) (pow_nonneg hμb 2)]
  have A4 : Kc * b⁻¹ ^ 5 * (1 + v) ^ (1 / 2 : ℝ) ≤ Kc * Ks * (b⁻¹ ^ 3 * L) := by
    have h1 : Kc * b⁻¹ ^ 5 * (1 + v) ^ (1 / 2 : ℝ) ≤ Kc * b⁻¹ ^ 5 * (Ks * b) :=
      mul_le_mul_of_nonneg_left (es.trans (mul_le_mul_of_nonneg_left hab hKs0)) (by positivity)
    have e : Kc * b⁻¹ ^ 5 * (Ks * b) = Kc * Ks * b⁻¹ ^ 4 := by field_simp
    have h5 : b⁻¹ ^ 4 ≤ b⁻¹ ^ 3 := by have := hbb 1; simpa using this
    have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ Kc * Ks by positivity)
    nlinarith only [h1, e, this, hbL, mul_nonneg hKc0 hKs0]
  have A5 : CE * (b⁻¹ ^ 2 * (1 + v) ^ (-(1 / 2) : ℝ)) ≤ CE * μ⁻¹ * (b⁻¹ ^ 3 * L) := by
    have h1 : b⁻¹ ^ 2 * (1 + v) ^ (-(1 / 2) : ℝ) ≤ b⁻¹ ^ 2 * (μ⁻¹ * b⁻¹) :=
      mul_le_mul_of_nonneg_left (e12.trans hai') (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hCE
    have e : CE * (b⁻¹ ^ 2 * (μ⁻¹ * b⁻¹)) = CE * μ⁻¹ * b⁻¹ ^ 3 := by ring
    nlinarith only [h2, e, hbL, mul_nonneg hCE hμb]
  have A6 : CE * b⁻¹ ^ 3 ≤ CE * (b⁻¹ ^ 3 * L) := mul_le_mul_of_nonneg_left hbL hCE
  have A7 : CE * (b⁻¹ ^ 4 * L * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) ≤
      CE * Ks * (b⁻¹ ^ 3 * L) := by
    have h1 : (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) ≤ (Ks * b) * 1 :=
      mul_le_mul (es.trans (mul_le_mul_of_nonneg_left hab hKs0)) hE1 (Real.exp_pos _).le (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ CE * (b⁻¹ ^ 4 * L) by positivity)
    have e : CE * (b⁻¹ ^ 4 * L) * (Ks * b * 1) = CE * Ks * (b⁻¹ ^ 3 * L) := by field_simp
    nlinarith only [h2, e]
  -- sum
  have e' : CE * (b⁻¹ ^ 2 * (1 + v) ^ (-(1 / 2) : ℝ) + b⁻¹ ^ 3 +
      b⁻¹ ^ 4 * L * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) =
      CE * (b⁻¹ ^ 2 * (1 + v) ^ (-(1 / 2) : ℝ)) + CE * b⁻¹ ^ 3 +
      CE * (b⁻¹ ^ 4 * L * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) := by ring
  have e'' : Cpre * b * (C4 * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2) : ℝ))) =
      Cpre * b * (C4 * (τ * v ^ (-(5 / 2) : ℝ))) + Cpre * b * (C4 * (τ ^ 2 * v ^ (-(3 / 2) : ℝ))) := by ring
  rw [e', e'']
  nlinarith only [A1, A2, A3, A4, A5, A6, A7]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBud.erem_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms erem_far

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBud.erem_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms erem_near

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBud.budget_H1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms budget_H1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBud.budget_H2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms budget_H2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBud.amp_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms amp_lower

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBud
