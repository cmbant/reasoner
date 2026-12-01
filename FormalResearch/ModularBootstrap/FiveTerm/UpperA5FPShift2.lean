module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift

/-! # A5 step (4a-ii) far region: pointwise comparison of the shifted and unshifted integrands

For `w ∈ [1, W]`: `uAmp w · ρ(w)` and `remA(φ w) ρ(φ w) φ'(w)` (the substituted hat integrand) differ by at most
`Kp (B e0 w^{-1/2} + (B δ1 + (|A1|+B) δ2) w^{1/2})`.  The key is the exact identity `uAmp = remA ∘ φ - rr`
with `rr` the three-term correction (`remA c0 + remA'(c0)(φ - c0) - A'(c0)(e - e0 - e'(0) w)`).
Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift

open UpperA5WindowAiry UpperA5WindowFinitePart UpperA5FPRho UpperDesign FormalResearch.Special

/-- The three-term correction. -/
noncomputable def rr (A e : ℝ → ℝ) (w : ℝ) : ℝ :=
  remA A (0 + e 0) + (deriv A (0 + e 0) - deriv A 0) * (w + e w - (0 + e 0)) -
    deriv A (0 + e 0) * (e w - e 0 - deriv e 0 * w)

theorem uAmp_eq {A e : ℝ → ℝ} {W B δ1 δ2 e0 : ℝ} (H : Hyp A e W B δ1 δ2 e0) (w : ℝ) :
    uAmp A e w = remA A (w + e w) - rr A e w := by
  unfold uAmp rr remA
  rw [H.deriv_shiftF 0]
  simp only [shiftF, zero_add]
  ring

noncomputable def K1c : ℝ := 1 / (2 * π) + 2 * ((-airyZero 1) / (2 * π))
noncomputable def K2c : ℝ := 3 / (2 * π) + 5 * ((-airyZero 1) / (2 * π))

theorem K1c_nonneg : 0 ≤ K1c := by have := airy_tau1_pos; unfold K1c; positivity
theorem K2c_nonneg : 0 ≤ K2c := by have := airy_tau1_pos; unfold K2c; positivity

section
variable {A e : ℝ → ℝ} {W B δ1 δ2 e0 : ℝ}

theorem rpow_half_mono_neg {q z : ℝ} (hq : 0 < q) (hz : q ≤ z) {p : ℝ} (hp : 0 ≤ p) :
    z ^ (-p) ≤ q ^ (-p) := Real.rpow_le_rpow_of_nonpos hq hz (neg_nonpos.mpr hp)

theorem half_rpow {w : ℝ} (hw : 0 < w) (p : ℝ) : (w / 2) ^ (-p) = w ^ (-p) * (2 : ℝ) ^ p := by
  rw [Real.div_rpow hw.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]

theorem Hyp.P2_bound (H : Hyp A e W B δ1 δ2 e0) {w : ℝ} (hw : w ∈ Icc (1 : ℝ) W) :
    |airyWindowDensity w - airyWindowDensity (w + e w) * (1 + deriv e w)| ≤
      K2c * (2 : ℝ) ^ (5 / 2 : ℝ) * e0 * w ^ (-(5 / 2) : ℝ) +
        K1c * (2 : ℝ) ^ (3 / 2 : ℝ) * δ1 * w ^ (-(3 / 2) : ℝ) := by
  have hw0 : 0 < w := by linarith only [hw.1]
  have hwW : w ∈ Icc (0 : ℝ) W := ⟨hw0.le, hw.2⟩
  obtain ⟨h1, h2, -⟩ := H.heb w hwW
  have hel := abs_le.mp h1
  have hq : (1 : ℝ) / 2 ≤ w / 2 := by linarith only [hw.1]
  have hq' : w / 2 ≤ w + e w := by linarith only [hel.1, hw.1, H.he0']
  have hq'' : w / 2 ≤ w := by linarith only [hw.1]
  have hd := rho_diff_le hq hq'' hq'
  have hφ0 : 0 < w + e w := by linarith only [hq', hw0]
  have hρφ := rho_le (by linarith only [hq', hq] : (1 : ℝ) / 2 ≤ w + e w)
  have hρφ0 := rho_nonneg hφ0.le
  have hmono : (w + e w) ^ (-(3 / 2) : ℝ) ≤ (w / 2) ^ (-(3 / 2) : ℝ) :=
    rpow_half_mono_neg (by linarith only [hw0]) hq' (by norm_num)
  have e5 := half_rpow hw0 (5 / 2)
  have e3 := half_rpow hw0 (3 / 2)
  have hdiff : |w - (w + e w)| ≤ e0 := by rw [show w - (w + e w) = -e w by ring, abs_neg]; exact h1
  have heq : airyWindowDensity w - airyWindowDensity (w + e w) * (1 + deriv e w) =
      (airyWindowDensity w - airyWindowDensity (w + e w)) - airyWindowDensity (w + e w) * deriv e w := by ring
  rw [heq]
  refine (abs_sub _ _).trans ?_
  have hK2 := K2c_nonneg
  have t1 : |airyWindowDensity w - airyWindowDensity (w + e w)| ≤
      K2c * (2 : ℝ) ^ (5 / 2 : ℝ) * e0 * w ^ (-(5 / 2) : ℝ) := by
    refine hd.trans ?_
    rw [show K2c = 3 / (2 * π) + 5 * ((-airyZero 1) / (2 * π)) from rfl] at hK2 ⊢
    rw [e5]
    have hp5 := Real.rpow_pos_of_pos hw0 (-(5 / 2) : ℝ)
    have hp2 : 0 < (2 : ℝ) ^ (5 / 2 : ℝ) := by positivity
    calc _ ≤ (3 / (2 * π) + 5 * ((-airyZero 1) / (2 * π))) * (w ^ (-(5 / 2) : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ)) * e0 :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = _ := by ring
  have t2 : |airyWindowDensity (w + e w) * deriv e w| ≤
      K1c * (2 : ℝ) ^ (3 / 2 : ℝ) * δ1 * w ^ (-(3 / 2) : ℝ) := by
    rw [abs_mul, abs_of_nonneg hρφ0]
    have hK1 := K1c_nonneg
    have hp3 := Real.rpow_pos_of_pos hw0 (-(3 / 2) : ℝ)
    have hp2 : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have : airyWindowDensity (w + e w) ≤ K1c * ((w ^ (-(3 / 2) : ℝ)) * (2 : ℝ) ^ (3 / 2 : ℝ)) := by
      refine hρφ.trans ?_
      rw [← e3]
      exact mul_le_mul_of_nonneg_left hmono hK1
    calc airyWindowDensity (w + e w) * |deriv e w| ≤ K1c * ((w ^ (-(3 / 2) : ℝ)) * (2 : ℝ) ^ (3 / 2 : ℝ)) * δ1 :=
          mul_le_mul this h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  linarith only [t1, t2]

theorem Hyp.rr_bound (H : Hyp A e W B δ1 δ2 e0) {w : ℝ} (hw : w ∈ Icc (1 : ℝ) W) :
    |rr A e w| ≤ B * e0 ^ 2 + 2 * B * e0 * w + (|deriv A 0| + B) * δ2 * w ^ 2 := by
  have hW := H.hW
  have hw0 : 0 < w := by linarith only [hw.1]
  have hwW : w ∈ Icc (0 : ℝ) W := ⟨hw0.le, hw.2⟩
  obtain ⟨h1, -, -⟩ := H.heb w hwW
  obtain ⟨h10, -, -⟩ := H.heb 0 ⟨le_rfl, by linarith only [hW]⟩
  have hc0 : (0 + e 0) ∈ Icc (-1 : ℝ) (W + 1) := by
    have := abs_le.mp h10
    constructor <;> linarith only [this.1, this.2, H.he0', hW]
  obtain ⟨hA1, hA2⟩ := H.rem_bd hc0
  have hc0abs : |0 + e 0| ≤ e0 := by rw [zero_add]; exact h10
  have t1 : |remA A (0 + e 0)| ≤ B * e0 ^ 2 := by
    refine hA2.trans ?_
    have : (0 + e 0) ^ 2 ≤ e0 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc0abs 2
    exact mul_le_mul_of_nonneg_left this H.hB
  have t2 : |deriv A (0 + e 0) - deriv A 0| ≤ B * e0 :=
    hA1.trans (mul_le_mul_of_nonneg_left hc0abs H.hB)
  have t3 : |w + e w - (0 + e 0)| ≤ 2 * w := by
    have a1 := abs_le.mp h1; have a2 := abs_le.mp h10
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, H.he0', hw.1]
  have t4 : |deriv A (0 + e 0)| ≤ |deriv A 0| + B := by
    calc |deriv A (0 + e 0)| = |(deriv A (0 + e 0) - deriv A 0) + deriv A 0| := by ring_nf
      _ ≤ |deriv A (0 + e 0) - deriv A 0| + |deriv A 0| := abs_add_le _ _
      _ ≤ B * e0 + |deriv A 0| := by linarith only [t2]
      _ ≤ |deriv A 0| + B := by nlinarith only [H.hB, H.he0']
  have t5 : |e w - e 0 - deriv e 0 * w| ≤ δ2 * w ^ 2 := H.e_bd2 hwW
  unfold rr
  calc |remA A (0 + e 0) + (deriv A (0 + e 0) - deriv A 0) * (w + e w - (0 + e 0)) -
        deriv A (0 + e 0) * (e w - e 0 - deriv e 0 * w)|
      ≤ |remA A (0 + e 0)| + |(deriv A (0 + e 0) - deriv A 0) * (w + e w - (0 + e 0))| +
        |deriv A (0 + e 0) * (e w - e 0 - deriv e 0 * w)| := by
        refine (abs_sub _ _).trans ?_
        linarith only [abs_add_le (remA A (0 + e 0)) ((deriv A (0 + e 0) - deriv A 0) * (w + e w - (0 + e 0)))]
    _ ≤ B * e0 ^ 2 + (B * e0) * (2 * w) + (|deriv A 0| + B) * (δ2 * w ^ 2) := by
        rw [abs_mul, abs_mul]
        have := mul_le_mul t2 t3 (abs_nonneg _) (mul_nonneg H.hB H.he0)
        have := mul_le_mul t4 t5 (abs_nonneg _) (by nlinarith only [abs_nonneg (deriv A 0), H.hB])
        linarith only [t1, this, ‹|deriv A (0 + e 0) - deriv A 0| * |w + e w - (0 + e 0)| ≤ B * e0 * (2 * w)›]
    _ = _ := by ring

noncomputable def Kp : ℝ := 2 * (K2c * (2 : ℝ) ^ (5 / 2 : ℝ)) + 2 * (K1c * (2 : ℝ) ^ (3 / 2 : ℝ)) + 3 * K1c

theorem Kp_nonneg : 0 ≤ Kp := by
  have := K1c_nonneg; have := K2c_nonneg; unfold Kp; positivity

theorem Hyp.far_pt (H : Hyp A e W B δ1 δ2 e0) {w : ℝ} (hw : w ∈ Icc (1 : ℝ) W) :
    |uAmp A e w * airyWindowDensity w -
        remA A (w + e w) * airyWindowDensity (w + e w) * (1 + deriv e w)| ≤
      Kp * (B * e0 * w ^ (-(1 / 2) : ℝ) + (B * δ1 + (|deriv A 0| + B) * δ2) * w ^ (1 / 2 : ℝ)) := by
  have hW := H.hW
  have hw0 : 0 < w := by linarith only [hw.1]
  have hwW : w ∈ Icc (0 : ℝ) W := ⟨hw0.le, hw.2⟩
  have hB := H.hB; have he0 := H.he0
  obtain ⟨h1, h2, -⟩ := H.heb w hwW
  have hel := abs_le.mp h1
  have hφ : w + e w ∈ Icc (-1 : ℝ) (W + 1) := by
    constructor <;> linarith only [hel.1, hel.2, hw.1, hw.2, H.he0']
  have hR : |remA A (w + e w)| ≤ 2 * B * w ^ 2 := by
    refine (H.rem_bd hφ).2.trans ?_
    have : (w + e w) ^ 2 ≤ 2 * w ^ 2 := by
      nlinarith only [hel.1, hel.2, hw.1, H.he0']
    nlinarith only [this, H.hB]
  have hP2 := H.P2_bound hw
  have hrr := H.rr_bound hw
  have hρ := rho_le (by linarith only [hw.1] : (1 : ℝ) / 2 ≤ w)
  have hρ0 := rho_nonneg hw0.le
  have id1 : uAmp A e w * airyWindowDensity w -
        remA A (w + e w) * airyWindowDensity (w + e w) * (1 + deriv e w) =
      remA A (w + e w) * (airyWindowDensity w - airyWindowDensity (w + e w) * (1 + deriv e w)) -
        rr A e w * airyWindowDensity w := by
    rw [uAmp_eq H w]; ring
  rw [id1]
  have e1 : w ^ 2 * w ^ (-(5 / 2) : ℝ) = w ^ (-(1 / 2) : ℝ) := by
    rw [show w ^ 2 = w ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hw0]; norm_num
  have e2 : w ^ 2 * w ^ (-(3 / 2) : ℝ) = w ^ (1 / 2 : ℝ) := by
    rw [show w ^ 2 = w ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hw0]; norm_num
  have e3 : w * w ^ (-(3 / 2) : ℝ) = w ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_one_add' hw0.le (by norm_num)]; norm_num
  have m3 : w ^ (-(3 / 2) : ℝ) ≤ w ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hw.1 (by norm_num)
  have hxm := Real.rpow_pos_of_pos hw0 (-(1 / 2) : ℝ)
  have hxp := Real.rpow_pos_of_pos hw0 (1 / 2 : ℝ)
  have hx3 := Real.rpow_pos_of_pos hw0 (-(3 / 2) : ℝ)
  have hx5 := Real.rpow_pos_of_pos hw0 (-(5 / 2) : ℝ)
  have hK1 := K1c_nonneg; have hK2 := K2c_nonneg
  have hc5 : 0 ≤ K2c * (2 : ℝ) ^ (5 / 2 : ℝ) := by positivity
  have hc3 : 0 ≤ K1c * (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  -- term 1
  have T1 : |remA A (w + e w) * (airyWindowDensity w - airyWindowDensity (w + e w) * (1 + deriv e w))| ≤
      2 * (K2c * (2 : ℝ) ^ (5 / 2 : ℝ)) * (B * e0 * w ^ (-(1 / 2) : ℝ)) +
        2 * (K1c * (2 : ℝ) ^ (3 / 2 : ℝ)) * (B * δ1 * w ^ (1 / 2 : ℝ)) := by
    rw [abs_mul]
    have := mul_le_mul hR hP2 (abs_nonneg _) (by nlinarith only [H.hB, sq_nonneg w])
    refine this.trans (le_of_eq ?_)
    rw [← e1, ← e2]; ring
  -- term 2
  have T2 : |rr A e w * airyWindowDensity w| ≤
      3 * K1c * (B * e0 * w ^ (-(1 / 2) : ℝ)) + K1c * ((|deriv A 0| + B) * δ2 * w ^ (1 / 2 : ℝ)) := by
    rw [abs_mul, abs_of_nonneg hρ0]
    have hrr0 := abs_nonneg (rr A e w)
    have step : |rr A e w| * airyWindowDensity w ≤
        (B * e0 ^ 2 + 2 * B * e0 * w + (|deriv A 0| + B) * δ2 * w ^ 2) * (K1c * w ^ (-(3 / 2) : ℝ)) :=
      mul_le_mul hrr hρ hρ0 (by nlinarith only [hrr, hrr0])
    refine step.trans ?_
    have a1 : B * e0 ^ 2 * w ^ (-(3 / 2) : ℝ) ≤ B * e0 * w ^ (-(1 / 2) : ℝ) := by
      have : e0 ^ 2 ≤ e0 := by nlinarith only [H.he0, H.he0']
      calc B * e0 ^ 2 * w ^ (-(3 / 2) : ℝ) ≤ B * e0 * w ^ (-(3 / 2) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this H.hB) hx3.le
        _ ≤ B * e0 * w ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_left m3 (mul_nonneg H.hB H.he0)
    have a2 : 2 * B * e0 * w * w ^ (-(3 / 2) : ℝ) = 2 * (B * e0 * w ^ (-(1 / 2) : ℝ)) := by
      rw [← e3]; ring
    have a3 : (|deriv A 0| + B) * δ2 * w ^ 2 * w ^ (-(3 / 2) : ℝ) = (|deriv A 0| + B) * δ2 * w ^ (1 / 2 : ℝ) := by
      rw [mul_assoc _ (w ^ 2), e2]
    have : (B * e0 ^ 2 + 2 * B * e0 * w + (|deriv A 0| + B) * δ2 * w ^ 2) * (K1c * w ^ (-(3 / 2) : ℝ)) =
        K1c * (B * e0 ^ 2 * w ^ (-(3 / 2) : ℝ) + 2 * B * e0 * w * w ^ (-(3 / 2) : ℝ) +
          (|deriv A 0| + B) * δ2 * w ^ 2 * w ^ (-(3 / 2) : ℝ)) := by ring
    rw [this, a2, a3]
    have hq : 0 ≤ B * e0 * w ^ (-(1 / 2) : ℝ) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left a1 hK1, mul_nonneg hK1 hq]
  have := abs_sub (remA A (w + e w) * (airyWindowDensity w - airyWindowDensity (w + e w) * (1 + deriv e w)))
    (rr A e w * airyWindowDensity w)
  refine this.trans ?_
  have hq1 : 0 ≤ B * e0 * w ^ (-(1 / 2) : ℝ) := by positivity
  have hq2 : 0 ≤ B * δ1 * w ^ (1 / 2 : ℝ) := by
    have := H.hδ1; positivity
  have hq3 : 0 ≤ (|deriv A 0| + B) * δ2 * w ^ (1 / 2 : ℝ) := by
    have := H.hδ2; have := H.hB; positivity
  unfold Kp
  nlinarith only [T1, T2, hq1, hq2, hq3, hK1, hc3, hc5, mul_nonneg hK1 hq3, mul_nonneg hc3 hq2, mul_nonneg hc5 hq1,
    mul_nonneg hK1 hq1]

end

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift.Hyp.far_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hyp.far_pt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift.uAmp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uAmp_eq

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift
