module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5S12
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Ups
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Pw
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidBand

/-!
# FIVE-U package E8, part 62: the mid-band height is a `WeightOn` function (step C5.2d, headline of the mid band)

`perturb_prod`: if `U`, `P_0` are `WOn A` and `q` is a signed function with `|q| ≤ T/2`, `|q'| ≤ D T/a`, `|q''| ≤ D T/a²`, `0 ≤ T ≤ P_0`, then
`U P_0 - U q` is `WOn A` with an explicit constant.  `midH_wOn`: the real-index version
`W(a) = Υ(a) [R Θ - q_sub + C_I R Θ S_1 + C_I S_2]` of the height of `cts:design` is `WOn (3N)` with a constant independent of `C_I`, and agrees at
every integer `2 a_0 ≤ k ≤ N` with the bracket of `coshm1` (`coshm1_mid_eq`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open OuterStrip UpperDesign UpperE1 FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- Pointwise bounds of `U q`. -/
lemma prod_jets {a KU D U U1 U2 qs q1 q2 T : ℝ} (ha : 1 ≤ a) (hKU : 0 ≤ KU) (_hD : 0 ≤ D) (hU : 0 < U) (_hT : 0 ≤ T)
    (hU1 : |U1| ≤ KU * U / a) (hU2 : |U2| ≤ KU * U / a ^ 2) (hq : |qs| ≤ T / 2) (hq1 : |q1| ≤ D * T / a)
    (hq2 : |q2| ≤ D * T / a ^ 2) :
    |U * qs| ≤ U * T / 2 ∧ |U1 * qs + U * q1| ≤ (KU / 2 + D) * (U * T) / a ∧
      |U2 * qs + 2 * U1 * q1 + U * q2| ≤ (KU / 2 + 2 * KU * D + D) * (U * T) / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hU]
    calc U * |qs| ≤ U * (T / 2) := mul_le_mul_of_nonneg_left hq hU.le
      _ = U * T / 2 := by ring
  · have t1 : |U1 * qs| ≤ KU / 2 * (U * T) / a := by
      rw [abs_mul]
      calc |U1| * |qs| ≤ (KU * U / a) * (T / 2) := mul_le_mul hU1 hq (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have t2 : |U * q1| ≤ D * (U * T) / a := by
      rw [abs_mul, abs_of_pos hU]
      calc U * |q1| ≤ U * (D * T / a) := mul_le_mul_of_nonneg_left hq1 hU.le
        _ = _ := by ring
    calc _ ≤ |U1 * qs| + |U * q1| := abs_add_le _ _
      _ ≤ KU / 2 * (U * T) / a + D * (U * T) / a := add_le_add t1 t2
      _ = _ := by ring
  · have t1 : |U2 * qs| ≤ KU / 2 * (U * T) / a ^ 2 := by
      rw [abs_mul]
      calc |U2| * |qs| ≤ (KU * U / a ^ 2) * (T / 2) := mul_le_mul hU2 hq (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have t2 : |2 * U1 * q1| ≤ 2 * KU * D * (U * T) / a ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |U1| * |q1| ≤ 2 * (KU * U / a) * (D * T / a) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hU1 (by norm_num)) hq1 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have t3 : |U * q2| ≤ D * (U * T) / a ^ 2 := by
      rw [abs_mul, abs_of_pos hU]
      calc U * |q2| ≤ U * (D * T / a ^ 2) := mul_le_mul_of_nonneg_left hq2 hU.le
        _ = _ := by ring
    calc _ ≤ |U2 * qs| + |2 * U1 * q1| + |U * q2| := by
          calc _ ≤ |U2 * qs + 2 * U1 * q1| + |U * q2| := abs_add_le _ _
            _ ≤ _ := by gcongr; exact abs_add_le _ _
      _ ≤ KU / 2 * (U * T) / a ^ 2 + 2 * KU * D * (U * T) / a ^ 2 + D * (U * T) / a ^ 2 := by gcongr
      _ = _ := by ring

/-- **`U P_0 - U q` is `WOn`.** -/
lemma perturb_prod {A KU C0 D : ℝ} {U P0 T qs q1 q2 : ℝ → ℝ} (hU : WOn A U KU) (hP0 : WOn A P0 C0) (hD : 0 ≤ D)
    (hT : ∀ a : ℝ, 1 ≤ a → a ≤ A → 0 ≤ T a ∧ T a ≤ P0 a)
    (hd0 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt qs (q1 a) a)
    (hd1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt q1 (q2 a) a)
    (hq : ∀ a : ℝ, 1 ≤ a → a ≤ A → |qs a| ≤ T a / 2)
    (hq1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |q1 a| ≤ D * T a / a)
    (hq2 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |q2 a| ≤ D * T a / a ^ 2) :
    WOn A (fun a => U a * P0 a + -(U a * qs a))
      (2 * ((KU + C0 + 2 * KU * C0) + (KU / 2 + 2 * KU * D + D))) := by
  obtain ⟨U1, U2, hU⟩ := hU
  obtain ⟨P1, P2, hP0⟩ := hP0
  have hKU := hU.c0
  have hP := hU.mul hP0
  have hD' : 0 ≤ KU / 2 + 2 * KU * D + D := by positivity
  have hb : ∀ a : ℝ, 1 ≤ a → a ≤ A → |U a * qs a| ≤ U a * T a / 2 ∧
      |U1 a * qs a + U a * q1 a| ≤ (KU / 2 + D) * (U a * T a) / a ∧
      |U2 a * qs a + 2 * U1 a * q1 a + U a * q2 a| ≤ (KU / 2 + 2 * KU * D + D) * (U a * T a) / a ^ 2 :=
    fun a ha haA => prod_jets ha hKU hD (hU.pos a ha haA) (hT a ha haA).1 (by simpa using hU.b1 a ha haA)
      (hU.b2 a ha haA) (hq a ha haA) (hq1 a ha haA) (hq2 a ha haA)
  have hUT : ∀ a : ℝ, 1 ≤ a → a ≤ A → U a * T a ≤ U a * P0 a := fun a ha haA =>
    mul_le_mul_of_nonneg_left (hT a ha haA).2 (hU.pos a ha haA).le
  have hres := WeightOn.perturb (q := fun a => -(U a * qs a)) (q1 := fun a => -(U1 a * qs a + U a * q1 a))
    (q2 := fun a => -(U2 a * qs a + 2 * U1 a * q1 a + U a * q2 a)) hP hD'
    (fun a ha haA => ((hU.d0 a ha haA).mul (hd0 a ha haA)).neg.congr_deriv (by ring))
    (fun a ha haA => by
      have := (((hU.d1 a ha haA).mul (hd0 a ha haA)).add ((hU.d0 a ha haA).mul (hd1 a ha haA))).neg
      exact this.congr_deriv (by ring))
    (fun a ha haA => by
      rw [abs_neg]
      exact (hb a ha haA).1.trans (by have := hUT a ha haA; linarith only [this]))
    (fun a ha haA => by
      rw [abs_neg]
      refine (hb a ha haA).2.1.trans ?_
      have := hUT a ha haA
      have h0 : 0 ≤ U a * T a := mul_nonneg (hU.pos a ha haA).le (hT a ha haA).1
      have ha0 : 0 < a := by linarith
      rw [div_le_div_iff_of_pos_right ha0]
      nlinarith only [mul_le_mul_of_nonneg_left this hD', mul_le_mul_of_nonneg_right
        (show KU / 2 + D ≤ KU / 2 + 2 * KU * D + D by nlinarith only [mul_nonneg hKU hD]) h0])
    (fun a ha haA => by
      rw [abs_neg]
      refine (hb a ha haA).2.2.trans ?_
      have := hUT a ha haA
      have ha0 : 0 < a ^ 2 := by positivity
      rw [div_le_div_iff_of_pos_right ha0]
      nlinarith only [this, hKU, hD, mul_le_mul_of_nonneg_left this hD'])
  exact ⟨_, _, hres⟩

/-- **The mid-band height over `D : UpperDatum` is a `WeightOn` function.** -/
theorem midHOf_wOn (D : OuterStrip.UpperDatum) :
    ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ CI : ℝ, 0 < CI → ∃ W : ℝ → ℝ, WOn (3 * (Nsplit P c : ℝ)) W K ∧
      ∀ k : ℕ, 2 * a0 ≤ (k : ℝ) → (k : ℝ) ≤ (Nsplit P c : ℝ) →
        W k = Upsilon c (chiTildeOf D.toOuterTipDatum P c (k : ℝ)) k *
          (Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c (k : ℝ)) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTildeOf D.toOuterTipDatum P c (k : ℝ))) * |airyZero k|))) -
            qSubOf D P c (chiTildeOf D.toOuterTipDatum P c (k : ℝ)) +
            CI * Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c (k : ℝ)) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTildeOf D.toOuterTipDatum P c (k : ℝ))) * |airyZero k|))) *
              ((k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
                lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c) +
            CI * (c ^ (-(2 / 3) : ℝ) * tauReg P c (aOfX (chiTildeOf D.toOuterTipDatum P c (k : ℝ))) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
              c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) + c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) +
              c ^ (-2 : ℝ) * (k : ℝ))) := by
  obtain ⟨a0, ha0, νu, hνu, hU⟩ := upsilonOf_wOn D.toOuterTipDatum
  obtain ⟨νr, hνr, hR⟩ := rdelAOf_wOn D.toOuterTipDatum
  obtain ⟨νθ, hνθ, hθ⟩ := thetaAOf_wOn D.toOuterTipDatum
  obtain ⟨K1, hK1, hS1⟩ := s1_wOn
  obtain ⟨ν2, hν2, hS2⟩ := s2Of_wOn D.toOuterTipDatum
  obtain ⟨νq, hνq, hq⟩ := qsub_regOf D
  have hk := kTip_pos
  refine ⟨a0, ha0, min (min (min νu νr) (min νθ ν2)) (min νq (kTip / 16)),
    lt_min (lt_min (lt_min hνu hνr) (lt_min hνθ hν2)) (lt_min hνq (by positivity)), fun P hν => ?_⟩
  have h1 : P.ν0 ≤ νu := hν.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have h2 : P.ν0 ≤ νr := hν.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have h3 : P.ν0 ≤ νθ := hν.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have h4 : P.ν0 ≤ ν2 := hν.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have h5 : P.ν0 ≤ νq := hν.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h6 : P.ν0 ≤ kTip / 10 := by
    have := hν.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith only [this, hk]
  obtain ⟨KU, c1u, hKU, hc1u, hUc⟩ := hU P h1
  obtain ⟨KR, c1r, hKR, hc1r, hRc⟩ := hR P h2
  obtain ⟨Kθ, c1θ, hKθ, hc1θ, hθc⟩ := hθ P h3
  obtain ⟨K2, c1s, hK2, hc1s, hS2c⟩ := hS2 P h4
  obtain ⟨Kq, c1q, hD, hc1q, hqc⟩ := hq P h5
  obtain ⟨c1m, hc1m, hqeq⟩ := qs_eq_qSubOf D P h6
  set KT : ℝ := KR + Kθ + 2 * KR * Kθ with hKT
  set Kp : ℝ := KT + max 0 K1 + 2 * KT * max 0 K1 with hKp
  set C0 : ℝ := max Kp K2 with hC0
  have hKT0 : 0 ≤ KT := by positivity
  have hKp0 : 0 ≤ Kp := by have := le_max_left 0 K1; positivity
  refine ⟨2 * ((KU + C0 + 2 * KU * C0) + (KU / 2 + 2 * KU * Kq + Kq)),
    max (max (max (max c1u c1r) (max c1θ c1s)) (max c1q c1m)) 2, by have := le_max_left Kp K2; positivity,
    le_trans (by norm_num) (le_max_right _ _), fun c hc CI hCI => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcu, hcr⟩, hcθ, hcs⟩, hcq, hcm⟩, hc2⟩ := hc
  have hc1 : 1 < c := by linarith
  obtain ⟨U, hUw, hUk⟩ := hUc c hcu
  have hRw := hRc c hcr
  have hθw := hθc c hcθ
  have hT := hRw.mul hθw
  have hS1w := (hS1 (3 * (Nsplit P c : ℝ)) c hc1).const_mul CI hCI
  have h1S := (WOn.const (3 * (Nsplit P c : ℝ)) one_pos).add hS1w
  have hPr := hT.mul h1S
  have hS2w := (hS2c c hcs).const_mul CI hCI
  have hP0 := hPr.add hS2w
  obtain ⟨q1, q2, hqd⟩ := hqc c hcq
  have hS1p : ∀ a : ℝ, 1 ≤ a → a ≤ 3 * (Nsplit P c : ℝ) → 0 < S1v c a := fun a ha haA =>
    (hS1 (3 * (Nsplit P c : ℝ)) c hc1).pos ha haA
  have hS2p : ∀ a : ℝ, 1 ≤ a → a ≤ 3 * (Nsplit P c : ℝ) → 0 < S2vOf D.toOuterTipDatum P c a := fun a ha haA =>
    (hS2c c hcs).pos ha haA
  have hfin := perturb_prod (T := fun a => Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c a) *
      thAmpOf D.toOuterTipDatum P c a) (qs := qsAmpOf D P c)
    (q1 := q1) (q2 := q2) hUw hP0 hD (fun a ha haA => by
      have hRp := hRw.pos ha haA
      have hθp := hθw.pos ha haA
      have hRθ : 0 < Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c a) * thAmpOf D.toOuterTipDatum P c a :=
        mul_pos hRp hθp
      refine ⟨hRθ.le, ?_⟩
      have a1 := hS1p a ha haA
      have a2 := hS2p a ha haA
      show Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c a) * thAmpOf D.toOuterTipDatum P c a ≤
        Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c a) * thAmpOf D.toOuterTipDatum P c a * (1 + CI * S1v c a) +
          CI * S2vOf D.toOuterTipDatum P c a
      nlinarith only [mul_pos hRθ (mul_pos hCI a1), mul_pos hCI a2])
    (fun a ha haA => (hqd a ha haA).1) (fun a ha haA => (hqd a ha haA).2.1)
    (fun a ha haA => (hqd a ha haA).2.2.1) (fun a ha haA => (hqd a ha haA).2.2.2.1)
    (fun a ha haA => (hqd a ha haA).2.2.2.2)
  refine ⟨_, hfin, fun k hk2 hkN => ?_⟩
  have hk2' : (2 : ℝ) ≤ k := by linarith only [ha0, hk2]
  have hN0 : (0 : ℝ) ≤ (Nsplit P c : ℝ) := Nat.cast_nonneg _
  have hUk' := hUk k hk2 (by linarith only [hkN, hN0])
  have hk2n : 2 ≤ k := by exact_mod_cast hk2'
  have hkNn : k ≤ Nsplit P c := by exact_mod_cast hkN
  have hqe := hqeq c hcm k hk2n hkNn
  have habs := abs_airyZero_eq k (by omega)
  show U k * (Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c (k : ℝ)) * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) *
        tauReg P c (aOfX (chiTildeOf D.toOuterTipDatum P c (k : ℝ))) * (kappaComb * airySite (k : ℝ))))) *
        (1 + CI * S1v c (k : ℝ)) +
      CI * S2vOf D.toOuterTipDatum P c (k : ℝ)) + -(U k * qsAmpOf D P c (k : ℝ)) = _
  rw [hUk', hqe, habs]
  unfold S1v S2vOf
  ring

/-- **The mid-band height at the integer sites is `coshm1Of D`**. -/
theorem midHOf_coshm1 (D : OuterStrip.UpperDatum) :
    ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ W : ℝ → ℝ, WOn (3 * (Nsplit P0 c : ℝ)) W K ∧
      ∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → (k : ℝ) ≤ (Nsplit P0 c : ℝ) → W k = coshm1Of D P c k := by
  obtain ⟨a0, ha0, νs, hνs, h⟩ := midHOf_wOn D
  refine ⟨a0, ha0, νs, hνs, fun P0 hν => ?_⟩
  obtain ⟨K, c1, hK, hc1, hc⟩ := h P0 hν
  refine ⟨K, c1, hK, hc1, fun c hcc P hP => ?_⟩
  obtain ⟨W, hW, hWk⟩ := hc c hcc P.CI (by linarith [P.one_le_CI])
  subst hP
  refine ⟨W, hW, fun k hk hk2 hkN => ?_⟩
  rw [hWk k hk2 hkN, coshm1Of_mid_eq D P c k (by omega) (by exact_mod_cast hkN)]

/-- **The mid-band height is a `WeightOn` function.** -/
theorem midH_wOn : ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ CI : ℝ, 0 < CI → ∃ W : ℝ → ℝ, WOn (3 * (Nsplit P c : ℝ)) W K ∧
      ∀ k : ℕ, 2 * a0 ≤ (k : ℝ) → (k : ℝ) ≤ (Nsplit P c : ℝ) →
        W k = Upsilon c (chiTilde P c (k : ℝ)) k *
          (Rdel (delta P c) (chiTilde P c (k : ℝ)) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTilde P c (k : ℝ))) * |airyZero k|))) -
            qSub P c (chiTilde P c (k : ℝ)) +
            CI * Rdel (delta P c) (chiTilde P c (k : ℝ)) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTilde P c (k : ℝ))) * |airyZero k|))) *
              ((k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
                lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c) +
            CI * (c ^ (-(2 / 3) : ℝ) * tauReg P c (aOfX (chiTilde P c (k : ℝ))) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
              c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) + c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) +
              c ^ (-2 : ℝ) * (k : ℝ))) := by
  obtain ⟨a0, ha0, νs, hνs, h⟩ := midHOf_wOn virasoroUpperDatum
  refine ⟨a0, ha0, min νs (kTip / 10), lt_min hνs (by have := kTip_pos; positivity), fun P hν => ?_⟩
  obtain ⟨K, c1, hK, hc1, hc⟩ := h P (hν.trans (min_le_left _ _))
  obtain ⟨c1m, hc1m, hm⟩ := UpperE1.mid_point P (hν.trans (min_le_right _ _))
  refine ⟨K, max c1 c1m, hK, le_trans hc1 (le_max_left _ _), fun c hcc CI hCI => ?_⟩
  obtain ⟨W, hW, hWk⟩ := hc c ((le_max_left _ _).trans hcc) CI hCI
  have hc0 : 0 < c := by linarith [hc1, (le_max_left c1 c1m).trans hcc]
  have hfun := UpperE6.chiTildeOf_virasoro_fun P hc0
  refine ⟨W, hW, fun k hk2 hkN => ?_⟩
  have h1 := hWk k hk2 hkN
  have hxi : xiStar < chiTilde P c (k : ℝ) :=
    (hm c ((le_max_right _ _).trans hcc) k (by exact_mod_cast (by linarith only [ha0, hk2] : (2 : ℝ) ≤ k))
      (by exact_mod_cast hkN)).1
  have hqeq : qSubOf virasoroUpperDatum P c (chiTilde P c (k : ℝ)) = qSub P c (chiTilde P c (k : ℝ)) := by
    unfold qSubOf qSub
    change CsubUp (chiTilde P c (k : ℝ)) * c ^ (-(1 / 3) : ℝ) *
        (2 ^ (2 / 3 : ℝ) * kappaComb * sigmaHatOf virasoroOuterTipDatum P c (chiTilde P c (k : ℝ))) ^ (1 / 2 : ℝ) *
        Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTilde P c (k : ℝ))) * kappaComb *
          sigmaHatOf virasoroOuterTipDatum P c (chiTilde P c (k : ℝ)))) /
      combAmp (delta P c) (chiTilde P c (k : ℝ)) = _
    rw [sigmaHatOf_virasoro P c hxi.le]; rfl
  change W (k : ℝ) = Upsilon c (chiTildeOf virasoroOuterTipDatum P c (k : ℝ)) k *
      (Rdel (delta P c) (chiTildeOf virasoroOuterTipDatum P c (k : ℝ)) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTildeOf virasoroOuterTipDatum P c (k : ℝ))) * |airyZero k|))) -
        qSubOf virasoroUpperDatum P c (chiTildeOf virasoroOuterTipDatum P c (k : ℝ)) +
        CI * Rdel (delta P c) (chiTildeOf virasoroOuterTipDatum P c (k : ℝ)) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTildeOf virasoroOuterTipDatum P c (k : ℝ))) * |airyZero k|))) *
          ((k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
            lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c) +
        CI * (c ^ (-(2 / 3) : ℝ) * tauReg P c (aOfX (chiTildeOf virasoroOuterTipDatum P c (k : ℝ))) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
          c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) + c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) +
          c ^ (-2 : ℝ) * (k : ℝ))) at h1
  rwa [hfun, hqeq] at h1

/-- **The mid-band height at the integer sites is `coshm1`** (the constant `K` and the threshold `c_1` do not depend on the buffers
`C_I`, `n_0`). -/
theorem midH_coshm1 : ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ W : ℝ → ℝ, WOn (3 * (Nsplit P0 c : ℝ)) W K ∧
      ∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → (k : ℝ) ≤ (Nsplit P0 c : ℝ) → W k = coshm1 P c k := by
  obtain ⟨a0, ha0, νs, hνs, h⟩ := midH_wOn
  refine ⟨a0, ha0, νs, hνs, fun P0 hν => ?_⟩
  obtain ⟨K, c1, hK, hc1, hc⟩ := h P0 hν
  refine ⟨K, c1, hK, hc1, fun c hcc P hP => ?_⟩
  obtain ⟨W, hW, hWk⟩ := hc c hcc P.CI (by linarith [P.one_le_CI])
  subst hP
  refine ⟨W, hW, fun k hk hk2 hkN => ?_⟩
  rw [hWk k hk2 hkN, coshm1_mid_eq P c k (by omega) (by exact_mod_cast hkN)]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.midH_coshm1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midH_coshm1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.perturb_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perturb_prod

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.midH_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midH_wOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
