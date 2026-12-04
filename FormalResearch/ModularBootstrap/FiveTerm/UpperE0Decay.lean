module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Far

/-!
# FIVE-U package E0 (iii): decay of `Ψ_δ^{(j)}` on the far region `τ ≥ T`

`|Ψ^{(j)}(τ)| ≤ K τ^{-1/2-j}` for `τ ≥ T`, `j = 0, 1, 2`, uniformly in `δ ∈ (0, 1/4)` (`far_bounds`).
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE0
open OuterStrip FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Comb

lemma far_factsOf (D : OuterStripDatum) {T : ℝ} (hT : 0 < T) :
    ∃ A0 A1 A2 Cl CE : ℝ, 0 < A0 ∧ 0 < A1 ∧ 0 < A2 ∧ 0 < Cl ∧ 0 < CE ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ τ : ℝ, T ≤ τ →
        |D.dphi δ (langerTauInv τ)| ≤ A0 ∧
        |deriv (D.dphi δ) (langerTauInv τ)| ≤ A1 * Real.exp (-(D.decayRateX * langerTauInv τ)) ∧
        |deriv (deriv (D.dphi δ)) (langerTauInv τ)| ≤ A2 * Real.exp (-(D.decayRateX * langerTauInv τ)) ∧
        0 < (deriv langerTau (langerTauInv τ))⁻¹ ∧ (deriv langerTau (langerTauInv τ))⁻¹ ≤ 5 / 4 ∧
        |deriv (deriv langerTau) (langerTauInv τ)| ≤ Cl * τ ∧
        Real.exp (-(D.decayRateX * langerTauInv τ)) * τ ^ 3 ≤ CE := by
  obtain ⟨rB, hrB, hrB1, hfar⟩ := xinv_far hT
  obtain ⟨C0, hC0, hd0⟩ := dphiOf_abs_le D
  obtain ⟨C4, hC4, h4⟩ := outerS4aOf D
  obtain ⟨Cl, hCl, hl⟩ := langerTau_large hrB
  obtain ⟨CE, hCE, hE⟩ := exp_tau_cube_of_rate D.hDecayRateX_pos
  refine ⟨C0, C4 * rB ^ (-(1 : ℝ) / 2), C4 * rB ^ (-(3 : ℝ) / 2), Cl, CE, hC0, by positivity, by positivity, hCl, hCE,
    fun δ hδ0 hδ4 τ hτ => ?_⟩
  have hτ0 : 0 < τ := hT.trans_le hτ
  have hx := langerTauInv_gt hτ0
  have hxr : xiStar + rB ≤ langerTauInv τ := hfar τ hτ
  set x := langerTauInv τ with hxdef
  have hl' := hl x hxr
  have hmin : rB ≤ min (x - xiStar) 1 := le_min (by linarith) hrB1
  have e1 : (min (x - xiStar) 1) ^ (-(1 : ℝ) / 2) ≤ rB ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hrB hmin (by norm_num)
  have e2 : (min (x - xiStar) 1) ^ (-(3 : ℝ) / 2) ≤ rB ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hrB hmin (by norm_num)
  obtain ⟨h41, h42⟩ := h4 δ hδ0 hδ4 x hx
  have hE0 : 0 ≤ Real.exp (-(D.decayRateX * x)) := (Real.exp_pos _).le
  have hx0 : 0 < x := xiStar_pos.trans hx
  have hD := langerTau_deriv_ge hx.le
  have hDpos := deriv_langerTau_pos hx0
  refine ⟨hd0 δ x hx, ?_, ?_, inv_pos.mpr hDpos, ?_, ?_, hE τ hτ0⟩
  · calc |deriv (D.dphi δ) x| ≤ C4 * (min (x - xiStar) 1) ^ (-(1 : ℝ) / 2) * Real.exp (-(D.decayRateX * x)) := h41
      _ ≤ C4 * rB ^ (-(1 : ℝ) / 2) * Real.exp (-(D.decayRateX * x)) := by gcongr
  · calc |deriv (deriv (D.dphi δ)) x| ≤ C4 * (min (x - xiStar) 1) ^ (-(3 : ℝ) / 2) * Real.exp (-(D.decayRateX * x)) := h42
      _ ≤ C4 * rB ^ (-(3 : ℝ) / 2) * Real.exp (-(D.decayRateX * x)) := by gcongr
  · rw [inv_le_comm₀ hDpos (by norm_num)]
    linarith
  · have hτx : langerTau x = τ := langerTau_langerTauInv hτ0.le
    have h1 := hl'.2.2
    rw [hτx] at h1
    have h2 : (1 + x) ^ 2 ≥ 1 := by nlinarith
    calc |deriv (deriv langerTau) x| ≤ Cl * τ / (1 + x) ^ 2 := h1
      _ ≤ Cl * τ := div_le_self (by positivity) h2

lemma far_facts {T : ℝ} (hT : 0 < T) : ∃ A0 A1 A2 Cl CE : ℝ, 0 < A0 ∧ 0 < A1 ∧ 0 < A2 ∧ 0 < Cl ∧ 0 < CE ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ τ : ℝ, T ≤ τ →
      |dphi δ (langerTauInv τ)| ≤ A0 ∧
      |deriv (dphi δ) (langerTauInv τ)| ≤ A1 * Real.exp (-(π * langerTauInv τ)) ∧
      |deriv (deriv (dphi δ)) (langerTauInv τ)| ≤ A2 * Real.exp (-(π * langerTauInv τ)) ∧
      0 < (deriv langerTau (langerTauInv τ))⁻¹ ∧ (deriv langerTau (langerTauInv τ))⁻¹ ≤ 5 / 4 ∧
      |deriv (deriv langerTau) (langerTauInv τ)| ≤ Cl * τ ∧
      Real.exp (-(π * langerTauInv τ)) * τ ^ 3 ≤ CE :=
  far_factsOf virasoroOuterStripDatum hT

/-- The algebra of the second derivative: `q = τ^{-1/2}`. -/
lemma alg2 {q q0 E CE F F1 F2 p D2 tc τ A0 A1 A2 Cl : ℝ} (hq : 0 < q) (hq0 : q ≤ q0) (htc : 0 < tc) (hτ : 0 < τ)
    (hqτ : q ^ 2 * τ = 1) (hE : E ≤ CE * q ^ 6) (hCE : 0 < CE)
    (hF : |F| ≤ A0) (hF1 : |F1| ≤ A1 * E) (hF2 : |F2| ≤ A2 * E) (hp0 : 0 < p) (hp : p ≤ 5 / 4)
    (hD : |D2| ≤ Cl * τ) (hA1 : 0 < A1) (hA2 : 0 < A2) (hCl : 0 < Cl) :
    |F2 * p ^ 2 * (tc * q) + F1 * (-D2 * p ^ 3) * (tc * q) + 2 * (F1 * p * (tc * (-(1 / 2) * q ^ 3))) +
        F * (tc * (3 / 4 * q ^ 5))| ≤
      (A2 * CE * (25 / 16) * tc * q0 ^ 2 + A1 * CE * Cl * (125 / 64) * tc + A1 * CE * (5 / 4) * tc * q0 ^ 4 +
        A0 * tc * (3 / 4)) * q ^ 5 := by
  have hq2 : q ^ 2 ≤ q0 ^ 2 := pow_le_pow_left₀ hq.le hq0 2
  have hq4 : q ^ 4 ≤ q0 ^ 4 := pow_le_pow_left₀ hq.le hq0 4
  have hp2 : p ^ 2 ≤ (5 / 4) ^ 2 := pow_le_pow_left₀ hp0.le hp 2
  have hp3 : p ^ 3 ≤ (5 / 4) ^ 3 := pow_le_pow_left₀ hp0.le hp 3
  have hq5 : 0 < q ^ 5 := by positivity
  -- term 1
  have t1 : |F2 * p ^ 2 * (tc * q)| ≤ A2 * CE * (25 / 16) * tc * q0 ^ 2 * q ^ 5 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < p ^ 2), abs_of_pos (by positivity : 0 < tc * q)]
    have h1 : |F2| * p ^ 2 * (tc * q) ≤ (A2 * (CE * q ^ 6)) * (25 / 16) * (tc * q) := by
      have : |F2| ≤ A2 * (CE * q ^ 6) := hF2.trans (mul_le_mul_of_nonneg_left hE hA2.le)
      have h2 : p ^ 2 ≤ 25 / 16 := by linarith only [hp2, show ((5 : ℝ) / 4) ^ 2 = 25 / 16 by norm_num]
      gcongr
    refine h1.trans ?_
    have : A2 * (CE * q ^ 6) * (25 / 16) * (tc * q) = A2 * CE * (25 / 16) * tc * (q ^ 2 * q ^ 5) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ A2 * CE * (25 / 16) * tc)
    nlinarith only [this, hq5]
  -- term 2
  have t2 : |F1 * (-D2 * p ^ 3) * (tc * q)| ≤ A1 * CE * Cl * (125 / 64) * tc * q ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < p ^ 3),
      abs_of_pos (by positivity : 0 < tc * q)]
    have h1 : |F1| * (|D2| * p ^ 3) * (tc * q) ≤ (A1 * (CE * q ^ 6)) * ((Cl * τ) * (125 / 64)) * (tc * q) := by
      have : |F1| ≤ A1 * (CE * q ^ 6) := hF1.trans (mul_le_mul_of_nonneg_left hE hA1.le)
      have h2 : p ^ 3 ≤ 125 / 64 := by linarith only [hp3, show ((5 : ℝ) / 4) ^ 3 = 125 / 64 by norm_num]
      gcongr
    refine h1.trans (le_of_eq ?_)
    have : q ^ 7 * τ = q ^ 5 := by
      calc q ^ 7 * τ = q ^ 5 * (q ^ 2 * τ) := by ring
        _ = q ^ 5 := by rw [hqτ, mul_one]
    calc (A1 * (CE * q ^ 6)) * ((Cl * τ) * (125 / 64)) * (tc * q)
        = A1 * CE * Cl * (125 / 64) * tc * (q ^ 7 * τ) := by ring
      _ = _ := by rw [this]
  -- term 3
  have t3 : |2 * (F1 * p * (tc * (-(1 / 2) * q ^ 3)))| ≤ A1 * CE * (5 / 4) * tc * q0 ^ 4 * q ^ 5 := by
    have e : 2 * (F1 * p * (tc * (-(1 / 2) * q ^ 3))) = -(F1 * p * (tc * q ^ 3)) := by ring
    rw [e, abs_neg, abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos (by positivity : 0 < tc * q ^ 3)]
    have h1 : |F1| * p * (tc * q ^ 3) ≤ (A1 * (CE * q ^ 6)) * (5 / 4) * (tc * q ^ 3) := by
      have : |F1| ≤ A1 * (CE * q ^ 6) := hF1.trans (mul_le_mul_of_nonneg_left hE hA1.le)
      gcongr
    refine h1.trans ?_
    have : A1 * (CE * q ^ 6) * (5 / 4) * (tc * q ^ 3) = A1 * CE * (5 / 4) * tc * (q ^ 4 * q ^ 5) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hq4 (by positivity : 0 ≤ A1 * CE * (5 / 4) * tc)
    nlinarith only [this, hq5]
  -- term 4
  have t4 : |F * (tc * (3 / 4 * q ^ 5))| ≤ A0 * tc * (3 / 4) * q ^ 5 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < tc * (3 / 4 * q ^ 5))]
    have := mul_le_mul_of_nonneg_right hF (by positivity : 0 ≤ tc * (3 / 4 * q ^ 5))
    calc |F| * (tc * (3 / 4 * q ^ 5)) ≤ A0 * (tc * (3 / 4 * q ^ 5)) := this
      _ = A0 * tc * (3 / 4) * q ^ 5 := by ring
  calc _ ≤ |F2 * p ^ 2 * (tc * q) + F1 * (-D2 * p ^ 3) * (tc * q) + 2 * (F1 * p * (tc * (-(1 / 2) * q ^ 3)))| +
        |F * (tc * (3 / 4 * q ^ 5))| := abs_add_le _ _
    _ ≤ (|F2 * p ^ 2 * (tc * q) + F1 * (-D2 * p ^ 3) * (tc * q)| + |2 * (F1 * p * (tc * (-(1 / 2) * q ^ 3)))|) +
        |F * (tc * (3 / 4 * q ^ 5))| := by gcongr; exact abs_add_le _ _
    _ ≤ ((|F2 * p ^ 2 * (tc * q)| + |F1 * (-D2 * p ^ 3) * (tc * q)|) + |2 * (F1 * p * (tc * (-(1 / 2) * q ^ 3)))|) +
        |F * (tc * (3 / 4 * q ^ 5))| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by nlinarith only [t1, t2, t3, t4]

lemma alg1 {q q0 E CE F F1 p tc A0 A1 : ℝ} (hq : 0 < q) (hq0 : q ≤ q0) (htc : 0 < tc)
    (hE : E ≤ CE * q ^ 6) (hCE : 0 < CE) (hF : |F| ≤ A0) (hF1 : |F1| ≤ A1 * E) (hp0 : 0 < p) (hp : p ≤ 5 / 4)
    (hA1 : 0 < A1) :
    |F1 * p * (tc * q) + F * (tc * (-(1 / 2) * q ^ 3))| ≤
      (A1 * CE * (5 / 4) * tc * q0 ^ 4 + A0 * tc * (1 / 2)) * q ^ 3 := by
  have hq4 : q ^ 4 ≤ q0 ^ 4 := pow_le_pow_left₀ hq.le hq0 4
  have hq3 : 0 < q ^ 3 := by positivity
  have t1 : |F1 * p * (tc * q)| ≤ A1 * CE * (5 / 4) * tc * q0 ^ 4 * q ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos (by positivity : 0 < tc * q)]
    have h1 : |F1| * p * (tc * q) ≤ (A1 * (CE * q ^ 6)) * (5 / 4) * (tc * q) := by
      have : |F1| ≤ A1 * (CE * q ^ 6) := hF1.trans (mul_le_mul_of_nonneg_left hE hA1.le)
      gcongr
    refine h1.trans ?_
    have : A1 * (CE * q ^ 6) * (5 / 4) * (tc * q) = A1 * CE * (5 / 4) * tc * (q ^ 4 * q ^ 3) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hq4 (by positivity : 0 ≤ A1 * CE * (5 / 4) * tc)
    nlinarith only [this, hq3]
  have t2 : |F * (tc * (-(1 / 2) * q ^ 3))| ≤ A0 * tc * (1 / 2) * q ^ 3 := by
    have e : F * (tc * (-(1 / 2) * q ^ 3)) = -(F * (tc * (1 / 2 * q ^ 3))) := by ring
    rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < tc * (1 / 2 * q ^ 3))]
    have := mul_le_mul_of_nonneg_right hF (by positivity : 0 ≤ tc * (1 / 2 * q ^ 3))
    calc |F| * (tc * (1 / 2 * q ^ 3)) ≤ A0 * (tc * (1 / 2 * q ^ 3)) := this
      _ = A0 * tc * (1 / 2) * q ^ 3 := by ring
  calc _ ≤ |F1 * p * (tc * q)| + |F * (tc * (-(1 / 2) * q ^ 3))| := abs_add_le _ _
    _ ≤ _ := by nlinarith only [t1, t2]

lemma alg0 {q F tc A0 : ℝ} (hq : 0 < q) (htc : 0 < tc) (hF : |F| ≤ A0) : |F * (tc * q)| ≤ A0 * tc * q := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < tc * q)]
  calc |F| * (tc * q) ≤ A0 * (tc * q) := mul_le_mul_of_nonneg_right hF (by positivity)
    _ = A0 * tc * q := by ring

lemma rpow_neg_half_facts {τ : ℝ} (hτ : 0 < τ) :
    0 < τ ^ (-(1 / 2) : ℝ) ∧ (τ ^ (-(1 / 2) : ℝ)) ^ 2 * τ = 1 ∧
      τ ^ (-(3 / 2) : ℝ) = (τ ^ (-(1 / 2) : ℝ)) ^ 3 ∧ τ ^ (-(5 / 2) : ℝ) = (τ ^ (-(1 / 2) : ℝ)) ^ 5 ∧
      (τ ^ (-(1 / 2) : ℝ)) ^ 6 * τ ^ 3 = 1 := by
  have hp := Real.rpow_pos_of_pos hτ (-(1 / 2) : ℝ)
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    have : τ = τ ^ (1 : ℝ) := (Real.rpow_one τ).symm
    nth_rewrite 2 [this]
    rw [← Real.rpow_add hτ]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le, ← Real.rpow_natCast τ 3, ← Real.rpow_add hτ]; norm_num

/-- **Far bounds over any `D : OuterStripDatum`** (`E0 (iii)`): for `τ ≥ T`,
`|Ψ| ≤ K τ^{-1/2}`, `|Ψ'| ≤ K τ^{-3/2}`, `|Ψ''| ≤ K τ^{-5/2}`, uniformly in `δ ∈ (0, 1/4)`. -/
theorem far_boundsOf (D : OuterStripDatum) {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ τ : ℝ, T ≤ τ →
      |psiPosOf D δ τ| ≤ K * τ ^ (-(1 / 2) : ℝ) ∧ |deriv (psiPosOf D δ) τ| ≤ K * τ ^ (-(3 / 2) : ℝ) ∧
        |deriv (deriv (psiPosOf D δ)) τ| ≤ K * τ ^ (-(5 / 2) : ℝ) := by
  obtain ⟨A0, A1, A2, Cl, CE, hA0, hA1, hA2, hCl, hCE, hfacts⟩ := far_factsOf D hT
  have hC := tipC_pos
  set tc : ℝ := tipC⁻¹ with htc
  have htc0 : 0 < tc := inv_pos.mpr hC
  set q0 : ℝ := T ^ (-(1 / 2) : ℝ) with hq0
  set K0 : ℝ := A0 * tc with hK0
  set K1 : ℝ := A1 * CE * (5 / 4) * tc * q0 ^ 4 + A0 * tc * (1 / 2) with hK1
  set K2 : ℝ := A2 * CE * (25 / 16) * tc * q0 ^ 2 + A1 * CE * Cl * (125 / 64) * tc + A1 * CE * (5 / 4) * tc * q0 ^ 4 +
    A0 * tc * (3 / 4) with hK2
  have hq00 : 0 < q0 := Real.rpow_pos_of_pos hT _
  refine ⟨K0 + K1 + K2 + 1, by positivity, fun δ hδ0 hδ4 τ hτ => ?_⟩
  have hτ0 : 0 < τ := hT.trans_le hτ
  obtain ⟨hF, hF1, hF2, hp0, hp, hD, hE⟩ := hfacts δ hδ0 hδ4 τ hτ
  obtain ⟨hq, hqτ, hq3, hq5, hq6⟩ := rpow_neg_half_facts hτ0
  set q : ℝ := τ ^ (-(1 / 2) : ℝ) with hqdef
  have hqle : q ≤ q0 := Real.rpow_le_rpow_of_nonpos hT hτ (by norm_num)
  set E : ℝ := Real.exp (-(D.decayRateX * langerTauInv τ)) with hEdef
  have hEq : E ≤ CE * q ^ 6 := by
    calc E = E * τ ^ 3 * q ^ 6 := by
          have : q ^ 6 * τ ^ 3 = 1 := hq6
          calc E = E * (q ^ 6 * τ ^ 3) := by rw [this, mul_one]
            _ = E * τ ^ 3 * q ^ 6 := by ring
      _ ≤ CE * q ^ 6 := mul_le_mul_of_nonneg_right hE (by positivity)
  have hhh : hh τ = tc * q := rfl
  have hq5' : 0 < q ^ 5 := by positivity
  have hq3' : 0 < q ^ 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [psiPosOf_eq D hτ0, hhh]
    have := alg0 hq htc0 hF
    calc _ ≤ A0 * tc * q := this
      _ ≤ (K0 + K1 + K2 + 1) * q := by
        apply mul_le_mul_of_nonneg_right _ hq.le
        have : 0 ≤ K1 := by positivity
        have : 0 ≤ K2 := by positivity
        linarith
  · rw [deriv_psiPosOf_eq D hτ0, hq3]
    unfold Psi1Of
    rw [hq3, hhh]
    have := alg1 hq hqle htc0 hEq hCE hF hF1 hp0 hp hA1
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_right _ hq3'.le
    have : 0 ≤ K0 := by positivity
    have : 0 ≤ K2 := by positivity
    linarith
  · rw [deriv2_psiPosOf_eq D hτ0, hq5]
    simp only [Psi2Of]
    rw [hq3, hq5, hhh]
    have := alg2 hq hqle htc0 hτ0 hqτ hEq hCE hF hF1 hF2 hp0 hp hD hA1 hA2 hCl
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_right _ hq5'.le
    have : 0 ≤ K0 := by positivity
    have : 0 ≤ K1 := by positivity
    linarith

/-- **Far bounds for `psiDeltaOf D`** (`D : OuterTipDatum`). -/
theorem far_boundsOf_tip (D : OuterTipDatum) {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ τ : ℝ, T ≤ τ →
      |psiDeltaOf D δ τ| ≤ K * τ ^ (-(1 / 2) : ℝ) ∧ |deriv (psiDeltaOf D δ) τ| ≤ K * τ ^ (-(3 / 2) : ℝ) ∧
        |deriv (deriv (psiDeltaOf D δ)) τ| ≤ K * τ ^ (-(5 / 2) : ℝ) := by
  obtain ⟨K, hK, H⟩ := far_boundsOf D.toOuterStripDatum hT
  refine ⟨K, hK, fun δ hδ0 hδ4 τ hτ => ?_⟩
  have hτ0 : 0 < τ := hT.trans_le hτ
  have h0 : psiDeltaOf D δ τ = psiPosOf D.toOuterStripDatum δ τ := by
    unfold psiDeltaOf psiPosOf; simp only [hτ0, ↓reduceIte]
  rw [h0, deriv_psiDeltaOf_eq D hτ0, deriv2_psiDeltaOf_eq D hτ0,
    ← deriv_psiPosOf_eq D.toOuterStripDatum hτ0, ← deriv2_psiPosOf_eq D.toOuterStripDatum hτ0]
  exact H δ hδ0 hδ4 τ hτ

/-- **Far bounds.**  For `τ ≥ T`: `|Ψ| ≤ K τ^{-1/2}`, `|Ψ'| ≤ K τ^{-3/2}`, `|Ψ''| ≤ K τ^{-5/2}`, uniformly in `δ ∈ (0, 1/4)`. -/
theorem far_bounds {T : ℝ} (hT : 0 < T) : ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ τ : ℝ, T ≤ τ →
    |psiDelta δ τ| ≤ K * τ ^ (-(1 / 2) : ℝ) ∧ |deriv (psiDelta δ) τ| ≤ K * τ ^ (-(3 / 2) : ℝ) ∧
      |deriv (deriv (psiDelta δ)) τ| ≤ K * τ ^ (-(5 / 2) : ℝ) := by
  obtain ⟨K, hK, H⟩ := far_boundsOf virasoroOuterStripDatum hT
  refine ⟨K, hK, fun δ hδ0 hδ4 τ hτ => ?_⟩
  have hτ0 : 0 < τ := hT.trans_le hτ
  have h0 : psiDelta δ τ = psiPosOf virasoroOuterStripDatum δ τ := by
    unfold psiDelta psiPosOf; simp only [hτ0, ↓reduceIte]; rfl
  have h1 := H δ hδ0 hδ4 τ hτ
  rw [deriv_psiPosOf_eq virasoroOuterStripDatum hτ0, deriv2_psiPosOf_eq virasoroOuterStripDatum hτ0] at h1
  rw [h0, deriv_psiDelta_eq hτ0, deriv2_psiDelta_eq hτ0]
  exact h1

end FormalResearch.ModularBootstrap.FiveTerm.UpperE0
