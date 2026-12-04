module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5QAmp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Mid

/-!
# FIVE-U package E8, part 60: `q_sub` is a regular perturbation of `R Θ` (step C5.2d)

`gAmp_wOn`: the positive part `g(a) = c^{-1/3}(2^{2/3}κ s_Ai(a))^{1/2} φ_F(δ, χ̃_a)` of `q_sub` is `WOn (3N)`.  `qsub_reg`: the signed function
`q(a) = C^up_sub(χ̃_a) g(a) e^{-A(a)}` has `|q| ≤ T/2`, `|q'| ≤ D T/a`, `|q''| ≤ D T/a²` on `[1, 3N]` with `T = R_δ(χ̃_a) Θ(a)`, and agrees with
`qSub P c (χ̃ k)` at the integers `2 ≤ k ≤ N` (`qs_eq_qSub`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open OuterStrip UpperDesign UpperE1 FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- `Θ^{(D)}(a) = 1 - e^{-A^{(D)}(a)}`. -/
noncomputable def thAmpOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (c a : ℝ) : ℝ :=
  1 - eAmpOf D P c a

/-- The signed `q_sub` at real index over `D : UpperDatum`. -/
noncomputable def qsAmpOf (D : OuterStrip.UpperDatum) (P : CutoffParams) (c a : ℝ) : ℝ :=
  D.CsubUp (chiTildeOf D.toOuterTipDatum P c a) * (gAmpOf D P c a * eAmpOf D.toOuterTipDatum P c a)

/-- `Θ(a) = 1 - e^{-A(a)}`. -/
noncomputable def thAmp (P : CutoffParams) (c a : ℝ) : ℝ := 1 - eAmp P c a

/-- The signed `q_sub` at real index. -/
noncomputable def qsAmp (P : CutoffParams) (c a : ℝ) : ℝ := CsubUp (chiTilde P c a) * (gAmp P c a * eAmp P c a)

lemma thAmpOf_virasoro_fun (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    thAmpOf virasoroOuterTipDatum P c = thAmp P c := by
  funext a; unfold thAmpOf thAmp; rw [eAmpOf_virasoro_fun P hc]

lemma qsAmpOf_virasoro_fun (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    qsAmpOf virasoroUpperDatum P c = qsAmp P c := by
  funext a; unfold qsAmpOf qsAmp
  change CsubUp (chiTildeOf virasoroOuterTipDatum P c a) *
      (gAmpOf virasoroUpperDatum P c a * eAmpOf virasoroOuterTipDatum P c a) = _
  rw [UpperE6.chiTildeOf_virasoro_fun P hc, gAmpOf_virasoro_fun P hc, eAmpOf_virasoro_fun P hc]

/-- The window `5/2 (3ν_0/k_tip)^{2/3} ≤ r` for `ν_0 ≤ k_tip/3 (2r/5)^{3/2}`. -/
lemma nu_window {r ν : ℝ} (hr : 0 < r) (hν0 : 0 < ν) (hν : ν ≤ kTip / 3 * (2 * r / 5) ^ (3 / 2 : ℝ)) :
    5 / 2 * (3 * ν / kTip) ^ (2 / 3 : ℝ) ≤ r := by
  have hk := kTip_pos
  have h1 : 3 * ν / kTip ≤ (2 * r / 5) ^ (3 / 2 : ℝ) := by
    rw [div_le_iff₀ hk]
    nlinarith only [hν, hk]
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [← Real.rpow_mul (by positivity)] at h2
  norm_num at h2
  linarith only [h2]

/-- `Q g e^{-A} ≤ 1 - e^{-A}` when `B g ≤ A` and `2 Q ≤ B`. -/
lemma qTheta2 {Q g2 A B : ℝ} (hQ : 0 ≤ Q) (hg : 0 ≤ g2) (hA : B * g2 ≤ A) (hB : 2 * Q ≤ B) :
    Q * g2 * Real.exp (-A) ≤ 1 - Real.exp (-A) := by
  set t : ℝ := B * g2 with ht
  have ht0 : 0 ≤ t := by
    have : 0 ≤ B := by linarith
    positivity
  have h1 : Q * g2 ≤ t / 2 := by
    have : 2 * Q * g2 ≤ B * g2 := mul_le_mul_of_nonneg_right hB hg
    linarith only [this]
  have h2 : Real.exp (-A) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith only [hA])
  have h3 : t * Real.exp (-t) ≤ 1 - Real.exp (-t) := by
    have h := Real.add_one_le_exp t
    have h2 : 0 < Real.exp (-t) := Real.exp_pos _
    have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    nlinarith only [h, h2, h3]
  have hex : 0 < Real.exp (-A) := Real.exp_pos _
  calc Q * g2 * Real.exp (-A) ≤ t / 2 * Real.exp (-A) := mul_le_mul_of_nonneg_right h1 hex.le
    _ ≤ t / 2 * Real.exp (-t) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 1 / 2 * (1 - Real.exp (-t)) := by nlinarith only [h3]
    _ ≤ 1 - Real.exp (-A) := by
        have : Real.exp (-A) ≤ Real.exp (-t) := h2
        have h4 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith only [this, h4]

/-- Jet bounds of `H = g E` with `E = 1 - Θ`. -/
lemma H_bounds {a Kg Kθ ζ Q1 T R Θ g E g1 g2 θ1 θ2 : ℝ} (ha : 1 ≤ a) (hKg : 0 ≤ Kg) (hKθ : 0 ≤ Kθ)
    (hΘ : 0 < Θ) (hT : T = R * Θ) (hE0 : 0 ≤ E) (hg0 : 0 < g)
    (hgE : g * E ≤ ζ * T) (hgR : g ≤ Q1 * R)
    (hg1 : |g1| ≤ Kg * g / a) (hg2 : |g2| ≤ Kg * g / a ^ 2) (hθ1 : |θ1| ≤ Kθ * Θ / a) (hθ2 : |θ2| ≤ Kθ * Θ / a ^ 2) :
    |g * E| ≤ ζ * T ∧ |g1 * E + g * (-θ1)| ≤ (Kg * ζ + Q1 * Kθ) * T / a ∧
      |g2 * E + 2 * g1 * (-θ1) + g * (-θ2)| ≤ (Kg * ζ + 2 * Kg * Q1 * Kθ + Q1 * Kθ) * T / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hgΘ : g * Θ ≤ Q1 * T := by
    rw [hT]; nlinarith only [mul_le_mul_of_nonneg_right hgR hΘ.le]
  refine ⟨by rw [abs_of_nonneg (mul_nonneg hg0.le hE0)]; exact hgE, ?_, ?_⟩
  · have t1 : |g1 * E| ≤ Kg * ζ * T / a := by
      rw [abs_mul, abs_of_nonneg hE0]
      calc |g1| * E ≤ Kg * g / a * E := mul_le_mul_of_nonneg_right hg1 hE0
        _ = Kg * (g * E) / a := by ring
        _ ≤ Kg * (ζ * T) / a := by gcongr
        _ = _ := by ring
    have t2 : |g * (-θ1)| ≤ Q1 * Kθ * T / a := by
      rw [abs_mul, abs_neg, abs_of_pos hg0]
      calc g * |θ1| ≤ g * (Kθ * Θ / a) := mul_le_mul_of_nonneg_left hθ1 hg0.le
        _ = Kθ * (g * Θ) / a := by ring
        _ ≤ Kθ * (Q1 * T) / a := by gcongr
        _ = _ := by ring
    calc _ ≤ |g1 * E| + |g * (-θ1)| := abs_add_le _ _
      _ ≤ _ := by
        have := add_le_add t1 t2
        calc _ ≤ Kg * ζ * T / a + Q1 * Kθ * T / a := this
          _ = _ := by ring
  · have t1 : |g2 * E| ≤ Kg * ζ * T / a ^ 2 := by
      rw [abs_mul, abs_of_nonneg hE0]
      calc |g2| * E ≤ Kg * g / a ^ 2 * E := mul_le_mul_of_nonneg_right hg2 hE0
        _ = Kg * (g * E) / a ^ 2 := by ring
        _ ≤ Kg * (ζ * T) / a ^ 2 := by gcongr
        _ = _ := by ring
    have t2 : |2 * g1 * (-θ1)| ≤ 2 * Kg * Q1 * Kθ * T / a ^ 2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : 2 * |g1| * |θ1| ≤ 2 * (Kg * g / a) * (Kθ * Θ / a) := by gcongr
      calc 2 * |g1| * |θ1| ≤ 2 * (Kg * g / a) * (Kθ * Θ / a) := h1
        _ = 2 * Kg * Kθ * (g * Θ) / a ^ 2 := by ring
        _ ≤ 2 * Kg * Kθ * (Q1 * T) / a ^ 2 := by gcongr
        _ = _ := by ring
    have t3 : |g * (-θ2)| ≤ Q1 * Kθ * T / a ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_pos hg0]
      calc g * |θ2| ≤ g * (Kθ * Θ / a ^ 2) := mul_le_mul_of_nonneg_left hθ2 hg0.le
        _ = Kθ * (g * Θ) / a ^ 2 := by ring
        _ ≤ Kθ * (Q1 * T) / a ^ 2 := by gcongr
        _ = _ := by ring
    calc _ ≤ |g2 * E| + |2 * g1 * (-θ1)| + |g * (-θ2)| := by
          calc _ ≤ |g2 * E + 2 * g1 * (-θ1)| + |g * (-θ2)| := abs_add_le _ _
            _ ≤ _ := by gcongr; exact abs_add_le _ _
      _ ≤ Kg * ζ * T / a ^ 2 + 2 * Kg * Q1 * Kθ * T / a ^ 2 + Q1 * Kθ * T / a ^ 2 := by gcongr
      _ = _ := by ring

/-- **`g^{(D)}` is `WOn (3N)`.** -/
theorem gAmpOf_wOn (D : OuterStrip.UpperDatum) :
    ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    WOn (3 * (Nsplit P c : ℝ)) (gAmpOf D P c) K := by
  obtain ⟨Cp, hCp, hp⟩ := phiFOf_weightOn D (r := 1) one_pos
  obtain ⟨Cs, hCs⟩ := airySite_wOn
  have hk := kTip_pos
  have hκ : 0 < kappaComb := kappaComb_pos
  refine ⟨min (kTip / 16) (kTip / 3 * (2 / 5 : ℝ) ^ (3 / 2 : ℝ)), lt_min (by positivity) (by positivity), fun P hν => ?_⟩
  have hν16 : P.ν0 ≤ kTip / 16 := hν.trans (min_le_left _ _)
  have hν0 := P.ν0_pos
  have hνr : 5 / 2 * (3 * P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ 1 :=
    nu_window (r := 1) one_pos hν0 (by have := hν.trans (min_le_right _ _); linarith only [this])
  obtain ⟨K, c1, hK, hc1, hc⟩ := comp_allOf D.toOuterTipDatum P hν16 one_pos hνr
  have hKδ := P.Kδ_pos
  have hCs0 : 0 ≤ Cs := (hCs 1).c0
  set Kp := Cp * K + Cp * K ^ 2 + Cp * K with hKp
  set Cr := |(1 / 2 : ℝ)| * Cs + |(1 / 2 : ℝ)| * |(1 / 2 : ℝ) - 1| * Cs ^ 2 + |(1 / 2 : ℝ)| * Cs with hCr
  have hKp0 : 0 ≤ Kp := by positivity
  have hCr0 : 0 ≤ Cr := by positivity
  refine ⟨Cr + Kp + 2 * Cr * Kp, max c1 ((16 * P.Kδ) ^ 2 + 1), by positivity, le_trans hc1 (le_max_left _ _), fun c hcc => ?_⟩
  simp only [max_le_iff] at hcc
  obtain ⟨hcc1, hcK⟩ := hcc
  have hc1' : 1 < c := by
    have : 0 < (16 * P.Kδ) ^ 2 := by positivity
    linarith
  have hc0 : 0 < c := by linarith
  have hδp := delta_pos P hc1'
  have hδq := delta_lt_quarter P hcK
  have hphi := hc c hcc1 (fun s => phiFOf D (delta P c) (xiStar + 1 / s)) Cp
    (fun B => by obtain ⟨w1, w2, h⟩ := hp B (delta P c) ⟨hδp, hδq.le⟩; exact ⟨w1, w2, h⟩)
  have hphi' : WOn (3 * (Nsplit P c : ℝ)) (fun a => phiFOf D (delta P c) (chiTildeOf D.toOuterTipDatum P c a)) Kp := by
    refine hphi.congr_pos fun a _ => ?_
    simp only [div_div_cancel₀ one_ne_zero, add_sub_cancel]
  have hsq := (((hCs (3 * (Nsplit P c : ℝ))).const_mul (2 ^ (2 / 3 : ℝ) * kappaComb) (by positivity)).rpow (1 / 2 : ℝ)).const_mul
    (c ^ (-(1 / 3) : ℝ)) (Real.rpow_pos_of_pos hc0 _)
  refine (hsq.mul hphi').congr_pos fun a _ => ?_
  unfold gAmpOf
  rw [mul_assoc (2 ^ (2 / 3 : ℝ)) kappaComb]

/-- **`g` is `WOn (3N)`.** -/
theorem gAmp_wOn : ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    WOn (3 * (Nsplit P c : ℝ)) (gAmp P c) K := by
  obtain ⟨νs, hνs, h⟩ := gAmpOf_wOn virasoroUpperDatum
  refine ⟨νs, hνs, fun P hν => ?_⟩
  obtain ⟨K, c1, hK, hc1, hc⟩ := h P hν
  refine ⟨K, c1, hK, hc1, fun c hcc => ?_⟩
  simpa only [gAmpOf_virasoro_fun P (show 0 < c by linarith)] using hc c hcc

/-- **`q_sub` at an integer site over `D : UpperDatum`.** -/
theorem qs_eq_qSubOf (D : OuterStrip.UpperDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P c →
      qsAmpOf D P c (k : ℝ) = qSubOf D P c (chiTildeOf D.toOuterTipDatum P c (k : ℝ)) := by
  obtain ⟨c1, hc1, hm⟩ := mid_pointOf D.toOuterTipDatum P hν
  refine ⟨c1, hc1, fun c hc k hk2 hkN => ?_⟩
  obtain ⟨-, htau, -⟩ := hm c hc k hk2 hkN
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hsig : sigmaHatOf D.toOuterTipDatum P c (chiTildeOf D.toOuterTipDatum P c (k : ℝ)) = airySite (k : ℝ) := by
    unfold sigmaHatOf; rw [htau]; field_simp
  unfold qsAmpOf gAmpOf eAmpOf ampAvOf qSubOf phiFOf combAmpOf
  rw [hsig, mul_assoc (2 ^ (2 / 3 : ℝ)) kappaComb (airySite (k : ℝ))]
  simp only [div_eq_mul_inv, mul_inv_rev, neg_div]
  ring_nf

/-- **`q_sub` at an integer site.** -/
theorem qs_eq_qSub (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P c → qsAmp P c (k : ℝ) = qSub P c (chiTilde P c (k : ℝ)) := by
  obtain ⟨c1, hc1, hm⟩ := mid_point P hν
  refine ⟨c1, hc1, fun c hc k hk2 hkN => ?_⟩
  obtain ⟨-, htau, -⟩ := hm c hc k hk2 hkN
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hsig : sigmaHat P c (chiTilde P c (k : ℝ)) = airySite (k : ℝ) := by
    unfold sigmaHat; rw [htau]; field_simp
  unfold qsAmp gAmp eAmp ampAv qSub phiF
  rw [hsig, mul_assoc (2 ^ (2 / 3 : ℝ)) kappaComb (airySite (k : ℝ))]
  ring_nf

/-- **`q_sub` is a regular perturbation of `R Θ` over `D : UpperDatum`.** -/
theorem qsub_regOf (D : OuterStrip.UpperDatum) :
    ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ Kq c1 : ℝ, 0 ≤ Kq ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∃ q1 q2 : ℝ → ℝ, ∀ a : ℝ, 1 ≤ a → a ≤ 3 * (Nsplit P c : ℝ) →
      HasDerivAt (qsAmpOf D P c) (q1 a) a ∧ HasDerivAt q1 (q2 a) a ∧
      |qsAmpOf D P c a| ≤ Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c a) * thAmpOf D.toOuterTipDatum P c a / 2 ∧
      |q1 a| ≤ Kq * (Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c a) * thAmpOf D.toOuterTipDatum P c a) / a ∧
      |q2 a| ≤ Kq * (Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c a) * thAmpOf D.toOuterTipDatum P c a) / a ^ 2 := by
  obtain ⟨νg, hνg, hgB⟩ := gAmpOf_bounds D
  obtain ⟨νw, hνw, hgW⟩ := gAmpOf_wOn D
  obtain ⟨νθ, hνθ, hθ⟩ := thetaAOf_wOn D.toOuterTipDatum
  obtain ⟨r0, Cb, hr0, hCb, hcj⟩ := csub_jetsOf D
  have hk := kTip_pos
  refine ⟨min (min νg νw) (min νθ (min (kTip / 16) (kTip / 3 * (2 * (r0 / 2) / 5) ^ (3 / 2 : ℝ)))),
    lt_min (lt_min hνg hνw) (lt_min hνθ (lt_min (by positivity) (by positivity))), fun P hν => ?_⟩
  have h1 : P.ν0 ≤ νg := hν.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : P.ν0 ≤ νw := hν.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : P.ν0 ≤ νθ := hν.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hν16 : P.ν0 ≤ kTip / 16 := hν.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hνr0 : P.ν0 ≤ kTip / 3 * (2 * (r0 / 2) / 5) ^ (3 / 2 : ℝ) :=
    hν.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hν0 := P.ν0_pos
  have hKδ := P.Kδ_pos
  have hwr0 : 5 / 2 * (3 * P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ r0 / 2 := nu_window (by positivity) hν0 hνr0
  obtain ⟨Q0, B3, c1g, hQ0, hB3, hc1g, hgb⟩ := hgB P h1
  obtain ⟨Kg, c1k, hKg, hc1k, hgw⟩ := hgW P h2
  obtain ⟨Kθ, c1θ, hKθ, hc1θ, hθw⟩ := hθ P h3
  obtain ⟨c1w, hc1w, hw⟩ := chiTildeOf_window D.toOuterTipDatum P hν16
  obtain ⟨Cx, c1x, hCx, hc1x, hlog⟩ := UpperE6.tilde_log_derivOf D.toOuterTipDatum P (by linarith)
  obtain ⟨C0, c1s, hc1s, hsc⟩ := UpperE6.chiTildeOf_scaleHyp D.toOuterTipDatum P (by linarith)
  set Cb' : ℝ := Cb + 1 with hCb'
  have hCb'0 : 0 < Cb' := by positivity
  set ζ : ℝ := 1 / (2 * Cb') with hζ
  have hζ0 : 0 < ζ := by positivity
  set Q1 : ℝ := Q0 * (3 * P.ν0) ^ (2 / 3 : ℝ) with hQ1
  have hQ10 : 0 ≤ Q1 := by positivity
  set CX : ℝ := Cx + C0 * Cx with hCX
  set ζ1 : ℝ := Kg * ζ + Q1 * Kθ with hζ1
  set ζ2 : ℝ := Kg * ζ + 2 * Kg * Q1 * Kθ + Q1 * Kθ with hζ2
  have hC00 : 0 ≤ C0 := (hsc (max c1x c1s) (le_max_right _ _)).c0
  set D1 : ℝ := Cb * (CX * ζ + ζ1) with hD1
  set D2 : ℝ := Cb * (CX ^ 2 * ζ + CX * ζ + 2 * CX * ζ1 + ζ2) with hD2
  have hD10 : 0 ≤ D1 := by positivity
  have hD20 : 0 ≤ D2 := by positivity
  refine ⟨D1 + D2, max (max (max (max c1g c1k) (max c1θ c1w)) (max c1x c1s))
    (Real.exp (4 * Cb' * Q0 / (B3 * P.Kδ)) + 1), by positivity,
    le_trans hc1g ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))),
    fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcg, hck⟩, hcθ, hcw⟩, hcx, hcs⟩, hcL⟩ := hc
  have hc1' : 1 < c := by
    have := Real.exp_pos (4 * Cb' * Q0 / (B3 * P.Kδ))
    have h4 : 1 ≤ c1g := hc1g
    linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨g1, g2, hg⟩ := hgw c hck
  obtain ⟨θ1, θ2, hθ'⟩ := hθw c hcθ
  have hs := hsc c hcs
  have hlogL : 4 * Cb' * Q0 ≤ B3 * (P.Kδ * Real.log c) := by
    have h1 : 4 * Cb' * Q0 / (B3 * P.Kδ) ≤ Real.log c := by
      have : Real.exp (4 * Cb' * Q0 / (B3 * P.Kδ)) ≤ c := by linarith only [hcL]
      calc 4 * Cb' * Q0 / (B3 * P.Kδ) = Real.log (Real.exp (4 * Cb' * Q0 / (B3 * P.Kδ))) := (Real.log_exp _).symm
        _ ≤ Real.log c := Real.log_le_log (Real.exp_pos _) this
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith only [h1]
  have hEeq : eAmpOf D.toOuterTipDatum P c = fun a => 1 - thAmpOf D.toOuterTipDatum P c a :=
    funext fun a => by unfold thAmpOf; ring
  refine ⟨fun a => deriv D.CsubUp (chiTildeOf D.toOuterTipDatum P c a) * deriv (chiTildeOf D.toOuterTipDatum P c) a *
        (gAmpOf D P c a * eAmpOf D.toOuterTipDatum P c a) +
      D.CsubUp (chiTildeOf D.toOuterTipDatum P c a) *
        (g1 a * eAmpOf D.toOuterTipDatum P c a + gAmpOf D P c a * (-θ1 a)),
    fun a => deriv (deriv D.CsubUp) (chiTildeOf D.toOuterTipDatum P c a) *
        deriv (chiTildeOf D.toOuterTipDatum P c) a ^ 2 * (gAmpOf D P c a * eAmpOf D.toOuterTipDatum P c a) +
      deriv D.CsubUp (chiTildeOf D.toOuterTipDatum P c a) *
        deriv (deriv (chiTildeOf D.toOuterTipDatum P c)) a * (gAmpOf D P c a * eAmpOf D.toOuterTipDatum P c a) +
      2 * deriv D.CsubUp (chiTildeOf D.toOuterTipDatum P c a) * deriv (chiTildeOf D.toOuterTipDatum P c) a *
        (g1 a * eAmpOf D.toOuterTipDatum P c a + gAmpOf D P c a * (-θ1 a)) +
      D.CsubUp (chiTildeOf D.toOuterTipDatum P c a) *
        (g2 a * eAmpOf D.toOuterTipDatum P c a + 2 * g1 a * (-θ1 a) + gAmpOf D P c a * (-θ2 a)), fun a ha haN => ?_⟩
  obtain ⟨hg0, hgle, hAlo, hA0, hgν, hx1⟩ := hgb c hcg a ha haN
  have hxξ : xiStar < chiTildeOf D.toOuterTipDatum P c a := (hlog c hcx a ha).1
  have hxr0 : chiTildeOf D.toOuterTipDatum P c a < xiStar + r0 := by
    have := hw c hcw a ha haN
    linarith only [this, hwr0, hr0]
  obtain ⟨hC0d, hC1d, hCs, hD1', hD2'⟩ := hcj _ hxξ hxr0
  have hΘ0 : 0 < thAmpOf D.toOuterTipDatum P c a := hθ'.pos a ha haN
  have hE : eAmpOf D.toOuterTipDatum P c a = 1 - thAmpOf D.toOuterTipDatum P c a := by unfold thAmpOf; ring
  have hE0 : 0 ≤ eAmpOf D.toOuterTipDatum P c a := (Real.exp_pos _).le
  set R := Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c a) with hRdef
  set g := gAmpOf D P c a with hgdef
  have hg2pos : 0 < c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hc0 _) (Real.rpow_pos_of_pos (by linarith) _)
  have hR0 : 0 < R := by
    by_contra hneg
    push Not at hneg
    have : Q0 * (c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ)) * R ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    linarith only [hgle, this, hg0]
  have hkey : g * eAmpOf D.toOuterTipDatum P c a ≤ ζ * (R * thAmpOf D.toOuterTipDatum P c a) := by
    have hq := qTheta2 (Q := 2 * Cb' * Q0) (g2 := c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ))
      (A := ampAvOf D.toOuterTipDatum P c a)
      (B := B3 * (P.Kδ * Real.log c)) (by positivity) hg2pos.le hAlo (by linarith only [hlogL, hCb'0, hQ0])
    have h5 : 2 * Cb' * g * eAmpOf D.toOuterTipDatum P c a ≤ R * (1 - eAmpOf D.toOuterTipDatum P c a) := by
      have h6 : 2 * Cb' * g ≤ 2 * Cb' * (Q0 * (c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ)) * R) :=
        mul_le_mul_of_nonneg_left hgle (by positivity)
      have h7 := mul_le_mul_of_nonneg_right h6 hE0
      have h8 := mul_le_mul_of_nonneg_left hq hR0.le
      unfold eAmpOf at hq h7 h8 ⊢
      nlinarith only [h7, h8]
    unfold thAmpOf
    rw [hζ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [h5]
  have hgR : g ≤ Q1 * R := by
    have := mul_le_mul_of_nonneg_left hgν hQ0.le
    nlinarith only [hgle, this, hR0, hQ1]
  obtain ⟨hHb, hH1b, hH2b⟩ := H_bounds (T := R * thAmpOf D.toOuterTipDatum P c a) (R := R)
    (Θ := thAmpOf D.toOuterTipDatum P c a) (E := eAmpOf D.toOuterTipDatum P c a) (g := g)
    (g1 := g1 a) (g2 := g2 a) (θ1 := θ1 a) (θ2 := θ2 a) (Kg := Kg) (Kθ := Kθ) (ζ := ζ) (Q1 := Q1) ha hKg hKθ hΘ0
    rfl hE0 hg0 hkey hgR (hg.b1 a ha haN) (hg.b2 a ha haN) (hθ'.b1 a ha haN) (hθ'.b2 a ha haN)
  have hx1p := hs.pos a ha
  have hxd := (hlog c hcx a ha).2
  have hxle : chiTildeOf D.toOuterTipDatum P c a - xiStar ≤ 1 := by linarith only [hx1]
  have ha0 : 0 < a := by linarith
  have hx1b : |deriv (chiTildeOf D.toOuterTipDatum P c) a| ≤ CX / a := by
    rw [abs_of_pos hx1p]
    calc deriv (chiTildeOf D.toOuterTipDatum P c) a ≤ Cx * (chiTildeOf D.toOuterTipDatum P c a - xiStar) / a := hxd
      _ ≤ Cx * 1 / a := by gcongr
      _ ≤ CX / a := by gcongr; nlinarith only [mul_nonneg hC00 hCx]
  have hx2b : |deriv (deriv (chiTildeOf D.toOuterTipDatum P c)) a| ≤ CX / a ^ 2 := by
    have h1 := hs.b2 a ha
    have hx1c : deriv (chiTildeOf D.toOuterTipDatum P c) a ≤ Cx / a := by
      calc deriv (chiTildeOf D.toOuterTipDatum P c) a ≤ Cx * (chiTildeOf D.toOuterTipDatum P c a - xiStar) / a := hxd
        _ ≤ Cx * 1 / a := by gcongr
        _ = Cx / a := by ring
    have h2 : C0 * deriv (chiTildeOf D.toOuterTipDatum P c) a / a ≤ C0 * (Cx / a) / a := by gcongr
    refine h1.trans (h2.trans ?_)
    have : C0 * (Cx / a) / a = C0 * Cx / a ^ 2 := by field_simp
    rw [this]
    gcongr
    nlinarith only [hCX, hCx, hC00]
  obtain ⟨hb0, hb1, hb2⟩ := signed_bounds (a := a) (Cb := Cb) (Cx := CX)
    (Z := ζ * (R * thAmpOf D.toOuterTipDatum P c a))
    (Z1 := ζ1 * (R * thAmpOf D.toOuterTipDatum P c a)) (Z2 := ζ2 * (R * thAmpOf D.toOuterTipDatum P c a))
    ha hCb (by positivity) hCs hD1' hD2' hx1b hx2b hHb hH1b hH2b
  have hθd : HasDerivAt (thAmpOf D.toOuterTipDatum P c) (θ1 a) a := hθ'.d0 a ha haN
  have hE' : HasDerivAt (eAmpOf D.toOuterTipDatum P c) (-θ1 a) a := by
    have := hθd.const_sub 1
    rw [hEeq]; exact this
  have hE'' : HasDerivAt (fun a => -θ1 a) (-θ2 a) a := (hθ'.d1 a ha haN).neg
  have hH0 : HasDerivAt (fun a => gAmpOf D P c a * eAmpOf D.toOuterTipDatum P c a)
      (g1 a * eAmpOf D.toOuterTipDatum P c a + gAmpOf D P c a * (-θ1 a)) a :=
    (hg.d0 a ha haN).mul hE'
  have hH1 : HasDerivAt (fun a => g1 a * eAmpOf D.toOuterTipDatum P c a + gAmpOf D P c a * (-θ1 a))
      (g2 a * eAmpOf D.toOuterTipDatum P c a + 2 * g1 a * (-θ1 a) + gAmpOf D P c a * (-θ2 a)) a := by
    have := ((hg.d1 a ha haN).mul hE').add ((hg.d0 a ha haN).mul hE'')
    exact this.congr_deriv (by ring)
  obtain ⟨hd0, hd1⟩ := signed_hasDeriv (x := chiTildeOf D.toOuterTipDatum P c)
    (x1 := deriv (chiTildeOf D.toOuterTipDatum P c))
    (x2 := deriv (deriv (chiTildeOf D.toOuterTipDatum P c))) (Cs := D.CsubUp) (D1 := deriv D.CsubUp)
    (D2 := deriv (deriv D.CsubUp))
    (H := fun a => gAmpOf D P c a * eAmpOf D.toOuterTipDatum P c a)
    (H1 := fun a => g1 a * eAmpOf D.toOuterTipDatum P c a + gAmpOf D P c a * (-θ1 a))
    (H2 := fun a => g2 a * eAmpOf D.toOuterTipDatum P c a + 2 * g1 a * (-θ1 a) + gAmpOf D P c a * (-θ2 a))
    (hs.d0 a ha) (hs.d1 a ha) hC0d hC1d hH0 hH1
  have hT0 : 0 ≤ R * thAmpOf D.toOuterTipDatum P c a := by positivity
  have hza : 0 < a ^ 2 := by positivity
  refine ⟨hd0, hd1, ?_, ?_, ?_⟩
  · refine hb0.trans ?_
    have : Cb * (ζ * (R * thAmpOf D.toOuterTipDatum P c a)) ≤ 1 / 2 * (R * thAmpOf D.toOuterTipDatum P c a) := by
      have h1 : Cb * ζ ≤ 1 / 2 := by
        rw [hζ, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hCb, hCb']
      nlinarith only [mul_le_mul_of_nonneg_right h1 hT0]
    linarith only [this]
  · refine hb1.trans ?_
    have e : Cb * (CX * (ζ * (R * thAmpOf D.toOuterTipDatum P c a)) + ζ1 * (R * thAmpOf D.toOuterTipDatum P c a)) / a =
        D1 * (R * thAmpOf D.toOuterTipDatum P c a) / a := by
      rw [hD1]; ring
    rw [e]
    gcongr
    linarith only [hD20]
  · refine hb2.trans ?_
    have e : Cb * (CX ^ 2 * (ζ * (R * thAmpOf D.toOuterTipDatum P c a)) +
        CX * (ζ * (R * thAmpOf D.toOuterTipDatum P c a)) + 2 * CX * (ζ1 * (R * thAmpOf D.toOuterTipDatum P c a)) +
        ζ2 * (R * thAmpOf D.toOuterTipDatum P c a)) / a ^ 2 = D2 * (R * thAmpOf D.toOuterTipDatum P c a) / a ^ 2 := by
      rw [hD2]; ring
    rw [e]
    gcongr
    linarith only [hD10]

/-- **`q_sub` is a regular perturbation of `R Θ`.** -/
theorem qsub_reg : ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ D c1 : ℝ, 0 ≤ D ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∃ q1 q2 : ℝ → ℝ, ∀ a : ℝ, 1 ≤ a → a ≤ 3 * (Nsplit P c : ℝ) →
      HasDerivAt (qsAmp P c) (q1 a) a ∧ HasDerivAt q1 (q2 a) a ∧
      |qsAmp P c a| ≤ Rdel (delta P c) (chiTilde P c a) * thAmp P c a / 2 ∧
      |q1 a| ≤ D * (Rdel (delta P c) (chiTilde P c a) * thAmp P c a) / a ∧
      |q2 a| ≤ D * (Rdel (delta P c) (chiTilde P c a) * thAmp P c a) / a ^ 2 := by
  obtain ⟨νs, hνs, h⟩ := qsub_regOf virasoroUpperDatum
  refine ⟨νs, hνs, fun P hν => ?_⟩
  obtain ⟨D, c1, hD, hc1, hc⟩ := h P hν
  refine ⟨D, c1, hD, hc1, fun c hcc => ?_⟩
  have hc0 : 0 < c := by linarith
  obtain ⟨q1, q2, hq⟩ := hc c hcc
  refine ⟨q1, q2, fun a ha haN => ?_⟩
  have h1 := hq a ha haN
  rw [qsAmpOf_virasoro_fun P hc0] at h1
  change HasDerivAt (qsAmp P c) (q1 a) a ∧ HasDerivAt q1 (q2 a) a ∧
      |qsAmp P c a| ≤ Rdel (delta P c) (chiTildeOf virasoroOuterTipDatum P c a) * thAmpOf virasoroOuterTipDatum P c a / 2 ∧
      |q1 a| ≤ D * (Rdel (delta P c) (chiTildeOf virasoroOuterTipDatum P c a) * thAmpOf virasoroOuterTipDatum P c a) / a ∧
      |q2 a| ≤ D * (Rdel (delta P c) (chiTildeOf virasoroOuterTipDatum P c a) * thAmpOf virasoroOuterTipDatum P c a) / a ^ 2 at h1
  simpa only [UpperE6.chiTildeOf_virasoro_fun P hc0, thAmpOf_virasoro_fun P hc0] using h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.gAmp_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gAmp_wOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.qs_eq_qSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qs_eq_qSub

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.qsub_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qsub_reg

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
