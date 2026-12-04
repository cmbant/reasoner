module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TJet

/-!
# FIVE-U package E1, the jet of `τ̂` near the tip (Lemma C11 (1), proof of the taper clause)

`tauHat_jet`: for `c` large, `τ̂ = τ + c^{-1} Ψ` with `Ψ = δφ_δ/(3π k_tip √τ)` has derivatives `T_1, T_2, T_3` on `(ξ_*, ∞)` and
`|T_j - τ^{(j)}| ≤ B_Ψ c^{-1} r^{-j}`, `|τ^{(j)}| ≤ B_τ` on `(ξ_*, ξ_* + 1]` (`r = x - ξ_*`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- The jet of `δφ_δ` over an `OuterStripDatum`, weight `1/2`
(`|δφ| ≤ C√r`, `|δφ'| ≤ C r^{-1/2}`, `|δφ''| ≤ C r^{-3/2}`, `|δφ'''| ≤ C r^{-5/2}`, `cts:upper-design`, `ctu:strip`). -/
lemma dphiOf_jet (D : OuterStripDatum) : ∃ B : ℝ, 0 < B ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    WJet (D.dphi δ) (deriv (D.dphi δ)) (deriv (deriv (D.dphi δ))) (deriv (deriv (deriv (D.dphi δ)))) (1 / 2) B := by
  obtain ⟨C1, hC1, hs1⟩ := dphiOf_abs_le_sqrt D
  obtain ⟨C4, hC4, h4⟩ := outerS4aOf D
  obtain ⟨C3, hC3, h3⟩ := dphiOf_third D
  refine ⟨C1 + C4 + C3, by positivity, fun δ hδ0 hδ1 => ⟨fun x hx => ?_, fun x hx hr => ?_⟩⟩
  · refine ⟨hasDerivAt_dphiOf D hx, (differentiableAt_deriv_dphiOf D hx).hasDerivAt,
      (h3 δ hδ0.le (by linarith) x hx).1.hasDerivAt⟩
  · have hr0 : 0 < x - xiStar := sub_pos.mpr hx
    set r := x - xiStar with hrdef
    have hE : Real.exp (-(D.decayRateX * x)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have : 0 < x := xiStar_pos.trans hx
      have := D.hDecayRateX_pos
      nlinarith
    have hE0 : 0 ≤ Real.exp (-(D.decayRateX * x)) := (Real.exp_pos _).le
    have hmin : min r 1 = r := min_eq_left hr
    obtain ⟨hd1, hd2⟩ := h4 δ hδ0 hδ1 x hx
    obtain ⟨-, hd3⟩ := h3 δ hδ0.le (by linarith) x hx
    rw [hmin] at hd1 hd2 hd3
    have r1 : r ^ (-(1 : ℝ) / 2) = r ^ (1 / 2 - 1 : ℝ) := by norm_num
    have r2 : r ^ (-(3 : ℝ) / 2) = r ^ (1 / 2 - 2 : ℝ) := by norm_num
    have r3 : r ^ (-(5 : ℝ) / 2) = r ^ (1 / 2 - 3 : ℝ) := by norm_num
    rw [r1] at hd1; rw [r2] at hd2; rw [r3] at hd3
    have p1 : 0 ≤ r ^ (1 / 2 - 1 : ℝ) := Real.rpow_nonneg hr0.le _
    have p2 : 0 ≤ r ^ (1 / 2 - 2 : ℝ) := Real.rpow_nonneg hr0.le _
    have p3 : 0 ≤ r ^ (1 / 2 - 3 : ℝ) := Real.rpow_nonneg hr0.le _
    have p0 : 0 ≤ r ^ (1 / 2 : ℝ) := Real.rpow_nonneg hr0.le _
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hs1 δ x hδ0.le (by linarith) hx
      rw [Real.sqrt_eq_rpow] at this
      nlinarith only [this, p0, hC4, hC3]
    · calc |deriv (D.dphi δ) x| ≤ C4 * r ^ (1 / 2 - 1 : ℝ) * Real.exp (-(D.decayRateX * x)) := hd1
        _ ≤ C4 * r ^ (1 / 2 - 1 : ℝ) * 1 := mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ _ := by nlinarith only [p1, hC1, hC3]
    · calc |deriv (deriv (D.dphi δ)) x| ≤ C4 * r ^ (1 / 2 - 2 : ℝ) * Real.exp (-(D.decayRateX * x)) := hd2
        _ ≤ C4 * r ^ (1 / 2 - 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ _ := by nlinarith only [p2, hC1, hC3]
    · calc |deriv (deriv (deriv (D.dphi δ))) x| ≤ C3 * (r ^ (1 / 2 - 3 : ℝ) * Real.exp (-(D.decayRateX * x))) := hd3
        _ ≤ C3 * (r ^ (1 / 2 - 3 : ℝ) * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE p3) hC3.le
        _ ≤ _ := by nlinarith only [p3, hC1, hC4]

/-- The jet of `δφ_δ`, weight `1/2` (`|δφ| ≤ C√r`, `|δφ'| ≤ C r^{-1/2}`, `|δφ''| ≤ C r^{-3/2}`, `|δφ'''| ≤ C r^{-5/2}`). -/
lemma dphi_jet : ∃ B : ℝ, 0 < B ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    WJet (dphi δ) (deriv (dphi δ)) (deriv (deriv (dphi δ))) (deriv (deriv (deriv (dphi δ)))) (1 / 2) B :=
  dphiOf_jet virasoroOuterStripDatum


lemma tauHat_of_jets {T τ τ1 τ2 τ3 F0 F1 F2 F3 : ℝ → ℝ} {Bt B c : ℝ} (hc : 0 < c)
    (hτ : WJet τ τ1 τ2 τ3 1 Bt) (hF : WJet F0 F1 F2 F3 0 B)
    (hT : ∀ x : ℝ, xiStar < x → T x = τ x + c⁻¹ * F0 x) :
    ∃ T1 T2 T3 : ℝ → ℝ,
      (∀ x : ℝ, xiStar < x → HasDerivAt T (T1 x) x ∧ HasDerivAt T1 (T2 x) x ∧ HasDerivAt T2 (T3 x) x) ∧
      ∀ x : ℝ, xiStar < x → x - xiStar ≤ 1 →
        |T x - τ x| ≤ B * c⁻¹ ∧ |T1 x - τ1 x| ≤ B * (c⁻¹ * (x - xiStar)⁻¹) ∧
        |T2 x - τ2 x| ≤ B * (c⁻¹ * ((x - xiStar) ^ 2)⁻¹) ∧ |T3 x - τ3 x| ≤ B * (c⁻¹ * ((x - xiStar) ^ 3)⁻¹) := by
  refine ⟨fun x => τ1 x + c⁻¹ * F1 x, fun x => τ2 x + c⁻¹ * F2 x, fun x => τ3 x + c⁻¹ * F3 x, ?_, ?_⟩
  · intro x hx
    obtain ⟨a0, a1, a2⟩ := hτ.1 x hx
    obtain ⟨b0, b1, b2⟩ := hF.1 x hx
    refine ⟨?_, a1.add (b1.const_mul c⁻¹), a2.add (b2.const_mul c⁻¹)⟩
    have h0 := a0.add (b0.const_mul c⁻¹)
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hT y hy
  · intro x hx hr
    have hr0 : 0 < x - xiStar := sub_pos.mpr hx
    obtain ⟨f0, f1, f2, f3⟩ := hF.2 x hx hr
    have hc' : 0 < c⁻¹ := inv_pos.mpr hc
    have e0 : (x - xiStar) ^ (0 : ℝ) = 1 := Real.rpow_zero _
    have e1 : (x - xiStar) ^ ((0 : ℝ) - 1) = (x - xiStar)⁻¹ := by
      rw [show (0 : ℝ) - 1 = -1 by norm_num, Real.rpow_neg_one]
    have e2 : (x - xiStar) ^ ((0 : ℝ) - 2) = ((x - xiStar) ^ 2)⁻¹ := by
      rw [show (0 : ℝ) - 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast]
    have e3 : (x - xiStar) ^ ((0 : ℝ) - 3) = ((x - xiStar) ^ 3)⁻¹ := by
      rw [show (0 : ℝ) - 3 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast]
    rw [e0] at f0; rw [e1] at f1; rw [e2] at f2; rw [e3] at f3
    have hd : ∀ (u v : ℝ), (τ x + c⁻¹ * u) - τ x = c⁻¹ * u := fun u v => by ring
    rw [hT x hx]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : τ x + c⁻¹ * F0 x - τ x = c⁻¹ * F0 x := by ring
      rw [this, abs_mul, abs_of_pos hc']
      nlinarith only [f0, hc']
    · have : τ1 x + c⁻¹ * F1 x - τ1 x = c⁻¹ * F1 x := by ring
      rw [this, abs_mul, abs_of_pos hc']
      have := mul_le_mul_of_nonneg_left f1 hc'.le
      nlinarith only [this]
    · have : τ2 x + c⁻¹ * F2 x - τ2 x = c⁻¹ * F2 x := by ring
      rw [this, abs_mul, abs_of_pos hc']
      have := mul_le_mul_of_nonneg_left f2 hc'.le
      nlinarith only [this]
    · have : τ3 x + c⁻¹ * F3 x - τ3 x = c⁻¹ * F3 x := by ring
      rw [this, abs_mul, abs_of_pos hc']
      have := mul_le_mul_of_nonneg_left f3 hc'.le
      nlinarith only [this]

/-- **The jet of `τ̂`** near the tip, over `D : OuterTipDatum`.  Class: proved. -/
theorem tauHatOf_jet (D : OuterTipDatum) (P : CutoffParams) : ∃ Bτ BΨ : ℝ, 0 < Bτ ∧ 0 < BΨ ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∃ T1 T2 T3 : ℝ → ℝ,
      (∀ x : ℝ, xiStar < x → HasDerivAt (tauHatOf D P c) (T1 x) x ∧ HasDerivAt T1 (T2 x) x ∧ HasDerivAt T2 (T3 x) x) ∧
      ∀ x : ℝ, xiStar < x → x - xiStar ≤ 1 →
        |tauHatOf D P c x - langerTau x| ≤ BΨ * c⁻¹ ∧
        |T1 x - deriv langerTau x| ≤ BΨ * (c⁻¹ * (x - xiStar)⁻¹) ∧
        |T2 x - deriv (deriv langerTau) x| ≤ BΨ * (c⁻¹ * ((x - xiStar) ^ 2)⁻¹) ∧
        |T3 x - deriv (deriv (deriv langerTau)) x| ≤ BΨ * (c⁻¹ * ((x - xiStar) ^ 3)⁻¹) ∧
        |deriv langerTau x| ≤ Bτ ∧ |deriv (deriv langerTau) x| ≤ Bτ ∧ |deriv (deriv (deriv langerTau)) x| ≤ Bτ := by
  obtain ⟨Bt, hBt, hτj, hτb⟩ := tau_jet
  obtain ⟨Bd, hBd, hdj⟩ := dphiOf_jet D.toOuterStripDatum
  have hk := kTip_pos
  have hpi := Real.pi_pos
  obtain ⟨g1, g2, g3, Bg, hBg, hgj⟩ := WJet.rpow_neg hBt.le hτj (fun x hx => langerTau_pos_of_gt hx)
    (fun x hx _ => langerTau_ge_lin hx.le) (p := -(1 / 2 : ℝ)) (by norm_num)
  have hhj := hgj.const_mul (3 * π * kTip)⁻¹
  refine ⟨Bt, 8 * (Bd * (|(3 * π * kTip)⁻¹| * Bg)) + 1, hBt, by positivity, (16 * P.Kδ) ^ 2 + 1,
    by nlinarith [sq_nonneg (16 * P.Kδ), P.Kδ_pos], fun c hc => ?_⟩
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ), P.Kδ_pos]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1
  have hδ1 := delta_lt_quarter P hc
  have hΨ := WJet.mul hBd.le (by positivity) (hdj (delta P c) hδ0 hδ1) hhj
  rw [show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num] at hΨ
  obtain ⟨T1, T2, T3, hd, hb⟩ := tauHat_of_jets (T := tauHatOf D P c) hc0 hτj hΨ (fun x hx => by
    rw [tauHatOf_eq D P c hx]
    have hτ0 := langerTau_pos_of_gt hx
    have : D.dphi (delta P c) x / (3 * π * kTip * √(langerTau x)) =
        D.dphi (delta P c) x * ((3 * π * kTip)⁻¹ * langerTau x ^ (-(1 / 2 : ℝ))) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hτ0.le]; field_simp
    rw [this])
  refine ⟨T1, T2, T3, hd, fun x hx hr => ?_⟩
  obtain ⟨b0, b1, b2, b3⟩ := hb x hx hr
  obtain ⟨t1, t2, t3⟩ := hτb x hx hr
  have hB : 8 * (Bd * (|(3 * π * kTip)⁻¹| * Bg)) ≤ 8 * (Bd * (|(3 * π * kTip)⁻¹| * Bg)) + 1 := by linarith
  have hc' : 0 < c⁻¹ := inv_pos.mpr hc0
  have hr0 : 0 < x - xiStar := sub_pos.mpr hx
  have p1 : 0 ≤ c⁻¹ * (x - xiStar)⁻¹ := by positivity
  have p2 : 0 ≤ c⁻¹ * ((x - xiStar) ^ 2)⁻¹ := by positivity
  have p3 : 0 ≤ c⁻¹ * ((x - xiStar) ^ 3)⁻¹ := by positivity
  refine ⟨b0.trans (mul_le_mul_of_nonneg_right hB hc'.le), b1.trans (mul_le_mul_of_nonneg_right hB p1),
    b2.trans (mul_le_mul_of_nonneg_right hB p2), b3.trans (mul_le_mul_of_nonneg_right hB p3), t1, t2, t3⟩

/-- **The jet of `τ̂`** near the tip, Virasoro instance of `tauHatOf_jet`.  Class: proved. -/
theorem tauHat_jet (P : CutoffParams) : ∃ Bτ BΨ : ℝ, 0 < Bτ ∧ 0 < BΨ ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∃ T1 T2 T3 : ℝ → ℝ,
      (∀ x : ℝ, xiStar < x → HasDerivAt (tauHat P c) (T1 x) x ∧ HasDerivAt T1 (T2 x) x ∧ HasDerivAt T2 (T3 x) x) ∧
      ∀ x : ℝ, xiStar < x → x - xiStar ≤ 1 →
        |tauHat P c x - langerTau x| ≤ BΨ * c⁻¹ ∧
        |T1 x - deriv langerTau x| ≤ BΨ * (c⁻¹ * (x - xiStar)⁻¹) ∧
        |T2 x - deriv (deriv langerTau) x| ≤ BΨ * (c⁻¹ * ((x - xiStar) ^ 2)⁻¹) ∧
        |T3 x - deriv (deriv (deriv langerTau)) x| ≤ BΨ * (c⁻¹ * ((x - xiStar) ^ 3)⁻¹) ∧
        |deriv langerTau x| ≤ Bτ ∧ |deriv (deriv langerTau) x| ≤ Bτ ∧ |deriv (deriv (deriv langerTau)) x| ≤ Bτ := by
  obtain ⟨Bτ, BΨ, hBτ, hBΨ, c1, hc1, h⟩ := tauHatOf_jet virasoroOuterTipDatum P
  refine ⟨Bτ, BΨ, hBτ, hBΨ, c1, hc1, fun c hc => ?_⟩
  obtain ⟨T1, T2, T3, hd, hb⟩ := h c hc
  refine ⟨T1, T2, T3, fun x hx => ?_, fun x hx hr => ?_⟩
  · obtain ⟨d0, d1, d2⟩ := hd x hx
    exact ⟨d0.congr_of_eventuallyEq
      ((show ∀ᶠ y in 𝓝 x, xiStar < y from Ioi_mem_nhds hx).mono fun y hy =>
        (tauHatOf_virasoro P c hy.le).symm), d1, d2⟩
  · obtain ⟨b0, b1⟩ := hb x hx hr
    rw [tauHatOf_virasoro P c hx.le] at b0
    exact ⟨b0, b1⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tauHatOf_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHatOf_jet

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tauHat_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_jet

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
