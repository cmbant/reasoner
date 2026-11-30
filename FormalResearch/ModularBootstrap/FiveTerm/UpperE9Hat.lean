module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuHankel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9Edge
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9Phi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9V

/-!
# FIVE-U package E9, part 4: continuity of `ĥ_0` and the lowered-edge bound for `ĥ_0 V`

Under `SD_H` for `h_0`: `u = Re h_0(√(3t/c'))` and `ĥ_0` are continuous on `[0, ∞)` and `ĥ_0(x) = edgeHankel` (`hhat_facts`).
With the comb logarithm of `E2` (`L = cΦ_0 + ΔΦ_δ + Φ_{1,sh}`, `‖Φ_{1,sh}‖ ≤ C_2` on `|Im b - 1/2| ≤ 1/16`) and `Re Φ_0 ≤
-(4π/3) h (ξ_* - h)` on `Im b = 1/2 - h` (`re_Phi0_le`), `SD_H` on the line `Im b = 1/2 - h` gives, for `x ≤ ξ_* - r_*`,
`|ĥ_0(c' x²/3)| V(c' x²/3) ≤ A c'^{1/2} δ^{-1/2} x^{-1/2} e^{-κ c'}` (`hhat_mul_V_le`), `κ = (2π/3) h r_*`.
Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Upper.Hankel FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Design

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE9

open UpperDesign OuterStrip

/-- `h_0` is real on the real axis. -/
lemma h0_real {P : UpperParams} {c d : ℝ} (hδ₀ : 0 < delta P.toCutoffParams c)
    (hδ₁ : delta P.toCutoffParams c < 1 / 4) (u : ℝ) :
    ((h0Vir P c d (u : ℂ)).re : ℂ) = h0Vir P c d (u : ℂ) := by
  have hBD : starRingEnd ℂ (BD P c d (u : ℂ)) = BD P c d (u : ℂ) := by
    have hge : Topology.IsClosedEmbedding (starRingEnd ℂ) :=
      Complex.conjLIE.toHomeomorph.isClosedEmbedding
    unfold BD
    rw [map_mul, Topology.IsClosedEmbedding.map_tprod _ hge, ← blaschkeT_conj, conj_ofReal, conj_ofReal]
    congr 1
    exact tprod_congr (fun j => by
      rw [← Upper.Design.pairT_conj, conj_ofReal])
  have hE := (EeExt_real_pos hδ₀ hδ₁ u).2
  apply Complex.ext
  · simp
  · change (0 : ℝ) = (EeExt (delta P.toCutoffParams c) ↑u * BD P c d ↑u).im
    have hc := congrArg Complex.im hBD
    simp only [conj_im] at hc
    rw [Complex.mul_im, hE]
    have hbi : (BD P c d (u : ℂ)).im = 0 := by linarith only [hc]
    rw [hbi, mul_zero, zero_mul, add_zero]

/-- Continuity of the profile and of `ĥ_0`, and the link `ĥ_0 = edgeHankel`. -/
theorem hhat_facts {P : UpperParams} {c d a C : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hδ₀ : 0 < delta P.toCutoffParams c) (hδ₁ : delta P.toCutoffParams c < 1 / 4)
    (hSD : EdgeHankelHyp (h0Vir P c d) a C) :
    ContinuousOn (envProfile c (h0Vir P c d)) (Ici 0) ∧
      ContinuousOn (hankelTransform 1 (envProfile c (h0Vir P c d))) (Ici 0) ∧
      ∀ x : ℝ, 0 < x → (hhatProf P c d x : ℂ) = edgeHankel c (h0Vir P c d) (c * x ^ 2 / 3) := by
  have hcont : ContinuousOn (envProfile c (h0Vir P c d)) (Ici 0) := by
    refine Complex.continuous_re.comp_continuousOn (hSD.cont.comp
      (Complex.continuous_ofReal.comp (continuousOn_xOf c)).continuousOn ?_)
    exact fun t _ => by simp
  have hint : Integrable (radialLift 1 (envProfile c (h0Vir P c d))) := by
    rw [integrable_radialLift_iff (by norm_num : 1 ≤ (1 : ℕ))]
    simp only [Nat.sub_self, pow_zero, one_mul]
    have hi := (integrableOn_xpow_exp hc ha 0).const_mul C
    simp only [pow_zero, one_mul] at hi
    refine hi.mono' ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hh := hSD.decay ((Upper.Membership.xOf c t : ℝ) : ℂ) (by simp) (by simp)
    simpa only [Real.norm_eq_abs, envProfile, ofReal_re, abs_of_nonneg (xOf_nonneg c t)] using
      (Complex.abs_re_le_norm _).trans hh
  refine ⟨hcont, continuousOn_hankelTransform (by norm_num) hint, fun x hx => ?_⟩
  have heq := hankelTransform_one_eq_edgeHankel hc
    (h₀ := h0Vir P c d) (u := envProfile c (h0Vir P c d))
    (fun s _ => (h0_real hδ₀ hδ₁ _).symm) hcont hint
    (show 0 < c * x ^ 2 / 3 by positivity)
  exact heq.symm


lemma eeExt_le : ∃ δ0 CE : ℝ, 0 < δ0 ∧ δ0 < 1 / 4 ∧ 0 < CE ∧ ∀ δ : ℝ, 0 < δ → δ < δ0 →
    ∀ b : ℂ, |b.im| ≤ 1 / 2 → ‖EeExt δ b‖ ≤ CE * δ ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π) * |b.re|) := by
  obtain ⟨δ0, C, hδ0, hδ1, hη, hC, hbound⟩ := norm_EeExt_strip_le
  refine ⟨δ0, C, hδ0, hδ1, hC, fun δ hpos hlt b hb => ?_⟩
  have hη' : 0 < etaDelta δ := (etaDelta_mem hpos (hlt.trans hδ1)).1
  have hEst := hbound δ hpos hlt b (by linarith only [hb, hη'])
  have hm : 0 ≤ min 1 (min ‖b - I / 2‖ ‖b + I / 2‖) := by positivity
  have hpow : (min 1 (min ‖b - I / 2‖ ‖b + I / 2‖) + δ) ^ (-(1 : ℝ) / 2) ≤
      δ ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hpos (le_add_of_nonneg_left hm) (by norm_num)
  have habs : (1 + |b.re|) ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num)
  refine hEst.trans ?_
  rw [neg_mul]
  calc _ ≤ C * δ ^ (-(1 : ℝ) / 2) * (1 * Real.exp (-(2 * π * |b.re|))) := by gcongr
    _ = _ := by rw [one_mul]

/-- **`ĥ_0 V` below the Cardy line, from the lowered edge.** -/
theorem hhat_mul_V_le {rs : ℝ} (hrs : 0 < rs) :
    ∃ A κ δ₀ : ℝ, 0 < A ∧ 0 < κ ∧ 0 < δ₀ ∧ ∀ C2 : ℝ, 0 ≤ C2 → ∀ (P : UpperParams) (c d : ℝ), 24 ≤ c →
      0 < delta P.toCutoffParams c → delta P.toCutoffParams c < δ₀ →
      (∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8) →
      (∃ L : ℂ → ℂ, (∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → Complex.exp (L b) = BD P c d b) ∧
        ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
          ‖L b - (c : ℂ) * Phi0 b - DeltaPhi (delta P.toCutoffParams c) b‖ ≤ C2) →
      ∀ x : ℝ, 0 < x → x ≤ xiStar - rs →
        |hhatProf P c d x| * |Vker c (c * x ^ 2 / 3)| ≤
          A * Real.exp C2 * c ^ (1 / 2 : ℝ) * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) *
            x ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ * c)) := by
  obtain ⟨δh, Ch, hδh, -, hChpos, hSDall⟩ := h0Vir_edgeHankelHyp
  obtain ⟨δE, CE, hδE, hδE4, hCE, hEE⟩ := eeExt_le
  obtain ⟨δΔ, hδΔ, hδΔ4, -, CΔ, hCΔ, hΔ⟩ := outerS4b
  have hpi := Real.pi_pos
  set h : ℝ := min (1 / 16) (rs / 2) with hh
  have hh0 : 0 < h := lt_min (by norm_num) (by linarith)
  have hh1 : h ≤ 1 / 16 := min_le_left _ _
  have hh2 : h ≤ rs / 2 := min_le_right _ _
  set J : ℝ := ∫ v : ℝ, Real.exp (-(2 * π / 2) * |v|) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun v => (Real.exp_pos _).le
  set Q : ℝ := (1 + 2 / (2 * π)) * J with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨2 * (2 * π / 3) * CE * Real.exp CΔ * √(2 / π) * (4 * π / 3) ^ (-(1 / 2 : ℝ)) * Q + 1,
    2 * π / 3 * h * rs, min (min δh δE) δΔ, by positivity, by positivity,
    lt_min (lt_min hδh hδE) hδΔ, fun C2 hC2 P c d hc hδpos hδlt hw ⟨L, hL, hLb⟩ x hx hxr => ?_⟩

  set δ := delta P.toCutoffParams c with hδ
  have hc0 : 0 < c := by linarith
  have hδ_h : δ < δh := hδlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_E : δ < δE := lt_of_lt_of_le hδlt ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_Δ : δ < δΔ := lt_of_lt_of_le hδlt (min_le_right _ _)
  have hδ4 : δ < 1 / 4 := hδ_E.trans hδE4
  have hSD : EdgeHankelHyp (h0Vir P c d) (2 * π) (Ch * δ ^ (-(1 : ℝ) / 2)) :=
    hSDall P c d hc0 hδpos hδ_h hw
  obtain ⟨-, -, hlink⟩ := hhat_facts (a := 2 * π) hc0 (by positivity) hδpos hδ4 hSD
  set m : ℝ := 4 * π / 3 * h * (xiStar - h) with hm
  set K : ℝ := CE * δ ^ (-(1 : ℝ) / 2) * Real.exp (-(c * m) + CΔ + C2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hdec : ∀ v : ℝ, ‖h0Vir P c d ((v : ℂ) + ((1 / 2 - h : ℝ) : ℂ) * Complex.I)‖ ≤
      K * Real.exp (-(2 * π) * |v|) := by
    intro v
    set b : ℂ := (v : ℂ) + ((1 / 2 - h : ℝ) : ℂ) * Complex.I with hb
    have hbim : b.im = 1 / 2 - h := by simp [b]
    have hbre : b.re = v := by simp [b]
    have hbim' : |b.im| ≤ 1 / 2 := by
      rw [hbim, abs_of_pos (by linarith)]; linarith
    have hband : |b.im - 1 / 2| < 1 / 8 := by
      rw [hbim, show 1 / 2 - h - 1 / 2 = -h by ring, abs_neg, abs_of_pos hh0]; linarith
    have hbandU : b ∈ bandUpper (1 / 4) := by
      change |b.im - 1 / 2| < 1 / 4
      linarith
    have hEe := hEE δ hδpos hδ_E b hbim'
    have hΔb : ‖DeltaPhi δ b‖ ≤ CΔ := ((hΔ δ hδpos (lt_of_lt_of_le hδ_Δ le_rfl)).2.2 b hbandU).1
    have hL1 : ‖L b - (c : ℂ) * Phi0 b - DeltaPhi δ b‖ ≤ C2 :=
      hLb b (by rw [hbim, show 1 / 2 - h - 1 / 2 = -h by ring, abs_neg, abs_of_pos hh0]; exact hh1)
    have hRe : (Phi0 b).re ≤ -m := by
      have := re_Phi0_le (v := v) hh0 hh1
      rw [hm]
      exact this
    have hBD : ‖BD P c d b‖ ≤ Real.exp (-(c * m) + CΔ + C2) := by
      rw [← hL b hband, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hdecomp : L b = (c : ℂ) * Phi0 b + DeltaPhi δ b + (L b - (c : ℂ) * Phi0 b - DeltaPhi δ b) := by ring
      have hre : (L b).re = c * (Phi0 b).re + (DeltaPhi δ b).re +
          (L b - (c : ℂ) * Phi0 b - DeltaPhi δ b).re := by
        conv_lhs => rw [hdecomp]
        simp
      rw [hre]
      have h1 : (DeltaPhi δ b).re ≤ ‖DeltaPhi δ b‖ := Complex.re_le_norm _
      have h2 : (L b - (c : ℂ) * Phi0 b - DeltaPhi δ b).re ≤ ‖L b - (c : ℂ) * Phi0 b - DeltaPhi δ b‖ :=
        Complex.re_le_norm _
      have h3 : c * (Phi0 b).re ≤ c * (-m) := mul_le_mul_of_nonneg_left hRe hc0.le
      linarith only [h1, h2, h3, hΔb, hL1]
    unfold h0Vir
    rw [norm_mul]
    rw [hbre] at hEe
    calc ‖EeExt (delta P.toCutoffParams c) b‖ * ‖BD P c d b‖
        ≤ (CE * δ ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π) * |v|)) * Real.exp (-(c * m) + CΔ + C2) :=
          mul_le_mul hEe hBD (norm_nonneg _) (by positivity)
      _ = K * Real.exp (-(2 * π) * |v|) := by rw [hK]; ring
  -- the Hankel bound
  have hη0 : 0 < 1 / 2 - h := by linarith
  have hη1 : 1 / 2 - h ≤ 1 / 2 := by linarith
  have hbound := norm_edgeHankel_lowered_le (h := h0Vir P c d) (a := 2 * π) (by positivity) hSD
    hc0 hx hη0 hη1 hK0 hdec
  have hhat : |hhatProf P c d x| = ‖edgeHankel c (h0Vir P c d) (c * x ^ 2 / 3)‖ := by
    rw [← hlink x hx, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨hV0, hV1⟩ := Vker_bounds hc hx.le
  rw [hhat, abs_of_nonneg hV0]
  set A0 : ℝ := 2 * (2 * π / 3) * CE * Real.exp CΔ * √(2 / π) * (4 * π / 3) ^ (-(1 / 2 : ℝ)) * Q with hA0
  have hk12 : (4 * π * c * x / 3) ^ (-(1 / 2 : ℝ)) =
      (4 * π / 3) ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) := by
    rw [show 4 * π * c * x / 3 = (4 * π / 3) * c * x by ring,
      Real.mul_rpow (by positivity) hx.le, Real.mul_rpow (by positivity) hc0.le]
  have hc12 : c * c ^ (-(1 / 2 : ℝ)) = c ^ (1 / 2 : ℝ) := by
    have := Real.rpow_add hc0 1 (-(1 / 2 : ℝ))
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  have hexp : Real.exp (-(c * m)) * Real.exp (-((4 * π * c * x / 3) * (1 / 2 - h))) *
      Real.exp (c * Lfun x) ≤ Real.exp (-(2 * π / 3 * h * rs * c)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hL : c * Lfun x = c * (2 * π / 3) * x := by unfold Lfun; ring
    rw [hL, hm]
    have h1 : 0 < c * (4 * π / 3 * h) := by positivity
    have h2 : x - xiStar + h ≤ -(rs / 2) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h2 h1.le, h1, hh2, hc0, hpi, hh0]
  have hmain : ‖edgeHankel c (h0Vir P c d) (c * x ^ 2 / 3)‖ * Vker c (c * x ^ 2 / 3) ≤
      A0 * Real.exp C2 * c ^ (1 / 2 : ℝ) * δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(2 * π / 3 * h * rs * c)) := by
    calc ‖edgeHankel c (h0Vir P c d) (c * x ^ 2 / 3)‖ * Vker c (c * x ^ 2 / 3)
        ≤ ((2 * π * c / 3) * (K * √(2 / π) * (4 * π * c * x / 3) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((4 * π * c * x / 3) * (1 / 2 - h))) * Q)) * (2 * Real.exp (c * Lfun x)) :=
          mul_le_mul hbound hV1 hV0 (by positivity)
      _ = (2 * (2 * π / 3) * CE * Real.exp CΔ * √(2 / π) * (4 * π / 3) ^ (-(1 / 2 : ℝ)) * Q) *
            Real.exp C2 * (c * c ^ (-(1 / 2 : ℝ))) * δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-(c * m)) * Real.exp (-((4 * π * c * x / 3) * (1 / 2 - h))) *
              Real.exp (c * Lfun x)) := by
          rw [hK, hk12, Real.exp_add, Real.exp_add]; ring
      _ ≤ A0 * Real.exp C2 * c ^ (1 / 2 : ℝ) * δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(2 * π / 3 * h * rs * c)) := by
          rw [hc12]
          have hnn : 0 ≤ A0 * Real.exp C2 * c ^ (1 / 2 : ℝ) * δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) := by
            positivity
          exact mul_le_mul_of_nonneg_left hexp hnn
  calc _ ≤ A0 * Real.exp C2 * c ^ (1 / 2 : ℝ) * δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(2 * π / 3 * h * rs * c)) := hmain
    _ ≤ (A0 + 1) * Real.exp C2 * c ^ (1 / 2 : ℝ) * δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(2 * π / 3 * h * rs * c)) := by
        have : 0 ≤ Real.exp C2 * c ^ (1 / 2 : ℝ) * δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(2 * π / 3 * h * rs * c)) := by positivity
        nlinarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.hhat_mul_V_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhat_mul_V_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE9
