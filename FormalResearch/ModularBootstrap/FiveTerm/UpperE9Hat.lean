module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuHankel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9Edge
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9Phi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9V
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9Real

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

/-! ### General-weight Hankel facts, radial `L¹` short-lobe bound, and order-`p` lowered-edge bound -/

/-- `h_0^{(D)}` is real on the real axis. -/
lemma h0Of_real_eq (D : UpperDatum) {P : UpperParams} {c : ℝ} (hc : 0 < c) {d : ℝ}
    (hδ₀ : 0 < delta P.toCutoffParams c) (hδ₁ : delta P.toCutoffParams c < 1 / 4)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrimeOf D P c k| ≤ 1 / 8) (u : ℝ) :
    ((h0Of D P c d (u : ℂ)).re : ℂ) = h0Of D P c d (u : ℂ) := by
  have him := UpperE5.h0Of_real D P hc d hδ₀ hδ₁ hw u
  exact Complex.ext (by simp) (by simp [him])

/-- Continuity of `envProfile` and `hankelTransform D.prob.w`, and the order-`(w - 1)` link
`hhatProfOf D = edgeHankelP (D.prob.w - 1)` (`fw:e1.2a`, `hankelTransform_eq_edgeHankelP`). -/
theorem hhatOf_facts (D : UpperDatum) {P : UpperParams} {c d a C : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hδ₀ : 0 < delta P.toCutoffParams c) (hδ₁ : delta P.toCutoffParams c < 1 / 4)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrimeOf D P c k| ≤ 1 / 8)
    (hSD : EdgeHankelHyp (h0Of D P c d) a C) :
    ContinuousOn (envProfile c (h0Of D P c d)) (Ici 0) ∧
      ContinuousOn (hankelTransform D.prob.w (envProfile c (h0Of D P c d))) (Ici 0) ∧
      Integrable (radialLift D.prob.w (envProfile c (h0Of D P c d))) ∧
      ∀ x : ℝ, 0 < x → (hhatProfOf D P c d x : ℂ) =
        edgeHankelP (D.prob.w - 1) c (h0Of D P c d) (c * x ^ 2 / 3) := by
  have hcont : ContinuousOn (envProfile c (h0Of D P c d)) (Ici 0) := by
    refine Complex.continuous_re.comp_continuousOn (hSD.cont.comp
      (Complex.continuous_ofReal.comp (continuousOn_xOf c)).continuousOn ?_)
    exact fun t _ => by simp
  have hC0 : 0 ≤ C := hSD.C_nonneg
  have hint : Integrable (radialLift D.prob.w (envProfile c (h0Of D P c d))) := by
    rw [integrable_radialLift_iff D.prob.hw]
    have hi := (integrableOn_xpow_exp hc ha (2 * (D.prob.w - 1))).const_mul
      (C * (c / 3) ^ (D.prob.w - 1))
    refine hi.mono' (((continuous_id.pow (D.prob.w - 1)).continuousOn.mul
      (hcont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    have hx2 : Upper.Membership.xOf c t ^ 2 = 3 * t / c := sq_xOf hc ht0
    have htx : t = c * Upper.Membership.xOf c t ^ 2 / 3 := by rw [hx2]; field_simp
    have hpow : t ^ (D.prob.w - 1) = (c / 3) ^ (D.prob.w - 1) *
        Upper.Membership.xOf c t ^ (2 * (D.prob.w - 1)) := by
      conv_lhs => rw [htx]
      rw [show c * Upper.Membership.xOf c t ^ 2 / 3 = c / 3 * Upper.Membership.xOf c t ^ 2 by ring,
        mul_pow, ← pow_mul]
    have hh := hSD.decay ((Upper.Membership.xOf c t : ℝ) : ℂ) (by simp) (by simp)
    simp only [Complex.ofReal_re, abs_of_nonneg (xOf_nonneg c t)] at hh
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht0 _)]
    have hre : |envProfile c (h0Of D P c d) t| ≤ C * Real.exp (-a * Upper.Membership.xOf c t) :=
      (Complex.abs_re_le_norm _).trans hh
    calc t ^ (D.prob.w - 1) * |envProfile c (h0Of D P c d) t|
        ≤ t ^ (D.prob.w - 1) * (C * Real.exp (-a * Upper.Membership.xOf c t)) :=
          mul_le_mul_of_nonneg_left hre (pow_nonneg ht0 _)
      _ = C * (c / 3) ^ (D.prob.w - 1) *
            (Upper.Membership.xOf c t ^ (2 * (D.prob.w - 1)) * Real.exp (-a * Upper.Membership.xOf c t)) := by
          rw [hpow]; ring
  refine ⟨hcont, continuousOn_hankelTransform D.prob.hw hint, hint, fun x hx => ?_⟩
  have hw_eq : D.prob.w - 1 + 1 = D.prob.w := Nat.sub_add_cancel D.prob.hw
  have hint' : Integrable (radialLift (D.prob.w - 1 + 1) (envProfile c (h0Of D P c d))) := by
    rwa [hw_eq]
  have heq := hankelTransform_eq_edgeHankelP (D.prob.w - 1)
    (c' := c) (h₀ := h0Of D P c d) (u := envProfile c (h0Of D P c d))
    (fun s _ => (h0Of_real_eq D hc hδ₀ hδ₁ hw _).symm) hcont hint'
    (show 0 < c * x ^ 2 / 3 by positivity)
  rw [hw_eq] at heq
  exact heq.symm

/-- Radial Fourier `L¹` bound for `hankelTransform w u` (`w ≥ 1`, `ctu:upper-transfer` WP-U1(d)):
`|𝓗_w u(t)| ≤ ((2π)^w / (w - 1)!) ∫_0^∞ s^{w - 1} |u(s)| ds` for every `t : ℝ`. -/
lemma abs_hankelTransform_le_radial_l1 {w : ℕ} (hw : 1 ≤ w) {u : ℝ → ℝ} (t : ℝ) :
    |hankelTransform w u t| ≤
      ((2 * π) ^ w / ((w - 1).factorial : ℝ)) * ∫ s in Ioi (0 : ℝ), s ^ (w - 1) * |u s| := by
  have h1 : |hankelTransform w u t| ≤ ∫ ξ : EuclideanSpace ℝ (Fin (2 * w)), ‖radialLift w u ξ‖ := by
    unfold hankelTransform
    rw [dite_eq_left hw]
    exact (Complex.abs_re_le_norm _).trans (Real.norm_fourier_le_integral_norm _ _)
  have h2 : (fun ξ : EuclideanSpace ℝ (Fin (2 * w)) => ‖radialLift w u ξ‖) =
      fun ξ => |u (‖ξ‖ ^ 2 / 2)| := by
    ext ξ; simp [radialLift]
  rw [h2, integral_radialLiftReal hw (fun s => |u s|)] at h1
  exact h1

/-- **Uniform radial `L¹` short-lobe bound for `ĥ_0^{(D)}`** (`ctu:upper-transfer`, TeX Step 3 on `[0, x_0]`):
for every `D : UpperDatum`, `|ĥ_0^{(D)}(t)| ≤ A c^w δ^{-1/2} e^{-κ_3 c}` for ALL `t ≥ 0`. -/
theorem hhatOf_short_lobe_le (D : UpperDatum) :
    ∃ A κ3 δ0 : ℝ, 0 < A ∧ 0 < κ3 ∧ 0 < δ0 ∧
      ∀ (P : UpperParams) (c d : ℝ), 1 ≤ c →
        0 < delta P.toCutoffParams c → delta P.toCutoffParams c < δ0 →
        |UpperE1.chi1Of D.toOuterTipDatum P.toCutoffParams c d -
            UpperE1.chiShOf D.toOuterStripDatum P.toCutoffParams c 1| +
          ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
            |UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) -
              UpperE1.chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ)| ≤ 1 / 4 →
        (∀ k : ℕ, 2 ≤ k → |epsPrimeOf D P c k| ≤ 1 / 8) →
        ∀ t : ℝ, 0 ≤ t →
          |hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t| ≤
            A * c ^ D.prob.w * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) * Real.exp (-(κ3 * c)) := by
  obtain ⟨δE, CE, hδE, hδE10, hCE, hEE⟩ := D.hEeExt_strip_le
  obtain ⟨C3, κ3, hC3, hκ3, hBDg⟩ := norm_BDOf_real_global_le D
  set w : ℕ := D.prob.w with hw_def
  have hw1 : 1 ≤ w := D.prob.hw
  have hpi := Real.pi_pos
  have hint_x : IntegrableOn (fun x : ℝ => x ^ (2 * w - 1) * Real.exp (-(2 * π) * x)) (Ioi 0) := by
    have h1 : IntegrableOn (fun x : ℝ => x ^ ((2 * w - 1 : ℕ) : ℝ) * Real.exp (-(2 * π) * x ^ (1 : ℝ))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (2 * w - 1)]) one_pos (by positivity)
    refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast, Real.rpow_one]
  set Jw : ℝ := ∫ x in Ioi (0 : ℝ), x ^ (2 * w - 1) * Real.exp (-(2 * π) * x) with hJw
  have hJw_nn : 0 ≤ Jw := integral_nonneg_of_ae <|
    (ae_restrict_iff' measurableSet_Ioi).mpr <| Eventually.of_forall fun x hx => by
      have : 0 < x := hx; positivity
  set Crad : ℝ := (2 * π) ^ w / ((w - 1).factorial : ℝ) with hCrad
  have hCrad_pos : 0 < Crad := by rw [hCrad]; positivity
  set A0 : ℝ := Crad * (CE * C3 * (2 / 3) * (1 / 3) ^ (w - 1) * Jw) + 1 with hA0
  refine ⟨A0, κ3, δE, by positivity, hκ3, hδE, fun P c d hc1 hδpos hδlt hchi hw t _ => ?_⟩
  have hc0 : 0 < c := by linarith
  have hδ10 : delta P.toCutoffParams c < 1 / 10 := hδlt.trans hδE10
  have hδ4 : delta P.toCutoffParams c < 1 / 4 := hδ10.trans (by norm_num)
  have hS0 := UpperE5.h0Of_stripContinuation D P hc0 d hδpos hδ10 hw
  have hcont := UpperE5.envProfileOf_continuousOn D P d hS0
  set K : ℝ := CE * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) * C3 * Real.exp (-(κ3 * c)) with hK
  have hK0 : 0 ≤ K := by positivity
  -- Change of variables `s = c x² / 3` on `(0, ∞)`
  let φ : ℝ → ℝ := fun x => c * x ^ 2 / 3
  have himg : φ '' Ioi 0 = Ioi 0 := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact div_pos (mul_pos hc0 (pow_pos hx 2)) (by norm_num)
    · intro hy; refine ⟨Real.sqrt (3 * y / c), Real.sqrt_pos.mpr (by have := mem_Ioi.mp hy; positivity), ?_⟩
      show c * Real.sqrt (3 * y / c) ^ 2 / 3 = y
      rw [Real.sq_sqrt (by have := mem_Ioi.mp hy; positivity)]; field_simp
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (2 * c * x / 3) (Ioi 0) x := fun x _ => by
    have := ((hasDerivAt_pow 2 x).const_mul c).div_const 3
    exact (this.congr_deriv (by simp only [Nat.cast_ofNat]; ring)).hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := fun x hx y hy hxy => by
    have hx0 : 0 < x := hx; have hy0 : 0 < y := hy
    have h1 : x ^ 2 = y ^ 2 := mul_left_cancel₀ hc0.ne' (by dsimp only [φ] at hxy; linarith)
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  have hpt : ∀ s ∈ Ioi (0 : ℝ), s ^ (w - 1) * |envProfile c (h0Of D P c d) s| ≤
      K * (s ^ (w - 1) * Real.exp (-(2 * π) * Upper.Membership.xOf c s)) := by
    intro s hs
    have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
    set x : ℝ := Upper.Membership.xOf c s
    have hx0 : 0 ≤ x := xOf_nonneg c s
    have hEe := hEE (delta P.toCutoffParams c) hδpos hδlt (x : ℂ) (by simp)
    simp only [Complex.ofReal_re, abs_of_nonneg hx0] at hEe
    have hBD := hBDg P c d hc1 hchi hw x hx0
    have hu : |envProfile c (h0Of D P c d) s| ≤ K * Real.exp (-(2 * π) * x) := by
      unfold envProfile h0Of
      calc |(D.EeExt (delta P.toCutoffParams c) (x : ℂ) * BDOf D P c d (x : ℂ)).re|
          ≤ ‖D.EeExt (delta P.toCutoffParams c) (x : ℂ) * BDOf D P c d (x : ℂ)‖ := Complex.abs_re_le_norm _
        _ = ‖D.EeExt (delta P.toCutoffParams c) (x : ℂ)‖ * ‖BDOf D P c d (x : ℂ)‖ := norm_mul _ _
        _ ≤ (CE * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π) * x)) *
              (C3 * Real.exp (-(κ3 * c))) := mul_le_mul hEe hBD (norm_nonneg _) (by positivity)
        _ = K * Real.exp (-(2 * π) * x) := by rw [hK]; ring
    calc s ^ (w - 1) * |envProfile c (h0Of D P c d) s|
        ≤ s ^ (w - 1) * (K * Real.exp (-(2 * π) * x)) := mul_le_mul_of_nonneg_left hu (pow_nonneg hs0 _)
      _ = K * (s ^ (w - 1) * Real.exp (-(2 * π) * x)) := by ring
  have hint_dom : IntegrableOn (fun s : ℝ => s ^ (w - 1) * Real.exp (-(2 * π) * Upper.Membership.xOf c s)) (Ioi 0) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    refine IntegrableOn.congr_fun (hint_x.const_mul ((2 / 3 : ℝ) * (1 / 3) ^ (w - 1) * c ^ w)) (fun x hx => ?_) measurableSet_Ioi
    have hx0 : 0 < x := hx
    simp only [φ, smul_eq_mul]
    rw [xOf_comp hc0 hx0.le, abs_of_pos (by positivity)]
    have hexp_w : (c * x ^ 2 / 3) ^ (w - 1) = (1 / 3) ^ (w - 1) * c ^ (w - 1) * x ^ (2 * (w - 1)) := by
      rw [show c * x ^ 2 / 3 = (1 / 3) * c * x ^ 2 by ring, mul_pow, mul_pow, ← pow_mul]
    have hcw : c * c ^ (w - 1) = c ^ w := by
      rw [← pow_succ', Nat.sub_add_cancel hw1]
    have hxw : x * x ^ (2 * (w - 1)) = x ^ (2 * w - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hexp_w]
    calc (2 / 3 : ℝ) * (1 / 3) ^ (w - 1) * c ^ w * (x ^ (2 * w - 1) * Real.exp (-(2 * π) * x))
        = (2 / 3 : ℝ) * (1 / 3) ^ (w - 1) * (c * c ^ (w - 1)) * ((x * x ^ (2 * (w - 1))) * Real.exp (-(2 * π) * x)) := by
            rw [hcw, hxw]
      _ = _ := by ring
  have hint_u : IntegrableOn (fun s : ℝ => s ^ (w - 1) * |envProfile c (h0Of D P c d) s|) (Ioi 0) := by
    refine (hint_dom.const_mul K).mono' ?_ ?_
    · exact (((continuous_id.pow (w - 1)).continuousOn).mul (hcont.abs.mono Ioi_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (mem_Ioi.mp hs).le _) (abs_nonneg _))]
      exact hpt s hs
  have hval_dom : ∫ s in Ioi (0 : ℝ), s ^ (w - 1) * Real.exp (-(2 * π) * Upper.Membership.xOf c s) =
      (2 / 3 : ℝ) * (1 / 3) ^ (w - 1) * c ^ w * Jw := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj, hJw, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    simp only [φ, smul_eq_mul]
    rw [xOf_comp hc0 hx0.le, abs_of_pos (by positivity)]
    have hexp_w : (c * x ^ 2 / 3) ^ (w - 1) = (1 / 3) ^ (w - 1) * c ^ (w - 1) * x ^ (2 * (w - 1)) := by
      rw [show c * x ^ 2 / 3 = (1 / 3) * c * x ^ 2 by ring, mul_pow, mul_pow, ← pow_mul]
    have hcw : c * c ^ (w - 1) = c ^ w := by rw [← pow_succ', Nat.sub_add_cancel hw1]
    have hxw : x * x ^ (2 * (w - 1)) = x ^ (2 * w - 1) := by rw [← pow_succ']; congr 1; omega
    rw [hexp_w, ← hcw, ← hxw]; ring
  have hint_le : ∫ s in Ioi (0 : ℝ), s ^ (w - 1) * |envProfile c (h0Of D P c d) s| ≤
      K * ((2 / 3 : ℝ) * (1 / 3) ^ (w - 1) * c ^ w * Jw) := by
    rw [← hval_dom, ← integral_const_mul]
    exact setIntegral_mono_on hint_u (hint_dom.const_mul K) measurableSet_Ioi hpt
  have hrad := abs_hankelTransform_le_radial_l1 hw1 (u := envProfile c (h0Of D P c d)) t
  have hfin : Crad * (K * ((2 / 3 : ℝ) * (1 / 3) ^ (w - 1) * c ^ w * Jw)) ≤
      A0 * c ^ w * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) * Real.exp (-(κ3 * c)) := by
    rw [hK, hA0]
    have hpos_fac : 0 ≤ c ^ w * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) * Real.exp (-(κ3 * c)) := by
      positivity
    nlinarith only [hpos_fac]
  exact hrad.trans ((mul_le_mul_of_nonneg_left hint_le hCrad_pos.le).trans hfin)

/-- **General-weight `ĥ_0 V` below the Cardy line on `1 / c ≤ x ≤ ξ_* - r_*`**, from the order-`(w - 1)`
lowered-edge bound (`ctu:upper-transfer`, WP-U1(c)–(d)). The factor `(1 / x)^{w - 1}` from `(b / x)^{w - 1}`
cancels `(2 x)^{w - 1}` from `VkerOf_bounds` identically to `2^{w - 1}`. -/
theorem hhatOf_mul_V_le (D : UpperDatum) {rs : ℝ} (hrs : 0 < rs) :
    ∃ A κ δ₀ : ℝ, 0 < A ∧ 0 < κ ∧ 0 < δ₀ ∧ ∀ C2 : ℝ, 0 ≤ C2 → ∀ (P : UpperParams) (c d : ℝ),
      max 1 (12 * D.prob.totalShift) ≤ c →
      0 < delta P.toCutoffParams c → delta P.toCutoffParams c < δ₀ →
      (∀ k : ℕ, 2 ≤ k → |epsPrimeOf D P c k| ≤ 1 / 8) →
      (∃ L : ℂ → ℂ, (∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → Complex.exp (L b) = BDOf D P c d b) ∧
        ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
          ‖L b - (c : ℂ) * Phi0 b - D.DeltaPhi (delta P.toCutoffParams c) b‖ ≤ C2) →
      ∀ x : ℝ, 1 / c ≤ x → x ≤ xiStar - rs →
        |hhatProfOf D P c d x| * |VkerOf D c (c * x ^ 2 / 3)| ≤
          A * Real.exp C2 * c ^ (1 / 2 : ℝ) * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) *
            x ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ * c)) := by
  obtain ⟨δh, Ch, hδh, -, hChpos, hSDall⟩ := UpperE5.h0Of_edgeHankelHyp D
  obtain ⟨δE, CE, hδE, hδE10, hCE, hEE⟩ := D.hEeExt_strip_le
  obtain ⟨δΔ, hδΔ, hδΔ4, -, CΔ, hCΔ, hΔ⟩ := outerS4bOf D.toOuterStripDatum
  set p : ℕ := D.prob.w - 1 with hp_def
  obtain ⟨Cp, hCp, hEdgeP⟩ := exists_norm_edgeHankelP_lowered_le p
  have hpi := Real.pi_pos
  set h : ℝ := min (1 / 16) (rs / 2) with hh
  have hh0 : 0 < h := lt_min (by norm_num) (by linarith)
  have hh1 : h ≤ 1 / 16 := min_le_left _ _
  have hh2 : h ≤ rs / 2 := min_le_right _ _
  set J : ℝ := ∫ v : ℝ, Real.exp (-(2 * π / 2) * |v|) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun v => (Real.exp_pos _).le
  set Q : ℝ := (2 / (2 * π)) ^ (p + 1) * Real.exp (2 * π / 2) * J with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨2 ^ p * Cp * (2 * π / 3) * CE * Real.exp CΔ * (4 * π / 3) ^ (-(1 / 2 : ℝ)) * Q + 1,
    2 * π / 3 * h * rs, min (min δh δE) δΔ, by positivity, by positivity,
    lt_min (lt_min hδh hδE) hδΔ, fun C2 hC2 P c d hc hδpos hδlt hw ⟨L, hL, hLb⟩ x hx_lo hxr => ?_⟩
  set δ := delta P.toCutoffParams c with hδ
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
  have hδ_h : δ < δh := hδlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_E : δ < δE := lt_of_lt_of_le hδlt ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_Δ : δ < δΔ := lt_of_lt_of_le hδlt (min_le_right _ _)
  have hδ4 : δ < 1 / 4 := (hδ_E.trans hδE10).trans (by norm_num)
  have hSD : EdgeHankelHyp (h0Of D P c d) (2 * π) (Ch * δ ^ (-(1 : ℝ) / 2)) :=
    hSDall P c d hc0 hδpos hδ_h hw
  obtain ⟨-, -, -, hlink⟩ := hhatOf_facts D (a := 2 * π) hc0 (by positivity) hδpos hδ4 hw hSD
  set m : ℝ := 4 * π / 3 * h * (xiStar - h) with hm
  set K : ℝ := CE * δ ^ (-(1 : ℝ) / 2) * Real.exp (-(c * m) + CΔ + C2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hdec : ∀ v : ℝ, ‖h0Of D P c d ((v : ℂ) + ((1 / 2 - h : ℝ) : ℂ) * Complex.I)‖ ≤
      K * Real.exp (-(2 * π) * |v|) := by
    intro v
    set b : ℂ := (v : ℂ) + ((1 / 2 - h : ℝ) : ℂ) * Complex.I with hb
    have hbim : b.im = 1 / 2 - h := by simp [b]
    have hbre : b.re = v := by simp [b]
    have hbim' : |b.im| ≤ 1 / 2 := by rw [hbim, abs_of_pos (by linarith)]; linarith
    have hband : |b.im - 1 / 2| < 1 / 8 := by
      rw [hbim, show 1 / 2 - h - 1 / 2 = -h by ring, abs_neg, abs_of_pos hh0]; linarith
    have hbandU : b ∈ bandUpper (1 / 4) := by change |b.im - 1 / 2| < 1 / 4; linarith
    have hEe := hEE δ hδpos hδ_E b hbim'
    have hΔb : ‖D.DeltaPhi δ b‖ ≤ CΔ := ((hΔ δ hδpos hδ_Δ).2.2 b hbandU).1
    have hL1 : ‖L b - (c : ℂ) * Phi0 b - D.DeltaPhi δ b‖ ≤ C2 :=
      hLb b (by rw [hbim, show 1 / 2 - h - 1 / 2 = -h by ring, abs_neg, abs_of_pos hh0]; exact hh1)
    have hRe : (Phi0 b).re ≤ -m := by have := re_Phi0_le (v := v) hh0 hh1; rw [hm]; exact this
    have hBD : ‖BDOf D P c d b‖ ≤ Real.exp (-(c * m) + CΔ + C2) := by
      rw [← hL b hband, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hdecomp : L b = (c : ℂ) * Phi0 b + D.DeltaPhi δ b + (L b - (c : ℂ) * Phi0 b - D.DeltaPhi δ b) := by ring
      have hre : (L b).re = c * (Phi0 b).re + (D.DeltaPhi δ b).re +
          (L b - (c : ℂ) * Phi0 b - D.DeltaPhi δ b).re := by
        conv_lhs => rw [hdecomp]
        simp
      rw [hre]
      have h1 : (D.DeltaPhi δ b).re ≤ ‖D.DeltaPhi δ b‖ := Complex.re_le_norm _
      have h2 : (L b - (c : ℂ) * Phi0 b - D.DeltaPhi δ b).re ≤ ‖L b - (c : ℂ) * Phi0 b - D.DeltaPhi δ b‖ :=
        Complex.re_le_norm _
      have h3 : c * (Phi0 b).re ≤ c * (-m) := mul_le_mul_of_nonneg_left hRe hc0.le
      linarith only [h1, h2, h3, hΔb, hL1]
    unfold h0Of
    rw [norm_mul, hbre] at *
    calc ‖D.EeExt δ b‖ * ‖BDOf D P c d b‖
        ≤ (CE * δ ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π) * |v|)) * Real.exp (-(c * m) + CΔ + C2) :=
          mul_le_mul hEe hBD (norm_nonneg _) (by positivity)
      _ = K * Real.exp (-(2 * π) * |v|) := by rw [hK]; ring
  have hη0 : 0 < 1 / 2 - h := by linarith
  have hη1 : 1 / 2 - h ≤ 1 / 2 := by linarith
  have hkh : 1 / 2 ≤ (4 * π * c * x / 3) * (1 / 2 - h) := by
    have hcx : 1 ≤ c * x := by
      have := mul_le_mul_of_nonneg_left hx_lo hc0.le
      rwa [mul_one_div_cancel hc0.ne'] at this
    have hη_ge : (7 / 16 : ℝ) ≤ 1 / 2 - h := by linarith
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have h1 : (4 * π / 3) * (7 / 16 : ℝ) ≤ (4 * π * c * x / 3) * (1 / 2 - h) := by
      have : 4 * π / 3 ≤ 4 * π * c * x / 3 := by nlinarith
      exact mul_le_mul this hη_ge (by norm_num) (by positivity)
    nlinarith
  have hbound := hEdgeP (h := h0Of D P c d) (a := 2 * π) (by positivity) hSD hc0 hx hη0 hη1 hkh hK0 hdec
  have hhat : |hhatProfOf D P c d x| = ‖edgeHankelP p c (h0Of D P c d) (c * x ^ 2 / 3)‖ := by
    rw [← hlink x hx, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨hV0, hV1⟩ := VkerOf_bounds D.prob hc hx.le
  rw [hhat, show VkerOf D c (c * x ^ 2 / 3) = D.prob.cardyV (c / 12) (c * x ^ 2 / 3) from rfl,
    abs_of_nonneg hV0]
  set A0 : ℝ := 2 ^ p * Cp * (2 * π / 3) * CE * Real.exp CΔ * (4 * π / 3) ^ (-(1 / 2 : ℝ)) * Q with hA0
  have hk12 : (4 * π * c * x / 3) ^ (-(1 / 2 : ℝ)) =
      (4 * π / 3) ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) := by
    rw [show 4 * π * c * x / 3 = (4 * π / 3) * c * x by ring,
      Real.mul_rpow (by positivity) hx.le, Real.mul_rpow (by positivity) hc0.le]
  have hc12 : c * c ^ (-(1 / 2 : ℝ)) = c ^ (1 / 2 : ℝ) := by
    have := Real.rpow_add hc0 1 (-(1 / 2 : ℝ))
    rw [Real.rpow_one] at this; rw [← this]; norm_num
  have hx_cancel : (1 / x) ^ p * (2 * x) ^ p = 2 ^ p := by
    rw [← mul_pow]; congr 1; field_simp
  have hexp : Real.exp (-(c * m)) * Real.exp (-((4 * π * c * x / 3) * (1 / 2 - h))) *
      Real.exp (c * Lfun x) ≤ Real.exp (-(2 * π / 3 * h * rs * c)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hL : c * Lfun x = c * (2 * π / 3) * x := by unfold Lfun; ring
    rw [hL, hm]
    have h1 : 0 < c * (4 * π / 3 * h) := by positivity
    have h2 : x - xiStar + h ≤ -(rs / 2) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h2 h1.le, h1, hh2, hc0, hpi, hh0]
  have hmain : ‖edgeHankelP p c (h0Of D P c d) (c * x ^ 2 / 3)‖ * D.prob.cardyV (c / 12) (c * x ^ 2 / 3) ≤
      A0 * Real.exp C2 * c ^ (1 / 2 : ℝ) * δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(2 * π / 3 * h * rs * c)) := by
    calc ‖edgeHankelP p c (h0Of D P c d) (c * x ^ 2 / 3)‖ * D.prob.cardyV (c / 12) (c * x ^ 2 / 3)
        ≤ (Cp * (2 * π * c / 3) * K * (4 * π * c * x / 3) ^ (-(1 / 2 : ℝ)) * (1 / x) ^ p *
            Real.exp (-((4 * π * c * x / 3) * (1 / 2 - h))) * Q) * ((2 * x) ^ p * Real.exp (c * Lfun x)) :=
          mul_le_mul hbound hV1 hV0 (by positivity)
      _ = ((1 / x) ^ p * (2 * x) ^ p) * (Cp * (2 * π / 3) * CE * Real.exp CΔ *
            (4 * π / 3) ^ (-(1 / 2 : ℝ)) * Q) * Real.exp C2 * (c * c ^ (-(1 / 2 : ℝ))) *
            δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-(c * m)) * Real.exp (-((4 * π * c * x / 3) * (1 / 2 - h))) *
              Real.exp (c * Lfun x)) := by
          rw [hK, hk12, Real.exp_add, Real.exp_add]; ring
      _ ≤ A0 * Real.exp C2 * c ^ (1 / 2 : ℝ) * δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(2 * π / 3 * h * rs * c)) := by
          rw [hx_cancel, hc12]
          have hnn : 0 ≤ A0 * Real.exp C2 * c ^ (1 / 2 : ℝ) * δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) := by
            positivity
          calc 2 ^ p * (Cp * (2 * π / 3) * CE * Real.exp CΔ * (4 * π / 3) ^ (-(1 / 2 : ℝ)) * Q) *
                Real.exp C2 * c ^ (1 / 2 : ℝ) * δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) *
                (Real.exp (-(c * m)) * Real.exp (-((4 * π * c * x / 3) * (1 / 2 - h))) * Real.exp (c * Lfun x))
              = A0 * Real.exp C2 * c ^ (1 / 2 : ℝ) * δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) *
                (Real.exp (-(c * m)) * Real.exp (-((4 * π * c * x / 3) * (1 / 2 - h))) * Real.exp (c * Lfun x)) := by
                  rw [hA0]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hexp hnn
  calc _ ≤ A0 * Real.exp C2 * c ^ (1 / 2 : ℝ) * δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(2 * π / 3 * h * rs * c)) := hmain
    _ ≤ (A0 + 1) * Real.exp C2 * c ^ (1 / 2 : ℝ) * δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(2 * π / 3 * h * rs * c)) := by
        have : 0 ≤ Real.exp C2 * c ^ (1 / 2 : ℝ) * δ ^ (-(1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(2 * π / 3 * h * rs * c)) := by positivity
        nlinarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.hhatOf_short_lobe_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatOf_short_lobe_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.hhatOf_mul_V_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatOf_mul_V_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE9
