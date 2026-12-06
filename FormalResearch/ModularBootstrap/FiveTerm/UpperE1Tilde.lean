module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1SRange

/-!
# FIVE-U package E1, the derivatives of the taper `χ̃` (Lemma C11 (1), taper derivative clauses)

On the open set `W = {a ∈ (3/4, k_tip c/4) : S(a) ∈ (3λ/4, 1/2)}` one has `χ̃ = τ̂^{-1} ∘ S` (`tilde_derivs`), so the three
derivatives of `χ̃` at `1 ≤ a ≤ 2N_split` are the composite of the chain of `τ̂^{-1}` (`tauHatInv_chain`) with that of `S`
(`Ch_S`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- A chain on an open set gives the iterated derivatives there. -/
lemma deriv_chain_of_open {f F1 F2 F3 : ℝ → ℝ} {W : Set ℝ} (hW : IsOpen W) (h : ∀ a ∈ W, Ch f F1 F2 F3 a) :
    ∀ a ∈ W, deriv f a = F1 a ∧ deriv (deriv f) a = F2 a ∧ deriv (deriv (deriv f)) a = F3 a := by
  have h1 : ∀ a ∈ W, deriv f a = F1 a := fun a ha => (h a ha).1.deriv
  have h2 : ∀ a ∈ W, deriv (deriv f) a = F2 a := by
    intro a ha
    have : deriv f =ᶠ[𝓝 a] F1 := by
      filter_upwards [hW.mem_nhds ha] with x hx using h1 x hx
    rw [this.deriv_eq]; exact (h a ha).2.1.deriv
  intro a ha
  refine ⟨h1 a ha, h2 a ha, ?_⟩
  have : deriv (deriv f) =ᶠ[𝓝 a] F2 := by
    filter_upwards [hW.mem_nhds ha] with x hx using h2 x hx
  rw [this.deriv_eq]; exact (h a ha).2.2.deriv

/-- `τ̂` is injective on the window where `τ̂' ≥ 1/2`. -/
lemma tauHat_inj_window {f t1 t2 t3 : ℝ → ℝ} {lo : ℝ} (hlo : xiStar ≤ lo)
    (hch : ∀ x : ℝ, xiStar < x → Ch f t1 t2 t3 x) (hhalf : ∀ x : ℝ, lo < x → x ≤ xiStar + 1 → 1 / 2 ≤ t1 x)
    {x y : ℝ} (hx : lo < x) (hx1 : x ≤ xiStar + 1) (hy : lo < y) (hy1 : y ≤ xiStar + 1) (hxy : f x = f y) : x = y := by
  have hmono : StrictMonoOn f (Ioc lo (xiStar + 1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) ?_ ?_
    · intro z hz
      exact (hch z (by linarith [hz.1])).1.continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ioc] at hz
      rw [(hch z (by linarith [hz.1])).1.deriv]
      have := hhalf z hz.1 hz.2.le
      linarith
  exact hmono.injOn ⟨hx, hx1⟩ ⟨hy, hy1⟩ hxy

/-- **Derivatives of `χ̃`** over `D : OuterTipDatum`. For `1 ≤ a ≤ 2N_split`, `χ̃_a = τ̂^{-1}(S(a))` lies in the window, `τ̂(χ̃_a) = S(a)`, and its
first three derivatives are the composite of the chains of `τ̂^{-1}` and `S`. -/
theorem tilde_derivsOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ B Kw : ℝ, 1 ≤ B ∧ 1 ≤ Kw ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∃ t1 t2 t3 : ℝ → ℝ, (∀ x : ℝ, xiStar < x → Ch (tauHatOf D P c) t1 t2 t3 x) ∧
      (∀ x : ℝ, xiStar + Kw / c < x → x ≤ xiStar + 1 →
        1 / 2 ≤ t1 x ∧ |t1 x| ≤ B ∧ |t2 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 2)⁻¹) ∧
          |t3 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 3)⁻¹)) ∧
      ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) →
        xiStar + Kw / c < chiTildeOf D P c a ∧ chiTildeOf D P c a ≤ xiStar + 1 ∧ tauHatOf D P c (chiTildeOf D P c a) = SfunOf D P c a ∧
        deriv (chiTildeOf D P c) a = (t1 (chiTildeOf D P c a))⁻¹ * sj1Of D P c t1 a ∧
        deriv (deriv (chiTildeOf D P c)) a =
          -(t2 (chiTildeOf D P c a) * ((t1 (chiTildeOf D P c a))⁻¹) ^ 3) * sj1Of D P c t1 a ^ 2 +
            (t1 (chiTildeOf D P c a))⁻¹ * sj2Of D P c t1 t2 a ∧
        deriv (deriv (deriv (chiTildeOf D P c))) a =
          -(t3 (chiTildeOf D P c a) * ((t1 (chiTildeOf D P c a))⁻¹) ^ 4 +
              3 * t2 (chiTildeOf D P c a) * ((t1 (chiTildeOf D P c a))⁻¹) ^ 2 *
                (-(t2 (chiTildeOf D P c a) * ((t1 (chiTildeOf D P c a))⁻¹) ^ 3))) * sj1Of D P c t1 a ^ 3 +
            3 * (-(t2 (chiTildeOf D P c a) * ((t1 (chiTildeOf D P c a))⁻¹) ^ 3) * (sj1Of D P c t1 a * sj2Of D P c t1 t2 a)) +
            (t1 (chiTildeOf D P c a))⁻¹ * sj3Of D P c t1 t2 t3 a := by
  obtain ⟨B, Kw, hB, hKw, c1v, hc1v, hv⟩ := tauHatInvOf_chain D P
  obtain ⟨c1S, hc1S, hS⟩ := Ch_SOf D P
  obtain ⟨c1R, hc1R, hR⟩ := S_rangeOf D P
  obtain ⟨c1q, hc1q, hq⟩ := rc_quantileOf D.toOuterStripDatum P (Kw + 1)
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  obtain ⟨Bθ, hBθ, hth⟩ := thetaScale_jet
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨B, Kw, hB, hKw, max (max (max c1v c1S) (max c1R c1q)) (max c1x (2 / P.ν0)), ?_, fun c hc => ?_⟩
  · exact le_trans hc1v (le_trans ((le_max_left _ _).trans (le_max_left _ _)) (le_max_left _ _))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcv, hcS⟩, hcR, hcq⟩, hcx, hcN⟩ := hc
  have hc0 : 0 < c := by linarith [hc1v]
  obtain ⟨t1, t2, t3, hch, hwin, hV⟩ := hv c hcv
  refine ⟨t1, t2, t3, hch, hwin, fun a ha haN => ?_⟩
  have hNge := nsplit_ge P hcN
  have hNpos : 0 < (Nsplit P c : ℝ) := by linarith [hNge.1]
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have haK : a ≤ kTip / 5 * c := by
    have h1 : P.ν0 * c ≤ kTip / 10 * c := mul_le_mul_of_nonneg_right hν hc0.le
    linarith
  have hth2 : ∀ a' : ℝ, 2 * (Nsplit P c : ℝ) ≤ a' → thS (Nsplit P c : ℝ) a' = 0 := (hth (Nsplit P c : ℝ) hNpos).2.2.2.2
  -- the chain of `S` at every `a' > 3/4`
  have hSd : ∀ a' : ℝ, 3 / 4 < a' → Ch (SfunOf D P c) (sj1Of D P c t1) (sj2Of D P c t1 t2) (sj3Of D P c t1 t2 t3) a' := fun a' ha' =>
    hS c hcS t1 t2 t3 a' ha' (hch _ (hq c hcq a' ha'.le).1)
  set W : Set ℝ := Ioo (3 / 4) (kTip / 4 * c) ∩ SfunOf D P c ⁻¹' Ioo (3 / 4 * lam c) (1 / 2) with hW
  have hWopen : IsOpen W := by
    refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_Ioo isOpen_Ioo
    exact fun a' ha' => (hSd a' ha'.1).1.continuousAt.continuousWithinAt
  have hmemW : ∀ a' : ℝ, 1 ≤ a' → a' ≤ kTip / 5 * c → a' ∈ W := by
    intro a' h1 h2
    have h3 : a' ≤ kTip / 4 * c := by nlinarith only [h2, hk, hc0]
    obtain ⟨r1, r2, -, -, -⟩ := hR c hcR a' h1 h3
    refine ⟨⟨by linarith, by nlinarith only [h2, hk, hc0]⟩, ?_, ?_⟩
    · exact r1
    · show SfunOf D P c a' < 1 / 2
      linarith
  have haW : a ∈ W := hmemW a ha haK
  -- `χ̃ = τ̂^{-1} ∘ S` on `W`
  have hEq : ∀ a' ∈ W, chiTildeOf D P c a' = tauHatInvOf D P c (SfunOf D P c a') := by
    intro a' ha'
    by_cases h2 : a' ≤ 2 * (Nsplit P c : ℝ)
    · unfold chiTildeOf
      rw [ite_eq_left h2]
      congr 1
      unfold SfunOf GfunOf RfunOf thS
      ring
    · have h2' := not_le.mp h2
      have h1a : 1 ≤ a' := by linarith [hNge.1]
      obtain ⟨⟨-, hak⟩, hs1, hs2⟩ := ha'
      obtain ⟨hlt, -, hcr⟩ := hq c hcq a' (by linarith)
      obtain ⟨-, -, -, hr1, -⟩ := hsz c hcx a' h1a (by linarith)
      have hSR : SfunOf D P c a' = tauHatOf D P c (chiShOf D.toOuterStripDatum P c a') := by
        unfold SfunOf RfunOf
        rw [hth2 a' h2'.le]; unfold GfunOf RfunOf; ring
      obtain ⟨hw1, hw2, hw3, -⟩ := hV (SfunOf D P c a') hs1 hs2
      unfold chiTildeOf
      rw [ite_eq_right h2]
      have hXw : xiStar + Kw / c < chiShOf D.toOuterStripDatum P c a' := by
        have : Kw / c < chiShOf D.toOuterStripDatum P c a' - xiStar := by
          rw [div_lt_iff₀ hc0]; linarith
        linarith
      have hKc : 0 < Kw / c := by positivity
      refine (tauHat_inj_window (lo := xiStar + Kw / c) (by linarith) hch
        (fun x hx hx1 => (hwin x hx hx1).1) hXw (by linarith) hw1 hw2 ?_)
      rw [hw3, hSR]
  -- the chain of `χ̃` on `W`
  have hChW : ∀ a' ∈ W, Ch (chiTildeOf D P c)
      (fun x => (t1 (tauHatInvOf D P c (SfunOf D P c x)))⁻¹ * sj1Of D P c t1 x)
      (fun x => -(t2 (tauHatInvOf D P c (SfunOf D P c x)) * ((t1 (tauHatInvOf D P c (SfunOf D P c x)))⁻¹) ^ 3) * sj1Of D P c t1 x ^ 2 +
        (t1 (tauHatInvOf D P c (SfunOf D P c x)))⁻¹ * sj2Of D P c t1 t2 x)
      (fun x => -(t3 (tauHatInvOf D P c (SfunOf D P c x)) * ((t1 (tauHatInvOf D P c (SfunOf D P c x)))⁻¹) ^ 4 +
              3 * t2 (tauHatInvOf D P c (SfunOf D P c x)) * ((t1 (tauHatInvOf D P c (SfunOf D P c x)))⁻¹) ^ 2 *
                (-(t2 (tauHatInvOf D P c (SfunOf D P c x)) * ((t1 (tauHatInvOf D P c (SfunOf D P c x)))⁻¹) ^ 3))) * sj1Of D P c t1 x ^ 3 +
            3 * (-(t2 (tauHatInvOf D P c (SfunOf D P c x)) * ((t1 (tauHatInvOf D P c (SfunOf D P c x)))⁻¹) ^ 3) *
              (sj1Of D P c t1 x * sj2Of D P c t1 t2 x)) +
            (t1 (tauHatInvOf D P c (SfunOf D P c x)))⁻¹ * sj3Of D P c t1 t2 t3 x) a' := by
    intro a' ha'
    have hVc := (hV (SfunOf D P c a') ha'.2.1 ha'.2.2).2.2.2
    have hcomp := Ch.comp hVc (hSd a' ha'.1.1)
    have hev : chiTildeOf D P c =ᶠ[𝓝 a'] fun x => tauHatInvOf D P c (SfunOf D P c x) := by
      filter_upwards [hWopen.mem_nhds ha'] with x hx using hEq x hx
    exact ⟨hcomp.1.congr_of_eventuallyEq hev, hcomp.2.1, hcomp.2.2⟩
  obtain ⟨d1, d2, d3⟩ := deriv_chain_of_open hWopen hChW a haW
  have hy := hEq a haW
  obtain ⟨hs1, hs2⟩ := haW.2
  obtain ⟨hw1, hw2, hw3, -⟩ := hV (SfunOf D P c a) hs1 hs2
  rw [← hy] at hw1 hw2 hw3 d1 d2 d3
  exact ⟨hw1, hw2, hw3, d1, d2, d3⟩

/-- **Derivatives of `χ̃`**, Virasoro instance of `tilde_derivsOf`. -/
theorem tilde_derivs (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ B Kw : ℝ, 1 ≤ B ∧ 1 ≤ Kw ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∃ t1 t2 t3 : ℝ → ℝ, (∀ x : ℝ, xiStar < x → Ch (tauHat P c) t1 t2 t3 x) ∧
      (∀ x : ℝ, xiStar + Kw / c < x → x ≤ xiStar + 1 →
        1 / 2 ≤ t1 x ∧ |t1 x| ≤ B ∧ |t2 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 2)⁻¹) ∧
          |t3 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 3)⁻¹)) ∧
      ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) →
        xiStar + Kw / c < chiTilde P c a ∧ chiTilde P c a ≤ xiStar + 1 ∧ tauHat P c (chiTilde P c a) = Sfun P c a ∧
        deriv (chiTilde P c) a = (t1 (chiTilde P c a))⁻¹ * sj1 P c t1 a ∧
        deriv (deriv (chiTilde P c)) a =
          -(t2 (chiTilde P c a) * ((t1 (chiTilde P c a))⁻¹) ^ 3) * sj1 P c t1 a ^ 2 +
            (t1 (chiTilde P c a))⁻¹ * sj2 P c t1 t2 a ∧
        deriv (deriv (deriv (chiTilde P c))) a =
          -(t3 (chiTilde P c a) * ((t1 (chiTilde P c a))⁻¹) ^ 4 +
              3 * t2 (chiTilde P c a) * ((t1 (chiTilde P c a))⁻¹) ^ 2 *
                (-(t2 (chiTilde P c a) * ((t1 (chiTilde P c a))⁻¹) ^ 3))) * sj1 P c t1 a ^ 3 +
            3 * (-(t2 (chiTilde P c a) * ((t1 (chiTilde P c a))⁻¹) ^ 3) * (sj1 P c t1 a * sj2 P c t1 t2 a)) +
            (t1 (chiTilde P c a))⁻¹ * sj3 P c t1 t2 t3 a := by
  obtain ⟨B, Kw, hB, hKw, c1, hc1, h⟩ := tilde_derivsOf virasoroOuterTipDatum P hν
  refine ⟨B, Kw, hB, hKw, max c1 1, hc1.trans (le_max_left _ _), fun c hc => ?_⟩
  have hc0 : 0 < c := by have := (le_max_right c1 1).trans hc; linarith
  obtain ⟨t1, t2, t3, hch, hwin, hA⟩ := h c ((le_max_left _ _).trans hc)
  refine ⟨t1, t2, t3, fun x hx => Ch_tauHat_of_Of P c hx (hch x hx), hwin, fun a ha haN => ?_⟩
  obtain ⟨e1, e2, e3, d1, d2, d3⟩ := hA a ha haN
  have ha' : 1 / 2 ≤ a := by linarith
  have hev : chiTildeOf virasoroOuterTipDatum P c =ᶠ[𝓝 a] chiTilde P c := by
    filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < a by linarith)] with y hy
    exact chiTildeOf_virasoro P c y (chiSh_spec_half P hc0 (le_of_lt hy)).1.le
  have ev0 : chiTildeOf virasoroOuterTipDatum P c a = chiTilde P c a := hev.self_of_nhds
  have hd1 : deriv (chiTilde P c) a = deriv (chiTildeOf virasoroOuterTipDatum P c) a := hev.deriv_eq.symm
  have hd2 : deriv (deriv (chiTilde P c)) a = deriv (deriv (chiTildeOf virasoroOuterTipDatum P c)) a :=
    hev.deriv.deriv_eq.symm
  have hd3 : deriv (deriv (deriv (chiTilde P c))) a = deriv (deriv (deriv (chiTildeOf virasoroOuterTipDatum P c))) a :=
    hev.deriv.deriv.deriv_eq.symm
  have hKc : 0 < Kw / c := div_pos (by linarith) hc0
  rw [ev0] at e1 e2 e3 d1 d2 d3
  rw [SfunOf_virasoro P hc0 ha', tauHatOf_virasoro P c (by linarith)] at e3
  simp only [sj1Of_virasoro P hc0 ha' t1, sj2Of_virasoro P hc0 ha' t1 t2, sj3Of_virasoro P hc0 ha' t1 t2 t3] at d1 d2 d3
  rw [hd1]; rw [hd2]; rw [hd3]
  exact ⟨e1, e2, e3, d1, d2, d3⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tilde_derivsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tilde_derivsOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tilde_derivs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tilde_derivs

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
