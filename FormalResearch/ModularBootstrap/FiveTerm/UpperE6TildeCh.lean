module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tilde

/-!
# FIVE-U package E6, step F1a: the third-order jet of the taper `χ̃` for `1 ≤ a ≤ k_tip c/5`

`tilde_ch`: for `c` large and `1 ≤ a ≤ k_tip c/5`, `χ̃` is three times differentiable at `a` as a chain of its own
`deriv`s: `HasDerivAt χ̃ (χ̃' a) a`, `HasDerivAt χ̃' (χ̃'' a) a`, `HasDerivAt χ̃'' (χ̃''' a) a`.  `tilde_derivs` of `E1`
exports only the values of the derivatives; this is its differentiability half (the same open-set argument:
`χ̃ = τ̂^{-1} ∘ S` on `W = {a ∈ (3/4, k_tip c/4): S(a) ∈ (3λ/4, 1/2)}`, valid for `a ≤ k_tip c/5`, so it also covers
`a > 2N_split` where `χ̃ = χ^sh`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- A chain on an open set is the chain of the iterated `deriv`s there. -/
lemma ch_deriv_of_open {f F1 F2 F3 : ℝ → ℝ} {W : Set ℝ} (hW : IsOpen W) (h : ∀ a ∈ W, Ch f F1 F2 F3 a) :
    ∀ a ∈ W, Ch f (deriv f) (deriv (deriv f)) (deriv (deriv (deriv f))) a := by
  intro a ha
  obtain ⟨d1, d2, d3⟩ := deriv_chain_of_open hW h a ha
  have e1 : deriv f =ᶠ[𝓝 a] F1 := by
    filter_upwards [hW.mem_nhds ha] with x hx using (deriv_chain_of_open hW h x hx).1
  have e2 : deriv (deriv f) =ᶠ[𝓝 a] F2 := by
    filter_upwards [hW.mem_nhds ha] with x hx using (deriv_chain_of_open hW h x hx).2.1
  refine ⟨(h a ha).1.differentiableAt.hasDerivAt, ?_, ?_⟩
  · have := ((h a ha).2.1).congr_of_eventuallyEq e1
    rwa [← d2] at this
  · have := ((h a ha).2.2).congr_of_eventuallyEq e2
    rwa [← d3] at this

/-- **The jet of `χ̃^{(D)}`** for `1 ≤ a ≤ k_tip c/5` over any `D : OuterTipDatum`. -/
theorem tilde_chOf (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ kTip / 5 * c →
      Ch (chiTildeOf D P c) (deriv (chiTildeOf D P c)) (deriv (deriv (chiTildeOf D P c)))
        (deriv (deriv (deriv (chiTildeOf D P c)))) a := by
  obtain ⟨B, Kw, hB, hKw, c1v, hc1v, hv⟩ := tauHatInvOf_chain D P
  obtain ⟨c1S, hc1S, hS⟩ := Ch_SOf D P
  obtain ⟨c1R, hc1R, hR⟩ := S_rangeOf D P
  obtain ⟨c1q, hc1q, hq⟩ := rc_quantileOf D.toOuterStripDatum P (Kw + 1)
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  obtain ⟨Bθ, hBθ, hth⟩ := thetaScale_jet
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨max (max (max c1v c1S) (max c1R c1q)) (max c1x (2 / P.ν0)), ?_, fun c hc a ha haK => ?_⟩
  · exact le_trans hc1v (le_trans ((le_max_left _ _).trans (le_max_left _ _)) (le_max_left _ _))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcv, hcS⟩, hcR, hcq⟩, hcx, hcN⟩ := hc
  have hc0 : 0 < c := by linarith [hc1v]
  obtain ⟨t1, t2, t3, hch, hwin, hV⟩ := hv c hcv
  have hNge := nsplit_ge P hcN
  have hNpos : 0 < (Nsplit P c : ℝ) := by linarith [hNge.1]
  have hth2 : ∀ a' : ℝ, 2 * (Nsplit P c : ℝ) ≤ a' → thS (Nsplit P c : ℝ) a' = 0 :=
    (hth (Nsplit P c : ℝ) hNpos).2.2.2.2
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
  exact ch_deriv_of_open hWopen hChW a haW

/-- **The jet of `χ̃`** for `1 ≤ a ≤ k_tip c/5` (see the module docstring). -/
theorem tilde_ch (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ kTip / 5 * c →
      Ch (chiTilde P c) (deriv (chiTilde P c)) (deriv (deriv (chiTilde P c)))
        (deriv (deriv (deriv (chiTilde P c)))) a := by
  obtain ⟨c1, hc1, h⟩ := tilde_chOf virasoroOuterTipDatum P
  refine ⟨c1, hc1, fun c hc a ha haK => ?_⟩
  have hc0 : 0 < c := by linarith
  have hev : chiTildeOf virasoroOuterTipDatum P c =ᶠ[𝓝 a] chiTilde P c := by
    filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < a by linarith)] with x hx
    exact chiTildeOf_virasoro P c x (chiSh_spec_half P hc0 hx.le).1.le
  have hd1 : deriv (chiTildeOf virasoroOuterTipDatum P c) =ᶠ[𝓝 a] deriv (chiTilde P c) :=
    hev.deriv
  have hd2 : deriv (deriv (chiTildeOf virasoroOuterTipDatum P c)) =ᶠ[𝓝 a] deriv (deriv (chiTilde P c)) :=
    hd1.deriv
  have hd3 : deriv (deriv (deriv (chiTildeOf virasoroOuterTipDatum P c))) a =
      deriv (deriv (deriv (chiTilde P c))) a := hd2.deriv_eq
  obtain ⟨c0, c1', c2⟩ := h c hc a ha haK
  exact ⟨(c0.congr_of_eventuallyEq hev.symm).congr_deriv hd1.eq_of_nhds,
    (c1'.congr_of_eventuallyEq hd1.symm).congr_deriv hd2.eq_of_nhds,
    (c2.congr_of_eventuallyEq hd2.symm).congr_deriv hd3⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tilde_ch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tilde_ch

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
