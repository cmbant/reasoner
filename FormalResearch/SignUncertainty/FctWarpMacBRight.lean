/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacAmpFam
public import FormalResearch.SignUncertainty.FctWarpMacBIbp
public import FormalResearch.SignUncertainty.FctWarpMacBLeft

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: the right piece

`rightPiece`: for the right cutoff `ρR = cutR s ρ` (the amplitude vanishes for `τ < s (1 + w)`) the phase `Φ = Φ̃ + (L - L₁) τ` has `|Φ'| = R - L ≥ g`
on the support of `ρR`, so two integrations by parts (`halfline_ibp_le1`/`_ge1`) give `‖∫₀^∞ ρR a e^{icΦ}‖ ≤ C_r c^{-2}`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- `Φ' = L - R` for `Φ = Φ̃ + (L - L₁) τ`. -/
lemma concretePhi_deriv (kind : StripKernelChoice) {K4 ε c L1 α L : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose) {t : ℝ} (ht : 0 < t) :
    deriv (fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) t = L - farRK kind K4 ε c α t := by
  have hΦ_cd : ContDiffOn ℝ ∞ (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α)) (Ioi 0) :=
    concretePhiTilde_contDiffOnK kind hK4 hc hτD
  have hΦ_hd : HasDerivAt (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α))
      (deriv (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α)) t) t :=
    ((hΦ_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ => (L - L1) * t) (L - L1) t := by
    simpa using (hasDerivAt_id t).const_mul (L - L1)
  have hd : HasDerivAt (fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ)
      (deriv (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α)) t + (L - L1)) t := hΦ_hd.add hlin
  rw [hd.deriv, concretePhiTilde_deriv_eqK kind hK4 hc hτD ht]
  unfold farRK
  ring

/-- `ρR = 0` left of the plateau. -/
lemma cutR_zero_of_lt {ρ : ℝ → ℝ} {s w : ℝ} (h1 : ∀ τ, |τ - s| ≤ w * s → ρ τ = 1) {τ : ℝ}
    (hτ : τ < s + w * s) (hs : 0 < s) (hw : 0 < w) : cutR s ρ τ = 0 := by
  by_cases hxs : τ < s
  · simp [cutR, hxs]
  · have : ρ τ = 1 := h1 τ (by
      rw [abs_le]; constructor <;> nlinarith only [hτ, not_lt.mp hxs, hs, hw])
    simp [cutR, hxs, this]

set_option maxHeartbeats 800000 in
/-- **The right piece** (see the module docstring). -/
theorem rightPiece (kind : StripKernelChoice) (amp : ℝ → ℝ → ℝ → ℝ → ℝ → ℂ) (adm : ℝ → ℝ → ℝ → ℝ → Prop) (hamp : EdgeAmpFamily kind 2 adm amp) {K4 τa q w κ : ℝ} {Kρ : ℕ → ℝ} (hK4 : 1 ≤ K4) (hτa : 0 < τa) (hq : 0 < q)
    (hw : 0 < w) (hw8 : w ≤ 1 / 8) (hκ : κ ≤ 1 / 8) (hKρ : ∀ j, 0 ≤ Kρ j) :
    ∃ Cr c₀ : ℝ, 0 ≤ Cr ∧ 16 ≤ c₀ ∧ ∀ {ε c α L L1 s : ℝ} {ρ : ℝ → ℝ}, Zp kind K4 ε c α → c₀ ≤ c → adm K4 c L1 α →
      |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) → τa ≤ s → ContDiff ℝ ∞ ρ → (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) →
      (∀ τ, |τ - s| ≤ w * s → ρ τ = 1) → (∀ τ, κ * s < |τ - s| → ρ τ = 0) →
      (∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) →
      (∀ t : ℝ, s ≤ t → min (q * (t - s) / t) (1 / 2) ≤ farRK kind K4 ε c α t - L) →
      ‖∫ τ in Ioi (0 : ℝ), ((cutR s ρ τ : ℝ) : ℂ) * amp K4 c L1 α τ *
            Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ))‖ ≤
        Cr * (c ^ 2)⁻¹ := by
  obtain ⟨Kg, cg, hKg0, hcg16, hglob⟩ := R_glob kind 2 hK4
  obtain ⟨A, cA, hA0, hcA16, hAmp⟩ := hamp
  obtain ⟨Kb, cb, hKb0, hcb, hbd⟩ := farR_boundsK kind 0
  set g : ℝ := min (q * w / 2) (1 / 2) with hg
  have hg0 : 0 < g := lt_min (by positivity) (by norm_num)
  obtain ⟨C1, hC10, hle⟩ := halfline_ibp_le1 (n := 2) (by norm_num) (κ := 1) one_pos
    (K := fun _ => Kg / g) (fun _ => div_nonneg hKg0 hg0.le)
  obtain ⟨C2, hC20, hge⟩ := halfline_ibp_ge1 (n := 2) (by norm_num) (κ := 1) one_pos
    (K := fun _ => Kg / g) (fun _ => div_nonneg hKg0 hg0.le)
  set Bf : ℕ → ℝ := fun j => (9 / 8 : ℝ) ^ j * (Kρ j + 1) with hBf
  have hBf0 : ∀ j, 0 ≤ Bf j := fun j => by have := hKρ j; simp only [hBf]; positivity
  set A2 : ℝ := ((2 : ℝ) ^ 2 * ∑ j ∈ range (2 + 1), Bf j) * A with hA2
  have hA20 : 0 ≤ A2 := by
    have : 0 ≤ ∑ j ∈ range (2 + 1), Bf j := Finset.sum_nonneg fun j _ => hBf0 j
    simp only [hA2]; positivity
  set M : ℝ := max 1 (τa ^ (1 / 2 - (2 : ℝ))) with hM
  have hM0 : 0 ≤ M := (zero_le_one).trans (le_max_left _ _)
  refine ⟨(max C1 C2) * A2 * (g ^ 2)⁻¹ * M, max cg (max cA cb), by positivity, le_max_of_le_left hcg16, ?_⟩
  intro ε c α L L1 s ρ hZ hc hadm hL1 hτas hρcd hρ01 h1 h0 hρb hgapR
  obtain ⟨hccg, hccA, hccb⟩ : cg ≤ c ∧ cA ≤ c ∧ cb ≤ c := by simpa [max_le_iff] using hc
  have hc16 : 16 ≤ c := hZ.hc
  have hc0 : 0 < c := by linarith only [hc16]
  have hs0 : 0 < s := lt_of_lt_of_le hτa hτas
  have hα2 : |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
    have := hZ.hα; nlinarith only [this, sq_nonneg (c ^ (-(1 / 4 : ℝ)))]
  obtain ⟨haCd, haBd⟩ := hAmp hadm hK4 hccA hZ.hτD hZ.hK4τ hL1 hα2
  have hρ0' : ∀ τ, s / 8 < |τ - s| → ρ τ = 0 := fun τ hτ => h0 τ (by nlinarith only [hτ, hs0, hκ])
  obtain ⟨ha2cd, ha2bd⟩ := shoulder_class_mul (n := 2) (f := cutR s ρ) (Bf := Bf)
    (cutR_contDiff hρcd hw hs0 h1) hBf0
    (fun k _ t ht => cutR_bounds hs0 hw hKρ hρ01 h1 hρ0' hρb k ht) haCd hA0 haBd
  set r : ℝ := s * (1 + w) with hr
  have hr0 : 0 < r := by positivity
  have hτar : τa ≤ r := by nlinarith only [hτas, hs0, hw]
  have ha_zero : ∀ τ : ℝ, 0 < τ → τ < r → ((cutR s ρ τ : ℝ) : ℂ) * amp K4 c L1 α τ = 0 := by
    intro τ _ hτ
    rw [cutR_zero_of_lt h1 (by rw [hr] at hτ; nlinarith only [hτ]) hs0 hw]; simp
  -- the phase
  have hΦcd : ContDiffOn ℝ ((2 + 1 : ℕ) : WithTop ℕ∞)
      (fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) (Ioi r) := by
    have := ((concretePhiTilde_contDiffOnK kind (ε := ε) (L1 := L1) (α := α) hK4 hc0 hZ.hτD).add
      ((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ (fun τ : ℝ => (L - L1) * τ)).contDiffOn (s := Ioi 0)))
    exact (this.mono (Ioi_subset_Ioi hr0.le)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hlb : ∀ τ : ℝ, r < τ → 1 * g ≤ |deriv (fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) τ| := by
    intro τ hτ
    have hτ0 : 0 < τ := lt_trans hr0 hτ
    rw [concretePhi_deriv kind hK4 hc0 hZ.hτD hτ0]
    have hτs : s ≤ τ := by nlinarith only [hτ, hr, hs0, hw]
    have h1' := hgapR τ hτs
    have h2 : g ≤ min (q * (τ - s) / τ) (1 / 2) := by
      refine le_min ((min_le_left _ _).trans ?_) (min_le_right _ _)
      rw [le_div_iff₀ hτ0]
      have hws : w * τ / 2 ≤ τ - s := by
        have e1 : 0 ≤ (τ - r) * (1 - w / 2) := mul_nonneg (by linarith only [hτ]) (by linarith only [hw8])
        have e2 : 0 ≤ s * w * (1 - w) := mul_nonneg (mul_nonneg hs0.le hw.le) (by linarith only [hw8])
        rw [hr] at e1
        nlinarith only [e1, e2]
      nlinarith only [mul_le_mul_of_nonneg_left hws hq.le]
    have h3 : g ≤ farRK kind K4 ε c α τ - L := h2.trans h1'
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [h3, hg0]), one_mul]
    exact h3
  have hbdK : ∀ k, 1 ≤ k → k ≤ 2 → ∀ τ : ℝ, r < τ →
      |iteratedDeriv (k + 1) (fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) τ| ≤
        (fun _ : ℕ => Kg / g) k * edgeW τ ^ (-(k : ℤ)) *
          |deriv (fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) τ| := by
    intro k hk1 hk2 τ hτ
    have hτ0 : 0 < τ := lt_trans hr0 hτ
    have hev : deriv (fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) =ᶠ[𝓝 τ]
        fun x => L - farRK kind K4 ε c α x := by
      filter_upwards [isOpen_Ioi.mem_nhds hτ0] with x hx
      exact concretePhi_deriv kind hK4 hc0 hZ.hτD hx
    have hRcd : ContDiffAt ℝ k (farRK kind K4 ε c α) τ :=
      (((hbd hK4 hZ.hε hccb hZ.hτD hZ.hK4τ hα2).1).contDiffAt (isOpen_Ioi.mem_nhds hτ0)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hPk : iteratedDeriv (k + 1) (fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) τ =
        -iteratedDeriv k (farRK kind K4 ε c α) τ := by
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k]
      have hcd0 : ContDiffAt ℝ k (fun _ : ℝ => L) τ := contDiffAt_const
      change iteratedDeriv k ((fun _ : ℝ => L) - farRK kind K4 ε c α) τ = _
      rw [iteratedDeriv_sub hcd0 hRcd, iteratedDeriv_const]
      simp [show k ≠ 0 by omega]
    rw [hPk, abs_neg]
    have hR := hglob hZ hccg k hk1 hk2 τ hτ0
    have hP := hlb τ hτ
    rw [one_mul] at hP
    have hw0 : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ0.ne').le _
    calc |iteratedDeriv k (farRK kind K4 ε c α) τ| ≤ Kg * edgeW τ ^ (-(k : ℤ)) := hR
      _ = Kg / g * edgeW τ ^ (-(k : ℤ)) * g := by field_simp
      _ ≤ Kg / g * edgeW τ ^ (-(k : ℤ)) * |deriv (fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) τ| :=
          mul_le_mul_of_nonneg_left hP (mul_nonneg (div_nonneg hKg0 hg0.le) hw0)
  have hexp : (c * g) ^ 2 = c ^ 2 * g ^ 2 := mul_pow _ _ _
  have hinv : ((c * g) ^ 2)⁻¹ = (c ^ 2)⁻¹ * (g ^ 2)⁻¹ := by rw [hexp, mul_inv]
  have hK0 : ∀ k, 0 ≤ (fun _ : ℕ => Kg / g) k := fun _ => div_nonneg hKg0 hg0.le
  have hcc : 0 < ((c * g) ^ 2)⁻¹ := by positivity
  rcases le_or_gt r 1 with hr1 | hr1
  · have := hle (c := c) (u := g) (r := r) (A := A2) (a := fun τ : ℝ => ((cutR s ρ τ : ℝ) : ℂ) * amp K4 c L1 α τ)
      (P := fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) hc0 hg0 hr0 hr1 hA20 ha2cd ha_zero
      (fun k hk τ _ => ha2bd k hk τ (by linarith only [hr0, ‹r < τ›])) hΦcd hlb hbdK
    refine this.trans ?_
    have hrp : r ^ (1 / 2 - (2 : ℝ)) ≤ M := (Real.rpow_le_rpow_of_nonpos hτa hτar (by norm_num)).trans (le_max_right _ _)
    rw [hinv]
    have hC : C1 ≤ max C1 C2 := le_max_left _ _
    have hB : 0 ≤ A2 * ((c ^ 2)⁻¹ * (g ^ 2)⁻¹) := by positivity
    calc C1 * A2 * ((c ^ 2)⁻¹ * (g ^ 2)⁻¹) * r ^ (1 / 2 - (2 : ℝ))
        ≤ (max C1 C2) * A2 * ((c ^ 2)⁻¹ * (g ^ 2)⁻¹) * M := by
          apply mul_le_mul _ hrp (Real.rpow_nonneg hr0.le _) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hA20) (by positivity)
      _ = (max C1 C2) * A2 * (g ^ 2)⁻¹ * M * (c ^ 2)⁻¹ := by ring
  · have := hge (c := c) (u := g) (r := r) (A := A2) (a := fun τ : ℝ => ((cutR s ρ τ : ℝ) : ℂ) * amp K4 c L1 α τ)
      (P := fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) hc0 hg0 hr1.le hA20 ha2cd ha_zero
      (fun k hk τ _ => ha2bd k hk τ (by linarith only [hr0, ‹r < τ›])) hΦcd hlb hbdK
    refine this.trans ?_
    rw [hinv]
    have hC : C2 ≤ max C1 C2 := le_max_right _ _
    have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
    calc C2 * A2 * ((c ^ 2)⁻¹ * (g ^ 2)⁻¹)
        ≤ (max C1 C2) * A2 * ((c ^ 2)⁻¹ * (g ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hA20) (by positivity)
      _ ≤ (max C1 C2) * A2 * ((c ^ 2)⁻¹ * (g ^ 2)⁻¹) * M := le_mul_of_one_le_right (by positivity) hM1
      _ = (max C1 C2) * A2 * (g ^ 2)⁻¹ * M * (c ^ 2)⁻¹ := by ring

/-- info: 'FormalResearch.SignUncertainty.rightPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rightPiece

end FormalResearch.SignUncertainty
