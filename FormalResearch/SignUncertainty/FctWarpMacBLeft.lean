/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarCore
public import FormalResearch.SignUncertainty.FctWarpMacBGeo
public import FormalResearch.SignUncertainty.FctWarpMacBSurg
public import FormalResearch.SignUncertainty.FctWarpMacBCut
public import FormalResearch.SignUncertainty.FctWarpMacAmpFam
public import FormalResearch.SignUncertainty.FctWarpFarCuspGen

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: the left piece

`leftPiece`: for the left cutoff `ρL = cutL s ρ` (the amplitude vanishes for `τ ≥ s (1 - w)`), the phase integral
`∫₀^∞ ρL a e^{icΦ}` is within `C_l c^{-8/5} + (π²/6)√π (c u)^{-3/2}` of the cusp value
`(π²/12) e^{iπ/4} √(π/(c u))`, `u = L - θ₁^ε/c`.  Proof: the phase surgery `macP_surgery2` (transition cutoff `Λ`) gives a phase `Φ̂` with
`|Φ̂'| ≥ q w²` equal to `Φ` where `ρL ≠ 0`; then `cusp_halfline_estimate` (with `r = c^{-4/5}`, tail `0`) and `farEnd_pointwise`,
`farModel_integral_close` as in `farCore`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- Even extension of a phase `P` on `(0,∞)` with `P' ≥ u'/4` and symbol bounds: the shoulder-IBP phase hypotheses. -/
lemma even_phase_hyps (kind : StripKernelChoice) {P : ℝ → ℝ} {u' : ℝ} {n : ℕ} {K : ℕ → ℝ} (hP_cd : ContDiffOn ℝ ∞ P (Ioi 0))
    (hlb : ∀ t : ℝ, 0 < t → u' / 4 ≤ deriv P t)
    (hrel : ∀ k, 1 ≤ k → k ≤ n → ∀ t : ℝ, 0 < t →
      |iteratedDeriv (k + 1) P t| ≤ K k * edgeW t ^ (-(k : ℤ)) * |deriv P t|) :
    ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun s : ℝ => if 0 ≤ s then P s else P (-s)) {τ : ℝ | τ ≠ 0} ∧
    (∀ τ : ℝ, τ ≠ 0 → u' / 4 ≤ |deriv (fun s : ℝ => if 0 ≤ s then P s else P (-s)) τ|) ∧
    ∀ k, 1 ≤ k → k ≤ n → ∀ τ : ℝ, τ ≠ 0 →
      |iteratedDeriv (k + 1) (fun s : ℝ => if 0 ≤ s then P s else P (-s)) τ| ≤
        K k * edgeW τ ^ (-(k : ℤ)) * |deriv (fun s : ℝ => if 0 ≤ s then P s else P (-s)) τ| := by
  have hw_abs : ∀ τ : ℝ, edgeW |τ| = edgeW τ := fun τ => by
    rcases le_or_gt 0 τ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, edgeW_neg]
  have hd1 : ∀ τ : ℝ, τ ≠ 0 →
      |deriv (fun s : ℝ => if 0 ≤ s then P s else P (-s)) τ| = |deriv P (|τ|)| := by
    intro τ hτ
    have := farEven_deriv_abs (P := P) 1 hτ
    rw [iteratedDeriv_one, iteratedDeriv_one] at this
    exact this
  refine ⟨farEven_contDiffOnK kind (hP_cd.of_le (WithTop.coe_le_coe.mpr le_top)), fun τ hτ => ?_, fun k hk1 hkn τ hτ => ?_⟩
  · rw [hd1 τ hτ]
    exact (hlb |τ| (abs_pos.mpr hτ)).trans (le_abs_self _)
  · rw [farEven_deriv_abs (P := P) (k + 1) hτ, hd1 τ hτ, ← hw_abs τ]
    exact hrel k hk1 hkn |τ| (abs_pos.mpr hτ)

/-- The error arithmetic of the left piece for `n` integrations by parts (`1 ≤ n ≤ 7`), `r = z⁴`, `z = c^{-1/5}`. -/
lemma left_arith_n {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) {z c u u0 u' Ce Cs A AG : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (hc : c = (z ^ 5)⁻¹) (hu0 : 0 < u0) (hu : u0 ≤ u) (hu' : 0 < u') (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) (hAG : 0 ≤ AG) :
    Ce * (c * (2 * z ^ 4) ^ 3 + (2 * z ^ 4) ^ 2 + 2 * z ^ 4 / c) * (2 * (2 * z ^ 4) ^ (1 / 2 : ℝ)) +
      Cs * (A * ((c * u') ^ n)⁻¹ + AG * ((c * u) ^ n)⁻¹) * (z ^ 4) ^ (1 / 2 - (n : ℝ)) ≤
    (56 * Ce + Cs * (A * (u' ^ n)⁻¹ + AG * (u0 ^ n)⁻¹)) * z ^ (n + 2) := by
  have hz0 : z ≠ 0 := hz.ne'
  have h2r : (2 * z ^ 4) ^ (1 / 2 : ℝ) ≤ 2 * z ^ 2 := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast z 4, ← Real.rpow_mul hz.le]
    have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      rw [← Real.sqrt_eq_rpow]; rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : z ^ ((4 : ℕ) * (1 / 2 : ℝ)) = z ^ 2 := by
      rw [show ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h2]; nlinarith only [h1, sq_nonneg z, Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) (1/2:ℝ)]
  have hneg : (z ^ 4) ^ (1 / 2 - (n : ℝ)) = (z ^ (4 * n - 2))⁻¹ := by
    have hcast : ((4 : ℕ) : ℝ) * (1 / 2 - (n : ℝ)) = -(((4 * n - 2 : ℕ) : ℝ)) := by
      have h24 : 2 ≤ 4 * n := by omega
      rw [Nat.cast_sub h24]
      push_cast
      ring
    rw [← Real.rpow_natCast z 4, ← Real.rpow_mul hz.le, hcast, Real.rpow_neg hz.le, Real.rpow_natCast]
  have hcpos : 0 < c := by rw [hc]; positivity
  have hcz : c * z ^ 5 = 1 := by rw [hc]; field_simp
  have hK : Ce * (c * (2 * z ^ 4) ^ 3 + (2 * z ^ 4) ^ 2 + 2 * z ^ 4 / c) ≤ Ce * (14 * z ^ 7) := by
    apply mul_le_mul_of_nonneg_left _ hCe
    have e1 : c * (2 * z ^ 4) ^ 3 = 8 * z ^ 7 := by
      have : c * (2 * z ^ 4) ^ 3 = 8 * z ^ 7 * (c * z ^ 5) := by ring
      rw [this, hcz, mul_one]
    have e2 : 2 * z ^ 4 / c = 2 * z ^ 9 := by
      field_simp; nlinarith only [hcz]
    rw [e1, e2]
    have h8 : z ^ 8 ≤ z ^ 7 := pow_le_pow_of_le_one hz.le hz1 (by norm_num)
    have h9 : z ^ 9 ≤ z ^ 7 := pow_le_pow_of_le_one hz.le hz1 (by norm_num)
    nlinarith only [h9, h8, show (2 * z ^ 4) ^ 2 = 4 * z ^ 8 by ring]
  have hT1 : Ce * (c * (2 * z ^ 4) ^ 3 + (2 * z ^ 4) ^ 2 + 2 * z ^ 4 / c) * (2 * (2 * z ^ 4) ^ (1 / 2 : ℝ)) ≤
      56 * Ce * z ^ (n + 2) := by
    calc _ ≤ Ce * (14 * z ^ 7) * (2 * (2 * z ^ 2)) := mul_le_mul hK (by linarith only [h2r]) (by positivity) (by positivity)
      _ = 56 * Ce * z ^ 9 := by ring
      _ ≤ 56 * Ce * z ^ (n + 2) := by
          have : z ^ 9 ≤ z ^ (n + 2) := pow_le_pow_of_le_one hz.le hz1 (by omega)
          nlinarith only [this, hCe]
  have hinv : ∀ v : ℝ, 0 < v → ((c * v) ^ n)⁻¹ * (z ^ (4 * n - 2))⁻¹ = (v ^ n)⁻¹ * z ^ (n + 2) := by
    intro v hv
    have hexp : 5 * n = (4 * n - 2) + (n + 2) := by omega
    rw [hc, mul_pow, mul_inv, inv_pow, inv_inv, ← pow_mul, mul_comm (v ^ n)⁻¹, mul_assoc,
      hexp, pow_add]
    field_simp
  rw [hneg]
  have hu1 : (u ^ n)⁻¹ ≤ (u0 ^ n)⁻¹ :=
    inv_anti₀ (pow_pos hu0 n) (pow_le_pow_left₀ hu0.le hu n)
  have e1 := hinv u' hu'
  have e2 := hinv u (lt_of_lt_of_le hu0 hu)
  have hT2 : Cs * (A * ((c * u') ^ n)⁻¹ + AG * ((c * u) ^ n)⁻¹) * (z ^ (4 * n - 2))⁻¹ =
      Cs * (A * (u' ^ n)⁻¹ + AG * (u ^ n)⁻¹) * z ^ (n + 2) := by
    rw [mul_assoc, mul_assoc, add_mul, mul_assoc, mul_assoc, e1, e2]; ring
  rw [hT2]
  have : Cs * (A * (u' ^ n)⁻¹ + AG * (u ^ n)⁻¹) * z ^ (n + 2) ≤ Cs * (A * (u' ^ n)⁻¹ + AG * (u0 ^ n)⁻¹) * z ^ (n + 2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hu1, hAG]) hCs
  nlinarith only [hT1, this]

/-- The error arithmetic of the left piece, `r = z⁴`, `z = c^{-1/5}`. -/
lemma left_arith {z c u u0 u' Ce Cs A AG : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hc : c = (z ^ 5)⁻¹) (hu0 : 0 < u0)
    (hu : u0 ≤ u) (hu' : 0 < u') (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) (hAG : 0 ≤ AG) :
    Ce * (c * (2 * z ^ 4) ^ 3 + (2 * z ^ 4) ^ 2 + 2 * z ^ 4 / c) * (2 * (2 * z ^ 4) ^ (1 / 2 : ℝ)) +
      Cs * (A * ((c * u') ^ 6)⁻¹ + AG * ((c * u) ^ 6)⁻¹) * (z ^ 4) ^ (1 / 2 - (6 : ℝ)) ≤
    (56 * Ce + Cs * (A * (u' ^ 6)⁻¹ + AG * (u0 ^ 6)⁻¹)) * z ^ 8 :=
  left_arith_n (n := 6) (by norm_num) (by norm_num) hz hz1 hc hu0 hu hu' hCe hCs hAG


set_option maxHeartbeats 1600000 in
/-- **The left piece for an abstract amplitude and model with `n` integrations by parts (`1 ≤ n ≤ 7`)**:
the cut phase integral `∫₀^∞ ρL a e^{icΦ}` is within `C_l c^{-(n+2)/5}` of the model transform `∫₀^∞ G e^{icuτ}`. -/
theorem leftPiece_gen_n (kind : StripKernelChoice) (n : ℕ) (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (amp : ℝ → ℝ → ℝ → ℝ → ℝ → ℂ) (adm : ℝ → ℝ → ℝ → ℝ → Prop)
    (hamp : EdgeAmpFamily kind n adm amp) (Gm : ℝ → ℝ → ℝ → ℝ → ℝ → ℂ) {AG : ℝ} (hAG : 0 ≤ AG)
    (hGsym : ∃ cG : ℝ, ∀ {K4 c L1 α : ℝ}, adm K4 c L1 α → cG ≤ c →
      ContDiffOn ℝ (n : ℕ) (Gm K4 c L1 α) (Ioi 0) ∧
      ∀ k ≤ n, ∀ τ : ℝ, 0 < τ → ‖iteratedDeriv k (Gm K4 c L1 α) τ‖ ≤
        AG * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ))
    {K4 τa q D w κ : ℝ} {Kρ : ℕ → ℝ} (Eps : ℝ → Prop)
    (hpt : ∃ Ce ce : ℝ, 0 ≤ Ce ∧ 64 ≤ ce ∧ ∀ {ε c L1 α L : ℝ}, adm K4 c L1 α → Eps ε → ce ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
      |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → ∀ τ : ℝ, 0 < τ → τ ≤ c ^ (-(1 / 2 : ℝ)) →
        ‖amp K4 c L1 α τ *
              Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) -
            Gm K4 c L1 α τ * Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ))‖ ≤
          τ ^ (-(1 / 2 : ℝ)) * (Ce * (c * τ ^ 3 + τ ^ 2 + τ / c)))
    (hK4 : 1 ≤ K4) (hτa : 0 < τa) (hq : 0 < q) (hD : 0 ≤ D)
    (hw : 0 < w) (hw8 : w ≤ 1 / 8) (hκ : κ ≤ 1 / 8) (hKρ : ∀ j, 0 ≤ Kρ j) :
    ∃ Cl c₀ : ℝ, 0 ≤ Cl ∧ 64 ≤ c₀ ∧ ∀ {ε c α L L1 s : ℝ} {ρ : ℝ → ℝ}, Zp kind K4 ε c α → Eps ε → c₀ ≤ c → adm K4 c L1 α →
      |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) → τa ≤ s → ContDiff ℝ ∞ ρ → (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) →
      (∀ τ, |τ - s| ≤ w * s → ρ τ = 1) → (∀ τ, κ * s < |τ - s| → ρ τ = 0) →
      (∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) →
      (∀ t : ℝ, 0 < t → t ≤ s → q * (s - t) / s / 4 ≤ L - farRK kind K4 ε c α t) → q / 4 ≤ L →
      (∀ t : ℝ, 0 < t → t ≤ s → |farRK kind K4 ε c α t| ≤ Real.log (1 + π * s / 2) + D) →
      q / 8 ≤ L - ctTheta1 ε / c ∧
      ‖(∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) * amp K4 c L1 α τ *
            Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ))) -
          ∫ τ in Ioi (0 : ℝ), Gm K4 c L1 α τ * Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ))‖ ≤
        Cl * c ^ (-(((n + 2 : ℕ) : ℝ) / 5)) := by
  have hLm : 0 < 4 * q * w ^ 2 := by positivity
  set Lm : ℝ := 4 * q * w ^ 2 with hLmdef
  obtain ⟨Kg, cg, hKg0, hcg16, hglob⟩ := R_glob kind n hK4
  obtain ⟨Kb, cb, hKb0, hcb, hbd⟩ := farR_boundsK kind 0
  obtain ⟨A, cA, hA0, hcA16, hAmp⟩ := hamp
  obtain ⟨Ce, ce, hCe0, hce64, hpt⟩ := hpt
  obtain ⟨cG, hGs⟩ := hGsym
  obtain ⟨Kθ, hKθ⟩ := FctSym.ctTheta1_bound
  have hKlam0 : ∀ j, 0 ≤ (1 / (4 * w)) ^ j * Kρ j := fun j => mul_nonneg (by positivity) (hKρ j)
  set G : ℝ := π / 2 + D / τa with hG
  have hG0 : 0 ≤ G := by positivity
  set Bf : ℕ → ℝ := fun j => (1 / (4 * w)) ^ j * Kρ j + 1 +
    (1 / (4 * w)) ^ j * Kρ j * G * (τa ^ (j - 1))⁻¹ / Lm with hBf
  have hBf0 : ∀ j, 0 ≤ Bf j := fun j => by
    have := hKlam0 j
    simp only [hBf]; positivity
  obtain ⟨Ks, hKs0, hsurg⟩ := macP_surgery2 kind n (KR := fun _ => Kg / Lm) (B := Bf)
    (fun _ => div_nonneg hKg0 hLm.le) hBf0
  obtain ⟨Cs, hCs0, hcusp⟩ := cusp_halfline_estimate_gen (n := n) hn1 (K := Ks) hKs0
  have hev : ∀ {p η : ℝ}, 0 < p → 0 < η → ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → c ^ (-p) ≤ η :=
    fun {p η} hp hη => FctSym.exists_rpow_neg_le hp hη
  obtain ⟨c1, hc11, hc1⟩ := hev (p := 4 / 5) (η := τa / 4) (by norm_num) (by positivity)
  obtain ⟨c2, hc21, hc2⟩ := hev (p := 3 / 10) (η := 1 / 2) (by norm_num) (by norm_num)
  set A1 : ℝ := ((2 : ℝ) ^ n * ∑ j ∈ range (n + 1), (Kρ j + 1)) * A with hA1
  have hA10 : 0 ≤ A1 := by
    have : 0 ≤ ∑ j ∈ range (n + 1), (Kρ j + 1) := Finset.sum_nonneg fun j _ => by linarith only [hKρ j]
    simp only [hA1]; positivity
  set Cl : ℝ := 56 * Ce + Cs * (A1 * (Lm ^ n)⁻¹ + AG * ((q / 8) ^ n)⁻¹) with hCl
  have hCl0 : 0 ≤ Cl := by simp only [hCl]; positivity
  refine ⟨Cl, max cg (max cb (max cA (max ce (max c1 (max c2 (max cG (8 * |Kθ| / q + 64))))))), hCl0, ?_, ?_⟩
  · have h0 : 0 ≤ 8 * |Kθ| / q := by positivity
    have : (64 : ℝ) ≤ 8 * |Kθ| / q + 64 := by linarith only [h0]
    exact this.trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right le_rfl)))))))
  intro ε c α L L1 s ρ hZ hE hc hadm hL1 hτas hρcd hρ01 h1 h0 hρb hgap hLq hRabs
  obtain ⟨hccg, hccb, hccA, hcce, hcc1, hcc2, hccG, hccK⟩ : cg ≤ c ∧ cb ≤ c ∧ cA ≤ c ∧ ce ≤ c ∧ c1 ≤ c ∧ c2 ≤ c ∧
      cG ≤ c ∧ 8 * |Kθ| / q + 64 ≤ c := by simpa [max_le_iff] using hc
  have hc16 : 16 ≤ c := hZ.hc
  have hc0 : 0 < c := by linarith only [hc16]
  have hc1' : 1 ≤ c := by linarith only [hc16]
  have hs0 : 0 < s := lt_of_lt_of_le hτa hτas
  have hα2 : |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
    have := hZ.hα; nlinarith only [this, sq_nonneg (c ^ (-(1 / 4 : ℝ)))]
  -- the scale `z = c^{-1/5}` and `r = z⁴`
  set z : ℝ := c ^ (-(1 / 5 : ℝ)) with hzdef
  have hz0 : 0 < z := Real.rpow_pos_of_pos hc0 _
  have hz1 : z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1' (by norm_num)
  have hz5 : z ^ 5 = c⁻¹ := by
    rw [hzdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]; norm_num
  have hcz : c = (z ^ 5)⁻¹ := by rw [hz5, inv_inv]
  have hzn2 : z ^ (n + 2) = c ^ (-(((n + 2 : ℕ) : ℝ) / 5)) := by
    rw [hzdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; ring
  have hz4 : z ^ 4 = c ^ (-(4 / 5 : ℝ)) := by
    rw [hzdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  set r : ℝ := z ^ 4 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := pow_le_one₀ hz0.le hz1
  have hr_tau : 2 * r ≤ τa / 2 := by
    have := hc1 c hcc1
    rw [hz4]; linarith only [this]
  have hr_c : 2 * r ≤ c ^ (-(1 / 2 : ℝ)) := by
    have h := hc2 c hcc2
    have e : c ^ (-(4 / 5 : ℝ)) = c ^ (-(1 / 2 : ℝ)) * c ^ (-(3 / 10 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hq0 : 0 ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hc0.le _
    rw [hz4, e]; nlinarith only [h, hq0]
  -- amplitude
  obtain ⟨haCd, haBd⟩ := hAmp hadm hK4 hccA hZ.hτD hZ.hK4τ hL1 hα2
  have hcutcd : ContDiff ℝ ∞ (cutL s ρ) := cutL_contDiff hρcd hw hs0 h1
  obtain ⟨ha1cd, ha1bd⟩ := shoulder_class_mul (n := n) (f := cutL s ρ) (Bf := fun k => Kρ k + 1) hcutcd
    (fun k => by linarith only [hKρ k]) (fun k _ t ht => cutL_bounds hs0 hw hKρ hρ01 h1 hρb k ht) haCd hA0 haBd
  -- the transition cutoff
  have hρ0' : ∀ τ, s / 8 < |τ - s| → ρ τ = 0 := fun τ hτ => h0 τ (by nlinarith only [hτ, hs0, hκ])
  obtain ⟨hΛcd, hΛ0, hΛ1, hΛ01, hΛbd⟩ := lamCut_props hs0 hw hKρ hρ01 hρcd h1 hρ0' hρb
  set Λ : ℝ → ℝ := fun t => 1 - cutL s (fun τ => ρ (s + (τ - s) / (4 * w))) t with hΛ
  have hT0 : 0 < s * (1 - 3 * w / 4) := by
    have : 0 < 1 - 3 * w / 4 := by linarith only [hw8]
    positivity
  have hΛa : ∀ j ≤ n, ∀ t : ℝ, 0 < t → |iteratedDeriv j Λ t| ≤ Bf j * edgeW t ^ (-(j : ℤ)) := by
    intro j hj t ht
    refine (hΛbd j t ht).trans (mul_le_mul_of_nonneg_right ?_ (zpow_nonneg (edgeW_pos ht.ne').le _))
    have : 0 ≤ (1 / (4 * w)) ^ j * Kρ j * G * (τa ^ (j - 1))⁻¹ / Lm := by
      have := hKlam0 j; positivity
    simp only [hBf]; linarith only [this]
  have hΛb : ∀ j, 1 ≤ j → j ≤ n → ∀ t : ℝ, 0 < t → t ≤ s * (1 - 4 * w ^ 2) →
      |iteratedDeriv j Λ t| * |farRK kind K4 ε c α t| ≤ Bf j * Lm * edgeW t ^ (-(j : ℤ)) := by
    intro j hj1 hjn t ht htT
    have hts : t ≤ s := htT.trans (by nlinarith only [hs0, sq_nonneg w])
    have hΛj := lamCut_sharp hs0 hw hKρ hρcd h1 hρb hj1 t
    have hRt := hRabs t ht hts
    have hlog : Real.log (1 + π * s / 2) ≤ π * s / 2 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + π * s / 2 by have := Real.pi_pos; positivity)
      linarith only [this]
    have hGs : π * s / 2 + D ≤ G * s := by
      have : D ≤ D / τa * s := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hτa]; nlinarith only [hD, hτas]
      simp only [hG]; nlinarith only [this]
    have hsj : (s ^ j)⁻¹ * s = (s ^ (j - 1))⁻¹ := by
      have : s ^ j = s ^ (j - 1) * s := by rw [← pow_succ]; congr 1; omega
      rw [this]; field_simp
    have hsa : (s ^ (j - 1))⁻¹ ≤ (τa ^ (j - 1))⁻¹ :=
      inv_anti₀ (pow_pos hτa _) (pow_le_pow_left₀ hτa.le hτas _)
    have hKl := hKlam0 j
    have hX : (1 / (4 * w)) ^ j * Kρ j * G * (τa ^ (j - 1))⁻¹ ≤ Bf j * Lm := by
      simp only [hBf]
      have : 0 ≤ ((1 / (4 * w)) ^ j * Kρ j + 1) * Lm := by positivity
      have e : ((1 / (4 * w)) ^ j * Kρ j + 1 + (1 / (4 * w)) ^ j * Kρ j * G * (τa ^ (j - 1))⁻¹ / Lm) * Lm =
          ((1 / (4 * w)) ^ j * Kρ j + 1) * Lm + (1 / (4 * w)) ^ j * Kρ j * G * (τa ^ (j - 1))⁻¹ := by
        field_simp
      rw [e]; linarith only [this]
    have hone : (1 : ℝ) ≤ edgeW t ^ (-(j : ℤ)) := one_le_edgeW_inv ht.ne' j
    have hBL : 0 ≤ Bf j * Lm := mul_nonneg (hBf0 j) hLm.le
    calc |iteratedDeriv j Λ t| * |farRK kind K4 ε c α t|
        ≤ ((1 / (4 * w)) ^ j * Kρ j * (s ^ j)⁻¹) * (G * s) :=
          mul_le_mul hΛj (hRt.trans (by linarith only [hlog, hGs])) (abs_nonneg _)
            (mul_nonneg hKl (inv_nonneg.mpr (by positivity)))
      _ = (1 / (4 * w)) ^ j * Kρ j * G * ((s ^ j)⁻¹ * s) := by ring
      _ = (1 / (4 * w)) ^ j * Kρ j * G * (s ^ (j - 1))⁻¹ := by rw [hsj]
      _ ≤ (1 / (4 * w)) ^ j * Kρ j * G * (τa ^ (j - 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hsa (mul_nonneg hKl hG0)
      _ ≤ Bf j * Lm := hX
      _ ≤ Bf j * Lm * edgeW t ^ (-(j : ℤ)) := le_mul_of_one_le_right hBL hone
  have hRcd := (hbd hK4 hZ.hε hccb hZ.hτD hZ.hK4τ hα2).1
  have hRi : ∀ i, 1 ≤ i → i ≤ n → ∀ t : ℝ, 0 < t → t ≤ s * (1 - 4 * w ^ 2) →
      |iteratedDeriv i (farRK kind K4 ε c α) t| ≤ (fun _ : ℕ => Kg / Lm) i * Lm * edgeW t ^ (-(i : ℤ)) := by
    intro i hi1 hin t ht _
    simp only []
    rw [div_mul_cancel₀ _ hLm.ne']
    exact hglob hZ hccg i hi1 hin t ht
  have hRlow : ∀ t : ℝ, 0 < t → t ≤ s * (1 - 4 * w ^ 2) → farRK kind K4 ε c α t ≤ L - Lm / 4 := by
    intro t ht htT
    have hts : t ≤ s := htT.trans (by nlinarith only [hs0, sq_nonneg w])
    have h := hgap t ht hts
    have h2 : Lm / 4 ≤ q * (s - t) / s / 4 := by
      have : Lm ≤ q * (s - t) / s := by
        rw [le_div_iff₀ hs0, hLmdef]; nlinarith only [hq, htT, hs0]
      linarith only [this]
    linarith only [h, h2]
  have hLmL : Lm / 4 ≤ L := by
    have : Lm / 4 ≤ q / 4 := by
      rw [hLmdef]
      have : w ^ 2 ≤ 1 / 64 := by nlinarith only [hw8, hw]
      nlinarith only [this, hq]
    linarith only [this, hLq]
  obtain ⟨hP_cd, hP_eq, hP_ge, hP_rel⟩ := hsurg (ε := ε) (α := α) (L1 := L1) (L := L) (T := s * (1 - 3 * w / 4))
    (T' := s * (1 - 4 * w ^ 2)) (Lm := Lm) (Λ := Λ) hK4 hc0 hZ.hτD hT0 hLm.le hLmL hΛcd hΛ0 hΛ1 hΛ01 hΛa hΛb
    hRcd hRi hRlow
  obtain ⟨hΦh_cd, hΦh_lb, hΦh_rel⟩ := even_phase_hyps kind (P := macP kind Λ K4 ε c L1 α L) (u' := Lm) (n := n) (K := Ks)
    hP_cd hP_ge hP_rel
  -- the cusp estimate
  set u : ℝ := L - ctTheta1 ε / c with hudef
  have hθc : |ctTheta1 ε / c| ≤ q / 8 := by
    rw [abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    have h1 := hKθ ε
    have h2 : |Kθ| ≤ q / 8 * c := by
      have : 8 * |Kθ| / q ≤ c - 64 := by linarith only [hccK]
      rw [div_le_iff₀ hq] at this
      nlinarith only [this, hq]
    linarith only [h1, le_abs_self Kθ, h2]
  have hu0' : q / 8 ≤ u := by
    have := (abs_le.mp hθc).2
    linarith only [this, hLq]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu0'
  have hΦc := farPhi_continuousOnK kind (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) (L := L) hK4 hc0 hZ.hτD
  have hcut1 : ∀ τ : ℝ, 0 < τ → τ ≤ 2 * r → cutL s ρ τ = 1 := by
    intro τ hτ hτr
    have hτs : τ < s := by linarith only [hτr, hr_tau, hτas, hτa]
    have : ρ τ = 0 := h0 τ (by rw [abs_of_neg (by linarith only [hτs])]; nlinarith only [hτr, hr_tau, hτas, hτa, hκ, hs0])
    simp [cutL, hτs, this]
  have hend : ∀ τ : ℝ, 0 < τ → τ ≤ 2 * r →
      ‖(fun τ : ℝ => ((cutL s ρ τ : ℝ) : ℂ) * amp K4 c L1 α τ) τ *
            Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) -
          Gm K4 c L1 α τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ))‖ ≤
        τ ^ (-(1 / 2 : ℝ)) * (Ce * (c * (2 * r) ^ 3 + (2 * r) ^ 2 + 2 * r / c)) := by
    intro τ hτ hτr
    have := hcut1 τ hτ hτr
    simp only [this, Complex.ofReal_one, one_mul]
    refine (hpt hadm hE hcce hZ.hτD hZ.hK4τ hL1 hZ.hα τ hτ (hτr.trans hr_c)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hτ.le _)
    apply mul_le_mul_of_nonneg_left _ hCe0
    have h3 : τ ^ 3 ≤ (2 * r) ^ 3 := pow_le_pow_left₀ hτ.le hτr 3
    have h2 : τ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hτ.le hτr 2
    have h1 : τ / c ≤ 2 * r / c := div_le_div_of_nonneg_right hτr hc0.le
    have h4 : c * τ ^ 3 ≤ c * (2 * r) ^ 3 := mul_le_mul_of_nonneg_left h3 hc0.le
    linarith
  have hvan : ∀ τ : ℝ, s * (1 - 3 * w / 4) < τ → cutL s ρ τ = 0 := by
    intro τ hτ
    by_cases hτs : τ < s
    · have : ρ τ = 1 := h1 τ (by
        rw [abs_of_neg (by linarith only [hτs])]; nlinarith only [hτ, hw, hs0])
      simp [cutL, hτs, this]
    · simp [cutL, hτs]
  have htail : ∫ τ in Ioi (s * (1 - 3 * w / 4)),
      ‖(fun τ : ℝ => ((cutL s ρ τ : ℝ) : ℂ) * amp K4 c L1 α τ) τ‖ ≤ 0 := by
    have : ∫ τ in Ioi (s * (1 - 3 * w / 4)),
        ‖(fun τ : ℝ => ((cutL s ρ τ : ℝ) : ℂ) * amp K4 c L1 α τ) τ‖ = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ))]
      · simp
      · intro τ hτ
        simp only [hvan τ hτ, Complex.ofReal_zero, zero_mul, norm_zero]
    rw [this]
  have hcus := hcusp (c := c) (u := u) (u' := Lm) (r := r) (T := s * (1 - 3 * w / 4)) (A := A1) (AG := AG)
    (Ke := Ce * (c * (2 * r) ^ 3 + (2 * r) ^ 2 + 2 * r / c)) (Et := 0)
    (a := fun τ : ℝ => ((cutL s ρ τ : ℝ) : ℂ) * amp K4 c L1 α τ) (G := Gm K4 c L1 α)
    (Φ := fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ)
    (Φh := fun σ : ℝ => if 0 ≤ σ then macP kind Λ K4 ε c L1 α L σ else macP kind Λ K4 ε c L1 α L (-σ))
    hc0 hu0 hLm hr0 hr1 hT0.le hA10 hAG (by positivity) ha1cd ha1bd (hGs hadm hccG).1 (hGs hadm hccG).2 hΦc
    (hΦh_cd.mono fun τ hτ => (abs_pos.mp (hr0.trans hτ)))
    (fun τ hτ => by
      have := hΦh_lb τ (abs_pos.mp (hr0.trans hτ))
      linarith only [this])
    (fun k hk1 hkn τ hτ => hΦh_rel k hk1 hkn τ (abs_pos.mp (hr0.trans hτ)))
    (fun t ht htT => by
      simp only [ht.le, ite_true]
      exact hP_eq t ht htT) hend htail
  have hbound := left_arith_n hn1 hn7 (z := z) (c := c) (u := u) (u0 := q / 8) (u' := Lm) (Ce := Ce) (Cs := Cs) (A := A1) (AG := AG)
    hz0 hz1 hcz (by positivity) hu0' hLm hCe0 hCs0 hAG
  refine ⟨hu0', hcus.trans ?_⟩
  rw [← hzn2]
  have : Cl * z ^ (n + 2) = (56 * Ce + Cs * (A1 * (Lm ^ n)⁻¹ + AG * ((q / 8) ^ n)⁻¹)) * z ^ (n + 2) := rfl
  rw [this]
  linarith only [hbound]

/-- info: 'FormalResearch.SignUncertainty.leftPiece_gen_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leftPiece_gen_n

/-- **The left piece for an abstract amplitude and model** (see the module docstring): the cut phase integral `∫₀^∞ ρL a e^{icΦ}` is within
`C_l c^{-8/5}` of the model transform `∫₀^∞ G e^{icuτ}`, `u = L - θ₁^ε/c`, where `a = amp` is an edge-amplitude family and `G` a symbol-class model
matching `a e^{icΦ}` to the endpoint order `τ^{-1/2}(c τ³ + τ² + τ/c)` for `τ ≤ c^{-1/2}`. -/
theorem leftPiece_gen (kind : StripKernelChoice) (amp : ℝ → ℝ → ℝ → ℝ → ℝ → ℂ) (adm : ℝ → ℝ → ℝ → ℝ → Prop)
    (hamp : EdgeAmpFamily kind 6 adm amp) (Gm : ℝ → ℝ → ℝ → ℝ → ℝ → ℂ) {AG : ℝ} (hAG : 0 ≤ AG)
    (hGsym : ∃ cG : ℝ, ∀ {K4 c L1 α : ℝ}, adm K4 c L1 α → cG ≤ c →
      ContDiffOn ℝ (6 : ℕ) (Gm K4 c L1 α) (Ioi 0) ∧
      ∀ k ≤ 6, ∀ τ : ℝ, 0 < τ → ‖iteratedDeriv k (Gm K4 c L1 α) τ‖ ≤
        AG * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ))
    {K4 τa q D w κ : ℝ} {Kρ : ℕ → ℝ} (Eps : ℝ → Prop)
    (hpt : ∃ Ce ce : ℝ, 0 ≤ Ce ∧ 64 ≤ ce ∧ ∀ {ε c L1 α L : ℝ}, adm K4 c L1 α → Eps ε → ce ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
      |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → ∀ τ : ℝ, 0 < τ → τ ≤ c ^ (-(1 / 2 : ℝ)) →
        ‖amp K4 c L1 α τ *
              Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) -
            Gm K4 c L1 α τ * Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ))‖ ≤
          τ ^ (-(1 / 2 : ℝ)) * (Ce * (c * τ ^ 3 + τ ^ 2 + τ / c)))
    (hK4 : 1 ≤ K4) (hτa : 0 < τa) (hq : 0 < q) (hD : 0 ≤ D)
    (hw : 0 < w) (hw8 : w ≤ 1 / 8) (hκ : κ ≤ 1 / 8) (hKρ : ∀ j, 0 ≤ Kρ j) :
    ∃ Cl c₀ : ℝ, 0 ≤ Cl ∧ 64 ≤ c₀ ∧ ∀ {ε c α L L1 s : ℝ} {ρ : ℝ → ℝ}, Zp kind K4 ε c α → Eps ε → c₀ ≤ c → adm K4 c L1 α →
      |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) → τa ≤ s → ContDiff ℝ ∞ ρ → (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) →
      (∀ τ, |τ - s| ≤ w * s → ρ τ = 1) → (∀ τ, κ * s < |τ - s| → ρ τ = 0) →
      (∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) →
      (∀ t : ℝ, 0 < t → t ≤ s → q * (s - t) / s / 4 ≤ L - farRK kind K4 ε c α t) → q / 4 ≤ L →
      (∀ t : ℝ, 0 < t → t ≤ s → |farRK kind K4 ε c α t| ≤ Real.log (1 + π * s / 2) + D) →
      q / 8 ≤ L - ctTheta1 ε / c ∧
      ‖(∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) * amp K4 c L1 α τ *
            Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ))) -
          ∫ τ in Ioi (0 : ℝ), Gm K4 c L1 α τ * Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ))‖ ≤
        Cl * c ^ (-(8 / 5 : ℝ)) := by
  simpa [show -(((6 + 2 : ℕ) : ℝ) / 5) = -(8 / 5 : ℝ) by norm_num] using
    leftPiece_gen_n kind 6 (by norm_num) (by norm_num) amp adm hamp Gm hAG hGsym Eps hpt hK4 hτa hq hD hw hw8 hκ hKρ

/-- info: 'FormalResearch.SignUncertainty.leftPiece_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leftPiece_gen

set_option maxHeartbeats 1600000 in
/-- **The left piece** (see the module docstring): `leftPiece_gen` for the concrete `-h` amplitude and the model `farModelAmp`. -/
theorem leftPiece (kind : StripKernelChoice) {K4 τa q D w κ : ℝ} {Kρ : ℕ → ℝ} (hK4 : 1 ≤ K4) (hτa : 0 < τa) (hq : 0 < q) (hD : 0 ≤ D)
    (hw : 0 < w) (hw8 : w ≤ 1 / 8) (hκ : κ ≤ 1 / 8) (hKρ : ∀ j, 0 ≤ Kρ j) :
    ∃ Cl c₀ : ℝ, 0 ≤ Cl ∧ 64 ≤ c₀ ∧ ∀ {ε c α L L1 s : ℝ} {ρ : ℝ → ℝ}, Zp kind K4 ε c α → c₀ ≤ c →
      |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) → τa ≤ s → ContDiff ℝ ∞ ρ → (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) →
      (∀ τ, |τ - s| ≤ w * s → ρ τ = 1) → (∀ τ, κ * s < |τ - s| → ρ τ = 0) →
      (∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) →
      (∀ t : ℝ, 0 < t → t ≤ s → q * (s - t) / s / 4 ≤ L - farRK kind K4 ε c α t) → q / 4 ≤ L →
      (∀ t : ℝ, 0 < t → t ≤ s → |farRK kind K4 ε c α t| ≤ Real.log (1 + π * s / 2) + D) →
      ‖(∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) * concreteEdgeAmpK kind K4 c L1 α τ *
            Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ))) -
          ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) *
            (Real.sqrt (π / (c * (L - ctTheta1 ε / c))) : ℂ))‖ ≤
        Cl * c ^ (-(8 / 5 : ℝ)) + (π ^ 2 / 6) * Real.sqrt π * (c * (L - ctTheta1 ε / c)) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨AG, hAG0, hGcd, hGbd⟩ := farModel_symbol 6
  obtain ⟨Ce, ce, hCe0, hce64, hpt0⟩ := farEnd_pointwiseK kind
  obtain ⟨Cl, c₀, hCl0, hc₀, H⟩ := leftPiece_gen kind (concreteEdgeAmpK kind) (fun _ _ _ _ => True)
    (edgeAmpFamily_concrete kind 6) (fun _ _ _ _ => farModelAmp) hAG0 ⟨0, fun _ _ => ⟨hGcd, hGbd⟩⟩
    (fun ε => ε = 1 ∨ ε = -1)
    ⟨Ce, ce, hCe0, hce64, fun _ hε hc hτD hK4τ hL1 hα τ hτ hτc => hpt0 hK4 hε hc hτD hK4τ hL1 hα τ hτ hτc⟩
    hK4 hτa hq hD hw hw8 hκ hKρ
  refine ⟨Cl, c₀, hCl0, hc₀, fun {ε c α L L1 s ρ} hZ hc hL1 hτas hρcd hρ01 h1 h0 hρb hgap hLq hRabs => ?_⟩
  obtain ⟨hu0', hcl⟩ := H hZ hZ.hε hc trivial hL1 hτas hρcd hρ01 h1 h0 hρb hgap hLq hRabs
  have hc0 : 0 < c := by linarith only [hZ.hc]
  have hu0 : 0 < L - ctTheta1 ε / c := lt_of_lt_of_le (by positivity) hu0'
  have hz0' : 0 < c * (L - ctTheta1 ε / c) := mul_pos hc0 hu0
  have hMod := farModel_integral_close (y := c * (L - ctTheta1 ε / c)) hz0'
  have hN : ∫ τ in Ioi (0 : ℝ), farModelAmp τ * Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ)) =
      ∫ τ in Ioi (0 : ℝ), farModelAmp τ * Complex.exp (Complex.I * (((c * (L - ctTheta1 ε / c)) * τ : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [mul_assoc]
  rw [hN] at hcl
  have hfin := norm_sub_le_norm_sub_add_norm_sub
    (∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) * concreteEdgeAmpK kind K4 c L1 α τ *
        Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)))
    (∫ τ in Ioi (0 : ℝ), farModelAmp τ * Complex.exp (Complex.I * (((c * (L - ctTheta1 ε / c)) * τ : ℝ) : ℂ)))
    (((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / (c * (L - ctTheta1 ε / c))) : ℂ)))
  exact hfin.trans (add_le_add hcl hMod)

/-- info: 'FormalResearch.SignUncertainty.leftPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leftPiece

end FormalResearch.SignUncertainty
