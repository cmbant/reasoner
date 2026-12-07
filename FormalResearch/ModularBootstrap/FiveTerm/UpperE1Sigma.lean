module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Quantile
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Hol
public import FormalResearch.ModularBootstrap.FiveTerm.OuterTipDatum
public import FormalResearch.Special.AirySiteMain

/-!
# FIVE-U package E1, the site error `σ̂(χ^sh_a) - Φ_a` (Lemma C11 (1), `cts:sh-site-err`)

For `x > ξ_*`, `τ̂(x) = τ(x) + δφ_δ(x)/(3π k_tip c √τ(x))` (the tip chart `Ψ_δ` evaluated at `τ = langerTau x`), and with
`n = c N(x)`, `w = δφ_δ(x)/(3π)` the exact identity `σ̂(x)³ = (n + w)³/n` holds (`sigmaHat_cube`; `σ̂ = τ̂/λ`,
`λ³ = (k_tip c)^{-2}`, `k_tip τ^{3/2} = N`).  At `x = χ^sh_a`, `n + 3w/2 = a - 1/4 =: A`, hence
`σ̂³ - A² = w²(3/4 + w/n) ∈ [0, 2 w²]` and, with `|δφ_δ| ≤ C √r`, `r ≤ (5/2) λ Φ_a`:
`0 ≤ σ̂(χ^sh_a) - Φ_a ≤ C λ/Φ_a ≤ C' c^{-2/3} a^{-2/3}` for all real `a ≥ 1` (`sigmaHat_site_error`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-! ### 0. The tip-chart objects over an `OuterTipDatum` -/

/-- `τ̂(x) = τ(x) + c'^{-1} Ψ_δ^{(D)}(τ(x))` over `D : OuterTipDatum`. -/
noncomputable def tauHatOf (D : OuterTipDatum) (P : CutoffParams) (c x : ℝ) : ℝ :=
  langerTau x + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) (langerTau x)

/-- `σ̂ = τ̂/λ` over `D : OuterTipDatum`. -/
noncomputable def sigmaHatOf (D : OuterTipDatum) (P : CutoffParams) (c x : ℝ) : ℝ :=
  tauHatOf D P c x / lam c

/-- First crossing of `τ̂` over `D : OuterTipDatum`. -/
noncomputable def tauHatInvOf (D : OuterTipDatum) (P : CutoffParams) (c s : ℝ) : ℝ :=
  sInf {x : ℝ | xiStar ≤ x ∧ s ≤ tauHatOf D P c x}

/-- The tapered site curve over `D : OuterTipDatum`. -/
noncomputable def chiTildeOf (D : OuterTipDatum) (P : CutoffParams) (c a : ℝ) : ℝ :=
  if a ≤ 2 * (Nsplit P c : ℝ) then
    tauHatInvOf D P c
      (thetaCut (a / (Nsplit P c : ℝ)) * (lam c * airySite a) +
        (1 - thetaCut (a / (Nsplit P c : ℝ))) * tauHatOf D P c (chiShOf D.toOuterStripDatum P c a))
  else chiShOf D.toOuterStripDatum P c a

/-- First site over `D : OuterTipDatum`. -/
noncomputable def chi1Of (D : OuterTipDatum) (P : CutoffParams) (c d : ℝ) : ℝ :=
  tauHatInvOf D P c (lam c * (|airyZero 1| + d) / kappaComb)

/-- The split point over `D : OuterTipDatum`. -/
noncomputable def xsplitOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) : ℝ :=
  chiTildeOf D P c (Nsplit P c : ℝ)

/-- On `x ≥ ξ_*` the Virasoro `τ̂` is `tauHatOf virasoroOuterTipDatum` (`τ(x) ≥ 0`). -/
lemma tauHatOf_virasoro (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar ≤ x) :
    tauHatOf virasoroOuterTipDatum P c x = tauHat P c x := by
  have hτ := langerTau_nonneg hx
  unfold tauHatOf tauHat
  congr 2
  rcases hτ.lt_or_eq with h | h
  · unfold UpperE0.psiDeltaOf psiDelta
    simp only [h, ↓reduceIte]
    rfl
  · rw [← h]
    unfold UpperE0.psiDeltaOf psiDelta
    simp only [lt_irrefl, ↓reduceIte]
    rfl

lemma sigmaHatOf_virasoro (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar ≤ x) :
    sigmaHatOf virasoroOuterTipDatum P c x = sigmaHat P c x := by
  unfold sigmaHatOf sigmaHat
  rw [tauHatOf_virasoro P c hx]

lemma tauHatInvOf_virasoro (P : CutoffParams) (c s : ℝ) :
    tauHatInvOf virasoroOuterTipDatum P c s = tauHatInv P c s := by
  unfold tauHatInvOf tauHatInv
  congr 1
  ext x
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [← tauHatOf_virasoro P c h1]⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [tauHatOf_virasoro P c h1]⟩

lemma chi1Of_virasoro (P : CutoffParams) (c d : ℝ) :
    chi1Of virasoroOuterTipDatum P c d = chi1 P c d := by
  unfold chi1Of chi1
  rw [tauHatInvOf_virasoro]

lemma chiTildeOf_virasoro (P : CutoffParams) (c a : ℝ) (h : xiStar ≤ chiSh P c a) :
    chiTildeOf virasoroOuterTipDatum P c a = chiTilde P c a := by
  unfold chiTildeOf chiTilde
  show (if _ then _ else _) = _
  simp only [tauHatInvOf_virasoro]
  have := tauHatOf_virasoro P c h
  exact if_congr Iff.rfl (by rw [show chiShOf virasoroOuterTipDatum.toOuterStripDatum P c a = chiSh P c a from rfl, this]) rfl

lemma xsplitOf_virasoro (P : CutoffParams) (c : ℝ) (h : xiStar ≤ chiSh P c (Nsplit P c : ℝ)) :
    xsplitOf virasoroOuterTipDatum P c = xsplit P c :=
  chiTildeOf_virasoro P c _ h

lemma tauHatOf_eq (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar < x) :
    tauHatOf D P c x = langerTau x + c⁻¹ * (D.dphi (delta P c) x / (3 * π * kTip * √(langerTau x))) := by
  unfold tauHatOf UpperE0.psiDeltaOf
  rw [ite_eq_left (langerTau_pos_of_gt hx), langerTauInv_langerTau hx.le]

lemma tauHat_eq (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar < x) :
    tauHat P c x = langerTau x + c⁻¹ * (dphi (delta P c) x / (3 * π * kTip * √(langerTau x))) := by
  rw [← tauHatOf_virasoro P c hx.le]
  exact tauHatOf_eq virasoroOuterTipDatum P c hx

/-- `σ̂³ = (n + w)³/n` with `n = c N(x)`, `w = δφ_δ(x)/(3π)`. -/
lemma sigmaHatOf_cube (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : xiStar < x) :
    sigmaHatOf D P c x ^ 3 =
      (c * cumulN x + D.dphi (delta P c) x / (3 * π)) ^ 3 / (c * cumulN x) := by
  have hk := kTip_pos
  have hpi := Real.pi_pos
  have hτ := langerTau_pos_of_gt hx
  set τ := langerTau x with hτdef
  set s := √τ with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hτ
  have hss : s * s = τ := Real.mul_self_sqrt hτ.le
  have hN : cumulN x = kTip * (s * s * s) := by
    rw [cumulN_eq_kTip_mul_langerTau hx.le, ← hτdef, rpow_three_halves' hτ.le, ← hs, ← hss]
  unfold sigmaHatOf
  rw [tauHatOf_eq D P c hx, ← hτdef, ← hs, div_pow]
  have hl : lam c ^ 3 = 1 / (kTip * c) ^ 2 := lambdaComb_cube hc
  rw [hl, hN, ← hss]
  field_simp

lemma sigmaHat_cube (P : CutoffParams) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : xiStar < x) :
    sigmaHat P c x ^ 3 =
      (c * cumulN x + dphi (delta P c) x / (3 * π)) ^ 3 / (c * cumulN x) := by
  rw [← sigmaHatOf_virasoro P c hx.le]
  exact sigmaHatOf_cube virasoroOuterTipDatum P hc hx

lemma cube_identity {n w : ℝ} (hn : n ≠ 0) :
    (n + w) ^ 3 / n - (n + 3 / 2 * w) ^ 2 = w ^ 2 * (3 / 4 + w / n) := by
  field_simp
  ring

/-- `(4/5)(x - ξ_*) ≤ τ(x)` for `x ≥ ξ_*` (`τ(ξ_*) = 0`, `τ' ≥ 4/5`). -/
lemma langerTau_ge_lin {x : ℝ} (hx : xiStar ≤ x) : 4 / 5 * (x - xiStar) ≤ langerTau x := by
  have hxi := xiStar_pos
  have hc : ContinuousOn langerTau (Ici xiStar) :=
    (contDiffOn_langerTau 1).continuousOn.mono (fun y hy => lt_of_lt_of_le hxi hy)
  have hd : DifferentiableOn ℝ langerTau (interior (Ici xiStar)) := by
    rw [interior_Ici]
    exact ((contDiffOn_langerTau 1).differentiableOn (by norm_num)).mono (fun y hy => lt_trans hxi hy)
  have h := (convex_Ici xiStar).mul_sub_le_image_sub_of_le_deriv hc hd (C := 4 / 5)
    (fun y hy => by rw [interior_Ici] at hy; exact langerTau_deriv_ge hy.le) xiStar le_rfl x hx hx
  rwa [langerTau_xiStar, sub_zero] at h

lemma airySitePhi_cube {a : ℝ} (ha : 1 / 4 ≤ a) : airySitePhi a ^ 3 = (a - 1 / 4) ^ 2 := by
  unfold airySitePhi
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  norm_num

/-- **Site error** (`cts:sh-site-err`, `j = 0`): for `c` large and all real `a ≥ 1`,
`0 ≤ σ̂(χ^sh_a) - Φ_a ≤ C c^{-2/3} a^{-2/3}`, `Φ_a = (a - 1/4)^{2/3}`.  Class: proved. -/
theorem sigmaHatOf_site_error (E : OuterTipDatum) (P : CutoffParams) : ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → 0 ≤ sigmaHatOf E P c (chiShOf E.toOuterStripDatum P c a) - airySitePhi a ∧
      |sigmaHatOf E P c (chiShOf E.toOuterStripDatum P c a) - airySitePhi a| ≤ C * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) := by
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_boundsOf E.toOuterStripDatum P
  obtain ⟨C1, hC1, hs⟩ := dphiOf_abs_le_sqrt E.toOuterStripDatum
  have hk := kTip_pos
  have hpi := Real.pi_pos
  set K : ℝ := kTip ^ (-(2 / 3) : ℝ) * (3 / 4 : ℝ) ^ (-(2 / 3) : ℝ) with hKdef
  have hK0 : 0 < K := by positivity
  refine ⟨5 * C1 ^ 2 / (9 * π ^ 2) * K, by positivity, max c1q ((8 * P.Kδ) ^ 2 + 1), ?_,
    fun c hc a ha => ?_⟩
  · exact le_trans hc1q (le_max_left _ _)
  have hc1 : c1q ≤ c := (le_max_left _ _).trans hc
  have hcK : (8 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hKd := P.Kδ_pos
  have hc1' : 1 ≤ c := by nlinarith [sq_nonneg (8 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_nonneg P hc1'
  have hδ1 : delta P c ≤ 1 := (delta_le_quarter P hcK).trans (by norm_num)
  obtain ⟨hlt, hM, hNlo, hNhi⟩ := hq c hc1 a ha
  set x := chiShOf E.toOuterStripDatum P c a with hx
  set A : ℝ := a - 1 / 4 with hA
  have hA0 : 3 / 4 ≤ A := by rw [hA]; linarith
  have hAa : 3 / 4 * a ≤ A := by rw [hA]; linarith
  set Φ := airySitePhi a with hΦ
  have hΦ0 : 0 < Φ := by
    rw [hΦ]; unfold airySitePhi; apply Real.rpow_pos_of_pos; linarith
  have hΦ3 : Φ ^ 3 = A ^ 2 := airySitePhi_cube (by linarith)
  set N := cumulN x with hN
  have hN0 : 0 < N := cumulN_pos hlt
  set D := E.dphi (delta P c) x with hD
  set r := x - xiStar with hr
  have hr0 : 0 < r := sub_pos.mpr hlt
  set τ := langerTau x with hτ
  have hτ0 : 0 < τ := langerTau_pos_of_gt hlt
  have hτr : 4 / 5 * r ≤ τ := langerTau_ge_lin hlt.le
  have hτ3 : τ ^ 3 = (N / kTip) ^ 2 := langerTau_cube hlt
  have hlam3 : lam c ^ 3 = 1 / (kTip * c) ^ 2 := lambdaComb_cube hc0
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  -- τ ≤ 2 λ Φ
  have hτle : τ ≤ 2 * lam c * Φ := by
    have h1 : N ≤ 3 / 2 * A / c := by rw [le_div_iff₀ hc0]; linarith
    have h2 : τ ^ 3 ≤ (2 * lam c * Φ) ^ 3 := by
      rw [hτ3, mul_pow, mul_pow, hlam3, hΦ3]
      have h3 : N / kTip ≤ 3 / 2 * A / c / kTip := div_le_div_of_nonneg_right h1 hk.le
      have h4 : (N / kTip) ^ 2 ≤ (3 / 2 * A / c / kTip) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h3 2
      refine h4.trans ?_
      have e : (3 / 2 * A / c / kTip) ^ 2 = 9 / 4 * (A ^ 2 / (kTip * c) ^ 2) := by
        field_simp; ring
      rw [e]
      have : 0 ≤ A ^ 2 / (kTip * c) ^ 2 := by positivity
      have e2 : (2 : ℝ) ^ 3 * (1 / (kTip * c) ^ 2) * A ^ 2 = 8 * (A ^ 2 / (kTip * c) ^ 2) := by ring
      rw [e2]; linarith
    exact (pow_le_pow_iff_left₀ hτ0.le (by positivity) (by norm_num)).mp h2
  have hrle : r ≤ 5 / 2 * lam c * Φ := by
    have e : 5 / 2 * lam c * Φ = 5 / 4 * (2 * lam c * Φ) := by ring
    rw [e]; linarith only [hτr, hτle]
  -- the phase
  have hDsq : D ^ 2 ≤ C1 ^ 2 * r := by
    have h1 := hs (delta P c) x hδ0 hδ1 hlt
    have h2 : |D| ^ 2 ≤ (C1 * √r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hr0.le] at h2
    exact h2
  have hDA : |D| ≤ π * A := by
    have hMc : c * N + D / (2 * π) = A := hM
    have h1 : D / (2 * π) ≤ A / 2 := by linarith
    have h2 : -(A / 2) ≤ D / (2 * π) := by linarith
    have e : A / 2 * (2 * π) = π * A := by ring
    rw [abs_le]; constructor
    · have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp h2
      linarith only [this, e]
    · have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp h1
      linarith only [this, e]
  set n := c * N with hn
  have hn0 : 0 < n := mul_pos hc0 hN0
  have hnA : A / 2 ≤ n := hNlo
  set w := D / (3 * π) with hw
  have hwA : |w| ≤ A / 3 := by
    rw [hw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * π), div_le_iff₀ (by positivity)]
    have e : A / 3 * (3 * π) = π * A := by ring
    linarith only [hDA, e]
  have hwn : |w / n| ≤ 2 / 3 := by
    rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    linarith only [hwA, hnA]
  have hAn : A = n + 3 / 2 * w := by
    have hMc : c * N + D / (2 * π) = A := hM
    rw [← hMc, hn, hw]; field_simp
  have hcube : sigmaHatOf E P c x ^ 3 = (n + w) ^ 3 / n := sigmaHatOf_cube E P hc0 hlt
  have hdiff : sigmaHatOf E P c x ^ 3 - A ^ 2 = w ^ 2 * (3 / 4 + w / n) := by
    rw [hcube, hAn]
    exact cube_identity hn0.ne'
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
  have hwn' := abs_le.mp hwn
  have hlow : 0 ≤ sigmaHatOf E P c x ^ 3 - A ^ 2 := by
    rw [hdiff]; exact mul_nonneg hw2 (by linarith)
  have hup : sigmaHatOf E P c x ^ 3 - A ^ 2 ≤ 2 * w ^ 2 := by
    rw [hdiff]
    have h3 : 3 / 4 + w / n ≤ 2 := by linarith [hwn'.2]
    nlinarith only [mul_le_mul_of_nonneg_left h3 hw2]
  have hσpos : 0 < sigmaHatOf E P c x := by
    by_contra hcon
    push Not at hcon
    have h1 : sigmaHatOf E P c x ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hcon
    have h2 : 0 < A ^ 2 := by positivity
    linarith only [h1, h2, hlow]
  have hΦσ : Φ ≤ sigmaHatOf E P c x := by
    have : Φ ^ 3 ≤ sigmaHatOf E P c x ^ 3 := by rw [hΦ3]; linarith
    exact (pow_le_pow_iff_left₀ hΦ0.le hσpos.le (by norm_num)).mp this
  refine ⟨by linarith, ?_⟩
  rw [abs_of_nonneg (by linarith)]
  -- (σ̂ - Φ) Φ² ≤ σ̂³ - Φ³ ≤ 2 w²
  have hkey : (sigmaHatOf E P c x - Φ) * Φ ^ 2 ≤ 2 * w ^ 2 := by
    have h1 : sigmaHatOf E P c x ^ 3 - Φ ^ 3 =
        (sigmaHatOf E P c x - Φ) * (sigmaHatOf E P c x ^ 2 + sigmaHatOf E P c x * Φ + Φ ^ 2) := by ring
    have h2 : (sigmaHatOf E P c x - Φ) * Φ ^ 2 ≤
        (sigmaHatOf E P c x - Φ) * (sigmaHatOf E P c x ^ 2 + sigmaHatOf E P c x * Φ + Φ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith only [hΦσ])
      have h3 := mul_nonneg hσpos.le hΦ0.le
      have h4 := sq_nonneg (sigmaHatOf E P c x)
      linarith only [h3, h4]
    rw [hΦ3] at h1
    linarith only [h1, h2, hup]
  have hw2le : w ^ 2 ≤ C1 ^ 2 * (5 / 2 * lam c * Φ) / (9 * π ^ 2) := by
    have h1 : C1 ^ 2 * r ≤ C1 ^ 2 * (5 / 2 * lam c * Φ) :=
      mul_le_mul_of_nonneg_left hrle (by positivity)
    calc w ^ 2 = D ^ 2 / (9 * π ^ 2) := by rw [hw]; field_simp; ring
      _ ≤ C1 ^ 2 * (5 / 2 * lam c * Φ) / (9 * π ^ 2) :=
        div_le_div_of_nonneg_right (hDsq.trans h1) (by positivity)
  have hfin : sigmaHatOf E P c x - Φ ≤ 5 * C1 ^ 2 / (9 * π ^ 2) * (lam c / Φ) := by
    have hΦ2 : 0 < Φ ^ 2 := by positivity
    have : sigmaHatOf E P c x - Φ ≤ 2 * w ^ 2 / Φ ^ 2 := by
      rw [le_div_iff₀ hΦ2]; exact hkey
    refine this.trans ?_
    rw [div_le_iff₀ hΦ2]
    have e : 5 * C1 ^ 2 / (9 * π ^ 2) * (lam c / Φ) * Φ ^ 2 = 5 * C1 ^ 2 / (9 * π ^ 2) * (lam c * Φ) := by
      field_simp
    rw [e]
    have : 2 * w ^ 2 ≤ 2 * (C1 ^ 2 * (5 / 2 * lam c * Φ) / (9 * π ^ 2)) := by linarith
    refine this.trans (le_of_eq ?_)
    field_simp
  -- λ/Φ ≤ K c^{-2/3} a^{-2/3}
  have hlamΦ : lam c / Φ ≤ K * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) := by
    have e1 : lam c = kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) := by
      unfold lam lambdaComb; rw [Real.mul_rpow hk.le hc0.le]
    have e2 : 1 / Φ = A ^ (-(2 / 3) : ℝ) := by
      rw [hΦ]; unfold airySitePhi; rw [← hA, one_div, ← Real.rpow_neg (by linarith)]
    have e3 : A ^ (-(2 / 3) : ℝ) ≤ (3 / 4 * a) ^ (-(2 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hAa (by norm_num)
    have e4 : (3 / 4 * a) ^ (-(2 / 3) : ℝ) = (3 / 4 : ℝ) ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) :=
      Real.mul_rpow (by norm_num) (by linarith)
    rw [div_eq_mul_one_div, e1, e2]
    calc kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) * A ^ (-(2 / 3) : ℝ)
        ≤ kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) * ((3 / 4 : ℝ) ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) :=
          mul_le_mul_of_nonneg_left (e3.trans e4.le) (by positivity)
      _ = K * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) := by rw [hKdef]; ring
  calc sigmaHatOf E P c x - Φ ≤ 5 * C1 ^ 2 / (9 * π ^ 2) * (lam c / Φ) := hfin
    _ ≤ 5 * C1 ^ 2 / (9 * π ^ 2) * (K * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlamΦ (by positivity)
    _ = 5 * C1 ^ 2 / (9 * π ^ 2) * K * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) := by ring

/-- `c^{-2/3} < ε` for `c` large. -/
lemma exists_rpow_neg_two_thirds_lt {ε : ℝ} (hε : 0 < ε) : ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c → c ^ (-(2 / 3) : ℝ) < ε := by
  have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).eventually (gt_mem_nhds hε)
  obtain ⟨c0, hc0⟩ := eventually_atTop.mp this
  exact ⟨c0, hc0⟩

/-- The spacing of the Airy model sites: `(1/6) k^{-1/3} ≤ Φ_{k+1} - Φ_k ≤ 2 k^{-1/3}` for `k ≥ 1`. -/
lemma phi_gap {k : ℝ} (hk : 1 ≤ k) :
    1 / 6 * k ^ (-(1 / 3) : ℝ) ≤ airySitePhi (k + 1) - airySitePhi k ∧
      airySitePhi (k + 1) - airySitePhi k ≤ 2 * k ^ (-(1 / 3) : ℝ) := by
  have hk0 : 0 < k := by linarith
  set u := k ^ (1 / 3 : ℝ) with hu
  set p := (k - 1 / 4) ^ (1 / 3 : ℝ) with hp
  set q := (k + 1 - 1 / 4) ^ (1 / 3 : ℝ) with hq
  have hu0 : 0 < u := Real.rpow_pos_of_pos hk0 _
  have hp0 : 0 < p := Real.rpow_pos_of_pos (by linarith) _
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  have hcube : ∀ y : ℝ, 0 ≤ y → (y ^ (1 / 3 : ℝ)) ^ 3 = y := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have hsq : ∀ y : ℝ, 0 ≤ y → y ^ (2 / 3 : ℝ) = (y ^ (1 / 3 : ℝ)) ^ 2 := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have hu3 : u ^ 3 = k := hcube k hk0.le
  have hp3 : p ^ 3 = k - 1 / 4 := hcube _ (by linarith)
  have hq3 : q ^ 3 = k + 1 - 1 / 4 := hcube _ (by linarith)
  have hpu : p ≤ u := by
    rw [← pow_le_pow_iff_left₀ hp0.le hu0.le (by norm_num : (3 : ℕ) ≠ 0), hp3, hu3]; linarith
  have huq : u ≤ q := by
    rw [← pow_le_pow_iff_left₀ hu0.le hq0.le (by norm_num : (3 : ℕ) ≠ 0), hq3, hu3]; linarith
  have hq2u : q ≤ 2 * u := by
    rw [← pow_le_pow_iff_left₀ hq0.le (by positivity : 0 ≤ 2 * u) (by norm_num : (3 : ℕ) ≠ 0), hq3, mul_pow, hu3]
    linarith
  have hΦ : airySitePhi (k + 1) - airySitePhi k = q ^ 2 - p ^ 2 := by
    unfold airySitePhi
    rw [hsq _ (by linarith), hsq _ (by linarith)]
  have hkey : (q ^ 2 - p ^ 2) * (q ^ 2 + p * q + p ^ 2) = q + p := by
    have : q ^ 3 - p ^ 3 = 1 := by rw [hq3, hp3]; ring
    calc (q ^ 2 - p ^ 2) * (q ^ 2 + p * q + p ^ 2) = (q + p) * (q ^ 3 - p ^ 3) := by ring
      _ = q + p := by rw [this]; ring
  have hΔ0 : 0 ≤ q ^ 2 - p ^ 2 := by nlinarith [hpu, huq]
  have hknu : k ^ (-(1 / 3) : ℝ) = 1 / u := by
    rw [hu, Real.rpow_neg hk0.le, one_div, one_div]
  rw [hΦ, hknu]
  have hD : 0 < q ^ 2 + p * q + p ^ 2 := by positivity
  have hS3 : q ^ 2 + p * q + p ^ 2 ≤ 6 * q * u := by
    nlinarith [mul_le_mul_of_nonneg_left hpu hq0.le, mul_le_mul_of_nonneg_left hq2u hq0.le, hpu, hp0]
  have hS1 : q ^ 2 ≤ q ^ 2 + p * q + p ^ 2 := by nlinarith [mul_pos hp0 hq0, sq_nonneg p]
  constructor
  · have h1 : q ≤ (q ^ 2 - p ^ 2) * (6 * q * u) := by
      calc q ≤ q + p := by linarith
        _ = (q ^ 2 - p ^ 2) * (q ^ 2 + p * q + p ^ 2) := hkey.symm
        _ ≤ (q ^ 2 - p ^ 2) * (6 * q * u) := mul_le_mul_of_nonneg_left hS3 hΔ0
    have h2 : 1 ≤ (q ^ 2 - p ^ 2) * (6 * u) := by
      have : q * 1 ≤ q * ((q ^ 2 - p ^ 2) * (6 * u)) := by nlinarith [h1]
      exact le_of_mul_le_mul_left this hq0
    rw [← div_eq_mul_one_div, show (1 : ℝ) / 6 / u = 1 / (6 * u) by field_simp, div_le_iff₀ (by positivity)]
    linarith
  · have h1 : (q ^ 2 - p ^ 2) * q ^ 2 ≤ 2 * q := by
      calc (q ^ 2 - p ^ 2) * q ^ 2 ≤ (q ^ 2 - p ^ 2) * (q ^ 2 + p * q + p ^ 2) :=
            mul_le_mul_of_nonneg_left hS1 hΔ0
        _ = q + p := hkey
        _ ≤ 2 * q := by linarith
    have h2 : (q ^ 2 - p ^ 2) * q ≤ 2 := by
      have : q * ((q ^ 2 - p ^ 2) * q) ≤ q * 2 := by nlinarith [h1]
      exact le_of_mul_le_mul_left this hq0
    have h3 : (q ^ 2 - p ^ 2) * u ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left huq hΔ0]
    rw [mul_one_div, le_div_iff₀ hu0]
    linarith

/-- **Spacing** (`E1`, `σ̂(χ^sh_{k+1}) - σ̂(χ^sh_k) ≍ k^{-1/3}`): for `c` large and *every* integer `k ≥ 1`
(in particular `1 ≤ k ≤ 4N`).  Class: proved. -/
theorem sigmaHatOf_spacing (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 1 ≤ k →
    (12 : ℝ)⁻¹ * (k : ℝ) ^ (-(1 / 3) : ℝ) ≤
        sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c ((k : ℝ) + 1)) - sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c (k : ℝ)) ∧
      sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c ((k : ℝ) + 1)) - sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c (k : ℝ)) ≤
        12 * (k : ℝ) ^ (-(1 / 3) : ℝ) := by
  obtain ⟨Cs, hCs, c1s, hc1s, hs⟩ := sigmaHatOf_site_error D P
  obtain ⟨c0, hc0⟩ := exists_rpow_neg_two_thirds_lt (show 0 < 1 / (12 * Cs) by positivity)
  refine ⟨max c1s c0, le_trans hc1s (le_max_left _ _), fun c hc k hk => ?_⟩
  have hc1 : c1s ≤ c := (le_max_left _ _).trans hc
  have hcc : c ^ (-(2 / 3) : ℝ) < 1 / (12 * Cs) := hc0 c ((le_max_right _ _).trans hc)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨e1l, e1u⟩ := hs c hc1 (k : ℝ) hkR
  obtain ⟨e2l, e2u⟩ := hs c hc1 ((k : ℝ) + 1) (by linarith)
  rw [abs_of_nonneg e1l] at e1u
  rw [abs_of_nonneg e2l] at e2u
  obtain ⟨g1, g2⟩ := phi_gap hkR
  have hkk : (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ (k : ℝ) ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hkR (by norm_num)
  have hk1 : ((k : ℝ) + 1) ^ (-(2 / 3) : ℝ) ≤ (k : ℝ) ^ (-(2 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hk0 (by linarith) (by norm_num)
  have hkp : 0 < (k : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hk0 _
  have hcp : 0 ≤ c ^ (-(2 / 3) : ℝ) := by
    have : 0 < c := by
      have : (1 : ℝ) ≤ c1s := hc1s
      linarith
    positivity
  have hsmall : Cs * c ^ (-(2 / 3) : ℝ) < 1 / 12 := by
    have := mul_lt_mul_of_pos_left hcc hCs
    calc Cs * c ^ (-(2 / 3) : ℝ) < Cs * (1 / (12 * Cs)) := this
      _ = 1 / 12 := by field_simp
  have b1 : Cs * c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ 1 / 12 * (k : ℝ) ^ (-(1 / 3) : ℝ) := by
    calc Cs * c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ)
        ≤ Cs * c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(1 / 3) : ℝ) :=
          mul_le_mul_of_nonneg_left hkk (by positivity)
      _ ≤ 1 / 12 * (k : ℝ) ^ (-(1 / 3) : ℝ) := mul_le_mul_of_nonneg_right hsmall.le hkp.le
  have b2 : Cs * c ^ (-(2 / 3) : ℝ) * ((k : ℝ) + 1) ^ (-(2 / 3) : ℝ) ≤ 1 / 12 * (k : ℝ) ^ (-(1 / 3) : ℝ) := by
    refine le_trans ?_ b1
    exact mul_le_mul_of_nonneg_left hk1 (by positivity)
  constructor
  · rw [inv_eq_one_div]; linarith only [g1, e1u, e2l, b1]
  · linarith only [g2, e2u, e1l, b2, hkp]

/-- **Site error** (`cts:sh-site-err`, `j = 0`), Virasoro instance of `sigmaHatOf_site_error`. -/
theorem sigmaHat_site_error (P : CutoffParams) : ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → 0 ≤ sigmaHat P c (chiSh P c a) - airySitePhi a ∧
      |sigmaHat P c (chiSh P c a) - airySitePhi a| ≤ C * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) := by
  obtain ⟨C, hC, c1, hc1, h⟩ := sigmaHatOf_site_error virasoroOuterTipDatum P
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_bounds P
  refine ⟨C, hC, max c1 c1q, hc1.trans (le_max_left _ _), fun c hc a ha => ?_⟩
  rw [← sigmaHatOf_virasoro P c (hq c ((le_max_right _ _).trans hc) a ha).1.le]
  exact h c ((le_max_left _ _).trans hc) a ha

/-- **Spacing**, Virasoro instance of `sigmaHatOf_spacing`. -/
theorem sigmaHat_spacing (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 1 ≤ k →
    (12 : ℝ)⁻¹ * (k : ℝ) ^ (-(1 / 3) : ℝ) ≤
        sigmaHat P c (chiSh P c ((k : ℝ) + 1)) - sigmaHat P c (chiSh P c (k : ℝ)) ∧
      sigmaHat P c (chiSh P c ((k : ℝ) + 1)) - sigmaHat P c (chiSh P c (k : ℝ)) ≤
        12 * (k : ℝ) ^ (-(1 / 3) : ℝ) := by
  obtain ⟨c1, hc1, h⟩ := sigmaHatOf_spacing virasoroOuterTipDatum P
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_bounds P
  refine ⟨max c1 c1q, hc1.trans (le_max_left _ _), fun c hc k hk => ?_⟩
  have hcq : c1q ≤ c := (le_max_right _ _).trans hc
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [← sigmaHatOf_virasoro P c (hq c hcq _ hkR).1.le,
    ← sigmaHatOf_virasoro P c (hq c hcq _ (by linarith)).1.le]
  exact h c ((le_max_left _ _).trans hc) k hk

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.sigmaHatOf_site_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHatOf_site_error

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.sigmaHatOf_spacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHatOf_spacing

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.sigmaHat_site_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_site_error

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.sigmaHat_spacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_spacing

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
