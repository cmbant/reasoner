module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma
public import FormalResearch.ModularBootstrap.FiveTerm.VirasoroDatum
public import FormalResearch.ModularBootstrap.FiveTerm.OuterTipDatum

/-!
# FIVE-U package E1, the first site `χ'_1(d)` (Lemma C11 (1), `cts:upper-design` (1))

`τ̂ = tauHat` is continuous on `(ξ_*, ∞)` and `|τ̂ - τ| ≤ C_Ψ/c` (the tip chart `Ψ_δ` is bounded by `C_Ψ`), so on the tip window
`τ̂ ≤ λ/2` while the first-site level is `s_1 = λ(|a_1| + d)/κ_comb ≥ 3λ/4`.  The first crossing `χ'_1 = τ̂^{-1}(s_1)`
(a `sInf`) therefore satisfies `ξ_* < χ'_1` and `τ̂(χ'_1) = s_1` (`chi1_spec`, the two first-site clauses of `E1`).  Only
`|d| ≤ 1/100` is used.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-! ### 1. A generic first crossing -/

/-- First crossing of a level `s` by a function continuous on `[x_m, ∞)` and `< s` on `[ξ_*, x_m]`. -/
lemma first_crossing {f : ℝ → ℝ} {s xm : ℝ} (hxm : xiStar < xm) (hcont : ContinuousOn f (Ici xm))
    (hlow : ∀ x : ℝ, xiStar ≤ x → x ≤ xm → f x < s) (hne : ∃ x : ℝ, xiStar ≤ x ∧ s ≤ f x) :
    xm < sInf {x : ℝ | xiStar ≤ x ∧ s ≤ f x} ∧ f (sInf {x : ℝ | xiStar ≤ x ∧ s ≤ f x}) = s ∧
      ∀ y : ℝ, xiStar ≤ y → y < sInf {x : ℝ | xiStar ≤ x ∧ s ≤ f x} → f y < s := by
  set S : Set ℝ := {x : ℝ | xiStar ≤ x ∧ s ≤ f x} with hS
  have hbdd : BddBelow S := ⟨xiStar, fun x hx => hx.1⟩
  have hne' : S.Nonempty := hne
  have hsub : S ⊆ Ici xm := fun x hx => by
    by_contra h
    have h' : x < xm := not_le.mp h
    exact absurd hx.2 (not_le.mpr (hlow x hx.1 h'.le))
  have hclosed : IsClosed S := by
    have h1 : S = {x : ℝ | xm ≤ x ∧ s ≤ f x} := by
      ext x
      constructor
      · intro hx; exact ⟨hsub hx, hx.2⟩
      · intro hx; exact ⟨by linarith [hx.1], hx.2⟩
    rw [h1]
    have := hcont.preimage_isClosed_of_isClosed (isClosed_Ici (a := xm)) (isClosed_Ici (a := s))
    convert this using 1
    ext x; simp
  have hmem : sInf S ∈ S := hclosed.csInf_mem hne' hbdd
  have hxm0 : xm ≤ sInf S := hsub hmem
  have hge : s ≤ f (sInf S) := hmem.2
  have hgt : xm < sInf S := by
    refine lt_of_le_of_ne hxm0 fun h => ?_
    have := hlow xm hxm.le le_rfl
    rw [← h] at hge
    linarith
  have hbefore : ∀ y : ℝ, xiStar ≤ y → y < sInf S → f y < s := by
    intro y hy hyl
    by_contra hcon
    push Not at hcon
    have : sInf S ≤ y := csInf_le hbdd ⟨hy, hcon⟩
    linarith
  refine ⟨hgt, le_antisymm ?_ hge, hbefore⟩
  by_contra hcon
  push Not at hcon
  have hca : ContinuousAt f (sInf S) := hcont.continuousAt (Ici_mem_nhds hgt)
  have hev : ∀ᶠ y in 𝓝 (sInf S), s < f y := hca.eventually (lt_mem_nhds hcon)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set y : ℝ := sInf S - min (ε / 2) ((sInf S - xm) / 2) with hy
  have hm1 : 0 < min (ε / 2) ((sInf S - xm) / 2) := lt_min (by linarith) (by linarith)
  have hm2 : min (ε / 2) ((sInf S - xm) / 2) ≤ ε / 2 := min_le_left _ _
  have hm3 : min (ε / 2) ((sInf S - xm) / 2) ≤ (sInf S - xm) / 2 := min_le_right _ _
  have hyd : dist y (sInf S) < ε := by
    rw [Real.dist_eq, hy, sub_sub_cancel_left, abs_neg, abs_of_pos hm1]; linarith
  have h1 := hball hyd
  have h2 : f y < s := hbefore y (by rw [hy]; linarith [xiStar_pos]) (by rw [hy]; linarith)
  linarith

/-! ### 2. Bounds on the tip chart -/

/-- `|c₁(δ)| ≤ |g₁| + 1` for `0 < δ < 1`, over any `D : OuterTipDatum` (no sign of `c₁` or `g₁` is used). -/
lemma c1DeltaOf_abs_le (D : OuterTipDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    |D.c1Delta δ| ≤ |D.g1| + 1 := by
  rw [D.c1Delta_eq hδ0 hδ1]
  have : |-D.g1 - δ / 2| ≤ |D.g1| + δ / 2 := by
    calc |-D.g1 - δ / 2| ≤ |-D.g1| + |δ / 2| := abs_sub _ _
      _ = |D.g1| + δ / 2 := by rw [abs_neg, abs_of_pos (show (0 : ℝ) < δ / 2 by linarith)]
  linarith

lemma c1Delta_abs_le : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → |c1Delta δ| ≤ C :=
  ⟨|virasoroOuterTipDatum.g1| + 1, by positivity, fun _ hδ0 hδ1 =>
    c1DeltaOf_abs_le virasoroOuterTipDatum hδ0 hδ1⟩

lemma psiDelta_zero (δ : ℝ) : psiDelta δ 0 = 3 * c1Delta δ / (8 * √2) := by
  unfold psiDelta
  simp

lemma psiDeltaOf_at_zero (D : OuterTipDatum) (δ : ℝ) :
    UpperE0.psiDeltaOf D δ 0 = 3 * D.c1Delta δ / (8 * √2) := by
  unfold UpperE0.psiDeltaOf
  simp

/-- `|δφ_δ(x)/(3π k_tip √τ(x))| ≤ C_Ψ` for all `x > ξ_*` (`Ψ_δ` bounded), over `D : OuterStripDatum`. -/
lemma psiOf_bound (D : OuterStripDatum) : ∃ CΨ : ℝ, 0 < CΨ ∧ ∀ δ x : ℝ, 0 ≤ δ → δ ≤ 1 → xiStar < x →
    |D.dphi δ x / (3 * π * kTip * √(langerTau x))| ≤ CΨ := by
  obtain ⟨C1, hC1, hs⟩ := dphiOf_abs_le_sqrt D
  have hk := kTip_pos
  have hpi := Real.pi_pos
  refine ⟨C1 / (2 * π * kTip), by positivity, fun δ x hδ0 hδ1 hx => ?_⟩
  have hr0 : 0 < x - xiStar := sub_pos.mpr hx
  have hτ := langerTau_pos_of_gt hx
  have hτr := langerTau_ge_lin hx.le
  have hs0 : 0 < √(langerTau x) := Real.sqrt_pos.mpr hτ
  have hr : √(x - xiStar) ≤ 3 / 2 * √(langerTau x) := by
    have h1 : (x - xiStar) ≤ (3 / 2 * √(langerTau x)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hτ.le]; nlinarith
    calc √(x - xiStar) ≤ √((3 / 2 * √(langerTau x)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 3 / 2 * √(langerTau x) := Real.sqrt_sq (by positivity)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * π * kTip * √(langerTau x)),
    div_le_iff₀ (by positivity)]
  have h2 := hs δ x hδ0 hδ1 hx
  have h3 : C1 * √(x - xiStar) ≤ C1 * (3 / 2 * √(langerTau x)) := mul_le_mul_of_nonneg_left hr hC1.le
  have e : C1 / (2 * π * kTip) * (3 * π * kTip * √(langerTau x)) = 3 / 2 * C1 * √(langerTau x) := by
    field_simp
  rw [e]; linarith

lemma tauHatOf_sub_tau_le (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) {CΨ : ℝ}
    (hΨ : ∀ δ x : ℝ, 0 ≤ δ → δ ≤ 1 → xiStar < x → |D.dphi δ x / (3 * π * kTip * √(langerTau x))| ≤ CΨ)
    (hδ0 : 0 ≤ delta P c) (hδ1 : delta P c ≤ 1) {x : ℝ} (hx : xiStar < x) :
    |tauHatOf D P c x - langerTau x| ≤ CΨ / c := by
  rw [tauHatOf_eq D P c hx, add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.mpr hc)]
  have := hΨ (delta P c) x hδ0 hδ1 hx
  calc c⁻¹ * |D.dphi (delta P c) x / (3 * π * kTip * √(langerTau x))| ≤ c⁻¹ * CΨ :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hc.le)
    _ = CΨ / c := by ring

lemma psi_bound : ∃ CΨ : ℝ, 0 < CΨ ∧ ∀ δ x : ℝ, 0 ≤ δ → δ ≤ 1 → xiStar < x →
    |dphi δ x / (3 * π * kTip * √(langerTau x))| ≤ CΨ :=
  psiOf_bound virasoroOuterStripDatum

lemma tauHat_sub_tau_le (P : CutoffParams) {c : ℝ} (hc : 0 < c) {CΨ : ℝ}
    (hΨ : ∀ δ x : ℝ, 0 ≤ δ → δ ≤ 1 → xiStar < x → |dphi δ x / (3 * π * kTip * √(langerTau x))| ≤ CΨ)
    (hδ0 : 0 ≤ delta P c) (hδ1 : delta P c ≤ 1) {x : ℝ} (hx : xiStar < x) :
    |tauHat P c x - langerTau x| ≤ CΨ / c := by
  rw [← tauHatOf_virasoro P c hx.le]
  exact tauHatOf_sub_tau_le virasoroOuterTipDatum P hc hΨ hδ0 hδ1 hx

lemma continuousOn_tauHatOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) :
    ContinuousOn (tauHatOf D P c) (Ioi xiStar) := by
  have h1 : ContinuousOn langerTau (Ioi xiStar) :=
    (contDiffOn_langerTau 0).continuousOn.mono (fun y hy => lt_trans xiStar_pos hy)
  have h2 : ContinuousOn (D.dphi (delta P c)) (Ioi xiStar) :=
    (continuousOn_dphiOf D.toOuterStripDatum _).mono Ioi_subset_Ici_self
  have h3 : ContinuousOn (fun x => √(langerTau x)) (Ioi xiStar) := h1.sqrt
  have hk := kTip_pos
  have heq : EqOn (tauHatOf D P c) (fun x => langerTau x + c⁻¹ * (D.dphi (delta P c) x /
      (3 * π * kTip * √(langerTau x)))) (Ioi xiStar) := fun x hx => tauHatOf_eq D P c hx
  refine ContinuousOn.congr ?_ heq
  refine h1.add (continuousOn_const.mul (h2.div (continuousOn_const.mul h3) fun x hx => ?_))
  have := Real.sqrt_pos.mpr (langerTau_pos_of_gt hx)
  have := Real.pi_pos
  positivity

lemma continuousOn_tauHat (P : CutoffParams) (c : ℝ) : ContinuousOn (tauHat P c) (Ioi xiStar) :=
  (continuousOn_tauHatOf virasoroOuterTipDatum P c).congr fun _ hx =>
    (tauHatOf_virasoro P c (le_of_lt hx)).symm

/-- `c λ` is large for large `c`: `(c λ)³ = c/k_tip²`. -/
lemma lam_mul_large (M : ℝ) : ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → M ≤ c * lam c := by
  have hk := kTip_pos
  refine ⟨max 1 (|M| ^ 3 * kTip ^ 2), le_max_left _ _, fun c hc => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hcube : (c * lam c) ^ 3 = c / kTip ^ 2 := by
    rw [mul_pow, show lam c = lambdaComb c from rfl, lambdaComb_cube hc0]
    field_simp
  have h1 : |M| ^ 3 ≤ (c * lam c) ^ 3 := by
    rw [hcube, le_div_iff₀ (by positivity)]
    exact (le_max_right _ _).trans hc
  have h2 : |M| ≤ c * lam c := (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).mp h1
  exact (le_abs_self M).trans h2

lemma langerTau_le_lin {x : ℝ} (hx : xiStar ≤ x) (hr : x - xiStar ≤ 1) :
    langerTau x ≤ (1 + c1K0) * (x - xiStar) := by
  have hk := kTip_pos
  have hC := c1K0_pos
  rcases hx.eq_or_lt with rfl | hx
  · rw [langerTau_xiStar]; simp
  have hr0 : 0 < x - xiStar := sub_pos.mpr hx
  set r := x - xiStar with hrdef
  have hτ0 := langerTau_pos_of_gt hx
  have hτ3 := langerTau_cube hx
  have hb := (cumulN_bounds (r := r) hr0.le).2
  rw [hrdef, add_sub_cancel, rpow_three_halves' (by linarith)] at hb
  have hs0 := Real.sqrt_nonneg r
  have hss : √r * √r = r := Real.mul_self_sqrt hr0.le
  have h1 : cumulN x / kTip ≤ r * √r * (1 + c1K0) := by
    rw [div_le_iff₀ hk]
    have : (1 + c1K0 * r) ≤ 1 + c1K0 := by nlinarith
    calc cumulN x ≤ kTip * (r * √r) * (1 + c1K0 * r) := hb
      _ ≤ kTip * (r * √r) * (1 + c1K0) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = r * √r * (1 + c1K0) * kTip := by ring
  have h2 : langerTau x ^ 3 ≤ ((1 + c1K0) * r) ^ 3 := by
    rw [hτ3]
    have h3 : (cumulN x / kTip) ^ 2 ≤ (r * √r * (1 + c1K0)) ^ 2 :=
      pow_le_pow_left₀ (by have := cumulN_pos hx; positivity) h1 2
    refine h3.trans ?_
    have e : (r * √r * (1 + c1K0)) ^ 2 = (1 + c1K0) ^ 2 * r ^ 3 := by
      have : (√r) ^ 2 = r := Real.sq_sqrt hr0.le
      calc (r * √r * (1 + c1K0)) ^ 2 = r ^ 2 * (√r) ^ 2 * (1 + c1K0) ^ 2 := by ring
        _ = (1 + c1K0) ^ 2 * r ^ 3 := by rw [this]; ring
    rw [e, mul_pow]
    have : (1 + c1K0) ^ 2 ≤ (1 + c1K0) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  exact (pow_le_pow_iff_left₀ hτ0.le (by positivity) (by norm_num)).mp h2

/-- **First crossing of `τ̂`**: for `c` large and every level `s ∈ [3λ/4, 1/2]`, `x_0 = τ̂^{-1}(s) = tauHatInv s`
satisfies `ξ_* + λ/(4(1 + C_1)) < x_0 ≤ ξ_* + 1` and `τ̂(x_0) = s` (`C_1 = c1K0`).  Class: proved. -/
theorem tauHatInvOf_spec (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ s : ℝ,
    3 / 4 * lam c ≤ s → s ≤ 1 / 2 →
    xiStar + lam c / (4 * (1 + c1K0)) < tauHatInvOf D P c s ∧ tauHatInvOf D P c s ≤ xiStar + 1 ∧
      tauHatOf D P c (tauHatInvOf D P c s) = s := by
  obtain ⟨CΨ, hCΨ, hΨ⟩ := psiOf_bound D.toOuterStripDatum
  obtain ⟨Cc, hCc, hc1D⟩ : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → |D.c1Delta δ| ≤ C :=
    ⟨|D.g1| + 1, by positivity, fun _ hδ0 hδ1 => c1DeltaOf_abs_le D hδ0 hδ1⟩
  have hk := kTip_pos
  have hC := c1K0_pos
  obtain ⟨c0, hc0', hc0⟩ := lam_mul_large (4 * (max CΨ Cc))
  refine ⟨max (max (max c0 ((16 * P.Kδ) ^ 2 + 1)) (kTip⁻¹ + 1)) (10 / 3 * CΨ + 1), ?_, fun c hc s hs34 hs12 => ?_⟩
  · exact le_trans hc0' ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hcc0 : c0 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hckt : kTip⁻¹ + 1 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcΨ : 10 / 3 * CΨ + 1 ≤ c := (le_max_right _ _).trans hc
  have hKd := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0p : 0 < c := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hcK
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hlam1 : lam c ≤ 1 := by
    have : 1 ≤ kTip * c := by
      have : 1 ≤ kTip * (kTip⁻¹ + 1) := by
        have : kTip * (kTip⁻¹ + 1) = 1 + kTip := by field_simp
        linarith
      calc 1 ≤ kTip * (kTip⁻¹ + 1) := this
        _ ≤ kTip * c := mul_le_mul_of_nonneg_left hckt hk.le
    unfold lam lambdaComb
    exact Real.rpow_le_one_of_one_le_of_nonpos this (by norm_num)
  have hcl : 4 * max CΨ Cc ≤ c * lam c := hc0 c hcc0
  have hΨc : CΨ / c ≤ lam c / 4 := by
    rw [div_le_iff₀ hc0p]
    have : CΨ ≤ max CΨ Cc := le_max_left _ _
    nlinarith
  have hCc' : Cc / c ≤ lam c / 4 := by
    rw [div_le_iff₀ hc0p]
    have : Cc ≤ max CΨ Cc := le_max_right _ _
    nlinarith
  have hΨ3 : CΨ / c ≤ 3 / 10 := by
    rw [div_le_iff₀ hc0p]; nlinarith
  set xm := xiStar + lam c / (4 * (1 + c1K0)) with hxm
  have hxm0 : xiStar < xm := by
    have : 0 < lam c / (4 * (1 + c1K0)) := by positivity
    rw [hxm]; linarith
  have hlow : ∀ x : ℝ, xiStar ≤ x → x ≤ xm → tauHatOf D P c x < s := by
    intro x hx hxx
    rcases hx.eq_or_lt with rfl | hx
    · unfold tauHatOf
      rw [langerTau_xiStar, psiDeltaOf_at_zero, zero_add]
      have h1 := hc1D (delta P c) hδ0 (by linarith)
      have h8 : (3 : ℝ) ≤ 8 * √2 := by
        have := Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2); linarith
      have h2 : 3 * D.c1Delta (delta P c) / (8 * √2) ≤ Cc := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left h8 hCc.le
        have := le_abs_self (D.c1Delta (delta P c))
        nlinarith
      calc c⁻¹ * (3 * D.c1Delta (delta P c) / (8 * √2)) ≤ c⁻¹ * Cc :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc0p.le)
        _ = Cc / c := by ring
        _ ≤ lam c / 4 := hCc'
        _ < s := by linarith
    · have hr0 : 0 < x - xiStar := sub_pos.mpr hx
      have hrxm : x - xiStar ≤ lam c / (4 * (1 + c1K0)) := by rw [hxm] at hxx; linarith
      have hr1 : x - xiStar ≤ 1 := by
        refine hrxm.trans ?_
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hτ := langerTau_le_lin hx.le hr1
      have hτ' : langerTau x ≤ lam c / 4 := by
        calc langerTau x ≤ (1 + c1K0) * (x - xiStar) := hτ
          _ ≤ (1 + c1K0) * (lam c / (4 * (1 + c1K0))) := mul_le_mul_of_nonneg_left hrxm (by positivity)
          _ = lam c / 4 := by field_simp
      have hd' := tauHatOf_sub_tau_le D P hc0p hΨ hδ0.le (by linarith) hx
      have := (abs_le.mp hd').2
      linarith
  have hcont : ContinuousOn (tauHatOf D P c) (Ici xm) :=
    (continuousOn_tauHatOf D P c).mono (fun y hy => lt_of_lt_of_le hxm0 hy)
  have hone : s ≤ tauHatOf D P c (xiStar + 1) := by
    have hx : xiStar < xiStar + 1 := by linarith
    have hd' := tauHatOf_sub_tau_le D P hc0p hΨ hδ0.le (by linarith) hx
    have h1 := (abs_le.mp hd').1
    have h2 := langerTau_ge_lin hx.le
    have e : xiStar + 1 - xiStar = 1 := by ring
    rw [e] at h2
    linarith
  have hne : ∃ x : ℝ, xiStar ≤ x ∧ s ≤ tauHatOf D P c x := ⟨xiStar + 1, by linarith [xiStar_pos], hone⟩
  obtain ⟨h1, h2, -⟩ := first_crossing hxm0 hcont hlow hne
  have hchi : tauHatInvOf D P c s = sInf {x : ℝ | xiStar ≤ x ∧ s ≤ tauHatOf D P c x} := rfl
  rw [hchi]
  refine ⟨h1, ?_, h2⟩
  exact csInf_le ⟨xiStar, fun x hx => hx.1⟩ ⟨by linarith [xiStar_pos], hone⟩

/-- **First site** (`E1`: `ξ_* < χ'_1`, `τ̂(χ'_1) = λ(|a_1| + d)/κ_comb`), for `|d| ≤ 1/100` and `c` large. -/
theorem chi1Of_spec (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
    xiStar < chi1Of D P c d ∧ tauHatOf D P c (chi1Of D P c d) = lam c * (|airyZero 1| + d) / kappaComb := by
  obtain ⟨c1, hc1, h⟩ := tauHatInvOf_spec D P
  have hk := kTip_pos
  refine ⟨max c1 (3 / kTip + 1), le_trans hc1 (le_max_left _ _), fun c hc d hd => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hc3 : 3 / kTip + 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by
    have : 0 < 3 / kTip := by positivity
    linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hlam1 : lam c ≤ 1 / 2 := by
    have h3 : 3 ≤ kTip * c := by
      have : 3 / kTip ≤ c := by linarith
      rw [div_le_iff₀ hk] at this; linarith
    have h4 : lam c ^ 3 ≤ (1 / 2) ^ 3 := by
      rw [show lam c = lambdaComb c from rfl, lambdaComb_cube hc0]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact (pow_le_pow_iff_left₀ hlam0.le (by norm_num) (by norm_num)).mp h4
  obtain ⟨ha1, ha2⟩ := airyZero_one
  obtain ⟨hκ1, hκ2⟩ := kappaComb_bounds
  have habs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
  have hd2 := abs_le.mp hd
  have hlev1 : 3 / 4 ≤ (|airyZero 1| + d) / kappaComb := by
    rw [le_div_iff₀ kappaComb_pos, habs]
    nlinarith
  have hlev2 : (|airyZero 1| + d) / kappaComb ≤ 1 := by
    rw [div_le_iff₀ kappaComb_pos, habs]
    nlinarith
  have hs1 : 3 / 4 * lam c ≤ lam c * (|airyZero 1| + d) / kappaComb := by
    rw [mul_div_assoc]; nlinarith
  have hs2 : lam c * (|airyZero 1| + d) / kappaComb ≤ 1 / 2 := by
    rw [mul_div_assoc]; nlinarith
  obtain ⟨h1, -, h3⟩ := h c hcc1 _ hs1 hs2
  refine ⟨?_, h3⟩
  have hpos : 0 < lam c / (4 * (1 + c1K0)) := by have := c1K0_pos; positivity
  have : tauHatInvOf D P c (lam c * (|airyZero 1| + d) / kappaComb) = chi1Of D P c d := rfl
  rw [← this]; linarith

/-- **First crossing of `τ̂`**, Virasoro instance of `tauHatInvOf_spec`. -/
theorem tauHatInv_spec (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ s : ℝ,
    3 / 4 * lam c ≤ s → s ≤ 1 / 2 →
    xiStar + lam c / (4 * (1 + c1K0)) < tauHatInv P c s ∧ tauHatInv P c s ≤ xiStar + 1 ∧
      tauHat P c (tauHatInv P c s) = s := by
  obtain ⟨c1, hc1, h⟩ := tauHatInvOf_spec virasoroOuterTipDatum P
  refine ⟨c1, hc1, fun c hc s h1 h2 => ?_⟩
  obtain ⟨a, b, e⟩ := h c hc s h1 h2
  rw [tauHatInvOf_virasoro] at a b e
  have hpos : 0 < lam c / (4 * (1 + c1K0)) := by
    have hC := c1K0_pos
    have hk := kTip_pos
    have hc0 : 0 < c := by linarith
    have hl : 0 < lam c := by unfold lam lambdaComb; positivity
    exact div_pos hl (by positivity)
  refine ⟨a, b, ?_⟩
  rw [← tauHatOf_virasoro P c (by linarith [xiStar_pos])]
  exact e

/-- **First site**, Virasoro instance of `chi1Of_spec`. -/
theorem chi1_spec (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
    xiStar < chi1 P c d ∧ tauHat P c (chi1 P c d) = lam c * (|airyZero 1| + d) / kappaComb := by
  obtain ⟨c1, hc1, h⟩ := chi1Of_spec virasoroOuterTipDatum P
  refine ⟨c1, hc1, fun c hc d hd => ?_⟩
  obtain ⟨a, e⟩ := h c hc d hd
  rw [chi1Of_virasoro] at a e
  exact ⟨a, by rwa [← tauHatOf_virasoro P c a.le]⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.chi1Of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chi1Of_spec

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tauHatInvOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHatInvOf_spec

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.chi1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chi1_spec

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tauHatInv_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHatInv_spec

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
