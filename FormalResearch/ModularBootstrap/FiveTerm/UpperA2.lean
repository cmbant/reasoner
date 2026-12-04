module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA2Taylor
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tau
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandConst
public import FormalResearch.ModularBootstrap.FiveTerm.VirasoroDatum

/-!
# FIVE-U assembly package A2: the field `c11_first_site` of `UpperMainInputs`

Source: `CFT/modular_bootstrap/paper/constant_term_slit_strip.tex`, Lemma C11 (1) (the site relation `τ̂(χ'_1) = λ(|a_1| + d)/κ_comb`)
and Lemma C10 (3) (the quadratic `Ψ_δ` expansion), giving `eq:gp-first-site`.

`c11_first_site_vir` is the field `UpperMainInputs.c11_first_site` for the concrete first site `chi1 P` (`UpperDesign`), with
`K_δ = P.Kδ`, `g_1 = g1Vir`, `γ_0 = gamma0`.  Proof: `chi1_spec` gives `ξ_* < χ'_1` and `τ̂(χ'_1) = λ(|a_1|+d)/κ_comb`, i.e.
`τ_1 + c⁻¹ Ψ_δ(τ_1) = (|a_1|+d)/β c^{-2/3}` with `τ_1 = τ(χ'_1) = tauPhase χ'_1`; `τ_1 = O(c^{-2/3})` since `Ψ_δ` is bounded; the
quadratic Taylor expansion `Ψ_δ(τ) = Ψ_δ(0) + γ_0 τ + O(τ² + δ τ)` (`psi_package`, from `E0`), `Ψ_δ(0) = 3 c_1(δ)/(8√2)`
and `c_1(δ) = -g_1 - δ/2` (`slope0_fDelta`) then give the stated expansion, the remainders being `O(c^{-2})` for `|d| ≤ D c^{-4/3} log c`.
The constant `C_τ` does not depend on `D` (only the threshold does) and holds for every `P : CutoffParams`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA2
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special UpperE1

/-- `c_1(δ) = -g_1 - δ/2` for `0 < δ < 1` (Virasoro). -/
lemma c1Delta_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : c1Delta δ = -g1Vir - δ / 2 := by
  have hG : OuterDatum Wslit Kedge g1Vir Gout := g1Out_eq_g1Vir ▸ gout_outerDatum_g1Out
  unfold c1Delta
  rw [slope0_fDelta hG hδ0 hδ1]
  simp

/-- `Ψ_δ(0) = 3 (-g_1 - δ/2)/(8√2)`. -/
lemma psiDelta_zero_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    psiDelta δ 0 = 3 * (-g1Vir - δ / 2) / (8 * √2) := by
  rw [UpperE1.psiDelta_zero, c1Delta_eq hδ0 hδ1]

/-- The first-site level: `λ (|a_1| + d)/κ_comb = (|a_1| + d)/β c^{-2/3}`. -/
lemma site_level {c : ℝ} (hc : 0 < c) (d : ℝ) :
    lam c * (|airyZero 1| + d) / kappaComb = (|airyZero 1| + d) / betaTip * c ^ (-(2 / 3) : ℝ) := by
  have hk : 0 < kTip := by unfold kTip; have := Real.pi_pos; positivity
  have hκ := kappaComb_pos
  have hc23 : 0 < c ^ (2 / 3 : ℝ) := by positivity
  have hkp : 0 < kTip ^ (2 / 3 : ℝ) := by positivity
  have hl : lam c = kTip ^ (-(2 / 3) : ℝ) / c ^ (2 / 3 : ℝ) := by
    rw [eq_div_iff hc23.ne', mul_comm, lam_mul hc]
  rw [hl, betaTip_eq_kappa_mul, Real.rpow_neg hc.le, Real.rpow_neg hk.le]
  field_simp

/-- The powers of `c` used below, in terms of `u = c^{-2/3}` and `v = c⁻¹`. -/
lemma rpow_facts {c : ℝ} (hc : 1 ≤ c) :
    c ^ (-1 : ℝ) = c⁻¹ ∧ c ^ (-(5 / 3) : ℝ) = c⁻¹ * c ^ (-(2 / 3) : ℝ) ∧
    c ^ (-(4 / 3) : ℝ) = (c ^ (-(2 / 3) : ℝ)) ^ 2 ∧ c ^ (-2 : ℝ) = c⁻¹ ^ 2 ∧
    c ^ (-(4 / 3) : ℝ) * Real.log c ≤ 3 * c⁻¹ ∧ c⁻¹ * Real.log c ≤ 3 * c ^ (-(2 / 3) : ℝ) ∧
    c⁻¹ ≤ c ^ (-(2 / 3) : ℝ) ∧ c ^ (-(2 / 3) : ℝ) ≤ 1 ∧ (c ^ (-(2 / 3) : ℝ)) ^ 2 ≤ c⁻¹ := by
  have hc0 : 0 < c := by linarith
  have hv : c ^ (-1 : ℝ) = c⁻¹ := Real.rpow_neg_one c
  have hlog : Real.log c ≤ 3 * c ^ (1 / 3 : ℝ) := by
    have := Real.log_le_rpow_div hc0.le (show (0 : ℝ) < 1 / 3 by norm_num)
    calc Real.log c ≤ c ^ (1 / 3 : ℝ) / (1 / 3) := this
      _ = 3 * c ^ (1 / 3 : ℝ) := by ring
  have hlog0 : 0 ≤ Real.log c := Real.log_nonneg hc
  have e5 : c ^ (-(5 / 3) : ℝ) = c⁻¹ * c ^ (-(2 / 3) : ℝ) := by
    rw [← hv, ← Real.rpow_add hc0]; norm_num
  have e4 : c ^ (-(4 / 3) : ℝ) = (c ^ (-(2 / 3) : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have e2 : c ^ (-2 : ℝ) = c⁻¹ ^ 2 := by
    rw [← hv, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have h1 : c ^ (-(4 / 3) : ℝ) * Real.log c ≤ 3 * c⁻¹ := by
    calc c ^ (-(4 / 3) : ℝ) * Real.log c ≤ c ^ (-(4 / 3) : ℝ) * (3 * c ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 3 * (c ^ (-(4 / 3) : ℝ) * c ^ (1 / 3 : ℝ)) := by ring
      _ = 3 * c⁻¹ := by rw [← Real.rpow_add hc0, ← hv]; norm_num
  have h2 : c⁻¹ * Real.log c ≤ 3 * c ^ (-(2 / 3) : ℝ) := by
    calc c⁻¹ * Real.log c ≤ c⁻¹ * (3 * c ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 3 * (c ^ (-1 : ℝ) * c ^ (1 / 3 : ℝ)) := by rw [hv]; ring
      _ = 3 * c ^ (-(2 / 3) : ℝ) := by rw [← Real.rpow_add hc0]; norm_num
  have h3 : c⁻¹ ≤ c ^ (-(2 / 3) : ℝ) := by
    rw [← hv]; exact Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
  have h4 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc (by norm_num)
  have h5 : (c ^ (-(2 / 3) : ℝ)) ^ 2 ≤ c⁻¹ := by
    rw [← e4, ← hv]; exact Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
  exact ⟨hv, e5, e4, e2, h1, h2, h3, h4, h5⟩

/-- `Ψ_δ^{(D)}(0) = 3 (-D.g1 - δ/2)/(8√2)` for any `D : OuterTipDatum`. -/
lemma psiDeltaOf_zero_eq (D : OuterTipDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    UpperE0.psiDeltaOf D δ 0 = 3 * (-D.g1 - δ / 2) / (8 * √2) := by
  rw [UpperE1.psiDeltaOf_at_zero, D.c1Delta_eq hδ0 hδ1]

/-- **The field `c11_first_site` of `UpperMainInputs` over any `D : OuterTipDatum`**
(Lemma C11 (1), `cts:upper-design`; Lemma C10 (3), `eq:gp-first-site`, `ctu:upper-transfer`).
For every `P`, every large enough `C_τ` (independent of `D_`) and every `D_ > 0` there is a threshold `c_min`
such that for `c ≥ c_min` and `|d| ≤ D_ c^{-4/3} log c`: `ξ_* < chi1Of D P c d` and
`|τ(χ'_1) - ((|a_1|+d)/β c^{-2/3} - 3(-D.g1 - (K_δ c⁻¹ log c)/2)/(8√2) c⁻¹ - |a_1| D.gamma0/β c^{-5/3})| ≤ C_τ c^{-2}`.
Class: proved (inputs: `UpperE0.e0Of D`, `UpperE1.chi1Of_spec D`). -/
theorem c11_first_siteOf (D : OuterTipDatum) (P : CutoffParams) :
    ∃ Cτ0 : ℝ, 0 ≤ Cτ0 ∧ ∀ Cτ : ℝ, Cτ0 ≤ Cτ → ∀ D_ : ℝ, 0 < D_ → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c →
      ∀ d : ℝ, |d| ≤ D_ * c ^ (-(4 / 3) : ℝ) * Real.log c →
        xiStar < chi1Of D P c d ∧
        |tauPhase (chi1Of D P c d) - ((|airyZero 1| + d) / betaTip * c ^ (-(2 / 3) : ℝ) -
            3 * (-D.g1 - (P.Kδ * c ^ (-1 : ℝ) * Real.log c) / 2) / (8 * √2) * c ^ (-1 : ℝ) -
            |airyZero 1| / betaTip * D.gamma0 * c ^ (-(5 / 3) : ℝ))| ≤ Cτ * c ^ (-2 : ℝ) := by
  obtain ⟨T, M, hT, hM, hpk⟩ := psi_packageOf D (UpperE0.e0Of D)
  obtain ⟨c1, hc1, hchi⟩ := chi1Of_spec D P
  have hβ := betaTip_pos
  have hK := P.Kδ_pos
  set A : ℝ := |airyZero 1| with hA
  have hA0 : 0 ≤ A := abs_nonneg _
  set Bt : ℝ := (A + 1) / betaTip + M with hBt
  have hBt0 : 0 < Bt := by positivity
  refine ⟨M * Bt ^ 2 + 3 * P.Kδ * M * Bt + |D.gamma0| / betaTip + |D.gamma0| * M, by positivity,
    fun Cτ hCτ D_ hD => ?_⟩
  have hεpos : 0 < min (1 / (300 * D_)) (T / Bt) := lt_min (by positivity) (by positivity)
  have hev : ∀ᶠ c : ℝ in atTop, c ^ (-(2 / 3) : ℝ) < min (1 / (300 * D_)) (T / Bt) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).eventually (gt_mem_nhds hεpos)
  have hev2 := hev.and (eventually_ge_atTop (max (max c1 ((16 * P.Kδ) ^ 2 + 1)) 2))
  obtain ⟨cmin, hcmin⟩ := eventually_atTop.mp hev2
  refine ⟨cmin, fun c hc d hd => ?_⟩
  obtain ⟨hu, hcge⟩ := hcmin c hc
  have hc1c : c1 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hcge)
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hcge)
  have hc2 : 2 ≤ c := (le_max_right _ _).trans hcge
  have hc1' : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨hv1, h5, h4, h2, hlg4, hlg1, hvu, hu1, huu⟩ := rpow_facts hc1'.le
  set u : ℝ := c ^ (-(2 / 3) : ℝ) with hudef
  set v : ℝ := c⁻¹ with hvdef
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have huD : u ≤ 1 / (300 * D_) := (hu.le.trans (min_le_left _ _))
  have huT : u ≤ T / Bt := (hu.le.trans (min_le_right _ _))
  have hDu : 300 * D_ * u ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at huD; linarith
  have hd3 : |d| ≤ 3 * D_ * v := by
    calc |d| ≤ D_ * c ^ (-(4 / 3) : ℝ) * Real.log c := hd
      _ = D_ * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by ring
      _ ≤ D_ * (3 * v) := mul_le_mul_of_nonneg_left hlg4 hD.le
      _ = 3 * D_ * v := by ring
  have hdu : |d| * u ≤ v / 100 := by
    calc |d| * u ≤ 3 * D_ * v * u := mul_le_mul_of_nonneg_right hd3 hu0.le
      _ = v * (3 * D_ * u) := by ring
      _ ≤ v * (1 / 100) := by
        apply mul_le_mul_of_nonneg_left _ hv0.le
        nlinarith only [hDu]
      _ = v / 100 := by ring
  have hd100 : |d| ≤ 1 / 100 := by
    have h1 : |d| ≤ 3 * D_ * v := hd3
    have h2 : 3 * D_ * v ≤ 3 * D_ * u := mul_le_mul_of_nonneg_left hvu (by positivity)
    nlinarith only [h1, h2, hDu]
  obtain ⟨hx, hts⟩ := hchi c hc1c d hd100
  refine ⟨hx, ?_⟩
  set δ : ℝ := delta P c with hδdef
  have hδ0 : 0 < δ := delta_pos P hc1'
  have hδ4 : δ < 1 / 4 := delta_lt_quarter P hcK
  have hδu : δ ≤ 3 * P.Kδ * u := by
    have : δ = P.Kδ * (v * Real.log c) := by rw [hδdef]; unfold delta; rw [hv1]; ring
    rw [this]
    calc P.Kδ * (v * Real.log c) ≤ P.Kδ * (3 * u) := mul_le_mul_of_nonneg_left hlg1 hK.le
      _ = 3 * P.Kδ * u := by ring
  set τ1 : ℝ := langerTau (chi1Of D P c d) with hτ1
  have hτ1pos : 0 < τ1 := langerTau_pos_of_gt hx
  have hbr : tauPhase (chi1Of D P c d) = τ1 := (langerTau_eq_tauPhase hx.le).symm
  obtain ⟨hψb, hψT⟩ := hpk δ hδ0 hδ4
  set ε : ℝ := UpperE0.psiDeltaOf D δ τ1 with hε
  have hεb : |ε| ≤ M := hψb τ1 hτ1pos
  have heq : τ1 + v * ε = (A + d) / betaTip * u := by
    have h1 := hts
    unfold tauHatOf at h1
    rw [site_level hc0] at h1
    exact h1
  have hA'le : (A + d) / betaTip ≤ (A + 1) / betaTip := by
    apply div_le_div_of_nonneg_right _ hβ.le
    have := (abs_le.mp hd100).2; linarith
  have hτ1up : τ1 ≤ Bt * u := by
    have h1 : v * ε ≥ -(v * M) := by
      have := (abs_le.mp hεb).1
      nlinarith only [this, hv0]
    have h2 : (A + d) / betaTip * u ≤ (A + 1) / betaTip * u := mul_le_mul_of_nonneg_right hA'le hu0.le
    have h3 : v * M ≤ u * M := mul_le_mul_of_nonneg_right hvu hM
    rw [hBt]
    nlinarith only [heq, h1, h2, h3]
  have hτ1T : |τ1| ≤ T := by
    rw [abs_of_pos hτ1pos]
    calc τ1 ≤ Bt * u := hτ1up
      _ ≤ Bt * (T / Bt) := mul_le_mul_of_nonneg_left huT hBt0.le
      _ = T := by field_simp
  have hTay := hψT τ1 hτ1T
  rw [abs_of_pos hτ1pos] at hTay
  have hΨ0 : UpperE0.psiDeltaOf D δ 0 = 3 * (-D.g1 - δ / 2) / (8 * √2) :=
    psiDeltaOf_zero_eq D hδ0 (by linarith)
  set R : ℝ := ε - UpperE0.psiDeltaOf D δ 0 - D.gamma0 * τ1 with hR
  have hRb : |R| ≤ M * τ1 ^ 2 + M * δ * τ1 := hTay
  have hδ' : P.Kδ * c ^ (-1 : ℝ) * Real.log c = δ := rfl
  rw [hδ', hbr, hv1, h5, h2]
  have hRdef : R = ε - UpperE0.psiDeltaOf D δ 0 - D.gamma0 * τ1 := rfl
  have key : τ1 - ((A + d) / betaTip * u - 3 * (-D.g1 - δ / 2) / (8 * √2) * v -
      A / betaTip * D.gamma0 * (v * u)) = -(v * R) - v * D.gamma0 * (d / betaTip * u - v * ε) := by
    rw [← hΨ0, hRdef]
    linear_combination (1 - v * D.gamma0) * heq
  rw [key]
  have hτ1sq : τ1 ^ 2 ≤ Bt ^ 2 * v := by
    calc τ1 ^ 2 ≤ (Bt * u) ^ 2 := pow_le_pow_left₀ hτ1pos.le hτ1up 2
      _ = Bt ^ 2 * u ^ 2 := by ring
      _ ≤ Bt ^ 2 * v := mul_le_mul_of_nonneg_left huu (by positivity)
  have hδτ : δ * τ1 ≤ 3 * P.Kδ * Bt * v := by
    calc δ * τ1 ≤ (3 * P.Kδ * u) * (Bt * u) := mul_le_mul hδu hτ1up hτ1pos.le (by positivity)
      _ = 3 * P.Kδ * Bt * u ^ 2 := by ring
      _ ≤ 3 * P.Kδ * Bt * v := mul_le_mul_of_nonneg_left huu (by positivity)
  have hRv : |R| ≤ (M * Bt ^ 2 + 3 * P.Kδ * M * Bt) * v := by
    calc |R| ≤ M * τ1 ^ 2 + M * δ * τ1 := hRb
      _ = M * τ1 ^ 2 + M * (δ * τ1) := by ring
      _ ≤ M * (Bt ^ 2 * v) + M * (3 * P.Kδ * Bt * v) := by gcongr
      _ = (M * Bt ^ 2 + 3 * P.Kδ * M * Bt) * v := by ring
  have hw : |d / betaTip * u - v * ε| ≤ v * (1 / betaTip + M) := by
    have h1 : |d / betaTip * u| ≤ v / betaTip := by
      rw [abs_mul, abs_div, abs_of_pos hβ, abs_of_pos hu0, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hβ]
      linarith only [hdu, hv0]
    have h2 : |v * ε| ≤ v * M := by
      rw [abs_mul, abs_of_pos hv0]; exact mul_le_mul_of_nonneg_left hεb hv0.le
    calc |d / betaTip * u - v * ε| ≤ |d / betaTip * u| + |v * ε| := abs_sub _ _
      _ ≤ v / betaTip + v * M := add_le_add h1 h2
      _ = v * (1 / betaTip + M) := by ring
  have hv2 : 0 ≤ v ^ 2 := by positivity
  calc |-(v * R) - v * D.gamma0 * (d / betaTip * u - v * ε)|
      ≤ |-(v * R)| + |v * D.gamma0 * (d / betaTip * u - v * ε)| := abs_sub _ _
    _ = v * |R| + v * |D.gamma0| * |d / betaTip * u - v * ε| := by
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hv0]
    _ ≤ v * ((M * Bt ^ 2 + 3 * P.Kδ * M * Bt) * v) + v * |D.gamma0| * (v * (1 / betaTip + M)) := by
        gcongr
    _ = (M * Bt ^ 2 + 3 * P.Kδ * M * Bt + |D.gamma0| / betaTip + |D.gamma0| * M) * v ^ 2 := by
        field_simp
        ring
    _ ≤ Cτ * v ^ 2 := mul_le_mul_of_nonneg_right hCτ hv2

/-- **`UpperMainInputs.c11_first_site` over any `D : OuterTipDatum`** (`cts:upper-design`, `eq:gp-first-site`,
`ctu:upper-transfer`): for every record `I` with `K_δ = P.Kδ` and first site `x1 = chi1Of D P` whose `C_τ` is
at least `Cτ0` of `c11_first_siteOf D P`, the field `c11_first_site` holds verbatim. -/
theorem c11_first_site_fieldOf (D : OuterTipDatum) (src : Mixtures.ShiftSource) (K : ℝ → ℂ) (P : CutoffParams) :
    ∃ Cτ0 : ℝ, 0 ≤ Cτ0 ∧
      ∀ I : UpperMainInputs src D.Wslit K D.Gout D.g1 D.gamma0, I.Kδ = P.Kδ →
        (∀ c d, I.x1 c d = chi1Of D P c d) → Cτ0 ≤ I.Cτ →
        ∀ D_ : ℝ, 0 < D_ → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c →
          ∀ d : ℝ, |d| ≤ D_ * c ^ (-(4 / 3) : ℝ) * Real.log c →
            xiStar < I.x1 c d ∧
            |tauPhase (I.x1 c d) - ((|airyZero 1| + d) / betaTip * c ^ (-(2 / 3) : ℝ) -
                3 * (-D.g1 - (I.Kδ * c ^ (-1 : ℝ) * Real.log c) / 2) / (8 * √2) * c ^ (-1 : ℝ) -
                |airyZero 1| / betaTip * D.gamma0 * c ^ (-(5 / 3) : ℝ))| ≤ I.Cτ * c ^ (-2 : ℝ) := by
  obtain ⟨Cτ0, h0, h⟩ := c11_first_siteOf D P
  refine ⟨Cτ0, h0, fun I hK hx1 hC D_ hD => ?_⟩
  obtain ⟨cmin, hcmin⟩ := h I.Cτ hC D_ hD
  refine ⟨cmin, fun c hc d hd => ?_⟩
  simp only [hK, hx1]
  exact hcmin c hc d hd

/-- **The field `c11_first_site` of `UpperMainInputs`, for the concrete Virasoro first site** (re-derived as an
instance of `c11_first_siteOf virasoroOuterTipDatum`; Lemma C11 (1), `cts:upper-design`; Lemma C10 (3),
`eq:gp-first-site`).  Class: proved. -/
theorem c11_first_site_vir (P : CutoffParams) :
    ∃ Cτ0 : ℝ, 0 ≤ Cτ0 ∧ ∀ Cτ : ℝ, Cτ0 ≤ Cτ → ∀ D : ℝ, 0 < D → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c →
      ∀ d : ℝ, |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
        xiStar < chi1 P c d ∧
        |tauPhase (chi1 P c d) - ((|airyZero 1| + d) / betaTip * c ^ (-(2 / 3) : ℝ) -
            3 * (-g1Vir - (P.Kδ * c ^ (-1 : ℝ) * Real.log c) / 2) / (8 * √2) * c ^ (-1 : ℝ) -
            |airyZero 1| / betaTip * gamma0 * c ^ (-(5 / 3) : ℝ))| ≤ Cτ * c ^ (-2 : ℝ) := by
  obtain ⟨Cτ0, h0, h⟩ := c11_first_siteOf virasoroOuterTipDatum P
  refine ⟨Cτ0, h0, fun Cτ hCτ D hD => ?_⟩
  obtain ⟨cmin, hcmin⟩ := h Cτ hCτ D hD
  refine ⟨cmin, fun c hc d hd => ?_⟩
  have h1 := hcmin c hc d hd
  rwa [chi1Of_virasoro, virasoroOuterTipDatum_gamma0] at h1

/-- **`UpperMainInputs.c11_first_site` for the concrete construction**: for every record `I` with `K_δ = P.Kδ` and first site
`χ'_1 = chi1 P` (as in `UpperAssemblyGoal`) whose `C_τ` is at least the constant `Cτ0` of `c11_first_site_vir`, the field
`c11_first_site` holds (its type, verbatim).  `Cτ0` depends only on `P`. -/
theorem c11_first_site_field (P : CutoffParams) :
    ∃ Cτ0 : ℝ, 0 ≤ Cτ0 ∧
      ∀ I : UpperMainInputs srcVir Wslit Kedge Gout g1Vir gamma0, I.Kδ = P.Kδ →
        (∀ c d, I.x1 c d = chi1 P c d) → Cτ0 ≤ I.Cτ →
        ∀ D : ℝ, 0 < D → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c →
          ∀ d : ℝ, |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
            xiStar < I.x1 c d ∧
            |tauPhase (I.x1 c d) - ((|airyZero 1| + d) / betaTip * c ^ (-(2 / 3) : ℝ) -
                3 * (-g1Vir - (I.Kδ * c ^ (-1 : ℝ) * Real.log c) / 2) / (8 * √2) * c ^ (-1 : ℝ) -
                |airyZero 1| / betaTip * gamma0 * c ^ (-(5 / 3) : ℝ))| ≤ I.Cτ * c ^ (-2 : ℝ) := by
  obtain ⟨Cτ0, h0, h⟩ := c11_first_site_vir P
  refine ⟨Cτ0, h0, fun I hK hx1 hC D hD => ?_⟩
  obtain ⟨cmin, hcmin⟩ := h I.Cτ hC D hD
  refine ⟨cmin, fun c hc d hd => ?_⟩
  simp only [hK, hx1]
  exact hcmin c hc d hd

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA2.c11_first_siteOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c11_first_siteOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA2.c11_first_site_fieldOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c11_first_site_fieldOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA2.c11_first_site_vir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c11_first_site_vir

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA2.c11_first_site_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c11_first_site_field

end FormalResearch.ModularBootstrap.FiveTerm.UpperA2
