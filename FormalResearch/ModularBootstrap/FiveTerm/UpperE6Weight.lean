module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Reg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Tjet
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Height

/-!
# FIVE-U package E6, step F2: `WeightHyp` for the weight `w = (η♯ · (χ^sh)')²`

`etaSharp P c a = arcosh(1 + coshm1II(χ̃_a))/(2π)` (`= etaOfCoshm1 (coshm1II P c (χ̃_a))` where `coshm1II ≥ 0`) is the
height `η_II` evaluated on the taper `χ̃` at the continuous index `a`; the comparison comb of `E6` has the pair widths
`ε_k = η♯(k) (χ^sh)'(k)`, i.e. the weights `w(k) = (etaSharp k · xj1 k)²`.

`weightHyp_wSharp`: for `ν_0 ≤ k_tip/10`, `c` large and any `P` with the given cutoffs there is a weight `w`
(`= exp ∘ L`) satisfying `WeightHyp` with a constant `C_0` that depends only on the cutoff parameters (not on `C_buf`,
`C_I`, `n_0`), and `w(a) = (etaSharp P c a · xj1 a)²` for `a ≥ 1`.  Proof: `L = 2(log arcosh(1+e^u) + log X') - 2 log 2π`
with `u = log coshm1II(χ̃_a) = T(χ̃_a)` (`T_jets`: `|T'| ≤ 9/ρ`, `|T''| ≤ 99/ρ²`), `X' = xj1`; every ingredient is
`LogReg` (`UpperE6LogReg`) using `χ̃' ≤ C_x (χ̃ - ξ_*)/a` (`tilde_log_deriv`), `ScaleHyp` for `χ̃` (`chiTilde_scaleHyp`) and the
bounds of `xj2/xj1`, `xj3/xj1` (`xj_bounds`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1 OuterStrip FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.Special

/-- `A = |a_1|/(β c^{2/3}) · π/(2√2)`: `ε_tip = A (y^{-2} - y²)`. -/
noncomputable def Acoef (c : ℝ) : ℝ := |airyZero 1| / (betaTip * c ^ (2 / 3 : ℝ)) * (π / (2 * √2))

/-- `κ = C_buf c^{-1} log c`. -/
noncomputable def kappaB (P : UpperParams) (c : ℝ) : ℝ := P.Cbuf * c ^ (-1 : ℝ) * Real.log c

/-- `η♯_a = arcosh(1 + coshm1II(χ̃_a))/(2π)`. -/
noncomputable def etaSharp (P : UpperParams) (c a : ℝ) : ℝ :=
  Real.arcosh (1 + coshm1II P c (chiTilde P.toCutoffParams c a)) / (2 * π)

/-- `η♯_a^{(D)} = arcosh(1 + coshm1II(χ̃_a^{(D)}))/(2π)`. -/
noncomputable def etaSharpOf (D : OuterTipDatum) (P : UpperParams) (c a : ℝ) : ℝ :=
  Real.arcosh (1 + coshm1II P c (chiTildeOf D P.toCutoffParams c a)) / (2 * π)

lemma etaSharpOf_virasoro (P : UpperParams) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    etaSharpOf virasoroOuterTipDatum P c a = etaSharp P c a := by
  unfold etaSharpOf etaSharp
  rw [chiTildeOf_virasoro_pos P.toCutoffParams hc]

lemma Acoef_nonneg (c : ℝ) (hc : 0 < c) : 0 ≤ Acoef c := by
  unfold Acoef
  have := betaTip_pos
  have := Real.pi_pos
  positivity

lemma Acoef_le_one : ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c → Acoef c ≤ 1 := by
  set K0 : ℝ := |airyZero 1| / betaTip * (π / (2 * √2)) with hK0
  obtain ⟨c0, hc0⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).eventually_ge_atTop K0)
  refine ⟨max c0 1, fun c hc => ?_⟩
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0' : 0 < c := by linarith
  have h := hc0 c ((le_max_left _ _).trans hc)
  have hb := betaTip_pos
  have hp : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0' _
  have e : Acoef c = K0 / c ^ (2 / 3 : ℝ) := by
    unfold Acoef; rw [hK0]; field_simp
  rw [e, div_le_one hp]
  exact h

lemma epsTip_eq {c x : ℝ} (hx : xiStar < x) : 1 + epsTip c x = Psi (Acoef c) (vx x) := by
  obtain ⟨hy0, hy1⟩ := UpperE1.yOfX_mem hx
  have hv : yOfX x ^ 2 = vx x := UpperE1.yOfX_sq_eq hx.le
  have h1 : (yOfX x) ^ (-2 : ℤ) = ((yOfX x) ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  unfold epsTip Psi Acoef
  rw [h1, hv]

lemma coshm1II_eq (P : UpperParams) {c x : ℝ} (hx : xiStar < x) :
    coshm1II P c x = Rdel (delta P.toCutoffParams c) x * Fv (Acoef c) (kappaB P c) (vx x) := by
  unfold coshm1II Fv kappaB
  rw [epsTip_eq hx, Real.rpow_neg_one]
  ring

/-- Bounds of `xj1Of D, xj2Of D, xj3Of D` on all of `a ≥ 1`. -/
theorem xj_boundsOf (D : OuterStripDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Cj c1 : ℝ, 0 ≤ Cj ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    (∀ a : ℝ, 1 ≤ a → HasDerivAt (xj1Of D P c) (xj2Of D P c a) a ∧ HasDerivAt (xj2Of D P c) (xj3Of D P c a) a) ∧
    ∀ a : ℝ, 1 ≤ a → 0 < xj1Of D P c a ∧ |xj2Of D P c a| ≤ Cj * xj1Of D P c a / a ∧
      |xj3Of D P c a| ≤ Cj * xj1Of D P c a / a ^ 2 := by
  obtain ⟨Cj, c1w, hCj, hc1w, hw⟩ := xj_tailOf D P hν
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D P
  obtain ⟨c1j, hc1j, hcal⟩ := UpperE2.chiShOf_calculus D P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  set Cm : ℝ := max (max Cj K) 16 with hCm
  have hCm1 : Cj ≤ Cm := (le_max_left _ _).trans (le_max_left _ _)
  have hCm2 : K ≤ Cm := (le_max_right _ _).trans (le_max_left _ _)
  have hCm3 : (16 : ℝ) ≤ Cm := le_max_right _ _
  refine ⟨Cm, max (max c1w c1x) (max c1j (2 / P.ν0)), le_trans hCj hCm1,
    le_trans hc1w (le_trans (le_max_left _ _) (le_max_left _ _)), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcw, hcx⟩, hcj, hcN⟩ := hc
  have hc0 : 0 < c := by linarith [hc1w]
  obtain ⟨hjet, hpos⟩ := hcal c hcj
  refine ⟨fun a ha => ⟨(hjet a (by linarith)).2.1, (hjet a (by linarith)).2.2⟩, fun a ha => ?_⟩
  have ha0 : 0 < a := by linarith
  have hNge := nsplit_ge P hcN
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  refine ⟨hpos a ha, ?_⟩
  by_cases h : a ≤ 2 * (Nsplit P c : ℝ)
  · have h4 : a ≤ kTip / 4 * c := by nlinarith only [h, hNle, hν, hc0, hk]
    obtain ⟨-, -, -, -, -, -, -, -, h2, h3⟩ := hsz c hcx a ha h4
    have hx := hpos a ha
    constructor
    · rw [le_div_iff₀ ha0]
      nlinarith only [h2, mul_le_mul_of_nonneg_right hCm2 hx.le]
    · rw [le_div_iff₀ (by positivity)]
      nlinarith only [h3, mul_le_mul_of_nonneg_right hCm2 hx.le]
  · obtain ⟨h2, h3⟩ := hw c hcw a (not_le.mp h)
    have hx := hpos a ha
    constructor
    · rw [le_div_iff₀ ha0]
      nlinarith only [h2, mul_le_mul_of_nonneg_right hCm3 hx.le]
    · rw [le_div_iff₀ (by positivity)]
      nlinarith only [h3, mul_le_mul_of_nonneg_right hCm1 hx.le]

/-- Bounds of `xj1, xj2, xj3` on all of `a ≥ 1` (Virasoro specialisation). -/
theorem xj_bounds (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Cj c1 : ℝ, 0 ≤ Cj ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    (∀ a : ℝ, 1 ≤ a → HasDerivAt (xj1 P c) (xj2 P c a) a ∧ HasDerivAt (xj2 P c) (xj3 P c a) a) ∧
    ∀ a : ℝ, 1 ≤ a → 0 < xj1 P c a ∧ |xj2 P c a| ≤ Cj * xj1 P c a / a ∧
      |xj3 P c a| ≤ Cj * xj1 P c a / a ^ 2 :=
  xj_boundsOf virasoroOuterStripDatum P hν

/-- **`WeightHyp` for the comparison weight** `w = (η♯ · (χ^sh)')²` (see the module docstring). -/
theorem weightHyp_wSharpOf (D : OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ C0 c1 : ℝ, 1 ≤ c1 ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∀ c : ℝ, c1 ≤ c →
      ∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 C0 ∧ ∀ a : ℝ, 1 ≤ a →
        w a = (etaSharpOf D P c a * xj1Of D.toOuterStripDatum P0 c a) ^ 2 := by
  obtain ⟨C0s, c1s, hc1s, hs⟩ := chiTildeOf_scaleHyp D P0 hν
  obtain ⟨Cx, c1l, hCx, hc1l, hl⟩ := tilde_log_derivOf D P0 hν
  obtain ⟨Cj, c1b, hCj, hc1b, hb⟩ := xj_boundsOf D.toOuterStripDatum P0 hν
  obtain ⟨cA, hcA⟩ := Acoef_le_one
  set Cu : ℝ := 9 * Cx + 99 * Cx ^ 2 + 9 * C0s * Cx with hCu
  set Ca : ℝ := Cu ^ 2 / 4 + Cu / 2 with hCa
  set Cl : ℝ := Cj + Cj ^ 2 with hCl
  set Ct : ℝ := |(2 : ℝ)| * (Ca + Cl) with hCt
  refine ⟨Ct + Ct ^ 2, max (max (max c1s c1l) (max c1b cA)) (max (2 : ℝ) ((8 * P0.Kδ) ^ 2 + 1)), ?_, ?_⟩
  · exact le_trans hc1s (le_trans ((le_max_left _ _).trans (le_max_left _ _)) (le_max_left _ _))
  intro P hP c hc
  subst hP
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcs, hcl⟩, hcb, hcA'⟩, hc2, hcK⟩ := hc
  have hc1 : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  have hsc := hs c hcs
  have hC0s : 0 ≤ C0s := hsc.c0
  have hδ1 := delta_le_quarter P.toCutoffParams hcK
  have hδ0 : 0 < delta P.toCutoffParams c := by
    unfold delta
    have := P.Kδ_pos
    have : 0 < Real.log c := Real.log_pos hc1
    have : 0 < c ^ (-1 : ℝ) := Real.rpow_pos_of_pos hc0 _
    positivity
  have hA0 := Acoef_nonneg c hc0
  have hA1 := hcA c hcA'
  have hκ : 0 ≤ kappaB P c := by
    unfold kappaB
    have := P.one_le_Cbuf
    have : 0 ≤ Real.log c := (Real.log_pos hc1).le
    have : 0 < c ^ (-1 : ℝ) := Real.rpow_pos_of_pos hc0 _
    positivity
  have hxi : ∀ a : ℝ, 1 ≤ a → xiStar < chiTildeOf D P.toCutoffParams c a := fun a ha => (hl c hcl a ha).1
  have hx1 : ∀ a : ℝ, 1 ≤ a → deriv (chiTildeOf D P.toCutoffParams c) a ≤
      Cx * (chiTildeOf D P.toCutoffParams c a - xiStar) / a := fun a ha => (hl c hcl a ha).2
  set χ := chiTildeOf D P.toCutoffParams c with hχ
  set δ := delta P.toCutoffParams c with hδ
  set A := Acoef c with hAdef
  set κ := kappaB P c with hκdef
  -- the logarithm of `coshm1II`
  set u : ℝ → ℝ := fun a => Tf δ A κ (χ a) with hu
  set u1 : ℝ → ℝ := fun a => T1 δ A κ (χ a) * deriv χ a with hu1
  set u2 : ℝ → ℝ := fun a => T2 δ A κ (χ a) * deriv χ a ^ 2 + T1 δ A κ (χ a) * deriv (deriv χ) a with hu2
  have hLu : LogReg u u1 u2 Cu := by
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · exact ((T_jets (hxi a ha) hδ0 hδ1 hA0 hA1 hκ).1.comp a (hsc.d0 a ha))
    · have hT := T_jets (hxi a ha) hδ0 hδ1 hA0 hA1 hκ
      exact (((hT.2.1).comp a (hsc.d0 a ha)).mul (hsc.d1 a ha)).congr_deriv (by simp only [hu2, Function.comp]; ring)
    · have hT := T_jets (hxi a ha) hδ0 hδ1 hA0 hA1 hκ
      have ha0 : 0 < a := by linarith
      have hρ : 0 < χ a - xiStar := sub_pos.mpr (hxi a ha)
      have hs0 := hsc.pos a ha
      have h1 := hx1 a ha
      simp only [hu1]
      rw [abs_mul, abs_of_pos hs0]
      calc |T1 δ A κ (χ a)| * deriv χ a ≤ 9 / (χ a - xiStar) * (Cx * (χ a - xiStar) / a) :=
            mul_le_mul hT.2.2.1 h1 hs0.le (by positivity)
        _ = 9 * Cx / a := by field_simp
        _ ≤ Cu / a := by
          apply div_le_div_of_nonneg_right _ ha0.le
          have : 0 ≤ 99 * Cx ^ 2 + 9 * C0s * Cx := by positivity
          rw [hCu]; linarith
    · have hT := T_jets (hxi a ha) hδ0 hδ1 hA0 hA1 hκ
      have ha0 : 0 < a := by linarith
      have hρ : 0 < χ a - xiStar := sub_pos.mpr (hxi a ha)
      have hs0 := hsc.pos a ha
      have h1 := hx1 a ha
      have h2 := hsc.b2 a ha
      -- `s1/ρ ≤ Cx/a`
      have hr : deriv χ a / (χ a - xiStar) ≤ Cx / a := by
        rw [div_le_div_iff₀ hρ ha0]; rw [le_div_iff₀ ha0] at h1; nlinarith only [h1]
      have hr0 : 0 ≤ deriv χ a / (χ a - xiStar) := by positivity
      simp only [hu2]
      calc |T2 δ A κ (χ a) * deriv χ a ^ 2 + T1 δ A κ (χ a) * deriv (deriv χ) a|
          ≤ |T2 δ A κ (χ a) * deriv χ a ^ 2| + |T1 δ A κ (χ a) * deriv (deriv χ) a| := abs_add_le _ _
        _ ≤ 99 * (Cx / a) ^ 2 + 9 * C0s * Cx / a ^ 2 := by
          refine add_le_add ?_ ?_
          · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ deriv χ a ^ 2)]
            calc |T2 δ A κ (χ a)| * deriv χ a ^ 2 ≤ 99 / (χ a - xiStar) ^ 2 * deriv χ a ^ 2 :=
                  mul_le_mul_of_nonneg_right hT.2.2.2 (by positivity)
              _ = 99 * (deriv χ a / (χ a - xiStar)) ^ 2 := by field_simp
              _ ≤ 99 * (Cx / a) ^ 2 := by
                  gcongr
          · rw [abs_mul]
            calc |T1 δ A κ (χ a)| * |deriv (deriv χ) a| ≤ 9 / (χ a - xiStar) * (C0s * deriv χ a / a) :=
                  mul_le_mul hT.2.2.1 h2 (abs_nonneg _) (by positivity)
              _ = 9 * C0s * (deriv χ a / (χ a - xiStar)) / a := by field_simp
              _ ≤ 9 * C0s * (Cx / a) / a := by gcongr
              _ = 9 * C0s * Cx / a ^ 2 := by field_simp
        _ ≤ Cu / a ^ 2 := by
          have e : 99 * (Cx / a) ^ 2 + 9 * C0s * Cx / a ^ 2 = (99 * Cx ^ 2 + 9 * C0s * Cx) / a ^ 2 := by
            field_simp
          rw [e]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : 0 ≤ 9 * Cx := by positivity
          rw [hCu]; linarith
  -- the logarithm of `xj1Of D.toOuterStripDatum`
  have hLx := logReg_log (f := xj1Of D.toOuterStripDatum P.toCutoffParams c) (f1 := xj2Of D.toOuterStripDatum P.toCutoffParams c) (f2 := xj3Of D.toOuterStripDatum P.toCutoffParams c)
    (C := Cj) (fun a ha => ((hb c hcb).1 a ha).1) (fun a ha => ((hb c hcb).1 a ha).2)
    (fun a ha => ((hb c hcb).2 a ha).1) (fun a ha => ((hb c hcb).2 a ha).2.1) (fun a ha => ((hb c hcb).2 a ha).2.2)
  -- the weight
  set L : ℝ → ℝ := fun a => 2 * (arcoshLog (u a) + Real.log (xj1Of D.toOuterStripDatum P.toCutoffParams c a)) - 2 * Real.log (2 * π)
    with hL
  have hLL := (((hLu.arcosh).add hLx).const_mul 2).sub_const (2 * Real.log (2 * π))
  have hw := hLL.exp_weight
  refine ⟨fun a => Real.exp (L a), _, _, hw, fun a ha => ?_⟩
  -- identification
  have hx0 := hxi a ha
  obtain ⟨hR0, -, -⟩ := UpperE1.Rdel_facts hx0 hδ0 hδ1
  have hv0 := vx_pos hx0
  have hv1 : vx (χ a) ≤ 1 := (vx_lt_one _).le
  have hPsi := Psi_pos hA0 hv0 hv1
  have hF0 : 0 < Fv A κ (vx (χ a)) := by unfold Fv; positivity
  have hexp : Real.exp (u a) = coshm1II P c (χ a) := by
    simp only [hu, Tf]
    rw [Real.exp_add, Real.exp_log hR0, Real.exp_log hF0, coshm1II_eq P hx0]
  have hX0 := (hb c hcb).2 a ha |>.1
  have ht0 : 0 < Real.arcosh (1 + coshm1II P c (χ a)) := by
    rw [← hexp]; exact arcosh_pos' (u a)
  have hlog : arcoshLog (u a) = Real.log (Real.arcosh (1 + coshm1II P c (χ a))) := by
    unfold arcoshLog; rw [hexp]
  have e : L a = Real.log (((Real.arcosh (1 + coshm1II P c (χ a)) / (2 * π)) * xj1Of D.toOuterStripDatum P.toCutoffParams c a) ^ 2) := by
    simp only [hL]
    rw [hlog, Real.log_pow, Real.log_mul (by positivity) hX0.ne', Real.log_div ht0.ne' (by positivity)]
    push_cast
    ring
  show Real.exp (L a) = _
  rw [e, Real.exp_log (by positivity)]
  rfl

/-- **`WeightHyp` for the comparison weight** `w = (η♯ · (χ^sh)')²` (Virasoro specialisation). -/
theorem weightHyp_wSharp (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ C0 c1 : ℝ, 1 ≤ c1 ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∀ c : ℝ, c1 ≤ c →
      ∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 C0 ∧ ∀ a : ℝ, 1 ≤ a →
        w a = (etaSharp P c a * xj1 P0 c a) ^ 2 := by
  obtain ⟨C0, c1, hc1, h⟩ := weightHyp_wSharpOf virasoroOuterTipDatum P0 hν
  refine ⟨C0, c1, hc1, fun P hP c hc => ?_⟩
  obtain ⟨w, w1, w2, hw, heq⟩ := h P hP c hc
  refine ⟨w, w1, w2, hw, fun a ha => ?_⟩
  have hc0 : 0 < c := by linarith
  have h1 := heq a ha
  rw [etaSharpOf_virasoro P hc0] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.weightHyp_wSharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weightHyp_wSharp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
