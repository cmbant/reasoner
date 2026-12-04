module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Amp

/-!
# General-weight near-saddle lower bound for `D.B0ev` and `C_pre` (`ctu:B0`, `ctu:Csub`, Lemma C13 (3))

Datum-level counterparts of `UpperA4CpreLower.B0ev_saddle_re_lower` and `UpperA4CpreLower.cpre_lower`
(and the tip value `D.B0ev 0 0 = L > 0` consumed by `UpperA4Neg.cpre_upper`) for every
`D : OuterStrip.UpperDatum`.

Key observation: by `D.hB0ev_eq`, `D.B0ev q a` agrees near `(0, 0)` with
`EvenOddSplit.evenPart (fun s => ampB0Of D s a) q = (ampB0Of D (q ^ (2⁻¹ : ℂ)) a + ampB0Of D (-(q ^ (2⁻¹ : ℂ))) a) / 2`.
Since `ampB0Of D` is jointly `C¹` near `(0, 0)` (`ampB0Of_smooth D`) and `q ↦ q ^ (2⁻¹ : ℂ)` is continuous
at `0` (`EvenOddSplit.continuousAt_cpow_inv_two_zero`), `(q, a) ↦ evenPart (ampB0Of D · a) q` is jointly
continuous at `(0, 0)` with universal positive real value `ampB0Of D 0 0 = ampB0 0 0`
(`ampB0Of_zero_zero_pos D`).  Consequently:

* `B0ev_zero_zero_eqOf D`, `B0ev_zero_zero_posOf D`: `D.B0ev 0 0 = ampB0Of D 0 0 = (L : ℂ)` with `0 < L`;
* `B0ev_near_zero_re_lowerOf D`: `L / 2 ≤ (D.B0ev (-a) a).re` for all small real `a` (either sign),
  without invoking `ampB0Of_oddPartI_saddle` or Cauchy integral representations;
* `B0ev_saddle_re_lowerOf D`: the exact `a ≤ 0` signature of `UpperA4CpreLower.B0ev_saddle_re_lower`;
* `B0ev_eq_ampB0Of_saddle D`: the exact real-saddle identification `D.B0ev (-a) a = ampB0Of D (√(-a)) a`
  for small `a < 0` (datum analogue of `B0ev_eq_B0raw_saddle`, using `ampB0Of_oddPartI_saddle D`);
* `cpre_lowerOf D`: the full A4 `CpreLower` theorem over `D`, with Virasoro re-derivations
  `B0ev_saddle_re_lower_virasoro` and `cpre_lower_virasoro` by direct specialisation at `virasoroUpperDatum`.

Class: proved.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open UpperDesign OuterStrip FormalResearch.EvenOddSplit

/-! ### 1. Exact tip value and joint continuity of `evenPart (ampB0Of D · a)` at `(0, 0)` -/

/-- **Exact tip value of `D.B0ev`** (`ctu:B0`, `ctu:Csub`, `cts:regI-vdC`):
`D.B0ev 0 0 = ampB0Of D 0 0` for every `D : UpperDatum` (and `ampB0Of D 0 0 = ampB0 0 0` is universal
across `D` by `ampB0Of_zero_zero_eq D`). -/
theorem B0ev_zero_zero_eqOf (D : UpperDatum) : D.B0ev 0 0 = ampB0Of D 0 0 := by
  obtain ⟨r, hr, hB0ev⟩ := D.hB0ev_eq
  have h0 := hB0ev 0 (by simpa using hr) 0 (by simpa using sq_pos_of_pos hr)
  rw [Complex.ofReal_zero] at h0
  rw [h0]
  change evenPart (fun s => ampB0Of D s 0) 0 = ampB0Of D 0 0
  unfold evenPart evenKernel
  rw [Complex.zero_cpow (by norm_num : (2⁻¹ : ℂ) ≠ 0), neg_zero]
  ring

/-- **Positivity and reality of `D.B0ev 0 0`** (`ctu:B0`, `ctu:Csub`, `cts:regI-vdC`):
for every `D : UpperDatum`, there exists `L > 0` with `D.B0ev 0 0 = (L : ℂ)` (serving `UpperA4Neg.cpre_upper`). -/
theorem B0ev_zero_zero_posOf (D : UpperDatum) : ∃ L : ℝ, 0 < L ∧ D.B0ev 0 0 = (L : ℂ) := by
  obtain ⟨him, hre⟩ := ampB0Of_zero_zero_pos D
  refine ⟨(ampB0Of D 0 0).re, hre, ?_⟩
  rw [B0ev_zero_zero_eqOf D]
  exact Complex.ext rfl him

/-- Joint continuity of `(q, a) ↦ evenPart (ampB0Of D · a) q` at `(0, 0)` directly from
`ampB0Of_smooth D` and continuity of `q ↦ q ^ (2⁻¹ : ℂ)` at `0`. -/
lemma continuousAt_evenPart_ampB0Of (D : UpperDatum) :
    ContinuousAt (fun p : ℂ × ℂ => evenPart (fun s => ampB0Of D s p.2) p.1) ((0 : ℂ), (0 : ℂ)) := by
  obtain ⟨r, _, hr, _, hsm⟩ := ampB0Of_smooth D
  have hcont : ContinuousAt (fun p : ℂ × ℂ => ampB0Of D p.1 p.2) ((0 : ℂ), (0 : ℂ)) :=
    (hsm 0 0 (by simpa using hr) (by simpa using hr)).2.continuousAt
  have hsqrt : ContinuousAt (fun p : ℂ × ℂ => p.1 ^ (2⁻¹ : ℂ)) ((0 : ℂ), (0 : ℂ)) :=
    ContinuousAt.comp (g := fun q : ℂ => q ^ (2⁻¹ : ℂ)) (f := Prod.fst)
      continuousAt_cpow_inv_two_zero continuousAt_fst
  have h0pow : ((0 : ℂ) ^ (2⁻¹ : ℂ)) = 0 := Complex.zero_cpow (by norm_num : (2⁻¹ : ℂ) ≠ 0)
  have h1 : ContinuousAt (fun p : ℂ × ℂ => ampB0Of D (p.1 ^ (2⁻¹ : ℂ)) p.2) ((0 : ℂ), (0 : ℂ)) :=
    ContinuousAt.comp (g := fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (f := fun p : ℂ × ℂ => (p.1 ^ (2⁻¹ : ℂ), p.2))
      (by simpa [h0pow] using hcont) (hsqrt.prodMk continuousAt_snd)
  have h2 : ContinuousAt (fun p : ℂ × ℂ => ampB0Of D (-(p.1 ^ (2⁻¹ : ℂ))) p.2) ((0 : ℂ), (0 : ℂ)) :=
    ContinuousAt.comp (g := fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (f := fun p : ℂ × ℂ => (-(p.1 ^ (2⁻¹ : ℂ)), p.2))
      (by simpa [h0pow] using hcont) (hsqrt.neg.prodMk continuousAt_snd)
  simpa [evenPart, evenKernel] using (h1.add h2).div_const 2

/-! ### 2. Real-saddle identity and near-saddle real-part lower bounds for `D.B0ev` -/

/-- **Exact real-saddle identity for `D.B0ev`** (`ctu:B0`, `ctu:Csub`, `cts:regI-vdC`):
datum analogue of `B0ev_eq_B0raw_saddle`. For small real `a < 0`,
`D.B0ev (-a) a = ampB0Of D (√(-a)) a`. -/
theorem B0ev_eq_ampB0Of_saddle (D : UpperDatum) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, a < 0 → |a| < ε →
      D.B0ev (-(a : ℂ)) (a : ℂ) = ampB0Of D ((√(-a) : ℝ) : ℂ) (a : ℂ) := by
  obtain ⟨r, hr, hB0ev⟩ := D.hB0ev_eq
  obtain ⟨ε₀, hε₀, hodd⟩ := ampB0Of_oddPartI_saddle D
  refine ⟨min ε₀ (min r (r ^ 2)), lt_min hε₀ (lt_min hr (sq_pos_of_pos hr)), fun a ha0 ha => ?_⟩
  have haε₀ : |a| < ε₀ := ha.trans_le (min_le_left _ _)
  have har : |a| < r := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have har2 : |a| < r ^ 2 := ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hq : ‖-(a : ℂ)‖ < r ^ 2 := by simpa [norm_neg, Complex.norm_real, Real.norm_eq_abs] using har2
  rw [hB0ev a har (-(a : ℂ)) hq]
  have hsq : (-(a : ℂ)) = ((√(-a) : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  change evenPart (fun s => ampB0Of D s (a : ℂ)) (-(a : ℂ)) = _
  rw [hsq, evenPart_sq]
  unfold evenKernel
  dsimp only
  rw [(hodd a ha0 haε₀).1]
  ring

/-- **Two-sided near-tip lower bound on `Re D.B0ev(-a; a)`** (`ctu:B0`, `ctu:Csub`, `cts:regI-vdC`):
for every `D : UpperDatum`, there exist `L > 0`, `ε > 0` (with `L = (ampB0Of D 0 0).re`) such that
`L / 2 ≤ (D.B0ev (-a) a).re` for every real `a` with `|a| < ε` (both signs of `a`). -/
theorem B0ev_near_zero_re_lowerOf (D : UpperDatum) :
    ∃ L ε : ℝ, 0 < L ∧ 0 < ε ∧
      ∀ a : ℝ, |a| < ε → L / 2 ≤ (D.B0ev (-(a : ℂ)) (a : ℂ)).re := by
  obtain ⟨r, hr, hB0ev⟩ := D.hB0ev_eq
  obtain ⟨-, hL⟩ := ampB0Of_zero_zero_pos D
  set L : ℝ := (ampB0Of D 0 0).re with hLdef
  have hmap : ContinuousAt (fun a : ℝ => (-(a : ℂ), (a : ℂ))) (0 : ℝ) :=
    (Complex.continuous_ofReal.neg.prodMk Complex.continuous_ofReal).continuousAt
  have hre_cont : ContinuousAt (fun a : ℝ => (evenPart (fun s => ampB0Of D s (a : ℂ)) (-(a : ℂ))).re) (0 : ℝ) :=
    Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (g := fun p : ℂ × ℂ => evenPart (fun s => ampB0Of D s p.2) p.1)
        (f := fun a : ℝ => (-(a : ℂ), (a : ℂ)))
        (by simpa using continuousAt_evenPart_ampB0Of D) hmap)
  have hval0 : (evenPart (fun s => ampB0Of D s ((0 : ℝ) : ℂ)) (-((0 : ℝ) : ℂ))).re = L := by
    simp only [Complex.ofReal_zero, neg_zero, evenPart, evenKernel,
      Complex.zero_cpow (by norm_num : (2⁻¹ : ℂ) ≠ 0), hLdef]
    ring_nf
  have hev : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), L / 2 < (evenPart (fun s => ampB0Of D s (a : ℂ)) (-(a : ℂ))).re :=
    hre_cont.eventually (isOpen_Ioi.mem_nhds (show L / 2 < (evenPart (fun s => ampB0Of D s ((0 : ℝ) : ℂ)) (-((0 : ℝ) : ℂ))).re by
      rw [hval0]; linarith))
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨L, min ε₁ (min r (r ^ 2)), hL, lt_min hε₁ (lt_min hr (sq_pos_of_pos hr)), fun a ha => ?_⟩
  have ha1 : |a| < ε₁ := ha.trans_le (min_le_left _ _)
  have har : |a| < r := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have har2 : |a| < r ^ 2 := ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hq : ‖-(a : ℂ)‖ < r ^ 2 := by simpa [norm_neg, Complex.norm_real, Real.norm_eq_abs] using har2
  rw [hB0ev a har (-(a : ℂ)) hq]
  exact (hball (by rw [Real.dist_eq, sub_zero]; exact ha1)).le

/-- **Real part of `D.B0ev` near the saddle** (`ctu:B0`, `ctu:Csub`, `cts:regI-vdC`,
`constant_term_slit_strip.tex` Lemma C13 (3)): datum version of
`UpperA4CpreLower.B0ev_saddle_re_lower`. There exist `L > 0`, `ε > 0` such that
`L / 2 ≤ (D.B0ev (-a) a).re` for every real `a ≤ 0` with `|a| < ε`. -/
theorem B0ev_saddle_re_lowerOf (D : UpperDatum) :
    ∃ L ε : ℝ, 0 < L ∧ 0 < ε ∧
      ∀ a : ℝ, a ≤ 0 → |a| < ε → L / 2 ≤ (D.B0ev (-(a : ℂ)) (a : ℂ)).re := by
  obtain ⟨L, ε, hL, hε, hRe⟩ := B0ev_near_zero_re_lowerOf D
  exact ⟨L, ε, hL, hε, fun a _ ha => hRe a ha⟩

/-! ### 3. General-weight A4 `CpreLower` theorem and Virasoro specialisations -/

/-- **Lower bound for `C_pre` near the tip over any `D : UpperDatum`** (`ctu:B0`, `ctu:Csub`,
`cts:regI-vdC`, `constant_term_slit_strip.tex` Lemma C13 (3)): datum version of
`UpperA4CpreLower.cpre_lower`. There exist `X, e0, c0 > 0` (depending only on `D`, with `e0 = 1/2`)
such that, for `ξ_* ≤ x ≤ ξ_* + X` and `C (δ + c⁻¹) ≤ e0`, the `E4Of D` closeness clause implies
`c0 ≤ Cpre x`. -/
theorem cpre_lowerOf (D : UpperDatum) : ∃ X e0 c0 : ℝ, 0 < X ∧ 0 < e0 ∧ 0 < c0 ∧
    ∀ (Cpre : ℝ → ℝ) (C δ c x : ℝ), C * (δ + c⁻¹) ≤ e0 → xiStar ≤ x → x ≤ xiStar + X →
      |Cpre x - 2 * Real.sqrt (2 / (3 * x)) * (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
        C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * x)) * |(D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|) →
      c0 ≤ Cpre x := by
  obtain ⟨L, ε, hL, hε, hRe⟩ := B0ev_near_zero_re_lowerOf D
  obtain ⟨r, κ, _, hr, hκ, -, H⟩ := upperTip_chart
  have hξ := xiStar_pos
  have hX1 : min 1 (min (r / 2) (κ * ε / 2)) ≤ 1 := min_le_left _ _
  have hXr : min 1 (min (r / 2) (κ * ε / 2)) ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hXe : min 1 (min (r / 2) (κ * ε / 2)) ≤ κ * ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hX : 0 < min 1 (min (r / 2) (κ * ε / 2)) := lt_min one_pos (lt_min (by linarith) (by positivity))
  refine ⟨min 1 (min (r / 2) (κ * ε / 2)), 1 / 2, 1 / 2 * (L / 2) * (2 * Real.sqrt (2 / (3 * (xiStar + 1)))),
    hX, by norm_num, by positivity, ?_⟩
  intro Cpre C δ c x hlam hx hxX hcl
  have hxr : |x - xiStar| < r := by
    rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨-, hκA, -, -, -, -, -⟩ := H x hxr
  have ha_small : |aOfX x| < ε := by
    rw [abs_of_nonneg (sub_nonneg.2 hx)] at hκA
    have h1 : κ * |aOfX x| ≤ κ * (ε / 2) := by linarith
    have h2 : |aOfX x| ≤ ε / 2 := le_of_mul_le_mul_left h1 hκ
    linarith
  have hRe' := hRe (aOfX x) ha_small
  have hR0 : |(D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| = (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re :=
    abs_of_pos (by linarith [hRe', hL])
  rw [hR0] at hcl
  have hs0 : 0 ≤ 2 * Real.sqrt (2 / (3 * x)) := by positivity
  have hmul : C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * x)) * (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re) ≤
      1 / 2 * (2 * Real.sqrt (2 / (3 * x)) * (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re) :=
    mul_le_mul_of_nonneg_right hlam (mul_nonneg hs0 (by linarith [hRe', hL]))
  have h3 := (abs_le.mp (hcl.trans hmul)).1
  have hq : 2 / (3 * (xiStar + 1)) ≤ 2 / (3 * x) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hsq : Real.sqrt (2 / (3 * (xiStar + 1))) ≤ Real.sqrt (2 / (3 * x)) := Real.sqrt_le_sqrt hq
  have hprod : (2 * Real.sqrt (2 / (3 * (xiStar + 1)))) * (L / 2) ≤
      (2 * Real.sqrt (2 / (3 * x))) * (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re :=
    mul_le_mul (by linarith) hRe' (by linarith) (by positivity)
  linarith only [h3, hprod]

/-- Virasoro re-derivation of `UpperA4CpreLower.B0ev_saddle_re_lower` from
`B0ev_saddle_re_lowerOf virasoroUpperDatum` (`cts:regI-vdC`, Lemma C13 (3)). -/
theorem B0ev_saddle_re_lower_virasoro : ∃ L ε : ℝ, 0 < L ∧ 0 < ε ∧
    ∀ a : ℝ, a ≤ 0 → |a| < ε → L / 2 ≤ (UpperDesign.B0ev (-(a : ℂ)) (a : ℂ)).re :=
  B0ev_saddle_re_lowerOf virasoroUpperDatum

/-- Virasoro re-derivation of `UpperA4CpreLower.cpre_lower` from
`cpre_lowerOf virasoroUpperDatum` (`cts:regI-vdC`, Lemma C13 (3)). -/
theorem cpre_lower_virasoro : ∃ X e0 c0 : ℝ, 0 < X ∧ 0 < e0 ∧ 0 < c0 ∧
    ∀ (Cpre : ℝ → ℝ) (C δ c x : ℝ), C * (δ + c⁻¹) ≤ e0 → xiStar ≤ x → x ≤ xiStar + X →
      |Cpre x - 2 * Real.sqrt (2 / (3 * x)) * (UpperDesign.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
        C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * x)) * |(UpperDesign.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|) →
      c0 ≤ Cpre x :=
  cpre_lowerOf virasoroUpperDatum

/-! ### 4. Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.B0ev_zero_zero_eqOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0ev_zero_zero_eqOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.B0ev_zero_zero_posOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0ev_zero_zero_posOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.B0ev_eq_ampB0Of_saddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0ev_eq_ampB0Of_saddle

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.B0ev_near_zero_re_lowerOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0ev_near_zero_re_lowerOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.B0ev_saddle_re_lowerOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0ev_saddle_re_lowerOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.cpre_lowerOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cpre_lowerOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.B0ev_saddle_re_lower_virasoro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0ev_saddle_re_lower_virasoro

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.cpre_lower_virasoro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cpre_lower_virasoro

end FormalResearch.ModularBootstrap.FiveTerm
