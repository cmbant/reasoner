module

public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidityChart
public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidityFullMeasure
public import FormalResearch.ModularBootstrap.Mixtures.SourceLemmaQUniform

/-!
# Theorem R, `(R2)` for common sources, full line (`rigidity.tex`)

Source: `CFT/modular_bootstrap/paper/rigidity.tex`, Theorem R `(R2)`; `blowup_limit.tex` (`bl:T`, `bl:norm`).

`rig_R2_full_src` is the full-line clause that `rig_R2_src` (chart window only) left open: for a common source
with the Airy-chart hypotheses of `rig_R2_src`, the full-line normalised profile `Φ_{c_n}` of `bl:T`
(`fullLineSrc`, unit `L¹` norm by `fullLineSrc_integral_norm`) satisfies
`∫_ℝ |Φ_{c_n} - Φ_*| → 0` and `lim_R limsup_n ∫_{|s|>R} |Φ_{c_n}| = 0` (stated as: for every `ε` a `R` with the
tail below `ε` eventually).

Route: on `[-R,R]`, `∫|Φ_c - Φ_*| → 0` by the change of variables along the Langer reparametrisation
(`fullLineSrc_L1_Icc`); the tails follow from the unit masses `∫|Φ_c| = 1` and `∫|Φ_*| = 1`.

Classes: the headline is proved in Lean from the hypotheses of `rig_R2_src` (no extra input). The Airy profile
`Φ_* = phiStar` is the paper's normalisation `(2L_*)^{-1} Ai(-βs)²/(s - s_1)` with `∫|Φ_*| = 1` (proved).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.Blowup FormalResearch.ModularBootstrap.TipFront

/-- Tail of the Airy profile along the integers: `∫_{|s|>N} |Φ_*| → 0`. -/
lemma phiStar_tail_nat : Tendsto (fun N : ℕ => ∫ s in {s : ℝ | (N : ℝ) < |s|}, ‖phiStar (s : ℂ)‖)
    atTop (𝓝 0) := by
  have hU : (⋃ N : ℕ, Icc (-(N : ℝ)) (N : ℝ)) = univ := by
    ext x
    simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    exact ⟨N, abs_le.mp hN⟩
  have hmono : Monotone (fun N : ℕ => Icc (-(N : ℝ)) (N : ℝ)) := by
    intro a b hab
    apply Icc_subset_Icc
    · have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith
    · have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith
  have hT := tendsto_setIntegral_of_monotone (μ := volume) (f := fun s : ℝ => ‖phiStar (s : ℂ)‖)
    (fun N => measurableSet_Icc) hmono (by rw [hU]; exact phiStar_norm_integrable.integrableOn)
  rw [hU, Measure.restrict_univ, phiStar_norm_integral] at hT
  have hcompl : ∀ N : ℕ, ∫ s in {s : ℝ | (N : ℝ) < |s|}, ‖phiStar (s : ℂ)‖ =
      1 - ∫ s in Icc (-(N : ℝ)) (N : ℝ), ‖phiStar (s : ℂ)‖ := by
    intro N
    have hset : {s : ℝ | (N : ℝ) < |s|} = (Icc (-(N : ℝ)) (N : ℝ))ᶜ := by
      ext s
      simp only [mem_setOf_eq, mem_compl_iff, mem_Icc, not_and_or, not_le, abs_lt, not_lt]
      constructor
      · intro h
        rcases le_or_gt 0 s with hs | hs
        · exact Or.inr (by rw [abs_of_nonneg hs] at h; exact h)
        · exact Or.inl (by rw [abs_of_neg hs] at h; linarith)
      · rintro (h | h)
        · have : |s| = -s := by
            rw [abs_of_neg (by linarith)]
          linarith [le_abs_self s, abs_nonneg s, neg_abs_le s]
        · linarith [le_abs_self s, abs_nonneg s]
    have h := integral_add_compl (f := fun s : ℝ => ‖phiStar (s : ℂ)‖)
      (measurableSet_Icc (a := -(N : ℝ)) (b := (N : ℝ))) phiStar_norm_integrable
    rw [phiStar_norm_integral] at h
    rw [hset]
    linarith
  simp only [hcompl]
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub hT
  simpa using this

/-- The tail `{|s| > R}` is the complement of `[-R, R]`. -/
lemma tail_set_eq (R : ℝ) : {s : ℝ | R < |s|} = (Icc (-R) R)ᶜ := by
  ext s
  simp only [mem_setOf_eq, mem_compl_iff, mem_Icc, not_and_or, not_le]
  constructor
  · intro h
    rcases le_or_gt 0 s with hs | hs
    · exact Or.inr (by rw [abs_of_nonneg hs] at h; exact h)
    · exact Or.inl (by rw [abs_of_neg hs] at h; linarith)
  · rintro (h | h)
    · linarith [neg_abs_le s, le_abs_self s]
    · linarith [le_abs_self s]

/-- Absolute difference of two set integrals of norms is bounded by the set integral of the difference. -/
lemma abs_setIntegral_norm_sub_le {f φ : ℝ → ℂ} {S : Set ℝ}
    (hf : IntegrableOn (fun s => ‖f s‖) S) (hφ : IntegrableOn (fun s => ‖φ s‖) S)
    (hd : IntegrableOn (fun s => ‖f s - φ s‖) S) :
    |(∫ s in S, ‖f s‖) - ∫ s in S, ‖φ s‖| ≤ ∫ s in S, ‖f s - φ s‖ := by
  have h1 : ∫ s in S, (‖f s‖ - ‖φ s‖) ≤ ∫ s in S, ‖f s - φ s‖ :=
    integral_mono (hf.sub hφ) hd (fun s => by linarith [norm_sub_norm_le (f s) (φ s)])
  have h2 : ∫ s in S, (‖φ s‖ - ‖f s‖) ≤ ∫ s in S, ‖f s - φ s‖ :=
    integral_mono (hφ.sub hf) hd (fun s => by
      have := norm_sub_norm_le (φ s) (f s)
      rw [norm_sub_rev (φ s) (f s)] at this
      linarith)
  rw [integral_sub hf hφ] at h1
  rw [integral_sub hφ hf] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `Φ_c - Φ_*` is integrable on the line once `Φ_c` is. -/
lemma fullLine_sub_norm_integrable {src : ShiftSource} {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : TestClass src (c / 12) g) (hint : Integrable (fun s : ℝ => ‖fullLineSrc src c g s‖)) :
    Integrable (fun s : ℝ => ‖fullLineSrc src c g s - phiStar (s : ℂ)‖) := by
  have hφm : Measurable (fun s : ℝ => phiStar (s : ℂ)) :=
    (differentiable_phiStar.continuous.comp Complex.continuous_ofReal).measurable
  have hFm : Measurable (fun s : ℝ => fullLineSrc src c g s - phiStar (s : ℂ)) :=
    (measurable_fullLineSrc hc hg).sub hφm
  exact Integrable.mono' (hint.add phiStar_norm_integrable) hFm.norm.aestronglyMeasurable
    (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact norm_sub_le _ _)

/-- The Airy profile has tails below any positive level at some positive real radius. -/
lemma phiStar_tail_real {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∫ s in {s : ℝ | R < |s|}, ‖phiStar (s : ℂ)‖ < η := by
  obtain ⟨N, hN1, hN2⟩ := ((phiStar_tail_nat.eventually (gt_mem_nhds hη)).and
    (eventually_ge_atTop 1)).exists
  refine ⟨(N : ℝ), ?_, hN1⟩
  exact_mod_cast (show 0 < N from hN2)

/-- **Tail estimate at a fixed charge.** For `Φ_c` with unit `L¹` norm and the Airy profile, the tail of `|Φ_c|`
is at most the Airy tail plus the window error, and the full-line error is at most twice each. -/
lemma fullLine_tail_bound {src : ShiftSource} {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : TestClass src (c / 12) g) (hV : ∀ t : ℝ, 0 ≤ t → 0 ≤ src.cardyV (c / 12) t)
    (hM : 0 < src.cardyNorm (c / 12) g) (R : ℝ) :
    (∫ s in {s : ℝ | R < |s|}, ‖fullLineSrc src c g s‖) ≤
        (∫ s in {s : ℝ | R < |s|}, ‖phiStar (s : ℂ)‖) +
          ∫ s in Icc (-R) R, ‖fullLineSrc src c g s - phiStar (s : ℂ)‖ ∧
      (∫ s : ℝ, ‖fullLineSrc src c g s - phiStar (s : ℂ)‖) ≤
        2 * (∫ s in Icc (-R) R, ‖fullLineSrc src c g s - phiStar (s : ℂ)‖) +
          2 * (∫ s in {s : ℝ | R < |s|}, ‖phiStar (s : ℂ)‖) := by
  have hmass := fullLineSrc_integral_norm src hc hg hV hM
  have hfi : Integrable (fun s : ℝ => ‖fullLineSrc src c g s‖) :=
    Integrable.of_integral_ne_zero (by rw [hmass]; norm_num)
  have hdi := fullLine_sub_norm_integrable hc hg hfi
  have hφi := phiStar_norm_integrable
  rw [tail_set_eq R]
  set A := ∫ s in Icc (-R) R, ‖fullLineSrc src c g s - phiStar (s : ℂ)‖ with hA
  have hS := abs_setIntegral_norm_sub_le (S := Icc (-R) R) hfi.integrableOn hφi.integrableOn hdi.integrableOn
  rw [← hA] at hS
  have hI : MeasurableSet (Icc (-R) R) := measurableSet_Icc
  have hfs := integral_add_compl (s := Icc (-R) R) (f := fun s : ℝ => ‖fullLineSrc src c g s‖) hI hfi
  have hφs := integral_add_compl (s := Icc (-R) R) (f := fun s : ℝ => ‖phiStar (s : ℂ)‖) hI hφi
  have hds := integral_add_compl (s := Icc (-R) R)
    (f := fun s : ℝ => ‖fullLineSrc src c g s - phiStar (s : ℂ)‖) hI hdi
  rw [hmass] at hfs
  rw [phiStar_norm_integral] at hφs
  have hFb : (∫ s in (Icc (-R) R)ᶜ, ‖fullLineSrc src c g s - phiStar (s : ℂ)‖) ≤
      (∫ s in (Icc (-R) R)ᶜ, ‖fullLineSrc src c g s‖) + ∫ s in (Icc (-R) R)ᶜ, ‖phiStar (s : ℂ)‖ := by
    rw [← integral_add hfi.integrableOn hφi.integrableOn]
    exact integral_mono hdi.integrableOn (hfi.integrableOn.add hφi.integrableOn)
      (fun s => norm_sub_le _ _)
  have hS' := abs_le.mp hS
  constructor
  · linarith [hS'.1, hS'.2]
  · linarith [hS'.1, hS'.2]


/-- **`(R2)` for common sources, full line** (`rigidity.tex`, Theorem R `(R2)`). Under the hypotheses of
`rig_R2_src` (weakly feasible tests `g_n` at `c_n → ∞`, with `Att`), the full-line normalised profile of
`bl:T`, `Φ_{c_n}` (`fullLineSrc`, unit `L¹` norm), satisfies
* `∫_ℝ |Φ_{c_n} - Φ_*| → 0`, with `Φ_* = phiStar` the Airy profile;
* no escaping mass: for each `ε` a radius `R` with `∫_{|s|>R} |Φ_{c_n}| < ε` eventually (`lim_R limsup_n = 0`).
Scope: the statement is for `fullLineSrc` with the profile normalised by `M[g_n]` (the `bl:T` normalisation); the
chart window clause of `rig_R2_src` is the special case `Icc`-restriction. Proof: `fullLineSrc_L1_Icc` on `[-R,R]`
(change of variables along the Langer reparametrisation) and the tail estimate `fullLine_tail_bound`, with
`∫|Φ_c| = 1` and `∫|Φ_*| = 1`. -/
theorem rig_R2_full_src (C : CommonSource) (Q : LemmaQSrcData C)
    {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} (hc : Tendsto c atTop atTop)
    (hwf : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ C.src.IsWeaklyFeasible (c n / 12) T (g n))
    (hAtt : Tendsto (fun n => (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 Aopt)) :
    Tendsto (fun n => ∫ s : ℝ, ‖fullLineSrc C.src (c n) (g n) s - phiStar (s : ℂ)‖) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
      ∫ s in {s : ℝ | R < |s|}, ‖fullLineSrc C.src (c n) (g n) s‖ < ε) := by
  obtain ⟨cg, Cg, κg, -, -, hgood⟩ := lemmaQSrc_part1_uniform Q
  have hF := (rig_R1_src C hc hwf hAtt).2.2.1
  have hgE : ∀ᶠ n in atTop, TestClass C.src (c n / 12) (g n) := by
    filter_upwards [hwf] with n hn
    obtain ⟨T, -, hT⟩ := hn
    exact hT.1
  have hcpos : ∀ᶠ n in atTop, 0 < c n := hc.eventually (eventually_gt_atTop 0)
  have hMpos : ∀ᶠ n in atTop, 0 < C.src.cardyNorm (c n / 12) (g n) := by
    filter_upwards [hwf, hc.eventually (eventually_ge_atTop cg)] with n hn hcn
    obtain ⟨T, -, hT⟩ := hn
    exact (hgood hcn hT).1
  have hVnn : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → 0 ≤ C.src.cardyV (c n / 12) t := by
    filter_upwards [hc.eventually (eventually_ge_atTop (12 * C.a₀))] with n hn t ht
    exact (C.at_ (by linarith : C.a₀ ≤ c n / 12)).nonneg_V ht
  have hint : ∀ᶠ n in atTop, Integrable (fun s : ℝ => ‖fullLineSrc C.src (c n) (g n) s‖) := by
    filter_upwards [hcpos, hgE, hVnn, hMpos] with n h1 h2 h3 h4
    refine Integrable.of_integral_ne_zero ?_
    rw [fullLineSrc_integral_norm C.src h1 h2 h3 h4]
    norm_num
  have hA : ∀ R : ℝ, 0 < R → Tendsto (fun n => ∫ s in Icc (-R) R,
      ‖fullLineSrc C.src (c n) (g n) s - phiStar (s : ℂ)‖) atTop (𝓝 0) :=
    fun R hR => fullLineSrc_L1_Icc hc hF hgE hint hR
  -- the tail estimate, eventually in `n`, at a fixed radius
  have htail : ∀ R : ℝ, ∀ᶠ n in atTop,
      (∫ s in {s : ℝ | R < |s|}, ‖fullLineSrc C.src (c n) (g n) s‖) ≤
          (∫ s in {s : ℝ | R < |s|}, ‖phiStar (s : ℂ)‖) +
            ∫ s in Icc (-R) R, ‖fullLineSrc C.src (c n) (g n) s - phiStar (s : ℂ)‖ ∧
        (∫ s : ℝ, ‖fullLineSrc C.src (c n) (g n) s - phiStar (s : ℂ)‖) ≤
          2 * (∫ s in Icc (-R) R, ‖fullLineSrc C.src (c n) (g n) s - phiStar (s : ℂ)‖) +
            2 * (∫ s in {s : ℝ | R < |s|}, ‖phiStar (s : ℂ)‖) := by
    intro R
    filter_upwards [hcpos, hgE, hVnn, hMpos] with n h1 h2 h3 h4
    exact fullLine_tail_bound h1 h2 h3 h4 R
  constructor
  · refine Metric.tendsto_nhds.mpr fun η hη => ?_
    obtain ⟨R, hR, hτ⟩ := phiStar_tail_real (show 0 < η / 4 by positivity)
    have hAR := (hA R hR).eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))
    filter_upwards [htail R, hAR] with n hn hAn
    obtain ⟨-, h2⟩ := hn
    have hnn : 0 ≤ ∫ s : ℝ, ‖fullLineSrc C.src (c n) (g n) s - phiStar (s : ℂ)‖ :=
      integral_nonneg fun s => norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  · intro ε hε
    obtain ⟨R, hR, hτ⟩ := phiStar_tail_real (show 0 < ε / 2 by positivity)
    have hAR := (hA R hR).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
    refine ⟨R, hR, ?_⟩
    filter_upwards [htail R, hAR] with n hn hAn
    linarith [hn.1]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.rig_R2_full_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.rig_R2_full_src

end FormalResearch.ModularBootstrap.Mixtures
