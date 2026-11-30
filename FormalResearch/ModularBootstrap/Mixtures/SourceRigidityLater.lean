module

public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidityChart
public import FormalResearch.ModularBootstrap.Duality.Primal.ClusterCharts

/-!
# Theorem R, `(R3)(ii)` at the later nodes: one real double zero or a conjugate pair (`rigidity.tex`, Theorem R (R3))

For `k ≥ 2` and the chart blow-up `Φ_n = psiS (psiTildeSrc C.src) (c n) (g n)` of `bl:norm` (as in
`rig_R3_src`), the zeros of `Φ_n` in `ball (sNode k) r` (counted with multiplicity, total `2` eventually) are
either one real zero of order `2` (the unique zero in the ball), or a pair `z, conj z` of non-real simple zeros
(the unique zeros in the ball).  `rig_R3_src_later_alt` states this.

Route (the one of `rigidity.tex` Theorem R (R3)(ii) as sharpened in the brief): conjugation symmetry
(`conj_symm_of_real_axis`) gives the pair in the non-real case; in the real case the zero has even order because
`Φ_n` is real and non-negative on a real interval around it: on the real axis `Φ_n(x) = β·(positive)·g_n(Δ(-βx))`
(`psiTildeSrc_re_ofReal`), and `g_n ≥ 0` at `Δ(-βx)` as soon as `Δ(-βx) > leastThreshold(g_n)`, which holds
uniformly for `x ∈ [sNode k - h, sNode k + h]`, `h = (sNode k - s1)/2 > 0` (`delta_gt_leastThreshold`, from the
linear chart estimate `virasoroDeltaChart_sub_linear` and `hAtt`).  The even order then follows from the sign
argument `realZero_even_order` (a copy of the private lemma `even_analyticOrderNatAt_of_nonneg_real` of
`Rigidity/AiryRigidity`, kept private there; the copy is the same statement and proof).

* `sum_orderNat_le_zeroCount`: the multiplicities of a finite set of zeros in the disc sum to at most `zeroCount`.
* `orderNat_pos_of_zero`: a zero in the disc has order `≥ 1`.
* `nonneg_of_leastThreshold_lt`, `delta_gt_leastThreshold`: the ray above the least threshold.
* `rig_R3_src_later_alt`: the `(R3)(ii)` alternative.

Scope: the statement is for the chart blow-up of `rig_R3_src` (a `CommonSource`, positive finite mixtures and
dominated sources through their `CommonSource`).  Lemmas are proved; no hypothesis beyond those of `rig_R3_src`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open Crossing WeightAxioms ConcreteBootstrap PoissonJensen TipFront FixedWeightTip
open FormalResearch.ModularBootstrap FormalResearch.ArgPrinciple FormalResearch.Special
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Blowup
  FormalResearch.SignUncertainty

/-- The multiplicities of a finite set of zeros in the disc `ball c r` sum to at most `zeroCount` (`f ≠ 0` on the
circle). -/
lemma sum_orderNat_le_zeroCount {f : ℂ → ℂ} {c : ℂ} {r R : ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) (hr : 0 < r) (hrR : r < R)
    (hsph : ∀ z ∈ sphere c r, f z ≠ 0) (F : Finset ℂ) (hF : ∀ z ∈ F, z ∈ ball c r ∧ f z = 0) :
    ∑ z ∈ F, analyticOrderNatAt f z ≤ zeroCount f c r := by
  obtain ⟨hw, hfw⟩ := exists_nonzero_of_sphere hr hrR hsph
  have hfin := support_orderNat_finite hf hw hfw hrR
  have h1 : zeroCount f c r = ∑ z ∈ hfin.toFinset, analyticOrderNatAt f z := by
    unfold zeroCount; rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [h1]
  refine Finset.sum_le_sum_of_subset ?_
  intro z hz
  obtain ⟨hzb, hfz⟩ := hF z hz
  exact hfin.mem_toFinset.mpr
    ⟨hzb, (orderNat_ne_zero_iff hf hw hfw (ball_subset_ball hrR.le hzb)).mpr hfz⟩

/-- A zero of `f` in the disc `ball c r` has analytic order at least one. -/
lemma orderNat_pos_of_zero {f : ℂ → ℂ} {c : ℂ} {r R : ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) (hr : 0 < r) (hrR : r < R)
    (hsph : ∀ z ∈ sphere c r, f z ≠ 0) {z : ℂ} (hz : z ∈ ball c r) (hfz : f z = 0) :
    1 ≤ analyticOrderNatAt f z := by
  obtain ⟨hw, hfw⟩ := exists_nonzero_of_sphere hr hrR hsph
  exact Nat.pos_of_ne_zero ((orderNat_ne_zero_iff hf hw hfw (ball_subset_ball hrR.le hz)).mpr hfz)

/-- Sign argument: a real zero `x₀` of a function that is holomorphic on a disc about it, real on a real interval
around `x₀` and non-negative there, has even order `≥ 2`.  (Copy of the private lemma
`even_analyticOrderNatAt_of_nonneg_real` of `Rigidity/AiryRigidity`.) -/
lemma realZero_even_order {g : ℂ → ℂ} {x₀ R δ : ℝ}
    (hg : DifferentiableOn ℂ g (ball (x₀ : ℂ) R)) (hR : 0 < R) (hδ : 0 < δ)
    (hne : ∃ w ∈ ball (x₀ : ℂ) R, g w ≠ 0)
    (hreal : ∀ x : ℝ, |x - x₀| < δ → (g (x : ℂ)).im = 0)
    (hnn : ∀ x : ℝ, |x - x₀| < δ → 0 ≤ (g (x : ℂ)).re) (hz : g (x₀ : ℂ) = 0) :
    Even (analyticOrderNatAt g (x₀ : ℂ)) ∧ 2 ≤ analyticOrderNatAt g (x₀ : ℂ) := by
  have han := (hg.analyticOnNhd isOpen_ball) (x₀ : ℂ) (mem_ball_self hR)
  obtain ⟨w, hw, hgw⟩ := hne
  have hfin_ord := order_ne_top hg hw hgw (mem_ball_self hR)
  obtain ⟨h, hh_an, hh0, hgh⟩ := han.analyticOrderAt_ne_top.mp hfin_ord
  set m := analyticOrderNatAt g (x₀ : ℂ)
  have hm_pos : 1 ≤ m := by
    have hnz := han.analyticOrderAt_ne_zero.mpr hz
    have : m ≠ 0 := fun h0 => hnz ((ENat.toNat_eq_zero.mp h0).resolve_right hfin_ord)
    omega
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hgh
  have hh_cont := hh_an.continuousAt
  let ρ := min δ ε
  have hρ : 0 < ρ := lt_min hδ hε
  have hh_re_pos : 0 ≤ (h (x₀ : ℂ)).re ∧ (h (x₀ : ℂ)).im = 0 := by
    have hseq : Tendsto (fun k : ℕ => x₀ + ρ / (k + 2 : ℝ)) atTop (nhds x₀) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    have hcomp := hh_cont.tendsto.comp (Complex.continuous_ofReal.tendsto x₀ |>.comp hseq)
    have hval : ∀ k : ℕ, 0 ≤ (h ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ)).re ∧
        (h ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ)).im = 0 := fun k => by
      have hk_pos : 0 < ρ / (k + 2 : ℝ) := div_pos hρ (by positivity)
      have hdist : |x₀ + ρ / (k + 2 : ℝ) - x₀| < ρ := by
        simpa [abs_of_pos hk_pos] using (div_lt_iff₀ (by positivity : (0 : ℝ) < k + 2)).mpr (by nlinarith)
      have hm1 : ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) ∈ ball (x₀ : ℂ) ε := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hdist.trans_le (min_le_right _ _)
      have heq : g ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) =
          (((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) - (x₀ : ℂ)) ^ m * h ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) := by
        simpa [smul_eq_mul] using hball hm1
      have hpow_pos : 0 < (ρ / (k + 2 : ℝ)) ^ m := pow_pos hk_pos m
      have hpow_c : (((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) - (x₀ : ℂ)) ^ m =
          (((ρ / (k + 2 : ℝ)) ^ m : ℝ) : ℂ) := by push_cast; ring
      rw [hpow_c] at heq
      have hne_c : (((ρ / (k + 2 : ℝ)) ^ m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpow_pos.ne'
      have hdiv : h ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) =
          g ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) / (((ρ / (k + 2 : ℝ)) ^ m : ℝ) : ℂ) := by
        rw [heq]; field_simp
      rw [hdiv]
      have him : (g ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ)).im = 0 :=
        hreal _ (hdist.trans_le (min_le_left _ _))
      have hgcast : g ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ) =
          ((g ((x₀ + ρ / (k + 2 : ℝ) : ℝ) : ℂ)).re : ℂ) :=
        Complex.ext (by simp) (by simpa using him)
      rw [hgcast, ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨div_nonneg (hnn _ (hdist.trans_le (min_le_left _ _))) hpow_pos.le, rfl⟩
    exact ⟨ge_of_tendsto (Complex.continuous_re.tendsto _ |>.comp hcomp) (Eventually.of_forall fun k => (hval k).1),
      tendsto_nhds_unique (Complex.continuous_im.tendsto _ |>.comp hcomp)
        (tendsto_const_nhds.congr fun k => (hval k).2.symm)⟩
  have hh_re_strict : 0 < (h (x₀ : ℂ)).re :=
    lt_of_le_of_ne hh_re_pos.1 fun h0 => hh0 (Complex.ext h0.symm hh_re_pos.2)
  have heven : Even m := by
    by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨ε', hε', hball'⟩ := Metric.mem_nhds_iff.mp
      ((Complex.continuous_re.continuousAt.comp hh_cont).eventually (Ioi_mem_nhds hh_re_strict))
    let η := min (ρ / 2) (ε' / 2)
    have hη_pos : 0 < η := by positivity
    have hdist_ρ : |(x₀ - η) - x₀| < ρ := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hdist_ε' : |(x₀ - η) - x₀| < ε' := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have heq : g ((x₀ - η : ℝ) : ℂ) = (((x₀ - η : ℝ) : ℂ) - (x₀ : ℂ)) ^ m * h ((x₀ - η : ℝ) : ℂ) := by
      have heq0 := hball (by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hdist_ρ.trans_le (min_le_right _ _))
      change g ((x₀ - η : ℝ) : ℂ) = (((x₀ - η : ℝ) : ℂ) - (x₀ : ℂ)) ^ m • h ((x₀ - η : ℝ) : ℂ) at heq0
      rw [smul_eq_mul] at heq0
      exact heq0
    rw [show (((x₀ - η : ℝ) : ℂ) - (x₀ : ℂ)) ^ m = ((((-η) ^ m : ℝ)) : ℂ) by push_cast; ring] at heq
    have hre_g : (g ((x₀ - η : ℝ) : ℂ)).re = (-η) ^ m * (h ((x₀ - η : ℝ) : ℂ)).re := by
      rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hpow_neg : (-η) ^ m < 0 := hodd.pow_neg_iff.mpr (by linarith)
    have hhpos : 0 < (h ((x₀ - η : ℝ) : ℂ)).re := hball' (by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hdist_ε')
    have hgnn := hnn _ (hdist_ρ.trans_le (min_le_left _ _))
    have hgre_neg : (g ((x₀ - η : ℝ) : ℂ)).re < 0 := by
      rw [hre_g]; exact mul_neg_of_neg_of_pos hpow_neg hhpos
    linarith
  obtain ⟨t, ht⟩ := heven; exact ⟨⟨t, ht⟩, by omega⟩


/-- Above the least threshold, a function that is non-negative on a ray is non-negative. -/
lemma nonneg_of_leastThreshold_lt {g : ℝ → ℝ} (hS : ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → 0 ≤ g t)
    {t : ℝ} (ht : leastThreshold g < t) : 0 ≤ g t := by
  obtain ⟨T0, hT0, hT0g⟩ := hS
  have hne : {T : ℝ | 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → 0 ≤ g t}.Nonempty := ⟨T0, hT0, hT0g⟩
  unfold leastThreshold at ht
  obtain ⟨T, ⟨-, hTg⟩, hlt⟩ := exists_lt_of_csInf_lt hne ht
  exact hTg t hlt.le

/-- Uniform ray estimate: for `s1 < a ≤ b`, eventually `leastThreshold (g n) < Δ_{c n}(-β x)` for all `x ∈ [a,b]`.
The chart `Δ` is linear to order `c^{-1/3}` (`virasoroDeltaChart_sub_linear`), with slope `cStar β = 2ξ_*/3`, and
`leastThreshold (g n) = ξ̄ c + (Aopt + o(1)) c^{1/3}` by `hAtt`; the gap is `(2/3)ε c^{1/3} - O(c^{-1/3})`, with
`ε = cStar β (a - s1) > 0`. -/
lemma delta_gt_leastThreshold {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) {g : ℕ → ℝ → ℝ}
    (hS : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → 0 ≤ g n t)
    (hAtt : Tendsto (fun n => (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 Aopt))
    {a b : ℝ} (ha : s1 < a) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc a b, leastThreshold (g n) < virasoroDeltaChart (c n) (-(betaTip * x)) := by
  have hβ : 0 < betaTip := betaTip_pos
  have hK : 0 < cStar := cStar_pos
  have hKβ : 0 < cStar * betaTip := mul_pos hK hβ
  set ε : ℝ := cStar * betaTip * (a - s1) with hε_def
  have hε : 0 < ε := mul_pos hKβ (by linarith)
  have hAopt : cStar * betaTip * s1 = Aopt := by
    unfold Aopt
    rw [abs_of_neg (airyZero_neg 1)]
    have h1 : -betaTip * s1 = airyZero 1 := neg_betaTip_mul_s1
    linear_combination (-cStar) * h1
  have hca : cStar * betaTip * a = Aopt + ε := by rw [hε_def]; linear_combination hAopt
  set M : ℝ := |a| + |b| with hM_def
  have hM : ∀ x ∈ Icc a b, |x| ≤ M := fun x hx => by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b, hx.1, hx.2]
  set E : ℝ := virasoroCXi * (betaTip * M) ^ 2 with hE_def
  have hAtt' : ∀ᶠ n in atTop, (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) < Aopt + ε / 3 :=
    (tendsto_order.1 hAtt).2 _ (by linarith)
  have hq_tend : Tendsto (fun n => c n ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hc
  have hq : ∀ᶠ n in atTop, 3 * E < 2 * ε * c n ^ ((2 : ℝ) / 3) := by
    filter_upwards [hq_tend.eventually_gt_atTop (3 * E / (2 * ε))] with n hn
    have h2 : 0 < 2 * ε := by positivity
    rw [div_lt_iff₀ h2] at hn
    linarith
  have hAC : ∀ᶠ n in atTop, betaTip * M ≤ virasoroAC (c n) ^ 2 :=
    (virasoroAC_sq_tendsto.comp hc).eventually_ge_atTop _
  filter_upwards [hAtt', hS, hc.eventually (eventually_gt_atTop 0), hq, hAC] with n hAn hSn hcn hqn hACn
  intro x hx
  have hxM : |x| ≤ M := hM x hx
  have hu : |-(betaTip * x)| ≤ virasoroAC (c n) ^ 2 := by
    rw [abs_neg, abs_mul, abs_of_pos hβ]
    exact (mul_le_mul_of_nonneg_left hxM hβ.le).trans hACn
  have hlin := FixedWeight.virasoroDeltaChart_sub_linear hcn hu
  set p : ℝ := c n ^ ((1 : ℝ) / 3) with hp_def
  have hp : 0 < p := Real.rpow_pos_of_pos hcn _
  have hpp : p * p = c n ^ ((2 : ℝ) / 3) := by
    rw [hp_def, ← Real.rpow_add hcn]; norm_num
  have hneg : c n ^ (-(1 / 3 : ℝ)) = p⁻¹ := by
    rw [Real.rpow_neg hcn.le]
  rw [hneg] at hlin
  have hsq : (-(betaTip * x)) ^ 2 ≤ (betaTip * M) ^ 2 := by
    have e : (-(betaTip * x)) ^ 2 = betaTip ^ 2 * x ^ 2 := by ring
    rw [e, show (betaTip * M) ^ 2 = betaTip ^ 2 * M ^ 2 by ring]
    have hx2 : x ^ 2 ≤ M ^ 2 := by
      have := sq_abs x; nlinarith [abs_nonneg x]
    exact mul_le_mul_of_nonneg_left hx2 (sq_nonneg _)
  have hErr : virasoroCXi * (-(betaTip * x)) ^ 2 * p⁻¹ ≤ E * p⁻¹ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq virasoroCXi_nn) (inv_nonneg.2 hp.le)
  have hkey : E * p⁻¹ < 2 / 3 * (ε * p) := by
    have e1 : E * p⁻¹ = E / p := by ring
    rw [e1, div_lt_iff₀ hp]
    have e2 : 2 / 3 * (ε * p) * p = 2 / 3 * ε * (p * p) := by ring
    rw [e2, hpp]
    linarith
  have hxa : cStar * betaTip * a ≤ cStar * betaTip * x :=
    mul_le_mul_of_nonneg_left hx.1 hKβ.le
  have hdrift : cStar * betaTip * a * p ≤ cStar * betaTip * x * p :=
    mul_le_mul_of_nonneg_right hxa hp.le
  have hLt := (div_lt_iff₀ hp).1 hAn
  have hlin' := (abs_le.1 hlin).1
  have hX : cStar * -(betaTip * x) * p = -(cStar * betaTip * x * p) := by ring
  have hY : (Aopt + ε) * p = Aopt * p + ε * p := by ring
  have hZ : (Aopt + ε / 3) * p = Aopt * p + 1 / 3 * (ε * p) := by ring
  have hca' : cStar * betaTip * a * p = (Aopt + ε) * p := by rw [hca]
  have hLt' := hLt
  rw [hZ] at hLt'
  linarith [hlin', hErr, hkey, hdrift, hca', hY, hX, hLt']


/-- **`(R3)(ii)` alternative at the later nodes**, chart variable (`rigidity.tex`, Theorem R (R3)(ii)), for a
`CommonSource` under the hypotheses of `rig_R3_src`.  For `k ≥ 2` and all small `r > 0`, eventually in `n`, the
zeros of the chart blow-up `Φ_n` in `ball (sNode k) r` are, with multiplicity, exactly two, and either
(a) one real zero of order `2`, the only zero in the ball; or
(b) a non-real pair `z, conj z` of simple zeros, the only zeros in the ball. -/
theorem rig_R3_src_later_alt (C : CommonSource) (Q : LemmaQSrcData C)
    {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} (hc : Tendsto c atTop atTop)
    (hwf : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ C.src.IsWeaklyFeasible (c n / 12) T (g n))
    (hAtt : Tendsto (fun n => (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 Aopt))
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ r0 > 0, ∀ r : ℝ, 0 < r → r ≤ r0 → ∀ᶠ n in atTop,
      zeroCount (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (sNode k : ℂ) r = 2 ∧
      ((∃ z ∈ ball (sNode k : ℂ) r, psiS (psiTildeSrc C.src) (c n) (g n) z = 0 ∧ z.im = 0 ∧
          analyticOrderNatAt (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) z = 2 ∧
          ∀ w ∈ ball (sNode k : ℂ) r, psiS (psiTildeSrc C.src) (c n) (g n) w = 0 → w = z) ∨
       (∃ z ∈ ball (sNode k : ℂ) r, z.im ≠ 0 ∧ psiS (psiTildeSrc C.src) (c n) (g n) z = 0 ∧
          starRingEnd ℂ z ∈ ball (sNode k : ℂ) r ∧
          psiS (psiTildeSrc C.src) (c n) (g n) (starRingEnd ℂ z) = 0 ∧
          analyticOrderNatAt (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) z = 1 ∧
          analyticOrderNatAt (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (starRingEnd ℂ z) = 1 ∧
          ∀ w ∈ ball (sNode k : ℂ) r, psiS (psiTildeSrc C.src) (c n) (g n) w = 0 →
            w = z ∨ w = starRingEnd ℂ z)) := by
  have hF : TendstoLocallyUniformlyOn (fun n (s : ℂ) => psiS (psiTildeSrc C.src) (c n) (g n) s) phiStar
      atTop univ := (rig_R1_src C hc hwf hAtt).2.2.1
  have hFd : ∀ R : ℝ, ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (ball (0 : ℂ) R) :=
    fun R => psiS_differentiableOn_ball C Q hc hwf R
  have hnode : phiStar (sNode k : ℂ) = 0 := (phiStar_eq_zero_iff _).mpr ⟨k, by omega, rfl⟩
  obtain ⟨ρ, hρ, hcnt⟩ := zeroCount_eventually_of_node
    (F := fun n (s : ℂ) => psiS (psiTildeSrc C.src) (c n) (g n) s) hF hFd hnode
  have hsk : s1 < sNode k := s1_lt_sNode hk
  set h : ℝ := (sNode k - s1) / 2 with hh_def
  have hh : 0 < h := by rw [hh_def]; linarith
  set M0 : ℝ := |sNode k| + h + 1 with hM0_def
  have hS : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → 0 ≤ g n t := by
    filter_upwards [hwf] with n hn
    obtain ⟨T, hT0, hTw⟩ := hn
    exact ⟨T, hT0, hTw.2.2.2⟩
  have hunif := delta_gt_leastThreshold hc hS hAtt (a := sNode k - h) (b := sNode k + h)
    (by rw [hh_def]; linarith)
  have hvir : ∀ᶠ n in atTop, betaTip * M0 ≤ virasoroAC (c n) ^ 2 :=
    (virasoroAC_sq_tendsto.comp hc).eventually_ge_atTop _
  have hcA : ∀ᶠ n in atTop, C.a₀ ≤ c n / 12 := by
    filter_upwards [hc.eventually_ge_atTop (12 * C.a₀)] with n hn
    linarith
  refine ⟨min (min 1 (ρ / 2)) (min (h / 2) (1 / 4)),
    lt_min (lt_min one_pos (by linarith)) (lt_min (by linarith) (by norm_num)), fun r hr hr0 => ?_⟩
  have hr1 : r ≤ 1 / 4 := hr0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrρ : r < ρ := by
    have := hr0.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hrh : r ≤ h / 2 := hr0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr1' : r < 1 := by linarith
  filter_upwards [hcnt r hr hrρ, hFd (|sNode k| + 3 + h), hunif, hwf, hvir, hcA,
    hc.eventually (eventually_gt_atTop 0)] with n hn hdn hun hwn hvn hcAn hcpos
  obtain ⟨hcount, hsph⟩ := hn
  have hord2 : analyticOrderNatAt phiStar (sNode k : ℂ) = 2 := analyticOrderNatAt_phiStar_sNode hk
  have hcount2 : zeroCount (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (sNode k : ℂ) r = 2 := by
    have := hcount; simp only [hord2] at this; exact this
  have hsph' : ∀ z ∈ sphere (sNode k : ℂ) r, psiS (psiTildeSrc C.src) (c n) (g n) z ≠ 0 := hsph
  have hdn1 : DifferentiableOn ℂ (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s)
      (ball (sNode k : ℂ) 1) :=
    hdn.mono ((ball_one_subset_ball_zero _).trans (ball_subset_ball (by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith)))
  obtain ⟨Tn, hTn0, hTnw⟩ := hwn
  -- realness of `Φ_n` on the real axis, and its sign on `[sNode k - h, sNode k + h]`
  have hreal_M : ∀ x : ℝ, |x| ≤ M0 → (psiS (psiTildeSrc C.src) (c n) (g n) (x : ℂ)).im = 0 := by
    intro x hx
    apply psiS_im_real_axis C hcpos hTnw.1
    exact (mul_le_mul_of_nonneg_left hx betaTip_pos.le).trans hvn
  have hre : ∀ x ∈ Icc (sNode k - h) (sNode k + h),
      0 ≤ (psiS (psiTildeSrc C.src) (c n) (g n) (x : ℂ)).re := by
    intro x hx
    have hxM : |x| ≤ M0 := by
      have h1 := abs_sub_abs_le_abs_sub x (sNode k)
      have h2 : |x - sNode k| ≤ h := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [hM0_def]; linarith
    have hΔ : leastThreshold (g n) < virasoroDeltaChart (c n) (-(betaTip * x)) := hun x hx
    have hu : |-(betaTip * x)| ≤ virasoroAC (c n) ^ 2 := by
      rw [abs_neg, abs_mul, abs_of_pos betaTip_pos]
      exact (mul_le_mul_of_nonneg_left hxM betaTip_pos.le).trans hvn
    have hΔ0 : 0 ≤ virasoroDeltaChart (c n) (-(betaTip * x)) := (leastThreshold_nonneg _).trans hΔ.le
    have e : psiS (psiTildeSrc C.src) (c n) (g n) (x : ℂ) =
        ((betaTip : ℝ) : ℂ) * psiTildeSrc C.src (c n) (g n) ((-(betaTip * x) : ℝ) : ℂ) := by
      unfold psiS
      congr 2
      push_cast
      ring
    rw [e, Complex.re_ofReal_mul, psiTildeSrc_re_ofReal C.src hcpos hTnw.1 hu]
    obtain ⟨C_d, -, hdb⟩ := FixedWeight.virasoroDeltaChart_deriv_abs_bounds
    have hB : 0 ≤ -deriv (virasoroDeltaChart (c n)) (-(betaTip * x)) :=
      le_trans (mul_nonneg (by linarith [cStar_pos]) (Real.rpow_nonneg hcpos.le _)) (hdb hcpos hu).1
    have hG : 0 ≤ g n (virasoroDeltaChart (c n) (-(betaTip * x))) :=
      nonneg_of_leastThreshold_lt ⟨Tn, hTn0, hTnw.2.2.2⟩ hΔ
    have hV : 0 ≤ C.src.cardyV (c n / 12) (virasoroDeltaChart (c n) (-(betaTip * x))) :=
      (C.at_ hcAn).nonneg_V hΔ0
    have hN : 0 ≤ (C.src.cardyNorm (c n / 12) (g n))⁻¹ := by
      refine inv_nonneg.2 ?_
      unfold ShiftSource.cardyNorm
      exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (abs_nonneg _) ((C.at_ hcAn).nonneg_V (Set.mem_Ioi.1 ht).le)
    exact mul_nonneg betaTip_pos.le (mul_nonneg (mul_nonneg hN hB) (mul_nonneg hG hV))
  have hreal_loc : ∀ x : ℝ, |x - sNode k| < 1 → (psiS (psiTildeSrc C.src) (c n) (g n) (x : ℂ)).im = 0 := by
    intro x hx
    apply hreal_M
    have h1 := abs_sub_abs_le_abs_sub x (sNode k)
    rw [hM0_def]
    linarith
  have hconj : ∀ z ∈ ball (sNode k : ℂ) 1,
      psiS (psiTildeSrc C.src) (c n) (g n) (starRingEnd ℂ z) =
        starRingEnd ℂ (psiS (psiTildeSrc C.src) (c n) (g n) z) :=
    conj_symm_of_real_axis (f := fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s)
      (x0 := sNode k) (R := 1) one_pos hdn1 hreal_loc
  have hdist : ∀ x : ℝ, (x : ℂ) ∈ ball (sNode k : ℂ) r ↔ |x - sNode k| < r := fun x => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨z0, hz0, hfz0⟩ := exists_zero_of_zeroCount_ne_zero hdn1 hr hr1' (by rw [hcount2]; norm_num)
  have hord_ge := fun z (hz : z ∈ ball (sNode k : ℂ) r) (hfz : psiS (psiTildeSrc C.src) (c n) (g n) z = 0) =>
    orderNat_pos_of_zero hdn1 hr hr1' hsph' hz hfz
  have hw_ex := exists_nonzero_of_sphere hr hr1' hsph'
  by_cases him : z0.im = 0
  · -- a real zero: even order by the sign argument, hence of order `2`
    have hz0eq : ((z0.re : ℝ) : ℂ) = z0 := Complex.ext (by simp) (by simp [him])
    have hx0 : |z0.re - sNode k| < r := (hdist z0.re).1 (by rw [hz0eq]; exact hz0)
    have hx0n : ‖((z0.re : ℝ) : ℂ)‖ ≤ |sNode k| + 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub z0.re (sNode k), hx0]
    have hdiff0 : DifferentiableOn ℂ (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s)
        (ball ((z0.re : ℝ) : ℂ) 1) :=
      hdn.mono ((ball_one_subset_ball_zero _).trans (ball_subset_ball (by
        linarith [hx0n, hh])))
    have hwmem : (sNode k : ℂ) + (r : ℂ) ∈ ball ((z0.re : ℝ) : ℂ) 1 := by
      obtain ⟨hl, hu⟩ := abs_lt.1 hx0
      rw [mem_ball, Complex.dist_eq, show (sNode k : ℂ) + (r : ℂ) - ((z0.re : ℝ) : ℂ) =
        ((sNode k + r - z0.re : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have hreal_nb : ∀ x : ℝ, |x - z0.re| < h / 2 → (psiS (psiTildeSrc C.src) (c n) (g n) (x : ℂ)).im = 0 := by
      intro x hx
      apply hreal_M
      have h1 := abs_sub_abs_le_abs_sub x (sNode k)
      have h3 := abs_sub_le x z0.re (sNode k)
      have h2 : |x - sNode k| ≤ h := by linarith
      rw [hM0_def]
      linarith
    have hIcc : ∀ x : ℝ, |x - z0.re| < h / 2 → x ∈ Icc (sNode k - h) (sNode k + h) := by
      intro x hx
      have h3 := abs_sub_le x z0.re (sNode k)
      have h2 : |x - sNode k| ≤ h := by linarith
      exact ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩
    have hre_nb : ∀ x : ℝ, |x - z0.re| < h / 2 → 0 ≤ (psiS (psiTildeSrc C.src) (c n) (g n) (x : ℂ)).re :=
      fun x hx => hre x (hIcc x hx)
    have hz0x : psiS (psiTildeSrc C.src) (c n) (g n) ((z0.re : ℝ) : ℂ) = 0 := by
      rw [hz0eq]; exact hfz0
    have hEv := realZero_even_order hdiff0 one_pos (by linarith) ⟨_, hwmem, hw_ex.2⟩ hreal_nb hre_nb hz0x
    rw [hz0eq] at hEv
    have hle := sum_orderNat_le_zeroCount hdn1 hr hr1' hsph' {z0} (by
      intro z hz
      rw [Finset.mem_singleton.1 hz]
      exact ⟨hz0, hfz0⟩)
    rw [Finset.sum_singleton, hcount2] at hle
    have hord : analyticOrderNatAt (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) z0 = 2 := by
      obtain ⟨m, hm⟩ := hEv.1
      have := hEv.2
      omega
    refine ⟨hcount2, Or.inl ⟨z0, hz0, hfz0, him, hord, ?_⟩⟩
    intro w hw hfw
    by_contra hne
    have hne' : z0 ≠ w := fun e => hne e.symm
    have hs := sum_orderNat_le_zeroCount hdn1 hr hr1' hsph' {z0, w} (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨hz0, hfz0⟩
      · rw [Finset.mem_singleton.1 hz]
        exact ⟨hw, hfw⟩)
    rw [Finset.sum_pair hne', hcount2, hord] at hs
    have := hord_ge w hw hfw
    omega
  · -- a non-real zero: its conjugate is a second zero, and the two are the only zeros
    have hwz : starRingEnd ℂ z0 ∈ ball (sNode k : ℂ) r := conj_mem_ball_of_real hz0
    have hz0b : z0 ∈ ball (sNode k : ℂ) 1 := ball_subset_ball hr1'.le hz0
    have hcz : psiS (psiTildeSrc C.src) (c n) (g n) (starRingEnd ℂ z0) = 0 := by
      rw [hconj z0 hz0b, hfz0, map_zero]
    have hne' : z0 ≠ starRingEnd ℂ z0 := by
      intro e
      apply him
      have h2 := congrArg Complex.im e
      rw [Complex.conj_im] at h2
      linarith
    have hp1 := hord_ge z0 hz0 hfz0
    have hp2 := hord_ge _ hwz hcz
    have hs := sum_orderNat_le_zeroCount hdn1 hr hr1' hsph' {z0, starRingEnd ℂ z0} (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨hz0, hfz0⟩
      · rw [Finset.mem_singleton.1 hz]
        exact ⟨hwz, hcz⟩)
    rw [Finset.sum_pair hne', hcount2] at hs
    refine ⟨hcount2, Or.inr ⟨z0, hz0, him, hfz0, hwz, hcz, by omega, by omega, ?_⟩⟩
    intro w hw hfw
    by_contra hcon
    push Not at hcon
    have hpw := hord_ge w hw hfw
    have hs3 := sum_orderNat_le_zeroCount hdn1 hr hr1' hsph' {z0, starRingEnd ℂ z0, w} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨hz0, hfz0⟩
      · exact ⟨hwz, hcz⟩
      · exact ⟨hw, hfw⟩)
    have hnot : z0 ∉ ({starRingEnd ℂ z0, w} : Finset ℂ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne', fun e => hcon.1 e.symm⟩
    rw [Finset.sum_insert hnot, Finset.sum_pair (fun e => hcon.2 e.symm), hcount2] at hs3
    omega


/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.rig_R3_src_later_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rig_R3_src_later_alt

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.delta_gt_leastThreshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms delta_gt_leastThreshold

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.realZero_even_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realZero_even_order

end FormalResearch.ModularBootstrap.Mixtures
