module

public import FormalResearch.SignUncertainty.OneProfileEnvelope
public import FormalResearch.SignUncertainty.AirySquareBound

/-!
# Attainment of `u_LP(S)` for Arbitrary Site Sets (`prop:ce-one-profile`, general `S`)

Source: `CFT/sign_uncertainty/paper/ce_shells.tex` (`prop:ce-one-profile`) and
`ce_airy_lp_proofs.tex` (`lem:airy-even-node-obstruction`, lines 790–793).

For any site set `S : Set ℝ` (not necessarily finite or closed):

* `airyULP_attained`: if `S` admits at least one weak witness at some cutoff `u₀`, then `airyULP S`
  is finite and attained (`∃ u : ℝ, airyULP S = (u : EReal) ∧ ∃ H, IsAiryWeakWitness S u H`).
* `airyULP_lt_of_no_witness_ge`: if no weak witness exists at any cutoff `v' ≥ v`, then
  `airyULP S < (v : EReal)` (automatic when infeasible since `airyULP S = ⊥`, and from attainment
  otherwise).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.SignUncertainty

open FormalResearch.Special FormalResearch.Montel

private lemma l1_pos_of_inAiryClass_ne {H : ℂ → ℂ} (hH : InAiryClass H)
    (hne : ∃ z : ℂ, H z ≠ 0) : 0 < ∫ x : ℝ, ‖H (x : ℂ)‖ := by
  have hreal_ne : ∃ x₀ : ℝ, H (x₀ : ℂ) ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨z₀, hz₀⟩ := hne
    exact hz₀ (eq_of_eq_on_real hH.1 (differentiable_const (0 : ℂ)) h z₀)
  obtain ⟨x₀, hx₀⟩ := hreal_ne
  have hg_cont : Continuous (fun x : ℝ => ‖H (x : ℂ)‖) :=
    (hH.1.continuous.comp Complex.continuous_ofReal).norm
  have hg_pos : 0 < ‖H (x₀ : ℂ)‖ := norm_pos_iff.mpr hx₀
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (‖H (x₀ : ℂ)‖ / 2)
    (by positivity)
  have hlow : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), ‖H (x₀ : ℂ)‖ / 2 ≤ ‖H (x : ℂ)‖ := by
    intro x hx
    have hdist : dist ‖H (x : ℂ)‖ ‖H (x₀ : ℂ)‖ < ‖H (x₀ : ℂ)‖ / 2 :=
      hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hx.1, hx.2])
    rw [Real.dist_eq, abs_lt] at hdist
    linarith only [hdist.1]
  have hmono := setIntegral_mono_on
    (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    hH.2.1.norm.integrableOn measurableSet_Ioo hlow
  have hval : ∫ _x in Ioo (x₀ - δ) (x₀ + δ), (‖H (x₀ : ℂ)‖ / 2 : ℝ) =
      (2 * δ) * (‖H (x₀ : ℂ)‖ / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith only [hδ])]
    ring
  have hle_tot := setIntegral_le_integral (s := Ioo (x₀ - δ) (x₀ + δ)) hH.2.1.norm
    (Eventually.of_forall fun _ => norm_nonneg _)
  have hpos_prod : 0 < (2 * δ) * (‖H (x₀ : ℂ)‖ / 2) := by positivity
  linarith only [hmono, hval, hle_tot, hpos_prod]

private lemma posPart_eq_abs_add_div_two_aux (a : ℝ) : max a 0 = (|a| + a) / 2 := by
  rcases le_or_gt 0 a with ha | ha
  · rw [max_eq_left ha, abs_of_nonneg ha]; ring
  · rw [max_eq_right ha.le, abs_of_neg ha]; ring

/-- **Attainment of `u_LP(S)` for an arbitrary site set `S : Set ℝ`** (`prop:ce-one-profile`):
whenever `{u : ℝ | ∃ H, IsAiryWeakWitness S u H}` is nonempty, it has a greatest element `u*`,
and `airyULP S = (u* : EReal)`. -/
theorem airyULP_attained (S : Set ℝ) (hne : ∃ u₀ : ℝ, ∃ H, IsAiryWeakWitness S u₀ H) :
    ∃ u : ℝ, airyULP S = (u : EReal) ∧ ∃ H, IsAiryWeakWitness S u H := by
  obtain ⟨u₀, hu₀_feas⟩ := hne
  let Fset : Set ℝ := {u : ℝ | ∃ H, IsAiryWeakWitness S u H}
  have hF_ne : Fset.Nonempty := ⟨u₀, hu₀_feas⟩
  have hF_bdd : BddAbove Fset := by
    refine ⟨airyZ 0, fun u hu => ?_⟩
    have hle : (u : EReal) ≤ airyULP S := le_iSup₂_of_le u hu le_rfl
    exact EReal.coe_le_coe_iff.mp (hle.trans (airyULP_le_airyZ_zero S))
  let uLP : ℝ := sSup Fset
  have huLP_eq : airyULP S = (uLP : EReal) := by
    refine le_antisymm ?_ ?_
    · exact iSup₂_le fun u hu => EReal.coe_le_coe_iff.mpr (le_csSup hF_bdd hu)
    · by_contra hlt
      push Not at hlt
      -- Since `airyULP S` is bounded above by `airyZ 0` and below by `u₀`, it is real.
      have hge_u0 : (u₀ : EReal) ≤ airyULP S := le_iSup₂_of_le u₀ hu₀_feas le_rfl
      have hle_a1 : airyULP S ≤ (airyZ 0 : EReal) := airyULP_le_airyZ_zero S
      have hne_bot : airyULP S ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe u₀) hge_u0)
      have hne_top : airyULP S ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle_a1 (EReal.coe_lt_top (airyZ 0)))
      set r : ℝ := (airyULP S).toReal
      have hr_eq : (r : EReal) = airyULP S := EReal.coe_toReal hne_top hne_bot
      have hr_lt : r < uLP := EReal.coe_lt_coe_iff.mp (hr_eq.symm ▸ hlt)
      obtain ⟨v, hvF, hrv⟩ := (lt_csSup_iff hF_bdd hF_ne).mp hr_lt
      have hv_le : (v : EReal) ≤ (r : EReal) := hr_eq ▸ (le_iSup₂_of_le v hvF le_rfl)
      linarith only [hrv, EReal.coe_le_coe_iff.mp hv_le]
  -- Extract a maximizing sequence `u n → uLP` with unit-`L¹` witnesses `H n`.
  obtain ⟨C₀, hC₀, henv_unif⟩ := inAiryClass_envelope_exists
  have hmem_approx : ∀ n : ℕ, ∃ u ∈ Fset, uLP - 1 / ((n : ℝ) + 1) < u := fun n =>
    (lt_csSup_iff hF_bdd hF_ne).mp (by linarith only [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  choose u_raw hu_raw_mem hu_raw_gt using hmem_approx
  let u : ℕ → ℝ := fun n => max u₀ (u_raw n)
  have hu_mem : ∀ n, u n ∈ Fset := fun n => by
    rcases le_total u₀ (u_raw n) with h | h
    · simpa [u, max_eq_right h] using hu_raw_mem n
    · dsimp [u]; rw [max_eq_left h]; exact hu₀_feas
  have hu_ge : ∀ n, u₀ ≤ u n := fun n => le_max_left _ _
  have hu_le : ∀ n, u n ≤ uLP := fun n => le_csSup hF_bdd (hu_mem n)
  have hu_lim : Tendsto u atTop (𝓝 uLP) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n => (hu_raw_gt n).le.trans (le_max_right _ _)) hu_le
    simpa only [sub_zero] using (tendsto_const_nhds (x := uLP)).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hex : ∀ n, ∃ H : ℂ → ℂ, IsAiryWeakWitness S (u n) H ∧ (∫ x : ℝ, ‖H (x : ℂ)‖) = 1 := by
    intro n
    obtain ⟨H₀, hH₀, hH₀ne, hS₀, hleft₀, hL₀⟩ := hu_mem n
    have hNpos : 0 < ∫ x : ℝ, ‖H₀ (x : ℂ)‖ := l1_pos_of_inAiryClass_ne hH₀ hH₀ne
    let N := ∫ x : ℝ, ‖H₀ (x : ℂ)‖
    refine ⟨fun z => ((1 / N : ℝ) : ℂ) * H₀ z, ⟨hH₀.smul _, ?_, ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨z, hz⟩ := hH₀ne
      exact ⟨z, mul_ne_zero (Complex.ofReal_ne_zero.mpr (one_div_pos.mpr hNpos).ne') hz⟩
    · intro s hs
      rw [Complex.re_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr hNpos).le (hS₀ s hs)
    · intro x hx
      rw [Complex.re_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr hNpos).le (hleft₀ x hx)
    · intro y hy
      unfold airyLaplace
      have heq : (fun x : ℝ => (((1 / N : ℝ) : ℂ) * H₀ (x : ℂ)).re * Real.exp (y * x)) =
          fun x : ℝ => (1 / N) * ((H₀ (x : ℂ)).re * Real.exp (y * x)) := by
        ext x; rw [Complex.re_ofReal_mul]; ring
      rw [heq, integral_const_mul]
      have hLy := hL₀ y hy
      unfold airyLaplace at hLy
      have h1 : 0 ≤ ∫ x : ℝ, (H₀ (x : ℂ)).re * Real.exp (y * x) :=
        nonneg_of_mul_nonneg_right hLy (Real.exp_pos _)
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (one_div_pos.mpr hNpos).le h1)
    · have heq : (fun x : ℝ => ‖((1 / N : ℝ) : ℂ) * H₀ (x : ℂ)‖) = fun x : ℝ => ‖H₀ (x : ℂ)‖ / N := by
        ext x
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNpos),
          one_div, mul_comm, div_eq_mul_inv]
      rw [heq, integral_div, div_self hNpos.ne']
  choose H hH_wit hH_norm using hex
  have hloc : LocallyBounded H univ := by
    intro K _ hKc
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    let R' := max R 0
    have hR' : 0 ≤ R' := le_max_right _ _
    refine ⟨C₀ * (1 + R') * Real.exp ((4 / 3 : ℝ) * R' ^ (3 / 2 : ℝ)), fun n z hz => ?_⟩
    have hzn : ‖z‖ ≤ R' := (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left _ _)
    have hpow : (1 + ‖z‖) ^ (1 : ℝ) ≤ 1 + R' := by
      rw [Real.rpow_one]; linarith only [hzn]
    have henv : airyEnv z ≤ Real.exp ((4 / 3 : ℝ) * R' ^ (3 / 2 : ℝ)) := by
      unfold airyEnv
      refine Real.exp_le_exp.mpr ?_
      have hre_bd : -(z ^ (3 / 2 : ℂ)).re ≤ R' ^ (3 / 2 : ℝ) := by
        calc -(z ^ (3 / 2 : ℂ)).re ≤ ‖z ^ (3 / 2 : ℂ)‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
          _ = ‖z‖ ^ (3 / 2 : ℝ) := norm_cpow_three_halves z
          _ ≤ R' ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (norm_nonneg z) hzn (by norm_num)
      linarith only [hre_bd]
    exact (henv_unif (H n) (hH_wit n).1 (hH_norm n) z).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₀) henv (airyEnv_pos z).le
        (mul_nonneg hC₀ (by linarith only [hR'])))
  obtain ⟨φ, hφ, Hstar, hHstar_diff_on, hTLU⟩ :=
    montel isOpen_univ (fun n => (hH_wit n).1.1.differentiableOn) hloc
  have hHstar_diff : Differentiable ℂ Hstar := differentiableOn_univ.mp hHstar_diff_on
  have hpt : ∀ z : ℂ, Tendsto (fun k => H (φ k) z) atTop (𝓝 (Hstar z)) := fun z => by
    simpa using hTLU.tendsto_at (mem_univ z)
  have hHstar_env : ∀ z : ℂ, ‖Hstar z‖ ≤ C₀ * (1 + ‖z‖) ^ (1 : ℝ) * airyEnv z := fun z =>
    le_of_tendsto (hpt z).norm (Eventually.of_forall fun k =>
      henv_unif (H (φ k)) (hH_wit (φ k)).1 (hH_norm (φ k)) z)
  have hHstar_real : ∀ x : ℝ, (Hstar (x : ℂ)).im = 0 := fun x =>
    tendsto_nhds_unique ((Complex.continuous_im.continuousAt.tendsto).comp (hpt (x : ℂ)))
      (tendsto_const_nhds.congr fun k => ((hH_wit (φ k)).1.2.2.2 x).symm)
  have hHstar_int : Integrable (fun x : ℝ => Hstar (x : ℂ)) := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ => Hstar (x : ℂ)) volume :=
      (hHstar_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
    have hfatou : ∫⁻ x : ℝ, ‖Hstar (x : ℂ)‖ₑ ∂volume ≤ 1 := by
      have hlim_en : ∀ x : ℝ, ‖Hstar (x : ℂ)‖ₑ = Filter.liminf (fun k => ‖H (φ k) (x : ℂ)‖ₑ) atTop :=
        fun x => ((hpt (x : ℂ)).eNorm).liminf_eq.symm
      calc ∫⁻ x : ℝ, ‖Hstar (x : ℂ)‖ₑ ∂volume
          = ∫⁻ x : ℝ, Filter.liminf (fun k => ‖H (φ k) (x : ℂ)‖ₑ) atTop ∂volume := by simp_rw [hlim_en]
        _ ≤ Filter.liminf (fun k => ∫⁻ x : ℝ, ‖H (φ k) (x : ℂ)‖ₑ ∂volume) atTop :=
            lintegral_liminf_le fun k => ((hH_wit (φ k)).1.1.continuous.comp
              Complex.continuous_ofReal).measurable.eNorm
        _ ≤ 1 := by
            have hk_eq : ∀ k, ∫⁻ x : ℝ, ‖H (φ k) (x : ℂ)‖ₑ ∂volume = 1 := fun k => by
              rw [← ofReal_integral_norm_eq_lintegral_eNorm (hH_wit (φ k)).1.2.1,
                hH_norm (φ k), ENNReal.ofReal_one]
            simp_rw [hk_eq]; simp
    exact ⟨hmeas, lt_of_le_of_lt hfatou ENNReal.one_lt_top⟩
  have hHstar_in : InAiryClass Hstar :=
    ⟨hHstar_diff, hHstar_int, ⟨C₀, 1, hC₀, hHstar_env⟩, hHstar_real⟩
  have hHstar_S : ∀ s ∈ S, (Hstar (s : ℂ)).re ≤ 0 := fun s hs =>
    le_of_tendsto ((Complex.continuous_re.continuousAt.tendsto).comp (hpt (s : ℂ)))
      (Eventually.of_forall fun k => (hH_wit (φ k)).2.2.1 s hs)
  have hHstar_left : ∀ x : ℝ, x ≤ uLP → (Hstar (x : ℂ)).re ≤ 0 := by
    have hlt_left : ∀ x : ℝ, x < uLP → (Hstar (x : ℂ)).re ≤ 0 := by
      intro x hx
      have hev : ∀ᶠ k in atTop, x ≤ u (φ k) :=
        ((hu_lim.comp hφ.tendsto_atTop).eventually (eventually_gt_nhds hx)).mono fun _ hk => hk.le
      exact le_of_tendsto ((Complex.continuous_re.continuousAt.tendsto).comp (hpt (x : ℂ)))
        (hev.mono fun k hk => (hH_wit (φ k)).2.2.2.1 x hk)
    intro x hx
    rcases hx.eq_or_lt with rfl | hxlt
    · have hc : Continuous (fun z : ℝ => (Hstar (z : ℂ)).re) :=
        Complex.continuous_re.comp (hHstar_diff.continuous.comp Complex.continuous_ofReal)
      have hseq : Tendsto (fun k : ℕ => uLP - 1 / ((k : ℝ) + 1)) atTop (𝓝 uLP) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := uLP)).sub
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact le_of_tendsto (hc.continuousAt.tendsto.comp hseq)
        (Eventually.of_forall fun k => hlt_left _ (by linarith only [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]))
    · exact hlt_left x hxlt
  have hdom0 := integrableOn_airyEnv_Ici C₀ 1 0 u₀ hC₀
  have hHstar_ne : ∃ z : ℂ, Hstar z ≠ 0 := by
    have htail_lim : Tendsto (fun k => ∫ x in Ici u₀, max ((H (φ k) (x : ℂ)).re) 0) atTop
        (𝓝 (∫ x in Ici u₀, max ((Hstar (x : ℂ)).re) 0)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => C₀ * (1 + |x|) ^ (1 : ℝ) * airyEnv (x : ℂ) * Real.exp (0 * x))
        (fun k => (Continuous.max (Complex.continuous_re.comp
          ((hH_wit (φ k)).1.1.continuous.comp Complex.continuous_ofReal)) continuous_const).aestronglyMeasurable.restrict)
        hdom0 ?_ ?_
      · intro k
        refine ae_restrict_of_forall_mem measurableSet_Ici fun x _ => ?_
        have h1 := henv_unif (H (φ k)) (hH_wit (φ k)).1 (hH_norm (φ k)) (x : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at h1
        have hmax : ‖max ((H (φ k) (x : ℂ)).re) 0‖ ≤ |(H (φ k) (x : ℂ)).re| := by
          rw [Real.norm_of_nonneg (le_max_right _ _)]
          exact max_le (le_abs_self _) (abs_nonneg _)
        simpa using hmax.trans ((Complex.abs_re_le_norm _).trans h1)
      · refine ae_restrict_of_forall_mem measurableSet_Ici fun x _ =>
          ((continuous_id.max continuous_const).continuousAt.tendsto.comp
            (Complex.continuous_re.continuousAt.tendsto.comp (hpt (x : ℂ))))
    have hk_ge : ∀ k, (1 / 2 : ℝ) ≤ ∫ x in Ici u₀, max ((H (φ k) (x : ℂ)).re) 0 := by
      intro k
      have hk := hH_wit (φ k)
      have hpos_eq : (fun x : ℝ => max ((H (φ k) (x : ℂ)).re) 0) =
          fun x : ℝ => (‖H (φ k) (x : ℂ)‖ + (H (φ k) (x : ℂ)).re) / 2 := by
        ext x
        have hnr : ‖H (φ k) (x : ℂ)‖ = |(H (φ k) (x : ℂ)).re| := by
          have hc : H (φ k) (x : ℂ) = ((H (φ k) (x : ℂ)).re : ℂ) := Complex.ext rfl (hk.1.2.2.2 x)
          conv_lhs => rw [hc, Complex.norm_real, Real.norm_eq_abs]
        rw [hnr, posPart_eq_abs_add_div_two_aux]
      have hint_pos : Integrable (fun x : ℝ => max ((H (φ k) (x : ℂ)).re) 0) := by
        rw [hpos_eq]; exact (hk.1.2.1.norm.add hk.1.2.1.re).div_const 2
      have hleft_zero : ∫ x in Iio u₀, max ((H (φ k) (x : ℂ)).re) 0 = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
          max_eq_right (hk.2.2.2.1 x ((mem_Iio.mp hx).le.trans (hu_ge (φ k))))
      have hsplit : (∫ x in Iio u₀, max ((H (φ k) (x : ℂ)).re) 0) +
          ∫ x in Ici u₀, max ((H (φ k) (x : ℂ)).re) 0 = ∫ x : ℝ, max ((H (φ k) (x : ℂ)).re) 0 := by
        rw [← compl_Iio]; exact integral_add_compl measurableSet_Iio hint_pos
      have hL0 : 0 ≤ ∫ x : ℝ, (H (φ k) (x : ℂ)).re := by
        have h := hk.2.2.2.2 0 le_rfl
        unfold airyLaplace at h
        have h1 := nonneg_of_mul_nonneg_right h (Real.exp_pos _)
        simpa using h1
      have hk_re_int : Integrable (fun x : ℝ => (H (φ k) (x : ℂ)).re) := by simpa using hk.1.2.1.re
      rw [hleft_zero, zero_add] at hsplit
      rw [hsplit, hpos_eq, integral_div, integral_add hk.1.2.1.norm hk_re_int, hH_norm (φ k)]
      linarith only [hL0]
    have hlim_ge : (1 / 2 : ℝ) ≤ ∫ x in Ici u₀, max ((Hstar (x : ℂ)).re) 0 :=
      ge_of_tendsto htail_lim (Eventually.of_forall hk_ge)
    by_contra hzero
    push Not at hzero
    have h0' : ∫ x in Ici u₀, max ((Hstar (x : ℂ)).re) 0 = 0 := by simp [hzero]
    linarith only [hlim_ge, h0']
  have hHstar_L : ∀ y : ℝ, 0 ≤ y → 0 ≤ airyLaplace (fun u => (Hstar (u : ℂ)).re) y := by
    intro y hy
    unfold airyLaplace
    refine mul_nonneg (Real.exp_pos _).le ?_
    have hdomy := integrableOn_airyEnv_Ici C₀ 1 y u₀ hC₀
    have htail_lim : Tendsto (fun k => ∫ x in Ioi u₀, (H (φ k) (x : ℂ)).re * Real.exp (y * x)) atTop
        (𝓝 (∫ x in Ioi u₀, (Hstar (x : ℂ)).re * Real.exp (y * x))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => C₀ * (1 + |x|) ^ (1 : ℝ) * airyEnv (x : ℂ) * Real.exp (y * x))
        (fun k => ((hH_wit (φ k)).1.to_polyLeftAiryRightBound.1.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.restrict)
        (hdomy.mono_set Ioi_subset_Ici_self) ?_ ?_
      · intro k
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => ?_
        have h1 := henv_unif (H (φ k)) (hH_wit (φ k)).1 (hH_norm (φ k)) (x : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at h1
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans h1) (Real.exp_pos _).le
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x _ =>
          ((Complex.continuous_re.continuousAt.tendsto.comp (hpt (x : ℂ))).mul tendsto_const_nhds)
    have hleft_nn : ∀ k, ∀ x ∈ Iic u₀, 0 ≤ -(H (φ k) (x : ℂ)).re * Real.exp (y * x) := fun k x hx =>
      mul_nonneg (neg_nonneg.mpr ((hH_wit (φ k)).2.2.2.1 x ((mem_Iic.mp hx).trans (hu_ge (φ k)))))
        (Real.exp_pos _).le
    have hstar_left_nn : ∀ x ∈ Iic u₀, 0 ≤ -(Hstar (x : ℂ)).re * Real.exp (y * x) := fun x hx =>
      mul_nonneg (neg_nonneg.mpr (hHstar_left x ((mem_Iic.mp hx).trans (le_csSup hF_bdd hu₀_feas))))
        (Real.exp_pos _).le
    have hstar_int : Integrable (fun x : ℝ => (Hstar (x : ℂ)).re * Real.exp (y * x)) :=
      hHstar_in.integrable_exp_nonneg hy
    have hleft_le_right : ∀ k,
        ∫ x in Iic u₀, -(H (φ k) (x : ℂ)).re * Real.exp (y * x) ≤
        ∫ x in Ioi u₀, (H (φ k) (x : ℂ)).re * Real.exp (y * x) := by
      intro k
      have hi := (hH_wit (φ k)).1.integrable_exp_nonneg hy
      have hsp := integral_add_compl (measurableSet_Iic (a := u₀)) hi
      rw [compl_Iic] at hsp
      have hpos_a := (hH_wit (φ k)).2.2.2.2 y hy
      unfold airyLaplace at hpos_a
      have hpos := nonneg_of_mul_nonneg_right hpos_a (Real.exp_pos _)
      rw [← hsp] at hpos
      have hneg : ∫ x in Iic u₀, -(H (φ k) (x : ℂ)).re * Real.exp (y * x) =
          -(∫ x in Iic u₀, (H (φ k) (x : ℂ)).re * Real.exp (y * x)) := by
        simp_rw [neg_mul]; rw [integral_neg]
      linarith only [hpos, hneg]
    have hRHS_en_lim : Tendsto (fun k => ENNReal.ofReal (∫ x in Ioi u₀, (H (φ k) (x : ℂ)).re * Real.exp (y * x)))
        atTop (𝓝 (ENNReal.ofReal (∫ x in Ioi u₀, (Hstar (x : ℂ)).re * Real.exp (y * x)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htail_lim
    have hLHS_en_le : ∫⁻ x in Iic u₀, ENNReal.ofReal (-(Hstar (x : ℂ)).re * Real.exp (y * x)) ≤
        ENNReal.ofReal (∫ x in Ioi u₀, (Hstar (x : ℂ)).re * Real.exp (y * x)) := by
      have heq_lim : ∀ x : ℝ, ENNReal.ofReal (-(Hstar (x : ℂ)).re * Real.exp (y * x)) =
          Filter.liminf (fun k => ENNReal.ofReal (-(H (φ k) (x : ℂ)).re * Real.exp (y * x))) atTop :=
        fun x => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (((Complex.continuous_re.continuousAt.tendsto.comp (hpt (x : ℂ))).neg).mul
            tendsto_const_nhds)).liminf_eq.symm
      calc ∫⁻ x in Iic u₀, ENNReal.ofReal (-(Hstar (x : ℂ)).re * Real.exp (y * x))
          = ∫⁻ x in Iic u₀, Filter.liminf (fun k => ENNReal.ofReal (-(H (φ k) (x : ℂ)).re * Real.exp (y * x))) atTop := by
            simp_rw [heq_lim]
        _ ≤ Filter.liminf (fun k => ∫⁻ x in Iic u₀, ENNReal.ofReal (-(H (φ k) (x : ℂ)).re * Real.exp (y * x))) atTop :=
            lintegral_liminf_le fun k => ENNReal.continuous_ofReal.measurable.comp
              ((((Complex.continuous_re.comp ((hH_wit (φ k)).1.1.continuous.comp
                Complex.continuous_ofReal)).neg).mul
                (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).measurable
        _ ≤ Filter.liminf (fun k => ENNReal.ofReal (∫ x in Ioi u₀, (H (φ k) (x : ℂ)).re * Real.exp (y * x))) atTop := by
            refine Filter.liminf_le_liminf (Eventually.of_forall fun k => ?_)
              (by isBoundedDefault) (by isBoundedDefault)
            have hik := ((hH_wit (φ k)).1.integrable_exp_nonneg hy).neg.integrableOn (s := Iic u₀)
            have hik' : IntegrableOn (fun x : ℝ => -(H (φ k) (x : ℂ)).re * Real.exp (y * x)) (Iic u₀) :=
              hik.congr_fun (fun x _ => by simp only [Pi.neg_apply]; ring) measurableSet_Iic
            rw [← ofReal_integral_eq_lintegral_ofReal hik'
              (ae_restrict_of_forall_mem measurableSet_Iic (hleft_nn k))]
            exact ENNReal.ofReal_le_ofReal (hleft_le_right k)
        _ = ENNReal.ofReal (∫ x in Ioi u₀, (Hstar (x : ℂ)).re * Real.exp (y * x)) := hRHS_en_lim.liminf_eq
    have histar_Iic : IntegrableOn (fun x : ℝ => -(Hstar (x : ℂ)).re * Real.exp (y * x)) (Iic u₀) :=
      (hstar_int.neg.integrableOn (s := Iic u₀)).congr_fun
        (fun x _ => by simp only [Pi.neg_apply]; ring) measurableSet_Iic
    rw [← ofReal_integral_eq_lintegral_ofReal histar_Iic
      (ae_restrict_of_forall_mem measurableSet_Iic hstar_left_nn)] at hLHS_en_le
    have hright_nn : 0 ≤ ∫ x in Ioi u₀, (Hstar (x : ℂ)).re * Real.exp (y * x) :=
      ge_of_tendsto htail_lim (Eventually.of_forall fun k => by
        have hk0 : 0 ≤ ∫ x in Iic u₀, -(H (φ k) (x : ℂ)).re * Real.exp (y * x) :=
          setIntegral_nonneg measurableSet_Iic (hleft_nn k)
        linarith only [hk0, hleft_le_right k])
    have hfatou_le := (ENNReal.ofReal_le_ofReal_iff hright_nn).mp hLHS_en_le
    have hsp := integral_add_compl (measurableSet_Iic (a := u₀)) hstar_int
    rw [compl_Iic] at hsp
    have hneg : ∫ x in Iic u₀, -(Hstar (x : ℂ)).re * Real.exp (y * x) =
        -(∫ x in Iic u₀, (Hstar (x : ℂ)).re * Real.exp (y * x)) := by
      simp_rw [neg_mul]; rw [integral_neg]
    linarith only [hfatou_le, hsp, hneg]
  exact ⟨uLP, huLP_eq, Hstar, hHstar_in, hHstar_ne, hHstar_S, hHstar_left, hHstar_L⟩

/-- If no weak witness for `S` exists at any cutoff `v' ≥ v`, then `airyULP S < v` strictly. -/
theorem airyULP_lt_of_no_witness_ge (S : Set ℝ) (v : ℝ)
    (hno : ∀ v' : ℝ, v ≤ v' → ¬∃ H, IsAiryWeakWitness S v' H) :
    airyULP S < (v : EReal) := by
  by_cases hne : ∃ u₀ : ℝ, ∃ H, IsAiryWeakWitness S u₀ H
  · obtain ⟨u, hu_eq, hu_wit⟩ := airyULP_attained S hne
    rw [hu_eq, EReal.coe_lt_coe_iff]
    by_contra hle
    exact hno u (not_lt.mp hle) hu_wit
  · have hbot : airyULP S = ⊥ := by
      unfold airyULP
      refine le_antisymm (iSup₂_le fun u hu => False.elim (hne ⟨u, hu⟩)) bot_le
    rw [hbot]
    exact EReal.bot_lt_coe v

/-- info: 'FormalResearch.SignUncertainty.airyULP_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.airyULP_attained

/-- info: 'FormalResearch.SignUncertainty.airyULP_lt_of_no_witness_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.airyULP_lt_of_no_witness_ge

end FormalResearch.SignUncertainty
