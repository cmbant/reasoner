module

public import FormalResearch.Special.AiryThm47Div
public import FormalResearch.SignUncertainty.EntireDivFinset
public import FormalResearch.SignUncertainty.ShellLaplaceBase

/-!
# Weight-recovery factors: quotients of an entire function by a node product, with Airy-class squares (PM-3A)

`paper: positive_mixtures.tex`, proof of Theorem PM.12 (`pmix:rigidity`) (c), Steps 3-4 (the factorisation `G_N = f g`
or `-(u - z_m) f g`); `recalled_paper1.tex`, Lemma WR (`sr:WR`).

Abstract setting: `G ∈ InAiryClass`, `N` entire and real on `ℝ`, `G(z) ∏_{t∈S}(z - t) = ε N(z)²` with `|ε| = 1`.

* `inAiryClass_of_compare`: an entire real function dominated by `C ‖G‖` off a disk is in the Airy class.
* `exists_wr_factor`: for a finite set `J` of zeros of `N` and an entire polynomially bounded real `a` of degree
  `da`, the entire quotient `f = a N / ∏_{t∈J}(z - t)` is real on `ℝ`, `f² ∈ InAiryClass` as soon as
  `|S| + 2 da ≤ 2 |J|`, and `z f² ∈ InAiryClass` as soon as `|S| + 2 da + 1 ≤ 2 |J|`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special FormalResearch.SignUncertainty

/-! ### Comparison with a function of the Airy class -/

lemma inAiryClass_of_compare {G H : ℂ → ℂ} (hG : InAiryClass G) (hHd : Differentiable ℂ H)
    (hHr : ∀ x : ℝ, (H (x : ℂ)).im = 0) {R C : ℝ} (hC : 0 ≤ C)
    (hcmp : ∀ z : ℂ, R ≤ ‖z‖ → ‖H z‖ ≤ C * ‖G z‖) : InAiryClass H := by
  set R' : ℝ := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hcmp' : ∀ z : ℂ, R' ≤ ‖z‖ → ‖H z‖ ≤ C * ‖G z‖ := fun z hz =>
    hcmp z ((le_max_left _ _).trans hz)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn
    hHd.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hR'0))
  refine ⟨hHd, ?_, ?_, hHr⟩
  · have hI : Integrable (Set.indicator (Icc (-R') R') (fun _ : ℝ => M)) := by
      refine (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    refine Integrable.mono' ((hG.2.1.norm.const_mul C).add hI)
      (hHd.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    by_cases hx : R' ≤ |x|
    · have := hcmp' (x : ℂ) (by simpa using hx)
      have h0 : 0 ≤ Set.indicator (Icc (-R') R') (fun _ : ℝ => M) x := by
        by_cases hxm : x ∈ Icc (-R') R' <;> simp [hxm, hM0]
      simp only [Pi.add_apply]
      linarith
    · have hxm : x ∈ Icc (-R') R' := by
        rw [not_le] at hx
        exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
      have := hM (x : ℂ) (by simpa [abs_of_nonneg] using (not_le.1 hx).le)
      simp only [Pi.add_apply, Set.indicator_of_mem hxm]
      have h1 : 0 ≤ C * ‖G (x : ℂ)‖ := by positivity
      linarith
  · obtain ⟨CG, νG, hCG, hbG⟩ := hG.2.2.1
    set e0 : ℝ := Real.exp (-(4 / 3) * R' ^ (3 / 2 : ℝ)) with he0
    set m1 : ℝ := min 1 ((1 + R') ^ νG) with hm1
    have he0p : 0 < e0 := Real.exp_pos _
    have hm1p : 0 < m1 := lt_min one_pos (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 + R') νG)
    refine ⟨max (C * CG) (M / (m1 * e0)), νG, le_max_of_le_left (mul_nonneg hC hCG), fun u => ?_⟩
    have hpos : 0 ≤ (1 + ‖u‖) ^ νG * airyEnv u :=
      mul_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg u] : (0 : ℝ) ≤ 1 + ‖u‖) _) (airyEnv_pos u).le
    by_cases hu : R' ≤ ‖u‖
    · calc ‖H u‖ ≤ C * ‖G u‖ := hcmp' u hu
        _ ≤ C * (CG * (1 + ‖u‖) ^ νG * airyEnv u) := mul_le_mul_of_nonneg_left (hbG u) hC
        _ = (C * CG) * ((1 + ‖u‖) ^ νG * airyEnv u) := by ring
        _ ≤ max (C * CG) (M / (m1 * e0)) * ((1 + ‖u‖) ^ νG * airyEnv u) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
        _ = _ := by ring
    · replace hu := (not_le.1 hu).le
      have h1 : ‖H u‖ ≤ M := hM u (by simpa using hu)
      have h2 : m1 * e0 ≤ (1 + ‖u‖) ^ νG * airyEnv u :=
        mul_le_mul (at47_rpow_lower hu) (at47_env_lower hu hR'0) he0p.le
          (Real.rpow_nonneg (by linarith [norm_nonneg u] : (0 : ℝ) ≤ 1 + ‖u‖) _)
      have h3 : M ≤ M / (m1 * e0) * ((1 + ‖u‖) ^ νG * airyEnv u) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h2 hM0
      calc ‖H u‖ ≤ M / (m1 * e0) * ((1 + ‖u‖) ^ νG * airyEnv u) := h1.trans h3
        _ ≤ max (C * CG) (M / (m1 * e0)) * ((1 + ‖u‖) ^ νG * airyEnv u) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hpos
        _ = _ := by ring

/-! ### Norm bounds for node products -/

lemma norm_at47_pr_le (J : Finset ℝ) {R : ℝ} (hR : ∀ t ∈ J, |t| ≤ R) (z : ℂ) :
    ‖at47_pr J z‖ ≤ (‖z‖ + R) ^ J.card := by
  unfold at47_pr
  rw [norm_prod]
  calc ∏ t ∈ J, ‖z - (t : ℂ)‖ ≤ ∏ _t ∈ J, (‖z‖ + R) := by
        refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) fun t ht => ?_
        calc ‖z - (t : ℂ)‖ ≤ ‖z‖ + ‖(t : ℂ)‖ := norm_sub_le _ _
          _ ≤ ‖z‖ + R := by
            rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hR t ht]
    _ = (‖z‖ + R) ^ J.card := by simp

lemma le_norm_at47_pr (J : Finset ℝ) {R : ℝ} (hR : ∀ t ∈ J, |t| ≤ R) {z : ℂ} (hz : R ≤ ‖z‖) :
    (‖z‖ - R) ^ J.card ≤ ‖at47_pr J z‖ := by
  unfold at47_pr
  rw [norm_prod]
  calc (‖z‖ - R) ^ J.card = ∏ _t ∈ J, (‖z‖ - R) := by simp
    _ ≤ ∏ t ∈ J, ‖z - (t : ℂ)‖ := by
        refine Finset.prod_le_prod₀ (fun t _ => by linarith) fun t ht => ?_
        have := norm_sub_norm_le z (t : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at this
        linarith [hR t ht]

/-- A function that is real off a finite set and continuous is real everywhere on `ℝ`. -/
lemma im_eq_zero_of_off_finset {f : ℂ → ℂ} (hf : Differentiable ℂ f) (J : Finset ℝ)
    (h : ∀ x : ℝ, x ∉ J → (f (x : ℂ)).im = 0) : ∀ x : ℝ, (f (x : ℂ)).im = 0 := by
  have hcont : Continuous (fun y : ℝ => (f (y : ℂ)).im) :=
    Complex.continuous_im.comp (hf.continuous.comp Complex.continuous_ofReal)
  have hdense : Dense ({y : ℝ | y ∉ J}) := (J.finite_toSet.countable).dense_compl ℝ
  have hext := Continuous.ext_on hdense hcont continuous_const (g := fun _ => (0 : ℝ)) h
  exact fun x => congrFun hext x

/-! ### The factor `f = a N / ∏_J (z - t)` -/

/-- **WR factor**: see the module docstring. -/
theorem exists_wr_factor {G N : ℂ → ℂ} (hG : InAiryClass G) (hNd : Differentiable ℂ N)
    (hNr : ∀ x : ℝ, (N (x : ℂ)).im = 0) {S : Finset ℝ} {ε : ℝ} (hε : |ε| = 1)
    (hGN : ∀ z : ℂ, G z * at47_pr S z = (ε : ℂ) * N z ^ 2)
    (J : Finset ℝ) (hJ : ∀ t ∈ J, N (t : ℂ) = 0)
    {a : ℂ → ℂ} (had : Differentiable ℂ a) (har : ∀ x : ℝ, (a (x : ℂ)).im = 0)
    {da : ℕ} {Ca : ℝ} (hab : ∀ z : ℂ, ‖a z‖ ≤ Ca * (1 + ‖z‖) ^ da) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z : ℂ, f z * at47_pr J z = a z * N z) ∧
      (∀ x : ℝ, (f (x : ℂ)).im = 0) ∧
      (S.card + 2 * da ≤ 2 * J.card → InAiryClass (fun z => f z ^ 2)) ∧
      (S.card + 2 * da + 1 ≤ 2 * J.card → InAiryClass (fun z => z * f z ^ 2)) := by
  classical
  obtain ⟨f, hfd, hfe⟩ := exists_entire_div_finset J (φ := fun z => a z * N z) (had.mul hNd)
    (fun t ht => by simp [hJ t ht])
  have hfr : ∀ x : ℝ, (f (x : ℂ)).im = 0 := by
    refine im_eq_zero_of_off_finset hfd J fun x hx => ?_
    have h := hfe (x : ℂ)
    have hpr : at47_pr J (x : ℂ) ≠ 0 := at47_pr_ne_zero hx
    have hf' : f (x : ℂ) = a x * N x / at47_pr J (x : ℂ) := by
      rw [eq_div_iff hpr]; exact h
    rw [hf', at47_pr_ofReal]
    have ha : a (x : ℂ) = (((a (x : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (har x)
    have hN : N (x : ℂ) = (((N (x : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (hNr x)
    rw [ha, hN, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]
  -- the domination `ρ^k ‖f‖² ≤ C ‖G‖` for `|S| + 2 da + k ≤ 2 |J|`
  have key : ∀ k : ℕ, S.card + 2 * da + k ≤ 2 * J.card →
      ∃ R C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖ ^ k * ‖f z‖ ^ 2 ≤ C * ‖G z‖ := by
    intro k hk
    set R₀ : ℝ := ∑ t ∈ S ∪ J, |t| with hR₀
    have hR₀0 : 0 ≤ R₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hbS : ∀ t ∈ S, |t| ≤ R₀ := fun t ht =>
      Finset.single_le_sum (f := fun t => |t|) (fun _ _ => abs_nonneg _) (Finset.mem_union_left _ ht)
    have hbJ : ∀ t ∈ J, |t| ≤ R₀ := fun t ht =>
      Finset.single_le_sum (f := fun t => |t|) (fun _ _ => abs_nonneg _) (Finset.mem_union_right _ ht)
    have hCa : 0 ≤ Ca := by
      have := (norm_nonneg (a 0)).trans (hab 0)
      simpa using this
    refine ⟨2 * R₀ + 1, Ca ^ 2 * 2 ^ (S.card + 2 * da + 2 * J.card), by positivity, fun z hz => ?_⟩
    set ρ : ℝ := ‖z‖ with hρ
    have hρ1 : 1 ≤ ρ := by linarith
    have hρ0 : 0 < ρ := by linarith
    have hρR : ρ - R₀ ≥ ρ / 2 := by linarith
    have hpJ : (ρ / 2) ^ J.card ≤ ‖at47_pr J z‖ :=
      (pow_le_pow_left₀ (by linarith) hρR _).trans (le_norm_at47_pr J hbJ (by linarith))
    have hpS : ‖at47_pr S z‖ ≤ (2 * ρ) ^ S.card :=
      (norm_at47_pr_le S hbS z).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
    have haz : ‖a z‖ ≤ Ca * (2 * ρ) ^ da :=
      (hab z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hCa)
    -- the identity `f² pr_J² = a² ε⁻¹ G pr_S`
    have hid : ‖f z‖ ^ 2 * ‖at47_pr J z‖ ^ 2 = ‖a z‖ ^ 2 * (‖G z‖ * ‖at47_pr S z‖) := by
      have h1 : (f z * at47_pr J z) ^ 2 = (a z * N z) ^ 2 := by rw [hfe z]
      have h2 : ‖N z‖ ^ 2 = ‖G z‖ * ‖at47_pr S z‖ := by
        have := congrArg norm (hGN z)
        rw [norm_mul, norm_mul, Complex.norm_real, norm_pow, Real.norm_eq_abs, hε, one_mul] at this
        exact this.symm
      have h3 := congrArg norm h1
      rw [norm_pow, norm_pow, norm_mul, norm_mul] at h3
      calc ‖f z‖ ^ 2 * ‖at47_pr J z‖ ^ 2 = (‖f z‖ * ‖at47_pr J z‖) ^ 2 := by ring
        _ = (‖a z‖ * ‖N z‖) ^ 2 := h3
        _ = ‖a z‖ ^ 2 * ‖N z‖ ^ 2 := by ring
        _ = _ := by rw [h2]
    have hpow : ρ ^ (S.card + 2 * da + k) ≤ ρ ^ (2 * J.card) := pow_le_pow_right₀ hρ1 hk
    have hJpos : 0 < (ρ / 2) ^ (2 * J.card) := by positivity
    -- `ρ^k ‖f‖² (ρ/2)^{2|J|} ≤ ρ^k ‖f‖² ‖pr_J‖² = ρ^k ‖a‖² ‖G‖ ‖pr_S‖ ≤ … ρ^{2|J|} ‖G‖`
    have hsq : (ρ / 2) ^ (2 * J.card) ≤ ‖at47_pr J z‖ ^ 2 := by
      rw [pow_mul']; exact pow_le_pow_left₀ (by positivity) hpJ 2
    have hG0 : 0 ≤ ‖G z‖ := norm_nonneg _
    have hmain : ρ ^ k * ‖f z‖ ^ 2 * (ρ / 2) ^ (2 * J.card) ≤
        Ca ^ 2 * 2 ^ (S.card + 2 * da) * ρ ^ (2 * J.card) * ‖G z‖ := by
      calc ρ ^ k * ‖f z‖ ^ 2 * (ρ / 2) ^ (2 * J.card)
          ≤ ρ ^ k * ‖f z‖ ^ 2 * ‖at47_pr J z‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ρ ^ k * (‖a z‖ ^ 2 * (‖G z‖ * ‖at47_pr S z‖)) := by rw [mul_assoc, hid]
        _ ≤ ρ ^ k * ((Ca * (2 * ρ) ^ da) ^ 2 * (‖G z‖ * (2 * ρ) ^ S.card)) := by
            gcongr
        _ = Ca ^ 2 * 2 ^ (S.card + 2 * da) * ρ ^ (S.card + 2 * da + k) * ‖G z‖ := by
            ring
        _ ≤ Ca ^ 2 * 2 ^ (S.card + 2 * da) * ρ ^ (2 * J.card) * ‖G z‖ := by
            gcongr
    have hdiv : (ρ / 2) ^ (2 * J.card) = ρ ^ (2 * J.card) / 2 ^ (2 * J.card) := div_pow _ _ _
    rw [hdiv] at hmain
    have h2pos : (0 : ℝ) < 2 ^ (2 * J.card) := by positivity
    have hρp : (0 : ℝ) < ρ ^ (2 * J.card) := by positivity
    have h' : (ρ ^ k * ‖f z‖ ^ 2) * ρ ^ (2 * J.card) ≤
        (Ca ^ 2 * 2 ^ (S.card + 2 * da + 2 * J.card) * ‖G z‖) * ρ ^ (2 * J.card) := by
      calc (ρ ^ k * ‖f z‖ ^ 2) * ρ ^ (2 * J.card)
          = (ρ ^ k * ‖f z‖ ^ 2) * (ρ ^ (2 * J.card) / 2 ^ (2 * J.card)) * 2 ^ (2 * J.card) := by
            field_simp
        _ ≤ (Ca ^ 2 * 2 ^ (S.card + 2 * da) * ρ ^ (2 * J.card) * ‖G z‖) * 2 ^ (2 * J.card) :=
            mul_le_mul_of_nonneg_right hmain h2pos.le
        _ = (Ca ^ 2 * 2 ^ (S.card + 2 * da + 2 * J.card) * ‖G z‖) * ρ ^ (2 * J.card) := by
            rw [pow_add (2 : ℝ) (S.card + 2 * da) (2 * J.card)]; ring
    exact le_of_mul_le_mul_right h' hρp
  refine ⟨f, hfd, hfe, hfr, fun h0 => ?_, fun h1 => ?_⟩
  · obtain ⟨R, C, hC, hcmp⟩ := key 0 (by omega)
    refine inAiryClass_of_compare (R := R) hG (hfd.pow 2)
      (fun x => by simp [pow_two, Complex.mul_im, hfr x]) hC (fun z hz => ?_)
    have := hcmp z hz
    simpa [norm_pow] using this
  · obtain ⟨R, C, hC, hcmp⟩ := key 1 (by omega)
    refine inAiryClass_of_compare (R := R) hG (differentiable_id.mul (hfd.pow 2))
      (fun x => by simp [pow_two, Complex.mul_im, hfr x]) hC (fun z hz => ?_)
    have := hcmp z hz
    simpa [norm_mul, norm_pow] using this

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.exists_wr_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_wr_factor

end FormalResearch.ModularBootstrap.Rigidity
