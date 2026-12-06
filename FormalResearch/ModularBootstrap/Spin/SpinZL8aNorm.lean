module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL8aTight

/-!
# SPIN-Z Part L (L.8a, step 4): sub-weight rigidity, pointwise no-cancellation, normalisation `c = 1/(2 A_*)`, and full-sequence convergence (`spinnotes:L8a`)

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Corollary L.8a
(`spinnotes:L8a`), paragraphs 5–6 of the proof (lines 1489–1545).

Given `SpinZAuxEnclosure`, `SpinZEnclosures`, and a moving-cutoff feasible sequence
`L8MovingFeasible u₁ s` with `u₁ n → a₁` and `C₁ ≤ s.C1`:
1. Every locally uniform entire limit `g` of sub-weight original sums `∑ v_{n,j} H̃_j` with
   `0 ≤ v_{n,j} ≤ ω_j` satisfies the Hardy bound (splitting at `λ_j ≤ d` via
   `spinZ_L7_low_spin_subweight_diff` and `L8Seq.rowFacts_subweight_hardy`, while the `λ_j > d`
   part vanishes locally uniformly by `spinZ_L8a_local_spin_vanish` and the identity theorem),
   hence lies in the Airy class; applying Theorem Q(4) to both `v` and `ω - v` forces
   `∫ Re g = 0`, and Theorem B at equality gives `g = λ • airyExtremal` for some `λ ≥ 0`.
2. Taking positive/negative row weights at each real `u` yields pointwise no-cancellation
   `∑ ω_j ‖H̃_j(u)‖ - ‖𝓗_n(u)‖ → 0`.
3. Dominated convergence on `[-R, R]` and `l8_slice_window_abs_sub_le` give
   `∫_{t ≤ 10a} p_{n,R} |H_n| dν̃_V → 2 ∫_{-R}^R ‖f‖` along any convergent subsequence `𝓗 → f`;
   combining with Part (b) (`spinZ_L8a_tightness`) forces `2 ∫_ℝ ‖f‖ = 1`, hence
   `f = (1 / (2 A_*)) • airyExtremal` where `A_* = airyExtremalL1 = ∫_ℝ ‖airyExtremal x‖ dx`.
4. Uniqueness of the subsequential limit upgrades to full-sequence locally uniform convergence
   `𝓗_n → (1 / (2 A_*)) • airyExtremal` and compact `L¹` convergence of `∑ ω_j ‖H̃_j‖` to
   `(1 / (2 A_*)) ‖airyExtremal‖`.
-/

@[expose] public section

open Real Complex Filter Topology Metric Set MeasureTheory Finset
open scoped Real ComplexConjugate ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.Special

/-! ### Section 1: `A_* = ∫_ℝ ‖airyExtremal x‖ dx`, identity theorem, and subsequence upgrade -/

/-- The `L¹(ℝ)` norm `A_* = ∫_ℝ |G_Ai(u)| du` of `airyExtremal` (`spinnotes:L8a`, line 1396). -/
noncomputable def airyExtremalL1 : ℝ :=
  ∫ x : ℝ, ‖airyExtremal (x : ℂ)‖

lemma integrable_airyExtremal_real : Integrable (fun x : ℝ => airyExtremal (x : ℂ)) :=
  airyExtremal_attains.2.1

lemma airyExtremalL1_pos : 0 < airyExtremalL1 := by
  unfold airyExtremalL1
  have hcont : Continuous (fun x : ℝ => ‖airyExtremal (x : ℂ)‖) :=
    (airyExtremal_attains.1.continuous.comp Complex.continuous_ofReal).norm
  have hint : Integrable (fun x : ℝ => ‖airyExtremal (x : ℂ)‖) :=
    integrable_airyExtremal_real.norm
  have hne : ‖airyExtremal ((1 : ℝ) : ℂ)‖ ≠ 0 := by
    have ha1_neg : airyZero 1 < 0 := airyZero_neg 1
    have h1ne : ((1 : ℝ) : ℂ) ≠ (airyZero 1 : ℂ) := by
      intro h; have := Complex.ofReal_injective h; linarith
    have hsec : airyEnv (1 : ℂ) / (16 * π * √1) ≤ ‖airyAiC (1 : ℂ)‖ ^ 2 := by
      have h := airyAiC_sq_ge_sector (z := (1 : ℂ)) (s := 1) one_pos (by simp) (by norm_num) (by norm_num)
      simpa using h
    have henv : airyEnv (1 : ℂ) = Real.exp (-(4 / 3 : ℝ)) := by
      unfold airyEnv; simp
    have hpos_ai : 0 < ‖airyAiC (1 : ℂ)‖ ^ 2 := by
      rw [henv, Real.sqrt_one, mul_one] at hsec
      exact lt_of_lt_of_le (div_pos (Real.exp_pos _) (by positivity)) hsec
    have hden : 0 < 1 - airyZero 1 := by linarith
    have hnorm : ‖airyExtremal (1 : ℂ)‖ = ‖airyAiC (1 : ℂ)‖ ^ 2 / (1 - airyZero 1) := by
      rw [airyExtremal_eq (by simpa using h1ne), norm_neg, norm_div, norm_pow,
        show (1 : ℂ) - (airyZero 1 : ℂ) = ((1 - airyZero 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden]
    have hpos : 0 < ‖airyExtremal (1 : ℂ)‖ := by rw [hnorm]; exact div_pos hpos_ai hden
    simpa using hpos.ne'
  exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hcont hint
    (fun _ => norm_nonneg _) hne

/-- An entire function vanishing on `ℝ` vanishes identically on `ℂ`. -/
lemma entire_eq_zero_of_eq_zero_real {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hreal : ∀ x : ℝ, f (x : ℂ) = 0) : f = 0 := by
  have han : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    obtain ⟨r, hr, hball⟩ := hU
    refine ⟨((r / 2 : ℝ) : ℂ), hball ⟨?_, ?_⟩, hreal (r / 2)⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro h0
      have := Complex.ofReal_injective (by simpa using h0 : ((r / 2 : ℝ) : ℂ) = ((0 : ℝ) : ℂ))
      linarith
  have heq := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0) hfreq
  ext z
  exact heq (mem_univ z)

/-- Subsequence-to-full-sequence locally uniform convergence on `univ`: if every strictly
monotone subsequence has a further subsequence converging locally uniformly on `univ` to `g`,
then the whole sequence converges locally uniformly on `univ` to `g`. -/
lemma tendstoLocallyUniformlyOn_of_subseq_subseq {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        TendstoLocallyUniformlyOn (fun m => F (φ (ψ m))) g atTop univ) :
    TendstoLocallyUniformlyOn F g atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ z ∈ K, ε ≤ dist (g z) (F n z) := by
    intro N
    rw [Filter.frequently_atTop] at hnot
    obtain ⟨n, hnN, hne⟩ := hnot N
    push Not at hne
    exact ⟨n, hnN, hne⟩
  choose next hnext_ge hnext_ex using hfreq
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    show φ k < next (φ k + 1)
    exact Nat.lt_of_succ_le (hnext_ge (φ k + 1))
  have hφ_ex : ∀ k, ∃ z ∈ K, ε ≤ dist (g z) (F (φ k) z) := fun k => by
    cases k with
    | zero => exact hnext_ex 0
    | succ k => exact hnext_ex (φ k + 1)
  obtain ⟨ψ, -, hlim⟩ := h φ hφ
  have hKlim := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hlim K (subset_univ _) hK
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hKlim ε hε)
  obtain ⟨z, hzK, hzge⟩ := hφ_ex (ψ M)
  linarith [hM M le_rfl z hzK]

private lemma tendstoLocallyUniformlyOn_subseq {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {ψ : ℕ → ℕ}
    (h : TendstoLocallyUniformlyOn F g atTop univ) (hψ : StrictMono ψ) :
    TendstoLocallyUniformlyOn (fun m => F (ψ m)) g atTop univ := by
  intro u hu x hx
  obtain ⟨t, ht, hev⟩ := h u hu x hx
  exact ⟨t, ht, hψ.tendsto_atTop.eventually hev⟩

private lemma intervalIntegral_sum_helper {ι : Type*} (tset : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ tset, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ tset, f i x = ∑ i ∈ tset, ∫ x in a..b, f i x := by
  classical
  induction tset using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have h1 : (fun x => ∑ i ∈ insert k s, f i x) = fun x => f k x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hk
    have hrest : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
      have hs : ∀ i ∈ s, IntervalIntegrable (f i) volume a b := fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)
      clear h1 ih hk hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k' s' hk' ih' =>
        have h2 : (fun x => ∑ i ∈ insert k' s', f i x) = fun x => f k' x + ∑ i ∈ s', f i x := by
          ext x; exact Finset.sum_insert hk'
        rw [h2]
        exact (hs k' (Finset.mem_insert_self _ _)).add
          (ih' fun i hi => hs i (Finset.mem_insert_of_mem hi))
    rw [h1, intervalIntegral.integral_add (hf k (Finset.mem_insert_self _ _)) hrest,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert hk]

/-! ### Section 2: High-spin sub-weight vanishing and Hardy condition for arbitrary sub-weights -/

/-- **High-spin sub-weight sums vanish locally uniformly (`spinnotes:L8a`, lines 1499–1502):**
for any `d > 0` and any sub-weights `0 ≤ v n j ≤ s.ω n j`, setting
`v_hi n j = if d < airyLambda (s.a n) j then v n j else 0`, the sums `rowSum (s.J n) (v_hi n) (s.H n)`
converge locally uniformly on `ℂ` to `0`. -/
lemma l8a_high_spin_subweight_tendsto_zero (E' : SpinZEnclosures) {u₁ : ℕ → ℝ} {s : L8Seq}
    {W : ℕ → ℝ → ℝ} (hC1 : 0 < s.C1) (hfs : L8MovingFeasible u₁ s)
    (hL : L8aLimit s.J s.H s.F s.ω u₁ W)
    (hloc_spin : ∀ δ > 0, ∀ R : ℝ, 0 ≤ R →
      Tendsto (fun n => ∑ j ∈ Finset.range (s.J n) with 2 * δ ≤ airyLambda (s.a n) j,
        s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖) atTop (𝓝 0))
    {v : ℕ → ℕ → ℝ} (hv0 : ∀ n j, 0 ≤ v n j) (hvle : ∀ n j, v n j ≤ s.ω n j)
    {d : ℝ} (hd : 0 < d) :
    TendstoLocallyUniformlyOn
      (fun n => rowSum (s.J n) (fun j => if d < airyLambda (s.a n) j then v n j else 0) (s.H n))
      0 atTop univ := by
  let vhi : ℕ → ℕ → ℝ := fun n j => if d < airyLambda (s.a n) j then v n j else 0
  have hvhi0 : ∀ n j, 0 ≤ vhi n j := fun n j => by
    dsimp only [vhi]; split_ifs; exact hv0 n j; exact le_rfl
  have hvhi_le : ∀ n j, vhi n j ≤ s.ω n j := fun n j => by
    dsimp only [vhi]; split_ifs; exact hvle n j; exact s.ω_nonneg n j
  have hadm : s.Admissible 1 := hfs.admissible hC1
  refine tendstoLocallyUniformlyOn_of_subseq_subseq fun φ hφ => ?_
  obtain ⟨ψ, h, hψ, hh, hconv⟩ := l8a_subweight_exists_limit E' hadm hvhi0 hvhi_le hφ
  refine ⟨ψ, hψ, ?_⟩
  -- Show `h = 0` by checking `∫_{-R}^R ‖h (x : ℂ)‖ = 0` for every `R > 0`
  have hh_zero : h = 0 := by
    refine entire_eq_zero_of_eq_zero_real hh fun x => ?_
    set R : ℝ := |x| + 1
    have hR0 : 0 ≤ R := by positivity
    have hR_pos : 0 < R := by positivity
    set ξ : ℕ → ℕ := φ ∘ ψ
    have hξ : StrictMono ξ := hφ.comp hψ
    have hconv' : TendstoLocallyUniformlyOn
        (fun m => rowSum (s.J (ξ m)) (vhi (ξ m)) (s.H (ξ m))) h atTop univ := hconv
    -- `∫_{-R}^R ‖h‖ ≤ ε` for every `ε > 0`
    have hint_zero : ∫ t in (-R)..R, ‖h (t : ℂ)‖ = 0 := by
      refine le_antisymm ?_ (intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hconv'
        (closedBall 0 R) (subset_univ _) (isCompact_closedBall 0 R)
      have hδ : ∀ᶠ m in atTop, ∀ z ∈ closedBall (0 : ℂ) R,
          ‖rowSum (s.J (ξ m)) (vhi (ξ m)) (s.H (ξ m)) z - h z‖ ≤ ε / (4 * R) := by
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (ε / (4 * R)) (by positivity)] with m hm z hz
        have := hm z hz
        rw [dist_eq_norm, ← norm_neg, neg_sub] at this
        exact this.le
      have hhol := hξ.tendsto_atTop.eventually (hL.hol (R + 1) (by linarith))
      have hsp := (hξ.tendsto_atTop.eventually
        ((hloc_spin (d / 2) (half_pos hd) R hR0).eventually (ge_mem_nhds (half_pos hε))))
      obtain ⟨m, hdm, hholm, hspm⟩ := (hδ.and (hhol.and hsp)).exists
      have hcont_j : ∀ j ∈ Finset.range (s.J (ξ m)),
          ContinuousOn (fun t : ℝ => s.H (ξ m) j (t : ℂ)) (Icc (-R) R) := fun j hj => by
        have hd_j := hholm j (Finset.mem_range.1 hj)
        refine hd_j.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => ?_
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        linarith [abs_le.2 ht]
      have hcont_row : ContinuousOn
          (fun t : ℝ => ‖rowSum (s.J (ξ m)) (vhi (ξ m)) (s.H (ξ m)) (t : ℂ)‖) (Icc (-R) R) := by
        have hsum : ContinuousOn (fun t : ℝ => rowSum (s.J (ξ m)) (vhi (ξ m)) (s.H (ξ m)) (t : ℂ))
            (Icc (-R) R) := by
          unfold rowSum
          have hfin : ∀ tset : Finset ℕ,
              (∀ j ∈ tset, ContinuousOn (fun t : ℝ => ((vhi (ξ m) j : ℝ) : ℂ) * s.H (ξ m) j (t : ℂ))
                (Icc (-R) R)) →
              ContinuousOn (fun t : ℝ => ∑ j ∈ tset, ((vhi (ξ m) j : ℝ) : ℂ) * s.H (ξ m) j (t : ℂ))
                (Icc (-R) R) := by
            intro tset; induction tset using Finset.induction_on with
            | empty => intro _; simpa using continuousOn_const
            | @insert k tset hk ih =>
              intro ht
              have h1 : (fun t : ℝ => ∑ j ∈ insert k tset, ((vhi (ξ m) j : ℝ) : ℂ) * s.H (ξ m) j (t : ℂ)) =
                fun t : ℝ => ((vhi (ξ m) k : ℝ) : ℂ) * s.H (ξ m) k (t : ℂ) +
                  ∑ j ∈ tset, ((vhi (ξ m) j : ℝ) : ℂ) * s.H (ξ m) j (t : ℂ) := by
                ext t; exact Finset.sum_insert hk
              rw [h1]
              exact (ht k (Finset.mem_insert_self k tset)).add
                (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))
          exact hfin _ fun j hj => continuousOn_const.mul (hcont_j j hj)
        exact hsum.norm
      have hcont_h : ContinuousOn (fun t : ℝ => ‖h (t : ℂ)‖) (Icc (-R) R) :=
        (hh.continuous.comp Complex.continuous_ofReal).norm.continuousOn
      have hcont_sum : ContinuousOn
          (fun t : ℝ => ∑ j ∈ Finset.range (s.J (ξ m)), vhi (ξ m) j * ‖s.H (ξ m) j (t : ℂ)‖)
          (Icc (-R) R) := by
        have hfin : ∀ tset : Finset ℕ,
            (∀ j ∈ tset, ContinuousOn (fun t : ℝ => vhi (ξ m) j * ‖s.H (ξ m) j (t : ℂ)‖) (Icc (-R) R)) →
            ContinuousOn (fun t : ℝ => ∑ j ∈ tset, vhi (ξ m) j * ‖s.H (ξ m) j (t : ℂ)‖) (Icc (-R) R) := by
          intro tset; induction tset using Finset.induction_on with
          | empty => intro _; simpa using continuousOn_const
          | @insert k tset hk ih =>
            intro ht
            have h1 : (fun t : ℝ => ∑ j ∈ insert k tset, vhi (ξ m) j * ‖s.H (ξ m) j (t : ℂ)‖) =
              fun t : ℝ => vhi (ξ m) k * ‖s.H (ξ m) k (t : ℂ)‖ +
                ∑ j ∈ tset, vhi (ξ m) j * ‖s.H (ξ m) j (t : ℂ)‖ := by
              ext t; exact Finset.sum_insert hk
            rw [h1]
            exact (ht k (Finset.mem_insert_self k tset)).add
              (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))
        exact hfin _ fun j hj => continuousOn_const.mul (hcont_j j hj).norm
      have hI1 : ∫ t in (-R)..R, ‖h (t : ℂ)‖ ≤
          (∫ t in (-R)..R, ‖rowSum (s.J (ξ m)) (vhi (ξ m)) (s.H (ξ m)) (t : ℂ)‖) + ε / 2 := by
        have hconst : ∫ _t in (-R)..R, ε / (4 * R) = ε / 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hRne : R ≠ 0 := hR_pos.ne'
          field_simp; ring
        rw [← hconst, ← intervalIntegral.integral_add
          (hcont_row.intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const]
        refine intervalIntegral.integral_mono_on (by linarith)
          (hcont_h.intervalIntegrable_of_Icc (by linarith))
          ((hcont_row.intervalIntegrable_of_Icc (by linarith)).add intervalIntegrable_const) fun t ht => ?_
        have htB : (t : ℂ) ∈ closedBall (0 : ℂ) R := by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 ht
        have htri := norm_sub_norm_le (h (t : ℂ)) (rowSum (s.J (ξ m)) (vhi (ξ m)) (s.H (ξ m)) (t : ℂ))
        rw [norm_sub_rev] at htri
        linarith [hdm _ htB]
      have hI2 : ∫ t in (-R)..R, ‖rowSum (s.J (ξ m)) (vhi (ξ m)) (s.H (ξ m)) (t : ℂ)‖ ≤
          ∑ j ∈ Finset.range (s.J (ξ m)), vhi (ξ m) j * ∫ t in (-R)..R, ‖s.H (ξ m) j (t : ℂ)‖ := by
        calc ∫ t in (-R)..R, ‖rowSum (s.J (ξ m)) (vhi (ξ m)) (s.H (ξ m)) (t : ℂ)‖
            ≤ ∫ t in (-R)..R, ∑ j ∈ Finset.range (s.J (ξ m)), vhi (ξ m) j * ‖s.H (ξ m) j (t : ℂ)‖ := by
              refine intervalIntegral.integral_mono_on (by linarith)
                (hcont_row.intervalIntegrable_of_Icc (by linarith))
                (hcont_sum.intervalIntegrable_of_Icc (by linarith)) fun t _ => ?_
              unfold rowSum
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hvhi0 _ _)]
          _ = ∑ j ∈ Finset.range (s.J (ξ m)), vhi (ξ m) j * ∫ t in (-R)..R, ‖s.H (ξ m) j (t : ℂ)‖ := by
              rw [intervalIntegral_sum_helper _ fun j hj =>
                ((hcont_j j hj).norm.intervalIntegrable_of_Icc (by linarith)).const_mul _]
              exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
      have hI3 : ∑ j ∈ Finset.range (s.J (ξ m)), vhi (ξ m) j * ∫ t in (-R)..R, ‖s.H (ξ m) j (t : ℂ)‖ ≤
          ∑ j ∈ Finset.range (s.J (ξ m)) with 2 * (d / 2) ≤ airyLambda (s.a (ξ m)) j,
            s.ω (ξ m) j * ∫ t in (-R)..R, ‖s.H (ξ m) j (t : ℂ)‖ := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun j _ => ?_
        have hInt0 : 0 ≤ ∫ t in (-R)..R, ‖s.H (ξ m) j (t : ℂ)‖ :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
        dsimp only [vhi]
        by_cases hgt : d < airyLambda (s.a (ξ m)) j
        · have hge : 2 * (d / 2) ≤ airyLambda (s.a (ξ m)) j := by linarith
          simp only [hgt, hge, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right (hvle _ _) hInt0
        · simp only [hgt, ↓reduceIte, zero_mul]
          split_ifs
          · exact mul_nonneg (s.ω_nonneg _ _) hInt0
          · exact le_rfl
      linarith
    -- Continuous `‖h‖ ≥ 0` with `∫_{-R}^R ‖h‖ = 0` forces `h(x) = 0`
    by_contra hne
    have hpos : 0 < ‖h (x : ℂ)‖ := norm_pos_iff.2 hne
    have hcont : Continuous (fun t : ℝ => ‖h (t : ℂ)‖) :=
      (hh.continuous.comp Complex.continuous_ofReal).norm
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (‖h (x : ℂ)‖ / 2) (half_pos hpos)
    set η : ℝ := min (δ / 2) (1 / 2)
    have hη : 0 < η := lt_min (half_pos hδ) (by norm_num)
    have hsub : Icc (x - η) (x + η) ⊆ Icc (-R) R := fun t ht => by
      have h1 : η ≤ 1 / 2 := min_le_right _ _
      constructor <;> linarith [ht.1, ht.2, le_abs_self x, neg_le_abs x]
    have hlow : ∀ t ∈ Icc (x - η) (x + η), ‖h (x : ℂ)‖ / 2 ≤ ‖h (t : ℂ)‖ := fun t ht => by
      have hdist : dist t x < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : η ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [ht.1, ht.2]
      have h2 := hball hdist
      rw [Real.dist_eq] at h2
      linarith [(abs_lt.1 h2).1]
    have hge_pos : (2 * η) * (‖h (x : ℂ)‖ / 2) ≤ ∫ t in (-R)..R, ‖h (t : ℂ)‖ := by
      have hint_sub : ∫ t in (x - η)..(x + η), ‖h (t : ℂ)‖ ≤ ∫ t in (-R)..R, ‖h (t : ℂ)‖ := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
        refine setIntegral_mono_set (hcont.integrableOn_Ioc) (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall fun t ht => ?_)
        have hmem := hsub ⟨ht.1.le, ht.2⟩
        exact ⟨by linarith [hmem.1, ht.1, le_abs_self x, neg_le_abs x, min_le_right (δ / 2) (1 / 2)], hmem.2⟩
      have hconst_le : ∫ _t in (x - η)..(x + η), ‖h (x : ℂ)‖ / 2 ≤ ∫ t in (x - η)..(x + η), ‖h (t : ℂ)‖ :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hcont.intervalIntegrable _ _) hlow
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show (x + η) - (x - η) = 2 * η by ring] at hconst_le
      exact hconst_le.trans hint_sub
    have hstrict : 0 < (2 * η) * (‖h (x : ℂ)‖ / 2) := by positivity
    linarith
  rwa [hh_zero] at hconv

/-- **Hardy condition for any locally uniform limit `g` of sub-weight sums (`spinnotes:L8a`,
lines 1498–1523):** combining `spinZ_L7_low_spin_subweight_diff`, `L8Seq.rowFacts_subweight_hardy`,
and `l8a_high_spin_subweight_tendsto_zero`, any entire limit `g` of `∑ v_{n,j} H̃_j` with
`0 ≤ v_{n,j} ≤ ω_j` satisfies `∫⁻ x, ‖airyQG g (x + i y)‖ₑ ≤ ofReal B` uniformly for `y > 0`. -/
lemma l8a_subweight_hardy (E' : SpinZEnclosures) {u₁ : ℕ → ℝ} {s : L8Seq} {W : ℕ → ℝ → ℝ}
    (hC1 : 0 < s.C1) (hfs : L8MovingFeasible u₁ s) (hL : L8aLimit s.J s.H s.F s.ω u₁ W)
    (hloc_spin : ∀ δ > 0, ∀ R : ℝ, 0 ≤ R →
      Tendsto (fun n => ∑ j ∈ Finset.range (s.J n) with 2 * δ ≤ airyLambda (s.a n) j,
        s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖) atTop (𝓝 0))
    {v : ℕ → ℕ → ℝ} (hv0 : ∀ n j, 0 ≤ v n j) (hvle : ∀ n j, v n j ≤ s.ω n j)
    {θ : ℕ → ℕ} {g : ℂ → ℂ} (hθ : StrictMono θ) (hg : Differentiable ℂ g)
    (hg_lim : TendstoLocallyUniformlyOn (fun m => rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m))) g atTop univ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 0 < y →
      ∫⁻ x : ℝ, ‖airyQG g ((x : ℂ) + (y : ℂ) * I)‖ₑ ≤ ENNReal.ofReal B := by
  have hadm : s.Admissible 1 := hfs.admissible hC1
  obtain ⟨W₀, -, hW_meas, -, ⟨CW_raw, hW_mass_raw⟩, hhardy_sub⟩ :=
    L8Seq.rowFacts_subweight_hardy E' hadm
  set CW : ℝ := max CW_raw 0
  have hCW0 : 0 ≤ CW := le_max_right _ _
  have hW_mass : ∀ n, ∫⁻ t, ENNReal.ofReal (W₀ n t) ≤ ENNReal.ofReal CW := fun n =>
    (hW_mass_raw n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨a₀_lo, C_lo, _, hC_lo, hlow_diff⟩ := spinZ_L7_low_spin_subweight_diff E' hC1
  refine ⟨CW, hCW0, fun y hy => ?_⟩
  -- For every `X > 0` and every `ε > 0`, show `∫⁻_{[-X, X]} ‖airyQG g (x + i y)‖ₑ ≤ ofReal (1 + ε) * ofReal CW + ofReal (2 * ε) * ofReal (2 * X)`
  have hseg : ∀ X : ℝ, 0 < X →
      ∫⁻ x in Icc (-X) X, ‖airyQG g ((x : ℂ) + (y : ℂ) * I)‖ₑ ≤ ENNReal.ofReal CW := by
    intro X hX
    have hstep : ∀ ε : ℝ, 0 < ε →
        ∫⁻ x in Icc (-X) X, ‖airyQG g ((x : ℂ) + (y : ℂ) * I)‖ₑ ≤
          ENNReal.ofReal (1 + ε) * ENNReal.ofReal CW + ENNReal.ofReal (2 * ε) * ENNReal.ofReal (2 * X) := by
      intro ε hε
      set R : ℝ := max 1 ((X + y) ^ 2 + 1)
      have hR1 : 1 ≤ R := le_max_left _ _
      -- Uniform bound on the multiplier `‖z * exp ((4 / 3) * I * z ^ 3)‖` for `z = x + i y`, `x ∈ [-X, X]`
      have hcont_mult : ContinuousOn (fun x : ℝ =>
          ‖((x : ℂ) + (y : ℂ) * I) * Complex.exp ((4 / 3 : ℂ) * I * ((x : ℂ) + (y : ℂ) * I) ^ 3)‖)
          (Icc (-X) X) := by fun_prop
      obtain ⟨M_mult, hM_mult_pos, hM_mult⟩ : ∃ M_mult : ℝ, 0 < M_mult ∧ ∀ x ∈ Icc (-X) X,
          ‖((x : ℂ) + (y : ℂ) * I) * Complex.exp ((4 / 3 : ℂ) * I * ((x : ℂ) + (y : ℂ) * I) ^ 3)‖ ≤
            M_mult := by
        obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : -X ≤ X)) hcont_mult
        refine ⟨‖((x₀ : ℂ) + (y : ℂ) * I) *
            Complex.exp ((4 / 3 : ℂ) * I * ((x₀ : ℂ) + (y : ℂ) * I) ^ 3)‖ + 1,
          by positivity, fun x hx => le_trans (hx₀ hx) (by linarith)⟩
      -- Choose `d ∈ (0, 1]` small enough that `M_mult * C_lo * (2 * d) * exp(C_lo * R^{3/2}) ≤ ε / 2`
      set K_d : ℝ := M_mult * C_lo * Real.exp (C_lo * R ^ (3 / 2 : ℝ))
      have hKd_pos : 0 < K_d := by positivity
      set d : ℝ := min 1 (ε / (4 * K_d))
      have hd : 0 < d := lt_min one_pos (by positivity)
      have hd1 : d ≤ 1 := min_le_left _ _
      have hd_bd : 2 * K_d * d ≤ ε / 2 := by
        have h1 : d ≤ ε / (4 * K_d) := min_le_right _ _
        have h2 : 2 * K_d * d ≤ 2 * K_d * (ε / (4 * K_d)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : 2 * K_d * (ε / (4 * K_d)) = ε / 2 := by field_simp [hKd_pos.ne']; ring
        linarith
      -- Split `v = vlo + vhi` at `airyLambda (s.a n) j ≤ d`
      let vlo : ℕ → ℕ → ℝ := fun n j => if airyLambda (s.a n) j ≤ d then v n j else 0
      let vhi : ℕ → ℕ → ℝ := fun n j => if d < airyLambda (s.a n) j then v n j else 0
      have hvlo0 : ∀ n j, 0 ≤ vlo n j := fun n j => by
        dsimp only [vlo]; split_ifs; exact hv0 n j; exact le_rfl
      have hvlo_le : ∀ n j, vlo n j ≤ s.ω n j := fun n j => by
        dsimp only [vlo]; split_ifs; exact hvle n j; exact s.ω_nonneg n j
      have hvlo_sum : ∀ n z,
          rowSum (s.J n) (vlo n) (s.H n) z =
            rowSum (s.J n) (v n) (s.H n) z - rowSum (s.J n) (vhi n) (s.H n) z := fun n z => by
        unfold rowSum
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [vlo, vhi]
        by_cases hle : airyLambda (s.a n) j ≤ d
        · have hnot : ¬ d < airyLambda (s.a n) j := not_lt.2 hle
          simp [hle, hnot]
        · have hlt : d < airyLambda (s.a n) j := lt_of_not_ge hle
          simp [hle, hlt]
      -- `rowSum (vhi) (H) → 0` locally uniformly, so `rowSum (vlo) (H) → g` uniformly on `closedBall 0 R`
      have hvhi_lim := l8a_high_spin_subweight_tendsto_zero E' hC1 hfs hL hloc_spin hv0 hvle hd
      have hvhi_sub : TendstoLocallyUniformlyOn
          (fun m => rowSum (s.J (θ m)) (vhi (θ m)) (s.H (θ m))) 0 atTop univ :=
        tendstoLocallyUniformlyOn_subseq hvhi_lim hθ
      have hvlo_lim : TendstoLocallyUniformlyOn
          (fun m => rowSum (s.J (θ m)) (vlo (θ m)) (s.H (θ m))) g atTop univ := by
        have hsub_lim : TendstoLocallyUniformlyOn
            (fun m z => rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m)) z -
              rowSum (s.J (θ m)) (vhi (θ m)) (s.H (θ m)) z) (g - 0) atTop univ :=
          hg_lim.sub hvhi_sub
        simpa only [sub_zero, ← hvlo_sum] using hsub_lim
      have hunif_lo := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hvlo_lim
        (closedBall 0 R) (subset_univ _) (isCompact_closedBall 0 R)
      have hev_lo : ∀ᶠ m in atTop, ∀ u ∈ closedBall (0 : ℂ) R,
          ‖g u - rowSum (s.J (θ m)) (vlo (θ m)) (s.H (θ m)) u‖ ≤ ε / (2 * M_mult) := by
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif_lo (ε / (2 * M_mult)) (by positivity)] with m hm u hu
        have := hm u hu
        rw [dist_eq_norm] at this
        exact this.le
      have haθ : Tendsto (fun m => s.a (θ m)) atTop atTop := hfs.tendsto_a.comp hθ.tendsto_atTop
      have hlogR : ∀ᶠ a : ℝ in atTop, R ≤ (Real.log a) ^ (2 / 3 : ℝ) := by
        simpa using eventually_le_log_rpow 1 R one_pos
      have ha_small : ∀ᶠ a : ℝ in atTop, a ^ (-(1 / 3 : ℝ)) ≤ d := by
        have ht : Tendsto (fun a : ℝ => a ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)
        exact ht.eventually (ge_mem_nhds hd)
      have hhardy_ev := hθ.tendsto_atTop.eventually
        (hhardy_sub vlo hvlo0 hvlo_le y hy X hX ε hε)
      have hev := hev_lo.and (hhardy_ev.and ((haθ.eventually_ge_atTop a₀_lo).and
        ((haθ.eventually hlogR).and ((haθ.eventually ha_small).and
          (haθ.eventually eventually_nuTilde_shifts)))))
      obtain ⟨m, hlo_m, hhardy_m, ha_lo, hlog_m, ha_sm, hsh_m⟩ := hev.exists
      set n := θ m
      set a := s.a n
      -- Pointwise bound on `x ∈ [-X, X]` at this single index `n`
      have hpt : ∀ x ∈ Icc (-X) X,
          ‖airyQG g ((x : ℂ) + (y : ℂ) * I)‖ₑ ≤
            ENNReal.ofReal (1 + ε) *
              (∫⁻ t, ENNReal.ofReal (poissonKernel x y t) * ENNReal.ofReal (W₀ n t)) +
            ENNReal.ofReal (2 * ε) := by
        intro x hx
        set z : ℂ := (x : ℂ) + (y : ℂ) * I
        set u : ℂ := -z ^ 2
        have hu_mem : u ∈ closedBall (0 : ℂ) R := by
          rw [mem_closedBall_zero_iff]
          have hzn : ‖z‖ ≤ X + y := by
            dsimp only [z]
            calc ‖(x : ℂ) + (y : ℂ) * I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
              _ = |x| + y := by rw [Complex.norm_real, Real.norm_eq_abs, norm_mul,
                    Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hy]
              _ ≤ X + y := by linarith [abs_le.2 hx]
          calc ‖u‖ = ‖z‖ ^ 2 := by dsimp only [u]; rw [norm_neg, norm_pow]
            _ ≤ (X + y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzn 2
            _ ≤ R := le_trans (by linarith) (le_max_right 1 _)
        have hdiff_lo : ‖rowSum (s.J n) (vlo n) (s.F n) u - rowSum (s.J n) (vlo n) (s.H n) u‖ ≤
            C_lo * (a ^ (-(1 / 3 : ℝ)) + d) * Real.exp (C_lo * R ^ (3 / 2 : ℝ)) := by
          have hv01 : ∀ j, 0 ≤ v n j ∧ v n j ≤ 1 := fun j =>
            ⟨hv0 n j, (hvle n j).trans (s.ω_le_one n j)⟩
          have h1 := hlow_diff ha_lo (N := s.N n) (μ := s.μ n)
            (by rw [hfs.N_eq n]; exact dvd_mul_right _ _)
            (by rw [hfs.N_eq n]; exact hsh_m.1)
            (by rw [hfs.μ_eq n]; exact hsh_m.2.1)
            (by rw [hfs.N_eq n, hfs.μ_eq n]; exact hsh_m.2.2)
            (hfs.test n) hR1 hlog_m hd hd1 hv01 (mem_closedBall_zero_iff.1 hu_mem)
          rw [hfs.mass_eq n, mul_one] at h1
          have hEq1 : rowSum (s.J n) (vlo n) (s.F n) u =
              ∑ j ∈ Finset.range (2 * airyJMax s.C1 a + 1),
                if airyLambda a j ≤ d then ((v n j : ℝ) : ℂ) * airyFTilde a (s.Φ n) (s.N n) (s.μ n) j 0 u
                else 0 := by
            unfold rowSum L8Seq.J L8Seq.F; dsimp only [vlo]
            exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [a]
          have hEq2 : rowSum (s.J n) (vlo n) (s.H n) u =
              ∑ j ∈ Finset.range (2 * airyJMax s.C1 a + 1),
                if airyLambda a j ≤ d then ((v n j : ℝ) : ℂ) * airyHShifted a (s.Φ n) (s.N n) (s.μ n) j 0 u
                else 0 := by
            unfold rowSum L8Seq.J L8Seq.H; dsimp only [vlo]
            exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [a]
          rw [hEq1, hEq2]; exact h1
        have hQG_diff : ‖airyQG g z‖ ≤ ‖airyQG (rowSum (s.J n) (vlo n) (s.F n)) z‖ + ε := by
          have hmult_le := hM_mult x hx
          have hsub_u : ‖g u - rowSum (s.J n) (vlo n) (s.F n) u‖ ≤
              ε / (2 * M_mult) + C_lo * (2 * d) * Real.exp (C_lo * R ^ (3 / 2 : ℝ)) := by
            have h1 := hlo_m u hu_mem
            have h2 : C_lo * (a ^ (-(1 / 3 : ℝ)) + d) * Real.exp (C_lo * R ^ (3 / 2 : ℝ)) ≤
                C_lo * (2 * d) * Real.exp (C_lo * R ^ (3 / 2 : ℝ)) := by
              have : a ^ (-(1 / 3 : ℝ)) + d ≤ 2 * d := by linarith
              gcongr
            have htri : ‖g u - rowSum (s.J n) (vlo n) (s.F n) u‖ ≤
                ‖g u - rowSum (s.J n) (vlo n) (s.H n) u‖ +
                  ‖rowSum (s.J n) (vlo n) (s.F n) u - rowSum (s.J n) (vlo n) (s.H n) u‖ := by
              have : g u - rowSum (s.J n) (vlo n) (s.F n) u =
                  (g u - rowSum (s.J n) (vlo n) (s.H n) u) -
                    (rowSum (s.J n) (vlo n) (s.F n) u - rowSum (s.J n) (vlo n) (s.H n) u) := by ring
              rw [this]; exact norm_sub_le _ _
            linarith
          have hQG_sub : ‖airyQG g z - airyQG (rowSum (s.J n) (vlo n) (s.F n)) z‖ ≤ ε := by
            have hfac : airyQG g z - airyQG (rowSum (s.J n) (vlo n) (s.F n)) z =
                (z * Complex.exp ((4 / 3 : ℂ) * I * z ^ 3)) *
                  (g u - rowSum (s.J n) (vlo n) (s.F n) u) := by
              unfold airyQG; dsimp only [u]; ring
            rw [hfac, norm_mul]
            calc ‖z * Complex.exp ((4 / 3 : ℂ) * I * z ^ 3)‖ *
                    ‖g u - rowSum (s.J n) (vlo n) (s.F n) u‖
                ≤ M_mult * (ε / (2 * M_mult) + C_lo * (2 * d) * Real.exp (C_lo * R ^ (3 / 2 : ℝ))) :=
                  mul_le_mul hmult_le hsub_u (norm_nonneg _) hM_mult_pos.le
              _ = ε / 2 + 2 * K_d * d := by
                  dsimp only [K_d]; field_simp [hM_mult_pos.ne']
              _ ≤ ε := by linarith
          linarith [norm_sub_norm_le (airyQG g z) (airyQG (rowSum (s.J n) (vlo n) (s.F n)) z)]
        have hhd := hhardy_m x hx
        rw [← ofReal_norm]
        calc ENNReal.ofReal ‖airyQG g z‖
            ≤ ENNReal.ofReal (‖airyQG (rowSum (s.J n) (vlo n) (s.F n)) z‖ + ε) :=
              ENNReal.ofReal_le_ofReal hQG_diff
          _ = ENNReal.ofReal ‖airyQG (rowSum (s.J n) (vlo n) (s.F n)) z‖ + ENNReal.ofReal ε :=
              ENNReal.ofReal_add (norm_nonneg _) hε.le
          _ ≤ (ENNReal.ofReal (1 + ε) *
                (∫⁻ t, ENNReal.ofReal (poissonKernel x y t) * ENNReal.ofReal (W₀ n t)) +
                ENNReal.ofReal ε) + ENNReal.ofReal ε := add_le_add hhd le_rfl
          _ = ENNReal.ofReal (1 + ε) *
                (∫⁻ t, ENNReal.ofReal (poissonKernel x y t) * ENNReal.ofReal (W₀ n t)) +
              ENNReal.ofReal (2 * ε) := by
              rw [add_assoc, ← ENNReal.ofReal_add hε.le hε.le, show ε + ε = 2 * ε by ring]
      -- Integrate `hpt` over `x ∈ Icc (-X) X` using Tonelli + `lintegral_poissonKernel_x`
      set Q : ℝ → ℝ≥0∞ := fun x => ∫⁻ t, ENNReal.ofReal (poissonKernel x y t) * ENNReal.ofReal (W₀ n t)
      have hK_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (poissonKernel p.1 y p.2)) := by
        refine ENNReal.measurable_ofReal.comp ?_
        unfold poissonKernel
        fun_prop
      have hW_prod : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (W₀ n p.2)) (volume.prod volume) :=
        (ENNReal.measurable_ofReal.comp_aemeasurable (hW_meas n)).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      have hQ_meas : AEMeasurable Q volume := (hK_meas.aemeasurable.mul hW_prod).lintegral_prod_right'
      have hQ_int : ∫⁻ x, Q x ≤ ENNReal.ofReal CW := by
        calc ∫⁻ x, Q x
            = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (poissonKernel x y t) * ENNReal.ofReal (W₀ n t) :=
              lintegral_lintegral_swap (hK_meas.aemeasurable.mul hW_prod)
          _ = ∫⁻ t, (∫⁻ x, ENNReal.ofReal (poissonKernel x y t)) * ENNReal.ofReal (W₀ n t) := by
              congr 1; ext t; exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
          _ = ∫⁻ t, ENNReal.ofReal (W₀ n t) := by
              congr 1; ext t; rw [lintegral_poissonKernel_x hy t, one_mul]
          _ ≤ ENNReal.ofReal CW := hW_mass n
      calc ∫⁻ x in Icc (-X) X, ‖airyQG g ((x : ℂ) + (y : ℂ) * I)‖ₑ
          ≤ ∫⁻ x in Icc (-X) X, (ENNReal.ofReal (1 + ε) * Q x + ENNReal.ofReal (2 * ε)) :=
            setLIntegral_mono' measurableSet_Icc hpt
        _ = ENNReal.ofReal (1 + ε) * (∫⁻ x in Icc (-X) X, Q x) +
              ENNReal.ofReal (2 * ε) * volume (Icc (-X) X) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul'' _ hQ_meas.restrict,
              setLIntegral_const]
        _ ≤ ENNReal.ofReal (1 + ε) * ENNReal.ofReal CW +
              ENNReal.ofReal (2 * ε) * ENNReal.ofReal (2 * X) := by
            rw [Real.volume_Icc, show X - -X = 2 * X by ring]
            exact add_le_add (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans hQ_int) _) le_rfl
    -- Let `ε ↓ 0`
    have htend : Tendsto (fun k : ℕ =>
        ENNReal.ofReal ((1 + 1 / ((k : ℝ) + 1)) * CW + (2 * (1 / ((k : ℝ) + 1))) * (2 * X)))
        atTop (𝓝 (ENNReal.ofReal CW)) := by
      have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      have hr : Tendsto (fun k : ℕ =>
          (1 + 1 / ((k : ℝ) + 1)) * CW + (2 * (1 / ((k : ℝ) + 1))) * (2 * X)) atTop (𝓝 CW) := by
        have h1 : Tendsto (fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) * CW) atTop (𝓝 CW) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).mul_const CW
        have h2 : Tendsto (fun k : ℕ => (2 * (1 / ((k : ℝ) + 1))) * (2 * X)) atTop (𝓝 0) := by
          simpa using (h0.const_mul 2).mul_const (2 * X)
        simpa using h1.add h2
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
    refine ge_of_tendsto htend (Eventually.of_forall fun k => ?_)
    have hεk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h1 := hstep (1 / ((k : ℝ) + 1)) hεk
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + 1 / ((k : ℝ) + 1)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (1 / ((k : ℝ) + 1))),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
    exact h1
  -- Let `X → ∞` via monotone convergence on `Icc (-(k+1)) (k+1)`
  have hg_cont : Continuous g := hg.continuous
  set φ : ℝ → ℝ≥0∞ := fun x => ‖airyQG g ((x : ℂ) + (y : ℂ) * I)‖ₑ
  have hφm : Measurable φ := by
    refine Continuous.measurable ?_
    have hcont_qg : Continuous fun x : ℝ => airyQG g ((x : ℂ) + (y : ℂ) * I) := by
      unfold airyQG
      have h1 : Continuous fun x : ℝ => ((x : ℂ) + (y : ℂ) * I) := by fun_prop
      have h2 : Continuous fun x : ℝ => -(((x : ℂ) + (y : ℂ) * I) ^ 2) := by fun_prop
      exact (h1.mul (hg_cont.comp h2)).mul (by fun_prop)
    exact continuous_eNorm.comp hcont_qg
  have hsup : (⨆ n : ℕ, (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator φ) = φ := by
    ext x
    rw [iSup_apply]
    refine le_antisymm (iSup_le fun n => Set.indicator_le_self _ _ x) ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine le_iSup_of_le n ?_
    have hx : x ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
      ⟨by linarith [(abs_lt.1 hn).1], by linarith [(abs_lt.1 hn).2]⟩
    rw [Set.indicator_of_mem hx]
  have hmono : Monotone fun n : ℕ => (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator φ := by
    intro m n hmn x
    have hsub : Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) ⊆ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      intro t ht
      exact ⟨by linarith [ht.1, (Nat.cast_le (α := ℝ)).2 hmn],
        by linarith [ht.2, (Nat.cast_le (α := ℝ)).2 hmn]⟩
    exact Set.indicator_le_indicator_of_subset hsub (fun _ => zero_le) x
  change ∫⁻ x : ℝ, φ x ≤ ENNReal.ofReal CW
  rw [← hsup]
  simp_rw [iSup_apply]
  rw [lintegral_iSup (fun n => hφm.indicator measurableSet_Icc) hmono]
  refine iSup_le fun n => ?_
  rw [lintegral_indicator measurableSet_Icc]
  exact hseg ((n : ℝ) + 1) (by positivity)

/-- **Classification of all sub-weight limits (`spinnotes:L8a`, lines 1492–1527):**
every locally uniform entire limit `g` of `∑ v_{n,j} H̃_j` (`0 ≤ v_{n,j} ≤ ω_j`) along a
subsequence `θ` where `𝓗 (θ m) → f` is a nonnegative real multiple of `airyExtremal`. -/
lemma l8a_subweight_eq_smul_airyExtremal (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    {u₁ : ℕ → ℝ} {s : L8Seq} {W : ℕ → ℝ → ℝ} (hC1 : 0 < s.C1)
    (hu₁ : Tendsto u₁ atTop (𝓝 (airyZero 1))) (hfs : L8MovingFeasible u₁ s)
    (hL : L8aLimit s.J s.H s.F s.ω u₁ W)
    (hloc_spin : ∀ δ > 0, ∀ R : ℝ, 0 ≤ R →
      Tendsto (fun n => ∑ j ∈ Finset.range (s.J n) with 2 * δ ≤ airyLambda (s.a n) j,
        s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖) atTop (𝓝 0))
    {v : ℕ → ℕ → ℝ} (hv0 : ∀ n j, 0 ≤ v n j) (hvle : ∀ n j, v n j ≤ s.ω n j)
    {θ : ℕ → ℕ} {g : ℂ → ℂ} (hθ : StrictMono θ) (hg : Differentiable ℂ g)
    (hg_lim : TendstoLocallyUniformlyOn (fun m => rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m))) g atTop univ) :
    ∃ lam : ℝ, 0 ≤ lam ∧ g = lam • airyExtremal := by
  have hadm : s.Admissible 1 := hfs.admissible hC1
  -- Extract a further subsequence along which `𝓗` also converges to some `f` (`∫ Re f = 0`)
  obtain ⟨ψ, f, hψ, hf, hf_lim⟩ := hL.toL8RowFacts.exists_subseq_limit hθ
  set ξ : ℕ → ℕ := θ ∘ ψ
  have hξ : StrictMono ξ := hθ.comp hψ
  have hg_lim' : TendstoLocallyUniformlyOn (fun m => rowSum (s.J (ξ m)) (v (ξ m)) (s.H (ξ m))) g atTop univ :=
    tendstoLocallyUniformlyOn_subseq hg_lim hψ
  -- Complementary sub-weights `v' = ω - v`, converging to `f - g`
  let v' : ℕ → ℕ → ℝ := fun n j => s.ω n j - v n j
  have hv'0 : ∀ n j, 0 ≤ v' n j := fun n j => sub_nonneg.2 (hvle n j)
  have hv'le : ∀ n j, v' n j ≤ s.ω n j := fun n j => sub_le_self _ (hv0 n j)
  have hfg_lim : TendstoLocallyUniformlyOn
      (fun m => rowSum (s.J (ξ m)) (v' (ξ m)) (s.H (ξ m))) (f - g) atTop univ := by
    have hsub := hf_lim.sub hg_lim'
    have heq : (fun m => rowSum (s.J (ξ m)) (v' (ξ m)) (s.H (ξ m))) =
        fun m z => rowSum (s.J (ξ m)) (s.ω (ξ m)) (s.H (ξ m)) z -
          rowSum (s.J (ξ m)) (v (ξ m)) (s.H (ξ m)) z := by
      ext m z; unfold rowSum; dsimp only [v']
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rwa [heq]
  -- Airy class + integrability + band nonnegativity for `g` and `f - g`
  obtain ⟨Bg, hBg0, hBg⟩ := l8a_subweight_hardy E' hC1 hfs hL hloc_spin hv0 hvle hξ hg hg_lim'
  have hconj_g := l8a_subweight_conj hadm hξ hg_lim'
  obtain ⟨Cg, νg, hCg, hbg, hreal_g⟩ := airy_lemHp_class hg hconj_g hBg0 hBg
  have hint_g := l8a_subweight_integrable E hC1 hu₁ hfs hv0 hvle hξ hg hg_lim'
  have hpos_g := l8a_subweight_nonneg E hC1 hu₁ hfs hv0 hvle hξ hg hg_lim'
  have hIg_nn : 0 ≤ ∫ x : ℝ, (g (x : ℂ)).re :=
    airyClass_integral_nonneg hg hint_g hCg hbg hreal_g hpos_g
  obtain ⟨Bfg, hBfg0, hBfg⟩ := l8a_subweight_hardy E' hC1 hfs hL hloc_spin hv'0 hv'le hξ (hf.sub hg) hfg_lim
  have hconj_fg := l8a_subweight_conj hadm hξ hfg_lim
  obtain ⟨Cfg, νfg, hCfg, hbfg, hreal_fg⟩ := airy_lemHp_class (hf.sub hg) hconj_fg hBfg0 hBfg
  have hint_fg := l8a_subweight_integrable E hC1 hu₁ hfs hv'0 hv'le hξ (hf.sub hg) hfg_lim
  have hpos_fg := l8a_subweight_nonneg E hC1 hu₁ hfs hv'0 hv'le hξ (hf.sub hg) hfg_lim
  have hIfg_nn : 0 ≤ ∫ x : ℝ, ((f - g) (x : ℂ)).re :=
    airyClass_integral_nonneg (hf.sub hg) hint_fg hCfg hbfg hreal_fg hpos_fg
  have hIf_int : Integrable (fun x : ℝ => (f (x : ℂ)).re) := (hL.limit_integrable hξ hf hf_lim).re
  have hIg_int : Integrable (fun x : ℝ => (g (x : ℂ)).re) := hint_g.re
  have hIf_zero : (∫ x : ℝ, (f (x : ℂ)).re) = 0 := hL.limit_integral_eq_zero hξ hf hf_lim
  have hsub_int : (∫ x : ℝ, ((f - g) (x : ℂ)).re) =
      (∫ x : ℝ, (f (x : ℂ)).re) - ∫ x : ℝ, (g (x : ℂ)).re := by
    have : (fun x : ℝ => ((f - g) (x : ℂ)).re) = fun x : ℝ => (f (x : ℂ)).re - (g (x : ℂ)).re := by
      ext x; simp
    rw [this, integral_sub hIf_int hIg_int]
  have hIg_le : ∫ x : ℝ, (g (x : ℂ)).re ≤ 0 := by linarith
  by_cases hg_ne : ∃ z : ℂ, g z ≠ 0
  · obtain ⟨c, hc, hge⟩ := (airy_sign_equality_iff (f := g)).1
      ⟨hg, hint_g, ⟨Cg, νg, hCg, hbg⟩, hreal_g, hpos_g, hIg_le, hg_ne⟩
    refine ⟨-c, by linarith, funext fun u => ?_⟩
    simpa [Pi.smul_apply, Complex.real_smul] using hge u
  · push Not at hg_ne
    refine ⟨0, le_rfl, funext fun u => ?_⟩
    simp [hg_ne u]

/-! ### Section 3: Pointwise no-cancellation, normalisation `c = 1/(2 A_*)`, and full-sequence convergence -/

/-- **Pointwise no-cancellation (`spinnotes:L8a`, lines 1529–1537):**
for every real `u : ℝ`, `∑_{j < J n} ω_j ‖H̃_j(u)‖ - ‖𝓗_n(u)‖ → 0` as `n → ∞`. -/
lemma l8a_pointwise_no_cancel (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) {u₁ : ℕ → ℝ}
    {s : L8Seq} {W : ℕ → ℝ → ℝ} (hC1 : 0 < s.C1) (hu₁ : Tendsto u₁ atTop (𝓝 (airyZero 1)))
    (hfs : L8MovingFeasible u₁ s) (hL : L8aLimit s.J s.H s.F s.ω u₁ W)
    (hloc_spin : ∀ δ > 0, ∀ R : ℝ, 0 ≤ R →
      Tendsto (fun n => ∑ j ∈ Finset.range (s.J n) with 2 * δ ≤ airyLambda (s.a n) j,
        s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖) atTop (𝓝 0))
    (u : ℝ) :
    Tendsto (fun n => (∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
        ‖rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)‖) atTop (𝓝 0) := by
  let vpos : ℕ → ℕ → ℝ := fun n j => if 0 ≤ (s.H n j (u : ℂ)).re then s.ω n j else 0
  let vneg : ℕ → ℕ → ℝ := fun n j => if (s.H n j (u : ℂ)).re < 0 then s.ω n j else 0
  have hvp0 : ∀ n j, 0 ≤ vpos n j := fun n j => by dsimp only [vpos]; split_ifs; exact s.ω_nonneg n j; exact le_rfl
  have hvple : ∀ n j, vpos n j ≤ s.ω n j := fun n j => by dsimp only [vpos]; split_ifs; exact le_rfl; exact s.ω_nonneg n j
  have hvn0 : ∀ n j, 0 ≤ vneg n j := fun n j => by dsimp only [vneg]; split_ifs; exact s.ω_nonneg n j; exact le_rfl
  have hvnle : ∀ n j, vneg n j ≤ s.ω n j := fun n j => by dsimp only [vneg]; split_ifs; exact le_rfl; exact s.ω_nonneg n j
  have hadm : s.Admissible 1 := hfs.admissible hC1
  refine tendsto_of_subseq_subseq fun φ hφ => ?_
  -- Extract a further subsequence `ψ` along which `vpos` and `vneg` sums both converge
  obtain ⟨ψ₁, gpos, hψ₁, hgpos, hlim_pos⟩ := l8a_subweight_exists_limit E' hadm hvp0 hvple hφ
  obtain ⟨ψ₂, gneg, hψ₂, hgneg, hlim_neg⟩ :=
    l8a_subweight_exists_limit E' hadm hvn0 hvnle (hφ.comp hψ₁)
  set ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
  have hψ : StrictMono ψ := hψ₁.comp hψ₂
  set ξ : ℕ → ℕ := φ ∘ ψ
  have hξ : StrictMono ξ := hφ.comp hψ
  have hlim_pos' : TendstoLocallyUniformlyOn
      (fun m => rowSum (s.J (ξ m)) (vpos (ξ m)) (s.H (ξ m))) gpos atTop univ :=
    tendstoLocallyUniformlyOn_subseq hlim_pos hψ₂
  have hlim_neg' : TendstoLocallyUniformlyOn
      (fun m => rowSum (s.J (ξ m)) (vneg (ξ m)) (s.H (ξ m))) gneg atTop univ := hlim_neg
  obtain ⟨lp, hlp0, rfl⟩ := l8a_subweight_eq_smul_airyExtremal E E' hC1 hu₁ hfs hL hloc_spin hvp0 hvple hξ hgpos hlim_pos'
  obtain ⟨ln, hln0, rfl⟩ := l8a_subweight_eq_smul_airyExtremal E E' hC1 hu₁ hfs hL hloc_spin hvn0 hvnle hξ hgneg hlim_neg'
  refine ⟨ψ, hψ, ?_⟩
  -- Define `P m = (rowSum vpos (u)).re ≥ 0` and `N m = -(rowSum vneg (u)).re ≥ 0`
  set P : ℕ → ℝ := fun m => (rowSum (s.J (ξ m)) (vpos (ξ m)) (s.H (ξ m)) (u : ℂ)).re
  set N : ℕ → ℝ := fun m => -(rowSum (s.J (ξ m)) (vneg (ξ m)) (s.H (ξ m)) (u : ℂ)).re
  have hP_nn : ∀ m, 0 ≤ P m := fun m => by
    dsimp only [P]; unfold rowSum; simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    refine Finset.sum_nonneg fun j _ => ?_
    dsimp only [vpos]; split_ifs with h
    · exact mul_nonneg (s.ω_nonneg _ _) h
    · simp
  have hN_nn : ∀ m, 0 ≤ N m := fun m => by
    dsimp only [N]; unfold rowSum; simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_nonneg fun j _ => ?_
    dsimp only [vneg]; split_ifs with h
    · have := mul_nonpos_of_nonneg_of_nonpos (s.ω_nonneg (ξ m) j) h.le; linarith
    · simp
  have hP_lim : Tendsto P atTop (𝓝 (lp * (airyExtremal (u : ℂ)).re)) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp (hlim_pos'.tendsto_at (mem_univ (u : ℂ)))
    simpa [Function.comp_def, P, Pi.smul_apply, Complex.real_smul] using h1
  have hN_lim : Tendsto N atTop (𝓝 (-(ln * (airyExtremal (u : ℂ)).re))) := by
    have h1 := (Complex.continuous_re.continuousAt.tendsto.comp
      (hlim_neg'.tendsto_at (mem_univ (u : ℂ)))).neg
    simpa [Function.comp_def, N, Pi.smul_apply, Complex.real_smul] using h1
  have hmin_lim : Tendsto (fun m => 2 * min (P m) (N m)) atTop (𝓝 0) := by
    have hP_ge : 0 ≤ lp * (airyExtremal (u : ℂ)).re := ge_of_tendsto hP_lim (Eventually.of_forall hP_nn)
    have hN_ge : 0 ≤ -(ln * (airyExtremal (u : ℂ)).re) := ge_of_tendsto hN_lim (Eventually.of_forall hN_nn)
    have hmin_zero : min (lp * (airyExtremal (u : ℂ)).re) (-(ln * (airyExtremal (u : ℂ)).re)) = 0 := by
      rcases lt_trichotomy ((airyExtremal (u : ℂ)).re) 0 with hlt | heq | hgt
      · have hlp_z : lp * (airyExtremal (u : ℂ)).re = 0 :=
          le_antisymm (mul_nonpos_of_nonneg_of_nonpos hlp0 hlt.le) hP_ge
        rw [hlp_z, min_eq_left hN_ge]
      · simp [heq]
      · have hln_z : -(ln * (airyExtremal (u : ℂ)).re) = 0 :=
          le_antisymm (by linarith [mul_nonneg hln0 hgt.le]) hN_ge
        rw [hln_z, min_eq_right hP_ge]
    have h1 := (hP_lim.min hN_lim).const_mul 2
    simpa [hmin_zero] using h1
  -- Eventually all `s.H (ξ m) j (u : ℂ)` are real, so the difference equals `2 * min (P m) (N m)`
  have hev_eq : ∀ᶠ m in atTop,
      (∑ j ∈ Finset.range (s.J (ξ m)), s.ω (ξ m) j * ‖s.H (ξ m) j (u : ℂ)‖) -
        ‖rowSum (s.J (ξ m)) (s.ω (ξ m)) (s.H (ξ m)) (u : ℂ)‖ = 2 * min (P m) (N m) := by
    have hball : (u : ℂ) ∈ ball (0 : ℂ) (|u| + 1) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
    filter_upwards [hξ.tendsto_atTop.eventually (hL.conj_symm (|u| + 1) (by positivity))] with m hconj
    have him0 : ∀ j < s.J (ξ m), (s.H (ξ m) j (u : ℂ)).im = 0 := fun j hj => by
      have h1 := hconj j hj (u : ℂ) hball
      rw [Complex.conj_ofReal] at h1
      have h2 := congrArg Complex.im h1
      simp only [Complex.conj_im] at h2
      linarith
    have hnorm_j : ∀ j ∈ Finset.range (s.J (ξ m)),
        ‖s.H (ξ m) j (u : ℂ)‖ = |(s.H (ξ m) j (u : ℂ)).re| := fun j hj => by
      have hi := him0 j (Finset.mem_range.1 hj)
      have heq : s.H (ξ m) j (u : ℂ) = ((s.H (ξ m) j (u : ℂ)).re : ℂ) := Complex.ext rfl hi
      conv_lhs => rw [heq]
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hrow_im : (rowSum (s.J (ξ m)) (s.ω (ξ m)) (s.H (ξ m)) (u : ℂ)).im = 0 := by
      unfold rowSum; simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      exact Finset.sum_eq_zero fun j hj => by rw [him0 j (Finset.mem_range.1 hj), mul_zero]
    have hnorm_row : ‖rowSum (s.J (ξ m)) (s.ω (ξ m)) (s.H (ξ m)) (u : ℂ)‖ = |P m - N m| := by
      have heq : rowSum (s.J (ξ m)) (s.ω (ξ m)) (s.H (ξ m)) (u : ℂ) =
          ((rowSum (s.J (ξ m)) (s.ω (ξ m)) (s.H (ξ m)) (u : ℂ)).re : ℂ) := Complex.ext rfl hrow_im
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      congr 1
      dsimp only [P, N]; unfold rowSum
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, sub_neg_eq_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [vpos, vneg]
      by_cases h : 0 ≤ (s.H (ξ m) j (u : ℂ)).re
      · have hnot : ¬ (s.H (ξ m) j (u : ℂ)).re < 0 := not_lt.2 h
        simp [h, hnot]
      · have hlt : (s.H (ξ m) j (u : ℂ)).re < 0 := lt_of_not_ge h
        simp [h, hlt]
    have hsum_abs : ∑ j ∈ Finset.range (s.J (ξ m)), s.ω (ξ m) j * ‖s.H (ξ m) j (u : ℂ)‖ = P m + N m := by
      rw [Finset.sum_congr rfl fun j hj => by rw [hnorm_j j hj]]
      dsimp only [P, N]; unfold rowSum
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [vpos, vneg]
      by_cases h : 0 ≤ (s.H (ξ m) j (u : ℂ)).re
      · have hnot : ¬ (s.H (ξ m) j (u : ℂ)).re < 0 := not_lt.2 h
        simp [h, hnot, abs_of_nonneg h]
      · have hlt : (s.H (ξ m) j (u : ℂ)).re < 0 := lt_of_not_ge h
        simp [h, hlt, abs_of_neg hlt]
    rw [hsum_abs, hnorm_row]
    rcases le_total (P m) (N m) with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.2 h), min_eq_right h]; ring
  exact hmin_lim.congr' (hev_eq.mono fun _ h => h.symm)

/-- **Window absolute integral convergence along any convergent subsequence (`spinnotes:L8a`,
lines 1538–1540):** along `θ` with `𝓗 (θ m) → f`, for every `R ≥ 0`,
`∫_{t ≤ 10a} p_{θ m, R} |H_{θ m}| dν̃_V → 2 ∫_{-R}^R ‖f(u)‖ du`. -/
lemma l8a_window_abs_tendsto (E : SpinZAuxEnclosure) {u₁ : ℕ → ℝ} {s : L8Seq} {W : ℕ → ℝ → ℝ}
    (hC1 : 0 < s.C1) (hu₁ : Tendsto u₁ atTop (𝓝 (airyZero 1))) (hfs : L8MovingFeasible u₁ s)
    (hL : L8aLimit s.J s.H s.F s.ω u₁ W)
    (hnc : ∀ u : ℝ, Tendsto (fun n => (∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
        ‖rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)‖) atTop (𝓝 0))
    {θ : ℕ → ℕ} {f : ℂ → ℂ} (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hconv : TendstoLocallyUniformlyOn (fun m => rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m))) f atTop univ)
    {R : ℝ} (hR0 : 0 ≤ R) :
    Tendsto (fun m => ∫ u in (-R)..R,
        |(∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖) - ‖f (u : ℂ)‖|)
      atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ p in l8aS10 (s.a (θ m)),
        l8aRetain s.C1 (s.a (θ m)) R p * |l8aHn s (θ m) p| ∂(nuTildeV (s.a (θ m))))
      atTop (𝓝 (2 * ∫ u in (-R)..R, ‖f (u : ℂ)‖)) := by
  obtain ⟨a_L5, C_L5, hC_L5, ha_L5, hL5⟩ := spinZ_L5_eqL28 E
  obtain ⟨a_c, C_c, ha_c, hC_c, hCardy⟩ := cardySliceRatio_window_bounds (C1 := s.C1) (K2 := 1) hC1 one_pos
  have haθ : Tendsto (fun m => s.a (θ m)) atTop atTop := hfs.tendsto_a.comp hθ.tendsto_atTop
  have hM_u1 : ∀ᶠ n in atTop, |u₁ n| ≤ |airyZero 1| + 1 :=
    ((continuous_abs.continuousAt.tendsto.comp hu₁).eventually
      (Iio_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  -- Step 1: Dominated convergence on `Ioc (-R) R` for `|(∑ ω_j ‖H̃_j(u)‖) - ‖f(u)‖|`
  obtain ⟨C_bdd, hC_bdd⟩ := hL.bdd (R + 1) (by linarith)
  have hcont_f : Continuous (fun u : ℝ => ‖f (u : ℂ)‖) :=
    (hf.continuous.comp Complex.continuous_ofReal).norm
  have hdom_bd : ∀ᶠ m in atTop, ∀ u ∈ Icc (-R) R,
      ∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖ ≤ C_bdd := by
    filter_upwards [hθ.tendsto_atTop.eventually hC_bdd] with m hm u hu
    have huB : (u : ℂ) ∈ ball (0 : ℂ) (R + 1) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_le.2 hu]
    refine (Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_left (norm_nonneg _) (s.ω_le_one _ _)).trans (hm (u : ℂ) huB)
  have hhol_m := hθ.tendsto_atTop.eventually (hL.hol (R + 1) (by linarith))
  have hL1_diff : Tendsto (fun m => ∫ u in (-R)..R,
        |(∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖) - ‖f (u : ℂ)‖|)
      atTop (𝓝 0) := by
    have heq_int : ∀ m, ∫ u in (-R)..R,
          |(∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖) - ‖f (u : ℂ)‖| =
        ∫ u in Ioc (-R) R,
          |(∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖) - ‖f (u : ℂ)‖| :=
      fun m => intervalIntegral.integral_of_le (by linarith)
    simp_rw [heq_int]
    have hzero : ∫ _u in Ioc (-R) R, (0 : ℝ) = 0 := by simp
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => max C_bdd 0 + ‖f (u : ℂ)‖) ?_ ?_ ?_ ?_
    · filter_upwards [hhol_m] with m hholm
      have hcont_j : ∀ j ∈ Finset.range (s.J (θ m)),
          ContinuousOn (fun u : ℝ => ‖s.H (θ m) j (u : ℂ)‖) (Icc (-R) R) := fun j hj => by
        refine ((hholm j (Finset.mem_range.1 hj)).continuousOn.comp
          Complex.continuous_ofReal.continuousOn fun u hu => ?_).norm
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_le.2 hu]
      have hcont_sum : ContinuousOn
          (fun u : ℝ => ∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖) (Icc (-R) R) := by
        have hfin : ∀ tset : Finset ℕ,
            (∀ j ∈ tset, ContinuousOn (fun u : ℝ => s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖) (Icc (-R) R)) →
            ContinuousOn (fun u : ℝ => ∑ j ∈ tset, s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖) (Icc (-R) R) := by
          intro tset; induction tset using Finset.induction_on with
          | empty => intro _; simpa using continuousOn_const
          | @insert k tset hk ih =>
            intro ht
            have h1 : (fun u : ℝ => ∑ j ∈ insert k tset, s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖) =
              fun u : ℝ => s.ω (θ m) k * ‖s.H (θ m) k (u : ℂ)‖ +
                ∑ j ∈ tset, s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖ := by ext u; exact Finset.sum_insert hk
            rw [h1]
            exact (ht k (Finset.mem_insert_self k tset)).add (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))
        exact hfin _ fun j hj => continuousOn_const.mul (hcont_j j hj)
      exact ((hcont_sum.sub hcont_f.continuousOn).abs.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [hdom_bd] with m hm
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
      have hu_cc : u ∈ Icc (-R) R := ⟨hu.1.le, hu.2⟩
      have hnn : 0 ≤ ∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖ :=
        Finset.sum_nonneg fun j _ => mul_nonneg (s.ω_nonneg _ _) (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_abs]
      calc |(∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖) - ‖f (u : ℂ)‖|
          ≤ |∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖| + |‖f (u : ℂ)‖| :=
            abs_sub _ _
        _ = (∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖) + ‖f (u : ℂ)‖ := by
            rw [abs_of_nonneg hnn, abs_of_nonneg (norm_nonneg _)]
        _ ≤ max C_bdd 0 + ‖f (u : ℂ)‖ := add_le_add ((hm u hu_cc).trans (le_max_left _ _)) le_rfl
    · exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add hcont_f.integrableOn_Ioc
    · refine ae_of_all _ fun u => ?_
      have h1 : Tendsto (fun m => (∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖) -
            ‖rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m)) (u : ℂ)‖) atTop (𝓝 0) :=
        (hnc u).comp hθ.tendsto_atTop
      have h2 : Tendsto (fun m => ‖rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m)) (u : ℂ)‖ - ‖f (u : ℂ)‖)
          atTop (𝓝 0) := by
        simpa using ((hconv.tendsto_at (mem_univ (u : ℂ))).norm).sub (tendsto_const_nhds (x := ‖f (u : ℂ)‖))
      have h3 : Tendsto (fun m => (∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖) -
            ‖f (u : ℂ)‖) atTop (𝓝 0) := by
        simpa [sub_add_sub_cancel] using h1.add h2
      simpa using h3.abs
  -- Step 2: deduce `2 * ∑ ω_j ∫_{-R}^R ‖H̃_j‖ → 2 * ∫_{-R}^R ‖f‖`
  have h1D_lim : Tendsto (fun m => 2 * ∑ j ∈ Finset.range (s.J (θ m)),
        s.ω (θ m) j * ∫ u in (-R)..R, ‖s.H (θ m) j (u : ℂ)‖)
      atTop (𝓝 (2 * ∫ u in (-R)..R, ‖f (u : ℂ)‖)) := by
    refine Tendsto.const_mul 2 ?_
    have hdiff_0 : Tendsto (fun m => (∑ j ∈ Finset.range (s.J (θ m)),
          s.ω (θ m) j * ∫ u in (-R)..R, ‖s.H (θ m) j (u : ℂ)‖) - ∫ u in (-R)..R, ‖f (u : ℂ)‖)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hL1_diff
      filter_upwards [hhol_m] with m hholm
      have hcont_j : ∀ j ∈ Finset.range (s.J (θ m)),
          ContinuousOn (fun u : ℝ => ‖s.H (θ m) j (u : ℂ)‖) (Icc (-R) R) := fun j hj => by
        refine ((hholm j (Finset.mem_range.1 hj)).continuousOn.comp
          Complex.continuous_ofReal.continuousOn fun u hu => ?_).norm
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_le.2 hu]
      have hII_sum : IntervalIntegrable
          (fun u : ℝ => ∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖)
          volume (-R) R := by
        have hfin : ∀ tset : Finset ℕ,
            (∀ j ∈ tset, IntervalIntegrable (fun u : ℝ => s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖) volume (-R) R) →
            IntervalIntegrable (fun u : ℝ => ∑ j ∈ tset, s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖) volume (-R) R := by
          intro tset; induction tset using Finset.induction_on with
          | empty => intro _; simp
          | @insert k tset hk ih =>
            intro ht
            have h1 : (fun u : ℝ => ∑ j ∈ insert k tset, s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖) =
              fun u : ℝ => s.ω (θ m) k * ‖s.H (θ m) k (u : ℂ)‖ +
                ∑ j ∈ tset, s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖ := by ext u; exact Finset.sum_insert hk
            rw [h1]
            exact (ht k (Finset.mem_insert_self k tset)).add (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))
        exact hfin _ fun j hj => ((hcont_j j hj).intervalIntegrable_of_Icc (by linarith)).const_mul _
      have hsum_int : ∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ∫ u in (-R)..R, ‖s.H (θ m) j (u : ℂ)‖ =
          ∫ u in (-R)..R, ∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ‖s.H (θ m) j (u : ℂ)‖ := by
        rw [intervalIntegral_sum_helper _ fun j hj =>
          ((hcont_j j hj).intervalIntegrable_of_Icc (by linarith)).const_mul _]
        exact Finset.sum_congr rfl fun j _ => (intervalIntegral.integral_const_mul _ _).symm
      rw [Real.norm_eq_abs, hsum_int, ← intervalIntegral.integral_sub hII_sum (hcont_f.intervalIntegrable _ _)]
      exact intervalIntegral.abs_integral_le_integral_abs (by linarith)
    simpa using hdiff_0.add (tendsto_const_nhds (x := ∫ u in (-R)..R, ‖f (u : ℂ)‖))
  -- Step 3: Cardy replacement via `l8_slice_window_abs_sub_le`
  have h2D_diff : Tendsto (fun m =>
        (∫ p in l8aS10 (s.a (θ m)), l8aRetain s.C1 (s.a (θ m)) R p * |l8aHn s (θ m) p|
          ∂(nuTildeV (s.a (θ m)))) -
          2 * ∑ j ∈ Finset.range (s.J (θ m)), s.ω (θ m) j * ∫ u in (-R)..R, ‖s.H (θ m) j (u : ℂ)‖)
      atTop (𝓝 0) := by
    have herr_lim : Tendsto (fun a : ℝ =>
        (C_c * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)) *
          ((1 + C_L5 * (a ^ 42)⁻¹) / (1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun a : ℝ => C_c * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)))
          atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_mul_log_rpow (p := 1 / 3) (q := 2 / 3) (by norm_num)).const_mul C_c
      have h2 : Tendsto (fun a : ℝ => (1 + C_L5 * (a ^ 42)⁻¹) / (1 / 2 : ℝ)) atTop (𝓝 2) := by
        have h42 : Tendsto (fun a : ℝ => C_L5 * (a ^ 42)⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 42 ≠ 0))).const_mul C_L5
        have := ((tendsto_const_nhds (x := (1 : ℝ))).add h42).div_const (1 / 2 : ℝ)
        simpa [div_eq_mul_inv] using this
      simpa [mul_assoc] using h1.mul h2
    refine squeeze_zero_norm' ?_ (herr_lim.comp haθ)
    have hlogR : ∀ᶠ a : ℝ in atTop, R ≤ 1 * (Real.log a) ^ (2 / 3 : ℝ) :=
      eventually_le_log_rpow 1 R one_pos
    have hE_bd : ∀ᶠ a : ℝ in atTop, airyScale a * R ≤ 9 * a := by
      have hsm := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3)
        (airyScaleFactor * R) 9 (by norm_num)
      filter_upwards [eventually_gt_atTop (0 : ℝ), hsm] with a ha h
      have hsc : airyScale a = airyScaleFactor * a ^ (1 / 3 : ℝ) := by
        unfold airyScale airyScaleFactor; rw [Real.mul_rpow (by norm_num) ha.le, mul_assoc]
      rw [hsc]
      have hpow : a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ)) * a := by
        calc a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ) + 1) := by congr 1; norm_num
          _ = a ^ (-(2 / 3 : ℝ)) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
          _ = a ^ (-(2 / 3 : ℝ)) * a := by rw [Real.rpow_one]
      calc airyScaleFactor * a ^ (1 / 3 : ℝ) * R
          = (a ^ (-(2 / 3 : ℝ)) * (airyScaleFactor * R)) * a := by rw [hpow]; ring
        _ ≤ 9 * a := mul_le_mul_of_nonneg_right h ha.le
    have hT_bd : ∀ᶠ a : ℝ in atTop, airyScale a * (|airyZero 1| + 1) ≤ (1 / 100 : ℝ) * a := by
      have hsm := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3)
        (airyScaleFactor * (|airyZero 1| + 1)) (1 / 100 : ℝ) (by norm_num)
      filter_upwards [eventually_gt_atTop (0 : ℝ), hsm] with a ha h
      have hsc : airyScale a = airyScaleFactor * a ^ (1 / 3 : ℝ) := by
        unfold airyScale airyScaleFactor; rw [Real.mul_rpow (by norm_num) ha.le, mul_assoc]
      rw [hsc]
      have hpow : a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ)) * a := by
        calc a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ) + 1) := by congr 1; norm_num
          _ = a ^ (-(2 / 3 : ℝ)) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
          _ = a ^ (-(2 / 3 : ℝ)) * a := by rw [Real.rpow_one]
      calc airyScaleFactor * a ^ (1 / 3 : ℝ) * (|airyZero 1| + 1)
          = (a ^ (-(2 / 3 : ℝ)) * (airyScaleFactor * (|airyZero 1| + 1))) * a := by rw [hpow]; ring
        _ ≤ (1 / 100 : ℝ) * a := mul_le_mul_of_nonneg_right h ha.le
    filter_upwards [haθ.eventually_ge_atTop (max a_L5 a_c), haθ.eventually hlogR,
        haθ.eventually hE_bd, haθ.eventually hT_bd, hθ.tendsto_atTop.eventually hM_u1] with
        m hage hlog hER hT hu1m
    set n := θ m
    set a := s.a n
    have haL5 : a_L5 ≤ a := (le_max_left _ _).trans hage
    have hac : a_c ≤ a := (le_max_right _ _).trans hage
    have ha2 : 2 ≤ a := by linarith [hfs.a_ge n]
    have ha0 : 0 < a := by linarith
    have hs_pos : 0 < airyScale a := airyScale_pos ha0
    have hT_le : kappaStar * a - airyScale a * u₁ n ≤ (kappaStar + 1 / 100) * a := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hu1m).1] : -u₁ n ≤ |airyZero 1| + 1)
        hs_pos.le
      linarith
    have hEhi : kappaStar * a + airyScale a * R ≤ 10 * a := by have := kappaStar_lt_one; nlinarith
    have habs_L5 := (hL5 a haL5 (kappaStar * a - airyScale a * u₁ n) hT_le
      (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)).1
    set J₁ := 2 * airyJMax s.C1 a
    set δ := C_c * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)
    have hwin := hCardy hac (j := J₁) (u := R) le_rfl (by rw [abs_of_nonneg hR0]; exact hlog)
    have hcardy_R : ∀ j ≤ J₁, ∀ u ∈ Icc (-R) R,
        1 / 2 ≤ cardySliceRatio a j u ∧ |cardySliceRatio a j u - 1| ≤ δ := fun j hj u hu => by
      have hw := hCardy hac hj ((abs_le.2 hu).trans hlog)
      exact ⟨hw.2.2.2.1, hw.2.2.1⟩
    have hδ0 : 0 ≤ δ := by
      dsimp only [δ]
      exact mul_nonneg (mul_nonneg hC_c.le (Real.rpow_nonneg ha0.le _))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    have hsub := l8_slice_window_abs_sub_le ha2 (hfs.test n)
      (6 * nuTildeK a) (3 * nuTildeK a) J₁ hR0 (by positivity : 0 ≤ 1 + C_L5 * (a ^ 42)⁻¹)
      (by norm_num : (0 : ℝ) < 1 / 2) hδ0 hwin.2.1 hwin.1 hEhi
      (airyChi_nonneg s.C1 a) (fun j _ => airyChi_le_one s.C1 a j) hcardy_R habs_L5
    have hW_sub : l8aWindow a R J₁ ⊆ l8aS10 a := fun p hp => by
      show p.1 + p.2 ≤ 10 * a; linarith [hp.1.2]
    have hW_eq : ∫ p in l8aS10 a, l8aRetain s.C1 a R p * |l8aHn s n p| ∂(nuTildeV a) =
        ∫ p in l8aWindow a R J₁, airyChi s.C1 a (round (p.1 - p.2)).natAbs *
          |nuTildeHn a (spinEvalT (s.Φ n)) (6 * nuTildeK a) (3 * nuTildeK a) p| ∂(nuTildeV a) := by
      rw [← MeasureTheory.integral_indicator (measurableSet_l8aS10 a),
        ← MeasureTheory.integral_indicator (measurableSet_l8aWindow a R J₁)]
      congr 1; ext p
      unfold l8aRetain l8aHn
      rw [hfs.N_eq n, hfs.μ_eq n]
      by_cases hpW : p ∈ l8aWindow a R J₁
      · dsimp only [J₁] at hpW ⊢
        simp [Set.indicator_of_mem hpW, Set.indicator_of_mem (hW_sub hpW), a]
      · by_cases hpS : p ∈ l8aS10 a
        · dsimp only [J₁] at hpW ⊢
          simp [Set.indicator_of_notMem hpW, Set.indicator_of_mem hpS]
        · dsimp only [J₁] at hpW ⊢
          simp [Set.indicator_of_notMem hpW, Set.indicator_of_notMem hpS]
    have hsum_eq : ∑ j ∈ Finset.range (s.J n), s.ω n j * ∫ u in (-R)..R, ‖s.H n j (u : ℂ)‖ =
        ∑ j ∈ Finset.range (J₁ + 1), (airyW j * airyChi s.C1 a j) *
          ∫ u in (-R)..R, ‖airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0 (u : ℂ)‖ := by
      unfold L8Seq.J L8Seq.ω L8Seq.H airyOmega
      rw [hfs.N_eq n, hfs.μ_eq n]
    rw [Real.norm_eq_abs, hW_eq, hsum_eq]
    exact hsub
  exact ⟨hL1_diff, by simpa using h2D_diff.add h1D_lim⟩

/-- **Part (c) of Corollary L.8a (`spinnotes:L8a`, lines 1489–1545, concrete SPIN-Z headline):**
from `SpinZAuxEnclosure` and `SpinZEnclosures`, there is `C₁ > 0` such that for every
moving-cutoff feasible sequence `L8MovingFeasible u₁ s` with `u₁ n → a₁` and `C₁ ≤ s.C1`:
1. every locally uniform entire limit `g` of sub-weight sums `∑ v_{n,j} H̃_j` (`0 ≤ v_{n,j} ≤ ω_j`)
   is a nonnegative real multiple of `airyExtremal`;
2. pointwise no-cancellation: for every `u : ℝ`,
   `∑_{j < J n} ω_j ‖H̃_j(u)‖ - ‖𝓗_n(u)‖ → 0`;
3. full-sequence locally uniform convergence:
   `rowSum (s.J n) (s.ω n) (s.H n) → (1 / (2 * airyExtremalL1)) • airyExtremal` on `univ`;
4. compact `L¹` convergence of the absolute row sum: for every `R ≥ 0`,
   `∫_{-R}^R |(∑_{j < J n} ω_j ‖H̃_j(u)‖) - (1 / (2 * airyExtremalL1)) ‖airyExtremal u‖| du → 0`. -/
theorem spinZ_L8a_norm_and_convergence (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (u₁ : ℕ → ℝ) (s : L8Seq), C₁ ≤ s.C1 →
      Tendsto u₁ atTop (𝓝 (airyZero 1)) → L8MovingFeasible u₁ s →
      (∀ (v : ℕ → ℕ → ℝ), (∀ n j, 0 ≤ v n j) → (∀ n j, v n j ≤ s.ω n j) →
        ∀ (θ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono θ → Differentiable ℂ g →
        TendstoLocallyUniformlyOn (fun m => rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m))) g atTop univ →
        ∃ lam : ℝ, 0 ≤ lam ∧ g = lam • airyExtremal) ∧
      (∀ u : ℝ, Tendsto (fun n => (∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
          ‖rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)‖) atTop (𝓝 0)) ∧
      TendstoLocallyUniformlyOn (fun n => rowSum (s.J n) (s.ω n) (s.H n))
        ((1 / (2 * airyExtremalL1)) • airyExtremal) atTop univ ∧
      (∀ R : ℝ, 0 ≤ R → Tendsto (fun n => ∫ u in (-R)..R,
          |(∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
            (1 / (2 * airyExtremalL1)) * ‖airyExtremal (u : ℂ)‖|) atTop (𝓝 0)) := by
  obtain ⟨C₁, hC₁, hlim⟩ := l8aLimit_of_enclosures E E'
  obtain ⟨C₁', hC₁', hloc⟩ := spinZ_L8a_local_spin_vanish E E'
  obtain ⟨C₁'', hC₁'', htight_all⟩ := spinZ_L8a_tightness E E'
  refine ⟨max (max C₁ C₁') C₁'', lt_of_lt_of_le hC₁ ((le_max_left C₁ C₁').trans (le_max_left _ _)),
    fun u₁ s hC1le hu₁ hfs => ?_⟩
  have hC1_1 : C₁ ≤ s.C1 := ((le_max_left C₁ C₁').trans (le_max_left _ _)).trans hC1le
  have hC1_2 : C₁' ≤ s.C1 := ((le_max_right C₁ C₁').trans (le_max_left _ _)).trans hC1le
  have hC1_3 : C₁'' ≤ s.C1 := (le_max_right _ _).trans hC1le
  have hsC1_pos : 0 < s.C1 := lt_of_lt_of_le hC₁ hC1_1
  obtain ⟨W, hL⟩ := hlim u₁ s hC1_1 hu₁ hfs
  have hloc_spin := hloc u₁ s hC1_2 hu₁ hfs
  obtain ⟨htight, -, hH_abs, -⟩ := htight_all u₁ s hC1_3 hu₁ hfs
  -- Part 1: sub-weight classification
  have hsubwt : ∀ (v : ℕ → ℕ → ℝ), (∀ n j, 0 ≤ v n j) → (∀ n j, v n j ≤ s.ω n j) →
      ∀ (θ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono θ → Differentiable ℂ g →
      TendstoLocallyUniformlyOn (fun m => rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m))) g atTop univ →
      ∃ lam : ℝ, 0 ≤ lam ∧ g = lam • airyExtremal :=
    fun v hv0 hvle θ g hθ hg hg_lim =>
      l8a_subweight_eq_smul_airyExtremal E E' hsC1_pos hu₁ hfs hL hloc_spin hv0 hvle hθ hg hg_lim
  -- Part 2: pointwise no-cancellation
  have hnc : ∀ u : ℝ, Tendsto (fun n => (∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
      ‖rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)‖) atTop (𝓝 0) :=
    fun u => l8a_pointwise_no_cancel E E' hsC1_pos hu₁ hfs hL hloc_spin u
  -- Part 3: every convergent subsequence has `c = 1 / (2 * airyExtremalL1)`
  have huniq : ∀ (θ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono θ → Differentiable ℂ f →
      TendstoLocallyUniformlyOn (fun m => rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m))) f atTop univ →
      f = (1 / (2 * airyExtremalL1)) • airyExtremal := by
    intro θ f hθ hf hconv
    obtain ⟨c, hc, rfl⟩ := hL.limit_eq_smul_airyExtremal hθ hf hconv
    -- Show `2 * ∫_ℝ ‖c • airyExtremal x‖ = 1`
    have hnorm_eq : ∀ x : ℝ, ‖(c • airyExtremal) (x : ℂ)‖ = c * ‖airyExtremal (x : ℂ)‖ := fun x => by
      simp [Pi.smul_apply, Complex.real_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    have h2I_eq : 2 * (c * airyExtremalL1) = 1 := by
      have hsymm : Tendsto (fun R : ℝ => 2 * ∫ u in (-R)..R, ‖(c • airyExtremal) (u : ℂ)‖)
          atTop (𝓝 (2 * (c * airyExtremalL1))) := by
        have hint : Integrable (fun u : ℝ => ‖(c • airyExtremal) (u : ℂ)‖) := by
          simp_rw [hnorm_eq]; exact integrable_airyExtremal_real.norm.const_mul c
        have h1 := (tendsto_intervalIntegral_symm_of_integrable hint).const_mul 2
        have hI : ∫ u : ℝ, ‖(c • airyExtremal) (u : ℂ)‖ = c * airyExtremalL1 := by
          simp_rw [hnorm_eq]; rw [integral_const_mul]; rfl
        rwa [hI] at h1
      -- Upper bound: for every `R ≥ 0`, `2 ∫_{-R}^R ‖f‖ ≤ 1`
      have hle1 : ∀ R : ℝ, 0 ≤ R → 2 * ∫ u in (-R)..R, ‖(c • airyExtremal) (u : ℂ)‖ ≤ 1 := by
        intro R hR0
        have hwin := (l8a_window_abs_tendsto E hsC1_pos hu₁ hfs hL hnc hθ hf hconv hR0).2
        have hH_sub := hH_abs.comp hθ.tendsto_atTop
        refine le_of_tendsto_of_tendsto hwin hH_sub ?_
        obtain ⟨a₀_sh, _, _, hsh_i⟩ := spinZ_eqL28_shift_integral
        obtain ⟨_, a₀_d, _, _, hdiff_i⟩ := spinZ_diffV_le
        filter_upwards [(hfs.tendsto_a.comp hθ.tendsto_atTop).eventually_ge_atTop (max a₀_sh a₀_d)] with m hage
        set n := θ m
        have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
        have hF_meas : Measurable (spinEvalT (s.Φ n)) := (continuous_spinEvalT (hfs.test n)).measurable
        have hH_meas : Measurable (l8aHn s n) := measurable_nuTildeHn _ _ _ hF_meas
        have hL0 := (spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)
        have hF_diff : Integrable (spinEvalT (s.Φ n)) (diffV (s.a n)) :=
          integrable_of_lintegral_ofReal_lt hF_meas
            (lt_of_le_of_lt (hdiff_i (s.a n) ((le_max_right _ _).trans hage) (hfs.test n)) ENNReal.ofReal_lt_top)
        have hF_tilde : Integrable (spinEvalT (s.Φ n)) (nuTildeV (s.a n)) := by
          rw [nuTildeV_eq_add ha2]; exact (hL0.1.mono_measure (Measure.le_add_right le_rfl)).add_measure hF_diff
        have htilde_fin : ∫⁻ q, ENNReal.ofReal |spinEvalT (s.Φ n) q| ∂(nuTildeV (s.a n)) < ⊤ := by
          have := hF_tilde.hasFiniteIntegral; unfold HasFiniteIntegral at this
          simpa [Real.eNorm_eq_ofReal_abs] using this
        have hsub_int : IntegrableOn (fun p => l8aHn s n p - spinEvalT (s.Φ n) p)
            (l8aS10 (s.a n)) (nuTildeV (s.a n)) := by
          have h1 := hsh_i (s.a n) ((le_max_left _ _).trans hage) (spinEvalT (s.Φ n)) hF_meas
            (fun x y => (spinEvalT_swap (hfs.test n) x y).symm)
          have hEqH : l8aHn s n = nuTildeHn (s.a n) (spinEvalT (s.Φ n))
              (6 * nuTildeK (s.a n)) (3 * nuTildeK (s.a n)) := by
            unfold l8aHn; rw [hfs.N_eq n, hfs.μ_eq n]
          refine integrable_of_lintegral_ofReal_lt (hH_meas.sub hF_meas) ?_
          rw [hEqH]
          exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) htilde_fin))
        have hHn_abs : IntegrableOn (fun p => |l8aHn s n p|) (l8aS10 (s.a n)) (nuTildeV (s.a n)) :=
          ((hsub_int.add hF_tilde.restrict).congr (ae_of_all _ fun p => by simp)).abs
        have hpH_abs : IntegrableOn (fun p => l8aRetain s.C1 (s.a n) R p * |l8aHn s n p|)
            (l8aS10 (s.a n)) (nuTildeV (s.a n)) :=
          hHn_abs.mono' ((measurable_l8aRetain s.C1 (s.a n) R).mul
            (continuous_abs.measurable.comp hH_meas)).aestronglyMeasurable
            (ae_of_all _ fun p => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (l8aRetain_nonneg _ _ _ _), abs_abs]
              exact mul_le_of_le_one_left (abs_nonneg _) (l8aRetain_le_one _ _ _ _))
        exact integral_mono hpH_abs hHn_abs fun p =>
          mul_le_of_le_one_left (abs_nonneg _) (l8aRetain_le_one _ _ _ _)
      -- Lower bound: for every `ε > 0`, for `R` large, `1 - ε ≤ 2 ∫_{-R}^R ‖f‖`
      have hge1 : ∀ ε > 0, 1 - ε ≤ 2 * (c * airyExtremalL1) := by
        intro ε hε
        obtain ⟨R₀, hR₀⟩ := htight ε hε
        set R : ℝ := max R₀ 0
        have hR0' : 0 ≤ R := le_max_right _ _
        have hwin := (l8a_window_abs_tendsto E hsC1_pos hu₁ hfs hL hnc hθ hf hconv hR0').2
        have hH_sub := hH_abs.comp hθ.tendsto_atTop
        have h1_le_R : 1 - ε ≤ 2 * ∫ u in (-R)..R, ‖(c • airyExtremal) (u : ℂ)‖ := by
          refine le_of_tendsto_of_tendsto (hH_sub.sub tendsto_const_nhds) hwin ?_
          obtain ⟨a₀_sh, _, _, hsh_i⟩ := spinZ_eqL28_shift_integral
          obtain ⟨_, a₀_d, _, _, hdiff_i⟩ := spinZ_diffV_le
          filter_upwards [hθ.tendsto_atTop.eventually (hR₀ R (le_max_left _ _)),
              (hfs.tendsto_a.comp hθ.tendsto_atTop).eventually_ge_atTop (max a₀_sh a₀_d)] with m hom_m hage
          set n := θ m
          have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
          have hF_meas : Measurable (spinEvalT (s.Φ n)) := (continuous_spinEvalT (hfs.test n)).measurable
          have hH_meas : Measurable (l8aHn s n) := measurable_nuTildeHn _ _ _ hF_meas
          have hL0 := (spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)
          have hF_diff : Integrable (spinEvalT (s.Φ n)) (diffV (s.a n)) :=
            integrable_of_lintegral_ofReal_lt hF_meas
              (lt_of_le_of_lt (hdiff_i (s.a n) ((le_max_right _ _).trans hage) (hfs.test n)) ENNReal.ofReal_lt_top)
          have hF_tilde : Integrable (spinEvalT (s.Φ n)) (nuTildeV (s.a n)) := by
            rw [nuTildeV_eq_add ha2]; exact (hL0.1.mono_measure (Measure.le_add_right le_rfl)).add_measure hF_diff
          have htilde_fin : ∫⁻ q, ENNReal.ofReal |spinEvalT (s.Φ n) q| ∂(nuTildeV (s.a n)) < ⊤ := by
            have := hF_tilde.hasFiniteIntegral; unfold HasFiniteIntegral at this
            simpa [Real.eNorm_eq_ofReal_abs] using this
          have hsub_int : IntegrableOn (fun p => l8aHn s n p - spinEvalT (s.Φ n) p)
              (l8aS10 (s.a n)) (nuTildeV (s.a n)) := by
            have h1 := hsh_i (s.a n) ((le_max_left _ _).trans hage) (spinEvalT (s.Φ n)) hF_meas
              (fun x y => (spinEvalT_swap (hfs.test n) x y).symm)
            have hEqH : l8aHn s n = nuTildeHn (s.a n) (spinEvalT (s.Φ n))
                (6 * nuTildeK (s.a n)) (3 * nuTildeK (s.a n)) := by
              unfold l8aHn; rw [hfs.N_eq n, hfs.μ_eq n]
            refine integrable_of_lintegral_ofReal_lt (hH_meas.sub hF_meas) ?_
            rw [hEqH]
            exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) htilde_fin))
          have hHn_abs : IntegrableOn (fun p => |l8aHn s n p|) (l8aS10 (s.a n)) (nuTildeV (s.a n)) :=
            ((hsub_int.add hF_tilde.restrict).congr (ae_of_all _ fun p => by simp)).abs
          have hpH_abs : IntegrableOn (fun p => l8aRetain s.C1 (s.a n) R p * |l8aHn s n p|)
              (l8aS10 (s.a n)) (nuTildeV (s.a n)) :=
            hHn_abs.mono' ((measurable_l8aRetain s.C1 (s.a n) R).mul
              (continuous_abs.measurable.comp hH_meas)).aestronglyMeasurable
              (ae_of_all _ fun p => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (l8aRetain_nonneg _ _ _ _), abs_abs]
                exact mul_le_of_le_one_left (abs_nonneg _) (l8aRetain_le_one _ _ _ _))
          have hom_abs : IntegrableOn (fun p => (1 - l8aRetain s.C1 (s.a n) R p) * |l8aHn s n p|)
              (l8aS10 (s.a n)) (nuTildeV (s.a n)) :=
            hHn_abs.mono' ((measurable_const.sub (measurable_l8aRetain s.C1 (s.a n) R)).mul
              (continuous_abs.measurable.comp hH_meas)).aestronglyMeasurable
              (ae_of_all _ fun p => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [l8aRetain_le_one s.C1 (s.a n) R p]), abs_abs]
                exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [l8aRetain_nonneg s.C1 (s.a n) R p]))
          have hsplit : ∫ p in l8aS10 (s.a n), |l8aHn s n p| ∂(nuTildeV (s.a n)) =
              (∫ p in l8aS10 (s.a n), l8aRetain s.C1 (s.a n) R p * |l8aHn s n p| ∂(nuTildeV (s.a n))) +
                (∫ p in l8aS10 (s.a n), (1 - l8aRetain s.C1 (s.a n) R p) * |l8aHn s n p| ∂(nuTildeV (s.a n))) := by
            rw [← integral_add hpH_abs hom_abs]; congr 1; ext p; ring
          dsimp only [Function.comp_def, n] at hsplit hom_m ⊢
          linarith
        have hR_le_full : 2 * ∫ u in (-R)..R, ‖(c • airyExtremal) (u : ℂ)‖ ≤ 2 * (c * airyExtremalL1) := by
          have hint : Integrable (fun u : ℝ => ‖(c • airyExtremal) (u : ℂ)‖) := by
            simp_rw [hnorm_eq]; exact integrable_airyExtremal_real.norm.const_mul c
          have hle : ∫ u in (-R)..R, ‖(c • airyExtremal) (u : ℂ)‖ ≤ ∫ u : ℝ, ‖(c • airyExtremal) (u : ℂ)‖ := by
            rw [intervalIntegral.integral_of_le (by linarith)]
            exact setIntegral_le_integral hint (Eventually.of_forall fun _ => norm_nonneg _)
          have hI : ∫ u : ℝ, ‖(c • airyExtremal) (u : ℂ)‖ = c * airyExtremalL1 := by
            simp_rw [hnorm_eq]; rw [integral_const_mul]; rfl
          linarith
        exact h1_le_R.trans hR_le_full
      refine le_antisymm ?_ ?_
      · exact le_of_tendsto hsymm (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR => hle1 R hR)
      · exact le_of_forall_pos_le_add fun ε hε => by linarith [hge1 ε hε]
    have hApos := airyExtremalL1_pos
    have hc_eq : c = 1 / (2 * airyExtremalL1) := by
      rw [eq_div_iff (by positivity)]; linarith
    rw [hc_eq]
  -- Full-sequence locally uniform convergence!
  have hfull : TendstoLocallyUniformlyOn (fun n => rowSum (s.J n) (s.ω n) (s.H n))
      ((1 / (2 * airyExtremalL1)) • airyExtremal) atTop univ := by
    refine tendstoLocallyUniformlyOn_of_subseq_subseq fun φ hφ => ?_
    obtain ⟨ψ, f, hψ, hf, hconv⟩ := hL.toL8RowFacts.exists_subseq_limit hφ
    have hfeq := huniq (φ ∘ ψ) f (hφ.comp hψ) hf hconv
    exact ⟨ψ, hψ, by rwa [← hfeq]⟩
  -- Part 4: compact `L¹` convergence of `∑ ω_j ‖H̃_j‖` to `(1 / (2 * airyExtremalL1)) ‖airyExtremal‖`
  have hL1_abs : ∀ R : ℝ, 0 ≤ R → Tendsto (fun n => ∫ u in (-R)..R,
      |(∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
        (1 / (2 * airyExtremalL1)) * ‖airyExtremal (u : ℂ)‖|) atTop (𝓝 0) := by
    intro R hR0
    have hf_diff : Differentiable ℂ ((1 / (2 * airyExtremalL1)) • airyExtremal) := by
      have h1 : ((1 / (2 * airyExtremalL1)) • airyExtremal) =
          fun z => ((1 / (2 * airyExtremalL1) : ℝ) : ℂ) * airyExtremal z := by
        ext z; simp [Pi.smul_apply, Complex.real_smul]
      rw [h1]
      exact (differentiable_const _).mul airyExtremal_attains.1
    have h1 := (l8a_window_abs_tendsto E hsC1_pos hu₁ hfs hL hnc strictMono_id hf_diff hfull hR0).1
    have hApos := airyExtremalL1_pos
    have hnorm_smul : ∀ u : ℝ, ‖((1 / (2 * airyExtremalL1)) • airyExtremal) (u : ℂ)‖ =
        (1 / (2 * airyExtremalL1)) * ‖airyExtremal (u : ℂ)‖ := fun u => by
      rw [Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (show 0 < 1 / (2 * airyExtremalL1) by positivity)]
    simpa only [id_eq, hnorm_smul] using h1
  exact ⟨hsubwt, hnc, hfull, hL1_abs⟩

/-! ### Dependency checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.airyExtremalL1_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyExtremalL1_pos

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L8a_norm_and_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L8a_norm_and_convergence

end FormalResearch.ModularBootstrap.Spin.SpinZ
