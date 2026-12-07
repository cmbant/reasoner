module

public import FormalResearch.ModularBootstrap.Upper.FiniteReal.PropertyP

/-!
# `c`-dependent designs: the diagonal form of `ut:I`, `ut:III`, `ut:Vac` and `sr:P`

`upper_transfer.tex` allows the design data to depend on `c'`: sites `χ'_k = ξ_* + λ σ_k` and half-widths
`ε'_k = λ ε̂_k (1 + O(λ))`.  In `FiniteRealDesign` the scaled data `(p, q, s, e)` are the parameters of the design,
so a `c`-dependent family is a map `D : ℝ → FiniteRealDesign f r n`.  The compact-family theorems
(`proposition_I`, `proposition_III`, `window_limit_FR`, `proposition_V`, ...) quantify
`∀ d ∈ 𝒦` *after* `∀ᶠ c`, so they already hold along any `D c ∈ 𝒦`.  This module adds the passage to the limit
design `d₀ = lim D c` (the parameters `toTuple (D c)` converge):

* `FiniteRealDesign.tendstoUniformlyOn_W`, `tendstoUniformlyOn_Wr`, `tendsto_integral_Wr`: parametric continuity of the
  Airy window `W_{f,r}` (locally uniform) and of `∫ W_{f,r}`;
* `proposition_V_diag`: Proposition V along `D c → d₀` with the limit window `W_{f,r}(d₀)`;
* `frEventualDiag`, `designPropertyP_FR_diag`: `(P1)`-`(P4)` of `sr:P` for the window of `d₀` with the
  `c`-dependent tests `g_c = frBumpG prob (D c) c`.

All results are proved unconditionally.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.Upper.FiniteReal

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Hankel FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.Upper.Positivity FormalResearch.ModularBootstrap.Upper.Assembly
open FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.TwoLevel.IdealApprox
open FiniteRealDesign

/-! ### 1. Parametric continuity of the window -/

/-- The parameter space of `FiniteRealDesign f r n`. -/
abbrev Tup (r n : ℕ) := (Fin r → ℝ) × ℝ × (Fin n → ℝ) × (Fin n → ℝ)

/-- Site `u_k` as a function of the parameters. -/
noncomputable def siteT (f n : ℕ) {r : ℕ} (θ : Tup r n) (k : ℕ) : ℝ :=
  if h : f + 1 ≤ k ∧ k ≤ f + n then θ.2.2.1 ⟨k - (f + 1), by omega⟩ else uWKB k

/-- Half-width `ε_k` as a function of the parameters. -/
noncomputable def widthT (f n : ℕ) {r : ℕ} (θ : Tup r n) (k : ℕ) : ℝ :=
  if h : f + 1 ≤ k ∧ k ≤ f + n then θ.2.2.2 ⟨k - (f + 1), by omega⟩ else (1 / 4) * gapWKB k

/-- The parameter-dependent polynomial part of `W_{f,r}` (zeros `q`, `p_j`, modified pairs up to index `N`). -/
noncomputable def Gt (f n N : ℕ) {r : ℕ} (θ : Tup r n) (u : ℂ) : ℂ :=
  -(u - (θ.2.1 : ℂ)) *
    (∏ k ∈ Finset.Ioc f N, ((u - (siteT f n θ k : ℂ)) ^ 2 + (widthT f n θ k : ℂ) ^ 2)) *
    ∏ j : Fin r, ((θ.1 j : ℂ) - u)

lemma continuous_siteT (f n : ℕ) {r : ℕ} (k : ℕ) : Continuous fun θ : Tup r n => siteT f n θ k := by
  unfold siteT; split_ifs with h
  · exact (continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  · exact continuous_const

lemma continuous_widthT (f n : ℕ) {r : ℕ} (k : ℕ) : Continuous fun θ : Tup r n => widthT f n θ k := by
  unfold widthT; split_ifs with h
  · exact (continuous_apply _).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  · exact continuous_const

lemma continuous_Gt (f n N : ℕ) {r : ℕ} : Continuous fun x : Tup r n × ℂ => Gt f n N x.1 x.2 := by
  unfold Gt
  have hu : Continuous fun x : Tup r n × ℂ => x.2 := continuous_snd
  have hq : Continuous fun x : Tup r n × ℂ => ((x.1.2.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  refine ((hu.sub hq).neg.mul (continuous_finsetProd _ fun k _ => ?_)).mul
    (continuous_finsetProd _ fun j _ => ?_)
  · have hs : Continuous fun x : Tup r n × ℂ => ((siteT f n x.1 k : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_siteT f n k).comp continuous_fst)
    have hw : Continuous fun x : Tup r n × ℂ => ((widthT f n x.1 k : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_widthT f n k).comp continuous_fst)
    exact (hu.sub hs).pow 2 |>.add (hw.pow 2)
  · have hp : Continuous fun x : Tup r n × ℂ => ((x.1.1 j : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_fst.comp continuous_fst))
    exact hp.sub hu

namespace FiniteRealDesign

variable {f r n : ℕ}

lemma airyProdTail_eq_of_le (d d' : FiniteRealDesign f r n) {N : ℕ} (hN : f + n ≤ N) (u : ℂ) :
    airyProdTail N d.site d.width u = airyProdTail N d'.site d'.width u := by
  unfold airyProdTail
  refine tprod_congr fun m => ?_
  unfold airyProdFactor
  rw [d.site_of_gt (by omega), d'.site_of_gt (by omega), d.width_of_gt (by omega),
    d'.width_of_gt (by omega)]

/-- **Factorisation of `W_{f,r}`**: on a ball avoiding the Airy zeros `a_k`, `k > N`, with `N ≥ f + n`,
`W_{f,r}(u) = H_N(u) · T_N(u) · G_θ(u)` with `H_N`, `T_N` independent of the design and `G_θ` polynomial in `u`
with coefficients continuous in the parameters. -/
lemma W_eq_factor (hf : 1 ≤ f) (d : FiniteRealDesign f r n) {N : ℕ} (hN : f + n ≤ N) {R : ℝ}
    (hR : ∀ k : ℕ, N < k → ∀ u : ℂ, ‖u‖ < R → u ≠ (airyZero k : ℂ)) {u : ℂ} (hu : ‖u‖ < R) :
    d.W u = airyH N u * airyProdTail N d.site d.width u * Gt f n N (toTuple d) u := by
  unfold W P
  rw [MIdealDatum.airyWindowProd_eq_airyH hf (by omega) d.q d.tail hR hu]
  unfold Gt MIdealDatum.finQM
  have e1 : ∀ k, d.site k = siteT f n (toTuple d) k := fun _ => rfl
  have e2 : ∀ k, d.width k = widthT f n (toTuple d) k := fun _ => rfl
  simp only [e1, e2]
  show _ = _ * _ * (-(u - ((d.q : ℝ) : ℂ)) * _ * ∏ j : Fin r, (((d.p j : ℝ) : ℂ) - u))
  ring

/-- **Parametric continuity of `W_{f,r}`**: if the parameters of `D i` converge to those of `d₀` along `l`, then
`(D i).W → d₀.W` uniformly on every closed ball of `ℂ`. -/
theorem tendstoUniformlyOn_W {ι : Type*} {l : Filter ι} (hf : 1 ≤ f) (d₀ : FiniteRealDesign f r n)
    (D : ι → FiniteRealDesign f r n)
    (hD : Tendsto (fun i => toTuple (D i)) l (𝓝 (toTuple d₀))) (R : ℝ) :
    TendstoUniformlyOn (fun i u => (D i).W u) d₀.W l (Metric.closedBall (0 : ℂ) R) := by
  set R' : ℝ := max R 0 with hR'
  obtain ⟨K₀, -, hK₀⟩ := norm_sub_airyZero_ge_eventually (R' + 1)
  set N : ℕ := max (f + n) K₀ with hNdef
  have hN : f + n ≤ N := le_max_left _ _
  have havoid : ∀ k : ℕ, N < k → ∀ u : ℂ, ‖u‖ < R' + 1 → u ≠ (airyZero k : ℂ) := by
    intro k hk u hu h
    have h1 := hK₀ k (le_trans (le_max_right _ _) hk.le) u hu.le
    rw [h, sub_self, norm_zero] at h1
    have : (0 : ℝ) < (k : ℝ) ^ (2 / 3 : ℝ) := by
      have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      positivity
    linarith only [h1, this]
  set Φ : ℂ → ℂ := fun u => airyH N u * airyProdTail N d₀.site d₀.width u with hΦ
  have hΦc : ContinuousOn Φ (Metric.closedBall (0 : ℂ) R') := by
    have hd := differentiableOn_airyProdTail N d₀.site d₀.width (tailHyp_mono (by omega) d₀.tail)
    have hsub : Metric.closedBall (0 : ℂ) R' ⊆ {u : ℂ | ∀ k : ℕ, N < k → u ≠ (airyZero k : ℂ)} :=
      fun u hu k hk => havoid k hk u (by
        have : ‖u‖ ≤ R' := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
        linarith only [this])
    exact (differentiable_airyH N).continuous.continuousOn.mul (hd.continuousOn.mono hsub)
  obtain ⟨BΦ, hBΦ⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn hΦc
  set Bθ : Set (Tup r n) := Metric.closedBall (toTuple d₀) 1 with hBθ
  have hcomp : IsCompact (Bθ ×ˢ Metric.closedBall (0 : ℂ) R') :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hGuc := hcomp.uniformContinuousOn_of_continuous (continuous_Gt f n N (r := r)).continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set M : ℝ := max BΦ 0 + 1 with hM
  have hMpos : 0 < M := by positivity
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuousOn_iff.1 hGuc (ε / M) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 hD (min δ 1) (lt_min hδ one_pos)] with i hi u hu
  have huR' : u ∈ Metric.closedBall (0 : ℂ) R' := by
    refine Metric.closedBall_subset_closedBall (le_max_left _ _) hu
  have hnu : ‖u‖ < R' + 1 := by
    have : ‖u‖ ≤ R' := by simpa [Metric.mem_closedBall, dist_zero_right] using huR'
    linarith only [this]
  have hi1 : dist (toTuple (D i)) (toTuple d₀) < 1 := lt_of_lt_of_le hi (min_le_right _ _)
  have hiδ : dist (toTuple (D i)) (toTuple d₀) < δ := lt_of_lt_of_le hi (min_le_left _ _)
  have hmem1 : (toTuple (D i), u) ∈ Bθ ×ˢ Metric.closedBall (0 : ℂ) R' :=
    ⟨by simpa [hBθ, Metric.mem_closedBall] using hi1.le, huR'⟩
  have hmem0 : (toTuple d₀, u) ∈ Bθ ×ˢ Metric.closedBall (0 : ℂ) R' :=
    ⟨by simp [hBθ], huR'⟩
  have hdist : dist (toTuple (D i), u) (toTuple d₀, u) < δ := by
    rw [Prod.dist_eq, dist_self]
    exact max_lt hiδ hδ |>.trans_le' (by simp)
  have hG := hδG _ hmem1 _ hmem0 hdist
  have h0 := d₀.W_eq_factor hf (le_refl _ |>.trans' (by omega : f + n ≤ f + n) |>.trans hN) havoid hnu
  have h1 := (D i).W_eq_factor hf hN havoid hnu
  rw [(D i).airyProdTail_eq_of_le d₀ hN u] at h1
  rw [dist_comm, dist_eq_norm, h0, h1, ← mul_sub, norm_mul]
  have hΦb : ‖Φ u‖ ≤ M := (hBΦ u huR').trans (by rw [hM]; linarith only [le_max_left BΦ 0])
  have hΦ' : airyH N u * airyProdTail N d₀.site d₀.width u = Φ u := rfl
  rw [hΦ', mul_comm]
  rw [dist_eq_norm] at hG
  calc ‖Gt f n N (toTuple (D i)) u - Gt f n N (toTuple d₀) u‖ * ‖Φ u‖
      ≤ ‖Gt f n N (toTuple (D i)) u - Gt f n N (toTuple d₀) u‖ * M := by gcongr
    _ < ε / M * M := by gcongr
    _ = ε := by field_simp

/-- Real form of `tendstoUniformlyOn_W`: `(D i).Wr → d₀.Wr` uniformly on `[-R, R]`. -/
theorem tendstoUniformlyOn_Wr {ι : Type*} {l : Filter ι} (hf : 1 ≤ f) (d₀ : FiniteRealDesign f r n)
    (D : ι → FiniteRealDesign f r n)
    (hD : Tendsto (fun i => toTuple (D i)) l (𝓝 (toTuple d₀))) (R : ℝ) :
    TendstoUniformlyOn (fun i u => (D i).Wr u) d₀.Wr l (Icc (-R) R) := by
  have h := tendstoUniformlyOn_W hf d₀ D hD R
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with i hi u hu
  have huB : (u : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr hu
  have h1 := hi (u : ℂ) huB
  rw [dist_eq_norm, Real.norm_eq_abs]
  rw [dist_eq_norm] at h1
  unfold Wr
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans_lt h1

/-- `closedBall` neighbourhood family of admissible designs around `d₀` (used to apply the compact-family
theorems along `D i → d₀`): there is a compact family `𝒦` of admissible designs with `D i ∈ 𝒦` eventually. -/
lemma exists_compactFamily_nhds (d₀ : FiniteRealDesign f r n) (hd₀ : d₀.Adm) :
    ∃ 𝒦 : Set (FiniteRealDesign f r n), IsCompactFamily 𝒦 ∧ (∀ d ∈ 𝒦, d.Adm) ∧
      ∀ {ι : Type*} {l : Filter ι} (D : ι → FiniteRealDesign f r n),
        Tendsto (fun i => toTuple (D i)) l (𝓝 (toTuple d₀)) → ∀ᶠ i in l, D i ∈ 𝒦 := by
  set U : Set (Tup r n) := {θ | (∀ j, θ.2.1 < θ.1 j) ∧ ∀ i, 0 < θ.2.2.2 i} with hU
  have hUo : IsOpen U := by
    have e : U = (⋂ j, {θ : Tup r n | θ.2.1 < θ.1 j}) ∩ ⋂ i, {θ : Tup r n | 0 < θ.2.2.2 i} := by
      ext θ; simp [hU, Set.mem_iInter]
    rw [e]
    refine (isOpen_iInter_of_finite fun j => ?_).inter (isOpen_iInter_of_finite fun i => ?_)
    · exact isOpen_lt (continuous_fst.comp continuous_snd)
        ((continuous_apply j).comp continuous_fst)
    · exact isOpen_lt continuous_const
        ((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hUo (toTuple d₀) ⟨hd₀.1, hd₀.2⟩
  set B : Set (Tup r n) := Metric.closedBall (toTuple d₀) (ρ / 2) with hB
  refine ⟨toTuple ⁻¹' B, ?_, fun d hd => ?_, fun D hD => ?_⟩
  · unfold IsCompactFamily
    have hs : Function.Surjective (toTuple : FiniteRealDesign f r n → Tup r n) :=
      fun θ => ⟨⟨θ.1, θ.2.1, θ.2.2.1, θ.2.2.2⟩, rfl⟩
    rw [Set.image_preimage_eq B hs]; exact isCompact_closedBall _ _
  · have : toTuple d ∈ Metric.ball (toTuple d₀) ρ :=
      Metric.closedBall_subset_ball (half_lt_self hρ) hd
    exact hball this
  · exact hD.eventually (Metric.closedBall_mem_nhds _ (half_pos hρ))

end FiniteRealDesign

/-! ### 2. Convergence of `∫ W_{f,r}` -/

/-- `∫ (D c).Wr → ∫ d₀.Wr` along `D c → d₀` (dominated convergence with `IsCompactFamily.W_bound_unif`). -/
theorem tendsto_integral_Wr {f r n : ℕ} (hfr : r + 2 ≤ 2 * f) (d₀ : FiniteRealDesign f r n) (hd₀ : d₀.Adm)
    (D : ℝ → FiniteRealDesign f r n)
    (hD : Tendsto (fun c => toTuple (D c)) atTop (𝓝 (toTuple d₀))) :
    Tendsto (fun c => ∫ u, (D c).Wr u) atTop (𝓝 (∫ u, d₀.Wr u)) := by
  have hf := one_le_f_of_cond hfr
  obtain ⟨𝒦, hK, hA, hev⟩ := exists_compactFamily_nhds d₀ hd₀
  obtain ⟨C, hC, hb⟩ := hK.W_bound_unif hf hA
  have hγ : (1 : ℝ) < gammaFR f r := by linarith only [three_halves_le_gammaFR hfr]
  have hint : Integrable (fun x : ℝ => C * (1 + ‖x‖) ^ (-gammaFR f r)) := by
    have h0 : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(gammaFR f r))) :=
      integrable_one_add_norm (E := ℝ) (r := gammaFR f r)
        (by rw [Module.finrank_self]; push_cast; linarith only [hγ])
    exact h0.const_mul C
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hint ?_
  · exact Eventually.of_forall fun c => ((D c).continuous_Wr hf).aestronglyMeasurable
  · filter_upwards [hev D hD] with c hc
    refine Eventually.of_forall fun x => ?_
    have h1 := hb (D c) hc (x : ℂ)
    rw [Complex.norm_real] at h1
    have h2 := airyEnv_ofReal_le_one x
    have h3 : 0 ≤ C * (1 + ‖x‖) ^ (-gammaFR f r) := by positivity
    calc ‖(D c).Wr x‖ ≤ ‖(D c).W (x : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ C * (1 + ‖x‖) ^ (-gammaFR f r) * airyEnv (x : ℂ) := h1
      _ ≤ C * (1 + ‖x‖) ^ (-gammaFR f r) * 1 := by gcongr
      _ = _ := mul_one _
  · refine Eventually.of_forall fun x => ?_
    have := (tendstoUniformlyOn_Wr hf d₀ D hD (|x|)).tendsto_at (x := x) (abs_nonneg x |> fun _ => ⟨by linarith [neg_abs_le x], le_abs_self x⟩)
    exact this

/-! ### 3. Proposition V along `D c → d₀` -/

/-- **Proposition V along a `c`-dependent family (`ut:Vac`, `ut:I`, `ut:III`)**: let `D c` be admissible
`FiniteRealDesign f r n`, `r + 2 ≤ 2 f`, with parameters converging to those of an admissible `d₀` (so
`ε'_k = λ ε̂_k(c)` and `χ'_k = ξ_* + λ σ_k(c)` with `ε̂_k(c) → e_k/κ`, `σ_k(c) → -s_k/κ`).  Then
1. eventually `g_c = frBumpG prob (D c) c ∈ Ā_w`, with the exponential decay, positivity for
   `t ≥ t_f(c) + C_t c^{5/6 - 2γ/3}` and for `t ≥ t_f(c) + 1` (`t_f(c) = tAiry c (D c).q`), and `Ψ ∈ L¹`;
2. `F_{f,r}^{-1} Ψ_{g_c} → C_{f,r} W_{f,r}(d₀)` locally uniformly;
3. `F_{f,r}^{-1} ∫ Ψ_{g_c} → C_{f,r} ∫ W_{f,r}(d₀)`;
4. if `∫ W_{f,r}(d₀) ≤ -δ < 0` then eventually `g_{c,vac} ≥ π C_{f,r} δ F_{f,r}`. -/
theorem proposition_V_diag (prob : FixedWeightProblem) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    (d₀ : FiniteRealDesign f r n) (hd₀ : d₀.Adm) (D : ℝ → FiniteRealDesign f r n)
    (hD : Tendsto (fun c => toTuple (D c)) atTop (𝓝 (toTuple d₀))) :
    (∃ C_t : ℝ, 0 < C_t ∧ ∀ᶠ c : ℝ in atTop, 0 < c ∧
      TestClass prob (c / 12) (frBumpG prob (D c) c) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
        |frBumpG prob (D c) c t| ≤
          C * Real.exp (-4 * π * Real.sqrt (c / 12 * t) - π * Real.sqrt (3 * t / c))) ∧
      (∀ t : ℝ, tAiry c (D c).q + C_t * c ^ (5 / 6 - 2 * gammaFR f r / 3) ≤ t →
        0 < frBumpG prob (D c) c t) ∧
      (∀ t : ℝ, tAiry c (D c).q + 1 ≤ t → 0 < frBumpG prob (D c) c t) ∧
      Integrable (psiAiry prob c (frBumpG prob (D c) c))) ∧
    (∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε → ∀ᶠ c in atTop, ∀ u ∈ Icc (-R) R,
      |(normF prob f r c)⁻¹ * psiAiry prob c (frBumpG prob (D c) c) u - normC f r * d₀.Wr u| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c in atTop,
      |(normF prob f r c)⁻¹ * (∫ u, psiAiry prob c (frBumpG prob (D c) c) u) -
        normC f r * ∫ u, d₀.Wr u| ≤ ε) ∧
    (∀ δ : ℝ, 0 < δ → ∫ u, d₀.Wr u ≤ -δ →
      ∀ᶠ c in atTop, π * normC f r * δ * normF prob f r c ≤ prob.gVac (c / 12) (frBumpG prob (D c) c)) := by
  have hf := one_le_f_of_cond hfr
  have hCp := normC_pos f r
  obtain ⟨𝒦, hK, hA, hev⟩ := exists_compactFamily_nhds d₀ hd₀
  have hmem := hev D hD
  obtain ⟨⟨C_t, hCt, hV1⟩, hV2, hV3, -⟩ := proposition_V prob hfr hK hA
  have hint := tendsto_integral_Wr hfr d₀ hd₀ D hD
  have h3 : ∀ ε : ℝ, 0 < ε → ∀ᶠ c in atTop,
      |(normF prob f r c)⁻¹ * (∫ u, psiAiry prob c (frBumpG prob (D c) c) u) -
        normC f r * ∫ u, d₀.Wr u| ≤ ε := by
    intro ε hε
    have hI : ∀ᶠ c in atTop, |(∫ u, (D c).Wr u) - ∫ u, d₀.Wr u| ≤ ε / 2 / normC f r := by
      have := (Metric.tendsto_nhds.1 hint) (ε / 2 / normC f r) (by positivity)
      filter_upwards [this] with c hc
      rw [Real.dist_eq] at hc; exact hc.le
    filter_upwards [hI, hmem, hV3 (ε / 2) (by positivity)] with c h1 h2 h3
    have h4 := h3 (D c) h2
    have : |normC f r * ((∫ u, (D c).Wr u) - ∫ u, d₀.Wr u)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_pos hCp]
      calc normC f r * |(∫ u, (D c).Wr u) - ∫ u, d₀.Wr u| ≤ normC f r * (ε / 2 / normC f r) :=
            by gcongr
        _ = ε / 2 := by field_simp
    have e : (normF prob f r c)⁻¹ * (∫ u, psiAiry prob c (frBumpG prob (D c) c) u) - normC f r * ∫ u, d₀.Wr u =
        ((normF prob f r c)⁻¹ * (∫ u, psiAiry prob c (frBumpG prob (D c) c) u) - normC f r * ∫ u, (D c).Wr u) +
          normC f r * ((∫ u, (D c).Wr u) - ∫ u, d₀.Wr u) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith only [h4, this])
  refine ⟨⟨C_t, hCt, ?_⟩, ?_, h3, ?_⟩
  · filter_upwards [hV1, hmem] with c hc h2
    obtain ⟨hc0, h⟩ := hc
    exact ⟨hc0, h (D c) h2⟩
  · intro R hR ε hε
    have hW := (tendstoUniformlyOn_Wr hf d₀ D hD R)
    rw [Metric.tendstoUniformlyOn_iff] at hW
    filter_upwards [hW (ε / 2 / normC f r) (by positivity), hmem, hV2 R hR (ε / 2) (by positivity)]
      with c h1 h2 h3 u hu
    have h4 := h3 (D c) h2 u hu
    have h5 := h1 u hu
    rw [Real.dist_eq] at h5
    have : |normC f r * ((D c).Wr u - d₀.Wr u)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_pos hCp, abs_sub_comm]
      calc normC f r * |d₀.Wr u - (D c).Wr u| ≤ normC f r * (ε / 2 / normC f r) := by
            gcongr
        _ = ε / 2 := by field_simp
    have e : (normF prob f r c)⁻¹ * psiAiry prob c (frBumpG prob (D c) c) u - normC f r * d₀.Wr u =
        ((normF prob f r c)⁻¹ * psiAiry prob c (frBumpG prob (D c) c) u - normC f r * (D c).Wr u) +
          normC f r * ((D c).Wr u - d₀.Wr u) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith only [h4, this])
  · intro δ hδ hW
    have hπ := Real.pi_pos
    filter_upwards [h3 (normC f r * δ / 2) (by positivity), eventually_gt_atTop (0 : ℝ)] with c hlim hc
    have hFpos := normF_pos prob f r hc
    have h1 := (abs_le.mp hlim).2
    rw [integral_psiAiry_eq_neg_gVac prob hc] at h1
    have h2 : (normF prob f r c)⁻¹ * (-prob.gVac (c / 12) (frBumpG prob (D c) c) / (2 * π)) ≤
        -(normC f r * δ / 2) := by
      have : normC f r * ∫ u, d₀.Wr u ≤ -(normC f r * δ) := by
        have := mul_le_mul_of_nonneg_left hW hCp.le
        linarith only [this]
      linarith only [h1, this]
    have h3' : -prob.gVac (c / 12) (frBumpG prob (D c) c) / (2 * π) ≤
        -(normC f r * δ / 2) * normF prob f r c := by
      have := mul_le_mul_of_nonneg_left h2 hFpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hFpos.ne', one_mul] at this
      linarith only [this]
    have h4 := mul_le_mul_of_nonneg_right h3' (show (0 : ℝ) ≤ 2 * π by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h4
    linarith only [h4]

/-! ### 4. Property `sr:P` along `D c → d₀` -/

/-- `u(t_f(c) + 1) → q₀` for `t_f(c) = tAiry c (q c)` with `q c → q₀`. -/
lemma uAiry_tAiry_succ_tendsto_diag {q : ℝ → ℝ} {q₀ : ℝ} (hq : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun c => uAiry c (tAiry c (q c) + 1)) atTop (𝓝 q₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hA := (Metric.tendsto_nhds.1 (uAiry_tAiry_succ_tendsto (q₀ - ε / 2))) (ε / 2) (half_pos hε)
  have hB := (Metric.tendsto_nhds.1 (uAiry_tAiry_succ_tendsto (q₀ + ε / 2))) (ε / 2) (half_pos hε)
  filter_upwards [hA, hB, Metric.tendsto_nhds.1 hq (ε / 2) (half_pos hε), eventually_gt_atTop (0 : ℝ)]
    with c h1 h2 h3 hc
  rw [Real.dist_eq] at h1 h2 h3 ⊢
  have hlo : q₀ - ε / 2 ≤ q c := by linarith only [(abs_lt.1 h3).1]
  have hhi : q c ≤ q₀ + ε / 2 := by linarith only [(abs_lt.1 h3).2]
  have hu1 : uAiry c (tAiry c (q₀ - ε / 2) + 1) ≤ uAiry c (tAiry c (q c) + 1) :=
    uAiry_antitone hc (by linarith only [tAiry_antitone hc hlo])
  have hu2 : uAiry c (tAiry c (q c) + 1) ≤ uAiry c (tAiry c (q₀ + ε / 2) + 1) :=
    uAiry_antitone hc (by linarith only [tAiry_antitone hc hhi])
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hu1, hu2]

/-- The eventual comb data along `D c → d₀`: window `W_{f,r}(d₀)`, test `g_c = frBumpG prob (D c) c`. -/
noncomputable def frEventualDiag (prob : FixedWeightProblem) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    (d₀ : FiniteRealDesign f r n) (hd₀ : d₀.Adm) (D : ℝ → FiniteRealDesign f r n)
    (hD : Tendsto (fun c => toTuple (D c)) atTop (𝓝 (toTuple d₀))) :
    EventualCombData prob (d₀.window hfr hd₀) where
  g := fun c => frBumpG prob (D c) c
  scale := fun c => (normC f r * normF prob f r c)⁻¹
  tf := fun c => tAiry c (D c).q
  good := by
    obtain ⟨⟨C_t, hCt, hV⟩, -⟩ := proposition_V_diag prob hfr d₀ hd₀ D hD
    filter_upwards [hV] with c hc
    obtain ⟨hc0, hT, hdec, -, hpos, -⟩ := hc
    refine ⟨hc0, ?_, hT, hdec, ?_, fun t ht => (hpos t ht).le⟩
    · have := normC_pos f r
      have := normF_pos prob f r hc0
      positivity
    · have := tAiry_nonneg hc0 (D c).q
      linarith only [this]
  theta := by
    have hq : Tendsto (fun c => (D c).q) atTop (𝓝 d₀.q) :=
      ((continuous_fst.comp continuous_snd).continuousAt.tendsto).comp hD
    exact uAiry_tAiry_succ_tendsto_diag hq
  window := by
    intro R hR ε hε
    have hCp := normC_pos f r
    obtain ⟨-, hW, -⟩ := proposition_V_diag prob hfr d₀ hd₀ D hD
    filter_upwards [hW R hR (normC f r * ε) (by positivity)] with c hc u hu
    have h1 := hc u hu
    have e : (normC f r * normF prob f r c)⁻¹ * psiAiry prob c (frBumpG prob (D c) c) u -
        (d₀.window hfr hd₀).W u =
        (normC f r)⁻¹ * ((normF prob f r c)⁻¹ * psiAiry prob c (frBumpG prob (D c) c) u -
          normC f r * d₀.Wr u) := by
      rw [FiniteRealDesign.window_W, mul_inv]
      field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hCp), inv_mul_le_iff₀ hCp]
    exact h1
  limsup := by
    intro ε hε
    have hCp := normC_pos f r
    obtain ⟨-, -, hI, -⟩ := proposition_V_diag prob hfr d₀ hd₀ D hD
    filter_upwards [hI (normC f r * ε) (by positivity), eventually_gt_atTop (0 : ℝ)] with c hc hc0
    have h1 := (abs_le.1 hc).2
    rw [integral_const_mul, FiniteRealDesign.window_V]
    have h2 : (normF prob f r c)⁻¹ * (∫ u, psiAiry prob c (frBumpG prob (D c) c) u) ≤
        normC f r * (∫ u, d₀.Wr u) + normC f r * ε := by linarith only [h1]
    have e : (normC f r * normF prob f r c)⁻¹ * (∫ u, psiAiry prob c (frBumpG prob (D c) c) u) =
        (normC f r)⁻¹ * ((normF prob f r c)⁻¹ * (∫ u, psiAiry prob c (frBumpG prob (D c) c) u)) := by
      rw [mul_inv]; ring
    rw [e]
    calc (normC f r)⁻¹ * ((normF prob f r c)⁻¹ * (∫ u, psiAiry prob c (frBumpG prob (D c) c) u))
        ≤ (normC f r)⁻¹ * (normC f r * (∫ u, d₀.Wr u) + normC f r * ε) :=
          mul_le_mul_of_nonneg_left h2 (inv_pos.2 hCp).le
      _ = (∫ u, d₀.Wr u) + ε := by field_simp

/-- **`(P1)`-`(P4)` of `sr:P` for the window of `d₀` with `c`-dependent designs `D c → d₀`**
(`ut:Vac`, widths `ε'_k = λ ε̂_k(c)`, `ε̂_k(c) → ε̂_k`; sites `σ_k(c) → σ_k`). -/
noncomputable def combDesignData_FR_diag (prob : FixedWeightProblem) (S : CrossingSequence prob)
    {f r n : ℕ} (hfr : r + 2 ≤ 2 * f) (d₀ : FiniteRealDesign f r n) (hd₀ : d₀.Adm)
    (D : ℝ → FiniteRealDesign f r n)
    (hD : Tendsto (fun c => toTuple (D c)) atTop (𝓝 (toTuple d₀))) :
    CombDesignData S (d₀.window hfr hd₀) :=
  (frEventualDiag prob hfr d₀ hd₀ D hD).toComb S

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.FiniteRealDesign.tendstoUniformlyOn_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteRealDesign.tendstoUniformlyOn_W

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.tendsto_integral_Wr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_integral_Wr

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.proposition_V_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proposition_V_diag

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.combDesignData_FR_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combDesignData_FR_diag

end FormalResearch.ModularBootstrap.Upper.FiniteReal
