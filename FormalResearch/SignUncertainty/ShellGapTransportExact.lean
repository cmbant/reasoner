module

public import FormalResearch.SignUncertainty.ShellGapTransport
public import FormalResearch.SignUncertainty.ShellGapLaplace

/-!
# Exact mass transport for the limit profile (`cor:ce-projection-mass`)

Strengthening of `mass_transport` (`ShellGapTransport.lean`) under the same hypotheses
(`Φ_k → Q` locally uniformly, `∫ Φ_k = 0`, `∫ |Φ_k| = 1`, `Φ_k ≥ 0` on every fixed half line
`u ≤ a < u_*` for large `k`, uniformly small absolute mass on `u > b` for large `b`):

* `Q ≥ 0` on `u ≤ u_*` and `∫_{u_*}^∞ Q_- = ∫ Q_- = 1/2` (equality; `mass_transport` has `≥ 1/2`);
* `(Φ_k)_- → Q_-` in `L¹`;
* the positive mass of `Φ_k` outside `[-n, n]` tends (`k → ∞`) to `1/2 - ∫_{[-n,n]} Q_+`, and this tends
  (`n → ∞`) to `-∫ Q`;
* `Φ_k → Q` in `L¹` iff `∫ Q = 0`.

(In the paper's notation `Q` is `2 Q_∞`.)
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.SignUncertainty

lemma pn_decomp (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

lemma pospart_lip (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := abs_max_sub_max_le_abs x y 0

lemma abs_max_zero (x : ℝ) : |max x 0| = max x 0 := abs_of_nonneg (le_max_right _ _)

lemma tendsto_setIntegral_Icc_nat {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun n : ℕ => ∫ u in Icc (-(n : ℝ)) n, f u) atTop (𝓝 (∫ u, f u)) := by
  have hmono : Monotone (fun n : ℕ => Icc (-(n : ℝ)) n) := fun m n hmn =>
    Icc_subset_Icc (neg_le_neg (by exact_mod_cast hmn)) (by exact_mod_cast hmn)
  have hU : (⋃ n : ℕ, Icc (-(n : ℝ)) n) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.2 ⟨n, abs_le.mp hn⟩
  have ht := tendsto_setIntegral_of_monotone (μ := volume) (f := f)
    (fun n => measurableSet_Icc) hmono (by rw [hU]; exact hf.integrableOn)
  rwa [hU, Measure.restrict_univ] at ht

lemma compl_Icc_tail_small {a : ℝ → ℝ} (ha : Integrable a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∫ u in (Icc (-(n : ℝ)) n)ᶜ, |a u| ≤ δ := by
  obtain ⟨R, -, hR⟩ := exists_compl_small ha hδ
  refine ⟨⌈R⌉₊, fun n hn => le_trans ?_ hR⟩
  have hRn : R ≤ (n : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast hn)
  have hsub : (Icc (-(n : ℝ)) n)ᶜ ⊆ (Icc (-R) R)ᶜ := by
    intro x hx hx'
    exact hx ⟨le_trans (neg_le_neg hRn) hx'.1, le_trans hx'.2 hRn⟩
  exact setIntegral_mono_set ha.abs.integrableOn (Eventually.of_forall fun u => abs_nonneg _)
    hsub.eventuallySubset

lemma setIntegral_compl_Icc_le {f : ℝ → ℝ} (hf : Integrable f) (hnn : ∀ u, 0 ≤ f u) (n : ℕ) :
    ∫ u in (Icc (-(n : ℝ)) n)ᶜ, f u ≤ (∫ u in Iic (-(n : ℝ)), f u) + ∫ u in Ioi (n : ℝ), f u := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hdisj : Disjoint (Iic (-(n : ℝ))) (Ioi (n : ℝ)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : x ≤ -(n : ℝ) := hx
    have h2 : (n : ℝ) < x := hx'
    linarith
  rw [← setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn]
  have hsub : (Icc (-(n : ℝ)) n)ᶜ ⊆ Iic (-(n : ℝ)) ∪ Ioi (n : ℝ) := by
    intro x hx
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h
    · exact Or.inl h.le
    · exact Or.inr h
  exact setIntegral_mono_set hf.integrableOn (Eventually.of_forall hnn) hsub.eventuallySubset

/-- `L¹` convergence from local uniform convergence and tightness. -/
lemma l1_tendsto_of_tight {g : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hU : ∀ R : ℝ, TendstoUniformlyOn g G atTop (Icc (-R) R))
    (hgi : ∀ k, Integrable (g k)) (hGi : Integrable G)
    (htight : ∀ δ > 0, ∃ n : ℕ, (∀ᶠ k in atTop, ∫ u in (Icc (-(n : ℝ)) n)ᶜ, |g k u| ≤ δ) ∧
      ∫ u in (Icc (-(n : ℝ)) n)ᶜ, |G u| ≤ δ) :
    Tendsto (fun k => ∫ u, |g k u - G u|) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn1, hn2⟩ := htight (ε / 4) (by positivity)
  have hab : -(n : ℝ) ≤ n := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hunif0 : TendstoUniformlyOn (fun k u => |g k u - G u|) (fun _ => (0 : ℝ)) atTop
      (Icc (-(n : ℝ)) n) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hU n) e he] with k hk x hx
    have := hk x hx
    rw [Real.dist_eq] at this ⊢
    simpa [abs_sub_comm] using this
  have hmid := setIntegral_Icc_tendsto_unif (g := fun k u => |g k u - G u|) (G := fun _ => (0 : ℝ))
    hab hunif0 (Eventually.of_forall fun k => (((hgi k).sub hGi).abs).integrableOn)
    (integrableOn_const (by simp))
  simp only [integral_zero] at hmid
  filter_upwards [hn1, hmid.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < ε / 4))]
    with k hk1 hk2
  have hsp := integral_add_compl (μ := volume) (measurableSet_Icc (a := -(n : ℝ)) (b := n))
    ((hgi k).sub hGi).abs
  simp only [Pi.sub_apply] at hsp
  have hle : ∫ u in (Icc (-(n : ℝ)) n)ᶜ, |g k u - G u| ≤
      (∫ u in (Icc (-(n : ℝ)) n)ᶜ, |g k u|) + ∫ u in (Icc (-(n : ℝ)) n)ᶜ, |G u| := by
    rw [← integral_add (hgi k).abs.integrableOn hGi.abs.integrableOn]
    refine setIntegral_mono_on ((hgi k).sub hGi).abs.integrableOn
      ((hgi k).abs.add hGi.abs).integrableOn measurableSet_Icc.compl fun u _ => ?_
    exact abs_sub _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun u => abs_nonneg _)]
  linarith

/-- **Exact mass transport** (`cor:ce-projection-mass`, `ce_projection_mass.tex`; `Q` is the paper's
`2 Q_∞`): under the hypotheses of `mass_transport`, `Q ≥ 0` on `u ≤ u_*`, `∫_{u_*}^∞ Q_- = 1/2`,
`(Φ_k)_- → Q_-` in `L¹`, the positive mass of `Φ_k` outside `[-n, n]` tends (`k → ∞`) to `e n`
with `e n → -∫ Q`, and `Φ_k → Q` in `L¹` iff `∫ Q = 0`. -/
theorem mass_transport_exact {Φ : ℕ → ℝ → ℝ} {Q : ℝ → ℝ} {ustar : ℝ}
    (hQc : Continuous Q) (hQi : Integrable Q) (hΦi : ∀ k, Integrable (Φ k))
    (hloc : TendstoLocallyUniformlyOn Φ Q atTop univ)
    (hzero : ∀ k, ∫ u, Φ k u = 0) (habs : ∀ k, ∫ u, |Φ k u| = 1)
    (hleft : ∀ a < ustar, ∀ᶠ k in atTop, ∀ u ≤ a, 0 ≤ Φ k u)
    (htail : ∀ δ > 0, ∃ b₀ : ℝ, ∀ b ≥ b₀, ∀ᶠ k in atTop, ∫ u in Ioi b, |Φ k u| ≤ δ) :
    (∀ u ≤ ustar, 0 ≤ Q u) ∧
    (∫ u in Ioi ustar, max (-Q u) 0 = 1 / 2) ∧
    (Tendsto (fun k => ∫ u, |max (-Φ k u) 0 - max (-Q u) 0|) atTop (𝓝 0)) ∧
    (∃ e : ℕ → ℝ, (∀ n : ℕ, Tendsto (fun k => ∫ u in (Icc (-(n : ℝ)) n)ᶜ, max (Φ k u) 0) atTop
        (𝓝 (e n))) ∧ Tendsto e atTop (𝓝 (-∫ u, Q u))) ∧
    (Tendsto (fun k => ∫ u, |Φ k u - Q u|) atTop (𝓝 0) ↔ ∫ u, Q u = 0) := by
  have hU : ∀ R : ℝ, TendstoUniformlyOn Φ Q atTop (Icc (-R) R) := fun R =>
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
      (hloc.mono (subset_univ _))
  have hQneg : Integrable (fun u => max (-Q u) 0) := hQi.neg.pos_part
  have hQpos : Integrable (fun u => max (Q u) 0) := hQi.pos_part
  have hNi : ∀ k, Integrable (fun u => max (-Φ k u) 0) := fun k => (hΦi k).neg.pos_part
  have hPi : ∀ k, Integrable (fun u => max (Φ k u) 0) := fun k => (hΦi k).pos_part
  -- masses of the positive and negative parts of `Φ k`
  have hψ : ∀ k, (∫ u, max (-Φ k u) 0 = 1 / 2) ∧ (∫ u, max (Φ k u) 0 = 1 / 2) := by
    intro k
    have e1 : (fun u => max (-Φ k u) 0) = fun u => (|Φ k u| - Φ k u) / 2 := by
      funext u
      rcases le_total 0 (Φ k u) with h | h
      · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
    have e2 : (fun u => max (Φ k u) 0) = fun u => (|Φ k u| + Φ k u) / 2 := by
      funext u
      rcases le_total 0 (Φ k u) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · rw [abs_of_nonpos h, max_eq_right h]; ring
    refine ⟨?_, ?_⟩
    · rw [e1, integral_div, integral_sub (hΦi k).abs (hΦi k), habs k, hzero k]; norm_num
    · rw [e2, integral_div, integral_add (hΦi k).abs (hΦi k), habs k, hzero k]; norm_num
  -- `Q ≥ 0` on `u ≤ u_*`
  have hQnn : ∀ u ≤ ustar, 0 ≤ Q u := by
    have hlt : ∀ u < ustar, 0 ≤ Q u := fun u hu => by
      refine ge_of_tendsto (hloc.tendsto_at (mem_univ u)) ?_
      filter_upwards [hleft u hu] with k hk
      exact hk u le_rfl
    have hclosed : IsClosed {u : ℝ | 0 ≤ Q u} := isClosed_le continuous_const hQc
    intro u hu
    have : u ∈ closure (Iio ustar) := by rw [closure_Iio]; exact hu
    exact closure_minimal (fun x hx => hlt x hx) hclosed this
  have hN0 : ∀ u ≤ ustar, max (-Q u) 0 = 0 := fun u hu => max_eq_right (by linarith [hQnn u hu])
  -- tightness of the negative parts
  have hNtight : ∀ δ > 0, ∃ n : ℕ,
      (∀ᶠ k in atTop, ∫ u in (Icc (-(n : ℝ)) n)ᶜ, |max (-Φ k u) 0| ≤ δ) ∧
      ∫ u in (Icc (-(n : ℝ)) n)ᶜ, |max (-Q u) 0| ≤ δ := by
    intro δ hδ
    obtain ⟨b₀, hb₀⟩ := htail δ hδ
    obtain ⟨N1, hN1⟩ := compl_Icc_tail_small hQneg hδ
    obtain ⟨N2, hN2⟩ := exists_nat_ge b₀
    obtain ⟨N3, hN3⟩ := exists_nat_gt (-(ustar - 1))
    set n : ℕ := max (max N1 N2) N3 with hn
    have hnN1 : N1 ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hnN2 : (N2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
    have hnN3 : (N3 : ℝ) ≤ n := by exact_mod_cast le_max_right _ _
    refine ⟨n, ?_, hN1 n hnN1⟩
    filter_upwards [hleft (ustar - 1) (by linarith), hb₀ n (le_trans hN2 hnN2)] with k hk1 hk2
    simp only [abs_max_zero]
    refine le_trans (setIntegral_compl_Icc_le (hNi k) (fun u => le_max_right _ _) n) ?_
    have h1 : ∫ u in Iic (-(n : ℝ)), max (-Φ k u) 0 = 0 := by
      rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ => (0 : ℝ))
        (fun u hu => max_eq_right (by linarith [hk1 u (le_trans hu (by linarith : -(n : ℝ) ≤ ustar - 1))]))]
      simp
    have h3 : ∫ u in Ioi (n : ℝ), max (-Φ k u) 0 ≤ ∫ u in Ioi (n : ℝ), |Φ k u| :=
      setIntegral_mono_on (hNi k).integrableOn (hΦi k).abs.integrableOn
        measurableSet_Ioi fun u _ => max_le (neg_le_abs _) (abs_nonneg _)
    linarith
  have hNL1 := l1_tendsto_of_tight (g := fun k u => max (-Φ k u) 0) (G := fun u => max (-Q u) 0)
    (fun R => tendstoUniformlyOn_lip (hU R) negpart_lip) hNi hQneg
    hNtight
  -- the negative mass of the limit is exactly `1/2`
  have hNmass : ∫ u, max (-Q u) 0 = 1 / 2 := by
    have h1 : Tendsto (fun k => ∫ u, max (-Φ k u) 0) atTop (𝓝 (∫ u, max (-Q u) 0)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
        (fun k => ?_) hNL1)
      rw [Real.norm_eq_abs, ← integral_sub (hNi k) hQneg]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun u => max (-Φ k u) 0 - max (-Q u) 0)
    have h2 : Tendsto (fun k => ∫ u, max (-Φ k u) 0) atTop (𝓝 (1 / 2)) := by
      have : (fun k => ∫ u, max (-Φ k u) 0) = fun _ => (1 / 2 : ℝ) := funext fun k => (hψ k).1
      rw [this]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hNIoi : ∫ u in Ioi ustar, max (-Q u) 0 = 1 / 2 := by
    have h1 := integral_add_compl (μ := volume) (measurableSet_Iic (a := ustar)) hQneg
    rw [compl_Iic] at h1
    have h2 : ∫ u in Iic ustar, max (-Q u) 0 = 0 := by
      rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ => (0 : ℝ)) (fun u hu => hN0 u hu)]
      simp
    linarith
  -- escaping positive mass
  have hesc : ∀ n : ℕ, Tendsto (fun k => ∫ u in (Icc (-(n : ℝ)) n)ᶜ, max (Φ k u) 0) atTop
      (𝓝 (1 / 2 - ∫ u in Icc (-(n : ℝ)) n, max (Q u) 0)) := by
    intro n
    have hab : -(n : ℝ) ≤ n := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hlim := setIntegral_Icc_tendsto_unif (g := fun k u => max (Φ k u) 0)
      (G := fun u => max (Q u) 0) hab (tendstoUniformlyOn_lip (hU n) pospart_lip)
      (Eventually.of_forall fun k => (hPi k).integrableOn) hQpos.integrableOn
    have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hlim
    refine this.congr fun k => ?_
    have hsp := integral_add_compl (μ := volume) (measurableSet_Icc (a := -(n : ℝ)) (b := n))
      (hPi k)
    rw [(hψ k).2] at hsp
    linarith
  have hQdec : ∫ u, Q u = (∫ u, max (Q u) 0) - 1 / 2 := by
    rw [← hNmass, ← integral_sub hQpos hQneg]
    exact integral_congr_ae (Eventually.of_forall fun u => pn_decomp (Q u))
  have hetend : Tendsto (fun n : ℕ => 1 / 2 - ∫ u in Icc (-(n : ℝ)) n, max (Q u) 0) atTop
      (𝓝 (-∫ u, Q u)) := by
    have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (tendsto_setIntegral_Icc_nat hQpos)
    convert this using 2
    rw [hQdec]; ring
  refine ⟨hQnn, hNIoi, hNL1, ⟨_, hesc, hetend⟩, ⟨fun hL1 => ?_, fun hQ0 => ?_⟩⟩
  · -- `L¹` convergence forces `∫ Q = 0`
    have hb : ∀ k, |∫ u, Q u| ≤ ∫ u, |Φ k u - Q u| := fun k => by
      have h := norm_integral_le_integral_norm (μ := volume) (fun u => Φ k u - Q u)
      rw [integral_sub (hΦi k) hQi, hzero k, zero_sub, Real.norm_eq_abs, abs_neg] at h
      simpa only [Real.norm_eq_abs] using h
    have := ge_of_tendsto' hL1 hb
    exact abs_nonpos_iff.mp (by simpa using this)
  · -- `∫ Q = 0` gives tightness of the positive parts
    have he0 : Tendsto (fun n : ℕ => 1 / 2 - ∫ u in Icc (-(n : ℝ)) n, max (Q u) 0) atTop (𝓝 0) := by
      simpa [hQ0] using hetend
    have hPtight : ∀ δ > 0, ∃ n : ℕ,
        (∀ᶠ k in atTop, ∫ u in (Icc (-(n : ℝ)) n)ᶜ, |max (Φ k u) 0| ≤ δ) ∧
        ∫ u in (Icc (-(n : ℝ)) n)ᶜ, |max (Q u) 0| ≤ δ := by
      intro δ hδ
      obtain ⟨N, hN⟩ := compl_Icc_tail_small hQpos hδ
      obtain ⟨n, hn1, hn2⟩ := ((eventually_ge_atTop N).and
        (he0.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < δ)))).exists
      refine ⟨n, ?_, hN n hn1⟩
      filter_upwards [(hesc n).eventually (eventually_lt_nhds (lt_of_lt_of_le hn2 (le_refl _)))]
        with k hk
      simp only [abs_max_zero]
      exact hk.le
    have hPL1 := l1_tendsto_of_tight (g := fun k u => max (Φ k u) 0) (G := fun u => max (Q u) 0)
      (fun R => tendstoUniformlyOn_lip (hU R) pospart_lip) hPi hQpos
      hPtight
    have hsum := hPL1.add hNL1
    rw [add_zero] at hsum
    refine squeeze_zero (fun k => integral_nonneg fun u => abs_nonneg _) (fun k => ?_) hsum
    have i1 : Integrable (fun u => |max (Φ k u) 0 - max (Q u) 0|) := ((hPi k).sub hQpos).abs
    have i2 : Integrable (fun u => |max (-Φ k u) 0 - max (-Q u) 0|) := ((hNi k).sub hQneg).abs
    rw [← integral_add i1 i2]
    refine integral_mono ((hΦi k).sub hQi).abs (i1.add i2) fun u => ?_
    have e := pn_decomp (Φ k u)
    have e' := pn_decomp (Q u)
    have : Φ k u - Q u = (max (Φ k u) 0 - max (Q u) 0) - (max (-Φ k u) 0 - max (-Q u) 0) := by
      linarith
    simp only
    rw [this]
    exact abs_sub _ _

/-- info: 'FormalResearch.SignUncertainty.mass_transport_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mass_transport_exact

end FormalResearch.SignUncertainty
