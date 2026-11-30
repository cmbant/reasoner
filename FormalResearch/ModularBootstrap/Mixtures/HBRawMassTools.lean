module

public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassWindow
public import FormalResearch.ModularBootstrap.Mixtures.SourceCardyWindow

/-!
# Generic shrinking-window machinery (`dsl:hb-shrinking-raw`)

Fixed-weight, sequence-level lemmas for the shrinking-window headlines of `HBRawMassShrink`: the window
identity for spectral masses, physical-window containment and the Airy Lipschitz bound, the Markov tail,
the uniform Cardy-Jacobian ratio, and the shrinking-mass limit `ν_n(I_n) w(T_n) → ω`. No Hermite-Biehler
datum is used.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ArgPrinciple
/-- Local finiteness of a spectral measure when the crossing measure has no mass below a positive
threshold `τ0`, except for finitely many positive atoms. -/
lemma spectral_locFin_of_sites {C : CommonSource} {c : ℝ} (hc : 0 < c)
    (ha : 12 * C.a₀ ≤ c) (meas : SourceCrossingMeasure C.src (c / 12))
    {F : Set ℝ} (hF : F.Finite) (hF_pos : ∀ x ∈ F, 0 < x) {τ0 : ℝ} (hτ0 : 0 < τ0)
    (hcov : meas.ν (F ∪ Ici τ0)ᶜ = 0) :
    IsLocallyFiniteMeasure (spectralMeasureSrc C.src c meas.ν) := by
  classical
  have hS_fin : (F ∪ {τ0}).Finite := hF.union (Set.finite_singleton _)
  have hS_ne : hS_fin.toFinset.Nonempty := ⟨τ0, hS_fin.mem_toFinset.mpr (Or.inr rfl)⟩
  obtain ⟨τ_min, hτ_mem, hτ_le⟩ := hS_fin.toFinset.exists_min_image id hS_ne
  have hτ_pos : 0 < τ_min := by
    rcases hS_fin.mem_toFinset.mp hτ_mem with h | h
    · exact hF_pos _ h
    · rw [mem_singleton_iff.mp h]; exact hτ0
  have hgap : meas.ν (Iio τ_min) = 0 := by
    refine measure_mono_null (fun t ht => ?_) hcov
    intro hmem
    have hle : τ_min ≤ t := by
      rcases hmem with htF | ht_ge
      · exact hτ_le t (hS_fin.mem_toFinset.mpr (Or.inl htF))
      · exact (hτ_le τ0 (hS_fin.mem_toFinset.mpr (Or.inr rfl))).trans ht_ge
    exact absurd ht (not_lt.mpr hle)
  exact isLocallyFiniteMeasure_spectralMeasureSrc C hc ha meas hτ_pos hgap

/-- The support of a function vanishing off a closed set lies in that set. -/
lemma tsupport_subset_of_zero_off {f : ℝ → ℝ} {K : Set ℝ} (hK : IsClosed K)
    (h : ∀ u, u ∉ K → f u = 0) : tsupport f ⊆ K :=
  closure_minimal (fun u hu => by
    by_contra hnot
    exact hu (h u hnot)) hK

/-- Choice of a tent radius: for a node `z_k` with isolating radius `r`, there is `δ > 0` such that
the outer tent of radius `r + δ` still lies strictly inside the window `(CD.a, CD.b)` and misses every other
node. -/
lemma exists_tent_delta {K : ℕ} (z : Fin K → ℝ) (k : Fin K) {A B r : ℝ} (hr : 0 < r)
    (hA : A < z k - r) (hB : z k + r < B) (hsep : ∀ j : Fin K, j ≠ k → r < |z j - z k|) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ A < z k - (r + δ) ∧ z k + (r + δ) < B ∧
      ∀ j : Fin K, j ≠ k → r + δ ≤ |z j - z k| := by
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < r := gt_mem_nhds hr
  have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < (z k - r) - A := gt_mem_nhds (by linarith)
  have h3 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < B - (z k + r) := gt_mem_nhds (by linarith)
  have h4 : ∀ j : Fin K, ∀ᶠ δ in 𝓝 (0 : ℝ), j ≠ k → δ < |z j - z k| - r := by
    intro j
    by_cases hj : j = k
    · exact Eventually.of_forall fun _ hne => absurd hj hne
    · exact (gt_mem_nhds (by linarith [hsep j hj])).mono fun δ hδ _ => hδ
  have hall := h1.and (h2.and (h3.and (eventually_all.2 h4)))
  obtain ⟨δ, ⟨hδr, hδA, hδB, hδs⟩, hδpos⟩ :=
    ((hall.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi (0 : ℝ))).exists
  exact ⟨δ, show 0 < δ from hδpos, hδr.le, by linarith, by linarith,
    fun j hj => by linarith [hδs j hj]⟩


lemma abs_gt_of_notMem_Icc {u z R : ℝ} (hu : u ∉ Icc (z - R) (z + R)) : R < |u - z| := by
  by_contra h
  push_neg at h
  exact hu ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

/-- **Markov tail.** If `G ≥ 1` a.e. on `W \ I` and `G w` is integrable on `Wc`, the mass of `w` on `W \ I`
is at most the `G`-weighted mass on `Wc`. -/
lemma markov_tail {ν : Measure ℝ} {w G : ℝ → ℝ} {I W Wc : Set ℝ} (hI : MeasurableSet I)
    (hW : MeasurableSet W) (hWc : MeasurableSet Wc) (hWW : W ⊆ Wc)
    (hw_nn : ∀ t ∈ Wc, 0 ≤ w t) (hG_nn : ∀ t ∈ Wc, 0 ≤ G t)
    (hw_int : IntegrableOn w (W \ I) ν) (hGw_int : IntegrableOn (fun t => G t * w t) Wc ν)
    (hG_ge : ∀ᵐ t ∂ν, t ∈ W \ I → 1 ≤ G t) :
    ∫ t in W \ I, w t ∂ν ≤ ∫ t in Wc, G t * w t ∂ν := by
  have hWI : MeasurableSet (W \ I) := hW.diff hI
  have hsub : W \ I ⊆ Wc := fun t ht => hWW ht.1
  have hL : Integrable ((W \ I).indicator w) ν := (integrable_indicator_iff hWI).2 hw_int
  have hR : Integrable (Wc.indicator (fun t => G t * w t)) ν :=
    (integrable_indicator_iff hWc).2 hGw_int
  rw [← integral_indicator hWI, ← integral_indicator hWc]
  refine integral_mono_ae hL hR ?_
  filter_upwards [hG_ge] with t ht
  by_cases htWI : t ∈ W \ I
  · rw [indicator_of_mem htWI, indicator_of_mem (hsub htWI)]
    have hwt : 0 ≤ w t := hw_nn t (hsub htWI)
    have hGt := ht htWI
    nlinarith [mul_nonneg hwt (sub_nonneg.2 hGt)]
  · rw [indicator_of_notMem htWI]
    by_cases htWc : t ∈ Wc
    · rw [indicator_of_mem htWc]
      have hwt := hw_nn t htWc
      have hGt := hG_nn t htWc
      exact mul_nonneg hGt hwt
    · rw [indicator_of_notMem htWc]

/-- Spectral-weight ratio near one, uniformly on a bounded Airy window. For `Q₀ = π/ξ_* + 1` and
`Q₀ |t - t₀| ≤ 1`, the ratio `w(t₀)/w(t)` of spectral weights is within `3ε + 2 Q₀ |t - t₀|` of one. -/
lemma sw_ratio_near_one (C : CommonSource) {M : ℝ} (_hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ : ℝ, max (max 1 (24 * C.a₀)) (12 * C.a₀) ≤ c₀ ∧
      ∀ {c t t₀ : ℝ}, c₀ ≤ c → 0 < t → 0 < t₀ → |uAiry c t| ≤ M → |uAiry c t₀| ≤ M →
        (Real.pi / xiStar + 1) * |t - t₀| ≤ 1 →
        |spectralWeightSrc C.src c t₀ / spectralWeightSrc C.src c t - 1| ≤
          3 * ε + 2 * (Real.pi / xiStar + 1) * |t - t₀| := by
  have hmin : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨c₀, hc₀, H⟩ := src_cardyV_mul_jAiry_window_ratio C (M := M) (min ε 1) hmin
  refine ⟨c₀, hc₀, fun {c t t₀} hc ht ht₀ hu hu₀ hh => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le one_pos
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hc₀ hc))
  have hc12 : 12 * C.a₀ ≤ c := by
    exact le_trans (le_max_right _ _) (le_trans hc₀ hc)
  obtain ⟨hx, hx0, hratio, hE, hq⟩ := H hc ht ht₀ hu hu₀
  have hV : 0 < C.src.cardyV (c / 12) t := C.cardyV_pos_of hc12 ht
  have hV₀ : 0 < C.src.cardyV (c / 12) t₀ := C.cardyV_pos_of hc12 ht₀
  have hJ : 0 < jAiry c t := jAiry_pos hc0 ht
  have hJ₀ : 0 < jAiry c t₀ := jAiry_pos hc0 ht₀
  have hX : spectralWeightSrc C.src c t₀ / spectralWeightSrc C.src c t =
      (C.src.cardyV (c / 12) t * jAiry c t) / (C.src.cardyV (c / 12) t₀ * jAiry c t₀) := by
    unfold spectralWeightSrc
    field_simp
  rw [hX]
  set P := (C.src.cardyV (c / 12) t * jAiry c t) / (C.src.cardyV (c / 12) t₀ * jAiry c t₀) with hP
  set E := c * (2 * Real.pi / 3) * (Real.sqrt (3 * t / c) - Real.sqrt (3 * t₀ / c)) with hEdef
  set q := Real.pi / min (Real.sqrt (3 * t / c)) (Real.sqrt (3 * t₀ / c)) with hqdef
  have hq_le : q ≤ Real.pi / xiStar + 1 := by
    have := (abs_le.mp hq).2
    have h1 : min ε 1 ≤ 1 := min_le_right _ _
    linarith
  have hq_nn : 0 ≤ q := by
    have hm : 0 < min (Real.sqrt (3 * t / c)) (Real.sqrt (3 * t₀ / c)) := by
      have := xiStar_pos
      exact lt_of_lt_of_le (by linarith [hx, hx0, xiStar_pos]) (le_min hx hx0)
    exact div_nonneg Real.pi_pos.le hm.le
  have hEQ : |E| ≤ (Real.pi / xiStar + 1) * |t - t₀| := by
    have h1 : |E| ≤ q * |t - t₀| := hE
    exact h1.trans (mul_le_mul_of_nonneg_right hq_le (abs_nonneg _))
  have hE1 : |E| ≤ 1 := hEQ.trans hh
  set Y := P * Real.exp (-E) with hY
  have hPY : P = Y * Real.exp E := by
    rw [hY, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hYb : |Y - 1| ≤ ε := hratio.trans (min_le_left _ _)
  have hexpE : Real.exp E ≤ 3 := by
    have h1 : E ≤ 1 := (abs_le.mp hE1).2
    have h2 := Real.exp_le_exp.mpr h1
    have h3 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith
  have hexp_pos : 0 < Real.exp E := Real.exp_pos E
  have hpart1 : |(Y - 1) * Real.exp E| ≤ 3 * ε := by
    rw [abs_mul, abs_of_pos hexp_pos]
    have := mul_le_mul hYb hexpE hexp_pos.le hε.le
    linarith
  have hpart2 : |Real.exp E - 1| ≤ 2 * ((Real.pi / xiStar + 1) * |t - t₀|) :=
    (Real.abs_exp_sub_one_le hE1).trans (by linarith [hEQ])
  have hsplit : P - 1 = (Y - 1) * Real.exp E + (Real.exp E - 1) := by
    rw [hPY]; ring
  rw [hsplit]
  calc |(Y - 1) * Real.exp E + (Real.exp E - 1)|
      ≤ |(Y - 1) * Real.exp E| + |Real.exp E - 1| := abs_add_le _ _
    _ ≤ 3 * ε + 2 * ((Real.pi / xiStar + 1) * |t - t₀|) := add_le_add hpart1 hpart2
    _ = 3 * ε + 2 * (Real.pi / xiStar + 1) * |t - t₀| := by ring

/-- **Airy Lipschitz bound.** Where `√(3t₀/c) ≥ ξ_*/2` and `c ≥ 1`, `|u_c(t) - u_c(t₀)| ≤ (6β/ξ_*) |t - t₀|`
for every `t ≥ 0`; no window hypothesis is needed. -/
lemma uAiry_lipschitz_of_xi {c t t₀ : ℝ} (hc1 : 1 ≤ c) (ht : 0 ≤ t) (ht₀ : 0 ≤ t₀)
    (hx₀ : xiStar / 2 ≤ Real.sqrt (3 * t₀ / c)) :
    |uAiry c t - uAiry c t₀| ≤ 6 * betaTip / xiStar * |t - t₀| := by
  have hc0 : 0 < c := by linarith
  have hξ := xiStar_pos
  have hβ := betaTip_pos
  have hx_nn : 0 ≤ Real.sqrt (3 * t / c) := Real.sqrt_nonneg _
  have hx0_nn : 0 ≤ Real.sqrt (3 * t₀ / c) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (3 * t / c) ^ 2 - Real.sqrt (3 * t₀ / c) ^ 2 = 3 * (t - t₀) / c := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have hfac : (Real.sqrt (3 * t / c) - Real.sqrt (3 * t₀ / c)) *
      (Real.sqrt (3 * t / c) + Real.sqrt (3 * t₀ / c)) = 3 * (t - t₀) / c := by
    rw [← hsq]; ring
  have hsum : xiStar / 2 ≤ Real.sqrt (3 * t / c) + Real.sqrt (3 * t₀ / c) := by linarith
  have hdx : |Real.sqrt (3 * t / c) - Real.sqrt (3 * t₀ / c)| ≤ 6 * |t - t₀| / (c * xiStar) := by
    have h1 : |Real.sqrt (3 * t / c) - Real.sqrt (3 * t₀ / c)| * (xiStar / 2) ≤
        |Real.sqrt (3 * t / c) - Real.sqrt (3 * t₀ / c)| *
          (Real.sqrt (3 * t / c) + Real.sqrt (3 * t₀ / c)) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    have h2 : |Real.sqrt (3 * t / c) - Real.sqrt (3 * t₀ / c)| *
        (Real.sqrt (3 * t / c) + Real.sqrt (3 * t₀ / c)) = 3 * |t - t₀| / c := by
      have hpos : 0 ≤ Real.sqrt (3 * t / c) + Real.sqrt (3 * t₀ / c) := by linarith
      rw [← abs_of_nonneg hpos, ← abs_mul, hfac, abs_div, abs_of_pos hc0, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [le_div_iff₀ (mul_pos hc0 hξ)]
    have : |Real.sqrt (3 * t / c) - Real.sqrt (3 * t₀ / c)| * (c * xiStar) =
        2 * c * (|Real.sqrt (3 * t / c) - Real.sqrt (3 * t₀ / c)| * (xiStar / 2)) := by ring
    rw [this]
    have h3 : 2 * c * (|Real.sqrt (3 * t / c) - Real.sqrt (3 * t₀ / c)| * (xiStar / 2)) ≤
        2 * c * (3 * |t - t₀| / c) / 1 := by
      rw [← h2]; nlinarith [abs_nonneg (Real.sqrt (3 * t / c) - Real.sqrt (3 * t₀ / c))]
    have h4 : 2 * c * (3 * |t - t₀| / c) = 6 * |t - t₀| := by field_simp; ring
    linarith
  have hcpow : c ^ ((2 : ℝ) / 3) ≤ c := by
    have h := Real.rpow_le_rpow_of_exponent_le hc1 (show (2 : ℝ) / 3 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hdiff : uAiry c t - uAiry c t₀ =
      -(betaTip * c ^ ((2 : ℝ) / 3)) * (Real.sqrt (3 * t / c) - Real.sqrt (3 * t₀ / c)) := by
    unfold uAiry; ring
  rw [hdiff, abs_mul, abs_neg, abs_of_pos (mul_pos hβ (Real.rpow_pos_of_pos (by linarith) _))]
  calc betaTip * c ^ ((2 : ℝ) / 3) * |Real.sqrt (3 * t / c) - Real.sqrt (3 * t₀ / c)|
      ≤ betaTip * c * (6 * |t - t₀| / (c * xiStar)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcpow hβ.le) hdx (abs_nonneg _)
          (mul_nonneg hβ.le hc0.le)
    _ = 6 * betaTip / xiStar * |t - t₀| := by field_simp

/-- **Eventually `√(3T/c) ≥ ξ_*/2`.** If `u_c(T)` converges, the endpoint's `x`-coordinate is eventually
bounded below by `ξ_*/2`, since `u = -β (x - ξ_*) c^{2/3}` and `c^{2/3} → ∞`. -/
lemma eventually_xi_half_le {c T : ℕ → ℝ} {z : ℝ} (hc : Tendsto c atTop atTop)
    (hT : Tendsto (fun n => uAiry (c n) (T n)) atTop (𝓝 z)) :
    ∀ᶠ n in atTop, xiStar / 2 ≤ Real.sqrt (3 * T n / c n) := by
  have hξ := xiStar_pos
  have hβ := betaTip_pos
  have hpow : Tendsto (fun n => betaTip * (c n) ^ ((2 : ℝ) / 3)) atTop atTop :=
    Tendsto.const_mul_atTop hβ ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc)
  filter_upwards [hT.eventually (Metric.ball_mem_nhds z zero_lt_one), hpow.eventually_gt_atTop
    ((|z| + 1) * 2 / xiStar), hc.eventually_gt_atTop 0] with n hu hpn hcn
  have hu' : |uAiry (c n) (T n)| ≤ |z| + 1 := by
    rw [Real.dist_eq] at hu
    have h2 : |uAiry (c n) (T n)| ≤ |uAiry (c n) (T n) - z| + |z| := by
      have := abs_add_le (uAiry (c n) (T n) - z) z
      simpa using this
    linarith
  have hid : uAiry (c n) (T n) = -(betaTip * (c n) ^ ((2 : ℝ) / 3)) *
      (Real.sqrt (3 * T n / c n) - xiStar) := by unfold uAiry; ring
  by_contra hcon
  push_neg at hcon
  have hgap : xiStar / 2 < xiStar - Real.sqrt (3 * T n / c n) := by linarith
  have habs : |Real.sqrt (3 * T n / c n) - xiStar| > xiStar / 2 := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  have hprod : |uAiry (c n) (T n)| = betaTip * (c n) ^ ((2 : ℝ) / 3) *
      |Real.sqrt (3 * T n / c n) - xiStar| := by
    rw [hid, abs_mul, abs_neg, abs_of_pos (mul_pos hβ (Real.rpow_pos_of_pos hcn _))]
  have h5 : betaTip * (c n) ^ ((2 : ℝ) / 3) * (xiStar / 2) ≤
      betaTip * (c n) ^ ((2 : ℝ) / 3) * |Real.sqrt (3 * T n / c n) - xiStar| :=
    mul_le_mul_of_nonneg_left habs.le (by positivity)
  have h6 : (|z| + 1) * 2 / xiStar * xiStar / 2 = |z| + 1 := by field_simp
  have h7 : |z| + 1 < betaTip * (c n) ^ ((2 : ℝ) / 3) * (xiStar / 2) := by
    have := mul_lt_mul_of_pos_right hpn (half_pos hξ)
    nlinarith [this, h6]
  linarith

/-- The inner shrinking window in physical time: `{t > 0 | |t - T| ≤ h}`. -/
def shrinkI (T h : ℝ) : Set ℝ := {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ |t - T| ≤ h}

/-- The isolating window of the node `z` in physical time: `{t > 0 | u_c(t) ∈ (z - r, z + r)}`. -/
def shrinkW (c z r : ℝ) : Set ℝ := {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ uAiry c t ∈ Ioo (z - r) (z + r)}

/-- The closed isolating window, the domain of the moment bounds. -/
def shrinkWc (c z r : ℝ) : Set ℝ := {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ |uAiry c t - z| ≤ r}

lemma measurableSet_shrinkI (T h : ℝ) : MeasurableSet (shrinkI T h) := by
  have hm : MeasurableSet {t : ℝ | |t - T| ≤ h} := measurableSet_le (by fun_prop) measurable_const
  exact measurableSet_Ioi.inter hm

lemma measurableSet_shrinkW (c z r : ℝ) : MeasurableSet (shrinkW c z r) :=
  measurableSet_Ioi.inter ((continuous_uAiry c).measurable measurableSet_Ioo)

lemma measurableSet_shrinkWc (c z r : ℝ) : MeasurableSet (shrinkWc c z r) := by
  have hm : MeasurableSet {t : ℝ | |uAiry c t - z| ≤ r} :=
    measurableSet_le ((continuous_abs.comp ((continuous_uAiry c).sub continuous_const)).measurable)
      measurable_const
  exact measurableSet_Ioi.inter hm

lemma shrinkW_subset_shrinkWc (c z r : ℝ) : shrinkW c z r ⊆ shrinkWc c z r := fun t ht =>
  ⟨ht.1, by
    rw [abs_le]
    have := ht.2
    constructor <;> linarith [this.1, this.2]⟩

/-- Set-integral splitting `∫_W = ∫_I + ∫_{W \ I}` for a measurable `I ⊆ W`. -/
lemma setIntegral_split_of_subset {ν : Measure ℝ} {f : ℝ → ℝ} {I W : Set ℝ} (hI : MeasurableSet I)
    (hW : MeasurableSet W) (hsub : I ⊆ W) (hf : IntegrableOn f W ν) :
    ∫ t in W, f t ∂ν = (∫ t in I, f t ∂ν) + ∫ t in W \ I, f t ∂ν := by
  have h1 : I ∪ (W \ I) = W := Set.union_sdiff_cancel hsub
  calc ∫ t in W, f t ∂ν = ∫ t in I ∪ (W \ I), f t ∂ν := by rw [h1]
    _ = (∫ t in I, f t ∂ν) + ∫ t in W \ I, f t ∂ν :=
      setIntegral_union disjoint_sdiff_right (hW.diff hI) (hf.mono_set hsub)
        (hf.mono_set sdiff_subset)

/-- The spectral weight is integrable on the isolating window once the spectral measure is locally finite. -/
lemma spectralWeight_integrableOn_shrinkW (C : CommonSource) {c : ℝ} (hc : 0 < c)
    (hcs : 12 * C.a₀ ≤ c) (ν : Measure ℝ)
    [IsLocallyFiniteMeasure (spectralMeasureSrc C.src c ν)] {z r : ℝ} (hr : 0 < r) :
    IntegrableOn (spectralWeightSrc C.src c) (shrinkW c z r) ν := by
  have hT : Integrable (tentOut z r r) (spectralMeasureSrc C.src c ν) :=
    (continuous_tentOut z r r).integrable_of_hasCompactSupport
      (tentOut_hasCompactSupport hr (R := r + r) le_rfl)
  rw [integrable_spectralMeasureSrc_iff C hc hcs ν (continuous_tentOut z r r)] at hT
  have hT2 : IntegrableOn (fun t => spectralWeightSrc C.src c t * tentOut z r r (uAiry c t))
      (shrinkW c z r) ν := hT.mono_set fun t ht => ht.1
  unfold IntegrableOn at hT2 ⊢
  refine Integrable.mono' hT2 (measurable_spectralWeightSrc C.src c).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_shrinkW c z r)] with t ht
  have hpos := spectralWeightSrc_pos hc hcs ht.1
  have hu : |uAiry c t - z| ≤ r := by
    rw [abs_le]
    have := ht.2
    constructor <;> linarith [this.1, this.2]
  rw [tentOut_eq_one_of_abs_le hr hu, mul_one, Real.norm_eq_abs, abs_of_pos hpos]

/-- **Containment of the physical shrinking window.** Eventually `{|t - T_n| ≤ h_n} ⊆ W_n`, the Airy window of
radius `r` around `z`, when `u_c(T_n) → z` and `h_n → 0`. -/
lemma shrinkI_subset_eventually {c T h : ℕ → ℝ} {z r : ℝ} (hc : Tendsto c atTop atTop) (hr : 0 < r)
    (hT : Tendsto (fun n => uAiry (c n) (T n)) atTop (𝓝 z)) (hTpos : ∀ᶠ n in atTop, 0 < T n)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_o : Tendsto h atTop (𝓝 0)) :
    ∀ᶠ n in atTop, shrinkI (T n) (h n) ⊆ shrinkW (c n) z r := by
  have hL := eventually_xi_half_le hc hT
  have hξ := xiStar_pos
  have hLpos : 0 < 6 * betaTip / xiStar := by have := betaTip_pos; positivity
  have hsmall : ∀ᶠ n in atTop, 6 * betaTip / xiStar * h n < r / 2 := by
    have h0 : Tendsto (fun n => 6 * betaTip / xiStar * h n) atTop (𝓝 0) := by
      simpa using hh_o.const_mul (6 * betaTip / xiStar)
    exact h0.eventually (gt_mem_nhds (by linarith))
  have hTclose : ∀ᶠ n in atTop, |uAiry (c n) (T n) - z| < r / 2 := by
    have := hT.eventually (Metric.ball_mem_nhds z (half_pos hr))
    filter_upwards [this] with n hn
    rw [Real.dist_eq] at hn
    exact hn
  have hcpos : ∀ᶠ n in atTop, 1 ≤ c n := hc.eventually_ge_atTop 1
  filter_upwards [hL, hsmall, hTclose, hcpos, hTpos, hh_pos] with n hx hsm hTc hc1 hTp hhp
  intro t ht
  refine ⟨ht.1, ?_⟩
  have hLip := uAiry_lipschitz_of_xi hc1 (le_of_lt ht.1) hTp.le hx
  have hdist : |t - T n| ≤ h n := ht.2
  have h1 : 6 * betaTip / xiStar * |t - T n| ≤ 6 * betaTip / xiStar * h n :=
    mul_le_mul_of_nonneg_left hdist hLpos.le
  have htri : |uAiry (c n) t - z| ≤ |uAiry (c n) t - uAiry (c n) (T n)| +
      |uAiry (c n) (T n) - z| := abs_sub_le _ _ _
  have hfin : |uAiry (c n) t - z| < r := by linarith
  rw [abs_sub_lt_iff] at hfin
  exact ⟨by linarith [hfin.1], by linarith [hfin.2]⟩

/-- **Inner shrinking mass, the limit.** For a window around a node with window limit `ω`, the spectral weight
integrated over the physical shrinking window `{|t - T_n| ≤ h_n}` tends to `ω`, given the Markov tail
`∫_{Wc} G w → 0` and `G ≥ 1` a.e. on the difference `W \ I`. -/
theorem inner_integral_tendsto (C : CommonSource) {c T h : ℕ → ℝ} {z r ω : ℝ}
    (hc : Tendsto c atTop atTop) (hr : 0 < r)
    (hT : Tendsto (fun n => uAiry (c n) (T n)) atTop (𝓝 z)) (hTpos : ∀ᶠ n in atTop, 0 < T n)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_o : Tendsto h atTop (𝓝 0))
    (ν : ℕ → Measure ℝ) (hloc : ∀ᶠ n in atTop, IsLocallyFiniteMeasure (spectralMeasureSrc C.src (c n) (ν n)))
    (hWin : Tendsto (fun n => (spectralMeasureSrc C.src (c n) (ν n) (Ioo (z - r) (z + r))).toReal)
      atTop (𝓝 ω))
    (G : ℕ → ℝ → ℝ) (hG_nn : ∀ᶠ n in atTop, ∀ t, 0 ≤ G n t)
    (hG_ge : ∀ᶠ n in atTop, ∀ᵐ t ∂(ν n), t ∈ shrinkW (c n) z r \ shrinkI (T n) (h n) → 1 ≤ G n t)
    (hGint : ∀ᶠ n in atTop,
      IntegrableOn (fun t => G n t * spectralWeightSrc C.src (c n) t) (shrinkWc (c n) z r) (ν n))
    (hmom : Tendsto (fun n => ∫ t in shrinkWc (c n) z r, G n t * spectralWeightSrc C.src (c n) t ∂(ν n))
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in shrinkI (T n) (h n), spectralWeightSrc C.src (c n) t ∂(ν n)) atTop (𝓝 ω) := by
  have hL := eventually_xi_half_le hc hT
  have hξ := xiStar_pos
  have hLpos : 0 < 6 * betaTip / xiStar := by have := betaTip_pos; positivity
  have hsmall : ∀ᶠ n in atTop, 6 * betaTip / xiStar * h n < r / 2 := by
    have h0 : Tendsto (fun n => 6 * betaTip / xiStar * h n) atTop (𝓝 0) := by
      simpa using hh_o.const_mul (6 * betaTip / xiStar)
    exact h0.eventually (gt_mem_nhds (by linarith))
  have hTclose : ∀ᶠ n in atTop, |uAiry (c n) (T n) - z| < r / 2 := by
    have := hT.eventually (Metric.ball_mem_nhds z (half_pos hr))
    filter_upwards [this] with n hn
    rw [Real.dist_eq] at hn
    exact hn
  have hcpos : ∀ᶠ n in atTop, 1 ≤ c n := hc.eventually_ge_atTop 1
  have hcs : ∀ᶠ n in atTop, 12 * C.a₀ ≤ c n ∧ 0 < c n := by
    filter_upwards [hc.eventually_ge_atTop (12 * C.a₀), hc.eventually_gt_atTop 0]
      with n h1 h2
    exact ⟨by linarith, h2⟩
  have hsub : ∀ᶠ n in atTop, shrinkI (T n) (h n) ⊆ shrinkW (c n) z r :=
    shrinkI_subset_eventually hc hr hT hTpos hh_pos hh_o
  have hW_int : ∀ᶠ n in atTop, IntegrableOn (spectralWeightSrc C.src (c n)) (shrinkW (c n) z r) (ν n) := by
    filter_upwards [hloc, hcs] with n hl hcn
    haveI := hl
    exact spectralWeight_integrableOn_shrinkW C hcn.2 hcn.1 (ν n) hr
  have hWval : Tendsto (fun n => ∫ t in shrinkW (c n) z r, spectralWeightSrc C.src (c n) t ∂(ν n))
      atTop (𝓝 ω) := by
    refine hWin.congr' ?_
    filter_upwards [hcs] with n hcn
    exact spectralMeasureSrc_toReal_eq_setIntegral C hcn.2 hcn.1 (ν n) measurableSet_Ioo
  have hdiff_nn : ∀ᶠ n in atTop, 0 ≤ ∫ t in shrinkW (c n) z r \ shrinkI (T n) (h n),
      spectralWeightSrc C.src (c n) t ∂(ν n) := by
    filter_upwards [hcs] with n hcn
    refine setIntegral_nonneg ((measurableSet_shrinkW _ _ _).diff (measurableSet_shrinkI _ _)) ?_
    intro t ht
    exact (spectralWeightSrc_pos hcn.2 hcn.1 ht.1.1).le
  have hdiff_le : ∀ᶠ n in atTop, ∫ t in shrinkW (c n) z r \ shrinkI (T n) (h n),
      spectralWeightSrc C.src (c n) t ∂(ν n) ≤ ∫ t in shrinkWc (c n) z r,
        G n t * spectralWeightSrc C.src (c n) t ∂(ν n) := by
    filter_upwards [hW_int, hcs, hG_ge, hGint, hG_nn] with n hwi hcn hge hgi hgn
    refine markov_tail (measurableSet_shrinkI _ _) (measurableSet_shrinkW _ _ _)
      (measurableSet_shrinkWc _ _ _) (shrinkW_subset_shrinkWc _ _ _) ?_ ?_
      (hwi.mono_set (sdiff_subset)) hgi hge
    · intro t ht
      exact (spectralWeightSrc_pos hcn.2 hcn.1 ht.1).le
    · intro t _
      exact hgn t
  have hdiff_tend : Tendsto (fun n => ∫ t in shrinkW (c n) z r \ shrinkI (T n) (h n),
      spectralWeightSrc C.src (c n) t ∂(ν n)) atTop (𝓝 0) :=
    squeeze_zero' hdiff_nn hdiff_le hmom
  have hI_eq : ∀ᶠ n in atTop, ∫ t in shrinkI (T n) (h n), spectralWeightSrc C.src (c n) t ∂(ν n) =
      (∫ t in shrinkW (c n) z r, spectralWeightSrc C.src (c n) t ∂(ν n)) -
        ∫ t in shrinkW (c n) z r \ shrinkI (T n) (h n), spectralWeightSrc C.src (c n) t ∂(ν n) := by
    filter_upwards [hsub, hW_int] with n hsn hwi
    have := setIntegral_split_of_subset (measurableSet_shrinkI _ _) (measurableSet_shrinkW _ _ _)
      hsn hwi
    linarith
  have hfinal := hWval.sub hdiff_tend
  rw [sub_zero] at hfinal
  exact hfinal.congr' (hI_eq.mono fun n hn => hn.symm)


/-- Ratio bound, integrated: `|ν(I) w(T) - ∫_I w| ≤ (3ε + 2 Q₀ h) ∫_I w` eventually, where
`I = {|t - T| ≤ h}`, `Q₀ = π/ξ_* + 1`, and `T` lies in the isolating window. -/
lemma shrink_ratio_bound (C : CommonSource) {c T h : ℕ → ℝ} {z r : ℝ} {ε : ℝ} (hε : 0 < ε)
    (hc : Tendsto c atTop atTop) (hr : 0 < r)
    (hT : Tendsto (fun n => uAiry (c n) (T n)) atTop (𝓝 z)) (hTpos : ∀ᶠ n in atTop, 0 < T n)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_o : Tendsto h atTop (𝓝 0))
    (ν : ℕ → Measure ℝ) (hsub : ∀ᶠ n in atTop, shrinkI (T n) (h n) ⊆ shrinkW (c n) z r)
    (hI_int : ∀ᶠ n in atTop, IntegrableOn (spectralWeightSrc C.src (c n)) (shrinkI (T n) (h n)) (ν n))
    (hI_fin : ∀ᶠ n in atTop, ν n (shrinkI (T n) (h n)) < ⊤)
    (hcpos : ∀ᶠ n in atTop, 0 < c n ∧ 12 * C.a₀ ≤ c n) :
    ∀ᶠ n in atTop,
      |(ν n (shrinkI (T n) (h n))).toReal * spectralWeightSrc C.src (c n) (T n) -
          ∫ t in shrinkI (T n) (h n), spectralWeightSrc C.src (c n) t ∂(ν n)| ≤
        (3 * ε + 2 * (Real.pi / xiStar + 1) * h n) *
          ∫ t in shrinkI (T n) (h n), spectralWeightSrc C.src (c n) t ∂(ν n) := by
  obtain ⟨c₀, _, H⟩ := sw_ratio_near_one C (M := |z| + r) (by positivity) hε
  have hQ0 : 0 < Real.pi / xiStar + 1 := by have := Real.pi_pos; have := xiStar_pos; positivity
  have hTclose : ∀ᶠ n in atTop, |uAiry (c n) (T n) - z| < r := by
    have := hT.eventually (Metric.ball_mem_nhds z hr)
    filter_upwards [this] with n hn
    rw [Real.dist_eq] at hn
    exact hn
  have hQh : ∀ᶠ n in atTop, (Real.pi / xiStar + 1) * h n ≤ 1 := by
    have h0 : Tendsto (fun n => (Real.pi / xiStar + 1) * h n) atTop (𝓝 0) := by
      simpa using hh_o.const_mul (Real.pi / xiStar + 1)
    exact h0.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hc.eventually_ge_atTop c₀, hTclose, hTpos, hh_pos, hsub, hI_int, hI_fin, hcpos,
    hQh] with n hcn hTc hTp hhp hsn hIi hIf hcp hQn
  have hpt : ∀ t ∈ shrinkI (T n) (h n),
      |spectralWeightSrc C.src (c n) (T n) - spectralWeightSrc C.src (c n) t| ≤
        (3 * ε + 2 * (Real.pi / xiStar + 1) * h n) * spectralWeightSrc C.src (c n) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hu_t : |uAiry (c n) t| ≤ |z| + r := by
      have h1 : |uAiry (c n) t - z| < r := by
        have := (hsn ht).2
        rw [abs_sub_lt_iff]
        constructor <;> linarith [this.1, this.2]
      have := abs_add_le (uAiry (c n) t - z) z
      rw [sub_add_cancel] at this
      linarith
    have hu_T : |uAiry (c n) (T n)| ≤ |z| + r := by
      have := abs_add_le (uAiry (c n) (T n) - z) z
      rw [sub_add_cancel] at this
      linarith [hTc]
    have hdist : |t - T n| ≤ h n := ht.2
    have hQt : (Real.pi / xiStar + 1) * |t - T n| ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hdist hQ0.le) hQn
    have hratio := H hcn ht0 hTp hu_t hu_T hQt
    have hswt : 0 < spectralWeightSrc C.src (c n) t := spectralWeightSrc_pos hcp.1 hcp.2 ht0
    have heq : spectralWeightSrc C.src (c n) (T n) - spectralWeightSrc C.src (c n) t =
        spectralWeightSrc C.src (c n) t *
          (spectralWeightSrc C.src (c n) (T n) / spectralWeightSrc C.src (c n) t - 1) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hswt]
    have h2 : |spectralWeightSrc C.src (c n) (T n) / spectralWeightSrc C.src (c n) t - 1| ≤
        3 * ε + 2 * (Real.pi / xiStar + 1) * h n :=
      hratio.trans (by
        have : 2 * (Real.pi / xiStar + 1) * |t - T n| ≤ 2 * (Real.pi / xiStar + 1) * h n :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
        linarith)
    rw [mul_comm (3 * ε + 2 * (Real.pi / xiStar + 1) * h n)]
    exact mul_le_mul_of_nonneg_left h2 hswt.le
  set I := shrinkI (T n) (h n) with hIdef
  have hB : (ν n I).toReal * spectralWeightSrc C.src (c n) (T n) =
      ∫ t in I, spectralWeightSrc C.src (c n) (T n) ∂(ν n) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
  have hdiff : (ν n I).toReal * spectralWeightSrc C.src (c n) (T n) -
      ∫ t in I, spectralWeightSrc C.src (c n) t ∂(ν n) =
      ∫ t in I, (spectralWeightSrc C.src (c n) (T n) - spectralWeightSrc C.src (c n) t) ∂(ν n) := by
    rw [hB, integral_sub (integrableOn_const hIf.ne) hIi]
  rw [hdiff]
  have hbound := norm_integral_le_of_norm_le (μ := (ν n).restrict I)
    (hIi.const_mul (3 * ε + 2 * (Real.pi / xiStar + 1) * h n))
    (by
      filter_upwards [ae_restrict_mem (measurableSet_shrinkI (T n) (h n))] with t ht
      rw [Real.norm_eq_abs]
      exact hpt t ht)
  rw [integral_const_mul] at hbound
  rw [Real.norm_eq_abs] at hbound
  exact hbound

/-- **Shrinking-window mass, core.** Under the window limit `μ_n(z - r, z + r) → ω` and the Markov tail
`∫_{Wc} G w → 0`, the mass of the physical shrinking window `{|t - T_n| ≤ h_n}`, normalised by the spectral weight at
the centre, tends to `ω`: `ν_n(I_n) / (2π V J)(T_n) → ω`. -/
theorem shrink_mass_tendsto (C : CommonSource) {c T h : ℕ → ℝ} {z r ω : ℝ}
    (hc : Tendsto c atTop atTop) (hr : 0 < r)
    (hT : Tendsto (fun n => uAiry (c n) (T n)) atTop (𝓝 z)) (hTpos : ∀ᶠ n in atTop, 0 < T n)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_o : Tendsto h atTop (𝓝 0))
    (ν : ℕ → Measure ℝ) (hloc : ∀ᶠ n in atTop, IsLocallyFiniteMeasure (spectralMeasureSrc C.src (c n) (ν n)))
    (hWin : Tendsto (fun n => (spectralMeasureSrc C.src (c n) (ν n) (Ioo (z - r) (z + r))).toReal)
      atTop (𝓝 ω))
    (G : ℕ → ℝ → ℝ) (hG_nn : ∀ᶠ n in atTop, ∀ t, 0 ≤ G n t)
    (hG_ge : ∀ᶠ n in atTop, ∀ᵐ t ∂(ν n), t ∈ shrinkW (c n) z r \ shrinkI (T n) (h n) → 1 ≤ G n t)
    (hGint : ∀ᶠ n in atTop,
      IntegrableOn (fun t => G n t * spectralWeightSrc C.src (c n) t) (shrinkWc (c n) z r) (ν n))
    (hmom : Tendsto (fun n => ∫ t in shrinkWc (c n) z r, G n t * spectralWeightSrc C.src (c n) t ∂(ν n))
      atTop (𝓝 0))
    (hI_fin : ∀ᶠ n in atTop, ν n (shrinkI (T n) (h n)) < ⊤) :
    Tendsto (fun n => (ν n (shrinkI (T n) (h n))).toReal * spectralWeightSrc C.src (c n) (T n))
      atTop (𝓝 ω) := by
  have hA := inner_integral_tendsto C hc hr hT hTpos hh_pos hh_o ν hloc hWin G hG_nn hG_ge hGint hmom
  have hsub := shrinkI_subset_eventually hc hr hT hTpos hh_pos hh_o
  have hcs : ∀ᶠ n in atTop, 0 < c n ∧ 12 * C.a₀ ≤ c n := by
    filter_upwards [hc.eventually_gt_atTop 0, hc.eventually_ge_atTop (12 * C.a₀)]
      with n h1 h2
    exact ⟨h1, by linarith⟩
  have hI_int : ∀ᶠ n in atTop,
      IntegrableOn (spectralWeightSrc C.src (c n)) (shrinkI (T n) (h n)) (ν n) := by
    filter_upwards [hloc, hcs, hsub] with n hl hcn hsn
    haveI := hl
    exact (spectralWeight_integrableOn_shrinkW C hcn.1 hcn.2 (ν n) hr).mono_set hsn
  have hA_nn : ∀ᶠ n in atTop, 0 ≤ ∫ t in shrinkI (T n) (h n), spectralWeightSrc C.src (c n) t ∂(ν n) := by
    filter_upwards [hcs] with n hcn
    refine setIntegral_nonneg (measurableSet_shrinkI _ _) ?_
    intro t ht
    exact (spectralWeightSrc_pos hcn.1 hcn.2 ht.1).le
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hK : 0 < |ω| + 2 := by positivity
  have hQ : 0 < Real.pi / xiStar + 1 := by have := Real.pi_pos; have := xiStar_pos; positivity
  set e : ℝ := η / (8 * (|ω| + 2)) with he_def
  have he : 0 < e := by positivity
  have hek : e * (|ω| + 2) = η / 8 := by
    rw [he_def]; field_simp
  have hR := shrink_ratio_bound C he hc hr hT hTpos hh_pos hh_o ν hsub hI_int hI_fin hcs
  have hA' := Metric.tendsto_nhds.1 hA (η / 4) (by positivity)
  have hA1 := Metric.tendsto_nhds.1 hA 1 one_pos
  have hh_small : ∀ᶠ n in atTop, h n < η / (8 * (Real.pi / xiStar + 1) * (|ω| + 2)) :=
    hh_o.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hR, hA', hA1, hh_small, hA_nn, hh_pos] with n hRn hAn hA1n hhn hAnn hhp
  rw [Real.dist_eq] at hAn hA1n ⊢
  set A := ∫ t in shrinkI (T n) (h n), spectralWeightSrc C.src (c n) t ∂(ν n) with hAdef
  set B := (ν n (shrinkI (T n) (h n))).toReal * spectralWeightSrc C.src (c n) (T n) with hBdef
  have hAle : A ≤ |ω| + 1 := by
    have := (abs_sub_lt_iff.mp hA1n).1
    linarith [le_abs_self ω]
  have hQh_nn : 0 ≤ (3 * e + 2 * (Real.pi / xiStar + 1) * h n) := by
    have := hh_pos
    positivity
  have hterm : (3 * e + 2 * (Real.pi / xiStar + 1) * h n) * A ≤
      (3 * e + 2 * (Real.pi / xiStar + 1) * h n) * (|ω| + 1) :=
    mul_le_mul_of_nonneg_left hAle hQh_nn
  have hsplit : (3 * e + 2 * (Real.pi / xiStar + 1) * h n) * (|ω| + 1) =
      3 * e * (|ω| + 1) + 2 * (Real.pi / xiStar + 1) * h n * (|ω| + 1) := by ring
  have hterm1 : 3 * e * (|ω| + 1) ≤ 3 * (η / 8) := by
    have : 3 * e * (|ω| + 1) ≤ 3 * e * (|ω| + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [this, hek]
  have hterm2 : 2 * (Real.pi / xiStar + 1) * h n * (|ω| + 1) ≤ η / 4 := by
    have h1 : 2 * (Real.pi / xiStar + 1) * h n * (|ω| + 1) ≤
        2 * (Real.pi / xiStar + 1) * h n * (|ω| + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : h n * (8 * (Real.pi / xiStar + 1) * (|ω| + 2)) < η := by
      have := (lt_div_iff₀ (by positivity)).mp hhn
      linarith
    have h3 : 2 * (Real.pi / xiStar + 1) * h n * (|ω| + 2) =
        h n * (8 * (Real.pi / xiStar + 1) * (|ω| + 2)) / 4 := by ring
    linarith
  have htri : |B - ω| ≤ |B - A| + |A - ω| := abs_sub_le _ _ _
  have hRB : |B - A| ≤ (3 * e + 2 * (Real.pi / xiStar + 1) * h n) * A := hRn
  have hfin : |B - ω| < η := by
    nlinarith [htri, hRB, hterm, hsplit, hterm1, hterm2, hAn]
  exact hfin


/-- Physical window to spectral weight: the normalised raw mass on `[T - h, T + h]` equals the spectral mass of
`{|t - T| ≤ h}` times the spectral weight at `T`, once the crossing measure is a.e. positive. -/
lemma shrink_final_icc (C : CommonSource) {c T h : ℕ → ℝ} {ω : ℝ} (ν : ℕ → Measure ℝ)
    (hpos : ∀ᶠ n in atTop, ∀ᵐ t ∂(ν n), 0 < t)
    (hmain : Tendsto (fun n => (ν n (shrinkI (T n) (h n))).toReal * spectralWeightSrc C.src (c n) (T n))
      atTop (𝓝 ω)) :
    Tendsto (fun n => (ν n (Icc (T n - h n) (T n + h n))).toReal /
      (2 * Real.pi * C.src.cardyV (c n / 12) (T n) * jAiry (c n) (T n))) atTop (𝓝 ω) := by
  refine hmain.congr' ?_
  filter_upwards [hpos] with n hn
  have hset : ν n (Icc (T n - h n) (T n + h n)) = ν n (shrinkI (T n) (h n)) := by
    apply measure_congr
    filter_upwards [hn] with t ht
    simp only [shrinkI, Set.mem_Icc, Set.mem_setOf_eq, Set.mem_Ioi, ht, true_and, abs_sub_le_iff]
    constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2]
  rw [hset]
  unfold spectralWeightSrc
  rw [mul_one_div]


end FormalResearch.ModularBootstrap.Mixtures
