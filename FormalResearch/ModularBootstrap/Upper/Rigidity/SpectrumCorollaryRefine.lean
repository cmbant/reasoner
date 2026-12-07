module

public import FormalResearch.ModularBootstrap.Upper.Rigidity.SpectrumCorollary

/-!
# Corollary `sr:cor`: open windows, the `O(r)` position rate and the single-level ratios `R_n`

Source: `CFT/modular_bootstrap/paper/spectral_rigidity.tex`, Corollary `sr:cor` (spectrum in `t`).
Complements `SpectrumCorollary` and `ClusterBarycentre`.  Input: vague convergence of
`μ_j = μ_{S_j}` to `μ_A` (the conclusion of Theorem `Σ`) for abstract `(c_j, ν_j)`, and the
crossing wrappers.

* `cluster_mass_tendsto_open`: the mass statement for the *open* window `|u(t) - a_n| < r`;
* `cluster_position_linear`: the position statement with the paper's rate:
  eventually `|(t - ξ̄ c_j)c_j^{-1/3} - c_*|a_n|| ≤ c_* r + ε` for every `ε > 0` (`O(r) + o(1)`);
* `cStar_mul_abs_airyNode`: `c_*|a_n| = (|a_n|/|a_1|) A_opt`;
* `single_level_ratio` (`R_n`): if the clusters `𝒞_m, 𝒞_{m+1}, 𝒞_{m+2}` (closed window of radius
  `r`, isolated) are single levels `τ_{k,j}` (that is, `ν_j` of the window minus `{τ_{k,j}}`
  vanishes), then `d_{m+1}/(ρ_C(τ_{m+1})(τ_{m+2} - τ_m)/2) → R_{m+2}`, with `ρ_C = 2π V` and
  `R_n = 1/(Ai'(a_n)² (|a_{n+1}| - |a_{n-1}|)/2)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Upper.Rigidity

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Duality

/-! ### Monotonicity and the open window -/

lemma clusterWeight_mono (prob : FixedWeightProblem) (c : ℝ) (ν : Measure ℝ) {B B' : Set ℝ}
    (h : B ⊆ B') : clusterWeight prob c ν B ≤ clusterWeight prob c ν B' :=
  lintegral_mono_set (inter_subset_inter_left _ (preimage_mono h))

lemma mem_Icc_iff_abs {a r u : ℝ} : u ∈ Icc (a - r) (a + r) ↔ |u - a| ≤ r := by
  rw [abs_le, mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- **Cluster mass for the open window** (`sr:cor`, masses): with `|u(t_j) - a_i| < r` in place of
`≤ r` the limit is the same, `c_*/Ai'(a_i)²`. -/
theorem cluster_mass_tendsto_open {prob : FixedWeightProblem} {c : ℕ → ℝ} {ν : ℕ → Measure ℝ}
    (hct : Tendsto c atTop atTop) (hcpos : ∀ j, 0 < c j)
    (hshift : ∀ j, prob.totalShift ≤ c j / 12)
    [∀ j, IsLocallyFiniteMeasure (spectralMeasure prob (c j) (ν j))]
    (hν : IsVagueLimit atTop (fun j => spectralMeasure prob (c j) (ν j)) airyMeasure)
    (i : ℕ) {r : ℝ} (hr : 0 < r) (hsep : ∀ k, k ≠ i → 2 * r ≤ |airyNode k - airyNode i|) :
    Tendsto (fun j => (clusterWeight prob (c j) (ν j)
        (Ioo (airyNode i - r) (airyNode i + r))).toReal / (c j) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 (cStar * airyNodeWeight i)) := by
  have hr2 : 0 < r / 2 := by positivity
  have hup := cluster_mass_tendsto hct hcpos hshift hν i hr hsep
  have hlo := cluster_mass_tendsto hct hcpos hshift hν i hr2 (fun k hk => by
    have := hsep k hk; linarith)
  have hL : 0 < cStar * airyNodeWeight i := mul_pos cStar_pos (airyNodeWeight_pos i)
  have hpos := hup.eventually (lt_mem_nhds hL)
  have hfin : ∀ j, 0 < (clusterWeight prob (c j) (ν j)
      (Icc (airyNode i - r) (airyNode i + r))).toReal / (c j) ^ ((1 : ℝ) / 3) →
        clusterWeight prob (c j) (ν j) (Icc (airyNode i - r) (airyNode i + r)) ≠ ∞ := by
    intro j hj hinf
    rw [hinf] at hj
    simp at hj
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [hpos] with j hj
    have hK : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (hcpos j) _
    have hf := hfin j hj
    refine div_le_div_of_nonneg_right (ENNReal.toReal_mono ?_ ?_) hK.le
    · exact ne_top_of_le_ne_top hf (clusterWeight_mono prob _ _
        (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩))
    · exact clusterWeight_mono prob _ _ (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  · filter_upwards [hpos] with j hj
    have hK : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (hcpos j) _
    have hf := hfin j hj
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hf
      (clusterWeight_mono prob _ _ Ioo_subset_Icc_self)) hK.le

/-! ### The linear position rate -/

/-- **Position of a cluster, `O(r) + o(1)`** (`sr:cor`): for every `ε > 0`, eventually every
`t ≥ 0` with `|u(t) - a_i| ≤ r` has `|(t - ξ̄ c_j) c_j^{-1/3} - c_*|a_i|| ≤ c_* r + ε`. -/
theorem cluster_position_linear {c : ℕ → ℝ} (hct : Tendsto c atTop atTop) (hcpos : ∀ j, 0 < c j)
    (i : ℕ) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t : ℝ, 0 ≤ t → |uAiry (c j) t - airyNode i| ≤ r →
      |(t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) - cStar * (|airyNode i|)| ≤ cStar * r + ε := by
  have hb : 0 < 3 * betaTip ^ 2 := by have := betaTip_pos; positivity
  have hQ : 0 < (|airyNode i| + r) ^ 2 / (3 * betaTip ^ 2) + 1 := by positivity
  filter_upwards [(tendsto_epsAiry hct).eventually (gt_mem_nhds (show (0 : ℝ) < ε /
    ((|airyNode i| + r) ^ 2 / (3 * betaTip ^ 2) + 1) by positivity))] with j hj t ht h
  have h1 := cluster_position (hcpos j) ht h
  have hneg : -airyNode i = |airyNode i| := by rw [abs_of_neg (airyNode_neg i)]
  rw [hneg] at h1
  refine h1.trans ?_
  have h2 : epsAiry (c j) * ((|airyNode i| + r) ^ 2 / (3 * betaTip ^ 2) + 1) < ε := by
    rwa [lt_div_iff₀ hQ] at hj
  have he := epsAiry_pos (hcpos j)
  have hQ0 : 0 ≤ (|airyNode i| + r) ^ 2 / (3 * betaTip ^ 2) := by positivity
  have e : epsAiry (c j) * (|airyNode i| + r) ^ 2 / (3 * betaTip ^ 2) =
      epsAiry (c j) * ((|airyNode i| + r) ^ 2 / (3 * betaTip ^ 2)) := by ring
  rw [e]
  nlinarith only [h2, he, hQ0]

/-- `c_* |a_n| = (|a_n|/|a_1|) A_opt` (`A_opt = c_* |a_1|`), the cluster position in the paper's form. -/
lemma cStar_mul_abs_airyNode (i : ℕ) :
    cStar * |airyNode i| = |airyNode i| / |airyNode 0| * Aopt := by
  have h0 : |airyNode 0| ≠ 0 := (abs_pos.2 (airyNode_neg 0).ne).ne'
  rw [show Aopt = cStar * |airyNode 0| from rfl]
  field_simp

/-! ### Single-level clusters -/

/-- A cluster that is supported at one point `τ` has weight `ν{τ}/(2π V(τ))`. -/
lemma clusterWeight_single (prob : FixedWeightProblem) (c : ℝ) (ν : Measure ℝ) {B : Set ℝ} {τ : ℝ}
    (hτ : 0 < τ) (hB : uAiry c τ ∈ B)
    (h0 : ν ((uAiry c ⁻¹' B ∩ Ioi 0) \ {τ}) = 0) :
    clusterWeight prob c ν B =
      ENNReal.ofReal (1 / (2 * π * prob.cardyV (c / 12) τ)) * ν {τ} := by
  unfold clusterWeight
  have hae : (uAiry c ⁻¹' B ∩ Ioi 0 : Set ℝ) =ᵐ[ν] ({τ} : Set ℝ) := by
    rw [ae_eq_set]
    refine ⟨h0, ?_⟩
    have : ({τ} : Set ℝ) \ (uAiry c ⁻¹' B ∩ Ioi 0) = ∅ := by
      ext x
      constructor
      · rintro ⟨rfl, hn⟩
        exact hn ⟨hB, hτ⟩
      · intro h
        exact h.elim
    rw [this, measure_empty]
  rw [setLIntegral_congr hae, lintegral_singleton]

/-- **Localisation of a single level**: if the closed window of radius `r` around `a_i` carries
`ν_j` only at the point `τ_j` (eventually in `j`), then for every `r' ≤ r`, eventually
`τ_j > 0` and `|u(τ_j) - a_i| ≤ r'`.  (The mass of the window tends to `1/Ai'(a_i)² > 0`.) -/
theorem single_level_localised {prob : FixedWeightProblem} {c : ℕ → ℝ} {ν : ℕ → Measure ℝ}
    (hct : Tendsto c atTop atTop) (hcpos : ∀ j, 0 < c j)
    (hshift : ∀ j, prob.totalShift ≤ c j / 12)
    [∀ j, IsLocallyFiniteMeasure (spectralMeasure prob (c j) (ν j))]
    (hν : IsVagueLimit atTop (fun j => spectralMeasure prob (c j) (ν j)) airyMeasure)
    (i : ℕ) {r : ℝ} (_hr : 0 < r) (hsep : ∀ k, k ≠ i → 2 * r ≤ |airyNode k - airyNode i|)
    (τ : ℕ → ℝ)
    (hsingle : ∀ᶠ j in atTop, ν j ((uAiry (c j) ⁻¹' Icc (airyNode i - r) (airyNode i + r) ∩ Ioi 0) \
      {τ j}) = 0)
    {r' : ℝ} (hr' : 0 < r') (hrr : r' ≤ r) :
    ∀ᶠ j in atTop, 0 < τ j ∧ |uAiry (c j) (τ j) - airyNode i| ≤ r' := by
  have hm := cluster_mass_tendsto hct hcpos hshift hν i hr' (fun k hk => by
    have := hsep k hk; linarith)
  have hL : 0 < cStar * airyNodeWeight i := mul_pos cStar_pos (airyNodeWeight_pos i)
  filter_upwards [hsingle, hm.eventually (lt_mem_nhds hL)] with j hj hpos
  by_contra hno
  have hnull : ν j (uAiry (c j) ⁻¹' Icc (airyNode i - r') (airyNode i + r') ∩ Ioi 0) = 0 := by
    refine measure_mono_null (fun t ht => ?_) hj
    obtain ⟨ht1, ht2⟩ := ht
    refine ⟨⟨?_, ht2⟩, ?_⟩
    · have := mem_Icc_iff_abs.1 ht1
      exact mem_Icc_iff_abs.2 (this.trans hrr)
    · intro hteq
      rw [mem_singleton_iff] at hteq
      subst hteq
      exact hno ⟨ht2, mem_Icc_iff_abs.1 ht1⟩
  have hz : clusterWeight prob (c j) (ν j) (Icc (airyNode i - r') (airyNode i + r')) = 0 := by
    unfold clusterWeight
    exact setLIntegral_measure_zero _ _ hnull
  rw [hz] at hpos
  simp at hpos

/-- The position `(τ_j - ξ̄ c_j) c_j^{-1/3}` of a single level tends to `c_*|a_i|`. -/
theorem single_level_position {prob : FixedWeightProblem} {c : ℕ → ℝ} {ν : ℕ → Measure ℝ}
    (hct : Tendsto c atTop atTop) (hcpos : ∀ j, 0 < c j)
    (hshift : ∀ j, prob.totalShift ≤ c j / 12)
    [∀ j, IsLocallyFiniteMeasure (spectralMeasure prob (c j) (ν j))]
    (hν : IsVagueLimit atTop (fun j => spectralMeasure prob (c j) (ν j)) airyMeasure)
    (i : ℕ) {r : ℝ} (hr : 0 < r) (hsep : ∀ k, k ≠ i → 2 * r ≤ |airyNode k - airyNode i|)
    (τ : ℕ → ℝ)
    (hsingle : ∀ᶠ j in atTop, ν j ((uAiry (c j) ⁻¹' Icc (airyNode i - r) (airyNode i + r) ∩ Ioi 0) \
      {τ j}) = 0) :
    Tendsto (fun j => (τ j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 (cStar * |airyNode i|)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r₀, hr₀, hpos⟩ := cluster_position_tendsto hct hcpos i (half_pos hε)
  set r'' := min r₀ r with hr''
  have hr''0 : 0 < r'' := lt_min hr₀ hr
  filter_upwards [single_level_localised hct hcpos hshift hν i hr hsep τ hsingle hr''0
    (min_le_right _ _), hpos r'' hr''0 (min_le_left _ _)] with j hj hj2
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hj2 (τ j) hj.1.le hj.2) (half_lt_self hε)

/-- **The single-level ratios `R_n`** (`sr:cor`): let `r > 0` isolate the nodes `a_m, a_{m+1}, a_{m+2}`
(Lean index `k` is the paper's `a_{k+1}`), and suppose the closed windows around these nodes carry
`ν_j` at the single points `τ_k(j)` (eventually in `j`; "every cluster is a single level").  Then
`d_{m+1}/(ρ_C(τ_{m+1})(τ_{m+2} - τ_m)/2) → 1/(Ai'(a_{m+1})² (a_m - a_{m+2})/2)`, where
`d_{m+1} = ν_j{τ_{m+1}}` and `ρ_C = 2π V`; the right-hand side is the paper's
`R_n = 1/(Ai'(a_n)² (|a_{n+1}| - |a_{n-1}|)/2)` with `n = m + 2`. -/
theorem single_level_ratio {prob : FixedWeightProblem} {c : ℕ → ℝ} {ν : ℕ → Measure ℝ}
    (hct : Tendsto c atTop atTop) (hcpos : ∀ j, 0 < c j)
    (hshift : ∀ j, prob.totalShift ≤ c j / 12)
    [∀ j, IsLocallyFiniteMeasure (spectralMeasure prob (c j) (ν j))]
    (hν : IsVagueLimit atTop (fun j => spectralMeasure prob (c j) (ν j)) airyMeasure)
    (m : ℕ) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i, m ≤ i → i ≤ m + 2 → ∀ k, k ≠ i → 2 * r ≤ |airyNode k - airyNode i|)
    (τ : ℕ → ℕ → ℝ)
    (hsingle : ∀ i, m ≤ i → i ≤ m + 2 → ∀ᶠ j in atTop,
      ν j ((uAiry (c j) ⁻¹' Icc (airyNode i - r) (airyNode i + r) ∩ Ioi 0) \ {τ i j}) = 0) :
    Tendsto (fun j => (ν j {τ (m + 1) j}).toReal /
        (2 * π * prob.cardyV (c j / 12) (τ (m + 1) j) * ((τ (m + 2) j - τ m j) / 2))) atTop
      (𝓝 (airyNodeWeight (m + 1) / ((airyNode m - airyNode (m + 2)) / 2))) := by
  have hpos : ∀ i, m ≤ i → i ≤ m + 2 → Tendsto (fun j => (τ i j - xiBar * c j) /
      (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 (cStar * |airyNode i|)) := fun i h1 h2 =>
    single_level_position hct hcpos hshift hν i hr (hsep i h1 h2) (τ i) (hsingle i h1 h2)
  have hloc := single_level_localised hct hcpos hshift hν (m + 1) hr (hsep _ (by omega) (by omega))
    (τ (m + 1)) (hsingle _ (by omega) (by omega)) hr le_rfl
  have hmass := cluster_mass_tendsto hct hcpos hshift hν (m + 1) hr (hsep _ (by omega) (by omega))
  have hB : Tendsto (fun j => ((τ (m + 2) j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) -
      (τ m j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3)) / 2) atTop
      (𝓝 ((cStar * |airyNode (m + 2)| - cStar * |airyNode m|) / 2)) :=
    ((hpos (m + 2) (by omega) le_rfl).sub (hpos m le_rfl (by omega))).div_const 2
  have hlim : (cStar * |airyNode (m + 2)| - cStar * |airyNode m|) / 2 =
      cStar * ((airyNode m - airyNode (m + 2)) / 2) := by
    rw [abs_of_neg (airyNode_neg _), abs_of_neg (airyNode_neg _)]; ring
  rw [hlim] at hB
  have hgap : 0 < (airyNode m - airyNode (m + 2)) / 2 := by
    have := airyNode_strictAnti (show m < m + 2 by omega)
    linarith
  have hq := hmass.div hB (mul_pos cStar_pos hgap).ne'
  have hq' : (cStar * airyNodeWeight (m + 1)) / (cStar * ((airyNode m - airyNode (m + 2)) / 2)) =
      airyNodeWeight (m + 1) / ((airyNode m - airyNode (m + 2)) / 2) := by
    rw [mul_div_mul_left _ _ cStar_pos.ne']
  rw [hq'] at hq
  refine hq.congr' ?_
  filter_upwards [hloc, hsingle (m + 1) (by omega) (by omega)] with j hj hs
  have hK : (c j) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (hcpos j) _).ne'
  have hV := prob.cardyV_pos (hshift j) hj.1
  have hcw := clusterWeight_single prob (c j) (ν j) hj.1
    (mem_Icc_iff_abs.2 hj.2) hs
  simp only [Pi.div_apply]
  rw [hcw, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have e1 : (τ (m + 2) j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) -
      (τ m j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) =
      (τ (m + 2) j - τ m j) / (c j) ^ ((1 : ℝ) / 3) := by ring
  rw [e1, show (τ (m + 2) j - τ m j) / (c j) ^ ((1 : ℝ) / 3) / 2 =
    ((τ (m + 2) j - τ m j) / 2) / (c j) ^ ((1 : ℝ) / 3) by ring,
    div_div_div_cancel_right₀ hK, one_div, inv_mul_eq_div, div_div]

/-! ### Crossing sequences -/

/-- Open-window cluster mass for a crossing sequence satisfying the conclusion of Theorem `Σ`. -/
theorem crossing_cluster_mass_open {prob : FixedWeightProblem} (S : CrossingSequence prob)
    (hσ : SigmaConclusion S.μS) (i : ℕ) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ k, k ≠ i → 2 * r ≤ |airyNode k - airyNode i|) :
    Tendsto (fun j => (clusterWeight prob (S.c j) (S.meas j).ν
        (Ioo (airyNode i - r) (airyNode i + r))).toReal / (S.c j) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 (cStar * airyNodeWeight i)) := by
  have : ∀ j, IsLocallyFiniteMeasure (spectralMeasure prob (S.c j) (S.meas j).ν) :=
    S.isLocallyFinite
  exact cluster_mass_tendsto_open S.tendsto_c S.c_pos S.shift_le hσ.2.2.2.1 i hr hsep

/-- **`sr:cor`, single-level ratios `R_n`, for a crossing sequence** (see `single_level_ratio`). -/
theorem crossing_single_level_ratio {prob : FixedWeightProblem} (S : CrossingSequence prob)
    (hσ : SigmaConclusion S.μS) (m : ℕ) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i, m ≤ i → i ≤ m + 2 → ∀ k, k ≠ i → 2 * r ≤ |airyNode k - airyNode i|)
    (τ : ℕ → ℕ → ℝ)
    (hsingle : ∀ i, m ≤ i → i ≤ m + 2 → ∀ᶠ j in atTop,
      (S.meas j).ν ((uAiry (S.c j) ⁻¹' Icc (airyNode i - r) (airyNode i + r) ∩ Ioi 0) \
        {τ i j}) = 0) :
    Tendsto (fun j => ((S.meas j).ν {τ (m + 1) j}).toReal /
        (2 * π * prob.cardyV (S.c j / 12) (τ (m + 1) j) * ((τ (m + 2) j - τ m j) / 2))) atTop
      (𝓝 (airyNodeWeight (m + 1) / ((airyNode m - airyNode (m + 2)) / 2))) := by
  have : ∀ j, IsLocallyFiniteMeasure (spectralMeasure prob (S.c j) (S.meas j).ν) :=
    S.isLocallyFinite
  exact single_level_ratio S.tendsto_c S.c_pos S.shift_le hσ.2.2.2.1 m hr hsep τ hsingle

/-- info: 'FormalResearch.ModularBootstrap.Upper.Rigidity.cluster_mass_tendsto_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cluster_mass_tendsto_open

/-- info: 'FormalResearch.ModularBootstrap.Upper.Rigidity.cluster_position_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cluster_position_linear

/-- info: 'FormalResearch.ModularBootstrap.Upper.Rigidity.single_level_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_level_ratio

/-- info: 'FormalResearch.ModularBootstrap.Upper.Rigidity.crossing_cluster_mass_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossing_cluster_mass_open

/-- info: 'FormalResearch.ModularBootstrap.Upper.Rigidity.crossing_single_level_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossing_single_level_ratio

end FormalResearch.ModularBootstrap.Upper.Rigidity
