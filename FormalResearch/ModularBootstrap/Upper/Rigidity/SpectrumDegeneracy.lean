module

public import FormalResearch.ModularBootstrap.Upper.Rigidity.SpectrumCorollaryRefine
public import FormalResearch.ModularBootstrap.WeightAxioms.ComplexAsymptotics

/-!
# Corollary `sr:cor`: the degeneracy asymptotics `(sr:eD1)`

Source: `CFT/modular_bootstrap/paper/spectral_rigidity.tex`, Corollary `sr:cor`, display `sr:eD1`.

For `c' = c_j` (`c' = c - 1` in the paper), `μ_j = μ_{S_j} → μ_A` vaguely and the raw degeneracy
`D_i(r) = ν_j({t > 0 : |u(t) - a_i| ≤ r})` of the cluster at `a_i` (`i = 0` is the paper's first cluster):

* `rho_bounds` (Lemma 4(f), `n1:L4`, via `cardyV_lobe_ratio_bounds`): on `|u(t)| ≤ M`,
  `2π V(c/12, t) = Θ(c^{-1/2} e^{c L(b)})`, `b = √(3t/c)`, `L(b) = 2π b/3`;
* `exponent_identity`: `c L(b) = (2/3) arsinh(1) c - (2π/(3β)) u(t) c^{1/3}` (exact);
* `degeneracy_sandwich`: `ρ_min W ≤ D ≤ ρ_max W`, `W` the Cardy-normalised weight (`clusterWeight`);
* `log_degeneracy_asymp` (`sr:eD1`): `|log D_i(r) - ((2/3) arsinh(1) c + (2π|a_i|/(3β)) c^{1/3})|
  ≤ K (r c^{1/3} + log c)` with `K` depending only on the problem and `i`; `log_degeneracy_first_o`:
  a shrinking window gives the remainder `o(c^{1/3})`; `crossing_log_degeneracy`: crossing sequences.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Upper.Rigidity

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Duality

lemma tendsto_epsAiry_real : Tendsto epsAiry atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (by norm_num)

/-- **Cardy density on the window** (`n1:L4`(f), as used for `sr:eD1`): for `M > 0` there are
`m₁, m₂ > 0` such that for `c` large and every `t > 0` with `|u(t)| ≤ M`,
`m₁ ≤ 2π V(c/12, t) √c e^{-c L(b)} ≤ m₂`, `b = √(3t/c)`, `L(b) = 2π b/3`. -/
theorem rho_bounds (prob : FixedWeightProblem) {M : ℝ} (hM : 0 < M) :
    ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ 0 < m₂ ∧ ∀ᶠ c in atTop, ∀ t : ℝ, 0 < t → |uAiry c t| ≤ M →
      m₁ ≤ 2 * π * prob.cardyV (c / 12) t * √c * Real.exp (-(c * (2 * π * √(3 * t / c) / 3))) ∧
      2 * π * prob.cardyV (c / 12) t * √c * Real.exp (-(c * (2 * π * √(3 * t / c) / 3))) ≤ m₂ := by
  have hξ := xiStar_pos
  have hβ := betaTip_pos
  obtain ⟨c₁, c₂, c₀, hc₁, hc₂, hc₀, hlobe⟩ :=
    WeightAxioms.cardyV_lobe_ratio_bounds prob (x₀ := xiStar / 2) (by positivity)
  set k := prob.w - 1 with hk
  let G : ℝ → ℝ := fun x => x ^ k / √x
  have hGc : ContinuousOn G (Icc (xiStar / 2) (3 * xiStar / 2)) := by
    refine ContinuousOn.div (continuousOn_id.pow k) Real.continuous_sqrt.continuousOn
      (fun x hx => ?_)
    exact (Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) hx.1)).ne'
  have hne : (Icc (xiStar / 2) (3 * xiStar / 2)).Nonempty :=
    ⟨xiStar, by constructor <;> linarith⟩
  obtain ⟨x₁, hx₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne hGc
  obtain ⟨x₂, hx₂, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hGc
  have hGpos : ∀ x ∈ Icc (xiStar / 2) (3 * xiStar / 2), 0 < G x := fun x hx => by
    have : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    positivity
  have h3 : 0 < √(3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  refine ⟨2 * π * √3 * G x₁ / c₂, 2 * π * √3 * G x₂ / c₁, ?_, ?_, ?_⟩
  · have := hGpos x₁ hx₁; positivity
  · have := hGpos x₂ hx₂; positivity
  filter_upwards [eventually_ge_atTop c₀, tendsto_epsAiry_real.eventually
    (gt_mem_nhds (show 0 < betaTip * xiStar / (2 * M) by positivity))] with c hc hε t ht hu
  have hc1 : 1 ≤ c := (le_max_left _ _).trans (hc₀.trans hc)
  have hcpos : 0 < c := by linarith
  set b := √(3 * t / c) with hbdef
  have hbpos : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hbe : b = xiStar - uAiry c t * slopeAiry c := (xi_sub_uAiry_mul_slope hcpos t).symm
  have hslope : |uAiry c t * slopeAiry c| < xiStar / 2 := by
    have he := epsAiry_pos hcpos
    rw [lt_div_iff₀ (by positivity)] at hε
    unfold slopeAiry
    rw [abs_mul, abs_of_pos (div_pos he hβ)]
    calc |uAiry c t| * (epsAiry c / betaTip) ≤ M * (epsAiry c / betaTip) :=
          mul_le_mul_of_nonneg_right hu (by positivity)
      _ = (M * epsAiry c) / betaTip := by ring
      _ < xiStar / 2 := by
          rw [div_lt_iff₀ hβ]; nlinarith only [hε]
  have hbI : b ∈ Icc (xiStar / 2) (3 * xiStar / 2) := by
    have := abs_lt.1 hslope
    constructor <;> linarith [this.1, this.2]
  have ht' : c * b ^ 2 / 3 = t := by
    rw [hbdef, Real.sq_sqrt (by positivity)]; field_simp
  have hS : prob.totalShift ≤ c / 12 := by
    have h1 := prob.totalShift_nonneg
    have h2 : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans (hc₀.trans hc)
    linarith
  have hV : 0 < prob.cardyV (c / 12) t := prob.cardyV_pos hS ht
  obtain ⟨hl, hu'⟩ := hlobe (c' := c) (x := b) hc hbI.1
  simp only [ht'] at hl hu'
  set s : ℝ := t ^ (-(1 / 2 : ℝ)) with hs
  set E : ℝ := Real.exp (c * (2 * π * b / 3)) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hspos : 0 < s := Real.rpow_pos_of_pos ht _
  have hsc : √c * s = √3 / b := by
    have h1 : √t = √c * (b / √3) := by
      have : t = c * (b / √3) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; rw [← ht']; ring
      rw [this, Real.sqrt_mul hcpos.le, Real.sqrt_sq (by positivity)]
    rw [hs, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, h1]
    field_simp
  set ratio := b ^ k * s * E / prob.cardyV (c / 12) t with hratio
  have hY : 2 * π * prob.cardyV (c / 12) t * √c * Real.exp (-(c * (2 * π * b / 3))) =
      2 * π * √3 * (b ^ k / b) / ratio := by
    have hsc' : √c = √3 / (b * s) := by
      rw [eq_div_iff (by positivity)]
      have h := hsc
      rw [eq_div_iff hbpos.ne'] at h
      linarith [h]
    rw [hratio, Real.exp_neg, ← hE, hsc']
    field_simp
  have hb12 : b ^ (-(1 / 2 : ℝ)) = 1 / √b := by
    rw [Real.rpow_neg hbpos.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hb12] at hl hu'
  have hsb : 0 < √b := Real.sqrt_pos.2 hbpos
  have hbb : √b * √b = b := Real.mul_self_sqrt hbpos.le
  have hA : (b ^ k / b) * √b = G b := by
    show _ = b ^ k / √b
    field_simp
    nlinarith only [hbb]
  have hrpos : 0 < ratio := by positivity
  have hGb := hGpos b hbI
  have hmin' : G x₁ ≤ G b := hmin hbI
  have hmax' : G b ≤ G x₂ := hmax hbI
  rw [hY]
  have hAp : 0 < 2 * π * √3 * (b ^ k / b) := by positivity
  constructor
  · rw [le_div_iff₀ hrpos]
    calc 2 * π * √3 * G x₁ / c₂ * ratio ≤ 2 * π * √3 * G x₁ / c₂ * (c₂ * (1 / √b)) :=
          mul_le_mul_of_nonneg_left hu' (by have := hGpos x₁ hx₁; positivity)
      _ = 2 * π * √3 * G x₁ * (1 / √b) := by field_simp
      _ ≤ 2 * π * √3 * G b * (1 / √b) := by gcongr
      _ = 2 * π * √3 * (b ^ k / b) := by rw [← hA]; field_simp
  · rw [div_le_iff₀ hrpos]
    calc 2 * π * √3 * (b ^ k / b) = 2 * π * √3 * G b * (1 / √b) := by rw [← hA]; field_simp
      _ ≤ 2 * π * √3 * G x₂ * (1 / √b) := by gcongr
      _ = 2 * π * √3 * G x₂ / c₁ * (c₁ * (1 / √b)) := by field_simp
      _ ≤ 2 * π * √3 * G x₂ / c₁ * ratio :=
          mul_le_mul_of_nonneg_left hl (by have := hGpos x₂ hx₂; positivity)

/-- **The exponent on the window**: `c L(b) = (2/3) arsinh(1) c - (2π/(3β)) u(t) c^{1/3}`, where
`b = √(3t/c)` and `L(b) = 2π b/3`. -/
lemma exponent_identity {c : ℝ} (hc : 0 < c) (t : ℝ) :
    c * (2 * π * √(3 * t / c) / 3) =
      2 / 3 * Real.arsinh 1 * c - 2 * π / (3 * betaTip) * uAiry c t * c ^ ((1 : ℝ) / 3) := by
  rw [← xi_sub_uAiry_mul_slope hc t, ← c_mul_eps hc]
  have hξ : xiStar * π = Real.arsinh 1 := by
    unfold xiStar; field_simp
  have hb := betaTip_pos.ne'
  unfold slopeAiry
  rw [← hξ]
  field_simp

/-- Two-sided comparison of the raw window degeneracy with the Cardy-normalised weight. -/
lemma degeneracy_sandwich (prob : FixedWeightProblem) (c : ℝ) (ν : Measure ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) {ρmin ρmax : ℝ} (hmin : 0 < ρmin)
    (h : ∀ t : ℝ, 0 < t → uAiry c t ∈ B →
      ρmin ≤ 2 * π * prob.cardyV (c / 12) t ∧ 2 * π * prob.cardyV (c / 12) t ≤ ρmax) :
    ENNReal.ofReal ρmin * clusterWeight prob c ν B ≤ ν (uAiry c ⁻¹' B ∩ Ioi 0) ∧
      ν (uAiry c ⁻¹' B ∩ Ioi 0) ≤ ENNReal.ofReal ρmax * clusterWeight prob c ν B := by
  have hm : MeasurableSet (uAiry c ⁻¹' B ∩ Ioi 0) :=
    ((continuous_uAiry c).measurable hB).inter measurableSet_Ioi
  have hone : ν (uAiry c ⁻¹' B ∩ Ioi 0) = ∫⁻ t in uAiry c ⁻¹' B ∩ Ioi 0, 1 ∂ν := by
    rw [setLIntegral_one]
  unfold clusterWeight
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hone]
  constructor
  · refine setLIntegral_mono' hm fun t ht => ?_
    obtain ⟨h1, h2⟩ := h t ht.2 ht.1
    have hρ : 0 < 2 * π * prob.cardyV (c / 12) t := hmin.trans_le h1
    rw [← ENNReal.ofReal_mul hmin.le]
    refine ENNReal.ofReal_le_one.2 ?_
    rw [mul_one_div, div_le_one hρ]; exact h1
  · refine setLIntegral_mono' hm fun t ht => ?_
    obtain ⟨h1, h2⟩ := h t ht.2 ht.1
    have hρ : 0 < 2 * π * prob.cardyV (c / 12) t := hmin.trans_le h1
    rw [← ENNReal.ofReal_mul (hmin.le.trans (h1.trans h2))]
    refine ENNReal.one_le_ofReal.2 ?_
    rw [mul_one_div, one_le_div hρ]; exact h2

/-- The real-number bookkeeping of `sr:eD1`: from the sandwich and `W = c^{1/3} R`,
`|log D - Z| ≤ κ r c^{1/3} + (1/6) log c + K₀`. -/
lemma log_assemble {D W R c Z κ r m₁ m₂ R₁ R₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hR₁ : 0 < R₁)
    (hc : 1 ≤ c) (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hR : R₁ ≤ R ∧ R ≤ R₂)
    (hW : W = c ^ ((1 : ℝ) / 3) * R)
    (hlo : m₁ * Real.exp (Z - κ * r * c ^ ((1 : ℝ) / 3)) / √c * W ≤ D)
    (hhi : D ≤ m₂ * Real.exp (Z + κ * r * c ^ ((1 : ℝ) / 3)) / √c * W) :
    |Real.log D - Z| ≤ κ * r * c ^ ((1 : ℝ) / 3) + (1 / 6) * Real.log c +
      (|Real.log m₁| + |Real.log m₂| + |Real.log R₁| + |Real.log R₂|) := by
  have hc0 : 0 < c := by linarith
  have hK : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
  have hsq : 0 < √c := Real.sqrt_pos.2 hc0
  have hRp : 0 < R := hR₁.trans_le hR.1
  have hWp : 0 < W := by rw [hW]; positivity
  have hDp : 0 < D := lt_of_lt_of_le (by positivity) hlo
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc
  have hlsq : Real.log √c = Real.log c / 2 := Real.log_sqrt hc0.le
  have hlK : Real.log (c ^ ((1 : ℝ) / 3)) = Real.log c / 3 := by
    rw [Real.log_rpow hc0]; ring
  have hlW : Real.log W = Real.log c / 3 + Real.log R := by
    rw [hW, Real.log_mul hK.ne' hRp.ne', hlK]
  have hl1 : Real.log R₁ ≤ Real.log R := Real.log_le_log hR₁ hR.1
  have hl2 : Real.log R ≤ Real.log R₂ := Real.log_le_log hRp hR.2
  have hlow : Real.log (m₁ * Real.exp (Z - κ * r * c ^ ((1 : ℝ) / 3)) / √c * W) =
      Real.log m₁ + (Z - κ * r * c ^ ((1 : ℝ) / 3)) - Real.log c / 2 + Real.log W := by
    rw [Real.log_mul (by positivity) hWp.ne', Real.log_div (by positivity) hsq.ne',
      Real.log_mul hm₁.ne' (Real.exp_pos _).ne', Real.log_exp, hlsq]
  have hhigh : Real.log (m₂ * Real.exp (Z + κ * r * c ^ ((1 : ℝ) / 3)) / √c * W) =
      Real.log m₂ + (Z + κ * r * c ^ ((1 : ℝ) / 3)) - Real.log c / 2 + Real.log W := by
    rw [Real.log_mul (by positivity) hWp.ne', Real.log_div (by positivity) hsq.ne',
      Real.log_mul hm₂.ne' (Real.exp_pos _).ne', Real.log_exp, hlsq]
  have h1 := Real.log_le_log (by positivity) hlo
  have h2 := Real.log_le_log hDp hhi
  rw [hlow, hlW] at h1
  rw [hhigh, hlW] at h2
  have a1 := le_abs_self (Real.log m₁)
  have a1' := neg_abs_le (Real.log m₁)
  have a2 := le_abs_self (Real.log m₂)
  have a2' := neg_abs_le (Real.log m₂)
  have a3 := le_abs_self (Real.log R₂)
  have a4' := neg_abs_le (Real.log R₁)
  have hkr : 0 ≤ κ * r * c ^ ((1 : ℝ) / 3) := by positivity
  have b1 := abs_nonneg (Real.log m₁)
  have b2 := abs_nonneg (Real.log m₂)
  have b3 := abs_nonneg (Real.log R₁)
  have b4 := abs_nonneg (Real.log R₂)
  rw [abs_le]
  constructor <;> nlinarith only [h1, h2, hl1, hl2, a1, a1', a2, a2', a3, a4', hlogc, hkr, b1, b2, b3, b4]

/-- **The degeneracy of a cluster (`sr:cor`, display `sr:eD1`)**: for every `i` there is `K ≥ 0`
(depending only on the weight problem and `i`) such that for every sequence `(c_j, ν_j)` with
`μ_j = μ_{S_j} → μ_A` vaguely, every `r ∈ (0, 1]` isolating `a_i`, and `j` large, the raw degeneracy
`D_i(r) = ν_j({t > 0 : |u(t) - a_i| ≤ r})` is finite, positive and satisfies
`|log D_i(r) - (2/3 arsinh(1) c_j + (2π|a_i|/(3β)) c_j^{1/3})| ≤ K (r c_j^{1/3} + log c_j)`.
For `i = 0` (`a_1`) this is `sr:eD1`. -/
theorem log_degeneracy_asymp (prob : FixedWeightProblem) (i : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : ℕ → ℝ) (ν : ℕ → Measure ℝ),
      Tendsto c atTop atTop → (∀ j, 0 < c j) → (∀ j, prob.totalShift ≤ c j / 12) →
      (∀ j, IsLocallyFiniteMeasure (spectralMeasure prob (c j) (ν j))) →
      IsVagueLimit atTop (fun j => spectralMeasure prob (c j) (ν j)) airyMeasure →
      ∀ r : ℝ, 0 < r → r ≤ 1 → (∀ k, k ≠ i → 2 * r ≤ |airyNode k - airyNode i|) →
      ∀ᶠ j in atTop,
        ν j (uAiry (c j) ⁻¹' Icc (airyNode i - r) (airyNode i + r) ∩ Ioi 0) ≠ ∞ ∧
        0 < (ν j (uAiry (c j) ⁻¹' Icc (airyNode i - r) (airyNode i + r) ∩ Ioi 0)).toReal ∧
        |Real.log (ν j (uAiry (c j) ⁻¹' Icc (airyNode i - r) (airyNode i + r) ∩ Ioi 0)).toReal -
            (2 / 3 * Real.arsinh 1 * c j +
              2 * π * |airyNode i| / (3 * betaTip) * (c j) ^ ((1 : ℝ) / 3))| ≤
          K * (r * (c j) ^ ((1 : ℝ) / 3) + Real.log (c j)) := by
  have hβ := betaTip_pos
  set a := airyNode i with ha
  have hM : 0 < |a| + 1 := by positivity
  obtain ⟨m₁, m₂, hm₁, hm₂, hρ⟩ := rho_bounds prob hM
  set L0 := cStar * airyNodeWeight i with hL0
  have hL0p : 0 < L0 := mul_pos cStar_pos (airyNodeWeight_pos i)
  set κ : ℝ := 2 * π / (3 * betaTip) with hκ
  have hκ0 : 0 < κ := by positivity
  set K0 := |Real.log m₁| + |Real.log m₂| + |Real.log (L0 / 2)| + |Real.log (2 * L0)| with hK0
  have hK00 : 0 ≤ K0 := by positivity
  refine ⟨max κ (1 / 6 + K0), le_max_of_le_left hκ0.le, ?_⟩
  intro c ν hct hcpos hshift hloc hν r hr hr1 hsep
  have := hloc
  have hmass := cluster_mass_tendsto hct hcpos hshift hν i hr hsep
  filter_upwards [hct.eventually hρ, hct.eventually_ge_atTop (Real.exp 1),
    hmass.eventually (Ioo_mem_nhds (show L0 / 2 < L0 by linarith)
      (show L0 < 2 * L0 by linarith))] with j hρj hlogj hRj
  set cj := c j with hcj
  have hc0 : 0 < cj := hcpos j
  have hK3 : 0 < cj ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
  have hlog1 : 1 ≤ Real.log cj := by
    have := (Real.le_log_iff_exp_le hc0).2 hlogj
    exact this
  have hc1 : 1 ≤ cj := by
    have := hlogj
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    linarith
  set W := (clusterWeight prob cj (ν j) (Icc (a - r) (a + r))).toReal with hWdef
  set R := W / cj ^ ((1 : ℝ) / 3) with hRdef
  have hRp : 0 < R := (show 0 < L0 / 2 by linarith).trans hRj.1
  have hWp : 0 < W := by
    have : R * cj ^ ((1 : ℝ) / 3) = W := by rw [hRdef]; field_simp
    rw [← this]; positivity
  have hWfin : clusterWeight prob cj (ν j) (Icc (a - r) (a + r)) ≠ ∞ := by
    intro h
    rw [h] at hWdef
    simp at hWdef
    linarith
  set Z : ℝ := 2 / 3 * Real.arsinh 1 * cj + 2 * π * |a| / (3 * betaTip) * cj ^ ((1 : ℝ) / 3) with hZ
  set ρlo : ℝ := m₁ * Real.exp (Z - κ * r * cj ^ ((1 : ℝ) / 3)) / √cj with hρlo
  set ρhi : ℝ := m₂ * Real.exp (Z + κ * r * cj ^ ((1 : ℝ) / 3)) / √cj with hρhi
  have hsq : 0 < √cj := Real.sqrt_pos.2 hc0
  have hρlo0 : 0 < ρlo := by positivity
  have hneg : |a| = -a := abs_of_neg (airyNode_neg i)
  have hwin : ∀ t : ℝ, 0 < t → uAiry cj t ∈ Icc (a - r) (a + r) →
      ρlo ≤ 2 * π * prob.cardyV (cj / 12) t ∧ 2 * π * prob.cardyV (cj / 12) t ≤ ρhi := by
    intro t ht hu
    have hu' := mem_Icc_iff_abs.1 hu
    have huM : |uAiry cj t| ≤ |a| + 1 := by
      have := abs_sub_abs_le_abs_sub (uAiry cj t) a
      linarith
    obtain ⟨h1, h2⟩ := hρj t ht huM
    have hz := exponent_identity hc0 t
    rw [← hκ] at hz
    set z := cj * (2 * π * √(3 * t / cj) / 3) with hzdef
    have hZe : Z = 2 / 3 * Real.arsinh 1 * cj - κ * a * cj ^ ((1 : ℝ) / 3) := by
      rw [hZ, hneg, hκ]; ring
    have key : z - Z = -(κ * cj ^ ((1 : ℝ) / 3)) * (uAiry cj t - a) := by
      rw [hz, hZe]; ring
    have hP : 0 ≤ κ * cj ^ ((1 : ℝ) / 3) := by positivity
    have hab := abs_le.1 hu'
    have e1 := mul_le_mul_of_nonneg_left hab.2 hP
    have e2 := mul_le_mul_of_nonneg_left hab.1 hP
    have hZz1 : Z - κ * r * cj ^ ((1 : ℝ) / 3) ≤ z := by nlinarith only [key, e1]
    have hZz2 : z ≤ Z + κ * r * cj ^ ((1 : ℝ) / 3) := by nlinarith only [key, e2]
    constructor
    · have hge : m₁ * Real.exp z ≤ 2 * π * prob.cardyV (cj / 12) t * √cj := by
        calc m₁ * Real.exp z ≤ (2 * π * prob.cardyV (cj / 12) t * √cj * Real.exp (-z)) *
              Real.exp z := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = _ := by rw [mul_assoc, ← Real.exp_add]; simp
      rw [hρlo, div_le_iff₀ hsq]
      calc m₁ * Real.exp (Z - κ * r * cj ^ ((1 : ℝ) / 3)) ≤ m₁ * Real.exp z :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hZz1) hm₁.le
        _ ≤ _ := hge
    · have hle : 2 * π * prob.cardyV (cj / 12) t * √cj ≤ m₂ * Real.exp z := by
        calc 2 * π * prob.cardyV (cj / 12) t * √cj =
              (2 * π * prob.cardyV (cj / 12) t * √cj * Real.exp (-z)) * Real.exp z := by
                rw [mul_assoc _ (Real.exp (-z)), ← Real.exp_add]; simp
          _ ≤ m₂ * Real.exp z := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      rw [hρhi, le_div_iff₀ hsq]
      calc 2 * π * prob.cardyV (cj / 12) t * √cj ≤ m₂ * Real.exp z := hle
        _ ≤ m₂ * Real.exp (Z + κ * r * cj ^ ((1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hZz2) hm₂.le
  obtain ⟨hs1, hs2⟩ := degeneracy_sandwich prob cj (ν j) measurableSet_Icc hρlo0 hwin
  have hDfin : ν j (uAiry cj ⁻¹' Icc (a - r) (a + r) ∩ Ioi 0) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWfin) hs2
  have hlo : ρlo * W ≤ (ν j (uAiry cj ⁻¹' Icc (a - r) (a + r) ∩ Ioi 0)).toReal := by
    have := ENNReal.toReal_mono hDfin hs1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρlo0.le] at this
  have hhi : (ν j (uAiry cj ⁻¹' Icc (a - r) (a + r) ∩ Ioi 0)).toReal ≤ ρhi * W := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWfin) hs2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine ⟨hDfin, lt_of_lt_of_le (by positivity) hlo, ?_⟩
  have hW : W = cj ^ ((1 : ℝ) / 3) * R := by rw [hRdef]; field_simp
  have hfin := log_assemble (D := (ν j (uAiry cj ⁻¹' Icc (a - r) (a + r) ∩ Ioi 0)).toReal)
    (W := W) (R := R) (c := cj) (Z := Z) (κ := κ) (r := r) (m₁ := m₁) (m₂ := m₂)
    (R₁ := L0 / 2) (R₂ := 2 * L0) hm₁ hm₂ (by linarith) hc1 hκ0.le hr.le
    ⟨hRj.1.le, hRj.2.le⟩ hW hlo hhi
  refine hfin.trans ?_
  have hkr : 0 ≤ r * cj ^ ((1 : ℝ) / 3) := by positivity
  have hκK : κ ≤ max κ (1 / 6 + K0) := le_max_left _ _
  have hK2 : 1 / 6 + K0 ≤ max κ (1 / 6 + K0) := le_max_right _ _
  have t1 := mul_le_mul_of_nonneg_right hκK hkr
  have t2 := mul_le_mul_of_nonneg_right hK2 (show 0 ≤ Real.log cj by linarith)
  have t3 := mul_le_mul_of_nonneg_left hlog1 hK00
  nlinarith only [t1, t2, t3]

/-- **`sr:eD1` for the first cluster with a shrinking window**: for every `ε > 0` there is `r > 0`
such that eventually the raw degeneracy `D_1(r)` of the first cluster satisfies
`|log D_1(r) - (2/3 arsinh(1) c_j + (2π|a_1|/(3β)) c_j^{1/3})| ≤ ε c_j^{1/3}`
(so a slowly shrinking window `r = r_j ↓ 0` gives the remainder `o(c_j^{1/3})`). -/
theorem log_degeneracy_first_o (prob : FixedWeightProblem) {c : ℕ → ℝ} {ν : ℕ → Measure ℝ}
    (hct : Tendsto c atTop atTop) (hcpos : ∀ j, 0 < c j)
    (hshift : ∀ j, prob.totalShift ≤ c j / 12)
    (hloc : ∀ j, IsLocallyFiniteMeasure (spectralMeasure prob (c j) (ν j)))
    (hν : IsVagueLimit atTop (fun j => spectralMeasure prob (c j) (ν j)) airyMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop,
      ν j (uAiry (c j) ⁻¹' Icc (airyNode 0 - r) (airyNode 0 + r) ∩ Ioi 0) ≠ ∞ ∧
      0 < (ν j (uAiry (c j) ⁻¹' Icc (airyNode 0 - r) (airyNode 0 + r) ∩ Ioi 0)).toReal ∧
      |Real.log (ν j (uAiry (c j) ⁻¹' Icc (airyNode 0 - r) (airyNode 0 + r) ∩ Ioi 0)).toReal -
          (2 / 3 * Real.arsinh 1 * c j +
            2 * π * |airyNode 0| / (3 * betaTip) * (c j) ^ ((1 : ℝ) / 3))| ≤
        ε * (c j) ^ ((1 : ℝ) / 3) := by
  obtain ⟨K, hK0, hK⟩ := log_degeneracy_asymp prob 0
  have hgap : 0 < airyNode 0 - airyNode 1 := by
    have := airyNode_strictAnti (show 0 < 1 by norm_num); linarith
  set δ : ℝ := ε / (2 * (K + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set r : ℝ := min (min 1 ((airyNode 0 - airyNode 1) / 2)) δ with hr
  have hr0 : 0 < r := lt_min (lt_min one_pos (by linarith)) hδ0
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrg : r ≤ (airyNode 0 - airyNode 1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hrδ : r ≤ δ := min_le_right _ _
  have hsep : ∀ k, k ≠ 0 → 2 * r ≤ |airyNode k - airyNode 0| := by
    intro k hk
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    have h1 : airyNode k ≤ airyNode 1 := airyNode_strictAnti.antitone hk1
    rw [abs_of_neg (by linarith)]
    linarith
  have hlit := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).bound hδ0
  refine ⟨r, hr0, ?_⟩
  filter_upwards [hK c ν hct hcpos hshift hloc hν r hr0 hr1 hsep, hct.eventually hlit,
    hct.eventually_gt_atTop 0] with j hj hlj hcj
  obtain ⟨h1, h2, h3⟩ := hj
  refine ⟨h1, h2, h3.trans ?_⟩
  have hK3 : 0 < c j ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hcj _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hcj.le _)] at hlj
  have hlog : Real.log (c j) ≤ δ * c j ^ ((1 : ℝ) / 3) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hlj)
  have e1 : K * (r * c j ^ ((1 : ℝ) / 3)) ≤ K * (δ * c j ^ ((1 : ℝ) / 3)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrδ hK3.le) hK0
  have e2 : K * Real.log (c j) ≤ K * (δ * c j ^ ((1 : ℝ) / 3)) :=
    mul_le_mul_of_nonneg_left hlog hK0
  have e3 : K * δ ≤ ε / 2 := by
    rw [hδ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε, hK0]
  have e4 : 0 ≤ c j ^ ((1 : ℝ) / 3) := hK3.le
  nlinarith only [e1, e2, e3, e4]

/-- **`sr:eD1` for crossing sequences** (see `log_degeneracy_asymp`): for a `CrossingSequence`
satisfying the conclusion of Theorem `Σ`. -/
theorem crossing_log_degeneracy (prob : FixedWeightProblem) (i : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : CrossingSequence prob), SigmaConclusion S.μS →
      ∀ r : ℝ, 0 < r → r ≤ 1 → (∀ k, k ≠ i → 2 * r ≤ |airyNode k - airyNode i|) →
      ∀ᶠ j in atTop,
        (S.meas j).ν (uAiry (S.c j) ⁻¹' Icc (airyNode i - r) (airyNode i + r) ∩ Ioi 0) ≠ ∞ ∧
        0 < ((S.meas j).ν
          (uAiry (S.c j) ⁻¹' Icc (airyNode i - r) (airyNode i + r) ∩ Ioi 0)).toReal ∧
        |Real.log ((S.meas j).ν
            (uAiry (S.c j) ⁻¹' Icc (airyNode i - r) (airyNode i + r) ∩ Ioi 0)).toReal -
            (2 / 3 * Real.arsinh 1 * S.c j +
              2 * π * |airyNode i| / (3 * betaTip) * (S.c j) ^ ((1 : ℝ) / 3))| ≤
          K * (r * (S.c j) ^ ((1 : ℝ) / 3) + Real.log (S.c j)) := by
  obtain ⟨K, hK0, hK⟩ := log_degeneracy_asymp prob i
  exact ⟨K, hK0, fun S hσ r hr hr1 hsep =>
    hK S.c (fun j => (S.meas j).ν) S.tendsto_c S.c_pos S.shift_le S.isLocallyFinite hσ.2.2.2.1 r hr
      hr1 hsep⟩

/-- info: 'FormalResearch.ModularBootstrap.Upper.Rigidity.rho_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rho_bounds

/-- info: 'FormalResearch.ModularBootstrap.Upper.Rigidity.log_degeneracy_asymp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_degeneracy_asymp

/-- info: 'FormalResearch.ModularBootstrap.Upper.Rigidity.log_degeneracy_first_o' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_degeneracy_first_o

/-- info: 'FormalResearch.ModularBootstrap.Upper.Rigidity.crossing_log_degeneracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossing_log_degeneracy

end FormalResearch.ModularBootstrap.Upper.Rigidity
