module

public import FormalResearch.Complex.EntireDivSq
public import FormalResearch.Special.AiryCftSignEqualityDiv
public import FormalResearch.Special.AiryCftWeights
public import FormalResearch.ModularBootstrap.Rigidity.QuantAiryShiftedContour

/-!
# Airy Principal-Part Basis Functions and Exact Algebraic Jets (`TE.0'`, `teb:SR`)

Source: `CFT/common/two_edge_bootstrap.tex`, Proposition `TE.0'` (`teb:quant_c1_hb`), eqs. `(138)–(145)`, at `(P, Q) = (1, 0)` (`N = Ai`, `m₀ = 1`, `h = airyExtremal`).

Using `Ai''(a_j) = a_j Ai(a_j) = 0`, the quotient `h_j(z) = h(z) / (z - a_j)²` (`j ≥ 2`) satisfies
the exact algebraic jet identities
`h_j(a_j) = Ai'(a_j)² / (a₁ - a_j)` and `h_j'(a_j) = h_j(a_j) / (a₁ - a_j)`,
eliminating the Cauchy/DLMF 9.7 estimate on `N''(t_j)/N'(t_j)`.

Main declarations:
* `airyBasis1`, `airyBasisH`: entire basis functions `h(z)/(z - a₁)` and `h_j(z) = h(z)/(z - a_j)²`.
* `airyBasisH_eval_and_deriv`: exact jet of `airyBasisH j` at `a_j` (`j ≥ 2`).
* `quantCoeffC11`, `quantCoeffC2`, `quantCoeffC1`, `quantPrincipalSum`: principal-part reconstruction
  `S_R(z)` matching the value of `F` at `a₁` and the `1`-jets of `F` at `a₂, …, a_N`.
* `airyExtremal_real_decay`: real-axis `(1 + |x|)^{-3/2}` envelope for `airyExtremal`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special
open FormalResearch.EntireDiv

/-! ### Section 1: Entire `dslope` Reality and Jet of `airyExtremal` -/

private lemma deriv_im_zero_of_real_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hreal : ∀ x : ℝ, (g (x : ℂ)).im = 0) (a : ℝ) :
    (deriv g (a : ℂ)).im = 0 := by
  have h1 : HasDerivAt (fun x : ℝ => g (x : ℂ)) (deriv g (a : ℂ)) a :=
    (hg (a : ℂ)).hasDerivAt.comp_ofReal
  have hre : HasDerivAt (fun x : ℝ => (g (x : ℂ)).re) (deriv g (a : ℂ)).re a :=
    (hg (a : ℂ)).hasDerivAt.real_of_complex
  have h2 : HasDerivAt (fun x : ℝ => (((g (x : ℂ)).re : ℝ) : ℂ))
      (((deriv g (a : ℂ)).re : ℝ) : ℂ) a := hre.ofReal_comp
  have h3 : (fun x : ℝ => (((g (x : ℂ)).re : ℝ) : ℂ)) = fun x : ℝ => g (x : ℂ) :=
    funext fun x => (airy_real_cast hreal x).symm
  rw [h3] at h2
  rw [h1.unique h2]
  rfl

private lemma dslope_real_of_real {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hreal : ∀ x : ℝ, (g (x : ℂ)).im = 0) (a : ℝ) (x : ℝ) :
    (dslope g (a : ℂ) (x : ℂ)).im = 0 := by
  by_cases hxa : x = a
  · subst hxa
    rw [dslope_same]
    exact deriv_im_zero_of_real_entire hg hreal x
  · have hne : (x : ℂ) ≠ (a : ℂ) := fun h => hxa (Complex.ofReal_injective h)
    rw [dslope_of_ne _ hne, slope_def_field, airy_real_cast hreal x, airy_real_cast hreal a]
    have hq : ((((g (x : ℂ)).re : ℝ) : ℂ) - (((g (a : ℂ)).re : ℝ) : ℂ)) / ((x : ℂ) - (a : ℂ)) =
        ((((g (x : ℂ)).re - (g (a : ℂ)).re) / (x - a) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hq]; rfl

lemma airyExtremal_zero (n : ℕ) : airyExtremal (airyZero n : ℂ) = 0 := by
  unfold airyExtremal
  rw [airyAiC_airyZero n, zero_mul, neg_zero]

lemma airyExtremal_deriv_a1 :
    deriv airyExtremal (airyZero 1 : ℂ) = -((airyAi' (airyZero 1) : ℂ) ^ 2) := by
  have hd_ds : Differentiable ℂ (dslope airyAiC (airyZero 1 : ℂ)) :=
    differentiable_dslope_entire differentiable_airyAiC (airyZero 1 : ℂ)
  have hprod : HasDerivAt airyExtremal
      (-(deriv airyAiC (airyZero 1 : ℂ) * dslope airyAiC (airyZero 1 : ℂ) (airyZero 1 : ℂ) +
        airyAiC (airyZero 1 : ℂ) * deriv (dslope airyAiC (airyZero 1 : ℂ)) (airyZero 1 : ℂ)))
      (airyZero 1 : ℂ) := by
    unfold airyExtremal
    exact ((differentiable_airyAiC (airyZero 1 : ℂ)).hasDerivAt.mul
      (hd_ds (airyZero 1 : ℂ)).hasDerivAt).neg
  rw [hprod.deriv, dslope_same, airyAiC_airyZero 1, zero_mul, add_zero, deriv_airyAiC_ofReal, sq]

lemma airyExtremal_deriv_a1_ne_zero : deriv airyExtremal (airyZero 1 : ℂ) ≠ 0 := by
  rw [airyExtremal_deriv_a1, neg_ne_zero]
  exact_mod_cast airyAi'_sq_first_ne

lemma airyExtremal_deriv_band {j : ℕ} (hj : 2 ≤ j) :
    deriv airyExtremal (airyZero j : ℂ) = 0 :=
  airy_eq_deriv_zero differentiable_airyExtremal airyExtremal_attains.2.2.2.1
    airyExtremal_attains.2.2.2.2.1 hj (airyExtremal_zero j)

/-! ### Section 2: Entire Basis Functions `airyBasis1` and `airyBasisH` -/

/-- Entire basis function `b₁(z) = h(z) / (z - a₁)` at the simple node `a₁`. -/
noncomputable def airyBasis1 : ℂ → ℂ :=
  dslope airyExtremal (airyZero 1 : ℂ)

/-- Entire basis function `h_j(z) = h(z) / (z - a_j)²` at the band double node `a_j` (`j ≥ 2`). -/
noncomputable def airyBasisH (j : ℕ) : ℂ → ℂ :=
  dslope (dslope airyExtremal (airyZero j : ℂ)) (airyZero j : ℂ)

lemma differentiable_airyBasis1 : Differentiable ℂ airyBasis1 :=
  differentiable_dslope_entire differentiable_airyExtremal _

lemma differentiable_airyBasisH (j : ℕ) : Differentiable ℂ (airyBasisH j) :=
  differentiable_dslope_entire (differentiable_dslope_entire differentiable_airyExtremal _) _

lemma airyBasis1_real (x : ℝ) : (airyBasis1 (x : ℂ)).im = 0 :=
  dslope_real_of_real differentiable_airyExtremal airyExtremal_attains.2.2.2.1 (airyZero 1) x

lemma airyBasisH_real (j : ℕ) (x : ℝ) : (airyBasisH j (x : ℂ)).im = 0 :=
  dslope_real_of_real (differentiable_dslope_entire differentiable_airyExtremal _)
    (dslope_real_of_real differentiable_airyExtremal airyExtremal_attains.2.2.2.1 (airyZero j))
    (airyZero j) x

lemma airyBasis1_mul (z : ℂ) :
    (z - (airyZero 1 : ℂ)) * airyBasis1 z = airyExtremal z := by
  have h := sub_smul_dslope airyExtremal (airyZero 1 : ℂ) z
  rw [airyExtremal_zero 1, sub_zero, smul_eq_mul] at h
  exact h

lemma airyBasis1_eval_a1 :
    airyBasis1 (airyZero 1 : ℂ) = deriv airyExtremal (airyZero 1 : ℂ) :=
  dslope_same airyExtremal (airyZero 1 : ℂ)

lemma airyBasisH_mul {j : ℕ} (hj : 2 ≤ j) (z : ℂ) :
    (z - (airyZero j : ℂ)) ^ 2 * airyBasisH j z = airyExtremal z := by
  have h1 := sub_smul_dslope airyExtremal (airyZero j : ℂ) z
  have h2 := sub_smul_dslope (dslope airyExtremal (airyZero j : ℂ)) (airyZero j : ℂ) z
  rw [airyExtremal_zero j, sub_zero, smul_eq_mul] at h1
  rw [dslope_same, airyExtremal_deriv_band hj, sub_zero, smul_eq_mul] at h2
  change (z - (airyZero j : ℂ)) ^ 2 *
    dslope (dslope airyExtremal (airyZero j : ℂ)) (airyZero j : ℂ) z = _
  rw [sq, mul_assoc, h2, h1]

lemma airyBasis1_jet_band {k : ℕ} (hk : 2 ≤ k) :
    airyBasis1 (airyZero k : ℂ) = 0 ∧ deriv airyBasis1 (airyZero k : ℂ) = 0 := by
  have hlt : airyZero k < airyZero 1 := airyZero_lt_of_lt le_rfl (by omega)
  have hne : (airyZero k : ℂ) - (airyZero 1 : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hlt.ne)
  have hval : airyBasis1 (airyZero k : ℂ) = 0 := by
    have hm := airyBasis1_mul (airyZero k : ℂ)
    rw [airyExtremal_zero k] at hm
    exact (mul_eq_zero.mp hm).resolve_left hne
  have hd : HasDerivAt (fun z => (z - (airyZero 1 : ℂ)) * airyBasis1 z)
      (1 * airyBasis1 (airyZero k : ℂ) +
        ((airyZero k : ℂ) - (airyZero 1 : ℂ)) * deriv airyBasis1 (airyZero k : ℂ))
      (airyZero k : ℂ) :=
    ((hasDerivAt_id _).sub_const _).mul (differentiable_airyBasis1 _).hasDerivAt
  have heq : (fun z => (z - (airyZero 1 : ℂ)) * airyBasis1 z) = airyExtremal :=
    funext airyBasis1_mul
  rw [heq] at hd
  have hder := hd.deriv
  rw [airyExtremal_deriv_band hk, hval, mul_zero, zero_add] at hder
  exact ⟨hval, (mul_eq_zero.mp hder.symm).resolve_left hne⟩

lemma airyBasisH_zero_a1 {j : ℕ} (hj : 2 ≤ j) :
    airyBasisH j (airyZero 1 : ℂ) = 0 := by
  have hlt : airyZero j < airyZero 1 := airyZero_lt_of_lt le_rfl (by omega)
  have hne : ((airyZero 1 : ℂ) - (airyZero j : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (sub_ne_zero.mpr (by exact_mod_cast hlt.ne'))
  have hm := airyBasisH_mul hj (airyZero 1 : ℂ)
  rw [airyExtremal_zero 1] at hm
  exact (mul_eq_zero.mp hm).resolve_left hne

lemma airyBasisH_jet_other {j k : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hjk : j ≠ k) :
    airyBasisH j (airyZero k : ℂ) = 0 ∧ deriv (airyBasisH j) (airyZero k : ℂ) = 0 := by
  have hne_real : airyZero k ≠ airyZero j := by
    rcases lt_or_gt_of_ne hjk with h | h
    · exact (airyZero_lt_of_lt (by omega) h).ne
    · exact (airyZero_lt_of_lt (by omega) h).ne'
  have hne : (airyZero k : ℂ) - (airyZero j : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hne_real)
  have hval : airyBasisH j (airyZero k : ℂ) = 0 := by
    have hm := airyBasisH_mul hj (airyZero k : ℂ)
    rw [airyExtremal_zero k] at hm
    exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero 2 hne)
  have hsub_der : HasDerivAt (fun z : ℂ => z - (airyZero j : ℂ)) 1 (airyZero k : ℂ) :=
    (hasDerivAt_id _).sub_const _
  have hsq_der : HasDerivAt (fun z : ℂ => (z - (airyZero j : ℂ)) ^ 2)
      (2 * ((airyZero k : ℂ) - (airyZero j : ℂ))) (airyZero k : ℂ) := by
    have hc := (hasDerivAt_pow 2 ((airyZero k : ℂ) - (airyZero j : ℂ))).comp
      (airyZero k : ℂ) hsub_der
    exact hc.congr_deriv (by simp)
  have hd : HasDerivAt (fun z => (z - (airyZero j : ℂ)) ^ 2 * airyBasisH j z)
      ((2 * ((airyZero k : ℂ) - (airyZero j : ℂ))) * airyBasisH j (airyZero k : ℂ) +
        ((airyZero k : ℂ) - (airyZero j : ℂ)) ^ 2 * deriv (airyBasisH j) (airyZero k : ℂ))
      (airyZero k : ℂ) :=
    hsq_der.mul (differentiable_airyBasisH j _).hasDerivAt
  have heq : (fun z => (z - (airyZero j : ℂ)) ^ 2 * airyBasisH j z) = airyExtremal :=
    funext (airyBasisH_mul hj)
  rw [heq] at hd
  have hder := hd.deriv
  rw [airyExtremal_deriv_band hk, hval, mul_zero, zero_add] at hder
  exact ⟨hval, (mul_eq_zero.mp hder.symm).resolve_left (pow_ne_zero 2 hne)⟩

/-- **Exact algebraic jet of `airyBasisH j` at `a_j`** (`j ≥ 2`, `teb:quant_c1_hb`):
`h_j(a_j) = Ai'(a_j)² / (a₁ - a_j) ≠ 0` and `h_j'(a_j) = h_j(a_j) / (a₁ - a_j)`
(`CFT/common/two_edge_bootstrap.tex`, using `Ai''(a_j) = a_j Ai(a_j) = 0`). -/
theorem airyBasisH_eval_and_deriv {j : ℕ} (hj : 2 ≤ j) :
    airyBasisH j (airyZero j : ℂ) =
      (((airyAi' (airyZero j)) ^ 2 / (airyZero 1 - airyZero j) : ℝ) : ℂ) ∧
    airyBasisH j (airyZero j : ℂ) ≠ 0 ∧
    deriv (airyBasisH j) (airyZero j : ℂ) =
      airyBasisH j (airyZero j : ℂ) / ((airyZero 1 - airyZero j : ℝ) : ℂ) := by
  set a_j : ℝ := airyZero j
  set a_1 : ℝ := airyZero 1
  have hlt : a_j < a_1 := airyZero_lt_of_lt le_rfl (by omega)
  have hgap_pos : 0 < a_1 - a_j := by linarith only [hlt]
  have hgap_ne : ((a_1 : ℂ) - (a_j : ℂ)) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  set ψ : ℂ → ℂ := dslope airyAiC (a_j : ℂ)
  have hd_ψ : Differentiable ℂ ψ := differentiable_dslope_entire differentiable_airyAiC (a_j : ℂ)
  have hψ_mul : ∀ z : ℂ, (z - (a_j : ℂ)) * ψ z = airyAiC z := fun z => by
    have h := sub_smul_dslope airyAiC (a_j : ℂ) z
    rw [airyAiC_airyZero j, sub_zero, smul_eq_mul] at h
    exact h
  have hψ_eval : ψ (a_j : ℂ) = (airyAi' a_j : ℂ) := by
    dsimp [ψ]; rw [dslope_same, deriv_airyAiC_ofReal]
  have hψ_deriv0 : deriv ψ (a_j : ℂ) = 0 := by
    have hfirst : ∀ z : ℂ, deriv airyAiC z = ψ z + (z - (a_j : ℂ)) * deriv ψ z := fun z => by
      have hd : HasDerivAt (fun w => (w - (a_j : ℂ)) * ψ w)
          (1 * ψ z + (z - (a_j : ℂ)) * deriv ψ z) z :=
        ((hasDerivAt_id z).sub_const _).mul (hd_ψ z).hasDerivAt
      rw [funext hψ_mul] at hd
      simpa using hd.deriv
    have hd_dψ : Differentiable ℂ (deriv ψ) := hd_ψ.deriv
    have hd_lhs : HasDerivAt (deriv airyAiC) ((a_j : ℂ) * airyAiC (a_j : ℂ)) (a_j : ℂ) :=
      hasDerivAt_deriv_airyAiC (a_j : ℂ)
    have hd_rhs : HasDerivAt (fun z => ψ z + (z - (a_j : ℂ)) * deriv ψ z)
        (deriv ψ (a_j : ℂ) + (1 * deriv ψ (a_j : ℂ) + ((a_j : ℂ) - (a_j : ℂ)) *
          deriv (deriv ψ) (a_j : ℂ))) (a_j : ℂ) :=
      (hd_ψ (a_j : ℂ)).hasDerivAt.add
        (((hasDerivAt_id _).sub_const _).mul (hd_dψ (a_j : ℂ)).hasDerivAt)
    rw [← funext hfirst] at hd_rhs
    have heq := hd_lhs.unique hd_rhs
    rw [airyAiC_airyZero j, mul_zero, sub_self, zero_mul, add_zero, one_mul] at heq
    exact (mul_eq_zero.mp (show (2 : ℂ) * deriv ψ (a_j : ℂ) = 0 by linear_combination -heq)).resolve_left
      two_ne_zero
  have hloc_eq : ∀ᶠ z in 𝓝 (a_j : ℂ), airyBasisH j z = ψ z ^ 2 / ((a_1 : ℂ) - z) := by
    have hopen : ∀ᶠ z in 𝓝 (a_j : ℂ), z ≠ (a_1 : ℂ) :=
      eventually_ne_nhds (by exact_mod_cast hlt.ne)
    have hcont_lhs : ContinuousAt (airyBasisH j) (a_j : ℂ) :=
      (differentiable_airyBasisH j).continuous.continuousAt
    have hcont_rhs : ContinuousAt (fun z => ψ z ^ 2 / ((a_1 : ℂ) - z)) (a_j : ℂ) :=
      ((hd_ψ.continuous.pow 2).continuousAt).div
        (continuous_const.sub continuous_id).continuousAt hgap_ne
    have h_off : ∀ z : ℂ, z ≠ (a_1 : ℂ) → z ≠ (a_j : ℂ) →
        airyBasisH j z = ψ z ^ 2 / ((a_1 : ℂ) - z) := by
      intro z hz1 hzj
      have hm := airyBasisH_mul hj z
      rw [airyExtremal_eq hz1, ← hψ_mul z] at hm
      dsimp only [a_1, a_j] at hm hzj hz1 ⊢
      have hne_sq : (z - (airyZero j : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hzj)
      have hne_1 : z - (airyZero 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hz1
      have hne_1' : (airyZero 1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
      apply mul_left_cancel₀ hne_sq
      rw [hm]
      field_simp
      ring
    filter_upwards [hopen] with z hz1
    by_cases hzj : z = (a_j : ℂ)
    · subst hzj
      have ht1 : Tendsto (airyBasisH j) (𝓝[≠] (a_j : ℂ)) (𝓝 (airyBasisH j (a_j : ℂ))) :=
        hcont_lhs.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun w => ψ w ^ 2 / ((a_1 : ℂ) - w)) (𝓝[≠] (a_j : ℂ))
          (𝓝 (ψ (a_j : ℂ) ^ 2 / ((a_1 : ℂ) - (a_j : ℂ)))) :=
        hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds
      have hev : (airyBasisH j) =ᶠ[𝓝[≠] (a_j : ℂ)] (fun w => ψ w ^ 2 / ((a_1 : ℂ) - w)) := by
        filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with w hw1 hwj
        exact h_off w hw1 hwj
      exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
    · exact h_off z hz1 hzj
  have heval : airyBasisH j (a_j : ℂ) =
      (((airyAi' a_j) ^ 2 / (a_1 - a_j) : ℝ) : ℂ) := by
    rw [hloc_eq.self_of_nhds, hψ_eval]
    push_cast; rfl
  have hAi'_ne : airyAi' a_j ≠ 0 := by
    intro h0
    have hker := airyKer_pos' a_j
    rw [airyAi_airyZero j, h0] at hker
    norm_num at hker
  have hne0 : airyBasisH j (a_j : ℂ) ≠ 0 := by
    rw [heval]
    exact_mod_cast (div_pos (sq_pos_of_ne_zero hAi'_ne) hgap_pos).ne'
  have hd_quot : HasDerivAt (fun z => ψ z ^ 2 / ((a_1 : ℂ) - z))
      (((2 * ψ (a_j : ℂ) * deriv ψ (a_j : ℂ)) * ((a_1 : ℂ) - (a_j : ℂ)) -
        ψ (a_j : ℂ) ^ 2 * (0 - 1)) / ((a_1 : ℂ) - (a_j : ℂ)) ^ 2) (a_j : ℂ) := by
    have hd_num : HasDerivAt (fun z => ψ z ^ 2) (2 * ψ (a_j : ℂ) * deriv ψ (a_j : ℂ)) (a_j : ℂ) := by
      have hc := (hasDerivAt_pow 2 (ψ (a_j : ℂ))).comp (a_j : ℂ) (hd_ψ (a_j : ℂ)).hasDerivAt
      exact hc.congr_deriv (by simp)
    have hd_den : HasDerivAt (fun z => (a_1 : ℂ) - z) (0 - 1) (a_j : ℂ) :=
      (hasDerivAt_const (a_j : ℂ) (a_1 : ℂ)).sub (hasDerivAt_id (a_j : ℂ))
    exact hd_num.div hd_den hgap_ne
  have hd_H : HasDerivAt (airyBasisH j)
      (airyBasisH j (a_j : ℂ) / ((a_1 - a_j : ℝ) : ℂ)) (a_j : ℂ) := by
    refine (hd_quot.congr_of_eventuallyEq hloc_eq).congr_deriv ?_
    rw [hψ_deriv0, hloc_eq.self_of_nhds]
    push_cast
    field_simp [hgap_ne]
    ring
  exact ⟨heval, hne0, hd_H.deriv⟩

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airyBasisH_eval_and_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyBasisH_eval_and_deriv

/-! ### Section 3: Principal-Part Sum `quantPrincipalSum` and Jet Matching -/

/-- Simple-pole coefficient `c_{1,1} = F(a₁) / h'(a₁)` at `a₁`. -/
noncomputable def quantCoeffC11 (F : ℂ → ℂ) : ℂ :=
  F (airyZero 1 : ℂ) / deriv airyExtremal (airyZero 1 : ℂ)

/-- Double-pole coefficient `c_{2,j} = F(a_j) / h_j(a_j)` at band node `a_j` (`j ≥ 2`). -/
noncomputable def quantCoeffC2 (F : ℂ → ℂ) (j : ℕ) : ℂ :=
  F (airyZero j : ℂ) / airyBasisH j (airyZero j : ℂ)

/-- Simple-pole coefficient `c_{1,j} = F'(a_j) / h_j(a_j) - c_{2,j} / (a₁ - a_j)` at `a_j`. -/
noncomputable def quantCoeffC1 (F : ℂ → ℂ) (j : ℕ) : ℂ :=
  deriv F (airyZero j : ℂ) / airyBasisH j (airyZero j : ℂ) -
    quantCoeffC2 F j / ((airyZero 1 - airyZero j : ℝ) : ℂ)

/-- Entire principal-part reconstruction `S_R(z) = h(z) ∑_{j=1}^N Π_j(z)` (`TE.0'`, `teb:SR`). -/
noncomputable def quantPrincipalSum (F : ℂ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  quantCoeffC11 F * airyBasis1 z +
    ∑ j ∈ Finset.Icc 2 N,
      (quantCoeffC2 F j * airyBasisH j z +
        quantCoeffC1 F j * ((z - (airyZero j : ℂ)) * airyBasisH j z))

lemma differentiable_quantPrincipalSum (F : ℂ → ℂ) (N : ℕ) :
    Differentiable ℂ (quantPrincipalSum F N) := by
  unfold quantPrincipalSum
  refine ((differentiable_const _).mul differentiable_airyBasis1).add ?_
  refine Differentiable.fun_sum fun j _ => ?_
  exact ((differentiable_const _).mul (differentiable_airyBasisH j)).add
    ((differentiable_const _).mul
      ((differentiable_id.sub (differentiable_const _)).mul (differentiable_airyBasisH j)))

lemma quantPrincipalSum_eval_a1 (F : ℂ → ℂ) (N : ℕ) :
    quantPrincipalSum F N (airyZero 1 : ℂ) = F (airyZero 1 : ℂ) := by
  unfold quantPrincipalSum quantCoeffC11
  rw [airyBasis1_eval_a1, div_mul_cancel₀ _ airyExtremal_deriv_a1_ne_zero]
  have hsum0 : ∑ j ∈ Finset.Icc 2 N,
      (quantCoeffC2 F j * airyBasisH j (airyZero 1 : ℂ) +
        quantCoeffC1 F j * (((airyZero 1 : ℂ) - (airyZero j : ℂ)) *
          airyBasisH j (airyZero 1 : ℂ))) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [airyBasisH_zero_a1 (Finset.mem_Icc.mp hj).1]
    simp
  rw [hsum0, add_zero]

lemma quantPrincipalSum_jet_band (F : ℂ → ℂ) {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    quantPrincipalSum F N (airyZero k : ℂ) = F (airyZero k : ℂ) ∧
    deriv (quantPrincipalSum F N) (airyZero k : ℂ) = deriv F (airyZero k : ℂ) := by
  have hk_mem : k ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hk2, hkN⟩
  obtain ⟨hb1_0, hb1_d0⟩ := airyBasis1_jet_band hk2
  obtain ⟨_, hHk_ne, hHk_der⟩ := airyBasisH_eval_and_deriv hk2
  have hval : quantPrincipalSum F N (airyZero k : ℂ) = F (airyZero k : ℂ) := by
    unfold quantPrincipalSum
    rw [hb1_0, mul_zero, zero_add,
      Finset.sum_eq_single k (fun j hj hjk => by
        rw [(airyBasisH_jet_other (Finset.mem_Icc.mp hj).1 hk2 hjk).1]; simp)
        (fun h => absurd hk_mem h)]
    simp only [sub_self, zero_mul, mul_zero, add_zero, quantCoeffC2,
      div_mul_cancel₀ _ hHk_ne]
  let term : ℕ → ℂ → ℂ := fun j z =>
    quantCoeffC2 F j * airyBasisH j z +
      quantCoeffC1 F j * ((z - (airyZero j : ℂ)) * airyBasisH j z)
  have hterm_der : ∀ j ∈ Finset.Icc 2 N, HasDerivAt (term j)
      (quantCoeffC2 F j * deriv (airyBasisH j) (airyZero k : ℂ) +
        quantCoeffC1 F j * (1 * airyBasisH j (airyZero k : ℂ) +
          ((airyZero k : ℂ) - (airyZero j : ℂ)) * deriv (airyBasisH j) (airyZero k : ℂ)))
      (airyZero k : ℂ) := fun j _ =>
    ((differentiable_airyBasisH j _).hasDerivAt.const_mul _).add
      ((((hasDerivAt_id _).sub_const _).mul (differentiable_airyBasisH j _).hasDerivAt).const_mul _)
  have hsum_der : HasDerivAt (quantPrincipalSum F N)
      (quantCoeffC11 F * deriv airyBasis1 (airyZero k : ℂ) +
        ∑ j ∈ Finset.Icc 2 N,
          (quantCoeffC2 F j * deriv (airyBasisH j) (airyZero k : ℂ) +
            quantCoeffC1 F j * (1 * airyBasisH j (airyZero k : ℂ) +
              ((airyZero k : ℂ) - (airyZero j : ℂ)) * deriv (airyBasisH j) (airyZero k : ℂ))))
      (airyZero k : ℂ) :=
    ((differentiable_airyBasis1 _).hasDerivAt.const_mul _).add
      (HasDerivAt.fun_sum hterm_der)
  refine ⟨hval, ?_⟩
  rw [hsum_der.deriv, hb1_d0, mul_zero, zero_add,
    Finset.sum_eq_single k (fun j hj hjk => by
      obtain ⟨h0, hd0⟩ := airyBasisH_jet_other (Finset.mem_Icc.mp hj).1 hk2 hjk
      simp [h0, hd0]) (fun h => absurd hk_mem h)]
  simp only [sub_self, zero_mul, add_zero, one_mul]
  rw [hHk_der]
  unfold quantCoeffC1
  have hlt : airyZero k < airyZero 1 := airyZero_lt_of_lt le_rfl (by omega)
  have hgap_ne : ((airyZero 1 - airyZero k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show airyZero 1 - airyZero k ≠ 0 by linarith only [hlt])
  field_simp [hHk_ne, hgap_ne]
  ring

lemma quantPrincipalSum_div_airyExtremal (F : ℂ → ℂ) (N : ℕ) {z : ℂ}
    (hz : airyExtremal z ≠ 0) :
    quantPrincipalSum F N z / airyExtremal z =
      quantCoeffC11 F * (z - (airyZero 1 : ℂ))⁻¹ +
        ∑ j ∈ Finset.Icc 2 N,
          (quantCoeffC2 F j * ((z - (airyZero j : ℂ)) ^ 2)⁻¹ +
            quantCoeffC1 F j * (z - (airyZero j : ℂ))⁻¹) := by
  have hne1 : z - (airyZero 1 : ℂ) ≠ 0 := fun h0 =>
    hz (by rw [sub_eq_zero.mp h0, airyExtremal_zero 1])
  unfold quantPrincipalSum
  rw [add_div, Finset.sum_div]
  congr 1
  · rw [← airyBasis1_mul z]
    have hb1_ne : airyBasis1 z ≠ 0 := fun h0 => hz (by rw [← airyBasis1_mul z, h0, mul_zero])
    field_simp [hne1, hb1_ne]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj2 := (Finset.mem_Icc.mp hj).1
    have hnej : z - (airyZero j : ℂ) ≠ 0 := fun h0 =>
      hz (by rw [sub_eq_zero.mp h0, airyExtremal_zero j])
    have hHj_ne : airyBasisH j z ≠ 0 := fun h0 =>
      hz (by rw [← airyBasisH_mul hj2 z, h0, mul_zero])
    rw [← airyBasisH_mul hj2 z]
    field_simp [hnej, hHj_ne]

lemma quantPrincipalSum_real {F : ℂ → ℂ} {N : ℕ}
    (hF_nodes : ∀ j ∈ Finset.Icc 2 N,
      (F (airyZero j : ℂ)).im = 0 ∧ (deriv F (airyZero j : ℂ)).im = 0)
    (hF_a1 : (F (airyZero 1 : ℂ)).im = 0) (x : ℝ) :
    (quantPrincipalSum F N (x : ℂ)).im = 0 := by
  have hre_cast : ∀ w : ℂ, w.im = 0 → w = ((w.re : ℝ) : ℂ) := fun w hw =>
    Complex.ext rfl (by simpa using hw)
  have him_sum : ∀ (s : Finset ℕ) (g : ℕ → ℂ), (∀ j ∈ s, (g j).im = 0) →
      (∑ j ∈ s, g j).im = 0 := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Complex.add_im, hg a (Finset.mem_insert_self a s),
          ih fun j hj => hg j (Finset.mem_insert_of_mem hj), add_zero]
  have hc11_im : (quantCoeffC11 F).im = 0 := by
    unfold quantCoeffC11
    rw [airyExtremal_deriv_a1, hre_cast _ hF_a1]
    have hq : (((F (airyZero 1 : ℂ)).re : ℝ) : ℂ) / -((airyAi' (airyZero 1) : ℂ) ^ 2) =
        ((-(F (airyZero 1 : ℂ)).re / (airyAi' (airyZero 1)) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hq]; rfl
  have hmul_im : ∀ u v : ℂ, u.im = 0 → v.im = 0 → (u * v).im = 0 := fun u v hu hv => by
    simp [Complex.mul_im, hu, hv]
  unfold quantPrincipalSum
  rw [Complex.add_im, hmul_im _ _ hc11_im (airyBasis1_real x), zero_add]
  refine him_sum _ _ fun j hj => ?_
  have hj2 := (Finset.mem_Icc.mp hj).1
  obtain ⟨hFj_im, hdFj_im⟩ := hF_nodes j hj
  obtain ⟨hHj_eq, _, _⟩ := airyBasisH_eval_and_deriv hj2
  set h_val : ℝ := (airyAi' (airyZero j)) ^ 2 / (airyZero 1 - airyZero j)
  have hc2_im : (quantCoeffC2 F j).im = 0 := by
    unfold quantCoeffC2
    rw [hHj_eq, hre_cast _ hFj_im]
    have hq : (((F (airyZero j : ℂ)).re : ℝ) : ℂ) / (h_val : ℂ) =
        (((F (airyZero j : ℂ)).re / h_val : ℝ) : ℂ) := by push_cast; rfl
    rw [hq]; rfl
  have hc1_im : (quantCoeffC1 F j).im = 0 := by
    unfold quantCoeffC1
    rw [Complex.sub_im]
    have h1 : (deriv F (airyZero j : ℂ) / airyBasisH j (airyZero j : ℂ)).im = 0 := by
      rw [hHj_eq, hre_cast _ hdFj_im]
      have hq : (((deriv F (airyZero j : ℂ)).re : ℝ) : ℂ) / (h_val : ℂ) =
          (((deriv F (airyZero j : ℂ)).re / h_val : ℝ) : ℂ) := by push_cast; rfl
      rw [hq]; rfl
    have h2 : (quantCoeffC2 F j / ((airyZero 1 - airyZero j : ℝ) : ℂ)).im = 0 := by
      rw [hre_cast _ hc2_im]
      have hq : (((quantCoeffC2 F j).re : ℝ) : ℂ) / ((airyZero 1 - airyZero j : ℝ) : ℂ) =
          (((quantCoeffC2 F j).re / (airyZero 1 - airyZero j) : ℝ) : ℂ) := by push_cast; rfl
      rw [hq]; rfl
    rw [h1, h2, sub_self]
  have hsub_im : ((x : ℂ) - (airyZero j : ℂ)).im = 0 := by simp
  rw [Complex.add_im, hmul_im _ _ hc2_im (airyBasisH_real j x),
    hmul_im _ _ hc1_im (hmul_im _ _ hsub_im (airyBasisH_real j x)), add_zero]

/-- Real-axis `(1 + |x|)^{-3/2}` decay of `airyExtremal`. -/
lemma airyExtremal_real_decay :
    ∃ K_ext : ℝ, 0 < K_ext ∧
      ∀ x : ℝ, ‖airyExtremal (x : ℂ)‖ ≤ K_ext * (1 + |x|) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨M, hM0, hM⟩ := airyExtremal_bdd_near
  set A : ℝ := 2 + |airyZero 1|
  have hApos : 0 < A := by dsimp [A]; positivity
  set K : ℝ := max (9 * A) (M * A ^ (3 / 2 : ℝ)) + 1
  refine ⟨K, by dsimp [K]; positivity, fun x => ?_⟩
  have hx1 : 0 < 1 + |x| := by positivity
  by_cases hx : |x - airyZero 1| ≤ 1
  · have hxn : ‖(x : ℂ) - (airyZero 1 : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hx
    have h1 := hM _ hxn
    have h2 : 1 + |x| ≤ A := by
      have htri : |x| ≤ |x - airyZero 1| + |airyZero 1| := by
        calc |x| = |(x - airyZero 1) + airyZero 1| := by ring_nf
          _ ≤ |x - airyZero 1| + |airyZero 1| := abs_add_le _ _
      dsimp [A]; linarith only [htri, hx]
    have h3 : A ^ (-(3 / 2 : ℝ)) ≤ (1 + |x|) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx1 h2 (by norm_num)
    have h4 : M ≤ K * A ^ (-(3 / 2 : ℝ)) := by
      have heq : M = (M * A ^ (3 / 2 : ℝ)) * A ^ (-(3 / 2 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hApos]; norm_num
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      dsimp [K]; linarith only [le_max_right (9 * A) (M * A ^ (3 / 2 : ℝ))]
    exact h1.trans (h4.trans (mul_le_mul_of_nonneg_left h3 (by dsimp [K]; positivity)))
  · push Not at hx
    have hne : (x : ℂ) ≠ (airyZero 1 : ℂ) := fun h => by
      rw [Complex.ofReal_injective h, sub_self, abs_zero] at hx; linarith only [hx]
    have hnorm : ‖airyExtremal (x : ℂ)‖ = ‖airyAiC (x : ℂ)‖ ^ 2 / |x - airyZero 1| := by
      rw [airyExtremal_eq hne, norm_neg, norm_div, norm_pow, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    have hAi : ‖airyAiC (x : ℂ)‖ ^ 2 ≤ 9 * (1 + |x|) ^ (-(1 / 2 : ℝ)) := by
      have h := airyAiC_norm_sq_le (x : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      have henv := airyEnv_ofReal_le_one x
      exact h.trans (by
        have : 0 ≤ 9 * (1 + |x|) ^ (-(1 / 2 : ℝ)) := by positivity
        nlinarith only [henv, this])
    have hden : 1 + |x| ≤ A * |x - airyZero 1| := by
      have htri : |x| ≤ |x - airyZero 1| + |airyZero 1| := by
        calc |x| = |(x - airyZero 1) + airyZero 1| := by ring_nf
          _ ≤ |x - airyZero 1| + |airyZero 1| := abs_add_le _ _
      have ha1_nn := abs_nonneg (airyZero 1)
      dsimp [A]; nlinarith only [htri, hx, ha1_nn]
    have hpos : 0 < |x - airyZero 1| := by linarith only [hx]
    have hsplit : (1 + |x|) ^ (-(3 / 2 : ℝ)) = (1 + |x|) ^ (-(1 / 2 : ℝ)) * (1 + |x|)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx1]; norm_num
    rw [hnorm, div_le_iff₀ hpos]
    calc ‖airyAiC (x : ℂ)‖ ^ 2 ≤ 9 * (1 + |x|) ^ (-(1 / 2 : ℝ)) := hAi
      _ = 9 * (1 + |x|) ^ (-(1 / 2 : ℝ)) * (1 + |x|)⁻¹ * (1 + |x|) := by field_simp [hx1.ne']
      _ ≤ 9 * (1 + |x|) ^ (-(1 / 2 : ℝ)) * (1 + |x|)⁻¹ * (A * |x - airyZero 1|) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = (9 * A) * (1 + |x|) ^ (-(3 / 2 : ℝ)) * |x - airyZero 1| := by rw [hsplit]; ring
      _ ≤ K * (1 + |x|) ^ (-(3 / 2 : ℝ)) * |x - airyZero 1| := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hpos.le
          dsimp [K]; linarith only [le_max_left (9 * A) (M * A ^ (3 / 2 : ℝ))]

lemma airyBasisH_near_real_le {j : ℕ} (hj : 2 ≤ j) {x : ℝ}
    (hx : |x - airyZero j| ≤ 1 / 2) :
    ‖airyBasisH j (x : ℂ)‖ ≤ 500 * (1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) := by
  have ha1 := airyZero_one
  have hr2 : 2 < airyZeroRoot j := two_lt_airyZeroRoot hj
  have haj_lt : airyZero j < -4 := by
    rw [airyZero_eq_neg_root_sq j]; nlinarith only [hr2]
  have habs_j : |airyZero j| = -airyZero j := abs_of_neg (by linarith only [haj_lt])
  set X_j : ℝ := 1 + |airyZero j|
  have hX_pos : 0 < X_j := by dsimp [X_j]; positivity
  have hx_a1 : (1 / 5 : ℝ) * X_j ≤ |x - airyZero 1| := by
    have h1 := (abs_le.mp hx).2
    have hneg : x - airyZero 1 < 0 := by linarith only [h1, haj_lt, ha1.1]
    rw [abs_of_neg hneg]
    dsimp [X_j]; rw [habs_j]
    linarith only [h1, haj_lt, ha1.1]
  have hne_a1 : (x : ℂ) ≠ (airyZero 1 : ℂ) := fun h => by
    have h0 : |x - airyZero 1| = 0 := by rw [Complex.ofReal_injective h, sub_self, abs_zero]
    linarith only [hx_a1, h0, hX_pos]
  have hds_le : ‖dslope airyAiC (airyZero j : ℂ) (x : ℂ)‖ ≤ 10 * X_j ^ (1 / 4 : ℝ) := by
    have h_deriv_bd : ∀ t ∈ Icc (airyZero j - 1 / 2) (airyZero j + 1 / 2),
        ‖deriv airyAiC (t : ℂ)‖ ≤ 10 * X_j ^ (1 / 4 : ℝ) := by
      intro t ht
      have henv := airyAiC_deriv_envelope (t : ℂ)
      have hexp : Real.exp (-(2 / 3) * ((t : ℂ) ^ (3 / 2 : ℂ)).re) ≤ 1 := by
        have h := airyEnv_ofReal_le_one t
        unfold airyEnv at h
        have hpos_e := Real.exp_pos (-(2 / 3) * ((t : ℂ) ^ (3 / 2 : ℂ)).re)
        have hsq_e : Real.exp (-(2 / 3) * ((t : ℂ) ^ (3 / 2 : ℂ)).re) ^ 2 =
            Real.exp (-(4 / 3) * ((t : ℂ) ^ (3 / 2 : ℂ)).re) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        nlinarith only [h, hpos_e, hsq_e]
      have ht_norm : 1 + ‖(t : ℂ)‖ ≤ 2 * X_j := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have ht_neg : t < 0 := by linarith only [ht.2, haj_lt]
        rw [abs_of_neg ht_neg]
        dsimp [X_j]; rw [habs_j]
        linarith only [ht.1, haj_lt]
      have h2_quarter : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      calc ‖deriv airyAiC (t : ℂ)‖
          ≤ 5 * (1 + ‖(t : ℂ)‖) ^ (1 / 4 : ℝ) * 1 :=
            (henv.trans (mul_le_mul_of_nonneg_left hexp (by positivity)))
        _ ≤ 5 * (2 * X_j) ^ (1 / 4 : ℝ) := by rw [mul_one]; gcongr
        _ = 5 * (2 : ℝ) ^ (1 / 4 : ℝ) * X_j ^ (1 / 4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hX_pos.le]; ring
        _ ≤ 10 * X_j ^ (1 / 4 : ℝ) := by
            have := mul_le_mul_of_nonneg_right h2_quarter (Real.rpow_nonneg hX_pos.le (1 / 4 : ℝ))
            linarith only [this]
    by_cases hxj : x = airyZero j
    · rw [hxj, dslope_same]
      exact h_deriv_bd (airyZero j) ⟨by linarith only [], by linarith only []⟩
    · have hne_j : (x : ℂ) ≠ (airyZero j : ℂ) := fun h => hxj (Complex.ofReal_injective h)
      rw [dslope_of_ne _ hne_j, slope_def_field, norm_div, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxj))]
      have hmin_lo : airyZero j - 1 / 2 ≤ min x (airyZero j) :=
        le_min (by linarith only [(abs_le.mp hx).1]) (by linarith only [])
      have hmax_hi : max x (airyZero j) ≤ airyZero j + 1 / 2 :=
        max_le (by linarith only [(abs_le.mp hx).2]) (by linarith only [])
      have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun s : ℝ => airyAiC (s : ℂ)) (f' := fun s : ℝ => deriv airyAiC (s : ℂ))
        (a := min x (airyZero j)) (b := max x (airyZero j))
        (C := 10 * X_j ^ (1 / 4 : ℝ))
        (fun s _ => ((differentiable_airyAiC (s : ℂ)).hasDerivAt.comp_ofReal).hasDerivWithinAt)
        (fun s hs => h_deriv_bd s ⟨hmin_lo.trans hs.1, hs.2.le.trans hmax_hi⟩)
        (max x (airyZero j)) ⟨min_le_max, le_rfl⟩
      rcases lt_or_gt_of_ne hxj with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le, norm_sub_rev,
          show airyZero j - x = |x - airyZero j| by
            rw [abs_of_neg (by linarith only [hlt])]; ring] at hseg
        exact hseg
      · rw [min_eq_right hgt.le, max_eq_left hgt.le,
          show x - airyZero j = |x - airyZero j| by
            rw [abs_of_pos (by linarith only [hgt])] ] at hseg
        exact hseg
  have hrel : ‖airyBasisH j (x : ℂ)‖ =
      ‖dslope airyAiC (airyZero j : ℂ) (x : ℂ)‖ ^ 2 / |x - airyZero 1| := by
    by_cases hxj : x = airyZero j
    · rw [hxj]
      obtain ⟨heval, _, _⟩ := airyBasisH_eval_and_deriv hj
      rw [heval, dslope_same, deriv_airyAiC_ofReal, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
      have hneg : airyZero j - airyZero 1 < 0 := by linarith only [haj_lt, ha1.1]
      rw [abs_of_neg hneg, show -(airyZero j - airyZero 1) = airyZero 1 - airyZero j by ring,
        abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith only [hneg]))]
    · have hne_j : (x : ℂ) ≠ (airyZero j : ℂ) := fun h => hxj (Complex.ofReal_injective h)
      have hm := airyBasisH_mul hj (x : ℂ)
      have hψ := sub_smul_dslope airyAiC (airyZero j : ℂ) (x : ℂ)
      rw [airyAiC_airyZero j, sub_zero, smul_eq_mul] at hψ
      rw [airyExtremal_eq hne_a1, ← hψ] at hm
      have h1 := congrArg norm hm
      rw [norm_mul, norm_pow, norm_neg, norm_div, norm_pow, norm_mul,
        ← Complex.ofReal_sub x (airyZero 1), Complex.norm_real, Real.norm_eq_abs] at h1
      have hpos_sq : 0 < ‖(x : ℂ) - (airyZero j : ℂ)‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_j)) 2
      apply mul_left_cancel₀ hpos_sq.ne'
      rw [h1]; ring
  rw [hrel, div_le_iff₀ (lt_of_lt_of_le (by positivity) hx_a1)]
  have hsq_ds : ‖dslope airyAiC (airyZero j : ℂ) (x : ℂ)‖ ^ 2 ≤ 100 * X_j ^ (1 / 2 : ℝ) := by
    calc ‖dslope airyAiC (airyZero j : ℂ) (x : ℂ)‖ ^ 2
        ≤ (10 * X_j ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hds_le 2
      _ = 100 * (X_j ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = 100 * X_j ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (X_j ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hX_pos.le]; norm_num
  have hpow_prod : X_j ^ (-(1 / 2 : ℝ)) * X_j = X_j ^ (1 / 2 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one X_j]
    rw [← Real.rpow_add hX_pos]; norm_num
  calc ‖dslope airyAiC (airyZero j : ℂ) (x : ℂ)‖ ^ 2
      ≤ 100 * X_j ^ (1 / 2 : ℝ) := hsq_ds
    _ = 500 * X_j ^ (-(1 / 2 : ℝ)) * ((1 / 5 : ℝ) * X_j) := by
        rw [← hpow_prod]; ring
    _ ≤ 500 * X_j ^ (-(1 / 2 : ℝ)) * |x - airyZero 1| :=
        mul_le_mul_of_nonneg_left hx_a1 (by positivity)

end FormalResearch.ModularBootstrap.Rigidity
