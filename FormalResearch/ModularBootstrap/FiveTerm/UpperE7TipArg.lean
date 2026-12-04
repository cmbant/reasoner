module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Window
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartPsi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6SmallK

/-!
# FIVE-U package E7, part 41: the Airy argument at the tip, and finite fibres of `σ̂`

* `airyArg_xiStar_le`: `|κ σ̂(ξ_*)| ≤ 1` for large `c` (`τ̂(ξ_*) = O(1/c)` by the tip chart, `c λ → ∞`).  So `-κ σ̂(ξ_*)` is
  not an Airy zero and not `a_1 - d`: the exact splitting of `E7.5` applies at `x = ξ_*`.
* `finite_fiber_of_strictMonoOn`, `sum_Icc_two_eq_range`: bookkeeping for the exceptional set and the pair sum.

Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap

lemma finite_fiber_of_strictMonoOn {f : ℝ → ℝ} {S : Set ℝ} (hf : StrictMonoOn f S) (v : ℝ) :
    {x | x ∈ S ∧ f x = v}.Finite :=
  Set.Subsingleton.finite fun _ hx _ hy => hf.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)

lemma sum_Icc_two_eq_range (f : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 2 (2 * N), f k = ∑ j ∈ Finset.range (2 * N - 1), f (j + 2) := by
  have h : Finset.Icc 2 (2 * N) = Finset.Ico 2 (2 * N + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h, Finset.sum_Ico_eq_sum_range]
  have h2 : 2 * N + 1 - 2 = 2 * N - 1 := by omega
  rw [h2]
  exact Finset.sum_congr rfl fun j _ => by rw [add_comm]

/-- `|τ̂(ξ_*)| ≤ B/c`. -/
lemma tauHat_xiStar_le (P : CutoffParams) : ∃ B c1 : ℝ, 0 < B ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    |tauHat P c xiStar| ≤ B / c := by
  obtain ⟨B, c1, hB, hc1, h⟩ := UpperE6.tauHat_tip_chart P
  obtain ⟨τ0, M, hτ0, hM, hψ⟩ := psiDelta_near_zero
  refine ⟨B, max c1 ((21 * P.Kδ) ^ 2 + 1), hB, le_trans hc1 (le_max_left _ _), fun c hc => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hcK : (21 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hKd := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_pos_of_pos (by linarith : 0 < 21 * P.Kδ)]
  have hδ0 := delta_pos P hc1'
  have hδ4 : delta P c < 1 / 4 := delta_lt_quarter P (by nlinarith [sq_nonneg (21 * P.Kδ), sq_nonneg (16 * P.Kδ)])
  obtain ⟨hcont, -⟩ := hψ (delta P c) hδ0 hδ4
  have hτ : ContinuousAt langerTau xiStar := hasDerivAt_langerTau_xiStar.continuousAt
  have hpsi : ContinuousAt (psiDelta (delta P c)) (langerTau xiStar) := by
    rw [langerTau_xiStar]
    exact hcont.continuousAt (Ioi_mem_nhds (by linarith))
  have hct : ContinuousAt (tauHat P c) xiStar := by
    unfold tauHat
    exact hτ.add (continuousAt_const.mul (hpsi.comp hτ))
  obtain ⟨T1, T2, hT⟩ := h c hcc1
  have h1 : ∀ᶠ x in 𝓝[>] xiStar, |tauHat P c x - langerTau x| ≤ B * c⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT (show xiStar < xiStar + 1 by linarith)] with x hx
    exact (hT x hx.1 hx.2.le).2.2.2.2
  have hlim : Tendsto (fun x => |tauHat P c x - langerTau x|) (𝓝[>] xiStar)
      (𝓝 (|tauHat P c xiStar - langerTau xiStar|)) :=
    ((hct.sub hτ).abs).tendsto.mono_left nhdsWithin_le_nhds
  have := le_of_tendsto hlim h1
  rw [langerTau_xiStar, sub_zero] at this
  rwa [div_eq_mul_inv]

/-- `(c λ)³ = c / k_tip²`, hence `c λ ≥ K` once `c ≥ K³ k_tip²`. -/
lemma c_mul_lam_ge {K c : ℝ} (_hK : 0 ≤ K) (hc0 : 0 < c) (hc : K ^ 3 * kTip ^ 2 ≤ c) : K ≤ c * lam c := by
  have hk := kTip_pos
  have hl : 0 < lam c := lam_pos' hc0
  have h := UpperE6.lam_cube hc0
  have e : (c * lam c) ^ 3 * kTip ^ 2 = c := by
    calc (c * lam c) ^ 3 * kTip ^ 2 = c * ((kTip * c) ^ 2 * lam c ^ 3) := by ring
      _ = c := by rw [h]; ring
  by_contra hlt
  push Not at hlt
  have h3 : (c * lam c) ^ 3 < K ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  nlinarith [mul_lt_mul_of_pos_right h3 (by positivity : 0 < kTip ^ 2)]

/-- `|κ σ̂(ξ_*)| ≤ 1` for large `c`. -/
lemma airyArg_xiStar_le (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    |kappaComb * sigmaHat P c xiStar| ≤ 1 := by
  obtain ⟨B, c1, hB, hc1, h⟩ := tauHat_xiStar_le P
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  refine ⟨max c1 ((kappaComb * B) ^ 3 * kTip ^ 2 + 1), le_trans hc1 (le_max_left _ _), fun c hc => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hc2 : (kappaComb * B) ^ 3 * kTip ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hl : 0 < lam c := lam_pos' hc0
  have hge := c_mul_lam_ge (K := kappaComb * B) (by positivity) hc0 (by linarith)
  have ht := h c hc1'
  unfold sigmaHat
  rw [abs_mul, abs_of_pos hκ, abs_div, abs_of_pos hl, ← mul_div_assoc, div_le_one hl]
  calc kappaComb * |tauHat P c xiStar| ≤ kappaComb * (B / c) := by gcongr
    _ = kappaComb * B / c := by ring
    _ ≤ lam c := by rw [div_le_iff₀ hc0]; nlinarith only [hge]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.airyArg_xiStar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyArg_xiStar_le

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `|τ̂(ξ_*)| ≤ B/c`. -/
lemma tauHat_xiStar_leOf (D : OuterTipDatum) (P : CutoffParams) : ∃ B c1 : ℝ, 0 < B ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    |tauHatOf D P c xiStar| ≤ B / c := by
  obtain ⟨B, c1, hB, hc1, h⟩ := UpperE6.tauHatOf_tip_chart D P
  obtain ⟨τ0, M, hτ0, hM, hψ⟩ := psiDeltaOf_near_zero D (UpperE0.e0Of D)
  refine ⟨B, max c1 ((21 * P.Kδ) ^ 2 + 1), hB, le_trans hc1 (le_max_left _ _), fun c hc => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hcK : (21 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hKd := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_pos_of_pos (by linarith : 0 < 21 * P.Kδ)]
  have hδ0 := delta_pos P hc1'
  have hδ4 : delta P c < 1 / 4 := delta_lt_quarter P (by nlinarith [sq_nonneg (21 * P.Kδ), sq_nonneg (16 * P.Kδ)])
  obtain ⟨hcont, -⟩ := hψ (delta P c) hδ0 hδ4
  have hτ : ContinuousAt langerTau xiStar := hasDerivAt_langerTau_xiStar.continuousAt
  have hpsi : ContinuousAt (UpperE0.psiDeltaOf D (delta P c)) (langerTau xiStar) := by
    rw [langerTau_xiStar]
    exact hcont.continuousAt (Ioi_mem_nhds (by linarith))
  have hct : ContinuousAt (tauHatOf D P c) xiStar := by
    unfold tauHatOf
    exact hτ.add (continuousAt_const.mul (hpsi.comp hτ))
  obtain ⟨T1, T2, hT⟩ := h c hcc1
  have h1 : ∀ᶠ x in 𝓝[>] xiStar, |tauHatOf D P c x - langerTau x| ≤ B * c⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT (show xiStar < xiStar + 1 by linarith)] with x hx
    exact (hT x hx.1 hx.2.le).2.2.2.2
  have hlim : Tendsto (fun x => |tauHatOf D P c x - langerTau x|) (𝓝[>] xiStar)
      (𝓝 (|tauHatOf D P c xiStar - langerTau xiStar|)) :=
    ((hct.sub hτ).abs).tendsto.mono_left nhdsWithin_le_nhds
  have := le_of_tendsto hlim h1
  rw [langerTau_xiStar, sub_zero] at this
  rwa [div_eq_mul_inv]


/-- `|κ σ̂(ξ_*)| ≤ 1` for large `c`. -/
lemma airyArg_xiStar_leOf (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    |kappaComb * sigmaHatOf D P c xiStar| ≤ 1 := by
  obtain ⟨B, c1, hB, hc1, h⟩ := tauHat_xiStar_leOf D P
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  refine ⟨max c1 ((kappaComb * B) ^ 3 * kTip ^ 2 + 1), le_trans hc1 (le_max_left _ _), fun c hc => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hc2 : (kappaComb * B) ^ 3 * kTip ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hl : 0 < lam c := lam_pos' hc0
  have hge := c_mul_lam_ge (K := kappaComb * B) (by positivity) hc0 (by linarith)
  have ht := h c hc1'
  unfold sigmaHatOf
  rw [abs_mul, abs_of_pos hκ, abs_div, abs_of_pos hl, ← mul_div_assoc, div_le_one hl]
  calc kappaComb * |tauHatOf D P c xiStar| ≤ kappaComb * (B / c) := by gcongr
    _ = kappaComb * B / c := by ring
    _ ≤ lam c := by rw [div_le_iff₀ hc0]; nlinarith only [hge]




end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
