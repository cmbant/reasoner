module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2JointCF
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWT

/-!
# Paper J, Milestone M2: `JointCF` smoothness of `α^p * g(μ, α, t, √α)` and `wtObs` decomposition

1. `JointCF_halfPiece`: for any `k : ℕ`, `p ≥ k + 1`, and `JointCF P (U ×ˢ V) k g`, the piecewise
   function `halfPiece p g μ q := if 0 < q.1 then q.1 ^ p • g μ (q, √q.1) else 0` is `JointCF P U k`
   (proved by a clean induction on `k` via `JointCF_succ_iff`).
2. `taylorRemAtZero_eq_integral`: integral remainder formula for `taylorRemAtZero f R q y`
   (`y ^ q * ∫ s in 0..1, ((1 - s) ^ (q - 1) / (q - 1)!) * iteratedDeriv q f (s * y) ds`).
3. `wtObs_split_pow5`: decomposes `-(α / 2) * wtObs 3 R 8 (-g) α` into its smooth polynomial part
   plus `if 0 < α then α ^ 5 * G(α, √α) else 0` with `G` an explicit double integral of `iteratedDeriv 8 g`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology MeasureTheory FormalResearch.JacobiEigenvectors.Charts

section HalfPiece

variable {Par : Type*} [TopologicalSpace Par]

/-- Piecewise function `q ↦ q.1 ^ p • g μ (q, √q.1)` for `q.1 > 0` and `0` for `q.1 ≤ 0`. -/
def halfPiece {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℝ) (g : Par → ((ℝ × ℝ) × ℝ) → F) (μ : Par) (q : ℝ × ℝ) : F :=
  if 0 < q.1 then q.1 ^ p • g μ (q, Real.sqrt q.1) else 0

/-- Joint continuity of `halfPiece p g` on `P ×ˢ U` whenever `0 < p` and `g` is continuous on `P ×ˢ (U ×ˢ V)`. -/
lemma halfPiece_continuousOn {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Set Par} {U : Set (ℝ × ℝ)} {V : Set ℝ}
    (_hU : IsOpen U) (_hV : IsOpen V) (h0V : (0 : ℝ) ∈ V)
    (hsqrt : ∀ q ∈ U, 0 < q.1 → Real.sqrt q.1 ∈ V)
    {p : ℝ} (hp : 0 < p) {g : Par → ((ℝ × ℝ) × ℝ) → F}
    (hg : ContinuousOn (fun r : Par × ((ℝ × ℝ) × ℝ) => g r.1 r.2) (P ×ˢ (U ×ˢ V))) :
    ContinuousOn (fun r : Par × (ℝ × ℝ) => halfPiece p g r.1 r.2) (P ×ˢ U) := by
  rintro ⟨μ₀, q₀⟩ ⟨hμ₀, hq₀⟩
  rcases lt_trichotomy 0 q₀.1 with hpos | hzero | hneg
  · -- Open region `q.1 > 0`
    have hmem_open : {r : Par × (ℝ × ℝ) | 0 < r.2.1} ∈ 𝓝 (μ₀, q₀) :=
      (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds hpos
    have hcomp : ContinuousWithinAt (fun r : Par × (ℝ × ℝ) => r.2.1 ^ p • g r.1 (r.2, Real.sqrt r.2.1))
        (P ×ˢ U) (μ₀, q₀) := by
      have hrp : ContinuousAt (fun r : Par × (ℝ × ℝ) => r.2.1 ^ p) (μ₀, q₀) :=
        (Real.continuousAt_rpow_const q₀.1 p (Or.inl hpos.ne')).tendsto.comp
          (continuous_fst.comp continuous_snd).continuousAt.tendsto
      have harg_t : Tendsto (fun r : Par × (ℝ × ℝ) => (r.1, (r.2, Real.sqrt r.2.1)))
          (𝓝[P ×ˢ U] (μ₀, q₀)) (𝓝[P ×ˢ (U ×ˢ V)] (μ₀, (q₀, Real.sqrt q₀.1))) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(continuousAt_fst.prodMk (continuousAt_snd.prodMk
          (Real.continuous_sqrt.comp (continuous_fst.comp continuous_snd)).continuousAt)).tendsto.mono_left
            nhdsWithin_le_nhds, ?_⟩
        filter_upwards [nhdsWithin_le_nhds hmem_open, self_mem_nhdsWithin] with r hr_pos hr_mem
        exact ⟨hr_mem.1, hr_mem.2, hsqrt r.2 hr_mem.2 hr_pos⟩
      have hg_at : ContinuousWithinAt (fun r : Par × (ℝ × ℝ) => g r.1 (r.2, Real.sqrt r.2.1))
          (P ×ˢ U) (μ₀, q₀) :=
        (hg (μ₀, (q₀, Real.sqrt q₀.1)) ⟨hμ₀, hq₀, hsqrt q₀ hq₀ hpos⟩).tendsto.comp harg_t
      exact hrp.continuousWithinAt.smul hg_at
    refine hcomp.congr_of_eventuallyEq ?_ (by simp [halfPiece, hpos])
    filter_upwards [nhdsWithin_le_nhds hmem_open] with r hr_pos
    simp [halfPiece, hr_pos]
  · -- Boundary `q₀.1 = 0`: `halfPiece` tends to `0` since `g` is locally bounded and `q.1^p → 0`
    rw [ContinuousWithinAt, show halfPiece p g μ₀ q₀ = 0 by simp [halfPiece, ← hzero]]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hg0 : ContinuousWithinAt (fun r : Par × ((ℝ × ℝ) × ℝ) => g r.1 r.2)
        (P ×ˢ (U ×ˢ V)) (μ₀, (q₀, 0)) := hg _ ⟨hμ₀, hq₀, h0V⟩
    have hbd_ev : ∀ᶠ r in 𝓝[P ×ˢ (U ×ˢ V)] (μ₀, (q₀, 0)),
        ‖g r.1 r.2‖ ≤ ‖g μ₀ (q₀, 0)‖ + 1 := by
      have h1 := (Metric.tendsto_nhds.mp hg0) 1 one_pos
      filter_upwards [h1] with r hr
      rw [dist_eq_norm] at hr
      have := norm_sub_norm_le (g r.1 r.2) (g μ₀ (q₀, 0))
      linarith
    set M : ℝ := ‖g μ₀ (q₀, 0)‖ + 1
    have hM_pos : 0 < M := by positivity
    have harg_t : Tendsto (fun r : Par × (ℝ × ℝ) => (r.1, (r.2, Real.sqrt r.2.1)))
        (𝓝[P ×ˢ U] (μ₀, q₀)) (𝓝[P ×ˢ (U ×ˢ V)] (μ₀, (q₀, 0))) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hsq0 : Real.sqrt q₀.1 = 0 := by rw [← hzero, Real.sqrt_zero]
        have h1 : ContinuousAt (fun r : Par × (ℝ × ℝ) => (r.1, (r.2, Real.sqrt r.2.1))) (μ₀, q₀) :=
          continuousAt_fst.prodMk (continuousAt_snd.prodMk
            (Real.continuous_sqrt.comp (continuous_fst.comp continuous_snd)).continuousAt)
        simpa only [hsq0] using h1.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        refine ⟨hr.1, hr.2, ?_⟩
        by_cases hrp : 0 < r.2.1
        · exact hsqrt r.2 hr.2 hrp
        · rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hrp)]; exact h0V
    have hg_bd : ∀ᶠ r in 𝓝[P ×ˢ U] (μ₀, q₀), ‖g r.1 (r.2, Real.sqrt r.2.1)‖ ≤ M :=
      harg_t.eventually hbd_ev
    have hrp_t : Tendsto (fun r : Par × (ℝ × ℝ) => r.2.1 ^ p) (𝓝[P ×ˢ U] (μ₀, q₀)) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ p) (𝓝 0) (𝓝 0) := by
        simpa only [Real.zero_rpow hp.ne'] using (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
      have h2 : ContinuousAt (fun r : Par × (ℝ × ℝ) => r.2.1) (μ₀, q₀) :=
        (continuous_fst.comp continuous_snd).continuousAt
      have h3 : Tendsto (fun r : Par × (ℝ × ℝ) => r.2.1) (𝓝 (μ₀, q₀)) (𝓝 0) := by
        simpa only [← hzero] using h2.tendsto
      exact (h1.comp h3).mono_left nhdsWithin_le_nhds
    have hrp_sm : ∀ᶠ r in 𝓝[P ×ˢ U] (μ₀, q₀), |r.2.1 ^ p| < ε / M := by
      have h1 := (Metric.tendsto_nhds.mp hrp_t) (ε / M) (div_pos hε hM_pos)
      filter_upwards [h1] with r hr
      simpa only [Real.dist_eq, sub_zero] using hr
    filter_upwards [hg_bd, hrp_sm] with r hgb hrps
    rw [dist_zero_right]
    dsimp only [halfPiece]
    split_ifs with hrp
    · rw [norm_smul, Real.norm_eq_abs]
      calc |r.2.1 ^ p| * ‖g r.1 (r.2, Real.sqrt r.2.1)‖
          ≤ |r.2.1 ^ p| * M := mul_le_mul_of_nonneg_left hgb (abs_nonneg _)
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hrps hM_pos
        _ = ε := div_mul_cancel₀ ε hM_pos.ne'
    · simpa only [norm_zero] using hε
  · -- Open region `q.1 < 0`
    have hmem_open : {r : Par × (ℝ × ℝ) | r.2.1 < 0} ∈ 𝓝 (μ₀, q₀) :=
      (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).mem_nhds hneg
    refine (continuousWithinAt_const (b := (0 : F))).congr_of_eventuallyEq ?_ (by simp [halfPiece, not_lt.mpr hneg.le])
    filter_upwards [nhdsWithin_le_nhds hmem_open] with r hr_neg
    simp [halfPiece, not_lt.mpr hr_neg.le]

/-- `HasFDerivAt` of `halfPiece p g μ` everywhere on `U` when `2 ≤ p` and `g` is `JointCF P (U ×ˢ V) 1`. -/
lemma halfPiece_hasFDerivAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Set Par} {U : Set (ℝ × ℝ)} {V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (h0V : (0 : ℝ) ∈ V)
    (hsqrt : ∀ q ∈ U, 0 < q.1 → Real.sqrt q.1 ∈ V)
    {p : ℝ} (hp : 2 ≤ p) {g : Par → ((ℝ × ℝ) × ℝ) → F}
    (hg : JointCF P (U ×ˢ V) 1 g) {μ : Par} (hμ : μ ∈ P) {q : ℝ × ℝ} (hq : q ∈ U) :
    let fst : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let inl : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ
    let smR : F →L[ℝ] ((ℝ × ℝ) →L[ℝ] F) := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) F) fst
    let post : (((ℝ × ℝ) × ℝ) →L[ℝ] F) →L[ℝ] ((ℝ × ℝ) →L[ℝ] F) :=
      (ContinuousLinearMap.compL ℝ (ℝ × ℝ) ((ℝ × ℝ) × ℝ) F).flip inl
    let evW : (((ℝ × ℝ) × ℝ) →L[ℝ] F) →L[ℝ] F :=
      ContinuousLinearMap.apply ℝ F ((0, 0), (1 : ℝ))
    HasFDerivAt (halfPiece p g μ)
      (p • halfPiece (p - 1) (fun ν r => smR (g ν r)) μ q +
        halfPiece p (fun ν r => post (fderiv ℝ (g ν) r)) μ q +
        (1 / 2 : ℝ) • halfPiece (p - 1 / 2) (fun ν r => smR (evW (fderiv ℝ (g ν) r))) μ q) q := by
  intro fst inl smR post evW
  have hUV : IsOpen (U ×ˢ V) := hU.prod hV
  rcases lt_trichotomy 0 q.1 with hpos | hzero | hneg
  · -- `q.1 > 0`: standard product + chain rule
    have hopen : {r : ℝ × ℝ | 0 < r.1} ∈ 𝓝 q := (isOpen_lt continuous_const continuous_fst).mem_nhds hpos
    have hpow : HasFDerivAt (fun r : ℝ × ℝ => r.1 ^ p) ((p * q.1 ^ (p - 1)) • fst) q := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ p) (p * q.1 ^ (p - 1)) q.1 :=
        Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
      exact h1.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ))
    have hsq : HasFDerivAt (fun r : ℝ × ℝ => Real.sqrt r.1) ((2 * Real.sqrt q.1)⁻¹ • fst) q := by
      have h1 : HasDerivAt Real.sqrt (2 * Real.sqrt q.1)⁻¹ q.1 := by
        simpa only [one_div] using Real.hasDerivAt_sqrt hpos.ne'
      exact h1.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ))
    have hg_d : HasFDerivAt (g μ) (fderiv ℝ (g μ) (q, Real.sqrt q.1)) (q, Real.sqrt q.1) :=
      (((hg.1 μ hμ).contDiffAt (hUV.mem_nhds ⟨hq, hsqrt q hq hpos⟩)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp : HasFDerivAt (fun r : ℝ × ℝ => g μ (r, Real.sqrt r.1))
        ((fderiv ℝ (g μ) (q, Real.sqrt q.1)).comp ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod ((2 * Real.sqrt q.1)⁻¹ • fst))) q :=
      hg_d.comp q ((hasFDerivAt_id q).prodMk hsq)
    have htot := hpow.smul hcomp
    have hev : halfPiece p g μ =ᶠ[𝓝 q] fun r => r.1 ^ p • g μ (r, Real.sqrt r.1) := by
      filter_upwards [hopen] with r hr; simp [halfPiece, hr]
    refine (htot.congr_of_eventuallyEq hev).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    have hsmR : ∀ x : F, smR x v = v.1 • x := fun _ => rfl
    simp only [halfPiece, hpos, ↓reduceIte, add_apply, smul_apply, hsmR,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fst, inl, post, evW, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    have hsplit : fderiv ℝ (g μ) (q, Real.sqrt q.1) (v, (2 * Real.sqrt q.1)⁻¹ * v.1) =
        fderiv ℝ (g μ) (q, Real.sqrt q.1) (v, 0) +
          ((2 * Real.sqrt q.1)⁻¹ * v.1) • fderiv ℝ (g μ) (q, Real.sqrt q.1) ((0, 0), 1) := by
      have hv : (v, (2 * Real.sqrt q.1)⁻¹ * v.1) = (v, (0 : ℝ)) + ((2 * Real.sqrt q.1)⁻¹ * v.1) • ((0, 0), (1 : ℝ)) := by
        ext <;> simp
      rw [hv, map_add, map_smul]
    rw [hsplit, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    have hrp_half : q.1 ^ p * (2 * Real.sqrt q.1)⁻¹ = (1 / 2 : ℝ) * q.1 ^ (p - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, mul_inv, ← mul_assoc, mul_comm (q.1 ^ p), mul_assoc, ← Real.rpow_neg hpos.le,
        ← Real.rpow_add hpos, sub_eq_add_neg]; ring
    have hterm2 : (q.1 ^ p * ((2 * Real.sqrt q.1)⁻¹ * v.1)) • fderiv ℝ (g μ) (q, Real.sqrt q.1) ((0, 0), 1) =
        ((1 / 2 : ℝ) * q.1 ^ (p - 1 / 2) * v.1) • fderiv ℝ (g μ) (q, Real.sqrt q.1) ((0, 0), 1) := by
      congr 1; rw [← mul_assoc, hrp_half]
    rw [hterm2]
    dsimp only [ContinuousLinearMap.inl_apply]
    abel
  · -- `q.1 = 0`: `halfPiece p g μ` is `o(‖h‖)` since `p ≥ 2`
    have hrhs0 : (p • halfPiece (p - 1) (fun ν r => smR (g ν r)) μ q +
        halfPiece p (fun ν r => post (fderiv ℝ (g ν) r)) μ q +
        (1 / 2 : ℝ) • halfPiece (p - 1 / 2) (fun ν r => smR (evW (fderiv ℝ (g ν) r))) μ q) = 0 := by
      simp [halfPiece, ← hzero]
    rw [hrhs0, hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hg_c : ContinuousAt (fun r : ℝ × ℝ => g μ (r, Real.sqrt r.1)) q := by
      have hsq0 : Real.sqrt q.1 = 0 := by rw [← hzero, Real.sqrt_zero]
      have h1 : ContinuousAt (g μ) (q, Real.sqrt q.1) := by
        rw [hsq0]; exact ((hg.1 μ hμ).contDiffAt (hUV.mem_nhds ⟨hq, h0V⟩)).continuousAt
      have h2 : ContinuousAt (fun r : ℝ × ℝ => (r, Real.sqrt r.1)) q :=
        continuousAt_id.prodMk (Real.continuous_sqrt.comp continuous_fst).continuousAt
      exact h1.comp (f := fun r : ℝ × ℝ => (r, Real.sqrt r.1)) h2
    have hbd_ev : ∀ᶠ h in 𝓝 (0 : ℝ × ℝ), ‖g μ (q + h, Real.sqrt (q + h).1)‖ ≤ ‖g μ (q, Real.sqrt q.1)‖ + 1 := by
      have h1 : Tendsto (fun h : ℝ × ℝ => g μ (q + h, Real.sqrt (q + h).1)) (𝓝 0) (𝓝 (g μ (q, Real.sqrt q.1))) := by
        have hadd : Tendsto (fun h : ℝ × ℝ => q + h) (𝓝 (0 : ℝ × ℝ)) (𝓝 q) := by
          simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := q) (f := 𝓝 (0 : ℝ × ℝ))).add
            (tendsto_id (x := 𝓝 (0 : ℝ × ℝ)))
        exact hg_c.tendsto.comp hadd
      filter_upwards [(Metric.tendsto_nhds.mp h1) 1 one_pos] with h hh
      rw [dist_eq_norm] at hh
      have := norm_sub_norm_le (g μ (q + h, Real.sqrt (q + h).1)) (g μ (q, Real.sqrt q.1))
      linarith
    set M : ℝ := ‖g μ (q, Real.sqrt q.1)‖ + 1
    have hM_pos : 0 < M := by positivity
    set δ : ℝ := min 1 (c / M)
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hc hM_pos)
    filter_upwards [hbd_ev, Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ_pos] with h hgb hball
    rw [Metric.mem_ball, dist_zero_right] at hball
    have h0_val : halfPiece p g μ q = 0 := by simp [halfPiece, ← hzero]
    rw [h0_val, sub_zero, zero_apply, sub_zero]
    dsimp only [halfPiece]
    split_ifs with hpos
    · have hh1 : (q + h).1 = h.1 := by simp [← hzero]
      rw [hh1] at hpos hgb ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos p)]
      have hle_n : h.1 ≤ ‖h‖ := by simpa only [Real.norm_eq_abs, abs_of_pos hpos] using norm_fst_le h
      have hle_1 : ‖h‖ ≤ 1 := hball.le.trans (min_le_left _ _)
      have hle_cM : ‖h‖ ≤ c / M := hball.le.trans (min_le_right _ _)
      have hp_le : h.1 ^ p ≤ ‖h‖ ^ (2 : ℝ) := by
        calc h.1 ^ p ≤ ‖h‖ ^ p := Real.rpow_le_rpow hpos.le hle_n (by linarith)
          _ ≤ ‖h‖ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le hpos hle_n) hle_1 hp
      have hsq_eq : ‖h‖ ^ (2 : ℝ) = ‖h‖ * ‖h‖ := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      calc h.1 ^ p * ‖g μ (q + h, Real.sqrt h.1)‖
          ≤ (‖h‖ * ‖h‖) * M := mul_le_mul (hsq_eq ▸ hp_le) hgb (norm_nonneg _) (by positivity)
        _ ≤ (c / M * ‖h‖) * M := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hle_cM (norm_nonneg h)) hM_pos.le
        _ = c * ‖h‖ := by field_simp [hM_pos.ne']
    · simp only [norm_zero]; exact mul_nonneg hc.le (norm_nonneg h)
  · -- `q.1 < 0`: identically `0` on a neighbourhood
    have hopen : {r : ℝ × ℝ | r.1 < 0} ∈ 𝓝 q := (isOpen_lt continuous_fst continuous_const).mem_nhds hneg
    have hev : halfPiece p g μ =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [hopen] with r hr; simp [halfPiece, not_lt.mpr hr.le]
    have hrhs0 : (p • halfPiece (p - 1) (fun ν r => smR (g ν r)) μ q +
        halfPiece p (fun ν r => post (fderiv ℝ (g ν) r)) μ q +
        (1 / 2 : ℝ) • halfPiece (p - 1 / 2) (fun ν r => smR (evW (fderiv ℝ (g ν) r))) μ q) = 0 := by
      simp [halfPiece, not_lt.mpr hneg.le]
    rw [hrhs0]
    exact (hasFDerivAt_const (0 : F) q).congr_of_eventuallyEq hev

/-- **Main piecewise smoothness lemma**: for `k : ℕ` and `k + 1 ≤ p`, `halfPiece p g` is `JointCF P U k`. -/
theorem JointCF_halfPiece {P : Set Par} {U : Set (ℝ × ℝ)} {V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (h0V : (0 : ℝ) ∈ V)
    (hsqrt : ∀ q ∈ U, 0 < q.1 → Real.sqrt q.1 ∈ V) :
    ∀ (k : ℕ) {p : ℝ}, (k : ℝ) + 1 ≤ p →
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Par → ((ℝ × ℝ) × ℝ) → F},
        JointCF P (U ×ˢ V) k g → JointCF P U k (halfPiece p g) := by
  intro k
  induction k with
  | zero =>
    intro p hp F _ _ g hg
    exact JointCF.zero_iff.mpr (halfPiece_continuousOn hU hV h0V hsqrt (by linarith) hg.continuousOn)
  | succ k ih =>
    intro p hp F _ _ g hg
    have hp2 : 2 ≤ p := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast at hp; linarith
    have hp_pos : 0 < p := by linarith
    have hUV : IsOpen (U ×ˢ V) := hU.prod hV
    let fst : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let inl : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ
    let smR : F →L[ℝ] ((ℝ × ℝ) →L[ℝ] F) := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) F) fst
    let post : (((ℝ × ℝ) × ℝ) →L[ℝ] F) →L[ℝ] ((ℝ × ℝ) →L[ℝ] F) :=
      (ContinuousLinearMap.compL ℝ (ℝ × ℝ) ((ℝ × ℝ) × ℝ) F).flip inl
    let evW : (((ℝ × ℝ) × ℝ) →L[ℝ] F) →L[ℝ] F :=
      ContinuousLinearMap.apply ℝ F ((0, 0), (1 : ℝ))
    have hg1 : JointCF P (U ×ˢ V) 1 g := hg.of_le (Nat.succ_le_succ (Nat.zero_le k))
    have hg_k : JointCF P (U ×ˢ V) k g := hg.of_le (Nat.le_succ k)
    have hfd_k : JointCF P (U ×ˢ V) k (fun μ r => fderiv ℝ (g μ) r) := hg.fderivMap hUV
    have h1 : JointCF P U k (halfPiece (p - 1) (fun ν r => smR (g ν r))) :=
      ih (by push_cast at hp; linarith) (hg_k.clm_apply hUV smR)
    have h2 : JointCF P U k (halfPiece p (fun ν r => post (fderiv ℝ (g ν) r))) :=
      ih (by push_cast at hp; linarith) (hfd_k.clm_apply hUV post)
    have h3 : JointCF P U k (halfPiece (p - 1 / 2) (fun ν r => smR (evW (fderiv ℝ (g ν) r)))) :=
      ih (by push_cast at hp; linarith) ((hfd_k.clm_apply hUV evW).clm_apply hUV smR)
    have hsum : JointCF P U k (fun μ q =>
        p • halfPiece (p - 1) (fun ν r => smR (g ν r)) μ q +
        halfPiece p (fun ν r => post (fderiv ℝ (g ν) r)) μ q +
        (1 / 2 : ℝ) • halfPiece (p - 1 / 2) (fun ν r => smR (evW (fderiv ℝ (g ν) r))) μ q) :=
      (((JointCF.const hU k (continuousOn_const (c := p))).smul hU h1).add hU h2).add hU
        ((JointCF.const hU k (continuousOn_const (c := (1 / 2 : ℝ)))).smul hU h3)
    rw [JointCF_succ_iff hU]
    refine ⟨halfPiece_continuousOn hU hV h0V hsqrt hp_pos hg.continuousOn,
      fun μ hμ q hq => (halfPiece_hasFDerivAt hU hV h0V hsqrt hp2 hg1 hμ hq).differentiableAt,
      hsum.congr hU fun μ hμ q hq => (halfPiece_hasFDerivAt hU hV h0V hsqrt hp2 hg1 hμ hq).fderiv⟩

end HalfPiece

section WtObsSplit

/-- Integral remainder formula for Taylor's theorem at `0` on an open interval `Ioo (-R) R`. -/
lemma taylorRem_eq_integral {R : ℝ} (_hR : 0 < R) :
    ∀ (q : ℕ) {f : ℝ → ℝ}, 1 ≤ q → ContDiffOn ℝ q f (Ioo (-R) R) →
      ∀ y ∈ Ioo (-R) R,
        f y - ∑ j ∈ Finset.range q, (iteratedDeriv j f 0 / (Nat.factorial j : ℝ)) * y ^ j =
          y ^ q * ∫ s in (0 : ℝ)..1, ((1 - s) ^ (q - 1) / (Nat.factorial (q - 1) : ℝ)) *
            iteratedDeriv q f (s * y) := by
  intro q
  induction q with
  | zero => intro _ hq; omega
  | succ q ih =>
    intro f _ hf y hy
    have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, s * y ∈ Ioo (-R) R := fun s hs =>
      ⟨by nlinarith [hs.1, hs.2, hy.1, hy.2], by nlinarith [hs.1, hs.2, hy.1, hy.2]⟩
    rcases q with _ | q
    · -- `q + 1 = 1`: FTC directly
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, iteratedDeriv_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_zero, mul_one, pow_one, Nat.sub_self, one_mul, iteratedDeriv_one]
      have hfd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => f (t * y)) (deriv f (s * y) * y) s := by
        intro s hs
        have hf1 : ContDiffAt ℝ 1 f (s * y) := hf.contDiffAt (isOpen_Ioo.mem_nhds (hmaps s hs))
        simpa only [Function.comp_def, id_eq, one_mul] using
          (hf1.differentiableAt one_ne_zero).hasDerivAt.comp s ((hasDerivAt_id s).mul_const y)
      have hcont : ContinuousOn (fun s => deriv f (s * y) * y) (Icc 0 1) := by
        have hdc : ContinuousOn (deriv f) (Ioo (-R) R) :=
          hf.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
        exact (hdc.comp (continuousOn_id.mul continuousOn_const) hmaps).mul continuousOn_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (fun s hs => hfd s (by rwa [uIcc_of_le zero_le_one] at hs))
        (hcont.intervalIntegrable_of_Icc zero_le_one)
      simp only [one_mul, zero_mul] at hftc
      rw [← hftc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ => by ring
    · -- Inductive step `q + 2`: integration by parts on `ih` at `q + 1`
      have hprev := ih (Nat.succ_pos q) (hf.of_le (by exact_mod_cast Nat.le_succ (q + 1))) y hy
      rw [Finset.sum_range_succ, sub_add_eq_sub_sub, hprev]
      simp only [Nat.add_sub_cancel]
      -- Show `y^(q+1) * ∫ (1-s)^q / q! * f^{(q+1)}(sy) - (f^{(q+1)}(0)/(q+1)!) y^(q+1) = y^(q+2) * ∫ (1-s)^(q+1)/(q+1)! * f^{(q+2)}(sy)`
      let F : ℝ → ℝ := fun s =>
        -((1 - s) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ)) * iteratedDeriv (q + 1) f (s * y)
      have hcd_q1 : ContDiffOn ℝ 1 (iteratedDeriv (q + 1) f) (Ioo (-R) R) := by
        have hstep : ∀ (m : ℕ), m ≤ q + 1 →
            ContDiffOn ℝ ((q + 2 - m : ℕ) : WithTop ℕ∞) (iteratedDeriv m f) (Ioo (-R) R) := by
          intro m
          induction m with
          | zero =>
            intro _
            have hcast : ((q + 2 - 0 : ℕ) : WithTop ℕ∞) = ((q + 1 + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
            rw [hcast]; simpa [iteratedDeriv_zero] using hf
          | succ m ihm =>
            intro hm
            have hprev_m := ihm (Nat.le_of_succ_le hm)
            have hcast : ((q + 2 - m : ℕ) : WithTop ℕ∞) = ((q + 2 - (m + 1) : ℕ) : WithTop ℕ∞) + 1 := by
              norm_cast; omega
            rw [hcast] at hprev_m
            have hd := hprev_m.deriv_of_isOpen isOpen_Ioo (m := ((q + 2 - (m + 1) : ℕ) : WithTop ℕ∞)) le_rfl
            exact hd.congr fun z _ => (iteratedDeriv_succ (f := f) (n := m)).symm ▸ rfl
        simpa using hstep (q + 1) le_rfl
      have hF_d : ∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivAt F
            (((1 - s) ^ q / (Nat.factorial q : ℝ)) * iteratedDeriv (q + 1) f (s * y) -
              ((1 - s) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ)) * (iteratedDeriv (q + 2) f (s * y) * y)) s := by
        intro s hs
        have h1 : HasDerivAt (fun t => -((1 - t) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ)))
            ((1 - s) ^ q / (Nat.factorial q : ℝ)) s := by
          have hd := (((hasDerivAt_id s).const_sub (1 : ℝ)).pow (q + 1)).div_const (Nat.factorial (q + 1) : ℝ) |>.neg
          refine hd.congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul]
          simp only [id_eq, Nat.add_sub_cancel]
          have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hfq : (Nat.factorial q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
          field_simp [hq1, hfq]
        have h2 : HasDerivAt (fun t => iteratedDeriv (q + 1) f (t * y))
            (iteratedDeriv (q + 2) f (s * y) * y) s := by
          have hd := ((hcd_q1.contDiffAt (isOpen_Ioo.mem_nhds (hmaps s hs))).differentiableAt one_ne_zero).hasDerivAt
          rw [← iteratedDeriv_succ] at hd
          simpa only [Function.comp_def, id_eq, one_mul] using hd.comp s ((hasDerivAt_id s).mul_const y)
        exact (h1.mul h2).congr_deriv (by ring)
      have hcont_q1 : ContinuousOn (iteratedDeriv (q + 1) f) (Ioo (-R) R) := hcd_q1.continuousOn
      have hcont_q2 : ContinuousOn (iteratedDeriv (q + 2) f) (Ioo (-R) R) := by
        have h1 := hcd_q1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
        exact h1.congr fun z _ => (iteratedDeriv_succ (f := f) (n := q + 1)).symm ▸ rfl
      have hint1 : IntervalIntegrable (fun s => ((1 - s) ^ q / (Nat.factorial q : ℝ)) *
          iteratedDeriv (q + 1) f (s * y)) volume 0 1 :=
        (((continuousOn_const.sub continuousOn_id).pow q |>.div_const _).mul
          (hcont_q1.comp (continuousOn_id.mul continuousOn_const) hmaps)).intervalIntegrable_of_Icc zero_le_one
      have hint2 : IntervalIntegrable (fun s => ((1 - s) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ)) *
          (iteratedDeriv (q + 2) f (s * y) * y)) volume 0 1 :=
        (((continuousOn_const.sub continuousOn_id).pow (q + 1) |>.div_const _).mul
          ((hcont_q2.comp (continuousOn_id.mul continuousOn_const) hmaps).mul continuousOn_const)).intervalIntegrable_of_Icc zero_le_one
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (fun s hs => hF_d s (by rwa [uIcc_of_le zero_le_one] at hs)) (hint1.sub hint2)
      rw [intervalIntegral.integral_sub hint1 hint2] at hftc
      have hF1 : F 1 = 0 := by simp [F]
      have hF0 : F 0 = -(iteratedDeriv (q + 1) f 0 / (Nat.factorial (q + 1) : ℝ)) := by simp [F]; ring
      rw [hF1, hF0, zero_sub, neg_neg] at hftc
      have hI2 : ∫ s in (0 : ℝ)..1, ((1 - s) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ)) *
          (iteratedDeriv (q + 2) f (s * y) * y) =
          y * ∫ s in (0 : ℝ)..1, ((1 - s) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ)) *
            iteratedDeriv (q + 2) f (s * y) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ => by ring
      rw [hI2] at hftc
      have hkey : ∫ s in (0 : ℝ)..1, ((1 - s) ^ q / (Nat.factorial q : ℝ)) * iteratedDeriv (q + 1) f (s * y) =
          iteratedDeriv (q + 1) f 0 / (Nat.factorial (q + 1) : ℝ) +
            y * ∫ s in (0 : ℝ)..1, ((1 - s) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ)) *
              iteratedDeriv (q + 2) f (s * y) := by linarith
      rw [hkey]
      ring

/-- Exact value `wtNorm 3 = π / 2`. -/
lemma wtNorm_three : wtNorm 3 = Real.pi / 2 := by
  unfold wtNorm
  have hpow : (fun θ : ℝ => Real.sin θ ^ ((3 : ℝ) - 1)) = fun θ => Real.sin θ ^ 2 := by
    funext θ; rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow, integral_sin_sq]
  simp [Real.sin_zero, Real.sin_pi]

/-- Exact decomposition of `-(α / 2) * wtObs 3 R 8 (-g) α` into its smooth polynomial part plus
`α^5 * (double integral of iteratedDeriv 8 g)` for `α > 0` (and `0` for `α ≤ 0`), valid whenever
`g` is `C^8` on `Ioo (-R0) R0` for some `0 < R0 ≤ R` with `α < R0^2`. -/
theorem wtObs_split_pow5 {R R0 : ℝ} (hR0 : 0 < R0) (hR0R : R0 ≤ R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 8 g (Ioo (-R0) R0)) {α : ℝ} (hα : α < R0 ^ 2) :
    -(α / 2) * wtObs 3 R 8 (fun y => -g y) α =
      (α / 2) * (∑ j ∈ Finset.range 8, (iteratedDeriv j g 0 / (Nat.factorial j : ℝ)) * wtPolyC 3 j α) +
        if 0 < α then
          α ^ 5 * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
            Real.sin θ ^ 2 * Real.cos θ ^ 8 *
              ∫ s in (0 : ℝ)..1, ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ)) *
                iteratedDeriv 8 g (s * (Real.sqrt α * Real.cos θ)))
        else 0 := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-R0) R0 := ⟨by linarith, hR0⟩
  have hsub : Ioo (-R0) R0 ⊆ Icc (-R) R := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hIcc_eq : ∀ j : ℕ, ∀ z ∈ Ioo (-R0) R0, iteratedDerivWithin j g (Icc (-R) R) z = iteratedDeriv j g z := by
    intro j
    induction j with
    | zero => intro z _; simp [iteratedDerivWithin_zero, iteratedDeriv_zero]
    | succ j ih =>
      intro z hz
      rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
      have hev : iteratedDerivWithin j g (Icc (-R) R) =ᶠ[𝓝 z] iteratedDeriv j g :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) ih
      rw [derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz) hsub)]
      exact hev.deriv_eq
  have hid_eq : ∀ j : ℕ, iteratedDerivWithin j (fun y => -g y) (Icc (-R) R) 0 = -iteratedDeriv j g 0 := by
    intro j
    rw [iteratedDerivWithin_fun_neg, hIcc_eq j 0 h0_mem]
  unfold wtObs
  have hpoly : -(α / 2) * ∑ j ∈ Finset.range 8,
      (iteratedDerivWithin j (fun y => -g y) (Icc (-R) R) 0 / (Nat.factorial j : ℝ)) * wtPolyC 3 j α =
      (α / 2) * ∑ j ∈ Finset.range 8, (iteratedDeriv j g 0 / (Nat.factorial j : ℝ)) * wtPolyC 3 j α := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hid_eq j]; ring
  rw [mul_add, hpoly]
  congr 1
  unfold wtObsR
  split_ifs with hαp
  · unfold wtMean
    rw [wtNorm_three]
    have hsq_lt : Real.sqrt α < R0 := (Real.sqrt_lt' hR0).mpr hα
    have hrem : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        Real.sin θ ^ ((3 : ℝ) - 1) * taylorRemAtZero (fun y => -g y) R 8 (Real.sqrt α * Real.cos θ) =
          -(α ^ 4 * (Real.sin θ ^ 2 * Real.cos θ ^ 8 *
            ∫ s in (0 : ℝ)..1, ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ)) *
              iteratedDeriv 8 g (s * (Real.sqrt α * Real.cos θ)))) := by
      intro θ _
      have hy_oo : Real.sqrt α * Real.cos θ ∈ Ioo (-R0) R0 := by
        have hc := Real.abs_cos_le_one θ
        have habs : |Real.sqrt α * Real.cos θ| < R0 := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          nlinarith [Real.sqrt_nonneg α, hsq_lt]
        exact abs_lt.mp habs
      have htr : taylorRemAtZero (fun y => -g y) R 8 (Real.sqrt α * Real.cos θ) =
          -(g (Real.sqrt α * Real.cos θ) - ∑ j ∈ Finset.range 8,
            (iteratedDeriv j g 0 / (Nat.factorial j : ℝ)) * (Real.sqrt α * Real.cos θ) ^ j) := by
        unfold taylorRemAtZero taylorPolyAtZero
        have hsum : ∑ j ∈ Finset.range 8,
            (iteratedDerivWithin j (fun y => -g y) (Icc (-R) R) 0 / (Nat.factorial j : ℝ)) *
              (Real.sqrt α * Real.cos θ) ^ j =
            -∑ j ∈ Finset.range 8, (iteratedDeriv j g 0 / (Nat.factorial j : ℝ)) *
              (Real.sqrt α * Real.cos θ) ^ j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hid_eq j]; ring
        rw [hsum]; ring
      rw [htr, taylorRem_eq_integral hR0 8 (by norm_num) hg _ hy_oo]
      have hpow2 : Real.sin θ ^ ((3 : ℝ) - 1) = Real.sin θ ^ 2 := by
        rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hpow8 : (Real.sqrt α * Real.cos θ) ^ 8 = α ^ 4 * Real.cos θ ^ 8 := by
        rw [mul_pow, show (Real.sqrt α) ^ 8 = ((Real.sqrt α) ^ 2) ^ 4 by ring, Real.sq_sqrt hαp.le]
      rw [hpow2, hpow8]
      simp only [Nat.reduceSub]
      ring
    rw [intervalIntegral.integral_congr hrem, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    set I : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.cos θ ^ 8 *
      ∫ s in (0 : ℝ)..1, ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ)) *
        iteratedDeriv 8 g (s * (Real.sqrt α * Real.cos θ))
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  · ring

end WtObsSplit

end FormalResearch.JacobiEigenvectors.TheoremA

end
