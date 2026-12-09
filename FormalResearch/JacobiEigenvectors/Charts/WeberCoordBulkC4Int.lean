module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkC4Jets
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkTurn

/-!
# Paper J, Phase III P2a: jet families under scaled parametric integrals

`JetFam.integral`: if `f p` is a jet family on an open interval `Jo`, then
`s ↦ ∫_0^1 t^e f p (a p + t^d s) dt` is a jet family on an open interval `Jx` (the Hadamard quotient
`qHadamard` and the function `Rfun` of `eq:smo-SWC.15` are of this form), of the same order, with
`k`-th derivative `∫ t^{e + d k} f^{(k)} (a + t^d s) dt`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory

/-- Differentiation under the integral sign on `[0, 1]` for a jointly continuous integrand with
jointly continuous derivative. -/
lemma hasDerivAt_param_integral {F F' : ℝ → ℝ → ℝ} {u : Set ℝ} (hu : IsOpen u)
    (hF : ContinuousOn (fun w : ℝ × ℝ => F w.1 w.2) (u ×ˢ Icc (0 : ℝ) 1))
    (hF' : ContinuousOn (fun w : ℝ × ℝ => F' w.1 w.2) (u ×ˢ Icc (0 : ℝ) 1))
    (hd : ∀ x ∈ u, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun y => F y t) (F' x t) x) {x : ℝ} (hx : x ∈ u) :
    HasDerivAt (fun y => ∫ t in (0 : ℝ)..1, F y t) (∫ t in (0 : ℝ)..1, F' x t) x := by
  have hu01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hfd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := volume)
    (f := F) (x₀ := x) (u := u) (hu.mem_nhds hx) (a := 0) (b := 1)
    (by rw [hu01]; exact hF)
    (fun t ht y hy => by rw [hu01] at ht; exact (hd y hy t ht).differentiableAt.differentiableWithinAt)
    (by
      rw [hu01]
      have hrw : ∀ w ∈ u ×ˢ Icc (0 : ℝ) 1, fderiv ℝ (fun y => F y w.2) w.1 =
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F' w.1 w.2) := fun w hw =>
        (hd w.1 hw.1 w.2 hw.2).hasFDerivAt.fderiv
      refine ContinuousOn.congr ?_ hrw
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hF')
  have hd1 := hfd.hasDerivAt
  convert hd1 using 1
  have hint : IntervalIntegrable (fun t => fderiv ℝ (fun y => F y t) x) volume 0 1 := by
    have : ContinuousOn (fun t => fderiv ℝ (fun y => F y t) x) (Icc 0 1) := by
      have hrw : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (fun y => F y t) x =
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F' x t) := fun t ht =>
        (hd x hx t ht).hasFDerivAt.fderiv
      refine ContinuousOn.congr ?_ hrw
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
        (hF'.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx, ht⟩))
    exact this.intervalIntegrable_of_Icc zero_le_one
  rw [ContinuousLinearMap.intervalIntegral_apply hint]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [hu01] at ht
  show F' x t = (fderiv ℝ (fun y => F y t) x) 1
  rw [(hd x hx t ht).hasFDerivAt.fderiv]
  simp

variable {Q : Type*} [TopologicalSpace Q]

private lemma path_mem_Ico {α β a s t : ℝ} {d : ℕ} (ha : a ∈ Ico α β) (hs : s ∈ Ico α β)
    (ht : t ∈ Icc (0 : ℝ) 1) : a + t ^ d * (s - a) ∈ Ico α β := by
  have htd : t ^ d ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg ht.1 d, pow_le_one₀ ht.1 ht.2⟩
  have := (convex_Ico α β).add_smul_sub_mem ha hs htd
  simpa [smul_eq_mul] using this

/-- Jet families are stable under the scaled parametric integral
`s ↦ ∫_0^1 t^e f p (a p + t^d (s - a p)) dt` on a half-open interval `[α, β)` (`d ≥ 1`, `a p ∈ [α, β)`). -/
lemma JetFam.integral {S : Set Q} {α β : ℝ} (_hαβ : α < β)
    {a : Q → ℝ} (ha : ContinuousOn a S) (haJ : ∀ p ∈ S, a p ∈ Ico α β) {d : ℕ} (hd : 1 ≤ d) :
    ∀ (n e : ℕ) {f : Q → ℝ → ℝ}, JetFam S (Ico α β) n f →
      JetFam S (Ico α β) n (fun p s => ∫ t in (0 : ℝ)..1, t ^ e * f p (a p + t ^ d * (s - a p))) := by
  have hJ : UniqueDiffOn ℝ (Ico α β) := uniqueDiffOn_Ico α β
  intro n
  induction n with
  | zero =>
    intro e f hf
    have hcont : ∀ p ∈ S, ContinuousOn
        (fun s => ∫ t in (0 : ℝ)..1, t ^ e * f p (a p + t ^ d * (s - a p))) (Ico α β) := by
      intro p hp
      refine continuousOn_integral_Icc_of_continuousOn zero_le_one
        (H := fun s t => t ^ e * f p (a p + t ^ d * (s - a p))) ?_
      have hfp : ContinuousOn (f p) (Ico α β) := contDiffOn_zero.mp (hf.1 p hp)
      have hm : ContinuousOn (fun w : ℝ × ℝ => a p + w.2 ^ d * (w.1 - a p)) (Ico α β ×ˢ Icc 0 1) := by
        fun_prop
      exact ((continuous_snd.pow e).continuousOn).mul
        (hfp.comp hm (fun w hw => path_mem_Ico (haJ p hp) hw.1 hw.2))
    refine ⟨fun p hp => contDiffOn_zero.mpr (hcont p hp), fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this
    simp only [iteratedDerivWithin_zero]
    refine continuousOn_integral_Icc_of_continuousOn zero_le_one
      (H := fun (w : Q × ℝ) t => t ^ e * f w.1 (a w.1 + t ^ d * (w.2 - a w.1))) ?_
    have hg : ContinuousOn (fun w : (Q × ℝ) × ℝ => (w.1.1, a w.1.1 + w.2 ^ d * (w.1.2 - a w.1.1)))
        ((S ×ˢ Ico α β) ×ˢ Icc (0 : ℝ) 1) := by
      have haa : ContinuousOn (fun w : (Q × ℝ) × ℝ => a w.1.1) ((S ×ˢ Ico α β) ×ˢ Icc (0 : ℝ) 1) :=
        ha.comp (continuous_fst.comp continuous_fst).continuousOn
          (fun (w : (Q × ℝ) × ℝ) (hw : w ∈ (S ×ˢ Ico α β) ×ˢ Icc (0 : ℝ) 1) => hw.1.1)
      refine ContinuousOn.prodMk (continuous_fst.comp continuous_fst).continuousOn ?_
      exact haa.add (((continuous_snd.pow d).continuousOn).mul
        (((continuous_snd.comp continuous_fst).continuousOn).sub haa))
    exact ((continuous_snd.pow e).continuousOn).mul
      (hf.cont.comp hg (fun w hw => ⟨hw.1.1, path_mem_Ico (haJ w.1.1 hw.1.1) hw.1.2 hw.2⟩))
  | succ n ih =>
    intro e f hf
    have hdf := hf.deriv hJ
    -- interior derivative
    have hint : ∀ p ∈ S, ∀ s ∈ Ioo α β,
        HasDerivAt (fun y => ∫ t in (0 : ℝ)..1, t ^ e * f p (a p + t ^ d * (y - a p)))
          (∫ t in (0 : ℝ)..1, t ^ (e + d) * derivWithin (f p) (Ico α β) (a p + t ^ d * (s - a p))) s := by
      intro p hp s hs
      have hfp : ContinuousOn (f p) (Ico α β) := (hf.1 p hp).continuousOn
      have hfp' : ContinuousOn (derivWithin (f p) (Ico α β)) (Ico α β) := (hdf.1 p hp).continuousOn
      have hsub : Ioo α β ⊆ Ico α β := Ioo_subset_Ico_self
      refine hasDerivAt_param_integral (F := fun y t => t ^ e * f p (a p + t ^ d * (y - a p)))
        (F' := fun y t => t ^ (e + d) * derivWithin (f p) (Ico α β) (a p + t ^ d * (y - a p)))
        isOpen_Ioo ?_ ?_ ?_ hs
      · have hm : ContinuousOn (fun w : ℝ × ℝ => a p + w.2 ^ d * (w.1 - a p)) (Ioo α β ×ˢ Icc 0 1) := by
          fun_prop
        exact ((continuous_snd.pow e).continuousOn).mul
          (hfp.comp hm (fun w hw => path_mem_Ico (haJ p hp) (hsub hw.1) hw.2))
      · have hm : ContinuousOn (fun w : ℝ × ℝ => a p + w.2 ^ d * (w.1 - a p)) (Ioo α β ×ˢ Icc 0 1) := by
          fun_prop
        exact ((continuous_snd.pow (e + d)).continuousOn).mul
          (hfp'.comp hm (fun w hw => path_mem_Ico (haJ p hp) (hsub hw.1) hw.2))
      · intro x hx t ht
        rcases ht.1.eq_or_lt with h0 | hpos
        · -- `t = 0`: the integrand is constant in `y`
          subst h0
          have h1 : (fun y : ℝ => (0 : ℝ) ^ e * f p (a p + (0 : ℝ) ^ d * (y - a p))) =
              fun _ => (0 : ℝ) ^ e * f p (a p) := by
            ext y; simp [zero_pow (by omega : d ≠ 0)]
          have h2 : (0 : ℝ) ^ (e + d) = 0 := zero_pow (by omega)
          simp only [h1, h2, zero_mul]
          exact hasDerivAt_const x _
        · have hz : a p + t ^ d * (x - a p) ∈ Ioo α β := by
            have hap := haJ p hp
            have htd : 0 < t ^ d := pow_pos hpos d
            have htd1 : t ^ d ≤ 1 := pow_le_one₀ ht.1 ht.2
            refine ⟨?_, ?_⟩
            · nlinarith only [hap.1, hx.1, htd, htd1]
            · nlinarith only [hap.2, hx.2, htd, htd1]
          have hfd : HasDerivAt (f p) (derivWithin (f p) (Ico α β) (a p + t ^ d * (x - a p)))
              (a p + t ^ d * (x - a p)) := by
            have hmem : Ico α β ∈ 𝓝 (a p + t ^ d * (x - a p)) := Ico_mem_nhds hz.1 hz.2
            have := ((hf.differentiableOn hp) _ (hsub hz)).differentiableAt hmem
            rw [derivWithin_of_mem_nhds hmem]; exact this.hasDerivAt
          have hlin : HasDerivAt (fun y : ℝ => a p + t ^ d * (y - a p)) (t ^ d) x := by
            simpa using (((hasDerivAt_id x).sub_const (a p)).const_mul (t ^ d)).const_add (a p)
          exact ((hfd.comp x hlin).const_mul (t ^ e)).congr_deriv (by ring)
    have hH0 := (ih e (hf.mono_order (Nat.le_succ n)))
    have hIH := ih (e + d) hdf
    -- derivative within the half-open interval, including the left endpoint
    have hwithin : ∀ p ∈ S, ∀ s ∈ Ico α β,
        HasDerivWithinAt (fun y => ∫ t in (0 : ℝ)..1, t ^ e * f p (a p + t ^ d * (y - a p)))
          (∫ t in (0 : ℝ)..1, t ^ (e + d) * derivWithin (f p) (Ico α β) (a p + t ^ d * (s - a p)))
          (Ico α β) s := by
      intro p hp s hs
      rcases hs.1.eq_or_lt with h0 | hlt
      · subst h0
        have hlim : Tendsto (fun x => _root_.deriv (fun y => ∫ t in (0 : ℝ)..1, t ^ e * f p (a p + t ^ d * (y - a p))) x)
            (𝓝[>] α) (𝓝 (∫ t in (0 : ℝ)..1, t ^ (e + d) * derivWithin (f p) (Ico α β) (a p + t ^ d * (α - a p)))) := by
          have hc : ContinuousWithinAt (fun w : ℝ => ∫ t in (0 : ℝ)..1, t ^ (e + d) *
              derivWithin (f p) (Ico α β) (a p + t ^ d * (w - a p))) (Ico α β) α := by
            have := (hIH.1 p hp).continuousOn
            exact this α ⟨le_rfl, hs.2⟩
          have hle : 𝓝[>] α ≤ 𝓝[Ico α β] α :=
            nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hs.2) Ioo_subset_Ico_self)
          refine (hc.tendsto.mono_left hle).congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hs.2] with x hx
          exact ((hint p hp x hx).deriv).symm
        have := hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo α β)
          (fun x hx => (hint p hp x hx).differentiableAt.differentiableWithinAt)
          (by
            have hcont : ContinuousOn (fun y => ∫ t in (0 : ℝ)..1, t ^ e * f p (a p + t ^ d * (y - a p))) (Ico α β) :=
              (hH0.1 p hp).continuousOn
            exact (hcont α ⟨le_rfl, hs.2⟩).mono Ioo_subset_Ico_self)
          (Ioo_mem_nhdsGT hs.2) hlim
        exact this.mono Ico_subset_Ici_self
      · exact (hint p hp s ⟨hlt, hs.2⟩).hasDerivWithinAt
    refine JetFam.of_deriv hJ hH0.cont
      (fun p hp s hs => (hwithin p hp s hs).differentiableWithinAt) ?_
    refine hIH.congr fun p hp s hs => ?_
    exact ((hwithin p hp s hs).derivWithin (hJ s hs)).symm

end FormalResearch.JacobiEigenvectors.Charts
