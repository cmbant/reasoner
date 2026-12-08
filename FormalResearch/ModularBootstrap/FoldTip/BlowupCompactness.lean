module

public import FormalResearch.ModularBootstrap.FoldTip.SlitAveraging
public import FormalResearch.ModularBootstrap.FoldTip.TailsAndSlope
public import FormalResearch.ModularBootstrap.Blowup.PropositionT
public import FormalResearch.Analysis.QualCompact
public import FormalResearch.SignUncertainty.ShellLaplaceBase

/-!
# Blowup Compactness (`ft:L2`)

Proves Lemma 2 (`ft:L2`) of Theorem FT (`ft:FT`) of Paper I
(`CFT/sign_uncertainty/paper/fold_tip_universality.tex`, with effective parameter `c̃ = c → ∞`)
from `FoldTipMeasurable`, `FTH1`, and `FTH2`, reusing `Blowup.montel_exhaustion_entire`
(`FormalResearch/ModularBootstrap/Blowup/PropositionT.lean`) for diagonal Montel extraction:

* `ftExtPsi`: piecewise-linear extension of `ch.PsiT S c g` outside `[-A_c'², A_c'²]` preserving
  integrability, `‖·‖₁ = 1`, `∫ = S.mass c g`, left-ray nonnegativity, and right-tail tightness.
* `ft_L2`: **Lemma 2 (`ft:L2`)** (blowup compactness into `InAiryClass`, with `qual_compact_real`
  equality-case `L¹` convergence on the full chart interval `[-A_c², A_c²]`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set Asymptotics

namespace FormalResearch.ModularBootstrap.FoldTip

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.Analysis

/-! ### Piecewise-linear extended chart density `ftExtPsi` -/

section ExtendedDensity

/-- Piecewise-linear extension of `ch.PsiT S c g` from `[-A', A']` (where `A' = discRadius a0' c`)
to all of `ℝ` with unit Jacobian onto `(0, ∞)` outside `[-A', A']`. -/
noncomputable def ftExtPsi (S : FoldTipSetting) (ch : FTChart S.scale) (a0' c : ℝ) (g : S.Comp)
    (u : ℝ) : ℝ :=
  let A' := discRadius a0' c
  let xMin := c * (ch.xic c (A' : ℂ)).re
  let xMax := c * (ch.xic c ((-A' : ℝ) : ℂ)).re
  if u < -A' then S.Psi c g (xMax + (-A' - u))
  else if u ≤ A' then ch.PsiT S c g u
  else if u < A' + xMin then S.Psi c g (xMin - (u - A'))
  else 0

lemma ftExtPsi_eq_PsiT {S : FoldTipSetting} {ch : FTChart S.scale} {a0' c : ℝ} {g : S.Comp}
    {u : ℝ} (hu : |u| ≤ discRadius a0' c) :
    ftExtPsi S ch a0' c g u = ch.PsiT S c g u := by
  have ⟨h1, h2⟩ := abs_le.mp hu
  unfold ftExtPsi
  simp only [not_lt.mpr h1, h2, ↓reduceIte]

private lemma setIntegral_comp_sub_left_Iio (φ : ℝ → ℝ) (a b : ℝ) :
    ∫ u in Iio b, φ (a - u) = ∫ x in Ioi (a - b), φ x := by
  have hpre : (fun u : ℝ => a - u) ⁻¹' Ioi (a - b) = Iio b := by
    ext u; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith only [h]
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi, ← hpre]
  have hind : (fun u => ((fun u => a - u) ⁻¹' Ioi (a - b)).indicator (fun u => φ (a - u)) u) =
      fun u => (Ioi (a - b)).indicator φ (a - u) := by
    ext u; rfl
  rw [hind, integral_sub_left_eq_self]

private lemma setIntegral_comp_sub_left_Ioo (φ : ℝ → ℝ) (a b d : ℝ) :
    ∫ u in Ioo b d, φ (a - u) = ∫ x in Ioo (a - d) (a - b), φ x := by
  have hpre : (fun u : ℝ => a - u) ⁻¹' Ioo (a - d) (a - b) = Ioo b d := by
    ext u; simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith only [h2], by linarith only [h1]⟩
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo, ← hpre]
  have hind : (fun u => ((fun u => a - u) ⁻¹' Ioo (a - d) (a - b)).indicator (fun u => φ (a - u)) u) =
      fun u => (Ioo (a - d) (a - b)).indicator φ (a - u) := by
    ext u; rfl
  rw [hind, integral_sub_left_eq_self]

private lemma integrableOn_comp_sub_left {φ : ℝ → ℝ} {s : Set ℝ} {a : ℝ} (hs : MeasurableSet s)
    (hφ : IntegrableOn φ s) :
    IntegrableOn (fun u => φ (a - u)) ((fun u => a - u) ⁻¹' s) := by
  have hcomp : Integrable (fun u => s.indicator φ (a - u)) :=
    ((integrable_indicator_iff hs).mpr hφ).comp_sub_left a
  have heq : (fun u => s.indicator φ (a - u)) = ((fun u => a - u) ⁻¹' s).indicator (fun u => φ (a - u)) := by
    ext u; rfl
  rw [heq] at hcomp
  exact (integrable_indicator_iff (hs.preimage (continuous_const.sub continuous_id).measurable)).mp hcomp

private lemma ft_PsiT_integrableOn {S : FoldTipSetting} {ch : FTChart S.scale} {a0' c a b : ℝ}
    (hc : 0 < c)
    (hdisc : closedBall (0 : ℂ) (discRadius a0' c) ⊆ ch.uc c '' ball (S.scale.slope : ℂ) ch.r0)
    (hab : a ≤ b) (ha : -discRadius a0' c ≤ a) (hb : b ≤ discRadius a0' c)
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Icc (c * (ch.xic c (b : ℂ)).re) (c * (ch.xic c (a : ℂ)).re))) :
    IntegrableOn (fun u : ℝ => φ (c * (ch.xic c (u : ℂ)).re) * (c * ‖deriv (ch.xic c) (u : ℂ)‖))
      (Icc a b) := by
  obtain ⟨hprops, hanti⟩ := ch.xic_real_properties hc hdisc
  let f : ℝ → ℝ := fun u => c * (ch.xic c (u : ℂ)).re
  let f' : ℝ → ℝ := fun u => c * (deriv (ch.xic c) (u : ℂ)).re
  have hsubI : Icc a b ⊆ Icc (-discRadius a0' c) (discRadius a0' c) := Icc_subset_Icc ha hb
  have hderiv : ∀ u ∈ Icc a b, HasDerivWithinAt f (f' u) (Icc a b) u :=
    fun u hu => ((hprops u (abs_le.mpr (hsubI hu))).2.2.1.const_mul c).hasDerivWithinAt
  have hanti_f : StrictAntiOn f (Icc a b) := fun x hx y hy hxy =>
    mul_lt_mul_of_pos_left (hanti (hsubI hx) (hsubI hy) hxy) hc
  have himg : f '' Icc a b = Icc (f b) (f a) := by
    have hcont : ContinuousOn f (Icc a b) := fun u hu => (hderiv u hu).continuousWithinAt
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨if h : u = b then h ▸ le_rfl else (hanti_f hu ⟨hab, le_rfl⟩ (lt_of_le_of_ne hu.2 h)).le,
        if h : a = u then h ▸ le_rfl else (hanti_f ⟨le_rfl, hab⟩ hu (lt_of_le_of_ne hu.1 h)).le⟩
    · intro x hx
      exact isPreconnected_Icc.intermediate_value ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩ hcont hx
  have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hderiv hanti_f.injOn φ).mp
    (himg ▸ hφ)
  refine h1.congr_fun (fun u hu => ?_) measurableSet_Icc
  have habs : |u| ≤ discRadius a0' c := abs_le.mpr (hsubI hu)
  have hneg := (hprops u habs).2.2.2.2.1
  have hnorm := (hprops u habs).2.2.2.2.2
  dsimp only [f, f', smul_eq_mul]
  rw [abs_mul, abs_of_pos hc, abs_of_neg hneg, ← hnorm, mul_comm]

/-- Core integral properties of `ftExtPsi`: integrability, `∫ ftExtPsi = S.mass`, `∫ |ftExtPsi| = 1`,
and `∫_{Iio (-A')} |ftExtPsi| = ∫_{Ioi xMax} |S.Psi|`. -/
lemma ftExtPsi_properties {S : FoldTipSetting} {ch : FTChart S.scale} {a0' c T : ℝ} {g : S.Comp}
    (hc : 0 < c) (hcMin : S.cMin ≤ c) (ha0' : 0 < a0')
    (hdisc : closedBall (0 : ℂ) (discRadius a0' c) ⊆ ch.uc c '' ball (S.scale.slope : ℂ) ch.r0)
    (hxMin_pos : 0 < c * (ch.xic c ((discRadius a0' c : ℝ) : ℂ)).re)
    (hf : S.feasible c T g) (hPsi_int : IntegrableOn (S.Psi c g) (Ioi 0)) :
    Integrable (ftExtPsi S ch a0' c g) ∧
    (∫ u : ℝ, ftExtPsi S ch a0' c g u) = S.mass c g ∧
    (∫ u : ℝ, |ftExtPsi S ch a0' c g u|) = 1 ∧
    (∫ u in Iio (-discRadius a0' c), |ftExtPsi S ch a0' c g u|) =
      ∫ x in Ioi (c * (ch.xic c ((-discRadius a0' c : ℝ) : ℂ)).re), |S.Psi c g x| := by
  let A' := discRadius a0' c
  have hA'_pos : 0 < A' := by unfold A' discRadius; positivity
  let xMin := c * (ch.xic c (A' : ℂ)).re
  let xMax := c * (ch.xic c ((-A' : ℝ) : ℂ)).re
  have hanti := (ch.xic_real_properties hc hdisc).2
  have hx_lt : xMin < xMax :=
    mul_lt_mul_of_pos_left (hanti ⟨le_rfl, by linarith only [hA'_pos]⟩
      ⟨by linarith only [hA'_pos], le_rfl⟩ (by linarith only [hA'_pos])) hc
  have hpiece : ∀ (φ : ℝ → ℝ) (hφ_int : IntegrableOn φ (Ioi 0))
      (F : ℝ → ℝ)
      (hF1 : ∀ u ∈ Iio (-A'), F u = φ (xMax + (-A' - u)))
      (hF2 : ∀ u ∈ Icc (-A') A', F u = φ (c * (ch.xic c (u : ℂ)).re) * (c * ‖deriv (ch.xic c) (u : ℂ)‖))
      (hF3 : ∀ u ∈ Ioo A' (A' + xMin), F u = φ (xMin - (u - A')))
      (hF4 : ∀ u ∈ Ici (A' + xMin), F u = 0),
      Integrable F ∧ (∫ u : ℝ, F u) = (∫ x in Ioi (0 : ℝ), φ x) ∧
        (∫ u in Iio (-A'), F u) = ∫ x in Ioi xMax, φ x := by
    intro φ hφ_int F hF1 hF2 hF3 hF4
    have hI1_int : IntegrableOn F (Iio (-A')) := by
      have hsub : Ioi xMax ⊆ Ioi (0 : ℝ) := fun x hx => lt_trans hxMin_pos (lt_trans hx_lt hx)
      have hpre : (fun u : ℝ => (xMax - A') - u) ⁻¹' Ioi xMax = Iio (-A') := by
        ext u; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith only [h]
      have h0 := hpre ▸ integrableOn_comp_sub_left measurableSet_Ioi (hφ_int.mono_set hsub) (a := xMax - A')
      exact h0.congr_fun (fun u hu => by
        dsimp only
        have harg : xMax - A' - u = xMax + (-A' - u) := by ring
        rw [hF1 u hu, harg]) measurableSet_Iio
    have hI2_int : IntegrableOn F (Icc (-A') A') := by
      have hsub : Icc xMin xMax ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hxMin_pos hx.1
      have h0 := ft_PsiT_integrableOn hc hdisc (by linarith only [hA'_pos]) le_rfl le_rfl (hφ_int.mono_set hsub)
      exact h0.congr_fun (fun u hu => (hF2 u hu).symm) measurableSet_Icc
    have hI3_int : IntegrableOn F (Ioo A' (A' + xMin)) := by
      have hsub : Ioo (0 : ℝ) xMin ⊆ Ioi (0 : ℝ) := fun _ hx => hx.1
      have hpre : (fun u : ℝ => (xMin + A') - u) ⁻¹' Ioo (0 : ℝ) xMin = Ioo A' (A' + xMin) := by
        ext u; simp only [mem_preimage, mem_Ioo]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith only [h2], by linarith only [h1]⟩
      have h0 := hpre ▸ integrableOn_comp_sub_left measurableSet_Ioo (hφ_int.mono_set hsub) (a := xMin + A')
      exact h0.congr_fun (fun u hu => by
        dsimp only
        have harg : xMin + A' - u = xMin - (u - A') := by ring
        rw [hF3 u hu, harg]) measurableSet_Ioo
    have hI4_int : IntegrableOn F (Ici (A' + xMin)) :=
      (integrableOn_zero (μ := volume) (s := Ici (A' + xMin))).congr_fun
        (fun u hu => (hF4 u hu).symm) measurableSet_Ici
    have huniv : (Iio (-A') ∪ Icc (-A') A') ∪ (Ioo A' (A' + xMin) ∪ Ici (A' + xMin)) = univ := by
      ext u; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioo, mem_Ici, mem_univ, iff_true]
      by_cases h1 : u < -A'
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : u ≤ A'
        · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
        · by_cases h3 : u < A' + xMin
          · exact Or.inr (Or.inl ⟨not_le.mp h2, h3⟩)
          · exact Or.inr (Or.inr (not_lt.mp h3))
    have hF_int : Integrable F := by
      rw [← integrableOn_univ, ← huniv]
      exact (hI1_int.union hI2_int).union (hI3_int.union hI4_int)
    have hint1 : ∫ u in Iio (-A'), F u = ∫ x in Ioi xMax, φ x := by
      have hc1 : ∫ u in Iio (-A'), F u = ∫ u in Iio (-A'), φ ((xMax - A') - u) :=
        setIntegral_congr_fun measurableSet_Iio fun u hu => by rw [hF1 u hu]; congr 1; ring
      rw [hc1]
      simpa [sub_neg_eq_add] using setIntegral_comp_sub_left_Iio φ (xMax - A') (-A')
    have hint2 : ∫ u in Icc (-A') A', F u = ∫ x in Icc xMin xMax, φ x := by
      rw [setIntegral_congr_fun measurableSet_Icc hF2]
      exact ch.integral_change_of_vars hc hdisc (by linarith only [hA'_pos]) le_rfl le_rfl φ
    have hint3 : ∫ u in Ioo A' (A' + xMin), F u = ∫ x in Ioo (0 : ℝ) xMin, φ x := by
      have hc3 : ∫ u in Ioo A' (A' + xMin), F u = ∫ u in Ioo A' (A' + xMin), φ ((xMin + A') - u) :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu => by rw [hF3 u hu]; congr 1; ring
      rw [hc3]
      have h := setIntegral_comp_sub_left_Ioo φ (xMin + A') A' (A' + xMin)
      have e1 : xMin + A' - (A' + xMin) = 0 := by ring
      have e2 : xMin + A' - A' = xMin := by ring
      rwa [e1, e2] at h
    have hint4 : ∫ u in Ici (A' + xMin), F u = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hF4
    have hsum_u : ∫ u : ℝ, F u =
        (∫ u in Iio (-A'), F u) + (∫ u in Icc (-A') A', F u) +
        ((∫ u in Ioo A' (A' + xMin), F u) + ∫ u in Ici (A' + xMin), F u) := by
      rw [← setIntegral_univ, ← huniv]
      have hd12 : Disjoint (Iio (-A')) (Icc (-A') A') :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1 h2.1
      have hd34 : Disjoint (Ioo A' (A' + xMin)) (Ici (A' + xMin)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1.2 h2
      have hd12_34 : Disjoint (Iio (-A') ∪ Icc (-A') A') (Ioo A' (A' + xMin) ∪ Ici (A' + xMin)) := by
        refine Set.disjoint_left.mpr fun x h1 h2 => ?_
        have hle : x ≤ A' := by
          rcases h1 with h | h
          · simp only [mem_Iio] at h; linarith only [h, hA'_pos]
          · exact h.2
        have hgt : A' < x := by
          rcases h2 with h | h
          · exact h.1
          · simp only [mem_Ici] at h; linarith only [h, hxMin_pos]
        linarith only [hle, hgt]
      rw [setIntegral_union hd12_34 (measurableSet_Ioo.union measurableSet_Ici)
        (hI1_int.union hI2_int) (hI3_int.union hI4_int),
        setIntegral_union hd12 measurableSet_Icc hI1_int hI2_int,
        setIntegral_union hd34 measurableSet_Ici hI3_int hI4_int]
    have hIoi_eq : Ioi (0 : ℝ) = (Ioo (0 : ℝ) xMin ∪ Icc xMin xMax) ∪ Ioi xMax := by
      ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Icc]
      constructor
      · intro hx0
        by_cases h1 : x < xMin
        · exact Or.inl (Or.inl ⟨hx0, h1⟩)
        · by_cases h2 : x ≤ xMax
          · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
          · exact Or.inr (not_le.mp h2)
      · rintro ((⟨hx0, _⟩ | ⟨h1, _⟩) | h2)
        · exact hx0
        · exact lt_of_lt_of_le hxMin_pos h1
        · exact lt_trans hxMin_pos (lt_trans hx_lt h2)
    have hsum_x : ∫ x in Ioi (0 : ℝ), φ x =
        (∫ x in Ioo (0 : ℝ) xMin, φ x) + (∫ x in Icc xMin xMax, φ x) + ∫ x in Ioi xMax, φ x := by
      have hd_a : Disjoint (Ioo (0 : ℝ) xMin) (Icc xMin xMax) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1.2 h2.1
      have hd_b : Disjoint (Ioo (0 : ℝ) xMin ∪ Icc xMin xMax) (Ioi xMax) := by
        refine Set.disjoint_left.mpr fun x h1 h2 => ?_
        have hle : x ≤ xMax := by
          rcases h1 with h | h; linarith only [h.2, hx_lt]; exact h.2
        simp only [mem_Ioi] at h2
        linarith only [hle, h2]
      have hxa : IntegrableOn φ (Ioo (0 : ℝ) xMin) := hφ_int.mono_set fun _ hx => hx.1
      have hxb : IntegrableOn φ (Icc xMin xMax) := hφ_int.mono_set fun _ hx => lt_of_lt_of_le hxMin_pos hx.1
      have hxc : IntegrableOn φ (Ioi xMax) := hφ_int.mono_set fun _ hx => lt_trans hxMin_pos (lt_trans hx_lt hx)
      rw [hIoi_eq, setIntegral_union hd_b measurableSet_Ioi (hxa.union hxb) hxc,
        setIntegral_union hd_a measurableSet_Icc hxa hxb]
    exact ⟨hF_int, by linarith only [hsum_u, hsum_x, hint1, hint2, hint3, hint4], hint1⟩
  have h1 := hpiece (S.Psi c g) hPsi_int (ftExtPsi S ch a0' c g)
    (fun u hu => by
      have hlt : u < -A' := hu
      unfold ftExtPsi; simp only [A', xMax, hlt, ↓reduceIte])
    (fun u hu => by
      have hge : ¬ u < -A' := not_lt.mpr hu.1
      have hle : u ≤ A' := hu.2
      unfold ftExtPsi FTChart.PsiT; simp only [A', hge, hle, ↓reduceIte])
    (fun u hu => by
      have h1' : ¬ u < -A' := not_lt.mpr (by linarith only [hu.1, hA'_pos])
      have h2' : ¬ u ≤ A' := not_le.mpr hu.1
      have h3' : u < A' + xMin := hu.2
      unfold ftExtPsi; simp only [A', xMin, h1', h2', h3', ↓reduceIte])
    (fun u hu => by
      have hge : A' + xMin ≤ u := hu
      have h1' : ¬ u < -A' := not_lt.mpr (by linarith only [hge, hA'_pos, hxMin_pos])
      have h2' : ¬ u ≤ A' := not_le.mpr (by linarith only [hge, hxMin_pos])
      have h3' : ¬ u < A' + xMin := not_lt.mpr hge
      unfold ftExtPsi; simp only [A', xMin, h1', h2', h3', ↓reduceIte])
  have h2 := hpiece (fun x => |S.Psi c g x|) hPsi_int.abs (fun u => |ftExtPsi S ch a0' c g u|)
    (fun u hu => by
      have hlt : u < -A' := hu
      unfold ftExtPsi; simp only [A', xMax, hlt, ↓reduceIte])
    (fun u hu => by
      have hge : ¬ u < -A' := not_lt.mpr hu.1
      have hle : u ≤ A' := hu.2
      unfold ftExtPsi FTChart.PsiT; simp only [A', hge, hle, ↓reduceIte]
      rw [abs_mul, abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))])
    (fun u hu => by
      have h1' : ¬ u < -A' := not_lt.mpr (by linarith only [hu.1, hA'_pos])
      have h2' : ¬ u ≤ A' := not_le.mpr hu.1
      have h3' : u < A' + xMin := hu.2
      unfold ftExtPsi; simp only [A', xMin, h1', h2', h3', ↓reduceIte])
    (fun u hu => by
      have hge : A' + xMin ≤ u := hu
      have h1' : ¬ u < -A' := not_lt.mpr (by linarith only [hge, hA'_pos, hxMin_pos])
      have h2' : ¬ u ≤ A' := not_le.mpr (by linarith only [hge, hxMin_pos])
      have h3' : ¬ u < A' + xMin := not_lt.mpr hge
      unfold ftExtPsi; simp only [A', xMin, h1', h2', h3', ↓reduceIte, abs_zero])
  exact ⟨h1.1, h1.2.1, h2.2.1.trans (S.integral_abs_Psi_eq_one hcMin hf), h2.2.2⟩

/-- Left-ray nonnegativity of `ftExtPsi`: if `g` is feasible at `T` and `uT ∈ [-A', A']` satisfies
`c * Re ξ_c(uT) = T`, then `ftExtPsi ≥ 0` on `(-∞, uT]`. -/
lemma ftExtPsi_nonneg_left {S : FoldTipSetting} {ch : FTChart S.scale} {a0' c T uT : ℝ} {g : S.Comp}
    (hc : 0 < c) (hcMin : S.cMin ≤ c)
    (hdisc : closedBall (0 : ℂ) (discRadius a0' c) ⊆ ch.uc c '' ball (S.scale.slope : ℂ) ch.r0)
    (hxMin_pos : 0 < c * (ch.xic c ((discRadius a0' c : ℝ) : ℂ)).re)
    (hf : S.feasible c T g) (huT_mem : |uT| ≤ discRadius a0' c)
    (huT_eq : c * (ch.xic c (uT : ℂ)).re = T) :
    ∀ u : ℝ, u ≤ uT → 0 ≤ ftExtPsi S ch a0' c g u := by
  let A' := discRadius a0' c
  have hanti := (ch.xic_real_properties hc hdisc).2
  have ⟨huT1, huT2⟩ := abs_le.mp huT_mem
  have hxMax_ge_T : T ≤ c * (ch.xic c ((-A' : ℝ) : ℂ)).re := by
    rw [← huT_eq]
    rcases huT1.eq_or_lt with heq | hlt
    · rw [← heq]
    · exact mul_le_mul_of_nonneg_left
        (hanti ⟨le_rfl, by linarith only [huT1, huT2]⟩ ⟨huT1, huT2⟩ hlt).le hc.le
  have hT_pos : 0 < T := by
    rw [← huT_eq]
    rcases huT2.eq_or_lt with heq | hlt
    · rwa [heq]
    · exact lt_trans hxMin_pos (mul_lt_mul_of_pos_left
        (hanti ⟨huT1, huT2⟩ ⟨by linarith only [huT1, huT2], le_rfl⟩ hlt) hc)
  intro u hu
  unfold ftExtPsi
  by_cases h1 : u < -A'
  · simp only [A', h1, ↓reduceIte]
    have hx_gt : T < c * (ch.xic c ((-A' : ℝ) : ℂ)).re + (-A' - u) := by linarith only [hxMax_ge_T, h1]
    exact S.Psi_nonneg_of_feasible hcMin hf (lt_trans hT_pos hx_gt) hx_gt.le
  · push Not at h1
    have hu_le_A' : u ≤ A' := hu.trans huT2
    simp only [A', not_lt.mpr h1, hu_le_A', ↓reduceIte]
    unfold FTChart.PsiT
    have hx_ge : T ≤ c * (ch.xic c (u : ℂ)).re := by
      rw [← huT_eq]
      rcases hu.eq_or_lt with heq | hlt
      · rw [heq]
      · exact mul_le_mul_of_nonneg_left (hanti ⟨h1, hu_le_A'⟩ ⟨huT1, huT2⟩ hlt).le hc.le
    exact mul_nonneg (S.Psi_nonneg_of_feasible hcMin hf (lt_of_lt_of_le hT_pos hx_ge) hx_ge)
      (mul_nonneg hc.le (norm_nonneg _))

/-- Right-tail bound for `ftExtPsi`: for `0 < b < discRadius a0' c`,
`∫ u in Ioi b, |ftExtPsi S ch a0' c g u| ≤ ∫ x in ch.tailRegion c b, |S.Psi c g x|`. -/
lemma ftExtPsi_right_tail_le {S : FoldTipSetting} {ch : FTChart S.scale} {a0' c b : ℝ} {g : S.Comp}
    (hc : 0 < c) (ha0' : 0 < a0')
    (hdisc : closedBall (0 : ℂ) (discRadius a0' c) ⊆ ch.uc c '' ball (S.scale.slope : ℂ) ch.r0)
    (hxMin_pos : 0 < c * (ch.xic c ((discRadius a0' c : ℝ) : ℂ)).re)
    (hb_pos : 0 < b) (hb_lt : b < discRadius a0' c)
    (hPsi_abs_int : IntegrableOn (fun x => |S.Psi c g x|) (Ioi 0)) :
    ∫ u in Ioi b, |ftExtPsi S ch a0' c g u| ≤ ∫ x in ch.tailRegion c b, |S.Psi c g x| := by
  let A' := discRadius a0' c
  let xMin := c * (ch.xic c (A' : ℂ)).re
  let xb := c * (ch.xic c (b : ℂ)).re
  obtain ⟨hprops, hanti⟩ := ch.xic_real_properties hc hdisc
  have hA'_pos : 0 < A' := by unfold A' discRadius; positivity
  have hx_lt : xMin < xb :=
    mul_lt_mul_of_pos_left (hanti ⟨by linarith only [hb_pos, hA'_pos], hb_lt.le⟩
      ⟨by linarith only [hA'_pos], le_rfl⟩ hb_lt) hc
  have hIoi_eq : Ioi b = (Ioc b A' ∪ Ioo A' (A' + xMin)) ∪ Ici (A' + xMin) := by
    ext u; simp only [mem_Ioi, mem_union, mem_Ioc, mem_Ioo, mem_Ici]
    constructor
    · intro hbu
      by_cases h1 : u ≤ A'
      · exact Or.inl (Or.inl ⟨hbu, h1⟩)
      · by_cases h2 : u < A' + xMin
        · exact Or.inl (Or.inr ⟨not_le.mp h1, h2⟩)
        · exact Or.inr (not_lt.mp h2)
    · rintro ((⟨h1, _⟩ | ⟨h2, _⟩) | h3)
      · exact h1
      · exact lt_trans hb_lt h2
      · linarith only [hb_lt, hxMin_pos, h3]
  have hint1 : IntegrableOn (fun u => |ftExtPsi S ch a0' c g u|) (Ioc b A') := by
    have hsub : Icc xMin xb ⊆ Ioi (0 : ℝ) := fun _ hx => lt_of_lt_of_le hxMin_pos hx.1
    have h0 := (ft_PsiT_integrableOn hc hdisc hb_lt.le (by linarith only [hb_pos, hA'_pos]) le_rfl
      (hPsi_abs_int.mono_set hsub)).mono_set Ioc_subset_Icc_self
    refine h0.congr_fun (fun u hu => ?_) measurableSet_Ioc
    rw [ftExtPsi_eq_PsiT (abs_le.mpr ⟨by linarith only [hb_pos, hA'_pos, hu.1], hu.2⟩)]
    unfold FTChart.PsiT; rw [abs_mul, abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))]
  have hint2 : IntegrableOn (fun u => |ftExtPsi S ch a0' c g u|) (Ioo A' (A' + xMin)) := by
    have hsub : Ioo (0 : ℝ) xMin ⊆ Ioi (0 : ℝ) := fun _ hx => hx.1
    have hpre : (fun u : ℝ => (xMin + A') - u) ⁻¹' Ioo (0 : ℝ) xMin = Ioo A' (A' + xMin) := by
      ext u; simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith only [h2], by linarith only [h1]⟩
    have h0 := hpre ▸ integrableOn_comp_sub_left measurableSet_Ioo (hPsi_abs_int.mono_set hsub) (a := xMin + A')
    refine h0.congr_fun (fun u hu => ?_) measurableSet_Ioo
    have h1' : ¬ u < -A' := not_lt.mpr (by linarith only [hu.1, hA'_pos])
    have h2' : ¬ u ≤ A' := not_le.mpr hu.1
    have h3' : u < A' + xMin := hu.2
    unfold ftExtPsi
    simp only [A', xMin, h1', h2', h3', ↓reduceIte]
    congr 2; ring
  have hint3 : IntegrableOn (fun u => |ftExtPsi S ch a0' c g u|) (Ici (A' + xMin)) :=
    (integrableOn_zero (μ := volume) (s := Ici (A' + xMin))).congr_fun (fun u hu => by
      have hge : A' + xMin ≤ u := hu
      have h1' : ¬ u < -A' := not_lt.mpr (by linarith only [hge, hA'_pos, hxMin_pos])
      have h2' : ¬ u ≤ A' := not_le.mpr (by linarith only [hge, hxMin_pos])
      have h3' : ¬ u < A' + xMin := not_lt.mpr hge
      unfold ftExtPsi
      simp only [A', xMin, h1', h2', h3', ↓reduceIte, abs_zero]) measurableSet_Ici
  have hv1 : ∫ u in Ioc b A', |ftExtPsi S ch a0' c g u| = ∫ x in Icc xMin xb, |S.Psi c g x| := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun u hu =>
      congrArg abs (ftExtPsi_eq_PsiT (abs_le.mpr ⟨by linarith only [hb_pos, hA'_pos, hu.1], hu.2⟩)),
      ← integral_Icc_eq_integral_Ioc]
    exact ch.integral_abs_PsiT_Icc S hc hdisc hb_lt.le (by linarith only [hb_pos, hA'_pos]) le_rfl g
  have hv2 : ∫ u in Ioo A' (A' + xMin), |ftExtPsi S ch a0' c g u| = ∫ x in Ioo (0 : ℝ) xMin, |S.Psi c g x| := by
    have hc2 : ∫ u in Ioo A' (A' + xMin), |ftExtPsi S ch a0' c g u| =
        ∫ u in Ioo A' (A' + xMin), |S.Psi c g ((xMin + A') - u)| :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu => by
        have h1' : ¬ u < -A' := not_lt.mpr (by linarith only [hu.1, hA'_pos])
        have h2' : ¬ u ≤ A' := not_le.mpr hu.1
        have h3' : u < A' + xMin := hu.2
        unfold ftExtPsi
        simp only [A', xMin, h1', h2', h3', ↓reduceIte]
        congr 2; ring
    rw [hc2]
    have h := setIntegral_comp_sub_left_Ioo (fun x => |S.Psi c g x|) (xMin + A') A' (A' + xMin)
    have e1 : xMin + A' - (A' + xMin) = 0 := by ring
    have e2 : xMin + A' - A' = xMin := by ring
    rwa [e1, e2] at h
  have hv3 : ∫ u in Ici (A' + xMin), |ftExtPsi S ch a0' c g u| = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
      have hge : A' + xMin ≤ u := hu
      have h1' : ¬ u < -A' := not_lt.mpr (by linarith only [hge, hA'_pos, hxMin_pos])
      have h2' : ¬ u ≤ A' := not_le.mpr (by linarith only [hge, hxMin_pos])
      have h3' : ¬ u < A' + xMin := not_lt.mpr hge
      unfold ftExtPsi
      simp only [A', xMin, h1', h2', h3', ↓reduceIte, abs_zero]
  have hd12 : Disjoint (Ioc b A') (Ioo A' (A' + xMin)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2.1
  have hd12_3 : Disjoint (Ioc b A' ∪ Ioo A' (A' + xMin)) (Ici (A' + xMin)) := by
    refine Set.disjoint_left.mpr fun x h1 h2 => ?_
    have hlt : x < A' + xMin := by rcases h1 with h | h; linarith only [h.2, hxMin_pos]; exact h.2
    simp only [mem_Ici] at h2
    linarith only [hlt, h2]
  have hsum : ∫ u in Ioi b, |ftExtPsi S ch a0' c g u| = ∫ x in Ioc (0 : ℝ) xb, |S.Psi c g x| := by
    rw [hIoi_eq, setIntegral_union hd12_3 measurableSet_Ici (hint1.union hint2) hint3,
      setIntegral_union hd12 measurableSet_Ioo hint1 hint2, hv1, hv2, hv3, add_zero]
    have hIoc_eq : Ioc (0 : ℝ) xb = Ioo (0 : ℝ) xMin ∪ Icc xMin xb := by
      ext x; simp only [mem_Ioc, mem_union, mem_Ioo, mem_Icc]
      constructor
      · intro ⟨h0, hle⟩; rcases lt_or_ge x xMin with h | h; exact Or.inl ⟨h0, h⟩; exact Or.inr ⟨h, hle⟩
      · rintro (⟨h0, hlt⟩ | ⟨hge, hle⟩); exact ⟨h0, (lt_trans hlt hx_lt).le⟩; exact ⟨lt_of_lt_of_le hxMin_pos hge, hle⟩
    have hdx : Disjoint (Ioo (0 : ℝ) xMin) (Icc xMin xb) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1.2 h2.1
    rw [hIoc_eq, setIntegral_union hdx measurableSet_Icc
      (hPsi_abs_int.mono_set fun _ hx => hx.1)
      (hPsi_abs_int.mono_set fun _ hx => lt_of_lt_of_le hxMin_pos hx.1), add_comm]
  have hIoo_sub : Ioo (0 : ℝ) xb ⊆ ch.tailRegion c b := by
    intro x ⟨hx0, hxb⟩
    refine ⟨hx0, ?_⟩
    by_cases hleft : x / c ≤ S.scale.slope - ch.r0
    · exact Or.inl hleft
    · right
      push Not at hleft
      have hx_lt_b : x / c < (ch.xic c (b : ℂ)).re := (div_lt_iff₀ hc).mpr (by simpa [mul_comm] using hxb)
      have hb_props := hprops b (abs_le.mpr ⟨by linarith only [hb_pos, hA'_pos], hb_lt.le⟩)
      have hb_mem : (ch.xic c (b : ℂ)).re ∈ Ioo (S.scale.slope - ch.r0) (S.scale.slope + ch.r0) :=
        ⟨by linarith only [(abs_lt.mp hb_props.2.1).1], by linarith only [(abs_lt.mp hb_props.2.1).2]⟩
      have hx_mem : x / c ∈ Ioo (S.scale.slope - ch.r0) (S.scale.slope + ch.r0) :=
        ⟨hleft, lt_trans hx_lt_b hb_mem.2⟩
      refine ⟨abs_lt.mpr ⟨by linarith only [hx_mem.1], by linarith only [hx_mem.2]⟩, ?_⟩
      have hanti_u := ch.uInfR_strictAnti hx_mem hb_mem hx_lt_b
      have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
      have hu_x : (ch.uc c ((x / c : ℝ) : ℂ)).re = c ^ (2 / 3 : ℝ) * ch.uInfR (x / c) := by
        unfold FTChart.uc FTChart.uInfR; rw [Complex.re_ofReal_mul]
      have hu_b : (ch.uc c (((ch.xic c (b : ℂ)).re : ℝ) : ℂ)).re = b := by
        have hξ_eq : (((ch.xic c (b : ℂ)).re : ℝ) : ℂ) = ch.xic c (b : ℂ) :=
          Complex.ext rfl hb_props.1.symm
        rw [hξ_eq, (ch.xic_analyticOnNhd hc hdisc).2 (b : ℂ)
          (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
              exact abs_le.mpr ⟨by linarith only [hb_pos, hA'_pos], hb_lt.le⟩) |>.2]
        simp only [Complex.ofReal_re]
      have hu_b' : c ^ (2 / 3 : ℝ) * ch.uInfR (ch.xic c (b : ℂ)).re = b := by
        have htmp : (ch.uc c (((ch.xic c (b : ℂ)).re : ℝ) : ℂ)).re =
            c ^ (2 / 3 : ℝ) * ch.uInfR (ch.xic c (b : ℂ)).re := by
          unfold FTChart.uc FTChart.uInfR; rw [Complex.re_ofReal_mul]
        linarith only [htmp, hu_b]
      rw [hu_x, ← hu_b']
      exact mul_lt_mul_of_pos_left hanti_u hc23_pos
  rw [hsum, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_mono_set (hPsi_abs_int.mono_set fun _ hx => hx.1)
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hIoo_sub)

end ExtendedDensity

/-! ### Lemma 2 (`ft:L2`): Blowup compactness into the Airy class -/

/-- **Lemma 2 (`ft:L2`)**: Under `FoldTipMeasurable`, `FTH1`, and `FTH2`, let `c_j → ∞`,
`g_j` feasible at `T_j ≤ ξ_* c_j + K c_j^{1/3}`, and `Ψh_j` holomorphic witnesses of `H2`.
Then along a subsequence `φ`:
1. `-β (T_{φ k} - ξ_* c_{φ k}) / c_{φ k}^{1/3} → u₁` for some `u₁ ∈ ℝ`;
2. `Ψh_{φ k} → f` locally uniformly on `ℂ` with `InAiryClass f`;
3. `f ≥ 0` on `(-∞, u₁]`, `∫ f ≤ 0`, `∫ |f| ≤ 1`, and `1/2 ≤ ∫_{Ioi u₁} max (-f) 0` (so `f ≠ 0`);
4. Equality case (`qual_compact_real`): if `∫ f = 0`, then `∫ |f| = 1`, `S.mass c_{φ k} g_{φ k} → 0`,
   and `(Icc (-A_c²) (A_c²)).indicator (ch.PsiT S c_{φ k} g_{φ k}) → (f ·).re` in `L¹(ℝ)`. -/
theorem ft_L2 {S : FoldTipSetting} {ch : FTChart S.scale} {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ}
    {δ : ℝ → ℝ → ℝ} (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {K C0 κ : ℝ} (hK : 0 < K) (hC0 : 0 < C0) (hκ : 0 < κ)
    (hEnv : ∀ c : ℝ, c0 ≤ c → ∀ g : S.Comp, S.Below c K g →
      ch.EnvAt S a0 N0 q ς C0 (C0 * Real.exp (-κ * c)) c g)
    {cs Ts : ℕ → ℝ} {gs : ℕ → S.Comp} {Ψh : ℕ → ℂ → ℂ}
    (hcs : Tendsto cs atTop atTop)
    (hfeas : ∀ j, S.feasible (cs j) (Ts j) (gs j))
    (hTub : ∀ j, Ts j ≤ S.scale.slope * cs j + K * (cs j) ^ (1 / 3 : ℝ))
    (hΨ_hol : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (Ψh j) (closedBall (0 : ℂ) (discRadius a0 (cs j))))
    (hΨ_real : ∀ᶠ j in atTop, ∀ u : ℝ, |u| ≤ discRadius a0 (cs j) →
      (Ψh j (u : ℂ)).im = 0 ∧
      |ch.PsiT S (cs j) (gs j) u - (Ψh j (u : ℂ)).re| ≤ C0 * Real.exp (-κ * cs j))
    (hΨ_bd : ∀ᶠ j in atTop, ∀ u ∈ closedBall (0 : ℂ) (discRadius a0 (cs j)),
      ¬ (u.im = 0 ∧ u.re ≤ 0) →
      ‖Ψh j u‖ ≤ C0 * airyEnv u * Real.exp (ς (cs j) * (u ^ (1 / 2 : ℂ)).re) *
        (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q)) :
    ∃ (φ : ℕ → ℕ) (u₁ : ℝ) (f : ℂ → ℂ),
      StrictMono φ ∧
      Tendsto (fun k => -S.scale.beta * (Ts (φ k) - S.scale.slope * cs (φ k)) /
        (cs (φ k)) ^ (1 / 3 : ℝ)) atTop (𝓝 u₁) ∧
      TendstoLocallyUniformlyOn (fun k => Ψh (φ k)) f atTop univ ∧
      InAiryClass f ∧
      (∀ u : ℝ, u ≤ u₁ → 0 ≤ (f (u : ℂ)).re) ∧
      (∫ u : ℝ, (f (u : ℂ)).re) ≤ 0 ∧
      (∫ u : ℝ, |(f (u : ℂ)).re|) ≤ 1 ∧
      (1 / 2 : ℝ) ≤ (∫ u in Ioi u₁, max (-(f (u : ℂ)).re) 0) ∧
      ((∫ u : ℝ, (f (u : ℂ)).re) = 0 →
        (∫ u : ℝ, |(f (u : ℂ)).re|) = 1 ∧
        Tendsto (fun k => S.mass (cs (φ k)) (gs (φ k))) atTop (𝓝 0) ∧
        Tendsto (fun k => ∫ u : ℝ,
          |(Icc (-discRadius a0 (cs (φ k))) (discRadius a0 (cs (φ k)))).indicator
            (ch.PsiT S (cs (φ k)) (gs (φ k))) u - (f (u : ℂ)).re|) atTop (𝓝 0)) := by
  obtain ⟨η, hη_lim, hη_with⟩ := hH1.exists_eta
  obtain ⟨A₁, c₁, hA₁, hc₁, hC1⟩ := ft_C1 hM hH1 hH2
  obtain ⟨a0', Cξ, ha0'_pos, ha0'_le, hCξ, hsub_a0', hinv_a0'⟩ := ch.exists_shrunk_a0 hH2.a0_pos
  have hrad_top : Tendsto (fun j => discRadius a0 (cs j)) atTop atTop := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop (sq_pos_of_pos hH2.a0_pos)
    refine (h1.comp hcs).congr' ?_
    filter_upwards [hcs.eventually_ge_atTop 1] with j hj
    unfold discRadius
    rw [mul_pow, ← Real.rpow_natCast ((cs j) ^ (1 / 3 : ℝ)) 2,
      ← Real.rpow_mul (by linarith only [hj])]; norm_num
  have hrad'_top : Tendsto (fun j => discRadius a0' (cs j)) atTop atTop := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop (sq_pos_of_pos ha0'_pos)
    refine (h1.comp hcs).congr' ?_
    filter_upwards [hcs.eventually_ge_atTop 1] with j hj
    unfold discRadius
    rw [mul_pow, ← Real.rpow_natCast ((cs j) ^ (1 / 3 : ℝ)) 2,
      ← Real.rpow_mul (by linarith only [hj])]; norm_num
  have hev_all : ∀ᶠ j in atTop,
      max c₁ (max c0 (max S.cMin 1)) ≤ cs j ∧
      ς (cs j) ≤ 1 ∧
      AnalyticOnNhd ℂ (Ψh j) (closedBall (0 : ℂ) (discRadius a0 (cs j))) ∧
      (∀ u : ℝ, |u| ≤ discRadius a0 (cs j) →
        (Ψh j (u : ℂ)).im = 0 ∧
        |ch.PsiT S (cs j) (gs j) u - (Ψh j (u : ℂ)).re| ≤ C0 * Real.exp (-κ * cs j)) ∧
      (∀ u ∈ closedBall (0 : ℂ) (discRadius a0 (cs j)), ¬ (u.im = 0 ∧ u.re ≤ 0) →
        ‖Ψh j u‖ ≤ C0 * airyEnv u * Real.exp (ς (cs j) * (u ^ (1 / 2 : ℂ)).re) *
          (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q)) :=
    (hcs.eventually_ge_atTop _).and <|
      ((hH2.varsigma_tendsto.comp hcs).eventually (Iic_mem_nhds zero_lt_one)).and <|
      hΨ_hol.and <| hΨ_real.and hΨ_bd
  obtain ⟨N0_idx, hN0⟩ := eventually_atTop.mp hev_all
  have hmontel_bdd : ∀ r : ℝ, 0 < r → ∃ M : ℝ, ∀ᶠ j in atTop,
      ∀ u ∈ closedBall (0 : ℂ) r, ‖Ψh (j + N0_idx) u‖ ≤ M := by
    intro r hr
    refine ⟨C0 * Real.exp ((4 / 3 : ℝ) * r ^ (3 / 2 : ℝ)) *
        Real.exp (4 * √(r + 1) + 1 * √(r + 1)) * (2 + r) ^ N0 * (4 * √(r + 1)) ^ q, ?_⟩
    have hshift : Tendsto (fun j => discRadius a0 (cs (j + N0_idx))) atTop atTop :=
      hrad_top.comp (tendsto_add_atTop_nat N0_idx)
    filter_upwards [hshift.eventually_ge_atTop (r + 1)] with j hrj u hu
    have hprops := hN0 (j + N0_idx) (Nat.le_add_left N0_idx j)
    have hsub_cl : closedBall (0 : ℂ) (r + 1) ⊆ closedBall (0 : ℂ) (discRadius a0 (cs (j + N0_idx))) :=
      closedBall_subset_closedBall hrj
    refine slit_compact_bound hr.le hC0 zero_le_one hH2.N0_nonneg hH2.q_nonneg
      (hprops.2.2.1.mono hsub_cl) (fun w hw hcut => ?_) u hu
    have hbd1 := hprops.2.2.2.2 w (hsub_cl hw) hcut
    have hsqrt_nn : 0 ≤ airySqrtRe w := airySqrtRe_nonneg w
    have hexp_le : Real.exp (ς (cs (j + N0_idx)) * airySqrtRe w) ≤ Real.exp (1 * airySqrtRe w) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hprops.2.1 hsqrt_nn)
    have h1 := airyEnv_pos w
    have h2 : 0 ≤ (1 + ‖w‖) ^ N0 := by positivity
    have h3 : 0 ≤ (airySqrtRe w) ^ (-q) := by positivity
    refine hbd1.trans ?_
    unfold airySqrtRe at hexp_le h3 ⊢
    gcongr
  obtain ⟨φ₁, f, hφ₁_mono, hf_diff, hf_lim⟩ := montel_exhaustion_entire
    (fun j => Ψh (j + N0_idx))
    (fun R _ => ((hrad_top.comp (tendsto_add_atTop_nat N0_idx)).eventually_ge_atTop R).mono fun j hj =>
      ((hN0 (j + N0_idx) (Nat.le_add_left N0_idx j)).2.2.1).differentiableOn.mono
        (ball_subset_closedBall.trans (closedBall_subset_closedBall hj)))
    (fun R _ => by
      obtain ⟨M, hM_ev⟩ := hmontel_bdd (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
      exact ⟨M, hM_ev.mono fun j hj z hz =>
        hj z (ball_subset_closedBall (ball_subset_ball (le_max_left R 1) hz))⟩)
  let vseq : ℕ → ℝ := fun k =>
    -S.scale.beta * (Ts (φ₁ k + N0_idx) - S.scale.slope * cs (φ₁ k + N0_idx)) /
      (cs (φ₁ k + N0_idx)) ^ (1 / 3 : ℝ)
  have hv_mem : ∀ k : ℕ, vseq k ∈ Icc (-S.scale.beta * K) (S.scale.beta * A₁) := by
    intro k
    have hpr := (hN0 (φ₁ k + N0_idx) (Nat.le_add_left N0_idx (φ₁ k))).1
    have hc_c1 : c₁ ≤ cs (φ₁ k + N0_idx) := (le_max_left _ _).trans hpr
    have hc_pos : 0 < cs (φ₁ k + N0_idx) := by
      have h1 : 1 ≤ cs (φ₁ k + N0_idx) :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hpr
      linarith only [h1]
    have hc13_pos : 0 < (cs (φ₁ k + N0_idx)) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
    have hlo := hC1 (cs (φ₁ k + N0_idx)) hc_c1 (Ts (φ₁ k + N0_idx)) (gs (φ₁ k + N0_idx))
      (hfeas (φ₁ k + N0_idx))
    have hhi := hTub (φ₁ k + N0_idx)
    have hβ := S.scale.beta_pos
    dsimp only [vseq]
    rw [mem_Icc, le_div_iff₀ hc13_pos, div_le_iff₀ hc13_pos]
    exact ⟨by nlinarith only [hhi, hβ], by nlinarith only [hlo, hβ]⟩
  obtain ⟨u₁, -, φ₂, hφ₂_mono, hu₁_lim⟩ := isCompact_Icc.tendsto_subseq hv_mem
  let φ : ℕ → ℕ := fun k => φ₁ (φ₂ k) + N0_idx
  have hφ_mono : StrictMono φ := fun _ _ hab => Nat.add_lt_add_right (hφ₁_mono (hφ₂_mono hab)) N0_idx
  have hφ_lim : TendstoLocallyUniformlyOn (fun k => Ψh (φ k)) f atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K_set _ hKc
    have h1 := ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hf_lim) K_set (subset_univ _) hKc
    rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
    intro ε hε
    exact hφ₂_mono.tendsto_atTop.eventually (h1 ε hε)
  have hcs_φ : Tendsto (fun k => cs (φ k)) atTop atTop := hcs.comp hφ_mono.tendsto_atTop
  have hrad_φ : Tendsto (fun k => discRadius a0 (cs (φ k))) atTop atTop := hrad_top.comp hφ_mono.tendsto_atTop
  have hrad'_φ : Tendsto (fun k => discRadius a0' (cs (φ k))) atTop atTop := hrad'_top.comp hφ_mono.tendsto_atTop
  have hf_real : ∀ x : ℝ, (f (x : ℂ)).im = 0 := by
    intro x
    have hlim_x : Tendsto (fun k => (Ψh (φ k) (x : ℂ)).im) atTop (𝓝 (f (x : ℂ)).im) :=
      (Complex.continuous_im.continuousAt.tendsto).comp (hφ_lim.tendsto_at (mem_univ (x : ℂ)))
    refine tendsto_nhds_unique hlim_x (tendsto_const_nhds.congr' ?_)
    filter_upwards [hrad_φ.eventually_ge_atTop |x|] with k hk
    exact ((hN0 (φ k) (Nat.le_add_left _ _)).2.2.2.1 x hk).1.symm
  have hf_slit_bd : ∀ u : ℂ, ¬ (u.im = 0 ∧ u.re ≤ 0) →
      ‖f u‖ ≤ C0 * airyEnv u * (1 + ‖u‖) ^ N0 * (airySqrtRe u) ^ (-q) := by
    intro u hcut
    have hlim_n : Tendsto (fun k => ‖Ψh (φ k) u‖) atTop (𝓝 ‖f u‖) :=
      (continuous_norm.continuousAt.tendsto).comp (hφ_lim.tendsto_at (mem_univ u))
    have hlim_rhs : Tendsto (fun k => C0 * airyEnv u * Real.exp (ς (cs (φ k)) * airySqrtRe u) *
        (1 + ‖u‖) ^ N0 * (airySqrtRe u) ^ (-q)) atTop
        (𝓝 (C0 * airyEnv u * (1 + ‖u‖) ^ N0 * (airySqrtRe u) ^ (-q))) := by
      have h0 : Tendsto (fun k => ς (cs (φ k)) * airySqrtRe u) atTop (𝓝 0) := by
        simpa [zero_mul] using (hH2.varsigma_tendsto.comp hcs_φ).mul_const (airySqrtRe u)
      have h1 : Tendsto (fun k => Real.exp (ς (cs (φ k)) * airySqrtRe u)) atTop (𝓝 1) := by
        have hcomp := (Real.continuous_exp.tendsto (0 : ℝ)).comp h0
        simpa only [Function.comp_def, Real.exp_zero] using hcomp
      simpa [mul_one] using
        ((tendsto_const_nhds.mul h1).mul_const ((1 + ‖u‖) ^ N0)).mul_const ((airySqrtRe u) ^ (-q))
    refine le_of_tendsto_of_tendsto hlim_n hlim_rhs ?_
    filter_upwards [hrad_φ.eventually_ge_atTop ‖u‖] with k hk
    exact (hN0 (φ k) (Nat.le_add_left _ _)).2.2.2.2 u (mem_closedBall_zero_iff.mpr hk) hcut
  have hf_env := slit_entire_class_bound hC0 hH2.N0_nonneg hH2.q_nonneg hf_diff hf_slit_bd
  let F : ℕ → ℝ → ℝ := fun k => ftExtPsi S ch a0' (cs (φ k)) (gs (φ k))
  let G : ℝ → ℝ := fun u => (f (u : ℂ)).re
  have hG_cont : Continuous G := Complex.continuous_re.comp (hf_diff.continuous.comp Complex.continuous_ofReal)
  have hdisc'_all : ∀ k, closedBall (0 : ℂ) (discRadius a0' (cs (φ k))) ⊆
      ch.uc (cs (φ k)) '' ball (S.scale.slope : ℂ) ch.r0 := by
    intro k
    have hc0_k : c0 ≤ cs (φ k) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hN0 (φ k) (Nat.le_add_left _ _)).1
    have hc_nn : 0 ≤ (cs (φ k)) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (lt_of_lt_of_le hH2.c0_pos hc0_k).le _
    have hrad_le : discRadius a0' (cs (φ k)) ≤ discRadius a0 (cs (φ k)) := by
      unfold discRadius
      exact pow_le_pow_left₀ (mul_nonneg ha0'_pos.le hc_nn) (mul_le_mul_of_nonneg_right ha0'_le hc_nn) 2
    exact (closedBall_subset_closedBall hrad_le).trans (hH2.disc (cs (φ k)) hc0_k)
  have hxMin_pos_all : ∀ k, 0 < cs (φ k) * (ch.xic (cs (φ k)) ((discRadius a0' (cs (φ k)) : ℝ) : ℂ)).re := by
    intro k
    have h1_k : 1 ≤ cs (φ k) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        (hN0 (φ k) (Nat.le_add_left _ _)).1
    have hc_pos : 0 < cs (φ k) := by linarith only [h1_k]
    have hA'_nn : 0 ≤ discRadius a0' (cs (φ k)) := by unfold discRadius; positivity
    have hasym := ch.xic_asymp_bound hc_pos hCξ hsub_a0' hinv_a0' (u := discRadius a0' (cs (φ k)))
      (by rw [abs_of_nonneg hA'_nn])
    have := S.scale.slope_pos
    nlinarith only [hasym.1, hc_pos, this]
  have hF_props : ∀ k, Integrable (F k) ∧ (∫ u : ℝ, F k u) = S.mass (cs (φ k)) (gs (φ k)) ∧
      (∫ u : ℝ, |F k u|) = 1 ∧
      (∫ u in Iio (-discRadius a0' (cs (φ k))), |F k u|) =
        ∫ x in Ioi (cs (φ k) * (ch.xic (cs (φ k)) ((-discRadius a0' (cs (φ k)) : ℝ) : ℂ)).re),
          |S.Psi (cs (φ k)) (gs (φ k)) x| := by
    intro k
    have hpr := (hN0 (φ k) (Nat.le_add_left _ _)).1
    have hcMin_k : S.cMin ≤ cs (φ k) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hpr
    have hc_pos : 0 < cs (φ k) := by
      have h1 : 1 ≤ cs (φ k) :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hpr
      linarith only [h1]
    exact ftExtPsi_properties hc_pos hcMin_k ha0'_pos (hdisc'_all k) (hxMin_pos_all k)
      (hfeas (φ k)) (hM (cs (φ k)) hcMin_k (Ts (φ k)) (gs (φ k)) (hfeas (φ k)))
  have hF_mass : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∫ u : ℝ, F k u ≤ ε := by
    intro ε hε
    filter_upwards [hcs_φ.eventually hη_with, (hη_lim.comp hcs_φ).eventually (Iio_mem_nhds hε)] with k h1 h2
    rw [(hF_props k).2.1]
    exact (h1 (Ts (φ k)) (gs (φ k)) (hfeas (φ k))).trans h2.le
  have hrem_zero : Tendsto (fun k => C0 * Real.exp (-κ * cs (φ k))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => -κ * cs (φ k)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ) hcs_φ
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C0
  have hrem_big_zero : Tendsto (fun k => 2 * discRadius a0 (cs (φ k)) * C0 * Real.exp (-κ * cs (φ k)))
      atTop (𝓝 0) := by
    have hpoly : Tendsto (fun c : ℝ => (2 * a0 ^ 2 * C0) * (c ^ (2 / 3 : ℝ) * Real.exp (-κ * c))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun c : ℝ => (κ * c) ^ (1 : ℕ) * Real.exp (-(κ * c))) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (Tendsto.const_mul_atTop hκ tendsto_id)
      have h2 : Tendsto (fun c : ℝ => c ^ (2 / 3 : ℝ) * Real.exp (-κ * c)) atTop (𝓝 0) := by
        refine squeeze_zero' (by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
          exact mul_nonneg (Real.rpow_nonneg (by linarith only [hc1]) _) (Real.exp_pos _).le) ?_
          (by simpa [mul_zero] using h1.const_mul κ⁻¹)
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
        have hcle : c ^ (2 / 3 : ℝ) ≤ c := by
          calc c ^ (2 / 3 : ℝ) ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
            _ = c := Real.rpow_one c
        have heq : κ⁻¹ * (κ * c * Real.exp (-(κ * c))) = c * Real.exp (-κ * c) := by
          rw [neg_mul]; field_simp [hκ.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_right hcle (Real.exp_pos _).le
      simpa using h2.const_mul (2 * a0 ^ 2 * C0)
    refine (hpoly.comp hcs_φ).congr' ?_
    filter_upwards [hcs_φ.eventually_ge_atTop 1] with k hk
    unfold discRadius
    rw [mul_pow, ← Real.rpow_natCast ((cs (φ k)) ^ (1 / 3 : ℝ)) 2,
      ← Real.rpow_mul (by linarith only [hk])]
    norm_num; ring
  have hF_loc : ∀ n : ℕ, Tendsto (fun k => ∫ u in Icc (-(n : ℝ)) n, |F k u - G u|) atTop (𝓝 0) := by
    intro n
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ₀ : ℝ := ε / (2 * (2 * (n : ℝ) + 1))
    have hδ₀ : 0 < δ₀ := div_pos hε (by positivity)
    have hunif : TendstoUniformlyOn (fun k => Ψh (φ k)) f atTop
        ((fun u : ℝ => (u : ℂ)) '' Icc (-(n : ℝ)) n) :=
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hφ_lim) _
        (subset_univ _) (isCompact_Icc.image Complex.continuous_ofReal)
    filter_upwards [hrad'_φ.eventually_ge_atTop (n : ℝ),
      Metric.tendstoUniformlyOn_iff.mp hunif δ₀ hδ₀,
      hrem_zero.eventually (Iio_mem_nhds hδ₀)] with k hnk hu_unif hrem_lt
    have hc_pos_k : 0 < cs (φ k) := lt_of_lt_of_le hH2.c0_pos
      (((le_max_left _ _).trans (le_max_right _ _)).trans (hN0 (φ k) (Nat.le_add_left _ _)).1)
    have hc_nn_k : 0 ≤ (cs (φ k)) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hc_pos_k.le _
    have hrad_le : discRadius a0' (cs (φ k)) ≤ discRadius a0 (cs (φ k)) := by
      unfold discRadius
      exact pow_le_pow_left₀ (mul_nonneg ha0'_pos.le hc_nn_k) (mul_le_mul_of_nonneg_right ha0'_le hc_nn_k) 2
    have hpt : ∀ u ∈ Icc (-(n : ℝ)) n, |F k u - G u| ≤ 2 * δ₀ := by
      intro u hu
      have habs_n : |u| ≤ (n : ℝ) := abs_le.mpr hu
      have hFu : F k u = ch.PsiT S (cs (φ k)) (gs (φ k)) u := ftExtPsi_eq_PsiT (habs_n.trans hnk)
      have h1 : |ch.PsiT S (cs (φ k)) (gs (φ k)) u - (Ψh (φ k) (u : ℂ)).re| ≤ C0 * Real.exp (-κ * cs (φ k)) :=
        ((hN0 (φ k) (Nat.le_add_left _ _)).2.2.2.1 u (habs_n.trans (hnk.trans hrad_le))).2
      have h2 : |(Ψh (φ k) (u : ℂ)).re - (f (u : ℂ)).re| < δ₀ := by
        have hd := hu_unif (u : ℂ) ⟨u, hu, rfl⟩
        rw [dist_eq_norm] at hd
        rw [← Complex.sub_re]
        calc |(Ψh (φ k) (u : ℂ) - f (u : ℂ)).re|
            ≤ ‖Ψh (φ k) (u : ℂ) - f (u : ℂ)‖ := Complex.abs_re_le_norm _
          _ = ‖f (u : ℂ) - Ψh (φ k) (u : ℂ)‖ := norm_sub_rev _ _
          _ < δ₀ := hd
      have htri : |F k u - G u| ≤
          |ch.PsiT S (cs (φ k)) (gs (φ k)) u - (Ψh (φ k) (u : ℂ)).re| +
          |(Ψh (φ k) (u : ℂ)).re - (f (u : ℂ)).re| := by rw [hFu]; exact abs_sub_le _ _ _
      linarith only [htri, h1, hrem_lt, h2]
    have hint_diff : IntegrableOn (fun u => |F k u - G u|) (Icc (-(n : ℝ)) n) :=
      ((hF_props k).1.integrableOn.sub hG_cont.continuousOn.integrableOn_Icc).abs
    have hbd_int : ∫ u in Icc (-(n : ℝ)) n, |F k u - G u| ≤ ∫ _u in Icc (-(n : ℝ)) n, (2 * δ₀) :=
      setIntegral_mono_on hint_diff continuousOn_const.integrableOn_Icc measurableSet_Icc hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])] at hbd_int
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _)]
    have hmul : ((n : ℝ) - -(n : ℝ)) * (2 * δ₀) < ε := by
      dsimp only [δ₀]
      have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
      have heq : ((n : ℝ) - -(n : ℝ)) * (2 * (ε / (2 * (2 * (n : ℝ) + 1)))) =
          (2 * (n : ℝ)) / (2 * (n : ℝ) + 1) * ε := by field_simp [hpos.ne']; ring
      rw [heq]
      have hlt1 : (2 * (n : ℝ)) / (2 * (n : ℝ) + 1) < 1 := (div_lt_one hpos).mpr (by linarith only [])
      nlinarith only [hlt1, hε]
    linarith only [hbd_int, hmul]
  have hF_left : ∀ a < u₁, ∀ᶠ k in atTop, ∀ u : ℝ, u ≤ a → 0 ≤ F k u := by
    intro a ha
    have hq_zero : Tendsto (fun k => Cξ * (cs (φ k)) ^ (-(1 / 3 : ℝ)) * a ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => (cs (φ k)) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hcs_φ
      simpa using (h1.const_mul Cξ).mul_const (a ^ 2)
    have hgap : 0 < (u₁ - a) / (2 * S.scale.beta) :=
      div_pos (by linarith only [ha]) (by linarith only [S.scale.beta_pos])
    filter_upwards [hrad'_φ.eventually_ge_atTop |a|,
      hu₁_lim.eventually (Ioi_mem_nhds (by linarith only [ha] : (a + u₁) / 2 < u₁)),
      hq_zero.eventually (Iio_mem_nhds hgap)] with k ha_le hv_gt hq_lt
    have hpr := (hN0 (φ k) (Nat.le_add_left _ _)).1
    have hcMin_k : S.cMin ≤ cs (φ k) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hpr
    have h1_k : 1 ≤ cs (φ k) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hpr
    have hc_pos : 0 < cs (φ k) := by linarith only [h1_k]
    have hc13_ge1 : 1 ≤ (cs (φ k)) ^ (1 / 3 : ℝ) := Real.one_le_rpow h1_k (by norm_num)
    have hc13_pos : 0 < (cs (φ k)) ^ (1 / 3 : ℝ) := by linarith only [hc13_ge1]
    have hasym := (ch.xic_asymp_bound hc_pos hCξ hsub_a0' hinv_a0' (u := a) ha_le).2
    have hxa_ge : S.scale.slope * cs (φ k) - a / S.scale.beta * (cs (φ k)) ^ (1 / 3 : ℝ) -
        Cξ * (cs (φ k)) ^ (-(1 / 3 : ℝ)) * a ^ 2 ≤ cs (φ k) * (ch.xic (cs (φ k)) (a : ℂ)).re := by
      linarith only [(abs_le.mp hasym).1]
    have hT_le : Ts (φ k) ≤ cs (φ k) * (ch.xic (cs (φ k)) (a : ℂ)).re := by
      have hβ := S.scale.beta_pos
      have hv_gt' : (a + u₁) / 2 * (cs (φ k)) ^ (1 / 3 : ℝ) <
          -S.scale.beta * (Ts (φ k) - S.scale.slope * cs (φ k)) := by
        simpa [vseq, φ] using (lt_div_iff₀ hc13_pos).mp hv_gt
      have hdiff_ge : (u₁ - a) / (2 * S.scale.beta) * (cs (φ k)) ^ (1 / 3 : ℝ) <
          (S.scale.slope * cs (φ k) - a / S.scale.beta * (cs (φ k)) ^ (1 / 3 : ℝ)) - Ts (φ k) := by
        have hmul : S.scale.beta * ((u₁ - a) / (2 * S.scale.beta) * (cs (φ k)) ^ (1 / 3 : ℝ)) <
            S.scale.beta * ((S.scale.slope * cs (φ k) - a / S.scale.beta * (cs (φ k)) ^ (1 / 3 : ℝ)) - Ts (φ k)) := by
          have e1 : S.scale.beta * ((u₁ - a) / (2 * S.scale.beta) * (cs (φ k)) ^ (1 / 3 : ℝ)) =
              (u₁ - a) / 2 * (cs (φ k)) ^ (1 / 3 : ℝ) := by field_simp [hβ.ne']
          have e2 : S.scale.beta * ((S.scale.slope * cs (φ k) - a / S.scale.beta * (cs (φ k)) ^ (1 / 3 : ℝ)) - Ts (φ k)) =
              -S.scale.beta * (Ts (φ k) - S.scale.slope * cs (φ k)) - a * (cs (φ k)) ^ (1 / 3 : ℝ) := by
            field_simp [hβ.ne']; ring
          rw [e1, e2]; linarith only [hv_gt']
        exact lt_of_mul_lt_mul_left hmul hβ.le
      have hq_le : Cξ * (cs (φ k)) ^ (-(1 / 3 : ℝ)) * a ^ 2 ≤
          (u₁ - a) / (2 * S.scale.beta) * (cs (φ k)) ^ (1 / 3 : ℝ) := by
        nlinarith only [hq_lt, hc13_ge1, hgap]
      linarith only [hxa_ge, hdiff_ge, hq_le]
    have hfeas_a : S.feasible (cs (φ k)) (cs (φ k) * (ch.xic (cs (φ k)) (a : ℂ)).re) (gs (φ k)) :=
      S.feasible_mono _ _ _ _ hT_le (hfeas (φ k))
    exact ftExtPsi_nonneg_left hc_pos hcMin_k (hdisc'_all k) (hxMin_pos_all k) hfeas_a ha_le rfl
  have hF_tail : ∀ ε : ℝ, 0 < ε → ∃ b₀ : ℝ, ∀ b ≥ b₀, ∀ᶠ k in atTop, ∫ u in Ioi b, |F k u| ≤ ε := by
    intro ε hε
    have hη0 := ftEta_tendsto_zero hC0.le zero_le_one hH2.N0_nonneg hH2.q_nonneg
    obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp (hη0.eventually (Iio_mem_nhds (by linarith only [hε] : 0 < ε / 3)))
    refine ⟨max b₁ 1, fun b hb => ?_⟩
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one ((le_max_right b₁ 1).trans hb)
    have hη_b : ftEta C0 1 N0 q b < ε / 3 := hb₁ b ((le_max_left b₁ 1).trans hb)
    have hδ_zero : Tendsto (fun k => δ K (cs (φ k))) atTop (𝓝 0) := (hH2.lobe K hK).1.comp hcs_φ
    filter_upwards [hrad'_φ.eventually_gt_atTop b,
      hrem_big_zero.eventually (Iio_mem_nhds (by linarith only [hε] : 0 < ε / 3)),
      hδ_zero.eventually (Iio_mem_nhds (by linarith only [hε] : 0 < ε / 3))] with k hb_lt hrem_lt hδ_lt
    have hpr := (hN0 (φ k) (Nat.le_add_left _ _)).1
    have hc0_k : c0 ≤ cs (φ k) := ((le_max_left _ _).trans (le_max_right _ _)).trans hpr
    have hcMin_k : S.cMin ≤ cs (φ k) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hpr
    have hc_pos : 0 < cs (φ k) := lt_of_lt_of_le hH2.c0_pos hc0_k
    have hPsi_abs_int : IntegrableOn (fun x => |S.Psi (cs (φ k)) (gs (φ k)) x|) (Ioi 0) :=
      (hM (cs (φ k)) hcMin_k (Ts (φ k)) (gs (φ k)) (hfeas (φ k))).abs
    have h1 := ftExtPsi_right_tail_le hc_pos ha0'_pos (hdisc'_all k) (hxMin_pos_all k)
      hb_pos hb_lt hPsi_abs_int
    have hL1 := ft_L1 hH2 hK hC0 zero_le_one hEnv hc0_k hcMin_k
      (hN0 (φ k) (Nat.le_add_left _ _)).2.1 ⟨Ts (φ k), hTub (φ k), hfeas (φ k)⟩ hb_pos
    linarith only [h1, hL1, hη_b, hrem_lt, hδ_lt]
  have hqc := qual_compact_real (fun k => (hF_props k).1)
    (fun n => hG_cont.continuousOn.integrableOn_Icc)
    (fun k => (hF_props k).2.2.1) hF_mass hF_loc hF_left hF_tail
  obtain ⟨hG_int, hG_l1, hG_le0, _, hEq, hCont⟩ := hqc
  obtain ⟨hG_nonneg, hG_neg_half⟩ := hCont hG_cont
  have hf_int : Integrable (fun x : ℝ => f (x : ℂ)) := by
    have hcast : (fun x : ℝ => f (x : ℂ)) = fun x => ((G x : ℝ) : ℂ) := by
      ext x; exact Complex.ext rfl (hf_real x)
    rw [hcast]
    exact hG_int.ofReal
  have hf_class : InAiryClass f :=
    ⟨hf_diff, hf_int, ⟨C0 * Real.exp 4 * (2 : ℝ) ^ N0 * (4 : ℝ) ^ q, N0 + q, by positivity, hf_env⟩, hf_real⟩
  refine ⟨φ, u₁, f, hφ_mono, hu₁_lim, hφ_lim, hf_class, hG_nonneg, hG_le0, hG_l1, hG_neg_half, ?_⟩
  intro hG_zero
  obtain ⟨hG_l1_eq, hL1_F⟩ := hEq hG_zero
  have hmass_lim : Tendsto (fun k => S.mass (cs (φ k)) (gs (φ k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => ∫ u : ℝ, |F k u - G u|) (fun k => ?_) hL1_F
    rw [Real.norm_eq_abs, ← (hF_props k).2.1, ← sub_zero (∫ u : ℝ, F k u), ← hG_zero,
      ← integral_sub (hF_props k).1 hG_int]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u => F k u - G u)
  have hL1_ind : Tendsto (fun k => ∫ u : ℝ,
      |(Icc (-discRadius a0 (cs (φ k))) (discRadius a0 (cs (φ k)))).indicator
        (ch.PsiT S (cs (φ k)) (gs (φ k))) u - G u|) atTop (𝓝 0) := by
    have hG_tail_left : Tendsto (fun k => ∫ u in Iio (-discRadius a0' (cs (φ k))), |G u|) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ => ∫ u in Iio (-R), |G u|) atTop (𝓝 0) := by
        have hdom : Tendsto (fun R : ℝ => ∫ u : ℝ, (Iio (-R)).indicator (fun x => |G x|) u) atTop (𝓝 (∫ _u : ℝ, (0 : ℝ))) := by
          refine tendsto_integral_filter_of_dominated_convergence (fun x => |G x|)
            (Eventually.of_forall fun R => (hG_int.abs.indicator measurableSet_Iio).aestronglyMeasurable)
            (Eventually.of_forall fun R => Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => abs_nonneg _) _)]
              exact indicator_le_self' (fun _ _ => abs_nonneg _) x)
            hG_int.abs (Eventually.of_forall fun x => ?_)
          exact tendsto_const_nhds.congr' ((eventually_gt_atTop (-x)).mono fun R hR =>
            (indicator_of_notMem (by simp only [mem_Iio, not_lt]; linarith only [hR]) _).symm)
        simpa [integral_indicator measurableSet_Iio] using hdom
      exact h0.comp hrad'_φ
    have hG_tail_right : Tendsto (fun k => ∫ u in Ioi (discRadius a0' (cs (φ k))), |G u|) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ => ∫ u in Ioi R, |G u|) atTop (𝓝 0) := by
        have hdom : Tendsto (fun R : ℝ => ∫ u : ℝ, (Ioi R).indicator (fun x => |G x|) u) atTop (𝓝 (∫ _u : ℝ, (0 : ℝ))) := by
          refine tendsto_integral_filter_of_dominated_convergence (fun x => |G x|)
            (Eventually.of_forall fun R => (hG_int.abs.indicator measurableSet_Ioi).aestronglyMeasurable)
            (Eventually.of_forall fun R => Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => abs_nonneg _) _)]
              exact indicator_le_self' (fun _ _ => abs_nonneg _) x)
            hG_int.abs (Eventually.of_forall fun x => ?_)
          exact tendsto_const_nhds.congr' ((eventually_ge_atTop x).mono fun R hR =>
            (indicator_of_notMem (by simp only [mem_Ioi, not_lt]; exact hR) _).symm)
        simpa [integral_indicator measurableSet_Ioi] using hdom
      exact h0.comp hrad'_φ
    have hη_rad'_zero : Tendsto (fun k => ftEta C0 1 N0 q (discRadius a0' (cs (φ k)))) atTop (𝓝 0) :=
      (ftEta_tendsto_zero hC0.le zero_le_one hH2.N0_nonneg hH2.q_nonneg).comp hrad'_φ
    have hrhs_zero : Tendsto (fun k =>
        2 * (∫ u : ℝ, |F k u - G u|) + 2 * (∫ u in Iio (-discRadius a0' (cs (φ k))), |G u|) +
        (∫ u in Ioi (discRadius a0' (cs (φ k))), |G u|) +
        ftEta C0 1 N0 q (discRadius a0' (cs (φ k))) +
        2 * discRadius a0 (cs (φ k)) * C0 * Real.exp (-κ * cs (φ k))) atTop (𝓝 0) := by
      have h1 := (((hL1_F.const_mul 2).add (hG_tail_left.const_mul 2)).add hG_tail_right).add
        (hη_rad'_zero.add hrem_big_zero)
      simpa [add_assoc] using h1
    refine squeeze_zero' (Eventually.of_forall fun k => integral_nonneg fun _ => abs_nonneg _) ?_ hrhs_zero
    filter_upwards [hrad'_φ.eventually_gt_atTop 1] with k hA'_gt1
    let A := discRadius a0 (cs (φ k))
    let A' := discRadius a0' (cs (φ k))
    let indPsi : ℝ → ℝ := (Icc (-A) A).indicator (ch.PsiT S (cs (φ k)) (gs (φ k)))
    by_cases hint : Integrable (fun u => |indPsi u - G u|)
    · have hA'_pos : 0 < A' := by linarith only [hA'_gt1]
      have hpr := (hN0 (φ k) (Nat.le_add_left _ _)).1
      have hc0_k : c0 ≤ cs (φ k) := ((le_max_left _ _).trans (le_max_right _ _)).trans hpr
      have hcMin_k : S.cMin ≤ cs (φ k) :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hpr
      have hc_pos : 0 < cs (φ k) := lt_of_lt_of_le hH2.c0_pos hc0_k
      have hc_nn : 0 ≤ (cs (φ k)) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hc_pos.le _
      have hA'_le_A : A' ≤ A := by
        unfold A A' discRadius
        exact pow_le_pow_left₀ (mul_nonneg ha0'_pos.le hc_nn) (mul_le_mul_of_nonneg_right ha0'_le hc_nn) 2
      have hdisc_k := hH2.disc (cs (φ k)) hc0_k
      have hPsi_abs_int : IntegrableOn (fun x => |S.Psi (cs (φ k)) (gs (φ k)) x|) (Ioi 0) :=
        (hM (cs (φ k)) hcMin_k (Ts (φ k)) (gs (φ k)) (hfeas (φ k))).abs
      have huniv3 : (Iio (-A') ∪ Icc (-A') A') ∪ Ioi A' = univ := by
        ext u; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
        by_cases h1 : u < -A'
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : u ≤ A'
          · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
          · exact Or.inr (not_le.mp h2)
      have hd12 : Disjoint (Iio (-A')) (Icc (-A') A') :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1 h2.1
      have hd12_3 : Disjoint (Iio (-A') ∪ Icc (-A') A') (Ioi A') := by
        refine Set.disjoint_left.mpr fun x h1 h2 => ?_
        have hle : x ≤ A' := by
          rcases h1 with h | h; simp only [mem_Iio] at h; linarith only [h, hA'_pos]; exact h.2
        simp only [mem_Ioi] at h2
        linarith only [hle, h2]
      have hsplit : ∫ u : ℝ, |indPsi u - G u| =
          (∫ u in Iio (-A'), |indPsi u - G u|) +
          (∫ u in Icc (-A') A', |indPsi u - G u|) +
          ∫ u in Ioi A', |indPsi u - G u| := by
        rw [← setIntegral_univ, ← huniv3,
          setIntegral_union hd12_3 measurableSet_Ioi (hint.integrableOn.union hint.integrableOn) hint.integrableOn,
          setIntegral_union hd12 measurableSet_Icc hint.integrableOn hint.integrableOn]
      have hmid_le : ∫ u in Icc (-A') A', |indPsi u - G u| ≤ ∫ u : ℝ, |F k u - G u| := by
        have hcongr : ∫ u in Icc (-A') A', |indPsi u - G u| = ∫ u in Icc (-A') A', |F k u - G u| := by
          refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
          have hmemA : u ∈ Icc (-A) A := ⟨by linarith only [hu.1, hA'_le_A], hu.2.trans hA'_le_A⟩
          simp only [indPsi, indicator_of_mem hmemA, F, ftExtPsi_eq_PsiT (abs_le.mpr hu)]
        rw [hcongr]
        exact setIntegral_le_integral ((hF_props k).1.sub hG_int).abs
          (Eventually.of_forall fun _ => abs_nonneg _)
      have hleft_le : ∫ u in Iio (-A'), |indPsi u - G u| ≤
          (∫ u : ℝ, |F k u - G u|) + 2 * ∫ u in Iio (-A'), |G u| := by
        have hIio_eq : Iio (-A') = Iio (-A) ∪ Ico (-A) (-A') := by
          ext u; simp only [mem_Iio, mem_union, mem_Ico]
          constructor
          · intro h; by_cases hA : u < -A; exact Or.inl hA; exact Or.inr ⟨not_lt.mp hA, h⟩
          · rintro (h | h); linarith only [h, hA'_le_A]; exact h.2
        have hdL : Disjoint (Iio (-A)) (Ico (-A) (-A')) :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1 h2.1
        have hspL : ∫ u in Iio (-A'), |indPsi u - G u| =
            (∫ u in Iio (-A), |G u|) + ∫ u in Ico (-A) (-A'), |ch.PsiT S (cs (φ k)) (gs (φ k)) u - G u| := by
          rw [hIio_eq, setIntegral_union hdL measurableSet_Ico hint.integrableOn hint.integrableOn]
          congr 1
          · refine setIntegral_congr_fun measurableSet_Iio fun u hu => ?_
            have hnot : u ∉ Icc (-A) A := fun h => not_lt.mpr h.1 hu
            simp [indPsi, indicator_of_notMem hnot]
          · refine setIntegral_congr_fun measurableSet_Ico fun u hu => ?_
            have hmemA : u ∈ Icc (-A) A := ⟨hu.1, by linarith only [hu.2, hA'_pos, hA'_le_A]⟩
            simp [indPsi, indicator_of_mem hmemA]
        have hPsiT_L_int : IntegrableOn (fun u => |ch.PsiT S (cs (φ k)) (gs (φ k)) u|) (Icc (-A) (-A')) := by
          have hanti := (ch.xic_real_properties hc_pos hdisc_k).2
          have hx_ge : cs (φ k) * (ch.xic (cs (φ k)) (A' : ℂ)).re ≤
              cs (φ k) * (ch.xic (cs (φ k)) ((-A' : ℝ) : ℂ)).re :=
            mul_le_mul_of_nonneg_left (hanti ⟨by linarith only [hA'_le_A], by linarith only [hA'_pos, hA'_le_A]⟩
              ⟨by linarith only [hA'_pos, hA'_le_A], hA'_le_A⟩ (by linarith only [hA'_pos])).le hc_pos.le
          have hsub_x : Icc (cs (φ k) * (ch.xic (cs (φ k)) ((-A' : ℝ) : ℂ)).re)
              (cs (φ k) * (ch.xic (cs (φ k)) ((-A : ℝ) : ℂ)).re) ⊆ Ioi (0 : ℝ) :=
            fun _ hx => lt_of_lt_of_le (lt_of_lt_of_le (hxMin_pos_all k) hx_ge) hx.1
          have h0 := ft_PsiT_integrableOn hc_pos hdisc_k (by linarith only [hA'_le_A]) le_rfl
            (by linarith only [hA'_pos, hA'_le_A]) (hPsi_abs_int.mono_set hsub_x)
          refine h0.congr_fun (fun u _ => ?_) measurableSet_Icc
          unfold FTChart.PsiT; rw [abs_mul, abs_of_nonneg (mul_nonneg hc_pos.le (norm_nonneg _))]
        have hco_le : ∫ u in Ico (-A) (-A'), |ch.PsiT S (cs (φ k)) (gs (φ k)) u - G u| ≤
            (∫ u in Icc (-A) (-A'), |ch.PsiT S (cs (φ k)) (gs (φ k)) u|) + ∫ u in Ico (-A) (-A'), |G u| := by
          have h1 : ∫ u in Ico (-A) (-A'), |ch.PsiT S (cs (φ k)) (gs (φ k)) u - G u| ≤
              ∫ u in Ico (-A) (-A'), (|ch.PsiT S (cs (φ k)) (gs (φ k)) u| + |G u|) :=
            setIntegral_mono_on
              (hint.integrableOn.congr_fun (fun u hu => by
                have hmemA : u ∈ Icc (-A) A := ⟨hu.1, by linarith only [hu.2, hA'_pos, hA'_le_A]⟩
                simp [indPsi, indicator_of_mem hmemA]) measurableSet_Ico)
              ((hPsiT_L_int.mono_set Ico_subset_Icc_self).add hG_int.abs.integrableOn) measurableSet_Ico
              fun u _ => abs_sub _ _
          rw [integral_add (hPsiT_L_int.mono_set Ico_subset_Icc_self) hG_int.abs.integrableOn] at h1
          rwa [integral_Icc_eq_integral_Ico]
        have hPsiT_Icc_le : ∫ u in Icc (-A) (-A'), |ch.PsiT S (cs (φ k)) (gs (φ k)) u| ≤
            ∫ u in Iio (-A'), |F k u| := by
          rw [ch.integral_abs_PsiT_Icc S hc_pos hdisc_k (by linarith only [hA'_le_A]) le_rfl
            (by linarith only [hA'_pos, hA'_le_A]) (gs (φ k)), (hF_props k).2.2.2,
            integral_Icc_eq_integral_Ioc]
          have hanti := (ch.xic_real_properties hc_pos hdisc_k).2
          have hx_ge : cs (φ k) * (ch.xic (cs (φ k)) (A' : ℂ)).re ≤
              cs (φ k) * (ch.xic (cs (φ k)) ((-A' : ℝ) : ℂ)).re :=
            mul_le_mul_of_nonneg_left (hanti ⟨by linarith only [hA'_le_A], by linarith only [hA'_pos, hA'_le_A]⟩
              ⟨by linarith only [hA'_pos, hA'_le_A], hA'_le_A⟩ (by linarith only [hA'_pos])).le hc_pos.le
          exact setIntegral_mono_set
            (hPsi_abs_int.mono_set fun _ hx => lt_of_lt_of_le (hxMin_pos_all k) (hx_ge.trans hx.le))
            (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall Ioc_subset_Ioi_self)
        have hF_Iio_le : ∫ u in Iio (-A'), |F k u| ≤ (∫ u : ℝ, |F k u - G u|) + ∫ u in Iio (-A'), |G u| := by
          have h1 : ∫ u in Iio (-A'), |F k u| ≤ ∫ u in Iio (-A'), (|F k u - G u| + |G u|) :=
            setIntegral_mono_on (hF_props k).1.abs.integrableOn
              (((hF_props k).1.sub hG_int).abs.integrableOn.add hG_int.abs.integrableOn) measurableSet_Iio
              fun u _ => by have := abs_add_le (F k u - G u) (G u); simpa using this
          have hadd := integral_add (μ := volume.restrict (Iio (-A')))
            (f := fun u => |F k u - G u|) (g := fun u => |G u|)
            ((hF_props k).1.sub hG_int).abs.integrableOn hG_int.abs.integrableOn
          have h2 : ∫ u in Iio (-A'), |F k u - G u| ≤ ∫ u : ℝ, |F k u - G u| :=
            setIntegral_le_integral ((hF_props k).1.sub hG_int).abs (Eventually.of_forall fun _ => abs_nonneg _)
          linarith only [h1, hadd, h2]
        have hG_sum : (∫ u in Iio (-A), |G u|) + ∫ u in Ico (-A) (-A'), |G u| = ∫ u in Iio (-A'), |G u| := by
          rw [← setIntegral_union hdL measurableSet_Ico hG_int.abs.integrableOn hG_int.abs.integrableOn, ← hIio_eq]
        linarith only [hspL, hco_le, hPsiT_Icc_le, hF_Iio_le, hG_sum]
      have hright_le : ∫ u in Ioi A', |indPsi u - G u| ≤
          (∫ u in Ioi A', |G u|) + ftEta C0 1 N0 q A' + 2 * A * C0 * Real.exp (-κ * cs (φ k)) := by
        have hIoi_eq : Ioi A' = Ioc A' A ∪ Ioi A := by
          ext u; simp only [mem_Ioi, mem_union, mem_Ioc]
          constructor
          · intro h; by_cases hA : u ≤ A; exact Or.inl ⟨h, hA⟩; exact Or.inr (not_le.mp hA)
          · rintro (⟨h, _⟩ | h); exact h; exact lt_of_le_of_lt hA'_le_A h
        have hdR : Disjoint (Ioc A' A) (Ioi A) :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h2 h1.2
        have hspR : ∫ u in Ioi A', |indPsi u - G u| =
            (∫ u in Ioc A' A, |indPsi u - G u|) + ∫ u in Ioi A, |G u| := by
          rw [hIoi_eq, setIntegral_union hdR measurableSet_Ioi hint.integrableOn hint.integrableOn]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
          have hnot : u ∉ Icc (-A) A := fun h => not_lt.mpr h.2 hu
          simp [indPsi, indicator_of_notMem hnot]
        let rem := C0 * Real.exp (-κ * cs (φ k))
        have heta_int : IntegrableOn (fun u => C0 * ftEtaIntegrand 1 N0 q u) (Ioc A' A) :=
          IntegrableOn.mono_set ((ftEtaIntegrand_integrableOn hA'_pos zero_le_one hH2.N0_nonneg hH2.q_nonneg).const_mul C0)
            Ioc_subset_Ioi_self
        have hptR : ∀ u ∈ Ioc A' A, |indPsi u - G u| ≤
            C0 * ftEtaIntegrand 1 N0 q u + rem + |G u| := by
          intro u hu
          have hmemA : u ∈ Icc (-A) A := ⟨by linarith only [hu.1, hA'_pos, hA'_le_A], hu.2⟩
          have hu_pos : 0 < u := lt_trans hA'_pos hu.1
          have h1 : |indPsi u - G u| ≤ |ch.PsiT S (cs (φ k)) (gs (φ k)) u| + |G u| := by
            rw [show indPsi u = ch.PsiT S (cs (φ k)) (gs (φ k)) u from indicator_of_mem hmemA _]
            exact abs_sub _ _
          have hrem_u := ((hN0 (φ k) (Nat.le_add_left _ _)).2.2.2.1 u (abs_le.mpr hmemA)).2
          have hnotcut : ¬ ((u : ℂ).im = 0 ∧ (u : ℂ).re ≤ 0) := by
            simp only [Complex.ofReal_re, not_and, not_le]; intro _; exact hu_pos
          have hbd_u := (hN0 (φ k) (Nat.le_add_left _ _)).2.2.2.2 (u : ℂ)
            (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hmemA) hnotcut
          have hre_le : |(Ψh (φ k) (u : ℂ)).re| ≤ ‖Ψh (φ k) (u : ℂ)‖ := Complex.abs_re_le_norm _
          have hsqrt_u : (((u : ℂ) ^ (1 / 2 : ℂ)).re) = √u := by
            have hcp := Complex.ofReal_cpow hu_pos.le (1 / 2 : ℝ)
            have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
            rw [← hcast, ← hcp, Complex.ofReal_re, Real.sqrt_eq_rpow]
          have hnorm_u : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
          have hς_k := (hN0 (φ k) (Nat.le_add_left _ _)).2.1
          have henv_le : ‖Ψh (φ k) (u : ℂ)‖ ≤ C0 * ftEtaIntegrand 1 N0 q u := by
            refine hbd_u.trans ?_
            rw [(airyEnv_ofReal_pos hu_pos).1, hsqrt_u, hnorm_u]
            unfold ftEtaIntegrand
            have hpow_eq : (√u) ^ (-q) = u ^ (-(q / 2)) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu_pos.le]; congr 1; ring
            rw [hpow_eq, Real.exp_add]
            have hexp_ς : Real.exp (ς (cs (φ k)) * √u) ≤ Real.exp (1 * √u) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hς_k (Real.sqrt_nonneg u))
            have hnn1 : 0 ≤ Real.exp (-(4 / 3 : ℝ) * u ^ (3 / 2 : ℝ)) := (Real.exp_pos _).le
            have hnn2 : 0 ≤ (1 + u) ^ N0 := by positivity
            have hnn3 : 0 ≤ u ^ (-(q / 2)) := by positivity
            have hprod1 : C0 * Real.exp (-(4 / 3 : ℝ) * u ^ (3 / 2 : ℝ)) * Real.exp (ς (cs (φ k)) * √u) *
                (1 + u) ^ N0 * u ^ (-(q / 2)) ≤
                C0 * Real.exp (-(4 / 3 : ℝ) * u ^ (3 / 2 : ℝ)) * Real.exp (1 * √u) *
                (1 + u) ^ N0 * u ^ (-(q / 2)) := by gcongr
            linarith only [hprod1]
          have hPsi_le : |ch.PsiT S (cs (φ k)) (gs (φ k)) u| ≤ C0 * ftEtaIntegrand 1 N0 q u + rem := by
            have htri := abs_add_le (ch.PsiT S (cs (φ k)) (gs (φ k)) u - (Ψh (φ k) (u : ℂ)).re)
              ((Ψh (φ k) (u : ℂ)).re)
            simp only [sub_add_cancel] at htri
            linarith only [htri, hrem_u, hre_le, henv_le]
          linarith only [h1, hPsi_le]
        have hIoc_le : ∫ u in Ioc A' A, |indPsi u - G u| ≤
            (∫ u in Ioc A' A, C0 * ftEtaIntegrand 1 N0 q u) + (A - A') * rem + ∫ u in Ioc A' A, |G u| := by
          have hrem_int : IntegrableOn (fun _ : ℝ => rem) (Ioc A' A) :=
            continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
          have h1 := setIntegral_mono_on hint.integrableOn
            ((heta_int.add hrem_int).add hG_int.abs.integrableOn) measurableSet_Ioc hptR
          have hadd1 := integral_add (μ := volume.restrict (Ioc A' A))
            (f := fun u => C0 * ftEtaIntegrand 1 N0 q u + rem) (g := fun u => |G u|)
            (heta_int.add hrem_int) hG_int.abs.integrableOn
          have hadd2 := integral_add (μ := volume.restrict (Ioc A' A))
            (f := fun u => C0 * ftEtaIntegrand 1 N0 q u) (g := fun _ => rem)
            heta_int hrem_int
          have hconst : ∫ _u in Ioc A' A, rem = (A - A') * rem := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith only [hA'_le_A])]
          dsimp only [Pi.add_apply] at h1
          linarith only [h1, hadd1, hadd2, hconst]
        have heta_le : ∫ u in Ioc A' A, C0 * ftEtaIntegrand 1 N0 q u ≤ ftEta C0 1 N0 q A' := by
          rw [integral_const_mul]
          unfold ftEta
          refine mul_le_mul_of_nonneg_left ?_ hC0.le
          exact setIntegral_mono_set (ftEtaIntegrand_integrableOn hA'_pos zero_le_one hH2.N0_nonneg hH2.q_nonneg)
            (by
              show ∀ᵐ v ∂volume.restrict (Ioi A'), 0 ≤ ftEtaIntegrand 1 N0 q v
              rw [ae_restrict_iff' measurableSet_Ioi]
              exact Eventually.of_forall fun v hv => ftEtaIntegrand_nonneg (lt_trans hA'_pos hv))
            (Eventually.of_forall Ioc_subset_Ioi_self)
        have hG_sumR : (∫ u in Ioc A' A, |G u|) + ∫ u in Ioi A, |G u| = ∫ u in Ioi A', |G u| := by
          rw [← setIntegral_union hdR measurableSet_Ioi hG_int.abs.integrableOn hG_int.abs.integrableOn, ← hIoi_eq]
        have hrem_le : (A - A') * rem ≤ 2 * A * rem := by
          have hrem_nn : 0 ≤ rem := by positivity
          nlinarith only [hA'_pos, hA'_le_A, hrem_nn]
        have hrem_eq : 2 * A * rem = 2 * A * C0 * Real.exp (-κ * cs (φ k)) := by dsimp only [rem]; ring
        linarith only [hspR, hIoc_le, heta_le, hG_sumR, hrem_le, hrem_eq]
      linarith only [hsplit, hmid_le, hleft_le, hright_le]
    · rw [integral_undef hint]
      have h1 : 0 ≤ ∫ u : ℝ, |F k u - G u| := integral_nonneg fun _ => abs_nonneg _
      have h2 : 0 ≤ ∫ u in Iio (-A'), |G u| := setIntegral_nonneg measurableSet_Iio fun _ _ => abs_nonneg _
      have h3 : 0 ≤ ∫ u in Ioi A', |G u| := setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _
      have h4 : 0 ≤ ftEta C0 1 N0 q A' := mul_nonneg hC0.le
        (setIntegral_nonneg measurableSet_Ioi fun v hv => ftEtaIntegrand_nonneg (by
          have hv' : A' < v := hv; linarith only [hA'_gt1, hv']))
      have h5 : 0 ≤ 2 * A * C0 * Real.exp (-κ * cs (φ k)) := by unfold A discRadius; positivity
      linarith only [h1, h2, h3, h4, h5]
  exact ⟨hG_l1_eq, hmass_lim, hL1_ind⟩

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_L2

end FormalResearch.ModularBootstrap.FoldTip
