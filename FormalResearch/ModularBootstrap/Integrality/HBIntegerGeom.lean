module

public import FormalResearch.ModularBootstrap.Integrality.HBSiteMass
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBLower

/-!
# Geometry of the prescribed sites below the threshold (`int:hb-integer`)

For a strict Hermite--Biehler level `D` and a site family `F`, all prescribed sites `F.s c z`
(`z ∈ D.S`, `z ≠ t_m`) lie, for large `c`, in a window `[ξ̄ c - Λ r, B(c) - η)` with `r = c^{1/3}`,
`0 ≤ η ≤ 1`, strictly below the terminal threshold, because `t_m` is the smallest element of `S`
(`ShellHBData.tm_min`) and `F.s_asymp`, `src_hb_threshold` locate the sites and `B` at the levels
`ξ̄ c - c_* z c^{1/3}` and `ξ̄ c - c_* t_m c^{1/3}` up to `o(c^{1/3})`.

All statements are **proved**.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.TwoLevel
open FormalResearch.SignUncertainty

/-- The half-width `Λ = c_* (|t_m| + ∑_{z ∈ S} |z|) + 2` of the window `ξ̄ c ± Λ c^{1/3}` containing
`B(c)` and the prescribed sites. -/
noncomputable def hbWin (D : ShellHBData) : ℝ := cStar * (|D.tm| + ∑ z ∈ D.S, |z|) + 2

lemma hbWin_ge_two (D : ShellHBData) : 2 ≤ hbWin D := by
  unfold hbWin
  have := cStar_pos
  have : 0 ≤ ∑ z ∈ D.S, |z| := Finset.sum_nonneg fun z _ => abs_nonneg z
  have : 0 ≤ cStar * (|D.tm| + ∑ z ∈ D.S, |z|) := by positivity
  linarith

/-- A cube-root bound: `1 ≤ c ⇒ 1 ≤ c^{1/3}`. -/
lemma one_le_rpow_third {c : ℝ} (hc : 1 ≤ c) : 1 ≤ c ^ ((1 : ℝ) / 3) :=
  Real.one_le_rpow hc (by norm_num)

/-- The terminal threshold lies in the window `ξ̄ c ± Λ c^{1/3}`, also after subtracting `η ≤ 1`. -/
lemma hb_threshold_window (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop, 1 ≤ c ∧ ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      xiBar * c - hbWin D * c ^ ((1 : ℝ) / 3) ≤ F.B C c - η ∧
        F.B C c ≤ xiBar * c + hbWin D * c ^ ((1 : ℝ) / 3) := by
  filter_upwards [src_hb_threshold C D F one_pos, eventually_ge_atTop (1 : ℝ)] with c hB hc1
  refine ⟨hc1, fun η hη0 hη1 => ?_⟩
  set r : ℝ := c ^ ((1 : ℝ) / 3) with hr
  have hr1 : 1 ≤ r := one_le_rpow_third hc1
  have hcs := cStar_pos
  have hsum : 0 ≤ ∑ z ∈ D.S, |z| := Finset.sum_nonneg fun z _ => abs_nonneg z
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have h1 : cStar * D.tm * r ≤ cStar * |D.tm| * r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hcs.le) hr0
  have h2 : cStar * (-D.tm) * r ≤ cStar * |D.tm| * r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (neg_le_abs _) hcs.le) hr0
  have h3 : 0 ≤ cStar * (∑ z ∈ D.S, |z|) * r := by positivity
  obtain ⟨hl, hu⟩ := hB
  unfold levelTime at hl hu
  rw [← hr] at hl hu
  unfold hbWin
  constructor
  · nlinarith
  · nlinarith

/-- Each prescribed site lies in `[ξ̄ c - Λ c^{1/3}, B(c) - η)`, `0 ≤ η ≤ 1`, for large `c`. -/
lemma hb_site_window (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop, 1 ≤ c ∧ ∀ z ∈ D.S, z ≠ D.tm → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      xiBar * c - hbWin D * c ^ ((1 : ℝ) / 3) ≤ F.s c z ∧ F.s c z < F.B C c - η := by
  have h : ∀ᶠ c : ℝ in atTop, ∀ z ∈ D.S, z ≠ D.tm → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      xiBar * c - hbWin D * c ^ ((1 : ℝ) / 3) ≤ F.s c z ∧ F.s c z < F.B C c - η := by
    rw [Filter.eventually_all_finset]
    intro z hz
    by_cases hzt : z = D.tm
    · exact Eventually.of_forall fun c h => absurd hzt h
    have hzgt : D.tm < z := lt_of_le_of_ne (D.tm_min z hz) (Ne.symm hzt)
    have hcs := cStar_pos
    set ε : ℝ := min 1 (cStar * (z - D.tm) / 4) with hε
    have hε0 : 0 < ε := lt_min one_pos (by have := sub_pos.2 hzgt; positivity)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ cStar * (z - D.tm) / 4 := min_le_right _ _
    have hrlarge : ∀ᶠ c : ℝ in atTop, 1 / ε ≤ c ^ ((1 : ℝ) / 3) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop _
    filter_upwards [F.s_asymp z hz hzt ε hε0, src_hb_threshold C D F hε0, hrlarge,
      eventually_ge_atTop (1 : ℝ)] with c hs hB hrl hc1 _ η hη0 hη1
    set r : ℝ := c ^ ((1 : ℝ) / 3) with hr
    have hr1 : 1 ≤ r := one_le_rpow_third hc1
    have hηr : η ≤ ε * r := by
      have : 1 ≤ ε * r := by rwa [div_le_iff₀ hε0, mul_comm] at hrl
      linarith
    have hsum : z ≤ ∑ y ∈ D.S, |y| := (le_abs_self z).trans (Finset.single_le_sum
      (f := fun y => |y|) (fun y _ => abs_nonneg y) hz)
    have habs : 0 ≤ |D.tm| := abs_nonneg _
    have hr0 : (0 : ℝ) ≤ r := by linarith
    have h1 : cStar * z * r ≤ cStar * (∑ y ∈ D.S, |y|) * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hcs.le) hr0
    have h4 : 0 ≤ cStar * |D.tm| * r := by positivity
    have h5 : ε * r ≤ r := by nlinarith
    obtain ⟨hl, hu⟩ := hB
    obtain ⟨hs1, hs2⟩ := abs_le.1 hs
    unfold levelTime at hl hu hs1 hs2
    rw [← hr] at hl hu hs1 hs2
    have hgap : cStar * (z - D.tm) / 4 * r ≥ ε * r := mul_le_mul_of_nonneg_right hε2 hr0
    unfold hbWin
    constructor
    · nlinarith
    · nlinarith
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with c hc hc1
  exact ⟨hc1, hc⟩

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_site_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_site_window

end FormalResearch.ModularBootstrap.Integrality
