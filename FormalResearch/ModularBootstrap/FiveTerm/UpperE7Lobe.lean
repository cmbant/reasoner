module

public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Ext

/-!
# FIVE-U package E7, part 6: the modulus identity on the tip lobe `|x| < ξ_*`

`EeBdry_modulus_identity` (`OuterS3Bdry`) covers `x ≥ ξ_*`, where `ζ_D(x) = -i y(x)` lies on the slit.  For `|x| < ξ_*` the
boundary value of `ζ_D` is the *real* point `ζ_D(x) = zetaDReal x ∈ (0,1)` (`tendsto_zetaD_real`), and `Im ΔΦ_δ(x) = 0`
(`im_DeltaPhi_real_abs_lt`), so
`ℰ_δ(x) = F_δ(ζ_D(x)) e^{-ΔΦ_δ(x)}` and `‖ℰ_δ(x)‖ e^{Re ΔΦ_δ(x)} = ‖F_δ(ζ_D(x))‖`
(`tendsto_Estripped_real_lt`, `EeBdry_modulus_identity_lobe`, `EeExt_modulus_identity_lobe`).  Class: proved.

Over a datum `D : UpperDatum` the lobe identity is the field `hEeExt_modulus_lobe` and continuity of `F_δ` is the field `hfDelta_cont`.  This file
proves them for the Virasoro datum (`UpperDatum` imports it, so it stays below the datum); the general-weight proofs are
`gwEeExt_modulus_identity_lobe` (`UpperDatumGW`).
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

lemma real_mem_diff {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : (u : ℂ) ∈ closure halfDisc \ singPts := by
  refine ⟨mem_closure_halfDisc (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1]; exact hu.2.le)
    (by simpa using hu.1.le), ?_⟩
  rw [mem_singPts_iff]
  rintro (h | h | h)
  · have := congrArg Complex.re h; simp at this; linarith [hu.1]
  · have := congrArg Complex.re h; simp at this; linarith [hu.1]
  · have := congrArg Complex.re h; simp at this; linarith [hu.2]

lemma hev_zetaD_mem_diff (x : ℝ) :
    ∀ᶠ b in 𝓝[upperHalf] (x : ℂ), zetaD b ∈ closure halfDisc \ singPts := by
  have h1 : ∀ᶠ b in 𝓝[upperHalf] (x : ℂ), 0 < b.im := self_mem_nhdsWithin
  have h2 : ∀ᶠ b in 𝓝[upperHalf] (x : ℂ), b.im < 1 / 2 :=
    nhdsWithin_le_nhds ((Complex.continuous_im.tendsto (x : ℂ)).eventually (gt_mem_nhds (by simp : (x : ℂ).im < 1 / 2)))
  filter_upwards [h1, h2] with b hb0 hb1
  have hm := zetaD_mem_halfDisc hb0 hb1
  exact ⟨subset_closure hm, not_mem_singPts_of_halfDisc hm⟩

/-- **`ℰ_δ(b)` boundary limit on the lobe `|x| < ξ_*`**: `F_δ(ζ_D(x)) e^{-ΔΦ_δ(x)}`. -/
theorem tendsto_Estripped_real_lt {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {x : ℝ} (hx : |x| < xiStar) :
    Tendsto (Estripped δ) (𝓝[upperHalf] (x : ℂ))
      (𝓝 (fDelta Gout δ (zetaDReal x : ℂ) * Complex.exp (-DeltaPhi δ (x : ℂ)))) := by
  have hcont := (fDelta_hAdm gout_outerDatum_g1Out hδ0 (by linarith)).cont
  have hf_lim : Tendsto (fun b => fDelta Gout δ (zetaD b)) (𝓝[upperHalf] (x : ℂ))
      (𝓝 (fDelta Gout δ (zetaDReal x : ℂ))) :=
    (hcont _ (real_mem_diff (zetaDReal_mem hx))).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_zetaD_real hx, hev_zetaD_mem_diff x⟩)
  have hexp_lim : Tendsto (fun b => Complex.exp (-DeltaPhi δ b)) (𝓝[upperHalf] (x : ℂ))
      (𝓝 (Complex.exp (-DeltaPhi δ (x : ℂ)))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_DeltaPhi_real hδ0 hδ1 x).neg
  exact hf_lim.mul hexp_lim

/-- **`EeBdry` modulus identity on the lobe**: `‖ℰ_δ(x)‖ e^{Re ΔΦ_δ(x)} = ‖F_δ(ζ_D(x))‖`, `|x| < ξ_*`. -/
theorem EeBdry_modulus_identity_lobe {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {x : ℝ} (hx : |x| < xiStar) :
    EeBdry δ x = fDelta Gout δ (zetaDReal x : ℂ) * Complex.exp (-DeltaPhi δ (x : ℂ)) ∧
    ‖EeBdry δ x‖ * Real.exp (DeltaPhi δ (x : ℂ)).re = ‖fDelta Gout δ (zetaDReal x : ℂ)‖ := by
  have hlim := tendsto_Estripped_real_lt hδ0 hδ1 hx
  have : NeBot (𝓝[upperHalf] (x : ℂ)) := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    exact ⟨(x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I, by simp [upperHalf]; positivity,
      by rw [dist_eq_norm]; simp; rw [abs_of_pos hε]; exact half_lt_self hε⟩
  have hEe : EeBdry δ x = fDelta Gout δ (zetaDReal x : ℂ) * Complex.exp (-DeltaPhi δ (x : ℂ)) :=
    hlim.limUnder_eq
  refine ⟨hEe, ?_⟩
  rw [hEe, norm_mul, Complex.norm_exp, Complex.neg_re, mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne',
    mul_one]

/-- **`EeExt` modulus identity on the lobe** (companion of `EeExt_modulus_identity`). -/
theorem EeExt_modulus_identity_lobe {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {x : ℝ} (hx : |x| < xiStar) :
    ‖EeExt δ (x : ℂ)‖ * Real.exp (DeltaPhi δ (x : ℂ)).re = ‖fDelta Gout δ (zetaDReal x : ℂ)‖ := by
  have hx' : |(x : ℂ).im| < 1 / 2 := by simp
  have hEe : EeExt δ (x : ℂ) = EeBdry δ x := by
    simp [EeExt, Ee, Complex.schwarzReflect, Eext]
  rw [hEe]
  exact (EeBdry_modulus_identity_lobe hδ0 hδ1 hx).2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.EeExt_modulus_identity_lobe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EeExt_modulus_identity_lobe

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
