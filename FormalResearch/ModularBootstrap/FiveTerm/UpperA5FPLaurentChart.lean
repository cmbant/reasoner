module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurentTip
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurent
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5TipE

/-! # A5 step R4: odd-Laurent structure of the slit vacuum primitive in the strip height `τ`

`bandRegularPrimitive (y(x(τ))) = (τ√τ)⁻¹ Ha(τ)`, `bandTipPrimitive (y(x(τ))) = (τ√τ)⁻¹ Hb(τ)` for `0 < τ < r₀`, with `Ha, Hb ∈ C²(ℝ)`
(`c`-free).  Proof: `τ` has derivative `1` at `ξ_*`, so it has a `C³` local inverse `g` equal to `langerTauInv` on `[0, ε)`;
`Qt = Q ∘ g` (`yOfX_sq_smooth`) vanishes simply at `0` and `laurent_abstract` applies.
Class: proved. -/

@[expose] public section

open Set Filter Topology Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurentChart

open FiveTerm.UpperDesign UpperA5FPLaurentTip UpperA5Slit FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Upper.Ramped FiveTerm.OuterStrip

/-- A `C³` local inverse of `τ` near `ξ_*` that agrees with `langerTauInv` on `[0, ε)`. -/
theorem local_inverse : ∃ (g : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ContDiffAt ℝ 3 g 0 ∧ HasDerivAt g 1 0 ∧ g 0 = xiStar ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), langerTau (g s) = s) ∧
    ∀ s, 0 ≤ s → s < ε → g s = langerTauInv s := by
  have hca : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) langerTau xiStar :=
    (contDiffOn_langerTau 3).contDiffAt (Ioi_mem_nhds xiStar_pos)
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
  have hf' : HasFDerivAt langerTau (f' : ℝ →L[ℝ] ℝ) xiStar := by
    have := hasDerivAt_langerTau_xiStar.hasFDerivAt
    convert this using 1
    ext; simp [f']
  have hn : ((3 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_num
  have hsf := hca.hasStrictFDerivAt hf' hn
  have hτ0 : langerTau xiStar = 0 := langerTau_xiStar
  have hgimg : hca.localInverse hf' hn (langerTau xiStar) = xiStar := hca.localInverse_apply_image hf' hn
  have hgcd := hca.to_localInverse hf' hn
  rw [hτ0] at hgimg hgcd
  have hright := hsf.eventually_right_inverse
  rw [hτ0] at hright
  have hgd : HasDerivAt (hca.localInverse hf' hn) 1 0 := by
    have := hsf.to_localInverse.hasFDerivAt.hasDerivAt
    rw [hτ0] at this
    have e : (f'.symm : ℝ →L[ℝ] ℝ) 1 = 1 := by simp [f']
    rw [e] at this
    exact this
  have hgc : ContinuousAt (hca.localInverse hf' hn) 0 := hgd.continuousAt
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < hca.localInverse hf' hn s :=
    hgc.eventually (lt_mem_nhds (by rw [hgimg]; exact xiStar_pos))
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < hca.localInverse hf' hn s ∧
      langerTau (hca.localInverse hf' hn s) = s := hpos.and hright
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨hca.localInverse hf' hn, ε, hε, hgcd.of_le (by norm_num), hgd, hgimg, hright, ?_⟩
  intro s hs0 hsε
  have hd : dist s 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact hsε
  obtain ⟨h1, h2⟩ := hεU hd
  have h3 : xiStar ≤ langerTauInv s := (langerTauInv_spec hs0).1
  have h4 : 0 < langerTauInv s := lt_of_lt_of_le xiStar_pos h3
  exact langerTau_strictMonoOn.injOn h1 h4 (h2.trans (langerTau_langerTauInv hs0).symm)

/-- **Odd-Laurent structure** of the slit vacuum primitives in the strip height. -/
theorem tip_primitive_laurent : ∃ r0 : ℝ, 0 < r0 ∧ ∃ Ha Hb : ℝ → ℝ, ContDiff ℝ 2 Ha ∧ ContDiff ℝ 2 Hb ∧
    Ha 0 = 0 ∧ deriv Ha 0 = -(√(π / (2 * √2)))⁻¹ ∧
    Hb 0 = -(1 / 3) * (√(π / (2 * √2)) * (π / (2 * √2)))⁻¹ ∧
    ∀ τ ∈ Ioo (0 : ℝ) r0,
      bandRegularPrimitive (yOfX (langerTauInv τ)) = (τ * √τ)⁻¹ * Ha τ ∧
      bandTipPrimitive (yOfX (langerTauInv τ)) = (τ * √τ)⁻¹ * Hb τ := by
  obtain ⟨g, ε, hε, hgc, hgd, hg0, -, hgeq⟩ := local_inverse
  obtain ⟨Q, hQc, hQeq, hQ0, hQd⟩ := yOfX_sq_smooth
  have hQt : ContDiffAt ℝ 3 (Q ∘ g) 0 := (hQc.contDiffAt (x := g 0)).comp 0 hgc
  have hev := hQt.eventually (by simp)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.eventually_nhds_iff.mp hev
  have hQt0 : (Q ∘ g) 0 = 0 := by simp [hg0, hQ0]
  have hQtd : HasDerivAt (Q ∘ g) (π / (2 * √2)) 0 := by
    have := (hg0 ▸ hQd : HasDerivAt Q (π / (2 * √2)) (g 0)).comp 0 hgd
    simpa using this
  have hder : deriv (Q ∘ g) 0 = π / (2 * √2) := hQtd.deriv
  have hpos : 0 < deriv (Q ∘ g) 0 := by rw [hder]; positivity
  have hon : ContDiffOn ℝ 3 (Q ∘ g) (Ioo (-(min ρ ε)) (min ρ ε)) := by
    intro τ hτ
    refine ContDiffAt.contDiffWithinAt (hρU ?_)
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr ⟨by linarith [hτ.1, min_le_left ρ ε], by linarith [hτ.2, min_le_left ρ ε]⟩
  obtain ⟨r', hr', Ha, Hb, hHa, hHb, hA0, hAd, hB0, -, hmain⟩ :=
    laurent_abstract (lt_min hρ hε) hon hQt0 hpos
  rw [hder] at hAd hB0
  refine ⟨min r' (min ρ ε), lt_min hr' (lt_min hρ hε), Ha, Hb, hHa, hHb, hA0, hAd, hB0, ?_⟩
  intro τ hτ
  obtain ⟨hτ0, hτ1⟩ := hτ
  have hτr : τ < r' := lt_of_lt_of_le hτ1 (min_le_left _ _)
  have hτε : τ < ε := lt_of_lt_of_le hτ1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨-, h1, h2⟩ := hmain τ ⟨hτ0, hτr⟩
  have hge : xiStar ≤ langerTauInv τ := (langerTauInv_spec hτ0.le).1
  have hy : √((Q ∘ g) τ) = yOfX (langerTauInv τ) := by
    simp only [Function.comp, hgeq τ hτ0.le hτε]
    rw [← hQeq _ hge]
    exact Real.sqrt_sq (Real.sqrt_nonneg _)
  rw [hy] at h1 h2
  exact ⟨h1, h2⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurentChart.tip_primitive_laurent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_primitive_laurent

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurentChart
