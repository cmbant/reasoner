module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TauJet
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Ch
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Taper

/-!
# FIVE-U package E1, the jet of `τ̂` with lower bound on the slope (Lemma C11 (1), taper derivative clauses)

`tauHat_jet2`: for `c` large there are `t1, t2, t3` (the derivative chain of `τ̂` on `x > ξ_*`) with, for
`ξ_* + K_w/c < x ≤ ξ_* + 1` (`r = x - ξ_*`): `1/2 ≤ t1 ≤ B`, `|t2| ≤ B (1 + c^{-1} r^{-2})`, `|t3| ≤ B (1 + c^{-1} r^{-3})`.
Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- A one-sided Lipschitz lower bound `(v - u)/2 ≤ f v - f u` gives `f' ≥ 1/2`. -/
lemma half_le_deriv {f : ℝ → ℝ} {f' x lo : ℝ} (hd : HasDerivAt f f' x) (hlo : lo < x)
    (h : ∀ u v : ℝ, lo ≤ u → u ≤ v → v ≤ x → (v - u) / 2 ≤ f v - f u) : 1 / 2 ≤ f' := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have ht' : Tendsto (slope f x) (𝓝[<] x) (𝓝 f') := ht.mono_left (nhdsLT_le_nhdsNE x)
  refine ge_of_tendsto ht' ?_
  have hev : ∀ᶠ y in 𝓝[<] x, lo < y ∧ y < x := by
    have h1 : ∀ᶠ y in 𝓝[<] x, y < x := self_mem_nhdsWithin
    have h2 : ∀ᶠ y in 𝓝[<] x, lo < y :=
      (show ∀ᶠ y in 𝓝 x, lo < y from Ioi_mem_nhds hlo).filter_mono nhdsWithin_le_nhds
    exact h2.and h1
  filter_upwards [hev] with y hy
  have := h y x hy.1.le hy.2.le le_rfl
  rw [slope_def_field, le_div_iff_of_neg (by linarith [hy.2])]
  linarith

/-- The jet of `τ̂` with slope `≥ 1/2` away from the tip, over `D : OuterTipDatum`. -/
theorem tauHatOf_jet2 (D : OuterTipDatum) (P : CutoffParams) : ∃ B Kw : ℝ, 1 ≤ B ∧ 1 ≤ Kw ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∃ t1 t2 t3 : ℝ → ℝ, (∀ x : ℝ, xiStar < x → Ch (tauHatOf D P c) t1 t2 t3 x) ∧
      ∀ x : ℝ, xiStar + Kw / c < x → x ≤ xiStar + 1 →
        1 / 2 ≤ t1 x ∧ |t1 x| ≤ B ∧ |t2 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 2)⁻¹) ∧
          |t3 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 3)⁻¹) := by
  obtain ⟨Bτ, BΨ, hBτ, hBΨ, c1j, hc1j, hj⟩ := tauHatOf_jet D P
  obtain ⟨K, c1w, hK, hc1w, hlip⟩ := tauHatOf_lip_below D P
  refine ⟨Bτ + BΨ + 1, max K 1, by linarith, le_max_right _ _, max c1j c1w, le_trans hc1j (le_max_left _ _),
    fun c hc => ?_⟩
  have hcj : c1j ≤ c := (le_max_left _ _).trans hc
  have hcw : c1w ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  obtain ⟨t1, t2, t3, hch, hb⟩ := hj c hcj
  refine ⟨t1, t2, t3, fun x hx => hch x hx, fun x hx1 hx2 => ?_⟩
  have hKc : max K 1 / c ≥ K / c := div_le_div_of_nonneg_right (le_max_left _ _) hc0.le
  have h1c : 1 / c ≤ max K 1 / c := div_le_div_of_nonneg_right (le_max_right _ _) hc0.le
  have hxs : xiStar < x := by
    have : 0 < max K 1 / c := by positivity
    linarith
  have hr0 : 0 < x - xiStar := sub_pos.mpr hxs
  have hr1 : x - xiStar ≤ 1 := by linarith
  obtain ⟨b0, b1, b2, b3, d1, d2, d3⟩ := hb x hxs hr1
  have hcr : 1 ≤ c * (x - xiStar) := by
    have : 1 / c < x - xiStar := by linarith
    rw [div_lt_iff₀ hc0] at this
    linarith
  have hcr' : c⁻¹ * (x - xiStar)⁻¹ ≤ 1 := by
    rw [← mul_inv, inv_le_one₀ (by positivity)]
    linarith
  have p2 : 0 ≤ c⁻¹ * ((x - xiStar) ^ 2)⁻¹ := by positivity
  have p3 : 0 ≤ c⁻¹ * ((x - xiStar) ^ 3)⁻¹ := by positivity
  have hB : 1 ≤ Bτ + BΨ + 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- lower bound for the slope
    refine half_le_deriv (hch x hxs).1 (lo := xiStar + K / c) (by linarith) ?_
    intro u v hu huv hv
    exact hlip c hcw u v hu huv (by linarith)
  · have : |t1 x| ≤ |t1 x - deriv langerTau x| + |deriv langerTau x| := by
      calc |t1 x| = |(t1 x - deriv langerTau x) + deriv langerTau x| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h2 : BΨ * (c⁻¹ * (x - xiStar)⁻¹) ≤ BΨ := by nlinarith only [hcr', hBΨ]
    linarith only [this, b1, d1, h2]
  · have : |t2 x| ≤ |t2 x - deriv (deriv langerTau) x| + |deriv (deriv langerTau) x| := by
      calc |t2 x| = |(t2 x - deriv (deriv langerTau) x) + deriv (deriv langerTau) x| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    nlinarith only [this, b2, d2, p2, hBΨ, hBτ]
  · have : |t3 x| ≤ |t3 x - deriv (deriv (deriv langerTau)) x| + |deriv (deriv (deriv langerTau)) x| := by
      calc |t3 x| = |(t3 x - deriv (deriv (deriv langerTau)) x) + deriv (deriv (deriv langerTau)) x| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    nlinarith only [this, b3, d3, p3, hBΨ, hBτ]

/-- The jet of `τ̂` with slope `≥ 1/2` away from the tip, Virasoro instance of `tauHatOf_jet2`. -/
theorem tauHat_jet2 (P : CutoffParams) : ∃ B Kw : ℝ, 1 ≤ B ∧ 1 ≤ Kw ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∃ t1 t2 t3 : ℝ → ℝ, (∀ x : ℝ, xiStar < x → Ch (tauHat P c) t1 t2 t3 x) ∧
      ∀ x : ℝ, xiStar + Kw / c < x → x ≤ xiStar + 1 →
        1 / 2 ≤ t1 x ∧ |t1 x| ≤ B ∧ |t2 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 2)⁻¹) ∧
          |t3 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 3)⁻¹) := by
  obtain ⟨B, Kw, hB, hKw, c1, hc1, h⟩ := tauHatOf_jet2 virasoroOuterTipDatum P
  refine ⟨B, Kw, hB, hKw, c1, hc1, fun c hc => ?_⟩
  obtain ⟨t1, t2, t3, hch, hb⟩ := h c hc
  refine ⟨t1, t2, t3, fun x hx => ?_, hb⟩
  obtain ⟨d0, d1, d2⟩ := hch x hx
  exact ⟨d0.congr_of_eventuallyEq
    ((show ∀ᶠ y in 𝓝 x, xiStar < y from Ioi_mem_nhds hx).mono fun y hy =>
      (tauHatOf_virasoro P c hy.le).symm), d1, d2⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tauHatOf_jet2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHatOf_jet2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tauHat_jet2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_jet2

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
