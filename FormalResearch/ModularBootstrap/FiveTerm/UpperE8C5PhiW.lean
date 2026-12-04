module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5VReg

/-!
# FIVE-U package E8, part 44: `phiF` is a `WeightOn` function of `s = r/(x - ξ_*)` (step C5.2d)

`phiF_weightOn`: for `r > 0` there is `C` such that for every `A` and `δ ∈ (0, 1/4]`, `s ↦ phiF δ (ξ_* + r/s)` is a `WeightOn A` function of constant `C`.
Assembled from `N_regX` (`cosh πx - √2`), the smooth factor `1/(cosh πx + √2)` (`regX_of_C2`), `v = N/(cosh πx + √2)`, `y³ = v^{3/2}`
(`WeightOn.rpow`), `phiF δ = y³ gS(·, δ)` (`phiF_eq_gS`, `gS_regX`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign OuterStrip

/-- Functions equal for all `s > 0` have the same `WeightOn` structure. -/
lemma WeightOn.congr_pos {A : ℝ} {w w' w1 w2 : ℝ → ℝ} {C : ℝ} (h : WeightOn A w w1 w2 C)
    (he : ∀ s : ℝ, 0 < s → w s = w' s) : WeightOn A w' w1 w2 C := by
  refine ⟨h.c0, fun a ha haA => ?_, h.d1, fun a ha haA => ?_, fun a ha haA => ?_, fun a ha haA => ?_⟩
  · refine (h.d0 a ha haA).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < a by linarith)] with s hs using (he s hs).symm
  · rw [← he a (by linarith)]; exact h.pos a ha haA
  · rw [← he a (by linarith)]; exact h.b1 a ha haA
  · rw [← he a (by linarith)]; exact h.b2 a ha haA

lemma invCosh_contDiffAt {x : ℝ} : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => 1 / (Real.cosh (π * p.1) + √2)) (x, (0 : ℝ)) := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  refine ContDiffAt.div contDiffAt_const ?_ (by have := Real.cosh_pos (π * x); positivity)
  exact ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_fst)).add contDiff_const).contDiffAt

/-- **`phiFOf D` is a `WeightOn` function of `s = r/(x - ξ_*)`.** -/
theorem phiFOf_weightOn (D : OuterStrip.UpperDatum) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ), ∀ δ ∈ Ioc (0 : ℝ) (1 / 4),
    ∃ w1 w2 : ℝ → ℝ, WeightOn A (fun s => phiFOf D δ (xiStar + r / s)) w1 w2 C := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨Cg, hCg, hg⟩ := gSOf_regX D hr
  obtain ⟨Ch, hCh, hh⟩ := regX_of_C2 (x0 := xiStar) (r := r) (D := {(0 : ℝ)}) hr isCompact_singleton
    ⟨0, rfl⟩ (G := fun p : ℝ × ℝ => 1 / (Real.cosh (π * p.1) + √2))
    (fun p hp => by
      obtain ⟨_, hp2⟩ := hp
      have : p.2 = 0 := hp2
      have h := invCosh_contDiffAt (x := p.1)
      rwa [← this] at h)
    (fun p _ => by have := Real.cosh_pos (π * p.1); positivity)
  have hN := N_regX hr
  have hWN := hN.toWeightOn hr 0
  have hWh := (hh 0 rfl).toWeightOn hr 0
  have hv := hWN.mul hWh
  have hy := hv.rpow (3 / 2 : ℝ)
  set C1 : ℝ := 3 * (Real.sinh (π * (xiStar + r)) + π * Real.cosh (π * (xiStar + r)) * r) with hC1
  set C2 : ℝ := 3 * Ch with hC2
  set Cv : ℝ := C1 + C2 + 2 * C1 * C2 with hCv
  set Cy : ℝ := |(3 / 2 : ℝ)| * Cv + |(3 / 2 : ℝ)| * |(3 / 2 : ℝ) - 1| * Cv ^ 2 + |(3 / 2 : ℝ)| * Cv with hCy
  set Cg' : ℝ := 3 * Cg with hCg'
  have hC10 : 0 ≤ C1 := hWN.c0
  have hCv0 : 0 ≤ Cv := hv.c0
  have hCy0 : 0 ≤ Cy := hy.c0
  refine ⟨Cy + Cg' + 2 * Cy * Cg', by positivity, fun A δ hδ => ?_⟩
  have hWN := hN.toWeightOn hr A
  have hWh := (hh 0 rfl).toWeightOn hr A
  have hy := (hWN.mul hWh).rpow (3 / 2 : ℝ)
  have hgδ := (hg δ ⟨hδ.1.le, hδ.2⟩).toWeightOn hr A
  have hP := hy.mul hgδ
  refine ⟨_, _, hP.congr_pos fun s hs => ?_⟩
  have hx : xiStar < xiStar + r / s := by
    have : 0 < r / s := by positivity
    linarith
  have hδ1 : δ < 1 := by linarith [hδ.2]
  rw [phiFOf_eq_gSOf D hδ.1 hδ1 hx]
  obtain ⟨hy0, _⟩ := FiveTerm.UpperE1.yOfX_mem hx
  have hy2 : yOfX (xiStar + r / s) ^ 2 = vv (xiStar + r / s) := FiveTerm.UpperE1.yOfX_sq_eq hx.le
  show ((Real.cosh (π * (xiStar + r / s)) - √2) * (1 / (Real.cosh (π * (xiStar + r / s)) + √2))) ^ (3 / 2 : ℝ) *
      gSOf D (xiStar + r / s, δ) = yOfX (xiStar + r / s) ^ 3 * gSOf D (xiStar + r / s, δ)
  have hvv : (Real.cosh (π * (xiStar + r / s)) - √2) * (1 / (Real.cosh (π * (xiStar + r / s)) + √2)) =
      yOfX (xiStar + r / s) ^ 2 := by rw [hy2]; unfold vv; ring
  rw [hvv, ← Real.rpow_natCast (yOfX (xiStar + r / s)) 2, ← Real.rpow_mul hy0.le]
  norm_num

/-- **`phiF` is a `WeightOn` function of `s = r/(x - ξ_*)`.** -/
theorem phiF_weightOn {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ), ∀ δ ∈ Ioc (0 : ℝ) (1 / 4),
    ∃ w1 w2 : ℝ → ℝ, WeightOn A (fun s => phiF δ (xiStar + r / s)) w1 w2 C :=
  phiFOf_weightOn virasoroUpperDatum hr

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.phiF_weightOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phiF_weightOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
