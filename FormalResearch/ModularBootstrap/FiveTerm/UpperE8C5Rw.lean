module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5WOn

/-!
# FIVE-U package E8, part 46: `R_δ` is a `WeightOn` function of `s = r/(x - ξ_*)` (step C5.2d, step 1)

`rdel_wOn`: for `r > 0` and `A` there is `C` such that for every `δ ∈ (0, 1/4]` the function `s ↦ R_δ(ξ_* + r/s)` is `WOn A` with constant `C`.
Route: `R_δ⁴ = 1024 v⁵ (1 + (1-δ)² v) (1+v)^{-9} (δ² + (2-δ)² v)^{-1}` (`Rdel_pow4`), with `v = vx(ξ_* + r/s)` a `WOn` function (`vx_wOn`);
the `δ`-dependent coefficients enter only through `WOn.const_mul`/`WOn.const`, so the constant is uniform in `δ`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign OuterStrip

/-- The rational expression in `v` with free positive coefficients has a constant independent of them. -/
lemma wOn_ratio {A : ℝ} {v : ℝ → ℝ} {Cv : ℝ} (hv : WOn A v Cv) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b d : ℝ, 0 < a → 0 < b → 0 < d →
      WOn A (fun s => v s ^ 5 * (1 + a * v s) * ((1 + v s) ^ 9)⁻¹ * (d + b * v s)⁻¹) C := by
  have h1 : WOn A (fun s => 1 + v s) (max 0 Cv) := (WOn.const A one_pos).add hv
  have key : ∀ a b d : ℝ, 0 < a → 0 < b → 0 < d → WOn A
      (fun s => v s ^ 5 * (1 + a * v s) * ((1 + v s) ^ 9)⁻¹ * (d + b * v s)⁻¹) _ := fun a b d ha hb hd =>
    (((hv.pow 5).mul ((WOn.const A one_pos).add (hv.const_mul a ha))).mul (h1.pow 9).inv).mul
      ((WOn.const A hd).add (hv.const_mul b hb)).inv
  exact ⟨_, (key 1 1 1 one_pos one_pos one_pos).c0, key⟩

/-- **`R_δ` is a `WeightOn` function of `s = r/(x - ξ_*)`, uniformly in `δ ∈ (0, 1/4]`.** -/
theorem rdel_wOn {r : ℝ} (hr : 0 < r) (A : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Ioc (0 : ℝ) (1 / 4),
    WOn A (fun s => Rdel δ (xiStar + r / s)) C := by
  obtain ⟨Cv, hv⟩ := vx_wOn hr A
  obtain ⟨C, hC, hR⟩ := wOn_ratio hv
  refine ⟨|(1 / 4 : ℝ)| * C + |(1 / 4 : ℝ)| * |(1 / 4 : ℝ) - 1| * C ^ 2 + |(1 / 4 : ℝ)| * C, by positivity, fun δ hδ => ?_⟩
  have hδ1 : δ < 1 := by linarith [hδ.2]
  have hg := ((hR ((1 - δ) ^ 2) ((2 - δ) ^ 2) (δ ^ 2) (by have : 0 < 1 - δ := by linarith
                                                          positivity) (by have : 0 < 2 - δ := by linarith
                                                                          positivity) (by have := hδ.1; positivity)).const_mul
    1024 (by norm_num)).rpow (1 / 4 : ℝ)
  refine hg.congr_pos fun s hs => ?_
  have hx : xiStar < xiStar + r / s := by have : 0 < r / s := by positivity
                                          linarith
  have hR0 := (FiveTerm.UpperE1.Rdel_facts hx hδ.1 hδ.2).1
  have h4 := UpperE6.Rdel_pow4 hx hδ.1 hδ.2
  have : 1024 * (UpperE6.vx (xiStar + r / s) ^ 5 * (1 + (1 - δ) ^ 2 * UpperE6.vx (xiStar + r / s)) *
      ((1 + UpperE6.vx (xiStar + r / s)) ^ 9)⁻¹ * (δ ^ 2 + (2 - δ) ^ 2 * UpperE6.vx (xiStar + r / s))⁻¹) =
      Rdel δ (xiStar + r / s) ^ 4 := by
    rw [h4]; field_simp
  rw [this, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
  norm_num

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.rdel_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rdel_wOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
