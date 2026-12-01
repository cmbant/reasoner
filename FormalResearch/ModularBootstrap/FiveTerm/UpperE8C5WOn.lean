module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5PhiW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Rder

/-!
# FIVE-U package E8, part 45: derivative-free calculus for `WeightOn` (step C5.2d)

`WOn A w C := ∃ w₁ w₂, WeightOn A w w₁ w₂ C`: the derivatives are existentially hidden, so `WOn.mul`, `.add`, `.const_mul`, `.rpow`, `.congr_pos`
are one-line closure lemmas with explicit constants.  `WOn.const` (constants), `vx_wOn`: `v(ξ_* + r/s)` is `WOn` with a constant independent of
nothing but `r`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign OuterStrip

/-- `w` is a `WeightOn A` function with constant `C` (derivatives hidden). -/
def WOn (A : ℝ) (w : ℝ → ℝ) (C : ℝ) : Prop := ∃ w1 w2 : ℝ → ℝ, WeightOn A w w1 w2 C

lemma WOn.c0 {A : ℝ} {w : ℝ → ℝ} {C : ℝ} (h : WOn A w C) : 0 ≤ C := by
  obtain ⟨_, _, h⟩ := h
  exact h.c0

lemma WOn.pos {A : ℝ} {w : ℝ → ℝ} {C : ℝ} (h : WOn A w C) {a : ℝ} (ha : 1 ≤ a) (haA : a ≤ A) : 0 < w a := by
  obtain ⟨_, _, h⟩ := h
  exact h.pos a ha haA

lemma WOn.mono {A : ℝ} {w : ℝ → ℝ} {C D : ℝ} (h : WOn A w C) (hCD : C ≤ D) : WOn A w D := by
  obtain ⟨w1, w2, h⟩ := h
  exact ⟨w1, w2, h.mono hCD⟩

lemma WOn.restrict {A B : ℝ} {w : ℝ → ℝ} {C : ℝ} (h : WOn A w C) (hBA : B ≤ A) : WOn B w C := by
  obtain ⟨w1, w2, h⟩ := h
  exact ⟨w1, w2, h.restrict hBA⟩

lemma WOn.congr_pos {A : ℝ} {w w' : ℝ → ℝ} {C : ℝ} (h : WOn A w C) (he : ∀ s : ℝ, 0 < s → w s = w' s) :
    WOn A w' C := by
  obtain ⟨w1, w2, h⟩ := h
  exact ⟨w1, w2, h.congr_pos he⟩

lemma WOn.mul {A : ℝ} {f g : ℝ → ℝ} {C D : ℝ} (hf : WOn A f C) (hg : WOn A g D) :
    WOn A (fun a => f a * g a) (C + D + 2 * C * D) := by
  obtain ⟨_, _, hf⟩ := hf
  obtain ⟨_, _, hg⟩ := hg
  exact ⟨_, _, hf.mul hg⟩

lemma WOn.add {A : ℝ} {f g : ℝ → ℝ} {C D : ℝ} (hf : WOn A f C) (hg : WOn A g D) :
    WOn A (fun a => f a + g a) (max C D) := by
  obtain ⟨_, _, hf⟩ := hf
  obtain ⟨_, _, hg⟩ := hg
  exact ⟨_, _, hf.add hg⟩

lemma WOn.const_mul {A : ℝ} {f : ℝ → ℝ} {C : ℝ} (k : ℝ) (hk : 0 < k) (hf : WOn A f C) :
    WOn A (fun a => k * f a) C := by
  obtain ⟨_, _, hf⟩ := hf
  exact ⟨_, _, hf.const_mul k hk⟩

lemma WOn.rpow {A : ℝ} {f : ℝ → ℝ} {C : ℝ} (hf : WOn A f C) (p : ℝ) :
    WOn A (fun a => f a ^ p) (|p| * C + |p| * |p - 1| * C ^ 2 + |p| * C) := by
  obtain ⟨_, _, hf⟩ := hf
  exact ⟨_, _, hf.rpow p⟩

lemma WOn.const (A : ℝ) {k : ℝ} (hk : 0 < k) : WOn A (fun _ => k) 0 :=
  ⟨fun _ => 0, fun _ => 0, ⟨le_rfl, fun a _ _ => hasDerivAt_const a k, fun a _ _ => hasDerivAt_const a (0 : ℝ),
    fun _ _ _ => hk, fun a _ _ => by simp, fun a _ _ => by simp⟩⟩

lemma WOn.inv {A : ℝ} {f : ℝ → ℝ} {C : ℝ} (hf : WOn A f C) :
    WOn A (fun a => (f a)⁻¹) (|(-1 : ℝ)| * C + |(-1 : ℝ)| * |(-1 : ℝ) - 1| * C ^ 2 + |(-1 : ℝ)| * C) :=
  (hf.rpow (-1)).congr_pos fun s _ => by simp [Real.rpow_neg_one]

lemma WOn.pow {A : ℝ} {f : ℝ → ℝ} {C : ℝ} (hf : WOn A f C) (n : ℕ) :
    WOn A (fun a => f a ^ n) (|(n : ℝ)| * C + |(n : ℝ)| * |(n : ℝ) - 1| * C ^ 2 + |(n : ℝ)| * C) :=
  (hf.rpow (n : ℝ)).congr_pos fun s _ => by simp

/-- `v(ξ_* + r/s)` is a `WeightOn` function of `s`. -/
theorem vx_wOn {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, ∀ A : ℝ, WOn A (fun s => UpperE6.vx (xiStar + r / s)) C := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨Ch, hCh, hh⟩ := regX_of_C2 (x0 := xiStar) (r := r) (D := {(0 : ℝ)}) hr isCompact_singleton
    ⟨0, rfl⟩ (G := fun p : ℝ × ℝ => 1 / (Real.cosh (π * p.1) + √2))
    (fun p hp => by
      obtain ⟨_, hp2⟩ := hp
      have : p.2 = 0 := hp2
      have h := invCosh_contDiffAt (x := p.1)
      rwa [← this] at h)
    (fun p _ => by have := Real.cosh_pos (π * p.1); positivity)
  refine ⟨(3 * (Real.sinh (π * (xiStar + r)) + π * Real.cosh (π * (xiStar + r)) * r)) + 3 * Ch +
    2 * (3 * (Real.sinh (π * (xiStar + r)) + π * Real.cosh (π * (xiStar + r)) * r)) * (3 * Ch), fun A => ?_⟩
  have hN := (N_regX hr).toWeightOn hr A
  have hWh := (hh 0 rfl).toWeightOn hr A
  have hv := hN.mul hWh
  refine ⟨_, _, hv.congr_pos fun s hs0 => ?_⟩
  unfold UpperE6.vx
  show (Real.cosh (π * (xiStar + r / s)) - √2) * (1 / (Real.cosh (π * (xiStar + r / s)) + √2)) = _
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.vx_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vx_wOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
