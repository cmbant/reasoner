module

public import FormalResearch.SignUncertainty.CeFiniteNonempty
public import FormalResearch.SignUncertainty.HankelAttainment

/-!
# `prop:ce-finite-attainment`: compactness for Hankel pairs (Paper I)

Source: `CFT/sign_uncertainty/paper/ce_radius.tex`, proof of `prop:ce-finite-attainment`: "The compactness lemma
`lem:finite-hankel-compactness` gives a locally uniform limit `(h, g)` off zero."  The lemma is stated for eigenfunctions
`f = ĥ` of one eigenvalue; for a pair `(h, g)` of mutual Hankel transforms it is applied to `h + g` (eigenvalue `+1`) and
`h - g` (eigenvalue `-1`), `h = ((h + g) + (h - g))/2`, `g = ((h + g) - (h - g))/2`.

* `ce_pair_compactness`: a sequence of `IsHankelPairFn c (h n) (g n)` with `M[h n] + M[g n] ≤ M₀` has a subsequence converging
  locally uniformly on `(0, ∞)` (both members) to an `IsHankelPairFn c h' g'`.
* `besselHankelTransform_sub`, `hankelMass_add_le_of_int`, `hankelMass_sub_le_of_int`: linearity and the triangle inequality for the
  Hankel transform and mass.

Proved (unconditional).  The limit's mass bound and sign properties are not part of this lemma.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace FormalResearch.SignUncertainty

lemma besselHankelTransform_sub {c : ℝ} (hc : 1 / 2 < c) {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun s => f s * hankelRho0 c s) (Ioi 0))
    (hg : IntegrableOn (fun s => g s * hankelRho0 c s) (Ioi 0)) (Δ : ℝ) :
    besselHankelTransform c (fun s => f s - g s) Δ = besselHankelTransform c f Δ - besselHankelTransform c g Δ := by
  unfold besselHankelTransform
  rw [← integral_sub (integrableOn_mul_hankelKernel hc hf Δ) (integrableOn_mul_hankelKernel hc hg Δ)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only
  ring

lemma besselHankelTransform_half_add {c : ℝ} (hc : 1 / 2 < c) {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun s => f s * hankelRho0 c s) (Ioi 0))
    (hg : IntegrableOn (fun s => g s * hankelRho0 c s) (Ioi 0)) (Δ : ℝ) :
    besselHankelTransform c (fun s => (f s + g s) / 2) Δ =
      (besselHankelTransform c f Δ + besselHankelTransform c g Δ) / 2 := by
  unfold besselHankelTransform
  rw [← integral_add (integrableOn_mul_hankelKernel hc hf Δ) (integrableOn_mul_hankelKernel hc hg Δ),
    ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only
  ring

lemma besselHankelTransform_half_sub {c : ℝ} (hc : 1 / 2 < c) {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun s => f s * hankelRho0 c s) (Ioi 0))
    (hg : IntegrableOn (fun s => g s * hankelRho0 c s) (Ioi 0)) (Δ : ℝ) :
    besselHankelTransform c (fun s => (f s - g s) / 2) Δ =
      (besselHankelTransform c f Δ - besselHankelTransform c g Δ) / 2 := by
  unfold besselHankelTransform
  rw [← integral_sub (integrableOn_mul_hankelKernel hc hf Δ) (integrableOn_mul_hankelKernel hc hg Δ),
    ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only
  ring

lemma integrableOn_rho0_add {c : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun s => f s * hankelRho0 c s) (Ioi 0))
    (hg : IntegrableOn (fun s => g s * hankelRho0 c s) (Ioi 0)) :
    IntegrableOn (fun s => (f s + g s) * hankelRho0 c s) (Ioi 0) :=
  (hf.add hg).congr_fun (fun s _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi

lemma integrableOn_rho0_sub {c : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun s => f s * hankelRho0 c s) (Ioi 0))
    (hg : IntegrableOn (fun s => g s * hankelRho0 c s) (Ioi 0)) :
    IntegrableOn (fun s => (f s - g s) * hankelRho0 c s) (Ioi 0) :=
  (hf.sub hg).congr_fun (fun s _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi

lemma hankelMass_add_le_of_int {c : ℝ} (hc : 0 < c) {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun s => f s * hankelRho0 c s) (Ioi 0))
    (hg : IntegrableOn (fun s => g s * hankelRho0 c s) (Ioi 0)) :
    hankelMass c (fun s => f s + g s) ≤ hankelMass c f + hankelMass c g := by
  unfold hankelMass
  rw [← integral_add (abs_mul_rho0_integrableOn hc hf) (abs_mul_rho0_integrableOn hc hg)]
  refine setIntegral_mono_on (abs_mul_rho0_integrableOn hc (integrableOn_rho0_add hf hg))
    ((abs_mul_rho0_integrableOn hc hf).add (abs_mul_rho0_integrableOn hc hg)) measurableSet_Ioi
    fun s (hs : 0 < s) => ?_
  have h0 := hankelRho0_nonneg hc hs.le
  nlinarith only [abs_add_le (f s) (g s), h0]

lemma hankelMass_sub_le_of_int {c : ℝ} (hc : 0 < c) {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun s => f s * hankelRho0 c s) (Ioi 0))
    (hg : IntegrableOn (fun s => g s * hankelRho0 c s) (Ioi 0)) :
    hankelMass c (fun s => f s - g s) ≤ hankelMass c f + hankelMass c g := by
  unfold hankelMass
  rw [← integral_add (abs_mul_rho0_integrableOn hc hf) (abs_mul_rho0_integrableOn hc hg)]
  refine setIntegral_mono_on (abs_mul_rho0_integrableOn hc (integrableOn_rho0_sub hf hg))
    ((abs_mul_rho0_integrableOn hc hf).add (abs_mul_rho0_integrableOn hc hg)) measurableSet_Ioi
    fun s (hs : 0 < s) => ?_
  have h0 := hankelRho0_nonneg hc hs.le
  nlinarith only [abs_sub (f s) (g s), h0]

/-- `h + g` of a Hankel pair is an eigenfunction for `+1`. -/
lemma IsHankelPairFn.isEigen_add {c : ℝ} (hc : 1 / 2 < c) {h g : ℝ → ℝ} (H : IsHankelPairFn c h g) :
    IsHankelEigenfn c 1 (fun s => h s + g s) where
  cont := H.h_cont.add H.g_cont
  int := integrableOn_rho0_add H.h_int H.g_int
  eigen Δ hΔ := by
    rw [besselHankelTransform_add hc H.h_int H.g_int, H.g_eq Δ hΔ, H.h_eq Δ hΔ]
    ring

/-- `h - g` of a Hankel pair is an eigenfunction for `-1`. -/
lemma IsHankelPairFn.isEigen_sub {c : ℝ} (hc : 1 / 2 < c) {h g : ℝ → ℝ} (H : IsHankelPairFn c h g) :
    IsHankelEigenfn c (-1) (fun s => h s - g s) where
  cont := H.h_cont.sub H.g_cont
  int := integrableOn_rho0_sub H.h_int H.g_int
  eigen Δ hΔ := by
    rw [besselHankelTransform_sub hc H.h_int H.g_int, H.g_eq Δ hΔ, H.h_eq Δ hΔ]
    ring

/-- The pair `((F + G)/2, (F - G)/2)` of the eigenfunctions `F ∈ 𝒜_c^{+1}`, `G ∈ 𝒜_c^{-1}`. -/
lemma isHankelPairFn_of_eigen {c : ℝ} (hc : 1 / 2 < c) {F G : ℝ → ℝ} (hF : IsHankelEigenfn c 1 F)
    (hG : IsHankelEigenfn c (-1) G) :
    IsHankelPairFn c (fun s => (F s + G s) / 2) (fun s => (F s - G s) / 2) where
  h_cont := (hF.cont.add hG.cont).div_const 2
  g_cont := (hF.cont.sub hG.cont).div_const 2
  h_int := by
    have h1 : IntegrableOn (fun s => (F s + G s) * hankelRho0 c s / 2) (Ioi 0) :=
      (integrableOn_rho0_add hF.int hG.int).div_const 2
    exact h1.congr_fun (fun s _ => by simp only; ring) measurableSet_Ioi
  g_int := by
    have h1 : IntegrableOn (fun s => (F s - G s) * hankelRho0 c s / 2) (Ioi 0) :=
      (integrableOn_rho0_sub hF.int hG.int).div_const 2
    exact h1.congr_fun (fun s _ => by simp only; ring) measurableSet_Ioi
  g_eq Δ hΔ := by
    rw [besselHankelTransform_half_add hc hF.int hG.int, hF.eigen Δ hΔ, hG.eigen Δ hΔ]
    ring
  h_eq Δ hΔ := by
    rw [besselHankelTransform_half_sub hc hF.int hG.int, hF.eigen Δ hΔ, hG.eigen Δ hΔ]
    ring

lemma tendstoUniformlyOn_half_add {f₁ f₂ : ℕ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ} {s : Set ℝ}
    (h₁ : TendstoUniformlyOn f₁ F₁ atTop s) (h₂ : TendstoUniformlyOn f₂ F₂ atTop s) :
    TendstoUniformlyOn (fun k x => (f₁ k x + f₂ k x) / 2) (fun x => (F₁ x + F₂ x) / 2) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at *
  intro η hη
  filter_upwards [h₁ η hη, h₂ η hη] with k hk1 hk2 x hx
  have a1 := hk1 x hx
  have a2 := hk2 x hx
  rw [Real.dist_eq, abs_lt] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

lemma tendstoUniformlyOn_half_sub {f₁ f₂ : ℕ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ} {s : Set ℝ}
    (h₁ : TendstoUniformlyOn f₁ F₁ atTop s) (h₂ : TendstoUniformlyOn f₂ F₂ atTop s) :
    TendstoUniformlyOn (fun k x => (f₁ k x - f₂ k x) / 2) (fun x => (F₁ x - F₂ x) / 2) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at *
  intro η hη
  filter_upwards [h₁ η hη, h₂ η hη] with k hk1 hk2 x hx
  have a1 := hk1 x hx
  have a2 := hk2 x hx
  rw [Real.dist_eq, abs_lt] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- **`lem:finite-hankel-compactness` for pairs** (`prop:ce-finite-attainment`, attainment step): a sequence of Hankel pairs
`(h n, g n)` with `M[h n] + M[g n] ≤ M₀` has a subsequence along which both members converge locally uniformly on `(0, ∞)`
to a Hankel pair `(h', g')`.  Proved (unconditional): `finite_hankel_compactness` applied to `h + g` and `h - g`. -/
theorem ce_pair_compactness {c M₀ : ℝ} (hc : 1 / 2 < c) (hM₀ : 0 ≤ M₀) {h g : ℕ → ℝ → ℝ}
    (H : ∀ n, IsHankelPairFn c (h n) (g n)) (hM : ∀ n, hankelMass c (h n) + hankelMass c (g n) ≤ M₀) :
    ∃ (φ : ℕ → ℕ) (h' g' : ℝ → ℝ), StrictMono φ ∧ IsHankelPairFn c h' g' ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → TendstoUniformlyOn (fun k => h (φ k)) h' atTop (Icc a b)) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → TendstoUniformlyOn (fun k => g (φ k)) g' atTop (Icc a b)) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨φ₁, F, hφ₁, hF, -, hFu⟩ := finite_hankel_compactness (c := c) (ε := 1) (M₀ := M₀) hc (Or.inl rfl) hM₀
    (f := fun n s => h n s + g n s) (fun n => (H n).isEigen_add hc)
    (fun n => (hankelMass_add_le_of_int hc0 (H n).h_int (H n).g_int).trans (hM n))
  obtain ⟨φ₂, G, hφ₂, hG, -, hGu⟩ := finite_hankel_compactness (c := c) (ε := -1) (M₀ := M₀) hc (Or.inr rfl) hM₀
    (f := fun n s => h (φ₁ n) s - g (φ₁ n) s) (fun n => (H (φ₁ n)).isEigen_sub hc)
    (fun n => (hankelMass_sub_le_of_int hc0 (H (φ₁ n)).h_int (H (φ₁ n)).g_int).trans (hM (φ₁ n)))
  refine ⟨φ₁ ∘ φ₂, fun s => (F s + G s) / 2, fun s => (F s - G s) / 2, hφ₁.comp hφ₂,
    isHankelPairFn_of_eigen hc hF hG, fun a b ha hab => ?_, fun a b ha hab => ?_⟩
  · have hF2 : TendstoUniformlyOn (fun k s => h (φ₁ (φ₂ k)) s + g (φ₁ (φ₂ k)) s) F atTop (Icc a b) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro η hη
      exact hφ₂.tendsto_atTop.eventually ((Metric.tendstoUniformlyOn_iff.mp (hFu a b ha hab)) η hη)
    have := tendstoUniformlyOn_half_add hF2 (hGu a b ha hab)
    refine this.congr (Eventually.of_forall fun k x _ => ?_)
    simp only [Function.comp]
    ring
  · have hF2 : TendstoUniformlyOn (fun k s => h (φ₁ (φ₂ k)) s + g (φ₁ (φ₂ k)) s) F atTop (Icc a b) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro η hη
      exact hφ₂.tendsto_atTop.eventually ((Metric.tendstoUniformlyOn_iff.mp (hFu a b ha hab)) η hη)
    have := tendstoUniformlyOn_half_sub hF2 (hGu a b ha hab)
    refine this.congr (Eventually.of_forall fun k x _ => ?_)
    simp only [Function.comp]
    ring

/-- info: 'FormalResearch.SignUncertainty.ce_pair_compactness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ce_pair_compactness

end FormalResearch.SignUncertainty
