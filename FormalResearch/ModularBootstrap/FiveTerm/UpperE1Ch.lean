module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Cut

/-!
# FIVE-U package E1, third-order derivative chains at a point (Lemma C11 (1), taper derivative clauses)

`Ch f f1 f2 f3 a` says `f' = f1`, `f1' = f2`, `f2' = f3` at `a`.  Closed under sums, products, composition, and
local inverses (`Ch.inv_of_left_inverse`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `f` has the third-order derivative chain `(f1, f2, f3)` at `a`. -/
def Ch (f f1 f2 f3 : ℝ → ℝ) (a : ℝ) : Prop :=
  HasDerivAt f (f1 a) a ∧ HasDerivAt f1 (f2 a) a ∧ HasDerivAt f2 (f3 a) a

variable {f f1 f2 f3 g g1 g2 g3 : ℝ → ℝ} {a : ℝ}

lemma Ch.add (hf : Ch f f1 f2 f3 a) (hg : Ch g g1 g2 g3 a) :
    Ch (fun x => f x + g x) (fun x => f1 x + g1 x) (fun x => f2 x + g2 x) (fun x => f3 x + g3 x) a :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.add hg.2.2⟩

lemma Ch.sub (hf : Ch f f1 f2 f3 a) (hg : Ch g g1 g2 g3 a) :
    Ch (fun x => f x - g x) (fun x => f1 x - g1 x) (fun x => f2 x - g2 x) (fun x => f3 x - g3 x) a :=
  ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, hf.2.2.sub hg.2.2⟩

lemma Ch.const_mul (k : ℝ) (hf : Ch f f1 f2 f3 a) :
    Ch (fun x => k * f x) (fun x => k * f1 x) (fun x => k * f2 x) (fun x => k * f3 x) a :=
  ⟨hf.1.const_mul k, hf.2.1.const_mul k, hf.2.2.const_mul k⟩

lemma Ch.mul (hf : Ch f f1 f2 f3 a) (hg : Ch g g1 g2 g3 a) :
    Ch (fun x => f x * g x) (fun x => f1 x * g x + f x * g1 x)
      (fun x => f2 x * g x + 2 * (f1 x * g1 x) + f x * g2 x)
      (fun x => f3 x * g x + 3 * (f2 x * g1 x) + 3 * (f1 x * g2 x) + f x * g3 x) a := by
  obtain ⟨a0, a1, a2⟩ := hf
  obtain ⟨b0, b1, b2⟩ := hg
  refine ⟨(a0.mul b0).congr_deriv (by ring), ((a1.mul b0).add (a0.mul b1)).congr_deriv (by ring), ?_⟩
  exact ((((a2.mul b0).add ((a1.mul b1).const_mul 2)).add (a0.mul b2))).congr_deriv (by ring)

/-- Composition. -/
lemma Ch.comp (hf : Ch f f1 f2 f3 (g a)) (hg : Ch g g1 g2 g3 a) :
    Ch (fun x => f (g x)) (fun x => f1 (g x) * g1 x) (fun x => f2 (g x) * g1 x ^ 2 + f1 (g x) * g2 x)
      (fun x => f3 (g x) * g1 x ^ 3 + 3 * (f2 (g x) * (g1 x * g2 x)) + f1 (g x) * g3 x) a := by
  obtain ⟨a0, a1, a2⟩ := hf
  obtain ⟨b0, b1, b2⟩ := hg
  have c0 : HasDerivAt (fun x => f (g x)) (f1 (g a) * g1 a) a := a0.comp a b0
  have c1 : HasDerivAt (fun x => f1 (g x)) (f2 (g a) * g1 a) a := a1.comp a b0
  have c2 : HasDerivAt (fun x => f2 (g x)) (f3 (g a) * g1 a) a := a2.comp a b0
  refine ⟨c0, ?_, ?_⟩
  · exact (c1.mul b1).congr_deriv (by ring)
  · have t : HasDerivAt (fun x => f2 (g x) * g1 x ^ 2 + f1 (g x) * g2 x) _ a :=
      (c2.mul (b1.pow 2)).add (c1.mul b2)
    refine t.congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.pow_apply]
    ring

/-- The inverse of a function with a chain at `g a`, from a local left inverse relation `F (g y) = y`. -/
lemma Ch.inv_of_left_inverse {F F1 F2 F3 g : ℝ → ℝ} (hF : Ch F F1 F2 F3 (g a)) (hne : F1 (g a) ≠ 0)
    (hcont : ContinuousAt g a) (hinv : ∀ᶠ y in 𝓝 a, F (g y) = y) :
    Ch g (fun x => (F1 (g x))⁻¹) (fun x => -(F2 (g x) * ((F1 (g x))⁻¹) ^ 3))
      (fun x => -(F3 (g x) * ((F1 (g x))⁻¹) ^ 4 +
        3 * F2 (g x) * ((F1 (g x))⁻¹) ^ 2 * (-(F2 (g x) * ((F1 (g x))⁻¹) ^ 3)))) a := by
  obtain ⟨a0, a1, a2⟩ := hF
  have h1 : HasDerivAt g (F1 (g a))⁻¹ a := HasDerivAt.of_local_left_inverse hcont a0 hne hinv
  have c1 : HasDerivAt (fun x => F1 (g x)) (F2 (g a) * (F1 (g a))⁻¹) a := a1.comp a h1
  have h2 : HasDerivAt (fun x => (F1 (g x))⁻¹) (-(F2 (g a) * ((F1 (g a))⁻¹) ^ 3)) a := by
    refine (c1.inv hne).congr_deriv ?_
    field_simp
  have c2 : HasDerivAt (fun x => F2 (g x)) (F3 (g a) * (F1 (g a))⁻¹) a := a2.comp a h1
  refine ⟨h1, h2, ?_⟩
  have t : HasDerivAt (fun x => -(F2 (g x) * ((F1 (g x))⁻¹) ^ 3)) _ a := (c2.mul (h2.pow 3)).neg
  refine t.congr_deriv ?_
  simp only [Nat.cast_ofNat, Pi.pow_apply]
  ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
