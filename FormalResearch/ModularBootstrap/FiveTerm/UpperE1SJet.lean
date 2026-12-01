module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1AiryJ
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1SAlg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1VChain
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit

/-!
# FIVE-U package E1, the site-level curve `S` and its jet (Lemma C11 (1), taper derivative clauses)

`S(a) = θ(a/N) λ s_Ai(a) + (1 - θ(a/N)) τ̂(χ^sh_a)` (`Sfun`, written `R + θ (λ s_Ai - R)`), the argument of `τ̂^{-1}` in
the definition of `χ̃`.  `Ch_S`: derivative chain at `a > 3/4`.  `S_sizes`: `a S_1 ≍ ε`, `|S_2| a ≤ C S_1`, `|S_3| a² ≤ C S_1`
for `1 ≤ a ≤ k_tip c/4`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- `R(a) = τ̂(χ^sh_a)` and `G = λ s_Ai - R`, `S = R + θ G`. -/
noncomputable def Rfun (P : CutoffParams) (c a : ℝ) : ℝ := tauHat P c (chiSh P c a)
noncomputable def Gfun (P : CutoffParams) (c a : ℝ) : ℝ := lam c * airySite a - Rfun P c a
noncomputable def Sfun (P : CutoffParams) (c a : ℝ) : ℝ :=
  Rfun P c a + thS (Nsplit P c : ℝ) a * Gfun P c a

/-- The chain of `R` (with the chain `t1, t2, t3` of `τ̂`). -/
noncomputable def rj1 (P : CutoffParams) (c : ℝ) (t1 : ℝ → ℝ) (a : ℝ) : ℝ := t1 (chiSh P c a) * xj1 P c a
noncomputable def rj2 (P : CutoffParams) (c : ℝ) (t1 t2 : ℝ → ℝ) (a : ℝ) : ℝ :=
  t2 (chiSh P c a) * xj1 P c a ^ 2 + t1 (chiSh P c a) * xj2 P c a
noncomputable def rj3 (P : CutoffParams) (c : ℝ) (t1 t2 t3 : ℝ → ℝ) (a : ℝ) : ℝ :=
  t3 (chiSh P c a) * xj1 P c a ^ 3 + 3 * (t2 (chiSh P c a) * (xj1 P c a * xj2 P c a)) +
    t1 (chiSh P c a) * xj3 P c a

/-- The chain of `S`. -/
noncomputable def sj1 (P : CutoffParams) (c : ℝ) (t1 : ℝ → ℝ) (a : ℝ) : ℝ :=
  rj1 P c t1 a + (thS1 (Nsplit P c : ℝ) a * Gfun P c a +
    thS (Nsplit P c : ℝ) a * (lam c * airySite1 a - rj1 P c t1 a))
noncomputable def sj2 (P : CutoffParams) (c : ℝ) (t1 t2 : ℝ → ℝ) (a : ℝ) : ℝ :=
  rj2 P c t1 t2 a + (thS2 (Nsplit P c : ℝ) a * Gfun P c a +
    2 * (thS1 (Nsplit P c : ℝ) a * (lam c * airySite1 a - rj1 P c t1 a)) +
    thS (Nsplit P c : ℝ) a * (lam c * airySite2 a - rj2 P c t1 t2 a))
noncomputable def sj3 (P : CutoffParams) (c : ℝ) (t1 t2 t3 : ℝ → ℝ) (a : ℝ) : ℝ :=
  rj3 P c t1 t2 t3 a + (thS3 (Nsplit P c : ℝ) a * Gfun P c a +
    3 * (thS2 (Nsplit P c : ℝ) a * (lam c * airySite1 a - rj1 P c t1 a)) +
    3 * (thS1 (Nsplit P c : ℝ) a * (lam c * airySite2 a - rj2 P c t1 t2 a)) +
    thS (Nsplit P c : ℝ) a * (lam c * airySite3 a - rj3 P c t1 t2 t3 a))

/-- **Derivative chain of `S`** at `a > 3/4` (`c` large; `t1, t2, t3` the chain of `τ̂` at `χ^sh_a`). -/
theorem Ch_S (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ (t1 t2 t3 : ℝ → ℝ) (a : ℝ),
    3 / 4 < a → Ch (tauHat P c) t1 t2 t3 (chiSh P c a) →
    Ch (Sfun P c) (sj1 P c t1) (sj2 P c t1 t2) (sj3 P c t1 t2 t3) a := by
  obtain ⟨c1, hc1, hj⟩ := chiSh_jet P
  have hν := P.ν0_pos
  refine ⟨max c1 (2 / P.ν0), le_trans hc1 (le_max_left _ _), fun c hc t1 t2 t3 a ha hT => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hc2 : 2 / P.ν0 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hX := hj c hcc1 a ha
  have hR := Ch.comp hT hX
  have hA := (airySite_chain (a := a) (by linarith)).const_mul (lam c)
  have hG := hA.sub hR
  obtain ⟨Bθ, hBθ, hth⟩ := thetaScale_jet
  have hNpos : 0 < (Nsplit P c : ℝ) := by
    have := (nsplit_ge P hc2).1
    linarith
  obtain ⟨hth1, -⟩ := hth (Nsplit P c : ℝ) hNpos
  have hθ : Ch (thS (Nsplit P c : ℝ)) (thS1 (Nsplit P c : ℝ)) (thS2 (Nsplit P c : ℝ)) (thS3 (Nsplit P c : ℝ)) a :=
    hth1 a
  have hS := hR.add (hθ.mul hG)
  exact hS

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
