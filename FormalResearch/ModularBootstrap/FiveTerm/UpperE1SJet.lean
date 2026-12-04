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

/-- `R(a) = τ̂(χ^sh_a)`, `G = λ s_Ai - R`, `S = R + θ G` over `D : OuterTipDatum`. -/
noncomputable def RfunOf (D : OuterTipDatum) (P : CutoffParams) (c a : ℝ) : ℝ :=
  tauHatOf D P c (chiShOf D.toOuterStripDatum P c a)
noncomputable def GfunOf (D : OuterTipDatum) (P : CutoffParams) (c a : ℝ) : ℝ :=
  lam c * airySite a - RfunOf D P c a
noncomputable def SfunOf (D : OuterTipDatum) (P : CutoffParams) (c a : ℝ) : ℝ :=
  RfunOf D P c a + thS (Nsplit P c : ℝ) a * GfunOf D P c a

lemma RfunOf_virasoro (P : CutoffParams) {c a : ℝ} (hc : 0 < c) (ha : 1 / 2 ≤ a) :
    RfunOf virasoroOuterTipDatum P c a = Rfun P c a :=
  tauHatOf_virasoro P c (chiSh_spec_half P hc ha).1.le

lemma GfunOf_virasoro (P : CutoffParams) {c a : ℝ} (hc : 0 < c) (ha : 1 / 2 ≤ a) :
    GfunOf virasoroOuterTipDatum P c a = Gfun P c a := by
  unfold GfunOf Gfun; rw [RfunOf_virasoro P hc ha]

lemma SfunOf_virasoro (P : CutoffParams) {c a : ℝ} (hc : 0 < c) (ha : 1 / 2 ≤ a) :
    SfunOf virasoroOuterTipDatum P c a = Sfun P c a := by
  unfold SfunOf Sfun; rw [RfunOf_virasoro P hc ha, GfunOf_virasoro P hc ha]

/-- The chain of `R` (with the chain `t1, t2, t3` of `τ̂`). -/
noncomputable def rj1Of (E : OuterStripDatum) (P : CutoffParams) (c : ℝ) (t1 : ℝ → ℝ) (a : ℝ) : ℝ :=
  t1 (chiShOf E P c a) * xj1Of E P c a
noncomputable def rj2Of (E : OuterStripDatum) (P : CutoffParams) (c : ℝ) (t1 t2 : ℝ → ℝ) (a : ℝ) : ℝ :=
  t2 (chiShOf E P c a) * xj1Of E P c a ^ 2 + t1 (chiShOf E P c a) * xj2Of E P c a
noncomputable def rj3Of (E : OuterStripDatum) (P : CutoffParams) (c : ℝ) (t1 t2 t3 : ℝ → ℝ) (a : ℝ) : ℝ :=
  t3 (chiShOf E P c a) * xj1Of E P c a ^ 3 + 3 * (t2 (chiShOf E P c a) * (xj1Of E P c a * xj2Of E P c a)) +
    t1 (chiShOf E P c a) * xj3Of E P c a

noncomputable def rj1 (P : CutoffParams) (c : ℝ) (t1 : ℝ → ℝ) (a : ℝ) : ℝ := rj1Of virasoroOuterStripDatum P c t1 a
noncomputable def rj2 (P : CutoffParams) (c : ℝ) (t1 t2 : ℝ → ℝ) (a : ℝ) : ℝ := rj2Of virasoroOuterStripDatum P c t1 t2 a
noncomputable def rj3 (P : CutoffParams) (c : ℝ) (t1 t2 t3 : ℝ → ℝ) (a : ℝ) : ℝ :=
  rj3Of virasoroOuterStripDatum P c t1 t2 t3 a

/-- The chain of `S` over `D : OuterTipDatum`. -/
noncomputable def sj1Of (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) (t1 : ℝ → ℝ) (a : ℝ) : ℝ :=
  rj1Of D.toOuterStripDatum P c t1 a + (thS1 (Nsplit P c : ℝ) a * GfunOf D P c a +
    thS (Nsplit P c : ℝ) a * (lam c * airySite1 a - rj1Of D.toOuterStripDatum P c t1 a))
noncomputable def sj2Of (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) (t1 t2 : ℝ → ℝ) (a : ℝ) : ℝ :=
  rj2Of D.toOuterStripDatum P c t1 t2 a + (thS2 (Nsplit P c : ℝ) a * GfunOf D P c a +
    2 * (thS1 (Nsplit P c : ℝ) a * (lam c * airySite1 a - rj1Of D.toOuterStripDatum P c t1 a)) +
    thS (Nsplit P c : ℝ) a * (lam c * airySite2 a - rj2Of D.toOuterStripDatum P c t1 t2 a))
noncomputable def sj3Of (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) (t1 t2 t3 : ℝ → ℝ) (a : ℝ) : ℝ :=
  rj3Of D.toOuterStripDatum P c t1 t2 t3 a + (thS3 (Nsplit P c : ℝ) a * GfunOf D P c a +
    3 * (thS2 (Nsplit P c : ℝ) a * (lam c * airySite1 a - rj1Of D.toOuterStripDatum P c t1 a)) +
    3 * (thS1 (Nsplit P c : ℝ) a * (lam c * airySite2 a - rj2Of D.toOuterStripDatum P c t1 t2 a)) +
    thS (Nsplit P c : ℝ) a * (lam c * airySite3 a - rj3Of D.toOuterStripDatum P c t1 t2 t3 a))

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

lemma sj1Of_virasoro (P : CutoffParams) {c a : ℝ} (hc : 0 < c) (ha : 1 / 2 ≤ a) (t1 : ℝ → ℝ) :
    sj1Of virasoroOuterTipDatum P c t1 a = sj1 P c t1 a := by
  unfold sj1Of sj1; rw [GfunOf_virasoro P hc ha]; rfl

lemma sj2Of_virasoro (P : CutoffParams) {c a : ℝ} (hc : 0 < c) (ha : 1 / 2 ≤ a) (t1 t2 : ℝ → ℝ) :
    sj2Of virasoroOuterTipDatum P c t1 t2 a = sj2 P c t1 t2 a := by
  unfold sj2Of sj2; rw [GfunOf_virasoro P hc ha]; rfl

lemma sj3Of_virasoro (P : CutoffParams) {c a : ℝ} (hc : 0 < c) (ha : 1 / 2 ≤ a) (t1 t2 t3 : ℝ → ℝ) :
    sj3Of virasoroOuterTipDatum P c t1 t2 t3 a = sj3 P c t1 t2 t3 a := by
  unfold sj3Of sj3; rw [GfunOf_virasoro P hc ha]; rfl

/-- Transfer of a derivative chain along local equality of the functions. -/
lemma Ch.congr_ev {f g f1 g1 f2 g2 f3 g3 : ℝ → ℝ} {a : ℝ} (h : Ch f f1 f2 f3 a)
    (e0 : f =ᶠ[𝓝 a] g) (e1 : f1 =ᶠ[𝓝 a] g1) (e2 : f2 =ᶠ[𝓝 a] g2) (e3 : f3 a = g3 a) :
    Ch g g1 g2 g3 a := by
  obtain ⟨d0, d1, d2⟩ := h
  exact ⟨(d0.congr_of_eventuallyEq e0.symm).congr_deriv (by rw [e1.self_of_nhds]),
    (d1.congr_of_eventuallyEq e1.symm).congr_deriv (by rw [e2.self_of_nhds]),
    (d2.congr_of_eventuallyEq e2.symm).congr_deriv e3⟩

/-- `Ch (tauHat P c)` and `Ch (tauHatOf Vir)` agree at points `x > ξ_*`. -/
lemma Ch_tauHat_of_Of (P : CutoffParams) (c : ℝ) {t1 t2 t3 : ℝ → ℝ} {x : ℝ} (hx : xiStar < x)
    (h : Ch (tauHatOf virasoroOuterTipDatum P c) t1 t2 t3 x) : Ch (tauHat P c) t1 t2 t3 x :=
  h.congr_ev ((show ∀ᶠ y in 𝓝 x, xiStar < y from Ioi_mem_nhds hx).mono fun _ hy => tauHatOf_virasoro P c hy.le)
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl rfl

lemma Ch_tauHatOf_of_tauHat (P : CutoffParams) (c : ℝ) {t1 t2 t3 : ℝ → ℝ} {x : ℝ} (hx : xiStar < x)
    (h : Ch (tauHat P c) t1 t2 t3 x) : Ch (tauHatOf virasoroOuterTipDatum P c) t1 t2 t3 x :=
  h.congr_ev ((show ∀ᶠ y in 𝓝 x, xiStar < y from Ioi_mem_nhds hx).mono fun _ hy => (tauHatOf_virasoro P c hy.le).symm)
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl rfl

/-- **Derivative chain of `S`** at `a > 3/4` (`c` large; `t1, t2, t3` the chain of `τ̂` at `χ^sh_a`),
over `D : OuterTipDatum`. -/
theorem Ch_SOf (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ (t1 t2 t3 : ℝ → ℝ) (a : ℝ),
    3 / 4 < a → Ch (tauHatOf D P c) t1 t2 t3 (chiShOf D.toOuterStripDatum P c a) →
    Ch (SfunOf D P c) (sj1Of D P c t1) (sj2Of D P c t1 t2) (sj3Of D P c t1 t2 t3) a := by
  obtain ⟨c1, hc1, hj⟩ := chiShOf_jet D.toOuterStripDatum P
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

/-- **Derivative chain of `S`** at `a > 3/4`, Virasoro instance of `Ch_SOf`. -/
theorem Ch_S (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ (t1 t2 t3 : ℝ → ℝ) (a : ℝ),
    3 / 4 < a → Ch (tauHat P c) t1 t2 t3 (chiSh P c a) →
    Ch (Sfun P c) (sj1 P c t1) (sj2 P c t1 t2) (sj3 P c t1 t2 t3) a := by
  obtain ⟨c1, hc1, h⟩ := Ch_SOf virasoroOuterTipDatum P
  refine ⟨max c1 1, le_trans hc1 (le_max_left _ _), fun c hc t1 t2 t3 a ha hT => ?_⟩
  have hc0 : 0 < c := by have := (le_max_right c1 1).trans hc; linarith
  have hlt := (chiSh_spec_half P (a := a) hc0 (by linarith)).1
  have key := h c ((le_max_left _ _).trans hc) t1 t2 t3 a ha (Ch_tauHatOf_of_tauHat P c hlt hT)
  have hev : ∀ᶠ y in 𝓝 a, 1 / 2 ≤ y := by
    filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < a by linarith)] with y hy using le_of_lt hy
  refine key.congr_ev (hev.mono fun y hy => SfunOf_virasoro P hc0 hy)
    (hev.mono fun y hy => sj1Of_virasoro P hc0 hy t1) (hev.mono fun y hy => sj2Of_virasoro P hc0 hy t1 t2)
    (sj3Of_virasoro P hc0 (by linarith) t1 t2 t3)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.Ch_SOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ch_SOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
