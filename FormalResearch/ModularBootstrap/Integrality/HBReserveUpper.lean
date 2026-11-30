module

public import FormalResearch.ModularBootstrap.Integrality.HBReserveUpperAt
public import FormalResearch.ModularBootstrap.Integrality.HBReserveLower

/-!
# `int:hb-reserve`: the weak extremal `g_*` and the sequence setup for the upper bounds

`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`), matching upper bounds.

* `hb_gstar`: at a good charge, the weak extremal `g_*` of `ds:primal` at the prescribed sites has
  `M = 1`, `g_vac = 0`, `g_* ≥ 0` on `F ∪ [B, ∞)` and `g_*(B) = 0`. The last statement follows from
  `ds:primal`(c),(d) (`ν_*{B} > 0` and `g_* = 0` `ν_*`-a.e.); `dsl:hb-clusters` is not used.
* `hb_uAiry_T_tendsto`: for `0 < B - T = o(c^{1/3})`, `u_c(T) → t_m`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.ModularBootstrap.Mixtures ConcreteBootstrap FixedWeightTip FixedWeightBand
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.TwoLevel
  FormalResearch.ModularBootstrap.Rigidity

/-- **The weak extremal at the prescribed sites** (`ds:primal`, with `g_*(B) = 0`): at a good charge `c`
there is `g_*` with `M[g_*] = 1`, `g_vac = 0`, `g_* ≥ 0` on `F ∪ [B, ∞)` and `g_*(B) = 0`. -/
theorem hb_gstar (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {c : ℝ}
    (hgood : HBGood C D F c) :
    ∃ g : ℝ → ℝ, TestClass C.src (c / 12) g ∧ C.src.cardyNorm (c / 12) g = 1 ∧
      C.src.gVac (c / 12) g = 0 ∧
      (∀ t ∈ hbSiteSet D (F.s c) ∪ Ici (F.B C c), 0 ≤ g t) ∧ g (F.B C c) = 0 := by
  obtain ⟨hc0, hc12, hspos, hBp, meas, hsupp⟩ := hgood
  have hFc : IsCompact (hbSiteSet D (F.s c)) := (hbSiteSet_finite D (F.s c)).isCompact
  have hFpos : hbSiteSet D (F.s c) ⊆ Ioi 0 := by
    rintro _ ⟨z, ⟨hz, hzt⟩, rfl⟩
    exact hspos z hz hzt
  obtain ⟨-, gs, ⟨hg, hM, hvac, hnn, -, -, -⟩, hae, hatom, -⟩ := theorem_primal_src C hc12 hFc hFpos
  refine ⟨gs, hg, hM, hvac, hnn, ?_⟩
  have hB : constrainedThresholdS C.src c (hbSiteSet D (F.s c)) = F.B C c := rfl
  rw [hB] at hae hatom hnn
  have hpos := (hatom meas hsupp).2
  have hae' := hae meas hsupp
  by_contra hne
  have h0 : meas.ν {t | ¬ gs t = 0} = 0 := ae_iff.1 (hae'.mono fun t ht => ht.2)
  have : meas.ν {F.B C c} = 0 := measure_mono_null (fun t ht => by
    rw [mem_singleton_iff] at ht
    subst ht
    exact hne) h0
  exact hpos.ne' this

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_gstar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_gstar

/-- `u_c(T) → t_m` for `T = B(c) - η` with `η = o(c^{1/3})`. -/
lemma hb_uAiry_T_tendsto (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {c η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) (hcpos : ∀ n, 0 < c n) (hη0 : ∀ n, 0 ≤ η n)
    (hηo : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, η n ≤ ε * (c n) ^ ((1 : ℝ) / 3)) :
    Tendsto (fun n => uAiry (c n) (F.B C (c n) - η n)) atTop (𝓝 D.tm) := by
  have h := tendsto_uAiry_of_asymp (A := -cStar * D.tm) (t := fun n => F.B C (c n) - η n) hc hcpos
    (fun ε hε => by
      filter_upwards [hc.eventually (src_hb_threshold C D F (half_pos hε)), hηo (ε / 2) (half_pos hε)]
        with n hn hηn
      obtain ⟨h1, h2⟩ := hn
      have hη := hη0 n
      unfold levelTime at h1 h2 ⊢
      rw [abs_le]
      have hp : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (hcpos n) _
      constructor <;> nlinarith [h1, h2])
  have e : -(-cStar * D.tm) / cStar = D.tm := by have := cStar_pos; field_simp
  rwa [e] at h

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_uAiry_T_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_uAiry_T_tendsto

end FormalResearch.ModularBootstrap.Integrality
