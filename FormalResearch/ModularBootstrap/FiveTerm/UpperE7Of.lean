module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10Envelope
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Site
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Real
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidPoint
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartPsi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Window

/-!
# FIVE-W package U9: the statement `E7Of D` and its Virasoro bridge (Lemma C13 (1), `cts:sh-langer`, `ctu:tip-kernel`)

`E7Of D` is the exact-CFU shifted Langer identity over `D : UpperDatum`: the Virasoro objects `uProf`, `Wtip`, `Fexact`, `sigmaHat`,
`xsplit` of `UpperDesign.E7` are replaced by `uProfOf D`, `WtipOf D`, `FexactOf D.toOuterTipDatum`, `sigmaHatOf D.toOuterTipDatum`,
`xsplitOf D.toOuterTipDatum`; everything else (`Lfun`, `Ks`, `lam`, `kappaComb`, `langerK`, the Airy zeros) is `(w, Q)`-free.
The statement needs no tip thermal datum: `T : TipThermalDatum D.toOuterTipDatum` enters only the proof (through the tip kernel
`tipEnvelopeOf D T`), as an argument of the proving theorem, never of the statement.

`e7_of_virasoro : E7Of virasoroUpperDatum → E7` is the bridge; the converse is not needed.  A4 (`UpperFinalA4.a4NOf D`, now unconditional since `UpperE7.e7Of D`) and the
A5 comb side are stated against `E7Of`.  Class: statement and bridge proved; the proof of `E7Of D` is not part of this module.
-/

@[expose] public section

open Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE8
open FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.FiveTerm.UpperE10
open FormalResearch.Special

/-- **`E7Of D`: exact-CFU shifted Langer identity over `D : UpperDatum`** (Lemma C13 (1), `cts:sh-langer`; Virasoro `E7`).
For `x ∈ [x_-, x_split^{(D)}]`:
`h_0^{(D)}(x; d) e^{c'L} = (2√2/(πλ))^{3/2} e^{-(3/2)K_s(x)} C_* κ W_D^{tip,(D)}(-κ σ̂^{(D)}(x); d) F_even^{exact,(D)}(x)
exp(-(|a_1|λ/κ) ∂_y𝒦(x, ξ_*) + E_win(x))`, with `E_win = E_sm + Ξ` and the bounds of `E7`
(`|E_sm| + |E_sm'| ≤ C/c'`, `|Ξ| ≤ C(λ(1+|σ̂|)^{-1/2} + c'^{-1})`, `|Ξ(ξ_*)| ≤ C/c'`, the `W|Ξ - Ξ(ξ_*)|` integral
`≤ C c'^{-4/3} log c'`).  Weight dependence is only through the five objects above; no tip thermal datum is needed to state it. -/
def E7Of (D : UpperDatum) : Prop := UniformEstBuf fun rs _C C P c d =>
  let P0 := P.toCutoffParams
  ∃ Esm Xi : ℝ → ℝ, ContDiff ℝ 1 Esm ∧ Continuous Xi ∧
    IntervalIntegrable (fun x => ‖WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x) : ℝ) : ℂ)‖ *
      |Xi x - Xi xiStar| * deriv (sigmaHatOf D.toOuterTipDatum P0 c) x) volume (xiStar - rs)
        (xsplitOf D.toOuterTipDatum P0 c) ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplitOf D.toOuterTipDatum P0 c →
      uProfOf D P c d x * Real.exp (c * Lfun x) =
        (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
          kappaComb * (WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x) : ℝ) : ℂ)).re *
          FexactOf D.toOuterTipDatum P0 c x *
          Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar) +
            (Esm x + Xi x))) ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplitOf D.toOuterTipDatum P0 c →
        |Esm x| + |deriv Esm x| ≤ C / c ∧
        |Xi x| ≤ C * (lam c * (1 + |sigmaHatOf D.toOuterTipDatum P0 c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) ∧
        |Esm x + Xi x| ≤ C * (c⁻¹ + lam c * (1 + |sigmaHatOf D.toOuterTipDatum P0 c x|) ^ (-(1 / 2) : ℝ))) ∧
    |Xi xiStar| ≤ C / c ∧
    ∫ x in (xiStar - rs)..(xsplitOf D.toOuterTipDatum P0 c),
        ‖WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| *
          deriv (sigmaHatOf D.toOuterTipDatum P0 c) x ≤
      C * c ^ (-(4 / 3) : ℝ) * Real.log c

/-- The body of `E7Of D` after the shell `UniformEstBuf`: the instance `(uProfOf D, WtipOf D, FexactOf D, σ̂^{(D)}, x_split^{(D)})` of
the abstract `E7BodyG` (`FIVE-W` U9). -/
def E7BodyOf (D : UpperDatum) (rs C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  E7BodyG rs C c (uProfOf D P c d) (fun s => WtipOf D P c d (s : ℂ)) (FexactOf D.toOuterTipDatum P.toCutoffParams c)
    (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) (xsplitOf D.toOuterTipDatum P.toCutoffParams c)

/-- `E7Of D` is `UniformEstBuf` of `E7BodyOf D` (definitional). -/
theorem e7Of_iff (D : UpperDatum) : E7Of D ↔ UniformEstBuf (fun rs _C C P c d => E7BodyOf D rs C P c d) := Iff.rfl

/-- **Single-function reduction of `E7Of D`** (`FIVE-W` U9; instance of `e7BodyG_of_log_ratio`).  Given a continuous `E` with the
identity on the window and the three bounds (constant `C₁`), `E7BodyOf D` holds with `C = 2 C₁` (any `C ≥ 2 C₁`), for `c > 1`. -/
theorem e7BodyOf_of_log_ratio {D : UpperDatum} {rs C C₁ : ℝ} {P : UpperParams} {c d : ℝ} (hc : 1 < c) (hC₁ : 0 ≤ C₁)
    (hC : 2 * C₁ ≤ C) (E : ℝ → ℝ) (hE : Continuous E)
    (hid : ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
      uProfOf D P c d x * Real.exp (c * Lfun x) = prefE7Of D P c d x * Real.exp (tipE7 c x + E x))
    (hb1 : |E xiStar| ≤ C₁ / c)
    (hb2 : ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
      |E x| ≤ C₁ * (c⁻¹ + lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ)))
    (hint : IntervalIntegrable (fun x =>
      ‖WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ * |E x - E xiStar| *
        deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) volume (xiStar - rs)
        (xsplitOf D.toOuterTipDatum P.toCutoffParams c))
    (hb3 : ∫ x in (xiStar - rs)..(xsplitOf D.toOuterTipDatum P.toCutoffParams c),
      ‖WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ * |E x - E xiStar| *
        deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x ≤ C₁ * c ^ (-(4 / 3) : ℝ) * Real.log c) :
    E7BodyOf D rs C P c d :=
  e7BodyG_of_log_ratio (u := uProfOf D P c d) (W := fun s => WtipOf D P c d (s : ℂ))
    (F := FexactOf D.toOuterTipDatum P.toCutoffParams c) (σ := sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
    hc hC₁ hC E hE hid hb1 hb2 hint hb3

/-- **Virasoro bridge for `E7`**: `E7Of virasoroUpperDatum → E7`. -/
theorem e7_of_virasoro (h : E7Of virasoroUpperDatum) : E7 := by
  obtain ⟨r0, hr0, hS⟩ := h
  have hkt := kTip_pos
  obtain ⟨ρ, hρ, hwin⟩ := virasoro_tip_window_eq
  refine ⟨min r0 (ρ / 2), lt_min hr0 (half_pos hρ), fun rs hrs hrs' => ?_⟩
  have hrs0 : rs ≤ r0 := hrs'.trans (min_le_left _ _)
  have hrsρ : rs < ρ := lt_of_le_of_lt (hrs'.trans (min_le_right _ _)) (half_lt_self hρ)
  obtain ⟨R, hRν, hRP⟩ := hS rs hrs hrs0
  refine ⟨⟨min (kTip / 10) R.ν0max, R.Kmin, R.CIlin, R.n0min⟩, lt_min (by positivity) hRν, fun P0 hP0 => ?_⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_left _ _)
  have hP0' : R.ok0 P0 := ⟨hP0.1.trans (min_le_right _ _), hP0.2⟩
  obtain ⟨C, hC, hP⟩ := hRP P0 hP0'
  obtain ⟨c1m, -, hm⟩ := UpperE1.mid_point P0 hν
  obtain ⟨cv, -, hvir⟩ := wtipOf_virasoro_eventually P0 hν
  refine ⟨C, hC, fun P hPP hok => ?_⟩
  subst hPP
  obtain ⟨C', hC', hD⟩ := hP P rfl ⟨hP0', hok.2.1, hok.2.2⟩
  refine ⟨C', hC', fun Db hDb => ?_⟩
  obtain ⟨c0, hc0⟩ := hD Db hDb
  have hν0 := P.toCutoffParams.ν0_pos
  refine ⟨max (max c0 c1m) (max cv (2 / P.toCutoffParams.ν0)), fun c hc d hd => ?_⟩
  have hc_c0 : c0 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_cm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc_cv : cv ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc_ν : 2 / P.toCutoffParams.ν0 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hcpos : 0 < c := by
    have : 0 < 2 / P.toCutoffParams.ν0 := by positivity
    linarith
  have hN2 : 2 ≤ Nsplit P.toCutoffParams c := by
    have h2 : 2 ≤ P.toCutoffParams.ν0 * c := by
      have := (div_le_iff₀ hν0).mp hc_ν
      linarith only [this]
    exact Nat.le_floor (by exact_mod_cast h2)
  have hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := fun j =>
    (UpperE1.chiSh_spec_half P.toCutoffParams (a := ((j + 2 : ℕ) : ℝ)) hcpos
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).1.le
  have hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) := fun k hk2 hkN =>
    (hm c hc_cm k hk2 hkN).1.le
  have hu := OuterStrip.uProfOf_virasoro P c d hsh hct
  have hxs := UpperE6.xsplitOf_virasoro_pos P.toCutoffParams hcpos
  have hxsge : xiStar ≤ xsplit P.toCutoffParams c := hct _ hN2 le_rfl
  obtain ⟨-, -, hW, -, -, -⟩ := hvir c hc_cv
  have hW' := hW P rfl d
  have hxs' : xsplitOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c := hxs
  -- the Virasoro `σ̂` and its derivative on `x > ξ_* - ρ`
  have hσ : ∀ x : ℝ, xiStar - ρ < x →
      sigmaHatOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c x = sigmaHat P.toCutoffParams c x := by
    intro x hx
    unfold sigmaHatOf sigmaHat
    exact congrArg (· / lam c) (hwin P.toCutoffParams c x hx).1
  have hσd : ∀ x : ℝ, xiStar - ρ < x →
      deriv (sigmaHatOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c) x =
        deriv (sigmaHat P.toCutoffParams c) x := by
    intro x hx
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy using hσ y hy
  have hF : ∀ x : ℝ, xiStar - ρ < x →
      FexactOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c x = Fexact P.toCutoffParams c x :=
    fun x hx => (hwin P.toCutoffParams c x hx).2
  obtain ⟨Esm, Xi, h1, h2, h3, h4, h5, h6, h7⟩ := hc0 c hc_c0 d hd
  rw [hxs'] at h3 h4 h5 h7
  have hlo : xiStar - ρ < xiStar - rs := by linarith
  have hmem : ∀ x : ℝ, x ∈ Set.uIcc (xiStar - rs) (xsplit P.toCutoffParams c) → xiStar - ρ < x := by
    intro x hx
    rw [Set.mem_uIcc] at hx
    rcases hx with hx | hx <;> linarith [hx.1]
  have heqfun : ∀ x ∈ Set.uIcc (xiStar - rs) (xsplit P.toCutoffParams c),
      ‖WtipOf virasoroUpperDatum P c d ((-(kappaComb * sigmaHatOf virasoroUpperDatum.toOuterTipDatum
          P.toCutoffParams c x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| *
        deriv (sigmaHatOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c) x =
      ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| *
        deriv (sigmaHat P.toCutoffParams c) x := by
    intro x hx
    rw [hσ x (hmem x hx), hσd x (hmem x hx), hW']
  refine ⟨Esm, Xi, h1, h2, ?_, ?_, ?_, h6, ?_⟩
  · exact (intervalIntegrable_congr (fun x hx => heqfun x (Set.uIoc_subset_uIcc hx))).mp h3
  · intro x hx1 hx2
    have hx := hσ x (by linarith)
    have := h4 x hx1 hx2
    rw [hu, hW', hx, hF x (by linarith)] at this
    exact this
  · intro x hx1 hx2
    have hx := hσ x (by linarith)
    have := h5 x hx1 hx2
    rw [hx] at this
    exact this
  · rw [← intervalIntegral.integral_congr heqfun]
    exact h7

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_of_virasoro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_of_virasoro

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
