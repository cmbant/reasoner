module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperTauWindow
public import FormalResearch.ModularBootstrap.FiveTerm.UpperXsplitNear
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA5
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Mc
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Shell

/-!
# `ETauReg` from `E1` (A5; `cts:regI-vdC`, C14 (d))

The deterministic window estimates are `tau_window` (`UpperTauWindow`): `δ/C ≤ σ_δ(a(x)) ≤ Cδ`, `x ↦ c^{1/3} σ_δ(a(x))` is `C²` with
`|f'|, |f''| ≤ C c^{1/3} δ = C K_δ c^{-2/3} log c` on `|x - ξ_*| < r_1`.  Here the `UniformEst` shell is assembled: the window
`[ξ_* - r_*, x_split]` lies in `|x - ξ_*| < r_1` once `x_split < ξ_* + r_1/2`, which is `xsplit_lt_of_E1` (the two `E1` clauses at
`χ^sh_N`, `χ̃_N`) for `ν_0 ≤ (r_1/2)²/24` and `c` large.  So `ETauReg` is proved **from `E1`** (no other hypothesis).

The proof is `etauRegFor_of_split`, which takes the two `E1` clauses at `χ^sh_N`, `χ̃_N` for an arbitrary split-point function (this module is
below `UpperDatum`, so it cannot mention a datum); `etauReg_of_E1` is its Virasoro instance and `UpperTauRegOf.etauRegOf_of_E1Of` the
instance over `D : UpperDatum`.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip
open FormalResearch.ModularBootstrap.Upper.Comb

/-- `derivWithin` and the second `iteratedDerivWithin` of a `C²` function on a closed interval are bounded by the pointwise bounds. -/
lemma within_bounds {f : ℝ → ℝ} {I : Set ℝ} {a b : ℝ} (hI : I = Icc a b) {x : ℝ} (hx : x ∈ I)
    (hc : ContDiffAt ℝ 2 f x) {B : ℝ} (hB : 0 ≤ B) (h1 : |deriv f x| ≤ B) (h2 : |deriv (deriv f) x| ≤ B) :
    |derivWithin f I x| ≤ B ∧ |iteratedDerivWithin 2 f I x| ≤ B := by
  by_cases hlt : a < b
  · have hu : UniqueDiffOn ℝ I := hI ▸ uniqueDiffOn_Icc hlt
    refine ⟨?_, ?_⟩
    · rw [(hc.differentiableAt (by simp)).derivWithin (hu x hx)]; exact h1
    · rw [iteratedDerivWithin_eq_iteratedDeriv hu hc hx, iteratedDeriv_succ, iteratedDeriv_one]; exact h2
  · have hsub : ∀ y ∈ I, y = x := by
      intro y hy
      rw [hI] at hy hx
      have h1 : a ≤ b := hx.1.trans hx.2
      have hab : a = b := le_antisymm h1 (not_lt.mp hlt)
      have := hy.1; have := hy.2; have := hx.1; have := hx.2
      linarith
    have hnacc : ¬ AccPt x (𝓟 I) := by
      rw [accPt_iff_nhds]
      push Not
      refine ⟨univ, univ_mem, fun y hy => ?_⟩
      exact hsub y hy.2
    refine ⟨?_, ?_⟩
    · rw [derivWithin_zero_of_not_accPt hnacc]; simpa using hB
    · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, derivWithin_zero_of_not_accPt hnacc]
      simpa using hB

/-- **`ETauReg` for a split-point function `xs`**: the statement of `ETauReg` with `xsplit` replaced by `xs`. -/
def ETauRegFor (xs : CutoffParams → ℝ → ℝ) : Prop := UniformEst fun rs C P c _d =>
  let P0 := P.toCutoffParams
  let δ := delta P0 c
  let I : Set ℝ := Icc (xiStar - rs) (xs P0 c)
  let f : ℝ → ℝ := fun x => tauReg P0 c (aOfX x)
  (∀ x ∈ I, δ / C ≤ sigmaDelta δ (aOfX x) ∧ sigmaDelta δ (aOfX x) ≤ C * δ) ∧
  ContDiffOn ℝ 2 f I ∧
  ∀ x ∈ I, |derivWithin f I x| ≤ C * c ^ (-(2 / 3) : ℝ) * Real.log c ∧
    |iteratedDerivWithin 2 f I x| ≤ C * c ^ (-(2 / 3) : ℝ) * Real.log c

/-- `ETauReg` is `ETauRegFor xsplit`. -/
theorem etauReg_iff_for : ETauReg ↔ ETauRegFor xsplit := Iff.rfl

/-- The two `E1` clauses that place the split point: `M_c(χ^sh_N) = N - 1/4` and the taper bound `|χ̃_N - χ^sh_N| ≤ C λ (N^{-4/3} + c^{-2/3} N^{-2/3})`
(for `N ≥ 1`), for a split-point function `xs`, over `D : OuterStripDatum`. -/
def E1SplitS (D : OuterStripDatum) (xs : CutoffParams → ℝ → ℝ) (C : ℝ) (P : UpperParams) (c : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  1 ≤ (N : ℝ) →
    UpperE1.McOf D P0 c (UpperE1.chiShOf D P0 c (N : ℝ)) = (N : ℝ) - 1 / 4 ∧
    |xs P0 c - UpperE1.chiShOf D P0 c (N : ℝ)| ≤
      C * lam c * ((N : ℝ) ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * (N : ℝ) ^ (-(2 / 3) : ℝ))

/-- **`ETauRegFor xs` from the two `E1` split clauses.**  Class: proved (input: `UniformEst (E1SplitS D xs)`, through
`xsplit_lt_of_E1Of`; the chart is `upperTip_chart`/`aOfX_c2`, the branch height `sigmaDelta_eq_sigmaHol`, `sigmaHol_complex_bound`,
`sigmaDelta_two_sided`). -/
theorem etauRegFor_of_split (S : OuterStripDatum) (xs : CutoffParams → ℝ → ℝ)
    (h1 : UniformEst fun _ C P c _d => E1SplitS S xs C P c) : ETauRegFor xs := by
  obtain ⟨r₁, δ₀, Cw, hr₁, hδ₀, hCw, hwin⟩ := tau_window
  obtain ⟨C₀x, hC₀x, hxs⟩ := xsplit_lt_of_E1Of S
  obtain ⟨r01, hr01, h1'⟩ := h1
  set rx : ℝ := r₁ / 2 with hrx
  have hrxpos : 0 < rx := half_pos hr₁
  refine ⟨min r01 rx, lt_min hr01 hrxpos, fun rs hrs hrsr => ?_⟩
  have hrs1 : rs ≤ r01 := hrsr.trans (min_le_left _ _)
  have hrsx : rs ≤ rx := hrsr.trans (min_le_right _ _)
  obtain ⟨R1, hR1, h1P⟩ := h1' rs hrs hrs1
  refine ⟨⟨min R1.ν0max (rx ^ 2 / 24), R1.Kmin, R1.CIlin, R1.n0min⟩, lt_min hR1 (by positivity), fun P0 hP0 => ?_⟩
  have hP1 : R1.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), hP0.2⟩
  have hν : P0.ν0 ≤ rx ^ 2 / 24 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C1, hC1, hE1P⟩ := h1P P0 hP1
  have hKδ := P0.Kδ_pos
  refine ⟨Cw * (1 + P0.Kδ), ?_, fun P hPP hPR D hD => ?_⟩
  · nlinarith only [hCw, hKδ]
  subst hPP
  obtain ⟨c₁, hc₁⟩ := hE1P P rfl ⟨hP1, hPR.2.1, hPR.2.2⟩ D hD
  obtain ⟨c₃, hc₃⟩ := eventually_atTop.mp
    ((tendsto_delta_zero P.toCutoffParams).eventually (Iio_mem_nhds hδ₀))
  have h5 : Tendsto (fun c : ℝ => 2 * C1 * lam c) atTop (𝓝 0) := by
    simpa using tendsto_lambdaComb_atTop.const_mul (2 * C1)
  obtain ⟨c₅, hc₅⟩ := eventually_atTop.mp (h5.eventually_le_const (by positivity : (0 : ℝ) < rx / 2))
  have hν0 := P.toCutoffParams.ν0_pos
  refine ⟨max c₁ (max c₃ (max c₅ (max (1 / P.toCutoffParams.ν0) (12 * C₀x / (π * rx ^ 2) + 1)))), fun c hc d hd => ?_⟩
  have hcc₁ : c₁ ≤ c := (le_max_left _ _).trans hc
  have hcc₃ : c₃ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcc₅ : c₅ ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc
  have hcν : 1 / P.toCutoffParams.ν0 ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hc
  have hcx : 12 * C₀x / (π * rx ^ 2) + 1 ≤ c := ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hc
  have hsplit := hc₁ c hcc₁ d hd
  have hδlt : delta P.toCutoffParams c < δ₀ := hc₃ c hcc₃
  have hlam1 := hc₅ c hcc₅
  set P0 : CutoffParams := P.toCutoffParams with hP0def
  set δ : ℝ := delta P0 c with hδdef
  have hCx0 : 0 < 12 * C₀x / (π * rx ^ 2) := by positivity [Real.pi_pos]
  have hc1 : 1 < c := by linarith
  have hδpos : 0 < δ := by
    rw [hδdef]; unfold delta
    exact mul_pos (mul_pos hKδ (Real.rpow_pos_of_pos (by linarith) _)) (Real.log_pos hc1)
  have hN1 : 1 ≤ Nsplit P0 c := by
    unfold Nsplit
    refine Nat.one_le_iff_ne_zero.mpr ?_
    intro h0'
    have := Nat.floor_eq_zero.mp h0'
    have h2' : 1 ≤ P0.ν0 * c := by
      have := (div_le_iff₀ hν0).mp hcν
      linarith
    linarith
  have hN1' : (1 : ℝ) ≤ (Nsplit P0 c : ℝ) := by exact_mod_cast hN1
  have hxs' : xs P0 c < xiStar + rx := by
    obtain ⟨hMc, hbd⟩ := hsplit hN1'
    refine hxs P0 c rx C1 (xs P0 c) (UpperE1.chiShOf S P0 c (Nsplit P0 c : ℝ)) hrxpos (by linarith) hν hc1.le hN1 ?_ ?_ hMc hbd
    · have := hlam1; linarith
    · linarith
  have hxwin : ∀ x ∈ Icc (xiStar - rs) (xs P0 c), |x - xiStar| < r₁ := by
    intro x hx
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hs : c ^ (1 / 3 : ℝ) * δ = P0.Kδ * c ^ (-(2 / 3) : ℝ) * Real.log c := by
    rw [hδdef]; unfold delta
    have : c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ) = c ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc c ^ (1 / 3 : ℝ) * (P0.Kδ * c ^ (-1 : ℝ) * Real.log c)
        = P0.Kδ * (c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ)) * Real.log c := by ring
      _ = _ := by rw [this]
  have hlog : 0 < Real.log c := Real.log_pos hc1
  have hcpow : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hB0 : 0 ≤ Cw * (1 + P0.Kδ) * c ^ (-(2 / 3) : ℝ) * Real.log c := by
    have : 0 < c ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hCw1 : Cw ≤ Cw * (1 + P0.Kδ) := by nlinarith only [hCw, hKδ]
  have hder : ∀ x ∈ Icc (xiStar - rs) (xs P0 c), ContDiffAt ℝ 2 (fun y => tauReg P0 c (aOfX y)) x ∧
      |deriv (fun y => tauReg P0 c (aOfX y)) x| ≤ Cw * (1 + P0.Kδ) * c ^ (-(2 / 3) : ℝ) * Real.log c ∧
      |deriv (deriv (fun y => tauReg P0 c (aOfX y))) x| ≤ Cw * (1 + P0.Kδ) * c ^ (-(2 / 3) : ℝ) * Real.log c := by
    intro x hx
    obtain ⟨-, hcd, hd1, hd2⟩ := hwin (c ^ (1 / 3 : ℝ)) δ x hδpos hδlt (hxwin x hx)
    have hcw : Cw * |c ^ (1 / 3 : ℝ)| * δ ≤ Cw * (1 + P0.Kδ) * c ^ (-(2 / 3) : ℝ) * Real.log c := by
      rw [abs_of_pos hcpow]
      calc Cw * c ^ (1 / 3 : ℝ) * δ = Cw * (c ^ (1 / 3 : ℝ) * δ) := by ring
        _ = Cw * P0.Kδ * c ^ (-(2 / 3) : ℝ) * Real.log c := by rw [hs]; ring
        _ ≤ _ := by
          have : 0 < c ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
          have hh : 0 < c ^ (-(2 / 3) : ℝ) * Real.log c := by positivity
          nlinarith only [hh, hCw, hKδ]
    exact ⟨hcd, hd1.trans hcw, hd2.trans hcw⟩
  dsimp only
  refine ⟨fun x hx => ?_, fun x hx => (hder x hx).1.contDiffWithinAt, fun x hx => ?_⟩
  · obtain ⟨⟨hlo, hup⟩, -, -, -⟩ := hwin (c ^ (1 / 3 : ℝ)) δ x hδpos hδlt (hxwin x hx)
    refine ⟨le_trans ?_ hlo, hup.trans (mul_le_mul_of_nonneg_right hCw1 hδpos.le)⟩
    exact div_le_div_of_nonneg_left hδpos.le (by linarith) hCw1
  · obtain ⟨hc2, hd1, hd2⟩ := hder x hx
    exact within_bounds rfl hx hc2 hB0 hd1 hd2


/-- **`E1` gives the split clauses** for the Virasoro `xsplit`. -/
theorem e1split_of_E1 (h : E1) :
    UniformEst fun _ C P c _d => E1SplitS virasoroOuterStripDatum xsplit C P c :=
  UniformEst.imp h ⟨0, fun _ C P c d _ hS => by
    obtain ⟨hA, -, -, -, hE, -, -, -, -, -, -, -⟩ := hS
    intro hN
    exact ⟨(hA _ hN).1, (hE _ hN (by
      have : (Nsplit P.toCutoffParams c : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by linarith
      exact this)).1⟩⟩

/-- **`ETauReg` from `E1`** (Virasoro instance of `etauRegFor_of_split`).  Class: proved (input: `E1`). -/
theorem etauReg_of_E1 (h1 : E1) : ETauReg :=
  etauRegFor_of_split virasoroOuterStripDatum xsplit (e1split_of_E1 h1)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.etauRegFor_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etauRegFor_of_split

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.etauReg_of_E1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etauReg_of_E1

end FormalResearch.ModularBootstrap.FiveTerm
