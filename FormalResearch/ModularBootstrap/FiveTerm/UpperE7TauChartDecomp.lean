module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauCoreChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiDet

/-!
# FIVE-U package E7, part 92: exact reduction of `TauCoreChart` to three chart-defect inputs

`pieceTauCore - airyCoreE = tauChartPot + tauChartSite + tauChartFirst` for every `c > 0` with `N_split ≥ 1` and every `d, x`
(`pieceTauCore_sub_airy`: pure algebra, the continuum potential, `T_red`, the pair product and the lobe are kept literal).  All the constants
(`A`, `B`, `κ`, `λ`, `Ks`, `log 4π`) and the finite Airy product `F_{2N}` cancel exactly.  With `u = -κ σ̂(x)`, `N = N_split`:

* `tauChartPot = G_{2N}(u) - (4N + 1/2) log(κ/λ) + (Θ_K - Θ + ∫_{Y_c}^∞ 2M_c' log|T_y(x)|) + lobeTerm + (4/3) u_+^{3/2}`: the continuum
  potential (the cut integral `-∫_{ξ_*}^{Y_c} 2M_c' log|τ(x) - τ(y)| dy`, resp. the closed form `tau_potential_closed`) and the lobe versus the
  Airy continuum `G_{2N}` in the chart `σ̂`, `dM_c = dν`;
* `tauChartSite = Σ_{k=2}^{2N} (GPair_k - 2 log λ) = Σ_k log(D_k²/D̂_k²)`: the sites `χ̃_k` in the chart `σ̂` versus `τ`;
* `tauChartFirst = log T_red - 𝒦(x, χ'_1) - log λ = log|D_1/D̂_1|`: the first site.

`TauChartPot`, `TauChartSite`, `TauChartFirst` are the three named `PieceReg` inputs, `tauCoreChart_of_parts` the assembly.
Class: proved (algebra); the three inputs open.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE6
  FormalResearch.ModularBootstrap.Upper.Comb

/-- The Airy cut `2N + 1/4` as a real number. -/
noncomputable def tauChartCut (P : CutoffParams) (c : ℝ) : ℝ := ((2 * Nsplit P c : ℕ) : ℝ) + 1 / 4

/-- The continuum-and-lobe chart defect `tauChartPot`. -/
noncomputable def tauChartPot (P : UpperParams) (c _d x : ℝ) : ℝ :=
  airyGcl (tauChartCut P.toCutoffParams c) (-(kappaComb * sigmaHat P.toCutoffParams c x)) -
      (4 * (Nsplit P.toCutoffParams c : ℝ) + 1 / 2) * Real.log (kappaComb / lam c) +
    (pieceThetaK P.toCutoffParams c x - thetaPot P.toCutoffParams c x +
      ∫ y in Ioi (pieceYc P.toCutoffParams c), 2 * deriv (Mc P.toCutoffParams c) y * realLogT x y) +
    lobeTerm P.toCutoffParams c x + 4 / 3 * (max (-(kappaComb * sigmaHat P.toCutoffParams c x)) 0) ^ (3 / 2 : ℝ)

/-- The site chart defect `Σ_{k=2}^{2N} (GPair_k - 2 log λ)`. -/
noncomputable def tauChartSite (P : UpperParams) (c _d x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1), (GPair P c (j + 2) x - 2 * Real.log (lam c))

/-- The first-site chart defect `log T_red - 𝒦(x, χ'_1) - log λ`. -/
noncomputable def tauChartFirst (P : UpperParams) (c d x : ℝ) : ℝ :=
  Real.log (Tred P.toCutoffParams c d x) - langerK x (chi1 P.toCutoffParams c d) - Real.log (lam c)

/-- **Exact reduction**: `pieceTauCore - airyCoreE = tauChartPot + tauChartSite + tauChartFirst`. -/
theorem pieceTauCore_sub_airy (P : UpperParams) {c : ℝ} (hc : 0 < c) (hN : 1 ≤ Nsplit P.toCutoffParams c) (d x : ℝ) :
    pieceTauCore P c d x - airyCoreE P c d x = tauChartPot P c d x + tauChartSite P c d x + tauChartFirst P c d x := by
  have hl : 0 < lam c := lam_pos7 hc
  have hκ : 0 < kappaComb := kappaComb_pos
  generalize hNdef : Nsplit P.toCutoffParams c = N at hN
  have hK : 2 * N - 1 + 1 = 2 * N := by omega
  have hKc : (((2 * N - 1 : ℕ) : ℝ)) + 1 = 2 * (N : ℝ) := by
    have : ((2 * N - 1 + 1 : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by rw [hK]
    push_cast at this
    linarith
  have hF : airyFK (2 * N) (-(kappaComb * sigmaHat P.toCutoffParams c x)) =
      2 * Real.log (-(kappaComb * sigmaHat P.toCutoffParams c x) - airyZero 1) +
        ∑ j ∈ Finset.range (2 * N - 1), 2 * Real.log (-(kappaComb * sigmaHat P.toCutoffParams c x) - airyZero (j + 2)) -
        2 * Real.log (airyAi (-(kappaComb * sigmaHat P.toCutoffParams c x))) := by
    unfold airyFK airyZeroAbs
    rw [← hK, Finset.sum_range_succ']
    simp only [hK, zero_add]
    have : ∀ i : ℕ, (-(kappaComb * sigmaHat P.toCutoffParams c x)) + -airyZero (i + 1 + 1) =
        (-(kappaComb * sigmaHat P.toCutoffParams c x)) - airyZero (i + 2) := fun i => by ring_nf
    simp only [this]
    simp only [← sub_eq_add_neg]
    ring
  have hlogA : Real.log ((2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ)) =
      3 / 2 * (Real.log (2 * Real.sqrt 2 / π) - Real.log (lam c)) := by
    rw [Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hl.ne']
    rw [Real.log_div (by positivity) Real.pi_pos.ne']
    ring
  have hlogB : Real.log (4 * π * Real.sqrt kappaComb) = Real.log (4 * π) + Real.log kappaComb / 2 := by
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.2 hκ).ne', Real.log_sqrt hκ.le]
  have hlogKl : Real.log (kappaComb / lam c) = Real.log kappaComb - Real.log (lam c) :=
    Real.log_div hκ.ne' hl.ne'
  have hc22 : Real.log (π / (2 * Real.sqrt 2)) = Real.log π - Real.log (2 * Real.sqrt 2) :=
    Real.log_div Real.pi_pos.ne' (by positivity)
  have hc23 : Real.log (2 * Real.sqrt 2 / π) = Real.log (2 * Real.sqrt 2) - Real.log π :=
    Real.log_div (by positivity) Real.pi_pos.ne'
  have hsite : tauChartSite P c d x = ∑ j ∈ Finset.range (2 * N - 1), GPair P c (j + 2) x -
      ((2 * N - 1 : ℕ) : ℝ) * (2 * Real.log (lam c)) := by
    unfold tauChartSite
    rw [hNdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hRe : airyRp (-(kappaComb * sigmaHat P.toCutoffParams c x)) =
      Real.log (4 * π) + 4 / 3 * (max (-(kappaComb * sigmaHat P.toCutoffParams c x)) 0) ^ (3 / 2 : ℝ) := rfl
  have e1 : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  unfold pieceTauCore pieceFTau pieceTauTail airyCoreE airyEK tauChartPot tauChartFirst Ks tauChartCut
  rw [hsite, hNdef, hF, hRe, hlogA, hlogB, hlogKl, hc22, e1]
  have hK2 : (((2 * N - 1 : ℕ) : ℝ)) = 2 * (N : ℝ) - 1 := by linarith
  simp only [hK2, hc23]
  ring

/-- `PieceReg` is invariant under changing the function for `c ≥ c₀`. -/
theorem pieceReg_congr {ρ₂ : ℝ} {P : UpperParams} {Ce Cs c0 : ℝ} {F F' : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ c d x, c0 ≤ c → F c d x = F' c d x) (hF : PieceReg ρ₂ P Ce Cs F) : PieceReg ρ₂ P Ce Cs F' := by
  obtain ⟨C, c₂, hC, hc₂, H⟩ := hF
  refine ⟨C, max c₂ c0, hC, le_trans hc₂ (le_max_left _ _), fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 => ?_⟩
  have hc2 : c₂ ≤ c := (le_max_left _ _).trans hc
  have hc0 : c0 ≤ c := (le_max_right _ _).trans hc
  obtain ⟨G, D, B, hf, hB, hGD, hDc, hGE, hb⟩ := H c d hc2 hH hdisp heps hd hd3 lo hlo1 hlo2
  have hfun : F' c d = F c d := funext fun y => (h c d y hc0).symm
  refine ⟨G, D, B, hf, hB, hGD, hDc, fun x hx hbd => (hGE x hx hbd).trans (h c d x hc0), fun x hx hxB => ?_⟩
  rw [hfun]
  exact hb x hx hxB

/-- Named input (a): the continuum and lobe versus the Airy continuum `G_{2N}` in the chart `σ̂` (`dM_c = dν`;
TeX `ctu:tip-kernel (1)`, Step 3).  The tip layer `|τ| ≲ 1/c` carries an `O(c^{-1/2})` cancellation between `lobeTerm`, `(4/3) u_+^{3/2}`
and the continuum, so it is a single input. -/
def TauChartPot : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceReg ρ₂ P Ce Cs (tauChartPot P)

/-- Named input (b): the sites `χ̃_k` in the chart `σ̂` versus `τ` (`Σ_k log (D_k²/D̂_k²)`, a smooth-kernel midpoint sum). -/
def TauChartSite : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceReg ρ₂ P Ce Cs (tauChartSite P)

/-- Named input (c): the first site, `log|D_1/D̂_1|`. -/
def TauChartFirst : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceReg ρ₂ P Ce Cs (tauChartFirst P)

/-- **`TauCoreChart` from the three chart-defect inputs.** -/
theorem tauCoreChart_of_parts (h1 : TauChartPot) (h2 : TauChartSite) (h3 : TauChartFirst) : TauCoreChart := by
  obtain ⟨r₁, hr₁, ν₁, hν₁, H₁⟩ := h1
  obtain ⟨r₂, hr₂, ν₂, hν₂, H₂⟩ := h2
  obtain ⟨r₃, hr₃, ν₃, hν₃, H₃⟩ := h3
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), min ν₁ (min ν₂ ν₃), lt_min hν₁ (lt_min hν₂ hν₃),
    fun ρ₂ hρ P hP Ce Cs hCs => ?_⟩
  have hρ1 : ρ₂ ≤ r₁ := hρ.trans (min_le_left _ _)
  have hρ2 : ρ₂ ≤ r₂ := hρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : ρ₂ ≤ r₃ := hρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hP1 : P.ν0 ≤ ν₁ := hP.trans (min_le_left _ _)
  have hP2 : P.ν0 ≤ ν₂ := hP.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hP3 : P.ν0 ≤ ν₃ := hP.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsum := pieceReg_add (pieceReg_add (H₁ ρ₂ hρ1 P hP1 Ce Cs hCs) (H₂ ρ₂ hρ2 P hP2 Ce Cs hCs))
    (H₃ ρ₂ hρ3 P hP3 Ce Cs hCs)
  have hν := P.ν0_pos
  refine pieceReg_congr (c0 := 2 / P.ν0) (fun c d x hc => ?_) hsum
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hN : 1 ≤ Nsplit P.toCutoffParams c := by exact_mod_cast (nsplit_ge P.toCutoffParams hc).1
  rw [pieceTauCore_sub_airy P hc0 hN d x]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauCoreChart_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauCoreChart_of_parts

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The continuum-and-lobe chart defect `tauChartPot`. -/
noncomputable def tauChartPotOf (D : OuterTipDatum) (P : UpperParams) (c _d x : ℝ) : ℝ :=
  airyGcl (tauChartCut P.toCutoffParams c) (-(kappaComb * sigmaHatOf D P.toCutoffParams c x)) -
      (4 * (Nsplit P.toCutoffParams c : ℝ) + 1 / 2) * Real.log (kappaComb / lam c) +
    (pieceThetaKOf D P.toCutoffParams c x - thetaPotOf D.toOuterStripDatum P.toCutoffParams c x +
      ∫ y in Ioi (pieceYcOf D P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * realLogT x y) +
    lobeTermOf D P.toCutoffParams c x + 4 / 3 * (max (-(kappaComb * sigmaHatOf D P.toCutoffParams c x)) 0) ^ (3 / 2 : ℝ)


/-- The first-site chart defect `log T_red - 𝒦(x, χ'_1) - log λ`. -/
noncomputable def tauChartFirstOf (D : OuterTipDatum) (P : UpperParams) (c d x : ℝ) : ℝ :=
  Real.log (TredOf D P.toCutoffParams c d x) - langerK x (chi1Of D P.toCutoffParams c d) - Real.log (lam c)




/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The site chart defect `Σ_{k=2}^{2N} (GPair_k - 2 log λ)`. -/
noncomputable def tauChartSiteOf (D : UpperDatum) (P : UpperParams) (c _d x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1), (GPairOf D P c (j + 2) x - 2 * Real.log (lam c))


/-- **Exact reduction**: `pieceTauCore - airyCoreE = tauChartPot + tauChartSite + tauChartFirst`. -/
theorem pieceTauCore_sub_airyOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (hN : 1 ≤ Nsplit P.toCutoffParams c) (d x : ℝ) :
    pieceTauCoreOf D P c d x - airyCoreEOf D.toOuterTipDatum P c d x = tauChartPotOf D.toOuterTipDatum P c d x + tauChartSiteOf D P c d x + tauChartFirstOf D.toOuterTipDatum P c d x := by
  have hl : 0 < lam c := lam_pos7 hc
  have hκ : 0 < kappaComb := kappaComb_pos
  generalize hNdef : Nsplit P.toCutoffParams c = N at hN
  have hK : 2 * N - 1 + 1 = 2 * N := by omega
  have hKc : (((2 * N - 1 : ℕ) : ℝ)) + 1 = 2 * (N : ℝ) := by
    have : ((2 * N - 1 + 1 : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by rw [hK]
    push_cast at this
    linarith
  have hF : airyFK (2 * N) (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) =
      2 * Real.log (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) - airyZero 1) +
        ∑ j ∈ Finset.range (2 * N - 1), 2 * Real.log (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) - airyZero (j + 2)) -
        2 * Real.log (airyAi (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x))) := by
    unfold airyFK airyZeroAbs
    rw [← hK, Finset.sum_range_succ']
    simp only [hK, zero_add]
    have : ∀ i : ℕ, (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) + -airyZero (i + 1 + 1) =
        (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) - airyZero (i + 2) := fun i => by ring_nf
    simp only [this]
    simp only [← sub_eq_add_neg]
    ring
  have hlogA : Real.log ((2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ)) =
      3 / 2 * (Real.log (2 * Real.sqrt 2 / π) - Real.log (lam c)) := by
    rw [Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hl.ne']
    rw [Real.log_div (by positivity) Real.pi_pos.ne']
    ring
  have hlogB : Real.log (4 * π * Real.sqrt kappaComb) = Real.log (4 * π) + Real.log kappaComb / 2 := by
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.2 hκ).ne', Real.log_sqrt hκ.le]
  have hlogKl : Real.log (kappaComb / lam c) = Real.log kappaComb - Real.log (lam c) :=
    Real.log_div hκ.ne' hl.ne'
  have hc22 : Real.log (π / (2 * Real.sqrt 2)) = Real.log π - Real.log (2 * Real.sqrt 2) :=
    Real.log_div Real.pi_pos.ne' (by positivity)
  have hc23 : Real.log (2 * Real.sqrt 2 / π) = Real.log (2 * Real.sqrt 2) - Real.log π :=
    Real.log_div (by positivity) Real.pi_pos.ne'
  have hsite : tauChartSiteOf D P c d x = ∑ j ∈ Finset.range (2 * N - 1), GPairOf D P c (j + 2) x -
      ((2 * N - 1 : ℕ) : ℝ) * (2 * Real.log (lam c)) := by
    unfold tauChartSiteOf
    rw [hNdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hRe : airyRp (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) =
      Real.log (4 * π) + 4 / 3 * (max (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) 0) ^ (3 / 2 : ℝ) := rfl
  have e1 : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  unfold pieceTauCoreOf pieceFTauOf pieceTauTailOf airyCoreEOf airyEK tauChartPotOf tauChartFirstOf Ks tauChartCut
  rw [hsite, hNdef, hF, hRe, hlogA, hlogB, hlogKl, hc22, e1]
  have hK2 : (((2 * N - 1 : ℕ) : ℝ)) = 2 * (N : ℝ) - 1 := by linarith
  simp only [hK2, hc23]
  ring


/-- `PieceReg` is invariant under changing the function for `c ≥ c₀`. -/
theorem pieceReg_congrOf (D : UpperDatum) {ρ₂ : ℝ} {P : UpperParams} {Ce Cs c0 : ℝ} {F F' : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ c d x, c0 ≤ c → F c d x = F' c d x) (hF : PieceRegOf D ρ₂ P Ce Cs F) : PieceRegOf D ρ₂ P Ce Cs F' := by
  obtain ⟨C, c₂, hC, hc₂, H⟩ := hF
  refine ⟨C, max c₂ c0, hC, le_trans hc₂ (le_max_left _ _), fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 => ?_⟩
  have hc2 : c₂ ≤ c := (le_max_left _ _).trans hc
  have hc0 : c0 ≤ c := (le_max_right _ _).trans hc
  obtain ⟨G, Dd, B, hf, hB, hGD, hDc, hGE, hb⟩ := H c d hc2 hH hdisp heps hd hd3 lo hlo1 hlo2
  have hfun : F' c d = F c d := funext fun y => (h c d y hc0).symm
  refine ⟨G, Dd, B, hf, hB, hGD, hDc, fun x hx hbd => (hGE x hx hbd).trans (h c d x hc0), fun x hx hxB => ?_⟩
  rw [hfun]
  exact hb x hx hxB


/-- Named input (a): the continuum and lobe versus the Airy continuum `G_{2N}` in the chart `σ̂` (`dM_c = dν`;
TeX `ctu:tip-kernel (1)`, Step 3).  The tip layer `|τ| ≲ 1/c` carries an `O(c^{-1/2})` cancellation between `lobeTerm`, `(4/3) u_+^{3/2}`
and the continuum, so it is a single input. -/
def TauChartPotOf (D : UpperDatum) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (tauChartPotOf D.toOuterTipDatum P)


/-- Named input (b): the sites `χ̃_k` in the chart `σ̂` versus `τ` (`Σ_k log (D_k²/D̂_k²)`, a smooth-kernel midpoint sum). -/
def TauChartSiteOf (D : UpperDatum) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (tauChartSiteOf D P)


/-- Named input (c): the first site, `log|D_1/D̂_1|`. -/
def TauChartFirstOf (D : UpperDatum) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (tauChartFirstOf D.toOuterTipDatum P)


/-- **`TauCoreChart` from the three chart-defect inputs.** -/
theorem tauCoreChart_of_partsOf (D : UpperDatum) (h1 : TauChartPotOf D) (h2 : TauChartSiteOf D) (h3 : TauChartFirstOf D) : TauCoreChartOf D := by
  obtain ⟨r₁, hr₁, ν₁, hν₁, H₁⟩ := h1
  obtain ⟨r₂, hr₂, ν₂, hν₂, H₂⟩ := h2
  obtain ⟨r₃, hr₃, ν₃, hν₃, H₃⟩ := h3
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), min ν₁ (min ν₂ ν₃), lt_min hν₁ (lt_min hν₂ hν₃),
    fun ρ₂ hρ P hP Ce Cs hCs => ?_⟩
  have hρ1 : ρ₂ ≤ r₁ := hρ.trans (min_le_left _ _)
  have hρ2 : ρ₂ ≤ r₂ := hρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : ρ₂ ≤ r₃ := hρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hP1 : P.ν0 ≤ ν₁ := hP.trans (min_le_left _ _)
  have hP2 : P.ν0 ≤ ν₂ := hP.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hP3 : P.ν0 ≤ ν₃ := hP.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsum := pieceReg_addOf D (pieceReg_addOf D (H₁ ρ₂ hρ1 P hP1 Ce Cs hCs) (H₂ ρ₂ hρ2 P hP2 Ce Cs hCs))
    (H₃ ρ₂ hρ3 P hP3 Ce Cs hCs)
  have hν := P.ν0_pos
  refine pieceReg_congrOf D (c0 := 2 / P.ν0) (fun c d x hc => ?_) hsum
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hN : 1 ≤ Nsplit P.toCutoffParams c := by exact_mod_cast (nsplit_ge P.toCutoffParams hc).1
  rw [pieceTauCore_sub_airyOf D P hc0 hN d x]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceTauCore_sub_airyOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceTauCore_sub_airyOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_congrOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_congrOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauCoreChart_of_partsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauCoreChart_of_partsOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
