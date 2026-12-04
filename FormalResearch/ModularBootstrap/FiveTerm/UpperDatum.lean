module

public import FormalResearch.ModularBootstrap.FiveTerm.OuterTipDatum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubHolo
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandTarget

/-!
# Minimal upper-design datum `UpperDatum` for FIVE-U package E1 (`cts:design`, `ctu:B0`, `ctu:Csub`)

Minimal record `UpperDatum` extending `OuterTipDatum` with exactly the data beyond the outer-phase
tip datum read by the remaining E1 files (`UpperE1Height`, `UpperE1Mid*`, `UpperE1`, `UpperE1Final`):

* strict positivity `hWslit_pos` of `Wslit` on `(0, 1)` (strengthening `hWslit_nonneg` of `OuterTipDatum`)
  and local upper boundedness `hWslit_bdd` of `Wslit` on `(0, 1 / 2]` (used by `combAmpOf_mul_Rdel` and
  `comb_lowerOf`);
* the secant divided-difference coefficient `CsubUp : ℝ → ℝ` (`cts:regI-vdC`, `ctu:Csub`) and its local
  boundedness `hCsubUp_bdd` on a right tip window `(ξ_*, ξ_* + r₀)` (used by `window_constOf` and
  `mid_factsOf`).

All other design objects appearing in E1 (`Rdel`, `epsTip`, `coshm1II`, `etaOfCoshm1`, `TXi`, `Upsilon`,
`aOfX`, `sigmaDelta`, `tauReg`) are pure conformal/CFU geometry, already independent of `(w, Q)`.

From `UpperDatum` we define the parametrised E1 comb amplitude, secant height correction, and pair-height
profiles (`combAmpOf`, `qSubOf`, `coshm1Of`, `etaOf`, `epsPrimeOf`), prove the generic closed-form target
`combAmpOf_mul_Rdel`, and instantiate `virasoroUpperDatum` bottom-up from `virasoroOuterTipDatum`,
`Wslit_pos'`, and `ecsubReg` (no import cycle).
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.Special
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.UpperE1

namespace FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-! ### 1. Minimal upper-design datum `UpperDatum` -/

/-- Minimal extension of `OuterTipDatum` holding exactly the extra data consumed by E1's
middle-band heights and full E1 assembly (`cts:design`, `ctu:Csub`). -/
structure UpperDatum extends OuterTipDatum where
  /-- Strict positivity of the slit modulus `W_slit(y) > 0` on `y ∈ (0, 1)`. -/
  hWslit_pos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < Wslit y
  /-- Upper bound on the slit modulus near the tip: `W_slit(y) ≤ M_W` on `(0, 1 / 2]`. -/
  hWslit_bdd : ∃ MW : ℝ, 0 < MW ∧ ∀ y : ℝ, 0 < y → y ≤ 1 / 2 → Wslit y ≤ MW
  /-- Secant divided-difference coefficient `C_sub^up(x)` (`cts:regI-vdC`, `ctu:Csub`). -/
  CsubUp : ℝ → ℝ
  /-- Local boundedness of `C_sub^up` on a right tip window `(ξ_*, ξ_* + r₀)`. -/
  hCsubUp_bdd : ∃ r0 C : ℝ, 0 < r0 ∧ 0 < C ∧ ∀ x : ℝ, xiStar < x → x < xiStar + r0 → |CsubUp x| ≤ C

/-! ### 2. Parametrised E1 height objects over `UpperDatum` -/

/-- Comb amplitude `2 |F_δ^{(D)}(iy(x))| T_{ξ_*}(x)^{-3/2}` over `D : OuterStripDatum`. -/
noncomputable def combAmpOf (D : OuterStripDatum) (δ x : ℝ) : ℝ :=
  2 * ‖fDelta D.Gout δ (Complex.I * (yOfX x : ℂ))‖ * (TXi x) ^ (-(3 / 2) : ℝ)

/-- Secant height correction `q_sub^{(D)}(x)` (`cts:design`) over `D : UpperDatum`. -/
noncomputable def qSubOf (D : UpperDatum) (P : CutoffParams) (c x : ℝ) : ℝ :=
  D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
      (2 ^ (2 / 3 : ℝ) * kappaComb * sigmaHatOf D.toOuterTipDatum P c x) ^ (1 / 2 : ℝ) *
      Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) * kappaComb *
        sigmaHatOf D.toOuterTipDatum P c x)) /
    combAmpOf D.toOuterStripDatum (delta P c) x

/-- Pair-height profile `cosh(2π η_k^{(D)}) - 1` (`cts:design`, all three regimes) over `D : UpperDatum`. -/
noncomputable def coshm1Of (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ :=
  if k ≤ P.n0 then
    Real.cosh (2 * π * (P.CI * c ^ (-(1 / 6) : ℝ) * (delta P.toCutoffParams c) ^ (1 / 2 : ℝ))) - 1
  else if k ≤ Nsplit P.toCutoffParams c then
    Upsilon c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) k *
      (Rdel (delta P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
            (aOfX (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) * |airyZero k|))) -
        qSubOf D P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) +
        P.CI * Rdel (delta P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
            (aOfX (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) * |airyZero k|))) *
          ((k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
            lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c) +
        P.CI * (c ^ (-(2 / 3) : ℝ) *
            tauReg P.toCutoffParams c (aOfX (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) *
            (k : ℝ) ^ (-(2 / 3) : ℝ) +
          c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) + c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) +
          c ^ (-2 : ℝ) * (k : ℝ)))
  else coshm1II P c (chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ))

/-- Pair heights `η_k^{(D)}` clipped at `0` over `D : UpperDatum`. -/
noncomputable def etaOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ :=
  etaOfCoshm1 (coshm1Of D P c k)

/-- Physical pair widths `ε'_k^{(D)} = η_k^{(D)} / M_c^{(D)}'(χ^sh_k)` over `D : UpperDatum`. -/
noncomputable def epsPrimeOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ :=
  etaOf D P c k / deriv (McOf D.toOuterStripDatum P.toCutoffParams c)
    (chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ))

/-! ### 3. Generic closed-form target identity `combAmpOf_mul_Rdel` -/

/-- Closed-form band target over any `D : UpperDatum`:
`combAmpOf D δ x · Rdel δ x = 8 (1 - y²) / (y (1 + y²)² D.Wslit y) · ‖m_δ(e^{-iψ(x)})‖`. -/
theorem combAmpOf_mul_Rdel (D : UpperDatum) {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : xiStar < x) :
    combAmpOf D.toOuterStripDatum δ x * Rdel δ x =
      8 * (1 - yOfX x ^ 2) / (yOfX x * (1 + yOfX x ^ 2) ^ 2 * D.Wslit (yOfX x)) *
        ‖mEps δ (starRingEnd ℂ (wPt (yOfX x)))‖ := by
  have hy := OuterStrip.yOfX_mem hx
  obtain ⟨hy0, hy1⟩ := hy
  set y : ℝ := yOfX x with hydef
  have hW : 0 < D.Wslit y := D.hWslit_pos y ⟨hy0, hy1⟩
  have hT : (TXi x) ^ (-(3 / 2) : ℝ) = 1 / y ^ 3 := by
    rw [TXi_eq hx, ← hydef, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]
    norm_num
  have hGn : ‖D.Gout (Complex.I * (y : ℂ))‖ = D.Wslit y := by
    rw [D.gout_polar y ⟨hy0, hy1⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW,
      Complex.norm_exp]
    simp
  have hfs : ‖fStar D.Gout (Complex.I * (y : ℂ))‖ = (1 - y ^ 2) / D.Wslit y := by
    unfold fStar
    rw [norm_div, hGn]
    congr 1
    rw [show (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 = ((1 - y ^ 2 : ℝ) : ℂ) by
        push_cast; rw [mul_pow, Complex.I_sq]; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith only [hy0, hy1])]
  have hu : 0 < ‖mEps δ (Complex.I * (y : ℂ))‖ := by
    have := one_le_norm_mEps_slit hy0 hy1 hδ0 hδ1
    linarith
  unfold combAmpOf Rdel detuneR
  rw [hT, ← hydef]
  have hfd : ‖fDelta D.Gout δ (Complex.I * (y : ℂ))‖ =
      ‖mEps δ (Complex.I * (y : ℂ))‖ * ((1 - y ^ 2) / D.Wslit y) := by
    unfold fDelta; rw [norm_mul, hfs]
  rw [hfd]
  unfold qSlit
  have h1 : (0 : ℝ) < 1 + y ^ 2 := by positivity
  field_simp
  ring

/-! ### 4. Virasoro `UpperDatum` instance (bottom-up, no import cycle) -/

private lemma xOf_le_tip {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 2) : xOf y ≤ Real.arsinh 3 / π := by
  unfold xOf
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply Real.arsinh_le_arsinh.mpr
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  unfold uSlit
  have h1 : 0 < 1 - y ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hy, hy0, h1, mul_pos hy0 hy0]

/-- Virasoro slit weight upper bound near the tip: `W_slit(y) ≤ M_W` for `0 < y ≤ 1 / 2`. -/
lemma virasoro_Wslit_bdd : ∃ MW : ℝ, 0 < MW ∧ ∀ y : ℝ, 0 < y → y ≤ 1 / 2 → Wslit y ≤ MW := by
  have hξ := xiStar_pos
  have hpi := Real.pi_pos
  set e0 : ℝ := 1 - Real.exp (-(4 * π * xiStar)) with he0
  have he0p : 0 < e0 := by
    rw [he0, sub_pos]
    have := Real.exp_lt_exp.mpr (show -(4 * π * xiStar) < 0 by nlinarith)
    simpa using this
  set Xm : ℝ := Real.arsinh 3 / π with hXm
  have hXm0 : 0 < Xm := div_pos (Real.arsinh_pos_iff.mpr (by norm_num)) hpi
  refine ⟨√(Xm / xiStar) / e0 ^ 2 * 2, by positivity, fun y hy0 hy => ?_⟩
  have hy1 : y < 1 := by linarith
  have hxp : 0 < xOf y := xOf_pos ⟨hy0, hy1⟩
  have hxle := xOf_le_tip hy0 hy
  unfold Wslit
  rw [← he0]
  have hA : √(xOf y / xiStar) ≤ √(Xm / xiStar) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hxle hξ.le)
  have hB0 : 0 ≤ (1 - Real.exp (-(4 * π * xOf y))) / e0 := by
    apply div_nonneg _ he0p.le
    rw [sub_nonneg]; apply Real.exp_le_one_iff.mpr; nlinarith
  have hB1 : (1 - Real.exp (-(4 * π * xOf y))) / e0 ≤ 1 / e0 := by
    apply div_le_div_of_nonneg_right _ he0p.le
    have := Real.exp_pos (-(4 * π * xOf y)); linarith
  have hB2 : ((1 - Real.exp (-(4 * π * xOf y))) / e0) ^ 2 ≤ (1 / e0) ^ 2 :=
    pow_le_pow_left₀ hB0 hB1 2
  have hD : 1 / 2 ≤ (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4) := by
    have h1 : 1 ≤ √(1 + 6 * y ^ 2 + y ^ 4) := by
      rw [Real.one_le_sqrt]; nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
    have h3 : 3 / 4 ≤ 1 - y ^ 2 := by nlinarith only [hy, hy0]
    calc (1 : ℝ) / 2 ≤ 3 / 4 * 1 := by norm_num
      _ ≤ (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4) := mul_le_mul h3 h1 (by norm_num) (by linarith)
  have hD0 : 0 < (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4) := by linarith
  rw [div_le_iff₀ hD0]
  have h1 : √(xOf y / xiStar) * ((1 - Real.exp (-(4 * π * xOf y))) / e0) ^ 2 ≤
      √(Xm / xiStar) * (1 / e0) ^ 2 :=
    mul_le_mul hA hB2 (sq_nonneg _) (Real.sqrt_nonneg _)
  have h2 : √(Xm / xiStar) * (1 / e0) ^ 2 = √(Xm / xiStar) / e0 ^ 2 := by field_simp
  have h3 : 0 ≤ √(Xm / xiStar) / e0 ^ 2 := by positivity
  nlinarith only [h1, h2, hD, h3]

/-- Virasoro `UpperDatum` (`w = 1`, `Q(q) = (1 - q)²`), built bottom-up from `virasoroOuterTipDatum`,
`Wslit_pos'`, `virasoro_Wslit_bdd`, and `ecsubReg` (no import cycle). -/
noncomputable def virasoroUpperDatum : UpperDatum where
  toOuterTipDatum := virasoroOuterTipDatum
  hWslit_pos := fun _ hy => Wslit_pos' hy
  hWslit_bdd := virasoro_Wslit_bdd
  CsubUp := UpperDesign.CsubUp
  hCsubUp_bdd := by
    obtain ⟨r0, C, hr0, hC, -, hreg⟩ := ecsubReg
    exact ⟨r0, C, hr0, hC, fun x hx hxr => (hreg x ⟨by linarith, by linarith⟩).1⟩

/-! ### 5. Virasoro bridge lemmas -/

lemma virasoroUpperDatum_toOuterTipDatum :
    virasoroUpperDatum.toOuterTipDatum = virasoroOuterTipDatum := rfl

lemma virasoroUpperDatum_toOuterStripDatum :
    virasoroUpperDatum.toOuterStripDatum = virasoroOuterStripDatum := rfl

lemma virasoroUpperDatum_CsubUp : virasoroUpperDatum.CsubUp = UpperDesign.CsubUp := rfl

lemma combAmpOf_virasoro : combAmpOf virasoroOuterStripDatum = combAmp := rfl

lemma qSubOf_virasoro (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar ≤ x) :
    qSubOf virasoroUpperDatum P c x = qSub P c x := by
  unfold qSubOf qSub
  rw [virasoroUpperDatum_CsubUp, virasoroUpperDatum_toOuterTipDatum,
    sigmaHatOf_virasoro P c hx]
  rfl

lemma coshm1Of_virasoro_low (P : UpperParams) (c : ℝ) {k : ℕ} (hk : k ≤ P.n0) :
    coshm1Of virasoroUpperDatum P c k = coshm1 P c k := by
  unfold coshm1Of coshm1
  simp only [hk, ↓reduceIte]

lemma coshm1Of_virasoro_high (P : UpperParams) (c : ℝ) {k : ℕ}
    (hk1 : ¬ k ≤ P.n0) (hk2 : ¬ k ≤ Nsplit P.toCutoffParams c) :
    coshm1Of virasoroUpperDatum P c k = coshm1 P c k := by
  unfold coshm1Of coshm1
  simp only [hk1, hk2, ↓reduceIte]
  rfl

lemma coshm1Of_virasoro_mid (P : UpperParams) (c : ℝ) {k : ℕ}
    (hsh : xiStar ≤ chiSh P.toCutoffParams c (k : ℝ))
    (hct : xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ)) :
    coshm1Of virasoroUpperDatum P c k = coshm1 P c k := by
  by_cases h1 : k ≤ P.n0
  · exact coshm1Of_virasoro_low P c h1
  · by_cases h2 : k ≤ Nsplit P.toCutoffParams c
    · unfold coshm1Of coshm1
      simp only [h1, h2, ↓reduceIte, virasoroUpperDatum_toOuterTipDatum]
      have hchi := chiTildeOf_virasoro P.toCutoffParams c (k : ℝ) hsh
      rw [hchi, qSubOf_virasoro P.toCutoffParams c hct]
    · exact coshm1Of_virasoro_high P c h1 h2

lemma etaOf_virasoro_low (P : UpperParams) (c : ℝ) {k : ℕ} (hk : k ≤ P.n0) :
    etaOf virasoroUpperDatum P c k = UpperDesign.eta P c k := by
  unfold etaOf UpperDesign.eta
  rw [coshm1Of_virasoro_low P c hk]

lemma etaOf_virasoro_high (P : UpperParams) (c : ℝ) {k : ℕ}
    (hk1 : ¬ k ≤ P.n0) (hk2 : ¬ k ≤ Nsplit P.toCutoffParams c) :
    etaOf virasoroUpperDatum P c k = UpperDesign.eta P c k := by
  unfold etaOf UpperDesign.eta
  rw [coshm1Of_virasoro_high P c hk1 hk2]

lemma etaOf_virasoro_mid (P : UpperParams) (c : ℝ) {k : ℕ}
    (hsh : xiStar ≤ chiSh P.toCutoffParams c (k : ℝ))
    (hct : xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ)) :
    etaOf virasoroUpperDatum P c k = UpperDesign.eta P c k := by
  unfold etaOf UpperDesign.eta
  rw [coshm1Of_virasoro_mid P c hsh hct]

lemma epsPrimeOf_virasoro_mid (P : UpperParams) (c : ℝ) {k : ℕ}
    (hsh : xiStar ≤ chiSh P.toCutoffParams c (k : ℝ))
    (hct : xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ)) :
    epsPrimeOf virasoroUpperDatum P c k = epsPrime P c k := by
  unfold epsPrimeOf epsPrime
  rw [etaOf_virasoro_mid P c hsh hct]
  rfl

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.virasoroUpperDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms virasoroUpperDatum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.combAmpOf_mul_Rdel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combAmpOf_mul_Rdel

end FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
