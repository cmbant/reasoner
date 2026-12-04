module

public import FormalResearch.ModularBootstrap.FiveTerm.OuterTipDatum
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Assembly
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
  /-- Underlying fixed-weight crossing problem `(w, Q)` (`ctu:setup`, consumed by E5, A3, E9). -/
  prob : Crossing.FixedWeightProblem
  /-- Stripped regularised envelope `ℰ_δ^{(w,Q)}(b)` (`cts:smooth-env` (2), `ctu:strip`, consumed by E5, E9). -/
  EeExt : ℝ → ℂ → ℂ
  /-- Holomorphy of `ℰ_δ` on the thickened strip `{|Im b| < 1/2 + η_δ}` for `δ ∈ (0, 1/10)`. -/
  hEeExt_diff : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 10 →
    DifferentiableOn ℂ (EeExt δ) {b : ℂ | |b.im| < 1 / 2 + etaDelta δ}
  /-- Evenness of `ℰ_δ` on `ℂ` for `δ ∈ (0, 1/4)`. -/
  hEeExt_neg : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 4 → ∀ b : ℂ, EeExt δ (-b) = EeExt δ b
  /-- Positivity and reality of `ℰ_δ` on `ℝ` for `δ ∈ (0, 1/4)`. -/
  hEeExt_real : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 4 →
    ∀ x : ℝ, 0 < (EeExt δ (x : ℂ)).re ∧ (EeExt δ (x : ℂ)).im = 0
  /-- Uniform closed-strip bound `‖ℰ_δ(b)‖ ≤ C_E δ^{-1/2} e^{-2π|Re b|}` on `{|Im b| ≤ 1/2}`
  for `0 < δ < δ_0` (`cts:smooth-env` (2), `ctu:strip`). -/
  hEeExt_strip_le : ∃ δ0 CE : ℝ, 0 < δ0 ∧ δ0 < 1 / 10 ∧ 0 < CE ∧
    ∀ δ : ℝ, 0 < δ → δ < δ0 → ∀ b : ℂ, |b.im| ≤ 1 / 2 →
      ‖EeExt δ b‖ ≤ CE * δ ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π) * |b.re|)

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

/-- Shift source associated to `D.prob`. -/
noncomputable abbrev srcOf (D : UpperDatum) : Mixtures.ShiftSource :=
  Mixtures.ShiftSource.ofProblem D.prob

/-- Concrete Blaschke comb `B_D^{(D)}(b)` over `D : UpperDatum` (`cts:upper-design`, `ctu:tip-window`). -/
noncomputable def BDOf (D : UpperDatum) (P : UpperParams) (c d : ℝ) (b : ℂ) : ℂ :=
  blaschkeT (chi1Of D.toOuterTipDatum P.toCutoffParams c d : ℂ) b *
    ∏' j : ℕ, Upper.Design.pairT
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
      (epsPrimeOf D P c (j + 2)) b

/-- Concrete dressed comb `h_0^{(D)}(b) = ℰ_δ^{(D)}(b) B_D^{(D)}(b)` over `D : UpperDatum`. -/
noncomputable def h0Of (D : UpperDatum) (P : UpperParams) (c d : ℝ) (b : ℂ) : ℂ :=
  D.EeExt (delta P.toCutoffParams c) b * BDOf D P c d b

/-- Real profile `u^{(D)}(x) = Re(h_0^{(D)}(x))` on `ℝ_{≥ 0}` over `D : UpperDatum`. -/
noncomputable def uProfOf (D : UpperDatum) (P : UpperParams) (c d x : ℝ) : ℝ :=
  (h0Of D P c d (x : ℂ)).re

/-- Order-`(w - 1)` Hankel transform `ĥ_0^{(D)}(c x²/3)` over `D : UpperDatum`. -/
noncomputable def hhatProfOf (D : UpperDatum) (P : UpperParams) (c d x : ℝ) : ℝ :=
  Upper.Membership.hankelTransform D.prob.w (envProfile c (h0Of D P c d)) (c * x ^ 2 / 3)

/-- Cardy weight `V^{(D)}(t) = V_{c/12}^{(w,Q)}(t)` over `D : UpperDatum`. -/
noncomputable def VkerOf (D : UpperDatum) (c t : ℝ) : ℝ :=
  D.prob.cardyV (c / 12) t

/-- **`E5` over `D : UpperDatum`** (`cts:upper-design` (3), `ctu:upper-transfer`): decay, continuity,
and strip continuation of `h_0^{(D)}` and `ĥ_0^{(D)} = 𝓗_w h_0^{(D)}`. -/
def E5Of (D : UpperDatum) : Prop := UniformEst fun _ _ P c d =>
  ∃ C : ℝ, 0 ≤ C ∧
    (∀ x : ℝ, 0 ≤ x → |uProfOf D P c d x| + |hhatProfOf D P c d x| ≤ C * Real.exp (-(c * Lfun x) - 2 * π * x)) ∧
    ContinuousOn (envProfile c (h0Of D P c d)) (Ici 0) ∧
    ContinuousOn (Upper.Membership.hankelTransform D.prob.w (envProfile c (h0Of D P c d))) (Ici 0) ∧
    Upper.Membership.DecayBound c C (envProfile c (h0Of D P c d)) ∧
    Upper.Membership.DecayBound c C
      (Upper.Membership.hankelTransform D.prob.w (envProfile c (h0Of D P c d))) ∧
    ∃ H0 : ℂ → ℂ, Upper.Membership.StripContinuation c (envProfile c (h0Of D P c d)) H0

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

/-- Closed-strip upper bound for the Virasoro stripped envelope `EeExt` (`norm_EeExt_strip_le`). -/
lemma virasoro_EeExt_strip_le :
    ∃ δ0 CE : ℝ, 0 < δ0 ∧ δ0 < 1 / 10 ∧ 0 < CE ∧
      ∀ δ : ℝ, 0 < δ → δ < δ0 → ∀ b : ℂ, |b.im| ≤ 1 / 2 →
        ‖EeExt δ b‖ ≤ CE * δ ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π) * |b.re|) := by
  obtain ⟨δ1, CE, hδ1, hδ1_4, _, hCE, hbound⟩ := norm_EeExt_strip_le
  refine ⟨min δ1 (1 / 20), CE, lt_min hδ1 (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), hCE, fun δ hδ0 hδlt b hb => ?_⟩
  have hδ1' : δ < δ1 := hδlt.trans_le (min_le_left _ _)
  have hη : 0 < etaDelta δ := (etaDelta_mem hδ0 (hδ1'.trans hδ1_4)).1
  have hEst := hbound δ hδ0 hδ1' b (by linarith only [hb, hη])
  have hm : 0 ≤ min 1 (min ‖b - Complex.I / 2‖ ‖b + Complex.I / 2‖) := by positivity
  have hpow : (min 1 (min ‖b - Complex.I / 2‖ ‖b + Complex.I / 2‖) + δ) ^ (-(1 : ℝ) / 2) ≤
      δ ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hδ0 (le_add_of_nonneg_left hm) (by norm_num)
  have habs : (1 + |b.re|) ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num)
  refine hEst.trans ?_
  rw [neg_mul]
  calc _ ≤ CE * δ ^ (-(1 : ℝ) / 2) * (1 * Real.exp (-(2 * π * |b.re|))) := by gcongr
    _ = _ := by rw [one_mul]

/-- Virasoro `UpperDatum` (`w = 1`, `Q(q) = (1 - q)²`), built bottom-up from `virasoroOuterTipDatum`,
`Wslit_pos'`, `virasoro_Wslit_bdd`, `ecsubReg`, and `OuterS3Assembly` (no import cycle). -/
noncomputable def virasoroUpperDatum : UpperDatum where
  toOuterTipDatum := virasoroOuterTipDatum
  hWslit_pos := fun _ hy => Wslit_pos' hy
  hWslit_bdd := virasoro_Wslit_bdd
  CsubUp := UpperDesign.CsubUp
  hCsubUp_bdd := by
    obtain ⟨r0, C, hr0, hC, -, hreg⟩ := ecsubReg
    exact ⟨r0, C, hr0, hC, fun x hx hxr => (hreg x ⟨by linarith, by linarith⟩).1⟩
  prob := Crossing.virasoroProblem
  EeExt := OuterStrip.EeExt
  hEeExt_diff := fun hδ0 hδ1 => differentiableOn_EeExt hδ0 hδ1
  hEeExt_neg := fun hδ0 hδ4 => EeExt_neg hδ0 hδ4
  hEeExt_real := fun hδ0 hδ4 => EeExt_real_pos hδ0 hδ4
  hEeExt_strip_le := virasoro_EeExt_strip_le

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

lemma virasoroUpperDatum_prob : virasoroUpperDatum.prob = Crossing.virasoroProblem := rfl

lemma virasoroUpperDatum_EeExt : virasoroUpperDatum.EeExt = OuterStrip.EeExt := rfl

lemma srcOf_virasoro : srcOf virasoroUpperDatum = srcVir := rfl

lemma VkerOf_virasoro : VkerOf virasoroUpperDatum = Vker := rfl

lemma BDOf_virasoro (P : UpperParams) (c d : ℝ)
    (hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
    (hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ)) :
    BDOf virasoroUpperDatum P c d = BD P c d := by
  ext b
  unfold BDOf BD
  rw [virasoroUpperDatum_toOuterTipDatum, chi1Of_virasoro]
  congr 1
  refine tprod_congr fun j => ?_
  have hchi := chiTildeOf_virasoro P.toCutoffParams c ((j + 2 : ℕ) : ℝ) (hsh j)
  have heps : epsPrimeOf virasoroUpperDatum P c (j + 2) = epsPrime P c (j + 2) := by
    by_cases h1 : j + 2 ≤ P.n0
    · unfold epsPrimeOf epsPrime; rw [etaOf_virasoro_low P c h1]; rfl
    · by_cases h2 : j + 2 ≤ Nsplit P.toCutoffParams c
      · exact epsPrimeOf_virasoro_mid P c (hsh j) (hct (j + 2) (by omega) h2)
      · unfold epsPrimeOf epsPrime; rw [etaOf_virasoro_high P c h1 h2]; rfl
  rw [hchi, heps]

lemma h0Of_virasoro (P : UpperParams) (c d : ℝ)
    (hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
    (hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ)) :
    h0Of virasoroUpperDatum P c d = h0Vir P c d := by
  ext b
  unfold h0Of h0Vir
  rw [virasoroUpperDatum_EeExt, BDOf_virasoro P c d hsh hct]

lemma uProfOf_virasoro (P : UpperParams) (c d : ℝ)
    (hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
    (hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ)) :
    uProfOf virasoroUpperDatum P c d = uProf P c d := by
  ext x
  unfold uProfOf uProf
  rw [h0Of_virasoro P c d hsh hct]

lemma hhatProfOf_virasoro (P : UpperParams) (c d : ℝ)
    (hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
    (hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ)) :
    hhatProfOf virasoroUpperDatum P c d = hhatProf P c d := by
  ext x
  unfold hhatProfOf hhatProf
  rw [virasoroUpperDatum_prob, h0Of_virasoro P c d hsh hct]
  rfl

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.virasoroUpperDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms virasoroUpperDatum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.combAmpOf_mul_Rdel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combAmpOf_mul_Rdel

end FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
