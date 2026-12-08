module

public import FormalResearch.ModularBootstrap.FiveTerm.OuterTipDatum
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Assembly
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Lobe
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubHolo
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandTarget
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeIdentity
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpAmpBound
public import FormalResearch.ModularBootstrap.Mixtures.JetsAmp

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

/-- `δ = 0`, `k = ∞`, `F = 0` smooth amplitude factor `ampFix(b) (-i b)^{w - 1} b^{1/2}`
(`cts:regI-vdC`, `ctu:B0`). -/
noncomputable def smoothAmp0OfFields (w : ℕ) (ampFix : ℂ → ℂ) (b : ℂ) : ℂ :=
  ampFix b * (-Complex.I * b) ^ (w - 1) * b ^ (1 / 2 : ℂ)

/-- `δ = 0`, `k = ∞`, `F = 0` chart limit amplitude `ampB0` over raw datum fields
(`cts:regI-vdC`, `ctu:B0`). -/
noncomputable def ampB0OfFields (w : ℕ) (ampFix : ℂ → ℂ) (D0 : OuterTipDatum) (s a : ℂ) : ℂ :=
  (1 / virXPrime a) ^ (w - 1) * regR 0 s a *
    starRingEnd ℂ (smoothAmp0OfFields w ampFix (starRingEnd ℂ (virV s a) + Complex.I / 2)) *
    deriv (fun t => virV t a) s *
    Complex.exp (-(Complex.I * ((psiKtip : ℂ) * D0.psi0 (a / (psiKtip : ℂ))) * s))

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
  /-- `δ`-independent smooth envelope factor `ampFix^{(D)}(b) = Ê^{(D)}(b) e^{-(3/2) φ_{ξ_*}(b)}`
  (`cts:smooth-env` (2), `ctu:smooth-env`, consumed by E3). -/
  ampFix : ℂ → ℂ
  /-- Exact regulariser factorisation on `bandUpper (1/16)` below the branch height `1/2 + η_δ`
  (`cts:smooth-env` (2), `ctu:smooth-env`). -/
  hEeExt_factor : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 10 → ∀ {b : ℂ},
    b ∈ bandUpper (1 / 16) → b.im < 1 / 2 + etaDelta δ →
    EeExt δ b * Complex.exp (toOuterStripDatum.DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b) =
      (1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ)) * ampFix b
  /-- Holomorphy of `ampFix` on the upper band `|Im b - 1/2| < 1/8`. -/
  hampFix_diff : DifferentiableOn ℂ ampFix (bandUpper (1 / 8))
  /-- Zero-freeness and uniform first/second log-derivative bounds for `ampFix` on `|Im b - 1/2| ≤ 1/20`
  (`cts:SDV-upper`, `ctu:smooth-env`). -/
  hampFix_logDeriv : ∃ C : ℝ, 0 ≤ C ∧
    (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 20 → ampFix b ≠ 0) ∧
    (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 20 →
      ‖deriv ampFix b / ampFix b‖ ≤ C ∧
      ‖deriv (fun z => deriv ampFix z / ampFix z) b‖ ≤ C)
  /-- Strip decay of `ampFix` matching `(-i b)^{w - 1} b^{1/2}` on `bandUpper (1/16)`
  (`cts:smooth-env` (2), `ctu:smooth-env`). -/
  hampFix_bound : ∃ Cf : ℝ, 0 < Cf ∧ ∀ b ∈ bandUpper (1 / 16),
    ‖ampFix b‖ ≤ Cf * (1 + |b.re|) ^ (-((prob.w - 1 : ℕ) : ℝ) - 1 / 2) * Real.exp (-(2 * π * |b.re|))
  /-- Exact edge representation of `ampFix` on `b = v_x(y) + i/2` (`cts:coupling`, `ctu:qy`). -/
  hampFix_edge_eq : ∀ y ∈ Ioo (0 : ℝ) 1,
    Gout (starRingEnd ℂ (wPt y)) ≠ 0 →
    ampFix ((vOf y : ℂ) + Complex.I / 2) =
      (1 + (starRingEnd ℂ (wPt y)) ^ 2) * (1 - starRingEnd ℂ (wPt y)) ^ (1 / 2 : ℂ) *
        (starRingEnd ℂ (wPt y)) ^ (-3 : ℤ) / Gout (starRingEnd ℂ (wPt y))
  /-- Outer slit-edge coupling identity `G(iy) K_edge^{(w)}(y) = G(e^{-iψ}) e^{iψ} 2y²/(1+y²)`
  (`cts:coupling`, `ctu:jets` (c)). -/
  hgout_coupling : ∀ y ∈ Ioo (0 : ℝ) 1,
    Gout (Complex.I * (y : ℂ)) * Mixtures.KedgeW prob.w y =
      Gout (starRingEnd ℂ (wPt y)) * wPt y * ((2 * y ^ 2 / (1 + y ^ 2) : ℝ) : ℂ)
  /-- Continuity of the slit modulus `W_slit` on `(0, 1)` (consumed by E6 node closure). -/
  hWslit_cont : ContinuousOn Wslit (Ioo (0 : ℝ) 1)
  /-- Global slit modulus lower bound `(1 - y²) W_slit(y) ≥ c_W > 0` on `(0, 1)`
  (`ctu:moduli`, consumed by E6 amplitude decay `combAmpOf_decay`). -/
  hWslit_lower : ∃ cW : ℝ, 0 < cW ∧ ∀ y ∈ Ioo (0 : ℝ) 1, cW ≤ (1 - y ^ 2) * Wslit y
  /-- Real-axis modulus identity `‖ℰ_δ(x)‖ e^{Re ΔΦ_δ(x)} = ‖F_δ(i y(x))‖` for `x ≥ ξ_*`
  (`cts:smooth-env` (2), `ctu:strip`, consumed by E6 potential identification). -/
  hEeExt_modulus : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 4 → ∀ {x : ℝ}, xiStar ≤ x →
    ‖EeExt δ (x : ℂ)‖ * Real.exp (toOuterStripDatum.DeltaPhi δ (x : ℂ)).re =
      ‖fDelta Gout δ (Complex.I * (yOfX x : ℂ))‖
  /-- Lobe modulus identity `‖ℰ_δ(x)‖ e^{Re ΔΦ_δ(x)} = ‖F_δ(ζ_D(x))‖` on the tip lobe `|x| < ξ_*`, where
  `ζ_D(x) = zetaDReal x ∈ (0, 1)` is real (`cts:smooth-env` (2), `ctu:strip`, consumed by E7 `fnorm_posOf`,
  `uProfOf_potential_all`; companion of `hEeExt_modulus`, which covers `x ≥ ξ_*`). -/
  hEeExt_modulus_lobe : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 4 → ∀ {x : ℝ}, |x| < xiStar →
    ‖EeExt δ (x : ℂ)‖ * Real.exp (toOuterStripDatum.DeltaPhi δ (x : ℂ)).re =
      ‖fDelta Gout δ (zetaDReal x : ℂ)‖
  /-- Continuity of `F_δ^{(D)}` on `closure halfDisc \ singPts` for `δ ∈ (0, 1/4)`
  (`cts:smooth-env` (1), consumed by E7 `continuousOn_fnormOf`, `tendsto_Estripped_real_lt`). -/
  hfDelta_cont : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 4 → ContinuousOn (fDelta Gout δ) (closure halfDisc \ singPts)
  /-- Even part of the `δ = 0` limiting amplitude `B_{0,ev}^{(D)}(q; a)` (`cts:regI-vdC`, `ctu:B0`,
  `ctu:Csub`, consumed by `E4`). -/
  B0ev : ℂ → ℂ → ℂ
  /-- Identification of `B0ev` with `evenPart (ampB0OfFields · a)` on a real-`a` polydisc (`ctu:B0`). -/
  hB0ev_eq : ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| < r → ∀ q : ℂ, ‖q‖ < r ^ 2 →
    B0ev q (a : ℂ) = EvenOddSplit.evenPart (fun s => ampB0OfFields prob.w ampFix toOuterTipDatum s (a : ℂ)) q
  /-- Exact secant formula defining `CsubUp` from `B0ev` (`cts:regI-vdC`, `ctu:Csub`, consumed by `E4`). -/
  hCsubUp_eq : ∀ x : ℝ, CsubUp x =
    if aOfX x = 0 then -2 * Real.sqrt (2 * π / (3 * x)) * (deriv (fun q : ℂ => B0ev q 0) 0).re
    else -2 * Real.sqrt (2 * π / (3 * x)) *
      ((B0ev 0 (aOfX x : ℂ) - B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)) / (aOfX x : ℂ)).re
  /-- Exact slit-weight formula `W_slit(y) = (x(y)/ξ_*)^{w - 1/2} (Q(e^{-4π x(y)}) / Q(e^{-4π ξ_*})) /
  ((1 - y²) √(1 + 6 y² + y⁴))` on `y ∈ (0, 1)` (`ctu:moduli`, consumed by `E8` `phiF` regularity). -/
  hWslit_eq : ∀ y ∈ Ioo (0 : ℝ) 1,
    Wslit y = (xOf y / xiStar) ^ ((prob.w : ℝ) - 1 / 2) *
      (prob.nullPoly (Real.exp (-(4 * π * xOf y))) / prob.nullPoly (Real.exp (-(4 * π * xiStar)))) /
      ((1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4))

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

/-- General-weight Hankel amplitude `2 |F_δ^{(D)}(e^{-iψ(x)})| (|b_x|/x)^{w-1} (|b_x|/(x F'(v_x)))^{1/2}`
(`cts:SDV-upper`, `ctu:qy`). -/
noncomputable def hankelAmpOf (D : UpperDatum) (δ x : ℝ) : ℝ :=
  2 * ‖fDelta D.Gout δ (starRingEnd ℂ (wPt (yOfX x)))‖ *
    (‖bx x‖ / x) ^ (D.prob.w - 1) *
    (‖bx x‖ / (x * Upper.Saddle.edgeF' (vOf (yOfX x)))) ^ (1 / 2 : ℝ)

/-- General-weight vacuum normalisation `F K_c^{(w,Q)} C_*` (`cts:upper-vac`, `ctu:upper-transfer`). -/
noncomputable def FcOf (D : UpperDatum) (c : ℝ) : ℝ :=
  (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * (Real.sqrt c * lam c / (Real.sqrt 3 * π)) *
    (2 * xiStar) ^ (D.prob.w - 1) * Real.sqrt xiStar *
    D.prob.nullPoly (Real.exp (-(4 * π * xiStar))) * (4 * π * Real.sqrt kappaComb)

/-- Constant prefactor `FcConstOf D` such that `FcOf D c = FcConstOf D * c ^ (5 / 6)`. -/
noncomputable def FcConstOf (D : UpperDatum) : ℝ :=
  (2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * kTip ^ (1 / 3 : ℝ) / (Real.sqrt 3 * π) *
    (2 * xiStar) ^ (D.prob.w - 1) * Real.sqrt xiStar *
    D.prob.nullPoly (Real.exp (-(4 * π * xiStar))) * (4 * π * Real.sqrt kappaComb)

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

/-- Positivity of `combAmpOf D.toOuterStripDatum δ x` for `0 < δ < 1` and `x > ξ_*`. -/
theorem combAmpOf_pos (D : UpperDatum) {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : xiStar < x) :
    0 < combAmpOf D.toOuterStripDatum δ x := by
  have hy := OuterStrip.yOfX_mem hx
  have hW : 0 < D.Wslit (yOfX x) := D.hWslit_pos _ hy
  have hT : (TXi x) ^ (-(3 / 2) : ℝ) = 1 / yOfX x ^ 3 := by
    rw [TXi_eq hx, ← Real.rpow_natCast (yOfX x) 2, ← Real.rpow_mul hy.1.le]; norm_num
  have hGn : ‖D.Gout (Complex.I * (yOfX x : ℂ))‖ = D.Wslit (yOfX x) := by
    rw [D.gout_polar _ hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW, Complex.norm_exp]; simp
  have hfs : ‖fStar D.Gout (Complex.I * (yOfX x : ℂ))‖ = (1 - yOfX x ^ 2) / D.Wslit (yOfX x) := by
    unfold fStar; rw [norm_div, hGn]; congr 1
    rw [show (1 : ℂ) + (Complex.I * (yOfX x : ℂ)) ^ 2 = ((1 - yOfX x ^ 2 : ℝ) : ℂ) by
        push_cast; rw [mul_pow, Complex.I_sq]; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith [hy.1, hy.2])]
  have hm : 0 < ‖mEps δ (Complex.I * (yOfX x : ℂ))‖ := by
    have := one_le_norm_mEps_slit hy.1 hy.2 hδ0 hδ1; linarith
  have h1y : 0 < 1 - yOfX x ^ 2 := by nlinarith [hy.1, hy.2]
  have hy0 : 0 < yOfX x := hy.1
  unfold combAmpOf fDelta
  rw [norm_mul, hfs, hT]
  positivity

/-- Continuity of `xOf` on `(0, 1)`. -/
lemma continuousOn_xOf_Ioo : ContinuousOn xOf (Ioo (0 : ℝ) 1) := by
  have hu : ContinuousOn uSlit (Ioo (0 : ℝ) 1) := by
    unfold uSlit
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
    have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    positivity
  unfold xOf
  exact (Real.continuous_arsinh.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn hu)).div_const _

/-- Continuity of the Virasoro slit modulus `Wslit` on `(0, 1)`. -/
lemma virasoro_Wslit_cont : ContinuousOn Wslit (Ioo (0 : ℝ) 1) := by
  have hx := continuousOn_xOf_Ioo
  unfold Wslit
  refine ContinuousOn.div ?_ ?_ fun y hy => ?_
  · refine (Real.continuous_sqrt.comp_continuousOn (hx.div_const _)).mul ?_
    exact ((continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul hx).neg))).div_const _).pow 2
  · exact (continuousOn_const.sub (continuousOn_pow 2)).mul
      (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
  · have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have h2 : 0 < √(1 + 6 * y ^ 2 + y ^ 4) := Real.sqrt_pos.mpr (by positivity)
    positivity

/-- Global lower bound `(1 - y²) Wslit y ≥ 1 / 3` on `y ∈ (0, 1)`. -/
lemma virasoro_Wslit_lower : ∃ cW : ℝ, 0 < cW ∧ ∀ y ∈ Ioo (0 : ℝ) 1, cW ≤ (1 - y ^ 2) * Wslit y := by
  refine ⟨1 / 3, by norm_num, fun y hy => ?_⟩
  have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hR0 : 0 < √(1 + 6 * y ^ 2 + y ^ 4) := Real.sqrt_pos.mpr (by positivity)
  have hR3 : √(1 + 6 * y ^ 2 + y ^ 4) ≤ 3 := by
    rw [show (3 : ℝ) = √9 by norm_num]
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    exact Real.sqrt_le_sqrt (by nlinarith [hy2, sq_nonneg y, sq_nonneg (y ^ 2)])
  have hxge : xiStar ≤ xOf y := by
    rw [← tanh_slitTau hy, xOf_tanh]; exact xiStar_le_xT (slitTau y)
  have hξ := xiStar_pos
  have hpi := Real.pi_pos
  have h1 : 1 ≤ √(xOf y / xiStar) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hξ).mpr hxge)
  have hd : 0 < 1 - Real.exp (-(4 * π * xiStar)) := by
    have : Real.exp (-(4 * π * xiStar)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have h2 : 1 ≤ ((1 - Real.exp (-(4 * π * xOf y))) / (1 - Real.exp (-(4 * π * xiStar)))) ^ 2 := by
    refine one_le_pow₀ ?_
    rw [one_le_div hd]
    have : Real.exp (-(4 * π * xOf y)) ≤ Real.exp (-(4 * π * xiStar)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hnum : 1 ≤ √(xOf y / xiStar) * ((1 - Real.exp (-(4 * π * xOf y))) / (1 - Real.exp (-(4 * π * xiStar)))) ^ 2 :=
    by nlinarith
  unfold Wslit
  rw [mul_div_assoc', mul_div_mul_left _ _ h1y.ne', div_le_div_iff₀ (by norm_num) hR0]
  linarith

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

/-- Zero-freeness and uniform log-derivative bounds for Virasoro `ampFix` on `|Im b - 1/2| ≤ 1/20`. -/
lemma virasoro_ampFix_logDeriv :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 20 → FiveTerm.ampFix b ≠ 0) ∧
      (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 20 →
        ‖deriv FiveTerm.ampFix b / FiveTerm.ampFix b‖ ≤ C ∧
        ‖deriv (fun z => deriv FiveTerm.ampFix z / FiveTerm.ampFix z) b‖ ≤ C) := by
  obtain ⟨C_A, hCA, hA⟩ := norm_logDeriv_one_add_zetaD_sq_sq_le
  obtain ⟨C_B, hCB, hB⟩ := norm_logDeriv_R4cStrip_le
  obtain ⟨C_lg, hClg, hlg⟩ := norm_deriv_logGhatRefl_le
  have hopen16 : IsOpen (bandUpper (1 / 16)) :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hopen8 : IsOpen (bandUpper (1 / 8)) :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hopen4 : IsOpen (bandUpper (1 / 4)) :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hsub16_strip : ∀ z ∈ bandUpper (1 / 16), z ∈ imStrip := fun z hz => by
    have := abs_lt.mp (show |z.im - 1 / 2| < 1 / 16 from hz)
    exact ⟨by linarith, by linarith⟩
  have hsub16_8 : ∀ z ∈ bandUpper (1 / 16), z ∈ bandUpper (1 / 8) := fun z hz =>
    lt_trans (show |z.im - 1 / 2| < 1 / 16 from hz) (by norm_num)
  have hsub16_4 : ∀ z ∈ bandUpper (1 / 16), z ∈ bandUpper (1 / 4) := fun z hz =>
    lt_trans (show |z.im - 1 / 2| < 1 / 16 from hz) (by norm_num)
  have hne16 : ∀ z ∈ bandUpper (1 / 16), FiveTerm.ampFix z ≠ 0 := fun z hz => by
    unfold FiveTerm.ampFix
    exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 (one_add_zetaD_sq_ne_zero_imStrip (hsub16_strip z hz)))
      (mul_ne_zero (R4cStrip_ne_zero (hsub16_4 z hz)) (Complex.exp_ne_zero _))) (Complex.exp_ne_zero _)
  have hld_eq : ∀ z ∈ bandUpper (1 / 16),
      deriv FiveTerm.ampFix z / FiveTerm.ampFix z =
        logDeriv (fun w => (1 + zetaD w ^ 2) ^ 2) z - logDeriv R4cStrip z -
          deriv logGhatRefl z - (3 / 2 : ℂ) * phiYDeriv xiStar z := by
    intro z hz
    have hzd : DifferentiableAt ℂ zetaD z :=
      differentiableOn_zetaD_imStrip.differentiableAt (isOpen_imStrip.mem_nhds (hsub16_strip z hz))
    have hf1 : DifferentiableAt ℂ (fun w => (1 + zetaD w ^ 2) ^ 2) z :=
      ((differentiableAt_const _).add (hzd.pow 2)).pow 2
    have hf1_ne : (1 + zetaD z ^ 2) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (one_add_zetaD_sq_ne_zero_imStrip (hsub16_strip z hz))
    have hf2 : DifferentiableAt ℂ R4cStrip z :=
      differentiableOn_R4cStrip.differentiableAt (hopen4.mem_nhds (hsub16_4 z hz))
    have hf2_ne : R4cStrip z ≠ 0 := R4cStrip_ne_zero (hsub16_4 z hz)
    have hlg_d : DifferentiableAt ℂ logGhatRefl z :=
      differentiableOn_logGhatRefl.differentiableAt (hopen8.mem_nhds (hsub16_8 z hz))
    have hf3 : DifferentiableAt ℂ (fun w => Complex.exp (-logGhatRefl w)) z := hlg_d.neg.cexp
    have hf4 : DifferentiableAt ℂ (fun w => Complex.exp (-((3 / 2 : ℂ) * phiY xiStar w))) z :=
      ((hasDerivAt_phiY (hsub16_strip z hz)).const_mul (3 / 2 : ℂ)).neg.cexp.differentiableAt
    have hprod_eq : FiveTerm.ampFix = fun w =>
        ((1 + zetaD w ^ 2) ^ 2 * (R4cStrip w)⁻¹) *
          (Complex.exp (-logGhatRefl w) * Complex.exp (-((3 / 2 : ℂ) * phiY xiStar w))) := by
      ext w; unfold FiveTerm.ampFix; rw [div_eq_mul_inv, mul_inv, ← Complex.exp_neg]; ring
    have hd3 : HasDerivAt (fun w => Complex.exp (-logGhatRefl w))
        (-(deriv logGhatRefl z) * Complex.exp (-logGhatRefl z)) z := by
      simpa [mul_comm] using hlg_d.hasDerivAt.neg.cexp
    have hd4 : HasDerivAt (fun w => Complex.exp (-((3 / 2 : ℂ) * phiY xiStar w)))
        (-((3 / 2 : ℂ) * phiYDeriv xiStar z) * Complex.exp (-((3 / 2 : ℂ) * phiY xiStar z))) z := by
      simpa [mul_comm] using ((hasDerivAt_phiY (hsub16_strip z hz)).const_mul (3 / 2 : ℂ)).neg.cexp
    have hd_all := (hf1.hasDerivAt.fun_mul (hf2.hasDerivAt.fun_inv hf2_ne)).fun_mul (hd3.fun_mul hd4)
    rw [hprod_eq, hd_all.deriv, logDeriv_apply, logDeriv_apply]
    have he3 : Complex.exp (-logGhatRefl z) ≠ 0 := Complex.exp_ne_zero _
    have he4 : Complex.exp (-((3 / 2 : ℂ) * phiY xiStar z)) ≠ 0 := Complex.exp_ne_zero _
    dsimp only
    generalize (1 + zetaD z ^ 2) ^ 2 = A at hf1_ne ⊢
    generalize R4cStrip z = B at hf2_ne ⊢
    generalize Complex.exp (-logGhatRefl z) = E3 at he3 ⊢
    generalize Complex.exp (-((3 / 2 : ℂ) * phiY xiStar z)) = E4 at he4 ⊢
    field_simp [hf1_ne, hf2_ne, he3, he4]
    ring
  refine ⟨C_A + C_B + C_lg + (3 / 2) * (4 * π + 8 * π ^ 2), by positivity,
    fun b hb => hne16 b (lt_of_le_of_lt hb (by norm_num)), fun b hb => ?_⟩
  have hb16 : b ∈ bandUpper (1 / 16) := lt_of_le_of_lt hb (by norm_num)
  have hb4 : |b.im - 1 / 2| < 1 / 4 := lt_of_le_of_lt hb (by norm_num)
  have hAb := hA b hb16
  have hBb := hB b hb16
  have hlgb := hlg b hb16
  have hphi1 := norm_phiYDeriv_le (y := xiStar) hb4
  have hphi2 := norm_phiYDeriv2_le (y := xiStar) hb4
  have hpi := Real.pi_pos
  constructor
  · rw [hld_eq b hb16]
    have h1 : ‖logDeriv (fun w => (1 + zetaD w ^ 2) ^ 2) b‖ ≤ C_A := by
      linarith [norm_nonneg (deriv (logDeriv (fun w => (1 + zetaD w ^ 2) ^ 2)) b)]
    have h2 : ‖logDeriv R4cStrip b‖ ≤ C_B := by
      linarith [norm_nonneg (deriv (logDeriv R4cStrip) b)]
    have h3 : ‖deriv logGhatRefl b‖ ≤ C_lg := by
      linarith [norm_nonneg (deriv (deriv logGhatRefl) b)]
    have h4 : ‖(3 / 2 : ℂ) * phiYDeriv xiStar b‖ ≤ 3 / 2 * (4 * π) := by
      rw [norm_mul]; simp only [Complex.norm_div, Complex.norm_ofNat]; linarith
    have ht1 := norm_sub_le (logDeriv (fun w => (1 + zetaD w ^ 2) ^ 2) b - logDeriv R4cStrip b -
      deriv logGhatRefl b) ((3 / 2 : ℂ) * phiYDeriv xiStar b)
    have ht2 := norm_sub_le (logDeriv (fun w => (1 + zetaD w ^ 2) ^ 2) b - logDeriv R4cStrip b)
      (deriv logGhatRefl b)
    have ht3 := norm_sub_le (logDeriv (fun w => (1 + zetaD w ^ 2) ^ 2) b) (logDeriv R4cStrip b)
    nlinarith [sq_nonneg π]
  · have hev : (fun z => deriv FiveTerm.ampFix z / FiveTerm.ampFix z) =ᶠ[𝓝 b]
        (fun z => logDeriv (fun w => (1 + zetaD w ^ 2) ^ 2) z - logDeriv R4cStrip z -
          deriv logGhatRefl z - (3 / 2 : ℂ) * phiYDeriv xiStar z) :=
      Filter.eventuallyEq_of_mem (hopen16.mem_nhds hb16) hld_eq
    rw [hev.deriv_eq]
    have hd_f1 : DifferentiableAt ℂ (logDeriv (fun w => (1 + zetaD w ^ 2) ^ 2)) b := by
      have h1 : DifferentiableOn ℂ (fun w => (1 + zetaD w ^ 2) ^ 2) (bandUpper (1 / 16)) := fun w hw =>
        (((differentiableAt_const _).add ((differentiableOn_zetaD_imStrip.differentiableAt
          (isOpen_imStrip.mem_nhds (hsub16_strip w hw))).pow 2)).pow 2).differentiableWithinAt
      have h1' : DifferentiableAt ℂ (deriv (fun w => (1 + zetaD w ^ 2) ^ 2)) b :=
        (h1.deriv hopen16).differentiableAt (hopen16.mem_nhds hb16)
      have h10 : DifferentiableAt ℂ (fun w => (1 + zetaD w ^ 2) ^ 2) b :=
        h1.differentiableAt (hopen16.mem_nhds hb16)
      have heq : logDeriv (fun w => (1 + zetaD w ^ 2) ^ 2) = fun w =>
          deriv (fun u => (1 + zetaD u ^ 2) ^ 2) w / (1 + zetaD w ^ 2) ^ 2 :=
        funext fun w => logDeriv_apply _ w
      rw [heq]
      exact h1'.div h10 (pow_ne_zero 2 (one_add_zetaD_sq_ne_zero_imStrip (hsub16_strip b hb16)))
    have hd_f2 : DifferentiableAt ℂ (logDeriv R4cStrip) b := by
      have h2' : DifferentiableAt ℂ (deriv R4cStrip) b :=
        (differentiableOn_R4cStrip.deriv hopen4).differentiableAt (hopen4.mem_nhds (hsub16_4 b hb16))
      have h20 : DifferentiableAt ℂ R4cStrip b :=
        differentiableOn_R4cStrip.differentiableAt (hopen4.mem_nhds (hsub16_4 b hb16))
      have heq : logDeriv R4cStrip = fun w => deriv R4cStrip w / R4cStrip w :=
        funext fun w => logDeriv_apply _ w
      rw [heq]
      exact h2'.div h20 (R4cStrip_ne_zero (hsub16_4 b hb16))
    have hd_lg : DifferentiableAt ℂ (deriv logGhatRefl) b :=
      (differentiableOn_logGhatRefl.deriv hopen8).differentiableAt (hopen8.mem_nhds (hsub16_8 b hb16))
    have hd_phi : HasDerivAt (fun w => (3 / 2 : ℂ) * phiYDeriv xiStar w)
        ((3 / 2 : ℂ) * phiYDeriv2 xiStar b) b :=
      (hasDerivAt_phiYDeriv (hsub16_strip b hb16)).const_mul (3 / 2 : ℂ)
    have hd_sum := ((hd_f1.hasDerivAt.fun_sub hd_f2.hasDerivAt).fun_sub hd_lg.hasDerivAt).fun_sub hd_phi
    rw [hd_sum.deriv]
    have h1 : ‖deriv (logDeriv (fun w => (1 + zetaD w ^ 2) ^ 2)) b‖ ≤ C_A := by
      linarith [norm_nonneg (logDeriv (fun w => (1 + zetaD w ^ 2) ^ 2) b)]
    have h2 : ‖deriv (logDeriv R4cStrip) b‖ ≤ C_B := by
      linarith [norm_nonneg (logDeriv R4cStrip b)]
    have h3 : ‖deriv (deriv logGhatRefl) b‖ ≤ C_lg := by
      linarith [norm_nonneg (deriv logGhatRefl b)]
    have h4 : ‖(3 / 2 : ℂ) * phiYDeriv2 xiStar b‖ ≤ 3 / 2 * (8 * π ^ 2) := by
      rw [norm_mul]; simp only [Complex.norm_div, Complex.norm_ofNat]; linarith
    have ht1 := norm_sub_le (deriv (logDeriv (fun w => (1 + zetaD w ^ 2) ^ 2)) b -
      deriv (logDeriv R4cStrip) b - deriv (deriv logGhatRefl) b) ((3 / 2 : ℂ) * phiYDeriv2 xiStar b)
    have ht2 := norm_sub_le (deriv (logDeriv (fun w => (1 + zetaD w ^ 2) ^ 2)) b -
      deriv (logDeriv R4cStrip) b) (deriv (deriv logGhatRefl) b)
    have ht3 := norm_sub_le (deriv (logDeriv (fun w => (1 + zetaD w ^ 2) ^ 2)) b)
      (deriv (logDeriv R4cStrip) b)
    nlinarith [Real.pi_pos]

/-- Virasoro `UpperDatum` (`w = 1`, `Q(q) = (1 - q)²`), built bottom-up from `virasoroOuterTipDatum`,
`Wslit_pos'`, `virasoro_Wslit_bdd`, `ecsubReg`, `OuterS3Assembly`, `UpperEdgeIdentity`, and
`UpperIbpAmpBound` (no import cycle). -/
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
  ampFix := FiveTerm.ampFix
  hEeExt_factor := fun {δ} hδ0 hδ1 {b} hb hlt => by
    obtain ⟨_, _, hfac⟩ := EeExt_factor_EsmExt hδ0 hδ1
    change EeExt δ b * Complex.exp (DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b) = _
    rw [hfac b hb hlt, FiveTerm.ampFix_eq δ b]
    have e : DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b =
        DeltaPhi δ b + (-((3 / 2 : ℂ) * phiY xiStar b)) := by ring
    rw [e, Complex.exp_add]
    ring
  hampFix_diff := FiveTerm.differentiableOn_ampFix
  hampFix_logDeriv := virasoro_ampFix_logDeriv
  hampFix_bound := by
    obtain ⟨Cf, hCf, hbd⟩ := FiveTerm.ampFix_bound
    refine ⟨Cf + 1, by positivity, fun b hb => ?_⟩
    have h1 := hbd b hb
    have hexp : (-(((Crossing.virasoroProblem.w - 1 : ℕ) : ℝ)) - 1 / 2) = -(1 : ℝ) / 2 := by
      simp [Crossing.virasoroProblem]; ring
    rw [hexp]
    have hpos : 0 ≤ (1 + |b.re|) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π * |b.re|)) := by positivity
    calc ‖FiveTerm.ampFix b‖
        ≤ Cf * ((1 + |b.re|) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π * |b.re|))) := h1
      _ ≤ (Cf + 1) * ((1 + |b.re|) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π * |b.re|))) := by nlinarith
      _ = (Cf + 1) * (1 + |b.re|) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π * |b.re|)) := by ring
  hampFix_edge_eq := fun _ hy hG => FiveTerm.ampFix_edge_eq hy hG
  hgout_coupling := fun _ hy => by
    change Gout (Complex.I * _) * Mixtures.KedgeW 1 _ = _
    simp only [Mixtures.KedgeW, Nat.sub_self, pow_zero, mul_one]
    exact gout_coupling hy
  hWslit_cont := virasoro_Wslit_cont
  hWslit_lower := virasoro_Wslit_lower
  hEeExt_modulus := fun {_} hδ0 hδ4 {_} hx => EeExt_modulus_identity hδ0 hδ4 hx
  hEeExt_modulus_lobe := fun {_} hδ0 hδ4 {_} hx => UpperE7.EeExt_modulus_identity_lobe hδ0 hδ4 hx
  hfDelta_cont := fun {_} hδ0 hδ4 => (fDelta_hAdm gout_outerDatum_g1Out hδ0 (by linarith)).cont
  B0ev := UpperDesign.B0ev
  hB0ev_eq := by
    obtain ⟨r1, hr1, h1⟩ := B0ev_eq_evenPart
    obtain ⟨r2, hr2, h2⟩ := virasoroOuterTipDatum_psi0_eq
    have hKpos : 0 < psiKtip := by unfold psiKtip; have := betaTip_pos; positivity
    refine ⟨min r1 (psiKtip * r2), lt_min hr1 (mul_pos hKpos hr2), fun a ha q hq => ?_⟩
    have ha1 : |a| < r1 := ha.trans_le (min_le_left _ _)
    have ha2 : |a| < psiKtip * r2 := ha.trans_le (min_le_right _ _)
    have hq1 : ‖q‖ < r1 ^ 2 := hq.trans_le (pow_le_pow_left₀ (le_min hr1.le (mul_pos hKpos hr2).le) (min_le_left _ _) 2)
    rw [h1 a ha1 q hq1]
    have hdiv : (a : ℂ) / (psiKtip : ℂ) ∈ ball (0 : ℂ) r2 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hKpos, div_lt_iff₀ hKpos]
      linarith
    have hpsi : (psiKtip : ℂ) * virasoroOuterTipDatum.psi0 ((a : ℂ) / (psiKtip : ℂ)) = virPsi 0 (a : ℂ) := by
      rw [h2 _ hdiv]
      unfold virPsi psiKtip
      rw [Real.zero_rpow (by norm_num)]
      have hK : ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip : ℝ) ≠ 0 := hKpos.ne'
      congr 2
      push_cast
      ring
    have hfn : (fun s => ampB0 s (a : ℂ)) =
        (fun s => ampB0OfFields Crossing.virasoroProblem.w FiveTerm.ampFix virasoroOuterTipDatum s (a : ℂ)) := by
      ext s
      unfold ampB0 ampB0OfFields smoothAmp0 smoothAmp0OfFields Crossing.virasoroProblem
      simp only [Nat.sub_self, pow_zero, one_mul, mul_one, hpsi]
    rw [hfn]
  hCsubUp_eq := fun _ => rfl
  hWslit_eq := fun y _ => by
    change Wslit y = _
    unfold Wslit
    rw [Crossing.virasoroProblem_w, Crossing.virasoroProblem_nullPoly, Crossing.virasoroProblem_nullPoly,
      Nat.cast_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, div_pow]

/-! ### 5. Virasoro bridge lemmas -/

lemma virasoroUpperDatum_toOuterTipDatum :
    virasoroUpperDatum.toOuterTipDatum = virasoroOuterTipDatum := rfl

lemma virasoroUpperDatum_toOuterStripDatum :
    virasoroUpperDatum.toOuterStripDatum = virasoroOuterStripDatum := rfl

lemma virasoroUpperDatum_CsubUp : virasoroUpperDatum.CsubUp = UpperDesign.CsubUp := rfl

lemma virasoroUpperDatum_B0ev : virasoroUpperDatum.B0ev = UpperDesign.B0ev := rfl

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

lemma virasoroUpperDatum_ampFix : virasoroUpperDatum.ampFix = FiveTerm.ampFix := rfl

lemma hankelAmpOf_virasoro (δ x : ℝ) : hankelAmpOf virasoroUpperDatum δ x = hankelAmp δ x := by
  unfold hankelAmpOf hankelAmp
  simp [virasoroUpperDatum, virasoroOuterTipDatum, virasoroOuterStripDatum]

lemma FcOf_virasoro (c : ℝ) : FcOf virasoroUpperDatum c = FcVir c := by
  unfold FcOf FcVir
  simp [virasoroUpperDatum, Crossing.virasoroProblem_nullPoly]

lemma srcOf_virasoro : srcOf virasoroUpperDatum = srcVir := rfl

lemma VkerOf_virasoro : VkerOf virasoroUpperDatum = Vker := by
  funext c t
  exact (Mixtures.ofProblem_cardyV Crossing.virasoroProblem (c / 12) t).symm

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
