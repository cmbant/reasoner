module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperMainInputs
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Ext
public import FormalResearch.ModularBootstrap.FiveTerm.LowerKedgeHalfCubic
public import FormalResearch.ModularBootstrap.Upper.Ramped.LangerTauInv
public import FormalResearch.ModularBootstrap.Upper.Ramped.LangerKernel
public import FormalResearch.ModularBootstrap.Upper.Design.PerturbP
public import FormalResearch.Special.AirySiteCurve

/-!
# FIVE-U package U-S, definitions: the concrete construction of the sharp upper test (`cts:upper-design`)

Source: `CFT/modular_bootstrap/paper/constant_term_slit_strip.tex`, lines 682-850
(`cts:cutoffs`, `cts:Mc-scales`, `cts:design`).  Definitions only: every name below is a `noncomputable def`
whose docstring says which TeX display it is and what it leaves to the estimate packages (`FIVEU_DESIGN.md`
section 4.7 collects the choices and deviations).  Nothing here is proved except `langerTau_eq_tauPhase`
(the bridge `tauPhase = langerTau` on `x ≥ ξ_*`).

The charge is written `c` for `c'`; `P : UpperParams` carries the absolute constants `ν_0, K_δ, C_buf, C_I, n_0`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Upper.Membership

/-! ### 0. The bridge `tauPhase = langerTau` -/

/-- **Bridge (design 4.2):** on `x ≥ ξ_*` the phase coordinate `tauPhase = (N/k_tip)^{2/3}` of
`UpperPhaseChart` is the analytic Langer coordinate `langerTau` (`Upper/Ramped/LangerTau`).  The design uses
`langerTau` (the paper's `τ`, analytic across `ξ_*`); `UpperMainInputs.c11_first_site` is stated with `tauPhase`. -/
theorem langerTau_eq_tauPhase {x : ℝ} (hx : xiStar ≤ x) : langerTau x = tauPhase x :=
  langerTau_eq_of_ge hx

/-! ### 1. Parameters and cutoffs (`cts:cutoffs`) -/

/-- The cutoff constants `ν_0, K_δ` of `cts:cutoffs` (positivity fields only; the size conditions of the TeX --
`ν_0` small, `K_δ ≥ (3/√2) max(π, 4/r_min)` and the lower bounds "as specified below" -- are hypotheses of the
estimates that need them, quantified inside `E1`-`E8`). -/
structure CutoffParams where
  ν0 : ℝ
  Kδ : ℝ
  ν0_pos : 0 < ν0
  ν0_lt_one : ν0 < 1
  Kδ_pos : 0 < Kδ

/-- All five absolute constants of the design: `ν_0, K_δ` and the buffers `C_buf, C_I ≥ 1`, `n_0 ≥ 2`. -/
structure UpperParams extends CutoffParams where
  Cbuf : ℝ
  CI : ℝ
  n0 : ℕ
  one_le_Cbuf : 1 ≤ Cbuf
  one_le_CI : 1 ≤ CI
  two_le_n0 : 2 ≤ n0

/-- `δ = K_δ c'^{-1} log c'` (`cts:cutoffs`).  Same expression as in `UpperMainInputs`. -/
noncomputable def delta (P : CutoffParams) (c : ℝ) : ℝ := P.Kδ * c ^ (-1 : ℝ) * Real.log c

/-- `N_split = ⌊ν_0 c'⌋` (`cts:cutoffs`). -/
noncomputable def Nsplit (P : CutoffParams) (c : ℝ) : ℕ := ⌊P.ν0 * c⌋₊

/-- `j_hole = ⌊c'/log c'⌋` (`cts:cutoffs`). -/
noncomputable def jhole (c : ℝ) : ℕ := ⌊c * (Real.log c)⁻¹⌋₊

/-- `|a_1|/β`-type absolute constants used below: `κ_comb = (3π/2)^{2/3}` is `kappaComb`, `λ = (k_tip c')^{-2/3}` is
`lambdaComb`.  (Abbreviation.) -/
noncomputable abbrev lam (c : ℝ) : ℝ := lambdaComb c

/-! ### 2. The exact CFU coordinate and the shifted scales (`cts:Mc-scales`) -/

/-- `M_c(x) = c' N(x) + δφ_δ(x)/(2π)` (`x ≥ ξ_*`; `cumulN = N`, `dphi δ = δφ_δ`). -/
noncomputable def Mc (P : CutoffParams) (c x : ℝ) : ℝ := c * cumulN x + dphi (delta P c) x / (2 * π)

/-- `c_1(δ) = F_δ'(0)` (`= -G_outer'(0) - δ/2`, positive for Virasoro). -/
noncomputable def c1Delta (δ : ℝ) : ℝ := (slope0 (fDelta Gout δ)).re

/-- The inverse of `τ = langerTau` on the tip side `0 < x ≤ ξ_*` (where `τ ≤ 0`), by `sInf` of the monotone range
(`langerTau` is strictly increasing on `(0, ∞)`; the inverse property is left to the packages that use it). -/
noncomputable def xOfTauNeg (τ : ℝ) : ℝ := sInf {x : ℝ | 0 < x ∧ x ≤ xiStar ∧ τ ≤ langerTau x}

/-- The odd part (in `ζ`) of the analytic logarithm of `F_δ` at the real point `ζ = u ∈ (0,1)`.  Here
`F_δ = (1+ζ²) m_δ / G_outer`, `(1+ζ²)` is even, `m_δ` is explicit, and the odd part of `log G_outer` at a real `u` is
`u · Tout(-u²)` where `θ_out(y) = y Tout(y²)` (`virThetaOutC`; from `log G_outer(iy) = log W_slit + i θ_out`). -/
noncomputable def oddLogF (δ u : ℝ) : ℝ :=
  ((Complex.log (mEps δ (u : ℂ)) - Complex.log (mEps δ ((-u : ℝ) : ℂ))) / 2).re - u * (psiBase.Tout (((-u ^ 2 : ℝ)) : ℂ)).re

/-- **The signed tip chart `Ψ_δ(τ)`** (`cts:cutoffs`; design 4.6).
* `τ > 0`: `Ψ_δ(τ) = δφ_δ(x(τ))/(3π k_tip τ^{1/2})`, `x(τ) = langerTauInv τ` (the TeX display);
* `τ < 0`: `Ψ_δ(τ) = oddLogF δ (ζ_D(x(τ)))/(3π k_tip (-τ)^{1/2})`: the odd part of `log F_δ(ζ_D(x))` divided by
  `3π k_tip (-τ)^{1/2}` (TeX, the paragraph defining `F_even^exact`);
* `τ = 0`: `Ψ_δ(0) = 3 c_1(δ)/(8√2)` (TeX value).

**What the E-packages must add** (`FIVEU_DESIGN.md` 4.7): that these three pieces glue to one real-analytic function
across `τ = 0` with the bounds `|Ψ_δ^{(j)}| ≤ C (1+τ)^{-1/2-j}` and the complex extension to `|τ| ≤ τ_0`
(`E0`, `UpperEstimates.lean`).  The negative side is not itself an analytic continuation in Lean: it uses `psiBase.Tout`
through `virThetaOutC`, whose real values are the odd phase. -/
noncomputable def psiDelta (δ τ : ℝ) : ℝ :=
  if 0 < τ then dphi δ (langerTauInv τ) / (3 * π * kTip * Real.sqrt τ)
  else if τ < 0 then
    oddLogF δ (zetaD (xOfTauNeg τ : ℂ)).re / (3 * π * kTip * Real.sqrt (-τ))
  else 3 * c1Delta δ / (8 * Real.sqrt 2)

/-- `τ̂(x) = τ(x) + c'^{-1} Ψ_δ(τ(x))`, `τ = langerTau`. -/
noncomputable def tauHat (P : CutoffParams) (c x : ℝ) : ℝ :=
  langerTau x + c⁻¹ * psiDelta (delta P c) (langerTau x)

/-- `σ̂(x) = τ̂(x)/λ`. -/
noncomputable def sigmaHat (P : CutoffParams) (c x : ℝ) : ℝ := tauHat P c x / lam c

/-- `τ̂^{-1}(s)` on `x ≥ ξ_*`, by `sInf` of the sublevel `{x ≥ ξ_* : s ≤ τ̂(x)}` (the first crossing; equals the
unique root where `τ̂` is increasing, which is part of `E1`). -/
noncomputable def tauHatInv (P : CutoffParams) (c s : ℝ) : ℝ :=
  sInf {x : ℝ | xiStar ≤ x ∧ s ≤ tauHat P c x}

/-- Shifted reference quantiles `χ^sh_a` (`a ≥ 1`): `sInf {x ≥ ξ_* : a - 1/4 ≤ M_c(x)}`, the first crossing, which is the
solution of `M_c(χ^sh_a) = a - 1/4` when `M_c` is continuous and `M_c(ξ_*) = 0 < a - 1/4` (`E1`). -/
noncomputable def chiSh (P : CutoffParams) (c a : ℝ) : ℝ :=
  sInf {x : ℝ | xiStar ≤ x ∧ a - 1 / 4 ≤ Mc P c x}

/-- The fixed `C^∞` cutoff `θ`: `1` on `(-∞,1]`, `0` on `[2,∞)` (`Real.smoothTransition`). -/
noncomputable def thetaCut (t : ℝ) : ℝ := 1 - Real.smoothTransition (t - 1)

/-- The tapered site curve `χ̃_a` (`a ≥ 1`): for `a ≤ 2 N_split`,
`τ̂(χ̃_a) = θ(a/N) λ s_Ai(a) + (1 - θ(a/N)) τ̂(χ^sh_a)` with the explicit `C^3` Airy site curve `s_Ai = airySite`
(U-Ai: `airySite k = |a_k|/κ_comb`, `|airySite - Φ| ≤ C t^{-4/3}`), and `χ̃_a = χ^sh_a` beyond.
Deviation from the TeX: `s_Ai` replaces `|a(t)|/κ_comb` with `a(t) = θ_Ai^{-1}(..)` (design 4.3.1). -/
noncomputable def chiTilde (P : CutoffParams) (c a : ℝ) : ℝ :=
  if a ≤ 2 * (Nsplit P c : ℝ) then
    tauHatInv P c
      (thetaCut (a / (Nsplit P c : ℝ)) * (lam c * airySite a) +
        (1 - thetaCut (a / (Nsplit P c : ℝ))) * tauHat P c (chiSh P c a))
  else chiSh P c a

/-- First site `χ'_1(d)`: `τ̂(χ'_1) = λ (|a_1| + d)/κ_comb`. -/
noncomputable def chi1 (P : CutoffParams) (c d : ℝ) : ℝ :=
  tauHatInv P c (lam c * (|airyZero 1| + d) / kappaComb)

/-- The split point `x_split = χ̃_{N_split}`. -/
noncomputable def xsplit (P : CutoffParams) (c : ℝ) : ℝ := chiTilde P c (Nsplit P c : ℝ)

/-! ### 3. The tip data of the heights: `R_δ`, `ε_tip`, `η_II` -/

/-- `R_δ(x) = q(y(x)) |m_δ(e^{-iψ})/m_δ(iy)|` (`cts:Rdelta`), the existing `detuneR`. -/
noncomputable def Rdel (δ x : ℝ) : ℝ := detuneR δ (yOfX x)

/-- `ε_tip(x) = |a_1|/(β c'^{2/3}) · (π/(2√2)) (y(x)^{-2} - y(x)^2)` (`x > ξ_*`; `y = yOfX`, `β = betaTip`). -/
noncomputable def epsTip (c x : ℝ) : ℝ :=
  |airyZero 1| / (betaTip * c ^ (2 / 3 : ℝ)) * (π / (2 * Real.sqrt 2)) * ((yOfX x) ^ (-2 : ℤ) - (yOfX x) ^ 2)

/-- `cosh(2π η_II(x)) - 1 = R_δ(x)/(1 + ε_tip(x)) + C_buf R_δ(x) c'^{-1} log c'` (`x > ξ_*`). -/
noncomputable def coshm1II (P : UpperParams) (c x : ℝ) : ℝ :=
  Rdel (delta P.toCutoffParams c) x / (1 + epsTip c x) +
    P.Cbuf * Rdel (delta P.toCutoffParams c) x * c ^ (-1 : ℝ) * Real.log c

/-- The height from a value `r = cosh(2πη) - 1`: `η = arcosh(1 + max r 0)/(2π)`.  The clip at `0` makes the
definition total; `E1` proves it is inactive on `k ≥ 2` (the arguments are positive). -/
noncomputable def etaOfCoshm1 (r : ℝ) : ℝ := Real.arcosh (1 + max r 0) / (2 * π)

/-! ### 4. The exact CFU chart objects: `a(x)`, `σ_δ(a)`, `τ_reg`, `B_0`, `C_sub^up`, `q_sub` -/

/-- The CFU parameter `a(x)` of `cts:cauchy-dual` Step 4: the real solution of `x'(a) = x` of smallest modulus, with
`x'(a) = virXPrime a` the saddle frequency of the Virasoro edge chart (`LowerKedgeCfu`).  `virXPrime` is only determined as a
germ at `0` (it is built from `Classical.choose`), so the preimage must be the one *nearest to `0`*: `Function.invFun` would
return an arbitrary preimage, possibly one in the undetermined region far from `0`, and `E0` would then be unprovable.
(If `±m` are both preimages of minimal modulus the infimum picks `-m`; on the chart the preimage is unique.)
`E0` records `virXPrime (aOfX x) = x`, `|aOfX x| ≤ a_*`, and `aOfX x < 0` for `x > ξ_*` on `|x - ξ_*| ≤ r_0`. -/
noncomputable def aOfX (x : ℝ) : ℝ :=
  sInf {a : ℝ | (virXPrime (a : ℂ)).re = x ∧ ∀ b : ℝ, (virXPrime (b : ℂ)).re = x → |a| ≤ |b|}

/-- `σ_δ(a) = i V^{-1}(-iη_δ; a)`: the positive `σ` with `V(-iσ; a) = -iη_δ` (smallest such), `V = virV`, `η_δ = etaDelta`
(the exact CFU preimage of the branch point `v = -iη_δ`). -/
noncomputable def sigmaDelta (δ a : ℝ) : ℝ :=
  sInf {σ : ℝ | 0 < σ ∧ virV (-((σ : ℂ) * Complex.I)) (a : ℂ) = -((etaDelta δ : ℝ) : ℂ) * Complex.I}

/-- `τ_reg(a) = c'^{1/3} σ_δ(a)`. -/
noncomputable def tauReg (P : CutoffParams) (c a : ℝ) : ℝ := c ^ (1 / 3 : ℝ) * sigmaDelta (delta P c) a

/-- The desingularised limiting edge amplitude `B_0(s; a)` away from `s = 0` (TeX, line 807): with `v = V(s;a)`, `y = y(v)`,
`B_0 = 4(1-y²)/(1+y²)² · (s F(v) F'(v)/y²)^{1/2} · V_s(s;a) · exp(i(θ_out(y(v)) - ψ_0(a) s))/W_slit(y)`,
where `1/G_outer(-iy) = e^{iθ_out}/|G_outer(iy)|` and `|G_outer(iy)| = W_slit(y)` (`OuterS1`) have been used, `F = virEdgeFC`,
`y = yVirC`, `θ_out = virThetaOutC`, `ψ_0(a) = virPsi 0 a`, and `W_slit` is extended to the complex `v` through
`x = F(v)`.  The square root `(sFF'/y²)^{1/2}` is the principal one (its radicand is a positive real number for real small `s`
and tends to a positive number at `s = 0`).  At `s = 0` the expression is `0/0` (`y = F' = 0`), which Lean evaluates to `0`:
use `B0`, which fills in the removable singularity.  Deviation: written without `G_outer(-iy)` (the Lean `Gout` is only
defined on `closure halfDisc`). -/
noncomputable def B0raw (s a : ℂ) : ℂ :=
  let v := virV s a
  let y := yVirC v
  let F := virEdgeFC v
  let W : ℂ := (F / (xiStar : ℂ)) ^ (1 / 2 : ℂ) *
    ((1 - Complex.exp (-(4 * π : ℂ) * F)) / (1 - Complex.exp (-(4 * π : ℂ) * (xiStar : ℂ)))) ^ 2 /
      ((1 - y ^ 2) * (1 + 6 * y ^ 2 + y ^ 4) ^ (1 / 2 : ℂ))
  4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 * (s * F * virEdgeFC' v / y ^ 2) ^ (1 / 2 : ℂ) *
    deriv (fun σ => virV σ a) s *
    Complex.exp (Complex.I * (virThetaOutC v - s * virPsi 0 a)) / W

/-- The limiting edge amplitude `B_0(s; a)`: `B0raw` for `s ≠ 0`, and at `s = 0` the limit of `B0raw` (the removable
singularity; checked numerically: `B_0(0;0) = 8·6^{1/6}π^{-5/6}√ξ_*` and `C^up_sub(ξ_*) = 11.636930391915…`, see `FIVEU_DESIGN.md` 4.7). -/
noncomputable def B0 (s a : ℂ) : ℂ :=
  if s = 0 then limUnder (𝓝[≠] (0 : ℂ)) (fun s' => B0raw s' a) else B0raw s a

/-- The even part `B_{0,ev}(q; a) = (B_0(√q; a) + B_0(-√q; a))/2` (`B_0 = B_{0,ev}(s²) + i s B_{0,odd}(s²)`). -/
noncomputable def B0ev (q a : ℂ) : ℂ :=
  (B0 (q ^ (1 / 2 : ℂ)) a + B0 (-(q ^ (1 / 2 : ℂ))) a) / 2

/-- The secant divided-difference coefficient `C^up_sub(x) = -2 √(2π/(3x)) (B_{0,ev}(0;a) - B_{0,ev}(-a;a))/a`,
`a = a(x)`, extended across `a = 0` by `∂_q B_{0,ev}(0;0)` (TeX, line 815). -/
noncomputable def CsubUp (x : ℝ) : ℝ :=
  if aOfX x = 0 then
    -2 * Real.sqrt (2 * π / (3 * x)) * (deriv (fun q : ℂ => B0ev q 0) 0).re
  else
    -2 * Real.sqrt (2 * π / (3 * x)) *
      ((B0ev 0 (aOfX x : ℂ) - B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)) / (aOfX x : ℂ)).re

/-- `T_{ξ_*}(x) = tanh(π(x-ξ_*)/2) tanh(π(x+ξ_*)/2)` (real). -/
noncomputable def TXi (x : ℝ) : ℝ := (blaschkeT (xiStar : ℂ) (x : ℂ)).re

/-- `q_sub(x) = C^up_sub(x) c'^{-1/3} (2^{2/3} κ_comb σ̂(x))^{1/2} e^{-2^{2/3} τ_reg(a(x)) κ_comb σ̂(x)} /
(2 |F_δ(iy(x))| T_{ξ_*}(x)^{-3/2})` (TeX, line 823). -/
noncomputable def qSub (P : CutoffParams) (c x : ℝ) : ℝ :=
  CsubUp x * c ^ (-(1 / 3) : ℝ) * (2 ^ (2 / 3 : ℝ) * kappaComb * sigmaHat P c x) ^ (1 / 2 : ℝ) *
      Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) * kappaComb * sigmaHat P c x)) /
    (2 * ‖fDelta Gout (delta P c) (Complex.I * (yOfX x : ℂ))‖ * (TXi x) ^ (-(3 / 2) : ℝ))

/-- `Υ_k = (1 - |a_1|/|a_k|) exp((|a_1| λ/κ_comb) ∂_y 𝒦(χ'_k, ξ_*))` (`2 ≤ k ≤ N_split`; `𝒦 = langerK`,
the kernel of Proposition 1.2(2): `𝒦(x,y) = log Q(x,y) + log tanh(π(x+y)/2)`). -/
noncomputable def Upsilon (c x : ℝ) (k : ℕ) : ℝ :=
  (1 - |airyZero 1| / |airyZero k|) *
    Real.exp (|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar)

/-- The K3 continuum potential `Φ_0(b) = ∫_{ξ_*}^∞ ρ_U(y) φ_y(b) dy` (`cmb:K3`; `rhoU = ρ_U`, `phiY y = φ_y = log(-T_y)`,
the holomorphic branch on `0 < Im b < 1` with `φ_y(i/2) = 0`, as used by `DeltaPhi`).  Same convention as `DeltaPhi`
(`ΔΦ_δ(b) = π^{-1} ∫ δφ_δ'(y) φ_y(b) dy`). -/
noncomputable def Phi0 (b : ℂ) : ℂ := ∫ y in Ioi xiStar, (rhoU y : ℂ) * phiY y b

/-! ### 5. Heights (`cts:design`), sites and the comb -/

/-- `cosh(2π η_k) - 1` for `k ≥ 2` (all three cases of `cts:design`, TeX lines 841-847, with `χ'_k = χ̃_k`,
`τ_{reg,k} = τ_reg(a(χ'_k))`):
* `2 ≤ k ≤ n_0`: `cosh(2π C_I c'^{-1/6} δ^{1/2}) - 1`;
* `n_0 < k ≤ N_split`: `Υ_k [R(1 - e^{-2^{2/3}τ_{reg,k}|a_k|}) - q_sub + C_I R (1-e^{..}) (k^{-2} + c'^{-1/3}k^{-2/3} + λ k^{-1/3} + c'^{-1} log c')
  + C_I (c'^{-2/3}τ_{reg,k}k^{-2/3} + c'^{-4/3}k^{1/3} + c'^{-5/3}k^{2/3} + c'^{-2}k)]`;
* `k > N_split`: `cosh(2π η_II(χ^sh_k)) - 1`. -/
noncomputable def coshm1 (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ :=
  if k ≤ P.n0 then
    Real.cosh (2 * π * (P.CI * c ^ (-(1 / 6) : ℝ) * (delta P.toCutoffParams c) ^ (1 / 2 : ℝ))) - 1
  else if k ≤ Nsplit P.toCutoffParams c then
    Upsilon c (chiTilde P.toCutoffParams c (k : ℝ)) k *
      (Rdel (delta P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
            (aOfX (chiTilde P.toCutoffParams c (k : ℝ))) * |airyZero k|))) -
        qSub P.toCutoffParams c (chiTilde P.toCutoffParams c (k : ℝ)) +
        P.CI * Rdel (delta P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
            (aOfX (chiTilde P.toCutoffParams c (k : ℝ))) * |airyZero k|))) *
          ((k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
            lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c) +
        P.CI * (c ^ (-(2 / 3) : ℝ) *
            tauReg P.toCutoffParams c (aOfX (chiTilde P.toCutoffParams c (k : ℝ))) *
            (k : ℝ) ^ (-(2 / 3) : ℝ) +
          c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) + c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) +
          c ^ (-2 : ℝ) * (k : ℝ)))
  else coshm1II P c (chiSh P.toCutoffParams c (k : ℝ))

/-- The pair heights `η_k` (`cosh(2π η_k) - 1 = coshm1 k`, clipped at `0`). -/
noncomputable def eta (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ := etaOfCoshm1 (coshm1 P c k)

/-- `ε'_k = η_k (χ^sh_k)' = η_k / M_c'(χ^sh_k)`. -/
noncomputable def epsPrime (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ :=
  eta P c k / deriv (Mc P.toCutoffParams c) (chiSh P.toCutoffParams c (k : ℝ))

/-- The comb `B_D(b; d) = T_{χ'_1(d)}(b) ∏_{k ≥ 2} T_{χ'_k + iε'_k}(b) T_{χ'_k - iε'_k}(b)` (`cts:upper-design`, line 833),
with `χ'_k = χ̃_k` (`k ≥ 2`).  The product is the `tprod` over `k = j + 2`; its convergence (K1(a)) is `E1`. -/
noncomputable def BD (P : UpperParams) (c d : ℝ) (b : ℂ) : ℂ :=
  blaschkeT (chi1 P.toCutoffParams c d : ℂ) b *
    ∏' j : ℕ, Upper.Design.pairT (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
      (epsPrime P c (j + 2)) b

/-- The test envelope `h_0 = ℰ_δ B_D`, with `ℰ_δ = EeExt δ` the even extension of the stripped envelope
(`outerS3`). -/
noncomputable def h0Vir (P : UpperParams) (c d : ℝ) (b : ℂ) : ℂ :=
  EeExt (delta P.toCutoffParams c) b * BD P c d b

/-- `F K_c^{(1)} C_*` of Lemma C14 (line 1202):
`(2√2/(πλ))^{3/2} · c'^{1/2} λ/(√3 π) · √ξ_* (1-e^{-4πξ_*})² · 4π √κ_comb`.
**Normalisation (settled, `FIVEU_DESIGN.md` 4.7):** this is the right constant for `c14_vacuum` with `h_0 = ℰ_δ B_D`: from
`V(c'x²/3) ≈ (1-e^{-4πx})² e^{c'L}/√(2π c'L)` (`cardyV_asymptotic_real`, Virasoro), `dt = (2/3)c'x dx`, and `E7`
(`h_0 e^{c'L} = (2√2/(πλ))^{3/2} C_* κ W G_geo ⋯`) one gets `h_0 V dt = FcVir · κ W G_geo dσ̂` with no further factor.
`Upper.Window.Cardy.FKc 1 1 c'` carries an extra `sech²(πξ_*/2)` because the Window files work with the *different* envelope
`h_0 = sech²(πb/2) B_D` (`upper_transfer.tex`); `FKc 1 1 c' · C_*` is *not* the constant here. -/
noncomputable def FcVir (c : ℝ) : ℝ :=
  (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * (Real.sqrt c * lam c / (Real.sqrt 3 * π)) *
    Real.sqrt xiStar * (1 - Real.exp (-(4 * π * xiStar))) ^ 2 * (4 * π * Real.sqrt kappaComb)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.langerTau_eq_tauPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms langerTau_eq_tauPhase

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
