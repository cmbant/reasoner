module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
public import FormalResearch.ModularBootstrap.Upper.Window.Product
public import FormalResearch.Special.AiryEnvelope

/-!
# FIVE-U package U-S, statements: `E0`-`E9` and the assembly goal (`cts:upper-design`, `cts:regionII-floor`,
`cts:shifted-langer`, `cts:upper-vac`)

Source: `CFT/modular_bootstrap/paper/constant_term_slit_strip.tex`, lines 682-1300; design in `FIVEU_DESIGN.md`
sections 4.4, 4.6, 4.7.  **Statements only** (`def ... : Prop`): nothing here is proved.

All estimates share one quantifier shell, `UniformEst`, in the order of the TeX (constants independent of `D` before `D`,
the threshold `c_0` after `D`):

`∃ r_0 > 0, ∀ r_* ∈ (0, r_0], ∃ (ranges R, with ν0max > 0 so that the range is non-empty), ∀ (ν_0, K_δ) in range, ∃ C, ∀ (C_buf, C_I, n_0) in range,
  ∀ D > 0, ∃ c_0, ∀ c' ≥ c_0, ∀ |d| ≤ D c'^{-4/3} log c', S`.

so `C` depends on `(r_*, ν_0, K_δ)` only (not on `C_buf, C_I, n_0, D, c', d`), which is what the assembly needs
(`C_buf := 4(C_1 + C_2) + 1` of C12 (2) must be chosen after the constants of `E3` and `E6`).  Estimates whose TeX
constant may depend on the buffers or on the charge (`C(c)` in C11 (3), `O_{C_I,C_buf}` in (regII-2side),
`O_{C_I,n_0}` in `cts:Wtip-vac`) use the shell `UniformEstBuf` (a second constant `C'` after `P`, before `D`).
-/

@[expose] public section

open Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Mixtures

/-! ### 1. The shell -/

/-- Thresholds under which an estimate holds: `ν_0 ≤ ν0max`, `K_δ ≥ Kmin(ν_0)` (chosen after `ν_0`), and the buffer
conditions `C_I ≥ 2 C_buf + CIlin`, `n_0 ≥ n0min` (the TeX's `C_I ≥ 2C_buf + C_I^{(0)}` and "`n_0` large"). -/
structure ParamRange where
  ν0max : ℝ
  Kmin : ℝ → ℝ
  CIlin : ℝ
  n0min : ℕ

/-- The cutoff part of a range. -/
def ParamRange.ok0 (R : ParamRange) (P0 : CutoffParams) : Prop := P0.ν0 ≤ R.ν0max ∧ R.Kmin P0.ν0 ≤ P0.Kδ

/-- The full range. -/
def ParamRange.ok (R : ParamRange) (P : UpperParams) : Prop :=
  R.ok0 P.toCutoffParams ∧ 2 * P.Cbuf + R.CIlin ≤ P.CI ∧ R.n0min ≤ P.n0

/-- The quantifier shell of every estimate (see the module docstring).  `S r_* C P c d` is the statement. -/
def UniformEst (S : ℝ → ℝ → UpperParams → ℝ → ℝ → Prop) : Prop :=
  ∃ r0 : ℝ, 0 < r0 ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r0 → ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P →
      ∀ D : ℝ, 0 < D → ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ,
        |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c → S rs C P c d

/-- The shell for estimates whose TeX constant depends on the buffers `(C_buf, C_I, n_0)` (`O_{C_I,C_buf}` of
`cts:regII-2side`, `O_{C_I,n_0}` of `cts:Wtip-vac`): as `UniformEst`, with a second constant `C'` chosen after the parameters
`P` and before `D`, `c'`, `d` (so it may depend on `P` but not on `D, c', d`).  An `∃ C'` *inside* `S` would depend on `c'`
and make the statement vacuous. -/
def UniformEstBuf (S : ℝ → ℝ → ℝ → UpperParams → ℝ → ℝ → Prop) : Prop :=
  ∃ r0 : ℝ, 0 < r0 ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r0 → ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ D : ℝ, 0 < D → ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ,
        |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c → S rs C C' P c d

/-! ### 2. Objects of C11-C14 used in the statements -/

/-- The Virasoro source of the assembly (`ShiftSource.ofProblem virasoroProblem`). -/
noncomputable abbrev srcVir : ShiftSource := ShiftSource.ofProblem virasoroProblem

/-- `L(x) = 2πx/3` (`= Bessel.besselL`). -/
noncomputable def Lfun (x : ℝ) : ℝ := 2 * π * x / 3

/-- `u(x) = h_0(x; d)`: the real profile on `ℝ_{≥0}` (`h_0` is even and real on `ℝ`). -/
noncomputable def uProf (P : UpperParams) (c d x : ℝ) : ℝ := (h0Vir P c d (x : ℂ)).re

/-- `ĥ_0(c' x²/3)`: the Hankel transform `𝓗_w` of the profile (`hankelTransform`), `w = src.w`. -/
noncomputable def hhatProf (P : UpperParams) (c d x : ℝ) : ℝ :=
  hankelTransform srcVir.w (envProfile c (h0Vir P c d)) (c * x ^ 2 / 3)

/-- The Cardy weight `V(t)` at the charge `c'/12` (`cardyV`). -/
noncomputable def Vker (c t : ℝ) : ℝ := srcVir.cardyV (c / 12) t

/-- `Δφ_δ(x) = arg(m_δ(e^{-iψ})/m_δ(iy))` (`cts:Rdelta`; `e^{-iψ(x)} = conj (wPt y(x))`). -/
noncomputable def DphiPh (δ x : ℝ) : ℝ :=
  Complex.arg (mEps δ (starRingEnd ℂ (wPt (yOfX x))) / mEps δ (Complex.I * (yOfX x : ℂ)))

/-- `b_x = v_x + i/2`, `v_x = vOf (y(x))`. -/
noncomputable def bx (x : ℝ) : ℂ := ((vOf (yOfX x) : ℝ) : ℂ) + Complex.I / 2

/-- The Hankel amplitude `2 |F_δ(e^{-iψ(x)})| (|b_x|/(x F'(v_x)))^{1/2}` of `cts:SDV-upper`. -/
noncomputable def hankelAmp (δ x : ℝ) : ℝ :=
  2 * ‖fDelta Gout δ (starRingEnd ℂ (wPt (yOfX x)))‖ *
    (‖bx x‖ / (x * Upper.Saddle.edgeF' (vOf (yOfX x)))) ^ (1 / 2 : ℝ)

/-- The comb amplitude `2 |F_δ(iy(x))| T_{ξ_*}(x)^{-3/2}` of `cts:regII-fl` (`T_{ξ_*}(x) = y(x)²`). -/
noncomputable def combAmp (δ x : ℝ) : ℝ := 2 * ‖fDelta Gout δ (Complex.I * (yOfX x : ℂ))‖ * (TXi x) ^ (-(3 / 2) : ℝ)

/-- `χ̃^{-1}(x)` on `x ≥ x_split`: the first `a ≥ 1` with `χ̃_a ≥ x` (`a ↦ χ̃_a` is increasing). -/
noncomputable def aTilde (P : CutoffParams) (c x : ℝ) : ℝ := sInf {a : ℝ | 1 ≤ a ∧ x ≤ chiTilde P c a}

/-- The Laplace-Airy kernels of `cts:Ihalf-def` (real `u, v`, `τ > 0`). -/
noncomputable def Ihalf (u τ : ℝ) : ℝ :=
  Real.sqrt π * ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * Real.exp (-(τ * s)) * airyAi (s + 2 ^ (2 / 3 : ℝ) * u)

/-- `ΔI(v, τ) = 2^{2/3} π^{3/2} Ai(-v)² - I_half(-v, τ)`. -/
noncomputable def DeltaI (v τ : ℝ) : ℝ := 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * airyAi (-v) ^ 2 - Ihalf (-v) τ

/-- `M(v, τ) = 2^{-1/3} √π v^{-1/2} (1 - e^{-2^{2/3} τ v})` (`v > 0`). -/
noncomputable def Mker (v τ : ℝ) : ℝ :=
  2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ) * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)))

/-- `J_{3/2}(v, τ) = ∫_0^∞ s^{1/2} e^{-τ s} Ai(s - 2^{2/3} v) ds`. -/
noncomputable def J32 (v τ : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), s ^ (1 / 2 : ℝ) * Real.exp (-(τ * s)) * airyAi (s - 2 ^ (2 / 3 : ℝ) * v)

/-- The variable-`τ` primitive `P(v, τ) = ∫_0^∞ s^{-1/2} e^{-τ s} B(s - 2^{2/3} v) ds` of the proof of C14
(`B = airyPrimB`): `Ihalf`'s last line and `cts:Ihalf-bnds` are its consequences. -/
noncomputable def Pprim (v τ : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * Real.exp (-(τ * s)) * airyPrimB (s - 2 ^ (2 / 3 : ℝ) * v)

/-- `F_even^exact(x) = |F_δ(ζ_D(x))| exp(-3π k_tip (-τ(x))_+^{1/2} Ψ_δ(τ(x)))` (TeX, line 1050). -/
noncomputable def Fexact (P : CutoffParams) (c x : ℝ) : ℝ :=
  ‖fDelta Gout (delta P c) (zetaD (x : ℂ))‖ *
    Real.exp (-(3 * π * kTip * (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ) * psiDelta (delta P c) (langerTau x)))

/-- `K_s(x) = 𝒦(x, ξ_*) - log(π/(2√2))` (`𝒦 = langerK`, Proposition 1.2(2)). -/
noncomputable def Ks (x : ℝ) : ℝ := langerK x xiStar - Real.log (π / (2 * Real.sqrt 2))

/-- The tapered Airy-window sites `u_k` of `cts:shifted-langer`: `a_k` (`k ≤ N_split`), `-κ σ̂(χ̃_k)`
(`N_split < k ≤ 2N_split`), `u_k^W = -κ (k - 1/4)^{2/3}` (`k > 2N_split`, `Upper.Window.uWKB`). -/
noncomputable def uSite (P : CutoffParams) (c : ℝ) (k : ℕ) : ℝ :=
  if k ≤ Nsplit P c then airyZero k
  else if k ≤ 2 * Nsplit P c then -(kappaComb * sigmaHat P c (chiTilde P c (k : ℝ)))
  else Upper.Window.uWKB k

/-- The widths `ε_{k,u} = κ_comb ε̂_k`, `ε̂_k = σ̂'(χ'_k) ε'_k` (`2 ≤ k ≤ 2N_split`), `0` otherwise. -/
noncomputable def epsU (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ :=
  if 2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c then
    kappaComb * (deriv (sigmaHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) * epsPrime P c k)
  else 0

/-- The tapered Airy product `W_D^tip(u; d)` (Lemma G, `Upper.Window.airyWindowProd`) with `f = 1`, simple zero
`u_1 = a_1 - d`, sites `uSite` and widths `epsU`. -/
noncomputable def Wtip (P : UpperParams) (c d : ℝ) (u : ℂ) : ℂ :=
  Upper.Window.airyWindowProd 1 (airyZero 1 - d) (uSite P.toCutoffParams c) (epsU P c) u

/-- `Π_n(0) = W_D^tip(a_n; 0)/Ai'(a_n)²`. -/
noncomputable def Pi0 (P : UpperParams) (c : ℝ) (n : ℕ) : ℝ :=
  (Wtip P c 0 (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2

/-- `G_geo(x) = √(x/ξ_*) ((1-e^{-4πx})/(1-e^{-4πξ_*}))² e^{-3K_s(x)/2} F_even^exact(x)/τ'(x)` (TeX, line 1220). -/
noncomputable def Ggeo (P : CutoffParams) (c x : ℝ) : ℝ :=
  Real.sqrt (x / xiStar) * ((1 - Real.exp (-(4 * π * x))) / (1 - Real.exp (-(4 * π * xiStar)))) ^ 2 *
    Real.exp (-(3 * Ks x / 2)) * Fexact P c x / deriv langerTau x

/-- The limiting window profile `f_*(u) = Ai(u)²/(a_1 - u)`. -/
noncomputable def fAiry (u : ℂ) : ℂ := airyAiC u ^ 2 / ((airyZero 1 : ℂ) - u)

/-! ### 3. The statements -/

/-- **`E0`: chart facts and the signed tip chart** (`cts:smooth-env` (3) and `cts:cutoffs`, the paragraph on `Ψ_δ`;
design 4.6).  (i) the CFU chart: `a(x)` solves `x'(a) = x` on `|x - ξ_*| ≤ r_0`, `|a| ≤ a_*`, `a(x) < 0` for `x > ξ_*`;
(ii) `Ψ_δ = psiDelta` is the real trace of a holomorphic function on `|τ| < τ_0`, uniformly in `δ ∈ (0, 1/4)`, with
`Ψ_δ(0) = 3 c_1(δ)/(8√2)`, `Ψ_δ'(0) = γ_δ`, `|γ_δ - γ_0| ≤ C δ`; (iii) `|Ψ_δ^{(j)}(τ)| ≤ C (1+τ)^{-1/2-j}` for `τ > 0`.
This is the glue between the three pieces of `psiDelta` (positive: `dphi`; negative: odd `log F_δ`; `0`). -/
def E0 : Prop :=
  (∃ r0 astar : ℝ, 0 < r0 ∧ 0 < astar ∧ ∀ x : ℝ, |x - xiStar| ≤ r0 →
      |aOfX x| ≤ astar ∧ virXPrime ((aOfX x : ℝ) : ℂ) = (x : ℂ) ∧ (xiStar < x → aOfX x < 0)) ∧
  ∃ τ0 C : ℝ, 0 < τ0 ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    (∃ Ψc : ℂ → ℂ, DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0) ∧
      (∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (psiDelta δ τ : ℂ)) ∧ (∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ C) ∧
      ‖deriv Ψc 0 - (gamma0 : ℂ)‖ ≤ C * δ) ∧
    (∀ τ : ℝ, 0 < τ →
      |psiDelta δ τ| ≤ C * (1 + τ) ^ (-(1 / 2) : ℝ) ∧
      |deriv (psiDelta δ) τ| ≤ C * (1 + τ) ^ (-(3 / 2) : ℝ) ∧
      |deriv (deriv (psiDelta δ)) τ| ≤ C * (1 + τ) ^ (-(5 / 2) : ℝ))

/-- **`E1`: site geometry and heights** (Lemma C11 (1) `cts:upper-design`, `cts:sh-site-err`; plus the physical-width
bounds for K1(a) and the weighted `M_c` bounds of the C12 proof; design 4.4, 4.6).  For every `a ≥ 1`, at
`x = χ^sh_a`: `M_c(x) = a - 1/4`, `M_c'' > 0` (**at the quantiles only**), `M_c' ≍ c' ρ_U`, `(χ^sh)'/r_a ≤ C/a`,
`|(log (χ^sh)')'| ≤ C/a`, `(χ^sh_1)' ≤ Cλ`; weighted bounds on the ray `x ≥ x_split`
(`M_c' ≍ c'(1+x)`, `|M_c''| ≤ Cc'`, `|M_c'''| ≤ Cc'(1+x)^{-1}`); spacing and site error for `1 ≤ k ≤ 4N`
(`σ̂(χ^sh_{k+1}) - σ̂(χ^sh_k) ≍ k^{-1/3}`, `|σ̂(χ^sh_k) - Φ_k| ≤ C c'^{-2/3} k^{-2/3}`); the taper bounds on
`1 ≤ a ≤ 2N`; `∑_{k ≤ 2N} |χ'_k - χ^sh_k| ≤ Cλ`; the first site `ξ_* < χ'_1`, `τ̂(χ'_1) = λ(|a_1|+d)/κ_comb`;
the heights: `0 < cosh(2πη_k) - 1` (the clip is inactive), `η_k < 1/4`, `η_k² ≤ Cλ k^{2/3}` for `n_0 < k ≤ 2N`
(`C` independent of `C_buf, C_I`), `η_k² ≤ λ` for `2 ≤ k ≤ n_0`, `0 ≤ ε'_k ≤ min(1/8, Cλ)`, and `∑ e^{-π χ̃_k} < ∞`
(the hypotheses of `comb_pairProd_hasProdLocallyUniformlyOn`).
Deviations: the tapered curve is `airySite` (U-Ai); `x ∈ [x_-, ...]` window constants enter through `r_*` only in
`E4`, `E7`, `E8`. -/
def E1 : Prop := UniformEst fun _ C P c d =>
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  (∀ a : ℝ, 1 ≤ a →
      Mc P0 c (chiSh P0 c a) = a - 1 / 4 ∧
      0 < deriv (deriv (Mc P0 c)) (chiSh P0 c a) ∧
      C⁻¹ ≤ deriv (Mc P0 c) (chiSh P0 c a) / (c * rhoU (chiSh P0 c a)) ∧
      deriv (Mc P0 c) (chiSh P0 c a) / (c * rhoU (chiSh P0 c a)) ≤ C ∧
      1 / (deriv (Mc P0 c) (chiSh P0 c a) * (chiSh P0 c a - xiStar)) ≤ C / a ∧
      |deriv (deriv (Mc P0 c)) (chiSh P0 c a)| / deriv (Mc P0 c) (chiSh P0 c a) ^ 2 ≤ C / a) ∧
  1 / deriv (Mc P0 c) (chiSh P0 c 1) ≤ C * lam c ∧
  (∀ x : ℝ, xsplit P0 c ≤ x →
      C⁻¹ * (c * (1 + x)) ≤ deriv (Mc P0 c) x ∧ deriv (Mc P0 c) x ≤ C * (c * (1 + x)) ∧
      |deriv (deriv (Mc P0 c)) x| ≤ C * c ∧
      |deriv (deriv (deriv (Mc P0 c))) x| ≤ C * c / (1 + x)) ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ 4 * N →
      C⁻¹ * (k : ℝ) ^ (-(1 / 3) : ℝ) ≤
          sigmaHat P0 c (chiSh P0 c ((k : ℝ) + 1)) - sigmaHat P0 c (chiSh P0 c (k : ℝ)) ∧
      sigmaHat P0 c (chiSh P0 c ((k : ℝ) + 1)) - sigmaHat P0 c (chiSh P0 c (k : ℝ)) ≤
          C * (k : ℝ) ^ (-(1 / 3) : ℝ) ∧
      |sigmaHat P0 c (chiSh P0 c (k : ℝ)) - airySitePhi (k : ℝ)| ≤
          C * c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ)) ∧
  (∀ a : ℝ, 1 ≤ a → a ≤ 2 * N →
      |chiTilde P0 c a - chiSh P0 c a| ≤ C * lam c * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) ∧
      |deriv (chiTilde P0 c) a / deriv (chiSh P0 c) a - 1| ≤
          C * (a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ)) ∧
      |deriv (deriv (chiTilde P0 c)) a| ≤ C * deriv (chiTilde P0 c) a / a ∧
      |deriv (deriv (deriv (chiTilde P0 c))) a| ≤ C * deriv (chiTilde P0 c) a / a ^ 2) ∧
  |chi1 P0 c d - chiSh P0 c 1| + ∑ k ∈ Finset.Icc 2 (2 * N), |chiTilde P0 c (k : ℝ) - chiSh P0 c (k : ℝ)| ≤
      C * lam c ∧
  xiStar < chi1 P0 c d ∧ tauHat P0 c (chi1 P0 c d) = lam c * (|airyZero 1| + d) / kappaComb ∧
  (∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8 ∧
      epsPrime P c k ≤ C * lam c) ∧
  (∀ k : ℕ, P.n0 < k → k ≤ 2 * N → eta P c k ^ 2 ≤ C * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) ∧
  (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c) ∧
  Summable (fun j : ℕ => Real.exp (-(π * chiTilde P0 c ((j + 2 : ℕ) : ℝ))))

/-- **`E2`: the logarithm of the comb on the band `N_0`** (Lemma C11 (2), first part, `cts:upper-design`; `cmb:K3`; design 4.4).
On `{|Im b - 1/2| < 1/8}` (where `B_D` is zero- and pole-free: its zeros are the sites `±(χ'_k ± iε'_k)`, with `|Im| ≤ 1/8`,
and its poles lie on `|Im| = 1`) there is a holomorphic logarithm `L` of `B_D`, normalised by `L(i/2) = iπ` (`B_D(i/2) = -1`), and
`Φ_{1,sh} := L - c'Φ_0 - ΔΦ_δ` (`Phi0`, `OuterStrip.DeltaPhi`) satisfies: `Re Φ_{1,sh} = 0` on `E_+ = ℝ + i/2`; `Φ_{1,sh}(i/2) = iπ`
(automatic from `L(i/2) = iπ`, `Φ_0(i/2) = ΔΦ_δ(i/2) = 0`); `sup_{N_0}|∂_b^i Φ_{1,sh}| ≤ C` (`i = 0,1,2`, `N_0 = {|Im b - 1/2| ≤ 1/16}`);
and the structure from the proof (used by `E3`, `E4`): `Φ_{1,sh} = iπ - (3/2) φ_{ξ_*} + Φ̃_1` with `‖Φ̃_1‖_{C^2(N_0)} ≤ C λ`,
`Φ̃_1(i/2) = 0`, `Re Φ̃_1 = 0` on `E_+`.  This implies the TeX edge bound `|Φ_{1,sh}(v+i/2) - (iπ + 3iψ(v))| ≤ C c'^{-2/3}|v|` because
`φ_{ξ_*}(v_x + i/2) = -2iψ(x)` and `Φ̃_1` has odd imaginary part on `E_+`.  Source: the proof of C11 (2): `ε'_k ≤ (1/4)(χ^sh_k)'` and `K3`. -/
def E2 : Prop := UniformEst fun _ C P c d =>
  let P0 := P.toCutoffParams
  let δ := delta P0 c
  ∃ L : ℂ → ℂ, DifferentiableOn ℂ L {b : ℂ | |b.im - 1 / 2| < 1 / 8} ∧
    (∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → Complex.exp (L b) = BD P c d b) ∧ L (Complex.I / 2) = π * Complex.I ∧
    let Φ1 : ℂ → ℂ := fun b => L b - (c : ℂ) * Phi0 b - DeltaPhi δ b
    let Φt : ℂ → ℂ := fun b => Φ1 b - (π * Complex.I - (3 / 2 : ℂ) * phiY xiStar b)
    (∀ v : ℝ, (Φ1 ((v : ℂ) + Complex.I / 2)).re = 0) ∧
    (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
      ‖Φ1 b‖ ≤ C ∧ ‖deriv Φ1 b‖ ≤ C ∧ ‖deriv (deriv Φ1) b‖ ≤ C ∧
      ‖Φt b‖ ≤ C * lam c ∧ ‖deriv Φt b‖ ≤ C * lam c ∧ ‖deriv (deriv Φt) b‖ ≤ C * lam c) ∧
    Φt (Complex.I / 2) = 0 ∧ (∀ v : ℝ, (Φt ((v : ℂ) + Complex.I / 2)).re = 0)

/-- **`E3`: Region-II branch-cut-wrapped descent** (`cts:SDV-upper`, Lemma C11 (2), lines 917-923; the vertical loop
`O(c'^{-6} e^{-2πx})` is relative `O(c'^{-6})` and absorbed).  Uniformly for `x ≥ x_split`:
`ĥ_0(c'x²/3) e^{c'L(x)} = 2|F_δ(e^{-iψ})| (|b_x|/(xF'(v_x)))^{1/2} [cos Θ_x + e(x)]`,
`Θ_x = 2π M_c(x) + π/2 + Δφ_δ(x) + θ(x)`, `|θ| ≤ C c'^{-2/3}`, `|e| ≤ C((c'N(x))^{-1} + c'^{-1})`; and the **signed
band integral** (design 4.4: one integration by parts in `cos Θ_x`, C14 proof):
`|∫_{t(x_split)}^∞ ĥ_0(t) V(t) dt| ≤ C c'^{-4/3} F_c`, `F_c = FcVir c'` (the pointwise `O(λ)` phase does not survive
the integration by parts, so the integral is exported).  The constant `C` is independent of `C_buf, C_I, n_0, d, D`
(it is the `C_2` of C12 (2)). -/
def E3 : Prop := UniformEst fun _ C P c d =>
  let P0 := P.toCutoffParams
  let δ := delta P0 c
  (∃ θ e : ℝ → ℝ, ∀ x : ℝ, xsplit P0 c ≤ x →
      |θ x| ≤ C * c ^ (-(2 / 3) : ℝ) ∧ |e x| ≤ C * ((c * cumulN x)⁻¹ + c⁻¹) ∧
      hhatProf P c d x * Real.exp (c * Lfun x) =
        hankelAmp δ x * (Real.cos (2 * π * Mc P0 c x + π / 2 + DphiPh δ x + θ x) + e x)) ∧
  IntegrableOn (fun t => hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t)
      (Ici (c / 3 * xsplit P0 c ^ 2)) ∧
  |∫ t in Ici (c / 3 * xsplit P0 c ^ 2), hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t| ≤
      C * c ^ (-(4 / 3) : ℝ) * FcVir c

/-- **`E4`: Region-I secant Laplace-Airy representation** (`cts:regI-vdC`, Lemma C11 (2), lines 924-941).
For `x ∈ [x_-, x_split]` (`x_- = ξ_* - r_*`), `v = κ σ̂(x)`, `û = -v`, `τ_reg = τ_reg(a(x))`:
`e^{c'L(x)}(-ĥ_0) = C_pre(x) c'^{1/3} I_half(û, τ_reg) + C^up_sub(x) c'^{-1/3} J_{3/2}(v, τ_reg) + E_CFU(x)`,
with `C_pre > 0` having `|C_pre'| ≤ C`, `C_pre = 2√(2/(3x)) B_{0,ev}(-a;a)(1 + O(δ + c'^{-1}))` on `[ξ_*, x_split]`, and
`C_pre c'^{1/3} 2^{-1/3} √π v^{-1/2} = combAmp-ratio` on the band `x ≥ χ'_1(d)`; `E_CFU = E_odd + Ẽ`,
`E_odd = 4π√(2π/(3x)) B_1(a) Ai(-v) Ai'(-v) 1_{v ≥ 1}`, `|B_1| + |∂_a B_1| ≤ C c'^{-2/3}`, and the bound on `Ẽ` for
`v > -1`, improved on the lobe `v ≤ -1` to `C(c'^{-2/3} e^{-|v|^{3/2}/C} + c'^{-3/2})`.
Deviations: `C_pre`, `B_1` are existentially quantified (the TeX defines them through the secant interpolation of
`B_δ`); the band ratio is stated as `|C_pre c'^{1/3} 2^{-1/3}√π v^{-1/2} - amp·R| ≤ C(c'^{-1} + c'^{-1/3}v^{-1}) amp·R`
with `amp·R = 2|F_δ(iy)| T_{ξ_*}^{-3/2} R_δ(x)`.  The special-function bounds are `E4b`, `E4c`. -/
def E4 : Prop := UniformEst fun rs C P c d =>
  let P0 := P.toCutoffParams
  let δ := delta P0 c
  ∃ Cpre B1 : ℝ → ℝ, ContDiff ℝ 1 Cpre ∧ ContDiff ℝ 1 B1 ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P0 c →
        0 < Cpre x ∧ |deriv Cpre x| ≤ C ∧
        |B1 (aOfX x)| + |deriv B1 (aOfX x)| ≤ C * c ^ (-(2 / 3) : ℝ) ∧
        (xiStar ≤ x →
          |Cpre x - 2 * Real.sqrt (2 / (3 * x)) * (B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
            C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * x)) * |(B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|)) ∧
        (chi1 P0 c d ≤ x →
          |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
                (kappaComb * sigmaHat P0 c x) ^ (-(1 / 2) : ℝ)) -
              combAmp δ x * Rdel δ x| ≤
            C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHat P0 c x)⁻¹) * (combAmp δ x * Rdel δ x)) ∧
        (let v := kappaComb * sigmaHat P0 c x
         let τr := tauReg P0 c (aOfX x)
         let Etilde := -hhatProf P c d x * Real.exp (c * Lfun x) - Cpre x * c ^ (1 / 3 : ℝ) * Ihalf (-v) τr -
             CsubUp x * c ^ (-(1 / 3) : ℝ) * J32 v τr -
             4 * π * Real.sqrt (2 * π / (3 * x)) * B1 (aOfX x) * airyAi (-v) * airyAi' (-v) *
               (if 1 ≤ v then 1 else 0)
         (-1 < v → |Etilde| ≤ C * (c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
              c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) *
                Real.exp (-(2 ^ (2 / 3 : ℝ) * τr * max v 0)))) ∧
         (v ≤ -1 → |Etilde| ≤ C * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|v| ^ (3 / 2 : ℝ) / C)) +
              c ^ (-(3 / 2) : ℝ)))))

/-- **`E4b`: the Laplace-Airy kernel bounds** (`cts:Ihalf-bnds`, lines 942-953; pure special-function statement, no
charge): uniformly for `τ ∈ (0, 1)`, with the **one-sided** `ΔI - M` bound (design 4.6: the absolute `O(τ/v)` bound
loses a power of `log c'` in C14 (d)). -/
def E4b : Prop := ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ < 1 →
  (∀ v : ℝ, 1 ≤ v → |DeltaI v τ - Mker v τ| ≤ C * τ / v) ∧
  (∀ v : ℝ, |v| ≤ 4 → |DeltaI v τ| ≤ C * τ) ∧
  (∀ v : ℝ, 1 ≤ v → DeltaI v τ - Mker v τ ≤
      (1 / 2) * (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * airyAi (-v) ^ 2) + C * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2) : ℝ))) ∧
  (∀ v : ℝ, 1 ≤ v → |J32 v τ - (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))| ≤ C / v) ∧
  (∀ v : ℝ, |v| ≤ 4 → |J32 v τ| ≤ C) ∧
  (∀ S : ℝ, 2 ≤ S → IntegrableOn (fun u => Ihalf u τ) (Ioi (-S)) ∧ |(∫ u in Ioi (-S), Ihalf u τ) -
      ∫ v in Ioo (0 : ℝ) S, 2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ) *
        Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))| ≤ C / S)

/-- **`E4c`: the variable-`τ` primitive bound** (C14 proof, lines 1282-1284; design 4.4): for `v ≥ 2`, `τ ∈ (0, 1]`,
`|P(v, τ)| ≤ C/v` and `|∂_τ P(v, τ)| ≤ C v^{-1/2}`, where `P = Pprim`. -/
def E4c : Prop := ∃ C : ℝ, 0 < C ∧ ∀ v τ : ℝ, 2 ≤ v → 0 < τ → τ ≤ 1 →
  |Pprim v τ| ≤ C / v ∧ |deriv (fun t => Pprim v t) τ| ≤ C * v ^ (-(1 / 2) : ℝ)

/-- **`E5`: decay, continuity, strip continuation of `h_0`, `ĥ_0`** (Lemma C11 (3), lines 955; inputs of
`pmix_crossing_b`, design 4.4).  For each `c'` (the constant `C(c')` may depend on it): `h_0` is real on `ℝ_{≥0}`,
`|h_0(x)| + |ĥ_0(x)| ≤ C e^{-c'L(x) - 2πx}` (the bound improved under `cts:cutoffs`), `h`, `ĥ` are continuous on `[0,∞)`,
`DecayBound c' C` holds for both, and `t ↦ h(t)` has a continuation `H0` holomorphic on the open strip and continuous on
the closed strip with `H0(b) = h(c'b²/3)` (`StripContinuation`).  The Fourier-pair identity is
`fourier_radialLift_eq_hankelTransform` (automatic for `ĥ = hankelTransform h`). -/
def E5 : Prop := UniformEst fun _ _ P c d =>
  ∃ C : ℝ, 0 ≤ C ∧
    (∀ x : ℝ, 0 ≤ x → |uProf P c d x| + |hhatProf P c d x| ≤ C * Real.exp (-(c * Lfun x) - 2 * π * x)) ∧
    ContinuousOn (envProfile c (h0Vir P c d)) (Ici 0) ∧
    ContinuousOn (hankelTransform srcVir.w (envProfile c (h0Vir P c d))) (Ici 0) ∧
    DecayBound c C (envProfile c (h0Vir P c d)) ∧
    DecayBound c C (hankelTransform srcVir.w (envProfile c (h0Vir P c d))) ∧
    ∃ H0 : ℂ → ℂ, StripContinuation c (envProfile c (h0Vir P c d)) H0

/-- **`E6`: Region-II floor** (Lemma C12 (1), `cts:regII-fl`, `cts:regII-2side`, lines 1017-1027).  For `x ≥ x_split`,
`u' = {χ̃^{-1}(x)}` (fractional part): the **floor**
`h_0(x) e^{c'L} ≥ 2|F_δ(iy)| T_{ξ_*}^{-3/2} (1 + ε_tip) (cosh(2πη_II) - cos(2πu')) (1 - C c'^{-1} log c')` with `C` absolute
(independent of `C_buf, C_I, n_0, d, D`; it is the `C_1` of C12 (2)), and the **two-sided asymptotic**
`h_0(x) e^{c'L} = 2|F_δ(iy)| T_{ξ_*}^{-3/2} (1 + ε_tip) [cosh(2πη_II) - cos(2π M_c(x) + π/2) + E]` with
`|E| ≤ C' c'^{-1} log c'`, `C' = C'(C_I, C_buf)` (the second constant of `UniformEstBuf`: chosen after `P`, before `D, c'`).  `cosh(2πη_II) = 1 + coshm1II`. -/
def E6 : Prop := UniformEstBuf fun _ C C' P c d =>
  let P0 := P.toCutoffParams
  let δ := delta P0 c
  (∀ x : ℝ, xsplit P0 c ≤ x →
    uProf P c d x * Real.exp (c * Lfun x) ≥
      combAmp δ x * (1 + epsTip c x) *
        (1 + coshm1II P c x - Real.cos (2 * π * (aTilde P0 c x - ⌊aTilde P0 c x⌋))) *
        (1 - C * c⁻¹ * Real.log c)) ∧
  ∀ x : ℝ, xsplit P0 c ≤ x →
    |uProf P c d x * Real.exp (c * Lfun x) / (combAmp δ x * (1 + epsTip c x)) -
        (1 + coshm1II P c x - Real.cos (2 * π * Mc P0 c x + π / 2))| ≤ C' * c⁻¹ * Real.log c

/-- **`E7`: exact-CFU shifted Langer identity** (Lemma C13 (1), `cts:sh-langer`, lines 1057-1064).  For `x ∈ [x_-, x_split]`:
`h_0(x;d) e^{c'L} = (2√2/(πλ))^{3/2} e^{-(3/2)K_s(x)} C_* κ W_D^tip(-κ σ̂(x); d) F_even^exact(x)
exp(-(|a_1|λ/κ) ∂_y𝒦(x, ξ_*) + E_win(x))` with `E_win = E_sm + Ξ`, `|E_sm| + |E_sm'| ≤ C/c'`, `|Ξ(ξ_*)| ≤ C/c'`,
`∫_{-σ_-}^{σ_split} |W| |Ξ(x) - Ξ(ξ_*)| dσ̂ ≤ C c'^{-4/3} log c'`, and (pointwise, from the proof; design 4.4)
`|Ξ(x)| ≤ C(λ (1+|σ̂|)^{-1/2} + c'^{-1})` (cell `n`: `λ n^{-1/3} + c'^{-1}`), `|E_win| ≤ C(c'^{-1} + λ(1+|σ̂|)^{-1/2})`.
`C_* = 4π√κ_comb`.  Deviation: `E_win`, `E_sm`, `Ξ` are existentially quantified (`E_sm` is `C^1`, `Ξ` continuous, and the integrand of the last bound is
interval integrable: otherwise `deriv`/`∫` would be junk `0`), and the identity is stated as an
identity of positive-free products (no `log`, `W` vanishes at `u_1`); the `dσ̂` integral is `dx` with the
Jacobian `σ̂'(x)`.
*Shell (amendment 3).* `E7` uses `UniformEstBuf` and all its bounds carry the second constant (chosen after `P`): the site
heights `η_k` of the design depend on `(C_buf, C_I, n_0)` (`E1`'s height constant is chosen after `P`), and the cells
`n ≤ n_0` (where the E8 bridge weight is not exact) need absolute bounds of size `λ n_0^{1/3}`.  All consumers (A4: `|E_win| ≤ log 2`
and relative errors `→ 0`; A5: the vacuum constant `CV` at a fixed `P`) only need `c ≥ c_0(P)`. -/
def E7 : Prop := UniformEstBuf fun rs _C C P c d =>
  let P0 := P.toCutoffParams
  ∃ Esm Xi : ℝ → ℝ, ContDiff ℝ 1 Esm ∧ Continuous Xi ∧
    IntervalIntegrable (fun x => ‖Wtip P c d ((-(kappaComb * sigmaHat P0 c x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| *
      deriv (sigmaHat P0 c) x) volume (xiStar - rs) (xsplit P0 c) ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P0 c →
      uProf P c d x * Real.exp (c * Lfun x) =
        (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
          kappaComb * (Wtip P c d ((-(kappaComb * sigmaHat P0 c x) : ℝ) : ℂ)).re * Fexact P0 c x *
          Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar) +
            (Esm x + Xi x))) ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P0 c →
        |Esm x| + |deriv Esm x| ≤ C / c ∧
        |Xi x| ≤ C * (lam c * (1 + |sigmaHat P0 c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) ∧
        |Esm x + Xi x| ≤ C * (c⁻¹ + lam c * (1 + |sigmaHat P0 c x|) ^ (-(1 / 2) : ℝ))) ∧
    |Xi xiStar| ≤ C / c ∧
    ∫ x in (xiStar - rs)..(xsplit P0 c),
        ‖Wtip P c d ((-(kappaComb * sigmaHat P0 c x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| * deriv (sigmaHat P0 c) x ≤
      C * c ^ (-(4 / 3) : ℝ) * Real.log c

/-- **`E8`: tapered Airy product** (Lemma C13 (2), lines 1065-1087), real parts as in the proofs.
(i) `|W_D^tip(u; d)| ≤ C (1+|u|)^{-3/2} e(u)` on `ℂ` (`e = airyEnv`);
(ii) `cts:Wtip-vac`: `∫_ℝ W = -d(1 + O(λ + c'^{-1} log c')) + ∑_{n=2}^{2N} Π_n(0) + O(c'^{-7/3})`, `Π_n(0) ≥ 0`,
`∑_{n ≤ n_0} Π_n(0) ≤ C' c'^{-1/3} δ` (`C' = C'(C_I,n_0)`, second constant of `UniformEstBuf`);
(iii) `cts:Pin-asymp` for `n_0 < n ≤ 2N`: relative error `n^{-2} + λ n^{-1/3} + c'^{-1} log c'` plus `λ n^{2/3}/(n - n_0)` (the jump of `cts:tip-shared` (b1) at `n_0`:
the sites `k ≤ n_0` have negligible heights while the mid-band weight at `n` is `≍ λ n^{2/3}`, so the pair sum moves `Π_n`
relatively by `≍ λ n^{2/3}/(n - n_0)`; amendment 2026-12, replacing `λ 1_{n ≤ 2n_0}`, which is false at `n = n_0 + 1` for large `n_0`), and on the taper `N < n` the
extra relative `1/(2N-n+1)` and the additive `n^{-10/3}` (TeX: only on the taper, line 1074);
plus the buffer-dependent relative term `C' c'^{-1} log c' / (|n - N| + 1)` (amendment 2026-12: the heights switch at `k = N` from the
`C_I`-buffered mid formula to the `C_buf`-buffered `coshm1II`, a relative jump `≍ (C_I - C_buf) c'^{-1} log c'`, which enters `Π_n`
through the pair sum as `θ W/(|n-N|+1)`; the TeX's `O(c'^{-1} log c')` hides this dependence; the absolute `C` is unchanged);
(iv) `cts:Wtip-local`: the good Airy radius `R_N` and the finite-disc quadrature, for every `A` holomorphic near `|u| ≤ R_N`
with `|A| ≤ M` on `|u| = R_N`;
(v) `cts:Wtip-tail`: the two-term tail beyond `σ_split`.  The perturbed `cts:Wtip-tail`/`Wtip-vac` can be dropped by a
consumer using `cts:Wtip-local` with `A = 1` and the unperturbed tail (design 4.4), but are stated since they are the TeX. -/
def E8 : Prop := UniformEstBuf fun _ C C' P c d =>
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  (∀ u : ℂ, ‖Wtip P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) ∧
  (Integrable (fun u : ℝ => (Wtip P c d (u : ℂ)).re) ∧
    |(∫ u : ℝ, (Wtip P c d (u : ℂ)).re) + d - ∑ n ∈ Finset.Icc 2 (2 * N), Pi0 P c n| ≤
      C * (|d| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ))) ∧
  (∀ n : ℕ, 2 ≤ n → 0 ≤ Pi0 P c n) ∧
  ∑ n ∈ Finset.Icc 2 P.n0, Pi0 P c n ≤ C' * c ^ (-(1 / 3) : ℝ) * delta P0 c ∧
  (∀ n : ℕ, P.n0 < n → n ≤ 2 * N →
      |Pi0 P c n - (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
          (coshm1 P c n)| ≤
        (C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
            lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + (if N < n then 1 / ((2 * N - n : ℝ) + 1) else 0)) +
          C' * (c⁻¹ * Real.log c / (|(n : ℝ) - N| + 1))) *
          ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1 P c n) +
        (if N < n then C * (n : ℝ) ^ (-(10 / 3) : ℝ) else 0)) ∧
  (∃ R : ℝ, |airyZero N| < R ∧ R < |airyZero (N + 1)| ∧
      (N : ℝ) ^ (-(1 / 3) : ℝ) / C ≤ R - |airyZero N| ∧ (N : ℝ) ^ (-(1 / 3) : ℝ) / C ≤ |airyZero (N + 1)| - R ∧
      ∀ (A : ℂ → ℂ) (M : ℝ), (∃ R' : ℝ, R < R' ∧ DifferentiableOn ℂ A (ball (0 : ℂ) R')) →
        (∀ u : ℂ, ‖u‖ = R → ‖A u‖ ≤ M) →
        ‖(∫ u : ℝ in (-R)..R, A (u : ℂ) * (Wtip P c d (u : ℂ) - fAiry (u : ℂ))) -
            ∑ k ∈ Finset.Icc 1 N, A (airyZero k : ℂ) * ((Wtip P c d (airyZero k : ℂ)) / (airyAi' (airyZero k) ^ 2 : ℝ))‖ ≤
          C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N)) ∧
  (let σs := sigmaHat P0 c (xsplit P0 c)
   IntegrableOn (fun s : ℝ => kappaComb * (Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)).re) (Ioi σs) ∧
   |(∫ s in Ioi σs, kappaComb * (Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)).re) -
        (1 / (π * Real.sqrt kappaComb) * σs ^ (-(1 / 2) : ℝ) +
          |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) * σs ^ (-(3 / 2) : ℝ) +
          ∑ n ∈ Finset.Icc (N + 1) (2 * N), Pi0 P c n)| ≤ C * c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- **`E9`: the fixed-gap lobe** (proof of Lemma C14, first bullet, line 1211; `vlo:Gap` Lemma G for `h_0` and `SD_H` with `E_+`
lowered to `Im b = 1/2 - h` for `ĥ_0`; design 4.4 lists it among A5's inputs): for `x ≤ x_- = ξ_* - r_*` the comb is exponentially below
the Cardy weight, `|h_0|, |ĥ_0| ≤ C e^{-c'L - c'/C}` in effect, stated as the integral against `V`:
`∫_{t ≤ t(x_-)} (|h_0| + |ĥ_0|) V dt ≤ C e^{-c'/C}` (`C` also plays the rate; enlarging `C` weakens both).  The integrand is part of
the statement (`IntegrableOn`), since `E5` only has `C(c')` and the Lean integral of a non-integrable function is `0`. -/
def E9 : Prop := UniformEst fun rs C P c d =>
  IntegrableOn (fun t => (|envProfile c (h0Vir P c d) t| +
      |hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t|) * |Vker c t|) (Ioc 0 (c / 3 * (xiStar - rs) ^ 2)) ∧
  ∫ t in Ioc 0 (c / 3 * (xiStar - rs) ^ 2), (|envProfile c (h0Vir P c d) t| +
      |hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t|) * |Vker c t| ≤ C * Real.exp (-(c / C))

/-! ### 4. The assembly goal -/

/-- **The assembly goal** (`upperMainInputs_of_estimates`, design 4.4/4.6): the statements give the record
`UpperMainInputs` for the Virasoro source, **with its comb the concrete construction**: there are absolute constants
`P : UpperParams` and a record `I` whose `h0` is `h0Vir P`, `x1` is `χ'_1`, `xs` is `x_split`, `Fc` is `FcVir` and
`K_δ = P.Kδ`.  Its proof is the work of the assembly packages A1-A5 (`c12_regionII` from `E3, E6`; `c11_first_site` from
`E0, E1`; `c11_membership` from `E5` via `pmix_crossing_b`; `c13_regionI` from `E1, E4, E4b, E7, E8`; `c14_vacuum` from
`E3, E4, E4b, E4c, E6, E7, E8, E9` and `tip_match`, `tipShared_d`, `airyLinearMoment`, `airyPrimitiveDecay`).
`E2` (`log B_D = c'Φ_0 + ΔΦ + Φ_{1,sh}`) is not a hypothesis of the goal: it is an input of the *proofs* of `E3`, `E4`, `E5`, `E9`. -/
def UpperAssemblyGoal : Prop :=
  E0 → E1 → E3 → E4 → E4b → E4c → E5 → E6 → E7 → E8 → E9 →
    ∃ (P : UpperParams) (I : UpperMainInputs srcVir Wslit Kedge Gout g1Vir gamma0),
      I.Kδ = P.Kδ ∧ (∀ c d, I.h0 c d = h0Vir P c d) ∧ (∀ c d, I.x1 c d = chi1 P.toCutoffParams c d) ∧
        (∀ c d, I.xs c d = xsplit P.toCutoffParams c) ∧ (∀ c, I.Fc c = FcVir c)

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
