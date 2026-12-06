module

public import Mathlib
public import FormalResearch.ModularBootstrap.Constants

/-!
# SPIN-Z: the computer-assisted enclosures of Paper II, as one hypothesis structure

`SpinZEnclosures` collects, one field per item, the interval and exact-rational checks that the
paper (`CFT/modular_bootstrap/paper/spinning_integer_exact_slope.tex`, Lemmas K.4 and K.4a) uses
as inputs to Theorem ISL (`isl:main`) and Corollary ISL-F (`isl:finite`).  The structure is a
hypothesis: Lean does not check the fields.  Each is certified by an interval or exact-rational
program in `CFT/modular_bootstrap/code/` of the QIprojects repository (named in the docstring of
the structure); everything else of `isl:main` is proved in Lean.  See `SPINZ_ROUTE.md` for where
each field is consumed.

Every field is a statement about explicit closed-form functions of the real parameters
`(kappa, Delta, v, s, t, theta, ...)`: the conformal charts `x(v; A)`, `u_0(s)`, the dual
extremiser `F_*` on the slit and strip edge, the compact symbols `P_4` and `P_{4,0}`, the
Bromwich exponent `E_raw`, the tip coefficient `12 C_1^orig` through its exact integral formula.
A later certificate (`decide +kernel` on rationals or `dyadic_interval`) can discharge a field
without any new analysis.

Conventions that make the fields faithful.
* A supremum over a continuum in the paper (`E_raw`, the trial-radius envelope `T_{A,Delta}`,
  `S_slit^*`) is stated as an explicit pointwise majorant (`Em`, `Tm`, `Sm`) that is
  interval integrable, with the integral bound on the majorant.  This is equivalent to the bound
  on the supremum (the integrands are monotone in the majorant) and avoids the Lean value `0` of a
  supremum that is not bounded above.
* Integrals use the Bochner integral on `(0, 1)` together with an explicit `IntervalIntegrable`
  clause, so no field is satisfied by a non-integrable junk value.  The only integrals without such a
  clause are those inside the definitions of `szC1` and `szD0`, which the paper proves finite; a
  junk value `0` there would make a field false, not vacuous (the fields assert strict negativity
  of `szF12` and curvature `< -117.6`).
* A derivative that does not exist is `0` in Lean; the curvature field `k4a_quad` asserts
  `< -117.6`, so a junk value falsifies it rather than satisfying it.
* `szW4` is the Wiener majorant `(K.12)` of the paper, not the exact `ell^1` norm; the exact norm is
  at most `szW4`, so a bound with `szW4` is the check the paper's verifier makes.
-/

@[expose] public section

open Real MeasureTheory Set Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Constants and charts -/

/-- `kappa_* = 4 xi_*^2`, the critical slope. -/
noncomputable def kappaStar : ℝ := 4 * xiStar ^ 2

/-- `gamma = (1/8) log 1728`. -/
noncomputable def gammaK : ℝ := Real.log 1728 / 8

/-- `G_1 = sqrt 2 / xi_*`. -/
noncomputable def G1 : ℝ := √2 / xiStar

/-- `b_t(kappa, Delta) = sqrt(max(0, kappa - 2 Delta)/4)` (`eq:K1`). -/
noncomputable def btOf (κ Δ : ℝ) : ℝ := √(max 0 (κ - 2 * Δ) / 4)

/-- `A(kappa, Delta) = sinh^2(pi b_t)` (`eq:K1`). -/
noncomputable def AOf (κ Δ : ℝ) : ℝ := Real.sinh (π * btOf κ Δ) ^ 2

/-- Upper slit edge: `x(v; A)` with `sinh(pi x) = sqrt((A + v^2)/(1 - v^2))` (`eq:K2`). -/
noncomputable def slitX (A v : ℝ) : ℝ := Real.arsinh (√((A + v ^ 2) / (1 - v ^ 2))) / π

/-- Reference strip edge: `u_0(s)` with `sinh(pi u_0) = sqrt 2 s / sqrt(1 - s^2)`. -/
noncomputable def edgeU0 (s : ℝ) : ℝ := Real.arsinh (√2 * s / √(1 - s ^ 2)) / π

/-- Strip edge on `Omega_{b_t}` with `A = sinh^2(pi b_t)`: `u(s; A)`, from
`sinh(pi u) = sqrt((1 + A)/2) sinh(pi u_0(s))` (`eq:K2`). -/
noncomputable def edgeU (A s : ℝ) : ℝ :=
  Real.arsinh (√((1 + A) / 2) * Real.sinh (π * edgeU0 s)) / π

/-- `r_*(u) = 2 arsinh(cosh(pi u)) / (u^2 + 1/4)`. -/
noncomputable def rStar (u : ℝ) : ℝ := 2 * Real.arsinh (Real.cosh (π * u)) / (u ^ 2 + 1 / 4)

/-- `d_0 = (2/pi) int_0^1 r_*(u_0(s)) ds` (`isl:eq-H26`; the paper records `4.3552501073969825999...`). -/
noncomputable def szD0 : ℝ := 2 / π * ∫ s in (0 : ℝ)..1, rStar (edgeU0 s)

/-- The tip coefficient `C_1(b_t, Delta)` through the exact identity `isl:eq-F21`. -/
noncomputable def szC1 (bt Δ : ℝ) : ℝ :=
  4 / (3 * π) * Real.log (Real.sinh (π * bt)) +
    2 / (3 * π) * ∫ s in Ioi (0 : ℝ),
      (1 - (Real.arsinh (Real.sinh (π * bt) * Real.cosh s) / π) /
        √((Real.arsinh (Real.sinh (π * bt) * Real.cosh s) / π) ^ 2 + Δ))

/-- `f_kappa(Delta) = 12 C_1^orig(b_t(kappa, Delta), Delta)`. -/
noncomputable def szF12 (κ Δ : ℝ) : ℝ := 12 * szC1 (btOf κ Δ) Δ

/-! ### The compact symbols on the slit and the strip edge -/

/-- Coefficient data of the symbol `P_4(.; zeta)` of `eq:K7` at one boundary point:
`g_1, A_4, w, g_2, g_3, q_*`. -/
structure P4Data where
  g1 : ℂ
  A4 : ℂ
  w : ℂ
  g2 : ℂ
  g3 : ℂ
  qs : ℂ

/-- `P_4(q; zeta) = g_1 q + A_4 (wq/(1 - wq) - wq/(1 - w q_*)^2) + sum_{r=2}^3 g_r (q^r - r q_*^{r-1} q)`. -/
noncomputable def P4Data.P (S : P4Data) (q : ℂ) : ℂ :=
  S.g1 * q + S.A4 * (S.w * q / (1 - S.w * q) - S.w * q / (1 - S.w * S.qs) ^ 2) +
    S.g2 * (q ^ 2 - 2 * S.qs * q) + S.g3 * (q ^ 3 - 3 * S.qs ^ 2 * q)

/-- `h_4 = P_4(q_*)`. -/
noncomputable def P4Data.h (S : P4Data) : ℂ := S.P S.qs

/-- The Wiener majorant `(K.12)`. -/
noncomputable def P4Data.W (S : P4Data) : ℝ :=
  ‖S.g1‖ + ‖S.A4‖ * (‖S.w‖ / (1 - ‖S.w‖) + ‖S.w‖ / ‖1 - S.w * S.qs‖ ^ 2) +
    3 * ‖S.g2‖ + 4 * ‖S.g3‖

/-- `tau(zeta) = (zeta - 1)/(zeta + 1)`. -/
noncomputable def tauC (ζ : ℂ) : ℂ := (ζ - 1) / (ζ + 1)

/-- `B(zeta) = 2 zeta / (zeta + 1)^2`. -/
noncomputable def BC (ζ : ℂ) : ℂ := 2 * ζ / (ζ + 1) ^ 2

/-- `p(tau) = c_0 + c_1 tau + (1 - B)(c_2 + c_3 tau + c_4 tau^2)` with integer tuple `c`. -/
noncomputable def pOmB (c : Fin 5 → ℝ) (τ B : ℂ) : ℂ :=
  (c 0 : ℂ) + c 1 * τ + (1 - B) * (c 2 + c 3 * τ + c 4 * τ ^ 2)

/-- The integer tuple of `p_2` in `P_4` (`certify_spinning_integer_small_delta.py`, `P2_OMB`). -/
def p2Tuple : Fin 5 → ℝ := ![7, 41, 356, -333, -106]

/-- The integer tuple of `p_3` in `P_4` (`P3_OMB`). -/
def p3Tuple : Fin 5 → ℝ := ![-13, -7, -1544, 1498, -535]

/-- Principal square root on `ℂ`. -/
noncomputable def csqrt (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)

/-- `coth(pi b)` for complex `b`. -/
noncomputable def cothC (b : ℂ) : ℂ := Complex.cosh (π * b) / Complex.sinh (π * b)

/-- `g_1(zeta) = (G_1 b coth(pi b) - 2) e^{F_*}`, with `F` the value of `F_*`. -/
noncomputable def g1Of (b F : ℂ) : ℂ := (G1 * b * cothC b - 2) * Complex.exp F

/-- `e_a(zeta)` of `eq:K10` (`c_1, c_2, c_3, c_4 = 1/100, 3/20, 3/100, 1/50`). -/
noncomputable def eaOf (ζ F : ℂ) : ℂ :=
  let z : ℂ := 1 - Complex.exp (-F)
  z * (z / 100 + (3 / 20) * csqrt z / (ζ + (3 / 100) * csqrt z)) + (1 / 50) * (1 - BC ζ)

/-- The data of `P_4` at the boundary point `zeta` with `b = b(zeta)` and `F = F_*(zeta)`
(`eq:K8`, `eq:K9`, `C_amp = 13`, `B_0 = 1/4`). -/
noncomputable def p4Data (ζ b F : ℂ) : P4Data :=
  let z : ℂ := 1 - Complex.exp (-F)
  let B := BC ζ
  let τ := tauC ζ
  { g1 := g1Of b F
    A4 := B ^ 6 * 13 * z * (1 + (1 / 4) * csqrt z * τ)
    w := Complex.exp (-(eaOf ζ F))
    g2 := B ^ 3 * z ^ 2 * pOmB p2Tuple τ B
    g3 := B ^ 3 * z ^ 2 * pOmB p3Tuple τ B
    qs := Complex.exp (-F) }

/-- `arccosh y = log (y + sqrt (y^2 - 1))` for `y >= 1`. -/
noncomputable def arccoshR (y : ℝ) : ℝ := Real.log (y + √(y ^ 2 - 1))

/-- `F_*(-i v) = (pi + 2 i arccosh(sinh(pi x_0)))/x_0` on the reference slit, `x_0 = x(v; 1)`. -/
noncomputable def slitFStar (v : ℝ) : ℂ :=
  ((π : ℂ) + 2 * Complex.I * (arccoshR (Real.sinh (π * slitX 1 v)) : ℂ)) / (slitX 1 v : ℂ)

/-- `F_*(-i/s) = r_*/2 + i u_0 r_*` on the reference strip edge, `u_0 = u_0(s)`. -/
noncomputable def edgeFStar (s : ℝ) : ℂ :=
  ((rStar (edgeU0 s) / 2 : ℝ) : ℂ) + Complex.I * ((edgeU0 s * rStar (edgeU0 s) : ℝ) : ℂ)

/-- Slit point `zeta = -i v`, `b = x_0(v)`. -/
noncomputable def p4Slit (v : ℝ) : P4Data :=
  p4Data (-Complex.I * v) (slitX 1 v : ℂ) (slitFStar v)

/-- Edge point `zeta = -i/s`, `b = u_0(s) + i/2`. -/
noncomputable def p4Edge (s : ℝ) : P4Data :=
  p4Data (-Complex.I / s) ((edgeU0 s : ℂ) + Complex.I / 2) (edgeFStar s)

/-- The polynomial symbol `P_{4,0}` of `eq:K18` (`K = 4`): its slit/edge data are the
list `(tilde g_{1,0}, g_{2,0}, g_{3,0}, g_{4,0}, q_*)`. -/
structure P40Data where
  g1 : ℂ
  g2 : ℂ
  g3 : ℂ
  g4 : ℂ
  qs : ℂ

/-- `P_{4,0}(q) = g_{1,0} q + sum_{r=2}^4 g_{r,0} (q^r - r q_*^{r-1} q)`. -/
noncomputable def P40Data.P (S : P40Data) (q : ℂ) : ℂ :=
  S.g1 * q + S.g2 * (q ^ 2 - 2 * S.qs * q) + S.g3 * (q ^ 3 - 3 * S.qs ^ 2 * q) +
    S.g4 * (q ^ 4 - 4 * S.qs ^ 3 * q)

/-- `h = P_{4,0}(q_*)`. -/
noncomputable def P40Data.h (S : P40Data) : ℂ := S.P S.qs

/-- `W = sum_l |tilde g_{l,0}|` with `tilde g_{1,0} = g_{1,0} - sum_{r>=2} r q_*^{r-1} g_{r,0}`
and `tilde g_{r,0} = g_{r,0}` (`eq:K18`). -/
noncomputable def P40Data.W (S : P40Data) : ℝ :=
  ‖S.g1 - 2 * S.qs * S.g2 - 3 * S.qs ^ 2 * S.g3 - 4 * S.qs ^ 3 * S.g4‖ + ‖S.g2‖ + ‖S.g3‖ + ‖S.g4‖

/-- The rows of `p_2, p_3, p_4` of K.4(2) in increasing powers of `tau`. -/
noncomputable def p40Row : Fin 3 → Fin 3 → ℝ :=
  ![![-62262 / 1000, 51772 / 1000, -83156 / 1000],
    ![-163271 / 1000, 33238 / 1000, -138469 / 1000],
    ![-1914 / 100, -12988 / 1000, 12754 / 1000]]

/-- `p_r(tau)` of K.4(2). -/
noncomputable def p40Poly (r : Fin 3) (τ : ℂ) : ℂ :=
  (p40Row r 0 : ℂ) + p40Row r 1 * τ + p40Row r 2 * τ ^ 2

/-- Data of `P_{4,0}` at `zeta` with `b = b(zeta)`, `F = F_*(zeta)`:
`g_{1,0} = (G_1 b coth(pi b) - 2) e^{F_*}`, `g_{r,0} = B^3 z^2 p_r(tau)`. -/
noncomputable def p40Data (ζ b F : ℂ) : P40Data :=
  let z : ℂ := 1 - Complex.exp (-F)
  let B := BC ζ
  let τ := tauC ζ
  { g1 := g1Of b F
    g2 := B ^ 3 * z ^ 2 * p40Poly 0 τ
    g3 := B ^ 3 * z ^ 2 * p40Poly 1 τ
    g4 := B ^ 3 * z ^ 2 * p40Poly 2 τ
    qs := Complex.exp (-F) }

/-! ### Symbol families and the boundary excess predicates -/

/-- A symbol family: the *total* symbol (scale `Delta` included) on the slit and strip edge, its
tip value `h` on each, and the Wiener norm `W` on the strip edge. -/
structure Fam where
  slitP : ℝ → ℂ → ℂ
  slitH : ℝ → ℂ
  edgeP : ℝ → ℂ → ℂ
  edgeH : ℝ → ℂ
  edgeW : ℝ → ℝ

/-- The family `Delta * P_4` (K.4(1)). -/
noncomputable def p4Fam (Δ : ℝ) : Fam where
  slitP v q := Δ * (p4Slit v).P q
  slitH v := Δ * (p4Slit v).h
  edgeP s q := Δ * (p4Edge s).P q
  edgeH s := Δ * (p4Edge s).h
  edgeW s := Δ * (p4Edge s).W

/-- `Delta P_{4,0}` (K.4(2)). -/
noncomputable def p40Fam (Δ : ℝ) : Fam where
  slitP v q := Δ * (p40Data (-Complex.I * v) (slitX 1 v : ℂ) (slitFStar v)).P q
  slitH v := Δ * (p40Data (-Complex.I * v) (slitX 1 v : ℂ) (slitFStar v)).h
  edgeP s q := Δ * (p40Data (-Complex.I / s) ((edgeU0 s : ℂ) + Complex.I / 2) (edgeFStar s)).P q
  edgeH s := Δ * (p40Data (-Complex.I / s) ((edgeU0 s : ℂ) + Complex.I / 2) (edgeFStar s)).h
  edgeW s := Δ * (p40Data (-Complex.I / s) ((edgeU0 s : ℂ) + Complex.I / 2) (edgeFStar s)).W

/-- `b_L(u, Delta) = sqrt((u + i/2)^2 + Delta)` (principal branch, `p_L >= 0`, `0 < v_L <= 1/2`). -/
noncomputable def bL (u Δ : ℝ) : ℂ := csqrt (((u : ℂ) + Complex.I / 2) ^ 2 + Δ)

/-- The Bromwich penalty of `isl:eq-H11` at `(u, Delta, r, theta)` (`r = tilde r`). -/
noncomputable def edgeQuad (u Δ r θ : ℝ) : ℝ :=
  let pL := (bL u Δ).re
  let vL := (bL u Δ).im
  (-r) * (8 * vL ^ 2 * (u ^ 2 + 1 / 4) * Δ / ((1 + 2 * vL) * (u ^ 2 + vL ^ 2)) +
    2 * (u ^ 2 + 1 / 4) * (pL ^ 2 + vL ^ 2) / vL * Real.sin (θ - Real.arctan (-pL / vL)) ^ 2)

/-- `q_{tilde r, theta} = exp(-((u^2 + 1/4)/v_L) tilde r cos theta e^{-i theta})` (`isl:eq-H11`). -/
noncomputable def qEdge (u Δ r θ : ℝ) : ℂ :=
  Complex.exp (-(((u ^ 2 + 1 / 4) / (bL u Δ).im * r * Real.cos θ : ℝ) : ℂ) *
    Complex.exp (-(θ : ℂ) * Complex.I))

/-- `Em` majorises the raw edge exponent `E_raw` (`isl:eq-H12`) for the family `F` at
`(kappa, Delta)`, for every strip-edge point `s in (0, 1)`. -/
def IsEdgeMaj (F : Fam) (κ Δ : ℝ) (Em : ℝ → ℝ) : Prop :=
  ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Ioo (-(π / 2)) (π / 2),
    edgeQuad (edgeU (AOf κ Δ) s) Δ r θ +
      (F.edgeP s (qEdge (edgeU (AOf κ Δ) s) Δ r θ)).re ≤ Em s

/-- The edge integrand `max(E_raw, W - gamma) - Re h + shift`, from the majorant `Em`. -/
noncomputable def edgeG (F : Fam) (Em : ℝ → ℝ) (shift : ℝ → ℝ) (s : ℝ) : ℝ :=
  max (Em s) (F.edgeW s - gammaK) - (F.edgeH s).re + shift s

/-- Trial-radius slit majorant `Tm >= T_{A,Delta}` (`K.4(1)`): for `y = sqrt(x(v;A)^2 + Delta)`,
`Delta Re{P(e^{-pi/(y+t)} e^{i theta}) - h} - 2 pi t^2/(y+t) <= Tm(v)` for all `t >= 0`, `theta`. -/
def IsSlitMajTrial (F : Fam) (κ Δ : ℝ) (Tm : ℝ → ℝ) : Prop :=
  ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Tm v ∧ ∀ t : ℝ, 0 ≤ t → ∀ θ : ℝ,
    (F.slitP v (Complex.exp (-(π : ℂ) / ((√(slitX (AOf κ Δ) v ^ 2 + Δ) + t : ℝ) : ℂ)) *
        Complex.exp ((θ : ℂ) * Complex.I)) - F.slitH v).re -
      2 * π * t ^ 2 / (√(slitX (AOf κ Δ) v ^ 2 + Δ) + t) ≤ Tm v

/-- Cauchy-radius slit majorant `Sm >= max(0, S_slit^* - Re h)` (`K.4(2)`, `isl:eq-H17`): for every
`u >= 0` there is a radius `rho > 0` with
`-u log rho + max_theta Re P(rho e^{i theta}) - f_x(u) - Re h <= Sm(v)`, where
`f_x(u) = 4 pi (sqrt(x^2 + Delta + u/2) - sqrt(x^2 + Delta))`, `x = x(v; A)`. -/
def IsSlitMajCauchy (F : Fam) (κ Δ : ℝ) (Sm : ℝ → ℝ) : Prop :=
  ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Sm v ∧ ∀ u : ℝ, 0 ≤ u → ∃ ρ : ℝ, 0 < ρ ∧ ∀ θ : ℝ,
    -u * Real.log ρ + (F.slitP v ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re -
      4 * π * (√(slitX (AOf κ Δ) v ^ 2 + Δ + u / 2) - √(slitX (AOf κ Δ) v ^ 2 + Δ)) -
      (F.slitH v).re ≤ Sm v

/-- `phi_3(zeta) = (zeta/(zeta + 0.15))^3` (`delta_phi = 0.15`, `isl:eq-H3`). -/
noncomputable def phi3 (ζ : ℂ) : ℂ := (ζ / (ζ + 15 / 100)) ^ 3

/-- The coefficient `g_r(zeta) = sigma phi_3(zeta) p_r(tau(zeta))` of `isl:eq-H3`,
`p_r(tau) = sum_{k <= d} coef r k tau^k`. -/
noncomputable def polyG (d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) (ζ : ℂ) (r : ℕ) : ℂ :=
  σ * phi3 ζ * ∑ k ∈ Finset.range (d + 1), (coef r k : ℂ) * tauC ζ ^ k

/-- The polynomial symbol `sum_{r=1}^K g_r(zeta) q^r` of `isl:eq-H3` as a total symbol family
(`sigma = Delta` if `isDelta`, else `1`; `h = 0`; `W = sum_r |g_r|`). -/
noncomputable def polyFam (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) (Δ : ℝ) : Fam where
  slitP v q := ∑ r ∈ Finset.range K,
    polyG d coef (if isDelta then Δ else 1) (-Complex.I * v) (r + 1) * q ^ (r + 1)
  slitH _ := 0
  edgeP s q := ∑ r ∈ Finset.range K,
    polyG d coef (if isDelta then Δ else 1) (-Complex.I / s) (r + 1) * q ^ (r + 1)
  edgeH _ := 0
  edgeW s := ∑ r ∈ Finset.range K,
    ‖polyG d coef (if isDelta then Δ else 1) (-Complex.I / s) (r + 1)‖

/-! ### The enclosure fields -/

/-- The computer-assisted enclosures of Paper II (`spinnotes:K4`, `spinnotes:K4a`), one field per
item.  This structure is a hypothesis, not checked in Lean: each field is certified by the program
named below, all in `CFT/modular_bootstrap/code/` of the QIprojects repository.  Notation:
`delta = kappa_* - kappa in [0, 1e-4]`.

* `k1_pos`: K.1 hypothesis certified in K.4(1): `Re e_a > 0` on the slit and the strip edge, with
  `Re e_a(-iv) >= c_e / x_0(v)^2` for `x_0 >= 6` and `Re e_a(-i/s) >= c_e' / u_0(s)^2` for
  `u_0 >= 10` (exact rational whole-slit and Arb edge;
  `certify_spinning_integer_small_delta.py`, Checks 2-3).  The field makes no assertion at the edge
  limit `s = 0` (`zeta = infinity`).
* `k1_edge`, box `0 < Delta <= 5e-5`, `delta <= Delta`: K.4(1) edge saddle excess, the nonnegative
  clamped excess `(E_eff - Delta Re h_4 + Delta r_*)_+` has `(2/pi) int_0^1 ... ds <= 3.73 Delta^2`
  (`D_e < 3.73`; Arb; Check 3).
* `k1_slit`, same box: the whole-slit trial-radius envelope has
  `(2/pi) int_0^1 T_{A,Delta}(v) v^{-2} dv <= 10.94 Delta^2` (`D_s < 10.94`; exact rational;
  Check 2, `verify_spinning_integer_finite_slit.py`, `verify_spinning_integer_slit_tail.py`).
  With `k4a_quad` they give `12 C_1^new <= -c_{1,P4} Delta^2`, `c_{1,P4} > 40`
  (`D_tot < 14.67`).
* `k2_slit`, `k2_edge`, `k2_wiener`, `kappa = kappa_*`, box `5e-5 <= Delta <= 0.0038`, unregularised
  `P_{4,0}`: `(2/pi) int S v^{-2} < 13.2 Delta^2`, `(2/pi) int (E + Delta r_*) < 8.4 Delta^2 +
  0.00165 Delta`, `(2/pi) int W(-i/s) tanh(pi u_0(s)) ds < 70`
  (`verify_spinning_integer_pf_unregularized.py`, exact rational).
* `k3_cover`, box `0.0038 <= Delta <= 0.072`, `kappa = kappa_*`: a finite cover by boxes with
  polynomial symbols of the family `sigma phi_3(zeta) p_r(tau(zeta))` of `isl:eq-H3`
  (`delta_phi = 0.15`, `h = 0`), strict tip margin `12 C_1^eff <= -c_box`, `c_box >= 8.3e-6`, and the
  `W_abs` bounds.  The symbols are fixed in `certify_spinning_integer_exact_slope.py` (twenty
  boxes, Arb); the field states the existence of such a cover (`M4b, M3, M2, M1`).  The pointwise
  edge amplitude `W_abs(Delta)` is `sup_s sum_r |g_r(-i/s)|` of the total symbol.
* `k4a_quad`, `k4a_far`: K.4a(1) `f_{kappa_*}'' < -117.6` on `[0, 0.004]`; K.4a(2)
  `12 C_1^orig(b_t(kappa, Delta), Delta) < 0` on `Delta in [0.072, kappa/2)`, `< -0.30` where
  `b_t <= 0.08`, `< -0.005` at `(kappa_*, 0.072)`, slope `< -1/2` where `b_t >= 0.08`
  (`verify_spinning_integer_k4_exact_checks.py`, exact rational). -/
structure SpinZEnclosures where
  k1_pos :
    (∀ v ∈ Ico (0 : ℝ) 1,
        0 < (eaOf (-Complex.I * v) (slitFStar v)).re) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ v ∈ Ico (0 : ℝ) 1, 6 ≤ slitX 1 v →
        c / slitX 1 v ^ 2 ≤ (eaOf (-Complex.I * v) (slitFStar v)).re) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, 0 < (eaOf (-Complex.I / s) (edgeFStar s)).re) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ s ∈ Ioo (0 : ℝ) 1, 10 ≤ edgeU0 s →
        c / edgeU0 s ^ 2 ≤ (eaOf (-Complex.I / s) (edgeFStar s)).re)
  k1_edge :
    ∀ κ ∈ Icc (kappaStar - 1 / 10000) kappaStar, ∀ Δ : ℝ, 0 < Δ → kappaStar - κ ≤ Δ →
      Δ ≤ 1 / 20000 → ∃ Em : ℝ → ℝ, IsEdgeMaj (p4Fam Δ) κ Δ Em ∧
        IntervalIntegrable (fun s => max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s))
          volume 0 1 ∧
        2 / π * ∫ s in (0 : ℝ)..1,
            max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) ≤ 373 / 100 * Δ ^ 2
  k1_slit :
    ∀ κ ∈ Icc (kappaStar - 1 / 10000) kappaStar, ∀ Δ : ℝ, 0 < Δ → kappaStar - κ ≤ Δ →
      Δ ≤ 1 / 20000 → ∃ Tm : ℝ → ℝ, IsSlitMajTrial (p4Fam Δ) κ Δ Tm ∧
        IntervalIntegrable (fun v => Tm v / v ^ 2) volume 0 1 ∧
        2 / π * ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 ≤ 1094 / 100 * Δ ^ 2
  k2_slit :
    ∀ Δ : ℝ, 1 / 20000 ≤ Δ → Δ ≤ 38 / 10000 → ∃ Sm : ℝ → ℝ,
      IsSlitMajCauchy (p40Fam Δ) kappaStar Δ Sm ∧
        IntervalIntegrable (fun v => Sm v / v ^ 2) volume 0 1 ∧
        2 / π * ∫ v in (0 : ℝ)..1, Sm v / v ^ 2 < 132 / 10 * Δ ^ 2
  k2_edge :
    ∀ Δ : ℝ, 1 / 20000 ≤ Δ → Δ ≤ 38 / 10000 → ∃ Em : ℝ → ℝ,
      IsEdgeMaj (p40Fam Δ) kappaStar Δ Em ∧
        IntervalIntegrable (edgeG (p40Fam Δ) Em (fun s => Δ * rStar (edgeU0 s))) volume 0 1 ∧
        2 / π * ∫ s in (0 : ℝ)..1, edgeG (p40Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s <
          84 / 10 * Δ ^ 2 + 165 / 100000 * Δ
  k2_wiener :
    ∀ Δ : ℝ, 1 / 20000 ≤ Δ → Δ ≤ 38 / 10000 →
      IntervalIntegrable (fun s => (p40Fam Δ).edgeW s / Δ * Real.tanh (π * edgeU0 s)) volume 0 1 ∧
      2 / π * ∫ s in (0 : ℝ)..1, (p40Fam Δ).edgeW s / Δ * Real.tanh (π * edgeU0 s) < 70
  k3_cover :
    ∃ (n : ℕ) (lo hi : Fin n → ℝ) (K d : ℕ) (coef : Fin n → ℕ → ℕ → ℝ) (isDelta : Fin n → Bool)
      (cbox : ℝ), 83 / 10000000 ≤ cbox ∧
      (∀ Δ ∈ Icc (38 / 10000 : ℝ) (72 / 1000), ∃ i, lo i ≤ Δ ∧ Δ ≤ hi i) ∧
      ∀ i, ∀ Δ ∈ Icc (lo i) (hi i), Δ ∈ Icc (38 / 10000 : ℝ) (72 / 1000) →
        ∃ Em Sm : ℝ → ℝ,
          IsEdgeMaj (polyFam K d (coef i) (isDelta i) Δ) kappaStar Δ Em ∧
          IsSlitMajCauchy (polyFam K d (coef i) (isDelta i) Δ) kappaStar Δ Sm ∧
          IntervalIntegrable (edgeG (polyFam K d (coef i) (isDelta i) Δ) Em (fun _ => 0)) volume 0 1 ∧
          IntervalIntegrable (fun v => Sm v / v ^ 2) volume 0 1 ∧
          szF12 kappaStar Δ +
              2 / π * (∫ s in (0 : ℝ)..1, edgeG (polyFam K d (coef i) (isDelta i) Δ) Em (fun _ => 0) s) +
              2 / π * (∫ v in (0 : ℝ)..1, Sm v / v ^ 2) ≤ -cbox ∧
          (∀ s ∈ Ioo (0 : ℝ) 1,
            (polyFam K d (coef i) (isDelta i) Δ).edgeW s ≤
                (if Δ ≤ 125 / 10000 then 925 / 1000 else 76 / 100) ∧
            (polyFam K d (coef i) (isDelta i) Δ).edgeW s ≤
                (if Δ ≤ 125 / 10000 then 925 / 100 else 58 / 10) * √Δ)
  k4a_quad : ∀ Δ ∈ Icc (0 : ℝ) (4 / 1000), iteratedDeriv 2 (szF12 kappaStar) Δ < -(1176 / 10)
  k4a_far :
    (∀ κ ∈ Icc (kappaStar - 1 / 10000) kappaStar, ∀ Δ : ℝ, 72 / 1000 ≤ Δ → Δ < κ / 2 →
        szF12 κ Δ < 0 ∧ (btOf κ Δ ≤ 8 / 100 → szF12 κ Δ < -(3 / 10)) ∧
        (8 / 100 ≤ btOf κ Δ → deriv (szF12 κ) Δ < -(1 / 2))) ∧
    szF12 kappaStar (72 / 1000) < -(5 / 1000)

/-! ### The auxiliary-measure endpoint bounds -/

/-- `d_0(b) = 4 pi (b + l_m)`, `l_m = sqrt(kappa_m / 2 - b^2)`, `kappa_m = kappa_* - 1e-4`
(auxiliary measure, `eq:K-aux`). -/
noncomputable def auxD0 (b : ℝ) : ℝ := 4 * π * (b + √((kappaStar - 1 / 10000) / 2 - b ^ 2))

/-- `d_2(b) = 2 (1 + b/l_+)`, `l_+ = sqrt(kappa_*/2 - b^2)`. -/
noncomputable def auxD2 (b : ℝ) : ℝ := 2 * (1 + b / √(kappaStar / 2 - b ^ 2))

/-- The Poisson integral `P_b(xi) = (2/pi)[d_0 t + d_2 xi (1 - xi t)]`, `t = arctan(1/xi)`
(`eq:K-aux2`), with `P_b(0) = d_0`. -/
noncomputable def auxPoisson (b ξ : ℝ) : ℝ :=
  if ξ = 0 then auxD0 b
  else 2 / π * (auxD0 b * Real.arctan (1 / ξ) + auxD2 b * ξ * (1 - ξ * Real.arctan (1 / ξ)))

/-- `X_-(b) = sqrt(sinh^2(pi b) + sin^2 theta)/cos theta`, `theta = pi/sqrt 60`. -/
noncomputable def auxXMinus (b : ℝ) : ℝ :=
  √(Real.sinh (π * b) ^ 2 + Real.sin (π / √60) ^ 2) / Real.cos (π / √60)

/-- The sixteen endpoint bounds `eq:K-aux3` of the auxiliary-measure estimate of Section K
(exact rational / elementary-function certificate `verify_spinning_integer_aux_analytic.py`, eight
intervals of `b in [0, xi_*]`), stated for every `b in [0, xi_*]`:
`d_0(b) > 2 pi kappa_* + 2 gamma + 1` and `P_b(X_pm(b)) > 2 pi e_{max,pm}(b) + 2 gamma + 1/20`
with `X_+ = sinh(pi b)`, `e_{max,+} = kappa_*`, `e_{max,-} = kappa_* - 4 b^2`.
This structure is a hypothesis, not checked in Lean, and is separate from `SpinZEnclosures`: it
is the computer-assisted check that Part L consumes for the signed reference margin `eq:K-aux`
(`verify_spinning_integer_aux_analytic.py` in `CFT/modular_bootstrap/code/`), kept apart so that
the dependence of each headline is explicit. -/
structure SpinZAuxEnclosure : Prop where
  aux_d0 : ∀ b ∈ Icc (0 : ℝ) xiStar, 2 * π * kappaStar + 2 * gammaK + 1 < auxD0 b
  aux_plus : ∀ b ∈ Icc (0 : ℝ) xiStar,
    2 * π * kappaStar + 2 * gammaK + 1 / 20 < auxPoisson b (Real.sinh (π * b))
  aux_minus : ∀ b ∈ Icc (0 : ℝ) xiStar,
    2 * π * (kappaStar - 4 * b ^ 2) + 2 * gammaK + 1 / 20 < auxPoisson b (auxXMinus b)

end FormalResearch.ModularBootstrap.Spin.SpinZ
