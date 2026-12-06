# SPIN-Z route 2.2: design of the Poincare / Kloosterman / signed-Liouville / Narain layer

**Status:** the targets of this design are all proved (the `done` / `open` tags below are those of the run that wrote each row). The current status and module map are in `SPINZ_PARTL_PLAN.md`.

Written in SPIN-Z run 6.  Sources: `CFT/modular_bootstrap/paper/spinning_integer_{poincare,liouville,multipliers}.tex`
(`isl:F0`, `isl:F1`, `isl:I2`, `spinnotes:L0a`, `L0b`, `L1`, `L2`, `L3`, `isl:H1`).  Sizes: S < 100 lines, M 100-400, L 400-1500, XL > 1500 (Lean lines, rough).
Legend as in `SPINZ_ROUTE.md` (EX = already in Lean, ENC = assumed enclosure, NEW = to prove).

## 0. Main structural finding: split the layer into Part A (explicit estimates) and Part B (identification)

Every *estimate* the lower bound consumes (`eq:F9`-`F11`, `eq:L6`, `eq:L7`, `eq:L11`, `eq:L12`, `eq:L16`-`eq:L18`, `eq:H13`, `eq:H15`, `eq:H18`, `eq:L0b`,
`L.0b`(2)) is a statement about the **explicit** densities `rho^{(8,N,M,c)}_{b,j}(E,J)` of `eq:L4` (a finite Kloosterman combination of chiral cosines),
`nu_V` (`eq:L10`), `B_eff` (a Narain measure) and `sigma_err`.  None of them uses that these densities are the spectral coefficients of a Poincare series.
The Poincare series enters **only** through the *pairing identity* `eq:L3` (`H^{(8,N,M)}_{Phi,j}(b) = -sum_J int Phi rho dE`) and its consequence
`int Phi d mu_ref = -Phi_vac` (`L.2`(3), `L.0b`(3)).  So:

* **Part A** (no modular group, no `UpperHalfPlane`): chiral kernel `cos(sqrt z)`, Kloosterman sums as a *definition*, the densities `rho^{(c)}` *defined* by `eq:L4`,
  the measures `nu_V`, `B_eff`, `sigma_err`, and all bounds.  Gates `2.1c` (trace inequality), `2.1d` (strip holomorphy), `eq:H13`, `eq:H15`, `eq:H18`, `L.3`.
* **Part B** (identification): `F_ref` as a `PSL(2,Z)`-invariant series, its Fourier-Laplace expansion with exactly the Part A densities, continuation to independent
  `(beta_L, beta_R)`, and the pairing `int Phi d mu_ref = -Phi_vac` on `L_odd`.  Gates only `2.1e` and the exact half-mass inequality `eq:L13`.

Consequently `2.1b` (`L_odd` density) and `2.1d` (`L.0b`(2)) are **independent of 2.2** (the route file lists them behind it): `L.0b`(2) uses only `Phi-hat = -Phi`
(`SpinTestClass.fourier_odd`), the kernel bound `eq:F9` and Morera; `L.0a`(2) uses `spinDV` and Lemma FW-A.  Work order: Part A first, Part B last.

## 1. What exists

Mathlib (checked in the worktree): `UpperHalfPlane`, `ModularGroup.S/T`, `UpperHalfPlane.im_smul_eq_div_normSq`
(`Im(g z) = Im z / |cz+d|^2`); `EisensteinSeries.gammaSet N r a` (pairs with prescribed gcd), `gammaSet 1 1 0` = coprime pairs
(`mem_gammaSet_one`), `gammaSetEquiv gamma` (right action of `SL(2,Z)` on bottom rows, `vecMul_SL2_mem_gammaSet`), `eisSummand`, **`summable_norm_eisSummand`**
(`|cz+d|^{-k}` summable over all pairs, `k >= 3`: exactly the weight `3` that the paper's "nonidentity cosets are `O(y^{3/2}|c tau + d|^{-3})`" needs);
`jacobiTheta`, `jacobiTheta_S_smul`, `jacobiTheta₂_functional_equation` (one-variable theta only); `GaussSum`; `hasSum_zeta_two` (`sum c^{-2} = pi^2/6`, for
`sum_{c>=2} c^{-2} = pi^2/6 - 1`); `fourierIntegral_gaussian` (Gaussian cosine transform: the chiral Laplace identity); `Integrable.fourierInv_fourier_eq` (Fourier inversion);
`Real.tsum_eq_tsum_fourierIntegral` (1-D Poisson summation); `IsAddFundamentalDomain.integral_eq_tsum` (unfolding).
**Not in Mathlib:** Poincare series, `Gamma_infty \ SL(2,Z)` cosets, Kloosterman sums (no Weil bound; **none is needed**: the paper uses only `|S(m,J;c)| <= c` and, for `c | N`,
`S(m + N k, J; c) = S(m,J;c)`), Narain / lattice theta functions, two-variable holomorphic uniqueness on a totally real slice.

Repository: `SpinCrossingMeasureOn` and `spinThermalX` (`Spin/SpinDDefs`, `Spin/Defs`: the `(beta_L, beta_R)` crossing equation), `SpinTestClass` (`fourier_odd`, `int_M2`), `spinM2`, `spinPhiVac`,
`spinV1`, `SpinCertifiedClass` (the Laguerre / `hMaj` span, `Spin/Defs`), `spinEvalWider` (continuation of tests to the bistrip), `lagPsi`; Lemma FW-A
(`Crossing/MehlerOddMoment`: `lemma_fwA_part1/2/3_unconditional`), `spinDV` (`sd:V`, `Spin/SpinD3V`), `spinS21`-`spinS24` (Gaussian-smoothing, `S2.4`), `Bessel/`, `Upper/Hankel/*`
(Hankel kernels; not the inverse Laplace transform of `z^{-1/2} e^{-A/z}`).  None of Poincare / Kloosterman / Narain exists.

## 2. Minimal definitions

| id | definition | where | notes |
|---|---|---|---|
| D1 | `cosSqrt (z : C) : C := sum_n (-1)^n z^n/(2n)!` (entire, `= cos w` for `w^2 = z`), `chiC c A t := cosSqrt ((4 pi/c)^2 A t)` (`C_c(A,t) = cos((4pi/c) sqrt(A t))`) | generic leaf `FormalResearch/ModularBootstrap/Spin/SpinZChiralKernel` | analytic in `A`; no branch issues |
| D2 | chiral shift `chiK c N A t := chiC c A t - chiC c (A+N) t` (`K_N^{(c)}(w;u)` with `A = 2 a w^2`, `t = u/2`) | same | |
| D3 | Kloosterman `kloo (m J : Z) (c : N) : C := sum_{d : (ZMod c)^x} stdAddChar-exponential (m * d^{-1} + J * d)/c` | generic `FormalResearch/NumberTheory/KloostermanSum` (or Spin leaf) | via `ZMod.stdAddChar`; `norm_kloo_le : ||kloo|| <= c`; `kloo_shift_of_dvd` |
| D4 | density `rhoC a N M c j b E J` of `eq:L4` (sum over `eps_L, eps_R`, `Delta^{(c,N,M)}_{eps_L,eps_R}`); `rho8 = sum_c`; chiral parameters `t_L^* = 2ab^2 + j`, `t_R^* = 2ab^2` complex for complex `b` | `Spin/SpinZKloosterman` | the `c`-sum defined by `tsum`; summability is `eq:F10/F11` |
| D5 | `H8 Phi N M j b := [(1-S_L^N)(1-S_R^N)(1-S_L^M S_R^M) Phi](t_L^*, t_R^*)` via `spinEvalWider` (continuation to complex arguments); `H^{(8)} = H8 .. 1 1` | `Spin/SpinZH8` | `eq:L2` / `eq:F3` |
| D6 | `D_a(u) = cosh(2 pi sqrt(a u)) - cosh(2 pi sqrt((a-2)u))`, `rhoV` (`eq:L10`), `nuV` | `Spin/SpinZVirasoro` | `spinV1`-style; `D_0(u) = 2 sin^2(pi sqrt(2u))` |
| D7 | Narain theta `Theta R tau := sum_{(m,w) in Z^2} q^{p_L^2/2} qbar^{p_R^2/2}`, `p_{L,R} = (m/R +- w R)/sqrt 2`, `g_sing R` (`eq:L8`), `B` as the measure `2 Lambda_a int g_sing(R) (sum_{m,w} delta_{(p_L^2/2, p_R^2/2)}) dR`, `B_eff` | `Spin/SpinZNarain` | `t_L = p_L^2/2 >= 0`, `t_L - t_R = m w` (integer spin) |
| D8 | `sigma_err := sigma_{>=2} - delta_{(1,1)}` (signed measure with density `rho_{sigma,>=2}`), `mu_ref` | `Spin/SpinZReference` | needs the `c >= 2` density of `P[f_vac^{(a)} - f_vac^{(0)}]` (a *common-shift* version of D4, `isl:eq-F20`) |
| D9 (Part B only) | `psiSeed`, `poincareSum`: sum over coprime `(c,d)`, `c >= 1`, of `seed(gamma_{c,d,a'} tau)` with `gamma tau = a'/c - 1/(c(c tau + d))` (any `a'` with `a' d == 1 mod c`; value independent of `a'` by `T`-periodicity of the seed) | generic `FormalResearch/ModularBootstrap/Poincare/*` | avoids the coset quotient: index by `gammaSet 1 1 0` |

## 3. Statements in dependency order

**Generic modules (reusable, outside SpinZ)**

| id | statement | TeX | size | note |
|---|---|---|---|---|
| G1 | `cosSqrt` entire (continuity done, `cosSqrt_sq`; holomorphy open); `cosSqrt (w^2) = cos w`; `chiC` entire in `A`, even/real structure; derivative bound `|(cosSqrt)'(z)| <= (1/2) e^{|Im sqrt z|}` (from `sin x / x = int_0^1 cos(s x) ds`) | `isl:F1`(2) proof | M | **first Lean target** (see section 5) |
| G2 | **done for `eq:F9`** (`norm_chiC_sub_le`); open: `eq:F-common`: `|chiK c N w u| <= min(2, 4 pi^2 N u/c^2) e^{4 pi sqrt a |Im w| sqrt u/c}`; `eq:F-common` (`Delta^{(c,N,M)}` bound with `Z`) | `isl:eq-F9`, `eq-F-common` | M | uses G1 and the monotonicity of `|Im sqrt(z+v)|` in `v >= 0` |
| G3 (**done**, run 7) | Kloosterman: `norm_kloo_le`, `kloo_shift_of_dvd` (`c | N` => `S(j + N k, J; c) = S(j,J;c)`), `kloo_symm` | `isl:F1`, `L1`(1) | S | no Weil bound |
| G4 | **done for `c = 1`** (`integral_Ioi_chiC_laplace`): chiral Laplace identity `int_0^infty sqrt(2/t) C_c(A,t) e^{-2 pi p t} dt = p^{-1/2} e^{-2 pi A/(c^2 p)}`, `Re p > 0`, `A in C` | `F1` proof | M | Gaussian cosine transform (`fourierIntegral_gaussian`) + identity theorem in `A` |
| G5 | Poincare machinery: coset parametrisation by `gammaSet 1 1 0`, `Im(gamma tau) = y/|c tau + d|^2`, `poincareSum` well defined and `Gamma`-invariant under absolute convergence (right translation by `gammaSetEquiv`), absolute convergence from `summable_norm_eisSummand` (weight 3) and the seed bound `|seed(tau')| <= C y'^{3/2}` | `F1`(1) first part | M-L | D9 |
| G6 | grouping by `c`, `d_0 mod c`, `d = d_0 + c n`; unfolding of the `n`-sum in the `J`-th Fourier coefficient (`IsAddFundamentalDomain.integral_eq_tsum`) | `F1`(1) proof | M | |
| G7 | Fourier-Laplace expansion (identification): the `J`-th coefficient of `sum_c` equals `sqrt y int e^{-2 pi y E} rho^{(c)}(E,J) dE`; needs G4, a convolution/Fourier-inversion step selecting `t_L - t_R = J` (Jacobian `2 dE/sqrt(E^2-J^2)`), `O(E)` threshold vanishing | `F1`(1) proof, `eq:L4` | **XL** | the hardest single item; first check that (3) cannot bypass it (section 4) |

**SpinZ Part A (explicit estimates)**

| id | statement | TeX | size | after |
|---|---|---|---|---|
| A1 (**done**, run 7) | `eq:F10`, `eq:F11` (`c = 1` bound; `c >= 2` sum with `pi^2/6 - 1`); `eq:L5` factorisation for `c | N`; `eq:L6`, `eq:L7` | `F1`(2), `L1`(1) | M | D3, D4, G2, G3 |
| A2 (**done**, run 7) | `D_a` two-sided bound `c_6 a^{-1/2} min(1,u) e^{2 pi sqrt(a u)} <= D_a(u) <= 4 pi^2 u e^{..}` and positivity of `rhoV`, `rhoV >= D_a D_a/sqrt` on `max(t_L,t_R) >= 1` | `I2`(1), `L2`(1) | S-M | D6 |
| A3 (**done**, run 8) | `eq:F20` common-shift `c >= 2` tail bound; `rho_{sigma,>=2}` density (`SpinZDensitySigma`) | `I2`(2) | M | A1 |
| A4 (**done**, runs 7-9: interval disjointness, `g_sing`, fibre densities, `eq:L14`, `eq:L15`, `(1,0)` fibre; run 9: `Theta_R(i) <= 14(R+1/R)`, `int g = 1`, `C_sing < inf`, the measure `B`, `B_eff >= B/2`, thermal integral, fibre domination `exists_narainDominates`; open: absolute continuity of the energy marginals of `B`, not needed for the bounds) | Narain weights: disjointness of the intervals `(sqrt(2J) -+ r_J)`, `C_sing < inf`, `B_eff >= B/2`, thermal integral bound, lower bounds `eq:L14`, `eq:L15`, `(1,0)`-fibre bound | `L2`(1)-(2) | M-L | D7 |
| A5 (**done**, runs 8-9: `eq:L12`, `eq:L11` both lines for `a >= 100`, `SpinZDominance*`, explicit `a_0 = 100`; `(2/7,5/7)` AM-GM replaced by a threshold) | dominance `eq:L11`, `eq:L12` (the margin `e^{-gamma a}` in the two regimes `Y <= gamma a`, `Y >= gamma a`, weighted AM-GM `(2/7,5/7)`) | `L2`(2) | L | A1-A4 |
| A6 | `L.0b`(2): `sup_{|Im b| <= 1/2} |H8 Phi N M j b| <= C_a N^2 M2[Phi]`, holomorphy on the strip, evenness, strip continuity (Morera + dominated convergence from `Phi-hat = -Phi` and G2) | `L0b`(2) | M | G2, D5 (independent of Part B) |
| A7 | `L.0a`(2): `M_2`-density of `L_odd` in `Abar` (Hahn-Banach, `A_r Phi in closure(L_odd)`, FW-A, `spinDV`) | `L0a`(2) | M | EX: FW-A, `spinDV`; needs `(Abar, M_2)^*` representation |
| A8 (**open**, analysed in run 10: needs `nu_V` as a measure, the Narain sum `sum e^{-alpha sqrt(2E)} <= C (1+R)(1+1/R)`, the Schwartz `phi_R`; see `SPINZ_ROUTE.md` 2.1c) | `L.0b`(1): `M[Phi] <= C_a M2[Phi]` (Gaussian smoothing decomposition `Phi = Phi *_{r_L} phi_R + E_R`, shell summation, `B_eff` part through `eq:L0c`) | `L0b`(1) | L | A4, `spinS21`, `spinS23`, `spinS24` |
| A9 | `L.3`(1)-(3): pointwise bound `eq:L16` (Poisson-Jensen on the translated slit, `eq:L19`-`eq:L21`, `m(delta)`), `eq:L17`, `eq:L18` with the enclosure constants `0.83 > 0.80` | `L3` | L | A5, A6, A8, `Spin/SpinS4_4_2_PJ` |
| A10 (`eq:H8`, `eq:H9`, `eq:H13` **done**, runs 6-7, 10: `SpinZEqH13`; open: `eq:H15`, `eq:H18`, which need the `N`-step series Bromwich identities, `nu_V` as a measure, `eq:F29`, and the pairing `eq:H6` = Part B) | `isl:H1` estimates: `eq:H8`/`eq:H9` (Bromwich), `eq:H13` (cases A/B), `eq:H15`, `eq:H18` | `isl:H1` | L | A1, A5, G2 (run 6 starts here) |

**SpinZ Part B (identification; last)**

| id | statement | TeX | size | after |
|---|---|---|---|---|
| B1 | `F_ref` of `eq:L9` is `PSL(2,Z)`-invariant (Poincare part G5; Narain part: `Theta_R(-1/tau) = |tau| Theta_R(tau)` by double Poisson summation with the phase `e^{2 pi i m w x}`, `T`-invariance from `m w in Z`) | `L2` | L | G5, D7 |
| B2 | spectral expansion of `F_ref`: `mu_ref = nu_V + B_eff + sigma_err` as a sum of the G7 expansion and the Narain expansion | `L2`(1) | M (given G7) | G7, A4 |
| B3 | continuation to independent `(beta_L, beta_R)`: absolute convergence for `Re beta_i > 0` (Part A bounds `eq:L4`, `eq-F-common`) plus uniqueness of a holomorphic function of two variables vanishing on the totally real slice `beta_R = conj(beta_L)` | `F1`(3) proof | M-L | A1; **no two-variable identity theorem in Mathlib**: prove via Wirtinger derivatives or restrict to real `beta_L = beta_R` + one-variable identity in each variable after fixing the Fourier mode (cheaper alternative: analytic in `beta_L` for fixed real `beta_R`, then in `beta_R`) |
| B4 | pairing `eq:L3` on finite odd Laguerre sums (Cayley coefficients of the crossing equation `spinThermalX`, `sd:eCauchy`) and `int Phi d mu_ref = -Phi_vac` on `L_odd` (`Z(beta) = (beta_L beta_R)^{-1/2} Z(1/beta)` is `SpinCrossingMeasureOn.crossing` for `mu_ref`) | `F1`(3), `L2`(3) | M | B2, B3 |
| B5 | extension to `Abar` by `M_2`-continuity: both sides of `eq:L3` continuous (A6, A8, A5) from the dense `L_odd` (A7); `eq:L13` | `L0b`(3), `L2`(3) | M | A5-A8, B4 |

## 3a. Recommended proofs of G7 and B3 (external review 2026-12-02, checked; now in the TeX proof of F.1)

* **G7 as convolution + one-dimensional Fourier inversion.** At fixed `y > 0` and denominator `c`, with
  `k_A(t) = 1_{t>0} sqrt(2/t) C_c(A,t) exp(-2 pi y t)`, form the common-shift difference *before* convolving:
  `h = (k_A - k_{A+M}) * reflect(k_B) + k_{A+M} * reflect(k_B - k_{B+M})`. Each difference is `O(t^{1/2})` at 0, bounded and `L^1`; the other
  factor is `L^1`; so `h` is continuous and `L^1`, and its transform is `O((1+|u|)^{-2})` (chiral transform `O((1+|u|)^{-1/2})`, difference
  `O((1+|u|)^{-3/2})` from `exp(-2 pi M/(c^2 p)) - 1 = O(1/|p|)`). Then `Integrable.fourierInv_fourier_eq` at each `J` (continuity of `h`), and
  `E = t_L + t_R` gives `2 dE / sqrt(E^2 - J^2)`. Never invert the unshifted products separately (divergence at `J = 0`). Works for complex chiral
  parameters and any real `M > 0` (consumed by `isl:eq-F20` with `M = a/2 - m`); only `N` must be integral. Build one chiral coefficient lemma
  independent of the modular group (reuse `integral_chiC_sq_gaussian`, `norm_chiC_sub_le`); G6 is then grouping `d = d_0 + c n` and summing
  Kloosterman phases. Index the modular sum by primitive bottom rows modulo sign (`c = 0` identity, `c > 0` the rest; `gammaSetEquiv`,
  `summable_norm_eisSummand`), avoiding a coset quotient.
* **B3 by two one-variable identity theorems.** With `H` the crossing-identity difference and `K(z,w) = H(z - i w, z + i w)` on `Re z > |Im w|`:
  `K(., x)` vanishes on `z > 0` hence on `Re z > 0`; then `K(z, .)` vanishes on the real axis hence on the strip `|Im w| < Re z`; the linear map
  is invertible onto `Re beta_L, Re beta_R > 0`. Needs holomorphy only along these affine lines (from the Fourier-Laplace series). Supersedes the
  "Wirtinger / real diagonal" alternatives in the B3 row (the real diagonal alone is not enough).
* **Other leaves:** `cos sqrt` entire via the power series; `eq:F-common` via `sin z / z = int_0^1 cos(s z) ds` and monotonicity of `|Im sqrt(z+v)|`
  (reuse `norm_chiC_sub_le`). For F.3 and K4 small-`Delta`: `(1 - X/sqrt(X^2+Delta))/Delta = 1/[sqrt(X^2+Delta)(sqrt(X^2+Delta)+X)] <= 1/(2X^2)` with
  `szX_ge` is a single dominator; the Poisson identity with `szD0` stays separate. The log-growth K-aux datum needs its own integrable-boundary
  Poisson extension with a growth/uniqueness condition (truncation alone does not identify the interior function). Keep L.8 (lower transfer)
  separate from L.8a (equality/rigidity).

## 4. Risks and alternatives

* **G7 / B1-B4 is the dominant cost.**  An alternative for B4 that avoids the Fourier-Laplace expansion is to *construct* the crossing measure differently: define `mu_ref` directly by its
  density (D4-D8) and verify the thermal equation by a *double Poisson summation on the explicit chiral kernels* (the S-transformation of the Kloosterman-Poincare sum is the Selberg-Kloosterman
  structure; this is longer, not shorter).  Recommendation: do G7 once, in the form "Fourier coefficient of a `T`-periodic function = Laplace transform", with absolute-convergence hypotheses
  supplied by `eq:F10`/`F11`; the `c`-sum is then summed with `summable_norm_eisSummand`.
* The pairing identity can be proved *first for the single coset sum with `c = 1`* (`seed(-1/tau')` only) to validate the D4 normalisations (`2/(c sqrt(E^2-J^2))`, the phase conventions of `S`) against
  `verify_spinning_integer_liouville.py` before the full theorem; a wrong normalisation is the most likely silent failure and costs only a numerical check.
* TeX points to watch (no error found; to confirm in Lean): (i) `eq:L4` uses `S(j + N(eps_L - eps_R), J; c)` while the proof sketch of `F1`(1) says the phase is `e^{2 pi i (j + N(eps_L-eps_R)) bar d_0/c}`; consistent, but the *sign convention of the dual `d`* must be fixed once; (ii) `eq:F-common` is stated for general `(N, M)` but its proof sums chiral shifts `sum 8 pi^2 M t_i/c^2`; the constant `8 pi^2 M E/c^2` comes from `t_L + t_R = E`, fine; (iii) `eq:F11` constant `64 pi^2 (pi^2/6 - 1)` versus `eq:F20` constant `32 pi^2 (...)` with `a E` instead of `E`: different statements, both consistent with their proofs.
* Computer-assisted constants: none in this layer (`0.83 > 0.80` in `L.3`(3) and `1.958` are analytic: `arsinh 1`, `gamma = (3/8) log 12`, `pi` enclosures, elementary).

## 5. Plan

1. **Generic leaf (run 6, done):** `SpinZChiralKernel` (`chiC` = D1 without the series, `eq:F9` = the `c = 1` case of G2 with `chiC c`, general `c > 0` included), `SpinZChiralLaplace` (G4 in the form `tau = r^2`, `chiC 1` only; `c > 1` is the same with `A -> A/c^2`), `SpinZBromwichChiral`, `SpinZBromwichSeries` (A10: `eq:H20`, `eq:H8`).  Not done: `cosSqrt` is only used internally for continuity (`SpinZBromwichChiral`); entire-ness in `A` (G1) is open and is needed for holomorphy in `w`.
2. Run 7 (**done: G3, D3, D4, A1, A2, first claim of A4**; see `SPINZ_ROUTE.md` 2.2): G3 `NumberTheory/Kloosterman`; D3-D4 `SpinZDensity` (`rhoC`); A1 `eq:F-common`, `eq:L5`, `eq:L6`, `eq:F10`, `eq:F11`, `eq:L7`; A2 `SpinZVirasoroD` (including `rhoV` positivity and `rho_V >= D_a D_a/sqrt`); A4 interval disjointness `SpinZNarainIntervals`.  Run 8: A3, A4 (weights and fibre floors), A5 low-`Y` regime. Run 9: measure-level A4, A5 high-`Y` regime and `c = 1`; left: A6-A10.
3. Run 10 (**partly done**): A10 `eq:H13` (`SpinZH13Integrals`, `SpinZH13Core`, `SpinZH13Setup`, `SpinZH13Line`, `SpinZEqH13`).  Next: A10 `eq:H15`/`eq:H18` (first the `N`-step series Bromwich identities and `eq:H13` for them, then `nu_V` as a measure), A8.
4. Run 10+: A9 and Part B (G4-G7, B1-B5).  `SpinZLowerBound` stays an input until B5 and 2.4, 2.5 are done.
