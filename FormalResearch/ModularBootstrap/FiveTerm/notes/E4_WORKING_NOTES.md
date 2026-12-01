# FIVE-U E4 stage 2 statement and proof findings

## Reviewed Lean contract

No confirmed false clause of `E2` or `E4` was found. The reviewed Lean files are unchanged.

`E2` supplies a logarithm on the band around `Im b = 1/2`.
C11 (2), TeX line 966, invokes Lemma SD_H, which in Lean requires
`EdgeHankelHyp (h0Vir P c d) a C` on the full strip from the real axis
to the upper edge. This is a missing proof step about the concrete test
function. The local logarithm alone gives no analytic continuation of the
comb down to the real axis. The next step is to prove convergence and
strip regularity of the concrete product `BD` from the site construction
and the K1 product bounds, then use the envelope bounds to instantiate
SD_H. No change to `E2` is required for this route.

## C11 proof correction

TeX line 972 used `theta_1 = -i tildePhi_1` after defining the upper
amplitude by conjugation at line 966. On the edge, the real part of
`tildePhi_1` is zero, so conjugation changes its sign. The factor in the
conjugated amplitude is therefore `exp(-tildePhi_1)` and the phase is
`theta_1 = +i tildePhi_1`. Corrected in QIprojects commit `85560ba4b`.
The assertion of C11 is unchanged.

The inverse square root on the contours of line 995 is its continuation
from above the branch point with a downward cut. The direct principal
complex power agrees above that point. For contour pieces below its
height, use the rotated power in `downwardInvSqrt`. The Laplace integral
in line 986 is applied above the branch height, where its damping is
strictly positive.

Oddness under reflection uses the symmetry of the actual comb product
and the normalized logarithm. The vanishing real part from E2, taken by
itself, yields the conjugated sign but does not imply oddness in the
edge parameter.

## Step-1 findings (amplitude factorisation, session after stage 3)

* No false clause of `E2`/`E4` found. Phase bookkeeping for the Hermitian symmetry claimed at TeX line 966
  (`B_δ(-s̄;a) = conj B_δ(s;a)`): it holds, but only for the *product* of the regulariser root
  `R = q^{-1/2}`, `q = -2i f/(W(1-iy))` (phase `e^{iπ/4}` at `s = 0`), the factor `conj(b^{1/2})` (phase `e^{-iπ/4}`)
  and the conjugated Hankel factor; no single factor is Hermitian. The identity needed on the edge is
  `A(-b̄) = i · conj A(b)` for `A = EeExt · exp(ΔΦ - 3/2 φ_{ξ*} + F) · b^{1/2} (1+ε_H(kb))`, which uses
  `EeExt(-b̄) = conj EeExt(b)`, `φ_y(-b̄) = conj φ_y(b)`, `(-b̄)^{1/2} = i conj(b^{1/2})` (Im b > 0),
  `1+ε_H(-z̄) = conj(1+ε_H(z))` and `F(-b̄) = conj F(b)`. The last one is *not* in `E2` as stated
  (E2 only gives `conj exp F = exp(-F)` on the edge); it follows from `BD(-b̄) = conj BD(b)` and the logarithm
  normalisation `F(i/2) = 0` (the difference is a continuous `2πiℤ`-valued function), a separate small lemma
  about the concrete comb.
* `upperCfu_amplitude_factor` (UpperCfuAmplitude.lean) takes `‖F‖ ≤ M` on `ball (i/2) (1/32)` (a subset of the E2 band
  `|Im b - 1/2| ≤ 1/16`) and a real phase `ψ`, `|ψ| ≤ Ψ`; the choice `ψ = ψ^up_δ(a)` is Step 2.
* `ampFix` (the δ-independent smooth factor `(1+ζ²)²/(R4cStrip e^{logGhatRefl}) e^{-3/2 φ_{ξ*}}`) is the exact
  object whose C^3-closeness to the limiting amplitude `B0` (Step 2) needs the cts:coupling identity relating
  `|ampFix|` on the edge to `W_slit` and `virThetaOutC`; that identity is not yet in Lean on the complex chart.

## Session after Step 1 (even/odd split, Hermitian symmetry)

Lean (branch `lean-fiveu-e4`): `FormalResearch/Complex/EvenOddSplit.lean`, `Complex/ConjSymmetry.lean`,
`FiveTerm/UpperCfuHermitian.lean`, `FiveTerm/UpperCfuCombHermitian.lean`; `upperCfu_amplitude_factor` now also exports
`0 < sigmaDelta δ a` and the real-segment facts (`V` real, `‖V‖ < 1/32`, `V_s` real).

* Hermitian symmetry holds as stated at TeX line 966 (`B(-s̄) = conj B(s)`), with `ψ` an arbitrary real number, *given*
  `F(-b̄) = conj F(b)` on `ball (i/2) (1/32)`. For the concrete comb this is `Phit_neg_conj`: the remainder
  `Φ̃ = L - c'Φ_0 - ΔΦ_δ - (iπ - (3/2) φ_{ξ*})` of `E2` is Hermitian on `|Im b - 1/2| < 1/8`. Note `L` itself is NOT:
  `L(-b̄) = conj L(b) + 2πi` (`log_neg_conj`), because `L(i/2) = iπ`; the constant is exactly absorbed by the `-iπ` in `Φ̃`.
  Hence "`Re Φ̃ = 0` on `E_+`" is *equivalent* to oddness of `Im Φ̃` on `E_+` once Hermitian symmetry is known (TeX line 960
  derives it the other way round, from `|T_y| = 1`); the Lean `E2` records `Re Φ̃ = 0`, which is consistent.
* Which `F` enters `upperAmp`: the Lean `upperAmp δ F k b = EeExt · exp(ΔΦ - 3/2 φ_{ξ*} + F) · b^{1/2} (1 + ε_H(kb))` has `-3/2 φ`
  and `ΔΦ` explicit, so `F` is the `E2` remainder `Φ̃` plus possibly the constants `iπ` and `-c'Φ_0` (the latter is the linear phase
  moved into `ψ`; it is *not* Hermitian-compatible unless `Φ_0` is accounted: `Phi0_neg_conj` shows `Φ_0(-b̄) = conj Φ_0(b)`,
  so `exp(c'Φ_0)` is Hermitian too and can be either kept or moved). The application of `upperCfu_amplitude_split` to `F = Φ̃` is
  not yet written (needs `‖Φ̃‖ ≤ Cλ` on `ball (i/2) (1/32)` from `E2`, which is in the statement of `E2`).

### Missing for Step 2 (`â` vs `σ̂`, the `B0ev` clause): the edge coupling identity in the CFU chart (TeX line 966 and cts:coupling, line 168)

Reduction found this session (not formalised): the clause `|C_pre - 2√(2/(3x)) Re B0ev(-a;a)| ≤ C(δ+c⁻¹)(...)` needs only
point values at the real band saddle `s_* = √(-a)` (for `a(x) < 0`), because
`B_even(-a;a) = Re B(s_*)` (`E`, `O` are real on reals, `B(s_*) = E(-a) + i s_* O(-a)`) and
`|B_even(-â) - B_even(-a)| ≤ |â - a| sup|B_even'| ≤ C/c` by the Cauchy bound of `upperCfu_amplitude_split`. For `a = 0` use `∂_q`.
What remains is the pointwise comparison `B_δ(s_*) = B_0(s_*) (1 + O(δ + c⁻¹ + λ²-in-the-real-part))` where `B_0 = B0` of `UpperDesign`.
Its ingredients, with status:
1. **(missing) Real-edge amplitude identity.** For real `v = V(s;a)`, `y = yVirC v` (real, in `(0,1)` for `v>0`), `F = virEdgeFC v`:
   `conj(ampFix (v + i/2)) * conj((v+i/2)^{1/2}) * (regulariser limit) * V_s(s;a) * exp(-iψ_0(a)s)
      = B0raw s a` up to the explicit phase `e^{iθ_out}`; i.e. `|ampFix(v+i/2)| |v+i/2|^{1/2} |1-ζ_D(v+i/2)|^{-1/2}
   = 4(1-y²)/(1+y²)² (F F'/y²)^{1/2}/W_slit(y)` and `arg conj ampFix(v+i/2) = θ_out(y(v)) + 3ψ-terms`. Both are *real-edge*
   identities (no continuation off the edge is needed: `B0raw` at real `(s,a)` is a real-variable expression, and holomorphic
   `B` vs `B_0` are then compared by the identity theorem exactly as in `upperCfu_amplitude_split`). Available inputs:
   `gout_coupling` (`VirasoroCoupling.lean`), `gout_polar`/`thetaOut_soft` (`OuterBridge`), `zetaD_edge_eq_conj_wPt`,
   `norm_R4cStrip_edge`, `EeExt_modulus_identity` (modulus only; used in `OuterS3UE.lean` ~l.1195-1260 for the analogous norm
   computation), `logGhatRefl_eq_lower` (on the edge `logGhatRefl = logGhatLower`, an explicit `hbarA aAmp (sInv ζ_D) + logs`).
   Missing: the *phase*, i.e. `Im hbarA aAmp (sInv (conj w(y)))` in terms of `θ_out(y) = y Tout(y²)` (`virThetaOutC` on reals) and the
   arctan terms; this is the Hilbert-transform relation between `aAmp` and `θ_out` already behind `gout_polar` but not stated for
   `Ĝ(ζ_D(v + i/2))`.
2. (present) `W = 1 + O(δ)` for the squared regulariser quotient (`UpperCfuBranch`) and the root `R` (`upperCfu_regulariser_root`);
   need `R_δ/R_0 = 1 + O(δ)` uniformly (a Lipschitz-in-`δ` version of the root; the root is only built per `δ`).
3. (missing) `|ε_H(z)| ≤ C/|z|` is `HankelAsym`-level; check name; `k ~ c x` gives `O(c⁻¹)`.
4. (missing) definition of `ψ^up_δ(a)` (the saddle-linear phase): `ψ^up_δ(a) := -dphi δ x / s_*(x)` for `a = a(x)`, extended analytically;
   `|ψ^up_δ - ψ_0| ≤ Cδ` and its smoothness in `a` are E0-type facts (not in `E0`).
5. (missing) `Re` vs modulus quadratic gain needs `‖Φ̃‖_{C²} ≤ Cλ` AND `O_env - B_{0,odd}` small; both from `E2` + (1).
The cheapest first step is (1) at the modulus level (it is the analogue of the existing norm computation on the real edge), then the phase.

## E4b / E4c (Lean branch lean-fiveu-e4b): findings

No clause of `E4b` or `E4c` is false; both are proved exactly as stated in `UpperEstimates.lean`
(`FiveTerm/UpperIhalfE4b.lean`: `e4b`; `FiveTerm/UpperIhalfPrimitiveBounds.lean`: `e4c`).

* TeX (proof of `cts:Ihalf-bnds`, "DLMF 9.11.4 gives `I_half(-v,0)=c_A Ai(-v)^2`"): DLMF 9.11.4 is the
  `Ai^2+Bi^2` integral, not this kernel identity.  The identity actually used (and proved in Lean,
  `Special/AirySquare.lean`) is `∫_0^∞ s^{-1/2} Ai(s+2^{2/3}x) ds = 2^{2/3} π Ai(x)^2`.
* TeX second line (`ΔI - M` upper bound), step (i): the stated `min(τ, v^{-1})` is not needed; `τ` suffices
  (`1-e^{-τX} <= τX`) and is what the Lean proof uses.  The derivation of `E_J(v,0+)` through the
  asymptotics DLMF 9.7.9-10 is replaced in Lean by the exact energy identity `(Ai'(-t)^2 + t Ai(-t)^2)' = Ai(-t)^2`
  integrated against the `u_1`-corrected asymptotic of `Ai(-t)` (`Special/AiryEnergyAsym.lean`), which gives
  `|π(Ai'(-v)^2 + v Ai(-v)^2) - √v| <= 2 (v^{-3/4}|Ai(-v)| + v^{-5/2})`; this is the precise form of the
  TeX claim `|E_J(v,0+)| <= C (v^{-3/4}|Ai| + v^{-5/2})` and is sharp (the leading term is `-cos((4/3)v^{3/2})/(4v)`).
* The TeX cites "(cts:tip-shared)(c)" for `|C(t)| <= C(1+|t|)^{-5/4}`; Lean uses `airyBC_primC_dom` (proved in
  `UpperAiryBCBounds.lean`).

## Session: real-edge coupling identity and the `B0ev` clause at the saddle (branch `lean-fiveu-e4`)

Lean (new leaves, `FormalResearch/ModularBootstrap/FiveTerm/`): `UpperEdgeIdentity`, `UpperEdgeReal`, `UpperEdgeCompare`,
`UpperEdgeRegQuot`, `UpperEdgeSaddle`, `UpperEdgeSaddleData`, `UpperBevenClause`.  None is imported by
`ModularBootstrap.lean` yet (file not to be edited here); all build with `lake build FormalResearch.ModularBootstrap.FiveTerm.UpperBevenClause`.

* **Exact identity, no approximation** (`ampFix_edge_identity`, `ampFix_edge_identity_v`): for `b = v + i/2`, `v > 0`,
  `y = lowerY (edgeF v)`: `ampFix(b) b^{1/2} (1 - ζ_D(b))^{-1/2} = 4(1-y²)/(1+y²)² (F F'/y²)^{1/2} / W_slit(y) · e^{-iθ_out(y)}`.
  Modulus and phase are one statement: `R4cStrip` cancels against `logGhatRefl`, `-T_{ξ_*} = ζ_D²` (so
  `e^{-(3/2)φ_{ξ_*}} = ζ_D^{-3} = e^{3iψ}` on the edge, matching TeX line 966 "e^{Φ_{1,sh}} = -e^{3iψ} e^{Φ̃}"), and
  `gout_coupling` + `gout_polar` evaluate `G_outer(ζ_D)`.  The "arctan and 3ψ terms" of the previous plan are absorbed into `θ_out`.
  No false clause of TeX line 966 or of the `B0raw` definition was found: `B0raw_eq_of_edge` shows `UpperDesign.B0raw`
  equals `conj(ampFix b^{1/2}(1-ζ_D)^{-1/2}) · s^{1/2} · V_s · e^{-i s ψ_0}` literally (W is `Wslit`).
* The regulariser: individually `σ/s` and `δ/y` are NOT `O(δ)` uniformly near the tip (`δ/y ~ δ c^{1/3}`); the TeX claim
  "`(…)^{1/2} = √s (1+O(δ))`" is true only through the cancellation of the two simple zeros, i.e. through the holomorphic quotient `W` of
  `upperCfu_regularizer_quotient`.  `regQuot_sq`: `ρ² = W` exactly (the quotient is the *square* of the regulariser ratio);
  `regQuot_close`: `‖ρ - 1‖ ≤ ‖W - 1‖ ≤ Cδ` (sign of the root fixed by `Im log ρ ∈ (-π/2, 3π/4)`).
* The Hankel factor on the edge: `‖ε_H(k b)‖ ≤ 1/(2k)`, `‖1 + ε_H‖ ≤ 1` (from `norm_hankelEps_le`).
* Reality at the saddle: from `virPhaseFactor_saddle_one` + `virMGeo_saddle_one`, `e^{i(θ_out - s_*ψ_0)} = 1`, so `B0raw(±s_*; a)` coincide and
  are real, `B0ev(-a;a) = B0raw(s_*;a)` (`B0ev_eq_B0raw_saddle`).
* Headline `upperCfu_Be_B0ev_clause`: `|Re B_e(-a) - B0ev(-a;a)| ≤ |B0ev| ((C₁δ + 1/(2k))(1+Θ) + Θ²/2)` for `a < 0` small.

Still hypotheses of the headline (what Step 2 has left): (i) `Re F(b_*) = 0` (the comb remainder is purely imaginary on `E_+`; E2 states
`Re Φ̃ = 0`, but `F` of the amplitude may also carry the constants `iπ`, `-c'Φ_0`: check which `F` is used); (ii) the phase bound
`|s_*(ψ_0(a) - ψ) - Im F(b_*)| ≤ Θ` with `Θ = O(λ + δ)`: needs the definition `ψ = ψ^up_δ(a)` with `|ψ^up_δ - ψ_0| ≤ Cδ`
(E0-type, not in `UpperEstimates`) and `|Im Φ̃(b_*)| ≤ Cλ`; (iii) the `a = 0` branch of `CsubUp` (`∂_q B0ev(0;0)`, tip `s_* = 0`) is
not covered (the saddle `s_*` degenerates; use Cauchy bounds of `upperCfu_amplitude_split` on `B_e`); (iv) passing from `Be` at the shifted
`â = a + c'^{-1}ψ^up` to `a` (`|â - a| ≤ C/c`, Cauchy bound `‖B_e'‖`), and the secant/`C_sub` parts of C11, are separate steps.
Quadratic gain is only in the phase: the regulariser and Hankel errors enter linearly (this is all the clause needs, `O(δ + c⁻¹)`).

## Session: `ψ^up_δ`, comb data, `B0ev` clause of `C_pre` for all `a ≤ 0` (branch `lean-fiveu-e4`)

New leaves (`FormalResearch/ModularBootstrap/FiveTerm/`), none imported by `ModularBootstrap.lean`:
`UpperPsiUp` (9bc6f9a5), `UpperCombData` (ceaf221d), `UpperCpreClause` (1850acc8), `UpperB0Limit` (56f78f0b), `UpperB0Zero` (0897b737),
`UpperCpreRel` (9741a7f4), `UpperPsiUpTau`.

* `psiUp δ a := -dphi δ (x'(a)).re / √(-a)`; `psiUp_spec`: `ψ^up_δ(a) - ψ_0(a) = (arctan y - arctan((1-δ)y))/(2√(-a)) ∈ [0, Cδ]` for `-a₁<a<0`
  (the mod-2π ambiguity is removed by smallness; `s_*ψ_0 = θ_out(y)` exactly).  `UpperPsiUpTau`: `ψ^up_δ(a) = -K Ψ_δ(-a/K)`,
  `K = 2^{2/3}β_tip`, so `â = a + ψ^up/c = -K τ̂` (key constant: `K√K = 3π k_tip`).
* The `F` entering `upperAmp` is exactly the E2 `Φ̃` (`upperCfu_comb_data`): holomorphic on `bandUpper(1/8)`, `F(i/2)=0`, `‖F‖ ≤ C λ` on `|Im b - 1/2| ≤ 1/16`,
  `Re F = 0` on the edge, Hermitian on `|Im b - 1/2|<1/8`.  So (i), (iii) are discharged and (ii) is `Θ = C_ψ δ + M`.
* `upperCfu_Cpre_clause` (relative form, `a ≤ 0`): `|Re Be(-(a+ψ/c)) - Re B0ev(-a;a)| ≤ C(δ + 1/k + M² + 1/c)‖B0ev(-a;a)‖`, `‖B0ev(-a;a)‖>0`.
  `a<0`: uses `ψ = psiUp δ a`; `a=0`: `s→0⁺` kills the phase (`F(i/2)=0`), no `Θ` loss.  `B0raw` has a removable singularity at `(0,0)` with
  `L = B0(0;0) = B0ev(0;0) > 0` (`UpperB0Limit`), equal numerically to the TeX constant `8·6^{1/6}π^{-5/6}√ξ*`.
* TeX remark that `Re B` is `δ²`-close to `B0ev` is not what the Lean accounting gives: the regulariser enters linearly (`regQuot_close`), consistent with E4's `O(δ + c⁻¹)`.

Statement issues / obstacles for the E4 shell (what is NOT yet derivable):
1. `E0(i)` gives no smallness of `a(x)` near `ξ*` and `E1` gives no smallness of `xsplit - ξ*`; `upperCfu_Cpre_clause` needs `|a|<a₀`.  A statement relating
   `a(x)` to `τ(x)` with `a(x) = -K τ(x)(1+o(1))` (the tip chart) should be added to E0 or proved in the band-clause leaf.
2. `ψ^up_δ(a)` is defined (and bounded) only for `a ≤ 0`; for `a>0` the clause is not needed by `CsubUp` branch `a ≥ 0` only through `∂_q B0ev(0;0)`, but `C¹`
   regularity of `Cpre` in `x` needs `B(s;a)` jointly holomorphic in `a`, while `upperCfu_amplitude_split` is existential per parameter.  A joint-holomorphy statement is the gap for the `C¹` clause.
3. Not started: `Etilde`/secant pieces, band clause (needs E0 plus identification of the tip-chart `β/κ/λ` constants and the coupling identity `|B| = combAmp·Rdel`), double-IBP tail.

Plan (task 4, next concrete step): (a) band clause: with `â = -Kτ̂` (now proved), apply the Airy form of `B0ev` in the tip chart to get
`B0ev(-a;a) = Ai-type amplitude · (1+O(λ))` using `Lower*`/`Upper*` Langer expansions; needs obstacle 1 first.  (b) double-IBP tail: reduce to the E3 Hankel remainder
bounds on `|Im b - 1/2| ≥ 1/16` plus the secant integrability; start from `UpperCfuSecant`.

## Session findings (tip link, xsplit, Cpre smoothness)

- Tip link (`UpperTipLink.lean`): `upperTip_chart` gives a(x) near xi*, C^1, |a'| <= 1/kappa, kappa|a| <= |x-xi*|,
  a(x) = -2^(2/3) betaTip * langerTau x for x >= xi*. Only the side x >= xi* has the Langer identity; a<0 for x>xi*.
- xsplit (`UpperXsplitNear.lean`): E1 does not state xsplit near xi*; `xsplit_lt_of_E1` derives |xsplit-xi*|<r from two E1
  clauses provided nu0max <= r^2/24 (shrink ParamRange).
- Cpre smoothness (`UpperGamma.lean`, `UpperCpreSmooth.lean`): `upperCpre_smooth` proves cpreExp C^1 near tip with
  |deriv| <= C0 exp(M + Psi r), through explicit Gamma(a)=B_e(-ahat;a) holomorphic on ball 0 (gammaRad r) (no Hartogs).
  Hypotheses: F holomorphic bounded by M on ball(i/2,1/32); phase psi_t holomorphic on ball 0 r, |psi_t|<=Psi, Psi <= c*gammaRad r.
- Remaining issues: E0(ii) phase psi_t is a hypothesis; k_x dependence; a>0 positivity/closeness not proved; global extension
  (ContDiffOn on open interval -> ContDiff R 1 via cutoff) not done; link of cpreExp to upperCfu_Cpre_clause via cauchyEven_eq/ampB_edge.
- Band clause (chi1 <= x) plan: not started. First step: state band hypothesis on a(x)>0 side (xi* > x region), reuse
  sigmaHol/regRoot with a>0 where sigma real-preimage branch changes; then repeat Gamma/Cauchy bound with ball radius shrunk.

## Session: Cpre link, global C^1, band clause plan (branch `lean-fiveu-e4`)

New leaves (none imported by `ModularBootstrap.lean`): `Analysis/ContDiffExtend` (generic bump extension), `UpperCpreLink`, `UpperCpreGlobal`,
`UpperBandTarget`, `UpperBandModulus`; `UpperGamma`/`UpperCpreSmooth` were refactored to constants-parametrised `gammaFun_holo_of`,
`upperCpre_smooth_of` (so one `ampB_smooth` constant triple serves the C^1 clause and the B0ev clause); `upperCfu_Cpre_clause` now also exports
`Im B0ev(-a;a) = 0`.

* **Task 1 (link).** `evenPart_eq_of_split`: the even part is determined by any split `B = Be(s²) + i s Bo(s²)` (trivial, no holomorphy).  `eqOn_ball_of_real_eq`
  (identity theorem from the real diameter) + `ampB_edge` + the clause relation give `B = ampB(·,a)` on `ball 0 ρ`, hence `Be = evenPart(ampB(·,a))` on `‖q‖<ρ²` and
  `gammaFun a = Be(-â)`.  `upperCfu_Cpre_clause_gamma_of`: for a holomorphic bounded phase `ψt` on `ball 0 r` with `ψt = psiUp δ` on `-a₀<a<0` and `ψt 0` real,
  `|Re Γ(a) - Re B0ev(-a;a)| ≤ C(δ+1/k+M²+1/c)‖B0ev‖` for all `a ≤ 0`, `|a|<a₀`, `c ≥ c₀`.
* **Task 2.** `upperCpre_global`: for every `[u,v] ⊆ (ξ*-rx, ξ*+rx)` a function `Cpre ∈ C¹(ℝ)`, equal to `cpreExp` near each point of `[u,v]`, with `0 < Cpre`,
  `|Cpre'| ≤ C₀`, and (x ≥ ξ*) `|Cpre - cpreScale·Re B0ev| ≤ C(δ+1/k+M²+1/c)·cpreScale·|Re B0ev|`.  Positivity also for `x<ξ*` (`a>0`) via `Re Γ(0) ≥ L/2` and the Cauchy bound on `Γ'`.
  Hypotheses beyond E4's own: `C(δ+1/k+M²+1/c) ≤ 1/2`; `ψt` as above (the unproved E0(ii) input: a holomorphic bounded extension of `ψ^up_δ` to a disc, equal to it on `a<0`).
* **Statement issues found.** (1) `E4` states `Cpre` with the `(δ + c⁻¹)` accuracy; the Lean clause carries `(δ + 1/k + M² + 1/c)`, which is `≤ C(δ+c⁻¹)` only for `k ≥ c/C` and `M = O(c^{-2/3})`
  (then `M² = c^{-4/3} ≤ c⁻¹`).  (2) The explicit `Cpre` uses ONE `k`; the TeX's `k_x = 4πc'x/3` depends on `x`.  Since `Cpre` is existential in E4 we may take `k := c'` (any `k ≥ c/C` works: `k` enters the clause only
  through `1/k`); a literal `k_x` would need `ampB_smooth` jointly `C¹` in `k` (`ε_H(kb)` is, with `∂_k` of size `O(k⁻²)`).  (3) `E4`'s `Cpre` must be `C¹` on all of ℝ while clauses hold on `[ξ*-r_*, xsplit]`: done by the
  bump lemma; this needs `xsplit - ξ* < rx` (`xsplit_lt_of_E1`, `ν0max ≤ r²/24`).  (4) The band clause cannot be deduced from the `B0ev` clause: the latter has error `δ ~ c⁻¹ log c`, larger than the band
  error `c⁻¹`; the `δ`-dependence is matched exactly by `combAmp·Rdel` (see below).

### Band clause (`chi1 ≤ x`): decomposition, status, numerical check
Set `a = a(x) < 0`, `s_* = √(-a)`, `v_x = V(s_*;a)`, `y = yOfX x`, `A0(y) = 8(1-y²)/(y(1+y²)²W_slit(y))`.
* **B1 (done, `UpperBandTarget`)**: `T_{ξ*}(x) = y²` (`TXi_eq`) and `combAmp δ x · Rdel δ x = A0(y) ‖m_δ(e^{-iψ})‖` (`combAmp_mul_Rdel`).
* **B2 (done, `UpperBandModulus`)**: `‖B‖ = B0raw·(‖s+iσ‖^{1/2}/√s)·‖m_δ(e^{-iψ})‖·‖1+ε_H(kb)‖` and `‖B‖(1 - (2(‖W-1‖+1/(2k))+Θ)²/2) ≤ Re B ≤ ‖B‖` at a real-edge point with `B0raw > 0`
  (`upperCfu_edge_re_modulus`).  So the regulariser enters through exactly `‖m_δ(e^{-iψ})‖` (cancels against B1) and the phase errors enter *quadratically* (`(δ+1/k+M)² ≲ c⁻¹`).
* **B3 (open)**: `2√(2π/(3x)) B0raw(s_*;a)/s_* = A0(y(x))` exactly.  Ingredients: `V_s(s_*;a)² = 3 s_*/(2π F'(v_x))` (differentiate `virPhiDualC_virV_eq`, `virPhiDualC(v;x') = (4π/3)∫(F-x')`,
  twice in `s`; `φ_v = 0` at the saddle since `F(v_x) = x'` by `virV_saddle_real`), `F(v_x) = x`, `y(v_x) = yOfX x`, the definition of `B0raw`, `|Gout(iy)| = W_slit(y)`.
* **B4 (open)**: `Re Be(-a) = Re B(s_*)` (Hermitian symmetry of `Be, Bo`, already in `upperCfu_Be_B0ev_clause`'s tuple but not re-exported by `upperCfu_Cpre_clause`), `B0raw(s_*;a) > 0` near the tip
  (inside the proof of `B0ev_saddle_norm_lower`: `|B0raw - L| < L/2`; not exported), and the shift `-â → -a`: `|Be(-â) - Be(-a)| ≤ (Ψ/c)·2‖Be‖_∞/ρ²`, relative `O(1/c)` since `|Be(-a)| ≥ L/4`.
* **B5 (open)**: constants and the E1/E0 side.  `2^{-1/3} c^{1/3} (κσ)^{-1/2} = 1/s_*` needs `β_tip = κ k_tip^{2/3}` (from `K√K = 3π k_tip`, `K = 2^{2/3}β_tip`, `κ = (3π/2)^{2/3}`, `λ = (k_tip c)^{-2/3}`);
  `v = κσ̂` versus `κσ`: `(τ/τ̂)^{1/2} = 1 + O(c⁻¹ |Ψ_δ|/τ) = 1 + O(c^{-1/3} v⁻¹)`; `(‖s_*+iσ‖/s_*)^{1/2} = 1 + O(σ²/s_*²)` with `σ_δ ≲ δ`, `s_*² = Kτ`; and `x ≥ chi1` gives `κσ̂(x) ≥ |a_1| + d` (definition of `chi1` and monotonicity of `τ̂`).
* **Numerical check (mpmath, 30 digits)**: the `δ = 0` tip limit of the band identity.  With `a → 0⁻`: `y² ≈ Yτ`, `Y = π/(2√2)`, `-a = Kτ`, `K^{3/2} = 3π k_tip`, `k_tip = 32 Y^{3/2}/(9π²)`, `W_slit(0) = 1`,
  `2√(2π/(3ξ*)) L/√(-a) → 8/y = A0(y)` requires `L = 4√(3ξ*/(2π))·(32/(3π))^{1/3}`; evaluates to `2.2003683064368573255564271081`, equal to `B0ev(0;0) = 8·6^{1/6}π^{-5/6}√ξ* = 2.20036830643685732555642710` (30 digits).  So the constants of the clause (including `T^{-3/2} = y^{-3}`, `q = 4y²/(1+y²)²`) are consistent at the tip; a full off-tip check needs `G_outer` (no standalone numerics in the repository).
Estimated remaining: B3 ~150-250 lines (chart derivative identities), B4 ~100, B5 + assembly ~300 (power-of-`c` bookkeeping, E1/E0 inputs).  Next concrete step: B3 (`V_s²` identity), then B4, then assemble with `upperCpre_global`'s `cpreExp`.

## Session: band clause (`chi1 <= x`) of E4 (branch `lean-fiveu-e4`, commits 7cdb35e5 .. HEAD)

New leaves (`FormalResearch/ModularBootstrap/FiveTerm/`, none imported by `ModularBootstrap.lean`; all build with
`lake build FormalResearch.ModularBootstrap.FiveTerm.UpperBandClause`): `UpperBandIdentity` (B3), `UpperBandBe`, `UpperBandCpre`,
`UpperBandGamma` (B4), `UpperBandConst`, `UpperBandAsymp`, `UpperBandClause` (B5 + assembly).

* **B3 (exact, no approximation)**: `saddle_Vs_sq`: for a<0 small, `V_s(s_*;a)` real positive, `F(v)=x'(a)`, `2 pi F'(v) V_s^2 = 3 s_*`
  (twice differentiating `phiDual(V(s;a);x')=a s+s^3/3` on the real line; real-line argument, no complex `virPhiDualC` derivative);
  `B0raw_saddle_eq`: `B0raw(s_*;a)=R(v) sqrt(s_*) V_s`; `band_identity`: `2 sqrt(2 pi/(3x)) B0raw/s_* = 8(1-y^2)/(y(1+y^2)^2 W_slit(y))`.
* **B4**: `upperCfu_band_Be`: `|Re Be(-a) - N m| <= N m (sigma^2/(2(-a)) + 1/(2k) + Q^2/2)`, `N=B0raw(s_*;a)>=b0`, `m=||m_delta(conj wPt y)||`,
  `Q=2(C2 delta+1/(2k))+Theta`, `1/2 <= m (1+sigma^2/(2(-a)))` (so `N m >= b0/4`), `sigma <= delta/m_sigma` (`etaDelta_le`);
  `upperCfu_band_Cpre_neg` adds the shift `a -> a + psiUp/c` (Cauchy on `Be`), `upperCfu_band_gamma_of` links to `gammaFun` with **Psi a free
  parameter** (`Psi >= Psi0`, `4 Psi <= c rho^2`): this fixes the "Psi chosen before psi_t" design flaw of `upperCpre_global` for the band
  (there the clause constant `Psi` is an output, so a holomorphic bounded `psi_t` from E0(ii) with bound `K C_E0` could not be supplied).
* **B5**: `betaTip = kappaComb kTip^{2/3}`, `scale_identity` (`c^{1/3} 2^{-1/3} v^{-1/2} sqrt(K tau) = sqrt(tau/tauhat)`), `band_core`,
  `z_facts`/`band_E_bound` (`z=c^{-1/6}`), `tauHat_ge_of_le` (`tauhat(x) >= tauhat(y) - 2 C_Psi/c` for `y<=x`; NO monotonicity of `Psi_delta`
  needed), `upperCpre_band` and `upperCpre_band_chi1` (E4's exact band clause for `cpreExp delta c c F psi_t`).
* E0(i) is not needed as a hypothesis: `upperTip_chart` proves `x'(a(x))=x`, `a(x)<0`, `a(x) = -2^{2/3} beta_tip tau(x)` on `|x-xi*|<r`.

Remaining hypotheses of `upperCpre_band_chi1` (what the E4 assembly must still supply):
1. `F` from `upperCfu_comb_data` with `M <= C_M lam c` (E2: `||Phi_t|| <= C lam c`; `lam c = (kTip c)^{-2/3}` so `M <= C_M lam`).
2. `psi_t`: the unproved E0(ii) input (holomorphic, bounded by `Psi`, equal to `psiUp delta` on `-a0<a<0`), as in `upperCpre_global`.
   NB the two theorems use independent witnesses `r` of the existential `ampB_smooth`; restrict `psi_t` to the smaller ball.
3. E1: `xi* < chi1`, `tauHat (chi1) = lam c (|a1|+d)/kappa`; E0(iii): `|psiDelta delta tau| <= C_Psi` for `tau>0`.
4. `x < xi* + rx` for `x<=xsplit` (`xsplit_lt_of_E1`, shrink `nu0max`); `Cpre =ᶠ cpreExp` near `x` (`upperCpre_global`).
Statement observations: the TeX/E4 band clause holds with `k = c` (no `k_x`); `kappa sigma_hat >= |a_1|/2` is all that is needed of the band
(the factor `(1-e^{-...})`-type terms do not occur); `delta^2/lambda ~ c^{-4/3} log^2 c <= C/c` is what makes the regulariser modulus harmless
(`sigma^2/(2 s_*^2)` term), while the arc multiplier `||m_delta(e^{-i psi})||` is cancelled exactly against `Rdel`.

## Session: ψt from E0, free-phase C_pre clauses, E4 assembly without `Ẽ`; plan for the `Ẽ` clauses (branch `lean-fiveu-e4`)

### Done this session (all in `FormalResearch/ModularBootstrap/FiveTerm/`, guards pinned)
* `UpperAmpExplicit`: `ampB_smooth_le` (smoothness on every disc `r' <= r`; `ampB_smooth` is the case `r' = r`).  Reason: the E0(ii) phase
  `psiTilde K Ψc a = -K Ψc(-a/K)` (`UpperPsiTilde`, `psiTilde_of_E0`) lives on `ball 0 (K τ0)` and `r` of `ampB_smooth` is an unrelated constant.
* `UpperCpreClause`/`UpperCpreRel`: the clauses export `PsiUpBdd Ψ` (`|psiUp δ a| <= Ψ` on a window); `UpperCpreLinkFree`:
  `upperCfu_Cpre_clause_gamma_free` (any phase bound `Ψ'` on the disc, any window `α` of `ψt = psiUp`, conclusion on `|a| < min a0 α`;
  `|ψt| <= Ψ` on the real axis comes from `PsiUpBdd` and continuity at `0`).  `UpperCpreGlobalFree`: `upperCpre_global_free` (all of `r<=r0`, `α`, `Ψ'`).
* `UpperBandGamma`/`UpperBandClause`: band theorems take `r <= r0` and a window `α` (`ψt = psiUp` on `-α<a<0` only); `upperCpre_band_chi1`: `C` independent of `D`.
* `UpperE4Cpre`: `upperE4_cpre (E0) (E1) (E2)`: all clauses of `E4` except the `Ẽ` bounds and `B1`, with the amplitude data `(F, ψt)` exported
  (`AmpData`, `Cpre =ᶠ cpreExp δ c c F ψt` on `[ξ*-rs, xsplit]`).
* Statement observations: (1) `E0 (ii)` as stated suffices (holomorphic `Ψc` on `ball 0 τ0`, bounded, real trace; `ψt 0` real follows from the real trace at `0`,
  `ψt a = psiUp δ a` for `-α<a<0` from `psiUp_eq_psiDelta`, `α = min a1 (K τ0)`; `psiUp` is only used for `a < 0`).  (2) `k := c` is used (TeX's `k_x` is not needed).
  (3) `E4`'s `C` must dominate `C_g(2 + C_c² kp²)` (the `1/k + M² + 1/c` bracket with `M = C_c λ`): this is how the clause `C(δ + c⁻¹)` follows.

### Plan for the `Ẽ` clauses and `B_1` (TeX C11 (2), lines 975-1000)

Target: `∃ B1 ∈ C¹(ℝ)`, `|B1(a)| + |B1'(a)| ≤ C c^{-2/3}`, and the two `Ẽ` bounds, where `Ẽ = -ĥ_0 e^{cL} - Cpre c^{1/3} Ihalf - CsubUp c^{-1/3} J32 - E_odd(B1)`.
Notation: `B = ampB δ c F ψt (·, a)`, `B(s) = Be(s²) + i s Bo(s²)` (`oddPartI`, real on reals), `â = a + ψt(a)/c`, `σ = σ_δ(a)`.

| TeX step | Lean status | size of what is missing |
|---|---|---|
| S0 Hankel edge representation `-ĥ e^{cL} = √(2c/3x) e^{iπ/4} ∫_ℝ conj(upperAmp(v+i/2)) e^{icφ}dv` | **done**: `upperCfu_hankel_of_e1_e2` | - |
| S1 chart `v = V(s;a)`, `cφ = c(a s + s³/3)`, `B = ampB`, `ampB·(s+iσ)^{-1/2} = conj(upperAmp)·V_s·e^{-iψ s}` for real `s` | **done** for real `|s|<r`: `ampB_edge`, `ampB_smooth_le`, `virPhiDualC_virV_eq`, `psiUp_eq_psiDelta` | change of variables `∫_{|v|<u1} dv → ∫_{|s|<s1} V_s ds` and splitting at `±u1` (Mathlib `integral_comp_mul_deriv`): ~150 lines |
| S2 deform `[-s1,s1]` above `-iσ` to `Γ_arc^- ∪ Γ_Ai ∪ Γ_arc^+`, `(s+iσ)^{-1/2}` continued with a downward cut | primitive/branch lemmas **done**: `downwardInvSqrt_*`, `upperCfu_laplace_branch`, `upperCfu_rotated_cpow` | Cauchy theorem for `B(s)(s+iσ)^{-1/2}e^{ic(âs+s³/3 + O(s^5))}` on the explicit contour (use rectangle/trapezoid contours, Mathlib `integral_boundary_rect_eq_zero_of_differentiableOn`, not arcs): ~400 lines. NB the exact phase is `c·phiDual(V(s;a);x)`, not the cubic: `ampB` absorbs the difference? No: `virPhiDualC_virV_eq` gives exactly `a s + s³/3` after the chart, so the phase is *exactly* cubic (checked in `UpperBandIdentity` for the saddle) |
| S3 double IBP on `Γ̃_arc^± ∪ {|u| ≥ u1}` (endpoint terms cancel; `|∂^j Ã| ≤ C e^{-2π|Re u|}`, `φ' ≥ c(1+|u|)`) giving `O(c^{-3/2})` | real-line IBP exists: `ibp_twice_ae`, `phiDual_tail_ibp2` (`LowerKedgeTailIBP`; `CtOsc.ibp_twice`) | (a) complex-path IBP lemma (path `γ` piecewise `C²`, phase `φ∘γ`, `Im φ ≥ 0` on γ): ~250 lines; (b) the amplitude bounds `|∂_u^j Ã| ≤ Ce^{-2π|Re u|}` on the outer half strips from `norm_EeExt_strip_le`, `bd_strip` (`UpperCfuProduct`), `hankelEps` bounds, Cauchy for `j=1,2`: ~300 lines; (c) `φ' ≥ c(1+|u|)` on the outer region (`edgeF` monotonicity, `UpperEdgeSaddle`): ~100 lines |
| S4 shift `ψ s → â`: `â = -K τ̂` | **done**: `hatA_eq_neg_scale_tauHat`, `gammaFun` | - |
| S5 secant: `B(s) = Be(-â) + (s²+â)Q_sec + (s²+â)(s²+σ²)R_ev + i s B1 + i s(s²+â)Q_odd`, cross term `q(q+a)` | **done**: `upperCfu_secant`, `upperCfu_secant_remainder_bound`, `upperCfu_cross_term` | the `W_×` bookkeeping (`ϑ1` real, `‖ϑ1‖ ≤ Cλ`) is *not* needed if `Be, Bo` are taken from `evenPart/oddPartI` of the explicit `ampB` directly (as `gammaFun`) |
| S6 Laplace-Airy: leading `Cpre c^{1/3} Ihalf`, `J32` term, odd term `K1` | **done** on the full line `Im s = d`: `upperCfu_leading_Ihalf`, `upperCfu_secant_J32`, `upperCfu_odd_airy_deriv` (`UpperCfuAiryTerms`), `upperCfu_laplace_*` | replace `Γ_arc ∪ Γ_Ai` by the full line `Im s = d`: tail `O(e^{-c(s1)(c^{2/3}+|v|^{3/2})})`: ~250 lines |
| S7 remainders `R_ev, Q_odd` on `Γ_Ai`: one IBP, then `∫|w|^{-1/2}e^{-c|w|...}` on the contours `Γ_w` (`-1<v≤2`: `Im w = 2`; `v>2`: reflected saddle segments + `w = ±ξ - iξ`); lobe `v ≤ -1`: horizontal chord | inverse-half-power bounds **done**: `upperCfu_saddle_inverse_half_bound`, `upperCfu_join_inverse_half_bound`, `upperCfu_branch_separation` (`UpperCfuContourBounds`) | contour construction, exponent bound `Re(i c(âs+s³/3))` along `Γ_w`, assembly of `O(c^{-2/3}(1+v₊)^{-1/2})`: ~800 lines (the largest block); lobe: ~300 |
| S8 `Cpre`: `Be(-â)`, `C¹`, `|Cpre'| ≤ C`, `B0ev` closeness, band | **done**: `upperE4_cpre` | - |
| S9 `CsubUp`: `Q_sec ≈ (B0ev(0;a) - B0ev(-a;a))/a` up to `C(δ + 1/c)` | **missing** | needs **Lemma BC** (below) at `q = 0` and `q = -a` plus Cauchy divided differences: ~200 lines after BC |
| S10 `B1(a) := Re Bo(-â;a)`: definition, `C¹` (`oddPart` Cauchy integral in `a`), `|B1|+|B1'| ≤ Cc^{-2/3}`; `K1` bound `|K1 - 2π Ai Ai'| ≤ Cτ v^{-1/2}` (`E4b`-type) | `oddPartI`, `norm_oddPartI_le`, `oddPartI_conj` **done**; `E4b/E4c` **done**; `B1` itself: this session starts it (`UpperB1Param`) | C¹: ~400 lines (copy of `UpperEvenPartParam/UpperGamma/UpperCpreSmooth/UpperCpreGlobal` with the kernel `w/(w²-q)`); smallness needs BC |
| S11 `E4b` kernel bounds `ΔI, J32`, `Ihalf` | **done**: `e4b`, `e4c` | - |

**Lemma BC (the single missing analytic input of S9, S10; the real bottleneck).**  On a polydisc `|s|,|a| < r_BC` (`δ<δ_BC`, `k ≥ 4`, `‖F‖ ≤ M`,
`ψ = ψ^up_δ`): `‖B(s;a) e^{iψ(a)s} - B_0(s;a)‖_{C²} ≤ C(δ + 1/k + M)` and `|B_{0,odd}(-a;a)| = 0` for real `a`, where
`B_0` is the limiting amplitude (`B0raw` for `s ≠ 0`, `B0` at `s = 0`).  Today only the *real saddle value* of the even part is compared
(`upperCfu_Be_B0ev_clause`, `upperCpre_band`); a polydisc statement needs (i) holomorphy of `B0` across `s = 0` (`B0 = limUnder`; only the
value `B0 0 0 = L > 0` is proved: `B0_zero_zero_pos`), (ii) the complex-chart edge identity (`ampFix_edge_identity` is real-edge only; extend
`ampFix` to `|Im b - 1/2| ≤ 1/16` and compare `EeExt_δ/EeExt_0`, `ΔΦ_δ`, `e^F`, `1+ε_H(kb)` with their limits: all explicit and holomorphic), (iii) the regulariser
root `R_δ/R_0 = 1 + O(δ)` (Lipschitz in `δ`; `regRoot_explicit` is per-`δ`).  Estimate: 600-1000 lines; none of it needs contour integrals.
Without BC the clauses `|B1| + |B1'| ≤ C c^{-2/3}` and the `CsubUp` identification cannot be proved (a bound at the single point `q=-a`
does not give `∂_a B1`, and Landau-type interpolation loses a power).

Order of work (each step a new leaf, none changes `UpperDesign/UpperEstimates`):
1. `B1` definition and `C¹` (S10, structural part; no estimates beyond Cauchy): `UpperB1Param` (odd Cauchy integral), `UpperGammaOdd`, then global `C¹` extension.
2. Lemma BC (even part first: `CsubUp`, then odd: smallness of `B1`).
3. S1 change of variables + S2 contour deformation + S6 full-line replacement (the "main term" `Ẽ ≈ remainders` for `v ≤ -1` is then the horizontal chord, shortest).
4. S3 complex-path double IBP (independent of BC, can start at any time) and S7 remainder bounds.
The `v ≤ -1` bound `C(c^{-2/3}e^{-|v|^{3/2}/C} + c^{-3/2})` is the cheapest `Ẽ` clause (single horizontal chord `s = σ + i√â`, no secant remainder balance needed beyond sup bounds): suggest proving it first after S1-S3.

### B1: first structural piece (done; `UpperOddPartParam`, `UpperGammaOdd`, `UpperB1Global`)
`cauchyOdd_eq` (`oddPart H q = ∫_0^1 H(w_t) w_t/(w_t²-q) dt`, all `‖q‖<ρ²`; `q=0` by continuity), `contDiffAt_cauchyOddP`;
`gamma1Fun = oddPartI (ampB · a) (-â)` holomorphic on `ball 0 (gammaRad r)`, bounded by `C e^{M+Ψ r}/(r/2)` (`gamma1Fun_holo_of`);
`upperB1_global(_le)`: `B1 ∈ C¹(ℝ)`, `= b1Exp = Re Γ_1` near each point of `[-A,A]`, crude bounds `|B1| ≤ B`, `|B1'| ≤ 2B/gammaRad r`.
Still open: `|B1|+|B1'| ≤ C c^{-2/3}` (needs Lemma BC), then the `Ẽ` bounds (S1-S3, S6, S7 above).
`E4` as stated is consistent with this: B1 enters only through `E_odd` and the `|B1|` bound, so the `C¹` clause of B1 is done independently of the estimates.

## S3 (IBP agent)

Branch `lean-fiveu-e4-ibp` (worktree `reasoner-fiveu-e4ibp`).  Files `FormalResearch/Analysis/OscIbpComplexPath.lean` (generic), `FiveTerm/UpperIbp*.lean`.

### Statement plan

**Integral.**  Path form (no parametrisation-by-length needed): for `γ : ℝ → ℂ` `C^1` on `[a,b]` and holomorphic data `g, φ`,
`I_γ(g,φ,λ) := ∫ t in a..b, g (γ t) * γ' t * exp (i λ φ (γ t))`  (the integral `∫_γ g(z) e^{iλφ(z)} dz`).
IBP only differentiates the holomorphic data in `z`; `γ` needs `HasDerivAt γ (γ' t)` and `γ'` continuous, no `γ''`.  So arcs, segments and rays are all covered.

**Generic double IBP (a).**  With `E = exp(iλφ)`, `φ1 = φ'`, `H := (g' φ' - g φ'')/φ'^2 = (g/φ')'`, `Q := g''/φ'^2 - 3 g' φ''/φ'^3 - g φ'''/φ'^3 + 3 g φ''^2/φ'^4`:
`∫_γ g E dz = (iλ)^{-1}[g/φ' E]_{γ(a)}^{γ(b)} - (iλ)^{-2}[H/φ' E]_{γ(a)}^{γ(b)} + (iλ)^{-2} ∫_γ Q E dz`.
Hypotheses: `HasDerivAt` of `g, g', φ, φ', φ''` at each path point, `φ' ≠ 0` on the path, `Q·γ'` interval integrable.
Remainder bound: if `Im φ ≥ 0` on the path (so `|E| ≤ 1` for `λ > 0`), `|φ'| ≥ m`, `|φ''| ≤ P2`, `|φ'''| ≤ P3`, `|g|,|g'|,|g''| ≤ w(z)` pointwise then
`|Q| ≤ K w`, `K = m^-2 + 3 P2 m^-3 + P3 m^-3 + 3 P2^2 m^-4`, hence `|rem| ≤ λ^{-2} K ∫ w(γ)|γ'|`.

**Endpoint cancellation (c).**  For a concatenation `γ_0,...,γ_{n-1}` (path pieces with `γ_k(b_k) = γ_{k+1}(a_{k+1}) =: P_{k+1}`, `γ_k(a_k) = P_k`) followed by a ray `γ_n` to `∞`, the boundary terms `F_g(P_k)`, `F_H(P_k)` (`F_g = g/φ' E`, `F_H = H/φ' E`) at every interior junction cancel because they are values of ONE pair of holomorphic functions at the same point; only `P_0` survives (the ray's end contributes 0 by decay):
`∫_{γ_0 ∪ ... ∪ ray} g E dz = -(iλ)^{-1}... ` precisely
`= -(iλ)^{-1} F_g(P_0) + (iλ)^{-2} F_H(P_0) + (iλ)^{-2} ∫_{whole path} Q E dz`   (with the orientation `P_0 -> ∞`, sign `-` from the lower limit).
In C11 the junction `±u_1` between the arc image `Γ~_arc^±` (u-plane) and the real ray `|u| ≥ u_1` is such a corner: no boundary term at `u_1` remains, the remaining boundary term at the far end `P_0` of the arc (junction with `Γ_Ai`) is `O(c^{-1} e^{-c Im φ(P_0)})`, exponentially small since `Im φ(P_0) ≥ c(s_1) > 0` there.

**Instance (b).**  Hypotheses to be supplied by BC / S2 for the C11 tail (`A~_x(u) = -conj(A_x(conj u + i/2))`, `φ = virPhiDualC(·; x')`, `λ = c'`): holomorphy of `A~, φ` near the path `Π = Γ~_arc^+ ∪ [u_1, ∞)` (and mirror), `Im φ ≥ 0` on `Π`, `|φ'| ≥ c(s_1)(1+|u|)` (so `m` can be a weight), `|φ''|,|φ'''| ≤ C` there, and `|∂_u^j A~| ≤ C e^{-2π|Re u|}` (`j ≤ 2`); conclusion `|rem| ≤ C c'^{-2}` with explicit constant, i.e. an `O(c'^{-3/2})` bound after the prefactor `sqrt(2c'/3x)`.
The amplitude bounds `|∂^j A~| ≤ C e^{-2π|Re u|}` themselves (from `norm_EeExt_strip_le`, `bd_strip` + Cauchy) and `φ' ≥ c(1+|u|)` are NOT part of S3 as stated here (separate leaves; see S3b/S3c in the table).  If instance hypotheses cannot be bundled usefully, stop at the generic theorems + the packaged tail theorem.

## Session: Lemma BC, `CsubUp` identification, `B1` smallness -- statement plan (branch `lean-fiveu-e4`)

Notation: `V = virV`, `b̄ = conj V(s,a) + i/2`, `ampB δ k F ψ s a = regR δ s a · conj(smoothAmp F k b̄) · V_s · e^{-iψ(a)s}`,
`smoothAmp F k b = ampFix b · e^{F b} · b^{1/2} · (1 + ε_H(k b))`.

**Design decision.** `ampB` at `δ = 0` is *defined* (`regQ 0`, `β = 0`, `regZ0 0 a = -iσ̃(a,0) = 0`), so the limit amplitude is the explicit holomorphic
`ampB0 s a = regR 0 s a · conj(ampFix b̄ · b̄^{1/2}) · V_s · e^{-i ψ_0(a) s}`, `ψ_0 = virPsi 0` (no `limUnder`).  `B0 = ampB0` is then a *separate* identification
(identity theorem against `B0raw`, which is holomorphic in `s` on a punctured disc; `B0ev(q;a) = evenPart (ampB0 · a) q`), needed only to speak about `CsubUp`.

* **L1 `UpperRegRootLip`**: `regRoot` for `0 ≤ δ < δ₀` (the existing theorem needs `0 < δ`; same proof) plus `‖regR δ s a - regR 0 s a‖ ≤ L δ` on `‖s‖,‖a‖ < r`.
  Ingredients: `σ̃(a,0) = 0` (`sigmaHol_unique`), `‖σ̃(a,β)‖ ≤ L_σ β`, `regDp` Lipschitz on a small ball, `Dq_β - Dq_0 = ∫ (regDp(z₀+t(s-z₀)) - regDp(ts))`,
  `Im q ≤ -κ/2` so `z ↦ z^{-1/2}` is Lipschitz on `{Im z < -κ/2}`.
* **L2 `UpperAmpLimit`** (BC): for `r' ≤ r`, `‖s‖, ‖a‖ < r'`, `‖F‖ ≤ M` on `ball(i/2,1/32)`, `‖ψ(a) - ψ_0(a)‖ ≤ εψ` on `ball 0 r'`, `‖ψ‖ ≤ Ψ`:
  `‖ampB δ k F ψ s a - ampB0 s a‖ ≤ C (δ + 1/k + M + εψ)` (`M, εψ ≤ 1`), `ampB0` jointly `C¹`/holomorphic and bounded.
  `C²`-closeness: Cauchy on a smaller polydisc (`‖∂ (ampB - ampB0)‖ ≤ ε/ρ`).
  **Statement issue (E0 (ii))**: the holomorphic extension `ψ̃ = -KΨ_c(-a/K)` is only known to equal `ψ^up_δ` on `a < 0` and to be bounded; BC needs `‖ψ̃ - ψ_0‖ ≤ Cδ`
  on the *complex* disc (and `a > 0`).  `psiUp_spec` gives `0 ≤ ψ^up_δ - ψ_0 ≤ Cδ` on `a < 0` only, and the real-axis bound does not propagate (two-constants loses a power of δ).
  Fix: `ψ^up_δ - ψ_0 = (arctan y - arctan((1-δ)y))/(2 s_*)`, `y = s_* f(s_*, a)` with `f = slitSlope` even in `s`, is an explicit holomorphic function of `a` of size `Cδ`;
  identity theorem then gives `ψ̃ - ψ_0 = O(δ)` on the disc.  (Or add `‖Ψ_c^δ - Ψ_c^0‖ ≤ Cδ` to `E0 (ii)`.)
* **L3 `UpperAmpLimitReal`**: Hermitian symmetry; `F = Φ̃` (`F(i/2)=0`, `Re F = 0` on the edge, `F(-b̄) = conj F(b)`) gives `conj(e^{F b̄}) = e^{i θ₁}`, `θ₁ = s ϑ₁(s², a)`, `‖ϑ₁‖ ≤ M/ρ`;
  `ampB0(s_*; a) = B0raw(s_*; a) > 0` real (`B0raw_saddle_eq`) so `B0,odd(-a; a) ≡ 0`; `B0 = ampB0`.
* **C1 `CsubUp`**, **C2 `B1`**: as in the TeX (line 971): `B_even = B⁰_e cos θ₁ - q B⁰_o ϑ₁ sinc θ₁`, `B⁰_o = (q+a)Õ₀ + O(δ+1/k)`; the divided difference at `q₁ = -â, q₂ = -σ²` kills `q(q+a)W_×` up to `O(λ/c)`.
  `B1 = Im Γ`-type: `|B1| + |∂_a B1| ≤ C(δ + 1/k + M + εψ + 1/c)`: uses only BC and `B0,odd(-a;a) ≡ 0` (`∂_a B0,odd(-a;a) = ∂_q B0,odd(-a;a)`).

### S3 status (branch `lean-fiveu-e4-ibp`, commits 682863b3 .. 93502301; none imported by the umbrella)

Done (all guards pinned `[propext, Classical.choice, Quot.sound]`; each module builds with `lake build`):
* `Analysis/OscIbpComplexPath`: `path_ibp_once/twice` (any `C^1` path, holomorphic data via explicit derivative functions, no `γ''`), `path_ibp_twice_chain` (junction terms telescope), `path_ibp_twice_ray` (decaying boundary functionals), `path_ibp_twice_chain_ray`, `norm_oscQ_le`, `norm_integral_oscQ_le` (remainder `λ^{-2} K ∫ w|dz|`).
* `Analysis/OscIbpHolomorphic`: `PathData.of_holomorphic`, `cauchy_weighted_bounds` (`‖g^{(j)}‖` from a weighted sup bound on `closedBall z (2r)`), `norm_oscE_le_one`, `osc_tail_theorem` (chain + ray; only the start `P_0` survives).
* `Analysis/OscIbpArc`: `osc_arc_explicit` (one arc), `oscBd_chart_value`, `oscHBd_chart_value` (boundary functionals are chart-invariant: corner cancellation between an `s`-chart arc and a `u`-plane ray).
* `FiveTerm/UpperIbpTail`: `upperIbp_tail_arc_ray` (arc `+` real ray with weight `C e^{-κ Re z}`, `κ = 2π`): `‖R‖ ≤ λ^{-2} K C (L e^{-κ x0} + e^{-κ Re P_1}/κ)`, corner term at `P_1 = u_1` cancels.
* `FiveTerm/UpperIbpCubic`: `upperIbp_cubic_arc`: arc in the `s`-chart with exactly cubic phase `φ = â s + s^3/3` (so `φ'' = 2s`, `φ''' = 2`).
* Numerical sanity (mpmath, scratch): identity and `|R| λ^2 -> 0` fast on a toy pair (segment + ray, `g = e^{-2πz}(1+z²)`, `φ = z + z²/4`), bound holds with huge margin.

Statement observations:
1. The TeX's `Γ_arc` IBP is in the `u`-plane; only holomorphic derivatives enter, so the path can be parametrised in either chart.  Using the `s`-chart for the arcs gives an exactly cubic phase (no `V_s` derivative bounds needed) and the corner term `F_g, F_H` at `s_1` matches the `u`-plane ray's `u_1` by `oscBd_chart_value` (needs `V'(s_1) ≠ 0`, `φ_u'(u_1) ≠ 0`, and the chain-rule identification of `g_s' , φ_s''` at the corner).
2. The far end `P_0` (junction with `Γ_Ai`): the leftover boundary terms are `F_g(P_0), F_H(P_0)`; these are `O(λ^{-1} e^{-λ Im φ(P_0)})` and must be absorbed in the "replace `Γ_arc ∪ Γ_Ai` by the full line" step (S6); the TeX's `O(c'^{-3/2})` clause is silent about them.
3. `Im φ ≥ 0` on the arcs and `|â + s²| ≥ m` (arcs avoid the saddles `±√(-â)`) are contour-design requirements: the arc must start at `±s_1` with `s_1 > s_*` (`m ≥ s_1²/2` when `|â| ≤ s_1²/2`).

Remaining for the S3 clause (hypotheses of the above, not proved here): (i) `‖Ã^{(j)}‖ ≤ C e^{-2π|Re u|}`, `j ≤ 2`, on the outer half strips (strip bound `norm_EeExt_strip_le`/`bd_strip` plus `cauchy_weighted_bounds`; needs holomorphy of `u ↦ conj(A(conj u + i/2))` on the strip minus the cut and `hankelEps` derivative bounds); (ii) `φ'(u) ≥ c(1+|u|)`, `|φ''|,|φ'''| ≤ C`, `Im φ ≥ 0` for `phiDual`/`virPhiDualC` on the real ray (real ray: `edgeF`, `phiDual_tail_ibp2` already gives the real-ray piece with the `OscAmpBound` hypotheses); (iii) the s-chart amplitude `B(s;a)(s+iσ)^{-1/2}` holomorphic on a neighbourhood of the arcs with `C^2` bounds (Lemma BC); (iv) the arc contour itself (S2: use polygonal arcs, `PathData` for segments is `HasDerivAt` of an affine map).
Next concrete step: S2/S1 (change of variable + deformation to the explicit polygonal contour), then instantiate `upperIbp_cubic_arc` + `upperIbp_tail_arc_ray` (or `phiDual_tail_ibp2`) and absorb `F(P_0)` in S6.

### Session result: Lemma BC, `CsubUp`, `B1` (branch `lean-fiveu-e4`, commits 77c13bfe .. 8aa7ae4a; all modules `lake build` clean, guards `[propext, Classical.choice, Quot.sound]`)

New leaves in `FiveTerm/`: `UpperRegRootLip` (`regRoot_lip`), `UpperAmpLimit` (`ampB0`, `ampB0_smooth`, `ampB_close_ampB0` = BC), `UpperB0rawHolo`, `UpperAmpLimitB0`
(`B0_eq_ampB0`, `B0ev_eq_evenPart`, `ampB0_oddPartI_saddle`), `UpperAmpOdd` (`ampB0_oddPartI_zero`: `Õ_0(-a;a)=0` for complex `a`), `UpperB1Small`
(`gamma1Fun_small`, `upperB1_small`), `UpperDivQLemmas` (`divQ_sub`, `divQ_comm`, `norm_divQ_sub_le`, `divQ_self`), `UpperCsubSecant` (`divQ_ampB0_eq`, `csub_secant_close`).

Statement issues found:
1. **E0 (ii) phase closeness.**  BC and `upperB1_small` / `csub_secant_close` need `‖ψ - ψ_0‖ ≤ ε_ψ` on the *complex* disc `|a| < r`.  `E0 (ii)` gives
   only `ψ̃ = ψ^up_δ` on real `a < 0` (plus a bound), which does not imply it.  Fix: add `‖ψ̃ - virPsi 0‖ ≤ Cδ` on the disc to `E0 (ii)`, or prove it from the
   explicit formula `ψ^up_δ - ψ_0 = (arctan y - arctan((1-δ)y))/(2 s_*)` (holomorphic in `a`) plus the identity theorem.
2. **`CsubUp` precision.**  `csub_secant_close` has the coarse error `O(δ + 1/k + M + ε_ψ + Ψ/c + |σ²|)`, linear in `M` (so `O(λ)`).  The TeX's `O(δ + c⁻¹)` needs
   the Hermitian structure of `F` (`F(i/2)=0`, `Re F = 0` on the edge, `F(-b̄)=conj F(b)`: `conj e^{F b̄} = e^{iθ₁}`, `θ₁ = sϑ₁(s²,a)` odd) and the cross-term identity
   `upperCfu_cross_term`; the nodes `-â, -σ²` kill `q(q+a)W_×` only after that.  Not formalised.  Coarse `O(λ)` is enough for `Ẽ` at order `c^{-1/3}·λ = c^{-2/3}`
   if `M ≲ c^{-1/3}`, `ε_ψ ≲ δ`.  Also `|σ_δ²| ≲ δ` (needed to read `τ = σ_δ²`) is not proved here.
3. `B1` bound is `C(δ + 1/k + M + ε_ψ + Ψ/c)` with `Ψ/c = O(1/c)` as in the TeX, but `M = O(λ)` gives `c^{-1/3}`, not `c^{-2/3}`, unless `M` is `O(c^{-2/3})`
   (the comb remainder is only `O(λ)` in E0): E4's `|B1| + |B1'| ≤ C c^{-2/3}` needs the finer `Õ_0`-expansion of the `F` term (again the Hermitian structure).
Not done: `C²`-closeness of `ampB - ampB0` (corollary of BC by Cauchy on a smaller polydisc).

## S1-S2 (IBP agent)

Branch `lean-fiveu-e4-ibp`, new leaves `FiveTerm/UpperIbp{Phase,AmpReg,AmpCauchy,AmpBound,Deform,ChartChain,TailAssembly}.lean`.

- Contours: the TeX arcs are polygonal; the Lean version deforms along the vertical rectangle `±s₁ + i[0,d]`, top `[-s₁,s₁]+id`
  (one Mathlib Cauchy lemma, `upperIbp_rect_deform`). Arc conditions `-s₁²/2 ≤ â`, `d ≤ s₁/2` give `Im φ_s = t(â+s₁²-t²/3) ≥ 0` and `|â+s²| ≥ s₁²/4`.
- The real-ray phase bound `φ' ≥ c(1+|u|)` is proved (`upperPhase_deriv_ge`) but only a constant lower bound `m` is used downstream.
- Holomorphy gap: `upperAmp` is holomorphic only up to `Im b < 1/2 + η_δ` (η_δ depends on δ), not on the whole half strip `|Im u| ≤ 1/16`.
  The Lean proof uses `upperAmpOut = (1-(1-δ)ζ_D)^{-1/2}·smoothAmp F k`, holomorphic on the outer half strips `|Re b| ≥ ρ₀`, `|Im b-1/2|<1/16`,
  equal to `upperAmp` on the edge `Im b = 1/2`; this needed a new regulariser lower bound there (`upperIbp_reg_lower`, uniform in δ ∈ (0,1/40)).
  The constant in `upperAmp_edge_oscAmpBound(_left)` is independent of δ, k, F, v₀; hypothesis only `‖F‖ ≤ M` on `|Im b-1/2|<1/16`.
- Left tail is the mirror image (phase odd, edgeF even); `upperIbp_left_tail` is stated for the original orientation with `BL`, via reflected `OscAmpBound`.
- Corner terms cancel exactly (chart invariance `oscBd_chart_value`, `chart_phase_derivs`); `upperIbp_c11_tail` carries only the two top-arc endpoint
  functionals `F_g(P₀^±)`, `F_H(P₀^±)` plus `Top = ∫_{-s₁}^{s₁} g E_s dx`. `upperIbp_P0_small` bounds them by `(Wa/m)e^{-λ(5/12)d s₁²}` and
  `((Wa/m + 3s₁Wa/m²)/m)e^{-λ(5/12)d s₁²}`, so they are exponentially small.
- Explicit hypotheses of the concrete tail theorem (the Lemma-BC inputs, not proved here): `hg : DifferentiableOn ℂ g U`, `hlink : g(s) = B(V s)V'(s)` on ℝ,
  and `hW` (|g|,|g'|,|g''| ≤ Wa on the rectangle / vertical sides, C² bounds in the s-chart). Also assumed: the real chart `V` with
  `phiDual (V s) x' = â s + s³/3` (from `virV`, `virPhiDualC_virV_eq` on ℝ, V' > 0), `s₁ > √(-â)`, `x' < edgeF(V(±s₁))`.
- Remaining after those: discharge chart and BC hypotheses; replace `Γ_Ai` (top segment) by the full-line Airy contour (S6); combine with the uniform-in-δ constants.

### S1-S2 (IBP agent), run 2: chart/BC hypotheses discharged, concrete tail theorem, S6 (branch `lean-fiveu-e4-ibp`, commits b1362dbe .. cb9d0bc3)

New leaves (none imported by the umbrella; all `lake build` clean, no `sorry`, headline guards `[propext, Classical.choice, Quot.sound]`):
`UpperIbpChartReal` (`upperIbp_virChartReal`, `upperIbp_virChart`), `UpperIbpAmpHol` (`upperIbp_ampG_data`), `UpperIbpEdgeCont`
(`continuous_upperAmp_edge`), `UpperIbpC11Tail` (`upperIbp_c11_tail_concrete`), `UpperIbpFullLine` (`upperIbp_c11_tail_fullLine`);
`UpperIbpAmpBound` generalised in place (free Cauchy radius `r`, `v0 > rho0 + 2r`, constants `C r^-2 e^{-2 pi v0}`).

- **Branch of `(s + i sigma)^{-1/2}`** (new, matters for Cauchy balls): the principal branch has its cut `-i sigma + (-inf, 0]` *horizontal to the left* of the branch point, so
  Cauchy discs of radius `s1/2` around `-s1 + it` (t small) cross it and give constants blowing up like `1/sigma`.  Lean uses the
  downward-cut branch `e^{-i pi/4}(sigma - i s)^{-1/2}` (equal to the principal one for real `s`, `sqrtInvDown_real`), holomorphic on the whole disc
  minus `-i[sigma, inf)`; the TeX already says "holomorphic on `|Im u| <= 1/16` minus `(-i inf, -i eta_delta]`" so this is consistent, but the
  Cauchy-estimate step for `hW` should say the branch is the downward one.
- `ampG = ampB (s+i sigma)^{-1/2} e^{+i psi s}`: `ampB` carries `e^{-i psi s}` (Lemma BC), so the real-line link is exact (`g(s) = conj A(V+i/2) V'`) and the
  saddle-linear phase `psi s` is *not yet* merged into the exponent: the Top integrand has phase `a s + s^3/3` with `e^{i psi s}` inside `ampG`; the move to
  `a_hat = a + psi/lam` is exponent algebra to be done where the Laplace-Airy identities are applied.
- Quantifier structure of `upperIbp_c11_tail_concrete (M Psi)`: `r, eta0, delta0` depend on nothing; for each `0 < s1 <= 1`, `2 s1 < r`: `C_R, C_P, c = (5/12)(s1/2) s1^2`
  depend only on `s1, M, Psi`; then for all `delta < delta0` with `eta_delta < eta0`, `k, lam > 0`, `|a| <= s1^2/4`, `F` holomorphic on `bandUpper(1/8)` with
  `|F| <= M` on `|Im b - 1/2| < 1/16`, `psi_t` holomorphic with `|psi_t| <= Psi` on `ball 0 r`: real-line three-piece integral `= Top + E`,
  `||E|| <= C_R/lam^2 + C_P(1/lam + 1/lam^2) e^{-c lam}`.  So the tip window `a in [-a_*, a_*]` must be inside `|a| <= s1^2/4` (s1 small fixed, depends on the BC/chart radius `r`).
- Outer half strips use `rho0 = m s1/4` (`m` = lower bound of `V'`) and Cauchy radius `rr = min(1/64, m s1/8)`; `V(s1) >= m s1`.
- The remainder is `O(lam^{-2})` (not only `O(c'^{-3/2})` as in the TeX); lower bound `F(V s1) - x' >= F'(m s1/2) m s1/2` uses only `|a| <= s1^2/4`.
- S6: `upperIbp_c11_tail_fullLine`: for any global model `G` on `Im s = s1/2` continuous, `|G| <= W_g(1+x^2)`, equal to `ampG` on `|x| <= s1`, real-line pieces `= int_R G e^{i lam(a s + s^3/3)} dx + E`,
  `||E|| <= C_R/lam^2 + (C_P(1/lam+1/lam^2) + 2 W_g (1+2 s1^2 + 4/kappa) sqrt(pi/(kappa/2))) e^{-c lam}`, `kappa = lam s1/2`.  The far-end boundary terms `F_g(P0), F_H(P0)` are absorbed in `C_P`.
- Remaining for the Etilde clause: S5 decomposition of `ampG` on the segment into model (polynomial in `s` times `(s+i sigma)^{-1/2}`, polynomial growth => `W_g`) plus remainders `R_ev, Q_odd`
  (needs `evenPart/oddPartI` of `ampB`, `upperCfu_secant*`), S7 remainder bounds on `Gamma_Ai`, then apply `UpperCfuAiryTerms` to the model terms on the full line.

### BC precision (branch `lean-fiveu-e4`, commits 4a41720a .. HEAD; new leaves `UpperBCPhase`, `UpperBCHermitian`, `UpperBCSecant`, `UpperBCSecantE0`, `UpperBCB1E0`; all `lake env lean` clean, guards `[propext, Classical.choice, Quot.sound]`)

Done.
* **Phase (Task 1)** `UpperBCPhase`: `ampB_close_ampB0_phase`, `upperB1_small_phase`, `csub_secant_close_phase` (the three with `ε_ψ = C_ψ δ`, hypothesis `‖ψ - ψ_0‖ ≤ C_ψ δ` on the disc) and
  `upperBC_of_E0 (E0) (E0ii')`: for every `δ < δ₀` the `Ψ_c` of `E0 (ii)` gives `ψ̃ = psiTilde psiKtip Ψ_c`, bounded, with `‖ψ̃ - ψ_0‖ ≤ C_ψ δ`, and for `r ≤ min r₀ (K τ₀)` the `B_1`
  bound `(C/r³)(1 + 1/(gammaRad r/2)) (1 + C_ψ)(δ + 1/k + M + Ψ/c)` and the coarse secant bound hold (phase hypothesis discharged).
* **Hermitian structure (Task 2)** `UpperBCHermitian`: `hermitian_odd` (`F(-w + i/2) = -F(w + i/2)` on `|w| < 1/32` from `F(-b̄) = conj F(b)` and `Re F = 0` on the real edge diameter, by the identity theorem; only the hypotheses
  on `ball (i/2) (1/32)` are needed), `conj_exp_F_chart` (`conj e^{F(V̄ + i/2)} = e^{-F(V + i/2)}` for complex `‖V‖ < 1/32`), `ampB_factor`
  (`ampB δ k F ψ s a = ampB δ k 0 ψ s a · e^{-F(V(s,a)+i/2)}` on the amplitude chart, complex `(s, a)`), `thetaChart` (`θ₁ = i F(V + i/2)`, `e^{iθ₁} = e^{-F}`), `thetaChart_neg` (odd in `s` via `virV_neg`),
  `norm_thetaChart_le` (`‖θ₁‖ ≤ M`), `thetaChart_split` (`θ₁ = s ϑ₁(s²)`, `ϑ₁ = oddPart θ₁`, `‖ϑ₁‖ ≤ M/ρ` on `‖q‖ ≤ ρ²`).  `ϑ₁` is holomorphic in `q` for each fixed `a`; joint holomorphy in `(q, a)`
  (TeX "holomorphic in (q,a)") is *not* proved (not needed below; `differentiableOn_oddPartI_param` is the template).
* **`CsubUp` precision (Task 3)** `UpperBCSecant.csub_secant_close_herm`: for `‖a‖, ‖τ‖ < gammaRad r`, `Ψ ≤ c · gammaRad r`:
  `‖[-â, -τ] Ev(ampB δ k F ψ · a) - [-a, 0] Ev(ampB0 · a)‖ ≤ C (δ + 1/k + ε_ψ + M² + Ψ/c + ‖τ‖)` (`C` depends on `r` only), under the Hermitian hypotheses on `F`.  The coarse theorem had `M` instead of `M²`.
  Proof as in the TeX (966-975): `ampB = ampB⁰ e^{iθ₁}`; `Ev(B⁰X) = Ev(B⁰)Ev(X) + q Od(B⁰) Od(X)` (`evenPart_mul`, exact); `‖Ev X - 1‖ ≤ M²`, `‖Od X‖ ≤ 2M/ρ`; `Od(B⁰) = (q + a)Õ_0 + O(δ + 1/k + ε_ψ)`
  with `Õ_0 = i [-a, q] O_0` (`ampB0_oddPartI_zero`); the cross term `q(q + a)Õ_0 Od X = (q + â)(q + τ)W + (q(a - â - τ) - â τ) W`: the first piece has *vanishing divided difference* at the nodes (`divQ_zero_of_factor`,
  Cauchy), the rest is `O(M (Ψ/c + τ))`.  Abstract form `divQ_perturb_bound`.  `UpperBCSecantE0.csubUp_secant_of_E0`: with `ε_ψ = C_ψ δ`, `k = c`, `M² ≤ C_m/c` (`M ≍ λ`, `lam_sq_le`: `λ² ≤ k_tip^{-4/3} c^{-1}`),
  `‖τ‖ ≤ C_τ δ` (`τ = σ_δ² ≍ δ²`): error `≤ C (1 + C_ψ + C_m + C_τ + K C_Ψ)(δ + 1/c)`.  This is exactly the precision the third `Ẽ` term needs.
  *Statement note*: the nodes in the Lean (as in the TeX) are `-â` and `-τ` with `τ` a free small complex number (`‖τ‖ < gammaRad r`); the identification `τ = σ_δ(a)²` and `|σ_δ²| ≲ δ²` is *not* proved here (needs `sigmaDelta_two_sided`, see Task 5).
* **`B_1` (Task 4)** `UpperBCB1E0.upperB1_precision_of_E0`: `|B_1| + |B_1'| ≤ C c^{-2/3}` on `[-A, A]`, `A < gammaRad r / 2`, from `E0, E0ii'`, `k = c`, `M ≤ C_m c^{-2/3}`, `δ ≤ C_d c^{-2/3}`, `Ψ/c`.
  **Observation (confirms the prototype's verdict 2):** no Hermitian input is needed for `B_1`: `M = O(λ) = O(c^{-2/3})` is already of the target order; the only obstruction was `ε_ψ` (now `C_ψ δ` by `E0ii'`).  With `δ = K_δ c^{-1} log c ≪ c^{-2/3}` the hypothesis `δ ≤ C_d c^{-2/3}`
  holds for large `c` (`delta` is `K_δ c^{-1} log c`); the hypothesis-free strongest form is `upperB1_small_phase`: `C(δ + 1/k + M + Ψ/c)`, i.e. `C(c^{-2/3} + δ)` as in the TeX line 971 / design 4.7.  The TeX statement
  "`B_{0,odd}(-â; a) = (a - â) Õ_0(-â; a) = O(c'^{-1})`" is what `Ψ/c` encodes.
* The old `E4` shell `|B_1(a(x))| + |B_1'(a(x))| ≤ C c^{-2/3}` is therefore dischargeable by `upperB1_precision_of_E0` once `a(x)` lies in `[-A, A]`, `A < gammaRad r/2` (window in the tip chart) and `M ≤ C λ` (`upperCfu_comb_data`).

### S5-S7 (IBP agent), branch `lean-fiveu-e4-ibp` (commits bb141430 .. HEAD; new leaves `UpperIbp{Cutoff,Model,Split,S5,Airy,RegI,EtildeBound}`; all `lake build` clean, no `sorry`, guards `[propext, Classical.choice, Quot.sound]`)

**Done (exact statements).**
* `UpperIbpCutoff`: `exists_cutoff_extension` (continuous model `m` with `‖m‖ ≤ W_m(1+x²)` plus the true amplitude `g` on `|x| ≤ 3s₁/2` give a global continuous `G = m + χ(g-m∘clamp)` with `G = g` on `|x| ≤ s₁`, `G = m` outside `3s₁/2`).
* `UpperIbpModel`: `secant_decomp` (`B(s) = C₀ + (s²+â)C₁ + (s²+â)(s²+σ²)R_ev(s²) + i s B₁ + i s(s²+â)Q_odd(s²)` for `B` holomorphic on `ball 0 r`, nodes in `ball 0 (r²/4)`; radii `secR = r²/4`, `secS = 9r²/16`), `sec_remainder_bounds` (`‖R_ev‖ ≤ 93M/r⁴`, `‖Q_odd‖ ≤ 4M/r³` on `‖q‖ ≤ r²/8`),
  `ampG_eq_model_add_rem` (`ampG = modelAmp + remAmp`), `norm_modelAmp_line_le`, `continuous_modelAmp_line`.
* `UpperIbpSplit`: `integral_cutoff_split` (`∫_ℝ Gφ = ∫_ℝ mφ + ∫_{-s₁}^{s₁}(g-m)φ + E₂`, `‖E₂‖ ≤ s₁ D e^{-λ(5/12)(s₁/2)s₁²}`).
* `UpperIbpS5`: **`upperIbp_s5`**: for `(M,Ψ)`: `r ≥ rs > 0, η₀, δ₀`; for `s₁ ≤ 1`, `20 s₁² ≤ rs²`: `C_R, C_E, c` with, for all admissible `(δ,k,λ≥1,a,ψ,F,ψt)` (`|a| ≤ s₁²/4`, `Ψ ≤ λ s₁²/4`, `ψt(a)=ψ`):
  `edgePieces δ k λ a s₁ F = modelInt + remInt + E`, `‖E‖ ≤ C_R/λ² + C_E e^{-λ c}`.  `modelInt = ∫_ℝ (C₀+(s²+â)C₁+i s B₁)(s+iσ)^{-1/2}e^{iψ s}e^{iλ(as+s³/3)}dx`, `remInt` the same for the remainder on `[-s₁,s₁]+i s₁/2`; `â = a+ψ/λ` (`ahat`), `B = ampB(·,a)`.
  Also `sec_coeff_bounds` (`‖C₀‖ ≤ K`, `‖C₁‖ ≤ 3K/rs²`, `‖B₁‖ ≤ 2K/rs`), `model_line_bound`.
* `UpperIbpAiry` (S6): `line_rescale`, `sqrtInvDown_rescale`, `phase_rescale`, `lineT_rescaled` (`μ = λ^{-1/3}`, `s = μ i L`), `lineT0_eq / lineT1_eq / lineT2_eq`:
  `e^{iπ/4}T₀ = 2μ^{1/2} I_half(-v,τ)`, `e^{iπ/4}T₁ = -2√π μ^{5/2} J_{3/2}(v,τ)`, `e^{iπ/4}T₂ = 2√π μ^{3/2} K₁(v,τ)` with `λμâ = -2^{2/3}v`, `τ = σ/μ`, `K₁ := K1ker` (`∫_0^∞ t^{-1/2}e^{-τt}Ai'(t-2^{2/3}v)dt`);
  `modelInt_split` (`∫ model·φ = C₀T₀ + C₁T₁ + B₁T₂`, exponent algebra `e^{iψ s}e^{iλ(as+s³/3)} = e^{iλ(âs+s³/3)}` included).  Numerically checked (mpmath, `λ=50, â=0.01, σ=0.02, d=0.5`): all three identities hold to 1e-10.
* `UpperIbpRegI`: `regI_scalings`, **`upperIbp_regI_decomp`** (`H = P₀c^{1/3}I_half(-v,τ) + S₀c^{-1/3}J₃₂(v,τ) + O₀K₁(v,τ) + R`, `|R| ≤ √(2c/(3x))(‖remInt‖+‖E‖)`, `P₀ = 2√(2/(3x))Re C₀`, `S₀ = -2√(2π/(3x))Re C₁`, `O₀ = 2√(2π/(3x))Re B₁`; `v = -c^{2/3}â/2^{2/3}`, `τ = c^{1/3}σ`),
  **`upperIbp_etilde_decomp`** (the E4 `Ẽ` *exactly* equals `(P₀-C_pre)c^{1/3}I + (S₀-C_sub)c^{-1/3}J + O₀B₁(K₁-2πAiAi'·1_{1≤v}) + R`), `secC0_eq_gammaFun`, `secB1_eq_gamma1Fun`, `cpreScale_secC0_eq_cpreExp` (`P₀ = cpreExp` when `k = c`).
* `UpperIbpEtildeBound`: `etilde_bound_arith` (the `v > -1` clause of E4 from the five named inputs below, pure real arithmetic).

**Named inputs still open for `E4`'s `Ẽ`** (none is hidden in a hypothesis restating the conclusion):
1. `hHank`: `H = √(2c/(3x)) e^{iπ/4}·edgePieces` with `k = k_x = 4πcx/3`, `λ = c`, `a = a(x)`.  `upperCfu_hankel_of_e1_e2` gives the integral over all of `ℝ`; the split at `±V(s₁)` needs integrability of the edge integrand, and `(virXPrime a).re = x` (E0).
2. **`k` mismatch (statement issue):** `E4`'s `C_pre` is `cpreExp δ c c`, i.e. built with `k = c`, while the Hankel identity has `k_x = 4πcx/3` in `1+ε_H(k b)`.  `P₀^{(k_x)} - C_pre = O(c^{-1})` is needed (a Lipschitz-in-`1/k` statement of BC; not proved).  Either define `C_pre` with `k_x` in E4/`E0..` or add this one-line link.
3. `C_sub` precision: `|S₀ - CsubUp| ≤ C(δ+c^{-1})`.  Only the coarse `csub_secant_close` exists (`O(δ+1/k+M+ε_ψ+Ψ/c+|σ²|)`, linear in `M = O(λ)`); `ECsubReg` of the A5 branch states exactly this.
4. `|B₁| ≤ C c^{-2/3}` (`upperB1_small` is `O(c^{-1/3})` for the same reason: needs the Hermitian cross-term `θ₁`) and the **`K₁` bounds** (not in the tree): `|K₁-2πAi(-v)Ai'(-v)| ≤ Cτv^{-1/2}` (`v≥1`), `|K₁| ≤ C` (`v<1`), and for the lobe `|K₁| ≤ Ce^{-|v|^{3/2}/C}` (`v ≤ -1`).  Also `|I_half| ≤ C(1+v₊)^{-1/2}`, `|J₃₂| ≤ C((1+v₊)^{1/2}e^{-2^{2/3}τv₊} + (1+v₊)^{-1})` from `E4b`.
5. **S7**: `√(2c/(3x))(‖remInt‖+‖E‖) ≤ C(c^{-2/3}(1+v₊)^{-1/2} + c^{-1} + c^{-4/3}log c(1+v₊)^{1/2}e^{-2^{2/3}τv₊})` (`v>-1`); lobe `C(c^{-2/3}e^{-|v|^{3/2}/C}+c^{-3/2})`.  `‖E‖`-part is done (`C_R/λ²·√c = O(c^{-3/2})`, exp. small terms).
6. identification `v_{E4} = κ_comb σ̂(x) = -c^{2/3}â/2^{2/3}`: from `hatA_eq_neg_scale_tauHat` (`â = -2^{2/3}β_tip τ̂`, `τ = -a/(2^{2/3}β_tip)`) it needs `β_tip = κ_comb k_tip^{2/3}` (constants identity, not checked), and `τ_reg = c^{1/3}σ_δ(a)` is definitional.

**Why S7 is the one remaining estimate (precise obstruction).**  On the S5 line `Im s = s₁/2` the integrand of `remInt` is exponentially *large* (`|e^{iλ(âs+s³/3)}| = e^{λd(d²/3-â-x²)}`, `d=s₁/2` fixed), so `remInt` cannot be bounded where it sits.  Needed: (i) deform `[-s₁,s₁]+i s₁/2` to the rescaled contours (`Im w = 2` for `-1<v≤2`, saddle segments for `v>2`, chord `s = σ + i√â` for `v ≤ -1`) inside the disc, above the downward cut `-i[σ,∞)`, with vertical sides `±s₁+i[h,s₁/2]` where `Im Φ̂ = t(â+s₁²-t²/3) ≥ 0` (exp. small); `upperIbp_rect_deform` is the Cauchy lemma; (ii) one IBP on the new contour using `(s²+â)e^{iλΦ̂} = (iλ)^{-1}∂_s e^{iλΦ̂}` (`path_ibp_once`), with `H = [(s²+σ²)R_ev(s²) + i s Q_odd(s²)]·(s+iσ)^{-1/2}`, `|H'| ≲ |s+iσ|^{-1/2}` (the `(s²+σ²) = (s-iσ)(s+iσ)` cancels one power; Cauchy bounds for `R_ev', Q_odd'` from `sec_remainder_bounds` on a smaller radius); (iii) the weighted Gaussian integral `∫|w|^{-1/2}e^{-c|…|}` on each contour.  For `-1 < v ≤ 2` (line `Im s = 2c^{-1/3}`): remInt `≲ c^{-1}·c^{-1/3}·c^{1/6}`, times `√c` gives `c^{-2/3}` as required; I did not start (i)-(iii).
* **Task 5 (partial)** `UpperBCSigmaTwoSided.sigmaDelta_two_sided`: `δ/C ≤ σ_δ(a) ≤ Cδ` for real `|a| < r₀`, `0 < δ < δ₀` (first clause of `ETauReg`), from the IFT equation `σ · slitSlope(-iσ, a) = β` (`sigmaHol_eq`),
  `sigmaDelta_eq_sigmaHol` and continuity of `slitSlope` at `0` (`slitSlope_zero = s_0 > 0`): `σ = β/‖slitSlope(-iσ, a)‖`, `‖slitSlope - s_0‖ < s_0/2`; no derivative of `σ̃` needed.  Consequence: `‖σ_δ²‖ ≤ C²δ² ≤ C_τ δ`, the `‖τ‖ ≤ C_τ δ`
  hypothesis of `csubUp_secant_of_E0` for `τ = σ_δ(a)²`.  Remaining for `ETauReg` (not done): (i) the same argument for complex `a` (`‖σ̃(a, β)‖ ≤ Cβ` on a complex disc, `σ̃(a, 0) = 0`) plus Cauchy in `a` gives
  `|∂_a^j σ̃(a, β)| ≤ C_j β`, `j ≤ 2`; (ii) `aOfX` is `C²` (indeed `C^∞`, `contDiffAt_virXPrime : ContDiffAt ℂ ∞' virXPrime 0`) with `|aOfX'| ≤ 1/κ` (`upperTip_chart` has `ContDiffAt ℝ 1` only; upgrade via `ContDiffAt.to_localInverse` and `aOfX_eq_of_unique`) and a uniform
  bound on `aOfX''` on the window; (iii) the chain rule `f = c^{1/3} σ̃(aOfX(·), β)`, `f' = c^{1/3} ∂_aσ̃ · aOfX'`, `f'' = c^{1/3}(∂_a²σ̃ (aOfX')² + ∂_aσ̃ aOfX'')`, each `O(c^{1/3}δ) = O(c^{-2/3} log c)`;
  (iv) assembly over the `UniformEst` shell (`rs`, `ν_0` small enough that `[x_-, x_split]` lies in the chart `|x - ξ_*| < r`; `xsplit` near the tip is `UpperXsplitNear`).

### S7 (IBP agent), branch `lean-fiveu-e4-ibp`, session 3 (new leaves `UpperIbp{Hankel,KLink,K1,Envelope,EtildeClause}`; `lake env lean` clean, guards `[propext, Classical.choice, Quot.sound]`, no `sorry`)

Merged `lean-fiveu-e4` (BC precision files `UpperBC*`, `UpperAmpLimit`, `UpperEstimatesA5` now built in this worktree).

**Done.**
* `UpperIbpHankel`: `upperAmp_edge_integrable` (the edge integrand `conj A(u+i/2) e^{iλφ(u;x')}` is integrable on `ℝ`: continuity + the two
  `e^{-2π|u|}` tails of `upperAmp_edge_oscAmpBound{,_left}`), `edgePieces_eq_full` (`edgePieces = ∫_ℝ`, any split points), `upperIbp_hHank`
  (the `hHank` hypothesis of `upperIbp_regI_decomp` from the full-line Hankel identity of `upperCfu_hankel_of_e1_e2` and `(virXPrime a).re = x`).
* `UpperIbpKLink` (item 2): `ampB_k_close` (`‖ampB δ k F ψ s a - ampB δ k' F ψ s a‖ ≤ C e^{M+Ψ r}(1/k + 1/k')`, `k` enters only through
  `1 + ε_H(k b̄)`, `‖ε_H‖ ≤ 1/k`), `gammaFun_k_close`, `cpreExp_k_close` (`|cpreExp δ k c - cpreExp δ k' c| ≤ cpreScale x · C e^{M+Ψr}(1/k+1/k')`).
  With `k = 4πcx/3 ≥ c·(4π x/3)` this is `O(1/c)`; `C_pre` and `E4` are unchanged.  NOT yet done: the same `k`-links for the secant coefficient
  `secC1` (`divQ`, via `sec_coeff_bounds` applied to `ampB^{k} - ampB^{k'}`, `divQ_sub`, `evenPart_sub'`) and for `secB1` (`oddPartI_sub`), needed to
  pass `|S₀^{(k_x)} - CsubUp| ≤ C(δ + c⁻¹)` and `|B₁^{(k_x)}| ≤ C c^{-2/3}` from the BC statements (which are for `k = c`).  Same proof as `ampB_k_close`.
* `UpperIbpK1` (item 3): `k1ker_large` (`|K₁ - 2π Ai(-v) Ai'(-v)| ≤ C τ v^{-1/2}`, `v ≥ 1`, from `airyBC_bnd_W1` + `airyMomX_k1_sub` +
  `integral_rpow_neg_half_airyAi'`), `k1ker_compact` (`|K₁| ≤ C`, `v ≤ 4`), `k1ker_lobe` (`|K₁| ≤ C e^{-|v|^{3/2}}`, `v ≤ -1`),
  `k1ker_envelope`.  `UpperIbpEnvelope`: `ihalf_j32_envelope` (`|I_half(-v,τ)| ≤ C W_-`, `|J_{3/2}| ≤ C(W_+ e^{-2^{2/3}τ v_+} + W_-²)`, `v > -1`, `τ<1`) from `e4b`.
* `UpperIbpEtildeClause`: **`etilde_clause_gt`** (`v > -1` clause of `E4` for `Ẽ`) and **`etilde_clause_lobe`** (`v ≤ -1` clause), pointwise, from
  `upperIbp_etilde_decomp`, the envelopes, `e4bLobe`, and the named estimates (`P`-link `|P₀ - C_pre| ≤ C₁/c`, `S`-link `|S₀ - C_sub| ≤ C₁(δ + 1/c)`,
  `δ ≤ C₁ log c / c`, `|B₁| ≤ C₁ c^{-2/3}`, `2√(2π/3x) ≤ Cx`, and the S7 bound on `√(2c/3x)(‖remInt‖ + ‖E‖)`).  `etilde_bound_arith` was **not uniform**
  (its constant contained `log c`); it now takes `hLq : log c · c^{-2/3} ≤ 2` (`log_le_rpow_two_thirds`) and has a uniform constant.
  The lobe clause returns a decay constant `Cg' ≥ Cg`; `E4` needs `exp(-(|v|^{3/2}/C))` with the shell constant `C ≥ Cg'`, monotone.

**Statement issue (F identification, blocks `e4_of`).**  `upperE4_cpre` exports `F` only through `AmpData` (no `BD = -exp(cΦ₀ + ΔΦ - (3/2)φ + F)`), and
`upperCfu_hankel_of_e1_e2` exports its own `F` without the `BD` identity; both come from separate `obtain`s of `E2`.  The Hankel identity is needed for the
same `F` that enters `C_pre`.  Fix (one conjunct each): make `upperE4_cpre` also export `DifferentiableOn F (bandUpper (1/8))`, `BD = -exp(...)` (the third
component `-` of `hc₂` in its proof) and the pair-width `∀ k ≥ 2, |epsPrime P c k| ≤ 1/8`; then `upperCfu_hankel_of_edgeHyp` (any `F` with the `BD` identity)
and `h0Vir_edgeHankelHyp` give the Hankel identity for that `F` inside a re-packed shell.  (`F` is in fact unique: `exp(F₁ - F₂) = 1` on the connected band, `F(i/2) = 0`.)

**S7 (still open); precise reduction.**  `remInt = ∫_{-s₁}^{s₁} (s²+â) H(s) e^{iλΦ̂(s)} dx`, `s = x + i s₁/2`, `Φ̂ = âs + s³/3`,
`H = [(s²+σ²)R_ev(s²) + i s Q_odd(s²)](s+iσ)^{-1/2}` (the factor `e^{iψ s}` is absorbed in `Φ̂`).  Since `(s²+â)e^{iλΦ̂} = (iλ)⁻¹ ∂_s e^{iλΦ̂}` and `|H'| ≲ |s+iσ|^{-1/2}`
(on `Im s ≥ 0`: `|s-iσ| ≤ |s+iσ|`, `|s| ≤ |s+iσ|`), for ANY horizontal line `Im s = h ∈ (0, s₁/2]` (rectangle deformation `h ≤ y ≤ s₁/2`, vertical sides `e^{-cλ}`):
`‖remInt‖ ≲ λ⁻¹ K (λh)^{-1/2} h^{-1/2} exp(-λ h (â - h²/3))` + `e^{-cλ}`.  Choices: `h = 2c^{-1/3}` for `-1 < v ≤ 2` gives `√c‖remInt‖ ≲ c^{-2/3}`; `h = √â` for `v ≤ -1`
gives `c^{-2/3}|v|^{-1/2} e^{-(2/3)·2^{?}|v|^{3/2}}`-type decay (Gaussian `e^{-λ√â x²}`, saddle `s = i√â`).  For `v > 2` a horizontal line gives only
`c^{-2/3} v^{1/4}` (growth) — the target `c^{-2/3}(1+v)^{-1/2}` needs the saddle contour through `s = ±√|â|` (steepest descent `s = ±√|â| + e^{±iπ/4}t`,
`|e^{iλΦ̂}| ≲ e^{-λ√|â|t²}`) and a second integration by parts away from the saddles.  Needed ingredients not in the tree: holomorphy of `secRev`, `secQodd`
(only their sup bounds `sec_remainder_bounds` exist) for Cauchy bounds of `R_ev'`, `Q_odd'`; derivative of `sqrtInvDown` on `Im s ≥ 0`.

### ETauReg (branch `lean-fiveu-e4`, commits aedba66f .. HEAD; new leaves `UpperTauChart`, `UpperTauChain`, `UpperTauWindow`, `UpperTauReg`, `UpperBCWindow`, `UpperCsubReg`, `UpperCsubHolo`; all `lake build` clean, guards `[propext, Classical.choice, Quot.sound]`, no `sorry`)

**Proved (exact statements).**
* `UpperTauChart.aOfX_c2`: `∃ r κ B > 0`, for `|x-ξ_*| < r`: `ContDiffAt ℝ 2 aOfX x`, `κ|a(x)| ≤ |x-ξ_*|`, `|a'| ≤ 1/κ`, `|a''| ≤ B` (local inverse of `Re x'` at order 2, then compactness for `a''`).
* `UpperTauChain`: `norm_deriv_le_of_ball`, `real_chain_bounds` (`g` holomorphic, `‖g‖ ≤ M` on `ball 0 ρ`, `u` real `C²`, `|u| < ρ/4` ⟹ `x ↦ Re g(u x)` is `C²` with `|H'| ≤ (2M/ρ)|u'|`, `|H''| ≤ (8M/ρ²)|u'|² + (2M/ρ)|u''|`), `sigmaHol_complex_bound` (`‖σ̃(a,β)‖ ≤ C‖β‖` on a complex bidisc, `σ̃(·,β)` holomorphic there).
* `UpperTauWindow.tau_window`: `∃ r₁ δ₀ C`, `∀ s δ x`, `0<δ<δ₀`, `|x-ξ_*|<r₁`: `δ/C ≤ σ_δ(a(x)) ≤ Cδ`, `y ↦ s σ_δ(a(y))` is `C²` at `x`, `|f'|, |f''| ≤ C|s|δ`.
* `UpperTauReg.etauReg_of_E1 (h1 : E1) : ETauReg` — **ETauReg is proved exactly as stated in `UpperEstimatesA5.lean`, from `E1` only** (E1 enters only through `xsplit_lt_of_E1`: `x_split < ξ_* + r_1/2`; the E0 chart facts are proved: `upperTip_chart`, `aOfX_c2`).  Also `within_bounds` (pointwise `C²` bounds ⟹ `derivWithin`/`iteratedDerivWithin 2` bounds on `Icc`, including the degenerate/singleton case where `derivWithin` is junk `0`).
* **`UpperCsubHolo.ecsubReg : ECsubReg`, unconditional.**  Key observation: with `w_t = ρ e^{2πit}`, `ρ < r`, the Cauchy form of the even part (`cauchyEven_eq`) makes the secant function *division-free*:
  `G(a) = (B0ev(0;a) - B0ev(-a;a))/a = ∫_0^1 ampB0(w_t,a)/(w_t² + a) dt` (`‖a‖ < ρ²`), holomorphic by `contDiffAt_segInt_nat` with `n = 1` (complex `C¹` = holomorphic; so the joint `C¹` of `ampB0_smooth` suffices, no `C²` of `ampB0` needed), and `G(0) = ∂_q B0ev(0;0)` by the slope limit of the Cauchy integral.  `UpperCsubReg.ecsubReg_of_holo` (`C^up_sub = -2√(2π/(3x)) Re G(a(x))`, `aOfX_c2`, `real_chain_bounds`, compactness) then gives `ECsubReg`.
* `UpperBCWindow`: `divQ_radius_eq` (Cauchy radius of `divQ` immaterial for nodes in the smaller ball: the `(r/2)²` of `csub_secant_close_herm` equals the IBP branch's `secS r = 9r²/16`), `eq_psiTilde_of_agree` (identity theorem: any holomorphic `ψ` on `ball 0 r ⊆ ball 0 (Kτ_0)` agreeing with `ψ^up_δ` on some `(-α,0)` is `psiTilde K Ψ_c` — so the `AmpData` phase of `upperE4_cpre` inherits `‖ψ - ψ_0‖ ≤ C_ψ δ`), **`csubUp_precision_of_E0`**, **`upperB1_precision_generic`**, `aOfX_abs_lt`.

**The two precision results, in the form the IBP `Ẽ` assembly needs** (`a = aOfX x`, `σ = sigmaDelta δ a`, `ψ = ψt a`, `â = a + ψ/c`, `B = ampBa δ c F ψt a`):
* `csubUp_precision_of_E0`: `∃ r₀`, `∀ r ≤ r₀`, `∃ C r_w δ₁`, `∀ δ < δ₁`, `∀ c M Ψ α F ψt` (`1 ≤ c`, `M ≤ 1`, `Ψ ≤ c·gammaRad r`, `F` holomorphic near `i/2`, `‖F‖ ≤ M`, Hermitian, `Re F = 0` on the edge, `ψt` holomorphic on `ball 0 r`, `‖ψt‖ ≤ Ψ`, `ψt = psiUp δ` on `(-α,0)`), `∀ x`, `|x-ξ_*| < r_w`:
  `|-2√(2π/(3x)) · Re divQ (evenPart (fun s => ampB δ c F ψt s a)) ((r/2)²) (-(a + ψt a/c)) (-(σ²)) - CsubUp x| ≤ C (δ + 1/c + M² + Ψ/c)`.
  This is `|S₀ - CsubUp x|` with `S₀ = -2√(2π/(3x)) Re secC1 B r â σ` (`secC1 B r ah σ = divQ (evenPart B) (secS r) (-ah) (-σ^2)`; use `divQ_radius_eq` with `R₁ = (r/2)²`, `R₂ = secS r`, `ρ = r²`).  With `M ≤ C_m λ`, `M² ≤ C_m² k_tip^{-4/3} c^{-1}` (`lam_sq_le`) and `Ψ` bounded this is `C'(δ + 1/c)`.  The nodes are `-â`, `-σ_δ(a)²` **exactly** (`τ = σ_δ(a)²`; `‖τ‖ ≤ C_0² δ` from `sigmaDelta_two_sided`, `‖τ‖ < gammaRad r` for `δ < δ₁`).
* `upperB1_precision_generic`: same hypotheses plus `δ ≤ C_d c^{-2/3}`, `M ≤ C_m c^{-2/3}`: for every `A < gammaRad r/2` there is `B1 ∈ C¹(ℝ)` with `B1 =ᶠ b1Exp δ c c F ψt` (`= Re gamma1Fun = Re secB1`, `secB1_eq_gamma1Fun`) near every `a ∈ [-A, A]` and `|B1| + |B1'| ≤ C (1 + C_d + C_m + Ψ) c^{-2/3}`.  With `aOfX_abs_lt` (`|a(x)| < ε` for `|x-ξ_*| < r_w`) the window `x ∈ [ξ_* - r_s, x_split]` has `a(x) ∈ [-A, A]`.

**Statement notes / issues.**
1. `ETauReg` needs `E1` (window inside the chart); it is not provable from `E0` alone.  `C` in `etauReg_of_E1` is `C_w(1+K_δ)`, i.e. it depends on `K_δ` through `P0`, as the shell allows.
2. For `S₀` the consumer must pass the `AmpData` phase *with the agreement hypothesis `ψt = psiUp δ` on some `(-α, 0)`* (`AmpData` has it); closeness to `ψ_0` is then derived (not an extra hypothesis).
3. The `C_pre` `k`-mismatch (`k = c` in `C_pre` vs `k_x = 4πcx/3` in the Hankel identity) from the S5-S7 notes is **not** addressed here.
4. `csubUp_precision_of_E0` error has `M²` (not `M`) and `Ψ/c`: the `M²` is what Hermitian structure buys (`csub_secant_close_herm`).
5. `ECsubReg` is proved with `C²` on `[ξ_* - r_0, ξ_* + r_0]` incl. `a(x) = 0`; the junk-value of `derivWithin` on a singleton is handled in `within_bounds`.

### S7 (IBP agent), session 4: merge of lean-fiveu-e4 and remaining steps
- Merged `lean-fiveu-e4` (f3a628ec, clean, disjoint files). Available discharges for the clause hypotheses of `etilde_clause_gt`/`etilde_clause_lobe`:
  S-link <- `csubUp_precision_of_E0` (nodes -(a+psi/c), -sigma^2, radius (r/2)^2 via `divQ_radius_eq` to `secS r`), B1-link <- `upperB1_precision_generic`
  (needs `delta <= Cd c^{-2/3}`, `M <= Cm c^{-2/3}`; `delta = K log c / c` satisfies it), `etauReg_of_E1`, `ecsubReg`, `eq_psiTilde_of_agree`.
  Not wired yet: the shell algebra of `e4_of` (UniformEst unpack/repack, F identification, tau < 1/delta, |a| <= s1^2/4 constants).
- Remaining for E4: (i) S7 `hRem` bound (generic horizontal-line IBP lemma; draft `upperIbp_line_ibp_bound` was started and removed since unfinished; `hasDerivAt_cubicPhase`
  needs `convert ... using 2; funext; simp [Pi.add_apply]; ring` for the `Pi.add` form), needs holomorphy of `secRev`/`secQodd` and the derivative of `sqrtInvDown`;
  (ii) k-links for `secC1`, `secB1`; (iii) `e4_of`.
