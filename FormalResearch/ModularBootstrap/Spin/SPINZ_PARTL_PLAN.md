# SPIN-Z Part L Plan: Proving `SpinZSlackL8` in Lean

agy plan 2026-12-04, revised after an independent review (Codex gpt-6.2-sol); section 5 gives the corrections and the current package order, and wins over sections 1-4 where they differ.

**Done:** L1a (`Spin/SpinZSlitRow`, `Spin/SpinZSlitL1`: `spinZ_eqL19`, `spinZ_eqF29`); Lemma H$'$ at `s = 0` (`Special/AiryCftLemHp`: `airy_lemHp`, `airy_lemHp_class`, composing with `airy_sign_uncertainty`). L2 (`Spin/SpinZ{SlitJensen,EqL21,EqL16,EqL17,FullPairing}`: `eq:L20`-`L21`, `eq:L16`, `eq:L17`, full-class `mu_ref` pairing and `eq:L13`, so `L.0b`(3) is complete); L1b(i) (`Spin/SpinZSlitPJ`: `isl:eq-F29a` for `0 <= b_t <= B_0`); L1b(ii) (`Spin/SpinZEqL18a`, `SpinZEqL18`: `eq:L18a`, `eq:L18`; `spinnotes:L3` complete).; L3a (`Spin/SpinZ{UOrig,F3Mono,F3LowEnergy,F3FarStrip,F3Interior,F3Compare}`: `isl:F3`(1)-(3), `U_orig` by the folded Poisson formula, unique zero, interior negativity and `U^{(b_t)} < U^{(0)}`); K4a bridge (`Spin/SpinZSzF12Diff`, `SpinZK29`: two-sided differentiability of `szF12 κ` on `(-κ/2, κ/2)`, `eq:K29` from `k4a_quad`, `k4a_far` antitonicity).; L4a (`Spin/SpinZ{MultiplierLocal,WienerExp,EqK13}`: `eq:K12`/`eq:K13` for `P4Data` under `‖w‖ < 1`, `‖q_*‖ ≤ 1`, the Wiener bound `∑‖m_n‖ ≤ exp(|c| W)` for any symbol with summable Taylor coefficients, and `multCoeff_convolution`/inversion for symbols holomorphic only on a ball).; L4b (`Spin/SpinZ{WienerH13,EqK14}`: `isl:eq-H13` for any symbol holomorphic on a disc of radius `> 1` with ℓ¹ Taylor coefficients `≤ W` (no polynomial truncation: `bromwich_series_N`, `bromwich_subtracted_N`, `coreA`, `coreB` take summable data), `isl:eq-H6`, `H7`, `H15` in Wiener form, and `eq:K14` for an abstract `P4Data` (`spinZ_eqK14_paper`, `Δ ≤ 2/25`, hypothesis `W ≤ C_W(1+u)`); the edge majorant is an arbitrary pointwise `Emaj`, matching `IsEdgeMaj`).; L5a (`Spin/SpinZFStarPos`: `FStarHat_differentiableOn` (descent of `F_*` + `zetaB_surj`), `FStarHat_re_pos`, `norm_exp_neg_FStarHat_lt_one`, `one_sub_exp_neg_FStarHat_re_pos`, `FStar_re_pos`; `Spin/SpinZBCoth`: patched `bCoth` (`= 1/π` at 0), holomorphic on `|Im b| < 1`, even, real-symmetric, linear growth). L3b (`Spin/SpinZTip{Abstract,Poisson,Slit,Critical}`: `eq:L30` as `tip_poisson_expansion`; `eq:L29a`/`L29b` for abstract data `TipHyp G f r M N` with `tipW` holomorphic, odd, Taylor remainder `tipCbound r M N`; the concrete slit chart identity `tipW_zetaB_eq` (`𝒲(ζ_{b_t}(b)) = 12(L_Δ(b)+U_orig(b))`), `tipC1_eq` (`c₁ = 12 C₁^orig`), `exists_tipHyp`, and `tipC3_xiStar` (`c₃(ξ_*,0) = -32/(3π)`); `Spin/SpinZTip{UnifG,UnifF,Unif}`: the uniformity half of `eq:L29b`: `tipGc_uniform` (joint holomorphy of `tipG` in `(A,Δ,z)` near `(1,0,0)` via the open slit-plane chain `TipGood`, sup bound and Cauchy-Lipschitz in the parameters), `tipF_lip` (`|f_{A,Δ}(v) - f_{1,0}(v)| ≤ L(|A-1|+Δ)` uniformly in `v ∈ [0,1)`), `tipC3_sub_le`, **`tip_uniform`** (one `(δ,r,M,N,C)`: `TipHyp` for all `|A-1|<δ`, `0 ≤ Δ<δ`, and `‖c₃(A,Δ) + 32/(3π)‖ ≤ C(|A-1|+Δ)`), `tip_uniform_taylor`).; F1 (`Spin/SpinZFiniteBC`: `isl_finite_b_of_lower`, `isl_finite_c_of_lower`, `spinIntLimit_tendsto`, `spinLagThrN_ge_certified`, `spinLagThrN_antitone`; `isl:finite`(b)-(c), conditional on `SpinZLowerBound` only for the lower bound and the positivity of `T^B`; the limit `lim_N = inf_N = Delta^B_best(Omega_0^Z)` is unconditional given `0 < T^B`, from `spinDLPii`). L5b(i) (`Spin/SpinZK1Growth`, agy, reviewed: the global `P_4` symbol `p4DataHat` on the reference chart from the descended `bCothHat` and `FStarHat`, equal to `p4Slit`/`p4Edge` on the slit/edge; `eaHat_re_pos`, `norm_p4DataHat_w_lt_one` (`K.1`(1), from `k1_pos` only); corner bounds near `ζ = −i`; `W_4 = O(1+|Re b|)` with one constant for all `b_t` (`p4DataHat_W_zetaB_le`) and on the edge (`p4Edge_W_le_edgeU`), `K.1`(2); `p4MultSlice` holomorphy, symmetries, growth and the damped upper Poisson–Jensen inequality; `p4Edge_eqK14_paper`; interior inversion `p4MultSlice_inversion`, `K.1`(4)). L6 (`Spin/SpinZTipAverage`, `Spin/SpinZTipMM`, `Spin/SpinZL6Circle`): **`tip_average`** (`eq:L-tip-average`: Möbius–Jensen disc averaging of an abstract circle bound with chart `Re ζ ≥ c₀|b-(t+r)|/(2√r)`, `|ζ| ≤ c₁√r`) and **`tip_average_scaled`** (`eq:L-scaled-tip`, and with `d = 1` `eq:L29c`: scaled radius `r = ε²d`, `σ ≥ cs d`, `D₃ ≤ B`, `D₂ ≤ B√d`); the small-spin `σ` inputs of `eq:L-scaled-tip` (`Spin/SpinZSmallSpin`: `szF12_small_spin` `f_κ(Δ) ≤ d₀Δ - 58.8Δ² - 7δ` from `eq:K29` and `∂_κ f_κ ≥ 7`, `szD0_le_five`, `szF12_le_neg_two_d` (`δ ≥ Δ`: `f_κ ≤ -2d`), `smallSpin_sigma_ge_seven` (`0<Δ`, `δ ≤ Δ`: `12C₁^eff ≤ -7d` from `k4a_quad`, `k1_edge`, `k1_slit`), `le_sqrt_delta_add_sq`, `smallSpin_D2_le`); the square-root chart lemma (`Spin/SpinZChartSqrt`: `zetaB_chart`, `zetaB_chart_uniform` — `Re ζ ≥ (√v₀/2)|b-(b_t+r)|/(2√r)`, `|ζ| ≤ √M √r` on `|b-b_t| = r`, uniform for `b_t ∈ [β₁,β₂]`, via `ζ² = sV(s)`, `s = b_t-b`, `V` real-symmetric with `Re V ≥ v₀/2`, `|Im V| ≤ L|Im s|`; `zetaB_differentiableOn_disc_slit`; `Spin/SpinZChartSqrtW`: the `w = √(b_t-b)` chart `χ(w) = w√V(w²) = ζ(b_t-w²)`, `χ'(0) = √(2π tanh πb_t)`, `chiW_divided_difference`, `chiW_re_sub_le`) and its instantiation `Spin/SpinZTipAverageChart` (`tip_average_zetaB`, `tip_average_scaled_zetaB`, `hcirc` still a hypothesis); **L6 circle bound done** (`Spin/SpinZL6Circle`): `circle_bound`/`circle_hyps` give the norm-form `hcirc` of `tip_mm_zetaB` / `tip_mm_scaled_zetaB` for the `P_4` symbol (`‖H_j(b) e^{12aL_Δ(b)}‖ ≤ C T (1+(Re ζ)⁻¹)^P exp(a(-σ Re ζ + D₃‖ζ‖³ + D₂‖ζ‖²))`, `σ = circleSigma`, `D₃ = ‖c₃‖ + C_b + ‖Eh‖₁`, `D₂ = (6/v₀²)(B₁ + ∫|Tm|/v²) + K'Δ`) from `spinZ_eqF29a` applied to the subtracted row `rowG` with the `eq:K14`/`eq:K15` boundary data (`edgeRow_bound`, `slitRow_bound`), `p4MultSlice_inversion` with the tip Cauchy bound (`h8F_bound_of_rows`) and `eq:L29a`/`eq:L30` (`exponent_bound`); `tip_average_p4`, `tip_average_scaled_p4` conclude `eq:L-tip-average`, `eq:L-scaled-tip` in norm form; bridges `EhOf`, `circleSigma_ge`, `circleD2_le_sqrt` to `smallSpin_L6iii_inputs`. It is conditional on `K1PosHyp`, `TipHyp` at `(A,Δ)` and the `CircleData` hypotheses (measurable clamped representatives `Tm`, `Eh` of the `k1_slit`/`k1_edge` witnesses with linear caps), and the instantiation is `Spin/SpinZL6Scaled` (`spinZ_scaledTip`, see §9). L6(iii)'s `D₂ = O(Δ)` half is closed by `circleD2_le_sqrt`. L5b(ii) (`Spin/SpinZK1Slit`, agy, reviewed: `eq:K15` in witness form — unnormalised `spinZ_eqK15_witness` (rate `a²`), normalised via `S_raw = S + Re H` (`spinZ_eqK15_norm_witness`), admissible Cauchy witness (`spinZ_eqK15_of_admissibleCauchy`), and directly from the certificate predicate `IsSlitMajTrial` (`spinZ_eqK15_of_trial`, `_a3`); `IsP4SlitMajCauchy` adds the pole-disc condition `ρ‖w‖ < 1` that `IsSlitMajCauchy` lacks). K.2 (`Spin/SpinZK2`, agy, reviewed: `eq:K18` family `pk0P` for any `K ≥ 1`, degree `d`, real coefficients, equal to `p40Data`/`p40Fam` for `K = 4`; holomorphy and limits at `∞`; corner decay and `W = O(1+|Re b|)` (`pk0W_zetaB_le`); multiplied slice, damped upper Poisson–Jensen, `eq:K14` (`p40Fam_eqK14_majorant`), inversion; `eq:K15` with the radius-2 tail (`pk0_eqK15_of_cauchy`, `p40Fam_eqK15_of_cauchy`, with `Measurable Sm`); tip continuations `bCothTip`, `FStarTip` on `|ζ| < 1`, `pk0_tip_vanishing_order_two`, `pk0_tip_inversion_and_reinstatement_cost`; no `k1_pos`). **L6(iii) done** (`Spin/SpinZNearTipSlit`, `Spin/SpinZTipJet`, `Spin/SpinZSmallSpinInputs`): the near-tip slit cap `T_{A,Δ}(v) ≤ CΔ²v²` for `0 < v ≤ v₁` (`slit_trial_cap`, `κ ≤ κ_*`, `0 < Δ ≤ 1`, from `slit_point_bound` = `eq:K16` at `ζ = -iv`, then `trial_opt`), the clamping `slit_clamp`/`slit_clamp_k1`, the inversion constant `K = O(Δ)` (`p4_tip_jet` = `eq:L-symbol-jet`, `p4_tip_inversion_cost`), and the assembly **`smallSpin_L6iii_inputs`**: for `0 ≤ δ ≤ Δ ≤ 1/20000` one pair `Em`, `Tm` (the `k1_edge` majorant and the clamped `k1_slit` majorant) with `12C₁^eff ≤ -7(δ+Δ²)` (`σ ≥ 7d`), `B_S := C_capΔ² + ∫Tm/v² ≤ (C_cap + 5.47π)Δ²`, `K ≤ c₂Δ`, and `D₂ ≤ C(B_S + c₂Δ) ⟹ D₂ ≤ C(c₁+c₂)√d` (`hD2B`); the plain case `δ ≥ Δ` is `smallSpin_plain_inputs` (`σ ≥ 2d`, `D₂ = 0`). `tip_mm_scaled_zetaB` consumes `D₂` only as the constant in the exponent `a D₂ |ζ|²` with `|ζ|² ≤ M ε² d`, i.e. `hD2B : D₂ ≤ B√d` in the same shape; no new enclosure field. L6 `eq:L-scaled-tip` is complete on the paper's full range (`spinZ_scaledTip_full`, §9). L7 (`Spin/SpinZL4Beff`, `SpinZL4Calc`, `SpinZL4NuVShift`, `SpinZL4`; §10): Lemma L.4 (`spinnotes:L4`) from `SpinZAuxEnclosure` and `SpinZEnclosures`: Part I against `dν_V` is proved (`l4PartINuV_unconditional`; the case-(b)(ii)-(iii) slice bound `L4PartIBoxSlice` is `l4PartIBoxSlice_of_enclosures`, `Spin/SpinZL4{EdgeTransport,BoxSigma,BoxTip,BoxK42,BoxK43,BoxSlice}`), Part II is `l4PartIINuV`: `spinZ_L4_core_unconditional`, `spinZ_L4_unconditional`, `spinZ_L4_thr_unconditional`, `spinZ_L4_gap_unconditional` (`eq:L22`; the `_of_box`/`L4PartINuV`-conditional forms are the same statements before the box slice was proved); the `dB_eff` half is proved outright (`eq:L25` `eqL25_xi_lower`, `plainRow_bound_all` (plain row for every `Δ ≤ 1`), `partITerm_le`, `partI_beff_bound`, `eqL24a_beff` = the `dB_eff` half of `eq:L24a`, `abs_spinEvalT_le_partSums`, `l4_core`); `L.4`(b) calculus: `szF_I_lt_82_75`, `plain_slope_gain` (`I < 82/75`, slope `> 0.9 coth/b_t`), `edge_loss_k4b/c`, `edge_envelope_lipschitz`, `exp_lower_of_logderiv`. L7 Part II against `dν_V` (`Spin/SpinZL4NuVShift`): `l4PartIINuV` (every `D`, every `K ≥ 1`), from `partIITailSum_nuV_le` (`≤ C e^{-(√2/2)(T_cut-T)} M[Φ]`), `nuV_shift_abs_le` and the integer-shift change of variables `lintegral_nuV_shift_le`; and the shared Part I transfer `partISum_nuV_le_of_slice` (a pointwise slice bound `partITerm ≤ β e^{-2Y(x')}` gives the `ν_V` integral bound). L8 part (1) (`Spin/SpinZL5Shift`: **`spinZ_eqL27`**, `spinnotes:L5`(1) `eq:L27`, the adjoint shift ratio `g(t_L-Δ_L)g(t_R-Δ_R) ≤ a^{-42} g(t_L)g(t_R)` with `g(u) = D_a(2u)/√u`, `N = 6K`, `M = 3K`, `K = ⌈10 log a⌉`, for `a ≥ 160000`, `C = 1`, unconditional; `Da_two_mul`, `nuTildeG_shift_le`, `nuTildeG_product_le`). L8 part (2), the shift step (`Spin/SpinZNuTildeShift`: `nuTildeV`, the `ν̃_V` slice measure with `nuV`'s parametrisation and density `g(t_L)g(t_R)`; `lintegral_nuTildeV_shift` (change of variables in one translation); `lintegral_nuTildeV_shift_le` (one application of `eq:L27`); `nuTildeHn_eq`, `nuTildeHn_spinEvalT` (`H_n` as `h8ShiftOp`/`h8Shift`); `spinZ_eqL28_shift`: `∑_J ∫_{t≤10a} |H_n − F| dν̃_V ≤ 7 a^{-42} ∫_{t≤10a+2(N+M)} |F| dν̃_V` for swap-symmetric measurable `F`, the seven nonidentity translations each bounded by `eq:L27`; `spinZ_eqL28_shift_integral` (`Spin/SpinZNuTildeIntegral`: `H_n` measurable, `measurable_nuTildeHn`, and the LHS written as `∫_{t≤10a} |H_n − F| dν̃_V`, `lintegral_nuTildeV_sub`)). Not done: the rest of `eq:L28` (the `Φ_vac ≥ −a^{-42}` sign bounds and `ν̃_V − ν_V`, which use `l4PartINuV_unconditional`) and `spinnotes:L6` (`eq:L29`). **Next:** the rest of L8 (`eq:L28` sign bounds, L.6), then L9–L11 per §2 and §8. One bounded step per agy run; check statements against the paper before merging.

Target: prove `SpinZSlackL8` (`Integrality/Lattice/LatReserve.lean`), discharging `SpinZLowerBound`, `isl:main` (`SpinZAssembly`, `SpinZWider`), `isl:finite`(a) (`SpinZFinite`), and Theorem INT-6 (`int5_lat_reserve`, `int6_int_spin`, `int6_int_spin_tendsto`), taking only the existing named inputs `SpinZEnclosures` and `SpinZAuxEnclosure` (`Spin/SpinZEnclosures.lean`; only `aux_d0`, `aux_plus` are needed on $\Omega_0^{\mathbb Z}$). No other named inputs are required: every standard tool (Montel, $\mathbb H$ Poisson–Jensen, Airy quadrature and sign uncertainty) is already on `master` or proved cleanly below.

---

## 1. Dependency Chain from `master` to `SpinZSlackL8`

| Paper step | Status | Master declarations (`FormalResearch/ModularBootstrap/` unless noted) | What remains |
|---|---|---|---|
| `isl:F0`, `F1`(1)–(3), `eq:L1`–`L4`, `F9`–`F11` | **Partial** (pairing: `spinZ_eqL3_strip` needs `a ≥ 100`, `6 ∣ N`; arbitrary `N` only on the odd-Laguerre span) | `Poincare/{BottomRows,RowIndex,ChiralLaplace,CommonShiftInversion,Unfolding,CrossingContinuation}`, `NumberTheory/Kloosterman`, `Spin/SpinZ{ChiralKernel,Density,DensityFactor,DensityL6,DensityF11,DensityL7,H8Shift,H8Poincare,H8Pairing}` (`spinZ_eqL3_strip`, `h8F_eq_shift_real`, `norm_h8F_le_muPlus`) | None |
| `isl:I2`(1)–(2), `eq:F20` | **Proved** | `Spin/SpinZ{VirasoroD,DensitySigma}` (`Da_lower`, `rhoV_pos`, `rhoV_ge`, `rhoSigTail_le`) | None |
| `spinnotes:L0a`(1)–(2) | **Proved** | `Spin/SpinD3V` (`spinDV`), `Spin/SpinZL0a*` (`spinZ_L0a_dense`) | None |
| `spinnotes:L0b`(1)–(2) | **Proved** | `Spin/SpinZ{NuV,BeffBound}` (`spinZ_L0b_part1`, `spinTestClass_exp_decay`), `Spin/SpinZH8{Kernel,Holo,Shift}` (`spinZ_L0b_part2`) | None |
| `spinnotes:L0b`(3) | **Partial** | `eq:L3` full class: `spinZ_eqL3_strip`; $\mu_{\rm ref}$ pairing on $\mathcal L_{\rm odd}$ + conditional on `eq:L17`: `SpinZRefCrossing` (`spinZ_muRef_pairing_oddLagSpan`, `spinZ_muRef_pairing_of_sigmaErr_bound`) | Discharge `eq:L17` via `L.3`(1)–(2) (Pkg **L2**) |
| `spinnotes:L1`(1)–(2), `L2`(1)–(3) | **Partial** (factorisation, `L11/L12`, thermal crossing proved; `L.1`(3) general-step multiplier compatibility and the full-class `L.2`(3) pairing/half-mass open) | `Spin/SpinZ{DensityFactor,DensityL6,DensityL7,VirasoroD,Narain*,Dominance*,RefCrossing,EqH13}` (`spinZ_L11_L12_narain`, `spinZ_muRef_thermal_crossing`, `eqH13_N`) | None beyond **L2** |
| `isl:F3`(1)–(3), `eq:F21`–`F23`, `eq:F-I` | **Proved** | `Spin/SpinZ{UOrig,F3Mono,F3LowEnergy,F3FarStrip,F3Interior,F3Compare}`, `SpinZSzC1*` | None |
| `isl:F4`, `eq:F29`, `eq:F29a` | **Proved** | `Spin/SpinZSlitL1` (`spinZ_eqF29`), `Spin/SpinZSlitPJ` (`spinZ_eqF29a`), `plainRow_bound_all` | None |
| `isl:H0`, `eq:H1`–`H4` | **Proved** (bounded holo) | `Spin/SpinZ{SlitChart,ChartBij,ChartSlit,ChartCover,ChartDescent,RhpPoisson,EqH2,EqH2Slit,MultiplierCauchy,MultiplierFamily}` | Log-growth `eq:H2` for $h_4, P_{4,0}(q_*)$ (**L1b**); `U_orig` defined directly as Poisson integral |
| `isl:H1`(1)–(4), `eq:H5`–`H18` | **Partial** | `Spin/SpinZ{BromwichChiral,BromwichSeries,BromwichSubtract,BromwichAlgebra,BromwichH11,EqH13}` (`eqH13_N`, `eqH13_family_N`) | Generalize `eqH13_N` to Wiener $A^+(\mathbb D)$, prove `eq:H6`, `eq:H15`, `eq:H18` (**L4**) |
| `isl:H2`(1)–(2), `eq:H25`–`H28` | **Proved** (`eq:H28` for `polyFam`) | `Spin/SpinZ{FStar*,D0Identity,SeriesInversion,MultiplierInverse,MultiplierSummable}` (`szD0_eq`, `hasDerivWithinAt_szF12_kappaStar_zero_szD0`, `multSymbol_inversion`) | Wiener-algebra `eq:H28` for $M_4, M_{4,0}$ (**L4**); `eq:H27` not needed by Part L |
| `eq:K-aux1`–`K-aux` | **Proved** (analytic) | `Spin/SpinZAux{Tangent,Poisson,Integrable,Margin}` (`aux_margin_plus` from `SpinZAuxEnclosure`) | Automatic once `U_orig` is defined by the folded Poisson integral (**L1b**) |
| `spinnotes:K1`, `K2`, `K4`, `K4a` | **Proved** (from `SpinZEnclosures`) | `Spin/SpinZ{K1Growth,K1Slit,K2,K4Clamp,TipJet,NearTipSlit,K29,CoefMult}` | None on the critical path |
| `spinnotes:L3`(1)–(3), `eq:L16`–`L18a` | **Proved** | `Spin/SpinZ{SlitJensen,EqL21,EqL16,EqL17,FullPairing,EqL18a,EqL18}` | None |
| `spinnotes:L3a`, `eq:L29a`–`L30`, `eq:L-scaled-tip` | **Proved** (from `SpinZEnclosures`) | `Spin/SpinZTip*`, `SpinZL6Circle{Gen,Box,Poly}`, `SpinZL6ScaledFull` (`spinZ_scaledTip_full`), `tip_uniform_compact` | None |
| `spinnotes:L4`, `eq:L24a`, `eq:L22` | **Proved** (from `SpinZAuxEnclosure`, `SpinZEnclosures`) | `Spin/SpinZL4*` (`spinZ_L4_unconditional`, `spinZ_L4_thr_unconditional`, `spinZ_L4_gap_unconditional`, `l4PartINuV_unconditional`; case (b) `l4PartIBoxSlice_of_enclosures` in `SpinZL4BoxSlice`) | None |
| `spinnotes:L5`–`L6`, `eq:L27`–`L29` | **Partial** | `SpinZL5Shift` (`spinZ_eqL27`), `SpinZNuTildeShift`, `SpinZNuTildeIntegral` (`spinZ_eqL28_shift_integral`), `SpinZL5Diff` (`spinZ_diffV_le`), `SpinZL5Sign` (`spinZ_L5_eqL28`), `SpinZL6Box` (`spinZ_L6_eqL29_slice`, `spinZ_L6_eqL29_of_missing`: `eq:L29` in slice form from `L6OutsideBox`; `l6_rangeI` (range (i), from `spinZ_scaledTip_poly_full`), `l6_rangeIV` (range (iv), from `spinZ_eqL18a`), `lintegral_nuTildeV_le_of_slice` (the `ν̃_V` transfer), `l6_outside_of_missing`) | Named, not proved: `L6LowE` (low energies at `(6K,3K)`, paper `eq:L24a` for `H_n`), `L6RangeII` (`5·10⁻⁵ < Δ ≤ 0.072`, a `(6K,3K)` box-symbol input, not `L4PartIBoxSlice`), `L6RangeIII` (`Δ > 0.072`); the joint `ρ` of `L6OutsideMissing` |
| `spinnotes:L7`(1)–(5), `eq:L34`–`L41` | **Proved** (from `SpinZEnclosures`) | `SpinZL7Chart`, `SpinZL7PotJet`, `SpinZL7L41` (`eq:L41`, `eq:L-polynomial-circle`), `SpinZL7Band` (`eq:airy-band-mass`, no L.5(2) needed), `SpinZL7Inverse` (`spinZ_L7_part4`), `SpinZL7Average` (`spinZ_L7_part5`) | None |
| `ap:lemHp`, `ap:thmQ`(4), `ap:thmB` | **Proved** | `Special/AiryCftLemHp` (`airy_lemHp`, `airy_lemHp_class`), `Special/AiryCft{QUnc,SignUncertainty,SignEqualityMain}` (`airyQ_hasSum_unc`, `airy_sign_uncertainty`, `airy_sign_equality_iff`); `Complex/Montel` (`montel`) | None |
| `spinnotes:L8` (`SpinZSlackL8`) | **Partial** (abstract limit argument `L8Limit.le_airyZero` and no-cancellation `noCancel_integral` proved; the row facts `L8RowFacts` for the concrete Airy rows (`L8Seq.rowFacts`: holomorphy, real symmetry, local `ℓ¹` bound, `L¹(ℝ)` bound, raw average, `W_n` mass, Hardy control) and the Cardy ratio limit `cardyRatio_tendsto` proved; the 2D↔1D slice dictionary and the feasible-band facts `neg`/`signed`/`nontriv` open; L.6 `eq:L29` is the named Prop `SpinZL6Localisation`) | `Integrality/Lattice/LatReserve` (`SpinZSlackL8`, `spinZLowerBound_of_slackL8`), `Spin/SpinZ{Assembly,Wider,Finite}` | Concrete glue (**L11** remainder): slice dictionary (`SpinZL8Slices`), `neg`/`signed`/`nontriv` from `spinZ_L5_eqL28` + L.6 via `cardyRatio_close`, assembly `SpinZL8Assembly` |
| `isl:finite`(b)–(c), `spinnotes:L8a` | **Open** (off critical path) | `Spin/SpinDLPi`, `Spin/SpinDTensorCayley`, `airy_sign_equality_iff` | Follow-on packages **F1** (`isl:finite`(b)–(c)) and **F2** (`L.8a`) |

---

## 2. Work Packages, Simplifications, and Critical Path

### Key simplifications over the paper's proof (all sound, zero new named inputs)
1. **Outer-function damping `B_0(ζ)^M` replaces strip exhaustion (`L1b`, `L5`, `L9`):** On $\Omega_{b_t}$, $\zeta_{b_t}(b)^2 + 1 = (1 + A)/\cosh^2(\pi b)$ is an *exact* identity, and $B_0(\zeta) := (\zeta^2 + 1)/(\zeta + 1)^2$ satisfies $|B_0(\zeta)| \le 1$ on $\{\operatorname{Re}\zeta \ge 0\}$ (by 1-line algebra) with $|B_0(\zeta_{b_t}(R + iy))| \le (1 + A)/\sinh^2(\pi R)$. Thus any $h$ with $\log^+|h(R+iy)| \le K(1+R)$ gives a *globally bounded* holomorphic function $B_0(\zeta)^M \hat h(\zeta)$ on $\{\operatorname{Re}\zeta > 0\}$ ($M \ge K/(2\pi)$). Applying existing `halfPlane_poissonJensen` and cancelling the exact outer Poisson integral of $M \log |B_0|$ (proved from `halfPlane_poisson_re` on $\log((\zeta+\varepsilon\pm i)/(\zeta+1))$ as $\varepsilon \downarrow 0$) yields `eq:F29a`, log-growth `eq:H2` (via $\exp(\pm g)$ for $h_4, P_{4,0}(q_*)$), and `eq:L41` (applied to $(\zeta/c_j)(\zeta+1)^{-1} B_0^M \hat h$) with **no truncated strip $\Omega_{b_t,R}$ and no end-cap harmonic measure estimates**.
2. **Define `U_orig` directly by the folded Poisson integral (`L1b`):** Defining $12 U_{\rm orig}^{(b_t)}(b) := -\frac{2}{\pi}\int_0^1 4\pi(x(v)+\sqrt{x(v)^2+\Delta})\operatorname{Re}\frac{\zeta}{\zeta^2+v^2}\,dv$ immediately identifies $-12 U_{\rm orig} = \mathrm{auxIntegral}$ (`SpinZAuxMargin.aux_margin_plus`) with no log-growth Dirichlet uniqueness theorem.
3. **Even symmetrization in `L.3`(1) (`L2`):** Set $G(z) := H(b'+z)H(b'-z)$ on $\Omega_\delta$ ($\delta = 1/100$). Then $G$ is even, real-symmetric, bounded holomorphic with $\log|G(0)| = 2\log|H(b')|$, directly reusing `SpinZChartDescent.exists_descent` + `halfPlane_poissonJensen` without a non-even conformal map for $\Omega(b'; \delta)$.
4. **Explicit half-strip bijection for `isl:F3`(2) (`L3a`):** On $H_{b_t} = \{\operatorname{Re} b > 0, |\operatorname{Im} b| < 1/2\} \setminus [b_t,\infty)$, $w(b) = \sqrt{A/\sinh^2(\pi b) - 1}$ maps $H_{b_t}$ conformally onto $\{\operatorname{Re} w > 0\}$. Applying `halfPlane_poissonJensen` to $\exp(-H_W \circ w^{-1})$ (since $\operatorname{Re}(b/\sqrt{b^2+\Delta}) > 0$ on $H_{b_t}$ and $W = (U+L)'$ is bounded below at $b_t$ when $C_1 \le 0$) proves $W > 0$ on $(0, b_t)$ without PDE maximum principles, Schwarz reflection, or corner barriers.
5. **Unified Wiener-algebra `eqH13_N`/`eqH15`/`eqH18` (`L4`):** `SpinZEqH13.eqH13_N` already has a constant linear in $W_{\max}$. Extending it once to any $P(q) = \sum_{r\ge 1} a_r q^r \in A^+(\mathbb D)$ with $\sum |a_r| \le W$ covers `isl:H1`, `K.1` ($P_4$ with $W_4(-i/s) = O(1+u)$), and `K.2` ($P_{4,0}$) simultaneously.
6. **Analytic near-tip clamping avoids editing `SpinZEnclosures` (`L5`):** Prove $T_{A,\Delta}(v) \le C\Delta^2 v^2$ (for $P_4$, via `eq:L-symbol-jet` + the 20-line angular/radial square completion on $v \le v_0$) and $S_{\rm slit} - \Delta\operatorname{Re} h \le C v^2$ (for $P_{4,0}, \mathrm{polyFam}$, via `eq:K5` + tip vanishing), then clamp $\min(T_m, C\Delta^2 v^2)$ on $(0, v_0]$ and $\min(E_m, W)$ on $(0, 1)$ to obtain $B_S$ and $\|E\|_1$ from `SpinZEnclosures` unchanged.

### Dependency DAG

```
L1a (SlitL1: eq:F29, L19) ──┬──► L1b (SlitPJ: eq:F29a, log-H2, L18a) ──► L2 (L.3 + L.0b(3)) ──┐
                            │                    │                                             │
                            ├──► L4 (Wiener H1: H6, H15, H18, H28) ──► L5 (K.1, K.2, K.4) ────┼──► L7 (eq:L24a, L.4)
                            │                                              │                   │         │
L3a (F.3(1)-(3)) ───────────┼──► L3b (L29a-b, L30) ────────────────────────┴──► L6 (L.3a) ─────┘         ▼
                            │           │                                                           L8 (L.5, L.6)
                            │           └───────────────────► L9 (L.7(1)-(2), L41) ◄─────────────────────┤
                            └───────────────────────────────► L10 (L.7(3)-(5)) ◄─────────────────────────┘
                                                                    │
                                                                    ▼
                                                       L11 (ap:lemHp + L.8 => SpinZSlackL8)
                                                        ├──► F1 (isl:finite(b)-(c), independent of L1-L10)
                                                        └──► F2 (spinnotes:L8a, needs theta-taper in L10)
```

### Package Table (target ~250–380 lines each; total ~4.1k lines on critical path)

| Pkg | Module (`Spin/` unless noted) | Est. | Class | Scope |
|---|---|---|---|---|
| **L1a** | `SpinZSlitL1.lean` | ~250 | **Mechanical (Haiku)** | `isl:eq-F29` (general $(N,\mu)$ with $N+\mu \le a$, shift $\ell \ge 0$, $2a(b_t^2+\Delta) \ge c_0 a$) and global `eq:L19` ($x \in \mathbb R$, arbitrary $j' \ge 0$, including $j'=0$ via `rhoV_ge`, `rhoFib_10_ge`, `narainBeff_ge`). |
| **L1b** | `SpinZSlitPJ.lean` | ~320 | **New analysis** | Outer-damping $B_0(\zeta)^M$ on $\{\operatorname{Re}\zeta > 0\}$; Poisson definition of `U_orig` (matching `-auxIntegral`); weighted slit PJ `isl:eq-F29a`; log-growth `eq:H2` for $h_4, P_{4,0}(q_*)$; half-strip corner bound `eq:L18a` (via $w=e^{2\pi b}$ + `eq:L19`). |
| **L2** | `SpinZL3.lean` | ~300 | Moderate analysis | `spinnotes:L3`(1)–(3): symmetrized $G(z)=H(b'+z)H(b'-z)$ on $\Omega_{1/100}$ $\Rightarrow$ `eq:L20`–`L21`; telescoping via `eq:L0c` $\Rightarrow$ `eq:L16`; `eq:L17` + **discharges `spinZ_muRef_pairing_of_sigmaErr_bound` (`L.0b`(3), `eq:L13` on all `SpinTestClass a`)**; `eq:L18` ($0.83 > 0.80$). |
| **L3a** | `SpinZF3Interior.lean` | ~280 | Moderate analysis | `isl:F3`(1) derivation of `szC1` from Poisson `U_orig` and strict monotonicity `eq:F-I`; `F.3`(2) interior negativity $U_{\rm orig}+L_\Delta < 0$ on $[0, b_t)$ via $w(b)=\sqrt{A/\sinh^2(\pi b)-1}$; `F.3`(3) low-energy $4b_t^2+2\Delta \le 1/4$. |
| **L3b** | `SpinZTipExpansion.lean` | ~260 | **Mechanical (Haiku)** | Odd holomorphic tip expansion `eq:L29a`–`L29b` ($\mathcal W_{b_t,\Delta}$ on $|\zeta|<r_0$, exact $c_3(\xi_*,0)=-32/(3\pi)$ via $F_{\rm anti}$); boundary Poisson expansion `eq:L30` for $(E, S)$ with $(e, B_S)$. |
| **L4** | `SpinZWienerMult.lean` | ~320 | Moderate analysis | Wiener algebra $A^+(\mathbb D)$ exponential (`eq:K13`, Cauchy bounds, exact inversion `eq:H28` via `norm_h8F_le_muPlus`); generalize `eqH13_N` to $A^+(\mathbb D)$; prove `isl:H1`(1),(3),(4) (`eq:H6`, `eq:H15`/`K14`, `eq:H18`/`K15`). |
| **L5** | `SpinZK1K2.lean` | ~360 | **New analysis** | `K.1`(1) end-cap `eq:K11` + `s=0` check + minimum principle via `k1_pos` $\Rightarrow |w|<1$; `K.1`(2)–(3) ($W_4 = O(1+R)$, `eq:K14`, `K15`); `K.2`(1)–(2); local jet `eq:L-symbol-jet`; analytic near-tip slit clamping ($B_S, \|E\|_1$); `K.4`(1)–(3) assembly from `SpinZEnclosures` + `szD0_eq`. |
| **L6** | `SpinZL3a.lean` | ~300 | Moderate analysis | `spinnotes:L3a`: disc subharmonic averaging (`circleAverage_log_norm`) $\Rightarrow$ `eq:L-tip-average`, `eq:L29c`; small-spin specialization $f_\kappa \le d_0\Delta - 58.8\Delta^2 - 7\delta$ $\Rightarrow$ `eq:L-scaled-tip`. |
| **L7** | `SpinZL4.lean` | ~350 | Moderate analysis | `dB_eff` bound (`eq:L25`, `aux_margin_plus`, `L.3`(3), `L.3`(1)); 3 $\Delta$-regimes against `d\tilde\nu_V` (including sliding-tip Lipschitz bound on $E_{\rm raw}$, $I < 82/75$, edge losses $<0.86, 0.77 < 0.9$); proves `eq:L24a` and `spinnotes:L4`. |
| **L8** | `SpinZL5L6.lean` | ~280 | **Mechanical (Haiku)** | `spinnotes:L5` (`eq:L27` adjoint shift ratio, $\tilde\nu_V - \nu_V$ bound, `eq:L28` under $\Phi_{\rm vac} \ge -a^{-42}$) and `spinnotes:L6` (four $\Delta$-ranges at $\kappa_*$, box localization `eq:L29`). |
| **L9** | `SpinZL7Core.lean` | ~360 | **Hardest step (New analysis)** | `spinnotes:L7`(1)–(2) (`eq:L34` with exact $-4/3$ matching `Constants.betaTip`, `eq:L37` with $O(a^{-1/13})$); unfolded Poisson bound `eq:L41` (near/far slit + edge Jensen); coarse circle bound `eq:L-polynomial-circle`. |
| **L10** | `SpinZL7Transfer.lean` | ~380 | **Hardest step (New analysis)** | `spinnotes:L7`(3)–(5): band shift calculus & Poisson freezing (`eq:airy-band-mass`); inverse bounds at $|q|=6q_0$ and $3/2$ + real-lobe square completion (`eq:L-damped-inverse`); column freezing & averaging (`eq:L-raw-average`). |
| **L11** (abstract half done: `Spin/SpinZL8NoCancel`, `Spin/SpinZL8Limit` (`L8RowFacts`, `L8Limit`), named input `Spin/SpinZL8Inputs`; row facts done: `Spin/SpinZL8Rows` (`hol`, `conj_symm`, `bdd`, `l1`, `raw`), `Spin/SpinZL8Hardy` (`W_*`, `hardy`, bundle `L8Seq.rowFacts`), `Spin/SpinZL8Cardy` (`cardyRatio_tendsto`); `ap:lemHp` is `Special/AiryCftLemHp`; remaining: slice dictionary `SpinZL8Slices` (agy), `neg`/`signed`/`nontriv`, assembly `SpinZL8Assembly`) | `Special/AiryHardyToClass.lean` + `Spin/SpinZL8Airy.lean` | ~320 | Moderate analysis | `ap:lemHp` ($s=0$, ~100 lines, disc area MVT + reflection); diagonal `montel`, Fatou, `eq:L41` Hardy bound, no-cancellation `eq:L-no-cancellation`, signed mass $\int f \le 0$, `airy_sign_uncertainty` $\Rightarrow$ **`SpinZSlackL8`** (and 1-line corollaries `isl_main`, `isl_finite_a`, `int6_int_spin`). |
| **F1** | `SpinZFiniteBC.lean` | ~220 | **Mechanical (Haiku)** | *Off critical path:* `isl:finite`(b)–(c) (Cayley basis change + `spinDLPi`/`spinDLPii`). |
| **F2** | `SpinZL8a.lean` | ~350 | Moderate analysis | *Off critical path:* `spinnotes:L8a` rigidity via `airy_sign_equality_iff` (add $\theta$-taper in **L10**). |

**Hardest step:** **L9–L10 (`spinnotes:L7`)** — parameter-coupled Airy-window estimates (`eq:L41`, band Poisson freezing, two-radius inverse bounds, column freezing), with **L1b** and **L5** next. Splitting `L.7` cleanly at `eq:L41` + `eq:L-polynomial-circle` (L9) vs `L.7`(3)–(5) (L10) keeps both inside one agy run.

---

## 3. Audit of the Papers' Part L (and Part F/H/K) Arguments

No mathematical errors or sign bugs were found; every algebraic identity (`eq:L29a`, $c_3(\xi_*,0)=-32/(3\pi)$, $-4/3$ Airy constant, $c_g = \sqrt{2}/(\pi\xi_*)-1$, moving-tip edge loss cancellation $2 \cdot \frac{1}{8} \cdot \frac{1}{2} = \frac{1}{8}$, real-lobe $-40\Delta^2\xi + 8\Delta\xi^2 \le \frac{2}{5}\xi^3$, and no-circularity of $C_*$ in `L.7`(4)) checked out. Gaps/omissions to close in Lean:

1. **`spinning_integer_liouville.tex`, `L.3a` (lines 386–395) vs `SpinZEnclosures.k1_slit` (omission):** `L.3a` invokes `eq:L-local-slit` ($T_{A,\Delta}(v) \le C\Delta^2 v^2$ on $0 < v \le 0.86$) from the prose of `K.4`(1), which is *not* in `SpinZEnclosures.k1_slit` (nor is near-tip $S(v) = O(v^2)$ in `k2_slit`/`k3_cover`). **Closed analytically** on $(0, v_1]$ (`Spin/SpinZNearTipSlit`: `slit_trial_cap`, `slit_clamp_k1`, via `eq:K16` with real $g_1q_*$, not the plain jet), with `SpinZEnclosures` untouched.
2. **`spinning_integer_liouville.tex`, `L.3`(1) (line 201) vs `isl:eq-F29` (minor gap):** Line 201 cites `eq:F29` for `eq:L19`, but `eq:F29` assumes $\Delta \le 1$ and $t_L \ge c_0 a$, whereas `eq:L19` needs arbitrary $j' \ge 0$ and all $x \in \mathbb R$; in particular the $j'=0, r_L=0, r_R \ge 1$ terms of $H^{(8,N,M)}$ have $t_L < 1 \le t_R$ and require checking $\min(1, 4ax^2)/\sqrt{x^2 + r_R/(2a)} \ge c\min(1,x^2)/(1+x)$ separately (**L1a**).
3. **`spinning_integer_liouville.tex`, `L.3`(1) (line 205, `eq:L20`) (unjustified step):** Applies the even slit density $d_0(u)$ to $H(b'+z)$ on $\Omega(b';\delta)$, although $z \mapsto H(b'+z)$ is not even. **Closed** in **L2** via $G(z)=H(b'+z)H(b'-z)$.
4. **`spinning_integer_exact_slope.tex`, `K.1`(4) (line 137) vs `L.3a` (line 347) & `L.7` (line 941) (scope mismatch):** `K.1`(4) states `eq:H28` only on a real collar $\zeta = \xi$, whereas `L.3a` and `L.7` apply `eq:H28` at complex $\zeta$. Valid because $|w(\zeta)| < 1$ on $\{\operatorname{Re}\zeta > 0\}$ gives $M_4, M_4^{-1} \in A^+(\mathbb D)$ (**L4**–**L5**).
5. **`spinning_integer_exact_slope.tex`, `K.1` (line 90) vs `SpinZEnclosures.k1_pos` (endpoint):** `k1_pos` asserts $\operatorname{Re} e_a(-i/s) > 0$ on $s \in (0, 1)$, omitting $s = 0$ ($\zeta = \infty$). Closed analytically in **L5**: $e_a(\infty) = \frac{1}{100}(1 - e^{-4\operatorname{arsinh} 1})^2 + \frac{1}{50} > 0$.
6. **`spinning_integer_liouville.tex`, `L.7`(4) (lines 1058–1068) (implicit factor):** Passing from `eq:airypoly` to `eq:L-pointwise-inverse` replaces $(1+(\operatorname{Re}\zeta_j)^{-1})^P$ by $a^{P/3}(1+y^{-1})^P$, implicitly absorbing $a^{P/3}$ into the choice of $C_*$ (acyclic since $P$ is independent of $C_*$; keep explicit in **L10**).
7. **Doc discrepancy (`SPINZ_ROUTE.md:152`):** Lists `ap:lemHp` as **EX**, but `PLAN.md:999` and a full repo grep confirm Lemma H$'$ is not formalized; **L11** supplies it directly (~100 lines).

---

## 4. Concrete Specification of First Package: **L1a (`Spin/SpinZSlitL1.lean`)**

Create `FormalResearch/ModularBootstrap/Spin/SpinZSlitL1.lean` (target ~250 lines, axioms `[propext, Classical.choice, Quot.sound]`, imports `SpinZNuV`, `SpinZNarainFibre`, `SpinZNarainDensity`, `SpinZH8Shift`, `SpinZBeffBound`). Mechanical / Haiku-able; unblocks **L1b**, **L2**, **L4**, **L10**.

```lean
namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `L_Δ(x) = (π / 3) * (√(x² + Δ) + |x|)` (`isl:F3`, `isl:F4`). -/
noncomputable def spinL (Δ x : ℝ) : ℝ := π / 3 * (Real.sqrt (x ^ 2 + Δ) + |x|)

/-- Slit polynomial weight `w₀(x) = min 1 (x²) / (1 + |x|)` (`isl:eq-F29`). -/
noncomputable def slitW0 (x : ℝ) : ℝ := min 1 (x ^ 2) / (1 + |x|)

/-- Single shifted-term slit `L¹` bound against `nuV a` (`rL, rR ≤ a`, `2 a (b_t² + Δ) ≥ c₀ a`
or `rL + j + ℓ ≥ 1`, covering all 8 terms of `h8Shift` except `(j'=0, rL=0, rR=0)` on `2 a x² < 1`). -/
theorem slit_single_term_nuV_le {a : ℝ} (ha : 2 ≤ a) {j ℓ rL rR : ℕ}
    (hrL : (rL : ℝ) ≤ a) (hrR : (rR : ℝ) ≤ a) {b0 : ℝ} (hb0 : 0 ≤ b0)
    (hmax : ∀ x : ℝ, b0 ≤ x → 1 ≤ 2 * a * x ^ 2 + (j + ℓ + rL : ℝ) ∨ 1 ≤ 2 * a * x ^ 2 + (rR : ℝ))
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    ∫⁻ x in Ioi b0, ENNReal.ofReal
      (|spinEvalT Φ (2 * a * x ^ 2 + j + ℓ + rL, 2 * a * x ^ 2 + rR)| *
        (min 1 (x ^ 2) / (1 + x + Real.sqrt ((j + ℓ : ℝ) / (2 * a)))) *
        Real.exp (4 * π * a * (Real.sqrt (x ^ 2 + (j + ℓ : ℝ) / (2 * a)) + x))) ≤
      ENNReal.ofReal (C_single * a * ∫ p, |spinEvalT Φ p| ∂(nuV a))

/-- `(j' = 0, rL = 0, rR = 0)` small-`x` (`0 < x < 1/√(2a)`) bound against `narainBeff a`
via `rhoFib_10_ge`, `fibre_10_le_narainBJ`, and `narainBeff_ge` (`a ≥ 100`). -/
theorem slit_origin_beff_le {a : ℝ} (ha : 100 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    ∫⁻ x in Ioo 0 (1 / Real.sqrt (2 * a)), ENNReal.ofReal
      (|spinEvalT Φ (2 * a * x ^ 2, 2 * a * x ^ 2)| * (min 1 (x ^ 2) / (1 + x)) *
        Real.exp (8 * π * a * x)) ≤
      ENNReal.ofReal (C_orig * a * ∫ p, |spinEvalT Φ p| ∂(narainBeff a))

/-- **`isl:eq-F29`** (weighted slit `L¹` bound for `H^{(8, N, μ)}_{Φ, j + ℓ}` on `[b_t, ∞)`):
for `a ≥ 100`, `N + μ ≤ a`, `Δ = j/(2a) ≤ 1`, `b_t > 0` with `2 a (b_t² + Δ) ≥ c₀ a` (`c₀ > 0`,
`a ≥ max 100 (1 / c₀)`), and `Φ ∈ SpinTestClass a`:
`∫_{b_t}^∞ ‖h8F a Φ N μ (j + ℓ) x‖ * slitW0 x * exp(4πa(√(x²+Δ+ℓ/(2a)) + x)) dx ≤ C a (1 + √(ℓ/a)) M[Φ]`. -/
theorem spinZ_eqF29 : ∃ C : ℝ, 0 < C ∧ ∀ {a c0 : ℝ}, 0 < c0 → max 100 (1 / c0) ≤ a →
    ∀ {N μ j ℓ : ℕ}, (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
    ∀ {bt : ℝ}, 0 < bt → c0 * a ≤ 2 * a * (bt ^ 2 + (j : ℝ) / (2 * a)) →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
    let B : ℝ → ℝ := fun x => x ^ 2 + (j : ℝ) / (2 * a) + (ℓ : ℝ) / (2 * a)
    IntegrableOn (fun x : ℝ => ‖h8F a Φ N μ (j + ℓ) (x : ℂ)‖ * slitW0 x *
      Real.exp (4 * π * a * (Real.sqrt (B x) + x))) (Ioi bt) ∧
    ∫ x in Ioi bt, ‖h8F a Φ N μ (j + ℓ) (x : ℂ)‖ * slitW0 x *
      Real.exp (4 * π * a * (Real.sqrt (B x) + x)) ≤
      C * a * (1 + Real.sqrt ((ℓ : ℝ) / a)) * ∫ p, |spinEvalT Φ p| ∂(muPlus a)

/-- **`eq:L19`** (global two-sided slit `L¹` bound on `ℝ`, arbitrary `j' : ℕ`, `N + μ ≤ a`):
`∫_ℝ ‖h8F a Φ N μ j' x‖ * (min 1 (x²) / (1 + |x| + √(j'/(2a)))) * exp(12 a spinL (j'/(2a)) x) dx ≤ C a M[Φ]`. -/
theorem spinZ_eqL19 : ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 100 ≤ a →
    ∀ {N μ j' : ℕ}, (N + μ : ℝ) ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
    Integrable (fun x : ℝ => ‖h8F a Φ N μ j' (x : ℂ)‖ *
      (min 1 (x ^ 2) / (1 + |x| + Real.sqrt ((j' : ℝ) / (2 * a)))) *
      Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x)) ∧
    ∫ x : ℝ, ‖h8F a Φ N μ j' (x : ℂ)‖ *
      (min 1 (x ^ 2) / (1 + |x| + Real.sqrt ((j' : ℝ) / (2 * a)))) *
      Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x) ≤
      C * a * ∫ p, |spinEvalT Φ p| ∂(muPlus a)
```

---

## 5. Review corrections and current order (Codex gpt-6.2-sol, 2026-12-04)

Review answer: `/home/user/scratch/codex/spinz_answer.md` (not in the repo; the points that matter are here).

- **Status.** Rows 11 and 16 are partial (corrected above). F.3 also states the unique zero and `U^{(b_t)} < U^{(0)}`; `eq:H27` has no proof; `aux_margin_plus` has two square-root side conditions besides the enclosure. `ap:lemHp` is absent (confirmed; `airyQ_hardy_hyp` is the converse direction): prove the `s = 0` direction independently, reuse `montel_exhaustion_entire`.
- **Simplification 1 (outer damping):** damp on the slit strip *before* `exists_descent` (it needs a globally bounded input); supply a.e. boundary limits; for log-growth `H2` require two-sided growth of `Re g`; in `L41` account for the Poisson integral of the `log|ζ+1|` term; `b_t = 0` via `-i tanh(π b)`.
- **Simplification 2 (`U_orig` by the folded integral):** fine as the specification, but L.3a/L.7 still need holomorphy of the complex integral, and F.3 its boundary values and tip limit.
- **Simplification 3 (even symmetrisation):** works; split the boundary logarithm and use reflection, then the single-factor `L19`; no product `L^1` estimate or damping needed. (Alternatively the TeX's own step is valid: harmonic measure at the translated midpoint is even by reflection.)
- **Simplification 4 (`w` map):** correct map, but Jensen on `exp(-H_W)` still needs a global lower bound for `W` (as `Re b → ∞` and at the corners); keep the far-strip derivative estimate.
- **Simplification 5 (Wiener algebra):** use Wiener data for `H13` (constant affine in `Wmax`; truncate and pass to the limit) and inversion (`multiplier_inversion` with a convolution identity from local power series), but general `A^+` gives no radius above 1: `H18`/`K15` and L.7 need the actual radii. Descend the even composition `b coth(π b)` for the global K symbols.
- **Simplification 6 (clamping):** the jet's `O(v^3)` remainder is not enough; use the exact quadratic remainder (`P4Data.P_sub_h_eq_U` / `_K16`), angular coercivity then K5; on the edge clamp the full excess, and for K.1 the positive shifted excess `max 0 (edgeG …) - Δ*rStar`.
- **`k1_pos` at `s = 0`:** use the limit as `s ↓ 0` of `eaOf (-I/s) (edgeFStar s)`, not totalised division at `0`.
- **L1a (first package), corrected:** one change of variables `E = 4ax^2 + j' + r_L + r_R`, signed row `J = j' + r_L - r_R` (adapt `lintegral_Ioi_slice_change`; `lintegral_nuV`, `rhoV_ge`, the origin fibre, `tsum_lintegral_rhoB_le`), the eight terms via `h8F_eq_shift_real`, giving `eq:L19`; then `eq:F29` by `j' = j + ℓ`, restriction to `x > b_t` and `1 + √(j'/2a) ≤ 2 + √(ℓ/2a)`, with no `c_0` condition. Constants bound existentially outside the parameter quantifiers; `lintegral` internally, `Integrable` conclusions in the public lemmas. Two checkpoints: (i) Jacobian and single-row comparison; (ii) origin fibre and `L19`/`F29` assembly.
- **`eq:H18` scope:** its TeX proof invokes `eq:F29` (`Δ ≤ 1`) while `H18` quantifies over all `j`; the Part L application needs only `Δ ≤ 1` (TeX restricted to `Δ ≤ 1` on QIprojects main, `89ea10008`, with a CORRECTIONS line; `eq:L19`'s proof there now covers every `j'` and both orientations, origin-fibre floor `c_2/8` = `1/32`, matching `rhoFib_10_ge`).
- **Order after L1a:** bounded translated-slit Jensen and `eq:L17` / reference crossing (completes `L.0b`(3) on the full class); then L1b split into (generic weighted Poisson-Jensen) / (folded potential and corner estimates) / (K-symbol growth, with L5); L4/L5 split into H13 transfer, summable inversion, K-symbol growth and radii, certified boundary assembly; L9/L10 into Airy scaling and jet, `L41`, band mass, inverse and averaging; `ap:lemHp` independently before the L.8 assembly. Re-estimate sizes after L1a and the first Poisson package (the 4.1k total is optimistic). `isl:finite`(b)-(c) stay conditional on the lower bound; the L.8a taper stays off the L.8 path.

## 6. Third external review (2026-12-04): adopted points

- **Tip expansion (L.3a, `eq:L29a`/`L29b`).** TeX now uses the single formula `𝒲 = (2/π)[f(iζ) arctan ζ − ζ ∫_0^1 (f(v)−f(iζ))/(v²+ζ²) dv]` (`f = 12 L_Δ` on the slit) with the exact identity `(f(v)−f(iζ))/(v²+ζ²) = g/v² − ζ²H + ζ⁴(H(v)−H(iζ))/(v²+ζ²)`, `H = (g − f₂v²)/v⁴`, giving `c₁`, `c₃` as plain integrals (QIprojects c448e687e). At criticality `c₃ = −32/(3π)` follows from `c₁ = 0` (`szF12_kappaStar_zero`) and one integration by parts on `[ε, 1−ε]` with the elementary primitive `−v/(1+√(1+v²))`: no `F_anti`. Uniformity of `c₃` in `(A,Δ)`: local jets near `v = 0`, bounded real parameter derivatives of `f` on `v ≥ v₀`; no complex-parameter integral theorem. Reuse `foldedSlitKernel_eq_re`, `slitHarmonicExt`.
- **K4a differentiability bridge.** `k4a_quad` bounds `iteratedDeriv 2`, which does not by itself give differentiability; `hasDerivWithinAt_szF12_kappaStar_zero_szD0` is one-sided. Prove ordinary differentiability of `szF12 κ` on `0 ≤ Δ < κ/2` (two-sided at `Δ = 0`, allowing slightly negative `Δ`) by dominated differentiation with the `C(1+s)^{-2}` bound from `1 − x/√(x²+Δ) = Δ/[√(x²+Δ)(√(x²+Δ)+x)]` and `∂_Δ x = −coth(πb_t)tanh(πx)/(4b_t)` (`SpinZSzC1Integrable`/`SpinZTipDeriv`); then two monotone comparisons (`f' + 117.6Δ`, then `f − f(0) − d₀Δ + 58.8Δ²`). Needed before the K.4 assembly.
- **K15/H18 by witnesses, not variational inf/sup.** Consumers need only the coefficient inequality `|m_n| ≤ exp(a(S + f_x(u_0+n/a)))` for a measurable real-valued `S` (not necessarily nonnegative; `m_0 = 1` gives `S ≥ -f_x(u_0)`), e.g. from an ε-admissible Cauchy radius per `(n,x)` with `−(n/a)log ρ + Re(P−H) − f_x(n/a) ≤ S(x)` (`IsSlitMajCauchy`/`IsSlitMajTrial`); then `G_n ≤ (1+x)^{-8}`, a second radius `exp(Re e_a/2)` gives the tail `C n^{-4}`, sum `O(a)`, Tonelli gives K15 with `a²` (TeX remark after the K.1(3) proof). Do not formalise `S_slit^*` as `sInf`/`sSup`.
- **Clamping and measurability for `spinZ_eqF29a`.** Use `min(S, 2W, local quadratic bound on v ≤ v₀)` (local bound from `Re(t₁(U−1)) = −(t₁/2)|U−1|²` and the exact quadratic remainder); edge `E` capped by `±2W`, for `k1` clamp the shifted positive part by `2W + Δr_*` then subtract. `spinZ_eqF29a` needs `Measurable S`, `Measurable E`: take measurable representatives and overwrite the null disagreement set by the analytic cap. No new certificate fields.
- **K.1 positivity/growth.** Bounded half-plane Poisson on `FStarHat` (`FStarHat_continuousOn`, `_bdd`, `SpinZFStarBoundary`) gives `Re > 0`; growth by a Poisson-mass interval lower bound at distance ≍ r from the corners, `r ≍ exp(−2πR)`. TeX K.1(2) now claims only the upper Poisson–Jensen inequality (CORRECTIONS 2026-12-04); `slitStrip_damped_poissonJensen` is the right interface.
- **H13 / K13 finite-polynomial pass.** Truncate the Taylor series of `P4` at a fixed `ρ ∈ (1, 1/|w|)`, use `K1M_N_le_A/_le_B` (constant `4(896 Wmax+1536)`), `∑|m_n| ≤ exp(aW)` by the finite product of `exp(a g_r q^r)` and the convolution inequality, then pass to the limit; localise `multCoeff_convolution` to a disc for the inverse. Total symbol `ΔP4` (norm `ΔW4`).
- **L9/L10 details.** `eq:L41`: extend `uhp_log_factor_poisson` (it is for `log|z/(z+i)|`) to `log|z|` by rescaling `z/R` and dominated convergence `R → ∞`; keep a difference-quotient chart bound. `eq:airy-band-mass`: discarded band tail by `F29`, not the circle estimate. `eq:L-raw-average`: derivative of the explicit exponent, not a principal log.
- **Already in hand / not adopted.** F.3 strict monotonicity is TeX's `F-I` argument (L3a run: `szC1_strictMonoOn`). The barrier proof of F.3(2) is an alternative only, if the current route stalls. `auxPoissonG_endpoint_min` already exists.

## 7. Fourth review (2026-12-04, against master `ad9dbd64`): guidance for L5 onwards

- **Use the new API directly.** Instantiate `spinZ_eqK14_majorant` / `spinZ_eqH15_wiener` (they take the pointwise raw edge inequality of `IsEdgeMaj`; keep their sharper `C(1+W)N²μa²(1+u)²log(2+a)` prefactor internally). Total symbol `ΔP4`, norm `ΔW4`. Inversion: `P4Data.multiplier_inversion_P` with `norm_h8F_le_muPlus`; radius `> 1` from `one_lt_p4_radius`.
- **Removable value.** `g1Of` uses the totalised `cothC`, so `g1Of 0 F` is not the continuation. Define `J(b) = b coth(πb)` with `J(0) = 1/π`, prove holomorphy/evenness, and build the global symbol from it. For descent apply `exists_descent` to `outerB0(ζ_{ξ*}(b)) · J(b)` (bounded) and divide by `outerB0` (nonvanishing on the open right half-plane); no global inverse `b` or square-root branches. Use `FStarHat_zetaB`; work on the reference chart once.
- **Corner bounds.** Reuse the eventual identity inside `FStarHatQ_continuousWithinAt_neg_I` (`hlogE`, `hlogU`, `hlogW`, `hsum_log`): `FStarHatQ = 2πi − 2iL/fB`, `L = iπ/2 + O(|ζ+i|)`, `Re fB = −(1/2π)log|ζ+i| + O(1)`, giving `|1−q_*| ≲ 1/(1+|log|ζ+i||)`. Positivity `Re F* > 0` and `Re e_a > 0` by bounded half-plane Poisson (`FStarHat_bdd`, `_continuousOn`, `SpinZFStarBoundary`, `k1_pos`; `e_a` extended by 0 at `±i`, true limit at ∞). Quantitative: one generic Poisson-mass lemma (boundary lower bound `c/(1+|log|t−t0||)^p` ⇒ interior `c'/(1+|log r|)^p`), `p = 2` for `e_a`, `p = 1` for `Re F*`; with `zetaB_sq_add_one` this gives `W4 ≲ 1+R` via K12. Use this route or the second K11 expansion, not both.
- **K15.** Normalised coefficients `exp(−aH)m_n` with the total scaled `H`; `IsSlitMajCauchy`/`IsSlitMajTrial` give `|mbar_n| ≤ exp(a(S + f_x(n/a)))` (`K5`: `f_x(n/a) + (n/a)log ρ = 2πt²/(y+t)`); do not claim `mbar_0 = 1`. Cauchy on the actual disc `|wq| < 1` (`hasSum_multCoeff_ball`, `P4Data.differentiableAt_P`); second radius `exp(Re e_a/2)`; sum envelopes, `spinZ_eqF29` + Tonelli. Clamping near the tip via `P4Data.P_sub_h_eq_K16` (§6). Edge: work with the full signed excess after subtracting `H`, cap by `2W`; for `k1` clamp `max(0, edgeG)` by `2W + Δr_*` then subtract; measurable representatives with null-set overwrite (§6).
- **L.4.** TeX now uses a direct convex-combination comparison (it transports a witness bound at a reference point; it does NOT make arbitrary witnesses Lipschitz) (QIprojects `0e85d3880`): with `α = e^{−C_Δ h}`, `B(u) ≤ αB(u') + (1−α)Re Q`, so any edge witness `≥ −W` transfers with loss `2W C_Δ h`; the same `IsSlitMajCauchy` witness works at smaller κ. Plain gain `> 0.9J`: compose `SpinZF3Mono.hasDerivAt_szC1Log` with `log sinh(π btOf κ Δ)` and `szF_I_bound`, differentiating in κ at fixed Δ.
- **L29/L30.** Linear coefficient from `SpinZUOrig.spinL_slitX_sub_div_sq_integrableOn`, `integral_spinL_slitX_sub_div_sq_eq`, `uOrigHolo_tip_quotient_eq_szC1` (no repeat of F21 IBP). L30 via `foldedSlitKernel_nonneg`, `foldedEdgeKernel_eq_re`, split at `2|ζ|`.
- **Square-root chart lemma (new, shared L.3a/L41).** `ζ = χ(w)`, `w = √(b_t − b)`, `χ(w) = w√G(w²)`; integrate `χ'` along horizontal segments: `Re χ(w) = (χ'(0) + O(|w|²)) Re w` and `(χ(w)−χ(v))/(w−v) = χ'(0) + O(max(|w|,|v|)²)`, uniformly to the slit.
- **L41 shortcut (adopted in TeX, QIprojects `L41` commit after `f1f437e2c`; supersedes the `uhp_log_factor_poisson` extension of §6).** Apply `slitStrip_damped_poissonJensen` to `h_new = [ζ/(c_j(1+ζ))]·h` (norm `≤ 1/c_j` on the right half-plane, holomorphic, even, real-symmetric): no Poisson integral of `log|ζ|` or `log|ζ+1|` needed; near-slit factor `(1+O(a^{−2/3}L_n))|t|`, evaluation-point factor `(1+O(a^{−2/3}|z|² + |ζ(z)|))|z|`, far boundary bounded by `1/c_j` (O(log a)). 

## 8. External review (2026-12-05, against reasoner `a3d31f6c`): adopted points

- **K.1 corners (done).** No corner complex logarithm and no `eq:K11` cap expansion: two Poisson estimates (lower, for nonnegative data
  `≥ c ℓ^{-p}`; upper, for `|g| ≤ C ℓ^{-p}`, split at `√r`) applied to `Re F_*`, `1 − q_*` and `Re e_a` give the corner bounds; this is
  `SpinZK1Growth` and is now the TeX proof of K.1(1) (`eq:K11` restated as the corner bounds; QIprojects `56d95e06c`).
- **K15 (done).** Raw-coefficient estimate as the main lemma; the normalised form by `S_raw = S + Re H` (it is the raw `m_0 = 1` that gives
  `S_raw ≥ −f_x(u₀)`); never apply `IsSlitMajCauchy` to the rational `P_4` without the admissibility `ρ‖w‖ < 1` (`IsP4SlitMajCauchy`).
- **K.4 edge budget (for the assembly).** Prefer the exact-rational route of QIprojects `CFT/modular_bootstrap/notes/K4_LEAN_PATH.md`
  (`verify_spinning_integer_p4_edge_full.py`, captured log: `D_e < 4.759`, `D_tot < 15.70`, `c1_P4 > 43.10`): relax
  `SpinZEnclosures.k1_edge` from `3.73 Δ²` to `4.76 Δ²` (or state the consumed combined budget `D_tot ≤ 16.46`), since the consumers
  (L.3a localisation, L.7 critical penalty) need only `c1_P4 > 40`. Weakening a named-input field only weakens the assumption; do it when
  the K.4 assembly is written, together with the measurable-representative clamping (done: `Spin/SpinZK4Clamp`; the raw edge witness is capped by `[−W, W]`, the corrected
  envelope only by `W − Re h + shift ≤ 2W + shift`).
- **L.8 / L.8a (no-cancellation, subweight form; supersedes the `Q_n = Σ weight·H²/D` route).** Hypotheses: real-on-real holomorphic
  rows with `Σ_j sup_K |H_nj| ≤ C_K` on each compact disc, weights `0 ≤ v_nj ≤ 1`, `Σ_j v_nj H_nj → 0` locally uniformly, and
  `Σ_j v_nj ∫_I H_nj⁻ → 0` on one real open interval `I`. For any moving subweights `0 ≤ w_nj ≤ v_nj`, a normal-family sublimit `g`
  of `Σ w H` and the complementary limit `−g` both have vanishing negative mass on `I`, so `g = 0` on `I`, hence `g = 0`; a bad-subsequence
  argument gives `Σ w H → 0` locally uniformly for every choice. With `w_nj = v_nj 1{H_nj(x_n) ≥ 0}` at bad points `x_n` this gives
  `sup_{x∈K∩ℝ} Σ_j v_nj |H_nj(x)| → 0`, which implies `eq:L-no-cancellation`; no division by `D`, no square sums, no dominated
  convergence. One normal-family extraction lemma for weighted finite sums suffices. For L.8a the same moving-point step upgrades the final
  pointwise defect to uniform convergence (it does not replace the Hardy argument for arbitrary subweights).
- **Already done differently.** `eq:L29b` uniformity (`SpinZTipUnif`, complex-parameter Cauchy route rather than difference data);
  L6 averaging (`tip_average`, Möbius–Jensen with chart hypotheses rather than a `|sin(θ/2)|` boundary bound).

## 9. External review addendum (2026-12-05, against reasoner `a0c72e9c`): adopted points

- **Maximum-modulus circle-to-disc lemma (TeX adopted: `eq:L-MM`, QIprojects `01b7d0eb`).** For `F` holomorphic near the closed unit
  disc, `e = ±1`, `y ≥ η|1−ex|` and `|F| ≤ B(1+1/y)^P exp(U − D y)` on the circle minus `e`: multiply by the entire
  `(1−ex)^m exp(Dη(1−ex))`, `m ≥ max(1,P)`, apply `Complex.norm_le_of_forall_mem_frontier_norm_le` (as in `tipK_bound`), and divide:
  `sup_{|x|≤θ} |F| ≤ B((2+1/η)/(1−θ))^m exp(U − Dη(1−θ))`. One lemma with an affine rescaling of the disc. Use it for **the L6 circle
  step** (`x = (b−b_t)/r`, `e = 1`, `η = c₀√r/2` from `zetaB_chart`, `D = aσ`, `θ = 1/4`) and for **L.7(4)** `eq:L-damped-inverse` and
  `eq:L-polynomial-circle` (`x = u/S`, `e = −1`, `η = √S/2`, from the exact `y = (√S/2)|1+u/S|` on `|u| = S`). It acts on the analytic
  original/shifted `H` rows, never on slit-domain multiplied `F` rows.
- **`tip_average` zero-log issue (resolved by a norm-form wrapper).** `hcirc` of `tip_average`/`tip_average_scaled`/`*_zetaB` is stated
  with `Real.log ‖Φ b‖` at every circle point; since `Real.log 0 = 0`, a norm bound does not imply it at a zero of `Φ`. The wrapper
  `tip_mm_zetaB` / `tip_mm_scaled_zetaB` (`Spin/SpinZTipMM`) is the L6 circle step: `hcirc` in norm form (no logarithm), applied to
  `eq:L-MM` (`max_modulus_bound_disc`, `Spin/SpinZMaxMod`) with `x = (b-b_t)/r`, `e = 1`, `η = √v₀√r/4` from `zetaB_chart`, `D = aσ`,
  `θ = 1/4`. `tip_average` and the `*_zetaB` versions are kept unchanged (do not add the `Φ b ≠ 0` a.e. variant unless a consumer
  needs Jensen). The circle bound itself remains an input.
- **Near-tip slit cap and tip jet (in progress, `Spin/SpinZTipJet`).** Local analytic form of `FStarHatQ`/`bCothHat` near `ζ = 0` from
  `fN, fD, fE, fU, fB` (`SpinZFStarDescent`); `g₁q_* = −c_gζ² + O(ζ⁴)`, `eq:L-symbol-jet`, `K = O(Δ)`; and the analytic local slit cap
  `T_{A,Δ}(v) ≤ CΔ²v²` on `0 < v ≤ v₀` (`|P₄(q)−P₄(q')| ≤ Cv²|q−q'|`, K.16 on the reference circle, then the trial radius), so the
  near-tip part of `B_S` needs no new enclosure field. Clamp `k1_slit`'s witness by this cap on `v ≤ v₀`; budgets only improve.
- **Measurable clamping wrapper (K.4): done** (`Spin/SpinZK4Clamp`, agy, reviewed). Abstract cores `clamp_isSlitMajTrial`,
  `clamp_isSlitMajCauchy`, `clamp_isP4SlitMajCauchy`, `clamp_isEdgeMaj_nonneg`, `clamp_isEdgeMaj` (measurable witness, same predicate, integral
  not larger, explicit caps: edge `cap = W − Re h + shift`, which keeps `|Em'| ≤ W`; slit `2ΔW`); clamped forms of every enclosure field
  (`k1_edge_clamped`, `k1_slit_clamped`, `k2_*_clamped`, `k3_cover_clamped`); `eq:K15`/`eq:K14` instances with no measurability hypothesis
  (`k1_slit_eqK15`, `k2_slit_eqK15`, `k1_edge_eqK14(_uniform)`, `k2_edge_eqK14(_uniform)`); `k1_boundary_budget_clamped` and
  `smallSpin_sigma_ge_seven_clamped_of_quad` (`≤ −7δ − 40Δ²`; at `δ = 0` the L.7(1) penalty). Still to combine with the near-tip clamp of
  `SpinZNearTipSlit` (take the minimum of both caps). Found: `k3_cover`'s two integrals were unparenthesised (the slit term carried
  `(2/π)²`); fixed in `SpinZEnclosures`.
- **L6 (`eq:L-scaled-tip`) done outright for `P_4` (`Spin/SpinZL6Circle`, `Spin/SpinZL6Scaled`).** `circle_bound`, `circle_hyps`,
  `tip_average_p4`, `tip_average_scaled_p4` (conditional on `CircleData`, `TipHyp`, `K1PosHyp`) are instantiated in `SpinZL6Scaled`:
  **`spinZ_scaledTip`** / `spinZ_scaledTip_poly` (`‖tipRow‖ ≤ C N²μa² log(2+a) M[Φ] d^{-m} e^{-c a d^{3/2}}` on `|b'-b_t| ≤ ε²d/4`, both
  regimes, conditional only on `SpinZEnclosures`). `δ < Δ`: `p4_witnesses` (one measurable pair `Eh = Ẽ₀`, `Tm` = `k1_slit_clamped` re-clamped by
  the near-tip cap, `σ ≥ 7d`, `‖Eh‖₁ ≤ 7π`, `B_S ≤ (C+5.47π)Δ²`) + `tip_average_scaled_p4`; `δ ≥ Δ`: `plainRow_bound`, `tip_average_scaled_plain`
  (`M ≡ 1`, `σ ≥ 2d`, `D₂ = 0`). **Full paper range (`Spin/SpinZTipCompact`, `Spin/SpinZL6ScaledFull`).** `tip_uniform_compact` (`TipHyp` with one `(r,M,N)` and a uniform `‖c₃‖ ≤ C` on every compact real set `A ∈ [A₁,A₂]`, `A₁ > 0`, `Δ ∈ [0,Δ₂]`: `TipGood` holds at all real `(A,Δ,0)`, `A>0`, `Δ≥0`, and `cthickening R K` of the compact parameter set lies in the open good set, on which `tipGc` is bounded) gives `spinZ_scaledTip_full` / `spinZ_scaledTip_poly_full` on the paper's range `0 ≤ δ ≤ 1/10000`, `Δ ≤ 1/20000` (`b_t ∈ [1/9, ξ_*]`, so `A ∈ [1/9, 1]`); `spinZ_scaledTip` (`η` existential) is its corollary. The fixed-radius `eq:L29c` on wider cones (L.4) now has its tip input on any compact `A>0` set (`c₃` only bounded, the sharp `-32/(3π)` is `tip_uniform` near `(1,0)`). The plain-row part is also the
  `M ≡ 1` circle bound that L.4 (iii) needs for `Δ ≥ 0.072`.
- **L.7(1)–(2) (done; `Spin/SpinZL7Chart`, `Spin/SpinZL7PotJet`, agy, reviewed).** Airy chart (`airyB`, `airyZeta`, `airyChartEta_bound`,
  `airyZeta_cube_sub_le`, `airyZeta_realBand_slitFace`, exact `−4/3` = `betaTip`: `airy_cubic_coeff_eq`); `eq:L34` (`spinZ_L7_part1_of_enclosures`,
  error `O(a^{−1/3}(log a)^{4/3})`, sharper than the paper's), witnesses at `κ_*` with the `−40Δ²` slope (`critical_slit_witnesses`); `eq:L37` on
  the real band and on the complex disc (`spinZ_L7_part2`, `spinZ_L7_part2_disc`, unconditional), the Poisson split, and the Cauchy bounds at
  `|q| = 3/2`, `|q̃| = 6`, `|q| = 6q₀` (constant 8). **`SpinZL7L41` (done, agy, reviewed):** `spinZ_L7_eqL41` (`eq:L41`, for all `j ≤ J₂`, with `M[Φ]` kept explicit), `spinZ_L7_eqAirypoly`
  (`eq:airypoly`), `airyHShifted_inversion`, `csqrt_re_eq_circle_identity`, `spinZ_L7_polynomial_circle` (`eq:L-polynomial-circle` via `max_modulus_bound_disc`),
  `critical_slit_circle_witnesses`, the unfolded chart `unfoldedW_*`; from `SpinZEnclosures` only. **`SpinZL7Band` (done, agy, reviewed):** L.7(3) `spinZ_L7_band_mass` (`eq:airy-band-mass`, `M[Φ]` explicit), `spinZ_L7_chart_ratio_band`/`_disc` (`eq:L-chart-ratio`, exact by rationalisation; the disc form serves L.7(5)), `airyBandMass_eq_slit_integral`, and the unconditional raw band mass `spinZ_L7_raw_band_mass` (`≤ 32 M[Φ]` from `nuTildeG_shift_le`, `nuTildeG_mul_le_rhoV`, so L.7(3) does not need L.5(2)). **`SpinZL7Inverse` (done, agy, reviewed):** L.7(4) `spinZ_L7_part4` (`airyD` with `M[Φ]` explicit, `spinZ_L7_airyD_sum`, `spinZ_L7_pointwise_inverse` = `eq:L-pointwise-inverse`,
  `spinZ_L7_damped_inverse` = `eq:L-damped-inverse`, `spinZ_L7_real_lobe`, `spinZ_L7_real_lobe_integral`; `C_*` chosen after `P, C_0` via `airyJ1Kn_le_airyJ2_one`). **`SpinZL7Average` (done, agy, reviewed):** L.7(5) `spinZ_L7_part5` (`eq:L-raw-average`, both slit faces, `M[Φ]` explicit), `spinZ_L7_raw_average_tapered` (any Lipschitz `θ`), `spinZ_L7_raw_average_growing_disc`, by linear-jet freezing (no real-`j` derivative).
- **L.7(5) linear-jet freezing.** With `F_j = aΔ_j(P₄ − h₄)` and `L_j = −λ_j u(Q−1)` on `|Q| ≤ 6`, `|u| ≤ R`:
  `|F_j − L_j| ≤ Ca^{−1/3}(λ_j²R + λ_jR^{3/2})` and `|e^F − e^L| ≤ |F − L| e^{max(Re F, Re L)}`; Cauchy gives
  `|c_jm − p_jm| ≤ 6^{−m}(…)e^{Cλ_jR}` and, since `λ_r − λ_j = mε`, `|p_jm − p_rm| ≤ C6^{−m}mεR e^{Cλ_rR}`. The shift `d_m = m/s_a` is exact;
  never Cauchy in `u` across the slit on multiplied rows; sum columnwise. Frozen columns have `Σ_m p_rm = P_r(1) = 1`, so the missing
  `m > r` and half weight are `≤ CεR e^{Cλ_rR}` (Cauchy on `P_r − 1`), and no separate `C_r(1) − 1` estimate is needed. L.7(3)'s real-band
  Poisson convolution stays.
- **Not adopted.** Replacing the named budgets by weaker ones beyond §8's `k1_edge` relaxation (owner decision); L.41's Hardy argument stays.

## 10. L7 (Lemma L.4, `spinnotes:L4`): step map and the remaining input

Modules: `SpinZL4Beff` (Part I against `dB_eff`), `SpinZL4Calc` (medium-spin calculus), `SpinZL4NuVShift` (Part II and the Part I transfer against `dν_V`), `SpinZL4` (assembly).
Statement shape: `spinZ_L4_core`: for `K ≥ 1`, `a ≥ a₀`, `Φ ∈ SpinTestClass a`, `Φ ≥ 0` on `Ω_0^ℤ(T)`, `T = (κ_* - δ_c) a =
κ_* a - K a^{1/3} (log a)^{2/3}` (`l4T_eq`): `Φ_vac + M[Φ]/2 ≤ 0`; corollaries `spinZ_L4` (no `Φ` with `Φ_vac ≥ 0`, `M > 0`),
`spinZ_L4_thr`, `spinZ_L4_gap` (`eq:L22`, if the feasibility set is non-empty).

| paper step | Lean |
|---|---|
| `eq:L24`, left | `spinZ_eqL13_full` + `spinZ_eqL17` (`l4_core`); the paper's `M[Φ] = 1` normalisation is not needed |
| `eq:L24`, right: `Φ_- ≤ |Φ| ≤ Part I + Part II` | `abs_spinEvalT_le_partSums` (`h8ShiftOp_triple_sum_eq` limit bound, `partITerm`, `partIITailTerm`) |
| the factor 2 (`t_L ≥ t_R`) | not used: the named inputs integrate over all of `Ω_0^ℤ ∩ {t < T}` (twice the paper's quantity; `ν_V`, `Φ`, `H^{(8,6,1)}` are swap symmetric) |
| Part II against `dB_eff` | `spinZ_eqL18` |
| `eq:L25` | `eqL25_xi_lower` |
| Part I against `dB_eff` (`eq:F29a`, `eq:K-aux`) | `plainRow_bound_all` (new: removes the `Δ ≤ 2/25` of `plainRow_bound`, edge input `norm_h8F_le_muPlus`), `slitHarmonicExt_real_eq` (`= -auxIntegral`), `aux_margin_plus`, `partITerm_le`, `partI_beff_bound` |
| `eq:L24a` second bound | `eqL24a_beff` (`eq:L16` on `[T_cut, T_n)`, margin `eqL18_margin_gt`) |
| (b)(i) plain slope `> 0.9`, `I < 82/75` | `szF_I_lt_82_75`, `plain_slope_gain` |
| (b)(iii) edge losses `< 0.86`, `< 0.77 < 0.9` | `edge_loss_k4b`, `edge_loss_k4c`, `edge_losses_lt_gain` |
| (b)(iii) `E_raw` Lipschitz bound | `edge_envelope_lipschitz` (abstract convex-combination argument), `exp_lower_of_logderiv`; the explicit `|∂_u log D| ≤ C_{Δ'}` is `lEdgeD_logderiv_le`, `lEdgeD_envelope_lipschitz` (`Spin/SpinZL4Edge`) |
| (b)(i)+(iii) monotone-in-`κ̃` step, `12C₁^eff(κ',Δ') ≤ -cbox` for `κ' ∈ [0.24, κ_*]` | `SpinZL4BoxSlope`: `plain_gain_integrated`, `monotone_gain_loss`, `effLinearCoeff_le_of_cert` (hypotheses `EdgeLossInG`, `hSlit`, `hEdEnd`; the `σ(κ')` transport actually used is `box_sigma_transport` of `SpinZL4BoxSigma`, which does not go through them) |
| (b)(iii) edge loss, integrated (L7b): `tanh(πb_t) ≤ ½coth(πb_t)` (`sinh(πb_t) ≤ 1`), `∂_κ̃ u_A = (1/8)tanh(πu_A)tanh(πb_t)/b_t`, `u_A`-increment `≤ (1/16)tanh(πu_0)ΔG`, `lEdgeB = bL` for `u ≥ 0`; `EdgeLossInG` with `λ = Y/8 < 9/10` | `SpinZL4EdgeLoss`: `hasDerivAt_edgeU`, `tanh_pi_btOf_le_half_coth`, `edgeU_increment`, `edgeLoss_envelope_inG` (named: Bromwich envelope data, `hWint`, `hInt`, the `K.4` enclosure `hY`), `edge_lam_K42`, `edge_lam_K43`, `lEdgeB_eq_bL`, `lEdgeTheta_eq_arg_bL` |
| Part II against `dν_V` (Virasoro shift ratio) | `l4PartIINuV` (`partIITailSum_nuV_le`, `nuV_shift_abs_le`, `lintegral_nuV_shift_le`, `nuTildeG_product_le`, `rate_ge`) |
| Part I against `dν_V`, transfer step | `partISum_nuV_le_of_slice` (`rhoV_le_exp`, `lintegral_nuV_le_of_density`) |
| Part I against `dν_V`, circle bound for the `K.4`(2) and `K.4`(3) box symbols; slit transport (b)(ii) | `pk0BoxRows`, `isSlitMajCauchy_mono` (`SpinZL6CircleBox`), `polyBoxRows` (`SpinZL6CirclePoly`), both from `coefBoxRows` (`SpinZL6CircleCoef`, `SpinZCoefMult`), via `circle_bound_gen`/`tip_average_gen` (`SpinZL6CircleGen`) |
| Part I against `dν_V`, slice bound, cases (a), (b)(i), (c) | `l4PartISlice_a` (`l4PartISlice_a1`, `l4PartISlice_a2`), `l4PartISlice_b1`, `l4PartISlice_c` (`SpinZL4PartIa`, `SpinZL4PartIb`, `SpinZL4PartIc`; shared `tip_deficit_uniform`, `partI_geom`, `partITerm_le_of_deficit`, `partITerm_le_of_corner`); case (b)(ii)-(iii) is `l4PartIBoxSlice_of_enclosures` (`SpinZL4BoxSlice`, below) |
| Part I against `dν_V`, combination | `l4PartISlice_all`, `l4PartINuV_of_box`, `spinZ_L4_of_box` (`SpinZL4PartI`) |
| Part I against `dν_V`, case (b)(ii)-(iii): edge majorant and `σ` transported from `κ_*` to `κ'`, the tip bound at `κ' ∈ [0.24, κ_*]` for the `K.4`(2)-(3) box symbols, conversion to `partITerm` | `SpinZL4EdgeTransport` (`isEdgeMaj_transport`), `SpinZL4BoxSigma` (`box_sigma_transport`), `SpinZL4BoxTip` (`BoxWitness`, `box_tip_bound`), `SpinZL4BoxK42` (`box_tip_k42`), `SpinZL4BoxK43` (`k43_witness_of_data`, `box_tip_k43`), `SpinZL4BoxSlice` (`box_tip_all`, `l4PartIBoxSlice_of_enclosures`, `spinZ_L4_unconditional`) |
| assembly, asymptotics | `l4_core`, `l4_eventually`, `spinZ_L4_core` |

**Part II against `dν_V`: proved** (`Spin/SpinZL4NuVShift`, `Spin/SpinZL4`: `l4PartIINuV`). Slice by slice, `½ g(t_L)g(t_R) ≤ ρ_V ≤ g(t_L)g(t_R)` (`g = nuTildeG`, `rhoV_le_nuTildeG`, `nuTildeG_mul_le_rhoV`); for an integer shift `σ ∈ ℕ²`, `σ_L+σ_R ≥ 2`, `∫_S f(x+σ) dν_V ≤ 2R ∫ f dν_V` whenever `g g ≤ R g(·+σ_L) g(·+σ_R)` on `S` (`lintegral_nuV_shift_le`: the translation `(E, J) ↦ (E+σ_L+σ_R, J+σ_L-σ_R)` of the slices); the ratio is `nuTildeG_product_le` (`R = e^{-A S/(2√(T+S))}`, `S = σ_L+σ_R`) with `A S/(2√(T+S)) ≥ √2 √S √min(S,a)` (`rate_ge`), so `|H^{(8,6,1)}|` is split into its eight `|Φ|` values (`abs_h8ShiftOp_le_sum`) and each is bounded by `2 e^{-(√2/2)(P+√S)} M[Φ]` (`nuV_shift_abs_le`), `P = T_cut - T`; the triple sum over `(p,q,r)` is `summable_triple_exp_neg_mul_sqrt` with `c = 0.4`. Result `partIITailSum_nuV_le`: `≤ 16(1+48/0.4⁴)³ e^{-(√2/2)P} M[Φ]` for `0 < T ≤ a`, `2 ≤ P ≤ a`; with `P = δ_c a/12 = (K/12)a^{1/3}(log a)^{2/3}` this is the paper's `e^{-cKa^{1/3}(log a)^{2/3}}`, and `l4PartIINuV` uses `P ≥ a^{1/3}/12` against `a^{-D}`. Deviation from the paper: no `C a⁴ √(1+t+P)` prefactor and no `K ≥ K₀(D)` (any `K ≥ 1`): the exact `g`-ratio of `spinZ_eqL27`'s `nuTildeG_product_le` replaces the `D_a`-comparison, and the multiplicity is absorbed by the `0.4`-decay; `L4PartIINuV` as stated (`∀ D ∃ K₀ C`) was not too strong. The `dν_V` Part II also does not use the `eq:L21`/`eq:L18` pointwise decay: it pairs the shifted `|Φ|` with `M[Φ]` directly.

**Part I against `dν_V` (proved from `SpinZEnclosures`; `l4PartINuV_unconditional`).** `L4PartINuV` (Part I against `dν_V`, cases (a), (b), (c)), in the form `∀ D ∃ K₀ C, ∀ K ≥ K₀, ∃ a₀, ∀ a ≥ a₀, ∀ Φ:
∫_{Ω_0^ℤ ∩ {t<T}} partISum dν_V ≤ C a^{-D} M[Φ]`.  The transfer step (item 1 below) is proved as `partISum_nuV_le_of_slice`: from a pointwise bound `partITerm Φ T_cut x n ≤ β e^{-2Y(x')}` (`2Y(x') = 4πa(b'+√(b'²+Δ')) = 12aL_{Δ'}(b')`, i.e. the paper's `|H(b')|e^{12aL_{Δ'}(b')} ≤ β`) for `x ∈ Ω_0^ℤ ∩ {t<T}`, `n ∈ partIIdx T_cut`, it gives `∫ partISum dν_V ≤ 32π⁴T²(2⌈T⌉+1)(⌈T_cut⌉+1)³β` (`rhoV_le_exp`, monotonicity of `Y`, the count `2⌈T⌉+1` of spin slices).  So `L4PartINuV` is reduced to the pointwise slice bound with `β = O(a^{-D'})M[Φ]` for each `x'`, items 2-4 (all done, and the combination):
1. (done) the transfer;
2. (done, `Spin/SpinZL4PartIa`: `l4PartISlice_a`) case (a) (`Δ' ≤ 5·10⁻⁵`): the slice bound `partITerm Φ (l4Tcut K a) x n ≤ C a^{-D} M[Φ] e^{-2Y(x')}`
   for `K ≥ K₀(D)`, `a ≥ a₀(K)`, every `x ∈ Ω_0^ℤ`.  `κ' ≥ κ_* - 10⁻⁴` (`l4PartISlice_a1`) is `spinZ_scaledTip_poly_full` at `b' = b_t(κ', Δ')`
   (`d = κ_* - κ' + Δ'² ≥ (11/12) δ_c`, `a d^{3/2} ≥ (K/2) log a`; `K₀ = 2(6 + 2m + D⁺)/c`); `κ' < κ_* - 10⁻⁴` (`l4PartISlice_a2`) puts the plain tip at
   `κ_p = κ_* - 5·10⁻⁵` (`szF12_small_spin`: `12 C₁ ≤ -10⁻⁴`) and uses `tip_deficit_uniform` and `partITerm_le_of_deficit` with `ε₀ = 2·10⁻⁵`;
3. case (b) (`Δ' ∈ [5·10⁻⁵, 0.072]`).  (i) (done, `Spin/SpinZL4PartIb`: `l4PartISlice_b1`) `t' < 0.24 a`: the plain tip at `κ = 1/4`, `4b_t² + 2Δ = 1/4`,
   `szC1_low_energy_neg` gives `12 C₁^orig ≤ -γ` for every `Δ ≥ 0`, then `tip_deficit_uniform` and `partITerm_le_of_deficit` with `ε₀ = 4·10⁻³`, bound `C a³ e^{-ca}`.
   (ii)-(iii) (done, `l4PartIBoxSlice_of_enclosures`, `Spin/SpinZL4BoxSlice`; `0.24 a ≤ t' < T_cut`): the evaluation point is the tip, `κ' = t'/a`, `b' = b_t(κ', Δ')`, so no shifted-symbol argument
   is needed: `‖h8F(b')‖ = ‖tipRow‖ e^{-2Y(x')}` (as in `l4PartISlice_a1`) and `‖tipRow‖ ≤ C a⁶ e^{-ca} M[Φ]` (`box_tip_all`, `Δ' ∈ [5·10⁻⁵, 0.072]`, `κ' ∈ [0.24, κ_*]`).
   `box_tip_bound` (`SpinZL4BoxTip`) is generic in a `BoxRows` family with a `BoxWitness` at `κ_*` (`IsEdgeMaj`, `IsSlitMajCauchy`, the caps of `Em`, `Sm`, the endpoint certificate
   `12 C₁^orig(κ_*,Δ') + (2/π)(∫Eh + ∫Sm/v²) ≤ -cbox`, the edge loss `Y/8 ≤ 9/10`) and gives `‖tipRow‖ ≤ C a⁶ e^{-ca} M[Φ]` for every `κ' ∈ [0.24, κ_*]`:
   (1) edge half: `isEdgeMaj_transport` (`SpinZL4EdgeTransport`; `edgeQuad = lEdgeD` in the `A`-independent coordinate `ρ_q`, Lipschitz constant `lEdgeC Δ' = 4 + 4/(3√Δ')`); the slit half is `isSlitMajCauchy_mono`;
   (2) `σ(κ') ≥ cbox`: `box_sigma_transport` (`SpinZL4BoxSigma`; `plain_gain_integrated` `0.9` against the edge increment `edgeU_increment`, loss `Y/8 ≤ 9/10`, `edge_lam_K42`, `edge_lam_K43`);
   (3) instantiation: `box_tip_k42` (`K.4`(2), `P_{4,0}`, `Δ' ∈ [1/20000, 0.0038]`, `k2_edge_clamped`, `k2_slit_clamped`), `box_tip_k43` (`K.4`(3), `polyBoxRows` with `Δ₀ = 0.0038`, finite cover `k3_cover_clamped`,
   `k43_witness_of_data`: `Eh = Em`, `v₀ = 1/2`, `B1 = 297 Wm`, `S1 = 149 Wm`, `KS = Wm`), uniform `TipHyp` (`tip_uniform_compact`), and the conversion to `partITerm` with `a⁶ e^{-ca} ≤ a^{-D}` (`K₀ = 1`, `C = 1`).
   Remaining deviations from the paper: none known; the paper's monotone-in-`κ̃` argument and compactness are replaced by the explicit transports above, and `K.4`(3) is used only for `Δ' ≥ 0.0038` (the `inversion` cost of unscaled symbols).
4. (done, `Spin/SpinZL4PartIc`: `l4PartISlice_c`) case (c) (`Δ' ≥ 0.072`): the slice bound `partITerm ≤ a^{-D} M[Φ] e^{-2Y(x')}` for every `K ≥ 1`.  The paper's
   continuity-plus-compactness of the quotient `12(U_orig + L_Δ')/ξ'` is replaced by `tip_deficit_uniform` (`Spin/SpinZL4TipNeg`): the uniform tip expansion
   `eq:L29a` (`tip_uniform_compact`, `tipW_taylor`, `tipC1_eq`) for `ξ ≤ ξ₀` plus the monotonicity of `b' ↦ U_orig + L_Δ` on `[0, b_t)`
   (`uOrig_add_spinL_strictMonoOn`, `isl:F3`(2)) for `ξ > ξ₀`; the tip input is `12 C₁^orig ≤ -1/200` (`szF12_far_le`, `K.4a`(2) and `szC1` increasing in `b_t`);
   `b_t ≤ r/4` is `eq:L18a` (`partITerm_le_of_corner`, `spinZ_eqL18a`).
5. (done, `Spin/SpinZL4PartI`) the combination: `l4PartISlice_all` (the largest `K₀`, `a₀`, `C` of the four ranges; `t' ≥ T_cut` terms vanish) and
   `l4PartINuV_of_box` (`partISum_nuV_le_of_slice` with `β = C a^{-(D+6)} M[Φ]`, polynomial factor `≤ 32 a⁶`), hence `spinZ_L4_of_box`
   (inputs `SpinZAuxEnclosure`, `SpinZEnclosures`, `L4PartIBoxSlice`).
   `spinZ_L4_unconditional` (`SpinZL4BoxSlice`): inputs `SpinZAuxEnclosure`, `SpinZEnclosures` only; `L4PartIBoxSlice` is `l4PartIBoxSlice_of_enclosures`.
Existing consumers: `plainRow_bound_all` and `partI_beff_bound` also serve the `dB_eff` parts of L.5/L.6 (`eq:L24a`); `lintegral_nuV_shift_le` (with `nuTildeG_mul_le_rhoV`) is the shift change of variables that `eq:L28` needs for `ν_V` against `ν̃_V`.

