# SPIN-Z Part L: status and module map

**Status: complete.** `SpinZSlackL8` (the slack assertion of `spinnotes:L8`, `spinning_integer_liouville.tex`) is proved from
the two enclosure structures `SpinZAuxEnclosure` and `SpinZEnclosures` (`Spin/SpinZEnclosures.lean`), which are the only
inputs:

- `spinZSlackL8_of_enclosures`, `spinZLowerBound_of_enclosures`, `spinZL6Localisation_holds` (`Spin/SpinZL8Final`);
- downstream, `Spin/SpinZL8Corollaries`: `isl_main_of_enclosures`, `isl_main_Abar_of_enclosures`,
  `isl_finite_{a,b,c}_of_enclosures`, `int5_lat_reserve_of_enclosures`, `int6_int_spin_of_enclosures`,
  `int6_int_spin_tendsto_of_enclosures`, `int6_exists_{,swap_}int_spectrum_of_enclosures`,
  `int6_airy_quadrature_tower_of_enclosures`.

The previous planning text (package table, four external reviews, step maps) is the version at reasoner `61945405`; docstrings citing `SPINZ_PARTL_PLAN.md` §5, §9 or §10 refer to that version.

## 1. Paper steps and Lean homes

| Paper step | Status | Lean (`FormalResearch/ModularBootstrap/` unless noted) |
|---|---|---|
| `isl:F0`, `F1`(1)–(3), `eq:L1`–`L4`, `F9`–`F11` | **Proved** on the class used (`a ≥ 100`, `6 ∣ N`; arbitrary `N` only on the odd-Laguerre span) | `Poincare/{BottomRows,RowIndex,ChiralLaplace,CommonShiftInversion,Unfolding,CrossingContinuation}`, `NumberTheory/Kloosterman`, `Spin/SpinZ{ChiralKernel,Density,DensityFactor,DensityL6,DensityF11,DensityL7,H8Shift,H8Poincare,H8Pairing}` (`spinZ_eqL3_strip`, `h8F_eq_shift_real`, `norm_h8F_le_muPlus`) |
| `isl:I2`(1)–(2), `eq:F20` | **Proved** | `Spin/SpinZ{VirasoroD,DensitySigma}` (`Da_lower`, `rhoV_pos`, `rhoV_ge`, `rhoSigTail_le`) |
| `spinnotes:L0a`(1)–(2) | **Proved** | `Spin/SpinD3V` (`spinDV`), `Spin/SpinZL0a*` (`spinZ_L0a_dense`) |
| `spinnotes:L0b`(1)–(2) | **Proved** | `Spin/SpinZ{NuV,BeffBound}` (`spinZ_L0b_part1`, `spinTestClass_exp_decay`), `Spin/SpinZH8{Kernel,Holo,Shift}` (`spinZ_L0b_part2`) |
| `spinnotes:L0b`(3) | **Proved** | `spinZ_eqL3_strip`; `Spin/SpinZ{SlitJensen,EqL21,EqL16,EqL17,FullPairing,RefCrossing}` (full-class `μ_ref` pairing and `eq:L13`) |
| `spinnotes:L1`(1)–(2), `L2`(1)–(3) | **Proved** (as used by Part L) | `Spin/SpinZ{DensityFactor,DensityL6,DensityL7,VirasoroD,Narain*,Dominance*,RefCrossing,EqH13}` (`spinZ_L11_L12_narain`, `spinZ_muRef_thermal_crossing`, `eqH13_N`) |
| `isl:F3`(1)–(3), `eq:F21`–`F23`, `eq:F-I` | **Proved** | `Spin/SpinZ{UOrig,F3Mono,F3LowEnergy,F3FarStrip,F3Interior,F3Compare}`, `SpinZSzC1*` |
| `isl:F4`, `eq:F29`, `eq:F29a` | **Proved** | `Spin/SpinZSlitL1` (`spinZ_eqF29`), `Spin/SpinZSlitPJ` (`spinZ_eqF29a`), `plainRow_bound_all` |
| `isl:H0`, `eq:H1`–`H4` | **Proved** | `Spin/SpinZ{SlitChart,ChartBij,ChartSlit,ChartCover,ChartDescent,RhpPoisson,EqH2,EqH2Slit,MultiplierCauchy,MultiplierFamily,SlitPJ}`; `U_orig` by the folded Poisson integral (`SpinZUOrig`) |
| `isl:H1`(1)–(4), `eq:H5`–`H18` | **Proved** (Wiener form) | `Spin/SpinZ{BromwichChiral,BromwichSeries,BromwichSubtract,BromwichAlgebra,BromwichH11,EqH13,WienerH13,EqK14}` |
| `isl:H2`(1)–(2), `eq:H25`–`H28` | **Proved** (`eq:H27` not needed) | `Spin/SpinZ{FStar*,D0Identity,SeriesInversion,MultiplierInverse,MultiplierSummable,MultiplierLocal,WienerExp,EqK13}` |
| `eq:K-aux1`–`K-aux` | **Proved** (from `SpinZAuxEnclosure`) | `Spin/SpinZAux{Tangent,Poisson,Integrable,Margin}` (`aux_margin_plus`) |
| `spinnotes:K1`, `K2`, `K4`, `K4a` | **Proved** (from `SpinZEnclosures`) | `Spin/SpinZ{K1Growth,K1Slit,K2,K4Clamp,TipJet,NearTipSlit,K29,CoefMult}` |
| `spinnotes:L3`(1)–(3), `eq:L16`–`L18a` | **Proved** | `Spin/SpinZ{SlitJensen,EqL21,EqL16,EqL17,FullPairing,EqL18a,EqL18}` |
| `spinnotes:L3a`, `eq:L29a`–`L30`, `eq:L-scaled-tip` | **Proved** (from `SpinZEnclosures`) | `Spin/SpinZTip*`, `SpinZL6Circle{Gen,Box,Poly}`, `SpinZL6ScaledFull` (`spinZ_scaledTip_full`), `tip_uniform_compact` |
| `spinnotes:L4`, `eq:L24a`, `eq:L22` | **Proved** (from `SpinZAuxEnclosure`, `SpinZEnclosures`) | `Spin/SpinZL4*` (`spinZ_L4_unconditional`, `spinZ_L4_thr_unconditional`, `spinZ_L4_gap_unconditional`, `l4PartINuV_unconditional`; case (b) `l4PartIBoxSlice_of_enclosures` in `SpinZL4BoxSlice`) |
| `spinnotes:L5`–`L6`, `eq:L27`–`L29` | **Proved** (from `SpinZAuxEnclosure`, `SpinZEnclosures`) | L.5: `SpinZL5Shift`, `SpinZNuTildeShift`, `SpinZNuTildeIntegral`, `SpinZL5Diff`, `SpinZL5Sign` (`spinZ_L5_eqL28`). L.6: `SpinZL6Box` (`eq:L29` slice form, ranges (i), (iv)), `SpinZL6RangeII`, `SpinZL6RangeIII`, `SpinZL6LowSlice`, `SpinZL6LowE`, `SpinZL6LowUncovered` (low energies at `(6K,3K)`), `SpinZL4TipPointwise`, box-tip disc chain `SpinZL4Box{Tip,K42,K43,Slice}` (any shift pair), bridge `SpinZL6Localisation`; headline `spinZL6Localisation_holds` (`SpinZL8Final`) |
| `spinnotes:L7`(1)–(5), `eq:L34`–`L41` | **Proved** (from `SpinZEnclosures`) | `SpinZL7Chart`, `SpinZL7PotJet`, `SpinZL7L41` (`eq:L41`, `eq:L-polynomial-circle`), `SpinZL7Band` (`eq:airy-band-mass`, no L.5(2) needed), `SpinZL7Inverse` (`spinZ_L7_part4`), `SpinZL7Average` (`spinZ_L7_part5`) |
| `ap:lemHp`, `ap:thmQ`(4), `ap:thmB` | **Proved** | `Special/AiryCftLemHp` (`airy_lemHp`, `airy_lemHp_class`), `Special/AiryCft{QUnc,SignUncertainty,SignEqualityMain}` (`airyQ_hasSum_unc`, `airy_sign_uncertainty`, `airy_sign_equality_iff`); `Complex/Montel` (`montel`) |
| `spinnotes:L8` (`SpinZSlackL8`) | **Proved** (from `SpinZAuxEnclosure`, `SpinZEnclosures`) | `SpinZL8{NoCancel,Limit,Inputs,Rows,Hardy,Cardy,Assembly,Slices,Sign,Final}`; headlines `spinZSlackL8_of_enclosures`, `spinZLowerBound_of_enclosures` (`SpinZL8Final`) |
| `isl:finite`(b)–(c) | **Proved** (from the enclosures) | `Spin/SpinZFiniteBC` (`isl_finite_b/c_of_lower`), `Spin/SpinZL8Corollaries` |
| `spinnotes:L8a` (qualitative rigidity at `u₁ → a₁`) | **Partial** (follow-on F2): first paragraph proved (every subsequential limit of `𝓗_n` is `c · G_Ai`, `c > 0`, `∫ f = 0`); normalisation `c = 1/(2A_*)`, tightness and the measure conclusions open | `Spin/SpinZL8a` (`L8aLimit`, `spinZ_L8a_subseq_eq_smul_airyExtremal`), moving-cutoff sign facts `l8_sign_{neg,nontriv,signed}_moving` (`SpinZL8Sign`) |

## 2. Where Lean differs from the paper

All differences are proof routes; no stated result differs. TeX changes found on the way are recorded in QIprojects
`docs/agent_tasks/REVIEW_LOG.md` (2026-12-04/05 entries).

- Outer damping `B_0(ζ)^M` and the half-plane Poisson–Jensen inequality replace strip exhaustion; `U_orig` is defined by the
  folded Poisson integral, so `eq:K-aux` needs no Dirichlet uniqueness.
- `spinnotes:L4`(b)(ii)–(iii): the edge and `σ` bounds are transported explicitly from `κ_*` to `κ'`
  (`isEdgeMaj_transport`, `box_sigma_transport`) instead of the paper's monotone-in-`κ̃` argument and compactness;
  `K.4`(3) is used only for `Δ' ≥ 0.0038`.
- The box-tip bounds (`SpinZL4Box{Tip,K42,K43,Slice}`) are stated on a disc `|b' - b_t| ≤ R/4` and for any shift pair
  `(N, μ)`; L.6 uses them at `(6K, 3K)`, including slices with `t > κ_* a`.
- `spinnotes:L6`: `eq:L29` is summed slice by slice; the outside-box estimate is proved range by range
  (`SpinZL6Box`, `SpinZL6RangeII`, `SpinZL6RangeIII`, `SpinZL6LowSlice`, `SpinZL6LowUncovered`), all from existing deficit facts.
- `spinnotes:L7`(5): linear-jet freezing (`airyLinJetCoeff`) instead of differentiation in a real spin parameter.
- `spinnotes:L8`: the abstract limit argument (`L8Limit.le_airyZero`, `noCancel_integral`) is separated from the concrete
  rows (`L8Seq.rowFacts`) and the sign facts (`l8SignFacts_of_localisation`); the `L¹` field is proved from L.7 alone;
  `u₁ ≤ a₁/2` replaces `u₁ < -1`.

## 3. Follow-on work

- **F2**, `spinnotes:L8a`: the first paragraph (equality case for moving cutoffs) is in `SpinZL8a`. Remaining, in order:
  (a) `f_θ = 0` for the high-spin taper and local high-spin `L¹` vanishing (keep the spin penalty in `airyPotV_cancel`;
  rule out `c · G_Ai` from the `e^{-cδ²√u}` decay); (b) tightness, the `B_eff`, vacuum and sign-mass limits; (c) every
  sub-weight limit is a nonnegative multiple of `G_Ai`, pointwise no-cancellation and `c = 1/(2A_*)`, full-sequence
  convergence; (d) total-variation convergence of the pushforwards.
- **Enclosures**: `SpinZEnclosures` and `SpinZAuxEnclosure` are the computer-assisted certificates of `spinnotes:K4`, `K4a`
  and `eq:K-aux3`; discharging them in Lean needs kernel-checked interval arithmetic (owner decision).
- **Cleanups**: `tip_average_scaled_plain_all` (`SpinZL6RangeIII`) re-proves `tip_average_scaled_plain` for `Δ ≤ 1` and
  should replace it in `SpinZL6Scaled`; other duplicates found in review go here.
