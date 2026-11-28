# FIVE-L design note (sharp lower bound for the five-term expansion)

Work package FIVE-L of `PLAN.md`: done at Virasoro. `FiveTerm/LowerMainVirasoro.spinless_lower_of_inputs` is the first display of
`cts:lower-main` (Theorem C9) and the lower half of `thm:spinless-expansion`, unconditional, remainder `-C c^{-1}` (Lean's `c` is the
paper's `c' = c - 1`; `FixedWeightProblem.Delta_best c~ = c~/12 + T_V c~` is the paper's `Delta_best(c~+1)`). Declarations and axiom
guards: `THEOREM_MAP.md` (`FiveTerm/Lower*`). Sources: `CFT/modular_bootstrap/paper/constant_term_slit_strip.tex` (C5-C9),
`constant_term_lower_log.tex` (`ctl:*`), `remainder.tex`.

## Shape of the proof

`cts:lower-main` is a contradiction argument: a weakly feasible test whose largest sign change is `K c^{-1}` below the five-term value has
Langer-chart displacement `u~_1 - phi_c(a_1) >= K' c^{-4/3}`, while one good circle and the node slope bound it above.

| step | content | Lean |
|---|---|---|
| localisation | `u~_1 - a_1 = O(c^{-1/3})`, `rem:corL`, `c0Star < 0` | `corL_virasoro`, `lowerPrelim_virasoro`, `c0Star_neg` |
| chart | shifted Airy chart `phi_c = uhat^{-1}`, `cts:cauchy-dual` (1), `cts:phic-exp` | `virasoroChart_holds`, `fj_inverse_chart`, `virasoroPsiEps_spec` |
| good circle | `eta(R) <= C c^{-1/3}`, `ctl:pass2` | `lowerPass2_of_chart` |
| combined identity | `cts:rosc-uncond` (4), vacuum term `gVac/(2 pi cardyNorm)` | `virasoro_combined` (`virasoro_rosc`, `virasoro_dual_id`, `virasoro_kedge_signed`, `virasoro_kedge_outer_of_delta`, `virasoro_D_orth`, `virasoro_dual_pairing_bound`) |
| Boas positivity | band tail `>= -O(c^{-4/3})`, `cts:boas`, `ctl:freeze` | `virasoroBoas_holds`, `boas_freezing_estimate`, `boasH_growth` |
| assembly | first node, Langer identification, chart conversion | `lowerPhase_of_inputs`, `lowerPhase_virasoro`, `dimension_ge_of_phase_ge_sharp`, `spinless_lower_of_inputs` |

## Notes for later work

* The conversion layer (`LowerPhaseChart`, `LowerPhaseSharp`) is generic in `(c_0, gamma_0)`; everything else is built on `virasoroProblem`.
  FIVE-W needs a general chart/amplitude interface at the transfer boundary, and `teb:quant_c1_near` when `c_0^* >= 0`.
* The generic `Lower*` statements use `FixedWeightProblem` data only where the existing API is `prob`-generic; the analytic cores
  (`LowerBoasResidue`, `LowerDyadic`, `LowerFoldChart`) are `prob`-free.
* Not formalised: the `c`-centred second display of `cts:lower-main`, `cts:cauchy-dual` (2), the fold reduction FJ (1), the multiscale
  `ctl:dyadic` bootstrap (off the headline path), `teb:quant_c1_near`, `rem:thmOloc` (not needed).
* Paper I (`SignUncertainty`) phase-free cores reused or reusable: `CtBoasAverage`, `CtBoasTent`, `CtBoasFreeze`, `CtChartIft`, `CtChartInverse`,
  `CtSdEval`, `CtDualId`, `CtRoscEta`, `CtDyadicRadius`; the Hankel-phase declarations are not (Paper II's phase differs).
