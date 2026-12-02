# INT-7 (`int:cont-spin`) work-in-progress drafts

Six agy drafts (2026-11-28, 5,279 lines) for the continuous-spin integer-degeneracy theorem INT-7, kept here so they are
not lost. **Not compiled, not imported, not verified**: no proof placeholder by grep, but they have never been built
against `master`. The `.lean.wip` extension keeps them out of the build and of CI.

Intended route (see `FormalResearch/ModularBootstrap/PLAN.md`, INT-7): finish `int:cont-spin` on top of
`Spin/SpinCheb2D.cheb2d_explicit` (the explicit 2D floor; the TeX now cites only `int:cheb2d-explicit`).

- `SpinContHelpers` — square/sqrt map continuity and measurability
- `SpinContCells` — staircase cells, measurability
- `SpinContShellSetup` — disjointness, measure sums, `spinΩ_eq`
- `SpinContCellExtract` — `spinCellExtract_exists`
- `SpinContAggStep` — `spinShellSetup_aggStep`
- `SpinContAsymp` — `ξ̄` bounds, weighted-power and `P₀` product bounds

To use: rename to `.lean` under `FormalResearch/ModularBootstrap/Spin/`, build module by module, review against the TeX.
