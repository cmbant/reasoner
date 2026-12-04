# FIVE-W Design: Formalising the General-Weight Five-Term Expansion in Lean

**Target (Paper II, `CFT/modular_bootstrap/paper/constant_term_universality.tex`):** Theorem `ctu:main`, eq. `ctu:five`. For `(w,Q)` satisfying `(H_w)` (`FixedWeightProblem`, integer `w ≥ 1`, `p = w - 1`, `Q = ∏ (1 - q^{μ_ℓ})`) and `n = c̃` (`c̃ = c - c_vac`), there are `c̃_0, C_-, C_+` with, for `c̃ ≥ c̃_0`,
```
-C_- c̃^{-1} ≤ Δ_best^{(w,Q)}(c̃) - P_5(c̃) ≤ C_+ c̃^{-1} log c̃,
P_5(c̃) = c̃/Λ_V + A_opt c̃^{1/3} + c_0^*(w,Q) + c_1^Langer c̃^{-1/3} + d_2^*(w,Q) c̃^{-2/3},
```
where `c_0^* = α_tip g_1`, `d_2^*` comes from `g_1, g_3` (`ctu:consts`), and `Λ_V, A_opt, c_1^Langer` are the Virasoro constants. The `c`-centred form uses `B_0^* = c_0^* - c_vac/Λ_V`, `d_{2,c}^* = d_2^* - (c_vac/3) A_opt`. Companions: `ctu:O1` (bounded remainder and constant term), `ctu:table`, `ctu:jets`, `ctu:piece4`, `ctu:common-functional`, `ctu:weight`, `ctu:strip`, `ctu:tip-window`, `ctu:tip-kernel`. Lean targets: the five clauses of `UpperMainInputs src W K G g1 γ0` fed to `sharp_upper_of_inputs` with `ShiftSource.ofProblem prob` (`ofProblem_Delta_best`), and `LowerPhaseStatementSharp prob c0 γ0 C` fed to `delta_best_ge_of_phase_sharp`; the bounded-remainder part of `ctu:O1` is `pmix_o1_common (CommonSource.ofProblem prob)`, independent of the sharp transfer.

**Corpus baseline (reasoner `master`, 2026-12-03):**
- `FiveTerm/`: **1,031 files, 262,132 lines** (`Lower*`: 76f / 57,814L; `Outer*`: 24f / 13,795L; `Upper*`: 873f / 173,685L; `Comb*/Virasoro*/other`: 58f / 16,838L).
- `GeneralWeight/`: **20 files, 22,959 lines** — already proves the weak general-weight lower bound `generalWeight_T_weak_c0_lower` (for every `ε > 0`, eventually `TStar c + c0StarOf … - ε ≤ T_weak c`: the constant term, not order `c'^{-1/3}`), and crucially **already supplies four of the hardest `(w, Q)` building blocks** for the sharp lower half (`OuterPhaseChart`, `LeadingCardyHankel`, `NearThresholdC1`, `GwHalfCubic`, `MesoscopicBoasGrowth`).
- `Upper/Hankel/`: **already proves** the general-order `p = w - 1` Hankel representation (`EdgeRepresentationP.edge_hankel_representation_P` = `fw:e1.2a`) and leading asymptotics (`HankelOrderPAsym.hankelOrd_expansion`, `exists_hankelEpsOrd_bounds`, `hankelEpsOrd_sector_bound`, `exists_norm_hankelOrd_le`) for every `p : ℕ`.
- `WeightAxioms/ComplexAsymptotics.lean`: **already proves** `cardyComplexExpansion` (complex `O(1/c)` Cardy expansion and derivatives) for any `prob : FixedWeightProblem`.
- `FixedWeightBand/BootstrapWHB.lean`: **already proves** the general-`FixedWeightProblem` two-edge bootstrap instance `bootstrapHB_of_YVForW` (currently with violator hypothesis `T < Δ(a_1)`, see §2 `(S)` and §5).

---

## 1. Route

### 1.1 Executive Summary

- **Lower half (FIVE-W-L):** Follow the **paper's macroscopic transfer** (`constant_term_universality.tex` Lower transfer table + `constant_term_lower_log.tex`) by **parametrising existing FIVE-L over a `LowerDatum` structure in place** and instantiating it at Virasoro (re-deriving every existing Virasoro headline) and at general `(w, Q)`. **Do NOT try to extend the `GeneralWeight/` mesoscopic-circle route** to `-C c'^{-1}`: mathematically it hits an irreducible `O(c'^{-3/4})` barrier (detailed below). Reusing `GeneralWeight/` + `FixedWeightBand/` reduces the genuinely new mathematics for FIVE-W-L to ~5–7k lines (plus ~6–8k lines of mechanical datum plumbing).
- **Upper half (FIVE-W-U):** Follow the **paper's transfer** (`ctu:weight`, `ctu:strip`, `ctu:tip-window`, `ctu:tip-kernel`, and the Upper transfer table) by **parametrising existing FIVE-U over `OuterStripDatum` + `UpperDatum` structures in place** and instantiating them at both Virasoro and `(w, Q)`. Crucially, spot-checks show that **Lean's existing FIVE-U already avoids assuming `c_1(δ) > 0`**, already formalises `ctu:tip-kernel` (1) (`UpperE7TauChartContProof`), and already has order-`p` Hankel and general-weight complex Cardy expansions. Consequently, **> 95k of the 173.7k lines of `Upper*` are purely mechanical `(M)` refactoring**, while the genuinely new `(w, Q)` analysis `(E)` is concentrated in `Outer*`, `E0`, `E3`, `E4`, `E5/E9/A3`, `E10`, and `A5` (~12–16k new lines).

### 1.2 Lower Half: Why Macroscopic Transfer Over `LowerDatum` (and Why Not Mesoscopic)

**Can `GeneralWeight/`'s mesoscopic route (`GW_ROUTE.md`) be upgraded to `-C c'^{-1}`?**
**No — not without turning it into the macroscopic route.** In the Airy chart `u`, a `-C c'^{-1}` bound on `T` requires closing the lower inequality to `O(c'^{-4/3})` in `u` (since `dΔ/du ≍ c'^{1/3}`). The mesoscopic route (`R ~ c'^{1/2}`, `η(R) = O(1)`) fails at four independent places:
1. **Half-disc oscillation remainder (`airy_halfdisc_rosc`, `fs_pairing_1`):** gives `O(R^{-3/2} η(R))`. At `R ~ c'^{1/2}` with `η = O(1)` this is `O(c'^{-3/4}) ≫ c'^{-4/3}`. Reaching `O(c'^{-4/3})` forces **both** macroscopic `R ≍ c'^{2/3}` (giving `R^{-3/2} ~ c'^{-1}`) **and** `η(R) = O(c'^{-1/3})` (which is precisely the dyadic/pass-2 feedback `ctl:dyadic` from the two-edge bootstrap `teb:bootstrap`).
2. **Dual identity & Bessel/Cardy two-term expansion (`ctu:weight`, `ctu:strip` (2)):** dropping the `O(1/c)` Cardy correction `a_2^{(w,Q)}/c` and the order-`p` Hankel second term `(4p^2 - 1)/(8z)` leaves `O(c'^{-1/2} log c')` in `LowerDualId` — acceptable for `o(1)` in `GeneralWeight/LeadingDualId.lean`, fatal for `O(c'^{-4/3})`.
3. **Full signed CFU kernel (`LowerKedgeSigned`):** `GeneralWeight/` uses a coarse uncancelled edge kernel (`O(c'^{-1/2})`); sharp `O(c'^{-4/3})` requires the full signed pairing `FS.1` (`FineOrderSigned`).
4. **Second-derivative Boas freezing (`ctl:freeze`, `LowerBoasFreeze*`):** `GeneralWeight/`'s first-derivative Boas gives `O(c'^{-1/2} log c')`; sharp `O(c'^{-4/3})` requires the centre-averaged Gaussian freezing `boas_freezing_estimate` (`LowerBoasFreeze.lean`).

**What is proved in the TeX vs what is already in Lean vs what is new Lean work (Lower half):**
- **Proved in TeX (`constant_term_universality.tex`, Lower transfer table, 8 rows):** every step of FIVE-L transfers verbatim once:
  1. `LowerPass2Top` uses `teb:bootstrap` (6) + `teb:quant_c1_near` (working for **both signs** of `c_0^*(w, Q)`, i.e. non-violators `u_T ≤ a_1` with `|u_T - a_1| ≤ K_1 c'^{-1/3}`),
  2. `LowerEdgeAsymp` / `LowerDualId` include the `O(1/c)` Cardy correction `a_2^{(w,Q)}/c` and order-`p` Hankel second term `(4p^2 - 1)/(8 k x)`,
  3. `LowerKedge*` / `LowerBoasFreezeWeps` use `GoutWA` and `W_slit^{(w,Q)}` (via `ctu:strip` (2)–(3) for `θ_out^{(w,Q)}`, `W_1^{(w,Q)}`),
  4. `LowerMain` replaces `c_0^* = -1/2` by `c0StarOf prob.w hw prob` (dropping any `c_0^* < 0` assumption).
- **Already proved in Lean for general `(w, Q)` (ZERO new math needed!):**
  - `GeneralWeight/OuterPhaseChart.lean`: full `LowerChart (c0StarOf prob.w hw prob) (gamma0WA ...) (gwC1 ...) (gwPhi ...) (gwUhat ...)` at `O(c'^{-4/3})` precision!
  - `GeneralWeight/LeadingCardyHankel.lean`: `generalWeight_strip_bounds` = `ctu:strip` (1)!
  - `GeneralWeight/NearThresholdC1.lean`: `nearThreshold_psiTilde_c1` and `generalWeight_nodes_lower` (handles arbitrary sign of `c_0^*(w, Q)`!).
  - `GeneralWeight/GwHalfCubic.lean`: `gwHalfCubic : HalfCubicData` for `GoutWA` (with exact identity `gwPsi n - gwPsi 0 = virPsi n - virPsi 0`!).
  - `GeneralWeight/MesoscopicBoasGrowth.lean`: `gwBoasH_growth` = `cts:h-growth` for general `(w, Q)`!
  - `FixedWeightBand/BootstrapWHB.lean`: `bootstrapHB_of_YVForW` for general `prob : FixedWeightProblem` (needs only the signed/non-violator `teb:bootstrap` (6) wrapper; see §2 `(S)`).
- **New mathematics?** None — 100% of the lower route is proved in the TeX. Only the Lean formalisation of the `(E)` / `(S)` rows in §2.1 and the `(M)` datum refactoring remain.

### 1.3 Upper Half: Generic FIVE-U Over `OuterStripDatum` + `UpperDatum`

**Why parametrise FIVE-U in place rather than duplicate or seek an alternative route?**
- Duplicating even the Virasoro-touching files of `Upper*` (651 files, 127,364 lines) is completely infeasible and violates the reasoner rule *"generalise in place, re-derive the old declaration"*.
- Conversely, an alternative upper construction (e.g. trying to reuse the Virasoro comb directly as a black box via `ctu:common-functional`) **does not work for `ctu:main`**: `ctu:common-functional` explicitly only gives `O(1)` (`ctu:O1`, already a corollary of `ctu:main`), whereas the `c'^{-1/3}` term `c_0^*(w, Q)` depends genuinely on `(w, Q)` and therefore requires the `(w, Q)` outer phase `θ_out^{(w,Q)}` in the comb (`ΔΦ_δ^{(w,Q)}`, `δφ_δ^{(w,Q)}`), the `(w, Q)` subleading cancellation `C_sub^{up,(w,Q)}`, and the `(w, Q)` order-`p` Hankel / `a_2^{(w,Q)}` estimates.
- **What makes in-place parametrisation surprisingly clean (three verified structural discoveries):**
  1. **`UpperMainInputs` (`FiveTerm/UpperMainInputs.lean`) is ALREADY generic** over `(src : ShiftSource) (D : OuterDatum)`! Its 8 clauses (`E1`, `E2`, `E3`, `E4`, `E5`, `E6`, `E7`, `E8`, plus `A1`–`A5`) already factor the entire upper assembly cleanly.
  2. **Lean's FIVE-U ALREADY handles either sign of `c_1(δ)`!** Spot-checking `UpperE1Mc.lean`, `UpperE1QHalf.lean`, `UpperE1Quantile.lean`, `UpperE2Tip.lean`, `UpperE6TipInt.lean`, `UpperE6TipLin.lean`, `UpperE7TauChartContProof.lean`, `UpperE7TipArg.lean`, and `UpperA5FPFinal.lean` confirms that Lean NEVER used `c_1(δ) > 0` (nor did it invert `M_c` on `[ξ_*, χ_1^sh]`), and `UpperE7TauChartContProof.lean` ALREADY proves the contour comparison `ctu:tip-kernel` (1).
  3. **The `e^{-π x}` decay in `OuterS4a` is ONLY ever used as `≤ 1` or as an integrable/faster-than-polynomial tail `e^{-α x}` (`α > 0`)!** Across all 10 `Upper*` files citing `outerS4a`, 9 only apply `exp(-(π * x)) ≤ 1`, and the sole remaining one (`UpperE0Decay.lean`) + `OuterS4b.lean` only need `e^{-α x} τ^3 ≤ C` and `IntegrableOn (fun y => exp(-α y)) (Ioi (xiStar + 1))` for ANY `α > 0`. Parameterising `outerS4a` by a positive datum field `decayRate : ℝ` (`α = π` for Virasoro; `α = min(π, 4π μ_min) / 2` for general `(w, Q)`, absorbing the `(1 + x)` factor at `μ = 1/2`) lets `OuterS4b`, `E0`, `E1`, `E2`, `E6`, `E7`, `E8`, `A1`, `A2`, `A4` transfer with zero structural change!

- **What is proved in the TeX vs what needs care in Lean (Upper half):**
  - Every step of the Upper transfer table (`constant_term_universality.tex`, rows C10–C15 + `ctu:weight`, `ctu:strip`, `ctu:tip-window`, `ctu:tip-kernel`) is proved in the TeX.
  - **One important Lean upgrade over existing `Upper/Hankel/HankelOrderPAsym.lean`:** currently `HankelOrderPAsym.lean` proves `hankelOrd_expansion` with error `‖ε_p(z)‖ ≤ C_p / ‖z‖` (1-term expansion). For `E4` (Region I Hermitian factor `H_{Hank,p} = 1 - i(4p^2 - 1)/(8 k_x (V - i/2)) + O_p(c^{-2})`, `ctu:weight` (3)) and for FIVE-L's `LowerEdgeAsymp` (`besselV_three_term`), we need the **two-term** order-`p` Hankel expansion with `O_p(‖z‖^{-2})` remainder (explicitly proved in `ctu:weight` (3) via one extra integration by parts on the Hankel/Laplace integral; ~400–600 lines in `Upper/Hankel/`).
  - **One important Lean fix in `E9` (`UpperE9Hat.lean`):** Virasoro (`p = 0`) integrates `x^{-1/2}` down to `x = 0` on the lowered edge. For `p ≥ 1`, `x^{-p - 1/2}` is NOT integrable at `0`; we must formalise TeX Step 3 (`x_0 = c^{-1}` split, bounding `[0, x_0]` directly via the unexpanded `J_p` / `I_p` integral).

---

## 2. Module Classification

Legend:
- **(M) Mechanical parametrisation:** Proof goes through verbatim once Virasoro constants/functions are replaced by datum fields. Suitable for cheap/mechanical refactoring agents.
- **(E) New weight-dependent estimate:** Needs genuinely new `(w, Q)` analysis. We cite the TeX transfer-table row and the changed mathematical quantity.
- **(S) Sign / range / decay assumption to check & adjust:** Existing proof has an extra Virasoro-specific sign, threshold, or decay-rate hypothesis (`c_0^* < 0`, `T < Δ(a_1)`, `e^{-π x}`, `p = 0` integrability at `0`, `|1+z^2|^{-5/4}`).
- **(X) Not needed at general weight:** Dead code, Virasoro-only legacy module, or Virasoro specialisation wrapper kept untouched / re-derived.

Exact file and line counts come from automated scan of `FormalResearch/ModularBootstrap/FiveTerm/` (`agy_scratch/fiveterm_scan.json`, `agy_scratch/group_fiveterm.py`).

### 2.1 FIVE-L (`FiveTerm/Lower*`: 76 files, 57,814 lines; 52 Vir-ref files, 43,129 lines)

| Layer | Prefix / Files | Files (Vir) | Lines (Vir) | Class | TeX Transfer Row & Changed Quantity / Spot-Check Receipts |
|---|---|---:|---:|---|---|
| **L0: Generic already** | `LowerFoldChart`, `LowerLangerBridge`, `LowerPhiDualDeriv`, `LowerBoas{Coord*,Residue,Slit*}`, generic helpers (24 files) | 24 (0) | 14,685 (0) | **(X)** (already generic) | No refactor needed. `fj_inverse_chart` (`LowerFoldChart.lean`), `LowerBoasCoord*` (2,203L), `LowerBoasResidue` (787L), `LowerBoasSlit{Entropy,PJ}` (1,369L) have 0 Virasoro refs. |
| **L1: Edge & Hankel** | `LowerBesselTwoTerm`, `LowerEdgeAsymp`, `LowerEdgeHankel` | 3 (2) | 4,297 (3,468) | **(E)** | **Lower table row 2 & `ctu:weight` (1)–(3):** Replace `besselI0C_two_term_sharp` (`p = 0`, coeff `1/8`) and Virasoro `V(x)` with order-`p` `I_p` two-term expansion (coeff `-(4p^2 - 1)/8`), `(2x)^p Q(e^{-4πx})`, and `a_2^{(w,Q)}/c` from `WeightAxioms.ComplexAsymptotics.cardyComplexExpansion`. *Spot-checked:* `LowerEdgeAsymp.lean` (L1–120: `besselV_three_term` hardcodes `1/8`, `virasoroV`, `1 - e^{-4πx}`). |
| **L2: Dual Identity** | `LowerDualId`, `LowerDualContour`, `LowerDualTail`, `LowerDualKern`, `LowerDualMain`, `LowerDualAsymp` | 6 (5) | 5,741 (4,627) | **(E)+(M)** | **Lower table row 3 & `ctu:weight` (1)–(3):** `LowerDualId.lean` (~1.2kL) needs **(E)** update for `(2x)^p Q`, `a_2^{(w,Q)}/c`, and order-`p` Hankel error (building on `GeneralWeight/LeadingDualId.lean`); remaining contour/tail/kernel plumbing (~3.4kL) is **(M)** over `LowerDatum`. *Spot-checked:* `LowerDualId.lean` (L1–100). |
| **L3: Signed `K_edge` / CFU** | `LowerKedge*` (13 files, incl. `LowerKedgeSigned`, `LowerKedgeCfu*`, `LowerKedgeAmp*`) | 13 (9) | 11,829 (9,240) | **(E)+(M)** | **Lower table row 4 & `ctu:strip` (2)–(3):** `H_3^{p/2}` and `Q`-factor enter `GoutWA` / `W_slit^{(w,Q)}` in the `K_edge` amplitude and `θ_out^{(w,Q)}` boundary phase (~2kL **(E)**, reusing `GeneralWeight/GwHalfCubic.lean` which already proves `gwHalfCubic` and `gwPsi n - gwPsi 0 = virPsi n - virPsi 0`!); the CFU/Airy/signed-pairing mechanics (~7.2kL) are **(M)**. *Spot-checked:* `LowerKedgeSigned.lean` (L1–100). |
| **L4: Chart** | `LowerChartMain` (+ 3 generic files in L0) | 1 (1) | 434 (434) | **(X)** (DONE for `(w,Q)`!) | **Already proved in `GeneralWeight/OuterPhaseChart.lean`!** `gwLowerChart` gives full `LowerChart (c0StarOf prob.w hw prob) (gamma0WA ...) (gwC1 ...) (gwPhi ...) (gwUhat ...)` at `O(c'^{-4/3})`. Keep `LowerChartMain.lean` as Virasoro specialisation. |
| **L5: Good circle & Pass 2 (`ctl:dyadic`)** | `LowerCorL`, `LowerDyadic`, `LowerGood*` (4f), `LowerPass2*` (3f), `LowerSign` | 10 (9) | 6,775 (6,186) | **(S)+(M)+(X)** | **Lower table row 1 (`ctl:dyadic`, `teb:bootstrap` (6), `teb:quant_c1_near`):** **(X):** `LowerGoodMain.lean` (1,086L) is unused (confirmed in `FIVEL_DESIGN.md`). **(S):** `LowerPass2Top.lean` calls `bootstrapHB_of_YVForW` with violator hypothesis `hT_a1 : T < Δ(a_1)` and `QuantC1B2Holds`; for `c_0^*(w, Q) ≥ 0` we may have `u_T ≤ a_1` (`x_tilde ≤ 0`). Must relax `BootstrapCore` / `BootstrapWHB` to `teb:bootstrap` (6) (dropping `hx_pos` & `P_theta_bound` for the `B_1 + B_2 ≤ C c'^{-1/3}` output) and use `GeneralWeight/NearThresholdC1.lean` (`nearThreshold_psiTilde_c1`) for uniform `C^1` node-slope control on `[a_1 - δ_*, a_1 + δ_*]`. Remaining `LowerPass2Main`, `LowerDyadic`, `LowerCorL`, `LowerSign` (~4.5kL) are **(M)**. *Spot-checked:* `LowerPass2Top.lean`, `LowerPass2Main.lean`, `FixedWeightBand/BootstrapWHB.lean`, `TwoEdgeBootstrap/Bootstrap.lean` (L295–341, 770–792). |
| **L6: `R_osc` & Combined Assembly** | `LowerRosc*` (2f), `LowerCombined*` (13f) | 15 (14) | 10,254 (9,627) | **(M)+(E)** | **Lower table rows 5–6:** `LowerCombinedDualR2Base.lean` (909L) has a small **(E)** piece (`virasoroV1C` / `V_1/(1-e^{-4πx})^2` Lipschitz weight near `ξ_*` → replaced by `V_1^{(w,Q)} / ((2x)^p Q(e^{-4πx}))` from `LowerDatum`); all remaining ~8.7kL (`LowerCombinedWindow*`, `LowerCombinedTrunc`, `LowerCombinedEc`, `LowerCombinedDualR2{,Aux,Dm,Eprime,Lobe,Mass,Win}`, `LowerCombinedAssembly`, `LowerRosc*`) are **(M)** over `LowerDatum`. *Spot-checked:* `LowerCombinedAssembly.lean`, `LowerCombinedDualR2Base.lean` (L1–100). |
| **L7: Boas Freezing (`ctl:freeze`)** | `LowerBoas{Assembly,BandBridge,Freeze*,Growth*}` (12 Vir-ref files; 7 other files are in L0) | 12 (10) | 8,997 (6,553) | **(E)+(M)+(X)** | **Lower table row 7 (`ctl:freeze`, `cts:h-growth`):** **(X) (DONE!):** `LowerBoasGrowth*` (3f, 1,591L) is ALREADY proved for general `(w, Q)` in `GeneralWeight/MesoscopicBoasGrowth.lean` (`gwBoasH_growth`). **(E):** `LowerBoasFreezeWeps.lean` (613L) needs `lowerWeps` and `unwrappedTheta` bounds for `GoutWA` / `W_slit^{(w,Q)}` (using `ctu:strip` (2)–(3) and `OuterStripDatum`). **(M):** `LowerBoasFreeze{,Coord,Gauss,Global,Osc,Taper,TaperBase}` (4,283L), `LowerBoasBandBridge` (1,568L), and `LowerBoasAssembly` (988L) are purely mechanical over `LowerDatum` (note: `LowerBoasFreeze` itself only reads `lowerWeps` and `unwrappedTheta` through `LowerBoasFreezeWeps`!). *Spot-checked:* `LowerBoasFreeze.lean` (L1–100), `LowerBoasAssembly.lean`, `LowerBoasGrowth.lean`. |
| **L8: Main Assembly** | `LowerMainDefs`, `LowerMain`, `LowerMainVirasoro`, `LowerPhase*` (2f), `LowerVirasoroPsi` | 6 (5) | 3,405 (2,994) | **(S)+(M)+(X)** | **Lower table row 8:** `LowerMainDefs.lean` + `LowerMain.lean` are ALREADY mostly abstract (`LowerInputs`), needing only **(S)** check that `c_0^* < 0` is never assumed in `spinless_lower_of_inputs` (`LowerMain.lean` works for arbitrary real `c0`! *Spot-checked:* `LowerMainDefs.lean`, `LowerMain.lean`, `LowerMainVirasoro.lean`, `LowerPhaseSharp.lean`). `LowerVirasoroPsi.lean` is **(X)** (Virasoro instantiation, kept as re-derivation). |

**FIVE-L Totals:** Of 57,814 lines: **~17.8kL** already generic/done for `(w, Q)` (`L0` + `L4` + `LowerBoasGrowth*` + unused `LowerGoodMain`), **~31kL** **(M)** mechanical refactoring over `LowerDatum`, **~6.5kL** **(E)** new weight-dependent analysis, **~2.5kL** **(S)** sign/non-violator bootstrap & `LowerMain` check.

---

### 2.2 `Outer*` (FIVE-S Strip & Envelope: 24 files, 13,795 lines; 14 Vir-ref files, 10,053 lines)

| Layer | Files | Files (Vir) | Lines (Vir) | Class | TeX Transfer Row & Changed Quantity / Spot-Check Receipts |
|---|---|---:|---:|---|---|
| **S0: Pure geometry** | `OuterH3`, `OuterTheta`, `OuterX`, `OuterPL`, `OuterKfun`, `OuterPhase`, `OuterRest*` (2f), `OuterHbarIm`, `OuterS4bPhi` | 10 (0) | 3,742 (0) | **(X)** (already generic) | Pure conformal map `ζ_D`, `H_3`, `τ(x)`, `φ_y(b)`, `y(x)`, `Dx`. 0 Virasoro refs. |
| **S1: Strip & boundary bounds (`S1`–`S3`)** | `OuterS1`, `OuterS3a`, `OuterS3*` (8 files: `OuterS3Assembly`, `OuterS3Bdry`, `OuterS3S1Bounds`, etc.) | 10 (10) | 9,144 (9,144) | **(E)+(S)** | **`ctu:strip` (1)–(3) & `ctu:piece4`:** Virasoro `G_out = G_{1,1}` is replaced by `GoutWA = H_3^{p/2} G_{1,Q}`. Must prove: (a) `H_3(ζ_D(b))^{-p/2}` strip upper/lower bounds (`|E_sm^{(w,Q)}| ≍ (1+|Re b|)^{-p-1/2} e^{-2π|Re b|}`), (b) Schwarz reflection & strip bounds for `log(1 - e^{-4π μ_ℓ F(v)})` on `|Im v| ≤ 1/8` (`ctu:strip` (1) already in `GeneralWeight/LeadingCardyHankel.lean`!), (c) `|θ_out^{(w,Q)}'(τ)|, |θ_out''|, |θ_out'''| ≤ C e^{-α τ}` with **`α = min(π, 4π μ_min)/2`** **(S)** (replacing hardcoded `π`, absorbing `(1+τ)` at `μ = 1/2`!). Note `OuterStripStatements.lean` (S2/S3/S4a/S4b) exports the contract. *Spot-checked:* `OuterStripStatements.lean`, `OuterS3Assembly.lean`. |
| **S2: `δφ_δ` & `ΔΦ_δ` (`S4a`, `S4b`)** | `OuterDphi`, `OuterS4b`, `OuterBridge`, `OuterStripStatements` | 4 (4) | 909 (909) | **(M)+(S)** | **`ctu:strip` (2)–(3) & Upper table row C10:** Once `thetaOutT_data` is abstracted into `OuterStripDatum` with general `decayRate α > 0`, `OuterDphi` and `OuterS4b` (`integrableOn_dphi_deriv`, `hasDerivAt_param`, `ΔΦ_δ` holomorphy & `Re ΔΦ_δ = 0` on `E_+`) are 100% **(M)** (changing `Real.pi_pos` on line 78 of `OuterS4b.lean` to `D.hDecayRate`). *Spot-checked:* `OuterS4b.lean` (L1–160). |

---

### 2.3 FIVE-U (`FiveTerm/Upper*`: 873 files, 173,685 lines; 651 Vir-ref files, 127,364 lines)

| Layer / Package | Prefix / Scope | Files (Vir) | Lines (Vir) | Class | TeX Transfer Row & Changed Quantity / Spot-Check Receipts |
|---|---|---:|---:|---|---|
| **U0: Generic pre-US & comb** | `UpperMainInputs`, `UpperAssembly`, `UpperSmoothEnv`, `UpperDetuning`, `UpperPhaseChart`, `UpperTipMatch`, `UpperPair*`, `UpperAiry*`, `UpperTipSharedD` | 13 (1) | 3,943 (385) | **(X)** (already generic) | `UpperMainInputs.lean` is ALREADY parametrised by `(src : ShiftSource) (D : OuterDatum)`! `Mixtures/JetsOuter.goutWA_near_I` ALREADY verifies `OuterDatum.near_I` (`|G| ≤ C |1+z^2|^{-5/4}`) for all `w ≥ 1` since `(1 + |log|1+z^2||)^{w-1/2} = O_w(|1+z^2|^{-1/4})` **(S checked OK!)**. *Spot-checked:* `UpperMainInputs.lean`, `CombClass.lean`. |
| **U1: Design & Contracts** | `UpperDesign`, `UpperEstimates`, `UpperEstimatesA4`, `UpperEstimatesA5` | 4 (4) | 1,443 (1,443) | **(M)+(E)** | **Upper table C10–C15 hub:** `UpperDesign.lean` (562L) defines all Virasoro objects (`EeExt`, `CsubUp`, `B0raw`, `c1Delta`, `FcVir`, `g1Vir`, `dphi`, `DeltaPhi`, `psiDelta`). Refactor into `UpperDatum` structure (§3.3) with `Virasoro` as `virasoroUpperDatum` and `(w, Q)` as `gwUpperDatum prob`. *Spot-checked:* all 4 files. |
| **U2: E0 (`ψ_δ` gluing)** | `UpperE0*` (13 files) | 13 (12) | 1,846 (1,781) | **(E)+(M)** | **`ctu:strip` (2)–(3) & `ctu:tip-window`:** `UpperE0Decay.lean` only needs `α = D.decayRate > 0` **(S checked OK!)**; `UpperE0Main.lean` glues `psiDelta` using `thetaOutT` jets (`GeneralWeight/OuterPhaseChart.lean` already has the `c_0^*`, `γ_0` jets!). ~400L **(E)** + ~1.4kL **(M)**. *Spot-checked:* `UpperE0Main.lean`, `UpperE0Decay.lean`. |
| **U3: E1 (Site geometry & quantiles)** | `UpperE1*` (47 files) | 47 (44) | 9,711 (9,289) | **(M)+(S)** | **Upper table C11 (1) & `ctu:tip-window`:** **(S checked OK!):** Spot-checks of `UpperE1Mc.lean`, `UpperE1QHalf.lean`, `UpperE1Quantile.lean`, `UpperE1Dphi.lean`, `UpperE1Dphi3.lean`, `UpperE1Taper.lean`, `UpperE1Ray.lean`, `UpperE1Rho1.lean`, `UpperE1TauJet.lean`, `UpperE1XSize.lean`, `UpperE1Cut.lean` confirm **NO `c_1(δ) > 0` assumption anywhere** and every `outerS4a` use only needs `exp(-α x) ≤ 1`! Only `UpperE1Theta3.lean` (~300L) reads `thetaOutT'''` (moves into `OuterStripDatum` **(E)**); remaining ~9.4kL are 100% **(M)**. |
| **U4: E2 (`log B_D` / `Φ̃` comb bounds)** | `UpperE2*` (11 files) | 11 (10) | 2,456 (2,331) | **(M)** | **Upper table C11 (1):** *Spot-checked:* `UpperE2Tip.lean` (integrates directly against `2 M_c'(y) dy`, uses `outerS4a` only with `exp(-α y) ≤ 1`, NO `c_1 > 0`), `UpperE2Sites.lean`. 100% **(M)** over `UpperDatum`. |
| **U5: E3 (Region II SDV)** | `UpperE3*` (33 files) | 33 (27) | 6,874 (5,876) | **(E)+(M)** | **Upper table C11 (3) & `ctu:weight` (1)–(3):** Needs **(E)** (~2.5kL): replace `hankelEps` (`p = 0`) by `Upper/Hankel/EdgeRepresentationP.edge_hankel_representation_P` + `HankelOrderPAsym.hankelOrd_expansion` (introducing `(b/x)^p`, which cancels `(1+|Re b|)^{-p}` from `E_sm^{(w,Q)}`), update `V_rep` with `(2x)^p Q(e^{-4πx})`, and replace `FcVir` by `FcW`. Remaining ~3.4kL contour/SDV algebra is **(M)**. *Spot-checked:* `UpperE3Point.lean`, `UpperE3Rep.lean`, `UpperE3VRep.lean`. |
| **U6: E4 (Region I Hankel, `B_0`, `C_pre`, `C_sub^up`)** | `UpperE4*` (10f), `UpperCfu*` (25f), `UpperB0*` (3f), `UpperAmp*` (4f), `UpperCpre*` (7f), `UpperBeven*` (6f), `UpperBodd*` (5f), `UpperCsub*` (12f), `UpperH*`/`UpperPsiUp*`/`UpperRegRoot*`/`UpperTau*` (67f) | 139 (109) | 31,786 (24,132) | **(E)+(M)** | **Upper table C11 (2), C11 (4) & `ctu:weight` (1)–(4):** Biggest `(E)` concentration (~4.5–6kL new math): (1) two-term order-`p` Hankel asymptotic `H_{Hank,p} = 1 - i(4p^2-1)/(8 k_x (V - i/2)) + O_p(c^{-2})` (extending `HankelOrderPAsym.lean`), (2) `B_0^{(w,Q)}` with `F(v)^p` cancelling `(F(v)/x)^p` and `Q`-ratio `Q(e^{-4πξ_*})/Q(e^{-4πF(V)})` (positive removable limit `B_0(0;0) > 0` unchanged up to `Q(e^{-4πξ_*})`), (3) `CsubUp^{(w,Q)}(x) = (ξ_*/x)^p CsubUp^{(1,Q)}(x)` (with `ν_0(Q)` small enough for `q_sub` regularity), (4) `psiUp` for `GoutWA` (`GeneralWeight/GwHalfCubic.lean` already gives `gwPsi`!). The CFU saddle-deformation, Cauchy-bound, and `B_even/B_odd` plumbing (~18–20kL) are **(M)**. *Spot-checked:* `UpperE4Final.lean`, `UpperCfuHankel.lean`, `UpperCsubSecant.lean`, `UpperB0Limit.lean`, `UpperCpreClause.lean`. |
| **U7: E5 (Decay)** | `UpperE5*` (4 files) | 4 (4) | 384 (384) | **(E)** | **Upper table C11 (5) & `ctu:weight` (1)–(3):** Order-`p` `edge_hankel_representation_P` decay bound (`Upper/Hankel/HankelOrderPAsym.exists_norm_hankelOrd_le` already proved!). Small **(E)** (~350L). |
| **U8: E6 (Region II floor)** | `UpperE6*` (89 files) | 89 (76) | 17,634 (15,074) | **(M)+(S)** | **Upper table C12 & `ctu:tip-window`:** **(S checked OK!):** *Spot-checked:* `UpperE6Low.lean`, `UpperE6TipInt.lean`, `UpperE6TipLin.lean` — NO `c_1(δ) > 0` assumption; `outerS4a` only used via `exp(-α y) ≤ 1`; `E6` only calls `E1` + `E2` + `E3` + `OuterS4a`. 100% **(M)** over `UpperDatum`! |
| **U9: E7 (Shifted Langer / tip kernel)** | `UpperE7*` (167 files) | 167 (123) | 32,130 (22,949) | **(M)+(S)** | **Upper table C13 & `ctu:tip-kernel`:** **(S checked OK!):** *Spot-checked:* `UpperE7Assembly`, `UpperE7Below`, `UpperE7BodyEsm`, `UpperE7EulerMac`, `UpperE7Final`, `UpperE7LangerJoint`, `UpperE7Lobe`, `UpperE7LogFexact`, `UpperE7Main`, `UpperE7Pair`, `UpperE7PieceDecomp`, `UpperE7TauChartContProof`, `UpperE7TauChartContTrace`, `UpperE7TipArg`. **Remarkable finding:** `UpperE7TauChartContProof` ALREADY formalises `ctu:tip-kernel` (1) (Cauchy rectangle comparison without `c_1 > 0`!); `UpperE7BodyEsm` uses `Esm` only through its `OuterStrip` contract (`|Esm| ≍ (1+|Re b|)^{-p-1/2} e^{-2π|Re b|}` — check one exponent `(1+|Re b|)^{-p}` in `UpperE7BodyEsm`, which cancels with `(b/x)^p` from `E3`, or note that `E7` works on the shifted kernel `G_geo` where `W_slit^{(w,Q)}` cancels!). 100% **(M)** over `UpperDatum` (with a 1-file check on `UpperE7BodyEsm` for the `Esm` power). |
| **U10: E8 (Window product)** | `UpperE8*` (100 files) | 100 (79) | 18,280 (14,250) | **(M)** | **Upper table C13 (window product):** *Spot-checked:* `UpperE8C5Height.lean` (`qSub` is comb subleading height, NOT weight `Q`!). Uses only `UpperDesign`, `E1`, `E4` (`qsub_reg`), `E7`. 100% **(M)** over `UpperDatum`! |
| **U11: E9 (Fixed-gap lobe)** | `UpperE9*` (7 files) | 7 (6) | 1,468 (1,218) | **(E)+(S)** | **Upper table C14 & Step 3 (`x_0 = c^{-1}` split):** **(S) CRITICAL FINDING:** `UpperE9Hat.lean` (L109) integrates `x^{-1/2}` all the way down to `x = 0` on the lowered edge (valid ONLY for `p = 0`). At general `p = w - 1 ≥ 1`, `(b/x)^p x^{-1/2} = b^p x^{-p-1/2}` is non-integrable at `0`. Must implement TeX Step 3: split `[0, ξ_*/2]` at `x_0 = c^{-1}` (bounding `[0, c^{-1}]` directly from `I_p` / `J_p` without expanding the Hankel kernel, and `[c^{-1}, ξ_*/2]` with `HankelOrderPAsym`). ~800L **(E)**. *Spot-checked:* `UpperE9Hat.lean`. |
| **U12: E10 (`G_geo` holomorphy)** | `UpperE10*` (8 files) | 8 (5) | 2,069 (1,341) | **(E)** | **`ctu:tip-kernel` (2) & `G_geo^{(w,Q)} ≡ G_geo^{Vir}`:** Define `tipThermalW x := (x/ξ_*)^{w - 1/2} * Q(e^{-4π x}) / Q(e^{-4π ξ_*})` (replacing `√(x/ξ_*) (1-e^{-4πx})^2 / (1-e^{-4πξ_*})^2`). Then `tipThermalW` cancels `W_slit^{(w,Q)}` **identically**, proving `G_geo^{(w,Q)} = G_geo^{Vir}`! So `E10`'s holomorphy & envelope bounds transfer in ~300L **(E)**! *Spot-checked:* `UpperE10Envelope.lean`, `UpperE10Geo.lean`. |
| **U13: A1, A2, A3 Assemblies** | `UpperA1`, `UpperA2`, `UpperA3` (+ helpers, 6 files) | 6 (6) | 797 (797) | **(M)+(E)** | `A1`, `A2` (~450L): **(M)** over `UpperDatum`. `A3` (`UpperA3.lean`, ~350L): **(E)** small update to call order-`p` `E5` and `E9` (`x_0 = c^{-1}` split). *Spot-checked:* `UpperA3.lean`. |
| **U14: A4 (Region I positivity)** | `UpperA4*` (82 files) | 82 (62) | 15,104 (11,531) | **(M)** | **Upper table C14 (Region I):** *Spot-checked:* `UpperA4MidQ.lean`, `UpperA4MidBk.lean` (confirmed `qSub` = comb height, NOT `Q`!). Depends solely on `UpperDesign`, `E1`, `E4`, `E7`, `E8`. 100% **(M)** over `UpperDatum`! |
| **U15: A5 (Vacuum expansion)** | `UpperA5*` (144 files) | 144 (78) | 26,963 (14,917) | **(E)+(M)** | **Upper table C15 & `ctu:weight` (1), `ctu:jets`:** *Spot-checked:* `UpperA5WindowCardy.lean` (ALREADY calls `WeightAxioms.cardyComplexExpansion virasoroProblem` — changing `virasoroProblem` to `prob` makes the complex Cardy expansion generic immediately!), `UpperA5WinFP.lean`, `UpperA5FPFinal.lean` (ALREADY works for either sign of `c_1`, `w ∈ [-1/2, W]`, `|e(w)| ≤ 1/4`). Needs **(E)** (~1.5–2kL) for `FcW = FcVir_base * (2 ξ_*)^p * Q(e^{-4πξ_*}) / (1 - e^{-4πξ_*})^2`, `a_2^{(w,Q)}` smooth `O_{C^1}(1/c)` in window and band, and `c_0^*(w, Q)` assembly; remaining ~13kL of `A5` is **(M)**. |
| **U16: Final & Paper** | `UpperFinalAssembly`, `UpperFinalUncond`, `UpperPaper*` (6 files) | 6 (5) | 797 (666) | **(M)+(X)** | Generalise `UpperFinalAssembly` / `UpperFinalUncond` over `UpperDatum` (~300L **(M)**), re-derive `five_term_upper_vir_uncond` (exact same name/type), and add `five_term_upper_gw_uncond` + `ctu:main`, `ctu:O1`, `ctu:table`. *Spot-checked:* `UpperFinalAssembly.lean`, `UpperFinalUncond.lean`. |

**FIVE-U Totals (`Upper*` = 173,685L):**
- Already generic / Virasoro-only wrappers **(X)**: **~46.3kL** (222 files with 0 Virasoro refs, plus Virasoro specialisation stubs).
- Purely mechanical parametrisation **(M)**: **~103–108kL** (E1, E2, E6, E7, E8, A1, A2, A4, plus mechanical portions of E0, E3, E4, A5, U16).
- New weight-dependent analysis **(E)+(S)**: **~12–16kL** (spread across `OuterS1–S3`, `Upper/Hankel` two-term order-`p`, `E0`, `E3`, `E4`, `E5/E9/A3`, `E10`, `A5`).

---

## 3. Datum Design & In-Place Refactoring Strategy

Per the reasoner rule (**"generalise in place, re-derive the old declaration"**), we introduce **three lean, layered datum structures** — never duplicating the 140k+ lines of downstream proofs — and keep every existing Virasoro declaration name and type intact as a thin instantiation wrapper (`virasoroLowerDatum`, `virasoroOuterStripDatum`, `virasoroUpperDatum`).

### 3.1 `OuterStripDatum` (Shared by FIVE-L and FIVE-U; replaces hardcoded `OuterStrip.*`)

```lean
structure OuterStripDatum where
  -- Weight / problem data
  prob : FixedWeightProblem
  w_int : ℕ                         -- p = w_int - 1 ≥ 0; w = (w_int : ℝ)
  hw_eq : prob.w = (w_int : ℝ)
  hw_ge1 : 1 ≤ w_int
  -- Decay rate α > 0 (Virasoro: π; general (w,Q): min(π, 4π μ_min)/2)
  decayRate : ℝ
  hDecayRate : 0 < decayRate
  -- Outer function and boundary phase
  Gout : ℂ → ℂ                      -- Virasoro: OuterStrip.Gout; general: GoutWA prob.w Q
  thetaOutT : ℝ → ℝ                 -- τ ↦ -arg Gout(e^{i θ(τ)})
  c0Star : ℝ                        -- Virasoro: -1/2; general: c0StarOf prob.w hw prob
  gamma0 : ℝ                        -- Virasoro: gamma0; general: gamma0WA prob.w hw prob
  -- Analytic strip/boundary contracts (S1, S2, S3, S4a, plus 3rd deriv for E1)
  hOuterDatum : OuterDatum Gout     -- |G| ≤ C |1+z^2|^{-5/4} (already proved for GoutWA!)
  hThetaDeriv : ∃ C > 0, ∃ Θ1 Θ2 Θ3 : ℝ → ℝ,
    (∀ τ, HasDerivAt thetaOutT (Θ1 τ) τ) ∧ (∀ τ, HasDerivAt Θ1 (Θ2 τ) τ) ∧ (∀ τ, HasDerivAt Θ2 (Θ3 τ) τ) ∧
    (∀ τ ≥ 0, |Θ1 τ| ≤ C * exp (-decayRate * τ) ∧ |Θ2 τ| ≤ C * exp (-decayRate * τ) ∧ |Θ3 τ| ≤ C * exp (-decayRate * τ))
  hStripS1 : ...                    -- |Gout(ζ_D(b))| ≍ (1 + |Re b|)^{-p-1/2} e^{-2π|Re b|} on strip
  hBdryS2 : ...                     -- |θ_out(x)| ≤ C √(x - ξ_*), boundary limits on E_+
  hOuterS3 : ...                    -- strip bounds on log Gout, derivatives, H_3^{p/2} factors
```

- **Proved at Virasoro by existing lemmas:** `OuterS1`, `OuterS3Assembly`, `OuterStripStatements`, `UpperE1Theta3`, `Mixtures/JetsOuter`. Zero new proofs!
- **New proofs at `(w, Q)`:** `GeneralWeight/LeadingCardyHankel.generalWeight_strip_bounds` already proves the `Q`-factor strip bound (`ctu:strip` (1)), `Mixtures/JetsOuter.goutWA_near_I` proves `hOuterDatum`, and `GeneralWeight/OuterPhaseChart.lean` already builds `thetaOutT`, `c0Star`, `gamma0` and their jets! Only `H_3(ζ_D)^{-p/2}` strip bounds + `Θ1, Θ2, Θ3` `e^{-α τ}` bounds (`ctu:strip` (2)–(3)) are new (~1.5–2kL).
- **Automatic downstream payoff:** `OuterDphi` (`dphi`), `OuterS4a`, `OuterS4b` (`DeltaPhi`), `UpperE1Dphi`, `UpperE1Dphi3` become 1-parameter corollaries of `D : OuterStripDatum`!

### 3.2 `LowerDatum` (FIVE-L; replaces Virasoro references in `Lower*`)

```lean
structure LowerDatum extends OuterStripDatum where
  -- Weight & edge kernel data
  Vweight : ℝ → ℝ                   -- x ↦ V_prob(x), matching prob.V
  V1coeff : ℝ → ℝ                   -- O(1/c) Cardy/Hankel correction V_1^{(w,Q)}(x)
  Wslit : ℝ → ℝ                     -- slit weight W_slit^{(w,Q)}(x)
  -- Already-proved chart & Boas growth contracts
  c1Chart : ℝ
  hc1Chart : 0 < c1Chart
  phiChart : ℝ → ℂ → ℂ
  uhatChart : ℝ → ℝ → ℝ
  hChart : LowerChart c0Star gamma0 c1Chart phiChart uhatChart
  hBoasGrowth : ...                 -- cts:h-growth (from GeneralWeight/MesoscopicBoasGrowth!)
  -- Two-term edge & dual-id contracts (L1, L2)
  hEdgeTwoTerm : ...                -- two-term order-p Bessel/Cardy asymptotic (ctu:weight (1)-(3))
  hDualId : ...                     -- sharp O(c^{-4/3}) dual identity with V1coeff & (4p^2-1)/8
  -- Signed K_edge & Boas freezing amplitude contracts (L3, L7)
  hKedgeSigned : ...                -- signed CFU pairing FS.1 for Gout / Wslit
  hWepsTheta : ...                  -- lowerWeps & unwrappedTheta C^2 bounds for Gout / Wslit
  -- Pass-2 top-moment contract (L5, signed/non-violator!)
  hPass2Top : ...                   -- B_1 + B_2 ≤ C c'^{-1/3} for |u_T - a_1| ≤ K_1 c'^{-1/3} (teb:bootstrap (6))
```

- **Proved at Virasoro by existing lemmas:** `LowerChartMain`, `LowerEdgeAsymp`, `LowerDualId`, `LowerKedgeSigned`, `LowerBoasGrowth`, `LowerBoasFreezeWeps`, `LowerPass2Top`.
- **Already proved at `(w, Q)`:** `hChart` (`GeneralWeight/OuterPhaseChart.gwLowerChart`), `hBoasGrowth` (`GeneralWeight/MesoscopicBoasGrowth.gwBoasH_growth`), and the half-cubic part of `hKedgeSigned` (`GeneralWeight/GwHalfCubic.gwHalfCubic`)!
- **New proofs at `(w, Q)`:** `hEdgeTwoTerm` (order-`p` two-term `I_p` + `cardyComplexExpansion`), `hDualId`, the `GoutWA`/`Wslit` adapter for `hKedgeSigned` and `hWepsTheta`, and `hPass2Top` (lifting `FixedWeightBand/BootstrapWHB` to `teb:bootstrap` (6) using `GeneralWeight/NearThresholdC1`).
- **Headline preservation:**
  - `LowerMain.lean` already exports `spinless_lower_of_inputs`. We add `generalWeight_lower_of_datum (D : LowerDatum)` and re-derive `LowerMainVirasoro.spinless_lower_uncond` as `generalWeight_lower_of_datum virasoroLowerDatum` (identical name & statement).

### 3.3 `UpperDatum` (FIVE-U; replaces `UpperDesign` hardcoded Virasoro objects)

```lean
structure UpperDatum extends OuterStripDatum where
  -- ShiftSource & OuterDatum bridge to existing generic UpperMainInputs!
  src : ShiftSource                 -- already in UpperMainInputs.lean
  -- Design primitives (currently hardcoded in UpperDesign.lean)
  Fc : ℝ → ℝ                        -- Virasoro: FcVir; general: FcW (with (2ξ_*)^p Q(e^{-4πξ_*}))
  g1Coef : ℝ                        -- Virasoro: g1Vir; general: g1OutWA (from Mixtures/JetsG1!)
  EeExt : ℝ → ℝ → ℂ → ℂ             -- extended comb/outer envelope E_e^{(w,Q)}
  CsubUp : ℝ → ℝ → ℝ                -- Virasoro: CsubUp; general: (ξ_*/x)^p CsubUp^{(1,Q)}(x)
  B0raw : ℂ → ℂ → ℂ                 -- Region I amplitude B_0^{(w,Q)}(s; a)
  psiDelta : ℝ → ℝ → ℝ              -- glued phase ψ_δ (from E0)
  tipThermal : ℝ → ℝ                -- (x/ξ_*)^{w-1/2} Q(e^{-4πx})/Q(e^{-4πξ_*}) (cancels W_slit!)
  -- Analytic contracts supplied by (E) packages and consumed by (M) packages
  hE0 : E0Contract ...              -- psiDelta C^2/decay & gluing (E0 → E1, E4, E7, A5)
  hE3 : E3Contract ...              -- Region II SDV with order-p Hankel (E3 → E6, A2)
  hE4 : E4Contract ...              -- Region I Hankel + B0ev + C_pre + qsub_reg (E4 → E7, E8, A4, A5)
  hE5 : E5Contract ...              -- order-p lowered-edge decay (E5 → A3)
  hE9 : E9Contract ...              -- fixed-gap lobe with x_0 = c^{-1} split (E9 → A3)
  hE10 : E10Contract ...            -- G_geo^{(w,Q)} = G_geo^{Vir} holomorphy/envelope (E10 → E7, A5)
  hA5Cardy : A5CardyContract ...    -- complex Cardy O(1/c) + a_2^{(w,Q)} smooth jets (A5)
```

- **Why this factoring is decisive:**
  - Every **(M)** package (`E1`, `E2`, `E6`, `E7`, `E8`, `A1`, `A2`, `A4`, and the mechanical core of `A5` + `UpperFinalAssembly`) takes `(D : UpperDatum)` (or just `(D : OuterStripDatum)` for `E1`/`E2`) and **never inspects `prob`, `p`, `Q`, or `H_3`**!
  - `UpperE10` proves `G_geo^{(w,Q)} = G_geo^{Vir}` as an exact identity (corrected: it is the ratio `tipThermalW / W_slit^{(w,Q)} = (1-y^2) sqrt(1+6y^2+y^4) = tipThermalVir / W_slit^{Vir}` that is weight-free, `ctu:moduli`; the product form first written here is false; done in `UpperE10GW`), so `E10` is tiny (~300L) and `E7` sees the **exact same `G_geo`**!
  - **Refactor-without-breakage pattern (every `(M)` module):**
    1. Keep the file in place; introduce a `section Generic` with `variable (D : UpperDatum)` (or `D : OuterStripDatum`) and generalise definitions/theorems as `fooOf D ...`.
    2. At the bottom of the file, re-derive the original Virasoro declaration:
       ```lean
       abbrev foo := fooOf virasoroUpperDatum
       theorem old_thm ... := old_thm_of virasoroUpperDatum ...
       ```
    3. This lets layers be refactored **bottom-up, one layer at a time**, keeping the entire downstream Virasoro build green at every single PR, with **zero breakage** to `five_term_upper_vir_uncond`, `spinless_expansion`, `spinless_expansion_paper`, or `spinless_expansion_physical`!

---

## 4. Ordered Work Packages & Parallel Batching

**Ordering:** Lower half FIRST (much smaller, self-contained, and builds `OuterStripDatum` + two-term order-`p` Hankel which the upper half directly reuses).

**Sizing key:** **S** < 500L, **M** 500–2,000L, **L** 2,000–10,000L.
**Agent type:** **Math** = mathematical agent (new `(w, Q)` proofs / TeX transfer); **Mech** = cheap mechanical agent (fixed target signature, datum plumbing only).

### Phase A: Shared Foundations (feeds both FIVE-W-L and FIVE-W-U)

| WP | Scope & Concrete Deliverables | Size | Agent | Depends On |
|---|---|---:|---|---|
| **WP-0** *(First concrete step!)* | **Two-term order-`p` Hankel & `I_p` asymptotics + `OuterStripDatum` skeleton.** Extend `Upper/Hankel/HankelOrderPAsym.lean` from `O_p(‖z‖^{-1})` to the two-term asymptotic with explicit `-(4p^2 - 1)/(8z)` coefficient and `O_p(‖z‖^{-2})` remainder (`ctu:weight` (3)), plus real-axis `I_p` two-term sharp expansion (`besselIp_two_term_sharp`). Define `OuterStripDatum` in a new file `FiveTerm/OuterStripDatum.lean` and instantiate `virasoroOuterStripDatum`. | **M** (~800L) | **Math** | none |
| **WP-1** | **General-weight `OuterStripDatum` (`ctu:strip` (1)–(3)).** Prove `gwOuterStripDatum (prob : FixedWeightProblem)` using `GeneralWeight/LeadingCardyHankel.lean`, `GeneralWeight/OuterPhaseChart.lean`, `Mixtures/JetsOuter.lean`: `H_3(ζ_D)^{-p/2}` strip bounds, `log(1 - e^{-4π μ_ℓ F(v)})` `C^3` strip bounds, `Θ_1, Θ_2, Θ_3` decay with `decayRate = min(π, 4π μ_min)/2` (absorbing `(1+τ)` at `μ = 1/2`). Parametrise `OuterDphi.lean` and `OuterS4b.lean` over `D : OuterStripDatum` (re-deriving Virasoro). | **L** (~2,200L) | **Math** | WP-0 |

### Phase B: FIVE-W-L (Sharp General-Weight Lower Bound)

| WP | Scope & Concrete Deliverables | Size | Agent | Depends On |
|---|---|---:|---|---|
| **WP-L1** | **Signed / non-violator two-edge bootstrap (`teb:bootstrap` (6)) & `LowerPass2Top`.** In `TwoEdgeBootstrap/Bootstrap.lean`, factor out `teb_bootstrap_hb_band_only` (parts 1–2 without `hx_pos` / `P_theta_bound`). In `FixedWeightBand/BootstrapWHB.lean`, add `bootstrapHB_band_of_nearThreshold` for `|u_T - a_1| ≤ K_1 c'^{-1/3}` (either sign of `c_0^*`) using `GeneralWeight/NearThresholdC1.lean`. Define `LowerDatum` (`FiveTerm/LowerDatum.lean`) and `virasoroLowerDatum`. | **M** (~900L) | **Math** | WP-0 |
| **WP-L2** | **General-weight L1–L2–L3–L7 `(E)` inputs.** Prove `(w, Q)` fields of `LowerDatum`: (a) `hEdgeTwoTerm` & `hDualId` using WP-0 two-term `I_p` + `WeightAxioms.cardyComplexExpansion prob` (`LowerEdgeAsymp`, `LowerDualId`), (b) `hKedgeSigned` & `hWepsTheta` for `GoutWA` / `W_slit^{(w,Q)}` using WP-1 + `GeneralWeight/GwHalfCubic.lean`, (c) plug in existing `gwLowerChart` & `gwBoasH_growth` to assemble `gwLowerDatum prob`. | **L** (~3,500L) | **Math** | WP-1, WP-L1 |
| **WP-L3** *(Parallelizable batch of 4!)* | **Mechanical `(M)` parametrisation of FIVE-L over `D : LowerDatum`.** Split into 4 disjoint file groups that touch ZERO overlapping files: **L3a** (`LowerDual*` contour/tail/kern, ~3.4kL), **L3b** (`LowerKedge*` CFU/pairing, ~7.2kL), **L3c** (`LowerPass2Main`, `LowerDyadic`, `LowerCorL`, `LowerSign`, `LowerRosc*`, `LowerCombined*`, ~13.2kL), **L3d** (`LowerBoasFreeze*`, `LowerBoasBandBridge`, `LowerBoasAssembly`, ~6.8kL). Each preserves Virasoro declarations via `virasoroLowerDatum`. | **4× L** (~30kL refactor) | **Mech** (4 parallel) | WP-L1 |
| **WP-L4** | **FIVE-W-L headline assembly.** Wire `generalWeight_lower_of_datum (D : LowerDatum)` in `LowerMain.lean`, instantiate at `virasoroLowerDatum` (re-deriving `spinless_lower_uncond`) and `gwLowerDatum prob` → **`generalWeight_five_term_lower`** (`T_gap ≥ T_* + c_0^*(w,Q) c'^{-1/3} - C c'^{-1}`). | **S** (~300L) | **Math** | WP-L2, WP-L3 |

### Phase C: FIVE-W-U (Sharp General-Weight Upper Bound) & Paper Headlines

| WP | Scope & Concrete Deliverables | Size | Agent | Depends On |
|---|---|---:|---|---|
| **WP-U0** | **`UpperDatum` definition & Virasoro instance.** Define `UpperDatum` (`FiveTerm/UpperDatum.lean`) extending `OuterStripDatum` with explicit contract records (`E0Contract`, `E3Contract`, `E4Contract`, `E5Contract`, `E9Contract`, `E10Contract`, `A5CardyContract`), and build `virasoroUpperDatum` from existing Virasoro proofs. | **M** (~700L) | **Math** | WP-1 |
| **WP-U1** | **New `(w, Q)` estimates for `E0`, `E10`, `E5`, `E9`, `A3`.** (a) `E0` `psiDelta` gluing for `gwOuterStripDatum` (~400L), (b) `E10` `tipThermalW` proving `G_geo^{(w,Q)} = G_geo^{Vir}` (~300L), (c) `E5` order-`p` lowered-edge decay (~350L), (d) `E9` + `A3` fixed-gap lobe with TeX Step 3 `x_0 = c^{-1}` split for `p ≥ 1` (~900L). | **M–L** (~2,000L) | **Math** | WP-U0 |
| **WP-U2** | **New `(w, Q)` estimates for `E3` (Region II SDV).** Parametrise `UpperE3*` with `edge_hankel_representation_P` + `hankelOrd_expansion` (from `Upper/Hankel/`), `(b/x)^p` cancelling `(1+|Re b|)^{-p}` in `E_sm^{(w,Q)}`, `V_rep` with `(2x)^p Q(e^{-4πx})`, and `FcW`. | **L** (~2,500L new + 3.4kL mech) | **Math** | WP-U0 |
| **WP-U3** | **New `(w, Q)` estimates for `E4` (Region I Hankel, `B_0`, `C_pre`, `C_sub^up`).** Order-`p` `H_{Hank,p}` Hermitian factor `1 - i(4p^2-1)/(8 k_x (V-i/2)) + O_p(c^{-2})` (using WP-0), `B_0^{(w,Q)}` with `F(v)^p` cancellation and `Q`-ratio `Q(e^{-4πξ_*})/Q(e^{-4πF(V)})`, `CsubUp^{(w,Q)}(x) = (ξ_*/x)^p CsubUp^{(1,Q)}(x)` with `ν_0(Q)`, `psiUp` via `GwHalfCubic`. | **L** (~5,500L new) | **Math** | WP-0, WP-U0 |
| **WP-U4** | **New `(w, Q)` estimates for `A5` (Vacuum expansion).** Generalise `UpperA5WindowCardy.lean` from `virasoroProblem` to `prob` (`cardyComplexExpansion prob` already exists!), relative-error freezing via C11₀(d) (item 4 of §4.1; no `a_2`), `FcW`, and `c_0^*(w, Q)` extraction. | **M** (~1,800L new) | **Math** | WP-U0, WP-U1 |
| **WP-U5** *(Parallelizable mechanical batches!)* | **Mechanical `(M)` parametrisation of FIVE-U over `D : UpperDatum` / `OuterStripDatum`.** Batched strictly by dependency DAG so 4–6 cheap mechanical agents work simultaneously with zero file conflicts: **Batch 1 (parallel):** `U5a` (`E1`, 9.4kL over `OuterStripDatum`), `U5b` (`E2`, 2.4kL over `OuterStripDatum`), `U5c` (`E4` CFU/Cauchy/B_even/B_odd plumbing, ~18kL). **Batch 2 (parallel, after Batch 1):** `U5d` (`E6`, 17.6kL), `U5e` (`E7`, 32.1kL, split into 3 disjoint sub-batches: `E7` core/chart/lobe, `E7` Langer/pair/EulerMac, `E7` assembly), `U5f` (`E8`, 18.3kL, split into 2 sub-batches). **Batch 3 (parallel, after Batch 2):** `U5g` (`A1`+`A2`+`A4`, 15.6kL), `U5h` (`A5` mechanical window/FP files, ~13kL). | **8–10× L** (~105kL refactor) | **Mech** (parallel by batch) | WP-U0 (and WP-U1..U4 only for final instantiation, NOT to start U5!) |
| **WP-U6** | **FIVE-W-U & Paper II headline assembly (`ctu:main`, `ctu:O1`, `ctu:table`).** Wire `five_term_upper_of_datum (D : UpperDatum)` in `UpperFinalAssembly`/`UpperFinalUncond`, re-derive `five_term_upper_vir_uncond`, instantiate `gwUpperDatum prob` → **`generalWeight_five_term_upper`**. Combine with WP-L4 for **`ctu:main`** (`thm:fixed-weight-expansion`, both `c'` and physical `c`), **`ctu:O1`**, and **`ctu:table`** (standalone `μ = 1/2, 1, 2, 3` closed forms, ~400L). | **M** (~900L) | **Math** | WP-L4, WP-U1..U5 |

### 4.1 First Concrete Steps (revised after an independent review, Codex gpt-6.2-sol, 2026-12-03)

The original WP-0 (two-term order-`p` Hankel + `OuterStripDatum` skeleton) is replaced; the review found the datum records as drafted mistyped and cyclic, and the two-term Hankel off the upper critical path. Order now:
1. **Sign-free lower core. DONE (core; rewiring open):** `TwoEdgeBootstrap/BandFeedback` (`teb_nearThreshold_node_estimate` = TE.2(6) node estimate, `BootstrapBandCore` (no `hx_pos`, `D_1 = 0` admissible), `teb_band_feedback`, `teb_bootstrap_nearThreshold`), `GeneralWeight/NearThresholdDerivBound` (`nearThreshold_psiTilde_c1_compact`, `nearThreshold_deriv_uniform_bound`, `nearThreshold_deriv_bound_of_deltaChart`), `FixedWeightBand/NearThresholdBootstrap` (`fixedWeight_nearThreshold_band_moments`, `_of_upper`: band moments `<= K_B c'^{-1/3}` for every weakly feasible `T <= T_* + M`, either sign), `GeneralWeight/SignFreeLowerCheck` (`w = 2, Q = 1`: `c_0^* = alpha_tip (1 - 2/pi) > 0`, nonvacuity). **1b, the rewiring, DONE** (`LowerPass2Window`, `LowerPass2Top`, `LowerPass2Main`, `LowerMain` generalised in place over `(prob, Q)` and the chart data; `fixedWeight_cov_window_log`, `fixedWeight_lowerPass2_of_chart`, `fixedWeight_lowerPhase_of_inputs` (no `c0Star_neg`, `hc0`, `hT_a1`, `ha1_uT`, `LowerPrelim`); every Virasoro declaration re-derived with its old name and statement). **1c, `hboas`/`hchart`/`hpass` DONE** (`LowerBoas*` generalised in place over `BoasChartData`/`BoasPhaseData`/`BoasGrowthData`; `LowerBoasGeneralWeight.fixedWeight_lowerBoas`, `fixedWeight_lowerPhase_of_comb` at the joint scale `gwJointC1`; checked at `w = 2, Q = 1`). **1c-A DONE** (`fixedWeight_lowerPhase_of_dual_pairing`: only the `R`-independent dual pairing bound remains). **1c-B DONE** (`fixedWeight_dual_id_eps`, `LowerDualAsymp`). **1c-C DONE: the lower half of `ctu:five` is proved at general weight (`generalWeight_ctu_five_lower`).** Former plan for 1c-C: outer bound for `gwKedge1Eps`, signed CFU window pairing through `(1-2iv)^{-1}`, lobe and `E'` estimates, two-circle assembly to `hdual`, from the split the 1c report proposed: 1c-A taper truncation and slit-phase window (`LowerCombinedTrunc`, `LowerCombinedWindow`, `LowerCombinedWindowExtra`; inputs `fixedWeight_moments_any_radius`, `gwUhat_phase_match`); 1c-B the dual identity and `V_1` regularity (`LowerDualId*`, `LowerCombinedDualR2{Aux,Base,Dm}`; inputs `GeneralWeight/KedgeOuter`, `LeadingCardyHankel`); 1c-C the dual pairing and assembly (`LowerCombinedDualR2{Lobe,Mass,Eprime,Win}`, `LowerCombinedDualR2`, `LowerCombinedAssembly`), then `fixedWeight_lowerPhase_of_comb` gives the general-weight lower half. The original 1b plan was: `LowerPass2Window.virasoro_cov_window_log` → `fixedWeight_cov_window_log` (lift `uniform_band_boundForW_thr` to `Re ζ > 0` via `teb_band_reduction_pos`, with the log-angle `lemma_Z_W_band`); `LowerPass2Top` parametrised over `Q : LemmaQData prob` (scales `Q.bvChoice/2`, `sqrt 2 Q.bvChoice`), `virasoro_top_moments` drops `hT_a1`, `corL_virasoro`, `teb_bootstrap_hb` and calls `fixedWeight_nearThreshold_band_moments_of_upper`; `virasoro_top_secondMoment_le` drops `ha1_uT` (only use: `-u <= virasoroAThr`, already implied by `hT_hi` and `Q.UT_between`); `virasoro_pass2_top_data` drops `hT_a1`; `LowerPass2Main.virasoro_a1_lt_uT_of_violator` → sign-free `uT_nearThreshold_of_violator` (`K_1 = |c0|/cStar + 1`), `lowerPass2_of_chart` drops `hc0`; `LowerMain.lowerPhase_of_inputs` parametrised over the chart data, `lowerUstar_eventually`, `ge_bracket_eventually` made sign-free. Original description: Split `teb:bootstrap` so the band-moment feedback (`teb_bootstrap_hb_part1`, `teb_part2_of_part1`) needs no `hx_pos`, and supply the near-threshold input TE.2(6) (`two_edge_bootstrap.tex` proof near line 296: node estimate `-r_∞ - C_1(ℓ + K_1 n^{-1/3})`, absorbed by the shift `ℓ`). `bootstrapHB_of_YVForWThr` currently obtains the shifted-node lower bound and the terminal bound together (`pnodes_lb_and_thetaW_thr` after `uT_range_of_violatorW_thr`), and `LowerPass2Top`, `LowerPass2Main` (re-derives `T < Δ(a₁)`) and `lowerPhase_of_inputs` (`c0Star_neg`, Virasoro chart, unshifted violator in `LowerPrelim`) also assume the sign: WP-L1/WP-L4 change these, not only a wrapper. The uniform derivative bound on `[a_1-1, a_1+1]` is extracted from the compact `C^1` convergence inside `nearThreshold_psiTilde_c1` (the stated theorem gives only sequential convergence and a local slope). Exercise the interface at `w = 2, Q = 1` (where `c_0^* > 0`). Reuse `generalWeight_nodes_lower`.
2. **Upper slice strip → E0 → E1** (strip slice DONE: `OuterStripDatum`, `OuterStripGW.gwOuterStripDatum`; E0, E1 (`gw_e1`), E2 (`gw_e2`) and E10 (`gw_Ggeo_eq_virasoro_slit`) DONE over `OuterTipDatum`/`UpperDatum`; E9 (`gw_e9_uncond`), A3 (from E5) and the general-weight strip envelope (`OuterS3GW`, envelope fields of `UpperDatum`) DONE, E3 (`gw_e3`) DONE, E6 (`gw_e6`), E5 (`gw_e5`) and A3 (`gw_membership`) DONE; E4 (`gw_e4`), A1 (`gw_a1`), A2 (`gw_a2`), `ECsubRegOf` (`gw_ecsubreg`), E8 and E8vi (`gw_e8`, `gw_e8vi`; new `UpperDatum` field `hWslit_eq`, the `ctu:moduli` slit weight) DONE (handoff 2026-12-04: next U9 = E7 (`UpperE7*`, consuming E0-E2, E4, E6, E8; `Esm6` via `thetaPot_eq_integral`), U10 = A4 (`c13_regionIOf`), A5 (item 4 below) and `UpperFinal*` instantiated at `gwUpperDatum prob`, leaving only the weight-free `E4cAll`. Agents generalising in place must check every changed def body against its users and run one umbrella build at the end). E7 (fourth review): integrate the signed continuum first-cell density directly (`thetaPot_eq_integral`), invert only quantiles `≥ 1`; `Esm6` is real C¹. A5: relative `O_{C¹}(1/c')` Cardy error with C11₀(d) and the existing window lemmas (item 4), shifted physical Jacobian included; keep explicit `a_2` only in the proved lower dual identity and the final assembly (fifteen `UpperE3*` files over that `UpperDatum`), then E4, E6-E8, A1-A5. Done earlier as U3a: the 20 mechanical E1 files (`UpperE1{Sigma,Tau}` first: define `tauHatOf`, `sigmaHatOf`, `tauHatInvOf`, `chiTildeOf`, `chi1Of`, `xsplitOf` over `D : OuterTipDatum`; then `Taper*`, `TauJet`, `TauD`, `VChain`, `XChain`, `XSize`, `SJet`, `SSize`, `Rho1`, `SRange`, `Tilde`, `Xsplit`, `Summable`, `Sum`, `Height`, `MidPoint`), then U3b `UpperDatum` with `UpperE1Mid*`, E2-E5), independent of the sharp lower completion; test a fractional shift `μ < 1/4` and `w = 2, Q = 1` before extending to E2/E7. Use two decay rates (`x` and `τ`), not one `decayRate`: Virasoro `thetaOutT_data3` gives `e^{-πτ/2}` with `τ(x) = 2x + O(1)`; any positive rate with slack suffices, derived once in the physical coordinate. The phase is the continuous slit branch `arg Gout (I*y)` normalised at `0`.
3. **Each later package discharges one existing contract** (keep Virasoro wrappers at each completed interface): E4 split into local amplitude/secant and CFU estimates; A5 into window, tail and vacuum assembly; E5/A3 via the existing order-`p` membership machinery (`UpperA3.a3_membership` takes E5 alone); pure Airy contracts such as `E4cAll` stay weight-free. Lower side: restrict `gwBoasH_growth` (`n^{1/2}` cutoff) to the sharp `n^{6/7}` domain; budget weighted freezing and its contour comparison separately. Re-estimate sizes after the first weight-dependent slice compiles; disjoint file lists still share declarations (`UpperE2Final` imports `UpperE1Final`).
4. **Bessel expansions off the critical path.** Region I needs only the holomorphic relative `O(1/n)` Hankel error and derivatives (`hankelEpsOrd` + Cauchy on the CFU disc); the paper's `1/z` coefficient of `H_p^{(1)}` is `+i(4p^2-1)/8` (minus after conjugation). For the lower edge and the real Cardy expansion, one complex two-term `I_p` lemma (`besselI0C_two_term_sharp`, `hasDerivAt_besselIC_zero` + Cauchy, `besselIC_recurrence`, `besselIC_leading_sharp`; `kernelKC_eq_besselIC_edge` for the rotation). In A5, reuse `cts:tip-shared`(d) (C11₀(d)) and the existing Virasoro window implementation (`UpperA5WindowCardy.window_cardy_relative_eq`, `window_cardy_c1`; `UpperA5WindowMultiplier.window_multiplier_bounds`, `window_variation_of_deriv`; `UpperA5WindowCombSide.window_comb_side_core`, `first_moment_num`, `window_comb_side_of`), generalised in place over the datum: the relative Cardy error `r = Re(cardyErrC prob n x)/A(x)` has `|r|+|r'| ≤ C/n` on the tip window (`cardyComplexExpansion`, `nullPoly_exp_bounds`, `A` bounded below); freeze `r` at `ξ_*` against the E8/C13 signed comb mass `O(n^{-1/3})` (not C14's absolute mass), the first physical moment being `O(n^{-1/3})`; both terms are `O(n^{-4/3})`. No `a_2` and no second Cardy coefficient. Far band: reuse the true-density signed Hankel tail in `UpperE3.E3Of D` (from `gw_e3`); far comb: the uniform real `O(1/n)` relative error (`cardyV_asymptotic_real`), generalising `UpperA5BandPoint` with `UpperE3Clause3.nullAmpScaled`/`_bounds`; E9 for the fixed-gap lobe. Keep the Hankel-window weight jets (`UpperA5HatPw.pw_jets`, `UpperA5FPPwF.F_bounds`). `ctu:Csub-wQ` cancels only `(ξ_*/x)^p` in `CsubUp/combAmpOf` at fixed `Q` (fix `(w,Q)` before shrinking the cutoff); `gw_Ggeo_eq_virasoro_slit` identifies only the leading geometric factor. E7: `Esm6` via `thetaPot_eq_integral`.
5. **Local reuse:** E9 short lobe by the radial Fourier `L^1` bound with weight `t^{w-1}` (`CombDecay`); E10 cancellation on the real slit with `goutWA_modulus`, then `tipGeo`; E7 by extracting chart/geometry/subtraction hypotheses of `tauChartCont_reg`; `chiSh_spec_half` already works with a signed tip density.
6. **Type facts for the records:** `FixedWeightProblem` already stores `w : ℕ`, `hw`; `OuterDatum` takes `W K g1 G` with the modulus/coupling identities (constructor `goutWA_outerDatum_g1OutWA`); `EeExt` takes `δ b`, `CsubUp` takes `x`. A low-level record whose Virasoro instance imports final estimates would be an import cycle; build instances bottom-up.
7. Misattributed inputs to avoid: `generalWeight_strip_bounds` is `ctu:strip`(1) for the test's Hankel continuation (outer-envelope and `Q`-log strip estimates are in the transfer proof, paper line ~464); `cardyComplexExpansion` bounds the remainder after the leading term by `O_{C^k}(1/n)` and does not identify `a_2/n`; `UpperE7BodyEsm.Esm6` is a real `C^1` log-potential remainder (the complex strip envelope is in `OuterS3Ext`). `ctu:table` at `μ = 2, 3` needs the change of variables and rational integration budgeted separately.

### 4.2 Parallel Batching Discipline (Preventing Conflicts)

- **Freeze the contract files first:** `OuterStripDatum.lean`, `LowerDatum.lean`, and `UpperDatum.lean` are authored by a Math agent and merged before launching any Mech batch. Mech agents NEVER edit datum definitions.
- **One package per Mech agent, disjoint file lists:** Because `FiveTerm/` is already finely sharded (~150–300 lines/file with clean prefixes `UpperE1*`, `UpperE2*`, `UpperE6*`, `UpperE7*`, `UpperE8*`, `UpperA4*`, `UpperA5*`), assigning each Mech agent a disjoint prefix (or disjoint subset of `E7` files by topological layer) guarantees zero merge conflicts.
- **Keep Virasoro wrappers in every PR:** Each Mech agent re-derives the old Virasoro lemmas at the bottom of each touched file (`abbrev foo := fooOf virasoroUpperDatum`), so downstream unrefactored layers keep compiling unchanged on every PR!

---

## 5. Risks and Paper Findings

1. **[Verified Lean-vs-TeX gap — CRITICAL (S)] `OuterS4a` decay rate `e^{-π x}` fails for `μ_min < 1/4`, and `(1+x)` factor appears at `μ = 1/2` (`ctu:strip`, `ctu:piece4`):**
   - *TeX:* `constant_term_universality.tex` (`ctu:strip` (2)–(3) and `ctu:piece4`) correctly notes the decay rate is `min(π, 4π μ_min)` (with a `(1+x)` prefactor when `μ_ℓ = 1/2` collides with `π`).
   - *Lean risk:* Existing `OuterStripStatements.outerS4a` and `UpperE1Dphi3` hardcode `Real.exp (-(π * x))`. For any `(w, Q)` with `μ_min < 1/4` (e.g. fractional shift weights allowed by `(H_w)` with `μ_ℓ > 0`), `4π μ_min < π`, so `e^{-π x}` is **false**.
   - *Fix (verified clean):* Our grep of all 10 `Upper*` files citing `outerS4a` + `OuterS4b.lean` proved that every consumer only needs `e^{-α x}` for SOME `α > 0`. Setting `decayRate = min(π, 4π μ_min) / 2` in `OuterStripDatum` solves both `μ_min < 1/4` and the `(1+x)` resonance at `μ = 1/2` in one stroke.

2. **[Resolved: TeX corrected 2026-12-03] `ctu:piece4-decay` now reads `C min(r,1)^{1/2-j}(1+x)e^{-min(π,4πμ_min)x}`** (the printed `min(r^{1/2-j}, …)` was false at the tip; `paper/CORRECTIONS.md`). Original note:
   - *Suspicion:* In `constant_term_universality.tex`, check whether `(ctu:piece4-decay)` states `r^{1/2 - j} e^{-α x}` (`r = x - ξ_*`) globally on `(ξ_*, ∞)` or with `r̃ = min(r, 1)`. For `j ≥ 1`, `r^{1/2 - j} → 0` as `r → ∞`, which is *stronger* than `min(r, 1)^{1/2 - j}` (and in fact false for `θ_out'(τ(x)) · τ'(x)` if `τ'(x) → 2` and `θ_out'(τ) ~ e^{-α τ}` without an extra `r^{-1/2}` decay — though `e^{-α x}` absorbs `r^{j-1/2}` if `α` is shrunk slightly!). Lean's `OuterStripStatements.outerS4a` already uses the safer `min(x - ξ_*, 1)^{1/2 - j}` (from PR 321/322 / `FIVEL_DESIGN`), which is what `OuterStripDatum` should keep.

3. **[Verified Lean-vs-TeX gap — CRITICAL (S)] `c_0^*(w, Q) ≥ 0` (non-violators `u_T ≤ a_1`) in `LowerPass2Top` / `FixedWeightBand/BootstrapWHB`:**
   - *Finding:* For Virasoro `c_0^* = -1/2 < 0`, so every near-extremal `T` is a violator (`T < Δ(a_1)`, `x_tilde = u_T - a_1 > 0`). For general `(w, Q)`, `c_0^*(w, Q)` can be `≥ 0` (e.g. large `w` or positive `e_ℓ`), so `T` near `T_* + c_0^* c'^{-1/3}` has `u_T ≤ a_1`. Lean's `BootstrapCore` (`TwoEdgeBootstrap/Bootstrap.lean:313`) currently requires `hx_pos : 0 < x_tilde` even though `teb_bootstrap_hb_part1` and `teb_part2_of_part1` never use `x_tilde` or `P_theta_bound`!
   - *Fix:* WP-L1 factors out `teb_bootstrap_hb_band_only` (= TeX `teb:bootstrap` (6)) and supplies the uniform `C^1` node-slope bound on `[a_1 - δ_*, a_1 + δ_*]` from `GeneralWeight/NearThresholdC1.lean`.

4. **[Verified Lean-vs-TeX gap — CRITICAL (S)] `x = 0` non-integrability in `UpperE9Hat.lean` for `p = w - 1 ≥ 1`:**
   - *Finding:* `UpperE9Hat.lean` (L109) integrates the expanded Hankel bound `x^{-1/2}` down to `x = 0` on the lowered edge. For `p ≥ 1`, the order-`p` Hankel factor `(b/x)^p` produces `x^{-p - 1/2}`, which diverges at `x = 0`.
   - *Correction (review):* `UpperE9Hat.lean:109` is pointwise; `UpperE9Final.e9_integral` integrates with `dt = (2nx/3) dx`, so the `x^{-p-1/2}` majorant is integrable for `p = 1` and fails for `p ≥ 2`; the order-`p` large-argument bound also has a lower cutoff on `|k_x b|` for every `p`.
   - *Fix:* split the fixed-gap lobe `[0, x_-]` at `1/n` (paper Step 3); the `x = ξ_*/2` cutoff belongs to `ctu:strip`.

5. **[Suspicion — check during WP-U5e] `UpperE7BodyEsm.lean` exponent of `(1 + |Re b|)` in `E_sm`:**
   - *Suspicion:* At general weight `w = p + 1`, `|E_sm^{(w,Q)}(b)| ≍ (1 + |Re b|)^{-p - 1/2} e^{-2π |Re b|}` (extra `(1 + |Re b|)^{-p}` from `H_3(ζ_D(b))^{-p/2}`). On the `G_geo` side (`E10`), `tipThermalW` cancels `W_slit^{(w,Q)}` so `G_geo` is weight-independent; on the `E_3` side, `(b/x)^p` cancels `(1 + |Re b|)^{-p}`. Verify during WP-U0/U5e whether `UpperE7BodyEsm.lean` only needs an upper bound `|E_sm| ≤ C (1 + |Re b|)^{-1/2} e^{-2π |Re b|}` (which STILL HOLDS for all `p ≥ 0` since `(1 + |Re b|)^{-p} ≤ 1`!) or also uses a matching *lower* bound on `|E_sm|` without the `(b/x)^p` partner.

6. **[Suspicion — check during WP-U3] `ν_0(Q)` shrinking for `q_sub` regularity (`UpperE4` / `UpperCsub*`):**
   - *Suspicion:* `CsubUp^{(w,Q)}(x) = (ξ_*/x)^p CsubUp^{(1,Q)}(x)` introduces a `Q`-dependent constant in the `q_sub` derivative bounds (`UpperE8C5Height.qsub_reg`), requiring the cutoff parameter `ν_0` in `CutoffParams` to be chosen small enough depending on `(w, Q)` (TeX Upper table row C11 (4): `ν_0(Q)`). Verify that `UpperFinalAssembly` quantifies `∃ ν_s > 0` *after* fixing `D : UpperDatum` (spot-checking `UpperE8C5Height.midH_wOn` shows it ALREADY quantifies `∃ νs > 0, ∀ P, P.ν0 ≤ νs → ...`, so this should slot in cleanly!).

7. **[Suspicion — check during WP-0 / WP-U3] Two-term order-`p` Hankel error uniformity on the Stokes-adjacent sector:**
   - *Suspicion:* `Upper/Hankel/HankelOrderPAsym.lean` proves the one-term error `‖ε_p(z)‖ ≤ C_p / ‖z‖` on the sector needed by `E3`. For `E4` (`H_{Hank,p} = 1 - i(4p^2 - 1)/(8 k_x (V - i/2)) + O_p(c^{-2})`), we need the two-term error `O_p(‖z‖^{-2})` *together with its derivative* (for `C_pre` / `q_sub` regularity on the `s`-disc near `0`). Notice that on a compact disc `|s| ≤ r_0` away from `V = i/2`, Cauchy estimates on the holomorphic two-term remainder automatically give all `s`-derivatives from the `O_p(‖z‖^{-2})` sup-norm bound on a slightly larger disc — no separate derivative contour calculation is needed!

8. **[Edge case to check in WP-1] `Q ≡ 1` (`m = 0` factors in `FixedWeightProblem`):**
   - When `Q` has no exponential factors (`μ`-list empty, e.g. pure spin-`w` with `Q ≡ 1`), `min(π, 4π μ_min)` defaults to `π`. Make sure `decayRate` in `gwOuterStripDatum` uses `Finset.fold min π ...` (so the empty-product case returns `π / 2 > 0` cleanly without an `sInf ∅` trap).

9. **[Scope check] `ctu:table` (`μ = 1/2, 1, 2, 3`) closed forms:**
   - Independent of both FIVE-W-L and FIVE-W-U! Can be formalised in parallel as a small standalone file (`~400L`, purely real/complex integral evaluation of `W_4(μ)` and `c_0^*` values) once `Mixtures/PmixJets.c0StarOf` is checked against the TeX table conventions (normalization of `c_0^*` in `c'` vs `c`).
