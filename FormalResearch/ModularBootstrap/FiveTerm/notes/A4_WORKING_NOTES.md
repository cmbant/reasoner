> Historical working notes (run logs of the FIVE-U/FIVE-W lanes). Declarations named here as Virasoro statements may have been retired since; `../FIVEW_DESIGN.md` records what is current.

# A4 notes: `c13_regionI` (CFT Paper II, Lemma C13 (3)) from E1, E4, E4b, E7, E8
Worktree /home/user/scratch/wt/reasoner-fiveu-e4ibp, branch `lean-fiveu-a4`.  Written before any proof attempt of the core.

## 0. Verdict
`c13_regionI` for the concrete comb is **not derivable from E1 ∧ E4 ∧ E4b ∧ E7 ∧ E8 as stated**.  The TeX proof of (3)
uses a *pointwise, cell-by-cell lower bound of the Airy window product* `W_D^tip(-v;d)` (proof of C13 (2), last
paragraph of the cell computation: `W(-v) = A_base(v)[sin²(πξ) + ½(cosh 2πη_n - 1)] e^{E_off(v)}`, `|E_off| ≤ …`),
and the cell-`≤ n_0` and first-cell lower bounds.  E7 turns `h_0 e^{cL}` into `Wtip(-κσ̂(x);d).re` times explicit positive
factors, so everything reduces to `Wtip` on the real line; E8 only exports (i) the upper bound `|W| ≤ C(1+|u|)^{-3/2} e(u)`,
(ii) the integral, (iii) the **node values** `Π_n(0) = W(a_n;0)/Ai'(a_n)²` (and at `d = 0`), (iv) quadrature, (v) tail.
A node value (and an upper bound) cannot give a lower bound of `W` between nodes.  This is already
FIVEU_DESIGN §4.7 remaining-issue 1 ("A4 blocker, TOO-WEAK"); the later E8 amendments (iii) did not add it
(E8vi is the first-node statement `W(a_1;d)/Ai'(a_1)² + d`, which is a *node* statement too, and not what A4 needs).
`UpperAssemblyGoalA5`/`UpperAssemblyGoal` both list the same E-hypotheses, so the gap is in the goal as well.

Evidence: (1) `UpperEstimates.lean` E8 is `(i)` upper bound, `(ii)` integral/sums, `(iii)` node values for `n_0<n≤2N`,
`(iv)` quadrature, `(v)` tail: no clause quantifies over a real `v` in a cell.  (2) E7's identity is for `Wtip` itself.
(3) `airyWindowProd` (`Upper/Window/Product.lean`) is a concrete infinite product; `AiryProdPositive` only gives its sign.
(4) `Pi0` is only evaluated at `airyZero n`.  What is derivable from E8 + E1 at the nodes is the dip *floor value*
`W(a_n)`, but g must be ≥ 0 at every `v` of the cell, in particular at the point where `Ai(-v)²` (negative side, E4b one-sided
line `ΔI - M ≤ ½ c_A Ai² + …`) and `sin²(πξ)` (positive side) are both large.

What I implemented (compiles, guarded, committed 18e1b33c): `UpperA4Reduce.x_window`, the passage `t → x` of the TeX
("hence for all t ∈ [t(χ'_1)+C'_1 c^{-1}log c, …]"): for `c x_1²/3 + C_1 c^{-1}log c ≤ t ≤ c x_s²/3`,
`x = xOf c t ∈ [x_1 + (3C_1/(2|x_s|)) c^{-2} log c, |x_s|]`.

## (a) The TeX proof of (3) as Lean steps (sizes are for a full proof, not counting new inputs)

Notation: `l = c^{-1}log c`, `v = κσ̂(x)`, `x ∈ [χ'_1 + C c^{-2}log c, x_split]`; `G(x) := e^{cL}(u - ĥ)(x)`; need `G ≥ 0`
(then `g(t) = (u-ĥ)/2 ≥ 0` as in `a1_regionII`: `upperTest = (uProf - hhatProf)/2`, 0.05k).
 A4.0  `t → x` reduction (done, `x_window`), plus `x_split` bounded above (from `xsplit_lt_of_E1`/E1) and `χ'_1 > ξ_* > 0` (E1).  0.1k
 A4.1  Decomposition `G = e^{cL}u + e^{cL}(-ĥ)`; E7 for `u`, E4 for `-ĥ` (needs `v ≥ 1`: for `x ≥ χ'_1` one has `v ≥ |a_1|+d ≥ 1` since
       `σ̂(χ'_1) = (|a_1|+d)/κ` by E1 and `σ̂` monotone on `[ξ_*, ∞)` (monotonicity not in E1: `tauHat` increasing needs `Ψ'` bound, E0)).  0.3k
 A4.2  Negative side bound:  `-ĥ e^{cL} ≥ C_pre c^{1/3}[½ c_A Ai(-v)² - M(v,τ_reg) - E4b_err] - |C_subUp| c^{-1/3}|J32| - |E_odd| - |Ẽ|`
       from E4 (Ihalf = c_A Ai² - ΔI), E4b line 3 (one-sided `ΔI - M`), E4b line 4 (`J32 ≈ √(2^{2/3}v)e^{-2^{2/3}τv}`),
       with `E_odd = 4π√(2π/3x) B_1 Ai Ai'`, `|B_1| ≤ C c^{-2/3}`, completing the square `|B_1 Ai Ai'| ≤ ε Ai² + B_1² Ai'²/(4ε)` (`Ai'(-v)² ≈ √v/π`: needs Airy
       envelope `|Ai'|² ≤ C√v`, available in `AiryEnvelope`).  0.8-1.2k
 A4.3  Cells `2 ≤ n ≤ n_0`, `v` bounded: negative part `≤ C'_neg c^{2/3}δ` (A4.2 with `τ_reg ≲ δ`, from E4 `ETauReg`/the proof of E4; **not** an
       exported clause: E4 gives `|Ẽ|` in terms of `τ_reg` but not `τ_reg ≤ Cδ`; `ETauReg` in `UpperEstimatesA5` is OPEN) versus the positive
       side floor `W ≥ (c_dip/n_0)·…·C_I² c^{2/3}δ` (needs the **pointwise cell floor of `W` at `ε_n² ≍ C_I² c^{-1/3}δ`**: NEW INPUT, §(c) E8cell-low).
       Choose `C_I² ≥ 2 n_0 C'_neg/c_dip`.  0.5k given the input
 A4.4  First cell: `h_0e^{cL} ≥ c_0 c (u_1 - û)` (NEW INPUT, E8cell-first: slope of `W` at the simple zero `u_1 = a_1 - d`, with `Fexact`, `exp(..)`,
       prefactors bounded below by E7/E1) versus the same negative bound; gives `x ≥ χ'_1 + C c^{-2}log c`, `C = C''_1 K_δ`, i.e. `C_1 = C_1(K_δ, absolute)`.  0.4k given input
 A4.5  Cells `n_0 < n ≤ N`: positive side `A[8ξ² + coshm1_n(1 - C_0(…))]Υ_n^{-1}` (NEW INPUT, E8cell-mid; E8 (iii) gives only `ξ = 0`),
       negative side from A4.2 with `Cpre c^{1/3}M = A·(Rdel(1-e^{..}) - qSub)·Υ`-matching (E4 band-ratio line + `coshm1` definition, `Upsilon ·
       exp(..)·|a_n|/(|a_n|-|a_1|) ≡ 1`), the `O(|ξ|/n)` cell variation of `R(1-e^{-2^{2/3}τ v}) - q_sub` completed against `4ξ²`, all additive
       errors against the `C_I` buffer terms of `coshm1`.  This is the bulk: 1.5-2.5k.
 A4.6  Shell/quantifiers: §(b).  0.3k
Total ≈ 3-4.5k lines **plus** the new input E8cell (the pointwise analogue of the E8 clause-(iii) proof, ≥ 3-5k, it needs the pair-sum
`tip-shared (b1)` on a continuum `v`, not only at `ξ = 0`, and Airy-phase `p(v) - n` with `Ai(-v)² ≍ sin²`), and `ETauReg` (open, A5 also needs it).

## (b) Quantifiers and constants

Absolute (in the `UniformEst` shells: depend on `(r_*, ν_0, K_δ)` only): `C` of E1, E4, E7, E8 (and `C_pre, B_1` with `|B_1| ≤ C c^{-2/3}`).
Buffer-dependent: `C'` of E8 (second constant of `UniformEstBuf`, after `P`, before `D, c`).
Order forced by the TeX, and what the shells allow:
  1. `ν_0, K_δ` (cutoffs) in the common range; absolute `C_*` = max of the shells' `C`; `C_0` (the cell constant), `C'_neg`, `c_dip`, `C''_1` absolute.
  2. `n_0 := n_0^*` large with `C_0 (n_0^{-2} + …) < 1/8`, `n_0^* ≥ max n0min` of the ranges.  Depends only on absolute constants (not on `C_buf, C_I`, `D`).
  3. `C_buf ≥ C_b` (A1: `C_b = 4(C_1+C_2)+1`; absolute).
  4. `C_I := max(2 C_buf + CIlin, √(2 n_0^* C'_neg/c_dip))`; `C_I` depends on `n_0^*` (cells `≤ n_0`) and `C_buf` (E1/E8 range `2C_buf + CIlin ≤ C_I`).
  5. `D`, then `c_0 ≥ c_0(C_buf, C_I, n_0, D)`; the buffer constant `C'(P)` of E8 and `C_buf, C_I`-dependent `O(c^{-1}log c)` terms are absorbed here.
Consequence for the **shape of the A4 conclusion**: it cannot be `∀ P in a ParamRange` (a `ParamRange` has only lower bounds `C_I ≥ 2C_buf + CIlin`, `n_0 ≥ n0min`;
the cells `≤ n_0` need `C_I ≥ g(n_0)` for the *chosen* `n_0`, and the mid cells need `n_0 ≥ n_0^*` with the `λ n^{2/3}/(n-n_0)` term at `n_0 + 1`
re-absorbed by `c ≥ c_0(n_0)`, so `n_0` could be taken as any value `≥ n_0^*`, but then `C_I ≥ g(n_0)` couples them).  Use the shape
`∃ n_0^*, ∀ P0 ok, ∃ Cb, ∀ P, P.toCutoffParams = P0 → P.n_0 = n_0^* → Cb ≤ P.Cbuf → CIfun(n_0^*,P.Cbuf) ≤ P.CI → ∀ D, ∃ cmin, … ` (cf. `a1_regionII`, which has
`Cb ≤ P.Cbuf`).  The final assembly then picks `P` with `Cbuf := max(Cb_A1, Cb_A4)`, `n_0 := n_0^*`, `CI := max(...)`; check there that `P.n_0 = n_0^*` is compatible with
the A1 range `R.n0min ≤ P.n0` (yes: `n_0^* ≥ n0min`).

Do the two E8 amendments still allow this?
 * `λ n^{2/3}/(n - n_0)` (absolute `C`): YES.  For `n ≥ 2n_0` it is `≤ 2λ n^{-1/3}` (same order as the existing `λ n^{-1/3}` term).  For `n_0 < n < 2n_0` it is `≤ λ (2n_0)^{2/3}`, which tends to
   `0` as `c → ∞` for fixed `n_0`, so it is absorbed by `c ≥ c_0(n_0)` (the paper's "fix `n_0` with `C_0(n_0^{-2} + λ n_0^{-1/3}) < 1/4`" must read
   "`C_0(n_0^{-2} + λ(2n_0)^{2/3}) < 1/4` for `c ≥ c_0(n_0)`"; this is a TeX wording point, not an obstruction).  It must be carried by the **pointwise** `E_off`, which the TeX
   states without it (`|E_off| ≤ C(λ n^{-1/3} + λ n^{2/3}/(n-n_0) + c^{-1}log c)` is already in the TeX proof of (2); fine).
 * `C' c^{-1}log c/(|n - N| + 1)` (`C' = C'(C_I, C_buf)`): YES, because it is a relative term `→ 0` at fixed `P` as `c → ∞` (`c_0` after `P`), and `P` is fixed before `c`.  It is absent from the TeX's
   pointwise `E_off` bound and must be added there (paper fix: same term as in `Pin-asymp`), and in `E8cell-mid`.  Note it is NOT harmless to take it inside the `C_I`-buffer comparison: the
   buffer of `coshm1` is `C_I·R(1-e^{..})(…)` times `Υ`, and the E_off relative error multiplies `coshm1`, so one needs `C'(P) c^{-1}log c ≤ 1/8` only (small, no comparison with `C_I`).
 * Where the amended constants would BREAK: if `C_0` (absolute) were allowed to depend on `n_0` or `C_I` (it does not, in E8 (iii)); if a clause were stated with `C'` inside `S` (fixed in `UniformEstBuf`).  Also E8 (iii) is stated only for `Pi0` at `d = 0`,
   while the pointwise floor must be at `d ≠ 0` (`|d| ≤ D c^{-4/3}log c`); the `d`-dependence enters through `u_1 = a_1 - d` only (factor `(u - u_1)/(u - a_1)`, relative `O(|d|/ v)`), harmless but must be in the statement.

## (c) What to add (for the lead; do not weaken the target)
New Props in a new file (like `UpperEstimatesA5`), with `UniformEstBuf` shell, `n_0 < n ≤ N`, `v` with `|p_Ai(v) - n| ≤ 1/2` (`p_Ai` the Airy phase, `Upper/Window` `phiWKB`/`airyZero`):
 * `E8cellMid`: `(Wtip P c d (-v)).re ≥ Abase(v)·(sin²(π ξ) + ½ coshm1 P c n)·(1 - (C(n^{-2} + λ n^{-1/3} + λ n^{2/3}/(n-n_0) + c^{-1}log c + |ξ|/n) + C'c^{-1}log c/(|n-N|+1)))`,
   `ξ = p_Ai(v) - n`, with `Abase` the explicit equispaced-comb amplitude (`Ai(-v)²`-comparable: `Abase(v) ≥ Ai(-v)²·(…)`); plus the matching upper form is NOT needed by A4.
 * `E8cellLow`: for `2 ≤ n ≤ n_0` and `v` within half a gap of `|a_n|`: `(Wtip …).re ≥ (c_dip/n_0)·(prefactor⁻¹)·coshm1-scale`, i.e. `≥ c_dip n_0^{-1} Ai'(a_n)^{-2}…`·`η_n²`.
 * `E8cellFirst`: `(Wtip …).re ≥ c_0 (v - (|a_1| + d))` for `v ∈ [|a_1|+d, |a_1|+d + r]`.
 * `E4`-side: `τ_reg(a(x)) ≤ C δ` (the `ETauReg` Prop of `UpperEstimatesA5`, currently open) and `Ai'(-v)² ≤ C√v` (envelope; available).
Until these exist, a conditional `a4_regionI` would have to take them as hypotheses; I did **not** write that, because with the cell floors as hypotheses the remaining A4.2-A4.5 inequality is a specific
`coshm1`-vs-`M` matching whose form should be reviewed against the final E8cell statement first (writing it now risks a mismatched hypothesis).

## Next step
Lead decides the form of `E8cellMid/Low/First` (suggest: one package `E8cell`, proved by re-running the clause-(iii) proof (`UpperE8Cl5*`) with `v` continuous: the `ξ`-dependence enters only through `sin²(πξ)`
and the finite factor `Π_{k≠n}` evaluated at `v` instead of `a_n`, controlled by the same pair-sum `UpperPairDrift/Gamma` estimates).  Then A4.1-A4.5 (≈ 3-4k lines).

# FIVE-U A4 run 2 (E8cell contract + A4 pieces): `UpperEstimatesA4.lean`, `UpperA4Window.lean`, `UpperA4Shell.lean`
Branch `lean-fiveu-a4`, commits 956d1da3 (E8cell), 3d74d97f (explicit amplitude), 9b4c3fc5 (A4.1 window), 71c2c85f (A4.6 shell).
Corrections to run 1: `ETauReg` is proved (`UpperTauReg.etauReg_of_E1`, `etauReg_of_E1 UpperE1.e1`), `σ̂` is strictly monotone on `[ξ_*, x_split]`
(`UpperE7.sigmaHat_strictMonoOn`); both are used (the second in `UpperA4Window.v_ge_first`).

## The statement (`UpperEstimatesA4.lean`, namespace `UpperDesign`)
`E8cell := UniformEstBuf fun rs C C' P c d => E8cellFirst ∧ E8cellLow ∧ E8cellMid`, with
`AiryCell n v := (|a_{n-1}|+|a_n|)/2 ≤ v ≤ (|a_n|+|a_{n+1}|)/2` (Voronoi cell of the zero; deviation from the TeX `|p_Ai(v)-n| ≤ 1/2`),
`AbaseWtip d v := v^{-1/2}/π · (v-|a_1|-d)/(v-|a_1|)²`, `cellRelErr C C' P c n v := C(n^{-2}+λ n^{-1/3}+c^{-1}log c+λ n^{2/3}/(n-n0)+|v-|a_n|| n^{-2/3}) + C' c^{-1}log c/(|n-N|+1)`,
* First: `∀ v, |a_1|+d ≤ v ≤ (|a_1|+|a_2|)/2 → C⁻¹ (v-|a_1|-d) ≤ Re Wtip(-v)`;
* Low:   `∀ 2 ≤ n ≤ n0, ∀ v ∈ cell n, C⁻¹/n0 · (C_I² c^{-1/3} δ) ≤ Re Wtip(-v)`;
* Mid:   `∀ n0 < n ≤ N, ∀ v ∈ cell n, (Ai(-v)² (v-|a_1|-d)/(v-|a_1|)² + ½ AbaseWtip d v · coshm1 P c n)(1 - cellRelErr) ≤ Re Wtip(-v)`.
(Deviations are all in the file's docstrings: cells; `sin²(πξ)` replaced by `Ai(-v)²` through `Ai(-v)² = M²(-v) sin²(πξ)`; `M²` replaced by
`1/(π√v)` in the `coshm1` term (relative `O(v^{-3}) ⊂ O(n^{-2})`); `|ξ|/n` := `|v-|a_n|| n^{-2/3}`; lower bounds only.)
Constant shape: `C` absolute (= `c_dip⁻¹ = c_0⁻¹ = C_0`), `C'` after `P` (E8's second constant).

## (a) Is it what the TeX proof gives?
* Mid: C13 (2) proof line 1101 gives `W(-v) = A_base(v)[sin²(πξ)+½(cosh 2πη_n -1)]e^{E_off}`, `|E_off| ≤ C(λn^{-1/3}+λn^{2/3}/(n-n0)+c^{-1}log c)`; `A_base sin² = Ai² pref` exactly
  (`airyWindowProd`, `f=1`: `W(-v)=Ai(-v)²(v-|a_1|-d)/(v-|a_1|)²·∏_{k≥2}((u-u_k)²+ε_k²)/(u-a_k)²`). Differences, all harmless and recorded in the docstring:
  (i) the TeX `E_off` omits the buffer-jump term `C' c^{-1}log c/(|n-N|+1)` (it is in `Pin-asymp`; (b1) has `ϑ_N/(|n-N|+1)`), added;
  (ii) the `n^{-2}` and `|ξ|/n` terms are in the TeX only in the (3) bracket error `C_0(n^{-2}+c^{-1/3}n^{-2/3}+λn^{-1/3}+c^{-1}log c+|ξ|/n)`: `n^{-2}` comes from `ε_{n,u}=v'(n)η_n(1+O(n^{-2}))`
  and `M²=(π√v)^{-1}(1+O(v^{-3}))`, `|ξ|/n` from the curvature of `p_Ai` (ς vs ξ): both belong in the pointwise statement; the `c^{-1/3}n^{-2/3}` term of the TeX (3) bracket is the `(σ/σ̂)^{3/2}` conversion, an A4 matter (bridge, below), not a `W` statement;
  (iii) the `E_off` multiplies the whole bracket (TeX, `e^{E_off}`), the statement keeps that (the relative error multiplies `Ai²` and the `coshm1` term, the weaker form is enough: the `Ai²` coefficient is `≥ 1/2`, see (c)).
* Low: TeX (3) bullet 1: `h_0e^{cL} ≥ (c_dip/n0)C_I²c^{2/3}δ` on `2≤n≤n0`. In `W`-units (`h_0 e^{cL} = Pref·W·…`, `Pref ≍ c`) this is `W ≥ c_dip n0^{-1} C_I² c^{-1/3}δ`; here `η_n² = C_I²c^{-1/3}δ` (case `k ≤ n0` of `coshm1`).
  It is elementary: all factors `1+ε_k²/(v-v_k)²` are `≥ 1` (`k ≤ N`: `u_k=a_k`; `k>N`: `Σ|δ_k|/|a_n-a_k| = O(c^{-1}log c)`), so `W ≥ ½ Ai² pref(1+ε_n²/(v-|a_n|)²) ≥ c n^{-1}η_n²` with `Ai(-v)²/(v-|a_n|)² ≥ c M² (n-cell) ` and `ε_{n,u} ≍ v'(n)η_n`.
* First: TeX (3) bullet 1: `h_0e^{cL} ≥ c_0 c(u_1-û)` on cell 1 (the slope at the simple zero). `W(-v)=Ai(-v)²(v-|a_1|-d)/(v-|a_1|)²∏ ≥ ½ c (v-|a_1|-d)` since `Ai(-v)²/(v-|a_1|)² ≥ c>0` on `[|a_1|-1,(|a_1|+|a_2|)/2]`.  Elementary.

## (b) Provable by re-running the E8 clause-(iii) route with `v` continuous? (lemmas that generalise, and what is new)
Route of clause (iii): `pi0_factor` (`UpperE8C5CellR`; uses `defect_sum_le`, `pi0_split`) → `comb_log_site`/`comb_cell_low` (`UpperE8C5Comb`, `UpperE8C5CellComb`, calling `pair_drift` of `UpperPairDrift`, which is **already stated for a point `x` of the cell** with the offset `ς`: (b1) of the TeX; the node case is `ς = 0`) → `cell_core`/`cell_ratio`/`rho_alg` (`UpperE8C5CellCore/Alg`, pure algebra) → `slot_low`, `abs_sub_le_gate`, `cell_low`, `cl5_core` (assembly; `UpperE8C5CellLow`, `UpperE8C5Cl5Core/Aux`) with data `inv_airyAi'_sq_close/lower` (`UpperE8C5VPrime`), `site_data3`, `E1` bounds, `comp_all`, `WOn` (`UpperE8C5Mid`) for the weights.
Generalise to a point `v` in the cell (new lemmas, not new mathematics):
  1. `wtip_pt_factor` (analogue of `pi0_factor`): `Re Wtip(-v)` for `v` not a zero = `Ai(-v)² pref · ∏_{k≥2}…` through the *generic* branch of `airyWindowProd` (the node branch is the removable-singularity one); `defect_sum_le` with `|v-a_k| ≥ gap|k-n|/2` instead of `|a_n-a_k|`. ~200 lines.
  2. `euler_shift`: `Σ_{m∈ℤ} log(1+W/(m+ς)²) = log((sin²πς+sinh²π√W)/sin²πς)` (the node case `ς=0` is `euler_sinh_bounds`; use `Complex.sin` product, `|sin π(ς+i√W)|² = sin²πς + sinh²π√W`). ~300 lines.
  3. `comb_log_pt` = `comb_log_site` with `x = s(v)` (apply `pair_drift` at `x`, `ς = (s_n - x)/s_n'`). ~150 lines.
  4. The Airy phase (**not in the library**): `p_Ai(v) = 1 + ∫_{|a_1|}^v dt/(π² M²(-t))`, `Ai(-v)² = M²(-v) sin²(π p_Ai(v))` (via `Z = Bi(-v)+iAi(-v) = M e^{iφ}`, `φ' = 1/(πM²)`, Wronskian), `p_Ai(|a_n|) = n`, and `ξ = p_Ai(v)-n` vs `ς`: `|ς + ξ| ≤ C|ξ|²/n`-type. Needed to turn `Ai²·(1 + sinh²/sin²)` into `Ai² + M² sinh²`. The statement avoids `p_Ai` (cells by zeros, `|ξ|/n` as `|v-|a_n|| n^{-2/3}`), the proof does not. ~400 lines. Also `M²(-v) = (π√v)^{-1}(1+O(v^{-3}))` (DLMF 9.8.20; for `Bi` analogue of `airy_energy_asymptotic`). ~200 lines.
  5. `cell_core_pt` (`cell_core` with `sin²πξ + sinh²π√W` in place of `sinh²(π√W)/…`), gate and slot lemmas reused verbatim. ~200 lines. The `C'` term enters exactly as in `cl5_core` (`B C_θ ε/(|n-N|+1)`), `n0`-jump as `slot_low`'s `(e+q)/m`.
Mid is therefore ≈ 1.5-2k lines on top of the node proof; First/Low ≈ 300-500 lines (they need only 1, the product `≥ ½` and a compact-interval bound for `Ai(-v)²/(v-|a_1|)²` from `airyAi` analytic zero factorisation).

## (c) Sufficient for A4?  The chain, and what A4 still needs besides `E8cell`
On the window `x ∈ [χ'_1 + C^x_1 c^{-2}log c, x_split]`, `v = κσ̂(x) ≥ |a_1|+d ≥ 1` (done: `UpperA4Window.v_ge_first`), `n = n(v)` with `v ∈ AiryCell n` (`n ≤ N` since `κσ̂(x_split) = κ·airySite N ≤ (|a_N|+|a_{N+1}|)/2`: `airySite`/`deltaWKB` closeness; `n ≥ 1`).
`g ≥ 0 ⇔ e^{cL}(u-ĥ) ≥ 0`; `e^{cL}u = Pref·Re W·Fexact·exp(tip+E_win)` (E7) and `-ĥ e^{cL} = Cpre c^{1/3}[c_A Ai² - ΔI] + Csub c^{-1/3}J32 + E_odd + Ẽ` (E4; `Ihalf = c_A Ai² - ΔI`, `c_A = 2^{2/3}π^{3/2}`), `ΔI ≤ M + ½ c_A Ai² + C(τ v^{-5/2}+τ²v^{-3/2})` (E4b line 3), `J32 ≈ √(2^{2/3}v)e^{-2^{2/3}τ v}` (E4b line 4).
  * cell 1 (`n=1`, `v ≤ (|a_1|+|a_2|)/2`): `E8cellFirst` + `Pref/c ≥ c_*` vs negative part `≤ C_neg(c^{1/3}τ_reg + c^{-1/3})`, `τ_reg ≤ Cδ` (`etauReg_of_E1`): `x ≥ χ'_1 + C c^{-2}log c`. Matches (TeX bullet 1, cell 1). 
  * `2≤n≤n0`: `E8cellLow` vs the same negative bound, `C_I ≥ g(n0) = √(2 n0 C'_neg/c_dip)`: `C_I^{low}` of the shell, `n0^*` before it. Matches.
  * `n0<n≤N`: `E8cellMid` + the bridge below vs the negative part, `½c_A Ai²` retained from E4b line 3 against the **`Ai²` coefficient of Mid** (`Pref·pref·(1-err) ≥ ½Pref·pref`; the `Ai²`-term of the negative side is `ν_0^{2/3}`-small relative to it, `c^{-2/3}n^{2/3} ≤ ν_0^{2/3}`, so the `(1-err)` factor (`err ≤ 1/2` for `n ≥ n0`, `c ≥ c_0`) is harmless), and the `coshm1` term against `Cpre c^{1/3}M(v,τ)` (`coshm1_n` is `Υ_n[R(1-e^{-2^{2/3}τ_n|a_n|}) - q_sub + C_I(…)]`), the `O(|ξ|/n)` variation of `R(1-e^{-2^{2/3}τ v}) - q_sub` across the cell being absorbed by the **`|v-|a_n|| n^{-2/3}` in `cellRelErr`** times `coshm1` and by `Ai²` (`Ai² ≥ M²·4ξ²`... i.e. completing the square). Matches (TeX bullet 2).
  Needed in addition to `E8cell` (A4's own work, none is a new TeX input):
  (α) **prefactor bridge**: `Pref(x)·v^{-1/2}/π·pref(d,v)/ (combAmp x) = Υ_n^{-1}(…)(1+O(c^{-1/3}n^{-2/3}+|ξ|/n))`: from the definitions `Ks = langerK x ξ_* - log(π/(2√2))` (`langerK`, `UpperA5Skeleton.tip_exponent_eq`-type identity: `e^{-3Ks/2}(2√2/(πλ))^{3/2} = σ^{3/2}T_{ξ_*}^{-3/2}`), `Fexact = ‖F_δ(iy)‖` for `x ≥ ξ_*` (`zetaD_ge`, `max(-τ,0)=0`), `σ/σ̂ = 1+O(c^{-1}/τ̂)` from `|Ψ_δ| ≤ C` (E0 (iii)), and `Υ_n exp(-tip)|a_n|/(|a_n|-|a_1|) ≡ 1` (definition of `Upsilon`), with `(v-|a_1|)^{-1}` vs `(|a_n|-|a_1|)^{-1}` varying by `O(|ξ|/n)`; E4's band-ratio clause supplies `Cpre c^{1/3}2^{-1/3}√π v^{-1/2} ≈ combAmp Rdel`. ~600-900 lines. **This is the largest remaining piece and it is purely a design identity; not covered by E8cell and not by E7 as stated** (E7 gives the identity with `Ks`, `Fexact`, `tip`; its conversion to `combAmp` is not recorded anywhere).
  (β) window bounds: `Pref/c ≥ c_*>0` on cell 1 and low cells (`Fexact ≥ c`, `e^{-3Ks/2}` bounded on `[χ'_1, ξ_*+1]`; `E_win` bounds from E7 give `exp(E_win) ≥ 1/2`).
  (γ) negative-side bound A4.2 (`E4`, `E4b`, `etauReg_of_E1`, the Airy envelope `Ai'(-v)² ≤ C√v` for `E_odd`), 0.8-1.2k lines; `Ai'` envelope in `AiryEnvelope`.
  (δ) cell assignment `n(v)`, `1 ≤ n ≤ N`, from zeros ordering and `airySite`/`deltaWKB`. ~150 lines.
  Verdict: `E8cell` as stated is sufficient for the three comparisons *given* (α)-(δ); it is not circular (the Mid statement contains no `coshm1`-vs-`M` matching) and the TeX proof of (3) needs no further pointwise statement about `W`.

## What was proved in this run (all with axiom guards [propext, Classical.choice, Quot.sound])
* `UpperEstimatesA4.lean` (statements only: `AiryCell`, `AbaseWtip`, `cellRelErr`, `E8cellFirst/Low/Mid`, `E8cell`), built.
* `UpperA4Window.lean`: `kappa_sigmaHat_chi1`, `v_ge_first` (A4.1: `|a_1|+d ≤ κσ̂(x)` on `[χ'_1, x_split]`), built.
* `UpperA4Shell.lean`: `A4Core`, `A4Concl`, `a4_regionI_of_core : A4Core → A4Concl` (A4.0+A4.6: `t`→`x`, `C_1 = (2/3)(ξ_*+1)C_1^x`, the quantifier shape `∃R, ∀P0, ∃ n0^*, C_b, C_I^{low}, C_1, ∀P over P0 with P.n0=n0^*, C_b ≤ C_buf, C_I^{low} ≤ C_I, ∀D, ∃c_min…`), built.
Remaining for `a4_regionI (h7 : E7) (hc : E8cell) : A4Core` : (α)-(δ) above plus the three cell comparisons (~3-4k lines); order: (δ), (β), (γ), cell 1, low cells, (α), Mid.

# Run 3 (E8cellFirst, (δ), (β) pieces): branch `lean-fiveu-a4`
Proved (guards [propext, Classical.choice, Quot.sound]; all modules build):
* `UpperA4Prod.lean` (ns `UpperA4Prod`): `airy_ratio_lower` (`c_A (v-|a_1|)² ≤ Ai(-v)²` on `[|a_1|/2, (|a_1|+|a_2|)/2]`, `c_A ≤ Ai'(a_1)²`, via `dslope` + compactness), `tail_close` (`‖airyProdTail 1 u_k ε_k u - 1‖ ≤ exp S - 1` from summable factor deviations).
* `UpperA4First.lean` (ns `UpperA4First`): `e8cellFirst : UniformEstBuf E8cellFirst` (proved from `site_data3` only; `C = max 1 (2/c_A)`, needs `|d| ≤ |a_1|/2`, `λ` small, both for `c ≥ c_0(D,P)`); helpers `wtip_first_pref`, `wtip_first_tail`, `wtip_first_ge`, `d_small`, `site_bound`, `betaF`, `Gc`, `Zsum`.
  The statement is monotone in `C` for `v ≥ |a_1|+d`, so `UniformEstBuf.and` (UpperE8Shell) applies for the final `E8cell`.
* `UpperA4Cell.lean` (δ): `cell_exists`, `kappa_sigmaHat_xsplit` (`κσ̂(x_split)=|a_N|`, from `UpperE1.mid_point`), `window_cell` (every `v ∈ [(|a_1|+|a_2|)/2, κσ̂(x_split)]` is in `AiryCell n`, `2 ≤ n ≤ N`).
* `UpperA4Pref.lean` (β): `PrefA4` (E7 prefactor), `ewin_small` (`|E_sm+Ξ| ≤ C(c⁻¹+λ(1+|σ̂|)^{-1/2}) ⇒ ≤ log 2`), `e7_window_lower` (E7 identity ⇒ `½ PrefA4 Re W ≤ u e^{cL}` when `Re W ≥ 0`), `A4PrefLower` (statement only; open).
NOT done at end of run 3: `E8cellLow`, `Pref/c ≥ c_*` (`A4PrefLower`), (γ); the first and third are done in run 4 (below).
## Why `E8cellLow` is not elementary (for the lead)
Statement: `C⁻¹/n0 · C_I² c^{-1/3} δ ≤ Re W(-v)`, `v` in cell `n`, `2 ≤ n ≤ n0`, `C` absolute (before `P`, i.e. independent of `n0`).  The proof needs
 (L1) a *uniform in n* Airy cell bound `Ai(-v)² ≥ c n^{-1/3} (v-|a_n|)²` (true size `n^{1/3}`; only `n^{-1/3}` is needed since `ε_n² ≍ η_n² n^{-2/3}`).
      Per-`n` compactness (as `airy_ratio_lower`) gives constants depending on `n`, hence on `n0`; uniformity needs either DLMF 9.7.9 (`airyAi_neg_asymptotic`, for `n ≥ n_1`, finite min below) or a Sturm comparison
      (`w=Ai(-t)`, `w''=-tw`, compare with `sin(√v_R s)/√v_R` on a half-gap; needs `gap·√v_R ≤ 3π/2`, from `airyZero_gap_between`) — ≈ 250-400 lines;
 (L2) `ε_n ≥ c η_n n^{-1/3}` (E1 jets: `epsU_eq`, `chiSh_jet`, as in `UpperE8C5CellLow` lines 229-260) — ≈ 150 lines;
 (L3) the generic-branch product `∏_{k≥2} p_k(v) ≥ ½` *with the comb factors* (`p_k ≥ 1` for `k ≤ N`, defect sum for `k > N` at the point `v`, `|v-a_k| ≥ gap|k-n|/2`; `pi0_factor` is the node version) and the node branch at `v = |a_n|` (`airyWindowProd_at_airyZero_gt`) — ≈ 300 lines.
 SUGGESTION (contract): let `E8cellLow` use the second constant `C'` (after `P`): `C'⁻¹ (C_I² c^{-1/3} δ) ≤ Re W`.  With `C'` allowed to depend on `n0`, (L1) becomes the per-`n` compactness already proved (`airy_ratio_lower` generalised to `a_n`, min over `2 ≤ n ≤ n0`),
 and the TeX's `c_dip/n0` is only used through `C_I² ≥ 2 n0 C'_neg / c_dip`, which can absorb `C'` (it chooses `C_I` after `n0`, `C'` depends on `(P0, n0)`, but then `C'_neg`'s comparison needs `C'` independent of `C_I`: it IS independent of `C_I` only if the lower bound
 is stated with `η_n²` rather than `C_I²…`; check).  This is a statement change, so left to the lead.
## (β) note
`Pref/c ≥ c_*` needs `Fexact ≥ c`, `e^{-3Ks/2} ≥ c`, `exp(-(|a_1|λ/κ)∂_y𝒦) ≥ c` on `[χ'_1, ξ_*+1]` uniformly in `δ=δ(c)`: only fixed-`δ` positivity/continuity is in `UpperE7Fexact`; `δ`-uniformity is not an E-clause (needs `F_δ → F_0` locally uniformly, i.e. a new input or the E4 band-ratio line).
## Paper note
C13 (3) cell-1 bullet: `v ≥ |a_1|+d` can be `< |a_1|` (for `d<0`); then `W(-v)` is at/left of the zero `a_1`, still `≥ c_0 (v-|a_1|-d)` (`Ai(-v)²/(v-|a_1|)² ≥ c_A` on `[|a_1|/2, mid]`, and `Ai'(a_1)² ≥ c_A` at the node): the TeX's interval `[|a_1|-1, ..]` should read `[|a_1|/2, ..]` or `|d|≤1` with `|a_1|>2`.

# Run 4 (A4PrefLower, (γ), cell 1): branch `lean-fiveu-a4`, commits a5882ee0, a6a435e9, (cpre), 072fb0a9
Proved, all guarded `[propext, Classical.choice, Quot.sound]`, all modules build and are imported in `ModularBootstrap.lean`:
* `UpperA4PrefLower.a4PrefLower : A4PrefLower` with the statement CHANGED (in `UpperA4Pref`): `∀ lo hi, ξ_* < lo → ∃ cStar > 0, ∀ P0, ∃ c1, ∀ c ≥ c1, ∀ x ∈ [lo,hi], cStar c ≤ PrefA4 P0 c x`.
  Window is in `[ξ_*, ∞)` (all cells have `x ≥ χ'_1 > ξ_*`), so `τ ≥ 0` and the `Ψ_δ` factor of `Fexact` is `exp 0`.  Route: `phi δ z = ‖F_δ z‖ √‖1-(1-δ)z‖` is `δ`-independent on the
  half-disc (`fDelta_factor`) and, by density + continuity of `fDelta`, on the slit `z = iy`; `‖1-(1-δ)iy‖ ∈ [1,2]` so `‖F_δ(iy)‖ ≥ ½‖F_{1/8}(iy)‖`, which is continuous, positive on the compact window.
  `K_s` is continuous on `[lo,hi]`, `|∂_y 𝒦(x,ξ_*)| ≤ C/(1+ξ_*)` (`langerK_deriv_bounds`); `exp(-|a_1|λ ∂_y𝒦/κ) ≥ e^{-1}` for `c` large.
* `UpperA4Neg` ((γ), pointwise): `neg_bdd_pt`: `-ĥ e^{cL} ≥ -K(1+V)(c^{1/3}τ_reg + c^{-1/3})` for `1 ≤ v ≤ V`, `0<τ<1` from the E4 identity (hypothesis `hid`, instance of E4's `Ẽ` definition), E4b lines 3-4, bounds on `Cpre`, `CsubUp`,
  `|B1|`, `Ẽ`; Airy envelope `|Ai(-v)Ai'(-v)| ≤ 15` (no `V`-dependence; `K` has no `V`-dependence either, so `V` may be chosen after `P0` and `C`).
  `cpre_upper`: `Cpre ≤ (1+2C)·cpreScale(ξ_*)·L + C X` on `[ξ_*, ξ_*+X]` from E4 (`|Cpre'| ≤ C`, closeness at `x = ξ_*`: `a(ξ_*)=0` (`aOfX_xiStar`), `B0ev 0 0 = L`).  No `B0ev` regularity needed.
  `CsubUp` bound: `UpperE1.window_const` (`|CsubUp| ≤ Cs` for `ξ_* < x < ξ_*+r_W`, with `xsplit < ξ_* + r` from `UpperE1.xsplit_lt`).
* `UpperA4Slope.sigma_slope`: `κσ̂(x) - (|a_1|+d) ≥ κ(x-χ'_1)/(4λ)` for `χ'_1 ≤ x ≤ ξ_*+1` (from `τ̂' ≥ 1/4`).
* `UpperA4Cell1`: `cell1_arith` (pure arithmetic), `cell1_pt`: `ĥ_0(x) ≤ u(x)` from (E7 identity instance, `|E_sm+Ξ| ≤ log 2`, `Pref ≥ cS c`, `Re W ≥ Cw⁻¹(v-|a_1|-d)` [E8cellFirst],
  slope bound, `H ≥ -K(1+V)(c^{1/3}τ+c^{-1/3})`, `τ ≤ Cτ c^{1/3} δ` [ETauReg], `x ≥ χ'_1 + c1x · c^{-2}log c`, `c ≥ 3`).  `c1x = K(1+V)(CτKδ+1)/(cS κ kTip^{2/3}/(8Cw))`.
## What is left (precise)
1. Shell instantiation of cell 1 (not done): from `E1, E4, E4b, E7, E8cellFirst, ETauReg, A4PrefLower` build `∀ x ∈ [χ'_1 + C1x c^{-2}log c, x_split ∩ cell 1]` statement: needs
   (a) `UniformEst.and` of E4 (monotone in C: easy but long body), ETauReg (`etauReg_of_E1`), E7, E8cellFirst (UniformEstBuf) -- via `UniformEst.toBuf`/`UniformEstBuf.and`;
   (b) instantiate E4 at `x` (x ≥ ξ_*, `x ≤ xsplit ≤ ξ_*+1`, `1 ≤ v`, `v ≤ (|a_1|+|a_2|)/2`), E4b at `τ = tauReg` with `0<τ<1` (`τ = c^{1/3}σ_δ ≥ c^{1/3}δ/Cσ > 0`, `< 1` since `c^{1/3}δ → 0`), E7 identity at `x`, `ewin_small`;
   (c) `Cpre` bound via `cpre_upper` (derivative bound on `[ξ_*, x]` is inside E4's range `[ξ_*-rs, xsplit]`), `CsubUp` via `window_const`, `a4PrefLower` on `[ξ_*, ξ_*+1]`.
2. (resolved in the same run) `a4PrefLower` holds on `[lo, hi]` with `lo ≥ ξ_*` (so also on the shrinking cell-1 window): at `x = ξ_*` `Fexact = ‖F_δ(0)‖ = 1`, and `∂_y 𝒦(x, ξ_*)` is bounded by `langerK_deriv_bounds`.
3. Low cells (`E8cellLow`, contract unchanged): needs (L1) uniform Airy lower bound, (L2) `ε_n ≥ c η_n n^{-1/3}`, (L3) generic-branch product (`wtip_pt_factor`); then the comparison is `cell1_arith` with `U ≥ c c^{-1/3}δ C_I² ...` vs the same `neg_bdd_pt` (with `V = (|a_{n0}|+|a_{n0+1}|)/2`, `K` independent of `V`).
4. Mid cells: `wtip_pt_factor`, `euler_shift` (`Σ_m log(1+W/(m+ς)²) = log((sin²πς+sinh²π√W)/sin²πς)` via `Complex.tendsto_euler_sin_prod`; not started), prefactor bridge (α), `E8cellMid` proof; the Mid negative side needs a lower bound `Cpre ≥ c_0` to complete the square against `E_odd` (not in E4; follows from the band-ratio clause + `combAmp Rdel` lower bounds, or from `B0ev_saddle_norm_lower` + closeness clause: `Cpre ≥ (1 - C(δ+1/c)) cpreScale b_0`).

# Run 5 (cell-1 shell, euler_shift, wtip_pt_factor): branch `lean-fiveu-a4`
Proved, all guarded `[propext, Classical.choice, Quot.sound]`, no sorry, modules built and imported after `UpperA4Cell1`:
* `UpperA4Cell1Shell.cell1_core (h4 : E4) (h7 : E7) : Cell1Core`.  `Cell1Core := ∃ R, 0<ν0max ∧ ∀ P0 ok0, ∃ C1x ≥ 0, ∀ P over P0, R.ok P → ∀ D>0, ∃ cmin, ∀ c≥cmin, ∀ d, |d|≤…,
  ∀ x, chi1 + C1x c^-2 log c ≤ x → x ≤ xsplit → κσ̂(x) ≤ (|a1|+|a2|)/2 → hhatProf ≤ uProf`.  Each estimate keeps its own constant (no monotonicity lemma needed, destructure
  separately; `mergeR` + `mergeR_ok0/ok` merge ranges).  E1 enters only through `etauReg_of_E1 UpperE1.e1`; E4b, window_const, a4PrefLower, cpre_upper, neg_bdd_pt, cell1_pt used as proved.
  `ν0max` of the merged range includes `kTip/10` and `rW²/24` (for `xsplit_lt`).  No quantifier mismatch with `A4Core`: C1x depends on P0 only (via C_E4, Cτ, Cw, Kδ), chosen before P;
  the final assembly must combine cell 1 (x with κσ̂ ≤ mid1) with cells ≥ 2 (`window_cell`, `x ≤ xsplit`), merging ranges by `mergeR`, and take C1x := Cell1's.
* `UpperA4Euler`: `euler_shift_tendsto` (pairProd ς W M → (sin²πς+sinh²π√W)/sin²πς, ς∉ℤ, W≥0), `pairProd_eq_icc` (symmetric window m∈[-M,M]), `pairProd_le_limit` (partial ≤ limit).
* `UpperA4Wpt`: `defectPt`, `tail_split_pt` (generic-branch tail split), `wtip_pt_factor` (Re W(-v) = Ai(-v)² (v-|a1|-d)/(v-|a1|)² · (∏_{2≤k≤L}(1+ε_k²/(-v-a_k)²))(1+R), |R|≤e^S-1, any S bounding defectPt),
  `cell_half`, `defectPt_le_node` (≤ 4× node defect), `pt_defect_le` (n ≤ N, u_k=a_k k≤N, |a_k-u_k|≤Dk^{-2/3} k>N: summable, sum ≤ 4(5DN^{-1/3}(5+log 2N)+40D²)).
## What is left (precise, after run 5)
1. Low cells: (L1) uniform Airy lower bound `Ai(-v)² ≥ c n^{-1/3}(v-|a_n|)²` or per-n compactness with `C'` (statement change); (L2) `ε_n ≥ c η_n n^{-1/3}`; then `wtip_pt_factor` with
   `pt_defect_le` (L=2N, S small) and comb ≥ 1·(1+ε_n²/(v-|a_n|)²) gives the floor.  Then compare as `cell1_arith` vs `neg_bdd_pt` with `V = (|a_{n0}|+|a_{n0+1}|)/2`.
2. Mid cells: Euler at ς = ξ of the cell needs the comb's `ε_k²` in the form `W` const + sums of `(m+ς)` (the `pair_drift` at a point, `UpperPairDrift/Gamma`), then `euler_shift_tendsto`/`pairProd_le_limit`.
3. Assembly of `A4Core`: cells split, merge ranges, Cb/CIlow/n0s data.

# Run 6 (L1, L2, E8cellLow): branch `lean-fiveu-a4`
* L1 DONE: `UpperA4AiryHalf.half_lower` (abstract concave half-cell bound), `UpperA4AiryCell.airy_cell_lower : ∃ c>0, ∀ n≥2, ∀ v∈AiryCell n, c n^{1/3}(v-|a_n|)² ≤ Ai(-v)²` (absolute c).  No asymptotics: concave bump between consecutive zeros, slope `Ai'(a_n)² ≥ n^{1/3}/(36π²)` (from `airyZero_inv_deriv_sq_le`), gap `≤ 6 n^{-1/3}`.
  NOTE: the lead's `n^{-1/3}` form is too weak for Low: Low needs W ≥ c η²/n0 and pref ~ n^{-2/3}, ε² ~ η² n^{-2/3}, so Ai²/δ² ≳ n^{1/3} is exactly needed (true size).  Proved in that form.
* L2 + `E8cellLow` DONE (commit 78efea93): `UpperA4Low` (`t1_lower`: e^{-C0}(n+1)^{-1/3} ≤ t'(n) by MVT + `ratio_bounds` + gap bound; `eta_low` η_n²=C_I²c^{-1/3}δ for n≤n0; `low_pt` pointwise (wtip_pt_factor + pt_defect_le + comb ≥ 1); `low_floor` whole cell incl. node by continuity (`wtip_re_continuous`); `eps_lower_alg`, `succ_rpow_ge`), `UpperA4LowShell.e8cellLow : UniformEstBuf E8cellLow` (C = max 1 (cA cL²/16)⁻¹, cL = e^{-C0}/(2(1+2CE)); depends on P0 only, C'=0; R merges site_data3 range, νs∧kTip/10, Kmin∨Km, CIlin∨8).  Floor chain: ½Ai²·pref·ε_n²/δ² with Ai² ≥ cA n^{1/3}δ², pref ≥ 1/(8 n^{2/3}), ε_n ≥ cL η_n n^{-1/3}  =>  W ≥ (cA cL²/16) η_n²/n.
* Low cells DONE: `UpperA4LowCmp` (`ciLow = 2 C n0 K(1+V)(Cτ Kδ+1)/(cS Kδ) + 1`, `low_arith`, `low_pt`: U ≥ ½ cS c · floor vs negative side ≤ N0 c^{-1/3} log c; condition `ciLow ≤ C_I`, uses C_I² ≥ C_I ≥ 1), `UpperA4LowCore.low_core (h4 : E4) (h7 : E7) : LowCore` with
  `LowCore := ∃ R, 0<ν0max ∧ ∀ P0 ok0, ∀ n0s ≥ 2, ∃ CIlow, ∀ P over P0, R.ok P → P.n0 = n0s → CIlow ≤ P.CI → ∀ D>0, ∃ cmin, ∀ c ≥ cmin, ∀ d, |d|≤…, ∀ x, chi1 ≤ x → x ≤ xsplit → (|a1|+|a2|)/2 ≤ κσ̂ x → κσ̂ x ≤ (|a_{n0s}|+|a_{n0s+1}|)/2 → ĥ ≤ u`.
  Quantifier order vs A4Core: C (E8cellLow), K, Cτ, cS, C_E4 depend on P0 only; CIlow on n0s; commits 78efea93 + this.  CIlow is a function of n0s chosen AFTER the Mid n0^* (so C_I^{low} := max(ciLow(n0^*), Mid's C_I)); no circularity because K, C, cS, Cτ do not depend on C_I.

## Status after run 10 / next steps (rewritten in place)
Runs 1-9: see above (cell 1, Low, `E8cell` proved).  Run 10 (commit 26fcf232): `UpperA4MidBridge` (built, imported after `UpperA4Cell8`), guards ok:
* `prefA4_eq`: `PrefA4 x = 2π (κ τ(x)/λ)^{3/2} · combAmp δ x · exp(-D(x))`, `D = (|a_1|λ/κ) ∂_y𝒦(x,ξ_*)` (exact; `Fexact = ‖F_δ(iy)‖` for x>ξ_*, `ks_factor`, `TXi_eq_tanh`).
* `prefA4_mul_upsilon`: `PrefA4 x · Υ_k(x) = 2π(κσ)^{3/2} combAmp (1-|a_1|/|a_k|)` (tip exponent cancels exactly, via `upsilon_cancel`).
* `bridge_mid`: `PrefA4 · AbaseWtip d v · Υ_n = 2 combAmp · ρ`, `v = κσ̂`, `ρ = (σ/σ̂)^{3/2} v(1-|a_1|/|a_n|)(v-|a_1|-d)/(v-|a_1|)²` (exact; NB `½ PrefA4·Abase·coshm1 = combAmp·ρ·[bracket]`, factor 2 matches E4's band clause).
* `bridge_mid_lower`: `2 combAmp (1 - 3η/2 - e1 - e2) ≤ PrefA4·Abase·Υ_n`, `η = |σ̂-σ|/σ̂ (= |Ψ_δ|/(cτ̂), sigmaHat_sub)`, `e1 = |a_1||v-|a_n||/(|a_n|(v-|a_1|))`, `e2 = |d|/(v-|a_1|)`; `rho_lower`, `ratio_pow_lower`.
NOT in the bridge (still to do for the Mid comparison): (i) `combAmp(x)Rdel(x)` at the point `x` vs `Rdel(χ̃_n)` (heights are at `χ̃_n`, band clause is at `x`): use the band clause at `x_n = χ̃_n` (there `κσ̂(x_n) = |a_n|` exactly, θ=1 for n ≤ N) + `|Cpre'| ≤ C` (E4) + combAmp(x)/combAmp(x_n) = 1+O(cell) (needs a derivative bound for ‖F_δ(iy)‖T^{-3/2}; not in any E-clause, not found);
(ii) `Υ_n` is at `χ̃_n`, `PrefA4` at `x`: `D(x)-D(χ̃_n)` (derivative of `1/τ + sinh` terms); (iii) `τ_reg(a(x))` vs `τ_reg(a(χ̃_n))` in `1-e^{-2^{2/3}τ|a_n|}` vs `M`'s `1-e^{-2^{2/3}τ v}`.
## BLOCKER for the Mid comparison (reported to lead): `C'` of `E8cellMid` is circular in `C_I`
The Mid deficit is `cellRelErr·X`, containing `C' c^{-1}log c/(|n-N|+1)·X`, `X ≈ combAmp·Υ... R(1-e)` (n=N: no decay).  The gain is the buffer term of `coshm1`, `C_I R(1-e) c^{-1}log c` (times the same prefactor), so one needs `C_I ≥ C + C'(P)`.
But `C'` is quantified AFTER `P` (UniformEstBuf) and in the proof `C' = 2 B Cθ (1+K_n)`, `Cθ = 4 bridgeK(Cb) e^{2Cm}(Q+1) + Cwm`, `Cwm = 4 max(Cmc(P), Chc(P))`, with `Cmc(P)` the constant of `mid_close` (`|η_k²-η♯_k²| ≤ Cmc c^{-1}log c`), which is after `P` and grows with `C_I` (the C_I-buffered mid heights vs the C_buf-buffered sharp ones differ by `≍ (C_I-C_buf) c^{-1}log c`).  So `C' ≥ (const ≫ 1)·Cmc(P) = Θ(C_I)`: `C_I ≥ C'(P)` is not achievable by taking `C_I` large; the contract alone gives no bound.  Not a Lean issue: the A4Core order (CIlow before P, all `P.CI ≥ CIlow`) cannot be met.
All other Mid error terms are fine: `C(n^{-2}+λn^{-1/3}+c^{-1}log c+|v-|a_n||n^{-2/3})` are `P0`-constants absorbed by `C_I R(1-e)(k^{-2}+c^{-1/3}k^{-2/3}+λk^{-1/3}+c^{-1}log c)`; `Cλ n^{2/3}/(n-n0)` needs `C_I ≥ C n0` (fine, C_I after n0*, `C` is P0-only).
SUGGESTED REPAIR (lead's decision; contract file): the intended TeX mechanism is `C_buf ≥ C_b` (A4Core already has `Cb`): state `E8cellMid`'s bracket with the buffer constant `C_buf` in place of `C_I` in `coshm1` (heights are monotone in the buffer, `C_buf < C_I`, so the lower bound for W stays true) and without the `C'/(|n-N|+1)` term (the interpolation weight is then the C_buf formula on both sides of N, constants `P0`-only); the comparison then uses `C_buf ≥ Cb(P0) ≥ C + ...` and `C_I` only for `n ≤ n0` cells and `n0 < n` near n0 (`C_I ≥ C n0`).  Needs re-running `e8cellMid` (UpperA4MidShell, `mid_pt_all` with a `C_buf`-weight) and `bridge_global`/`mid_close` with the lower-buffer comparison.
Remaining plan after the repair: (1) points (i)-(iii) above; (2) Mid comparison (`cellRelErr` vs E4 negative part, `Ai²` term from E4b line 3, `cpre_lower`); (3) `A4Core` assembly (`mergeR`, `n0s := n0*`, `CIlow := max(ciLow n0*, Mid's C_I)`, cells ≥2 by `window_cell`), `a4_regionI`.

## N-jump analysis (run 11)  -- conclusion (B), with a concrete repair that needs no smallness of nu0
Trace of the term `C' c^{-1}log c/(|n-N|+1)` in `e8cellMid` (`UpperA4MidShell`), constant by constant (all quantified AFTER `P0` unless noted):
* `C' = 2 B C_theta (1+K_n)`, `K_n = 2/nu0`, `B` = slot constant of `mid_pt_all` (`8 Cc e^{2 C0}`-type: `C0` = ScaleHyp/WeightHyp constant, `Cc` = `comb_prod_cell` constant; P0-only, untracked existentials).
  The term is `Cc * 2 Jb/(N-n+1)` of `comb_prod_cell`, `Jb = 4 e^{2C0} C_theta (eps + N^{-2})`, `|eps_k^2 - w_k| <= Jb sigma_n^2` for `N<k<=n+n/3`.
* `C_theta = 4 bridgeK(Cb) e^{2Cm}(Q+1) + Cwm` (`bridge_global`), `Cwm = 4 max(Cmc, Chc)`, `Q = 9 Cwm e^{2Cm}/(4 g)`.
  P0-only: `Cm` (width_weight_mid), `Cb = max Cm Css` (`Css` from weightHyp_wSharp, chiTilde_scaleHyp), `bridgeK/bridgeC` (exp-type in `Cb`), `g` (lower bound of eta_sharp(N)^2, `~ nu0^{2/3}`), `Chc` (high_close, independent of P, even of C_buf).
  P-dependent: ONLY `Cmc` (mid_close <- `coshm1_le_II`).  Reading the proof of `coshm1_le_II` (UpperE6HeightUp ~l.262): `Cmc = 2 + 2(2 + 2 C_I A1 + C_I A2)`, i.e. AFFINE in `C_I` with P0-constants `A1,A2` (`S12_upper`, `t0 = nu0/3`, `T1 = C_sigma K_delta`).
  So `C' = a(P0) * C_I + b(P0)` exactly (circular as run 10 said), with `a(P0) = 2B(1+2/nu0)[4 bridgeK e^{2Cm} (9 e^{2Cm}/(4g) + ... ) + 1] * 4 * 2(2A1+A2)`.
* Is `K` (the slope) absolute, or small for small nu0?  NO in the Lean chain: `a(P0)` contains `1/g ~ nu0^{-2/3}` (the bridge parameter `Q ~ Cwm/g` is not multiplied back by `W0 ~ g t1^2`: `hW0u : W0 <= 4 t1^2` and `hrW` use the trivial upper bound `eta_sharp(N)^2 <= 1`), `K_n = 2/nu0`, and `A1, A2` are absolute-ε bounds that do not carry the small factor `R ~ nu0^{2/3}` of the buffer terms.
  All of `C0, Cm, Cs, Cb, A1, A2, B, Cc` are `exists`-constants of P0 with no tracked nu0-dependence.  Mathematically the lead's structured form is right (deficit `~ K W_N (C_I - C_buf) eps/(|n-N|+1)`, K ~ pi^2/12 times regularity constants), but the Lean proof does not produce it, and producing it would need (i) `W0 <= G g t1^2`, (ii) the relative form `Cmc <= K0 (C_I - C_buf + 1) g`, (iii) uniform-in-nu0 versions of width_weight_mid, weightHyp_wSharp, chiTilde_scaleHyp, S12_upper, `comb_prod_cell` (c0-dependence).  That is (A) at the price of re-proving ~8 lemmas with tracked constants.  NOT recommended.

### Repair (B): the jump only matters near `N`, and there it can be bypassed by an EXACT one-sided comparison
1. **Far cells `n <= 3N/4`.**  `|n-N|+1 >= N/4`, so the `C'` term is `<= 4C' eps/N <= 8 C' eps/(nu0 c) <= eps` once `c >= c0(P)` (`c0` is chosen after `P`, `N >= nu0 c/2`).  The circularity disappears for these cells: no `a(P0)` needed at all, the existing `e8cellMid` is used as is (the other error terms are P0-constants against the `C_I` buffer as before).
2. **Near cells `3N/4 < n <= N`** (window `k in [n-n/3, n+n/3] subset (N/2, 4N/3]`): use the SHARP weight `ws = rho eta_sharp^2` (`eta_sharp = arcosh(1+coshm1II(chi~))/(2pi)`, i.e. the `C_buf` comb) as the smooth comparison weight everywhere in the window, with the exact one-sided inputs:
   * `k <= N` (`N<2k`): `ws_k <= eps_k^2` EXACTLY, from `coshm1_ge_II` (`coshm1II(chi~_k) <= coshm1 k`, no error constant!) -- proved here as `UpperA4MidPts.etaSharp_sq_le_eta_sq` (`eta_sharp^2 <= eta^2`, then `rho` factor);
   * `k > N` (`k <= 2N`): `|eps_k^2 - ws_k| <= Ch eps t1^2`, `Ch = 4 Chc` P0-only (third output of `bridge_global`);
   * own cell: `eps_n^2 >= ws_n`.
   Monotone trick: `eps'_k := sqrt(min(eps_k^2, ws_k))`; then `eps'_k^2 = ws_k` on `k<=N`, `|eps'^2 - ws| <= |eps^2 - ws| <= Ch eps t1^2` on `k>N`, `eps'_n^2 = ws_n`, and `prod(1+eps^2/..) >= prod(1+eps'^2/..)`: `comb_prod_cell` applies verbatim with `Jb = P0-const * eps`, `J0` vacuous (`n - n/3 > n0`).  The positive side is then `Re W >= X^{sharp}(1 - err_{P0})`, `X^{sharp}` with `coshm1II(chi~_n) = R/(1+eps_tip) + C_buf R eps` in place of `coshm1 n`.  NO `C'` and NO `C_I`.
   * The comparison with E4's negative side then needs only `C_buf >= Cb(P0)` (A4Core already has `Cb`): gain `C_buf R(chi~_n) eps`, `R(chi~_n) >= R_min(P0) > 0` on `(3N/4,N]` (`coshm1II_lower`, `Rdel_pow4`), and the mismatch `mid_0 - II_0 <= 6 eps` (the `C_I = 0` case of the explicit constant `2+2(2+C_I(2A1+A2))` of `coshm1_le_II`: the C_I-free part) is an absolute-eps term absorbed by `C_buf R_min eps`.  `C_I` is never compared against `C'`.
   * Lean work: a variant of `mid_pt_core`/`mid_pt_all` (UpperA4MidCore, 521 lines) with an abstract `eps' : N -> R` in place of `epsU P c` (the core only uses `epsU` through `comb_prod_cell`, `eps_n^2 = w_n`, and the heights at `n`); ~150 lines of edits + new shell `e8cellMidNear` (~250 lines) + the II-vs-mid_0 lemma (re-derive the C_I-free part of coshm1_le_II as a separate statement ~150 lines).  Contract files untouched (everything is A4-local; the E8cellMid contract statement stays as is and is used only for far cells).
3. Quantifier shape: unchanged (`Cb` from near cells, `n0*`, `CIlow := max(ciLow(n0*), far-Mid's C_I)`; far-Mid's `C_I` only needs `C_I >= C n0` etc., P0-constants).

### Bridge points (i)-(iii) of the run-10 report
* (i) needs NO `combAmp` regularity: E4's band clause is at `x` and says `Cpre c^{1/3}2^{-1/3} sqrt(pi) v^{-1/2} = combAmp(x) Rdel(x)(1+err)`; `PrefA4(x) = 2 pi (kappa sigma)^{3/2} combAmp(x) e^{-D(x)}` (`prefA4_eq`) has the SAME `combAmp(x)`; the heights carry only `Rdel(chi~_n)`.  So `combAmp(x)` cancels in the Mid comparison and what remains is `Rdel(x)` vs `Rdel(chi~_n)`: PROVED, `UpperA4MidPts.abs_logRdel_sub_le` (`|log R(x) - log R(y)| <= 3|x-y|/(min(x,y)-xi_*)`), `Rdel_ge_mul_exp`, `Rdel_le_mul_exp` (from `abs_Dlog_le` + MVT).  Size: `|x - chi~_n| ~ lambda n^{-1/3}`, `chi~_n - xi_* ~ lambda n^{2/3}`: ratio `~ 1/n`, inside `|v-|a_n|| n^{-2/3} + n^{-2}` of `cellRelErr` (needs `dx = dv/(kappa sigmaHat')`, `sigma_slope`-type lower bound on `sigmaHat'` on `[chi~_n, x]`: not done).
* (iii) `tau_reg(a(x))` vs `tau_reg(a(chi~_n))`: PROVED in the form `UpperA4MidPts.tauReg_lip` (Lipschitz with the `ETauReg` constant `M = C c^{-2/3} log c`, from the two `ETauReg` clauses; `lip_of_derivWithin_le` is generic).  Effect: `|a_n| 2^{2/3} M |x - chi~_n| ~ n^{2/3} c^{-2/3} log c * lambda n^{-1/3}` (exponent), negligible against `eps` once multiplied by `e^{-A} <= c^{-3}`; the factor `1-e^{-A}` is within `c^{-3}` of 1 on the whole near band, so (iii) matters only through `q_sub`, `e^{-2^{2/3} tau v}`, all with `e^{-A} <= c^{-3}`.
* (ii) `D(x) - D(chi~_n)`, `D = (|a_1| lambda/kappa) g(x)`, `g(x) = d_y K(x, xi_*)`: NOT proved.  The trivial bound `|D| <= C lambda` gives only `O(lambda)`, too weak by `n^{1/3}` against the buffer's `lambda n^{-1/3}`.  Needs `|g(x)-g(y)| <= C|x-y|` on `[xi_*, xi_*+r]`, i.e. the mixed derivative `d_x d_y K(x, xi_*)` bounded.  No such lemma exists (`langerK_deriv_bounds*` are y-derivatives at fixed x; `contDiffOn_langerK_xiStar` is the x-derivative of `K(x,xi_*)` itself).  Route: `g(x) = -L'(x-xi_*) - D_y(x)/D(x) + H'(x+xi_*)` (`deriv_langerK_eq`), `D = dslope tau`, so one needs joint `C^1` of `(x,y) -> langerD x y` and of `deriv (langerD x) y` near `(xi_*, xi_*)` (second divided difference `tau[x,y,y] = int int tau''`); ~250 lines, not started.  (Alternative: show `Upsilon` enters the heights only through `Upsilon(chi~_n)` and move the comparison to `x_n := chi~_n` for the factor `e^{-D}`, which needs the same Lipschitz bound.)

## Run 12 (commits ebecbc9f, 69184ba7, bd04073d on `lean-fiveu-a4`; all built, guarded `[propext, Classical.choice, Quot.sound]`, no sorry)
DONE
* Task 1: `UpperA4MidCore.mid_pt_core_gen`, `UpperA4MidOv.mid_pt_ov_gen`, `UpperA4MidAll.mid_pt_all_gen` (abstract width `ew : ℕ → ℝ`, abstract height `η cm` with
  `cm = 2 sinh(πη)²`, `0 ≤ η`).  One-sided hypotheses: `ew k² ≤ epsU k²` on `[2,2N]` (only used for `Re W ≥` via termwise product comparison, `Finset.prod_le_prod₀`),
  `ew n = t1/χ̃'·(η xj1)` at the single cell, `ew k² ≤ Cs λ` for all k, and `hwex` WEAKENED to `n0<k, n-n/3 ≤ k ≤ N` (instead of `2a0 ≤ k`; `a0` now unused, near shell passes `a0 := 0`).
  Old statements `mid_pt_core/ov/all` re-derived (same names/statements) from the `_gen` by wrappers (`ew := epsU P c`, `η := eta`, `cm := coshm1`).  `e8cellMid` (UpperA4MidShell) unchanged and rebuilt.
* `UpperA4MidNearW.near_weight` (P0-level): `t`, `ws = (t1/χ̃')² xj1² η♯²` as a `WeightHyp`, `χ̃' > 0`, `coshm1II(χ̃_a) > 0` for all `a ≥ 1`, `epsU_eq` for all `2 ≤ k ≤ 2N`,
  `|ws_k - ε_{k,u}²| ≤ C_h c⁻¹ log c t1_k²` on `(N,2N]` (`C_h = 4 C_hc`, `high_close`, P0-only).  No `mid_close`, so no `C_I`.
* `UpperA4MidNear.e8cellMidNear : UniformEstBuf E8cellMidNear` with
  `E8cellMidNear := ∀ n, 3N < 4n → n ≤ N → ∀ v, AiryCell n v → |a1|+d ≤ v → (Ai(-v)² pref + ½ AbaseWtip d v · coshm1II P c (χ̃_n)) (1 - cellRelErrNear C c n v) ≤ Re Wtip(-v)`,
  `cellRelErrNear C c n v = C (n⁻² + λ n^{-1/3} + c⁻¹ log c + |v-|a_n|| n^{-2/3})` (P0-only `C`, `C' = 0`, no `n0`-term, no buffer-jump term).  Ranges: `R.ν0max ≤ νw, νg, kTip/10`,
  `Kmin ≥ Kg (coshm1_ge_II)`, `CIlin ≥ 8`, c ≥ `6 n0/ν0` (so `n ≥ 2 n0`, `λ n^{2/3}/(n-n0) ≤ 2 λ n^{-1/3}`).  Quantifier shape: `C` after P0 only; `cmin` after `P, D`.
  The guard `0 < coshm1II` is NOT in the statement (it holds for all c ≥ c0(P): `near_weight`).  Mechanism: `ew k = √min(epsU k², ws k)`, `ws ≤ epsU²` for `N<2k, k≤N` exactly (`etaSharp_sq_le_eta_sq` + `coshm1_ge_II`).
  Helper lemmas: `etaSharp_sinh` (`coshm1II = 2 sinh²(π η♯)`), `etaSharp_nonneg`, `eta_nonneg'`, `slot_near`.
* Task 2: `UpperA4Mid0.mid0_le_II` (namespace `UpperE6`): `N<2k, k≤N`: `Υ_k (R(1-e^{-A_k}) - q_sub) - R/(1+ε_tip) ≤ 6 c⁻¹ log c`, for every P over `Km ν0 ≤ Kδ`, P0-constants, no `C_I`, no `C_buf`
  (replay of `coshm1_le_II` with `height_alg_up` at `CI = 0`, `S1 = S2 = 0`).  With `coshm1II(χ̃_k) = R/(1+ε_tip) + C_buf R c⁻¹ log c` it gives `coshm1II ≥ mid_0 + (C_buf R - 6) c⁻¹ log c`.
NOT DONE
* Task 3 (bridge (ii)) is genuinely needed: `PrefA4(x) = 2π (κσ)^{3/2} combAmp(x) e^{-D(x)}` vs the heights at `χ̃_n`; `|x - χ̃_n| ≲ λ n^{-1/3}` and the trivial `|D| ≤ Cλ` loses `n^{1/3}`
  (on near cells `λ ~ c^{-2/3} ≫ c⁻¹ log c`).  Needed: `|g(x) - g(y)| ≤ C|x - y|` on `[ξ*, ξ*+r]`, `g(x) = ∂_y K(x, ξ*)`.  API found: `deriv_langerK_eq` (`g = -L'(x-ξ) - D_y(x)/D(x) + H'(x+ξ)`),
  `contDiffAt_langerD` (fixed x, in y), `contDiffOn_langerD m hx`, `langerD x y = dslope τ x y`.  Missing: joint regularity.  Plan: `D(x,y) = ∫₀¹ τ'(y + s(x-y)) ds`, `∂_yD(x,ξ) = ∫₀¹ (1-s) τ''(ξ + s(x-ξ)) ds`
  (use `intervalIntegral` + FTC for the dslope, or the Hadamard lemma for `τ` smooth on `(0,∞)`), then `|∂_yD(x) - ∂_yD(x')| ≤ sup|τ'''| |x-x'|/6`, `D ≥ D_min > 0`, `L', H'` Lipschitz (smooth).  ~250-350 lines.
  (Alternative that avoids it: compare E4's band clause and the heights at the node `x_n = χ̃_n` instead of `x`, but then `Ai(-v)²`, `Wtip` at `v` vs the node values needs the same Lipschitz.)
* Task 4 (Mid comparison) and Task 5 (`A4Core` assembly): not started.  Ingredients now in the tree: far cells `e8cellMid` (C_I buffer, `C'` term absorbed by `c ≥ c0(P)` since `|n-N|+1 ≥ N/4`);
  near cells `e8cellMidNear` + `mid0_le_II` + `bridge_mid_lower` (+ `Rdel_ge_mul_exp/le_mul_exp`, `tauReg_lip` for (i), (iii)); E4b line 3 `Ai²` term; `cpre_lower`; `neg_bdd_pt`.
  Quantifier plan for the assembly: `C_buf ≥ max(Cb_A1, 6/R_min(P0), ...)` (near), `C_I ≥ max(ciLow(n0*), far-Mid's)`, `n0*` before them.

## Run 13 (commits 248b60fc, + PrefSharp; built, guards ok, no sorry)
DONE
* Task 1 (bridge point (ii)): `UpperA4DerivK.derivK_lip : ∃ r>0, ∃ C ≥ 0, ∀ x y ∈ [ξ*, ξ*+r], |∂_yK(x,ξ*) - ∂_yK(y,ξ*)| ≤ C|x-y|` (r = ξ*/8).  Route: `deriv_langerK_eq` + `deriv_langerD_eq`/`hadInt_swap`;
  helpers `lip_of_contDiffOn` (C¹ on open U ⇒ Lipschitz on compact interval), `hadInt_lip` (Hadamard integral of Lipschitz kernel), `quot_lip`.  No new input (found `UpperE7Tip` API).
* `UpperA4PrefSharp.e7_window_lower_sharp`: `(1-e) PrefA4 Re W ≤ u e^{cL}` when `|Esm+Xi| ≤ e`, `Re W ≥ 0` (Mid comparison is tight: factor 1/2 of `e7_window_lower` not allowed; e = C(c⁻¹+λ n^{-1/3}) goes into cellRelErr-sized terms).
NOT DONE: Task 2 (Mid comparison), Task 3 (A4Core assembly).  Scoping of Task 2 (new observations):
* Positive side: U ≥ (1-e)PrefA4 Re W; Re W ≥ (Ai²T + ½Abase·coshm1)(1-err) (E8cellMidNear / E8cellMid), `bridge_mid_lower` turns PrefA4·Abase·Υ_n into 2combAmp(1-…).
* Negative side at x (E4 identity): -ĥe^{cL} ≥ Cpre c^{1/3}(½κ_A Ai² − Mker − e_I) + CsubUp(x) c^{-1/3} J32 − |E_odd| − |Ẽ|, using E4b clause 3 (one-sided ΔI) and clause 4 (J32 = (2^{2/3}v)^{1/2}e^{-2^{2/3}τv} + O(1/v)).  Ai² term has the good sign; E_odd ≤ C c^{-2/3}|Ai Ai'| needs absorbing into the positive Ai²·T·PrefA4 term (AM-GM) -- NOT bounded-v: neg_bdd_pt's `K(1+V)` is useless for Mid (v up to N^{2/3}).
* Leading cancellations to formalise: Cpre c^{1/3}Mker ≈ combAmp(x)R(x)(1-e^{-A_x}) (E4 band clause; Cpre lower/upper via `cpre_lower`/`cpre_upper`), and CsubUp(x)c^{-1/3}J32 ≈ qSub(x)·(2‖F‖T^{-3/2}) (exact exponent match τ=tauReg(a(x)), v=κσ̂(x)).
  Heights carry R(χ̃_n), qSub(χ̃_n), tauReg(a(χ̃_n)), Υ_n at χ̃_n: needs R(x)↔R(χ̃_n) (`Rdel_ge_mul_exp`), tauReg (`tauReg_lip`), D(x)↔D(χ̃_n) (`derivK_lip`, now available), AND qSub(x)↔qSub(χ̃_n) via CsubUp C² bounds (`UpperCsubReg`, `UpperE8C5Csub`: |CsubUp'|,|CsubUp''| ≤ Cb on |x-ξ*|<r0; NEW point (iv) not in the run-10 list) plus `|x-χ̃_n| ≲ λ n^{-1/3}` (needs a `sigmaHat'` lower bound `UpperA4Slope`?).
* Quantifier shape unchanged from run 12 plan.  Estimated size: 2-3k lines (new modules UpperA4MidNeg (neg-side lower bound at x with all errors), UpperA4MidCmp (arith), UpperA4MidCore (far+near cell merge, MidCore), then A4Core).

## Run 14 (commits 0e24adce, then MidCancel/MidX, MidAiLow, MidRel, MidPos on `lean-fiveu-a4`; all built (job a4_run14_build*), guards ok, no sorry)
DONE (all new leaf modules, imported after `UpperA4PrefSharp` in `ModularBootstrap.lean`)
* `UpperA4MidNeg.neg_mid_pt` (Task 1): for `1 ≤ v` (NO upper bound on v), `c0 ≤ Cpre`, `√(2π/(3x)) ≤ S`: 
  `H ≥ (κ_A/4) Cpre c^{1/3} Ai(-v)² − Cpre c^{1/3}(Mker + e_I) + Csub c^{-1/3}[(2^{2/3}v)^{1/2}e^{-2^{2/3}τv}] − Cs C4 c^{-1/3}/v − (4πS CB c^{-2/3})²·25(1+v)^{1/2}/(κ_A c0 c^{1/3}) − CE(Ẽ-envelope)`,
  `e_I = C4(τ v^{-5/2}+τ²v^{-3/2})`, `κ_A = 2^{2/3}π^{3/2}`.  E_odd absorbed by AM-GM against half of the E4b `½κ_A Ai²` (Cpre c^{1/3} κ_A/4 left).
* `UpperA4MidCancel` (Task 2): `cpre_mker_eq` (`Cpre c^{1/3} Mker = Φ(1-e^{-A})`, `Φ = Cpre c^{1/3} 2^{-1/3}√π v^{-1/2}`), `cpre_mker_two_sided` (band clause ⇒ `(1∓ε)amp R(1-E) ≷ Φ(1-E)`),
  `csub_term_eq` (EXACT: `qSub P0 c x · combAmp = Csub c^{-1/3}[(2^{2/3}κσ̂)^{1/2} e^{-2^{2/3}τ_reg κσ̂}]`, needs `0 < combAmp`), `amp_ratio_le` (band clause at two points).
* `UpperA4MidX.node_dist`: `|x − χ̃_n| ≤ (4λ/κ)|κσ̂(x) − |a_n||` (from τ̂' ≥ 1/4 + `E1.mid_point`: `κσ̂(χ̃_n)=|a_n|`, `2≤n≤N`); needs `x, χ̃_n ∈ [ξ*, ξ*+1]`.  `sigma_two_point` is the generic two-point slope.
  Also from `E1.mid_point`: `λ s_n/(2(1+c1K0)) ≤ χ̃_n − ξ* ≤ 2λ s_n`, `λ s_n ≤ 2(ν0/kTip)^{2/3}`.
* `UpperA4MidAiLow.airy_sq_lower_node`: `g n^{2/3}(v−|a_n|)²/√v ≤ Ai(−v)²` on `AiryCell n`, n ≥ n1 (from `airy_cell_amp`, σ = κ airySite1 n, `cell_near`, `sin_lb`).  This (NOT `airy_cell_lower`, which has no n^{2/3}) is the gain that absorbs every error linear in the node distance δ = |v−|a_n||.
* `UpperA4MidRel`: `fE_cmp` (`|A'−A| ≤ ηA ⇒ (1∓η)(1−e^{-A}) ≷ 1−e^{-A'}`), `mism_up` (`R' ≤ (1+m)R ⇒ R'(1−E') ≤ (1+m)(1+η)R(1−E)`), `exp_mul_le` (`A e^{-A} ≤ 1−e^{-A}`), `N_rel` (the CsubUp numerator at two points, node-relative form).
* `UpperA4MidPos.pos_side` (`U ≥ (1−e−err)(amp(1−ρ)ϑ Bk + Ps·Ai²T)` from e7_window_lower_sharp + E8cell(Near)Mid + bridge_mid_lower; with e+err ≤ 1 the `Ps Ai² T` term is `≥ 0` and is simply DROPPED: the cell-variation error costs nothing on the Ai² part) and
  `mid_final` (the final arithmetic, see below).
THE DESIGN (verified at the level of orders; `mid_final` is its proved arithmetic core).  Normalise by the unit `amp·rn`, `rn = R_n(1−E_n)`, `n = n(x)`, δ = |v−|a_n||.
 `Bk = rn(1+C_Iεb) − qn + C_I Z` (far: `εb = n^{-2}+c^{-1/3}n^{-2/3}+λn^{-1/3}+c^{-1}log c`, `Z = c^{-2/3}τ n^{-2/3}+c^{-4/3}n^{1/3}+c^{-5/3}n^{2/3}+c^{-2}n`; near: Z=0, `εb→ C_buf-version`, via `mid0_le_II`: `coshm1II ≥ Υ_n[R(1−E)−q] + (C_buf R − 6)c^{-1}log c`).
 `U ≥ (1−E1) amp Bk`, `E1 = e + err + ε_ρ + |ϑ−1|`; `H ≥ gA Ai² − amp P1 + amp qx − Erem`, `gA = κ_A Cpre c^{1/3}/4`, `P1 = (1+ε4) R_x(1−E_x)`, `qx = qSub(x)`.
 `mid_final` closes if (H1) constant mismatches `a0 ≤ C_I εb/8`, (H2) `amp·rn·a1² ≤ Gt C_I εb/2` (AM-GM remainder, `Gt δ² ≤ gA Ai²`), (H3) `Erem ≤ amp C_I Z/4 + amp rn C_I εb/8`.
 ORDER CHECK (all absorbed with C_I ≥ C(P0), no hole found): `amp ≍ c/n` (`amp R ≍ Φ ≍ c^{1/3}v^{-1/2}`, `R ≍ λ n^{2/3}`), `τ_reg ≍ c^{-2/3}log c` (ETauReg: σ_δ ≍ δ), `A = 2^{2/3}τ v ≍ (n/c)^{2/3}log c`.
 Erem pieces vs `amp·Z_i`: `Cpre c^{1/3}C4 τ v^{-5/2} ↔ amp Z1` (same order, c^{-1/3}log c n^{-5/3}); `Cs C4 c^{-1/3}/v ↔ amp Z2 = c^{-1/3}n^{-2/3}`; `Ẽ: CE c^{-2/3}(1+v)^{-1/2} ↔ amp Z3 = c^{-2/3}n^{-1/3}`; `CE c^{-1} ↔ amp Z4 = c^{-1}`;
 `Ẽ third term c^{-4/3}log c v^{1/2} e^{-A}` is absorbed by amp Z2 because `(n/c) log c e^{-A} ≲ (log c)^{-1/2}` (uses `τ ≳ c^{-2/3} log c`; WITHOUT the τ lower bound the log c would be lost).  `τ²v^{-3/2}`, `Kodd c^{-5/3}v^{1/2}` are lower order.
 Linear (δ) mismatches, all `≲ rn·δ·n^{-2/3}·(const)`: `R_x/R_n` (`Rdel_le_mul_exp` + node_dist + `χ̃_n−ξ* ≳ λ n^{2/3}`), `A_x/A_n` (`tauReg_lip`, `M = C c^{-2/3}log c` vs `τ ≥ c^{-2/3}log c/C` ⇒ `M/τ ≤ C`, then `|A_x−A_n|/A_n ≲ (λ+1)δ/|a_n|`),
 `ϑ = Υ_n/Υ_x = e^{D(χ̃_n)−D(x)}` (`derivK_lip`: `|ΔD| ≲ λ²δ n^{-1/3}`; tiny), `|qSub(x) − qSub(χ̃_n)|` (see below), `ε_ρ`: `e1 = |a1|δ/(|a_n|(v−|a1|))`, `e2 = |d|/(v−|a1|) ≤ D c^{-4/3}log c·n^{-2/3}` (d is tiny, NOT n^{-2/3}), `η = |Ψ_δ|/(cτ̂)`.
 `qSub` difference: `|q_x − q_n| ≤ |N_x−N_n|/amp_x + |q_n||amp_n/amp_x − 1|`; `N_rel` + `ECsubReg` (|CsubUp'| ≤ Cb on |x−ξ*|<r0) + `|x−χ̃_n| ≤ 4λδ/κ` for the first, band clause at x and χ̃_n (`amp_ratio_le`) + `Cpre'` bound (E4) + `Rdel_*_mul_exp` for the second;
 `w/amp_x ≲ rn/log c` via `E ≤ (1−E)/A` (`exp_mul_le`), `Φ ≥ c0 c^{1/3}v^{-1/2}`, `τ ≥ c^{-2/3}log c/C`; `|q_n| ≤ kq·rn` with `kq ≲ 1/log c` the same way.
LEFT (next steps, in order): (1) `UpperA4MidIn`: the pointwise inputs of `mid_final` at `x` in terms of E-clauses: `P1 ≤ rn(1+m0+m1δ)` (compose `Rdel_le_mul_exp`, `mism_up`, `tauReg_lip`, `node_dist`), `|qSub x − qSub χ̃_n| ≤ rn(s0+s1δ)`, `|qn| ≤ kq rn`, `E1 ≤ e0+e1δ` (e from E7's `|Esm+Xi| ≤ C(c^{-1}+λ(1+|σ̂|)^{-1/2})`, err from `cellRelErr`, ε_ρ from `bridge_mid_lower`, `|ϑ−1|` from `derivK_lip`), `Gt` from `airy_sq_lower_node` × `Cpre ≥ c0` (`cpre_lower`, needs `xsplit ≤ ξ*+X`: from `mid_point`, ν0 small), `Erem ≤ …` (H3);
 (2) `UpperA4MidCmp`: far/near pointwise comparison `ĥ ≤ u` = `pos_side` + `neg_mid_pt` + cancellations + `mid_final`; `C_I ≥ C(P0)` for far, `C_buf ≥ C(P0)` for near (`R_min` from `coshm1II_lower`, `Rdel_pow4`); (3) `MidCore` (cell selection `window_cell`, far/near split at 3N/4, `A4Core`, `a4_regionI`).
 No contract change needed so far; one note: E4's `Ẽ` third term has `log c`; it is harmless only because of the lower bound τ ≳ c^{-2/3} log c (ETauReg) and the Z2 buffer; if the buffer `Z2` is ever dropped from `coshm1` the Mid comparison fails by a log c at n ≪ c.
* (run 14, late) `UpperA4MidIn` (built): `P1_bound` (`(1+ε4)R_x(1−E_x) ≤ rn(1+4(ε4+3u_R+η_A))`, from `R_x ≤ R_n e^{u_R}`, `|A_x−A_n| ≤ η_A A_n`), `qdiff_le` (`|q_x−q_n| ≤ |N_x−N_n|/amp_x + |q_n||amp_n/amp_x−1|`), `amp_ratio_close` (`|an/ax−1| ≤ 4(b1+b2+εx+εn)` from the band clause at x and node).
  So the abstract glue for `mid_final` hypotheses `P1`, `|qn−qx|`, `amp` ratio is in place; what remains in (1) is instantiating them with the concrete E-clause data (Lipschitz constants, window membership, orders).

## Run 15 (commits 0038d564, bd14cf34 on `lean-fiveu-a4`; built, guards ok, no sorry)
DONE
* `UpperA4Core` (imported after `UpperA4MidIn`): `MidCore` (shape: `∃ R, 0<ν0max ∧ ∀ P0 ok0, ∀ nmin, ∃ n0s Cb CImid, nmin ≤ n0s ∧ 2 ≤ n0s ∧ R.n0min ≤ n0s ∧ 1 ≤ Cb ∧ ∀ P over P0, R.ok P → P.n0 = n0s → Cb ≤ Cbuf → CImid ≤ CI →
  ∀ D, ∃ cmin, ∀ c ≥ cmin, ∀ d (|d| bound), ∀ x, chi1 ≤ x → x ≤ xsplit → (|a_{n0s}|+|a_{n0s+1}|)/2 ≤ κσ̂ x → ĥ ≤ u`; `nmin` is needed because the merged range has `n0min = max`), `a4_core_of_parts (Cell1Core) (LowCore) (MidCore) : A4Core`
  (mergeR of the three ranges, CIlow := max CImid CIlow(n0s), split on κσ̂ x), `a4_regionI (h4 : E4) (h7 : E7) (hm : MidCore) : A4Concl`.  So the ONLY open piece of A4 is `MidCore`.
* `UpperA4MidCmp`: `mid_wire` (scalar form: pos_side + mid_final + factor_theta ⇒ `0 ≤ U + H`; hypotheses: pos-side inputs, `E1 = e+err+ρ+|Ups/Upx-1|` bounds, `P1`, `|qn-qx|`, `|qn|`, `Gt δ² ≤ gA Ai²`, H1-H3, and `gA Ai² - amp P1 + amp qx - Erem ≤ H`), `le_of_UH`, `factor_theta`.
LEFT (`MidCore`, unchanged from run 14 plan): (1) discharge the scalar inputs of `mid_wire` from E-clauses: negative-side `gA Ai² - amp P1 + amp qx - Erem ≤ H` = `neg_mid_pt` + `cpre_mker_two_sided`/`csub_term_eq` (P1 := (1+ε)R_x(1-E_x), Erem := Cpre c^{1/3} e_I + Cs C4 c^{-1/3}/v + AM-GM term + Ẽ envelope);
  positive-side E1 pieces (e7 `Esm+Xi`, cellRelErr, bridge_mid_lower ρ, ϑ via derivK_lip); constants m0,m1,s0,s1,kq,e0,e1 via P1_bound/qdiff_le/amp_ratio_close/node_dist/tauReg_lip/Rdel_*_mul_exp; H1-H3 as order statements with C_I ≥ C(P0) (far) / C_buf ≥ C(P0) (near).
  (2) far/near split at 3N/4 (far: e8cellMid, `C'` term absorbed since |n-N|+1 ≥ N/4; near: e8cellMidNear + mid0_le_II), cell selection by `window_cell`, then `mid_core (h4 : E4) (h7 : E7) : MidCore`.

## Run 16 (commits on `lean-fiveu-a4`; ALL modules below built with `lake build`, guards where stated, no sorry; `mid_core` NOT done)
DONE (new leaf modules, imported after `UpperA4MidCmp` in `ModularBootstrap.lean`; `mid_core` NOT done)
* `UpperA4MidNegPt.neg_side`: `neg_mid_pt` + `cpre_mker_two_sided` + `csub_term_eq` in the form `gA Ai² - amp P1 + amp qx - Erem ≤ H`, `P1 = (1+ε4) Rx (1-E)`, `Erem` (def) explicit.
* `UpperA4MidOrd`: `r3` (c^{k/3} = (c^{1/3})^k), `absorb_ab`, `exp_pow_le` (`A³ L e^{-κA²L} ≤ 1+6/κ³`), `epsB`, `absorb_lam` (`K c^{-2/3}n^{-1/3} ≤ C(c^{-1/3}n^{-2/3}+c^{-1}log c)`, c ≥ c0(K,C), ALL n>0),
  `absorb_c` (`K c^{-1} ≤ C c^{-1}log c`), `absorb_n0` (`K c^{-2/3}n^{2/3} ≤ C c^{-1/3}n^{-2/3}` for n ≤ M).
* `UpperA4MidLin`: `mid_geo` (P0-level: `ξ*<χ̃_n ≤ ξ*+r`, `κσ̂(χ̃_n)=|a_n|`, `kλn^{2/3} ≤ χ̃_n-ξ* ≤ Kλn^{2/3}`, `λn^{2/3} ≤ (ν0/kTip)^{2/3}`; hyp `4(ν0/kTip)^{2/3} ≤ r`),
  `x_lin` (`T ≤ n^{2/3}`, `δ=|κσ̂x-|a_n|| ≤ 1`: `|x-χ̃_n| ≤ K1 δ n^{-2/3}`, `R(x) ≤ R(χ̃)e^u`, `R(χ̃) ≤ R(x)e^u`, `0 ≤ u ≤ min(1/3, K2 δ n^{-2/3})`).
* `UpperA4MidQ`: `mid_q` (|qx-qn| ≤ rn(3/2 kq0(8D+Cb(4ηv+3ηA)) + Cb kq0 r), |qn| ≤ Cb kq0 rn from `N_rel`+`qdiff_le`), `kq0_bound` (`c^{-1/3}(2^{2/3}v)^{1/2}e^{-A} ≤ (2/(c0√π) c^{-2/3}/τ) amp R(1-e^{-A})`; so `kq0 ≲ 1/log c` via ETauReg `τ ≥ (Kδ/Cτ) c^{-2/3}log c`).
* `UpperA4MidMono.node_mem`: `χ̃_n ≤ xsplit`; `chi1 ≤ χ̃_n` (|d| ≤ 1/100, chi1 ≤ x ≤ ξ*+1).
* `UpperA4MidArith`: `A_diff`, `R_ratio` (|Rx/Rn-1| ≤ 3u), `theta_close`, `phi_ratio` (|Φn/Φx-1| ≤ 2Ld/c0+η).
* `UpperA4MidEta`: `eta_abs` (|σ̂-τ/λ| ≤ CΨ/(cλ)), `inv_sqrt_le` ((1+|σ|)^{-1/2} ≤ κ^{1/2}P^{-1/2} when κσ ≥ P).
* `UpperA4MidData`: `Rdel_upper` (R ≤ K_R (x-ξ*), ξ*<x≤ξ*+1), `csub_lip` (CsubUp Lipschitz on [ξ*-r0, ξ*+r0]), `lip_of_deriv` (C¹, |f'| ≤ M on Icc ⇒ M-Lipschitz).
* `UpperA4MidBud` (far budget, pure real): `erem_far_core`/`erem_far` (`Erem ≤ amp·C_I Z/4` with Z the absolute buffer of `coshm1`, from `amp ≥ K c/n`, `n^{2/3} ≤ v ≤ Kv n^{2/3}`, `kt c^{-2/3}L ≤ τ ≤ Kt c^{-2/3}L`, `Cpre ≤ Cp`, `n ≤ c`, `L² ≤ 36 c^{1/3}`; explicit `C_I ≥ 4(...)/Kamp`),
  `log_sq_le`, `budget_H2` (`amp·rn·a1² ≤ Gt C_I εb/2`, Cpre cancels), `budget_H1` (`T0 ≤ K0 εb + Kp(c^{-2/3}n^{-1/3}+c^{-1}) + 1_{n≤M}Kn c^{-2/3}n^{2/3}` ⇒ `T0 ≤ C_I εb/8` for c ≥ c0, C_I ≥ 16 K0), `amp_lower` (`amp ≥ (2/3)Kc/(Kv^{1/2}KR)·c/n`), `rpow` helpers `rp_inv`, `rp_pos`.
  NB the far H3 needs ONLY the absolute buffer Z (no rn lower bound): for small n, rn ≈ R A_n is tiny (A_n=(n/c)^{2/3}log c) and only Z carries; E_a2 (τ²v^{-3/2}) is absorbed by amp·Z3 for c large.
* `UpperA4MidNearBk` (near cells): `near_Bk` (`Υ(rn(1+Cb·cl/4) - qn) ≤ R/(1+εtip) + Cb R cl` from `mid0_le_II`, `R ≥ Rmin`, `Cb ≥ 12/Rmin`, `Υ ≤ 2`; cl = c^{-1}log c), `ups_le_two` (0<Υ≤2 on [ξ*,ξ*+r], c large), `theta_bound` (`|Υ(y)/Υ(x) - 1| ≤ Kθ|x-y|`).
* `UpperA4MidBud.erem_near` (n ≥ μ³c: `Erem ≤ K_E c^{-1}log c`, explicit P0 constant `K_E`), `UpperA4MidBk.coshm1_far_eq` (`coshm1 P c k = Υ_k(χ̃_k)·(rn(1+CI·epsB c k λ) - qn + CI·Z)` for n0<k≤N; this is `mid_wire`'s `hBk` with Bk := that bracket).
* All new lemmas carry `#guard_msgs`/`#print axioms` guards `[propext, Classical.choice, Quot.sound]`; whole set built (job a4_run16_build5), no sorry.
THE PLAN FOR `mid_core` (checked at the level of orders, no hole found; everything below is P0-const unless said):
* Use `mid_wire` with `w := δ n^{-2/3}`: every linear mismatch is `≤ K w` (uR≤K2 w, ηA, ϑ via derivK_lip: |D(χ̃)-D(x)| ≤ Kλ²δ, Φ-ratio via Lipschitz of Cpre (E4 |Cpre'| ≤ C4) and `phi_ratio`, qdiff via CsubUp Lipschitz (`ecsubReg`, `lip_of_derivWithin_le`) and `mid_q`); constant mismatches `≤ K εb` (ε4=C4(c^{-1}+c^{-1/3}v^{-1}), εn, η ≤ K c^{-1/3}n^{-2/3} (eta_abs, v ≥ n^{2/3}), e2p = |d|/(v-|a1|) ≤ D c^{-1}log c, err0 = C(n^{-2}+λn^{-1/3}+c^{-1}log c) ...).
* P-DEPENDENT constants (E7's C7, E8far's C', the `λ n^{2/3}/(n-n0)` term for n<2n0) are NOT circular with C_I: `absorb_lam`/`absorb_c`/`absorb_n0` absorb them for c ≥ cmin(P) because εb contains BOTH `c^{-1/3}n^{-2/3}` and `c^{-1}log c` (the log gain); C_I only needs `C_I ≥ 8·(P0-constants)`. (Run 13's "e goes into cellRelErr-sized terms" is right but needs this log-trick.)
* H1: `s0+m0+e0(1+kq) ≤ CI εb/8`; H2: `amp·rn·a1² ≤ Gt CI εb/2` with `a1 ≤ Ka n^{-2/3}`, `amp rn ≤ K Φ_x`, `Gt = (κ_A/4)Cpre c^{1/3} g n^{2/3} v^{-1/2}`, `Φ_x = Cpre c^{1/3}2^{-1/3}√π v^{-1/2}` (Cpre cancels; needs only `n^{-2} ≤ εb`); H3 pieces: `E_a1 = Cpre c^{1/3}C4 τ v^{-5/2} ≲ amp Z1` (Cpre ≤ Cp from `cpre_upper`, amp ≥ K c/n from band clause + `R ≤ Kλn^{2/3}` [Rdel_facts: R ≤ 7 y² and y² ≲ x-ξ*]), `E_a2` (τ²v^{-3/2}) `≲ amp rn εb` (needs `amp rn ≥ K c^{1/3}n^{-1/3}` from `cpre_lower`), `E_b ≲ amp Z2`, `E_c ≲ amp Z3` (n ≤ c), `E_d1 ≲ amp Z3`, `E_d2 ≲ amp Z4`, `E_d3 = c^{-4/3}log c (1+v)^{1/2}e^{-A} ≲ amp Z2` via `exp_pow_le` with `A³L e^{-κA²L}`, A=(n/c)^{1/3}, `A_exp ≥ κ'(n/c)^{2/3}log c` (τ ≥ (Kδ/Cτ)c^{-2/3}log c).
* NEAR cells (3N/4<n≤N): `CI := P.Cbuf`, `Z := 0`, `εb := c^{-1}log c/4`; `Bk := rn(1+Cbuf εb) - qn` satisfies `Ups·Bk ≤ coshm1II(χ̃_n)` by `mid0_le_II` once `Rdel(χ̃_n) ≥ R_min` (`Rdel_lower`, χ̃_n-ξ* ≥ kλn^{2/3} ≥ const since n ≥ 3N/4 ≥ ν0c/2·3/4) and `Cbuf ≥ 12/R_min`, `Ups ≤ 2`; all errors are `≤ K c^{-1}log c` (n~c), so `Cb := max(8K.., 12/R_min, 1)`. `mid_wire`'s `hBk` is an equality definition: define `Bk := rn(1+CI εb) - qn + CI Z` and prove `hW` for it (far: `coshm1 = Ups·Bk` by `ring` after unfolding; near: inequality, valid because `hW` is monotone in Bk when `1-err ≥ 0`).
* Cell selection: `window_cell` gives n ∈ [2,N] with `AiryCell n v`; if n ≤ n0 then `v = (|a_n0|+|a_{n0+1}|)/2` and `n0+1` is also a cell (need small lemma); then split `4n ≤ 3N` (far, E8cellMid) vs near (E8cellMidNear). `cell_near` (UpperA4MidGeom): δ ≤ (5/8)κσ1(n) ≲ n^{-1/3} ≤ 1 for n ≥ 4K0g and large.
* STILL TO WRITE (in order): (1) P0-level `UpperA4MidData`: Lipschitz of Cpre (E4 deriv bound; Convex.norm_image_sub_le_of_norm_deriv_le on Icc) and CsubUp (ecsubReg), `θ` from `derivK_lip`, τ facts from ETauReg (δ/Cτ ≤ σδ ≤ Cτδ, |τ'| ≤ Cτ c^{-2/3}log c), `R ≤ Kλn^{2/3}` (R ≤ 7y², y² ≤ K(x-ξ*)); (2) the budget lemmas H1-H3 far/near (use `absorb_*`, `exp_pow_le`); (3) the shell `mid_core` (stage 0: E4/E7/ETauReg/e8cellMid/e8cellMidNear/e4b/window_const/cpre_*/ecsubReg/derivK_lip + `Rcap` with ν0max ≤ kTip(r/4)^{3/2}; stage 1: P0 consts; stage 2: n0s ≥ max(nmin, thresholds of x_lin T, cell δ ≤ 1, airy_sq_lower_node n1, 2K...), Cb, CImid; stage 3: C7, C', cmin; stage 4: pointwise), (4) `a4_regionI'`.

### Run 16 status / exact next steps
Remaining for `mid_core` (all pieces below have their arithmetic cores proved; what is left is instantiation):
1. E-part scalar lemmas (not written): `e7_n` (E7: `|Esm+Xi| ≤ C7(c^{-1}+λ(1+|σ̂|)^{-1/2}) ≤ C7(c^{-1} + κ^{1/2}λ n^{-1/3})` via `inv_sqrt_le`, v ≥ n^{2/3}); `rho` (bridge_mid_lower hyps: η := CΨ/(cλσ̂) from `eta_abs`, e1p = |a1|δ/(|a_n|(v-|a1|)) ≤ Kδ n^{-4/3}, e2p = |d|/(v-|a1|) ≤ D c^{-1}log c);
   `err` (cellRelErr C C' = C(A0 + δ n^{-2/3}) + C' c^{-1}log c/(|n-N|+1); far: |n-N|+1 ≥ N/4 ≥ ν0c/8; `λn^{2/3}/(n-n0) ≤ 2λ n^{-1/3} + 1_{n<2n0}λ(2n0)^{2/3}`).
2. `mid_pt` (pointwise, far): `e7_window_lower_sharp` (hU) + E8cellMid (hW, `Ups*Bk = coshm1` by `coshm1_far_eq`) + `bridge_mid_lower` (hPA) + `neg_side` + `x_lin`/`theta_bound`/`phi_ratio`/`R_ratio`/`A_diff`/`mid_q`/`kq0_bound`/`amp_ratio_close`/`P1_bound`/`qdiff_le` for hE, hP1, hq, hqn; `airy_sq_lower_node` (hAi, Gt := gA·g n^{2/3}/√v); `budget_H1/H2`, `erem_far`+`amp_lower` (H3, drop the rn term).
   Needs band clause at x and at the node (`node_mem` gives chi1 ≤ χ̃_n, χ̃_n ≤ xsplit), amp>0 from the band clause (Φ>0, amp≥0), `cpre_lower` (xsplit ≤ ξ*+X from ν0max), `Cpre ≤ Cp` (`cpre_upper`), τ bounds (ETauReg), `lip_of_deriv` for Cpre, `csub_lip`.
3. `mid_pt_near`: same with CI := Cbuf, Z := 0, εb := c^{-1}log c/4, `near_Bk` + `mid0_le_II` (hW), `erem_near`, `ups_le_two`, rn ≥ R_min/2 (A_n ≥ log 2 on near cells since τ ≥ kτ c^{-2/3}L and |a_n| ≥ 2.3 n^{2/3}, n ≥ 3ν0c/8), amp·rn ≥ const.
4. Cell selection: `cell_exists`/`window_cell` + `cell_gt` (n ≤ n0 ⇒ n0+1 is a cell) + `cell_near` (δ ≤ 1 for n ≥ n_δ).
5. Shell `mid_core` and `a4_regionI'`.  Quantifier plan in the Run-16 section above (n0s ≥ max(nmin, thresholds: x_lin T, airy_sq_lower_node n1, cell δ ≤ 1, `n0 ≥ ...` for uR ≤ 1/3), Cb ≥ max(1, 12/R_min, 64K0...), CImid ≥ 16K0, 4(...)/Kamp, 2KφKa²/G0, 8K...).

## Run 17 (commits on `lean-fiveu-a4`; all modules below compile, guards on headline lemmas, no sorry)
New leaf modules (imported in `ModularBootstrap.lean` after `UpperA4MidBk`):
* `UpperA4MidZ` (`zero_two_sided`, `cell_two_sided`), `UpperA4MidFarE.e_sum`, `UpperA4MidFarQ` (`amp_ratio_pt`, `P1_pt`, `q_pt`, `A_bounds`),
  `UpperA4MidFarS.far_scalar`, `UpperA4MidBodies` (`E4Body`, `ETauBody`), `UpperA4MidSmall` (`t_small`, `E_small`).
* `UpperA4MidFarGeo`: `mid_geo_all` (P0-level geometry bundle `MidGeoConcl P0 r`, `CpreLowerAt`).
* `UpperA4MidFarPt.far_point`: scalar far-cell comparison `0 <= U + H` from evaluated clauses (61 hypotheses); also used for NEAR cells (C' := 0, Nf := n + nu c, Z := 4 KE cl/(Kamp CI')).
* `UpperA4MidFarR`: `rho_scalar` (eta, e1p, e2p bounds), `e7_n`.
* `UpperA4MidFarCell.far_cell`: P0-level `nmin CIfar`; for P over P0 (CIfar <= CI, nmin <= n0), every C7 C' D: exists cmin, E4Body/E7Body/E8cellMid/ETauBody at (c,d) imply `hhat <= u` on far cells (4n <= 3N).
* `UpperA4MidNearPt` (`epsB_near`, `errN_small`), `UpperA4MidNearCell` (`Mid0Stmt`, `mid0_stmt`, `near_cell`: `3N < 4n`; needs `Km nu0 <= Kdelta`, `Cbn <= Cbuf`; CI' := Cbuf/(4 M0), buffer via `mid0_le_II`, `erem_near`).
* `UpperA4MidFinal`: `cell_exists_ge`, `mid_core (h4 : E4) (h7 : E7) : MidCore`, `a4_regionI' (h4 : E4) (h7 : E7) : A4Concl`.
Quantifier shape of `mid_core`: R = merge(E4,E7,ETau,E8cellMid,E8cellMidNear ranges, Rcap = <min(cap,1,nus,kTip/10), Km, 0, 0>); P0 stage: far_cell/near_cell give (nF,CIfar),(nN,Cbn);
n0s = max(nmin,2,n0min's,ceil nF,ceil nN), Cb = max 1 Cbn, CImid = CIfar.
