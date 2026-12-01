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
