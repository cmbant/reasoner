> Status: done; proof route retained for reference. Declarations are in `THEOREM_MAP.md` (`FiveTerm/UpperA5*`); the current state is in `../FIVEW_DESIGN.md` (U11). The skeleton `UpperA5Skeleton.lean` and the statements `E0`-`E10` it was checked against are all proved; this note is the prototype that fixed their shape.

# A5 prototype: `c14_vacuum` from `E3, E4, E4b, E4c, E6-E9` (+ `E10`)

Branch `lean-fiveu-e4`, commits `475d9ef5`, `b59e2cde`; Lean skeleton
`FormalResearch/ModularBootstrap/FiveTerm/UpperA5Skeleton.lean` (builds, guards `[propext, Classical.choice, Quot.sound]`);
numerical checks `/home/user/scratch/codex/a5_checks.py`.  TeX: `constant_term_slit_strip.tex` Lemma C14 (lines 1201-1300),
`cts:design` (841-847), `cts:regI-vdC` (926-1000).  Statements: `UpperEstimates.lean` (`E0..E9`), `UpperMainInputs.c14_vacuum`.

## 0. Verdicts (details in section 3)

1. **`CsubUp` (question (a))**: A5 itself needs *no* precision on `CsubUp` beyond `|CsubUp| ≤ C` (and `C^1` for `E4`'s own proof):
   `E4` uses the *same defined function* `CsubUp` as the heights `qSub`, so the cancellation is literal
   (`qSub_mul_combAmp`: `qSub * combAmp = CsubUp c^{-1/3} (2^{2/3}v)^{1/2} e^{-2^{2/3}τ_reg v}` exactly the comparator of `E4b` line 4;
   the cost is `∫ D_c |CsubUp| c^{-1/3} C/v dv = O(c^{-4/3} log c)`).  But the *proof of `E4`* must show the secant coefficient equals `CsubUp`
   to `O(δ + c^{-1})` (this is what the third `Ẽ`-term `c^{-4/3}log c (1+v)^{1/2}e^{-Xτ}` encodes).  **`O(λ) = O(c^{-2/3})` is NOT enough**: it leaves
   `c^{-1/3}·c^{-2/3}·v^{1/2}e^{-Xτ}` which integrates to `c^{-2} τ^{-3/2} ≍ c^{-1}(log c)^{-3/2} ≫ c^{-4/3}log c` (loses `c^{1/3}`).
   The Lean coarse bound `csub_secant_close` (linear in `M = ‖Φ̃‖ ≍ λ`) therefore does not suffice; the cross-term
   (Hermitian) refinement `upperCfu_cross_term` (nodes `-â, -σ²` kill `q(q+a)W_×`) is required, as in the TeX.
2. **`B1` (question (a))**: `λ = (k_tip c')^{-2/3} ≍ c'^{-2/3}`, so `M = O(λ)` is *already* `O(c'^{-2/3})`.  Issue 3 of `e4_statement_issues.md`
   ("`M = O(λ)` gives `c^{-1/3}`") conflates `λ` with `c^{-1/3}`.  The only real obstruction to `|B1|+|∂B1| ≤ C c^{-2/3}` is `ε_ψ`
   (`E0 (ii)` closeness on the complex disc, issue 1).  A5 needs far less: `|B1(a(x))| ≤ C c^{-1/3} log c` (boundary term at `v = 1` of the
   integration by parts of `E_odd`) and `|B1| + |∂_a B1| ≤ C log c` (bulk).  With `E0` as stated (`ε_ψ = O(1)`) only `O(1)` is provable: **not enough**.
   Adding `‖Ψ_c^δ - Ψ_c^0‖ ≤ Cδ` to `E0 (ii)` gives `c^{-2/3}`.
3. **`x_split` cancellation (b)**: `tip_match` has error `O(c^{-1}(λS)^{1/2})`; at `S = σ_split` this is `O(c^{-1})`, *bigger than the target*
   (the divergent terms `S^{-3/2}, S^{-1/2}` are themselves `O(c^{-1})` there).  It must be used only as the statement `Fp ∫ b_0 (y^{-4}-1) dy = 0`
   (Hadamard limit `S ↓ 0` of the combined finite part, cutoff independent at fixed `c', δ`), as in TeX line 1169, never evaluated at `σ_split`.
   Everything else of (b) is an exact identity (now in Lean: `tip_exponent_eq`).
4. **Window clauses (c)**: `E4`'s `Ẽ` bounds are exactly integrable to `O(c^{-4/3})` (first term gives `c^{-4/3}` with no log to spare).
   The extra IBP boundary terms `F(P_0) = O(c^{-1}e^{-c Im φ(P_0)})`, `Im φ(P_0) ≥ c(s_1) > 0`, are harmless (`≤ c^{-1/2}e^{-c/C} ≤ c^{-3/2}`,
   inside the `c^{-3/2}` floor of the lobe clause and `c^{-1}` floor of the `v > -1` clause) *provided* the bound is uniform in `x`.
5. **`E10` (d)**: needs a holomorphic bounded extension `A` of `G_geo^full(x(u))` to the *fixed-size* disc `|u| < κ τ_0/(2λ)` (both signs of `u`),
   plus its two-term jet (constants verified).  Also missing (small): `τ_reg` two-sided bound and derivatives; `E4c`/`E4b` for `v < 2`; `E8` first sample;
   `E4` band clause in the *unshifted* variable is *not* needed provided the `B0ev` clause keeps `O(δ + c^{-1})` (tight).  Full list in section 4.

## 1. Scales (all used below)

`λ = (k_tip c')^{-2/3} ≍ c'^{-2/3}`, `δ = K_δ c'^{-1}log c'`, `N = ⌊ν_0 c'⌋`, `S = κσ̂(x_split) = |a_N| ≍ (ν_0 c')^{2/3}`
(`τ̂(χ̃_N) = λ s_Ai(N)`, `θ(1) = 1`), `τ_max ≍ τ_reg ≍ c'^{1/3}δ ≍ λ log c'`, `D_c(v) = e^{-c'L}V (dt/dv)/(FcVir)` `= O(c'^{-1})`
with `∂_v D_c = O(c'^{-1}λ)`, `L_c = D_c C_pre c'^{1/3} = O(c'^{-2/3})`, `dx/dv = λ/(κ τ̂'(x))`, `da/dv ≍ -Kλ/κ`, `FcVir = FcConst c'^{5/6}` (Lean `FcVir_eq`).
Target budget `c'^{-4/3} log c'`; the *leading* terms are `c'^{-1/3}`, so all `c'^{-1}`-relative factors in the window must be handled as
"frozen constant times `∫ W G = O(c'^{-1/3})`" (`tipShared_d`), not pointwise.

## 2. Step-by-step derivation

Notation: `u = envProfile c (h0Vir P c d)`, `ĥ = hankelTransform srcVir.w u`, `V = Vker c`, `a = t(x_-)`, `b = t(x_split)`, `x_- = ξ_* - r_*`.
`T := (-gVac/π)/FcVir`.  `[✓]` clause suffices as stated, `[✗]` too weak/mis-shaped (fix in section 4), `[L]` proved in the skeleton.

**S0 bridge** `-gVac/π = ∫_{Ioi 0}(u - ĥ)V` `[L: neg_gVac_div_pi]`.  Needs `IntegrableOn (uV), (ĥV)` on `Ioi 0`: from `E5` (`|u|+|ĥ| ≤ C(c)e^{-cL-2πx}` against `V ≍ e^{cL}`).
Then `Ioi 0 = Ioc 0 a ∪ Ioc a b ∪ Ioi b` `[L: integral_Ioi_split3]`.  The partition of `E9`/`E4,E7`/`E3,E6` matches exactly (`a = c/3 (ξ_*-r_*)²`, `b = c/3 x_split²`).

**S1 normalisation** `FcVir = FcConst · c^{5/6}` `[L: FcVir_eq, FcVir_pos]`.  Hence `E3`'s `C c^{-4/3} FcVir` is `O(c^{-4/3})` and `E9`'s `C e^{-c/C}` is `≤ (6C^4/FcConst) c^{-4/3}` `[L: lobe_over_Fc]`.

**S2 lobe** `|∫_{Ioc 0 a}(u-ĥ)V| ≤ ∫(|u|+|ĥ|)|V|` `[✓ E9]`.

**S3 band, transform** `|∫_{Ici b} ĥ V| ≤ C c^{-4/3}FcVir` `[✓ E3]` (signed band integral exported, as designed; the pointwise `θ`-bound is not used).

**S4 band, comb** `(1/FcVir)∫_{Ici b} uV = c^{-1/3}(α_C/c_*) ∫_{y_s}^1 W_slit|F_δ(iy)|(1+ε_tip+R_δ)dy/y² + O(c^{-4/3}log c)`.
Uses `E6` second line (`|E| ≤ C' c^{-1}log c`, `C' = C'(C_I,C_buf)` from `UniformEstBuf` is fine: `CV` is chosen after `P`), `coshm1II (1+ε_tip) = R_δ + (1+ε_tip)C_buf R_δ c^{-1}log c`
(`E6`'s bracket `1 + coshm1II - cos(2πM_c+π/2)` has mean `1 + coshm1II` ✓ consistent with TeX `cosh(2πη_II) - cos`), Cardy `cardyV_asymptotic_real` (value only; derivative not needed on the band
since `r_c = O(1/c)` multiplies an `O(c^{-1/3})` integral), and **one IBP in `cos(2πM_c + π/2)`** with `E1` weighted bounds
(`M_c' ≍ c(1+x)`, `|M_c''| ≤ Cc`, `x ≥ x_split`) `[✓ E1, E6]`; the boundary term at `x_split` is `c^{-1/3}/c = c^{-4/3}` (TeX `E_osc`, `E_mac`).
Constants: numerically verified (`a5_checks.py` (3)) that `(1/FcVir)∫ combAmp·mean·V e^{-cL}dt` has density constant exactly `c^{-1/3}α_C/c_*`
(`combAmp` carries no `C_*`; `FcVir` does; `W_slit` absorbs `(1-e^{-4πx})²√x/((1-y²)√(1+6y²+y⁴))`, `dx = 4√2 y dy/(π(1-y²)√(1+6y²+y⁴))`).

**S5 window, comb** (`x ∈ [x_-, x_split]`): `(1/FcVir)∫ uV = ∫ κ W_tip G^full (1+h-factors) e^{E_win} dσ̂`, from `E7` and Cardy:
`V e^{-cL}dt = (1-e^{-4πx})²(1+r_c)/(2π√(cx/3))·(2/3)c x dx`, `dx = λ dσ̂/τ̂'` (`G_geo` has `1/τ'`; `τ'/τ̂' - 1 = -c^{-1}Ψ'/(1+c^{-1}Ψ')` is an `O_{C^1}(c^{-1})` factor).
Window Cardy ratio: `r_c` and `r_c'` are `O(1/c)` by `cardyComplexExpansion` (Cauchy bounds `‖iteratedDeriv n cardyErrC‖ ≤ C_n/c'` on compacts of `(0,∞)`; the window lies in one) `[✓ available; not an E_i]`.
 * (5a) `exp(E_win) → 1 + E_win`: `∫|W||E_win|² = O(c^{-2} + λ²)` from `E7`'s pointwise `|E_win| ≤ C(c^{-1} + λ(1+|σ̂|)^{-1/2})` and `E8 (i)` `[✓]` (`λ² = c^{-4/3}`: exactly the budget).
 * (5b) constant part `E_sm(ξ_*) + Ξ(ξ_*) = O(c^{-1})` times `∫κ W G^full = O(c^{-1/3})` `[✓ E7, E8 (ii),(v): |∫W| ≲ c^{-1/3}` from `Σ Π_n ≲ c^{-1/3}` via `E8 (iii)` and `E1` heights `η_k² ≤ Cλk^{2/3}`, `n ≤ n_0` clause`]`.
 * (5c) `|E_sm(x) - E_sm(ξ_*)| ≤ C c^{-1}|x-ξ_*|`, `E7`'s `C^1` clause `[✓]`; `∫|W||Ξ(x)-Ξ(ξ_*)| ≤ C c^{-4/3}log c` `[✓ E7 last line]`.
 * (5d) the other `O_{C^1}(c^{-1})` factors `h`: `dσ/dσ̂ - 1 = -c^{-1}γ_δ + O(c^{-5/3}|σ̂|)` (`E0 (ii)`: `|Ψ''| ≤ C` by Cauchy; `E0 (iii)`), Cardy `r_c` (above): `tipShared_d` with `η = c^{-1}`, `M_1 = Cc^{-1/3}`, `A ≤ Cc^{1/3}` `[✓ proved, hypotheses: |G^full - 1| ≤ Cλ(1+|σ̂|) from E10]`.
 * (5e) `Wtip-local` with `A = G^full(x(u))`: `∫ A (W - f_*) = Σ_{k ≤ N} A(a_k) W(a_k)/Ai'(a_k)² + O(M N^{-4/3}log N)` `[E8 (iv), needs E10 ✗]`.  Endpoint adjustment `-R_N → a_N` costs `O(N^{-4/3})`, `R_N → κσ_-` exponentially small (`E8 (i)`).
   `x_split` is exactly at `u = a_N` (`κσ̂(x_split) = |a_N|`).
 * (5f) first sample `W(a_1;d)/Ai'(a_1)² = -d R_1` (`airyWindowProd_at_airyZero_le`, `f = 1`), `R_1 = 1 + O(λ + c^{-1}log c)` and `Π_n(d) = Π_n(0)(1 - d/|a_n-a_1|)`, `n ≥ 2`
   (`airyWindowProd_at_airyZero_gt`: only the factor `(u-(a_1-d))/(u-a_1)²` depends on `d`; `uSite`, `epsU` are `d`-free) `[Π_n(d): ✓ derivable; R_1 bound: ✗ not in E8]`.
 Result: window comb `= -d + Σ_{n=2}^{N}G^full(χ'_n)Π_n(0) + ∫κ f_*(G_geo + H_tip)dσ̂ + O(c^{-4/3}log c)` (`H_tip = -G_geo(|a_1|λ/κ)∂_y𝒦`).

**S6 comb sum → integral** `Σ_{n=2}^{N}G^full Π_n(0) = ∫_0^S(F_1 - F_2)dv + O(c^{-4/3}log c)`.
`E8 (iii)` (relative error `n^{-2} + λn^{-1/3} + c^{-1}log c + λ1_{n ≤ 2n_0}` times main term `n^{-4/3}coshm1`, `coshm1 ≤ Cλn^{2/3}`: sums to `λ²log c + c^{-1}log c·λN^{1/3} + λ²n_0^{1/3} ≲ c^{-4/3}log c` `[✓]`);
`n ≤ n_0`: `Σ ≤ C'c^{-1/3}δ` `[✓ E8 line 4, exactly the shape needed]`;
`coshm1(n) = Υ_n[R(1-e^{-Xτ}) - q_sub + buffers]`; `Υ_n` cancels `1/(|a_n|-|a_1|)` and `e^{-(|a_1|λ/κ)∂_y𝒦}` of `G^full` `[L: upsilon_cancel]`, giving `v'(n)(F_1 - F_2)(v_n)`
with `F_1 = D_c·combAmp·R_δ·(1-e^{-Xτ})` (`E4` band clause turns this into `D_c C_pre c^{1/3}M`: `Cpre_mul_Mker` `[L]`; relative error `c^{-1} + c^{-1/3}v^{-1}`, integrates with `min(1,τv)` to `c^{-1}τ_max^{1/2}` `[✓ E4]`)
and `F_2 = D_c CsubUp c^{-1/3}X^{1/2}e^{-τX}` (`qSub_mul_combAmp` `[L]`).  Midpoint rule: `F_1, F_2` on `p ≥ 1` need `C^2` in `p` (TeX: second derivative `O(c^{-2/3}τ_max p^{-2})`, `O(c^{-4/3}p^{-2})`).
**Shape warning**: with `C_pre` inside `F_1` this needs `C_pre''`, `CsubUp''` bounded, but `E4` gives `C^1`, `|C_pre'| ≤ C` only (and nothing about `CsubUp`).  Recommended fix *without changing `E4`*:
run the midpoint rule on the explicit function `D_c·combAmp·R_δ(1-e^{-Xτ})` (smooth in `x` with `E1`-controlled `χ̃`), and on `F_2` use `CsubUp` smoothness, which is a property of the limit amplitude `B0`
(`CsubUp ∈ C^2`, bounded: add to `E0`-type clauses, easy from `ampB0_smooth`).  With `C^1` only the midpoint error is `Σ_p |f'|` and loses one `log c` (`c^{-4/3}log²c`).
Needs `τ_reg` regularity (✗, item 5 of section 4): `|∂_v^jτ_v| ≤ Cλ^jτ_max`, `C^{-1}τ_max ≤ τ_v ≤ Cτ_max`.

**S7 window, transform** (`E4` identity `-ĥe^{cL} = C_pre c^{1/3}I_half + CsubUp c^{-1/3}J_{3/2} + E_odd + Ẽ`, all against `D_c dv`):
 * (7a) `∫D_c|Ẽ|`: `v > -1`: `c^{-1}[c^{-2/3}S^{1/2} + c^{-1}S + c^{-4/3}log c ∫v^{1/2}e^{-Xτ}] = c^{-4/3} + c^{-4/3} + c^{-4/3}(log c)^{-1/2}`
   (the third needs `τ_reg ≥ τ_max/C` ✗); lobe `v ≤ -1`: `c^{-1}(c^{-2/3}+c^{-3/2}S) ≪ c^{-4/3}` `[✓ E4]`.
 * (7b) `E_odd`: `∫D_c 4π√(2π/3x)B1 Ai(-v)Ai'(-v)1_{v ≥ 1}dv`, `Ai(-v)Ai'(-v) = -½ d/dv Ai(-v)²`: boundary `D_c B1 Ai(-1)² = O(c^{-1}|B1|)` and bulk `c^{-1}λ(|B1|+|B1'|)∫_1^S v^{-1/2} = c^{-4/3}(|B1|+|B1'|)`.  **Minimal `B1`: `|B1| ≲ c^{-1/3}log c`, `|B1|+|B1'| ≲ log c`** (E4's `c^{-2/3}` is more than needed).
 * (7c) `J_{3/2}`: `D_c CsubUp c^{-1/3}(J - comparator)`, `|J - comp| ≤ C/v` (`v ≥ 1`), `|J| ≤ C` (`|v| ≤ 4`): `c^{-4/3}log S` `[✓ E4b; lobe decay of J32 for v ≤ -1: ✗ trivial add]`.
 * (7d) leading: `L_c I_half(-v,τ_v)`, `I_half(-v) - 1_{v>0}√π X^{-1/2}e^{-τX} = ∂_vP`, `P = -(√π/2^{2/3})Pprim` (Lean: `ihalf_integral_sub_main_eq_pprim`, `hasDerivAt_pprim` in `τ`).
   `∫L_c ∂_vP(v,τ_v) = [L_c P] - ∫L_c'P - ∫L_cτ_v'∂_τP` with `|P| ≤ C/v`, `|∂_τP| ≤ Cv^{-1/2}` (`E4c`, `v ≥ 2`): `c^{-2/3}(S^{-1} + λlog S + λτ_maxS^{1/2}) = O(c^{-4/3}log c)` `[✓ E4c for v ≥ 2; ✗ for v < 2: bounded on `|v| ≤ 2` and exponentially small on the lobe, not stated]`.
 * (7e) algebra `M + √πX^{-1/2}e^{-τX} = √πX^{-1/2}` `[L: Mker_add_main]`.
 Integrated bookkeeping (all `F_1, F_2` cancel exactly; remaining main term is the single integral `∫L_c g`, `g = √πX^{-1/2}`) `[L: window_hat_decomp]`.

**S8 surviving smooth integral** `∫_0^S L_c g dv = (c^{-1/3}/c_*)α_C∫(1-y²)q(y)dy/y² + O(c^{-4/3}log c)`.
**Pointwise use of `E4`'s band clause is NOT enough here**: its error `c^{-1/3}v^{-1}` integrates (`L_c g ≍ c^{-2/3}v^{-1/2}`) to `c^{-1}`.  The TeX uses instead the `B0ev` clause
(`C_pre = 2√(2/(3x))B_{0,ev}(-a;a)(1+O(δ+c^{-1}))`, error `c^{-1/3}(δ+c^{-1}) = c^{-4/3}log c`: **this `O(δ+c^{-1})` is tight**; `E4` has it `[✓]`), the *exact* saddle identity
`2√(2π/(3x))B0raw(s_*;a)/s_* = 8(1-y²)/(y(1+y²)²W_slit(y))` (Lean `band_identity`, unshifted `a = a(x) = -Kτ(x)`), and the change of variable `v → v' = κτ(x)/λ` (`v - v' = κΨ/(cλ) = O(c^{-1/3})`, endpoint error `c^{-4/3}`).
Replacing `q(1-y²)` by `W|F_δ|(D_δ-1)` costs `O(c^{-1/3}δ)` `[TeX, E0 (iii)/C10 (3)]`.

**S9 `f_*` tail and counterterms** (TeX (b)): `∫_{-∞}^U v f_*(-v)dv = Ai'(-U)² + UAi(-U)² + |a_1|∫_{-∞}^U f_*(-v)dv`, `Ai'^2+UAi² = U^{1/2}/π + O(U^{-1})` (Lean `AiryEnergyAsym`), `∫_ℝ f_* = 0` (check `Upper/Window/Quadrature.lean`/`airyLinearMoment` route),
`F_{reg,1}, F_{reg,2}` primitives and IBP on `[ε, σ_split]`, `σ̂ → σ` (`ctu:tip-kernel (3)`).  Outputs `B_tip^win(S)` with counterterms `-(|a_1|/(3πκ^{3/2}))S^{-3/2}` and `-(c_Smλ + g_1^{geo}|a_1|λ/κ)S^{-1/2}/(π√κ)`.
Identifications needed (now settled): `H_tip(ξ_*) = c_Smλ` with `c_Sm = -7π|a_1|/(15√2 κ)` follows from `tip_exponent_eq` `[L]` and `slit_sq_tau` (`1/τ - Y/y² → b = 7π/(15√2)`); `g_1^{geo} = -4π/(15√2)` for the Lean `G_geo` is numerically confirmed (`a5_checks.py` (2); not in Lean).

**S10 combination with the band (TeX (c))**: `B_tip^win(S)` is the finite part of `(A/2)∫_0^S G_geo ε_tip σ^{-3/2}dσ` (`H_tip = G_geo(ε_tip - |a_1|/(κσ))` by `tip_exponent_eq` `[L]`); combined tip integral `(3|a_1|/16c')Fp∫_0^1 b_δ(y)(y^{-4}-1)dy`
(`b_δ = W_slit|F_δ(iy)|`); `Fp(b_0) = 0` is `tip_match` in the Hadamard limit `[✓ as noted in 0.3]`; `b_δ - b_0 = O_{C^4}(δ)` costs `c^{-1}δ`; then `-α_C + α_C∫_0^1[W|F_δ|D_δ - 1]dy/y² = 𝖡[F_δ]` is `cts:Jpf`
(`combJ`'s `max(|F|,|F+KF(e^{-iψ})|) = |F|D_δ` by the equality criterion / `OuterDatum`).  The sum "window + band" is `x_split`-independent at fixed `c', δ`.  This is the one genuinely long real-analysis block (est. 0.8-1.5k lines).

**S11 assembly** `[L: c14_assembly]`: five named hypotheses (lobe, band transform, band comb, window `= -d + (c^{-1/3}/c_*)W_win`, `W_win + M_band = 𝖡[F_δ]`) give `c14_vacuum` with `CV = (sum of the five error constants)`,
independent of `D` since `E3, E4, E6, E7, E8, E9` have `C` before `D` and `|d|λ ≤ Dc^{-2}log c ≤ c^{-4/3}`.

## 3. Answers to (a)-(d)

**(a)** See 0.1, 0.2 and S6/S7/S8.  Summary of required precisions (all `[tight]` unless noted):
`CsubUp`: boundedness only for A5; `O(δ + c^{-1})` (secant coefficient, internal to `E4`) tight, `O(λ)` insufficient by `c^{1/3}`.
`C_pre`: `B0ev` clause `O(δ + c^{-1})` tight (S8); band clause as stated is fine for `F_1`, not for the surviving integral.
`B1`: `O(c^{-1/3}log c)` (value) and `O(log c)` (derivative) suffice; `c^{-2/3}` is attainable once `ε_ψ ≲ δ`; `E0 (ii)` as stated gives only `O(1)`.

**(b)** `x_split` cancellation is an exact finite-part identity; `tip_match` supplies `Fp(b_0) = 0`.  Pitfall: evaluating `tip_match` at `σ_split` leaves `O(c^{-1})`.  New Lean exact input (`tip_exponent_eq`): the exponent in `E7` is `ε_tip(x) - |a_1|λ/(κ τ(x))`; verified `E7`'s tip factor against `epsTip` (they are the same function up to the Hadamard counterterm).

**(c)** `Ẽ` (`v > -1`) and lobe bounds suffice (S7a); IBP boundary terms `F(P_0)` harmless (0.4); `E4b`/`E4c` suffice for `v ≥ 2` only; the lobe and `|v| ≤ 2` ranges of `I_half`, `J32`, `Pprim`, `∂_τPprim` are not covered (trivial add, section 4).

**(d)** `E10` and the list in section 4.

## 4. Corrected / added statements (with TeX justification)

Priority: (1)-(4) are blockers for A5; (5)-(9) are small.

1. **`E0 (ii)'` (phase closeness; also unblocks `B1`, BC, `csub_secant_close`).**  Add to `E0 (ii)`: with `ψ̃(a) = -K Ψ_c(-a/K)` (`K = 2^{2/3}β_tip`, `UpperPsiTilde`) and `ψ_0 = virPsi 0`:
   `∀ a ∈ ball 0 (Kτ_0), ‖ψ̃(a) - ψ_0(a)‖ ≤ Cδ`.  Justification: TeX line 971 (`ψ^up_δ - ψ_0 = (arctan y - arctan((1-δ)y))/(2s_*)`, an explicit holomorphic function of size `Cδ`); `psiUp_spec` proves it on `a < 0`; the identity theorem extends it.
2. **`E10` (holomorphic tip factor).**  `∃ τ_0 > 0, C ≥ 1` and for the ranges (`ν0max` shrunk so that `|a_{N+1}| < κτ_0/(2λ)`): `∃ A : ℂ → ℂ`,
   `DifferentiableOn ℂ A (ball 0 (κτ_0/(2λ)))`, `∀ u ∈ ball, ‖A u‖ ≤ C`, `∀ x ∈ [x_-, x_split], A(-κσ̂(x)) = Ggeo P0 c x · exp(-(|a_1|λ/κ)·deriv (langerK x ·) ξ_*)`, and the jet
   `‖A u - 1 - λ(c_Sm' - g_1^{geo}u/κ)‖ ≤ Cλ²(1+|u|²)` with `c_Sm' = -7π|a_1|/(15√2κ)`, `|g_1^{geo} + 4π/(15√2)| ≤ Cδ` (the jet follows from Cauchy bounds once the identification is proved; `tip_exponent_eq` and
   `slit_sq_tau` give the `c_Sm` part).  It is the same analytic-continuation fact as `E0 (ii)`: `F_even^exact = exp(L_ev(-τg(τ)²))`, `L_ev` the even part of the analytic `log F_δ`, `y² = τg(τ)²`; `K_s(x)`, `∂_y𝒦` via removable diagonal; inverse of `τ̂` by the inverse function theorem on `τ + c^{-1}Ψ_c(τ)`.
   Needed because `E8 (iv)` takes `A` holomorphic on a ball of radius `> R_N` (`R_N ≈ κ(ν_0 c')^{2/3}`, i.e. `|τ| ≲ ν_0^{2/3}`), so `ν_0` small is the TeX's "take `ν_0` small enough that the disc lies inside the chart".
3. **`τ_reg` control (add to `E1` or `E0`).**  For `x ∈ [x_-, x_split]`: `δ/C ≤ sigmaDelta δ (aOfX x) ≤ Cδ` (so `C^{-1}c^{-2/3}log c ≤ tauReg ≤ Cc^{-2/3}log c`) and `x ↦ tauReg P0 c (aOfX x)` is `C²` with
   `|∂_x^j tauReg| ≤ Cc^{-2/3}log c`, `j = 1,2` (then `|∂_v^jτ_v| ≤ Cλ^jτ_max`).  Needed in (7a) (lower bound), (7d) (`τ_v'`), S6 (midpoint).  Today `sigmaDelta` is an `sInf` with no stated regularity; upper bound `σ ≤ δ/m_σ` exists inside `E4`'s proof, the lower bound is not exported.
4. **`E4c` and `E4b` on all of `ℝ` (lobe and `|v| ≤ 2`).**  `E4c`: `∀ v, τ ∈ (0,1]`: `|Pprim v τ| ≤ C(1+v_+)^{-1}`, `|∂_τ Pprim v τ| ≤ C(1+v_+)^{-1/2}`, and for `v ≤ -1` both `≤ Ce^{-|v|^{3/2}/C}`.
   `E4b`: add `∀ v ≤ -1: |Ihalf(-v,τ)| + |J32 v τ| ≤ Ce^{-|v|^{3/2}/C}` (elementary from `Ai(t) ≤ Ce^{-(2/3)t^{3/2}}`, `t ≥ 0`; TeX "decay exponentially on the lobe").  Also the `v`-derivative form of the primitive identity
   (`∂_vPprim = -(2^{2/3}/√π)(Ihalf(-v,τ) - 1_{v>0}√π(2^{2/3}v)^{-1/2}e^{-2^{2/3}τv})`, `v ≠ 0`, `Pprim` continuous at `0`) or an explicit pointer to `ihalf_integral_sub_main_eq_pprim` for the integrated form (valid for `S ≥ 0` only today).
5. **`E4`: `B1` accuracy.**  Keep `|B1| + |∂B1| ≤ Cc^{-2/3}` if `E0 (ii)'` is added; otherwise relax to the TeX general form `C(c^{-2/3} + δ)` with `δ·1_{|v|<1}` in the `Ẽ` bound (`regI-vdC-gen`): A5 only needs `c^{-1/3}log c`.  No change to the shape of `E_odd`.
6. **`CsubUp` regularity.**  Add (to `E0`/`E4`): `CsubUp ∈ C²([x_-, x_split])` with `|CsubUp| + |CsubUp'| + |CsubUp''| ≤ C` (property of `B0`/`ampB0`, `B0ev_eq_evenPart`); needed only for `F_2` in the midpoint rule and for `L_c'`-type bounds.  Optional strengthening of `E4`: `ContDiff ℝ 2 Cpre`, `|Cpre''| ≤ C` (avoidable by the explicit route in S6).
7. **`E8 (vi)` first sample.**  `|Wtip P c d (airyZero 1)/airyAi'(airyZero 1)^2 + d| ≤ C|d|(λ + c^{-1}log c)` (TeX Lemma V: `Π_1 = -dR_1`, `R_1 = 1 + O(λ + c^{-1}log c)` since `u_k = a_k` for `k ≤ N` and `ε_{k,u}² ≲ η_k²k^{-2/3} ≲ λ`, sum `λΣk^{-4/3}`).  Cannot be extracted from `E8 (ii)`+`(iv)`+`(v)` (differences of `O(c^{-1/3})` tails).
8. **No change** to `E3, E6, E7, E9`, `E1` (A5 uses its weighted `M_c` bounds, `χ̃` jets, height bounds), `E4`'s `Ẽ` clauses and band clause, `E4b` lines 1-6.  `E2` is not used by A5.
9. **Usage notes** (no statement change): apply `tip_match` only as `Fp(b_0) = 0`; take `ν_0max`, `r_*` small once for all of `E1, E4, E7, E8, E9, E10`; `Cardy`: need `cardyComplexExpansion` (derivative of the relative error) not only `cardyV_asymptotic_real`, in the window.

## 5. What the Lean skeleton proves (`UpperA5Skeleton.lean`)

`qSub_mul_combAmp`, `Mker_add_main`, `Cpre_mul_Mker`, `upsilon_cancel` (shape of heights vs `E4`, `E4b`); `deriv_langerK_xiStar`, `sinh_tip_identity`, `tip_exponent_eq` (tip factor of `E7` = `ε_tip - |a_1|λ/(κτ)`, exact);
`FcVir_eq`, `FcVir_pos`, `lobe_over_Fc`; `neg_gVac_div_pi`, `integral_Ioi_split3`; `window_hat_decomp` (integral bookkeeping of the `F_1, F_2` cancellation);
`c14_assembly` (final triangle inequality in the exact shape of `UpperMainInputs.c14_vacuum` with the five named intermediate hypotheses; none restates the conclusion).
Not encoded (would be real work, not shape checks): S4 (oscillatory IBP), S5 (window comb), S6 (midpoint), S7 (`P` IBP), S8-S10 (finite parts).  No `sorry`, no axioms.

## 6. Numerics (`a5_checks.py`)

(1) `∂_y𝒦(x,ξ_*) = 1/τ - (π/(2√2))(y^{-2} - y²)` to 30 digits; (2) `(G_geo - 1)/τ → -4π/(15√2) = -0.592384…` (`-0.592449` at `r = 10^{-5}`) with `|F_*(iy)| = (1-y²)/W_slit(y)`, `K_s` from `langerK`; (3) band density constant `(2√2/π²)(π/2√2)^{3/2}κ^{-1/2}k_tip^{-1/3} = 3β/(4√2π) = α_C/c_*` (ratio `1.0` to machine precision).
