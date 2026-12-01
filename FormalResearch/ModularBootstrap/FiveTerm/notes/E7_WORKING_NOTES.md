# FIVE-U E7 plan (Lemma C13 (1), `cts:sh-langer`): worktree reasoner-fiveu-e1, branch `lean-fiveu-e7`, files `FiveTerm/UpperE7*.lean`

Statement: `def E7` (`UpperEstimates.lean` l.365-396).  Window `I = [x_-, x_split]`, `x_- = ξ_* - r_*`, `N = N_split`, `s = σ̂(x)`,
`u = -κ s`, `Wtip = airyWindowProd 1 (a_1-d) uSite epsU`.

## 0. Status of this run (commits on `lean-fiveu-e7`, not pushed)
| step | module | content | status |
|---|---|---|---|
| E7.0 | `UpperE7Shell` | `E7Body`, `e7_iff`, `e7Body_of_log_ratio` | DONE (built, guard ok) |
| E7.1 | `UpperE7Sites` | `uSite_eq_chart` (`u_k = -κσ̂(χ̃_k)`, 2≤k≤2N), `u1_eq_chart` (`a_1-d = -κσ̂(χ'_1)`), `Sfun_eq_of_le` | DONE (built, guard ok) |
| E7.2a | `UpperE7Chart` | `firstFac`, `uProf_eq_all` (`B_D = t·r`, `u = Re Ee · t · r` for every real x, incl. x ≤ χ'_1) | DONE (built, guard ok) |
| E7.2b-E7.10 | below | everything else (E7.2b: `σ̂` strictly increasing on I incl. lobe, `Tred` continuity/positivity) | planned |

## 0b. Run 2 (commits 30e50523, fec1f064, f6e6b393, 16bcd67b on `lean-fiveu-e7`, all modules built singly, guards ok)
| step | module | content |
|---|---|---|
| E7.2b | `UpperE7ChartPsi` | `psiDelta_near_zero` (Psi continuous on (-tau0,inf); HasDerivAt with |d|<=M on |tau|<tau0/2, from E0(ii)+Cauchy), `langerTau_near_tip`, `tauHat_deriv_quarter` (HasDerivAt tauHat d, d>=1/4 on [xi*-r1, xi*+1], lobe included) |
| E7.2b | `UpperE7Tred` | `sigmaHat_window` (xsplit<=xi*+1, sigmaHat'>0 on [xi*-r1,xsplit]), `sigmaHat_strictMonoOn` (any lo>=xi*-r1), `Tred` (dslope form), `tred_spec`: ContinuousOn, >0, `firstFac = (sigmaHat x - sigmaHat chi1) * Tred` on `Icc lo xsplit`, needs lo<=xi*, |d|<=1/100, c>=c1 |
| E7.3 | `UpperE7Lobe` | `tendsto_Estripped_real_lt`, `EeBdry_modulus_identity_lobe`, `EeExt_modulus_identity_lobe`: ‖Ee(x)‖e^{ReDPhi}=‖F(zetaDReal x)‖, |x|<xi* |
| E7.4 | `UpperE7Pot` | `zetaD_real_lt/zetaD_ge/zetaD_le`, `majorantReal_eq_chart`, `thetaPot_unified` (x>0: Theta=-cL-c*2pi k (max(-tau,0))^{3/2}+ReDPhi), `EeExt_modulus_all`, `uProf_potential_all`: u e^{cL} = ‖F(zetaD x)‖ (firstFac*r) exp(-Theta - c*2pi k m^{3/2}), r>=0 |
| E7.2c | `UpperE7Fexact` | `fexact_window`: Fexact continuous and >0 on `Icc lo hi`, lo>=xi*-r1; `fnorm_pos`, `continuousOn_fnorm`, `zetaD_mem_diff` |

**Item 4 verdict (Paper I `CombToAiryAsm1` generalisation): NOT clean.**  It uses `realLogT_eq_log_add_langerK` (the kernel decomposition
`log|T_y(x)| = log|tau(x)-tau(y)| + K(x,y)`, which *defines* the Langer kernel), `langerTau_chiQuantile`, `langerTau_siteX`, `kernelHyp_langerK`,
not just monotonicity/bijectivity; the sigmaHat chart has `log|T_y(x)| = log|sigmaHat x - sigmaHat y| + K(x,y) + log|(tau x - tau y)/(lam(sigmaHat x-sigmaHat y))|`,
the last term being exactly what the TeX puts into Xi_k.  Do not generalise; write E7.5 directly (the pair algebra is ~40 lines: copy `pair_log_split` from Asm1 lines 105-135).
Paper I was not modified; nothing to rebuild.

**Precise next steps (after Run 2).**
1. Pair product `r(x)`: real, `r = Re(prod' pairT)` is continuous (`comb_pairProd_differentiableOn`) and >0 on reals when all `epsPrime k>0` (k>=2):
   use `tprod_one_add_ne_zero_of_summable` with `blaschkeT_pair_sub_one_le` (eventually `<= 32 e^{pi R} e^{-pi chi}`) and `blaschkePairQ>0`.  Needs `0<epsPrime P c k` (from E1 heights `0<cosh(2 pi eta_k)-1`, `epsPrime = eta/Mc'`): extract from `UpperE1Final`.
2. Window side `Wred`: `Re Wtip(-kappa sigmaHat x) = -kappa (sigmaHat x - sigmaHat chi1) * Wred x` (`airyWindowProd` real, `-Ai^2 (u-u_1) prod/prod`), `Wred` continuous >0; then `G := (‖F‖ Tred r e^{-Theta-cA})/(prefE7' Wred ...)` is a ratio of positive continuous functions, so `E := log G` is continuous (`e7_log_ratio_continuous`) and (I) holds *by definition of E* on the window (tautology; the content is B1-B3).
3. E7.5 exact splitting of `E` = (first-zero/Hadamard `Ai^2` part) + `Sm` + `sum Xi_k` (copy `combEK` algebra of Paper I Asm1, chart sigmaHat; `Xi_k := log Q_k - log((sigmaHat x - sigmaHat chi_k)^2 + epshat_k^2) - 2K(x,chi_k)`), then E7.7 pointwise pair estimates.
   Remark for the identity: after E7.4 the lobe/slit cases are uniform (`m = max(-tau,0)`); the factor `exp(-c 2 pi k m^{3/2})` must be matched with `tipE7`, `exp(-3/2 Ks)`, the Airy `Ai^2` exponent for `u=-kappa sigmaHat<0` hmm for lobe `u>0`: `Ai(u)^2 ~ exp(-4/3 u^{3/2})` equals `exp(-2 pi k c m^{3/2})`-type (tip identity `UpperA5Skeleton.tip_exponent_eq`).

## 0c. Run 3 (commits 154bf9d3, dc207cc5, 5186b15a, d3349c03 on `lean-fiveu-e7`; each module built singly, guards ok, umbrella imports added, umbrella not built)
| step | module | content |
|---|---|---|
| E7.5a | `UpperE7Pair` | `pairR`, `pairR_pos`, `continuous_pairR` (any widths 0<eps<=1/8, via `tprod_one_add_ne_zero_of_summable` + `Upper.Bump.blaschkePairQ_pos_of_eps` + `blaschkeT_pair_sub_one_le`); concrete `pairProdR P c`, `pairProdR_pos`, `continuous_pairProdR`, `BD_real` (`B_D = firstFac * pairProdR`, `u = Re Ee * (t r)` on all reals), `epsPrime_pos` (0<coshm1, 0<Mc' => 0<eps') |
| E7.5b | `UpperE7WredA` | `uWKB_lt_airyZero` (N>=N0, k>N => uWKB k < a_N), `uWKB_anti`, `epsU_pos` (2<=k<=2N => 0<epsU, from eps'>0 and sigmaHat'>0 at chiTilde_k via `tauHat_deriv_quarter`+`tilde_derivs`) |
| E7.5b | `UpperE7WredB` | `window_eq_neg_mul_pos'` (Paper I's lemma with hypothesis `(u-u_k)^2+eps_k^2>0` instead of `eps_k != 0`; needed because epsU=0 for k>2N), tail/tailExcept positivity |
| E7.5b | `UpperE7Wred` | `wReal`, `Sred := -dslope wReal u1`, `tail_numer_pos`, `sred_spec`: Sred continuous on R, `0<Sred u` for `u>=a_N`, `wReal u = -(u-u1) Sred u` (u1 = a_1-d, |d|<=1/100; positivity AT u1 by local formula Sred = (dslope Ai a_1)^2 Re(tail)) |
| E7.5c | `UpperE7Window` | `e7_E_window`: for c>=c1, eps'_k in (0,1/8], |d|<=1/100, xi*-r1<=lo<=xi*, **`ContinuousOn (tipE7 c) (Icc lo xsplit)` (hypothesis `htip`)**: there is a continuous `E : R -> R` with the exact (I) identity `uProf e^{cL} = prefE7 exp(tipE7 + E)` on [lo, xsplit]. `E = log(Num/Den) - tipE7`, `Num = Re Ee * Tred * pairProdR * e^{cL}`, `Den = A e^{-3Ks/2} B kappa kappa Sred(-kappa sigmahat) Fexact`. |

**Sign remark (statement issue, harmless):** the Run-2 note wrote `Re Wtip(-kappa sigmahat x) = -kappa(sigmahat - sigmahat chi1) Wred` with Wred>0.  Correct: `Re Wtip = +kappa (sigmahat x - sigmahat chi1) * Sred(-kappa sigmahat x)`, `Sred>0` (W>0 for u<u1 i.e. x>chi1').
Also: the Paper I positivity lemma needs eps_k != 0 for ALL k>1; for the tapered window eps_k = 0 for k>2N, so positivity of Wred holds only for `u > uWKB k` (k>2N), guaranteed on the window by `u >= a_N = -kappa sigmahat(xsplit)` and `uWKB_lt_airyZero` (needs N_split >= N0, c large).

**Remaining for goal 2: `htip`.**  Prove `ContinuousOn (tipE7 c) (Icc lo xsplit)` i.e. continuity of `x -> deriv (fun y => langerK x y) xiStar` on `[xi*-r1, xsplit]` (through x = xi*).  Plan: x>xi*: explicit formula `deriv_langerK_xiStar` (UpperA5Skeleton), continuous there.  x in (xi*/2, 3xi*/2): `deriv_langerK_eq` (-L'(x-xi) - D'(x)/D(x) + H'(x+xi)) with `D(x)=langerD x xi` continuous (as in `continuousAt_langerK_xiStar`) and `D'(x) = deriv (langerD x) xi = hadInt (t*1) tau'' x xi` (`deriv_langerD_eq`, rho = x) = (substitute t->1-t) `hadInt (1-t) tau'' xi x`, continuous in x by `continuousOn_hadInt` (Special/LangerHadamard) on `ball xi (xi/2)`.  Take r1 := min(.., xi/4).  Then `e7Body_of_log_ratio` hypotheses `hid` is exactly `e7_E_window`'s conclusion.

## 0d. Next steps after Run 3
1. `htip` as above (module `UpperE7Tip`, ~120 lines), then `e7_log_ratio_continuous` is closed (state: E7.0 hypothesis `hE`, `hid`).
2. **Hypotheses to discharge at assembly:** `0<epsPrime P c k` (k>=2) from E1 `0<coshm1` (clause of `e1`) + `UpperE1.invMc_le` (`0<Mc'(chiSh k)`) via `UpperE7.epsPrime_pos`; `epsPrime<=1/8` from E1 clause.
3. E7.5 (the exact splitting of E = log(Num/Den) - tip into Hadamard Ai^2 part + Sm + sum Xi_k) is NOT needed for the shell (E is defined directly); it is needed only for (B1)-(B3) bounds.  Use pieces: Num/Den split by `uProf_potential_all` (Num side `Re Ee` replaced by `||F|| e^{-Re DPhi}`), `thetaPot_unified`, Fexact tip factor `exp(-3 pi k m^{1/2} psiDelta)` vs `Sred` Airy exponent (`UpperA5Skeleton.tip_exponent_eq` matches tipE7 = epsTip - |a1| lam/(kappa tau) for x>xi*).
4. E7.7 pointwise pair estimates (unchanged from Run 2).

## 1. KEY REDUCTION (done, E7.0): E7 is a statement about ONE function `E_win`
Only `Esm + Xi` enters the identity; the other clauses are bounds on `Esm`, `Xi`.  Take `Esm := E_win(ξ_*)` (a constant) and
`Xi := E_win - E_win(ξ_*)`.  Then E7 at a point `(P,c,d,r_*)` follows from a *continuous* `E : ℝ → ℝ` with
(I) `uProf·e^{cL} = prefE7 · exp(tipE7 + E)` on `I` (`prefE7`, `tipE7` in `UpperE7Shell`),
(B1) `|E(ξ_*)| ≤ C/c`, (B2) `|E| ≤ C(c^{-1} + λ(1+|σ̂|)^{-1/2})` on `I`,
(B3) `∫_I ‖Wtip‖ |E - E(ξ_*)| σ̂' dx ≤ C c^{-4/3} log c`, interval integrable.
(`e7Body_of_log_ratio`, constant `C = 2C₁`.)  The TeX split `E_win = E_sm + ΣΞ_k^tip` is only needed *inside* the proof of (B3).

## 2. Quantifier / constant-dependence check of E7 (shell `UniformEst`, C after `P0=(ν0,Kδ)`, before `(C_buf,C_I,n_0)`, `c_0` after everything)
* **No buffer dependence enters C.**  Heights enter the proof only through (E1, absolute-`C`) `η_k² ≤ Cλk^{2/3}` (`n_0<k≤2N`),
  `η_k² ≤ λ` (`k≤n_0`), `ε'_k ≤ min(1/8, Cλ)`.  The two *jumps* of the height law (at `n_0`: weight `≍λk^{2/3}` vs `≍c^{-4/3}log c`;
  at `N`: relative jump `θ_N ≍ (C_I-C_buf)c^{-1}log c`) are the reason `E8 (iii)` needed amendments (statement is *relative per cell*).
  For E7 they are harmless: (a) `Ξ_k^tip` compares pair `k` of the exact comb with pair `k` of the window **with the same `(χ̃_k, ε'_k)`**, so a jump
  of `ε'_k` in `k` does not enter `Ξ_k` itself; (b) it enters only through the drift cancellation (`pair_drift_gamma`/(b2)) for cells with
  `n/2 ≤ k ≤ 3n/2`: the unpaired mismatch is `T_k |x-χ_k| ≍ λ n^{2/3}/m² · λ m n^{-1/3}`; for the `n_0` jump this is `λ² n^{1/3} log n` with
  `n ≤ 2 n_0` i.e. `≤ C λ n^{-1/3}` once `λ n_0^{2/3} log n_0 ≤ 1` (**c ≥ c_0(n_0)**: allowed by the shell); for the `N` jump the TeX bound is
  `θ_N c^{-1}... = C(C_I,C_buf) c^{-1} λ n^{-1/3} (log c)²`, again `≤ λ n^{-1/3}` for `c ≥ c_0(C_I,C_buf)` and integrates to `≤ c^{-5/3}log²c ≤ c^{-4/3}log c`.
  So **E7's absolute `C` is consistent** (every buffer/`n_0`-dependent term carries an extra smallness `→0` in `c` and is absorbed into `c_0`).
  This differs from E8 (iii), whose per-cell *relative* error cannot absorb the jump terms because at `n=n_0+1` the relative error is not small.
  *Check in the proofs:* never use `n_0`-uniform constants in front of `log n`; keep `n_0` only in the thresholds `c_0`.
* `r_*`: `x_- = ξ_*-r_*` must lie in the CFU chart and the lobe: the window needs `r_* ≤ r_0(E0, E1, E3-xsplit)`; the shell gives `r_* ≤ r0` chosen first (ok).
  `C` may depend on `r_*` (shell: `C` after `rs`) — needed: lobe `x ∈ [x_-,ξ_*]` contributes `F_even^exact`, `e^{-3K_s/2}` with `r_*`-dependent constants.
* `d`: `|d| ≤ D c^{-4/3}log c` ⇒ `|d| ≤ 1/100` for `c ≥ c_0(D)` (used by `u1_eq_chart`, `chi1_spec`).
* **No statement issue found for E7.**  Remarks: (i) the TeX says "`|ΣΞ(ξ_*)| ≤ C/c`" for `Ξ` without `E_sm`; the Lean `Xi` includes `E_win - Esm` split freedom (fine);
  (ii) the identity must hold at the zero `x = χ'_1(d)` (both sides `0`) and `E_win` must be **continuous across it** (needs `T_{χ'_1}(x)/(σ̂(x)-σ̂(χ'_1))` continuous positive: E7.2);
  (iii) `Fexact` uses `zetaD (x:ℂ)` at *real* `x`: for `x>ξ_*` the principal square root gives `i y(x)` (same norm), for `x<ξ_*` the real point `ζ_D(x) ∈ (0,1)`;
  `Ks`, `langerK` are the Paper-I smooth kernel (`Upper/Ramped/LangerKernel`).  No contradiction found.

## 3. Proof architecture and step list (each ≤ ~500 lines; modules ≤ 800)
Template = Paper I `rem:P1.2`(2): `Upper/Ramped/CombToAiryAsm1.combEK_eq` (`E_K = -(3/2)logλ + P_K + Sm_K + Σ Ξ_k`, exact algebra),
`CombToAirySm.sm_design`, `CombToAiryXi/XiSum`, `xiPair`.  **E7 redoes this in the chart `σ̂` (not `σ=τ/λ`) with accuracy `O_{C^1}(1/c)` instead of `O(λ)`**
(the first-order terms are removed by `τ̂ = τ + Ψ_δ/c`, `ε̂_k = σ̂'(χ̃_k)ε'_k`, `F_even^exact`, the tip factor), so Paper I cannot be quoted, only mimicked.
Definitions to fix (Paper-I names in parentheses): `Ξ_k(x) := log Q_k(x) - log((σ̂(x)-σ̂(χ̃_k))² + ε̂_k²) - 2𝒦(x,χ̃_k)` (`xiPair`),
`Sm(x) := 𝒦(x,χ'_1) + 2Σ_{2≤k≤K}𝒦(x,χ̃_k) - 2∫_{1/4}^{K+1/2}𝒦(x,χ^sh_a)da` (`smPartial`), `P_K(x) := log|σ̂-σ̂_1| + Σ log((σ̂-σ̂_k)²+ε̂_k²) + FQ_{A_K}` (`pBracket`).

| # | step | exact Lean statement (sketch) | reuse | est. lines | risk |
|---|---|---|---|---|---|
| E7.2 | first-zero factor & ratio continuity | `∀ x ∈ I, T_{χ1}(x) = (σ̂(x)-σ̂(χ1))·Tred x` with `Tred` `C¹`, `>0` on `I`; hence `E` continuous across `χ1` once `G` positive; `ratio_log : ContinuousOn E I` from continuity+positivity of the other factors | `blaschkeT` (E6Real), `tilde_derivs`, `tauHat_jet`, dslope | 350 | low |
| E7.3 | lobe modulus: `‖EeExt δ x‖ e^{ReΔΦ_δ(x)} = ‖F_δ(ζ_D(x))‖` for `|x|<ξ_*` (real-axis limit of the strip identity), `EeExt` real `>0` | `EeBdry_modulus_identity` (x≥ξ_* only!), `tendsto_zetaD_real`, `tendsto_Estripped_real_gt`, `re_DeltaPhi_real`, `EeExt_real_pos` | 450 | med (new boundary limit `tendsto_Estripped_real_lt`) |
| E7.4 | continuum potential on the window incl. lobe: `Θ(x) = -cL(x) + Re ΔΦ(x) - 2π(max(-σ,0))^{3/2}`-type lobe term, `uProf_potential` extended to `x ∈ [x_-, ξ_*)` | `UpperE6Pot.uProf_potential/thetaPot_eq` (x≥ξ_*), Paper I `riesz_UL`, `Upper.Comb.riesz_real_identities`, `UpperE6Quant.thetaPot_split` | 600 | med: lobe term vs `-3πk_tip(-τ)^{3/2}`-form in `Fexact`/`psiDelta` (E0) |
| E7.5 | exact log splitting of `E` on `I∖{χ'_k}`: `E = Esm_∞ + Σ_{k≥2}Ξ_k + (first-zero, Hadamard `Ai²` factor, tail `η=0` for `k>2N` and `u_k^W`) ` | `E(x) = -(3/2)log λ + P + Sm + ΣΞ_k` analogue of `combEK_eq`; Hadamard product for `Ai²` (`Complex/HadamardAiry`, `airyWindowProd` tail lemmas `Product.lean`), `Upper.Window.Identification.tildeW_design`/Lemma ID | 900 (2 modules) | high: bookkeeping; identify `-(3/2)K_s - tip` and `Fexact` exactly (tip identity: `UpperA5Skeleton.tip_exponent_eq`, `deriv_langerK_xiStar`) |
| E7.6 | smooth part `Sm`: `|Sm + (3/2)𝒦(x,ξ_*) + tip-exponent| ≤ C/c` **in `C¹`** (Euler-Maclaurin midpoint rule for `𝒦(x,·)` on the exact quantiles `χ^sh`; `χ̃ vs χ^sh` continuum difference (E6 F5 analogue); site tail `k>2N`; mirror terms; tip sum rule `airyZero_linear_moment`; Cauchy on `D_T^+` for lobe+continuum) | `LangerKernel*` (Paper I `𝒦` bounds), `UpperE6/TipLin,TipFjet,TipInt` (tip defect: real-axis `x`), `Special.AiryZeroLinearMoment`, `MidpointRule`, E1 `tilde_derivs`, `chi_sum`, `sigmaHat_site_error` | 1500 (3 modules) | HIGH (largest block; the `C¹` accuracy `1/c` instead of `λ` needs the sum rule + `∫|χ''|=O(λ)`) |
| E7.7 | pair terms, pointwise: `|Ξ_k(x)| ≤ C(λ k^{-4/3}+λ²k^{-2/3}+λ³)` for `k>M_x`; far/near split; `Σ_k|Ξ_k| ≤ C(λ(1+|s|)^{-1/2}+c^{-1})`; `|ΣΞ_k(ξ_*)| ≤ C/c` | one-pair expansion `Ξ_k = δΞ_k - log(1+A_k)` (`xiPair_eq`, `deltaDetune`), `T_k(s)=ε̂²/((s-s_k)²+ε̂²)`, E1 `site_data3`, `eta_k²≤Cλk^{2/3}` | 900 (2 modules) | med-high |
| E7.8 | near pairs drift cancellation `n/2 ≤ k ≤ 3n/2`: `|Σ_{near}(Ξ_k(x)-Ξ_k(ξ_*))| ≤ C(λ²s^{1/2} + c^{-1}λ n^{-1/3}log²c)` using (b2) with `γ_k = (τ̂''/τ̂')(x-χ_k)/(s-s_k)`, `w_k=ε̂_k²` | `UpperPairGamma.pair_drift_gamma` (+`gamma_term`,`pairf_cancel`), `UpperPairDrift`, `UpperE6/Scale` (`chiTilde_scaleHyp`, `ScaleHyp`), `UpperE6/Weight` (`weightHyp_wSharp`), `tilde_derivs` | 800 (2 modules) | high: hypotheses `ScaleHyp/WeightHyp` for `s_k=σ̂(χ̃_k)`, the `n_0`/`N` weight jumps (see §2), the closest cell `k=n` and `|x-χ'_n|` small |
| E7.9 | integral bound (B3): `∫_I ‖W‖|E-E(ξ_*)|σ̂' ≤ C c^{-4/3}log c`: pieces (i) constant at `ξ_*` times `∫W G=O(c^{-1/3})` (`tipShared_d`, `E8 (ii),(v)`) is NOT needed since `E(ξ_*)` is subtracted; (ii) `Esm` slope `≤C/c · |x-ξ_*| ≤ C c^{-5/3}(1+|σ̂|)` vs `|W| ≤ C(1+|σ̂|)^{-3/2}` (`e8i`: `lemma_G_bound` uniform); (iii) `ΣΞ` variation | `UpperE8.e8i` (proved), `UpperTipSharedD.tipShared_d` | 500 | med |
| E7.10 | assembly `e7 : E7`: shell (`ParamRange` from E1/E6 ranges, `r0` min, `c_0(D)`), `e7Body_of_log_ratio`, continuity/integrability of `E` | E6 `Final` shell pattern, `UpperE1.e1`, `UpperE5` continuity of `h0Vir` | 400 | low |
| **total** | | | **≈ 6.5k** (design said 3-5k; E6 was 17 runs) | |

Node closure (important, from E6): prove (I),(B2) at non-nodes `x ∉ {χ'_k}` (countable) and close by continuity of both sides (`ge_of_countable_exc` in `UpperE6TwoAll`; needs `x ↦ uProf` continuous (E5 strip continuation) and `Wtip` entire).  B3 does not need nodes (a.e.).

## 4. Main risks
1. E7.6 (`C¹` smooth part at accuracy `1/c`).  The `C¹` statement needs `x`-derivatives of every term (`∂_x 𝒦(x,χ)`: Paper-I `LangerKernelDeriv`), the continuum/quantile difference with the *taper* `χ̃` vs `χ^sh` on `[1,2N]` and the Cauchy comparison on `D_T^+` (TeX: "contributes `O_{C¹}(c'^{-1})`"): no Lean input for the `D_T^+` step; **consider replacing it by the exact potential identity** (E7.4, `thetaPot_split`) which avoids the disc comparison.
2. E7.3/E7.4: lobe `x<ξ_*` real-axis identities are new (Paper I `riesz_UL` is for the Langer chart `σ`, not `σ̂`; the `Ψ_δ` odd part enters via `psiDelta` negative branch/`oddLogF`, glued only in `E0`).
3. E7.8: cells near `n_0` and `N` (§2); the `ScaleHyp`/`WeightHyp` of `pair_drift_gamma` were built for `s = χ̃` and `w = (η^♯ ξ_j1)²` (E6), not for `s_k = σ̂(χ̃_k)`, `w_k = ε̂_k²`: a chart change lemma (`σ̂` composition, `σ̂' ≍ k^{-1/3}`, `|σ̂''| ≤ Cσ̂'/k` from E1) is needed first (~250 lines, inside E7.8).
4. Interface mismatch: `E_win` must be defined on all of `ℝ` and continuous: define `E := (fun x => if x ∈ I then log G else E(clamp x))`.
5. Do NOT add `E_sm`/`Ξ` bookkeeping in Lean beyond E7.0: the single-function form is equivalent.

## 5. Next steps (precise)
1. `UpperE7Chart.lean` (E7.2): `Tred`, `Tred_pos`, `Tred_contDiff`; positivity of the exact/model factors; `E` continuity lemma `e7_log_ratio_continuous`.  Inputs ready: `chi1_spec`, `u1_eq_chart`, `tilde_derivs`.
2. `UpperE7Lobe.lean` (E7.3): `EeBdry_modulus_identity_lobe` (copy of `EeBdry_modulus_identity` with `tendsto_zetaD_real`).
3. Then E7.4 → E7.5 (algebra first, no estimates), then estimates E7.7 (pointwise) before the hard E7.6/E7.8.
Before E7.5: re-read `remainder.tex` Step 2-3 (Paper I) for the exact `Ξ_k`, `Sm` normalisations and decide whether to reuse Paper I's `combEK_eq` verbatim by instantiating its *design* with `σ_k := σ̂(χ̃_k)` in a *rescaled* Langer chart (it is chart-agnostic algebra if `langerTau` is replaced by `tauHat`: check `CombToAiryAsm1` for uses of `langerTau` properties — if only monotonicity/bijectivity is used, generalise in place by a `Chart` structure; est. -500 lines).

## 0e. Run 4 (commits 0b3ac532, then 3 more through 4909304c on `lean-fiveu-e7`; each module built singly, guards ok, umbrella imports added, umbrella not built)
| step | module | content |
|---|---|---|
| E7.htip | `UpperE7Tip` | `hadInt_swap`, `continuousOn_derivD_xiStar` (D_y(x,xi*) = hadInt (1-t) tau'' xi* x on ball xi* (xi*/4)), `continuousAt_derivK_near/far` (near: `deriv_langerK_eq`; far x>xi*: `deriv_langerK_xiStar`), `continuousOn_derivK_xiStar`, **`continuousOn_tipE7 c : ContinuousOn (tipE7 c) (Ioi (3 xi*/4))`** (guarded) |
| E7.5 | `UpperE7Window` (edited in place) | `e7_E_window` no longer has `htip`; `r1 := min(..., xi*/8)`; new top-level `numE7`, `denE7`, `Ewin := log(numE7/denE7) - tipE7`; conclusion has the extra conjunct `E x = Ewin P c d x` on the window |
| E7.5a | `UpperE7Split` | `ewin_potential`: `Ewin = -Theta + lobeTerm + log Tred + log r - log A + 3/2 Ks - log B - 2 log kappa - log Sred(-kappa sigmahat) - tipE7` (Ee, F cancel via `EeExt_modulus_all`, `thetaPot_unified`); `lobeTerm := -c 2 pi k m^{3/2} + 3 pi k m^{1/2} psiDelta`; `pairR_split`, `pairQ`, `pairTail`, `pairProdR_split`, `log_pairProdR_split` (`log r = sum_{k=2}^{K+1} log Q_k + log tail_K`, tail>0) |
| E7.5b | `UpperE7SplitWin` | `wPair`, `wTail`, `sred_split`: `Sred u = (Ai u/(u-a_1))^2 * prod_{k=2}^{K+1} wPair k u * wTail K u`, `wTail>0`, for u not an Airy zero, u != u_1 (hyp `wReal u = -(u-u1) Sred u` = `sred_spec`) |
| E7.5c | `UpperE7SplitFinal` | `sHat`, `epsHat`, `XiPair k x := log Q_k - log((sigmahat x - sHat k)^2 + epsHat k^2) - 2 langerK x chiTilde_k`, `EsmK`, **`ewin_split : Ewin x = sum_{j<K} XiPair (j+2) x + EsmK K x`** (exact; the log((sigmahat-sHat)^2+epsHat^2) terms cancel). Hypotheses: x>0, Tred>0, Sred>0, uSite_k = -kappa sHat_k (2<=k<=K+1, from `uSite_eq_chart`), K+1<=2N, u not an Airy zero / != u_1, window positivity, `hSid`. |

`EsmK K x` = `-Theta + lobeTerm + log Tred + log tail_K(comb) - log A + 3/2 Ks - log B - 2(K+1) log kappa - (2 log Ai(u) - 2 log(u-a_1) - 2 sum_{j<K} log(u-a_{j+2}) + log wTail_K(u)) + 2 sum_{j<K} langerK x chiTilde_{j+2} - tipE7`, `u = -kappa sigmahat x`.
(B1)-(B3) now reduce to: bounds for `sum XiPair` (E7.7/E7.8; choose `K` ~ `M_x`-dependent or let K -> infinity via tail->1) and for `EsmK` (E7.6: Euler-Maclaurin of `2 sum langerK(x,chiTilde_k)` against `Theta`'s `2 int_1^inf realLogT(x, chiSh a) da` (`thetaPot_split`), the Hadamard `Ai^2` part against the tip/lobeTerm via `UpperA5Skeleton.tip_exponent_eq`, tails -> 1).
No statement issue found.  Note `Ewin` is only meaningful (positive ratio) on `[xi*-r1, xsplit]`; outside `e7_E_window` clamps.

**Next steps.**  (1) K -> infinity: `wTail K -> 1`? NO: `wTail K u -> 1` and `pairTail K -> 1` as K->infinity (`HasProd`), and `log(u-a_k)`, `langerK` sums diverge individually: the K-truncated form is the right one (Paper I `combEK_eq` style); choose K = N_split (window pairs exact there, `uSite_eq_chart`).  (2) E7.7: `XiPair` expansion from `blaschkePairQ_eq` (sinh/cosh form) vs `langerK` definition; needs `site_data3`-type E1 bounds.  (3) E7.6 smooth part (largest block).

## 0f. Run 5 (commits fd73f6ef, 0596b8c5, 3fad3aec, +rename, f3f0d0e5, +xiDet_near_win on `lean-fiveu-e7`; each module built singly, guards ok, umbrella imports added (after `UpperE7SplitFinal`), umbrella not built)
| step | module | content |
|---|---|---|
| E7.7a | `UpperE7XiDet` | `epsTil = lam*epsHat` (`epsTil_eq`: `= deriv tauHat chi_k * eps'_k`, in XiBound), `dHat k x = tauHat x - tauHat chi_k`, `dLan` (Langer chart), **`XiDet := deltaDetune chi eps' x - log(1 + epsTil^2/dHat^2)`** (the TeX's `deltaXi_k`), `GPair := 2 log lam - log(dHat^2/dLan^2)`; `xiPair_eq_det : XiPair = XiDet + GPair` (x>0, chi>0, x != chi, 0<=eps<=1/8, dHat != 0); **`ewin_split_det : Ewin = sum_{j<K} XiDet(j+2) + (EsmK + sum_{j<K} GPair(j+2))`** (same hypotheses as `ewin_split` + sites >0, x != sites, dHat != 0). |
| E7.7b | `UpperE7XiBound` | `lin_approx` (|f x - f y - g(y)(x-y)| <= L (x-y)^2 for Lipschitz derivative), `xiDet_far` (|d|>=1/10: `|XiDet| <= C eps^2 e^{-pi|d|} + epsTil^2/dHat^2`, C absolute), `xiDet_near` (|d|<=1/10, `tauHat' >= c_tau`, `tauHat'` L-Lipschitz on [a,b], `L|d| <= c_tau/10`: `|XiDet| <= CR eps^2 e^{-pi|d|} + 2(3L|d|/c_tau + 2eps^2 + |d|) T`, `T = nearT epsTil dHat = epsTil^2/(dHat^2+epsTil^2)`).  Both reuse Paper I `deltaDetune_le_of_dist_ge`, `detuneRem_bounds`, `near_log_bound`. |
| E7.7c | `UpperE7ChartD2` | `psiDelta_d2`: uniformly in delta in (0,1/4), `psiDelta`, `deriv psiDelta` differentiable at every tau > -tau0/4, `|Psi'|,|Psi''| <= M` (Cauchy twice for |tau|<tau0/4, E0(iii) + `psiDelta_hasDerivAt` for tau>0). |
| E7.7d | `UpperE7TauLip` | `tauHat_lip`: rho in (0,xi*), M, c1 (cutoff-param constants only): for c>=c1, s,t in [xi*-rho, xi*+1]: `tauHat` differentiable at t, `deriv tauHat t >= 1/4`, `|deriv tauHat t - deriv tauHat s| <= M|t-s|` (lobe included; second derivative `tau''(1+Psi'/c) + tau'^2 Psi''/c`). **`xiDet_near_win`**: for x in [xi*-rho, xi*+1], chi~_k in [xi*, xi*+1], x != chi~_k, |x-chi~_k| <= d1, 0<eps'<=1/8: `|XiDet_k(x)| <= CR eps'^2 e^{-pi|d|} + C1 (|d| + eps'^2) T_k`, constants depend only on `(nu0, Kdelta)`. |

**STATEMENT ISSUE FOUND (for the record; no Lean statement is false).**  `XiPair` of `UpperE7SplitFinal` is *not* small pair by pair: it subtracts the `tau`-chart kernel `2 langerK` but compares against the `sigma-hat`
chart, so `XiPair_k = XiDet_k + GPair_k` with `GPair_k = 2 log lam - log(dHat^2/dLan^2)` (an O(1) number `2 log lam` per pair plus an O(1/c) smooth ratio of divided differences of tauHat and tau).  The bound E7.7 is a
statement about `XiDet` (= TeX deltaXi_k), and `GPair` goes with the smooth part: **use `ewin_split_det`, not `ewin_split`, for (B1)-(B3)**, with `EsmK2 := EsmK + sum GPair` (the E7.6 object).
`EsmK` alone is NOT O(1/c) (it carries `-sum 2 log lam` hidden in `-Theta`); only `EsmK2` is.  `dHat/dLan = 1 + c^{-1}(Psi(tau x) - Psi(tau y))/(tau x - tau y)` is smooth across `y = x`: `GPair(x, .)` is an analytic function of `y`, ideal for Euler-Maclaurin.
`XiDet` has the TeX structure exactly: `XiDet = log(1+B) + R - log(1+A)`, `B = sin^2(pi eps/2)/sinh^2(pi d/2)`, `A = epsTil^2/dHat^2`, `0<=R<=C eps^2 e^{-pi|d|}`, and `log(1+B) - log(1+A) = O(T(|d|+eps^2))` (drift `T tauHat''/tauHat' (x-y)`).

**Also noted:** `tauHat_jet2`'s `t2` bound `B(1 + c^{-1} r^{-2})` is useless near the tip (blows up at r = Kw/c); the analytic `psiDelta_d2` + `tauHat_lip` replace it on [xi*-rho, xi*+1].  The interval ends at xi*+1 (limit of `tauHat_deriv_quarter`/`tauHat_jet2`);
`xsplit <= xi*+1` but `chiTilde_{N+1}` may exceed it slightly: before the E7.7 sum, extend `tauHat_deriv_quarter`/`tauHat_lip` to [xi*-rho, xi*+2] (via `tauHat_jet`, which is stated for all x>xi*) or restrict `K` so that all sites used lie in [xi*, xi*+1].

### Precise next steps
**E7.7 (pointwise sums), truncation K = N_split.**  Per pair (x in window, y = chi~_k, eps = eps'_k, d = x - y, T_k):
 (near, |d|<=d1) `xiDet_near_win`; (far, |d|>d1) `xiDet_far` plus `A_k = epsTil^2/dHat^2`.  Sizes needed (all from E1 / `site_data3` / `tilde_derivs`, UniformEst shell, absolute `C`):
 * `eps'_k^2 <= C lam^3` (not literally in E1: `eps' = eta/Mc'(chiSh_k)`, `eta^2 <= C lam k^{2/3}` for n0<k<=2N, `1/Mc'(chiSh_k) ≍ (chiSh)' <= C lam k^{-1/3}` via the `E1` clause `C^-1 <= Mc'/(c rhoU)` and `site_shift_bound`; for k<=n0: `eta^2 <= lam`).  A crude `eps'^2 <= C lam^2` (from `eps' <= C lam`) already gives `sum_k eps'^2 e^{-pi|x-chi_k|} <= C lam^2 max_k(1/ell_k) <= C lam^2 N^{1/3}/lam` -> use `sum_gap_exp_le` (Paper I, gaps <=1/2) + `ell_k >= c lam k^{-1/3}`; total `<= C lam N^{1/3} lam^... = O(1/c)` for `N <= nu0 c`.
 * `epsHat_k^2 <= C lam` (`site_data3`: `epsU^2 <= C lam`, `epsU = kappa epsHat`), `epsHat^2 <= C eta^2 k^{-2/3}`.
 * s-variable: `A_k = epsHat_k^2/(s - s_k)^2` with `s_k = sHat k = -uSite/kappa`, `|airyZero k - uSite k| <= C lam k^{-2/3}` (`site_data3`) and `|airyZero k| ≍ k^{2/3}` (`zero_lower`, `UpperE8Dist`), so far sites `k > M_x`: `|s - s_k| >= c k^{2/3}`, `sum A_k <= C lam sum k^{-4/3} = C lam M_x^{-1/3} = C lam (1+|s|)^{-1/2}`.
 * near sum: `sum T_k |d_k| <= lam sum epsHat^2 |s-s_k|/((s-s_k)^2+epsHat^2)`... bound by `lam epsHat^2 (1 + log n) n^{1/3}` with `dist_lower`/`sum_dist_one`-type sums (`UpperE8Sums.sum_dist_one`, `harm_le'`); `<= C/c` after thresholds.
 Deliverable: `sum_{j<K} |XiDet(j+2)(x)| <= C (lam (1+|sigmaHat x|)^{-1/2} + c^{-1})` (B2 piece) and the same at x = xi* with the improved `C/c` (the `delta Xi_k(xi*) <= C lam^2 k^{-2/3}` bound: at xi* `d = xi* - chi_k <= 0`, sites `s_k >= 0`, all far in s: use `xiDet_far`/`near_win` with `T <= epsHat^2/s_k^2`).
**E7.8 (drift cancellation).**  Statement needed: `int |W| |sum (XiDet_k(x) - XiDet_k(xi*))| <= C c^{-4/3} log c`.  Plan: M_x split as in the TeX; for `k > M_x`: `|d/dy XiDet_k|` bound (NOT yet available: `xiDet_near_win` is a bound on XiDet, not its y-derivative; either prove a derivative bound by the same Taylor route applied to `y -> XiDet_k(y)` or avoid it by bounding each of `XiDet_k(x)`, `XiDet_k(xi*)` separately, which loses the factor `|x - xi*|`: check first whether the separate bounds already suffice: `sum_{k>M_x}|XiDet_k(x)| <= C(lam(1+|s|)^{-1/2}+ lam^2 s^{1/2})` integrates against `|W| <= C(1+|s|)^{-3/2}` over `s <= sigma_split ~ c^{1/3}...` to `lam * log` only (NOT c^{-4/3}): so the difference structure IS needed, i.e. `x`-dependence of the far sum through `|x - xi*|`).  Near cells `n/2<=k<=3n/2`: `pair_drift_gamma` (`UpperPairGamma`, explicit form: `ScaleHyp s s1 s2 s3 C0`, `WeightHyp w w1 w2 C0`, `|gamma_n| <= C0 lam`, `|gamma_{n+-m} - gamma_n| <= C0 lam m/n`; gives `<= C lam s1(n) (Wb + sum (w|theta|)/(s1^2 m))`); needed: `s(a) = sigmaHat(chiTilde a)` (E1 jets `tilde_derivs` + `sigmaHat_site_error`), `w(a) = epsHat(a)^2`, `theta` = relative jump of `epsHat^2` vs a smooth `w` (n0 and N jumps, see §2), `gamma_k = (tauHat''/tauHat')(chi_k) (x - chi_k)/(s - s_k)` — use `tauHat_lip` for the bounded `tauHat''/tauHat'` and `lin_approx`/`dHat` formula `dHat = d m (1 + vartheta)` (vartheta from `xiDet_near`'s proof) to identify `XiDet_k = T_k gamma_k (x - s_k)`-form + `O(T (d^2 + eps^2))`.  This identification (`XiDet_k(x) = T_k * (tauHat''/(2 tauHat') (chi_k)) * d_k + O(T(d_k^2 + eps^2))`, second-order version of `xiDet_near`) is the new analytic lemma E7.8a (~150 lines; needs `tauHat'''`-bounded jets i.e. `|Psi'''|` or a C^{2,1} version; E0(iii) stops at Psi'' so use the Lipschitz-of-`tauHat''` via `psiDelta_d2`-style Cauchy applied once more to `Psi_c`, and for tau>0 E0 gives no Psi''' bound: use `tauHat_jet2` t3 away from the tip).
**E7.6 plan (EsmK2 in C^1 at accuracy 1/c).**  Object: `EsmK2(x) = EsmK + sum_{j<K} GPair`.  Steps: (1) write `-Theta` via `thetaPot_split` = `-(int_{xi*}^{chiSh_1} 2 Mc' realLogT) - 2 int_1^infty realLogT(x, chiSh a) da`, `realLogT = log|dLan| + langerK` (`realLogT_eq_log_add_langerK`); (2) exact algebra pairing `2 sum_{j<K} [langerK(x,chi~_{j+2}) + log|dHat_{j+2}|]` (from `GPair` + Hadamard `-2 log(u - a_{j+2}) = -2 log(kappa lam^{-1}... )`) with the Hadamard `Ai^2` terms (the `uSite = -kappa sHat` identification makes `log(u - uSite_j) = log kappa + log|sigmaHat x - sHat_j|`, and `|airyZero - uSite| <= C lam k^{-2/3}` closes the gap `sum_j log|(u-a_j)/(u-u_j)|` as an O(1/c) smooth function of x via `site_data3`); (3) Euler-Maclaurin (`UpperE6Euler`, midpoint) for `sum_{k=2}^{K+1} F(x, chi~_k)` against `int F(x, chi~(a)) da` with `F` smooth in `y` away from `y = x`; **the singular part `log|dHat|` is handled by the Airy product (exact), only the smooth `F_sm(x,y) = 2 langerK(x,y) - log(dHat^2/dLan^2)` is Euler-Maclaurin'd**; (4) `chi~` vs `chiSh` continuum difference (E1 clause: `|chi~_a - chiSh_a| <= C lam (a^{-4/3} + c^{-2/3}a^{-2/3})`, `sum <= C lam`) and the `a in (1, 3/2)` / first-site pieces: `Mc'` mass on `(xi*, chiSh_1)`; (5) tail `k > K+1` (`log pairTail` and `log wTail`, both -> 0 as K -> infinity but at fixed K = N they are the E1 `Summable` tails `<= C e^{-pi chi_N}`... `pairTail_K <= 1 + C sum_{k>N+1} ...`), (6) tip terms: `lobeTerm + log Tred - log A + 3/2 Ks - tipE7 - 2 log Ai + 2 log(u - a_1)` collected via `UpperA5Skeleton.tip_exponent_eq` and `Ai` asymptotics (`E8 t1_rel_airy`, for u<0 large: `2 log Ai(u) = -1/2 log(pi^2 |u|^{1/2}...)` + oscillation — NOTE: `2 log Ai(u)` oscillates with zeros at `a_n`; the Hadamard sum `sum 2 log(u - a_k)` has the matching log-singularities: only the combination `log(Ai(u)^2/prod (u-a_k)^2)` is smooth, and that is `sred_split`'s `Sred`, so keep `(Ai u/(u - a_1))^2 prod_{k<=K+1} wPair wTail` as the unit and use E8 `far_airy_sum_le`/`tail_numer_pos`).  Estimated 1500 lines (3 modules); the dominant risk is step (2)/(6) bookkeeping, not analysis.
**Redirect consideration.**  E7.6 and E7.8 are each >= 800 lines and independent of each other; E7.6 only needs `EsmK2`; E7.8 only needs `XiDet`.  After E7.7 sums, do E7.8a (second-order `XiDet` expansion) before the near-cell assembly.
