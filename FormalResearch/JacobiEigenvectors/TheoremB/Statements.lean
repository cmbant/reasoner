module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremA.Statements
public import FormalResearch.JacobiEigenvectors.TheoremB.ComparisonMatrix
public import FormalResearch.JacobiEigenvectors.TheoremB.StdDM
public import FormalResearch.JB.JBFermion

/-!
# Paper J, Layer 3: statement freeze for Theorem B from the chart hypotheses

Source: Paper J `thmB.tex` (prop:tha-splice, lem:tha-Mflat, lem:tha-collar, def:thb-inputs, prop:thb-inputs, thm:B), `app_thmB.tex`
(proof of prop:thb-inputs and of the three splice statements).  Consumer: `FormalResearch.JB` (`OneStepInputs`, `jb_onestep`, `thm_B_conditional`).
Prop-valued definitions only; no placeholder proofs, no added axioms.  (`FormalResearch.JB` will be folded into `TheoremB/` later.)

## Dictionary

| Lean | paper | hypotheses |
|---|---|---|
| `ChartPair` | the two orders `r in {m, m+1}` with the **same** shift `q`, blocks, fold (sec. thb-matrices "Orders, shift, profiles") | -- |
| `TransferBundle` | the inputs (I2) and the changed coefficient (`TransferInputs` of every chart) | Layer 4 |
| `PropThaSpliceBulk`, `PropThaSpliceSoft`, `PropThaSpliceTwoOrders` | prop:tha-splice (a), (b), (c) | `PropThaW`, `PropThaW2` (Layer 2) |
| `PropThaMflat` | lem:tha-Mflat | soft chart |
| `PropThaCollar` | lem:tha-collar (1), bound `C e^{-c/h}` (item (2) is `TransferInputs.t12_lb`/`reg_*`, a chart field) | soft chart |
| `PropThbInputs` | prop:thb-inputs: the conclusion is `JB.OneStepInputs` for the explicit matrices (`compMatrix`) | `ChartPair`, `TransferBundle`, `StdDM F K Kidx` (the consequences of `(D_{q_m+1})` that the proof uses; `stdDM_of_dm`) |
| `ThmB` | thm:B in the form consumed by `JB.jb_onestep` / `thm_B_conditional` | same |
| `CorFermions` | cor:fermions (`JB.FermionConcl` for `hat G_m`) | same as `ThmB` |
| `CorThbDm` | cor:thb-Dm (operator norm under `(D_m)` only, chart pair of `truncFamily F m`, with the fermion part) | `DM F K m`; proof needs cor:thb-stable (F-B6) |
| `etaR` | `eta_m = h^m`, `eta_{m+1} = h^{m+1} log(1/h)` (`m` even) / `h^{m+1}` (`m` odd) | -- |

## FINDINGS

* **F-B1 (def:thb-inputs is incomplete)**, as found in the previous round and kept: (I1)--(I5) must be accompanied by (a) the *host / submatrix structure* (`H_c` is a submatrix of the host `hat G^{[r]}(n_s)`
  of the extreme splices, and `hat G^{[m]} - hat G^{[m+1]}` restricted to a chart is that of `H`), (b) the *parity identity* `eq:thb-parity`, (c) the matching of `hat G` with `H` on the used rows, (d) both orders use the same `q`.
  They hold *by construction* (`compMatrix`, `TransferInputs.parity_*`, `ChartPair`), and appear in `OneStepInputs` (`host*_eq`, `match*`, `parity_*`): `PropThbInputs` asserts that `OneStepInputs` exists with `G0, G1 = compMatrix`.
* **F-B2 (uniformity in `mu`, thm:B)**: `JB.thm_B_conditional` is an existence statement for *one* family of inputs; the paper's constants are uniform in `mu in K`.  `ThmB` quantifies the constants before `mu`;
  the bridge from `PropThbInputs` (constants `cs, C_eps, c_eps` before `mu`) is `jb_onestep cs m` + `small_scalars` (their constants depend only on `cs, m, L, C_eps, c_eps`; `K_eps = 0`), not the conditional theorem as stated (item L3.B).
* **F-B3 (the index range)**: the family of inputs is over `N >= N0` with `h <= t0` (`F.step N <= t0`: the freezing parameter `t = h` must lie in `[-t0, t0]`), cf. the remark in `JBThmB`.
* **F-B4 (prop:tha-splice (c), even `m`)**: the order-`(m+1)` column bound carries `log(1/h)` (the shift `q = m` is one short at order `m+1`); (I1) for the *final* `hat G^{[m+1]}` is stated in `OneStepInputs.G1_col` with `C h^{m+1} log(1/h)` for both parities
  (weaker than `h^{m+1}` for odd `m`, which is all the criterion uses): `PropThaSpliceTwoOrders` states the sharper `etaR`.
* **F-B6 (cor:thb-Dm)**: see `CorThbDm`: needs the perturbation lemma cor:thb-stable; the DM budget `r(2K+1) > r(m)` means it is not an instance of `ThmB` for `F`.
* **F-DD1 (the hypothesis `(D_{q_m+1})` of prop:tha-splice (c), prop:thb-inputs, thm:B; applied)**: the proofs use `(D_{2 Kidx+1})` only through `FrozenReg` (the paper's `(E_Kidx)` of the frozen matrices with budget `r >= r(max(2 Kidx-1, 0))`) and `(D_1)`; these are the premise `StdDM F K Kidx` (`TheoremB/StdDM.lean`) of `PropThaSpliceTwoOrders`, `PropThbInputs` and `ThmB`, which follows from `DM F K (2 Kidx + 1)` (`stdDM_of_dm`, so the statements are the paper's, strengthened) and, for the truncated family `truncFamily F m`, from `DM F K m` (`stdDM_trunc`, `CorThbDm.lean`), whereas `DM (truncFamily F m) K (2 Kidx + 1)` does not follow (`regBudget`).
* **F-B7 (reconciliation with the paper of PR 250, round 4)**.  Changes of the paper since the freeze that touch Layer 3, and what was done:
  (i) lem:tha-collar (1) now has the bound `C e^{-c/h}` *without* `h^{-K}`: `PropThaCollar` has no `Kx`, `PropThbInputs` has no `K_eps` (`I.eps5 <= C_eps e^{-c_eps/h}`; `jb`'s `thm_B_conditional` is applied with `K_eps = 0`);
  (ii) (I5) is now "remaining rows" (`||Q_{0,Sigma}(G^[m] - G^[m+1]) P_Sigma|| <= C h^m`, vacuous for bulk blocks; outside the collar the column *coincides* with `hat Psi`, so the entries are `O(e^{-c/h})` by lem:tha-collar (1)).
  `JB.OneStepInputs.outside` (entries of `G0`, `G1`, `U` outside all used chart rows are `<= eps5`) is *stronger* than the new (I5) and is still discharged by lem:tha-collar (1) (`|Psi_n| + |hat Psi_n| <= C e^{-c/h}` outside the collar), so `OneStepInputs` needs no change;
  (iii) (S1) "blocks, rows of a block in no `I_c` are its remaining rows": the block decomposition is `OneStepInputs.cols/ch/outside`; (iv) (I1) is "columns and reference": `||(G^[m] - U) e_k|| <= C h^m` and the *operator* bound `||G^[m+1] - U|| <= C h^m`;
  the latter follows from the column bounds of `G^[m+1]` (`OneStepInputs.G1_col`: `C h^{m+1} log(1/h)` per column) by the Frobenius estimate, which `jb_onestep` performs (`sqrt D * C h^{m+1} log(1/h) <= 2 C sqrt(L) h^m`), so the Lean input is the paper's *stronger form* and no field changes;
  (v) `K` of the paper's constants is now `K_S` (Schur bound; `OneStepConsts.K`); (vi) the lower soft edge: a column of `Sigma^-` is `D_- = diag((-1)^n)` times the upper-edge column of `-D_- J D_-` (= `negFamily`) at the eigenvalue `-X_k` (`compColumn`), the model pair carries the factor
  `(-1)^n`, so the transfer coefficients are `(-t_11, -t_12)` and the quotients `1/t_12`, `B/(t_12 alpha)` change sign while `alpha`, `t_11/t_12` and all Schur norms are unchanged: `TransferBundle.softLoL/softLoR` (the transfer inputs of the chart of `negFamily` itself) and
  `JB.Chart.Ok` (`|t_12| >= c`, `IsSchurBdd` is invariant under `M -> -M`) therefore need no change, and `eq:thb-parity` is unchanged; (vii) `a = -(k + 1/2) + O(h^m log(1/h))` (the logarithm only for prop:tha-W2 (4)) enters the proof of `PropThaMflat` (flat2) only.
  `OneStepInputs` field `G1_col` has `log(1/h)` for both parities (weaker than the paper for odd `m`, harmless; F-B-eps5).
* **F-B9 (prop:tha-splice (a), (b): `1 <= m`, coupling of the two charts; applied, same pattern as `PropThaW` / `PropThaW2`)**.  The bulk statement relied silently on `m >= 1` (the engine smallness `h^m Theta <= c_*` is unavailable for `m = 0`) and on the
  mirror overlap `CR.c = L - CL.c'`, `CR.c' = L - CL.c` (the two charts are independent data, but the glue `bulkKappa`, `bulkNorm`, `bulkVec` needs the right sequence on all rows `u_n > c`, and the window of `CL` must be the mirror image of that of `CR`).
  Both are now the first premises of `PropThaSpliceBulk` (the relation is the one `ChartInputs.overlap_match` provides).  Verified against the paper: prop:tha-splice (a) is stated "in the setting of Proposition prop:tha-W", whose hypotheses are `r >= 1` and
  the two edge charts being the left and the mirrored right chart of one block; confirmed, no refinement.  `PropThaSpliceSoft` has the same two gaps (`m >= 1`; the right soft chart must be the mirror image of the left, `SoftMirror CL CR`, the
  `ChartInputs.mirror_up` clause, as in F-W2-12) and got the same premises `1 <= m -> SoftMirror CL CR`; the Step-0 premise of `PropThaW2` is not needed in the statement since `a <= 1` is a hypothesis of (b) and `StepZero` is proved.
* **F-B10 (prop:tha-splice (c): the splices must lie in the window; applied)**.  `PropThaSpliceTwoOrders` was stated for an arbitrary `spl : Fin nb -> R`, but the column error `<= C eta_r` is false for a splice outside the overlap
  (the paper says "uniformly in the splice `n_nu in [n_nu^-, n_nu^+]`", and the order-`(m+1)` clause needs the splice in the window of the order-`(m+1)` chart).  New premise `ChartPair.SplicesInWindow CP spl`: `spl nu` lies in the open overlap `(c', c)` of
  `CI0.bulkL nu` and (via `spl1`) of `CI1.bulkL nu`.  **Refinement of the paper**: strict inequalities, since the splice row is `nearestRow h (spl nu)` and for `spl nu = c'` the row can lie half a step outside the window `{c' <= u_n <= c}`.  `ThmB`, `PropThbInputs`, `CorThbDm`
  take the same `spl` and need the same premise (not yet changed: their proofs go through `PropThaSpliceTwoOrders`, L3.5c).
* **F-B5 (lem:tha-Mflat, `delta_0` small; applied, round 10)**: "choose `delta_0` so small" is a constraint on the chart constants, now the chart field `SoftEdgeChart.delta0_small` (`2 cZ^2 Cmu0 delta_0 <= cmu0^2`); the statement is for the given chart and `a <= 1`, which covers every eigenvalue (Step 0).
* **F-B14 (lem:tha-Mflat: `1 <= m`, `SoftMirror`, `ParabolicCylinderFacts`; applied, round 10)** and **F-B15 (lem:tha-collar (1): same three premises; applied)**: flat2 and the collar estimate are about `softVec CL CR` (the mirror chart) and use the engine smallness `h^m Theta <= c_*` and the Olver
  envelopes of `U, V`; they are false for `m = 0`, for an unrelated `CR`, or for arbitrary `U, V`.  `PropThaMflat`, `PropThaCollar` (and `PropThaSpliceSoft`, which had `1 <= m`, `SoftMirror` already) now start `ParabolicCylinderFacts U V cPC CPC -> 1 <= m -> SoftMirror CL CR ->`, as `PropThaW2`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Finset FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts FormalResearch.JacobiEigenvectors.TheoremA
open scoped Matrix.Norms.L2Operator MatrixOrder Matrix

variable {Par : Type*} [TopologicalSpace Par]

/-- The vector of `prop:tha-splice`: `psi-hat^L / hat N(n_s)` for `n <= n_s`, `hat kappa psi-hat^R / hat N(n_s)` beyond. -/
def splicedVec (ψL ψR : ℤ → ℝ) (Ω rows : Finset ℤ) (ns n : ℤ) : ℝ :=
  (if n ≤ ns then ψL n else glueKappa ψL ψR Ω * ψR n) / glueNormAt ψL ψR Ω rows ns

/-! ### prop:tha-splice -/

/-- **prop:tha-splice (a)** (bulk), error function `eta` in place of `h^r`.  **Corrected in the second pass (finding F-B8, same pattern as F-C3 of `PropThaW`)**: the matching relation `psi^L = kappa psi^R`
holds *at an eigenvalue*, so the glue-norm clause and the window-matching clause are stated inside the eigen-system clause (as in the paper's proof, which works "at the eigenvalue `X`"); off the spectrum, in a gap between quantisation levels, they fail.  Same for (b). Statement: for every splice `n_s` in the window, `|hat N(n_s)/hat N - 1| <= C eta`, `|psi-hat^L - hat kappa psi-hat^R| <= C eta M_Web` on the window,
`|Psi_n - hat Psi^{(n_s)}_n| <= C eta V_n / hat N` for all `n`, with `C` independent of `n_s`. -/
def PropThaSpliceBulk {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ} {U V : ℝ → ℝ → ℝ}
    (CL : BulkWeberChart Fz P Jlo Jhi m U V) (CR : BulkWeberChart (mirrorFamily Fz) P Jlo Jhi m U V) (η : ℝ → ℝ) : Prop :=
  1 ≤ m → (CR.c = Fz.L - CL.c' ∧ CR.c' = Fz.L - CL.c) →
  ∀ r, StdAssump Fz P (m / 2) r →
    ∃ C h0 : ℝ, 0 < h0 ∧ ∀ p ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ ns ∈ bulkWindow CL N,
        ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
          ∀ k : Fin (N + 1), Xs k = X →
            (|glueNormAt (CL.psiHatL p X N) (bulkSeqR CR p X N) (bulkWindow CL N) (rowsOf N) ns / bulkNorm CL CR p X N - 1| ≤ C * η (Fz.step N) ∧
              (∀ n ∈ bulkWindow CL N, |CL.psiHatL p X N n - bulkKappa CL CR p X N * bulkSeqR CR p X N n| ≤ C * η (Fz.step N) * (CL.chain p X N).M n)) ∧
            ∀ n ∈ rowsOf N,
              |eigVec Um k n - splicedVec (CL.psiHatL p X N) (bulkSeqR CR p X N) (bulkWindow CL N) (rowsOf N) ns n|
                ≤ C * η (Fz.step N) * bulkEnv CL CR p X N n

/-- **prop:tha-splice (b)** (soft edge): the same for every `n_s` in the window `Omega`, and the fold row `n_c = nearestRow u_c` is an admissible splice for every column of the edge. -/
def PropThaSpliceSoft {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
    (CL : SoftEdgeChart Fz P m q U V (fun _ => 1)) (CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1)) (η : ℝ → ℝ) (cPC CPC : ℝ) : Prop :=
  ParabolicCylinderFacts U V cPC CPC → 1 ≤ m → SoftMirror CL CR →
  ∀ r, StdAssump Fz P (q / 2) r →
    ∃ C h0 : ℝ, 0 < h0 ∧ ∀ p ∈ P, ∀ X, |X - Fz.bandHi p| ≤ CL.δ0 → ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 → CL.aOf p X N ≤ 1 →
      nearestRow (Fz.step N) (CL.uc p) ∈ softWindow CL p X N ∧
      ∀ ns ∈ softWindow CL p X N,
        ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
          ∀ k : Fin (N + 1), Xs k = X →
            (|glueNormAt (CL.psiHatL p X N) (softSeqR CR p X N) (softWindow CL p X N) (rowsOf N) ns / softNorm CL CR p X N - 1| ≤ C * η (Fz.step N) ∧
              (∀ n ∈ softWindow CL p X N, |CL.psiHatL p X N n - softKappa CL CR p X N * softSeqR CR p X N n|
                ≤ C * η (Fz.step N) * |CL.lamL p X N| * (kappaBal (CL.aOf p X N))⁻¹ * Mbal (CL.aOf p X N) (CL.Zof p X N n))) ∧
            ∀ n ∈ rowsOf N,
              |eigVec Um k n - splicedVec (CL.psiHatL p X N) (softSeqR CR p X N) (softWindow CL p X N) (rowsOf N) ns n|
                ≤ C * η (Fz.step N) * softEnv CL CR p X N n

/-- **The splices lie in the bulk overlap** (finding F-B10): for every block `nu` the fixed splice position `spl nu`
lies in the open overlap `(c', c)` of the block's bulk chart `CI.bulkL nu`. Strict inequalities, because the splice
row is `nearestRow h (spl nu)`, which lies within `h/2` of `spl nu`. -/
def SplicesInWindow {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {m q : ℕ}
    {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}
    (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) (spl : Fin CI.nb → ℝ) : Prop :=
  ∀ ν, (CI.bulkL ν).c' < spl ν ∧ spl ν < (CI.bulkL ν).c

/-! ### lem:tha-Mflat and lem:tha-collar -/

/-- **lem:tha-Mflat** (statement): with `n_c = nearestRow u_c` and `Omega_- = Omega cap {n <= n_c}`, `Omega_+ = Omega cap {n > n_c}`, for `a <= 1`:
(flat0) `|Z_{n_c}| <= sqrt(max(-a,0)) + C sqrt h`; (flat1) each half carries a fixed fraction of the window mass, for `U(a,-Z)` on `Omega_-`, `U(a,Z)` on `Omega_+` and for the corrected sequences;
(flat2) at an eigenvalue of index `k`, `|hat Psi_{n_c}|^2 + |hat Psi_{n_c+1}|^2 <= C sqrt h (1+k)^{-1/2}`. -/
def PropThaMflat {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
    (CL : SoftEdgeChart Fz P m q U V (fun _ => 1)) (CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1)) (cPC CPC : ℝ) : Prop :=
  ParabolicCylinderFacts U V cPC CPC → 1 ≤ m → SoftMirror CL CR →
  ∀ r, StdAssump Fz P (q / 2) r →
    ∃ c C h0 : ℝ, 0 < c ∧ 0 < h0 ∧ ∀ p ∈ P, ∀ X, |X - Fz.bandHi p| ≤ CL.δ0 → ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 → CL.aOf p X N ≤ 1 →
      |CL.Zof p X N (nearestRow (Fz.step N) (CL.uc p))| ≤ Real.sqrt (max (-CL.aOf p X N) 0) + C * Real.sqrt (Fz.step N) ∧
      c * (kappaBal (CL.aOf p X N))⁻¹ ^ 2 * ∑ n ∈ softWindow CL p X N, Mbal (CL.aOf p X N) (CL.Zof p X N n) ^ 2
          ≤ ∑ n ∈ (softWindow CL p X N).filter (fun n => n ≤ nearestRow (Fz.step N) (CL.uc p)), U (CL.aOf p X N) (-(CL.Zof p X N n)) ^ 2 ∧
      c * (kappaBal (CL.aOf p X N))⁻¹ ^ 2 * ∑ n ∈ softWindow CL p X N, Mbal (CL.aOf p X N) (CL.Zof p X N n) ^ 2
          ≤ ∑ n ∈ (softWindow CL p X N).filter (fun n => nearestRow (Fz.step N) (CL.uc p) < n), U (CL.aOf p X N) (CL.Zof p X N n) ^ 2 ∧
      c * (kappaBal (CL.aOf p X N))⁻¹ ^ 2 * ∑ n ∈ softWindow CL p X N, Mbal (CL.aOf p X N) (CL.Zof p X N n) ^ 2
          ≤ ∑ n ∈ (softWindow CL p X N).filter (fun n => n ≤ nearestRow (Fz.step N) (CL.uc p)),
              ((CL.chain p X N).phi (Fz.step N) 0 2 n / kappaBal (CL.aOf p X N)) ^ 2 ∧
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
        ∀ k : Fin (N + 1), Xs k = X →
          softVec CL CR p X N (nearestRow (Fz.step N) (CL.uc p)) ^ 2 + softVec CL CR p X N (nearestRow (Fz.step N) (CL.uc p) + 1) ^ 2
            ≤ C * Real.sqrt (Fz.step N) * (1 + ((k : ℕ) : ℝ)) ^ (-(1 : ℝ) / 2)

/-- **lem:tha-collar (1)** (statement): outside the collar `|u_n - u_c| < eta/2`, `|Psi_n| + |hat Psi_n| <= C e^{-c/h}` (**no power `h^{-K}`**: the paper's current form; the earlier freeze carried `h^{-K}`);
and the normalised matching-weighted recessive PC profile and its scaled derivative at the exterior neighbours `n_1` (the last row with `u <= u_c - eta/2`, i.e. the last row below the collar)
and `n_4` (the first row with `u >= u_c + eta/2`, the first row above it) obey the same bound, with fixed `c, C > 0`, uniformly in the eigenvalue and its index.  The lower soft edge is the statement for the
chart of `negFamily` (the factor `D_- = diag((-1)^n)` does not change moduli).  (Item (2) of the paper is `TransferInputs.t12_lb` and `reg_*` of the soft charts.) -/
def PropThaCollar {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
    (CL : SoftEdgeChart Fz P m q U V (fun _ => 1)) (CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1)) (cPC CPC : ℝ) : Prop :=
  ParabolicCylinderFacts U V cPC CPC → 1 ≤ m → SoftMirror CL CR →
  ∀ r, StdAssump Fz P (q / 2) r →
    ∃ C c h0 : ℝ, 0 < C ∧ 0 < c ∧ 0 < h0 ∧ ∀ p ∈ P, ∀ X, |X - Fz.bandHi p| ≤ CL.δ0 → ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 → CL.aOf p X N ≤ 1 →
      (∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
        ∀ k : Fin (N + 1), Xs k = X → ∀ n ∈ rowsOf N, CL.η / 2 ≤ |uNode (Fz.step N) n - CL.uc p| →
          |eigVec Um k n| + |softVec CL CR p X N n| ≤ C * Real.exp (-c / Fz.step N)) ∧
      (|CL.lamL p X N| / softNorm CL CR p X N *
          |(CL.chain p X N).phi (Fz.step N) 0 2 ⌊(CL.uc p - CL.η / 2) / Fz.step N - 1 / 2⌋ / kappaBal (CL.aOf p X N)|
          ≤ C * Real.exp (-c / Fz.step N)) ∧
      (|CL.lamL p X N| / softNorm CL CR p X N *
          |(CL.chain p X N).wf 2 0 (uNode (Fz.step N) ⌊(CL.uc p - CL.η / 2) / Fz.step N - 1 / 2⌋) (Fz.step N) 1| / kappaBal (CL.aOf p X N)
          ≤ C * Real.exp (-c / Fz.step N)) ∧
      (|softKappa CL CR p X N * CR.lamL p X N| / softNorm CL CR p X N *
          |(CR.chain p X N).phi (Fz.step N) 0 2 ((N : ℤ) - ⌈(CL.uc p + CL.η / 2) / Fz.step N - 1 / 2⌉) / kappaBal (CL.aOf p X N)|
          ≤ C * Real.exp (-c / Fz.step N))

/-! ### Theorem B and its corollaries -/

section Inputs

variable {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {m q : ℕ} {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}

/-- **Theorem B** (`thm:B`, public same-order form): for a single order-`m` chart bundle `CI : ChartInputs`,
there are `C` and `h_m` with `C h_m^m < 1` such that for `h <= h_m`, all `mu in K` and every eigen-system,
`||hat G_m - U_h|| <= C h^m`, and the polar factor of `hat G_m` is orthogonal and within `2 C h^m` of `U_h`.
`hat G_m` is `compMatrix CI spl μ N Xs`. -/
def ThmB (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) (spl : Fin CI.nb → ℝ) : Prop :=
  1 ≤ m → Kidx = (m + 1) / 2 → q = 2 * Kidx → IsCompact K → HypOn F K → StdDM F K Kidx → SplicesInWindow CI spl →
    ∃ C hm : ℝ, 0 < hm ∧ C * hm ^ m < 1 ∧ ∀ μ ∈ K, ∀ N : ℕ, F.step N ≤ hm → F.step N ≤ t0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (F.jacobiMat μ N) Xs Um →
        ‖compMatrix CI spl μ N Xs - Um‖ ≤ C * F.step N ^ m ∧
        (compMatrix CI spl μ N Xs * (CFC.sqrt ((compMatrix CI spl μ N Xs)ᵀ * compMatrix CI spl μ N Xs))⁻¹)ᵀ *
            (compMatrix CI spl μ N Xs * (CFC.sqrt ((compMatrix CI spl μ N Xs)ᵀ * compMatrix CI spl μ N Xs))⁻¹) = 1 ∧
        ‖compMatrix CI spl μ N Xs * (CFC.sqrt ((compMatrix CI spl μ N Xs)ᵀ * compMatrix CI spl μ N Xs))⁻¹ - Um‖
          ≤ 2 * C * F.step N ^ m

/-- **cor:fermions** (statement; main_results.tex, proof in thmB.tex, "Free-fermion correlation matrices"): under the hypotheses of `ThmB` there are `C, h_m` with `C h_m^m < 1` such that for `h <= h_m`, `mu in K` and every eigen-system `(X, U)` of `J_h`,
`JB.FermionConcl hat G_m U (C h^m)`. Real matrices only (`JBFermion.lean`). -/
def CorFermions (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) (spl : Fin CI.nb → ℝ) : Prop :=
  1 ≤ m → Kidx = (m + 1) / 2 → q = 2 * Kidx → IsCompact K → HypOn F K → StdDM F K Kidx → SplicesInWindow CI spl →
    ∃ C hm : ℝ, 0 < hm ∧ C * hm ^ m < 1 ∧ ∀ μ ∈ K, ∀ N : ℕ, F.step N ≤ hm → F.step N ≤ t0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (F.jacobiMat μ N) Xs Um →
        FormalResearch.JB.FermionConcl (compMatrix CI spl μ N Xs) Um (C * F.step N ^ m)

/-- **cor:thb-Dm** (statement; thmB.tex, "Stability under perturbation"): under (H1)--(H3) and **only** `(D_m)`, `m >= 1`,
let `CI` be the order-`m` chart bundle of the *truncated* family `truncFamily F m`, frozen at `Kidx = ceil(m/2)`, `q = 2 Kidx`.
Then `compMatrix CI spl μ N Xt` approximates `Um` (and its polar factor and fermion correlation matrices) to `O(h^m)`. -/
def CorThbDm {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {m q : ℕ} {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}
    (CI : ChartInputs (truncFamily F m) K Kidx t0 m q U V cPC CPC) (spl : Fin CI.nb → ℝ) : Prop :=
  1 ≤ m → Kidx = (m + 1) / 2 → q = 2 * Kidx → IsCompact K → HypOn F K → DM F K m → SplicesInWindow CI spl →
    ∃ C hm : ℝ, 0 < hm ∧ C * hm ^ m < 1 ∧ ∀ μ ∈ K, ∀ N : ℕ, F.step N ≤ hm → F.step N ≤ t0 →
      ∀ (Xt : Fin (N + 1) → ℝ) (Ut : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem ((truncFamily F m).jacobiMat μ N) Xt Ut →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (F.jacobiMat μ N) Xs Um →
        ‖compMatrix CI spl μ N Xt - Um‖ ≤ C * F.step N ^ m ∧
        (compMatrix CI spl μ N Xt * (CFC.sqrt ((compMatrix CI spl μ N Xt)ᵀ * compMatrix CI spl μ N Xt))⁻¹)ᵀ *
            (compMatrix CI spl μ N Xt * (CFC.sqrt ((compMatrix CI spl μ N Xt)ᵀ * compMatrix CI spl μ N Xt))⁻¹) = 1 ∧
        ‖compMatrix CI spl μ N Xt * (CFC.sqrt ((compMatrix CI spl μ N Xt)ᵀ * compMatrix CI spl μ N Xt))⁻¹ - Um‖
          ≤ 2 * C * F.step N ^ m ∧
        FormalResearch.JB.FermionConcl (compMatrix CI spl μ N Xt) Um (C * F.step N ^ m)

end Inputs

end FormalResearch.JacobiEigenvectors.TheoremB
