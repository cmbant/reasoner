# General-Weight Constant-Term Lower Bound (`T_weak ≥ T_* + c_0^*(w,Q) - o(1)`)

## 1. The Route (Mesoscopic-Circle Proof)

We adopt and verify the **mesoscopic-circle route** (Proposal (a) in `FormalResearch/ModularBootstrap/PLAN.md`), which proves
```lean
∀ ε > 0, ∀ᶠ c in atTop, TStar c + c0StarOf prob.w hw prob - ε ≤ prob.T_weak c
```
for every `prob : FixedWeightProblem` (with `hw : 1 ≤ prob.w`) and discharges `hcomp` of `pmix_liminf_of_component_c0` (`Mixtures/O1Liminf.lean`).

This route avoids `ctl:dyadic`, `teb:quant_c1_near`, second-order Cardy/Hankel (`a_2^{(w,Q)}`, `K_{edge,1}^\varepsilon`), `FS.1` with analytic weights, and second-derivative Boas freezing, and works uniformly for either sign of `c_0^*(w,Q)`.

### Verification of the six previously unchecked points in Proposal (a)

1. **Leading dual identity at relative `O(c^{-1})` with `√c` normalisation**:
   In `cts:dual-id` (`ctu:strip`(2)), dropping `a_2^{(w,Q)}/c` and the `1/(8z)` Hankel correction leaves an `O(c^{-1})` relative error on the slit (integrating to `O(c^{-1})`) and an `O(c^{-1})` relative error inside the `E_+` integral. After multiplying by `|M̃_ε(iy(v))|^2` (`∫_0^∞ |M̃_ε|^2 dv = O(log(2/ε))`) and dividing by `C_0 √3 π / √c`, the `E_+` error is `O(c^{-1/2} log(2/ε))`. At `ε = c^{-2}`, this is `O(c^{-1/2} log c) = o(c^{-1/3})`.
2. **Coarse CFU at general `(w,Q)`**:
   On the macroscopic window `|ũ(x')| ≤ 4 c_1^2 c^{2/3}` (`|a| ≤ a_*`), parity division `1 + Ẽ_ε(s; a) = 1 + p_0(a) + (s^2 + a) Q_ε(s; a)` (with `p_1 ≡ 0`, `p_0 = O(ε |a|)`) and a single integration by parts on `(s^2 + â) Q_ε(s; a) e^{i c (â s + s^3/3)}` gives `K_edge^{ε,(w,Q)}(x'; c) = -π (Ai Bi)'(û) + O_{w,Q}(c^{-2/3})` on `Γ_SD`, plus `O_{w,Q}(c^{-1/2})` from one IBP on `Γ_arc ∪ [v_1, ∞)`. Total error `O_{w,Q}(c^{-1/2}) = o(c^{-1/3})` uniformly on `|ũ| ≤ 4 c_1^2 c^{2/3}`.
3. **Transport from `psiS` to `psiTilde` and its derivative at `a_1`**:
   By definition (`Blowup/NormLimitSAbstract.lean`), `psiS psi c g s = β · psi c g (-β s)` and `normProfileS airyExtremal s = β · normProfile airyExtremal (-β s)` with constant `β = betaTip > 0`, and `psiTildeSrc (ShiftSource.ofProblem prob) = psiTilde prob` (`Mixtures/HbSrcBridge.lean`). Thus uniform `C^1` convergence of `psiS` on closed balls (`airy_blnorm_s_src`) transfers directly by linear rescaling `u = -β s` to `psiTilde prob c_k g_k → normProfile airyExtremal` in `C^1` on every `closedBall 0 R`, with `(normProfile airyExtremal)'(a_1) = -Ai'(a_1)^2 / (2 L_*) < 0`. (Now **proved in Lean** in `NearThresholdC1.lean`.)
4. **Stationary-phase gap between `R'` and the fixed cutoff `ξ_* + δ_0`**:
   Closed by the matched region `x' ∈ [x(φ_c(-R)), ξ_* + δ_0]` (`R ~ c^{1/2}`, `δ_0` corresponding to `4 c_1^2 c^{2/3}`). On this entire interval, coarse CFU gives `K_edge^ε = -π (Ai Bi)'(-v) + O(c^{-1/2})`, Airy asymptotics give `-π (Ai Bi)'(-v) = -sin(4/3 v^{3/2}) + O(v^{-3/2}) = -sin(4/3 v^{3/2}) + O(c^{-3/4})`, and `cts:theta-cfu-match` gives `|θ̃_ε - 2π c N(x') + 4/3 v^{3/2}| = O(v'^{-1/2} (v - v')^2) = O(c^{-1/4} c^{-2/3}) = O(c^{-11/12})`. Beyond `x' ≥ ξ_* + δ_0`, fixed-`δ_0` stationary phase gives `O_{w,Q}(c^{-1})`.
5. **Polynomial-prefactor Boas growth**:
   By `constant_term_universality.tex` (line 431), `-(p - 1/2) log |x| ≤ (1/2) log^+ |x| + C_w` for every `p = w - 1 ≥ 0`, preserving the Boas strip growth bound; and with `v_0 = c^{1/3}` (`ζ_min = (2/(3π)) c^{1/2}`), `L_0 = C_L log c`, `H = C_H log c`, first-derivative freezing gives relative error `O_{w,Q}(L_0 / ζ_min) = O_{w,Q}(c^{-1/2} log c)` against `∫ |g| V / M dt ≤ 1`.
6. **Sufficiency of `η(R) = O(1)` at `R ~ c^{1/2}` in `cts:combined`**:
   - Airy residue/oscillation identity (`airy_halfdisc_rosc`): `O(R^{-3/2} η(R)) = O(c^{-3/4}) = o(c^{-1/3})`.
   - `H_+^2` kernel pairing (`fs_pairing_1`): `O(R^{-3/2} η(R)) = O(c^{-3/4}) = o(c^{-1/3})`.
   - Slit-phase window cancellation: `O(R^{-1/2} c^{-2/3} η(R) + c^{-2}) = O(c^{-11/12}) = o(c^{-1/3})`.
   - Positive-lobe truncation (`[0, R]` and `[R, A_c^2]`): via `LemmaQSrcData.part2` (`σ_c R^{1/2} = O(c^{-1/12} log c) = o(1)`), `O(R^{-12} + e^{-c_1 R^{3/2}}) = O(c^{-6}) = o(c^{-1/3})`.
   - Taper truncation `[0, v_0]` at `v_0 = c^{1/3}`: `O((v_0 / R)^{12}) = O(c^{-2}) = o(c^{-1/3})`.

---

### Numbered Steps (`A1`–`A9`)

- **A1 — PROVED IN LEAN (`GeneralWeight/NearThresholdC1.lean`)**:
  Near-threshold `C^1` rigidity `nearThreshold_psiTilde_c1` (from `isWeaklyFeasible_leastThreshold`, `att_of_upper_threshold_src`, `airy_blnorm_s_src`, and linear transport `u = -β s`) and sign-free first-node lower bound `generalWeight_nodes_lower`. (See Section 2 for verbatim statements.)

- **A2 — NEW (`GeneralWeight/OuterPhaseChart.lean`; paper: `ctu:jets`, `ctu:piece4-decay`, `cts:fold-chart`)**:
  General-weight outer phase `θ_out^{(w,Q)}` from `GoutWA` (`Mixtures/JetsG1.lean`), decay `ctu:piece4-decay`, and shifted Airy chart `(phi, uhat)` via `odd_holomorphic_factor` and `fj_inverse_chart` (`FiveTerm/LowerFoldChart.lean`).
  Target Lean statement:
  ```lean
  theorem generalWeight_lowerChart (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
      ∃ (γ0 c1 : ℝ) (phi : ℝ → ℂ → ℂ) (uhat : ℝ → ℝ → ℝ),
        0 < c1 ∧ LowerChart (c0StarOf prob.w hw prob) γ0 c1 phi uhat
  ```
  (together with the outer phase / `GoutWA` strip bounds needed by A5–A8).

- **A3 — PROVED IN LEAN (`GeneralWeight/MesoscopicCircle.lean`)**:
  Mesoscopic good-circle theorem `mesoscopic_good_circle` at `R ∈ [c^{1/2}/100, (9/400) c^{1/2}]` with `lowerEta prob phi c g R ≤ C_η` for any `prob : FixedWeightProblem` and any `LowerChart` (no violator hypothesis, arbitrary sign of `c_0`). Reuses `LemmaQSrcData.part2`/`part3`, `airy_eta_le_arcs`, `ct_area_of_zeta`, `lowerGood_wtilde_*`, `lowerGoodSet_measure`, `lowerGood_circle_of_phase`. (See Section 2 for verbatim statement.)

- **A4 — NEW (`GeneralWeight/LeadingCardyHankel.lean`; paper: `ctu:weight`, `ctu:strip`(1))**:
  Leading-order Cardy weight and edge Hankel asymptotics at relative `O(c^{-1})` for general `prob : FixedWeightProblem`, reusing `besselI0C_two_term_sharp` and `edge_hankel_exp_small`.
  Target Lean statement:
  ```lean
  theorem generalWeight_leading_cardy_hankel (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
      ∃ c0 C : ℝ, 0 < c0 ∧ 0 < C ∧ ∀ {c : ℝ}, c0 ≤ c →
        (∀ x : ℝ, xiStar ≤ x →
          |prob.cardyV (c / 12) (c * x ^ 2 / 3) / cardyLeading prob c x - 1| ≤ C / c) ∧
        (∀ b : ℂ, b ∈ stripEdgeDomain →
          ‖kernelH prob c b / hankelLeading prob c b - 1‖ ≤ C / c)
  ```

- **A5 — NEW (`GeneralWeight/LeadingDualId.lean`; paper: `cts:dual-id`, `ctu:strip`(2))**:
  Leading general-weight Cauchy dual identity without `a_2^{(w,Q)}` or `K_{edge,1}^\varepsilon`, with remainder `O_{w,Q}(c^{-1/2} log c)` at `ε = c^{-2}`.
  Target Lean statement:
  ```lean
  theorem generalWeight_leading_dual_id (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
      (Gout : ℂ → ℂ) (hGout : Gout = GoutWA ...) :
      ∃ c0 C : ℝ, 0 < c0 ∧ 0 < C ∧ ∀ {c T : ℝ} {g : ℝ → ℝ},
        c0 ≤ c → prob.IsWeaklyFeasible (c / 12) T g →
        |prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
          dualEdgeIntegral prob Gout c (c ^ (-2 : ℝ)) g| ≤
            C * c ^ (-(1 / 2 : ℝ)) * Real.log c
  ```

- **A6 — NEW (`GeneralWeight/CoarseCfuOuter.lean`; paper: `cts:kedge-local`, `cts:kedge-outer`, `cts:theta-cfu-match`)**:
  Coarse local CFU `K_edge^{ε,(w,Q)}(x'; c) = -π (Ai Bi)'(û) + O_{w,Q}(c^{-1/2})` on `|ũ| ≤ 4 c_1^2 c^{2/3}`, matched outer region `[x(φ_c(-R)), ξ_* + δ_0]`, and fixed-`δ_0` stationary phase beyond.
  Target Lean statement:
  ```lean
  theorem generalWeight_coarse_cfu_outer (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
      (Gout : ℂ → ℂ) {c0 γ0 c1 : ℝ} {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
      (hchart : LowerChart c0 γ0 c1 phi uhat) :
      ∃ cc C : ℝ, 0 < cc ∧ 0 < C ∧ ∀ {c : ℝ}, cc ≤ c →
        (∀ x' : ℝ, |uTilde c x'| ≤ 4 * c1 ^ 2 * c ^ (2 / 3 : ℝ) →
          |KedgeEps prob Gout c (c ^ (-2 : ℝ)) x' + π * airyAiBiDeriv (uhat c x')| ≤ C * c ^ (-(1 / 2 : ℝ))) ∧
        (∀ R : ℝ, MesoscopicRadiusRange c R → ∀ x' : ℝ, xOfU c (phi c (-R)).re ≤ x' →
          |KedgeEps prob Gout c (c ^ (-2 : ℝ)) x' - lowerOuterMain Gout c x'| ≤ C * c ^ (-(1 / 2 : ℝ)))
  ```

- **A7 — NEW (`GeneralWeight/MesoscopicCombined.lean`; paper: `cts:combined`)**:
  Mesoscopic combined dual identity at `R ∈ MesoscopicRadiusRange c` and `v_0 = c^{1/3}` with `η(R) ≤ C_η`, discharging `MesoscopicCombinedInput` (defined in `GeneralWeight/Assembly.lean`) via A5, A6, `airy_halfdisc_rosc`, `fs_pairing_1`, and `LemmaQSrcData.part2`.
  Target Lean statement:
  ```lean
  theorem generalWeight_mesoscopic_combined (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
      (Gout : ℂ → ℂ) {γ0 c1 : ℝ} (hc1 : 0 < c1) {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
      (hchart : LowerChart (c0StarOf prob.w hw prob) γ0 c1 phi uhat) :
      MesoscopicCombinedInput prob Gout phi uhat
  ```

- **A8 — NEW (`GeneralWeight/MesoscopicBoas.lean`; paper: `cts:boas`, `ctu:s4`)**:
  General-weight Boas lower bound at `v_0 = c^{1/3}` via `boas_local_lower` (`FiveTerm/LowerBoasResidue.lean`), the polynomial-prefactor growth bound `-(p - 1/2) log |x| ≤ (1/2) log^+ |x| + C_w`, and first-derivative freezing (`L_0 / ζ_min = O(c^{-1/2} log c)`), discharging `MesoscopicBoasInput` (defined in `GeneralWeight/Assembly.lean`).
  Target Lean statement:
  ```lean
  theorem generalWeight_mesoscopic_boas (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
      (Gout : ℂ → ℂ) {γ0 c1 : ℝ} (hc1 : 0 < c1) {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
      (hchart : LowerChart (c0StarOf prob.w hw prob) γ0 c1 phi uhat) :
      MesoscopicBoasInput prob Gout phi uhat
  ```

- **A9 — PROVED IN LEAN (`GeneralWeight/Assembly.lean`)**:
  Contradiction skeleton `generalWeight_T_weak_c0_lower_of_inputs` combining A1 and A3 with inputs A2, A7, A8 to prove `∀ ε > 0, ∀ᶠ c in atTop, TStar c + c0StarOf prob.w hw prob - ε ≤ prob.T_weak c`, and `pmix_liminf_of_mesoscopic_inputs` wiring it into `pmix_liminf_of_component_c0` (`Mixtures/O1Liminf.lean`). (See Section 2 for verbatim statements.)

---

## 2. What This Run Proved

All new Lean files live in `/home/user/scratch/agy-lean/gw1/FormalResearch/ModularBootstrap/GeneralWeight/` and are imported by the umbrella `FormalResearch/ModularBootstrap.lean`. All headline declarations carry `#guard_msgs` axiom checks verifying `[propext, Classical.choice, Quot.sound]`, and `lean_lint.py` passed cleanly across all 4,861 modules (`CI placeholder scan passed`, zero findings on `GeneralWeight`).

### Module 1: `FormalResearch/ModularBootstrap/GeneralWeight/NearThresholdC1.lean` (Step A1)

- Build: `lake build FormalResearch.ModularBootstrap.GeneralWeight.NearThresholdC1` — **succeeded** (zero errors, zero warnings).
- Axioms: `[propext, Classical.choice, Quot.sound]` (verified by `#guard_msgs`).
- Verbatim headline statements:

```lean
theorem nearThreshold_psiTilde_c1 (prob : FixedWeightProblem)
    {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {T_up : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hT_lim : Tendsto (fun n => (T_up n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 Aopt))
    (hg_up : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ T ≤ T_up n ∧ prob.IsWeaklyFeasible (c n / 12) T (g n)) :
    let t₁ : ℕ → ℝ := fun n => leastThreshold (g n)
    let u₁ : ℕ → ℝ := fun n => virasoroUT (c n) (t₁ n)
    Tendsto u₁ atTop (𝓝 (airyZero 1)) ∧
    (∀ᶠ n in atTop, prob.IsWeaklyFeasible (c n / 12) (t₁ n) (g n) ∧
      0 < prob.cardyNorm (c n / 12) (g n) ∧
      u₁ n ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar) ∧
      virasoroDeltaChart (c n) (u₁ n) = t₁ n ∧
      (psiTilde prob (c n) (g n) (u₁ n : ℂ)).re = 0 ∧
      (∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
        (deriv (psiTilde prob (c n) (g n)) (x : ℂ)).re ≤ -gwSlopeKappa) ∧
      (∀ x : ℝ, |x| ≤ virasoroAC (c n) ^ 2 → (psiTilde prob (c n) (g n) (x : ℂ)).im = 0) ∧
      (∀ x : ℝ, |x| ≤ virasoroAC (c n) ^ 2 → x ≤ u₁ n →
        0 ≤ (psiTilde prob (c n) (g n) (x : ℂ)).re))
```

```lean
theorem generalWeight_nodes_lower (prob : FixedWeightProblem) (phi : ℝ → ℂ → ℂ)
    {c Rm R u₁ : ℝ} {N : ℕ} {g : ℝ → ℝ}
    (hρ : ∃ ρ : ℝ, Rm < ρ ∧ DifferentiableOn ℂ (phi c) (ball 0 ρ))
    (him_phi : ∀ x : ℝ, |x| ≤ Rm → (phi c (x : ℂ)).im = 0)
    (hclose : ∀ u : ℂ, ‖u‖ ≤ Rm → ‖phi c u - u‖ ≤ 1 ∧ ‖deriv (phi c) u - 1‖ ≤ 1 / 2)
    (hA : Rm + 1 ≤ virasoroAC c ^ 2)
    (hdiff_psi : ∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
      DifferentiableAt ℂ (psiTilde prob c g) (x : ℂ))
    (hder_psi : ∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
      (deriv (psiTilde prob c g) (x : ℂ)).re ≤ -gwSlopeKappa)
    (hu₁_mem : u₁ ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar))
    (hpsi_u1 : (psiTilde prob c g (u₁ : ℂ)).re = 0)
    (hpsi_im : ∀ x : ℝ, |x| ≤ virasoroAC c ^ 2 → (psiTilde prob c g (x : ℂ)).im = 0)
    (hpsi_nn : ∀ x : ℝ, |x| ≤ virasoroAC c ^ 2 → x ≤ u₁ → 0 ≤ (psiTilde prob c g (x : ℂ)).re)
    (hphi_lo : airyZero 1 - quantC1DeltaStar ≤ (phi c (airyZero 1 : ℂ)).re)
    (hphi_hi : (phi c (airyZero 1 : ℂ)).re ≤ u₁)
    (hgood : ∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ |airyZero n| < R))
    (hR : R ≤ Rm) (hRa : 2 * |airyZero 1| ≤ R) :
    (1 / 4) * gwSlopeKappa * (u₁ - (phi c (airyZero 1 : ℂ)).re) / airyAi' (airyZero 1) ^ 2 ≤
      lowerPNodes N (lowerH prob phi c g R)
```

### Module 2: `FormalResearch/ModularBootstrap/GeneralWeight/MesoscopicCircle.lean` (Step A3)

- Build: `lake build FormalResearch.ModularBootstrap.GeneralWeight.MesoscopicCircle` — **succeeded** (zero errors, zero warnings).
- Axioms: `[propext, Classical.choice, Quot.sound]` (verified by `#guard_msgs`).
- Verbatim headline statement:

```lean
def MesoscopicRadiusRange (c R : ℝ) : Prop :=
  c ^ (1 / 2 : ℝ) / 100 ≤ R ∧ R ≤ (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ)

theorem mesoscopic_good_circle (prob : FixedWeightProblem)
    {c0 γ0 c1 : ℝ} {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
    (hc1_pos : 0 < c1) (hchart : LowerChart c0 γ0 c1 phi uhat) :
    ∃ cc C_η : ℝ, 0 < cc ∧ 0 < C_η ∧
      ∀ {c T : ℝ} {g : ℝ → ℝ}, cc ≤ c → prob.IsWeaklyFeasible (c / 12) T g →
        ∃ (N : ℕ) (R : ℝ), LowerGoodCircle N R ∧ MesoscopicRadiusRange c R ∧
          lowerEta prob phi c g R ≤ C_η
```

### Module 3: `FormalResearch/ModularBootstrap/GeneralWeight/Assembly.lean` (Step A9)

- Build: `lake build FormalResearch.ModularBootstrap.GeneralWeight.Assembly` — **succeeded** (zero errors, zero warnings).
- Axioms: `[propext, Classical.choice, Quot.sound]` (verified by `#guard_msgs` on both headlines).
- Verbatim headline statements:

```lean
def mesoscopicBand (prob : FixedWeightProblem) (Gout : ℂ → ℂ)
    (phi : ℝ → ℂ → ℂ) (uhat : ℝ → ℝ → ℝ) (c R : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (virasoroDeltaChart c (-(c ^ (1 / 3 : ℝ)))),
    lowerTaper phi uhat c R t *
      (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
      (1 + 2 * lowerSc Gout c (√(3 * t / c)))

def MesoscopicCombinedInput (prob : FixedWeightProblem) (Gout : ℂ → ℂ)
    (phi : ℝ → ℂ → ℂ) (uhat : ℝ → ℝ → ℝ) : Prop :=
  ∀ C_η : ℝ, 0 < C_η →
    ∀ η : ℝ, 0 < η →
    ∀ᶠ c : ℝ in atTop, ∀ (T : ℝ) (g : ℝ → ℝ),
      prob.IsWeaklyFeasible (c / 12) T g →
      T ≤ virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar) →
      ∀ (N : ℕ) (R : ℝ), LowerGoodCircle N R → MesoscopicRadiusRange c R →
        lowerEta prob phi c g R ≤ C_η →
        |lowerPNodes N (lowerH prob phi c g R) +
          prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
          mesoscopicBand prob Gout phi uhat c R g| ≤ η * c ^ (-(1 / 3 : ℝ))

def MesoscopicBoasInput (prob : FixedWeightProblem) (Gout : ℂ → ℂ)
    (phi : ℝ → ℂ → ℂ) (uhat : ℝ → ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ᶠ c : ℝ in atTop, ∀ (T : ℝ) (g : ℝ → ℝ),
      prob.IsWeaklyFeasible (c / 12) T g →
      T ≤ virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar) →
      ∀ (N : ℕ) (R : ℝ), LowerGoodCircle N R → MesoscopicRadiusRange c R →
        -(η * c ^ (-(1 / 3 : ℝ))) ≤ mesoscopicBand prob Gout phi uhat c R g

theorem generalWeight_T_weak_c0_lower_of_inputs (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
    (Gout : ℂ → ℂ) {γ0 c1 : ℝ} (hc1_pos : 0 < c1)
    {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
    (hchart : LowerChart (c0StarOf prob.w hw prob) γ0 c1 phi uhat)
    (hcomb : MesoscopicCombinedInput prob Gout phi uhat)
    (hboas : MesoscopicBoasInput prob Gout phi uhat) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      TStar c + c0StarOf prob.w hw prob - ε ≤ prob.T_weak c

theorem pmix_liminf_of_mesoscopic_inputs (M : MixtureData)
    (Gout : Fin M.s → ℂ → ℂ) (γ0 c1 : Fin M.s → ℝ) (hc1 : ∀ i, 0 < c1 i)
    (phi : Fin M.s → ℝ → ℂ → ℂ) (uhat : Fin M.s → ℝ → ℝ → ℝ)
    (hchart : ∀ i, LowerChart (c0StarOf (M.Q i).w (M.Q i).hw (M.Q i))
      (γ0 i) (c1 i) (phi i) (uhat i))
    (hcomb : ∀ i, MesoscopicCombinedInput (M.Q i) (Gout i) (phi i) (uhat i))
    (hboas : ∀ i, MesoscopicBoasInput (M.Q i) (Gout i) (phi i) (uhat i)) :
    let c0 : Fin M.s → ℝ := fun i => c0StarOf (M.Q i).w (M.Q i).hw (M.Q i)
    let m0 := Finset.univ.inf' ⟨⟨0, M.hs⟩, Finset.mem_univ _⟩ (fun i => c0 i - 12 * xiBar * M.r i)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      m0 - ε ≤ M.toSource.T_weak c - TStar c ∧ M.toSource.T_weak c - TStar c ≤ M.toSource.T_V c - TStar c) ∧
    (m0 ≤ Filter.liminf (fun c : ℝ => M.toSource.T_weak c - TStar c) atTop ∧
      Filter.liminf (fun c : ℝ => M.toSource.T_weak c - TStar c) atTop ≤
        Filter.liminf (fun c : ℝ => M.toSource.T_V c - TStar c) atTop)
```

### Soundness of the Three Input Contracts (`LowerChart`, `MesoscopicCombinedInput`, `MesoscopicBoasInput`)

- **`LowerChart (c0StarOf prob.w hw prob) γ0 c1 phi uhat` (Step A2)**: Checked `FiveTerm/LowerMainDefs.lean` (`L71–L80`) and `FiveTerm/LowerChartMain.lean`. `LowerChart` contains **no Virasoro-only object**: its only constants are the universal fold-tip constants `lowerRmax c1 c = (9/4) c1² c^{2/3}`, `cStar = β_tip⁻¹`, and `airyZero 1`, while `c0`, `γ0`, `c1`, `phi`, `uhat` are all parameters. For general `(w, Q)`, `GoutWA` (`Mixtures/JetsG1.lean`) is holomorphic, zero-free, real-symmetric at `0` with `GoutWA(0) = 1` and `(log GoutWA)'(0) = g1OutWA = g1(w, Q)` (`g1OutWA_eq` in `Mixtures/PmixJets.lean`), so `c0StarOf prob.w hw prob = alphaTip * g1(w, Q)` gives the exact `c^{-1/3}` term and `γ0 := (ψ_0'(0)).re` exists for every `(w, Q)` (no closed form for `γ0` is needed). Thus Step A2 can discharge `LowerChart (c0StarOf prob.w hw prob) γ0 c1 phi uhat` directly by parameterising `LowerChartMain.lean` over `GoutWA`.
- **`MesoscopicCombinedInput` (Step A7; `cts:combined`, `cts:rosc-uncond`(4), `cts:dual-id`, `ctu:strip`(2))**: Restricted to `T ≤ virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar)` (which is the weakest clean Airy-edge upper bound, strictly weaker than `u₁ ∈ [a₁ - δ_*, a₁ + δ_*]` and implying `T ≤ Δ(-virasoroAThr)` as in `FiveTerm/LowerMain.lean`). Under `prob.IsWeaklyFeasible (c / 12) T g` and `lowerEta ≤ C_η` at `R ∈ MesoscopicRadiusRange c`, the leading dual identity (Step A5) contributes `O_{w,Q}(c^{-1/2} log c)`, `LemmaQSrcData.part2` bounds the positive-lobe and `[R, A_c²]` tails by `O(c^{-6})`, the taper truncation `[0, v₀]` (`v₀ = c^{1/3}`) contributes `O((v₀ / R)^{12}) = O(c^{-2})` against `∫ |g| V / M = 1`, and `airy_halfdisc_rosc` + `fs_pairing_1` + coarse CFU (Step A6) bound the contour, pairing, and slit-phase errors by `O(c^{-3/4})`; all are `o(c^{-1/3})`.
- **`MesoscopicBoasInput` (Step A8; `cts:boas`, `ctu:s4`)**: Restricted to the same threshold bound `T ≤ virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar)`. Because `virasoroDeltaChart c` is strictly decreasing and `-(c^{1/3}) < airyZero 1 - quantC1DeltaStar` for all large `c`, this guarantees `g t ≥ 0` on the entire Boas integration domain `t > virasoroDeltaChart c (-(c^{1/3}))` plus a left buffer of width `≳ c^{1/3}` in `u` (far larger than the Boas averaging window `L₀ = C_L log c` in `ζ`, which is `O(c^{1/6} log c)` in `u`). Together with `∫ |g| V / M = 1` and the polynomial-prefactor strip growth bound `-(p - 1/2) log |x| ≤ (1/2) log^+ |x| + C_w`, `boas_local_lower` and first-derivative freezing at `ζ_min = (2/(3π)) c^{1/2}` yield `mesoscopicBand ≥ -C_{w,Q} c^{-1/2} log c = -o(c^{-1/3})`.

### Umbrella Build & Lint

- `python3 /home/user/QIprojects/.claude/skills/lean/scripts/lean_lint.py --root /home/user/scratch/agy-lean/gw1`: **passed** (`4861 modules scanned; CI placeholder scan passed`, 0 findings on `GeneralWeight`).
- `lake build FormalResearch.ModularBootstrap`: **Build completed successfully (23729 jobs)** (zero errors/warnings on `GeneralWeight.*` and `ModularBootstrap`).

---

## 3. Recommended Next Run

Formalise the next 2–3 self-contained steps in `FormalResearch/ModularBootstrap/GeneralWeight/`:

1. **Step A2 (`GeneralWeight/OuterPhaseChart.lean`)**:
   - Build the general-weight outer phase `θ_out^{(w,Q)}` from `GoutWA` (`Mixtures/JetsG1.lean`) and `g1OutWA_eq` (`Mixtures/PmixJets.lean`).
   - Prove the shifted Airy chart `LowerChart (c0StarOf prob.w hw prob) γ0 c1 phi uhat` by parameterising `FiveTerm/LowerChartMain.lean` over `GoutWA` (reusing `odd_holomorphic_factor` and `fj_inverse_chart` in `FiveTerm/LowerFoldChart.lean`), together with the outer-phase decay `ctu:piece4-decay`.
2. **Step A4 (`GeneralWeight/LeadingCardyHankel.lean`)**:
   - Prove the leading-order `ctu:weight` and `ctu:strip`(1) asymptotics at relative `O(c^{-1})` for general `prob : FixedWeightProblem`, reusing `besselI0C_two_term_sharp` and `edge_hankel_exp_small`.
3. **Step A5 (`GeneralWeight/LeadingDualId.lean`)** (if time permits in the same run):
   - Prove the leading general-weight Cauchy dual identity with remainder `O_{w,Q}(c^{-1/2} log c)` at `ε = c^{-2}`.

No errors were found in the paper (`constant_term_universality.tex`, `constant_term_lower.tex`) or in `FormalResearch/ModularBootstrap/PLAN.md`.
