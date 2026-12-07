module

public import FormalResearch.ModularBootstrap.Spin.SpinDRPremise
public import FormalResearch.ModularBootstrap.Upper.Rigidity.SpectrumCorollaryPaper

/-!
# Corollary SD-R (`sd:R`) in the paper's form

Paper II, `CFT/modular_bootstrap/paper/spinning_dual.tex`, Corollary SD-R: resolving spin does not change the
Airy distribution of dimensions.

`SDRConclusion S` is the conclusion of the corollary for `S : SpinMarginalData` (a sequence `c_j → ∞`,
`c_j ≥ 25`, `τ_j > 0`, `B_j ≥ 0`, with spinning crossing measures `ν_j` on `E_{B_j} ∩ {t_L + t_R ≥ τ_j}`
satisfying `(sd:eSD1)`, and the scalar gap hypothesis (Gap): `τ_j ≥ T_*(c'_j) - o(c_j'^{1/3})`, written
`GapCondition`), with `c'_j = c_j - 1` and `ν_j^{rad} = spinRadMarginal ν_j`:

1. `ν_j^{rad}` is a scalar (Virasoro, `w = 1`) crossing measure carried by `[τ_j, ∞)`;
2. the conclusion of Theorem `Σ` for the marginals (`SigmaConclusion`), in particular the vague convergence
   `u_*(dν_j^{rad}/(ρ_C J)) → Σ_k δ_{a_k}/Ai'(a_k)²` (`spectralMeasure`);
3. every conclusion of `sr:cor` (`SrCorConclusion`);
4. `η_j = T_V(c'_j) - τ_j ≥ 0`; the normalised first-cluster mean absolute displacement from `T_V` is `O(η_j)`
   and each later fixed cluster has mean squared displacement `O(c_j'^{1/3} η_j)` from a common real thermal
   node `t^*_{k,c'_j}` (the node is a double zero of every weak extremal, and `u(t^*) → a_{k+1}`);
5. under `τ_j ≥ T_*(c'_j) - C_- log c'_j` the first displacement is `O(log c'_j)` and the later root mean
   square displacements are `O(c_j'^{1/6} √(log c'_j))`.

`sd_R_paper` has three parts: (i) `∀ S, SDRConclusion S`; (ii) the near-optimality paragraph: for closed
swap-invariant `Ω_j ⊆ E_{B_j}` containing the Liouville quadrant `E_0` or the integer-spin cone `Ω_0^ℤ` and
`liminf (τ_j - T^𝓑_{Ω_j})/c_j'^{1/3} ≥ 0`, (Gap) holds and `SDRConclusion` follows; the integer-spin case
uses the certificate hypotheses `SpinZAuxEnclosure`, `SpinZEnclosures` of `isl:main`; (iii) the rates at the
continuous-spin optimum `τ_j = τ_max(Ω_L)` (`sdR_rates_at_optimum`, from `sdR_concentration_at_optimum`).

Differences from the TeX.  The measures need not be carried by `Ω_j` or be closed (the support is `E_{B_j} ∩
{t_L + t_R ≥ τ_j}`, as in the TeX hypotheses; closedness of the support is not used).  The hypotheses are
for all `j`, not eventually, in `SpinMarginalData` (`c_j ≥ 25`, `τ_j > 0`, `B_j ≥ 0`): finitely many terms
do not affect the conclusions.  The window radii are `r > 0` isolating one Airy node, as in
`sr:cor`.  The quantified constants `C`, `m` of the concentration bounds are existential, as `O(.)`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.Spin.SpinZ FormalResearch.ModularBootstrap.FixedWeightTip

/-- `√M ≤ C^{1/2} x^{1/6} L^{1/2}` from `M ≤ C x^{1/3} L` (`0 ≤ C`). -/
lemma sqrt_le_of_le_rpow {M C x L : ℝ} (hx : 0 < x) (hC : 0 ≤ C)
    (hM : M ≤ C * x ^ ((1 : ℝ) / 3) * L) :
    Real.sqrt M ≤ Real.sqrt C * x ^ ((1 : ℝ) / 6) * Real.sqrt L := by
  have hy : 0 ≤ x ^ ((1 : ℝ) / 6) := (Real.rpow_pos_of_pos hx _).le
  have e : x ^ ((1 : ℝ) / 3) = (x ^ ((1 : ℝ) / 6)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  rw [e] at hM
  refine (Real.sqrt_le_sqrt hM).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC, Real.sqrt_sq hy]

/-- The conclusion of Corollary SD-R for a sequence of dimension marginals (see the module docstring). -/
def SDRConclusion (S : SpinMarginalData) : Prop :=
  (∀ j, ∃ m : AdmissibleCrossingMeasure virasoroProblem (S.cp j / 12),
      m.ν = spinRadMarginal (S.meas j).ν ∧ m.ν (Ici (S.τ j))ᶜ = 0) ∧
  SigmaConclusion (fun j => spectralMeasure virasoroProblem (S.cp j) (spinRadMarginal (S.meas j).ν)) ∧
  IsVagueLimit atTop
    (fun j => spectralMeasure virasoroProblem (S.cp j) (spinRadMarginal (S.meas j).ν)) airyMeasure ∧
  SrCorConclusion virasoroProblem S.cp (fun j => spinRadMarginal (S.meas j).ν) ∧
  (∀ j, 0 ≤ S.eta j) ∧
  (∀ {r : ℝ}, 0 < r → (∀ k, k ≠ 0 → 2 * r ≤ |airyNode k - airyNode 0|) →
    ∃ C m : ℝ, 0 < C ∧ 0 < m ∧ ∀ᶠ j in atTop,
      m ≤ clusterMass (S.cp j) (S.rad j).ν (airyNode 0) r ∧
      clusterMean (S.cp j) (S.rad j).ν (airyNode 0) r
        (fun t => |t - virasoroProblem.T_V (S.cp j)|) ≤ C * S.eta j) ∧
  (∀ k : ℕ, 1 ≤ k → ∃ tStar : ℕ → ℝ,
    Tendsto (fun j => uAiry (S.cp j) (tStar j)) atTop (𝓝 (airyNode k)) ∧
    (∀ᶠ j in atTop, ∀ gs : ℝ → ℝ,
      IsWeakExtremal virasoroProblem (S.cp j) ∅ (virasoroProblem.T_V (S.cp j)) gs →
      gs (tStar j) = 0 ∧
        analyticOrderNatAt (psiTilde virasoroProblem (S.cp j) gs) (chartUT (S.cp j) (tStar j) : ℂ) =
          2) ∧
    ∀ {r : ℝ}, 0 < r → (∀ i, i ≠ k → 2 * r ≤ |airyNode i - airyNode k|) →
      ∃ C m : ℝ, 0 < C ∧ 0 < m ∧ ∀ᶠ j in atTop,
        m ≤ clusterMass (S.cp j) (S.rad j).ν (airyNode k) r ∧
        clusterMean (S.cp j) (S.rad j).ν (airyNode k) r (fun t => (t - tStar j) ^ 2) ≤
          C * (S.cp j) ^ ((1 : ℝ) / 3) * S.eta j) ∧
  (∀ {Cm : ℝ}, 0 ≤ Cm → S.LogGap Cm →
    (∀ {r : ℝ}, 0 < r → (∀ k, k ≠ 0 → 2 * r ≤ |airyNode k - airyNode 0|) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
        clusterMean (S.cp j) (S.rad j).ν (airyNode 0) r
          (fun t => |t - virasoroProblem.T_V (S.cp j)|) ≤ C * Real.log (S.cp j)) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ tStar : ℕ → ℝ,
      Tendsto (fun j => uAiry (S.cp j) (tStar j)) atTop (𝓝 (airyNode k)) ∧
      ∀ {r : ℝ}, 0 < r → (∀ i, i ≠ k → 2 * r ≤ |airyNode i - airyNode k|) →
        ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ᶠ j in atTop,
          clusterMean (S.cp j) (S.rad j).ν (airyNode k) r (fun t => (t - tStar j) ^ 2) ≤
            C * (S.cp j) ^ ((1 : ℝ) / 3) * Real.log (S.cp j) ∧
          Real.sqrt (clusterMean (S.cp j) (S.rad j).ν (airyNode k) r (fun t => (t - tStar j) ^ 2)) ≤
            C' * (S.cp j) ^ ((1 : ℝ) / 6) * Real.sqrt (Real.log (S.cp j)))

/-- **`sd:R` under (Gap):** every `SpinMarginalData` has `SDRConclusion`. -/
theorem sdR_conclusion (S : SpinMarginalData) : SDRConclusion S := by
  have hvag := S.vague
  have hsig := spinDR S.c S.τ S.B S.tendsto_c S.c_ge S.τ_pos S.B_nn S.gap S.meas
  refine ⟨fun j => ⟨S.rad j, S.rad_ν j, S.rad_supp_tau j⟩, hsig, hvag, ?_, S.eta_nonneg,
    fun {r} hr hsep => S.first_cluster hr hsep, fun k hk => S.later_cluster k hk, ?_⟩
  · exact srCor_of_vague S.tendsto_cp S.cp_pos (fun j => by
      have := S.shift_le j; linarith) S.isLocallyFinite_mu hvag
  · intro Cm hCm hlog
    refine ⟨fun {r} hr hsep => S.first_cluster_log hCm hlog hr hsep, fun k hk => ?_⟩
    obtain ⟨tStar, h1, h3⟩ := S.later_cluster_log hCm hlog k hk
    refine ⟨tStar, h1, fun {r} hr hsep => ?_⟩
    obtain ⟨C, hC, h⟩ := h3 hr hsep
    refine ⟨C, Real.sqrt C, hC, Real.sqrt_pos.2 hC, ?_⟩
    filter_upwards [h] with j hj
    exact ⟨hj, sqrt_le_of_le_rpow (S.cp_pos j) hC.le hj⟩

/-- Eventual statements can be shifted by a fixed number of indices. -/
lemma eventually_shift {P Q : ℕ → Prop} (N : ℕ) (hPQ : ∀ j, P j → Q (j + N))
    (h : ∀ᶠ j in atTop, P j) : ∀ᶠ j in atTop, Q j := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨a + N, fun b hb => ?_⟩
  have := hPQ (b - N) (ha (b - N) (by omega))
  rwa [Nat.sub_add_cancel (by omega)] at this

/-- **`sd:R`, rates at the continuous-spin optimum** (`τ_j = τ_max(Ω_L)`, Theorem S4), for every `c_j → ∞`
and every sequence of spinning crossing measures carried by `Ω_L(τ_max(c_j))` (no lower bound `c_j ≥ c₁` is
needed: finitely many terms are dropped): the normalised first-cluster mean absolute displacement from
`T_V(c'_j)` is `O(log c'_j)`; each later fixed cluster has mean squared displacement `O(c_j'^{1/3} log c'_j)`
and root mean square displacement `O(c_j'^{1/6} √(log c'_j))` from the common real thermal node. -/
theorem sdR_rates_at_optimum (cSeq : ℕ → ℝ) (hc : Tendsto cSeq atTop atTop)
    (meas : ∀ j, SpinCrossingMeasureOn ((cSeq j - 1) / 12)
      (liouvilleCone (spinTauMax ((cSeq j - 1) / 12) liouvilleCone))) :
    (∀ {r : ℝ}, 0 < r → (∀ i, i ≠ 0 → 2 * r ≤ |airyNode i - airyNode 0|) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
        clusterMean (cSeq j - 1) (spinRadMarginal (meas j).ν) (airyNode 0) r
          (fun t => |t - virasoroProblem.T_V (cSeq j - 1)|) ≤ C * Real.log (cSeq j - 1)) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ tStar : ℕ → ℝ,
      Tendsto (fun j => uAiry (cSeq j - 1) (tStar j)) atTop (𝓝 (airyNode k)) ∧
      ∀ {r : ℝ}, 0 < r → (∀ i, i ≠ k → 2 * r ≤ |airyNode i - airyNode k|) →
        ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ᶠ j in atTop,
          clusterMean (cSeq j - 1) (spinRadMarginal (meas j).ν) (airyNode k) r
            (fun t => (t - tStar j) ^ 2) ≤
            C * (cSeq j - 1) ^ ((1 : ℝ) / 3) * Real.log (cSeq j - 1) ∧
          Real.sqrt (clusterMean (cSeq j - 1) (spinRadMarginal (meas j).ν) (airyNode k) r
            (fun t => (t - tStar j) ^ 2)) ≤
            C' * (cSeq j - 1) ^ ((1 : ℝ) / 6) * Real.sqrt (Real.log (cSeq j - 1)) := by
  obtain ⟨c₁, Cm, hc1, hCm, h⟩ := sdR_concentration_at_optimum
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually_ge_atTop c₁)
  obtain ⟨h0, hk⟩ := h (fun j => cSeq (j + N)) (hc.comp (tendsto_add_atTop_nat N))
    (fun j => hN (j + N) (by omega)) (fun j => meas (j + N))
  refine ⟨fun {r} hr hsep => ?_, fun k hk1 => ?_⟩
  · obtain ⟨C, hC, hev⟩ := h0 hr hsep
    exact ⟨C, hC, eventually_shift N (fun j hj => hj) hev⟩
  · obtain ⟨tS, ht, hr'⟩ := hk k hk1
    refine ⟨fun j => tS (j - N), ?_, fun {r} hr hsep => ?_⟩
    · refine (ht.comp (tendsto_sub_atTop_nat N)).congr' ?_
      filter_upwards [eventually_ge_atTop N] with j hj
      show uAiry (cSeq (j - N + N) - 1) (tS (j - N)) = uAiry (cSeq j - 1) (tS (j - N))
      rw [Nat.sub_add_cancel hj]
    · obtain ⟨C, hC, hev⟩ := hr' hr hsep
      refine ⟨C, Real.sqrt C, hC, Real.sqrt_pos.2 hC, ?_⟩
      have hev' := eventually_shift N (Q := fun j => clusterMean (cSeq j - 1)
          (spinRadMarginal (meas j).ν) (airyNode k) r (fun t => (t - tS (j - N)) ^ 2) ≤
            C * (cSeq j - 1) ^ ((1 : ℝ) / 3) * Real.log (cSeq j - 1))
        (fun j hj => by rw [Nat.add_sub_cancel]; exact hj) hev
      filter_upwards [hev', hc.eventually_gt_atTop 1] with j hj hj1
      exact ⟨hj, sqrt_le_of_le_rpow (by linarith) hC.le hj⟩

/-- **Corollary SD-R (`sd:R`), in the paper's form.**
(i) Under (Gap) every sequence of dimension marginals has `SDRConclusion`.
(ii) The near-optimality paragraph: for closed swap-invariant `Ω_j ⊆ E_{B_j}` containing the Liouville
quadrant `E_0` or the integer-spin cone `Ω_0^ℤ`, with `liminf (τ_j - T^𝓑_{Ω_j})/c_j'^{1/3} ≥ 0` (written
`∀ δ > 0, ∀ᶠ j, T^𝓑_{Ω_j} - δ c_j'^{1/3} ≤ τ_j`, `T^𝓑_Ω = spinCertifiedThr ((c-1)/12) Ω ∅`), (Gap)
holds, hence `SDRConclusion` for every sequence of spinning crossing measures on `E_{B_j} ∩ {t_L + t_R ≥ τ_j}`;
the integer-spin case rests on the SPIN-Z certificate hypotheses `E`, `E'` (`isl:main`).
(iii) The concentration rates at the continuous-spin optimum, any `c_j → ∞` (`sdR_rates_at_optimum`). -/
theorem sd_R_paper (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    (∀ S : SpinMarginalData, SDRConclusion S) ∧
    (∀ (c τ B : ℕ → ℝ) (Ω : ℕ → Set (ℝ × ℝ)) (hc : Tendsto c atTop atTop)
      (hc25 : ∀ j, 25 ≤ c j) (hτ : ∀ j, 0 < τ j) (hB : ∀ j, 0 ≤ B j),
      (∀ᶠ j in atTop, IsClosed (Ω j) ∧ IsSwapInvariantSet (Ω j) ∧ Ω j ⊆ spinConeB (B j)) →
      ((∀ᶠ j in atTop, spinConeB 0 ⊆ Ω j) ∨ (∀ᶠ j in atTop, integerSpinCone 0 ⊆ Ω j)) →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
        spinCertifiedThr ((c j - 1) / 12) (Ω j) ∅ - δ * (c j - 1) ^ ((1 : ℝ) / 3) ≤ τ j) →
      ∀ meas : ∀ j, SpinCrossingMeasureOn ((c j - 1) / 12)
        (spinConeB (B j) ∩ {p : ℝ × ℝ | τ j ≤ p.1 + p.2}),
      ∃ hgap : GapCondition (fun j => c j - 1) τ,
        SDRConclusion (SpinMarginalData.mk c τ B hc hc25 hτ hB hgap meas)) ∧
    (∀ (cSeq : ℕ → ℝ), Tendsto cSeq atTop atTop →
      ∀ (meas : ∀ j, SpinCrossingMeasureOn ((cSeq j - 1) / 12)
        (liouvilleCone (spinTauMax ((cSeq j - 1) / 12) liouvilleCone))),
        (∀ {r : ℝ}, 0 < r → (∀ i, i ≠ 0 → 2 * r ≤ |airyNode i - airyNode 0|) →
          ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
            clusterMean (cSeq j - 1) (spinRadMarginal (meas j).ν) (airyNode 0) r
              (fun t => |t - virasoroProblem.T_V (cSeq j - 1)|) ≤ C * Real.log (cSeq j - 1)) ∧
        ∀ k : ℕ, 1 ≤ k → ∃ tStar : ℕ → ℝ,
          Tendsto (fun j => uAiry (cSeq j - 1) (tStar j)) atTop (𝓝 (airyNode k)) ∧
          ∀ {r : ℝ}, 0 < r → (∀ i, i ≠ k → 2 * r ≤ |airyNode i - airyNode k|) →
            ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ᶠ j in atTop,
              clusterMean (cSeq j - 1) (spinRadMarginal (meas j).ν) (airyNode k) r
                (fun t => (t - tStar j) ^ 2) ≤
                C * (cSeq j - 1) ^ ((1 : ℝ) / 3) * Real.log (cSeq j - 1) ∧
              Real.sqrt (clusterMean (cSeq j - 1) (spinRadMarginal (meas j).ν) (airyNode k) r
                (fun t => (t - tStar j) ^ 2)) ≤
                C' * (cSeq j - 1) ^ ((1 : ℝ) / 6) * Real.sqrt (Real.log (cSeq j - 1))) := by
  refine ⟨sdR_conclusion, ?_, fun cSeq hc meas => sdR_rates_at_optimum cSeq hc meas⟩
  intro c τ B Ω hc hc25 hτ hB hΩ hcone hnear meas
  have hgap : GapCondition (fun j => c j - 1) τ := by
    rcases hcone with hq | hq
    · exact gapCondition_of_nearOpt_quadrant hc hB hΩ hq hnear
    · exact gapCondition_of_nearOpt_int E E' hc hB hΩ hq hnear
  exact ⟨hgap, sdR_conclusion _⟩

/-- info: 'FormalResearch.ModularBootstrap.Spin.sdR_conclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sdR_conclusion

/-- info: 'FormalResearch.ModularBootstrap.Spin.sdR_rates_at_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sdR_rates_at_optimum

/-- info: 'FormalResearch.ModularBootstrap.Spin.sd_R_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sd_R_paper

end FormalResearch.ModularBootstrap.Spin
