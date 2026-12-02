module

public import FormalResearch.ModularBootstrap.Spin.SpinDRConc
public import FormalResearch.ModularBootstrap.Spin.SpinS4Assembly

/-!
# `sd:R` concentration clause at the continuous-spin optimum (rates)

Theorem S4 (`spinS4`) gives, for `c ≥ c₁`, the maximal gap `τ_max = spinTauMax a Ω_L` of the Liouville cone with
`τ_max ≥ T_*(c - 1) - C_- log(c - 1)` and attainment (`optimum_logGap`). Hence a sequence of spinning crossing
measures carried by `Ω_L(τ_max(c_j))` has (Gap), `LogGap`, and (`sdR_concentration_at_optimum`) the rates of
the TeX: first-cluster mean absolute displacement `O(log c'_j)`, later-cluster mean squared displacement
`O(c_j'^{1/3} log c'_j)` about the common node (root mean square `O(c_j'^{1/6} √(log c'_j))`).

Match with the TeX (`spinning_dual.tex`, `sd:R`): `c'_j = c_j - 1`; the cone is the Liouville quadrant
(`B_j = 0`, `liouvilleCone`); "at the continuous-spin optimum" means `τ_j = τ_max(Ω_L)`, the sup of the gaps of
spinning crossing measures on `Ω_L` (existence of a measure there is `spinS4`); the displacement notions are
those of `Spin/SpinDRConc` (`clusterMean`, window radius isolating one node). The constant `c₁` and the
S4 constant `C_-` are existential, as in `spinS4`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.Upper.Rigidity

/-- **Theorem S4 at the optimum, in the form used by `sd:R`:** for `c ≥ c₁`, `τ_max(Ω_L) > 0` and
`τ_max(Ω_L) ≥ T_*(c - 1) - C_- log(c - 1)`. -/
theorem optimum_logGap : ∃ c₁ Cm : ℝ, 25 ≤ c₁ ∧ 0 ≤ Cm ∧ ∀ {c : ℝ}, c₁ ≤ c →
    0 < spinTauMax ((c - 1) / 12) liouvilleCone ∧
      TStar (c - 1) - Cm * Real.log (c - 1) ≤ spinTauMax ((c - 1) / 12) liouvilleCone := by
  obtain ⟨Cminus, Cplus, c₁, hCm, hCp, hc1, h⟩ := spinS4
  refine ⟨c₁, Cminus, by linarith, hCm.le, fun {c} hc => ?_⟩
  obtain ⟨hT, hL, -, -, -, -, -, hLeq, -⟩ := h hc
  have hTS := TStar_add_div_twelve (c - 1)
  have hge : TStar (c - 1) - Cminus * Real.log (c - 1) ≤ spinTauMax ((c - 1) / 12) liouvilleCone := by
    linarith only [hL, hLeq, hTS, show spinDeltaL c = (c - 1) / 12 + spinTauMax ((c - 1) / 12) liouvilleCone
      from hLeq]
  refine ⟨lt_of_lt_of_le ?_ hge, hge⟩
  unfold TStar
  simpa only using hT

/-- A crossing sequence carried by the Liouville slices `Ω_L(τ_max(c_j))` is `SpinMarginalData` (with
(Gap) discharged by `optimum_logGap`). -/
noncomputable def optimumData {c₁ Cm : ℝ} (hc25 : 25 ≤ c₁) (hCm : 0 ≤ Cm)
    (hopt : ∀ {c : ℝ}, c₁ ≤ c →
      0 < spinTauMax ((c - 1) / 12) liouvilleCone ∧
        TStar (c - 1) - Cm * Real.log (c - 1) ≤ spinTauMax ((c - 1) / 12) liouvilleCone)
    {cSeq : ℕ → ℝ} (hc : Tendsto cSeq atTop atTop) (hge : ∀ j, c₁ ≤ cSeq j)
    (meas : ∀ j, SpinCrossingMeasureOn ((cSeq j - 1) / 12)
      (liouvilleCone (spinTauMax ((cSeq j - 1) / 12) liouvilleCone))) : SpinMarginalData where
  c := cSeq
  τ := fun j => spinTauMax ((cSeq j - 1) / 12) liouvilleCone
  B := fun _ => 0
  tendsto_c := hc
  c_ge := fun j => hc25.trans (hge j)
  τ_pos := fun j => (hopt (hge j)).1
  B_nn := fun _ => le_rfl
  gap := by
    intro δ hδ
    have hcp : Tendsto (fun j => cSeq j - 1) atTop atTop := by
      have hsub : (fun j => cSeq j - 1) = fun j => cSeq j + (-1) := by ext j; ring
      rw [hsub]; exact hc.atTop_add tendsto_const_nhds
    have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).bound
      (show 0 < δ / (Cm + 1) by positivity)
    show ∀ᶠ j in atTop, TStar (cSeq j - 1) - δ * (cSeq j - 1) ^ ((1 : ℝ) / 3) ≤
      spinTauMax ((cSeq j - 1) / 12) liouvilleCone
    filter_upwards [hcp.eventually hlo, hcp.eventually_gt_atTop 0] with j hj hpos
    have hq : 0 ≤ (cSeq j - 1) ^ ((1 : ℝ) / 3) := (Real.rpow_pos_of_pos hpos _).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq] at hj
    have hL := (le_abs_self (Real.log (cSeq j - 1))).trans hj
    have h1 : Cm * Real.log (cSeq j - 1) ≤ δ * (cSeq j - 1) ^ ((1 : ℝ) / 3) := by
      have h2 : Cm * Real.log (cSeq j - 1) ≤ Cm * (δ / (Cm + 1) * (cSeq j - 1) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left hL hCm
      have h3 : Cm * (δ / (Cm + 1) * (cSeq j - 1) ^ ((1 : ℝ) / 3)) =
          δ * (cSeq j - 1) ^ ((1 : ℝ) / 3) - δ / (Cm + 1) * (cSeq j - 1) ^ ((1 : ℝ) / 3) := by
        field_simp; ring
      have h4 : 0 ≤ δ / (Cm + 1) * (cSeq j - 1) ^ ((1 : ℝ) / 3) := by positivity
      linarith
    have := (hopt (hge j)).2
    show TStar (cSeq j - 1) - δ * (cSeq j - 1) ^ ((1 : ℝ) / 3) ≤ spinTauMax ((cSeq j - 1) / 12) liouvilleCone
    linarith
  meas := fun j =>
    { ν := (meas j).ν
      supp := measure_mono_null (t := (liouvilleCone (spinTauMax ((cSeq j - 1) / 12) liouvilleCone))ᶜ)
        (compl_subset_compl.2 fun p hp =>
          (Set.ext_iff.1 (spinConeSlice_quadrant (spinTauMax ((cSeq j - 1) / 12) liouvilleCone)) p).2 hp)
        (meas j).supp
      finite_laplace := (meas j).finite_laplace
      crossing := (meas j).crossing }

/-- **`sd:R`, concentration clause with rates at the continuous-spin optimum.** There are `c₁ ≥ 25` and
`C_- ≥ 0` (Theorem S4) such that for every `c_j → ∞` with `c_j ≥ c₁` and every sequence of spinning crossing
measures `ν_j` carried by the Liouville slice `Ω_L(τ_max(c_j))` (`τ_j = τ_max`, the optimal gap), with
`c'_j = c_j - 1` and `ν_j^{rad} = spinRadMarginal ν_j`:

* for every window radius `r > 0` isolating the first node, the normalised first-cluster mean absolute
  displacement from `T_V(c'_j)` is `≤ C log c'_j` eventually;
* for every `k ≥ 1` there is a centre sequence `tStar` (`u(tStar) → a_{k+1}`; the common node of
  `later_cluster`) such that, for every radius `r` isolating the node `a_{k+1}`, the normalised mean squared
  displacement from `tStar j` is `≤ C c_j'^{1/3} log c'_j` eventually (so the root mean square is
  `O(c_j'^{1/6} √(log c'_j))`). -/
theorem sdR_concentration_at_optimum : ∃ c₁ Cm : ℝ, 25 ≤ c₁ ∧ 0 ≤ Cm ∧
    ∀ (cSeq : ℕ → ℝ), Tendsto cSeq atTop atTop → (∀ j, c₁ ≤ cSeq j) →
    ∀ (meas : ∀ j, SpinCrossingMeasureOn ((cSeq j - 1) / 12)
      (liouvilleCone (spinTauMax ((cSeq j - 1) / 12) liouvilleCone))),
      (∀ {r : ℝ}, 0 < r → (∀ i, i ≠ 0 → 2 * r ≤ |airyNode i - airyNode 0|) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
          clusterMean (cSeq j - 1) (spinRadMarginal (meas j).ν) (airyNode 0) r
            (fun t => |t - virasoroProblem.T_V (cSeq j - 1)|) ≤ C * Real.log (cSeq j - 1)) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ tStar : ℕ → ℝ,
        Tendsto (fun j => uAiry (cSeq j - 1) (tStar j)) atTop (𝓝 (airyNode k)) ∧
        ∀ {r : ℝ}, 0 < r → (∀ i, i ≠ k → 2 * r ≤ |airyNode i - airyNode k|) →
          ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
            clusterMean (cSeq j - 1) (spinRadMarginal (meas j).ν) (airyNode k) r
              (fun t => (t - tStar j) ^ 2) ≤
              C * (cSeq j - 1) ^ ((1 : ℝ) / 3) * Real.log (cSeq j - 1) := by
  obtain ⟨c₁, Cm, hc1, hCm, hopt⟩ := optimum_logGap
  refine ⟨c₁, Cm, hc1, hCm, fun cSeq hc hge meas => ?_⟩
  let S := optimumData hc1 hCm hopt hc hge meas
  have hlog : S.LogGap Cm := Eventually.of_forall fun j => (hopt (hge j)).2
  exact ⟨fun {r} hr hsep => S.first_cluster_log hCm hlog hr hsep,
    fun k hk => S.later_cluster_log hCm hlog k hk⟩

/-- info: 'FormalResearch.ModularBootstrap.Spin.optimum_logGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms optimum_logGap

/-- info: 'FormalResearch.ModularBootstrap.Spin.sdR_concentration_at_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sdR_concentration_at_optimum

end FormalResearch.ModularBootstrap.Spin
