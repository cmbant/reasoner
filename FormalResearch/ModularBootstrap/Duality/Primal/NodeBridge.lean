module

public import FormalResearch.ModularBootstrap.Duality.Primal.ClusterCharts

/-!
# The node-data bridge for `bl:norm`: prescribed sites give Langer node points

Source: `CFT/modular_bootstrap/paper/blowup_limit.tex`, Lemma BL-N (`bl:norm`), hypotheses: the test
`g_j` is nonnegative at prescribed sites `s_{i,j}` with `u_{c̃_j}(s_{i,j}) → z_i` (`i < m_0`), and the proof:
"on compact windows `ũ = -β s + O(ε_j s²)` ... so the prescribed Langer sites tend to `z_i` as well".

`exists_node_of_site` is that step in Lean: for sites `s_n` with `uAiry (c n) (s n) → z` (the Airy
variable `u_{c}(s) = -β(√(3s/c) - ξ_*) c^{2/3}`) and `g_n(s_n) ≥ 0` eventually, the exact Langer point
`ũ_n := chartUT (c n) (s n)` tends to `z` and `g_n(Δ_{c_n}(ũ_n)) = g_n(s_n) ≥ 0`.  It is the node data
`hnode` of `airy_blnorm_of`, `clark_blnorm_of`, `hb_blnorm_of` (and their fixed-weight and source
instances), for one node; `exists_nodes_of_sites` is the family over the nodes `S \ {t_m}` of a
`HermiteBiehlerData`.  Nothing here depends on the weight or the source.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FixedWeight

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.Special
  FormalResearch.SignUncertainty

/-- **Node data from one prescribed site.**  If `uAiry (c n) (s n) → z`, `c n → ∞` and
`g n (s n) ≥ 0` eventually, then `ũ_n := chartUT (c n) (s n) → z` and
`g n (Δ_{c n}(ũ_n)) ≥ 0` eventually (`Δ(ũ_n) = s n`). -/
theorem exists_node_of_site {c s : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {z : ℝ}
    (hc : Tendsto c atTop atTop) (hs : Tendsto (fun n => uAiry (c n) (s n)) atTop (𝓝 z))
    (hg : ∀ᶠ n in atTop, 0 ≤ g n (s n)) :
    ∃ ũ : ℕ → ℝ, Tendsto ũ atTop (𝓝 z) ∧
      ∀ᶠ n in atTop, 0 ≤ g n (virasoroDeltaChart (c n) (ũ n)) := by
  have hs_pos := eventually_pos_of_uAiry_tendsto hc hs
  obtain ⟨Ci, ci, _, _, hCi⟩ := chartUT_sub_uAiry_err (show 0 ≤ |z| + 1 by positivity)
  have hball_u := hs.eventually (Metric.ball_mem_nhds z zero_lt_one)
  have hbound : ∀ᶠ n in atTop, c n ≥ ci ∧ 0 < s n ∧ |uAiry (c n) (s n)| ≤ |z| + 1 := by
    filter_upwards [hc.eventually_ge_atTop ci, hs_pos, hball_u] with n hcn hsn hb
    refine ⟨hcn, hsn, ?_⟩
    rw [Real.dist_eq] at hb
    calc |uAiry (c n) (s n)| = |(uAiry (c n) (s n) - z) + z| := by ring_nf
      _ ≤ |uAiry (c n) (s n) - z| + |z| := abs_add_le _ _
      _ ≤ 1 + |z| := by linarith
      _ = |z| + 1 := by ring
  refine ⟨fun n => chartUT (c n) (s n), ?_, ?_⟩
  · have hev : ∀ᶠ n in atTop,
        |uAiry (c n) (s n) - chartUT (c n) (s n)| ≤ Ci * (c n) ^ (-(2 / 3 : ℝ)) := by
      filter_upwards [hbound] with n ⟨hcn, hsn, huM⟩
      exact (hCi hcn hsn huM).2.2
    have hzero : Tendsto (fun n => uAiry (c n) (s n) - chartUT (c n) (s n)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => Ci * (c n) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc).const_mul Ci
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h0.neg) h0 ?_ ?_
      · filter_upwards [hev] with n hn; linarith [(abs_le.mp hn).1]
      · filter_upwards [hev] with n hn; linarith [(abs_le.mp hn).2]
    simpa using hs.sub hzero
  · filter_upwards [hbound, hg] with n ⟨hcn, hsn, huM⟩ hgn
    rw [(hCi hcn hsn huM).2.1]
    exact hgn

/-- **Node data from prescribed sites at every node of a Hermite–Biehler datum.**  For sites
`s_{i,n}` (one sequence for each node `t_i ∈ S \ {t_m}`) with `u_{c_n}(s_{i,n}) → t_i` and
`g_n(s_{i,n}) ≥ 0` eventually: the node hypothesis `hnode` of `hb_blnorm_of`. -/
theorem exists_nodes_of_sites (H : HermiteBiehlerData) {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    {s : HbNodes H → ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hs : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1))
    (hg : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 ≤ g n (s i n)) :
    ∀ i : HbNodes H, ∃ ũ : ℕ → ℝ, Tendsto ũ atTop (𝓝 i.1) ∧
      ∀ᶠ n in atTop, 0 ≤ g n (virasoroDeltaChart (c n) (ũ n)) :=
  fun i => exists_node_of_site hc (hs i) (hg i)

/-- info: 'FormalResearch.ModularBootstrap.FixedWeight.exists_node_of_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_node_of_site

end FormalResearch.ModularBootstrap.FixedWeight
