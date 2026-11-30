module

public import FormalResearch.ModularBootstrap.Mixtures.SourceTwoLevel
public import FormalResearch.ModularBootstrap.Rigidity.HBOccupancy

/-!
# `pmix:rigidity`(c): vague rigidity and occupancy at prescribed Hermite-Biehler levels, `CommonSource`

`positive_mixtures.tex`, Theorem PM.12 (`pmix:rigidity`) (c), proof, "Rigidity and the upper bound", Steps 1-4
(`n' = n`, no rebasing), generalising `SourceTwoLevel` (the case `m_0 = 2`, zero offset) to a strict
Hermite-Biehler datum `D : ShellHBData` with prescribed sites `s_{i,n} = ξ̄ n - c_* z_i n^{1/3} + o(n^{1/3})`.

* `SrcHBSequence C D`: crossing measures `ν_j` on `{s_{j,z} : z ∈ D.S, z ≠ t_m} ∪ [τ_j, ∞)` with
  `|s_{j,z} - levelTime(-c_* z) c_j| = o(c_j^{1/3})` and `τ_j ≥ levelTime(-c_* t_m) c_j - o(c_j^{1/3})`;
* `src_hb_vagueLimit`: `μ_j → hbQuadMeasure D` vaguely along the full sequence (locally bounded, carried by
  `hbSupport D`, two-zero ideal inequalities, `abstract_recovery_of_vague`);
* `src_hb_atom_tendsto`, `src_hb_occupancy`: the normalised mass of `s_{j,z}` tends to `ω_z > 0`, so every
  prescribed site carries positive `ν_j`-mass for large `j`.

The lower-bound hypothesis on `τ_j` is the paper's; it is an assumption on the sequence.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.TwoLevel
  FormalResearch.ModularBootstrap.Rigidity FormalResearch.ModularBootstrap.FoldTip

/-- If `t_j = ξ̄ c_j + A c_j^{1/3} + o(c_j^{1/3})` then `u_{c_j}(t_j) → -A / c_*`. -/
theorem tendsto_uAiry_of_asymp {c t : ℕ → ℝ} {A : ℝ} (hc : Tendsto c atTop atTop)
    (hcpos : ∀ j, 0 < c j)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, |t j - levelTime A (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3)) :
    Tendsto (fun j => uAiry (c j) (t j)) atTop (𝓝 (-A / cStar)) := by
  have hcs := cStar_pos
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set ε : ℝ := δ * cStar / 3
  have hε : 0 < ε := by positivity
  have h1 := (tendsto_uAiry_levelTime (A + ε)).comp hc
  have h2 : ∀ᶠ j in atTop, -A / cStar - δ < uAiry (c j) (levelTime (A + ε) (c j)) := by
    refine h1.eventually (lt_mem_nhds ?_)
    have : -(A + ε) / cStar = -A / cStar - δ / 3 := by dsimp [ε]; field_simp; ring
    linarith
  have h3 := (tendsto_uAiry_levelTime (A - ε)).comp hc
  have h4 : ∀ᶠ j in atTop, uAiry (c j) (levelTime (A - ε) (c j)) < -A / cStar + δ := by
    refine h3.eventually (gt_mem_nhds ?_)
    have : -(A - ε) / cStar = -A / cStar + δ / 3 := by dsimp [ε]; field_simp; ring
    linarith
  filter_upwards [h ε hε, h2, h4] with j hbd ha hb
  have hpos := hcpos j
  have hup : t j ≤ levelTime (A + ε) (c j) := by
    have := (abs_le.1 hbd).2
    have e : levelTime (A + ε) (c j) - levelTime A (c j) = ε * (c j) ^ ((1 : ℝ) / 3) := by
      rw [levelTime_sub]; ring
    linarith
  have hlo : levelTime (A - ε) (c j) ≤ t j := by
    have := (abs_le.1 hbd).1
    have e : levelTime A (c j) - levelTime (A - ε) (c j) = ε * (c j) ^ ((1 : ℝ) / 3) := by
      rw [levelTime_sub]; ring
    linarith
  have h1' := ha.trans_le (uAiry_antitone hpos hup)
  have h2' := (uAiry_antitone hpos hlo).trans_lt hb
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- If `τ_j ≥ ξ̄ c_j + (A - o(1)) c_j^{1/3}` then `limsup u_{c_j}(τ_j) ≤ -A / c_*`. -/
theorem eventually_uAiry_le_of_lower {c τ : ℕ → ℝ} {A : ℝ} (hc : Tendsto c atTop atTop)
    (hcpos : ∀ j, 0 < c j) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, levelTime (A - ε) (c j) ≤ τ j)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, uAiry (c j) (τ j) ≤ -A / cStar + ε := by
  have hcs := cStar_pos
  set δ : ℝ := ε * cStar / 2
  have hδ : 0 < δ := by positivity
  have hlim := (tendsto_uAiry_levelTime (A - δ)).comp hc
  have h1 : ∀ᶠ j in atTop, uAiry (c j) (levelTime (A - δ) (c j)) < -A / cStar + ε := by
    refine hlim.eventually (gt_mem_nhds ?_)
    have : -(A - δ) / cStar = -A / cStar + ε / 2 := by dsimp [δ]; field_simp; ring
    linarith
  filter_upwards [h δ hδ, h1] with j hj1 hj2
  exact ((uAiry_antitone (hcpos j) hj1).trans_lt hj2).le

/-- The prescribed sites of a Hermite-Biehler datum: `s z`, `z ∈ D.S`, `z ≠ t_m`. -/
def hbSiteSet (D : ShellHBData) (s : ℝ → ℝ) : Set ℝ :=
  (fun z => s z) '' {z | z ∈ D.S ∧ z ≠ D.tm}

lemma hbSiteSet_finite (D : ShellHBData) (s : ℝ → ℝ) : (hbSiteSet D s).Finite :=
  (D.S.finite_toSet.subset fun z (hz : z ∈ {z | z ∈ D.S ∧ z ≠ D.tm}) => hz.1).image _

/-- A sequence of `CommonSource` crossing measures `ν_j` on `{s_{j,z}} ∪ [τ_j, ∞)` at the prescribed
Hermite-Biehler sites (`pmix:rigidity`(c)): `s_{j,z} = ξ̄ c_j - c_* z c_j^{1/3} + o(c_j^{1/3})` and
`τ_j ≥ ξ̄ c_j - c_* t_m c_j^{1/3} - o(c_j^{1/3})`. -/
structure SrcHBSequence (C : CommonSource) (D : ShellHBData) where
  c : ℕ → ℝ
  meas : ∀ j, SourceCrossingMeasure C.src (c j / 12)
  s : ℕ → ℝ → ℝ
  τ : ℕ → ℝ
  tendsto_c : Tendsto c atTop atTop
  c_pos : ∀ j, 0 < c j
  shift_le : ∀ j, 12 * C.a₀ ≤ c j
  s_pos : ∀ j, ∀ z ∈ D.S, z ≠ D.tm → 0 < s j z
  τ_pos : ∀ j, 0 < τ j
  supp : ∀ j, (meas j).ν (hbSiteSet D (s j) ∪ Ici (τ j))ᶜ = 0
  s_asymp : ∀ z ∈ D.S, z ≠ D.tm → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    |s j z - levelTime (-cStar * z) (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3)
  τ_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, levelTime (-cStar * D.tm - ε) (c j) ≤ τ j

namespace SrcHBSequence

variable {C : CommonSource} {D : ShellHBData} (S : SrcHBSequence C D)

/-- The lowest support point bound `min (τ_j, s_{j,z})`. -/
noncomputable def τ0 (j : ℕ) : ℝ :=
  (insert (S.τ j) ((D.S.filter (· ≠ D.tm)).image (S.s j))).min' (Finset.insert_nonempty _ _)

lemma τ0_le (j : ℕ) {x : ℝ} (hx : x = S.τ j ∨ ∃ z ∈ D.S, z ≠ D.tm ∧ x = S.s j z) : S.τ0 j ≤ x := by
  refine Finset.min'_le _ _ ?_
  rcases hx with rfl | ⟨z, hz, hzt, rfl⟩
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨hz, hzt⟩, rfl⟩)

lemma τ0_pos (j : ℕ) : 0 < S.τ0 j := by
  have hm := Finset.min'_mem (insert (S.τ j) ((D.S.filter (· ≠ D.tm)).image (S.s j)))
    (Finset.insert_nonempty _ _)
  change S.τ0 j ∈ _ at hm
  rcases Finset.mem_insert.1 hm with h | h
  · rw [h]; exact S.τ_pos j
  · obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 h
    rw [← hz']
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
    exact S.s_pos j z h1 h2

lemma gap0 (j : ℕ) : (S.meas j).ν (Iio (S.τ0 j)) = 0 := by
  refine measure_mono_null (fun t (ht : t < S.τ0 j) => ?_) (S.supp j)
  rintro (⟨z, ⟨hz, hzt⟩, rfl⟩ | h)
  · exact absurd (S.τ0_le j (Or.inr ⟨z, hz, hzt, rfl⟩)) (not_le.2 ht)
  · exact absurd (lt_of_lt_of_le ht ((S.τ0_le j (Or.inl rfl)).trans (mem_Ici.1 h))) (lt_irrefl _)

/-- The associated `SourceCrossingSequence` (gap `τ0`). -/
noncomputable def toCrossingSequence : SourceCrossingSequence C where
  c := S.c
  τ := S.τ0
  meas := S.meas
  tendsto_c := S.tendsto_c
  c_pos := S.c_pos
  shift_le := S.shift_le
  τ_pos := S.τ0_pos
  gap := S.gap0

/-- The normalised window measures `μ_{ν_j}` (`pmix:win-meas`). -/
noncomputable def μ (j : ℕ) : Measure ℝ := S.toCrossingSequence.μS j

instance (j : ℕ) : IsLocallyFiniteMeasure (S.μ j) :=
  inferInstanceAs (IsLocallyFiniteMeasure (S.toCrossingSequence.μS j))

lemma μ_carried (j : ℕ) : ∀ᵐ u ∂(S.μ j), u ≤ uAiry (S.c j) (S.τ j) ∨
    ∃ z ∈ D.S, z ≠ D.tm ∧ u = uAiry (S.c j) (S.s j z) := by
  have hc := S.c_pos j
  have hfin : ((fun z => uAiry (S.c j) (S.s j z)) '' {z | z ∈ D.S ∧ z ≠ D.tm}).Finite :=
    (D.S.finite_toSet.subset fun z (hz : z ∈ {z | z ∈ D.S ∧ z ≠ D.tm}) => hz.1).image _
  set G : Set ℝ := Iic (uAiry (S.c j) (S.τ j)) ∪
    (fun z => uAiry (S.c j) (S.s j z)) '' {z | z ∈ D.S ∧ z ≠ D.tm} with hG
  have hGm : MeasurableSet G := measurableSet_Iic.union hfin.measurableSet
  have hnull : S.μ j Gᶜ = 0 := by
    change ((((S.meas j).ν.restrict (Ioi 0)).withDensity (spectralDensitySrc C.src (S.c j))).map
      (uAiry (S.c j))) _ = 0
    rw [Measure.map_apply (continuous_uAiry _).measurable hGm.compl]
    refine withDensity_absolutelyContinuous _ _ ?_
    have hsub : uAiry (S.c j) ⁻¹' Gᶜ ⊆ (hbSiteSet D (S.s j) ∪ Ici (S.τ j))ᶜ := fun t ht h => by
      apply ht
      rcases h with ⟨z, hz, rfl⟩ | h
      · exact Or.inr ⟨z, hz, rfl⟩
      · exact Or.inl (uAiry_antitone hc (mem_Ici.1 h))
    refine le_antisymm ?_ bot_le
    calc ((S.meas j).ν.restrict (Ioi 0)) _ ≤ (S.meas j).ν _ := Measure.restrict_le_self _
      _ ≤ (S.meas j).ν (hbSiteSet D (S.s j) ∪ Ici (S.τ j))ᶜ := measure_mono hsub
      _ = 0 := S.supp j
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with u hu
  have : u ∈ G := not_not.1 hu
  rcases this with h | ⟨z, hz, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨z, hz.1, hz.2, rfl⟩

/-- The abstract support data of the normalised window measures. -/
noncomputable def prescribed : HBPrescribedSupport S.μ D where
  s j z := uAiry (S.c j) (S.s j z)
  σ j := uAiry (S.c j) (S.τ j)
  tendsto_s z hz hzt := by
    have h := tendsto_uAiry_of_asymp (t := fun j => S.s j z) S.tendsto_c S.c_pos
      (S.s_asymp z hz hzt)
    have e : -(-cStar * z) / cStar = z := by
      have := cStar_pos; field_simp
    rwa [e] at h
  σ_le ε hε := by
    have h := eventually_uAiry_le_of_lower S.tendsto_c S.c_pos S.τ_lower hε
    have e : -(-cStar * D.tm) / cStar = D.tm := by
      have := cStar_pos; field_simp
    rwa [e] at h
  carried := S.μ_carried

end SrcHBSequence

open SrcHBSequence in
/-- **`pmix:rigidity`(c), vague rigidity** (Steps 1-4, `CommonSource`, no rebasing): the Cardy-normalised window
measures of crossing measures on `{s_{j,z}} ∪ [τ_j, ∞)` with `τ_j ≥ ξ̄ c_j - c_* t_m c_j^{1/3} - o(c_j^{1/3})`
converge vaguely, along the full sequence, to `Σ_k ω_k δ_{z_k}` (`hbQuadMeasure D`). -/
theorem src_hb_vagueLimit (C : CommonSource) (D : ShellHBData) (S : SrcHBSequence C D) :
    IsVagueLimit atTop S.μ (hbQuadMeasure D) :=
  S.prescribed.hb_vagueLimit_of_prescribed (src_designPropertyP_twoZero C S.toCrossingSequence)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_hb_vagueLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_hb_vagueLimit

/-- **`pmix:rigidity`(c), weights**: the normalised mass of the prescribed site `s_{j,z}` tends to the
Hermite-Biehler weight `ω_z`. -/
theorem src_hb_atom_tendsto (C : CommonSource) (D : ShellHBData) (S : SrcHBSequence C D) {z : ℝ}
    (hz : z ∈ D.S) (hzt : z ≠ D.tm) :
    Tendsto (fun j => (S.μ j {uAiry (S.c j) (S.s j z)}).toReal) atTop (𝓝 (hbQuadWeight D z)) :=
  S.prescribed.hb_atom_tendsto (src_hb_vagueLimit C D S) hz hzt

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_hb_atom_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_hb_atom_tendsto

/-- **`pmix:rigidity`(c), occupancy**: every prescribed site carries strictly positive `ν_j`-mass for large `j`. -/
theorem src_hb_occupancy (C : CommonSource) (D : ShellHBData) (S : SrcHBSequence C D) {z : ℝ}
    (hz : z ∈ D.S) (hzt : z ≠ D.tm) : ∀ᶠ j in atTop, 0 < (S.meas j).ν {S.s j z} := by
  filter_upwards [S.prescribed.hb_atom_eventually_pos (src_hb_vagueLimit C D S) hz hzt] with j hj
  by_contra hcon
  have h0 : (S.meas j).ν {S.s j z} = 0 := le_antisymm (not_lt.1 hcon) bot_le
  have hc := S.c_pos j
  have hs := S.s_pos j z hz hzt
  have : S.μ j {uAiry (S.c j) (S.s j z)} = 0 := by
    change ((((S.meas j).ν.restrict (Ioi 0)).withDensity (spectralDensitySrc C.src (S.c j))).map
      (uAiry (S.c j))) _ = 0
    rw [Measure.map_apply (continuous_uAiry _).measurable (measurableSet_singleton _)]
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply' measurableSet_Ioi]
    refine measure_mono_null (fun t ht => ?_) h0
    obtain ⟨ht1, ht2⟩ := ht
    have h1 : uAiry (S.c j) t = uAiry (S.c j) (S.s j z) := ht1
    have := congrArg (tAiry (S.c j)) h1
    rw [tAiry_uAiry hc (le_of_lt ht2), tAiry_uAiry hc hs.le] at this
    exact this
  exact absurd this hj.ne'

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_hb_occupancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_hb_occupancy


end FormalResearch.ModularBootstrap.Mixtures
