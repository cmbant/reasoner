module

public import FormalResearch.ModularBootstrap.Integrality.Lattice.RowAtom

/-!
# Integer mass adjustment on a lattice cell buffer (`int:int-spin`)

Paper: `CFT/modular_bootstrap/paper/integrality_lattice.tex`, proof of Theorem INT-6
(`int:int-spin`), paragraph *Extraction and atomisation* (lines 194--199).
Design: `CFT/modular_bootstrap/notes/INT6_LEAN_PATH.md`, package 4 ("keep integer mass adjustment
independent of moment matching").

Given a shell piece `λ_shell = λ^{(k-1)}_J|_{[L, B_k)}` of finite mass `M₀ ≥ 0` and a buffer
reserve `res_buf = δ μ_{+,J}|_{[B_k, B)}` whose `(1/8)`-multiple has mass `> 1`:
1. **Real-analysis formula** (`massAdjustTotal`, `massAdjustAlpha`, `exists_massAdjust_alpha`):
   taking `N = ⌈M₀ + (1/8) R⌉ ≥ 2` and `α = (N - (M₀ + (1/8) R)) / R` gives `α ∈ [0, 1/8)` and
   `M₀ + (1/8 + α) R = N ∈ ℤ_{≥ 1}`. This is completely independent of moment matching.
2. **Buffer mass from rescaled density floor** (`buffer_mass_gt_one_of_rescaled_floor`):
   when `1 ≤ B - B_k` and `B - L ≤ 2`, the rescaled buffer `toUnit L B '' [B_k, B)` has length
   at least `1`, so any rescaled floor `W_0 > 1` on `[-1, 1]` guarantees buffer mass `> 1`.
3. **Measure-level extraction** (`RowExtractData`, `row_extract_mass_adjust`): forms
   `μ = λ_shell + (1/8 + α) • res_buf`, proving `μ(univ) = N ≥ 1`, support in `[L, B)`,
   the lower floor `(1/8) • (res_shell + res_buf) ≤ μ`, and the buffer remainder margin
   `(1/8 + α) • res_buf + (5/8) • res_buf ≤ (7/8) • res_buf` (`7/8 - 1/4 = 5/8`).
4. **Composition with per-row atomisation** (`row_extract_and_atomize`): combines
   `row_extract_mass_adjust` with `row_atomize` from `Lattice.RowAtom`.
-/

@[expose] public section

open Real MeasureTheory Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality.Lattice

open FormalResearch.ModularBootstrap.Integrality

/-! ## Section 1: Real-analysis integer mass adjustment -/

/-- Target positive integer mass `N = ⌈M₀ + (1/8) R⌉` for integer mass adjustment. -/
noncomputable def massAdjustTotal (M₀ R : ℝ) : ℕ :=
  Nat.ceil (M₀ + (1 / 8 : ℝ) * R)

/-- Explicit buffer fraction `α = (⌈M₀ + (1/8) R⌉ - (M₀ + (1/8) R)) / R ∈ [0, 1/8)`. -/
noncomputable def massAdjustAlpha (M₀ R : ℝ) : ℝ :=
  ((massAdjustTotal M₀ R : ℝ) - (M₀ + (1 / 8 : ℝ) * R)) / R

lemma massAdjustTotal_ge_two {M₀ R : ℝ} (hM₀ : 0 ≤ M₀) (hR : 1 < (1 / 8 : ℝ) * R) :
    2 ≤ massAdjustTotal M₀ R := by
  unfold massAdjustTotal
  have h1 : (1 : ℝ) < M₀ + (1 / 8 : ℝ) * R := by linarith
  have h2 : 1 < Nat.ceil (M₀ + (1 / 8 : ℝ) * R) := Nat.lt_ceil.mpr (by simpa using h1)
  omega

lemma massAdjustTotal_pos {M₀ R : ℝ} (hM₀ : 0 ≤ M₀) (hR : 1 < (1 / 8 : ℝ) * R) :
    1 ≤ massAdjustTotal M₀ R :=
  le_trans (by omega) (massAdjustTotal_ge_two hM₀ hR)

lemma massAdjustAlpha_nonneg {M₀ R : ℝ} (hR : 1 < (1 / 8 : ℝ) * R) :
    0 ≤ massAdjustAlpha M₀ R := by
  have hRpos : 0 < R := by linarith
  unfold massAdjustAlpha massAdjustTotal
  exact div_nonneg (sub_nonneg.mpr (Nat.le_ceil _)) hRpos.le

lemma massAdjustAlpha_lt {M₀ R : ℝ} (hM₀ : 0 ≤ M₀) (hR : 1 < (1 / 8 : ℝ) * R) :
    massAdjustAlpha M₀ R < 1 / 8 := by
  have hRpos : 0 < R := by linarith
  have hbase_nn : 0 ≤ M₀ + (1 / 8 : ℝ) * R := by linarith
  have hdiff_lt : (massAdjustTotal M₀ R : ℝ) - (M₀ + (1 / 8 : ℝ) * R) < 1 := by
    unfold massAdjustTotal
    have hlt := Nat.ceil_lt_add_one hbase_nn
    linarith
  unfold massAdjustAlpha
  rw [div_lt_iff₀ hRpos]
  linarith

lemma massAdjust_eq {M₀ R : ℝ} (hR : 1 < (1 / 8 : ℝ) * R) :
    M₀ + (1 / 8 + massAdjustAlpha M₀ R) * R = (massAdjustTotal M₀ R : ℝ) := by
  have hRne : R ≠ 0 := by linarith
  unfold massAdjustAlpha
  field_simp [hRne]
  ring

/-- **Real-analysis integer mass adjustment** (`integrality_lattice.tex`, lines 194--198):
for any `M₀ ≥ 0` and `R` with `(1/8) R > 1`, there exist `α ∈ [0, 1/8)` and a positive integer
`N ≥ 1` such that `M₀ + (1/8 + α) R = N`. -/
theorem exists_massAdjust_alpha {M₀ R : ℝ} (hM₀ : 0 ≤ M₀) (hR : 1 < (1 / 8 : ℝ) * R) :
    ∃ (α : ℝ) (N : ℕ), 0 ≤ α ∧ α < 1 / 8 ∧ 1 ≤ N ∧ M₀ + (1 / 8 + α) * R = (N : ℝ) :=
  ⟨massAdjustAlpha M₀ R, massAdjustTotal M₀ R,
    massAdjustAlpha_nonneg hR, massAdjustAlpha_lt hM₀ hR,
    massAdjustTotal_pos hM₀ hR, massAdjust_eq hR⟩

/-! ## Section 2: Buffer mass `> 1` from a rescaled density floor -/

/-- Under the affine rescaling `toUnit L B` of `[L, B]` (`L < B_k < B`, `B - L ≤ 2`,
`1 ≤ B - B_k`), the buffer `[B_k, B)` has rescaled length at least `1`. -/
lemma rescaled_buffer_len_ge_one {L B_k B : ℝ}
    (hLBk : L < B_k) (hbuf : 1 ≤ B - B_k) (hlen : B - L ≤ 2) :
    1 ≤ 1 - toUnit L B B_k := by
  have hLB : L < B := by linarith
  have hh : 0 < cellHalfWidth L B := cellHalfWidth_pos hLB
  have h1 : 1 - toUnit L B B_k = (B - B_k) / cellHalfWidth L B := by
    unfold toUnit cellMid cellHalfWidth
    have hne : (B - L) / 2 ≠ 0 := by linarith
    field_simp [hne]
    ring
  rw [h1, le_div_iff₀ hh]
  unfold cellHalfWidth
  linarith

/-- If a finite measure `ν` (representing `(δ/8) • μ_{+,J}|_{[L, B)}`) has rescaled `x`-density
at least `W_0 > 1` on `[-1, 1]` for a cell `[L, B]` with `L < B_k`, `1 ≤ B - B_k`, `B - L ≤ 2`,
then its mass on the buffer `[B_k, B)` is strictly greater than `1`. -/
theorem buffer_mass_gt_one_of_rescaled_floor {L B_k B W0 : ℝ}
    (hLBk : L < B_k) (hbuf : 1 ≤ B - B_k) (hlen : B - L ≤ 2) (hW0 : 1 < W0)
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hfloor : ENNReal.ofReal W0 • volume.restrict (Set.Icc (-1 : ℝ) 1) ≤ ν.map (toUnit L B)) :
    1 < ν.real (Set.Ico B_k B) := by
  have hLB : L < B := by linarith
  have hh : 0 < cellHalfWidth L B := cellHalfWidth_pos hLB
  set xk : ℝ := toUnit L B B_k with hxk_def
  have hxk_ge : -1 ≤ xk := by
    have hmem : B_k ∈ Set.Icc L B := ⟨hLBk.le, by linarith⟩
    exact ((toUnit_mem_Icc_iff hLB).mpr hmem).1
  have hxk_lt : xk < 1 := by
    have hlen1 := rescaled_buffer_len_ge_one hLBk hbuf hlen
    linarith
  have hpre : toUnit L B ⁻¹' Set.Ico xk 1 = Set.Ico B_k B := by
    ext E
    simp only [Set.mem_preimage, Set.mem_Ico, xk, toUnit]
    rw [div_le_div_iff_of_pos_right hh, div_lt_iff₀ hh]
    unfold cellMid cellHalfWidth
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hsub : Set.Ico xk 1 ⊆ Set.Icc (-1 : ℝ) 1 := fun x hx =>
    ⟨hxk_ge.trans hx.1, hx.2.le⟩
  have hle := Measure.le_iff.1 hfloor (Set.Ico xk 1) measurableSet_Ico
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_left.mpr hsub, Real.volume_Ico,
    Measure.map_apply (measurable_toUnit L B) measurableSet_Ico, hpre] at hle
  have hvol1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - xk) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (rescaled_buffer_len_ge_one hLBk hbuf hlen)
  have hW_le : ENNReal.ofReal W0 ≤ ν (Set.Ico B_k B) := by
    calc ENNReal.ofReal W0 = ENNReal.ofReal W0 * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal W0 * ENNReal.ofReal (1 - xk) :=
          mul_le_mul_of_nonneg_left hvol1 zero_le
      _ ≤ ν (Set.Ico B_k B) := hle
  have hfin : ν (Set.Ico B_k B) ≠ ⊤ := measure_ne_top ν _
  have htoReal := ENNReal.toReal_mono hfin hW_le
  rw [ENNReal.toReal_ofReal (by linarith)] at htoReal
  exact lt_of_lt_of_le hW0 htoReal

/-! ## Section 3: Measure-level extraction on one row -/

/-- Output of the integer mass adjustment on one row: `α ∈ [0, 1/8)`, positive integer mass `Ntot`,
and extracted measure `μ = lam_shell + (1/8 + α) • res_buf`. -/
structure RowExtractData (L B_k B : ℝ) (lam_shell res_buf : Measure ℝ) where
  α : ℝ
  Ntot : ℕ
  μ : Measure ℝ
  α_nonneg : 0 ≤ α
  α_lt : α < 1 / 8
  Ntot_pos : 1 ≤ Ntot
  μ_eq : μ = lam_shell + ENNReal.ofReal (1 / 8 + α) • res_buf
  μ_fin : IsFiniteMeasure μ
  μ_mass : μ Set.univ = (Ntot : ℝ≥0∞)
  μ_supp_Ico : μ (Set.Ico L B)ᶜ = 0
  μ_supp_Icc : μ (Set.Icc L B)ᶜ = 0
  buf_margin :
    ENNReal.ofReal (1 / 8 + α) • res_buf + ENNReal.ofReal (5 / 8) • res_buf ≤
      ENNReal.ofReal (7 / 8) • res_buf
  buf_ge_eighth : ENNReal.ofReal (1 / 8) • res_buf ≤ ENNReal.ofReal (1 / 8 + α) • res_buf

/-- **Per-row integer mass adjustment** (`integrality_lattice.tex`, lines 194--199):
given a finite shell measure `lam_shell` carried by `[L, B_k)` and a finite buffer reserve
`res_buf` carried by `[B_k, B)` with `(1/8) * res_buf(univ) > 1`, chooses `α ∈ [0, 1/8)` so that
`μ = lam_shell + (1/8 + α) • res_buf` has positive integer total mass, is carried by `[L, B)`
(hence `[L, B]`), dominates `(1/8) • res_buf` on the buffer, and leaves at least `(5/8) • res_buf`
out of `(7/8) • res_buf` (`7/8 - 1/4 = 5/8`). -/
noncomputable def row_extract_mass_adjust {L B_k B : ℝ} (hLBk : L ≤ B_k) (hBkB : B_k ≤ B)
    {lam_shell res_buf : Measure ℝ} [IsFiniteMeasure lam_shell] [IsFiniteMeasure res_buf]
    (hsupp_sh : lam_shell (Set.Ico L B_k)ᶜ = 0)
    (hsupp_buf : res_buf (Set.Ico B_k B)ᶜ = 0)
    (hbuf_gt : 1 < (1 / 8 : ℝ) * res_buf.real Set.univ) :
    RowExtractData L B_k B lam_shell res_buf := by
  let M₀ : ℝ := lam_shell.real Set.univ
  let R : ℝ := res_buf.real Set.univ
  have hM₀ : 0 ≤ M₀ := measureReal_nonneg
  let α : ℝ := massAdjustAlpha M₀ R
  let Ntot : ℕ := massAdjustTotal M₀ R
  have hα0 : 0 ≤ α := massAdjustAlpha_nonneg hbuf_gt
  have hαlt : α < 1 / 8 := massAdjustAlpha_lt hM₀ hbuf_gt
  have hNpos : 1 ≤ Ntot := massAdjustTotal_pos hM₀ hbuf_gt
  have heq_real : M₀ + (1 / 8 + α) * R = (Ntot : ℝ) := massAdjust_eq hbuf_gt
  let μ : Measure ℝ := lam_shell + ENNReal.ofReal (1 / 8 + α) • res_buf
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top lam_shell _,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top res_buf _)⟩
  have hμ_mass : μ Set.univ = (Ntot : ℝ≥0∞) := by
    have htoReal : μ.real Set.univ = (Ntot : ℝ) := by
      have h1 : lam_shell Set.univ ≠ ⊤ := measure_ne_top lam_shell _
      have h2 : ENNReal.ofReal (1 / 8 + α) * res_buf Set.univ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne (measure_ne_top res_buf _)
      change (lam_shell Set.univ + ENNReal.ofReal (1 / 8 + α) * res_buf Set.univ).toReal = (Ntot : ℝ)
      rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 / 8 + α)]
      exact heq_real
    rw [← ENNReal.ofReal_toReal (@measure_ne_top _ _ μ hμ_fin Set.univ)]
    change ENNReal.ofReal (μ.real Set.univ) = (Ntot : ℝ≥0∞)
    rw [htoReal, ENNReal.ofReal_natCast]
  have hμ_supp_Ico : μ (Set.Ico L B)ᶜ = 0 := by
    have hsub1 : (Set.Ico L B)ᶜ ⊆ (Set.Ico L B_k)ᶜ :=
      Set.compl_subset_compl.mpr (Set.Ico_subset_Ico_right hBkB)
    have hsub2 : (Set.Ico L B)ᶜ ⊆ (Set.Ico B_k B)ᶜ :=
      Set.compl_subset_compl.mpr (Set.Ico_subset_Ico_left hLBk)
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      measure_mono_null hsub1 hsupp_sh, measure_mono_null hsub2 hsupp_buf,
      mul_zero, add_zero]
  have hμ_supp_Icc : μ (Set.Icc L B)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.Ico_subset_Icc_self) hμ_supp_Ico
  have hbuf_margin :
      ENNReal.ofReal (1 / 8 + α) • res_buf + ENNReal.ofReal (5 / 8) • res_buf ≤
        ENNReal.ofReal (7 / 8) • res_buf := by
    rw [← add_smul, ← ENNReal.ofReal_add (by linarith) (by norm_num)]
    refine Measure.le_iff'.2 fun A => ?_
    simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le
  have hbuf_ge : ENNReal.ofReal (1 / 8) • res_buf ≤ ENNReal.ofReal (1 / 8 + α) • res_buf := by
    refine Measure.le_iff'.2 fun A => ?_
    simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le
  exact {
    α := α
    Ntot := Ntot
    μ := μ
    α_nonneg := hα0
    α_lt := hαlt
    Ntot_pos := hNpos
    μ_eq := rfl
    μ_fin := hμ_fin
    μ_mass := hμ_mass
    μ_supp_Ico := hμ_supp_Ico
    μ_supp_Icc := hμ_supp_Icc
    buf_margin := hbuf_margin
    buf_ge_eighth := hbuf_ge
  }

/-- Floor propagation through `RowExtractData`: if `lam_shell ≥ (1/8) • res_shell`, then the
extracted measure `μ` dominates `(1/8) • (res_shell + res_buf)`. -/
lemma RowExtractData.floor_ge_eighth {L B_k B : ℝ} {lam_shell res_buf res_shell : Measure ℝ}
    (E : RowExtractData L B_k B lam_shell res_buf)
    (hsh_floor : ENNReal.ofReal (1 / 8 : ℝ) • res_shell ≤ lam_shell) :
    ENNReal.ofReal (1 / 8 : ℝ) • (res_shell + res_buf) ≤ E.μ := by
  rw [smul_add, E.μ_eq]
  exact add_le_add hsh_floor E.buf_ge_eighth

/-! ## Section 4: Composition of integer mass adjustment with per-row atomisation -/

/-- **Combined per-row extraction and atomisation** (`integrality_lattice.tex`, lines 194--200):
given `lam_shell` on `[L, B_k)` dominating `(1/8) • res_shell`, and a buffer reserve `res_buf` on
`[B_k, B)` whose `(1/8)`-multiple has mass `> 1`, if `(1/8) • (res_shell + res_buf)` has rescaled
`x`-density floor `W_0 ≥ 640 m²` on `[-1, 1]`, then `row_extract_mass_adjust` and `row_atomize`
compose to produce `E : RowExtractData L B_k B lam_shell res_buf` and `RowAtomData L B m E.μ`. -/
theorem row_extract_and_atomize {L B_k B W0 : ℝ}
    (hLBk : L < B_k) (hBkB : B_k ≤ B) {m : ℕ} (hm : 1 ≤ m)
    {lam_shell res_shell res_buf : Measure ℝ}
    [IsFiniteMeasure lam_shell] [IsFiniteMeasure res_buf]
    (hsupp_sh : lam_shell (Set.Ico L B_k)ᶜ = 0)
    (hsupp_buf : res_buf (Set.Ico B_k B)ᶜ = 0)
    (hsh_floor : ENNReal.ofReal (1 / 8 : ℝ) • res_shell ≤ lam_shell)
    (hbuf_gt : 1 < (1 / 8 : ℝ) * res_buf.real Set.univ)
    (hW0 : 640 * (m : ℝ) ^ 2 ≤ W0)
    (hres_floor : ENNReal.ofReal W0 • volume.restrict (Set.Icc (-1 : ℝ) 1) ≤
      (ENNReal.ofReal (1 / 8 : ℝ) • (res_shell + res_buf)).map (toUnit L B)) :
    let E := row_extract_mass_adjust hLBk.le hBkB hsupp_sh hsupp_buf hbuf_gt
    Nonempty (RowAtomData L B m E.μ) := by
  intro E
  have hLB : L < B := lt_of_lt_of_le hLBk hBkB
  have hμ_floor : ENNReal.ofReal W0 • volume.restrict (Set.Icc (-1 : ℝ) 1) ≤
      E.μ.map (toUnit L B) := by
    refine hres_floor.trans (Measure.le_iff.2 fun A hA => ?_)
    rw [Measure.map_apply (measurable_toUnit L B) hA,
      Measure.map_apply (measurable_toUnit L B) hA]
    exact E.floor_ge_eighth hsh_floor (toUnit L B ⁻¹' A)
  exact @row_atomize L B hLB m hm E.μ E.μ_fin E.μ_supp_Icc E.Ntot E.Ntot_pos E.μ_mass W0 hW0 hμ_floor

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.exists_massAdjust_alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.exists_massAdjust_alpha

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.buffer_mass_gt_one_of_rescaled_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.buffer_mass_gt_one_of_rescaled_floor

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.row_extract_and_atomize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.row_extract_and_atomize

end FormalResearch.ModularBootstrap.Integrality.Lattice
