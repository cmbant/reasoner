module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartK1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceFKL

/-!
# FIVE-U package E7, part 101 (K4 cut): `C^3` cutoff, slice identities and product-rule bounds

Support lemmas for the assembly `tauChartKernel_reg` (K4, file `UpperE7TauChartK4Reg`):

* `cutoff_chartKer_contDiff3`: the cutoff kernel `χ(x) χ(y) chartKer(x, y)` is `C^3` on `ℝ²` (K1 with `C^3` input);
* `fderiv_pair_eq_deriv`, `cut_slice_deriv`: the `x`-derivative of the cutoff kernel on the set `χ = 1` is `χ(y) · ∂_x chartKer`;
* `deriv_cut_mul`, `cut_bounds`: product rule for `χ · f` and the resulting `|∂_y(χ f)| ≤ (M_1 + M_0) B`,
  `|∂_y²(χ f)| ≤ (M_2 + 2 M_1 + M_0) B` from bounds on `f, f', f''`, `χ, χ', χ''`;
* `pieceL_congr_of_eq`: `pieceL` only sees its argument on the nodes, on `(ξ_*, Y_c]` and near `ξ_*`.

Class: proved (no new inputs).
-/

@[expose] public section

open Set Filter Topology
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Ramped

/-- `C^3` version of `cutoff_chartKer_contDiff` (K1): the cutoff kernel is `C^3` on `ℝ²`. -/
theorem cutoff_chartKer_contDiff3 (P : CutoffParams) (c : ℝ) {U : Set ℝ} (hU : IsOpen U) (m R : ℝ)
    (hIR : Icc (m - R) (m + R) ⊆ U) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ t, t ∉ Icc (m - R) (m + R) → χ t = 0)
    (hker : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => chartKer P c p.1 p.2) (U ×ˢ U)) :
    ContDiff ℝ 3 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKer P c p.1 p.2) := by
  have hA : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => χ p.1) univ :=
    ((hχ.comp contDiff_fst).of_le (by norm_num)).contDiffOn
  have hB : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => χ p.2) univ :=
    ((hχ.comp contDiff_snd).of_le (by norm_num)).contDiffOn
  have hGU : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKer P c p.1 p.2) (U ×ˢ U) :=
    (hA.mono (subset_univ _)).mul (hB.mono (subset_univ _)) |>.mul hker
  have hGu : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKer P c p.1 p.2)
      {p : ℝ × ℝ | p.1 ∉ Icc (m - R) (m + R)} :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun p hp => by
      simp only [hχ0 p.1 hp, zero_mul]
  have hGv : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKer P c p.1 p.2)
      {p : ℝ × ℝ | p.2 ∉ Icc (m - R) (m + R)} :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun p hp => by
      simp only [hχ0 p.2 hp, mul_zero, zero_mul]
  have hUopen : IsOpen (U ×ˢ U) := hU.prod hU
  have hu : IsOpen {p : ℝ × ℝ | p.1 ∉ Icc (m - R) (m + R)} :=
    isClosed_Icc.isOpen_compl.preimage continuous_fst
  have hv : IsOpen {p : ℝ × ℝ | p.2 ∉ Icc (m - R) (m + R)} :=
    isClosed_Icc.isOpen_compl.preimage continuous_snd
  rw [contDiff_iff_contDiffAt]
  rintro ⟨a, b⟩
  by_cases ha : a ∈ Icc (m - R) (m + R)
  · by_cases hb : b ∈ Icc (m - R) (m + R)
    · exact hGU.contDiffAt (hUopen.mem_nhds ⟨hIR ha, hIR hb⟩)
    · exact hGv.contDiffAt (hv.mem_nhds hb)
  · exact hGu.contDiffAt (hu.mem_nhds ha)

/-- The `x`-partial derivative of a function on `ℝ²` at `(x, y)` is the derivative of its `x`-slice. -/
theorem fderiv_pair_eq_deriv {F : ℝ × ℝ → ℝ} {x y : ℝ} (hF : DifferentiableAt ℝ F (x, y)) :
    fderiv ℝ F (x, y) (1, 0) = deriv (fun t : ℝ => F (t, y)) x := by
  have h : HasDerivAt (fun t : ℝ => ((t, y) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  exact (hF.hasFDerivAt.comp_hasDerivAt x h).deriv.symm

/-- On the interval where `χ = 1`, the `x`-slice of `χ(x) χ(y) h(x, y)` is `χ(y) · ∂_x h`, for every `y`. -/
theorem cut_slice_deriv (χ : ℝ → ℝ) {m r : ℝ} (hχ1 : ∀ t ∈ Icc (m - r) (m + r), χ t = 1)
    {h : ℝ → ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo (m - r) (m + r)) (y : ℝ) :
    deriv (fun t => χ t * χ y * h t y) x = χ y * deriv (fun t => h t y) x := by
  have hev : (fun t => χ t * χ y * h t y) =ᶠ[𝓝 x] fun t => χ y * h t y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [hχ1 t ⟨ht.1.le, ht.2.le⟩]
    ring
  rw [hev.deriv_eq, deriv_const_mul_field']

/-- Product rule for `χ · f` on an open set where `f` is `C^2`: first and second `y`-derivatives. -/
theorem deriv_cut_mul {χ f : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {y : ℝ} (hy : y ∈ U) :
    deriv (fun t => χ t * f t) y = deriv χ y * f y + χ y * deriv f y ∧
      deriv (deriv (fun t => χ t * f t)) y =
        deriv (deriv χ) y * f y + 2 * deriv χ y * deriv f y + χ y * deriv (deriv f) y := by
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hχ' : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  have hχ'd : Differentiable ℝ (deriv χ) := hχ'.differentiable (by simp)
  have hfd : ∀ t ∈ U, DifferentiableAt ℝ f t := fun t ht =>
    ((hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds ht))
  have hf1 : ContDiffOn ℝ 1 (deriv f) U := by
    have := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hU).mp hf
    exact this.2.2
  have hf'd : ∀ t ∈ U, DifferentiableAt ℝ (deriv f) t := fun t ht =>
    ((hf1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds ht))
  have hder : deriv (fun t => χ t * f t) =ᶠ[𝓝 y] fun t => deriv χ t * f t + χ t * deriv f t := by
    filter_upwards [hU.mem_nhds hy] with t ht
    exact deriv_mul (hχd t) (hfd t ht)
  refine ⟨?_, ?_⟩
  · exact deriv_mul (hχd y) (hfd y hy)
  · have hA1 : HasDerivAt (fun t => deriv χ t * f t)
        (deriv (deriv χ) y * f y + deriv χ y * deriv f y) y :=
      (hχ'd y).hasDerivAt.mul (hfd y hy).hasDerivAt
    have hA2 : HasDerivAt (fun t => χ t * deriv f t)
        (deriv χ y * deriv f y + χ y * deriv (deriv f) y) y :=
      (hχd y).hasDerivAt.mul (hf'd y hy).hasDerivAt
    rw [hder.deriv_eq]
    exact (hA1.add hA2).deriv.trans (by ring)

/-- Bounds for `χ · f` at a point of the open set: `|∂_y (χ f)| ≤ (M₁ + M₀) B`, `|∂_y² (χ f)| ≤ (M₂ + 2 M₁ + M₀) B`. -/
theorem cut_bounds {χ f : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {y : ℝ} (hy : y ∈ U) {M0 M1 M2 B : ℝ}
    (hM0 : |χ y| ≤ M0) (hM1 : |deriv χ y| ≤ M1) (hM2 : |deriv (deriv χ) y| ≤ M2)
    (hB0 : |f y| ≤ B) (hB1 : |deriv f y| ≤ B) (hB2 : |deriv (deriv f) y| ≤ B) :
    |deriv (fun t => χ t * f t) y| ≤ (M1 + M0) * B ∧
      |deriv (deriv (fun t => χ t * f t)) y| ≤ (M2 + 2 * M1 + M0) * B := by
  obtain ⟨e1, e2⟩ := deriv_cut_mul hχ hU hf hy
  have hB : 0 ≤ B := (abs_nonneg _).trans hB0
  have hM0' : 0 ≤ M0 := (abs_nonneg _).trans hM0
  have hM1' : 0 ≤ M1 := (abs_nonneg _).trans hM1
  have hM2' : 0 ≤ M2 := (abs_nonneg _).trans hM2
  constructor
  · rw [e1]
    have t1 : |deriv χ y * f y| ≤ M1 * B := by
      rw [abs_mul]; exact mul_le_mul hM1 hB0 (abs_nonneg _) hM1'
    have t2 : |χ y * deriv f y| ≤ M0 * B := by
      rw [abs_mul]; exact mul_le_mul hM0 hB1 (abs_nonneg _) hM0'
    calc _ ≤ |deriv χ y * f y| + |χ y * deriv f y| := abs_add_le _ _
      _ ≤ M1 * B + M0 * B := add_le_add t1 t2
      _ = (M1 + M0) * B := by ring
  · rw [e2]
    have t1 : |deriv (deriv χ) y * f y| ≤ M2 * B := by
      rw [abs_mul]; exact mul_le_mul hM2 hB0 (abs_nonneg _) hM2'
    have t2 : |2 * deriv χ y * deriv f y| ≤ 2 * M1 * B := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := mul_le_mul hM1 hB1 (abs_nonneg _) hM1'
      nlinarith [this]
    have t3 : |χ y * deriv (deriv f) y| ≤ M0 * B := by
      rw [abs_mul]; exact mul_le_mul hM0 hB2 (abs_nonneg _) hM0'
    calc _ ≤ |deriv (deriv χ) y * f y + 2 * deriv χ y * deriv f y| + |χ y * deriv (deriv f) y| :=
          abs_add_le _ _
      _ ≤ (|deriv (deriv χ) y * f y| + |2 * deriv χ y * deriv f y|) + |χ y * deriv (deriv f) y| := by
          gcongr; exact abs_add_le _ _
      _ ≤ M2 * B + 2 * M1 * B + M0 * B := by linarith
      _ = (M2 + 2 * M1 + M0) * B := by ring

/-- **`pieceL` is local**: it only sees its argument on `(ξ_*, Y_c]`, at the nodes, at `χ̃_1 = χ'_1` and near `ξ_*`. -/
theorem pieceL_congr_of_eq (P : UpperParams) (c d s : ℝ) (hs : 0 < s) (g g' : ℝ → ℝ)
    (hg : ∀ y ∈ Icc (xiStar - s) (xiStar + s), g y = g' y)
    (hY : pieceYc P.toCutoffParams c ≤ xiStar + s)
    (hn : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ) ∈ Icc (xiStar - s) (xiStar + s))
    (h1 : chi1 P.toCutoffParams c d ∈ Icc (xiStar - s) (xiStar + s)) :
    pieceL P c d g = pieceL P c d g' := by
  unfold pieceL
  have hint : (∫ y in Ioc xiStar (pieceYc P.toCutoffParams c), 2 * deriv (Mc P.toCutoffParams c) y * g y) =
      ∫ y in Ioc xiStar (pieceYc P.toCutoffParams c), 2 * deriv (Mc P.toCutoffParams c) y * g' y := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hyI : y ∈ Icc (xiStar - s) (xiStar + s) :=
      ⟨by linarith [hy.1], by linarith [hy.2, hY]⟩
    simp only [hg y hyI]
  have hsum : ∑ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      g (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
        g' (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun j hj => hg _ (hn j hj)
  have hev : g =ᶠ[𝓝 xiStar] g' := by
    filter_upwards [Ioo_mem_nhds (by linarith : xiStar - s < xiStar) (by linarith : xiStar < xiStar + s)]
      with y hy using hg y ⟨hy.1.le, hy.2.le⟩
  have hd : deriv g xiStar = deriv g' xiStar := hev.deriv_eq
  have hx : g xiStar = g' xiStar := hg xiStar ⟨by linarith, by linarith⟩
  rw [hint, hsum, hg _ h1, hx, hd]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.cutoff_chartKer_contDiff3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoff_chartKer_contDiff3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.fderiv_pair_eq_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_pair_eq_deriv

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.cut_slice_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cut_slice_deriv

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.deriv_cut_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deriv_cut_mul

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.cut_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cut_bounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_congr_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_congr_of_eq

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `C^3` version of `cutoff_chartKer_contDiff` (K1): the cutoff kernel is `C^3` on `ℝ²`. -/
theorem cutoff_chartKer_contDiff3Of (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {U : Set ℝ} (hU : IsOpen U) (m R : ℝ)
    (hIR : Icc (m - R) (m + R) ⊆ U) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ t, t ∉ Icc (m - R) (m + R) → χ t = 0)
    (hker : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => chartKerOf D P c p.1 p.2) (U ×ˢ U)) :
    ContDiff ℝ 3 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKerOf D P c p.1 p.2) := by
  have hA : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => χ p.1) univ :=
    ((hχ.comp contDiff_fst).of_le (by norm_num)).contDiffOn
  have hB : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => χ p.2) univ :=
    ((hχ.comp contDiff_snd).of_le (by norm_num)).contDiffOn
  have hGU : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKerOf D P c p.1 p.2) (U ×ˢ U) :=
    (hA.mono (subset_univ _)).mul (hB.mono (subset_univ _)) |>.mul hker
  have hGu : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKerOf D P c p.1 p.2)
      {p : ℝ × ℝ | p.1 ∉ Icc (m - R) (m + R)} :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun p hp => by
      simp only [hχ0 p.1 hp, zero_mul]
  have hGv : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKerOf D P c p.1 p.2)
      {p : ℝ × ℝ | p.2 ∉ Icc (m - R) (m + R)} :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun p hp => by
      simp only [hχ0 p.2 hp, mul_zero, zero_mul]
  have hUopen : IsOpen (U ×ˢ U) := hU.prod hU
  have hu : IsOpen {p : ℝ × ℝ | p.1 ∉ Icc (m - R) (m + R)} :=
    isClosed_Icc.isOpen_compl.preimage continuous_fst
  have hv : IsOpen {p : ℝ × ℝ | p.2 ∉ Icc (m - R) (m + R)} :=
    isClosed_Icc.isOpen_compl.preimage continuous_snd
  rw [contDiff_iff_contDiffAt]
  rintro ⟨a, b⟩
  by_cases ha : a ∈ Icc (m - R) (m + R)
  · by_cases hb : b ∈ Icc (m - R) (m + R)
    · exact hGU.contDiffAt (hUopen.mem_nhds ⟨hIR ha, hIR hb⟩)
    · exact hGv.contDiffAt (hv.mem_nhds hb)
  · exact hGu.contDiffAt (hu.mem_nhds ha)


/-- **`pieceL` is local**: it only sees its argument on `(ξ_*, Y_c]`, at the nodes, at `χ̃_1 = χ'_1` and near `ξ_*`. -/
theorem pieceL_congr_of_eqOf (D : OuterTipDatum) (P : UpperParams) (c d s : ℝ) (hs : 0 < s) (g g' : ℝ → ℝ)
    (hg : ∀ y ∈ Icc (xiStar - s) (xiStar + s), g y = g' y)
    (hY : pieceYcOf D P.toCutoffParams c ≤ xiStar + s)
    (hn : ∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      chiTildeOf D P.toCutoffParams c ((j + 2 : ℕ) : ℝ) ∈ Icc (xiStar - s) (xiStar + s))
    (h1 : chi1Of D P.toCutoffParams c d ∈ Icc (xiStar - s) (xiStar + s)) :
    pieceLOf D P c d g = pieceLOf D P c d g' := by
  unfold pieceLOf
  have hint : (∫ y in Ioc xiStar (pieceYcOf D P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y) =
      ∫ y in Ioc xiStar (pieceYcOf D P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g' y := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hyI : y ∈ Icc (xiStar - s) (xiStar + s) :=
      ⟨by linarith [hy.1], by linarith [hy.2, hY]⟩
    simp only [hg y hyI]
  have hsum : ∑ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
      g (chiTildeOf D P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
        g' (chiTildeOf D P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun j hj => hg _ (hn j hj)
  have hev : g =ᶠ[𝓝 xiStar] g' := by
    filter_upwards [Ioo_mem_nhds (by linarith : xiStar - s < xiStar) (by linarith : xiStar < xiStar + s)]
      with y hy using hg y ⟨hy.1.le, hy.2.le⟩
  have hd : deriv g xiStar = deriv g' xiStar := hev.deriv_eq
  have hx : g xiStar = g' xiStar := hg xiStar ⟨by linarith, by linarith⟩
  rw [hint, hsum, hg _ h1, hx, hd]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.cutoff_chartKer_contDiff3Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoff_chartKer_contDiff3Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_congr_of_eqOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_congr_of_eqOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
