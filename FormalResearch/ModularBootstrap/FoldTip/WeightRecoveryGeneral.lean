module

public import FormalResearch.ModularBootstrap.FoldTip.Hypotheses

/-!
# General Weight Recovery (`ft:WR`, Paper I Lemma WR)

Closes Lemma WR (`ft:WR`, `CFT/sign_uncertainty/paper/fold_dual_measures.tex`, lines 71–112)
in its full stated generality:

* `ft_WR_general`: for **any** real entire function `N` whose real zeros are `z_0 > z_1 > ...`
  (finitely or infinitely many, indexed by `{j : ℕ // (j : ℕ∞) < Ntop}` for any `Ntop : ℕ∞`),
  all simple, with `m ≥ 1`, `(m : ℕ∞) ≤ Ntop`, and `z_{m-1} < 0`:
  `G(u) = (-1)^m N(u)^2 / ∏_{i < m} (u - z_i)` and any positive Radon measure `μ` carried by
  `S = {z_0, ..., z_{m-2}} ∪ (-∞, z_{m-1}]` obeying the pairing inequalities for `R = 1`
  and types `(i)`–`(ii)` satisfies `μ = ∑_j ω_j δ_{z_j}`.

### Bochner vs. extended-real integration convention
In Paper I (`fold_dual_measures.tex:85, 92-94`), `∫ R G dμ ≤ ∫ R G du` is stated in the
extended-real sense (well-defined in `(-∞, +∞]` because `R G > 0` near `-∞` and `μ` is Radon on
`S`). Since Mathlib's real Bochner integral `∫ u, f u ∂μ` returns `0` when `f ∉ L¹(μ)`, only the
nonnegative `R = 1` test (`G ≥ 0` on `S`, `∫ G du = ∑_j ω_j G(z_j) = 0`) is written with the
extended-real Lebesgue integral `h_one_lint : ∫⁻ u, ENNReal.ofReal (G u).re ∂μ = 0`. That single
test forces `μ` to be concentrated on `{z_j}`, after which every `R` of type `(i)` or `(ii)`
vanishes at all but at most two nodes and is **automatically** Bochner-integrable with respect to
`μ` (with no a priori `Integrable ... μ` hypothesis). See `DualMeasures.ft_WR_hb` and
`DualMeasures.lemma_WR` for the specialization to `D : ShellHBData`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.FoldTip

open FormalResearch.Special FormalResearch.SignUncertainty

/-! ### Iterated entire division `wrDivByFin` and general test windows -/

/-- Iterated `dslope` dividing an entire function `f` by `∏_{i < k} (u - pts i)`. -/
noncomputable def wrDivByFin (f : ℂ → ℂ) : (k : ℕ) → (Fin k → ℝ) → ℂ → ℂ
  | 0, _ => f
  | k + 1, pts => dslope (wrDivByFin f k (fun i => pts i.castSucc)) (pts (Fin.last k) : ℂ)

private lemma differentiable_dslope_univ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    Differentiable ℂ (dslope f a) :=
  differentiableOn_univ.mp <|
    (Complex.differentiableOn_dslope (s := univ) Filter.univ_mem).mpr hf.differentiableOn

lemma wrDivByFin_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∀ (k : ℕ) (pts : Fin k → ℝ), Differentiable ℂ (wrDivByFin f k pts)
  | 0, _ => hf
  | k + 1, pts =>
      differentiable_dslope_univ (wrDivByFin_differentiable hf k (fun i => pts i.castSucc)) _

lemma wrDivByFin_real {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hreal : ∀ x : ℝ, (f (x : ℂ)).im = 0) :
    ∀ (k : ℕ) (pts : Fin k → ℝ) (x : ℝ), (wrDivByFin f k pts (x : ℂ)).im = 0
  | 0, _, x => hreal x
  | k + 1, pts, x => by
      let g := wrDivByFin f k (fun i => pts i.castSucc)
      have hg_diff : Differentiable ℂ g := wrDivByFin_differentiable hf k _
      have hg_real : ∀ y : ℝ, (g (y : ℂ)).im = 0 := wrDivByFin_real hf hreal k _
      let a : ℝ := pts (Fin.last k)
      change (dslope g (a : ℂ) (x : ℂ)).im = 0
      by_cases hxa : x = a
      · rw [hxa, dslope_same]
        have hder : HasDerivAt (fun t : ℝ => (g (t : ℂ)).im) (deriv g (a : ℂ)).im a :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt a (hg_diff (a : ℂ)).hasDerivAt.comp_ofReal
        have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 a := hasDerivAt_const a 0
        rw [show (fun t : ℝ => (g (t : ℂ)).im) = fun _ => 0 from funext hg_real] at hder
        exact hder.unique hconst
      · have hne : (x : ℂ) ≠ (a : ℂ) := fun h => hxa (Complex.ofReal_injective h)
        rw [dslope_of_ne _ hne, slope_def_field]
        have hgx : g (x : ℂ) = ((g (x : ℂ)).re : ℂ) := Complex.ext rfl (hg_real x)
        have hga : g (a : ℂ) = ((g (a : ℂ)).re : ℂ) := Complex.ext rfl (hg_real a)
        rw [hgx, hga, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_im]

lemma wrDivByFin_mul_prod {f : ℂ → ℂ} :
    ∀ (k : ℕ) (pts : Fin k → ℝ), Function.Injective pts → (∀ i : Fin k, f (pts i : ℂ) = 0) →
      ∀ u : ℂ, wrDivByFin f k pts u * ∏ i : Fin k, (u - (pts i : ℂ)) = f u
  | 0, _, _, _, u => by simp [wrDivByFin]
  | k + 1, pts, hinj, hzeros, u => by
      let pts' : Fin k → ℝ := fun i => pts i.castSucc
      have hinj' : Function.Injective pts' := fun a b h => Fin.castSucc_injective k (hinj h)
      have hzeros' : ∀ i : Fin k, f (pts' i : ℂ) = 0 := fun i => hzeros i.castSucc
      have ih := wrDivByFin_mul_prod k pts' hinj' hzeros'
      let a : ℝ := pts (Fin.last k)
      have hga : wrDivByFin f k pts' (a : ℂ) = 0 := by
        have h1 := ih (a : ℂ)
        rw [hzeros (Fin.last k)] at h1
        have hprod_ne : ∏ i : Fin k, ((a : ℂ) - (pts' i : ℂ)) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro i _ hsub
          have heq : a = pts' i := Complex.ofReal_injective (sub_eq_zero.mp hsub)
          exact Fin.castSucc_lt_last i |>.ne (hinj heq).symm
        exact (mul_eq_zero.mp h1).resolve_right hprod_ne
      rw [Fin.prod_univ_castSucc]
      change dslope (wrDivByFin f k pts') (a : ℂ) u * ((∏ i : Fin k, (u - (pts' i : ℂ))) * (u - (a : ℂ))) = f u
      have hsub : (u - (a : ℂ)) * dslope (wrDivByFin f k pts') (a : ℂ) u = wrDivByFin f k pts' u := by
        simpa [smul_eq_mul, hga] using sub_smul_dslope (wrDivByFin f k pts') (a : ℂ) u
      calc dslope (wrDivByFin f k pts') (a : ℂ) u * ((∏ i : Fin k, (u - (pts' i : ℂ))) * (u - (a : ℂ)))
          = ((u - (a : ℂ)) * dslope (wrDivByFin f k pts') (a : ℂ) u) * ∏ i : Fin k, (u - (pts' i : ℂ)) := by ring
        _ = wrDivByFin f k pts' u * ∏ i : Fin k, (u - (pts' i : ℂ)) := by rw [hsub]
        _ = f u := ih u

/-- Top `m` nodes extracted from an enumeration `z : {j : ℕ // (j : ℕ∞) < Ntop} → ℝ`. -/
def wrTopPts {Ntop : ℕ∞} {m : ℕ} (hm_le : (m : ℕ∞) ≤ Ntop)
    (z : {j : ℕ // (j : ℕ∞) < Ntop} → ℝ) : Fin m → ℝ :=
  fun i => z ⟨i.1, lt_of_lt_of_le (by exact_mod_cast i.2) hm_le⟩

/-- General profile `G_N(u) = (-1)^m N(u)^2 / ∏_{i < m} (u - z_i)` resolved at all `z_i` via
`wrDivByFin`. -/
noncomputable def wrG (N : ℂ → ℂ) (m : ℕ) (pts : Fin m → ℝ) (u : ℂ) : ℂ :=
  (((-1 : ℝ) ^ m : ℝ) : ℂ) * N u * wrDivByFin N m pts u

/-- General type `(i)` test window `((u - p)/(u - z_i)) G(u)` resolved via `dslope`. -/
noncomputable def wrSimpleTest (G : ℂ → ℂ) (zi p : ℝ) (u : ℂ) : ℂ :=
  G u + ((zi - p : ℝ) : ℂ) * dslope G (zi : ℂ) u

/-- General type `(ii)` test window `((u - b)/(u - z_k))^2 ((u - q)/(u - z_m)) G(u)` resolved via
iterated `dslope`. -/
noncomputable def wrPairedTest (G : ℂ → ℂ) (zm zk b q : ℝ) (u : ℂ) : ℂ :=
  let H1 := fun v : ℂ => G v + ((zm - q : ℝ) : ℂ) * dslope G (zm : ℂ) v
  let H2 := fun v : ℂ => H1 v + ((zk - b : ℝ) : ℂ) * dslope H1 (zk : ℂ) v
  H2 u + ((zk - b : ℝ) : ℂ) * dslope H2 (zk : ℂ) u

/-- General atomic decomposition of a measure concentrated on `Set.range z` for an injective
enumeration `z : ι → ℝ` (`[Countable ι]`). -/
lemma measure_eq_sum_atoms {ι : Type*} [Countable ι] {z : ι → ℝ} (hinj : Function.Injective z)
    {μ : Measure ℝ} (h : μ (Set.range z)ᶜ = 0) :
    μ = Measure.sum fun j : ι => μ {z j} • Measure.dirac (z j) := by
  have hm : MeasurableSet (Set.range z) := (Set.countable_range z).measurableSet
  ext s hs
  rw [Measure.sum_apply _ hs]
  have h1 : μ s = μ (s ∩ Set.range z) := by
    have := measure_inter_add_sdiff s hm (μ := μ)
    have h0 : μ (s \ Set.range z) = 0 := measure_mono_null (fun _ hx => hx.2) h
    rw [h0, add_zero] at this
    exact this.symm
  have h2 : s ∩ Set.range z = ⋃ j : ι, (s ∩ {z j}) := by
    ext x; simp only [mem_inter_iff, mem_range, mem_iUnion, mem_singleton_iff]
    exact ⟨fun ⟨hx, j, hj⟩ => ⟨j, hx, hj.symm⟩, fun ⟨j, hx, hj⟩ => ⟨hx, j, hj.symm⟩⟩
  rw [h1, h2, measure_iUnion]
  · congr 1; ext j
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases hj : z j ∈ s
    · have : s ∩ {z j} = {z j} := by
        ext x; simp only [mem_inter_iff, mem_singleton_iff]
        exact ⟨fun hx => hx.2, by rintro rfl; exact ⟨hj, rfl⟩⟩
      simp [this, Set.indicator_of_mem hj]
    · have : s ∩ {z j} = ∅ := by
        ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
        intro _ heq; subst heq; exact hj ‹_›
      simp [this, Set.indicator_of_notMem hj]
  · intro i j hij
    exact Set.disjoint_left.2 fun _ hxi hxj => hij (hinj (hxi.2.symm.trans hxj.2))
  · exact fun _ => hs.inter (measurableSet_singleton _)

/-- For a Radon measure concentrated on `Set.range z`, ANY continuous function vanishing outside
a finite subset `T` of indices is automatically integrable and its integral is the finite sum over `T`. -/
lemma integral_eq_sum_atoms_finset {ι : Type*} [Countable ι] {z : ι → ℝ} (hinj : Function.Injective z)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (h : μ (Set.range z)ᶜ = 0)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (T : Finset ι) (hg_out : ∀ j ∉ T, g (z j) = 0) :
    ∫ u, g u ∂μ = ∑ j ∈ T, g (z j) * (μ {z j}).toReal := by
  have hsum : μ = Measure.sum fun j => μ {z j} • Measure.dirac (z j) := measure_eq_sum_atoms hinj h
  have hfin_meas : ∀ j : ι, μ {z j} ≠ ⊤ := fun j => (measure_singleton_lt_top (μ := μ)).ne
  have hint_sum : Integrable g (Measure.sum fun j => μ {z j} • Measure.dirac (z j)) := by
    refine ⟨hg_cont.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_sum_measure]
    have hterm : ∀ j, ∫⁻ u, ‖g u‖ₑ ∂(μ {z j} • Measure.dirac (z j)) =
        μ {z j} * ENNReal.ofReal |g (z j)| := fun j => by
      rw [lintegral_smul_measure, lintegral_dirac' _ hg_cont.measurable.eNorm, smul_eq_mul,
        Real.eNorm_eq_ofReal_abs]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := T)]
    · exact ENNReal.sum_lt_top.2 fun j _ => ENNReal.mul_lt_top (hfin_meas j).lt_top ENNReal.ofReal_lt_top
    · intro j hj; simp [hg_out j hj]
  calc ∫ u, g u ∂μ
      = ∫ u, g u ∂(Measure.sum fun j => μ {z j} • Measure.dirac (z j)) := by congr 1
    _ = ∑' j, ∫ u, g u ∂(μ {z j} • Measure.dirac (z j)) := integral_sum_measure hint_sum
    _ = ∑' j, g (z j) * (μ {z j}).toReal := by
        refine tsum_congr fun j => ?_
        rw [integral_smul_measure, integral_dirac, smul_eq_mul, mul_comm]
    _ = ∑ j ∈ T, g (z j) * (μ {z j}).toReal := tsum_eq_sum fun j hj => by simp [hg_out j hj]

/-! ### General Lemma WR (`ft:WR`) -/

/-- **Lemma WR (`ft:WR`, Paper I Appendix `ft:dual`, general real-entire form)**:
for any real-entire `N` whose real zeros are `z_0 > z_1 > ...` (finitely or infinitely many,
indexed by `Idx := {j : ℕ // (j : ℕ∞) < Ntop}`), all simple, with `m ≥ 1`, `(m : ℕ∞) ≤ Ntop`,
and `z_{m-1} < 0`: any positive Radon measure `μ` carried by
`S = {z_0, ..., z_{m-2}} ∪ (-∞, z_{m-1}]` obeying the pairing inequalities for `R = 1`
(via `lintegral`, no a priori integrability assumption) and types `(i)`–`(ii)` coincides with
`∑_j ω_j δ_{z_j}`. -/
theorem ft_WR_general {Ntop : ℕ∞} {m : ℕ} (hm1 : 1 ≤ m) (hm_le : (m : ℕ∞) ≤ Ntop)
    {N : ℂ → ℂ} (hN_diff : Differentiable ℂ N) (hN_real : ∀ x : ℝ, (N (x : ℂ)).im = 0)
    {z : {j : ℕ // (j : ℕ∞) < Ntop} → ℝ} (hz_anti : StrictAnti z)
    (hz_zeros : ∀ j, N (z j : ℂ) = 0 ∧ deriv N (z j : ℂ) ≠ 0)
    (hz_all : ∀ x : ℝ, N (x : ℂ) = 0 → x ∈ Set.range z)
    (hzm_neg : z ⟨m - 1, lt_of_lt_of_le (by exact_mod_cast (Nat.sub_lt hm1 zero_lt_one)) hm_le⟩ < 0)
    {ω : {j : ℕ // (j : ℕ∞) < Ntop} → ℝ}
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (hsupp : μ ((Set.range (wrTopPts hm_le z)) ∪
      Iic (z ⟨m - 1, lt_of_lt_of_le (by exact_mod_cast (Nat.sub_lt hm1 zero_lt_one)) hm_le⟩))ᶜ = 0)
    (h_one_lint : ∫⁻ u : ℝ, ENNReal.ofReal (wrG N m (wrTopPts hm_le z) (u : ℂ)).re ∂μ = 0)
    (h_simple : ∀ i : Fin m, ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℝ, 0 < |p - wrTopPts hm_le z i| → |p - wrTopPts hm_le z i| < δ → (i.1 = m - 1 → p < 0) →
        HasSum (fun j => ω j * (wrSimpleTest (wrG N m (wrTopPts hm_le z)) (wrTopPts hm_le z i) p (z j : ℂ)).re)
          (∫ u : ℝ, (wrSimpleTest (wrG N m (wrTopPts hm_le z)) (wrTopPts hm_le z i) p (u : ℂ)).re) ∧
        ∫ u : ℝ, (wrSimpleTest (wrG N m (wrTopPts hm_le z)) (wrTopPts hm_le z i) p (u : ℂ)).re ∂μ ≤
          ∫ u : ℝ, (wrSimpleTest (wrG N m (wrTopPts hm_le z)) (wrTopPts hm_le z i) p (u : ℂ)).re)
    (h_paired : ∀ k : {j : ℕ // (j : ℕ∞) < Ntop}, m ≤ k.1 → ∀ (b q : ℝ),
      b < 0 → b ≠ z k → q < 0 →
      q ≠ z ⟨m - 1, lt_of_lt_of_le (by exact_mod_cast (Nat.sub_lt hm1 zero_lt_one)) hm_le⟩ →
      q ≠ z k → (∀ i : Fin m, i.1 < m - 1 → q < wrTopPts hm_le z i) →
        HasSum (fun j => ω j * (wrPairedTest (wrG N m (wrTopPts hm_le z))
            (z ⟨m - 1, lt_of_lt_of_le (by exact_mod_cast (Nat.sub_lt hm1 zero_lt_one)) hm_le⟩)
            (z k) b q (z j : ℂ)).re)
          (∫ u : ℝ, (wrPairedTest (wrG N m (wrTopPts hm_le z))
            (z ⟨m - 1, lt_of_lt_of_le (by exact_mod_cast (Nat.sub_lt hm1 zero_lt_one)) hm_le⟩)
            (z k) b q (u : ℂ)).re) ∧
        ∫ u : ℝ, (wrPairedTest (wrG N m (wrTopPts hm_le z))
            (z ⟨m - 1, lt_of_lt_of_le (by exact_mod_cast (Nat.sub_lt hm1 zero_lt_one)) hm_le⟩)
            (z k) b q (u : ℂ)).re ∂μ ≤
          ∫ u : ℝ, (wrPairedTest (wrG N m (wrTopPts hm_le z))
            (z ⟨m - 1, lt_of_lt_of_le (by exact_mod_cast (Nat.sub_lt hm1 zero_lt_one)) hm_le⟩)
            (z k) b q (u : ℂ)).re) :
    μ = Measure.sum fun j => ENNReal.ofReal (ω j) • Measure.dirac (z j) := by
  classical
  let Idx := {j : ℕ // (j : ℕ∞) < Ntop}
  let pts : Fin m → ℝ := wrTopPts hm_le z
  let G : ℂ → ℂ := wrG N m pts
  let idx_m : Idx := ⟨m - 1, lt_of_lt_of_le (by exact_mod_cast (Nat.sub_lt hm1 zero_lt_one)) hm_le⟩
  let zm : ℝ := z idx_m
  have hpts_inj : Function.Injective pts := fun a b h => by
    have h1 := hz_anti.injective h
    exact Fin.ext (by simpa using congrArg Subtype.val h1)
  have hpts_zeros : ∀ i : Fin m, N (pts i : ℂ) = 0 := fun i => (hz_zeros _).1
  have hG_diff : Differentiable ℂ G :=
    ((differentiable_const _).mul hN_diff).mul (wrDivByFin_differentiable hN_diff m pts)
  have hG_real : ∀ x : ℝ, (G (x : ℂ)).im = 0 := fun x => by
    dsimp only [G, wrG]
    have h1 : N (x : ℂ) = ((N (x : ℂ)).re : ℂ) := Complex.ext rfl (hN_real x)
    have h2 : wrDivByFin N m pts (x : ℂ) = ((wrDivByFin N m pts (x : ℂ)).re : ℂ) :=
      Complex.ext rfl (wrDivByFin_real hN_diff hN_real m pts x)
    rw [h1, h2]; simp only [← Complex.ofReal_mul, Complex.ofReal_im]
  have hG_prod : ∀ u : ℂ, G u * ∏ i : Fin m, (u - (pts i : ℂ)) =
      (((-1 : ℝ) ^ m : ℝ) : ℂ) * N u ^ 2 := fun u => by
    dsimp only [G, wrG]
    have h1 := wrDivByFin_mul_prod m pts hpts_inj hpts_zeros u
    calc (((-1 : ℝ) ^ m : ℝ) : ℂ) * N u * wrDivByFin N m pts u * ∏ i : Fin m, (u - (pts i : ℂ))
        = (((-1 : ℝ) ^ m : ℝ) : ℂ) * N u * (wrDivByFin N m pts u * ∏ i : Fin m, (u - (pts i : ℂ))) := by ring
      _ = (((-1 : ℝ) ^ m : ℝ) : ℂ) * N u * N u := by rw [h1]
      _ = (((-1 : ℝ) ^ m : ℝ) : ℂ) * N u ^ 2 := by ring
  have hG_zero_at : ∀ j : Idx, G (z j : ℂ) = 0 := fun j => by
    dsimp only [G, wrG]; rw [(hz_zeros j).1, mul_zero, zero_mul]
  have hG_pos_off : ∀ u : ℝ, u < zm → u ∉ Set.range z → 0 < (G (u : ℂ)).re := by
    intro u hu hu_not
    have hNu_ne : N (u : ℂ) ≠ 0 := fun h0 => hu_not (hz_all u h0)
    have hNu_re : (N (u : ℂ)).re ≠ 0 := fun h0 => hNu_ne (Complex.ext h0 (hN_real u))
    have hprod_pos : 0 < ∏ i : Fin m, (pts i - u) := by
      refine Finset.prod_pos fun i _ => sub_pos.mpr (lt_of_lt_of_le hu ?_)
      have hle : i.1 ≤ m - 1 := Nat.le_sub_one_of_lt i.2
      exact hz_anti.antitone (Subtype.mk_le_mk.mpr hle)
    have hprod_eq : ∏ i : Fin m, ((u : ℂ) - (pts i : ℂ)) =
        (((-1 : ℝ) ^ m * ∏ i : Fin m, (pts i - u) : ℝ) : ℂ) := by
      have h1 : ∀ i : Fin m, (u : ℂ) - (pts i : ℂ) = -((pts i : ℂ) - (u : ℂ)) := fun _ => by ring
      simp_rw [h1]
      rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      push_cast; rfl
    have hp := hG_prod (u : ℂ)
    rw [hprod_eq, show G (u : ℂ) = ((G (u : ℂ)).re : ℂ) from Complex.ext rfl (hG_real u),
      show N (u : ℂ) = ((N (u : ℂ)).re : ℂ) from Complex.ext rfl (hN_real u)] at hp
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_pow] at hp
    have hre := Complex.ofReal_injective hp
    have hsign_ne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have heq : (G (u : ℂ)).re = (N (u : ℂ)).re ^ 2 / ∏ i : Fin m, (pts i - u) := by
      have hden_ne : (-1 : ℝ) ^ m * ∏ i : Fin m, (pts i - u) ≠ 0 := mul_ne_zero hsign_ne hprod_pos.ne'
      have h1 : (G (u : ℂ)).re = ((-1 : ℝ) ^ m * (N (u : ℂ)).re ^ 2) / ((-1 : ℝ) ^ m * ∏ i : Fin m, (pts i - u)) :=
        eq_div_of_mul_eq hden_ne hre
      rw [h1]; field_simp [hsign_ne, hprod_pos.ne']
    rw [heq]; exact div_pos (sq_pos_of_ne_zero hNu_re) hprod_pos
  -- Step 1: `R = 1` lintegral = 0 forces `μ` to be concentrated on `Set.range z`
  have hconc : μ (Set.range z)ᶜ = 0 := by
    have hmeas : Measurable (fun u : ℝ => ENNReal.ofReal (G (u : ℂ)).re) :=
      ENNReal.measurable_ofReal.comp
        (Complex.continuous_re.comp (hG_diff.continuous.comp Complex.continuous_ofReal)).measurable
    have hae0 : ∀ᵐ (u : ℝ) ∂μ, ENNReal.ofReal (G (u : ℂ)).re = 0 :=
      (lintegral_eq_zero_iff hmeas).mp h_one_lint
    have hae_mem : ∀ᵐ (u : ℝ) ∂μ, u ∈ Set.range z := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hsupp, hae0] with u huS hu0
      simp only [mem_compl_iff, not_not, mem_union, mem_range, mem_Iic] at huS
      rcases huS with ⟨i, rfl⟩ | huzm
      · exact ⟨⟨i.1, lt_of_lt_of_le (by exact_mod_cast i.2) hm_le⟩, rfl⟩
      · rcases huzm.eq_or_lt with rfl | hlt
        · exact ⟨idx_m, rfl⟩
        · by_contra hnot
          exact (ENNReal.ofReal_pos.mpr (hG_pos_off u hlt hnot)).ne' hu0
    exact measure_eq_zero_iff_ae_notMem.2 (hae_mem.mono fun _ h => not_not.mpr h)
  have hweight_of_le_ge : ∀ (x ω0 v₁ v₂ : ℝ), v₁ < 0 → 0 < v₂ →
      x * v₁ ≤ ω0 * v₁ → x * v₂ ≤ ω0 * v₂ → x = ω0 := fun x ω0 v₁ v₂ hv₁ hv₂ h₁ h₂ =>
    le_antisymm (by nlinarith only [hv₂, h₂]) (by nlinarith only [hv₁, h₁])
  have hprod_diff : ∀ (s : Finset (Fin m)) (u : ℂ),
      DifferentiableAt ℂ (fun v : ℂ => ∏ j ∈ s, (v - (pts j : ℂ))) u := fun s u => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (differentiableAt_id.sub (differentiableAt_const _)).mul ih
  -- Step 2: Simple nodes `i : Fin m`
  have hG_deriv_ne : ∀ i : Fin m, (deriv G (pts i : ℂ)).re ≠ 0 := by
    intro i
    have hG'_im : (deriv G (pts i : ℂ)).im = 0 := by
      have hder : HasDerivAt (fun t : ℝ => (G (t : ℂ)).im) (deriv G (pts i : ℂ)).im (pts i) :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt (pts i) (hG_diff (pts i : ℂ)).hasDerivAt.comp_ofReal
      rw [show (fun t : ℝ => (G (t : ℂ)).im) = fun _ => 0 from funext hG_real] at hder
      exact hder.unique (hasDerivAt_const _ 0)
    intro hre0
    have hG'0 : deriv G (pts i : ℂ) = 0 := Complex.ext hre0 hG'_im
    have hQ_ne : wrDivByFin N m pts (pts i : ℂ) ≠ 0 := by
      let R_i : ℂ → ℂ := fun u => wrDivByFin N m pts u * ∏ j ∈ Finset.univ.erase i, (u - (pts j : ℂ))
      have hR_diff : DifferentiableAt ℂ R_i (pts i : ℂ) :=
        (wrDivByFin_differentiable hN_diff m pts (pts i : ℂ)).mul (hprod_diff _ _)
      have hlin : HasDerivAt (fun u : ℂ => u - (pts i : ℂ)) 1 (pts i : ℂ) := by
        simpa using (hasDerivAt_id (pts i : ℂ)).sub_const (pts i : ℂ)
      have hmul_eq : (fun u : ℂ => (u - (pts i : ℂ)) * R_i u) = N := by
        ext u
        have h1 := wrDivByFin_mul_prod m pts hpts_inj hpts_zeros u
        have h2 := (Finset.mul_prod_erase Finset.univ (fun j : Fin m => u - (pts j : ℂ)) (Finset.mem_univ i)).symm
        dsimp only [R_i]
        calc (u - (pts i : ℂ)) * (wrDivByFin N m pts u * ∏ j ∈ Finset.univ.erase i, (u - (pts j : ℂ)))
            = wrDivByFin N m pts u * ((u - (pts i : ℂ)) * ∏ j ∈ Finset.univ.erase i, (u - (pts j : ℂ))) := by ring
          _ = wrDivByFin N m pts u * ∏ j : Fin m, (u - (pts j : ℂ)) := by rw [← h2]
          _ = N u := h1
      have hderN : HasDerivAt N (R_i (pts i : ℂ)) (pts i : ℂ) := by
        rw [← hmul_eq]; simpa using hlin.fun_mul hR_diff.hasDerivAt
      intro hQ0
      have hR0 : R_i (pts i : ℂ) = 0 := by dsimp only [R_i]; rw [hQ0, zero_mul]
      exact (hz_zeros _).2 (hderN.deriv.trans hR0)
    have hderG : HasDerivAt G
        ((((-1 : ℝ) ^ m : ℝ) : ℂ) * deriv N (pts i : ℂ) * wrDivByFin N m pts (pts i : ℂ)) (pts i : ℂ) := by
      have h1 : HasDerivAt (fun u : ℂ => (((-1 : ℝ) ^ m : ℝ) : ℂ) * N u)
          ((((-1 : ℝ) ^ m : ℝ) : ℂ) * deriv N (pts i : ℂ)) (pts i : ℂ) :=
        (hN_diff (pts i : ℂ)).hasDerivAt.const_mul _
      have h2 := h1.fun_mul (wrDivByFin_differentiable hN_diff m pts (pts i : ℂ)).hasDerivAt
      have h3 : HasDerivAt (fun u : ℂ => (((-1 : ℝ) ^ m : ℝ) : ℂ) * N u * wrDivByFin N m pts u)
          ((((-1 : ℝ) ^ m : ℝ) : ℂ) * deriv N (pts i : ℂ) * wrDivByFin N m pts (pts i : ℂ)) (pts i : ℂ) := by
        simpa [hpts_zeros i] using h2
      exact h3
    have hne : ((((-1 : ℝ) ^ m : ℝ) : ℂ) * deriv N (pts i : ℂ) * wrDivByFin N m pts (pts i : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ (hz_zeros _).2) hQ_ne
      exact_mod_cast pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)
    exact hne (hderG.deriv.symm.trans hG'0)
  have hsimple_wt : ∀ i : Fin m,
      (μ {pts i}).toReal = ω ⟨i.1, lt_of_lt_of_le (by exact_mod_cast i.2) hm_le⟩ := by
    intro i
    let idx_i : Idx := ⟨i.1, lt_of_lt_of_le (by exact_mod_cast i.2) hm_le⟩
    obtain ⟨δ, hδ, hp⟩ := h_simple i
    let δ' : ℝ := min δ (|zm| / 2)
    have hδ' : 0 < δ' := lt_min hδ (half_pos (abs_pos.mpr hzm_neg.ne))
    have hstep : ∀ p : ℝ, 0 < |p - pts i| → |p - pts i| < δ' →
        (μ {pts i}).toReal * ((pts i - p) * (deriv G (pts i : ℂ)).re) ≤
          ω idx_i * ((pts i - p) * (deriv G (pts i : ℂ)).re) := by
      intro p hp0 hpδ
      have hp_zm : i.1 = m - 1 → p < 0 := fun hi => by
        have hpt_eq : pts i = zm := by dsimp only [pts, wrTopPts, zm, idx_m]; congr 1; exact Subtype.ext hi
        rw [hpt_eq] at hpδ
        have h1 := (abs_lt.mp (hpδ.trans_le (min_le_right _ _))).2
        rw [abs_of_neg hzm_neg] at h1
        linarith only [h1, hzm_neg]
      obtain ⟨hquad, hineq⟩ := hp p hp0 (hpδ.trans_le (min_le_left _ _)) hp_zm
      have hT_diff : Differentiable ℂ (wrSimpleTest G (pts i) p) :=
        hG_diff.add ((differentiable_const _).mul (differentiable_dslope_univ hG_diff _))
      have hT_cont : Continuous fun u : ℝ => (wrSimpleTest G (pts i) p (u : ℂ)).re :=
        Complex.continuous_re.comp (hT_diff.continuous.comp Complex.continuous_ofReal)
      have hT_other : ∀ j : Idx, j ≠ idx_i → (wrSimpleTest G (pts i) p (z j : ℂ)).re = 0 := by
        intro j hj
        have hne : (z j : ℂ) ≠ (pts i : ℂ) := fun h => hj (hz_anti.injective (Complex.ofReal_injective h))
        unfold wrSimpleTest
        rw [dslope_of_ne _ hne, slope_def_field, hG_zero_at j, show G (pts i : ℂ) = 0 from hG_zero_at idx_i]
        simp
      have hT_i : (wrSimpleTest G (pts i) p (pts i : ℂ)).re = (pts i - p) * (deriv G (pts i : ℂ)).re := by
        unfold wrSimpleTest
        rw [show G (pts i : ℂ) = 0 from hG_zero_at idx_i, zero_add, dslope_same, Complex.re_ofReal_mul]
      have hLHS : ∫ u : ℝ, (wrSimpleTest G (pts i) p (u : ℂ)).re ∂μ =
          (wrSimpleTest G (pts i) p (pts i : ℂ)).re * (μ {pts i}).toReal := by
        rw [integral_eq_sum_atoms_finset hz_anti.injective hconc hT_cont {idx_i}
          (fun j hj => hT_other j (by simpa using hj))]
        simp [idx_i, pts, wrTopPts]
      have hRHS : ∫ u : ℝ, (wrSimpleTest G (pts i) p (u : ℂ)).re =
          ω idx_i * (wrSimpleTest G (pts i) p (pts i : ℂ)).re := by
        have hsing : HasSum (fun j : Idx => ω j * (wrSimpleTest G (pts i) p (z j : ℂ)).re)
            (ω idx_i * (wrSimpleTest G (pts i) p (pts i : ℂ)).re) :=
          hasSum_single idx_i fun j hj => by rw [hT_other j hj, mul_zero]
        exact hquad.unique hsing
      change ∫ u : ℝ, (wrSimpleTest G (pts i) p (u : ℂ)).re ∂μ ≤
        ∫ u : ℝ, (wrSimpleTest G (pts i) p (u : ℂ)).re at hineq
      rw [hLHS, hRHS, hT_i] at hineq
      linarith only [hineq]
    have hG'ne := hG_deriv_ne i
    have h1 := hstep (pts i - δ' / 2)
      (by rw [show pts i - δ' / 2 - pts i = -(δ' / 2) by ring, abs_neg, abs_of_pos (by positivity)]; positivity)
      (by rw [show pts i - δ' / 2 - pts i = -(δ' / 2) by ring, abs_neg, abs_of_pos (by positivity)]; linarith only [hδ'])
    have h2 := hstep (pts i + δ' / 2)
      (by rw [show pts i + δ' / 2 - pts i = δ' / 2 by ring, abs_of_pos (by positivity)]; positivity)
      (by rw [show pts i + δ' / 2 - pts i = δ' / 2 by ring, abs_of_pos (by positivity)]; linarith only [hδ'])
    rw [show pts i - (pts i - δ' / 2) = δ' / 2 by ring] at h1
    rw [show pts i - (pts i + δ' / 2) = -(δ' / 2) by ring] at h2
    rcases lt_or_gt_of_ne hG'ne with hlt | hgt
    · exact hweight_of_le_ge _ _ ((δ' / 2) * (deriv G (pts i : ℂ)).re)
        ((-(δ' / 2)) * (deriv G (pts i : ℂ)).re)
        (mul_neg_of_pos_of_neg (by positivity) hlt)
        (mul_pos_of_neg_of_neg (by linarith only [hδ']) hlt) h1 h2
    · exact hweight_of_le_ge _ _ ((-(δ' / 2)) * (deriv G (pts i : ℂ)).re)
        ((δ' / 2) * (deriv G (pts i : ℂ)).re)
        (mul_neg_of_neg_of_pos (by linarith only [hδ']) hgt)
        (mul_pos (by positivity) hgt) h2 h1
  -- Step 3: Paired nodes `k` with `m ≤ k.1`
  have hzm_wt : (μ {zm}).toReal = ω idx_m := hsimple_wt ⟨m - 1, Nat.sub_lt hm1 zero_lt_one⟩
  have hpaired_wt : ∀ k : Idx, m ≤ k.1 → (μ {z k}).toReal = ω k := by
    intro k hk
    have hzk_lt_zm : z k < zm := hz_anti (Subtype.mk_lt_mk.mpr (by omega : m - 1 < k.1))
    let b : ℝ := z k - 1
    have hb_neg : b < 0 := by linarith only [hzk_lt_zm, hzm_neg]
    have hb_ne : b ≠ z k := by dsimp only [b]; linarith only []
    have hG'_zk : deriv G (z k : ℂ) = 0 := by
      have h1 := (hG_diff (z k : ℂ)).hasDerivAt.fun_mul (hprod_diff Finset.univ (z k : ℂ)).hasDerivAt
      have h2 : HasDerivAt (fun v => (((-1 : ℝ) ^ m : ℝ) : ℂ) * N v ^ 2) 0 (z k : ℂ) := by
        simpa [(hz_zeros k).1] using ((hN_diff (z k : ℂ)).hasDerivAt.pow 2).const_mul (((-1 : ℝ) ^ m : ℝ) : ℂ)
      rw [show (fun v => G v * ∏ i : Fin m, (v - (pts i : ℂ))) =
          fun v => (((-1 : ℝ) ^ m : ℝ) : ℂ) * N v ^ 2 from funext hG_prod] at h1
      have heq0 := h1.unique h2
      rw [hG_zero_at k, zero_mul, add_zero] at heq0
      have hpr_ne : ∏ i : Fin m, ((z k : ℂ) - (pts i : ℂ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _ hsub
        exact (hz_anti (Subtype.mk_lt_mk.mpr (lt_of_lt_of_le i.2 hk))).ne
          (Complex.ofReal_injective (sub_eq_zero.mp hsub))
      exact (mul_eq_zero.mp heq0).resolve_right hpr_ne
    have hH_off_all : ∀ (q : ℝ) (u : ℂ), u ≠ (zm : ℂ) → u ≠ (z k : ℂ) →
        wrPairedTest G zm (z k) b q u =
          ((u - (b : ℂ)) / (u - (z k : ℂ))) ^ 2 * ((u - (q : ℂ)) / (u - (zm : ℂ))) * G u := by
      intro q u huzm huzk
      let H1 : ℂ → ℂ := fun v => G v + ((zm - q : ℝ) : ℂ) * dslope G (zm : ℂ) v
      let H2 : ℂ → ℂ := fun v => H1 v + ((z k - b : ℝ) : ℂ) * dslope H1 (z k : ℂ) v
      have hH1_eq : ∀ v : ℂ, v ≠ (zm : ℂ) → H1 v = ((v - (q : ℂ)) / (v - (zm : ℂ))) * G v := fun v hv => by
        dsimp only [H1]; rw [dslope_of_ne _ hv, slope_def_field, show G (zm : ℂ) = 0 from hG_zero_at idx_m, sub_zero]
        have hne : v - (zm : ℂ) ≠ 0 := sub_ne_zero.mpr hv
        push_cast; field_simp [hne]; ring
      have hH1_zk : H1 (z k : ℂ) = 0 := by
        rw [hH1_eq (z k : ℂ) (Complex.ofReal_injective.ne hzk_lt_zm.ne), hG_zero_at k, mul_zero]
      have hH2_eq : ∀ v : ℂ, v ≠ (z k : ℂ) → H2 v = ((v - (b : ℂ)) / (v - (z k : ℂ))) * H1 v := fun v hv => by
        dsimp only [H2]; rw [dslope_of_ne _ hv, slope_def_field, hH1_zk, sub_zero]
        have hne : v - (z k : ℂ) ≠ 0 := sub_ne_zero.mpr hv
        push_cast; field_simp [hne]; ring
      have hH1'_zk : deriv H1 (z k : ℂ) = 0 := by
        have hne_c : (z k : ℂ) ≠ (zm : ℂ) := Complex.ofReal_injective.ne hzk_lt_zm.ne
        have hev : H1 =ᶠ[𝓝 (z k : ℂ)] fun v => ((v - (q : ℂ)) / (v - (zm : ℂ))) * G v := by
          filter_upwards [isOpen_ne.mem_nhds hne_c] with v hv; exact hH1_eq v hv
        have hrat : DifferentiableAt ℂ (fun v : ℂ => (v - (q : ℂ)) / (v - (zm : ℂ))) (z k : ℂ) :=
          (differentiableAt_id.sub (differentiableAt_const _)).div
            (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hne_c)
        rw [Filter.EventuallyEq.deriv_eq hev, (hrat.hasDerivAt.fun_mul (hG_diff (z k : ℂ)).hasDerivAt).deriv,
          hG_zero_at k, hG'_zk]; simp
      have hH2_zk : H2 (z k : ℂ) = 0 := by dsimp only [H2]; rw [hH1_zk, dslope_same, hH1'_zk]; simp
      change H2 u + ((z k - b : ℝ) : ℂ) * dslope H2 (z k : ℂ) u = _
      rw [dslope_of_ne _ huzk, slope_def_field, hH2_zk, sub_zero, hH2_eq u huzk, hH1_eq u huzm]
      have hne_k : u - (z k : ℂ) ≠ 0 := sub_ne_zero.mpr huzk
      push_cast; field_simp [hne_k]; ring
    have hH_diff_all : ∀ q : ℝ, Differentiable ℂ (wrPairedTest G zm (z k) b q) := fun q => by
      have hd1 : Differentiable ℂ (fun v : ℂ => G v + ((zm - q : ℝ) : ℂ) * dslope G (zm : ℂ) v) :=
        hG_diff.add ((differentiable_const _).mul (differentiable_dslope_univ hG_diff _))
      have hd2 : Differentiable ℂ (fun v : ℂ => (G v + ((zm - q : ℝ) : ℂ) * dslope G (zm : ℂ) v) +
          ((z k - b : ℝ) : ℂ) * dslope (fun v : ℂ => G v + ((zm - q : ℝ) : ℂ) * dslope G (zm : ℂ) v) (z k : ℂ) v) :=
        hd1.add ((differentiable_const _).mul (differentiable_dslope_univ hd1 _))
      exact hd2.add ((differentiable_const _).mul (differentiable_dslope_univ hd2 _))
    have hstep : ∀ q : ℝ, q < 0 → q ≠ zm → q ≠ z k → (∀ i : Fin m, i.1 < m - 1 → q < pts i) →
        (μ {z k}).toReal * (wrPairedTest G zm (z k) b q (z k : ℂ)).re ≤
          ω k * (wrPairedTest G zm (z k) b q (z k : ℂ)).re := by
      intro q hq_neg hq_zm hq_zk hq_top
      obtain ⟨hquad, hineq⟩ := h_paired k hk b q hb_neg hb_ne hq_neg hq_zm hq_zk hq_top
      let H := wrPairedTest G zm (z k) b q
      have hH_cont : Continuous fun u : ℝ => (H (u : ℂ)).re :=
        Complex.continuous_re.comp ((hH_diff_all q).continuous.comp Complex.continuous_ofReal)
      have hH_other : ∀ j : Idx, j ≠ k → j ≠ idx_m → (H (z j : ℂ)).re = 0 := by
        intro j hjk hjm
        dsimp only [H]
        rw [hH_off_all q (z j : ℂ) (Complex.ofReal_injective.ne (hz_anti.injective.ne hjm))
          (Complex.ofReal_injective.ne (hz_anti.injective.ne hjk)), hG_zero_at j, mul_zero, Complex.zero_re]
      have hkm_ne : k ≠ idx_m := fun h => by have := congrArg Subtype.val h; dsimp [idx_m] at this; omega
      have hLHS : ∫ u : ℝ, (H (u : ℂ)).re ∂μ =
          (H (z k : ℂ)).re * (μ {z k}).toReal + (H (zm : ℂ)).re * (μ {zm}).toReal := by
        rw [integral_eq_sum_atoms_finset hz_anti.injective hconc hH_cont ({k, idx_m} : Finset Idx)
          (fun j hj => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; exact hH_other j hj.1 hj.2),
          Finset.sum_pair hkm_ne]
      have hRHS : ∫ u : ℝ, (H (u : ℂ)).re =
          ω k * (H (z k : ℂ)).re + ω idx_m * (H (zm : ℂ)).re := by
        have hsing : HasSum (fun j : Idx => ω j * (H (z j : ℂ)).re)
            (∑ j ∈ ({k, idx_m} : Finset Idx), ω j * (H (z j : ℂ)).re) :=
          hasSum_sum_of_ne_finset_zero fun j hj => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            rw [hH_other j hj.1 hj.2, mul_zero]
        rw [Finset.sum_pair hkm_ne] at hsing
        exact hquad.unique hsing
      change ∫ u : ℝ, (H (u : ℂ)).re ∂μ ≤ ∫ u : ℝ, (H (u : ℂ)).re at hineq
      rw [hLHS, hRHS, hzm_wt] at hineq
      linarith only [hineq]
    have hval : ∀ q : ℝ, ∃ Ck : ℝ, 0 < Ck ∧
        (wrPairedTest G zm (z k) b q (z k : ℂ)).re = (z k - b) ^ 2 * ((z k - q) / (z k - zm)) * Ck := by
      intro q
      let Ck : ℝ := (deriv N (z k : ℂ)).re ^ 2 / ∏ i : Fin m, (pts i - z k)
      have hprod_pos : 0 < ∏ i : Fin m, (pts i - z k) :=
        Finset.prod_pos fun i _ => sub_pos.mpr (hz_anti (Subtype.mk_lt_mk.mpr (lt_of_lt_of_le i.2 hk)))
      have hN'_im : (deriv N (z k : ℂ)).im = 0 := by
        have hder : HasDerivAt (fun t : ℝ => (N (t : ℂ)).im) (deriv N (z k : ℂ)).im (z k) :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt (z k) (hN_diff (z k : ℂ)).hasDerivAt.comp_ofReal
        rw [show (fun t : ℝ => (N (t : ℂ)).im) = fun _ => 0 from funext hN_real] at hder
        exact hder.unique (hasDerivAt_const _ 0)
      have hN'_re_ne : (deriv N (z k : ℂ)).re ≠ 0 := fun h0 => (hz_zeros k).2 (Complex.ext h0 hN'_im)
      refine ⟨Ck, div_pos (sq_pos_of_ne_zero hN'_re_ne) hprod_pos, ?_⟩
      let H := wrPairedTest G zm (z k) b q
      have hlim_L : Tendsto (fun u : ℝ => H (u : ℂ) * ∏ i : Fin m, ((u : ℂ) - (pts i : ℂ)))
          (𝓝[≠] (z k)) (𝓝 (H (z k : ℂ) * ∏ i : Fin m, ((z k : ℂ) - (pts i : ℂ)))) :=
        ((((hH_diff_all q) (z k : ℂ)).continuousAt.mul (hprod_diff Finset.univ (z k : ℂ)).continuousAt).comp
          Complex.continuous_ofReal.continuousAt).continuousWithinAt
      let L_fun : ℂ → ℂ := fun u =>
        (u - (b : ℂ)) ^ 2 * ((u - (q : ℂ)) / (u - (zm : ℂ))) *
          ((((-1 : ℝ) ^ m : ℝ) : ℂ) * dslope N (z k : ℂ) u ^ 2)
      have hL_cont : ContinuousAt L_fun (z k : ℂ) := by
        have hqN : ContinuousAt (dslope N (z k : ℂ)) (z k : ℂ) :=
          continuousAt_dslope_same.mpr (hN_diff (z k : ℂ))
        have hrat : ContinuousAt (fun u : ℂ => (u - (q : ℂ)) / (u - (zm : ℂ))) (z k : ℂ) :=
          (continuous_id.sub continuous_const).continuousAt.div
            (continuous_id.sub continuous_const).continuousAt
            (sub_ne_zero.mpr (Complex.ofReal_injective.ne hzk_lt_zm.ne))
        exact (((continuous_id.sub continuous_const).pow 2).continuousAt.mul hrat).mul
          (continuousAt_const.mul (hqN.pow 2))
      have hlim_R : Tendsto (fun u : ℝ => L_fun (u : ℂ)) (𝓝[≠] (z k)) (𝓝 (L_fun (z k : ℂ))) :=
        (hL_cont.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
      have hev_eq : (fun u : ℝ => H (u : ℂ) * ∏ i : Fin m, ((u : ℂ) - (pts i : ℂ))) =ᶠ[𝓝[≠] (z k)]
          fun u : ℝ => L_fun (u : ℂ) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzk_lt_zm.ne), self_mem_nhdsWithin] with u huzm huzk
        have hne_zm : (u : ℂ) ≠ (zm : ℂ) := Complex.ofReal_injective.ne huzm
        have hne_zk : (u : ℂ) ≠ (z k : ℂ) := Complex.ofReal_injective.ne huzk
        have hHu := hH_off_all q (u : ℂ) hne_zm hne_zk
        have hds : dslope N (z k : ℂ) (u : ℂ) = N (u : ℂ) / ((u : ℂ) - (z k : ℂ)) := by
          rw [dslope_of_ne _ hne_zk, slope_def_field, (hz_zeros k).1, sub_zero]
        dsimp only [L_fun, H]
        rw [hHu, mul_assoc, hG_prod (u : ℂ), hds]
        have hne_k : (u : ℂ) - (z k : ℂ) ≠ 0 := sub_ne_zero.mpr hne_zk
        field_simp [hne_k]
      have hRL := tendsto_nhds_unique hlim_L (hlim_R.congr' (hev_eq.mono fun _ h => h.symm))
      have hpr_zk : ∏ i : Fin m, ((z k : ℂ) - (pts i : ℂ)) =
          (((-1 : ℝ) ^ m * ∏ i : Fin m, (pts i - z k) : ℝ) : ℂ) := by
        have h1 : ∀ i : Fin m, (z k : ℂ) - (pts i : ℂ) = -((pts i : ℂ) - (z k : ℂ)) := fun _ => by ring
        simp_rw [h1]
        rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
        push_cast; rfl
      dsimp only [L_fun] at hRL
      rw [dslope_same, hpr_zk, show deriv N (z k : ℂ) = ((deriv N (z k : ℂ)).re : ℂ) from Complex.ext rfl hN'_im] at hRL
      have hRL_re := congrArg Complex.re hRL
      simp only [Complex.re_mul_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_div,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hRL_re
      have hsign_ne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      have hden_ne : (-1 : ℝ) ^ m * ∏ i : Fin m, (pts i - z k) ≠ 0 := mul_ne_zero hsign_ne hprod_pos.ne'
      have heq1 := eq_div_of_mul_eq hden_ne hRL_re
      rw [heq1]; dsimp only [Ck]; field_simp [hsign_ne, hprod_pos.ne']
    let ε : ℝ := (zm - z k) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith only [hzk_lt_zm]
    have htop_lt : ∀ (q : ℝ), q < zm → ∀ i : Fin m, i.1 < m - 1 → q < pts i := fun q hq i hi =>
      lt_trans hq (hz_anti (Subtype.mk_lt_mk.mpr hi))
    have hq1_lt : z k - ε < zm := by dsimp only [ε]; linarith only [hzk_lt_zm]
    have hq2_lt : z k + ε < zm := by dsimp only [ε]; linarith only [hzk_lt_zm]
    have hs1 := hstep (z k - ε) (lt_trans hq1_lt hzm_neg) hq1_lt.ne (by linarith only [hε]) (htop_lt _ hq1_lt)
    have hs2 := hstep (z k + ε) (lt_trans hq2_lt hzm_neg) hq2_lt.ne (by linarith only [hε]) (htop_lt _ hq2_lt)
    obtain ⟨Ck1, hCk1_pos, hv1⟩ := hval (z k - ε)
    obtain ⟨Ck2, hCk2_pos, hv2⟩ := hval (z k + ε)
    rw [hv1] at hs1; rw [hv2] at hs2
    have hsq_pos : 0 < (z k - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hb_ne.symm)
    have hden_neg : z k - zm < 0 := sub_neg.mpr hzk_lt_zm
    have hneg1 : (z k - b) ^ 2 * ((z k - (z k - ε)) / (z k - zm)) * Ck1 < 0 := by
      have hdiv : (z k - (z k - ε)) / (z k - zm) < 0 := div_neg_of_pos_of_neg (by linarith only [hε]) hden_neg
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hsq_pos hdiv) hCk1_pos
    have hpos2 : 0 < (z k - b) ^ 2 * ((z k - (z k + ε)) / (z k - zm)) * Ck2 := by
      have hdiv : 0 < (z k - (z k + ε)) / (z k - zm) := div_pos_of_neg_of_neg (by linarith only [hε]) hden_neg
      exact mul_pos (mul_pos hsq_pos hdiv) hCk2_pos
    exact hweight_of_le_ge _ _ _ _ hneg1 hpos2 hs1 hs2
  -- Assemble `μ = ∑_j ω_j δ_{z_j}`
  rw [measure_eq_sum_atoms hz_anti.injective hconc]
  congr 1; ext j
  have hwt_j : (μ {z j}).toReal = ω j := by
    by_cases hj : j.1 < m
    · simpa [pts, wrTopPts] using hsimple_wt ⟨j.1, hj⟩
    · exact hpaired_wt j (not_lt.mp hj)
  have hfin : μ {z j} ≠ ⊤ := (measure_singleton_lt_top (μ := μ)).ne
  rw [← ENNReal.ofReal_toReal hfin, hwt_j]

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_WR_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_WR_general

end FormalResearch.ModularBootstrap.FoldTip
