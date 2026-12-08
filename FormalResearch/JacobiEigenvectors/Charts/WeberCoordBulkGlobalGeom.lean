module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkReg
public import FormalResearch.JacobiEigenvectors.TheoremA.Geometry
public import FormalResearch.JacobiEigenvectors.TheoremA.GeometryCollision

/-!
# Paper J, WP3b (part 2a): basic symbol helpers, geometry and turning-point data for the bulk coordinate

Split from `WeberCoordBulkGlobal.lean`. Contains the basic symbol helpers and joint continuity of
iterated derivatives (section 1), the geometry consequences on `P = K ×ˢ Icc Jlo Jhi` (section 2),
and the turning-point data `ρ`, `1 - ρ q'(u_-) ≥ c_turn > 0` with the forbidden-collar sign
(section 3). The action integrals and `bulkWeberY` stay in `WeberCoordBulkGlobal.lean`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA

section BulkGlobal

variable {Par : Type*} [TopologicalSpace Par]

/-! ### 1. Basic symbol helpers and joint continuity of iterated derivatives -/

/-- The normalized diagonal symbol `q(u; μ, X) = (X - B_0(μ, u)) / √((L - u) G_0(μ, u))` on `[0, c_top]`. -/
def bulkQRaw (F : SymbolFamily Par) (μ : Par) (X u : ℝ) : ℝ :=
  (X - F.B 0 μ u) / Real.sqrt ((F.L - u) * F.G 0 μ u)

/-- The `C^4` Hestenes extension of `bulkQRaw` past `u = 0` to `[-(c_top/16), c_top]`. -/
def bulkQExt (F : SymbolFamily Par) (μ : Par) (X : ℝ) : ℝ → ℝ :=
  hestenes4 (bulkQRaw F μ X)

omit [TopologicalSpace Par] in
/-- `4 u - q(u)^2 = T(u) / ((L - u) G_0(u))` whenever `(L - u) G_0(u) > 0`. -/
lemma four_mul_sub_bulkQRaw_sq {F : SymbolFamily Par} {μ : Par} {X u : ℝ}
    (hpos : 0 < (F.L - u) * F.G 0 μ u) :
    4 * u - bulkQRaw F μ X u ^ 2 = Tfun F.L (F.G 0 μ) (F.B 0 μ) X u / ((F.L - u) * F.G 0 μ u) := by
  unfold bulkQRaw Tfun E0
  have hne : (F.L - u) * F.G 0 μ u ≠ 0 := hpos.ne'
  rw [div_pow, Real.sq_sqrt hpos.le, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
  ring

omit [TopologicalSpace Par] in
/-- For `u > 0` and `(L - u) G_0(u) > 0`, `q(u) / (2 √u) = (X - B_0(u)) / (2 √E_0(u))`. -/
lemma bulkQRaw_div_two_sqrt {F : SymbolFamily Par} {μ : Par} {X u : ℝ}
    (hu : 0 < u) (hpos : 0 < (F.L - u) * F.G 0 μ u) :
    bulkQRaw F μ X u / (2 * Real.sqrt u) =
      (X - F.B 0 μ u) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) u)) := by
  unfold bulkQRaw E0
  have hE : u * (F.L - u) * F.G 0 μ u = u * ((F.L - u) * F.G 0 μ u) := by ring
  rw [hE, Real.sqrt_mul hu.le]
  have h1 : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have h2 : Real.sqrt ((F.L - u) * F.G 0 μ u) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp

/-- Sign of `X - B_0(μ, 0)` as a real number in `{-1, 0, 1}`. -/
def bulkEps (F : SymbolFamily Par) (μ : Par) (X : ℝ) : ℝ :=
  (SignType.sign (X - F.B 0 μ 0) : ℝ)

omit [TopologicalSpace Par] in
lemma bulkEps_eq_pos_or_neg {F : SymbolFamily Par} {μ : Par} {X : ℝ} (hne : X ≠ F.B 0 μ 0) :
    bulkEps F μ X = 1 ∨ bulkEps F μ X = -1 := by
  unfold bulkEps
  rcases lt_or_gt_of_ne hne with h | h
  · right; rw [sign_neg (sub_neg.mpr h)]; simp
  · left; rw [sign_pos (sub_pos.mpr h)]; simp

omit [TopologicalSpace Par] in
lemma bulkEps_mul_self_pos {F : SymbolFamily Par} {μ : Par} {X : ℝ} (hne : X ≠ F.B 0 μ 0) :
    0 < bulkEps F μ X * (X - F.B 0 μ 0) := by
  unfold bulkEps
  rcases lt_or_gt_of_ne hne with h | h
  · rw [sign_neg (sub_neg.mpr h)]; simp; linarith
  · rw [sign_pos (sub_pos.mpr h)]; simp; linarith

private lemma continuousOn_finset_sum_aux {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) {S : Set α} {f : ι → α → ℝ} (hf : ∀ k ∈ s, ContinuousOn (f k) S) :
    ContinuousOn (fun x => ∑ k ∈ s, f k x) S := by
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- Joint continuity of `iteratedDerivWithin i` of a product `f p u * g p u` on `P ×ˢ Icc a b`. -/
lemma joint_cont_iteratedDerivWithin_mul {α : Type*} [TopologicalSpace α]
    {P : Set α} {a b : ℝ} (hab : a < b) {f g : α → ℝ → ℝ} {n : ℕ}
    (hf_cd : ∀ p ∈ P, ContDiffOn ℝ n (f p) (Icc a b))
    (hg_cd : ∀ p ∈ P, ContDiffOn ℝ n (g p) (Icc a b))
    (hf_c : ∀ i ≤ n, ContinuousOn (fun q : α × ℝ => iteratedDerivWithin i (f q.1) (Icc a b) q.2) (P ×ˢ Icc a b))
    (hg_c : ∀ i ≤ n, ContinuousOn (fun q : α × ℝ => iteratedDerivWithin i (g q.1) (Icc a b) q.2) (P ×ˢ Icc a b)) :
    ∀ i ≤ n, ContinuousOn (fun q : α × ℝ => iteratedDerivWithin i (fun u => f q.1 u * g q.1 u) (Icc a b) q.2)
      (P ×ˢ Icc a b) := by
  intro i hi
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hsum : ContinuousOn (fun q : α × ℝ => ∑ k ∈ Finset.range (i + 1),
      ((i.choose k : ℝ) * iteratedDerivWithin k (f q.1) (Icc a b) q.2 *
        iteratedDerivWithin (i - k) (g q.1) (Icc a b) q.2)) (P ×ˢ Icc a b) := by
    refine continuousOn_finset_sum_aux (Finset.range (i + 1)) fun k hk => ?_
    have hk_le : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (continuousOn_const.mul (hf_c k (hk_le.trans hi))).mul (hg_c (i - k) ((Nat.sub_le i k).trans hi))
  refine hsum.congr fun q hq => ?_
  have hle : (i : WithTop ℕ∞) ≤ n := by exact_mod_cast hi
  have hleib := iteratedDerivWithin_mul hq.2 hud
    ((hf_cd q.1 hq.1).contDiffWithinAt hq.2 |>.of_le hle)
    ((hg_cd q.1 hq.1).contDiffWithinAt hq.2 |>.of_le hle)
  change iteratedDerivWithin i (f q.1 * g q.1) (Icc a b) q.2 = _
  rw [hleib]

/-- Joint continuity of `iteratedDerivWithin i` of `(f p u) ^ α` on `P ×ˢ Icc a b` for any `α : ℝ`
whenever `f p u > 0`. -/
lemma joint_cont_iteratedDerivWithin_rpow {β : Type*} [TopologicalSpace β]
    {P : Set β} {a b : ℝ} (hab : a < b) {f : β → ℝ → ℝ} (n : ℕ) :
    ∀ (α : ℝ),
      (∀ p ∈ P, ContDiffOn ℝ n (f p) (Icc a b)) →
      (∀ p ∈ P, ∀ u ∈ Icc a b, 0 < f p u) →
      (∀ i ≤ n, ContinuousOn (fun q : β × ℝ => iteratedDerivWithin i (f q.1) (Icc a b) q.2) (P ×ˢ Icc a b)) →
      ∀ i ≤ n, ContinuousOn (fun q : β × ℝ => iteratedDerivWithin i (fun u => (f q.1 u) ^ α) (Icc a b) q.2)
        (P ×ˢ Icc a b) := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  induction n with
  | zero =>
    intro α _ hf_pos hf_c i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    have h0 := hf_c 0 le_rfl
    simp only [iteratedDerivWithin_zero] at h0 ⊢
    exact h0.rpow_const fun q hq => Or.inl (hf_pos q.1 hq.1 q.2 hq.2).ne'
  | succ m ih =>
    intro α hf_cd hf_pos hf_c i hi
    rcases i with _ | j
    · simp only [iteratedDerivWithin_zero]
      have h0 := hf_c 0 (Nat.zero_le _)
      simp only [iteratedDerivWithin_zero] at h0
      exact h0.rpow_const fun q hq => Or.inl (hf_pos q.1 hq.1 q.2 hq.2).ne'
    · have hj : j ≤ m := Nat.le_of_succ_le_succ hi
      have hf_cd_m : ∀ p ∈ P, ContDiffOn ℝ m (f p) (Icc a b) :=
        fun p hp => (hf_cd p hp).of_le (by exact_mod_cast Nat.le_succ m)
      have hf'_cd : ∀ p ∈ P, ContDiffOn ℝ m (derivWithin (f p) (Icc a b)) (Icc a b) := by
        intro p hp
        have h1 : ContDiffOn ℝ ((m : ℕ∞) + 1) (f p) (Icc a b) := by exact_mod_cast hf_cd p hp
        exact ((contDiffOn_succ_iff_derivWithin hud).mp h1).2.2
      have hf'_c : ∀ k ≤ m, ContinuousOn (fun q : β × ℝ =>
          iteratedDerivWithin k (derivWithin (f q.1) (Icc a b)) (Icc a b) q.2) (P ×ˢ Icc a b) := by
        intro k hk
        refine (hf_c (k + 1) (Nat.succ_le_succ hk)).congr fun q _ => ?_
        dsimp only; rw [iteratedDerivWithin_succ']
      have hrp_cd : ∀ p ∈ P, ContDiffOn ℝ m (fun u => α * (f p u) ^ (α - 1)) (Icc a b) :=
        fun p hp => contDiffOn_const.mul ((hf_cd_m p hp).rpow_const_of_ne fun u hu => (hf_pos p hp u hu).ne')
      have hrp_c : ∀ k ≤ m, ContinuousOn (fun q : β × ℝ =>
          iteratedDerivWithin k (fun u => α * (f q.1 u) ^ (α - 1)) (Icc a b) q.2) (P ×ˢ Icc a b) := by
        intro k hk
        have hbase := ih (α - 1) hf_cd_m hf_pos (fun l hl => hf_c l (hl.trans (Nat.le_succ m))) k hk
        refine ((continuousOn_const (c := α)).mul hbase).congr fun q hq => ?_
        have hcd_k : ContDiffWithinAt ℝ k (fun u => (f q.1 u) ^ (α - 1)) (Icc a b) q.2 :=
          ((hf_cd_m q.1 hq.1).rpow_const_of_ne fun u hu => (hf_pos q.1 hq.1 u hu).ne').contDiffWithinAt hq.2 |>.of_le
            (by exact_mod_cast hk)
        exact iteratedDerivWithin_const_mul hq.2 hud α hcd_k
      have hmul_c := joint_cont_iteratedDerivWithin_mul hab hrp_cd hf'_cd hrp_c hf'_c j hj
      refine hmul_c.congr fun q hq => ?_
      rw [iteratedDerivWithin_succ']
      refine iteratedDerivWithin_congr (fun u hu => ?_) hq.2
      have hfd : HasDerivWithinAt (f q.1) (derivWithin (f q.1) (Icc a b) u) (Icc a b) u :=
        ((hf_cd q.1 hq.1).differentiableOn (by exact_mod_cast Nat.succ_ne_zero m) u hu).hasDerivWithinAt
      have hrp := hfd.rpow_const (Or.inl (hf_pos q.1 hq.1 u hu).ne') (p := α)
      rw [hrp.derivWithin (hud u hu)]
      ring

/-! ### 2. Geometry consequences on `P = K ×ˢ Icc Jlo Jhi` -/

/-- Basic facts about `F.uMinus μ X` on the bulk block. -/
lemma bulk_uMinus_props {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 2)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) :
    0 ≤ F.uMinus μ X ∧ F.uMinus μ X ≤ c' - σ ∧
    Tfun F.L (F.G 0 μ) (F.B 0 μ) X (F.uMinus μ X) = 0 ∧
    (∀ u ∈ Ico 0 (F.uMinus μ X), Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0) ∧
    (∀ u ∈ Ioc (F.uMinus μ X) (c + σ), 0 < Tfun F.L (F.G 0 μ) (F.B 0 μ) X u) ∧
    (F.uMinus μ X = 0 ↔ X = F.B 0 μ 0) ∧
    (0 < F.uMinus μ X → deriv (Tfun F.L (F.G 0 μ) (F.B 0 μ) X) (F.uMinus μ X) > 0) := by
  have ⟨g, hhypK⟩ := hhyp
  have hgb := HypMorse.geomBulk F.L (F.G 0 μ) (F.B 0 μ) g F.L_pos (hhypK μ hμ)
    (hreg.1.1 μ hμ) (hreg.2.1 μ hμ) X (hband μ hμ X hX).1 (hband μ hμ X hX).2
  rw [← uMinus_eq_uMinusS, ← uPlus_eq_uPlusS] at hgb
  have hov := hoverlap μ hμ X hX
  have h0_le : 0 ≤ F.uMinus μ X := by
    have hTpos : 0 < Tfun F.L (F.G 0 μ) (F.B 0 μ) X c' :=
      (hgb.2.1 c' ⟨hgeom.1.le, by linarith⟩).mpr ⟨by linarith, by linarith⟩
    exact le_csInf ⟨c', ⟨hgeom.1.le, by linarith⟩, hTpos.le⟩ fun u hu => hu.1.1
  have hum_le : F.uMinus μ X ≤ c' - σ := by linarith
  have hum_in : F.uMinus μ X ∈ Icc 0 F.L := ⟨h0_le, by linarith⟩
  have hT0 : Tfun F.L (F.G 0 μ) (F.B 0 μ) X (F.uMinus μ X) = 0 :=
    (hgb.2.2.2.1 (F.uMinus μ X) hum_in).mpr (Or.inl rfl)
  have hTneg : ∀ u ∈ Ico 0 (F.uMinus μ X), Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0 := by
    intro u hu
    exact hgb.2.2.1 u ⟨hu.1, by linarith [hu.2, hum_le, hgeom.2.1, hgeom.2.2.2]⟩ (fun h => by linarith [h.1, hu.2])
  have hTpos : ∀ u ∈ Ioc (F.uMinus μ X) (c + σ), 0 < Tfun F.L (F.G 0 μ) (F.B 0 μ) X u := by
    intro u hu
    exact (hgb.2.1 u ⟨by linarith [h0_le, hu.1], by linarith [hu.2, hgeom.2.2.2]⟩).mpr ⟨hu.1, by linarith [hu.2, hov.2]⟩
  have hcoll : F.uMinus μ X = 0 ↔ X = F.B 0 μ 0 := hgb.2.2.2.2.2.2.1
  have hT' : 0 < F.uMinus μ X → deriv (Tfun F.L (F.G 0 μ) (F.B 0 μ) X) (F.uMinus μ X) > 0 := by
    intro hpos
    have hne : deriv (Tfun F.L (F.G 0 μ) (F.B 0 μ) X) (F.uMinus μ X) ≠ 0 := hgb.2.2.2.2.1 hpos
    have hnonneg : 0 ≤ deriv (Tfun F.L (F.G 0 μ) (F.B 0 μ) X) (F.uMinus μ X) := by
      have hdiff : DifferentiableAt ℝ (Tfun F.L (F.G 0 μ) (F.B 0 μ) X) (F.uMinus μ X) := by
        have hI : F.uMinus μ X ∈ Ioo 0 F.L := ⟨hpos, by linarith⟩
        have hG := ((hreg.1.1 μ hμ).differentiableOn (by decide) _ (Ioo_subset_Icc_self hI)).differentiableAt
          (Icc_mem_nhds hI.1 hI.2)
        have hB := ((hreg.2.1 μ hμ).differentiableOn (by decide) _ (Ioo_subset_Icc_self hI)).differentiableAt
          (Icc_mem_nhds hI.1 hI.2)
        unfold Tfun E0; fun_prop
      have hd := hdiff.hasDerivAt
      have hlim : Filter.Tendsto (fun u => (Tfun F.L (F.G 0 μ) (F.B 0 μ) X u -
          Tfun F.L (F.G 0 μ) (F.B 0 μ) X (F.uMinus μ X)) / (u - F.uMinus μ X))
          (𝓝[>] (F.uMinus μ X)) (𝓝 (deriv (Tfun F.L (F.G 0 μ) (F.B 0 μ) X) (F.uMinus μ X))) := by
        have h := hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Ioi (F.uMinus μ X)))
        have hdiff_eq : Ioi (F.uMinus μ X) \ {F.uMinus μ X} = Ioi (F.uMinus μ X) :=
          Set.sdiff_singleton_eq_self (lt_irrefl _)
        rw [hdiff_eq] at h
        have hslope : slope (Tfun F.L (F.G 0 μ) (F.B 0 μ) X) (F.uMinus μ X) =
            fun u => (Tfun F.L (F.G 0 μ) (F.B 0 μ) X u -
              Tfun F.L (F.G 0 μ) (F.B 0 μ) X (F.uMinus μ X)) / (u - F.uMinus μ X) := by
          ext u; rw [slope_def_field]
        rwa [hslope] at h
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith : F.uMinus μ X < c + σ)] with u hu
      rw [hT0, sub_zero]
      exact div_nonneg (hTpos u ⟨hu.1, hu.2.le⟩).le (sub_pos.mpr hu.1).le
    exact lt_of_le_of_ne hnonneg hne.symm
  exact ⟨h0_le, hum_le, hT0, hTneg, hTpos, hcoll, hT'⟩

/-- Continuity of `(μ, X) ↦ F.uMinus μ X` on `K ×ˢ Icc Jlo Jhi`, proved by compactness and uniqueness
of the turning point in `[0, c']`. -/
lemma bulk_uMinus_continuousOn {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 2)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) :
    ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) (K ×ˢ Icc Jlo Jhi) := by
  set P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi
  intro p0 hp0
  show Tendsto (fun p : Par × ℝ => F.uMinus p.1 p.2) (𝓝[P] p0) (𝓝 (F.uMinus p0.1 p0.2))
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (s := Icc 0 c') ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have hpr := bulk_uMinus_props hhyp hreg hband hgeom hoverlap hp.1 hp.2
    exact ⟨hpr.1, by linarith [hpr.2.1]⟩
  intro y hy hclu
  have hcl_pair : MapClusterPt (p0, y) (𝓝[P] p0) (fun p => (p, F.uMinus p.1 p.2)) := by
    rw [mapClusterPt_iff_frequently] at hclu ⊢
    intro U hU
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
    obtain ⟨U1, hU1, U2, hU2, hsubU⟩ := hU
    exact ((hclu U2 hU2).and_eventually (nhdsWithin_le_nhds hU1)).mono fun p ⟨h2, h1⟩ => hsubU ⟨h1, h2⟩
  -- `T(p, u)` is continuous on `P ×ˢ Icc 0 c'`
  have hG_c : ContinuousOn (fun q : Par × ℝ => F.G 0 q.1 q.2) (K ×ˢ Icc 0 F.L) := by
    simpa [iteratedDerivWithin_zero] using hreg.1.2 0 (by norm_num)
  have hB_c : ContinuousOn (fun q : Par × ℝ => F.B 0 q.1 q.2) (K ×ˢ Icc 0 F.L) := by
    simpa [iteratedDerivWithin_zero] using hreg.2.2 0 (by norm_num)
  have hT_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => Tfun F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2 q.2)
      (P ×ˢ Icc 0 c') := by
    unfold Tfun E0
    have hmap : MapsTo (fun q : (Par × ℝ) × ℝ => (q.1.1, q.2)) (P ×ˢ Icc 0 c') (K ×ˢ Icc 0 F.L) :=
      fun q hq => ⟨hq.1.1, hq.2.1, by linarith [hq.2.2, hgeom.2.1, hgeom.2.2.2]⟩
    have hproj : ContinuousOn (fun q : (Par × ℝ) × ℝ => (q.1.1, q.2)) (P ×ˢ Icc 0 c') :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd |>.continuousOn
    have hGc : ContinuousOn (fun q : (Par × ℝ) × ℝ => F.G 0 q.1.1 q.2) (P ×ˢ Icc 0 c') := hG_c.comp hproj hmap
    have hBc : ContinuousOn (fun q : (Par × ℝ) × ℝ => F.B 0 q.1.1 q.2) (P ×ˢ Icc 0 c') := hB_c.comp hproj hmap
    have hu : ContinuousOn (fun q : (Par × ℝ) × ℝ => q.2) (P ×ˢ Icc 0 c') := continuousOn_snd
    have hX : ContinuousOn (fun q : (Par × ℝ) × ℝ => q.1.2) (P ×ˢ Icc 0 c') :=
      (continuous_snd.comp continuous_fst).continuousOn
    exact (continuousOn_const.mul ((hu.mul (continuousOn_const.sub hu)).mul hGc)).sub ((hX.sub hBc).pow 2)
  have hT_y : Tfun F.L (F.G 0 p0.1) (F.B 0 p0.1) p0.2 y = 0 := by
    have hcl_in : MapClusterPt (p0, y) (𝓝[P] p0) (fun p => (p, F.uMinus p.1 p.2)) := hcl_pair
    -- Restrict filter to `P ×ˢ Icc 0 c'`
    have hmaps_ev : ∀ᶠ p in 𝓝[P] p0, (p, F.uMinus p.1 p.2) ∈ P ×ˢ Icc 0 c' := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hpr := bulk_uMinus_props hhyp hreg hband hgeom hoverlap hp.1 hp.2
      exact ⟨hp, hpr.1, by linarith [hpr.2.1]⟩
    have hcont_at : ContinuousWithinAt (fun q : (Par × ℝ) × ℝ =>
        Tfun F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2 q.2) (P ×ˢ Icc 0 c') (p0, y) :=
      hT_c (p0, y) ⟨hp0, hy⟩
    by_contra hne
    have habs : 0 < |Tfun F.L (F.G 0 p0.1) (F.B 0 p0.1) p0.2 y| := abs_pos.mpr hne
    have hlt := Filter.Tendsto.eventually_const_lt habs (continuous_abs.continuousAt.tendsto.comp hcont_at)
    rw [eventually_nhdsWithin_iff] at hlt
    have hfreq := (mapClusterPt_iff_frequently.1 hcl_in) _ hlt
    have hboth := hfreq.and_eventually (hmaps_ev.and self_mem_nhdsWithin)
    obtain ⟨p, hp_lt, hp_in, hp_P⟩ := hboth.exists
    have h0 := (bulk_uMinus_props hhyp hreg hband hgeom hoverlap hp_P.1 hp_P.2).2.2.1
    have hpos_p : 0 < |Tfun F.L (F.G 0 p.1) (F.B 0 p.1) p.2 (F.uMinus p.1 p.2)| := hp_lt hp_in
    rw [h0, abs_zero] at hpos_p
    exact lt_irrefl 0 hpos_p
  have hpr0 := bulk_uMinus_props hhyp hreg hband hgeom hoverlap hp0.1 hp0.2
  rcases lt_trichotomy y (F.uMinus p0.1 p0.2) with hlt | rfl | hgt
  · exact absurd hT_y (hpr0.2.2.2.1 y ⟨hy.1, hlt⟩).ne
  · rfl
  · exact absurd hT_y (hpr0.2.2.2.2.1 y ⟨hgt, by linarith [hy.2, hgeom.2.1, hgeom.2.2.1]⟩).ne'

/-- Regularity (`C^4` and jointly continuous iterated derivatives up to order 4) of `bulkQRaw` and
`bulkQExt` on `P ×ˢ Icc 0 (c + σ)` and `P ×ˢ Icc (-((c + σ) / 16)) (c + σ)`. -/
lemma bulkQExt_reg {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L) :
    let c_top := c + σ
    let a := -(c_top / 16)
    let P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi
    (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ContDiffOn ℝ 4 (bulkQRaw F μ X) (Icc 0 c_top)) ∧
    (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ContDiffOn ℝ 4 (bulkQExt F μ X) (Icc a c_top)) ∧
    (∀ i ≤ 4, ContinuousOn (fun q : (Par × ℝ) × ℝ =>
        iteratedDerivWithin i (bulkQExt F q.1.1 q.1.2) (Icc a c_top) q.2) (P ×ˢ Icc a c_top)) := by
  intro c_top a P
  have ⟨g, hhypK⟩ := hhyp
  have hctop_pos : 0 < c_top := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have ha0 : a < 0 := by simp only [a]; linarith
  have hsub_L : Icc 0 c_top ⊆ Icc 0 F.L := fun u hu => ⟨hu.1, by linarith [hu.2, hgeom.2.2.2]⟩
  have hud_top : UniqueDiffOn ℝ (Icc 0 c_top) := uniqueDiffOn_Icc hctop_pos
  have hud_L : UniqueDiffOn ℝ (Icc 0 F.L) := uniqueDiffOn_Icc F.L_pos
  -- Iterated derivatives on `Icc 0 c_top` agree with those on `Icc 0 F.L`
  have hiter_eq_sub : ∀ {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Icc 0 F.L)) (i : ℕ) (_hi : i ≤ 4),
      ∀ u ∈ Icc 0 c_top, iteratedDerivWithin i f (Icc 0 c_top) u = iteratedDerivWithin i f (Icc 0 F.L) u := by
    intro f hf i
    induction i with
    | zero => intro _ u _; simp [iteratedDerivWithin_zero]
    | succ j ih =>
      intro hi u hu
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
      have hcongr : EqOn (iteratedDerivWithin j f (Icc 0 c_top)) (iteratedDerivWithin j f (Icc 0 F.L)) (Icc 0 c_top) :=
        fun v hv => ih (by omega) v hv
      rw [derivWithin_congr hcongr (hcongr hu)]
      have hdiff_L : DifferentiableWithinAt ℝ (iteratedDerivWithin j f (Icc 0 F.L)) (Icc 0 F.L) u :=
        hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast (by omega : j < 4)) hud_L u (hsub_L hu)
      exact (hdiff_L.hasDerivWithinAt.mono hsub_L).derivWithin (hud_top u hu)
  -- `G_0` and `B_0` on `P ×ˢ Icc 0 c_top`
  have hG_cd : ∀ p ∈ P, ContDiffOn ℝ 4 (F.G 0 p.1) (Icc 0 c_top) :=
    fun p hp => (hreg.1.1 p.1 hp.1).mono hsub_L
  have hB_cd : ∀ p ∈ P, ContDiffOn ℝ 4 (F.B 0 p.1) (Icc 0 c_top) :=
    fun p hp => (hreg.2.1 p.1 hp.1).mono hsub_L
  have hG_c : ∀ i ≤ 4, ContinuousOn (fun q : (Par × ℝ) × ℝ =>
      iteratedDerivWithin i (F.G 0 q.1.1) (Icc 0 c_top) q.2) (P ×ˢ Icc 0 c_top) := by
    intro i hi
    have hbase := (hreg.1.2 i hi).comp
      (((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn (s := P ×ˢ Icc 0 c_top))
      (fun q hq => ⟨hq.1.1, hsub_L hq.2⟩)
    exact hbase.congr fun q hq => hiter_eq_sub (hreg.1.1 q.1.1 hq.1.1) i hi q.2 hq.2
  have hB_c : ∀ i ≤ 4, ContinuousOn (fun q : (Par × ℝ) × ℝ =>
      iteratedDerivWithin i (F.B 0 q.1.1) (Icc 0 c_top) q.2) (P ×ˢ Icc 0 c_top) := by
    intro i hi
    have hbase := (hreg.2.2 i hi).comp
      (((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn (s := P ×ˢ Icc 0 c_top))
      (fun q hq => ⟨hq.1.1, hsub_L hq.2⟩)
    exact hbase.congr fun q hq => hiter_eq_sub (hreg.2.1 q.1.1 hq.1.1) i hi q.2 hq.2
  -- Numerator `N(p, u) = p.2 - B_0(p.1, u)`
  have hN_cd : ∀ p ∈ P, ContDiffOn ℝ 4 (fun u => p.2 - F.B 0 p.1 u) (Icc 0 c_top) :=
    fun p hp => contDiffOn_const.sub (hB_cd p hp)
  have hN_c : ∀ i ≤ 4, ContinuousOn (fun q : (Par × ℝ) × ℝ =>
      iteratedDerivWithin i (fun u => q.1.2 - F.B 0 q.1.1 u) (Icc 0 c_top) q.2) (P ×ˢ Icc 0 c_top) := by
    intro i hi
    rcases i with _ | j
    · simp only [iteratedDerivWithin_zero]
      exact (continuous_snd.comp continuous_fst).continuousOn.sub (by simpa [iteratedDerivWithin_zero] using hB_c 0 (Nat.zero_le 4))
    · refine (hB_c (j + 1) hi).neg.congr fun q hq => ?_
      change iteratedDerivWithin (j + 1) (fun u => q.1.2 - F.B 0 q.1.1 u) (Icc 0 c_top) q.2 =
        -(iteratedDerivWithin (j + 1) (F.B 0 q.1.1) (Icc 0 c_top) q.2)
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_succ']
      have hdeq : EqOn (derivWithin (fun u => q.1.2 - F.B 0 q.1.1 u) (Icc 0 c_top))
          (fun u => (-1 : ℝ) * derivWithin (F.B 0 q.1.1) (Icc 0 c_top) u) (Icc 0 c_top) := by
        intro u hu
        have hBd := ((hB_cd q.1 hq.1).differentiableOn (by decide) u hu).hasDerivWithinAt
        have h : HasDerivWithinAt (fun u => q.1.2 - F.B 0 q.1.1 u)
            (0 - derivWithin (F.B 0 q.1.1) (Icc 0 c_top) u) (Icc 0 c_top) u :=
          (hasDerivWithinAt_const u (Icc 0 c_top) q.1.2).sub hBd
        rw [h.derivWithin (hud_top u hu)]; ring
      rw [iteratedDerivWithin_congr hdeq hq.2]
      have hcd_j : ContDiffWithinAt ℝ j (derivWithin (F.B 0 q.1.1) (Icc 0 c_top)) (Icc 0 c_top) q.2 := by
        have h4 : ContDiffOn ℝ ((3 : ℕ∞) + 1) (F.B 0 q.1.1) (Icc 0 c_top) := hB_cd q.1 hq.1
        exact (((contDiffOn_succ_iff_derivWithin hud_top).mp h4).2.2.contDiffWithinAt hq.2).of_le
          (by exact_mod_cast (by omega : j ≤ 3))
      rw [iteratedDerivWithin_const_mul hq.2 hud_top (-1 : ℝ) hcd_j]; ring
  -- Denominator squared `H(p, u) = (F.L - u) * G_0(p.1, u) > 0`
  have hH_pos : ∀ p ∈ P, ∀ u ∈ Icc 0 c_top, 0 < (F.L - u) * F.G 0 p.1 u := by
    intro p hp u hu
    exact mul_pos (by linarith [hu.2, hgeom.2.2.2]) (lt_of_lt_of_le (hhypK p.1 hp.1).gstar_pos ((hhypK p.1 hp.1).G0_lb u (hsub_L hu)))
  have hLm_cd : ∀ p ∈ P, ContDiffOn ℝ 4 (fun u => F.L - u) (Icc 0 c_top) := fun _ _ => by fun_prop
  have hLm_c : ∀ i ≤ 4, ContinuousOn (fun q : (Par × ℝ) × ℝ =>
      iteratedDerivWithin i (fun u => F.L - u) (Icc 0 c_top) q.2) (P ×ˢ Icc 0 c_top) := by
    intro i _
    rcases i with _ | j
    · simp only [iteratedDerivWithin_zero]; exact continuousOn_const.sub continuousOn_snd
    · rcases j with _ | k
      · refine continuousOn_const (c := (-1 : ℝ)) |>.congr fun q hq => ?_
        rw [iteratedDerivWithin_one]
        exact ((hasDerivWithinAt_const q.2 (Icc 0 c_top) F.L).sub (hasDerivWithinAt_id q.2 (Icc 0 c_top))).derivWithin
          (hud_top q.2 hq.2) |>.trans (by ring)
      · refine continuousOn_const (c := (0 : ℝ)) |>.congr fun q hq => ?_
        rw [iteratedDerivWithin_succ', iteratedDerivWithin_succ']
        have h1 : EqOn (derivWithin (fun u => F.L - u) (Icc 0 c_top)) (fun _ => (-1 : ℝ)) (Icc 0 c_top) :=
          fun u hu => ((hasDerivWithinAt_const u (Icc 0 c_top) F.L).sub (hasDerivWithinAt_id u (Icc 0 c_top))).derivWithin
            (hud_top u hu) |>.trans (by ring)
        have h2 : EqOn (derivWithin (derivWithin (fun u => F.L - u) (Icc 0 c_top)) (Icc 0 c_top))
            (fun _ => (0 : ℝ)) (Icc 0 c_top) := fun u hu => by
          rw [derivWithin_congr h1 (h1 hu)]
          exact congrFun (derivWithin_const (Icc 0 c_top) (-1 : ℝ)) u
        rw [iteratedDerivWithin_congr h2 hq.2]
        have hzero_iter : ∀ n : ℕ, ∀ u ∈ Icc 0 c_top,
            iteratedDerivWithin n (fun _ : ℝ => (0 : ℝ)) (Icc 0 c_top) u = 0 := by
          intro n
          induction n with
          | zero => intro u _; simp
          | succ m ihm =>
            intro u hu
            rw [iteratedDerivWithin_succ, derivWithin_congr (fun v hv => ihm v hv) (ihm u hu)]
            exact congrFun (derivWithin_const (Icc 0 c_top) (0 : ℝ)) u
        exact hzero_iter k q.2 hq.2
  have hH_cd : ∀ p ∈ P, ContDiffOn ℝ 4 (fun u => (F.L - u) * F.G 0 p.1 u) (Icc 0 c_top) :=
    fun p hp => (hLm_cd p hp).mul (hG_cd p hp)
  have hH_c := joint_cont_iteratedDerivWithin_mul hctop_pos hLm_cd hG_cd hLm_c hG_c
  -- `S(p, u) = H(p, u) ^ (-1/2)`
  have hS_cd : ∀ p ∈ P, ContDiffOn ℝ 4 (fun u => ((F.L - u) * F.G 0 p.1 u) ^ (-(1 / 2 : ℝ))) (Icc 0 c_top) :=
    fun p hp => (hH_cd p hp).rpow_const_of_ne fun u hu => (hH_pos p hp u hu).ne'
  have hS_c := joint_cont_iteratedDerivWithin_rpow hctop_pos 4 (-(1 / 2 : ℝ)) hH_cd hH_pos hH_c
  -- `bulkQRaw F p.1 p.2 u = (p.2 - B_0 p.1 u) * ((F.L - u) * G_0 p.1 u) ^ (-1/2)`
  have hQ_eq : ∀ p ∈ P, EqOn (bulkQRaw F p.1 p.2)
      (fun u => (p.2 - F.B 0 p.1 u) * ((F.L - u) * F.G 0 p.1 u) ^ (-(1 / 2 : ℝ))) (Icc 0 c_top) := by
    intro p hp u hu
    unfold bulkQRaw
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (hH_pos p hp u hu).le]
  have hQ_cd : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ContDiffOn ℝ 4 (bulkQRaw F μ X) (Icc 0 c_top) := fun μ hμ X hX =>
    ((hN_cd (μ, X) ⟨hμ, hX⟩).mul (hS_cd (μ, X) ⟨hμ, hX⟩)).congr (hQ_eq (μ, X) ⟨hμ, hX⟩)
  have hQ_c_prod := joint_cont_iteratedDerivWithin_mul hctop_pos hN_cd hS_cd hN_c hS_c
  have hQ_c : ∀ i ≤ 4, ContinuousOn (fun q : (Par × ℝ) × ℝ =>
      iteratedDerivWithin i (bulkQRaw F q.1.1 q.1.2) (Icc 0 c_top) q.2) (P ×ˢ Icc 0 c_top) := fun i hi =>
    (hQ_c_prod i hi).congr fun q hq => iteratedDerivWithin_congr (hQ_eq q.1 hq.1) hq.2
  -- Apply `hestenes4_contDiffOn`
  have hExt_cd : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ContDiffOn ℝ 4 (bulkQExt F μ X) (Icc a c_top) :=
    fun μ hμ X hX => (hestenes4_contDiffOn hctop_pos (hQ_cd μ hμ X hX)).1
  have hExt_c : ∀ i ≤ 4, ContinuousOn (fun q : (Par × ℝ) × ℝ =>
      iteratedDerivWithin i (bulkQExt F q.1.1 q.1.2) (Icc a c_top) q.2) (P ×ˢ Icc a c_top) := by
    intro i hi
    -- Continuous on `P ×ˢ Icc 0 c_top` and on `P ×ˢ Icc a 0`, agreeing at `u = 0`!
    have hR : ContinuousOn (fun q : (Par × ℝ) × ℝ =>
        iteratedDerivWithin i (bulkQExt F q.1.1 q.1.2) (Icc a c_top) q.2) (P ×ˢ Icc 0 c_top) :=
      (hQ_c i hi).congr fun q hq => by
        dsimp only [bulkQExt]
        rw [(hestenes4_contDiffOn hctop_pos (hQ_cd q.1.1 hq.1.1 q.1.2 hq.1.2)).2 i hi q.2 ⟨by linarith [hq.2.1], hq.2.2⟩]
        simp [hq.2.1]
    have hL_f : ContinuousOn (fun q : (Par × ℝ) × ℝ =>
        (51 / 7 : ℝ) * (-1 : ℝ) ^ i * iteratedDerivWithin i (bulkQRaw F q.1.1 q.1.2) (Icc 0 c_top) (-q.2) -
        (255 / 28 : ℝ) * (-2 : ℝ) ^ i * iteratedDerivWithin i (bulkQRaw F q.1.1 q.1.2) (Icc 0 c_top) (-2 * q.2) +
        (51 / 16 : ℝ) * (-4 : ℝ) ^ i * iteratedDerivWithin i (bulkQRaw F q.1.1 q.1.2) (Icc 0 c_top) (-4 * q.2) -
        (85 / 224 : ℝ) * (-8 : ℝ) ^ i * iteratedDerivWithin i (bulkQRaw F q.1.1 q.1.2) (Icc 0 c_top) (-8 * q.2) +
        (3 / 224 : ℝ) * (-16 : ℝ) ^ i * iteratedDerivWithin i (bulkQRaw F q.1.1 q.1.2) (Icc 0 c_top) (-16 * q.2))
        (P ×ˢ Icc a 0) := by
      have hscale : ∀ (m : ℝ), 1 ≤ m → m ≤ 16 → ContinuousOn (fun q : (Par × ℝ) × ℝ =>
          iteratedDerivWithin i (bulkQRaw F q.1.1 q.1.2) (Icc 0 c_top) (-m * q.2)) (P ×ˢ Icc a 0) := by
        intro m hm1 hm16
        refine (hQ_c i hi).comp ((continuous_fst.prodMk ((continuous_const (y := -m)).mul continuous_snd)).continuousOn) ?_
        rintro ⟨p, u⟩ ⟨hp, hu⟩
        dsimp only [Pi.mul_apply]
        have hu1 : -(c_top / 16) ≤ u := hu.1
        have hm0 : 0 ≤ m := by linarith
        refine ⟨hp, by nlinarith only [hu.2, hm0], ?_⟩
        nlinarith only [hu1, hu.2, hm0, hm16]
      have h1 : ContinuousOn (fun q : (Par × ℝ) × ℝ =>
          iteratedDerivWithin i (bulkQRaw F q.1.1 q.1.2) (Icc 0 c_top) (-q.2)) (P ×ˢ Icc a 0) :=
        (hscale 1 (by norm_num) (by norm_num)).congr (fun q _ => by simp)
      have h2 := hscale 2 (by norm_num) (by norm_num)
      have h4 := hscale 4 (by norm_num) (by norm_num)
      have h8 := hscale 8 (by norm_num) (by norm_num)
      have h16 := hscale 16 (by norm_num) (by norm_num)
      exact ((((continuousOn_const.mul h1).sub (continuousOn_const.mul h2)).add
        (continuousOn_const.mul h4)).sub (continuousOn_const.mul h8)).add (continuousOn_const.mul h16)
    have hL : ContinuousOn (fun q : (Par × ℝ) × ℝ =>
        iteratedDerivWithin i (bulkQExt F q.1.1 q.1.2) (Icc a c_top) q.2) (P ×ˢ Icc a 0) := by
      refine hL_f.congr fun q hq => ?_
      dsimp only [bulkQExt]
      rw [(hestenes4_contDiffOn hctop_pos (hQ_cd q.1.1 hq.1.1 q.1.2 hq.1.2)).2 i hi q.2 ⟨hq.2.1, by linarith [hq.2.2]⟩]
      split_ifs with h0
      · have hq0 : q.2 = 0 := le_antisymm hq.2.2 h0
        rw [hq0]; simp only [neg_zero, mul_zero]
        have hcoeff : (51 / 7 : ℝ) * (-1 : ℝ) ^ i - (255 / 28 : ℝ) * (-2 : ℝ) ^ i +
            (51 / 16 : ℝ) * (-4 : ℝ) ^ i - (85 / 224 : ℝ) * (-8 : ℝ) ^ i +
            (3 / 224 : ℝ) * (-16 : ℝ) ^ i = 1 := by
          interval_cases i <;> norm_num
        linear_combination -(iteratedDerivWithin i (bulkQRaw F q.1.1 q.1.2) (Icc 0 c_top) 0 * hcoeff)
      · rfl
    -- Glue `P ×ˢ Icc a 0` and `P ×ˢ Icc 0 c_top` via `ContinuousWithinAt`
    have hunion : P ×ˢ Icc a c_top = (P ×ˢ Icc a 0) ∪ (P ×ˢ Icc 0 c_top) := by
      ext ⟨p, u⟩; simp only [mem_prod, mem_union, mem_Icc]
      constructor
      · rintro ⟨hp, ha, hc⟩
        rcases le_total u 0 with h | h
        · exact Or.inl ⟨hp, ha, h⟩
        · exact Or.inr ⟨hp, h, hc⟩
      · rintro (⟨hp, ha, h0⟩ | ⟨hp, h0, hc⟩)
        · exact ⟨hp, ha, by linarith⟩
        · exact ⟨hp, by linarith, hc⟩
    intro q hq
    rcases lt_trichotomy q.2 0 with hlt | h0 | hgt
    · have hsub_L : P ×ˢ Icc a 0 ∈ 𝓝[P ×ˢ Icc a c_top] q := by
        rw [mem_nhdsWithin]
        refine ⟨{r | r.2 < 0}, isOpen_lt continuous_snd continuous_const, hlt, ?_⟩
        rintro r ⟨hr1, hr2⟩; exact ⟨hr2.1, hr2.2.1, hr1.le⟩
      exact (hL q ⟨hq.1, hq.2.1, hlt.le⟩).mono_of_mem_nhdsWithin hsub_L
    · have h1 := hL q ⟨hq.1, hq.2.1, h0.le⟩
      have h2 := hR q ⟨hq.1, h0.ge, hq.2.2⟩
      have h12 := h1.union h2
      rwa [← hunion] at h12
    · have hsub_R : P ×ˢ Icc 0 c_top ∈ 𝓝[P ×ˢ Icc a c_top] q := by
        rw [mem_nhdsWithin]
        refine ⟨{r | 0 < r.2}, isOpen_lt continuous_const continuous_snd, hgt, ?_⟩
        rintro r ⟨hr1, hr2⟩; exact ⟨hr2.1, hr1.le, hr2.2.2⟩
      exact (hR q ⟨hq.1, hgt.le, hq.2.2⟩).mono_of_mem_nhdsWithin hsub_R
  exact ⟨hQ_cd, hExt_cd, hExt_c⟩

/-! ### 3. Turning point data `ρ`, `1 - ρ q'(u_-) ≥ c_turn > 0`, and forbidden-collar sign -/

/-- `ρ(μ, X) = q(u_-(μ, X); μ, X) / 2`. Satisfies `u_-(μ, X) = ρ^2` and `q(u_-) = 2 ρ`. -/
def bulkRho (F : SymbolFamily Par) (μ : Par) (X : ℝ) : ℝ :=
  bulkQExt F μ X (F.uMinus μ X) / 2

/-- The uniform turn-slope quantity `1 - ρ q'(u_-)` (positive at both separated turns and collisions). -/
def bulkTurnSlope (F : SymbolFamily Par) (μ : Par) (X : ℝ) : ℝ :=
  1 - bulkRho F μ X * deriv (bulkQExt F μ X) (F.uMinus μ X)

lemma bulk_rho_and_turn_slope {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) :
    let P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi
    (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi,
      F.uMinus μ X = (bulkRho F μ X) ^ 2 ∧
      bulkQExt F μ X (F.uMinus μ X) = 2 * bulkRho F μ X ∧
      0 < bulkTurnSlope F μ X) ∧
    ContinuousOn (fun p : Par × ℝ => bulkRho F p.1 p.2) P ∧
    ContinuousOn (fun p : Par × ℝ => bulkTurnSlope F p.1 p.2) P ∧
    ∃ c_turn : ℝ, 0 < c_turn ∧ ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, c_turn ≤ bulkTurnSlope F μ X := by
  intro P
  have hreg2 : PrincipalReg F K 2 := ⟨⟨fun μ hμ => (hreg.1.1 μ hμ).of_le (by decide), fun i hi => hreg.1.2 i (by omega)⟩,
    ⟨fun μ hμ => (hreg.2.1 μ hμ).of_le (by decide), fun i hi => hreg.2.2 i (by omega)⟩⟩
  have ⟨g, hhypK⟩ := hhyp
  have hctop_pos : 0 < c + σ := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  set a := -((c + σ) / 16)
  have ha0 : a < 0 := by simp only [a]; linarith
  have ⟨hQ_cd, hExt_cd, hExt_c⟩ := bulkQExt_reg (Jlo := Jlo) (Jhi := Jhi) hhyp hreg hgeom
  have hum_c := bulk_uMinus_continuousOn hhyp hreg2 hband hgeom hoverlap
  have hum_in_Ioo : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X ∈ Ioo a (c + σ) := by
    intro μ hμ X hX
    have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
    exact ⟨by linarith [hp.1], by linarith [hp.2.1, hgeom.2.1, hgeom.2.2.1]⟩
  have hpt : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi,
      F.uMinus μ X = (bulkRho F μ X) ^ 2 ∧
      bulkQExt F μ X (F.uMinus μ X) = 2 * bulkRho F μ X ∧
      0 < bulkTurnSlope F μ X := by
    intro μ hμ X hX
    have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
    have hq_eq : bulkQExt F μ X (F.uMinus μ X) = bulkQRaw F μ X (F.uMinus μ X) := by
      unfold bulkQExt hestenes4; simp [hp.1]
    have hLG : 0 < (F.L - F.uMinus μ X) * F.G 0 μ (F.uMinus μ X) :=
      mul_pos (by linarith [hp.2.1, hgeom.2.1, hgeom.2.2.2])
        (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb _ ⟨hp.1, by linarith [hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩))
    have h4 : 4 * F.uMinus μ X - bulkQRaw F μ X (F.uMinus μ X) ^ 2 = 0 := by
      rw [four_mul_sub_bulkQRaw_sq hLG, hp.2.2.1, zero_div]
    have hrho_sq : F.uMinus μ X = (bulkRho F μ X) ^ 2 := by
      unfold bulkRho; rw [hq_eq]; linarith
    have h2rho : bulkQExt F μ X (F.uMinus μ X) = 2 * bulkRho F μ X := by unfold bulkRho; ring
    have hslope : 0 < bulkTurnSlope F μ X := by
      unfold bulkTurnSlope
      rcases hp.1.eq_or_lt with h0 | hpos
      · have hrho0 : bulkRho F μ X = 0 := by
          have : (bulkRho F μ X) ^ 2 = 0 := by linarith [hrho_sq, h0]
          exact sq_eq_zero_iff.mp this
        rw [hrho0, zero_mul, sub_zero]; exact one_pos
      · -- Differentiate `4 u - q(u)^2 = T(u) / ((L - u) G_0(u))` at `u_- > 0`
        set u0 := F.uMinus μ X
        have hu0_Ioo : u0 ∈ Ioo 0 (c + σ) := ⟨hpos, by linarith [hp.2.1, hgeom.2.1, hgeom.2.2.1]⟩
        have hev_q : bulkQExt F μ X =ᶠ[𝓝 u0] bulkQRaw F μ X := by
          filter_upwards [isOpen_Ioo.mem_nhds hu0_Ioo] with u hu
          unfold bulkQExt hestenes4; simp [hu.1.le]
        have hq_d : HasDerivAt (bulkQExt F μ X) (deriv (bulkQExt F μ X) u0) u0 :=
          ((hExt_cd μ hμ X hX).differentiableOn (by decide) u0 (Ioo_subset_Icc_self (hum_in_Ioo μ hμ X hX))).differentiableAt
            (Icc_mem_nhds (hum_in_Ioo μ hμ X hX).1 (hum_in_Ioo μ hμ X hX).2) |>.hasDerivAt
        have hLHS_d : HasDerivAt (fun u => 4 * u - bulkQExt F μ X u ^ 2)
            (4 - 2 * bulkQExt F μ X u0 * deriv (bulkQExt F μ X) u0) u0 := by
          have h1 : HasDerivAt (fun u : ℝ => 4 * u) 4 u0 := by simpa using (hasDerivAt_id' u0).const_mul 4
          have h2 : HasDerivAt (fun u => bulkQExt F μ X u ^ 2) (2 * bulkQExt F μ X u0 * deriv (bulkQExt F μ X) u0) u0 := by
            have h := hq_d.pow 2; refine h.congr_deriv ?_; ring
          exact h1.sub h2
        have hu0_L : u0 < F.L := by linarith [hp.2.1, hgeom.2.1, hgeom.2.2.2]
        have hG_d : DifferentiableAt ℝ (F.G 0 μ) u0 :=
          ((hreg.1.1 μ hμ).differentiableOn (by decide) u0 ⟨hpos.le, hu0_L.le⟩).differentiableAt
            (Icc_mem_nhds hpos hu0_L)
        have hB_d : DifferentiableAt ℝ (F.B 0 μ) u0 :=
          ((hreg.2.1 μ hμ).differentiableOn (by decide) u0 ⟨hpos.le, hu0_L.le⟩).differentiableAt
            (Icc_mem_nhds hpos hu0_L)
        have hT_d : HasDerivAt (Tfun F.L (F.G 0 μ) (F.B 0 μ) X)
            (deriv (Tfun F.L (F.G 0 μ) (F.B 0 μ) X) u0) u0 := by
          have : DifferentiableAt ℝ (Tfun F.L (F.G 0 μ) (F.B 0 μ) X) u0 := by unfold Tfun E0; fun_prop
          exact this.hasDerivAt
        have hden_d : DifferentiableAt ℝ (fun u => (F.L - u) * F.G 0 μ u) u0 := by fun_prop
        have hRHS_d : HasDerivAt (fun u => Tfun F.L (F.G 0 μ) (F.B 0 μ) X u / ((F.L - u) * F.G 0 μ u))
            (deriv (Tfun F.L (F.G 0 μ) (F.B 0 μ) X) u0 / ((F.L - u0) * F.G 0 μ u0)) u0 := by
          have h := hT_d.div hden_d.hasDerivAt hLG.ne'
          refine h.congr_deriv ?_
          rw [hp.2.2.1, zero_mul, sub_zero]
          have hne : (F.L - u0) * F.G 0 μ u0 ≠ 0 := hLG.ne'
          field_simp
        have hev_eq : (fun u => 4 * u - bulkQExt F μ X u ^ 2) =ᶠ[𝓝 u0]
            (fun u => Tfun F.L (F.G 0 μ) (F.B 0 μ) X u / ((F.L - u) * F.G 0 μ u)) := by
          filter_upwards [hev_q, isOpen_Ioo.mem_nhds hu0_Ioo] with u huq hu
          rw [huq]
          have hpos_u : 0 < (F.L - u) * F.G 0 μ u :=
            mul_pos (by linarith [hu.2, hgeom.2.2.2]) (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb u ⟨hu.1.le, by linarith [hu.2, hgeom.2.2.2]⟩))
          exact four_mul_sub_bulkQRaw_sq hpos_u
        have hderiv_eq := (hLHS_d.congr_of_eventuallyEq hev_eq.symm).unique hRHS_d
        have hT'pos : 0 < deriv (Tfun F.L (F.G 0 μ) (F.B 0 μ) X) u0 := hp.2.2.2.2.2.2 hpos
        have hdiv_pos : 0 < deriv (Tfun F.L (F.G 0 μ) (F.B 0 μ) X) u0 / ((F.L - u0) * F.G 0 μ u0) :=
          div_pos hT'pos hLG
        rw [h2rho] at hderiv_eq
        linarith
    exact ⟨hrho_sq, h2rho, hslope⟩
  -- Continuity of `bulkRho` and `bulkTurnSlope` on `P`
  have hmaps_P : MapsTo (fun p : Par × ℝ => (p, F.uMinus p.1 p.2)) P (P ×ˢ Icc a (c + σ)) :=
    fun p hp => ⟨hp, Ioo_subset_Icc_self (hum_in_Ioo p.1 hp.1 p.2 hp.2)⟩
  have hpair_c : ContinuousOn (fun p : Par × ℝ => (p, F.uMinus p.1 p.2)) P :=
    continuousOn_id.prodMk hum_c
  have hrho_c : ContinuousOn (fun p : Par × ℝ => bulkRho F p.1 p.2) P := by
    have h0 : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkQExt F q.1.1 q.1.2 q.2) (P ×ˢ Icc a (c + σ)) := by
      simpa [iteratedDerivWithin_zero] using hExt_c 0 (Nat.zero_le 4)
    exact (h0.comp hpair_c hmaps_P).div_const 2
  have hslope_c : ContinuousOn (fun p : Par × ℝ => bulkTurnSlope F p.1 p.2) P := by
    have h1 := (hExt_c 1 (by norm_num)).comp hpair_c hmaps_P
    have h1_eq : ContinuousOn (fun p : Par × ℝ => deriv (bulkQExt F p.1 p.2) (F.uMinus p.1 p.2)) P := by
      refine h1.congr fun p hp => ?_
      dsimp only [Function.comp_apply]
      rw [iteratedDerivWithin_one]
      have hu_Ioo := hum_in_Ioo p.1 hp.1 p.2 hp.2
      exact (derivWithin_of_mem_nhds (Icc_mem_nhds hu_Ioo.1 hu_Ioo.2)).symm
    exact continuousOn_const.sub (hrho_c.mul h1_eq)
  -- Uniform lower bound by compactness of `P`
  have hP_comp : IsCompact P := hK.prod isCompact_Icc
  rcases P.eq_empty_or_nonempty with hP_emp | hP_ne
  · exact ⟨hpt, hrho_c, hslope_c, 1, one_pos, fun μ hμ X hX =>
      False.elim (Set.eq_empty_iff_forall_notMem.mp hP_emp (μ, X) ⟨hμ, hX⟩)⟩
  · obtain ⟨p0, hp0, hmin⟩ := hP_comp.exists_isMinOn hP_ne hslope_c
    refine ⟨hpt, hrho_c, hslope_c, bulkTurnSlope F p0.1 p0.2, (hpt p0.1 hp0.1 p0.2 hp0.2).2.2,
      fun μ hμ X hX => ?_⟩
    exact isMinOn_iff.mp hmin (μ, X) ⟨hμ, hX⟩

/-- On a non-trivial forbidden collar (`0 < F.uMinus μ X`), `X ≠ B_0(μ, 0)` and
`bulkEps * (X - B_0(μ, u)) > 0` for all `u ∈ [0, u_-]`, and `bulkEps * bulkRho > 0`. -/
lemma bulk_forb_sign {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) (hum : 0 < F.uMinus μ X) :
    X ≠ F.B 0 μ 0 ∧
    (∀ u ∈ Icc 0 (F.uMinus μ X), 0 < bulkEps F μ X * (X - F.B 0 μ u)) ∧
    0 < bulkEps F μ X * bulkRho F μ X := by
  have hreg2 : PrincipalReg F K 2 := ⟨⟨fun μ hμ => (hreg.1.1 μ hμ).of_le (by decide), fun i hi => hreg.1.2 i (by omega)⟩,
    ⟨fun μ hμ => (hreg.2.1 μ hμ).of_le (by decide), fun i hi => hreg.2.2 i (by omega)⟩⟩
  have ⟨g, hhypK⟩ := hhyp
  have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
  have hne : X ≠ F.B 0 μ 0 := fun h => hum.ne' (hp.2.2.2.2.2.1.mpr h)
  have hε0 : 0 < bulkEps F μ X * (X - F.B 0 μ 0) := bulkEps_mul_self_pos hne
  have hne_seg : ∀ u ∈ Icc 0 (F.uMinus μ X), bulkEps F μ X * (X - F.B 0 μ u) ≠ 0 := by
    intro u hu h0
    have hεne : bulkEps F μ X ≠ 0 := by rcases bulkEps_eq_pos_or_neg hne with h | h <;> simp [h]
    have hXeq : X - F.B 0 μ u = 0 := (mul_eq_zero.mp h0).resolve_left hεne
    rcases hu.1.eq_or_lt with h0u | hposu
    · rw [← h0u] at hXeq; exact hne (sub_eq_zero.mp hXeq)
    · have hEpos : 0 < E0 F.L (F.G 0 μ) u := by
        unfold E0
        have huL : u ∈ Icc 0 F.L := ⟨hu.1, by linarith [hu.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩
        exact mul_pos (mul_pos hposu (by linarith [hu.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]))
          (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb u huL))
      have hTpos : 0 < Tfun F.L (F.G 0 μ) (F.B 0 μ) X u := by unfold Tfun; rw [hXeq]; linarith
      rcases hu.2.eq_or_lt with rfl | hlt
      · linarith [hp.2.2.1]
      · linarith [hp.2.2.2.1 u ⟨hu.1, hlt⟩]
  have hpos_seg : ∀ u ∈ Icc 0 (F.uMinus μ X), 0 < bulkEps F μ X * (X - F.B 0 μ u) := by
    intro u hu
    by_contra hle; push Not at hle
    have hcont : ContinuousOn (fun v => bulkEps F μ X * (X - F.B 0 μ v)) (Icc 0 u) :=
      continuousOn_const.mul (continuousOn_const.sub
        ((hreg.2.1 μ hμ).continuousOn.mono (fun v hv => ⟨hv.1, by linarith [hv.2, hu.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩)))
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hu.1 hcont ⟨hle, hε0.le⟩
    exact hne_seg w ⟨hw.1, hw.2.trans hu.2⟩ hw0
  have hrho_pos : 0 < bulkEps F μ X * bulkRho F μ X := by
    unfold bulkRho bulkQExt hestenes4
    simp only [hp.1, ↓reduceIte, bulkQRaw]
    have hLG : 0 < (F.L - F.uMinus μ X) * F.G 0 μ (F.uMinus μ X) :=
      mul_pos (by linarith [hp.2.1, hgeom.2.1, hgeom.2.2.2])
        (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb _ ⟨hp.1, by linarith [hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩))
    have h1 := hpos_seg (F.uMinus μ X) ⟨hum.le, le_rfl⟩
    have hden : 0 < Real.sqrt ((F.L - F.uMinus μ X) * F.G 0 μ (F.uMinus μ X)) * 2 := by positivity
    have hrew : bulkEps F μ X * ((X - F.B 0 μ (F.uMinus μ X)) /
        Real.sqrt ((F.L - F.uMinus μ X) * F.G 0 μ (F.uMinus μ X)) / 2) =
        (bulkEps F μ X * (X - F.B 0 μ (F.uMinus μ X))) /
        (Real.sqrt ((F.L - F.uMinus μ X) * F.G 0 μ (F.uMinus μ X)) * 2) := by ring
    rw [hrew]; exact div_pos h1 hden
  exact ⟨hne, hpos_seg, hrho_pos⟩
end BulkGlobal

end FormalResearch.JacobiEigenvectors.Charts
