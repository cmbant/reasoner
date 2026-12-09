module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkPhaseS0
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkActionBddCalc
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkActionBddInt
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkActionBddRoot

/-!
# Paper J, Milestone M2 (bulk action bound): jet bounds of the extended discriminant

Uniform (in `μ ∈ K'`) `C^4` jet bounds for the data `hestenesBoth L (G.G j μ)`, `hestenesBoth L (G.B j μ)`
on `[0, L]` and for `TeExt G μ` on `ℝ × ℝ × [0, L]`, from `DM G K 1` (`JetReg` continuity on compacta),
together with explicit formulas for `∂_u T` and `∂_u² T` in terms of the jets on `[0, L]`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts

variable {Par : Type*} [TopologicalSpace Par]

lemma iteratedDeriv_hest {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Icc 0 L)) {u : ℝ}
    (hu : u ∈ Icc 0 L) {i : ℕ} (hi : i ≤ 4) :
    iteratedDeriv i (hestenesBoth L f) u = iteratedDerivWithin i f (Icc 0 L) u := by
  have hh := hestenesBoth_contDiffOn hL hf
  have hnhds : Icc (-(L / 16)) (L + L / 16) ∈ 𝓝 u :=
    Icc_mem_nhds (by linarith [hu.1]) (by linarith [hu.2])
  have hca : ContDiffAt ℝ 4 (hestenesBoth L f) u := hh.contDiffAt hnhds
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL) (hca.of_le (by exact_mod_cast hi)) hu]
  exact iteratedDerivWithin_congr (fun x hx => hestenesBoth_eq_of_mem hx) hu

lemma contDiffAt_hest {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Icc 0 L)) {u : ℝ}
    (hu : u ∈ Icc 0 L) : ContDiffAt ℝ 4 (hestenesBoth L f) u :=
  (hestenesBoth_contDiffOn hL hf).contDiffAt
    (Icc_mem_nhds (by linarith [hu.1]) (by linarith [hu.2]))

/-- Uniform `C^4` jet bound of the Hestenes extension of a `JetReg` family on `[0, L]`. -/
lemma bj_hest {L : ℝ} (hL : 0 < L) {K K' : Set Par} (hK' : IsCompact K') (hsub : K' ⊆ K)
    {f : Par → ℝ → ℝ} (hf : JetReg f K L 4) :
    BJ 4 (fun μ u => hestenesBoth L (f μ) u) K' (Icc 0 L) := by
  refine ⟨fun μ hμ u hu => contDiffAt_hest hL (hf.1 μ (hsub hμ)) hu, ?_⟩
  have key : ∀ i ≤ 4, ∃ B : ℝ, ∀ x ∈ K' ×ˢ Icc 0 L,
      ‖iteratedFDeriv ℝ i (hestenesBoth L (f x.1)) x.2‖ ≤ B := by
    intro i hi
    obtain ⟨B, hB⟩ := (hK'.prod isCompact_Icc).exists_bound_of_continuousOn
      ((hf.2 i hi).mono (Set.prod_mono hsub subset_rfl))
    refine ⟨B, fun x hx => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_hest hL (hf.1 x.1 (hsub hx.1)) hx.2 hi]
    exact hB x hx
  obtain ⟨C, hC⟩ := exists_bound_upto key
  exact ⟨C, fun μ hμ u hu i hi => hC i hi (μ, u) ⟨hμ, hu⟩⟩

/-- The four hestenes data families of `G` have uniform `C^4` bounds. -/
lemma bj_data {G : SymbolFamily Par} {K K' : Set Par} (hK' : IsCompact K') (hsub : K' ⊆ K)
    (hD : DM G K 1) :
    BJ 4 (fun μ u => hestenesBoth G.L (G.G 0 μ) u) K' (Icc 0 G.L) ∧
    BJ 4 (fun μ u => hestenesBoth G.L (G.G 1 μ) u) K' (Icc 0 G.L) ∧
    BJ 4 (fun μ u => hestenesBoth G.L (G.B 0 μ) u) K' (Icc 0 G.L) ∧
    BJ 4 (fun μ u => hestenesBoth G.L (G.B 1 μ) u) K' (Icc 0 G.L) :=
  ⟨bj_hest G.L_pos hK' hsub (JetReg.mono (hD.reg 0 (Nat.zero_le 1)).1 (by norm_num [regBudget])),
   bj_hest G.L_pos hK' hsub (JetReg.mono (hD.reg 1 le_rfl).1 (by norm_num [regBudget])),
   bj_hest G.L_pos hK' hsub (JetReg.mono (hD.reg 0 (Nat.zero_le 1)).2 (by norm_num [regBudget])),
   bj_hest G.L_pos hK' hsub (JetReg.mono (hD.reg 1 le_rfl).2 (by norm_num [regBudget]))⟩

/-- Uniform `C^4` jet bound of `TeExt G μ` on a compact set of `(p, u)` with `u ∈ [0, L]`. -/
lemma bj_Te {G : SymbolFamily Par} {K K' : Set Par} (hK' : IsCompact K') (hsub : K' ⊆ K)
    (hD : DM G K 1) {S : Set ((ℝ × ℝ) × ℝ)} (hS : IsCompact S) (hSu : ∀ q ∈ S, q.2 ∈ Icc 0 G.L) :
    BJ 4 (fun μ q => TeExt G μ q.1 q.2) K' S := by
  obtain ⟨hG0, hG1, hB0, hB1⟩ := bj_data hK' hsub hD
  have hX : BJ 4 (fun (_ : Par) (q : (ℝ × ℝ) × ℝ) => q.1.1) K' S :=
    BJ.fixed isOpen_univ (by fun_prop : ContDiffOn ℝ 4 (fun q : (ℝ × ℝ) × ℝ => q.1.1) univ) hS
      (subset_univ _) K'
  have ht : BJ 4 (fun (_ : Par) (q : (ℝ × ℝ) × ℝ) => q.1.2) K' S :=
    BJ.fixed isOpen_univ (by fun_prop : ContDiffOn ℝ 4 (fun q : (ℝ × ℝ) × ℝ => q.1.2) univ) hS
      (subset_univ _) K'
  have hu : BJ 4 (fun (_ : Par) (q : (ℝ × ℝ) × ℝ) => q.2) K' S :=
    BJ.fixed isOpen_univ (by fun_prop : ContDiffOn ℝ 4 (fun q : (ℝ × ℝ) × ℝ => q.2) univ) hS
      (subset_univ _) K'
  have hmaps : ∀ μ ∈ K', ∀ q ∈ S, (fun q : (ℝ × ℝ) × ℝ => q.2) q ∈ Icc 0 G.L := fun _ _ q hq => hSu q hq
  have g0 := BJ.comp hG0 hu hmaps
  have g1 := BJ.comp hG1 hu hmaps
  have b0 := BJ.comp hB0 hu hmaps
  have b1 := BJ.comp hB1 hu hmaps
  have e1 := (BJ.const (n := 4) (K := K') (S := S) (4 : ℝ)).mul
    ((hu.mul ((BJ.const (n := 4) (K := K') (S := S) G.L).sub hu)).mul (g0.add (ht.mul g1)))
  have e2 := hX.sub (b0.add (ht.mul b1))
  refine BJ.congr_fun (fun μ q => ?_) (e1.sub (e2.mul e2))
  simp only [TeExt]
  ring

/-- Shape of the extended discriminant in terms of four functions. -/
def teShape (L X t : ℝ) (g0 g1 b0 b1 : ℝ → ℝ) (w : ℝ) : ℝ :=
  4 * (w * (L - w) * (g0 w + t * g1 w)) - (X - (b0 w + t * b1 w)) ^ 2

/-- First `u`-derivative formula. -/
def teFirst (L X t : ℝ) (g0 g1 b0 b1 : ℝ → ℝ) (w : ℝ) : ℝ :=
  4 * ((L - 2 * w) * (g0 w + t * g1 w) + w * (L - w) * (deriv g0 w + t * deriv g1 w)) +
    2 * (X - (b0 w + t * b1 w)) * (deriv b0 w + t * deriv b1 w)

/-- Second `u`-derivative formula. -/
def teSecond (L X t : ℝ) (g0 g1 b0 b1 : ℝ → ℝ) (w : ℝ) : ℝ :=
  -8 * (g0 w + t * g1 w) + 8 * (L - 2 * w) * (deriv g0 w + t * deriv g1 w) +
    4 * (w * (L - w)) * (deriv (deriv g0) w + t * deriv (deriv g1) w) -
    2 * (deriv b0 w + t * deriv b1 w) ^ 2 +
    2 * (X - (b0 w + t * b1 w)) * (deriv (deriv b0) w + t * deriv (deriv b1) w)

lemma teShape_hasDerivAt {L X t : ℝ} {g0 g1 b0 b1 : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (h0 : ContDiffOn ℝ 2 g0 I) (h1 : ContDiffOn ℝ 2 g1 I) (h2 : ContDiffOn ℝ 2 b0 I)
    (h3 : ContDiffOn ℝ 2 b1 I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (teShape L X t g0 g1 b0 b1) (teFirst L X t g0 g1 b0 b1 x) x := by
  have d : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 f I → HasDerivAt f (deriv f x) x := fun {f} hf =>
    ((hf.contDiffAt (hI.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hg := (d h0).add ((d h1).const_mul t)
  have hb := (d h2).add ((d h3).const_mul t)
  have hu : HasDerivAt (fun w : ℝ => w * (L - w)) (1 * (L - x) + x * (-1)) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub L)
  have hT := ((hu.mul hg).const_mul 4).sub ((hb.const_sub X).pow 2)
  have hfun : teShape L X t g0 g1 b0 b1 = (fun y => 4 * ((fun w => w * (L - w)) * (g0 + fun y => t * g1 y)) y) -
      (fun x => X - (b0 + fun y => t * b1 y) x) ^ 2 := by
    funext y; simp only [teShape, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  rw [hfun]
  refine hT.congr_deriv ?_
  simp only [teFirst, Pi.add_apply]; push_cast; ring

lemma teFirst_hasDerivAt {L X t : ℝ} {g0 g1 b0 b1 : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (h0 : ContDiffOn ℝ 2 g0 I) (h1 : ContDiffOn ℝ 2 g1 I) (h2 : ContDiffOn ℝ 2 b0 I)
    (h3 : ContDiffOn ℝ 2 b1 I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (teFirst L X t g0 g1 b0 b1) (teSecond L X t g0 g1 b0 b1 x) x := by
  have d : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 f I → HasDerivAt f (deriv f x) x := fun {f} hf =>
    ((hf.contDiffAt (hI.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have dd : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 f I → HasDerivAt (deriv f) (deriv (deriv f) x) x := fun {f} hf =>
    (((hf.deriv_of_isOpen hI (m := 1) (by norm_num)).contDiffAt (hI.mem_nhds hx)).differentiableAt
      (by norm_num)).hasDerivAt
  have hg := (d h0).add ((d h1).const_mul t)
  have hb := (d h2).add ((d h3).const_mul t)
  have hg' := (dd h0).add ((dd h1).const_mul t)
  have hb' := (dd h2).add ((dd h3).const_mul t)
  have hl : HasDerivAt (fun w : ℝ => L - 2 * w) (-2) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).const_sub L
  have hu : HasDerivAt (fun w : ℝ => w * (L - w)) (1 * (L - x) + x * (-1)) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub L)
  have hT := (((hl.mul hg).add (hu.mul hg')).const_mul 4).add (((hb.const_sub X).const_mul 2).mul hb')
  have hfun : teFirst L X t g0 g1 b0 b1 = (fun y => 4 * ((fun w => L - 2 * w) * (g0 + fun y => t * g1 y) +
      (fun w => w * (L - w)) * (deriv g0 + fun y => t * deriv g1 y)) y) +
      (fun y => 2 * (X - (b0 + fun y => t * b1 y) y)) * (deriv b0 + fun y => t * deriv b1 y) := by
    funext y; simp only [teFirst, Pi.add_apply, Pi.mul_apply]
  rw [hfun]
  refine hT.congr_deriv ?_
  simp only [teSecond, Pi.add_apply]
  ring

lemma teShape_deriv_deriv {L X t : ℝ} {g0 g1 b0 b1 : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (h0 : ContDiffOn ℝ 2 g0 I) (h1 : ContDiffOn ℝ 2 g1 I) (h2 : ContDiffOn ℝ 2 b0 I)
    (h3 : ContDiffOn ℝ 2 b1 I) {x : ℝ} (hx : x ∈ I) :
    deriv (teShape L X t g0 g1 b0 b1) x = teFirst L X t g0 g1 b0 b1 x ∧
      deriv (deriv (teShape L X t g0 g1 b0 b1)) x = teSecond L X t g0 g1 b0 b1 x := by
  refine ⟨(teShape_hasDerivAt hI h0 h1 h2 h3 hx).deriv, ?_⟩
  have heq : deriv (teShape L X t g0 g1 b0 b1) =ᶠ[𝓝 x] teFirst L X t g0 g1 b0 b1 := by
    filter_upwards [hI.mem_nhds hx] with y hy
    exact (teShape_hasDerivAt hI h0 h1 h2 h3 hy).deriv
  rw [heq.deriv_eq]
  exact (teFirst_hasDerivAt hI h0 h1 h2 h3 hx).deriv


/-- Jets on `[0, L]`: the `i`-th derivative within `[0, L]`. -/
def jd (L : ℝ) (i : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ := iteratedDerivWithin i f (Icc 0 L) u

/-- `∂_u T` of the frozen discriminant in terms of the jets on `[0, L]`. -/
def TuExp (G : SymbolFamily Par) (μ : Par) (p : ℝ × ℝ) (u : ℝ) : ℝ :=
  4 * ((G.L - 2 * u) * (G.G 0 μ u + p.2 * G.G 1 μ u) +
      u * (G.L - u) * (jd G.L 1 (G.G 0 μ) u + p.2 * jd G.L 1 (G.G 1 μ) u)) +
    2 * (p.1 - (G.B 0 μ u + p.2 * G.B 1 μ u)) * (jd G.L 1 (G.B 0 μ) u + p.2 * jd G.L 1 (G.B 1 μ) u)

/-- `∂_u² T` of the frozen discriminant in terms of the jets on `[0, L]`. -/
def TuuExp (G : SymbolFamily Par) (μ : Par) (p : ℝ × ℝ) (u : ℝ) : ℝ :=
  -8 * (G.G 0 μ u + p.2 * G.G 1 μ u) +
    8 * (G.L - 2 * u) * (jd G.L 1 (G.G 0 μ) u + p.2 * jd G.L 1 (G.G 1 μ) u) +
    4 * (u * (G.L - u)) * (jd G.L 2 (G.G 0 μ) u + p.2 * jd G.L 2 (G.G 1 μ) u) -
    2 * (jd G.L 1 (G.B 0 μ) u + p.2 * jd G.L 1 (G.B 1 μ) u) ^ 2 +
    2 * (p.1 - (G.B 0 μ u + p.2 * G.B 1 μ u)) * (jd G.L 2 (G.B 0 μ) u + p.2 * jd G.L 2 (G.B 1 μ) u)

lemma deriv_hest_eq {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Icc 0 L)) {u : ℝ}
    (hu : u ∈ Icc 0 L) :
    deriv (hestenesBoth L f) u = jd L 1 f u ∧ deriv (deriv (hestenesBoth L f)) u = jd L 2 f u := by
  have h1 := iteratedDeriv_hest hL hf hu (i := 1) (by norm_num)
  have h2 := iteratedDeriv_hest hL hf hu (i := 2) (by norm_num)
  rw [iteratedDeriv_one] at h1
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  exact ⟨h1, h2⟩

lemma hest_contDiffOn_Ioo {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Icc 0 L)) :
    ContDiffOn ℝ 2 (hestenesBoth L f) (Ioo (-(L / 16)) (L + L / 16)) :=
  ((hestenesBoth_contDiffOn hL hf).mono Ioo_subset_Icc_self).of_le (by norm_num)

/-- `∂_u T` and `∂_u² T` of `TeExt` on `[0, L]` in terms of the jets. -/
lemma te_deriv_exp {G : SymbolFamily Par} {K : Set Par} (hD : DM G K 1) {μ : Par} (hμ : μ ∈ K)
    (p : ℝ × ℝ) {u : ℝ} (hu : u ∈ Icc 0 G.L) :
    deriv (fun w => TeExt G μ p w) u = TuExp G μ p u ∧
      deriv (deriv (fun w => TeExt G μ p w)) u = TuuExp G μ p u := by
  have hL := G.L_pos
  have c0 := (JetReg.mono (hD.reg 0 (Nat.zero_le 1)).1 (by norm_num [regBudget] : 4 ≤ _)).1 μ hμ
  have c1 := (JetReg.mono (hD.reg 1 le_rfl).1 (by norm_num [regBudget] : 4 ≤ _)).1 μ hμ
  have c2 := (JetReg.mono (hD.reg 0 (Nat.zero_le 1)).2 (by norm_num [regBudget] : 4 ≤ _)).1 μ hμ
  have c3 := (JetReg.mono (hD.reg 1 le_rfl).2 (by norm_num [regBudget] : 4 ≤ _)).1 μ hμ
  have hu' : u ∈ Ioo (-(G.L / 16)) (G.L + G.L / 16) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have key := teShape_deriv_deriv (L := G.L) (X := p.1) (t := p.2) isOpen_Ioo
    (hest_contDiffOn_Ioo hL c0) (hest_contDiffOn_Ioo hL c1) (hest_contDiffOn_Ioo hL c2)
    (hest_contDiffOn_Ioo hL c3) hu'
  have e : (fun w => TeExt G μ p w) = teShape G.L p.1 p.2 (hestenesBoth G.L (G.G 0 μ))
      (hestenesBoth G.L (G.G 1 μ)) (hestenesBoth G.L (G.B 0 μ)) (hestenesBoth G.L (G.B 1 μ)) := rfl
  rw [e]
  obtain ⟨a0, a0'⟩ := deriv_hest_eq hL c0 hu
  obtain ⟨a1, a1'⟩ := deriv_hest_eq hL c1 hu
  obtain ⟨a2, a2'⟩ := deriv_hest_eq hL c2 hu
  obtain ⟨a3, a3'⟩ := deriv_hest_eq hL c3 hu
  have f0 := hestenesBoth_eq_of_mem (L := G.L) (f := G.G 0 μ) hu
  have f1 := hestenesBoth_eq_of_mem (L := G.L) (f := G.G 1 μ) hu
  have f2 := hestenesBoth_eq_of_mem (L := G.L) (f := G.B 0 μ) hu
  have f3 := hestenesBoth_eq_of_mem (L := G.L) (f := G.B 1 μ) hu
  refine ⟨key.1.trans ?_, key.2.trans ?_⟩
  · simp only [teFirst, TuExp, a0, a1, a2, a3, f0, f1, f2, f3]
  · simp only [teSecond, TuuExp, a0, a1, a2, a3, a0', a1', a2', a3', f0, f1, f2, f3]


lemma continuousOn_jd {L : ℝ} {K : Set Par} {f : Par → ℝ → ℝ} {r : ℕ} (hf : JetReg f K L r) {i : ℕ} (hi : i ≤ r) :
    ContinuousOn (fun x : Par × ((ℝ × ℝ) × ℝ) => jd L i (f x.1) x.2.2) (K ×ˢ (univ ×ˢ Icc 0 L)) := by
  have hg : ContinuousOn (fun x : Par × ((ℝ × ℝ) × ℝ) => (x.1, x.2.2)) (K ×ˢ (univ ×ˢ Icc 0 L)) := by
    fun_prop
  exact (hf.2 i hi).comp hg (fun x hx => ⟨hx.1, hx.2.2⟩)

lemma continuousOn_data {L : ℝ} {K : Set Par} {f : Par → ℝ → ℝ} {r : ℕ} (hf : JetReg f K L r) :
    ContinuousOn (fun x : Par × ((ℝ × ℝ) × ℝ) => f x.1 x.2.2) (K ×ˢ (univ ×ˢ Icc 0 L)) := by
  have h := continuousOn_jd hf (Nat.zero_le r)
  simpa [jd] using h

lemma continuousOn_TuExp {G : SymbolFamily Par} {K : Set Par} (hD : DM G K 1) :
    ContinuousOn (fun x : Par × ((ℝ × ℝ) × ℝ) => TuExp G x.1 x.2.1 x.2.2)
      (K ×ˢ (univ ×ˢ Icc 0 G.L)) ∧
    ContinuousOn (fun x : Par × ((ℝ × ℝ) × ℝ) => TuuExp G x.1 x.2.1 x.2.2)
      (K ×ˢ (univ ×ˢ Icc 0 G.L)) := by
  have r0 := JetReg.mono (hD.reg 0 (Nat.zero_le 1)).1 (by norm_num [regBudget] : 4 ≤ _)
  have r1 := JetReg.mono (hD.reg 1 le_rfl).1 (by norm_num [regBudget] : 4 ≤ _)
  have r2 := JetReg.mono (hD.reg 0 (Nat.zero_le 1)).2 (by norm_num [regBudget] : 4 ≤ _)
  have r3 := JetReg.mono (hD.reg 1 le_rfl).2 (by norm_num [regBudget] : 4 ≤ _)
  have g0 := continuousOn_data r0
  have g1 := continuousOn_data r1
  have g2 := continuousOn_data r2
  have g3 := continuousOn_data r3
  have d0 := continuousOn_jd r0 (i := 1) (by norm_num)
  have d1 := continuousOn_jd r1 (i := 1) (by norm_num)
  have d2 := continuousOn_jd r2 (i := 1) (by norm_num)
  have d3 := continuousOn_jd r3 (i := 1) (by norm_num)
  have e0 := continuousOn_jd r0 (i := 2) (by norm_num)
  have e1 := continuousOn_jd r1 (i := 2) (by norm_num)
  have e2 := continuousOn_jd r2 (i := 2) (by norm_num)
  have e3 := continuousOn_jd r3 (i := 2) (by norm_num)
  have hX : ContinuousOn (fun x : Par × ((ℝ × ℝ) × ℝ) => x.2.1.1) (K ×ˢ (univ ×ˢ Icc 0 G.L)) := by fun_prop
  have ht : ContinuousOn (fun x : Par × ((ℝ × ℝ) × ℝ) => x.2.1.2) (K ×ˢ (univ ×ˢ Icc 0 G.L)) := by fun_prop
  have hu : ContinuousOn (fun x : Par × ((ℝ × ℝ) × ℝ) => x.2.2) (K ×ˢ (univ ×ˢ Icc 0 G.L)) := by fun_prop
  constructor
  · unfold TuExp
    fun_prop
  · unfold TuuExp
    fun_prop

lemma deriv_vert_eq (g : (ℝ × ℝ) × ℝ → ℝ) (p : ℝ × ℝ) (w : ℝ) (hg : DifferentiableAt ℝ g (p, w)) :
    deriv (fun w' => g (p, w')) w = fderiv ℝ g (p, w) eU := by
  have h := (hg.hasFDerivAt.comp w ((hasDerivAt_const w p).prodMk (hasDerivAt_id w)).hasFDerivAt).hasDerivAt
  have := h.deriv
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul] at this
  rw [this]
  rfl

/-- `TeExt` as a function of `(p, u)`. -/
def Tfam (G : SymbolFamily Par) (μ : Par) (q : (ℝ × ℝ) × ℝ) : ℝ := TeExt G μ q.1 q.2

lemma Tfam_contDiffAt_open {G : SymbolFamily Par} {K : Set Par} (hD : DM G K 1) {μ : Par} (hμ : μ ∈ K)
    {q : (ℝ × ℝ) × ℝ} (hq : q.2 ∈ Ioo (-(G.L / 16)) (G.L + G.L / 16)) : ContDiffAt ℝ 4 (Tfam G μ) q :=
  (TeExt_contDiffOn hD hμ).contDiffAt (isOpen_univ.prod isOpen_Ioo |>.mem_nhds ⟨trivial, hq⟩)

lemma Tfam_contDiffAt {G : SymbolFamily Par} {K : Set Par} (hD : DM G K 1) {μ : Par} (hμ : μ ∈ K)
    {q : (ℝ × ℝ) × ℝ} (hq : q.2 ∈ Icc 0 G.L) : ContDiffAt ℝ 4 (Tfam G μ) q := by
  have hL := G.L_pos
  exact Tfam_contDiffAt_open hD hμ ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-- `∂_u² T` of `TeExt` as a function of `(p, u)`. -/
def Tuufam (G : SymbolFamily Par) (μ : Par) (q : (ℝ × ℝ) × ℝ) : ℝ :=
  fderiv ℝ (fun q' => fderiv ℝ (Tfam G μ) q' eU) q eU

lemma deriv_deriv_Te_eq {G : SymbolFamily Par} {K : Set Par} (hD : DM G K 1) {μ : Par} (hμ : μ ∈ K)
    (p : ℝ × ℝ) {c : ℝ} (hc : c ∈ Ioo (-(G.L / 16)) (G.L + G.L / 16)) :
    deriv (deriv (fun w => TeExt G μ p w)) c = Tuufam G μ (p, c) := by
  have hev : deriv (fun w => TeExt G μ p w) =ᶠ[𝓝 c] fun w => fderiv ℝ (Tfam G μ) (p, w) eU := by
    filter_upwards [isOpen_Ioo.mem_nhds hc] with w hw
    exact deriv_vert_eq (Tfam G μ) p w ((Tfam_contDiffAt_open hD hμ (q := (p, w)) hw).differentiableAt
      (by norm_num))
  rw [hev.deriv_eq]
  have hg : DifferentiableAt ℝ (fun q' => fderiv ℝ (Tfam G μ) q' eU) (p, c) := by
    have h1 := (Tfam_contDiffAt_open hD hμ (q := (p, c)) hc).fderiv_right (m := 3) (by norm_num)
    exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
  exact deriv_vert_eq (fun q' => fderiv ℝ (Tfam G μ) q' eU) p c hg

lemma Tfam_deriv_vert {G : SymbolFamily Par} {K : Set Par} (hD : DM G K 1) {μ : Par} (hμ : μ ∈ K)
    (p : ℝ × ℝ) {u : ℝ} (hu : u ∈ Icc 0 G.L) :
    fderiv ℝ (Tfam G μ) (p, u) eU = TuExp G μ p u := by
  rw [← deriv_vert_eq (Tfam G μ) p u
    (((Tfam_contDiffAt hD hμ (q := (p, u)) hu).differentiableAt (by norm_num)))]
  exact (te_deriv_exp hD hμ p hu).1

/-- Positive lower bound of `|∂_u T|` along a continuous root. -/
lemma exists_Tu_lower {G : SymbolFamily Par} {K K' : Set Par} (hK' : IsCompact K') (hsub : K' ⊆ K)
    (hD : DM G K 1) {U Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) (hQU : Q ⊆ U) {η : Par → ℝ × ℝ → ℝ}
    (hroot : ∀ μ ∈ K', ∀ p ∈ U, η μ p ∈ Icc 0 G.L ∧ TuExp G μ p (η μ p) ≠ 0)
    (hcont : ContinuousOn (fun x : Par × (ℝ × ℝ) => η x.1 x.2) (K' ×ˢ U)) :
    ∃ m : ℝ, 0 < m ∧ ∀ μ ∈ K', ∀ p ∈ Q, m ≤ |TuExp G μ p (η μ p)| := by
  rcases (K' ×ˢ Q).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun μ hμ p hp => ?_⟩
    have h : (μ, p) ∈ K' ×ˢ Q := ⟨hμ, hp⟩
    rw [he] at h
    exact absurd h (Set.notMem_empty _)
  have hTc := (continuousOn_TuExp hD).1
  have hΦ : ContinuousOn (fun x : Par × (ℝ × ℝ) => |TuExp G x.1 x.2 (η x.1 x.2)|) (K' ×ˢ Q) := by
    have hg : ContinuousOn (fun x : Par × (ℝ × ℝ) => (x.1, (x.2, η x.1 x.2))) (K' ×ˢ Q) :=
      continuousOn_fst.prodMk (continuousOn_snd.prodMk (hcont.mono (Set.prod_mono subset_rfl hQU)))
    have := hTc.comp hg (fun x hx => ⟨hsub hx.1, trivial, (hroot x.1 hx.1 x.2 (hQU hx.2)).1⟩)
    exact this.abs
  obtain ⟨x0, hx0, hmin⟩ := (hK'.prod hQ).exists_isMinOn hne hΦ
  refine ⟨|TuExp G x0.1 x0.2 (η x0.1 x0.2)|, abs_pos.mpr (hroot x0.1 hx0.1 x0.2 (hQU hx0.2)).2,
    fun μ hμ p hp => ?_⟩
  exact hmin (show (μ, p) ∈ K' ×ˢ Q from ⟨hμ, hp⟩)

/-- Uniform `C^2` jet bound of an implicit root of `TeExt`. -/
lemma bj_root {G : SymbolFamily Par} {K K' : Set Par} (hK' : IsCompact K') (hsub : K' ⊆ K)
    (hD : DM G K 1) {U Q : Set (ℝ × ℝ)} (hU : IsOpen U) (hQ : IsCompact Q) (hQU : Q ⊆ U)
    {η : Par → ℝ × ℝ → ℝ} (hcd : ∀ μ ∈ K', ContDiffOn ℝ 2 (η μ) U)
    (hroot : ∀ μ ∈ K', ∀ p ∈ U, η μ p ∈ Icc 0 G.L ∧ TeExt G μ p (η μ p) = 0 ∧ TuExp G μ p (η μ p) ≠ 0)
    (hcont : ContinuousOn (fun x : Par × (ℝ × ℝ) => η x.1 x.2) (K' ×ˢ U)) :
    BJ 2 η K' Q := by
  obtain ⟨m, hm, hmlow⟩ := exists_Tu_lower hK' hsub hD hQ hQU (fun μ hμ p hp => ⟨(hroot μ hμ p hp).1, (hroot μ hμ p hp).2.2⟩) hcont
  have hS : IsCompact (Q ×ˢ Icc 0 G.L) := hQ.prod isCompact_Icc
  obtain ⟨hT4, ⟨C, hC⟩⟩ := bj_Te hK' hsub hD hS (fun q hq => hq.2)
  refine ⟨fun μ hμ p hp => ((hcd μ hμ).contDiffAt (hU.mem_nhds (hQU hp))), ?_⟩
  refine ⟨max C (max (G.L) (max (C / m) (C * (1 + C / m) ^ 2 / m))), fun μ hμ p hp i hi => ?_⟩
  have hpU := hQU hp
  have hq : (p, η μ p) ∈ Q ×ˢ Icc 0 G.L := ⟨hp, (hroot μ hμ p hpU).1⟩
  have hC' : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (Tfam G μ) (p, η μ p)‖ ≤ C := fun j hj => hC μ hμ _ hq j (by omega)
  have hB1 : ‖fderiv ℝ (Tfam G μ) (p, η μ p)‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one_eq]; exact hC' 1 (by norm_num)
  have hB2 : ‖fderiv ℝ (fderiv ℝ (Tfam G μ)) (p, η μ p)‖ ≤ C := by
    rw [← norm_iteratedFDeriv_two_eq]; exact hC' 2 le_rfl
  have hTu : m ≤ |fderiv ℝ (Tfam G μ) (p, η μ p) eU| := by
    rw [Tfam_deriv_vert hD (hsub hμ) p (hroot μ hμ p hpU).1]
    exact hmlow μ hμ p hp
  have hev1 : ∀ᶠ p' in 𝓝 p, ContDiffAt ℝ 2 (Tfam G μ) (p', η μ p') := by
    filter_upwards [hU.mem_nhds hpU] with p' hp'
    exact (Tfam_contDiffAt hD (hsub hμ) (q := (p', η μ p')) (hroot μ hμ p' hp').1).of_le (by norm_num)
  have hev2 : ∀ᶠ p' in 𝓝 p, ContDiffAt ℝ 2 (η μ) p' := by
    filter_upwards [hU.mem_nhds hpU] with p' hp'
    exact (hcd μ hμ).contDiffAt (hU.mem_nhds hp')
  have hev3 : ∀ᶠ p' in 𝓝 p, Tfam G μ (p', η μ p') = 0 := by
    filter_upwards [hU.mem_nhds hpU] with p' hp'
    exact (hroot μ hμ p' hp').2.1
  obtain ⟨r1, r2⟩ := root_bound hev1 hev2 hev3 hm hTu hB1 hB2
  interval_cases i
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (hroot μ hμ p hpU).1.1]
    exact ((hroot μ hμ p hpU).1.2).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [norm_iteratedFDeriv_one_eq]
    exact r1.trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · rw [norm_iteratedFDeriv_two_eq]
    exact r2.trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

lemma jd_one {L : ℝ} (f : ℝ → ℝ) (u : ℝ) : jd L 1 f u = derivWithin f (Icc 0 L) u := by
  simp [jd, iteratedDerivWithin_one]

lemma frozen_derivWithin {G : SymbolFamily Par} {K : Set Par} (hD : DM G K 1) {μ : Par} (hμ : μ ∈ K)
    (t : ℝ) {u : ℝ} (hu : u ∈ Icc 0 G.L) :
    derivWithin ((frozenFamily (truncSM G 1) 1).G 0 (μ, t)) (Icc 0 G.L) u =
        jd G.L 1 (G.G 0 μ) u + t * jd G.L 1 (G.G 1 μ) u ∧
    derivWithin ((frozenFamily (truncSM G 1) 1).B 0 (μ, t)) (Icc 0 G.L) u =
        jd G.L 1 (G.B 0 μ) u + t * jd G.L 1 (G.B 1 μ) u := by
  have hL := G.L_pos
  have hU := uniqueDiffOn_Icc hL u hu
  have c0 := (JetReg.mono (hD.reg 0 (Nat.zero_le 1)).1 (by norm_num [regBudget] : 1 ≤ _)).1 μ hμ
  have c1 := (JetReg.mono (hD.reg 1 le_rfl).1 (by norm_num [regBudget] : 1 ≤ _)).1 μ hμ
  have c2 := (JetReg.mono (hD.reg 0 (Nat.zero_le 1)).2 (by norm_num [regBudget] : 1 ≤ _)).1 μ hμ
  have c3 := (JetReg.mono (hD.reg 1 le_rfl).2 (by norm_num [regBudget] : 1 ≤ _)).1 μ hμ
  have d : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (1 : ℕ) f (Icc 0 G.L) → DifferentiableWithinAt ℝ f (Icc 0 G.L) u :=
    fun {f} hf => (hf.differentiableOn (by norm_num)) u hu
  constructor
  · have : (frozenFamily (truncSM G 1) 1).G 0 (μ, t) = fun v => G.G 0 μ v + t * G.G 1 μ v := by
      funext v; exact frozen_truncSM_G0 G μ t v
    rw [this, derivWithin_fun_add (d c0) ((d c1).const_mul t), derivWithin_const_mul t (d c1),
      jd_one, jd_one]
  · have : (frozenFamily (truncSM G 1) 1).B 0 (μ, t) = fun v => G.B 0 μ v + t * G.B 1 μ v := by
      funext v; exact frozen_truncSM_B0 G μ t v
    rw [this, derivWithin_fun_add (d c2) ((d c3).const_mul t), derivWithin_const_mul t (d c3),
      jd_one, jd_one]

lemma TuExp_eq_E1G {G : SymbolFamily Par} {K : Set Par} (hD : DM G K 1) {μ : Par} (hμ : μ ∈ K)
    (p : ℝ × ℝ) {u : ℝ} (hu : u ∈ Icc 0 G.L) :
    TuExp G μ p u = 4 * E1G G.L ((frozenFamily (truncSM G 1) 1).G 0 (μ, p.2)) u +
      2 * (p.1 - (frozenFamily (truncSM G 1) 1).B 0 (μ, p.2) u) *
        derivWithin ((frozenFamily (truncSM G 1) 1).B 0 (μ, p.2)) (Icc 0 G.L) u := by
  obtain ⟨h1, h2⟩ := frozen_derivWithin hD hμ p.2 hu
  unfold TuExp E1G
  rw [h1, h2, frozen_truncSM_G0, frozen_truncSM_B0]


/-- Standing hypotheses of the bulk action bound (frozen family on a slightly enlarged rectangle). -/
structure BCtx (G : SymbolFamily Par) (K K' : Set Par) (t_big Jlo Jhi ε : ℝ) : Prop where
  hK' : IsCompact K'
  hsub : K' ⊆ K
  hD : DM G K 1
  hH : HypOn (frozenFamily (truncSM G 1) 1) (paramSet K' t_big)
  hband : ∀ p ∈ paramSet K' t_big,
    (frozenFamily (truncSM G 1) 1).bandLo p < Jlo - ε ∧ Jhi + ε < (frozenFamily (truncSM G 1) 1).bandHi p

/-- The open rectangle `U`. -/
def URect (t_big Jlo Jhi ε : ℝ) : Set (ℝ × ℝ) := Ioo (Jlo - ε) (Jhi + ε) ×ˢ Ioo (-t_big) t_big

lemma isOpen_URect (t_big Jlo Jhi ε : ℝ) : IsOpen (URect t_big Jlo Jhi ε) :=
  isOpen_Ioo.prod isOpen_Ioo

lemma root_data {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) {μ : Par} (hμ : μ ∈ K') {p : ℝ × ℝ}
    (hp : p ∈ URect t_big Jlo Jhi ε) :
    0 ≤ (frozenFamily (truncSM G 1) 1).uMinus (μ, p.2) p.1 ∧
    (frozenFamily (truncSM G 1) 1).uMinus (μ, p.2) p.1 < (frozenFamily (truncSM G 1) 1).uPlus (μ, p.2) p.1 ∧
    (frozenFamily (truncSM G 1) 1).uPlus (μ, p.2) p.1 ≤ G.L ∧
    TeExt G μ p ((frozenFamily (truncSM G 1) 1).uMinus (μ, p.2) p.1) = 0 ∧
    TeExt G μ p ((frozenFamily (truncSM G 1) 1).uPlus (μ, p.2) p.1) = 0 ∧
    0 < TuExp G μ p ((frozenFamily (truncSM G 1) 1).uMinus (μ, p.2) p.1) ∧
    TuExp G μ p ((frozenFamily (truncSM G 1) 1).uPlus (μ, p.2) p.1) < 0 := by
  obtain ⟨gstar, hHg⟩ := h.hH
  have hp_mem : (μ, p.2) ∈ paramSet K' t_big := ⟨hμ, Ioo_subset_Icc_self hp.2⟩
  have hreg := frozen_principalReg2 h.hsub h.hD hμ p.2
  have hb := h.hband _ hp_mem
  obtain ⟨a0, b0, ha0, hab0, hb0, ha_eq, hb_eq, hza0, hzb0, -, -, hda0, hdb0⟩ :=
    base_data G.L_pos (hHg _ hp_mem) hreg.1 hreg.2 (lt_trans hb.1 hp.1.1) (lt_trans hp.1.2 hb.2)
  have hmemA : a0 ∈ Icc 0 G.L := ⟨ha0, le_trans hab0.le hb0⟩
  have hmemB : b0 ∈ Icc 0 G.L := ⟨le_trans ha0 hab0.le, hb0⟩
  have ha_eq' : a0 = (frozenFamily (truncSM G 1) 1).uMinus (μ, p.2) p.1 := ha_eq
  have hb_eq' : b0 = (frozenFamily (truncSM G 1) 1).uPlus (μ, p.2) p.1 := hb_eq
  rw [← ha_eq', ← hb_eq']
  refine ⟨ha0, hab0, hb0, ?_, ?_, ?_, ?_⟩
  · rw [TeExt_eq_Tfun G μ p hmemA]; exact hza0
  · rw [TeExt_eq_Tfun G μ p hmemB]; exact hzb0
  · rw [TuExp_eq_E1G h.hD (h.hsub hμ) p hmemA]; exact hda0
  · rw [TuExp_eq_E1G h.hD (h.hsub hμ) p hmemB]; exact hdb0

/-- Uniform `C^2` jet bounds of the turning points `u_-` and `u_+` on a compact `Q ⊆ U`. -/
lemma bj_turning {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hQU : Q ⊆ URect t_big Jlo Jhi ε) :
    BJ 2 (fun μ p => (frozenFamily (truncSM G 1) 1).uMinus (μ, p.2) p.1) K' Q ∧
    BJ 2 (fun μ p => (frozenFamily (truncSM G 1) 1).uPlus (μ, p.2) p.1) K' Q := by
  obtain ⟨hca, hcb⟩ := turning_continuousOn_frozen h.hsub h.hD h.hH h.hband
  constructor
  · refine bj_root h.hK' h.hsub h.hD (isOpen_URect t_big Jlo Jhi ε) hQ hQU
      (fun μ hμ => (turning_contDiffOn_C4 h.hsub h.hD h.hH h.hband hμ).1.of_le (by norm_num))
      (fun μ hμ p hp => ?_) hca
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := root_data h hμ hp
    exact ⟨⟨d1, d2.le.trans d3⟩, d4, d6.ne'⟩
  · refine bj_root h.hK' h.hsub h.hD (isOpen_URect t_big Jlo Jhi ε) hQ hQU
      (fun μ hμ => (turning_contDiffOn_C4 h.hsub h.hD h.hH h.hband hμ).2.of_le (by norm_num))
      (fun μ hμ p hp => ?_) hcb
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := root_data h hμ hp
    exact ⟨⟨d1.trans d2.le, d3⟩, d5, d7.ne⟩

lemma bj_Tuu {G : SymbolFamily Par} {K K' : Set Par} (hK' : IsCompact K') (hsub : K' ⊆ K)
    (hD : DM G K 1) {S : Set ((ℝ × ℝ) × ℝ)} (hS : IsCompact S) (hSu : ∀ q ∈ S, q.2 ∈ Icc 0 G.L) :
    BJ 2 (Tuufam G) K' S := by
  have h4 : BJ (3 + 1) (Tfam G) K' S := bj_Te hK' hsub hD hS hSu
  have h3 : BJ (2 + 1) (fun μ q => fderiv ℝ (Tfam G μ) q eU) K' S := h4.dapply eU
  exact h3.dapply eU

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bj_turning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bj_turning

end FormalResearch.JacobiEigenvectors.TheoremA

end
