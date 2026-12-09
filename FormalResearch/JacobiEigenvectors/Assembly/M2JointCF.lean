module

public import Mathlib

/-!
# Paper J, Milestone M2: Parametric `C^k` smoothness with jointly continuous `iteratedFDeriv` (`JointCF`)

Reusable infrastructure for propagating `ContDiffOn ℝ k` together with joint continuity in `(μ, x)`
of all `iteratedFDeriv ℝ i` (`i ≤ k`) on an open set `U ⊆ E` across:

* basic algebra (`add`, `sub`, `neg`, `bilinear`, `mul`, `smul`, `clm_comp`, `inv`, `div`, `pow`);
* composition (`comp`, `comp_fixed`, `prodMk`);
* differentiation (`fderiv`, `of_fderiv`, `JointCF_succ_iff`);
* parametric interval integrals (`parametric_intervalIntegral`);
* scalar implicit functions (`implicit_1d`);
* uniform-in-`μ` `C^k` norm bounds on compact subsets (`exists_uniform_bound`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology MeasureTheory

section Defs

variable {Par : Type*} [TopologicalSpace Par]
  {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `f μ : E → F` is `C^k` on `U`, and for every `i ≤ k` the `i`-th Fréchet derivative
`(μ, x) ↦ iteratedFDeriv ℝ i (f μ) x` is jointly continuous on `P ×ˢ U`. -/
def JointCF (P : Set Par) (U : Set E) (k : ℕ) (f : Par → E → F) : Prop :=
  (∀ μ ∈ P, ContDiffOn ℝ k (f μ) U) ∧
  ∀ i ≤ k, ContinuousOn (fun q : Par × E => iteratedFDeriv ℝ i (f q.1) q.2) (P ×ˢ U)

lemma JointCF.of_le {P : Set Par} {U : Set E} {k₁ k₂ : ℕ} {f : Par → E → F}
    (hf : JointCF P U k₂ f) (hle : k₁ ≤ k₂) : JointCF P U k₁ f :=
  ⟨fun μ hμ => (hf.1 μ hμ).of_le (by exact_mod_cast hle),
   fun i hi => hf.2 i (hi.trans hle)⟩

lemma JointCF.mono {P P' : Set Par} {U U' : Set E} {k : ℕ} {f : Par → E → F}
    (hf : JointCF P U k f) (hP : P' ⊆ P) (hU : U' ⊆ U) : JointCF P' U' k f :=
  ⟨fun μ hμ => (hf.1 μ (hP hμ)).mono hU,
   fun i hi => (hf.2 i hi).mono (Set.prod_mono hP hU)⟩

lemma JointCF.continuousOn {P : Set Par} {U : Set E} {k : ℕ} {f : Par → E → F}
    (hf : JointCF P U k f) : ContinuousOn (fun q : Par × E => f q.1 q.2) (P ×ˢ U) := by
  have h0 := hf.2 0 (Nat.zero_le k)
  have heq : (fun q : Par × E => f q.1 q.2) =
      fun q => (continuousMultilinearCurryFin0 ℝ E F) (iteratedFDeriv ℝ 0 (f q.1) q.2) := by
    funext q; simp [iteratedFDeriv_zero_apply]
  rw [heq]
  exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn h0

lemma JointCF.zero_iff {P : Set Par} {U : Set E} {f : Par → E → F} :
    JointCF P U 0 f ↔ ContinuousOn (fun q : Par × E => f q.1 q.2) (P ×ˢ U) := by
  constructor
  · exact JointCF.continuousOn
  · intro hc
    refine ⟨fun μ hμ => contDiffOn_zero.mpr (hc.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨hμ, hx⟩)), fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    have heq : (fun q : Par × E => iteratedFDeriv ℝ 0 (f q.1) q.2) =
        fun q => (continuousMultilinearCurryFin0 ℝ E F).symm (f q.1 q.2) := by
      funext q; ext m; simp [iteratedFDeriv_zero_apply]
    rw [heq]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_continuousOn hc

lemma JointCF.congr {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ} {f g : Par → E → F}
    (hf : JointCF P U k f) (hfg : ∀ μ ∈ P, ∀ x ∈ U, g μ x = f μ x) : JointCF P U k g := by
  refine ⟨fun μ hμ => (hf.1 μ hμ).congr (hfg μ hμ), fun i hi => ?_⟩
  refine (hf.2 i hi).congr fun q hq => ?_
  have hev : g q.1 =ᶠ[𝓝 q.2] f q.1 := by
    filter_upwards [hU.mem_nhds hq.2] with y hy
    exact hfg q.1 hq.1 y hy
  exact (hev.iteratedFDeriv ℝ i).eq_of_nhds

/-- Inductive characterization of `JointCF P U (k + 1)` on an open set `U` via `fderiv`. -/
lemma JointCF_succ_iff {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ} {f : Par → E → F} :
    JointCF P U (k + 1) f ↔
      ContinuousOn (fun q : Par × E => f q.1 q.2) (P ×ˢ U) ∧
      (∀ μ ∈ P, ∀ x ∈ U, DifferentiableAt ℝ (f μ) x) ∧
      JointCF P U k (fun μ x => fderiv ℝ (f μ) x) := by
  constructor
  · intro hf
    refine ⟨hf.continuousOn,
      fun μ hμ x hx => (hf.1 μ hμ |>.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num),
      ⟨fun μ hμ x hx => ((hf.1 μ hμ |>.contDiffAt (hU.mem_nhds hx)).fderiv_right
          (by norm_cast)).contDiffWithinAt,
       fun i hi => ?_⟩⟩
    have heq : (fun q : Par × E => iteratedFDeriv ℝ i (fderiv ℝ (f q.1)) q.2) =
        fun q => (continuousMultilinearCurryRightEquiv' ℝ i E F) (iteratedFDeriv ℝ (i + 1) (f q.1) q.2) := by
      funext q
      have h1 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := f q.1) (n := i) (x := q.2)
      exact ((LinearIsometryEquiv.eq_symm_apply _).mp h1).symm
    rw [heq]
    exact (continuousMultilinearCurryRightEquiv' ℝ i E F).continuous.comp_continuousOn
      (hf.2 (i + 1) (Nat.succ_le_succ hi))
  · rintro ⟨hc, hdiff, hfd⟩
    refine ⟨fun μ hμ x hx => ?_, fun i hi => ?_⟩
    · refine ((contDiffAt_succ_iff_hasFDerivAt (n := k)).mpr
        ⟨fderiv ℝ (f μ), ⟨U, hU.mem_nhds hx, fun y hy => (hdiff μ hμ y hy).hasFDerivAt⟩,
          (hfd.1 μ hμ).contDiffAt (hU.mem_nhds hx)⟩).contDiffWithinAt
    · cases i with
      | zero => exact (JointCF.zero_iff.mpr hc).2 0 le_rfl
      | succ i =>
        have heq : (fun q : Par × E => iteratedFDeriv ℝ (i + 1) (f q.1) q.2) =
            fun q => (continuousMultilinearCurryRightEquiv' ℝ i E F).symm
              (iteratedFDeriv ℝ i (fderiv ℝ (f q.1)) q.2) := by
          funext q
          exact iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := f q.1) (n := i) (x := q.2)
        rw [heq]
        exact (continuousMultilinearCurryRightEquiv' ℝ i E F).symm.continuous.comp_continuousOn
          (hfd.2 i (Nat.le_of_succ_le_succ hi))

lemma JointCF.fderivMap {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ} {f : Par → E → F}
    (hf : JointCF P U (k + 1) f) : JointCF P U k (fun μ x => fderiv ℝ (f μ) x) :=
  ((JointCF_succ_iff hU).mp hf).2.2

/-- A `μ`-independent `ContDiffOn ℝ k` function is `JointCF`. -/
lemma JointCF.of_contDiffOn {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ} {g : E → F}
    (hg : ContDiffOn ℝ k g U) : JointCF P U k (fun _ x => g x) := by
  refine ⟨fun _ _ => hg, fun i hi => ?_⟩
  have hc : ContinuousOn (iteratedFDeriv ℝ i g) U := by
    have h1 := hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi) hU.uniqueDiffOn
    exact h1.congr fun x hx => (iteratedFDerivWithin_of_isOpen i hU hx).symm
  exact hc.comp continuousOn_snd (fun q hq => hq.2)

/-- A `μ`-only continuous function is `JointCF` of every order `k`. -/
lemma JointCF.const {P : Set Par} {U : Set E} (hU : IsOpen U) (k : ℕ) {c : Par → F}
    (hc : ContinuousOn c P) : JointCF P U k (fun μ _ => c μ) := by
  induction k with
  | zero => exact JointCF.zero_iff.mpr (hc.comp continuousOn_fst (fun q hq => hq.1))
  | succ k ih =>
    rw [JointCF_succ_iff hU]
    refine ⟨hc.comp continuousOn_fst (fun q hq => hq.1),
      fun _ _ _ _ => differentiableAt_const _, ?_⟩
    have h0 : JointCF P U k (fun _ _ => (0 : E →L[ℝ] F)) :=
      JointCF.of_contDiffOn hU contDiffOn_const
    exact h0.congr hU fun μ _ x _ => fderiv_const_apply (c μ)

lemma JointCF.id {P : Set Par} {U : Set E} (hU : IsOpen U) (k : ℕ) :
    JointCF P U k (fun _ (x : E) => x) :=
  JointCF.of_contDiffOn hU contDiffOn_id

lemma JointCF.fst {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {P : Set Par} {U : Set (E₁ × E₂)} (hU : IsOpen U) (k : ℕ) :
    JointCF P U k (fun _ (x : E₁ × E₂) => x.1) :=
  JointCF.of_contDiffOn hU contDiff_fst.contDiffOn

lemma JointCF.snd {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {P : Set Par} {U : Set (E₁ × E₂)} (hU : IsOpen U) (k : ℕ) :
    JointCF P U k (fun _ (x : E₁ × E₂) => x.2) :=
  JointCF.of_contDiffOn hU contDiff_snd.contDiffOn

/-- Post-composition by a fixed continuous linear map preserves `JointCF`. -/
lemma JointCF.clm_apply {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ}
    (L : F →L[ℝ] G) {f : Par → E → F} (hf : JointCF P U k f) :
    JointCF P U k (fun μ x => L (f μ x)) := by
  induction k generalizing F G with
  | zero => exact JointCF.zero_iff.mpr (L.continuous.comp_continuousOn hf.continuousOn)
  | succ k ih =>
    rw [JointCF_succ_iff hU] at hf ⊢
    refine ⟨L.continuous.comp_continuousOn hf.1,
      fun μ hμ x hx => L.differentiableAt.comp x (hf.2.1 μ hμ x hx), ?_⟩
    let post : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] G) := ContinuousLinearMap.compL ℝ E F G L
    exact (ih post hf.2.2).congr hU fun μ hμ x hx =>
      ((L.hasFDerivAt.comp x (hf.2.1 μ hμ x hx).hasFDerivAt).fderiv : _)

/-- Addition preserves `JointCF`. -/
lemma JointCF.add {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ} {f g : Par → E → F}
    (hf : JointCF P U k f) (hg : JointCF P U k g) :
    JointCF P U k (fun μ x => f μ x + g μ x) := by
  induction k generalizing F with
  | zero => exact JointCF.zero_iff.mpr (hf.continuousOn.add hg.continuousOn)
  | succ k ih =>
    rw [JointCF_succ_iff hU] at hf hg ⊢
    refine ⟨hf.1.add hg.1, fun μ hμ x hx => (hf.2.1 μ hμ x hx).add (hg.2.1 μ hμ x hx), ?_⟩
    exact (ih hf.2.2 hg.2.2).congr hU fun μ hμ x hx =>
      (((hf.2.1 μ hμ x hx).hasFDerivAt.add (hg.2.1 μ hμ x hx).hasFDerivAt).fderiv : _)

/-- Negation preserves `JointCF`. -/
lemma JointCF.neg {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ} {f : Par → E → F}
    (hf : JointCF P U k f) : JointCF P U k (fun μ x => -f μ x) :=
  (hf.clm_apply hU (-ContinuousLinearMap.id ℝ F)).congr hU fun _ _ _ _ => by simp

/-- Subtraction preserves `JointCF`. -/
lemma JointCF.sub {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ} {f g : Par → E → F}
    (hf : JointCF P U k f) (hg : JointCF P U k g) :
    JointCF P U k (fun μ x => f μ x - g μ x) :=
  (hf.add hU (hg.neg hU)).congr hU fun _ _ _ _ => sub_eq_add_neg _ _

/-- Pairing preserves `JointCF`. -/
lemma JointCF.prodMk {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ}
    {f : Par → E → F} {g : Par → E → G}
    (hf : JointCF P U k f) (hg : JointCF P U k g) :
    JointCF P U k (fun μ x => (f μ x, g μ x)) := by
  have h1 := hf.clm_apply hU (ContinuousLinearMap.inl ℝ F G)
  have h2 := hg.clm_apply hU (ContinuousLinearMap.inr ℝ F G)
  exact (h1.add hU h2).congr hU fun _ _ _ _ => by ext <;> simp

/-- Continuous bilinear combination preserves `JointCF`. -/
lemma JointCF.bilinear {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ}
    {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] G) {f : Par → E → F₁} {g : Par → E → F₂}
    (hf : JointCF P U k f) (hg : JointCF P U k g) :
    JointCF P U k (fun μ x => B (f μ x) (g μ x)) := by
  induction k generalizing F₁ F₂ G with
  | zero =>
    exact JointCF.zero_iff.mpr (B.isBoundedBilinearMap.continuous.comp_continuousOn
      (hf.continuousOn.prodMk hg.continuousOn))
  | succ k ih =>
    rw [JointCF_succ_iff hU] at hf hg ⊢
    refine ⟨B.isBoundedBilinearMap.continuous.comp_continuousOn (hf.1.prodMk hg.1),
      fun μ hμ x hx => by
        have hd := (B.isBoundedBilinearMap.hasFDerivAt (f μ x, g μ x)).comp x
          ((hf.2.1 μ hμ x hx).hasFDerivAt.prodMk (hg.2.1 μ hμ x hx).hasFDerivAt)
        exact hd.differentiableAt, ?_⟩
    -- `fderiv (B (f x) (g x)) = (B.flip (g x)).comp (fderiv f x) + (B (f x)).comp (fderiv g x)`
    let L1 : F₂ →L[ℝ] (E →L[ℝ] F₁) →L[ℝ] (E →L[ℝ] G) :=
      (ContinuousLinearMap.compL ℝ E F₁ G).comp B.flip
    let L2 : F₁ →L[ℝ] (E →L[ℝ] F₂) →L[ℝ] (E →L[ℝ] G) :=
      (ContinuousLinearMap.compL ℝ E F₂ G).comp B
    have h1 : JointCF P U k (fun μ x => L1 (g μ x) (fderiv ℝ (f μ) x)) :=
      ih L1 ((JointCF_succ_iff hU).mpr hg |>.of_le (Nat.le_succ k)) hf.2.2
    have h2 : JointCF P U k (fun μ x => L2 (f μ x) (fderiv ℝ (g μ) x)) :=
      ih L2 ((JointCF_succ_iff hU).mpr hf |>.of_le (Nat.le_succ k)) hg.2.2
    refine (h1.add hU h2).congr hU fun μ hμ x hx => ?_
    have hd : HasFDerivAt (fun z => B (f μ z) (g μ z))
        ((B.isBoundedBilinearMap.deriv (f μ x, g μ x)).comp
          ((fderiv ℝ (f μ) x).prod (fderiv ℝ (g μ) x))) x := by
      simpa only [Function.comp_def] using (B.isBoundedBilinearMap.hasFDerivAt (f μ x, g μ x)).comp x
        ((hf.2.1 μ hμ x hx).hasFDerivAt.prodMk (hg.2.1 μ hμ x hx).hasFDerivAt)
    rw [hd.fderiv]
    ext v
    simp [L1, L2, add_comm]

lemma JointCF.mul {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ} {f g : Par → E → ℝ}
    (hf : JointCF P U k f) (hg : JointCF P U k g) :
    JointCF P U k (fun μ x => f μ x * g μ x) :=
  hf.bilinear hU (ContinuousLinearMap.mul ℝ ℝ) hg

lemma JointCF.smul {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ}
    {c : Par → E → ℝ} {f : Par → E → F}
    (hc : JointCF P U k c) (hf : JointCF P U k f) :
    JointCF P U k (fun μ x => c μ x • f μ x) :=
  hc.bilinear hU (ContinuousLinearMap.lsmul ℝ ℝ) hf

lemma JointCF.clm_comp {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ}
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {A : Par → E → (F →L[ℝ] G)} {B : Par → E → (E' →L[ℝ] F)}
    (hA : JointCF P U k A) (hB : JointCF P U k B) :
    JointCF P U k (fun μ x => (A μ x).comp (B μ x)) :=
  hA.bilinear hU (ContinuousLinearMap.compL ℝ E' F G) hB

lemma JointCF.pow {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ} {f : Par → E → ℝ}
    (hf : JointCF P U k f) : ∀ n : ℕ, JointCF P U k (fun μ x => f μ x ^ n)
  | 0 => (JointCF.of_contDiffOn hU (contDiffOn_const (c := (1 : ℝ)))).congr hU fun μ _ x _ => pow_zero (f μ x)
  | n + 1 => ((hf.pow hU n).mul hU hf).congr hU fun μ _ x _ => pow_succ (f μ x) n

/-- Composition of `JointCF` maps preserves `JointCF`. -/
lemma JointCF.comp {P : Set Par} {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V) {k : ℕ}
    {g : Par → F → G} {f : Par → E → F}
    (hg : JointCF P V k g) (hf : JointCF P U k f)
    (hmaps : ∀ μ ∈ P, ∀ x ∈ U, f μ x ∈ V) :
    JointCF P U k (fun μ x => g μ (f μ x)) := by
  induction k generalizing G with
  | zero =>
    exact JointCF.zero_iff.mpr (hg.continuousOn.comp (continuousOn_fst.prodMk hf.continuousOn)
      (fun q hq => ⟨hq.1, hmaps q.1 hq.1 q.2 hq.2⟩))
  | succ k ih =>
    have hf_k : JointCF P U k f := hf.of_le (Nat.le_succ k)
    rw [JointCF_succ_iff hU] at hf ⊢
    rw [JointCF_succ_iff hV] at hg
    refine ⟨hg.1.comp (continuousOn_fst.prodMk hf.1) (fun q hq => ⟨hq.1, hmaps q.1 hq.1 q.2 hq.2⟩),
      fun μ hμ x hx => (hg.2.1 μ hμ (f μ x) (hmaps μ hμ x hx)).comp x (hf.2.1 μ hμ x hx), ?_⟩
    have hcomp_fd : JointCF P U k (fun μ x => fderiv ℝ (g μ) (f μ x)) := ih hg.2.2 hf_k
    exact (hcomp_fd.clm_comp hU hf.2.2).congr hU fun μ hμ x hx =>
      ((hg.2.1 μ hμ (f μ x) (hmaps μ hμ x hx)).hasFDerivAt.comp x (hf.2.1 μ hμ x hx).hasFDerivAt).fderiv

/-- Composition with a `μ`-independent `ContDiffOn ℝ k` map preserves `JointCF`. -/
lemma JointCF.comp_fixed {P : Set Par} {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V) {k : ℕ}
    {g : F → G} {f : Par → E → F}
    (hg : ContDiffOn ℝ k g V) (hf : JointCF P U k f)
    (hmaps : ∀ μ ∈ P, ∀ x ∈ U, f μ x ∈ V) :
    JointCF P U k (fun μ x => g (f μ x)) :=
  (JointCF.of_contDiffOn hV hg).comp hU hV hf hmaps

lemma JointCF.inv {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ} {f : Par → E → ℝ}
    (hf : JointCF P U k f) (hne : ∀ μ ∈ P, ∀ x ∈ U, f μ x ≠ 0) :
    JointCF P U k (fun μ x => (f μ x)⁻¹) :=
  hf.comp_fixed hU isOpen_compl_singleton (contDiffOn_inv (𝕜 := ℝ) (n := k)) hne

lemma JointCF.div {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ} {f g : Par → E → ℝ}
    (hf : JointCF P U k f) (hg : JointCF P U k g) (hne : ∀ μ ∈ P, ∀ x ∈ U, g μ x ≠ 0) :
    JointCF P U k (fun μ x => f μ x / g μ x) :=
  (hf.mul hU (hg.inv hU hne)).congr hU fun _ _ _ _ => div_eq_mul_inv _ _

lemma JointCF.sqrt {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ} {f : Par → E → ℝ}
    (hf : JointCF P U k f) (hpos : ∀ μ ∈ P, ∀ x ∈ U, 0 < f μ x) :
    JointCF P U k (fun μ x => Real.sqrt (f μ x)) :=
  hf.comp_fixed hU isOpen_Ioi
    (fun _ hy => (Real.contDiffAt_sqrt (ne_of_gt hy)).contDiffWithinAt) hpos

lemma JointCF.rpow_const {P : Set Par} {U : Set E} (hU : IsOpen U) {k : ℕ} {f : Par → E → ℝ}
    (hf : JointCF P U k f) (p : ℝ) (hpos : ∀ μ ∈ P, ∀ x ∈ U, 0 < f μ x) :
    JointCF P U k (fun μ x => f μ x ^ p) :=
  hf.comp_fixed hU isOpen_Ioi
    (fun _ hy => (Real.contDiffAt_rpow_const_of_ne (p := p) (ne_of_gt hy)).contDiffWithinAt) hpos

/-! ### Parametric interval integral for `JointCF` -/

/-- Joint continuity of `q ↦ ∫ s in a..b, F (q, s)` on `S` when `F` is continuous on `S ×ˢ Icc a b`. -/
lemma continuousOn_parametric_intervalIntegral_gen {α F : Type*} [TopologicalSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Set α} {a b : ℝ} (hab : a ≤ b) {f : α × ℝ → F}
    (hf : ContinuousOn f (S ×ˢ Icc a b)) :
    ContinuousOn (fun q => ∫ s in a..b, f (q, s)) S := by
  rw [continuousOn_iff_continuous_domRestrict] at hf ⊢
  let g : S → ℝ → F := fun q s => f (q.1, max a (min s b))
  have hg : Continuous (Function.uncurry g) := by
    have hclamp : Continuous (fun p : S × ℝ => ((p.1.1, max a (min p.2 b)) : α × ℝ)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.max (continuous_snd.min continuous_const))
    have hmem : ∀ p : S × ℝ, (p.1.1, max a (min p.2 b)) ∈ S ×ˢ Icc a b := fun p =>
      ⟨p.1.2, le_max_left _ _, max_le hab (min_le_right _ _)⟩
    exact hf.comp (hclamp.codRestrict hmem)
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg a b
  refine hc.congr fun q => intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hab] at hs
  dsimp only [g]
  rw [min_eq_left hs.2, max_eq_right hs.1]

/-- Parametric interval integral preserves `JointCF` on open `U ×ˢ V` (`Icc a b ⊆ V`). -/
lemma JointCF.parametric_intervalIntegral [ProperSpace E] [CompleteSpace F]
    {P : Set Par} {U : Set E} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ V) {k : ℕ}
    {f : Par → (E × ℝ) → F} (hf : JointCF P (U ×ˢ V) k f) :
    JointCF P U k (fun μ x => ∫ s in a..b, f μ (x, s)) := by
  induction k generalizing F with
  | zero =>
    have hc : ContinuousOn (fun q : (Par × E) × ℝ => f q.1.1 (q.1.2, q.2)) ((P ×ˢ U) ×ˢ Icc a b) :=
      hf.continuousOn.comp
        ((continuousOn_fst.comp (continuousOn_fst (s := (P ×ˢ U) ×ˢ Icc a b)) (fun _ h => h.1)).prodMk
          ((continuousOn_snd.comp (continuousOn_fst (s := (P ×ˢ U) ×ˢ Icc a b)) (fun _ h => h.1)).prodMk continuousOn_snd))
        (fun q hq => ⟨hq.1.1, hq.1.2, hI hq.2⟩)
    exact JointCF.zero_iff.mpr (continuousOn_parametric_intervalIntegral_gen hab hc)
  | succ k ih =>
    have hUV : IsOpen (U ×ˢ V) := hU.prod hV
    have hf_0 := hf.continuousOn
    have hfd := hf.fderivMap hUV
    let inl : E →L[ℝ] (E × ℝ) := ContinuousLinearMap.inl ℝ E ℝ
    let post : ((E × ℝ) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
      (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip inl
    have hfx : JointCF P (U ×ˢ V) k (fun μ q => post (fderiv ℝ (f μ) q)) := hfd.clm_apply hUV post
    have hdiff_int : ∀ μ ∈ P, ∀ x ∈ U,
        HasFDerivAt (fun y => ∫ s in a..b, f μ (y, s))
          (∫ s in a..b, post (fderiv ℝ (f μ) (x, s))) x := by
      intro μ hμ x hx
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU x hx
      have hcb_sub : Metric.closedBall x (r / 2) ⊆ U :=
        (Metric.closedBall_subset_ball (by linarith)).trans hball
      have hcb_comp : IsCompact (Metric.closedBall x (r / 2) ×ˢ Icc a b) :=
        (isCompact_closedBall x (r / 2)).prod isCompact_Icc
      have hfx_c : ContinuousOn (fun q : E × ℝ => post (fderiv ℝ (f μ) q)) (Metric.closedBall x (r / 2) ×ˢ Icc a b) :=
        (hfx.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          (fun q hq => ⟨hμ, hcb_sub hq.1, hI hq.2⟩))
      obtain ⟨M, hM⟩ := hcb_comp.exists_bound_of_continuousOn hfx_c
      have hM_nn : 0 ≤ M := by
        rcases eq_or_lt_of_le hab with rfl | _
        · exact (norm_nonneg _).trans (hM (x, a) ⟨Metric.mem_closedBall_self (by positivity), left_mem_Icc.mpr le_rfl⟩)
        · exact (norm_nonneg _).trans (hM (x, a) ⟨Metric.mem_closedBall_self (by positivity), left_mem_Icc.mpr hab⟩)
      have hf_c : ContinuousOn (fun q : E × ℝ => f μ q) (U ×ˢ Icc a b) :=
        hf_0.comp (continuousOn_const.prodMk continuousOn_id) (fun q hq => ⟨hμ, hq.1, hI hq.2⟩)
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (𝕜 := ℝ) (H := E) (E := F) (bound := fun _ => M)
        (F := fun y s => f μ (y, s)) (F' := fun y s => post (fderiv ℝ (f μ) (y, s)))
        (Metric.ball_mem_nhds x (half_pos hr_pos)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Metric.ball_mem_nhds x (half_pos hr_pos)] with y hy
        have hcy : ContinuousOn (fun s => f μ (y, s)) (uIoc a b) :=
          (hf_c.comp (continuousOn_const.prodMk continuousOn_id)
            (fun s hs => ⟨hcb_sub (Metric.ball_subset_closedBall hy), hs⟩)).mono
            (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self)
        exact hcy.aestronglyMeasurable measurableSet_uIoc
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hab]
        exact hf_c.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hx, hs⟩)
      · have hcx : ContinuousOn (fun s => post (fderiv ℝ (f μ) (x, s))) (uIoc a b) :=
          (hfx_c.comp (continuousOn_const.prodMk continuousOn_id)
            (fun s hs => ⟨Metric.mem_closedBall_self (by positivity), hs⟩)).mono
            (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self)
        exact hcx.aestronglyMeasurable measurableSet_uIoc
      · refine ae_of_all _ fun s hs y hy => ?_
        rw [uIoc_of_le hab] at hs
        exact hM (y, s) ⟨Metric.ball_subset_closedBall hy, Ioc_subset_Icc_self hs⟩
      · refine ae_of_all _ fun s hs y hy => ?_
        rw [uIoc_of_le hab] at hs
        have hyU : y ∈ U := hcb_sub (Metric.ball_subset_closedBall hy)
        have hsI : s ∈ Icc a b := Ioc_subset_Icc_self hs
        have hqUV : (y, s) ∈ U ×ˢ V := ⟨hyU, hI hsI⟩
        have hF_d := ((hf.1 μ hμ).contDiffAt (hUV.mem_nhds hqUV)).differentiableAt
          (by norm_num) |>.hasFDerivAt
        have hin : HasFDerivAt (fun z : E => (z, s)) inl y := (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
        exact hF_d.comp y hin
    rw [JointCF_succ_iff hU]
    have hc : ContinuousOn (fun q : (Par × E) × ℝ => f q.1.1 (q.1.2, q.2)) ((P ×ˢ U) ×ˢ Icc a b) :=
      hf_0.comp
        ((continuousOn_fst.comp (continuousOn_fst (s := (P ×ˢ U) ×ˢ Icc a b)) (fun _ h => h.1)).prodMk
          ((continuousOn_snd.comp (continuousOn_fst (s := (P ×ˢ U) ×ˢ Icc a b)) (fun _ h => h.1)).prodMk continuousOn_snd))
        (fun q hq => ⟨hq.1.1, hq.1.2, hI hq.2⟩)
    refine ⟨continuousOn_parametric_intervalIntegral_gen hab hc,
      fun μ hμ x hx => (hdiff_int μ hμ x hx).differentiableAt, ?_⟩
    exact (ih hfx).congr hU fun μ hμ x hx => (hdiff_int μ hμ x hx).fderiv

/-! ### 1D Implicit Function Theorem for `JointCF` -/

/-- If `F μ : E × ℝ → ℝ` is `JointCF P (U ×ˢ V) k` (`1 ≤ k`), `y : Par → E → ℝ` is jointly
continuous on `P ×ˢ U`, maps into `V`, solves `F μ (x, y μ x) = 0`, and `∂_2 F μ (x, y μ x) ≠ 0`,
then `y` is `JointCF P U k`. -/
lemma JointCF.implicit_1d [CompleteSpace E]
    {P : Set Par} {U : Set E} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    {k : ℕ} (hk : 1 ≤ k) {F : Par → (E × ℝ) → ℝ} {y : Par → E → ℝ}
    (hF : JointCF P (U ×ˢ V) k F)
    (hy_cont : ContinuousOn (fun q : Par × E => y q.1 q.2) (P ×ˢ U))
    (hy_mem : ∀ μ ∈ P, ∀ x ∈ U, y μ x ∈ V)
    (hzero : ∀ μ ∈ P, ∀ x ∈ U, F μ (x, y μ x) = 0)
    (hdy : ∀ μ ∈ P, ∀ x ∈ U, fderiv ℝ (F μ) (x, y μ x) (0, 1) ≠ 0) :
    JointCF P U k y := by
  have hUV : IsOpen (U ×ˢ V) := hU.prod hV
  -- First show `y μ` is `DifferentiableAt` at every `x ∈ U` with exact implicit derivative formula
  let inl : E →L[ℝ] (E × ℝ) := ContinuousLinearMap.inl ℝ E ℝ
  have hy_hasFD : ∀ μ ∈ P, ∀ x ∈ U,
      HasFDerivAt (y μ)
        (-(fderiv ℝ (F μ) (x, y μ x) (0, 1))⁻¹ • (fderiv ℝ (F μ) (x, y μ x)).comp inl) x := by
    intro μ hμ x hx
    have hF_cd : ContDiffAt ℝ 1 (F μ) (x, y μ x) :=
      ((hF.1 μ hμ).of_le (by exact_mod_cast hk)).contDiffAt (hUV.mem_nhds ⟨hx, hy_mem μ hμ x hx⟩)
    -- Apply Mathlib's `ContDiffAt.contDiffAt_implicitFunction` to `g(p) = (p.1, F μ p)`
    let g : E × ℝ → E × ℝ := fun p => (p.1, F μ p)
    have hg_cd : ContDiffAt ℝ 1 g (x, y μ x) := contDiffAt_fst.prodMk hF_cd
    let A : E × ℝ →L[ℝ] E × ℝ :=
      (ContinuousLinearMap.fst ℝ E ℝ).prod (fderiv ℝ (F μ) (x, y μ x))
    have hg_fd : HasFDerivAt g A (x, y μ x) :=
      (hasFDerivAt_fst (𝕜 := ℝ)).prodMk (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
    have hg_sfd : HasStrictFDerivAt g A (x, y μ x) := hg_cd.hasStrictFDerivAt hg_fd one_ne_zero
    let c : ℝ := fderiv ℝ (F μ) (x, y μ x) (0, 1)
    have hc : c ≠ 0 := hdy μ hμ x hx
    let Ainv : E × ℝ →L[ℝ] E × ℝ :=
      (ContinuousLinearMap.fst ℝ E ℝ).prod
        (c⁻¹ • (ContinuousLinearMap.snd ℝ E ℝ -
          ((fderiv ℝ (F μ) (x, y μ x)).comp inl).comp (ContinuousLinearMap.fst ℝ E ℝ)))
    have hleft : Function.LeftInverse Ainv A := by
      rintro ⟨v, w⟩
      ext
      · simp [A, Ainv]
      · simp only [A, Ainv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        have hsplit : fderiv ℝ (F μ) (x, y μ x) (v, w) =
            fderiv ℝ (F μ) (x, y μ x) (v, 0) + w * c := by
          have hvw : (v, w) = (v, (0 : ℝ)) + w • ((0 : E), (1 : ℝ)) := by ext <;> simp
          rw [hvw, map_add, map_smul, smul_eq_mul]
        rw [hsplit]
        dsimp only [inl, ContinuousLinearMap.inl_apply]
        field_simp [hc]; ring
    have hright : Function.RightInverse Ainv A := by
      rintro ⟨v, w⟩
      ext
      · simp [A, Ainv]
      · simp only [A, Ainv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        have hsplit : ∀ a : ℝ, fderiv ℝ (F μ) (x, y μ x) (v, a) =
            fderiv ℝ (F μ) (x, y μ x) (v, 0) + a * c := fun a => by
          have hva : (v, a) = (v, (0 : ℝ)) + a • ((0 : E), (1 : ℝ)) := by ext <;> simp
          rw [hva, map_add, map_smul, smul_eq_mul]
        rw [hsplit]
        dsimp only [inl, ContinuousLinearMap.inl_apply]
        field_simp [hc]; ring
    let eA : (E × ℝ) ≃L[ℝ] (E × ℝ) := ContinuousLinearEquiv.equivOfInverse A Ainv hleft hright
    have hg_eA : HasStrictFDerivAt g (eA : E × ℝ →L[ℝ] E × ℝ) (x, y μ x) := hg_sfd
    let φ := hg_eA.localInverse g eA (x, y μ x)
    have hφ_fd : HasFDerivAt φ (eA.symm : E × ℝ →L[ℝ] E × ℝ) (x, 0) := by
      have h0 : g (x, y μ x) = (x, 0) := Prod.ext rfl (hzero μ hμ x hx)
      rw [← h0]
      exact (hg_eA.to_localInverse).hasFDerivAt
    have hy_cont_x : ContinuousAt (y μ) x :=
      (hy_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨hμ, hz⟩)).continuousAt (hU.mem_nhds hx)
    have hev : y μ =ᶠ[𝓝 x] fun z => (φ (z, 0)).2 := by
      have h1 : ∀ᶠ z in 𝓝 x, (z, y μ z) ∈ (hg_eA.toOpenPartialHomeomorph g).source :=
        (continuousAt_id.prodMk hy_cont_x).eventually ((hg_eA.toOpenPartialHomeomorph g).open_source.mem_nhds
          (hg_eA.mem_toOpenPartialHomeomorph_source))
      filter_upwards [hU.mem_nhds hx, h1] with z hz hsrc
      have hgz : g (z, y μ z) = (z, 0) := Prod.ext rfl (hzero μ hμ z hz)
      have hli := (hg_eA.toOpenPartialHomeomorph g).left_inv hsrc
      have hφ_eq : φ (z, 0) = (z, y μ z) := by
        change (hg_eA.toOpenPartialHomeomorph g).symm (z, 0) = (z, y μ z)
        rw [← hgz]; exact hli
      rw [hφ_eq]
    have hcomp : HasFDerivAt (fun z => (φ (z, 0)).2)
        ((ContinuousLinearMap.snd ℝ E ℝ).comp ((eA.symm : E × ℝ →L[ℝ] E × ℝ).comp inl)) x :=
      (hasFDerivAt_snd (𝕜 := ℝ)).comp x (hφ_fd.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const 0 x)))
    refine (hcomp.congr_of_eventuallyEq hev).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul]
    change (Ainv (inl v)).2 = _
    simp [Ainv, c, inl]
  -- Now prove `JointCF P U m y` for all `m ≤ k` by induction on `m`
  suffices ∀ m ≤ k, JointCF P U m y from this k le_rfl
  intro m
  induction m with
  | zero => intro _; exact JointCF.zero_iff.mpr hy_cont
  | succ m ihm =>
    intro hm
    have hym : JointCF P U m y := ihm (Nat.le_of_succ_le hm)
    have hF_m1 : JointCF P (U ×ˢ V) (m + 1) F := hF.of_le hm
    have hF_fd : JointCF P (U ×ˢ V) m (fun μ p => fderiv ℝ (F μ) p) := hF_m1.fderivMap hUV
    have hpair : JointCF P U m (fun μ x => (x, y μ x)) := (JointCF.id hU m).prodMk hU hym
    have hDF_comp : JointCF P U m (fun μ x => fderiv ℝ (F μ) (x, y μ x)) :=
      hF_fd.comp hU hUV hpair fun μ hμ x hx => ⟨hx, hy_mem μ hμ x hx⟩
    let ev01 : ((E × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))
    let post : ((E × ℝ) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip inl
    have hden : JointCF P U m (fun μ x => fderiv ℝ (F μ) (x, y μ x) (0, 1)) :=
      hDF_comp.clm_apply hU ev01
    have hnum : JointCF P U m (fun μ x => (fderiv ℝ (F μ) (x, y μ x)).comp inl) :=
      hDF_comp.clm_apply hU post
    have hfd_y : JointCF P U m (fun μ x => fderiv ℝ (y μ) x) :=
      ((hden.inv hU hdy).neg hU |>.smul hU hnum).congr hU fun μ hμ x hx =>
        (hy_hasFD μ hμ x hx).fderiv
    exact (JointCF_succ_iff hU).mpr ⟨hy_cont, fun μ hμ x hx => (hy_hasFD μ hμ x hx).differentiableAt, hfd_y⟩

/-! ### Uniform `C^k` norm bound on compact subsets -/

/-- On any compact `K' ⊆ P` and compact `Q ⊆ U` with `UniqueDiffOn ℝ Q`, a `JointCF P U k` family
has uniformly bounded `iteratedFDerivWithin` norms for all `i ≤ k`. -/
lemma JointCF.exists_uniform_bound {P K' : Set Par} {U Q : Set E}
    (hU : IsOpen U) (hK' : IsCompact K') (hQ : IsCompact Q) (hP : K' ⊆ P) (hQU : Q ⊆ U)
    (hQu : UniqueDiffOn ℝ Q) {k : ℕ} {f : Par → E → F} (hf : JointCF P U k f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ∈ K', ∀ i ≤ k, ∀ x ∈ Q,
      ‖iteratedFDerivWithin ℝ i (f μ) Q x‖ ≤ C := by
  have hbd : ∀ i : Fin (k + 1), ∃ Ci : ℝ, ∀ q ∈ K' ×ˢ Q,
      ‖iteratedFDeriv ℝ i.val (f q.1) q.2‖ ≤ Ci := fun i =>
    (hK'.prod hQ).exists_bound_of_continuousOn
      ((hf.2 i.val (Nat.lt_succ_iff.mp i.isLt)).mono (Set.prod_mono hP hQU))
  choose C hC using hbd
  refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty C), le_max_left _ _, fun μ hμ i hi x hx => ?_⟩
  have heq : iteratedFDerivWithin ℝ i (f μ) Q x = iteratedFDeriv ℝ i (f μ) x := by
    have h1 := iteratedFDerivWithin_subset hQU hQu hU.uniqueDiffOn ((hf.1 μ (hP hμ)).of_le (by exact_mod_cast hi)) hx
    rw [h1, iteratedFDerivWithin_of_isOpen i hU (hQU hx)]
  rw [heq]
  have hle : ‖iteratedFDeriv ℝ i (f μ) x‖ ≤ C ⟨i, Nat.lt_succ_of_le hi⟩ := hC ⟨i, Nat.lt_succ_of_le hi⟩ (μ, x) ⟨hμ, hx⟩
  exact hle.trans ((Finset.le_sup' C (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (k + 1)))).trans (le_max_right _ _))

end Defs

end FormalResearch.JacobiEigenvectors.TheoremA

end
