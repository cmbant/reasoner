module

public import Mathlib

/-!
# Paper J, Phase III P2a: jointly continuous jet families and implicit bootstrapping

Generic calculus for the `C^4` upgrade of the bulk Weber coordinate (`lem:smo-budget` (b)).
A *jet family* `JetFam S J k φ` records that every `φ p`, `p ∈ S`, is `C^k` on the
uniquely differentiable set `J`, and that all `iteratedDerivWithin j (φ p) J u`, `j ≤ k`, are jointly
continuous in `(p, u) ∈ S × J`.  The class is closed under sums, products, derivatives and
composition with `C^k` functions, and `JetFam.implicit` bootstraps the regularity (and the jet
continuity) of a solution of an implicit equation `Φ(u - s, ρ, y(u)) = A(u)` from order `1` to
order `N` using only the regularity of `Φ` and `A`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology

section Jet

variable {Q : Type*} [TopologicalSpace Q]

/-- A family `φ p : ℝ → ℝ` of `C^k` functions on `J` whose iterated derivatives within `J` up to
order `k` are jointly continuous on `S × J`. -/
def JetFam (S : Set Q) (J : Set ℝ) (k : ℕ) (φ : Q → ℝ → ℝ) : Prop :=
  (∀ p ∈ S, ContDiffOn ℝ k (φ p) J) ∧
  ∀ j ≤ k, ContinuousOn (fun w : Q × ℝ => iteratedDerivWithin j (φ w.1) J w.2) (S ×ˢ J)

variable {S S' : Set Q} {J : Set ℝ} {k : ℕ} {φ ψ : Q → ℝ → ℝ}

lemma JetFam.mono_order {k' : ℕ} (h : JetFam S J k φ) (hk : k' ≤ k) : JetFam S J k' φ :=
  ⟨fun p hp => (h.1 p hp).of_le (by exact_mod_cast hk), fun j hj => h.2 j (hj.trans hk)⟩

lemma JetFam.mono_set (h : JetFam S J k φ) (hS : S' ⊆ S) : JetFam S' J k φ :=
  ⟨fun p hp => h.1 p (hS hp), fun j hj => (h.2 j hj).mono (prod_mono_left hS)⟩

/-- Joint continuity of the family itself. -/
lemma JetFam.cont (h : JetFam S J k φ) :
    ContinuousOn (fun w : Q × ℝ => φ w.1 w.2) (S ×ˢ J) := by
  simpa only [iteratedDerivWithin_zero] using h.2 0 (Nat.zero_le _)

lemma JetFam.congr (h : JetFam S J k φ) (hEq : ∀ p ∈ S, EqOn (φ p) (ψ p) J) : JetFam S J k ψ := by
  refine ⟨fun p hp => (h.1 p hp).congr (hEq p hp).symm, fun j hj => ?_⟩
  refine (h.2 j hj).congr fun w hw => ?_
  exact (iteratedDerivWithin_congr (hEq w.1 hw.1) hw.2).symm

/-- Restriction to a smaller uniquely differentiable set. -/
lemma JetFam.restrict {J' : Set ℝ} (h : JetFam S J k φ) (hJ : UniqueDiffOn ℝ J)
    (hJ' : UniqueDiffOn ℝ J') (hsub : J' ⊆ J) : JetFam S J' k φ := by
  refine ⟨fun p hp => (h.1 p hp).mono hsub, fun j hj => ?_⟩
  refine ((h.2 j hj).mono (prod_mono_right hsub)).congr fun w hw => ?_
  have := iteratedFDerivWithin_subset (𝕜 := ℝ) (n := j) hsub hJ' hJ
    ((h.1 w.1 hw.1).of_le (by exact_mod_cast hj)) hw.2
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, this]

/-- A function with continuous first derivative jets: the inductive step. -/
lemma JetFam.of_deriv (hJ : UniqueDiffOn ℝ J)
    (h0 : ContinuousOn (fun w : Q × ℝ => φ w.1 w.2) (S ×ˢ J))
    (hd : ∀ p ∈ S, DifferentiableOn ℝ (φ p) J)
    (hk : JetFam S J k (fun p => derivWithin (φ p) J)) : JetFam S J (k + 1) φ := by
  refine ⟨fun p hp => ?_, fun j hj => ?_⟩
  · have hsucc : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ∞) + 1 := by simp [Nat.cast_add]
    rw [hsucc, contDiffOn_succ_iff_derivWithin hJ]
    exact ⟨hd p hp, by simp, by exact_mod_cast hk.1 p hp⟩
  · rcases j with _ | j
    · simpa only [iteratedDerivWithin_zero] using h0
    · simp only [iteratedDerivWithin_succ']
      exact hk.2 j (by omega)

lemma JetFam.deriv (hJ : UniqueDiffOn ℝ J) (h : JetFam S J (k + 1) φ) :
    JetFam S J k (fun p => derivWithin (φ p) J) := by
  refine ⟨fun p hp => ?_, fun j hj => ?_⟩
  · have hsucc : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ∞) + 1 := by simp [Nat.cast_add]
    have h1 := h.1 p hp
    rw [hsucc, contDiffOn_succ_iff_derivWithin hJ] at h1
    exact_mod_cast h1.2.2
  · have := h.2 (j + 1) (by omega)
    simpa only [iteratedDerivWithin_succ'] using this

lemma JetFam.differentiableOn (h : JetFam S J (k + 1) φ) {p : Q} (hp : p ∈ S) :
    DifferentiableOn ℝ (φ p) J :=
  (h.1 p hp).differentiableOn (by exact_mod_cast Nat.succ_ne_zero k)

/-- Constants (functions of the parameter only). -/
lemma JetFam.const (hJ : UniqueDiffOn ℝ J) {c : Q → ℝ} (hc : ContinuousOn c S) :
    ∀ k : ℕ, JetFam S J k (fun p _ => c p) := by
  have key : ∀ (k : ℕ) (c : Q → ℝ), ContinuousOn c S → JetFam S J k (fun p _ => c p) := by
    intro k
    induction k with
    | zero =>
      intro c hc
      refine ⟨fun p _ => contDiffOn_const, fun j hj => ?_⟩
      have : j = 0 := by omega
      subst this
      have hcc : ContinuousOn (fun w : Q × ℝ => c w.1) (S ×ˢ J) :=
        hc.comp continuousOn_fst (fun (w : Q × ℝ) (hw : w ∈ S ×ˢ J) => hw.1)
      simpa only [iteratedDerivWithin_zero] using hcc
    | succ k ih =>
      intro c hc
      refine JetFam.of_deriv hJ ?_ (fun p _ => differentiableOn_const _) ?_
      · exact hc.comp continuousOn_fst (fun (w : Q × ℝ) (hw : w ∈ S ×ˢ J) => hw.1)
      · refine (ih (fun _ => 0) continuousOn_const).congr fun p _ u hu => ?_
        exact ((hasDerivWithinAt_const u J (c p)).derivWithin (hJ u hu)).symm
  exact fun k => key k c hc

lemma JetFam.id (hJ : UniqueDiffOn ℝ J) : ∀ k : ℕ, JetFam S J k (fun _ u => u) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun p _ => contDiffOn_id, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this
    simpa only [iteratedDerivWithin_zero] using continuousOn_snd
  | succ k ih =>
    refine JetFam.of_deriv hJ continuousOn_snd (fun p _ => differentiableOn_id) ?_
    refine (JetFam.const hJ (c := fun _ => (1 : ℝ)) continuousOn_const k).congr fun p _ u hu => ?_
    exact ((hasDerivWithinAt_id u J).derivWithin (hJ u hu)).symm

lemma JetFam.add (hJ : UniqueDiffOn ℝ J) (hφ : JetFam S J k φ) (hψ : JetFam S J k ψ) :
    JetFam S J k (fun p u => φ p u + ψ p u) := by
  refine ⟨fun p hp => (hφ.1 p hp).add (hψ.1 p hp), fun j hj => ?_⟩
  refine ((hφ.2 j hj).add (hψ.2 j hj)).congr fun w hw => ?_
  have hle : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hj
  exact iteratedDerivWithin_fun_add hw.2 hJ ((hφ.1 w.1 hw.1).contDiffWithinAt hw.2 |>.of_le hle)
    ((hψ.1 w.1 hw.1).contDiffWithinAt hw.2 |>.of_le hle)

lemma JetFam.neg (hφ : JetFam S J k φ) :
    JetFam S J k (fun p u => - φ p u) := by
  refine ⟨fun p hp => (hφ.1 p hp).neg, fun j hj => ?_⟩
  refine (hφ.2 j hj).neg.congr fun w hw => ?_
  exact iteratedDerivWithin_fun_neg (n := j) (f := φ w.1) (s := J) (x := w.2)

lemma JetFam.sub (hJ : UniqueDiffOn ℝ J) (hφ : JetFam S J k φ) (hψ : JetFam S J k ψ) :
    JetFam S J k (fun p u => φ p u - ψ p u) := by
  refine (hφ.add hJ hψ.neg).congr fun p _ u _ => ?_
  simp [sub_eq_add_neg]

lemma JetFam.mul (hJ : UniqueDiffOn ℝ J) :
    ∀ (k : ℕ) {φ ψ : Q → ℝ → ℝ}, JetFam S J k φ → JetFam S J k ψ →
      JetFam S J k (fun p u => φ p u * ψ p u) := by
  intro k
  induction k with
  | zero =>
    intro φ ψ hφ hψ
    refine ⟨fun p hp => (hφ.1 p hp).mul (hψ.1 p hp), fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this
    have hm : ContinuousOn (fun w : Q × ℝ => φ w.1 w.2 * ψ w.1 w.2) (S ×ˢ J) :=
      ContinuousOn.mul hφ.cont hψ.cont
    simpa only [iteratedDerivWithin_zero] using hm
  | succ k ih =>
    intro φ ψ hφ hψ
    have hm : ContinuousOn (fun w : Q × ℝ => φ w.1 w.2 * ψ w.1 w.2) (S ×ˢ J) :=
      ContinuousOn.mul hφ.cont hψ.cont
    refine JetFam.of_deriv hJ hm (fun p hp => (hφ.differentiableOn hp).mul
      (hψ.differentiableOn hp)) ?_
    have h1 := ih (hφ.deriv hJ) (hψ.mono_order (Nat.le_succ k))
    have h2 := ih (hφ.mono_order (Nat.le_succ k)) (hψ.deriv hJ)
    refine (h1.add hJ h2).congr fun p hp u hu => ?_
    exact ((((hφ.differentiableOn hp) u hu).hasDerivWithinAt.mul
      ((hψ.differentiableOn hp) u hu).hasDerivWithinAt).derivWithin (hJ u hu)).symm

/-- Composition with a `C^k` function of finitely many jet families. -/
lemma JetFam.comp (hJ : UniqueDiffOn ℝ J) :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] {Θ : (ι → ℝ) → ℝ} {W : Set (ι → ℝ)}, IsOpen W →
      ContDiffOn ℝ k Θ W → ∀ {φ : ι → Q → ℝ → ℝ}, (∀ i, JetFam S J k (φ i)) →
      (∀ p ∈ S, ∀ u ∈ J, (fun i => φ i p u) ∈ W) →
      JetFam S J k (fun p u => Θ (fun i => φ i p u)) := by
  intro k
  induction k with
  | zero =>
    intro ι _ Θ W hW hΘ φ hφ hmem
    have hcont : ContinuousOn (fun w : Q × ℝ => fun i => φ i w.1 w.2) (S ×ˢ J) :=
      continuousOn_pi.mpr fun i => (hφ i).cont
    have hcomp : ContinuousOn (fun w : Q × ℝ => Θ (fun i => φ i w.1 w.2)) (S ×ˢ J) :=
      (contDiffOn_zero.mp hΘ).comp hcont (fun w hw => hmem w.1 hw.1 w.2 hw.2)
    refine ⟨fun p hp => ?_, fun j hj => ?_⟩
    · have hc : ContinuousOn (fun u => Θ (fun i => φ i p u)) J :=
        (contDiffOn_zero.mp hΘ).comp (continuousOn_pi.mpr fun i => ((hφ i).1 p hp).continuousOn)
          (fun u hu => hmem p hp u hu)
      exact contDiffOn_zero.mpr hc
    · have : j = 0 := by omega
      subst this
      simpa only [iteratedDerivWithin_zero] using hcomp
  | succ k ih =>
    intro ι _ Θ W hW hΘ φ hφ hmem
    have hΘk : ContDiffOn ℝ k Θ W := hΘ.of_le (by exact_mod_cast Nat.le_succ k)
    have h0 := ih hW hΘk (fun i => (hφ i).mono_order (Nat.le_succ k)) hmem
    have hder : ∀ p ∈ S, ∀ u ∈ J, HasDerivWithinAt (fun u => Θ (fun i => φ i p u))
        (fderiv ℝ Θ (fun i => φ i p u) (fun i => derivWithin (φ i p) J u)) J u := by
      intro p hp u hu
      have hdΘ : DifferentiableAt ℝ Θ (fun i => φ i p u) :=
        (hΘ.contDiffAt (hW.mem_nhds (hmem p hp u hu))).differentiableAt (by simp)
      have hv : HasDerivWithinAt (fun u => fun i => φ i p u) (fun i => derivWithin (φ i p) J u) J u :=
        hasDerivWithinAt_pi.mpr fun i => (((hφ i).differentiableOn hp) u hu).hasDerivWithinAt
      exact hdΘ.hasFDerivAt.comp_hasDerivWithinAt u hv
    refine JetFam.of_deriv hJ h0.cont (fun p hp u hu => (hder p hp u hu).differentiableWithinAt) ?_
    -- the derivative as a composition of `Θ₁ = fderiv Θ (z ∘ inl) (z ∘ inr)`
    let L1 : (ι ⊕ ι → ℝ) →L[ℝ] (ι → ℝ) :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i)
    let L2 : (ι ⊕ ι → ℝ) →L[ℝ] (ι → ℝ) :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inr i)
    let Θ₁ : (ι ⊕ ι → ℝ) → ℝ := fun z => fderiv ℝ Θ (L1 z) (L2 z)
    let W₁ : Set (ι ⊕ ι → ℝ) := L1 ⁻¹' W
    have hW₁ : IsOpen W₁ := hW.preimage L1.continuous
    have hfd : ContDiffOn ℝ k (fderiv ℝ Θ) W := hΘ.fderiv_of_isOpen hW (by exact_mod_cast le_rfl)
    have hΘ₁ : ContDiffOn ℝ k Θ₁ W₁ :=
      (hfd.comp L1.contDiff.contDiffOn (fun z hz => hz)).clm_apply L2.contDiff.contDiffOn
    let ψ : ι ⊕ ι → Q → ℝ → ℝ := Sum.elim φ (fun i p => derivWithin (φ i p) J)
    have hψ : ∀ x, JetFam S J k (ψ x) := by
      intro x
      rcases x with i | i
      · exact (hφ i).mono_order (Nat.le_succ k)
      · exact (hφ i).deriv hJ
    have hmem₁ : ∀ p ∈ S, ∀ u ∈ J, (fun x => ψ x p u) ∈ W₁ := fun p hp u hu => hmem p hp u hu
    have hres := ih hW₁ hΘ₁ hψ hmem₁
    refine hres.congr fun p hp u hu => ?_
    exact ((hder p hp u hu).derivWithin (hJ u hu)).symm


/-- **Implicit bootstrapping.**  Let `y p` solve `Φ (u - s p, ρ p, y p u) = A p u` on `J` with
`∂_y Φ ≠ 0`, where `Φ` is `C^{N+1}` on an open set `W`, `A` is a jet family of order `N`, and `y`
is already `C^1` and jointly continuous.  Then `y` is a jet family of order `N`. -/
lemma JetFam.implicit (hJ : UniqueDiffOn ℝ J) {N : ℕ} {Φ : (Fin 3 → ℝ) → ℝ}
    {W : Set (Fin 3 → ℝ)} (hW : IsOpen W) (hΦ : ContDiffOn ℝ (N + 1 : ℕ) Φ W) {s ρ : Q → ℝ}
    (hs : ContinuousOn s S) (hρ : ContinuousOn ρ S) {A y : Q → ℝ → ℝ}
    (hA : JetFam S J N A) (hy1 : ∀ p ∈ S, ContDiffOn ℝ 1 (y p) J) (hy0 : JetFam S J 0 y)
    (hmem : ∀ p ∈ S, ∀ u ∈ J, ![u - s p, ρ p, y p u] ∈ W)
    (heq : ∀ p ∈ S, ∀ u ∈ J, Φ ![u - s p, ρ p, y p u] = A p u)
    (hne : ∀ p ∈ S, ∀ u ∈ J, fderiv ℝ Φ ![u - s p, ρ p, y p u] (Pi.single 2 1) ≠ 0) :
    JetFam S J N y := by
  have hdy : ∀ p ∈ S, DifferentiableOn ℝ (y p) J := fun p hp =>
    (hy1 p hp).differentiableOn one_ne_zero
  -- derivative identity
  have hderiv : ∀ p ∈ S, ∀ u ∈ J, derivWithin (y p) J u =
      (derivWithin (A p) J u - fderiv ℝ Φ ![u - s p, ρ p, y p u] (Pi.single 0 1)) /
        fderiv ℝ Φ ![u - s p, ρ p, y p u] (Pi.single 2 1) := by
    intro p hp u hu
    have hdΦ : DifferentiableAt ℝ Φ ![u - s p, ρ p, y p u] :=
      (hΦ.contDiffAt (hW.mem_nhds (hmem p hp u hu))).differentiableAt (by simp)
    have hv : HasDerivWithinAt (fun u => ![u - s p, ρ p, y p u])
        ![1, 0, derivWithin (y p) J u] J u := by
      rw [hasDerivWithinAt_pi]
      intro i
      fin_cases i
      · exact (hasDerivWithinAt_id u J).sub_const (s p)
      · exact hasDerivWithinAt_const u J (ρ p)
      · exact ((hdy p hp) u hu).hasDerivWithinAt
    have hc := hdΦ.hasFDerivAt.comp_hasDerivWithinAt u hv
    have hA' : HasDerivWithinAt (A p) (fderiv ℝ Φ ![u - s p, ρ p, y p u] ![1, 0, derivWithin (y p) J u]) J u :=
      hc.congr (fun v hv' => (heq p hp v hv').symm) (heq p hp u hu).symm
    have hsplit : (![1, 0, derivWithin (y p) J u] : Fin 3 → ℝ) =
        Pi.single 0 1 + derivWithin (y p) J u • (Pi.single 2 1 : Fin 3 → ℝ) := by
      ext i; fin_cases i <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul] at hA'
    have hAd := hA'.derivWithin (hJ u hu)
    have hne' := hne p hp u hu
    rw [eq_div_iff hne', hAd]; ring
  have key : ∀ k ≤ N, JetFam S J k y := by
    intro k
    induction k with
    | zero => intro _; exact hy0
    | succ k ih =>
      intro hk
      have hyk := ih (by omega)
      refine JetFam.of_deriv hJ hy0.cont hdy ?_
      -- composition data
      let ι3 : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
        ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castSucc i)
      let Ψ : (Fin 4 → ℝ) → ℝ := fun z =>
        (z 3 - fderiv ℝ Φ (ι3 z) (Pi.single 0 1)) / fderiv ℝ Φ (ι3 z) (Pi.single 2 1)
      let g2 : (Fin 4 → ℝ) → ℝ := fun z => fderiv ℝ Φ (ι3 z) (Pi.single 2 1)
      let T : Set (Fin 4 → ℝ) := ι3 ⁻¹' W
      have hT : IsOpen T := hW.preimage ι3.continuous
      have hfd : ContDiffOn ℝ k (fderiv ℝ Φ) W :=
        hΦ.fderiv_of_isOpen hW (by exact_mod_cast (by omega : k + 1 ≤ N + 1))
      have hfdT : ∀ v : Fin 3 → ℝ, ContDiffOn ℝ k (fun z : Fin 4 → ℝ => fderiv ℝ Φ (ι3 z) v) T :=
        fun v => (hfd.comp ι3.contDiff.contDiffOn (fun z hz => hz)).clm_apply contDiffOn_const
      let W4 : Set (Fin 4 → ℝ) := T ∩ g2 ⁻¹' {0}ᶜ
      have hW4 : IsOpen W4 :=
        ContinuousOn.isOpen_inter_preimage (f := g2) (hfdT (Pi.single 2 1)).continuousOn hT
          isOpen_compl_singleton
      have hΨ : ContDiffOn ℝ k Ψ W4 := by
        refine ContDiffOn.div ?_ ((hfdT (Pi.single 2 1)).mono inter_subset_left) (fun z hz => hz.2)
        exact ((contDiffOn_pi.mp contDiffOn_id 3).sub ((hfdT (Pi.single 0 1)))).mono inter_subset_left
      let φ : Fin 4 → Q → ℝ → ℝ := ![fun p u => u - s p, fun p _ => ρ p, y, fun p => derivWithin (A p) J]
      have hφ : ∀ i, JetFam S J k (φ i) := by
        intro i
        fin_cases i
        · exact (JetFam.id hJ k).sub hJ (JetFam.const hJ hs k)
        · exact JetFam.const hJ hρ k
        · exact hyk
        · exact ((hA.mono_order hk).deriv hJ)
      have hι : ∀ p u, ι3 (fun i => φ i p u) = ![u - s p, ρ p, y p u] := by
        intro p u; ext i; fin_cases i <;> rfl
      have hmem4 : ∀ p ∈ S, ∀ u ∈ J, (fun i => φ i p u) ∈ W4 := by
        intro p hp u hu
        refine ⟨?_, ?_⟩
        · show ι3 (fun i => φ i p u) ∈ W
          rw [hι]; exact hmem p hp u hu
        · show fderiv ℝ Φ (ι3 (fun i => φ i p u)) (Pi.single 2 1) ≠ 0
          rw [hι]; exact hne p hp u hu
      have hres := JetFam.comp hJ k hW4 hΨ hφ hmem4
      refine hres.congr fun p hp u hu => ?_
      show Ψ (fun i => φ i p u) = derivWithin (y p) J u
      simp only [Ψ, hι]
      rw [hderiv p hp u hu]
      rfl
  exact key N le_rfl


end Jet

end FormalResearch.JacobiEigenvectors.Charts
