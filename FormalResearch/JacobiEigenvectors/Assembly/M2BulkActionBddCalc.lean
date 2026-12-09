module

public import Mathlib

/-!
# Paper J, Milestone M2 (bulk action bound): uniform jet-bound calculus

`BJ n f K S`: the family `f μ` (`μ ∈ K`) is `C^n` at every point of `S` and the norms of its iterated
Fréchet derivatives of order `≤ n` are bounded by one constant uniformly over `μ ∈ K` and `x ∈ S`.
Closure under sums, products (bilinear maps), continuous linear maps, compositions, `fderiv`, and
fixed smooth functions on compact sets.  Used for `BulkActionBddM1` (`Assembly/M2BulkActionBdd.lean`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FormalResearch.JacobiEigenvectors.TheoremA

section BJ

variable {Par : Type*} {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniform `C^n` bound of a family `f μ` (`μ ∈ K`) at the points of `S`. -/
def BJ (n : ℕ) (f : Par → E → F) (K : Set Par) (S : Set E) : Prop :=
  (∀ μ ∈ K, ∀ x ∈ S, ContDiffAt ℝ n (f μ) x) ∧
    ∃ C : ℝ, ∀ μ ∈ K, ∀ x ∈ S, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (f μ) x‖ ≤ C

lemma exists_open_contDiffOn {n : ℕ} {f : E → F} {x : E} (h : ContDiffAt ℝ n f x) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ n f O := by
  obtain ⟨u, hu, hxu, hcd⟩ := h.contDiffOn' le_rfl (by simp)
  refine ⟨u, hu, hxu, ?_⟩
  simpa using hcd

lemma BJ.mono {n : ℕ} {f : Par → E → F} {K K' : Set Par} {S S' : Set E} (h : BJ n f K S)
    (hK : K' ⊆ K) (hS : S' ⊆ S) : BJ n f K' S' :=
  ⟨fun μ hμ x hx => h.1 μ (hK hμ) x (hS hx),
    h.2.imp fun _ hC μ hμ x hx => hC μ (hK hμ) x (hS hx)⟩

lemma BJ.of_le {n m : ℕ} (hm : m ≤ n) {f : Par → E → F} {K : Set Par} {S : Set E}
    (h : BJ n f K S) : BJ m f K S :=
  ⟨fun μ hμ x hx => (h.1 μ hμ x hx).of_le (by exact_mod_cast hm),
    h.2.imp fun _ hC μ hμ x hx i hi => hC μ hμ x hx i (hi.trans hm)⟩

lemma BJ.const {n : ℕ} {K : Set Par} {S : Set E} (c : F) : BJ n (fun _ _ => c) K S := by
  refine ⟨fun _ _ _ _ => contDiffAt_const, ‖c‖, fun μ hμ x hx i hi => ?_⟩
  rcases i with _ | i
  · simp
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]; simp

lemma BJ.add {n : ℕ} {f g : Par → E → F} {K : Set Par} {S : Set E}
    (hf : BJ n f K S) (hg : BJ n g K S) : BJ n (fun μ x => f μ x + g μ x) K S := by
  refine ⟨fun μ hμ x hx => (hf.1 μ hμ x hx).add (hg.1 μ hμ x hx), ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2
  obtain ⟨Cg, hCg⟩ := hg.2
  refine ⟨Cf + Cg, fun μ hμ x hx i hi => ?_⟩
  have := iteratedFDeriv_add_apply (i := i) ((hf.1 μ hμ x hx).of_le (by exact_mod_cast hi))
    ((hg.1 μ hμ x hx).of_le (by exact_mod_cast hi))
  simp only [Pi.add_def] at this ⊢
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add (hCf μ hμ x hx i hi) (hCg μ hμ x hx i hi))


lemma contDiffAt_bilin {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : E → E₁} {g : E → E₂} {x : E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => B (f y) (g y)) x :=
  ((B.contDiff.contDiffAt (x := f x)).comp x hf).clm_apply hg

lemma norm_iteratedFDeriv_bilin_le {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : E → E₁} {g : E → E₂} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) {Cf Cg : ℝ}
    (hCf : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ Cf) (hCg : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ Cg)
    {i : ℕ} (hi : i ≤ n) :
    ‖iteratedFDeriv ℝ i (fun y => B (f y) (g y)) x‖ ≤ ‖B‖ * (2 ^ n * (max Cf 0 * max Cg 0)) := by
  obtain ⟨O1, hO1, hx1, hf1⟩ := exists_open_contDiffOn hf
  obtain ⟨O2, hO2, hx2, hg2⟩ := exists_open_contDiffOn hg
  have hO : IsOpen (O1 ∩ O2) := hO1.inter hO2
  have hxO : x ∈ O1 ∩ O2 := ⟨hx1, hx2⟩
  have hu : UniqueDiffOn ℝ (O1 ∩ O2) := hO.uniqueDiffOn
  have hinf : ∀ {j : ℕ}, ContDiffAt ℝ j f x → iteratedFDerivWithin ℝ j f (O1 ∩ O2) x = iteratedFDeriv ℝ j f x :=
    fun {j} hh => iteratedFDerivWithin_eq_iteratedFDeriv hu hh hxO
  have hing : ∀ {j : ℕ}, ContDiffAt ℝ j g x → iteratedFDerivWithin ℝ j g (O1 ∩ O2) x = iteratedFDeriv ℝ j g x :=
    fun {j} hh => iteratedFDerivWithin_eq_iteratedFDeriv hu hh hxO
  have hinb : ContDiffAt ℝ i (fun y => B (f y) (g y)) x → iteratedFDerivWithin ℝ i (fun y => B (f y) (g y)) (O1 ∩ O2) x =
      iteratedFDeriv ℝ i (fun y => B (f y) (g y)) x :=
    fun hh => iteratedFDerivWithin_eq_iteratedFDeriv hu hh hxO
  have hi' : (i : WithTop ℕ∞) ≤ n := by exact_mod_cast hi
  have h1 := B.norm_iteratedFDerivWithin_le_of_bilinear (N := (n : WithTop ℕ∞))
    (hf1.mono inter_subset_left) (hg2.mono inter_subset_right) hu hxO (n := i) hi'
  rw [hinb (contDiffAt_bilin B (hf.of_le hi') (hg.of_le hi'))] at h1
  have h2 : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k f (O1 ∩ O2) x‖ *
      ‖iteratedFDerivWithin ℝ (i - k) g (O1 ∩ O2) x‖ ≤
      ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (max Cf 0 * max Cg 0) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hinf (hf.of_le (by exact_mod_cast hk'.trans hi : (k : WithTop ℕ∞) ≤ n)),
      hing (hg.of_le (by exact_mod_cast (Nat.sub_le i k).trans hi : ((i - k : ℕ) : WithTop ℕ∞) ≤ n))]
    have a1 := (hCf k (hk'.trans hi)).trans (le_max_left Cf 0)
    have a2 := (hCg (i - k) ((Nat.sub_le i k).trans hi)).trans (le_max_left Cg 0)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 (norm_nonneg _) (le_max_right _ _))
      (Nat.cast_nonneg _)
  have h3 : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (max Cf 0 * max Cg 0) =
      2 ^ i * (max Cf 0 * max Cg 0) := by
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast Nat.sum_range_choose i
  have h4 : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
  have h5 : 0 ≤ max Cf 0 * max Cg 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  calc _ ≤ ‖B‖ * ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k f (O1 ∩ O2) x‖ *
      ‖iteratedFDerivWithin ℝ (i - k) g (O1 ∩ O2) x‖ := h1
    _ ≤ ‖B‖ * (2 ^ n * (max Cf 0 * max Cg 0)) := by
      refine mul_le_mul_of_nonneg_left (h2.trans ?_) B.opNorm_nonneg
      rw [h3]; exact mul_le_mul_of_nonneg_right h4 h5

lemma BJ.bilin {n : ℕ} {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : Par → E → E₁} {g : Par → E → E₂} {K : Set Par} {S : Set E}
    (hf : BJ n f K S) (hg : BJ n g K S) : BJ n (fun μ x => B (f μ x) (g μ x)) K S := by
  refine ⟨fun μ hμ x hx => contDiffAt_bilin B (hf.1 μ hμ x hx) (hg.1 μ hμ x hx), ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2
  obtain ⟨Cg, hCg⟩ := hg.2
  exact ⟨‖B‖ * (2 ^ n * (max Cf 0 * max Cg 0)), fun μ hμ x hx i hi =>
    norm_iteratedFDeriv_bilin_le B (hf.1 μ hμ x hx) (hg.1 μ hμ x hx) (hCf μ hμ x hx) (hCg μ hμ x hx) hi⟩

lemma BJ.mul {n : ℕ} {f g : Par → E → ℝ} {K : Set Par} {S : Set E}
    (hf : BJ n f K S) (hg : BJ n g K S) : BJ n (fun μ x => f μ x * g μ x) K S :=
  BJ.bilin (ContinuousLinearMap.mul ℝ ℝ) hf hg

lemma BJ.smul_clm {n : ℕ} {f : Par → E → ℝ} {g : Par → E → F} {K : Set Par} {S : Set E}
    (hf : BJ n f K S) (hg : BJ n g K S) : BJ n (fun μ x => f μ x • g μ x) K S :=
  BJ.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

lemma BJ.clm_comp {n : ℕ} (L : F →L[ℝ] G) {f : Par → E → F} {K : Set Par} {S : Set E}
    (hf : BJ n f K S) : BJ n (fun μ x => L (f μ x)) K S := by
  refine ⟨fun μ hμ x hx => L.contDiff.contDiffAt.comp x (hf.1 μ hμ x hx), ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨‖L‖ * C, fun μ hμ x hx i hi => ?_⟩
  have h := L.norm_iteratedFDeriv_comp_left (hf.1 μ hμ x hx |>.of_le (by exact_mod_cast hi)) (le_refl (i : WithTop ℕ∞))
  refine h.trans (mul_le_mul_of_nonneg_left (hC μ hμ x hx i hi) (norm_nonneg _))

lemma BJ.neg {n : ℕ} {f : Par → E → F} {K : Set Par} {S : Set E}
    (hf : BJ n f K S) : BJ n (fun μ x => -f μ x) K S := by
  have := BJ.clm_comp (-(1 : F →L[ℝ] F)) hf
  simpa using this

lemma BJ.sub {n : ℕ} {f g : Par → E → F} {K : Set Par} {S : Set E}
    (hf : BJ n f K S) (hg : BJ n g K S) : BJ n (fun μ x => f μ x - g μ x) K S := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg


lemma BJ.comp {n : ℕ} {T : Set F} {g : Par → F → G} {f : Par → E → F} {K : Set Par} {S : Set E}
    (hg : BJ n g K T) (hf : BJ n f K S) (hmaps : ∀ μ ∈ K, ∀ x ∈ S, f μ x ∈ T) :
    BJ n (fun μ x => g μ (f μ x)) K S := by
  refine ⟨fun μ hμ x hx => (hg.1 μ hμ _ (hmaps μ hμ x hx)).comp x (hf.1 μ hμ x hx), ?_⟩
  obtain ⟨Cg, hCg⟩ := hg.2
  obtain ⟨Cf, hCf⟩ := hf.2
  refine ⟨n.factorial * max Cg 0 * (max Cf 1) ^ n, fun μ hμ x hx i hi => ?_⟩
  have hfx := hf.1 μ hμ x hx
  have hgx := hg.1 μ hμ _ (hmaps μ hμ x hx)
  obtain ⟨O, hO, hxO, hfO⟩ := exists_open_contDiffOn hfx
  obtain ⟨O', hO', hxO', hgO'⟩ := exists_open_contDiffOn hgx
  have hs : IsOpen (O ∩ f μ ⁻¹' O') := hfO.continuousOn.isOpen_inter_preimage hO hO'
  have hxs : x ∈ O ∩ f μ ⁻¹' O' := ⟨hxO, hxO'⟩
  have hi' : (i : WithTop ℕ∞) ≤ n := by exact_mod_cast hi
  have hcomp : ContDiffAt ℝ i (g μ ∘ f μ) x := (hgx.of_le hi').comp x (hfx.of_le hi')
  have h1 := norm_iteratedFDerivWithin_comp_le (n := i) (N := (n : WithTop ℕ∞)) (s := O ∩ f μ ⁻¹' O')
    (t := O') (x := x) hgO' (hfO.mono inter_subset_left) hi' hO'.uniqueDiffOn hs.uniqueDiffOn
    (fun y hy => hy.2) hxs (C := max Cg 0) (D := max Cf 1)
    (fun j hj => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hO'.uniqueDiffOn
        (hgx.of_le (by exact_mod_cast hj.trans hi)) hxO']
      exact (hCg μ hμ _ (hmaps μ hμ x hx) j (hj.trans hi)).trans (le_max_left _ _))
    (fun j hj1 hj => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn
        (hfx.of_le (by exact_mod_cast hj.trans hi)) hxs]
      exact (hCf μ hμ x hx j (hj.trans hi)).trans ((le_max_left _ _).trans
        (le_self_pow₀ (le_max_right _ _) (by omega))))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn hcomp hxs] at h1
  refine h1.trans ?_
  have hD1 : (1 : ℝ) ≤ max Cf 1 := le_max_right _ _
  have h0 : 0 ≤ max Cg 0 := le_max_right _ _
  have h2 : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
  have h3 : (max Cf 1) ^ i ≤ (max Cf 1) ^ n := pow_le_pow_right₀ hD1 hi
  have h4 : 0 ≤ (max Cf 1) ^ i := by positivity
  calc (i.factorial : ℝ) * max Cg 0 * (max Cf 1) ^ i
      ≤ n.factorial * max Cg 0 * (max Cf 1) ^ i := by gcongr
    _ ≤ n.factorial * max Cg 0 * (max Cf 1) ^ n := by gcongr


lemma BJ.dfun {n : ℕ} {f : Par → E → F} {K : Set Par} {S : Set E} (hf : BJ (n + 1) f K S) :
    BJ n (fun μ x => fderiv ℝ (f μ) x) K S := by
  refine ⟨fun μ hμ x hx => (hf.1 μ hμ x hx).fderiv_right (m := n) (by exact_mod_cast le_refl _), ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨C, fun μ hμ x hx i hi => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact hC μ hμ x hx (i + 1) (by omega)

lemma BJ.dapply {n : ℕ} {f : Par → E → F} {K : Set Par} {S : Set E} (hf : BJ (n + 1) f K S)
    (v : E) : BJ n (fun μ x => fderiv ℝ (f μ) x v) K S :=
  BJ.clm_comp (ContinuousLinearMap.apply ℝ F v) hf.dfun

lemma BJ.fixed {n : ℕ} {g : F → G} {O : Set F} (hO : IsOpen O) (hg : ContDiffOn ℝ n g O)
    {C : Set F} (hC : IsCompact C) (hCO : C ⊆ O) (K : Set Par) :
    BJ n (fun (_ : Par) => g) K C := by
  refine ⟨fun μ hμ x hx => (hg.contDiffAt (hO.mem_nhds (hCO hx))), ?_⟩
  have key : ∀ i ≤ n, ∃ B : ℝ, ∀ x ∈ C, ‖iteratedFDeriv ℝ i g x‖ ≤ B := by
    intro i hi
    have hc : ContinuousOn (iteratedFDerivWithin ℝ i g O) O :=
      hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi) hO.uniqueDiffOn
    obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (hc.mono hCO)
    refine ⟨B, fun x hx => ?_⟩
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn
      ((hg.contDiffAt (hO.mem_nhds (hCO hx))).of_le (by exact_mod_cast hi)) (hCO hx)]
    exact hB x hx
  choose! B hB using key
  refine ⟨∑ i ∈ Finset.range (n + 1), |B i|, fun μ hμ x hx i hi => ?_⟩
  have hi' : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have h1 : |B i| ≤ ∑ j ∈ Finset.range (n + 1), |B j| :=
    Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) hi'
  exact (hB i hi x hx).trans ((le_abs_self _).trans h1)

lemma exists_bound_upto {X : Type*} {S : Set X} {n : ℕ} {g : ℕ → X → ℝ}
    (h : ∀ i ≤ n, ∃ B : ℝ, ∀ x ∈ S, g i x ≤ B) : ∃ C : ℝ, ∀ i ≤ n, ∀ x ∈ S, g i x ≤ C := by
  choose! B hB using h
  refine ⟨∑ i ∈ Finset.range (n + 1), |B i|, fun i hi x hx => ?_⟩
  have hi' : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have h1 : |B i| ≤ ∑ j ∈ Finset.range (n + 1), |B j| :=
    Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) hi'
  exact (hB i hi x hx).trans ((le_abs_self _).trans h1)

lemma BJ.congr_fun {n : ℕ} {f g : Par → E → F} {K : Set Par} {S : Set E}
    (heq : ∀ μ x, f μ x = g μ x) (hf : BJ n f K S) : BJ n g K S := by
  have : f = g := funext fun μ => funext fun x => heq μ x
  rwa [← this]

lemma BJ.congr_nhds {n : ℕ} {f g : Par → E → F} {K : Set Par} {S : Set E}
    (heq : ∀ μ ∈ K, ∀ x ∈ S, g μ =ᶠ[𝓝 x] f μ) (hf : BJ n f K S) : BJ n g K S := by
  refine ⟨fun μ hμ x hx => (hf.1 μ hμ x hx).congr_of_eventuallyEq (heq μ hμ x hx), ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨C, fun μ hμ x hx i hi => ?_⟩
  have h1 : iteratedFDeriv ℝ i (g μ) x = iteratedFDeriv ℝ i (f μ) x :=
    ((heq μ hμ x hx).iteratedFDeriv ℝ i).self_of_nhds
  rw [h1]
  exact hC μ hμ x hx i hi

end BJ
/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.BJ.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BJ.comp

end FormalResearch.JacobiEigenvectors.TheoremA

end
