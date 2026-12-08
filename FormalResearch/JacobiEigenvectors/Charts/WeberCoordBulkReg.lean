module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkLocal

/-!
# Paper J, WP3b (regularity layer): C^3 implicit function and parametric regularity

Provides reusable `C^3` implicit-function regularity and uniform derivative-bound lemmas for the
three regimes of the bulk Weber coordinate `Y(u; X)`:
1. The turn / hard-edge collision equation `Lfun x ρ η = Rfun q ustar ρ x` (`eq:smo-SWC.15`),
2. The oscillatory action equation `Omod u Y = A_O(u)` (`eq:tha-matchO`),
3. The forbidden action equation `Ftilde u (ε Y) = A_tilde(u)` (`eq:tha-matchF`, `eq:smo-RS.11`).

All uniform `C^3` bounds are derived from a single bivariate `C^3` chain-rule / implicit-function
lemma (`comp3_deriv_bounds` and `implicit_deriv_bounds_three`), avoiding case-by-case higher-order
differentiation.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory

/-! ### 1. General `C^n` bivariate implicit function theorem on `ℝ × ℝ → ℝ` -/

/-- A continuous linear map `T : ℝ →L[ℝ] ℝ` with `T 1 ≠ 0` is invertible. -/
lemma continuousLinearMap_real_isInvertible {T : ℝ →L[ℝ] ℝ} (hT : T 1 ≠ 0) :
    T.IsInvertible := by
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x => T 1 * x
      invFun := fun y => (T 1)⁻¹ * y
      left_inv := fun x => by field_simp
      right_inv := fun y => by field_simp
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun r x => by simp [smul_eq_mul]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hTe : (e : ℝ →L[ℝ] ℝ) = T := by
    apply ContinuousLinearMap.ext; intro x
    change T 1 * x = T x
    have : x = x • (1 : ℝ) := by simp
    conv_rhs => rw [this, map_smul, smul_eq_mul]
    ring
  exact ⟨e, hTe⟩

/-- Local `C^n` regularity (`n ≠ 0`) of an implicit solution `L (s, η s) = R s` on `ℝ × ℝ → ℝ`. -/
theorem contDiffAt_implicit_of_eq {n : WithTop ℕ∞} (hn : n ≠ 0)
    {L : ℝ × ℝ → ℝ} {R η : ℝ → ℝ} {x y : ℝ}
    (hL : ContDiffAt ℝ n L (x, y)) (hR : ContDiffAt ℝ n R x)
    (hη0 : η x = y) (hηc : ContinuousAt η x)
    (hsol : ∀ᶠ s in 𝓝 x, L (s, η s) = R s)
    (hLy : deriv (fun w => L (x, w)) y ≠ 0) :
    ContDiffAt ℝ n η x := by
  let f : ℝ × ℝ → ℝ := fun p => L p - R p.1
  have hf : ContDiffAt ℝ n f (x, y) := hL.sub (hR.comp (x, y) contDiffAt_fst)
  have hfd : HasFDerivAt f (fderiv ℝ f (x, y)) (x, y) :=
    (hf.differentiableAt hn).hasFDerivAt
  have hderiv_y : fderiv ℝ f (x, y) (0, 1) = deriv (fun w => L (x, w)) y := by
    have hcomp : HasDerivAt (fun w => f (x, w)) (fderiv ℝ f (x, y) (0, 1)) y := by
      have h := (hfd.comp y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)).hasFDerivAt).hasDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using h
    have hsub : HasDerivAt (fun w => f (x, w)) (deriv (fun w => L (x, w)) y) y := by
      have hLd : DifferentiableAt ℝ (fun w => L (x, w)) y :=
        ((hL.differentiableAt hn).comp y ((differentiableAt_const x).prodMk differentiableAt_id))
      simpa only [f, sub_zero] using hLd.hasDerivAt.sub_const (R x)
    exact hcomp.unique hsub
  have hinv : (fderiv ℝ f (x, y) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    apply continuousLinearMap_real_isInvertible
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hderiv_y ▸ hLy
  let ψ := hf.implicitFunction hn hinv
  have hψ_cd : ContDiffAt ℝ n ψ x := hf.contDiffAt_implicitFunction hn hinv
  have hψ_iff := hf.eventually_apply_eq_iff_implicitFunction hn hinv
  have hpair : Filter.Tendsto (fun s => (s, η s)) (𝓝 x) (𝓝 (x, y)) := by
    rw [← hη0]
    exact continuousAt_id.prodMk hηc
  have hsol0 : f (x, y) = 0 := by
    have h0 := hsol.self_of_nhds
    simp only [f, ← hη0, h0, sub_self]
  have heq : ψ =ᶠ[𝓝 x] η := by
    filter_upwards [hpair.eventually hψ_iff, hsol] with s hs_iff hs_sol
    have hfs : f (s, η s) = f (x, y) := by simp only [f, hs_sol, sub_self, hsol0]
    exact hs_iff.mp hfs
  exact hψ_cd.congr_of_eventuallyEq heq.symm

/-! ### 2. `C^3` chain rule and uniform derivative bounds for `s ↦ L (s, g s)` -/

/-- Directional partial derivatives of `L : ℝ × ℝ → ℝ` at `p`, up to order 3, bounded by
`‖iteratedFDeriv ℝ k L p‖`. -/
private lemma fderiv_basis_norm_le {L : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ L p v| ≤ ‖iteratedFDeriv ℝ 1 L p‖ := by
  calc |fderiv ℝ L p v| = ‖fderiv ℝ L p v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ L p‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ L p‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ 1 L p‖ := by rw [mul_one, norm_iteratedFDeriv_one]

/-- Derivative of `s ↦ F (s, g s)` at `x` for `F : ℝ × ℝ → ℝ` differentiable at `(x, g x)`. -/
private lemma hasDerivAt_comp_pair {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {x g' : ℝ}
    (hF : DifferentiableAt ℝ F (x, g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s => F (s, g s)) (fderiv ℝ F (x, g x) (1, 0) + fderiv ℝ F (x, g x) (0, 1) * g') x := by
  have hc := (hF.hasFDerivAt.comp x ((hasDerivAt_id' x).prodMk hg).hasFDerivAt).hasDerivAt
  refine hc.congr_deriv ?_
  have hsplit : ((1 : ℝ), g') = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + g' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [hsplit, map_add, map_smul, map_smul]
  simp only [smul_eq_mul, one_mul]; ring

/-- Norm bound for `fderiv ℝ (fun p => fderiv ℝ L p u) p v` by `‖iteratedFDeriv ℝ 2 L p‖`. -/
private lemma fderiv2_basis_norm_le {L : ℝ × ℝ → ℝ} {p u v : ℝ × ℝ}
    (hL : ContDiffAt ℝ 2 L p) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (fun q => fderiv ℝ L q u) p v| ≤ ‖iteratedFDeriv ℝ 2 L p‖ := by
  have hfd : HasFDerivAt (fun q => fderiv ℝ L q) (fderiv ℝ (fderiv ℝ L) p) p := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ L) p := hL.fderiv_right (by norm_num)
    exact (h1.differentiableAt one_ne_zero).hasFDerivAt
  have hev : HasFDerivAt (fun q => fderiv ℝ L q u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ L) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp p hfd
  rw [hev.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  calc |fderiv ℝ (fderiv ℝ L) p v u| = ‖(fderiv ℝ (fderiv ℝ L) p v) u‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ (fderiv ℝ L) p v‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ L) p‖ * ‖v‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ (‖fderiv ℝ (fderiv ℝ L) p‖ * 1) * 1 := by
      gcongr
    _ = ‖iteratedFDeriv ℝ 2 L p‖ := by
      rw [mul_one, mul_one, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

/-- Norm bound for `fderiv ℝ (fun q => fderiv ℝ (fun r => fderiv ℝ L r u) q v) p w` by
`‖iteratedFDeriv ℝ 3 L p‖`. -/
private lemma fderiv3_basis_norm_le {L : ℝ × ℝ → ℝ} {p u v w : ℝ × ℝ}
    (hL : ContDiffAt ℝ 3 L p) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |fderiv ℝ (fun q => fderiv ℝ (fun r => fderiv ℝ L r u) q v) p w| ≤ ‖iteratedFDeriv ℝ 3 L p‖ := by
  have hL2 : ContDiffAt ℝ 2 (fderiv ℝ L) p := hL.fderiv_right (by norm_num)
  -- Near `p`, `fderiv (fun r => fderiv L r u) q v = iteratedFDeriv ℝ 2 L q ![v, u]`
  have heq : (fun q => fderiv ℝ (fun r => fderiv ℝ L r u) q v) =ᶠ[𝓝 p]
      (fun q => iteratedFDeriv ℝ 2 L q ![v, u]) := by
    have hopen : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (fderiv ℝ L) q :=
      (hL2.eventually (by simp)).mono fun q hq =>
        hq.differentiableAt (by decide)
    filter_upwards [hopen] with q hq
    have hcomp : HasFDerivAt (fun r => fderiv ℝ L r u)
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ L) q)) q :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp q hq.hasFDerivAt
    rw [hcomp.fderiv, iteratedFDeriv_two_apply]
    rfl
  rw [heq.fderiv_eq]
  have hfd2 : HasFDerivAt (iteratedFDeriv ℝ 2 L) (fderiv ℝ (iteratedFDeriv ℝ 2 L) p) p :=
    (hL.differentiableAt_iteratedFDeriv (by decide : (2 : WithTop ℕ∞) < 3)).hasFDerivAt
  let ev2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ ![v, u]
  have hev3 : HasFDerivAt (fun q => iteratedFDeriv ℝ 2 L q ![v, u])
      (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 L) p)) p :=
    ev2.hasFDerivAt.comp p hfd2
  rw [hev3.fderiv]
  simp only [ev2, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
  have h3eq : fderiv ℝ (iteratedFDeriv ℝ 2 L) p w ![v, u] = iteratedFDeriv ℝ 3 L p ![w, v, u] := by
    rw [iteratedFDeriv_succ_apply_left (n := 2)]
    rfl
  rw [h3eq, ← Real.norm_eq_abs]
  calc ‖iteratedFDeriv ℝ 3 L p ![w, v, u]‖
      ≤ ‖iteratedFDeriv ℝ 3 L p‖ * ∏ i : Fin 3, ‖(![w, v, u] : Fin 3 → ℝ × ℝ) i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ 3 L p‖ * 1 := by
        gcongr
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h1 : ‖w‖ * ‖v‖ ≤ 1 := by nlinarith only [hw, hv, norm_nonneg w, norm_nonneg v]
        nlinarith only [h1, hu, norm_nonneg w, norm_nonneg v, norm_nonneg u]
    _ = ‖iteratedFDeriv ℝ 3 L p‖ := mul_one _

/-- Exact 1st, 2nd, and 3rd derivative bounds for `h(s) = L (s, g s)` at `x`, together with the
separation of the top-order term `L_y * g^{(k)}(x)`.
Given `L : ℝ × ℝ → ℝ` `C^3` at `(x, g x)` with `‖iteratedFDeriv ℝ k L (x, g x)‖ ≤ M_L` for `k = 1, 2, 3`
and `g : ℝ → ℝ` `C^3` at `x`:
1. `|deriv h x - fderiv ℝ L (x, g x) (0, 1) * deriv g x| ≤ M_L`,
2. `|iteratedDeriv 2 h x - fderiv ℝ L (x, g x) (0, 1) * iteratedDeriv 2 g x| ≤ M_L * (1 + |deriv g x|) ^ 2`,
3. `|iteratedDeriv 3 h x - fderiv ℝ L (x, g x) (0, 1) * iteratedDeriv 3 g x| ≤
     M_L * (1 + |deriv g x|) ^ 3 + 3 * M_L * (1 + |deriv g x|) * |iteratedDeriv 2 g x|`. -/
theorem comp3_deriv_residual_bounds {L : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {x M_L : ℝ}
    (hL : ContDiffAt ℝ 3 L (x, g x)) (hg : ContDiffAt ℝ 3 g x)
    (hML : ∀ k ∈ ({1, 2, 3} : Finset ℕ), ‖iteratedFDeriv ℝ k L (x, g x)‖ ≤ M_L) :
    let h := fun s => L (s, g s)
    let Ly := fderiv ℝ L (x, g x) (0, 1)
    |deriv h x - Ly * deriv g x| ≤ M_L ∧
    |iteratedDeriv 2 h x - Ly * iteratedDeriv 2 g x| ≤ M_L * (1 + |deriv g x|) ^ 2 ∧
    |iteratedDeriv 3 h x - Ly * iteratedDeriv 3 g x| ≤
      M_L * (1 + |deriv g x|) ^ 3 + 3 * M_L * (1 + |deriv g x|) * |iteratedDeriv 2 g x| := by
  intro h Ly
  have hML1 : ‖iteratedFDeriv ℝ 1 L (x, g x)‖ ≤ M_L := hML 1 (by decide)
  have hML2 : ‖iteratedFDeriv ℝ 2 L (x, g x)‖ ≤ M_L := hML 2 (by decide)
  have hML3 : ‖iteratedFDeriv ℝ 3 L (x, g x)‖ ≤ M_L := hML 3 (by decide)
  have hML0 : 0 ≤ M_L := le_trans (norm_nonneg _) hML1
  have he1 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have he2 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  let L1 : ℝ × ℝ → ℝ := fun p => fderiv ℝ L p (1, 0)
  let L2 : ℝ × ℝ → ℝ := fun p => fderiv ℝ L p (0, 1)
  have hL_f1 : ContDiffAt ℝ 2 (fderiv ℝ L) (x, g x) := hL.fderiv_right (by norm_num)
  have hL1_cd : ContDiffAt ℝ 2 L1 (x, g x) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp (x, g x) hL_f1
  have hL2_cd : ContDiffAt ℝ 2 L2 (x, g x) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp (x, g x) hL_f1
  have hg1_cd : ContDiffAt ℝ 2 (deriv g) x := by
    have h := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x (hg.fderiv_right (m := 2) (by norm_num))
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hg2_cd : ContDiffAt ℝ 1 (deriv (deriv g)) x := by
    have h := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x (hg1_cd.fderiv_right (m := 1) (by norm_num))
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  -- Eventual formula for `deriv h s` near `x`
  have hpair : Filter.Tendsto (fun s => (s, g s)) (𝓝 x) (𝓝 (x, g x)) :=
    continuousAt_id.prodMk hg.continuousAt
  have hL_ev : ∀ᶠ p in 𝓝 (x, g x), ContDiffAt ℝ 3 L p := hL.eventually (by simp)
  have hg_ev : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ 3 g s := hg.eventually (by simp)
  have hderiv_ev : deriv h =ᶠ[𝓝 x] (fun s => L1 (s, g s) + L2 (s, g s) * deriv g s) := by
    filter_upwards [hpair.eventually hL_ev, hg_ev] with s hsL hsg
    exact (hasDerivAt_comp_pair (hsL.differentiableAt (by decide)) (hsg.differentiableAt (by decide)).hasDerivAt).deriv
  -- Order 1
  have h1_eq : deriv h x = L1 (x, g x) + Ly * deriv g x := hderiv_ev.self_of_nhds
  have h1_bd : |deriv h x - Ly * deriv g x| ≤ M_L := by
    rw [h1_eq, add_sub_cancel_right]
    exact (fderiv_basis_norm_le he1).trans hML1
  -- Order 2: differentiate `L1(s, g s) + L2(s, g s) * g'(s)` near `x`
  let L11 : ℝ × ℝ → ℝ := fun p => fderiv ℝ L1 p (1, 0)
  let L12 : ℝ × ℝ → ℝ := fun p => fderiv ℝ L1 p (0, 1)
  let L21 : ℝ × ℝ → ℝ := fun p => fderiv ℝ L2 p (1, 0)
  let L22 : ℝ × ℝ → ℝ := fun p => fderiv ℝ L2 p (0, 1)
  have hL1_ev : ∀ᶠ p in 𝓝 (x, g x), ContDiffAt ℝ 2 L1 p := hL1_cd.eventually (by simp)
  have hL2_ev : ∀ᶠ p in 𝓝 (x, g x), ContDiffAt ℝ 2 L2 p := hL2_cd.eventually (by simp)
  have hg1_ev : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ 2 (deriv g) s := hg1_cd.eventually (by simp)
  have hderiv2_ev : deriv (deriv h) =ᶠ[𝓝 x]
      (fun s => L11 (s, g s) + (L12 (s, g s) + L21 (s, g s)) * deriv g s +
        L22 (s, g s) * (deriv g s) ^ 2 + L2 (s, g s) * deriv (deriv g) s) := by
    have hdeq : deriv (deriv h) =ᶠ[𝓝 x] deriv (fun s => L1 (s, g s) + L2 (s, g s) * deriv g s) :=
      hderiv_ev.deriv
    filter_upwards [hdeq, hpair.eventually hL1_ev, hpair.eventually hL2_ev, hg_ev, hg1_ev] with s hds hs1 hs2 hsg hsg1
    rw [hds]
    have hd1 := hasDerivAt_comp_pair (hs1.differentiableAt (by decide)) (hsg.differentiableAt (by decide)).hasDerivAt
    have hd2 := hasDerivAt_comp_pair (hs2.differentiableAt (by decide)) (hsg.differentiableAt (by decide)).hasDerivAt
    have hdg1 := (hsg1.differentiableAt (by decide)).hasDerivAt
    have hsum : HasDerivAt (fun v => L1 (v, g v) + L2 (v, g v) * deriv g v) _ s := hd1.add (hd2.mul hdg1)
    rw [hsum.deriv]; ring
  have h2_eq : iteratedDeriv 2 h x = L11 (x, g x) + (L12 (x, g x) + L21 (x, g x)) * deriv g x +
      L22 (x, g x) * (deriv g x) ^ 2 + Ly * iteratedDeriv 2 g x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    exact hderiv2_ev.self_of_nhds
  have hL2_of_3 : ContDiffAt ℝ 2 L (x, g x) := hL.of_le (by decide)
  have b11 : |L11 (x, g x)| ≤ M_L := (fderiv2_basis_norm_le hL2_of_3 he1 he1).trans hML2
  have b12 : |L12 (x, g x)| ≤ M_L := (fderiv2_basis_norm_le hL2_of_3 he1 he2).trans hML2
  have b21 : |L21 (x, g x)| ≤ M_L := (fderiv2_basis_norm_le hL2_of_3 he2 he1).trans hML2
  have b22 : |L22 (x, g x)| ≤ M_L := (fderiv2_basis_norm_le hL2_of_3 he2 he2).trans hML2
  have h2_bd : |iteratedDeriv 2 h x - Ly * iteratedDeriv 2 g x| ≤ M_L * (1 + |deriv g x|) ^ 2 := by
    rw [h2_eq, add_sub_cancel_right]
    calc |L11 (x, g x) + (L12 (x, g x) + L21 (x, g x)) * deriv g x + L22 (x, g x) * (deriv g x) ^ 2|
        ≤ |L11 (x, g x)| + |(L12 (x, g x) + L21 (x, g x)) * deriv g x| + |L22 (x, g x) * (deriv g x) ^ 2| := by
          linarith only [abs_add_le (L11 (x, g x) + (L12 (x, g x) + L21 (x, g x)) * deriv g x) (L22 (x, g x) * (deriv g x) ^ 2),
            abs_add_le (L11 (x, g x)) ((L12 (x, g x) + L21 (x, g x)) * deriv g x)]
      _ ≤ |L11 (x, g x)| + (|L12 (x, g x)| + |L21 (x, g x)|) * |deriv g x| + |L22 (x, g x)| * |deriv g x| ^ 2 := by
          rw [abs_mul, abs_mul, abs_pow]
          gcongr
          exact abs_add_le _ _
      _ ≤ M_L + (M_L + M_L) * |deriv g x| + M_L * |deriv g x| ^ 2 := by
          have ha : 0 ≤ |deriv g x| := abs_nonneg _
          nlinarith only [b11, b12, b21, b22, ha]
      _ = M_L * (1 + |deriv g x|) ^ 2 := by ring
  -- Order 3: differentiate `hderiv2_ev` at `x`
  have hL11_cd : ContDiffAt ℝ 1 L11 (x, g x) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp (x, g x)
      (hL1_cd.fderiv_right (by norm_num))
  have hL12_cd : ContDiffAt ℝ 1 L12 (x, g x) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp (x, g x)
      (hL1_cd.fderiv_right (by norm_num))
  have hL21_cd : ContDiffAt ℝ 1 L21 (x, g x) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp (x, g x)
      (hL2_cd.fderiv_right (by norm_num))
  have hL22_cd : ContDiffAt ℝ 1 L22 (x, g x) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp (x, g x)
      (hL2_cd.fderiv_right (by norm_num))
  have hdg_x := (hg.differentiableAt (by decide)).hasDerivAt
  have hdg1_x := (hg1_cd.differentiableAt (by decide)).hasDerivAt
  have hdg2_x := (hg2_cd.differentiableAt one_ne_zero).hasDerivAt
  have hd11 := hasDerivAt_comp_pair (hL11_cd.differentiableAt one_ne_zero) hdg_x
  have hd12 := hasDerivAt_comp_pair (hL12_cd.differentiableAt one_ne_zero) hdg_x
  have hd21 := hasDerivAt_comp_pair (hL21_cd.differentiableAt one_ne_zero) hdg_x
  have hd22 := hasDerivAt_comp_pair (hL22_cd.differentiableAt one_ne_zero) hdg_x
  have hd2 := hasDerivAt_comp_pair (hL2_cd.differentiableAt (by decide)) hdg_x
  have hdg1_sq : HasDerivAt (fun s => (deriv g s) ^ 2) (2 * deriv g x * deriv (deriv g) x) x := by
    have h := hdg1_x.pow 2
    refine h.congr_deriv ?_; ring
  have hd3_tot : HasDerivAt (fun s => L11 (s, g s) + (L12 (s, g s) + L21 (s, g s)) * deriv g s +
      L22 (s, g s) * (deriv g s) ^ 2 + L2 (s, g s) * deriv (deriv g) s) _ x :=
    ((hd11.add ((hd12.add hd21).mul hdg1_x)).add (hd22.mul hdg1_sq)).add (hd2.mul hdg2_x)
  have h3_eq : iteratedDeriv 3 h x =
      (fderiv ℝ L11 (x, g x) (1, 0) + fderiv ℝ L11 (x, g x) (0, 1) * deriv g x) +
      ((fderiv ℝ L12 (x, g x) (1, 0) + fderiv ℝ L12 (x, g x) (0, 1) * deriv g x +
        (fderiv ℝ L21 (x, g x) (1, 0) + fderiv ℝ L21 (x, g x) (0, 1) * deriv g x)) * deriv g x +
        (L12 (x, g x) + L21 (x, g x)) * iteratedDeriv 2 g x) +
      ((fderiv ℝ L22 (x, g x) (1, 0) + fderiv ℝ L22 (x, g x) (0, 1) * deriv g x) * (deriv g x) ^ 2 +
        L22 (x, g x) * (2 * deriv g x * iteratedDeriv 2 g x)) +
      ((L21 (x, g x) + L22 (x, g x) * deriv g x) * iteratedDeriv 2 g x +
        Ly * iteratedDeriv 3 g x) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hderiv2_ev.deriv_eq, hd3_tot.deriv]
    rw [show iteratedDeriv 2 g x = deriv (deriv g) x by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    rw [show iteratedDeriv 3 g x = deriv (deriv (deriv g)) x by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]]
    simp only [Pi.add_apply]
    dsimp only [L2, L21, L22, Ly]
  have b111 : |fderiv ℝ L11 (x, g x) (1, 0)| ≤ M_L := (fderiv3_basis_norm_le hL he1 he1 he1).trans hML3
  have b112 : |fderiv ℝ L11 (x, g x) (0, 1)| ≤ M_L := (fderiv3_basis_norm_le hL he1 he1 he2).trans hML3
  have b121 : |fderiv ℝ L12 (x, g x) (1, 0)| ≤ M_L := (fderiv3_basis_norm_le hL he1 he2 he1).trans hML3
  have b122 : |fderiv ℝ L12 (x, g x) (0, 1)| ≤ M_L := (fderiv3_basis_norm_le hL he1 he2 he2).trans hML3
  have b211 : |fderiv ℝ L21 (x, g x) (1, 0)| ≤ M_L := (fderiv3_basis_norm_le hL he2 he1 he1).trans hML3
  have b212 : |fderiv ℝ L21 (x, g x) (0, 1)| ≤ M_L := (fderiv3_basis_norm_le hL he2 he1 he2).trans hML3
  have b221 : |fderiv ℝ L22 (x, g x) (1, 0)| ≤ M_L := (fderiv3_basis_norm_le hL he2 he2 he1).trans hML3
  have b222 : |fderiv ℝ L22 (x, g x) (0, 1)| ≤ M_L := (fderiv3_basis_norm_le hL he2 he2 he2).trans hML3
  have h3_bd : |iteratedDeriv 3 h x - Ly * iteratedDeriv 3 g x| ≤
      M_L * (1 + |deriv g x|) ^ 3 + 3 * M_L * (1 + |deriv g x|) * |iteratedDeriv 2 g x| := by
    set g1 := deriv g x
    set g2 := iteratedDeriv 2 g x
    have hrew : iteratedDeriv 3 h x - Ly * iteratedDeriv 3 g x =
        fderiv ℝ L11 (x, g x) (1, 0) +
        (fderiv ℝ L11 (x, g x) (0, 1) + fderiv ℝ L12 (x, g x) (1, 0) + fderiv ℝ L21 (x, g x) (1, 0)) * g1 +
        (fderiv ℝ L12 (x, g x) (0, 1) + fderiv ℝ L21 (x, g x) (0, 1) + fderiv ℝ L22 (x, g x) (1, 0)) * g1 ^ 2 +
        fderiv ℝ L22 (x, g x) (0, 1) * g1 ^ 3 +
        (L12 (x, g x) + L21 (x, g x) + L21 (x, g x)) * g2 +
        (3 * L22 (x, g x)) * (g1 * g2) := by
      linarith only [h3_eq]
    rw [hrew]
    have ha1 : 0 ≤ |g1| := abs_nonneg g1
    have ha2 : 0 ≤ |g2| := abs_nonneg g2
    have t1 : |fderiv ℝ L11 (x, g x) (0, 1) + fderiv ℝ L12 (x, g x) (1, 0) + fderiv ℝ L21 (x, g x) (1, 0)| ≤ 3 * M_L := by
      have s1 := abs_add_le (fderiv ℝ L11 (x, g x) (0, 1) + fderiv ℝ L12 (x, g x) (1, 0)) (fderiv ℝ L21 (x, g x) (1, 0))
      have s2 := abs_add_le (fderiv ℝ L11 (x, g x) (0, 1)) (fderiv ℝ L12 (x, g x) (1, 0))
      linarith only [s1, s2, b112, b121, b211]
    have t2 : |fderiv ℝ L12 (x, g x) (0, 1) + fderiv ℝ L21 (x, g x) (0, 1) + fderiv ℝ L22 (x, g x) (1, 0)| ≤ 3 * M_L := by
      have s1 := abs_add_le (fderiv ℝ L12 (x, g x) (0, 1) + fderiv ℝ L21 (x, g x) (0, 1)) (fderiv ℝ L22 (x, g x) (1, 0))
      have s2 := abs_add_le (fderiv ℝ L12 (x, g x) (0, 1)) (fderiv ℝ L21 (x, g x) (0, 1))
      linarith only [s1, s2, b122, b212, b221]
    have t3 : |L12 (x, g x) + L21 (x, g x) + L21 (x, g x)| ≤ 3 * M_L := by
      have s1 := abs_add_le (L12 (x, g x) + L21 (x, g x)) (L21 (x, g x))
      have s2 := abs_add_le (L12 (x, g x)) (L21 (x, g x))
      linarith only [s1, s2, b12, b21]
    have t4 : |(3 : ℝ)| * |L22 (x, g x)| ≤ 3 * M_L := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [b22]
    have htri : |fderiv ℝ L11 (x, g x) (1, 0) +
        (fderiv ℝ L11 (x, g x) (0, 1) + fderiv ℝ L12 (x, g x) (1, 0) + fderiv ℝ L21 (x, g x) (1, 0)) * g1 +
        (fderiv ℝ L12 (x, g x) (0, 1) + fderiv ℝ L21 (x, g x) (0, 1) + fderiv ℝ L22 (x, g x) (1, 0)) * g1 ^ 2 +
        fderiv ℝ L22 (x, g x) (0, 1) * g1 ^ 3 +
        (L12 (x, g x) + L21 (x, g x) + L21 (x, g x)) * g2 +
        (3 * L22 (x, g x)) * (g1 * g2)| ≤
        |fderiv ℝ L11 (x, g x) (1, 0)| +
        |fderiv ℝ L11 (x, g x) (0, 1) + fderiv ℝ L12 (x, g x) (1, 0) + fderiv ℝ L21 (x, g x) (1, 0)| * |g1| +
        |fderiv ℝ L12 (x, g x) (0, 1) + fderiv ℝ L21 (x, g x) (0, 1) + fderiv ℝ L22 (x, g x) (1, 0)| * |g1| ^ 2 +
        |fderiv ℝ L22 (x, g x) (0, 1)| * |g1| ^ 3 +
        |L12 (x, g x) + L21 (x, g x) + L21 (x, g x)| * |g2| +
        (|(3 : ℝ)| * |L22 (x, g x)|) * (|g1| * |g2|) := by
      have s1 := abs_add_le (fderiv ℝ L11 (x, g x) (1, 0) +
        (fderiv ℝ L11 (x, g x) (0, 1) + fderiv ℝ L12 (x, g x) (1, 0) + fderiv ℝ L21 (x, g x) (1, 0)) * g1 +
        (fderiv ℝ L12 (x, g x) (0, 1) + fderiv ℝ L21 (x, g x) (0, 1) + fderiv ℝ L22 (x, g x) (1, 0)) * g1 ^ 2 +
        fderiv ℝ L22 (x, g x) (0, 1) * g1 ^ 3 +
        (L12 (x, g x) + L21 (x, g x) + L21 (x, g x)) * g2) ((3 * L22 (x, g x)) * (g1 * g2))
      have s2 := abs_add_le (fderiv ℝ L11 (x, g x) (1, 0) +
        (fderiv ℝ L11 (x, g x) (0, 1) + fderiv ℝ L12 (x, g x) (1, 0) + fderiv ℝ L21 (x, g x) (1, 0)) * g1 +
        (fderiv ℝ L12 (x, g x) (0, 1) + fderiv ℝ L21 (x, g x) (0, 1) + fderiv ℝ L22 (x, g x) (1, 0)) * g1 ^ 2 +
        fderiv ℝ L22 (x, g x) (0, 1) * g1 ^ 3) ((L12 (x, g x) + L21 (x, g x) + L21 (x, g x)) * g2)
      have s3 := abs_add_le (fderiv ℝ L11 (x, g x) (1, 0) +
        (fderiv ℝ L11 (x, g x) (0, 1) + fderiv ℝ L12 (x, g x) (1, 0) + fderiv ℝ L21 (x, g x) (1, 0)) * g1 +
        (fderiv ℝ L12 (x, g x) (0, 1) + fderiv ℝ L21 (x, g x) (0, 1) + fderiv ℝ L22 (x, g x) (1, 0)) * g1 ^ 2)
        (fderiv ℝ L22 (x, g x) (0, 1) * g1 ^ 3)
      have s4 := abs_add_le (fderiv ℝ L11 (x, g x) (1, 0) +
        (fderiv ℝ L11 (x, g x) (0, 1) + fderiv ℝ L12 (x, g x) (1, 0) + fderiv ℝ L21 (x, g x) (1, 0)) * g1)
        ((fderiv ℝ L12 (x, g x) (0, 1) + fderiv ℝ L21 (x, g x) (0, 1) + fderiv ℝ L22 (x, g x) (1, 0)) * g1 ^ 2)
      have s5 := abs_add_le (fderiv ℝ L11 (x, g x) (1, 0))
        ((fderiv ℝ L11 (x, g x) (0, 1) + fderiv ℝ L12 (x, g x) (1, 0) + fderiv ℝ L21 (x, g x) (1, 0)) * g1)
      simp only [abs_mul, abs_pow] at s1 s2 s3 s4 s5
      linarith only [s1, s2, s3, s4, s5]
    refine htri.trans ?_
    have hpoly : M_L + 3 * M_L * |g1| + 3 * M_L * |g1| ^ 2 + M_L * |g1| ^ 3 +
        3 * M_L * |g2| + 3 * M_L * (|g1| * |g2|) =
        M_L * (1 + |g1|) ^ 3 + 3 * M_L * (1 + |g1|) * |g2| := by ring
    rw [← hpoly]
    have h1a : |fderiv ℝ L11 (x, g x) (0, 1) + fderiv ℝ L12 (x, g x) (1, 0) + fderiv ℝ L21 (x, g x) (1, 0)| * |g1| ≤
        3 * M_L * |g1| := mul_le_mul_of_nonneg_right t1 ha1
    have h2a : |fderiv ℝ L12 (x, g x) (0, 1) + fderiv ℝ L21 (x, g x) (0, 1) + fderiv ℝ L22 (x, g x) (1, 0)| * |g1| ^ 2 ≤
        3 * M_L * |g1| ^ 2 := mul_le_mul_of_nonneg_right t2 (sq_nonneg _)
    have h3a : |fderiv ℝ L22 (x, g x) (0, 1)| * |g1| ^ 3 ≤ M_L * |g1| ^ 3 :=
      mul_le_mul_of_nonneg_right b222 (pow_nonneg ha1 3)
    have h4a : |L12 (x, g x) + L21 (x, g x) + L21 (x, g x)| * |g2| ≤ 3 * M_L * |g2| :=
      mul_le_mul_of_nonneg_right t3 ha2
    have h5a : (|(3 : ℝ)| * |L22 (x, g x)|) * (|g1| * |g2|) ≤ 3 * M_L * (|g1| * |g2|) :=
      mul_le_mul_of_nonneg_right t4 (mul_nonneg ha1 ha2)
    linarith only [b111, h1a, h2a, h3a, h4a, h5a]
  exact ⟨h1_bd, h2_bd, h3_bd⟩

/-- Uniform `C^3` derivative bounds for the composition `s ↦ L (s, g s)` at `x`. -/
theorem comp3_deriv_bounds {L : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {x M_L M_g : ℝ}
    (hL : ContDiffAt ℝ 3 L (x, g x)) (hg : ContDiffAt ℝ 3 g x)
    (hML : ∀ k ∈ ({1, 2, 3} : Finset ℕ), ‖iteratedFDeriv ℝ k L (x, g x)‖ ≤ M_L)
    (hMg : ∀ k ∈ ({1, 2, 3} : Finset ℕ), |iteratedDeriv k g x| ≤ M_g) :
    let h := fun s => L (s, g s)
    |deriv h x| ≤ M_L * (1 + M_g) ∧
    |iteratedDeriv 2 h x| ≤ M_L * (1 + M_g) ^ 2 + M_L * M_g ∧
    |iteratedDeriv 3 h x| ≤ M_L * (1 + M_g) ^ 3 + 3 * M_L * (1 + M_g) * M_g + M_L * M_g := by
  intro h
  have ⟨b1, b2, b3⟩ := comp3_deriv_residual_bounds hL hg hML
  have he2 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have hLy : |fderiv ℝ L (x, g x) (0, 1)| ≤ M_L :=
    (fderiv_basis_norm_le he2).trans (hML 1 (by decide))
  have hML0 : 0 ≤ M_L := le_trans (abs_nonneg _) hLy
  have hg1 : |deriv g x| ≤ M_g := by simpa only [iteratedDeriv_one] using hMg 1 (by decide)
  have hg2 : |iteratedDeriv 2 g x| ≤ M_g := hMg 2 (by decide)
  have hg3 : |iteratedDeriv 3 g x| ≤ M_g := hMg 3 (by decide)
  have hMg0 : 0 ≤ M_g := le_trans (abs_nonneg _) hg1
  refine ⟨?_, ?_, ?_⟩
  · have htri : |deriv h x| ≤ |deriv h x - fderiv ℝ L (x, g x) (0, 1) * deriv g x| +
        |fderiv ℝ L (x, g x) (0, 1)| * |deriv g x| := by
      have := abs_add_le (deriv h x - fderiv ℝ L (x, g x) (0, 1) * deriv g x) (fderiv ℝ L (x, g x) (0, 1) * deriv g x)
      rw [sub_add_cancel, abs_mul] at this; exact this
    have hm : |fderiv ℝ L (x, g x) (0, 1)| * |deriv g x| ≤ M_L * M_g :=
      mul_le_mul hLy hg1 (abs_nonneg _) hML0
    nlinarith only [htri, b1, hm]
  · have htri : |iteratedDeriv 2 h x| ≤
        |iteratedDeriv 2 h x - fderiv ℝ L (x, g x) (0, 1) * iteratedDeriv 2 g x| +
        |fderiv ℝ L (x, g x) (0, 1)| * |iteratedDeriv 2 g x| := by
      have := abs_add_le (iteratedDeriv 2 h x - fderiv ℝ L (x, g x) (0, 1) * iteratedDeriv 2 g x)
        (fderiv ℝ L (x, g x) (0, 1) * iteratedDeriv 2 g x)
      rw [sub_add_cancel, abs_mul] at this; exact this
    have hsq : (1 + |deriv g x|) ^ 2 ≤ (1 + M_g) ^ 2 := by nlinarith only [hg1, abs_nonneg (deriv g x), hMg0]
    have hm1 : M_L * (1 + |deriv g x|) ^ 2 ≤ M_L * (1 + M_g) ^ 2 := mul_le_mul_of_nonneg_left hsq hML0
    have hm2 : |fderiv ℝ L (x, g x) (0, 1)| * |iteratedDeriv 2 g x| ≤ M_L * M_g :=
      mul_le_mul hLy hg2 (abs_nonneg _) hML0
    linarith only [htri, b2, hm1, hm2]
  · have htri : |iteratedDeriv 3 h x| ≤
        |iteratedDeriv 3 h x - fderiv ℝ L (x, g x) (0, 1) * iteratedDeriv 3 g x| +
        |fderiv ℝ L (x, g x) (0, 1)| * |iteratedDeriv 3 g x| := by
      have := abs_add_le (iteratedDeriv 3 h x - fderiv ℝ L (x, g x) (0, 1) * iteratedDeriv 3 g x)
        (fderiv ℝ L (x, g x) (0, 1) * iteratedDeriv 3 g x)
      rw [sub_add_cancel, abs_mul] at this; exact this
    have h1le : 1 + |deriv g x| ≤ 1 + M_g := by linarith only [hg1]
    have hcu : (1 + |deriv g x|) ^ 3 ≤ (1 + M_g) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1le 3
    have hm1 : M_L * (1 + |deriv g x|) ^ 3 ≤ M_L * (1 + M_g) ^ 3 := mul_le_mul_of_nonneg_left hcu hML0
    have hm2 : 3 * M_L * (1 + |deriv g x|) * |iteratedDeriv 2 g x| ≤ 3 * M_L * (1 + M_g) * M_g := by
      have h12 : (1 + |deriv g x|) * |iteratedDeriv 2 g x| ≤ (1 + M_g) * M_g :=
        mul_le_mul h1le hg2 (abs_nonneg _) (by positivity)
      nlinarith only [hML0, h12]
    have hm3 : |fderiv ℝ L (x, g x) (0, 1)| * |iteratedDeriv 3 g x| ≤ M_L * M_g :=
      mul_le_mul hLy hg3 (abs_nonneg _) hML0
    linarith only [htri, b3, hm1, hm2, hm3]

/-- Uniform `C^3` derivative bounds for an implicit solution `L (s, η s) = R s` at `x`. -/
theorem implicit_deriv_bounds_three {L : ℝ × ℝ → ℝ} {R η : ℝ → ℝ} {x y c_L M_L M_R : ℝ}
    (hcL : 0 < c_L)
    (hL : ContDiffAt ℝ 3 L (x, y)) (hR : ContDiffAt ℝ 3 R x)
    (hη0 : η x = y) (hηc : ContinuousAt η x)
    (hsol : ∀ᶠ s in 𝓝 x, L (s, η s) = R s)
    (hLy : c_L ≤ |deriv (fun w => L (x, w)) y|)
    (hML : ∀ k ∈ ({1, 2, 3} : Finset ℕ), ‖iteratedFDeriv ℝ k L (x, y)‖ ≤ M_L)
    (hMR : ∀ k ∈ ({1, 2, 3} : Finset ℕ), |iteratedDeriv k R x| ≤ M_R) :
    ContDiffAt ℝ 3 η x ∧
    |deriv η x| ≤ (M_R + M_L) / c_L ∧
    |iteratedDeriv 2 η x| ≤ (M_R + M_L * (1 + |deriv η x|) ^ 2) / c_L ∧
    |iteratedDeriv 3 η x| ≤
      (M_R + M_L * (1 + |deriv η x|) ^ 3 + 3 * M_L * (1 + |deriv η x|) * |iteratedDeriv 2 η x|) / c_L := by
  have hLy_ne : deriv (fun w => L (x, w)) y ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hLy; linarith
  have hη_cd : ContDiffAt ℝ 3 η x :=
    contDiffAt_implicit_of_eq (by decide) hL hR hη0 hηc hsol hLy_ne
  rw [← hη0] at hL hML hLy
  have ⟨b1, b2, b3⟩ := comp3_deriv_residual_bounds hL hη_cd hML
  have hLy_eq : fderiv ℝ L (x, η x) (0, 1) = deriv (fun w => L (x, w)) (η x) := by
    have hfd := (hL.differentiableAt (by decide)).hasFDerivAt
    have h1 := (hfd.comp (η x) ((hasDerivAt_const (η x) x).prodMk (hasDerivAt_id (η x))).hasFDerivAt).hasDerivAt
    have h2 : HasDerivAt (fun w => L (x, w)) (deriv (fun w => L (x, w)) (η x)) (η x) :=
      ((hL.differentiableAt (by decide)).comp (η x)
        ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      h1.unique h2
  rw [hLy_eq] at b1 b2 b3
  have hsol_ev : (fun s => L (s, η s)) =ᶠ[𝓝 x] R := hsol
  have heq1 : deriv (fun s => L (s, η s)) x = deriv R x := hsol_ev.deriv_eq
  have heq2 : iteratedDeriv 2 (fun s => L (s, η s)) x = iteratedDeriv 2 R x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    exact hsol_ev.deriv.deriv_eq
  have heq3 : iteratedDeriv 3 (fun s => L (s, η s)) x = iteratedDeriv 3 R x := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact hsol_ev.deriv.deriv.deriv_eq
  rw [heq1] at b1; rw [heq2] at b2; rw [heq3] at b3
  have hR1 : |deriv R x| ≤ M_R := by simpa only [iteratedDeriv_one] using hMR 1 (by decide)
  have hR2 : |iteratedDeriv 2 R x| ≤ M_R := hMR 2 (by decide)
  have hR3 : |iteratedDeriv 3 R x| ≤ M_R := hMR 3 (by decide)
  refine ⟨hη_cd, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hcL]
    have h1 : |deriv (fun w => L (x, w)) (η x)| * |deriv η x| ≤ M_R + M_L := by
      rw [← abs_mul]
      have := abs_sub_abs_le_abs_sub (deriv (fun w => L (x, w)) (η x) * deriv η x) (deriv R x)
      rw [abs_sub_comm] at this
      linarith only [this, b1, hR1]
    nlinarith only [hLy, h1, abs_nonneg (deriv η x)]
  · rw [le_div_iff₀ hcL]
    have h2 : |deriv (fun w => L (x, w)) (η x)| * |iteratedDeriv 2 η x| ≤ M_R + M_L * (1 + |deriv η x|) ^ 2 := by
      rw [← abs_mul]
      have := abs_sub_abs_le_abs_sub (deriv (fun w => L (x, w)) (η x) * iteratedDeriv 2 η x) (iteratedDeriv 2 R x)
      rw [abs_sub_comm] at this
      linarith only [this, b2, hR2]
    nlinarith only [hLy, h2, abs_nonneg (iteratedDeriv 2 η x)]
  · rw [le_div_iff₀ hcL]
    have h3 : |deriv (fun w => L (x, w)) (η x)| * |iteratedDeriv 3 η x| ≤
        M_R + M_L * (1 + |deriv η x|) ^ 3 + 3 * M_L * (1 + |deriv η x|) * |iteratedDeriv 2 η x| := by
      rw [← abs_mul]
      have := abs_sub_abs_le_abs_sub (deriv (fun w => L (x, w)) (η x) * iteratedDeriv 3 η x) (iteratedDeriv 3 R x)
      rw [abs_sub_comm] at this
      linarith only [this, b3, hR3]
    nlinarith only [hLy, h3, abs_nonneg (iteratedDeriv 3 η x)]

/-! ### 3. `C^3` parametric smoothness of `Lfun`, `Phi`, `qHadamard`, `Rfun`, `Omod`, `Ftilde` -/

/-- The open domain `Ω_H ⊆ ℝ × ℝ × ℝ` where `Hfac x ρ (t * y) > 0` for all `t ∈ [0, 1]`. -/
def omegaH : Set (ℝ × ℝ × ℝ) :=
  {q : ℝ × ℝ × ℝ | ∀ t ∈ Icc (0 : ℝ) 1, 0 < Hfac q.1 q.2.1 (t * q.2.2)}

lemma isOpen_omegaH : IsOpen omegaH := by
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  have hcont : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => Hfac p.1.1 p.1.2.1 (p.2 * p.1.2.2)) := by
    unfold Hfac; fun_prop
  have hopen : IsOpen {p : (ℝ × ℝ × ℝ) × ℝ | 0 < Hfac p.1.1 p.1.2.1 (p.2 * p.1.2.2)} :=
    isOpen_lt continuous_const hcont
  have hsub : {q} ×ˢ Icc (0 : ℝ) 1 ⊆ {p : (ℝ × ℝ × ℝ) × ℝ | 0 < Hfac p.1.1 p.1.2.1 (p.2 * p.1.2.2)} := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    have hp' : p = q := mem_singleton_iff.mp hp
    rw [hp']; exact hq t ht
  obtain ⟨U, V, hUo, _, hUq, hVsub, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  exact ⟨U, fun p hp t ht => hprod (Set.mk_mem_prod hp (hVsub ht)), hUo, hUq (mem_singleton q)⟩

/-- `Lfun` is `C^3` jointly in `(x, ρ, y)` on `omegaH`. -/
lemma Lfun3_contDiffOn : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ => Lfun q.1 q.2.1 q.2.2) omegaH := by
  have hint_cd : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ => ∫ t in (0 : ℝ)..1, Real.sqrt (Hfac q.1 q.2.1 (t * q.2.2))) omegaH := by
    have hrew : (fun q : ℝ × ℝ × ℝ => ∫ t in (0 : ℝ)..1, Real.sqrt (Hfac q.1 q.2.1 (t * q.2.2))) =
        fun q : ℝ × ℝ × ℝ => ∫ t in Ioc (0 : ℝ) 1, Real.sqrt (Hfac q.1 q.2.1 (t * q.2.2)) := by
      ext q; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [hrew]
    refine ContDiffOn.parametric_integral isOpen_omegaH isCompact_Icc Ioc_subset_Icc_self ?_ (by simp)
    have hH_cd : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ × ℝ) × ℝ => Hfac p.1.1 p.1.2.1 (p.2 * p.1.2.2)) (omegaH ×ˢ Icc 0 1) := by
      unfold Hfac; fun_prop
    exact hH_cd.sqrt (fun p hp => (hp.1 p.2 hp.2).ne')
  unfold Lfun
  exact ((contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)).div_const 2).mul hint_cd

/-- Auxiliary function `Φ(x, ρ, w) = w * ∫_0^1 1 / sqrt(Hfac x ρ (t * w)) dt` for `Dfun`. -/
def PhiH (x ρ w : ℝ) : ℝ := w * ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (Hfac x ρ (t * w))

/-- `PhiH` is `C^3` jointly in `(x, ρ, w)` on `omegaH`. -/
lemma PhiH3_contDiffOn : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ => PhiH q.1 q.2.1 q.2.2) omegaH := by
  have hint_cd : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ => ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (Hfac q.1 q.2.1 (t * q.2.2))) omegaH := by
    have hrew : (fun q : ℝ × ℝ × ℝ => ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (Hfac q.1 q.2.1 (t * q.2.2))) =
        fun q : ℝ × ℝ × ℝ => ∫ t in Ioc (0 : ℝ) 1, 1 / Real.sqrt (Hfac q.1 q.2.1 (t * q.2.2)) := by
      ext q; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [hrew]
    refine ContDiffOn.parametric_integral isOpen_omegaH isCompact_Icc Ioc_subset_Icc_self ?_ (by simp)
    have hH_cd : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ × ℝ) × ℝ => Hfac p.1.1 p.1.2.1 (p.2 * p.1.2.2)) (omegaH ×ˢ Icc 0 1) := by
      unfold Hfac; fun_prop
    exact contDiffOn_const.div (hH_cd.sqrt (fun p hp => (hp.1 p.2 hp.2).ne'))
      (fun p hp => (Real.sqrt_pos.mpr (hp.1 p.2 hp.2)).ne')
  unfold PhiH
  exact (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)).mul hint_cd

/-- Norm of `iteratedFDeriv ℝ k` of a 2D slice `(x, y) ↦ F (x, ρ, y)` is bounded by `k! * C`
whenever `F` is `C^3` on an open set `U ∋ (x, ρ, y)` with `‖iteratedFDeriv ℝ i F (x, ρ, y)‖ ≤ C`
for all `i ≤ k`. -/
lemma norm_iteratedFDeriv_slice_le {F : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {k : ℕ} {x ρ y C : ℝ}
    (hUo : IsOpen U) (hU : (x, ρ, y) ∈ U) (hk : k ≤ 3) (hF : ContDiffOn ℝ 3 F U)
    (hC : ∀ i ≤ k, ‖iteratedFDeriv ℝ i F (x, ρ, y)‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (fun p : ℝ × ℝ => F (p.1, ρ, p.2)) (x, y)‖ ≤ (k.factorial : ℝ) * C := by
  let ι : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ |>.prod
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
  let φ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, ρ, p.2)
  have hφ_eq : φ = fun p => ι p + (0, ρ, 0) := by
    ext p <;> simp [φ, ι]
  have hφ_cd : ContDiff ℝ 3 φ := by
    rw [hφ_eq]; exact ι.contDiff.add contDiff_const
  have hι_norm : ‖ι‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
    simp only [ι, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', zero_apply, one_mul, Prod.norm_def, norm_zero]
    exact max_le (le_max_left _ _) (max_le (le_max_of_le_left (norm_nonneg _)) (le_max_right _ _))
  let s : Set (ℝ × ℝ) := φ ⁻¹' U
  have hso : IsOpen s := hUo.preimage hφ_cd.continuous
  have hxs : (x, y) ∈ s := hU
  have hfd_pt : ∀ p, HasFDerivAt φ ι p := fun p => by
    rw [hφ_eq]
    have h := ι.hasFDerivAt.add (hasFDerivAt_const (0, ρ, 0) p)
    rwa [add_zero] at h
  have hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i φ s (x, y)‖ ≤ (1 : ℝ) ^ i := by
    intro i hi _
    rw [iteratedFDerivWithin_of_isOpen i hso hxs, one_pow]
    rcases eq_or_lt_of_le hi with rfl | hi2
    · rw [norm_iteratedFDeriv_one, (hfd_pt (x, y)).fderiv]; exact hι_norm
    · have h0 : iteratedFDeriv ℝ i φ (x, y) = 0 := by
        have hfd : fderiv ℝ φ = fun _ => ι := funext fun p => (hfd_pt p).fderiv
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨j, rfl⟩
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨m, rfl⟩
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfd]
        rw [iteratedFDeriv_const_of_ne (by omega : m + 1 ≠ 0)]
        exact LinearIsometryEquiv.map_zero _
      rw [h0, norm_zero]; exact zero_le_one
  have hbd := norm_iteratedFDerivWithin_comp_le hF hφ_cd.contDiffOn
    (by exact_mod_cast hk : (k : WithTop ℕ∞) ≤ 3) hUo.uniqueDiffOn hso.uniqueDiffOn
    (mapsTo_preimage φ U) hxs
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hUo hU]; exact hC i hi)
    hD
  rw [one_pow, mul_one, iteratedFDerivWithin_of_isOpen k hso hxs] at hbd
  exact hbd

/-- General `C^3` derivative formula & bound for a parametric integral `I(s) = ∫ t in 0..1, t^a * g(t^b * s)`.
Here we prove it cleanly for `b = 1, a = 0` (`qHadamard`) and `b = 2, a = 2` (`Rfun`). -/
lemma qHadamard_contDiffOn_and_bounds {q : ℝ → ℝ} {ustar r M : ℝ} (_hr : 0 < r) (_hM : 0 ≤ M)
    (hq : ContDiffOn ℝ 4 q (Ioo (ustar - r) (ustar + r)))
    (hq_bd : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ u ∈ Ioo (ustar - r) (ustar + r), |iteratedDeriv k q u| ≤ M) :
    ContDiffOn ℝ 3 (qHadamard q ustar) (Ioo (-r) r) ∧
    ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ x ∈ Ioo (-r) r, |iteratedDeriv k (qHadamard q ustar) x| ≤ M := by
  have hq'_cd : ContDiffOn ℝ 3 (deriv q) (Ioo (ustar - r) (ustar + r)) := by
    have h4 : ContDiffOn ℝ ((3 : ℕ∞) + 1) q (Ioo (ustar - r) (ustar + r)) := hq
    exact ((contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mp h4).2.2.congr
      (fun u hu => (derivWithin_of_isOpen isOpen_Ioo hu).symm)
  have hmaps : ∀ p ∈ Ioo (-r) r ×ˢ Icc (0 : ℝ) 1, ustar + p.2 * p.1 ∈ Ioo (ustar - r) (ustar + r) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    constructor <;> nlinarith only [hx.1, hx.2, ht.1, ht.2]
  have hcd : ContDiffOn ℝ 3 (qHadamard q ustar) (Ioo (-r) r) := by
    have hrew : qHadamard q ustar = fun x => ∫ t in Ioc (0 : ℝ) 1, deriv q (ustar + t * x) := by
      ext x; unfold qHadamard; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [hrew]
    refine ContDiffOn.parametric_integral isOpen_Ioo isCompact_Icc Ioc_subset_Icc_self ?_ (by simp)
    exact hq'_cd.comp (by fun_prop : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => ustar + p.2 * p.1) _) hmaps
  -- Compute `iteratedDeriv k (qHadamard q ustar) x = ∫ t in 0..1, t^k * iteratedDeriv (k+1) q (ustar + t * x)`
  have hiter : ∀ k ≤ 3, ∀ x ∈ Ioo (-r) r,
      iteratedDeriv k (qHadamard q ustar) x =
        ∫ t in (0 : ℝ)..1, t ^ k * iteratedDeriv (k + 1) q (ustar + t * x) := by
    intro k hk
    induction k with
    | zero =>
      intro x _
      simp [qHadamard, iteratedDeriv_zero, iteratedDeriv_one]
    | succ j ih =>
      intro x hx
      have hev : iteratedDeriv j (qHadamard q ustar) =ᶠ[𝓝 x]
          (fun s => ∫ t in (0 : ℝ)..1, t ^ j * iteratedDeriv (j + 1) q (ustar + t * s)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
        exact ih (by omega) s hs
      rw [iteratedDeriv_succ, hev.deriv_eq]
      -- Differentiate under the integral sign using `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
      have hδ : 0 < min (x - (-r)) (r - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
      set ε := min (x - (-r)) (r - x) / 2
      have hε : 0 < ε := half_pos hδ
      have hball_in : ∀ s ∈ Metric.ball x ε, s ∈ Ioo (-r) r := by
        intro s hs
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        have h1 : ε ≤ (x - (-r)) / 2 := by simp only [ε]; linarith [min_le_left (x - (-r)) (r - x)]
        have h2 : ε ≤ (r - x) / 2 := by simp only [ε]; linarith [min_le_right (x - (-r)) (r - x)]
        exact ⟨by linarith, by linarith⟩
      have hq_j1_cont : ContinuousOn (iteratedDeriv (j + 1) q) (Ioo (ustar - r) (ustar + r)) := by
        have hle : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (by omega : j + 1 ≤ 4)
        exact (hq.continuousOn_iteratedDerivWithin hle isOpen_Ioo.uniqueDiffOn).congr
          fun u hu => (iteratedDerivWithin_of_isOpen isOpen_Ioo hu).symm
      have hq_j1_diff : DifferentiableOn ℝ (iteratedDeriv (j + 1) q) (Ioo (ustar - r) (ustar + r)) := by
        have hle : ((j + 1 : ℕ) : WithTop ℕ∞) < 4 := by exact_mod_cast (by omega : j + 1 < 4)
        exact (hq.differentiableOn_iteratedDerivWithin hle isOpen_Ioo.uniqueDiffOn).congr
          fun u hu => (iteratedDerivWithin_of_isOpen isOpen_Ioo hu).symm
      have hq_j2_cont : ContinuousOn (iteratedDeriv (j + 2) q) (Ioo (ustar - r) (ustar + r)) := by
        have hle : ((j + 2 : ℕ) : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (by omega : j + 2 ≤ 4)
        exact (hq.continuousOn_iteratedDerivWithin hle isOpen_Ioo.uniqueDiffOn).congr
          fun u hu => (iteratedDerivWithin_of_isOpen isOpen_Ioo hu).symm
      have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
        (F' := fun s t => t ^ (j + 1) * iteratedDeriv (j + 2) q (ustar + t * s))
        (Metric.ball_mem_nhds x hε)
        (by
          filter_upwards [Metric.ball_mem_nhds x hε] with s hs
          have hc : ContinuousOn (fun t : ℝ => t ^ j * iteratedDeriv (j + 1) q (ustar + t * s)) (Icc 0 1) :=
            (Continuous.continuousOn (by fun_prop)).mul
              (hq_j1_cont.comp (Continuous.continuousOn (by fun_prop))
                (fun t ht => hmaps (s, t) ⟨hball_in s hs, ht⟩))
          exact (hc.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
        (by
          have hc : ContinuousOn (fun t : ℝ => t ^ j * iteratedDeriv (j + 1) q (ustar + t * x)) (Icc 0 1) :=
            (Continuous.continuousOn (by fun_prop)).mul
              (hq_j1_cont.comp (Continuous.continuousOn (by fun_prop))
                (fun t ht => hmaps (x, t) ⟨hx, ht⟩))
          exact hc.intervalIntegrable_of_Icc zero_le_one)
        (by
          have hc : ContinuousOn (fun t : ℝ => t ^ (j + 1) * iteratedDeriv (j + 2) q (ustar + t * x)) (Icc 0 1) :=
            (Continuous.continuousOn (by fun_prop)).mul
              (hq_j2_cont.comp (Continuous.continuousOn (by fun_prop))
                (fun t ht => hmaps (x, t) ⟨hx, ht⟩))
          exact (hc.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
        (Filter.Eventually.of_forall fun t ht => fun s hs => by
          rw [uIoc_of_le zero_le_one] at ht
          have ht0 : 0 ≤ t := ht.1.le
          have ht1 : t ≤ 1 := ht.2
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht0]
          have hmem : j + 2 ∈ ({1, 2, 3, 4} : Finset ℕ) := by
            have : j ≤ 2 := by omega
            interval_cases j <;> decide
          have hb := hq_bd (j + 2) hmem (ustar + t * s) (hmaps (s, t) ⟨hball_in s hs, ht0, ht1⟩)
          calc t ^ (j + 1) * |iteratedDeriv (j + 2) q (ustar + t * s)|
              ≤ 1 * M := mul_le_mul (pow_le_one₀ ht0 ht1) hb (abs_nonneg _) zero_le_one
            _ = M := one_mul M)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun t ht => fun s hs => by
          rw [uIoc_of_le zero_le_one] at ht
          have hu : ustar + t * s ∈ Ioo (ustar - r) (ustar + r) := hmaps (s, t) ⟨hball_in s hs, ht.1.le, ht.2⟩
          have hd_q : HasDerivAt (iteratedDeriv (j + 1) q) (iteratedDeriv (j + 2) q (ustar + t * s)) (ustar + t * s) := by
            have h := (hq_j1_diff.differentiableAt (isOpen_Ioo.mem_nhds hu)).hasDerivAt
            rwa [← iteratedDeriv_succ (n := j + 1)] at h
          have hd_lin : HasDerivAt (fun s' => ustar + t * s') t s := by
            have h := (hasDerivAt_const s ustar).add ((hasDerivAt_id' s).const_mul t)
            refine h.congr_deriv ?_; ring
          have hcomp := (hd_q.comp s hd_lin).const_mul (t ^ j)
          refine hcomp.congr_deriv ?_; ring)
      exact hdiff.2.deriv
  refine ⟨hcd, fun k hk x hx => ?_⟩
  have hk3 : k ≤ 3 := by
    fin_cases hk <;> norm_num
  rw [hiter k hk3 x hx]
  have hbd_int : |∫ t in (0 : ℝ)..1, t ^ k * iteratedDeriv (k + 1) q (ustar + t * x)| ≤
      ∫ _t in (0 : ℝ)..1, M := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun t ht => ?_
    · have hle : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (by omega : k + 1 ≤ 4)
      have hqc : ContinuousOn (iteratedDeriv (k + 1) q) (Ioo (ustar - r) (ustar + r)) :=
        (hq.continuousOn_iteratedDerivWithin hle isOpen_Ioo.uniqueDiffOn).congr
          fun u hu => (iteratedDerivWithin_of_isOpen isOpen_Ioo hu).symm
      have hc : ContinuousOn (fun t : ℝ => ‖t ^ k * iteratedDeriv (k + 1) q (ustar + t * x)‖) (Icc 0 1) :=
        ((Continuous.continuousOn (by fun_prop)).mul
          (hqc.comp (Continuous.continuousOn (by fun_prop)) (fun t ht => hmaps (x, t) ⟨hx, ht⟩))).norm
      exact hc.intervalIntegrable_of_Icc zero_le_one
    · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht.1]
      have hmem : k + 1 ∈ ({1, 2, 3, 4} : Finset ℕ) := by
        interval_cases k <;> decide
      have hb := hq_bd (k + 1) hmem (ustar + t * x) (hmaps (x, t) ⟨hx, ht⟩)
      calc t ^ k * |iteratedDeriv (k + 1) q (ustar + t * x)|
          ≤ 1 * M := mul_le_mul (pow_le_one₀ ht.1 ht.2) hb (abs_nonneg _) zero_le_one
        _ = M := one_mul M
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hbd_int

/-- `C^3` regularity and derivative bounds for `R(x) = 2 * ∫ t in 0..1, t^2 * D(t^2 * x)`. -/
lemma Rfun_contDiffOn_and_bounds {D : ℝ → ℝ} {r M : ℝ} (_hr : 0 < r) (_hM : 0 ≤ M)
    (hD : ContDiffOn ℝ 3 D (Ioo (-r) r))
    (hD_bd : ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ x ∈ Ioo (-r) r, |iteratedDeriv k D x| ≤ M) :
    ContDiffOn ℝ 3 (fun x => 2 * ∫ t in (0 : ℝ)..1, t ^ 2 * D (t ^ 2 * x)) (Ioo (-r) r) ∧
    ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ x ∈ Ioo (-r) r,
      |iteratedDeriv k (fun s => 2 * ∫ t in (0 : ℝ)..1, t ^ 2 * D (t ^ 2 * s)) x| ≤ 2 * M := by
  have hmaps : ∀ p ∈ Ioo (-r) r ×ˢ Icc (0 : ℝ) 1, p.2 ^ 2 * p.1 ∈ Ioo (-r) r := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht2 : t ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg t, by nlinarith only [ht.1, ht.2]⟩
    constructor <;> nlinarith only [hx.1, hx.2, ht2.1, ht2.2]
  have hcd : ContDiffOn ℝ 3 (fun x => 2 * ∫ t in (0 : ℝ)..1, t ^ 2 * D (t ^ 2 * x)) (Ioo (-r) r) := by
    have hrew : (fun x => 2 * ∫ t in (0 : ℝ)..1, t ^ 2 * D (t ^ 2 * x)) =
        fun x => 2 * ∫ t in Ioc (0 : ℝ) 1, t ^ 2 * D (t ^ 2 * x) := by
      ext x; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [hrew]
    refine contDiffOn_const.mul (ContDiffOn.parametric_integral isOpen_Ioo isCompact_Icc Ioc_subset_Icc_self ?_ (by simp))
    exact (by fun_prop : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => p.2 ^ 2) _).mul
      (hD.comp (by fun_prop : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => p.2 ^ 2 * p.1) _) hmaps)
  have hiter : ∀ k ≤ 3, ∀ x ∈ Ioo (-r) r,
      iteratedDeriv k (fun s => 2 * ∫ t in (0 : ℝ)..1, t ^ 2 * D (t ^ 2 * s)) x =
        2 * ∫ t in (0 : ℝ)..1, t ^ (2 * k + 2) * iteratedDeriv k D (t ^ 2 * x) := by
    intro k hk
    induction k with
    | zero =>
      intro x _; simp [iteratedDeriv_zero]
    | succ j ih =>
      intro x hx
      have hev : iteratedDeriv j (fun s => 2 * ∫ t in (0 : ℝ)..1, t ^ 2 * D (t ^ 2 * s)) =ᶠ[𝓝 x]
          (fun s => 2 * ∫ t in (0 : ℝ)..1, t ^ (2 * j + 2) * iteratedDeriv j D (t ^ 2 * s)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
        exact ih (by omega) s hs
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hδ : 0 < min (x - (-r)) (r - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
      set ε := min (x - (-r)) (r - x) / 2
      have hε : 0 < ε := half_pos hδ
      have hball_in : ∀ s ∈ Metric.ball x ε, s ∈ Ioo (-r) r := by
        intro s hs
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        have h1 : ε ≤ (x - (-r)) / 2 := by simp only [ε]; linarith [min_le_left (x - (-r)) (r - x)]
        have h2 : ε ≤ (r - x) / 2 := by simp only [ε]; linarith [min_le_right (x - (-r)) (r - x)]
        exact ⟨by linarith, by linarith⟩
      have hD_j_cont : ContinuousOn (iteratedDeriv j D) (Ioo (-r) r) := by
        have hle : ((j : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (by omega : j ≤ 3)
        exact (hD.continuousOn_iteratedDerivWithin hle isOpen_Ioo.uniqueDiffOn).congr
          fun u hu => (iteratedDerivWithin_of_isOpen isOpen_Ioo hu).symm
      have hD_j_diff : DifferentiableOn ℝ (iteratedDeriv j D) (Ioo (-r) r) := by
        have hle : ((j : ℕ) : WithTop ℕ∞) < 3 := by exact_mod_cast (by omega : j < 3)
        exact (hD.differentiableOn_iteratedDerivWithin hle isOpen_Ioo.uniqueDiffOn).congr
          fun u hu => (iteratedDerivWithin_of_isOpen isOpen_Ioo hu).symm
      have hD_j1_cont : ContinuousOn (iteratedDeriv (j + 1) D) (Ioo (-r) r) := by
        have hle : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (by omega : j + 1 ≤ 3)
        exact (hD.continuousOn_iteratedDerivWithin hle isOpen_Ioo.uniqueDiffOn).congr
          fun u hu => (iteratedDerivWithin_of_isOpen isOpen_Ioo hu).symm
      have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
        (F' := fun s t => t ^ (2 * (j + 1) + 2) * iteratedDeriv (j + 1) D (t ^ 2 * s))
        (Metric.ball_mem_nhds x hε)
        (by
          filter_upwards [Metric.ball_mem_nhds x hε] with s hs
          have hc : ContinuousOn (fun t : ℝ => t ^ (2 * j + 2) * iteratedDeriv j D (t ^ 2 * s)) (Icc 0 1) :=
            (Continuous.continuousOn (by fun_prop)).mul
              (hD_j_cont.comp (Continuous.continuousOn (by fun_prop))
                (fun t ht => hmaps (s, t) ⟨hball_in s hs, ht⟩))
          exact (hc.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
        (by
          have hc : ContinuousOn (fun t : ℝ => t ^ (2 * j + 2) * iteratedDeriv j D (t ^ 2 * x)) (Icc 0 1) :=
            (Continuous.continuousOn (by fun_prop)).mul
              (hD_j_cont.comp (Continuous.continuousOn (by fun_prop))
                (fun t ht => hmaps (x, t) ⟨hx, ht⟩))
          exact hc.intervalIntegrable_of_Icc zero_le_one)
        (by
          have hc : ContinuousOn (fun t : ℝ => t ^ (2 * (j + 1) + 2) * iteratedDeriv (j + 1) D (t ^ 2 * x)) (Icc 0 1) :=
            (Continuous.continuousOn (by fun_prop)).mul
              (hD_j1_cont.comp (Continuous.continuousOn (by fun_prop))
                (fun t ht => hmaps (x, t) ⟨hx, ht⟩))
          exact (hc.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
        (Filter.Eventually.of_forall fun t ht => fun s hs => by
          rw [uIoc_of_le zero_le_one] at ht
          have ht0 : 0 ≤ t := ht.1.le
          have ht1 : t ≤ 1 := ht.2
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht0]
          have hmem : j + 1 ∈ ({0, 1, 2, 3} : Finset ℕ) := by
            have : j ≤ 2 := by omega
            interval_cases j <;> decide
          have hb := hD_bd (j + 1) hmem (t ^ 2 * s) (hmaps (s, t) ⟨hball_in s hs, ht0, ht1⟩)
          calc t ^ (2 * (j + 1) + 2) * |iteratedDeriv (j + 1) D (t ^ 2 * s)|
              ≤ 1 * M := mul_le_mul (pow_le_one₀ ht0 ht1) hb (abs_nonneg _) zero_le_one
            _ = M := one_mul M)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun t ht => fun s hs => by
          rw [uIoc_of_le zero_le_one] at ht
          have hu : t ^ 2 * s ∈ Ioo (-r) r := hmaps (s, t) ⟨hball_in s hs, ht.1.le, ht.2⟩
          have hd_D : HasDerivAt (iteratedDeriv j D) (iteratedDeriv (j + 1) D (t ^ 2 * s)) (t ^ 2 * s) := by
            have h := (hD_j_diff.differentiableAt (isOpen_Ioo.mem_nhds hu)).hasDerivAt
            rwa [← iteratedDeriv_succ (n := j)] at h
          have hd_lin : HasDerivAt (fun s' => t ^ 2 * s') (t ^ 2) s := by
            simpa using (hasDerivAt_id' s).const_mul (t ^ 2)
          have hcomp := (hd_D.comp s hd_lin).const_mul (t ^ (2 * j + 2))
          refine hcomp.congr_deriv ?_; ring)
      exact (hdiff.2.const_mul 2).deriv
  refine ⟨hcd, fun k hk x hx => ?_⟩
  have hk3 : k ≤ 3 := by fin_cases hk <;> norm_num
  rw [hiter k hk3 x hx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbd_int : |∫ t in (0 : ℝ)..1, t ^ (2 * k + 2) * iteratedDeriv k D (t ^ 2 * x)| ≤ M := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    have hle_M : ∫ t in (0 : ℝ)..1, ‖t ^ (2 * k + 2) * iteratedDeriv k D (t ^ 2 * x)‖ ≤ ∫ _t in (0 : ℝ)..1, M := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun t ht => ?_
      · have hle : ((k : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk3
        have hDc : ContinuousOn (iteratedDeriv k D) (Ioo (-r) r) :=
          (hD.continuousOn_iteratedDerivWithin hle isOpen_Ioo.uniqueDiffOn).congr
            fun u hu => (iteratedDerivWithin_of_isOpen isOpen_Ioo hu).symm
        have hc : ContinuousOn (fun t : ℝ => ‖t ^ (2 * k + 2) * iteratedDeriv k D (t ^ 2 * x)‖) (Icc 0 1) :=
          ((Continuous.continuousOn (by fun_prop)).mul
            (hDc.comp (Continuous.continuousOn (by fun_prop)) (fun t ht => hmaps (x, t) ⟨hx, ht⟩))).norm
        exact hc.intervalIntegrable_of_Icc zero_le_one
      · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht.1]
        have hb := hD_bd k hk (t ^ 2 * x) (hmaps (x, t) ⟨hx, ht⟩)
        calc t ^ (2 * k + 2) * |iteratedDeriv k D (t ^ 2 * x)|
            ≤ 1 * M := mul_le_mul (pow_le_one₀ ht.1 ht.2) hb (abs_nonneg _) zero_le_one
          _ = M := one_mul M
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hle_M
  linarith only [hbd_int]

/-- `Omod` is `C^3` on the open oscillatory region `{(u, z) | u > 0 ∧ |z| < 2 √u}`. -/
lemma Omod_contDiffOn3 :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ => Omod p.1 p.2) {p : ℝ × ℝ | 0 < p.1 ∧ |p.2| < 2 * Real.sqrt p.1} := by
  intro p hp
  have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ |q.2| < 2 * Real.sqrt q.1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) (continuous_const.mul (Real.continuous_sqrt.comp continuous_fst)))
  refine ContDiffAt.contDiffWithinAt ?_
  have hev : (fun q : ℝ × ℝ => Omod q.1 q.2) =ᶠ[𝓝 p]
      (fun q : ℝ × ℝ => q.1 * (Real.arccos (q.2 / (2 * Real.sqrt q.1)) -
        (q.2 / (2 * Real.sqrt q.1)) * Real.sqrt (1 - (q.2 / (2 * Real.sqrt q.1)) ^ 2))) := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact Omod_eq_arccos hq.1 hq.2.le
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have ht_abs : |p.2 / (2 * Real.sqrt p.1)| < 1 := by
    have h2s : 0 < 2 * Real.sqrt p.1 := by have := hp.1; positivity
    rw [abs_div, abs_of_pos h2s, div_lt_one h2s]; exact hp.2
  have hsq1 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ => Real.sqrt q.1) p :=
    contDiffAt_fst.sqrt hp.1.ne'
  have ht_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ => q.2 / (2 * Real.sqrt q.1)) p :=
    contDiffAt_snd.div (contDiffAt_const.mul hsq1) (by have := hp.1; positivity)
  have h1mt : 0 < 1 - (p.2 / (2 * Real.sqrt p.1)) ^ 2 := by
    have := abs_lt.mp ht_abs; nlinarith only [this.1, this.2]
  have harc_base : ContDiffAt ℝ 3 Real.arccos (p.2 / (2 * Real.sqrt p.1)) :=
    Real.contDiffAt_arccos (abs_lt.mp ht_abs).1.ne' (abs_lt.mp ht_abs).2.ne
  have harc : ContDiffAt ℝ 3 (Real.arccos ∘ fun q : ℝ × ℝ => q.2 / (2 * Real.sqrt q.1)) p :=
    harc_base.comp p ht_cd
  have hsq2 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ => Real.sqrt (1 - (q.2 / (2 * Real.sqrt q.1)) ^ 2)) p :=
    (contDiffAt_const.sub (ht_cd.pow 2)).sqrt h1mt.ne'
  exact contDiffAt_fst.mul (harc.sub (ht_cd.mul hsq2))

/-- `Ftilde` is `C^3` on the open forbidden region `{(u, z) | z > 0 ∧ 4 u < z^2}`. -/
lemma Ftilde_contDiffOn3 :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ => Ftilde p.1 p.2) {p : ℝ × ℝ | 0 < p.2 ∧ 4 * p.1 < p.2 ^ 2} := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  unfold Ftilde
  have hsq : ContDiffAt ℝ 3 (fun q : ℝ × ℝ => Real.sqrt (q.2 ^ 2 - 4 * q.1)) p :=
    ((contDiffAt_snd.pow 2).sub (contDiffAt_const.mul contDiffAt_fst)).sqrt (by linarith [hp.2])
  have hlog : ContDiffAt ℝ 3 (fun q : ℝ × ℝ => Real.log (q.2 + Real.sqrt (q.2 ^ 2 - 4 * q.1))) p :=
    (contDiffAt_snd.add hsq).log (by have := hp.1; positivity : 0 < p.2 + Real.sqrt (p.2 ^ 2 - 4 * p.1)).ne'
  fun_prop

end FormalResearch.JacobiEigenvectors.Charts
