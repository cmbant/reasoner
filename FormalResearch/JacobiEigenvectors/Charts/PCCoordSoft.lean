module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Setting.JacobiFamily
public import FormalResearch.JacobiEigenvectors.Charts.SoftParabolicCylinder
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordAnalytic
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordMoser
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordOuter
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordInner
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWT

/-!
# Paper J, Phase II (WP4): Soft-edge parabolic-cylinder coordinate `zeta`, shifts `mu_0, mu_2`, and corrector `B_1`

Source: Paper J `charts.tex` `lem:cha-PCcoord` (`eq:cha-zeta`, `eq:cha-mu0`, `eq:cha-mu2r`,
`eq:cha-weberOlver`, `eq:cha-defect-odd`), `app_engine.tex`, `app_smooth.tex` (`thm:smo-MPS`,
`thm:smo-WT2`, `thm:smo-TPC`).

## Headlines

* `exists_soft_pc_coord` (Goal 1, `lem:cha-PCcoord` (1), `thm:smo-MPS`): from `HypOn F K` and
  `PrincipalReg F K 8` on a compact parameter set `K`, constructs `zeta(μ, α, x)` and `mu0(μ, α)`
  discharging all `zeta`/`mu_0` fields of `SoftEdgeCore` (`Charts/SoftParabolicCylinder.lean`):
  `zeta_deriv`, `zeta_alpha`, `muS_bd` (`r = 0`), `zeta_far`, `zeta_far_out`, `zeta_sign_out`,
  `mu0_zero`, `mu0_deriv`, `mu0_slope`, `mu0_S0`, `delta0_small`, `zeta_T`, together with `C^3`
  regularity in `x` with uniform bounds on `[-2 η, 2 η]`, joint continuity, and the exact
  dispersion identity.
* `exists_soft_pc_shift_corr` (Goal 2, `lem:cha-PCcoord` (2), `thm:smo-TPC` at first order):
  given `mu0` and a `C^3` first-order forcing `f2(μ, α, z)`, constructs the first-order shift
  `mu2(μ, α)` and bounded corrector `B1hat(μ, α, z)` solving
  `(z^2 - 4 μ_0) ∂_z B̂_1 + z B̂_1 = f_2 + 2 μ_2`, with uniform bounds on `|μ_2|`, `|B̂_1|`,
  `|∂_z B̂_1|` (`muS_bd` for `r = 1`), joint continuity, and uniqueness for `α ≥ 0`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

/-- Packaged outer continuation and glued `C^3` coordinate on `Icc (-2 * η) (2 * η)`. -/
private structure SoftPCGlued {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    (K : Set Par) (η : ℝ) (uc : Par → ℝ) (S : SoftPCInner F K η uc) where
  e_hi : ℝ
  Υ_max : ℝ
  Υ_lo : ℝ
  dm : ℝ
  dp : ℝ
  C3 : ℝ
  ζ_col : Par → ℝ → ℝ → ℝ
  he_lt : S.e_lo < e_hi
  hΥ_max_ge1 : 1 ≤ Υ_max
  hΥ_lo_gt1 : 1 < Υ_lo
  hdm_pos : 0 < dm
  hdm_le_dp : dm ≤ dp
  hC3_nn : 0 ≤ C3
  hE0_ub : ∀ μ ∈ K, ∀ x ∈ Icc (-2 * η) (2 * η), E0 F.L (F.G 0 μ) (uc μ + x) ≤ e_hi
  hΥ0_ub : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-2 * η) (2 * η),
    (F.bandHi μ - α - F.B 0 μ (uc μ + x)) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))) ≤ Υ_max
  hΥ0_out_lb : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-2 * η) (2 * η), S.x_in / 2 ≤ |x| →
    Υ_lo ≤ (F.bandHi μ - α - F.B 0 μ (uc μ + x)) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x)))
  hζc_cd : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ContDiffOn ℝ 3 (ζ_col μ α) (Icc (-2 * η) (2 * η))
  hζc_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ i ≤ 3, ∀ x ∈ Icc (-2 * η) (2 * η),
    |iteratedDerivWithin i (ζ_col μ α) (Icc (-2 * η) (2 * η)) x| ≤ C3
  hζc_cont : ContinuousOn (fun p : Par × ℝ × ℝ => ζ_col p.1 p.2.1 p.2.2)
    (K ×ˢ Icc (-S.δ0) S.δ0 ×ˢ Icc (-2 * η) (2 * η))
  hζc_M : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-S.x_in) S.x_in,
    ζ_col μ α x = S.ζ_in μ α x
  hζ_col_slope : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-2 * η) (2 * η),
    dm ≤ derivWithin (ζ_col μ α) (Icc (-2 * η) (2 * η)) x ∧
    derivWithin (ζ_col μ α) (Icc (-2 * η) (2 * η)) x ≤ dp
  hζ_col_disp_out : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-2 * η) (2 * η),
    S.x_in / 2 ≤ |x| →
    4 * S.μ₀_loc μ α ≤ ζ_col μ α x ^ 2 ∧
    (1 / 2 : ℝ) * Real.sqrt (ζ_col μ α x ^ 2 - 4 * S.μ₀_loc μ α) *
      derivWithin (ζ_col μ α) (Icc (-2 * η) (2 * η)) x =
      arccoshR ((F.bandHi μ - α - F.B 0 μ (uc μ + x)) /
        (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))))

set_option maxHeartbeats 600000 in
/-- Constructs the outer action continuations `ζ_R`, `ζ_L` and glues them with `S.ζ_in`
into a single `C^3` coordinate `ζ_col` on `Icc (-2 * η) (2 * η)`. -/
private lemma build_soft_pc_glued {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hKne : K.Nonempty) (hR : PrincipalReg F K 8)
    {η : ℝ} (hη : 0 < η) {uc : Par → ℝ}
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (hucη : ∀ μ ∈ K, 0 < uc μ - 2 * η ∧ uc μ + 2 * η < F.L)
    (S : SoftPCInner F K η uc) :
    Nonempty (SoftPCGlued F K η uc S) := by
  have h2η : -2 * η < 2 * η := by linarith
  have hsubδ0 : Icc (-S.δ0) S.δ0 ⊆ Icc (-S.α1) S.α1 := Icc_subset_Icc (by linarith [S.hδ0_α1]) S.hδ0_α1
  set KP0 := K ×ˢ Icc (-S.δ0) S.δ0
  have hKP0_comp : IsCompact KP0 := hK.prod isCompact_Icc
  have hKP0_ne : KP0.Nonempty := hKne.prod ⟨0, by constructor <;> linarith [S.hδ0_pos]⟩
  have hsh_J : JointC K (-2 * η) (2 * η) 3 (fun μ x => uc μ + x) :=
    (JointC.const h2η 3 S.huc_cont).add h2η (JointC.id h2η 3)
  have hG0_J : JointC K (-2 * η) (2 * η) 3 (fun μ x => F.G 0 μ (uc μ + x)) :=
    JointC.comp h2η F.L_pos (JointC.of_le (by omega) (⟨hR.1.1, hR.1.2⟩ : JointC K 0 F.L 8 (F.G 0)))
      hsh_J (fun μ hμ x hx => by have h1 := hucη μ hμ; exact ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩)
  have hB0_J : JointC K (-2 * η) (2 * η) 3 (fun μ x => F.B 0 μ (uc μ + x)) :=
    JointC.comp h2η F.L_pos (JointC.of_le (by omega) (⟨hR.2.1, hR.2.2⟩ : JointC K 0 F.L 8 (F.B 0)))
      hsh_J (fun μ hμ x hx => by have h1 := hucη μ hμ; exact ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩)
  have hE0_J : JointC K (-2 * η) (2 * η) 3 (fun μ x => E0 F.L (F.G 0 μ) (uc μ + x)) :=
    (hsh_J.mul h2η ((JointC.const h2η 3 (continuousOn_const (c := F.L))).sub h2η hsh_J)).mul h2η hG0_J
  obtain ⟨pEmax, hpEmax_mem, hpEmax⟩ := (hK.prod (isCompact_Icc (a := -2 * η) (b := 2 * η))).exists_isMaxOn
    (hKne.prod ⟨0, by constructor <;> linarith⟩) hE0_J.continuousOn
  set e_hi := E0 F.L (F.G 0 pEmax.1) (uc pEmax.1 + pEmax.2) + 1
  have he_lt : S.e_lo < e_hi := by
    have := S.hE0_lb pEmax.1 hpEmax_mem.1 pEmax.2 hpEmax_mem.2; dsimp only [e_hi]; linarith
  have hE0_ub : ∀ μ ∈ K, ∀ x ∈ Icc (-2 * η) (2 * η), E0 F.L (F.G 0 μ) (uc μ + x) ≤ e_hi := fun μ hμ x hx => by
    have := isMaxOn_iff.mp hpEmax (μ, x) ⟨hμ, hx⟩; dsimp only [e_hi]; linarith
  set Υ0 : Par → ℝ → ℝ → ℝ := fun μ α x =>
    (F.bandHi μ - α - F.B 0 μ (uc μ + x)) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x)))
  have hΥ0_J : JointC KP0 (-2 * η) (2 * η) 3 (fun p x => Υ0 p.1 p.2 x) := by
    have hnum : JointC KP0 (-2 * η) (2 * η) 3 (fun p x => F.bandHi p.1 - p.2 - F.B 0 p.1 (uc p.1 + x)) := by
      have h1 : JointC KP0 (-2 * η) (2 * η) 3 (fun p _ => F.bandHi p.1 - p.2) :=
        JointC.const h2η 3 ((S.hhi_cont.comp (continuousOn_fst (s := KP0)) (fun p hp => hp.1)).sub continuousOn_snd)
      have h2 : JointC KP0 (-2 * η) (2 * η) 3 (fun p x => F.B 0 p.1 (uc p.1 + x)) :=
        ⟨fun p hp => hB0_J.1 p.1 hp.1, fun i hi =>
          ((hB0_J.2 i hi).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
            (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ KP0 ×ˢ Icc (-2 * η) (2 * η)) => ⟨hq.1.1, hq.2⟩)).congr (fun _ _ => rfl)⟩
      exact h1.sub h2η h2
    have hden_inv : JointC KP0 (-2 * η) (2 * η) 3 (fun p x => (2 * Real.sqrt (E0 F.L (F.G 0 p.1) (uc p.1 + x)))⁻¹) := by
      have hE_p : JointC KP0 (-2 * η) (2 * η) 3 (fun p x => E0 F.L (F.G 0 p.1) (uc p.1 + x)) :=
        ⟨fun p hp => hE0_J.1 p.1 hp.1, fun i hi =>
          ((hE0_J.2 i hi).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
            (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ KP0 ×ˢ Icc (-2 * η) (2 * η)) => ⟨hq.1.1, hq.2⟩)).congr (fun _ _ => rfl)⟩
      have hEp12 := JointC.comp_fixed h2η he_lt (contDiffOn_rpow_const_pos (p := -(1 / 2 : ℝ)) S.he_lo_pos 3)
        hE_p (fun p hp x hx => ⟨S.hE0_lb p.1 hp.1 x hx, hE0_ub p.1 hp.1 x hx⟩)
      refine ((JointC.const h2η 3 (continuousOn_const (c := (1 / 2 : ℝ)))).mul h2η hEp12).congr (fun p hp x hx => ?_)
      have hEp : 0 < E0 F.L (F.G 0 p.1) (uc p.1 + x) := lt_of_lt_of_le S.he_lo_pos (S.hE0_lb p.1 hp.1 x hx)
      rw [Real.rpow_neg hEp.le, ← Real.sqrt_eq_rpow]; ring
    exact (hnum.mul h2η hden_inv).congr (fun _ _ _ _ => by dsimp only [Υ0]; rw [div_eq_mul_inv])
  obtain ⟨qΥmax, _, hqΥmax⟩ := (hKP0_comp.prod (isCompact_Icc (a := -2 * η) (b := 2 * η))).exists_isMaxOn
    (hKP0_ne.prod ⟨0, by constructor <;> linarith⟩) hΥ0_J.continuousOn
  set Υ_max := max 2 (Υ0 qΥmax.1.1 qΥmax.1.2 qΥmax.2 + 1)
  have hΥ_max_ge1 : 1 ≤ Υ_max := le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_left _ _)
  have hΥ0_ub : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-2 * η) (2 * η), Υ0 μ α x ≤ Υ_max := fun μ hμ α hα x hx => by
    have := isMaxOn_iff.mp hqΥmax ((μ, α), x) ⟨⟨hμ, hα⟩, hx⟩
    exact (by linarith : Υ0 μ α x ≤ Υ0 qΥmax.1.1 qΥmax.1.2 qΥmax.2 + 1).trans (le_max_right _ _)
  set Υ_lo := 1 + S.γ_gap / (4 * Real.sqrt e_hi)
  have he_hi_pos : 0 < e_hi := lt_trans S.he_lo_pos he_lt
  have hΥ_lo_gt1 : 1 < Υ_lo := by
    have hγ := S.hγ_gap_pos
    have : 0 < S.γ_gap / (4 * Real.sqrt e_hi) := by positivity
    dsimp only [Υ_lo]; linarith
  have hΥ0_out_lb : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-2 * η) (2 * η), S.x_in / 2 ≤ |x| →
      Υ_lo ≤ Υ0 μ α x := by
    intro μ hμ α hα x hx hxabs
    have hu_in : uc μ + x ∈ Icc 0 F.L := ⟨by linarith [(hucη μ hμ).1, hx.1], by linarith [(hucη μ hμ).2, hx.2]⟩
    have hgp := S.hgap μ hμ (uc μ + x) hu_in (by simpa only [add_sub_cancel_left] using hxabs)
    rw [(huc_spec μ hμ).2.2] at hgp
    have hEpos : 0 < E0 F.L (F.G 0 μ) (uc μ + x) := lt_of_lt_of_le S.he_lo_pos (S.hE0_lb μ hμ x hx)
    have hEub : Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x)) ≤ Real.sqrt e_hi := Real.sqrt_le_sqrt (hE0_ub μ hμ x hx)
    have hden_pos : 0 < 2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x)) := by positivity
    have hf : fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x) =
        F.B 0 μ (uc μ + x) + 2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x)) := rfl
    have hnum_ge : 2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x)) + S.γ_gap / 2 ≤
        F.bandHi μ - α - F.B 0 μ (uc μ + x) := by linarith [hgp, hα.2, S.hδ0_gap]
    have h1 : 1 + S.γ_gap / (4 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))) ≤ Υ0 μ α x := by
      dsimp only [Υ0]; rw [le_div_iff₀ hden_pos]
      have : S.γ_gap / (4 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))) * (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))) =
          S.γ_gap / 2 := by field_simp [Real.sqrt_pos.mpr hEpos |>.ne']; ring
      linarith
    have h2 : S.γ_gap / (4 * Real.sqrt e_hi) ≤ S.γ_gap / (4 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))) :=
      div_le_div_of_nonneg_left S.hγ_gap_pos.le (by positivity) (by linarith)
    dsimp only [Υ_lo]; linarith
  have hΥ_lt : Υ_lo < Υ_max + 1 := by
    have hp := hKP0_ne.some_mem
    have hlo := hΥ0_out_lb hKP0_ne.some.1 hp.1 hKP0_ne.some.2 hp.2 (2 * η) (right_mem_Icc.mpr h2η.le)
      (by rw [abs_of_pos (by linarith)]; linarith [S.hx_in_η])
    have hub := hΥ0_ub hKP0_ne.some.1 hp.1 hKP0_ne.some.2 hp.2 (2 * η) (right_mem_Icc.mpr h2η.le)
    linarith
  set ψ : Par → ℝ → ℝ → ℝ := fun μ α x => arccoshR (Υ0 μ α x)
  have hxR_lt : S.x_in / 2 < 2 * η := by linarith [S.hx_in_η]
  have hxL_lt : -2 * η < -S.x_in / 2 := by linarith [S.hx_in_η]
  have hψR_J : JointC KP0 (S.x_in / 2) (2 * η) 3 (fun p x => ψ p.1 p.2 x) :=
    JointC.comp_fixed hxR_lt hΥ_lt (arccoshR_contDiffOn hΥ_lo_gt1 3)
      (hΥ0_J.subinterval hxR_lt (by linarith [S.hx_in_pos]) le_rfl)
      (fun p hp x hx => ⟨hΥ0_out_lb p.1 hp.1 p.2 hp.2 x ⟨by linarith [hx.1, S.hx_in_pos], hx.2⟩
        (by rw [abs_of_pos (by linarith [hx.1, S.hx_in_pos])]; exact hx.1),
        by linarith [hΥ0_ub p.1 hp.1 p.2 hp.2 x ⟨by linarith [hx.1, S.hx_in_pos], hx.2⟩]⟩)
  have hψL_J : JointC KP0 (-2 * η) (-S.x_in / 2) 3 (fun p x => ψ p.1 p.2 x) :=
    JointC.comp_fixed hxL_lt hΥ_lt (arccoshR_contDiffOn hΥ_lo_gt1 3)
      (hΥ0_J.subinterval hxL_lt le_rfl (by linarith [S.hx_in_pos]))
      (fun p hp x hx => ⟨hΥ0_out_lb p.1 hp.1 p.2 hp.2 x ⟨hx.1, by linarith [hx.2, S.hx_in_pos]⟩
        (by rw [abs_of_neg (by linarith [hx.2, S.hx_in_pos])]; linarith [hx.2]),
        by linarith [hΥ0_ub p.1 hp.1 p.2 hp.2 x ⟨hx.1, by linarith [hx.2, S.hx_in_pos]⟩]⟩)
  set ψ_lo := arccoshR Υ_lo
  have hψ_lo_pos : 0 < ψ_lo := by
    dsimp only [ψ_lo, arccoshR]
    refine Real.log_pos ?_
    have : 0 < Real.sqrt (Υ_lo ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith only [hΥ_lo_gt1])
    linarith
  have hψ_lb : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-2 * η) (2 * η), S.x_in / 2 ≤ |x| →
      ψ_lo ≤ ψ μ α x := by
    intro μ hμ α hα x hx hxabs
    have hge := hΥ0_out_lb μ hμ α hα x hx hxabs
    dsimp only [ψ, ψ_lo, arccoshR]
    refine Real.log_le_log (by linarith [Real.sqrt_nonneg (Υ_lo ^ 2 - 1)]) ?_
    have hsq : Real.sqrt (Υ_lo ^ 2 - 1) ≤ Real.sqrt (Υ0 μ α x ^ 2 - 1) :=
      Real.sqrt_le_sqrt (by nlinarith only [hge, hΥ_lo_gt1])
    linarith
  -- Step 7: Outer continuations `A_R`, `A_L`, `ζ_R`, `ζ_L`
  set A_R : Par → ℝ → ℝ → ℝ := fun μ α x =>
    modelOutAct S.z_lo (S.μ₀_loc μ α) (S.ζ_in μ α S.x_in) + ∫ s in S.x_in..x, ψ μ α s
  set A_L : Par → ℝ → ℝ → ℝ := fun μ α x =>
    modelOutAct S.z_lo (S.μ₀_loc μ α) (-S.ζ_in μ α (-S.x_in)) + ∫ s in x..(-S.x_in), ψ μ α s
  have hAR_overlap : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (S.x_in / 2) S.x_in,
      A_R μ α x = modelOutAct S.z_lo (S.μ₀_loc μ α) (S.ζ_in μ α x) := by
    intro μ hμ α hα x hx
    have hF_d : ∀ s ∈ Icc (S.x_in / 2) S.x_in,
        HasDerivWithinAt (fun y => modelOutAct S.z_lo (S.μ₀_loc μ α) (S.ζ_in μ α y)) (ψ μ α s)
          (Icc (S.x_in / 2) S.x_in) s := by
      intro s hs
      have hzs : S.z_lo ≤ S.ζ_in μ α s := S.hζin_pos_R μ hμ α hα s hs
      have hmod_d : HasDerivAt (modelOutAct S.z_lo (S.μ₀_loc μ α))
          ((1 / 2 : ℝ) * Real.sqrt (S.ζ_in μ α s ^ 2 - 4 * S.μ₀_loc μ α)) (S.ζ_in μ α s) := by
        have h1 := hasDerivWithinAt_integral_right_Icc (a := 3 * S.z_lo / 4) (b := S.ζ_in μ α s + 1)
          (c := S.z_lo) (x := S.ζ_in μ α s) (g := fun ξ => (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * S.μ₀_loc μ α))
          ⟨by linarith [S.hz_lo_pos], by linarith [hzs]⟩ (by fun_prop) ⟨by linarith [S.hz_lo_pos, hzs], by linarith⟩
        exact h1.hasDerivAt (Icc_mem_nhds (by linarith [S.hz_lo_pos, hzs]) (by linarith))
      have hζd : HasDerivWithinAt (S.ζ_in μ α) (derivWithin (S.ζ_in μ α) (Icc (-S.x_in) S.x_in) s)
          (Icc (S.x_in / 2) S.x_in) s :=
        ((((S.hζin_cd μ hμ α (hsubδ0 hα)).of_le (by norm_num)).differentiableOn one_ne_zero s
          ⟨by linarith [hs.1, S.hx_in_pos], hs.2⟩).hasDerivWithinAt).mono (Icc_subset_Icc (by linarith [S.hx_in_pos]) le_rfl)
      have hcomp := hmod_d.comp_hasDerivWithinAt s hζd
      have hsM : s ∈ Icc (-S.x_in) S.x_in := ⟨by linarith [hs.1, S.hx_in_pos], hs.2⟩
      have ht2 := S.ht2_ge_overlap μ hμ α hα s hsM (by rw [abs_of_pos (by linarith [hs.1, S.hx_in_pos])]; exact hs.1)
      rw [(S.hζin_disp_ge μ hμ α hα s hsM ht2).2] at hcomp
      exact hcomp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
      (HasDerivWithinAt.continuousOn (fun s hs => (hF_d s ⟨hx.1.trans hs.1, hs.2⟩).mono (Icc_subset_Icc hx.1 le_rfl)))
      (fun s hs => (hF_d s ⟨hx.1.trans hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds (lt_of_le_of_lt hx.1 hs.1) hs.2))
      (((hψR_J.1 (μ, α) ⟨hμ, hα⟩).continuousOn.mono (by rw [uIcc_of_le hx.2]; exact Icc_subset_Icc hx.1 (by linarith [S.hx_in_η]))).intervalIntegrable)
    dsimp only [A_R]; rw [intervalIntegral.integral_symm x S.x_in, hftc]; ring
  have hAL_overlap : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-S.x_in) (-S.x_in / 2),
      A_L μ α x = modelOutAct S.z_lo (S.μ₀_loc μ α) (-S.ζ_in μ α x) := by
    intro μ hμ α hα x hx
    have hF_d : ∀ s ∈ Icc (-S.x_in) (-S.x_in / 2),
        HasDerivWithinAt (fun y => modelOutAct S.z_lo (S.μ₀_loc μ α) (-S.ζ_in μ α y)) (-ψ μ α s)
          (Icc (-S.x_in) (-S.x_in / 2)) s := by
      intro s hs
      have hzs : S.z_lo ≤ -S.ζ_in μ α s := by linarith [S.hζin_neg_L μ hμ α hα s hs]
      have hmod_d : HasDerivAt (modelOutAct S.z_lo (S.μ₀_loc μ α))
          ((1 / 2 : ℝ) * Real.sqrt ((-S.ζ_in μ α s) ^ 2 - 4 * S.μ₀_loc μ α)) (-S.ζ_in μ α s) := by
        have h1 := hasDerivWithinAt_integral_right_Icc (a := 3 * S.z_lo / 4) (b := -S.ζ_in μ α s + 1)
          (c := S.z_lo) (x := -S.ζ_in μ α s) (g := fun ξ => (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * S.μ₀_loc μ α))
          ⟨by linarith [S.hz_lo_pos], by linarith [hzs]⟩ (by fun_prop) ⟨by linarith [S.hz_lo_pos, hzs], by linarith⟩
        exact h1.hasDerivAt (Icc_mem_nhds (by linarith [S.hz_lo_pos, hzs]) (by linarith))
      have hζd : HasDerivWithinAt (fun y => -S.ζ_in μ α y) (-derivWithin (S.ζ_in μ α) (Icc (-S.x_in) S.x_in) s)
          (Icc (-S.x_in) (-S.x_in / 2)) s :=
        (((((S.hζin_cd μ hμ α (hsubδ0 hα)).of_le (by norm_num)).differentiableOn one_ne_zero s
          ⟨hs.1, by linarith [hs.2, S.hx_in_pos]⟩).hasDerivWithinAt).mono (Icc_subset_Icc le_rfl (by linarith [S.hx_in_pos]))).neg
      have hcomp := hmod_d.comp_hasDerivWithinAt s hζd
      refine hcomp.congr_deriv ?_
      have hsM : s ∈ Icc (-S.x_in) S.x_in := ⟨hs.1, by linarith [hs.2, S.hx_in_pos]⟩
      have ht2 := S.ht2_ge_overlap μ hμ α hα s hsM (by rw [abs_of_neg (by linarith [hs.2, S.hx_in_pos])]; linarith [hs.2])
      have h1 := (S.hζin_disp_ge μ hμ α hα s hsM ht2).2
      rw [neg_sq]; linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (HasDerivWithinAt.continuousOn (fun s hs => (hF_d s ⟨hs.1, hs.2.trans hx.2⟩).mono (Icc_subset_Icc le_rfl hx.2)))
      (fun s hs => (hF_d s ⟨hs.1.le, hs.2.le.trans hx.2⟩).hasDerivAt (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 hx.2)))
      ((((hψL_J.1 (μ, α) ⟨hμ, hα⟩).continuousOn.neg).mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc (by linarith [S.hx_in_η]) hx.2)).intervalIntegrable)
    dsimp only [A_L]
    rw [intervalIntegral.integral_neg] at hftc
    rw [intervalIntegral.integral_symm (-S.x_in) x]; linarith
  have hAR_nn : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (S.x_in / 2) (2 * η), 0 ≤ A_R μ α x := by
    intro μ hμ α hα x hx
    rcases le_total x S.x_in with hle | hge
    · rw [hAR_overlap μ hμ α hα x ⟨hx.1, hle⟩]
      exact intervalIntegral.integral_nonneg (S.hζin_pos_R μ hμ α hα x ⟨hx.1, hle⟩) (fun _ _ => by positivity)
    · have h0 : 0 ≤ modelOutAct S.z_lo (S.μ₀_loc μ α) (S.ζ_in μ α S.x_in) :=
        intervalIntegral.integral_nonneg (S.hζin_pos_R μ hμ α hα S.x_in ⟨by linarith [S.hx_in_pos], le_rfl⟩) (fun _ _ => by positivity)
      have h1 : 0 ≤ ∫ s in S.x_in..x, ψ μ α s :=
        intervalIntegral.integral_nonneg hge (fun s hs =>
          (hψ_lo_pos.le.trans (hψ_lb μ hμ α hα s ⟨by linarith [hs.1, S.hx_in_pos], hs.2.trans hx.2⟩
            (by rw [abs_of_pos (by linarith [hs.1, S.hx_in_pos])]; linarith [hs.1, S.hx_in_pos]))))
      dsimp only [A_R]; linarith
  have hAL_nn : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-2 * η) (-S.x_in / 2), 0 ≤ A_L μ α x := by
    intro μ hμ α hα x hx
    rcases le_total (-S.x_in) x with hge | hle
    · rw [hAL_overlap μ hμ α hα x ⟨hge, hx.2⟩]
      exact intervalIntegral.integral_nonneg (by linarith [S.hζin_neg_L μ hμ α hα x ⟨hge, hx.2⟩]) (fun _ _ => by positivity)
    · have h0 : 0 ≤ modelOutAct S.z_lo (S.μ₀_loc μ α) (-S.ζ_in μ α (-S.x_in)) :=
        intervalIntegral.integral_nonneg (by linarith [S.hζin_neg_L μ hμ α hα (-S.x_in) ⟨le_rfl, by linarith [S.hx_in_pos]⟩]) (fun _ _ => by positivity)
      have h1 : 0 ≤ ∫ s in x..(-S.x_in), ψ μ α s :=
        intervalIntegral.integral_nonneg hle (fun s hs =>
          (hψ_lo_pos.le.trans (hψ_lb μ hμ α hα s ⟨hx.1.trans hs.1, by linarith [hs.2, S.hx_in_pos]⟩
            (by rw [abs_of_neg (by linarith [hs.2, S.hx_in_pos])]; linarith [hs.2, S.hx_in_pos]))))
      dsimp only [A_L]; linarith
  obtain ⟨MψR, _, hψR_bd⟩ := hψR_J.exists_uniform_bound hKP0_comp hxR_lt.le
  obtain ⟨MψL, _, hψL_bd⟩ := hψL_J.exists_uniform_bound hKP0_comp hxL_lt.le
  set z_max_in := S.C_in3 + S.z_lo + 1
  have hz_in_le : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-S.x_in) S.x_in, |S.ζ_in μ α x| ≤ S.C_in3 := fun μ hμ α hα x hx => by
    simpa only [iteratedDerivWithin_zero] using S.hζin_bd μ hμ α (hsubδ0 hα) 0 (by omega) x hx
  have hmod_cont : ContinuousOn (fun p : ℝ × ℝ => modelOutAct S.z_lo p.1 p.2)
      (Icc (-S.m_hi) S.m_hi ×ˢ Icc S.z_lo z_max_in) := by
    have hrew : ∀ p ∈ Icc (-S.m_hi) S.m_hi ×ˢ Icc S.z_lo z_max_in,
        modelOutAct S.z_lo p.1 p.2 =
          (p.2 - S.z_lo) * ∫ s in (0 : ℝ)..1, (1 / 2 : ℝ) * Real.sqrt ((S.z_lo + s * (p.2 - S.z_lo)) ^ 2 - 4 * p.1) := by
      rintro ⟨m, z⟩ ⟨_, _⟩
      unfold modelOutAct
      by_cases hzz : z = S.z_lo
      · simp [hzz]
      · have hne : z - S.z_lo ≠ 0 := sub_ne_zero.mpr hzz
        have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
          (f := fun ξ => (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m)) hne S.z_lo
        simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub
        have hmul := congrArg ((z - S.z_lo) * ·) hsub
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
        dsimp only; rw [← hmul]
        congr 1; refine intervalIntegral.integral_congr (fun s _ => ?_); ring_nf
    refine (ContinuousOn.mul (continuousOn_snd.sub continuousOn_const)
      (continuousOn_integral_unit_param (S := Icc (-S.m_hi) S.m_hi ×ˢ Icc S.z_lo z_max_in)
        (G := fun p s => (1 / 2 : ℝ) * Real.sqrt ((S.z_lo + s * (p.2 - S.z_lo)) ^ 2 - 4 * p.1))
        (by fun_prop))).congr hrew
  have hAR_cont : ContinuousOn (fun q : (Par × ℝ) × ℝ => A_R q.1.1 q.1.2 q.2) (KP0 ×ˢ Icc (S.x_in / 2) (2 * η)) := by
    have hζin_xR : ContinuousOn (fun p : Par × ℝ => S.ζ_in p.1 p.2 S.x_in) KP0 :=
      (S.hζin_cont.comp ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn (s := KP0))
        (fun p hp => ⟨hp.1, hp.2, right_mem_Icc.mpr (by linarith [S.hx_in_pos])⟩)).congr (fun _ _ => rfl)
    have hbase : ContinuousOn (fun p : Par × ℝ => modelOutAct S.z_lo (S.μ₀_loc p.1 p.2) (S.ζ_in p.1 p.2 S.x_in)) KP0 :=
      (hmod_cont.comp ((S.hμ0_cont.mono (prod_mono Subset.rfl hsubδ0)).prodMk hζin_xR)
        (fun p hp => ⟨S.hμ0_in_m p.1 hp.1 p.2 hp.2, S.hζin_pos_R p.1 hp.1 p.2 hp.2 S.x_in ⟨by linarith [S.hx_in_pos], le_rfl⟩,
          by have := (abs_le.mp (hz_in_le p.1 hp.1 p.2 hp.2 S.x_in (right_mem_Icc.mpr (by linarith [S.hx_in_pos])))).2
             dsimp only [z_max_in]; linarith [S.hz_lo_pos]⟩)).congr (fun _ _ => rfl)
    have hint_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => ∫ s in S.x_in..q.2, ψ q.1.1 q.1.2 s)
        (KP0 ×ˢ Icc (S.x_in / 2) (2 * η)) := by
      have hrew : ∀ q ∈ KP0 ×ˢ Icc (S.x_in / 2) (2 * η),
          ∫ s in S.x_in..q.2, ψ q.1.1 q.1.2 s =
            (q.2 - S.x_in) * ∫ u in (0 : ℝ)..1, ψ q.1.1 q.1.2 (S.x_in + u * (q.2 - S.x_in)) := by
        rintro ⟨p, x⟩ _
        by_cases hxx : x = S.x_in
        · simp [hxx]
        · have hne : x - S.x_in ≠ 0 := sub_ne_zero.mpr hxx
          have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
            (f := fun s => ψ p.1 p.2 s) hne S.x_in
          simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub
          have hmul := congrArg ((x - S.x_in) * ·) hsub
          rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
          dsimp only; rw [← hmul]; congr 1; refine intervalIntegral.integral_congr (fun u _ => ?_); ring_nf
      refine (ContinuousOn.mul (continuousOn_snd.sub continuousOn_const)
        (continuousOn_integral_unit_param (S := KP0 ×ˢ Icc (S.x_in / 2) (2 * η))
          (G := fun q u => ψ q.1.1 q.1.2 (S.x_in + u * (q.2 - S.x_in))) ?_)).congr hrew
      have harg : ContinuousOn (fun r : ((Par × ℝ) × ℝ) × ℝ => (r.1.1, S.x_in + r.2 * (r.1.2 - S.x_in)))
          ((KP0 ×ˢ Icc (S.x_in / 2) (2 * η)) ×ˢ Icc 0 1) := by fun_prop
      refine (hψR_J.continuousOn.comp harg ?_).congr (fun _ _ => rfl)
      rintro ⟨⟨p, x⟩, u⟩ ⟨⟨hp, hx⟩, hu⟩
      refine ⟨hp, ?_, ?_⟩
      · nlinarith only [hx.1, hx.2, hu.1, hu.2, S.hx_in_pos, S.hx_in_η]
      · nlinarith only [hx.1, hx.2, hu.1, hu.2, S.hx_in_pos, S.hx_in_η]
    exact (hbase.comp (continuousOn_fst (s := KP0 ×ˢ Icc (S.x_in / 2) (2 * η))) (fun q hq => hq.1)).add hint_c
  have hAL_cont : ContinuousOn (fun q : (Par × ℝ) × ℝ => A_L q.1.1 q.1.2 q.2) (KP0 ×ˢ Icc (-2 * η) (-S.x_in / 2)) := by
    have hζin_xL : ContinuousOn (fun p : Par × ℝ => -S.ζ_in p.1 p.2 (-S.x_in)) KP0 :=
      (S.hζin_cont.comp ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn (s := KP0))
        (fun p hp => ⟨hp.1, hp.2, left_mem_Icc.mpr (by linarith [S.hx_in_pos])⟩)).neg.congr (fun _ _ => rfl)
    have hbase : ContinuousOn (fun p : Par × ℝ => modelOutAct S.z_lo (S.μ₀_loc p.1 p.2) (-S.ζ_in p.1 p.2 (-S.x_in))) KP0 :=
      (hmod_cont.comp ((S.hμ0_cont.mono (prod_mono Subset.rfl hsubδ0)).prodMk hζin_xL)
        (fun p hp => ⟨S.hμ0_in_m p.1 hp.1 p.2 hp.2,
          by linarith [S.hζin_neg_L p.1 hp.1 p.2 hp.2 (-S.x_in) ⟨le_rfl, by linarith [S.hx_in_pos]⟩],
          by have := (abs_le.mp (hz_in_le p.1 hp.1 p.2 hp.2 (-S.x_in) (left_mem_Icc.mpr (by linarith [S.hx_in_pos])))).1
             dsimp only [z_max_in]; linarith [S.hz_lo_pos]⟩)).congr (fun _ _ => rfl)
    have hint_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => ∫ s in q.2..(-S.x_in), ψ q.1.1 q.1.2 s)
        (KP0 ×ˢ Icc (-2 * η) (-S.x_in / 2)) := by
      have hrew : ∀ q ∈ KP0 ×ˢ Icc (-2 * η) (-S.x_in / 2),
          ∫ s in q.2..(-S.x_in), ψ q.1.1 q.1.2 s =
            (-S.x_in - q.2) * ∫ u in (0 : ℝ)..1, ψ q.1.1 q.1.2 (q.2 + u * (-S.x_in - q.2)) := by
        rintro ⟨p, x⟩ _
        by_cases hxx : -S.x_in = x
        · simp [hxx]
        · have hne : -S.x_in - x ≠ 0 := sub_ne_zero.mpr hxx
          have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
            (f := fun s => ψ p.1 p.2 s) hne x
          simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub
          have hmul := congrArg ((-S.x_in - x) * ·) hsub
          rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
          dsimp only; rw [← hmul]; congr 1; refine intervalIntegral.integral_congr (fun u _ => ?_); ring_nf
      refine (ContinuousOn.mul (continuousOn_const.sub continuousOn_snd)
        (continuousOn_integral_unit_param (S := KP0 ×ˢ Icc (-2 * η) (-S.x_in / 2))
          (G := fun q u => ψ q.1.1 q.1.2 (q.2 + u * (-S.x_in - q.2))) ?_)).congr hrew
      have harg : ContinuousOn (fun r : ((Par × ℝ) × ℝ) × ℝ => (r.1.1, r.1.2 + r.2 * (-S.x_in - r.1.2)))
          ((KP0 ×ˢ Icc (-2 * η) (-S.x_in / 2)) ×ˢ Icc 0 1) := by fun_prop
      refine (hψL_J.continuousOn.comp harg ?_).congr (fun _ _ => rfl)
      rintro ⟨⟨p, x⟩, u⟩ ⟨⟨hp, hx⟩, hu⟩
      refine ⟨hp, ?_, ?_⟩
      · nlinarith only [hx.1, hx.2, hu.1, hu.2, S.hx_in_pos, S.hx_in_η]
      · nlinarith only [hx.1, hx.2, hu.1, hu.2, S.hx_in_pos, S.hx_in_η]
    exact (hbase.comp (continuousOn_fst (s := KP0 ×ˢ Icc (-2 * η) (-S.x_in / 2))) (fun q hq => hq.1)).add hint_c
  obtain ⟨qAR, hqAR_mem, hqAR⟩ := (hKP0_comp.prod (isCompact_Icc (a := S.x_in / 2) (b := 2 * η))).exists_isMaxOn
    (hKP0_ne.prod ⟨S.x_in, by constructor <;> linarith [S.hx_in_pos, S.hx_in_η]⟩) hAR_cont
  obtain ⟨qAL, _, hqAL⟩ := (hKP0_comp.prod (isCompact_Icc (a := -2 * η) (b := -S.x_in / 2))).exists_isMaxOn
    (hKP0_ne.prod ⟨-S.x_in, by constructor <;> linarith [S.hx_in_pos, S.hx_in_η]⟩) hAL_cont
  set A_hi := max (A_R qAR.1.1 qAR.1.2 qAR.2) (A_L qAL.1.1 qAL.1.2 qAL.2) + 1
  have hA_hi_pos : 0 < A_hi := by
    have h1 : 0 ≤ A_R qAR.1.1 qAR.1.2 qAR.2 := hAR_nn qAR.1.1 hqAR_mem.1.1 qAR.1.2 hqAR_mem.1.2 qAR.2 hqAR_mem.2
    dsimp only [A_hi]; linarith [le_max_left (A_R qAR.1.1 qAR.1.2 qAR.2) (A_L qAL.1.1 qAL.1.2 qAL.2)]
  have hAR_maps : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (S.x_in / 2) (2 * η), A_R μ α x ∈ Icc 0 A_hi := fun μ hμ α hα x hx =>
    ⟨hAR_nn μ hμ α hα x hx, by
      have := isMaxOn_iff.mp hqAR ((μ, α), x) ⟨⟨hμ, hα⟩, hx⟩
      dsimp only [A_hi]; linarith [le_max_left (A_R qAR.1.1 qAR.1.2 qAR.2) (A_L qAL.1.1 qAL.1.2 qAL.2)]⟩
  have hAL_maps : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-2 * η) (-S.x_in / 2), A_L μ α x ∈ Icc 0 A_hi := fun μ hμ α hα x hx =>
    ⟨hAL_nn μ hμ α hα x hx, by
      have := isMaxOn_iff.mp hqAL ((μ, α), x) ⟨⟨hμ, hα⟩, hx⟩
      dsimp only [A_hi]; linarith [le_max_right (A_R qAR.1.1 qAR.1.2 qAR.2) (A_L qAL.1.1 qAL.1.2 qAL.2)]⟩
  obtain ⟨z_hi, inv, hz_lo_hi, hinv_J, hinv_spec, hinv_left, hinv_d⟩ :=
    exists_modelOutInv S.hz_lo_pos S.hm_hi_nn hA_hi_pos S.hδ0_4m
  obtain ⟨Minv, hMinv_nn, hinv_bd⟩ := hinv_J.exists_uniform_bound isCompact_Icc hA_hi_pos.le
  set ζ_R : Par → ℝ → ℝ → ℝ := fun μ α x => inv (S.μ₀_loc μ α) (A_R μ α x)
  set ζ_L : Par → ℝ → ℝ → ℝ := fun μ α x => -inv (S.μ₀_loc μ α) (A_L μ α x)
  have hAR_cd : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ContDiffOn ℝ 3 (A_R μ α) (Icc (S.x_in / 2) (2 * η)) ∧
      ∀ x ∈ Icc (S.x_in / 2) (2 * η), derivWithin (A_R μ α) (Icc (S.x_in / 2) (2 * η)) x = ψ μ α x := by
    intro μ hμ α hα
    have hd : ∀ x ∈ Icc (S.x_in / 2) (2 * η), HasDerivWithinAt (A_R μ α) (ψ μ α x) (Icc (S.x_in / 2) (2 * η)) x := fun x hx =>
      (hasDerivWithinAt_integral_right_Icc ⟨by linarith [S.hx_in_pos], by linarith [S.hx_in_η]⟩
        (hψR_J.1 (μ, α) ⟨hμ, hα⟩).continuousOn hx).const_add _
    have hdeq : ∀ x ∈ Icc (S.x_in / 2) (2 * η), derivWithin (A_R μ α) (Icc (S.x_in / 2) (2 * η)) x = ψ μ α x :=
      fun x hx => (hd x hx).derivWithin (uniqueDiffOn_Icc hxR_lt x hx)
    refine ⟨?_, hdeq⟩
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_cast, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hxR_lt)]
    exact ⟨fun x hx => (hd x hx).differentiableWithinAt, fun h => by norm_num at h,
      (((hψR_J.1 (μ, α) ⟨hμ, hα⟩).of_le (by norm_num)).congr hdeq)⟩
  have hAL_cd : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ContDiffOn ℝ 3 (A_L μ α) (Icc (-2 * η) (-S.x_in / 2)) ∧
      ∀ x ∈ Icc (-2 * η) (-S.x_in / 2), derivWithin (A_L μ α) (Icc (-2 * η) (-S.x_in / 2)) x = -ψ μ α x := by
    intro μ hμ α hα
    have hd : ∀ x ∈ Icc (-2 * η) (-S.x_in / 2), HasDerivWithinAt (A_L μ α) (-ψ μ α x) (Icc (-2 * η) (-S.x_in / 2)) x := by
      intro x hx
      have h1 := hasDerivWithinAt_integral_right_Icc (a := -2 * η) (b := -S.x_in / 2) (c := -S.x_in)
        ⟨by linarith [S.hx_in_η], by linarith [S.hx_in_pos]⟩ (hψL_J.1 (μ, α) ⟨hμ, hα⟩).continuousOn hx
      have h2 := h1.neg.const_add (modelOutAct S.z_lo (S.μ₀_loc μ α) (-S.ζ_in μ α (-S.x_in)))
      exact h2.congr (fun y _ => by dsimp only [A_L, Pi.neg_apply]; rw [intervalIntegral.integral_symm (-S.x_in) y])
        (by dsimp only [A_L, Pi.neg_apply]; rw [intervalIntegral.integral_symm (-S.x_in) x])
    have hdeq : ∀ x ∈ Icc (-2 * η) (-S.x_in / 2), derivWithin (A_L μ α) (Icc (-2 * η) (-S.x_in / 2)) x = -ψ μ α x :=
      fun x hx => (hd x hx).derivWithin (uniqueDiffOn_Icc hxL_lt x hx)
    refine ⟨?_, hdeq⟩
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_cast, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hxL_lt)]
    exact ⟨fun x hx => (hd x hx).differentiableWithinAt, fun h => by norm_num at h,
      ((((hψL_J.1 (μ, α) ⟨hμ, hα⟩).of_le (by norm_num)).neg).congr hdeq)⟩
  set MAR := max A_hi (max MψR MψL)
  have hMAR_nn : 0 ≤ MAR := le_trans hA_hi_pos.le (le_max_left _ _)
  have hAR_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ j ≤ 3, ∀ x ∈ Icc (S.x_in / 2) (2 * η),
      |iteratedDerivWithin j (A_R μ α) (Icc (S.x_in / 2) (2 * η)) x| ≤ MAR := by
    intro μ hμ α hα j hj x hx
    cases j with
    | zero =>
      rw [iteratedDerivWithin_zero, abs_of_nonneg (hAR_nn μ hμ α hα x hx)]
      exact (hAR_maps μ hμ α hα x hx).2.trans (le_max_left _ _)
    | succ j =>
      rw [congrFun (iteratedDerivWithin_succ' (n := j)) x,
        iteratedDerivWithin_congr (hAR_cd μ hμ α hα).2 hx]
      exact (hψR_bd (μ, α) ⟨hμ, hα⟩ j (by omega) x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hAL_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ j ≤ 3, ∀ x ∈ Icc (-2 * η) (-S.x_in / 2),
      |iteratedDerivWithin j (A_L μ α) (Icc (-2 * η) (-S.x_in / 2)) x| ≤ MAR := by
    intro μ hμ α hα j hj x hx
    cases j with
    | zero =>
      rw [iteratedDerivWithin_zero, abs_of_nonneg (hAL_nn μ hμ α hα x hx)]
      exact (hAL_maps μ hμ α hα x hx).2.trans (le_max_left _ _)
    | succ j =>
      rw [congrFun (iteratedDerivWithin_succ' (n := j)) x,
        iteratedDerivWithin_congr (hAL_cd μ hμ α hα).2 hx]
      change |iteratedDerivWithin j (-ψ μ α) (Icc (-2 * η) (-S.x_in / 2)) x| ≤ MAR
      rw [iteratedDerivWithin_neg, abs_neg]
      exact (hψL_bd (μ, α) ⟨hμ, hα⟩ j (by omega) x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Overlap agreement `ζ_R = ζ_in` on `[x_in/2, x_in]` and `ζ_L = ζ_in` on `[-x_in, -x_in/2]`
  have hmod_le_of_val : ∀ m ∈ Icc (-S.m_hi) S.m_hi, ∀ z : ℝ, S.z_lo ≤ z →
      modelOutAct S.z_lo m z ∈ Icc 0 A_hi → z ≤ z_hi := by
    intro m hm z hzlo hFz
    have h1 := hinv_spec m hm (modelOutAct S.z_lo m z) hFz
    by_contra hgt; push Not at hgt
    have hdiff : modelOutAct S.z_lo m z_hi < modelOutAct S.z_lo m z := by
      have hsub : modelOutAct S.z_lo m z - modelOutAct S.z_lo m z_hi =
          ∫ ξ in z_hi..z, (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m) := by
        unfold modelOutAct
        have hi1 : IntervalIntegrable (fun ξ => (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m)) volume S.z_lo z_hi :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun ξ => (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m)) volume z_hi z :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hpos : 0 < ∫ ξ in z_hi..z, (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m) := by
        refine intervalIntegral.integral_pos hgt (by fun_prop : Continuous _).continuousOn (fun ξ _ => by positivity)
          ⟨(z_hi + z) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        have h1' : S.z_lo < (z_hi + z) / 2 := by linarith
        have harg : 0 < ((z_hi + z) / 2) ^ 2 - 4 * m := by nlinarith only [h1', hm.2, S.hδ0_4m, S.hz_lo_pos]
        positivity
      linarith
    have hle : modelOutAct S.z_lo m (inv m (modelOutAct S.z_lo m z)) ≤ modelOutAct S.z_lo m z_hi := by
      set z' := inv m (modelOutAct S.z_lo m z)
      change (∫ ξ in S.z_lo..z', (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m)) ≤
        ∫ ξ in S.z_lo..z_hi, (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m)
      have hi1 : IntervalIntegrable (fun ξ => (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m)) volume S.z_lo z' :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun ξ => (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m)) volume z' z_hi :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hnn : 0 ≤ ∫ ξ in z'..z_hi, (1 / 2 : ℝ) * Real.sqrt (ξ ^ 2 - 4 * m) :=
        intervalIntegral.integral_nonneg h1.1.2 (fun _ _ => by positivity)
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    rw [h1.2] at hle; linarith
  have hζR_overlap : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (S.x_in / 2) S.x_in, S.ζ_in μ α x = ζ_R μ α x := by
    intro μ hμ α hα x hx
    have hz_in_lo : S.z_lo ≤ S.ζ_in μ α x := S.hζin_pos_R μ hμ α hα x hx
    have hFz : modelOutAct S.z_lo (S.μ₀_loc μ α) (S.ζ_in μ α x) ∈ Icc 0 A_hi := by
      rw [← hAR_overlap μ hμ α hα x hx]; exact hAR_maps μ hμ α hα x ⟨hx.1, by linarith [hx.2, S.hx_in_η]⟩
    have hz_in_hi : S.ζ_in μ α x ≤ z_hi := hmod_le_of_val _ (S.hμ0_in_m μ hμ α hα) _ hz_in_lo hFz
    dsimp only [ζ_R]; rw [hAR_overlap μ hμ α hα x hx]
    exact (hinv_left (S.μ₀_loc μ α) (S.hμ0_in_m μ hμ α hα) (S.ζ_in μ α x) ⟨hz_in_lo, hz_in_hi⟩ hFz).symm
  have hζL_overlap : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-S.x_in) (-S.x_in / 2), ζ_L μ α x = S.ζ_in μ α x := by
    intro μ hμ α hα x hx
    have hz_in_lo : S.z_lo ≤ -S.ζ_in μ α x := by linarith [S.hζin_neg_L μ hμ α hα x hx]
    have hFz : modelOutAct S.z_lo (S.μ₀_loc μ α) (-S.ζ_in μ α x) ∈ Icc 0 A_hi := by
      rw [← hAL_overlap μ hμ α hα x hx]; exact hAL_maps μ hμ α hα x ⟨by linarith [hx.1, S.hx_in_η], hx.2⟩
    have hz_in_hi : -S.ζ_in μ α x ≤ z_hi := hmod_le_of_val _ (S.hμ0_in_m μ hμ α hα) _ hz_in_lo hFz
    dsimp only [ζ_L]; rw [hAL_overlap μ hμ α hα x hx, hinv_left _ (S.hμ0_in_m μ hμ α hα) _ ⟨hz_in_lo, hz_in_hi⟩ hFz, neg_neg]
  set C_out3 := Minv * (1 + MAR + MAR ^ 2 + MAR ^ 3 + 3 * MAR ^ 2 + MAR)
  set C3 := max S.C_in3 C_out3
  have hC3_nn : 0 ≤ C3 := le_trans S.hC_in3_nn (le_max_left _ _)
  have hζR_cd : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ContDiffOn ℝ 3 (ζ_R μ α) (Icc (S.x_in / 2) (2 * η)) := fun μ hμ α hα =>
    (hinv_J.1 (S.μ₀_loc μ α) (S.hμ0_in_m μ hμ α hα)).comp (hAR_cd μ hμ α hα).1 (hAR_maps μ hμ α hα)
  have hζL_cd : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ContDiffOn ℝ 3 (ζ_L μ α) (Icc (-2 * η) (-S.x_in / 2)) := fun μ hμ α hα =>
    ((hinv_J.1 (S.μ₀_loc μ α) (S.hμ0_in_m μ hμ α hα)).comp (hAL_cd μ hμ α hα).1 (hAL_maps μ hμ α hα)).neg
  have hζR_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ i ≤ 3, ∀ x ∈ Icc (S.x_in / 2) (2 * η),
      |iteratedDerivWithin i (ζ_R μ α) (Icc (S.x_in / 2) (2 * η)) x| ≤ C3 := fun μ hμ α hα i hi x hx =>
    (contDiffOn3_comp_bounds hxR_lt hA_hi_pos hMinv_nn hMAR_nn (hinv_J.1 _ (S.hμ0_in_m μ hμ α hα))
      (hAR_cd μ hμ α hα).1 (hAR_maps μ hμ α hα) (hinv_bd _ (S.hμ0_in_m μ hμ α hα)) (hAR_bd μ hμ α hα) i hi x hx).trans
      (le_max_right _ _)
  have hζL_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ i ≤ 3, ∀ x ∈ Icc (-2 * η) (-S.x_in / 2),
      |iteratedDerivWithin i (ζ_L μ α) (Icc (-2 * η) (-S.x_in / 2)) x| ≤ C3 := fun μ hμ α hα i hi x hx => by
    change |iteratedDerivWithin i (-(inv (S.μ₀_loc μ α) ∘ A_L μ α)) (Icc (-2 * η) (-S.x_in / 2)) x| ≤ C3
    rw [iteratedDerivWithin_neg, abs_neg]
    exact (contDiffOn3_comp_bounds hxL_lt hA_hi_pos hMinv_nn hMAR_nn (hinv_J.1 _ (S.hμ0_in_m μ hμ α hα))
      (hAL_cd μ hμ α hα).1 (hAL_maps μ hμ α hα) (hinv_bd _ (S.hμ0_in_m μ hμ α hα)) (hAL_bd μ hμ α hα) i hi x hx).trans
      (le_max_right _ _)
  have hζR_cont : ContinuousOn (fun q : (Par × ℝ) × ℝ => ζ_R q.1.1 q.1.2 q.2) (KP0 ×ˢ Icc (S.x_in / 2) (2 * η)) :=
    (hinv_J.continuousOn.comp
      (((S.hμ0_cont.mono (prod_mono Subset.rfl hsubδ0)).comp (continuousOn_fst (s := KP0 ×ˢ Icc (S.x_in / 2) (2 * η)))
        (fun q hq => hq.1)).prodMk hAR_cont)
      (fun q hq => ⟨S.hμ0_in_m q.1.1 hq.1.1 q.1.2 hq.1.2, hAR_maps q.1.1 hq.1.1 q.1.2 hq.1.2 q.2 hq.2⟩)).congr
      (fun _ _ => rfl)
  have hζL_cont : ContinuousOn (fun q : (Par × ℝ) × ℝ => ζ_L q.1.1 q.1.2 q.2) (KP0 ×ˢ Icc (-2 * η) (-S.x_in / 2)) :=
    (hinv_J.continuousOn.comp
      (((S.hμ0_cont.mono (prod_mono Subset.rfl hsubδ0)).comp (continuousOn_fst (s := KP0 ×ˢ Icc (-2 * η) (-S.x_in / 2)))
        (fun q hq => hq.1)).prodMk hAL_cont)
      (fun q hq => ⟨S.hμ0_in_m q.1.1 hq.1.1 q.1.2 hq.1.2, hAL_maps q.1.1 hq.1.1 q.1.2 hq.1.2 q.2 hq.2⟩)).neg.congr
      (fun _ _ => rfl)
  -- Step 8: Glue `ζ_L`, `S.ζ_in`, `ζ_R` on `Icc (-2 * η) (2 * η)`
  obtain ⟨hζc_cd, hζc_bd, hζc_cont0, hζc_L, hζc_M, hζc_R⟩ :=
    contDiffOn3_glue3 (K := KP0) (A := -2 * η) (a2 := -S.x_in) (b1 := -S.x_in / 2) (a3 := S.x_in / 2) (b2 := S.x_in) (B := 2 * η)
      (M := C3) (by linarith [S.hx_in_η]) (by linarith [S.hx_in_pos]) (by linarith [S.hx_in_pos])
      (by linarith [S.hx_in_pos]) (by linarith [S.hx_in_η])
      (fL := fun p x => ζ_L p.1 p.2 x) (fM := fun p x => S.ζ_in p.1 p.2 x) (fR := fun p x => ζ_R p.1 p.2 x)
      (fun p hp => hζL_cd p.1 hp.1 p.2 hp.2) (fun p hp => S.hζin_cd p.1 hp.1 p.2 (hsubδ0 hp.2))
      (fun p hp => hζR_cd p.1 hp.1 p.2 hp.2)
      (fun p hp i hi x hx => hζL_bd p.1 hp.1 p.2 hp.2 i hi x hx)
      (fun p hp i hi x hx => (S.hζin_bd p.1 hp.1 p.2 (hsubδ0 hp.2) i hi x hx).trans (le_max_left _ _))
      (fun p hp i hi x hx => hζR_bd p.1 hp.1 p.2 hp.2 i hi x hx)
      hζL_cont
      (S.hζin_cont.comp (((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn (s := KP0 ×ˢ Icc (-S.x_in) S.x_in))
        (fun q hq => ⟨hq.1.1, hq.1.2, hq.2⟩))
      hζR_cont
      (fun p hp x hx => hζL_overlap p.1 hp.1 p.2 hp.2 x hx)
      (fun p hp x hx => hζR_overlap p.1 hp.1 p.2 hp.2 x hx)
  set ζ_col : Par → ℝ → ℝ → ℝ := fun μ α x =>
    if x < -S.x_in then ζ_L μ α x else if S.x_in < x then ζ_R μ α x else S.ζ_in μ α x
  have hζR_disp : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (S.x_in / 2) (2 * η),
      derivWithin (ζ_R μ α) (Icc (S.x_in / 2) (2 * η)) x =
        2 * ψ μ α x / Real.sqrt (ζ_R μ α x ^ 2 - 4 * S.μ₀_loc μ α) ∧
      S.z_lo ≤ ζ_R μ α x ∧ ζ_R μ α x ≤ z_hi := by
    intro μ hμ α hα x hx
    have hsp := hinv_spec (S.μ₀_loc μ α) (S.hμ0_in_m μ hμ α hα) (A_R μ α x) (hAR_maps μ hμ α hα x hx)
    refine ⟨?_, hsp.1.1, hsp.1.2⟩
    have hfd := (((hinv_J.1 _ (S.hμ0_in_m μ hμ α hα)).of_le (by norm_num)).differentiableOn one_ne_zero
      (A_R μ α x) (hAR_maps μ hμ α hα x hx)).hasDerivWithinAt
    have hgd := (((hAR_cd μ hμ α hα).1.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    change derivWithin (inv (S.μ₀_loc μ α) ∘ A_R μ α) (Icc (S.x_in / 2) (2 * η)) x = _
    rw [(hfd.comp x hgd (hAR_maps μ hμ α hα)).derivWithin (uniqueDiffOn_Icc hxR_lt x hx),
      hinv_d _ (S.hμ0_in_m μ hμ α hα) _ (hAR_maps μ hμ α hα x hx), (hAR_cd μ hμ α hα).2 x hx]
    ring
  have hζL_disp : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-2 * η) (-S.x_in / 2),
      derivWithin (ζ_L μ α) (Icc (-2 * η) (-S.x_in / 2)) x =
        2 * ψ μ α x / Real.sqrt (ζ_L μ α x ^ 2 - 4 * S.μ₀_loc μ α) ∧
      -z_hi ≤ ζ_L μ α x ∧ ζ_L μ α x ≤ -S.z_lo := by
    intro μ hμ α hα x hx
    have hsp := hinv_spec (S.μ₀_loc μ α) (S.hμ0_in_m μ hμ α hα) (A_L μ α x) (hAL_maps μ hμ α hα x hx)
    refine ⟨?_, by dsimp only [ζ_L]; linarith [hsp.1.2], by dsimp only [ζ_L]; linarith [hsp.1.1]⟩
    have hfd := (((hinv_J.1 _ (S.hμ0_in_m μ hμ α hα)).of_le (by norm_num)).differentiableOn one_ne_zero
      (A_L μ α x) (hAL_maps μ hμ α hα x hx)).hasDerivWithinAt
    have hgd := (((hAL_cd μ hμ α hα).1.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    change derivWithin (-(inv (S.μ₀_loc μ α) ∘ A_L μ α)) (Icc (-2 * η) (-S.x_in / 2)) x = _
    rw [(hfd.comp x hgd (hAL_maps μ hμ α hα)).neg.derivWithin (uniqueDiffOn_Icc hxL_lt x hx),
      hinv_d _ (S.hμ0_in_m μ hμ α hα) _ (hAL_maps μ hμ α hα x hx), (hAL_cd μ hμ α hα).2 x hx]
    dsimp only [ζ_L]; rw [neg_sq]; ring
  set dm := min S.c_in (2 * ψ_lo / Real.sqrt (z_hi ^ 2 + 4 * S.m_hi + 1))
  have hdm_pos : 0 < dm := lt_min S.hc_in_pos (by have := S.hm_hi_nn; positivity)
  set dp := max dm C3
  have hdm_le_dp : dm ≤ dp := le_max_left _ _
  have hζ_col_slope : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-2 * η) (2 * η),
      dm ≤ derivWithin (ζ_col μ α) (Icc (-2 * η) (2 * η)) x ∧
      derivWithin (ζ_col μ α) (Icc (-2 * η) (2 * η)) x ≤ dp := by
    intro μ hμ α hα x hx
    have hup : derivWithin (ζ_col μ α) (Icc (-2 * η) (2 * η)) x ≤ dp := by
      have h1 := hζc_bd (μ, α) ⟨hμ, hα⟩ 1 (by omega) x hx
      rw [iteratedDerivWithin_one] at h1
      exact (abs_le.mp h1).2.trans (le_max_right _ _)
    refine ⟨?_, hup⟩
    by_cases hxL : x ≤ -S.x_in / 2
    · rw [← iteratedDerivWithin_one,
        ← iteratedDerivWithin_Icc_subset hxL_lt h2η (Icc_subset_Icc le_rfl (by linarith [S.hx_in_pos]))
          ((hζc_cd (μ, α) ⟨hμ, hα⟩).of_le (by norm_num)) ⟨hx.1, hxL⟩,
        iteratedDerivWithin_congr (hζc_L (μ, α) ⟨hμ, hα⟩) ⟨hx.1, hxL⟩, iteratedDerivWithin_one]
      obtain ⟨hd, hlo, hhi⟩ := hζL_disp μ hμ α hα x ⟨hx.1, hxL⟩
      rw [hd]
      have hm := S.hμ0_in_m μ hμ α hα
      have hsq_le : Real.sqrt (ζ_L μ α x ^ 2 - 4 * S.μ₀_loc μ α) ≤ Real.sqrt (z_hi ^ 2 + 4 * S.m_hi + 1) :=
        Real.sqrt_le_sqrt (by nlinarith only [hlo, hhi, hm.1, S.hz_lo_pos])
      have hsq_pos : 0 < Real.sqrt (ζ_L μ α x ^ 2 - 4 * S.μ₀_loc μ α) :=
        Real.sqrt_pos.mpr (by nlinarith only [hhi, hm.2, S.hδ0_4m, S.hz_lo_pos])
      have hψ := hψ_lb μ hμ α hα x hx (by rw [abs_of_neg (by linarith [S.hx_in_pos])]; linarith)
      exact (min_le_right _ _).trans (div_le_div₀ (by linarith [hψ_lo_pos, hψ]) (by linarith) hsq_pos hsq_le)
    · by_cases hxR : S.x_in / 2 ≤ x
      · rw [← iteratedDerivWithin_one,
          ← iteratedDerivWithin_Icc_subset hxR_lt h2η (Icc_subset_Icc (by linarith [S.hx_in_pos]) le_rfl)
            ((hζc_cd (μ, α) ⟨hμ, hα⟩).of_le (by norm_num)) ⟨hxR, hx.2⟩,
          iteratedDerivWithin_congr (hζc_R (μ, α) ⟨hμ, hα⟩) ⟨hxR, hx.2⟩, iteratedDerivWithin_one]
        obtain ⟨hd, hlo, hhi⟩ := hζR_disp μ hμ α hα x ⟨hxR, hx.2⟩
        rw [hd]
        have hm := S.hμ0_in_m μ hμ α hα
        have hsq_le : Real.sqrt (ζ_R μ α x ^ 2 - 4 * S.μ₀_loc μ α) ≤ Real.sqrt (z_hi ^ 2 + 4 * S.m_hi + 1) :=
          Real.sqrt_le_sqrt (by nlinarith only [hlo, hhi, hm.1, S.hz_lo_pos])
        have hsq_pos : 0 < Real.sqrt (ζ_R μ α x ^ 2 - 4 * S.μ₀_loc μ α) :=
          Real.sqrt_pos.mpr (by nlinarith only [hlo, hm.2, S.hδ0_4m, S.hz_lo_pos])
        have hψ := hψ_lb μ hμ α hα x hx (by rw [abs_of_pos (by linarith [S.hx_in_pos])]; linarith)
        exact (min_le_right _ _).trans (div_le_div₀ (by linarith [hψ_lo_pos, hψ]) (by linarith) hsq_pos hsq_le)
      · have hxM : x ∈ Icc (-S.x_in) S.x_in := ⟨by linarith [S.hx_in_pos], by linarith [S.hx_in_pos]⟩
        rw [← iteratedDerivWithin_one,
          ← iteratedDerivWithin_Icc_subset (by linarith [S.hx_in_pos]) h2η
            (Icc_subset_Icc (by linarith [S.hx_in_η]) (by linarith [S.hx_in_η]))
            ((hζc_cd (μ, α) ⟨hμ, hα⟩).of_le (by norm_num)) hxM,
          iteratedDerivWithin_congr (hζc_M (μ, α) ⟨hμ, hα⟩) hxM, iteratedDerivWithin_one]
        exact (min_le_left _ _).trans (S.hζin_slope_lo μ hμ α (hsubδ0 hα) x hxM)
  have hζ_col_disp_out : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x ∈ Icc (-2 * η) (2 * η),
      S.x_in / 2 ≤ |x| →
      4 * S.μ₀_loc μ α ≤ ζ_col μ α x ^ 2 ∧
      (1 / 2 : ℝ) * Real.sqrt (ζ_col μ α x ^ 2 - 4 * S.μ₀_loc μ α) *
        derivWithin (ζ_col μ α) (Icc (-2 * η) (2 * η)) x = ψ μ α x := by
    intro μ hμ α hα x hx hxabs
    by_cases hxL : x ≤ -S.x_in / 2
    · have hL : ζ_col μ α x = ζ_L μ α x := hζc_L (μ, α) ⟨hμ, hα⟩ x ⟨hx.1, hxL⟩
      rw [hL, ← iteratedDerivWithin_one,
        ← iteratedDerivWithin_Icc_subset hxL_lt h2η (Icc_subset_Icc le_rfl (by linarith [S.hx_in_pos]))
          ((hζc_cd (μ, α) ⟨hμ, hα⟩).of_le (by norm_num)) ⟨hx.1, hxL⟩,
        iteratedDerivWithin_congr (hζc_L (μ, α) ⟨hμ, hα⟩) ⟨hx.1, hxL⟩, iteratedDerivWithin_one]
      obtain ⟨hd, _, hhi⟩ := hζL_disp μ hμ α hα x ⟨hx.1, hxL⟩
      have hm := S.hμ0_in_m μ hμ α hα
      have hpos : 0 < ζ_L μ α x ^ 2 - 4 * S.μ₀_loc μ α := by nlinarith only [hhi, hm.2, S.hδ0_4m, S.hz_lo_pos]
      refine ⟨by linarith, ?_⟩
      rw [hd]; field_simp [(Real.sqrt_pos.mpr hpos).ne']
    · have hxR : S.x_in / 2 ≤ x := by
        rcases le_or_gt 0 x with h0 | h0
        · rwa [abs_of_nonneg h0] at hxabs
        · rw [abs_of_neg h0] at hxabs; linarith
      have hR' : ζ_col μ α x = ζ_R μ α x := hζc_R (μ, α) ⟨hμ, hα⟩ x ⟨hxR, hx.2⟩
      rw [hR', ← iteratedDerivWithin_one,
        ← iteratedDerivWithin_Icc_subset hxR_lt h2η (Icc_subset_Icc (by linarith [S.hx_in_pos]) le_rfl)
          ((hζc_cd (μ, α) ⟨hμ, hα⟩).of_le (by norm_num)) ⟨hxR, hx.2⟩,
        iteratedDerivWithin_congr (hζc_R (μ, α) ⟨hμ, hα⟩) ⟨hxR, hx.2⟩, iteratedDerivWithin_one]
      obtain ⟨hd, hlo, _⟩ := hζR_disp μ hμ α hα x ⟨hxR, hx.2⟩
      have hm := S.hμ0_in_m μ hμ α hα
      have hpos : 0 < ζ_R μ α x ^ 2 - 4 * S.μ₀_loc μ α := by nlinarith only [hlo, hm.2, S.hδ0_4m, S.hz_lo_pos]
      refine ⟨by linarith, ?_⟩
      rw [hd]; field_simp [(Real.sqrt_pos.mpr hpos).ne']
  have hζc_cont : ContinuousOn (fun p : Par × ℝ × ℝ => ζ_col p.1 p.2.1 p.2.2)
      (K ×ˢ Icc (-S.δ0) S.δ0 ×ˢ Icc (-2 * η) (2 * η)) :=
    (hζc_cont0.comp (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)).continuousOn (s := K ×ˢ Icc (-S.δ0) S.δ0 ×ˢ Icc (-2 * η) (2 * η)))
      (fun p hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)).congr (fun _ _ => rfl)
  exact ⟨{
    e_hi, Υ_max, Υ_lo, dm, dp, C3, ζ_col,
    he_lt, hΥ_max_ge1, hΥ_lo_gt1, hdm_pos, hdm_le_dp, hC3_nn,
    hE0_ub, hΥ0_ub, hΥ0_out_lb,
    hζc_cd := fun μ hμ α hα => hζc_cd (μ, α) ⟨hμ, hα⟩,
    hζc_bd := fun μ hμ α hα i hi x hx => hζc_bd (μ, α) ⟨hμ, hα⟩ i hi x hx,
    hζc_cont,
    hζc_M := fun μ hμ α hα x hx => hζc_M (μ, α) ⟨hμ, hα⟩ x hx,
    hζ_col_slope, hζ_col_disp_out
  }⟩

/-- **WP4 Goal 1 (`lem:cha-PCcoord` (1), `thm:smo-MPS`, `eq:cha-zeta`, `eq:cha-mu0`)**:
from `HypOn F K` and `PrincipalReg F K 8` on a compact parameter set `K`, constructs the
soft-edge parabolic-cylinder coordinate `zeta(μ, α, x)` and leading shift `mu0(μ, α)` discharging
all `zeta`/`mu_0` fields of `SoftEdgeCore` (`Charts/SoftParabolicCylinder.lean`), with `C^3`
regularity in `x` (uniform bounds on `[-2 η, 2 η]`), joint continuity, and the exact dispersion
identity. -/
theorem exists_soft_pc_coord {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hR : PrincipalReg F K 8)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (hucη : ∀ μ ∈ K, 0 < uc μ - 2 * η ∧ uc μ + 2 * η < F.L) :
    ∃ (δ0 dm dp cZ Cmu cz1 cmu0 Cmu0 cT C3 : ℝ)
      (zeta : Par → ℝ → ℝ → ℝ) (mu0 : Par → ℝ → ℝ),
      0 < δ0 ∧ 0 < dm ∧ dm ≤ dp ∧ 0 < cZ ∧ 0 ≤ Cmu ∧ 0 < cz1 ∧
      0 < cmu0 ∧ cmu0 ≤ Cmu0 ∧ 0 < cT ∧ 0 ≤ C3 ∧
      -- `delta0_small`
      2 * cZ ^ 2 * Cmu0 * δ0 ≤ cmu0 ^ 2 ∧
      -- `zeta_deriv`
      (∀ μ ∈ K, ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η → dm ≤ deriv (zeta μ α) x ∧ deriv (zeta μ α) x ≤ dp) ∧
      -- `zeta_alpha`
      (∀ μ ∈ K, ∀ α, |α| ≤ δ0 → |zeta μ α 0| ≤ cZ * |α|) ∧
      -- `muS_bd` (`r = 0`)
      (∀ μ ∈ K, ∀ α, |α| ≤ δ0 → |mu0 μ α| ≤ Cmu) ∧
      -- `zeta_far`
      (∀ μ ∈ K, ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η → η / 4 ≤ |x| →
        4 * max (mu0 μ α) 0 + cz1 ≤ zeta μ α x ^ 2) ∧
      -- `zeta_far_out`
      (∀ μ ∈ K, ∀ α, |α| ≤ δ0 → ∀ x, 2 * η ≤ |x| → 0 ≤ uc μ + x → uc μ + x ≤ F.L →
        4 * max (mu0 μ α) 0 + cz1 ≤ zeta μ α x ^ 2) ∧
      -- `zeta_sign_out`
      (∀ μ ∈ K, ∀ α, |α| ≤ δ0 → ∀ x, η / 4 ≤ |x| → 0 ≤ uc μ + x → uc μ + x ≤ F.L →
        (x < 0 → zeta μ α x ≤ 0) ∧ (0 < x → 0 ≤ zeta μ α x)) ∧
      -- `mu0_zero`, `mu0_deriv`, `mu0_slope`
      (∀ μ ∈ K, mu0 μ 0 = 0) ∧
      (∀ μ ∈ K, ContDiff ℝ 1 (mu0 μ) ∧ 0 < deriv (mu0 μ) 0) ∧
      (∀ μ ∈ K, ∀ α, |α| ≤ δ0 → cmu0 ≤ deriv (mu0 μ) α ∧ deriv (mu0 μ) α ≤ Cmu0) ∧
      -- `mu0_S0`
      (∀ μ ∈ K, ∀ X, X ≤ F.bandHi μ → F.bandHi μ - X ≤ δ0 →
        Real.pi * mu0 μ (F.bandHi μ - X) =
          ∫ u in (0 : ℝ)..F.L, Real.arccos ((X - F.B 0 μ u) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) u)))) ∧
      -- `zeta_T`
      (∀ μ ∈ K, ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η → 0 ≤ uc μ + x → uc μ + x ≤ F.L →
        Tfun F.L (F.G 0 μ) (F.B 0 μ) (F.bandHi μ - α) (uc μ + x) ≤ 0 →
        cT * (-Tfun F.L (F.G 0 μ) (F.B 0 μ) (F.bandHi μ - α) (uc μ + x)) ≤ zeta μ α x ^ 2 / 4 - mu0 μ α) ∧
      -- `C^3` regularity with uniform bounds on `Icc (-2 * η) (2 * η)`
      (∀ μ ∈ K, ∀ α, |α| ≤ δ0 →
        ContDiffOn ℝ 3 (zeta μ α) (Icc (-2 * η) (2 * η)) ∧
        ∀ i ≤ 3, ∀ x ∈ Icc (-2 * η) (2 * η),
          |iteratedDerivWithin i (zeta μ α) (Icc (-2 * η) (2 * η)) x| ≤ C3) ∧
      -- Joint continuity
      ContinuousOn (fun p : Par × ℝ × ℝ => zeta p.1 p.2.1 p.2.2) (K ×ˢ Icc (-δ0) δ0 ×ˢ Icc (-2 * η) (2 * η)) ∧
      ContinuousOn (fun p : Par × ℝ => mu0 p.1 p.2) (K ×ˢ Icc (-δ0) δ0) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨1 / 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, fun _ _ x => x, fun _ α => α,
      by norm_num, one_pos, le_rfl, one_pos, zero_le_one, one_pos, one_pos, le_rfl, one_pos, zero_le_one,
      by norm_num, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp⟩
  have h2η : -2 * η < 2 * η := by linarith
  obtain ⟨gstar, hHg⟩ := hH
  obtain ⟨S⟩ := build_soft_pc_inner F hK hKne ⟨gstar, hHg⟩ hR hη uc huc_spec hucη
  obtain ⟨G⟩ := build_soft_pc_glued F hK hKne hR hη huc_spec hucη S
  have hsubδ0 : Icc (-S.δ0) S.δ0 ⊆ Icc (-S.α1) S.α1 := Icc_subset_Icc (by linarith [S.hδ0_α1]) S.hδ0_α1
  set zeta : Par → ℝ → ℝ → ℝ := fun μ α => extC1Linear (-2 * η) (2 * η) (G.ζ_col μ α)
  set mu0 : Par → ℝ → ℝ := fun μ => extC1Linear (-S.δ0) S.δ0 (S.μ₀_loc μ)
  have hzeta_deriv_all : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x : ℝ,
      G.dm ≤ deriv (zeta μ α) x ∧ deriv (zeta μ α) x ≤ G.dp := fun μ hμ α hα x =>
    extC1Linear_deriv_bounds h2η ((G.hζc_cd μ hμ α hα).of_le (by norm_num)) (G.hζ_col_slope μ hμ α hα) x
  have hzeta_strict : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, StrictMono (zeta μ α) := fun μ hμ α hα =>
    strictMono_of_deriv_pos (fun x => lt_of_lt_of_le G.hdm_pos (hzeta_deriv_all μ hμ α hα x).1)
  set cz1 := S.z_lo ^ 2 / 2
  have hcz1_pos : 0 < cz1 := by have := S.hz_lo_pos; positivity
  have hzeta_far_all : ∀ μ ∈ K, ∀ α ∈ Icc (-S.δ0) S.δ0, ∀ x : ℝ, η / 4 ≤ |x| →
      4 * max (mu0 μ α) 0 + cz1 ≤ zeta μ α x ^ 2 ∧ (x < 0 → zeta μ α x ≤ 0) ∧ (0 < x → 0 ≤ zeta μ α x) := by
    intro μ hμ α hα x hxabs
    have hm_le : 4 * max (mu0 μ α) 0 ≤ S.z_lo ^ 2 / 2 := by
      have h1 : mu0 μ α = S.μ₀_loc μ α := extC1Linear_eq hα
      rw [h1]
      have h2 := (S.hμ0_in_m μ hμ α hα).2
      have h3 : max (S.μ₀_loc μ α) 0 ≤ S.m_hi := max_le h2 S.hm_hi_nn
      linarith [S.hδ0_4m]
    rcases le_or_gt 0 x with hx0 | hx0
    · have hge : S.x_in ≤ x := by rw [abs_of_nonneg hx0] at hxabs; linarith [S.hx_in_η]
      have hz_ge : S.z_lo ≤ zeta μ α x := by
        have h1 : zeta μ α S.x_in ≤ zeta μ α x := (hzeta_strict μ hμ α hα).monotone hge
        have h2 : zeta μ α S.x_in = S.ζ_in μ α S.x_in := by
          dsimp only [zeta]
          rw [extC1Linear_eq ⟨by linarith [S.hx_in_pos, S.hx_in_η], by linarith [S.hx_in_η]⟩,
            G.hζc_M μ hμ α hα S.x_in (right_mem_Icc.mpr (by linarith [S.hx_in_pos]))]
        rw [h2] at h1
        exact (S.hζin_pos_R μ hμ α hα S.x_in ⟨by linarith [S.hx_in_pos], le_rfl⟩).trans h1
      refine ⟨by dsimp only [cz1]; nlinarith only [hz_ge, S.hz_lo_pos, hm_le],
        fun hlt => by linarith, fun _ => by linarith [S.hz_lo_pos]⟩
    · have hle : x ≤ -S.x_in := by rw [abs_of_neg hx0] at hxabs; linarith [S.hx_in_η]
      have hz_le : zeta μ α x ≤ -S.z_lo := by
        have h1 : zeta μ α x ≤ zeta μ α (-S.x_in) := (hzeta_strict μ hμ α hα).monotone hle
        have h2 : zeta μ α (-S.x_in) = S.ζ_in μ α (-S.x_in) := by
          dsimp only [zeta]
          rw [extC1Linear_eq ⟨by linarith [S.hx_in_η], by linarith [S.hx_in_pos, S.hx_in_η]⟩,
            G.hζc_M μ hμ α hα (-S.x_in) (left_mem_Icc.mpr (by linarith [S.hx_in_pos]))]
        rw [h2] at h1
        exact h1.trans (S.hζin_neg_L μ hμ α hα (-S.x_in) ⟨le_rfl, by linarith [S.hx_in_pos]⟩)
      refine ⟨by dsimp only [cz1]; nlinarith only [hz_le, S.hz_lo_pos, hm_le],
        fun _ => by linarith [S.hz_lo_pos], fun hgt => by linarith⟩
  set cT := (4 * G.e_hi * G.Υ_max ^ 2 * G.dp ^ 2 + 1)⁻¹
  have hcT_pos : 0 < cT := by
    have : 0 < G.e_hi := lt_trans S.he_lo_pos G.he_lt
    have := G.hΥ_max_ge1; have := lt_of_lt_of_le G.hdm_pos G.hdm_le_dp; positivity
  refine ⟨S.δ0, G.dm, G.dp, S.cZ, S.m_hi, cz1, S.cmu0, S.Cmu0, cT, G.C3, zeta, mu0,
    S.hδ0_pos, G.hdm_pos, G.hdm_le_dp, S.hcZ_pos, S.hm_hi_nn, hcz1_pos, S.hcmu0_pos, S.hCmu0_ge, hcT_pos, G.hC3_nn,
    S.hδ0_small, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `zeta_deriv`
    intro μ hμ α hα x _
    exact hzeta_deriv_all μ hμ α (abs_le.mp hα) x
  · -- `zeta_alpha`
    intro μ hμ α hα
    have hαI := abs_le.mp hα
    have h0 : zeta μ α 0 = S.ζ_t μ α 0 := by
      dsimp only [zeta]
      rw [extC1Linear_eq ⟨by linarith, by linarith⟩,
        G.hζc_M μ hμ α hαI 0 ⟨by linarith [S.hx_in_pos], by linarith [S.hx_in_pos]⟩,
        S.hζin_eq, S.ht_zero μ hμ]
    rw [h0]; exact S.hζt_alpha μ hμ α (hsubδ0 hαI)
  · -- `muS_bd` (`r = 0`)
    intro μ hμ α hα
    have hαI := abs_le.mp hα
    rw [show mu0 μ α = S.μ₀_loc μ α from extC1Linear_eq hαI]
    exact abs_le.mpr (S.hμ0_in_m μ hμ α hαI)
  · -- `zeta_far`
    intro μ hμ α hα x _ hxabs
    exact (hzeta_far_all μ hμ α (abs_le.mp hα) x hxabs).1
  · -- `zeta_far_out`
    intro μ hμ α hα x hx2 _ _
    exact (hzeta_far_all μ hμ α (abs_le.mp hα) x (by linarith)).1
  · -- `zeta_sign_out`
    intro μ hμ α hα x hxabs _ _
    exact (hzeta_far_all μ hμ α (abs_le.mp hα) x hxabs).2
  · -- `mu0_zero`
    intro μ hμ
    rw [show mu0 μ 0 = S.μ₀_loc μ 0 from extC1Linear_eq ⟨by linarith [S.hδ0_pos], by linarith [S.hδ0_pos]⟩]
    exact S.hμ0_zero μ hμ
  · -- `mu0_deriv`
    intro μ hμ
    refine ⟨extC1Linear_contDiff (by linarith [S.hδ0_pos]) ((S.hμ0_cd μ hμ).mono hsubδ0), ?_⟩
    rw [extC1Linear_deriv_eq (by linarith [S.hδ0_pos]) ((S.hμ0_cd μ hμ).mono hsubδ0)
      ⟨by linarith [S.hδ0_pos], by linarith [S.hδ0_pos]⟩,
      ← iteratedDerivWithin_one,
      iteratedDerivWithin_Icc_subset (by linarith [S.hδ0_pos]) (by linarith [S.hα1_pos]) hsubδ0 (S.hμ0_cd μ hμ)
        ⟨by linarith [S.hδ0_pos], by linarith [S.hδ0_pos]⟩,
      iteratedDerivWithin_one]
    exact lt_of_lt_of_le S.hcmu0_pos (S.hμ0_slope_lo μ hμ 0 ⟨by linarith [S.hα1_pos], by linarith [S.hα1_pos]⟩)
  · -- `mu0_slope`
    intro μ hμ α hα
    have hαI := abs_le.mp hα
    rw [extC1Linear_deriv_eq (by linarith [S.hδ0_pos]) ((S.hμ0_cd μ hμ).mono hsubδ0) hαI,
      ← iteratedDerivWithin_one,
      iteratedDerivWithin_Icc_subset (by linarith [S.hδ0_pos]) (by linarith [S.hα1_pos]) hsubδ0 (S.hμ0_cd μ hμ) hαI,
      iteratedDerivWithin_one]
    exact ⟨S.hμ0_slope_lo μ hμ α (hsubδ0 hαI), S.hμ0_slope_hi μ hμ α (hsubδ0 hαI)⟩
  · -- `mu0_S0`
    intro μ hμ X hX_le hX_sub
    set α := F.bandHi μ - X
    have hα_nn : 0 ≤ α := sub_nonneg.mpr hX_le
    have hαI : α ∈ Icc (-S.δ0) S.δ0 := ⟨by linarith [S.hδ0_pos], hX_sub⟩
    rw [show mu0 μ α = S.μ₀_loc μ α from extC1Linear_eq hαI]
    have hαR1 : α < S.R1 ^ 2 := by linarith [S.h8α1, S.hδ0_α1, S.hα1_pos]
    have hμ0_pos : 0 < α → 0 < S.μ₀_loc μ α := fun hαp => by
      have hsm : StrictMonoOn (S.μ₀_loc μ) (Icc (-S.α1) S.α1) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) (S.hμ0_cd μ hμ).continuousOn (fun β hβ => by
          rw [interior_Icc] at hβ
          rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hβ.1 hβ.2)]
          exact lt_of_lt_of_le S.hcmu0_pos (S.hμ0_slope_lo μ hμ β ⟨hβ.1.le, hβ.2.le⟩))
      rw [← S.hμ0_zero μ hμ]
      exact hsm ⟨by linarith [S.hα1_pos], by linarith [S.hα1_pos]⟩ (hsubδ0 hαI) hαp
    refine mu0_S0_of_moser (uc := uc μ) (bandHi := F.bandHi μ) F.L_pos hα_nn (by dsimp only [α]; ring)
      ⟨by linarith [(hucη μ hμ).1, S.hr_u_le], by linarith [(hucη μ hμ).2, S.hr_u_le]⟩
      S.hR1_pos hαR1 (hR.1.1 μ hμ).continuousOn (hR.2.1 μ hμ).continuousOn
      (fun u hu => lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb u hu))
      (fun h0 => by rw [h0]; exact S.hμ0_zero μ hμ) hμ0_pos
      (((S.hx_J.1 μ hμ).of_le (by norm_num)).mono (Icc_subset_Icc (by linarith [S.hR1_le]) S.hR1_le))
      (fun τ hτ => (S.hx_inv μ hμ τ ⟨by linarith [hτ.1, S.hR1_le], hτ.2.trans S.hR1_le⟩).1)
      (fun τ hτ => by
        rw [← iteratedDerivWithin_one,
          iteratedDerivWithin_Icc_subset (by linarith [S.hR1_pos]) (by linarith [S.hR_pos])
            (Icc_subset_Icc (by linarith [S.hR1_le]) S.hR1_le) ((S.hx_J.1 μ hμ).of_le (by norm_num)) hτ,
          iteratedDerivWithin_one]
        exact S.hx'_pos μ hμ τ ⟨by linarith [hτ.1, S.hR1_le], hτ.2.trans S.hR1_le⟩)
      ((S.hζt_cd μ hμ α (hsubδ0 hαI)).of_le (by norm_num))
      (fun _ => S.hζt_turn μ hμ α ⟨hα_nn, hX_sub.trans S.hδ0_α1⟩)
      (fun τ hτ => by
        have hτ2 : τ ^ 2 ≤ α := by
          have : |τ| ≤ Real.sqrt α := abs_le.mpr hτ
          have h1 := pow_le_pow_left₀ (abs_nonneg τ) this 2
          rw [sq_abs, Real.sq_sqrt hα_nn] at h1; exact h1
        have hτR1 : τ ∈ Icc (-S.R1) S.R1 := ⟨by linarith [hτ.1, (Real.sqrt_lt' S.hR1_pos).mpr hαR1],
          by linarith [hτ.2, (Real.sqrt_lt' S.hR1_pos).mpr hαR1]⟩
        have hs := S.hζt_sign μ hμ α (hsubδ0 hαI) τ hτR1
        rcases eq_or_lt_of_le hτ2 with heq | hlt
        · rw [hs.2.mpr heq]
        · nlinarith only [hs.1, hlt])
      (fun τ hτ => by
        have h := S.hζt_well_moser μ hμ α ⟨hα_nn, hX_sub⟩ τ hτ
        rw [show F.bandHi μ - α = X by dsimp only [α]; ring] at h; exact h)
      (fun u hu hor => by
        by_cases hu_out : S.x_in / 2 ≤ |u - uc μ|
        · have hgp := S.hgap μ hμ u ⟨hu.1.le, hu.2.le⟩ hu_out
          rw [(huc_spec μ hμ).2.2] at hgp
          have hf : fPlus F.L (F.G 0 μ) (F.B 0 μ) u = F.B 0 μ u + 2 * Real.sqrt (E0 F.L (F.G 0 μ) u) := rfl
          linarith [hX_sub, S.hδ0_gap]
        · push Not at hu_out
          set x := u - uc μ
          have hx_ru : x ∈ Icc (-S.r_u) S.r_u := by
            have := abs_lt.mp hu_out; constructor <;> linarith [S.hx_in_ru, S.hx_in_pos]
          have hsq := S.ht_sq μ hμ x hx_ru
          rw [show uc μ + x = u by dsimp only [x]; ring] at hsq
          have ht_strict : StrictMonoOn (S.t μ) (Icc (-S.r_u) S.r_u) :=
            strictMonoOn_of_deriv_pos (convex_Icc _ _) (S.ht_J.1 μ hμ).continuousOn (fun z hz => by
              rw [interior_Icc] at hz
              rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)]
              exact lt_of_lt_of_le S.hc_t_pos (S.ht'_lb μ hμ z ⟨hz.1.le, hz.2.le⟩))
          have hsq_lt : Real.sqrt α < S.R1 := (Real.sqrt_lt' S.hR1_pos).mpr hαR1
          have ht2_ge : α ≤ S.t μ x ^ 2 := by
            rcases hor with hL | hR
            · have hm := (S.hx_inv μ hμ (-Real.sqrt α) ⟨by linarith [S.hR1_le], by linarith [S.hR1_le, Real.sqrt_nonneg α]⟩).1
              have hlt : x < S.x_of_t μ (-Real.sqrt α) := by dsimp only [x]; linarith
              have ht_lt : S.t μ x < -Real.sqrt α := by
                have := ht_strict hx_ru ⟨hm.1.le, hm.2.le⟩ hlt
                rwa [(S.hx_inv μ hμ (-Real.sqrt α) ⟨by linarith [S.hR1_le], by linarith [S.hR1_le, Real.sqrt_nonneg α]⟩).2] at this
              have h1 : Real.sqrt α ≤ -S.t μ x := by linarith
              have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg α) h1 2
              rw [Real.sq_sqrt hα_nn, neg_sq] at h2; exact h2
            · have hm := (S.hx_inv μ hμ (Real.sqrt α) ⟨by linarith [S.hR1_le, Real.sqrt_nonneg α], by linarith [S.hR1_le]⟩).1
              have hgt : S.x_of_t μ (Real.sqrt α) < x := by dsimp only [x]; linarith
              have ht_gt : Real.sqrt α < S.t μ x := by
                have := ht_strict ⟨hm.1.le, hm.2.le⟩ hx_ru hgt
                rwa [(S.hx_inv μ hμ (Real.sqrt α) ⟨by linarith [S.hR1_le, Real.sqrt_nonneg α], by linarith [S.hR1_le]⟩).2] at this
              have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg α) ht_gt.le 2
              rw [Real.sq_sqrt hα_nn] at h2; exact h2
          have hf : fPlus F.L (F.G 0 μ) (F.B 0 μ) u = F.B 0 μ u + 2 * Real.sqrt (E0 F.L (F.G 0 μ) u) := rfl
          linarith)
  · -- `zeta_T`
    intro μ hμ α hα x hx _ _ hT
    have hαI := abs_le.mp hα
    have hxI : x ∈ Icc (-2 * η) (2 * η) := ⟨by linarith [(abs_le.mp hx).1], (abs_le.mp hx).2⟩
    have hEpos : 0 < E0 F.L (F.G 0 μ) (uc μ + x) := lt_of_lt_of_le S.he_lo_pos (S.hE0_lb μ hμ x hxI)
    have hmu0_eq : mu0 μ α = S.μ₀_loc μ α := extC1Linear_eq hαI
    have hζ_eq : zeta μ α x = G.ζ_col μ α x := extC1Linear_eq hxI
    have hdζ_eq : deriv (zeta μ α) x = derivWithin (G.ζ_col μ α) (Icc (-2 * η) (2 * η)) x :=
      extC1Linear_deriv_eq h2η ((G.hζc_cd μ hμ α hαI).of_le (by norm_num)) hxI
    rw [hmu0_eq, hζ_eq]
    have hXB_nn : 0 ≤ F.bandHi μ - α - F.B 0 μ (uc μ + x) := by
      by_cases hxout : S.x_in / 2 ≤ |x|
      · have hΥ := G.hΥ0_out_lb μ hμ α hαI x hxI hxout
        have h1 : 0 < 2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x)) := by positivity
        have h2 := (one_le_div h1).mp (G.hΥ_lo_gt1.le.trans hΥ)
        linarith
      · push Not at hxout
        have hxru : x ∈ Icc (-S.r_u) S.r_u := ⟨by linarith [(abs_lt.mp hxout).1, S.hx_in_ru, S.hx_in_pos],
          by linarith [(abs_lt.mp hxout).2, S.hx_in_ru, S.hx_in_pos]⟩
        have hsq := S.ht_sq μ hμ x hxru
        have hf : fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x) =
            F.B 0 μ (uc μ + x) + 2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x)) := rfl
        have h1 : F.bandHi μ - α - F.B 0 μ (uc μ + x) =
            2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x)) + (S.t μ x ^ 2 - α) := by linarith
        have h2 : 2 * Real.sqrt S.e_lo ≤ 2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x)) := by
          linarith [Real.sqrt_le_sqrt (S.hE0_lb μ hμ x hxI)]
        have hα_le_2 : α ≤ 2 * Real.sqrt S.e_lo := hαI.2.trans S.hδ0_e
        nlinarith only [sq_nonneg (S.t μ x), h1, h2, hα_le_2]
    have hdisp_x : 4 * S.μ₀_loc μ α ≤ G.ζ_col μ α x ^ 2 ∧
        (1 / 2 : ℝ) * Real.sqrt (G.ζ_col μ α x ^ 2 - 4 * S.μ₀_loc μ α) * deriv (zeta μ α) x =
          arccoshR ((F.bandHi μ - α - F.B 0 μ (uc μ + x)) /
            (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x)))) := by
      rw [hdζ_eq]
      by_cases hxout : S.x_in / 2 ≤ |x|
      · exact G.hζ_col_disp_out μ hμ α hαI x hxI hxout
      · push Not at hxout
        have hxM : x ∈ Icc (-S.x_in) S.x_in := ⟨by linarith [(abs_lt.mp hxout).1, S.hx_in_pos],
          by linarith [(abs_lt.mp hxout).2, S.hx_in_pos]⟩
        have hxru : x ∈ Icc (-S.r_u) S.r_u := ⟨by linarith [hxM.1, S.hx_in_ru, S.hx_in_pos],
          by linarith [hxM.2, S.hx_in_ru, S.hx_in_pos]⟩
        have ht2_ge : α ≤ S.t μ x ^ 2 := by
          have hsq := S.ht_sq μ hμ x hxru
          have hf : fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x) =
              F.B 0 μ (uc μ + x) + 2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x)) := rfl
          have h1 : (2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))) ^ 2 = 4 * E0 F.L (F.G 0 μ) (uc μ + x) := by
            rw [mul_pow, Real.sq_sqrt hEpos.le]; norm_num
          have h2 : 2 * Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x)) ≤ F.bandHi μ - α - F.B 0 μ (uc μ + x) := by
            dsimp only [Tfun] at hT; nlinarith only [hT, h1, hXB_nn, Real.sqrt_nonneg (E0 F.L (F.G 0 μ) (uc μ + x))]
          linarith
        rw [G.hζc_M μ hμ α hαI x hxM, ← iteratedDerivWithin_one,
          ← iteratedDerivWithin_Icc_subset (by linarith [S.hx_in_pos]) h2η
            (Icc_subset_Icc (by linarith [S.hx_in_η]) (by linarith [S.hx_in_η]))
            ((G.hζc_cd μ hμ α hαI).of_le (by norm_num)) hxM,
          iteratedDerivWithin_congr (G.hζc_M μ hμ α hαI) hxM, iteratedDerivWithin_one]
        exact S.hζin_disp_ge μ hμ α hαI x hxM ht2_ge
    exact zeta_T_of_disp hEpos (G.hE0_ub μ hμ x hxI) (G.hΥ0_ub μ hμ α hαI x hxI) G.hΥ_max_ge1
      (G.hdm_pos.le.trans (hzeta_deriv_all μ hμ α hαI x).1) (hzeta_deriv_all μ hμ α hαI x).2
      (lt_of_lt_of_le G.hdm_pos G.hdm_le_dp) hT hXB_nn hdisp_x.1 hdisp_x.2
  · -- `C^3` regularity with uniform bounds on `Icc (-2 * η) (2 * η)`
    intro μ hμ α hα
    have hαI := abs_le.mp hα
    have heq : EqOn (zeta μ α) (G.ζ_col μ α) (Icc (-2 * η) (2 * η)) := fun x hx => extC1Linear_eq hx
    refine ⟨(G.hζc_cd μ hμ α hαI).congr heq, fun i hi x hx => ?_⟩
    rw [iteratedDerivWithin_congr heq hx]
    exact G.hζc_bd μ hμ α hαI i hi x hx
  · -- Joint continuity of `zeta`
    exact G.hζc_cont.congr (fun p hp => extC1Linear_eq hp.2.2)
  · -- Joint continuity of `mu0`
    exact (S.hμ0_cont.mono (prod_mono Subset.rfl hsubδ0)).congr (fun p hp => extC1Linear_eq hp.2)

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_soft_pc_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_soft_pc_coord

/-! ### Goal 2: First-order shift `mu_2` and bounded corrector `B̂_1` (`lem:cha-PCcoord` (2), `thm:smo-TPC`) -/

/-- **WP4 Goal 2 (`lem:cha-PCcoord` (2), `thm:smo-TPC` at first order, `eq:cha-mu2r`,
`eq:cha-weberOlver` with `k = 1`)**: given the leading barrier shift `mu0(μ, α)` (bounded by
`Cmu` on `|α| ≤ δ0`, continuous, `mu0 μ 0 = 0`, `0 ≤ mu0 μ α` for `0 ≤ α ≤ δ0`) and a `C^3`
first-order forcing `f2(μ, α, z)` on `K × [-δ0, δ0] × [-Rz, Rz]` (`16 Cmu ≤ Rz^2`), constructs
the first-order shift `mu2(μ, α)` (`muS 1`) and bounded corrector `B1hat(μ, α, z)` solving
`(z^2 - 4 μ_0(α)) ∂_z B̂_1 + z B̂_1 = f_2(μ, α, z) + 2 μ_2(α)` on `[-Rz, Rz]`, with:
* `C^1` regularity in `z` and uniform bounds `|mu2| ≤ Cmu2` (`muS_bd` for `r = 1`),
  `|B1hat| ≤ CB1`, `|∂_z B1hat| ≤ CB1`;
* joint continuity of `(μ, α) ↦ mu2 μ α` and `(μ, α, z) ↦ B1hat μ α z`;
* exact zero-energy value `2 * mu2 μ 0 = -f2 μ 0 0`;
* uniqueness of `(mu2, B1hat)` among bounded solutions for `0 ≤ α ≤ δ0`. -/
theorem exists_soft_pc_shift_corr {Par : Type*} [TopologicalSpace Par] {K : Set Par}
    {δ0 Cmu Rz M : ℝ} (hδ0 : 0 < δ0) (hCmu : 0 ≤ Cmu) (hRz : 0 < Rz) (hM : 0 ≤ M)
    (h16 : 16 * Cmu ≤ Rz ^ 2)
    {mu0 : Par → ℝ → ℝ}
    (hmu0_bd : ∀ μ ∈ K, ∀ α, |α| ≤ δ0 → |mu0 μ α| ≤ Cmu)
    (hmu0_cont : ContinuousOn (fun p : Par × ℝ => mu0 p.1 p.2) (K ×ˢ Icc (-δ0) δ0))
    (hmu0_zero : ∀ μ ∈ K, mu0 μ 0 = 0)
    (hmu0_nn : ∀ μ ∈ K, ∀ α ∈ Icc 0 δ0, 0 ≤ mu0 μ α)
    {f2 : Par → ℝ → ℝ → ℝ}
    (hf_cd : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ContDiffOn ℝ 3 (f2 μ α) (Icc (-Rz) Rz))
    (hf_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ∀ j ≤ 3, ∀ z ∈ Icc (-Rz) Rz,
      |iteratedDerivWithin j (f2 μ α) (Icc (-Rz) Rz) z| ≤ M)
    (hf_cont : ContinuousOn (fun p : Par × ℝ × ℝ => f2 p.1 p.2.1 p.2.2) (K ×ˢ Icc (-δ0) δ0 ×ˢ Icc (-Rz) Rz))
    (hf0_cont : ∀ j < 3, ContinuousOn (fun p : Par × ℝ => iteratedDerivWithin j (f2 p.1 p.2) (Icc (-Rz) Rz) 0)
      (K ×ˢ Icc (-δ0) δ0)) :
    ∃ (mu2 : Par → ℝ → ℝ) (B1hat : Par → ℝ → ℝ → ℝ) (Cmu2 CB1 : ℝ),
      0 ≤ Cmu2 ∧ 0 ≤ CB1 ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ContDiffOn ℝ 1 (B1hat μ α) (Icc (-Rz) Rz)) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ∀ z ∈ Icc (-Rz) Rz,
        (z ^ 2 - 4 * mu0 μ α) * derivWithin (B1hat μ α) (Icc (-Rz) Rz) z + z * B1hat μ α z =
          f2 μ α z + 2 * mu2 μ α) ∧
      (∀ μ ∈ K, ∀ α, |α| ≤ δ0 → |mu2 μ α| ≤ Cmu2) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ∀ i ≤ 1, ∀ z ∈ Icc (-Rz) Rz,
        |iteratedDerivWithin i (B1hat μ α) (Icc (-Rz) Rz) z| ≤ CB1) ∧
      ContinuousOn (fun p : Par × ℝ => mu2 p.1 p.2) (K ×ˢ Icc (-δ0) δ0) ∧
      ContinuousOn (fun p : Par × ℝ × ℝ => B1hat p.1 p.2.1 p.2.2) (K ×ˢ Icc (-δ0) δ0 ×ˢ Icc (-Rz) Rz) ∧
      (∀ μ ∈ K, 2 * mu2 μ 0 = -f2 μ 0 0) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc 0 δ0, ∀ (ν' : ℝ) (B' : ℝ → ℝ),
        ContinuousOn B' (Icc (-Rz) Rz) →
        (∀ z ∈ Ioo (-Rz) Rz, z ^ 2 ≠ 4 * mu0 μ α →
          HasDerivAt B' ((f2 μ α z + 2 * ν' - z * B' z) / (z ^ 2 - 4 * mu0 μ α)) z) →
        ν' = mu2 μ α ∧ ∀ z ∈ Icc (-Rz) Rz, B' z = B1hat μ α z) := by
  set KP := K ×ˢ Icc (-δ0) δ0
  set f2' : (Par × ℝ) → ℝ → ℝ → ℝ := fun p _ z => f2 p.1 p.2 z
  obtain ⟨ν, B1, Cmu2, CB1, hCmu2, hCB1, hB1_cd, hB1_ode, hν_bd, hB1_bd,
      hν_cont, hB1_cont, hν0, huniq⟩ :=
    wt_tpc_first_order (K := KP) hRz hCmu hM h16 (f₂ := f2')
      (fun p hp _ _ => hf_cd p.1 hp.1 p.2 hp.2)
      (fun p hp _ _ j hj z hz => hf_bd p.1 hp.1 p.2 hp.2 j hj z hz)
      ((hf_cont.comp (((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))).continuousOn
          (s := KP ×ˢ Icc (-Cmu) Cmu ×ˢ Icc (-Rz) Rz))
        (fun q hq => ⟨hq.1.1, hq.1.2, hq.2.2⟩)).congr (fun _ _ => rfl))
      (fun j hj => ((hf0_cont j hj).comp (continuousOn_fst (s := KP ×ˢ Icc (-Cmu) Cmu)) (fun q hq => hq.1)).congr (fun _ _ => rfl))
  set mu2 : Par → ℝ → ℝ := fun μ α => ν (μ, α) (mu0 μ α)
  set B1hat : Par → ℝ → ℝ → ℝ := fun μ α z => B1 (μ, α) (mu0 μ α) z
  have hmu0_in : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, mu0 μ α ∈ Icc (-Cmu) Cmu := fun μ hμ α hα =>
    abs_le.mp (hmu0_bd μ hμ α (abs_le.mpr hα))
  refine ⟨mu2, B1hat, Cmu2, CB1, hCmu2, hCB1,
    fun μ hμ α hα => hB1_cd (μ, α) ⟨hμ, hα⟩ (mu0 μ α) (hmu0_in μ hμ α hα),
    fun μ hμ α hα z hz => hB1_ode (μ, α) ⟨hμ, hα⟩ (mu0 μ α) (hmu0_in μ hμ α hα) z hz,
    fun μ hμ α hα => hν_bd (μ, α) ⟨hμ, abs_le.mp hα⟩ (mu0 μ α) (hmu0_in μ hμ α (abs_le.mp hα)),
    fun μ hμ α hα i hi z hz => hB1_bd (μ, α) ⟨hμ, hα⟩ (mu0 μ α) (hmu0_in μ hμ α hα) i hi z hz,
    ?_, ?_, ?_, ?_⟩
  · -- Joint continuity of `mu2`
    exact (hν_cont.comp (continuousOn_id.prodMk hmu0_cont)
      (fun p hp => ⟨hp, hmu0_in p.1 hp.1 p.2 hp.2⟩)).congr (fun _ _ => rfl)
  · -- Joint continuity of `B1hat`
    have hmap : ContinuousOn (fun p : Par × ℝ × ℝ => ((p.1, p.2.1), mu0 p.1 p.2.1, p.2.2))
        (K ×ˢ Icc (-δ0) δ0 ×ˢ Icc (-Rz) Rz) :=
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn).prodMk
        (((hmu0_cont.comp ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
            (s := K ×ˢ Icc (-δ0) δ0 ×ˢ Icc (-Rz) Rz))
          (fun p hp => ⟨hp.1, hp.2.1⟩)).congr (fun _ _ => rfl)).prodMk
          (continuous_snd.comp continuous_snd).continuousOn)
    exact (hB1_cont.comp hmap (fun p hp => ⟨⟨hp.1, hp.2.1⟩, hmu0_in p.1 hp.1 p.2.1 hp.2.1, hp.2.2⟩)).congr
      (fun _ _ => rfl)
  · -- `2 * mu2 μ 0 = -f2 μ 0 0`
    intro μ hμ
    dsimp only [mu2]
    rw [hmu0_zero μ hμ]
    exact hν0 (μ, 0) ⟨hμ, by linarith, by linarith⟩
  · -- Uniqueness for `0 ≤ α ≤ δ0`
    intro μ hμ α hα ν' B' hB'_cont hB'_ode
    have hαI : α ∈ Icc (-δ0) δ0 := ⟨by linarith [hα.1], hα.2⟩
    have hm_nn : 0 ≤ mu0 μ α := hmu0_nn μ hμ α hα
    have hm_le : mu0 μ α ≤ Cmu := (hmu0_in μ hμ α hαI).2
    exact huniq (μ, α) ⟨hμ, hαI⟩ (mu0 μ α) ⟨hm_nn, hm_le⟩ ν' B' hB'_cont hB'_ode

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_soft_pc_shift_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_soft_pc_shift_corr

end FormalResearch.JacobiEigenvectors.Charts
