module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkGlobal

/-!
# Paper J, WP3b (turn & collision local chart): uniform `C^3` gluing near `u = u_-(X)`

Constructs the uniform local turning-point / hard-edge collision chart `η(μ, X; x)` solving
`Lfun x ρ (η x) = Rfun (bulkQExt ...) u_- ρ x` (`eq:smo-SWC.15`) on `|x| < x_0`, proves its joint
continuity in `(μ, X, x)`, its `C^3` regularity in `x` with uniform bounds on `K × [Jlo, Jhi]`,
and glues `Z_loc(u) = 2 ρ + (u - u_-) η(u - u_-)` to the global `bulkWeberY` on `|u - u_-| < x_0`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

section BulkTurn

variable {Par : Type*} [TopologicalSpace Par]

/-- `ContinuousOn` version of `continuous_integral_Icc_of_continuous`. -/
lemma continuousOn_integral_Icc_of_continuousOn {α : Type*} [TopologicalSpace α]
    {S : Set α} {a b : ℝ} (hab : a ≤ b) {H : α → ℝ → ℝ}
    (hH : ContinuousOn (fun p : α × ℝ => H p.1 p.2) (S ×ˢ Icc a b)) :
    ContinuousOn (fun p => ∫ t in a..b, H p t) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_integral_Icc_of_continuous (α := S) hab (H := fun p t => H p.1 t) ?_
  exact hH.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)) (fun q => ⟨q.1.2, q.2.2⟩)

/-- `etaStar` is continuous on `{ (ρ, b) | 0 < 1 - ρ * b }`. -/
lemma etaStar_continuousOn :
    ContinuousOn (fun q : ℝ × ℝ => etaStar q.1 q.2) {q : ℝ × ℝ | 0 < 1 - q.1 * q.2} := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < 1 - q.1 * q.2}
  have hint_c : ContinuousOn
      (fun q : ℝ × ℝ => ∫ t in (0 : ℝ)..1, (1 / 3 : ℝ) * (1 - t * q.1 * q.2) ^ (-(2 / 3 : ℝ))) S := by
    refine continuousOn_integral_Icc_of_continuousOn zero_le_one ?_
    refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) ?_)
    rintro ⟨⟨ρ, b⟩, t⟩ ⟨hS, ht⟩
    refine Or.inl ?_
    have hpos : 0 < 1 - ρ * b := hS
    have hconv : 1 - t * ρ * b = (1 - t) + t * (1 - ρ * b) := by ring
    have : 0 < (1 - t) + t * (1 - ρ * b) := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · linarith
      · nlinarith only [ht.2, ht_pos, hpos]
    linarith only [hconv, this]
  unfold etaStar
  exact continuousOn_snd.mul hint_c

/-- Joint continuity of `Lfun` on `omegaH`. -/
lemma Lfun3_continuousOn : ContinuousOn (fun q : ℝ × ℝ × ℝ => Lfun q.1 q.2.1 q.2.2) omegaH :=
  Lfun3_contDiffOn.continuousOn

/-- Joint continuity of `PhiH` on `omegaH`. -/
lemma PhiH3_continuousOn : ContinuousOn (fun q : ℝ × ℝ × ℝ => PhiH q.1 q.2.1 q.2.2) omegaH :=
  PhiH3_contDiffOn.continuousOn

/-- Compactness of a closed bounded subset of `omegaH` defined by a uniform positive lower bound
on `Hfac` over `t ∈ [0, 1]`. -/
lemma isCompact_omegaH_sub {M_x M_ρ M_y c_H : ℝ} (hcH : 0 < c_H) :
    IsCompact {q : ℝ × ℝ × ℝ | |q.1| ≤ M_x ∧ |q.2.1| ≤ M_ρ ∧ |q.2.2| ≤ M_y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, c_H ≤ Hfac q.1 q.2.1 (t * q.2.2)} ∧
    {q : ℝ × ℝ × ℝ | |q.1| ≤ M_x ∧ |q.2.1| ≤ M_ρ ∧ |q.2.2| ≤ M_y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, c_H ≤ Hfac q.1 q.2.1 (t * q.2.2)} ⊆ omegaH := by
  let S : Set (ℝ × ℝ × ℝ) :=
    {q : ℝ × ℝ × ℝ | |q.1| ≤ M_x ∧ |q.2.1| ≤ M_ρ ∧ |q.2.2| ≤ M_y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, c_H ≤ Hfac q.1 q.2.1 (t * q.2.2)}
  have hsub_box : S ⊆ Icc (-M_x) M_x ×ˢ (Icc (-M_ρ) M_ρ ×ˢ Icc (-M_y) M_y) := by
    intro q hq
    exact ⟨abs_le.mp hq.1, abs_le.mp hq.2.1, abs_le.mp hq.2.2.1⟩
  have hclosed : IsClosed S := by
    have hc1 : IsClosed {q : ℝ × ℝ × ℝ | |q.1| ≤ M_x} := isClosed_le (by fun_prop) continuous_const
    have hc2 : IsClosed {q : ℝ × ℝ × ℝ | |q.2.1| ≤ M_ρ} := isClosed_le (by fun_prop) continuous_const
    have hc3 : IsClosed {q : ℝ × ℝ × ℝ | |q.2.2| ≤ M_y} := isClosed_le (by fun_prop) continuous_const
    have hc4 : IsClosed {q : ℝ × ℝ × ℝ | ∀ t ∈ Icc (0 : ℝ) 1, c_H ≤ Hfac q.1 q.2.1 (t * q.2.2)} := by
      have : {q : ℝ × ℝ × ℝ | ∀ t ∈ Icc (0 : ℝ) 1, c_H ≤ Hfac q.1 q.2.1 (t * q.2.2)} =
          ⋂ t ∈ Icc (0 : ℝ) 1, {q : ℝ × ℝ × ℝ | c_H ≤ Hfac q.1 q.2.1 (t * q.2.2)} := by
        ext q; simp
      rw [this]
      exact isClosed_biInter fun t _ => isClosed_le continuous_const (by unfold Hfac; fun_prop)
    have hS_eq : S = ({q : ℝ × ℝ × ℝ | |q.1| ≤ M_x} ∩ {q : ℝ × ℝ × ℝ | |q.2.1| ≤ M_ρ}) ∩
        {q : ℝ × ℝ × ℝ | |q.2.2| ≤ M_y} ∩ {q : ℝ × ℝ × ℝ | ∀ t ∈ Icc (0 : ℝ) 1, c_H ≤ Hfac q.1 q.2.1 (t * q.2.2)} := by
      ext q; simp [S, and_assoc]
    rw [hS_eq]
    exact ((hc1.inter hc2).inter hc3).inter hc4
  have hbox_comp : IsCompact (Icc (-M_x) M_x ×ˢ (Icc (-M_ρ) M_ρ ×ˢ Icc (-M_y) M_y)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine ⟨hbox_comp.of_isClosed_subset hclosed hsub_box, fun q hq t ht => lt_of_lt_of_le hcH (hq.2.2.2 t ht)⟩

/-- Uniform `iteratedFDeriv` bound on a compact subset of an open set where `F` is `C^3`. -/
lemma exists_uniform_iteratedFDeriv_bound {F : ℝ × ℝ × ℝ → ℝ} {U S : Set (ℝ × ℝ × ℝ)}
    (hUo : IsOpen U) (hSc : IsCompact S) (hSU : S ⊆ U) (hF : ContDiffOn ℝ 3 F U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 3, ∀ q ∈ S, ‖iteratedFDeriv ℝ k F q‖ ≤ C := by
  have hk_bd : ∀ k ≤ 3, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ q ∈ S, ‖iteratedFDeriv ℝ k F q‖ ≤ Ck := by
    intro k hk
    have hcont : ContinuousOn (fun q => ‖iteratedFDeriv ℝ k F q‖) S := by
      have h1 : ContinuousOn (iteratedFDerivWithin ℝ k F U) U :=
        hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hUo.uniqueDiffOn
      have h2 : ContinuousOn (fun q => ‖iteratedFDerivWithin ℝ k F U q‖) S := (h1.mono hSU).norm
      exact h2.congr fun q hq => by dsimp only; rw [iteratedFDerivWithin_of_isOpen k hUo (hSU hq)]
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨0, le_rfl, fun _ hq => False.elim hq⟩
    · obtain ⟨q0, _, hmax⟩ := hSc.exists_isMaxOn hSne hcont
      exact ⟨‖iteratedFDeriv ℝ k F q0‖, norm_nonneg _, fun q hq => isMaxOn_iff.mp hmax q hq⟩
  obtain ⟨C0, hC0, hb0⟩ := hk_bd 0 (by omega)
  obtain ⟨C1, hC1, hb1⟩ := hk_bd 1 (by omega)
  obtain ⟨C2, hC2, hb2⟩ := hk_bd 2 (by omega)
  obtain ⟨C3, hC3, hb3⟩ := hk_bd 3 (by omega)
  refine ⟨max (max C0 C1) (max C2 C3), le_trans hC0 (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun k hk q hq => ?_⟩
  interval_cases k
  · exact (hb0 q hq).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact (hb1 q hq).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact (hb2 q hq).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (hb3 q hq).trans (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Helper: downgrade `PrincipalReg F K 4` to `PrincipalReg F K 2`. -/
lemma principalReg_four_to_two {F : SymbolFamily Par} {K : Set Par} (hreg : PrincipalReg F K 4) :
    PrincipalReg F K 2 :=
  ⟨⟨fun μ hμ => (hreg.1.1 μ hμ).of_le (by decide), fun i hi => hreg.1.2 i (by omega)⟩,
   ⟨fun μ hμ => (hreg.2.1 μ hμ).of_le (by decide), fun i hi => hreg.2.2 i (by omega)⟩⟩

set_option maxHeartbeats 400000 in
/-- Step A (existence, positivity, and joint continuity): construct the uniform local root `η(μ, X; x)`
on `P ×ˢ Icc (-x0) x0` when `P = K ×ˢ Icc Jlo Jhi` is compact and nonempty. -/
private lemma bulk_turn_local_eta_exists {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hP_ne : (K ×ˢ Icc Jlo Jhi).Nonempty) :
    let P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi
    let a : ℝ := -((c + σ) / 16)
    ∃ (x0 cH1 M_ρ M_y M_q1 M_q : ℝ) (η : Par × ℝ → ℝ → ℝ),
      0 < x0 ∧ x0 < min ((c + σ) / 32) (σ / 2) ∧ 0 < cH1 ∧
      0 ≤ M_ρ ∧ 0 ≤ M_y ∧ 0 ≤ M_q1 ∧ 0 ≤ M_q ∧
      (∀ p ∈ P, ∀ x ∈ Icc (-x0) x0, F.uMinus p.1 p.2 + x ∈ Ioo a (c + σ)) ∧
      (∀ p ∈ P, |bulkRho F p.1 p.2| ≤ M_ρ) ∧
      (∀ p ∈ P, ∀ x ∈ Icc (-x0) x0, |η p x| ≤ M_y) ∧
      (∀ p ∈ P, ∀ x ∈ Icc (-x0) x0, |qHadamard (bulkQExt F p.1 p.2) (F.uMinus p.1 p.2) x| ≤ M_q1) ∧
      (∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ p ∈ P, ∀ u ∈ Icc a (c + σ),
        |iteratedDerivWithin k (bulkQExt F p.1 p.2) (Icc a (c + σ)) u| ≤ M_q) ∧
      (∀ p ∈ P, ∀ x ∈ Icc (-x0) x0, ∀ t ∈ Icc (0 : ℝ) 1,
        cH1 ≤ Hfac x (bulkRho F p.1 p.2) (t * η p x)) ∧
      (∀ p ∈ P, ∀ x ∈ Icc (-x0) x0, ∀ t ∈ Icc (0 : ℝ) 1,
        cH1 ≤ Hfac x (bulkRho F p.1 p.2) (t * qHadamard (bulkQExt F p.1 p.2) (F.uMinus p.1 p.2) x)) ∧
      (∀ p ∈ P, ∀ x ∈ Icc (-x0) x0,
        Lfun x (bulkRho F p.1 p.2) (η p x) = Rfun (bulkQExt F p.1 p.2) (F.uMinus p.1 p.2) (bulkRho F p.1 p.2) x) ∧
      (∀ p ∈ P, η p 0 = etaStar (bulkRho F p.1 p.2) (deriv (bulkQExt F p.1 p.2) (F.uMinus p.1 p.2))) ∧
      ContinuousOn (fun q : (Par × ℝ) × ℝ => η q.1 q.2) (P ×ˢ Icc (-x0) x0) := by
  intro P a
  have hP_comp : IsCompact P := hK.prod isCompact_Icc
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  let r0 : ℝ := min ((c + σ) / 32) (σ / 2)
  have hr0_pos : 0 < r0 := lt_min (by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]) (by linarith [hgeom.2.2.1])
  have ha_neg : a < 0 := by simp only [a]; linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have ⟨_, _, hExt_c⟩ := bulkQExt_reg (Jlo := Jlo) (Jhi := Jhi) hhyp hreg hgeom
  have hum_c : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) P :=
    bulk_uMinus_continuousOn hhyp hreg2 hband hgeom hoverlap
  have ⟨hpt, hrho_c, _, _, _, _⟩ :=
    bulk_rho_and_turn_slope hK hhyp hreg hband hgeom hoverlap
  let ρf : Par × ℝ → ℝ := fun p => bulkRho F p.1 p.2
  let umf : Par × ℝ → ℝ := fun p => F.uMinus p.1 p.2
  let bf : Par × ℝ → ℝ := fun p => deriv (bulkQExt F p.1 p.2) (umf p)
  let ηsf : Par × ℝ → ℝ := fun p => etaStar (ρf p) (bf p)
  let q1f : (Par × ℝ) × ℝ → ℝ := fun q => qHadamard (bulkQExt F q.1.1 q.1.2) (umf q.1) q.2
  have hdom_in : ∀ p ∈ P, ∀ x ∈ Icc (-r0) r0, umf p + x ∈ Ioo a (c + σ) := by
    intro p hp x hx
    have hup := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp.1 hp.2
    have hr1 : r0 ≤ (c + σ) / 32 := min_le_left _ _
    have hr2 : r0 ≤ σ / 2 := min_le_right _ _
    constructor
    · simp only [a]; linarith [hup.1, hx.1, hr1, hgeom.1, hgeom.2.1, hgeom.2.2.1]
    · linarith [hup.2.1, hx.2, hr2, hgeom.2.1, hgeom.2.2.1]
  have hbf_c : ContinuousOn bf P := by
    have hpair : ContinuousOn (fun p : Par × ℝ => (p, umf p)) P := continuousOn_id.prodMk hum_c
    have hmaps : MapsTo (fun p : Par × ℝ => (p, umf p)) P (P ×ˢ Icc a (c + σ)) := fun p hp =>
      ⟨hp, Ioo_subset_Icc_self (by simpa using hdom_in p hp 0 ⟨by linarith, by linarith⟩)⟩
    refine ((hExt_c 1 (by norm_num)).comp hpair hmaps).congr fun p hp => ?_
    dsimp only [Function.comp_apply, bf]
    rw [iteratedDerivWithin_one]
    have hIoo := hdom_in p hp 0 ⟨by linarith, by linarith⟩
    rw [add_zero] at hIoo
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hIoo.1 hIoo.2)).symm
  have hηsf_c : ContinuousOn ηsf P :=
    etaStar_continuousOn.comp (hrho_c.prodMk hbf_c) fun p hp => (hpt p.1 hp.1 p.2 hp.2).2.2
  have hq1f_c : ContinuousOn q1f (P ×ˢ Icc (-r0) r0) := by
    have hrew : ∀ q ∈ P ×ˢ Icc (-r0) r0,
        q1f q = ∫ t in (0 : ℝ)..1,
          iteratedDerivWithin 1 (bulkQExt F q.1.1 q.1.2) (Icc a (c + σ)) (umf q.1 + t * q.2) := by
      intro q hq
      unfold q1f qHadamard
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      have htx : t * q.2 ∈ Icc (-r0) r0 := by
        constructor <;> nlinarith only [ht.1, ht.2, hq.2.1, hq.2.2]
      have hIoo := hdom_in q.1 hq.1 (t * q.2) htx
      rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds (Icc_mem_nhds hIoo.1 hIoo.2)]
    refine ContinuousOn.congr ?_ hrew
    refine continuousOn_integral_Icc_of_continuousOn zero_le_one ?_
    have harg : ContinuousOn (fun w : ((Par × ℝ) × ℝ) × ℝ => (w.1.1, umf w.1.1 + w.2 * w.1.2))
        ((P ×ˢ Icc (-r0) r0) ×ˢ Icc (0 : ℝ) 1) := by
      have hw11 : ContinuousOn (fun w : ((Par × ℝ) × ℝ) × ℝ => w.1.1) ((P ×ˢ Icc (-r0) r0) ×ˢ Icc (0 : ℝ) 1) :=
        (continuous_fst.comp continuous_fst).continuousOn
      have hw12 : ContinuousOn (fun w : ((Par × ℝ) × ℝ) × ℝ => w.1.2) ((P ×ˢ Icc (-r0) r0) ×ˢ Icc (0 : ℝ) 1) :=
        (continuous_snd.comp continuous_fst).continuousOn
      exact hw11.prodMk ((hum_c.comp hw11 (fun w hw => hw.1.1)).add (continuousOn_snd.mul hw12))
    have hmaps : MapsTo (fun w : ((Par × ℝ) × ℝ) × ℝ => (w.1.1, umf w.1.1 + w.2 * w.1.2))
        ((P ×ˢ Icc (-r0) r0) ×ˢ Icc (0 : ℝ) 1) (P ×ˢ Icc a (c + σ)) := by
      rintro ⟨⟨p, x⟩, t⟩ ⟨⟨hp, hx⟩, ht⟩
      refine ⟨hp, Ioo_subset_Icc_self (hdom_in p hp (t * x) ⟨by nlinarith only [ht.1, ht.2, hx.1, hx.2],
        by nlinarith only [ht.1, ht.2, hx.1, hx.2]⟩)⟩
    exact (hExt_c 1 (by norm_num)).comp harg hmaps
  obtain ⟨pρ, _, hmax_ρ⟩ := hP_comp.exists_isMaxOn hP_ne hrho_c.abs
  let M_ρ : ℝ := |ρf pρ|
  have hMρ_nn : 0 ≤ M_ρ := abs_nonneg _
  have hρ_le : ∀ p ∈ P, |ρf p| ≤ M_ρ := fun p hp => isMaxOn_iff.mp hmax_ρ p hp
  obtain ⟨pη, _, hmax_η⟩ := hP_comp.exists_isMaxOn hP_ne hηsf_c.abs
  let M_η0 : ℝ := |ηsf pη|
  have hMη0_nn : 0 ≤ M_η0 := abs_nonneg _
  have hηs_le : ∀ p ∈ P, |ηsf p| ≤ M_η0 := fun p hp => isMaxOn_iff.mp hmax_η p hp
  have hPr0_comp : IsCompact (P ×ˢ Icc (-r0) r0) := hP_comp.prod isCompact_Icc
  have hPr0_ne : (P ×ˢ Icc (-r0) r0).Nonempty := hP_ne.prod ⟨0, neg_nonpos.mpr hr0_pos.le, hr0_pos.le⟩
  obtain ⟨pq1, _, hmax_q1⟩ := hPr0_comp.exists_isMaxOn hPr0_ne hq1f_c.abs
  let M_q1 : ℝ := |q1f pq1|
  have hMq1_nn : 0 ≤ M_q1 := abs_nonneg _
  have hq1_le : ∀ p ∈ P, ∀ x ∈ Icc (-r0) r0, |q1f (p, x)| ≤ M_q1 := fun p hp x hx =>
    isMaxOn_iff.mp hmax_q1 (p, x) ⟨hp, hx⟩
  have hMq_ex : ∃ M_q : ℝ, 0 ≤ M_q ∧ ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ p ∈ P,
      ∀ u ∈ Icc a (c + σ), |iteratedDerivWithin k (bulkQExt F p.1 p.2) (Icc a (c + σ)) u| ≤ M_q := by
    have hPI_comp : IsCompact (P ×ˢ Icc a (c + σ)) := hP_comp.prod isCompact_Icc
    have hPI_ne : (P ×ˢ Icc a (c + σ)).Nonempty :=
      hP_ne.prod ⟨0, ha_neg.le, by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]⟩
    have hk_bd : ∀ k ≤ 4, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ p ∈ P, ∀ u ∈ Icc a (c + σ),
        |iteratedDerivWithin k (bulkQExt F p.1 p.2) (Icc a (c + σ)) u| ≤ Ck := by
      intro k hk
      obtain ⟨w0, _, hmax⟩ := hPI_comp.exists_isMaxOn hPI_ne (hExt_c k hk).abs
      exact ⟨|iteratedDerivWithin k (bulkQExt F w0.1.1 w0.1.2) (Icc a (c + σ)) w0.2|,
        abs_nonneg _, fun p hp u hu => isMaxOn_iff.mp hmax (p, u) ⟨hp, hu⟩⟩
    obtain ⟨C1, hC1, hb1⟩ := hk_bd 1 (by omega)
    obtain ⟨C2, _, hb2⟩ := hk_bd 2 (by omega)
    obtain ⟨C3, _, hb3⟩ := hk_bd 3 (by omega)
    obtain ⟨C4, _, hb4⟩ := hk_bd 4 (by omega)
    refine ⟨max (max C1 C2) (max C3 C4), le_trans hC1 (le_trans (le_max_left _ _) (le_max_left _ _)),
      fun k hk p hp u hu => ?_⟩
    fin_cases hk
    · exact (hb1 p hp u hu).trans (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact (hb2 p hp u hu).trans (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact (hb3 p hp u hu).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact (hb4 p hp u hu).trans (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨M_q, hMq_nn, hMq_bd⟩ := hMq_ex
  -- Uniform positivity of `Hfac 0 (ρf p) (t * ηsf p)` and `Hfac 0 (ρf p) (t * bf p)`
  have hP01_comp : IsCompact (P ×ˢ Icc (0 : ℝ) 1) := hP_comp.prod isCompact_Icc
  have hP01_ne : (P ×ˢ Icc (0 : ℝ) 1).Nonempty := hP_ne.prod ⟨0, le_rfl, zero_le_one⟩
  have hHη_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => Hfac 0 (ρf w.1) (w.2 * ηsf w.1)) (P ×ˢ Icc 0 1) := by
    unfold Hfac
    have hρ1 : ContinuousOn (fun w : (Par × ℝ) × ℝ => ρf w.1) (P ×ˢ Icc 0 1) :=
      hrho_c.comp continuousOn_fst (fun w hw => hw.1)
    have hη1 : ContinuousOn (fun w : (Par × ℝ) × ℝ => ηsf w.1) (P ×ˢ Icc 0 1) :=
      hηsf_c.comp continuousOn_fst (fun w hw => hw.1)
    exact (continuousOn_const.sub ((continuousOn_const.mul hρ1).mul (continuousOn_snd.mul hη1))).sub
      (continuousOn_const.mul ((continuousOn_snd.mul hη1).pow 2))
  have hHb_c : ContinuousOn (fun w : (Par × ℝ) × ℝ => Hfac 0 (ρf w.1) (w.2 * bf w.1)) (P ×ˢ Icc 0 1) := by
    unfold Hfac
    have hρ1 : ContinuousOn (fun w : (Par × ℝ) × ℝ => ρf w.1) (P ×ˢ Icc 0 1) :=
      hrho_c.comp continuousOn_fst (fun w hw => hw.1)
    have hb1 : ContinuousOn (fun w : (Par × ℝ) × ℝ => bf w.1) (P ×ˢ Icc 0 1) :=
      hbf_c.comp continuousOn_fst (fun w hw => hw.1)
    exact (continuousOn_const.sub ((continuousOn_const.mul hρ1).mul (continuousOn_snd.mul hb1))).sub
      (continuousOn_const.mul ((continuousOn_snd.mul hb1).pow 2))
  obtain ⟨wη0, hwη0, hmin_Hη⟩ := hP01_comp.exists_isMinOn hP01_ne hHη_c
  obtain ⟨wb0, hwb0, hmin_Hb⟩ := hP01_comp.exists_isMinOn hP01_ne hHb_c
  have hHη_pos0 : 0 < Hfac 0 (ρf wη0.1) (wη0.2 * ηsf wη0.1) :=
    Hfac_zero_etaStar_pos (hpt wη0.1.1 hwη0.1.1 wη0.1.2 hwη0.1.2).2.2 wη0.2 hwη0.2
  have hHb_pos0 : 0 < Hfac 0 (ρf wb0.1) (wb0.2 * bf wb0.1) := by
    unfold Hfac
    have hsl : 0 < 1 - ρf wb0.1 * bf wb0.1 := (hpt wb0.1.1 hwb0.1.1 wb0.1.2 hwb0.1.2).2.2
    have hconv : 1 - wb0.2 * (ρf wb0.1 * bf wb0.1) = (1 - wb0.2) + wb0.2 * (1 - ρf wb0.1 * bf wb0.1) := by ring
    have h1 : 0 < (1 - wb0.2) + wb0.2 * (1 - ρf wb0.1 * bf wb0.1) := by
      rcases hwb0.2.1.eq_or_lt with h0 | ht_pos
      · rw [← h0]; linarith
      · nlinarith only [hwb0.2.2, ht_pos, hsl]
    nlinarith only [hconv, h1]
  let c_H0 : ℝ := min (Hfac 0 (ρf wη0.1) (wη0.2 * ηsf wη0.1)) (Hfac 0 (ρf wb0.1) (wb0.2 * bf wb0.1))
  have hcH0_pos : 0 < c_H0 := lt_min hHη_pos0 hHb_pos0
  have hHη_ge0 : ∀ p ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, c_H0 ≤ Hfac 0 (ρf p) (t * ηsf p) := fun p hp t ht =>
    le_trans (min_le_left _ _) (isMinOn_iff.mp hmin_Hη (p, t) ⟨hp, ht⟩)
  have hHb_ge0 : ∀ p ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, c_H0 ≤ Hfac 0 (ρf p) (t * bf p) := fun p hp t ht =>
    le_trans (min_le_right _ _) (isMinOn_iff.mp hmin_Hb (p, t) ⟨hp, ht⟩)
  let δ_η : ℝ := c_H0 / (8 * (M_ρ + 1))
  have hδη_pos : 0 < δ_η := by positivity
  have hH0_band : ∀ p ∈ P, ∀ y ∈ Icc (ηsf p - δ_η) (ηsf p + δ_η), ∀ t ∈ Icc (0 : ℝ) 1,
      c_H0 / 2 ≤ Hfac 0 (ρf p) (t * y) := by
    intro p hp y hy t ht
    have hdiff : Hfac 0 (ρf p) (t * y) - Hfac 0 (ρf p) (t * ηsf p) = -4 * ρf p * t * (y - ηsf p) := by
      unfold Hfac; ring
    have h1 : |y - ηsf p| ≤ δ_η := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h2 : |4 * ρf p * t * (y - ηsf p)| ≤ c_H0 / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg ht.1]
      have hρ1 : |ρf p| ≤ M_ρ + 1 := by linarith [hρ_le p hp]
      have h4 : 4 * |ρf p| * t * |y - ηsf p| ≤ 4 * (M_ρ + 1) * 1 * δ_η := by
        have ha2 : 0 ≤ 4 * (M_ρ + 1) := by positivity
        have hstep1 : 4 * |ρf p| * t ≤ 4 * (M_ρ + 1) * 1 :=
          mul_le_mul (by linarith) ht.2 ht.1 ha2
        exact mul_le_mul hstep1 h1 (abs_nonneg _) (by positivity)
      have h5 : 4 * (M_ρ + 1) * 1 * δ_η = c_H0 / 2 := by
        simp only [δ_η]
        have hne : M_ρ + 1 ≠ 0 := by linarith
        field_simp
        ring
      linarith only [h4, h5]
    linarith only [hdiff, hHη_ge0 p hp t ht, (abs_le.mp h2).2]
  let M_y : ℝ := M_η0 + δ_η
  have hMy_nn : 0 ≤ M_y := by positivity
  let x_alg : ℝ := min (r0 / 2) (c_H0 / (4 * (M_y ^ 2 + 1)))
  have hxalg_pos : 0 < x_alg := lt_min (half_pos hr0_pos) (by positivity)
  have hxalg_lt : x_alg < r0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0_pos)
  have hH_y_ge : ∀ p ∈ P, ∀ x ∈ Icc (-x_alg) x_alg, ∀ y ∈ Icc (ηsf p - δ_η) (ηsf p + δ_η),
      ∀ t ∈ Icc (0 : ℝ) 1, c_H0 / 4 ≤ Hfac x (ρf p) (t * y) := by
    intro p hp x hx y hy t ht
    have h0 := hH0_band p hp y hy t ht
    have hdiff : Hfac x (ρf p) (t * y) - Hfac 0 (ρf p) (t * y) = -x * (t * y) ^ 2 := by
      unfold Hfac; ring
    have hy_le : |y| ≤ M_y := by
      have h1 : |y - ηsf p| ≤ δ_η := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h2 := abs_add_le (y - ηsf p) (ηsf p)
      rw [sub_add_cancel] at h2; linarith [h1, h2, hηs_le p hp]
    have hty_sq : (t * y) ^ 2 ≤ M_y ^ 2 := by
      have hty : |t * y| ≤ M_y := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg y)).trans (by simpa using hy_le)
      nlinarith only [hty, abs_nonneg (t * y), sq_abs (t * y), hMy_nn]
    have hx_le : |x| ≤ c_H0 / (4 * (M_y ^ 2 + 1)) := (abs_le.mpr hx).trans (min_le_right _ _)
    have hprod : |x * (t * y) ^ 2| ≤ c_H0 / 4 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (t * y))]
      have h1 : |x| * (t * y) ^ 2 ≤ (c_H0 / (4 * (M_y ^ 2 + 1))) * (M_y ^ 2 + 1) :=
        mul_le_mul hx_le (by linarith) (sq_nonneg _) (by positivity)
      have h2 : (c_H0 / (4 * (M_y ^ 2 + 1))) * (M_y ^ 2 + 1) = c_H0 / 4 := by
        have hne : M_y ^ 2 + 1 ≠ 0 := by positivity
        field_simp
      linarith only [h1, h2]
    linarith only [h0, hdiff, (abs_le.mp hprod).2]
  have hx_q_ex : ∃ x_q : ℝ, 0 < x_q ∧ x_q ≤ x_alg ∧
      ∀ p ∈ P, ∀ x ∈ Icc (-x_q) x_q, ∀ t ∈ Icc (0 : ℝ) 1, c_H0 / 4 ≤ Hfac x (ρf p) (t * q1f (p, x)) := by
    have hcont : ContinuousOn (fun w : ((Par × ℝ) × ℝ) × ℝ => Hfac w.1.2 (ρf w.1.1) (w.2 * q1f w.1))
        ((P ×ˢ Icc (-x_alg) x_alg) ×ˢ Icc 0 1) := by
      unfold Hfac
      have hρ1 : ContinuousOn (fun w : ((Par × ℝ) × ℝ) × ℝ => ρf w.1.1) ((P ×ˢ Icc (-x_alg) x_alg) ×ˢ Icc 0 1) :=
        hrho_c.comp (continuousOn_fst.comp continuousOn_fst (mapsTo_univ _ _)) (fun w hw => hw.1.1)
      have hq1 : ContinuousOn (fun w : ((Par × ℝ) × ℝ) × ℝ => q1f w.1) ((P ×ˢ Icc (-x_alg) x_alg) ×ˢ Icc 0 1) :=
        (hq1f_c.mono (Set.prod_mono_right (Icc_subset_Icc (by linarith) hxalg_lt.le))).comp
          continuousOn_fst (fun w hw => hw.1)
      have hx1 : ContinuousOn (fun w : ((Par × ℝ) × ℝ) × ℝ => w.1.2) ((P ×ˢ Icc (-x_alg) x_alg) ×ˢ Icc 0 1) :=
        continuousOn_snd.comp continuousOn_fst (mapsTo_univ _ _)
      exact (continuousOn_const.sub ((continuousOn_const.mul hρ1).mul (continuousOn_snd.mul hq1))).sub
        (hx1.mul ((continuousOn_snd.mul hq1).pow 2))
    have hA_closed : IsClosed (Subtype.val ⁻¹' {w : ((Par × ℝ) × ℝ) × ℝ | Hfac w.1.2 (ρf w.1.1) (w.2 * q1f w.1) ≤ c_H0 / 4} :
        Set ↑((P ×ˢ Icc (-x_alg) x_alg) ×ˢ Icc (0 : ℝ) 1)) :=
      isClosed_le hcont.domRestrict continuous_const
    have hDom_comp : IsCompact ((P ×ˢ Icc (-x_alg) x_alg) ×ˢ Icc (0 : ℝ) 1) :=
      (hP_comp.prod isCompact_Icc).prod isCompact_Icc
    have : CompactSpace ↑((P ×ˢ Icc (-x_alg) x_alg) ×ˢ Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp hDom_comp
    let B : Set ℝ := (fun w : ((Par × ℝ) × ℝ) × ℝ => w.1.2) '' (Subtype.val '' (Subtype.val ⁻¹'
        {w : ((Par × ℝ) × ℝ) × ℝ | Hfac w.1.2 (ρf w.1.1) (w.2 * q1f w.1) ≤ c_H0 / 4} :
        Set ↑((P ×ˢ Icc (-x_alg) x_alg) ×ˢ Icc (0 : ℝ) 1)))
    have hB_closed : IsClosed B := ((hA_closed.isCompact.image continuous_subtype_val).image (by fun_prop)).isClosed
    have h0_not_B : (0 : ℝ) ∉ B := by
      rintro ⟨w, ⟨⟨w', hw'mem⟩, hw'le, rfl⟩, hx0⟩
      change w'.1.2 = 0 at hx0
      change Hfac w'.1.2 (ρf w'.1.1) (w'.2 * q1f w'.1) ≤ c_H0 / 4 at hw'le
      have hq0 : q1f w'.1 = bf w'.1.1 := by simp only [q1f, hx0, qHadamard, bf]; simp
      have hge := hHb_ge0 w'.1.1 hw'mem.1.1 w'.2 hw'mem.2
      rw [hx0, hq0] at hw'le
      linarith only [hge, hw'le, hcH0_pos]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hB_closed.isOpen_compl 0 h0_not_B
    refine ⟨min x_alg (δ / 2), lt_min hxalg_pos (half_pos hδ_pos), min_le_left _ _, fun p hp x hx t ht => ?_⟩
    by_contra hlt; push Not at hlt
    have hx_alg' : x ∈ Icc (-x_alg) x_alg := Icc_subset_Icc (by linarith [min_le_left x_alg (δ / 2)]) (min_le_left _ _) hx
    have hx_B : x ∈ B := ⟨((p, x), t), ⟨⟨((p, x), t), ⟨⟨hp, hx_alg'⟩, ht⟩⟩, hlt.le, rfl⟩, rfl⟩
    have hx_ball : x ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_le.mpr hx).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
    exact hball hx_ball hx_B
  obtain ⟨x_q, hxq_pos, hxq_le, hH_q_ge⟩ := hx_q_ex
  let Rf : (Par × ℝ) × ℝ → ℝ := fun q => Rfun (bulkQExt F q.1.1 q.1.2) (umf q.1) (ρf q.1) q.2
  have hRf_c : ContinuousOn Rf (P ×ˢ Icc (-x_q) x_q) := by
    have hDf_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => Dfun (bulkQExt F q.1.1 q.1.2) (umf q.1) (ρf q.1) q.2)
        (P ×ˢ Icc (-x_q) x_q) := by
      have hrew : (fun q : (Par × ℝ) × ℝ => Dfun (bulkQExt F q.1.1 q.1.2) (umf q.1) (ρf q.1) q.2) =
          fun q => PhiH q.2 (ρf q.1) (q1f q) := rfl
      rw [hrew]
      have hρ_c1 : ContinuousOn (fun q : (Par × ℝ) × ℝ => ρf q.1) (P ×ˢ Icc (-x_q) x_q) :=
        hrho_c.comp continuousOn_fst (fun q hq => hq.1)
      have hq1_c1 : ContinuousOn q1f (P ×ˢ Icc (-x_q) x_q) :=
        hq1f_c.mono (Set.prod_mono_right (Icc_subset_Icc (by linarith) (hxq_le.trans hxalg_lt.le)))
      refine PhiH3_continuousOn.comp (continuousOn_snd.prodMk (hρ_c1.prodMk hq1_c1)) ?_
      rintro ⟨p, x⟩ ⟨hp, hx⟩ t ht
      exact lt_of_lt_of_le (by positivity) (hH_q_ge p hp x hx t ht)
    unfold Rf Rfun
    refine continuousOn_const.mul (continuousOn_integral_Icc_of_continuousOn zero_le_one ?_)
    have hmaps : MapsTo (fun w : ((Par × ℝ) × ℝ) × ℝ => (w.1.1, w.2 ^ 2 * w.1.2))
        ((P ×ˢ Icc (-x_q) x_q) ×ˢ Icc (0 : ℝ) 1) (P ×ˢ Icc (-x_q) x_q) := by
      rintro ⟨⟨p, x⟩, t⟩ ⟨⟨hp, hx⟩, ht⟩
      have ht2 : t ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg t, by nlinarith only [ht.1, ht.2]⟩
      exact ⟨hp, by nlinarith only [hx.1, hx.2, ht2.1, ht2.2], by nlinarith only [hx.1, hx.2, ht2.1, ht2.2]⟩
    exact (continuousOn_snd.pow 2).mul
      (hDf_c.comp ((continuousOn_fst.comp continuousOn_fst (mapsTo_univ _ _)).prodMk
        ((continuousOn_snd.pow 2).mul (continuousOn_snd.comp continuousOn_fst (mapsTo_univ _ _)))) hmaps)
  have hρ_c_q : ContinuousOn (fun q : (Par × ℝ) × ℝ => ρf q.1) (P ×ˢ Icc (-x_q) x_q) :=
    hrho_c.comp continuousOn_fst (fun q hq => hq.1)
  have hηs_c_q : ContinuousOn (fun q : (Par × ℝ) × ℝ => ηsf q.1) (P ×ˢ Icc (-x_q) x_q) :=
    hηsf_c.comp continuousOn_fst (fun q hq => hq.1)
  have hL_lo_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => Lfun q.2 (ρf q.1) (ηsf q.1 - δ_η)) (P ×ˢ Icc (-x_q) x_q) := by
    refine Lfun3_continuousOn.comp (continuousOn_snd.prodMk (hρ_c_q.prodMk (hηs_c_q.sub continuousOn_const))) ?_
    rintro ⟨p, x⟩ ⟨hp, hx⟩ t ht
    exact lt_of_lt_of_le (by positivity)
      (hH_y_ge p hp x (Icc_subset_Icc (by linarith) hxq_le hx) (ηsf p - δ_η) (left_mem_Icc.mpr (by linarith)) t ht)
  have hL_hi_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => Lfun q.2 (ρf q.1) (ηsf q.1 + δ_η)) (P ×ˢ Icc (-x_q) x_q) := by
    refine Lfun3_continuousOn.comp (continuousOn_snd.prodMk (hρ_c_q.prodMk (hηs_c_q.add continuousOn_const))) ?_
    rintro ⟨p, x⟩ ⟨hp, hx⟩ t ht
    exact lt_of_lt_of_le (by positivity)
      (hH_y_ge p hp x (Icc_subset_Icc (by linarith) hxq_le hx) (ηsf p + δ_η) (right_mem_Icc.mpr (by linarith)) t ht)
  have hL_mono : ∀ p ∈ P, ∀ x ∈ Icc (-x_q) x_q,
      StrictMonoOn (fun y => Lfun x (ρf p) y) (Icc (ηsf p - δ_η) (ηsf p + δ_η)) := by
    intro p hp x hx
    have hHpos : ∀ y ∈ Icc (ηsf p - δ_η) (ηsf p + δ_η), ∀ w ∈ uIcc 0 y, 0 < Hfac x (ρf p) w := by
      intro y hy w hw
      rcases eq_or_ne y 0 with rfl | hy0
      · rw [uIcc_self] at hw; rw [hw]
        have h1 := hH_y_ge p hp x (Icc_subset_Icc (by linarith) hxq_le hx) 0 hy 0 (left_mem_Icc.mpr zero_le_one)
        rw [zero_mul] at h1; exact lt_of_lt_of_le (by positivity) h1
      · have hw_t : w / y ∈ Icc (0 : ℝ) 1 := by
          rcases lt_or_gt_of_ne hy0 with hneg | hpos
          · rw [uIcc_of_ge hneg.le] at hw
            exact ⟨div_nonneg_of_nonpos hw.2 hneg.le, (div_le_iff_of_neg hneg).mpr (by linarith [hw.1])⟩
          · rw [uIcc_of_le hpos.le] at hw
            exact ⟨div_nonneg hw.1 hpos.le, (div_le_one hpos).mpr hw.2⟩
        have hrew : (w / y) * y = w := div_mul_cancel₀ w hy0
        rw [← hrew]
        exact lt_of_lt_of_le (by positivity) (hH_y_ge p hp x (Icc_subset_Icc (by linarith) hxq_le hx) y hy (w / y) hw_t)
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · refine Lfun3_continuousOn.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id)) ?_
      intro y hy t ht
      exact lt_of_lt_of_le (by positivity) (hH_y_ge p hp x (Icc_subset_Icc (by linarith) hxq_le hx) y hy t ht)
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hasDerivAt_Lfun_eta x (ρf p) y).deriv]
      have := hHpos y (Ioo_subset_Icc_self hy) y right_mem_uIcc
      positivity
  have hx0_ex : ∃ x0 : ℝ, 0 < x0 ∧ x0 ≤ x_q ∧
      ∀ p ∈ P, ∀ x ∈ Icc (-x0) x0,
        Lfun x (ρf p) (ηsf p - δ_η) < Rf (p, x) ∧ Rf (p, x) < Lfun x (ρf p) (ηsf p + δ_η) := by
    have hDom_comp : IsCompact (P ×ˢ Icc (-x_q) x_q) := hP_comp.prod isCompact_Icc
    have : CompactSpace ↑(P ×ˢ Icc (-x_q) x_q) := isCompact_iff_compactSpace.mp hDom_comp
    let Sbad : Set ↑(P ×ˢ Icc (-x_q) x_q) :=
      {q | Rf q.1 ≤ Lfun q.1.2 (ρf q.1.1) (ηsf q.1.1 - δ_η)} ∪
      {q | Lfun q.1.2 (ρf q.1.1) (ηsf q.1.1 + δ_η) ≤ Rf q.1}
    have hSbad_closed : IsClosed Sbad :=
      (isClosed_le hRf_c.domRestrict hL_lo_c.domRestrict).union (isClosed_le hL_hi_c.domRestrict hRf_c.domRestrict)
    let B : Set ℝ := (fun q : (Par × ℝ) × ℝ => q.2) '' (Subtype.val '' Sbad)
    have hB_closed : IsClosed B := ((hSbad_closed.isCompact.image continuous_subtype_val).image (by fun_prop)).isClosed
    have h0_not_B : (0 : ℝ) ∉ B := by
      rintro ⟨q, ⟨⟨q', hq'mem⟩, hbad, rfl⟩, hx0⟩
      change q'.2 = 0 at hx0
      have h0eq : Lfun 0 (ρf q'.1) (ηsf q'.1) = Rf (q'.1, 0) :=
        Lfun_zero_etaStar_eq_Rfun_zero (hpt q'.1.1 hq'mem.1.1 q'.1.2 hq'mem.1.2).2.2
      have hmono := hL_mono q'.1 hq'mem.1 0 ⟨by linarith, by linarith⟩
      have hlt1 : Lfun 0 (ρf q'.1) (ηsf q'.1 - δ_η) < Lfun 0 (ρf q'.1) (ηsf q'.1) :=
        hmono (left_mem_Icc.mpr (by linarith)) ⟨by linarith, by linarith⟩ (by linarith)
      have hlt2 : Lfun 0 (ρf q'.1) (ηsf q'.1) < Lfun 0 (ρf q'.1) (ηsf q'.1 + δ_η) :=
        hmono ⟨by linarith, by linarith⟩ (right_mem_Icc.mpr (by linarith)) (by linarith)
      rcases hbad with h1 | h2
      · change Rf q' ≤ Lfun q'.2 (ρf q'.1) (ηsf q'.1 - δ_η) at h1
        have hq'eq : q' = (q'.1, 0) := Prod.ext rfl hx0
        rw [hq'eq] at h1; linarith only [h1, h0eq, hlt1]
      · change Lfun q'.2 (ρf q'.1) (ηsf q'.1 + δ_η) ≤ Rf q' at h2
        have hq'eq : q' = (q'.1, 0) := Prod.ext rfl hx0
        rw [hq'eq] at h2; linarith only [h2, h0eq, hlt2]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hB_closed.isOpen_compl 0 h0_not_B
    refine ⟨min x_q (δ / 2), lt_min hxq_pos (half_pos hδ_pos), min_le_left _ _, fun p hp x hx => ?_⟩
    have hx_q' : x ∈ Icc (-x_q) x_q := Icc_subset_Icc (by linarith [min_le_left x_q (δ / 2)]) (min_le_left _ _) hx
    have hx_ball : x ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_le.mpr hx).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
    have hnot : x ∉ B := fun hB => hball hx_ball hB
    constructor <;> by_contra hle <;> push Not at hle
    · exact hnot ⟨(p, x), ⟨⟨(p, x), ⟨hp, hx_q'⟩⟩, Or.inl hle, rfl⟩, rfl⟩
    · exact hnot ⟨(p, x), ⟨⟨(p, x), ⟨hp, hx_q'⟩⟩, Or.inr hle, rfl⟩, rfl⟩
  obtain ⟨x0, hx0_pos, hx0_le, hL_bracket⟩ := hx0_ex
  have hx0_lt_r0 : x0 < r0 := lt_of_le_of_lt (hx0_le.trans hxq_le) hxalg_lt
  have hη_ex : ∀ p ∈ P, ∀ x ∈ Icc (-x0) x0,
      ∃! y, y ∈ Ioo (ηsf p - δ_η) (ηsf p + δ_η) ∧ Lfun x (ρf p) y = Rf (p, x) := by
    intro p hp x hx
    have hcont : ContinuousOn (fun y => Lfun x (ρf p) y) (Icc (ηsf p - δ_η) (ηsf p + δ_η)) := by
      refine Lfun3_continuousOn.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id)) ?_
      intro y hy t ht
      exact lt_of_lt_of_le (by positivity)
        (hH_y_ge p hp x (Icc_subset_Icc (by linarith) (hx0_le.trans hxq_le) hx) y hy t ht)
    have ⟨hlo, hhi⟩ := hL_bracket p hp x hx
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc (by linarith : ηsf p - δ_η ≤ ηsf p + δ_η) hcont ⟨hlo.le, hhi.le⟩
    have hy_ioo : y ∈ Ioo (ηsf p - δ_η) (ηsf p + δ_η) := by
      refine ⟨lt_of_le_of_ne hy_mem.1 ?_, lt_of_le_of_ne hy_mem.2 ?_⟩
      · intro heq; rw [← heq] at hy_eq; linarith only [hlo, hy_eq]
      · intro heq; rw [heq] at hy_eq; linarith only [hhi, hy_eq]
    refine ⟨y, ⟨hy_ioo, hy_eq⟩, fun y' ⟨hy'ioo, hy'eq⟩ => ?_⟩
    exact (hL_mono p hp x (Icc_subset_Icc (by linarith) hx0_le hx)).injOn
      (Ioo_subset_Icc_self hy'ioo) (Ioo_subset_Icc_self hy_ioo) (hy'eq.trans hy_eq.symm)
  classical
  let η : Par × ℝ → ℝ → ℝ := fun p x =>
    if h : p ∈ P ∧ x ∈ Icc (-x0) x0 then (hη_ex p h.1 x h.2).choose else 0
  have hη_spec : ∀ p ∈ P, ∀ x ∈ Icc (-x0) x0,
      η p x ∈ Ioo (ηsf p - δ_η) (ηsf p + δ_η) ∧ Lfun x (ρf p) (η p x) = Rf (p, x) := by
    intro p hp x hx
    have hη_eq : η p x = (hη_ex p hp x hx).choose := by
      simp only [η, hp, hx, and_self, ↓reduceDIte]
    rw [hη_eq]
    exact (hη_ex p hp x hx).choose_spec.1
  have hη_le_My : ∀ p ∈ P, ∀ x ∈ Icc (-x0) x0, |η p x| ≤ M_y := by
    intro p hp x hx
    have hmem := (hη_spec p hp x hx).1
    have h1 : |η p x - ηsf p| ≤ δ_η := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have h2 := abs_add_le (η p x - ηsf p) (ηsf p)
    rw [sub_add_cancel] at h2; linarith [h1, h2, hηs_le p hp]
  have hη_at_zero : ∀ p ∈ P, η p 0 = ηsf p := by
    intro p hp
    have h0mem : (0 : ℝ) ∈ Icc (-x0) x0 := ⟨by linarith, by linarith⟩
    have h0eq : Lfun 0 (ρf p) (ηsf p) = Rf (p, 0) :=
      Lfun_zero_etaStar_eq_Rfun_zero (hpt p.1 hp.1 p.2 hp.2).2.2
    have huniq := (hη_ex p hp 0 h0mem).choose_spec.2
    have h1 := huniq (ηsf p) ⟨⟨by linarith, by linarith⟩, h0eq⟩
    have hη_eq : η p 0 = (hη_ex p hp 0 h0mem).choose := by
      simp only [η, hp, h0mem, and_self, ↓reduceDIte]
    rw [hη_eq]; exact h1.symm
  have hη_joint_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => η q.1 q.2) (P ×ˢ Icc (-x0) x0) := by
    intro q0 hq0
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
      (eventually_nhdsWithin_of_forall fun q hq => abs_le.mp (hη_le_My q.1 hq.1 q.2 hq.2)) fun y _ hy => ?_
    let S := P ×ˢ Icc (-x0) x0
    let l : Filter ((Par × ℝ) × ℝ) := 𝓝[S] q0 ⊓ Filter.comap (fun q => η q.1 q.2) (𝓝 y)
    have hl_ne : l.NeBot := by
      have hmap : (Filter.map (fun q : (Par × ℝ) × ℝ => η q.1 q.2) l).NeBot := by
        dsimp only [l]
        rw [inf_comm, Filter.push_pull']
        exact hy
      exact hmap.of_map
    have hl_q : Tendsto id l (𝓝[S] q0) := tendsto_id.mono_left inf_le_left
    have hl_y : Tendsto (fun q => η q.1 q.2) l (𝓝 y) := tendsto_comap.mono_left inf_le_right
    have hl_S : ∀ᶠ q in l, q ∈ S := Filter.mem_inf_of_left self_mem_nhdsWithin
    have hηs_lim : Tendsto (fun q : (Par × ℝ) × ℝ => ηsf q.1) l (𝓝 (ηsf q0.1)) :=
      ((hηsf_c.comp continuousOn_fst (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ S) => hq.1)) q0 hq0).tendsto.comp hl_q
    have hL_y_mem : y ∈ Icc (ηsf q0.1 - δ_η) (ηsf q0.1 + δ_η) := by
      refine ⟨le_of_tendsto_of_tendsto (hηs_lim.sub tendsto_const_nhds) hl_y ?_,
        le_of_tendsto_of_tendsto hl_y (hηs_lim.add tendsto_const_nhds) ?_⟩
      · filter_upwards [hl_S] with q hq; exact (hη_spec q.1 hq.1 q.2 hq.2).1.1.le
      · filter_upwards [hl_S] with q hq; exact (hη_spec q.1 hq.1 q.2 hq.2).1.2.le
    have hρ_lim : Tendsto (fun q : (Par × ℝ) × ℝ => ρf q.1) l (𝓝 (ρf q0.1)) :=
      ((hrho_c.comp continuousOn_fst (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ S) => hq.1)) q0 hq0).tendsto.comp hl_q
    have hx_lim : Tendsto (fun q : (Par × ℝ) × ℝ => q.2) l (𝓝 q0.2) :=
      continuous_snd.continuousAt.tendsto.comp (hl_q.mono_right nhdsWithin_le_nhds)
    have hRf_lim : Tendsto Rf l (𝓝 (Rf q0)) :=
      ((hRf_c.mono (Set.prod_mono_right (Icc_subset_Icc (by linarith) hx0_le))) q0 hq0).tendsto.comp hl_q
    have hω_mem : (q0.2, ρf q0.1, y) ∈ omegaH := fun t ht =>
      lt_of_lt_of_le (by positivity)
        (hH_y_ge q0.1 hq0.1 q0.2 (Icc_subset_Icc (by linarith) (hx0_le.trans hxq_le) hq0.2) y hL_y_mem t ht)
    have hL_lim : Tendsto (fun q : (Par × ℝ) × ℝ => Lfun q.2 (ρf q.1) (η q.1 q.2)) l
        (𝓝 (Lfun q0.2 (ρf q0.1) y)) := by
      have h1 : Tendsto ((fun q : ℝ × ℝ × ℝ => Lfun q.1 q.2.1 q.2.2) ∘ fun q : (Par × ℝ) × ℝ => (q.2, ρf q.1, η q.1 q.2))
          l (𝓝 (Lfun q0.2 (ρf q0.1) y)) :=
        (Lfun3_continuousOn.continuousAt (isOpen_omegaH.mem_nhds hω_mem)).tendsto.comp
          (hx_lim.prodMk_nhds (hρ_lim.prodMk_nhds hl_y))
      exact h1
    have hL_eq_R : Lfun q0.2 (ρf q0.1) y = Rf q0 := by
      refine tendsto_nhds_unique hL_lim (hRf_lim.congr' ?_)
      filter_upwards [hl_S] with q hq
      exact (hη_spec q.1 hq.1 q.2 hq.2).2.symm
    have hmono := hL_mono q0.1 hq0.1 q0.2 (Icc_subset_Icc (by linarith) hx0_le hq0.2)
    have h0spec := hη_spec q0.1 hq0.1 q0.2 hq0.2
    exact hmono.injOn hL_y_mem (Ioo_subset_Icc_self h0spec.1) (hL_eq_R.trans h0spec.2.symm)
  exact ⟨x0, c_H0 / 4, M_ρ, M_y, M_q1, M_q, η,
    hx0_pos, hx0_lt_r0, by positivity, hMρ_nn, hMy_nn, hMq1_nn, hMq_nn,
    fun p hp x hx => hdom_in p hp x (Icc_subset_Icc (by linarith) hx0_lt_r0.le hx),
    hρ_le, hη_le_My,
    fun p hp x hx => hq1_le p hp x (Icc_subset_Icc (by linarith) hx0_lt_r0.le hx),
    hMq_bd,
    fun p hp x hx t ht => hH_y_ge p hp x (Icc_subset_Icc (by linarith) (hx0_le.trans hxq_le) hx)
      (η p x) (Ioo_subset_Icc_self (hη_spec p hp x hx).1) t ht,
    fun p hp x hx t ht => hH_q_ge p hp x (Icc_subset_Icc (by linarith) hx0_le hx) t ht,
    fun p hp x hx => (hη_spec p hp x hx).2,
    hη_at_zero, hη_joint_c⟩

/-- Step B (uniform `C^3` bounds): from the local root `η` of `Lfun = Rfun` and uniform bounds,
derive `ContDiffOn ℝ 3 (η p) (Ioo (-x0) x0)` with a uniform bound `M_turn` on all derivatives `k ≤ 3`. -/
private lemma bulk_turn_local_eta_c3 {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    {x0 cH1 M_ρ M_y M_q1 M_q : ℝ} {η : Par × ℝ → ℝ → ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hx0_pos : 0 < x0) (hcH1 : 0 < cH1) (hMy_nn : 0 ≤ M_y) (hMq_nn : 0 ≤ M_q)
    (hdom_in : ∀ p ∈ K ×ˢ Icc Jlo Jhi, ∀ x ∈ Icc (-x0) x0, F.uMinus p.1 p.2 + x ∈ Ioo (-((c + σ) / 16)) (c + σ))
    (hρ_le : ∀ p ∈ K ×ˢ Icc Jlo Jhi, |bulkRho F p.1 p.2| ≤ M_ρ)
    (hη_le : ∀ p ∈ K ×ˢ Icc Jlo Jhi, ∀ x ∈ Icc (-x0) x0, |η p x| ≤ M_y)
    (hq1_le : ∀ p ∈ K ×ˢ Icc Jlo Jhi, ∀ x ∈ Icc (-x0) x0,
      |qHadamard (bulkQExt F p.1 p.2) (F.uMinus p.1 p.2) x| ≤ M_q1)
    (hMq_bd : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ p ∈ K ×ˢ Icc Jlo Jhi,
      ∀ u ∈ Icc (-((c + σ) / 16)) (c + σ),
        |iteratedDerivWithin k (bulkQExt F p.1 p.2) (Icc (-((c + σ) / 16)) (c + σ)) u| ≤ M_q)
    (hH_η : ∀ p ∈ K ×ˢ Icc Jlo Jhi, ∀ x ∈ Icc (-x0) x0, ∀ t ∈ Icc (0 : ℝ) 1,
      cH1 ≤ Hfac x (bulkRho F p.1 p.2) (t * η p x))
    (hH_q : ∀ p ∈ K ×ˢ Icc Jlo Jhi, ∀ x ∈ Icc (-x0) x0, ∀ t ∈ Icc (0 : ℝ) 1,
      cH1 ≤ Hfac x (bulkRho F p.1 p.2) (t * qHadamard (bulkQExt F p.1 p.2) (F.uMinus p.1 p.2) x))
    (hsol : ∀ p ∈ K ×ˢ Icc Jlo Jhi, ∀ x ∈ Icc (-x0) x0,
      Lfun x (bulkRho F p.1 p.2) (η p x) = Rfun (bulkQExt F p.1 p.2) (F.uMinus p.1 p.2) (bulkRho F p.1 p.2) x)
    (hη_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => η q.1 q.2) ((K ×ˢ Icc Jlo Jhi) ×ˢ Icc (-x0) x0)) :
    ∃ M_turn : ℝ, 0 ≤ M_turn ∧
      (∀ p ∈ K ×ˢ Icc Jlo Jhi, ContDiffOn ℝ 3 (η p) (Ioo (-x0) x0)) ∧
      (∀ p ∈ K ×ˢ Icc Jlo Jhi, ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ x ∈ Ioo (-x0) x0,
        |iteratedDeriv k (η p) x| ≤ M_turn) := by
  let P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi
  let a : ℝ := -((c + σ) / 16)
  have ⟨_, hExt_cd, _⟩ := bulkQExt_reg (Jlo := Jlo) (Jhi := Jhi) hhyp hreg hgeom
  have ⟨hSL_comp, hSL_sub⟩ := isCompact_omegaH_sub (M_x := x0) (M_ρ := M_ρ) (M_y := M_y) (c_H := cH1) hcH1
  have ⟨hSD_comp, hSD_sub⟩ := isCompact_omegaH_sub (M_x := x0) (M_ρ := M_ρ) (M_y := M_q1) (c_H := cH1) hcH1
  obtain ⟨C_L, hCL_nn, hCL_bd⟩ := exists_uniform_iteratedFDeriv_bound isOpen_omegaH hSL_comp hSL_sub Lfun3_contDiffOn
  obtain ⟨C_Phi, hCPhi_nn, hCPhi_bd⟩ := exists_uniform_iteratedFDeriv_bound isOpen_omegaH hSD_comp hSD_sub PhiH3_contDiffOn
  let M_L : ℝ := 6 * C_L
  have hML_nn : 0 ≤ M_L := by positivity
  let M_Phi : ℝ := 6 * C_Phi
  have hMPhi_nn : 0 ≤ M_Phi := by positivity
  let M_D : ℝ := max (M_Phi * (1 + M_q))
    (max (M_Phi * (1 + M_q) ^ 2 + M_Phi * M_q)
      (M_Phi * (1 + M_q) ^ 3 + 3 * M_Phi * (1 + M_q) * M_q + M_Phi * M_q))
  have hMD_nn : 0 ≤ M_D := le_trans (by positivity) (le_max_left _ _)
  let c_L : ℝ := (1 / 2) * Real.sqrt cH1
  have hcL_pos : 0 < c_L := by positivity
  let M_R : ℝ := 2 * M_D
  let B1 : ℝ := (M_R + M_L) / c_L
  have hB1_nn : 0 ≤ B1 := by positivity
  let B2 : ℝ := (M_R + M_L * (1 + B1) ^ 2) / c_L
  let B3 : ℝ := (M_R + M_L * (1 + B1) ^ 3 + 3 * M_L * (1 + B1) * B2) / c_L
  let M_turn : ℝ := max (max M_y B1) (max B2 B3)
  have hMturn_nn : 0 ≤ M_turn := le_trans hMy_nn (le_trans (le_max_left _ _) (le_max_left _ _))
  have hmain : ∀ p ∈ P, ContDiffOn ℝ 3 (η p) (Ioo (-x0) x0) ∧
      ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ x ∈ Ioo (-x0) x0, |iteratedDeriv k (η p) x| ≤ M_turn := by
    intro p hp
    let ρ := bulkRho F p.1 p.2
    let ustar := F.uMinus p.1 p.2
    let q := bulkQExt F p.1 p.2
    have hq_sub : Ioo (ustar - x0) (ustar + x0) ⊆ Ioo a (c + σ) := by
      intro u hu
      have hlo := hdom_in p hp (-x0) ⟨by linarith, by linarith⟩
      have hhi := hdom_in p hp x0 ⟨by linarith, by linarith⟩
      exact ⟨by simp only [a, ustar] at hlo hu ⊢; linarith [hlo.1, hu.1],
        by simp only [ustar] at hhi hu ⊢; linarith [hhi.2, hu.2]⟩
    have hq_cd : ContDiffOn ℝ 4 q (Ioo (ustar - x0) (ustar + x0)) :=
      (hExt_cd p.1 hp.1 p.2 hp.2).mono (hq_sub.trans Ioo_subset_Icc_self)
    have hq_bd : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ u ∈ Ioo (ustar - x0) (ustar + x0),
        |iteratedDeriv k q u| ≤ M_q := by
      intro k hk u hu
      have hu_Ioo := hq_sub hu
      have heq_iter : ∀ n : ℕ, ∀ v ∈ Ioo a (c + σ),
          iteratedDeriv n q v = iteratedDerivWithin n q (Icc a (c + σ)) v := by
        intro n
        induction n with
        | zero => intro v _; simp [iteratedDeriv_zero, iteratedDerivWithin_zero]
        | succ m ih =>
          intro v hv
          rw [iteratedDeriv_succ, iteratedDerivWithin_succ]
          have h1 : derivWithin (iteratedDerivWithin m q (Icc a (c + σ))) (Icc a (c + σ)) v =
              deriv (iteratedDerivWithin m q (Icc a (c + σ))) v :=
            derivWithin_of_mem_nhds (Icc_mem_nhds hv.1 hv.2)
          rw [h1]
          exact Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hv) ih)
      rw [heq_iter k u hu_Ioo]
      exact hMq_bd k hk p hp u (Ioo_subset_Icc_self hu_Ioo)
    have ⟨hq1_cd, hq1_bd⟩ := qHadamard_contDiffOn_and_bounds hx0_pos hMq_nn hq_cd hq_bd
    have hD_cd : ContDiffOn ℝ 3 (Dfun q ustar ρ) (Ioo (-x0) x0) := by
      have hrew : Dfun q ustar ρ = fun s => PhiH s ρ (qHadamard q ustar s) := rfl
      rw [hrew]
      refine PhiH3_contDiffOn.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk hq1_cd)) ?_
      intro s hs t ht
      exact lt_of_lt_of_le hcH1 (hH_q p hp s (Ioo_subset_Icc_self hs) t ht)
    have hD_bd : ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ x ∈ Ioo (-x0) x0,
        |iteratedDeriv k (Dfun q ustar ρ) x| ≤ M_D := by
      intro k hk x hx
      have hx_icc := Ioo_subset_Icc_self hx
      have hSD_mem : (x, ρ, qHadamard q ustar x) ∈ {w : ℝ × ℝ × ℝ | |w.1| ≤ x0 ∧ |w.2.1| ≤ M_ρ ∧ |w.2.2| ≤ M_q1 ∧
          ∀ t ∈ Icc (0 : ℝ) 1, cH1 ≤ Hfac w.1 w.2.1 (t * w.2.2)} :=
        ⟨abs_le.mpr hx_icc, hρ_le p hp, hq1_le p hp x hx_icc, fun t ht => hH_q p hp x hx_icc t ht⟩
      have hPhi_slice_cd : ContDiffAt ℝ 3 (fun w : ℝ × ℝ => PhiH w.1 ρ w.2) (x, qHadamard q ustar x) := by
        have hopen : IsOpen ((fun w : ℝ × ℝ => (w.1, ρ, w.2)) ⁻¹' omegaH) :=
          isOpen_omegaH.preimage (by fun_prop)
        exact (PhiH3_contDiffOn.comp (by fun_prop : ContDiffOn ℝ 3 (fun w : ℝ × ℝ => (w.1, ρ, w.2)) _)
          (mapsTo_preimage _ _)).contDiffAt (hopen.mem_nhds (hSD_sub hSD_mem))
      have hPhi_bd : ∀ j ∈ ({1, 2, 3} : Finset ℕ),
          ‖iteratedFDeriv ℝ j (fun w : ℝ × ℝ => PhiH w.1 ρ w.2) (x, qHadamard q ustar x)‖ ≤ M_Phi := by
        intro j hj
        have hj3 : j ≤ 3 := by fin_cases hj <;> omega
        have h1 := norm_iteratedFDeriv_slice_le isOpen_omegaH (hSD_sub hSD_mem) hj3 PhiH3_contDiffOn
          (fun i hi => hCPhi_bd i (hi.trans hj3) _ hSD_mem)
        have hfac : (j.factorial : ℝ) ≤ 6 := by fin_cases hj <;> norm_num
        exact h1.trans (mul_le_mul_of_nonneg_right hfac hCPhi_nn)
      have ⟨hb1, hb2, hb3⟩ := comp3_deriv_bounds hPhi_slice_cd
        (hq1_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)) hPhi_bd
        (fun j hj => hq1_bd j (by fin_cases hj <;> decide) x hx)
      fin_cases hk
      · rw [iteratedDeriv_zero]
        have h0 : |PhiH x ρ (qHadamard q ustar x)| ≤ C_Phi := by
          have := hCPhi_bd 0 (by omega) _ hSD_mem
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this
        have hC_le : C_Phi ≤ M_Phi * (1 + M_q) := by nlinarith only [hCPhi_nn, hMq_nn]
        exact h0.trans (hC_le.trans (le_max_left _ _))
      · rw [iteratedDeriv_one]; exact hb1.trans (le_max_left _ _)
      · exact hb2.trans (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact hb3.trans (le_trans (le_max_right _ _) (le_max_right _ _))
    have ⟨hR_cd, hR_bd⟩ := Rfun_contDiffOn_and_bounds hx0_pos hMD_nn hD_cd hD_bd
    have hpt_c3 : ∀ x ∈ Ioo (-x0) x0, ContDiffAt ℝ 3 (η p) x ∧
        ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), |iteratedDeriv k (η p) x| ≤ M_turn := by
      intro x hx
      have hx_icc := Ioo_subset_Icc_self hx
      have hSL_mem : (x, ρ, η p x) ∈ {w : ℝ × ℝ × ℝ | |w.1| ≤ x0 ∧ |w.2.1| ≤ M_ρ ∧ |w.2.2| ≤ M_y ∧
          ∀ t ∈ Icc (0 : ℝ) 1, cH1 ≤ Hfac w.1 w.2.1 (t * w.2.2)} :=
        ⟨abs_le.mpr hx_icc, hρ_le p hp, hη_le p hp x hx_icc, fun t ht => hH_η p hp x hx_icc t ht⟩
      have hL_slice_cd : ContDiffAt ℝ 3 (fun w : ℝ × ℝ => Lfun w.1 ρ w.2) (x, η p x) := by
        have hopen : IsOpen ((fun w : ℝ × ℝ => (w.1, ρ, w.2)) ⁻¹' omegaH) :=
          isOpen_omegaH.preimage (by fun_prop)
        exact (Lfun3_contDiffOn.comp (by fun_prop : ContDiffOn ℝ 3 (fun w : ℝ × ℝ => (w.1, ρ, w.2)) _)
          (mapsTo_preimage _ _)).contDiffAt (hopen.mem_nhds (hSL_sub hSL_mem))
      have hL_bd : ∀ j ∈ ({1, 2, 3} : Finset ℕ),
          ‖iteratedFDeriv ℝ j (fun w : ℝ × ℝ => Lfun w.1 ρ w.2) (x, η p x)‖ ≤ M_L := by
        intro j hj
        have hj3 : j ≤ 3 := by fin_cases hj <;> omega
        have h1 := norm_iteratedFDeriv_slice_le isOpen_omegaH (hSL_sub hSL_mem) hj3 Lfun3_contDiffOn
          (fun i hi => hCL_bd i (hi.trans hj3) _ hSL_mem)
        have hfac : (j.factorial : ℝ) ≤ 6 := by fin_cases hj <;> norm_num
        exact h1.trans (mul_le_mul_of_nonneg_right hfac hCL_nn)
      have hη_contAt : ContinuousAt (η p) x :=
        (hη_c.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hp, hs⟩)).continuousAt
          (Icc_mem_nhds hx.1 hx.2)
      have hsol_ev : ∀ᶠ s in 𝓝 x, Lfun s ρ (η p s) = Rfun q ustar ρ s := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
        exact hsol p hp s (Ioo_subset_Icc_self hs)
      have hLy_lb : c_L ≤ |deriv (fun w => Lfun x ρ w) (η p x)| := by
        have hge : cH1 ≤ Hfac x ρ (η p x) := by
          simpa only [one_mul] using hH_η p hp x hx_icc 1 (right_mem_Icc.mpr zero_le_one)
        have hHpos : 0 < Hfac x ρ (η p x) := lt_of_lt_of_le hcH1 hge
        rw [(hasDerivAt_Lfun_eta x ρ (η p x)).deriv, abs_of_pos (by positivity)]
        simp only [c_L]; gcongr
      have ⟨hcd_at, hd1, hd2, hd3⟩ := implicit_deriv_bounds_three hcL_pos hL_slice_cd
        (hR_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)) rfl hη_contAt hsol_ev hLy_lb hL_bd
        (fun k hk => hR_bd k (by fin_cases hk <;> decide) x hx)
      have hd2' : |iteratedDeriv 2 (η p) x| ≤ B2 := by
        refine hd2.trans (div_le_div_of_nonneg_right ?_ hcL_pos.le)
        have hsq : (1 + |deriv (η p) x|) ^ 2 ≤ (1 + B1) ^ 2 := by
          nlinarith only [hd1, abs_nonneg (deriv (η p) x), hB1_nn]
        nlinarith only [hML_nn, hsq]
      have hd3' : |iteratedDeriv 3 (η p) x| ≤ B3 := by
        refine hd3.trans (div_le_div_of_nonneg_right ?_ hcL_pos.le)
        have hcu : (1 + |deriv (η p) x|) ^ 3 ≤ (1 + B1) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hd1]) 3
        have hm1 : M_L * (1 + |deriv (η p) x|) ^ 3 ≤ M_L * (1 + B1) ^ 3 :=
          mul_le_mul_of_nonneg_left hcu hML_nn
        have hm2 : 3 * M_L * (1 + |deriv (η p) x|) * |iteratedDeriv 2 (η p) x| ≤
            3 * M_L * (1 + B1) * B2 := by
          have h12 : (1 + |deriv (η p) x|) * |iteratedDeriv 2 (η p) x| ≤ (1 + B1) * B2 :=
            mul_le_mul (by linarith only [hd1]) hd2' (abs_nonneg _) (by positivity)
          nlinarith only [hML_nn, h12]
        linarith only [hm1, hm2]
      refine ⟨hcd_at, fun k hk => ?_⟩
      fin_cases hk
      · rw [iteratedDeriv_zero]; exact (hη_le p hp x hx_icc).trans (le_trans (le_max_left _ _) (le_max_left _ _))
      · rw [iteratedDeriv_one]; exact hd1.trans (le_trans (le_max_right _ _) (le_max_left _ _))
      · exact hd2'.trans (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact hd3'.trans (le_trans (le_max_right _ _) (le_max_right _ _))
    exact ⟨fun x hx => (hpt_c3 x hx).1.contDiffWithinAt, fun k hk x hx => (hpt_c3 x hx).2 k hk⟩
  exact ⟨M_turn, hMturn_nn, fun p hp => (hmain p hp).1, fun p hp => (hmain p hp).2⟩

set_option maxHeartbeats 400000 in
/-- Step C (gluing): for a fixed `(μ, X) ∈ K ×ˢ Icc Jlo Jhi`, a `C^1` solution `η` of `Lfun = Rfun`
on `Ioo (-x0) x0` agrees with `bulkWeberY F μ X` via `Z(u) = 2 ρ + (u - u_-) η(u - u_-)`. -/
private lemma bulk_turn_local_glue {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ x0 cH1 : ℝ}
    {η : ℝ → ℝ} {μ : Par} {X : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hμ : μ ∈ K) (hX : X ∈ Icc Jlo Jhi) (hx0_pos : 0 < x0) (hcH1 : 0 < cH1)
    (hdom_in : ∀ x ∈ Icc (-x0) x0, F.uMinus μ X + x ∈ Ioo (-((c + σ) / 16)) (c + σ))
    (hη_cd1 : ContDiffOn ℝ 1 η (Ioo (-x0) x0))
    (hH_η : ∀ x ∈ Icc (-x0) x0, ∀ t ∈ Icc (0 : ℝ) 1, cH1 ≤ Hfac x (bulkRho F μ X) (t * η x))
    (hH_q : ∀ x ∈ Icc (-x0) x0, ∀ t ∈ Icc (0 : ℝ) 1,
      cH1 ≤ Hfac x (bulkRho F μ X) (t * qHadamard (bulkQExt F μ X) (F.uMinus μ X) x))
    (hsol : ∀ x ∈ Icc (-x0) x0,
      Lfun x (bulkRho F μ X) (η x) = Rfun (bulkQExt F μ X) (F.uMinus μ X) (bulkRho F μ X) x)
    {u : ℝ} (hu : u ∈ Icc 0 (c + σ)) (hux : |u - F.uMinus μ X| < x0) :
    bulkWeberY F μ X u = 2 * bulkRho F μ X + (u - F.uMinus μ X) * η (u - F.uMinus μ X) := by
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have ⟨_, hExt_cd, _⟩ := bulkQExt_reg (Jlo := Jlo) (Jhi := Jhi) hhyp hreg hgeom
  have hpt_p := (bulk_rho_and_turn_slope hK hhyp hreg hband hgeom hoverlap).1 μ hμ X hX
  have hup := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
  have hq_img : (fun x => F.uMinus μ X + x) '' Ioo (-x0) x0 ⊆ Icc (-((c + σ) / 16)) (c + σ) := by
    rintro v ⟨x, hx, rfl⟩; exact Ioo_subset_Icc_self (hdom_in x (Ioo_subset_Icc_self hx))
  have hq_cd2 : ContDiffOn ℝ 2 (bulkQExt F μ X) ((fun x => F.uMinus μ X + x) '' Ioo (-x0) x0) :=
    ((hExt_cd μ hμ X hX).of_le (by decide)).mono hq_img
  have hH_pos_of_t : ∀ {x y : ℝ}, (∀ t ∈ Icc (0 : ℝ) 1, cH1 ≤ Hfac x (bulkRho F μ X) (t * y)) →
      ∀ w ∈ uIcc 0 y, 0 < Hfac x (bulkRho F μ X) w := by
    intro x y ht w hw
    rcases eq_or_ne y 0 with rfl | hne
    · rw [uIcc_self] at hw; rw [hw]
      have h1 := ht 0 (left_mem_Icc.mpr zero_le_one); rw [zero_mul] at h1; exact lt_of_lt_of_le hcH1 h1
    · have hw_t : w / y ∈ Icc (0 : ℝ) 1 := by
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · rw [uIcc_of_ge hneg.le] at hw
          exact ⟨div_nonneg_of_nonpos hw.2 hneg.le, (div_le_iff_of_neg hneg).mpr (by linarith [hw.1])⟩
        · rw [uIcc_of_le hpos.le] at hw
          exact ⟨div_nonneg hw.1 hpos.le, (div_le_one hpos).mpr hw.2⟩
      have hrew : (w / y) * y = w := div_mul_cancel₀ w hne
      rw [← hrew]; exact lt_of_lt_of_le hcH1 (ht (w / y) hw_t)
  have hloc := local_weber_coord_eq_action hpt_p.1 hpt_p.2.1 isOpen_Ioo (convex_Ioo _ _)
    ⟨by linarith, hx0_pos⟩ hq_cd2 hη_cd1
    (fun x hx => hH_pos_of_t (hH_η x (Ioo_subset_Icc_self hx)))
    (fun x hx => hH_pos_of_t (hH_q x (Ioo_subset_Icc_self hx)))
    (fun x hx => hsol x (Ioo_subset_Icc_self hx))
  let Z : ℝ → ℝ := fun v => 2 * bulkRho F μ X + (v - F.uMinus μ X) * η (v - F.uMinus μ X)
  have hux_mem : u - F.uMinus μ X ∈ Ioo (-x0) x0 := abs_lt.mp hux
  rcases le_or_gt (F.uMinus μ X) u with hle | hlt
  · -- Oscillatory side `u_- ≤ u`
    have ⟨hZ_le, hZ_O⟩ := hloc.2.1 u hle hux_mem
    have hth_eq : Omod (F.uMinus μ X) (2 * bulkRho F μ X) +
        ∫ s in (F.uMinus μ X)..u, Real.arccos (bulkQExt F μ X s / (2 * Real.sqrt s)) =
        thetaL F.L (F.G 0 μ) (F.B 0 μ) X u := by
      have h0 := thetaL_at_turn hK hhyp hreg hband hgeom hoverlap hμ hX
      have hcongr : ∫ s in (F.uMinus μ X)..u, Real.arccos (bulkQExt F μ X s / (2 * Real.sqrt s)) =
          ∫ s in (F.uMinus μ X)..u, Real.arccos ((X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s))) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hle] at hs
        have hs_0 : 0 ≤ s := le_trans hup.1 hs.1
        have hs_c : s ≤ c + σ := le_trans hs.2 hu.2
        unfold bulkQExt
        rw [hestenes4_of_nonneg (bulkQRaw F μ X) hs_0]
        rcases hs_0.eq_or_lt with rfl | hs_pos
        · simp [E0]
        · have ⟨g, hg⟩ := hhyp
          have hGpos : 0 < F.G 0 μ s := lt_of_lt_of_le (hg μ hμ).gstar_pos
            ((hg μ hμ).G0_lb s ⟨hs_pos.le, hs_c.trans hgeom.2.2.2.le⟩)
          rw [bulkQRaw_div_two_sqrt hs_pos (mul_pos (by linarith [hs_c, hgeom.2.2.2]) hGpos)]
      rw [hcongr, h0]
      unfold thetaL
      have hint_sub : ∀ {a' b' : ℝ}, 0 ≤ a' → a' ≤ b' → b' ≤ c + σ →
          IntervalIntegrable
            (fun s => Real.arccos ((X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s)))) volume a' b' := by
        intro a' b' ha' hab' hb'
        have hcont : ContinuousOn
            (fun s => Real.arccos ((X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s)))) (Ioc a' b') := by
          refine Real.continuous_arccos.comp_continuousOn ?_
          refine (continuousOn_const.sub ((hreg.2.1 μ hμ).continuousOn.mono
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha' (hb'.trans hgeom.2.2.2.le))))).div ?_ ?_
          · refine continuousOn_const.mul (ContinuousOn.sqrt ?_)
            have hE_c : ContinuousOn (E0 F.L (F.G 0 μ)) (Icc 0 F.L) := by
              unfold E0
              exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (hreg.1.1 μ hμ).continuousOn
            exact hE_c.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha' (hb'.trans hgeom.2.2.2.le)))
          · intro s hs
            have hs_pos : 0 < s := lt_of_le_of_lt ha' hs.1
            have hs_lt : s < F.L := lt_of_le_of_lt (hs.2.trans hb') hgeom.2.2.2
            have ⟨g, hg⟩ := hhyp
            have hGpos : 0 < F.G 0 μ s := lt_of_lt_of_le (hg μ hμ).gstar_pos ((hg μ hμ).G0_lb s ⟨hs_pos.le, hs_lt.le⟩)
            have hEpos : 0 < E0 F.L (F.G 0 μ) s := by
              unfold E0
              have : 0 < F.L - s := by linarith
              positivity
            positivity
        refine ⟨IntegrableOn.of_bound (isCompact_Icc.measure_lt_top.trans_le' (measure_mono Ioc_subset_Icc_self))
          (hcont.aestronglyMeasurable measurableSet_Ioc) Real.pi (Filter.Eventually.of_forall fun s => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi _),
          by rw [Ioc_eq_empty_of_le hab']; exact integrableOn_empty⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl hup.1 (hle.trans hu.2)) (hint_sub hup.1 hle hu.2)
      linarith only [hadj]
    have hZ_matchO : Omod u (Z u) = thetaL F.L (F.G 0 μ) (F.B 0 μ) X u := hZ_O.trans hth_eq
    have hY_matchO := bulkWeberY_matchO hhyp hreg hband hgeom hoverlap hμ hX ⟨hle, hu.2⟩
    have htb := thetaL_bounds hhyp hreg hband hgeom hoverlap hμ hX hu
    have hY_mem : bulkWeberY F μ X u ∈ Icc (-(2 * Real.sqrt u)) (2 * Real.sqrt u) := by
      unfold bulkWeberY
      have hnot : ¬u < F.uMinus μ X := not_lt.mpr hle
      simp only [hnot, hu.1, htb.1, htb.2.1, and_self, ↓reduceDIte]
      exact (existsUnique_Omod_eq hu.1 htb.1 htb.2.1).choose_spec.1.1
    exact (existsUnique_Omod_eq hu.1 htb.1 htb.2.1).unique ⟨hY_mem, hY_matchO⟩ ⟨abs_le.mp hZ_le, hZ_matchO⟩
  · -- Forbidden side `0 ≤ u < u_-`
    have hum_pos : 0 < F.uMinus μ X := lt_of_le_of_lt hu.1 hlt
    have ⟨hXne, _, hερ_pos⟩ := bulk_forb_sign hhyp hreg hband hgeom hoverlap hμ hX hum_pos
    have hε_pm : bulkEps F μ X = 1 ∨ bulkEps F μ X = -1 := by
      unfold bulkEps
      rcases lt_or_gt_of_ne hXne with hneg | hpos
      · right; rw [sign_neg (sub_neg.mpr hneg)]; norm_num
      · left; rw [sign_pos (sub_pos.mpr hpos)]; norm_num
    have hε_sq : bulkEps F μ X ^ 2 = 1 := by rcases hε_pm with h | h <;> simp [h]
    have hε_ne : bulkEps F μ X ≠ 0 := by rcases hε_pm with h | h <;> norm_num [h]
    have hAF_pos := bulkAF_pos hhyp hreg hband hgeom hoverlap hμ hX hu.1 hlt
    have hY_F : 2 * Real.sqrt u < bulkEps F μ X * bulkWeberY F μ X u ∧
        Fmod u (bulkEps F μ X * bulkWeberY F μ X u) = bulkAF F μ X u := by
      have hYeq : bulkEps F μ X * bulkWeberY F μ X u = (existsUnique_Fmod_eq hu.1 hAF_pos).choose := by
        unfold bulkWeberY
        simp only [hlt, hu.1, hAF_pos, and_self, ↓reduceDIte]
        rw [← mul_assoc, ← sq, hε_sq, one_mul]
      rw [hYeq]
      exact (existsUnique_Fmod_eq hu.1 hAF_pos).choose_spec.1
    rcases hu.1.eq_or_lt with rfl | hu_pos
    · -- `u = 0 < u_-`: pass to the limit `v → 0⁺`
      have hZ_lim : Tendsto (fun v => bulkEps F μ X * Z v) (𝓝[>] (0 : ℝ)) (𝓝 (bulkEps F μ X * Z 0)) := by
        have hZc : ContinuousAt Z 0 := by
          have h1 : ContinuousAt η (0 - F.uMinus μ X) :=
            hη_cd1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hux_mem)
          have h2 : ContinuousAt (fun v : ℝ => η (v - F.uMinus μ X)) 0 :=
            ContinuousAt.comp (g := η) (f := fun v : ℝ => v - F.uMinus μ X) h1
              (continuousAt_id.sub continuousAt_const)
          exact continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul h2)
        exact (continuousAt_const.mul hZc).tendsto.mono_left nhdsWithin_le_nhds
      have hZ0_nn : 0 ≤ bulkEps F μ X * Z 0 := by
        refine ge_of_tendsto hZ_lim ?_
        filter_upwards [Ioo_mem_nhdsGT hum_pos] with v hv
        have hvx : v - F.uMinus μ X ∈ Ioo (-x0) x0 := by
          rw [mem_Ioo]; constructor <;> linarith [hux_mem.1, hv.1, hv.2, hx0_pos]
        linarith [(hloc.2.2 (bulkEps F μ X) hε_pm hερ_pos v hv.1 hv.2.le hvx).1, Real.sqrt_nonneg v]
      have hF_eq_AF : ∀ v ∈ Ioo 0 (F.uMinus μ X), Fmod v (bulkEps F μ X * Z v) = bulkAF F μ X v := by
        intro v hv
        have hvx : v - F.uMinus μ X ∈ Ioo (-x0) x0 := by
          rw [mem_Ioo]; constructor <;> linarith [hux_mem.1, hv.1, hv.2, hx0_pos]
        rw [(hloc.2.2 (bulkEps F μ X) hε_pm hερ_pos v hv.1 hv.2.le hvx).2]
        unfold bulkAF
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hv.2.le] at hs
        have hs_pos : 0 < s := lt_of_lt_of_le hv.1 hs.1
        have hs_c : s ≤ c + σ := le_trans hs.2 (by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1])
        have ⟨g, hg⟩ := hhyp
        have hGpos : 0 < F.G 0 μ s := lt_of_lt_of_le (hg μ hμ).gstar_pos
          ((hg μ hμ).G0_lb s ⟨hs_pos.le, hs_c.trans hgeom.2.2.2.le⟩)
        unfold bulkQExt
        rw [hestenes4_of_nonneg (bulkQRaw F μ X) hs_pos.le, mul_div_assoc,
          bulkQRaw_div_two_sqrt hs_pos (mul_pos (by linarith [hs_c, hgeom.2.2.2]) hGpos), ← mul_div_assoc]
      -- Integrability of `arccoshR(...)` on `0..u_-`
      have hint0 : IntervalIntegrable
          (fun s => arccoshR (bulkEps F μ X * (X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s))))
          volume 0 (F.uMinus μ X) := by
        have hG_c : ContinuousOn (F.G 0 μ) (Icc 0 F.L) := (hreg.1.1 μ hμ).continuousOn
        have hB_c : ContinuousOn (F.B 0 μ) (Icc 0 F.L) := (hreg.2.1 μ hμ).continuousOn
        have ⟨g, hg⟩ := hhyp
        obtain ⟨s0, _, hmaxB⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, F.L_pos.le⟩ (continuousOn_const.sub hB_c).abs
        let MB : ℝ := |X - F.B 0 μ s0|
        have hL_um : 0 < F.L - F.uMinus μ X := by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2]
        let cE : ℝ := Real.sqrt ((F.L - F.uMinus μ X) * g)
        have hcE : 0 < cE := by have := (hg μ hμ).gstar_pos; positivity
        let M : ℝ := max 1 (MB / (2 * cE))
        have hM1 : 1 ≤ M := le_max_left _ _
        have hcont_ioo : ContinuousOn
            (fun s => arccoshR (bulkEps F μ X * (X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s))))
            (Ioo 0 (F.uMinus μ X)) := by
          have hrat : ContinuousOn
              (fun s => bulkEps F μ X * (X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s)))
              (Ioo 0 (F.uMinus μ X)) := by
            refine (continuousOn_const.mul (continuousOn_const.sub (hB_c.mono
              (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2])))))).div ?_ ?_
            · refine continuousOn_const.mul (ContinuousOn.sqrt ?_)
              have hE_c : ContinuousOn (E0 F.L (F.G 0 μ)) (Icc 0 F.L) := by
                unfold E0
                exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul hG_c
              exact hE_c.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2])))
            · intro s hs
              have hs_lt : s < F.L := lt_of_lt_of_le hs.2 (by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2])
              have hGpos : 0 < F.G 0 μ s := lt_of_lt_of_le (hg μ hμ).gstar_pos ((hg μ hμ).G0_lb s ⟨hs.1.le, hs_lt.le⟩)
              have hEpos : 0 < E0 F.L (F.G 0 μ) s := by
                unfold E0
                have : 0 < s := hs.1
                have : 0 < F.L - s := by linarith
                positivity
              positivity
          unfold arccoshR
          refine (hrat.add ((hrat.pow 2).sub continuousOn_const).sqrt).log ?_
          intro s hs
          have hpos_num := (bulk_forb_sign hhyp hreg hband hgeom hoverlap hμ hX hum_pos).2.1 s ⟨hs.1.le, hs.2.le⟩
          have hs_lt : s < F.L := lt_of_lt_of_le hs.2 (by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2])
          have hGpos : 0 < F.G 0 μ s := lt_of_lt_of_le (hg μ hμ).gstar_pos ((hg μ hμ).G0_lb s ⟨hs.1.le, hs_lt.le⟩)
          have hEpos : 0 < E0 F.L (F.G 0 μ) s := by
            unfold E0
            have : 0 < s := hs.1
            have : 0 < F.L - s := by linarith
            positivity
          have h1 : 0 < bulkEps F μ X * (X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s)) := by positivity
          have h2 : 0 ≤ Real.sqrt ((bulkEps F μ X * (X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s))) ^ 2 - 1) :=
            Real.sqrt_nonneg _
          exact ne_of_gt (by dsimp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; linarith only [h1, h2])
        have hdom_int : IntervalIntegrable (fun s : ℝ => Real.log (2 * M) - (1 / 2) * Real.log s) volume 0 (F.uMinus μ X) :=
          intervalIntegrable_const.sub ((intervalIntegral.intervalIntegrable_log').const_mul (1 / 2))
        have hmeas : AEStronglyMeasurable
            (fun s => arccoshR (bulkEps F μ X * (X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s))))
            (volume.restrict (Ioc 0 (F.uMinus μ X))) := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact hcont_ioo.aestronglyMeasurable measurableSet_Ioo
        refine ⟨Integrable.mono' hdom_int.1 hmeas ?_,
          by rw [Ioc_eq_empty_of_le hum_pos.le]; exact integrableOn_empty⟩
        show ∀ᵐ s ∂volume.restrict (Ioc 0 (F.uMinus μ X)),
          ‖arccoshR (bulkEps F μ X * (X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s)))‖ ≤
            Real.log (2 * M) - (1 / 2) * Real.log s
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
        filter_upwards with s hs_ioo
        have hs_lt : s < F.L := lt_of_lt_of_le hs_ioo.2 (by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2])
        have hG_ge : g ≤ F.G 0 μ s := (hg μ hμ).G0_lb s ⟨hs_ioo.1.le, hs_lt.le⟩
        have hGpos : 0 < F.G 0 μ s := lt_of_lt_of_le (hg μ hμ).gstar_pos hG_ge
        have hEpos : 0 < E0 F.L (F.G 0 μ) s := by
          unfold E0
          have : 0 < s := hs_ioo.1
          have : 0 < F.L - s := by linarith
          positivity
        have hnum := (bulk_forb_sign hhyp hreg hband hgeom hoverlap hμ hX hum_pos).2.1 s ⟨hs_ioo.1.le, hs_ioo.2.le⟩
        have hT_nonpos : 4 * E0 F.L (F.G 0 μ) s - (X - F.B 0 μ s) ^ 2 ≤ 0 := by
          have := hup.2.2.2.1 s ⟨hs_ioo.1.le, hs_ioo.2⟩
          unfold Tfun at this; linarith
        have hsq_ge : (2 * Real.sqrt (E0 F.L (F.G 0 μ) s)) ^ 2 ≤ (bulkEps F μ X * (X - F.B 0 μ s)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hEpos.le, mul_pow, hε_sq, one_mul]; linarith
        have hge1 : 1 ≤ bulkEps F μ X * (X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s)) := by
          rw [one_le_div (by positivity : 0 < 2 * Real.sqrt (E0 F.L (F.G 0 μ) s))]
          nlinarith only [hsq_ge, hnum, Real.sqrt_nonneg (E0 F.L (F.G 0 μ) s)]
        have hE_ge : (cE * Real.sqrt s) ^ 2 ≤ E0 F.L (F.G 0 μ) s := by
          unfold E0; simp only [cE]
          have h1 : (Real.sqrt ((F.L - F.uMinus μ X) * g) * Real.sqrt s) ^ 2 =
              s * (F.L - F.uMinus μ X) * g := by
            rw [mul_pow, Real.sq_sqrt (by have := (hg μ hμ).gstar_pos; positivity), Real.sq_sqrt hs_ioo.1.le]; ring
          rw [h1]
          have h1' : s * (F.L - F.uMinus μ X) ≤ s * (F.L - s) :=
            mul_le_mul_of_nonneg_left (by linarith [hs_ioo.2]) hs_ioo.1.le
          exact mul_le_mul h1' hG_ge (hg μ hμ).gstar_pos.le (by nlinarith [hs_ioo.1, hs_lt])
        have hsqrtE : cE * Real.sqrt s ≤ Real.sqrt (E0 F.L (F.G 0 μ) s) :=
          (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hE_ge)
        have hnum_le : bulkEps F μ X * (X - F.B 0 μ s) ≤ MB := by
          have h1 : |bulkEps F μ X * (X - F.B 0 μ s)| = |X - F.B 0 μ s| := by
            rw [abs_mul]; rcases hε_pm with h | h <;> simp [h]
          exact (le_abs_self _).trans (h1.trans_le (isMaxOn_iff.mp hmaxB s ⟨hs_ioo.1.le, hs_lt.le⟩))
        have hs_pos : 0 < s := hs_ioo.1
        have hle_M : bulkEps F μ X * (X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s)) ≤ M / Real.sqrt s :=
          calc bulkEps F μ X * (X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s))
              ≤ MB / (2 * (cE * Real.sqrt s)) := div_le_div₀ (abs_nonneg _) hnum_le (by positivity) (by linarith)
            _ = (MB / (2 * cE)) / Real.sqrt s := by ring
            _ ≤ M / Real.sqrt s := div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg s)
        set t := bulkEps F μ X * (X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s))
        rw [Real.norm_eq_abs, abs_of_nonneg (by unfold arccoshR; apply Real.log_nonneg; linarith [Real.sqrt_nonneg (t ^ 2 - 1)])]
        unfold arccoshR
        have hsq_le : Real.sqrt (t ^ 2 - 1) ≤ t := by rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
        have hsum_le : t + Real.sqrt (t ^ 2 - 1) ≤ 2 * M / Real.sqrt s := by
          have h2 : 2 * (M / Real.sqrt s) = 2 * M / Real.sqrt s := by ring
          linarith only [hsq_le, hle_M, h2]
        have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM1
        calc Real.log (t + Real.sqrt (t ^ 2 - 1))
            ≤ Real.log (2 * M / Real.sqrt s) :=
              Real.log_le_log (by linarith [Real.sqrt_nonneg (t ^ 2 - 1)]) hsum_le
          _ = Real.log (2 * M) - (1 / 2) * Real.log s := by
              rw [Real.log_div (by positivity) (Real.sqrt_pos.mpr hs_ioo.1).ne', Real.log_sqrt hs_ioo.1.le]; ring
      have hAF_lim : Tendsto (fun v => bulkAF F μ X v) (𝓝[>] (0 : ℝ)) (𝓝 (bulkAF F μ X 0)) := by
        have hint_uIcc : IntegrableOn
            (fun s => arccoshR (bulkEps F μ X * (X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s))))
            (uIcc 0 (F.uMinus μ X)) volume := by
          rw [uIcc_of_le hum_pos.le]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hum_pos.le).mp hint0
        have hc0 := (intervalIntegral.continuousOn_primitive_interval_left hint_uIcc) 0
          (by rw [uIcc_of_le hum_pos.le]; exact left_mem_Icc.mpr hum_pos.le)
        exact hc0.mono_left (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hum_pos) fun v hv => by
          rw [uIcc_of_le hum_pos.le]; exact ⟨hv.1.le, hv.2.le⟩))
      have hZ0_pos : 0 < bulkEps F μ X * Z 0 := by
        have hle_sq : ∀ v ∈ Ioo 0 (F.uMinus μ X), bulkAF F μ X v ≤ (1 / 4) * (bulkEps F μ X * Z v) ^ 2 := by
          intro v hv
          have hvx : v - F.uMinus μ X ∈ Ioo (-x0) x0 := by
            rw [mem_Ioo]; constructor <;> linarith [hux_mem.1, hv.1, hv.2, hx0_pos]
          have hge2 := (hloc.2.2 (bulkEps F μ X) hε_pm hερ_pos v hv.1 hv.2.le hvx).1
          rw [← hF_eq_AF v hv, Fmod_eq_integral hv.1.le hge2]
          have hmono : (∫ t in (2 * Real.sqrt v)..(bulkEps F μ X * Z v), (1 / 2) * Real.sqrt (t ^ 2 - 4 * v)) ≤
              ∫ t in (2 * Real.sqrt v)..(bulkEps F μ X * Z v), (1 / 2) * t := by
            refine intervalIntegral.integral_mono_on hge2
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
            have hsq_le : Real.sqrt (t ^ 2 - 4 * v) ≤ t := by
              rw [Real.sqrt_le_iff]; exact ⟨by linarith [ht.1, Real.sqrt_nonneg v], by linarith [hv.1]⟩
            linarith
          have heval : ∫ t in (2 * Real.sqrt v)..(bulkEps F μ X * Z v), (1 / 2) * t =
              (1 / 4) * ((bulkEps F μ X * Z v) ^ 2 - (2 * Real.sqrt v) ^ 2) := by
            rw [intervalIntegral.integral_const_mul, integral_id]; ring
          have hsq4 : (2 * Real.sqrt v) ^ 2 = 4 * v := by rw [mul_pow, Real.sq_sqrt hv.1.le]; ring
          linarith only [hmono, heval, hsq4, hv.1]
        have hge0 : bulkAF F μ X 0 ≤ (1 / 4) * (bulkEps F μ X * Z 0) ^ 2 :=
          le_of_tendsto_of_tendsto hAF_lim (tendsto_const_nhds.mul (hZ_lim.pow 2))
            (Filter.mem_of_superset (Ioo_mem_nhdsGT hum_pos) hle_sq)
        nlinarith only [hAF_pos, hge0, hZ0_nn]
      have hFmod_lim : Tendsto (fun v => Fmod v (bulkEps F μ X * Z v)) (𝓝[>] (0 : ℝ))
          (𝓝 (Fmod 0 (bulkEps F μ X * Z 0))) := by
        have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ 4 * q.1 < q.2 ^ 2} :=
          (isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ => 4 * q.1)
              (by fun_prop : Continuous fun q : ℝ × ℝ => q.2 ^ 2))
        have hmem0 : ((0 : ℝ), bulkEps F μ X * Z 0) ∈ {q : ℝ × ℝ | 0 < q.2 ∧ 4 * q.1 < q.2 ^ 2} :=
          ⟨hZ0_pos, by nlinarith only [hZ0_pos]⟩
        have hFt_lim : Tendsto (fun v => Ftilde v (bulkEps F μ X * Z v)) (𝓝[>] (0 : ℝ))
            (𝓝 (Ftilde 0 (bulkEps F μ X * Z 0))) := by
          have h1 : Tendsto ((fun q : ℝ × ℝ => Ftilde q.1 q.2) ∘ fun v : ℝ => (v, bulkEps F μ X * Z v))
              (𝓝[>] (0 : ℝ)) (𝓝 (Ftilde 0 (bulkEps F μ X * Z 0))) :=
            ((Ftilde_contDiffOn3.continuousOn).continuousAt (hopen.mem_nhds hmem0)).tendsto.comp
              ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hZ_lim)
          exact h1
        have hlog_lim : Tendsto (fun v : ℝ => (1 / 2) * (v * Real.log v)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h0 : Tendsto (fun v : ℝ => v * Real.log v) (𝓝[>] (0 : ℝ)) (𝓝 (0 * Real.log 0)) :=
            Real.continuous_mul_log.continuousWithinAt
          simpa only [zero_mul, mul_zero] using h0.const_mul (1 / 2 : ℝ)
        have hsum := hFt_lim.add hlog_lim
        rw [add_zero] at hsum
        have hFt0 : Ftilde 0 (bulkEps F μ X * Z 0) = Fmod 0 (bulkEps F μ X * Z 0) := by
          unfold Fmod; simp
        rw [hFt0] at hsum
        refine hsum.congr' ?_
        have h1 := ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hZ_lim).eventually (hopen.mem_nhds hmem0)
        filter_upwards [h1, self_mem_nhdsWithin] with v ⟨hzv, h4v⟩ hv0
        unfold Fmod; ring
      have hF0_eq : Fmod 0 (bulkEps F μ X * Z 0) = bulkAF F μ X 0 :=
        tendsto_nhds_unique hFmod_lim (hAF_lim.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT hum_pos) fun v hv => (hF_eq_AF v hv).symm))
      have hZ0_gt : 2 * Real.sqrt 0 < bulkEps F μ X * Z 0 := by
        rw [Real.sqrt_zero, mul_zero]; exact hZ0_pos
      have hε_eq : bulkEps F μ X * bulkWeberY F μ X 0 = bulkEps F μ X * Z 0 :=
        (existsUnique_Fmod_eq le_rfl hAF_pos).unique ⟨hY_F.1, hY_F.2⟩ ⟨hZ0_gt, hF0_eq⟩
      exact mul_left_cancel₀ hε_ne hε_eq
    · -- `0 < u < u_-`
      have ⟨hZ_ge, hZ_F⟩ := hloc.2.2 (bulkEps F μ X) hε_pm hερ_pos u hu_pos hlt.le hux_mem
      have hZ_AF : Fmod u (bulkEps F μ X * Z u) = bulkAF F μ X u := by
        rw [hZ_F]; unfold bulkAF
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hlt.le] at hs
        have hs_pos : 0 < s := lt_of_lt_of_le hu_pos hs.1
        have hs_c : s ≤ c + σ := le_trans hs.2 (by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1])
        have ⟨g, hg⟩ := hhyp
        have hGpos : 0 < F.G 0 μ s := lt_of_lt_of_le (hg μ hμ).gstar_pos
          ((hg μ hμ).G0_lb s ⟨hs_pos.le, hs_c.trans hgeom.2.2.2.le⟩)
        unfold bulkQExt
        rw [hestenes4_of_nonneg (bulkQRaw F μ X) hs_pos.le, mul_div_assoc,
          bulkQRaw_div_two_sqrt hs_pos (mul_pos (by linarith [hs_c, hgeom.2.2.2]) hGpos), ← mul_div_assoc]
      have hZ_gt : 2 * Real.sqrt u < bulkEps F μ X * Z u := by
        rcases hZ_ge.eq_or_lt with heq | hgt
        · rw [← heq, Fmod_diag hu_pos.le] at hZ_AF; linarith only [hZ_AF, hAF_pos]
        · exact hgt
      have hε_eq : bulkEps F μ X * bulkWeberY F μ X u = bulkEps F μ X * Z u :=
        (existsUnique_Fmod_eq hu_pos.le hAF_pos).unique ⟨hY_F.1, hY_F.2⟩ ⟨hZ_gt, hZ_AF⟩
      exact mul_left_cancel₀ hε_ne hε_eq

/-- Uniform local turn/collision chart `η(μ, X; x)` on `|x| < x_0` glued to `bulkWeberY`. -/
theorem bulk_turn_local_chart {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) :
    ∃ (x0 cH1 M_turn : ℝ) (η : Par × ℝ → ℝ → ℝ),
      0 < x0 ∧ x0 < min ((c + σ) / 32) (σ / 2) ∧ 0 < cH1 ∧ 0 ≤ M_turn ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ x ∈ Ioo (-x0) x0,
        cH1 ≤ Hfac x (bulkRho F μ X) (η (μ, X) x)) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi,
        η (μ, X) 0 = etaStar (bulkRho F μ X) (deriv (bulkQExt F μ X) (F.uMinus μ X))) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), |u - F.uMinus μ X| < x0 →
        bulkWeberY F μ X u = 2 * bulkRho F μ X + (u - F.uMinus μ X) * η (μ, X) (u - F.uMinus μ X)) ∧
      ContinuousOn (fun q : (Par × ℝ) × ℝ => η q.1 q.2) ((K ×ˢ Icc Jlo Jhi) ×ˢ Ioo (-x0) x0) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ContDiffOn ℝ 3 (η (μ, X)) (Ioo (-x0) x0)) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ x ∈ Ioo (-x0) x0,
        |iteratedDeriv k (η (μ, X)) x| ≤ M_turn) := by
  let P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi
  let r0 : ℝ := min ((c + σ) / 32) (σ / 2)
  have hr0_pos : 0 < r0 := lt_min (by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]) (by linarith [hgeom.2.2.1])
  rcases P.eq_empty_or_nonempty with hP_emp | hP_ne
  · refine ⟨r0 / 2, 1, 0, fun _ _ => 0, half_pos hr0_pos, half_lt_self hr0_pos, one_pos, le_rfl,
      fun μ hμ X hX => False.elim (Set.eq_empty_iff_forall_notMem.mp hP_emp (μ, X) ⟨hμ, hX⟩),
      fun μ hμ X hX => False.elim (Set.eq_empty_iff_forall_notMem.mp hP_emp (μ, X) ⟨hμ, hX⟩),
      fun μ hμ X hX => False.elim (Set.eq_empty_iff_forall_notMem.mp hP_emp (μ, X) ⟨hμ, hX⟩),
      by change ContinuousOn _ (P ×ˢ _); rw [hP_emp, empty_prod]; exact continuousOn_empty _,
      fun μ hμ X hX => False.elim (Set.eq_empty_iff_forall_notMem.mp hP_emp (μ, X) ⟨hμ, hX⟩),
      fun μ hμ X hX => False.elim (Set.eq_empty_iff_forall_notMem.mp hP_emp (μ, X) ⟨hμ, hX⟩)⟩
  obtain ⟨x0, cH1, M_ρ, M_y, M_q1, M_q, η, hx0_pos, hx0_lt, hcH1, _, hMy_nn, _, hMq_nn,
    hdom_in, hρ_le, hη_le, hq1_le, hMq_bd, hH_η, hH_q, hsol, hη0, hη_c⟩ :=
    bulk_turn_local_eta_exists hK hhyp hreg hband hgeom hoverlap hP_ne
  obtain ⟨M_turn, hMturn_nn, hη_cd3, hη_bd3⟩ :=
    bulk_turn_local_eta_c3 hhyp hreg hgeom hx0_pos hcH1 hMy_nn hMq_nn
      hdom_in hρ_le hη_le hq1_le hMq_bd hH_η hH_q hsol hη_c
  refine ⟨x0, cH1, M_turn, η, hx0_pos, hx0_lt, hcH1, hMturn_nn,
    fun μ hμ X hX x hx => by
      simpa only [one_mul] using hH_η (μ, X) ⟨hμ, hX⟩ x (Ioo_subset_Icc_self hx) 1 (right_mem_Icc.mpr zero_le_one),
    fun μ hμ X hX => hη0 (μ, X) ⟨hμ, hX⟩,
    fun μ hμ X hX u hu hux =>
      bulk_turn_local_glue hK hhyp hreg hband hgeom hoverlap hμ hX hx0_pos hcH1
        (hdom_in (μ, X) ⟨hμ, hX⟩) ((hη_cd3 (μ, X) ⟨hμ, hX⟩).of_le (by decide))
        (hH_η (μ, X) ⟨hμ, hX⟩) (hH_q (μ, X) ⟨hμ, hX⟩) (hsol (μ, X) ⟨hμ, hX⟩) hu hux,
    hη_c.mono (Set.prod_mono_right Ioo_subset_Icc_self),
    fun μ hμ X hX => hη_cd3 (μ, X) ⟨hμ, hX⟩,
    fun μ hμ X hX => hη_bd3 (μ, X) ⟨hμ, hX⟩⟩

end BulkTurn

end FormalResearch.JacobiEigenvectors.Charts
