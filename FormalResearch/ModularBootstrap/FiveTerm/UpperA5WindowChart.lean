module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10TipWin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8TailGeom
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidPoint
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif

/-! Uniform chart facts for the signed Airy window of C14. -/

@[expose] public section

open Set Filter Topology
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowChart

open UpperDesign UpperE1 UpperE7 FormalResearch.Special
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- The real argument of the window product. -/
noncomputable def windowChartU (P : CutoffParams) (c x : ℝ) : ℝ := -(kappaComb * sigmaHat P c x)

/-- The left endpoint has a fixed gap in the Langer coordinate. The right
endpoint and all the middle sites are exact Airy nodes. -/
theorem window_chart_bounds :
    ∃ r : ℝ, 0 < r ∧ r < xiStar ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r →
      ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 →
        ∀ᶠ c : ℝ in atTop,
          let lo := xiStar - rs
          let hi := xsplit P c
          let N := Nsplit P c
          let L := windowChartU P c lo
          0 < lo ∧ xiStar < hi ∧
          2 ≤ N ∧ (P.ν0 * c / 2 ≤ (N : ℝ) ∧ (N : ℝ) ≤ P.ν0 * c) ∧
          10 ≤ |airyZero N| ∧
          10 ≤ L ∧ kappaComb * rs / (8 * lam c) ≤ L ∧
          windowChartU P c hi = airyZero N ∧
          (∀ x ∈ Icc lo hi, HasDerivAt (sigmaHat P c) (deriv (sigmaHat P c) x) x ∧
            1 / (4 * lam c) ≤ deriv (sigmaHat P c) x) ∧
          ContinuousOn (deriv (sigmaHat P c)) (Icc lo hi) ∧
          (∀ n ∈ Finset.Icc 2 N, chiTilde P c n ∈ Icc lo hi ∧ windowChartU P c (chiTilde P c n) = airyZero n) := by
  obtain ⟨r, M, hr, hrξ, hM, hτ⟩ := tauHat_lip_unif
  obtain ⟨C, hC, hψ⟩ := UpperE10Disc.psiDelta_zero_uniform
  refine ⟨r, hr, hrξ, fun rs hrs hrsr P hν => ?_⟩
  obtain ⟨cτ, _, hτc⟩ := hτ P
  obtain ⟨cm, _, hmid⟩ := mid_point P hν
  obtain ⟨_, Kw, _, hKw, ct, _, htild⟩ := tilde_derivs P hν
  obtain ⟨clam, _, hlam⟩ := lam_le_of_large (ε := kappaComb * rs / 80) (by have := kappaComb_pos; positivity)
  have hk := kappaComb_pos
  have hν0 := P.ν0_pos
  filter_upwards [eventually_ge_atTop cτ, eventually_ge_atTop cm, eventually_ge_atTop ct,
    eventually_ge_atTop (64 / P.ν0), eventually_ge_atTop (8 * C / rs),
    eventually_ge_atTop ((16 * P.Kδ) ^ 2 + 1), eventually_ge_atTop (2 : ℝ),
    Filter.eventually_atTop.mpr ⟨clam, hlam⟩] with c hcτ hcm hct hcν hcψ hcδ hc2 hlamSmall
  let lo := xiStar - rs
  let hi := xsplit P c
  let N := Nsplit P c
  let L := windowChartU P c lo
  have hc1 : 1 < c := by linarith only [hc2]
  have hc0 : 0 < c := by linarith only [hc2]
  have hLam := UpperE7.lam_pos' hc0
  have hνc : 64 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0, mul_comm] at hcν; exact hcν
  have h64 : 64 ≤ N := Nat.le_floor (by exact_mod_cast hνc)
  have hN : 2 ≤ N := by omega
  have hNr : (64 : ℝ) ≤ N := by exact_mod_cast h64
  have hNhi : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hNlo : P.ν0 * c / 2 ≤ (N : ℝ) :=
    (nsplit_ge P ((div_le_iff₀ hν0).mpr (by nlinarith only [hνc]))).2
  have hS : 10 ≤ |airyZero N| := by
    obtain ⟨hpow, _⟩ := UpperE8.zero_geom hN (R := 0) (abs_pos.mpr (airyZero_neg (N + 1)).ne)
    have hp : (64 : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hNr (by norm_num)
    have he : (64 : ℝ) ^ (2 / 3 : ℝ) = 16 := by
      rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith only [hp, he, hpow]
  have hlo0 : 0 < lo := by dsimp only [lo]; linarith only [hrs, hrsr, hrξ]
  have hloξ : lo < xiStar := by dsimp only [lo]; linarith only [hrs]
  obtain ⟨hhi, hhitau, -⟩ := hmid c hcm N hN le_rfl
  change xiStar < hi at hhi
  change tauHat P c hi = lam c * airySite N at hhitau
  obtain ⟨_, _, _, -, -, htildec⟩ := htild c hct
  have hN1r : (1 : ℝ) ≤ N := by linarith only [hNr]
  have hhi1 := (htildec N hN1r (by linarith only [hN1r])).2.1
  change hi ≤ xiStar + 1 at hhi1
  have hsubset : Icc lo hi ⊆ Icc (xiStar - r) (xiStar + 2) :=
    Icc_subset_Icc_left (by linarith only [hrsr]) |>.trans (Icc_subset_Icc_right (by linarith only [hhi1]))
  have hdc := hτc c hcτ
  have hd (x : ℝ) (hx : x ∈ Icc lo hi) :
      HasDerivAt (sigmaHat P c) (deriv (sigmaHat P c) x) x ∧
        1 / (4 * lam c) ≤ deriv (sigmaHat P c) x := by
    obtain ⟨h, hb, -⟩ := hdc x (hsubset hx)
    have hj : HasDerivAt (sigmaHat P c) (deriv (tauHat P c) x / lam c) x := h.hasDerivAt.div_const _
    rw [hj.deriv]
    exact ⟨hj, (div_le_div_of_nonneg_right hb hLam.le).trans_eq' (by ring)⟩
  have hdcCont : ContinuousOn (deriv (sigmaHat P c)) (Icc lo hi) := by
    have hLip : LipschitzOnWith ⟨M, hM.le⟩ (deriv (tauHat P c)) (Icc lo hi) := by
      refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
      rw [Real.dist_eq, Real.dist_eq]
      exact (hdc t (hsubset ht)).2.2 s (hsubset hs)
    rw [continuousOn_congr (fun x _ => show deriv (sigmaHat P c) x = deriv (tauHat P c) x / lam c from
      deriv_div_const _)]
    exact hLip.continuousOn.div_const (lam c)
  have hmono : StrictMonoOn (tauHat P c) (Icc (xiStar - r) (xiStar + 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (hdc t ht).1.continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    exact lt_of_lt_of_le (by norm_num) (hdc t (Ioo_subset_Icc_self ht)).2.1
  have hgap : rs / 4 ≤ tauHat P c xiStar - tauHat P c lo := by
    have hsub : Icc lo xiStar ⊆ Icc (xiStar - r) (xiStar + 2) :=
      Icc_subset_Icc (by linarith only [hrsr]) (by linarith)
    obtain ⟨t, ht, hv⟩ := exists_hasDerivAt_eq_slope (tauHat P c) (deriv (tauHat P c)) hloξ
      (fun x hx => (hdc x (hsub hx)).1.continuousAt.continuousWithinAt)
      (fun x hx => (hdc x (hsub (Ioo_subset_Icc_self hx))).1.hasDerivAt)
    have hp := (hdc t (hsub (Ioo_subset_Icc_self ht))).2.1
    rw [hv, le_div_iff₀ (sub_pos.mpr hloξ)] at hp
    dsimp only [lo] at hp
    linarith only [hp]
  have htip : |tauHat P c xiStar| ≤ rs / 8 := by
    have hψ' := hψ (delta P c) (delta_pos P hc1) (delta_lt_quarter P hcδ)
    have hψc : 8 * C ≤ c * rs := (div_le_iff₀ hrs).mp hcψ
    rw [tauHat, langerTau_xiStar, zero_add, abs_mul, abs_of_pos (inv_pos.mpr hc0)]
    refine (mul_le_mul_of_nonneg_left hψ' (inv_nonneg.mpr hc0.le)).trans ?_
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hc0]
    nlinarith only [hψc]
  have hneg : rs / 8 ≤ -tauHat P c lo := by linarith only [hgap, (abs_le.mp htip).2]
  have hL : kappaComb * rs / (8 * lam c) ≤ L := by
    have hl := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hneg hLam.le) hk.le
    unfold L windowChartU sigmaHat
    convert hl using 1 <;> simp only [div_eq_mul_inv, mul_inv] <;> ring
  have hL10 : 10 ≤ L := by
    apply le_trans _ hL
    rw [le_div_iff₀ (by positivity)]
    linarith only [hlamSmall]
  have hnode {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
      windowChartU P c (chiTilde P c n) = airyZero n := by
    have ht := (hmid c hcm n hn hnN).2.1
    unfold windowChartU sigmaHat
    rw [ht, mul_div_cancel_left₀ _ hLam.ne', airySite_nodes (by omega : 1 ≤ n),
      mul_div_cancel₀ _ hk.ne', abs_of_neg (airyZero_neg n), neg_neg]
  refine ⟨hlo0, hhi, hN, ⟨hNlo, hNhi⟩, hS, hL10, hL, hnode hN le_rfl, hd, hdcCont, ?_⟩
  intro n hn
  obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
  have hx := (hmid c hcm n hn2 hnN).1
  have hnr1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnrN : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hx1 := (htildec n hnr1 (by linarith only [hnrN, hN1r])).2.1
  have he := hnode hn2 hnN
  have heN := hnode hN le_rfl
  have hklt := airyZero_anti (by omega : 1 ≤ n) hnN
  have hle : chiTilde P c n ≤ hi := by
    apply le_of_not_gt
    intro hcon
    have hlt := hmono (show hi ∈ Icc (xiStar - r) (xiStar + 2) from
        ⟨by linarith only [hr, hhi], by linarith only [hhi1]⟩)
      (show chiTilde P c n ∈ Icc (xiStar - r) (xiStar + 2) from
        ⟨by linarith only [hr, hx], by linarith only [hx1]⟩) hcon
    have hw := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlt hLam) hk
    unfold windowChartU sigmaHat at he heN
    change -(kappaComb * (tauHat P c hi / lam c)) = airyZero N at heN
    linarith only [hw, he, heN, hklt]
  exact ⟨⟨hloξ.le.trans hx.le, hle⟩, he⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowChart.window_chart_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_chart_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowChart
