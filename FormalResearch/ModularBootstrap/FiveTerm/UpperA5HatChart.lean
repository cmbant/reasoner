module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10TipWin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8TailGeom
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidPoint
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tilde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Interp

/-!
# General-weight chart, site-derivative, and shift bounds for the A5 Hankel side

Datum-parametrised (`D : OuterTipDatum`) versions of the chart facts needed by the A5 Hankel
window batch (`UpperA5HatWin`, `UpperA5GxWin`, `UpperA5HatTotal`):

* `windowChartUOf`, `window_chart_boundsOf`: uniform window chart endpoints and `σ̂'` lower bound
  on `[ξ_* - r_s, x_split^{(D)}]`;
* `chart_derivOf`: derivative of `χ̃^{(D)}` on `[1, N_split]`;
* `shift_boundsOf`: uniform shift bound `|τ̂^{(D)} - τ| ≤ C_Ψ / c` and derivative ratio on `x > ξ_*`.

Kept in its own B3 helper module so parallel U11-B2 edits to `UpperA5WindowChart`,
`UpperA5ChartDeriv`, and `UpperA5ShiftBound` do not collide.
-/

@[expose] public section

open Set Filter Topology
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatChart

open UpperDesign OuterStrip UpperE1 UpperE7 UpperE8 FormalResearch.Special
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- The real argument `-(κ σ̂^{(D)})` of the Airy window product over `D : OuterTipDatum`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
noncomputable def windowChartUOf (D : OuterTipDatum) (P : CutoffParams) (c x : ℝ) : ℝ :=
  -(kappaComb * sigmaHatOf D P c x)

/-- General-weight uniform window chart facts over `D : OuterTipDatum`
(`cts:upper-vac`, `ctu:upper-transfer`): fixed left-endpoint gap in the Langer coordinate,
exact Airy nodes at `x_split^{(D)}` and middle sites, and uniform `σ̂' ≥ 1/(4λ)` across the window. -/
theorem window_chart_boundsOf (D : OuterTipDatum) :
    ∃ r : ℝ, 0 < r ∧ r < xiStar ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r →
      ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 →
        ∀ᶠ c : ℝ in atTop,
          let lo := xiStar - rs
          let hi := xsplitOf D P c
          let N := Nsplit P c
          let L := windowChartUOf D P c lo
          0 < lo ∧ xiStar < hi ∧
          2 ≤ N ∧ (P.ν0 * c / 2 ≤ (N : ℝ) ∧ (N : ℝ) ≤ P.ν0 * c) ∧
          10 ≤ |airyZero N| ∧
          10 ≤ L ∧ kappaComb * rs / (8 * lam c) ≤ L ∧
          windowChartUOf D P c hi = airyZero N ∧
          (∀ x ∈ Icc lo hi, HasDerivAt (sigmaHatOf D P c) (deriv (sigmaHatOf D P c) x) x ∧
            1 / (4 * lam c) ≤ deriv (sigmaHatOf D P c) x) ∧
          ContinuousOn (deriv (sigmaHatOf D P c)) (Icc lo hi) ∧
          (∀ n ∈ Finset.Icc 2 N,
            chiTildeOf D P c n ∈ Icc lo hi ∧ windowChartUOf D P c (chiTildeOf D P c n) = airyZero n) := by
  obtain ⟨r, M, hr, hrξ, hM, hτ⟩ := tauHat_lip_unifOf D
  obtain ⟨C, hC, hψ⟩ := UpperE10Disc.psiDeltaOf_zero_uniform D
  refine ⟨r, hr, hrξ, fun rs hrs hrsr P hν => ?_⟩
  obtain ⟨cτ, _, hτc⟩ := hτ P
  obtain ⟨cm, _, hmid⟩ := mid_pointOf D P hν
  obtain ⟨_, Kw, _, hKw, ct, _, htild⟩ := tilde_derivsOf D P hν
  obtain ⟨clam, _, hlam⟩ := lam_le_of_large (ε := kappaComb * rs / 80) (by have := kappaComb_pos; positivity)
  have hk := kappaComb_pos
  have hν0 := P.ν0_pos
  filter_upwards [eventually_ge_atTop cτ, eventually_ge_atTop cm, eventually_ge_atTop ct,
    eventually_ge_atTop (64 / P.ν0), eventually_ge_atTop (8 * C / rs),
    eventually_ge_atTop ((16 * P.Kδ) ^ 2 + 1), eventually_ge_atTop (2 : ℝ),
    Filter.eventually_atTop.mpr ⟨clam, hlam⟩] with c hcτ hcm hct hcν hcψ hcδ hc2 hlamSmall
  let lo := xiStar - rs
  let hi := xsplitOf D P c
  let N := Nsplit P c
  let L := windowChartUOf D P c lo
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
  change tauHatOf D P c hi = lam c * airySite N at hhitau
  obtain ⟨_, _, _, -, -, htildec⟩ := htild c hct
  have hN1r : (1 : ℝ) ≤ N := by linarith only [hNr]
  have hhi1 := (htildec N hN1r (by linarith only [hN1r])).2.1
  change hi ≤ xiStar + 1 at hhi1
  have hsubset : Icc lo hi ⊆ Icc (xiStar - r) (xiStar + 2) :=
    Icc_subset_Icc_left (by linarith only [hrsr]) |>.trans (Icc_subset_Icc_right (by linarith only [hhi1]))
  have hdc := hτc c hcτ
  have hd (x : ℝ) (hx : x ∈ Icc lo hi) :
      HasDerivAt (sigmaHatOf D P c) (deriv (sigmaHatOf D P c) x) x ∧
        1 / (4 * lam c) ≤ deriv (sigmaHatOf D P c) x := by
    obtain ⟨h, hb, -⟩ := hdc x (hsubset hx)
    have hj : HasDerivAt (sigmaHatOf D P c) (deriv (tauHatOf D P c) x / lam c) x :=
      h.hasDerivAt.div_const _
    rw [hj.deriv]
    exact ⟨hj, (div_le_div_of_nonneg_right hb hLam.le).trans_eq' (by ring)⟩
  have hdcCont : ContinuousOn (deriv (sigmaHatOf D P c)) (Icc lo hi) := by
    have hLip : LipschitzOnWith ⟨M, hM.le⟩ (deriv (tauHatOf D P c)) (Icc lo hi) := by
      refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
      rw [Real.dist_eq, Real.dist_eq]
      exact (hdc t (hsubset ht)).2.2 s (hsubset hs)
    rw [continuousOn_congr (fun x _ => show deriv (sigmaHatOf D P c) x = deriv (tauHatOf D P c) x / lam c from
      deriv_div_const _)]
    exact hLip.continuousOn.div_const (lam c)
  have hmono : StrictMonoOn (tauHatOf D P c) (Icc (xiStar - r) (xiStar + 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hdc t ht).1.continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    exact lt_of_lt_of_le (by norm_num) (hdc t (Ioo_subset_Icc_self ht)).2.1
  have hgap : rs / 4 ≤ tauHatOf D P c xiStar - tauHatOf D P c lo := by
    have hsub : Icc lo xiStar ⊆ Icc (xiStar - r) (xiStar + 2) :=
      Icc_subset_Icc (by linarith only [hrsr]) (by linarith)
    obtain ⟨t, ht, hv⟩ := exists_hasDerivAt_eq_slope (tauHatOf D P c) (deriv (tauHatOf D P c)) hloξ
      (fun x hx => (hdc x (hsub hx)).1.continuousAt.continuousWithinAt)
      (fun x hx => (hdc x (hsub (Ioo_subset_Icc_self hx))).1.hasDerivAt)
    have hp := (hdc t (hsub (Ioo_subset_Icc_self ht))).2.1
    rw [hv, le_div_iff₀ (sub_pos.mpr hloξ)] at hp
    dsimp only [lo] at hp
    linarith only [hp]
  have htip : |tauHatOf D P c xiStar| ≤ rs / 8 := by
    have hψ' := hψ (delta P c) (delta_pos P hc1) (delta_lt_quarter P hcδ)
    have hψc : 8 * C ≤ c * rs := (div_le_iff₀ hrs).mp hcψ
    rw [tauHatOf, langerTau_xiStar, zero_add, abs_mul, abs_of_pos (inv_pos.mpr hc0)]
    refine (mul_le_mul_of_nonneg_left hψ' (inv_nonneg.mpr hc0.le)).trans ?_
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hc0]
    nlinarith only [hψc]
  have hneg : rs / 8 ≤ -tauHatOf D P c lo := by linarith only [hgap, (abs_le.mp htip).2]
  have hL : kappaComb * rs / (8 * lam c) ≤ L := by
    have hl := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hneg hLam.le) hk.le
    unfold L windowChartUOf sigmaHatOf
    convert hl using 1 <;> simp only [div_eq_mul_inv, mul_inv] <;> ring
  have hL10 : 10 ≤ L := by
    apply le_trans _ hL
    rw [le_div_iff₀ (by positivity)]
    linarith only [hlamSmall]
  have hnode {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
      windowChartUOf D P c (chiTildeOf D P c n) = airyZero n := by
    have ht := (hmid c hcm n hn hnN).2.1
    unfold windowChartUOf sigmaHatOf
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
  have hle : chiTildeOf D P c n ≤ hi := by
    apply le_of_not_gt
    intro hcon
    have hlt := hmono (show hi ∈ Icc (xiStar - r) (xiStar + 2) from
        ⟨by linarith only [hr, hhi], by linarith only [hhi1]⟩)
      (show chiTildeOf D P c n ∈ Icc (xiStar - r) (xiStar + 2) from
        ⟨by linarith only [hr, hx], by linarith only [hx1]⟩) hcon
    have hw := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlt hLam) hk
    unfold windowChartUOf sigmaHatOf at he heN
    change -(kappaComb * (tauHatOf D P c hi / lam c)) = airyZero N at heN
    linarith only [hw, he, heN, hklt]
  exact ⟨⟨hloξ.le.trans hx.le, hle⟩, he⟩

/-- On `[1, N_split]`, the first taper jet `sj1Of D` simplifies to `λ s_Ai'` (`cts:upper-vac`,
`ctu:upper-transfer`). -/
theorem sj1Of_eq (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) (t1 : ℝ → ℝ)
    {a : ℝ} (ha : 1 ≤ a) (haN : a ≤ (Nsplit P c : ℝ)) :
    sj1Of D P c t1 a = lam c * airySite1 a := by
  have hN : 0 < (Nsplit P c : ℝ) := by linarith only [ha, haN]
  obtain ⟨B, hB, hj⟩ := thetaScale_jet
  obtain ⟨hd, -, -, hone, hzero⟩ := hj _ hN
  have h1 : thS (Nsplit P c : ℝ) a = 1 := hone a haN
  have h2 : thS1 (Nsplit P c : ℝ) a = 0 := by
    rcases haN.lt_or_eq with h | h
    · exact thS1_eq_zero hN (Or.inl h) (hd a).1 hone hzero
    · subst h
      have hw : HasDerivWithinAt (thS (Nsplit P c : ℝ)) (thS1 (Nsplit P c : ℝ) (Nsplit P c : ℝ))
          (Set.Iic (Nsplit P c : ℝ)) (Nsplit P c : ℝ) := (hd _).1.hasDerivWithinAt
      have hc : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Set.Iic (Nsplit P c : ℝ)) (Nsplit P c : ℝ) :=
        (hasDerivAt_const _ _).hasDerivWithinAt
      have hc' : HasDerivWithinAt (thS (Nsplit P c : ℝ)) 0 (Set.Iic (Nsplit P c : ℝ)) (Nsplit P c : ℝ) :=
        hc.congr (fun y hy => hone y hy) (hone _ le_rfl)
      exact (uniqueDiffWithinAt_Iic _).eq_deriv _ hw hc'
  unfold sj1Of
  rw [h1, h2]; ring

/-- General-weight chart derivative `χ̃^{(D)'}(a) = λ s_Ai'(a) / τ̂^{(D)'}(χ̃^{(D)}(a))` on
`1 ≤ a ≤ N_split` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem chart_derivOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      ∃ t1 : ℝ → ℝ, (∀ x : ℝ, xiStar < x → HasDerivAt (tauHatOf D P c) (t1 x) x) ∧
        ∀ a : ℝ, 1 ≤ a → a ≤ (Nsplit P c : ℝ) →
          xiStar < chiTildeOf D P c a ∧ 1 / 2 ≤ t1 (chiTildeOf D P c a) ∧
          HasDerivAt (chiTildeOf D P c) ((t1 (chiTildeOf D P c a))⁻¹ * (lam c * airySite1 a)) a := by
  obtain ⟨B, Kw, hB, hKw, c1, hc1, hv⟩ := tilde_derivsOf D P hν
  refine ⟨c1, hc1, fun c hc => ?_⟩
  have hc0 : 0 < c := by linarith only [hc1, hc]
  obtain ⟨t1, t2, t3, hch, hwin, hmain⟩ := hv c hc
  refine ⟨t1, fun x hx => (hch x hx).1, fun a ha haN => ?_⟩
  have hN0 : (0 : ℝ) ≤ (Nsplit P c : ℝ) := Nat.cast_nonneg _
  obtain ⟨hxl, hxr, -, hd1, -⟩ := hmain a ha (by linarith only [haN, hN0])
  have hKc : 0 < Kw / c := by positivity
  have hx : xiStar < chiTildeOf D P c a := by linarith only [hxl, hKc]
  have ht1 : 1 / 2 ≤ t1 (chiTildeOf D P c a) := (hwin _ hxl hxr).1
  refine ⟨hx, ht1, ?_⟩
  rw [sj1Of_eq D P c t1 ha haN] at hd1
  have hs1 : 0 < airySite1 a := airySite_scaleHyp.pos a ha
  have hla := UpperE7.lam_pos' hc0
  have hne : deriv (chiTildeOf D P c) a ≠ 0 := by
    rw [hd1]
    have : 0 < t1 (chiTildeOf D P c a) := by linarith only [ht1]
    positivity
  have hdiff := differentiableAt_of_deriv_ne_zero hne
  rw [← hd1]
  exact hdiff.hasDerivAt

/-- General-weight uniform shift bound `|τ̂^{(D)}(x) - τ(x)| ≤ C_Ψ / c` and derivative ratio on
`x > ξ_*` over `D : OuterTipDatum` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem shift_boundsOf (D : OuterTipDatum) (P : CutoffParams) :
    ∃ CΨ M c1 : ℝ, 0 < CΨ ∧ 0 < M ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar < x →
      |tauHatOf D P c x - langerTau x| ≤ CΨ / c ∧ DifferentiableAt ℝ langerTau x ∧
        ∀ t1 : ℝ, HasDerivAt (tauHatOf D P c) t1 x →
          ∃ ψ' : ℝ, |ψ'| ≤ M ∧ t1 = deriv langerTau x * (1 + c⁻¹ * ψ') := by
  obtain ⟨CΨ, hCΨ, hΨ⟩ := UpperE1.psiOf_bound D.toOuterStripDatum
  obtain ⟨τ0, M, hτ0, hM, hψ⟩ := UpperE7.psiDeltaOf_d2 D
  refine ⟨CΨ, M, (16 * P.Kδ) ^ 2 + 2, hCΨ, hM, by nlinarith [sq_nonneg (16 * P.Kδ)], fun c hc x hx => ?_⟩
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c := by linarith only [hc]
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ), hc]
  have hc0 : 0 < c := by linarith only [hc1]
  have hxp : 0 < x := xiStar_pos.trans hx
  have hτd : DifferentiableAt ℝ langerTau x :=
    ((contDiffOn_langerTau 1).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hxp)
  have hτ := langerTau_pos_of_gt hx
  have hδ0 := UpperE1.delta_pos P hc1
  have hδ1 := UpperE1.delta_lt_quarter P hcK
  obtain ⟨hψd, -, hψb, -⟩ := hψ _ hδ0 hδ1 (langerTau x) (by linarith only [hτ, hτ0])
  refine ⟨UpperE1.tauHatOf_sub_tau_le D P hc0 hΨ hδ0.le (by linarith only [hδ1]) hx, hτd, fun t1 ht1 =>
    ⟨deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau x), hψb, ?_⟩⟩
  have hd : HasDerivAt (tauHatOf D P c)
      (deriv langerTau x + c⁻¹ * (deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau x) *
        deriv langerTau x)) x := by
    have h1 := hτd.hasDerivAt
    have h2 := (hψd.hasDerivAt).comp x h1
    exact h1.add (h2.const_mul c⁻¹)
  rw [ht1.unique hd]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatChart.window_chart_boundsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_chart_boundsOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatChart.chart_derivOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_derivOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatChart.shift_boundsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shift_boundsOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatChart
