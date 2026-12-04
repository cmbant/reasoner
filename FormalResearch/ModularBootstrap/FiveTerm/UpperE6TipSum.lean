module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipClose

/-!
# FIVE-U package E6, step S2 (the tip sum rule, core form)

`tip_sum_core`: with `f = realLogT x`, for `x ≥ W_t + r_0` and a window `(ξ_*, W_t] ⊆ (ξ_*, ξ_* + 1]` containing
the first site, the tip cell and the sites/curve for `k ≤ K ≤ N_split`, `c ≤ M K`,
`| [f(χ'_1) + 2 ∑_{k=2}^K f(χ̃_k)] - ∫_{(ξ_*,χ^sh_1]} 2 M_c' f - 2 ∫_1^{K+1/2} f(χ^sh_a) da + (3/2) f(ξ_*) - ε_tip(c, x) | ≤ C/c`.

Proof: `f = f(ξ_*) + f'(ξ_*) τ̂ + G` (`gtilde_bounds`); the constants cancel exactly (`1 + 2(K-1) = 3/2 + 2(K - 1/2) - 3/2`);
the `τ̂` part is `tip_linear_moment` and `f'(ξ_*)(-|a_1|λ/κ) = ε_tip` (`tip_f1_eps`); the `G` part is `tip_sites`
plus the tip and first-cell terms, each `O(λ² + c⁻¹)`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1 UpperE2 OuterStrip FormalResearch.Special

lemma quad_le {A q l2 k e : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hl : l2 ≤ k * e) :
    A * (q * l2 + e) ≤ A * (q * k + 1) * e := by
  have h1 : q * l2 ≤ q * (k * e) := mul_le_mul_of_nonneg_left hl hq
  have h2 : A * (q * l2 + e) ≤ A * (q * (k * e) + e) :=
    mul_le_mul_of_nonneg_left (by linarith) hA
  calc A * (q * l2 + e) ≤ A * (q * (k * e) + e) := h2
    _ = _ := by ring

lemma abs6 (a b c d e f : ℝ) :
    |a + b + (c - d - 2 * e + 2 * f)| ≤ |a| + |b| + |c| + |d| + 2 * |e| + 2 * |f| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b, neg_abs_le c,
    le_abs_self c, neg_abs_le d, le_abs_self d, neg_abs_le e, le_abs_self e, neg_abs_le f, le_abs_self f]

/-- **The tip sum rule, core form** (see the module docstring). -/
theorem tip_sum_coreOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) (M : ℝ) (hM : 1 ≤ M) (Dd r0 : ℝ)
    (hDd : 0 ≤ Dd) (hr0 : 0 < r0) : ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ K : ℕ, 2 ≤ K → K ≤ Nsplit P c → c ≤ M * K → ∀ d : ℝ, |d| ≤ 1 / 100 →
    |d| ≤ Dd * c ^ (-(1 / 3) : ℝ) → ∀ x Wt : ℝ, Wt + r0 ≤ x → Wt ≤ xiStar + 1 →
    (∀ t ∈ Icc (1 : ℝ) ((K : ℝ) + 1 / 2), chiShOf D.toOuterStripDatum P c t ≤ Wt) →
    (∀ k ∈ Finset.Icc 2 K, chiTildeOf D P c k ≤ Wt) → chi1Of D P c d ≤ Wt →
    |(realLogT x (chi1Of D P c d) + 2 * ∑ k ∈ Finset.Icc 2 K, realLogT x (chiTildeOf D P c k)) -
        (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * realLogT x y) -
        2 * (∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), realLogT x (chiShOf D.toOuterStripDatum P c a)) +
        3 / 2 * realLogT x xiStar - epsTip c x| ≤ C * c⁻¹ := by
  obtain ⟨F1, F2, hF1, hF2, hfj⟩ := fjet_bounds r0 hr0
  obtain ⟨Bt, hBt, -, hbt⟩ := tau_c2
  obtain ⟨B, c1h, hB, hc1h, hchart⟩ := tauHatOf_tip_chart D P
  obtain ⟨Ca, c1a, hCa, hc1a, hbasic⟩ := tip_basicOf D.toOuterStripDatum P
  obtain ⟨Ct, c1t, hCt, hc1t, htip⟩ := tip_tauhatOf D P
  obtain ⟨Ks, c1s, hKs, hc1s, hsites⟩ := tip_sitesOf D P hν
  obtain ⟨Cl, c1l, hCl, hc1l, hlin⟩ := tip_linear_momentOf D P hν M hM
  obtain ⟨Q, c1q, hQ, hc1q, hclose⟩ := chi1Of_close D P
  obtain ⟨K0, hK0, c1z, hc1z, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  obtain ⟨c1c, hc1c, hcal⟩ := chiShOf_calculus D.toOuterStripDatum P
  obtain ⟨Cs, c1u, hCs, hc1u, hcur⟩ := tauHatOf_curve_int D P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  set Bg : ℝ := B + Bt with hBg
  have hBg0 : 0 ≤ Bg := by positivity
  set A : ℝ := F2 + F1 * Bg with hAdef
  have hA : 0 ≤ A := by positivity
  set k43 : ℝ := kTip ^ (-(4 / 3) : ℝ) with hk43
  set k23 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk23
  have hk43p : 0 ≤ k43 := (Real.rpow_pos_of_pos hk _).le
  have hk23p : 0 ≤ k23 := (Real.rpow_pos_of_pos hk _).le
  refine ⟨F1 * Dd * k23 + F1 * Cl + A * (Q ^ 2 * k43 + 1) + Ca * (A * (25 / 4 * k43 + 1)) +
      A * (16 * k43 + 1) + 2 * (A * Ks),
    max (max (max (max c1h c1a) (max c1t c1s)) (max (max c1l c1q) (max c1z c1c))) (max c1u (6 / kTip)),
    by positivity, ?_, fun c hc K hK2 hKN hKc d hd hdD x Wt hxW hWt1 hWsh hWti hs1W => ?_⟩
  · exact le_trans hc1h (le_max_left _ _ |>.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hch, hca⟩, ⟨hct, hcs⟩⟩, ⟨⟨hcl, hcq⟩, ⟨hcz, hcc⟩⟩⟩, ⟨hcu, hc6⟩⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1h hch
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hkc6 : 6 ≤ kTip * c := by rw [div_le_iff₀ hk] at hc6; linarith
  have he0 : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  obtain ⟨T1, T2, hch'⟩ := hchart c hch
  obtain ⟨hYlt, hYr, hYr1, hMY, hint1, hmass, habsY⟩ := hbasic c hca
  have hK2r : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hYW : chiShOf D.toOuterStripDatum P c 1 ≤ Wt := hWsh 1 ⟨le_rfl, by linarith⟩
  have hξW : xiStar ≤ Wt := hYlt.le.trans hYW
  obtain ⟨hs1lt, hs1r⟩ := hclose c hcq d hd
  obtain ⟨hjet, hjet'⟩ := hfj x Wt hξW hxW
  have hxx : xiStar < x := by linarith
  have hτh : ∀ y ∈ Ioc xiStar Wt, HasDerivAt (tauHatOf D P c) (T1 y) y ∧ HasDerivAt T1 (T2 y) y ∧
      |T1 y - 1| ≤ Bg * ((y - xiStar) + c⁻¹) ∧ |T2 y| ≤ Bg ∧ |tauHatOf D P c y - langerTau y| ≤ Bg * c⁻¹ := by
    intro y hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := hch' y hy.1 (by linarith [hy.2])
    have hy0 : 0 ≤ (y - xiStar) + c⁻¹ := by linarith [hy.1]
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right (by linarith) hy0), h4.trans (by linarith),
      h5.trans (mul_le_mul_of_nonneg_right (by linarith) he0)⟩
  have hτ : ∀ y ∈ Ioc xiStar Wt, |langerTau y - (y - xiStar)| ≤ Bg * (y - xiStar) ^ 2 := fun y hy =>
    ((hbt y hy.1.le (by linarith [hy.2])).2.2.2).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  obtain ⟨G, G1, G2, hGeq, hG⟩ := gtilde_bounds (f := fun t => realLogT x t) (f1 := realLogTDeriv x)
    (f2 := realLogTSecond x) (τh := tauHatOf D P c) (T1 := T1) (T2 := T2) (τ := langerTau) (W := Wt)
    (B := Bg) (F1 := F1) (F2 := F2) (e := c⁻¹)
    (fun y hy => ⟨(hjet y hy).1, (hjet y hy).2.1⟩) (fun y hy => (hjet y hy).2.2) hjet' hτh hτ hBg0 he0
  have hfdec : ∀ y, realLogT x y = realLogT x xiStar + realLogTDeriv x xiStar * tauHatOf D P c y + G y :=
    fun y => hGeq y
  have hGc : ContinuousOn G (Ioc xiStar Wt) := fun y hy => (hG y hy).1.continuousAt.continuousWithinAt
  have hGabs : ∀ y ∈ Ioc xiStar Wt, |G y| ≤ A * ((y - xiStar) ^ 2 + c⁻¹) := fun y hy => (hG y hy).2.2.2.2
  -- the sites
  have hsit := hsites c hcs K hKN G G1 G2 A Wt hA (fun t ht => hWsh t ⟨by linarith [ht.1], ht.2⟩) hWti
    (fun y hy => ⟨(hG y hy).1, (hG y hy).2.1, (hG y hy).2.2.1, (hG y hy).2.2.2.1⟩)
  -- ranges
  have hKr : (K : ℝ) ≤ P.ν0 * c := by
    have h1 : (K : ℝ) ≤ (Nsplit P c : ℝ) := by exact_mod_cast hKN
    have h2 : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    linarith
  have hν10 : P.ν0 * c ≤ kTip * c / 10 := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    linarith
  have hb1 : (1 : ℝ) ≤ (K : ℝ) + 1 / 2 := by linarith
  have hbc : (K : ℝ) + 1 / 2 ≤ kTip / 4 * c := by nlinarith only [hKr, hν10, hkc6, hk, hc0]
  have hχc : ContinuousOn (chiShOf D.toOuterStripDatum P c) (Icc 1 ((K : ℝ) + 1 / 2)) := fun a ha =>
    (((hcal c hcc).1 a (by linarith [ha.1])).1).continuousAt.continuousWithinAt
  have hmaps : ∀ a ∈ Icc (1 : ℝ) ((K : ℝ) + 1 / 2), chiShOf D.toOuterStripDatum P c a ∈ Ioc xiStar Wt := fun a ha =>
    ⟨(chiShOf_spec D.toOuterStripDatum P hc0 ha.1).1, hWsh a ha⟩
  have hGχc : ContinuousOn (fun a => G (chiShOf D.toOuterStripDatum P c a)) (Icc 1 ((K : ℝ) + 1 / 2)) := hGc.comp hχc hmaps
  have hGII : ∀ u v : ℝ, u ∈ Icc (1 : ℝ) ((K : ℝ) + 1 / 2) → v ∈ Icc (1 : ℝ) ((K : ℝ) + 1 / 2) →
      IntervalIntegrable (fun a => G (chiShOf D.toOuterStripDatum P c a)) volume u v := fun u v hu hv =>
    (hGχc.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hb1m : (1 : ℝ) ∈ Icc (1 : ℝ) ((K : ℝ) + 1 / 2) := ⟨le_rfl, hb1⟩
  have h32m : (3 / 2 : ℝ) ∈ Icc (1 : ℝ) ((K : ℝ) + 1 / 2) := ⟨by norm_num, by linarith⟩
  have hbm : ((K : ℝ) + 1 / 2) ∈ Icc (1 : ℝ) ((K : ℝ) + 1 / 2) := ⟨hb1, le_rfl⟩
  have hsplitG : ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), G (chiShOf D.toOuterStripDatum P c a) =
      (∫ a in (1 : ℝ)..(3 / 2 : ℝ), G (chiShOf D.toOuterStripDatum P c a)) +
        ∑ k ∈ Finset.Icc 2 K, ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), G (chiShOf D.toOuterStripDatum P c t) := by
    rw [← integral_cells hGχc K (by omega) le_rfl,
      intervalIntegral.integral_add_adjacent_intervals (hGII _ _ hb1m h32m) (hGII _ _ h32m hbm)]
  -- the tau-hat integrals
  obtain ⟨hτcI, -⟩ := hcur c hcu ((K : ℝ) + 1 / 2) hb1 hbc
  obtain ⟨hτint, -⟩ := htip c hct
  have hlam2 : lam c ^ 2 ≤ k43 * c⁻¹ := lam_sq_le hc1
  -- the G terms
  have hbG : ∀ y ∈ Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), |G y| ≤ A * (25 / 4 * lam c ^ 2 + c⁻¹) := by
    intro y hy
    have h1 := hGabs y ⟨hy.1, hy.2.trans hYW⟩
    have h2 : (y - xiStar) ^ 2 ≤ 25 / 4 * lam c ^ 2 := by
      have h3 : y - xiStar ≤ 5 / 2 * lam c := by linarith [hy.2]
      have h4 : 0 ≤ y - xiStar := by linarith [hy.1]
      nlinarith only [h3, h4]
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hA)
  have hGintY : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * G y) (Ioc xiStar (chiShOf D.toOuterStripDatum P c 1)) :=
    Integrable.mul_bdd (c := A * (25 / 4 * lam c ^ 2 + c⁻¹)) hint1
      ((hGc.mono (Ioc_subset_Ioc_right hYW)).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => by
        rw [Real.norm_eq_abs]; exact hbG y hy))
  have hIG : |∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * G y| ≤
      Ca * (A * (25 / 4 * k43 + 1) * c⁻¹) := by
    have hAg : 0 ≤ A * (25 / 4 * lam c ^ 2 + c⁻¹) := by positivity
    have h1 := norm_integral_le_of_norm_le (μ := volume.restrict (Ioc xiStar (chiShOf D.toOuterStripDatum P c 1)))
      (f := fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * G y)
      (g := fun y => |2 * deriv (McOf D.toOuterStripDatum P c) y| * (A * (25 / 4 * lam c ^ 2 + c⁻¹)))
      (hint1.abs.mul_const _)
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hbG y hy) (abs_nonneg _)))
    rw [Real.norm_eq_abs, integral_mul_const] at h1
    refine h1.trans ?_
    calc (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), |2 * deriv (McOf D.toOuterStripDatum P c) y|) * (A * (25 / 4 * lam c ^ 2 + c⁻¹))
        ≤ Ca * (A * (25 / 4 * lam c ^ 2 + c⁻¹)) := mul_le_mul_of_nonneg_right habsY hAg
      _ ≤ _ := mul_le_mul_of_nonneg_left (quad_le hA (by norm_num) hlam2) hCa
  have hGs1 : |G (chi1Of D P c d)| ≤ A * (Q ^ 2 * k43 + 1) * c⁻¹ := by
    have h1 := hGabs (chi1Of D P c d) ⟨hs1lt, hs1W⟩
    have h2 : (chi1Of D P c d - xiStar) ^ 2 ≤ Q ^ 2 * lam c ^ 2 := by
      have h4 : 0 ≤ chi1Of D P c d - xiStar := by linarith
      calc (chi1Of D P c d - xiStar) ^ 2 ≤ (Q * lam c) ^ 2 := pow_le_pow_left₀ h4 hs1r 2
        _ = _ := by ring
    exact (h1.trans (mul_le_mul_of_nonneg_left (by linarith) hA)).trans
      (quad_le hA (sq_nonneg Q) hlam2)
  have hJ1 : |∫ a in (1 : ℝ)..(3 / 2 : ℝ), G (chiShOf D.toOuterStripDatum P c a)| ≤ A * (16 * k43 + 1) * c⁻¹ / 2 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 3 / 2)
      (f := fun a => G (chiShOf D.toOuterStripDatum P c a)) (C := A * (16 * lam c ^ 2 + c⁻¹)) (fun a ha => by
        rw [uIoc_of_le (by norm_num)] at ha
        have ham : a ∈ Icc (1 : ℝ) ((K : ℝ) + 1 / 2) := ⟨ha.1.le, by linarith [ha.2]⟩
        have h3 := hGabs _ (hmaps a ham)
        have h4 : chiShOf D.toOuterStripDatum P c a - xiStar ≤ 5 / 2 * (lam c * a ^ (2 / 3 : ℝ)) :=
          (hsz c hcz a ha.1.le (by nlinarith only [ha.2, hkc6, hk, hc0])).2.2.1
        have h5 : a ^ (2 / 3 : ℝ) ≤ 3 / 2 := by
          calc a ^ (2 / 3 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 / 3 : ℝ) :=
                Real.rpow_le_rpow (by linarith [ha.1]) ha.2 (by norm_num)
            _ ≤ (3 / 2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 / 2 := Real.rpow_one _
        have h6 : chiShOf D.toOuterStripDatum P c a - xiStar ≤ 4 * lam c := by nlinarith only [h4, h5, hlam0]
        have h7 : 0 ≤ chiShOf D.toOuterStripDatum P c a - xiStar := by linarith [(hmaps a ham).1]
        have h8 : (chiShOf D.toOuterStripDatum P c a - xiStar) ^ 2 ≤ 16 * lam c ^ 2 := by nlinarith only [h6, h7]
        rw [Real.norm_eq_abs]
        exact h3.trans (mul_le_mul_of_nonneg_left (by linarith) hA))
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [show |(3 / 2 : ℝ) - 1| = 1 / 2 by norm_num [abs_of_pos]]
    have := quad_le hA (by norm_num : (0 : ℝ) ≤ 16) hlam2
    nlinarith only [this]
  have hSsum : |∑ k ∈ Finset.Icc 2 K, (G (chiTildeOf D P c k) -
      ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), G (chiShOf D.toOuterStripDatum P c t))| ≤ A * Ks * c⁻¹ := hsit
  -- decomposition of the integrals and sums
  set c0 : ℝ := realLogT x xiStar with hc0def
  set c1' : ℝ := realLogTDeriv x xiStar with hc1def
  have hIf : ∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * realLogT x y =
      c0 * (3 / 2) + c1' * (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * tauHatOf D P c y) +
        ∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * G y := by
    have hfun : (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * realLogT x y) = fun y =>
        c0 * (2 * deriv (McOf D.toOuterStripDatum P c) y) + c1' * (2 * deriv (McOf D.toOuterStripDatum P c) y * tauHatOf D P c y) +
          2 * deriv (McOf D.toOuterStripDatum P c) y * G y := by
      funext y; rw [hfdec y]; ring
    have h1 : IntegrableOn (fun y => c0 * (2 * deriv (McOf D.toOuterStripDatum P c) y) +
        c1' * (2 * deriv (McOf D.toOuterStripDatum P c) y * tauHatOf D P c y)) (Ioc xiStar (chiShOf D.toOuterStripDatum P c 1)) :=
      (hint1.const_mul c0).add (hτint.const_mul c1')
    rw [hfun, integral_add h1 hGintY, integral_add (hint1.const_mul c0) (hτint.const_mul c1'),
      integral_const_mul c0, integral_const_mul c1', hmass]
  have hJf : ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), realLogT x (chiShOf D.toOuterStripDatum P c a) =
      c0 * ((K : ℝ) - 1 / 2) + c1' * (∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), tauHatOf D P c (chiShOf D.toOuterStripDatum P c a)) +
        ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), G (chiShOf D.toOuterStripDatum P c a) := by
    have hfun : (fun a => realLogT x (chiShOf D.toOuterStripDatum P c a)) = fun a =>
        c0 + c1' * tauHatOf D P c (chiShOf D.toOuterStripDatum P c a) + G (chiShOf D.toOuterStripDatum P c a) := by
      funext a; exact hfdec _
    have hGfull : IntervalIntegrable (fun a => G (chiShOf D.toOuterStripDatum P c a)) volume 1 ((K : ℝ) + 1 / 2) :=
      hGII _ _ hb1m hbm
    rw [hfun, intervalIntegral.integral_add (intervalIntegrable_const.add (hτcI.const_mul c1')) hGfull,
      intervalIntegral.integral_add intervalIntegrable_const (hτcI.const_mul c1'),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul]
    ring
  have hcard : ((Finset.Icc 2 K).card : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.card_Icc, show K + 1 - 2 = K - 1 by omega, Nat.cast_sub (by omega)]
    simp
  have hsumf : ∑ k ∈ Finset.Icc 2 K, realLogT x (chiTildeOf D P c k) =
      ((K : ℝ) - 1) * c0 + c1' * ∑ k ∈ Finset.Icc 2 K, tauHatOf D P c (chiTildeOf D P c k) +
        ∑ k ∈ Finset.Icc 2 K, G (chiTildeOf D P c k) := by
    have h0 : ∑ k ∈ Finset.Icc 2 K, realLogT x (chiTildeOf D P c k) =
        ∑ k ∈ Finset.Icc 2 K, (c0 + c1' * tauHatOf D P c (chiTildeOf D P c k) + G (chiTildeOf D P c k)) :=
      Finset.sum_congr rfl (fun k _ => hfdec _)
    rw [h0, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
      nsmul_eq_mul, hcard]
  have hsumd : ∑ k ∈ Finset.Icc 2 K, (G (chiTildeOf D P c k) -
      ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), G (chiShOf D.toOuterStripDatum P c t)) =
      ∑ k ∈ Finset.Icc 2 K, G (chiTildeOf D P c k) -
        ∑ k ∈ Finset.Icc 2 K, ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), G (chiShOf D.toOuterStripDatum P c t) :=
    Finset.sum_sub_distrib _ _
  have heps := tip_f1_eps hc0 hxx
  have hlin' := hlin c hcl K hK2 hKN hKc d hd
  have hS : (realLogT x (chi1Of D P c d) + 2 * ∑ k ∈ Finset.Icc 2 K, realLogT x (chiTildeOf D P c k)) -
        (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * realLogT x y) -
        2 * (∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), realLogT x (chiShOf D.toOuterStripDatum P c a)) +
        3 / 2 * realLogT x xiStar - epsTip c x =
      c1' * ((tauHatOf D P c (chi1Of D P c d) + 2 * ∑ k ∈ Finset.Icc 2 K, tauHatOf D P c (chiTildeOf D P c k) -
          (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * tauHatOf D P c y) -
          2 * ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), tauHatOf D P c (chiShOf D.toOuterStripDatum P c a)) -
        (-(lam c * |airyZero 1| / kappaComb) + lam c * d / kappaComb)) +
      c1' * (lam c * d / kappaComb) +
      (G (chi1Of D P c d) - (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * G y) -
        2 * (∫ a in (1 : ℝ)..(3 / 2 : ℝ), G (chiShOf D.toOuterStripDatum P c a)) +
        2 * ∑ k ∈ Finset.Icc 2 K, (G (chiTildeOf D P c k) -
          ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), G (chiShOf D.toOuterStripDatum P c t))) := by
    rw [hfdec (chi1Of D P c d), hsumf, hIf, hJf, hsplitG, hsumd]
    linear_combination heps
  rw [hS]
  refine (abs6 _ _ _ _ _ _).trans ?_
  have hκ := kappaComb_bounds
  have e1 : |c1' * ((tauHatOf D P c (chi1Of D P c d) + 2 * ∑ k ∈ Finset.Icc 2 K, tauHatOf D P c (chiTildeOf D P c k) -
          (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * tauHatOf D P c y) -
          2 * ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), tauHatOf D P c (chiShOf D.toOuterStripDatum P c a)) -
        (-(lam c * |airyZero 1| / kappaComb) + lam c * d / kappaComb))| ≤ F1 * (Cl * c⁻¹) := by
    rw [abs_mul]; exact mul_le_mul hjet' hlin' (abs_nonneg _) hF1
  have e2 : |c1' * (lam c * d / kappaComb)| ≤ F1 * (Dd * k23 * c⁻¹) := by
    have h1 : |lam c * d / kappaComb| ≤ lam c * |d| := by
      rw [abs_div, abs_mul, abs_of_pos hlam0, abs_of_pos kappaComb_pos]
      exact div_le_self (by positivity) (by linarith [hκ.1])
    have h2 : lam c * |d| ≤ Dd * k23 * c⁻¹ := by
      have := lam_mul_cm13 hc0
      calc lam c * |d| ≤ lam c * (Dd * c ^ (-(1 / 3) : ℝ)) := mul_le_mul_of_nonneg_left hdD hlam0.le
        _ = Dd * (lam c * c ^ (-(1 / 3) : ℝ)) := by ring
        _ = Dd * k23 * c⁻¹ := by rw [this]; ring
    rw [abs_mul]
    exact mul_le_mul hjet' (h1.trans h2) (abs_nonneg _) hF1
  have e5 : 2 * |∫ a in (1 : ℝ)..(3 / 2 : ℝ), G (chiShOf D.toOuterStripDatum P c a)| ≤ A * (16 * k43 + 1) * c⁻¹ := by
    linarith only [hJ1]
  have e6 : 2 * |∑ k ∈ Finset.Icc 2 K, (G (chiTildeOf D P c k) -
      ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), G (chiShOf D.toOuterStripDatum P c t))| ≤ 2 * (A * Ks * c⁻¹) := by
    linarith only [hSsum]
  calc _ ≤ F1 * (Cl * c⁻¹) + F1 * (Dd * k23 * c⁻¹) + A * (Q ^ 2 * k43 + 1) * c⁻¹ +
        Ca * (A * (25 / 4 * k43 + 1) * c⁻¹) + A * (16 * k43 + 1) * c⁻¹ + 2 * (A * Ks * c⁻¹) := by
        linarith only [e1, e2, hGs1, hIG, e5, e6]
    _ = _ := by ring

/-- **The tip sum rule, core form** (Virasoro specialisation). -/
theorem tip_sum_core (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) (M : ℝ) (hM : 1 ≤ M) (Dd r0 : ℝ)
    (hDd : 0 ≤ Dd) (hr0 : 0 < r0) : ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ K : ℕ, 2 ≤ K → K ≤ Nsplit P c → c ≤ M * K → ∀ d : ℝ, |d| ≤ 1 / 100 →
    |d| ≤ Dd * c ^ (-(1 / 3) : ℝ) → ∀ x Wt : ℝ, Wt + r0 ≤ x → Wt ≤ xiStar + 1 →
    (∀ t ∈ Icc (1 : ℝ) ((K : ℝ) + 1 / 2), chiSh P c t ≤ Wt) →
    (∀ k ∈ Finset.Icc 2 K, chiTilde P c k ≤ Wt) → chi1 P c d ≤ Wt →
    |(realLogT x (chi1 P c d) + 2 * ∑ k ∈ Finset.Icc 2 K, realLogT x (chiTilde P c k)) -
        (∫ y in Ioc xiStar (chiSh P c 1), 2 * deriv (Mc P c) y * realLogT x y) -
        2 * (∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), realLogT x (chiSh P c a)) +
        3 / 2 * realLogT x xiStar - epsTip c x| ≤ C * c⁻¹ := by
  obtain ⟨C, c1, hC, hc1, h⟩ := tip_sum_coreOf virasoroOuterTipDatum P hν M hM Dd r0 hDd hr0
  refine ⟨C, c1, hC, hc1, fun c hc K hK2 hKN hKc d hd hdD x Wt hxW hWt1 hWsh hWti hs1W => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  have h1 := h c hc K hK2 hKN hKc d hd hdD x Wt hxW hWt1 hWsh
    (by simpa only [hfun] using hWti) (by rwa [chi1Of_virasoro])
  rw [chi1Of_virasoro, hfun] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tip_sum_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_sum_core

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
