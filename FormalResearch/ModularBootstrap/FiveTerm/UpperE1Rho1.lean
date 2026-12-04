module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1RhoAlg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1SSize

/-!
# FIVE-U package E1, the `j = 1` site error `(λ Φ_a' - (τ̂ ∘ χ^sh)'(a))` (Lemma C11 (1), `cts:sh-site-err`)

Differentiating the exact identity `σ̂(χ^sh_a)³ = (n + w)³/n` (`sigmaHat_cube`) in `a` gives
`3σ² σ' = g'(x) X'`, and with `M_c(x) = a - 1/4` (`n + 3w/2 = a - 1/4`) one finds `3σ²σ' - 2(a-1/4) = E` with
`|E| ≤ C ε/a` (`alg_rho1_bound`), hence `|σ' - Φ'| ≤ C c^{-2/3} a^{-5/3}` (`rho1_error`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- Differentiating `σ̂(χ^sh_a)³ = g(χ^sh_a)`: `3σ² σ' = g'(x) X'`. -/
lemma sigma_cube_derivOf (D : OuterTipDatum) (P : CutoffParams) {c a t : ℝ} (hc : 0 < c) (ha : 3 / 4 < a)
    (hX : HasDerivAt (chiShOf D.toOuterStripDatum P c) (xj1Of D.toOuterStripDatum P c a) a) (hlt : xiStar < chiShOf D.toOuterStripDatum P c a)
    (hT : HasDerivAt (tauHatOf D P c) t (chiShOf D.toOuterStripDatum P c a)) :
    3 * (tauHatOf D P c (chiShOf D.toOuterStripDatum P c a) / lam c) ^ 2 * (t * xj1Of D.toOuterStripDatum P c a / lam c) =
      (3 * (c * cumulN (chiShOf D.toOuterStripDatum P c a) + D.dphi (delta P c) (chiShOf D.toOuterStripDatum P c a) / (3 * π)) ^ 2 *
          (c * (rhoU (chiShOf D.toOuterStripDatum P c a) / 2) + deriv (D.dphi (delta P c)) (chiShOf D.toOuterStripDatum P c a) / (3 * π)) /
            (c * cumulN (chiShOf D.toOuterStripDatum P c a)) -
        (c * cumulN (chiShOf D.toOuterStripDatum P c a) + D.dphi (delta P c) (chiShOf D.toOuterStripDatum P c a) / (3 * π)) ^ 3 *
          (c * (rhoU (chiShOf D.toOuterStripDatum P c a) / 2)) / (c * cumulN (chiShOf D.toOuterStripDatum P c a)) ^ 2) * xj1Of D.toOuterStripDatum P c a := by
  have hpi := Real.pi_pos
  set x := chiShOf D.toOuterStripDatum P c a with hx
  have hn0 : 0 < c * cumulN x := mul_pos hc (cumulN_pos hlt)
  have hn : HasDerivAt (fun y => c * cumulN y) (c * (rhoU x / 2)) x := (hasDerivAt_cumulN hlt).const_mul c
  have hw : HasDerivAt (fun y => D.dphi (delta P c) y / (3 * π)) (deriv (D.dphi (delta P c)) x / (3 * π)) x :=
    (hasDerivAt_dphiOf D.toOuterStripDatum (δ := delta P c) hlt).div_const (3 * π)
  have hg : HasDerivAt (fun y => (c * cumulN y + D.dphi (delta P c) y / (3 * π)) ^ 3 / (c * cumulN y)) _ x :=
    ((hn.add hw).pow 3).div hn hn0.ne'
  have h2 := hg.comp a hX
  have hl : lam c ≠ 0 := by unfold lam lambdaComb; have := kTip_pos; positivity
  have h1 := ((hT.comp a hX).div_const (lam c)).pow 3
  have heq : (fun a' => (tauHatOf D P c (chiShOf D.toOuterStripDatum P c a') / lam c) ^ 3) =ᶠ[𝓝 a]
      (fun y => (c * cumulN y + D.dphi (delta P c) y / (3 * π)) ^ 3 / (c * cumulN y)) ∘ chiShOf D.toOuterStripDatum P c := by
    filter_upwards [Ioi_mem_nhds ha] with y hy
    obtain ⟨hlty, -, -⟩ := chiShOf_spec_half D.toOuterStripDatum P (a := y) hc (by have : (3 / 4 : ℝ) < y := hy; linarith)
    have := sigmaHatOf_cube D P hc hlty
    unfold sigmaHatOf at this
    simpa using this
  have h3 := (h1.congr_of_eventuallyEq heq.symm).unique h2
  simp only [Nat.cast_ofNat, Function.comp_apply, Pi.add_apply] at h3
  norm_num at h3
  refine h3.trans ?_
  congr 1
  field_simp

lemma sigma_cube_deriv (P : CutoffParams) {c a t : ℝ} (hc : 0 < c) (ha : 3 / 4 < a)
    (hX : HasDerivAt (chiSh P c) (xj1 P c a) a) (hlt : xiStar < chiSh P c a)
    (hT : HasDerivAt (tauHat P c) t (chiSh P c a)) :
    3 * (tauHat P c (chiSh P c a) / lam c) ^ 2 * (t * xj1 P c a / lam c) =
      (3 * (c * cumulN (chiSh P c a) + dphi (delta P c) (chiSh P c a) / (3 * π)) ^ 2 *
          (c * (rhoU (chiSh P c a) / 2) + deriv (dphi (delta P c)) (chiSh P c a) / (3 * π)) /
            (c * cumulN (chiSh P c a)) -
        (c * cumulN (chiSh P c a) + dphi (delta P c) (chiSh P c a) / (3 * π)) ^ 3 *
          (c * (rhoU (chiSh P c a) / 2)) / (c * cumulN (chiSh P c a)) ^ 2) * xj1 P c a := by
  have hT' : HasDerivAt (tauHatOf virasoroOuterTipDatum P c) t (chiSh P c a) :=
    hT.congr_of_eventuallyEq ((show ∀ᶠ y in 𝓝 (chiSh P c a), xiStar < y from Ioi_mem_nhds hlt).mono
      fun _ hy => tauHatOf_virasoro P c hy.le)
  have := sigma_cube_derivOf virasoroOuterTipDatum P hc ha hX hlt hT'
  rw [← tauHatOf_virasoro P c hlt.le]
  exact this

lemma airySitePhi1_mul_sq {a : ℝ} (ha : 1 / 4 < a) :
    airySitePhi1 a * airySitePhi a ^ 2 = 2 / 3 * (a - 1 / 4) := by
  unfold airySitePhi1 airySitePhi
  have hA : 0 < a - 1 / 4 := by linarith
  have h1 : ((a - 1 / 4) ^ (2 / 3 : ℝ)) ^ 2 = (a - 1 / 4) ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]; norm_num
  rw [h1, mul_assoc, ← Real.rpow_add hA]
  norm_num

lemma airySitePhi_ge_half {a : ℝ} (ha : 1 ≤ a) : a ^ (2 / 3 : ℝ) / 2 ≤ airySitePhi a := by
  have ha0 : 0 < a := by linarith
  have hΦ0 : 0 < airySitePhi a := by
    unfold airySitePhi; exact Real.rpow_pos_of_pos (by linarith) _
  have h3 : airySitePhi a ^ 3 = (a - 1 / 4) ^ 2 := airySitePhi_cube (by linarith)
  have hp3 : (a ^ (2 / 3 : ℝ)) ^ 3 = a ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
  have : (a ^ (2 / 3 : ℝ) / 2) ^ 3 ≤ airySitePhi a ^ 3 := by
    rw [div_pow, hp3, h3]
    nlinarith only [ha]
  exact (pow_le_pow_iff_left₀ (by positivity) hΦ0.le (by norm_num)).mp this


/-- The bound `|3σ²σ' - 2(a - 1/4)| ≤ C ε/a` at a point `x` with `M_c(x) = a - 1/4`, in terms of `x` only. -/
lemma E_boundOf (D : OuterTipDatum) (P : CutoffParams) {K : ℝ} (hK : 1 ≤ K) : ∃ Ce : ℝ, 0 ≤ Ce ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a x t X1 : ℝ, 1 ≤ a → 0 < epsA c a → xiStar < x → x - xiStar ≤ 1 → x - xiStar ≤ 5 / 2 * epsA c a →
      McOf D.toOuterStripDatum P c x = a - 1 / 4 → (a - 1 / 4) / 2 ≤ c * cumulN x → 0 < X1 → X1 = (deriv (McOf D.toOuterStripDatum P c) x)⁻¹ →
      a * X1 ≤ K * epsA c a →
      3 * (tauHatOf D P c x / lam c) ^ 2 * (t * X1 / lam c) =
        (3 * (c * cumulN x + D.dphi (delta P c) x / (3 * π)) ^ 2 *
            (c * (rhoU x / 2) + deriv (D.dphi (delta P c)) x / (3 * π)) / (c * cumulN x) -
          (c * cumulN x + D.dphi (delta P c) x / (3 * π)) ^ 3 * (c * (rhoU x / 2)) / (c * cumulN x) ^ 2) * X1 →
      |3 * (tauHatOf D P c x / lam c) ^ 2 * (t * X1 / lam c) - 2 * (a - 1 / 4)| ≤ Ce * (epsA c a / a) := by
  obtain ⟨C0, hC0, hd0⟩ := dphiOf_abs_le_all D.toOuterStripDatum
  obtain ⟨C1, hC1, hd1⟩ := dphiOf_abs_le_sqrt D.toOuterStripDatum
  obtain ⟨C4, hC4, hd4⟩ := outerS4aOf D.toOuterStripDatum
  have hpi := Real.pi_pos
  have hCw0' : 0 ≤ C0 / (3 * π) := by positivity
  have hCw2' : 0 ≤ C1 ^ 2 * (5 / 2) / (9 * π ^ 2) := by positivity
  have hK0 : 0 ≤ K := by linarith
  refine ⟨(64 / 9 * (C0 / (3 * π)) * (C1 ^ 2 * (5 / 2) / (9 * π ^ 2))) +
      3 / 2 * (1 + 8 / 3 * (C0 / (3 * π))) ^ 2 * (C1 * C4 / (9 * π ^ 2)) * K, by positivity,
    (16 * P.Kδ) ^ 2 + 1, ?_, fun c hcK a x t X1 ha hε0 hlt hr1 hrε hMc hNlo hX1pos hX1M hX1c hcube => ?_⟩
  · have := P.Kδ_pos; nlinarith [sq_nonneg (16 * P.Kδ)]
  have hKd := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hcK
  have hr0 : 0 < x - xiStar := sub_pos.mpr hlt
  have hn0 : 0 < c * cumulN x := mul_pos hc0 (cumulN_pos hlt)
  have hM1 : deriv (McOf D.toOuterStripDatum P c) x = c * (rhoU x / 2) + 3 / 2 * (deriv (D.dphi (delta P c)) x / (3 * π)) := by
    rw [deriv_McOf D.toOuterStripDatum P c hlt]; field_simp
  have hX1 : (c * (rhoU x / 2) + 3 / 2 * (deriv (D.dphi (delta P c)) x / (3 * π))) * X1 = 1 := by
    rw [← hM1, hX1M]
    exact mul_inv_cancel₀ (by
      intro h0
      rw [h0, inv_zero] at hX1M
      linarith)
  have hAn : c * cumulN x + 3 / 2 * (D.dphi (delta P c) x / (3 * π)) = a - 1 / 4 := by
    have h1 : c * cumulN x + D.dphi (delta P c) x / (2 * π) = a - 1 / 4 := hMc
    have h2 : 3 / 2 * (D.dphi (delta P c) x / (3 * π)) = D.dphi (delta P c) x / (2 * π) := by field_simp
    rw [h2]; exact h1
  have hdp : |D.dphi (delta P c) x| ≤ C1 * √(x - xiStar) := hd1 (delta P c) x hδ0.le (by linarith) hlt
  have hdp0 : |D.dphi (delta P c) x| ≤ C0 := hd0 (delta P c) x hlt.le
  have hsr : 0 < √(x - xiStar) := Real.sqrt_pos.mpr hr0
  have hssr : √(x - xiStar) * √(x - xiStar) = x - xiStar := Real.mul_self_sqrt hr0.le
  have hw0 : |D.dphi (delta P c) x / (3 * π)| ≤ C0 / (3 * π) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * π)]
    exact div_le_div_of_nonneg_right hdp0 (by positivity)
  have hw2 : (D.dphi (delta P c) x / (3 * π)) ^ 2 ≤ C1 ^ 2 * (5 / 2) / (9 * π ^ 2) * epsA c a := by
    have h1 : D.dphi (delta P c) x ^ 2 ≤ C1 ^ 2 * (x - xiStar) := by
      rw [← sq_abs]
      calc |D.dphi (delta P c) x| ^ 2 ≤ (C1 * √(x - xiStar)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdp 2
        _ = C1 ^ 2 * (√(x - xiStar) * √(x - xiStar)) := by ring
        _ = C1 ^ 2 * (x - xiStar) := by rw [hssr]
    have h2 : (D.dphi (delta P c) x / (3 * π)) ^ 2 = D.dphi (delta P c) x ^ 2 / (9 * π ^ 2) := by field_simp; ring
    rw [h2, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith only [h1, hrε, sq_nonneg C1]
  have hv0 : |deriv (D.dphi (delta P c)) x| ≤ C4 / √(x - xiStar) := by
    obtain ⟨h41, -⟩ := hd4 (delta P c) hδ0 hδ1 x hlt
    have hmin : min (x - xiStar) 1 = x - xiStar := min_eq_left hr1
    rw [hmin, rpow_neg_half _ hr0] at h41
    have hE' : Real.exp (-(D.decayRateX * x)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have : 0 < x := xiStar_pos.trans hlt
      have := D.hDecayRateX_pos
      nlinarith
    calc |deriv (D.dphi (delta P c)) x| ≤ C4 * (1 / √(x - xiStar)) * Real.exp (-(D.decayRateX * x)) := h41
      _ ≤ C4 * (1 / √(x - xiStar)) * 1 := mul_le_mul_of_nonneg_left hE' (by positivity)
      _ = C4 / √(x - xiStar) := by ring
  have hwv : |D.dphi (delta P c) x / (3 * π) * (deriv (D.dphi (delta P c)) x / (3 * π))| ≤ C1 * C4 / (9 * π ^ 2) := by
    rw [← mul_div_mul_comm, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * π * (3 * π)), abs_mul]
    have : |D.dphi (delta P c) x| * |deriv (D.dphi (delta P c)) x| ≤ C1 * C4 := by
      calc |D.dphi (delta P c) x| * |deriv (D.dphi (delta P c)) x| ≤ (C1 * √(x - xiStar)) * (C4 / √(x - xiStar)) :=
            mul_le_mul hdp hv0 (abs_nonneg _) (by positivity)
        _ = C1 * C4 := by field_simp
    calc |D.dphi (delta P c) x| * |deriv (D.dphi (delta P c)) x| / (3 * π * (3 * π)) ≤ C1 * C4 / (3 * π * (3 * π)) :=
          div_le_div_of_nonneg_right this (by positivity)
      _ = C1 * C4 / (9 * π ^ 2) := by ring
  have hnn : 3 / 8 * a ≤ c * cumulN x := by linarith only [hNlo, ha]
  exact E_alg ha hn0 hX1pos hX1 hAn hcube hnn hw0 hw2 hwv hX1c hε0.le hCw0' hCw2' hK0


lemma E_bound (P : CutoffParams) {K : ℝ} (hK : 1 ≤ K) : ∃ Ce : ℝ, 0 ≤ Ce ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a x t X1 : ℝ, 1 ≤ a → 0 < epsA c a → xiStar < x → x - xiStar ≤ 1 → x - xiStar ≤ 5 / 2 * epsA c a →
      Mc P c x = a - 1 / 4 → (a - 1 / 4) / 2 ≤ c * cumulN x → 0 < X1 → X1 = (deriv (Mc P c) x)⁻¹ →
      a * X1 ≤ K * epsA c a →
      3 * (tauHat P c x / lam c) ^ 2 * (t * X1 / lam c) =
        (3 * (c * cumulN x + dphi (delta P c) x / (3 * π)) ^ 2 *
            (c * (rhoU x / 2) + deriv (dphi (delta P c)) x / (3 * π)) / (c * cumulN x) -
          (c * cumulN x + dphi (delta P c) x / (3 * π)) ^ 3 * (c * (rhoU x / 2)) / (c * cumulN x) ^ 2) * X1 →
      |3 * (tauHat P c x / lam c) ^ 2 * (t * X1 / lam c) - 2 * (a - 1 / 4)| ≤ Ce * (epsA c a / a) := by
  obtain ⟨Ce, hCe, c1, hc1, h⟩ := E_boundOf virasoroOuterTipDatum P hK
  refine ⟨Ce, hCe, c1, hc1, fun c hc a x t X1 ha hε hlt hr1 hrε hMc hNlo hX1 hX1M hX1c hcube => ?_⟩
  rw [← tauHatOf_virasoro P c hlt.le] at hcube ⊢
  exact h c hc a x t X1 ha hε hlt hr1 hrε hMc hNlo hX1 hX1M hX1c hcube

lemma lam_eq {c : ℝ} (hc : 0 < c) : lam c = kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) := by
  unfold lam lambdaComb
  exact Real.mul_rpow kTip_pos.le hc.le

/-- **The `j = 1` site error**: `|λ Φ_a' - (τ̂ ∘ χ^sh)'(a)| a ≤ C λ c^{-2/3} a^{-2/3}` for `1 ≤ a ≤ k_tip c/4` over `D : OuterTipDatum`, where
`(τ̂ ∘ χ^sh)'(a) = t · X'(a)` with `t = τ̂'(χ^sh_a)`.  Class: proved. -/
theorem rho1Of_error (D : OuterTipDatum) (P : CutoffParams) : ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
    a ≤ kTip / 4 * c → ∀ t : ℝ, HasDerivAt (tauHatOf D P c) t (chiShOf D.toOuterStripDatum P c a) →
      |lam c * airySitePhi1 a - t * xj1Of D.toOuterStripDatum P c a| * a ≤
        C * (lam c * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) := by
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  obtain ⟨Ce, hCe, c1e, hc1e, hEb⟩ := E_boundOf D P hK
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_boundsOf D.toOuterStripDatum P
  obtain ⟨Cs, hCs, c1s, hc1s, hs⟩ := sigmaHatOf_site_error D P
  obtain ⟨c1j, hc1j, hj⟩ := chiShOf_jet D.toOuterStripDatum P
  have hk := kTip_pos
  set Cf : ℝ := (4 * Ce / 3) * kTip ^ (-(2 / 3) : ℝ) + 16 * Cs / 9 with hCf
  have hkp : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hk _
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  refine ⟨Cf + 1, by linarith, max (max (max c1x c1e) (max c1q c1s)) c1j, ?_, fun c hc a ha hac t hT => ?_⟩
  · refine le_trans hc1x ?_
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcx, hce⟩, hcq, hcs⟩, hcj⟩ := hc
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  obtain ⟨hlt, hrlo, hrε, hr1, hrc, hx1, hx1lo, hx1hi, hx2, hx3⟩ := hsz c hcx a ha hac
  obtain ⟨-, hMc, hNlo, hNhi⟩ := hq c hcq a ha
  obtain ⟨hs1, hs2⟩ := hs c hcs a ha
  obtain ⟨hX, -⟩ := hj c hcj a (by linarith)
  have hε0 : 0 < epsA c a := epsA_pos hc0 ha0
  have hcube := sigma_cube_derivOf D P hc0 (by linarith) hX hlt hT
  have hE := hEb c hce a (chiShOf D.toOuterStripDatum P c a) t (xj1Of D.toOuterStripDatum P c a) ha hε0 hlt hr1 hrε hMc hNlo hx1 rfl hx1hi hcube
  have hAn : 0 < a - 1 / 4 := by linarith
  have hΦ0 : 0 < airySitePhi a := by
    unfold airySitePhi; exact Real.rpow_pos_of_pos hAn _
  have hp0 : 0 < a ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ha0 _
  have hΦge := airySitePhi_ge_half ha
  have hq2 : (a ^ (2 / 3 : ℝ) / 2) ^ 2 ≤ airySitePhi a ^ 2 := pow_le_pow_left₀ (by positivity) hΦge 2
  have hfin := alg_rho1_final (σ := sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a)) (Φ := airySitePhi a) (Φ1 := airySitePhi1 a)
    (sp := t * xj1Of D.toOuterStripDatum P c a / lam c) (A := a - 1 / 4) (E := 3 * (tauHatOf D P c (chiShOf D.toOuterStripDatum P c a) / lam c) ^ 2 *
      (t * xj1Of D.toOuterStripDatum P c a / lam c) - 2 * (a - 1 / 4)) (Eb := Ce * (epsA c a / a))
    (D := Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) (q := (a ^ (2 / 3 : ℝ) / 2) ^ 2) hΦ0 (by linarith)
    (by have := (abs_le.mp hs2).2; linarith) hAn (airySitePhi_cube (by linarith))
    (airySitePhi1_mul_sq (by linarith)) rfl hE hq2 (by positivity)
  -- assemble
  have hlam := lam_eq hc0
  have hneg : a ^ (-(2 / 3) : ℝ) = (a ^ (2 / 3 : ℝ))⁻¹ := Real.rpow_neg ha0.le _
  have hlamsq : lam c * lam c = lam c * (kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ)) := by rw [← hlam]
  have e1 : lam c * airySitePhi1 a - t * xj1Of D.toOuterStripDatum P c a = lam c * (airySitePhi1 a - t * xj1Of D.toOuterStripDatum P c a / lam c) := by
    field_simp
  rw [e1, abs_mul, abs_of_pos hlam0, abs_sub_comm]
  have hAa : a / (a - 1 / 4) ≤ 4 / 3 := by
    rw [div_le_iff₀ hAn]; linarith
  have t1 : lam c * a * (Ce * (epsA c a / a) / (3 * (a ^ (2 / 3 : ℝ) / 2) ^ 2)) =
      (4 * Ce / 3) * kTip ^ (-(2 / 3) : ℝ) * (lam c * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) := by
    have : lam c * a * (Ce * (epsA c a / a) / (3 * (a ^ (2 / 3 : ℝ) / 2) ^ 2)) =
        (4 * Ce / 3) * (lam c * lam c) * (a ^ (2 / 3 : ℝ))⁻¹ := by
      unfold epsA; field_simp; ring
    rw [this, hlamsq, hneg]; ring
  have t2 : lam c * a * (4 / (3 * (a - 1 / 4)) * (Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) ≤
      16 * Cs / 9 * (lam c * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) := by
    have hc23 : 0 ≤ c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) := by positivity
    have : lam c * a * (4 / (3 * (a - 1 / 4)) * (Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) =
        (4 / 3 * (a / (a - 1 / 4))) * (Cs * (lam c * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)))) := by
      field_simp
    rw [this]
    have h3 : 0 ≤ Cs * (lam c * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) := by positivity
    calc (4 / 3 * (a / (a - 1 / 4))) * (Cs * (lam c * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))))
        ≤ (4 / 3 * (4 / 3)) * (Cs * (lam c * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)))) :=
          mul_le_mul_of_nonneg_right (by linarith) h3
      _ = _ := by ring
  have hΛ : 0 ≤ lam c * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) := by positivity
  calc lam c * |t * xj1Of D.toOuterStripDatum P c a / lam c - airySitePhi1 a| * a
      = lam c * a * |t * xj1Of D.toOuterStripDatum P c a / lam c - airySitePhi1 a| := by ring
    _ ≤ lam c * a * (Ce * (epsA c a / a) / (3 * (a ^ (2 / 3 : ℝ) / 2) ^ 2) +
          4 / (3 * (a - 1 / 4)) * (Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = lam c * a * (Ce * (epsA c a / a) / (3 * (a ^ (2 / 3 : ℝ) / 2) ^ 2)) +
          lam c * a * (4 / (3 * (a - 1 / 4)) * (Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) := by ring
    _ ≤ (4 * Ce / 3) * kTip ^ (-(2 / 3) : ℝ) * (lam c * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) +
          16 * Cs / 9 * (lam c * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) := by rw [t1]; exact add_le_add le_rfl t2
    _ = Cf * (lam c * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) := by rw [hCf]; ring
    _ ≤ (Cf + 1) * (lam c * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) := by nlinarith only [hΛ]

/-- **The `j = 1` site error**, Virasoro instance of `rho1Of_error`. -/
theorem rho1_error (P : CutoffParams) : ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
    a ≤ kTip / 4 * c → ∀ t : ℝ, HasDerivAt (tauHat P c) t (chiSh P c a) →
      |lam c * airySitePhi1 a - t * xj1 P c a| * a ≤
        C * (lam c * (c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) := by
  obtain ⟨C, hC, c1, hc1, h⟩ := rho1Of_error virasoroOuterTipDatum P
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_bounds P
  refine ⟨C, hC, max c1 c1q, hc1.trans (le_max_left _ _), fun c hc a ha hac t hT => ?_⟩
  have hlt := (hq c ((le_max_right _ _).trans hc) a ha).1
  exact h c ((le_max_left _ _).trans hc) a ha hac t
    (hT.congr_of_eventuallyEq ((show ∀ᶠ y in 𝓝 (chiSh P c a), xiStar < y from Ioi_mem_nhds hlt).mono
      fun _ hy => tauHatOf_virasoro P c hy.le))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.rho1Of_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rho1Of_error

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.rho1_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rho1_error

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
