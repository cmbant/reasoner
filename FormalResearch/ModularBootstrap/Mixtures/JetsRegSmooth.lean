module

public import FormalResearch.ModularBootstrap.Mixtures.JetsOuter
public import FormalResearch.ModularBootstrap.FiveTerm.CombRegularisation

/-!
# Smoothness of the regularised minimiser across `z = 1` (`ctu:common-functional` (3))

`constant_term_universality.tex`, Lemma ctu.2a (3): `F_ε = m_ε F_*` "is smooth and zero-free across `z = 1`".

For `G = GoutWA w A`:

* `hbarA_local_one`: `h̄_a(s(z))` is the restriction of a function holomorphic near `z = 1`, for every strip amplitude `a`;
* `qBd_sigma_tip`: `Q̂(z) = tipExt(σ z)⁻¹` near `z = 1` (`σ z = (1-z)/(1+z)`, from `qHat_sigma`);
* `fEps_smooth_at_one`: `m_ε F_* = (1+z²) m_ε/G` agrees on `closure Ω ∖ {±i, 1}` near `1` with a function holomorphic and zero-free on a
  disc about `1` (`G/(1-z)^{1/2}` extends holomorphically and zero-free across `1`, and `m_ε/(1-z)^{1/2} = (1-(1-ε)z)^{-1/2}`).

Proved unconditionally.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter

namespace FormalResearch.ModularBootstrap.Mixtures

private lemma differentiableAt_sInv_one' : DifferentiableAt ℂ sInv 1 := by
  have hq : qArc (1 : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right
    have hI : ((1 : ℂ) + 1 * Complex.I) / ((1 : ℂ) - 1 * Complex.I) = Complex.I := by
      have hne : (1 : ℂ) - Complex.I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
      rw [one_mul, div_eq_iff hne]
      ring_nf; rw [Complex.I_sq]; ring
    unfold qArc
    rw [hI]; simp
  have hd : (1 : ℂ) - (1 : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  unfold sInv Complex.arctan
  have hqd : DifferentiableAt ℂ (fun z : ℂ => (1 + z * Complex.I) / (1 - z * Complex.I)) 1 :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) hd
  exact (hqd.clog hq).const_mul (-Complex.I / 2) |>.const_mul (4 / (π : ℂ))

/-- For every strip amplitude `a`, `h̄_a(s(z))` is holomorphic across `z = 1`:
`h̄_a(s(z)) = Hl z` on `closure Ω ∖ {±i}` near `1`. -/
lemma hbarA_local_one {a : ℝ → ℝ} (ha : Amp a) :
    ∃ (Hl : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ Hl (ball (1 : ℂ) ρ) ∧
      ∀ z ∈ closure halfDisc \ {Complex.I, -Complex.I}, ‖z - 1‖ < ρ → hbarA a (sInv z) = Hl z := by
  obtain ⟨δ, hδ, H, hH0, heq0, -⟩ := exists_edge_dataA ha 0
  have hc : Complex.I * ((0 : ℝ) : ℂ) = 0 := by simp
  have hH : DifferentiableOn ℂ H (ball (0 : ℂ) δ) := by rw [hc] at hH0; exact hH0
  have hd_cont : ContinuousAt sInv 1 := differentiableAt_sInv_one'.continuousAt
  obtain ⟨ρ1, hρ1, hS⟩ := Metric.continuousAt_iff.mp hd_cont δ hδ
  have hd_nhds : ∀ᶠ z in 𝓝 (1 : ℂ), DifferentiableAt ℂ sInv z := by
    have hq : qArc (1 : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; right
      have hI : ((1 : ℂ) + 1 * Complex.I) / ((1 : ℂ) - 1 * Complex.I) = Complex.I := by
        have hne : (1 : ℂ) - Complex.I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
        rw [one_mul, div_eq_iff hne]
        ring_nf; rw [Complex.I_sq]; ring
      unfold qArc; rw [hI]; simp
    have hq_cont : ContinuousAt qArc 1 := by
      unfold qArc
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      intro h; have := congrArg Complex.re h; simp at this
    have hne : ∀ᶠ z in 𝓝 (1 : ℂ), (1 : ℂ) - z * Complex.I ≠ 0 := by
      have : ContinuousAt (fun z : ℂ => 1 - z * Complex.I) 1 := by fun_prop
      exact this.eventually_ne (by intro h; have := congrArg Complex.re h; simp at this)
    filter_upwards [hq_cont.eventually (Complex.isOpen_slitPlane.mem_nhds hq), hne] with z hqz hnz
    unfold sInv Complex.arctan
    have hqd : DifferentiableAt ℂ (fun z : ℂ => (1 + z * Complex.I) / (1 - z * Complex.I)) z :=
      DifferentiableAt.div (by fun_prop) (by fun_prop) hnz
    exact ((hqd.clog hqz).const_mul (-Complex.I / 2)).const_mul (4 / (π : ℂ))
  obtain ⟨ρ2, hρ2, hdiff_s⟩ := Metric.eventually_nhds_iff_ball.mp hd_nhds
  set ρ := min ρ1 ρ2 with hρ
  have hρpos : 0 < ρ := lt_min hρ1 hρ2
  refine ⟨fun z => H (1 - sInv z), ρ, hρpos, ?_, ?_⟩
  · intro z hz
    have hz1 : z ∈ ball (1 : ℂ) ρ1 := mem_ball.2 ((mem_ball.1 hz).trans_le (min_le_left _ _))
    have hz2 : z ∈ ball (1 : ℂ) ρ2 := mem_ball.2 ((mem_ball.1 hz).trans_le (min_le_right _ _))
    have hball : 1 - sInv z ∈ ball (0 : ℂ) δ := by
      have := hS hz1
      rwa [dist_eq_norm, sInv_one, norm_sub_rev, ← show ‖1 - sInv z - 0‖ = ‖1 - sInv z‖ by simp,
        ← dist_eq_norm] at this
    have h1s : DifferentiableAt ℂ (fun w => 1 - sInv w) z := (hdiff_s z hz2).const_sub 1
    exact ((hH.differentiableAt (isOpen_ball.mem_nhds hball)).comp z h1s).differentiableWithinAt
  · intro z hz hzn
    have hz1 : z ∈ ball (1 : ℂ) ρ1 := mem_ball.2 (by rw [dist_eq_norm]; exact hzn.trans_le (min_le_left _ _))
    have hball : 1 - sInv z ∈ ball (0 : ℂ) δ := by
      have := hS hz1
      rwa [dist_eq_norm, sInv_one, norm_sub_rev, ← show ‖1 - sInv z - 0‖ = ‖1 - sInv z‖ by simp,
        ← dist_eq_norm] at this
    have hs : sInv z ∈ closedStrip :=
      sInv_mem_closedStrip hz.1 (ne_of_mem_diff hz).1 (ne_of_mem_diff hz).2
    have h1s : 1 - sInv z ∈ closedStrip := ⟨by simp [hs.2], by simp [hs.1]⟩
    rw [← hbarA_oneSub ha hs, hbarA_eq_local hH0 heq0 (by rw [hc]; exact hball) h1s]

lemma one_add_ne_zero_of_closure {z : ℂ} (hz : z ∈ closure halfDisc) : 1 + z ≠ 0 := by
  intro h
  have := (closure_halfDisc_subset hz).2
  have h2 := congrArg Complex.re h
  simp at h2
  linarith

lemma sigmaHD_mem_closure {z : ℂ} (hz : z ∈ closure halfDisc) : sigmaHD z ∈ closure halfDisc := by
  have h := one_add_ne_zero_of_closure hz
  have hc : ContinuousAt sigmaHD z := by
    unfold sigmaHD
    exact ContinuousAt.div (by fun_prop) (by fun_prop) h
  have hsub : sigmaHD '' halfDisc ⊆ halfDisc := by
    rintro _ ⟨x, hx, rfl⟩; exact sigmaHD_mem hx
  exact closure_mono hsub (mem_closure_image hc hz)

lemma sigmaHD_sigmaHD' {z : ℂ} (h : 1 + z ≠ 0) : sigmaHD (sigmaHD z) = z := by
  unfold sigmaHD; exact sigma_sigma_aux h

/-- `Q̂(σ w) = Q̂(w)⁻¹` on the boundary (`qHat_sigma`). -/
lemma qBd_sigmaHD {w : ℂ} (hw : w ∈ closure halfDisc) (h1 : w ≠ Complex.I) (h2 : w ≠ -Complex.I) :
    qBd (sigmaHD w) = (qBd w)⁻¹ := by
  obtain ⟨hq, ht⟩ := exists_qBd hw h1 h2
  have hw1 := one_add_ne_zero_of_closure hw
  have := tendsto_qHat_sigma hw1 (Complex.slitPlane_ne_zero hq) ht
  exact extLim_eq_of_tendsto (sigmaHD_mem_closure hw) this

/-- Near `z = 1`, `Q̂(z) = tipExt(σ z)⁻¹`. -/
lemma qBd_eq_inv_tipExt {z : ℂ} (hz : z ∈ closure halfDisc) (h4 : ‖sigmaHD z‖ < 1 / 4) :
    qBd z = (tipExt (sigmaHD z))⁻¹ := by
  have hz1 := one_add_ne_zero_of_closure hz
  have hw := sigmaHD_mem_closure hz
  have hI1 : sigmaHD z ≠ Complex.I := by intro h; rw [h] at h4; simp at h4; linarith
  have hI2 : sigmaHD z ≠ -Complex.I := by intro h; rw [h] at h4; simp at h4; linarith
  have := qBd_sigmaHD hw hI1 hI2
  rw [sigmaHD_sigmaHD' hz1, qBd_eq_tipExt hw h4] at this
  exact this

/-- **`ctu:common-functional` (3), smoothness of `F_ε` across `z = 1`**: for `G = GoutWA w A` and `ε ∈ (0,1)`,
`m_ε F_*` agrees on `closure Ω ∖ {±i, 1}` near `1` with a function holomorphic and zero-free on a disc about `1`. -/
theorem fEps_smooth_at_one (w : ℕ) {A : ℝ → ℝ} (hA : JetAmplitude A) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (Fe : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ Fe (ball (1 : ℂ) ρ) ∧
      (∀ z ∈ ball (1 : ℂ) ρ, Fe z ≠ 0) ∧
      ∀ z ∈ closure halfDisc \ singPts, ‖z - 1‖ < ρ →
        mEps ε z * fStar (GoutWA w A) z = Fe z := by
  obtain ⟨Hl, ρ1, hρ1, hHd, hHeq⟩ := hbarA_local_one (amp_aWA w hA)
  obtain ⟨ρ0, hρ0, hρ04, -, hTre⟩ := exists_local_radius (δ := 1) one_pos
  have hσc : ContinuousAt sigmaHD 1 := by
    unfold sigmaHD
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  obtain ⟨ρ2, hρ2, hσ⟩ := Metric.continuousAt_iff.mp hσc ρ0 hρ0
  have hσ1 : sigmaHD 1 = 0 := by unfold sigmaHD; simp
  set ρ : ℝ := min ρ1 (min ρ2 (min (ε / 2) 1)) with hρdef
  have hρpos : 0 < ρ := lt_min hρ1 (lt_min hρ2 (lt_min (by positivity) one_pos))
  have hρ_le1 : ρ ≤ ρ1 := min_le_left _ _
  have hρ_le2 : ρ ≤ ρ2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_le3 : ρ ≤ ε / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ_le4 : ρ ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  set pc : ℂ := (((2 * ((w - 1 : ℕ) : ℝ) + 1) / 4 : ℝ) : ℂ) with hpc
  set Gh : ℂ → ℂ := fun z => Complex.exp (Hl z) / (1 + z) ^ 2 * (tipExt (sigmaHD z)) ^ pc with hGh
  set mt : ℂ → ℂ := fun z => Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 - ((1 - ε : ℝ) : ℂ) * z)) with hmt
  -- pointwise facts on the disc
  have hball : ∀ z : ℂ, z ∈ ball (1 : ℂ) ρ →
      0 < z.re ∧ 1 + z ≠ 0 ∧ ‖sigmaHD z‖ < ρ0 ∧ tipExt (sigmaHD z) ∈ Complex.slitPlane ∧
      (1 - ((1 - ε : ℝ) : ℂ) * z) ∈ Complex.slitPlane ∧ 1 + z ^ 2 ≠ 0 ∧ Gh z ≠ 0 := by
    intro z hz
    have hzn : ‖z - 1‖ < ρ := by simpa [dist_eq_norm] using hz
    have hre : 0 < z.re := by
      have := Complex.abs_re_le_norm (z - 1)
      simp only [Complex.sub_re, Complex.one_re] at this
      have := (abs_lt.1 (lt_of_le_of_lt this (hzn.trans_le hρ_le4))).1
      linarith
    have h1z : 1 + z ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hσz : ‖sigmaHD z‖ < ρ0 := by
      have := hσ (x := z) (by rw [dist_eq_norm]; exact lt_of_lt_of_le hzn hρ_le2)
      rwa [hσ1, dist_zero_right] at this
    have htip : tipExt (sigmaHD z) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (hTre _ hσz))
    have hm : (1 - ((1 - ε : ℝ) : ℂ) * z) ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
      have hzr : z.re < 1 + ε / 2 := by
        have := Complex.abs_re_le_norm (z - 1)
        simp only [Complex.sub_re, Complex.one_re] at this
        have := (abs_lt.1 (lt_of_le_of_lt this hzn)).2
        linarith
      simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul]
      nlinarith only [hzr, hε0, hε1]
    have hI1 : 1 + z ^ 2 ≠ 0 := by
      have : 1 + z ^ 2 = (z - Complex.I) * (z + Complex.I) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [this]
      refine mul_ne_zero (fun h => ?_) (fun h => ?_)
      · have := congrArg Complex.re h; simp at this; linarith
      · have := congrArg Complex.re h; simp at this; linarith
    have hGne : Gh z ≠ 0 := by
      simp only [hGh]
      refine mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero 2 h1z)) ?_
      rw [Ne, Complex.cpow_eq_zero_iff]
      rintro ⟨h, -⟩
      exact Complex.slitPlane_ne_zero htip h
    exact ⟨hre, h1z, hσz, htip, hm, hI1, hGne⟩
  refine ⟨fun z => mt z * (1 + z ^ 2) / Gh z, ρ, hρpos, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hre, h1z, hσz, htip, hm, hI1, hGne⟩ := hball z hz
    have hz1 : z ∈ ball (1 : ℂ) ρ1 := ball_subset_ball hρ_le1 hz
    have hHl : DifferentiableAt ℂ Hl z := (hHd z hz1).differentiableAt (isOpen_ball.mem_nhds hz1)
    have hσd : DifferentiableAt ℂ sigmaHD z := by
      unfold sigmaHD; exact DifferentiableAt.div (by fun_prop) (by fun_prop) h1z
    have htd : DifferentiableAt ℂ tipExt (sigmaHD z) :=
      differentiableOn_tipExt.differentiableAt (isOpen_ball.mem_nhds (by
        simp only [mem_ball, dist_zero_right]; linarith))
    have hcp : DifferentiableAt ℂ (fun u => (tipExt (sigmaHD u)) ^ pc) z :=
      (htd.comp z hσd).cpow_const htip
    have hGd : DifferentiableAt ℂ Gh z := by
      simp only [hGh]
      have hd2 : DifferentiableAt ℂ (fun u : ℂ => (1 + u) ^ 2) z :=
        ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).pow 2
      exact ((hHl.cexp).div hd2 (pow_ne_zero 2 h1z)).mul hcp
    have hmd : DifferentiableAt ℂ mt z := by
      simp only [hmt]
      have hl : DifferentiableAt ℂ (fun u : ℂ => Complex.log (1 - ((1 - ε : ℝ) : ℂ) * u)) z :=
        DifferentiableAt.clog (by fun_prop) hm
      exact (hl.const_mul _).cexp
    exact ((hmd.mul (by fun_prop)).div hGd hGne).differentiableWithinAt
  · intro z hz
    obtain ⟨hre, h1z, hσz, htip, hm, hI1, hGne⟩ := hball z hz
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hI1) hGne
  · intro z hz hzn
    have hzb : z ∈ ball (1 : ℂ) ρ := by simpa [dist_eq_norm] using hzn
    obtain ⟨hre, h1z, hσz, htip, hm, hI1, hGne⟩ := hball z hzb
    obtain ⟨hI, hmI, h1⟩ := ne_of_mem_sing hz
    have hz1 : z ∈ ball (1 : ℂ) ρ1 := ball_subset_ball hρ_le1 hzb
    have hlt1 : ‖z - 1‖ < ρ1 := by simpa [dist_eq_norm] using hz1
    have hb : hbarA (aWA w A) (sInv z) = Hl z :=
      hHeq z ⟨hz.1, by simp [hI, hmI]⟩ hlt1
    have hq : qBd z = (tipExt (sigmaHD z))⁻¹ := qBd_eq_inv_tipExt hz.1 (by linarith)
    have h1mz : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have hx0 : tipExt (sigmaHD z) ≠ 0 := Complex.slitPlane_ne_zero htip
    have hinv : (qBd z) ^ (-pc) = (tipExt (sigmaHD z)) ^ pc := by
      rw [hq, Complex.cpow_def_of_ne_zero (inv_ne_zero hx0), Complex.log_inv _
        (Complex.slitPlane_arg_ne_pi htip), Complex.cpow_def_of_ne_zero hx0]
      congr 1; ring
    have hA1 : (1 - z) ^ (1 / 2 : ℂ) = Complex.exp (Complex.log (1 - z) * (1 / 2 : ℂ)) :=
      Complex.cpow_def_of_ne_zero h1mz _
    have hmEps : mEps ε z = (1 - z) ^ (1 / 2 : ℂ) * mt z := by
      rw [hA1]; unfold mEps; simp only [hmt]
      rw [← Complex.exp_add]; congr 1; ring
    have hGW : GoutWA w A z = Gh z * (1 - z) ^ (1 / 2 : ℂ) := by
      unfold GoutWA
      rw [hb, hinv]
      simp only [hGh]
      ring
    have hA1ne : (1 - z) ^ (1 / 2 : ℂ) ≠ 0 := by rw [hA1]; exact Complex.exp_ne_zero _
    show mEps ε z * ((1 + z ^ 2) / GoutWA w A z) = mt z * (1 + z ^ 2) / Gh z
    rw [hmEps, hGW]
    field_simp

end FormalResearch.ModularBootstrap.Mixtures

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.fEps_smooth_at_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.fEps_smooth_at_one
