module

public import FormalResearch.ModularBootstrap.FiveTerm.VirasoroUnique
public import FormalResearch.ModularBootstrap.FiveTerm.VirasoroG1Jet

/-!
# `cts:involution` (Lemma C3 of `constant_term_slit_strip.tex`) as one statement

`constant_term_slit_strip.tex`, Lemma C3 (`cts:involution`):
* Preface: `ζ(z) = ((i - z)/(i + z))²` maps `Ω` biholomorphically onto `ℍ = {Im ζ > 0}`, sending
  `0 ↦ 1`, `1 ↦ -1`, `z₀ = √2 - 1 ↦ i`, with `ζ(z̄) = 1/conj ζ(z)` and `ζ(σ z) = -1/ζ(z)`.
* (1) `Gout` is holomorphic and zero-free on `Ω`, continuous on `closure Ω ∖ {±i, 1}`, normalized by
  `Gout(0) = 1` and `Gout(z̄) = conj(Gout(z))`, with boundary moduli `|Gout(iy)| = W_slit(y)` and
  `|Gout(e^{-iψ})| = W_edge(y)` (`y ∈ (0, 1)`, `ψ = 2 arctan y`); `Gout` extends holomorphically across
  `z = 0`, `Gout(z)/(1 - z)^{1/2}` extends holomorphically and without zeros across `z = 1`; the
  two-sided log bounds `log |Gout(z)| - (1/2) log |1 - z| = O(1)` near `1` and
  `log |Gout(z)| + log |1 + z²| - (1/2) log (1 + |log |1 + z²||) = O(1)` near `±i` hold; and `Gout` is
  unique among holomorphic zero-free functions on `Ω` with these boundary data and outer endpoint growth
  (`gout_unique`).
* (2) On `Ω`, `Gout(σ z) / Gout(z) = R(z)` (`gout_sigma_formula`, `cts:R-id`, written with `qHat`).
* (3) For every `y ∈ (0, 1)`, `Gout(iy) K_edge(y) = Gout(e^{-iψ}) e^{iψ} 2y²/(1 + y²)` (`gout_coupling`,
  `cts:coupling`).

All results are proved unconditionally.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter

namespace FormalResearch.ModularBootstrap.FiveTerm

/-! ### 1. Preface: `ζ(√2 - 1) = i` and holomorphy of `ζ` -/

lemma zetaHD_z0 : zetaHD (((√2 - 1 : ℝ) : ℂ)) = Complex.I := by
  have hsq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : Complex.I + (((√2 - 1 : ℝ) : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  unfold zetaHD uHD
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hne)]
  push_cast
  have hL : (Complex.I - (((√2 : ℝ) : ℂ) - 1)) ^ 2 =
      (2 - 2 * ((√2 : ℝ) : ℂ)) - 2 * (((√2 : ℝ) : ℂ) - 1) * Complex.I := by
    calc (Complex.I - (((√2 : ℝ) : ℂ) - 1)) ^ 2
        = Complex.I ^ 2 - 2 * (((√2 : ℝ) : ℂ) - 1) * Complex.I + (((√2 : ℝ) : ℂ) ^ 2 - 2 * ((√2 : ℝ) : ℂ) + 1) := by
          ring
      _ = -1 - 2 * (((√2 : ℝ) : ℂ) - 1) * Complex.I + (2 - 2 * ((√2 : ℝ) : ℂ) + 1) := by
          rw [Complex.I_sq, hsq]
      _ = (2 - 2 * ((√2 : ℝ) : ℂ)) - 2 * (((√2 : ℝ) : ℂ) - 1) * Complex.I := by ring
  have hR : Complex.I * (Complex.I + (((√2 : ℝ) : ℂ) - 1)) ^ 2 =
      (2 - 2 * ((√2 : ℝ) : ℂ)) - 2 * (((√2 : ℝ) : ℂ) - 1) * Complex.I := by
    calc Complex.I * (Complex.I + (((√2 : ℝ) : ℂ) - 1)) ^ 2
        = Complex.I * (Complex.I ^ 2 + 2 * (((√2 : ℝ) : ℂ) - 1) * Complex.I +
            (((√2 : ℝ) : ℂ) ^ 2 - 2 * ((√2 : ℝ) : ℂ) + 1)) := by ring
      _ = Complex.I * (-1 + 2 * (((√2 : ℝ) : ℂ) - 1) * Complex.I + (2 - 2 * ((√2 : ℝ) : ℂ) + 1)) := by
          rw [Complex.I_sq, hsq]
      _ = (2 - 2 * ((√2 : ℝ) : ℂ)) * Complex.I + 2 * (((√2 : ℝ) : ℂ) - 1) * Complex.I ^ 2 := by ring
      _ = (2 - 2 * ((√2 : ℝ) : ℂ)) * Complex.I + 2 * (((√2 : ℝ) : ℂ) - 1) * (-1) := by rw [Complex.I_sq]
      _ = (2 - 2 * ((√2 : ℝ) : ℂ)) - 2 * (((√2 : ℝ) : ℂ) - 1) * Complex.I := by ring
  rw [hL, hR]

lemma differentiableOn_zetaHD : DifferentiableOn ℂ zetaHD halfDisc := by
  intro z hz
  have hne : Complex.I + z ≠ 0 := I_add_ne_zero hz.2
  unfold zetaHD uHD
  exact ((DifferentiableAt.div (by fun_prop) (by fun_prop) hne).pow 2).differentiableWithinAt

/-! ### 2. Holomorphic zero-free extension of `Gout(z) / (1 - z)^{1/2}` across `z = 1` -/

private lemma differentiableAt_sInv_one_vir : DifferentiableAt ℂ sInv 1 := by
  have hq : qArc (1 : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right
    have hI : ((1 : ℂ) + 1 * Complex.I) / ((1 : ℂ) - 1 * Complex.I) = Complex.I := by
      have hne : (1 : ℂ) - Complex.I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
      rw [one_mul, div_eq_iff hne]
      ring_nf; rw [Complex.I_sq]; ring
    unfold qArc; rw [hI]; simp
  have hd : (1 : ℂ) - (1 : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  unfold sInv Complex.arctan
  have hqd : DifferentiableAt ℂ (fun z : ℂ => (1 + z * Complex.I) / (1 - z * Complex.I)) 1 :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) hd
  exact (hqd.clog hq).const_mul (-Complex.I / 2) |>.const_mul (4 / (π : ℂ))

private lemma hbarA_local_one_vir :
    ∃ (Hl : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ Hl (ball (1 : ℂ) ρ) ∧
      ∀ z ∈ closure halfDisc \ {Complex.I, -Complex.I}, ‖z - 1‖ < ρ → hbarA aAmp (sInv z) = Hl z := by
  obtain ⟨δ, hδ, H, hH0, heq0, -⟩ := exists_edge_dataA amp_aAmp 0
  have hc : Complex.I * ((0 : ℝ) : ℂ) = 0 := by simp
  have hH : DifferentiableOn ℂ H (ball (0 : ℂ) δ) := by rw [hc] at hH0; exact hH0
  have hd_cont : ContinuousAt sInv 1 := differentiableAt_sInv_one_vir.continuousAt
  obtain ⟨ρ1, hρ1, hS⟩ := Metric.continuousAt_iff.mp hd_cont δ hδ
  have hd_nhds : ∀ᶠ z in 𝓝 (1 : ℂ), DifferentiableAt ℂ sInv z := by
    have hq : qArc (1 : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; right
      have hI : ((1 : ℂ) + 1 * Complex.I) / ((1 : ℂ) - 1 * Complex.I) = Complex.I := by
        have hne : (1 : ℂ) - Complex.I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
        rw [one_mul, div_eq_iff hne]; ring_nf; rw [Complex.I_sq]; ring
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
  set ρ := min ρ1 ρ2
  refine ⟨fun z => H (1 - sInv z), ρ, lt_min hρ1 hρ2, ?_, ?_⟩
  · intro z hz
    have hz1 : z ∈ ball (1 : ℂ) ρ1 := mem_ball.2 ((mem_ball.1 hz).trans_le (min_le_left _ _))
    have hz2 : z ∈ ball (1 : ℂ) ρ2 := mem_ball.2 ((mem_ball.1 hz).trans_le (min_le_right _ _))
    have hball : 1 - sInv z ∈ ball (0 : ℂ) δ := by
      have := hS hz1
      rwa [dist_eq_norm, sInv_one, norm_sub_rev, ← show ‖1 - sInv z - 0‖ = ‖1 - sInv z‖ by simp,
        ← dist_eq_norm] at this
    exact ((hH.differentiableAt (isOpen_ball.mem_nhds hball)).comp z
      ((hdiff_s z hz2).const_sub 1)).differentiableWithinAt
  · intro z hz hzn
    have hz1 : z ∈ ball (1 : ℂ) ρ1 := mem_ball.2 (by rw [dist_eq_norm]; exact hzn.trans_le (min_le_left _ _))
    have hball : 1 - sInv z ∈ ball (0 : ℂ) δ := by
      have := hS hz1
      rwa [dist_eq_norm, sInv_one, norm_sub_rev, ← show ‖1 - sInv z - 0‖ = ‖1 - sInv z‖ by simp,
        ← dist_eq_norm] at this
    have hs : sInv z ∈ closedStrip :=
      sInv_mem_closedStrip hz.1 (ne_of_mem_diff hz).1 (ne_of_mem_diff hz).2
    have h1s : 1 - sInv z ∈ closedStrip := ⟨by simp [hs.2], by simp [hs.1]⟩
    rw [← hbarA_oneSub amp_aAmp hs, hbarA_eq_local hH0 heq0 (by rw [hc]; exact hball) h1s]

private lemma qBd_eq_inv_tipExt_vir {z : ℂ} (hz : z ∈ closure halfDisc) (h4 : ‖sigmaHD z‖ < 1 / 4) :
    qBd z = (tipExt (sigmaHD z))⁻¹ := by
  have hz1 : 1 + z ≠ 0 := one_add_ne_zero' hz
  have hw : sigmaHD z ∈ closure halfDisc := by
    have hc : ContinuousAt sigmaHD z := by
      unfold sigmaHD; exact ContinuousAt.div (by fun_prop) (by fun_prop) hz1
    exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact sigmaHD_mem hx) (mem_closure_image hc hz)
  have hI1 : sigmaHD z ≠ Complex.I := by intro h; rw [h] at h4; simp at h4; linarith
  have hI2 : sigmaHD z ≠ -Complex.I := by intro h; rw [h] at h4; simp at h4; linarith
  obtain ⟨hq, ht⟩ := exists_qBd hw hI1 hI2
  have hw1 : 1 + sigmaHD z ≠ 0 := one_add_ne_zero' hw
  have hqσ : qBd (sigmaHD (sigmaHD z)) = (qBd (sigmaHD z))⁻¹ :=
    extLim_eq_of_tendsto (by
      have hc : ContinuousAt sigmaHD (sigmaHD z) := by
        unfold sigmaHD; exact ContinuousAt.div (by fun_prop) (by fun_prop) hw1
      exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact sigmaHD_mem hx) (mem_closure_image hc hw))
      (tendsto_qHat_sigma hw1 (Complex.slitPlane_ne_zero hq) ht)
  rw [show sigmaHD (sigmaHD z) = z by unfold sigmaHD; exact sigma_sigma_aux hz1,
    qBd_eq_tipExt hw h4] at hqσ
  exact hqσ

/-- **`cts:involution` (1), holomorphic zero-free extension of `G_outer(z)/(1 - z)^{1/2}` across `z = 1`**:
agrees on `closure Ω ∖ {±i, 1}` near `1` with a holomorphic zero-free function on a disc about `1`. -/
theorem gout_div_sqrt_local_one :
    ∃ (Gh : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ Gh (ball (1 : ℂ) ρ) ∧
      (∀ z ∈ ball (1 : ℂ) ρ, Gh z ≠ 0) ∧
      ∀ z ∈ closure halfDisc \ singPts, ‖z - 1‖ < ρ →
        Gout z / (1 - z) ^ (1 / 2 : ℂ) = Gh z := by
  obtain ⟨Hl, ρ1, hρ1, hHd, hHeq⟩ := hbarA_local_one_vir
  obtain ⟨ρ0, hρ0, hρ04, -, hTre⟩ := exists_local_radius (δ := 1) one_pos
  have hσc : ContinuousAt sigmaHD 1 := by
    unfold sigmaHD; exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  obtain ⟨ρ2, hρ2, hσ⟩ := Metric.continuousAt_iff.mp hσc ρ0 hρ0
  have hσ1 : sigmaHD 1 = 0 := by unfold sigmaHD; simp
  set ρ : ℝ := min ρ1 (min ρ2 1)
  have hρpos : 0 < ρ := lt_min hρ1 (lt_min hρ2 one_pos)
  set Gh : ℂ → ℂ := fun z => Complex.exp (Hl z) / (1 + z) ^ 2 * (tipExt (sigmaHD z)) ^ (1 / 4 : ℂ)
  refine ⟨Gh, ρ, hρpos, ?_, ?_, ?_⟩
  · intro z hz
    have hzn : ‖z - 1‖ < ρ := by simpa [dist_eq_norm] using hz
    have hre : 0 < z.re := by
      have := Complex.abs_re_le_norm (z - 1)
      simp only [Complex.sub_re, Complex.one_re] at this
      have := (abs_lt.1 (lt_of_le_of_lt this (hzn.trans_le ((min_le_right _ _).trans (min_le_right _ _))))).1
      linarith only [this]
    have h1z : 1 + z ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith only [this, hre]
    have hσz : ‖sigmaHD z‖ < ρ0 := by
      have := hσ (x := z) (by rw [dist_eq_norm]; exact hzn.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rwa [hσ1, dist_zero_right] at this
    have htip : tipExt (sigmaHD z) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (hTre _ hσz))
    have hz1 : z ∈ ball (1 : ℂ) ρ1 := ball_subset_ball (min_le_left _ _) hz
    have hHl : DifferentiableAt ℂ Hl z := (hHd z hz1).differentiableAt (isOpen_ball.mem_nhds hz1)
    have hσd : DifferentiableAt ℂ sigmaHD z := by
      unfold sigmaHD; exact DifferentiableAt.div (by fun_prop) (by fun_prop) h1z
    have htd : DifferentiableAt ℂ tipExt (sigmaHD z) :=
      differentiableOn_tipExt.differentiableAt (isOpen_ball.mem_nhds (by
        simp only [mem_ball, dist_zero_right]; linarith only [hσz, hρ04]))
    have hcp : DifferentiableAt ℂ (fun u => (tipExt (sigmaHD u)) ^ (1 / 4 : ℂ)) z :=
      (htd.comp z hσd).cpow_const htip
    have hd2 : DifferentiableAt ℂ (fun u : ℂ => (1 + u) ^ 2) z :=
      ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).pow 2
    exact (((hHl.cexp).div hd2 (pow_ne_zero 2 h1z)).mul hcp).differentiableWithinAt
  · intro z hz
    have hzn : ‖z - 1‖ < ρ := by simpa [dist_eq_norm] using hz
    have hre : 0 < z.re := by
      have := Complex.abs_re_le_norm (z - 1)
      simp only [Complex.sub_re, Complex.one_re] at this
      have := (abs_lt.1 (lt_of_le_of_lt this (hzn.trans_le ((min_le_right _ _).trans (min_le_right _ _))))).1
      linarith only [this]
    have h1z : 1 + z ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith only [this, hre]
    have hσz : ‖sigmaHD z‖ < ρ0 := by
      have := hσ (x := z) (by rw [dist_eq_norm]; exact hzn.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rwa [hσ1, dist_zero_right] at this
    have htip : tipExt (sigmaHD z) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (hTre _ hσz))
    refine mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero 2 h1z)) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h, -⟩
    exact Complex.slitPlane_ne_zero htip h
  · intro z hz hzn
    have hσz : ‖sigmaHD z‖ < ρ0 := by
      have := hσ (x := z) (by rw [dist_eq_norm]; exact hzn.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rwa [hσ1, dist_zero_right] at this
    have htip : tipExt (sigmaHD z) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (hTre _ hσz))
    have htip_ne : tipExt (sigmaHD z) ≠ 0 := Complex.slitPlane_ne_zero htip
    have hH : hbarA aAmp (sInv z) = Hl z :=
      hHeq z (sing_subset hz) (hzn.trans_le (min_le_left _ _))
    have hq : qBd z = (tipExt (sigmaHD z))⁻¹ := qBd_eq_inv_tipExt_vir hz.1 (by linarith only [hσz, hρ04])
    have hcp : (qBd z) ^ (-(1 / 4 : ℂ)) = (tipExt (sigmaHD z)) ^ (1 / 4 : ℂ) := by
      rw [hq, Complex.cpow_def_of_ne_zero (inv_ne_zero htip_ne), Complex.cpow_def_of_ne_zero htip_ne,
        Complex.log_inv _ (Complex.slitPlane_arg_ne_pi htip)]
      congr 1; ring
    have hsqrt_ne : (1 - z) ^ (1 / 2 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero
        (one_sub_mem_slit hz.1 (ne_of_mem_sing hz).2.2)))
    unfold Gout
    rw [hH, hcp]
    dsimp only [Gh]
    field_simp

/-! ### 3. Involution identity `Gout(σ z) / Gout(z) = R(z)` (`cts:involution` (2), `cts:R-id`) -/

private lemma c_log_mul_re_pos_vir {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    Complex.log (u * v) = Complex.log u + Complex.log v := by
  have hau := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
  have hav := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv))
  exact Complex.log_mul_eq_add_log_iff
    (fun h => by rw [h] at hu; simp at hu) (fun h => by rw [h] at hv; simp at hv) |>.mpr
    ⟨by linarith only [hau.1, hav.1], by linarith only [hau.2, hav.2]⟩

/-- **`cts:involution` (2), involution identity (`cts:R-id`)**: on `Ω`,
`G_outer(σ z) / G_outer(z) = (1/(2√2)) z^{1/2} (1+z)^{7/2} (1-z)^{-1/2} qHat(z)^{1/2}`. -/
theorem gout_sigma_formula {z : ℂ} (hz : z ∈ halfDisc) :
    Gout (sigmaHD z) / Gout z =
      (1 / (2 * (√2 : ℝ) : ℂ)) * z ^ (1 / 2 : ℂ) * (1 + z) ^ (7 / 2 : ℂ) *
        (1 - z) ^ (-(1 / 2 : ℂ)) * (qHat z) ^ (1 / 2 : ℂ) := by
  have hz_mem := halfDisc_ne_special hz
  have hσ := sigmaHD_mem hz
  have hz_cl : z ∈ closure halfDisc := subset_closure hz
  have hs : sInv z ∈ closedStrip := strip_subset_closedStrip (sInv_mem_strip hz)
  have hhbar : hbarA aAmp (sInv (sigmaHD z)) = hbarA aAmp (sInv z) := by
    rw [sInv_sigma hz, hbarA_oneSub amp_aAmp hs]
  have hq : qBd z = qHat z := qBd_of_mem hz
  have hqσ : qBd (sigmaHD z) = (qHat z)⁻¹ := by
    rw [qBd_of_mem hσ, sigmaHD, qHat_sigma hz]
  have hqz_slit : qHat z ∈ Complex.slitPlane := qHat_mem_slit hz
  have hqz_ne : qHat z ≠ 0 := Complex.slitPlane_ne_zero hqz_slit
  have hz_re : 0 < z.re := hz.2
  have h1pz_re : 0 < (1 + z).re := by simp; linarith only [hz_re]
  have h1mz_re : 0 < (1 - z).re := re_one_sub_pos_cl hz_cl hz_mem.2.2
  have hz_ne : z ≠ 0 := fun h => by rw [h] at hz_re; simp at hz_re
  have h1pz_ne : 1 + z ≠ 0 := fun h => by rw [h] at h1pz_re; simp at h1pz_re
  have h1mz_ne : 1 - z ≠ 0 := fun h => by rw [h] at h1mz_re; simp at h1mz_re
  have hq_ratio : (qBd (sigmaHD z)) ^ (-(1 / 4 : ℂ)) / (qBd z) ^ (-(1 / 4 : ℂ)) =
      (qHat z) ^ (1 / 2 : ℂ) := by
    rw [hq, hqσ, Complex.cpow_def_of_ne_zero (inv_ne_zero hqz_ne),
      Complex.cpow_def_of_ne_zero hqz_ne, Complex.cpow_def_of_ne_zero hqz_ne,
      Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hqz_slit), ← Complex.exp_sub]
    congr 1; ring
  have h1mσ : 1 - sigmaHD z = 2 * z * (1 + z)⁻¹ := by unfold sigmaHD; field_simp; ring
  have h1pσ : 1 + sigmaHD z = 2 / (1 + z) := by unfold sigmaHD; field_simp; ring
  have h2z_re : 0 < ((2 : ℂ) * z).re := by simp; linarith only [hz_re]
  have h1pz_inv_re : 0 < (1 + z)⁻¹.re := by
    rw [Complex.inv_re]; exact div_pos h1pz_re (Complex.normSq_pos.mpr h1pz_ne)
  have h1pz_slit : 1 + z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl h1pz_re)
  have hlog_1mσ : Complex.log (1 - sigmaHD z) = Complex.log 2 + Complex.log z - Complex.log (1 + z) := by
    rw [h1mσ, c_log_mul_re_pos_vir h2z_re h1pz_inv_re,
      c_log_mul_re_pos_vir (by simp : 0 < ((2 : ℂ)).re) hz_re,
      Complex.log_inv _ (Complex.slitPlane_arg_ne_pi h1pz_slit)]
    ring
  have h1mσ_ne : 1 - sigmaHD z ≠ 0 := by
    rw [h1mσ]; exact mul_ne_zero (mul_ne_zero (by norm_num) hz_ne) (inv_ne_zero h1pz_ne)
  have hpow_part : ((1 - sigmaHD z) ^ (1 / 2 : ℂ) / (1 + sigmaHD z) ^ 2) /
      ((1 - z) ^ (1 / 2 : ℂ) / (1 + z) ^ 2) =
      (1 / (2 * (√2 : ℝ) : ℂ)) * z ^ (1 / 2 : ℂ) * (1 + z) ^ (7 / 2 : ℂ) * (1 - z) ^ (-(1 / 2 : ℂ)) := by
    have hsq2 : Complex.exp (Complex.log 2 * (1 / 2 : ℂ)) = (√2 : ℝ) := by
      calc Complex.exp (Complex.log 2 * (1 / 2 : ℂ))
          = ((2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
              rw [← Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]; norm_num
        _ = (((2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
              (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ)).symm
        _ = (√2 : ℝ) := by rw [← Real.sqrt_eq_rpow]
    have hsqrt2_sq : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have h1p_pow : (1 + z) ^ 2 = Complex.exp (2 * Complex.log (1 + z)) := by
      rw [show (2 : ℂ) * Complex.log (1 + z) = ((2 : ℕ) : ℂ) * Complex.log (1 + z) by norm_num,
        Complex.exp_nat_mul, Complex.exp_log h1pz_ne]
    rw [h1pσ, Complex.cpow_def_of_ne_zero h1mσ_ne, hlog_1mσ,
      Complex.cpow_def_of_ne_zero h1mz_ne, Complex.cpow_def_of_ne_zero hz_ne,
      Complex.cpow_def_of_ne_zero h1pz_ne, Complex.cpow_def_of_ne_zero h1mz_ne,
      div_pow, show (2 : ℂ) ^ 2 = 4 by norm_num, h1p_pow]
    have hlhs : Complex.exp ((Complex.log 2 + Complex.log z - Complex.log (1 + z)) * (1 / 2 : ℂ)) /
          (4 / Complex.exp (2 * Complex.log (1 + z))) /
          (Complex.exp (Complex.log (1 - z) * (1 / 2 : ℂ)) / Complex.exp (2 * Complex.log (1 + z))) =
        (Complex.exp (Complex.log 2 * (1 / 2 : ℂ)) / 4) *
          Complex.exp (Complex.log z * (1 / 2 : ℂ) + Complex.log (1 + z) * (7 / 2 : ℂ) +
            Complex.log (1 - z) * (-(1 / 2 : ℂ))) := by
      have hex1 : Complex.exp (2 * Complex.log (1 + z)) ≠ 0 := Complex.exp_ne_zero _
      have hex2 : Complex.exp (Complex.log (1 - z) * (1 / 2 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      field_simp
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hlhs, hsq2, Complex.exp_add, Complex.exp_add]
    have hcoeff : ((√2 : ℝ) : ℂ) / 4 = 1 / (2 * ((√2 : ℝ) : ℂ)) := by
      field_simp; rw [sq, hsqrt2_sq]; norm_num
    rw [hcoeff]; ring
  unfold Gout
  rw [hhbar]
  have hexp_ne : Complex.exp (hbarA aAmp (sInv z)) ≠ 0 := Complex.exp_ne_zero _
  calc (Complex.exp (hbarA aAmp (sInv z)) * (1 - sigmaHD z) ^ (1 / 2 : ℂ) /
          (1 + sigmaHD z) ^ 2 * qBd (sigmaHD z) ^ (-(1 / 4 : ℂ))) /
        (Complex.exp (hbarA aAmp (sInv z)) * (1 - z) ^ (1 / 2 : ℂ) /
          (1 + z) ^ 2 * qBd z ^ (-(1 / 4 : ℂ)))
      = (((1 - sigmaHD z) ^ (1 / 2 : ℂ) / (1 + sigmaHD z) ^ 2) /
          ((1 - z) ^ (1 / 2 : ℂ) / (1 + z) ^ 2)) *
          (qBd (sigmaHD z) ^ (-(1 / 4 : ℂ)) / qBd z ^ (-(1 / 4 : ℂ))) := by field_simp
    _ = _ := by rw [hpow_part, hq_ratio]

/-! ### 4. Full statement of `cts:involution` (Lemma C3) -/

/-- **`cts:involution` (Lemma C3 of `constant_term_slit_strip.tex`)**, complete statement:
preface (`ζ` biholomorphism, values at `0, 1, √2-1`, symmetries), (1) existence, normalization,
real symmetry, slit and arc moduli, holomorphic extension across `0`, holomorphic zero-free
extension of `G_outer/(1-z)^{1/2}` across `1`, two-sided log bounds near `1` and `±i`, and
uniqueness among outer functions, (2) involution identity `G_outer(σ z)/G_outer(z) = R(z)`,
and (3) boundary coupling `cts:coupling`. -/
theorem cts_involution :
    -- Preface: `ζ(z) = ((i-z)/(i+z))²`
    (Set.BijOn zetaHD halfDisc upperPlane ∧ DifferentiableOn ℂ zetaHD halfDisc ∧
      zetaHD 0 = 1 ∧ zetaHD 1 = -1 ∧ zetaHD (((√2 - 1 : ℝ) : ℂ)) = Complex.I ∧
      (∀ z ∈ halfDisc, zetaHD (starRingEnd ℂ z) = (starRingEnd ℂ (zetaHD z))⁻¹) ∧
      (∀ z ∈ halfDisc, zetaHD (sigmaHD z) = -(zetaHD z)⁻¹)) ∧
    -- (1) Existence, properties, extensions, two-sided endpoint bounds, and uniqueness of `G_outer`
    (DifferentiableOn ℂ Gout halfDisc ∧
      ContinuousOn Gout (closure halfDisc \ singPts) ∧
      (∀ z ∈ closure halfDisc \ singPts, Gout z ≠ 0) ∧
      Gout 0 = 1 ∧
      (∀ z ∈ halfDisc, Gout (starRingEnd ℂ z) = starRingEnd ℂ (Gout z)) ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, ‖Gout (Complex.I * (y : ℂ))‖ = Wslit y ∧
        ‖Gout (starRingEnd ℂ (wPt y))‖ = Wedge y) ∧
      (∃ (Gl : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ Gl (ball (0 : ℂ) ρ) ∧
        ∀ z ∈ closure halfDisc, ‖z‖ < ρ → Gout z = Gl z) ∧
      (∃ (Gh : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ Gh (ball (1 : ℂ) ρ) ∧
        (∀ z ∈ ball (1 : ℂ) ρ, Gh z ≠ 0) ∧
        ∀ z ∈ closure halfDisc \ singPts, ‖z - 1‖ < ρ → Gout z / (1 - z) ^ (1 / 2 : ℂ) = Gh z) ∧
      (∃ M r : ℝ, 0 < r ∧ ∀ z ∈ closure halfDisc, z ≠ 1 → ‖z - 1‖ < r →
        |Real.log ‖Gout z‖ - (1 / 2 : ℝ) * Real.log ‖1 - z‖| ≤ M) ∧
      (∃ M r : ℝ, 0 < r ∧ ∀ z ∈ closure halfDisc, z ≠ Complex.I → z ≠ -Complex.I →
        (‖z - Complex.I‖ < r ∨ ‖z + Complex.I‖ < r) →
        |Real.log ‖Gout z‖ + Real.log ‖1 + z ^ 2‖ -
          (1 / 2 : ℝ) * Real.log (1 + |Real.log ‖1 + z ^ 2‖|)| ≤ M) ∧
      (∀ G : ℂ → ℂ, DifferentiableOn ℂ G halfDisc → ContinuousOn G (closure halfDisc \ singPts) →
        (∀ z ∈ halfDisc, G z ≠ 0) → G 0 = 1 →
        (∀ z ∈ halfDisc, G (starRingEnd ℂ z) = starRingEnd ℂ (G z)) →
        (∀ y ∈ Ioo (0 : ℝ) 1, ‖G (Complex.I * (y : ℂ))‖ = Wslit y) →
        (∀ y ∈ Ioo (0 : ℝ) 1, ‖G (starRingEnd ℂ (wPt y))‖ = Wedge y) →
        (∃ M r : ℝ, 0 < r ∧ ∀ z ∈ halfDisc, ‖z - 1‖ < r →
          |Real.log ‖G z‖ - (1 / 2 : ℝ) * Real.log ‖1 - z‖| ≤ M) →
        (∃ M r : ℝ, 0 < r ∧ ∀ z ∈ halfDisc, (‖z - Complex.I‖ < r ∨ ‖z + Complex.I‖ < r) →
          |Real.log ‖G z‖| ≤ M * (1 + |Real.log ‖1 + z ^ 2‖|)) →
        ∀ z ∈ halfDisc, G z = Gout z)) ∧
    -- (2) Involution functional identity `cts:R-id`
    (∀ z ∈ halfDisc, Gout (sigmaHD z) / Gout z =
      (1 / (2 * (√2 : ℝ) : ℂ)) * z ^ (1 / 2 : ℂ) * (1 + z) ^ (7 / 2 : ℂ) *
        (1 - z) ^ (-(1 / 2 : ℂ)) * (qHat z) ^ (1 / 2 : ℂ)) ∧
    -- (3) Boundary coupling identity `cts:coupling`
    (∀ y ∈ Ioo (0 : ℝ) 1, Gout (Complex.I * (y : ℂ)) * Kedge y =
      Gout (starRingEnd ℂ (wPt y)) * wPt y * ((2 * y ^ 2 / (1 + y ^ 2) : ℝ) : ℂ)) := by
  obtain ⟨Gl, ρ, hρ, -, hGl_diff, hGl_eq⟩ := gout_local
  refine ⟨⟨zetaHD_bijOn, differentiableOn_zetaHD, zetaHD_zero, zetaHD_one, zetaHD_z0,
      fun z hz => zetaHD_conj hz.2, fun z hz => zetaHD_sigma hz.2⟩,
    ⟨gout_diff, gout_cont, fun z hz => gout_ne_zero hz, gout_zero, fun z hz => gout_conj hz,
      fun y hy => ⟨gout_modulus hy, gout_edge_modulus hy⟩,
      ⟨Gl, ρ, hρ, hGl_diff, hGl_eq⟩,
      gout_div_sqrt_local_one, gout_near_one_log_O1, gout_near_I_log_O1,
      fun G h1 h2 h3 h4 h5 h6 h7 h8 h9 => gout_unique h1 h2 h3 h4 h5 h6 h7 h8 h9⟩,
    fun z hz => gout_sigma_formula hz,
    fun y hy => gout_coupling hy⟩

end FormalResearch.ModularBootstrap.FiveTerm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gout_div_sqrt_local_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.gout_div_sqrt_local_one

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gout_sigma_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.gout_sigma_formula

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.cts_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.cts_involution
