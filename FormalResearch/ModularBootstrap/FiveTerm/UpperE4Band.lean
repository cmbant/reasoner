module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Amp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandClause
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma
public import FormalResearch.ModularBootstrap.Upper.Hankel.HankelOrderPSymm
public import FormalResearch.Complex.ConjSymmetry

/-!
# General-weight band clause of `E4Of D` (`chi1Of D ≤ x`; `ctu:upper-transfer`, `cts:regI-vdC`)

For any `D : UpperDatum`:

* `combAmpOf_mul_Rdel`: `combAmpOf D δ x * Rdel δ x = 8(1 - y²)/(y(1 + y²)² D.Wslit y) · ‖m_δ(e^{-iψ(x)})‖`;
* `band_identityOf`: at the real saddle `s_* = √(-a)` (`a < 0` small, `x = x'(a) = edgeF v > ξ_*`, `y = y(x)`),
  `ampB0Of D s_* a` is real, positive, and `2√(2π/(3x)) · (ampB0Of D s_* a).re / s_* = 8(1 - y²)/(y(1 + y²)² D.Wslit y)`;
* `ampBOf_saddle_modulus`: at `s_* = √(-a)`, `ampBOf D δ k F ψt (-s_*) a = conj (ampBOf D δ k F ψt s_* a)`, so
  `Re (evenPart (ampBOf D δ k F ψt · a) (-a)) = (ampBOf D δ k F ψt s_* a).re`, and its modulus comparison
  against `N · ‖m_δ(e^{-iψ(x)})‖` holds with error `O(σ²/(-a) + 1/k + (δ + 1/k + M)²)`;
* `upperCpre_band_chi1Of`: the exact band clause of `E4Of D` for `x ≥ chi1Of D P0 c d`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
open FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.Upper.Hankel

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip UpperE0 UpperE1 FormalResearch.EvenOddSplit

/-! ### 1. Hankel conjugation and band algebra -/

/-- Reflection symmetry of the order-`p` Hankel remainder: `ε_p(-z̄) = conj (ε_p(z))` for `Im z > 0`. -/
lemma hankelEpsOrd_neg_conj (p : ℕ) {z : ℂ} (hz : 0 < z.im) :
    hankelEpsOrd p (-starRingEnd ℂ z) = starRingEnd ℂ (hankelEpsOrd p z) := by
  have hw : 0 < (-Complex.I * z).re := by simp [hz]
  have h2w : 0 < (2 * (-Complex.I * z)).re := by simp [hz]
  have harg : (2 * (-Complex.I * z)).arg ≠ π := by
    intro h; have := Complex.arg_eq_pi_iff.mp h; linarith
  have h1 : -Complex.I * (-starRingEnd ℂ z) = starRingEnd ℂ (-Complex.I * z) := by
    simp [Complex.conj_I]
  have hRp : hankelRp p (-Complex.I * (-starRingEnd ℂ z)) = starRingEnd ℂ (hankelRp p (-Complex.I * z)) := by
    rw [h1]
    unfold hankelRp
    rw [besselKP_conj, Complex.exp_conj]
    have h12 : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by rw [one_div, map_inv₀, map_ofNat]
    have hcp := Complex.cpow_conj (2 * (-Complex.I * z)) (1 / 2 : ℂ) harg
    rw [h12] at hcp
    have hcp' : (2 * starRingEnd ℂ (-Complex.I * z)) ^ (1 / 2 : ℂ) =
        starRingEnd ℂ ((2 * (-Complex.I * z)) ^ (1 / 2 : ℂ)) := by
      have h2c : 2 * starRingEnd ℂ (-Complex.I * z) = starRingEnd ℂ (2 * (-Complex.I * z)) := by
        symm; rw [map_mul, map_ofNat]
      rw [h2c]
      simpa [Complex.conj_conj] using (congrArg (starRingEnd ℂ) hcp).symm
    rw [hcp', map_mul, map_mul]
  unfold hankelEpsOrd
  rw [hRp, map_div₀, map_sub, Complex.conj_ofReal]

/-- Two-sided band algebra allowing `1 - κ ≤ e ≤ 1 + κ` (for arbitrary Hankel order `p ≥ 0`). -/
lemma band_algebra_gen {Nm u e κ q μ R : ℝ} (hN : 0 ≤ Nm) (hu1 : 1 ≤ u) (hu2 : u ≤ 1 + μ) (hμ : 0 ≤ μ)
    (he1 : 1 - κ ≤ e) (he2 : e ≤ 1 + κ) (hκ : κ ≤ 1 / 2) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hκ0 : 0 ≤ κ)
    (hlo : Nm * (u * e) * (1 - q) ≤ R) (hhi : R ≤ Nm * (u * e)) : |R - Nm| ≤ Nm * (2 * μ + κ + q) := by
  have he0 : 0 ≤ e := by linarith
  have hue : u * e ≤ 1 + 2 * μ + κ := by
    have h1 : u * e ≤ (1 + μ) * (1 + κ) := mul_le_mul hu2 he2 he0 (by linarith)
    nlinarith only [h1, hμ, hκ, hκ0]
  have hue2 : 1 - κ ≤ u * e := by nlinarith only [hu1, he1, he0]
  rw [abs_le]
  constructor
  · have h1 : Nm * (1 - κ - q) ≤ Nm * (u * e) * (1 - q) := by
      have : (1 - κ - q) ≤ (u * e) * (1 - q) := by nlinarith only [hue2, hq, hq1, hκ0]
      calc Nm * (1 - κ - q) ≤ Nm * ((u * e) * (1 - q)) := mul_le_mul_of_nonneg_left this hN
        _ = _ := by ring
    nlinarith only [h1, hlo, mul_nonneg hN hμ]
  · have h1 : Nm * (u * e) ≤ Nm * (1 + 2 * μ + κ) := mul_le_mul_of_nonneg_left hue hN
    nlinarith only [h1, hhi, mul_nonneg hN hq]

private lemma neg_conj_cpow_neg_half_band {q : ℂ} (hq : q.im < 0) :
    (-starRingEnd ℂ q) ^ (-(1 / 2 : ℂ)) = Complex.I * starRingEnd ℂ (q ^ (-(1 / 2 : ℂ))) := by
  have hqne : q ≠ 0 := fun h => by rw [h, Complex.zero_im] at hq; linarith
  have hnqim : (-starRingEnd ℂ q).im < 0 := by simpa using hq
  have hnqne : -starRingEnd ℂ q ≠ 0 := fun h => by rw [h, Complex.zero_im] at hnqim; linarith
  set z₁ : ℂ := (-starRingEnd ℂ q) ^ (-(1 / 2 : ℂ)) with hz₁
  set z₂ : ℂ := Complex.I * starRingEnd ℂ (q ^ (-(1 / 2 : ℂ))) with hz₂
  have hsq : ∀ w : ℂ, w ≠ 0 → (w ^ (-(1 / 2 : ℂ))) ^ 2 = w⁻¹ := fun w hw => by
    rw [sq, ← Complex.cpow_add _ _ hw]; norm_num; rw [Complex.cpow_neg_one]
  have hz_sq : z₁ ^ 2 = z₂ ^ 2 := by
    rw [hz₁, hz₂, hsq _ hnqne, mul_pow, Complex.I_sq, ← map_pow, hsq _ hqne, map_inv₀]
    field_simp [hnqne, hqne]
  have hre : ∀ w : ℂ, w.im < 0 → 0 < (w ^ (-(1 / 2 : ℂ))).re ∧ 0 < (w ^ (-(1 / 2 : ℂ))).im := fun w hw => by
    have hwne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw; linarith
    have harg_neg : w.arg < 0 := Complex.arg_neg_iff.mpr hw
    have harg_gt : -π < w.arg := Complex.neg_pi_lt_arg w
    have hcp : w ^ (-(1 / 2 : ℂ)) = Complex.exp (-(1 / 2 : ℂ) * Complex.log w) := by
      rw [Complex.cpow_def_of_ne_zero hwne]; ring_nf
    rw [hcp, Complex.exp_re, Complex.exp_im]
    have him : (-(1 / 2 : ℂ) * Complex.log w).im = -(w.arg / 2) := by
      simp [Complex.log_im]; ring
    rw [him]
    exact ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩),
      mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩
  have h1 := (hre _ hnqim).1
  have h2 : 0 < z₂.re := by
    rw [hz₂]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.conj_im, neg_neg]
    exact (hre _ hq).2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz_sq with h | h
  · exact h
  · exfalso; have := congrArg Complex.re h; simp at this; linarith

/-! ### 2. Exact band identity and real-saddle modulus comparison for `ampBOf D` -/

/-- **General-weight band identity at the real saddle** (`a < 0` small, `s_* = √(-a)`):
`ampB0Of D s_* a` is real, strictly positive (bounded below by `b₀ > 0`), and
`2 √(2π/(3x)) (ampB0Of D s_* a).re / s_* = 8(1 - y²)/(y(1 + y²)² D.Wslit y)`. -/
theorem band_identityOf (D : UpperDatum) :
    ∃ r b₀ : ℝ, 0 < r ∧ 0 < b₀ ∧ ∀ a : ℝ, a < 0 → |a| < r →
      ∃ v : ℝ, 0 < v ∧ virV (√(-a) : ℂ) (a : ℂ) = (v : ℂ) ∧ edgeF v = (virXPrime (a : ℂ)).re ∧
        (deriv (fun t => virV t (a : ℂ)) (√(-a) : ℂ)).im = 0 ∧
        0 < (virXPrime (a : ℂ)).re ∧ (ampB0Of D (√(-a) : ℂ) (a : ℂ)).im = 0 ∧
        b₀ ≤ (ampB0Of D (√(-a) : ℂ) (a : ℂ)).re ∧
        2 * √(2 * π / (3 * (virXPrime (a : ℂ)).re)) * (ampB0Of D (√(-a) : ℂ) (a : ℂ)).re / √(-a) =
          8 * (1 - yOfX (virXPrime (a : ℂ)).re ^ 2) / (yOfX (virXPrime (a : ℂ)).re *
            (1 + yOfX (virXPrime (a : ℂ)).re ^ 2) ^ 2 * D.Wslit (yOfX (virXPrime (a : ℂ)).re)) := by
  obtain ⟨r₁, hr₁, hre⟩ := ampB0Of_real_edge D
  obtain ⟨r₂, C₂, hr₂, hC₂, hB0sm⟩ := ampB0Of_smooth D
  obtain ⟨hB0im, hB0re⟩ := ampB0Of_zero_zero_pos D
  set L : ℝ := (ampB0Of D 0 0).re with hLdef
  have hL : 0 < L := hB0re
  have hc0 : ContinuousAt (fun a : ℝ => (ampB0Of D (√(-a) : ℂ) (a : ℂ)).re) 0 := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ => (ampB0Of D p.1 p.2).re) ((0 : ℂ), (0 : ℂ)) :=
      Complex.continuous_re.continuousAt.comp (hB0sm 0 0 (by simpa using hr₂) (by simpa using hr₂)).2.continuousAt
    have h2 : ContinuousAt (fun a : ℝ => ((√(-a) : ℂ), (a : ℂ))) 0 :=
      (Complex.continuous_ofReal.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp continuousAt_neg)).prodMk
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ)))
    exact ContinuousAt.comp (g := fun p : ℂ × ℂ => (ampB0Of D p.1 p.2).re) (f := fun a : ℝ => ((√(-a) : ℂ), (a : ℂ)))
      (by simpa [Real.sqrt_zero] using h1) h2
  have hlow_ev : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), L / 2 < (ampB0Of D (√(-a) : ℂ) (a : ℂ)).re :=
    hc0.eventually (isOpen_Ioi.mem_nhds (by
      show L / 2 < (ampB0Of D (√(-0) : ℂ) ((0 : ℝ) : ℂ)).re
      simp [hLdef]; linarith))
  have hta : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (saddle_Vs_sq.and ((saddle_psi0SaddleOf_eq D.toOuterTipDatum).and ((hta.eventually virXPrime_conj).and hlow_ev)))
  set r : ℝ := min (min r₁ (r₁ ^ 2)) ε with hrdef
  have hrpos : 0 < r := lt_min (lt_min hr₁ (by positivity)) hε
  refine ⟨r, L / 2, hrpos, by positivity, fun a ha0 ha => ?_⟩
  have har1 : |a| < r₁ := ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have har2 : |a| < r₁ ^ 2 := ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have haε : a ∈ ball (0 : ℝ) ε := by rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact ha.trans_le (min_le_right _ _)
  obtain ⟨hVs_sad, hpsi_sad, hxc, hlow⟩ := hball a haε
  obtain ⟨v, hv, hV, hFv, hVs_im, hVs_pos, hVs_sq⟩ := hVs_sad ha0
  have hs0 : 0 < √(-a) := Real.sqrt_pos.mpr (by linarith)
  have hsr1 : √(-a) < r₁ := by rw [Real.sqrt_lt' hr₁]; rwa [abs_of_neg ha0] at har2
  obtain ⟨v', -, hV', hEq⟩ := hre (√(-a)) a har1 hs0 hsr1
  have hvv' : v' = v := Complex.ofReal_injective (hV'.symm.trans hV)
  rw [hvv'] at hEq
  have hx_im : (virXPrime (a : ℂ)).im = 0 := by
    rw [← Complex.conj_eq_iff_im]; simpa [Complex.conj_ofReal] using hxc.symm
  have hx_eq : virXPrime (a : ℂ) = (edgeF v : ℂ) := Complex.ext (by simp [hFv]) (by simp [hx_im])
  obtain ⟨-, hxOf, hF'⟩ := edge_chart_real hv
  have hy := lowerY_edgeF_mem hv
  have hxpos : 0 < edgeF v := by have := xOf_pos hy; rwa [hxOf] at this
  have hF'pos : 0 < edgeF' v := by rw [hF']; have := hy.1; positivity
  have hWpos : 0 < D.Wslit (lowerY (edgeF v)) := D.hWslit_pos _ hy
  have hpsi_eq : (√(-a) : ℂ) * psi0SaddleOf D.toOuterTipDatum (a : ℂ) = (D.thetaOut (lowerY (edgeF v)) : ℂ) := by
    have := hpsi_sad ha0
    rwa [← hFv] at this
  have hpow_cancel : (1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1) * ((edgeF v ^ (D.prob.w - 1) : ℝ) : ℂ) = 1 := by
    rw [hx_eq]; push_cast
    have hne : (edgeF v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hne)]
  have hexp_cancel : Complex.exp (Complex.I * (D.thetaOut (lowerY (edgeF v)) : ℂ)) *
      Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (√(-a) : ℂ))) = 1 := by
    rw [← Complex.exp_add, show Complex.I * (D.thetaOut (lowerY (edgeF v)) : ℂ) +
      -(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (√(-a) : ℂ)) =
      Complex.I * ((D.thetaOut (lowerY (edgeF v)) : ℂ) - (√(-a) : ℂ) * psi0SaddleOf D.toOuterTipDatum (a : ℂ)) by ring,
      hpsi_eq, sub_self, mul_zero, Complex.exp_zero]
  have hVs_c : deriv (fun t => virV t (a : ℂ)) (√(-a) : ℂ) =
      ((deriv (fun t => virV t (a : ℂ)) (√(-a) : ℂ)).re : ℂ) := Complex.ext rfl (by simpa using hVs_im)
  set Rval : ℝ := 4 * (1 - lowerY (edgeF v) ^ 2) / (1 + lowerY (edgeF v) ^ 2) ^ 2 *
    √(edgeF v * edgeF' v) / (lowerY (edgeF v) * D.Wslit (lowerY (edgeF v))) with hRval
  have hB0_real : ampB0Of D (√(-a) : ℂ) (a : ℂ) =
      ((Rval * √(√(-a)) * (deriv (fun t => virV t (a : ℂ)) (√(-a) : ℂ)).re : ℝ) : ℂ) := by
    rw [hEq]
    nth_rw 1 [hVs_c]
    have hmul : ((edgeF v ^ (D.prob.w - 1) * Rval : ℝ) : ℂ) = ((edgeF v ^ (D.prob.w - 1) : ℝ) : ℂ) * (Rval : ℂ) := by
      push_cast; ring
    rw [hmul]
    calc (1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1) * (((edgeF v ^ (D.prob.w - 1) : ℝ) : ℂ) * (Rval : ℂ)) *
          Complex.exp (Complex.I * (D.thetaOut (lowerY (edgeF v)) : ℂ)) *
          ((√(√(-a)) : ℝ) : ℂ) * ((deriv (fun t => virV t (a : ℂ)) (√(-a) : ℂ)).re : ℂ) *
          Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (√(-a) : ℂ)))
        = ((1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1) * ((edgeF v ^ (D.prob.w - 1) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (D.thetaOut (lowerY (edgeF v)) : ℂ)) *
            Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (√(-a) : ℂ)))) *
          ((Rval : ℂ) * ((√(√(-a)) : ℝ) : ℂ) * ((deriv (fun t => virV t (a : ℂ)) (√(-a) : ℂ)).re : ℂ)) := by ring
      _ = _ := by rw [hpow_cancel, hexp_cancel, one_mul, one_mul]; push_cast; ring
  refine ⟨v, hv, hV, hFv, hVs_im, by linarith [hFv, hxpos], by rw [hB0_real]; exact Complex.ofReal_im _, hlow.le, ?_⟩
  rw [hB0_real, Complex.ofReal_re, ← hFv]
  set s := √(-a)
  set w := (deriv (fun t => virV t (a : ℂ)) (s : ℂ)).re
  set x := edgeF v
  set y := lowerY x
  have hkey : √(2 * π / (3 * x)) * √(x * edgeF' v) * w = √s := by
    rw [← Real.sqrt_mul (by positivity), show w = √(w ^ 2) from (Real.sqrt_sq hVs_pos.le).symm,
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp; nlinarith only [hVs_sq]
  have hs2 : √s * √s = s := Real.mul_self_sqrt hs0.le
  have hsy : yOfX x = y := rfl
  rw [hsy, hRval]
  have hy0 : 0 < y := hy.1
  have h1y2 : 0 < 1 + y ^ 2 := by positivity
  have e1 : 2 * √(2 * π / (3 * x)) * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 * √(x * edgeF' v) / (y * D.Wslit y) * √s * w) / s =
      8 * (1 - y ^ 2) / (y * (1 + y ^ 2) ^ 2 * D.Wslit y) * ((√(2 * π / (3 * x)) * √(x * edgeF' v) * w) * √s) / s := by
    field_simp; ring
  rw [e1, hkey, hs2]
  field_simp

/-- **At the real saddle `s_* = √(-a)` (`a < 0` small), `ampBOf D` is conjugate-symmetric in `s`**
and compares directly against `N · ‖m_δ(e^{-iψ(x)})‖`. -/
theorem ampBOf_saddle_modulus (D : UpperDatum) :
    ∃ r δ₀ k₀ Cq Cε mσ b₀ : ℝ, 0 < r ∧ 0 < δ₀ ∧ 8 ≤ k₀ ∧ 0 < Cq ∧ 0 < Cε ∧ 0 < mσ ∧ 0 < b₀ ∧
      ∀ (a δ k M : ℝ) (F ψt : ℂ → ℂ), a < 0 → |a| < r → 0 < δ → δ < δ₀ → k₀ ≤ k → 0 ≤ M → M ≤ 1 / 8 →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
        (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
        ψt (a : ℂ) = ((psiUpOf D.toOuterStripDatum δ a : ℝ) : ℂ) →
        let σ := sigmaDelta δ a
        let x := (virXPrime (a : ℂ)).re
        let N := (ampB0Of D (√(-a) : ℂ) (a : ℂ)).re
        let m := ‖mEps δ (starRingEnd ℂ (wPt (yOfX x)))‖
        0 < σ ∧ σ ≤ δ / mσ ∧ 0 < x ∧ b₀ ≤ N ∧
        1 / 2 ≤ m * (1 + σ ^ 2 / (2 * (-a))) ∧
        2 * √(2 * π / (3 * x)) * N / √(-a) =
          8 * (1 - yOfX x ^ 2) / (yOfX x * (1 + yOfX x ^ 2) ^ 2 * D.Wslit (yOfX x)) ∧
        |(evenPart (fun s => ampBOf D δ k F ψt s (a : ℂ)) (-(a : ℂ))).re - N * m| ≤
          N * m * (2 * (σ ^ 2 / (2 * (-a))) + Cε / k + (Cq * δ + 2 * (Cε / k) + M) ^ 2 / 2) := by
  obtain ⟨rB, b₀, hrB, hb₀, hBid⟩ := band_identityOf D
  obtain ⟨r₁, δ₁, C₁, L₁, hr₁, hδ₁, hδ₁1, hC₁, hL₁, hroot⟩ := regRoot_lip
  obtain ⟨r₂, m₂, δ₂, C₂, hr₂, hm₂, hδ₂, hC₂, hquot⟩ := upperCfu_regularizer_quotient
  obtain ⟨r₃, m₃, δ₃, hr₃, hm₃, hδ₃, hσeq_all⟩ := sigmaDelta_eq_sigmaHol
  obtain ⟨r₅, m₅, M₅, hr₅, hm₅, hM₅, hpre⟩ := sigmaDelta_virV_preimage
  obtain ⟨ε₁, Lσ, hε₁, hLσ, hσlip⟩ := exists_sigmaHol_lip
  obtain ⟨R₂, Dmax, hR₂, hDmax, hchart⟩ := exists_ampChart
  obtain ⟨k₀, Cε, hk₀, hCε, hHbd⟩ := exists_hankelEpsOrd_ball_bound (D.prob.w - 1)
  obtain ⟨δη, hδη, hηsm⟩ := etaDelta_small_of_small (ε := min (min (m₂ * r₂) (m₃ * r₃)) (m₅ * r₅))
    (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  have hta : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  obtain ⟨εx, hεx, hxconj_all⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hta.eventually virXPrime_conj).and (saddle_psi0SaddleOf_eq D.toOuterTipDatum))
  set rcore : ℝ := min (min (min r₁ r₂) (min r₃ r₅)) (min (min ε₁ R₂) (min rB εx)) with hrcore
  have hrcore0 : 0 < rcore :=
    lt_min (lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₅)) (lt_min (lt_min hε₁ hR₂) (lt_min hrB hεx))
  set r : ℝ := min rcore (rcore ^ 2) with hrdef
  have hrpos : 0 < r := lt_min hrcore0 (by positivity)
  set δ₀ : ℝ := min (min (min δ₁ δ₂) (min δ₃ δη)) (min (1 / 20) (1 / (8 * C₂))) with hδ₀def
  have hδ₀0 : 0 < δ₀ :=
    lt_min (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδη)) (lt_min (by norm_num) (by positivity))
  set k₀' : ℝ := max k₀ (6 * Cε + 1) with hk₀'def
  refine ⟨r, δ₀, k₀', 3 * C₂ + 1 / 2, Cε, m₅, b₀, hrpos, hδ₀0, le_max_of_le_left hk₀, by positivity, hCε, hm₅, hb₀, ?_⟩
  intro a δ k M F ψt ha0 ha hδ hδδ hk hM0 hM8 hFd hFb hFh hFre hψa σ x N m
  have hk_bd : k₀ ≤ k := (le_max_left _ _).trans hk
  have hk_6C : 6 * Cε + 1 ≤ k := (le_max_right _ _).trans hk
  have hk0 : 0 < k := by linarith [hk₀, hk_bd]
  have hCεk_lt : Cε / k < 1 / 6 := by rw [div_lt_iff₀ hk0]; linarith [hCε]
  have hCεk_half : Cε / k ≤ 1 / 2 := by linarith
  have har : |a| < rcore := ha.trans_le (min_le_left _ _)
  have har2 : |a| < rcore ^ 2 := ha.trans_le (min_le_right _ _)
  set s : ℝ := √(-a) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hsr : s < rcore := by rw [hsdef, Real.sqrt_lt' hrcore0]; rwa [abs_of_neg ha0] at har2
  have hδ1 : δ < δ₁ := hδδ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ2 : δ < δ₂ := hδδ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδ3 : δ < δ₃ := hδδ.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδη' : δ < δη := hδδ.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ20 : δ < 1 / 20 := hδδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδC2 : δ < 1 / (8 * C₂) := hδδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hδ4 : δ < 1 / 4 := by linarith
  have hδ10 : δ < 1 / 10 := by linarith
  have hC2δ : C₂ * δ < 1 / 8 := by
    have := mul_lt_mul_of_pos_left hδC2 hC₂; rwa [show C₂ * (1 / (8 * C₂)) = 1 / 8 by field_simp] at this
  have hη0 : 0 < etaDelta δ := (etaDelta_mem hδ hδ4).1
  have hη_all := hηsm δ hδ hδη'
  have hη2 : etaDelta δ < m₂ * r₂ := hη_all.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hη3 : etaDelta δ < m₃ * r₃ := hη_all.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hη5 : etaDelta δ < m₅ * r₅ := hη_all.trans_le (min_le_right _ _)
  have ha1 : |a| < r₁ := har.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have ha2 : |a| < r₂ := har.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have ha3 : |a| < r₃ := har.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have ha5 : |a| < r₅ := har.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have haε1 : |a| < ε₁ := har.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have haR2 : |a| < R₂ := har.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have harB : |a| < rB := har.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have haεx : |a| < εx := har.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hs1 : s < r₁ := hsr.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hs2 : s < r₂ := hsr.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hsR2 : s < R₂ := hsr.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  obtain ⟨v, hv, hV, hFv, hVs_im, hxpos, hB0im, hNb₀, hBid_eq⟩ := hBid a ha0 harB
  obtain ⟨hxc, hpsi_sad⟩ := hxconj_all a (by rwa [mem_ball_zero_iff, Real.norm_eq_abs])
  have hx_im : (virXPrime (a : ℂ)).im = 0 := by
    rw [← Complex.conj_eq_iff_im]; simpa [Complex.conj_ofReal] using hxc.symm
  have hx_eq : virXPrime (a : ℂ) = (x : ℂ) := Complex.ext rfl hx_im
  have hxξ : xiStar < x := by
    change xiStar < (virXPrime (a : ℂ)).re
    rw [← hFv, ← edgeF_zero]; exact edgeF_strictMonoOn le_rfl hv.le hv
  have hy := lowerY_edgeF_mem hv
  set y : ℝ := yOfX x with hydef
  have hy_eq : y = lowerY (edgeF v) := by
    rw [hydef]; show yOfX (virXPrime (a : ℂ)).re = lowerY (edgeF v); rw [← hFv]; rfl
  have hy_mem : y ∈ Ioo 0 1 := by rw [hy_eq]; exact hy
  set b : ℂ := (v : ℂ) + Complex.I / 2 with hbdef
  have hVn : ‖virV (s : ℂ) (a : ℂ)‖ < 1 / 32 :=
    (hchart ((s : ℂ), (a : ℂ)) (by
      rw [Prod.norm_def, max_lt_iff, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hs0]; exact ⟨hsR2, haR2⟩)).1
  have hb_ball : b ∈ ball (Complex.I / 2) (1 / 32) := by
    rw [mem_ball_iff_norm, hbdef, add_sub_cancel_right, ← hV]; exact hVn
  obtain ⟨hσpos, -, -, -, hσ_ub⟩ := hpre a δ ha5 hη0 hη5
  have hσ_le : σ ≤ δ / m₅ := hσ_ub.trans (div_le_div_of_nonneg_right (etaDelta_le hδ hδ4) hm₅.le)
  have hσeq : (σ : ℂ) = sigmaHol ((a : ℂ), (((δ / (2 - δ) : ℝ)) : ℂ)) := hσeq_all a δ ha3 hδ hδ3 hη3
  obtain ⟨W, -, hW_all⟩ := hquot a δ ha2 hδ hδ2 hη2
  have hsmem2 : (s : ℂ) ∈ ball (0 : ℂ) r₂ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; exact hs2
  obtain ⟨hW1, hW_half, hW_id⟩ := hW_all (s : ℂ) hsmem2
  have hζ : zetaD b = starRingEnd ℂ (wPt y) := by
    rw [hy_eq]; have := zetaD_edge_eq_conj_wPt hy; rwa [(edge_chart_real hv).1] at this
  have hy_c : yVirC (virV (s : ℂ) (a : ℂ)) = (y : ℂ) := by rw [hV, hy_eq]; exact yVirC_ofReal_nonneg hv.le
  rw [hy_c] at hW_id
  have hρ_close : ‖regQuot δ σ s b - 1‖ ≤ ‖W (s : ℂ) - 1‖ :=
    regQuot_close hs0 hσpos.le hy_mem hδ (by linarith : δ < 1) hζ hW_id hW_half
  have h1ζ : 1 - zetaD b ≠ 0 := by
    rw [hζ]; intro h; have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.one_im, Complex.zero_im] at this
    have hwim : 0 < (wPt y).im := by rw [im_wPt]; have := hy_mem.1; positivity
    linarith
  have h2ζ : 1 - ((1 - δ : ℝ) : ℂ) * zetaD b ≠ 0 := by
    rw [hζ]; intro h; have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.mul_im, Complex.conj_im, Complex.conj_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_im, Complex.zero_im, zero_mul, add_zero] at this
    have hwim : 0 < (wPt y).im := by rw [im_wPt]; have := hy_mem.1; positivity
    have h1δ : 0 < 1 - δ := by linarith
    nlinarith only [this, mul_pos h1δ hwim]
  have hρ_norm : ‖regQuot δ σ s b‖ = ‖(s : ℂ) + σ * Complex.I‖ ^ (1 / 2 : ℝ) / √s * m := by
    rw [norm_regQuot h1ζ h2ζ, hζ]
  have hrat_I := norm_add_I_ratio (σ := σ) hs0
  have hs_sq : s ^ 2 = -a := Real.sq_sqrt (by linarith)
  have hm_lower : 1 / 2 ≤ m * (1 + σ ^ 2 / (2 * (-a))) := by
    have h1 : 1 / 2 ≤ ‖regQuot δ σ s b‖ := by
      have := abs_norm_sub_norm_le (regQuot δ σ s b) 1
      rw [norm_one] at this
      have hle := (abs_le.mp (this.trans (hρ_close.trans hW_half.le))).1
      linarith
    rw [hρ_norm] at h1
    have h2 : ‖(s : ℂ) + σ * Complex.I‖ ^ (1 / 2 : ℝ) / √s * m ≤ (1 + σ ^ 2 / (2 * (-a))) * m := by
      rw [← hs_sq]; exact mul_le_mul_of_nonneg_right hrat_I.2 (norm_nonneg _)
    linarith
  -- Step A: conjugate symmetry `ampBOf D δ k F ψt (-s) a = conj (ampBOf D δ k F ψt s a)`
  have hsn1 : ‖(s : ℂ)‖ < r₁ := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  have han1 : ‖(a : ℂ)‖ < r₁ := by rwa [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨-, hqim_pos, -, -, hq_pos, -, -⟩ := hroot δ hδ.le hδ1 (s : ℂ) (a : ℂ) hsn1 han1
  obtain ⟨-, -, -, -, hq_neg, -, -⟩ := hroot δ hδ.le hδ1 (-(s : ℂ)) (a : ℂ) (by rwa [norm_neg]) han1
  rw [← hσeq] at hq_pos hq_neg
  have hZ1 : zetaDRefl (virV (s : ℂ) (a : ℂ)) = starRingEnd ℂ (zetaD b) := by
    rw [hV]; unfold zetaDRefl; rw [Complex.conj_ofReal, hbdef]
  have hQ_neg : regQ δ (-(s : ℂ)) (a : ℂ) = -starRingEnd ℂ (regQ δ (s : ℂ) (a : ℂ)) := by
    have hZ2 : zetaDRefl (virV (-(s : ℂ)) (a : ℂ)) = zetaD b := by
      rw [virV_neg, hV]; unfold zetaDRefl
      have hc : starRingEnd ℂ (-(v : ℂ)) = -(v : ℂ) := by simp
      rw [hc, zetaD_edge_neg v, Complex.conj_conj, hbdef]
    rw [hZ1] at hq_pos; rw [hZ2] at hq_neg
    have hconj_pos := congrArg (starRingEnd ℂ) hq_pos
    simp only [map_mul, map_add, map_sub, map_one, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj] at hconj_pos
    have hne : (-(s : ℂ) + (σ : ℂ) * Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hmul : (-(s : ℂ) + (σ : ℂ) * Complex.I) * regQ δ (-(s : ℂ)) (a : ℂ) =
        (-(s : ℂ) + (σ : ℂ) * Complex.I) * (-starRingEnd ℂ (regQ δ (s : ℂ) (a : ℂ))) := by
      rw [← hq_neg, hconj_pos]; ring
    exact mul_left_cancel₀ hne hmul
  have hR_neg : regR δ (-(s : ℂ)) (a : ℂ) = Complex.I * starRingEnd ℂ (regR δ (s : ℂ) (a : ℂ)) := by
    unfold regR; rw [hQ_neg]
    exact neg_conj_cpow_neg_half_band (by linarith only [hqim_pos, regKappa_pos])
  have hS_neg : starRingEnd ℂ (UpperE3.smoothAmpOf D F k (starRingEnd ℂ (virV (-(s : ℂ)) (a : ℂ)) + Complex.I / 2)) =
      (-Complex.I) * UpperE3.smoothAmpOf D F k b := by
    rw [virV_neg, hV]
    have hc : starRingEnd ℂ (-(v : ℂ)) = -(v : ℂ) := by simp
    rw [hc]
    have hnegb : -(v : ℂ) + Complex.I / 2 = -starRingEnd ℂ b := by
      apply Complex.ext <;> simp [hbdef, Complex.div_ofNat]
    have hsm : UpperE3.smoothAmpOf D F k (-(v : ℂ) + Complex.I / 2) =
        Complex.I * starRingEnd ℂ (UpperE3.smoothAmpOf D F k b) := by
      unfold UpperE3.smoothAmpOf UpperE3.ampF4Ord
      have h1 : D.ampFix (-(v : ℂ) + Complex.I / 2) = starRingEnd ℂ (D.ampFix b) := ampFixOf_edge_neg D v
      have h2 : (-Complex.I * (-(v : ℂ) + Complex.I / 2)) ^ (D.prob.w - 1) =
          starRingEnd ℂ ((-Complex.I * b) ^ (D.prob.w - 1)) := by
        rw [hnegb, map_pow, map_mul, map_neg, Complex.conj_I]; ring
      have h3 : (-(v : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) = Complex.I * starRingEnd ℂ (b ^ (1 / 2 : ℂ)) := by
        rw [hnegb]; exact FormalResearch.ConjSymmetry.neg_conj_cpow_half (by simp [hbdef])
      have h4 : Complex.exp (F (-(v : ℂ) + Complex.I / 2)) = starRingEnd ℂ (Complex.exp (F b)) := by
        rw [hnegb, hFh b hb_ball, Complex.exp_conj]
      have h5 : 1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * (-(v : ℂ) + Complex.I / 2)) =
          starRingEnd ℂ (1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b)) := by
        have hkb : (k : ℂ) * (-(v : ℂ) + Complex.I / 2) = -starRingEnd ℂ ((k : ℂ) * b) := by
          rw [hnegb, map_mul, Complex.conj_ofReal]; ring
        have hkim : 0 < ((k : ℂ) * b).im := by rw [Complex.im_ofReal_mul]; simp [hbdef]; positivity
        rw [hkb, hankelEpsOrd_neg_conj (D.prob.w - 1) hkim, map_add, map_one]
      rw [h1, h2, h3, h4, h5]
      simp only [map_mul]; ring
    rw [hsm, map_mul, Complex.conj_I, Complex.conj_conj]
  have hRS_neg : regR δ (-(s : ℂ)) (a : ℂ) *
      starRingEnd ℂ (UpperE3.smoothAmpOf D F k (starRingEnd ℂ (virV (-(s : ℂ)) (a : ℂ)) + Complex.I / 2)) =
      starRingEnd ℂ (regR δ (s : ℂ) (a : ℂ) *
        starRingEnd ℂ (UpperE3.smoothAmpOf D F k (starRingEnd ℂ (virV (s : ℂ) (a : ℂ)) + Complex.I / 2))) := by
    rw [hR_neg, hS_neg, hV, Complex.conj_ofReal, ← hbdef, map_mul, Complex.conj_conj]
    calc Complex.I * starRingEnd ℂ (regR δ (s : ℂ) (a : ℂ)) * (-Complex.I * UpperE3.smoothAmpOf D F k b)
        = -(Complex.I ^ 2) * (starRingEnd ℂ (regR δ (s : ℂ) (a : ℂ)) * UpperE3.smoothAmpOf D F k b) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hX_conj : (1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1) = starRingEnd ℂ ((1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1)) := by
    rw [hx_eq, map_pow, map_div₀, map_one, Complex.conj_ofReal]
  have hD_conj : deriv (fun t => virV t (a : ℂ)) (-(s : ℂ)) =
      starRingEnd ℂ (deriv (fun t => virV t (a : ℂ)) (s : ℂ)) := by
    rw [deriv_virV_neg]; exact (Complex.conj_eq_iff_im.mpr hVs_im).symm
  have hE_conj : Complex.exp (-(Complex.I * ψt (a : ℂ) * (-(s : ℂ)))) =
      starRingEnd ℂ (Complex.exp (-(Complex.I * ψt (a : ℂ) * (s : ℂ)))) := by
    rw [hψa, ← Complex.exp_conj]; congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  have hamp_neg : ampBOf D δ k F ψt (-(s : ℂ)) (a : ℂ) = starRingEnd ℂ (ampBOf D δ k F ψt (s : ℂ) (a : ℂ)) := by
    unfold ampBOf
    rw [mul_assoc ((1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1)), hRS_neg, hD_conj, hE_conj]
    nth_rw 1 [hX_conj]
    simp only [map_mul]; ring
  have hev_re : (evenPart (fun t => ampBOf D δ k F ψt t (a : ℂ)) (-(a : ℂ))).re =
      (ampBOf D δ k F ψt (s : ℂ) (a : ℂ)).re := by
    have hq : -(a : ℂ) = (s : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, hs_sq]; push_cast; ring
    rw [hq, evenPart_sq]
    unfold evenKernel
    dsimp only
    rw [hamp_neg, Complex.add_conj]
    simp
  -- Step B: factor `ampBOf D δ k F ψt s a = N * (u * exp (I * ϑ))`
  have hR_ratio : regR δ (s : ℂ) (a : ℂ) = regR 0 (s : ℂ) (a : ℂ) * regQuot δ σ s b := by
    have hfac := regR_factor (σ := σ) (δ := δ) (s := (s : ℂ)) (a := (a : ℂ))
      (by simpa using neg_lt_zero.mpr hσpos) (by linarith only [hqim_pos, regKappa_pos]) hq_pos
    have hslit := one_sub_one_sub_delta_zetaD_mem_slitPlane (b := b) hδ hδ4
      (by rw [hbdef]; simp) (by rw [hbdef]; simp; exact hη0)
    have h12 : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by rw [map_neg, map_div₀, map_one, map_ofNat]
    have hcp2 : (1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV (s : ℂ) (a : ℂ))) ^ (-(1 / 2 : ℂ)) =
        starRingEnd ℂ ((1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ))) := by
      have h := Complex.cpow_conj _ (-(1 / 2 : ℂ)) (Complex.mem_slitPlane_iff_arg.mp hslit).1
      rw [h12] at h
      rw [hZ1, show 1 - ((1 - δ : ℝ) : ℂ) * starRingEnd ℂ (zetaD b) =
        starRingEnd ℂ (1 - ((1 - δ : ℝ) : ℂ) * zetaD b) by simp]
      simpa [Complex.conj_conj] using (congrArg (starRingEnd ℂ) h).symm
    have hsσ_ne : (s : ℂ) + (σ : ℂ) * Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hcp_cancel : ((s : ℂ) + (σ : ℂ) * Complex.I) ^ (1 / 2 : ℂ) *
        ((s : ℂ) + (σ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) = 1 := by
      rw [← Complex.cpow_add _ _ hsσ_ne]; norm_num
    have hRδ_eq : regR δ (s : ℂ) (a : ℂ) =
        ((s : ℂ) + (σ : ℂ) * Complex.I) ^ (1 / 2 : ℂ) *
          starRingEnd ℂ ((1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ))) := by
      calc regR δ (s : ℂ) (a : ℂ) =
            ((s : ℂ) + (σ : ℂ) * Complex.I) ^ (1 / 2 : ℂ) *
              (((s : ℂ) + (σ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * regR δ (s : ℂ) (a : ℂ)) := by
            rw [← mul_assoc, hcp_cancel, one_mul]
        _ = _ := by rw [← hfac, hcp2]
    -- `regR 0 s a = conj ((1 - zetaD b)^(-1/2)) * √s`
    obtain ⟨-, hqim0, -, -, hq0, -, -⟩ := hroot 0 le_rfl hδ₁ (s : ℂ) (a : ℂ) hsn1 han1
    have hσ0 := (hσlip (a : ℂ) 0 (by rwa [Complex.norm_real, Real.norm_eq_abs]) (by simpa using hε₁)).1
    have e0 : (((0 / (2 - 0) : ℝ)) : ℂ) = 0 := by norm_num
    rw [e0, hσ0, zero_mul, add_zero, sub_zero, Complex.ofReal_one, one_mul, hZ1] at hq0
    have hcw : starRingEnd ℂ (1 - zetaD b) = (s : ℂ) * regQ 0 (s : ℂ) (a : ℂ) := by
      simpa [map_sub, map_one] using hq0
    have hqim0' : (regQ 0 (s : ℂ) (a : ℂ)).im < 0 := by linarith only [hqim0, regKappa_pos]
    have hcw_im : (starRingEnd ℂ (1 - zetaD b)).im < 0 := by
      rw [hcw, Complex.im_ofReal_mul]; exact mul_neg_of_pos_of_neg hs0 hqim0'
    have hw_arg : (1 - zetaD b).arg ≠ π := by
      intro h; have := (Complex.arg_eq_pi_iff.mp h).2; simp only [Complex.conj_im] at hcw_im; linarith only [this, hcw_im]
    have hcp0 : starRingEnd ℂ ((1 - zetaD b) ^ (-(1 / 2 : ℂ))) = (s : ℂ) ^ (-(1 / 2 : ℂ)) * regR 0 (s : ℂ) (a : ℂ) := by
      have hc := Complex.cpow_conj (1 - zetaD b) (-(1 / 2 : ℂ)) hw_arg
      rw [h12] at hc
      have h' : starRingEnd ℂ ((1 - zetaD b) ^ (-(1 / 2 : ℂ))) = (starRingEnd ℂ (1 - zetaD b)) ^ (-(1 / 2 : ℂ)) := by
        simpa [Complex.conj_conj] using congrArg (starRingEnd ℂ) hc
      rw [h', hcw]
      unfold regR
      have hargs : ((s : ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg hs0.le
      exact Complex.mul_cpow ⟨by rw [hargs, zero_add]; exact Complex.neg_pi_lt_arg _, by
        rw [hargs, zero_add]; exact Complex.arg_le_pi _⟩ _
    have hsq_s : (s : ℂ) ^ (-(1 / 2 : ℂ)) * ((√s : ℝ) : ℂ) = 1 := by
      rw [Complex.cpow_neg, ← b0_ofReal_cpow_half hs0.le]
      exact inv_mul_cancel₀ (by rw [Complex.cpow_def_of_ne_zero hsne]; exact Complex.exp_ne_zero _)
    have hR0_eq : regR 0 (s : ℂ) (a : ℂ) = starRingEnd ℂ ((1 - zetaD b) ^ (-(1 / 2 : ℂ))) * ((√s : ℝ) : ℂ) := by
      rw [hcp0, mul_assoc, mul_comm (regR 0 (s : ℂ) (a : ℂ)), ← mul_assoc, hsq_s, one_mul]
    have h1ζ_cancel : (1 - zetaD b) ^ (-(1 / 2 : ℂ)) * (1 - zetaD b) ^ (1 / 2 : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ h1ζ]; norm_num
    have hsq_ne : ((√s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs0).ne'
    rw [hRδ_eq, hR0_eq]
    unfold regQuot
    rw [map_mul]
    calc ((s : ℂ) + (σ : ℂ) * Complex.I) ^ (1 / 2 : ℂ) *
          starRingEnd ℂ ((1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ)))
        = (((√s : ℝ) : ℂ) / ((√s : ℝ) : ℂ)) * ((s : ℂ) + (σ : ℂ) * Complex.I) ^ (1 / 2 : ℂ) *
          (starRingEnd ℂ ((1 - zetaD b) ^ (-(1 / 2 : ℂ)) * (1 - zetaD b) ^ (1 / 2 : ℂ))) *
          starRingEnd ℂ ((1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ))) := by
          rw [div_self hsq_ne, h1ζ_cancel, map_one, one_mul, mul_one]
      _ = _ := by rw [map_mul]; ring
  set u : ℂ := regQuot δ σ s b * starRingEnd ℂ (1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b)) with hudef
  set ϑ : ℝ := s * ((psi0SaddleOf D.toOuterTipDatum (a : ℂ)).re - psiUpOf D.toOuterStripDatum δ a) - (F b).im with hϑdef
  have hpsi_sad_eq : (s : ℂ) * psi0SaddleOf D.toOuterTipDatum (a : ℂ) = (D.thetaOut y : ℂ) := hpsi_sad ha0
  have hpsi0_im : (psi0SaddleOf D.toOuterTipDatum (a : ℂ)).im = 0 := by
    have := congrArg Complex.im hpsi_sad_eq
    simp only [Complex.im_ofReal_mul, Complex.ofReal_im] at this
    exact (mul_eq_zero.mp this).resolve_left hs0.ne'
  have hpsi0_c : psi0SaddleOf D.toOuterTipDatum (a : ℂ) = ((psi0SaddleOf D.toOuterTipDatum (a : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simpa using hpsi0_im)
  have hFc : F b = ((F b).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hbdef, hFre v]
  have hphase : starRingEnd ℂ (Complex.exp (F b)) *
      Complex.exp (Complex.I * (s : ℂ) * (psi0SaddleOf D.toOuterTipDatum (a : ℂ) - ((psiUpOf D.toOuterStripDatum δ a : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (ϑ : ℂ)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    rw [hpsi0_c, hϑdef]
    conv_lhs => rw [hFc]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hB0c : ampB0Of D (s : ℂ) (a : ℂ) = (N : ℂ) := Complex.ext rfl (by simpa using hB0im)
  have hBeq : ampBOf D δ k F ψt (s : ℂ) (a : ℂ) = (N : ℂ) * (u * Complex.exp (Complex.I * (ϑ : ℂ))) := by
    rw [← hB0c]
    unfold ampBOf ampB0Of ampB0OfFields UpperE3.smoothAmpOf smoothAmp0OfFields UpperE3.ampF4Ord
    rw [hV, Complex.conj_ofReal, ← hbdef, hR_ratio, hψa]
    have hsm_mul : D.ampFix b * Complex.exp (F b) * (-Complex.I * b) ^ (D.prob.w - 1) * b ^ (1 / 2 : ℂ) *
        (1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b)) =
        (D.ampFix b * (-Complex.I * b) ^ (D.prob.w - 1) * b ^ (1 / 2 : ℂ)) *
          (Complex.exp (F b) * (1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b))) := by ring
    have hexp_mul : Complex.exp (-(Complex.I * ((psiUpOf D.toOuterStripDatum δ a : ℝ) : ℂ) * (s : ℂ))) =
        Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (s : ℂ))) *
          Complex.exp (Complex.I * (s : ℂ) * (psi0SaddleOf D.toOuterTipDatum (a : ℂ) -
            ((psiUpOf D.toOuterStripDatum δ a : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hsm_mul, hexp_mul, ← hphase, hudef]
    simp only [map_mul, psi0SaddleOf]
    ring
  -- Bounds on `‖u - 1‖`, `‖u‖`, and `|ϑ|`
  obtain ⟨hHε, hH32⟩ := hHbd hk_bd b hb_ball
  have hu1 : ‖u - 1‖ ≤ 3 / 2 * C₂ * δ + Cε / k := by
    have e : u - 1 = (regQuot δ σ s b - 1) * starRingEnd ℂ (1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b)) +
        starRingEnd ℂ (hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b)) := by
      rw [hudef, map_add, map_one]; ring
    rw [e]
    calc ‖(regQuot δ σ s b - 1) * starRingEnd ℂ (1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b)) +
          starRingEnd ℂ (hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b))‖
        ≤ ‖regQuot δ σ s b - 1‖ * ‖starRingEnd ℂ (1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b))‖ +
          ‖starRingEnd ℂ (hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b))‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ (C₂ * δ) * (3 / 2) + Cε / k := by
          rw [Complex.norm_conj, Complex.norm_conj]
          exact add_le_add (mul_le_mul (hρ_close.trans hW1) hH32 (norm_nonneg _) (by positivity)) hHε
      _ = 3 / 2 * C₂ * δ + Cε / k := by ring
  have hu0 : u ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, norm_one] at hu1
    linarith [hC2δ, hCεk_lt]
  have hϑ_bd : |ϑ| ≤ δ / 2 + M := by
    have hFim : |(F b).im| ≤ M := (Complex.abs_im_le_norm _).trans (hFb b hb_ball)
    have hpsi_diff : s * ((psi0SaddleOf D.toOuterTipDatum (a : ℂ)).re - psiUpOf D.toOuterStripDatum δ a) =
        (1 / 2) * (Real.arctan ((1 - δ) * y) - Real.arctan y) := by
      have h1 : s * (psi0SaddleOf D.toOuterTipDatum (a : ℂ)).re = D.thetaOut y := by
        have := congrArg Complex.re hpsi_sad_eq
        simpa [Complex.re_ofReal_mul] using this
      have h2 : s * psiUpOf D.toOuterStripDatum δ a = -D.toOuterStripDatum.dphi δ x := by
        show s * (-D.toOuterStripDatum.dphi δ x / s) = -D.toOuterStripDatum.dphi δ x
        field_simp [hs0.ne']
      have h3 : D.toOuterStripDatum.dphi δ x = -D.thetaOut y + (1 / 2) * (Real.arctan ((1 - δ) * y) - Real.arctan y) := by
        unfold OuterStripDatum.dphi; rw [← D.toOuterStripDatum.thetaOut_yOfX hxξ]
      linarith only [h1, h2, h3]
    have harctan : |Real.arctan ((1 - δ) * y) - Real.arctan y| ≤ δ := by
      have hlip : ∀ t : ℝ, ‖deriv Real.arctan t‖ ≤ 1 := fun t => by
        rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by nlinarith only [sq_nonneg t]) (by positivity)
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => Real.differentiableAt_arctan t)
        (fun t _ => hlip t) convex_univ (mem_univ y) (mem_univ ((1 - δ) * y))
      simp only [Real.norm_eq_abs] at hmv
      refine hmv.trans ?_
      rw [show (1 - δ) * y - y = -(δ * y) by ring, abs_neg, abs_mul, abs_of_pos hδ, abs_of_pos hy_mem.1]
      nlinarith only [hy_mem.2, hδ]
    rw [hϑdef]
    refine (abs_sub _ _).trans (add_le_add ?_ hFim)
    rw [hpsi_diff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hN0 : 0 < N := lt_of_lt_of_le hb₀ hNb₀
  obtain ⟨hlo, hhi⟩ := re_mul_exp_I_bounds hu0 ϑ
  have hQ_le : 2 * ‖u - 1‖ + |ϑ| ≤ (3 * C₂ + 1 / 2) * δ + 2 * (Cε / k) + M := by linarith [hu1, hϑ_bd]
  have hQ_lt1 : ((3 * C₂ + 1 / 2) * δ + 2 * (Cε / k) + M) ^ 2 / 2 ≤ 1 := by
    have h1 : (3 * C₂ + 1 / 2) * δ + 2 * (Cε / k) + M ≤ 1 := by linarith [hC2δ, hδ20, hCεk_lt, hM8]
    have h0 : 0 ≤ (3 * C₂ + 1 / 2) * δ + 2 * (Cε / k) + M := by positivity
    nlinarith only [h0, h1]
  have hlo' : N * ‖u‖ * (1 - ((3 * C₂ + 1 / 2) * δ + 2 * (Cε / k) + M) ^ 2 / 2) ≤
      (ampBOf D δ k F ψt (s : ℂ) (a : ℂ)).re := by
    rw [hBeq, Complex.re_ofReal_mul]
    have hsq : (2 * ‖u - 1‖ + |ϑ|) ^ 2 ≤ ((3 * C₂ + 1 / 2) * δ + 2 * (Cε / k) + M) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hQ_le 2
    have h1 : ‖u‖ * (1 - ((3 * C₂ + 1 / 2) * δ + 2 * (Cε / k) + M) ^ 2 / 2) ≤
        (u * Complex.exp (Complex.I * (ϑ : ℂ))).re :=
      (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans hlo
    calc N * ‖u‖ * _ = N * (‖u‖ * _) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hN0.le
  have hhi' : (ampBOf D δ k F ψt (s : ℂ) (a : ℂ)).re ≤ N * ‖u‖ := by
    rw [hBeq, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left hhi hN0.le
  have hun : ‖u‖ = m * (‖(s : ℂ) + σ * Complex.I‖ ^ (1 / 2 : ℝ) / √s *
      ‖1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b)‖) := by
    rw [hudef, norm_mul, Complex.norm_conj, hρ_norm]; ring
  have he1 : 1 - Cε / k ≤ ‖1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b)‖ := by
    have := abs_norm_sub_norm_le (1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b)) 1
    rw [add_sub_cancel_left, norm_one] at this
    linarith [(abs_le.mp (this.trans hHε)).1]
  have he2 : ‖1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b)‖ ≤ 1 + Cε / k := by
    have := norm_add_le (1 : ℂ) (hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b))
    rw [norm_one] at this; linarith
  have hband := band_algebra_gen (Nm := N * m) (u := ‖(s : ℂ) + σ * Complex.I‖ ^ (1 / 2 : ℝ) / √s)
    (e := ‖1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b)‖) (κ := Cε / k)
    (q := ((3 * C₂ + 1 / 2) * δ + 2 * (Cε / k) + M) ^ 2 / 2) (μ := σ ^ 2 / (2 * (-a)))
    (R := (ampBOf D δ k F ψt (s : ℂ) (a : ℂ)).re)
    (mul_nonneg hN0.le (norm_nonneg _)) hrat_I.1 (by rw [← hs_sq]; exact hrat_I.2)
    (div_nonneg (sq_nonneg σ) (by linarith only [ha0]))
    he1 he2 hCεk_half (by positivity) hQ_lt1 (by positivity)
    (by rw [hun] at hlo'; linarith) (by rw [hun] at hhi'; linarith)
  refine ⟨hσpos, hσ_le, hxpos, hNb₀, hm_lower, hBid_eq, ?_⟩
  rw [hev_re]
  exact hband

/-! ### 3. The exact band clause `upperCpre_band_chi1Of D` -/

lemma tauHatOf_ge_of_le (D : OuterTipDatum) {P0 : CutoffParams} {c y x CΨ : ℝ} (hc : 0 < c) (hy : xiStar < y)
    (hyx : y ≤ x) (hΨ : ∀ τ : ℝ, 0 < τ → |psiDeltaOf D (delta P0 c) τ| ≤ CΨ) :
    tauHatOf D P0 c y - 2 * CΨ / c ≤ tauHatOf D P0 c x := by
  have hy0 : 0 < y := lt_trans xiStar_pos hy
  have hx0 : 0 < x := lt_of_lt_of_le hy0 hyx
  have hτy : 0 < langerTau y := langerTau_pos_of_gt hy
  have hτx : 0 < langerTau x := langerTau_pos_of_gt (lt_of_lt_of_le hy hyx)
  have hmono : langerTau y ≤ langerTau x := langerTau_strictMonoOn.monotoneOn (Set.mem_Ioi.2 hy0) (Set.mem_Ioi.2 hx0) hyx
  have h1 := (abs_le.mp (hΨ _ hτy)).2
  have h2 := (abs_le.mp (hΨ _ hτx)).1
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  have h1' : c⁻¹ * psiDeltaOf D (delta P0 c) (langerTau y) ≤ c⁻¹ * CΨ := mul_le_mul_of_nonneg_left h1 hci.le
  have h2' : c⁻¹ * (-CΨ) ≤ c⁻¹ * psiDeltaOf D (delta P0 c) (langerTau x) := mul_le_mul_of_nonneg_left h2 hci.le
  have e : 2 * CΨ / c = c⁻¹ * CΨ + c⁻¹ * CΨ := by ring
  show langerTau y + c⁻¹ * psiDeltaOf D (delta P0 c) (langerTau y) - 2 * CΨ / c ≤
    langerTau x + c⁻¹ * psiDeltaOf D (delta P0 c) (langerTau x)
  rw [e]
  linarith only [hmono, h1', h2']

/-- **The band clause of `E4Of D`** for `x ∈ (ξ_*, ξ_* + r_x)` with `κ_comb σ̂^{(D)}(x) ≥ |a_1|/2`
(`ctu:upper-transfer`, `cts:regI-vdC`). -/
theorem upperCpre_bandOf (D : UpperDatum) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ α : ℝ, 0 < α → ∃ rx : ℝ, 0 < rx ∧
      ∀ Kδ CM CΨ Ψ : ℝ, 0 < Kδ → 0 < CM → 0 < CΨ → 0 ≤ Ψ → ∃ C c₀ : ℝ, 0 < C ∧ 1 < c₀ ∧
        ∀ (P0 : CutoffParams) (c x M : ℝ) (F ψt : ℂ → ℂ), P0.Kδ = Kδ → c₀ ≤ c → 0 ≤ M → M ≤ CM * lam c →
          DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
          (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
          (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
          (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
          DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
          (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUpOf D.toOuterStripDatum (delta P0 c) a : ℝ) : ℂ)) →
          xiStar < x → x < xiStar + rx →
          |psiDeltaOf D.toOuterTipDatum (delta P0 c) (langerTau x)| ≤ CΨ →
          lam c * (|airyZero 1| / 2) / kappaComb ≤ tauHatOf D.toOuterTipDatum P0 c x →
          |cpreExpOf D (delta P0 c) c c F ψt x * c ^ (1 / 3 : ℝ) *
              (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x) ^ (-(1 / 2) : ℝ)) -
            combAmpOf D.toOuterStripDatum (delta P0 c) x * Rdel (delta P0 c) x| ≤
            C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)⁻¹) *
              (combAmpOf D.toOuterStripDatum (delta P0 c) x * Rdel (delta P0 c) x) := by
  obtain ⟨r₁, δ₁, k₁, Cs, hr₁, hδ₁, hk₁, hCs, hsm⟩ := ampBOf_smooth_le D
  obtain ⟨r₂, δ₂, k₂, Cq, Cε, mσ, b₀, hr₂, hδ₂, hk₂, hCq, hCε, hmσ, hb₀, hsad⟩ := ampBOf_saddle_modulus D
  obtain ⟨rt, κt, a1t, hrt, hκt, ha1t, htip⟩ := upperTip_chart
  have hκ := kappaComb_pos
  have hk := kTip_pos
  have hβ := betaTip_pos
  have ha1 : 0 < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
  refine ⟨r₁, hr₁, fun r hr hrle α hα => ?_⟩
  have hsm' := hsm r hr hrle
  set a_lim : ℝ := min (min r₂ α) (min r (r ^ 2 / 4)) with halim
  have halim0 : 0 < a_lim := lt_min (lt_min hr₂ hα) (lt_min hr (by positivity))
  refine ⟨min rt (κt * a_lim), lt_min hrt (mul_pos hκt halim0), ?_⟩
  intro Kδ CM CΨ Ψ hKδ hCM hCΨ hΨ0
  set kp : ℝ := kTip ^ (-(2 / 3) : ℝ) with hkp
  have hkp0 : 0 < kp := by positivity
  set Kc : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip with hKc
  have hKc0 : 0 < Kc := by positivity
  set a2 : ℝ := |airyZero 1| / (4 * kappaComb) with ha2
  have ha20 : 0 < a2 := by positivity
  set E₁ : ℝ := 36 * Kδ ^ 2 / (mσ ^ 2 * Kc * kp * a2) + Cε + (6 * Cq * Kδ + 2 * Cε + CM * kp) ^ 2 / 2 with hE₁
  have hE₁0 : 0 < E₁ := by positivity
  set K₂ : ℝ := 4 * (Cs * Real.exp (1 / 8 + Ψ * r)) * Ψ / r ^ 2 with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  set n₀ : ℝ := b₀ / 4 with hn₀
  have hn₀0 : 0 < n₀ := by positivity
  set κη : ℝ := CΨ * kappaComb * kTip ^ (2 / 3 : ℝ) with hκη
  have hκη0 : 0 < κη := by positivity
  have hev : ∀ᶠ c : ℝ in atTop, 1 < c ∧ max k₁ k₂ ≤ c ∧ 4 * Ψ ≤ c * r ^ 2 ∧
      6 * Kδ * (c ^ (-(1 / 6) : ℝ)) ^ 5 < min (min δ₁ δ₂) 1 ∧ CM * kp * (c ^ (-(1 / 6) : ℝ)) ^ 4 < 1 / 8 ∧
      CΨ * (c ^ (-(1 / 6) : ℝ)) ^ 2 < a2 * kp ∧ E₁ * (c ^ (-(1 / 6) : ℝ)) ^ 6 < 1 := by
    refine (eventually_gt_atTop 1).and ((eventually_ge_atTop (max k₁ k₂)).and
      (((eventually_ge_atTop (4 * Ψ / r ^ 2)).mono fun c hc => by rwa [div_le_iff₀ (by positivity)] at hc).and
      ((eventually_poly_lt (by norm_num) (lt_min (lt_min hδ₁ hδ₂) one_pos)).and
      ((eventually_poly_lt (by norm_num) (by norm_num : (0 : ℝ) < 1 / 8)).and
      ((eventually_poly_lt (by norm_num) (by positivity)).and (eventually_poly_lt (by norm_num) one_pos))))))
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hev
  refine ⟨2 * E₁ + 2 * K₂ / n₀ + κη, max c₀ 2, by positivity, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro P0 c x M F ψt hKδP hc hM0 hM hFd hFb hFh hFre hψd hψb hψneg hx1 hx2 hψΨ hτhat
  have hcc₀ : c₀ ≤ c := (le_max_left _ _).trans hc
  obtain ⟨hc1, hck, hΨr, e1, e2, e3, e4⟩ := hc₀ c hcc₀
  have hc0 : 0 < c := by linarith
  have hck1 : k₁ ≤ c := (le_max_left _ _).trans hck
  have hck2 : k₂ ≤ c := (le_max_right _ _).trans hck
  obtain ⟨hz0, hz1, hz6, hz2, hlam, hlog⟩ := z_facts hc1.le
  set z : ℝ := c ^ (-(1 / 6) : ℝ) with hzdef
  have hlogpos : 0 < Real.log c := Real.log_pos hc1
  have hδeq : delta P0 c = Kδ * z ^ 6 * Real.log c := by unfold delta; rw [hKδP, Real.rpow_neg_one, ← hz6]
  have hδ0 : 0 < delta P0 c := by rw [hδeq]; positivity
  have hδ5 : delta P0 c ≤ 6 * Kδ * z ^ 5 := by
    rw [hδeq]
    calc Kδ * z ^ 6 * Real.log c ≤ Kδ * z ^ 6 * (6 / z) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 6 * Kδ * z ^ 5 := by field_simp
  have hδ_1 : delta P0 c < δ₁ := lt_of_le_of_lt hδ5 (lt_of_lt_of_le e1 ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ_2 : delta P0 c < δ₂ := lt_of_le_of_lt hδ5 (lt_of_lt_of_le e1 ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ_one : delta P0 c < 1 := lt_of_le_of_lt hδ5 (lt_of_lt_of_le e1 (min_le_right _ _))
  have hxabs : |x - xiStar| < rt := by
    rw [abs_of_pos (by linarith)]; linarith [min_le_left rt (κt * a_lim)]
  obtain ⟨-, hκa, hxp, hneg, -, -, hlink⟩ := htip x hxabs
  have ha : aOfX x < 0 := hneg hx1
  have hax : |aOfX x| < a_lim := by
    have h1 : κt * |aOfX x| < κt * a_lim := by
      calc κt * |aOfX x| ≤ |x - xiStar| := hκa
        _ = x - xiStar := abs_of_pos (by linarith)
        _ < min rt (κt * a_lim) := by linarith
        _ ≤ κt * a_lim := min_le_right _ _
    exact lt_of_mul_lt_mul_left h1 hκt.le
  have ha_r2 : |aOfX x| < r₂ := hax.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ha_α : |aOfX x| < α := hax.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ha_r : |aOfX x| < r := hax.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ha_r24 : |aOfX x| < r ^ 2 / 4 := hax.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlink' : aOfX x = -Kc * langerTau x := hlink hx1.le
  have hτ : 0 < langerTau x := by by_contra hcon; push Not at hcon; nlinarith only [hlink', ha, hcon, hKc0]
  have hnega : -aOfX x = Kc * langerTau x := by rw [hlink']; ring
  have hτh_eq : tauHatOf D.toOuterTipDatum P0 c x = langerTau x + c⁻¹ * psiDeltaOf D.toOuterTipDatum (delta P0 c) (langerTau x) := rfl
  have hdiff : |tauHatOf D.toOuterTipDatum P0 c x - langerTau x| ≤ CΨ * z ^ 6 := by
    rw [hτh_eq, add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.mpr hc0), ← hz6]
    exact mul_le_mul_of_nonneg_left hψΨ (by positivity) |>.trans (le_of_eq (by ring))
  have hL : lam c * (|airyZero 1| / 2) / kappaComb = 2 * (a2 * (kp * z ^ 4)) := by rw [hlam, ha2]; field_simp; ring
  have hCz : CΨ * z ^ 6 ≤ a2 * (kp * z ^ 4) := by have := mul_lt_mul_of_pos_right e3 (pow_pos hz0 4); nlinarith only [this]
  have hτh2 : 2 * (a2 * (kp * z ^ 4)) ≤ tauHatOf D.toOuterTipDatum P0 c x := by rw [← hL]; exact hτhat
  have hLpos : 0 < a2 * (kp * z ^ 4) := by positivity
  have hτhpos : 0 < tauHatOf D.toOuterTipDatum P0 c x := by linarith only [hτh2, hLpos]
  have hτlow : a2 * (kp * z ^ 4) ≤ langerTau x := by
    have h1 : tauHatOf D.toOuterTipDatum P0 c x - langerTau x ≤ CΨ * z ^ 6 := (le_abs_self _).trans hdiff
    linarith only [hτh2, h1, hCz]
  have hMz : M ≤ CM * kp * z ^ 4 := by have : M ≤ CM * lam c := hM; rw [hlam] at this; linarith only [this]
  have hM8 : M ≤ 1 / 8 := by linarith only [hMz, e2]
  have hψa : ψt ((aOfX x : ℝ) : ℂ) = ((psiUpOf D.toOuterStripDatum (delta P0 c) (aOfX x) : ℝ) : ℂ) := hψneg _ ha ha_α
  obtain ⟨hσpos, hσδ, -, hbN, hhalf, hB3, hmain⟩ :=
    hsad (aOfX x) (delta P0 c) c M F ψt ha ha_r2 hδ0 hδ_2 hck2 hM0 hM8 hFd hFb hFh hFre hψa
  have hx're : (virXPrime ((aOfX x : ℝ) : ℂ)).re = x := by rw [hxp, Complex.ofReal_re]
  rw [hx're] at hhalf hB3 hmain
  have hx0 : 0 < x := lt_trans xiStar_pos hx1
  -- Cauchy shift from `-a` to `-â` on `evenPart (ampBOf D · a)`
  set a : ℝ := aOfX x with hadef
  have haC : ‖(a : ℂ)‖ < r := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hBd : DifferentiableOn ℂ (fun s => ampBOf D (delta P0 c) c F ψt s (a : ℂ)) (ball (0 : ℂ) r) := fun s hs =>
    (ampBOf_diffAt_s (hsm' (delta P0 c) c M Ψ F ψt hδ0 hδ_1 hck1 hFd hFb hψd hψb s (a : ℂ)
      (mem_ball_zero_iff.mp hs) haC).2).differentiableWithinAt
  have hBb : ∀ s ∈ ball (0 : ℂ) r, ‖ampBOf D (delta P0 c) c F ψt s (a : ℂ)‖ ≤ Cs * Real.exp (M + Ψ * r) := fun s hs =>
    (hsm' (delta P0 c) c M Ψ F ψt hδ0 hδ_1 hck1 hFd hFb hψd hψb s (a : ℂ) (mem_ball_zero_iff.mp hs) haC).1
  have hEd : DifferentiableOn ℂ (evenPart (fun s => ampBOf D (delta P0 c) c F ψt s (a : ℂ))) (ball (0 : ℂ) (r ^ 2)) :=
    differentiableOn_evenPart hr hBd
  have hEb_ball : ∀ q ∈ ball (0 : ℂ) (r ^ 2), ‖evenPart (fun s => ampBOf D (delta P0 c) c F ψt s (a : ℂ)) q‖ ≤
      Cs * Real.exp (M + Ψ * r) := fun q hq => norm_evenPart_le hr hBb hq
  have hψc_bd : ‖ψt (a : ℂ) / (c : ℂ)‖ ≤ Ψ / c := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    exact div_le_div_of_nonneg_right (hψb _ (mem_ball_zero_iff.mpr haC)) hc0.le
  have hΨc_r : Ψ / c ≤ r ^ 2 / 4 := by rw [div_le_iff₀ hc0]; linarith
  have hq1_le : ‖-((a : ℂ) + ψt (a : ℂ) / (c : ℂ))‖ ≤ r ^ 2 / 2 := by
    rw [norm_neg]
    calc ‖(a : ℂ) + ψt (a : ℂ) / (c : ℂ)‖ ≤ ‖(a : ℂ)‖ + ‖ψt (a : ℂ) / (c : ℂ)‖ := norm_add_le _ _
      _ ≤ r ^ 2 / 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hq2_le : ‖-(a : ℂ)‖ ≤ r ^ 2 / 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; linarith only [ha_r24, sq_nonneg r]
  have hshift_bd : |(gammaFunOf D (delta P0 c) c c F ψt (a : ℂ)).re -
      (evenPart (fun s => ampBOf D (delta P0 c) c F ψt s (a : ℂ)) (-(a : ℂ))).re| ≤ K₂ * z ^ 6 := by
    have hlip := norm_sub_le_of_ball (by positivity : (0 : ℝ) < r ^ 2) hEd hEb_ball hq1_le hq2_le
    have hd_eq : -((a : ℂ) + ψt (a : ℂ) / (c : ℂ)) - -(a : ℂ) = -(ψt (a : ℂ) / (c : ℂ)) := by ring
    rw [hd_eq, norm_neg] at hlip
    have hre1 : |(gammaFunOf D (delta P0 c) c c F ψt (a : ℂ)).re -
        (evenPart (fun s => ampBOf D (delta P0 c) c F ψt s (a : ℂ)) (-(a : ℂ))).re| ≤
        4 * (Cs * Real.exp (M + Ψ * r)) / r ^ 2 * (Ψ / c) := by
      unfold gammaFunOf
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (hlip.trans (mul_le_mul_of_nonneg_left hψc_bd (by positivity)))
    refine hre1.trans ?_
    rw [hK₂, hz6]
    have hexp : Real.exp (M + Ψ * r) ≤ Real.exp (1 / 8 + Ψ * r) := Real.exp_le_exp.mpr (by linarith)
    have hrew1 : 4 * (Cs * Real.exp (M + Ψ * r)) / r ^ 2 * (Ψ / c) =
        (4 * (Cs * Real.exp (M + Ψ * r)) * Ψ / r ^ 2) * c⁻¹ := by ring
    have hrew2 : 4 * (Cs * Real.exp (1 / 8 + Ψ * r)) * Ψ / r ^ 2 * c⁻¹ =
        (4 * (Cs * Real.exp (1 / 8 + Ψ * r)) * Ψ / r ^ 2) * c⁻¹ := rfl
    rw [hrew1, hrew2]
    gcongr
  -- Error bound `≤ E₁ * z^6`
  have hK0 : Kc * kp * a2 * z ^ 4 ≤ -a := by
    rw [hadef, hnega]; have := mul_le_mul_of_nonneg_left hτlow hKc0.le; nlinarith only [this]
  have hE_z6 : 2 * (sigmaDelta (delta P0 c) a ^ 2 / (2 * (-a))) + Cε / c +
      (Cq * delta P0 c + 2 * (Cε / c) + M) ^ 2 / 2 ≤ E₁ * z ^ 6 := by
    have hσ0 : 0 ≤ sigmaDelta (delta P0 c) a := hσpos.le
    have hσ2 : sigmaDelta (delta P0 c) a ^ 2 ≤ 36 * Kδ ^ 2 * z ^ 10 / mσ ^ 2 := by
      have h1 : sigmaDelta (delta P0 c) a ≤ 6 * Kδ * z ^ 5 / mσ := hσδ.trans (div_le_div_of_nonneg_right hδ5 hmσ.le)
      refine (pow_le_pow_left₀ hσ0 h1 2).trans (le_of_eq ?_); field_simp; ring
    have hμ : 2 * (sigmaDelta (delta P0 c) a ^ 2 / (2 * (-a))) ≤ 36 * Kδ ^ 2 / (mσ ^ 2 * Kc * kp * a2) * z ^ 6 := by
      have h1 : sigmaDelta (delta P0 c) a ^ 2 / (-a) ≤ (36 * Kδ ^ 2 * z ^ 10 / mσ ^ 2) / (Kc * kp * a2 * z ^ 4) :=
        div_le_div₀ (by positivity) hσ2 (by positivity) hK0
      have h2 : 2 * (sigmaDelta (delta P0 c) a ^ 2 / (2 * (-a))) = sigmaDelta (delta P0 c) a ^ 2 / (-a) := by ring
      rw [h2]; refine h1.trans (le_of_eq ?_); field_simp
    have hCε_eq : Cε / c = Cε * z ^ 6 := by rw [hz6, div_eq_mul_inv]
    have hQ : Cq * delta P0 c + 2 * (Cε / c) + M ≤ (6 * Cq * Kδ + 2 * Cε + CM * kp) * z ^ 4 := by
      have h5 : z ^ 5 ≤ z ^ 4 := pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
      have h6 : z ^ 6 ≤ z ^ 4 := pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
      have h1 : Cq * delta P0 c ≤ 6 * Cq * Kδ * z ^ 4 :=
        (mul_le_mul_of_nonneg_left hδ5 hCq.le).trans (by rw [show Cq * (6 * Kδ * z ^ 5) = 6 * Cq * Kδ * z ^ 5 by ring]; gcongr)
      have h2 : 2 * (Cε / c) ≤ 2 * Cε * z ^ 4 := by rw [hCε_eq, ← mul_assoc]; gcongr
      nlinarith only [h1, h2, hMz]
    have hQ2 : (Cq * delta P0 c + 2 * (Cε / c) + M) ^ 2 ≤ (6 * Cq * Kδ + 2 * Cε + CM * kp) ^ 2 * z ^ 6 := by
      have hsq := pow_le_pow_left₀ (by positivity) hQ 2
      have h8 : z ^ 8 ≤ z ^ 6 := pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
      calc _ ≤ ((6 * Cq * Kδ + 2 * Cε + CM * kp) * z ^ 4) ^ 2 := hsq
        _ = (6 * Cq * Kδ + 2 * Cε + CM * kp) ^ 2 * z ^ 8 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)
    rw [hE₁, hCε_eq]
    have hQ2' : (Cq * delta P0 c + 2 * (Cε * z ^ 6) + M) ^ 2 / 2 ≤ (6 * Cq * Kδ + 2 * Cε + CM * kp) ^ 2 * z ^ 6 / 2 := by
      rw [← hCε_eq]; exact div_le_div_of_nonneg_right hQ2 (by norm_num)
    linarith only [hμ, hQ2']
  have hμ1 : sigmaDelta (delta P0 c) a ^ 2 / (2 * (-a)) ≤ 1 := by
    have hna : 0 < -a := by rw [hadef]; linarith
    have h1 : 0 ≤ Cε / c := by positivity
    have h2 : 0 ≤ (Cq * delta P0 c + 2 * (Cε / c) + M) ^ 2 / 2 := by positivity
    have h3 : 0 ≤ sigmaDelta (delta P0 c) a ^ 2 / (2 * (-a)) := by positivity
    linarith only [hE_z6, h1, h2, h3, e4]
  set N : ℝ := (ampB0Of D (√(-a) : ℂ) (a : ℂ)).re with hNdef
  set mm : ℝ := ‖mEps (delta P0 c) (starRingEnd ℂ (wPt (yOfX x)))‖ with hmmdef
  set A0 : ℝ := 8 * (1 - yOfX x ^ 2) / (yOfX x * (1 + yOfX x ^ 2) ^ 2 * D.Wslit (yOfX x)) with hA0def
  have hmm0 : 0 ≤ mm := norm_nonneg _
  have hN0 : 0 < N := lt_of_lt_of_le hb₀ hbN
  have hmm4 : 1 / 4 ≤ mm := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith only [hμ1] : 1 + sigmaDelta (delta P0 c) a ^ 2 / (2 * (-a)) ≤ 2) hmm0
    linarith only [hhalf, h1]
  have hn : n₀ ≤ N * mm := by have := mul_le_mul hbN hmm4 (by norm_num) hN0.le; rw [hn₀]; linarith only [this]
  have hs0 : 0 < √(-a) := Real.sqrt_pos.mpr (by linarith)
  have hcomb : combAmpOf D.toOuterStripDatum (delta P0 c) x * Rdel (delta P0 c) x = A0 * mm :=
    combAmpOf_mul_Rdel D hδ0 hδ_one hx1
  have hG : |(gammaFunOf D (delta P0 c) c c F ψt (a : ℂ)).re - N * mm| ≤ N * mm * (E₁ * z ^ 6) + K₂ * z ^ 6 := by
    have htri := abs_sub_le (gammaFunOf D (delta P0 c) c c F ψt (a : ℂ)).re
      (evenPart (fun s => ampBOf D (delta P0 c) c F ψt s (a : ℂ)) (-(a : ℂ))).re (N * mm)
    have h1 : N * mm * (2 * (sigmaDelta (delta P0 c) a ^ 2 / (2 * (-a))) + Cε / c +
        (Cq * delta P0 c + 2 * (Cε / c) + M) ^ 2 / 2) ≤ N * mm * (E₁ * z ^ 6) :=
      mul_le_mul_of_nonneg_left hE_z6 (mul_nonneg hN0.le hmm0)
    linarith only [htri, hshift_bd, hmain, h1]
  have hhat_eq : sigmaHatOf D.toOuterTipDatum P0 c x = tauHatOf D.toOuterTipDatum P0 c x / lam c := rfl
  have hscale := scale_identity hc0 hτ hτhpos
  have hw : c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x) ^ (-(1 / 2) : ℝ)) *
      √(-a) = √(langerTau x / tauHatOf D.toOuterTipDatum P0 c x) := by rw [hadef, hnega, hhat_eq]; exact hscale
  have hρ1 : |√(langerTau x / tauHatOf D.toOuterTipDatum P0 c x) - 1| ≤ CΨ * z ^ 6 / tauHatOf D.toOuterTipDatum P0 c x :=
    (sqrt_ratio_sub_one hτ.le hτhpos).trans (div_le_div_of_nonneg_right hdiff hτhpos.le)
  have hη1 : CΨ * z ^ 6 / tauHatOf D.toOuterTipDatum P0 c x ≤ 1 := by rw [div_le_one hτhpos]; linarith only [hCz, hτh2, hLpos]
  have hcore := band_core (x := x) (s := √(-a)) (N := N) (m := mm)
    (G := (gammaFunOf D (delta P0 c) c c F ψt (a : ℂ)).re) (A0 := A0)
    (ρ := √(langerTau x / tauHatOf D.toOuterTipDatum P0 c x))
    (w := c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x) ^ (-(1 / 2) : ℝ)))
    (E := E₁ * z ^ 6) (Kc := K₂ * z ^ 6) (n₀ := n₀) (η := CΨ * z ^ 6 / tauHatOf D.toOuterTipDatum P0 c x)
    (Cp := cpreExpOf D (delta P0 c) c c F ψt x)
    (ep := c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x) ^ (-(1 / 2) : ℝ)))
    hx0 hs0 hN0 hmm0 rfl hB3 hw (by ring) hρ1 hη1 hG (by positivity) hn hn₀0
  have hvpos : 0 < kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x := by
    rw [hhat_eq]
    have hlam_pos : 0 < lam c := by rw [hlam]; positivity
    positivity
  have hkp' : kTip ^ (2 / 3 : ℝ) * kp = 1 := by rw [hkp, ← Real.rpow_add hk]; norm_num
  have hηeq : CΨ * z ^ 6 / tauHatOf D.toOuterTipDatum P0 c x = κη * z ^ 2 * (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)⁻¹ := by
    have h1 : tauHatOf D.toOuterTipDatum P0 c x = (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x) * (kp * z ^ 4) / kappaComb := by
      rw [hhat_eq, ← hlam]
      have hlam_ne : lam c ≠ 0 := by rw [hlam]; positivity
      field_simp [hlam_ne, hκ.ne']
    rw [h1, hκη, eq_inv_of_mul_eq_one_left hkp']
    have hvne : kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x ≠ 0 := hvpos.ne'
    field_simp
  have hC0 : 0 ≤ A0 * mm := by
    have hA0nn : 0 ≤ A0 := by rw [← hB3]; positivity
    positivity
  rw [mul_assoc (cpreExpOf D (delta P0 c) c c F ψt x), hcomb]
  refine hcore.trans ?_
  rw [hηeq, hz6.symm, hz2]
  have hv0 : 0 ≤ (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)⁻¹ := inv_nonneg.mpr hvpos.le
  have hz60 : 0 ≤ z ^ 6 := by positivity
  have hz20 : 0 ≤ z ^ 2 := by positivity
  have hK₂n : 0 ≤ K₂ / n₀ := div_nonneg hK₂0 hn₀0.le
  have hb1 : 2 * (E₁ * z ^ 6 + K₂ * z ^ 6 / n₀) + κη * z ^ 2 * (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)⁻¹ ≤
      (2 * E₁ + 2 * K₂ / n₀ + κη) * (z ^ 6 + z ^ 2 * (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)⁻¹) := by
    have hd : (2 * E₁ + 2 * K₂ / n₀ + κη) * (z ^ 6 + z ^ 2 * (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)⁻¹) -
        (2 * (E₁ * z ^ 6 + K₂ * z ^ 6 / n₀) + κη * z ^ 2 * (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)⁻¹) =
        (2 * E₁ + 2 * K₂ / n₀) * (z ^ 2 * (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)⁻¹) + κη * z ^ 6 := by ring
    have hd0 : 0 ≤ (2 * E₁ + 2 * K₂ / n₀) * (z ^ 2 * (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)⁻¹) + κη * z ^ 6 :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg hz20 hv0)) (mul_nonneg hκη0.le hz60)
    linarith only [hd, hd0]
  calc A0 * mm * _ ≤ A0 * mm * ((2 * E₁ + 2 * K₂ / n₀ + κη) * (z ^ 6 + z ^ 2 * (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)⁻¹)) :=
        mul_le_mul_of_nonneg_left hb1 hC0
    _ = _ := by ring

/-- **The band clause of `E4Of D` in its exact form (`chi1Of D P0 c d ≤ x`)** (`ctu:upper-transfer`, `cts:regI-vdC`). -/
theorem upperCpre_band_chi1Of (D : UpperDatum) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ α : ℝ, 0 < α → ∃ rx : ℝ, 0 < rx ∧
      ∀ Kδ CM CΨ Ψ : ℝ, 0 < Kδ → 0 < CM → 0 < CΨ → 0 ≤ Ψ → ∃ C : ℝ, 0 < C ∧ ∀ D_d : ℝ, 0 < D_d → ∃ c₀ : ℝ, 1 < c₀ ∧
        ∀ (P0 : CutoffParams) (c d x M : ℝ) (F ψt : ℂ → ℂ), P0.Kδ = Kδ → c₀ ≤ c →
          |d| ≤ D_d * c ^ (-(4 / 3) : ℝ) * Real.log c → 0 ≤ M → M ≤ CM * lam c →
          DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
          (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
          (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
          (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
          DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
          (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUpOf D.toOuterStripDatum (delta P0 c) a : ℝ) : ℂ)) →
          xiStar < chi1Of D.toOuterTipDatum P0 c d →
          tauHatOf D.toOuterTipDatum P0 c (chi1Of D.toOuterTipDatum P0 c d) = lam c * (|airyZero 1| + d) / kappaComb →
          chi1Of D.toOuterTipDatum P0 c d ≤ x → x < xiStar + rx →
          (∀ τ : ℝ, 0 < τ → |psiDeltaOf D.toOuterTipDatum (delta P0 c) τ| ≤ CΨ) →
          |cpreExpOf D (delta P0 c) c c F ψt x * c ^ (1 / 3 : ℝ) *
              (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x) ^ (-(1 / 2) : ℝ)) -
            combAmpOf D.toOuterStripDatum (delta P0 c) x * Rdel (delta P0 c) x| ≤
            C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)⁻¹) *
              (combAmpOf D.toOuterStripDatum (delta P0 c) x * Rdel (delta P0 c) x) := by
  obtain ⟨r₀, hr₀, hband⟩ := upperCpre_bandOf D
  refine ⟨r₀, hr₀, fun r hr hrr α hα => ?_⟩
  obtain ⟨rx, hrx, hband'⟩ := hband r hr hrr α hα
  refine ⟨rx, hrx, fun Kδ CM CΨ Ψ hKδ hCM hCΨ hΨ0 => ?_⟩
  obtain ⟨C, c₁, hC, hc₁, H⟩ := hband' Kδ CM CΨ Ψ hKδ hCM hCΨ hΨ0
  have ha1 : 0 < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
  have hκ := kappaComb_pos
  set kp : ℝ := kTip ^ (-(2 / 3) : ℝ) with hkp
  have hkp0 : 0 < kp := by have := kTip_pos; positivity
  refine ⟨C, hC, fun D_d hDd => ?_⟩
  have hev : ∀ᶠ c : ℝ in atTop,
      6 * D_d * (c ^ (-(1 / 6) : ℝ)) ^ 7 < |airyZero 1| / 4 ∧
      2 * CΨ * kappaComb / kp * (c ^ (-(1 / 6) : ℝ)) ^ 2 < |airyZero 1| / 4 :=
    (eventually_poly_lt (by norm_num) (by positivity)).and (eventually_poly_lt (by norm_num) (by positivity))
  obtain ⟨c₂, hc₂⟩ := eventually_atTop.mp hev
  refine ⟨max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left _ _), ?_⟩
  intro P0 c d x M F ψt hKδP hc hd hM0 hM hFd hFb hFh hFre hψd hψb hψneg hchi_gt hchi_eq hchi_le hx_lt hΨall
  have hcc₁ : c₁ ≤ c := (le_max_left _ _).trans hc
  have hcc₂ : c₂ ≤ c := (le_max_right _ _).trans hc
  have hc1 : 1 < c := lt_of_lt_of_le hc₁ hcc₁
  have hc0 : 0 < c := by linarith
  obtain ⟨e1, e2⟩ := hc₂ c hcc₂
  obtain ⟨hz0, hz1, hz6, hz2, hlam, hlog⟩ := z_facts hc1.le
  set z : ℝ := c ^ (-(1 / 6) : ℝ) with hzdef
  have hd_bd : |d| ≤ |airyZero 1| / 4 := by
    have h43 : c ^ (-(4 / 3) : ℝ) = z ^ 8 := by
      rw [hzdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; norm_num
    refine hd.trans ?_
    rw [h43]
    calc D_d * z ^ 8 * Real.log c ≤ D_d * z ^ 8 * (6 / z) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 6 * D_d * z ^ 7 := by field_simp
      _ ≤ |airyZero 1| / 4 := e1.le
  have hΨ_bd : 2 * CΨ / c ≤ lam c * (|airyZero 1| / 4) / kappaComb := by
    rw [div_eq_mul_inv, ← hz6, hlam]
    have h1 : 2 * CΨ * z ^ 6 = (kp * z ^ 4) * (2 * CΨ * kappaComb / kp * z ^ 2) / kappaComb := by field_simp
    rw [h1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e2.le (by positivity)) hκ.le
  have hτge := tauHatOf_ge_of_le D.toOuterTipDatum hc0 hchi_gt hchi_le hΨall
  rw [hchi_eq] at hτge
  have hτhat : lam c * (|airyZero 1| / 2) / kappaComb ≤ tauHatOf D.toOuterTipDatum P0 c x := by
    have hd_lo : -(|airyZero 1| / 4) ≤ d := (abs_le.mp hd_bd).1
    have hlam0 : 0 ≤ lam c := by rw [hlam]; positivity
    have h1 : lam c * (|airyZero 1| / 2) / kappaComb + lam c * (|airyZero 1| / 4) / kappaComb ≤
        lam c * (|airyZero 1| + d) / kappaComb := by
      rw [← add_div, ← mul_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hlam0) hκ.le
    linarith
  have hx_gt : xiStar < x := lt_of_lt_of_le hchi_gt hchi_le
  exact H P0 c x M F ψt hKδP hcc₁ hM0 hM hFd hFb hFh hFre hψd hψb hψneg hx_gt hx_lt
    (hΨall _ (langerTau_pos_of_gt hx_gt)) hτhat

end FormalResearch.ModularBootstrap.FiveTerm
