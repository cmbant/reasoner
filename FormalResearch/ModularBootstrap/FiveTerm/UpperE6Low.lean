module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6FarTilde

/-!
# FIVE-U package E6, S3 far cells: the lower log-derivative bound for the taper `χ̃`

`LowerHyp (χ̃) (χ̃') b a_min`: `χ̃'(a) ≥ b (χ̃_a - ξ_*)/a` for `a ≥ a_min`, in two regimes.

* `a ≤ 2N_split` (`lower_small`): `χ̃' ≥ (χ^sh)'/2` (the ratio clause of `taper_deriv` once `a ≥ 4 C + 1`), `a (χ^sh)' ≥ ε/K`
  (`chiSh_sizes`), `χ̃ - ξ_* ≤ (5/2 + 2C_z) ε` (`taper_zeroth`, `chiSh_sizes`);
* `a > 2N_split` (`lower_large`): `χ̃ = χ^sh`, `(χ^sh)' = 1/M_c'(y)` and `a = M_c(y) + 1/4`; the ray bounds on `M_c'`
  and two mean-value steps give `a ≥ b (y - ξ_*) M_c'(y)`.

Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1 OuterStrip FormalResearch.ModularBootstrap.Upper.Comb

lemma rpow_le_inv_of_le {a e : ℝ} (ha : 1 ≤ a) (he : e ≤ -1) : a ^ e ≤ a⁻¹ := by
  have := Real.rpow_le_rpow_of_exponent_le ha he
  rwa [Real.rpow_neg_one] at this

/-- Regime `a ≤ 2 N_split`. -/
theorem lower_smallOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ b amin c1 : ℝ, 0 < b ∧ 1 ≤ amin ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, amin ≤ a → a ≤ 2 * (Nsplit P c : ℝ) →
      b * (chiTildeOf D P c a - xiStar) / a ≤ deriv (chiTildeOf D P c) a := by
  obtain ⟨Cd, hCd, c1d, hc1d, hd⟩ := taper_derivOf D P hν
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  obtain ⟨Cz, hCz, c1z, hc1z, hz⟩ := taperOf_zeroth D P hν
  obtain ⟨c1j, hc1j, hjet⟩ := chiShOf_jet D.toOuterStripDatum P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨1 / (2 * K * (5 / 2 + 2 * Cz)), 4 * Cd + 1, max (max c1d c1x) (max (max c1z c1j) (2 / P.ν0)), by positivity,
    by linarith, le_trans hc1d (le_trans (le_max_left _ _) (le_max_left _ _)), fun c hc a hamin haN => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcd, hcx⟩, ⟨hcz, hcj⟩, hcN⟩ := hc
  have hc0 : 0 < c := by linarith [hc1d]
  have hc1 : 1 ≤ c := by linarith [hc1d]
  have ha : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have h2N : 2 * (Nsplit P c : ℝ) ≤ kTip / 5 * c := by nlinarith only [hNle, hν, hc0]
  have hak : a ≤ kTip / 4 * c := by nlinarith only [haN, h2N, hk, hc0]
  obtain ⟨-, hratio, -, -⟩ := hd c hcd a ha haN
  obtain ⟨-, -, -, -, -, hx0, hxa, -, -, -⟩ := hsz c hcx a ha hak
  obtain ⟨-, hlo, hhi, -, -, -, -, -, -, -⟩ := hsz c hcx a ha hak
  have hders : deriv (chiShOf D.toOuterStripDatum P c) a = xj1Of D.toOuterStripDatum P c a := (hjet c hcj a (by linarith)).1.deriv
  have hsum : a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ 2 / a := by
    have e1 := rpow_le_inv_of_le ha (e := -2) (by norm_num)
    have e2 := rpow_le_inv_of_le ha (e := -(4 / 3)) (by norm_num)
    have e3 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have e4 : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
    have e5 : 0 ≤ a ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg ha0.le _
    have : c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ a⁻¹ := by
      calc c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ 1 * a⁻¹ := mul_le_mul e3 e2 e5 zero_le_one
        _ = a⁻¹ := one_mul _
    have h2 : 2 / a = a⁻¹ + a⁻¹ := by field_simp; ring
    rw [h2]; linarith
  have hr : 1 / 2 ≤ deriv (chiTildeOf D P c) a / deriv (chiShOf D.toOuterStripDatum P c) a := by
    have h1 := (abs_le.mp (hratio.trans (mul_le_mul_of_nonneg_left hsum hCd.le))).1
    have h3 : Cd * (2 / a) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ ha0]; nlinarith only [hamin, hCd]
    linarith
  rw [hders] at hr
  have hdt : xj1Of D.toOuterStripDatum P c a / 2 ≤ deriv (chiTildeOf D P c) a := by
    rw [le_div_iff₀ hx0] at hr; linarith
  -- size of `χ̃ - ξ_*`
  have hlam : 0 < lam c := by unfold lam lambdaComb; positivity
  have hp1 : 1 ≤ a ^ (2 / 3 : ℝ) := Real.one_le_rpow ha (by norm_num)
  have hq1 : a ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  have hq2 : a ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  have hq3 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hq4 : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  have hq5 : 0 ≤ a ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg ha0.le _
  have hq6 : c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul hq3 hq2 hq5 zero_le_one
      _ = 1 := one_mul _
  have hzz := hz c hcz a ha haN
  have hbd : |chiTildeOf D P c a - chiShOf D.toOuterStripDatum P c a| ≤ 2 * Cz * epsA c a := by
    refine hzz.trans ?_
    have : lam c * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) ≤ 2 * epsA c a := by
      unfold epsA
      nlinarith only [hlam, hq1, hq6, hp1, mul_pos hlam hlam]
    nlinarith only [mul_le_mul_of_nonneg_left this hCz.le]
  have hsize : chiTildeOf D P c a - xiStar ≤ (5 / 2 + 2 * Cz) * epsA c a := by
    have := (abs_le.mp hbd).2
    linarith
  have hKe : K⁻¹ * epsA c a ≤ a * xj1Of D.toOuterStripDatum P c a := hxa
  have hKe' : epsA c a ≤ K * (a * xj1Of D.toOuterStripDatum P c a) := (inv_mul_le_iff₀ (by linarith)).mp hKe
  have hm : 0 < 5 / 2 + 2 * Cz := by positivity
  rw [div_le_iff₀ ha0]
  have h1 : 1 / (2 * K * (5 / 2 + 2 * Cz)) * (chiTildeOf D P c a - xiStar) ≤
      1 / (2 * K * (5 / 2 + 2 * Cz)) * ((5 / 2 + 2 * Cz) * epsA c a) :=
    mul_le_mul_of_nonneg_left hsize (by positivity)
  have h2 : 1 / (2 * K * (5 / 2 + 2 * Cz)) * ((5 / 2 + 2 * Cz) * epsA c a) = epsA c a / (2 * K) := by
    field_simp
  have h3 : epsA c a / (2 * K) ≤ a * xj1Of D.toOuterStripDatum P c a / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith only [hKe']
  have h4 : a * xj1Of D.toOuterStripDatum P c a / 2 ≤ deriv (chiTildeOf D P c) a * a := by
    nlinarith only [mul_le_mul_of_nonneg_right hdt ha0.le]
  linarith only [h1, h2, h3, h4]

theorem lower_small (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ b amin c1 : ℝ, 0 < b ∧ 1 ≤ amin ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, amin ≤ a → a ≤ 2 * (Nsplit P c : ℝ) →
      b * (chiTilde P c a - xiStar) / a ≤ deriv (chiTilde P c) a := by
  obtain ⟨b, amin, c1, hb, ha, hc1, h⟩ := lower_smallOf virasoroOuterTipDatum P hν
  refine ⟨b, amin, c1, hb, ha, hc1, fun c hc a h1 h2 => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  simpa only [hfun] using h c hc a h1 h2

/-- Mean-value growth of `M_c` on a ray where `M_c' ≥ C⁻¹ c (1 + x)`. -/
lemma mc_growthOf (D : OuterStripDatum) (P : CutoffParams) {c C y0 : ℝ} (hC : 0 < C) (hc : 0 < c) (hy0 : 0 ≤ y0)
    (hr : ∀ x : ℝ, y0 ≤ x → C⁻¹ * (c * (1 + x)) ≤ deriv (McOf D P c) x) {u v : ℝ} (hu : y0 ≤ u) (huv : u ≤ v) :
    C⁻¹ * (c * (1 + u)) * (v - u) ≤ McOf D P c v - McOf D P c u := by
  have hpos : ∀ x : ℝ, y0 ≤ x → 0 < C⁻¹ * (c * (1 + x)) := fun x hx => by
    have : 0 < 1 + x := by linarith
    positivity
  have hd : ∀ x : ℝ, u ≤ x → DifferentiableAt ℝ (McOf D P c) x := fun x hx =>
    differentiableAt_of_deriv_ne_zero (ne_of_gt (lt_of_lt_of_le (hpos x (hu.trans hx)) (hr x (hu.trans hx))))
  refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Ici u) (f := McOf D P c) ?_ ?_ ?_ u (mem_Ici.mpr le_rfl) v
    (mem_Ici.mpr huv) huv
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (hd x (le_of_lt hx)).differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : u < x := hx
    refine le_trans ?_ (hr x (hu.trans hx'.le))
    have : 0 ≤ C⁻¹ * c := by positivity
    nlinarith only [this, hx']

lemma mc_growth (P : CutoffParams) {c C y0 : ℝ} (hC : 0 < C) (hc : 0 < c) (hy0 : 0 ≤ y0)
    (hr : ∀ x : ℝ, y0 ≤ x → C⁻¹ * (c * (1 + x)) ≤ deriv (Mc P c) x) {u v : ℝ} (hu : y0 ≤ u) (huv : u ≤ v) :
    C⁻¹ * (c * (1 + u)) * (v - u) ≤ Mc P c v - Mc P c u :=
  mc_growthOf virasoroOuterStripDatum P hC hc hy0 hr hu huv

/-- Regime `a > 2 N_split`. -/
theorem lower_largeOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ b c1 : ℝ, 0 < b ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ,
    2 * (Nsplit P c : ℝ) < a → b * (chiTildeOf D P c a - xiStar) / a ≤ deriv (chiTildeOf D P c) a := by
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  have hxi := xiStar_pos
  set r0 : ℝ := K⁻¹ * min 1 ((P.ν0 / kTip) ^ 2) with hr0
  have hr00 : 0 < r0 := by
    have : 0 < min 1 ((P.ν0 / kTip) ^ 2) := lt_min one_pos (by positivity)
    positivity
  obtain ⟨C, hC, c1r, hc1r, hray⟩ := ray_boundsOf D.toOuterStripDatum P hr00
  obtain ⟨c1j, hc1j, hjet⟩ := chiShOf_jet D.toOuterStripDatum P
  have hC0 : 0 < C := by linarith
  set b : ℝ := min (1 / (8 * C ^ 2)) (P.ν0 / (2 * C * (3 + xiStar))) with hb
  have hb0 : 0 < b := lt_min (by positivity) (by positivity)
  refine ⟨b, max (max c1x c1r) (max c1j (2 / P.ν0)), hb0,
    le_trans hc1x (le_trans (le_max_left _ _) (le_max_left _ _)), fun c hc a ha2N => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcx, hcr⟩, hcj, hcN⟩ := hc
  have hc0 : 0 < c := by linarith [hc1x]
  have hNge := nsplit_ge P hcN
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  set N : ℝ := (Nsplit P c : ℝ) with hN
  have h2N : 2 * N ≤ kTip / 5 * c := by nlinarith only [hNle, hν, hc0]
  have hνc : P.ν0 * c ≤ 2 * N := by linarith [hNge.2]
  have ha1 : 1 ≤ a := by linarith [hNge.1]
  have ha0 : 0 < a := by linarith
  -- the point `y0 = χ^sh(2N)` and the ray
  have h2N1 : 1 ≤ 2 * N := by linarith [hNge.1]
  obtain ⟨hy0gt, hy0lo, -, hy0le1, -⟩ := hsz c hcx (2 * N) h2N1 (by nlinarith only [h2N, hk, hc0])
  obtain ⟨hy0sp, hy0M, hy0min⟩ := chiShOf_spec D.toOuterStripDatum P hc0 h2N1
  set y0 := chiShOf D.toOuterStripDatum P c (2 * N) with hy0
  have heps := epsA_ge hν0 hc0 hνc
  have hr0y : xiStar + r0 ≤ y0 := by
    have : K⁻¹ * min 1 ((P.ν0 / kTip) ^ 2) ≤ K⁻¹ * epsA c (2 * N) :=
      mul_le_mul_of_nonneg_left heps (by positivity)
    linarith
  obtain ⟨hysp, hyM, hymin⟩ := chiShOf_spec D.toOuterStripDatum P hc0 ha1
  set y := chiShOf D.toOuterStripDatum P c a with hy
  have hy0y : y0 ≤ y := by
    by_contra h
    have h' := not_le.mp h
    have := hy0min y (by linarith) h'
    linarith
  have hrayy := hray c hcr y (by linarith)
  obtain ⟨hlow, hup, -⟩ := hrayy
  have hy1 : 0 < 1 + y := by linarith
  have hMp : 0 < deriv (McOf D.toOuterStripDatum P c) y := lt_of_lt_of_le (by positivity) hlow
  have hdd : deriv (chiTildeOf D P c) a = (deriv (McOf D.toOuterStripDatum P c) y)⁻¹ := by
    have heq : chiTildeOf D P c =ᶠ[𝓝 a] chiShOf D.toOuterStripDatum P c := by
      filter_upwards [Ioi_mem_nhds ha2N] with x hx
      unfold chiTildeOf
      rw [ite_eq_right (not_le.mpr hx)]
    have hca : chiTildeOf D P c a = y := heq.eq_of_nhds
    rw [heq.deriv_eq]
    exact (hjet c hcj a (by linarith)).1.deriv
  have hca : chiTildeOf D P c a = y := by
    unfold chiTildeOf
    rw [ite_eq_right (not_le.mpr ha2N)]
  rw [hdd, hca, ← one_div, div_le_div_iff₀ ha0 hMp]
  set Mp := deriv (McOf D.toOuterStripDatum P c) y with hMpdef
  set Δy := y - xiStar with hΔy
  have hΔy0 : 0 < Δy := by linarith
  have hb1 : b ≤ 1 / (8 * C ^ 2) := min_le_left _ _
  have hb2 : b ≤ P.ν0 / (2 * C * (3 + xiStar)) := min_le_right _ _
  rw [one_mul]
  by_cases hΔy2 : Δy ≤ 2
  · have hy3 : 1 + y ≤ 3 + xiStar := by linarith
    have h1 : Mp ≤ C * (c * (3 + xiStar)) :=
      hup.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy3 hc0.le) hC0.le)
    have h2 : b * (2 * C * (3 + xiStar)) ≤ P.ν0 := by
      rw [le_div_iff₀ (by positivity)] at hb2; exact hb2
    have h3 : b * Δy * Mp ≤ b * 2 * (C * (c * (3 + xiStar))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hΔy2 hb0.le) h1 hMp.le (by positivity)
    have h4 : b * 2 * (C * (c * (3 + xiStar))) = b * (2 * C * (3 + xiStar)) * c := by ring
    have h5 : b * (2 * C * (3 + xiStar)) * c ≤ P.ν0 * c := mul_le_mul_of_nonneg_right h2 hc0.le
    linarith only [h3, h4, h5, hνc, ha2N]
  · have hΔy2' := not_le.mp hΔy2
    have hr' : ∀ x : ℝ, y0 ≤ x → C⁻¹ * (c * (1 + x)) ≤ deriv (McOf D.toOuterStripDatum P c) x := fun x hx =>
      (hray c hcr x (by linarith)).1
    have hy0pos : 0 ≤ y0 := by linarith
    set z := (y + y0) / 2 with hz
    have g1 := mc_growthOf D.toOuterStripDatum P hC0 hc0 hy0pos hr' (le_refl y0) (show y0 ≤ z by rw [hz]; linarith)
    have g2 := mc_growthOf D.toOuterStripDatum P hC0 hc0 hy0pos hr' (show y0 ≤ z by rw [hz]; linarith) (show z ≤ y by rw [hz]; linarith)
    have hMy0 : 0 ≤ McOf D.toOuterStripDatum P c y0 := by rw [hy0M]; linarith [hNge.1]
    have hCi : 0 < C⁻¹ := by positivity
    have hg1 : 0 ≤ C⁻¹ * (c * (1 + y0)) * (z - y0) := by
      have : 0 < 1 + y0 := by linarith
      have : 0 ≤ z - y0 := by rw [hz]; linarith
      positivity
    have hMz : 0 ≤ McOf D.toOuterStripDatum P c z := by linarith only [g1, hg1, hMy0]
    have hzy : y - z ≥ Δy / 4 := by rw [hz]; linarith
    have h1z : (1 + y) / 2 ≤ 1 + z := by rw [hz]; linarith
    have hlowa : C⁻¹ * (c * ((1 + y) / 2)) * (Δy / 4) ≤ C⁻¹ * (c * (1 + z)) * (y - z) := by
      have e1 : C⁻¹ * (c * ((1 + y) / 2)) ≤ C⁻¹ * (c * (1 + z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1z hc0.le) hCi.le
      calc C⁻¹ * (c * ((1 + y) / 2)) * (Δy / 4) ≤ C⁻¹ * (c * (1 + z)) * (Δy / 4) :=
            mul_le_mul_of_nonneg_right e1 (by positivity)
        _ ≤ C⁻¹ * (c * (1 + z)) * (y - z) := mul_le_mul_of_nonneg_left hzy (by
            have : 0 < 1 + z := by linarith
            positivity)
    have hay : C⁻¹ * (c * ((1 + y) / 2)) * (Δy / 4) ≤ a := by linarith only [hlowa, g2, hMz, hyM]
    have h1 : b * Δy * Mp ≤ b * Δy * (C * (c * (1 + y))) :=
      mul_le_mul_of_nonneg_left hup (by positivity)
    have h2 : b * Δy * (C * (c * (1 + y))) ≤ 1 / (8 * C ^ 2) * Δy * (C * (c * (1 + y))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb1 hΔy0.le) (by positivity)
    have h3 : 1 / (8 * C ^ 2) * Δy * (C * (c * (1 + y))) = C⁻¹ * (c * ((1 + y) / 2)) * (Δy / 4) := by
      field_simp; ring
    linarith only [h1, h2, h3, hay]

theorem lower_large (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ b c1 : ℝ, 0 < b ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ,
    2 * (Nsplit P c : ℝ) < a → b * (chiTilde P c a - xiStar) / a ≤ deriv (chiTilde P c) a := by
  obtain ⟨b, c1, hb, hc1, h⟩ := lower_largeOf virasoroOuterTipDatum P hν
  refine ⟨b, c1, hb, hc1, fun c hc a ha => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  simpa only [hfun] using h c hc a ha

/-- **`LowerHyp` for the taper.**  For `ν_0 ≤ k_tip/10`: `χ̃'(a) ≥ b (χ̃_a - ξ_*)/a` for all `a ≥ a_min` and `c` large. -/
theorem lowerHyp_chiTildeOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ b amin c1 : ℝ, 0 < b ∧ 1 ≤ amin ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → LowerHyp (chiTildeOf D P c) (deriv (chiTildeOf D P c)) b amin := by
  obtain ⟨b1, amin, c1s, hb1, ha1, hc1s, hs⟩ := lower_smallOf D P hν
  obtain ⟨b2, c1l, hb2, hc1l, hl⟩ := lower_largeOf D P hν
  obtain ⟨B, c1t, -, hc1t, ht⟩ := tailHyp_chiTildeOf D P hν
  refine ⟨min b1 b2, amin, max (max c1s c1l) c1t, lt_min hb1 hb2, ha1,
    le_trans hc1s (le_trans (le_max_left _ _) (le_max_left _ _)), fun c hc => ⟨fun a ha => ?_⟩⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcs, hcl⟩, hct⟩ := hc
  have ha0 : 0 < a := by linarith
  have hgt : 0 ≤ chiTildeOf D P c a - xiStar := ((ht c hct).gt a (by linarith)).le |> sub_nonneg.mpr
  have hm : min b1 b2 * (chiTildeOf D P c a - xiStar) / a ≤ b1 * (chiTildeOf D P c a - xiStar) / a :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hgt) ha0.le
  have hm2 : min b1 b2 * (chiTildeOf D P c a - xiStar) / a ≤ b2 * (chiTildeOf D P c a - xiStar) / a :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hgt) ha0.le
  by_cases h : a ≤ 2 * (Nsplit P c : ℝ)
  · exact hm.trans (hs c hcs a ha h)
  · exact hm2.trans (hl c hcl a (not_le.mp h))

/-- **`LowerHyp` for the taper** (Virasoro specialisation). -/
theorem lowerHyp_chiTilde (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ b amin c1 : ℝ, 0 < b ∧ 1 ≤ amin ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → LowerHyp (chiTilde P c) (deriv (chiTilde P c)) b amin := by
  obtain ⟨b, amin, c1, hb, ha, hc1, h⟩ := lowerHyp_chiTildeOf virasoroOuterTipDatum P hν
  refine ⟨b, amin, c1, hb, ha, hc1, fun c hc => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  simpa only [hfun] using h c hc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.lowerHyp_chiTilde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerHyp_chiTilde

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
