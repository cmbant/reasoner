module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TildeCh
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Real
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperDeriv
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Ray
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Ray3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Cov
public import FormalResearch.ModularBootstrap.FiveTerm.UpperPairTaylor

/-!
# FIVE-U package E6, step F1: `ScaleHyp` for the taper `χ̃` on `a ≥ 1`
(Lemma C12 (1), `cts:regII-fl`; hypotheses of `pair_drift` / `hole_sum_asymp`)

`chiTilde_scaleHyp`: for `ν_0 ≤ k_tip/10` there are `C_0`, `c_1` such that for `c ≥ c_1` the taper `χ̃ = chiTilde P c` with
its iterated `deriv`s satisfies `ScaleHyp` on all of `[1, ∞)`: it is `C³`, `χ̃' > 0`, `|χ̃''| ≤ C_0 χ̃'/a`,
`|χ̃'''| ≤ C_0 χ̃'/a²`.

* `1 ≤ a ≤ 2N_split`: the clauses `taper_deriv` of `E1` and the jet `tilde_ch`; positivity of `χ̃'` comes from the Grönwall
  lemma `pos_of_logderiv` run down from `a = 2N_split`, where `χ̃' = (χ^sh)' > 0` by continuity of `χ̃'`.
* `a > 2N_split`: `χ̃ = χ^sh` there, with `(χ^sh)' = 1/M_c'`, and the bounds follow from `quantile_clauses`, `ray_bounds` and
  `ray_third` (`tail_alg`) since `χ^sh_a ≥ ξ_* + r_0` for `a ≥ 2N_split` (`chiSh_sizes` and monotonicity).

Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1 OuterStrip FormalResearch.ModularBootstrap.Upper.Comb

/-- Grönwall from above: `0 ≤ f`, `|f'| ≤ C f/a` on `[1, A]` and `f(A) > 0` force `f > 0` on `[1, A]`. -/
lemma pos_of_logderiv {f f' : ℝ → ℝ} {C A : ℝ} (hA : 1 ≤ A)
    (hd : ∀ a, 1 ≤ a → a ≤ A → HasDerivAt f (f' a) a)
    (hb : ∀ a, 1 ≤ a → a ≤ A → |f' a| ≤ C * f a / a) (hA0 : 0 < f A) :
    ∀ a, 1 ≤ a → a ≤ A → 0 < f a := by
  set g : ℝ → ℝ := fun a => f a * a ^ (-C) with hg
  have hgd : ∀ a, 1 ≤ a → a ≤ A → HasDerivAt g (f' a * a ^ (-C) + f a * (-C * a ^ (-C - 1))) a := by
    intro a ha1 haA
    exact (hd a ha1 haA).mul (Real.hasDerivAt_rpow_const (Or.inl (by linarith)))
  have hanti : AntitoneOn g (Icc 1 A) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 A) ?_ ?_ ?_
    · intro a ha
      exact (hgd a ha.1 ha.2).continuousAt.continuousWithinAt
    · intro a ha
      rw [interior_Icc] at ha
      exact (hgd a ha.1.le ha.2.le).differentiableAt.differentiableWithinAt
    · intro a ha
      rw [interior_Icc] at ha
      have ha0 : 0 < a := by linarith [ha.1]
      rw [(hgd a ha.1.le ha.2.le).deriv]
      have h1 := (abs_le.mp (hb a ha.1.le ha.2.le)).2
      have h2 : a ^ (-C - 1) = a ^ (-C) / a := by
        rw [Real.rpow_sub_one ha0.ne']
      have hp : 0 < a ^ (-C) := Real.rpow_pos_of_pos ha0 _
      rw [h2]
      have : f' a * a ^ (-C) ≤ C * f a / a * a ^ (-C) := mul_le_mul_of_nonneg_right h1 hp.le
      have e : f a * (-C * (a ^ (-C) / a)) = -(C * f a / a * a ^ (-C)) := by ring
      rw [e]; linarith
  intro a ha1 haA
  have h1 : g A ≤ g a := hanti ⟨ha1, haA⟩ ⟨hA, le_rfl⟩ haA
  have hAp : 0 < A ^ (-C) := Real.rpow_pos_of_pos (by linarith) _
  have : 0 < g A := mul_pos hA0 hAp
  have hap : 0 < a ^ (-C) := Real.rpow_pos_of_pos (by linarith) _
  have : 0 < f a * a ^ (-C) := lt_of_lt_of_le this h1
  exact pos_of_mul_pos_left this hap.le

/-- The quantile curve at large `a`: the bounds of `xj2`, `xj3` from those of `M_c`. -/
lemma tail_alg {m1 m2 m3 a c y C7 C8 : ℝ} (hC7 : 1 ≤ C7) (hC8 : 0 ≤ C8) (ha : 0 < a) (hc : 0 < c) (hy : 0 < y)
    (h1 : C7⁻¹ * (c * y) ≤ m1) (h6 : |m2| / m1 ^ 2 ≤ 16 / a) (h5 : a ≤ 16 * (C7 * c * y ^ 2))
    (h3 : |m3| ≤ C8 * c / y) :
    |-(m2 * (m1⁻¹) ^ 3)| * a ≤ 16 * m1⁻¹ ∧
    |-(m3 * (m1⁻¹) ^ 4 + 3 * m2 * (m1⁻¹) ^ 2 * (-(m2 * (m1⁻¹) ^ 3)))| * a ^ 2 ≤
      (768 + 256 * C8 * C7 ^ 5) * m1⁻¹ := by
  have hC70 : 0 < C7 := by linarith
  have hcy : 0 < c * y := mul_pos hc hy
  have hm1 : 0 < m1 := lt_of_lt_of_le (mul_pos (inv_pos.mpr hC70) hcy) h1
  set u : ℝ := m1⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr hm1
  have hmu : m1 * u = 1 := mul_inv_cancel₀ hm1.ne'
  -- `|m2| a u² ≤ 16`
  have hA2 : |m2| * a * u ^ 2 ≤ 16 := by
    rw [div_le_div_iff₀ (by positivity) ha] at h6
    have h6' : |m2| * a ≤ 16 * m1 ^ 2 := by linarith only [h6]
    calc |m2| * a * u ^ 2 ≤ 16 * m1 ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right h6' (by positivity)
      _ = 16 * (m1 * u) ^ 2 := by ring
      _ = 16 := by rw [hmu]; ring
  have hx2 : |-(m2 * u ^ 3)| * a = (|m2| * a * u ^ 2) * u := by
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < u ^ 3)]; ring
  have hx2le : |-(m2 * u ^ 3)| * a ≤ 16 * u := by
    rw [hx2]; exact mul_le_mul_of_nonneg_right hA2 hu0.le |>.trans (by nlinarith only [hu0])
  refine ⟨hx2le, ?_⟩
  -- the third derivative
  have hsplit : |-(m3 * u ^ 4 + 3 * m2 * u ^ 2 * (-(m2 * u ^ 3)))| ≤
      |m3| * u ^ 4 + 3 * (|m2| * u ^ 2) * |-(m2 * u ^ 3)| := by
    rw [abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < u ^ 4)]
    have : |3 * m2 * u ^ 2 * (-(m2 * u ^ 3))| = 3 * (|m2| * u ^ 2) * |-(m2 * u ^ 3)| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < u ^ 2), abs_of_pos (by norm_num : (0:ℝ) < 3)]
      ring
    rw [this]
  have hT2 : 3 * (|m2| * u ^ 2) * |-(m2 * u ^ 3)| * a ^ 2 ≤ 768 * u := by
    have e : 3 * (|m2| * u ^ 2) * |-(m2 * u ^ 3)| * a ^ 2 = 3 * (|m2| * a * u ^ 2) * (|-(m2 * u ^ 3)| * a) := by ring
    rw [e]
    have h0 : 0 ≤ |m2| * a * u ^ 2 := by positivity
    have h0' : 0 ≤ |-(m2 * u ^ 3)| * a := by positivity
    calc 3 * (|m2| * a * u ^ 2) * (|-(m2 * u ^ 3)| * a) ≤ 3 * 16 * (16 * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA2 (by norm_num)) hx2le h0' (by norm_num)
      _ = 768 * u := by ring
  have ha2 : a ^ 2 ≤ 256 * C7 ^ 2 * c ^ 2 * y ^ 4 := by
    have := pow_le_pow_left₀ ha.le h5 2
    nlinarith only [this]
  have hcyM : c * y ≤ C7 * m1 := by
    have := mul_le_mul_of_nonneg_left h1 hC70.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC70.ne', one_mul] at this
  have hcy3 : (c * y) ^ 3 * u ^ 3 ≤ C7 ^ 3 := by
    calc (c * y) ^ 3 * u ^ 3 = (c * y * u) ^ 3 := by ring
      _ ≤ (C7 * m1 * u) ^ 3 := by
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_right hcyM hu0.le
      _ = C7 ^ 3 := by
        have : C7 * m1 * u = C7 := by rw [mul_assoc, hmu, mul_one]
        rw [this]
  have hT1 : |m3| * u ^ 4 * a ^ 2 ≤ 256 * C8 * C7 ^ 5 * u := by
    have h3' : |m3| * u ^ 4 * a ^ 2 ≤ (C8 * c / y) * u ^ 4 * (256 * C7 ^ 2 * c ^ 2 * y ^ 4) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right h3 (by positivity)) ha2 (by positivity) (by positivity)
    have e : (C8 * c / y) * u ^ 4 * (256 * C7 ^ 2 * c ^ 2 * y ^ 4) =
        256 * C8 * C7 ^ 2 * (((c * y) ^ 3 * u ^ 3) * u) := by
      field_simp
    rw [e] at h3'
    refine h3'.trans ?_
    have : ((c * y) ^ 3 * u ^ 3) * u ≤ C7 ^ 3 * u := mul_le_mul_of_nonneg_right hcy3 hu0.le
    have h256 : 0 ≤ 256 * C8 * C7 ^ 2 := by positivity
    calc 256 * C8 * C7 ^ 2 * (((c * y) ^ 3 * u ^ 3) * u) ≤ 256 * C8 * C7 ^ 2 * (C7 ^ 3 * u) :=
          mul_le_mul_of_nonneg_left this h256
      _ = 256 * C8 * C7 ^ 5 * u := by ring
  calc |-(m3 * u ^ 4 + 3 * m2 * u ^ 2 * (-(m2 * u ^ 3)))| * a ^ 2
      ≤ (|m3| * u ^ 4 + 3 * (|m2| * u ^ 2) * |-(m2 * u ^ 3)|) * a ^ 2 :=
        mul_le_mul_of_nonneg_right hsplit (by positivity)
    _ = |m3| * u ^ 4 * a ^ 2 + 3 * (|m2| * u ^ 2) * |-(m2 * u ^ 3)| * a ^ 2 := by ring
    _ ≤ 256 * C8 * C7 ^ 5 * u + 768 * u := add_le_add hT1 hT2
    _ = (768 + 256 * C8 * C7 ^ 5) * u := by ring


/-- For `a ≥ ν_0 c`: `min 1 ((ν_0/k_tip)²) ≤ ε(a) = λ a^{2/3}`. -/
lemma epsA_ge {ν c a : ℝ} (hν : 0 < ν) (hc : 0 < c) (ha : ν * c ≤ a) :
    min 1 ((ν / kTip) ^ 2) ≤ epsA c a := by
  have hk := kTip_pos
  have ha0 : 0 < a := lt_of_lt_of_le (mul_pos hν hc) ha
  have hε0 := epsA_pos hc ha0
  have hcube := epsA_cube hc ha0
  set q : ℝ := (ν / kTip) ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have hqe : q ≤ epsA c a ^ 3 := by
    have h1 : (ν * c) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
    have h2 : (kTip * c) ^ 2 * q = (ν * c) ^ 2 := by
      rw [hq]; field_simp
    have h3 : (kTip * c) ^ 2 * q ≤ (kTip * c) ^ 2 * epsA c a ^ 3 := by rw [h2, hcube]; exact h1
    exact le_of_mul_le_mul_left h3 (by positivity)
  set m : ℝ := min 1 q with hm
  have hm0 : 0 < m := lt_min one_pos hq0
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmq : m ≤ q := min_le_right _ _
  have hm3 : m ^ 3 ≤ q := by
    calc m ^ 3 ≤ m := by nlinarith only [hm0, hm1, mul_pos hm0 hm0]
      _ ≤ q := hmq
  exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hε0.le (hm3.trans hqe)


/-- **The tail of the quantile curve** (`a > 2N_split`): for `X = χ^sh`, `|X_2| a ≤ 16 X_1` and `|X_3| a² ≤ C_j X_1`
(`X_i` the `i`-th derivative, `xj1Of D, xj2Of D, xj3Of D`). -/
theorem xj_tailOf (D : OuterStripDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Cj c1 : ℝ, 0 ≤ Cj ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 2 * (Nsplit P c : ℝ) < a → |xj2Of D P c a| * a ≤ 16 * xj1Of D P c a ∧
      |xj3Of D P c a| * a ^ 2 ≤ Cj * xj1Of D P c a := by
  obtain ⟨c1q, hc1q, hq⟩ := quantile_clausesOf D P
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D P
  obtain ⟨c1j, hc1j, hcal⟩ := UpperE2.chiShOf_calculus D P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  have hK0 : 0 < K := by linarith
  set r0 : ℝ := K⁻¹ * min 1 ((P.ν0 / kTip) ^ 2) with hr0
  have hr00 : 0 < r0 := mul_pos (inv_pos.mpr hK0) (lt_min one_pos (by positivity))
  obtain ⟨C7, hC7, c17, hc17, hr7⟩ := ray_boundsOf D P hr00
  obtain ⟨C8, hC8, c18, hc18, hr8⟩ := ray_thirdOf D P hr00
  have hC80 : 0 ≤ C8 := by linarith
  refine ⟨768 + 256 * C8 * C7 ^ 5, max (max (max c1q c1x) (max c1j c17)) (max c18 (2 / P.ν0)), by positivity,
    le_trans hc1q (le_trans ((le_max_left _ _).trans (le_max_left _ _)) (le_max_left _ _)), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcq, hcx⟩, hcj, hc7⟩, hc8, hcN⟩ := hc
  have hc0 : 0 < c := by linarith [hc1q]
  obtain ⟨hjet, hpos⟩ := hcal c hcj
  have hNge := nsplit_ge P hcN
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  set N : ℝ := (Nsplit P c : ℝ) with hN
  have hN1 := hNge.1
  have h2N : 2 * N ≤ kTip / 5 * c := by nlinarith only [hNle, hν, hc0]
  intro a ha
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hxr : xiStar + r0 ≤ chiShOf D P c a := by
    have hmono := (UpperE2.chiShOf_strictMonoOn (fun a' ha' => (hjet a' ha').1) hpos).monotoneOn
    have h1 : chiShOf D P c (2 * N) ≤ chiShOf D P c a :=
      hmono (show (2 * N) ∈ Ici (1 : ℝ) from by simp only [mem_Ici]; linarith)
        (show a ∈ Ici (1 : ℝ) from ha1) ha.le
    have h4N : 2 * N ≤ kTip / 4 * c := by nlinarith only [h2N, hk, hc0]
    obtain ⟨-, hlow, -⟩ := hsz c hcx (2 * N) (by linarith) h4N
    have h3 : r0 ≤ K⁻¹ * epsA c (2 * N) :=
      mul_le_mul_of_nonneg_left (epsA_ge hν0 hc0 (by linarith [hNge.2])) (inv_pos.mpr hK0).le
    linarith
  obtain ⟨-, -, -, -, h5, h6⟩ := hq c hcq a ha1
  obtain ⟨hm1l, hm1u, -⟩ := hr7 c hc7 (chiShOf D P c a) hxr
  obtain ⟨-, hm3⟩ := hr8 c hc8 (chiShOf D P c a) hxr
  have hxi := xiStar_pos
  set x := chiShOf D P c a with hx
  set m1 := deriv (McOf D P c) x with hm1
  have hy : 0 < 1 + x := by linarith
  have hm1pos : 0 < m1 :=
    lt_of_lt_of_le (mul_pos (inv_pos.mpr (by linarith)) (mul_pos hc0 hy)) hm1l
  have h5' : a ≤ 16 * (C7 * c * (1 + x) ^ 2) := by
    have hxξ : 0 < x - xiStar := by linarith
    rw [div_le_div_iff₀ (mul_pos hm1pos hxξ) ha0] at h5
    have h7 : m1 * (x - xiStar) ≤ C7 * (c * (1 + x)) * (1 + x) :=
      mul_le_mul hm1u (by linarith) hxξ.le (by positivity)
    nlinarith only [h5, h7]
  have := tail_alg hC7 hC80 ha0 hc0 hy hm1l h6 h5' hm3
  exact this

/-- **The tail of the quantile curve** (Virasoro specialisation). -/
theorem xj_tail (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Cj c1 : ℝ, 0 ≤ Cj ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 2 * (Nsplit P c : ℝ) < a → |xj2 P c a| * a ≤ 16 * xj1 P c a ∧
      |xj3 P c a| * a ^ 2 ≤ Cj * xj1 P c a :=
  xj_tailOf virasoroOuterStripDatum P hν

/-- **`ScaleHyp` for the taper** (see the module docstring). -/
theorem chiTildeOf_scaleHyp (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ C0 c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ScaleHyp (chiTildeOf D P c) (deriv (chiTildeOf D P c)) (deriv (deriv (chiTildeOf D P c)))
      (deriv (deriv (deriv (chiTildeOf D P c)))) C0 := by
  obtain ⟨Cd, hCd, c1d, hc1d, hd⟩ := taper_derivOf D P hν
  obtain ⟨c1t, hc1t, htc⟩ := tilde_chOf D P
  obtain ⟨c1q, hc1q, hq⟩ := quantile_clausesOf D.toOuterStripDatum P
  obtain ⟨c1j, hc1j, hcal⟩ := UpperE2.chiShOf_calculus D.toOuterStripDatum P
  obtain ⟨Cj, c1w, hCj, hc1w, hw⟩ := xj_tailOf D.toOuterStripDatum P hν
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  set C0 : ℝ := Cd + 16 + Cj with hC0
  have hC00 : 0 ≤ C0 := by positivity
  refine ⟨C0, max (max (max c1d c1t) c1q) (max c1j (max c1w (2 / P.ν0))), ?_, fun c hc => ?_⟩
  · exact le_trans hc1d (le_trans ((le_max_left _ _).trans (le_max_left _ _)) (le_max_left _ _))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcd, hct⟩, hcq⟩, hcj, hcw, hcN⟩ := hc
  have hc0 : 0 < c := by linarith [hc1d]
  obtain ⟨hjet, hpos⟩ := hcal c hcj
  have hNge := nsplit_ge P hcN
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have heq : ∀ a : ℝ, 2 * (Nsplit P c : ℝ) < a → chiTildeOf D P c a = chiShOf D.toOuterStripDatum P c a := fun a ha => by
    unfold chiTildeOf; rw [ite_eq_right (not_le.mpr ha)]
  set N : ℝ := (Nsplit P c : ℝ) with hN
  have hN1 := hNge.1
  have h2N : 2 * N ≤ kTip / 5 * c := by nlinarith only [hNle, hν, hc0]
  -- the region `a > 2N`: `χ̃ = χ^sh`
  have hCh2 : ∀ a ∈ Ioi (2 * N), Ch (chiTildeOf D P c) (xj1Of D.toOuterStripDatum P c) (xj2Of D.toOuterStripDatum P c) (xj3Of D.toOuterStripDatum P c) a := by
    intro a ha
    have hev : chiTildeOf D P c =ᶠ[𝓝 a] chiShOf D.toOuterStripDatum P c := by
      filter_upwards [Ioi_mem_nhds ha] with x hx using heq x hx
    have ha34 : 3 / 4 < a := by have := mem_Ioi.mp ha; linarith
    obtain ⟨j1, j2, j3⟩ := hjet a ha34
    exact ⟨j1.congr_of_eventuallyEq hev, j2, j3⟩
  have hder2 := deriv_chain_of_open (isOpen_Ioi (a := 2 * N)) hCh2
  have hChAll : ∀ a : ℝ, 1 ≤ a → Ch (chiTildeOf D P c) (deriv (chiTildeOf D P c)) (deriv (deriv (chiTildeOf D P c)))
      (deriv (deriv (deriv (chiTildeOf D P c)))) a := by
    intro a ha
    by_cases h : a ≤ kTip / 5 * c
    · exact htc c hct a ha h
    · exact ch_deriv_of_open (isOpen_Ioi (a := 2 * N)) hCh2 a (by simp only [mem_Ioi]; linarith)
  -- `χ̃'(2N) = (χ^sh)'(2N)` by continuity
  have hs1N : deriv (chiTildeOf D P c) (2 * N) = xj1Of D.toOuterStripDatum P c (2 * N) := by
    have hcont : ContinuousAt (deriv (chiTildeOf D P c)) (2 * N) := (hChAll (2 * N) (by linarith)).2.1.continuousAt
    have hcont2 : ContinuousAt (xj1Of D.toOuterStripDatum P c) (2 * N) := (hjet (2 * N) (by linarith)).2.1.continuousAt
    have t1 : Tendsto (deriv (chiTildeOf D P c)) (𝓝[>] (2 * N)) (𝓝 (deriv (chiTildeOf D P c) (2 * N))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (xj1Of D.toOuterStripDatum P c) (𝓝[>] (2 * N)) (𝓝 (xj1Of D.toOuterStripDatum P c (2 * N))) :=
      hcont2.tendsto.mono_left nhdsWithin_le_nhds
    have t3 : Tendsto (deriv (chiTildeOf D P c)) (𝓝[>] (2 * N)) (𝓝 (xj1Of D.toOuterStripDatum P c (2 * N))) := by
      refine t2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact ((hder2 x hx).1).symm
    exact tendsto_nhds_unique t1 t3
  have hs1pos : ∀ a : ℝ, 1 ≤ a → 0 < deriv (chiTildeOf D P c) a := by
    intro a ha
    by_cases h : a ≤ 2 * N
    · refine pos_of_logderiv (C := Cd) (A := 2 * N) (f := deriv (chiTildeOf D P c))
        (f' := deriv (deriv (chiTildeOf D P c))) (by linarith) (fun a' h1 _ => (hChAll a' h1).2.1)
        (fun a' h1 h2 => (hd c hcd a' h1 h2).2.2.1) (by rw [hs1N]; exact hpos _ (by linarith)) a ha h
    · rw [(hder2 a (mem_Ioi.mpr (not_le.mp h))).1]; exact hpos a ha
  have hCdC0 : Cd ≤ C0 := by rw [hC0]; linarith
  have h16 : 16 ≤ C0 := by rw [hC0]; linarith
  have h768 : Cj ≤ C0 := by rw [hC0]; linarith
  refine ⟨hC00, fun a ha => (hChAll a ha).1, fun a ha => (hChAll a ha).2.1, fun a ha => (hChAll a ha).2.2,
    hs1pos, fun a ha => ?_, fun a ha => ?_⟩
  · have ha0 : 0 < a := by linarith
    have hs0 := hs1pos a ha
    by_cases h : a ≤ 2 * N
    · refine (hd c hcd a ha h).2.2.1.trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCdC0 hs0.le) ha0.le
    · have hh := hder2 a (mem_Ioi.mpr (not_le.mp h))
      have hx0 : 0 ≤ xj1Of D.toOuterStripDatum P c a := by rw [← hh.1]; exact hs0.le
      have := (hw c hcw a (not_le.mp h)).1
      rw [hh.2.1, hh.1, le_div_iff₀ ha0]
      nlinarith only [this, hx0, h16]
  · have ha0 : 0 < a := by linarith
    have hs0 := hs1pos a ha
    by_cases h : a ≤ 2 * N
    · refine (hd c hcd a ha h).2.2.2.trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCdC0 hs0.le) (by positivity)
    · have hh := hder2 a (mem_Ioi.mpr (not_le.mp h))
      have hx0 : 0 ≤ xj1Of D.toOuterStripDatum P c a := by rw [← hh.1]; exact hs0.le
      have := (hw c hcw a (not_le.mp h)).2
      rw [hh.2.2, hh.1, le_div_iff₀ (by positivity)]
      nlinarith only [this, hx0, h768]

/-- **`ScaleHyp` for the taper** (Virasoro specialisation). -/
theorem chiTilde_scaleHyp (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ C0 c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ScaleHyp (chiTilde P c) (deriv (chiTilde P c)) (deriv (deriv (chiTilde P c)))
      (deriv (deriv (deriv (chiTilde P c)))) C0 := by
  obtain ⟨C0, c1, hc1, h⟩ := chiTildeOf_scaleHyp virasoroOuterTipDatum P hν
  refine ⟨C0, c1, hc1, fun c hc => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (by linarith)
  simpa only [hfun] using h c hc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.xj_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xj_tail

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.chiTilde_scaleHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiTilde_scaleHyp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
