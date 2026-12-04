module

public import Mathlib
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiCancel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiMVT
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiBound

/-!
# FIVE-U package E7, part 48: the envelope for `∂_y XiDet_k`

`xiDet_deriv_envelope`: there are `ρ, C, c₁` such that for `c ≥ c₁`, `y` and the site `χ̃_k` in `[ξ_* - ρ, ξ_* + 2]`,
`y ≠ χ̃_k`, `0 < ε'_k ≤ 1/8`: `XiDet_k` is differentiable at `y` and
`|∂_y XiDet_k(y)| ≤ C ε'_k²/((y - χ̃_k)² + ε'_k²)`.  For `|d| ≤ d₀` the leading terms `∓2ε'²/(d(d²+ε'²))` of the
`δ`-side and the `log(1 + ε̃²/D̂²)`-side cancel (`env_core`); for `|d| ≥ d₀` the crude bound `xiDet_deriv_bound` is
`O(ε'²)`.  Class: proved.
-/

@[expose] public section

open Set Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- reduction of the `log(1+ε̃²/D̂²)` side to the `P_close` normal form. -/
lemma env_near {d e T0 T Dh M s : ℝ} (he0 : 0 < e) (he : e ≤ 1 / 8) (hd : d ≠ 0) (hd1 : |d| ≤ 1 / 12)
    (hT0 : 1 / 4 ≤ T0) (hTl : |T - T0| ≤ M * |d|) (hDl : |Dh - T0 * d| ≤ M * |d| * |d|) (hM : 0 ≤ M)
    (hMd : 4 * M * |d| ≤ 1 / 2)
    (hs1 : (π * e / 2) ^ 2 * (1 - (π * e / 2) ^ 2 / 2) ≤ s) (hs2 : s ≤ (π * e / 2) ^ 2) :
    |π / 2 * ddDetune s (π * d / 2) - (-2 * (T0 * e) ^ 2 * T / (Dh * (Dh ^ 2 + (T0 * e) ^ 2)))| ≤
      (3 + 192 * (4 * M)) * (e ^ 2 / (d ^ 2 + e ^ 2)) := by
  have hT0p : 0 < T0 := by linarith
  have hdp : 0 < |d| := abs_pos.mpr hd
  set θ := Dh / (T0 * d) - 1 with hθ
  set φ := T / T0 - 1 with hφ
  have hDh : Dh = T0 * d * (1 + θ) := by rw [hθ]; field_simp; ring
  have hTT : T = T0 * (1 + φ) := by rw [hφ]; field_simp; ring
  have hθb : |θ| ≤ 4 * M * |d| := by
    have : θ = (Dh - T0 * d) / (T0 * d) := by rw [hθ]; field_simp
    rw [this, abs_div, abs_mul, abs_of_pos hT0p, div_le_iff₀ (mul_pos hT0p hdp)]
    have : M * |d| * |d| ≤ 4 * M * |d| * (T0 * |d|) := by nlinarith [mul_nonneg hM hdp.le, mul_nonneg (mul_nonneg hM hdp.le) hdp.le]
    linarith
  have hφb : |φ| ≤ 4 * M * |d| := by
    have : φ = (T - T0) / T0 := by rw [hφ]; field_simp
    rw [this, abs_div, abs_of_pos hT0p, div_le_iff₀ hT0p]
    nlinarith [mul_nonneg hM hdp.le]
  have key := env_core (K := 4 * M) he0 he hd hd1 hs1 hs2 (hθb.trans hMd) (hφb.trans hMd) (by simpa [mul_comm] using hθb)
    (by simpa [mul_comm] using hφb)
  have e1 : -(-2 * (T0 * e) ^ 2 * T / (Dh * (Dh ^ 2 + (T0 * e) ^ 2))) =
      2 * e ^ 2 * (1 + φ) / (d * (1 + θ) * (d ^ 2 * (1 + θ) ^ 2 + e ^ 2)) := by
    have h1 : 0 < 1 + θ := by have := (abs_le.mp (hθb.trans hMd)).1; linarith
    rw [hDh, hTT]
    have : d ^ 2 * (1 + θ) ^ 2 + e ^ 2 ≠ 0 := by positivity
    field_simp
  rw [sub_eq_add_neg, e1]
  exact key

lemma sin_sq_le_three {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / 8) : sin (π * e / 2) ^ 2 ≤ 3 * e ^ 2 := by
  have h1 := (s_bounds he0 he).2.1
  have : (π * e / 2) ^ 2 = π ^ 2 / 4 * e ^ 2 := by ring
  have hq : π ^ 2 / 4 ≤ 3 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  rw [this] at h1
  exact h1.trans (by nlinarith [sq_nonneg e])

lemma sq_add_le_one {d d0 e : ℝ} (hd : |d| ≤ d0) (hd0 : d0 ≤ 1 / 12) (he0 : 0 < e) (he : e ≤ 1 / 8) :
    d ^ 2 + e ^ 2 ≤ 1 := by
  have h1 : |d| ≤ 1 / 12 := hd.trans hd0
  have : d ^ 2 ≤ 1 / 144 := by nlinarith [sq_abs d, abs_nonneg d]
  nlinarith

lemma sq_le_div {d e : ℝ} (h : d ^ 2 + e ^ 2 ≤ 1) (hden : 0 < d ^ 2 + e ^ 2) : e ^ 2 ≤ e ^ 2 / (d ^ 2 + e ^ 2) := by
  rw [le_div_iff₀ hden]
  exact mul_le_of_le_one_right (sq_nonneg e) h

lemma b_term_bound {s b b0 : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) (hb0 : 0 < b0) (hb : b0 ≤ b) :
    |π / 2 * ddDetune s b| ≤ π / 2 * 1500 * (1 / b0 ^ 3 + 1) * s := by
  have hbp : 0 < b := lt_of_lt_of_le hb0 hb
  have hdb := ddDetune_bound_gen hs0 hs hbp.ne'
  rw [abs_of_pos hbp] at hdb
  rw [abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
  have h1 : 1 / b ^ 3 ≤ 1 / b0 ^ 3 := one_div_le_one_div_of_le (by positivity) (by gcongr)
  have h2 : exp (-(2 * b)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h3 : |ddDetune s b| ≤ 1500 * s * (1 / b0 ^ 3 + 1) := hdb.trans (by gcongr)
  calc π / 2 * |ddDetune s b| ≤ π / 2 * (1500 * s * (1 / b0 ^ 3 + 1)) := by gcongr
    _ = _ := by ring

lemma sq_le_ten {d e : ℝ} (hd : |d| ≤ 3) (he : e ≤ 1 / 8) (hden : 0 < d ^ 2 + e ^ 2) (he0 : 0 < e) :
    e ^ 2 ≤ 10 * (e ^ 2 / (d ^ 2 + e ^ 2)) := by
  have h9 : d ^ 2 ≤ 9 := by nlinarith [sq_abs d, abs_nonneg d]
  have h1 : e ^ 2 ≤ 1 := by nlinarith
  have : d ^ 2 + e ^ 2 ≤ 10 := by linarith
  rw [← mul_div_assoc, le_div_iff₀ hden]
  nlinarith [sq_nonneg e]

lemma far_bound {d e d0 T0 T B Dh : ℝ} (he0 : 0 < e) (hd0 : 0 < d0) (hfar : d0 < |d|) (hDge : |d| / 4 ≤ |Dh|)
    (hT0 : 1 / 4 ≤ T0) (hT0B : T0 ≤ B) (hT : 1 / 4 ≤ T) (hTB : T ≤ B) (hB : 0 ≤ B) {X : ℝ}
    (hb : X ≤ 12000 * e ^ 2 * (1 / |d| ^ 3 + exp (-(π * |d|))) + 2 * (T0 * e) ^ 2 * |T| / |Dh| ^ 3) :
    X ≤ (12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3) * e ^ 2 := by
  have hdp : 0 < |d| := lt_trans hd0 hfar
  have h1 : 1 / |d| ^ 3 ≤ 1 / d0 ^ 3 := one_div_le_one_div_of_le (by positivity) (by gcongr)
  have h2 : exp (-(π * |d|)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  have hD3 : (d0 / 4) ^ 3 ≤ |Dh| ^ 3 := by
    have : d0 / 4 ≤ |Dh| := by linarith
    gcongr
  have hD3p : 0 < (d0 / 4) ^ 3 := by positivity
  have hT0p : 0 < T0 := by linarith
  have hTa : |T| = T := abs_of_pos (by linarith)
  have h3 : 2 * (T0 * e) ^ 2 * |T| / |Dh| ^ 3 ≤ 128 * B ^ 3 / d0 ^ 3 * e ^ 2 := by
    rw [div_le_iff₀ (lt_of_lt_of_le hD3p hD3), hTa]
    have e1 : 2 * (T0 * e) ^ 2 * T ≤ 2 * (B * e) ^ 2 * B := by
      have : T0 * e ≤ B * e := by gcongr
      have h0 : 0 ≤ T0 * e := by positivity
      have : (T0 * e) ^ 2 ≤ (B * e) ^ 2 := by gcongr
      gcongr
    have e2 : 128 * B ^ 3 / d0 ^ 3 * e ^ 2 * (d0 / 4) ^ 3 = 2 * (B * e) ^ 2 * B := by
      field_simp; ring
    calc _ ≤ 2 * (B * e) ^ 2 * B := e1
      _ = 128 * B ^ 3 / d0 ^ 3 * e ^ 2 * (d0 / 4) ^ 3 := e2.symm
      _ ≤ _ := by gcongr
  have h4 : 12000 * e ^ 2 * (1 / |d| ^ 3 + exp (-(π * |d|))) ≤ 12000 * (1 / d0 ^ 3 + 1) * e ^ 2 := by
    have := add_le_add h1 h2
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 12000 * e ^ 2)]
  linarith

/-- Linearisation of a function with Lipschitz derivative between two points. -/
lemma mvt_lin {f : ℝ → ℝ} {y χ M : ℝ} (hdiff : ∀ t ∈ uIcc y χ, DifferentiableAt ℝ f t)
    (hlip : ∀ t ∈ uIcc y χ, |deriv f t - deriv f χ| ≤ M * |y - χ|) :
    |f y - f χ - deriv f χ * (y - χ)| ≤ M * |y - χ| * |y - χ| := by
  set g : ℝ → ℝ := fun t => f t - deriv f χ * t with hg
  have hgd : ∀ t ∈ uIcc y χ, DifferentiableAt ℝ g t := fun t ht =>
    (hdiff t ht).sub ((differentiableAt_id).const_mul _)
  have hgb : ∀ t ∈ uIcc y χ, ‖deriv g t‖ ≤ M * |y - χ| := by
    intro t ht
    have : deriv g t = deriv f t - deriv f χ := by
      have h := (hdiff t ht).hasDerivAt.fun_sub ((hasDerivAt_id t).const_mul (deriv f χ))
      rw [hg]
      simpa using h.deriv
    rw [this, Real.norm_eq_abs]; exact hlip t ht
  have := (convex_uIcc y χ).norm_image_sub_le_of_norm_deriv_le hgd hgb Set.right_mem_uIcc Set.left_mem_uIcc
  simp only [hg, Real.norm_eq_abs] at this
  have e : f y - deriv f χ * y - (f χ - deriv f χ * χ) = f y - f χ - deriv f χ * (y - χ) := by ring
  rwa [e] at this

open FormalResearch.ModularBootstrap.Upper.Comb in
theorem xiDet_deriv_envelope (P : UpperParams) : ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < C ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (k : ℕ) (y : ℝ), y ∈ Icc (xiStar - ρ) (xiStar + 2) →
      chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ) (xiStar + 2) →
      y ≠ chiTilde P.toCutoffParams c (k : ℝ) → 0 < epsPrime P c k → epsPrime P c k ≤ 1 / 8 →
      DifferentiableAt ℝ (XiDet P c k) y ∧
        |deriv (XiDet P c k) y| ≤
          C * (epsPrime P c k ^ 2 / ((y - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2 + epsPrime P c k ^ 2)) := by
  obtain ⟨ρ1, M, c1a, hρ1, hρ1ξ, hM, hc1a, hlip⟩ := tauHat_lip P.toCutoffParams
  obtain ⟨ρ2, B, c1b, hρ2, hρ2ξ, hB, hc1b, hup⟩ := tauHat_deriv_upper P.toCutoffParams
  obtain ⟨ρ3, c1c, hρ3, hρ3ξ, hc1c, hge⟩ := tauHat_sub_ge P.toCutoffParams
  have hxs := xiStar_pos
  have hpi0 := Real.pi_pos
  set ρ := min (min ρ1 ρ2) (min ρ3 (min (xiStar / 2) 1)) with hρdef
  have hρ0 : 0 < ρ := lt_min (lt_min hρ1 hρ2) (lt_min hρ3 (lt_min (by linarith) one_pos))
  have hρ1' : ρ ≤ ρ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2' : ρ ≤ ρ2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3' : ρ ≤ ρ3 := (min_le_right _ _).trans (min_le_left _ _)
  have hρh : ρ ≤ xiStar / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ1l : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set d0 : ℝ := min (1 / 12) (1 / (8 * M)) with hd0
  have hd0p : 0 < d0 := lt_min (by norm_num) (by positivity)
  have hd01 : d0 ≤ 1 / 12 := min_le_left _ _
  have hd0M : 4 * M * d0 ≤ 1 / 2 := by
    have : d0 ≤ 1 / (8 * M) := min_le_right _ _
    calc 4 * M * d0 ≤ 4 * M * (1 / (8 * M)) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  set b0 : ℝ := π * xiStar / 2 with hb0
  have hb0p : 0 < b0 := by positivity
  set Cb : ℝ := π / 2 * 1500 * (1 / b0 ^ 3 + 1) with hCb
  have hCb0 : 0 < Cb := by positivity
  set Cn : ℝ := (3 + 192 * (4 * M)) + Cb * 3 with hCn
  set Cf : ℝ := 10 * (12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3) with hCf
  have hCf0 : 0 < Cf := by positivity
  refine ⟨ρ, Cn + Cf, max c1a (max c1b c1c), hρ0, lt_of_le_of_lt hρ1' hρ1ξ, by positivity,
    le_trans hc1a (le_max_left _ _), fun c hc k y hy hχ hne he0 he8 => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcb : c1b ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcc : c1c ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc0 : 0 < c := by linarith [le_trans hc1a hca]
  set χ := chiTilde P.toCutoffParams c (k : ℝ) with hχdef
  set e := epsPrime P c k with hedef
  have hy1 : y ∈ Icc (xiStar - ρ1) (xiStar + 2) := ⟨by linarith [hy.1], hy.2⟩
  have hy2 : y ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hy.1], hy.2⟩
  have hy3 : y ∈ Icc (xiStar - ρ3) (xiStar + 2) := ⟨by linarith [hy.1], hy.2⟩
  have hχ1 : χ ∈ Icc (xiStar - ρ1) (xiStar + 2) := ⟨by linarith [hχ.1], hχ.2⟩
  have hχ2 : χ ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hχ.1], hχ.2⟩
  have hχ3 : χ ∈ Icc (xiStar - ρ3) (xiStar + 2) := ⟨by linarith [hχ.1], hχ.2⟩
  have hy0 : 0 < y := by linarith [hy.1]
  have hχ0 : 0 < χ := by linarith [hχ.1]
  set d := y - χ with hd
  have hdne : d ≠ 0 := sub_ne_zero.mpr hne
  have hdp : 0 < |d| := abs_pos.mpr hdne
  obtain ⟨hdiffy, -, hlipy⟩ := hlip c hca y hy1
  obtain ⟨hdiffχ, hT0, -⟩ := hlip c hca χ hχ1
  have hTd : HasDerivAt (tauHat P.toCutoffParams c) (deriv (tauHat P.toCutoffParams c) y) y := hdiffy.hasDerivAt
  have hDge : |d| / 4 ≤ |dHat P c k y| := by unfold dHat; exact hge c hcc y hy3 χ hχ3
  have hD0 : dHat P c k y ≠ 0 := by
    intro h; rw [h, abs_zero] at hDge; linarith
  have he4 : |e| ≤ 1 / 4 := by rw [abs_of_pos he0]; linarith
  have hder := xiDet_hasDerivAt P c k hy0.le hχ0.le hne he4 hTd hD0
  refine ⟨hder.differentiableAt, ?_⟩
  have hX : 0 ≤ e ^ 2 / (d ^ 2 + e ^ 2) := by positivity
  have hden : 0 < d ^ 2 + e ^ 2 := by positivity
  have hdw : |d| ≤ 3 := by
    rw [hd, abs_le]; constructor <;> linarith [hy.1, hy.2, hχ.1, hχ.2]
  have hCnX : 0 ≤ Cn * (e ^ 2 / (d ^ 2 + e ^ 2)) := by positivity
  have hCfX : 0 ≤ Cf * (e ^ 2 / (d ^ 2 + e ^ 2)) := by positivity
  rcases le_or_gt |d| d0 with hnear | hfar
  · -- near
    rw [hder.deriv]
    have hsub : uIcc y χ ⊆ Icc (xiStar - ρ1) (xiStar + 2) := Set.uIcc_subset_Icc hy1 hχ1
    have hdt : ∀ t ∈ uIcc y χ, DifferentiableAt ℝ (tauHat P.toCutoffParams c) t :=
      fun t ht => (hlip c hca t (hsub ht)).1
    have hlt : ∀ t ∈ uIcc y χ, |deriv (tauHat P.toCutoffParams c) t - deriv (tauHat P.toCutoffParams c) χ| ≤
        M * |y - χ| := by
      intro t ht
      refine ((hlip c hca t (hsub ht)).2.2 χ hχ1).trans ?_
      have h1 : |t - χ| ≤ |y - χ| := by
        rw [abs_sub_comm t, abs_sub_comm y]; exact Set.abs_sub_right_of_mem_uIcc ht
      exact mul_le_mul_of_nonneg_left h1 hM.le
    have hmv := mvt_lin hdt hlt
    have hTl : |deriv (tauHat P.toCutoffParams c) y - deriv (tauHat P.toCutoffParams c) χ| ≤ M * |d| :=
      hlipy χ hχ1
    obtain ⟨hs1, hs2, -⟩ := s_bounds he0 he8
    have hnear' := env_near (d := d) (e := e) (T0 := deriv (tauHat P.toCutoffParams c) χ)
      (T := deriv (tauHat P.toCutoffParams c) y) (Dh := dHat P c k y) (M := M) he0 he8 hdne
      (hnear.trans hd01) hT0 hTl (by unfold dHat; rw [hd]; convert hmv using 2) hM.le
      (by nlinarith [mul_pos hM hdp]) hs1 hs2
    rw [epsTil_eq P hc0 k]
    obtain ⟨-, hs2', hxx⟩ := s_bounds he0 he8
    set s0 := sin (π * e / 2) ^ 2 with hs0def
    have hs0nn : 0 ≤ s0 := sq_nonneg _
    have hs0h : s0 ≤ 1 / 2 := by linarith
    have hs03 : s0 ≤ 3 * e ^ 2 := sin_sq_le_three he0 he8
    have hbpos : b0 ≤ π * (y + χ) / 2 := by
      rw [hb0]; have : xiStar ≤ y + χ := by linarith [hy.1, hχ.1]
      have := mul_le_mul_of_nonneg_left this hpi0.le
      linarith
    have hb2 : |π / 2 * ddDetune s0 (π * (y + χ) / 2)| ≤ Cb * s0 :=
      b_term_bound hs0nn hs0h hb0p hbpos
    have hs0X : s0 ≤ 3 * (e ^ 2 / (d ^ 2 + e ^ 2)) := by
      have := sq_le_div (sq_add_le_one hnear hd01 he0 he8) hden
      linarith
    have e1 : π / 2 * (ddDetune s0 (π * d / 2) + ddDetune s0 (π * (y + χ) / 2)) -
        (-2 * (deriv (tauHat P.toCutoffParams c) χ * e) ^ 2 * deriv (tauHat P.toCutoffParams c) y /
          (dHat P c k y * (dHat P c k y ^ 2 + (deriv (tauHat P.toCutoffParams c) χ * e) ^ 2))) =
        (π / 2 * ddDetune s0 (π * d / 2) - (-2 * (deriv (tauHat P.toCutoffParams c) χ * e) ^ 2 *
          deriv (tauHat P.toCutoffParams c) y /
          (dHat P c k y * (dHat P c k y ^ 2 + (deriv (tauHat P.toCutoffParams c) χ * e) ^ 2)))) +
        π / 2 * ddDetune s0 (π * (y + χ) / 2) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have := add_le_add hnear' hb2
    refine this.trans ?_
    have h3 : Cb * s0 ≤ Cb * (3 * (e ^ 2 / (d ^ 2 + e ^ 2))) := mul_le_mul_of_nonneg_left hs0X hCb0.le
    calc _ ≤ (3 + 192 * (4 * M)) * (e ^ 2 / (d ^ 2 + e ^ 2)) + Cb * (3 * (e ^ 2 / (d ^ 2 + e ^ 2))) :=
          add_le_add_right h3 _ |> fun h => by linarith [h]
      _ = Cn * (e ^ 2 / (d ^ 2 + e ^ 2)) := by rw [hCn]; ring
      _ ≤ (Cn + Cf) * (e ^ 2 / (d ^ 2 + e ^ 2)) := by
          have h := add_mul Cn Cf (e ^ 2 / (d ^ 2 + e ^ 2))
          rw [h]; exact le_add_of_nonneg_right hCfX
  · -- far
    have hb := xiDet_deriv_bound P c k hy0.le hχ0.le hne he4 hTd hD0
    rw [epsTil_eq P hc0 k] at hb
    obtain ⟨-, hTy, hTyB⟩ := hup c hcb y hy2
    obtain ⟨-, hT0', hT0B⟩ := hup c hcb χ hχ2
    set T0 := deriv (tauHat P.toCutoffParams c) χ
    set T := deriv (tauHat P.toCutoffParams c) y
    have hfe := far_bound he0 hd0p hfar hDge hT0' hT0B hTy hTyB hB.le hb
    have hsq : e ^ 2 ≤ 10 * (e ^ 2 / (d ^ 2 + e ^ 2)) := sq_le_ten hdw he8 hden he0
    have hCfe : 0 ≤ 12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3 := by positivity
    calc _ ≤ (12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3) * e ^ 2 := hfe
      _ ≤ (12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3) * (10 * (e ^ 2 / (d ^ 2 + e ^ 2))) :=
          mul_le_mul_of_nonneg_left hsq hCfe
      _ = Cf * (e ^ 2 / (d ^ 2 + e ^ 2)) := by rw [hCf]; ring
      _ ≤ (Cn + Cf) * (e ^ 2 / (d ^ 2 + e ^ 2)) := by
          have h := add_mul Cn Cf (e ^ 2 / (d ^ 2 + e ^ 2))
          rw [h]; exact le_add_of_nonneg_left (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_deriv_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_deriv_envelope

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_deriv_envelopeOf (D : UpperDatum) (P : UpperParams) : ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < C ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (k : ℕ) (y : ℝ), y ∈ Icc (xiStar - ρ) (xiStar + 2) →
      chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ) (xiStar + 2) →
      y ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) → 0 < epsPrimeOf D P c k → epsPrimeOf D P c k ≤ 1 / 8 →
      DifferentiableAt ℝ (XiDetOf D P c k) y ∧
        |deriv (XiDetOf D P c k) y| ≤
          C * (epsPrimeOf D P c k ^ 2 / ((y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2 + epsPrimeOf D P c k ^ 2)) := by
  obtain ⟨ρ1, M, c1a, hρ1, hρ1ξ, hM, hc1a, hlip⟩ := tauHat_lipOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨ρ2, B, c1b, hρ2, hρ2ξ, hB, hc1b, hup⟩ := tauHat_deriv_upperOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨ρ3, c1c, hρ3, hρ3ξ, hc1c, hge⟩ := tauHat_sub_geOf D.toOuterTipDatum P.toCutoffParams
  have hxs := xiStar_pos
  have hpi0 := Real.pi_pos
  set ρ := min (min ρ1 ρ2) (min ρ3 (min (xiStar / 2) 1)) with hρdef
  have hρ0 : 0 < ρ := lt_min (lt_min hρ1 hρ2) (lt_min hρ3 (lt_min (by linarith) one_pos))
  have hρ1' : ρ ≤ ρ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2' : ρ ≤ ρ2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3' : ρ ≤ ρ3 := (min_le_right _ _).trans (min_le_left _ _)
  have hρh : ρ ≤ xiStar / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ1l : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set d0 : ℝ := min (1 / 12) (1 / (8 * M)) with hd0
  have hd0p : 0 < d0 := lt_min (by norm_num) (by positivity)
  have hd01 : d0 ≤ 1 / 12 := min_le_left _ _
  have hd0M : 4 * M * d0 ≤ 1 / 2 := by
    have : d0 ≤ 1 / (8 * M) := min_le_right _ _
    calc 4 * M * d0 ≤ 4 * M * (1 / (8 * M)) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  set b0 : ℝ := π * xiStar / 2 with hb0
  have hb0p : 0 < b0 := by positivity
  set Cb : ℝ := π / 2 * 1500 * (1 / b0 ^ 3 + 1) with hCb
  have hCb0 : 0 < Cb := by positivity
  set Cn : ℝ := (3 + 192 * (4 * M)) + Cb * 3 with hCn
  set Cf : ℝ := 10 * (12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3) with hCf
  have hCf0 : 0 < Cf := by positivity
  refine ⟨ρ, Cn + Cf, max c1a (max c1b c1c), hρ0, lt_of_le_of_lt hρ1' hρ1ξ, by positivity,
    le_trans hc1a (le_max_left _ _), fun c hc k y hy hχ hne he0 he8 => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcb : c1b ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcc : c1c ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc0 : 0 < c := by linarith [le_trans hc1a hca]
  set χ := chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) with hχdef
  set e := epsPrimeOf D P c k with hedef
  have hy1 : y ∈ Icc (xiStar - ρ1) (xiStar + 2) := ⟨by linarith [hy.1], hy.2⟩
  have hy2 : y ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hy.1], hy.2⟩
  have hy3 : y ∈ Icc (xiStar - ρ3) (xiStar + 2) := ⟨by linarith [hy.1], hy.2⟩
  have hχ1 : χ ∈ Icc (xiStar - ρ1) (xiStar + 2) := ⟨by linarith [hχ.1], hχ.2⟩
  have hχ2 : χ ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hχ.1], hχ.2⟩
  have hχ3 : χ ∈ Icc (xiStar - ρ3) (xiStar + 2) := ⟨by linarith [hχ.1], hχ.2⟩
  have hy0 : 0 < y := by linarith [hy.1]
  have hχ0 : 0 < χ := by linarith [hχ.1]
  set d := y - χ with hd
  have hdne : d ≠ 0 := sub_ne_zero.mpr hne
  have hdp : 0 < |d| := abs_pos.mpr hdne
  obtain ⟨hdiffy, -, hlipy⟩ := hlip c hca y hy1
  obtain ⟨hdiffχ, hT0, -⟩ := hlip c hca χ hχ1
  have hTd : HasDerivAt (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y) y := hdiffy.hasDerivAt
  have hDge : |d| / 4 ≤ |dHatOf D P c k y| := by unfold dHatOf; exact hge c hcc y hy3 χ hχ3
  have hD0 : dHatOf D P c k y ≠ 0 := by
    intro h; rw [h, abs_zero] at hDge; linarith
  have he4 : |e| ≤ 1 / 4 := by rw [abs_of_pos he0]; linarith
  have hder := xiDet_hasDerivAtOf D P c k hy0.le hχ0.le hne he4 hTd hD0
  refine ⟨hder.differentiableAt, ?_⟩
  have hX : 0 ≤ e ^ 2 / (d ^ 2 + e ^ 2) := by positivity
  have hden : 0 < d ^ 2 + e ^ 2 := by positivity
  have hdw : |d| ≤ 3 := by
    rw [hd, abs_le]; constructor <;> linarith [hy.1, hy.2, hχ.1, hχ.2]
  have hCnX : 0 ≤ Cn * (e ^ 2 / (d ^ 2 + e ^ 2)) := by positivity
  have hCfX : 0 ≤ Cf * (e ^ 2 / (d ^ 2 + e ^ 2)) := by positivity
  rcases le_or_gt |d| d0 with hnear | hfar
  · -- near
    rw [hder.deriv]
    have hsub : uIcc y χ ⊆ Icc (xiStar - ρ1) (xiStar + 2) := Set.uIcc_subset_Icc hy1 hχ1
    have hdt : ∀ t ∈ uIcc y χ, DifferentiableAt ℝ (tauHatOf D.toOuterTipDatum P.toCutoffParams c) t :=
      fun t ht => (hlip c hca t (hsub ht)).1
    have hlt : ∀ t ∈ uIcc y χ, |deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) t - deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ| ≤
        M * |y - χ| := by
      intro t ht
      refine ((hlip c hca t (hsub ht)).2.2 χ hχ1).trans ?_
      have h1 : |t - χ| ≤ |y - χ| := by
        rw [abs_sub_comm t, abs_sub_comm y]; exact Set.abs_sub_right_of_mem_uIcc ht
      exact mul_le_mul_of_nonneg_left h1 hM.le
    have hmv := mvt_lin hdt hlt
    have hTl : |deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y - deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ| ≤ M * |d| :=
      hlipy χ hχ1
    obtain ⟨hs1, hs2, -⟩ := s_bounds he0 he8
    have hnear' := env_near (d := d) (e := e) (T0 := deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ)
      (T := deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y) (Dh := dHatOf D P c k y) (M := M) he0 he8 hdne
      (hnear.trans hd01) hT0 hTl (by unfold dHatOf; rw [hd]; convert hmv using 2) hM.le
      (by nlinarith [mul_pos hM hdp]) hs1 hs2
    rw [epsTil_eqOf D P hc0 k]
    obtain ⟨-, hs2', hxx⟩ := s_bounds he0 he8
    set s0 := sin (π * e / 2) ^ 2 with hs0def
    have hs0nn : 0 ≤ s0 := sq_nonneg _
    have hs0h : s0 ≤ 1 / 2 := by linarith
    have hs03 : s0 ≤ 3 * e ^ 2 := sin_sq_le_three he0 he8
    have hbpos : b0 ≤ π * (y + χ) / 2 := by
      rw [hb0]; have : xiStar ≤ y + χ := by linarith [hy.1, hχ.1]
      have := mul_le_mul_of_nonneg_left this hpi0.le
      linarith
    have hb2 : |π / 2 * ddDetune s0 (π * (y + χ) / 2)| ≤ Cb * s0 :=
      b_term_bound hs0nn hs0h hb0p hbpos
    have hs0X : s0 ≤ 3 * (e ^ 2 / (d ^ 2 + e ^ 2)) := by
      have := sq_le_div (sq_add_le_one hnear hd01 he0 he8) hden
      linarith
    have e1 : π / 2 * (ddDetune s0 (π * d / 2) + ddDetune s0 (π * (y + χ) / 2)) -
        (-2 * (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ * e) ^ 2 * deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y /
          (dHatOf D P c k y * (dHatOf D P c k y ^ 2 + (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ * e) ^ 2))) =
        (π / 2 * ddDetune s0 (π * d / 2) - (-2 * (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ * e) ^ 2 *
          deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y /
          (dHatOf D P c k y * (dHatOf D P c k y ^ 2 + (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ * e) ^ 2)))) +
        π / 2 * ddDetune s0 (π * (y + χ) / 2) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have := add_le_add hnear' hb2
    refine this.trans ?_
    have h3 : Cb * s0 ≤ Cb * (3 * (e ^ 2 / (d ^ 2 + e ^ 2))) := mul_le_mul_of_nonneg_left hs0X hCb0.le
    calc _ ≤ (3 + 192 * (4 * M)) * (e ^ 2 / (d ^ 2 + e ^ 2)) + Cb * (3 * (e ^ 2 / (d ^ 2 + e ^ 2))) :=
          add_le_add_right h3 _ |> fun h => by linarith [h]
      _ = Cn * (e ^ 2 / (d ^ 2 + e ^ 2)) := by rw [hCn]; ring
      _ ≤ (Cn + Cf) * (e ^ 2 / (d ^ 2 + e ^ 2)) := by
          have h := add_mul Cn Cf (e ^ 2 / (d ^ 2 + e ^ 2))
          rw [h]; exact le_add_of_nonneg_right hCfX
  · -- far
    have hb := xiDet_deriv_boundOf D P c k hy0.le hχ0.le hne he4 hTd hD0
    rw [epsTil_eqOf D P hc0 k] at hb
    obtain ⟨-, hTy, hTyB⟩ := hup c hcb y hy2
    obtain ⟨-, hT0', hT0B⟩ := hup c hcb χ hχ2
    set T0 := deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) χ
    set T := deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y
    have hfe := far_bound he0 hd0p hfar hDge hT0' hT0B hTy hTyB hB.le hb
    have hsq : e ^ 2 ≤ 10 * (e ^ 2 / (d ^ 2 + e ^ 2)) := sq_le_ten hdw he8 hden he0
    have hCfe : 0 ≤ 12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3 := by positivity
    calc _ ≤ (12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3) * e ^ 2 := hfe
      _ ≤ (12000 * (1 / d0 ^ 3 + 1) + 128 * B ^ 3 / d0 ^ 3) * (10 * (e ^ 2 / (d ^ 2 + e ^ 2))) :=
          mul_le_mul_of_nonneg_left hsq hCfe
      _ = Cf * (e ^ 2 / (d ^ 2 + e ^ 2)) := by rw [hCf]; ring
      _ ≤ (Cn + Cf) * (e ^ 2 / (d ^ 2 + e ^ 2)) := by
          have h := add_mul Cn Cf (e ^ 2 / (d ^ 2 + e ^ 2))
          rw [h]; exact le_add_of_nonneg_left (by positivity)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_deriv_envelopeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_deriv_envelopeOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
