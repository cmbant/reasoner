module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauLip2

/-!
# FIVE-U package E7, part 26: the drift coefficients `γ` are `O(λ)` and Lipschitz (E7.8b (b), real-variable core)

For `f = τ̂` with `f' ≥ 1/4` and Lipschitz, `f'' = f2` bounded and Lipschitz on `[a, b]`, and `x ∈ [a, b]`, put
`D_x(y) = (f x - f y)/(x - y)` (`= f'(x)` at `y = x`, `Dq`) and `Γ_x(y) = λ (f2/f')(y) / D_x(y)`; for `y ≠ x` this is
`(τ̂''/τ̂')(y) (x - y)/(σ̂ x - σ̂ y)` with `σ̂ = τ̂/λ`.  `gam_bound`: `|Γ_x(y)| ≤ 16 M_2 λ`; `gam_lip`:
`|Γ_x(y) - Γ_x(y')| ≤ C λ |y - y'|` for all `y, y' ∈ [a, b]`, also across `y = x`.  Class: proved.
-/

@[expose] public section

open Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped

/-- The divided difference `D_x(y)`, continued by `f'(x)` at `y = x`. -/
noncomputable def Dq (f f1 : ℝ → ℝ) (x y : ℝ) : ℝ := if y = x then f1 x else (f x - f y) / (x - y)

/-- The drift coefficient in the chart (real-variable form). -/
noncomputable def Gam (f f1 f2 : ℝ → ℝ) (lam x y : ℝ) : ℝ := lam * (f2 y / f1 y) / Dq f f1 x y

section abstract

variable {f f1 f2 : ℝ → ℝ} {a b L : ℝ}

lemma Dq_near (hL0 : 0 ≤ L) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f1 t) t)
    (hL : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |f1 t - f1 s| ≤ L * |t - s|) {x y : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) : |Dq f f1 x y - f1 x| ≤ L * |y - x| := by
  by_cases h : y = x
  · simp [Dq, h]
  · have hl := lin_approx hL0 hf hL hy hx
    have hyx : y - x ≠ 0 := sub_ne_zero.2 h
    have e : Dq f f1 x y - f1 x = (f y - f x - f1 x * (y - x)) / (y - x) := by
      unfold Dq; rw [if_neg h]
      have : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      field_simp
      ring
    rw [e, abs_div, div_le_iff₀ (abs_pos.2 hyx)]
    calc _ ≤ L * (y - x) ^ 2 := hl
      _ = L * |y - x| * |y - x| := by rw [mul_assoc, ← sq, sq_abs]

lemma Dq_side (hL0 : 0 ≤ L) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f1 t) t)
    (hL : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |f1 t - f1 s| ≤ L * |t - s|) {x y y' : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) (hy' : y' ∈ Icc a b) (hs : 0 < (y - x) * (y' - x)) :
    |Dq f f1 x y - Dq f f1 x y'| ≤ L * |y - y'| := by
  have hsub : uIcc y y' ⊆ Icc a b := uIcc_subset_Icc hy hy'
  have hne : ∀ t ∈ uIcc y y', t ≠ x := by
    intro t ht htx
    subst htx
    rcases le_total y y' with h | h
    · rw [uIcc_of_le h] at ht
      rcases lt_or_gt_of_ne (show y - t ≠ 0 from fun h0 => by rw [h0] at hs; simp at hs) with h1 | h1
      · nlinarith [ht.1, ht.2]
      · nlinarith [ht.1, ht.2]
    · rw [uIcc_of_ge h] at ht
      rcases lt_or_gt_of_ne (show y - t ≠ 0 from fun h0 => by rw [h0] at hs; simp at hs) with h1 | h1
      · nlinarith [ht.1, ht.2]
      · nlinarith [ht.1, ht.2]
  have hQ : ∀ t ∈ uIcc y y', HasDerivWithinAt (fun t => (f x - f t) / (x - t))
      ((f x - f t - f1 t * (x - t)) / (x - t) ^ 2) (uIcc y y') t := by
    intro t ht
    have h1 := hf t (hsub ht)
    have hxt : x - t ≠ 0 := sub_ne_zero.2 (Ne.symm (hne t ht))
    have h2 : HasDerivAt (fun t => x - t) (-1) t := by simpa using (hasDerivAt_id t).const_sub x
    have h3 := ((h1.const_sub (f x)).div h2 hxt)
    refine (h3.congr_deriv ?_).hasDerivWithinAt
    field_simp
    ring
  have key := (convex_uIcc y y').norm_image_sub_le_of_norm_hasDerivWithin_le (C := L) hQ
    (fun t ht => by
      rw [Real.norm_eq_abs]
      have hxt : x - t ≠ 0 := sub_ne_zero.2 (Ne.symm (hne t ht))
      rw [abs_div, div_le_iff₀ (abs_pos.2 (pow_ne_zero 2 hxt))]
      have := lin_approx hL0 hf hL hx (hsub ht)
      calc _ ≤ L * (x - t) ^ 2 := this
        _ = L * |(x - t) ^ 2| := by rw [abs_of_nonneg (sq_nonneg _)])
    (left_mem_uIcc) (right_mem_uIcc)
  have e1 : Dq f f1 x y = (f x - f y) / (x - y) := by
    unfold Dq; rw [if_neg (hne y left_mem_uIcc)]
  have e2 : Dq f f1 x y' = (f x - f y') / (x - y') := by
    unfold Dq; rw [if_neg (hne y' right_mem_uIcc)]
  rw [e1, e2]
  have := key
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  rw [abs_sub_comm]
  rw [abs_sub_comm y y']
  exact this

lemma Dq_lip (hL0 : 0 ≤ L) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f1 t) t)
    (hL : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |f1 t - f1 s| ≤ L * |t - s|) {x y y' : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) (hy' : y' ∈ Icc a b) : |Dq f f1 x y - Dq f f1 x y'| ≤ L * |y - y'| := by
  by_cases hs : 0 < (y - x) * (y' - x)
  · exact Dq_side hL0 hf hL hx hy hy' hs
  · have h1 := Dq_near hL0 hf hL hx hy
    have h2 := Dq_near hL0 hf hL hx hy'
    have hopp : (y - x) * (y' - x) ≤ 0 := not_lt.1 hs
    have habs : |y - x| + |y' - x| = |y - y'| := by
      rcases le_total y x with h | h
      · rcases le_total y' x with h' | h'
        · have : y = x ∨ y' = x := by
            by_contra hc
            push_neg at hc
            have a1 : y - x < 0 := lt_of_le_of_ne (by linarith) (sub_ne_zero.2 hc.1)
            have a2 : y' - x < 0 := lt_of_le_of_ne (by linarith) (sub_ne_zero.2 hc.2)
            nlinarith
          rcases this with h0 | h0
          · subst h0; simp [abs_sub_comm]
          · subst h0; simp [abs_sub_comm]
        · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
      · rcases le_total y' x with h' | h'
        · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
        · have : y = x ∨ y' = x := by
            by_contra hc
            push_neg at hc
            have a1 : 0 < y - x := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.2 hc.1))
            have a2 : 0 < y' - x := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.2 hc.2))
            nlinarith
          rcases this with h0 | h0
          · subst h0; simp [abs_sub_comm]
          · subst h0; simp [abs_sub_comm]
    have h3 : |Dq f f1 x y - Dq f f1 x y'| ≤ |Dq f f1 x y - f1 x| + |Dq f f1 x y' - f1 x| := by
      have := abs_sub_le (Dq f f1 x y) (f1 x) (Dq f f1 x y')
      rwa [abs_sub_comm (f1 x) (Dq f f1 x y')] at this
    calc _ ≤ L * |y - x| + L * |y' - x| := h3.trans (add_le_add h1 h2)
      _ = L * |y - y'| := by rw [← habs]; ring

lemma Dq_ge (hf : ∀ t ∈ Icc a b, HasDerivAt f (f1 t) t) (hq : ∀ t ∈ Icc a b, 1 / 4 ≤ f1 t) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : 1 / 4 ≤ Dq f f1 x y := by
  by_cases h : y = x
  · simp only [Dq, h, if_true]; exact hq x hx
  · unfold Dq; rw [if_neg h]
    have hsub : uIcc y x ⊆ Icc a b := uIcc_subset_Icc hy hx
    rcases lt_or_gt_of_ne h with hlt | hgt
    · obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope f f1 hlt
        (fun t ht => (hf t (hsub (by rw [uIcc_of_le hlt.le]; exact ht))).continuousAt.continuousWithinAt)
        (fun t ht => hf t (hsub (by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self ht)))
      have : (f x - f y) / (x - y) = f1 ξ := hd.symm
      rw [this]; exact hq ξ (hsub (by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hξ))
    · obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope f f1 hgt
        (fun t ht => (hf t (hsub (by rw [uIcc_of_ge hgt.le]; exact ht))).continuousAt.continuousWithinAt)
        (fun t ht => hf t (hsub (by rw [uIcc_of_ge hgt.le]; exact Ioo_subset_Icc_self ht)))
      have hxy : x - y ≠ 0 := sub_ne_zero.2 (ne_of_lt hgt)
      have hyx : y - x ≠ 0 := sub_ne_zero.2 (ne_of_gt hgt)
      have : (f x - f y) / (x - y) = f1 ξ := by rw [hd]; field_simp; ring
      rw [this]; exact hq ξ (hsub (by rw [uIcc_of_ge hgt.le]; exact Ioo_subset_Icc_self hξ))

lemma quot_lip {u u' v v' U A B : ℝ} (hv : 1 / 4 ≤ v) (hv' : 1 / 4 ≤ v') (hu : |u'| ≤ U) (hA : |u - u'| ≤ A)
    (hB : |v - v'| ≤ B) : |u / v - u' / v'| ≤ 4 * A + 16 * U * B := by
  have hv0 : 0 < v := by linarith
  have hv0' : 0 < v' := by linarith
  have e : u / v - u' / v' = (u - u') / v + u' * (v' - v) / (v * v') := by field_simp; ring
  have h1 : |(u - u') / v| ≤ 4 * A := by
    rw [abs_div, abs_of_pos hv0, div_le_iff₀ hv0]
    nlinarith [abs_nonneg (u - u')]
  have hvv : 1 / 16 ≤ v * v' := by nlinarith
  have hU : 0 ≤ U := (abs_nonneg _).trans hu
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have h2 : |u' * (v' - v) / (v * v')| ≤ 16 * U * B := by
    rw [abs_div, abs_of_pos (mul_pos hv0 hv0'), div_le_iff₀ (mul_pos hv0 hv0'), abs_mul, abs_sub_comm]
    have : |u'| * |v - v'| ≤ U * B := mul_le_mul hu hB (abs_nonneg _) hU
    nlinarith [mul_nonneg hU hB0]
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- `Γ` is `O(M_2 λ)` and `O(λ)`-Lipschitz in the site variable. -/
theorem gam_bounds {M L L2 lam : ℝ} (hL0 : 0 ≤ L) (hM : 0 ≤ M) (hL2 : 0 ≤ L2) (hlam : 0 ≤ lam)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f1 t) t) (hq : ∀ t ∈ Icc a b, 1 / 4 ≤ f1 t)
    (hL : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |f1 t - f1 s| ≤ L * |t - s|)
    (hM2 : ∀ t ∈ Icc a b, |f2 t| ≤ M)
    (hL2' : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |f2 t - f2 s| ≤ L2 * |t - s|)
    {x y y' : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hy' : y' ∈ Icc a b) :
    |Gam f f1 f2 lam x y| ≤ 16 * M * lam ∧
      |Gam f f1 f2 lam x y - Gam f f1 f2 lam x y'| ≤
        lam * (4 * (4 * L2 + 16 * M * L) + 64 * M * L) * |y - y'| := by
  have hD := Dq_ge hf hq hx hy
  have hD' := Dq_ge hf hq hx hy'
  have hf1 := hq y hy
  have hf1' := hq y' hy'
  have hqy : |f2 y / f1 y| ≤ 4 * M := by
    rw [abs_div, abs_of_pos (by linarith : 0 < f1 y), div_le_iff₀ (by linarith)]
    nlinarith [hM2 y hy, abs_nonneg (f2 y)]
  have hqy' : |f2 y' / f1 y'| ≤ 4 * M := by
    rw [abs_div, abs_of_pos (by linarith : 0 < f1 y'), div_le_iff₀ (by linarith)]
    nlinarith [hM2 y' hy', abs_nonneg (f2 y')]
  have hDp : 0 < Dq f f1 x y := by linarith
  have hDp' : 0 < Dq f f1 x y' := by linarith
  constructor
  · unfold Gam
    rw [abs_div, abs_of_pos hDp, div_le_iff₀ hDp, abs_mul, abs_of_nonneg hlam]
    nlinarith [mul_le_mul_of_nonneg_left hqy hlam, mul_nonneg (mul_nonneg hM hlam) (sub_nonneg.2 hD)]
  · have hqL : |f2 y / f1 y - f2 y' / f1 y'| ≤ 4 * (L2 * |y - y'|) + 16 * M * (L * |y - y'|) :=
      quot_lip (U := M) hf1 hf1' (hM2 y' hy') (hL2' y hy y' hy') (hL y hy y' hy')
    have hDL := Dq_lip hL0 hf hL hx hy hy'
    have key := quot_lip (u := f2 y / f1 y) (u' := f2 y' / f1 y') (v := Dq f f1 x y) (v' := Dq f f1 x y')
      (U := 4 * M) (A := 4 * (L2 * |y - y'|) + 16 * M * (L * |y - y'|)) (B := L * |y - y'|) hD hD' hqy' hqL hDL
    have e : Gam f f1 f2 lam x y - Gam f f1 f2 lam x y' =
        lam * (f2 y / f1 y / Dq f f1 x y - f2 y' / f1 y' / Dq f f1 x y') := by
      unfold Gam; ring
    rw [e, abs_mul, abs_of_nonneg hlam]
    calc lam * |f2 y / f1 y / Dq f f1 x y - f2 y' / f1 y' / Dq f f1 x y'|
        ≤ lam * (4 * (4 * (L2 * |y - y'|) + 16 * M * (L * |y - y'|)) + 16 * (4 * M) * (L * |y - y'|)) :=
          mul_le_mul_of_nonneg_left key hlam
      _ = _ := by ring

end abstract

/-- **`γ` bounds for the true chart** (E7.8b (b)): for `c ≥ c_1` and `x, y, y' ∈ [ξ_* - ρ, ξ_* + 1]`,
`|Γ_x(y)| ≤ M λ` and `|Γ_x(y) - Γ_x(y')| ≤ M λ |y - y'|`, with `Γ_x(y) = λ (τ̂''/τ̂')(y)/D_x(y)`. -/
theorem gamma_win (P : CutoffParams) : ∃ ρ M c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < M ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc (xiStar - ρ) (xiStar + 1), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 1),
      ∀ y' ∈ Icc (xiStar - ρ) (xiStar + 1),
      |Gam (tauHat P c) (deriv (tauHat P c)) (deriv (deriv (tauHat P c))) (lam c) x y| ≤ M * lam c ∧
      |Gam (tauHat P c) (deriv (tauHat P c)) (deriv (deriv (tauHat P c))) (lam c) x y -
        Gam (tauHat P c) (deriv (tauHat P c)) (deriv (deriv (tauHat P c))) (lam c) x y'| ≤
        M * lam c * |y - y'| := by
  obtain ⟨ρ1, M1, c1, hρ1, hρ1ξ, hM1, hc1, h1⟩ := tauHat_lip P
  obtain ⟨ρ2, M2, c2, hρ2, hρ2ξ, hM2, hc2, h2⟩ := tauHat_lip2 P
  set ρ := min ρ1 ρ2 with hρ
  have hρ0 : 0 < ρ := lt_min hρ1 hρ2
  have hsub1 : Icc (xiStar - ρ) (xiStar + 1) ⊆ Icc (xiStar - ρ1) (xiStar + 2) := fun t ht =>
    ⟨by linarith [ht.1, min_le_left ρ1 ρ2], by linarith [ht.2]⟩
  have hsub2 : Icc (xiStar - ρ) (xiStar + 1) ⊆ Icc (xiStar - ρ2) (xiStar + 1) := fun t ht =>
    ⟨by linarith [ht.1, min_le_right ρ1 ρ2], ht.2⟩
  set A : ℝ := 16 * M2 with hA
  set B : ℝ := 4 * (4 * M2 + 16 * M2 * M1) + 64 * M2 * M1 with hB
  refine ⟨ρ, max A B, max c1 c2, hρ0, lt_of_le_of_lt (min_le_left _ _) hρ1ξ,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), le_max_of_le_left hc1, fun c hc x hx y hy y' hy' => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hc2' : c2 ≤ c := (le_max_right _ _).trans hc
  have hlam : 0 ≤ lam c := by
    have hc0 : 0 < c := by linarith
    exact (lam_pos7 hc0).le
  have hf : ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1), HasDerivAt (tauHat P c) (deriv (tauHat P c) t) t :=
    fun t ht => ((h1 c hc1' t (hsub1 ht)).1).hasDerivAt
  have hq : ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1), 1 / 4 ≤ deriv (tauHat P c) t :=
    fun t ht => (h1 c hc1' t (hsub1 ht)).2.1
  have hL : ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1), ∀ s ∈ Icc (xiStar - ρ) (xiStar + 1),
      |deriv (tauHat P c) t - deriv (tauHat P c) s| ≤ M1 * |t - s| :=
    fun t ht s hs => (h1 c hc1' t (hsub1 ht)).2.2 s (hsub1 hs)
  have hM : ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1), |deriv (deriv (tauHat P c)) t| ≤ M2 :=
    fun t ht => (h2 c hc2' t (hsub2 ht)).2.2.1
  have hL2 : ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1), ∀ s ∈ Icc (xiStar - ρ) (xiStar + 1),
      |deriv (deriv (tauHat P c)) t - deriv (deriv (tauHat P c)) s| ≤ M2 * |t - s| :=
    fun t ht s hs => (h2 c hc2' t (hsub2 ht)).2.2.2 s (hsub2 hs)
  obtain ⟨b1, b2⟩ := gam_bounds (f := tauHat P c) (f1 := deriv (tauHat P c)) (f2 := deriv (deriv (tauHat P c)))
    hM1.le hM2.le hM2.le hlam hf hq hL hM hL2 hx hy hy'
  have hAm : A ≤ max A B := le_max_left _ _
  have hBm : B ≤ max A B := le_max_right _ _
  constructor
  · calc _ ≤ 16 * M2 * lam c := b1
      _ ≤ _ := by rw [← hA]; exact mul_le_mul_of_nonneg_right hAm hlam
  · calc _ ≤ lam c * B * |y - y'| := by
          have : lam c * (4 * (4 * M2 + 16 * M2 * M1) + 64 * M2 * M1) * |y - y'| = lam c * B * |y - y'| := by
            rw [hB]
          linarith
      _ ≤ max A B * lam c * |y - y'| := by
          have : lam c * B ≤ max A B * lam c := by nlinarith [mul_le_mul_of_nonneg_right hBm hlam]
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _)

/-- For `y ≠ x`, `Γ_x(y) = (τ̂''/τ̂')(y) (x - y)/(σ̂ x - σ̂ y)`. -/
lemma gam_eq (P : CutoffParams) {c : ℝ} (hc : 0 < c) {x y : ℝ} (hxy : y ≠ x) :
    Gam (tauHat P c) (deriv (tauHat P c)) (deriv (deriv (tauHat P c))) (lam c) x y =
      deriv (deriv (tauHat P c)) y / deriv (tauHat P c) y * (x - y) / (sigmaHat P c x - sigmaHat P c y) := by
  unfold Gam Dq sigmaHat
  rw [if_neg hxy]
  have hl : lam c ≠ 0 := (lam_pos7 hc).ne'
  have hx' : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  by_cases hd : tauHat P c x - tauHat P c y = 0
  · have h0 : tauHat P c x / lam c - tauHat P c y / lam c = 0 := by rw [← sub_div, hd, zero_div]
    simp [hd, h0]
  · have : tauHat P c x / lam c - tauHat P c y / lam c ≠ 0 := by
      rw [← sub_div]; exact div_ne_zero hd hl
    field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.gamma_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gamma_win
/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.gam_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gam_eq

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`γ` bounds for the true chart** (E7.8b (b)): for `c ≥ c_1` and `x, y, y' ∈ [ξ_* - ρ, ξ_* + 1]`,
`|Γ_x(y)| ≤ M λ` and `|Γ_x(y) - Γ_x(y')| ≤ M λ |y - y'|`, with `Γ_x(y) = λ (τ̂''/τ̂')(y)/D_x(y)`. -/
theorem gamma_winOf (D : OuterTipDatum) (P : CutoffParams) : ∃ ρ M c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < M ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc (xiStar - ρ) (xiStar + 1), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 1),
      ∀ y' ∈ Icc (xiStar - ρ) (xiStar + 1),
      |Gam (tauHatOf D P c) (deriv (tauHatOf D P c)) (deriv (deriv (tauHatOf D P c))) (lam c) x y| ≤ M * lam c ∧
      |Gam (tauHatOf D P c) (deriv (tauHatOf D P c)) (deriv (deriv (tauHatOf D P c))) (lam c) x y -
        Gam (tauHatOf D P c) (deriv (tauHatOf D P c)) (deriv (deriv (tauHatOf D P c))) (lam c) x y'| ≤
        M * lam c * |y - y'| := by
  obtain ⟨ρ1, M1, c1, hρ1, hρ1ξ, hM1, hc1, h1⟩ := tauHat_lipOf D P
  obtain ⟨ρ2, M2, c2, hρ2, hρ2ξ, hM2, hc2, h2⟩ := tauHat_lip2Of D P
  set ρ := min ρ1 ρ2 with hρ
  have hρ0 : 0 < ρ := lt_min hρ1 hρ2
  have hsub1 : Icc (xiStar - ρ) (xiStar + 1) ⊆ Icc (xiStar - ρ1) (xiStar + 2) := fun t ht =>
    ⟨by linarith [ht.1, min_le_left ρ1 ρ2], by linarith [ht.2]⟩
  have hsub2 : Icc (xiStar - ρ) (xiStar + 1) ⊆ Icc (xiStar - ρ2) (xiStar + 1) := fun t ht =>
    ⟨by linarith [ht.1, min_le_right ρ1 ρ2], ht.2⟩
  set A : ℝ := 16 * M2 with hA
  set B : ℝ := 4 * (4 * M2 + 16 * M2 * M1) + 64 * M2 * M1 with hB
  refine ⟨ρ, max A B, max c1 c2, hρ0, lt_of_le_of_lt (min_le_left _ _) hρ1ξ,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), le_max_of_le_left hc1, fun c hc x hx y hy y' hy' => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hc2' : c2 ≤ c := (le_max_right _ _).trans hc
  have hlam : 0 ≤ lam c := by
    have hc0 : 0 < c := by linarith
    exact (lam_pos7 hc0).le
  have hf : ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1), HasDerivAt (tauHatOf D P c) (deriv (tauHatOf D P c) t) t :=
    fun t ht => ((h1 c hc1' t (hsub1 ht)).1).hasDerivAt
  have hq : ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1), 1 / 4 ≤ deriv (tauHatOf D P c) t :=
    fun t ht => (h1 c hc1' t (hsub1 ht)).2.1
  have hL : ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1), ∀ s ∈ Icc (xiStar - ρ) (xiStar + 1),
      |deriv (tauHatOf D P c) t - deriv (tauHatOf D P c) s| ≤ M1 * |t - s| :=
    fun t ht s hs => (h1 c hc1' t (hsub1 ht)).2.2 s (hsub1 hs)
  have hM : ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1), |deriv (deriv (tauHatOf D P c)) t| ≤ M2 :=
    fun t ht => (h2 c hc2' t (hsub2 ht)).2.2.1
  have hL2 : ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1), ∀ s ∈ Icc (xiStar - ρ) (xiStar + 1),
      |deriv (deriv (tauHatOf D P c)) t - deriv (deriv (tauHatOf D P c)) s| ≤ M2 * |t - s| :=
    fun t ht s hs => (h2 c hc2' t (hsub2 ht)).2.2.2 s (hsub2 hs)
  obtain ⟨b1, b2⟩ := gam_bounds (f := tauHatOf D P c) (f1 := deriv (tauHatOf D P c)) (f2 := deriv (deriv (tauHatOf D P c)))
    hM1.le hM2.le hM2.le hlam hf hq hL hM hL2 hx hy hy'
  have hAm : A ≤ max A B := le_max_left _ _
  have hBm : B ≤ max A B := le_max_right _ _
  constructor
  · calc _ ≤ 16 * M2 * lam c := b1
      _ ≤ _ := by rw [← hA]; exact mul_le_mul_of_nonneg_right hAm hlam
  · calc _ ≤ lam c * B * |y - y'| := by
          have : lam c * (4 * (4 * M2 + 16 * M2 * M1) + 64 * M2 * M1) * |y - y'| = lam c * B * |y - y'| := by
            rw [hB]
          linarith
      _ ≤ max A B * lam c * |y - y'| := by
          have : lam c * B ≤ max A B * lam c := by nlinarith [mul_le_mul_of_nonneg_right hBm hlam]
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _)


/-- For `y ≠ x`, `Γ_x(y) = (τ̂''/τ̂')(y) (x - y)/(σ̂ x - σ̂ y)`. -/
lemma gam_eqOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) {x y : ℝ} (hxy : y ≠ x) :
    Gam (tauHatOf D P c) (deriv (tauHatOf D P c)) (deriv (deriv (tauHatOf D P c))) (lam c) x y =
      deriv (deriv (tauHatOf D P c)) y / deriv (tauHatOf D P c) y * (x - y) / (sigmaHatOf D P c x - sigmaHatOf D P c y) := by
  unfold Gam Dq sigmaHatOf
  rw [if_neg hxy]
  have hl : lam c ≠ 0 := (lam_pos7 hc).ne'
  have hx' : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  by_cases hd : tauHatOf D P c x - tauHatOf D P c y = 0
  · have h0 : tauHatOf D P c x / lam c - tauHatOf D P c y / lam c = 0 := by rw [← sub_div, hd, zero_div]
    simp [hd, h0]
  · have : tauHatOf D P c x / lam c - tauHatOf D P c y / lam c ≠ 0 := by
      rw [← sub_div]; exact div_ne_zero hd hl
    field_simp


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.gamma_winOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gamma_winOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
