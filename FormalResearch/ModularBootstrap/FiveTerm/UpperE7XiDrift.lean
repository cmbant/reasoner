module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauLip2

/-!
# FIVE-U package E7, part 23: second-order expansion of the pair detuning `XiDet` (E7.8a)

For the pair `k` with site `y = χ̃_k`, `d = x - y`, `m = τ̂'(y)`, `T = ε̃²/(D̂² + ε̃²)` and `F = τ̂''`:

`|XiDet_k(x) - (F(y)/m) d T| ≤ C_R ε'² e^{-π|d|} + C_1 (d² + ε'²) T`   (`xiDet_drift`),

the TeX's `δΞ_k(x) = T_k (τ̂''/τ̂')(χ'_k)(x - χ'_k) + O(T_k((x-χ'_k)² + λ³))` (with `ε'² ≲ λ³` giving the `λ³`; the
exponentially small `C_R ε'² e^{-π|d|}` is the detuning remainder).  Abstract part `near_log_second`:
`|log(1 + B) - log(1 + A) - 2ϑ T| ≤ 40 (ϑ² + ε² + d²) T`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.Upper.Comb

lemma abs_log_one_add_sub_le_sq {u : ℝ} (hu : |u| ≤ 1 / 2) : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hu1 := abs_le.1 hu
  have hp : 0 < 1 + u := by linarith
  have h1 := Real.log_le_sub_one_of_pos hp
  have h3 := Real.one_sub_inv_le_log_of_pos hp
  have h4 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
  rw [h4] at h3
  have h5 : u - 2 * u ^ 2 ≤ u / (1 + u) := by
    rw [le_div_iff₀ hp]; nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) (by linarith : (0 : ℝ) ≤ 1 / 2 + u)]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg u]

/-- Real core: `B = A + A q`, `|q| ≤ 3|ϑ| + 2g`, `|q - 2ϑ| ≤ 1.21 g + ϑ²`. -/
lemma log_second_core {A B q ϑ g : ℝ} (hA : 0 ≤ A) (hB : B = A + A * q) (hϑ : |ϑ| ≤ 1 / 10) (hg0 : 0 ≤ g)
    (hgs : g ≤ 1 / 20) (hq : |q| ≤ 3 * |ϑ| + 2 * g) (hq2 : |q - 2 * ϑ| ≤ 1.21 * g + ϑ ^ 2) :
    |Real.log (1 + B) - Real.log (1 + A) - 2 * ϑ * (A / (1 + A))| ≤ (37 * ϑ ^ 2 + 2.01 * g) * (A / (1 + A)) := by
  have hA1 : 0 < 1 + A := by linarith
  have hT0 : 0 ≤ A / (1 + A) := by positivity
  have hT1 : A / (1 + A) ≤ 1 := by rw [div_le_one hA1]; linarith
  set T : ℝ := A / (1 + A) with hTdef
  have hqs : |q| ≤ 2 / 5 := by linarith
  set u := T * q with hu
  have hub : |u| ≤ 1 / 2 := by
    rw [hu, abs_mul, abs_of_nonneg hT0]
    have := mul_le_mul hT1 hqs (abs_nonneg _) zero_le_one
    linarith
  have hlog : Real.log (1 + B) - Real.log (1 + A) = Real.log (1 + u) := by
    have h1 : 1 + B = (1 + A) * (1 + u) := by
      rw [hB, hu, hTdef]; field_simp; ring
    have hu1 : 0 < 1 + u := by have := (abs_le.1 hub).1; linarith
    rw [h1, Real.log_mul hA1.ne' hu1.ne']; ring
  rw [hlog]
  have h2 := abs_log_one_add_sub_le_sq hub
  have hsq : q ^ 2 ≤ 18 * ϑ ^ 2 + 0.4 * g := by
    have h3 : |q| ^ 2 ≤ (3 * |ϑ| + 2 * g) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hq 2
    rw [sq_abs] at h3
    have h4 : (3 * |ϑ| + 2 * g) ^ 2 ≤ 18 * |ϑ| ^ 2 + 8 * g ^ 2 := by nlinarith [sq_nonneg (3 * |ϑ| - 2 * g)]
    rw [sq_abs] at h4
    have h5 : g ^ 2 ≤ g / 20 := by nlinarith
    linarith
  have hu2 : u ^ 2 ≤ T * q ^ 2 := by
    rw [hu, mul_pow]
    have : T ^ 2 ≤ T := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg q)
  have hdiff : |u - 2 * ϑ * T| ≤ T * (1.21 * g + ϑ ^ 2) := by
    have : u - 2 * ϑ * T = T * (q - 2 * ϑ) := by rw [hu]; ring
    rw [this, abs_mul, abs_of_nonneg hT0]
    exact mul_le_mul_of_nonneg_left hq2 hT0
  have hfin : |Real.log (1 + u) - 2 * ϑ * T| ≤ 2 * u ^ 2 + T * (1.21 * g + ϑ ^ 2) := by
    have e : Real.log (1 + u) - 2 * ϑ * T = (Real.log (1 + u) - u) + (u - 2 * ϑ * T) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add h2 hdiff)
  have hTq : T * q ^ 2 ≤ T * (18 * ϑ ^ 2 + 0.4 * g) := mul_le_mul_of_nonneg_left hsq hT0
  refine hfin.trans ?_
  have : T * (1.21 * g + ϑ ^ 2) + 2 * (T * (18 * ϑ ^ 2 + 0.4 * g)) = (37 * ϑ ^ 2 + 2.01 * g) * T := by ring
  linarith

/-- **Second-order near pair, abstract form.**  With `D = (x - y) m (1 + ϑ)`, `|ϑ| ≤ 1/10`, `|x - y| ≤ 1/10`,
`0 < ε ≤ 1/8`: `|log(1 + B) - log(1 + A) - 2ϑ T| ≤ 40 (ϑ² + ε² + (x-y)²) T`, `A = (ε m)²/D²`, `T = A/(1 + A)`. -/
lemma near_log_second {x y m ϑ ε : ℝ} (hm : 0 < m) (hxy : x ≠ y) (hd : |x - y| ≤ 1 / 10)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 8) (hϑ : |ϑ| ≤ 1 / 10) :
    |Real.log (1 + pairB y ε x) - Real.log (1 + (ε * m) ^ 2 / ((x - y) * m * (1 + ϑ)) ^ 2) -
        2 * ϑ * nearT (ε * m) ((x - y) * m * (1 + ϑ))| ≤
      40 * (ϑ ^ 2 + ε ^ 2 + (x - y) ^ 2) * nearT (ε * m) ((x - y) * m * (1 + ϑ)) := by
  have hpi := Real.pi_pos
  have hpi4 : π < 3.15 := by linarith [Real.pi_lt_d2]
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hϑ1 : 0 < 1 + ϑ := by have := neg_abs_le ϑ; linarith
  have hu0 : π * (x - y) / 2 ≠ 0 := by positivity
  have he0 : 0 < π * ε / 2 := by positivity
  have he1 : π * ε / 2 ≤ 1 := by nlinarith
  have hu1 : |π * (x - y) / 2| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_two]; nlinarith
  obtain ⟨r1, r2⟩ := rho_bounds he0 he1 hu0 hu1
  have hB := pairB_eq hxy hε0
  generalize Real.sin (π * ε / 2) ^ 2 / (π * ε / 2) ^ 2 *
      ((π * (x - y) / 2) ^ 2 / Real.sinh (π * (x - y) / 2) ^ 2) = ρ at hB r1 r2
  have hpi2 : π ^ 2 ≤ 10 := by nlinarith
  have hg : (π * ε / 2) ^ 2 / 3 + (π * (x - y) / 2) ^ 2 ≤ ε ^ 2 + 3 * (x - y) ^ 2 := by
    have h1 : (π * ε / 2) ^ 2 / 3 ≤ ε ^ 2 := by
      rw [div_pow, mul_pow]; nlinarith [mul_nonneg (sub_nonneg.2 hpi2) (sq_nonneg ε), sq_nonneg ε]
    have h2 : (π * (x - y) / 2) ^ 2 ≤ 3 * (x - y) ^ 2 := by
      rw [div_pow, mul_pow]; nlinarith [mul_nonneg (sub_nonneg.2 hpi2) (sq_nonneg (x - y)), sq_nonneg (x - y)]
    linarith
  have hg0 : 0 ≤ (π * ε / 2) ^ 2 / 3 + (π * (x - y) / 2) ^ 2 := by positivity
  have hdd : (x - y) ^ 2 ≤ 1 / 100 := by
    have : (x - y) ^ 2 = |x - y| ^ 2 := (sq_abs _).symm
    rw [this]; nlinarith [abs_nonneg (x - y)]
  have hεε : ε ^ 2 ≤ 1 / 64 := by nlinarith
  have hgs : (π * ε / 2) ^ 2 / 3 + (π * (x - y) / 2) ^ 2 ≤ 1 / 20 := by linarith
  have hk := rho_correction (g := (π * ε / 2) ^ 2 / 3 + (π * (x - y) / 2) ^ 2) r2 (by linarith) hg0 hϑ
  set g := (π * ε / 2) ^ 2 / 3 + (π * (x - y) / 2) ^ 2 with hgdef
  have hA : (ε * m) ^ 2 / ((x - y) * m * (1 + ϑ)) ^ 2 = ε ^ 2 / (x - y) ^ 2 / (1 + ϑ) ^ 2 := by
    field_simp
  have hT : nearT (ε * m) ((x - y) * m * (1 + ϑ)) =
      (ε ^ 2 / (x - y) ^ 2 / (1 + ϑ) ^ 2) / (1 + ε ^ 2 / (x - y) ^ 2 / (1 + ϑ) ^ 2) := by
    have hD : (x - y) * m * (1 + ϑ) ≠ 0 := by positivity
    unfold nearT
    field_simp
  have hw0 : 0 < ε ^ 2 / (x - y) ^ 2 := by positivity
  generalize hwdef : ε ^ 2 / (x - y) ^ 2 = w at hB hw0 hA hT
  rw [hA, hT]
  have hA0 : 0 ≤ w / (1 + ϑ) ^ 2 := by positivity
  set q := ρ * (1 + ϑ) ^ 2 - 1 with hq
  have hBA : pairB y ε x = w / (1 + ϑ) ^ 2 + w / (1 + ϑ) ^ 2 * q := by
    rw [hB, hq]; field_simp; ring
  have hϑ2 := abs_le.1 hϑ
  have hρg : |(ρ - 1) * (1 + ϑ) ^ 2| ≤ g * 1.21 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (1 + ϑ))]
    have : |ρ - 1| ≤ g := by rw [abs_le]; constructor <;> linarith
    exact mul_le_mul this (by nlinarith) (sq_nonneg _) hg0
  have hq2 : |q - 2 * ϑ| ≤ 1.21 * g + ϑ ^ 2 := by
    have hqe : q - 2 * ϑ = (ρ - 1) * (1 + ϑ) ^ 2 + ϑ ^ 2 := by rw [hq]; ring
    rw [hqe]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg ϑ)]; linarith
  have key := log_second_core hA0 hBA hϑ hg0 hgs hk hq2
  refine key.trans ?_
  have hT0 : 0 ≤ w / (1 + ϑ) ^ 2 / (1 + w / (1 + ϑ) ^ 2) := by positivity
  have hb : (37 * ϑ ^ 2 + 2.01 * g) ≤ 40 * (ϑ ^ 2 + ε ^ 2 + (x - y) ^ 2) := by
    have := sq_nonneg ε; have := sq_nonneg (x - y); have := sq_nonneg ϑ
    linarith
  exact mul_le_mul_of_nonneg_right hb hT0

/-- Second-order Taylor bound with a Lipschitz second derivative. -/
lemma taylor_second {f f1 f2 : ℝ → ℝ} {a b L3 : ℝ} (hL3 : 0 ≤ L3) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t ∈ Icc a b, HasDerivAt f1 (f2 t) t)
    (hL : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |f2 t - f2 s| ≤ L3 * |t - s|) {x y : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) :
    |f x - f y - f1 y * (x - y) - f2 y / 2 * (x - y) ^ 2| ≤ L3 * |x - y| ^ 3 := by
  have hsub : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
  have key := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => f t - f1 y * t - f2 y / 2 * (t - y) ^ 2) (f' := fun t => f1 t - f1 y - f2 y * (t - y))
    (C := L3 * |x - y| ^ 2) (s := uIcc x y) (x := y) (y := x)
    (fun t ht => by
      have h1 := ((hf t (hsub ht)).sub ((hasDerivAt_id t).const_mul (f1 y))).sub
        ((((hasDerivAt_id t).sub_const y).pow 2).const_mul (f2 y / 2))
      refine (h1.congr_deriv ?_).hasDerivWithinAt
      simp only [id, Nat.cast_ofNat]; ring)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      have h1 := lin_approx hL3 hf1 hL (hsub ht) hy
      have h2 : (t - y) ^ 2 ≤ |x - y| ^ 2 := by
        rw [← sq_abs (t - y)]
        apply pow_le_pow_left₀ (abs_nonneg _)
        rw [mem_uIcc] at ht
        rw [abs_le]
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;>
          linarith [le_abs_self (x - y), neg_abs_le (x - y)]
      calc _ ≤ L3 * (t - y) ^ 2 := h1
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hL3)
    (right_mem_uIcc) (left_mem_uIcc)
  simp only [Real.norm_eq_abs] at key
  calc |f x - f y - f1 y * (x - y) - f2 y / 2 * (x - y) ^ 2|
      = |(f x - f1 y * x - f2 y / 2 * (x - y) ^ 2) - (f y - f1 y * y - f2 y / 2 * (y - y) ^ 2)| := by ring_nf
    _ ≤ L3 * |x - y| ^ 2 * |x - y| := key
    _ = L3 * |x - y| ^ 3 := by ring

/-- **Second-order near pair (E7.8a).**  With `m = τ̂'(χ̃_k)`, `F = τ̂''`, `T = ε̃²/(D̂² + ε̃²)`, `d = x - χ̃_k`:
`|XiDet_k(x) - (F(χ̃_k)/m) d T| ≤ C_R ε'² e^{-π|d|} + (40 (L/c_τ)² + 40 + 2 L_3/c_τ)(d² + ε'²) T`,
where `τ̂' ≥ c_τ`, `τ̂'` is `L`-Lipschitz, `τ̂''` is `L_3`-Lipschitz on `[a, b]`, `L|d| ≤ c_τ/10`. -/
theorem xiDet_drift : ∃ CR : ℝ, 0 < CR ∧ ∀ (P : UpperParams) {c : ℝ}, 0 < c → ∀ {k : ℕ} {x a b L L3 cτ : ℝ},
    0 < cτ → 0 ≤ L → 0 ≤ L3 → (∀ t ∈ Icc a b, DifferentiableAt ℝ (tauHat P.toCutoffParams c) t) →
    (∀ t ∈ Icc a b, DifferentiableAt ℝ (deriv (tauHat P.toCutoffParams c)) t) →
    (∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |deriv (tauHat P.toCutoffParams c) t - deriv (tauHat P.toCutoffParams c) s| ≤
      L * |t - s|) →
    (∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |deriv (deriv (tauHat P.toCutoffParams c)) t -
        deriv (deriv (tauHat P.toCutoffParams c)) s| ≤ L3 * |t - s|) →
    (∀ t ∈ Icc a b, cτ ≤ deriv (tauHat P.toCutoffParams c) t) → x ∈ Icc a b →
    chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc a b → xiStar / 2 ≤ x → xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) →
    x ≠ chiTilde P.toCutoffParams c (k : ℝ) → |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ 1 / 10 →
    L * |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ cτ / 10 → 0 < epsPrime P c k → epsPrime P c k ≤ 1 / 8 →
    |XiDet P c k x - deriv (deriv (tauHat P.toCutoffParams c)) (chiTilde P.toCutoffParams c (k : ℝ)) /
        deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) *
        (x - chiTilde P.toCutoffParams c (k : ℝ)) * nearT (epsTil P c k) (dHat P c k x)| ≤
      CR * epsPrime P c k ^ 2 * Real.exp (-π * |x - chiTilde P.toCutoffParams c (k : ℝ)|) +
      (40 * (L / cτ) ^ 2 + 40 + 2 * (L3 / cτ)) *
        ((x - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2 + epsPrime P c k ^ 2) * nearT (epsTil P c k) (dHat P c k x) := by
  obtain ⟨CR, hCR, hR⟩ := detuneRem_bounds
  refine ⟨CR, hCR, fun P c hc k x a b L L3 cτ hcτ hL0 hL30 hdiff hdiff2 hLip hLip3 hder hx hy hxs hys hxy hd hLd
    he0 he8 => ?_⟩
  set y := chiTilde P.toCutoffParams c (k : ℝ) with hydef
  set ε := epsPrime P c k with hε
  set m := deriv (tauHat P.toCutoffParams c) y with hm
  set F := deriv (deriv (tauHat P.toCutoffParams c)) y with hFdef
  have hm0 : cτ ≤ m := hder y hy
  have hmpos : 0 < m := lt_of_lt_of_le hcτ hm0
  have hxpos : 0 < x := by linarith [xiStar_pos]
  have hypos : 0 < y := by linarith [xiStar_pos]
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hlin := lin_approx hL0 (fun t ht => (hdiff t ht).hasDerivAt) hLip hx hy
  have htay := taylor_second hL30 (fun t ht => (hdiff t ht).hasDerivAt) (fun t ht => (hdiff2 t ht).hasDerivAt)
    hLip3 hx hy
  set D := dHat P c k x with hDdef
  have hD : D = tauHat P.toCutoffParams c x - tauHat P.toCutoffParams c y := rfl
  set ϑ : ℝ := D / ((x - y) * m) - 1 with hϑdef
  have hDeq : D = (x - y) * m * (1 + ϑ) := by
    rw [hϑdef]; field_simp; ring
  have e1 : ϑ = (D - m * (x - y)) / ((x - y) * m) := by rw [hϑdef]; field_simp
  have hϑ : |ϑ| ≤ L * |x - y| / cτ := by
    rw [e1, abs_div, abs_mul, abs_of_pos hmpos, div_le_div_iff₀ (by positivity) hcτ]
    have : |D - m * (x - y)| ≤ L * (x - y) ^ 2 := by
      have := hlin
      rw [hD]; convert this using 2
    calc |D - m * (x - y)| * cτ ≤ L * (x - y) ^ 2 * cτ := by gcongr
      _ = L * |x - y| * (|x - y| * cτ) := by rw [← sq_abs]; ring
      _ ≤ L * |x - y| * (|x - y| * m) := by gcongr
  have hϑ1 : |ϑ| ≤ 1 / 10 := by
    refine hϑ.trans ?_
    rw [div_le_iff₀ hcτ]; linarith
  -- drift coefficient
  have hdrift : |2 * ϑ - F / m * (x - y)| ≤ 2 * (L3 / cτ) * (x - y) ^ 2 := by
    have e2 : 2 * ϑ - F / m * (x - y) = 2 * ((D - m * (x - y) - F / 2 * (x - y) ^ 2) / ((x - y) * m)) := by
      rw [e1]; field_simp
    have h3 : |D - m * (x - y) - F / 2 * (x - y) ^ 2| ≤ L3 * |x - y| ^ 3 := by
      have := htay
      rw [hD]; convert this using 2
    rw [e2, abs_mul, abs_two, abs_div, abs_mul, abs_of_pos hmpos]
    have hd0 : 0 < |x - y| := abs_pos.2 hxy'
    have h4 : |D - m * (x - y) - F / 2 * (x - y) ^ 2| / (|x - y| * m) ≤ L3 * |x - y| ^ 3 / (|x - y| * m) :=
      div_le_div_of_nonneg_right h3 (by positivity)
    have h5 : L3 * |x - y| ^ 3 / (|x - y| * m) ≤ L3 / cτ * (x - y) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : L3 / cτ * (x - y) ^ 2 * (|x - y| * m) = L3 * |x - y| ^ 3 * (m / cτ) := by
        rw [← sq_abs (x - y)]; field_simp
      rw [this]
      have : 1 ≤ m / cτ := by rw [le_div_iff₀ hcτ]; linarith
      nlinarith [mul_nonneg hL30 (pow_nonneg hd0.le 3)]
    linarith
  have hnl := near_log_second (x := x) (y := y) (m := m) (ϑ := ϑ) (ε := ε) hmpos hxy hd he0 he8 hϑ1
  have hεt : epsTil P c k = ε * m := by rw [epsTil_eq P hc k]; ring
  have hA : epsTil P c k ^ 2 / D ^ 2 = (ε * m) ^ 2 / ((x - y) * m * (1 + ϑ)) ^ 2 := by
    rw [hεt, hDeq]
  have hT : nearT (epsTil P c k) D = nearT (ε * m) ((x - y) * m * (1 + ϑ)) := by rw [hεt, hDeq]
  have hdelta := deltaDetune_eq_add hypos.le hxpos.le hxy he0.le he8
  obtain ⟨hR0, hR1⟩ := hR hxs hys he0.le he8
  have hT0 := nearT_nonneg (epsTil P c k) D
  have hX : XiDet P c k x = (Real.log (1 + pairB y ε x) - Real.log (1 + epsTil P c k ^ 2 / D ^ 2)) +
      detuneRem y ε x := by
    unfold XiDet
    rw [← hDdef, hdelta]; ring
  rw [hA] at hX
  rw [hT] at hT0 ⊢
  set T := nearT (ε * m) ((x - y) * m * (1 + ϑ)) with hTdef
  have hϑsq : ϑ ^ 2 ≤ (L / cτ) ^ 2 * (x - y) ^ 2 := by
    have : |ϑ| ≤ L / cτ * |x - y| := by rw [← mul_div_right_comm]; exact hϑ
    calc ϑ ^ 2 = |ϑ| ^ 2 := (sq_abs ϑ).symm
      _ ≤ (L / cτ * |x - y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by rw [mul_pow, sq_abs]
  have hE0 := hR0
  have hmain : |XiDet P c k x - F / m * (x - y) * T| ≤ detuneRem y ε x +
      (|(Real.log (1 + pairB y ε x) - Real.log (1 + (ε * m) ^ 2 / ((x - y) * m * (1 + ϑ)) ^ 2)) - 2 * ϑ * T| +
        |2 * ϑ - F / m * (x - y)| * T) := by
    have e : XiDet P c k x - F / m * (x - y) * T = detuneRem y ε x +
        (((Real.log (1 + pairB y ε x) - Real.log (1 + (ε * m) ^ 2 / ((x - y) * m * (1 + ϑ)) ^ 2)) - 2 * ϑ * T) +
          (2 * ϑ - F / m * (x - y)) * T) := by rw [hX]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hR0]
    have := abs_add_le (((Real.log (1 + pairB y ε x) - Real.log (1 + (ε * m) ^ 2 / ((x - y) * m * (1 + ϑ)) ^ 2)) -
      2 * ϑ * T)) ((2 * ϑ - F / m * (x - y)) * T)
    rw [abs_mul, abs_of_nonneg hT0] at this
    linarith
  refine hmain.trans ?_
  have h1 : detuneRem y ε x ≤ CR * ε ^ 2 * Real.exp (-π * |x - y|) := hR1
  have h2 := mul_le_mul_of_nonneg_right hdrift hT0
  have h3 : 40 * (ϑ ^ 2 + ε ^ 2 + (x - y) ^ 2) * T ≤
      40 * ((L / cτ) ^ 2 * (x - y) ^ 2 + ε ^ 2 + (x - y) ^ 2) * T :=
    mul_le_mul_of_nonneg_right (by linarith) hT0
  have hnl' := hnl
  have h4 : 40 * ((L / cτ) ^ 2 * (x - y) ^ 2 + ε ^ 2 + (x - y) ^ 2) * T + 2 * (L3 / cτ) * (x - y) ^ 2 * T ≤
      (40 * (L / cτ) ^ 2 + 40 + 2 * (L3 / cτ)) * ((x - y) ^ 2 + ε ^ 2) * T := by
    have hq : 0 ≤ ε ^ 2 * T := mul_nonneg (sq_nonneg ε) hT0
    have hq2 : 0 ≤ (L3 / cτ) * ε ^ 2 * T := by positivity
    have hq3 : 0 ≤ (L / cτ) ^ 2 * ε ^ 2 * T := by positivity
    nlinarith only [hq, hq2, hq3]
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_drift

/-- **Second-order near pairs on the window, absolute constants (E7.8a)**: for `x ∈ [ξ_* - ρ, ξ_* + 1]`, a site
`χ̃_k ∈ [ξ_*, ξ_* + 1]` with `|x - χ̃_k| ≤ d_1` and `0 < ε'_k ≤ 1/8`:
`|XiDet_k(x) - (τ̂''/τ̂')(χ̃_k)(x - χ̃_k) T_k| ≤ C_R ε'² e^{-π|d|} + C_1 (d² + ε'²) T_k`, `T_k = ε̃²/(D̂² + ε̃²)`.
Constants depend only on the cutoff parameters. -/
theorem xiDet_drift_win (P : UpperParams) : ∃ ρ C1 CR d1 c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < C1 ∧ 0 < CR ∧ 0 < d1 ∧
    d1 ≤ 1 / 10 ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ {k : ℕ} {x : ℝ}, x ∈ Icc (xiStar - ρ) (xiStar + 1) →
      chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 1) → x ≠ chiTilde P.toCutoffParams c (k : ℝ) →
      |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ d1 → 0 < epsPrime P c k → epsPrime P c k ≤ 1 / 8 →
      |XiDet P c k x - deriv (deriv (tauHat P.toCutoffParams c)) (chiTilde P.toCutoffParams c (k : ℝ)) /
          deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) *
          (x - chiTilde P.toCutoffParams c (k : ℝ)) * nearT (epsTil P c k) (dHat P c k x)| ≤
        CR * epsPrime P c k ^ 2 * Real.exp (-π * |x - chiTilde P.toCutoffParams c (k : ℝ)|) +
        C1 * ((x - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2 + epsPrime P c k ^ 2) *
          nearT (epsTil P c k) (dHat P c k x) := by
  have hxs := xiStar_pos
  obtain ⟨ρ0, M, c1, hρ0, hρξ, hM, hc1, hlip⟩ := tauHat_lip P.toCutoffParams
  obtain ⟨ρ2, M2, c2, hρ2, hρ2ξ, hM2, hc2, hlip2⟩ := tauHat_lip2 P.toCutoffParams
  obtain ⟨CR, hCR, hdr⟩ := xiDet_drift
  set ρ := min (min ρ0 ρ2) (xiStar / 2) with hρ
  have hρp : 0 < ρ := lt_min (lt_min hρ0 hρ2) (by positivity)
  set d1 : ℝ := min (1 / 10) (1 / (40 * M)) with hd1
  have hd1p : 0 < d1 := lt_min (by norm_num) (by positivity)
  refine ⟨ρ, 40 * (M / (1 / 4)) ^ 2 + 40 + 2 * (M2 / (1 / 4)), CR, d1, max c1 c2, hρp,
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hρξ, by positivity, hCR, hd1p, min_le_left _ _,
    le_max_of_le_left hc1, fun c hc k x hx hy hxy hd he0 he8 => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hc2' : c2 ≤ c := (le_max_right _ _).trans hc
  have hρ0' : ρ ≤ ρ0 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2' : ρ ≤ ρ2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρh : ρ ≤ xiStar / 2 := min_le_right _ _
  have hI : ∀ z ∈ Icc (xiStar - ρ) (xiStar + 1), z ∈ Icc (xiStar - ρ0) (xiStar + 2) ∧
      z ∈ Icc (xiStar - ρ2) (xiStar + 1) := fun z hz =>
    ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, ⟨by linarith [hz.1], hz.2⟩⟩
  have hy' : chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ) (xiStar + 1) := ⟨by linarith [hy.1], hy.2⟩
  have hdd : |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ 1 / 10 := hd.trans (min_le_left _ _)
  have hMd : M * |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ 1 / 4 / 10 := by
    have h1 : |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ 1 / (40 * M) := hd.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  exact hdr P (by linarith) (a := xiStar - ρ) (b := xiStar + 1) (L := M) (L3 := M2) (cτ := 1 / 4) (by norm_num)
    hM.le hM2.le
    (fun t ht => (hlip c hc1' t (hI t ht).1).1)
    (fun t ht => (hlip2 c hc2' t (hI t ht).2).1)
    (fun t ht s hs => (hlip c hc1' t (hI t ht).1).2.2 s (hI s hs).1)
    (fun t ht s hs => (hlip2 c hc2' t (hI t ht).2).2.2.2 s (hI s hs).2)
    (fun t ht => (hlip c hc1' t (hI t ht).1).2.1) (hx) hy' (by linarith [hx.1]) hy.1 hxy hdd hMd he0 he8

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_drift_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_drift_win

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Second-order near pair (E7.8a).**  With `m = τ̂'(χ̃_k)`, `F = τ̂''`, `T = ε̃²/(D̂² + ε̃²)`, `d = x - χ̃_k`:
`|XiDet_k(x) - (F(χ̃_k)/m) d T| ≤ C_R ε'² e^{-π|d|} + (40 (L/c_τ)² + 40 + 2 L_3/c_τ)(d² + ε'²) T`,
where `τ̂' ≥ c_τ`, `τ̂'` is `L`-Lipschitz, `τ̂''` is `L_3`-Lipschitz on `[a, b]`, `L|d| ≤ c_τ/10`. -/
theorem xiDet_driftOf (D : UpperDatum) : ∃ CR : ℝ, 0 < CR ∧ ∀ (P : UpperParams) {c : ℝ}, 0 < c → ∀ {k : ℕ} {x a b L L3 cτ : ℝ},
    0 < cτ → 0 ≤ L → 0 ≤ L3 → (∀ t ∈ Icc a b, DifferentiableAt ℝ (tauHatOf D.toOuterTipDatum P.toCutoffParams c) t) →
    (∀ t ∈ Icc a b, DifferentiableAt ℝ (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) t) →
    (∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) t - deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) s| ≤
      L * |t - s|) →
    (∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) t -
        deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) s| ≤ L3 * |t - s|) →
    (∀ t ∈ Icc a b, cτ ≤ deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) t) → x ∈ Icc a b →
    chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc a b → xiStar / 2 ≤ x → xiStar ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) →
    x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) → |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ 1 / 10 →
    L * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ cτ / 10 → 0 < epsPrimeOf D P c k → epsPrimeOf D P c k ≤ 1 / 8 →
    |XiDetOf D P c k x - deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) /
        deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) *
        (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) * nearT (epsTilOf D P c k) (dHatOf D P c k x)| ≤
      CR * epsPrimeOf D P c k ^ 2 * Real.exp (-π * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|) +
      (40 * (L / cτ) ^ 2 + 40 + 2 * (L3 / cτ)) *
        ((x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2 + epsPrimeOf D P c k ^ 2) * nearT (epsTilOf D P c k) (dHatOf D P c k x) := by
  obtain ⟨CR, hCR, hR⟩ := detuneRem_bounds
  refine ⟨CR, hCR, fun P c hc k x a b L L3 cτ hcτ hL0 hL30 hdiff hdiff2 hLip hLip3 hder hx hy hxs hys hxy hd hLd
    he0 he8 => ?_⟩
  set y := chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) with hydef
  set ε := epsPrimeOf D P c k with hε
  set m := deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y with hm
  set F := deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) y with hFdef
  have hm0 : cτ ≤ m := hder y hy
  have hmpos : 0 < m := lt_of_lt_of_le hcτ hm0
  have hxpos : 0 < x := by linarith [xiStar_pos]
  have hypos : 0 < y := by linarith [xiStar_pos]
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hlin := lin_approx hL0 (fun t ht => (hdiff t ht).hasDerivAt) hLip hx hy
  have htay := taylor_second hL30 (fun t ht => (hdiff t ht).hasDerivAt) (fun t ht => (hdiff2 t ht).hasDerivAt)
    hLip3 hx hy
  set Dd := dHatOf D P c k x with hDdef
  have hD : Dd = tauHatOf D.toOuterTipDatum P.toCutoffParams c x - tauHatOf D.toOuterTipDatum P.toCutoffParams c y := rfl
  set ϑ : ℝ := Dd / ((x - y) * m) - 1 with hϑdef
  have hDeq : Dd = (x - y) * m * (1 + ϑ) := by
    rw [hϑdef]; field_simp; ring
  have e1 : ϑ = (Dd - m * (x - y)) / ((x - y) * m) := by rw [hϑdef]; field_simp
  have hϑ : |ϑ| ≤ L * |x - y| / cτ := by
    rw [e1, abs_div, abs_mul, abs_of_pos hmpos, div_le_div_iff₀ (by positivity) hcτ]
    have : |Dd - m * (x - y)| ≤ L * (x - y) ^ 2 := by
      have := hlin
      rw [hD]; convert this using 2
    calc |Dd - m * (x - y)| * cτ ≤ L * (x - y) ^ 2 * cτ := by gcongr
      _ = L * |x - y| * (|x - y| * cτ) := by rw [← sq_abs]; ring
      _ ≤ L * |x - y| * (|x - y| * m) := by gcongr
  have hϑ1 : |ϑ| ≤ 1 / 10 := by
    refine hϑ.trans ?_
    rw [div_le_iff₀ hcτ]; linarith
  -- drift coefficient
  have hdrift : |2 * ϑ - F / m * (x - y)| ≤ 2 * (L3 / cτ) * (x - y) ^ 2 := by
    have e2 : 2 * ϑ - F / m * (x - y) = 2 * ((Dd - m * (x - y) - F / 2 * (x - y) ^ 2) / ((x - y) * m)) := by
      rw [e1]; field_simp
    have h3 : |Dd - m * (x - y) - F / 2 * (x - y) ^ 2| ≤ L3 * |x - y| ^ 3 := by
      have := htay
      rw [hD]; convert this using 2
    rw [e2, abs_mul, abs_two, abs_div, abs_mul, abs_of_pos hmpos]
    have hd0 : 0 < |x - y| := abs_pos.2 hxy'
    have h4 : |Dd - m * (x - y) - F / 2 * (x - y) ^ 2| / (|x - y| * m) ≤ L3 * |x - y| ^ 3 / (|x - y| * m) :=
      div_le_div_of_nonneg_right h3 (by positivity)
    have h5 : L3 * |x - y| ^ 3 / (|x - y| * m) ≤ L3 / cτ * (x - y) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : L3 / cτ * (x - y) ^ 2 * (|x - y| * m) = L3 * |x - y| ^ 3 * (m / cτ) := by
        rw [← sq_abs (x - y)]; field_simp
      rw [this]
      have : 1 ≤ m / cτ := by rw [le_div_iff₀ hcτ]; linarith
      nlinarith [mul_nonneg hL30 (pow_nonneg hd0.le 3)]
    linarith
  have hnl := near_log_second (x := x) (y := y) (m := m) (ϑ := ϑ) (ε := ε) hmpos hxy hd he0 he8 hϑ1
  have hεt : epsTilOf D P c k = ε * m := by rw [epsTil_eqOf D P hc k]; ring
  have hA : epsTilOf D P c k ^ 2 / Dd ^ 2 = (ε * m) ^ 2 / ((x - y) * m * (1 + ϑ)) ^ 2 := by
    rw [hεt, hDeq]
  have hT : nearT (epsTilOf D P c k) Dd = nearT (ε * m) ((x - y) * m * (1 + ϑ)) := by rw [hεt, hDeq]
  have hdelta := deltaDetune_eq_add hypos.le hxpos.le hxy he0.le he8
  obtain ⟨hR0, hR1⟩ := hR hxs hys he0.le he8
  have hT0 := nearT_nonneg (epsTilOf D P c k) Dd
  have hX : XiDetOf D P c k x = (Real.log (1 + pairB y ε x) - Real.log (1 + epsTilOf D P c k ^ 2 / Dd ^ 2)) +
      detuneRem y ε x := by
    unfold XiDetOf
    rw [← hDdef, hdelta]; ring
  rw [hA] at hX
  rw [hT] at hT0 ⊢
  set T := nearT (ε * m) ((x - y) * m * (1 + ϑ)) with hTdef
  have hϑsq : ϑ ^ 2 ≤ (L / cτ) ^ 2 * (x - y) ^ 2 := by
    have : |ϑ| ≤ L / cτ * |x - y| := by rw [← mul_div_right_comm]; exact hϑ
    calc ϑ ^ 2 = |ϑ| ^ 2 := (sq_abs ϑ).symm
      _ ≤ (L / cτ * |x - y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by rw [mul_pow, sq_abs]
  have hE0 := hR0
  have hmain : |XiDetOf D P c k x - F / m * (x - y) * T| ≤ detuneRem y ε x +
      (|(Real.log (1 + pairB y ε x) - Real.log (1 + (ε * m) ^ 2 / ((x - y) * m * (1 + ϑ)) ^ 2)) - 2 * ϑ * T| +
        |2 * ϑ - F / m * (x - y)| * T) := by
    have e : XiDetOf D P c k x - F / m * (x - y) * T = detuneRem y ε x +
        (((Real.log (1 + pairB y ε x) - Real.log (1 + (ε * m) ^ 2 / ((x - y) * m * (1 + ϑ)) ^ 2)) - 2 * ϑ * T) +
          (2 * ϑ - F / m * (x - y)) * T) := by rw [hX]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hR0]
    have := abs_add_le (((Real.log (1 + pairB y ε x) - Real.log (1 + (ε * m) ^ 2 / ((x - y) * m * (1 + ϑ)) ^ 2)) -
      2 * ϑ * T)) ((2 * ϑ - F / m * (x - y)) * T)
    rw [abs_mul, abs_of_nonneg hT0] at this
    linarith
  refine hmain.trans ?_
  have h1 : detuneRem y ε x ≤ CR * ε ^ 2 * Real.exp (-π * |x - y|) := hR1
  have h2 := mul_le_mul_of_nonneg_right hdrift hT0
  have h3 : 40 * (ϑ ^ 2 + ε ^ 2 + (x - y) ^ 2) * T ≤
      40 * ((L / cτ) ^ 2 * (x - y) ^ 2 + ε ^ 2 + (x - y) ^ 2) * T :=
    mul_le_mul_of_nonneg_right (by linarith) hT0
  have hnl' := hnl
  have h4 : 40 * ((L / cτ) ^ 2 * (x - y) ^ 2 + ε ^ 2 + (x - y) ^ 2) * T + 2 * (L3 / cτ) * (x - y) ^ 2 * T ≤
      (40 * (L / cτ) ^ 2 + 40 + 2 * (L3 / cτ)) * ((x - y) ^ 2 + ε ^ 2) * T := by
    have hq : 0 ≤ ε ^ 2 * T := mul_nonneg (sq_nonneg ε) hT0
    have hq2 : 0 ≤ (L3 / cτ) * ε ^ 2 * T := by positivity
    have hq3 : 0 ≤ (L / cτ) ^ 2 * ε ^ 2 * T := by positivity
    nlinarith only [hq, hq2, hq3]
  linarith


/-- **Second-order near pairs on the window, absolute constants (E7.8a)**: for `x ∈ [ξ_* - ρ, ξ_* + 1]`, a site
`χ̃_k ∈ [ξ_*, ξ_* + 1]` with `|x - χ̃_k| ≤ d_1` and `0 < ε'_k ≤ 1/8`:
`|XiDet_k(x) - (τ̂''/τ̂')(χ̃_k)(x - χ̃_k) T_k| ≤ C_R ε'² e^{-π|d|} + C_1 (d² + ε'²) T_k`, `T_k = ε̃²/(D̂² + ε̃²)`.
Constants depend only on the cutoff parameters. -/
theorem xiDet_drift_winOf (D : UpperDatum) (P : UpperParams) : ∃ ρ C1 CR d1 c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < C1 ∧ 0 < CR ∧ 0 < d1 ∧
    d1 ≤ 1 / 10 ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ {k : ℕ} {x : ℝ}, x ∈ Icc (xiStar - ρ) (xiStar + 1) →
      chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 1) → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) →
      |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ d1 → 0 < epsPrimeOf D P c k → epsPrimeOf D P c k ≤ 1 / 8 →
      |XiDetOf D P c k x - deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) /
          deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) *
          (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) * nearT (epsTilOf D P c k) (dHatOf D P c k x)| ≤
        CR * epsPrimeOf D P c k ^ 2 * Real.exp (-π * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|) +
        C1 * ((x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2 + epsPrimeOf D P c k ^ 2) *
          nearT (epsTilOf D P c k) (dHatOf D P c k x) := by
  have hxs := xiStar_pos
  obtain ⟨ρ0, M, c1, hρ0, hρξ, hM, hc1, hlip⟩ := tauHat_lipOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨ρ2, M2, c2, hρ2, hρ2ξ, hM2, hc2, hlip2⟩ := tauHat_lip2Of D.toOuterTipDatum P.toCutoffParams
  obtain ⟨CR, hCR, hdr⟩ := xiDet_driftOf D
  set ρ := min (min ρ0 ρ2) (xiStar / 2) with hρ
  have hρp : 0 < ρ := lt_min (lt_min hρ0 hρ2) (by positivity)
  set d1 : ℝ := min (1 / 10) (1 / (40 * M)) with hd1
  have hd1p : 0 < d1 := lt_min (by norm_num) (by positivity)
  refine ⟨ρ, 40 * (M / (1 / 4)) ^ 2 + 40 + 2 * (M2 / (1 / 4)), CR, d1, max c1 c2, hρp,
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hρξ, by positivity, hCR, hd1p, min_le_left _ _,
    le_max_of_le_left hc1, fun c hc k x hx hy hxy hd he0 he8 => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hc2' : c2 ≤ c := (le_max_right _ _).trans hc
  have hρ0' : ρ ≤ ρ0 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2' : ρ ≤ ρ2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρh : ρ ≤ xiStar / 2 := min_le_right _ _
  have hI : ∀ z ∈ Icc (xiStar - ρ) (xiStar + 1), z ∈ Icc (xiStar - ρ0) (xiStar + 2) ∧
      z ∈ Icc (xiStar - ρ2) (xiStar + 1) := fun z hz =>
    ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, ⟨by linarith [hz.1], hz.2⟩⟩
  have hy' : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ) (xiStar + 1) := ⟨by linarith [hy.1], hy.2⟩
  have hdd : |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ 1 / 10 := hd.trans (min_le_left _ _)
  have hMd : M * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ 1 / 4 / 10 := by
    have h1 : |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ 1 / (40 * M) := hd.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  exact hdr P (by linarith) (a := xiStar - ρ) (b := xiStar + 1) (L := M) (L3 := M2) (cτ := 1 / 4) (by norm_num)
    hM.le hM2.le
    (fun t ht => (hlip c hc1' t (hI t ht).1).1)
    (fun t ht => (hlip2 c hc2' t (hI t ht).2).1)
    (fun t ht s hs => (hlip c hc1' t (hI t ht).1).2.2 s (hI s hs).1)
    (fun t ht s hs => (hlip2 c hc2' t (hI t ht).2).2.2.2 s (hI s hs).2)
    (fun t ht => (hlip c hc1' t (hI t ht).1).2.1) (hx) hy' (by linarith [hx.1]) hy.1 hxy hdd hMd he0 he8


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_driftOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_driftOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_drift_winOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_drift_winOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
