module

public import FormalResearch.Special.AiryEnergyAsym

/-!
# FIVE-U assembly A4: the Airy function next to a zero, against the sine (point version of the cell amplitude)

`dev_bound`: for `r > 0` with `Ai(-r²) = 0`, `f(s) = Ai(-(r²+s))`, `f₁ = f'(0)`:
`|f(c) - f₁ sin(rc)/r| ≤ L |c|⁴` whenever `|f(s)| ≤ L |s|` for `|s| ≤ |c|`
(variation of constants: `ψ(s) = D'(s) sin(r(c-s))/r + D(s) cos(r(c-s))` has `ψ' = -s f(s) sin(r(c-s))/r`).

Class: proved.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4AiryPt

open FormalResearch.Special

lemma airyAi_cont : Continuous airyAi :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyAi x).continuousAt

lemma airyAi'_cont : Continuous airyAi' :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyAi' x).continuousAt

/-- `f s = Ai(-(r²+s))`, `f' s`. -/
noncomputable def ff (r s : ℝ) : ℝ := airyAi (-(r ^ 2 + s))
noncomputable def ff1 (r s : ℝ) : ℝ := -airyAi' (-(r ^ 2 + s))

lemma ff_deriv (r s : ℝ) : HasDerivAt (ff r) (ff1 r s) s := by
  have h1 : HasDerivAt (fun u : ℝ => -(r ^ 2 + u)) (-1) s := by
    exact ((hasDerivAt_id s).const_add (r ^ 2) |>.neg).congr_deriv (by simp)
  refine ((hasDerivAt_airyAi (-(r ^ 2 + s))).comp s h1).congr_deriv ?_
  simp only [ff1]; ring

lemma ff1_deriv (r s : ℝ) : HasDerivAt (ff1 r) (-(r ^ 2 + s) * ff r s) s := by
  have h1 : HasDerivAt (fun u : ℝ => -(r ^ 2 + u)) (-1) s := by
    exact ((hasDerivAt_id s).const_add (r ^ 2) |>.neg).congr_deriv (by simp)
  refine (((hasDerivAt_airyAi' (-(r ^ 2 + s))).comp s h1).neg).congr_deriv ?_
  simp only [ff]; ring

lemma ff_cont (r : ℝ) : Continuous (ff r) := airyAi_cont.comp (by fun_prop)

/-- The variation-of-constants identity. -/
lemma dev_eq {r : ℝ} (hr : 0 < r) (h0 : ff r 0 = 0) (c : ℝ) :
    ff r c - ff1 r 0 * Real.sin (r * c) / r =
      ∫ s in (0 : ℝ)..c, -(s * ff r s) * (Real.sin (r * (c - s)) / r) := by
  set ψ : ℝ → ℝ := fun s => (ff1 r s - ff1 r 0 * Real.cos (r * s)) * (Real.sin (r * (c - s)) / r) +
    (ff r s - ff1 r 0 * Real.sin (r * s) / r) * Real.cos (r * (c - s)) with hψ
  have hd : ∀ s, HasDerivAt ψ (-(s * ff r s) * (Real.sin (r * (c - s)) / r)) s := by
    intro s
    have hs : HasDerivAt (fun s : ℝ => r * s) r s := by simpa using (hasDerivAt_id s).const_mul r
    have hcs : HasDerivAt (fun s : ℝ => r * (c - s)) (-r) s := by
      simpa using ((hasDerivAt_id s).const_sub c).const_mul r
    have hsin := (Real.hasDerivAt_sin (r * s)).comp s hs
    have hcos := (Real.hasDerivAt_cos (r * s)).comp s hs
    have hsin2 := (Real.hasDerivAt_sin (r * (c - s))).comp s hcs
    have hcos2 := (Real.hasDerivAt_cos (r * (c - s))).comp s hcs
    have A : HasDerivAt (fun s => ff1 r s - ff1 r 0 * Real.cos (r * s))
        (-(r ^ 2 + s) * ff r s - ff1 r 0 * (-Real.sin (r * s) * r)) s :=
      (ff1_deriv r s).sub (hcos.const_mul _)
    have B : HasDerivAt (fun s => Real.sin (r * (c - s)) / r) (Real.cos (r * (c - s)) * (-r) / r) s :=
      hsin2.div_const r
    have C : HasDerivAt (fun s => ff r s - ff1 r 0 * Real.sin (r * s) / r)
        (ff1 r s - ff1 r 0 * (Real.cos (r * s) * r) / r) s :=
      (ff_deriv r s).sub ((hsin.const_mul _).div_const r)
    have D := (A.mul B).add (C.mul hcos2)
    refine D.congr_deriv ?_
    simp only [Function.comp]
    field_simp
    ring
  have hint : IntervalIntegrable (fun s : ℝ => -(s * ff r s) * (Real.sin (r * (c - s)) / r)) volume 0 c := by
    refine Continuous.intervalIntegrable ?_ _ _
    have := ff_cont r
    fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hint
  rw [this]
  simp [hψ, h0]

lemma dev_bound {r L c : ℝ} (hr : 0 < r) (hL0 : 0 ≤ L) (h0 : ff r 0 = 0)
    (hL : ∀ s, |s| ≤ |c| → |ff r s| ≤ L * |s|) :
    |ff r c - ff1 r 0 * Real.sin (r * c) / r| ≤ L * |c| ^ 4 := by
  rw [dev_eq hr h0 c]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := c)
    (f := fun s : ℝ => -(s * ff r s) * (Real.sin (r * (c - s)) / r)) (C := L * |c| ^ 3) ?_
  · calc _ ≤ L * |c| ^ 3 * |c - 0| := by simpa using this
      _ = L * |c| ^ 4 := by rw [sub_zero]; ring
  · intro s hs
    have hsc : |s| ≤ |c| ∧ |c - s| ≤ |c| := by
      rcases Set.mem_uIoc.1 hs with hs | hs
      · rw [abs_of_nonneg (by linarith [hs.1, hs.2] : (0:ℝ) ≤ s), abs_of_nonneg (by linarith [hs.1, hs.2] : (0:ℝ) ≤ c),
          abs_of_nonneg (by linarith [hs.1, hs.2] : (0:ℝ) ≤ c - s)]
        constructor <;> linarith [hs.1, hs.2]
      · rw [abs_of_nonpos (by linarith [hs.1, hs.2] : s ≤ 0), abs_of_nonpos (by linarith [hs.1, hs.2] : c ≤ 0),
          abs_of_nonpos (by linarith [hs.1, hs.2] : c - s ≤ 0)]
        constructor <;> linarith [hs.1, hs.2]
    have hf := hL s hsc.1
    have hsin : |Real.sin (r * (c - s))| ≤ r * |c - s| := by
      have := Real.abs_sin_le_abs (x := r * (c - s))
      rwa [abs_mul, abs_of_pos hr] at this
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_div, abs_of_pos hr]
    have h1 : |ff r s| * (|Real.sin (r * (c - s))| / r) ≤ L * |s| * |c - s| := by
      have : |Real.sin (r * (c - s))| / r ≤ |c - s| := by
        rw [div_le_iff₀ hr]; linarith
      exact mul_le_mul hf this (by positivity) (by positivity)
    calc |s| * |ff r s| * (|Real.sin (r * (c - s))| / r) = |s| * (|ff r s| * (|Real.sin (r * (c - s))| / r)) := by ring
      _ ≤ |s| * (L * |s| * |c - s|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |c| * (L * |c| * |c|) := by
          have a1 := hsc.1; have a2 := hsc.2
          have : L * |s| * |c - s| ≤ L * |c| * |c| := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left a1 hL0) a2 (abs_nonneg _) (by positivity)
          exact mul_le_mul a1 this (by positivity) (abs_nonneg _)
      _ = L * |c| ^ 3 := by ring


lemma sin_lb {x : ℝ} (hx : |x| ≤ 2) : |x| / 5 ≤ |Real.sin x| := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 2 → y / 5 ≤ Real.sin y := by
    intro y hy0 hy2
    by_cases h : y ≤ π / 2
    · have := Real.mul_le_sin hy0 h
      have h2 : y / 5 ≤ 2 / π * y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    · push Not at h
      have h1 : 0 ≤ π - y := by linarith
      have h2 : π - y ≤ π / 2 := by linarith
      have := Real.mul_le_sin h1 h2
      rw [Real.sin_pi_sub] at this
      have h3 : y / 5 ≤ 2 / π * (π - y) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      linarith
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    rw [abs_of_nonneg (by linarith [key x h hx, show 0 ≤ x / 5 by positivity])]
    exact key x h hx
  · have hx' : -x ≤ 2 := by rwa [abs_of_nonpos h] at hx
    have := key (-x) (by linarith) hx'
    rw [Real.sin_neg] at this
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith [show 0 ≤ -x / 5 by linarith])]
    linarith

lemma env_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ℝ, 1 ≤ v → airyAi' (-v) ^ 2 ≤ K * √v := by
  obtain ⟨C, hC, h⟩ := airy_energy_asymptotic
  refine ⟨(1 + C + C ^ 2 / (2 * π)) / π, by positivity, fun v hv => ?_⟩
  have hpi := Real.pi_pos
  have h1 := h v hv
  have hv0 : 0 < v := by linarith
  have e1 : v ^ (-(3 / 4) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv (by norm_num)
  have e2 : v ^ (-(5 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv (by norm_num)
  have e1' : 0 ≤ v ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hv0.le _
  have hs1 : 1 ≤ √v := by rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hv
  have h2 : C * (v ^ (-(3 / 4) : ℝ) * |airyAi (-v)| + v ^ (-(5 / 2) : ℝ)) ≤ C * (|airyAi (-v)| + 1) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    have := mul_le_mul_of_nonneg_right e1 (abs_nonneg (airyAi (-v)))
    linarith
  have h3 : C * |airyAi (-v)| ≤ π * v / 2 * airyAi (-v) ^ 2 + C ^ 2 / (2 * π) := by
    have : 0 ≤ (Real.sqrt (π * v) * |airyAi (-v)| - C / Real.sqrt (π * v)) ^ 2 := sq_nonneg _
    have hq : 0 < π * v := by positivity
    have hsq := Real.sq_sqrt hq.le
    have hpos : 0 < Real.sqrt (π * v) := Real.sqrt_pos.2 hq
    have e : (Real.sqrt (π * v) * |airyAi (-v)| - C / Real.sqrt (π * v)) ^ 2 =
        π * v * airyAi (-v) ^ 2 - 2 * C * |airyAi (-v)| + C ^ 2 / (π * v) := by
      field_simp
      rw [hsq]; ring_nf; rw [sq_abs]
    have h4 : C ^ 2 / (π * v) ≤ C ^ 2 / π := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) hpi
      nlinarith
    have : C ^ 2 / (2 * π) = C ^ 2 / π / 2 := by ring
    linarith
  have h5 := (abs_le.1 h1).2
  have hAA : 0 ≤ π * v * airyAi (-v) ^ 2 := by positivity
  have h6 : π * airyAi' (-v) ^ 2 ≤ (1 + C + C ^ 2 / (2 * π)) * √v := by
    nlinarith [mul_le_mul_of_nonneg_left hs1 (show 0 ≤ C by linarith),
      mul_le_mul_of_nonneg_left hs1 (show 0 ≤ C ^ 2 / (2 * π) by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hpi]
  linarith


lemma ff_lip {r h K M : ℝ} (hr : 2 ≤ r) (h0 : ff r 0 = 0) (hh : |h| ≤ 1) (hK0 : 0 ≤ K)
    (hK : ∀ v : ℝ, 1 ≤ v → airyAi' (-v) ^ 2 ≤ K * √v) (hM : M = airyAi' (-r ^ 2)) (hMr : r ≤ 2 * π * M ^ 2) :
    ∀ s, |s| ≤ |h| → |ff r s| ≤ √(4 * π * K) * |M| * |s| := by
  intro s hs
  have hpi := Real.pi_pos
  have hbd : ∀ u ∈ Icc (-|h|) |h|, ‖ff1 r u‖ ≤ √(4 * π * K) * |M| := by
    intro u hu
    have hu1 : |u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2, abs_le.1 hh, neg_abs_le h, le_abs_self h]
    have hu2 := abs_le.1 hu1
    have hv : 1 ≤ r ^ 2 + u := by nlinarith
    have h1 := hK _ hv
    have hsq : √(r ^ 2 + u) ≤ 2 * r := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h2 : ff1 r u ^ 2 ≤ 4 * π * K * M ^ 2 := by
      have : ff1 r u ^ 2 = airyAi' (-(r ^ 2 + u)) ^ 2 := by simp [ff1]
      rw [this]
      calc _ ≤ K * √(r ^ 2 + u) := h1
        _ ≤ K * (2 * r) := mul_le_mul_of_nonneg_left hsq hK0
        _ ≤ K * (4 * π * M ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hK0
        _ = _ := by ring
    rw [Real.norm_eq_abs]
    refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 ?_
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    linarith
  have hconv : Convex ℝ (Icc (-|h|) |h|) := convex_Icc _ _
  have h00 : (0 : ℝ) ∈ Icc (-|h|) |h| := ⟨by linarith [abs_nonneg h], abs_nonneg h⟩
  have hs' : s ∈ Icc (-|h|) |h| := abs_le.1 hs
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ff r) (f' := ff1 r)
    (fun x _ => (ff_deriv r x).hasDerivWithinAt) hbd hconv h00 hs'
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
  exact this


lemma sin_cmp {x y β : ℝ} (hβ : 0 ≤ β) (h : |y - x| ≤ β * |Real.sin x|) :
    (1 - 2 * β) * Real.sin y ^ 2 ≤ Real.sin x ^ 2 := by
  have h1 : |Real.sin y| ≤ (1 + β) * |Real.sin x| := by
    have := Real.abs_sin_sub_sin_le y x
    have h2 : |Real.sin y| ≤ |Real.sin x| + |Real.sin y - Real.sin x| := by
      have := abs_add_le (Real.sin x) (Real.sin y - Real.sin x)
      simpa using this
    linarith
  have h3 : Real.sin y ^ 2 ≤ ((1 + β) * |Real.sin x|) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h1 |> fun _ => by
      rw [← sq_abs (Real.sin y)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [mul_pow, sq_abs] at h3
  have hs : 0 ≤ Real.sin x ^ 2 := sq_nonneg _
  by_cases hb : 1 - 2 * β ≤ 0
  · nlinarith [sq_nonneg (Real.sin y)]
  · push Not at hb
    have := mul_le_mul_of_nonneg_left h3 hb.le
    nlinarith [mul_nonneg (mul_nonneg hβ hβ) hs, mul_nonneg (mul_nonneg (mul_nonneg hβ hβ) hβ) hs]

lemma prod4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hc1 : c ≤ 1) (hd1 : d ≤ 1) : 1 - (a + b + c + d) ≤ (1 - a) * (1 - c) * (1 - b) * (1 - d) := by
  have h1 : 1 - (a + c) ≤ (1 - a) * (1 - c) := by nlinarith
  have h2 : 1 - (a + c + b) ≤ (1 - a) * (1 - c) * (1 - b) := by
    have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 - b)
    nlinarith
  have := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 1 - d)
  nlinarith

lemma rpow_five_half (r : ℝ) (hr : 0 < r) : (r ^ 2) ^ (-(5 / 2) : ℝ) = 1 / r ^ 5 := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  have : ((2 : ℕ) : ℝ) * -(5 / 2 : ℝ) = -((5 : ℕ) : ℝ) := by push_cast; ring
  rw [this, Real.rpow_neg hr.le, Real.rpow_natCast, one_div]


lemma ff_zero {r : ℝ} (hz : airyAi (-r ^ 2) = 0) : ff r 0 = 0 := by
  show airyAi (-(r ^ 2 + 0)) = 0
  rw [add_zero]; exact hz

/-- Step I: from the deviation bound to `f² ≥ ζ² (1 - a)`. -/
lemma stepI {f M r h Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hr0 : 0 < r) (hrh : |h| * r ≤ 2)
    (hdev : |f - -M * Real.sin (r * h) / r| ≤ Λ * |M| * |h| ^ 4) :
    M ^ 2 / r ^ 2 * Real.sin (r * h) ^ 2 * (1 - 40 * Λ * (|h| / r ^ 2)) ≤ f ^ 2 := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hrh' : |r * h| ≤ 2 := by rw [abs_mul, abs_of_pos hr0]; linarith
  have hsin := sin_lb hrh'
  rw [abs_mul, abs_of_pos hr0] at hsin
  set ζ : ℝ := -M * Real.sin (r * h) / r with hζ
  have hζabs : |ζ| = |M| * |Real.sin (r * h)| / r := by
    rw [hζ, abs_div, abs_mul, abs_neg, abs_of_pos hr0]
  have hζ2 : ζ ^ 2 = M ^ 2 / r ^ 2 * Real.sin (r * h) ^ 2 := by rw [hζ]; field_simp
  set a : ℝ := 40 * Λ * (|h| / r ^ 2) with ha
  set δ : ℝ := Λ * |M| * |h| ^ 4 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hfζ : |ζ| - δ ≤ |f| := by
    have := abs_sub_abs_le_abs_sub ζ f
    rw [abs_sub_comm] at this
    linarith
  have h4 : 2 * δ ≤ a * |ζ| := by
    have hh2 : |h| ^ 2 ≤ 4 / r ^ 2 := by
      rw [le_div_iff₀ hr2]
      have := pow_le_pow_left₀ (mul_nonneg (abs_nonneg h) hr0.le) hrh 2
      nlinarith
    have h5 : |h| / 5 ≤ |Real.sin (r * h)| / r := by rw [le_div_iff₀ hr0]; linarith
    have : 8 * Λ * |M| * |h| ^ 2 / r ^ 2 ≤ a * |ζ| := by
      rw [ha, hζabs]
      calc 8 * Λ * |M| * |h| ^ 2 / r ^ 2 = 40 * Λ * (|h| / r ^ 2) * (|M| * (|h| / 5)) := by ring
        _ ≤ 40 * Λ * (|h| / r ^ 2) * (|M| * (|Real.sin (r * h)| / r)) := by gcongr
        _ = _ := by ring
    calc 2 * δ = 2 * Λ * |M| * |h| ^ 2 * |h| ^ 2 := by rw [hδ]; ring
      _ ≤ 2 * Λ * |M| * |h| ^ 2 * (4 / r ^ 2) := by gcongr
      _ = 8 * Λ * |M| * |h| ^ 2 / r ^ 2 := by ring
      _ ≤ _ := this
  have h6 : |ζ| ^ 2 - 2 * |ζ| * δ ≤ |f| ^ 2 := by
    by_cases hz' : 0 ≤ |ζ| - δ
    · nlinarith [mul_self_le_mul_self hz' hfζ, abs_nonneg ζ]
    · push Not at hz'
      nlinarith [abs_nonneg ζ, sq_nonneg |f|]
  rw [sq_abs, sq_abs] at h6
  rw [← hζ2]
  have h7 := mul_le_mul_of_nonneg_left h4 (abs_nonneg ζ)
  have h8 : |ζ| * (a * |ζ|) = a * ζ ^ 2 := by
    have := abs_mul_abs_self ζ
    calc |ζ| * (a * |ζ|) = a * (|ζ| * |ζ|) := by ring
      _ = a * ζ ^ 2 := by rw [this]; ring
  have h9 : |ζ| * (2 * δ) = 2 * |ζ| * δ := by ring
  nlinarith [h7, h8, h9]


lemma stepII {r h M Ce : ℝ} (hr0 : 0 < r) (hCe : 0 ≤ Ce) (hrh : |h| * r ≤ 2)
    (hen : |π * M ^ 2 - r| ≤ Ce / r ^ 5) :
    (1 - 10 * Ce / r ^ 6) * Real.sin (π * h * M ^ 2) ^ 2 ≤ Real.sin (r * h) ^ 2 := by
  have hrh' : |r * h| ≤ 2 := by rw [abs_mul, abs_of_pos hr0]; linarith
  have hsin := sin_lb hrh'
  rw [abs_mul, abs_of_pos hr0] at hsin
  have hr5 : 0 < r ^ 5 := by positivity
  have hr6 : 0 < r ^ 6 := by positivity
  have := sin_cmp (x := r * h) (y := π * h * M ^ 2) (β := 5 * Ce / r ^ 6) (by positivity) (by
    have e : π * h * M ^ 2 - r * h = h * (π * M ^ 2 - r) := by ring
    rw [e, abs_mul]
    calc |h| * |π * M ^ 2 - r| ≤ |h| * (Ce / r ^ 5) := mul_le_mul_of_nonneg_left hen (abs_nonneg _)
      _ = 5 * Ce / r ^ 6 * (r * |h| / 5) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsin (by positivity))
  have e2 : 2 * (5 * Ce / r ^ 6) = 10 * Ce / r ^ 6 := by ring
  rwa [e2] at this

lemma stepIII {r M Ce : ℝ} (hr0 : 0 < r) (hlow : r - Ce / r ^ 5 ≤ π * M ^ 2) :
    (1 - Ce / r ^ 6) / (π * r) ≤ M ^ 2 / r ^ 2 := by
  have hpi := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : Ce / r ^ 6 * r = Ce / r ^ 5 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ r)]

lemma stepIV {r h : ℝ} (hr0 : 0 < r) (hh : |h| < r ^ 2) :
    (1 - |h| / r ^ 2) / (π * √(r ^ 2 + h)) ≤ 1 / (π * r) := by
  have hpi := Real.pi_pos
  have h1 : r - |h| / r ≤ √(r ^ 2 + h) := by
    have hq : 0 ≤ r - |h| / r := by
      rw [sub_nonneg, div_le_iff₀ hr0]; nlinarith
    apply Real.le_sqrt_of_sq_le
    have : |h| ^ 2 / r ^ 2 ≤ |h| := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg h]
    have e : (r - |h| / r) ^ 2 = r ^ 2 - 2 * |h| + |h| ^ 2 / r ^ 2 := by field_simp; ring
    nlinarith [neg_abs_le h]
  have hq : 0 < √(r ^ 2 + h) := by
    refine Real.sqrt_pos.2 ?_
    linarith [neg_abs_le h]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 - |h| / r ^ 2) * r = r - |h| / r := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 hpi.le]


set_option maxHeartbeats 1000000 in
/-- **The Airy function next to a zero, against the sine.**  With `t₀ = r²` a zero of `Ai(-·)`, `M = Ai'(-r²)` and
`|h| r ≤ 2`: `(1 - C(r⁻⁶ + |h|/r²)) sin²(π h M²)/(π √(r²+h)) ≤ Ai(-(r²+h))²`.  Class: proved. -/
theorem airy_pt_lower : ∃ C : ℝ, 0 ≤ C ∧ ∀ r h : ℝ, 2 ≤ r → airyAi (-r ^ 2) = 0 → |h| * r ≤ 2 →
    (1 - C * (1 / r ^ 6 + |h| / r ^ 2)) *
      (Real.sin (π * h * airyAi' (-r ^ 2) ^ 2) ^ 2 / (π * √(r ^ 2 + h))) ≤ airyAi (-(r ^ 2 + h)) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := env_bound
  obtain ⟨Ce, hCe, hen⟩ := airy_energy_asymptotic
  have hpi := Real.pi_pos
  refine ⟨max (40 * √(4 * π * K) + 1) (11 * Ce), by positivity, fun r h hr hz hhr => ?_⟩
  set Λ : ℝ := √(4 * π * K) with hΛ
  have hΛ0 : 0 ≤ Λ := Real.sqrt_nonneg _
  set C : ℝ := max (40 * Λ + 1) (11 * Ce) with hC
  have hC1 : 40 * Λ + 1 ≤ C := le_max_left _ _
  have hC2 : 11 * Ce ≤ C := le_max_right _ _
  have hr0 : 0 < r := by linarith
  have hr6 : 0 < r ^ 6 := by positivity
  have hr2 : 0 < r ^ 2 := by positivity
  set M : ℝ := airyAi' (-r ^ 2) with hM
  set S2 : ℝ := Real.sin (π * h * M ^ 2) ^ 2 with hS2
  by_cases hE : 1 ≤ C * (1 / r ^ 6 + |h| / r ^ 2)
  · have hq : 0 ≤ S2 / (π * √(r ^ 2 + h)) := div_nonneg (sq_nonneg _) (by positivity)
    have : (1 - C * (1 / r ^ 6 + |h| / r ^ 2)) * (S2 / (π * √(r ^ 2 + h))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hq
    linarith [sq_nonneg (airyAi (-(r ^ 2 + h)))]
  push Not at hE
  have hA1 : 0 ≤ C * (1 / r ^ 6) := by positivity
  have hA2 : 0 ≤ C * (|h| / r ^ 2) := by positivity
  have hE1 : C * (1 / r ^ 6) < 1 := by nlinarith
  have hE2 : C * (|h| / r ^ 2) < 1 := by nlinarith
  have hh1 : |h| ≤ 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith [abs_nonneg h]
  have hhr2 : |h| < r ^ 2 := by
    have : |h| / r ^ 2 < 1 := by
      have h0 : |h| / r ^ 2 ≤ C * (|h| / r ^ 2) := by
        have : 1 ≤ C := by linarith
        nlinarith [div_nonneg (abs_nonneg h) hr2.le]
      linarith
    rwa [div_lt_one hr2] at this
  have hP : 0 < π * √(r ^ 2 + h) := mul_pos hpi (Real.sqrt_pos.2 (by linarith [neg_abs_le h]))
  have hen' := hen (r ^ 2) (by nlinarith)
  rw [hz] at hen'
  have hrt : √(r ^ 2) = r := Real.sqrt_sq hr0.le
  have hen2 : |π * M ^ 2 - r| ≤ Ce / r ^ 5 := by
    have := hen'
    rw [hrt, rpow_five_half r hr0] at this
    have e : π * (airyAi' (-r ^ 2) ^ 2 + r ^ 2 * 0 ^ 2) = π * M ^ 2 := by simp [hM]
    rw [e] at this
    calc _ ≤ _ := this
      _ = Ce / r ^ 5 := by ring
  have hc6 : Ce / r ^ 6 < 1 := by
    have : 11 * Ce / r ^ 6 < 1 := by
      calc 11 * Ce / r ^ 6 ≤ C / r ^ 6 := div_le_div_of_nonneg_right hC2 hr6.le
        _ = C * (1 / r ^ 6) := by ring
        _ < 1 := hE1
    have h11 : Ce / r ^ 6 ≤ 11 * Ce / r ^ 6 := div_le_div_of_nonneg_right (by linarith) hr6.le
    linarith
  have hc5 : Ce / r ^ 5 ≤ r / 11 := by
    have : 11 * Ce / r ^ 6 < 1 := by
      calc 11 * Ce / r ^ 6 ≤ C / r ^ 6 := div_le_div_of_nonneg_right hC2 hr6.le
        _ = C * (1 / r ^ 6) := by ring
        _ < 1 := hE1
    rw [div_lt_one hr6] at this
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_pos hr0 5]
  have hMlow : r - Ce / r ^ 5 ≤ π * M ^ 2 := by linarith [(abs_le.1 hen2).1]
  have hMr : r ≤ 2 * π * M ^ 2 := by linarith
  -- the deviation bound
  have hlip := ff_lip (r := r) (h := h) (K := K) (M := M) hr (ff_zero hz) hh1 hK0 hK hM hMr
  have hdev := dev_bound (r := r) (L := Λ * |M|) (c := h) hr0 (by positivity) (ff_zero hz)
    (fun s hs => hlip s hs)
  have hf1 : ff1 r 0 = -M := by simp [ff1, hM]
  rw [hf1] at hdev
  have hI := stepI (f := airyAi (-(r ^ 2 + h))) (M := M) (r := r) (h := h) (Λ := Λ) hΛ0 hr0 hhr hdev
  have hII := stepII (r := r) (h := h) (M := M) (Ce := Ce) hr0 hCe.le hhr hen2
  have hIII := stepIII (r := r) (M := M) (Ce := Ce) hr0 hMlow
  have hIV := stepIV (r := r) (h := h) hr0 hhr2
  set P : ℝ := π * √(r ^ 2 + h) with hPdef
  set q : ℝ := S2 / P with hq
  have hq0 : 0 ≤ q := div_nonneg (sq_nonneg _) hP.le
  set a : ℝ := 40 * Λ * (|h| / r ^ 2) with ha
  set b : ℝ := 10 * Ce / r ^ 6 with hb
  set c' : ℝ := Ce / r ^ 6 with hc'
  set d : ℝ := |h| / r ^ 2 with hd
  have hd0 : 0 ≤ d := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hc0 : 0 ≤ c' := by positivity
  have hsum : a + b + c' + d ≤ C * (1 / r ^ 6 + |h| / r ^ 2) := by
    have e1 : a + d = (40 * Λ + 1) * (|h| / r ^ 2) := by rw [ha, hd]; ring
    have e2 : b + c' = 11 * Ce * (1 / r ^ 6) := by rw [hb, hc']; ring
    have h3 : (40 * Λ + 1) * (|h| / r ^ 2) ≤ C * (|h| / r ^ 2) :=
      mul_le_mul_of_nonneg_right hC1 (by positivity)
    have h4 : 11 * Ce * (1 / r ^ 6) ≤ C * (1 / r ^ 6) := mul_le_mul_of_nonneg_right hC2 (by positivity)
    nlinarith
  have hall : a + b + c' + d < 1 := lt_of_le_of_lt hsum hE
  have hp4 := prod4 (a := a) (b := b) (c := c') (d := d) ha0 hb0 hc0 hd0 (by linarith) (by linarith)
    (by linarith) (by linarith)
  -- chain
  set Z : ℝ := M ^ 2 / r ^ 2 * Real.sin (r * h) ^ 2 with hZ
  have hs2 : 0 ≤ Real.sin (r * h) ^ 2 := sq_nonneg _
  have hZ1 : (1 - c') / (π * r) * (S2 * (1 - b)) ≤ Z := by
    have h1 : (1 - c') / (π * r) * Real.sin (r * h) ^ 2 ≤ Z :=
      mul_le_mul_of_nonneg_right hIII hs2
    have h2 : S2 * (1 - b) ≤ Real.sin (r * h) ^ 2 := by rw [mul_comm]; exact hII
    have h3 : 0 ≤ (1 - c') / (π * r) := div_nonneg (by linarith) (by positivity)
    calc _ ≤ (1 - c') / (π * r) * Real.sin (r * h) ^ 2 := mul_le_mul_of_nonneg_left h2 h3
      _ ≤ Z := h1
  have hZ2 : (1 - c') * (1 - d) * (1 - b) * q ≤ Z := by
    have h1 : (1 - d) / P ≤ 1 / (π * r) := hIV
    have h3 : 0 ≤ S2 * (1 - b) := mul_nonneg (sq_nonneg _) (by linarith)
    have h4 : 0 ≤ 1 - c' := by linarith
    have : (1 - c') * ((1 - d) / P) * (S2 * (1 - b)) ≤ (1 - c') / (π * r) * (S2 * (1 - b)) := by
      apply mul_le_mul_of_nonneg_right _ h3
      calc (1 - c') * ((1 - d) / P) ≤ (1 - c') * (1 / (π * r)) := mul_le_mul_of_nonneg_left h1 h4
        _ = _ := by ring
    calc (1 - c') * (1 - d) * (1 - b) * q = (1 - c') * ((1 - d) / P) * (S2 * (1 - b)) := by
          rw [hq]; ring
      _ ≤ _ := this
      _ ≤ Z := hZ1
  have hfin : (1 - a) * ((1 - c') * (1 - d) * (1 - b) * q) ≤ airyAi (-(r ^ 2 + h)) ^ 2 := by
    calc _ ≤ (1 - a) * Z := mul_le_mul_of_nonneg_left hZ2 (by linarith)
      _ = Z * (1 - a) := by ring
      _ ≤ _ := hI
  have hprod : (1 - (a + b + c' + d)) * q ≤ (1 - a) * ((1 - c') * (1 - d) * (1 - b) * q) := by
    have := mul_le_mul_of_nonneg_right hp4 hq0
    nlinarith
  have hE' : (1 - C * (1 / r ^ 6 + |h| / r ^ 2)) * q ≤ (1 - (a + b + c' + d)) * q :=
    mul_le_mul_of_nonneg_right (by linarith) hq0
  exact hE'.trans (hprod.trans hfin)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4AiryPt.airy_pt_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_pt_lower

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4AiryPt
