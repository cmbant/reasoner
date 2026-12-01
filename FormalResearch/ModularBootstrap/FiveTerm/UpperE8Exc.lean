module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Env

/-!
# FIVE-U package E8, part 10: uniform bound for the tail omitting one node

At the Airy zero `a_n` (`n > f`) the window tail with the `n`-th factor omitted is
`T_n = ∏_{k > f, k ≠ n} ((a_n - u_k)² + ε_k²)/(a_n - a_k)²`, a real number `≥ 0` (`airyProdTailExcept_real_nonneg`).
`airyProdTailExcept_le_unif`: `T_n ≤ C(f, C_H)` for all sites and widths with the `AiryProdTailHypothesis` constant `C_H`
and all `n > f` (the proof of `airyProdTail_norm_le_unif` with the kernel sum evaluated at `a_n + i gap_n/4`:
`gap_k²/|a_n - a_k|² ≤ 2 gap_k²/‖a_n + i gap_n/4 - a_k‖²` for `k ≠ n`).  It gives `Π_n(0) ≤ C (δ_n² + ε_n²)/|a_n - a_1|`.
Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.Upper.Window

open FormalResearch.Special

/-- **Uniform bound for the tail omitting `n`** at the real point `a_n`. -/
lemma airyProdTailExcept_le_unif (f : ℕ) {C_H : ℝ} (hC_H : 0 < C_H) :
    ∃ C > 0, ∀ (uSite epsU : ℕ → ℝ), (∀ k : ℕ, f < k → |uSite k - uWKB k| ≤ C_H * (k : ℝ) ^ (-(4 / 3 : ℝ)) ∧
      |epsU k| ≤ C_H * (k : ℝ) ^ (-(1 / 3 : ℝ))) → ∀ n : ℕ, f < n → ∀ T : ℝ,
      airyProdTailExcept f n uSite epsU (airyZero n : ℂ) = (T : ℂ) → T ≤ C := by
  obtain ⟨K_sum, hK_sum, hsum_lem⟩ := airyGap_kernel_sum (c₀ := 1 / 4) (by norm_num)
  obtain ⟨C_Z, hC_Z, hZ_bd⟩ := deltaWKB_le_exists
  obtain ⟨c₁, _, hc₁, _, hgap⟩ := airyGap_bounds_exists
  set Z₂ : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
  have hZ₂ : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa using this
  have hZ₂_nn : 0 ≤ Z₂ := tsum_nonneg fun _ => by positivity
  set M_H := (C_H + C_Z) / c₁
  set C_eps := C_H / c₁
  have hM0 : 0 ≤ M_H := by positivity
  set B := M_H * (2 * K_sum + Z₂) + (M_H ^ 2 + C_eps ^ 2) * (2 * K_sum)
  refine ⟨Real.exp B, Real.exp_pos _, fun uSite epsU hH_bd n hn T hT => ?_⟩
  have hH : AiryProdTailHypothesis f uSite epsU := ⟨C_H, hC_H, hH_bd⟩
  have hn1 : 1 ≤ n := by omega
  have hne' : ∀ k : ℕ, f < k → k ≠ n → ((airyZero n : ℝ) : ℂ) ≠ (airyZero k : ℂ) := fun k hk hkn h =>
    airyZero_ne_of_ne hn1 (by omega) (Ne.symm hkn) (Complex.ofReal_injective h)
  have hP := hasProd_airyProdTailExcept (n := n) hH hne'
  rw [hT] at hP
  set p : ℕ → ℝ := fun m => if f + 1 + m = n then 1 else
    ((airyZero n - uSite (f + 1 + m)) ^ 2 + epsU (f + 1 + m) ^ 2) / (airyZero n - airyZero (f + 1 + m)) ^ 2 with hp
  have hfun : (fun m : ℕ => if f + 1 + m = n then (1 : ℂ) else
      airyProdFactor uSite epsU (f + 1 + m) ((airyZero n : ℝ) : ℂ)) = fun m => ((p m : ℝ) : ℂ) := by
    funext m
    by_cases hs : f + 1 + m = n
    · simp [hp, hs]
    · simp [hp, hs, airyProdFactor_ofReal]
  rw [hfun] at hP
  have hp0 : ∀ m, 0 ≤ p m := fun m => by
    by_cases hs : f + 1 + m = n
    · simp [hp, hs]
    · simp only [hp, hs, ↓reduceIte]; positivity
  have htend : Tendsto (fun s : Finset ℕ => ∏ b ∈ s, p b) atTop (𝓝 T) := by
    have h1 := (Complex.continuous_re.tendsto _).comp hP
    have e : ∀ s : Finset ℕ, (∏ b ∈ s, ((p b : ℝ) : ℂ)) = ((∏ b ∈ s, p b : ℝ) : ℂ) := fun s => by
      push_cast; rfl
    simp only [Function.comp_def, e, Complex.ofReal_re] at h1
    exact h1
  refine le_of_tendsto htend (Eventually.of_forall fun s => ?_)
  -- the bound for the omitted-index terms
  obtain ⟨hker_sum, hker_le⟩ := hsum_lem ((airyZero n : ℂ) + (airyGap n / 4 : ℝ) * Complex.I) (fun k hk => by
    by_cases hkn : k = n
    · subst hkn
      have : ((airyZero k : ℂ) + (airyGap k / 4 : ℝ) * Complex.I) - (airyZero k : ℂ) =
          ((airyGap k / 4 : ℝ) : ℂ) * Complex.I := by ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by have := airyGap_pos hk; positivity)]
      linarith
    · have hd := gap_disc_disjoint hk hn1 hkn
      have hre : |airyZero n - airyZero k| ≤ ‖((airyZero n : ℂ) + (airyGap n / 4 : ℝ) * Complex.I) - (airyZero k : ℂ)‖ := by
        have := Complex.abs_re_le_norm (((airyZero n : ℂ) + (airyGap n / 4 : ℝ) * Complex.I) - (airyZero k : ℂ))
        simpa [abs_sub_comm] using this
      have hgn := airyGap_pos hn1
      have hgk := airyGap_pos hk
      rw [abs_sub_comm] at hd
      linarith)
  have hker_term : ∀ k : ℕ, 1 ≤ k → k ≠ n →
      airyGap k ^ 2 / |airyZero n - airyZero k| ^ 2 ≤
        2 * (airyGap k ^ 2 / ‖((airyZero n : ℂ) + (airyGap n / 4 : ℝ) * Complex.I) - (airyZero k : ℂ)‖ ^ 2) := by
    intro k hk hkn
    have hd := gap_disc_disjoint hk hn1 hkn
    rw [abs_sub_comm] at hd
    have hgn := airyGap_pos hn1
    have hgk := airyGap_pos hk
    set g := |airyZero n - airyZero k| with hg
    have hg0 : 0 < g := by linarith
    have hnorm : ‖((airyZero n : ℂ) + (airyGap n / 4 : ℝ) * Complex.I) - (airyZero k : ℂ)‖ ^ 2 =
        g ^ 2 + (airyGap n / 4) ^ 2 := by
      have e : ((airyZero n : ℂ) + (airyGap n / 4 : ℝ) * Complex.I) - (airyZero k : ℂ) =
          (((airyZero n - airyZero k : ℝ) : ℂ)) + ((airyGap n / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [e, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
      rw [hg, sq_abs]; ring
    rw [hnorm]
    have hlt : (airyGap n / 4) ^ 2 ≤ g ^ 2 := by
      have : airyGap n / 4 ≤ g := by linarith
      nlinarith only [this, hgn]
    have hD : 0 < g ^ 2 + (airyGap n / 4) ^ 2 := by positivity
    calc airyGap k ^ 2 / g ^ 2 = 2 * (airyGap k ^ 2 / (2 * g ^ 2)) := by field_simp
      _ ≤ 2 * (airyGap k ^ 2 / (g ^ 2 + (airyGap n / 4) ^ 2)) := by
        gcongr; linarith
  -- per-index bound for `|p m - 1|`
  set r : ℕ → ℝ := fun m => airyGap (f + 1 + m) / |airyZero n - airyZero (f + 1 + m)| with hr
  have hterm : ∀ m : ℕ, f + 1 + m ≠ n → |p m - 1| ≤
      M_H * (r m ^ 2 + (1 / ((f + 1 + m : ℕ) : ℝ)) ^ 2) + (M_H ^ 2 + C_eps ^ 2) * r m ^ 2 := by
    intro m hm
    set k := f + 1 + m with hk
    have hk1 : 1 ≤ k := by omega
    have hfk : f < k := by omega
    have hkn : airyZero n ≠ airyZero k := airyZero_ne_of_ne hn1 hk1 (Ne.symm hm)
    have hpm : p m = ((airyZero n - uSite k) ^ 2 + epsU k ^ 2) / (airyZero n - airyZero k) ^ 2 := by
      have hm' : ¬ (f + 1 + m = n) := hm
      simp only [hp, hm', ↓reduceIte]
      rfl
    rw [hpm]
    have hmain := realFactor_sub_one_le (u := airyZero n) (a := airyZero k) (s := uSite k) (e := epsU k) hkn
    refine hmain.trans ?_
    obtain ⟨h_u, h_e⟩ := hH_bd k hfk
    have h_δ := hZ_bd k hk1
    have hgap_k := (hgap k hk1).1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk_rpow : (k : ℝ) ^ (-(4 / 3 : ℝ)) = (k : ℝ) ^ (-(1 / 3 : ℝ)) / k := by
      conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg_one (k : ℝ)]
      rw [← Real.rpow_add hk_pos]; congr 2; norm_num
    have h_diff : |airyZero k - uSite k| ≤ M_H * airyGap k / k := by
      have htri2 : |airyZero k - uSite k| ≤ |airyZero k - uWKB k| + |uSite k - uWKB k| := by
        have : airyZero k - uSite k = (airyZero k - uWKB k) - (uSite k - uWKB k) := by ring
        rw [this]; exact abs_sub _ _
      have h1 : |airyZero k - uSite k| ≤ (C_H + C_Z) * (k : ℝ) ^ (-(4 / 3 : ℝ)) := by
        have : |airyZero k - uWKB k| ≤ C_Z * (k : ℝ) ^ (-(4 / 3 : ℝ)) := h_δ
        linarith
      rw [hk_rpow] at h1
      calc |airyZero k - uSite k| ≤ (C_H + C_Z) * ((k : ℝ) ^ (-(1 / 3 : ℝ)) / k) := h1
        _ = M_H * (c₁ * (k : ℝ) ^ (-(1 / 3 : ℝ))) / k := by dsimp [M_H]; field_simp [hc₁.ne']
        _ ≤ M_H * airyGap k / k := by gcongr
    have h_eps : |epsU k| ≤ C_eps * airyGap k := by
      calc |epsU k| ≤ C_H * (k : ℝ) ^ (-(1 / 3 : ℝ)) := h_e
        _ = C_eps * (c₁ * (k : ℝ) ^ (-(1 / 3 : ℝ))) := by dsimp [C_eps]; field_simp [hc₁.ne']
        _ ≤ C_eps * airyGap k := by gcongr
    have hg0 : 0 < |airyZero n - airyZero k| := abs_pos.mpr (sub_ne_zero.mpr hkn)
    set g := |airyZero n - airyZero k| with hg
    have hrm : r m = airyGap k / g := rfl
    have hgk0 := airyGap_pos hk1
    have t1 : 2 * |airyZero k - uSite k| / g ≤ M_H * (r m ^ 2 + (1 / (k : ℝ)) ^ 2) := by
      have h1 : 2 * |airyZero k - uSite k| / g ≤ 2 * M_H * (r m * (1 / (k : ℝ))) := by
        calc 2 * |airyZero k - uSite k| / g ≤ 2 * (M_H * airyGap k / k) / g := by gcongr
          _ = 2 * M_H * (r m * (1 / (k : ℝ))) := by rw [hrm]; field_simp
      have h2 : 2 * (r m * (1 / (k : ℝ))) ≤ r m ^ 2 + (1 / (k : ℝ)) ^ 2 := by
        nlinarith only [sq_nonneg (r m - 1 / (k : ℝ))]
      calc 2 * |airyZero k - uSite k| / g ≤ 2 * M_H * (r m * (1 / (k : ℝ))) := h1
        _ = M_H * (2 * (r m * (1 / (k : ℝ)))) := by ring
        _ ≤ M_H * (r m ^ 2 + (1 / (k : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left h2 hM0
    have t2 : (|airyZero k - uSite k| ^ 2 + |epsU k| ^ 2) / g ^ 2 ≤ (M_H ^ 2 + C_eps ^ 2) * r m ^ 2 := by
      have hk2 : (M_H * airyGap k / k) ≤ M_H * airyGap k := by
        rw [div_le_iff₀ hk_pos]; nlinarith only [mul_nonneg hM0 hgk0.le, hk_ge1]
      have hs1 := pow_le_pow_left₀ (abs_nonneg _) (h_diff.trans hk2) 2
      have hs2 := pow_le_pow_left₀ (abs_nonneg _) h_eps 2
      calc (|airyZero k - uSite k| ^ 2 + |epsU k| ^ 2) / g ^ 2
          ≤ ((M_H * airyGap k) ^ 2 + (C_eps * airyGap k) ^ 2) / g ^ 2 :=
            div_le_div_of_nonneg_right (add_le_add hs1 hs2) (by positivity)
        _ = (M_H ^ 2 + C_eps ^ 2) * r m ^ 2 := by rw [hrm]; field_simp
    linarith only [t1, t2]
  -- sum of `r_m²` over non-omitted indices
  have hsum_r : ∑ m ∈ s, (if f + 1 + m = n then 0 else r m ^ 2) ≤ 2 * K_sum := by
    have hinj : Set.InjOn (fun m : ℕ => f + m) s := fun a _ b _ h => Nat.add_left_cancel h
    have h1 : ∑ m ∈ s, (if f + 1 + m = n then 0 else r m ^ 2) ≤
        ∑ m ∈ s, 2 * (airyGap (f + m + 1) ^ 2 /
          ‖((airyZero n : ℂ) + (airyGap n / 4 : ℝ) * Complex.I) - (airyZero (f + m + 1) : ℂ)‖ ^ 2) := by
      refine Finset.sum_le_sum fun m _ => ?_
      have hq : f + m + 1 = f + 1 + m := by ring
      rw [hq]
      by_cases hm : f + 1 + m = n
      · simp only [hm, ↓reduceIte]; positivity
      · simp only [hm, ↓reduceIte, hr]
        rw [div_pow]
        exact hker_term (f + 1 + m) (by omega) hm
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    have h2 : ∑ m ∈ s, airyGap (f + m + 1) ^ 2 /
        ‖((airyZero n : ℂ) + (airyGap n / 4 : ℝ) * Complex.I) - (airyZero (f + m + 1) : ℂ)‖ ^ 2 =
        ∑ j ∈ s.image (fun m => f + m), airyGap (j + 1) ^ 2 /
        ‖((airyZero n : ℂ) + (airyGap n / 4 : ℝ) * Complex.I) - (airyZero (j + 1) : ℂ)‖ ^ 2 := by
      rw [Finset.sum_image hinj]
    rw [h2]
    have := (hker_sum.sum_le_tsum (s.image (fun m => f + m)) fun _ _ => by positivity).trans hker_le
    linarith
  have hsum_b : ∑ m ∈ s, (if f + 1 + m = n then 0 else (1 / ((f + 1 + m : ℕ) : ℝ)) ^ 2) ≤ Z₂ := by
    have hinj : Set.InjOn (fun m : ℕ => f + m) s := fun a _ b _ h => Nat.add_left_cancel h
    have h1 : ∑ m ∈ s, (if f + 1 + m = n then 0 else (1 / ((f + 1 + m : ℕ) : ℝ)) ^ 2) ≤
        ∑ m ∈ s, (1 / (((f + m : ℕ) : ℝ) + 1) ^ 2) := by
      refine Finset.sum_le_sum fun m _ => ?_
      by_cases hm : f + 1 + m = n
      · simp only [hm, ↓reduceIte]; positivity
      · simp only [hm, ↓reduceIte]
        refine le_of_eq ?_
        push_cast; rw [one_div_pow]; congr 2; ring
    refine h1.trans ?_
    have h2 : ∑ m ∈ s, (1 / (((f + m : ℕ) : ℝ) + 1) ^ 2) =
        ∑ j ∈ s.image (fun m => f + m), 1 / ((j : ℝ) + 1) ^ 2 := by
      rw [Finset.sum_image hinj]
    rw [h2]
    exact hZ₂.sum_le_tsum _ fun _ _ => by positivity
  have hsum_p : ∑ m ∈ s, |p m - 1| ≤ B := by
    have hle : ∀ m ∈ s, |p m - 1| ≤ M_H * ((if f + 1 + m = n then 0 else r m ^ 2) +
        (if f + 1 + m = n then 0 else (1 / ((f + 1 + m : ℕ) : ℝ)) ^ 2)) +
        (M_H ^ 2 + C_eps ^ 2) * (if f + 1 + m = n then 0 else r m ^ 2) := by
      intro m _
      by_cases hm : f + 1 + m = n
      · simp only [hm, ↓reduceIte, hp]; simp
      · simp only [hm, ↓reduceIte]; exact hterm m hm
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hsum_r hsum_b) hM0
    have h2 := mul_le_mul_of_nonneg_left hsum_r (by positivity : 0 ≤ M_H ^ 2 + C_eps ^ 2)
    simp only [B]
    linarith
  calc ∏ m ∈ s, p m ≤ ∏ m ∈ s, Real.exp (|p m - 1|) :=
        Finset.prod_le_prod₀ (fun m _ => hp0 m) fun m _ => by
          linarith [Real.add_one_le_exp (|p m - 1|), le_abs_self (p m - 1)]
    _ = Real.exp (∑ m ∈ s, |p m - 1|) := (Real.exp_sum s _).symm
    _ ≤ Real.exp B := Real.exp_le_exp.mpr hsum_p

/-- info: 'FormalResearch.ModularBootstrap.Upper.Window.airyProdTailExcept_le_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyProdTailExcept_le_unif

end FormalResearch.ModularBootstrap.Upper.Window
