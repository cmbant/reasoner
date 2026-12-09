module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWTAlg

/-!
# Paper J, Phase II (WP4): weighted transport — uniqueness of bounded solutions on `α ≥ 0`

Source: Paper J `app_smooth.tex` Section `sec:smo-wt` (`thm:smo-WT2` (1)).

Proves `wt_unique_pos`: for `λ ≥ 1`, `0 ≤ α`, `4 α ≤ R₀²`, any two continuous solutions `b₁, b₂`
of `(x² - α) b' + λ x b = g - cᵢ` on `[-R₀, R₀]` have `c₁ = c₂` and `b₁ = b₂`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory

/-- **Uniqueness on `α ≥ 0`** (`thm:smo-WT2` (1)): if `b₁, b₂` are continuous on `Icc (-R0) R0`
(`R0 > 0`, `0 ≤ α`, `4 α ≤ R0^2`) and solve `(x^2 - α) b' + λ x b = g - c_i` on `Ioo (-R0) R0`,
then `c₁ = c₂` and `b₁ = b₂` on `Icc (-R0) R0`. -/
theorem wt_unique_pos {lam R0 α c₁ c₂ : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) (hα : 0 ≤ α)
    (h4α : 4 * α ≤ R0 ^ 2) {g b₁ b₂ : ℝ → ℝ}
    (hb₁_cont : ContinuousOn b₁ (Icc (-R0) R0)) (hb₂_cont : ContinuousOn b₂ (Icc (-R0) R0))
    (hb₁_ode : ∀ x ∈ Ioo (-R0) R0, x ^ 2 ≠ α →
      HasDerivAt b₁ ((g x - c₁ - lam * x * b₁ x) / (x ^ 2 - α)) x)
    (hb₂_ode : ∀ x ∈ Ioo (-R0) R0, x ^ 2 ≠ α →
      HasDerivAt b₂ ((g x - c₂ - lam * x * b₂ x) / (x ^ 2 - α)) x) :
    c₁ = c₂ ∧ ∀ x ∈ Icc (-R0) R0, b₁ x = b₂ x := by
  set d : ℝ → ℝ := fun x => b₁ x - b₂ x
  set dc : ℝ := c₂ - c₁
  have hd_cont : ContinuousOn d (Icc (-R0) R0) := hb₁_cont.sub hb₂_cont
  have hd_ode : ∀ x ∈ Ioo (-R0) R0, x ^ 2 ≠ α →
      HasDerivAt d ((dc - lam * x * d x) / (x ^ 2 - α)) x := fun x hx hne => by
    have h := (hb₁_ode x hx hne).sub (hb₂_ode x hx hne)
    refine h.congr_deriv ?_; dsimp only [d, dc]; ring
  have hdc : dc = 0 := by
    rcases eq_or_lt_of_le hα with rfl | hαpos
    · by_contra hne
      have hderiv_pos : ∀ x ∈ Ioo (0 : ℝ) R0,
          HasDerivAt (fun y => y ^ lam * d y) (dc * x ^ (lam - 2)) x := by
        intro x hx
        have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.1.ne'
        have h1 : HasDerivAt (fun y => y ^ lam) (lam * x ^ (lam - 1)) x :=
          (HasDerivAt.rpow_const (p := lam) (hasDerivAt_id x) (Or.inl hx.1.ne')).congr_deriv (by simp only [id]; ring)
        have h2 := hd_ode x ⟨by linarith only [hx.1, hR0], hx.2⟩ hx2
        refine (h1.mul h2).congr_deriv ?_
        have hp1 : x ^ lam / x ^ 2 = x ^ (lam - 2) := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_sub hx.1]; norm_num
        have hp2 : x ^ (lam - 1) = x ^ lam / x := by
          rw [Real.rpow_sub_one hx.1.ne', div_eq_mul_inv]
        rw [hp2]; field_simp [hx.1.ne']
        rw [← hp1]; field_simp [hx.1.ne']; ring
      obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
      have hbd : ∀ x ∈ Icc (0 : ℝ) R0, |d x| ≤ max Md 0 := fun x hx => by
        have h : |d x| ≤ Md := by simpa [Real.norm_eq_abs] using hMd x ⟨by linarith only [hx.1, hR0], hx.2⟩
        exact h.trans (le_max_left _ _)
      set x1 := R0 / 2 with hx1_def
      have hx1 : 0 < x1 := half_pos hR0
      have hint_eq : ∀ t ∈ Ioo (0 : ℝ) x1,
          x1 ^ lam * d x1 - t ^ lam * d t = dc * ∫ s in t..x1, s ^ (lam - 2) := by
        intro t ht
        have hpow_c : ContinuousOn (fun s : ℝ => s ^ (lam - 2)) (Icc t x1) :=
          fun s hs => continuousAt_id.rpow_const (Or.inl (by dsimp only [id]; linarith only [ht.1, hs.1])) |>.continuousWithinAt
        have hpow_l : ContinuousOn (fun s : ℝ => s ^ lam) (Icc t x1) :=
          fun s hs => continuousAt_id.rpow_const (Or.inl (by dsimp only [id]; linarith only [ht.1, hs.1])) |>.continuousWithinAt
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le
          (hpow_l.mul (hd_cont.mono (Icc_subset_Icc (by linarith only [ht.1, hR0]) (by linarith only [hx1_def, hR0]))))
          (fun s hs => hderiv_pos s ⟨by linarith only [ht.1, hs.1], by linarith only [hs.2, hx1_def, hR0]⟩)
          ((continuousOn_const.mul hpow_c).intervalIntegrable_of_Icc ht.2.le)
        rw [intervalIntegral.integral_const_mul] at hftc
        simp only [Pi.mul_apply] at hftc
        linarith only [hftc]
      rcases eq_or_lt_of_le hlam with rfl | hlam_gt
      · have hlog_unb : ∃ t ∈ Ioo (0 : ℝ) x1, (2 * x1 * max Md 0 + 1) / |dc| < Real.log (x1 / t) := by
          set B := max 1 ((2 * x1 * max Md 0 + 1) / |dc| + 1)
          refine ⟨x1 * Real.exp (-B), ⟨by positivity, ?_⟩, ?_⟩
          · have : Real.exp (-B) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [le_max_left 1 ((2 * x1 * max Md 0 + 1) / |dc| + 1)])
            nlinarith only [this, hx1]
          · rw [show x1 / (x1 * Real.exp (-B)) = (Real.exp (-B))⁻¹ by field_simp [hx1.ne'], Real.log_inv, Real.log_exp, neg_neg]
            linarith only [le_max_right 1 ((2 * x1 * max Md 0 + 1) / |dc| + 1)]
        obtain ⟨t, ht, hbig⟩ := hlog_unb
        have h1 := hint_eq t ht
        have h2 : ∫ s in t..x1, s ^ ((1 : ℝ) - 2) = Real.log (x1 / t) := by
          have hrew : (fun s : ℝ => s ^ ((1 : ℝ) - 2)) = fun s => s⁻¹ := by
            ext s; rw [show (1 : ℝ) - 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
          rw [hrew, integral_inv_of_pos ht.1 hx1]
        rw [h2] at h1
        have hbd1 : |x1 ^ (1 : ℝ) * d x1 - t ^ (1 : ℝ) * d t| ≤ 2 * x1 * max Md 0 := by
          simp only [Real.rpow_one]
          have hdx := hbd x1 ⟨hx1.le, by linarith only [hx1_def, hR0]⟩
          have hdt := hbd t ⟨ht.1.le, by linarith only [ht.2, hx1_def, hR0]⟩
          have hM0 : 0 ≤ max Md 0 := le_max_right _ _
          calc |x1 * d x1 - t * d t|
              ≤ |x1 * d x1| + |t * d t| := abs_sub _ _
            _ = x1 * |d x1| + t * |d t| := by rw [abs_mul, abs_mul, abs_of_pos hx1, abs_of_pos ht.1]
            _ ≤ x1 * max Md 0 + x1 * max Md 0 := by nlinarith only [hdx, hdt, hx1, ht.1, ht.2, hM0]
            _ = 2 * x1 * max Md 0 := by ring
        rw [h1, abs_mul, abs_of_pos (Real.log_pos (by rw [one_lt_div ht.1]; exact ht.2))] at hbd1
        have hdc_pos : 0 < |dc| := abs_pos.mpr hne
        have : 2 * x1 * max Md 0 + 1 < |dc| * Real.log (x1 / t) := by
          have hbig' := (div_lt_iff₀ hdc_pos).mp hbig
          linarith only [hbig']
        linarith only [hbd1, this]
      · have hlim : ∀ x ∈ Ioo (0 : ℝ) x1, x ^ lam * d x = dc / (lam - 1) * x ^ (lam - 1) := by
          intro x hx
          have hcont_t : Tendsto (fun t : ℝ => t ^ lam * d t) (𝓝[>] 0) (𝓝 0) := by
            have h1 : Tendsto (fun t : ℝ => t ^ lam) (𝓝[>] 0) (𝓝 0) := by
              have hc : ContinuousAt (fun t : ℝ => t ^ lam) 0 :=
                continuousAt_id.rpow_const (Or.inr (by linarith only [hlam_gt]))
              simpa [Real.zero_rpow (by linarith only [hlam_gt] : lam ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
            have h2 : Tendsto d (𝓝[>] 0) (𝓝 (d 0)) :=
              (hd_cont.continuousWithinAt ⟨by linarith only [hR0], hR0.le⟩).mono_left
                (nhdsWithin_le_iff.mpr (by filter_upwards [Ioo_mem_nhdsGT hR0] with t ht using ⟨by linarith only [ht.1, hR0], ht.2.le⟩))
            simpa using h1.mul h2
          have h_ev : (fun t => x ^ lam * d x - t ^ lam * d t) =ᶠ[𝓝[>] 0]
              fun t => dc / (lam - 1) * (x ^ (lam - 1) - t ^ (lam - 1)) := by
            filter_upwards [Ioo_mem_nhdsGT hx.1] with t ht
            have hpow_c : ContinuousOn (fun s : ℝ => s ^ (lam - 2)) (Icc t x) :=
              fun s hs => continuousAt_id.rpow_const (Or.inl (by dsimp only [id]; linarith only [ht.1, hs.1])) |>.continuousWithinAt
            have hpow_l : ContinuousOn (fun s : ℝ => s ^ lam) (Icc t x) :=
              fun s hs => continuousAt_id.rpow_const (Or.inl (by dsimp only [id]; linarith only [ht.1, hs.1])) |>.continuousWithinAt
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le
              (hpow_l.mul (hd_cont.mono (Icc_subset_Icc (by linarith only [ht.1, hR0]) (by linarith only [hx.2, hx1_def, hR0]))))
              (fun s hs => hderiv_pos s ⟨by linarith only [ht.1, hs.1], by linarith only [hs.2, hx.2, hx1_def, hR0]⟩)
              ((continuousOn_const.mul hpow_c).intervalIntegrable_of_Icc ht.2.le)
            rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith only [hlam_gt] : (-1 : ℝ) < lam - 2))] at hftc
            have he1 : lam - 2 + 1 = lam - 1 := by ring
            rw [he1] at hftc
            simp only [Pi.mul_apply] at hftc
            linarith only [hftc, show dc * ((x ^ (lam - 1) - t ^ (lam - 1)) / (lam - 1)) =
              dc / (lam - 1) * (x ^ (lam - 1) - t ^ (lam - 1)) by ring]
          have hL : Tendsto (fun t => x ^ lam * d x - t ^ lam * d t) (𝓝[>] 0) (𝓝 (x ^ lam * d x)) := by
            simpa using tendsto_const_nhds.sub hcont_t
          have hR' : Tendsto (fun t => dc / (lam - 1) * (x ^ (lam - 1) - t ^ (lam - 1))) (𝓝[>] 0)
              (𝓝 (dc / (lam - 1) * x ^ (lam - 1))) := by
            have ht0 : Tendsto (fun t : ℝ => t ^ (lam - 1)) (𝓝[>] 0) (𝓝 0) := by
              have hc : ContinuousAt (fun t : ℝ => t ^ (lam - 1)) 0 :=
                continuousAt_id.rpow_const (Or.inr (by linarith only [hlam_gt]))
              simpa [Real.zero_rpow (by linarith only [hlam_gt] : lam - 1 ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
            simpa using (tendsto_const_nhds.sub ht0).const_mul (dc / (lam - 1))
          exact tendsto_nhds_unique (hL.congr' h_ev) hR'
        set x := min (x1 / 2) (|dc| / ((lam - 1) * (max Md 0 + 1)))
        have hx_pos : 0 < x := lt_min (half_pos hx1)
          (div_pos (abs_pos.mpr hne) (mul_pos (by linarith only [hlam_gt]) (by positivity)))
        have hx_lt : x < x1 := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hx1])
        have heq := hlim x ⟨hx_pos, hx_lt⟩
        have hdx_eq : d x = dc / ((lam - 1) * x) := by
          have hp : x ^ lam = x ^ (lam - 1) * x := by
            conv_lhs => rw [show lam = (lam - 1) + 1 by ring]
            exact Real.rpow_add_one hx_pos.ne' (lam - 1)
          rw [hp] at heq
          have hxpow : x ^ (lam - 1) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
          have h1 : x * d x = dc / (lam - 1) := mul_left_cancel₀ hxpow (by linarith only [heq])
          have h1' : x * d x * (lam - 1) = dc := (eq_div_iff (by linarith only [hlam_gt] : lam - 1 ≠ 0)).mp h1
          field_simp [hx_pos.ne', (by linarith only [hlam_gt] : lam - 1 ≠ 0)]
          linarith only [h1']
        have hdx_bd := hbd x ⟨hx_pos.le, by linarith only [hx_lt, hx1_def, hR0]⟩
        rw [hdx_eq, abs_div, abs_of_pos (mul_pos (by linarith only [hlam_gt]) hx_pos)] at hdx_bd
        have hx_le : x ≤ |dc| / ((lam - 1) * (max Md 0 + 1)) := min_le_right _ _
        have hgt : max Md 0 + 1 ≤ |dc| / ((lam - 1) * x) := by
          rw [le_div_iff₀ (mul_pos (by linarith only [hlam_gt]) hx_pos)]
          have hden : 0 < (lam - 1) * (max Md 0 + 1) := mul_pos (by linarith only [hlam_gt]) (by positivity)
          rw [le_div_iff₀ hden] at hx_le
          linarith only [hx_le]
        linarith only [hdx_bd, hgt]
    · set a := Real.sqrt α
      have ha : 0 < a := Real.sqrt_pos.mpr hαpos
      have ha2 : a ^ 2 = α := Real.sq_sqrt hαpos.le
      have ha_lt : a < R0 := by nlinarith only [ha2, h4α, ha, hR0]
      have hderiv_in : ∀ s ∈ Ioo (-a) a,
          HasDerivAt (fun y => (a ^ 2 - y ^ 2) ^ (lam / 2) * d y)
            (-dc * (a ^ 2 - s ^ 2) ^ (lam / 2 - 1)) s := by
        intro s hs
        have hpos : 0 < a ^ 2 - s ^ 2 := by nlinarith only [hs.1, hs.2]
        have h1 : HasDerivAt (fun y => (a ^ 2 - y ^ 2) ^ (lam / 2))
            (-lam * s * (a ^ 2 - s ^ 2) ^ (lam / 2 - 1)) s := by
          have hsub : HasDerivAt (fun y : ℝ => a ^ 2 - y ^ 2) (-2 * s) s := by
            exact ((hasDerivAt_const s (a ^ 2)).fun_sub (hasDerivAt_pow 2 s)).congr_deriv (by ring)
          exact (HasDerivAt.rpow_const (p := lam / 2) hsub (Or.inl hpos.ne')).congr_deriv (by ring)
        have h2 := hd_ode s ⟨by linarith only [hs.1, ha_lt], by linarith only [hs.2, ha_lt]⟩ (by rw [← ha2]; linarith only [hpos])
        refine (h1.mul h2).congr_deriv ?_
        have hp : (a ^ 2 - s ^ 2) ^ (lam / 2) = (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) * (a ^ 2 - s ^ 2) := by
          conv_lhs => rw [show lam / 2 = (lam / 2 - 1) + 1 by ring]
          exact Real.rpow_add_one hpos.ne' (lam / 2 - 1)
        rw [hp, ← ha2]; field_simp [(by linarith only [hpos] : s ^ 2 - a ^ 2 ≠ 0)]; ring
      have hsub_eps : ∀ ε ∈ Ioo (0 : ℝ) a,
          (a ^ 2 - (a - ε) ^ 2) ^ (lam / 2) * d (a - ε) - (a ^ 2 - (-a + ε) ^ 2) ^ (lam / 2) * d (-a + ε) =
            -dc * ∫ s in (-a + ε)..(a - ε), (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) := by
        intro ε hε
        have hle : -a + ε ≤ a - ε := by linarith only [hε.2]
        have hpow_c : ContinuousOn (fun s : ℝ => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1)) (Icc (-a + ε) (a - ε)) :=
          fun s hs => ((by fun_prop : ContinuousAt (fun t : ℝ => a ^ 2 - t ^ 2) s).rpow_const
            (Or.inl (by nlinarith only [hs.1, hs.2, hε.1]))).continuousWithinAt
        have hpow_l : ContinuousOn (fun s : ℝ => (a ^ 2 - s ^ 2) ^ (lam / 2)) (Icc (-a + ε) (a - ε)) :=
          fun s hs => ((by fun_prop : ContinuousAt (fun t : ℝ => a ^ 2 - t ^ 2) s).rpow_const
            (Or.inl (by nlinarith only [hs.1, hs.2, hε.1]))).continuousWithinAt
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
          (hpow_l.mul (hd_cont.mono (Icc_subset_Icc (by linarith only [hε.1, ha_lt]) (by linarith only [hε.1, ha_lt]))))
          (fun s hs => hderiv_in s ⟨by linarith only [hs.1, hε.1], by linarith only [hs.2, hε.1]⟩)
          ((continuousOn_const.mul hpow_c).intervalIntegrable_of_Icc hle)
        rw [intervalIntegral.integral_const_mul] at hftc
        simp only [Pi.mul_apply] at hftc
        linarith only [hftc]
      have hLHS_lim : Tendsto (fun ε => (a ^ 2 - (a - ε) ^ 2) ^ (lam / 2) * d (a - ε) -
          (a ^ 2 - (-a + ε) ^ 2) ^ (lam / 2) * d (-a + ε)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun ε : ℝ => (a ^ 2 - (a - ε) ^ 2) ^ (lam / 2)) (𝓝[>] 0) (𝓝 0) := by
          have hc : ContinuousAt (fun ε : ℝ => (a ^ 2 - (a - ε) ^ 2) ^ (lam / 2)) 0 :=
            (by fun_prop : ContinuousAt (fun ε : ℝ => a ^ 2 - (a - ε) ^ 2) 0).rpow_const (Or.inr (by linarith only [hlam]))
          simpa [Real.zero_rpow (by linarith only [hlam] : lam / 2 ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun ε : ℝ => (a ^ 2 - (-a + ε) ^ 2) ^ (lam / 2)) (𝓝[>] 0) (𝓝 0) := by
          have hc : ContinuousAt (fun ε : ℝ => (a ^ 2 - (-a + ε) ^ 2) ^ (lam / 2)) 0 :=
            (by fun_prop : ContinuousAt (fun ε : ℝ => a ^ 2 - (-a + ε) ^ 2) 0).rpow_const (Or.inr (by linarith only [hlam]))
          simpa [Real.zero_rpow (by linarith only [hlam] : lam / 2 ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hd1 : Tendsto (fun ε => d (a - ε)) (𝓝[>] 0) (𝓝 (d a)) := by
          have hm : Tendsto (fun ε : ℝ => a - ε) (𝓝[>] 0) (𝓝[Icc (-R0) R0] a) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have h0 : ContinuousAt (fun ε : ℝ => a - ε) 0 := by fun_prop
              simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
            · filter_upwards [Ioo_mem_nhdsGT ha] with ε hε using ⟨by linarith only [hε.2, ha_lt, ha], by linarith only [hε.1, ha_lt]⟩
          exact (hd_cont.continuousWithinAt ⟨by linarith only [ha, ha_lt], ha_lt.le⟩).tendsto.comp hm
        have hd2 : Tendsto (fun ε => d (-a + ε)) (𝓝[>] 0) (𝓝 (d (-a))) := by
          have hm : Tendsto (fun ε : ℝ => -a + ε) (𝓝[>] 0) (𝓝[Icc (-R0) R0] (-a)) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have h0 : ContinuousAt (fun ε : ℝ => -a + ε) 0 := by fun_prop
              simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
            · filter_upwards [Ioo_mem_nhdsGT ha] with ε hε using ⟨by linarith only [hε.1, ha_lt], by linarith only [hε.2, ha_lt, ha]⟩
          exact (hd_cont.continuousWithinAt ⟨by linarith only [ha_lt], by linarith only [ha, ha_lt]⟩).tendsto.comp hm
        simpa using (h1.mul hd1).sub (h2.mul hd2)
      set I0 := ∫ s in (-(a / 2))..(a / 2), (a ^ 2 - s ^ 2) ^ (lam / 2 - 1)
      have hI0_pos : 0 < I0 := by
        refine intervalIntegral.integral_pos (by linarith only [ha]) ?_
          (fun s hs => Real.rpow_nonneg (by nlinarith only [hs.1, hs.2, ha]) _)
          ⟨0, ⟨by linarith only [ha], by linarith only [ha]⟩, by simpa using Real.rpow_pos_of_pos (sq_pos_of_pos ha) _⟩
        intro s hs
        exact ((by fun_prop : ContinuousAt (fun t : ℝ => a ^ 2 - t ^ 2) s).rpow_const
          (Or.inl (by nlinarith only [hs.1, hs.2, ha]))).continuousWithinAt
      by_contra hne
      have hgt_ev : ∀ᶠ ε in 𝓝[>] 0, |dc| * I0 ≤ |(a ^ 2 - (a - ε) ^ 2) ^ (lam / 2) * d (a - ε) -
          (a ^ 2 - (-a + ε) ^ 2) ^ (lam / 2) * d (-a + ε)| := by
        filter_upwards [Ioo_mem_nhdsGT (half_pos ha)] with ε hε
        rw [hsub_eps ε ⟨hε.1, by linarith only [hε.2, ha]⟩, abs_mul, abs_neg]
        have hcont_i : ContinuousOn (fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1)) (Icc (-a + ε) (a - ε)) :=
          fun s hs => ((by fun_prop : ContinuousAt (fun t : ℝ => a ^ 2 - t ^ 2) s).rpow_const
            (Or.inl (by nlinarith only [hs.1, hs.2, hε.1]))).continuousWithinAt
        have h_int_ge : I0 ≤ ∫ s in (-a + ε)..(a - ε), (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) := by
          have hint1 : IntervalIntegrable (fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1)) volume (-a + ε) (-(a / 2)) :=
            (hcont_i.mono (uIcc_subset_Icc ⟨le_rfl, by linarith only [hε.2, ha]⟩ ⟨by linarith only [hε.2], by linarith only [hε.2, ha]⟩)).intervalIntegrable
          have hint2 : IntervalIntegrable (fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1)) volume (-(a / 2)) (a / 2) :=
            (hcont_i.mono (uIcc_subset_Icc ⟨by linarith only [hε.2], by linarith only [hε.2, ha]⟩ ⟨by linarith only [hε.2, ha], by linarith only [hε.2]⟩)).intervalIntegrable
          have hint3 : IntervalIntegrable (fun s => (a ^ 2 - s ^ 2) ^ (lam / 2 - 1)) volume (a / 2) (a - ε) :=
            (hcont_i.mono (uIcc_subset_Icc ⟨by linarith only [hε.2, ha], by linarith only [hε.2]⟩ ⟨by linarith only [hε.2, ha], le_rfl⟩)).intervalIntegrable
          have hnn1 : 0 ≤ ∫ s in (-a + ε)..(-(a / 2)), (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) :=
            intervalIntegral.integral_nonneg (by linarith only [hε.2]) fun s hs => Real.rpow_nonneg (by nlinarith only [hs.1, hs.2, hε.1, ha]) _
          have hnn3 : 0 ≤ ∫ s in (a / 2)..(a - ε), (a ^ 2 - s ^ 2) ^ (lam / 2 - 1) :=
            intervalIntegral.integral_nonneg (by linarith only [hε.2]) fun s hs => Real.rpow_nonneg (by nlinarith only [hs.1, hs.2, hε.1, ha]) _
          have hadd := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
          rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2] at hadd
          linarith only [hadd, hnn1, hnn3]
        rw [abs_of_pos (lt_of_lt_of_le hI0_pos h_int_ge)]
        exact mul_le_mul_of_nonneg_left h_int_ge (abs_nonneg _)
      have hlim_abs : Tendsto (fun ε => |(a ^ 2 - (a - ε) ^ 2) ^ (lam / 2) * d (a - ε) -
          (a ^ 2 - (-a + ε) ^ 2) ^ (lam / 2) * d (-a + ε)|) (𝓝[>] 0) (𝓝 0) := by
        simpa using hLHS_lim.abs
      have hle0 : |dc| * I0 ≤ 0 := ge_of_tendsto hlim_abs hgt_ev
      have hpos : 0 < |dc| * I0 := mul_pos (abs_pos.mpr hne) hI0_pos
      linarith only [hle0, hpos]
  refine ⟨by linarith only [hdc], ?_⟩
  have hd_zero_comp : ∀ x ∈ Ioo (-R0) R0, x ^ 2 ≠ α → d x = 0 := by
    intro x hx hne
    set a := Real.sqrt α
    have ha2 : a ^ 2 = α := Real.sq_sqrt hα
    have ha_lt : a < R0 := by nlinarith only [ha2, h4α, Real.sqrt_nonneg α, hR0]
    have hconst_pos : ∀ {u v : ℝ}, -R0 ≤ u → v ≤ R0 → (∀ y ∈ Ioo u v, α < y ^ 2) →
        ∀ y ∈ Ioo u v, ∀ z ∈ Ioo u v, (y ^ 2 - α) ^ (lam / 2) * d y = (z ^ 2 - α) ^ (lam / 2) * d z := by
      intro u v hu hv hsign y hy z hz
      have hderiv0 : ∀ w ∈ Ioo u v, HasDerivAt (fun t => (t ^ 2 - α) ^ (lam / 2) * d t) 0 w := by
        intro w hw
        have hpos : 0 < w ^ 2 - α := sub_pos.mpr (hsign w hw)
        have h1 : HasDerivAt (fun t => (t ^ 2 - α) ^ (lam / 2)) (lam * w * (w ^ 2 - α) ^ (lam / 2 - 1)) w :=
          (HasDerivAt.rpow_const (p := lam / 2) ((hasDerivAt_pow 2 w).sub_const α) (Or.inl hpos.ne')).congr_deriv (by ring)
        have h2 := hd_ode w ⟨by linarith only [hu, hw.1], by linarith only [hw.2, hv]⟩ (by linarith only [hpos])
        refine (h1.mul h2).congr_deriv ?_
        have hp : (w ^ 2 - α) ^ (lam / 2) = (w ^ 2 - α) ^ (lam / 2 - 1) * (w ^ 2 - α) := by
          conv_lhs => rw [show lam / 2 = (lam / 2 - 1) + 1 by ring]
          exact Real.rpow_add_one hpos.ne' (lam / 2 - 1)
        rw [hp, hdc]; field_simp [hpos.ne']; ring
      exact Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo u v)
        (fun w hw => (hderiv0 w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_of_isOpen isOpen_Ioo hw, (hderiv0 w hw).hasFDerivAt.fderiv]
          ext; simp) hy hz
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hax : -a < x ∧ x < a := by
        have h1 : |x| < a := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) hlt
        exact abs_lt.mp h1
      have hconst_in : ∀ y ∈ Ioo (-a) a, (a ^ 2 - y ^ 2) ^ (lam / 2) * d y = (a ^ 2 - x ^ 2) ^ (lam / 2) * d x := by
        intro y hy
        have hderiv0 : ∀ w ∈ Ioo (-a) a, HasDerivAt (fun t => (a ^ 2 - t ^ 2) ^ (lam / 2) * d t) 0 w := by
          intro w hw
          have hpos : 0 < a ^ 2 - w ^ 2 := by nlinarith only [hw.1, hw.2]
          have h1 : HasDerivAt (fun t => (a ^ 2 - t ^ 2) ^ (lam / 2)) (-lam * w * (a ^ 2 - w ^ 2) ^ (lam / 2 - 1)) w := by
            have hsub : HasDerivAt (fun t : ℝ => a ^ 2 - t ^ 2) (-2 * w) w :=
              ((hasDerivAt_const w (a ^ 2)).fun_sub (hasDerivAt_pow 2 w)).congr_deriv (by ring)
            exact (HasDerivAt.rpow_const (p := lam / 2) hsub (Or.inl hpos.ne')).congr_deriv (by ring)
          have h2 := hd_ode w ⟨by linarith only [hw.1, ha_lt], by linarith only [hw.2, ha_lt]⟩ (by rw [← ha2]; linarith only [hpos])
          refine (h1.mul h2).congr_deriv ?_
          have hp : (a ^ 2 - w ^ 2) ^ (lam / 2) = (a ^ 2 - w ^ 2) ^ (lam / 2 - 1) * (a ^ 2 - w ^ 2) := by
            conv_lhs => rw [show lam / 2 = (lam / 2 - 1) + 1 by ring]
            exact Real.rpow_add_one hpos.ne' (lam / 2 - 1)
          rw [hp, hdc, ← ha2]; field_simp [(by linarith only [hpos] : w ^ 2 - a ^ 2 ≠ 0)]; ring
        exact Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (-a) a)
          (fun w hw => (hderiv0 w hw).differentiableAt.differentiableWithinAt)
          (fun w hw => by
            rw [fderivWithin_of_isOpen isOpen_Ioo hw, (hderiv0 w hw).hasFDerivAt.fderiv]
            ext; simp) hy hax
      have hlim : Tendsto (fun y => (a ^ 2 - y ^ 2) ^ (lam / 2) * d y) (𝓝[<] a) (𝓝 0) := by
        have h1 : Tendsto (fun y : ℝ => (a ^ 2 - y ^ 2) ^ (lam / 2)) (𝓝[<] a) (𝓝 0) := by
          have hc : ContinuousAt (fun y : ℝ => (a ^ 2 - y ^ 2) ^ (lam / 2)) a :=
            (by fun_prop : ContinuousAt (fun y : ℝ => a ^ 2 - y ^ 2) a).rpow_const (Or.inr (by linarith only [hlam]))
          simpa [Real.zero_rpow (by linarith only [hlam] : lam / 2 ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto d (𝓝[<] a) (𝓝 (d a)) :=
          (hd_cont.continuousWithinAt ⟨by linarith only [ha_lt, Real.sqrt_nonneg α], ha_lt.le⟩).mono_left
            (nhdsWithin_le_iff.mpr (by filter_upwards [Ioo_mem_nhdsLT (show -a < a by linarith only [hax.1, hax.2])] with y hy using ⟨by linarith only [hy.1, ha_lt], by linarith only [hy.2, ha_lt]⟩))
        simpa using h1.mul h2
      have hconst_zero : (a ^ 2 - x ^ 2) ^ (lam / 2) * d x = 0 := by
        refine tendsto_nhds_unique tendsto_const_nhds (hlim.congr' ?_)
        filter_upwards [Ioo_mem_nhdsLT (show -a < a by linarith only [hax.1, hax.2])] with y hy using hconst_in y hy
      exact (mul_eq_zero.mp hconst_zero).resolve_left (Real.rpow_pos_of_pos (by nlinarith only [hax.1, hax.2]) _).ne'
    · have hcase : a < x ∨ x < -a := by
        by_contra h; push Not at h; nlinarith only [h.1, h.2, ha2, hgt]
      rcases hcase with hxgt | hxlt
      · have hlim : Tendsto (fun y => (y ^ 2 - α) ^ (lam / 2) * d y) (𝓝[>] a) (𝓝 0) := by
          have h1 : Tendsto (fun y : ℝ => (y ^ 2 - α) ^ (lam / 2)) (𝓝[>] a) (𝓝 0) := by
            have hc : ContinuousAt (fun y : ℝ => (y ^ 2 - α) ^ (lam / 2)) a :=
              (by fun_prop : ContinuousAt (fun y : ℝ => y ^ 2 - α) a).rpow_const (Or.inr (by linarith only [hlam]))
            simpa [ha2, Real.zero_rpow (by linarith only [hlam] : lam / 2 ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
          have h2 : Tendsto d (𝓝[>] a) (𝓝 (d a)) :=
            (hd_cont.continuousWithinAt ⟨by linarith only [ha_lt, Real.sqrt_nonneg α], ha_lt.le⟩).mono_left
              (nhdsWithin_le_iff.mpr (by filter_upwards [Ioo_mem_nhdsGT ha_lt] with y hy using ⟨by linarith only [hy.1, ha_lt, Real.sqrt_nonneg α], hy.2.le⟩))
          simpa using h1.mul h2
        have hconst_zero : (x ^ 2 - α) ^ (lam / 2) * d x = 0 := by
          refine tendsto_nhds_unique tendsto_const_nhds (hlim.congr' ?_)
          filter_upwards [Ioo_mem_nhdsGT ha_lt] with y hy using
            hconst_pos (by linarith only [ha_lt, Real.sqrt_nonneg α]) le_rfl (fun w hw => by nlinarith only [hw.1, ha2, Real.sqrt_nonneg α]) y hy x ⟨hxgt, hx.2⟩
        exact (mul_eq_zero.mp hconst_zero).resolve_left (Real.rpow_pos_of_pos (sub_pos.mpr hgt) _).ne'
      · have hlim : Tendsto (fun y => (y ^ 2 - α) ^ (lam / 2) * d y) (𝓝[<] (-a)) (𝓝 0) := by
          have h1 : Tendsto (fun y : ℝ => (y ^ 2 - α) ^ (lam / 2)) (𝓝[<] (-a)) (𝓝 0) := by
            have hc : ContinuousAt (fun y : ℝ => (y ^ 2 - α) ^ (lam / 2)) (-a) :=
              (by fun_prop : ContinuousAt (fun y : ℝ => y ^ 2 - α) (-a)).rpow_const (Or.inr (by linarith only [hlam]))
            simpa [ha2, Real.zero_rpow (by linarith only [hlam] : lam / 2 ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
          have h2 : Tendsto d (𝓝[<] (-a)) (𝓝 (d (-a))) :=
            (hd_cont.continuousWithinAt ⟨by linarith only [ha_lt], by linarith only [ha_lt, Real.sqrt_nonneg α]⟩).mono_left
              (nhdsWithin_le_iff.mpr (by filter_upwards [Ioo_mem_nhdsLT (show -R0 < -a by linarith only [ha_lt])] with y hy using ⟨hy.1.le, by linarith only [hy.2, ha_lt, Real.sqrt_nonneg α]⟩))
          simpa using h1.mul h2
        have hconst_zero : (x ^ 2 - α) ^ (lam / 2) * d x = 0 := by
          refine tendsto_nhds_unique tendsto_const_nhds (hlim.congr' ?_)
          filter_upwards [Ioo_mem_nhdsLT (show -R0 < -a by linarith only [ha_lt])] with y hy using
            hconst_pos le_rfl (by linarith only [ha_lt, Real.sqrt_nonneg α]) (fun w hw => by nlinarith only [hw.2, ha2, Real.sqrt_nonneg α]) y hy x ⟨hx.1, hxlt⟩
        exact (mul_eq_zero.mp hconst_zero).resolve_left (Real.rpow_pos_of_pos (sub_pos.mpr hgt) _).ne'
  intro x hx
  have hzero : d x = 0 := by
    by_contra hne
    have hpos : 0 < |d x| := abs_pos.mpr hne
    have hev : ∀ᶠ y in 𝓝[Icc (-R0) R0] x, 0 < |d y| :=
      Filter.Tendsto.eventually_const_lt hpos (hd_cont.continuousWithinAt hx).abs
    rw [eventually_iff, mem_nhdsWithin] at hev
    obtain ⟨U, hUo, hxU, hsubU⟩ := hev
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
    have hex : ∃ y ∈ Ioo (-R0) R0, y ∈ Metric.ball x ε ∧ y ^ 2 ≠ α := by
      set δ := min (ε / 2) (R0 / 4)
      have hδ : 0 < δ := by positivity
      have hδ1 : δ ≤ ε / 2 := min_le_left _ _
      have hδ2 : δ ≤ R0 / 4 := min_le_right _ _
      rcases le_total x 0 with hx0 | hx0
      · by_cases h1 : (x + δ / 2) ^ 2 = α
        · by_cases h2 : (x + δ / 3) ^ 2 = α
          · refine ⟨x + δ / 4, ⟨by linarith only [hx.1, hδ], by linarith only [hx0, hδ2, hR0]⟩,
              by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith only [hδ])]; linarith only [hδ1, hε], ?_⟩
            intro h3; nlinarith only [h1, h2, h3, hδ]
          · exact ⟨x + δ / 3, ⟨by linarith only [hx.1, hδ], by linarith only [hx0, hδ2, hR0]⟩,
              by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith only [hδ])]; linarith only [hδ1, hε], h2⟩
        · exact ⟨x + δ / 2, ⟨by linarith only [hx.1, hδ], by linarith only [hx0, hδ2, hR0]⟩,
            by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith only [hδ])]; linarith only [hδ1, hε], h1⟩
      · by_cases h1 : (x - δ / 2) ^ 2 = α
        · by_cases h2 : (x - δ / 3) ^ 2 = α
          · refine ⟨x - δ / 4, ⟨by linarith only [hx0, hδ2, hR0], by linarith only [hx.2, hδ]⟩,
              by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith only [hδ])]; linarith only [hδ1, hε], ?_⟩
            intro h3; nlinarith only [h1, h2, h3, hδ]
          · exact ⟨x - δ / 3, ⟨by linarith only [hx0, hδ2, hR0], by linarith only [hx.2, hδ]⟩,
              by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith only [hδ])]; linarith only [hδ1, hε], h2⟩
        · exact ⟨x - δ / 2, ⟨by linarith only [hx0, hδ2, hR0], by linarith only [hx.2, hδ]⟩,
            by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith only [hδ])]; linarith only [hδ1, hε], h1⟩
    obtain ⟨y, hyI, hyB, hyne⟩ := hex
    have hgt : 0 < |d y| := hsubU ⟨hball hyB, ⟨hyI.1.le, hyI.2.le⟩⟩
    rw [hd_zero_comp y hyI hyne, abs_zero] at hgt
    exact lt_irrefl 0 hgt
  dsimp only [d] at hzero
  linarith only [hzero]

end FormalResearch.JacobiEigenvectors.Charts
