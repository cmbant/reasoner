module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4AiryHalf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA4
public import FormalResearch.Special.AiryZeroSpacing
public import FormalResearch.Special.AiryCftWeights

/-!
# FIVE-U assembly A4: (L1), the uniform Airy cell lower bound

`airy_cell_lower`: `∃ c > 0, ∀ n ≥ 2, ∀ v ∈ AiryCell n, c (v - |a_n|)² ≤ Ai(-v)²` (absolute `c`; in particular
`c n^{-1/3} (v - |a_n|)² ≤ Ai(-v)²`, the form used by `E8cellLow`).  Proof: `Ai(-·)` is a concave bump between consecutive zeros
(`Ai'' = x Ai`), with slope `|Ai'(a_n)| ≥ 1/(6π)` at the zero (`airyZero_inv_deriv_sq_le`), and the abstract half-cell bound
`UpperA4AiryHalf.half_lower` with `T ≍ n^{2/3}`, `h ≍ n^{-1/3}` and the gap bounds `L ≤ C n^{-1/3}` (`airyZero_gap_bounds`).

Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4AiryCell

open FormalResearch.Special UpperA4AiryHalf

/-- One side of a zero. -/
theorem side {σ α q T h L : ℝ} (hσ : σ = 1 ∨ σ = -1) (hAα : airyAi (-α) = 0) (hAq : airyAi (-q) = 0)
    (hq : q = α + σ * L) (hL : 0 < L) (hα : 0 ≤ α) (hq0 : 0 ≤ q) (hαT : α ≤ T) (hqT : q ≤ T)
    (hh : 0 < h) (hTh : T * h ^ 2 ≤ 1)
    (hnz : ∀ u ∈ Ioo 0 L, airyAi (-(α + σ * u)) ≠ 0) :
    ∀ u ∈ Icc 0 (L / 2), airyAi' (-α) ^ 2 / 16 * (min u h) ^ 2 ≤ airyAi (-(α + σ * u)) ^ 2 := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hT : 0 ≤ T := hα.trans hαT
  set g : ℝ → ℝ := fun u => airyAi (-(α + σ * u)) with hg
  set g' : ℝ → ℝ := fun u => -σ * airyAi' (-(α + σ * u)) with hg'
  set g'' : ℝ → ℝ := fun u => -(α + σ * u) * g u with hg''
  have hd : ∀ u, HasDerivAt g (g' u) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => -(α + σ * u)) (-σ) u := by
      exact (((hasDerivAt_id u).const_mul σ).const_add α |>.neg).congr_deriv (by ring)
    exact ((hasDerivAt_airyAi (-(α + σ * u))).comp u h1).congr_deriv (by show _ = -σ * airyAi' (-(α + σ * u)); ring)
  have hd' : ∀ u, HasDerivAt g' (g'' u) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => -(α + σ * u)) (-σ) u := by
      exact (((hasDerivAt_id u).const_mul σ).const_add α |>.neg).congr_deriv (by ring)
    refine (((hasDerivAt_airyAi' (-(α + σ * u))).comp u h1).const_mul (-σ)).congr_deriv ?_
    simp only [hg'', hg]
    have : -σ * (-(α + σ * u) * airyAi (-(α + σ * u)) * -σ) = -(α + σ * u) * airyAi (-(α + σ * u)) * (σ * σ) := by ring
    rw [this, hσ2, mul_one]
  -- sign
  obtain ⟨ε, hε, hεpos⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * g (L / 2) := by
    have hne : g (L / 2) ≠ 0 := hnz (L / 2) ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  set f : ℝ → ℝ := fun u => ε * g u with hf
  have hfd : ∀ u, HasDerivAt f (ε * g' u) u := fun u => (hd u).const_mul ε
  have hfd' : ∀ u, HasDerivAt (fun u => ε * g' u) (ε * g'' u) u := fun u => (hd' u).const_mul ε
  have hf0 : f 0 = 0 := by simp [hf, hg, hAα]
  have hfL : f L = 0 := by
    show ε * airyAi (-(α + σ * L)) = 0
    rw [← hq, hAq, mul_zero]
  have hpos : ∀ t ∈ Ioo 0 L, 0 < f t := by
    intro t ht
    by_contra hneg
    push Not at hneg
    have hcont : ContinuousOn f (uIcc t (L / 2)) := fun x _ => (hfd x).continuousAt.continuousWithinAt
    have h0 : (0 : ℝ) ∈ uIcc (f t) (f (L / 2)) := by
      rw [mem_uIcc]; left; exact ⟨hneg, hεpos.le⟩
    obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc hcont h0
    have hcI : c ∈ Ioo 0 L := (ordConnected_Ioo (a := (0:ℝ)) (b := L)).uIcc_subset ht ⟨by linarith, by linarith⟩ hc
    have : g c = 0 := by
      have := hc0; simp only [hf] at this
      rcases mul_eq_zero.1 this with h | h
      · rcases hε with rfl | rfl <;> norm_num at h
      · exact h
    exact hnz c hcI this
  have hnn : ∀ t ∈ Icc 0 L, 0 ≤ f t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hf0]
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h', hfL]
    exact (hpos t ⟨h, h'⟩).le
  -- the rho bound
  have hρ : ∀ u ∈ Icc 0 L, 0 ≤ α + σ * u ∧ α + σ * u ≤ T := by
    intro u hu
    rcases hσ with rfl | rfl
    · constructor <;> nlinarith [hu.1, hu.2]
    · constructor <;> nlinarith [hu.1, hu.2]
  have hle : ∀ t ∈ Icc 0 L, ε * g'' t ≤ 0 := by
    intro t ht
    have h1 := (hρ t ht).1
    have h2 := hnn t ht
    have : ε * g'' t = -(α + σ * t) * f t := by simp only [hg'', hf]; ring
    rw [this]; nlinarith [mul_nonneg h1 h2]
  have hge : ∀ t ∈ Icc 0 L, -T * f t ≤ ε * g'' t := by
    intro t ht
    have h1 := (hρ t ht).2
    have h2 := hnn t ht
    have : ε * g'' t = -(α + σ * t) * f t := by simp only [hg'', hf]; ring
    rw [this]; nlinarith [mul_nonneg (sub_nonneg.2 h1) h2]
  -- s ≥ 0
  have hs0 : 0 ≤ ε * g' 0 := by
    have ht : Filter.Tendsto (slope f 0) (nhdsWithin 0 (Ioi 0)) (nhds (ε * g' 0)) :=
      (hasDerivAt_iff_tendsto_slope.1 (hfd 0)).mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hL] with t ht
    rw [slope_def_field, hf0, sub_zero, sub_zero]
    exact div_nonneg (hnn t ⟨ht.1.le, ht.2.le⟩) ht.1.le
  have hmain := half_lower hfd hfd' hs0 hT hL hh hTh hf0 rfl hfL hnn hle hge
  intro u hu
  have h1 := hmain u hu
  have hs2 : (ε * g' 0) ^ 2 = airyAi' (-α) ^ 2 := by
    simp only [hg']
    have : (ε * (-σ * airyAi' (-(α + σ * 0)))) ^ 2 = (ε * ε) * (σ * σ) * airyAi' (-(α + σ * 0)) ^ 2 := by ring
    rw [this, hε2, hσ2]; simp
  have hmin : 0 ≤ min u h := le_min hu.1 hh.le
  have h2 : (ε * g' 0 / 4 * min u h) ^ 2 ≤ f u ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) h1
  have hfu : f u ^ 2 = airyAi (-(α + σ * u)) ^ 2 := by
    simp only [hf, hg]
    have : (ε * airyAi (-(α + σ * u))) ^ 2 = (ε * ε) * airyAi (-(α + σ * u)) ^ 2 := by ring
    rw [this, hε2, one_mul]
  rw [← hfu]
  calc airyAi' (-α) ^ 2 / 16 * min u h ^ 2 = (ε * g' 0 / 4 * min u h) ^ 2 := by rw [mul_pow, div_pow, hs2]; ring
    _ ≤ _ := h2


/-- No zero of `Ai` strictly between consecutive zeros. -/
lemma no_zero_between {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (h1 : airyZero (k + 1) < x) (h2 : x < airyZero k) :
    airyAi x ≠ 0 := by
  intro h0
  obtain ⟨m, hm, rfl⟩ := exists_airyZero_eq h0 (by linarith [airyZero_neg k])
  rcases le_or_gt m k with h | h
  · have := airyZero_anti hm h
    linarith
  · have := airyZero_anti (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ m)
    linarith

/-- `n^{1/3}/(36 π²) ≤ Ai'(a_n)²` for `n ≥ 2` (`1/Ai'² ≤ 36π²(1+|a_n|)^{-1/2}`, `|a_n| ≥ n^{2/3}`). -/
lemma deriv_sq_lower {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (1 / 3 : ℝ) / (36 * π ^ 2) ≤ airyAi' (airyZero n) ^ 2 := by
  have hderiv := airyZero_inv_deriv_sq_le n
  have hneg : airyZero n < 0 := airyZero_neg n
  have hD : ‖((deriv airyAiC (airyZero n : ℂ)) ^ 2)⁻¹‖ = (airyAi' (airyZero n) ^ 2)⁻¹ := by
    rw [deriv_airyAiC_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  rw [hD] at hderiv
  have hpos : 0 < airyAi' (airyZero n) ^ 2 := by
    have := airyZero_deriv_ne_zero n
    have h2 : airyAi' (airyZero n) ≠ 0 := by
      intro h; apply this; rw [deriv_airyAiC_ofReal, h]; simp
    positivity
  have hpi := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set r : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0 _
  have hr2 : r ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hz : r ^ 2 ≤ -airyZero n := by rw [hr2]; exact (airyZero_abs_bounds hn).1.trans' (by nlinarith [Real.rpow_pos_of_pos hn0 (2/3:ℝ)])
  have hrp : (1 + (-airyZero n)) ^ (-(1 / 2 : ℝ)) ≤ 1 / r := by
    rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, one_div]
    apply inv_anti₀ hr0
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr0.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have h3 : (airyAi' (airyZero n) ^ 2)⁻¹ ≤ 36 * π ^ 2 / r := by
    calc _ ≤ 36 * π ^ 2 * (1 + (-airyZero n)) ^ (-(1 / 2 : ℝ)) := hderiv
      _ ≤ 36 * π ^ 2 * (1 / r) := by gcongr
      _ = _ := by ring
  have := (inv_le_comm₀ hpos (by positivity)).1 h3
  calc r / (36 * π ^ 2) = (36 * π ^ 2 / r)⁻¹ := by rw [inv_div]
    _ ≤ _ := this

theorem airy_cell_lower : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ v : ℝ, UpperDesign.AiryCell n v →
    c * (n : ℝ) ^ (1 / 3 : ℝ) * (v - |airyZero n|) ^ 2 ≤ airyAi (-v) ^ 2 := by
  have hpi := Real.pi_pos
  refine ⟨1 / (36 * π ^ 2) / (16 * 36), by positivity, fun n hn v hv => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have hp1 : 1 ≤ p := by omega
  have hn0 : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  set r : ℝ := ((p + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0 _
  have hr3 : r ^ 3 = ((p + 1 : ℕ) : ℝ) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hnr : (2 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  -- positions
  have hz : ∀ k : ℕ, 1 ≤ k → |airyZero k| = -airyZero k := fun k _ => abs_of_neg (airyZero_neg k)
  have hzk : ∀ k : ℕ, 1 ≤ k → -airyZero (k + 1) > -airyZero k := fun k hk => by
    have := airyZero_strictAnti hk; linarith
  have hc3 : ∀ k : ℕ, 2 ≤ k → (-airyZero k) ^ 3 ≤ 23 * (k : ℝ) ^ 2 := fun k hk => (airyZero_abs_cube_bounds hk).2
  -- T = 4 r^2 bounds all positions
  have hT : ∀ x : ℝ, 0 ≤ x → x ^ 3 ≤ 64 * ((p + 1 : ℕ) : ℝ) ^ 2 → x ≤ 4 * r ^ 2 := by
    intro x hx h
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
    have : (4 * r ^ 2) ^ 3 = 64 * ((p + 1 : ℕ) : ℝ) ^ 2 := by rw [← hr3]; ring
    rw [this]; exact h
  have hzn : -airyZero (p + 1) ≤ 4 * r ^ 2 := by
    refine hT _ (neg_nonneg.2 (airyZero_neg _).le) ?_
    have := hc3 (p + 1) hn; nlinarith [sq_nonneg ((p + 1 : ℕ) : ℝ)]
  have hzn1 : -airyZero (p + 2) ≤ 4 * r ^ 2 := by
    refine hT _ (neg_nonneg.2 (airyZero_neg _).le) ?_
    have := hc3 (p + 2) (by omega)
    push_cast at this hnr ⊢
    nlinarith [sq_nonneg ((p : ℝ) + 1)]
  have hznm : -airyZero p ≤ -airyZero (p + 1) := by
    have := airyZero_strictAnti hp1; linarith
  -- gaps
  have hgR : (-airyZero (p + 2) - -airyZero (p + 1)) * r ≤ 6 := by
    obtain ⟨-, h2⟩ := airyZero_gap_cube_bounds hn
    have hg : 0 < airyZero (p + 1) - airyZero (p + 1 + 1) := by
      have := airyZero_strictAnti (by omega : 1 ≤ p + 1); linarith
    have h3 : ((airyZero (p + 1) - airyZero (p + 1 + 1)) * r) ^ 3 ≤ 216 := by
      rw [mul_pow, hr3]; nlinarith
    have := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num : (0:ℝ) ≤ 6) (h3.trans (by norm_num : (216:ℝ) ≤ 6 ^ 3))
    linarith
  have hgL : (-airyZero (p + 1) - -airyZero p) * r ≤ 6 := by
    have hg : 0 < airyZero p - airyZero (p + 1) := by
      have := airyZero_strictAnti hp1; linarith
    have h3 : ((airyZero p - airyZero (p + 1)) * r) ^ 3 ≤ 216 := by
      rw [mul_pow, hr3]
      rcases Nat.lt_or_ge p 2 with hp | hp
      · have hp' : p = 1 := by omega
        subst hp'
        have := hc3 2 le_rfl
        have h0 : 0 < -airyZero 1 := by linarith [airyZero_neg 1]
        have hz2 : -airyZero 2 ≤ -airyZero 2 := le_rfl
        have : (airyZero 1 - airyZero (1 + 1)) ≤ -airyZero 2 := by linarith [airyZero_neg 1]
        have h4 : (airyZero 1 - airyZero (1 + 1)) ^ 3 ≤ (-airyZero 2) ^ 3 := pow_le_pow_left₀ hg.le this 3
        push_cast at *
        nlinarith [hc3 2 le_rfl]
      · obtain ⟨-, h2⟩ := airyZero_gap_cube_bounds hp
        have : (p : ℝ) ≥ 2 := by exact_mod_cast hp
        have h5 : 0 ≤ (airyZero p - airyZero (p + 1)) ^ 3 := by positivity
        push_cast
        nlinarith
    have := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num : (0:ℝ) ≤ 6) (h3.trans (by norm_num : (216:ℝ) ≤ 6 ^ 3))
    linarith
  -- common bound for the half cells
  have hmin : ∀ u L : ℝ, 0 ≤ u → u ≤ L / 2 → L * r ≤ 6 → u / 6 ≤ min u (1 / (2 * r)) := by
    intro u L hu huL hLr
    refine le_min (by linarith) ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hfin : ∀ u : ℝ, 0 ≤ u → ∀ x : ℝ, airyAi' (airyZero (p + 1)) ^ 2 / 16 * (u / 6) ^ 2 ≤ x →
      1 / (36 * π ^ 2) / (16 * 36) * r * u ^ 2 ≤ x := by
    intro u hu x hx
    have := deriv_sq_lower hn
    have h1 : r / (36 * π ^ 2) / 16 * (u / 6) ^ 2 ≤ airyAi' (airyZero (p + 1)) ^ 2 / 16 * (u / 6) ^ 2 := by gcongr
    refine le_trans (le_of_eq ?_) (h1.trans hx)
    ring
  have hh : (0 : ℝ) < 1 / (2 * r) := by positivity
  have hTh : 4 * r ^ 2 * (1 / (2 * r)) ^ 2 ≤ 1 := by field_simp; norm_num
  have hv1 := hv.1
  have hv2 := hv.2
  simp only [Nat.add_sub_cancel] at hv1
  rw [hz p hp1, hz (p + 1) (by omega), hz (p + 1 + 1) (by omega)] at *
  rcases le_total (-airyZero (p + 1)) v with hge | hle
  · -- right side
    have hu0 : 0 ≤ v - -airyZero (p + 1) := by linarith
    have := side (σ := 1) (α := -airyZero (p + 1)) (q := -airyZero (p + 1 + 1))
      (T := 4 * r ^ 2) (h := 1 / (2 * r)) (L := -airyZero (p + 1 + 1) - -airyZero (p + 1)) (Or.inl rfl)
      (by simp [airyAi_airyZero]) (by simp [airyAi_airyZero]) (by ring) (by linarith [hzk (p + 1) (by omega)])
      (by linarith [airyZero_neg (p + 1)]) (by linarith [airyZero_neg (p + 1 + 1)]) hzn hzn1 hh hTh
      (fun u hu => by
        refine no_zero_between (k := p + 1) (by omega) ?_ ?_
        · have := hu.2; linarith
        · have := hu.1; linarith)
      (v - -airyZero (p + 1)) ⟨hu0, by linarith⟩
    have hm := hmin (v - -airyZero (p + 1)) (-airyZero (p + 1 + 1) - -airyZero (p + 1)) hu0 (by linarith) (by simpa using hgR)
    have e : -(-airyZero (p + 1) + 1 * (v - -airyZero (p + 1))) = -v := by ring
    rw [e] at this
    refine hfin _ hu0 _ (le_trans ?_ this)
    rw [neg_neg]
    have hm2 : ((v - -airyZero (p + 1)) / 6) ^ 2 ≤ min (v - -airyZero (p + 1)) (1 / (2 * r)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm 2
    gcongr
  · have hu0 : 0 ≤ -airyZero (p + 1) - v := by linarith
    have := side (σ := -1) (α := -airyZero (p + 1)) (q := -airyZero p)
      (T := 4 * r ^ 2) (h := 1 / (2 * r)) (L := -airyZero (p + 1) - -airyZero p) (Or.inr rfl)
      (by simp [airyAi_airyZero]) (by simp [airyAi_airyZero]) (by ring) (by linarith [hzk p hp1])
      (by linarith [airyZero_neg (p + 1)]) (by linarith [airyZero_neg p]) hzn (hznm.trans hzn) hh hTh
      (fun u hu => by
        refine no_zero_between (k := p) hp1 ?_ ?_
        · have := hu.1; linarith
        · have := hu.2; linarith)
      (-airyZero (p + 1) - v) ⟨hu0, by linarith⟩
    have hm := hmin (-airyZero (p + 1) - v) (-airyZero (p + 1) - -airyZero p) hu0 (by linarith) hgL
    have e : -(-airyZero (p + 1) + -1 * (-airyZero (p + 1) - v)) = -v := by ring
    rw [e] at this
    have hsq : (v - -airyZero (p + 1)) ^ 2 = (-airyZero (p + 1) - v) ^ 2 := by ring
    rw [hsq]
    refine hfin _ hu0 _ (le_trans ?_ this)
    rw [neg_neg]
    have hm2 : ((-airyZero (p + 1) - v) / 6) ^ 2 ≤ min (-airyZero (p + 1) - v) (1 / (2 * r)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm 2
    gcongr
  
/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4AiryCell.airy_cell_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_cell_lower

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4AiryCell
