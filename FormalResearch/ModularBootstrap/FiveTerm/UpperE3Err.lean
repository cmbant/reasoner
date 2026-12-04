module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Point
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandBe
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Inst

/-!
# The descent error is `O(1/c')` for `K_δ` large (`E3`, `cts:SDV-upper`)

`e3_descent` bounds the relative error by `C/(n m_x³)` plus exponentially small tails with rate
`π/2 · n · (η_δ/4) · s_x · u₀` and `½ n α_x u₀²`.  For `δ = K log n / n` with `K` above a threshold depending only on the
gap `r` (`m_x ≥ c_r`) the tails are `O(1/n)`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.Upper.Hankel
  FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Comb

/-- `δ/π ≤ η_δ` (with `η_δ ≤ δ` of `etaDelta_le`). -/
lemma etaDelta_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) : δ / π ≤ etaDelta δ := by
  obtain ⟨hη0, hη1⟩ := etaDelta_mem hδ0 hδ1
  have hsin := sin_pi_etaDelta hδ0 hδ1
  have hpi := Real.pi_pos
  have hle : Real.sin (π * etaDelta δ) ≤ π * etaDelta δ := Real.sin_le (by positivity)
  rw [hsin] at hle
  have hs2 : (1.4 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hnum : 0 ≤ 2 * δ - δ ^ 2 := by nlinarith only [hδ1, hδ0]
  have hden : 0 < 2 - 2 * δ + δ ^ 2 := by nlinarith only [hδ1, hδ0]
  have h1 : δ ≤ √2 * (2 * δ - δ ^ 2) / (2 - 2 * δ + δ ^ 2) := by
    rw [le_div_iff₀ hden]
    have : 1.4 * (2 * δ - δ ^ 2) ≤ √2 * (2 * δ - δ ^ 2) := mul_le_mul_of_nonneg_right hs2 hnum
    nlinarith only [this, hδ0, hδ1, mul_pos hδ0 hδ0]
  rw [div_le_iff₀ hpi]
  linarith only [h1, hle]

/-- The tail terms of the descent are `O(1/n)`. -/
lemma tail_bound {c₁ cr ulo : ℝ} (hc₁ : 0 < c₁) (hcr : 0 < cr) (hulo : 0 < ulo) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ {n δ K uu q a : ℝ}, 1 ≤ n → δ = K * Real.log n / n → 1 ≤ K * Real.log n →
      K * cr * Real.log n / 8 ≤ q → 1 ≤ K * cr * Real.log n / 8 → 24 ≤ K * cr * ulo → ulo ≤ uu → uu ≤ 1 →
      cr ≤ a → a ≤ 4 * π / 3 →
      2 * (c₁ * δ) ^ (-(1 / 2 : ℝ)) *
          (2 * (Real.exp (-q * uu) / q) + uu * Real.exp (-q * uu) +
            Real.exp (-(1 / 2 * n * a * uu) * uu) / (1 / 2 * n * a * uu)) / √(2 * π / (n * a)) ≤ Ct / n := by
  refine ⟨2 / √c₁ * (3 + 4 / (cr ^ 2 * ulo ^ 3)), by positivity, ?_⟩
  intro n δ K uu q a hn hδ hK1 hqlow hq1 hKs hu hu1 hacr hα
  have hn0 : 0 < n := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn
  have hK0 : 0 ≤ K := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.mpr h.le) hlog]
  have hKlog : 1 ≤ K * Real.log n := hK1
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hpi := Real.pi_pos
  have ha0 : 0 < a := lt_of_lt_of_le hcr hacr
  have hu0 : 0 < uu := lt_of_lt_of_le hulo hu
  have hq0 : 0 < q := by linarith
  have hsc₁ : 0 < √c₁ := Real.sqrt_pos.mpr hc₁
  -- the prefactor
  have h1 : (c₁ * δ) ^ (-(1 / 2 : ℝ)) ≤ √n / √c₁ := by
    have hcd : c₁ / n ≤ c₁ * δ := by
      rw [hδ, div_le_iff₀ hn0]
      have : c₁ * (K * Real.log n / n) * n = c₁ * (K * Real.log n) := by field_simp
      rw [this]
      nlinarith
    calc (c₁ * δ) ^ (-(1 / 2 : ℝ)) ≤ (c₁ / n) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hcd (by norm_num)
      _ = √n / √c₁ := by
          rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div hc₁.le, inv_div]
  have h2 : 1 / √(2 * π / (n * a)) ≤ √n := by
    rw [one_div, ← Real.sqrt_inv, Real.sqrt_le_sqrt_iff hn0.le, inv_div]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hα hn0.le]
  -- the exponential terms
  have hexp : Real.exp (-q * uu) ≤ n ^ (-3 : ℤ) := by
    have h3 : 3 * Real.log n ≤ q * uu := by
      have : K * cr * Real.log n / 8 * ulo ≤ q * uu := mul_le_mul hqlow hu hulo.le hq0.le
      nlinarith [mul_nonneg hlog (sub_nonneg.mpr hKs)]
    calc Real.exp (-q * uu) ≤ Real.exp (-(3 * Real.log n)) := Real.exp_le_exp.mpr (by linarith)
      _ = n ^ (-3 : ℤ) := by
          have h33 : Real.exp (3 * Real.log n) = n ^ 3 := by
            rw [show (3 : ℝ) * Real.log n = ((3 : ℕ) : ℝ) * Real.log n by norm_num, Real.exp_nat_mul,
              Real.exp_log hn0]
          rw [Real.exp_neg, h33, zpow_neg]
          norm_cast
  have hn3 : n ^ (-3 : ℤ) = 1 / n ^ 3 := by rw [zpow_neg]; norm_cast; rw [one_div]
  rw [hn3] at hexp
  have hq1' : 1 ≤ q := by linarith
  -- first two terms
  have hT12 : 2 * (Real.exp (-q * uu) / q) + uu * Real.exp (-q * uu) ≤ 3 / n ^ 3 := by
    have e0 := Real.exp_pos (-q * uu)
    have a1 : Real.exp (-q * uu) / q ≤ Real.exp (-q * uu) := div_le_self e0.le hq1'
    have a2 : uu * Real.exp (-q * uu) ≤ Real.exp (-q * uu) := by
      nlinarith
    have : 3 * Real.exp (-q * uu) ≤ 3 * (1 / n ^ 3) := by linarith
    calc 2 * (Real.exp (-q * uu) / q) + uu * Real.exp (-q * uu) ≤ 3 * Real.exp (-q * uu) := by linarith
      _ ≤ 3 * (1 / n ^ 3) := this
      _ = 3 / n ^ 3 := by ring
  -- third term
  have hT3 : Real.exp (-(1 / 2 * n * a * uu) * uu) / (1 / 2 * n * a * uu) ≤ 4 / (n ^ 2 * cr ^ 2 * ulo ^ 3) := by
    set w : ℝ := 1 / 2 * n * a * uu with hw
    have hw0 : 0 < w := by positivity
    have hy0 : 0 < w * uu := by positivity
    have he : Real.exp (-w * uu) ≤ 1 / (w * uu) := by
      have := Real.add_one_le_exp (w * uu)
      rw [neg_mul, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hy0 (by linarith)
    have hw2 : n * cr * ulo / 2 ≤ w := by
      rw [hw]
      have h1 : cr * ulo ≤ a * uu := mul_le_mul hacr hu hulo.le ha0.le
      nlinarith [mul_le_mul_of_nonneg_left h1 hn0.le]
    have hwpos : 0 < n * cr * ulo / 2 := by positivity
    calc Real.exp (-w * uu) / w ≤ 1 / (w * uu) / w := by gcongr
      _ = 1 / (w ^ 2 * uu) := by field_simp
      _ ≤ 1 / ((n * cr * ulo / 2) ^ 2 * ulo) := by
          apply one_div_le_one_div_of_le (by positivity)
          have := mul_le_mul (pow_le_pow_left₀ hwpos.le hw2 2) hu hulo.le (by positivity)
          exact this
      _ = 4 / (n ^ 2 * cr ^ 2 * ulo ^ 3) := by field_simp; ring
  have hBr : 2 * (Real.exp (-q * uu) / q) + uu * Real.exp (-q * uu) +
      Real.exp (-(1 / 2 * n * a * uu) * uu) / (1 / 2 * n * a * uu) ≤
      3 / n ^ 3 + 4 / (n ^ 2 * cr ^ 2 * ulo ^ 3) := by linarith
  have hBr0 : 0 ≤ 2 * (Real.exp (-q * uu) / q) + uu * Real.exp (-q * uu) +
      Real.exp (-(1 / 2 * n * a * uu) * uu) / (1 / 2 * n * a * uu) := by positivity
  have hP0 : 0 ≤ 2 * (c₁ * δ) ^ (-(1 / 2 : ℝ)) := by positivity
  calc 2 * (c₁ * δ) ^ (-(1 / 2 : ℝ)) * (2 * (Real.exp (-q * uu) / q) + uu * Real.exp (-q * uu) +
            Real.exp (-(1 / 2 * n * a * uu) * uu) / (1 / 2 * n * a * uu)) / √(2 * π / (n * a))
      = 2 * (c₁ * δ) ^ (-(1 / 2 : ℝ)) * (2 * (Real.exp (-q * uu) / q) + uu * Real.exp (-q * uu) +
            Real.exp (-(1 / 2 * n * a * uu) * uu) / (1 / 2 * n * a * uu)) * (1 / √(2 * π / (n * a))) := by ring
    _ ≤ 2 * (√n / √c₁) * (3 / n ^ 3 + 4 / (n ^ 2 * cr ^ 2 * ulo ^ 3)) * √n := by
        gcongr
    _ = 2 / √c₁ * (3 / n ^ 2 + 4 / (n * cr ^ 2 * ulo ^ 3)) := by
        have hsn : √n ^ 2 = n := Real.sq_sqrt hn0.le
        field_simp
        rw [hsn]
    _ ≤ 2 / √c₁ * (3 + 4 / (cr ^ 2 * ulo ^ 3)) / n := by
        have e1 : 3 / n ^ 2 ≤ 3 / n := by
          apply div_le_div_of_nonneg_left (by norm_num) hn0
          nlinarith
        have e2 : 4 / (n * cr ^ 2 * ulo ^ 3) = (4 / (cr ^ 2 * ulo ^ 3)) / n := by
          field_simp
        rw [mul_div_assoc]
        have : 3 / n ^ 2 + 4 / (n * cr ^ 2 * ulo ^ 3) ≤ (3 + 4 / (cr ^ 2 * ulo ^ 3)) / n := by
          rw [e2, add_div]; linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)

lemma slopeX_ge {x cr : ℝ} (hcr : cr ≤ mX x) : cr ≤ slopeX x :=
  hcr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

lemma alphaX_ge {x cr : ℝ} (hcr : cr ≤ mX x) : cr ≤ alphaX x :=
  hcr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))

lemma tendsto_K_log_div {K : ℝ} : Tendsto (fun n : ℝ => K * Real.log n / n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun c : ℝ => Real.log c / c) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have := hlim.const_mul K
  simp only [mul_zero] at this
  refine this.congr fun n => ?_
  ring

/-- **The descent with `O(1/n)` error**, for `K_δ ≥ K_*(r)` (`B = 1`).  `K_*` and the error constant depend only on `r`. -/
theorem e3_descent_clean (r : ℝ) (hr : 0 < r) :
    ∃ Kstar Cerr : ℝ, 0 < Kstar ∧ 0 ≤ Cerr ∧ ∀ Kδ : ℝ, Kstar ≤ Kδ → ∃ n₀ : ℝ, 1 ≤ n₀ ∧
      ∀ {δ n x k : ℝ} {F : ℂ → ℂ}, n₀ ≤ n → δ = Kδ * Real.log n / n → xiStar + r ≤ x → k = 4 * π * n * x / 3 →
        CombData 1 F →
        ∃ err : ℝ, |err| ≤ Cerr / n ∧
          edgeIntegral edgePhi0Blaschke x n (Aamp δ F k) =
            ((2 * ‖Aamp δ F k (bX x)‖ * √(2 * π / (n * alphaX x)) *
              (Real.cos (n * (edgePhi0Blaschke (bX x)).im + k * edgeV x - π / 2 +
                Complex.arg (Aamp δ F k (bX x))) + err) : ℝ) : ℂ) := by
  obtain ⟨C₃, M, M', N₀, C, c₁, K₀, hC₃, hM, hM', hN₀, hC, hc₁, hK₀, hdesc⟩ := e3_descent r 1 hr zero_le_one
  obtain ⟨cm, hcm, hmcube⟩ := sdv_uniform_mX_cubed
  set cr : ℝ := cm * min 1 (r ^ (3 / 2 : ℝ)) with hcrdef
  have hcr : 0 < cr := mul_pos hcm (lt_min one_pos (Real.rpow_pos_of_pos hr _))
  set D : ℝ := saddleScaleD (1 / 32) C₃ M M' with hD
  have hD0 : 0 < D := saddleScaleD_pos C₃ M M' (by norm_num)
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  set ulo : ℝ := D * cr / √2 with huloeq
  have hulo : 0 < ulo := by positivity
  obtain ⟨Ct, hCt0, htail⟩ := tail_bound hc₁ hcr hulo
  have hpi := Real.pi_pos
  refine ⟨24 / (cr * ulo), C / cr ^ 3 + Ct, by positivity, by positivity, fun Kδ hKδ => ?_⟩
  have hKpos : 0 < Kδ := lt_of_lt_of_le (by positivity) hKδ
  have hKs : 24 ≤ Kδ * cr * ulo := by
    have := mul_le_mul_of_nonneg_right hKδ (mul_pos hcr hulo).le
    rwa [div_mul_cancel₀ _ (mul_pos hcr hulo).ne', ← mul_assoc] at this
  -- the largeness conditions
  have hlog : Tendsto (fun n : ℝ => Kδ * Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hKpos
  have hev : ∀ᶠ n : ℝ in atTop, 1 ≤ n ∧ 8 ≤ Kδ * cr * Real.log n ∧ 1 ≤ Kδ * Real.log n ∧
      32 * π * M ≤ Kδ * cr * Real.log n ∧ 6 / (π * r) ≤ n ∧ N₀ / cr ^ 3 ≤ n ∧
      Kδ * Real.log n / n < 1 / 40 ∧ Kδ * Real.log n / n ≤ 4 * ulo := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (6 / (π * r)),
      eventually_ge_atTop (N₀ / cr ^ 3),
      (hlog.const_mul_atTop hcr).eventually_ge_atTop (max 8 (32 * π * M)),
      hlog.eventually_ge_atTop 1,
      (tendsto_K_log_div (K := Kδ)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40)),
      (tendsto_K_log_div (K := Kδ)).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 4 * ulo))]
      with n h1 h2 h3 h4 h5 h6 h7
    refine ⟨h1, ?_, h5, ?_, h2, h3, h6, h7⟩
    · have := (le_max_left _ _).trans h4
      linarith
    · have := (le_max_right _ _).trans h4
      linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  refine ⟨max n₀ 1, le_max_right _ _, fun {δ n x k F} hn hδ hrx hk hF => ?_⟩
  obtain ⟨h1, h8, hK1, h32, h6, hN, hδ40, hδu⟩ := hn₀ n ((le_max_left _ _).trans hn)
  have hn0 : 0 < n := by linarith
  have hx : xiStar < x := by linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg h1
  have hδ0 : 0 < δ := by
    rw [hδ]
    have : 0 < Real.log n := by
      by_contra h
      push Not at h
      have : Real.log n = 0 := le_antisymm h hlogn
      rw [this, mul_zero] at hK1
      linarith
    positivity
  have hδ1 : δ < 1 / 40 := by rw [hδ]; exact hδ40
  have hmX : cr ≤ mX x := mX_ge hr hcm.le hmcube hrx
  have hη := etaDelta_ge hδ0 (by linarith : δ < 1 / 4)
  have hη' := etaDelta_le hδ0 (by linarith : δ < 1 / 4)
  have hk8 : 8 ≤ k := by
    rw [hk]
    have h6' : 6 ≤ π * r * n := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at h6
    have : xiStar + r ≥ r := by linarith [xiStar_pos]
    nlinarith [mul_le_mul_of_nonneg_left (hrx.trans' (by linarith [xiStar_pos]) : r ≤ x) (mul_pos hpi hn0).le]
  have hmX3 : cr ^ 3 ≤ mX x ^ 3 := pow_le_pow_left₀ hcr.le hmX 3
  have hN' : N₀ ≤ n * mX x ^ 3 := by
    have : N₀ ≤ n * cr ^ 3 := by rwa [div_le_iff₀ (by positivity)] at hN
    exact this.trans (mul_le_mul_of_nonneg_left hmX3 hn0.le)
  have hu₀ : ulo ≤ saddleU₀ (1 / 32) C₃ M M' x := by
    unfold saddleU₀ saddleLength
    rw [← hD, huloeq]
    gcongr
  have hu₀1 : saddleU₀ (1 / 32) C₃ M M' x ≤ 1 := (saddleU₀_le_delta (by norm_num) hx).trans (by norm_num)
  have hudu : etaDelta δ / 4 ≤ saddleU₀ (1 / 32) C₃ M M' x := by
    have : δ / 4 ≤ ulo := by
      rw [hδ]; linarith
    linarith
  have hM8 : 8 * M ≤ n * (etaDelta δ / 4) * mX x := by
    have e1 : δ / π ≤ etaDelta δ := hη
    have e2 : n * (δ / π / 4) * cr ≤ n * (etaDelta δ / 4) * mX x := by
      have : 0 ≤ etaDelta δ / 4 := by linarith [(etaDelta_mem hδ0 (by linarith : δ < 1 / 4)).1]
      gcongr
    have e3 : n * (δ / π / 4) * cr = Kδ * cr * Real.log n / (4 * π) := by
      rw [hδ]; field_simp
    have e4 : 8 * M ≤ Kδ * cr * Real.log n / (4 * π) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨err, herr, hedge⟩ := hdesc (δ := δ) (n := n) (x := x) (k := k) (F := F) hδ0 hδ1 hrx hn0 hk hk8 hF
    hN' hM8 hudu
  refine ⟨err, ?_, hedge⟩
  refine herr.trans ?_
  have hα := alphaX_lt (x := x)
  have hq : Kδ * cr * Real.log n / 8 ≤ π / 2 * n * (etaDelta δ / 4) * slopeX x := by
    have e1 : n * (δ / π / 4) * cr ≤ n * (etaDelta δ / 4) * slopeX x := by
      have : 0 ≤ etaDelta δ / 4 := by linarith [(etaDelta_mem hδ0 (by linarith : δ < 1 / 4)).1]
      have := slopeX_ge hmX
      gcongr
    have e3 : n * (δ / π / 4) * cr = Kδ * cr * Real.log n / (4 * π) := by
      rw [hδ]; field_simp
    have : π / 2 * n * (etaDelta δ / 4) * slopeX x = π / 2 * (n * (etaDelta δ / 4) * slopeX x) := by ring
    rw [this]
    have h3 : Kδ * cr * Real.log n / 8 = π / 2 * (Kδ * cr * Real.log n / (4 * π)) := by field_simp; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left (e3 ▸ e1) (by positivity)
  have hT := htail (n := n) (δ := δ) (K := Kδ) (uu := saddleU₀ (1 / 32) C₃ M M' x)
    (q := π / 2 * n * (etaDelta δ / 4) * slopeX x) (a := alphaX x) h1 hδ hK1 hq (by linarith) hKs hu₀ hu₀1
    (alphaX_ge hmX) hα.le
  have hCm : C / (n * mX x ^ 3) ≤ (C / cr ^ 3) / n := by
    calc C / (n * mX x ^ 3) ≤ C / (n * cr ^ 3) :=
          div_le_div_of_nonneg_left hC (by positivity) (mul_le_mul_of_nonneg_left hmX3 hn0.le)
      _ = (C / cr ^ 3) / n := by field_simp
  calc C / (n * mX x ^ 3) + _ ≤ (C / cr ^ 3) / n + Ct / n := add_le_add hCm hT
    _ = (C / cr ^ 3 + Ct) / n := by ring

/-! ### General-weight clean descent error (`D : UpperDatum`) -/

/-- **General-weight descent with `O(1/n)` error**, for `K_δ ≥ K_*(D, r)` (`B = 1`)
(`cts:SDV-upper`, `ctu:upper-transfer`). -/
theorem e3_descent_cleanOf (D : UpperDatum) (r : ℝ) (hr : 0 < r) :
    ∃ Kstar Cerr : ℝ, 0 < Kstar ∧ 0 ≤ Cerr ∧ ∀ Kδ : ℝ, Kstar ≤ Kδ → ∃ n₀ : ℝ, 1 ≤ n₀ ∧
      ∀ {δ n x k : ℝ} {F : ℂ → ℂ}, n₀ ≤ n → δ = Kδ * Real.log n / n → xiStar + r ≤ x → k = 4 * π * n * x / 3 →
        CombData 1 F →
        ∃ err : ℝ, |err| ≤ Cerr / n ∧
          edgeIntegral edgePhi0Blaschke x n (AampOf D δ F k) =
            ((2 * ‖AampOf D δ F k (bX x)‖ * √(2 * π / (n * alphaX x)) *
              (Real.cos (n * (edgePhi0Blaschke (bX x)).im + k * edgeV x - π / 2 +
                Complex.arg (AampOf D δ F k (bX x))) + err) : ℝ) : ℂ) := by
  obtain ⟨k₀, C₃, M, M', N₀, C, c₁, K₀, hk₀8, hC₃, hM, hM', hN₀, hC, hc₁, hK₀, hdesc⟩ :=
    e3_descentOf D r 1 hr zero_le_one
  obtain ⟨cm, hcm, hmcube⟩ := sdv_uniform_mX_cubed
  set cr : ℝ := cm * min 1 (r ^ (3 / 2 : ℝ)) with hcrdef
  have hcr : 0 < cr := mul_pos hcm (lt_min one_pos (Real.rpow_pos_of_pos hr _))
  set Ds : ℝ := saddleScaleD (1 / 32) C₃ M M' with hD
  have hD0 : 0 < Ds := saddleScaleD_pos C₃ M M' (by norm_num)
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  set ulo : ℝ := Ds * cr / √2 with huloeq
  have hulo : 0 < ulo := by positivity
  obtain ⟨Ct, hCt0, htail⟩ := tail_bound hc₁ hcr hulo
  have hpi := Real.pi_pos
  refine ⟨24 / (cr * ulo), C / cr ^ 3 + Ct, by positivity, by positivity, fun Kδ hKδ => ?_⟩
  have hKpos : 0 < Kδ := lt_of_lt_of_le (by positivity) hKδ
  have hKs : 24 ≤ Kδ * cr * ulo := by
    have := mul_le_mul_of_nonneg_right hKδ (mul_pos hcr hulo).le
    rwa [div_mul_cancel₀ _ (mul_pos hcr hulo).ne', ← mul_assoc] at this
  have hlog : Tendsto (fun n : ℝ => Kδ * Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hKpos
  have hev : ∀ᶠ n : ℝ in atTop, 1 ≤ n ∧ 8 ≤ Kδ * cr * Real.log n ∧ 1 ≤ Kδ * Real.log n ∧
      32 * π * M ≤ Kδ * cr * Real.log n ∧ 3 * k₀ / (4 * π * r) ≤ n ∧ N₀ / cr ^ 3 ≤ n ∧
      Kδ * Real.log n / n < 1 / 40 ∧ Kδ * Real.log n / n ≤ 4 * ulo := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (3 * k₀ / (4 * π * r)),
      eventually_ge_atTop (N₀ / cr ^ 3),
      (hlog.const_mul_atTop hcr).eventually_ge_atTop (max 8 (32 * π * M)),
      hlog.eventually_ge_atTop 1,
      (tendsto_K_log_div (K := Kδ)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40)),
      (tendsto_K_log_div (K := Kδ)).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 4 * ulo))]
      with n h1 h2 h3 h4 h5 h6 h7
    refine ⟨h1, ?_, h5, ?_, h2, h3, h6, h7⟩
    · have := (le_max_left _ _).trans h4; linarith
    · have := (le_max_right _ _).trans h4; linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  refine ⟨max n₀ 1, le_max_right _ _, fun {δ n x k F} hn hδ hrx hk hF => ?_⟩
  obtain ⟨h1, h8, hK1, h32, hkbound, hN, hδ40, hδu⟩ := hn₀ n ((le_max_left _ _).trans hn)
  have hn0 : 0 < n := by linarith
  have hx : xiStar < x := by linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg h1
  have hδ0 : 0 < δ := by
    rw [hδ]
    have : 0 < Real.log n := by
      by_contra h; push Not at h
      have : Real.log n = 0 := le_antisymm h hlogn
      rw [this, mul_zero] at hK1; linarith
    positivity
  have hδ1 : δ < 1 / 40 := by rw [hδ]; exact hδ40
  have hmX : cr ≤ mX x := mX_ge hr hcm.le hmcube hrx
  have hη := etaDelta_ge hδ0 (by linarith : δ < 1 / 4)
  have hη' := etaDelta_le hδ0 (by linarith : δ < 1 / 4)
  have hk_ge : k₀ ≤ k := by
    rw [hk]
    have h6' : 3 * k₀ ≤ 4 * π * r * n := by
      rw [div_le_iff₀ (by positivity)] at hkbound; linarith
    have hrx' : r ≤ x := by linarith [xiStar_pos]
    have hmul : 4 * π * r * n ≤ 4 * π * n * x := by
      nlinarith [mul_le_mul_of_nonneg_left hrx' (mul_pos (by positivity : (0 : ℝ) < 4 * π) hn0).le]
    linarith
  have hmX3 : cr ^ 3 ≤ mX x ^ 3 := pow_le_pow_left₀ hcr.le hmX 3
  have hN' : N₀ ≤ n * mX x ^ 3 := by
    have : N₀ ≤ n * cr ^ 3 := by rwa [div_le_iff₀ (by positivity)] at hN
    exact this.trans (mul_le_mul_of_nonneg_left hmX3 hn0.le)
  have hu₀ : ulo ≤ saddleU₀ (1 / 32) C₃ M M' x := by
    unfold saddleU₀ saddleLength; rw [← hD, huloeq]; gcongr
  have hu₀1 : saddleU₀ (1 / 32) C₃ M M' x ≤ 1 := (saddleU₀_le_delta (by norm_num) hx).trans (by norm_num)
  have hudu : etaDelta δ / 4 ≤ saddleU₀ (1 / 32) C₃ M M' x := by
    have : δ / 4 ≤ ulo := by rw [hδ]; linarith
    linarith
  have hM8 : 8 * M ≤ n * (etaDelta δ / 4) * mX x := by
    have e2 : n * (δ / π / 4) * cr ≤ n * (etaDelta δ / 4) * mX x := by
      have : 0 ≤ etaDelta δ / 4 := by linarith [(etaDelta_mem hδ0 (by linarith : δ < 1 / 4)).1]
      gcongr
    have e3 : n * (δ / π / 4) * cr = Kδ * cr * Real.log n / (4 * π) := by rw [hδ]; field_simp
    have e4 : 8 * M ≤ Kδ * cr * Real.log n / (4 * π) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨err, herr, hedge⟩ := hdesc (δ := δ) (n := n) (x := x) (k := k) (F := F) hδ0 hδ1 hrx hn0 hk hk_ge hF
    hN' hM8 hudu
  refine ⟨err, ?_, hedge⟩
  refine herr.trans ?_
  have hα := alphaX_lt (x := x)
  have hq : Kδ * cr * Real.log n / 8 ≤ π / 2 * n * (etaDelta δ / 4) * slopeX x := by
    have e1 : n * (δ / π / 4) * cr ≤ n * (etaDelta δ / 4) * slopeX x := by
      have : 0 ≤ etaDelta δ / 4 := by linarith [(etaDelta_mem hδ0 (by linarith : δ < 1 / 4)).1]
      have := slopeX_ge hmX; gcongr
    have e3 : n * (δ / π / 4) * cr = Kδ * cr * Real.log n / (4 * π) := by rw [hδ]; field_simp
    have : π / 2 * n * (etaDelta δ / 4) * slopeX x = π / 2 * (n * (etaDelta δ / 4) * slopeX x) := by ring
    rw [this]
    have h3 : Kδ * cr * Real.log n / 8 = π / 2 * (Kδ * cr * Real.log n / (4 * π)) := by field_simp; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left (e3 ▸ e1) (by positivity)
  have hT := htail (n := n) (δ := δ) (K := Kδ) (uu := saddleU₀ (1 / 32) C₃ M M' x)
    (q := π / 2 * n * (etaDelta δ / 4) * slopeX x) (a := alphaX x) h1 hδ hK1 hq (by linarith) hKs hu₀ hu₀1
    (alphaX_ge hmX) hα.le
  have hCm : C / (n * mX x ^ 3) ≤ (C / cr ^ 3) / n := by
    calc C / (n * mX x ^ 3) ≤ C / (n * cr ^ 3) :=
          div_le_div_of_nonneg_left hC (by positivity) (mul_le_mul_of_nonneg_left hmX3 hn0.le)
      _ = (C / cr ^ 3) / n := by field_simp
  calc C / (n * mX x ^ 3) + _ ≤ (C / cr ^ 3) / n + Ct / n := add_le_add hCm hT
    _ = (C / cr ^ 3 + Ct) / n := by ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
