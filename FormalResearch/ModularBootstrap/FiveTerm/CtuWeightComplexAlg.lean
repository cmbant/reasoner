module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuWeightShift

/-!
# Algebra for the locally holomorphic clause of `ctu:weight`

`assembleC`: a three-factor product `A B C` with `A = 1 + aa + eA`, `B = q (1 + bb) + eB`, `C = 1 + cc + eC`
(`aa, bb, cc = O(δ)`, `eA, eB, eC = O(δ²)`, `‖q‖ ≤ 1`, `δ ≤ 1`) differs from `q (1 + aa + bb + cc)` by `O(δ²)`.
`kappa_bounds`: the real expansion of `1 - √(1-u) - u/2` used for the exponential factor.
-/

@[expose] public section

open Real

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexAlg

/-- The constant of `assembleC`. -/
noncomputable def assembleConst (Ma Mb Mc KA KB KC : ℝ) : ℝ :=
  Ma * Mb + Ma * Mc + Mb * Mc + Ma * Mb * Mc + KA * (1 + Mb + KB) * (1 + Mc + KC) +
    (1 + Ma) * KB * (1 + Mc + KC) + (1 + Ma) * (1 + Mb) * KC

lemma assembleC {A B C q aa bb cc eA eB eC : ℂ} {δ Ma Mb Mc KA KB KC : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc)
    (hKA : 0 ≤ KA) (hKB : 0 ≤ KB) (hKC : 0 ≤ KC)
    (hA : A = 1 + aa + eA) (hB : B = q * (1 + bb) + eB) (hC : C = 1 + cc + eC)
    (hq : ‖q‖ ≤ 1) (ha : ‖aa‖ ≤ Ma * δ) (hb : ‖q * bb‖ ≤ Mb * δ) (hc : ‖cc‖ ≤ Mc * δ)
    (heA : ‖eA‖ ≤ KA * δ ^ 2) (heB : ‖eB‖ ≤ KB * δ ^ 2) (heC : ‖eC‖ ≤ KC * δ ^ 2) :
    ‖A * B * C - q * (1 + (aa + bb + cc))‖ ≤ assembleConst Ma Mb Mc KA KB KC * δ ^ 2 := by
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have hδ3 : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hid : A * B * C - q * (1 + (aa + bb + cc)) =
      eA * B * C + (1 + aa) * eB * C + (1 + aa) * (q * (1 + bb)) * eC +
        (q * aa * bb + q * aa * cc + q * bb * cc + q * aa * bb * cc) := by
    rw [hA, hB, hC]; ring
  rw [hid]
  have hA1 : ‖1 + aa‖ ≤ 1 + Ma := by
    calc ‖1 + aa‖ ≤ ‖(1 : ℂ)‖ + ‖aa‖ := norm_add_le _ _
      _ ≤ 1 + Ma := by rw [norm_one]; nlinarith
  have hB1 : ‖q * (1 + bb)‖ ≤ 1 + Mb := by
    rw [mul_add, mul_one]
    calc ‖q + q * bb‖ ≤ ‖q‖ + ‖q * bb‖ := norm_add_le _ _
      _ ≤ 1 + Mb := by nlinarith
  have hB : ‖B‖ ≤ 1 + Mb + KB := by
    rw [hB]
    calc ‖q * (1 + bb) + eB‖ ≤ ‖q * (1 + bb)‖ + ‖eB‖ := norm_add_le _ _
      _ ≤ 1 + Mb + KB := by nlinarith
  have hC : ‖C‖ ≤ 1 + Mc + KC := by
    rw [hC]
    calc ‖1 + cc + eC‖ ≤ ‖1 + cc‖ + ‖eC‖ := norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖cc‖) + ‖eC‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 1 + Mc + KC := by rw [norm_one]; nlinarith
  have t1 : ‖eA * B * C‖ ≤ KA * (1 + Mb + KB) * (1 + Mc + KC) * δ ^ 2 := by
    rw [norm_mul, norm_mul]
    calc ‖eA‖ * ‖B‖ * ‖C‖ ≤ (KA * δ ^ 2) * (1 + Mb + KB) * (1 + Mc + KC) := by gcongr
      _ = _ := by ring
  have t2 : ‖(1 + aa) * eB * C‖ ≤ (1 + Ma) * KB * (1 + Mc + KC) * δ ^ 2 := by
    rw [norm_mul, norm_mul]
    calc ‖1 + aa‖ * ‖eB‖ * ‖C‖ ≤ (1 + Ma) * (KB * δ ^ 2) * (1 + Mc + KC) := by gcongr
      _ = _ := by ring
  have t3 : ‖(1 + aa) * (q * (1 + bb)) * eC‖ ≤ (1 + Ma) * (1 + Mb) * KC * δ ^ 2 := by
    rw [norm_mul, norm_mul]
    calc ‖1 + aa‖ * ‖q * (1 + bb)‖ * ‖eC‖ ≤ (1 + Ma) * (1 + Mb) * (KC * δ ^ 2) := by gcongr
      _ = _ := by ring
  have t4 : ‖q * aa * bb + q * aa * cc + q * bb * cc + q * aa * bb * cc‖ ≤
      (Ma * Mb + Ma * Mc + Mb * Mc + Ma * Mb * Mc) * δ ^ 2 := by
    have p1 : ‖q * aa * bb‖ ≤ Ma * Mb * δ ^ 2 := by
      have : q * aa * bb = aa * (q * bb) := by ring
      rw [this, norm_mul]
      calc ‖aa‖ * ‖q * bb‖ ≤ (Ma * δ) * (Mb * δ) := by gcongr
        _ = _ := by ring
    have p2 : ‖q * aa * cc‖ ≤ Ma * Mc * δ ^ 2 := by
      rw [norm_mul, norm_mul]
      calc ‖q‖ * ‖aa‖ * ‖cc‖ ≤ 1 * (Ma * δ) * (Mc * δ) := by gcongr
        _ = _ := by ring
    have p3 : ‖q * bb * cc‖ ≤ Mb * Mc * δ ^ 2 := by
      rw [norm_mul]
      calc ‖q * bb‖ * ‖cc‖ ≤ (Mb * δ) * (Mc * δ) := by gcongr
        _ = _ := by ring
    have p4 : ‖q * aa * bb * cc‖ ≤ Ma * Mb * Mc * δ ^ 2 := by
      have : q * aa * bb * cc = aa * (q * bb) * cc := by ring
      rw [this, norm_mul, norm_mul]
      calc ‖aa‖ * ‖q * bb‖ * ‖cc‖ ≤ (Ma * δ) * (Mb * δ) * (Mc * δ) := by gcongr
        _ = Ma * Mb * Mc * δ ^ 3 := by ring
        _ ≤ Ma * Mb * Mc * δ ^ 2 := by gcongr
    calc _ ≤ ‖q * aa * bb + q * aa * cc + q * bb * cc‖ + ‖q * aa * bb * cc‖ := norm_add_le _ _
      _ ≤ (‖q * aa * bb + q * aa * cc‖ + ‖q * bb * cc‖) + ‖q * aa * bb * cc‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ((‖q * aa * bb‖ + ‖q * aa * cc‖) + ‖q * bb * cc‖) + ‖q * aa * bb * cc‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ _ := by nlinarith
  calc _ ≤ ‖eA * B * C + (1 + aa) * eB * C + (1 + aa) * (q * (1 + bb)) * eC‖ +
        ‖q * aa * bb + q * aa * cc + q * bb * cc + q * aa * bb * cc‖ := norm_add_le _ _
    _ ≤ (‖eA * B * C + (1 + aa) * eB * C‖ + ‖(1 + aa) * (q * (1 + bb)) * eC‖) +
        ‖q * aa * bb + q * aa * cc + q * bb * cc + q * aa * bb * cc‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ((‖eA * B * C‖ + ‖(1 + aa) * eB * C‖) + ‖(1 + aa) * (q * (1 + bb)) * eC‖) +
        ‖q * aa * bb + q * aa * cc + q * bb * cc + q * aa * bb * cc‖ := by gcongr; exact norm_add_le _ _
    _ ≤ assembleConst Ma Mb Mc KA KB KC * δ ^ 2 := by unfold assembleConst; nlinarith

/-- Real expansion of `1 - √(1-u) - u/2` for `0 ≤ u ≤ 1/2`. -/
lemma kappa_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    0 ≤ 1 - √(1 - u) - u / 2 ∧ 1 - √(1 - u) - u / 2 ≤ 2 * u ^ 2 / 9 ∧
      0 ≤ (1 - √(1 - u) - u / 2) - u ^ 2 / 8 ∧ (1 - √(1 - u) - u / 2) - u ^ 2 / 8 ≤ 4 * u ^ 3 / 27 := by
  set rad : ℝ := √(1 - u) with hrad
  have hrad_ge : 1 / 2 ≤ rad := by
    rw [hrad, Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hrad_le1 : rad ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hrad_sq : rad ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hne : 1 + rad ≠ 0 := by linarith
  have h1rad : 1 - rad = u / (1 + rad) := by
    have hmul : (1 - rad) * (1 + rad) = u := by
      have : (1 - rad) * (1 + rad) = 1 - rad ^ 2 := by ring
      linarith only [this, hrad_sq]
    exact eq_div_of_mul_eq hne hmul
  have hdiff_id : 1 - rad - u / 2 = u ^ 2 / (2 * (1 + rad) ^ 2) := by
    rw [h1rad]
    have : u / (1 + rad) - u / 2 = u * (1 - rad) / (2 * (1 + rad)) := by
      field_simp [hne]; ring
    rw [this, h1rad]; field_simp [hne]
  have hη3_id : 1 - rad - u / 2 - u ^ 2 / 8 = u ^ 3 * (3 + rad) / (8 * (1 + rad) ^ 3) := by
    rw [hdiff_id]
    have hnum : 4 - (1 + rad) ^ 2 = (1 - rad) * (3 + rad) := by ring
    calc u ^ 2 / (2 * (1 + rad) ^ 2) - u ^ 2 / 8
        = u ^ 2 * (4 - (1 + rad) ^ 2) / (8 * (1 + rad) ^ 2) := by field_simp [hne]; ring
      _ = u ^ 2 * ((1 - rad) * (3 + rad)) / (8 * (1 + rad) ^ 2) := by rw [hnum]
      _ = u ^ 3 * (3 + rad) / (8 * (1 + rad) ^ 3) := by rw [h1rad]; field_simp [hne]
  refine ⟨by rw [hdiff_id]; positivity, ?_, by rw [hη3_id]; positivity, ?_⟩
  · rw [hdiff_id]
    have h1 : (3 / 2 : ℝ) ^ 2 ≤ (1 + rad) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    calc u ^ 2 / (2 * (1 + rad) ^ 2) ≤ u ^ 2 / (2 * (3 / 2 : ℝ) ^ 2) := by gcongr
      _ = 2 * u ^ 2 / 9 := by ring
  · rw [hη3_id]
    have h2 : (3 / 2 : ℝ) ^ 3 ≤ (1 + rad) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hfrac : (3 + rad) / (8 * (1 + rad) ^ 3) ≤ 4 / (8 * (3 / 2 : ℝ) ^ 3) :=
      div_le_div₀ (by norm_num) (by linarith) (by positivity) (by linarith)
    calc u ^ 3 * (3 + rad) / (8 * (1 + rad) ^ 3) = u ^ 3 * ((3 + rad) / (8 * (1 + rad) ^ 3)) := by ring
      _ ≤ u ^ 3 * (4 / (8 * (3 / 2 : ℝ) ^ 3)) := by gcongr
      _ = 4 * u ^ 3 / 27 := by ring

end FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexAlg
