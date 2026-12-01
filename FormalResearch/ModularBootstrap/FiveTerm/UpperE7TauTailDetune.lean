module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6PairLog
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Pot

/-!
# FIVE-U package E7, part 92: the detuning of one pair factor, with its `x`-derivative (`TauTailReg`)

For `χ ≥ 0`, `|ε| ≤ 1/8`, `S = sin(πε/2)`, the exact identity (`blaschkePairQ_eq`, `realLogT_eq`), for `x ≠ χ`, `x + χ > 0`:
`log Q(χ, ε, x) - 2 realLogT x χ = g_S(π(x-χ)/2) + g_S(π(x+χ)/2)`, `g_S(z) = log(1 + S²/sinh² z) - log(1 - S²/cosh² z)`.
`pair_detune`: if `z₀ ≤ π|x - χ|/2` and `z₀ ≤ π(x+χ)/2` the function `x' ↦ log Q(χ, ε, x') - 2 realLogT x' χ` has a derivative
`pairDetD χ ε x` at `x`, and both the function and the derivative are at most `C(z₀) ε²` in absolute value.  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb

/-- `g_S(z) = log(1 + S²/sinh² z) - log(1 - S²/cosh² z)`. -/
noncomputable def gS (S z : ℝ) : ℝ :=
  Real.log (1 + S ^ 2 / Real.sinh z ^ 2) - Real.log (1 - S ^ 2 / Real.cosh z ^ 2)

/-- `g_S'(z)`. -/
noncomputable def gSd (S z : ℝ) : ℝ :=
  -(2 * S ^ 2 * Real.cosh z / (Real.sinh z * (Real.sinh z ^ 2 + S ^ 2))) -
    2 * S ^ 2 * Real.sinh z / (Real.cosh z * (Real.cosh z ^ 2 - S ^ 2))

lemma hasDerivAt_gS {S z : ℝ} (hz : z ≠ 0) (hS : S ^ 2 < 1) : HasDerivAt (gS S) (gSd S z) z := by
  have hsh : Real.sinh z ≠ 0 := Real.sinh_ne_zero.mpr hz
  have hch : 0 < Real.cosh z := Real.cosh_pos z
  have hch1 : 1 ≤ Real.cosh z := Real.one_le_cosh z
  have hc2 : 0 < Real.cosh z ^ 2 - S ^ 2 := by nlinarith
  have hsq : 0 < Real.sinh z ^ 2 := by positivity
  have hs2 : 0 < Real.sinh z ^ 2 + S ^ 2 := by positivity
  have hdsh : HasDerivAt (fun t => Real.sinh t ^ 2) (2 * Real.sinh z * Real.cosh z) z := by
    have := (Real.hasDerivAt_sinh z).mul (Real.hasDerivAt_sinh z)
    convert this using 1
    · funext t; simp [pow_two]
    · ring
  have hdch : HasDerivAt (fun t => Real.cosh t ^ 2) (2 * Real.cosh z * Real.sinh z) z := by
    have := (Real.hasDerivAt_cosh z).mul (Real.hasDerivAt_cosh z)
    convert this using 1
    · funext t; simp [pow_two]
    · ring
  have h1 : HasDerivAt (fun t => 1 + S ^ 2 / Real.sinh t ^ 2)
      (-(S ^ 2 * (2 * Real.sinh z * Real.cosh z) / (Real.sinh z ^ 2) ^ 2)) z := by
    have := ((hasDerivAt_const z (S ^ 2)).div hdsh hsq.ne').const_add 1
    convert this using 1
    ring
  have h2 : HasDerivAt (fun t => 1 - S ^ 2 / Real.cosh t ^ 2)
      (S ^ 2 * (2 * Real.cosh z * Real.sinh z) / (Real.cosh z ^ 2) ^ 2) z := by
    have := ((hasDerivAt_const z (S ^ 2)).div hdch (by positivity)).const_sub 1
    convert this using 1
    ring
  have p1 : 1 + S ^ 2 / Real.sinh z ^ 2 ≠ 0 := by positivity
  have p2 : 1 - S ^ 2 / Real.cosh z ^ 2 ≠ 0 := by
    have : S ^ 2 / Real.cosh z ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hd := (h1.log p1).sub (h2.log p2)
  refine hd.congr_deriv ?_
  unfold gSd
  have e1 : 1 + S ^ 2 / Real.sinh z ^ 2 = (Real.sinh z ^ 2 + S ^ 2) / Real.sinh z ^ 2 := by field_simp
  have e2 : 1 - S ^ 2 / Real.cosh z ^ 2 = (Real.cosh z ^ 2 - S ^ 2) / Real.cosh z ^ 2 := by field_simp
  rw [e1, e2]
  field_simp

/-- Size of `g_S` for `|z| ≥ z₀`, `S² ≤ 1/2`. -/
lemma gS_bound {S z z0 : ℝ} (hz0 : 0 < z0) (hz : z0 ≤ |z|) (hS : S ^ 2 ≤ 1 / 2) :
    |gS S z| ≤ (2 / Real.sinh z0 ^ 2 + 2 / Real.sinh z0 ^ 3 + 4) * S ^ 2 := by
  have hs0 : 0 < Real.sinh z0 := Real.sinh_pos_iff.mpr hz0
  have hsu : Real.sinh z0 ≤ |Real.sinh z| := by
    rw [Real.abs_sinh]; exact Real.sinh_le_sinh.mpr hz
  have hch1 : 1 ≤ Real.cosh z := Real.one_le_cosh z
  have hS0 : 0 ≤ S ^ 2 := sq_nonneg S
  have hsq : Real.sinh z0 ^ 2 ≤ Real.sinh z ^ 2 := by
    rw [← sq_abs (Real.sinh z)]; exact pow_le_pow_left₀ hs0.le hsu 2
  have hsqp : 0 < Real.sinh z ^ 2 := lt_of_lt_of_le (by positivity) hsq
  have hA : S ^ 2 / Real.sinh z ^ 2 ≤ S ^ 2 / Real.sinh z0 ^ 2 :=
    div_le_div_of_nonneg_left hS0 (by positivity) hsq
  have hc2' : 1 ≤ Real.cosh z ^ 2 := one_le_pow₀ hch1
  have hB : S ^ 2 / Real.cosh z ^ 2 ≤ S ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left hc2' hS0]
  have hB1 : S ^ 2 / Real.cosh z ^ 2 ≤ 1 / 2 := hB.trans hS
  have hB0 : 0 ≤ S ^ 2 / Real.cosh z ^ 2 := by positivity
  have hA0 : 0 ≤ S ^ 2 / Real.sinh z ^ 2 := by positivity
  obtain ⟨l1, l2⟩ := log_one_add_le hA0
  obtain ⟨n1, n2⟩ := neg_log_one_sub_le hB0 hB1
  have hpos : 0 ≤ gS S z := by unfold gS; linarith
  rw [abs_of_nonneg hpos]
  unfold gS
  have h4 : S ^ 2 / Real.sinh z0 ^ 2 = 1 / Real.sinh z0 ^ 2 * S ^ 2 := by ring
  have h5 : 0 ≤ 1 / Real.sinh z0 ^ 2 := by positivity
  have h3 : 0 ≤ 1 / Real.sinh z0 ^ 3 := by positivity
  have h6 : 2 / Real.sinh z0 ^ 2 + 2 / Real.sinh z0 ^ 3 + 4 =
      2 * (1 / Real.sinh z0 ^ 2) + 2 * (1 / Real.sinh z0 ^ 3) + 4 := by ring
  rw [h6]
  nlinarith [mul_nonneg h5 hS0, mul_nonneg h3 hS0]

/-- Size of `g_S'` for `|z| ≥ z₀`, `S² ≤ 1/2`. -/
lemma gSd_bound {S z z0 : ℝ} (hz0 : 0 < z0) (hz : z0 ≤ |z|) (hS : S ^ 2 ≤ 1 / 2) :
    |gSd S z| ≤ (2 / Real.sinh z0 ^ 2 + 2 / Real.sinh z0 ^ 3 + 4) * S ^ 2 := by
  have hs0 : 0 < Real.sinh z0 := Real.sinh_pos_iff.mpr hz0
  have hsu : Real.sinh z0 ≤ |Real.sinh z| := by
    rw [Real.abs_sinh]; exact Real.sinh_le_sinh.mpr hz
  have hsh : 0 < |Real.sinh z| := hs0.trans_le hsu
  have hshz : Real.sinh z ≠ 0 := abs_pos.mp hsh
  have hch1 : 1 ≤ Real.cosh z := Real.one_le_cosh z
  have hchp : 0 < Real.cosh z := by linarith
  have hS0 : 0 ≤ S ^ 2 := sq_nonneg S
  have hsq : Real.sinh z0 ^ 2 ≤ |Real.sinh z| ^ 2 := pow_le_pow_left₀ hs0.le hsu 2
  have hs2 : Real.sinh z ^ 2 = |Real.sinh z| ^ 2 := (sq_abs _).symm
  have hcs : |Real.sinh z| ≤ Real.cosh z := by
    rw [Real.abs_sinh, ← Real.cosh_abs z]; exact (Real.sinh_lt_cosh |z|).le
  have hcsh : Real.cosh z ≤ |Real.sinh z| + 1 := by
    rw [Real.abs_sinh, ← Real.cosh_abs z]
    have h1 := Real.cosh_eq |z|
    have h2 := Real.sinh_eq |z|
    have h3 : Real.exp (-|z|) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith [abs_nonneg z]
    linarith
  have hq2 : 1 / 2 ≤ Real.cosh z ^ 2 - S ^ 2 := by nlinarith
  have hq : 0 < Real.cosh z ^ 2 - S ^ 2 := by linarith
  have hspos : 0 < Real.sinh z ^ 2 + S ^ 2 := by rw [hs2]; positivity
  -- first term
  have hsc : |Real.sinh z| ^ 3 ≤ |Real.sinh z| * (Real.sinh z ^ 2 + S ^ 2) := by
    rw [hs2]; nlinarith [mul_nonneg hsh.le hS0]
  have e1 : |Real.sinh z| ≤ 1 / Real.sinh z0 ^ 2 * |Real.sinh z| ^ 3 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hsq hsh.le]
  have e2 : 1 ≤ 1 / Real.sinh z0 ^ 3 * |Real.sinh z| ^ 3 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hs0.le hsu 3]
  have hcbound : Real.cosh z ≤ (1 / Real.sinh z0 ^ 2 + 1 / Real.sinh z0 ^ 3) * |Real.sinh z| ^ 3 := by
    linarith only [hcsh, e1, e2]
  have T1 : |2 * S ^ 2 * Real.cosh z / (Real.sinh z * (Real.sinh z ^ 2 + S ^ 2))| ≤
      2 * S ^ 2 * (1 / Real.sinh z0 ^ 2 + 1 / Real.sinh z0 ^ 3) := by
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * S ^ 2 * Real.cosh z), abs_mul,
      abs_of_pos hspos, div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hcbound (by positivity : 0 ≤ 2 * S ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hsc
      (by positivity : 0 ≤ 2 * S ^ 2 * (1 / Real.sinh z0 ^ 2 + 1 / Real.sinh z0 ^ 3))
    nlinarith only [h1, h2]
  have T2 : |2 * S ^ 2 * Real.sinh z / (Real.cosh z * (Real.cosh z ^ 2 - S ^ 2))| ≤ 4 * S ^ 2 := by
    rw [abs_div, abs_mul (Real.cosh z), abs_of_pos hchp, abs_of_pos hq,
      abs_mul (2 * S ^ 2), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * S ^ 2),
      div_le_iff₀ (by positivity)]
    have hh : 2 * S ^ 2 * |Real.sinh z| ≤ 2 * S ^ 2 * Real.cosh z :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have h9 : Real.cosh z * (1 / 2) ≤ Real.cosh z * (Real.cosh z ^ 2 - S ^ 2) :=
      mul_le_mul_of_nonneg_left hq2 hchp.le
    have h10 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ 4 * S ^ 2)
    linarith only [hh, h10]
  unfold gSd
  rw [show -(2 * S ^ 2 * Real.cosh z / (Real.sinh z * (Real.sinh z ^ 2 + S ^ 2))) -
      2 * S ^ 2 * Real.sinh z / (Real.cosh z * (Real.cosh z ^ 2 - S ^ 2)) =
      -(2 * S ^ 2 * Real.cosh z / (Real.sinh z * (Real.sinh z ^ 2 + S ^ 2)) +
        2 * S ^ 2 * Real.sinh z / (Real.cosh z * (Real.cosh z ^ 2 - S ^ 2))) by ring, abs_neg]
  refine (abs_add_le _ _).trans ?_
  have h7 : 2 / Real.sinh z0 ^ 2 + 2 / Real.sinh z0 ^ 3 + 4 =
      2 * (1 / Real.sinh z0 ^ 2 + 1 / Real.sinh z0 ^ 3) + 4 := by ring
  rw [h7]
  linarith only [T1, T2]


lemma logPhi {S z : ℝ} (hz : z ≠ 0) (hS : S ^ 2 < 1) :
    Real.log ((Real.sinh z ^ 2 + S ^ 2) / (Real.cosh z ^ 2 - S ^ 2)) = gS S z + 2 * Real.log |Real.tanh z| := by
  have hsh : Real.sinh z ≠ 0 := Real.sinh_ne_zero.mpr hz
  have hch : 0 < Real.cosh z := Real.cosh_pos z
  have hch1 : 1 ≤ Real.cosh z := Real.one_le_cosh z
  have hc2 : 0 < Real.cosh z ^ 2 - S ^ 2 := by nlinarith
  have hsq : 0 < Real.sinh z ^ 2 := by positivity
  have hs2 : 0 < Real.sinh z ^ 2 + S ^ 2 := by positivity
  have e1 : 1 + S ^ 2 / Real.sinh z ^ 2 = (Real.sinh z ^ 2 + S ^ 2) / Real.sinh z ^ 2 := by field_simp
  have e2 : 1 - S ^ 2 / Real.cosh z ^ 2 = (Real.cosh z ^ 2 - S ^ 2) / Real.cosh z ^ 2 := by field_simp
  have e3 : 2 * Real.log |Real.tanh z| = Real.log (Real.sinh z ^ 2) - Real.log (Real.cosh z ^ 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hch, Real.log_div (abs_ne_zero.mpr hsh) hch.ne',
      ← sq_abs (Real.sinh z), Real.log_pow, Real.log_pow]
    push_cast; ring
  unfold gS
  rw [e1, e2, e3, Real.log_div hs2.ne' hsq.ne', Real.log_div hc2.ne' (by positivity), Real.log_div hs2.ne' hc2.ne']
  ring

lemma sin_sq_le {ε : ℝ} (hε : |ε| ≤ 1 / 8) : Real.sin (π * ε / 2) ^ 2 ≤ π ^ 2 / 4 * ε ^ 2 ∧
    Real.sin (π * ε / 2) ^ 2 ≤ 1 / 2 := by
  have hpi := Real.pi_pos
  have h1 : |Real.sin (π * ε / 2)| ≤ |π * ε / 2| := Real.abs_sin_le_abs
  have h2 : Real.sin (π * ε / 2) ^ 2 ≤ (π * ε / 2) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs (π * ε / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  refine ⟨by nlinarith, ?_⟩
  have h3 : |π * ε / 2| ≤ π / 16 := by
    rw [abs_div, abs_mul, abs_of_pos hpi]
    have : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
    rw [this]; nlinarith [Real.pi_lt_four]
  have h4 : (π * ε / 2) ^ 2 ≤ (π / 16) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  nlinarith [Real.pi_lt_four]

lemma pairDet_eq {χ ε x : ℝ} (hx : x ≠ χ) (hs : 0 < x + χ) (hε : |ε| ≤ 1 / 8) :
    Real.log (blaschkePairQ χ ε x) - 2 * realLogT x χ =
      gS (Real.sin (π * ε / 2)) (π * (x - χ) / 2) + gS (Real.sin (π * ε / 2)) (π * (x + χ) / 2) := by
  have hpi := Real.pi_pos
  set S := Real.sin (π * ε / 2) with hSdef
  have hS : S ^ 2 < 1 := by have := (sin_sq_le hε).2; linarith
  have hz1 : π * (x - χ) / 2 ≠ 0 := by
    have : x - χ ≠ 0 := sub_ne_zero.mpr hx
    positivity
  have hz2 : π * (x + χ) / 2 ≠ 0 := by positivity
  have hch : ∀ z : ℝ, 0 < Real.cosh z ^ 2 - S ^ 2 := fun z => by
    have := Real.one_le_cosh z; nlinarith
  have hA1 : 0 < (Real.sinh (π * (x - χ) / 2) ^ 2 + S ^ 2) / (Real.cosh (π * (x - χ) / 2) ^ 2 - S ^ 2) := by
    have : 0 < Real.sinh (π * (x - χ) / 2) ^ 2 := by
      have := Real.sinh_ne_zero.mpr hz1; positivity
    exact div_pos (by positivity) (hch _)
  have hA2 : 0 < (Real.sinh (π * (x + χ) / 2) ^ 2 + S ^ 2) / (Real.cosh (π * (x + χ) / 2) ^ 2 - S ^ 2) := by
    have : 0 < Real.sinh (π * (x + χ) / 2) ^ 2 := by
      have := Real.sinh_ne_zero.mpr hz2; positivity
    exact div_pos (by positivity) (hch _)
  have ht1 : Real.tanh (π * (x - χ) / 2) ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_ne_zero (Real.sinh_ne_zero.mpr hz1) (Real.cosh_pos _).ne'
  have ht2 : Real.tanh (π * (x + χ) / 2) ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_ne_zero (Real.sinh_ne_zero.mpr hz2) (Real.cosh_pos _).ne'
  rw [blaschkePairQ_eq, Real.log_mul hA1.ne' hA2.ne', logPhi hz1 hS, logPhi hz2 hS, realLogT_eq,
    abs_mul, Real.log_mul (abs_ne_zero.mpr ht1) (abs_ne_zero.mpr ht2)]
  ring


/-- The `x`-derivative of the pair detuning `log Q - 2 realLogT`. -/
noncomputable def pairDetD (χ ε x : ℝ) : ℝ :=
  π / 2 * (gSd (Real.sin (π * ε / 2)) (π * (x - χ) / 2) + gSd (Real.sin (π * ε / 2)) (π * (x + χ) / 2))

/-- **One pair factor against `T_χ(x)²`, with `x`-derivative** (see the module docstring). -/
theorem pair_detune {z0 : ℝ} (hz0 : 0 < z0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ χ ε x : ℝ, |ε| ≤ 1 / 8 → 0 < x → 0 ≤ χ →
    z0 ≤ π * |x - χ| / 2 → z0 ≤ π * (x + χ) / 2 →
    HasDerivAt (fun x' => Real.log (blaschkePairQ χ ε x') - 2 * realLogT x' χ) (pairDetD χ ε x) x ∧
      |Real.log (blaschkePairQ χ ε x) - 2 * realLogT x χ| ≤ C * ε ^ 2 ∧ |pairDetD χ ε x| ≤ C * ε ^ 2 := by
  have hpi := Real.pi_pos
  set Cg : ℝ := 2 / Real.sinh z0 ^ 2 + 2 / Real.sinh z0 ^ 3 + 4 with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  refine ⟨Cg * π ^ 2 * (1 + π), by positivity, fun χ ε x hε hx hχ h1 h2 => ?_⟩
  set S := Real.sin (π * ε / 2) with hSdef
  obtain ⟨hS1, hS2⟩ := sin_sq_le hε
  have hS3 : S ^ 2 < 1 := by linarith
  have hxχ : x ≠ χ := by
    intro h; rw [h, sub_self, abs_zero] at h1; nlinarith
  have hz1 : π * (x - χ) / 2 ≠ 0 := by
    have : x - χ ≠ 0 := sub_ne_zero.mpr hxχ
    positivity
  have hz2 : 0 < π * (x + χ) / 2 := lt_of_lt_of_le hz0 h2
  have hxs : 0 < x + χ := by nlinarith
  have habs1 : z0 ≤ |π * (x - χ) / 2| := by
    rw [abs_div, abs_mul, abs_of_pos hpi]; simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using h1
  have habs2 : z0 ≤ |π * (x + χ) / 2| := by rw [abs_of_pos hz2]; exact h2
  have b1 := gS_bound hz0 habs1 hS2
  have b2 := gS_bound hz0 habs2 hS2
  have d1 := gSd_bound hz0 habs1 hS2
  have d2 := gSd_bound hz0 habs2 hS2
  have hSε : S ^ 2 ≤ π ^ 2 / 4 * ε ^ 2 := hS1
  refine ⟨?_, ?_, ?_⟩
  · have hev : (fun x' => Real.log (blaschkePairQ χ ε x') - 2 * realLogT x' χ) =ᶠ[𝓝 x]
        fun x' => gS S (π * (x' - χ) / 2) + gS S (π * (x' + χ) / 2) := by
      filter_upwards [isOpen_ne.mem_nhds hxχ, (isOpen_lt continuous_const (continuous_id.add continuous_const)).mem_nhds
        (show (0 : ℝ) < x + χ from hxs)] with t ht1 ht2
      exact pairDet_eq ht1 ht2 hε
    have g1 : HasDerivAt (fun t : ℝ => gS S (π * (t - χ) / 2)) (gSd S (π * (x - χ) / 2) * (π / 2)) x := by
      have hin : HasDerivAt (fun t : ℝ => π * (t - χ) / 2) (π / 2) x := by
        have := ((hasDerivAt_id x).sub_const χ).const_mul π |>.div_const 2
        exact this.congr_deriv (by ring)
      exact (hasDerivAt_gS hz1 hS3).comp x hin
    have g2 : HasDerivAt (fun t : ℝ => gS S (π * (t + χ) / 2)) (gSd S (π * (x + χ) / 2) * (π / 2)) x := by
      have hin : HasDerivAt (fun t : ℝ => π * (t + χ) / 2) (π / 2) x := by
        have := ((hasDerivAt_id x).add_const χ).const_mul π |>.div_const 2
        exact this.congr_deriv (by ring)
      exact (hasDerivAt_gS hz2.ne' hS3).comp x hin
    refine ((g1.add g2).congr_of_eventuallyEq hev).congr_deriv ?_
    unfold pairDetD; ring
  · rw [pairDet_eq hxχ hxs hε]
    refine (abs_add_le _ _).trans ?_
    have : |gS S (π * (x - χ) / 2)| + |gS S (π * (x + χ) / 2)| ≤ 2 * (Cg * S ^ 2) := by linarith
    refine this.trans ?_
    have h3 : S ^ 2 * Cg ≤ π ^ 2 / 4 * ε ^ 2 * Cg := mul_le_mul_of_nonneg_right hSε hCg0
    have h4 : 0 ≤ Cg * π ^ 2 * (1 + π) * ε ^ 2 - 2 * (Cg * S ^ 2) := by
      have : 0 ≤ Cg * π ^ 2 * ε ^ 2 * (1 / 2 + π) := by positivity
      nlinarith [this]
    linarith
  · unfold pairDetD
    rw [abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
    have hsum : |gSd S (π * (x - χ) / 2) + gSd S (π * (x + χ) / 2)| ≤ 2 * (Cg * S ^ 2) :=
      (abs_add_le _ _).trans (by linarith)
    have h5 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ π / 2)
    have h3 : S ^ 2 * Cg ≤ π ^ 2 / 4 * ε ^ 2 * Cg := mul_le_mul_of_nonneg_right hSε hCg0
    have h4 : 0 ≤ Cg * π ^ 2 * (1 + π) * ε ^ 2 - π / 2 * (2 * (Cg * S ^ 2)) := by
      have : 0 ≤ Cg * π ^ 2 * ε ^ 2 * (1 / 4 + π * 3 / 4) := by positivity
      nlinarith [this]
    linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.pair_detune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_detune

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
