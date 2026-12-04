module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidUps
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA4

/-!
# FIVE-U assembly A4, Mid cells: the exact prefactor bridge (`PrefA4` against `combAmp`, `Υ_k`)

For `x > ξ_*` (so `τ(x) = langerTau x > 0`), `σ(x) = τ(x)/λ`, `D(x) = (|a_1| λ/κ) ∂_y 𝒦(x, ξ_*)`:
* `fexact_eq`: `F_even^exact(x) = ‖F_δ(i y(x))‖` (the `Ψ_δ` factor is `exp 0`);
* `prefA4_eq`: `PrefA4 x = 2π (κ σ(x))^{3/2} · combAmp δ x · exp(-D(x))` (exact; `e^{-3K_s/2} (2√2/(πλ))^{3/2} = σ^{3/2} T_{ξ_*}^{-3/2}`);
* `prefA4_mul_upsilon`: `PrefA4 x · Υ_k(x) = 2π (κσ(x))^{3/2} · combAmp δ x · (1 - |a_1|/|a_k|)` (the tip exponent cancels exactly);
* `bridge_mid`: with `v = κσ̂(x) > 0`, `σ̂ > 0`: `PrefA4 x · A_base^{Wtip}(d, v) · Υ_n(x) = 2 combAmp δ x · ρ`,
  `ρ = (σ/σ̂)^{3/2} · v (1 - |a_1|/|a_n|)(v - |a_1| - d)/(v - |a_1|)²`.
  So `½ PrefA4 · A_base · coshm1`-bracket is `combAmp · ρ ·` (bracket); `ρ = 1 + O(c^{-1}/τ̂ + |v - |a_n||/n + d/n^{2/3})`
  (`rho_close`), which is what `E4`'s band clause `C_pre c^{1/3} 2^{-1/3} √π v^{-1/2} ≈ combAmp R_δ` is compared against.
Class: proved (exact identities, no asymptotics).
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBridge

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref FormalResearch.ModularBootstrap.FiveTerm.UpperE7
  FormalResearch.ModularBootstrap.Upper.Positivity

lemma fexact_eq (P0 : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar ≤ x) :
    Fexact P0 c x = ‖fDelta Gout (delta P0 c) (Complex.I * (yOfX x : ℂ))‖ := by
  have hτ : 0 ≤ langerTau x := langerTau_nonneg hx
  unfold Fexact
  rw [zetaD_ge hx, max_eq_right (by linarith), Real.zero_rpow (by norm_num)]
  simp

lemma TXi_eq_tanh {x : ℝ} :
    TXi x = Real.tanh (π * (x - xiStar) / 2) * Real.tanh (π * (x + xiStar) / 2) := by
  unfold TXi
  rw [blaschkeT_ofReal_eq, Complex.ofReal_re]

lemma TXi_pos {x : ℝ} (hx : xiStar < x) : 0 < TXi x := by
  have hpi := Real.pi_pos
  have hξ := xiStar_pos
  have h1 : 0 < Real.tanh (π * (x - xiStar) / 2) := tanh_pos_of_pos (by nlinarith only [hpi, hx])
  have h2 : 0 < Real.tanh (π * (x + xiStar) / 2) := tanh_pos_of_pos (by nlinarith only [hpi, hx, hξ])
  rw [TXi_eq_tanh]; positivity

/-- `e^{-(3/2) K_s(x)} (2√2/(πλ))^{3/2} = (τ(x)/λ)^{3/2} T_{ξ_*}(x)^{-3/2}`. -/
lemma ks_factor {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) :
    (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) =
      (langerTau x / lam c) ^ (3 / 2 : ℝ) * TXi x ^ (-(3 / 2) : ℝ) := by
  have hξ := xiStar_pos
  have hpi := Real.pi_pos
  have hl : 0 < lam c := UpperE7.lam_pos' hc
  have hτ : 0 < langerTau x := langerTau_pos_of_gt hx
  have hth1 : 0 < Real.tanh (π * (x - xiStar) / 2) := tanh_pos_of_pos (by nlinarith only [hpi, hx])
  have hth2 : 0 < Real.tanh (π * (x + xiStar) / 2) := tanh_pos_of_pos (by nlinarith only [hpi, hx, hξ])
  have hT : 0 < TXi x := by rw [TXi_eq_tanh]; positivity
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hK : langerK x xiStar = Real.log (TXi x) - Real.log (langerTau x) := by
    rw [langerK_lt hξ hx, langerTau_xiStar, sub_zero]
    unfold combH
    rw [← Real.log_mul hth1.ne' hth2.ne', TXi_eq_tanh]
  have hA : 0 < 2 * Real.sqrt 2 / (π * lam c) := by positivity
  have hB : 0 < langerTau x / lam c := by positivity
  rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hB, Real.rpow_def_of_pos hT, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold Ks
  rw [hK]
  have e1 : Real.log (2 * Real.sqrt 2 / (π * lam c)) =
      Real.log 2 + Real.log (Real.sqrt 2) - Real.log π - Real.log (lam c) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hs2.ne',
      Real.log_mul hpi.ne' hl.ne']
    ring
  have e2 : Real.log (π / (2 * Real.sqrt 2)) = Real.log π - Real.log 2 - Real.log (Real.sqrt 2) := by
    rw [Real.log_div hpi.ne' (by positivity), Real.log_mul (by norm_num) hs2.ne']
    ring
  have e3 : Real.log (langerTau x / lam c) = Real.log (langerTau x) - Real.log (lam c) :=
    Real.log_div hτ.ne' hl.ne'
  rw [e1, e2, e3]
  ring

/-- `σ̂^{(D)} - σ = c⁻¹ Ψ_δ^{(D)}(τ(x))/λ` over the tip datum `D`. -/
lemma sigmaHatOf_sub (D : OuterTipDatum) (P0 : CutoffParams) (c x : ℝ) :
    UpperE1.sigmaHatOf D P0 c x - langerTau x / lam c =
      c⁻¹ * UpperE0.psiDeltaOf D (delta P0 c) (langerTau x) / lam c := by
  unfold UpperE1.sigmaHatOf UpperE1.tauHatOf
  ring

/-- **`PrefA4^{(D)} = 2π (κσ)^{3/2} combAmp^{(D)} e^{-D}`** (exact), for `x > ξ_*`. -/
theorem prefA4Of_eq (D : OuterTipDatum) (P0 : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) :
    PrefA4Of D P0 c x = 2 * π * (kappaComb * (langerTau x / lam c)) ^ (3 / 2 : ℝ) *
      combAmpOf D.toOuterStripDatum (delta P0 c) x *
      Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar)) := by
  have hκ : 0 < kappaComb := kappaComb_pos
  have hl : 0 < lam c := UpperE7.lam_pos' hc
  have hτ : 0 < langerTau x := langerTau_pos_of_gt hx
  have hk : (kappaComb * (langerTau x / lam c)) ^ (3 / 2 : ℝ) =
      kappaComb ^ (3 / 2 : ℝ) * (langerTau x / lam c) ^ (3 / 2 : ℝ) :=
    Real.mul_rpow hκ.le (by positivity)
  have hk32 : kappaComb ^ (3 / 2 : ℝ) = Real.sqrt kappaComb * kappaComb := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hκ.ne']; norm_num
  unfold PrefA4Of prefOf
  rw [UpperA4PrefLower.FexactOf_eq_norm_ge D P0 c hx.le, UpperE7.zetaD_ge hx.le, hk, hk32]
  have := ks_factor (c := c) hc hx
  unfold combAmpOf
  calc _ = ((2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x))) *
        (4 * π * Real.sqrt kappaComb) * kappaComb * ‖fDelta D.Gout (delta P0 c) (Complex.I * (yOfX x : ℂ))‖ *
        Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar)) := by ring
    _ = _ := by rw [this]; ring

/-- **`PrefA4^{(D)} · Υ_k = 2π (κσ)^{3/2} combAmp^{(D)} (1 - |a_1|/|a_k|)`** (exact). -/
theorem prefA4Of_mul_upsilon (D : OuterTipDatum) (P0 : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x)
    {k : ℕ} (hk : 2 ≤ k) :
    PrefA4Of D P0 c x * Upsilon c x k =
      2 * π * (kappaComb * (langerTau x / lam c)) ^ (3 / 2 : ℝ) * combAmpOf D.toOuterStripDatum (delta P0 c) x *
        (1 - |airyZero 1| / |airyZero k|) := by
  have hk0 : 0 < |airyZero k| := lt_trans (abs_pos.mpr (airyZero_neg 1).ne) (UpperE1.abs_airyZero_lt hk)
  have hc' := upsilon_cancel c x k hk
  have hne : |airyZero k| - |airyZero 1| ≠ 0 := by
    have := UpperE1.abs_airyZero_lt hk; linarith
  have h1 : Upsilon c x k *
      Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar)) =
      (|airyZero k| - |airyZero 1|) / |airyZero k| := by
    rw [div_eq_iff hne] at hc'
    rw [hc']
    field_simp
  rw [prefA4Of_eq D P0 hc hx]
  have : 1 - |airyZero 1| / |airyZero k| = (|airyZero k| - |airyZero 1|) / |airyZero k| := by
    field_simp
  rw [this, ← h1]
  ring

/-- `bridge_mid` over the tip datum `D`: the same identity with `σ̂^{(D)}`, `combAmp^{(D)}`, `PrefA4^{(D)}`. -/
theorem bridge_midOf (D : OuterTipDatum) (P0 : CutoffParams) {c x d : ℝ} (hc : 0 < c) (hx : xiStar < x) {n : ℕ}
    (hn : 2 ≤ n) (hσ : 0 < UpperE1.sigmaHatOf D P0 c x) :
    PrefA4Of D P0 c x * AbaseWtip d (kappaComb * UpperE1.sigmaHatOf D P0 c x) * Upsilon c x n =
      2 * combAmpOf D.toOuterStripDatum (delta P0 c) x *
        (((langerTau x / lam c) / UpperE1.sigmaHatOf D P0 c x) ^ (3 / 2 : ℝ) *
          ((kappaComb * UpperE1.sigmaHatOf D P0 c x) * (1 - |airyZero 1| / |airyZero n|) *
            ((kappaComb * UpperE1.sigmaHatOf D P0 c x - |airyZero 1| - d) /
              (kappaComb * UpperE1.sigmaHatOf D P0 c x - |airyZero 1|) ^ 2))) := by
  have hκ : 0 < kappaComb := kappaComb_pos
  have hl : 0 < lam c := UpperE7.lam_pos' hc
  have hτ : 0 < langerTau x := langerTau_pos_of_gt hx
  set s : ℝ := UpperE1.sigmaHatOf D P0 c x with hs
  set σ : ℝ := langerTau x / lam c with hσdef
  have hσ0 : 0 < σ := by positivity
  have hv : 0 < kappaComb * s := by positivity
  have hmul : (kappaComb * σ) ^ (3 / 2 : ℝ) * (kappaComb * s) ^ (-(1 / 2) : ℝ) =
      (σ / s) ^ (3 / 2 : ℝ) * (kappaComb * s) := by
    have h1 : (kappaComb * σ) = (σ / s) * (kappaComb * s) := by field_simp
    rw [h1, Real.mul_rpow (by positivity) hv.le, mul_assoc, ← Real.rpow_add hv]
    norm_num
  have hP := prefA4Of_mul_upsilon D P0 hc hx hn
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  calc PrefA4Of D P0 c x * AbaseWtip d (kappaComb * s) * Upsilon c x n
      = (PrefA4Of D P0 c x * Upsilon c x n) * AbaseWtip d (kappaComb * s) := by ring
    _ = _ := by
      rw [hP]
      unfold AbaseWtip
      calc _ = 2 * combAmpOf D.toOuterStripDatum (delta P0 c) x * (1 - |airyZero 1| / |airyZero n|) *
            ((kappaComb * s - |airyZero 1| - d) / (kappaComb * s - |airyZero 1|) ^ 2) *
            ((kappaComb * σ) ^ (3 / 2 : ℝ) * (kappaComb * s) ^ (-(1 / 2) : ℝ)) * (π / π) := by ring
        _ = _ := by rw [div_self hπ, mul_one, hmul]; ring


/-- `PrefA4 = PrefA4Of` at the Virasoro tip datum (for `x ≥ ξ_*`, through `FexactOf_virasoro_ge`). -/
lemma PrefA4_eq_Of (P0 : CutoffParams) (c x : ℝ) (hx : xiStar ≤ x) :
    PrefA4 P0 c x = PrefA4Of virasoroOuterTipDatum P0 c x := by
  unfold PrefA4 PrefA4Of
  rw [UpperE10.FexactOf_virasoro_ge P0 c hx]

/-- **`PrefA4 = 2π (κσ)^{3/2} combAmp e^{-D}`** (exact), for `x > ξ_*`. -/
theorem prefA4_eq (P0 : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) :
    PrefA4 P0 c x = 2 * π * (kappaComb * (langerTau x / lam c)) ^ (3 / 2 : ℝ) * UpperDesign.combAmp (delta P0 c) x *
      Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar)) := by
  rw [PrefA4_eq_Of P0 c x hx.le]
  exact prefA4Of_eq virasoroOuterTipDatum P0 hc hx

/-- **`PrefA4 · Υ_k = 2π (κσ)^{3/2} combAmp (1 - |a_1|/|a_k|)`** (exact). -/
theorem prefA4_mul_upsilon (P0 : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) {k : ℕ} (hk : 2 ≤ k) :
    PrefA4 P0 c x * Upsilon c x k =
      2 * π * (kappaComb * (langerTau x / lam c)) ^ (3 / 2 : ℝ) * UpperDesign.combAmp (delta P0 c) x *
        (1 - |airyZero 1| / |airyZero k|) := by
  rw [PrefA4_eq_Of P0 c x hx.le]
  exact prefA4Of_mul_upsilon virasoroOuterTipDatum P0 hc hx hk

/-- `v^{-1/2}/π · (v - |a_1| - d)/(v - |a_1|)²` is `AbaseWtip d v`; `(κσ)^{3/2} v^{-1/2} = v (σ/σ̂)^{3/2}` for `v = κσ̂`. -/
theorem bridge_mid (P0 : CutoffParams) {c x d : ℝ} (hc : 0 < c) (hx : xiStar < x) {n : ℕ} (hn : 2 ≤ n)
    (hσ : 0 < sigmaHat P0 c x) :
    PrefA4 P0 c x * AbaseWtip d (kappaComb * sigmaHat P0 c x) * Upsilon c x n =
      2 * UpperDesign.combAmp (delta P0 c) x *
        (((langerTau x / lam c) / sigmaHat P0 c x) ^ (3 / 2 : ℝ) *
          ((kappaComb * sigmaHat P0 c x) * (1 - |airyZero 1| / |airyZero n|) *
            ((kappaComb * sigmaHat P0 c x - |airyZero 1| - d) / (kappaComb * sigmaHat P0 c x - |airyZero 1|) ^ 2))) := by
  have hσ' : 0 < UpperE1.sigmaHatOf virasoroOuterTipDatum P0 c x := by
    rwa [UpperE1.sigmaHatOf_virasoro P0 c hx.le]
  have h := bridge_midOf virasoroOuterTipDatum P0 (d := d) hc hx hn hσ'
  rw [← PrefA4_eq_Of P0 c x hx.le, UpperE1.sigmaHatOf_virasoro P0 c hx.le] at h
  exact h

/-! ### The closeness of `ρ` to `1`, lower side -/

/-- `σ̂ - σ = c⁻¹ Ψ_δ(τ(x))/λ`. -/
lemma sigmaHat_sub (P0 : CutoffParams) (c x : ℝ) :
    sigmaHat P0 c x - langerTau x / lam c = c⁻¹ * psiDelta (delta P0 c) (langerTau x) / lam c := by
  unfold sigmaHat tauHat
  ring

/-- `(σ/σ̂)^{3/2} ≥ 1 - (3/2) η` when `|σ̂ - σ| ≤ η σ̂`, `η ≤ 1/2`. -/
lemma ratio_pow_lower {σ s η : ℝ} (hs : 0 < s) (hη : |s - σ| ≤ η * s) (hη1 : η ≤ 1 / 2) :
    1 - 3 / 2 * η ≤ (σ / s) ^ (3 / 2 : ℝ) := by
  have hη0 : 0 ≤ η := by
    have := abs_nonneg (s - σ); nlinarith only [this, hs, hη]
  have h1 : 1 - η ≤ σ / s := by
    rw [le_div_iff₀ hs]
    have := (abs_le.mp hη).2
    nlinarith only [this]
  have h2 : 0 ≤ 1 - η := by linarith
  have h3 : (1 - η) ^ (3 / 2 : ℝ) ≤ (σ / s) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow h2 h1 (by norm_num)
  have h4 := one_add_mul_self_le_rpow_one_add (s := -η) (by linarith) (p := 3 / 2) (by norm_num)
  have : (1 + -η) = 1 - η := by ring
  rw [this] at h4
  linarith only [h3, h4]

/-- The algebraic factor of `ρ`: `ρ ≥ 1 - (3/2) η - e₁ - e₂` with `e₁ = |a_1||v - |a_n||/(|a_n|(v - |a_1|))`,
`e₂ = |d|/(v - |a_1|)`, valid when all three error terms are `≤ 1/2`. -/
theorem rho_lower {σ s v a1 an d η : ℝ} (hs : 0 < s) (hη : |s - σ| ≤ η * s) (hη1 : η ≤ 1 / 2)
    (ha1 : 0 < a1) (han : 0 < an) (hva : a1 < v)
    (he1 : a1 * |v - an| / (an * (v - a1)) ≤ 1 / 2) (he2 : |d| / (v - a1) ≤ 1 / 2) :
    1 - 3 / 2 * η - a1 * |v - an| / (an * (v - a1)) - |d| / (v - a1) ≤
      (σ / s) ^ (3 / 2 : ℝ) * (v * (1 - a1 / an) * ((v - a1 - d) / (v - a1) ^ 2)) := by
  have hva' : 0 < v - a1 := by linarith
  set e1 : ℝ := a1 * |v - an| / (an * (v - a1)) with he1d
  set e2 : ℝ := |d| / (v - a1) with he2d
  have he10 : 0 ≤ e1 := by rw [he1d]; positivity
  have he20 : 0 ≤ e2 := by rw [he2d]; positivity
  have hη0 : 0 ≤ η := by
    have := abs_nonneg (s - σ); nlinarith only [this, hs, hη]
  have hp := ratio_pow_lower hs hη hη1
  have hA : v * (1 - a1 / an) / (v - a1) = 1 - a1 * (v - an) / (an * (v - a1)) := by
    field_simp; ring
  have hA' : 1 - e1 ≤ v * (1 - a1 / an) / (v - a1) := by
    rw [hA]
    have : a1 * (v - an) / (an * (v - a1)) ≤ e1 := by
      rw [he1d]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) ha1.le) (by positivity)
    linarith only [this]
  have hB : (v - a1 - d) / (v - a1) = 1 - d / (v - a1) := by field_simp
  have hB' : 1 - e2 ≤ (v - a1 - d) / (v - a1) := by
    rw [hB]
    have : d / (v - a1) ≤ e2 := by rw [he2d]; exact div_le_div_of_nonneg_right (le_abs_self _) hva'.le
    linarith only [this]
  have hC : v * (1 - a1 / an) * ((v - a1 - d) / (v - a1) ^ 2) =
      (v * (1 - a1 / an) / (v - a1)) * ((v - a1 - d) / (v - a1)) := by field_simp
  rw [hC]
  have hq0 : 0 ≤ 1 - 3 / 2 * η := by linarith
  have hx0 : 0 ≤ 1 - e1 := by linarith
  have hy0 : 0 ≤ 1 - e2 := by linarith
  have hm1 : (1 - e1) * (1 - e2) ≤ (v * (1 - a1 / an) / (v - a1)) * ((v - a1 - d) / (v - a1)) :=
    mul_le_mul hA' hB' hy0 (hx0.trans hA')
  have hm2 : (1 - 3 / 2 * η) * ((1 - e1) * (1 - e2)) ≤
      (σ / s) ^ (3 / 2 : ℝ) * ((v * (1 - a1 / an) / (v - a1)) * ((v - a1 - d) / (v - a1))) :=
    mul_le_mul hp hm1 (mul_nonneg hx0 hy0) ((hq0).trans hp)
  nlinarith only [hm2, he10, he20, hη0, hx0, hy0, hq0, mul_nonneg he10 he20, mul_nonneg hη0 he10,
    mul_nonneg hη0 he20, mul_nonneg (mul_nonneg hη0 he10) he20]

/-- **The Mid bridge, lower side** (`PrefA4 · A_base · Υ_n ≥ 2 combAmp (1 - err)`), with the three explicit relative errors:
`η = |σ̂ - σ|/σ̂` (`= |Ψ_δ|/(c τ̂)`), `e₁` (the cell variation) and `e₂` (the shift `d`). -/
theorem bridge_mid_lower (P0 : CutoffParams) {c x d η : ℝ} (hc : 0 < c) (hx : xiStar < x) {n : ℕ} (hn : 2 ≤ n)
    (hσ : 0 < sigmaHat P0 c x)
    (hη : |sigmaHat P0 c x - langerTau x / lam c| ≤ η * sigmaHat P0 c x) (hη1 : η ≤ 1 / 2)
    (hva : |airyZero 1| < kappaComb * sigmaHat P0 c x)
    (he1 : |airyZero 1| * abs (kappaComb * sigmaHat P0 c x - |airyZero n|) /
        (|airyZero n| * (kappaComb * sigmaHat P0 c x - |airyZero 1|)) ≤ 1 / 2)
    (he2 : |d| / (kappaComb * sigmaHat P0 c x - |airyZero 1|) ≤ 1 / 2) :
    2 * UpperDesign.combAmp (delta P0 c) x *
        (1 - 3 / 2 * η - |airyZero 1| * abs (kappaComb * sigmaHat P0 c x - |airyZero n|) /
          (|airyZero n| * (kappaComb * sigmaHat P0 c x - |airyZero 1|)) -
          |d| / (kappaComb * sigmaHat P0 c x - |airyZero 1|)) ≤
      PrefA4 P0 c x * AbaseWtip d (kappaComb * sigmaHat P0 c x) * Upsilon c x n := by
  have hamp : 0 ≤ UpperDesign.combAmp (delta P0 c) x := by
    unfold UpperDesign.combAmp
    have : 0 ≤ TXi x ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (TXi_pos hx).le _
    positivity
  rw [bridge_mid P0 hc hx hn hσ]
  have han : 0 < |airyZero n| := lt_trans (abs_pos.mpr (airyZero_neg 1).ne) (UpperE1.abs_airyZero_lt hn)
  have := rho_lower (σ := langerTau x / lam c) (s := sigmaHat P0 c x) (v := kappaComb * sigmaHat P0 c x)
    (a1 := |airyZero 1|) (an := |airyZero n|) (d := d) hσ hη hη1 (abs_pos.mpr (airyZero_neg 1).ne) han hva he1 he2
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBridge.prefA4_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prefA4_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBridge.bridge_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bridge_mid

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBridge.bridge_mid_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bridge_mid_lower

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBridge
