module

public import FormalResearch.ModularBootstrap.Integrality.FejerKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The filtered right-inverse kernels `K_j` (tool for `int:cheb`)

`CFT/modular_bootstrap/paper/integrality.tex`, proof of Lemma INT-M (`int:cheb`), "Filtered right
inverse".  On the midpoint grid of size `n = 2L` with angles `θ_j = midAngle n j`, put

`K_j(θ) = (V_L(θ_j - θ) - V_L(θ_j + θ)) / (2n) = (2/n) ∑_m χ_m sin(mθ_j) sin(mθ)`.

* reproducing identity `∑_j sin(kθ_j) K_j(θ) = sin(kθ)` for `1 ≤ k ≤ L` (`sum_sin_kK`), and the
  primitive version for `kKint`;
* `∫_0^π |K_j| ≤ 3π/n`, `∫_0^π |K_j'| ≤ 35π/24`, `∫_0^π |K_j''| ≤ 3π n/2`
  (`integral_abs_kK`, `integral_abs_kKd`, `integral_abs_kKdd`): periodicity of `V_L` and the `L¹`
  norms of `FejerKernel`;
* a cell estimate `|H(y)| ≤ (1/(b-a)) ∫_a^b |H| + ∫_a^b |H'|` and its sum over the grid cells
  (`sum_cell_bound`), giving the Lipschitz constant of the angle-shift map.

**Proved.**
-/

@[expose] public section

open Real Finset

namespace FormalResearch.ModularBootstrap.Integrality

/-- The kernel `K_j(θ) = (2/n) ∑_m χ_m sin(mθ_j) sin(mθ)`, `n = 2L`. -/
noncomputable def kK (L j : ℕ) (θ : ℝ) : ℝ :=
  (2 / ((2 * L : ℕ) : ℝ)) * ∑ m ∈ range (2 * L),
    chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) * sin ((m : ℝ) * θ)

/-- `K_j'`. -/
noncomputable def kKd (L j : ℕ) (θ : ℝ) : ℝ :=
  (2 / ((2 * L : ℕ) : ℝ)) * ∑ m ∈ range (2 * L),
    chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) * ((m : ℝ) * cos ((m : ℝ) * θ))

/-- `K_j''`. -/
noncomputable def kKdd (L j : ℕ) (θ : ℝ) : ℝ :=
  -(2 / ((2 * L : ℕ) : ℝ)) * ∑ m ∈ range (2 * L),
    chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) * ((m : ℝ) ^ 2 * sin ((m : ℝ) * θ))

/-- A primitive of `K_j`: `-(2/n) ∑_m (χ_m/m) sin(mθ_j) cos(mθ)`. -/
noncomputable def kKint (L j : ℕ) (θ : ℝ) : ℝ :=
  -(2 / ((2 * L : ℕ) : ℝ)) * ∑ m ∈ range (2 * L),
    chiF L m / m * sin ((m : ℝ) * midAngle (2 * L) j) * cos ((m : ℝ) * θ)

lemma chiF_of_le {L d : ℕ} (hL : 1 ≤ L) (hd : d ≤ L) : chiF L d = 1 := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hdr : (d : ℝ) ≤ L := by exact_mod_cast hd
  unfold chiF
  apply min_eq_left
  rw [le_div_iff₀ hLr]; linarith

lemma continuous_kK (L j : ℕ) : Continuous (kK L j) := by unfold kK; fun_prop
lemma continuous_kKd (L j : ℕ) : Continuous (kKd L j) := by unfold kKd; fun_prop
lemma continuous_kKdd (L j : ℕ) : Continuous (kKdd L j) := by unfold kKdd; fun_prop
lemma continuous_kKint (L j : ℕ) : Continuous (kKint L j) := by unfold kKint; fun_prop

lemma hasDerivAt_kK (L j : ℕ) (θ : ℝ) : HasDerivAt (kK L j) (kKd L j θ) θ := by
  unfold kK kKd
  have h := (HasDerivAt.fun_sum (u := range (2 * L))
    (A := fun m y => chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) * sin ((m : ℝ) * y))
    (A' := fun m => chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) * ((m : ℝ) * cos ((m : ℝ) * θ)))
    (fun m _ => (hasDerivAt_sin_nat m θ).const_mul _)).const_mul (2 / ((2 * L : ℕ) : ℝ))
  exact h

lemma hasDerivAt_kKd (L j : ℕ) (θ : ℝ) : HasDerivAt (kKd L j) (kKdd L j θ) θ := by
  unfold kKd kKdd
  have h := (HasDerivAt.fun_sum (u := range (2 * L))
    (A := fun m y => chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) * ((m : ℝ) * cos ((m : ℝ) * y)))
    (A' := fun m => chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) *
      ((m : ℝ) * (-(m : ℝ) * sin ((m : ℝ) * θ))))
    (fun m _ => ((hasDerivAt_cos_nat m θ).const_mul (m : ℝ)).const_mul _)).const_mul
      (2 / ((2 * L : ℕ) : ℝ))
  convert h using 1
  have : ∑ i ∈ range (2 * L), chiF L i * sin ((i : ℝ) * midAngle (2 * L) j) *
      ((i : ℝ) * (-(i : ℝ) * sin ((i : ℝ) * θ))) =
      -∑ m ∈ range (2 * L), chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) *
        ((m : ℝ) ^ 2 * sin ((m : ℝ) * θ)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun m _ => by ring
  rw [this]; ring

lemma hasDerivAt_kKint (L j : ℕ) (θ : ℝ) : HasDerivAt (kKint L j) (kK L j θ) θ := by
  unfold kKint kK
  have h := (HasDerivAt.fun_sum (u := range (2 * L))
    (A := fun m y => chiF L m / m * sin ((m : ℝ) * midAngle (2 * L) j) * cos ((m : ℝ) * y))
    (A' := fun m => chiF L m / m * sin ((m : ℝ) * midAngle (2 * L) j) *
      (-(m : ℝ) * sin ((m : ℝ) * θ)))
    (fun m _ => (hasDerivAt_cos_nat m θ).const_mul _)).const_mul (-(2 / ((2 * L : ℕ) : ℝ)))
  convert h using 1
  have : ∑ i ∈ range (2 * L), chiF L i / i * sin ((i : ℝ) * midAngle (2 * L) j) *
      (-(i : ℝ) * sin ((i : ℝ) * θ)) =
      -∑ m ∈ range (2 * L), chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) * sin ((m : ℝ) * θ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : (m : ℝ) = 0
    · simp [hm]
    · field_simp
  rw [this]; ring

/-- `K_j(θ) = (V_L(θ_j - θ) - V_L(θ_j + θ)) / (2n)`. -/
lemma kK_eq_vK (L j : ℕ) (θ : ℝ) :
    kK L j θ = (vK L (midAngle (2 * L) j - θ) - vK L (midAngle (2 * L) j + θ)) /
      (2 * ((2 * L : ℕ) : ℝ)) := by
  have key : ∀ m : ℕ, chiF L m * cos ((m : ℝ) * (midAngle (2 * L) j - θ)) -
      chiF L m * cos ((m : ℝ) * (midAngle (2 * L) j + θ)) =
      2 * (chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) * sin ((m : ℝ) * θ)) := by
    intro m
    rw [mul_sub, mul_add, cos_sub, cos_add]; ring
  have hsum : vK L (midAngle (2 * L) j - θ) - vK L (midAngle (2 * L) j + θ) =
      4 * ∑ m ∈ range (2 * L), chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) * sin ((m : ℝ) * θ) := by
    unfold vK
    have : ∑ m ∈ range (2 * L), chiF L m * cos ((m : ℝ) * (midAngle (2 * L) j - θ)) -
        ∑ m ∈ range (2 * L), chiF L m * cos ((m : ℝ) * (midAngle (2 * L) j + θ)) =
        2 * ∑ m ∈ range (2 * L), chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) * sin ((m : ℝ) * θ) := by
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun m _ => key m
    linarith
  rw [hsum]
  unfold kK
  ring

/-- Reproducing identity: `∑_j sin(kθ_j) K_j(θ) = sin(kθ)` for `1 ≤ k ≤ L`. -/
lemma sum_sin_kK {L : ℕ} (hL : 1 ≤ L) {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) (θ : ℝ) :
    ∑ j ∈ range (2 * L), sin ((k : ℝ) * midAngle (2 * L) j) * kK L j θ = sin ((k : ℝ) * θ) := by
  have hn : 0 < 2 * L := by omega
  have hnr : ((2 * L : ℕ) : ℝ) ≠ 0 := by positivity
  unfold kK
  simp_rw [mul_sum]
  rw [sum_comm]
  have hterm : ∀ m ∈ range (2 * L), ∑ j ∈ range (2 * L),
      sin ((k : ℝ) * midAngle (2 * L) j) * ((2 / ((2 * L : ℕ) : ℝ)) *
        (chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) * sin ((m : ℝ) * θ))) =
      if m = k then sin ((k : ℝ) * θ) else 0 := by
    intro m hm
    have hm' := mem_range.1 hm
    by_cases hm0 : m = 0
    · subst hm0
      have h0k : ¬ (0 = k) := by omega
      simp [h0k]
    · have hs := sum_sin_mul_sin hn (by omega : k < 2 * L) hm' hk1 (by omega : 1 ≤ m)
      have e : ∑ j ∈ range (2 * L), sin ((k : ℝ) * midAngle (2 * L) j) *
          ((2 / ((2 * L : ℕ) : ℝ)) * (chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) *
            sin ((m : ℝ) * θ))) =
          (2 / ((2 * L : ℕ) : ℝ)) * (chiF L m * sin ((m : ℝ) * θ)) *
            ∑ j ∈ range (2 * L), sin ((k : ℝ) * midAngle (2 * L) j) *
              sin ((m : ℝ) * midAngle (2 * L) j) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [e, hs]
      by_cases hmk : k = m
      · subst hmk
        simp only [ite_true]
        rw [chiF_of_le hL hkL]
        field_simp
      · have : ¬ m = k := fun h => hmk h.symm
        simp [hmk, this]
  rw [sum_congr rfl hterm]
  have hlt : k < 2 * L := by omega
  simp [hlt]

/-- Primitive version: `∑_j sin(kθ_j) 𝒦_j(θ) = -cos(kθ)/k` for `1 ≤ k ≤ L`. -/
lemma sum_sin_kKint {L : ℕ} (hL : 1 ≤ L) {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) (θ : ℝ) :
    ∑ j ∈ range (2 * L), sin ((k : ℝ) * midAngle (2 * L) j) * kKint L j θ =
      -cos ((k : ℝ) * θ) / k := by
  have hn : 0 < 2 * L := by omega
  have hnr : ((2 * L : ℕ) : ℝ) ≠ 0 := by positivity
  have hkr : (k : ℝ) ≠ 0 := by positivity
  unfold kKint
  simp_rw [mul_sum]
  rw [sum_comm]
  have hterm : ∀ m ∈ range (2 * L), ∑ j ∈ range (2 * L),
      sin ((k : ℝ) * midAngle (2 * L) j) * (-(2 / ((2 * L : ℕ) : ℝ)) *
        (chiF L m / m * sin ((m : ℝ) * midAngle (2 * L) j) * cos ((m : ℝ) * θ))) =
      if m = k then -cos ((k : ℝ) * θ) / k else 0 := by
    intro m hm
    have hm' := mem_range.1 hm
    by_cases hm0 : m = 0
    · subst hm0
      have h0k : ¬ (0 = k) := by omega
      simp [h0k]
    · have hs := sum_sin_mul_sin hn (by omega : k < 2 * L) hm' hk1 (by omega : 1 ≤ m)
      have e : ∑ j ∈ range (2 * L), sin ((k : ℝ) * midAngle (2 * L) j) *
          (-(2 / ((2 * L : ℕ) : ℝ)) * (chiF L m / m * sin ((m : ℝ) * midAngle (2 * L) j) *
            cos ((m : ℝ) * θ))) =
          -(2 / ((2 * L : ℕ) : ℝ)) * (chiF L m / m * cos ((m : ℝ) * θ)) *
            ∑ j ∈ range (2 * L), sin ((k : ℝ) * midAngle (2 * L) j) *
              sin ((m : ℝ) * midAngle (2 * L) j) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [e, hs]
      by_cases hmk : k = m
      · subst hmk
        simp only [ite_true]
        rw [chiF_of_le hL hkL]
        field_simp
      · have : ¬ m = k := fun h => hmk h.symm
        simp [hmk, this]
  rw [sum_congr rfl hterm]
  have hlt : k < 2 * L := by omega
  simp [hlt]

/-- `K_j' = -(V_L'(θ_j - θ) + V_L'(θ_j + θ)) / (2n)`. -/
lemma kKd_eq_vKd (L j : ℕ) (θ : ℝ) :
    kKd L j θ = -(vKd L (midAngle (2 * L) j - θ) + vKd L (midAngle (2 * L) j + θ)) /
      (2 * ((2 * L : ℕ) : ℝ)) := by
  have key : ∀ m : ℕ, chiF L m * m * sin ((m : ℝ) * (midAngle (2 * L) j - θ)) +
      chiF L m * m * sin ((m : ℝ) * (midAngle (2 * L) j + θ)) =
      2 * (chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) * ((m : ℝ) * cos ((m : ℝ) * θ))) := by
    intro m
    rw [mul_sub, mul_add, sin_sub, sin_add]; ring
  have hsum : vKd L (midAngle (2 * L) j - θ) + vKd L (midAngle (2 * L) j + θ) =
      -4 * ∑ m ∈ range (2 * L), chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) *
        ((m : ℝ) * cos ((m : ℝ) * θ)) := by
    unfold vKd
    have : ∑ m ∈ range (2 * L), chiF L m * m * sin ((m : ℝ) * (midAngle (2 * L) j - θ)) +
        ∑ m ∈ range (2 * L), chiF L m * m * sin ((m : ℝ) * (midAngle (2 * L) j + θ)) =
        2 * ∑ m ∈ range (2 * L), chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) *
          ((m : ℝ) * cos ((m : ℝ) * θ)) := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun m _ => key m
    linarith
  rw [hsum]
  unfold kKd
  ring

/-- `K_j'' = (V_L''(θ_j - θ) - V_L''(θ_j + θ)) / (2n)`. -/
lemma kKdd_eq_vKdd (L j : ℕ) (θ : ℝ) :
    kKdd L j θ = (vKdd L (midAngle (2 * L) j - θ) - vKdd L (midAngle (2 * L) j + θ)) /
      (2 * ((2 * L : ℕ) : ℝ)) := by
  have key : ∀ m : ℕ, chiF L m * (m : ℝ) ^ 2 * cos ((m : ℝ) * (midAngle (2 * L) j - θ)) -
      chiF L m * (m : ℝ) ^ 2 * cos ((m : ℝ) * (midAngle (2 * L) j + θ)) =
      2 * (chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) * ((m : ℝ) ^ 2 * sin ((m : ℝ) * θ))) := by
    intro m
    rw [mul_sub, mul_add, cos_sub, cos_add]; ring
  have hsum : vKdd L (midAngle (2 * L) j - θ) - vKdd L (midAngle (2 * L) j + θ) =
      -4 * ∑ m ∈ range (2 * L), chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) *
        ((m : ℝ) ^ 2 * sin ((m : ℝ) * θ)) := by
    unfold vKdd
    have : ∑ m ∈ range (2 * L), chiF L m * (m : ℝ) ^ 2 * cos ((m : ℝ) * (midAngle (2 * L) j - θ)) -
        ∑ m ∈ range (2 * L), chiF L m * (m : ℝ) ^ 2 * cos ((m : ℝ) * (midAngle (2 * L) j + θ)) =
        2 * ∑ m ∈ range (2 * L), chiF L m * sin ((m : ℝ) * midAngle (2 * L) j) *
          ((m : ℝ) ^ 2 * sin ((m : ℝ) * θ)) := by
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun m _ => key m
    linarith
  rw [hsum]
  unfold kKdd
  ring

/-- A periodic `L¹` norm over a half period shifted both ways is a full period. -/
lemma integral_abs_window {g : ℝ → ℝ} (hg : Continuous g) (hper : Function.Periodic g (2 * π))
    (a : ℝ) :
    (∫ θ in (0 : ℝ)..π, |g (a - θ)|) + (∫ θ in (0 : ℝ)..π, |g (a + θ)|) =
      ∫ x in (0 : ℝ)..(2 * π), |g x| := by
  have hc : Continuous fun x => |g x| := hg.abs
  have hp : Function.Periodic (fun x => |g x|) (2 * π) := fun x => by simp [hper x]
  rw [intervalIntegral.integral_comp_sub_left (fun x => |g x|) a,
    intervalIntegral.integral_comp_add_left (fun x => |g x|) a, sub_zero, add_zero,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have := Function.Periodic.intervalIntegral_add_eq hp (a - π) 0
  rw [zero_add, show a - π + 2 * π = a + π by ring] at this
  exact this

lemma integral_abs_le_window {F g : ℝ → ℝ} (hF : Continuous F) (hg : Continuous g)
    (hper : Function.Periodic g (2 * π)) (a : ℝ) {c : ℝ}
    (hpt : ∀ θ, |F θ| ≤ (|g (a - θ)| + |g (a + θ)|) / c) :
    ∫ θ in (0 : ℝ)..π, |F θ| ≤ (∫ x in (0 : ℝ)..(2 * π), |g x|) / c := by
  have h1 : IntervalIntegrable (fun θ => |g (a - θ)|) MeasureTheory.volume 0 π :=
    (by have := hg; fun_prop : Continuous fun θ => |g (a - θ)|).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ => |g (a + θ)|) MeasureTheory.volume 0 π :=
    (by have := hg; fun_prop : Continuous fun θ => |g (a + θ)|).intervalIntegrable _ _
  calc ∫ θ in (0 : ℝ)..π, |F θ|
      ≤ ∫ θ in (0 : ℝ)..π, (|g (a - θ)| + |g (a + θ)|) / c :=
        intervalIntegral.integral_mono_on pi_pos.le (hF.abs.intervalIntegrable _ _)
          ((h1.add h2).div_const _) fun θ _ => hpt θ
    _ = ((∫ θ in (0 : ℝ)..π, |g (a - θ)|) + ∫ θ in (0 : ℝ)..π, |g (a + θ)|) / c := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add h1 h2]
    _ = _ := by rw [integral_abs_window hg hper a]

lemma integral_abs_kK {L : ℕ} (hL : 1 ≤ L) (j : ℕ) :
    ∫ θ in (0 : ℝ)..π, |kK L j θ| ≤ 3 * π / ((2 * L : ℕ) : ℝ) := by
  have hn : (0 : ℝ) < 2 * ((2 * L : ℕ) : ℝ) := by positivity
  have h := integral_abs_le_window (continuous_kK L j) (continuous_vK L) (vK_periodic L)
    (midAngle (2 * L) j) (c := 2 * ((2 * L : ℕ) : ℝ)) (fun θ => by
      rw [kK_eq_vK, abs_div, abs_of_pos hn]
      exact div_le_div_of_nonneg_right (abs_sub _ _) hn.le)
  refine h.trans ?_
  calc (∫ x in (0 : ℝ)..(2 * π), |vK L x|) / (2 * ((2 * L : ℕ) : ℝ))
      ≤ (6 * π) / (2 * ((2 * L : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (integral_abs_vK hL) hn.le
    _ = 3 * π / ((2 * L : ℕ) : ℝ) := by field_simp; ring

lemma integral_abs_kKd {L : ℕ} (hL : 1 ≤ L) (j : ℕ) :
    ∫ θ in (0 : ℝ)..π, |kKd L j θ| ≤ 35 * π / 24 := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hn : (0 : ℝ) < 2 * ((2 * L : ℕ) : ℝ) := by positivity
  have h := integral_abs_le_window (continuous_kKd L j) (continuous_vKd L) (vKd_periodic L)
    (midAngle (2 * L) j) (c := 2 * ((2 * L : ℕ) : ℝ)) (fun θ => by
      rw [kKd_eq_vKd, abs_div, abs_of_pos hn, abs_neg]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) hn.le)
  refine h.trans ?_
  calc (∫ x in (0 : ℝ)..(2 * π), |vKd L x|) / (2 * ((2 * L : ℕ) : ℝ))
      ≤ (35 * π * L / 6) / (2 * ((2 * L : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (integral_abs_vKd hL) hn.le
    _ = 35 * π / 24 := by push_cast; field_simp; ring

lemma integral_abs_kKdd {L : ℕ} (hL : 1 ≤ L) (j : ℕ) :
    ∫ θ in (0 : ℝ)..π, |kKdd L j θ| ≤ 3 * π * L := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hn : (0 : ℝ) < 2 * ((2 * L : ℕ) : ℝ) := by positivity
  have h := integral_abs_le_window (continuous_kKdd L j) (continuous_vKdd L) (vKdd_periodic L)
    (midAngle (2 * L) j) (c := 2 * ((2 * L : ℕ) : ℝ)) (fun θ => by
      rw [kKdd_eq_vKdd, abs_div, abs_of_pos hn]
      exact div_le_div_of_nonneg_right (abs_sub _ _) hn.le)
  refine h.trans ?_
  calc (∫ x in (0 : ℝ)..(2 * π), |vKdd L x|) / (2 * ((2 * L : ℕ) : ℝ))
      ≤ (12 * π * (L : ℝ) ^ 2) / (2 * ((2 * L : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (integral_abs_vKdd hL) hn.le
    _ = 3 * π * L := by push_cast; field_simp; ring

/-! ### The cell estimate and the Lipschitz sum -/

lemma abs_sub_le_integral_abs_deriv {H H' : ℝ → ℝ} (hH : ∀ x, HasDerivAt H (H' x) x)
    (hH' : Continuous H') {a b z y : ℝ} (haz : a ≤ z) (hzy : z ≤ y) (hyb : y ≤ b) :
    |H y - H z| ≤ ∫ x in a..b, |H' x| := by
  have h1 : ∫ x in z..y, H' x = H y - H z :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hH x) (hH'.intervalIntegrable _ _)
  rw [← h1]
  refine (intervalIntegral.abs_integral_le_integral_abs hzy).trans ?_
  exact intervalIntegral.integral_mono_interval haz hzy hyb
    (Filter.Eventually.of_forall fun x => abs_nonneg _) (hH'.abs.intervalIntegrable _ _)

/-- For a `C²` function on `[a, b]`, `|H(y)| ≤ (1/(b-a)) ∫_a^b |H| + ∫_a^b |H'|`. -/
lemma cell_bound {H H' : ℝ → ℝ} (hH : ∀ x, HasDerivAt H (H' x) x) (hHc : Continuous H)
    (hH' : Continuous H') {a b y : ℝ} (hab : a < b) (hya : a ≤ y) (hyb : y ≤ b) :
    |H y| ≤ (1 / (b - a)) * (∫ x in a..b, |H x|) + ∫ x in a..b, |H' x| := by
  set D : ℝ := ∫ x in a..b, |H' x| with hD
  have hpt : ∀ z ∈ Set.Icc a b, |H y| ≤ |H z| + D := by
    intro z hz
    have hdiff : |H y - H z| ≤ D := by
      rcases le_total z y with h | h
      · exact abs_sub_le_integral_abs_deriv hH hH' hz.1 h hyb
      · rw [abs_sub_comm]
        exact abs_sub_le_integral_abs_deriv hH hH' hya h hz.2
    calc |H y| = |H z + (H y - H z)| := by ring_nf
      _ ≤ |H z| + |H y - H z| := abs_add_le _ _
      _ ≤ |H z| + D := by linarith
  have hint : ∫ z in a..b, |H y| ≤ ∫ z in a..b, (|H z| + D) :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      ((hHc.abs.intervalIntegrable _ _).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hHc.abs.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hint
  have hba : 0 < b - a := sub_pos.2 hab
  rw [one_div, inv_mul_eq_div, ← sub_nonneg]
  have : (∫ x in a..b, |H x|) / (b - a) + D - |H y| =
      ((∫ x in a..b, |H x|) + (b - a) * D - (b - a) * |H y|) / (b - a) := by
    field_simp
  rw [this]
  exact div_nonneg (by linarith) hba.le

/-- The cell constant `C_i = (n/π) ∫_{cell_i} |K_j'| + ∫_{cell_i} |K_j''|`, for the `i`-th cell
`[iπ/n, (i+1)π/n]` of the grid of size `n = 2L`. -/
noncomputable def cellC (L j i : ℕ) : ℝ :=
  (((2 * L : ℕ) : ℝ) / π) * (∫ x in ((i : ℝ) * π / ((2 * L : ℕ) : ℝ))..(((i : ℝ) + 1) * π / ((2 * L : ℕ) : ℝ)),
      |kKd L j x|) +
    ∫ x in ((i : ℝ) * π / ((2 * L : ℕ) : ℝ))..(((i : ℝ) + 1) * π / ((2 * L : ℕ) : ℝ)), |kKdd L j x|

lemma kKd_le_cellC {L : ℕ} (hL : 1 ≤ L) (j i : ℕ) {u : ℝ} (hu : |u| ≤ π / (2 * ((2 * L : ℕ) : ℝ))) :
    |kKd L j (midAngle (2 * L) i + u)| ≤ cellC L j i := by
  have hn : (0 : ℝ) < ((2 * L : ℕ) : ℝ) := by positivity
  have hab : (i : ℝ) * π / ((2 * L : ℕ) : ℝ) < ((i : ℝ) + 1) * π / ((2 * L : ℕ) : ℝ) := by
    rw [div_lt_div_iff_of_pos_right hn]; nlinarith [pi_pos]
  have hmid : midAngle (2 * L) i = (i : ℝ) * π / ((2 * L : ℕ) : ℝ) +
      π / (2 * ((2 * L : ℕ) : ℝ)) := by
    unfold midAngle; field_simp
  have hu' := abs_le.1 hu
  have h := cell_bound (H := kKd L j) (H' := kKdd L j) (hasDerivAt_kKd L j) (continuous_kKd L j)
    (continuous_kKdd L j) hab (y := midAngle (2 * L) i + u)
    (by rw [hmid]; linarith [hu'.1]) (by
      rw [hmid]
      have : ((i : ℝ) + 1) * π / ((2 * L : ℕ) : ℝ) = (i : ℝ) * π / ((2 * L : ℕ) : ℝ) +
          2 * (π / (2 * ((2 * L : ℕ) : ℝ))) := by field_simp
      linarith [hu'.2])
  have hba : ((i : ℝ) + 1) * π / ((2 * L : ℕ) : ℝ) - (i : ℝ) * π / ((2 * L : ℕ) : ℝ) =
      π / ((2 * L : ℕ) : ℝ) := by field_simp; ring
  rw [hba] at h
  have e : 1 / (π / ((2 * L : ℕ) : ℝ)) = ((2 * L : ℕ) : ℝ) / π := by
    field_simp
  rw [e] at h
  exact h

lemma sum_cellC {L : ℕ} (hL : 1 ≤ L) (j : ℕ) :
    ∑ i ∈ range (2 * L), cellC L j i ≤ 35 * ((2 * L : ℕ) : ℝ) / 24 + 3 * π * L := by
  have hn : (0 : ℝ) < ((2 * L : ℕ) : ℝ) := by positivity
  set a : ℕ → ℝ := fun k => (k : ℝ) * π / ((2 * L : ℕ) : ℝ) with ha
  have ha' : ∀ i : ℕ, ((i : ℝ) + 1) * π / ((2 * L : ℕ) : ℝ) = a (i + 1) := by
    intro i; simp [ha]
  have a0 : a 0 = 0 := by simp [ha]
  have an : a (2 * L) = π := by simp [ha]; field_simp
  have e1 : ∑ i ∈ range (2 * L), ∫ x in a i..a (i + 1), |kKd L j x| = ∫ x in (0 : ℝ)..π, |kKd L j x| := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x => |kKd L j x|) (fun k _ => (continuous_kKd L j).abs.intervalIntegrable _ _), a0, an]
  have e2 : ∑ i ∈ range (2 * L), ∫ x in a i..a (i + 1), |kKdd L j x| = ∫ x in (0 : ℝ)..π, |kKdd L j x| := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x => |kKdd L j x|) (fun k _ => (continuous_kKdd L j).abs.intervalIntegrable _ _), a0, an]
  have hC : ∀ i : ℕ, cellC L j i = (((2 * L : ℕ) : ℝ) / π) * (∫ x in a i..a (i + 1), |kKd L j x|) +
      ∫ x in a i..a (i + 1), |kKdd L j x| := by
    intro i
    unfold cellC
    rw [ha']
  simp_rw [hC]
  rw [sum_add_distrib, ← mul_sum, e1, e2]
  have b1 := integral_abs_kKd hL j
  have b2 := integral_abs_kKdd hL j
  have : ((2 * L : ℕ) : ℝ) / π * (35 * π / 24) = 35 * ((2 * L : ℕ) : ℝ) / 24 := by
    field_simp
  calc ((2 * L : ℕ) : ℝ) / π * (∫ x in (0 : ℝ)..π, |kKd L j x|) + ∫ x in (0 : ℝ)..π, |kKdd L j x|
      ≤ ((2 * L : ℕ) : ℝ) / π * (35 * π / 24) + 3 * π * L := by
        gcongr
    _ = _ := by rw [this]

end FormalResearch.ModularBootstrap.Integrality
