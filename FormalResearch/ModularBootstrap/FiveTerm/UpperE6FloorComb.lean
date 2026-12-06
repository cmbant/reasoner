module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6ThetaSize
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HoleAux
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5HiClose
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Bound

/-!
# FIVE-U package E6, step S8: the comparison comb of the floor and its width data

`floorComb`: `e_k = 0` for `k ≤ N_split/2`, `e_k = η♯_k xj1(k)` for `N_split/2 < k ≤ N_split` (so `e_k² = cmbW_k`, `θ = 0`;
`e_k ≤ ε'_k` by `coshm1_ge_II`), and `e_k = ε'_k = η_k xj1(k)` for `k > N_split`.
`floorComb_close`: `(E0)`, `(E1) e_k² ≤ 4 xj1(k)²` and the additive closeness
`|e_k² - cmbW_k| ≤ C_η (log c/c) xj1(k)²` for every `k > N_split/2` (`high_close` on `(N, 2N]`, `η = η♯` beyond `2N`).
`floorComb_theta`: with `θ = thetaOf`, the data `(E3)`, `1 + θ ≥ 0`, `|θ_n| ≤ 1/2`, `|θ_n| + thetaCost ≤ K log c/c` for every `n ≥ N_split`
(`theta_size`).  Class: proved.
-/

@[expose] public section

open Set Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb UpperDesign UpperE1 UpperE2 OuterStrip FormalResearch.Special

/-- The comparison comb of the Region-II floor. -/
noncomputable def floorComb (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ :=
  if k < Nsplit P.toCutoffParams c / 2 + 1 then 0
  else if k ≤ Nsplit P.toCutoffParams c then etaSharp P c (k : ℝ) * xj1 P.toCutoffParams c (k : ℝ)
  else epsPrime P c k

lemma epsPrime_eq (P : UpperParams) (c : ℝ) (k : ℕ) :
    epsPrime P c k = eta P c k * xj1 P.toCutoffParams c (k : ℝ) := by
  unfold epsPrime xj1; rw [div_eq_mul_inv]

/-- The comparison comb of the Region-II floor over `D`. -/
noncomputable def floorCombOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ :=
  if k < Nsplit P.toCutoffParams c / 2 + 1 then 0
  else if k ≤ Nsplit P.toCutoffParams c then
    etaSharpOf D.toOuterTipDatum P c (k : ℝ) * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ)
  else epsPrimeOf D P c k

lemma epsPrimeOf_eq (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) :
    epsPrimeOf D P c k = etaOf D P c k * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) := by
  unfold epsPrimeOf xj1Of; rw [div_eq_mul_inv]

lemma floorCombOf_virasoro (P : UpperParams) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    floorCombOf virasoroUpperDatum P c k = floorComb P c k := by
  unfold floorCombOf floorComb
  split_ifs with h1 h2
  · rfl
  · rw [virasoroUpperDatum_toOuterTipDatum, etaSharpOf_virasoro P hc]; rfl
  · unfold epsPrimeOf epsPrime etaOf eta coshm1Of coshm1
    split_ifs <;> rfl

/-- Beyond `N_split` the height is the comparison height at `χ^sh_k`. -/
theorem etaOf_far (D : UpperDatum) (P : UpperParams) (_hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ k : ℕ, Nsplit P.toCutoffParams c < k →
      0 < coshm1II P c (chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ)) ∧
      etaOf D P c k = Real.arcosh (1 + coshm1II P c (chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ))) / (2 * π) := by
  have hν0 : 0 < P.ν0 := P.toCutoffParams.ν0_pos
  have hKd := P.Kδ_pos
  refine ⟨max (max 2 ((16 * P.Kδ) ^ 2 + 1)) (max (2 / P.ν0) (2 * ((P.n0 : ℝ) + 1) / P.ν0)), by simp, fun c hc k hk => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hc2, hcd⟩, hc3, hc4⟩ := hc
  have hc1 : 1 < c := by linarith
  have hNge := nsplit_ge P.toCutoffParams hc3
  have hk1 : (1 : ℝ) ≤ k := by
    have : (Nsplit P.toCutoffParams c : ℝ) + 1 ≤ k := by exact_mod_cast hk
    linarith [hNge.1]
  have hn0 : ¬ k ≤ P.n0 := by
    intro h
    have h3 : 2 * ((P.n0 : ℝ) + 1) ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc4; linarith
    have : (k : ℝ) ≤ P.n0 := by exact_mod_cast h
    have h5 : (Nsplit P.toCutoffParams c : ℝ) + 1 ≤ k := by exact_mod_cast hk
    nlinarith only [hNge.2, h3, this, h5]
  have hcosh : coshm1Of D P c k = coshm1II P c (chiShOf D.toOuterStripDatum P.toCutoffParams c k) := by
    unfold coshm1Of
    rw [ite_eq_right hn0, ite_eq_right (by omega)]
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ1 := (delta_lt_quarter P.toCutoffParams hcd).le
  have hxs : xiStar < chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ) := (chiShOf_spec D.toOuterStripDatum P.toCutoffParams (by linarith) hk1).1
  have hX := (coshm1II_facts P hc1 hxs hδ0 hδ1).1
  refine ⟨hX, ?_⟩
  unfold etaOf etaOfCoshm1
  rw [hcosh, max_eq_left hX.le]

theorem eta_far (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ k : ℕ, Nsplit P.toCutoffParams c < k →
      0 < coshm1II P c (chiSh P.toCutoffParams c (k : ℝ)) ∧
      eta P c k = Real.arcosh (1 + coshm1II P c (chiSh P.toCutoffParams c (k : ℝ))) / (2 * π) := by
  obtain ⟨c1, hc1, h⟩ := etaOf_far virasoroUpperDatum P hν
  refine ⟨c1, hc1, fun c hc k hk => ?_⟩
  have h1 := h c hc k hk
  have heq : etaOf virasoroUpperDatum P c k = eta P c k := by
    unfold etaOf eta coshm1Of coshm1
    split_ifs with hn0 hN
    · rfl
    · omega
    · rfl
  rw [heq] at h1
  exact h1

set_option maxHeartbeats 1000000 in
theorem floorCombOf_close (D : UpperDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ Cη : ℝ, 0 ≤ Cη ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, k < Nsplit P.toCutoffParams c / 2 + 1 → floorCombOf D P c k = 0) ∧
      (∀ k : ℕ, Nsplit P.toCutoffParams c / 2 + 1 ≤ k →
        floorCombOf D P c k ^ 2 ≤ 4 * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2) ∧
      (∀ k : ℕ, Nsplit P.toCutoffParams c / 2 + 1 ≤ k →
        |floorCombOf D P c k ^ 2 - cmbWOf D.toOuterTipDatum P c (k : ℝ)| ≤ Cη * (Real.log c / c) * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2) := by
  obtain ⟨C, hC, hhi'⟩ := UpperE8.high_closeOf D P0 hν
  refine ⟨C, hC, fun P hP => ?_⟩
  subst hP
  obtain ⟨c1f, hc1f, hfar⟩ := etaOf_far D P hν
  obtain ⟨c1h, hc1h, hhi⟩ := hhi' P rfl
  obtain ⟨c1e, hc1e, heta⟩ := etaSharp_le P
  obtain ⟨c1m, hc1m, hm⟩ := UpperE8.chiTildeOf_mono D.toOuterTipDatum P.toCutoffParams hν
  refine ⟨max (max c1f c1h) (max c1e c1m), le_trans hc1f (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro c hc
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcf, hch⟩, hce, hcm⟩ := hc
  have hc0 : 0 < c := by linarith
  have hT : c ^ (-1 : ℝ) * Real.log c = Real.log c / c := by rw [Real.rpow_neg_one, inv_mul_eq_div]
  have hxj : ∀ k : ℕ, 0 ≤ xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 := fun k => sq_nonneg _
  have hT0 : 0 ≤ Real.log c / c := by
    have : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
    positivity
  refine ⟨fun k hk => by unfold floorCombOf; rw [ite_eq_left hk], fun k hk => ?_, fun k hk => ?_⟩
  · unfold floorCombOf
    rw [ite_eq_right (by omega)]
    split_ifs with h1
    · have hk1 : (1 : ℝ) ≤ k := by
        have : 1 ≤ k := by omega
        exact_mod_cast this
      have hxi := (hm c hcm).2 (k : ℝ) hk1
      obtain ⟨-, h2⟩ := heta c hce _ hxi
      have h3 : etaSharpOf D.toOuterTipDatum P c (k : ℝ) ≤ 2 := h2
      have h4 : 0 ≤ etaSharpOf D.toOuterTipDatum P c (k : ℝ) := (heta c hce _ hxi).1
      rw [mul_pow]
      have hsq : etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 ≤ 4 := by nlinarith only [h3, h4]
      nlinarith only [mul_le_mul_of_nonneg_right hsq (hxj k)]
    · obtain ⟨hX, hel⟩ := hfar c hcf k (by omega)
      have hk1 : (1 : ℝ) ≤ k := by
        have : 1 ≤ k := by omega
        exact_mod_cast this
      have hxs : xiStar < chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ) := (chiShOf_spec D.toOuterStripDatum P.toCutoffParams hc0 hk1).1
      obtain ⟨h4, h3⟩ := heta c hce _ hxs
      rw [epsPrimeOf_eq D, mul_pow, hel]
      have : (Real.arcosh (1 + coshm1II P c (chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ))) / (2 * π)) ^ 2 ≤ 4 := by
        nlinarith only [h3, h4]
      nlinarith only [mul_le_mul_of_nonneg_right this (hxj k)]
  · unfold floorCombOf
    rw [ite_eq_right (by omega)]
    split_ifs with h1
    · have : (etaSharpOf D.toOuterTipDatum P c (k : ℝ) * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ)) ^ 2 = cmbWOf D.toOuterTipDatum P c (k : ℝ) := rfl
      rw [this, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hC hT0) (hxj k)
    · by_cases h2 : k ≤ 2 * Nsplit P.toCutoffParams c
      · have hh := hhi c hch k (by omega) h2
        rw [hT] at hh
        have : epsPrimeOf D P c k ^ 2 - cmbWOf D.toOuterTipDatum P c (k : ℝ) =
            xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 * (etaOf D P c k ^ 2 - etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2) := by
          rw [epsPrimeOf_eq D]; unfold cmbWOf; ring
        rw [this, abs_mul, abs_of_nonneg (hxj k)]
        calc xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 * |etaOf D P c k ^ 2 - etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2|
            ≤ xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 * (C * (Real.log c / c)) :=
              mul_le_mul_of_nonneg_left hh (hxj k)
          _ = _ := by ring
      · obtain ⟨hX, hel⟩ := hfar c hcf k (by omega)
        have hceq : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) = chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ) := by unfold chiTildeOf; rw [ite_eq_right (not_le.mpr (by exact_mod_cast (by omega : 2 * Nsplit P.toCutoffParams c < k)))]
        have : epsPrimeOf D P c k ^ 2 - cmbWOf D.toOuterTipDatum P c (k : ℝ) = 0 := by
          rw [epsPrimeOf_eq D, hel]; unfold cmbWOf etaSharpOf; rw [hceq]; ring
        rw [this, abs_zero]
        exact mul_nonneg (mul_nonneg hC hT0) (hxj k)

theorem floorComb_close (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ Cη : ℝ, 0 ≤ Cη ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, k < Nsplit P.toCutoffParams c / 2 + 1 → floorComb P c k = 0) ∧
      (∀ k : ℕ, Nsplit P.toCutoffParams c / 2 + 1 ≤ k →
        floorComb P c k ^ 2 ≤ 4 * xj1 P.toCutoffParams c (k : ℝ) ^ 2) ∧
      (∀ k : ℕ, Nsplit P.toCutoffParams c / 2 + 1 ≤ k →
        |floorComb P c k ^ 2 - cmbW P c (k : ℝ)| ≤ Cη * (Real.log c / c) * xj1 P.toCutoffParams c (k : ℝ) ^ 2) := by
  obtain ⟨Cη, hCη, h⟩ := floorCombOf_close virasoroUpperDatum P0 hν
  refine ⟨Cη, hCη, fun P hP => ?_⟩
  obtain ⟨c1, hc1, hc⟩ := h P hP
  refine ⟨c1, hc1, fun c hcc => ?_⟩
  have hc0 : 0 < c := by linarith
  have h1 := hc c hcc
  simp only [floorCombOf_virasoro P hc0, virasoroUpperDatum_toOuterTipDatum, cmbWOf_virasoro P hc0] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.floorComb_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floorComb_close

set_option maxHeartbeats 1000000 in
/-- **The width data of the floor comb**: for `n ≥ N_split` the relative corrections `θ = thetaOfD D.toOuterTipDatum (floorCombOf D)` satisfy
`(E3)`, `1 + θ ≥ 0` on the window, `|θ_n| ≤ 1/2`, and `|θ_n| + thetaCostOf D.toOuterTipDatum ≤ K log c/c`. -/
theorem floorCombOf_theta (D : UpperDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n →
      (∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
        floorCombOf D P c k ^ 2 = cmbWOf D.toOuterTipDatum P c (k : ℝ) * (1 + thetaOfD D.toOuterTipDatum P c (floorCombOf D P c) (k : ℝ))) ∧
      (∀ m ∈ Finset.Icc 1 ⌊c / Real.log c⌋₊,
        0 ≤ 1 + thetaOfD D.toOuterTipDatum P c (floorCombOf D P c) ((n : ℝ) + m) ∧ 0 ≤ 1 + thetaOfD D.toOuterTipDatum P c (floorCombOf D P c) ((n : ℝ) - m)) ∧
      |thetaOfD D.toOuterTipDatum P c (floorCombOf D P c) (n : ℝ)| ≤ 1 / 2 ∧
      |thetaOfD D.toOuterTipDatum P c (floorCombOf D P c) (n : ℝ)| ≤ K * (Real.log c / c) ∧
      thetaCostOf D.toOuterTipDatum P c n ⌊c / Real.log c⌋₊ (thetaOfD D.toOuterTipDatum P c (floorCombOf D P c)) ≤ K * (Real.log c / c) := by
  obtain ⟨Cη, hCη, hfc'⟩ := floorCombOf_close D P0 hν
  obtain ⟨Kθ, Kn, hKθ, hKn, htheta'⟩ := theta_sizeOf D.toOuterTipDatum P0 hν
  set K : ℝ := Kθ * Cη + Kn * Cη with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, fun P hP => ?_⟩
  subst hP
  obtain ⟨c1f, hc1f, hfc⟩ := hfc' P rfl
  obtain ⟨c1t, hc1t, htheta⟩ := htheta' P rfl
  have hν0 : 0 < P.ν0 := P.toCutoffParams.ν0_pos
  refine ⟨max (max c1f c1t) (max (max (20 / P.ν0) (Real.exp (8 / P.ν0))) (max (16 * (K + 1) ^ 2) 3)),
    le_trans hc1f (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro c hc n hnN
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcf, hct⟩, ⟨hc12, hcexp⟩, hcK, hc3⟩ := hc
  have hc0 : 0 < c := by linarith
  have hlogc : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog0 : 0 < Real.log c := by linarith
  set T : ℝ := Real.log c / c with hT
  have hT0 : 0 ≤ T := by positivity
  set j : ℕ := ⌊c / Real.log c⌋₊ with hj
  obtain ⟨hE0, hE1, hH⟩ := hfc c hcf
  have h2c : 2 / P.ν0 ≤ c := le_trans (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 20) hν0.le) hc12
  have hNge := nsplit_ge P.toCutoffParams h2c
  have hN1 : P.ν0 * c - 1 < (Nsplit P.toCutoffParams c : ℝ) := by
    unfold Nsplit; exact Nat.sub_one_lt_floor _
  have hνc : 20 ≤ P.ν0 * c := by have := (div_le_iff₀ hν0).mp hc12; linarith
  have hjle : (j : ℝ) ≤ c / Real.log c := Nat.floor_le (by positivity)
  have hjn : (j : ℝ) ≤ P.ν0 * c / 8 := by
    have h8 : 8 / P.ν0 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr hcexp
    have : c / Real.log c ≤ P.ν0 * c / 8 := by
      rw [div_le_iff₀ hlog0]
      have : 8 ≤ Real.log c * P.ν0 := by rwa [div_le_iff₀ hν0] at h8
      nlinarith only [this, hc0]
    linarith
  set N : ℕ := Nsplit P.toCutoffParams c with hN
  have hnN' : N ≤ n := by exact_mod_cast hnN
  have hlow : N / 2 + 1 ≤ n - j := by
    have h1 : (N / 2 + 1 + j : ℕ) ≤ n := by
      have : ((N / 2 + 1 + j : ℕ) : ℝ) ≤ n := by
        have h2 : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
          have : 2 * (N / 2) ≤ N := by omega
          have : 2 * ((N / 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
          linarith
        push_cast
        have : (N : ℝ) ≤ n := hnN
        nlinarith only [h2, hjn, hN1, hνc, this]
      exact_mod_cast this
    omega
  have hHw : ∀ k : ℕ, n - j ≤ k → k ≤ n + j →
      |floorCombOf D P c k ^ 2 - cmbWOf D.toOuterTipDatum P c (k : ℝ)| ≤ Cη * T * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 :=
    fun k hk1 _ => hH k (by omega)
  obtain ⟨hE3, hpos, hθn, hcost⟩ := htheta c hct n hnN Cη (floorCombOf D P c) hCη hHw
  have hsq : Real.log c ≤ 2 * Real.sqrt c := log_le_two_sqrt hc0
  have hsqc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
  have hsc : 4 * (K + 1) ≤ Real.sqrt c := by
    have h16 : (4 * (K + 1)) ^ 2 ≤ c := by nlinarith only [hcK]
    exact Real.le_sqrt_of_sq_le h16
  have hsc0 : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
  have hTs : T ≤ 2 / Real.sqrt c := by
    rw [hT, div_le_div_iff₀ hc0 hsc0]
    nlinarith only [hsq, hsqc, hsc0]
  have hKT : K * T ≤ 1 / 2 := by
    have h1 : K * T ≤ K * (2 / Real.sqrt c) := mul_le_mul_of_nonneg_left hTs hK0
    have h2 : K * (2 / Real.sqrt c) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hsc0]
      nlinarith only [hsc, hK0]
    linarith
  have hnT : |thetaOfD D.toOuterTipDatum P c (floorCombOf D P c) (n : ℝ)| ≤ K * T := by
    refine hθn.trans ?_
    rw [hK]; nlinarith only [hT0, hKθ, hKn, hCη, mul_nonneg hKθ hCη]
  refine ⟨hE3, hpos, hnT.trans hKT, hnT, ?_⟩
  refine hcost.trans ?_
  rw [hK]; nlinarith only [hT0, hKθ, hKn, hCη, mul_nonneg hKn hCη, mul_nonneg hKθ hCη]

theorem floorComb_theta (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n →
      (∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
        floorComb P c k ^ 2 = cmbW P c (k : ℝ) * (1 + thetaOf P c (floorComb P c) (k : ℝ))) ∧
      (∀ m ∈ Finset.Icc 1 ⌊c / Real.log c⌋₊,
        0 ≤ 1 + thetaOf P c (floorComb P c) ((n : ℝ) + m) ∧ 0 ≤ 1 + thetaOf P c (floorComb P c) ((n : ℝ) - m)) ∧
      |thetaOf P c (floorComb P c) (n : ℝ)| ≤ 1 / 2 ∧
      |thetaOf P c (floorComb P c) (n : ℝ)| ≤ K * (Real.log c / c) ∧
      thetaCost P c n ⌊c / Real.log c⌋₊ (thetaOf P c (floorComb P c)) ≤ K * (Real.log c / c) := by
  obtain ⟨K, hK, h⟩ := floorCombOf_theta virasoroUpperDatum P0 hν
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨c1, hc1, hc⟩ := h P hP
  refine ⟨c1, hc1, fun c hcc n hnN => ?_⟩
  have hc0 : 0 < c := by linarith
  have hfc : floorCombOf virasoroUpperDatum P c = floorComb P c := funext fun k => floorCombOf_virasoro P hc0 k
  have hθ : thetaOfD virasoroOuterTipDatum P c (floorComb P c) = thetaOf P c (floorComb P c) :=
    funext fun a => thetaOfD_virasoro P hc0 (floorComb P c) a
  have h1 := hc c hcc n hnN
  simp only [hfc, virasoroUpperDatum_toOuterTipDatum, cmbWOf_virasoro P hc0, hθ, thetaCostOf_virasoro P hc0] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.floorComb_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floorComb_theta

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
