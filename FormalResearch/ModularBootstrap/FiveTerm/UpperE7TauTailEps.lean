module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailDetune
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7CellTotal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Ray
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit

/-!
# FIVE-U package E7, part 95: the summed detunings of the far pairs `k > 2 N_split` (`TauTailReg`)

`pair_term_bound`: given the separation data of the tail (`θ (χ_k - ξ_*) ≤ χ_k ∓ x`, `r ≤ χ_k - ξ_*`, and the polynomial growth
`(k/N)^b r ≤ χ_k - ξ_*`), for `c` large and `k ≥ 2N + 1`: `0 < ε'_k ≤ 1/8` and
`ε'_k² (sinh^{-2}(π(χ_k - x)/2) + sinh^{-2}(π(χ_k + x)/2)) ≤ M / k²`.
Proof: `ε'_k ≤ 1/(4 M_c'(χ_k)) ≤ C/(4c)` (`UpperE1.ray_bounds`), `sinh^{-2} z ≤ C' e^{-2z}` for `z ≥ z₀`, and
`e^{-V} ≤ m!/V^m` with `V = π θ r (k/N)^b`, `m b ≥ 2`, `N ≤ ν₀ c`.  The sum of the right-hand sides is `O(1/N) = O(1/c)`.
Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real Nat

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap

lemma inv_sinh_sq_le {z z0 : ℝ} (hz0 : 0 < z0) (hz : z0 ≤ z) :
    1 / Real.sinh z ^ 2 ≤ 4 / (1 - Real.exp (-(2 * z0))) ^ 2 * Real.exp (-(2 * z)) := by
  have hz1 : 0 < z := hz0.trans_le hz
  have hq : Real.exp (-(2 * z)) ≤ Real.exp (-(2 * z0)) := Real.exp_le_exp.mpr (by linarith)
  have hq0 : Real.exp (-(2 * z0)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hd : 0 < 1 - Real.exp (-(2 * z0)) := by linarith
  have hsh : Real.sinh z = Real.exp z * (1 - Real.exp (-(2 * z))) / 2 := by
    rw [Real.sinh_eq]
    have : Real.exp (-z) = Real.exp z * Real.exp (-(2 * z)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have hlow : (1 - Real.exp (-(2 * z0))) / 2 * Real.exp z ≤ Real.sinh z := by
    rw [hsh]
    have := Real.exp_pos z
    nlinarith
  have hpos : 0 < (1 - Real.exp (-(2 * z0))) / 2 * Real.exp z := by positivity
  have h2 : ((1 - Real.exp (-(2 * z0))) / 2 * Real.exp z) ^ 2 ≤ Real.sinh z ^ 2 :=
    pow_le_pow_left₀ hpos.le hlow 2
  have e : 4 / (1 - Real.exp (-(2 * z0))) ^ 2 * Real.exp (-(2 * z)) =
      1 / ((1 - Real.exp (-(2 * z0))) / 2 * Real.exp z) ^ 2 := by
    have : Real.exp (-(2 * z)) = 1 / Real.exp z ^ 2 := by
      rw [show -(2 * z) = -(z + z) by ring, Real.exp_neg, Real.exp_add]; field_simp
    rw [this]; field_simp; norm_num
  rw [e]
  exact one_div_le_one_div_of_le (by positivity) h2

lemma exp_neg_le_poly {b v0 s : ℝ} (_hb : 0 < b) (hv0 : 0 < v0) (hs : 1 ≤ s) (m : ℕ) (hm : 2 ≤ b * m) :
    Real.exp (-(v0 * s ^ b)) ≤ (m ! : ℝ) / v0 ^ m / s ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hV : 0 < v0 * s ^ b := by positivity
  have h1 := Real.pow_div_factorial_le_exp (v0 * s ^ b) hV.le m
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  have h2 : s ^ 2 ≤ (s ^ b) ^ m := by
    rw [← Real.rpow_natCast (s ^ b) m, ← Real.rpow_mul hs0.le]
    have : s ^ (2 : ℝ) ≤ s ^ (b * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hs hm
    simpa [Real.rpow_two] using this
  have hVm : (v0 * s ^ b) ^ m = v0 ^ m * (s ^ b) ^ m := mul_pow _ _ _
  have hp : 0 < (v0 * s ^ b) ^ m / m ! := by positivity
  rw [Real.exp_neg, ← one_div]
  refine (one_div_le_one_div_of_le hp h1).trans ?_
  rw [one_div_div, hVm, div_div]
  refine div_le_div_of_nonneg_left hf.le (by positivity) ?_
  nlinarith [pow_pos hv0 m, h2]

lemma eta_pos_of {P : UpperParams} {c : ℝ} {k : ℕ} (h : 0 < coshm1 P c k) : 0 < eta P c k := by
  unfold eta etaOfCoshm1
  rw [max_eq_left h.le]
  have := Real.arcosh_pos (x := 1 + coshm1 P c k) (by linarith)
  positivity

theorem pair_term_bound (P : UpperParams) {θ r b : ℝ} (hθ : 0 < θ) (hr : 0 < r) (hb : 0 < b) :
    ∃ M c2 : ℝ, 0 ≤ M ∧ 1 ≤ c2 ∧ ∀ c : ℝ, c2 ≤ c → ∀ Ce : ℝ, HeightHyps P Ce c → ∀ x : ℝ,
      (∀ k : ℕ, 2 * Nsplit P.toCutoffParams c + 1 ≤ k →
        θ * (chiTilde P.toCutoffParams c k - xiStar) ≤ chiTilde P.toCutoffParams c k - x ∧
        θ * (chiTilde P.toCutoffParams c k - xiStar) ≤ x + chiTilde P.toCutoffParams c k ∧
        r ≤ chiTilde P.toCutoffParams c k - xiStar ∧
        ((k : ℝ) / (Nsplit P.toCutoffParams c : ℝ)) ^ b * r ≤ chiTilde P.toCutoffParams c k - xiStar) →
      ∀ k : ℕ, 2 * Nsplit P.toCutoffParams c + 1 ≤ k →
        0 < epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8 ∧
        epsPrime P c k ^ 2 * (1 / Real.sinh (π * (x - chiTilde P.toCutoffParams c k) / 2) ^ 2 +
          1 / Real.sinh (π * (x + chiTilde P.toCutoffParams c k) / 2) ^ 2) ≤ M / (k : ℝ) ^ 2 := by
  obtain ⟨C, hC1, c1r, hc1r, hray⟩ := ray_bounds P.toCutoffParams hr
  have hpi := Real.pi_pos
  have hν0 := P.ν0_pos
  set z0 : ℝ := π * θ * r / 2 with hz0def
  have hz0 : 0 < z0 := by positivity
  set K1 : ℝ := 4 / (1 - Real.exp (-(2 * z0))) ^ 2 with hK1
  set v0 : ℝ := π * θ * r with hv0def
  have hv0 : 0 < v0 := by positivity
  set m : ℕ := ⌈2 / b⌉₊ with hm
  have hbm : 2 ≤ b * m := by
    have h1 : 2 / b ≤ (m : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hb] at h1; linarith
  set K3 : ℝ := K1 * ((m ! : ℝ) / v0 ^ m) * P.ν0 ^ 2 with hK3
  have hK1p : 0 ≤ K1 := by positivity
  have hK3p : 0 ≤ K3 := by positivity
  refine ⟨C ^ 2 * K3 / 8, max (max c1r (2 / P.ν0)) 1, by positivity,
    le_max_right _ _, fun c hc Ce hH x hsep k hk => ?_⟩
  have hcc1 : c1r ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcν : 2 / P.ν0 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  obtain ⟨hN1, hN2⟩ := nsplit_ge P.toCutoffParams hcν
  set N : ℕ := Nsplit P.toCutoffParams c with hNdef
  have hN0 : (0 : ℝ) < N := by linarith
  have hNle : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hN1n : 1 ≤ N := by exact_mod_cast hN1
  have hk2 : 2 ≤ k := by omega
  have hkN : (N : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : N + 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨h1, h2, h3, h4⟩ := hsep k hk
  set χ : ℝ := chiTilde P.toCutoffParams c k with hχ
  have hχc : χ = chiSh P.toCutoffParams c (k : ℝ) := UpperE2.chiTilde_eq_chiSh P.toCutoffParams c (by omega)
  have hχr : xiStar + r ≤ χ := by linarith
  obtain ⟨hMl, hMu, -⟩ := hray c hcc1 χ hχr
  have hχ0 : 0 ≤ χ := by linarith [xiStar_pos]
  have hMpos : 0 < deriv (Mc P.toCutoffParams c) χ := by
    refine lt_of_lt_of_le ?_ hMl
    have : 0 < c * (1 + χ) := by positivity
    exact mul_pos (inv_pos.mpr (by linarith)) this
  obtain ⟨hcosh, hetalt, -, heps8⟩ := hH.1 k hk2
  have hepsdef : epsPrime P c k = eta P c k / deriv (Mc P.toCutoffParams c) χ := by
    unfold epsPrime; rw [hχc]
  have heta0 := eta_pos_of hcosh
  have hε0 : 0 < epsPrime P c k := by rw [hepsdef]; positivity
  refine ⟨hε0, heps8, ?_⟩
  -- size of the detuning
  have hεC : epsPrime P c k ≤ C / (4 * c) := by
    rw [hepsdef, div_le_iff₀ hMpos]
    have h1c : 0 < c * (1 + χ) := by positivity
    have : C / (4 * c) * deriv (Mc P.toCutoffParams c) χ ≥ C / (4 * c) * (C⁻¹ * (c * (1 + χ))) :=
      mul_le_mul_of_nonneg_left hMl (by positivity)
    have e : C / (4 * c) * (C⁻¹ * (c * (1 + χ))) = (1 + χ) / 4 := by
      field_simp
    have : (1 + χ) / 4 ≥ 1 / 4 := by linarith
    linarith
  have hε2 : epsPrime P c k ^ 2 ≤ (C / (4 * c)) ^ 2 := pow_le_pow_left₀ hε0.le hεC 2
  -- the two sinh factors
  set w : ℝ := χ - xiStar with hw
  have hw0 : 0 < w := by linarith
  have hgrowth : Real.exp (-(π * θ * w)) ≤ (m ! : ℝ) / v0 ^ m / ((k : ℝ) / N) ^ 2 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (exp_neg_le_poly hb hv0 ?_ m hbm)
    · have : v0 * ((k : ℝ) / N) ^ b = π * θ * (((k : ℝ) / N) ^ b * r) := by rw [hv0def]; ring
      rw [this]
      have : π * θ * (((k : ℝ) / N) ^ b * r) ≤ π * θ * w := by
        apply mul_le_mul_of_nonneg_left h4 (by positivity)
      linarith
    · rw [le_div_iff₀ hN0]; linarith
  have hbd : ∀ z : ℝ, π * θ * w / 2 ≤ z → 1 / Real.sinh z ^ 2 ≤ K3 * c ^ 2 / (k : ℝ) ^ 2 := by
    intro z hz
    have hz0' : z0 ≤ z := by
      refine le_trans ?_ hz
      rw [hz0def]
      have : π * θ * r ≤ π * θ * w := mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    refine (inv_sinh_sq_le hz0 hz0').trans ?_
    have hex : Real.exp (-(2 * z)) ≤ Real.exp (-(π * θ * w)) := Real.exp_le_exp.mpr (by linarith)
    have hq : (m ! : ℝ) / v0 ^ m / ((k : ℝ) / N) ^ 2 = (m ! : ℝ) / v0 ^ m * (N : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      field_simp
    have hN2' : (N : ℝ) ^ 2 ≤ P.ν0 ^ 2 * c ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hN0.le hNle 2
    calc 4 / (1 - Real.exp (-(2 * z0))) ^ 2 * Real.exp (-(2 * z))
        ≤ K1 * ((m ! : ℝ) / v0 ^ m * (N : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
          rw [← hq, hK1]
          exact mul_le_mul_of_nonneg_left (hex.trans hgrowth) (by positivity)
      _ ≤ K1 * ((m ! : ℝ) / v0 ^ m * (P.ν0 ^ 2 * c ^ 2) / (k : ℝ) ^ 2) := by
          gcongr
      _ = K3 * c ^ 2 / (k : ℝ) ^ 2 := by rw [hK3]; ring
  have hs1 : 1 / Real.sinh (π * (x - χ) / 2) ^ 2 ≤ K3 * c ^ 2 / (k : ℝ) ^ 2 := by
    rw [show π * (x - χ) / 2 = -(π * (χ - x) / 2) by ring, Real.sinh_neg, neg_sq]
    refine hbd _ ?_
    have : π * θ * w ≤ π * (χ - x) := by
      calc π * θ * w = π * (θ * w) := by ring
        _ ≤ π * (χ - x) := mul_le_mul_of_nonneg_left h1 hpi.le
    linarith
  have hs2 : 1 / Real.sinh (π * (x + χ) / 2) ^ 2 ≤ K3 * c ^ 2 / (k : ℝ) ^ 2 := by
    refine hbd _ ?_
    have : π * θ * w ≤ π * (x + χ) := by
      calc π * θ * w = π * (θ * w) := by ring
        _ ≤ π * (x + χ) := mul_le_mul_of_nonneg_left h2 hpi.le
    linarith
  have hsum := add_le_add hs1 hs2
  calc epsPrime P c k ^ 2 * (1 / Real.sinh (π * (x - χ) / 2) ^ 2 + 1 / Real.sinh (π * (x + χ) / 2) ^ 2)
      ≤ (C / (4 * c)) ^ 2 * (K3 * c ^ 2 / (k : ℝ) ^ 2 + K3 * c ^ 2 / (k : ℝ) ^ 2) := by
        apply mul_le_mul hε2 hsum (by positivity) (by positivity)
    _ = C ^ 2 * K3 / 8 / (k : ℝ) ^ 2 := by field_simp; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pair_term_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_term_bound

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

lemma eta_pos_ofOf (D : UpperDatum) {P : UpperParams} {c : ℝ} {k : ℕ} (h : 0 < coshm1Of D P c k) : 0 < etaOf D P c k := by
  unfold etaOf etaOfCoshm1
  rw [max_eq_left h.le]
  have := Real.arcosh_pos (x := 1 + coshm1Of D P c k) (by linarith)
  positivity


theorem pair_term_boundOf (D : UpperDatum) (P : UpperParams) {θ r b : ℝ} (hθ : 0 < θ) (hr : 0 < r) (hb : 0 < b) :
    ∃ M c2 : ℝ, 0 ≤ M ∧ 1 ≤ c2 ∧ ∀ c : ℝ, c2 ≤ c → ∀ Ce : ℝ, HeightHypsOf D P Ce c → ∀ x : ℝ,
      (∀ k : ℕ, 2 * Nsplit P.toCutoffParams c + 1 ≤ k →
        θ * (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k - xiStar) ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c k - x ∧
        θ * (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k - xiStar) ≤ x + chiTildeOf D.toOuterTipDatum P.toCutoffParams c k ∧
        r ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c k - xiStar ∧
        ((k : ℝ) / (Nsplit P.toCutoffParams c : ℝ)) ^ b * r ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c k - xiStar) →
      ∀ k : ℕ, 2 * Nsplit P.toCutoffParams c + 1 ≤ k →
        0 < epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8 ∧
        epsPrimeOf D P c k ^ 2 * (1 / Real.sinh (π * (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) / 2) ^ 2 +
          1 / Real.sinh (π * (x + chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) / 2) ^ 2) ≤ M / (k : ℝ) ^ 2 := by
  obtain ⟨C, hC1, c1r, hc1r, hray⟩ := ray_boundsOf D.toOuterStripDatum P.toCutoffParams hr
  have hpi := Real.pi_pos
  have hν0 := P.ν0_pos
  set z0 : ℝ := π * θ * r / 2 with hz0def
  have hz0 : 0 < z0 := by positivity
  set K1 : ℝ := 4 / (1 - Real.exp (-(2 * z0))) ^ 2 with hK1
  set v0 : ℝ := π * θ * r with hv0def
  have hv0 : 0 < v0 := by positivity
  set m : ℕ := ⌈2 / b⌉₊ with hm
  have hbm : 2 ≤ b * m := by
    have h1 : 2 / b ≤ (m : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hb] at h1; linarith
  set K3 : ℝ := K1 * ((m ! : ℝ) / v0 ^ m) * P.ν0 ^ 2 with hK3
  have hK1p : 0 ≤ K1 := by positivity
  have hK3p : 0 ≤ K3 := by positivity
  refine ⟨C ^ 2 * K3 / 8, max (max c1r (2 / P.ν0)) 1, by positivity,
    le_max_right _ _, fun c hc Ce hH x hsep k hk => ?_⟩
  have hcc1 : c1r ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcν : 2 / P.ν0 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  obtain ⟨hN1, hN2⟩ := nsplit_ge P.toCutoffParams hcν
  set N : ℕ := Nsplit P.toCutoffParams c with hNdef
  have hN0 : (0 : ℝ) < N := by linarith
  have hNle : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hN1n : 1 ≤ N := by exact_mod_cast hN1
  have hk2 : 2 ≤ k := by omega
  have hkN : (N : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : N + 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨h1, h2, h3, h4⟩ := hsep k hk
  set χ : ℝ := chiTildeOf D.toOuterTipDatum P.toCutoffParams c k with hχ
  have hχc : χ = chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ) := UpperE2.chiTildeOf_eq_chiShOf D.toOuterTipDatum P.toCutoffParams c (by omega)
  have hχr : xiStar + r ≤ χ := by linarith
  obtain ⟨hMl, hMu, -⟩ := hray c hcc1 χ hχr
  have hχ0 : 0 ≤ χ := by linarith [xiStar_pos]
  have hMpos : 0 < deriv (McOf D.toOuterStripDatum P.toCutoffParams c) χ := by
    refine lt_of_lt_of_le ?_ hMl
    have : 0 < c * (1 + χ) := by positivity
    exact mul_pos (inv_pos.mpr (by linarith)) this
  obtain ⟨hcosh, hetalt, -, heps8⟩ := hH.1 k hk2
  have hepsdef : epsPrimeOf D P c k = etaOf D P c k / deriv (McOf D.toOuterStripDatum P.toCutoffParams c) χ := by
    unfold epsPrimeOf; rw [hχc]
  have heta0 := eta_pos_ofOf D hcosh
  have hε0 : 0 < epsPrimeOf D P c k := by rw [hepsdef]; positivity
  refine ⟨hε0, heps8, ?_⟩
  -- size of the detuning
  have hεC : epsPrimeOf D P c k ≤ C / (4 * c) := by
    rw [hepsdef, div_le_iff₀ hMpos]
    have h1c : 0 < c * (1 + χ) := by positivity
    have : C / (4 * c) * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) χ ≥ C / (4 * c) * (C⁻¹ * (c * (1 + χ))) :=
      mul_le_mul_of_nonneg_left hMl (by positivity)
    have e : C / (4 * c) * (C⁻¹ * (c * (1 + χ))) = (1 + χ) / 4 := by
      field_simp
    have : (1 + χ) / 4 ≥ 1 / 4 := by linarith
    linarith
  have hε2 : epsPrimeOf D P c k ^ 2 ≤ (C / (4 * c)) ^ 2 := pow_le_pow_left₀ hε0.le hεC 2
  -- the two sinh factors
  set w : ℝ := χ - xiStar with hw
  have hw0 : 0 < w := by linarith
  have hgrowth : Real.exp (-(π * θ * w)) ≤ (m ! : ℝ) / v0 ^ m / ((k : ℝ) / N) ^ 2 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (exp_neg_le_poly hb hv0 ?_ m hbm)
    · have : v0 * ((k : ℝ) / N) ^ b = π * θ * (((k : ℝ) / N) ^ b * r) := by rw [hv0def]; ring
      rw [this]
      have : π * θ * (((k : ℝ) / N) ^ b * r) ≤ π * θ * w := by
        apply mul_le_mul_of_nonneg_left h4 (by positivity)
      linarith
    · rw [le_div_iff₀ hN0]; linarith
  have hbd : ∀ z : ℝ, π * θ * w / 2 ≤ z → 1 / Real.sinh z ^ 2 ≤ K3 * c ^ 2 / (k : ℝ) ^ 2 := by
    intro z hz
    have hz0' : z0 ≤ z := by
      refine le_trans ?_ hz
      rw [hz0def]
      have : π * θ * r ≤ π * θ * w := mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    refine (inv_sinh_sq_le hz0 hz0').trans ?_
    have hex : Real.exp (-(2 * z)) ≤ Real.exp (-(π * θ * w)) := Real.exp_le_exp.mpr (by linarith)
    have hq : (m ! : ℝ) / v0 ^ m / ((k : ℝ) / N) ^ 2 = (m ! : ℝ) / v0 ^ m * (N : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      field_simp
    have hN2' : (N : ℝ) ^ 2 ≤ P.ν0 ^ 2 * c ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hN0.le hNle 2
    calc 4 / (1 - Real.exp (-(2 * z0))) ^ 2 * Real.exp (-(2 * z))
        ≤ K1 * ((m ! : ℝ) / v0 ^ m * (N : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
          rw [← hq, hK1]
          exact mul_le_mul_of_nonneg_left (hex.trans hgrowth) (by positivity)
      _ ≤ K1 * ((m ! : ℝ) / v0 ^ m * (P.ν0 ^ 2 * c ^ 2) / (k : ℝ) ^ 2) := by
          gcongr
      _ = K3 * c ^ 2 / (k : ℝ) ^ 2 := by rw [hK3]; ring
  have hs1 : 1 / Real.sinh (π * (x - χ) / 2) ^ 2 ≤ K3 * c ^ 2 / (k : ℝ) ^ 2 := by
    rw [show π * (x - χ) / 2 = -(π * (χ - x) / 2) by ring, Real.sinh_neg, neg_sq]
    refine hbd _ ?_
    have : π * θ * w ≤ π * (χ - x) := by
      calc π * θ * w = π * (θ * w) := by ring
        _ ≤ π * (χ - x) := mul_le_mul_of_nonneg_left h1 hpi.le
    linarith
  have hs2 : 1 / Real.sinh (π * (x + χ) / 2) ^ 2 ≤ K3 * c ^ 2 / (k : ℝ) ^ 2 := by
    refine hbd _ ?_
    have : π * θ * w ≤ π * (x + χ) := by
      calc π * θ * w = π * (θ * w) := by ring
        _ ≤ π * (x + χ) := mul_le_mul_of_nonneg_left h2 hpi.le
    linarith
  have hsum := add_le_add hs1 hs2
  calc epsPrimeOf D P c k ^ 2 * (1 / Real.sinh (π * (x - χ) / 2) ^ 2 + 1 / Real.sinh (π * (x + χ) / 2) ^ 2)
      ≤ (C / (4 * c)) ^ 2 * (K3 * c ^ 2 / (k : ℝ) ^ 2 + K3 * c ^ 2 / (k : ℝ) ^ 2) := by
        apply mul_le_mul hε2 hsum (by positivity) (by positivity)
    _ = C ^ 2 * K3 / 8 / (k : ℝ) ^ 2 := by field_simp; ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pair_term_boundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_term_boundOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
