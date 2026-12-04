module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipSum

/-!
# FIVE-U package E6, step S2 (the tip sum rule, headline)

`tip_sum_rule`: for `x ≥ x_split`, `R (K+1) ≤ N_split`, `c ≤ M K`, `|d| ≤ min(1/100, D_d c^{-1/3})`:
`|[f(χ'_1) + 2 ∑_{k=2}^K f(χ̃_k)] - ∫_{(ξ_*,χ^sh_1]} 2 M_c' f - 2 ∫_1^{K+1/2} f(χ^sh_a) da + (3/2) f(ξ_*) - ε_tip(c,x)| ≤ C/c`,
`f = realLogT x`.  The window `W_t = ξ_* + Q_w λ (K+1)^{2/3}` is below `x - r_0` with `r_0 = (4K_0)^{-1} (ν_0/(2k_{tip}))^{2/3}`
because `χ̃_{N_split} - ξ_* ≥ λ N^{2/3}/(2 K_0)` (`chiSh_sizes`, `taper_zeroth`) while `R = (4 K_0 Q_w)^{3/2}` makes
`W_t - ξ_* ≤ λ N^{2/3}/(4 K_0)`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1 UpperE2 OuterStrip FormalResearch.Special

lemma lam_mul_half_pow {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) :
    lam c * (ν * c / 2) ^ (2 / 3 : ℝ) = (ν / (2 * kTip)) ^ (2 / 3 : ℝ) := by
  have hk := kTip_pos
  unfold lam lambdaComb
  rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, ← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

set_option maxHeartbeats 1000000 in
/-- **The window**: sites, curve and first site lie below `W_t ≤ ξ_* + 1`, and `W_t + r_0 ≤ x` for `x ≥ x_split`. -/
theorem tip_windowOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ R r0 c1 : ℝ, 1 ≤ R ∧ 0 < r0 ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ K : ℕ, 2 ≤ K → R * ((K : ℝ) + 1) ≤ (Nsplit P c : ℝ) → ∀ x : ℝ, xsplitOf D P c ≤ x →
    ∃ Wt : ℝ, K ≤ Nsplit P c ∧ Wt + r0 ≤ x ∧ Wt ≤ xiStar + 1 ∧
      (∀ t ∈ Icc (1 : ℝ) ((K : ℝ) + 1 / 2), chiShOf D.toOuterStripDatum P c t ≤ Wt) ∧
      (∀ k ∈ Finset.Icc 2 K, chiTildeOf D P c k ≤ Wt) ∧ ∀ d : ℝ, |d| ≤ 1 / 100 → chi1Of D P c d ≤ Wt := by
  obtain ⟨K0, hK0, c1z, hc1z, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  obtain ⟨Cz, hCz, c1t, hc1t, htap⟩ := taperOf_zeroth D P hν
  obtain ⟨Q, c1q, hQ, hc1q, hclose⟩ := chi1Of_close D P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  set Qw : ℝ := 5 / 2 + 2 * Cz + Q with hQw
  have hQw1 : 5 / 2 ≤ Qw := by linarith
  have hQwCz : 2 * Cz ≤ Qw := by linarith
  have hQwQ : Q ≤ Qw := by linarith
  set R : ℝ := (4 * K0 * Qw) ^ (3 / 2 : ℝ) with hR
  have h4K : 1 ≤ 4 * K0 * Qw := by nlinarith only [hK0, hQw1]
  have hR23 : R ^ (2 / 3 : ℝ) = 4 * K0 * Qw := by
    rw [hR, ← Real.rpow_mul (by linarith)]; norm_num
  have hR1 : 1 ≤ R := Real.one_le_rpow h4K (by norm_num)
  set r0 : ℝ := (4 * K0)⁻¹ * (P.ν0 / (2 * kTip)) ^ (2 / 3 : ℝ) with hr0def
  have hr0 : 0 < r0 := by positivity
  refine ⟨R, r0, max (max 1 (max c1z c1t)) (max c1q (6 / kTip)), hR1, hr0,
    le_trans (le_max_left 1 _) (le_max_left _ _),
    fun c hc K hK2 hRK x hx => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hc1', hcz, hct⟩, hcq, hc6⟩ := hc
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hkc6 : 6 ≤ kTip * c := by rw [div_le_iff₀ hk] at hc6; linarith
  have hK2r : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  set N : ℕ := Nsplit P c with hNdef
  have hNr : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hν10 : P.ν0 * c ≤ kTip * c / 10 := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    linarith
  have hKN1 : R * ((K : ℝ) + 1) ≤ N := hRK
  have hN3 : 3 ≤ (N : ℝ) := by nlinarith only [hKN1, hR1, hK2r]
  have hKle : (K : ℝ) + 1 ≤ N := by nlinarith only [hKN1, hR1, hK2r]
  have hKN : K ≤ N := by exact_mod_cast (by linarith : (K : ℝ) ≤ N)
  -- the scale N^{2/3}
  have hRN : R ≤ N := by nlinarith only [hKN1, hR1, hK2r]
  have hp : 4 * K0 * Qw ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← hR23]; exact Real.rpow_le_rpow (by linarith) hRN (by norm_num)
  have hq : ((K : ℝ) + 1) ^ (2 / 3 : ℝ) * (4 * K0 * Qw) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← hR23, ← Real.mul_rpow (by linarith) (by linarith), mul_comm]
    exact Real.rpow_le_rpow (by positivity) hKN1 (by norm_num)
  have hp1 : 1 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hK13 : 1 ≤ ((K : ℝ) + 1) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  set W0 : ℝ := Qw * lam c * ((K : ℝ) + 1) ^ (2 / 3 : ℝ) with hW0
  have hW0N : W0 ≤ lam c * (N : ℝ) ^ (2 / 3 : ℝ) / (4 * K0) := by
    rw [le_div_iff₀ (by linarith)]
    have : W0 * (4 * K0) = lam c * (((K : ℝ) + 1) ^ (2 / 3 : ℝ) * (4 * K0 * Qw)) := by rw [hW0]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hq hlam0.le
  have hlamN : lam c * (N : ℝ) ^ (2 / 3 : ℝ) ≤ 1 / 4 :=
    lam_rpow_le hc0 (by linarith) (by linarith)
  -- separation
  have hNk : (N : ℝ) ≤ kTip / 4 * c := by nlinarith only [hNr, hν10, hkc6, hk, hc0]
  obtain ⟨-, hlow, -⟩ := hsz c hcz (N : ℝ) (by linarith) hNk
  have hepsN : epsA c (N : ℝ) = lam c * (N : ℝ) ^ (2 / 3 : ℝ) := rfl
  rw [hepsN] at hlow
  have hDN := htap c hct (N : ℝ) (by linarith) (by linarith)
  have hDN' : Cz * lam c * ((N : ℝ) ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * (N : ℝ) ^ (-(2 / 3) : ℝ)) ≤
      2 * Cz * lam c / (N : ℝ) ^ (2 / 3 : ℝ) := by
    have hN0 : (0 : ℝ) < N := by linarith
    have e1 : (N : ℝ) ^ (-(2 / 3) : ℝ) = ((N : ℝ) ^ (2 / 3 : ℝ))⁻¹ := Real.rpow_neg hN0.le _
    have e2 : (N : ℝ) ^ (-(4 / 3) : ℝ) ≤ (N : ℝ) ^ (-(2 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have e3 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1' (by norm_num)
    have e4 : 0 ≤ (N : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hN0.le _
    have e5 : c ^ (-(2 / 3) : ℝ) * (N : ℝ) ^ (-(2 / 3) : ℝ) ≤ (N : ℝ) ^ (-(2 / 3) : ℝ) := by
      nlinarith only [e3, e4]
    have e6 : 0 ≤ Cz * lam c := by positivity
    calc Cz * lam c * ((N : ℝ) ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * (N : ℝ) ^ (-(2 / 3) : ℝ))
        ≤ Cz * lam c * (2 * (N : ℝ) ^ (-(2 / 3) : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) e6
      _ = 2 * Cz * lam c / (N : ℝ) ^ (2 / 3 : ℝ) := by rw [e1]; field_simp
  have hDN'' : 2 * Cz * lam c / (N : ℝ) ^ (2 / 3 : ℝ) ≤ lam c * (N : ℝ) ^ (2 / 3 : ℝ) / (2 * K0) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h1 : 8 * K0 * Cz ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by nlinarith only [hp, hQwCz, hK0]
    have h2 : 2 * Cz * lam c * (2 * K0) = lam c * (4 * K0 * Cz) := by ring
    rw [h2]
    have h3 : 4 * K0 * Cz ≤ ((N : ℝ) ^ (2 / 3 : ℝ)) * (N : ℝ) ^ (2 / 3 : ℝ) := by
      nlinarith only [h1, hp1, hK0, hCz]
    nlinarith only [h3, hlam0]
  have hxs : lam c * (N : ℝ) ^ (2 / 3 : ℝ) / (2 * K0) ≤ x - xiStar := by
    have h1 : chiShOf D.toOuterStripDatum P c (N : ℝ) - xiStar ≥ K0⁻¹ * (lam c * (N : ℝ) ^ (2 / 3 : ℝ)) := hlow
    have h2 := (abs_le.1 hDN).1
    have h3 : xsplitOf D P c = chiTildeOf D P c (N : ℝ) := rfl
    have h4 : K0⁻¹ * (lam c * (N : ℝ) ^ (2 / 3 : ℝ)) = 2 * (lam c * (N : ℝ) ^ (2 / 3 : ℝ) / (2 * K0)) := by
      field_simp
    have h5 : lam c * (N : ℝ) ^ (2 / 3 : ℝ) / (2 * K0) ≤ lam c * (N : ℝ) ^ (2 / 3 : ℝ) / (2 * K0) := le_rfl
    linarith only [h1, h2, h3, h4, hx, hDN', hDN'']
  -- lower bound for the scale
  have hNhalf : P.ν0 * c / 2 ≤ N := by
    have := Nat.lt_floor_add_one (P.ν0 * c)
    have h1 : P.ν0 * c < (N : ℝ) + 1 := this
    linarith
  have hscale : (P.ν0 / (2 * kTip)) ^ (2 / 3 : ℝ) ≤ lam c * (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← lam_mul_half_pow hc0 hν0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hNhalf (by norm_num)) hlam0.le
  have hsep : W0 + xiStar + r0 ≤ x := by
    have h1 : r0 ≤ lam c * (N : ℝ) ^ (2 / 3 : ℝ) / (4 * K0) := by
      rw [hr0def, le_div_iff₀ (by linarith)]
      calc (4 * K0)⁻¹ * (P.ν0 / (2 * kTip)) ^ (2 / 3 : ℝ) * (4 * K0) =
          (P.ν0 / (2 * kTip)) ^ (2 / 3 : ℝ) := by field_simp
        _ ≤ _ := hscale
    have h2 : lam c * (N : ℝ) ^ (2 / 3 : ℝ) / (2 * K0) = 2 * (lam c * (N : ℝ) ^ (2 / 3 : ℝ) / (4 * K0)) := by
      field_simp; ring
    linarith only [hW0N, h1, h2, hxs]
  -- window
  have hKhalf : (K : ℝ) + 1 / 2 ≤ kTip / 4 * c := by nlinarith only [hNr, hν10, hkc6, hk, hc0, hKle]
  have hW0le : W0 ≤ 1 / 4 := by
    have : lam c * (N : ℝ) ^ (2 / 3 : ℝ) / (4 * K0) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith only [hlamN, hK0]
    linarith only [hW0N, this]
  have hsites : ∀ k ∈ Finset.Icc 2 K, chiTildeOf D P c k ≤ xiStar + W0 := by
    intro k hk'
    obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.1 hk'
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hkK' : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
    have hkb : (k : ℝ) ≤ kTip / 4 * c := by linarith
    have h1 : chiShOf D.toOuterStripDatum P c (k : ℝ) - xiStar ≤ 5 / 2 * (lam c * (k : ℝ) ^ (2 / 3 : ℝ)) :=
      (hsz c hcz (k : ℝ) (by linarith) hkb).2.2.1
    have h2 := (abs_le.1 (htap c hct (k : ℝ) (by linarith) (by
      have : (k : ℝ) ≤ N := by linarith
      linarith))).2
    have hk0 : (0 : ℝ) < k := by linarith
    have e1 : (k : ℝ) ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have e2 : (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have e3 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1' (by norm_num)
    have e4 : 0 ≤ (k : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hk0.le _
    have e5 : c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ 1 := by nlinarith only [e2, e3, e4]
    have e6 : Cz * lam c * ((k : ℝ) ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ)) ≤
        2 * Cz * lam c := by
      have : 0 ≤ Cz * lam c := by positivity
      nlinarith only [e1, e5, this]
    have e7 : (k : ℝ) ^ (2 / 3 : ℝ) ≤ ((K : ℝ) + 1) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hk0.le (by linarith) (by norm_num)
    have e8 : 1 ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hu : lam c * (k : ℝ) ^ (2 / 3 : ℝ) ≤ lam c * ((K : ℝ) + 1) ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left e7 hlam0.le
    have hv : lam c ≤ lam c * ((K : ℝ) + 1) ^ (2 / 3 : ℝ) := by nlinarith only [hK13, hlam0]
    have hv0 : 0 ≤ lam c * ((K : ℝ) + 1) ^ (2 / 3 : ℝ) := by positivity
    have hW0v : W0 = (5 / 2 + 2 * Cz + Q) * (lam c * ((K : ℝ) + 1) ^ (2 / 3 : ℝ)) := by
      rw [hW0, hQw]; ring
    have h3 : 2 * Cz * lam c ≤ 2 * Cz * (lam c * ((K : ℝ) + 1) ^ (2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    have h4 := mul_nonneg hQ hv0
    have hxx : chiTildeOf D P c (k : ℝ) - xiStar ≤ 5 / 2 * (lam c * ((K : ℝ) + 1) ^ (2 / 3 : ℝ)) + 2 * Cz * lam c := by
      linarith only [h1, h2, e6, hu]
    linarith only [hxx, h3, h4, hW0v]
  have hsh : ∀ t ∈ Icc (1 : ℝ) ((K : ℝ) + 1 / 2), chiShOf D.toOuterStripDatum P c t ≤ xiStar + W0 := by
    intro t ht
    have h1 : chiShOf D.toOuterStripDatum P c t - xiStar ≤ 5 / 2 * (lam c * t ^ (2 / 3 : ℝ)) :=
      (hsz c hcz t ht.1 (by linarith [ht.2])).2.2.1
    have e7 : t ^ (2 / 3 : ℝ) ≤ ((K : ℝ) + 1) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) (by norm_num)
    have hu : lam c * t ^ (2 / 3 : ℝ) ≤ lam c * ((K : ℝ) + 1) ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left e7 hlam0.le
    have hv0 : 0 ≤ lam c * ((K : ℝ) + 1) ^ (2 / 3 : ℝ) := by positivity
    have hW0v : W0 = Qw * (lam c * ((K : ℝ) + 1) ^ (2 / 3 : ℝ)) := by rw [hW0]; ring
    have h4 := mul_le_mul_of_nonneg_right hQw1 hv0
    linarith only [h1, hu, hW0v, h4]
  have hs1 : ∀ d : ℝ, |d| ≤ 1 / 100 → chi1Of D P c d ≤ xiStar + W0 := by
    intro d hd
    have h1 := (hclose c hcq d hd).2
    have : Q * lam c ≤ W0 := by
      have hv : lam c ≤ lam c * ((K : ℝ) + 1) ^ (2 / 3 : ℝ) := by nlinarith only [hK13, hlam0]
      have hW0v : W0 = Qw * (lam c * ((K : ℝ) + 1) ^ (2 / 3 : ℝ)) := by rw [hW0]; ring
      have h1 := mul_le_mul_of_nonneg_left hv hQ
      have h2 := mul_le_mul_of_nonneg_right hQwQ (mul_nonneg hlam0.le (by linarith : (0:ℝ) ≤ ((K : ℝ) + 1) ^ (2 / 3 : ℝ)))
      linarith only [h1, h2, hW0v]
    linarith
  exact ⟨xiStar + W0, hKN, by linarith, by linarith, hsh, hsites, hs1⟩

theorem tip_window (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ R r0 c1 : ℝ, 1 ≤ R ∧ 0 < r0 ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ K : ℕ, 2 ≤ K → R * ((K : ℝ) + 1) ≤ (Nsplit P c : ℝ) → ∀ x : ℝ, xsplit P c ≤ x →
    ∃ Wt : ℝ, K ≤ Nsplit P c ∧ Wt + r0 ≤ x ∧ Wt ≤ xiStar + 1 ∧
      (∀ t ∈ Icc (1 : ℝ) ((K : ℝ) + 1 / 2), chiSh P c t ≤ Wt) ∧
      (∀ k ∈ Finset.Icc 2 K, chiTilde P c k ≤ Wt) ∧ ∀ d : ℝ, |d| ≤ 1 / 100 → chi1 P c d ≤ Wt := by
  obtain ⟨R, r0, c1, hR, hr0, hc1, h⟩ := tip_windowOf virasoroOuterTipDatum P hν
  refine ⟨R, r0, c1, hR, hr0, hc1, fun c hc K hK2 hRK x hx => ?_⟩
  have hc0 : 0 < c := by linarith
  have hfun := chiTildeOf_virasoro_fun P hc0
  have hx' : xsplitOf virasoroOuterTipDatum P c ≤ x := by rwa [xsplitOf_virasoro_pos P hc0]
  obtain ⟨Wt, hKN, h1, h2, h3, h4, h5⟩ := h c hc K hK2 hRK x hx'
  rw [hfun] at h4
  refine ⟨Wt, hKN, h1, h2, h3, h4, fun d hd => ?_⟩
  have := h5 d hd
  rwa [chi1Of_virasoro] at this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tip_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_window

/-- **The tip sum rule (claim S2)** (see the module docstring). -/
theorem tip_sum_ruleOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) (M : ℝ) (hM : 1 ≤ M) (Dd : ℝ) (hDd : 0 ≤ Dd) :
    ∃ R C c1 : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ K : ℕ, 2 ≤ K → R * ((K : ℝ) + 1) ≤ (Nsplit P c : ℝ) → c ≤ M * K → ∀ d : ℝ, |d| ≤ 1 / 100 →
    |d| ≤ Dd * c ^ (-(1 / 3) : ℝ) → ∀ x : ℝ, xsplitOf D P c ≤ x →
    |(realLogT x (chi1Of D P c d) + 2 * ∑ k ∈ Finset.Icc 2 K, realLogT x (chiTildeOf D P c k)) -
        (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * realLogT x y) -
        2 * (∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), realLogT x (chiShOf D.toOuterStripDatum P c a)) +
        3 / 2 * realLogT x xiStar - epsTip c x| ≤ C * c⁻¹ := by
  obtain ⟨R, r0, c1w, hR, hr0, hc1w, hwin⟩ := tip_windowOf D P hν
  obtain ⟨C, c1, hC, hc1, hcore⟩ := tip_sum_coreOf D P hν M hM Dd r0 hDd hr0
  refine ⟨R, C, max c1w c1, hR, hC, le_trans hc1w (le_max_left _ _), fun c hc K hK2 hRK hKc d hd hdD x hx => ?_⟩
  obtain ⟨Wt, hKN, hW1, hW2, hW3, hW4, hW5⟩ := hwin c ((le_max_left _ _).trans hc) K hK2 hRK x hx
  exact hcore c ((le_max_right _ _).trans hc) K hK2 hKN hKc d hd hdD x Wt hW1 hW2 hW3 hW4 (hW5 d hd)

theorem tip_sum_rule (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) (M : ℝ) (hM : 1 ≤ M) (Dd : ℝ) (hDd : 0 ≤ Dd) :
    ∃ R C c1 : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ K : ℕ, 2 ≤ K → R * ((K : ℝ) + 1) ≤ (Nsplit P c : ℝ) → c ≤ M * K → ∀ d : ℝ, |d| ≤ 1 / 100 →
    |d| ≤ Dd * c ^ (-(1 / 3) : ℝ) → ∀ x : ℝ, xsplit P c ≤ x →
    |(realLogT x (chi1 P c d) + 2 * ∑ k ∈ Finset.Icc 2 K, realLogT x (chiTilde P c k)) -
        (∫ y in Ioc xiStar (chiSh P c 1), 2 * deriv (Mc P c) y * realLogT x y) -
        2 * (∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), realLogT x (chiSh P c a)) +
        3 / 2 * realLogT x xiStar - epsTip c x| ≤ C * c⁻¹ := by
  obtain ⟨R, C, c1, hR, hC, hc1, h⟩ := tip_sum_ruleOf virasoroOuterTipDatum P hν M hM Dd hDd
  refine ⟨R, C, c1, hR, hC, hc1, fun c hc K hK2 hRK hKc d hd hdD x hx => ?_⟩
  have hc0 : 0 < c := by linarith
  have hfun := chiTildeOf_virasoro_fun P hc0
  have hx' : xsplitOf virasoroOuterTipDatum P c ≤ x := by rwa [xsplitOf_virasoro_pos P hc0]
  have h1 := h c hc K hK2 hRK hKc d hd hdD x hx'
  rw [chi1Of_virasoro, hfun] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tip_sum_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_sum_rule

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
