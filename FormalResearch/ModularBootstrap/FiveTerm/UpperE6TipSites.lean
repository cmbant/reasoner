module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipG
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Real
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1XSize
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidPoint
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Cov

/-!
# FIVE-U package E6, step S2 (comb sites against cells)

`tip_sites`: for a remainder `G` with `|G1| ≤ A (r + c⁻¹)`, `|G2| ≤ A` on `(ξ_*, ξ_*+1]` (the `g̃` of `UpperE6TipG`),
`|∑_{k=2}^{K} (G(χ̃_k) - ∫_{k-1/2}^{k+1/2} G(χ^sh_t) dt)| ≤ A K_s / c` for `K ≤ N_split` and `c` large.
Per site: the shift `|χ̃_k - χ^sh_k| ≤ C_z λ (k^{-4/3} + c^{-2/3} k^{-2/3})` (`taper_zeroth`) times `|G'| ≲ λ k^{2/3} + c⁻¹`,
plus the midpoint remainder `(|G''| X'² + |G'| |X''|)/12 ≲ λ² k^{-2/3} + c⁻¹ λ k^{-4/3}` (`chiSh_sizes`); the sum is
`O(λ² K^{1/3} + λ² c^{-2/3} K + c⁻¹ λ K^{1/3}) = O(c⁻¹)` since `K ≤ N_split ≤ c` and `∑ k^{-2/3} ≤ 3 K^{1/3}`.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1 UpperE2 FormalResearch.ModularBootstrap.Upper.Comb

lemma rpow_two_thirds_cube {k : ℝ} (hk : 0 ≤ k) : (k ^ (2 / 3 : ℝ)) ^ 3 = k ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hk]; norm_num

lemma lam_rpow_le {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (hTc : T ≤ kTip * c / 8) :
    lam c * T ^ (2 / 3 : ℝ) ≤ 1 / 4 := by
  have hk := kTip_pos
  have hkc : 0 < kTip * c := mul_pos hk hc
  have e1 : lam c * T ^ (2 / 3 : ℝ) = (T / (kTip * c)) ^ (2 / 3 : ℝ) := by
    unfold lam lambdaComb
    rw [Real.rpow_neg hkc.le, Real.div_rpow hT.le hkc.le]; ring
  rw [e1]
  have h1 : T / (kTip * c) ≤ 1 / 8 := by
    rw [div_le_iff₀ hkc]; linarith
  calc (T / (kTip * c)) ^ (2 / 3 : ℝ) ≤ (1 / 8 : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ = 1 / 4 := by
        have : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num

lemma lam_sq_mul_cbrt {c : ℝ} (hc : 0 < c) :
    lam c ^ 2 * c ^ (1 / 3 : ℝ) = kTip ^ (-(4 / 3) : ℝ) * c⁻¹ := by
  have hk := kTip_pos
  unfold lam lambdaComb
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow hk.le hc.le,
    mul_assoc, ← Real.rpow_add hc]
  rw [show (-(2 / 3 : ℝ) * ((2 : ℕ) : ℝ) + 1 / 3) = -1 by norm_num, Real.rpow_neg_one,
    show (-(2 / 3 : ℝ) * ((2 : ℕ) : ℝ)) = -(4 / 3) by norm_num]

lemma lam_mul_cbrt_le {c : ℝ} (hc : 1 ≤ c) : lam c * c ^ (1 / 3 : ℝ) ≤ kTip ^ (-(2 / 3) : ℝ) := by
  have hk := kTip_pos
  have hc0 : 0 < c := by linarith
  unfold lam lambdaComb
  rw [Real.mul_rpow hk.le hc0.le, mul_assoc, ← Real.rpow_add hc0]
  have : c ^ (-(2 / 3) + 1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc (by norm_num)
  have h2 : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hk _
  nlinarith only [this, h2]

/-- Pure algebra of one site: with `q = k^{2/3}`, `k² = q³`, `W ≤ 5 λ q`, `D = C_z λ (q⁻² + cc q⁻¹)`,
`u = 4 K₀ λ q / k`, `v = 8 K₀² λ q / k²`. -/
lemma site_alg {A lam q kr e Cz K0 cc W D u v : ℝ} (hA : 0 ≤ A) (hlam : 0 < lam) (hq : 1 ≤ q)
    (hkq : kr ^ 2 = q ^ 3) (_hkr : 0 < kr) (he : 0 ≤ e) (hcc : 0 ≤ cc) (hcc1 : cc ≤ 1) (hCz : 0 ≤ Cz)
    (_hK0 : 0 ≤ K0) (_hW0 : 0 ≤ W) (hW : W ≤ 5 * lam * q) (hD : D = Cz * lam * ((q⁻¹) ^ 2 + cc * q⁻¹))
    (hu : u = 4 * K0 * lam * q / kr) (hv : v = 8 * K0 ^ 2 * lam * q / kr ^ 2) :
    A * (W + D + e) * D + (A * u ^ 2 + A * (W + e) * v) / 12 ≤
      A * (lam ^ 2 * ((Cz * (5 + 2 * Cz) + 14 / 3 * K0 ^ 2) * q⁻¹ + Cz * (5 + 2 * Cz) * cc) +
        e * lam * ((Cz + 2 / 3 * K0 ^ 2) * q⁻¹ + Cz * cc * q⁻¹)) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < q⁻¹ := inv_pos.mpr hq0
  have hp1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have hu2 : u ^ 2 = 16 * K0 ^ 2 * lam ^ 2 * q⁻¹ := by
    rw [hu, div_pow, hkq]; field_simp; ring
  have hv' : v = 8 * K0 ^ 2 * lam * (q⁻¹) ^ 2 := by
    rw [hv, hkq]; field_simp
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hDle : D ≤ 2 * Cz * lam * q := by
    rw [hD]
    have h1 : (q⁻¹) ^ 2 + cc * q⁻¹ ≤ 2 * q := by
      have : (q⁻¹) ^ 2 ≤ 1 := pow_le_one₀ hp0.le hp1
      have : cc * q⁻¹ ≤ 1 := by nlinarith only [hcc1, hp1, hp0, hcc]
      linarith
    have : Cz * lam * ((q⁻¹) ^ 2 + cc * q⁻¹) ≤ Cz * lam * (2 * q) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith only [this]
  have hS : W + D + e ≤ (5 + 2 * Cz) * lam * q + e := by nlinarith only [hW, hDle]
  have hv0 : 0 ≤ v := by rw [hv']; positivity
  have e1 : A * (W + D + e) * D ≤ A * (((5 + 2 * Cz) * lam * q + e) * D) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS hD0) hA
  have e2 : A * (W + e) * v ≤ A * ((5 * lam * q + e) * v) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hW]) hv0) hA
  have e3 : A * (((5 + 2 * Cz) * lam * q + e) * D) + (A * u ^ 2 + A * ((5 * lam * q + e) * v)) / 12 =
      A * (lam ^ 2 * ((Cz * (5 + 2 * Cz) + 14 / 3 * K0 ^ 2) * q⁻¹ + Cz * (5 + 2 * Cz) * cc) +
        e * lam * ((Cz + 2 / 3 * K0 ^ 2) * (q⁻¹) ^ 2 + Cz * cc * q⁻¹)) := by
    rw [hD, hu2, hv']
    field_simp
    ring
  have hpp : (q⁻¹) ^ 2 ≤ q⁻¹ := by nlinarith only [hp0, hp1]
  have hfin : 0 ≤ A * e * lam * (Cz + 2 / 3 * K0 ^ 2) * (q⁻¹ - (q⁻¹) ^ 2) := by
    have := sub_nonneg.2 hpp
    positivity
  nlinarith only [e1, e2, e3, hfin]

/-- The final arithmetic of the site sum. -/
lemma sites_final {A lam c cc K13 Kr Nn M1 M2 M3 Cz k43 k23 S : ℝ} (hA : 0 ≤ A) (hlam : 0 ≤ lam)
    (hc : 0 < c) (hcc0 : 0 ≤ cc) (hcc1 : cc ≤ 1) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3) (hCz : 0 ≤ Cz)
    (hS : 0 ≤ S) (hSle : S ≤ 3 * K13) (hK13 : K13 ≤ Nn * c ^ (1 / 3 : ℝ)) (hKr : Kr ≤ Nn * c)
    (_hKr0 : 0 ≤ Kr) (hNn : 0 ≤ Nn) (hF1 : lam ^ 2 * c ^ (1 / 3 : ℝ) = k43 * c⁻¹)
    (hF2 : lam * c ^ (1 / 3 : ℝ) ≤ k23) (hF3 : cc * c = c ^ (1 / 3 : ℝ)) (_hk23 : 0 ≤ k23) (_hk43 : 0 ≤ k43) :
    (A * (lam ^ 2 * M1 + c⁻¹ * lam * (M3 + Cz * cc))) * S + (A * lam ^ 2 * M2 * cc) * Kr ≤
      A * (Nn * (3 * M1 * k43 + 3 * (M3 + Cz) * k23 + M2 * k43)) * c⁻¹ := by
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  have hc13 : 0 ≤ c ^ (1 / 3 : ℝ) := Real.rpow_nonneg hc.le _
  have hK13' : 0 ≤ K13 := by linarith
  have h1 : (A * (lam ^ 2 * M1 + c⁻¹ * lam * (M3 + Cz * cc))) * S ≤
      (A * (lam ^ 2 * M1 + c⁻¹ * lam * (M3 + Cz * cc))) * (3 * (Nn * c ^ (1 / 3 : ℝ))) := by
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (A * lam ^ 2 * M2 * cc) * Kr ≤ (A * lam ^ 2 * M2 * cc) * (Nn * c) :=
    mul_le_mul_of_nonneg_left hKr (by positivity)
  have e1 : (A * (lam ^ 2 * M1 + c⁻¹ * lam * (M3 + Cz * cc))) * (3 * (Nn * c ^ (1 / 3 : ℝ))) =
      3 * Nn * A * (M1 * (lam ^ 2 * c ^ (1 / 3 : ℝ)) + c⁻¹ * (M3 + Cz * cc) * (lam * c ^ (1 / 3 : ℝ))) := by
    ring
  have e2 : (A * lam ^ 2 * M2 * cc) * (Nn * c) = A * Nn * M2 * (lam ^ 2 * c ^ (1 / 3 : ℝ)) := by
    rw [← hF3]; ring
  rw [hF1] at e1 e2
  have h3 : c⁻¹ * (M3 + Cz * cc) * (lam * c ^ (1 / 3 : ℝ)) ≤ c⁻¹ * (M3 + Cz) * k23 := by
    have a1 : M3 + Cz * cc ≤ M3 + Cz := by nlinarith only [hcc1, hCz]
    have a2 : 0 ≤ lam * c ^ (1 / 3 : ℝ) := by positivity
    calc c⁻¹ * (M3 + Cz * cc) * (lam * c ^ (1 / 3 : ℝ)) ≤ c⁻¹ * (M3 + Cz) * (lam * c ^ (1 / 3 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a1 hci.le) a2
      _ ≤ c⁻¹ * (M3 + Cz) * k23 := mul_le_mul_of_nonneg_left hF2 (by positivity)
  have h4 : 3 * Nn * A * (M1 * (k43 * c⁻¹) + c⁻¹ * (M3 + Cz * cc) * (lam * c ^ (1 / 3 : ℝ))) ≤
      3 * Nn * A * (M1 * (k43 * c⁻¹) + c⁻¹ * (M3 + Cz) * k23) := by
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith only [h1, h2, e1, e2, h4]

/-- **Comb sites against cells** (see the module docstring). -/
theorem tip_sitesOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Ks c1 : ℝ, 0 < Ks ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ K : ℕ, K ≤ Nsplit P c → ∀ (G G1 G2 : ℝ → ℝ) (A Wt : ℝ), 0 ≤ A →
      (∀ t ∈ Icc (3 / 2 : ℝ) ((K : ℝ) + 1 / 2), chiShOf D.toOuterStripDatum P c t ≤ Wt) →
      (∀ k ∈ Finset.Icc 2 K, chiTildeOf D P c k ≤ Wt) →
      (∀ y ∈ Ioc xiStar Wt, HasDerivAt G (G1 y) y ∧ HasDerivAt G1 (G2 y) y ∧
        |G1 y| ≤ A * ((y - xiStar) + c⁻¹) ∧ |G2 y| ≤ A) →
      |∑ k ∈ Finset.Icc 2 K, (G (chiTildeOf D P c k) -
          ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), G (chiShOf D.toOuterStripDatum P c t))| ≤ A * Ks * c⁻¹ := by
  obtain ⟨K0, hK0, c1a, hc1a, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  obtain ⟨c1b, hc1b, hcal⟩ := chiShOf_calculus D.toOuterStripDatum P
  obtain ⟨Cz, hCz, c1c, hc1c, htap⟩ := taperOf_zeroth D P hν
  obtain ⟨c1d, hc1d, hmid⟩ := mid_pointOf D P hν
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  set Nn : ℝ := max 1 P.ν0 with hNn
  have hNn1 : 1 ≤ Nn := le_max_left _ _
  have hNnν : P.ν0 ≤ Nn := le_max_right _ _
  set M1 : ℝ := Cz * (5 + 2 * Cz) + 14 / 3 * K0 ^ 2 with hM1
  set M2 : ℝ := Cz * (5 + 2 * Cz) with hM2
  set M3 : ℝ := Cz + 2 / 3 * K0 ^ 2 with hM3
  set k43 : ℝ := kTip ^ (-(4 / 3) : ℝ) with hk43
  set k23 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk23
  have hk43p : 0 < k43 := Real.rpow_pos_of_pos hk _
  have hk23p : 0 < k23 := Real.rpow_pos_of_pos hk _
  have hM1p : 0 ≤ M1 := by positivity
  have hM2p : 0 ≤ M2 := by positivity
  have hM3p : 0 ≤ M3 := by positivity
  refine ⟨Nn * (3 * M1 * k43 + 3 * (M3 + Cz) * k23 + M2 * k43) + 1,
    max (max (max c1a c1b) (max c1c c1d)) (max 1 (20 / kTip)), by positivity,
    le_trans (le_max_left 1 (20 / kTip)) (le_max_right _ _), ?_⟩
  intro c hc K hKN G G1 G2 A Wt hA hWsh hWti hG
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hca, hcb⟩, hcc, hcd⟩, hc1, hc20⟩ := hc
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hkc20 : 20 ≤ kTip * c := by
    rw [div_le_iff₀ hk] at hc20; linarith
  set e : ℝ := c⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.mpr hc0.le
  set cc : ℝ := c ^ (-(2 / 3) : ℝ) with hcc'
  have hcc0 : 0 ≤ cc := Real.rpow_nonneg hc0.le _
  have hcc1 : cc ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  set a1 : ℝ := A * (lam c ^ 2 * M1 + e * lam c * (M3 + Cz * cc)) with ha1
  set a2 : ℝ := A * lam c ^ 2 * M2 * cc with ha2
  have ha1p : 0 ≤ a1 := by positivity
  have ha2p : 0 ≤ a2 := by positivity
  -- per-site bound
  have hper : ∀ k : ℕ, 2 ≤ k → k ≤ K →
      |G (chiTildeOf D P c k) - ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), G (chiShOf D.toOuterStripDatum P c t)| ≤
        a1 * (k : ℝ) ^ (-(2 / 3) : ℝ) + a2 := by
    intro k hk2 hkK
    have hkr2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hkr0 : 0 < (k : ℝ) := by linarith
    have hkN : (k : ℝ) ≤ P.ν0 * c := by
      have h1 : (k : ℝ) ≤ (Nsplit P c : ℝ) := by exact_mod_cast hkK.trans hKN
      have h2 : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
      linarith
    have hν10 : P.ν0 * c ≤ kTip * c / 10 := by
      have := mul_le_mul_of_nonneg_right hν hc0.le
      linarith
    have hT : (k : ℝ) + 1 / 2 ≤ kTip * c / 8 := by linarith
    set q : ℝ := (k : ℝ) ^ (2 / 3 : ℝ) with hq
    have hq1 : 1 ≤ q := Real.one_le_rpow (by linarith) (by norm_num)
    have hq3 : (k : ℝ) ^ 2 = q ^ 3 := (rpow_two_thirds_cube hkr0.le).symm
    have h2pow : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hpow2k : ∀ T : ℝ, 0 < T → T ≤ 2 * k → T ^ (2 / 3 : ℝ) ≤ 2 * q := by
      intro T hT0 hT2
      calc T ^ (2 / 3 : ℝ) ≤ (2 * (k : ℝ)) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hT0.le hT2 (by norm_num)
        _ = 2 ^ (2 / 3 : ℝ) * q := by rw [Real.mul_rpow (by norm_num) hkr0.le]
        _ ≤ 2 * q := by nlinarith only [h2pow, hq1]
    set Wk : ℝ := 5 / 2 * lam c * ((k : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) with hWk
    set Dk : ℝ := Cz * lam c * ((k : ℝ) ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ)) with hDk
    set u0 : ℝ := 4 * K0 * lam c * q / k with hu0
    set v0 : ℝ := 8 * K0 ^ 2 * lam c * q / (k : ℝ) ^ 2 with hv0
    have hcellmem : ∀ t ∈ Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2),
        3 / 2 ≤ t ∧ t ≤ kTip / 4 * c ∧ (k : ℝ) / 2 ≤ t ∧ t ≤ 2 * k := fun t ht =>
      ⟨by linarith [ht.1], by nlinarith only [ht.2, hT, hk, hc0, hkc20], by linarith [ht.1], by linarith [ht.2]⟩
    have hjet := (hcal c hcb).1
    have hsites : ∀ t ∈ Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2),
        (xiStar < chiShOf D.toOuterStripDatum P c t ∧ chiShOf D.toOuterStripDatum P c t - xiStar ≤ Wk) ∧ |xj1Of D.toOuterStripDatum P c t| ≤ u0 ∧ |xj2Of D.toOuterStripDatum P c t| ≤ v0 := by
      intro t ht
      obtain ⟨h3, h4, h5, h6⟩ := hcellmem t ht
      obtain ⟨hlt, -, hhi, -, -, hx0, -, hu1, hx2, -⟩ := hsz c hca t (by linarith) h4
      have ht0 : 0 < t := by linarith
      have hepsA : epsA c t = lam c * t ^ (2 / 3 : ℝ) := rfl
      rw [hepsA] at hhi hu1
      have htq : t ^ (2 / 3 : ℝ) ≤ 2 * q := hpow2k t ht0 h6
      have htW : t ^ (2 / 3 : ℝ) ≤ ((k : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow ht0.le ht.2 (by norm_num)
      have hx1 : xj1Of D.toOuterStripDatum P c t ≤ u0 := by
        have h7 : xj1Of D.toOuterStripDatum P c t ≤ K0 * (lam c * t ^ (2 / 3 : ℝ)) / t := by
          rw [le_div_iff₀ ht0]; nlinarith only [hu1]
        have h8 : K0 * (lam c * t ^ (2 / 3 : ℝ)) / t ≤ K0 * (lam c * (2 * q)) / ((k : ℝ) / 2) := by
          apply div_le_div₀ (by positivity) _ (by positivity) h5
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htq hlam0.le) (by linarith)
        have h9 : K0 * (lam c * (2 * q)) / ((k : ℝ) / 2) = u0 := by rw [hu0]; field_simp; ring
        linarith
      refine ⟨⟨hlt, ?_⟩, ?_, ?_⟩
      · calc chiShOf D.toOuterStripDatum P c t - xiStar ≤ 5 / 2 * (lam c * t ^ (2 / 3 : ℝ)) := hhi
          _ ≤ Wk := by rw [hWk]; nlinarith only [htW, hlam0]
      · rw [abs_of_pos hx0]; exact hx1
      · have h10 : |xj2Of D.toOuterStripDatum P c t| ≤ K0 * xj1Of D.toOuterStripDatum P c t / t := by
          rw [le_div_iff₀ ht0]; nlinarith only [hx2]
        have h11 : K0 * xj1Of D.toOuterStripDatum P c t / t ≤ K0 * u0 / ((k : ℝ) / 2) := by
          apply div_le_div₀ (by positivity) _ (by positivity) h5
          exact mul_le_mul_of_nonneg_left hx1 (by linarith)
        have h12 : K0 * u0 / ((k : ℝ) / 2) = v0 := by rw [hu0, hv0]; field_simp; ring
        linarith
    obtain ⟨hs0, -⟩ := hmid c hcd k hk2 (hkK.trans hKN)
    have hsX : |chiTildeOf D P c k - chiShOf D.toOuterStripDatum P c k| ≤ Dk := by
      have := htap c hcc k (by linarith) (by
        have h1 : (k : ℝ) ≤ (Nsplit P c : ℝ) := by exact_mod_cast hkK.trans hKN
        have : (0 : ℝ) ≤ Nsplit P c := Nat.cast_nonneg _
        linarith)
      simpa [hDk] using this
    have hkey := site_cell_abs (X := chiShOf D.toOuterStripDatum P c) (X1 := xj1Of D.toOuterStripDatum P c) (X2 := xj2Of D.toOuterStripDatum P c) (G := G) (G1 := G1)
      (G2 := G2) (k := (k : ℝ)) (s := chiTildeOf D P c k) (W := Wk) (D := Dk) (u := u0) (v := v0) (A := A)
      (e := e)
      (fun t ht => ⟨(hjet t (by linarith [(hcellmem t ht).1])).1, (hjet t (by linarith [(hcellmem t ht).1])).2.1⟩)
      (fun t ht => ⟨(hsites t ht).1.1, (hsites t ht).1.2, hWsh t ⟨by linarith [(hcellmem t ht).1], by linarith [ht.2, (Nat.cast_le (α := ℝ)).2 hkK]⟩⟩)
      (fun t ht => (hsites t ht).2.1) (fun t ht => (hsites t ht).2.2)
      hs0 (hWti k (Finset.mem_Icc.mpr ⟨hk2, hkK⟩)) hsX hA he0 hG
    have hqi : q⁻¹ = (k : ℝ) ^ (-(2 / 3) : ℝ) := (Real.rpow_neg hkr0.le _).symm
    have hqi2 : (q⁻¹) ^ 2 = (k : ℝ) ^ (-(4 / 3) : ℝ) := by
      rw [hqi, ← Real.rpow_natCast, ← Real.rpow_mul hkr0.le]; norm_num
    have hWq : Wk ≤ 5 * lam c * q := by
      have := hpow2k ((k : ℝ) + 1 / 2) (by linarith) (by linarith)
      rw [hWk]; nlinarith only [this, hlam0]
    have hW0 : 0 ≤ Wk := by rw [hWk]; positivity
    have halg := site_alg (A := A) (lam := lam c) (q := q) (kr := (k : ℝ)) (e := e) (Cz := Cz) (K0 := K0)
      (cc := cc) (W := Wk) (D := Dk) (u := u0) (v := v0) hA hlam0 hq1 hq3 hkr0 he0 hcc0 hcc1 hCz.le
      (by linarith) hW0 hWq (by rw [hDk, hqi2, hqi]) hu0 hv0
    refine hkey.trans (halg.trans (le_of_eq ?_))
    rw [hqi, ha1, ha2]; ring
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k hk => hper k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2)
  have hS0 : 0 ≤ ∑ k ∈ Finset.Icc 2 K, (k : ℝ) ^ (-(2 / 3) : ℝ) :=
    Finset.sum_nonneg fun k _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hSle : ∑ k ∈ Finset.Icc 2 K, (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ 3 * (K : ℝ) ^ (1 / 3 : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num))
      (fun k _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (sum_rpow_neg_two_thirds K)
  have hKN' : (K : ℝ) ≤ Nn * c := by
    have h1 : (K : ℝ) ≤ (Nsplit P c : ℝ) := by exact_mod_cast hKN
    have h2 : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    have : P.ν0 * c ≤ Nn * c := mul_le_mul_of_nonneg_right hNnν hc0.le
    linarith
  have hK13 : (K : ℝ) ^ (1 / 3 : ℝ) ≤ Nn * c ^ (1 / 3 : ℝ) := by
    calc (K : ℝ) ^ (1 / 3 : ℝ) ≤ (Nn * c) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hKN' (by norm_num)
      _ = Nn ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := Real.mul_rpow (by linarith) hc0.le
      _ ≤ Nn * c ^ (1 / 3 : ℝ) := by
          have : Nn ^ (1 / 3 : ℝ) ≤ Nn := by
            calc Nn ^ (1 / 3 : ℝ) ≤ Nn ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hNn1 (by norm_num)
              _ = Nn := Real.rpow_one _
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hc0.le _)
  have hcard : ((Finset.Icc 2 K).card : ℝ) ≤ K := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : K + 1 - 2 ≤ K)
  have hF3 : cc * c = c ^ (1 / 3 : ℝ) := by
    rw [hcc', ← Real.rpow_add_one hc0.ne']; norm_num
  have hfin := sites_final (A := A) (lam := lam c) (c := c) (cc := cc) (K13 := (K : ℝ) ^ (1 / 3 : ℝ))
    (Kr := K) (Nn := Nn) (M1 := M1) (M2 := M2) (M3 := M3) (Cz := Cz) (k43 := k43) (k23 := k23)
    (S := ∑ k ∈ Finset.Icc 2 K, (k : ℝ) ^ (-(2 / 3) : ℝ)) hA hlam0.le hc0 hcc0 hcc1 hM1p hM2p hM3p hCz.le
    hS0 hSle hK13 hKN' (Nat.cast_nonneg _) (by linarith) (lam_sq_mul_cbrt hc0) (lam_mul_cbrt_le hc1) hF3
    hk23p.le hk43p.le
  have hrw : ∑ k ∈ Finset.Icc 2 K, (a1 * (k : ℝ) ^ (-(2 / 3) : ℝ) + a2) =
      a1 * ∑ k ∈ Finset.Icc 2 K, (k : ℝ) ^ (-(2 / 3) : ℝ) + a2 * ((Finset.Icc 2 K).card : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hrw] at hsum
  have hb1 : a2 * ((Finset.Icc 2 K).card : ℝ) ≤ a2 * K := mul_le_mul_of_nonneg_left hcard ha2p
  have hAc : 0 ≤ A * c⁻¹ := mul_nonneg hA he0
  calc _ ≤ a1 * ∑ k ∈ Finset.Icc 2 K, (k : ℝ) ^ (-(2 / 3) : ℝ) + a2 * K := hsum.trans (by linarith)
    _ ≤ A * (Nn * (3 * M1 * k43 + 3 * (M3 + Cz) * k23 + M2 * k43)) * c⁻¹ := by
        have := hfin
        simp only [ha1, ha2, he] at this ⊢
        exact this
    _ ≤ A * (Nn * (3 * M1 * k43 + 3 * (M3 + Cz) * k23 + M2 * k43) + 1) * c⁻¹ := by
        nlinarith only [hAc]

/-- **Comb sites against cells** (Virasoro specialisation). -/
theorem tip_sites (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Ks c1 : ℝ, 0 < Ks ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ K : ℕ, K ≤ Nsplit P c → ∀ (G G1 G2 : ℝ → ℝ) (A Wt : ℝ), 0 ≤ A →
      (∀ t ∈ Icc (3 / 2 : ℝ) ((K : ℝ) + 1 / 2), chiSh P c t ≤ Wt) →
      (∀ k ∈ Finset.Icc 2 K, chiTilde P c k ≤ Wt) →
      (∀ y ∈ Ioc xiStar Wt, HasDerivAt G (G1 y) y ∧ HasDerivAt G1 (G2 y) y ∧
        |G1 y| ≤ A * ((y - xiStar) + c⁻¹) ∧ |G2 y| ≤ A) →
      |∑ k ∈ Finset.Icc 2 K, (G (chiTilde P c k) -
          ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), G (chiSh P c t))| ≤ A * Ks * c⁻¹ := by
  obtain ⟨Ks, c1, hKs, hc1, h⟩ := tip_sitesOf OuterStrip.virasoroOuterTipDatum P hν
  refine ⟨Ks, c1, hKs, hc1, fun c hc K hKN G G1 G2 A Wt hA hWsh hWti hG => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  have h1 := h c hc K hKN G G1 G2 A Wt hA hWsh (by simpa only [hfun] using hWti) hG
  rw [hfun] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tip_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_sites

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
