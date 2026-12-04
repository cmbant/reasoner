module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Tail
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tilde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1XSize
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Height

/-!
# FIVE-U package E8, part 3: the site shifts `a_k - u_k = O(λ k^{-2/3})`

For `k ≥ 2`, `|a_k - uSite k| ≤ K λ k^{-2/3}` (`site_shift_bound`), for `c` large with the constant depending only on the
cutoff parameters and on the site-error constant of `E1`:

* `k ≤ N_split`: `u_k = a_k`;
* `N_split < k ≤ 2 N_split`: `τ̂(χ̃_k) = S(k) = θ λ s_Ai(k) + (1-θ) τ̂(χ^sh_k)` (`Sfun`), so
  `a_k - u_k = κ (1-θ)(σ̂(χ^sh_k) - s_Ai(k))`, bounded by the `E1` clause `|σ̂(χ^sh_k) - Φ_k| ≤ C c^{-2/3} k^{-2/3}` and
  `|s_Ai - Φ| ≤ 50000 k^{-4/3}` (`airySite_close`);
* `k > 2 N_split`: `a_k - u_k = δ_k^{WKB} = O(k^{-4/3})` (Lemma Z).

`k^{-4/3} ≤ N^{-2/3} k^{-2/3}` and `N^{-2/3} ≲ λ`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Comb

lemma lam_pos' {c : ℝ} (hc : 0 < c) : 0 < lam c := by
  unfold lam lambdaComb; have := kTip_pos; positivity

/-- `c^{-2/3} = k_tip^{2/3} λ`. -/
lemma cpow_eq_lam {c : ℝ} (hc : 0 < c) : c ^ (-(2 / 3) : ℝ) = kTip ^ (2 / 3 : ℝ) * lam c := by
  have hk := kTip_pos
  unfold lam lambdaComb
  rw [Real.mul_rpow hk.le hc.le, Real.rpow_neg hk.le, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- `N_split^{-2/3} ≤ K_N λ` once `ν_0 c ≥ 2`. -/
lemma Ninv_le (P0 : CutoffParams) {c : ℝ} (hc : 0 < c) (h2 : 2 ≤ P0.ν0 * c) :
    (Nsplit P0 c : ℝ) ^ (-(2 / 3) : ℝ) ≤ (2 / P0.ν0) ^ (2 / 3 : ℝ) * kTip ^ (2 / 3 : ℝ) * lam c := by
  have hν := P0.ν0_pos
  have hN : P0.ν0 * c / 2 ≤ (Nsplit P0 c : ℝ) := by
    have := Nat.lt_floor_add_one (P0.ν0 * c)
    unfold Nsplit
    linarith only [this, h2]
  have h0 : 0 < P0.ν0 * c / 2 := by positivity
  calc (Nsplit P0 c : ℝ) ^ (-(2 / 3) : ℝ) ≤ (P0.ν0 * c / 2) ^ (-(2 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos h0 hN (by norm_num)
    _ = (2 / P0.ν0) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) := by
        rw [show P0.ν0 * c / 2 = (P0.ν0 / 2) * c by ring, Real.mul_rpow (by positivity) hc.le,
          Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
        congr 2
        field_simp
    _ = _ := by rw [cpow_eq_lam hc]; ring

/-- **Site shifts over `D : OuterTipDatum`**: for `k ≥ 2`, `|a_k - u_k^{(D)}| ≤ K λ k^{-2/3}`. -/
theorem site_shift_boundOf (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) (Cs : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c : ℝ}, 0 < c → 2 ≤ P0.ν0 * c →
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 * Nsplit P0 c →
      |sigmaHatOf D P0 c (chiShOf D.toOuterStripDatum P0 c (k : ℝ)) - airySitePhi (k : ℝ)| ≤
        Cs * c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c →
      tauHatOf D P0 c (chiTildeOf D P0 c (k : ℝ)) = SfunOf D P0 c (k : ℝ)) →
    ∀ k : ℕ, 2 ≤ k → |airyZero k - uSiteOf D P0 c k| ≤ K * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
  obtain ⟨C0, hC0, hZ⟩ := deltaWKB_le_exists
  have hkap := kappaComb_pos
  set KN : ℝ := (2 / P0.ν0) ^ (2 / 3 : ℝ) * kTip ^ (2 / 3 : ℝ) with hKN
  have hKN0 : 0 ≤ KN := by have := P0.ν0_pos; have := kTip_pos; positivity
  have hkt : 0 ≤ kTip ^ (2 / 3 : ℝ) := Real.rpow_nonneg kTip_pos.le _
  have hKd0 : 0 ≤ kappaComb * (|Cs| * kTip ^ (2 / 3 : ℝ) + 50000 * KN) + C0 * KN :=
    add_nonneg (mul_nonneg hkap.le (add_nonneg (mul_nonneg (abs_nonneg _) hkt)
      (mul_nonneg (by norm_num) hKN0))) (mul_nonneg hC0.le hKN0)
  refine ⟨kappaComb * (|Cs| * kTip ^ (2 / 3 : ℝ) + 50000 * KN) + C0 * KN, hKd0, ?_⟩
  intro c hc h2 hsite htilde k hk
  have hl := lam_pos' hc
  have hNl : (Nsplit P0 c : ℝ) ^ (-(2 / 3) : ℝ) ≤ KN * lam c := Ninv_le P0 hc h2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hN0 : 0 < (Nsplit P0 c : ℝ) := by
    have : 0 < Nsplit P0 c := by
      unfold Nsplit
      apply Nat.floor_pos.mpr
      linarith
    exact_mod_cast this
  have hq : 0 < (k : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hk0 _
  have h43 : ∀ hkN : Nsplit P0 c < k,
      (k : ℝ) ^ (-(4 / 3) : ℝ) ≤ KN * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
    intro hkN
    have hkN' : (Nsplit P0 c : ℝ) ≤ k := by exact_mod_cast hkN.le
    have e : (k : ℝ) ^ (-(4 / 3) : ℝ) = (k : ℝ) ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_add hk0]; norm_num
    have : (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ (Nsplit P0 c : ℝ) ^ (-(2 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hN0 hkN' (by norm_num)
    rw [e]
    calc (k : ℝ) ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ)
        ≤ (KN * lam c) * (k : ℝ) ^ (-(2 / 3) : ℝ) :=
          mul_le_mul_of_nonneg_right (this.trans hNl) hq.le
      _ = _ := rfl
  by_cases hk2 : k ≤ Nsplit P0 c
  · have : uSiteOf D P0 c k = airyZero k := by simp only [uSiteOf, hk2, ite_true]
    rw [this, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hKd0 hl.le) hq.le
  by_cases hk3 : k ≤ 2 * Nsplit P0 c
  · have hkN : Nsplit P0 c < k := by omega
    have hu : uSiteOf D P0 c k = -(kappaComb * sigmaHatOf D P0 c (chiTildeOf D P0 c (k : ℝ))) := by
      simp only [uSiteOf, hk2, hk3, ite_true, ite_false]
    have hS := htilde k (by omega) hk3
    have hsig : sigmaHatOf D P0 c (chiTildeOf D P0 c (k : ℝ)) = SfunOf D P0 c (k : ℝ) / lam c := by
      unfold sigmaHatOf; rw [hS]
    have hnode := airySite_nodes (k := k) (by omega)
    have hak : airyZero k = -(kappaComb * airySite (k : ℝ)) := by
      rw [hnode]; field_simp
      rw [abs_of_neg (airyZero_neg k)]; ring
    set θ := thetaCut ((k : ℝ) / (Nsplit P0 c : ℝ)) with hθ
    obtain ⟨hθ0, hθ1⟩ := thetaCut_mem ((k : ℝ) / (Nsplit P0 c : ℝ))
    set s := airySite (k : ℝ)
    set σ := sigmaHatOf D P0 c (chiShOf D.toOuterStripDatum P0 c (k : ℝ)) with hσ
    have hR : RfunOf D P0 c (k : ℝ) = lam c * σ := by
      unfold RfunOf; rw [tauHatOf_eq_lam_mul D P0 hc]
    have hSf : SfunOf D P0 c (k : ℝ) = θ * (lam c * s) + (1 - θ) * (lam c * σ) := by
      unfold SfunOf GfunOf thS
      rw [hR]; ring
    have hδ : airyZero k - uSiteOf D P0 c k = kappaComb * ((1 - θ) * (σ - s)) := by
      rw [hu, hak, hsig, hSf]
      field_simp
      ring
    have h1 := hsite k (by omega) (by omega)
    obtain ⟨hc1, -⟩ := airySite_close hk1
    have hΦ : |σ - s| ≤ |σ - airySitePhi (k : ℝ)| + 50000 * (k : ℝ) ^ (-(4 / 3) : ℝ) := by
      calc |σ - s| = |(σ - airySitePhi (k : ℝ)) + (airySitePhi (k : ℝ) - s)| := by ring_nf
        _ ≤ |σ - airySitePhi (k : ℝ)| + |airySitePhi (k : ℝ) - s| := abs_add_le _ _
        _ ≤ _ := by rw [abs_sub_comm (airySitePhi (k : ℝ)) s]; linarith only [hc1]
    have hb : |σ - s| ≤ |Cs| * kTip ^ (2 / 3 : ℝ) * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) +
        50000 * (KN * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) := by
      have e1 : |σ - airySitePhi (k : ℝ)| ≤ |Cs| * kTip ^ (2 / 3 : ℝ) * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
        refine h1.trans ?_
        rw [cpow_eq_lam hc]
        have : Cs ≤ |Cs| := le_abs_self Cs
        have hp : 0 ≤ kTip ^ (2 / 3 : ℝ) * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
          have := kTip_pos; positivity
        nlinarith only [this, hp]
      have e2 := h43 hkN
      linarith only [hΦ, e1, e2]
    rw [hδ, abs_mul, abs_of_pos hkap, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - θ)]
    have : (1 - θ) * |σ - s| ≤ |σ - s| := by
      nlinarith only [abs_nonneg (σ - s), hθ0]
    calc kappaComb * ((1 - θ) * |σ - s|) ≤ kappaComb * |σ - s| := mul_le_mul_of_nonneg_left this hkap.le
      _ ≤ kappaComb * (|Cs| * kTip ^ (2 / 3 : ℝ) * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) +
            50000 * (KN * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))) := mul_le_mul_of_nonneg_left hb hkap.le
      _ ≤ _ := by
        have hp : 0 ≤ lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by positivity
        have : (kappaComb * (|Cs| * kTip ^ (2 / 3 : ℝ) + 50000 * KN)) * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) ≤
            (kappaComb * (|Cs| * kTip ^ (2 / 3 : ℝ) + 50000 * KN) + C0 * KN) * lam c *
              (k : ℝ) ^ (-(2 / 3) : ℝ) := by
          have : 0 ≤ C0 * KN * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by positivity
          nlinarith only [this]
        refine le_trans (le_of_eq ?_) this
        ring
  · have hkN : Nsplit P0 c < k := by omega
    have hu : uSiteOf D P0 c k = uWKB k := by simp only [uSiteOf, hk2, hk3, ite_false]
    rw [hu]
    have h := hZ k (by omega)
    have hd : airyZero k - uWKB k = deltaWKB k := rfl
    rw [hd]
    refine h.trans ?_
    have := h43 hkN
    calc C0 * (k : ℝ) ^ (-(4 / 3) : ℝ) ≤ C0 * (KN * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) :=
          mul_le_mul_of_nonneg_left this hC0.le
      _ = (C0 * KN) * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by ring
      _ ≤ _ := by
        have hp : 0 ≤ lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by positivity
        have h5 : 0 ≤ kappaComb * (|Cs| * kTip ^ (2 / 3 : ℝ) + 50000 * KN) :=
          mul_nonneg hkap.le (add_nonneg (mul_nonneg (abs_nonneg _) hkt) (mul_nonneg (by norm_num) hKN0))
        nlinarith only [mul_nonneg h5 hp]

/-- **Site shifts**: for `k ≥ 2`, `|a_k - u_k| ≤ K λ k^{-2/3}`. -/
theorem site_shift_bound (P0 : CutoffParams) (Cs : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c : ℝ}, 0 < c → 2 ≤ P0.ν0 * c →
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 * Nsplit P0 c →
      |sigmaHat P0 c (chiSh P0 c (k : ℝ)) - airySitePhi (k : ℝ)| ≤ Cs * c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c → tauHat P0 c (chiTilde P0 c (k : ℝ)) = Sfun P0 c (k : ℝ)) →
    ∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P0 c k| ≤ K * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
  obtain ⟨C0, hC0, hZ⟩ := deltaWKB_le_exists
  have hkap := kappaComb_pos
  set KN : ℝ := (2 / P0.ν0) ^ (2 / 3 : ℝ) * kTip ^ (2 / 3 : ℝ) with hKN
  have hKN0 : 0 ≤ KN := by have := P0.ν0_pos; have := kTip_pos; positivity
  have hkt : 0 ≤ kTip ^ (2 / 3 : ℝ) := Real.rpow_nonneg kTip_pos.le _
  have hKd0 : 0 ≤ kappaComb * (|Cs| * kTip ^ (2 / 3 : ℝ) + 50000 * KN) + C0 * KN :=
    add_nonneg (mul_nonneg hkap.le (add_nonneg (mul_nonneg (abs_nonneg _) hkt)
      (mul_nonneg (by norm_num) hKN0))) (mul_nonneg hC0.le hKN0)
  refine ⟨kappaComb * (|Cs| * kTip ^ (2 / 3 : ℝ) + 50000 * KN) + C0 * KN, hKd0, ?_⟩
  intro c hc h2 hsite htilde k hk
  have hl := lam_pos' hc
  have hNl : (Nsplit P0 c : ℝ) ^ (-(2 / 3) : ℝ) ≤ KN * lam c := Ninv_le P0 hc h2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hN0 : 0 < (Nsplit P0 c : ℝ) := by
    have : 0 < Nsplit P0 c := by
      unfold Nsplit
      apply Nat.floor_pos.mpr
      linarith
    exact_mod_cast this
  have hq : 0 < (k : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hk0 _
  have h43 : ∀ hkN : Nsplit P0 c < k,
      (k : ℝ) ^ (-(4 / 3) : ℝ) ≤ KN * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
    intro hkN
    have hkN' : (Nsplit P0 c : ℝ) ≤ k := by exact_mod_cast hkN.le
    have e : (k : ℝ) ^ (-(4 / 3) : ℝ) = (k : ℝ) ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_add hk0]; norm_num
    have : (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ (Nsplit P0 c : ℝ) ^ (-(2 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hN0 hkN' (by norm_num)
    rw [e]
    calc (k : ℝ) ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ)
        ≤ (KN * lam c) * (k : ℝ) ^ (-(2 / 3) : ℝ) :=
          mul_le_mul_of_nonneg_right (this.trans hNl) hq.le
      _ = _ := rfl
  by_cases hk2 : k ≤ Nsplit P0 c
  · have : uSite P0 c k = airyZero k := by simp only [uSite, hk2, ite_true]
    rw [this, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hKd0 hl.le) hq.le
  by_cases hk3 : k ≤ 2 * Nsplit P0 c
  · have hkN : Nsplit P0 c < k := by omega
    have hu : uSite P0 c k = -(kappaComb * sigmaHat P0 c (chiTilde P0 c (k : ℝ))) := by
      simp only [uSite, hk2, hk3, ite_true, ite_false]
    have hS := htilde k (by omega) hk3
    have hsig : sigmaHat P0 c (chiTilde P0 c (k : ℝ)) = Sfun P0 c (k : ℝ) / lam c := by
      unfold sigmaHat; rw [hS]
    have hnode := airySite_nodes (k := k) (by omega)
    have hak : airyZero k = -(kappaComb * airySite (k : ℝ)) := by
      rw [hnode]; field_simp
      rw [abs_of_neg (airyZero_neg k)]; ring
    set θ := thetaCut ((k : ℝ) / (Nsplit P0 c : ℝ)) with hθ
    obtain ⟨hθ0, hθ1⟩ := thetaCut_mem ((k : ℝ) / (Nsplit P0 c : ℝ))
    set s := airySite (k : ℝ)
    set σ := sigmaHat P0 c (chiSh P0 c (k : ℝ)) with hσ
    have hR : Rfun P0 c (k : ℝ) = lam c * σ := by
      unfold Rfun; rw [tauHat_eq_lam_mul P0 hc]
    have hSf : Sfun P0 c (k : ℝ) = θ * (lam c * s) + (1 - θ) * (lam c * σ) := by
      unfold Sfun Gfun thS
      rw [hR]; ring
    have hδ : airyZero k - uSite P0 c k = kappaComb * ((1 - θ) * (σ - s)) := by
      rw [hu, hak, hsig, hSf]
      field_simp
      ring
    have h1 := hsite k (by omega) (by omega)
    obtain ⟨hc1, -⟩ := airySite_close hk1
    have hΦ : |σ - s| ≤ |σ - airySitePhi (k : ℝ)| + 50000 * (k : ℝ) ^ (-(4 / 3) : ℝ) := by
      calc |σ - s| = |(σ - airySitePhi (k : ℝ)) + (airySitePhi (k : ℝ) - s)| := by ring_nf
        _ ≤ |σ - airySitePhi (k : ℝ)| + |airySitePhi (k : ℝ) - s| := abs_add_le _ _
        _ ≤ _ := by rw [abs_sub_comm (airySitePhi (k : ℝ)) s]; linarith only [hc1]
    have hb : |σ - s| ≤ |Cs| * kTip ^ (2 / 3 : ℝ) * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) +
        50000 * (KN * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) := by
      have e1 : |σ - airySitePhi (k : ℝ)| ≤ |Cs| * kTip ^ (2 / 3 : ℝ) * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
        refine h1.trans ?_
        rw [cpow_eq_lam hc]
        have : Cs ≤ |Cs| := le_abs_self Cs
        have hp : 0 ≤ kTip ^ (2 / 3 : ℝ) * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
          have := kTip_pos; positivity
        nlinarith only [this, hp]
      have e2 := h43 hkN
      linarith only [hΦ, e1, e2]
    rw [hδ, abs_mul, abs_of_pos hkap, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - θ)]
    have : (1 - θ) * |σ - s| ≤ |σ - s| := by
      nlinarith only [abs_nonneg (σ - s), hθ0]
    calc kappaComb * ((1 - θ) * |σ - s|) ≤ kappaComb * |σ - s| := mul_le_mul_of_nonneg_left this hkap.le
      _ ≤ kappaComb * (|Cs| * kTip ^ (2 / 3 : ℝ) * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) +
            50000 * (KN * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ))) := mul_le_mul_of_nonneg_left hb hkap.le
      _ ≤ _ := by
        have hp : 0 ≤ lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by positivity
        have : (kappaComb * (|Cs| * kTip ^ (2 / 3 : ℝ) + 50000 * KN)) * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) ≤
            (kappaComb * (|Cs| * kTip ^ (2 / 3 : ℝ) + 50000 * KN) + C0 * KN) * lam c *
              (k : ℝ) ^ (-(2 / 3) : ℝ) := by
          have : 0 ≤ C0 * KN * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by positivity
          nlinarith only [this]
        refine le_trans (le_of_eq ?_) this
        ring
  · have hkN : Nsplit P0 c < k := by omega
    have hu : uSite P0 c k = uWKB k := by simp only [uSite, hk2, hk3, ite_false]
    rw [hu]
    have h := hZ k (by omega)
    have hd : airyZero k - uWKB k = deltaWKB k := rfl
    rw [hd]
    refine h.trans ?_
    have := h43 hkN
    calc C0 * (k : ℝ) ^ (-(4 / 3) : ℝ) ≤ C0 * (KN * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) :=
          mul_le_mul_of_nonneg_left this hC0.le
      _ = (C0 * KN) * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by ring
      _ ≤ _ := by
        have hp : 0 ≤ lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := by positivity
        have h5 : 0 ≤ kappaComb * (|Cs| * kTip ^ (2 / 3 : ℝ) + 50000 * KN) :=
          mul_nonneg hkap.le (add_nonneg (mul_nonneg (abs_nonneg _) hkt) (mul_nonneg (by norm_num) hKN0))
        nlinarith only [mul_nonneg h5 hp]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.site_shift_boundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_shift_boundOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.site_shift_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_shift_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
