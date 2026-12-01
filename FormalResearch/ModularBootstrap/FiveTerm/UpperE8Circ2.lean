module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Circ1

/-!
# FIVE-U package E8, part 22: sums and integrals of the majorant `S_b`

With `a = N^{1/3}`, `L = 1 + log (2N)`, `E_1 = K_d² + K_e` and `λ ≤ K_l N^{-2/3}`:

* `Sb_le`: `S_b(θ) ≤ S_max := 240 K_d K_l + 144 E_1 K_l + 24 (K_d + E_1) K_l` for all `θ`;
* `Sb_integral`: `∫_a^b S_b ≤ K_j N^{-1} L` for `0 ≤ b - a ≤ π`, `K_j = π (120 K_d K_l + 12 (K_d + E_1) K_l) + (42 π²/5) E_1 K_l`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set intervalIntegral
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.Special

/-- `∑_{m < 2N-1} F(m+2) ≤ ∑_{k=1}^{2N} F(k)` for `F ≥ 0`. -/
lemma sum_shift_le (F : ℕ → ℝ) (hF : ∀ k, 0 ≤ F k) (N : ℕ) :
    ∑ m ∈ Finset.range (2 * N - 1), F (1 + 1 + m) ≤ ∑ k ∈ Finset.Icc 1 (2 * N), F k := by
  have hinj : Set.InjOn (fun m : ℕ => 1 + 1 + m) (Finset.range (2 * N - 1)) := fun a _ b _ hab => by simpa using hab
  rw [← Finset.sum_image (f := F) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hF k)
  rw [Finset.mem_image] at hk
  obtain ⟨m, hm, rfl⟩ := hk
  rw [Finset.mem_range] at hm
  rw [Finset.mem_Icc]; omega

/-- The cube-root parametrisation. -/
lemma cube_facts {N : ℕ} (hN : 1 ≤ N) :
    0 < (N : ℝ) ^ (1 / 3 : ℝ) ∧ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = N ∧ (N : ℝ) ^ (2 / 3 : ℝ) = ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ∧
      (N : ℝ) ^ (-(1 / 3) : ℝ) = ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ ∧
      (N : ℝ) ^ (-(2 / 3) : ℝ) = (((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2)⁻¹ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨Real.rpow_pos_of_pos hN0 _, ?_, ?_, Real.rpow_neg hN0.le _, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  · rw [Real.rpow_neg hN0.le, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num

namespace CircHyp

variable {N : ℕ} {R : ℝ} {us es : ℕ → ℝ} {Kd Ke Kl lam : ℝ}

/-- `1/A_k ≤ 6 N^{1/3}/(1 + |k - N|)`. -/
lemma inv_Ac_le (h : CircHyp N R us es Kd Ke Kl lam) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) :
    1 / Ac R k ≤ 6 * (N : ℝ) ^ (1 / 3 : ℝ) / (1 + |(k : ℝ) - N|) := by
  have hN1 : 1 ≤ N := by have := h.hN; omega
  obtain ⟨ha, -, -, hq, -⟩ := cube_facts hN1
  have hw : 0 < 1 + |(k : ℝ) - N| := by positivity
  have hge := h.Ac_ge hk1 hk2
  rw [hq] at hge
  have hpos : 0 < ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (1 + |(k : ℝ) - N|) / 6 := by positivity
  refine (one_div_le_one_div_of_le hpos hge).trans (le_of_eq ?_)
  field_simp

lemma tcon_le (h : CircHyp N R us es Kd Ke Kl lam) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) :
    tcon R Kd lam k ≤ 12 * Kd * lam * (N : ℝ) ^ (1 / 3 : ℝ) * ((k : ℝ) ^ (-(2 / 3) : ℝ) / (1 + |(k : ℝ) - N|)) := by
  unfold tcon
  have := h.inv_Ac_le hk1 hk2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hq : 0 ≤ (k : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hk0.le _
  have hc : 0 ≤ 2 * Kd * lam * (k : ℝ) ^ (-(2 / 3) : ℝ) := by have := h.hKd; have := h.hlam0; positivity
  calc 2 * Kd * lam * (k : ℝ) ^ (-(2 / 3) : ℝ) / Ac R k
      = (2 * Kd * lam * (k : ℝ) ^ (-(2 / 3) : ℝ)) * (1 / Ac R k) := by ring
    _ ≤ (2 * Kd * lam * (k : ℝ) ^ (-(2 / 3) : ℝ)) * (6 * (N : ℝ) ^ (1 / 3 : ℝ) / (1 + |(k : ℝ) - N|)) :=
        mul_le_mul_of_nonneg_left this hc
    _ = _ := by ring

lemma tvar_le (h : CircHyp N R us es Kd Ke Kl lam) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) (θ : ℝ) :
    tvar N R Kd Ke lam k θ ≤
      36 * (Kd ^ 2 + Ke) * lam * ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * (1 / (1 + |(k : ℝ) - N|) ^ 2) := by
  unfold tvar
  have hA := h.Ac_pos hk1 hk2
  have hi := h.inv_Ac_le hk1 hk2
  have hc : 0 ≤ (Kd ^ 2 + Ke) * lam := by have := h.hKe; have := h.hlam0; positivity
  have h1 : (Kd ^ 2 + Ke) * lam / (Ac R k ^ 2 + βc N k ^ 2 * (θ - π) ^ 2) ≤ (Kd ^ 2 + Ke) * lam / Ac R k ^ 2 :=
    div_le_div_of_nonneg_left hc (by positivity) (by nlinarith only [sq_nonneg (βc N k * (θ - π))])
  refine h1.trans ?_
  have h2 : (1 / Ac R k) ^ 2 ≤ (6 * (N : ℝ) ^ (1 / 3 : ℝ) / (1 + |(k : ℝ) - N|)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hi 2
  calc (Kd ^ 2 + Ke) * lam / Ac R k ^ 2 = (Kd ^ 2 + Ke) * lam * (1 / Ac R k) ^ 2 := by field_simp
    _ ≤ (Kd ^ 2 + Ke) * lam * (6 * (N : ℝ) ^ (1 / 3 : ℝ) / (1 + |(k : ℝ) - N|)) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 hc
    _ = _ := by field_simp; ring

lemma tvar_int_le (h : CircHyp N R us es Kd Ke Kl lam) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) :
    (Kd ^ 2 + Ke) * lam * (π / (Ac R k * βc N k)) ≤
      6 * π ^ 2 / 5 * (Kd ^ 2 + Ke) * lam * ((k : ℝ) ^ (-(1 / 3) : ℝ) / (1 + |(k : ℝ) - N|)) := by
  have hN1 : 1 ≤ N := by have := h.hN; omega
  obtain ⟨ha, -, -, hq, -⟩ := cube_facts hN1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hA := h.Ac_pos hk1 hk2
  have hi := h.inv_Ac_le hk1 hk2
  have hc : 0 ≤ (Kd ^ 2 + Ke) * lam := by have := h.hKe; have := h.hlam0; positivity
  have hk3 : 0 < (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hk0 _
  have hβ : 0 < βc N k := by unfold βc; positivity
  have e1 : π / (Ac R k * βc N k) = π * (1 / Ac R k) * (1 / βc N k) := by field_simp
  have e2 : 1 / βc N k = π / 5 * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (k : ℝ) ^ (-(1 / 3) : ℝ) := by
    unfold βc
    rw [Real.rpow_neg hk0.le]
    field_simp
  rw [e1, e2]
  have hw : 0 < 1 + |(k : ℝ) - N| := by positivity
  have hkn : 0 ≤ (k : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hk0.le _
  calc (Kd ^ 2 + Ke) * lam * (π * (1 / Ac R k) * (π / 5 * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (k : ℝ) ^ (-(1 / 3) : ℝ)))
      ≤ (Kd ^ 2 + Ke) * lam * (π * (6 * (N : ℝ) ^ (1 / 3 : ℝ) / (1 + |(k : ℝ) - N|)) *
          (π / 5 * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (k : ℝ) ^ (-(1 / 3) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi Real.pi_pos.le) ?_) hc
        positivity
    _ = _ := by field_simp

lemma L_le {N : ℕ} (hN : 1 ≤ N) : 1 + Real.log (2 * N) ≤ 2 * N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have := Real.log_le_sub_one_of_pos (x := 2 * N) (by positivity)
  linarith

lemma sumT (h : CircHyp N R us es Kd Ke Kl lam) :
    ∑ k ∈ Finset.Icc 1 (2 * N), tcon R Kd lam k ≤
      120 * Kd * lam * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (1 + Real.log (2 * N)) := by
  have hN1 : 1 ≤ N := by have := h.hN; omega
  obtain ⟨ha, -, -, -, hq2⟩ := cube_facts hN1
  have hsw := sum_weighted (p := 2 / 3) (by norm_num) (by norm_num) hN1
  have hc : 0 ≤ 12 * Kd * lam * (N : ℝ) ^ (1 / 3 : ℝ) := by have := h.hKd; have := h.hlam0; positivity
  calc ∑ k ∈ Finset.Icc 1 (2 * N), tcon R Kd lam k
      ≤ ∑ k ∈ Finset.Icc 1 (2 * N), 12 * Kd * lam * (N : ℝ) ^ (1 / 3 : ℝ) *
          ((k : ℝ) ^ (-(2 / 3) : ℝ) / (1 + |(k : ℝ) - N|)) :=
        Finset.sum_le_sum fun k hk => by
          rw [Finset.mem_Icc] at hk; exact h.tcon_le hk.1 hk.2
    _ = 12 * Kd * lam * (N : ℝ) ^ (1 / 3 : ℝ) *
          ∑ k ∈ Finset.Icc 1 (2 * N), (k : ℝ) ^ (-(2 / 3) : ℝ) / (1 + |(k : ℝ) - N|) := by rw [← Finset.mul_sum]
    _ ≤ 12 * Kd * lam * (N : ℝ) ^ (1 / 3 : ℝ) *
          ((2 / (1 - 2 / 3) + 4) * (N : ℝ) ^ (-(2 / 3) : ℝ) * (1 + Real.log (2 * N))) :=
        mul_le_mul_of_nonneg_left hsw hc
    _ = _ := by rw [hq2]; field_simp; norm_num; ring

lemma sumV0 (h : CircHyp N R us es Kd Ke Kl lam) (θ : ℝ) :
    ∑ k ∈ Finset.Icc 1 (2 * N), tvar N R Kd Ke lam k θ ≤
      144 * (Kd ^ 2 + Ke) * lam * ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  have hN1 : 1 ≤ N := by have := h.hN; omega
  have h4 := sum_dist_two N
  have hc : 0 ≤ 36 * (Kd ^ 2 + Ke) * lam * ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    have := h.hKe; have := h.hlam0; positivity
  calc ∑ k ∈ Finset.Icc 1 (2 * N), tvar N R Kd Ke lam k θ
      ≤ ∑ k ∈ Finset.Icc 1 (2 * N), 36 * (Kd ^ 2 + Ke) * lam * ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
          (1 / (1 + |(k : ℝ) - N|) ^ 2) :=
        Finset.sum_le_sum fun k hk => by
          rw [Finset.mem_Icc] at hk; exact h.tvar_le hk.1 hk.2 θ
    _ = 36 * (Kd ^ 2 + Ke) * lam * ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
          ∑ k ∈ Finset.Icc 1 (2 * N), 1 / (1 + |(k : ℝ) - N|) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ 36 * (Kd ^ 2 + Ke) * lam * ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * 4 := mul_le_mul_of_nonneg_left h4 hc
    _ = _ := by ring

lemma sumVI (h : CircHyp N R us es Kd Ke Kl lam) :
    ∑ k ∈ Finset.Icc 1 (2 * N), (Kd ^ 2 + Ke) * lam * (π / (Ac R k * βc N k)) ≤
      42 * π ^ 2 / 5 * (Kd ^ 2 + Ke) * lam * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (1 + Real.log (2 * N)) := by
  have hN1 : 1 ≤ N := by have := h.hN; omega
  obtain ⟨ha, -, -, hq, -⟩ := cube_facts hN1
  have hsw := sum_weighted (p := 1 / 3) (by norm_num) (by norm_num) hN1
  have hc : 0 ≤ 6 * π ^ 2 / 5 * (Kd ^ 2 + Ke) * lam := by have := h.hKe; have := h.hlam0; positivity
  calc ∑ k ∈ Finset.Icc 1 (2 * N), (Kd ^ 2 + Ke) * lam * (π / (Ac R k * βc N k))
      ≤ ∑ k ∈ Finset.Icc 1 (2 * N), 6 * π ^ 2 / 5 * (Kd ^ 2 + Ke) * lam *
          ((k : ℝ) ^ (-(1 / 3) : ℝ) / (1 + |(k : ℝ) - N|)) :=
        Finset.sum_le_sum fun k hk => by
          rw [Finset.mem_Icc] at hk; exact h.tvar_int_le hk.1 hk.2
    _ = 6 * π ^ 2 / 5 * (Kd ^ 2 + Ke) * lam *
          ∑ k ∈ Finset.Icc 1 (2 * N), (k : ℝ) ^ (-(1 / 3) : ℝ) / (1 + |(k : ℝ) - N|) := by rw [← Finset.mul_sum]
    _ ≤ 6 * π ^ 2 / 5 * (Kd ^ 2 + Ke) * lam *
          ((2 / (1 - 1 / 3) + 4) * (N : ℝ) ^ (-(1 / 3) : ℝ) * (1 + Real.log (2 * N))) :=
        mul_le_mul_of_nonneg_left hsw hc
    _ = _ := by rw [hq]; field_simp; norm_num; ring

/-- The uniform bound `S_max`. -/
noncomputable def Smax (Kd Ke Kl : ℝ) : ℝ :=
  240 * Kd * Kl + 144 * (Kd ^ 2 + Ke) * Kl + 12 * (Kd + (Kd ^ 2 + Ke)) * Kl

lemma Smax_nonneg (h : CircHyp N R us es Kd Ke Kl lam) : 0 ≤ Smax Kd Ke Kl := by
  have := h.hKd; have := h.hKe; have := h.hKl; unfold Smax; positivity

/-- `a⁻³ L ≤ 2` and `a⁻¹ ... ` : the conversions between `λ` and `N`. -/
lemma lam_conv (h : CircHyp N R us es Kd Ke Kl lam) :
    lam * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (1 + Real.log (2 * N)) ≤ 2 * Kl ∧
    lam * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ Kl ∧ lam * ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ Kl ∧
    lam * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (1 + Real.log (2 * N)) ≤ Kl * (N : ℝ)⁻¹ * (1 + Real.log (2 * N)) ∧
    lam * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ Kl * (N : ℝ)⁻¹ := by
  have hN1 : 1 ≤ N := by have := h.hN; omega
  obtain ⟨ha, h3, -, -, hq2⟩ := cube_facts hN1
  set a := (N : ℝ) ^ (1 / 3 : ℝ) with hadef
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlam := h.hlamN
  rw [hq2] at hlam
  have hl0 := h.hlam0
  have hKl := h.hKl
  have ha1 : 1 ≤ a := by
    by_contra hc
    have : a ^ 3 < 1 := pow_lt_one₀ ha.le (not_le.mp hc) (by norm_num)
    rw [h3] at this
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    linarith
  have hL := L_le hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hL0 : 0 ≤ 1 + Real.log (2 * N) := by
    have := Real.log_nonneg (x := 2 * N) (by linarith)
    linarith
  have hlam' : lam * a ^ 2 ≤ Kl := by
    calc lam * a ^ 2 ≤ Kl * (a ^ 2)⁻¹ * a ^ 2 := by gcongr
      _ = Kl := by field_simp
  have hlam'' : lam * a⁻¹ ≤ Kl * (N : ℝ)⁻¹ := by
    rw [← h3]
    calc lam * a⁻¹ ≤ Kl * (a ^ 2)⁻¹ * a⁻¹ := by gcongr
      _ = Kl * (a ^ 3)⁻¹ := by field_simp
  have hinv3 : (N : ℝ)⁻¹ * (1 + Real.log (2 * N)) ≤ 2 := by
    rw [inv_mul_le_iff₀ hN0]; linarith
  have hNi : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN1)
  refine ⟨?_, ?_, hlam', ?_, hlam''⟩
  · calc lam * a⁻¹ * (1 + Real.log (2 * N)) ≤ Kl * (N : ℝ)⁻¹ * (1 + Real.log (2 * N)) :=
          mul_le_mul_of_nonneg_right hlam'' hL0
      _ = Kl * ((N : ℝ)⁻¹ * (1 + Real.log (2 * N))) := by ring
      _ ≤ Kl * 2 := mul_le_mul_of_nonneg_left hinv3 hKl
      _ = 2 * Kl := by ring
  · exact hlam''.trans (by nlinarith only [hNi, hKl])
  · exact mul_le_mul_of_nonneg_right hlam'' hL0

/-- **Uniform bound** `S_b ≤ S_max`. -/
lemma Sb_le (h : CircHyp N R us es Kd Ke Kl lam) (θ : ℝ) : Sb N R Kd Ke lam θ ≤ Smax Kd Ke Kl := by
  have hN1 : 1 ≤ N := by have := h.hN; omega
  obtain ⟨-, -, -, hq, -⟩ := cube_facts hN1
  obtain ⟨c1, c2, c3, -, -⟩ := h.lam_conv
  have hs1 := (sum_shift_le (tcon R Kd lam) (h.tcon_nonneg) N).trans (h.sumT)
  have hs2 := (sum_shift_le (fun k => tvar N R Kd Ke lam k θ) (fun k => h.tvar_nonneg k θ) N).trans (h.sumV0 θ)
  have e : Sb N R Kd Ke lam θ = ∑ m ∈ Finset.range (2 * N - 1), tcon R Kd lam (1 + 1 + m) +
      ∑ m ∈ Finset.range (2 * N - 1), tvar N R Kd Ke lam (1 + 1 + m) θ +
      4 * (Kd + (Kd ^ 2 + Ke)) * lam * (3 * (N : ℝ) ^ (-(1 / 3) : ℝ)) := by
    unfold Sb; rw [Finset.sum_add_distrib]
  rw [e, hq]
  have hKd := h.hKd; have hKe := h.hKe
  unfold Smax
  have t1 : 120 * Kd * lam * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (1 + Real.log (2 * N)) ≤ 240 * Kd * Kl := by
    nlinarith only [mul_le_mul_of_nonneg_left c1 (by positivity : (0 : ℝ) ≤ 120 * Kd)]
  have t2 : 144 * (Kd ^ 2 + Ke) * lam * ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ 144 * (Kd ^ 2 + Ke) * Kl := by
    nlinarith only [mul_le_mul_of_nonneg_left c3 (by positivity : (0 : ℝ) ≤ 144 * (Kd ^ 2 + Ke))]
  have t3 : 4 * (Kd + (Kd ^ 2 + Ke)) * lam * (3 * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹) ≤ 12 * (Kd + (Kd ^ 2 + Ke)) * Kl := by
    nlinarith only [mul_le_mul_of_nonneg_left c2 (by positivity : (0 : ℝ) ≤ 12 * (Kd + (Kd ^ 2 + Ke)))]
  linarith only [hs1, hs2, t1, t2, t3]

lemma tvar_cont (h : CircHyp N R us es Kd Ke Kl lam) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) :
    Continuous fun θ : ℝ => tvar N R Kd Ke lam k θ := by
  unfold tvar
  have := h.Ac_pos hk1 hk2
  exact Continuous.div continuous_const (by fun_prop) (fun θ => by positivity)

lemma term_integral (h : CircHyp N R us es Kd Ke Kl lam) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) {a b : ℝ}
    (hab : a ≤ b) (hba : b - a ≤ π) :
    ∫ θ in a..b, (tcon R Kd lam k + tvar N R Kd Ke lam k θ) ≤
      π * tcon R Kd lam k + (Kd ^ 2 + Ke) * lam * (π / (Ac R k * βc N k)) := by
  have hA := h.Ac_pos hk1 hk2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by have := h.hN; omega : 0 < N)
  have hβ : 0 < βc N k := by unfold βc; positivity
  rw [integral_add intervalIntegrable_const ((h.tvar_cont hk1 hk2).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have e : ∫ θ in a..b, tvar N R Kd Ke lam k θ =
      (Kd ^ 2 + Ke) * lam * ∫ θ in a..b, 1 / (Ac R k ^ 2 + βc N k ^ 2 * (θ - π) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [tvar]; ring
  rw [e]
  have h1 := arc_integral hA hβ hab
  have hc : 0 ≤ (Kd ^ 2 + Ke) * lam := by have := h.hKe; have := h.hlam0; positivity
  have h2 : (b - a) * tcon R Kd lam k ≤ π * tcon R Kd lam k := mul_le_mul_of_nonneg_right hba (h.tcon_nonneg k)
  have h3 := mul_le_mul_of_nonneg_left h1 hc
  linarith only [h2, h3]

/-- The integral bound `∫ S_b ≤ K_j N^{-1} L`. -/
lemma Sb_integral (h : CircHyp N R us es Kd Ke Kl lam) {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ π) :
    ∫ θ in a..b, Sb N R Kd Ke lam θ ≤
      (π * (120 * Kd * Kl + 12 * (Kd + (Kd ^ 2 + Ke)) * Kl) + 42 * π ^ 2 / 5 * (Kd ^ 2 + Ke) * Kl) *
        ((N : ℝ)⁻¹ * (1 + Real.log (2 * N))) := by
  have hN1 : 1 ≤ N := by have := h.hN; omega
  obtain ⟨-, -, -, hq, -⟩ := cube_facts hN1
  obtain ⟨-, -, -, c4, c5⟩ := h.lam_conv
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hL1 : 1 ≤ 1 + Real.log (2 * N) := by
    have := Real.log_nonneg (x := 2 * N) (by linarith)
    linarith
  have hcont : Continuous fun θ : ℝ => ∑ m ∈ Finset.range (2 * N - 1),
      (tcon R Kd lam (1 + 1 + m) + tvar N R Kd Ke lam (1 + 1 + m) θ) :=
    continuous_finsetSum _ fun m hm => by
      rw [Finset.mem_range] at hm
      exact continuous_const.add (h.tvar_cont (by omega) (by omega))
  have e : ∫ θ in a..b, Sb N R Kd Ke lam θ = ∑ m ∈ Finset.range (2 * N - 1),
      (∫ θ in a..b, (tcon R Kd lam (1 + 1 + m) + tvar N R Kd Ke lam (1 + 1 + m) θ)) +
      (b - a) * (4 * (Kd + (Kd ^ 2 + Ke)) * lam * (3 * (N : ℝ) ^ (-(1 / 3) : ℝ))) := by
    unfold Sb
    rw [integral_add (hcont.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_finsetSum]
    intro m hm
    rw [Finset.mem_range] at hm
    exact (continuous_const.add (h.tvar_cont (by omega) (by omega))).intervalIntegrable _ _
  rw [e]
  have hterm : ∑ m ∈ Finset.range (2 * N - 1), (∫ θ in a..b, (tcon R Kd lam (1 + 1 + m) +
      tvar N R Kd Ke lam (1 + 1 + m) θ)) ≤ ∑ m ∈ Finset.range (2 * N - 1),
        (π * tcon R Kd lam (1 + 1 + m) + (Kd ^ 2 + Ke) * lam * (π / (Ac R (1 + 1 + m) * βc N (1 + 1 + m)))) :=
    Finset.sum_le_sum fun m hm => by
      rw [Finset.mem_range] at hm
      exact h.term_integral (by omega) (by omega) hab hba
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hterm
  have hs1 := (sum_shift_le (tcon R Kd lam) (h.tcon_nonneg) N).trans h.sumT
  have hs2 := (sum_shift_le (fun k => (Kd ^ 2 + Ke) * lam * (π / (Ac R k * βc N k)))
    (fun k => by
      have := h.hKe; have := h.hlam0
      have : 0 ≤ Ac R k := abs_nonneg _
      have : 0 ≤ βc N k := by
        unfold βc; positivity
      positivity) N).trans h.sumVI
  have hKd := h.hKd; have := h.hKe; have hKl := h.hKl
  have hbpos : 0 ≤ b - a := by linarith
  have ht : 0 ≤ 4 * (Kd + (Kd ^ 2 + Ke)) * lam * (3 * (N : ℝ) ^ (-(1 / 3) : ℝ)) := h.Sb_ge_tail
  have hLN : 0 ≤ (N : ℝ)⁻¹ * (1 + Real.log (2 * N)) := by positivity
  rw [hq] at ht ⊢
  have tail : (b - a) * (4 * (Kd + (Kd ^ 2 + Ke)) * lam * (3 * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹)) ≤
      π * (12 * (Kd + (Kd ^ 2 + Ke)) * Kl) * ((N : ℝ)⁻¹ * (1 + Real.log (2 * N))) := by
    have h1 : 4 * (Kd + (Kd ^ 2 + Ke)) * lam * (3 * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹) ≤
        12 * (Kd + (Kd ^ 2 + Ke)) * (Kl * (N : ℝ)⁻¹) := by
      nlinarith only [mul_le_mul_of_nonneg_left c5 (by positivity : (0 : ℝ) ≤ 12 * (Kd + (Kd ^ 2 + Ke)))]
    have h2 : Kl * (N : ℝ)⁻¹ ≤ Kl * ((N : ℝ)⁻¹ * (1 + Real.log (2 * N))) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hL1, inv_nonneg.mpr hN0.le]) hKl
    calc (b - a) * (4 * (Kd + (Kd ^ 2 + Ke)) * lam * (3 * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹))
        ≤ π * (12 * (Kd + (Kd ^ 2 + Ke)) * (Kl * (N : ℝ)⁻¹)) := mul_le_mul hba h1 ht Real.pi_pos.le
      _ ≤ π * (12 * (Kd + (Kd ^ 2 + Ke)) * (Kl * ((N : ℝ)⁻¹ * (1 + Real.log (2 * N))))) := by
          gcongr
      _ = _ := by ring
  have m1 : π * ∑ m ∈ Finset.range (2 * N - 1), tcon R Kd lam (1 + 1 + m) ≤
      π * (120 * Kd * Kl) * ((N : ℝ)⁻¹ * (1 + Real.log (2 * N))) := by
    have : ∑ m ∈ Finset.range (2 * N - 1), tcon R Kd lam (1 + 1 + m) ≤ 120 * Kd * (Kl * (N : ℝ)⁻¹ * (1 + Real.log (2 * N))) := by
      refine hs1.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left c4 (by positivity : (0 : ℝ) ≤ 120 * Kd)]
    calc π * ∑ m ∈ Finset.range (2 * N - 1), tcon R Kd lam (1 + 1 + m)
        ≤ π * (120 * Kd * (Kl * (N : ℝ)⁻¹ * (1 + Real.log (2 * N)))) := mul_le_mul_of_nonneg_left this Real.pi_pos.le
      _ = _ := by ring
  have m2 : ∑ m ∈ Finset.range (2 * N - 1), (Kd ^ 2 + Ke) * lam * (π / (Ac R (1 + 1 + m) * βc N (1 + 1 + m))) ≤
      42 * π ^ 2 / 5 * (Kd ^ 2 + Ke) * Kl * ((N : ℝ)⁻¹ * (1 + Real.log (2 * N))) := by
    refine hs2.trans ?_
    have : 0 ≤ 42 * π ^ 2 / 5 * (Kd ^ 2 + Ke) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left c4 this]
  nlinarith only [hterm, m1, m2, tail]

end CircHyp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
