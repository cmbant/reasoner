module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidZ
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOrd

/-!
# FIVE-U assembly A4, far Mid cells: the `E`-part budget `e + err + ρ + |ϑ - 1|`

`e_sum` (pure real arithmetic, no `c`-threshold): the sum of the four relative errors of the positive side is
`≤ K0 ε_b + Kp (c^{-2/3} n^{-1/3} + c^{-1}) + 1_{n ≤ 2 n_0} Kn c^{-2/3} n^{2/3} + Ke n^{-2/3} δ`, where `K0, Ke` depend on the
`P_0`-level constants only and `Kp, Kn` on the `P`-level ones (`C_7`, `C'`, `n_0`).  The `P`-level pieces are absorbed later by `budget_H1`.
Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarE

open UpperA4MidOrd

theorem e_sum {c nr l δ e err ρ θ' Kl κh C7 C C' Kη Ke1 D2 Kθ ν n0f Nf : ℝ}
    (hc : 3 ≤ c) (hnr : 1 ≤ nr) (_hδ : 0 ≤ δ) (hl : l = Kl * c ^ (-(2 / 3) : ℝ)) (hKl : 0 ≤ Kl)
    (hκh : 0 ≤ κh) (hC7 : 0 ≤ C7) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hKη : 0 ≤ Kη) (_hKe1 : 0 ≤ Ke1) (hD2 : 0 ≤ D2)
    (_hKθ : 0 ≤ Kθ) (hν : 0 < ν)
    (he : e ≤ C7 * (c ^ (-1 : ℝ) + κh * l * nr ^ (-(1 / 3) : ℝ)))
    (herr : err ≤ C * (nr ^ (-2 : ℝ) + l * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c +
        l * nr ^ (2 / 3 : ℝ) / (nr - n0f) + δ * nr ^ (-(2 / 3) : ℝ)) +
      C' * (c ^ (-1 : ℝ) * Real.log c / (|nr - Nf| + 1)))
    (hρ : ρ ≤ 3 / 2 * (Kη * (c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ))) + Ke1 * (δ * nr ^ (-(2 / 3) : ℝ)) +
      D2 * c ^ (-1 : ℝ))
    (hθ : θ' ≤ Kθ * (δ * nr ^ (-(2 / 3) : ℝ)))
    (hfar : ν * c ≤ 8 * (|nr - Nf| + 1)) (hn0 : n0f + 1 ≤ nr) (hn0' : 0 ≤ n0f) :
    e + err + ρ + θ' ≤ (3 * C + 3 / 2 * Kη) * epsB c nr l +
      (C7 * (1 + κh * Kl) + 8 * C' / ν + D2) * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) +
      (if nr ≤ 2 * n0f then C * Kl * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) else 0) +
      (C + Ke1 + Kθ) * (nr ^ (-(2 / 3) : ℝ) * δ) := by
  have hc0 : 0 < c := by linarith
  have hnr0 : 0 < nr := by linarith
  have hlog : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
  have hlogc : Real.log c ≤ c := (Real.log_le_sub_one_of_pos hc0).trans (by linarith)
  have hq1 : 0 ≤ c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hc0.le _) (Real.rpow_nonneg hnr0.le _)
  have hq2 : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg hc0.le _
  have hl0 : 0 ≤ l := by rw [hl]; exact mul_nonneg hKl (Real.rpow_nonneg hc0.le _)
  have hpn2 : 0 ≤ nr ^ (-2 : ℝ) := Real.rpow_nonneg hnr0.le _
  have hpa : 0 ≤ nr ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hnr0.le _
  have hpb : 0 ≤ nr ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hnr0.le _
  have hpc : 0 ≤ nr ^ (2 / 3 : ℝ) := Real.rpow_nonneg hnr0.le _
  have hcp : 0 ≤ c ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  have hL : 0 ≤ c ^ (-1 : ℝ) * Real.log c := mul_nonneg hq2 hlog
  have hlnr : 0 ≤ l * nr ^ (-(1 / 3) : ℝ) := mul_nonneg hl0 hpa
  have heps : nr ^ (-2 : ℝ) + l * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c ≤ epsB c nr l := by
    unfold epsB
    have : 0 ≤ c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ) := mul_nonneg hcp hpb
    linarith
  have hεb1 : c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ) ≤ epsB c nr l := by
    unfold epsB; linarith
  have hεb0 : 0 ≤ epsB c nr l := epsB_nonneg (by linarith) hnr0 hl0
  -- e
  have h1 : e ≤ C7 * (1 + κh * Kl) * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) := by
    have : κh * l * nr ^ (-(1 / 3) : ℝ) = κh * Kl * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ)) := by
      rw [hl]; ring
    have h2 : C7 * (c ^ (-1 : ℝ) + κh * l * nr ^ (-(1 / 3) : ℝ)) ≤
        C7 * (1 + κh * Kl) * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) := by
      rw [this]
      have : 0 ≤ C7 * (κh * Kl) := by positivity
      nlinarith only [mul_nonneg hC7 hq1, mul_nonneg hC7 hq2, this, hq1, hq2]
    exact he.trans h2
  -- the n0 term
  have h3 : l * nr ^ (2 / 3 : ℝ) / (nr - n0f) ≤
      2 * (l * nr ^ (-(1 / 3) : ℝ)) + (if nr ≤ 2 * n0f then Kl * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) else 0) := by
    have hpos : 0 < nr - n0f := by linarith
    by_cases hcase : nr ≤ 2 * n0f
    · rw [ite_eq_left hcase]
      have h4 : l * nr ^ (2 / 3 : ℝ) / (nr - n0f) ≤ l * nr ^ (2 / 3 : ℝ) := by
        rw [div_le_iff₀ hpos]
        have : 0 ≤ l * nr ^ (2 / 3 : ℝ) := mul_nonneg hl0 hpc
        nlinarith only [this, hn0, hn0']
      have h5 : l * nr ^ (2 / 3 : ℝ) = Kl * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) := by rw [hl]; ring
      linarith only [h4, h5, hlnr]
    · rw [ite_eq_right hcase]
      push Not at hcase
      have h4 : l * nr ^ (2 / 3 : ℝ) / (nr - n0f) ≤ 2 * (l * nr ^ (-(1 / 3) : ℝ)) := by
        rw [div_le_iff₀ hpos]
        have h6 : nr ^ (2 / 3 : ℝ) = nr * nr ^ (-(1 / 3) : ℝ) := by
          rw [← Real.rpow_one_add' hnr0.le (by norm_num)]; norm_num
        have : 0 ≤ l * nr ^ (-(1 / 3) : ℝ) := hlnr
        calc l * nr ^ (2 / 3 : ℝ) = (l * nr ^ (-(1 / 3) : ℝ)) * nr := by rw [h6]; ring
          _ ≤ 2 * (l * nr ^ (-(1 / 3) : ℝ)) * (nr - n0f) := by nlinarith only [this, hcase]
      linarith only [h4]
  -- the C' term
  have h7 : C' * (c ^ (-1 : ℝ) * Real.log c / (|nr - Nf| + 1)) ≤ 8 * C' / ν * c ^ (-1 : ℝ) := by
    have hpos : 0 < |nr - Nf| + 1 := by positivity
    have h8 : c ^ (-1 : ℝ) * Real.log c / (|nr - Nf| + 1) ≤ 8 / ν * c ^ (-1 : ℝ) := by
      rw [div_le_iff₀ hpos]
      have : ν * c ≤ 8 * (|nr - Nf| + 1) := hfar
      have h9 : c ^ (-1 : ℝ) * Real.log c ≤ c ^ (-1 : ℝ) * c := mul_le_mul_of_nonneg_left hlogc hq2
      have h10 : c ^ (-1 : ℝ) * c = 1 := by rw [Real.rpow_neg_one]; field_simp
      have : 8 / ν * c ^ (-1 : ℝ) * (|nr - Nf| + 1) ≥ 8 / ν * c ^ (-1 : ℝ) * (ν * c / 8) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h11 : 8 / ν * c ^ (-1 : ℝ) * (ν * c / 8) = 1 := by
        field_simp; rw [Real.rpow_neg_one]; field_simp
      linarith only [h9, h10, this, h11]
    calc C' * (c ^ (-1 : ℝ) * Real.log c / (|nr - Nf| + 1)) ≤ C' * (8 / ν * c ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_left h8 hC'
      _ = 8 * C' / ν * c ^ (-1 : ℝ) := by ring
  -- assemble
  have hCtot : C * (nr ^ (-2 : ℝ) + l * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c) ≤ C * epsB c nr l :=
    mul_le_mul_of_nonneg_left heps hC
  have hC3 : C * (l * nr ^ (2 / 3 : ℝ) / (nr - n0f)) ≤
      2 * C * epsB c nr l + (if nr ≤ 2 * n0f then C * Kl * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) else 0) := by
    have h4 := mul_le_mul_of_nonneg_left h3 hC
    have h5 : l * nr ^ (-(1 / 3) : ℝ) ≤ epsB c nr l := by unfold epsB; nlinarith only [hpn2, hL, hcp, hpb, mul_nonneg hcp hpb]
    have h6 : C * (if nr ≤ 2 * n0f then Kl * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) else 0) =
        (if nr ≤ 2 * n0f then C * Kl * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) else 0) := by
      split_ifs <;> ring
    nlinarith only [h4, h5, h6, hC]
  have hηb : 3 / 2 * (Kη * (c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ))) ≤ 3 / 2 * Kη * epsB c nr l := by
    nlinarith only [mul_le_mul_of_nonneg_left hεb1 hKη]
  have hd : C * (δ * nr ^ (-(2 / 3) : ℝ)) = C * (nr ^ (-(2 / 3) : ℝ) * δ) := by ring
  have hd2 : Ke1 * (δ * nr ^ (-(2 / 3) : ℝ)) = Ke1 * (nr ^ (-(2 / 3) : ℝ) * δ) := by ring
  have hd3 : Kθ * (δ * nr ^ (-(2 / 3) : ℝ)) = Kθ * (nr ^ (-(2 / 3) : ℝ) * δ) := by ring
  have hD2' : D2 * c ^ (-1 : ℝ) ≤ D2 * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) := by
    nlinarith only [mul_nonneg hD2 hq1]
  have hCp : 8 * C' / ν * c ^ (-1 : ℝ) ≤ 8 * C' / ν * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) := by
    have : 0 ≤ 8 * C' / ν := by positivity
    nlinarith only [mul_nonneg this hq1]
  have hsplit : C * (nr ^ (-2 : ℝ) + l * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c +
      l * nr ^ (2 / 3 : ℝ) / (nr - n0f) + δ * nr ^ (-(2 / 3) : ℝ)) =
      C * (nr ^ (-2 : ℝ) + l * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c) +
        C * (l * nr ^ (2 / 3 : ℝ) / (nr - n0f)) + C * (δ * nr ^ (-(2 / 3) : ℝ)) := by ring
  have hfin : (C7 * (1 + κh * Kl) + 8 * C' / ν + D2) * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) =
      C7 * (1 + κh * Kl) * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) +
      8 * C' / ν * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) +
      D2 * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) := by ring
  have hkey : (3 * C + 3 / 2 * Kη) * epsB c nr l = C * epsB c nr l + 2 * C * epsB c nr l + 3 / 2 * Kη * epsB c nr l := by ring
  have hkey2 : (C + Ke1 + Kθ) * (nr ^ (-(2 / 3) : ℝ) * δ) = C * (nr ^ (-(2 / 3) : ℝ) * δ) +
      Ke1 * (nr ^ (-(2 / 3) : ℝ) * δ) + Kθ * (nr ^ (-(2 / 3) : ℝ) * δ) := by ring
  rw [hsplit] at herr
  linarith only [h1, herr, hCtot, hC3, hηb, hρ, hθ, hd, hd2, hd3, hD2', hCp, h7, hfin, hkey, hkey2]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarE.e_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e_sum

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarE
