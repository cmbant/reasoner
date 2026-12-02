module

public import FormalResearch.ModularBootstrap.Spin.SpinZEnclosures

/-!
# SPIN-Z: the exact rational identities for the symbol `P_4` (`spinnotes:K1`(4), `eq:K16`, `eq:K17`)

Paper II `spinning_integer_exact_slope.tex`, Lemma K.1(4) ("`eq:K16`-`eq:K17` are rational
identities") and the `U`-parametrised form used in `spinnotes:K4` (`q = q_* U`).  Every statement is
an identity in the six coefficients of `P4Data`, proved by `field_simp`/`ring`; the hypotheses are
exactly the non-vanishing of the denominators (`w q != 1`, `w q_* != 1`).

* `P4Data.P_sub_h_eq_K16`: `P_4(q) - P_4(q_*) = g_1 (q - q_*) + A_4 (w (q - q_*)/(1 - w q_*))^2/(1 - w q)
  + sum_{r=2}^3 g_r (q^r - q_*^r - r q_*^{r-1}(q - q_*))`.
* `P4Data.P_sub_h_eq_K17`: the pole-term form with `tilde g_1 = g_1 - A_4 w/(1 - w q_*)^2`.
* `P4Data.P_sub_h_eq_U`: with `q = q_* U`, `P_4(q_* U) - h_4 = t_1 (U - 1) + (U - 1)^2 (C_2 + C_3 (U + 2)
  + C_4/(1 - omega U))`.
* `P4Data.hasDerivAt_P_qs`: `P_4'(q_*) = g_1`.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `eq:K16`. -/
theorem P4Data.P_sub_h_eq_K16 (S : P4Data) {q : ℂ} (hq : 1 - S.w * q ≠ 0)
    (hs : 1 - S.w * S.qs ≠ 0) :
    S.P q - S.h = S.g1 * (q - S.qs) +
      S.A4 * (S.w * (q - S.qs) / (1 - S.w * S.qs)) ^ 2 * (1 / (1 - S.w * q)) +
      (S.g2 * (q ^ 2 - S.qs ^ 2 - 2 * S.qs * (q - S.qs)) +
        S.g3 * (q ^ 3 - S.qs ^ 3 - 3 * S.qs ^ 2 * (q - S.qs))) := by
  unfold P4Data.h P4Data.P
  have hq2 : 1 - q * S.w ≠ 0 := by rwa [mul_comm q]
  have hs2 : 1 - S.qs * S.w ≠ 0 := by rwa [mul_comm S.qs]
  field_simp
  ring

/-- `eq:K17`, with `tilde g_1 = g_1 - A_4 w/(1 - w q_*)^2`. -/
theorem P4Data.P_sub_h_eq_K17 (S : P4Data) {q : ℂ}
    (hs : 1 - S.w * S.qs ≠ 0) :
    S.P q - S.h = (S.g1 - S.A4 * S.w / (1 - S.w * S.qs) ^ 2) * (q - S.qs) +
      S.A4 * S.w * q / (1 - S.w * q) - S.A4 * S.w * S.qs / (1 - S.w * S.qs) +
      (S.g2 * (q ^ 2 - S.qs ^ 2 - 2 * S.qs * (q - S.qs)) +
        S.g3 * (q ^ 3 - S.qs ^ 3 - 3 * S.qs ^ 2 * (q - S.qs))) := by
  unfold P4Data.h P4Data.P
  field_simp
  ring

/-- The `q = q_* U` form of `eq:K16` used for the slit estimate in `spinnotes:K4`:
`C_2 = g_2 q_*^2`, `C_3 = g_3 q_*^3`, `C_4 = A_4 omega^2/(1 - omega)^2`, `omega = w q_*`,
`t_1 = g_1 q_*`. -/
theorem P4Data.P_sub_h_eq_U (S : P4Data) {U : ℂ} (hU : 1 - S.w * S.qs * U ≠ 0)
    (hs : 1 - S.w * S.qs ≠ 0) :
    S.P (S.qs * U) - S.h = (S.g1 * S.qs) * (U - 1) + (U - 1) ^ 2 *
      (S.g2 * S.qs ^ 2 + S.g3 * S.qs ^ 3 * (U + 2) +
        S.A4 * (S.w * S.qs) ^ 2 / (1 - S.w * S.qs) ^ 2 / (1 - S.w * S.qs * U)) := by
  unfold P4Data.h P4Data.P
  have hU2 : 1 - S.qs * U * S.w ≠ 0 := by
    rwa [show S.qs * U * S.w = S.w * S.qs * U by ring]
  have hU3 : 1 - S.qs * S.w ≠ 0 := by rwa [show S.qs * S.w = S.w * S.qs by ring]
  field_simp
  ring

/-- `P_4'(q_*) = g_1` (`spinnotes:K1`(4)). -/
theorem P4Data.hasDerivAt_P_qs (S : P4Data) (hs : 1 - S.w * S.qs ≠ 0) :
    HasDerivAt S.P S.g1 S.qs := by
  have h1 : HasDerivAt (fun q : ℂ => S.g1 * q) S.g1 S.qs := by
    simpa using (hasDerivAt_id S.qs).const_mul S.g1
  have hlin : HasDerivAt (fun q : ℂ => S.w * q) S.w S.qs := by
    simpa using (hasDerivAt_id S.qs).const_mul S.w
  have hden : HasDerivAt (fun q : ℂ => 1 - S.w * q) (-S.w) S.qs := by
    simpa using hlin.const_sub 1
  have hfrac : HasDerivAt (fun q : ℂ => S.w * q / (1 - S.w * q))
      ((S.w * (1 - S.w * S.qs) - S.w * S.qs * (-S.w)) / (1 - S.w * S.qs) ^ 2) S.qs :=
    hlin.div hden hs
  have hA : HasDerivAt (fun q : ℂ => S.A4 * (S.w * q / (1 - S.w * q) -
      S.w * q / (1 - S.w * S.qs) ^ 2))
      (S.A4 * ((S.w * (1 - S.w * S.qs) - S.w * S.qs * (-S.w)) / (1 - S.w * S.qs) ^ 2 -
        S.w / (1 - S.w * S.qs) ^ 2)) S.qs := by
    refine (hfrac.sub ?_).const_mul S.A4
    simpa [div_eq_mul_inv, mul_comm] using hlin.mul_const ((1 - S.w * S.qs) ^ 2)⁻¹
  have h2 : HasDerivAt (fun q : ℂ => S.g2 * (q ^ 2 - 2 * S.qs * q))
      (S.g2 * (2 * S.qs - 2 * S.qs)) S.qs := by
    refine HasDerivAt.const_mul S.g2 ?_
    have h := ((hasDerivAt_pow 2 S.qs).sub ((hasDerivAt_id S.qs).const_mul (2 * S.qs)))
    convert h using 1
    · ext q; simp
    · simp
  have h3 : HasDerivAt (fun q : ℂ => S.g3 * (q ^ 3 - 3 * S.qs ^ 2 * q))
      (S.g3 * (3 * S.qs ^ 2 - 3 * S.qs ^ 2)) S.qs := by
    refine HasDerivAt.const_mul S.g3 ?_
    have h := ((hasDerivAt_pow 3 S.qs).sub ((hasDerivAt_id S.qs).const_mul (3 * S.qs ^ 2)))
    convert h using 1
    · ext q; simp
    · simp
  have hall := ((h1.add hA).add h2).add h3
  have hfun : S.P = fun q => S.g1 * q + S.A4 * (S.w * q / (1 - S.w * q) -
      S.w * q / (1 - S.w * S.qs) ^ 2) + S.g2 * (q ^ 2 - 2 * S.qs * q) +
      S.g3 * (q ^ 3 - 3 * S.qs ^ 2 * q) := by
    funext q; unfold P4Data.P; ring
  rw [hfun]
  convert hall using 1
  field_simp
  ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.P_sub_h_eq_K16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.P_sub_h_eq_K16

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.P_sub_h_eq_K17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.P_sub_h_eq_K17

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.P_sub_h_eq_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.P_sub_h_eq_U

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.hasDerivAt_P_qs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.hasDerivAt_P_qs

end FormalResearch.ModularBootstrap.Spin.SpinZ
