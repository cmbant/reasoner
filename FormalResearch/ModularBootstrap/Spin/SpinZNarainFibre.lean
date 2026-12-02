module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZNarainWeights

/-!
# SPIN-Z Part A: Narain fibre densities and the floors `eq:L14`, `eq:L15`, `(1,0)` fibre

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L2`(2).  Conventions of the paper
(`spinning_integer_wider_cone.tex`): the Narain vector `(m, w)` at radius `R` has
`t_L = (m/R + w R/2)^2/2`, `t_R = (m/R - w R/2)^2/2` (`narTL`, `narTR`), so `t_L - t_R = m w` and
`t_L + t_R = (m/R)^2 + (w R/2)^2 = E`.

For a fibre that parametrises its radius by `E` (`R = R(E)`) the pushforward of `2 Lambda_a g_sing(R) dR`
to the energy line has density `rhoFib R a E = 2 Lambda_a g_sing(R(E)) |R'(E)|`; the density `rho_B` of the
Narain measure `B` at `(E, J)` is the sum of such fibre densities over the lattice vectors with `m w = J`
(and both roots in `R`), all nonnegative, so `rho_B >= rhoFib` for any single fibre.  (The identification
of `B` with the pushforward is a measure-theoretic bookkeeping step not formalised here.)

* `Rplus E J = sqrt(E+J) + sqrt(E-J) = R_+`: the `(J, 1)` fibre root; `narTL/narTR` at `R_+` equal
  `(E +- J)/2` (`narT_Rplus`), `Rplus' = R_+/(2 sqrt(E^2 - J^2))` (`hasDerivAt_Rplus`, the Jacobian of
  `spinnotes:L9`).
* **`eq:L14`** (`rhoFib_J1_ge`): `rho_{(J,1)}(E,J) sqrt(E^2-J^2) >= (3 sqrt 3/(2 pi)) R_+^{-2} e^{2 gamma a}`
  for `J >= 1`, `E > J` (`c_0 = 3 sqrt 3/(2 pi)`).
* **`eq:L15`** (`rhoFib_J1_sing_ge`): for `J >= 1`, `s = t_R = (E-J)/2`, `0 < s < 1/(128 J)`:
  `rho_{(J,1)} sqrt(E^2-J^2) >= sqrt 2 2^{-6/5} J^{-5/2} s^{-2/5} e^{2 gamma a}` (`c_1 = 2^{-7/10}`).  Uses
  `gSing_eq_of_mem` (hence `narain_intervals_disjoint`) and `|R_+ - sqrt(2J)| < r_J` (the paper's
  claim; its subsequent bound `<= 2 sqrt(2s)` is also proved).
* **`(1,0)` fibre** (`rhoFib_10_ge`): `R(E) = E^{-1/2}`, and for `E = 2 s`, `s > 0`:
  `rho_{(1,0)}(2s, 0) 2s >= (1/4) min(1,s)/(1+s)^2 e^{2 gamma a}` (`c_2 = 1/4`).
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `t_L = (m/R + w R/2)^2/2`. -/
noncomputable def narTL (R : ℝ) (m w : ℤ) : ℝ := ((m : ℝ) / R + w * R / 2) ^ 2 / 2

/-- `t_R = (m/R - w R/2)^2/2`. -/
noncomputable def narTR (R : ℝ) (m w : ℤ) : ℝ := ((m : ℝ) / R - w * R / 2) ^ 2 / 2

lemma narTL_sub_narTR {R : ℝ} (hR : R ≠ 0) (m w : ℤ) : narTL R m w - narTR R m w = m * w := by
  unfold narTL narTR; field_simp; ring

/-- The `(J, 1)` fibre root `R_+ = sqrt(E+J) + sqrt(E-J) = sqrt(2t_L) + sqrt(2t_R)`. -/
noncomputable def Rplus (E : ℝ) (J : ℝ) : ℝ := Real.sqrt (E + J) + Real.sqrt (E - J)

/-- Density of one Narain fibre `R = R(E)`: `2 Lambda_a g_sing(R(E)) |R'(E)|`. -/
noncomputable def rhoFib (R : ℝ → ℝ) (a E : ℝ) : ℝ := 2 * lamA a * gSing (R E) * |deriv R E|

lemma Rplus_pos {E J : ℝ} (h : |J| < E) : 0 < Rplus E J := by
  have := abs_lt.mp h
  unfold Rplus
  have : 0 < Real.sqrt (E + J) := Real.sqrt_pos.mpr (by linarith)
  have : 0 ≤ Real.sqrt (E - J) := Real.sqrt_nonneg _
  linarith

/-- At `R = R_+` the `(J, 1)` vector has `t_L = (E+J)/2`, `t_R = (E-J)/2`. -/
theorem narT_Rplus {E : ℝ} {J : ℤ} (h : |(J : ℝ)| < E) :
    narTL (Rplus E J) J 1 = (E + J) / 2 ∧ narTR (Rplus E J) J 1 = (E - J) / 2 := by
  have hab := abs_lt.mp h
  set p := Real.sqrt (E + J) with hp
  set q := Real.sqrt (E - J) with hq
  have hp2 : p ^ 2 = E + J := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = E - J := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hR : 0 < p + q := by linarith
  have hJ : (J : ℝ) / (p + q) = (p - q) / 2 := by
    rw [div_eq_div_iff hR.ne' (by norm_num)]; nlinarith
  have e1 : (J : ℝ) / Rplus E J + (1 : ℤ) * Rplus E J / 2 = p := by
    simp only [Rplus, ← hp, ← hq]; push_cast; rw [hJ]; ring
  have e2 : (J : ℝ) / Rplus E J - (1 : ℤ) * Rplus E J / 2 = -q := by
    simp only [Rplus, ← hp, ← hq]; push_cast; rw [hJ]; ring
  unfold narTL narTR
  rw [e1, e2]
  constructor
  · rw [hp2]
  · rw [neg_sq, hq2]

/-- The Jacobian `dR_+/dE = R_+/(2 sqrt(E^2 - J^2))` (`spinnotes:L9`). -/
theorem hasDerivAt_Rplus {E J : ℝ} (h : |J| < E) :
    HasDerivAt (fun E => Rplus E J) (Rplus E J / (2 * Real.sqrt (E ^ 2 - J ^ 2))) E := by
  have hab := abs_lt.mp h
  have hp : 0 < E + J := by linarith
  have hq : 0 < E - J := by linarith
  have h1 : HasDerivAt (fun E => Real.sqrt (E + J)) (1 / (2 * Real.sqrt (E + J))) E := by
    simpa using ((hasDerivAt_id E).add_const J).sqrt hp.ne'
  have h2 : HasDerivAt (fun E => Real.sqrt (E - J)) (1 / (2 * Real.sqrt (E - J))) E := by
    simpa using ((hasDerivAt_id E).sub_const J).sqrt hq.ne'
  have h3 := h1.add h2
  have hsp := Real.sqrt_pos.mpr hp
  have hsq := Real.sqrt_pos.mpr hq
  have hprod : Real.sqrt (E ^ 2 - J ^ 2) = Real.sqrt (E + J) * Real.sqrt (E - J) := by
    rw [← Real.sqrt_mul hp.le]; congr 1; ring
  have h4 : HasDerivAt (fun E => Rplus E J)
      (1 / (2 * Real.sqrt (E + J)) + 1 / (2 * Real.sqrt (E - J))) E := h3
  refine h4.congr_deriv ?_
  rw [hprod]; unfold Rplus; field_simp; ring

lemma deriv_Rplus {E J : ℝ} (h : |J| < E) :
    deriv (fun E => Rplus E J) E = Rplus E J / (2 * Real.sqrt (E ^ 2 - J ^ 2)) :=
  (hasDerivAt_Rplus h).deriv

lemma sqrt_E2_pos {E J : ℝ} (h : |J| < E) : 0 < Real.sqrt (E ^ 2 - J ^ 2) := by
  have := abs_lt.mp h
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- `rho_{(J,1)} sqrt(E^2-J^2) = Lambda_a g_sing(R_+) R_+`. -/
lemma rhoFib_J1_mul_sqrt {a E J : ℝ} (h : |J| < E) :
    rhoFib (fun E => Rplus E J) a E * Real.sqrt (E ^ 2 - J ^ 2) =
      lamA a * gSing (Rplus E J) * Rplus E J := by
  have hs := sqrt_E2_pos h
  have hR := Rplus_pos h
  unfold rhoFib
  rw [deriv_Rplus h, abs_of_pos (by positivity)]
  field_simp

/-- **`eq:L14`**: `rho_{(J,1)}(E,J) sqrt(E^2-J^2) >= c_0 R_+^{-2} e^{2 gamma a}`,
`c_0 = 3 sqrt 3/(2 pi)`, for `J >= 1`, `E > J`. -/
theorem rhoFib_J1_ge {a E : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hE : (J : ℝ) < E) :
    3 * Real.sqrt 3 / (2 * π) * ((Rplus E J) ^ 2)⁻¹ * lamA a ≤
      rhoFib (fun E => Rplus E J) a E * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have h : |(J : ℝ)| < E := by rw [abs_of_nonneg (by linarith)]; exact hE
  rw [rhoFib_J1_mul_sqrt h]
  have hR := Rplus_pos h
  have hR1 : 1 ≤ Rplus E J := by
    unfold Rplus
    have h1 : 1 ≤ Real.sqrt (E + J) := by
      rw [Real.one_le_sqrt]; linarith
    have := Real.sqrt_nonneg (E - J)
    linarith
  have hg := gNar_ge hR1
  have hgs := gSing_ge_gNar (Rplus E J)
  have hΛ := lamA_pos a
  have e : ((Rplus E J) ^ 2)⁻¹ = (Rplus E J ^ 3)⁻¹ * Rplus E J := by
    field_simp
  calc 3 * Real.sqrt 3 / (2 * π) * ((Rplus E J) ^ 2)⁻¹ * lamA a
      = lamA a * (3 * Real.sqrt 3 / (2 * π) * (Rplus E J ^ 3)⁻¹) * Rplus E J := by rw [e]; ring
    _ ≤ lamA a * gSing (Rplus E J) * Rplus E J := by
        gcongr
        exact hg.trans hgs

/-- Real-variable form of `|R_+ - u| < r_J`: `u^2 v^2 < 1/32`, `u^2 >= 2` imply
`sqrt(u^2+v^2) + v - u < 1/(4u)`. -/
lemma Rplus_sub_lt {u v : ℝ} (hu : Real.sqrt 2 ≤ u) (hv : 0 < v) (huv : u ^ 2 * v ^ 2 < 1 / 32) :
    Real.sqrt (u ^ 2 + v ^ 2) + v - u < 1 / (4 * u) := by
  have hu2 : 2 ≤ u ^ 2 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hu0 : 0 < u := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hu
  have hsq : Real.sqrt (u ^ 2 + v ^ 2) ≤ u + v ^ 2 / (2 * u) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : (u + v ^ 2 / (2 * u)) ^ 2 = u ^ 2 + v ^ 2 + (v ^ 2 / (2 * u)) ^ 2 := by
      field_simp; ring
    rw [this]; nlinarith [sq_nonneg (v ^ 2 / (2 * u))]
  have hw : (u * v) ^ 2 < 1 / 32 := by nlinarith
  have hw1 : u * v < 1 / 5 := by nlinarith [mul_pos hu0 hv]
  have hv2 : v ^ 2 < 1 / 64 := by nlinarith
  have : u * (Real.sqrt (u ^ 2 + v ^ 2) + v - u) < 1 / 4 := by
    have h1 : u * (Real.sqrt (u ^ 2 + v ^ 2) + v - u) ≤ u * (v ^ 2 / (2 * u) + v) := by gcongr; linarith
    have h2 : u * (v ^ 2 / (2 * u) + v) = v ^ 2 / 2 + u * v := by field_simp
    nlinarith
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- **`eq:L15`**: for `J >= 1`, `s = t_R = (E - J)/2 in (0, 1/(128 J))`,
`rho_{(J,1)}(E,J) sqrt(E^2-J^2) >= sqrt 2 2^{-6/5} J^{-5/2} s^{-2/5} e^{2 gamma a}`
(`sqrt 2 2^{-6/5} = 2^{-7/10}`). -/
theorem rhoFib_J1_sing_ge {a s : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hs : 0 < s)
    (hsJ : s < 1 / (128 * (J : ℝ))) :
    Real.sqrt 2 * 2 ^ (-(6 / 5 : ℝ)) * (J : ℝ) ^ (-(5 / 2 : ℝ)) * s ^ (-(2 / 5 : ℝ)) * lamA a ≤
      rhoFib (fun E => Rplus E J) a ((J : ℝ) + 2 * s) *
        Real.sqrt (((J : ℝ) + 2 * s) ^ 2 - (J : ℝ) ^ 2) := by
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  set E := (J : ℝ) + 2 * s with hE
  have h : |(J : ℝ)| < E := by rw [abs_of_nonneg hJ0.le, hE]; linarith
  rw [rhoFib_J1_mul_sqrt h]
  set u := Real.sqrt (2 * (J : ℝ)) with hu
  set v := Real.sqrt (2 * s) with hv
  have hu2 : u ^ 2 = 2 * J := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = 2 * s := Real.sq_sqrt (by positivity)
  have hv0 : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hu2' : Real.sqrt 2 ≤ u := Real.sqrt_le_sqrt (by linarith)
  have hu0 : 0 < u := by have := Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num); linarith
  have hRe : Rplus E J = Real.sqrt (u ^ 2 + v ^ 2) + v := by
    unfold Rplus
    have e1 : E + J = u ^ 2 + v ^ 2 := by rw [hu2, hv2, hE]; ring
    have e2 : E - J = v ^ 2 := by rw [hv2, hE]; ring
    rw [e1, e2, Real.sqrt_sq hv0.le]
  have huv : u ^ 2 * v ^ 2 < 1 / 32 := by
    rw [hu2, hv2]
    have : 4 * ((J : ℝ) * s) < 4 * (1 / 128) := by
      have := (lt_div_iff₀ (by positivity : (0:ℝ) < 128 * J)).mp hsJ
      nlinarith
    nlinarith
  have hlt := Rplus_sub_lt hu2' hv0 huv
  rw [← hRe] at hlt
  have hRu : u + v ≤ Rplus E J := by
    rw [hRe]; have := Real.sqrt_nonneg (u ^ 2 + v ^ 2)
    have : u ≤ Real.sqrt (u ^ 2 + v ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  have hRu2 : Rplus E J ≤ u + 2 * v := by
    rw [hRe]
    have : Real.sqrt (u ^ 2 + v ^ 2) ≤ u + v := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    linarith
  have hmem : Rplus E J ∈ narI J := by
    unfold narI narC narR
    rw [← hu]
    refine ⟨?_, ?_⟩
    · have : 1 / (4 * Real.sqrt (2 * (J : ℝ))) > 0 := by positivity
      rw [← hu] at this
      linarith
    · have : 1 / (4 * Real.sqrt (2 * (J : ℝ))) = 1 / (4 * u) := by rw [hu]
      rw [this]; linarith
  rw [gSing_eq_of_mem hJ hmem]
  have hgpos := gNar_pos (Rplus_pos h)
  have hΛ := lamA_pos a
  have hC : narC J = u := rfl
  have hdist : |Rplus E J - narC J| = Rplus E J - u := by
    rw [hC, abs_of_pos (by linarith)]
  rw [hdist]
  have hpos : 0 < Rplus E J - u := by linarith
  have hle : Rplus E J - u ≤ 2 * v := by linarith
  have hpow : (2 * v) ^ (-(4 / 5 : ℝ)) ≤ (Rplus E J - u) ^ (-(4 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num)
  have hJpow : ((J : ℝ) ^ 3)⁻¹ * Real.sqrt (J : ℝ) = (J : ℝ) ^ (-(5 / 2 : ℝ)) := by
    have e3 : (J : ℝ) ^ (-(3 : ℝ)) = ((J : ℝ) ^ 3)⁻¹ := by
      rw [Real.rpow_neg hJ0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← e3, Real.sqrt_eq_rpow, ← Real.rpow_add hJ0]; norm_num
  have e1 : (2 * v) ^ (-(4 / 5 : ℝ)) = 2 ^ (-(6 / 5 : ℝ)) * s ^ (-(2 / 5 : ℝ)) := by
    rw [hv, Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hs.le,
      show (1 / 2 * -(4 / 5 : ℝ)) = -(2 / 5 : ℝ) by norm_num, ← mul_assoc,
      ← Real.rpow_add (by norm_num)]
    norm_num
  have hu' : u = Real.sqrt 2 * Real.sqrt (J : ℝ) := by
    rw [hu, Real.sqrt_mul (by norm_num)]
  have hconst : ((J : ℝ) ^ 3)⁻¹ * (2 * v) ^ (-(4 / 5 : ℝ)) * u =
      Real.sqrt 2 * 2 ^ (-(6 / 5 : ℝ)) * (J : ℝ) ^ (-(5 / 2 : ℝ)) * s ^ (-(2 / 5 : ℝ)) := by
    rw [e1, hu', ← hJpow]; ring
  have hJ3 : 0 < ((J : ℝ) ^ 3)⁻¹ := by positivity
  have hv' : 0 < (2 * v) ^ (-(4 / 5 : ℝ)) := by positivity
  calc Real.sqrt 2 * 2 ^ (-(6 / 5 : ℝ)) * (J : ℝ) ^ (-(5 / 2 : ℝ)) * s ^ (-(2 / 5 : ℝ)) * lamA a
      = lamA a * (((J : ℝ) ^ 3)⁻¹ * (2 * v) ^ (-(4 / 5 : ℝ))) * u := by rw [← hconst]; ring
    _ ≤ lamA a * (((J : ℝ) ^ 3)⁻¹ * (Rplus E J - u) ^ (-(4 / 5 : ℝ))) * Rplus E J := by
        have h1 : ((J : ℝ) ^ 3)⁻¹ * (2 * v) ^ (-(4 / 5 : ℝ)) ≤
            ((J : ℝ) ^ 3)⁻¹ * (Rplus E J - u) ^ (-(4 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow hJ3.le
        have h2 : u ≤ Rplus E J := by linarith
        have h3 : 0 ≤ ((J : ℝ) ^ 3)⁻¹ * (2 * v) ^ (-(4 / 5 : ℝ)) := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hΛ.le) h2 hu0.le (by positivity)
    _ ≤ lamA a * (gNar (Rplus E J) + ((J : ℝ) ^ 3)⁻¹ * (Rplus E J - u) ^ (-(4 / 5 : ℝ))) * Rplus E J := by
        have := Rplus_pos h
        gcongr
        linarith


/-! ### The `(1, 0)` fibre -/

/-- The `(1, 0)` fibre radius `R(E) = E^{-1/2}` (`t_L = t_R = 1/(2R^2) = E/2`). -/
noncomputable def Rone (E : ℝ) : ℝ := (Real.sqrt E)⁻¹

theorem narT_Rone {E : ℝ} (hE : 0 < E) :
    narTL (Rone E) 1 0 = E / 2 ∧ narTR (Rone E) 1 0 = E / 2 := by
  have h : ((Rone E)⁻¹) ^ 2 = E := by
    unfold Rone; rw [inv_inv]; exact Real.sq_sqrt hE.le
  unfold narTL narTR
  simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero, sub_zero, zero_div]
  rw [one_div, h]; exact ⟨rfl, rfl⟩

theorem hasDerivAt_Rone {E : ℝ} (hE : 0 < E) :
    HasDerivAt Rone (-(1 / (2 * E * Real.sqrt E))) E := by
  have hs := Real.sqrt_pos.mpr hE
  have h := (Real.hasDerivAt_sqrt hE.ne').inv hs.ne'
  refine h.congr_deriv ?_
  have : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE.le
  field_simp
  rw [this]

/-- `rho_{(1,0)}(E, 0) E = Lambda_a g_sing(E^{-1/2}) E^{-1/2}`. -/
lemma rhoFib_Rone_mul {a E : ℝ} (hE : 0 < E) :
    rhoFib Rone a E * E = lamA a * gSing (Rone E) * Rone E := by
  have hs := Real.sqrt_pos.mpr hE
  unfold rhoFib
  rw [(hasDerivAt_Rone hE).deriv, abs_neg, abs_of_pos (by positivity)]
  unfold Rone
  field_simp

/-- `g(R) R` at `R = (2s)^{-1/2}`: `3 sqrt 3 / (pi (1/(2s) + 4 s^2))`. -/
lemma gNar_mul_Rone {s : ℝ} (hs : 0 < s) :
    gNar (Rone (2 * s)) * Rone (2 * s) = 3 * Real.sqrt 3 / (π * (1 / (2 * s) + 4 * s ^ 2)) := by
  have hr : 0 < Real.sqrt (2 * s) := Real.sqrt_pos.mpr (by positivity)
  have h2 : Real.sqrt (2 * s) ^ 2 = 2 * s := Real.sq_sqrt (by positivity)
  unfold gNar Rone
  have hp := Real.pi_pos
  have h3 : 0 < Real.sqrt 3 := by positivity
  set r := Real.sqrt (2 * s)
  field_simp
  have h6 : r ^ 6 = 8 * s ^ 3 := by
    have : r ^ 6 = (r ^ 2) ^ 3 := by ring
    rw [this, h2]; ring
  rw [h6, h2]; ring

/-- Elementary lower bound `6 sqrt 3 s/(pi (1 + 8 s^3)) >= (1/4) min(1,s)/(1+s)^2`. -/
lemma tenfibre_floor {s : ℝ} (hs : 0 < s) :
    1 / 4 * min 1 s / (1 + s) ^ 2 ≤ 3 * Real.sqrt 3 / (π * (1 / (2 * s) + 4 * s ^ 2)) := by
  have hp := Real.pi_pos
  have hp3 : π < 3.15 := Real.pi_lt_d2
  have h3 : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have e : 3 * Real.sqrt 3 / (π * (1 / (2 * s) + 4 * s ^ 2)) =
      6 * Real.sqrt 3 * s / (π * (1 + 8 * s ^ 3)) := by field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total s 1 with h | h
  · rw [min_eq_right h]
    have h1 : 1 + 8 * s ^ 3 ≤ 9 := by nlinarith [pow_le_one₀ hs.le h (n := 3)]
    nlinarith [mul_pos hs hp, mul_pos hs (by linarith : (0:ℝ) < Real.sqrt 3 - 1.7),
      mul_le_mul_of_nonneg_left h1 (mul_pos hs hp).le, sq_nonneg (1 + s)]
  · rw [min_eq_left h]
    have h1 : 1 + 8 * s ^ 3 ≤ 9 * s ^ 3 := by nlinarith [one_le_pow₀ h (n := 3)]
    have h2 : 0 < s ^ 3 := by positivity
    have hs2 : (1 + s) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
    nlinarith [mul_pos h2 hp, mul_le_mul_of_nonneg_left h1 hp.le,
      mul_pos (mul_pos hs hp) (by linarith : (0:ℝ) < Real.sqrt 3 - 1.7), pow_pos hs 3,
      mul_le_mul_of_nonneg_left hs2 (mul_pos hs hp).le]

/-- **`(1,0)` fibre** (`spinnotes:L2`(2)): `rho_{(1,0)}(2s, 0) 2s >= (1/4) min(1,s)/(1+s)^2 e^{2 gamma a}`
(`c_2 = 1/4`; in particular `>= (1/16) s e^{2 gamma a}` for `0 < s < 1`). -/
theorem rhoFib_10_ge {a s : ℝ} (hs : 0 < s) :
    1 / 4 * min 1 s / (1 + s) ^ 2 * lamA a ≤ rhoFib Rone a (2 * s) * (2 * s) := by
  have hE : 0 < 2 * s := by positivity
  rw [rhoFib_Rone_mul hE]
  have hg := gSing_ge_gNar (Rone (2 * s))
  have hR : 0 < Rone (2 * s) := by
    unfold Rone; exact inv_pos.mpr (Real.sqrt_pos.mpr hE)
  have hΛ := lamA_pos a
  have h1 := tenfibre_floor hs
  rw [← gNar_mul_Rone hs] at h1
  calc 1 / 4 * min 1 s / (1 + s) ^ 2 * lamA a
      ≤ gNar (Rone (2 * s)) * Rone (2 * s) * lamA a := by gcongr
    _ ≤ lamA a * gSing (Rone (2 * s)) * Rone (2 * s) := by
        have := mul_le_mul_of_nonneg_right hg hR.le
        nlinarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoFib_J1_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoFib_J1_ge

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoFib_J1_sing_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoFib_J1_sing_ge

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoFib_10_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoFib_10_ge

end FormalResearch.ModularBootstrap.Spin.SpinZ
