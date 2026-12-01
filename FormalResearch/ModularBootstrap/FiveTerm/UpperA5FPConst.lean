module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQtJet
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA5

/-! # A5 step R3: the constant identities of the finite-part cancellation

With `q₀ = π/(2√2)`, `p₁ = c^{-1/3} α_C / c_*`, `p₂ = 3|a₁|/(16c)` (`slitVacuumMain`), the odd-Laurent jets of
`tip_primitive_laurent_jet` and `κ/λ = β c^{2/3}` (`betaTip_mul_rpow`), the Laurent coefficients of
`H(w) = (κ/λ)^{3/2}(p₁ Ha + p₂ Hb)(λ w/κ)` are
`H₀ = (κ/λ)^{3/2} p₂ Hb(0) = -(2/3) b` and `H₁ = (κ/λ)^{1/2}(p₁ Ha'(0) + p₂ Hb'(0)) = -2a(1 + λ c_Sm) - 2bλ g₁^{geo}/κ`
(`a = 1/(2π)`, `b = |a₁|/(2π)`), so that `c₂ = a A₀ + b A₁ + H₁/2 = 0` for `A₀ = 1 + λ c_Sm`, `A₁ = λ g₁/κ`.
Only `kTip = 4·2^{3/4}/(9√π)` and the jets are used.  Class: proved. -/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPConst

open FiveTerm.UpperDesign UpperA5Slit FormalResearch.ModularBootstrap FormalResearch.Special
  FormalResearch.ModularBootstrap.Upper.Comb

/-- The tip value `q₀ = (y²)'(ξ_*)`. -/
noncomputable def q0 : ℝ := π / (2 * √2)

theorem s2_sq : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = 2 * √2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [show (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- `2√2 · √q₀ = 2^{3/4} √π`. -/
theorem K1 : 2 * √2 * √q0 = (2 : ℝ) ^ (3 / 4 : ℝ) * √π := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs2 : (0 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hq : 0 < q0 := by unfold q0; positivity
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hqq : √q0 * √q0 = q0 := Real.mul_self_sqrt hq.le
  have hpp : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have hs := s2_sq
  have hlhs : 0 ≤ 2 * √2 * √q0 := by positivity
  have hrhs : 0 ≤ (2 : ℝ) ^ (3 / 4 : ℝ) * √π := by positivity
  refine (sq_eq_sq₀ hlhs hrhs).1 ?_
  have e1 : (2 * √2 * √q0) ^ 2 = 8 * q0 := by nlinarith only [hsq, hqq]
  have e2 : ((2 : ℝ) ^ (3 / 4 : ℝ) * √π) ^ 2 = 2 * √2 * π := by
    rw [mul_pow, hs, Real.sq_sqrt Real.pi_pos.le]
  rw [e1, e2]; unfold q0; field_simp; nlinarith only [hsq]

theorem beta_three_halves : betaTip ^ (3 / 2 : ℝ) = 3 * π * kTip / 2 := by
  unfold betaTip KTip
  rw [← Real.rpow_mul (by have := kTip_pos; positivity)]
  norm_num
  ring

theorem betaTip_eq_sq : betaTip = (betaTip ^ (1 / 2 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul betaTip_pos.le]; norm_num

theorem beta_three_halves' : betaTip ^ (3 / 2 : ℝ) = betaTip * betaTip ^ (1 / 2 : ℝ) := by
  conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add betaTip_pos, Real.rpow_one]

theorem kTip_eq : kTip = 4 * (2 : ℝ) ^ (3 / 4 : ℝ) / (9 * √π) := rfl

/-- `(κ/λ)^{3/2} = (3π k_tip/2) c`. -/
theorem kl_three_halves {c : ℝ} (hc : 0 < c) : (kappaComb / lam c) ^ (3 / 2 : ℝ) = 3 * π * kTip / 2 * c := by
  rw [← betaTip_mul_rpow hc, Real.mul_rpow betaTip_pos.le (Real.rpow_nonneg hc.le _), beta_three_halves,
    ← Real.rpow_mul hc.le]
  norm_num

theorem kl_half {c : ℝ} (hc : 0 < c) :
    (kappaComb / lam c) ^ (1 / 2 : ℝ) = betaTip ^ (1 / 2 : ℝ) * c ^ (1 / 3 : ℝ) := by
  rw [← betaTip_mul_rpow hc, Real.mul_rpow betaTip_pos.le (Real.rpow_nonneg hc.le _), ← Real.rpow_mul hc.le]
  norm_num

/-- Normal form of the square-root constants: `√q₀ = 2^{3/4}√π/(2√2)`. -/
theorem sqrt_q0_eq : √q0 = (2 : ℝ) ^ (3 / 4 : ℝ) * √π / (2 * √2) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [eq_div_iff (by positivity)]; linarith only [K1, mul_comm (√q0) (2 * √2)]

theorem H0_id {c : ℝ} (hc : 0 < c) :
    (kappaComb / lam c) ^ (3 / 2 : ℝ) * (3 * |airyZero 1| / (16 * c) * (-(1 / 3) * (√q0 * q0)⁻¹)) =
      -(2 / 3) * (|airyZero 1| / (2 * π)) := by
  rw [kl_three_halves hc, kTip_eq, sqrt_q0_eq]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs2 : (0 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hsp : (0 : ℝ) < √π := by positivity
  have hπ : π = √π ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  unfold q0
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  generalize (2 : ℝ) ^ (3 / 4 : ℝ) = s2 at *
  generalize √2 = r2 at *
  generalize √π = sp at *
  rw [hπ]
  field_simp
  rw [hsq]; ring

theorem P2 : 3 * (3 * π * kTip / 2) = 4 * √2 * √q0 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsp : (0 : ℝ) < √π := by positivity
  have hπ : π = √π ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  have hk := K1
  rw [kTip_eq]
  generalize √q0 = sq at *
  generalize (2 : ℝ) ^ (3 / 4 : ℝ) = s2 at *
  generalize √2 = r2 at *
  generalize √π = sp at *
  rw [hπ]
  field_simp
  nlinarith only [hk, hsp, h2]

theorem P3 : 15 * √2 * (3 * π * kTip / 2) = 40 * √q0 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsp : (0 : ℝ) < √π := by positivity
  have hπ : π = √π ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  have hk := K1
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [kTip_eq]
  generalize √q0 = sq at *
  generalize (2 : ℝ) ^ (3 / 4 : ℝ) = s2 at *
  generalize √2 = r2 at *
  generalize √π = sp at *
  rw [hπ]
  field_simp
  linear_combination (-180 * r2) * hk + 360 * sq * hsq

theorem Hb1_eq : (√q0 * q0 ^ 2)⁻¹ * (7 * π ^ 2 / 30) / 4 + (√q0)⁻¹ = 22 / (15 * √q0) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hq : 0 < q0 := by unfold q0; positivity
  have hs : 0 < √q0 := Real.sqrt_pos.2 hq
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq2 : q0 ^ 2 = π ^ 2 / 8 := by unfold q0; field_simp; nlinarith only [hsq]
  rw [hq2]; field_simp; ring

theorem H1_id {c : ℝ} (hc : 0 < c) :
    (kappaComb / lam c) ^ (1 / 2 : ℝ) *
        (c ^ (-(1 / 3) : ℝ) / cStar * alphaC * (-(√q0)⁻¹) +
          3 * |airyZero 1| / (16 * c) *
            ((√q0 * q0 ^ 2)⁻¹ * (7 * π ^ 2 / 30) / 4 + (√q0)⁻¹)) =
      -2 * (1 / (2 * π)) * (1 + lam c * cSmTip) -
        2 * (|airyZero 1| / (2 * π)) * lam c * g1GeoZero / kappaComb := by
  have hβ := betaTip_pos
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hrel := betaTip_mul_rpow hc
  have hv : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  have hu : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  have hlam : lam c = kappaComb / (betaTip * c ^ (2 / 3 : ℝ)) := by
    rw [hrel]; have : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
    field_simp
  have hcuv : c = c ^ (1 / 3 : ℝ) * c ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hc]; norm_num
  have hcm : c ^ (-(1 / 3) : ℝ) = (c ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg hc.le _
  have hβ2 := betaTip_eq_sq
  have hB : betaTip * betaTip ^ (1 / 2 : ℝ) = 3 * π * kTip / 2 := by rw [← beta_three_halves', beta_three_halves]
  have hP2 := P2
  have hP3 := P3
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : (0 : ℝ) < √2 := by positivity
  have hq : 0 < q0 := by unfold q0; positivity
  have hs : 0 < √q0 := Real.sqrt_pos.2 hq
  have hξ := xiStar_pos
  rw [kl_half hc, hcm, Hb1_eq, hlam]
  unfold cStar alphaC cSmTip g1GeoZero
  rw [← hB] at hP2 hP3
  clear hrel hlam hB
  generalize betaTip ^ (1 / 2 : ℝ) = s at *
  rw [hβ2] at hβ hP2 hP3 ⊢
  generalize c ^ (1 / 3 : ℝ) = u at *
  generalize c ^ (2 / 3 : ℝ) = v at *
  rw [hcuv]
  generalize |airyZero 1| = A
  generalize √q0 = sq at *
  generalize √2 = r2 at *
  generalize xiStar = ξ at *
  generalize kappaComb = κ at *
  have hs0 : 0 < s := by
    by_contra h
    have h := not_lt.1 h
    have h1 : s ^ 2 * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) h
    nlinarith only [h1, hP2, mul_pos h2 hs]
  have e1 : s * u * (u⁻¹ / (2 * ξ / (3 * s ^ 2)) * (ξ / (2 * r2 * π)) * -sq⁻¹) = -1 / π := by
    field_simp
    linear_combination (-1) * hP2
  have e2 : s * u * (3 * A / (16 * (u * v)) * (22 / (15 * sq))) = 11 * A / (15 * r2 * s ^ 2 * v) := by
    field_simp
    linear_combination (A * 66 / 15) * hP3
  have e3 : -2 * (1 / (2 * π)) * (1 + κ / (s ^ 2 * v) * (-(A / κ) * (7 * π / (15 * r2)))) -
      2 * (A / (2 * π)) * (κ / (s ^ 2 * v)) * -(4 * π / (15 * r2)) / κ =
      -1 / π + 11 * A / (15 * r2 * s ^ 2 * v) := by
    field_simp
    ring
  linear_combination e1 + e2 - e3


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPConst.H0_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms H0_id

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPConst.H1_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms H1_id

/-- `c₁ = b A₀ + (3/2) H₀ = b λ c_Sm` and `c₂ = a A₀ + b A₁ + H₁/2 = 0`, with `A₀ = 1 + λ c_Sm`, `A₁ = λ g₁/κ`,
`a = 1/(2π)`, `b = |a₁|/(2π)`, `H₀, H₁` the Laurent coefficients of the slit vacuum (`H0_id`, `H1_id`). -/
theorem c1_c2 {c : ℝ} (hc : 0 < c) :
    (|airyZero 1| / (2 * π)) * (1 + lam c * cSmTip) + (3 / 2) *
        ((kappaComb / lam c) ^ (3 / 2 : ℝ) * (3 * |airyZero 1| / (16 * c) * (-(1 / 3) * (√q0 * q0)⁻¹))) =
      (|airyZero 1| / (2 * π)) * (lam c * cSmTip) ∧
    (1 / (2 * π)) * (1 + lam c * cSmTip) + (|airyZero 1| / (2 * π)) * (lam c * g1GeoZero / kappaComb) +
      (1 / 2) * ((kappaComb / lam c) ^ (1 / 2 : ℝ) *
        (c ^ (-(1 / 3) : ℝ) / cStar * alphaC * (-(√q0)⁻¹) +
          3 * |airyZero 1| / (16 * c) *
            ((√q0 * q0 ^ 2)⁻¹ * (7 * π ^ 2 / 30) / 4 + (√q0)⁻¹))) = 0 := by
  constructor
  · rw [H0_id hc]; ring
  · rw [H1_id hc]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPConst.c1_c2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c1_c2

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPConst
