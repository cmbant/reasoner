module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuTable

/-!
# `ctu:table` in the c-centred variable (Corollary ctu.6, c-centred columns)

Source: `CFT/modular_bootstrap/paper/constant_term_universality.tex`, `ctu:main` (the c-centred form:
`B_0^* = c_0^* - c_vac/Λ_V`, `d_{2,c}^* = d_2^* - (c_vac/3) A_opt`, other coefficients unchanged) and the
c-centred columns of `ctu:table`.

The c̃-convention values are those of `CtuTable` (`table_virasoro`, `table_ns`, `table_u1vir`, `table_w3`,
`table_w4`). `c_vac` is `1` (Virasoro), `3/2` (`𝒩 = 1` NS), `2` (`U(1) × Vir`, the `k = 1` row), `2` (`𝒲₃`),
`3` (`𝒲₄`). Using `arsinh 1 = π ξ_*` (`CtuTable.arsinh_one_eq`) one has `Λ_V = 12/(1 + 4 ξ_*²)`, so
`c_vac/Λ_V = c_vac (1 + 4ξ_*²)/12` (`div_lambdaV`). Every closed form below is algebra on the proved `CtuTable`
closed forms; `A_opt` and `c_1^Langer` stay symbolic, as in the paper's definition of `d_2^*`.

The decimals of the paper's c-centred columns are reproduced by these closed forms (quadrature evidence,
`CFT/modular_bootstrap/paper/constant_term_universality.tex`), not checked here. Class: proved.
-/

@[expose] public section

open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FiveTerm.CtuTable

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuTableCentred

/-- `B_0^* = c_0^* - c_vac/Λ_V` (`ctu:main`, c-centred variable). -/
noncomputable def B0Centred (c0 cvac : ℝ) : ℝ := c0 - cvac / lambdaV

/-- `d_{2,c}^* = d_2^* - (c_vac/3) A_opt` (`ctu:main`, c-centred variable). -/
noncomputable def d2Centred (d2 cvac : ℝ) : ℝ := d2 - cvac / 3 * Aopt

/-- The c̃-convention `d_2^* = (2c_0^*/A_opt) c_1^Langer - A_opt γ_0` of a fixed-weight problem (`ctu:consts`). -/
noncomputable def d2StarProb (prob : FixedWeightProblem) : ℝ :=
  2 * Mixtures.c0StarOf prob.w prob.hw prob / Aopt * c1Langer - Aopt * gamma0Of (g1P prob) (g3P prob)

/-- `Λ_V = 12/(1 + 4 ξ_*²)`, so `c/Λ_V = c (1 + 4ξ_*²)/12`. -/
lemma div_lambdaV (c : ℝ) : c / lambdaV = c * (1 + 4 * xiStar ^ 2) / 12 := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  have hden : π ^ 2 + 4 * (π * xiStar) ^ 2 ≠ 0 := by positivity
  unfold lambdaV
  rw [arsinh_one_eq]
  field_simp

/-! ### Virasoro (`w = 1`, `Q = (1-q)²`, `c_vac = 1`) -/

/-- Virasoro `B_0^*` in the c-centred variable. -/
noncomputable def virB0c : ℝ := B0Centred (Mixtures.c0StarOf virasoroProblem.w virasoroProblem.hw virasoroProblem) 1

/-- Virasoro `d_{2,c}^*` in the c-centred variable. -/
noncomputable def virD2c : ℝ := d2Centred (d2StarProb virasoroProblem) 1

/-- **Virasoro c-centred row** (`ctu:table`, `c_vac = 1`). -/
theorem table_virasoro_centred :
    virB0c = (3 / (4 * √2) * (1 + 2 / π) * xiStar - 4 * xiStar ^ 2) - (1 + 4 * xiStar ^ 2) / 12 ∧
    virD2c = 2 * (3 / (4 * √2) * (1 + 2 / π) * xiStar - 4 * xiStar ^ 2) / Aopt * c1Langer -
      Aopt * ((21 * π - 78 + 8 * √2 * π * xiStar) / 40) - 1 / 3 * Aopt := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  have hc0 : Mixtures.c0StarOf virasoroProblem.w virasoroProblem.hw virasoroProblem = c0Star := by
    rw [c0StarOf_eq, table_virasoro.1]
    exact c0Star_eq_alphaTip_mul_g1Vir.symm
  have hγ : gamma0Of (g1P virasoroProblem) (g3P virasoroProblem) =
      (21 * π - 78 + 8 * √2 * π * xiStar) / 40 := by
    rw [table_virasoro.1, table_virasoro.2]
    unfold gamma0Of
    field_simp
    ring
  constructor
  · unfold virB0c B0Centred
    rw [hc0, div_lambdaV]
    unfold c0Star
    ring
  · unfold virD2c d2Centred d2StarProb
    rw [hc0, hγ]
    unfold c0Star
    ring

/-! ### `𝒩 = 1` NS (`w = 1`, `Q = (1-q^{1/2})²`, `c_vac = 3/2`) -/

/-- NS `B_0^*` in the c-centred variable. -/
noncomputable def nsB0c : ℝ := B0Centred (Mixtures.c0StarOf n1SuperVirasoroProblem.w n1SuperVirasoroProblem.hw
  n1SuperVirasoroProblem) (3 / 2)

/-- NS `d_{2,c}^*` in the c-centred variable. -/
noncomputable def nsD2c : ℝ := d2Centred (d2StarProb n1SuperVirasoroProblem) (3 / 2)

/-- **NS c-centred row** (`ctu:table`, `c_vac = 3/2`). -/
theorem table_ns_centred :
    nsB0c = ((3 - 2 / π) * xiStar / (4 * √2) - 2 * xiStar ^ 2) - (1 + 4 * xiStar ^ 2) / 8 ∧
    nsD2c = 2 * ((3 - 2 / π) * xiStar / (4 * √2) - 2 * xiStar ^ 2) / Aopt * c1Langer -
      Aopt * ((63 * π - 122 + 12 * √2 * π * xiStar) / 120) - 1 / 2 * Aopt := by
  have hc0 := (table_ns).2.2.1
  have hγ := (table_ns).2.2.2
  constructor
  · unfold nsB0c B0Centred
    rw [hc0, div_lambdaV]
    ring
  · unfold nsD2c d2Centred d2StarProb
    rw [hc0, hγ]
    ring

/-! ### `U(1) × Vir`, `k = 1` (`w = 2`, `Q = (1-q)²`, `c_vac = 2`) -/

/-- `U(1) × Vir` (`k = 1`) `B_0^*` in the c-centred variable. -/
noncomputable def u1B0c : ℝ := B0Centred (Mixtures.c0StarOf (u1VirProblem 1).w (u1VirProblem 1).hw (u1VirProblem 1)) 2

/-- `U(1) × Vir` (`k = 1`) `d_{2,c}^*` in the c-centred variable. -/
noncomputable def u1D2c : ℝ := d2Centred (d2StarProb (u1VirProblem 1)) 2

/-- **`U(1) × Vir` c-centred row** (`ctu:table`, `w = 2`, `c_vac = 2`). -/
theorem table_u1vir_centred :
    u1B0c = (3 / (4 * √2) * (1 + 2 / π) * xiStar - 4 * xiStar ^ 2 + xiStar / (2 * √2)) -
      (1 + 4 * xiStar ^ 2) / 6 ∧
    u1D2c = 2 * (3 / (4 * √2) * (1 + 2 / π) * xiStar - 4 * xiStar ^ 2 + xiStar / (2 * √2)) / Aopt *
        c1Langer - Aopt * ((21 * π - 78 + 8 * √2 * π * xiStar) / 40 + 7 * π / 20) - 2 / 3 * Aopt := by
  have hc0 := (table_u1vir 1).2.2.1
  have hγ := (table_u1vir 1).2.2.2
  push_cast at hc0 hγ
  constructor
  · unfold u1B0c B0Centred
    rw [hc0, div_lambdaV]
    unfold c0Star
    ring
  · unfold u1D2c d2Centred d2StarProb
    rw [hc0, hγ]
    unfold c0Star gamma0
    ring

/-! ### `𝒲₃` (`w = 2`, `Q = (1-q)⁴(1-q²)²`, `c_vac = 2`) -/

/-- `𝒲₃` `B_0^*` in the c-centred variable. -/
noncomputable def w3B0c : ℝ := B0Centred (Mixtures.c0StarOf w3Problem.w w3Problem.hw w3Problem) 2

/-- `𝒲₃` `d_{2,c}^*` in the c-centred variable. -/
noncomputable def w3D2c : ℝ := d2Centred (d2StarProb w3Problem) 2

/-- **`𝒲₃` c-centred row** (`ctu:table`, `c_vac = 2`). -/
theorem table_w3_centred :
    w3B0c = xiStar / (4 * √2) * (13 + 22 / π + 32 * √3 / 9 - 64 * √2 * xiStar) - (1 + 4 * xiStar ^ 2) / 6 ∧
    w3D2c = 2 * (xiStar / (4 * √2) * (13 + 22 / π + 32 * √3 / 9 - 64 * √2 * xiStar)) / Aopt * c1Langer -
      Aopt * (3 * π / 32 * ((91 / 3 - 130 / π + 1184 * √3 / 81 - 64 * √2 / 3 * xiStar) -
        7 / 15 * (13 + 22 / π + 32 * √3 / 9 - 64 * √2 * xiStar))) - 2 / 3 * Aopt := by
  constructor
  · unfold w3B0c B0Centred
    rw [c0StarOf_eq, table_w3.1, div_lambdaV]
    unfold alphaTip
    ring
  · unfold w3D2c d2Centred d2StarProb
    rw [c0StarOf_eq, table_w3.1, table_w3.2]
    unfold alphaTip gamma0Of
    ring

/-! ### `𝒲₄` (`w = 3`, `Q = (1-q)⁶(1-q²)⁴(1-q³)²`, `c_vac = 3`) -/

/-- `𝒲₄` `B_0^*` in the c-centred variable. -/
noncomputable def w4B0c : ℝ := B0Centred (Mixtures.c0StarOf w4Problem.w w4Problem.hw w4Problem) 3

/-- `𝒲₄` `d_{2,c}^*` in the c-centred variable. -/
noncomputable def w4D2c : ℝ := d2Centred (d2StarProb w4Problem) 3

/-- **`𝒲₄` c-centred row** (`ctu:table`, `c_vac = 3`); `M₁/₄`, `M₃/₄` as in `table_w4`. -/
theorem table_w4_centred :
    w4B0c = xiStar / (4 * √2) * (27 + 46 / π + 64 * √3 / 9 + 16 * (M14 + M34) / π - 160 * √2 * xiStar) -
      (1 + 4 * xiStar ^ 2) / 4 ∧
    w4D2c = 2 * (xiStar / (4 * √2) * (27 + 46 / π + 64 * √3 / 9 + 16 * (M14 + M34) / π - 160 * √2 * xiStar)) /
        Aopt * c1Langer -
      Aopt * (3 * π / 32 * ((63 - 148238 / (315 * π) + 2368 * √3 / 81 + 1936 * M14 / (45 * π) +
        3088 * M34 / (21 * π) - 160 * √2 / 3 * xiStar) -
        7 / 15 * (27 + 46 / π + 64 * √3 / 9 + 16 * (M14 + M34) / π - 160 * √2 * xiStar))) - 3 / 3 * Aopt := by
  constructor
  · unfold w4B0c B0Centred
    rw [c0StarOf_eq, table_w4.1, div_lambdaV]
    unfold alphaTip
    ring
  · unfold w4D2c d2Centred d2StarProb
    rw [c0StarOf_eq, table_w4.1, table_w4.2]
    unfold alphaTip gamma0Of
    ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTableCentred.table_virasoro_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms table_virasoro_centred

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTableCentred.table_ns_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms table_ns_centred

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTableCentred.table_u1vir_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms table_u1vir_centred

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTableCentred.table_w3_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms table_w3_centred

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTableCentred.table_w4_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms table_w4_centred

end FormalResearch.ModularBootstrap.FiveTerm.CtuTableCentred
