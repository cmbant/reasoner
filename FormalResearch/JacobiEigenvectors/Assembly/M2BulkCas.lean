module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrectorCore
public import FormalResearch.JacobiEigenvectors.Charts.WeberLangerV0
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkLabelsPhase
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkLabelsCasArith
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkPhasesKappa

/-!
# Paper J, Milestone M2 (part 2): `BulkPhaseInputs.casoratian` at `M ≤ 1`

Source: Paper J `app_thmA.tex`, `lem:smo-bulkphase` (2) and (4) at order `M ≤ 1` (`max M 1 = 1`).

## Proved here (guard-verified)

For the explicit M1 bulk Weber chains `weberChain F c (bulkWeberYExt F p X) (bulkG0 F p X)` on a
bulk block `[Jlo, Jhi]` and its mirror, we prove `BulkPhaseInputs.casoratian` at `M ≤ 1` with the
universal row-independent prefactor `pre = √(2 / π) * √h` (so `c0 = √(2 / π) > 0`):

1. `ampT_eq_mul_ampRow`: by the Langer identity `V₀ = √(T / (4 u - Y²))` (`bulkWeber_V0_eq_sqrt`),
   `g₀(u_k) * ampRow 1 k (Y(u_k) / (2 √u_k)) = ampT h (T(u_k))`, where
   `ampT h T = π^{1/4} √(2 / π) (2 h)^{1/4} T^{-1/4}` (the factor `(4 u - Y²)^{1/4}` cancels identically).
2. `weberChain_psiHat_phase_T`: on `[c', c + σ/2]` (which covers both `n` and `n + 1` for every
   overlap row `c' ≤ u_n ≤ c`, including `n = N_R`), `psiHat = ampT h (T(u_k)) * (cos(Θ_L(u_k)/h - π/4) + O(h))`
   from `pc_phase_osc_gExp` and `kappa_gExp` (`TheoremA/BulkLabelsPhase.lean`).
3. `bulkPhase_casoratian_m1`: combining left and mirror phases via `cas_pair`, `thetaL_add_mirror`,
   `a_n = √E_0(u_n) (1 + O(h))`, `θ_b = θ(u_n) + O(h)`, and `sin(θ(u_n)) = √T(u_n) / (2 √E_0(u_n))`,
   the product `a_n * ampT(T)^2 * sin(θ_b)` equals `√(2 / π) * √h * (1 + O(h))`, giving
   `BulkPhaseInputs.casoratian` at `M ≤ 1` with no edits to `BulkWeber.lean`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Finset Set Filter Topology FormalResearch.JacobiEigenvectors.Setting
  FormalResearch.JacobiEigenvectors.Charts FormalResearch.JacobiEigenvectors.Engine

variable {Par : Type*} [TopologicalSpace Par]

/-! ### Explicit `T`-amplitude and exact Langer cancellation -/

/-- The row amplitude after exact Langer cancellation: `π^{1/4} √(2 / π) (2 h)^{1/4} T^{-1/4}`. -/
def ampT (h T : ℝ) : ℝ :=
  Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) * (2 * h) ^ (1 / 4 : ℝ) * (T ^ (1 / 4 : ℝ))⁻¹

lemma ampT_pos {h T : ℝ} (hh : 0 < h) (hT : 0 < T) : 0 < ampT h T := by
  unfold ampT; positivity

/-- Exact Langer cancellation: `g₀ * ampRow 1 k (Y / (2 √u)) = ampT h T` when
`g₀ = √(1 / √(T / (4 u - Y²)))` and `u = (k + 1/2) h`. -/
lemma ampT_eq_mul_ampRow {h u Y T : ℝ} {k : ℤ}
    (hh : 0 < h) (hu : 0 < u) (hT : 0 < T) (h4Y : 0 < 4 * u - Y ^ 2)
    (huk : u = ((k : ℝ) + 1 / 2) * h) :
    Real.sqrt (1 / Real.sqrt (T / (4 * u - Y ^ 2))) * ampRow 1 k (Y / (2 * Real.sqrt u)) = ampT h T := by
  have hk_pos : 0 < 2 * (k : ℝ) + 1 := by
    have : 2 * u = (2 * (k : ℝ) + 1) * h := by rw [huk]; ring
    nlinarith
  have h1t : 1 - (Y / (2 * Real.sqrt u)) ^ 2 = (4 * u - Y ^ 2) / (4 * u) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hu.le]
    field_simp
    ring
  have hprod : (2 * (k : ℝ) + 1) * ((4 * u - Y ^ 2) / (4 * u)) = (4 * u - Y ^ 2) / (2 * h) := by
    have : 2 * (k : ℝ) + 1 = 2 * u / h := by rw [huk]; field_simp
    rw [this]; field_simp; ring
  have hg0 : Real.sqrt (1 / Real.sqrt (T / (4 * u - Y ^ 2))) =
      (4 * u - Y ^ 2) ^ (1 / 4 : ℝ) * (T ^ (1 / 4 : ℝ))⁻¹ := by
    rw [one_div, Real.sqrt_inv, Real.sqrt_div hT.le, Real.sqrt_div (Real.sqrt_nonneg _), inv_div,
      div_eq_mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul h4Y.le, ← Real.rpow_mul hT.le]
    norm_num
  have hrow : (2 * (k : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * (((4 * u - Y ^ 2) / (4 * u)) ^ (1 / 4 : ℝ))⁻¹ =
      (2 * h) ^ (1 / 4 : ℝ) * ((4 * u - Y ^ 2) ^ (1 / 4 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hk_pos.le, ← mul_inv, ← Real.mul_rpow hk_pos.le (div_pos h4Y (by positivity)).le,
      hprod, Real.div_rpow h4Y.le (by positivity), inv_div, div_eq_mul_inv]
  unfold ampRow ampT
  rw [one_mul, h1t, hg0]
  have h4Y_ne : (4 * u - Y ^ 2) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h4Y _).ne'
  calc (4 * u - Y ^ 2) ^ (1 / 4 : ℝ) * (T ^ (1 / 4 : ℝ))⁻¹ *
        (Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) * (2 * (k : ℝ) + 1) ^ (-(1 / 4 : ℝ)) *
          (((4 * u - Y ^ 2) / (4 * u)) ^ (1 / 4 : ℝ))⁻¹)
      = (4 * u - Y ^ 2) ^ (1 / 4 : ℝ) * (T ^ (1 / 4 : ℝ))⁻¹ *
          (Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
            ((2 * (k : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * (((4 * u - Y ^ 2) / (4 * u)) ^ (1 / 4 : ℝ))⁻¹)) := by ring
    _ = (4 * u - Y ^ 2) ^ (1 / 4 : ℝ) * (T ^ (1 / 4 : ℝ))⁻¹ *
          (Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
            ((2 * h) ^ (1 / 4 : ℝ) * ((4 * u - Y ^ 2) ^ (1 / 4 : ℝ))⁻¹)) := by rw [hrow]
    _ = Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) * (2 * h) ^ (1 / 4 : ℝ) * (T ^ (1 / 4 : ℝ))⁻¹ := by
          field_simp [h4Y_ne]

/-- Exact prefactor identity: `√E₀ * ampT h T ^ 2 * (√T / (2 √E₀)) = √(2 / π) * √h`. -/
lemma ampT_sq_mul_sin {h E T : ℝ} (hh : 0 < h) (hE : 0 < E) (hT : 0 < T) :
    Real.sqrt E * (ampT h T * ampT h T) * (Real.sqrt T / (2 * Real.sqrt E)) =
      Real.sqrt (2 / Real.pi) * Real.sqrt h := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqE : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
  have hpi4 : Real.pi ^ (1 / 4 : ℝ) * Real.pi ^ (1 / 4 : ℝ) = Real.sqrt Real.pi := by
    rw [← Real.rpow_add hpi, Real.sqrt_eq_rpow]; norm_num
  have h2h4 : (2 * h) ^ (1 / 4 : ℝ) * (2 * h) ^ (1 / 4 : ℝ) = Real.sqrt (2 * h) := by
    rw [← Real.rpow_add (by positivity : 0 < 2 * h), Real.sqrt_eq_rpow]; norm_num
  have hT4 : (T ^ (1 / 4 : ℝ))⁻¹ * (T ^ (1 / 4 : ℝ))⁻¹ = (Real.sqrt T)⁻¹ := by
    rw [← mul_inv, ← Real.rpow_add hT, Real.sqrt_eq_rpow]; norm_num
  have hamp2 : ampT h T * ampT h T =
      Real.sqrt Real.pi * (2 / Real.pi) * Real.sqrt (2 * h) * (Real.sqrt T)⁻¹ := by
    unfold ampT
    calc (Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) * (2 * h) ^ (1 / 4 : ℝ) * (T ^ (1 / 4 : ℝ))⁻¹) *
          (Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) * (2 * h) ^ (1 / 4 : ℝ) * (T ^ (1 / 4 : ℝ))⁻¹)
        = (Real.pi ^ (1 / 4 : ℝ) * Real.pi ^ (1 / 4 : ℝ)) *
          (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
          ((2 * h) ^ (1 / 4 : ℝ) * (2 * h) ^ (1 / 4 : ℝ)) *
          ((T ^ (1 / 4 : ℝ))⁻¹ * (T ^ (1 / 4 : ℝ))⁻¹) := by ring
      _ = Real.sqrt Real.pi * (2 / Real.pi) * Real.sqrt (2 * h) * (Real.sqrt T)⁻¹ := by
          rw [hpi4, Real.mul_self_sqrt (by positivity), h2h4, hT4]
  rw [hamp2]
  have hsqT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hsq2 : Real.sqrt (2 * h) = Real.sqrt 2 * Real.sqrt h := Real.sqrt_mul (by norm_num) h
  have hsq2pi : Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi := Real.sqrt_div (by norm_num) Real.pi
  rw [hsq2, hsq2pi]
  have hpi_eq : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi := (Real.mul_self_sqrt hpi.le).symm
  field_simp [hsqE, hsqT, hsqpi]
  exact Real.sq_sqrt hpi.le

/-- One-step relative bound on `ampT`: if `cT ≤ T1, T2` and `|T2 - T1| ≤ LT * h`, then
`|ampT h T2 - ampT h T1| ≤ (LT / cT) * h * ampT h T1`. -/
lemma ampT_step_bound {h T1 T2 cT LT : ℝ} (hh : 0 < h) (hcT : 0 < cT) (_hLT : 0 ≤ LT)
    (h1 : cT ≤ T1) (h2 : cT ≤ T2) (hd : |T2 - T1| ≤ LT * h) :
    |ampT h T2 - ampT h T1| ≤ (LT / cT) * h * ampT h T1 := by
  have hT1 : 0 < T1 := lt_of_lt_of_le hcT h1
  have hT2 : 0 < T2 := lt_of_lt_of_le hcT h2
  set C := Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) * (2 * h) ^ (1 / 4 : ℝ)
  have hC : 0 < C := by positivity
  set a := T1 ^ (1 / 4 : ℝ)
  set b := T2 ^ (1 / 4 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hT1 _
  have hb : 0 < b := Real.rpow_pos_of_pos hT2 _
  have ha4 : a ^ 4 = T1 := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hT1.le]; norm_num
  have hb4 : b ^ 4 = T2 := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hT2.le]; norm_num
  have hfac : |a - b| * (a + b) * (a ^ 2 + b ^ 2) = |T1 - T2| := by
    have h1' : (a - b) * (a + b) * (a ^ 2 + b ^ 2) = a ^ 4 - b ^ 4 := by ring
    rw [← ha4, ← hb4, ← h1', abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a + b),
      abs_of_pos (by positivity : 0 < a ^ 2 + b ^ 2)]
  have hinv : |b⁻¹ - a⁻¹| ≤ (|T2 - T1| / cT) * a⁻¹ := by
    rw [show b⁻¹ - a⁻¹ = (a - b) / (b * a) by field_simp [ha.ne', hb.ne'], abs_div,
      abs_of_pos (mul_pos hb ha)]
    rw [div_le_iff₀ (mul_pos hb ha)]
    have h8 : |a - b| * cT ≤ |T2 - T1| * b := by
      have hden2 : b ^ 3 ≤ (a + b) * (a ^ 2 + b ^ 2) := by
        nlinarith only [ha, hb, sq_nonneg a, sq_nonneg b]
      have h9 : |a - b| * b ^ 3 ≤ |T2 - T1| := by
        calc |a - b| * b ^ 3 ≤ |a - b| * ((a + b) * (a ^ 2 + b ^ 2)) :=
              mul_le_mul_of_nonneg_left hden2 (abs_nonneg _)
          _ = |a - b| * (a + b) * (a ^ 2 + b ^ 2) := by ring
          _ = |T1 - T2| := hfac
          _ = |T2 - T1| := abs_sub_comm _ _
      have h10 : |a - b| * b ^ 4 ≤ |T2 - T1| * b := by
        calc |a - b| * b ^ 4 = |a - b| * b ^ 3 * b := by ring
          _ ≤ |T2 - T1| * b := mul_le_mul_of_nonneg_right h9 hb.le
      rw [hb4] at h10
      exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans h10
    calc |a - b| ≤ |T2 - T1| / cT * b := by rw [div_mul_eq_mul_div, le_div_iff₀ hcT]; exact h8
      _ = |T2 - T1| / cT * a⁻¹ * (b * a) := by field_simp [ha.ne']
  calc |ampT h T2 - ampT h T1| = |C * (b⁻¹ - a⁻¹)| := by unfold ampT; congr 1; ring
    _ = C * |b⁻¹ - a⁻¹| := by rw [abs_mul, abs_of_pos hC]
    _ ≤ C * ((|T2 - T1| / cT) * a⁻¹) := mul_le_mul_of_nonneg_left hinv hC.le
    _ ≤ C * ((LT * h / cT) * a⁻¹) := by
        gcongr
    _ = (LT / cT) * h * ampT h T1 := by unfold ampT; ring

/-! ### Phase asymptotic for `weberChain` on `[c', c + σ/2]` -/

/-- On `[c' - min (c'/2) (σ/2), c + σ/2]`, `weberChain` with `bulkWeberYExt` and `bulkG0` satisfies
`|psiHat k - ampT h (T(u_k)) * cos(Θ_L(u_k)/h - π/4)| ≤ C * h * ampT h (T(u_k))`. -/
theorem weberChain_psiHat_phase_T {F : SymbolFamily Par} {P : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact P) (hhyp : HypOn F P) (hreg : PrincipalReg F P 5)
    (hband : ∀ μ ∈ P, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ P, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) :
    ∃ C h0 : ℝ, 0 ≤ C ∧ 0 < h0 ∧ ∀ μ ∈ P, ∀ X ∈ Icc Jlo Jhi, ∀ N : ℕ, F.step N ≤ h0 →
      ∀ k : ℤ, 0 ≤ k → c' - min (c' / 2) (σ / 2) ≤ uNode (F.step N) k → uNode (F.step N) k ≤ c + σ / 2 →
        0 < Tfun F.L (F.G 0 μ) (F.B 0 μ) X (uNode (F.step N) k) ∧
        |(weberChain F c (bulkWeberYExt F μ X) (bulkG0 F μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N).psiHat
            (F.step N) 1 k
          - ampT (F.step N) (Tfun F.L (F.G 0 μ) (F.B 0 μ) X (uNode (F.step N) k)) *
              Real.cos (thetaL F.L (F.G 0 μ) (F.B 0 μ) X (uNode (F.step N) k) / F.step N - Real.pi / 4)|
          ≤ C * F.step N * ampT (F.step N) (Tfun F.L (F.G 0 μ) (F.B 0 μ) X (uNode (F.step N) k)) := by
  obtain ⟨hc'0, hc'c, hσ0, hcσL⟩ := hgeom
  have hreg4 : PrincipalReg F P 4 := principalReg_mono hreg (by norm_num)
  have hreg2 : PrincipalReg F P 2 := principalReg_mono hreg (by norm_num)
  obtain ⟨cH, CY, M_Y, M_ext, hcH, _, _, hturn, hHz, _, hmO, _, _, hYcd, _, _, _⟩ :=
    exists_bulk_weber_coord_C4 hK hhyp hreg hband ⟨hc'0, hc'c, hσ0, hcσL⟩ hoverlap
  set c'_lo : ℝ := c' - min (c' / 2) (σ / 2)
  have hc'_lo_pos : 0 < c'_lo := by
    have : min (c' / 2) (σ / 2) ≤ c' / 2 := min_le_left _ _
    dsimp only [c'_lo]; linarith
  have hc_σ_pos : 0 < c + σ := by linarith
  set δ : ℝ := (σ / 2) * cH / (4 * (c + σ))
  have hδpos : 0 < δ := by positivity
  set ε0 : ℝ := min (δ / 2) (1 / 2)
  have hε0pos : 0 < ε0 := lt_min (by positivity) (by norm_num)
  have hε0lt : ε0 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨Cpr, μ0, hPR⟩ := pc_phase_osc_gExp ε0 hε0pos hε0lt
  set Cpr' : ℝ := max Cpr 0
  have hCpr' : 0 ≤ Cpr' := le_max_right _ _
  set μ1 : ℝ := max μ0 1
  have hμ1 : 0 < μ1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨Cpr' / (2 * c'_lo), 2 * c'_lo / μ1 ^ 2, by positivity, by positivity, ?_⟩
  intro μ hμ X hX N hstep k hk0 huk1 huk2
  have hhpos : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  set h := F.step N
  set u := uNode h k
  have hu_pos : 0 < u := lt_of_lt_of_le hc'_lo_pos huk1
  have hu_mem : u ∈ Icc 0 (c + σ) := ⟨hu_pos.le, by linarith⟩
  have hp_um := bulk_uMinus_props hhyp hreg2 hband ⟨hc'0, hc'c, hσ0, hcσL⟩ hoverlap hμ hX
  have hmin_le : min (c' / 2) (σ / 2) ≤ σ / 2 := min_le_right _ _
  have hu_gt_um : F.uMinus μ X < u := by linarith [(hoverlap μ hμ X hX).1, hmin_le]
  have hu_lt_up : u < F.uPlus μ X := by linarith [(hoverlap μ hμ X hX).2]
  have hT_pos : 0 < Tfun F.L (F.G 0 μ) (F.B 0 μ) X u :=
    hp_um.2.2.2.2.1 u ⟨hu_gt_um, by linarith⟩
  refine ⟨hT_pos, ?_⟩
  -- `Y_ext u = bulkWeberY u`
  have hYe : bulkWeberYExt F μ X u = bulkWeberY F μ X u := bulkWeberYExt_eq F μ X hu_pos.le
  set Y := bulkWeberY F μ X u
  -- `4 u - Y² ≥ (σ / 2) * cH`
  have h4Y_eq : 4 * u - Y ^ 2 = (u - F.uMinus μ X) * bulkWeberHz F μ X u := hturn μ hμ X hX u hu_mem
  have hHz_ge : cH ≤ bulkWeberHz F μ X u := hHz μ hμ X hX u hu_mem
  have h4Y_lb : (σ / 2) * cH ≤ 4 * u - Y ^ 2 := by
    rw [h4Y_eq]
    exact mul_le_mul (by linarith [(hoverlap μ hμ X hX).1, hmin_le]) hHz_ge hcH.le (by linarith)
  have h4Y_pos : 0 < 4 * u - Y ^ 2 := lt_of_lt_of_le (by positivity) h4Y_lb
  -- Use `T_end = c + σ / 2` so `bulkWeberYExt` is `C^1` on an open neighbourhood of `[0, c + σ/2]`
  have hV0_eq : bulkV0 F μ X u = Real.sqrt (Tfun F.L (F.G 0 μ) (F.B 0 μ) X u / (4 * u - Y ^ 2)) := by
    have hcd_ext : ContDiffOn ℝ 4 (bulkWeberYExt F μ X) (Icc (-((c + σ) / 16)) (c + σ)) :=
      (hestenes4_contDiffOn (by linarith : 0 < c + σ) (hYcd μ hμ X hX)).1
    have hYb1 : ∀ v ∈ Icc 0 (c + σ / 2), ContDiffAt ℝ 1 (bulkWeberYExt F μ X) v := fun v hv =>
      (hcd_ext.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).contDiffAt
        (Icc_mem_nhds (by linarith [hv.1]) (by linarith [hv.2]))
    have hEq1 : EqOn (bulkWeberYExt F μ X) (bulkWeberY F μ X) (Icc 0 (c + σ / 2)) :=
      fun v hv => bulkWeberYExt_eq F μ X hv.1
    have hpp1 : ∀ v ∈ Icc 0 (c + σ / 2), (fun s (_ : ℝ) => bulkP0Ext F μ s) v 0 = Real.sqrt ((F.L - v) * F.G 0 μ v) :=
      fun v hv => bulkP0Ext_eq F μ hv.1
    have h := bulkWeber_V0_eq_sqrt hK hhyp hreg4 hband ⟨hc'0, hc'c, hσ0, hcσL⟩ hoverlap
      (T := c + σ / 2) (by linarith) (by linarith) hμ hX hYb1 hEq1 (pp := fun s (_ : ℝ) => bulkP0Ext F μ s) hpp1 u ⟨hu_pos.le, huk2⟩ hu_gt_um.ne'
    simpa only [bulkV0, hYe] using h
  -- Evaluate `psiHat` on `weberChain`
  have hpsi : (weberChain F c (bulkWeberYExt F μ X) (bulkG0 F μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N).psiHat h 1 k
      = bulkG0 F μ X u * ut pcU (-((k : ℝ) + 1 / 2)) (Y / Real.sqrt h) := by
    rw [psiHat_one_eq]
    change dot (vrow (fun u _ => bulkG0 F μ X u) (fun _ _ => 0) u h)
      (wWeb (bulkWeberYExt F μ X) 0 u h) = _
    simp only [dot, vrow, wWeb, not_le.mpr hhpos, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, hYe]
    have hu_div : u / h = (k : ℝ) + 1 / 2 := by
      dsimp only [u, uNode]; exact mul_div_cancel_right₀ _ hhpos.ne'
    rw [hu_div]; ring
  rw [hpsi]
  -- Apply `pc_phase_osc_gExp` at `t = Y / (2 √u)`, `μv = √(2k + 1)`
  obtain ⟨kn, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  set t := Y / (2 * Real.sqrt u)
  have ht2 : t ^ 2 ≤ 1 - δ := by
    have hsq : t ^ 2 = Y ^ 2 / (4 * u) := by dsimp only [t]; rw [div_pow, mul_pow, Real.sq_sqrt hu_pos.le]; ring
    rw [hsq]
    have h1 : Y ^ 2 / (4 * u) ≤ (4 * u - (σ / 2) * cH) / (4 * u) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (4 * u - (σ / 2) * cH) / (4 * u) = 1 - (σ / 2) * cH / (4 * u) := by field_simp
    have h3 : δ ≤ (σ / 2) * cH / (4 * u) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  have htabs : |t| ≤ 1 - ε0 := by
    refine abs_le_of_sq_le_sq ?_ (by linarith only [hε0lt])
    have : ε0 ≤ δ / 2 := min_le_left _ _
    nlinarith only [ht2, this, sq_nonneg ε0]
  set μv : ℝ := Real.sqrt (2 * (kn : ℝ) + 1)
  have hμv2 : μv ^ 2 = 2 * (kn : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hμv_pos : 0 < μv := Real.sqrt_pos.mpr (by positivity)
  have hu_eq : u = ((kn : ℝ) + 1 / 2) * h := rfl
  have hμh : μv ^ 2 * h = 2 * u := by rw [hμv2, hu_eq]; ring
  have hμge : μ0 ≤ μv := by
    have h1 : μ1 ^ 2 * h ≤ 2 * c'_lo := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < μ1 ^ 2)).mp hstep
      linarith
    have h2 : μ1 ^ 2 ≤ μv ^ 2 := le_of_mul_le_mul_right (by linarith [hμh, huk1]) hhpos
    have h3 : μ1 ≤ μv := (pow_le_pow_iff_left₀ hμ1.le hμv_pos.le (by norm_num)).mp h2
    exact (le_max_left μ0 1).trans h3
  have hpr := hPR μv hμge ⟨kn, hμv2⟩ t htabs
  have ha_eq : -(μv ^ 2) / 2 = -(((kn : ℤ) : ℝ) + 1 / 2) := by rw [hμv2]; push_cast; ring
  have hZ_eq : μv * t * Real.sqrt 2 = Y / Real.sqrt h := by
    have hsq : μv * Real.sqrt 2 * Real.sqrt h = 2 * Real.sqrt u := by
      have : (μv * Real.sqrt 2 * Real.sqrt h) ^ 2 = (2 * Real.sqrt u) ^ 2 := by
        rw [mul_pow, mul_pow, hμv2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hhpos.le,
          mul_pow, Real.sq_sqrt hu_pos.le, hu_eq]; ring
      exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp this
    dsimp only [t]
    rw [← hsq]; field_simp [hhpos.ne', hμv_pos.ne']
  -- Phase identity from `hmO`
  have hph_eq : μv ^ 2 * ((Real.arccos t - t * Real.sqrt (1 - t ^ 2)) / 2) - Real.pi / 4 =
      thetaL F.L (F.G 0 μ) (F.B 0 μ) X u / h - Real.pi / 4 := by
    have hmo := hmO μ hμ X hX u ⟨hu_gt_um.le, by linarith⟩
    have ht1 : -1 ≤ t ∧ t ≤ 1 := abs_le.mp (by linarith [htabs, hε0pos])
    have hint := integral_sqrt_sub_sq hu_pos ht1.1 ht1.2
    have h2ut : 2 * Real.sqrt u * t = Y := by
      dsimp only [t]; field_simp [(by positivity : 2 * Real.sqrt u ≠ 0)]
    rw [h2ut, hmo] at hint
    have : μv ^ 2 = 2 * u / h := by rw [← hμh]; field_simp [hhpos.ne']
    rw [this, hint]; ring
  rw [ha_eq, hZ_eq, hph_eq] at hpr
  -- Multiply by `bulkG0 * kappaBal` and simplify via `kappa_gExp` and `ampT_eq_mul_ampRow`
  have hg0_eq : bulkG0 F μ X u = Real.sqrt (1 / Real.sqrt (Tfun F.L (F.G 0 μ) (F.B 0 μ) X u / (4 * u - Y ^ 2))) := by
    rw [bulkG0, hV0_eq]
  have hg0_pos : 0 < bulkG0 F μ X u := by
    rw [hg0_eq]; positivity
  have hkap_pos : 0 < kappaBal (-(((kn : ℤ) : ℝ) + 1 / 2)) := kappaBal_pos _
  have hkg : kappaBal (-(((kn : ℤ) : ℝ) + 1 / 2)) * (2 * gExp μv / (1 - t ^ 2) ^ (1 / 4 : ℝ)) =
      ampRow 1 (kn : ℤ) t := by
    have h1 := kappa_gExp hμv2
    unfold ampRow
    have h1t_pos : 0 < (1 - t ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith only [ht2, hδpos]) _
    rw [Int.cast_natCast, ← mul_div_assoc, h1, div_eq_mul_inv]; ring
  have hamp_eq : bulkG0 F μ X u * ampRow 1 (kn : ℤ) t = ampT h (Tfun F.L (F.G 0 μ) (F.B 0 μ) X u) := by
    rw [hg0_eq]; exact ampT_eq_mul_ampRow hhpos hu_pos hT_pos h4Y_pos (by push_cast; exact hu_eq)
  have hut : ut pcU (-(((kn : ℤ) : ℝ) + 1 / 2)) (Y / Real.sqrt h) =
      kappaBal (-(((kn : ℤ) : ℝ) + 1 / 2)) * pcU (-(((kn : ℤ) : ℝ) + 1 / 2)) (Y / Real.sqrt h) := rfl
  rw [hut]
  have hμi : μv⁻¹ ^ 2 = h / (2 * u) := by rw [inv_pow, ← hμh]; field_simp [hhpos.ne', hu_pos.ne']
  have hμi_le : μv⁻¹ ^ 2 ≤ h / (2 * c'_lo) := by
    rw [hμi]; exact div_le_div_of_nonneg_left hhpos.le (by positivity) (by linarith)
  calc |bulkG0 F μ X u * (kappaBal (-(((kn : ℤ) : ℝ) + 1 / 2)) * pcU (-(((kn : ℤ) : ℝ) + 1 / 2)) (Y / Real.sqrt h)) -
          ampT h (Tfun F.L (F.G 0 μ) (F.B 0 μ) X u) * Real.cos (thetaL F.L (F.G 0 μ) (F.B 0 μ) X u / h - Real.pi / 4)|
      = bulkG0 F μ X u * kappaBal (-(((kn : ℤ) : ℝ) + 1 / 2)) *
          |pcU (-(((kn : ℤ) : ℝ) + 1 / 2)) (Y / Real.sqrt h) -
            2 * gExp μv / (1 - t ^ 2) ^ (1 / 4 : ℝ) *
              Real.cos (thetaL F.L (F.G 0 μ) (F.B 0 μ) X u / h - Real.pi / 4)| := by
        rw [← hamp_eq, ← hkg]
        have : bulkG0 F μ X u * (kappaBal (-(((kn : ℤ) : ℝ) + 1 / 2)) * pcU (-(((kn : ℤ) : ℝ) + 1 / 2)) (Y / Real.sqrt h)) -
            bulkG0 F μ X u * (kappaBal (-(((kn : ℤ) : ℝ) + 1 / 2)) * (2 * gExp μv / (1 - t ^ 2) ^ (1 / 4 : ℝ))) *
              Real.cos (thetaL F.L (F.G 0 μ) (F.B 0 μ) X u / h - Real.pi / 4) =
          bulkG0 F μ X u * kappaBal (-(((kn : ℤ) : ℝ) + 1 / 2)) *
            (pcU (-(((kn : ℤ) : ℝ) + 1 / 2)) (Y / Real.sqrt h) -
              2 * gExp μv / (1 - t ^ 2) ^ (1 / 4 : ℝ) *
                Real.cos (thetaL F.L (F.G 0 μ) (F.B 0 μ) X u / h - Real.pi / 4)) := by ring
        rw [this, abs_mul, abs_of_pos (mul_pos hg0_pos hkap_pos)]
    _ ≤ bulkG0 F μ X u * kappaBal (-(((kn : ℤ) : ℝ) + 1 / 2)) *
          (Cpr * μv⁻¹ ^ 2 * (2 * gExp μv / (1 - t ^ 2) ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpr (mul_pos hg0_pos hkap_pos).le
    _ = Cpr * μv⁻¹ ^ 2 * (bulkG0 F μ X u * (kappaBal (-(((kn : ℤ) : ℝ) + 1 / 2)) * (2 * gExp μv / (1 - t ^ 2) ^ (1 / 4 : ℝ)))) := by
        ring
    _ = Cpr * μv⁻¹ ^ 2 * ampT h (Tfun F.L (F.G 0 μ) (F.B 0 μ) X u) := by rw [hkg, hamp_eq]
    _ ≤ Cpr' * (h / (2 * c'_lo)) * ampT h (Tfun F.L (F.G 0 μ) (F.B 0 μ) X u) := by
        have hamp_p := (ampT_pos hhpos hT_pos).le
        have h1 : Cpr * μv⁻¹ ^ 2 ≤ Cpr' * (h / (2 * c'_lo)) := by
          calc Cpr * μv⁻¹ ^ 2 ≤ Cpr' * μv⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
            _ ≤ Cpr' * (h / (2 * c'_lo)) := mul_le_mul_of_nonneg_left hμi_le hCpr'
        exact mul_le_mul_of_nonneg_right h1 hamp_p
    _ = Cpr' / (2 * c'_lo) * h * ampT h (Tfun F.L (F.G 0 μ) (F.B 0 μ) X u) := by ring

end FormalResearch.JacobiEigenvectors.TheoremA

end
