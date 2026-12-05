module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL7Chart
public import FormalResearch.ModularBootstrap.Spin.SpinZTipSlit
public import FormalResearch.ModularBootstrap.Spin.SpinZTipUnif
public import FormalResearch.ModularBootstrap.Spin.SpinZTipPoisson
public import FormalResearch.ModularBootstrap.Spin.SpinZEqK13
public import FormalResearch.ModularBootstrap.Spin.SpinZNearTipSlit

/-!
# SPIN-Z Part L (L9, parts (1)–(2)): Airy potential `eq:L34` and multiplier jet `eq:L37`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.7 (`spinnotes:L7`),
parts (1) and (2):
* Part (1) (`eq:L34`): at critical slope `κ = κ_*`, with the harmonic-subtracted edge and slit
  majorants `E, S` of Lemma K.4(1) (`SpinZEnclosures` + `SpinZK29` + `SpinZNearTipSlit`), the
  Airy-scale potential
  `V_j(ũ) = a (12 U_orig(b_j(ũ)) + P[E](ζ_j) + P[S](ζ_j) + 12 Re L_{Δ_j}(b_j(ũ)))` satisfies
  `V_j(ũ) ≤ -(4/3) Re((√ũ)³) - 40 a Δ_j² Re ζ_j + O(a^{-1/3} (log a)^{4/3})` uniformly for
  `j ≤ J_2` and `|ũ| ≤ K_2 (log a)^{2/3}` off the slit (hence up to both slit faces).
* Part (2) (`eq:L37`): unconditionally (without `SpinZEnclosures`), for `qt = q / q_0` with
  `|qt| ≤ 6`, the normalized forward multiplier exponent satisfies
  `a Δ_j (P_4(q_0 qt; ζ) - h_4(ζ)) = -λ_j ũ (qt - 1) + R_j(qt; ũ)` with
  `|R_j| ≤ C a^{-1/3} (λ_j² |ũ| + λ_j |ũ|^{3/2})` on the complex disc `|ũ| ≤ min(a^{2/3}, ρ₀ a^{2/3})`
  (covering both the real band `-L_n ≤ ũ ≤ 0` on both slit faces `±i v` and the complex discs of
  L.7(5)). On the real band `-L_n ≤ ũ ≤ 0` (`L_n = a^{1/6}`) for `j ≤ J_2`, `|R_j| = O(a^{-1/13})`,
  and the normalized Taylor coefficients `q_0^m e^{-a Δ_j h_4} m_m` are the exact convolution of
  the Poisson coefficients `p_k(λ_j |ũ|) = e^{-λ_j |ũ|} (λ_j |ũ|)^k / k!` with the Taylor
  coefficients of `exp(R_j)`.
* Cauchy coefficient bounds for downstream L.7(3)–(5): radius `|q| = 3/2` for both forward and
  inverse normalized coefficients (`spinnotes:L7`(2) proof end), radius `|qt| = 6` for `exp(R_j) - 1`
  (`spinnotes:L7`(3)), and radius `|q| = 6 q_0` with the exact constant `8` (`spinnotes:L7`(4)).
-/

@[expose] public section

open Real Complex Filter Topology Set Metric MeasureTheory Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Definitions (`eq:L34`, `eq:L37`, Poisson weights) -/

/-- Airy-scale potential `V_j(ũ)` of Lemma L.7(1):
`V_j(ũ) = a (12 U_orig(b_j(ũ)) + P[E](ζ_j) + P[S](ζ_j) + 12 Re L_{Δ_j}(b_j(ũ)))`. -/
noncomputable def airyPotV (a Δ : ℝ) (E S : ℝ → ℝ) (u : ℂ) : ℝ :=
  a * (12 * uOrig (btOf kappaStar Δ) Δ (airyB a Δ u) +
    (∫ s in Ioo (0 : ℝ) 1, E s * foldedEdgeKernel (airyZeta a Δ u) s) +
    (∫ v in Ioo (0 : ℝ) 1, S v * foldedSlitKernel (airyZeta a Δ u) v) +
    12 * (spinLC Δ (airyB a Δ u)).re)

/-- Multiplier remainder `R_j(qt; ũ) = a Δ_j (P_4(q_0 qt; ζ) - h_4(ζ)) + λ_j ũ (qt - 1)`
of `eq:L37` (`spinnotes:L7`(2)), with `Δ_j = j / (2 a)`. -/
noncomputable def airyRem (a : ℝ) (j : ℕ) (ζ u qt : ℂ) : ℂ :=
  ((a * ((j : ℝ) / (2 * a)) : ℝ) : ℂ) * ((p4DataHat ζ).P ((q0 : ℂ) * qt) - (p4DataHat ζ).h) -
    (-((airyLambda a j : ℝ) : ℂ) * u * (qt - 1))

/-- Poisson weight `p_m(λ) = e^{-λ} λ^m / m!` (`spinnotes:L7`(2)). -/
noncomputable def poissonCoeff (lam : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ m / (m.factorial : ℝ)

/-! ### Combined critical-slit witnesses at `κ = κ_*` (`spinnotes:K4`(1) + `eq:L-local-slit`) -/

/-- Packaged boundary-majorant witnesses `(E, S)` at critical slope `κ = κ_*` supplying all
inputs of `tip_poisson_expansion` (`eq:L30`) and Lemma L.7(1) (`eq:L34`): integrability, near-tip
quadratic slit cap `|S(v)| ≤ C_cap Δ² v²`, `‖E‖₁ ≤ 3 π Δ`, `∫ |S|/v² ≤ 5.47 π Δ²`, and the
effective tip slope `12 C_1^eff ≤ -40 Δ²` (covering both `Δ = 0` and `0 < Δ ≤ 1/20000`). -/
structure CriticalSlitWitness (Δ v₁ Ccap : ℝ) (E S : ℝ → ℝ) : Prop where
  intE : IntegrableOn E (Ioo 0 1)
  intS : IntegrableOn (fun v => S v / v ^ 2) (Ioo 0 1)
  S_tip_cap : ∀ v ∈ Ioc (0 : ℝ) v₁, |S v| ≤ Ccap * Δ ^ 2 * v ^ 2
  norm1_E_le : ∫ s in Ioo (0 : ℝ) 1, |E s| ≤ 3 * π * Δ
  intS_le : ∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2 ≤ 547 / 100 * π * Δ ^ 2
  slope_le : szF12 kappaStar Δ + 2 / π * (∫ s in Ioo (0 : ℝ) 1, E s) +
      2 / π * (∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2) ≤ -40 * Δ ^ 2

/-- The near-tip slit clamp, in the exact form of `SpinZNearTipSlit.slit_clamp` (proved:
`slitNearTipCapHyp_holds`). -/
def SlitNearTipCapHyp : Prop :=
  ∃ v₁ C : ℝ, 0 < v₁ ∧ v₁ ≤ 1 / 2 ∧ 0 ≤ C ∧
    ∀ (κ Δ : ℝ) (Tm : ℝ → ℝ), κ ≤ kappaStar → 0 < Δ → Δ ≤ 1 →
      IsSlitMajTrial (p4Fam Δ) κ Δ Tm → IntervalIntegrable (fun v => Tm v / v ^ 2) volume 0 1 →
      ∃ Tm' : ℝ → ℝ, IsSlitMajTrial (p4Fam Δ) κ Δ Tm' ∧
        IntervalIntegrable (fun v => Tm' v / v ^ 2) volume 0 1 ∧
        (∀ v, Tm' v ≤ Tm v) ∧
        (∀ v : ℝ, 0 < v → v ≤ v₁ → Tm' v ≤ C * Δ ^ 2 * v ^ 2) ∧
        ∫ v in (0 : ℝ)..1, Tm' v / v ^ 2 ≤ ∫ v in (0 : ℝ)..1, Tm v / v ^ 2

/-- The near-tip slit clamp holds (`SpinZNearTipSlit.slit_clamp`). -/
theorem slitNearTipCapHyp_holds : SlitNearTipCapHyp := slit_clamp

/-- **Combined critical-slit witnesses at `κ = κ_*`** (`spinnotes:K4`(1), `spinnotes:L7`(1)):
uniform `v₁ ∈ (0, 1/2]` and `C_cap ≥ 0` such that every `0 ≤ Δ ≤ 1/20000` admits `(E, S)`
satisfying `CriticalSlitWitness Δ v₁ C_cap E S` (taking `hcap : SlitNearTipCapHyp`, which is
discharged verbatim by `SpinZNearTipSlit.slit_clamp`). -/
theorem critical_slit_witnesses (E_enc : SpinZEnclosures) (hcap : SlitNearTipCapHyp) :
    ∃ v₁ Ccap : ℝ, 0 < v₁ ∧ v₁ ≤ 1 / 2 ∧ 0 ≤ Ccap ∧
      ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 / 20000 →
        ∃ E S : ℝ → ℝ, CriticalSlitWitness Δ v₁ Ccap E S := by
  obtain ⟨v₁, Ccap, hv₁, hv₁h, hCcap, hcl⟩ := hcap
  refine ⟨v₁, Ccap, hv₁, hv₁h, hCcap, fun Δ hΔ0 hΔ1 => ?_⟩
  rcases hΔ0.eq_or_lt with rfl | hΔpos
  · refine ⟨0, 0, integrableOn_zero, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · intro v _; simp
    · simp
    · simp
    · simp [szF12_kappaStar_zero]
  · have hκ : kappaStar ∈ Icc (kappaStar - 1 / 10000) kappaStar := ⟨by linarith, le_rfl⟩
    obtain ⟨Em, hEm, hEi, hEb⟩ := E_enc.k1_edge kappaStar hκ Δ hΔpos (by linarith) hΔ1
    obtain ⟨Tm, hTm, hTi, hTb⟩ := E_enc.k1_slit kappaStar hκ Δ hΔpos (by linarith) hΔ1
    obtain ⟨S, hS_maj, hS_int_ii, _, hS_cap, hS_int_le⟩ :=
      hcl kappaStar Δ Tm le_rfl hΔpos (by linarith) hTm hTi
    have hS_nn : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ S v := fun v hv => (hS_maj v hv).1
    have hS_tip : ∀ v ∈ Ioc (0 : ℝ) v₁, |S v| ≤ Ccap * Δ ^ 2 * v ^ 2 := by
      intro v hv
      have hv1 : v < 1 := lt_of_le_of_lt hv.2 (by linarith)
      rw [abs_of_nonneg (hS_nn v ⟨hv.1, hv1⟩)]
      exact hS_cap v hv.1 hv.2
    have hS_int : IntegrableOn (fun v => S v / v ^ 2) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hS_int_ii
    have hS_eq_ii : ∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2 = ∫ v in (0 : ℝ)..1, S v / v ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hS_abs_le : ∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2 ≤ 547 / 100 * π * Δ ^ 2 := by
      have hcongr : ∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2 = ∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioo fun v hv => by rw [abs_of_nonneg (hS_nn v hv)]
      rw [hcongr, hS_eq_ii]
      have h1 : 2 / π * (∫ v in (0 : ℝ)..1, S v / v ^ 2) ≤ 1094 / 100 * Δ ^ 2 :=
        (mul_le_mul_of_nonneg_left hS_int_le (by positivity)).trans hTb
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ π / 2)
      have hpi : π ≠ 0 := Real.pi_pos.ne'
      have he : 2 / π * (∫ v in (0 : ℝ)..1, S v / v ^ 2) * (π / 2) =
          ∫ v in (0 : ℝ)..1, S v / v ^ 2 := by field_simp
      rw [he] at h2; linarith
    -- Edge excess `E s = max 0 (edgeG ...) - Δ * rStar (edgeU0 s)`
    let E : ℝ → ℝ := fun s =>
      max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) - Δ * rStar (edgeU0 s)
    have hEi_ioo : IntegrableOn (fun s => max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s))
        (Ioo 0 1) := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hEi
    have hr_ioo : IntegrableOn (fun s => Δ * rStar (edgeU0 s)) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
        (rStar_edgeU0_intervalIntegrable.const_mul Δ)
    have hE_int : IntegrableOn E (Ioo 0 1) := hEi_ioo.sub hr_ioo
    have hr_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ rStar (edgeU0 s) := by
      intro s hs
      unfold rStar
      have hu0 : 0 ≤ edgeU0 s := edgeU0_nonneg hs.1.le
      have hcosh : 0 < Real.cosh (π * edgeU0 s) := Real.cosh_pos _
      have hars : 0 ≤ Real.arsinh (Real.cosh (π * edgeU0 s)) := by
        rw [← Real.sinh_nonneg_iff, Real.sinh_arsinh]; exact hcosh.le
      positivity
    have hE_norm1 : ∫ s in Ioo (0 : ℝ) 1, |E s| ≤ 3 * π * Δ := by
      have hdom : ∫ s in Ioo (0 : ℝ) 1, |E s| ≤
          ∫ s in Ioo (0 : ℝ) 1,
            (max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) +
              Δ * rStar (edgeU0 s)) := by
        refine setIntegral_mono_on hE_int.abs (hEi_ioo.add hr_ioo) measurableSet_Ioo fun s hs => ?_
        have h1 : 0 ≤ max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) :=
          le_max_left _ _
        have h2 : 0 ≤ Δ * rStar (edgeU0 s) := mul_nonneg hΔpos.le (hr_nn s hs)
        dsimp only [E]
        rw [abs_le]; constructor <;> linarith
      rw [integral_add hEi_ioo hr_ioo] at hdom
      have hI1 : ∫ s in Ioo (0 : ℝ) 1,
            max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) ≤
          373 / 200 * π * Δ ^ 2 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
        have h1 := mul_le_mul_of_nonneg_right hEb (by positivity : 0 ≤ π / 2)
        have hpi : π ≠ 0 := Real.pi_pos.ne'
        have he : 2 / π * (∫ s in (0 : ℝ)..1,
              max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s)) * (π / 2) =
            ∫ s in (0 : ℝ)..1,
              max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) := by field_simp
        rw [he] at h1; linarith
      have hI2 : ∫ s in Ioo (0 : ℝ) 1, Δ * rStar (edgeU0 s) ≤ 5 / 2 * π * Δ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
        have hr := rStar_edgeU0_integral_eq Δ
        have hd0 : szD0 ≤ 5 := szD0_le_five
        have hpi : π ≠ 0 := Real.pi_pos.ne'
        have he : ∫ s in (0 : ℝ)..1, Δ * rStar (edgeU0 s) = π / 2 * (Δ * szD0) := by
          rw [← hr]; field_simp
        rw [he]
        have hpos : 0 ≤ π / 2 * Δ := by positivity
        have := mul_le_mul_of_nonneg_left hd0 hpos
        linarith
      have h3 : 373 / 200 * π * Δ ^ 2 ≤ 1 / 2 * π * Δ := by
        have hpos : 0 ≤ π * Δ := by positivity
        have hle : 373 / 200 * Δ ≤ 1 / 2 := by linarith
        have := mul_le_mul_of_nonneg_right hle hpos
        linarith
      linarith
    -- Effective tip slope `≤ -40 Δ²`
    have hslope : szF12 kappaStar Δ + 2 / π * (∫ s in Ioo (0 : ℝ) 1, E s) +
        2 / π * (∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2) ≤ -40 * Δ ^ 2 := by
      have hquad := szF12_k29 E_enc Δ ⟨hΔpos.le, by linarith⟩
      have hE_eq : ∫ s in Ioo (0 : ℝ) 1, E s =
          (∫ s in (0 : ℝ)..1, max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s)) -
            ∫ s in (0 : ℝ)..1, Δ * rStar (edgeU0 s) := by
        dsimp only [E]
        rw [integral_sub hEi_ioo hr_ioo,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hE_bud : 2 / π * (∫ s in Ioo (0 : ℝ) 1, E s) ≤ -Δ * szD0 + 373 / 100 * Δ ^ 2 := by
        rw [hE_eq, mul_sub, rStar_edgeU0_integral_eq Δ]; linarith
      have hS_bud : 2 / π * (∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2) ≤ 1094 / 100 * Δ ^ 2 := by
        rw [hS_eq_ii]
        exact (mul_le_mul_of_nonneg_left hS_int_le (by positivity)).trans hTb
      nlinarith [sq_nonneg Δ]
    refine ⟨E, S, hE_int, hS_int, hS_tip, hE_norm1, hS_abs_le, hslope⟩

/-! ### Lemma L.7(1): quantitative and asymptotic Airy potential bound (`eq:L34`) -/

/-- **Quantitative finite-`a` Airy potential bound (`spinnotes:L7`(1), `eq:L34`):**
given any `(v₁, C_cap)` with `0 < v₁ ≤ 1/2`, `0 ≤ C_cap`, there exist `δ₀, ρ₀, C_err > 0` such that
for all `a > 0`, `0 ≤ Δ ≤ δ₀`, any witnesses `(E, S)` satisfying `CriticalSlitWitness Δ v₁ C_cap E S`,
and every `u ∈ Complex.slitPlane` with `a^{-2/3} ‖u‖ ≤ ρ₀`:
`V_j(u) ≤ -(4/3) Re((√u)³) - 40 a Δ² Re ζ_j + C_err (a^{1/3} Δ² ‖u‖ + Δ ‖u‖^{3/2} + a^{-2/3} ‖u‖^{5/2})`. -/
theorem airyPotV_le_of_witness {v₁ Ccap : ℝ} (hv₁ : 0 < v₁) (hv₁h : v₁ ≤ 1 / 2) (hCcap : 0 ≤ Ccap) :
    ∃ δ₀ ρ₀ Cerr : ℝ, 0 < δ₀ ∧ 0 < ρ₀ ∧ 0 < Cerr ∧
      ∀ {a Δ : ℝ}, 0 < a → 0 ≤ Δ → Δ ≤ δ₀ →
      ∀ {E S : ℝ → ℝ}, CriticalSlitWitness Δ v₁ Ccap E S →
      ∀ {u : ℂ}, u ∈ Complex.slitPlane → a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ ρ₀ →
        airyPotV a Δ E S u ≤
          -(4 / 3) * (csqrt u ^ 3).re - 40 * a * Δ ^ 2 * (airyZeta a Δ u).re +
          Cerr * (a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖u‖ + Δ * ‖u‖ ^ (3 / 2 : ℝ) +
            a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ)) := by
  obtain ⟨δu, ru, Ku, Cu, hδu, hru0, hru1, hKu, hCu, hTip⟩ := tip_uniform_taylor
  obtain ⟨Cη, hCη, hEta⟩ := airyChartEta_bound
  obtain ⟨ρ₁, C₃, hρ₁, hρ₁le, hC₃, hCube⟩ := airyZeta_cube_sub_le
  set rmin : ℝ := min (ru / 2) (v₁ / 2) with hrmin
  have hrmin_pos : 0 < rmin := lt_min (half_pos hru0) (half_pos hv₁)
  have hαC := airyAlphaConst_pos
  set δ₀ : ℝ := min (min (xiStar ^ 2 / 2) ρ₁) (min (δu / 34) (1 / (4 * Cη))) with hδ₀
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (lt_min (by have := xiStar_pos; positivity) hρ₁) (lt_min (by positivity) (by positivity))
  set ρ₀ : ℝ := min (min ρ₁ (1 / (4 * Cη))) (rmin ^ 2 / (2 * airyAlphaConst)) with hρ₀
  have hρ₀_pos : 0 < ρ₀ :=
    lt_min (lt_min hρ₁ (by positivity)) (by positivity)
  set αM : ℝ := 3 / 2 * airyAlphaConst with hαM
  have hαM_pos : 0 < αM := by positivity
  set c_quad : ℝ := 6 / v₁ ^ 2 * (Ccap + 547 / 100 * π) * αM
  set c_cub : ℝ := (33 * Cu + 3 * π) * αM ^ (3 / 2 : ℝ) + C₃
  set c_quin : ℝ := Ku * αM ^ (5 / 2 : ℝ) + C₃
  set Cerr : ℝ := max (max c_quad c_cub) c_quin + 1 with hCerr
  have hCerr_pos : 0 < Cerr := by
    have : 0 ≤ c_quad := by positivity
    have : 0 ≤ max (max c_quad c_cub) c_quin :=
      le_trans (le_trans (by positivity : (0 : ℝ) ≤ c_quad) (le_max_left _ _)) (le_max_left _ _)
    linarith
  refine ⟨δ₀, ρ₀, Cerr, hδ₀_pos, hρ₀_pos, hCerr_pos, ?_⟩
  intro a Δ ha hΔ0 hΔ E S hW u hslit hu
  have hΔx : Δ ≤ xiStar ^ 2 / 2 := hΔ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hΔρ₁ : Δ ≤ ρ₁ := hΔ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hΔδu : Δ ≤ δu / 34 := hΔ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hΔη : Δ ≤ 1 / (4 * Cη) := hΔ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have huρ₁ : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ ρ₁ := hu.trans ((min_le_left _ _).trans (min_le_left _ _))
  have huη : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 1 / (4 * Cη) :=
    hu.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hurm : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ rmin ^ 2 / (2 * airyAlphaConst) :=
    hu.trans (min_le_right _ _)
  have hu_rho0 : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0 := huρ₁.trans hρ₁le
  -- Chart facts at `u`
  set bt := btOf kappaStar Δ with hbt_def
  set A := aOfBt bt with hA_def
  set b := airyB a Δ u with hb_def
  set ζ := airyZeta a Δ u with hζ_def
  have hbt_pos : 0 < bt := by linarith [btOf_kappaStar_ge hΔx, xiStar_pos]
  have hb_mem : b ∈ slitStrip bt := airyB_mem_slitStrip ha hΔ0 hΔx hu_rho0 hslit
  have hb_re : 0 < b.re := by linarith [(airyB_facts ha hΔ0 hΔx hu_rho0).2.1, xiStar_pos]
  have hζ_re : 0 < ζ.re := zetaB_re_pos hbt_pos hb_mem
  have hη_le : ‖airyChartEta a Δ u‖ ≤ 1 / 2 := by
    have h1 := hEta ha hΔ0 hΔx hu_rho0
    have h2 : Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) ≤ Cη * (1 / (4 * Cη) + 1 / (4 * Cη)) :=
      mul_le_mul_of_nonneg_left (by linarith) hCη.le
    have h3 : Cη * (1 / (4 * Cη) + 1 / (4 * Cη)) = 1 / 2 := by field_simp [hCη.ne']; ring
    linarith
  have hζ_sq_eq : ζ ^ 2 = chartSq bt ((bt : ℂ) - b) := zetaB_sq_eq
  obtain ⟨hζ_sq, hζ_norm⟩ := airyZeta_norm_sq_le_of_sq ha hΔ0 hΔx hu_rho0 hη_le hζ_sq_eq
  -- `‖ζ‖ ≤ rmin = min (ru / 2) (v₁ / 2)`
  have hζ_rmin : ‖ζ‖ ≤ rmin := by
    have h1 : ‖ζ‖ ^ 2 ≤ rmin ^ 2 := by
      calc ‖ζ‖ ^ 2 ≤ 3 / 2 * airyAlpha a * ‖u‖ := hζ_sq
        _ = 3 / 2 * airyAlphaConst * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
              rw [airyAlpha_eq_const ha]; ring
        _ ≤ 3 / 2 * airyAlphaConst * (rmin ^ 2 / (2 * airyAlphaConst)) :=
              mul_le_mul_of_nonneg_left hurm (by positivity)
        _ = 3 / 4 * rmin ^ 2 := by field_simp [hαC.ne']; ring
        _ ≤ rmin ^ 2 := by nlinarith [sq_nonneg rmin]
    exact le_of_sq_le_sq h1 hrmin_pos.le
  have hζ_ru : ‖ζ‖ ≤ ru / 2 := hζ_rmin.trans (min_le_left _ _)
  have hζ_v1 : 2 * ‖ζ‖ ≤ v₁ := by have := hζ_rmin.trans (min_le_right _ _); linarith
  have hζ_lt1 : ‖ζ‖ < 1 := lt_of_le_of_lt hζ_ru (by linarith)
  -- `|A - 1| ≤ 32 Δ < δu`, so `tip_uniform_taylor` applies.
  have hA_sub := (aOfBt_btOf_kappaStar_sub_one_le hΔ0 hΔx).2
  have hA_lt : |A - 1| < δu := by linarith
  have hΔ_lt : Δ < δu := by linarith
  obtain ⟨_, _, hWtay, hc3⟩ := hTip A Δ hA_lt hΔ0 hΔ_lt
  -- Step 1: `12 (uOrig + Re spinLC) = Re tipW(ζ)` and Taylor expansion (`eq:L29a`/`eq:L29b`).
  have hW_id : 12 * (uOrig bt Δ b + (spinLC Δ b).re) = (tipW (tipG A Δ) (tipF A Δ) ζ).re :=
    twelve_uOrig_add_re_spinLC hbt_pos hΔ0 hb_mem hb_re hζ_lt1
  have hC1_eq : tipC1 (tipG A Δ) (tipF A Δ) = ((szF12 kappaStar Δ : ℝ) : ℂ) := by
    rw [hA_def, tipC1_eq hbt_pos hΔ0]; rfl
  have hW_upper : 12 * (uOrig bt Δ b + (spinLC Δ b).re) ≤
      szF12 kappaStar Δ * ζ.re - 32 / (3 * π) * (ζ ^ 3).re +
        33 * Cu * Δ * ‖ζ‖ ^ 3 + Ku * ‖ζ‖ ^ 5 := by
    rw [hW_id]
    have h1 := hWtay ζ hζ_ru
    rw [hC1_eq] at h1
    have hrem : (tipW (tipG A Δ) (tipF A Δ) ζ -
        ((szF12 kappaStar Δ : ℝ) : ℂ) * ζ - tipC3 (tipG A Δ) (tipF A Δ) * ζ ^ 3).re ≤
        Ku * ‖ζ‖ ^ 5 := (Complex.re_le_norm _).trans h1
    have hc3_re : ((tipC3 (tipG A Δ) (tipF A Δ) - ((-32 / (3 * π) : ℝ) : ℂ)) * ζ ^ 3).re ≤
        33 * Cu * Δ * ‖ζ‖ ^ 3 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_pow]
      have hc3' : ‖tipC3 (tipG A Δ) (tipF A Δ) - ((-32 / (3 * π) : ℝ) : ℂ)‖ ≤ 33 * Cu * Δ := by
        calc _ ≤ Cu * (|A - 1| + Δ) := hc3
          _ ≤ Cu * (32 * Δ + Δ) := mul_le_mul_of_nonneg_left (by linarith) hCu
          _ = 33 * Cu * Δ := by ring
      exact mul_le_mul_of_nonneg_right hc3' (pow_nonneg (norm_nonneg ζ) 3)
    have hsplit : (tipW (tipG A Δ) (tipF A Δ) ζ).re =
        szF12 kappaStar Δ * ζ.re - 32 / (3 * π) * (ζ ^ 3).re +
        ((tipC3 (tipG A Δ) (tipF A Δ) - ((-32 / (3 * π) : ℝ) : ℂ)) * ζ ^ 3).re +
        (tipW (tipG A Δ) (tipF A Δ) ζ -
          ((szF12 kappaStar Δ : ℝ) : ℂ) * ζ - tipC3 (tipG A Δ) (tipF A Δ) * ζ ^ 3).re := by
      have hc : tipW (tipG A Δ) (tipF A Δ) ζ =
          ((szF12 kappaStar Δ : ℝ) : ℂ) * ζ + ((-32 / (3 * π) : ℝ) : ℂ) * ζ ^ 3 +
          (tipC3 (tipG A Δ) (tipF A Δ) - ((-32 / (3 * π) : ℝ) : ℂ)) * ζ ^ 3 +
          (tipW (tipG A Δ) (tipF A Δ) ζ -
            ((szF12 kappaStar Δ : ℝ) : ℂ) * ζ - tipC3 (tipG A Δ) (tipF A Δ) * ζ ^ 3) := by ring
      have hre := congrArg Complex.re hc
      rw [Complex.add_re, Complex.add_re, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hre
      rw [hre]; ring
    linarith only [hsplit, hrem, hc3_re]
  -- Step 2: Boundary Poisson expansion (`eq:L30`).
  have hP_exp := tip_poisson_expansion hv₁ (by linarith only [hv₁h] : v₁ ≤ 1)
    (by positivity : 0 ≤ Ccap * Δ ^ 2) hW.intE hW.intS hW.S_tip_cap hζ_re hζ_v1
  have hP_upper : (∫ s in Ioo (0 : ℝ) 1, E s * foldedEdgeKernel ζ s) +
      (∫ v in Ioo (0 : ℝ) 1, S v * foldedSlitKernel ζ v) ≤
      2 / π * ζ.re * ((∫ s in Ioo (0 : ℝ) 1, E s) + ∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2) +
        3 * π * Δ * ‖ζ‖ ^ 3 + 6 / v₁ ^ 2 * (Ccap + 547 / 100 * π) * Δ ^ 2 * ‖ζ‖ ^ 2 := by
    have h1 := (abs_le.1 hP_exp).2
    have hE1 : ‖ζ‖ ^ 3 * (∫ s in Ioo (0 : ℝ) 1, |E s|) ≤ 3 * π * Δ * ‖ζ‖ ^ 3 := by
      have := mul_le_mul_of_nonneg_left hW.norm1_E_le (pow_nonneg (norm_nonneg ζ) 3)
      linarith only [this]
    have hS1 : 6 / v₁ ^ 2 * ‖ζ‖ ^ 2 * (Ccap * Δ ^ 2 + ∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2) ≤
        6 / v₁ ^ 2 * (Ccap + 547 / 100 * π) * Δ ^ 2 * ‖ζ‖ ^ 2 := by
      have hsum : Ccap * Δ ^ 2 + ∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2 ≤
          (Ccap + 547 / 100 * π) * Δ ^ 2 := by
        have hS := hW.intS_le
        linarith only [hS]
      have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 6 / v₁ ^ 2 * ‖ζ‖ ^ 2)
      linarith only [this]
    linarith only [h1, hE1, hS1]
  -- Step 3: Combine linear slope `≤ -40 Δ²` and powers of `‖ζ‖`.
  have hlin : (szF12 kappaStar Δ + 2 / π * (∫ s in Ioo (0 : ℝ) 1, E s) +
      2 / π * (∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2)) * ζ.re ≤ -40 * Δ ^ 2 * ζ.re :=
    mul_le_mul_of_nonneg_right hW.slope_le hζ_re.le
  have hV_pre : airyPotV a Δ E S u ≤
      -40 * a * Δ ^ 2 * ζ.re - 32 * a / (3 * π) * (ζ ^ 3).re +
        a * (6 / v₁ ^ 2 * (Ccap + 547 / 100 * π) * Δ ^ 2 * ‖ζ‖ ^ 2 +
          (33 * Cu + 3 * π) * Δ * ‖ζ‖ ^ 3 + Ku * ‖ζ‖ ^ 5) := by
    unfold airyPotV
    have hsum_inner : 12 * uOrig bt Δ b +
        (∫ s in Ioo (0 : ℝ) 1, E s * foldedEdgeKernel ζ s) +
        (∫ v in Ioo (0 : ℝ) 1, S v * foldedSlitKernel ζ v) +
        12 * (spinLC Δ b).re ≤
        -40 * Δ ^ 2 * ζ.re - 32 / (3 * π) * (ζ ^ 3).re +
          6 / v₁ ^ 2 * (Ccap + 547 / 100 * π) * Δ ^ 2 * ‖ζ‖ ^ 2 +
          (33 * Cu + 3 * π) * Δ * ‖ζ‖ ^ 3 + Ku * ‖ζ‖ ^ 5 := by
      have hW' : 12 * uOrig bt Δ b + 12 * (spinLC Δ b).re ≤
          szF12 kappaStar Δ * ζ.re - 32 / (3 * π) * (ζ ^ 3).re +
            33 * Cu * Δ * ‖ζ‖ ^ 3 + Ku * ‖ζ‖ ^ 5 := by linarith only [hW_upper]
      have hlin' : szF12 kappaStar Δ * ζ.re +
          2 / π * ζ.re * ((∫ s in Ioo (0 : ℝ) 1, E s) + ∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2) ≤
          -40 * Δ ^ 2 * ζ.re := by linarith only [hlin]
      linarith only [hW', hP_upper, hlin']
    have hmul := mul_le_mul_of_nonneg_left hsum_inner ha.le
    have hrhs : a * (-40 * Δ ^ 2 * ζ.re - 32 / (3 * π) * (ζ ^ 3).re +
          6 / v₁ ^ 2 * (Ccap + 547 / 100 * π) * Δ ^ 2 * ‖ζ‖ ^ 2 +
          (33 * Cu + 3 * π) * Δ * ‖ζ‖ ^ 3 + Ku * ‖ζ‖ ^ 5) =
        -40 * a * Δ ^ 2 * ζ.re - 32 * a / (3 * π) * (ζ ^ 3).re +
          a * (6 / v₁ ^ 2 * (Ccap + 547 / 100 * π) * Δ ^ 2 * ‖ζ‖ ^ 2 +
            (33 * Cu + 3 * π) * Δ * ‖ζ‖ ^ 3 + Ku * ‖ζ‖ ^ 5) := by ring
    exact hmul.trans_eq hrhs
  -- Step 4: Replace `-(32 a / (3π)) Re(ζ³)` by `-(4/3) Re((√u)³)` via `airyZeta_cube_sub_le`.
  have hcub := (abs_le.1 (hCube ha hΔ0 (le_min hΔx hΔρ₁) hslit huρ₁)).2
  -- Bound `a * ‖ζ‖^2`, `a * ‖ζ‖^3`, `a * ‖ζ‖^5` in terms of `a` and `‖u‖`.
  have hζ2_u : ‖ζ‖ ^ 2 ≤ αM * a ^ (-(2 / 3 : ℝ)) * ‖u‖ := by
    rw [airyAlpha_eq_const ha] at hζ_sq
    rw [hαM]
    linarith only [hζ_sq]
  have ha_ζ2 : a * ‖ζ‖ ^ 2 ≤ αM * a ^ (1 / 3 : ℝ) * ‖u‖ := by
    have h1 := mul_le_mul_of_nonneg_left hζ2_u ha.le
    have hap : a * a ^ (-(2 / 3 : ℝ)) = a ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_one_add' ha.le (by norm_num)]; norm_num
    calc a * ‖ζ‖ ^ 2 ≤ a * (αM * a ^ (-(2 / 3 : ℝ)) * ‖u‖) := h1
      _ = αM * (a * a ^ (-(2 / 3 : ℝ))) * ‖u‖ := by ring
      _ = αM * a ^ (1 / 3 : ℝ) * ‖u‖ := by rw [hap]
  have ha_ζ3 : a * ‖ζ‖ ^ 3 ≤ αM ^ (3 / 2 : ℝ) * ‖u‖ ^ (3 / 2 : ℝ) := by
    have h1 : ‖ζ‖ ^ 3 = (‖ζ‖ ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ‖ζ‖ 2, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast ‖ζ‖ 3]
      norm_num
    have h2 : (‖ζ‖ ^ 2) ^ (3 / 2 : ℝ) ≤ (αM * a ^ (-(2 / 3 : ℝ)) * ‖u‖) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (sq_nonneg _) hζ2_u (by norm_num)
    rw [h1]
    have h3 : (αM * a ^ (-(2 / 3 : ℝ)) * ‖u‖) ^ (3 / 2 : ℝ) =
        αM ^ (3 / 2 : ℝ) * a⁻¹ * ‖u‖ ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow hαM_pos.le (by positivity),
        ← Real.rpow_mul ha.le,
        show (-(2 / 3 : ℝ)) * (3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 ha.le
    calc a * (‖ζ‖ ^ 2) ^ (3 / 2 : ℝ) ≤ a * (αM ^ (3 / 2 : ℝ) * a⁻¹ * ‖u‖ ^ (3 / 2 : ℝ)) := h4
      _ = αM ^ (3 / 2 : ℝ) * (a * a⁻¹) * ‖u‖ ^ (3 / 2 : ℝ) := by ring
      _ = αM ^ (3 / 2 : ℝ) * ‖u‖ ^ (3 / 2 : ℝ) := by rw [mul_inv_cancel₀ ha.ne', mul_one]
  have ha_ζ5 : a * ‖ζ‖ ^ 5 ≤ αM ^ (5 / 2 : ℝ) * a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ) := by
    have h1 : ‖ζ‖ ^ 5 = (‖ζ‖ ^ 2) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ‖ζ‖ 2, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast ‖ζ‖ 5]
      norm_num
    have h2 : (‖ζ‖ ^ 2) ^ (5 / 2 : ℝ) ≤ (αM * a ^ (-(2 / 3 : ℝ)) * ‖u‖) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow (sq_nonneg _) hζ2_u (by norm_num)
    rw [h1]
    have h3 : (αM * a ^ (-(2 / 3 : ℝ)) * ‖u‖) ^ (5 / 2 : ℝ) =
        αM ^ (5 / 2 : ℝ) * a ^ (-(5 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow hαM_pos.le (by positivity),
        ← Real.rpow_mul ha.le]
      norm_num
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 ha.le
    have hap : a * a ^ (-(5 / 3 : ℝ)) = a ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_one_add' ha.le (by norm_num)]; norm_num
    calc a * (‖ζ‖ ^ 2) ^ (5 / 2 : ℝ)
        ≤ a * (αM ^ (5 / 2 : ℝ) * a ^ (-(5 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ)) := h4
      _ = αM ^ (5 / 2 : ℝ) * (a * a ^ (-(5 / 3 : ℝ))) * ‖u‖ ^ (5 / 2 : ℝ) := by ring
      _ = αM ^ (5 / 2 : ℝ) * a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ) := by rw [hap]
  have hu52 : ‖u‖ ^ (3 / 2 : ℝ) * ‖u‖ = ‖u‖ ^ (5 / 2 : ℝ) := by
    rcases (norm_nonneg u).eq_or_lt with hu0 | hupos
    · rw [← hu0]; norm_num
    · rw [← Real.rpow_add_one hupos.ne']; norm_num
  have hcub' : -(32 * a / (3 * π)) * (ζ ^ 3).re ≤
      -(4 / 3) * (csqrt u ^ 3).re +
        C₃ * Δ * ‖u‖ ^ (3 / 2 : ℝ) + C₃ * a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ) := by
    have he : C₃ * ‖u‖ ^ (3 / 2 : ℝ) * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) =
        C₃ * Δ * ‖u‖ ^ (3 / 2 : ℝ) + C₃ * a ^ (-(2 / 3 : ℝ)) * (‖u‖ ^ (3 / 2 : ℝ) * ‖u‖) := by
      ring
    rw [he, hu52] at hcub
    linarith
  -- Final assembly
  have ht1 : a * (6 / v₁ ^ 2 * (Ccap + 547 / 100 * π) * Δ ^ 2 * ‖ζ‖ ^ 2) ≤
      c_quad * (a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖u‖) := by
    have he : a * (6 / v₁ ^ 2 * (Ccap + 547 / 100 * π) * Δ ^ 2 * ‖ζ‖ ^ 2) =
        6 / v₁ ^ 2 * (Ccap + 547 / 100 * π) * Δ ^ 2 * (a * ‖ζ‖ ^ 2) := by ring
    rw [he]
    calc _ ≤ 6 / v₁ ^ 2 * (Ccap + 547 / 100 * π) * Δ ^ 2 * (αM * a ^ (1 / 3 : ℝ) * ‖u‖) :=
          mul_le_mul_of_nonneg_left ha_ζ2 (by positivity)
      _ = c_quad * (a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖u‖) := by dsimp only [c_quad]; ring
  have ht2 : a * ((33 * Cu + 3 * π) * Δ * ‖ζ‖ ^ 3) ≤
      (33 * Cu + 3 * π) * αM ^ (3 / 2 : ℝ) * (Δ * ‖u‖ ^ (3 / 2 : ℝ)) := by
    have he : a * ((33 * Cu + 3 * π) * Δ * ‖ζ‖ ^ 3) = (33 * Cu + 3 * π) * Δ * (a * ‖ζ‖ ^ 3) := by
      ring
    rw [he]
    calc _ ≤ (33 * Cu + 3 * π) * Δ * (αM ^ (3 / 2 : ℝ) * ‖u‖ ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left ha_ζ3 (by positivity)
      _ = _ := by ring
  have ht3 : a * (Ku * ‖ζ‖ ^ 5) ≤ Ku * αM ^ (5 / 2 : ℝ) * (a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ)) := by
    have he : a * (Ku * ‖ζ‖ ^ 5) = Ku * (a * ‖ζ‖ ^ 5) := by ring
    rw [he]
    calc _ ≤ Ku * (αM ^ (5 / 2 : ℝ) * a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left ha_ζ5 hKu
      _ = _ := by ring
  have hc1 : c_quad ≤ Cerr := by
    rw [hCerr]; linarith only [(le_max_left c_quad c_cub).trans (le_max_left (max c_quad c_cub) c_quin)]
  have hc2 : c_cub ≤ Cerr := by
    rw [hCerr]; linarith only [(le_max_right c_quad c_cub).trans (le_max_left (max c_quad c_cub) c_quin)]
  have hc3 : c_quin ≤ Cerr := by
    rw [hCerr]; linarith only [le_max_right (max c_quad c_cub) c_quin]
  have hnn1 : 0 ≤ a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖u‖ := by positivity
  have hnn2 : 0 ≤ Δ * ‖u‖ ^ (3 / 2 : ℝ) := by positivity
  have hnn3 : 0 ≤ a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ) := by positivity
  have hm1 := mul_le_mul_of_nonneg_right hc1 hnn1
  have hm2 := mul_le_mul_of_nonneg_right hc2 hnn2
  have hm3 := mul_le_mul_of_nonneg_right hc3 hnn3
  have hsum_err : c_quad * (a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖u‖) +
      c_cub * (Δ * ‖u‖ ^ (3 / 2 : ℝ)) +
      c_quin * (a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ)) ≤
      Cerr * (a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖u‖ + Δ * ‖u‖ ^ (3 / 2 : ℝ) +
        a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ)) := by
    linarith only [hm1, hm2, hm3]
  have htot : a * (6 / v₁ ^ 2 * (Ccap + 547 / 100 * π) * Δ ^ 2 * ‖ζ‖ ^ 2 +
        (33 * Cu + 3 * π) * Δ * ‖ζ‖ ^ 3 + Ku * ‖ζ‖ ^ 5) +
      (C₃ * Δ * ‖u‖ ^ (3 / 2 : ℝ) + C₃ * a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ)) ≤
      Cerr * (a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖u‖ + Δ * ‖u‖ ^ (3 / 2 : ℝ) +
        a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ)) := by
    have hsplit : a * (6 / v₁ ^ 2 * (Ccap + 547 / 100 * π) * Δ ^ 2 * ‖ζ‖ ^ 2 +
          (33 * Cu + 3 * π) * Δ * ‖ζ‖ ^ 3 + Ku * ‖ζ‖ ^ 5) =
        a * (6 / v₁ ^ 2 * (Ccap + 547 / 100 * π) * Δ ^ 2 * ‖ζ‖ ^ 2) +
        a * ((33 * Cu + 3 * π) * Δ * ‖ζ‖ ^ 3) + a * (Ku * ‖ζ‖ ^ 5) := by ring
    rw [hsplit]
    have hcc : c_cub * (Δ * ‖u‖ ^ (3 / 2 : ℝ)) =
        (33 * Cu + 3 * π) * αM ^ (3 / 2 : ℝ) * (Δ * ‖u‖ ^ (3 / 2 : ℝ)) +
        C₃ * Δ * ‖u‖ ^ (3 / 2 : ℝ) := by dsimp only [c_cub]; ring
    have hcq : c_quin * (a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ)) =
        Ku * αM ^ (5 / 2 : ℝ) * (a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ)) +
        C₃ * a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ) := by dsimp only [c_quin]; ring
    linarith only [ht1, ht2, ht3, hsum_err, hcc, hcq]
  linarith only [hV_pre, hcub', htot]

/-! ### Elementary `log a` vs `a^α` helpers -/

private lemma log_le_rpow_div {a α : ℝ} (ha : 1 ≤ a) (hα : 0 < α) :
    Real.log a ≤ a ^ α / α := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have h1 : Real.log (a ^ α) ≤ a ^ α :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha0 α)).trans (by linarith)
  rw [Real.log_rpow ha0] at h1
  exact (le_div_iff₀ hα).2 (by linarith)

/-- Bound on `J_2 / (2 a)` for large `a`: for fixed `C₁, C_* > 0`, there exist `a₀ ≥ 2` and
`C_J > 0` such that for all `a ≥ a₀` and `j ≤ airyJ2 C₁ C_* a`,
`(j : ℝ) / (2 * a) ≤ C_J * a^{-1/3} * (log a)^{1/3}`. -/
lemma airyJ2_div_two_a_le {C1 Cstar : ℝ} (hC1 : 0 < C1) (hCstar : 0 < Cstar) :
    ∃ a₀ CJ : ℝ, 2 ≤ a₀ ∧ 0 < CJ ∧ ∀ {a : ℝ}, a₀ ≤ a → ∀ {j : ℕ}, j ≤ airyJ2 C1 Cstar a →
      (j : ℝ) / (2 * a) ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := by
  set a₀ : ℝ := max 16 (Real.exp 1)
  have ha₀2 : 2 ≤ a₀ := le_trans (by norm_num) (le_max_left _ _)
  set CJ : ℝ := C1 + 2 * Cstar + 4 with hCJ
  refine ⟨a₀, CJ, ha₀2, by positivity, ?_⟩
  intro a ha j hj
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hlog1 : 1 ≤ Real.log a := by
    have he : Real.exp 1 ≤ a := (le_max_right 16 _).trans ha
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) he
  have hlog0 : 0 ≤ Real.log a := by linarith
  have hlog13 : 1 ≤ (Real.log a) ^ (1 / 3 : ℝ) := Real.one_le_rpow hlog1 (by norm_num)
  have ha23 : 1 ≤ a ^ (2 / 3 : ℝ) := Real.one_le_rpow ha1 (by norm_num)
  -- `J_max ≤ C1 a^{2/3} (log a)^{1/3} + 1`
  have hJmax : (airyJMax C1 a : ℝ) ≤ (C1 + 1) * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C1 * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ))).le
    have h2 : (1 : ℝ) ≤ a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by nlinarith
    calc (airyJMax C1 a : ℝ) ≤ C1 * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) + 1 := h1
      _ ≤ C1 * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) +
            a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by linarith
      _ = (C1 + 1) * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by ring
  -- `log a ≤ 3 a^{1/3}` so `(log a)^{2/3} ≤ (3 a^{1/3})^{2/3} ≤ 3 a^{1/2}`
  have hlog_le : Real.log a ≤ 3 * a ^ (1 / 3 : ℝ) := by
    have := log_le_rpow_div ha1 (by norm_num : (0 : ℝ) < 1 / 3)
    linarith
  have hlog_le_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
    have := log_le_rpow_div ha1 (by norm_num : (0 : ℝ) < 1 / 2)
    linarith
  -- `M_1 ≤ a^{1/6} log a + 1 ≤ 3 a^{2/3} (log a)^{1/3}`
  have hM1 : (airyM1 a : ℝ) ≤ 3 * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by
    unfold airyM1
    have h1 := (Nat.ceil_lt_add_one (by unfold airyLn; positivity : 0 ≤ airyLn a * Real.log a)).le
    have h2 : airyLn a * Real.log a ≤ 2 * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by
      unfold airyLn
      have hpow : a ^ (1 / 6 : ℝ) * a ^ (1 / 2 : ℝ) = a ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add ha0]; norm_num
      calc a ^ (1 / 6 : ℝ) * Real.log a
          ≤ a ^ (1 / 6 : ℝ) * (2 * a ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le_half (by positivity)
        _ = 2 * a ^ (2 / 3 : ℝ) := by rw [← hpow]; ring
        _ ≤ 2 * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by
            have : 0 ≤ 2 * a ^ (2 / 3 : ℝ) := by positivity
            nlinarith
    have h3 : (1 : ℝ) ≤ a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by nlinarith
    linarith
  -- `K_n ≤ Cstar log a + 1 ≤ (2 Cstar + 1) a^{2/3} (log a)^{1/3}`
  have hKn : (airyKn Cstar a : ℝ) ≤ (2 * Cstar + 1) * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by
    unfold airyKn
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Cstar * Real.log a)).le
    have ha12_23 : a ^ (1 / 2 : ℝ) ≤ a ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    have h2 : Cstar * Real.log a ≤ 2 * Cstar * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by
      calc Cstar * Real.log a ≤ Cstar * (2 * a ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le_half hCstar.le
        _ ≤ Cstar * (2 * a ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hCstar.le
        _ = 2 * Cstar * a ^ (2 / 3 : ℝ) := by ring
        _ ≤ 2 * Cstar * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by
            have : 0 ≤ 2 * Cstar * a ^ (2 / 3 : ℝ) := by positivity
            nlinarith
    have h3 : (1 : ℝ) ≤ a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by nlinarith
    linarith
  -- Sum `J_2 = 2 J_max + M_1 + 2 K_n`
  have hJ2 : (j : ℝ) ≤ (2 * CJ) * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by
    have hj' : (j : ℝ) ≤ (airyJ2 C1 Cstar a : ℝ) := by exact_mod_cast hj
    have hexp : (airyJ2 C1 Cstar a : ℝ) =
        2 * (airyJMax C1 a : ℝ) + (airyM1 a : ℝ) + 2 * (airyKn Cstar a : ℝ) := by
      unfold airyJ2; push_cast; ring
    rw [hexp] at hj'
    have hnn : 0 ≤ a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by positivity
    rw [hCJ]
    nlinarith
  have hapow : a ^ (2 / 3 : ℝ) / a = a ^ (-(1 / 3 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one a, ← Real.rpow_add ha0]; norm_num
  calc (j : ℝ) / (2 * a)
      ≤ ((2 * CJ) * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ)) / (2 * a) :=
        div_le_div_of_nonneg_right hJ2 (by positivity)
    _ = CJ * (a ^ (2 / 3 : ℝ) / a) * (Real.log a) ^ (1 / 3 : ℝ) := by ring
    _ = CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := by rw [hapow]

/-- **Lemma L.7(1) (`spinnotes:L7`(1), `eq:L34`):**
for any fixed `K₂, C₁, C_* > 0`, there exist `a₀ ≥ 2`, `C > 0`, `v₁ ∈ (0, 1/2]`, `C_cap ≥ 0` such
that:
(i) for all `a ≥ a₀` and all `j ≤ J_2(a)` (`Δ_j = j / (2a)`), there exist measurable clamped
    witnesses `(E, S)` satisfying `CriticalSlitWitness Δ_j v₁ C_cap E S` for which, uniformly for
    every `ũ ∈ Complex.slitPlane` with `‖ũ‖ ≤ K₂ (log a)^{2/3}`,
    `V_j(ũ) ≤ -(4/3) Re((√ũ)³) - 40 a Δ_j² Re ζ_j + C a^{-1/3} (log a)^{4/3}`;
(ii) the uniform error `C a^{-1/3} (log a)^{4/3}` tends to `0` as `a → ∞` (the `o(1)` of `eq:L34`). -/
theorem spinZ_L7_part1 (E_enc : SpinZEnclosures) (hcap : SlitNearTipCapHyp) {K2 C1 Cstar : ℝ}
    (hK2 : 0 < K2) (hC1 : 0 < C1) (hCstar : 0 < Cstar) :
    ∃ a₀ C v₁ Ccap : ℝ, 2 ≤ a₀ ∧ 0 < C ∧ 0 < v₁ ∧ v₁ ≤ 1 / 2 ∧ 0 ≤ Ccap ∧
      (∀ {a : ℝ}, a₀ ≤ a → ∀ {j : ℕ}, j ≤ airyJ2 C1 Cstar a →
        let Δ := (j : ℝ) / (2 * a)
        ∃ E S : ℝ → ℝ, CriticalSlitWitness Δ v₁ Ccap E S ∧
          ∀ {u : ℂ}, u ∈ Complex.slitPlane → ‖u‖ ≤ K2 * (Real.log a) ^ (2 / 3 : ℝ) →
            airyPotV a Δ E S u ≤
              -(4 / 3) * (csqrt u ^ 3).re - 40 * a * Δ ^ 2 * (airyZeta a Δ u).re +
              C * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) ∧
      Tendsto (fun a : ℝ => C * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) atTop (𝓝 0) := by
  obtain ⟨v₁, Ccap, hv₁, hv₁h, hCcap, hWit⟩ := critical_slit_witnesses E_enc hcap
  obtain ⟨δ₀, ρ₀, Cerr, hδ₀, hρ₀, hCerr, hPot⟩ := airyPotV_le_of_witness hv₁ hv₁h hCcap
  obtain ⟨a₁, CJ, ha₁2, hCJ, hJ2⟩ := airyJ2_div_two_a_le hC1 hCstar
  -- Choose `a₀` large enough so `Δ_j ≤ min δ₀ (1/20000)` and `a^{-2/3} K₂ (log a)^{2/3} ≤ ρ₀`.
  set δm : ℝ := min δ₀ (1 / 20000) with hδm
  have hδm_pos : 0 < δm := lt_min hδ₀ (by norm_num)
  -- Since `log a ≤ 6 a^{1/6}`, `(log a)^{1/3} ≤ 6^{1/3} a^{1/18}` and `a^{-1/3} (log a)^{1/3} ≤ 2 a^{-1/6}`,
  -- and `a^{-2/3} (log a)^{2/3} ≤ 4 a^{-1/3}`.
  set a₀ : ℝ := max (max a₁ (Real.exp 1))
    (max ((2 * CJ / δm) ^ 6) ((4 * K2 / ρ₀) ^ 3)) with ha₀
  have ha₀2 : 2 ≤ a₀ := le_trans ha₁2 ((le_max_left _ _).trans (le_max_left _ _))
  set C : ℝ := Cerr * (CJ ^ 2 * K2 + CJ * K2 ^ (3 / 2 : ℝ) + K2 ^ (5 / 2 : ℝ)) with hCdef
  have hCpos : 0 < C := by positivity
  refine ⟨a₀, C, v₁, Ccap, ha₀2, hCpos, hv₁, hv₁h, hCcap, ?_, ?_⟩
  · intro a ha j hj
    have ha1 : a₁ ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha
    have hae : Real.exp 1 ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
    have ha_ge1 : 1 ≤ a := by linarith
    have ha_pos : 0 < a := by linarith
    have hlog1 : 1 ≤ Real.log a := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) hae
    have hlog0 : 0 ≤ Real.log a := by linarith
    -- `log a ≤ 2 a^{1/2}` gives `(log a / a)^{1/3} ≤ 2^{1/3} a^{-1/6} ≤ 2 a^{-1/6}`
    have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
      have := log_le_rpow_div ha_ge1 (by norm_num : (0 : ℝ) < 1 / 2); linarith
    have hlog_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
      have h1 : (Real.log a) ^ (1 / 3 : ℝ) ≤ (2 * a ^ (1 / 2 : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hlog0 hlog_half (by norm_num)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
      norm_num at h1
      have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact h1.trans (mul_le_mul_of_nonneg_right h213 (by positivity))
    have hlog_23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 4 * a ^ (1 / 3 : ℝ) := by
      have hsq : (Real.log a) ^ (2 / 3 : ℝ) = ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((Real.log a) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hlog0]; norm_num
      rw [hsq]
      have hsq2 : (2 * a ^ (1 / 6 : ℝ)) ^ 2 = 4 * a ^ (1 / 3 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]; norm_num
      rw [← hsq2]
      exact pow_le_pow_left₀ (by positivity) hlog_13 2
    -- Check `Δ ≤ δm`
    set Δ := (j : ℝ) / (2 * a) with hΔdef
    have hΔ0 : 0 ≤ Δ := by positivity
    have hΔ_bd := hJ2 ha1 hj
    have hΔ_le_δm : Δ ≤ δm := by
      have h1 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (-(1 / 6 : ℝ)) := by
        have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
          rw [← Real.rpow_add ha_pos]; norm_num
        calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)
            ≤ a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_13 (by positivity)
          _ = 2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
          _ = 2 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
      have h2 : (2 * CJ / δm) ^ 6 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
      have h3 : 2 * CJ / δm ≤ a ^ (1 / 6 : ℝ) := by
        calc 2 * CJ / δm = ((2 * CJ / δm) ^ 6) ^ (1 / 6 : ℝ) := by
              rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ a ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
      have h4 : 2 * CJ * a ^ (-(1 / 6 : ℝ)) ≤ δm := by
        rw [Real.rpow_neg ha_pos.le]
        rw [div_le_iff₀ hδm_pos] at h3
        rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
        linarith
      calc Δ ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hΔ_bd
        _ = CJ * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by ring
        _ ≤ CJ * (2 * a ^ (-(1 / 6 : ℝ))) := mul_le_mul_of_nonneg_left h1 hCJ.le
        _ = 2 * CJ * a ^ (-(1 / 6 : ℝ)) := by ring
        _ ≤ δm := h4
    obtain ⟨E, S, hW⟩ := hWit Δ hΔ0 (hΔ_le_δm.trans (min_le_right _ _))
    refine ⟨E, S, hW, ?_⟩
    intro u hslit hu
    -- Check `a^{-2/3} ‖u‖ ≤ ρ₀`
    have hu_rho : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ ρ₀ := by
      have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      have h1 : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 4 * K2 * a ^ (-(1 / 3 : ℝ)) := by
        calc a ^ (-(2 / 3 : ℝ)) * ‖u‖
            ≤ a ^ (-(2 / 3 : ℝ)) * (K2 * (Real.log a) ^ (2 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left hu (by positivity)
          _ ≤ a ^ (-(2 / 3 : ℝ)) * (K2 * (4 * a ^ (1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_23 hK2.le) (by positivity)
          _ = 4 * K2 * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
          _ = 4 * K2 * a ^ (-(1 / 3 : ℝ)) := by rw [hp]
      have h2 : (4 * K2 / ρ₀) ^ 3 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
      have h3 : 4 * K2 / ρ₀ ≤ a ^ (1 / 3 : ℝ) := by
        calc 4 * K2 / ρ₀ = ((4 * K2 / ρ₀) ^ 3) ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ a ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
      have h4 : 4 * K2 * a ^ (-(1 / 3 : ℝ)) ≤ ρ₀ := by
        rw [Real.rpow_neg ha_pos.le]
        rw [div_le_iff₀ hρ₀] at h3
        rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
        linarith
      exact h1.trans h4
    have hmain := hPot ha_pos hΔ0 (hΔ_le_δm.trans (min_le_left _ _)) hW hslit hu_rho
    -- Bound each of the three error terms by `C_i * a^{-1/3} * (log a)^{4/3}`.
    have he1 : a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖u‖ ≤
        CJ ^ 2 * K2 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by
      have hΔ2 : Δ ^ 2 ≤ CJ ^ 2 * a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) := by
        have h1 := pow_le_pow_left₀ hΔ0 hΔ_bd 2
        have hp1 : (a ^ (-(1 / 3 : ℝ))) ^ 2 = a ^ (-(2 / 3 : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha_pos.le]; norm_num
        have hp2 : ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 = (Real.log a) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0]; norm_num
        calc Δ ^ 2 ≤ (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := h1
          _ = CJ ^ 2 * (a ^ (-(1 / 3 : ℝ))) ^ 2 * ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by ring
          _ = CJ ^ 2 * a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) := by rw [hp1, hp2]
      have hp_a : a ^ (1 / 3 : ℝ) * a ^ (-(2 / 3 : ℝ)) = a ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      have hp_l : (Real.log a) ^ (2 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) =
          (Real.log a) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_add (by linarith : 0 < Real.log a)]; norm_num
      calc a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖u‖
          ≤ a ^ (1 / 3 : ℝ) * (CJ ^ 2 * a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)) *
              (K2 * (Real.log a) ^ (2 / 3 : ℝ)) := by
            gcongr
        _ = CJ ^ 2 * K2 * ((a ^ (1 / 3 : ℝ) * a ^ (-(2 / 3 : ℝ))) *
              ((Real.log a) ^ (2 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ))) := by ring
        _ = CJ ^ 2 * K2 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by
            rw [hp_a, hp_l]
    have he2 : Δ * ‖u‖ ^ (3 / 2 : ℝ) ≤
        CJ * K2 ^ (3 / 2 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by
      have hu32 : ‖u‖ ^ (3 / 2 : ℝ) ≤ K2 ^ (3 / 2 : ℝ) * Real.log a := by
        have h1 := Real.rpow_le_rpow (norm_nonneg u) hu (by norm_num : (0 : ℝ) ≤ 3 / 2)
        rw [Real.mul_rpow hK2.le (by positivity), ← Real.rpow_mul hlog0] at h1
        norm_num at h1; exact h1
      have hp_l : (Real.log a) ^ (1 / 3 : ℝ) * Real.log a = (Real.log a) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_add_one (by linarith : Real.log a ≠ 0)]; norm_num
      calc Δ * ‖u‖ ^ (3 / 2 : ℝ)
          ≤ (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) *
              (K2 ^ (3 / 2 : ℝ) * Real.log a) := by gcongr
        _ = CJ * K2 ^ (3 / 2 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * ((Real.log a) ^ (1 / 3 : ℝ) * Real.log a)) := by
            ring
        _ = CJ * K2 ^ (3 / 2 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by
            rw [hp_l]
    have he3 : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ) ≤
        K2 ^ (5 / 2 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by
      have hu52 : ‖u‖ ^ (5 / 2 : ℝ) ≤ K2 ^ (5 / 2 : ℝ) * (Real.log a) ^ (5 / 3 : ℝ) := by
        have h1 := Real.rpow_le_rpow (norm_nonneg u) hu (by norm_num : (0 : ℝ) ≤ 5 / 2)
        rw [Real.mul_rpow hK2.le (by positivity), ← Real.rpow_mul hlog0] at h1
        norm_num at h1; exact h1
      have hlog_le_a : Real.log a ≤ a :=
        (Real.log_le_sub_one_of_pos ha_pos).trans (by linarith)
      have hlog13_a13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ a ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hlog0 hlog_le_a (by norm_num)
      have hp_a : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      have hp_l : (Real.log a) ^ (5 / 3 : ℝ) =
          (Real.log a) ^ (1 / 3 : ℝ) * (Real.log a) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_add (by linarith : 0 < Real.log a)]; norm_num
      calc a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ)
          ≤ a ^ (-(2 / 3 : ℝ)) * (K2 ^ (5 / 2 : ℝ) * (Real.log a) ^ (5 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hu52 (by positivity)
        _ = K2 ^ (5 / 2 : ℝ) * (a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) *
              (Real.log a) ^ (4 / 3 : ℝ)) := by rw [hp_l]; ring
        _ ≤ K2 ^ (5 / 2 : ℝ) * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) *
              (Real.log a) ^ (4 / 3 : ℝ)) := by gcongr
        _ = K2 ^ (5 / 2 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by rw [hp_a]
    have hsum : Cerr * (a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖u‖ + Δ * ‖u‖ ^ (3 / 2 : ℝ) +
          a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ)) ≤
        C * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ) := by
      rw [hCdef]
      have h1 : a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖u‖ + Δ * ‖u‖ ^ (3 / 2 : ℝ) +
            a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ (5 / 2 : ℝ) ≤
          (CJ ^ 2 * K2 + CJ * K2 ^ (3 / 2 : ℝ) + K2 ^ (5 / 2 : ℝ)) *
            (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by linarith
      have := mul_le_mul_of_nonneg_left h1 hCerr.le
      linarith
    linarith
  · -- `Tendsto (fun a => C * a^{-1/3} * (log a)^{4/3}) atTop (𝓝 0)`
    -- Elementary squeeze: for `a ≥ 1`, `0 ≤ C a^{-1/3} (log a)^{4/3} ≤ C * 8^{4/3} * a^{-1/6} → 0`.
    have htop : Tendsto (fun a : ℝ => C * 16 * a ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun a : ℝ => a ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)
      simpa using h1.const_mul (C * 16)
    refine squeeze_zero' ?_ ?_ htop
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
      have : 0 ≤ Real.log a := Real.log_nonneg ha
      have : 0 ≤ a ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by linarith) _
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
      have ha0 : 0 < a := by linarith
      have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha
      have h1 : Real.log a ≤ 8 * a ^ (1 / 8 : ℝ) := by
        have := log_le_rpow_div ha (by norm_num : (0 : ℝ) < 1 / 8); linarith
      have h2 : (Real.log a) ^ (4 / 3 : ℝ) ≤ 16 * a ^ (1 / 6 : ℝ) := by
        have h3 := Real.rpow_le_rpow hlog0 h1 (by norm_num : (0 : ℝ) ≤ 4 / 3)
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha0.le] at h3
        norm_num at h3; exact h3
      have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha0]; norm_num
      calc C * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)
          ≤ C * a ^ (-(1 / 3 : ℝ)) * (16 * a ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = C * 16 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
        _ = C * 16 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]

/-! ### Lemma L.7(2): Airy-scale multiplier expansion (`eq:L37`), `O(a^{-1/13})`, Poisson convolution -/

/-- **Complex-disc Airy-scale multiplier expansion (`spinnotes:L7`(2), `eq:L37`, also serving L.7(5)):**
unconditionally (no `SpinZEnclosures`), there exist `δ₀, ρ₀, C > 0` such that for all `a ≥ 1`,
`j : ℕ` with `Δ_j = j / (2a) ≤ δ₀`, `u : ℂ` with `a^{-2/3} ‖u‖ ≤ ρ₀` and `‖u‖ ≤ a^{2/3}`,
any `ζ : ℂ` with `0 ≤ Re ζ` and `ζ² = chartSq b_t (b_t - airyB a Δ_j u)` (in particular
`ζ = airyZeta a Δ_j u` anywhere on the disc, and `ζ = ±i v` on both slit faces of the real band),
and any `qt : ℂ` with `‖qt‖ ≤ 6`:
`‖(p4DataHat ζ).w‖ ≤ 1/2`, `1 - w (q_0 qt) ≠ 0`, and
`‖a Δ_j (P_4(q_0 qt; ζ) - h_4(ζ)) + λ_j u (qt - 1)‖ ≤ C a^{-1/3} (λ_j² ‖u‖ + λ_j ‖u‖^{3/2})`. -/
theorem spinZ_L7_part2_disc : ∃ δ₀ ρ₀ C : ℝ, 0 < δ₀ ∧ 0 < ρ₀ ∧ 0 < C ∧
    ∀ {a : ℝ}, 1 ≤ a → ∀ {j : ℕ}, (j : ℝ) / (2 * a) ≤ δ₀ →
    ∀ {u ζ : ℂ}, a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ ρ₀ → ‖u‖ ≤ a ^ (2 / 3 : ℝ) →
      0 ≤ ζ.re →
      ζ ^ 2 = chartSq (btOf kappaStar ((j : ℝ) / (2 * a)))
        ((btOf kappaStar ((j : ℝ) / (2 * a)) : ℂ) - airyB a ((j : ℝ) / (2 * a)) u) →
      ‖(p4DataHat ζ).w‖ ≤ 1 / 2 ∧
      ∀ {qt : ℂ}, ‖qt‖ ≤ 6 →
        1 - (p4DataHat ζ).w * ((q0 : ℂ) * qt) ≠ 0 ∧
        ‖airyRem a j ζ u qt‖ ≤
          C * a ^ (-(1 / 3 : ℝ)) * (airyLambda a j ^ 2 * ‖u‖ + airyLambda a j * ‖u‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨δj, Cj, hδj, hCj, hJet⟩ := p4_tip_jet
  obtain ⟨Cη, hCη, hEta⟩ := airyChartEta_bound
  have hαC := airyAlphaConst_pos
  have hcg := cg_pos
  set δ₀ : ℝ := min (xiStar ^ 2 / 2) (1 / (4 * Cη)) with hδ₀
  have hδ₀_pos : 0 < δ₀ := lt_min (by have := xiStar_pos; positivity) (by positivity)
  set ρ₀ : ℝ := min (min airyChartRho0 (1 / (4 * Cη))) (δj ^ 2 / (2 * airyAlphaConst)) with hρ₀
  have hρ₀_pos : 0 < ρ₀ := lt_min (lt_min airyChartRho0_pos (by positivity)) (by positivity)
  set c_l2 : ℝ := 7 * Cη * (cg * airyAlphaConst)⁻¹
  set c_l1 : ℝ := Cj * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * √airyAlphaConst / cg + 7 * Cη
  set C : ℝ := max c_l2 c_l1 + 1 with hCdef
  have hCpos : 0 < C := by
    have : 0 ≤ c_l2 := by positivity
    have : 0 ≤ max c_l2 c_l1 := le_trans this (le_max_left _ _)
    linarith
  refine ⟨δ₀, ρ₀, C, hδ₀_pos, hρ₀_pos, hCpos, ?_⟩
  intro a ha j hΔ u ζ hu_rho hu_a23 hζre hζsq
  have ha0 : 0 < a := by linarith
  set Δ := (j : ℝ) / (2 * a) with hΔdef
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔx : Δ ≤ xiStar ^ 2 / 2 := hΔ.trans (min_le_left _ _)
  have hΔη : Δ ≤ 1 / (4 * Cη) := hΔ.trans (min_le_right _ _)
  have hu_ch : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0 :=
    hu_rho.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hu_η : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 1 / (4 * Cη) :=
    hu_rho.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hu_δj : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ δj ^ 2 / (2 * airyAlphaConst) :=
    hu_rho.trans (min_le_right _ _)
  have hη_bd : ‖airyChartEta a Δ u‖ ≤ Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) :=
    hEta ha0 hΔ0 hΔx hu_ch
  have hη_half : ‖airyChartEta a Δ u‖ ≤ 1 / 2 := by
    have h1 : Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) ≤ Cη * (1 / (4 * Cη) + 1 / (4 * Cη)) :=
      mul_le_mul_of_nonneg_left (by linarith) hCη.le
    have h2 : Cη * (1 / (4 * Cη) + 1 / (4 * Cη)) = 1 / 2 := by field_simp [hCη.ne']; ring
    linarith
  obtain ⟨hζ_sq_le, _⟩ := airyZeta_norm_sq_le_of_sq ha0 hΔ0 hΔx hu_ch hη_half hζsq
  have hζ_le_δj : ‖ζ‖ ≤ δj := by
    have h1 : ‖ζ‖ ^ 2 ≤ δj ^ 2 := by
      calc ‖ζ‖ ^ 2 ≤ 3 / 2 * airyAlpha a * ‖u‖ := hζ_sq_le
        _ = 3 / 2 * airyAlphaConst * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
              rw [airyAlpha_eq_const ha0]; ring
        _ ≤ 3 / 2 * airyAlphaConst * (δj ^ 2 / (2 * airyAlphaConst)) :=
              mul_le_mul_of_nonneg_left hu_δj (by positivity)
        _ = 3 / 4 * δj ^ 2 := by field_simp [hαC.ne']; ring
        _ ≤ δj ^ 2 := by nlinarith [sq_nonneg δj]
    exact le_of_sq_le_sq h1 hδj.le
  obtain ⟨hw, hJet_q⟩ := hJet ζ hζre hζ_le_δj
  refine ⟨hw, fun {qt} hqt => ?_⟩
  have hq_norm : ‖(q0 : ℂ) * qt‖ ≤ 3 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q0_pos]
    have h1 : q0 * ‖qt‖ ≤ 6 * q0 := by nlinarith [q0_pos]
    exact h1.trans six_mul_q0_le
  obtain ⟨hne, hPjet⟩ := hJet_q ((q0 : ℂ) * qt) hq_norm
  refine ⟨hne, ?_⟩
  have hq0ne : (q0 : ℂ) ≠ 0 := by exact_mod_cast q0_pos.ne'
  have hqdiv : (q0 : ℂ) * qt / (q0 : ℂ) = qt := mul_div_cancel_left₀ qt hq0ne
  rw [hqdiv] at hPjet
  -- Decompose `airyRem` into jet error + chart error.
  have hlin_c : ((a * Δ : ℝ) : ℂ) * (cg : ℂ) * (airyAlpha a : ℂ) = ((airyLambda a j : ℝ) : ℂ) := by
    exact_mod_cast airy_linear_coeff_eq ha0 j
  have hfac := chartSq_airyB_eq ha0 hΔ0 hΔx hu_ch
  have hζ2_diff : ζ ^ 2 - (airyAlpha a : ℂ) * u =
      (airyAlpha a : ℂ) * u * airyChartEta a Δ u := by
    rw [hζsq, hfac]; ring
  have hrem_split : airyRem a j ζ u qt =
      ((a * Δ : ℝ) : ℂ) * ((p4DataHat ζ).P ((q0 : ℂ) * qt) - (p4DataHat ζ).h +
        (cg : ℂ) * ζ ^ 2 * (qt - 1)) -
      ((airyLambda a j : ℝ) : ℂ) * u * airyChartEta a Δ u * (qt - 1) := by
    unfold airyRem
    rw [← hΔdef]
    linear_combination -((a * Δ : ℝ) : ℂ) * (cg : ℂ) * (qt - 1) * hζ2_diff -
      (1 + airyChartEta a Δ u) * u * (qt - 1) * hlin_c
  -- Bound Term 1: `a Δ * Cj * ‖ζ‖³ ≤ (Cj (3/2)^{3/2} √α_C / c_g) * a^{-1/3} * λ_j * ‖u‖^{3/2}`.
  have haΔ_eq : a * Δ = airyLambda a j / (cg * airyAlpha a) := by
    rw [hΔdef, ← airy_linear_coeff_eq ha0 j]
    have : cg * airyAlpha a ≠ 0 := (mul_pos hcg (airyAlpha_pos ha0)).ne'
    field_simp [hcg.ne', (airyAlpha_pos ha0).ne']
  have hζ3_le : ‖ζ‖ ^ 3 ≤ (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * airyAlpha a ^ (3 / 2 : ℝ) * ‖u‖ ^ (3 / 2 : ℝ) := by
    have h1 : ‖ζ‖ ^ 3 = (‖ζ‖ ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ‖ζ‖ 2, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast ‖ζ‖ 3]
      norm_num
    rw [h1]
    have h2 := Real.rpow_le_rpow (sq_nonneg _) hζ_sq_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.mul_rpow (by have := airyAlpha_pos ha0; positivity) (norm_nonneg _),
      Real.mul_rpow (by norm_num) (airyAlpha_pos ha0).le] at h2
    exact h2
  have ht1 : ‖((a * Δ : ℝ) : ℂ) * ((p4DataHat ζ).P ((q0 : ℂ) * qt) - (p4DataHat ζ).h +
        (cg : ℂ) * ζ ^ 2 * (qt - 1))‖ ≤
      (Cj * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * √airyAlphaConst / cg) *
        a ^ (-(1 / 3 : ℝ)) * airyLambda a j * ‖u‖ ^ (3 / 2 : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hα_pos := airyAlpha_pos ha0
    have hα_rat : airyAlpha a ^ (3 / 2 : ℝ) / airyAlpha a = √(airyAlpha a) := by
      rw [Real.sqrt_eq_rpow, div_eq_iff hα_pos.ne', ← Real.rpow_add_one hα_pos.ne']
      norm_num
    have hsqrt_α : √(airyAlpha a) = √airyAlphaConst * a ^ (-(1 / 3 : ℝ)) := by
      rw [airyAlpha_eq_const ha0, Real.sqrt_mul hαC.le,
        Real.sqrt_eq_rpow (a ^ (-(2 / 3 : ℝ))), ← Real.rpow_mul ha0.le]
      norm_num
    calc a * Δ * ‖(p4DataHat ζ).P ((q0 : ℂ) * qt) - (p4DataHat ζ).h + (cg : ℂ) * ζ ^ 2 * (qt - 1)‖
        ≤ a * Δ * (Cj * ‖ζ‖ ^ 3) := mul_le_mul_of_nonneg_left hPjet (by positivity)
      _ ≤ a * Δ * (Cj * ((3 / 2 : ℝ) ^ (3 / 2 : ℝ) * airyAlpha a ^ (3 / 2 : ℝ) * ‖u‖ ^ (3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hζ3_le hCj) (by positivity)
      _ = Cj * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) / cg *
            (airyAlpha a ^ (3 / 2 : ℝ) / airyAlpha a) * airyLambda a j * ‖u‖ ^ (3 / 2 : ℝ) := by
            rw [haΔ_eq]; field_simp [hcg.ne', hα_pos.ne']
      _ = (Cj * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * √airyAlphaConst / cg) *
            a ^ (-(1 / 3 : ℝ)) * airyLambda a j * ‖u‖ ^ (3 / 2 : ℝ) := by
            rw [hα_rat, hsqrt_α]; ring
  -- Bound Term 2: `λ_j ‖u‖ ‖η‖ ‖qt - 1‖ ≤ 7 Cη λ_j ‖u‖ (Δ + a^{-2/3} ‖u‖)`.
  have hqt1 : ‖qt - 1‖ ≤ 7 := by
    have := norm_sub_le qt 1; rw [norm_one] at this; linarith only [this, hqt]
  -- Use `a^{-2/3} ‖u‖² ≤ a^{-1/3} ‖u‖^{3/2}` from `‖u‖ ≤ a^{2/3}`!
  have hu2_le_32 : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ 2 ≤ a ^ (-(1 / 3 : ℝ)) * ‖u‖ ^ (3 / 2 : ℝ) := by
    have hsqrt_u : √‖u‖ ≤ a ^ (1 / 3 : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hu_a23
      rw [Real.sqrt_eq_rpow (a ^ (2 / 3 : ℝ)), ← Real.rpow_mul ha0.le] at h1
      norm_num at h1; exact h1
    have hp_a : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha0]; norm_num
    have hp_u : ‖u‖ ^ 2 = ‖u‖ ^ (3 / 2 : ℝ) * √‖u‖ := by
      rcases (norm_nonneg u).eq_or_lt with hu0 | hupos
      · rw [← hu0]; norm_num
      · rw [Real.sqrt_eq_rpow, ← Real.rpow_add hupos, ← Real.rpow_natCast ‖u‖ 2]; norm_num
    calc a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ 2
        = a ^ (-(2 / 3 : ℝ)) * √‖u‖ * ‖u‖ ^ (3 / 2 : ℝ) := by rw [hp_u]; ring
      _ ≤ a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) * ‖u‖ ^ (3 / 2 : ℝ) := by gcongr
      _ = a ^ (-(1 / 3 : ℝ)) * ‖u‖ ^ (3 / 2 : ℝ) := by rw [hp_a]
  have ht2 : ‖((airyLambda a j : ℝ) : ℂ) * u * airyChartEta a Δ u * (qt - 1)‖ ≤
      c_l2 * a ^ (-(1 / 3 : ℝ)) * airyLambda a j ^ 2 * ‖u‖ +
        7 * Cη * a ^ (-(1 / 3 : ℝ)) * airyLambda a j * ‖u‖ ^ (3 / 2 : ℝ) := by
    have hlam0 := airyLambda_nonneg ha0 j
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam0]
    have h1 : airyLambda a j * ‖u‖ * ‖airyChartEta a Δ u‖ * ‖qt - 1‖ ≤
        7 * Cη * airyLambda a j * ‖u‖ * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
      have h2 : airyLambda a j * ‖u‖ * ‖airyChartEta a Δ u‖ ≤
          airyLambda a j * ‖u‖ * (Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖)) :=
        mul_le_mul_of_nonneg_left hη_bd (by positivity)
      have h3 := mul_le_mul h2 hqt1 (norm_nonneg _) (by positivity)
      linarith
    have h2 : 7 * Cη * airyLambda a j * ‖u‖ * Δ =
        c_l2 * a ^ (-(1 / 3 : ℝ)) * airyLambda a j ^ 2 * ‖u‖ := by
      rw [hΔdef, airyDelta_eq_lambda ha0 j]
      dsimp only [c_l2]; ring
    have h3 : 7 * Cη * airyLambda a j * ‖u‖ * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) ≤
        7 * Cη * a ^ (-(1 / 3 : ℝ)) * airyLambda a j * ‖u‖ ^ (3 / 2 : ℝ) := by
      have he : 7 * Cη * airyLambda a j * ‖u‖ * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) =
          7 * Cη * airyLambda a j * (a ^ (-(2 / 3 : ℝ)) * ‖u‖ ^ 2) := by ring
      rw [he]
      have := mul_le_mul_of_nonneg_left hu2_le_32 (by positivity : 0 ≤ 7 * Cη * airyLambda a j)
      linarith
    linarith
  have hnorm_rem : ‖airyRem a j ζ u qt‖ ≤
      c_l2 * (a ^ (-(1 / 3 : ℝ)) * (airyLambda a j ^ 2 * ‖u‖)) +
        c_l1 * (a ^ (-(1 / 3 : ℝ)) * (airyLambda a j * ‖u‖ ^ (3 / 2 : ℝ))) := by
    rw [hrem_split]
    have htr := norm_sub_le
      (((a * Δ : ℝ) : ℂ) * ((p4DataHat ζ).P ((q0 : ℂ) * qt) - (p4DataHat ζ).h +
        (cg : ℂ) * ζ ^ 2 * (qt - 1)))
      (((airyLambda a j : ℝ) : ℂ) * u * airyChartEta a Δ u * (qt - 1))
    dsimp only [c_l1]
    linarith [ht1, ht2]
  have hc1 : c_l2 ≤ C := by rw [hCdef]; linarith only [le_max_left c_l2 c_l1]
  have hc2 : c_l1 ≤ C := by rw [hCdef]; linarith only [le_max_right c_l2 c_l1]
  have hlam0 := airyLambda_nonneg ha0 j
  have hnn1 : 0 ≤ a ^ (-(1 / 3 : ℝ)) * (airyLambda a j ^ 2 * ‖u‖) := by positivity
  have hnn2 : 0 ≤ a ^ (-(1 / 3 : ℝ)) * (airyLambda a j * ‖u‖ ^ (3 / 2 : ℝ)) := by positivity
  have hm1 := mul_le_mul_of_nonneg_right hc1 hnn1
  have hm2 := mul_le_mul_of_nonneg_right hc2 hnn2
  linarith only [hnorm_rem, hm1, hm2]

/-! ### Exact Poisson convolution identity on the real band (`spinnotes:L7`(2)) -/

private lemma taylorCoeff0_exp_linear (lam : ℝ) (k : ℕ) :
    iteratedDeriv k (fun qt : ℂ => Complex.exp ((lam : ℂ) * (qt - 1))) 0 / (k.factorial : ℂ) =
      ((poissonCoeff lam k : ℝ) : ℂ) := by
  have hsum : ∀ qt ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ => ((poissonCoeff lam n : ℝ) : ℂ) * qt ^ n)
        (Complex.exp ((lam : ℂ) * (qt - 1))) := by
    intro qt _
    have h1 : HasSum (fun n : ℕ => ((lam : ℂ) * qt) ^ n / (n.factorial : ℂ))
        (Complex.exp ((lam : ℂ) * qt)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp ((lam : ℂ) * qt)
    have h2 := h1.mul_left (Complex.exp (-(lam : ℂ)))
    have hexp : Complex.exp (-(lam : ℂ)) * Complex.exp ((lam : ℂ) * qt) =
        Complex.exp ((lam : ℂ) * (qt - 1)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp] at h2
    refine h2.congr_fun fun n => ?_
    unfold poissonCoeff
    push_cast
    rw [mul_pow]
    ring
  exact taylorCoeff0_eq_of_hasSum zero_lt_one hsum k

private lemma taylorCoeff0_exp_mul_rescale {c : ℝ} {P : ℂ → ℂ} {h s : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : DifferentiableOn ℂ P (ball 0 ρ)) (m : ℕ) :
    iteratedDeriv m (fun qt => Complex.exp h * Complex.exp ((c : ℂ) * P (s * qt))) 0 /
        (m.factorial : ℂ) =
      s ^ m * Complex.exp h * multCoeff c P m := by
  set r : ℝ := ρ / (‖s‖ + 1) with hr
  have hr_pos : 0 < r := div_pos hρ (by positivity)
  have hsum : ∀ qt ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ => (s ^ n * Complex.exp h * multCoeff c P n) * qt ^ n)
        (Complex.exp h * Complex.exp ((c : ℂ) * P (s * qt))) := by
    intro qt hqt
    rw [mem_ball_zero_iff] at hqt
    have hsq : s * qt ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_mul]
      calc ‖s‖ * ‖qt‖ ≤ ‖s‖ * r := mul_le_mul_of_nonneg_left hqt.le (norm_nonneg s)
        _ < (‖s‖ + 1) * r := by nlinarith [hr_pos]
        _ = ρ := by rw [hr]; field_simp [(by positivity : (0 : ℝ) < ‖s‖ + 1).ne']
    have h1 := (hasSum_multCoeff_ball (a := c) hρ hP hsq).mul_left (Complex.exp h)
    refine h1.congr_fun fun n => ?_
    rw [mul_pow]; ring
  exact taylorCoeff0_eq_of_hasSum hr_pos hsum m

/-- **Exact Poisson convolution identity (`spinnotes:L7`(2)):**
on the real band `u ≤ 0`, for any `ζ` with `‖(p4DataHat ζ).w‖ ≤ 1/2`, the normalized forward
multiplier coefficients `q_0^m e^{-a Δ_j h_4(ζ)} m_m(ζ)` equal the exact Cauchy convolution of
the Poisson weights `p_k(λ_j |u|)` with the Taylor coefficients of `qt ↦ exp(R_j(qt; u))`. -/
theorem spinZ_L7_part2_poisson_convolution {a u : ℝ} (hu : u ≤ 0) (j : ℕ)
    {ζ : ℂ} (hw : ‖(p4DataHat ζ).w‖ ≤ 1 / 2) (m : ℕ) :
    (q0 : ℂ) ^ m * Complex.exp (-((a * ((j : ℝ) / (2 * a)) : ℝ) : ℂ) * (p4DataHat ζ).h) *
        multCoeff (a * ((j : ℝ) / (2 * a))) (p4DataHat ζ).P m =
      ∑ kl ∈ antidiagonal m,
        ((poissonCoeff (airyLambda a j * |u|) kl.1 : ℝ) : ℂ) *
          (iteratedDeriv kl.2 (fun qt => Complex.exp (airyRem a j ζ (u : ℂ) qt)) 0 /
            (kl.2.factorial : ℂ)) := by
  set S := p4DataHat ζ with hS
  set c := a * ((j : ℝ) / (2 * a)) with hc
  set lam := airyLambda a j * |u| with hlam
  -- `S.P` is differentiable on `ball 0 2` since `‖S.w‖ ≤ 1/2`.
  have hPdiff : DifferentiableOn ℂ S.P (ball 0 2) := by
    intro q hq
    rw [mem_ball_zero_iff] at hq
    have hwq : ‖S.w * q‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg S.w, norm_nonneg q]
    exact (S.differentiableAt_P hwq).differentiableWithinAt
  have hPq0_diff : DifferentiableOn ℂ (fun qt => S.P ((q0 : ℂ) * qt)) (ball 0 6) := by
    intro qt hqt
    rw [mem_ball_zero_iff] at hqt
    have hq2 : (q0 : ℂ) * qt ∈ ball (0 : ℂ) 2 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q0_pos]
      have h1 : q0 * ‖qt‖ ≤ 6 * q0 := by nlinarith [q0_pos]
      linarith [six_mul_q0_le]
    exact ((hPdiff.differentiableAt (isOpen_ball.mem_nhds hq2)).comp qt
      (differentiableAt_const _ |>.mul differentiableAt_id)).differentiableWithinAt
  let f : ℂ → ℂ := fun qt => Complex.exp ((lam : ℂ) * (qt - 1))
  let g : ℂ → ℂ := fun qt => Complex.exp (airyRem a j ζ (u : ℂ) qt)
  have hfc : ContDiffAt ℂ m f 0 :=
    ((Complex.differentiable_exp.comp
      ((differentiable_const _).mul (differentiable_id.sub (differentiable_const _)))).analyticAt
      0).contDiffAt.of_le le_top
  have hg_diff : DifferentiableOn ℂ g (ball 0 6) := by
    intro qt hqt
    have h1 : DifferentiableWithinAt ℂ (airyRem a j ζ (u : ℂ)) (ball 0 6) qt := by
      unfold airyRem
      exact (((differentiableWithinAt_const _).mul
        ((hPq0_diff qt hqt).sub (differentiableWithinAt_const _))).sub
        ((differentiableWithinAt_const _).mul
          (differentiableWithinAt_id.sub (differentiableWithinAt_const _))))
    exact h1.cexp
  have hgc : ContDiffAt ℂ m g 0 :=
    (hg_diff.analyticAt (ball_mem_nhds 0 (by norm_num))).contDiffAt.of_le le_top
  -- Product identity `f * g = fun qt => exp(-c h) * exp(c P(q0 qt))`
  have hlam_eq : (lam : ℂ) = -((airyLambda a j : ℝ) : ℂ) * (u : ℂ) := by
    rw [hlam, abs_of_nonpos hu]; push_cast; ring
  have hfg : f * g = fun qt => Complex.exp (-(c : ℂ) * S.h) * Complex.exp ((c : ℂ) * S.P ((q0 : ℂ) * qt)) := by
    funext qt
    simp only [Pi.mul_apply, f, g, ← Complex.exp_add]
    congr 1
    unfold airyRem
    rw [hlam_eq]
    ring
  have hmul := taylorCoeff0_mul hfc hgc
  rw [hfg] at hmul
  -- Evaluate LHS of `hmul`
  have hlhs : iteratedDeriv m
      (fun qt => Complex.exp (-(c : ℂ) * S.h) * Complex.exp ((c : ℂ) * S.P ((q0 : ℂ) * qt))) 0 /
      (m.factorial : ℂ) =
      (q0 : ℂ) ^ m * Complex.exp (-(c : ℂ) * S.h) * multCoeff c S.P m :=
    taylorCoeff0_exp_mul_rescale (by norm_num : (0 : ℝ) < 2) hPdiff m
  rw [hlhs] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun kl _ => ?_
  rw [taylorCoeff0_exp_linear lam kl.1]

/-- Companion `exp(R_j) - 1` form of the Poisson convolution identity (`spinnotes:L7`(3), line 1068):
`q_0^m e^{-a Δ_j h_4} m_m = p_m(λ_j |u|) + ∑_{k+l=m} p_k(λ_j |u|) r_{j,l}(u)`, where `r_{j,l}` are
the Taylor coefficients of `qt ↦ exp(R_j(qt; u)) - 1`. -/
theorem spinZ_L7_part2_poisson_split {a u : ℝ} (hu : u ≤ 0) (j : ℕ)
    {ζ : ℂ} (hw : ‖(p4DataHat ζ).w‖ ≤ 1 / 2) (m : ℕ) :
    (q0 : ℂ) ^ m * Complex.exp (-((a * ((j : ℝ) / (2 * a)) : ℝ) : ℂ) * (p4DataHat ζ).h) *
        multCoeff (a * ((j : ℝ) / (2 * a))) (p4DataHat ζ).P m =
      ((poissonCoeff (airyLambda a j * |u|) m : ℝ) : ℂ) +
      ∑ kl ∈ antidiagonal m,
        ((poissonCoeff (airyLambda a j * |u|) kl.1 : ℝ) : ℂ) *
          (iteratedDeriv kl.2 (fun qt => Complex.exp (airyRem a j ζ (u : ℂ) qt) - 1) 0 /
            (kl.2.factorial : ℂ)) := by
  rw [spinZ_L7_part2_poisson_convolution hu j hw m]
  -- `iteratedDeriv n (g - 1) 0 = iteratedDeriv n g 0 - (if n = 0 then 1 else 0)`
  have hsub : ∀ n : ℕ,
      iteratedDeriv n (fun qt => Complex.exp (airyRem a j ζ (u : ℂ) qt)) 0 / (n.factorial : ℂ) =
      (if n = 0 then (1 : ℂ) else 0) +
      iteratedDeriv n (fun qt => Complex.exp (airyRem a j ζ (u : ℂ) qt) - 1) 0 / (n.factorial : ℂ) := by
    intro n
    have hg_diff : DifferentiableOn ℂ (fun qt => Complex.exp (airyRem a j ζ (u : ℂ) qt)) (ball 0 6) := by
      intro qt hqt
      rw [mem_ball_zero_iff] at hqt
      have hwq : ‖(p4DataHat ζ).w * ((q0 : ℂ) * qt)‖ < 1 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q0_pos]
        have h1 : q0 * ‖qt‖ ≤ 6 * q0 := by nlinarith [q0_pos]
        have h2 : q0 * ‖qt‖ ≤ 3 / 2 := h1.trans six_mul_q0_le
        nlinarith [norm_nonneg (p4DataHat ζ).w, norm_nonneg qt, q0_pos]
      have hP := ((p4DataHat ζ).differentiableAt_P hwq).comp qt
        ((differentiableAt_const _).mul differentiableAt_id)
      have hrem : DifferentiableAt ℂ (airyRem a j ζ (u : ℂ)) qt := by
        unfold airyRem
        exact (((differentiableAt_const _).mul (hP.sub (differentiableAt_const _))).sub
          ((differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const _))))
      exact hrem.cexp.differentiableWithinAt
    have hgc : ContDiffAt ℂ n (fun qt => Complex.exp (airyRem a j ζ (u : ℂ) qt)) 0 :=
      (hg_diff.analyticAt (ball_mem_nhds 0 (by norm_num))).contDiffAt.of_le le_top
    have h1c : ContDiffAt ℂ n (fun _ : ℂ => (1 : ℂ)) 0 := contDiffAt_const
    have hiter := iteratedDeriv_sub hgc h1c
    have hconst : iteratedDeriv n (fun _ : ℂ => (1 : ℂ)) 0 = if n = 0 then 1 else 0 := by
      cases n with
      | zero => simp
      | succ k => simp [iteratedDeriv_const]
    have hfun : (fun qt => Complex.exp (airyRem a j ζ (u : ℂ) qt) - 1) =
        (fun qt => Complex.exp (airyRem a j ζ (u : ℂ) qt)) - (fun _ => (1 : ℂ)) := rfl
    rw [hfun, hiter, hconst]
    cases n with
    | zero => simp
    | succ k => simp
  have hsum_eq : ∑ kl ∈ antidiagonal m,
      ((poissonCoeff (airyLambda a j * |u|) kl.1 : ℝ) : ℂ) *
        (iteratedDeriv kl.2 (fun qt => Complex.exp (airyRem a j ζ (u : ℂ) qt)) 0 /
          (kl.2.factorial : ℂ)) =
      (∑ kl ∈ antidiagonal m,
        ((poissonCoeff (airyLambda a j * |u|) kl.1 : ℝ) : ℂ) * (if kl.2 = 0 then (1 : ℂ) else 0)) +
      ∑ kl ∈ antidiagonal m,
        ((poissonCoeff (airyLambda a j * |u|) kl.1 : ℝ) : ℂ) *
          (iteratedDeriv kl.2 (fun qt => Complex.exp (airyRem a j ζ (u : ℂ) qt) - 1) 0 /
            (kl.2.factorial : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun kl _ => ?_
    rw [hsub kl.2]; ring
  rw [hsum_eq]
  congr 1
  rw [Finset.sum_eq_single (m, 0)]
  · simp
  · rintro ⟨k, l⟩ hkl hne
    have hl : l ≠ 0 := by
      intro hl0
      apply hne
      rw [HasAntidiagonal.mem_antidiagonal] at hkl
      ext <;> simp [hl0] at hkl ⊢; exact hkl
    simp [hl]
  · intro h; exact (h (by simp [HasAntidiagonal.mem_antidiagonal])).elim

/-- **Lemma L.7(2) (`spinnotes:L7`(2), `eq:L37` with `O(a^{-1/13})` and Poisson convolution):**
unconditionally (no `SpinZEnclosures`), for fixed `C₁, C_* > 0`, there exist `a₀ ≥ 2`,
`C_rem > 0`, `C_13 > 0` such that for all `a ≥ a₀`, `j ≤ J_2(a)`, real `u ∈ [-L_n, 0]`
(`L_n = a^{1/6}`), either slit face `ζ = ±i v` (from `airyZeta_realBand_slitFace`, so `-i v` gives
`p4Slit v` and `+i v = airyZeta a Δ_j u`), and all `qt : ℂ` with `‖qt‖ ≤ 6`:
(i) `‖R_j(qt; u)‖ ≤ C_rem a^{-1/3} (λ_j² |u| + λ_j |u|^{3/2})`;
(ii) `‖R_j(qt; u)‖ ≤ C_13 a^{-1/13}`;
(iii) the normalized forward coefficients `q_0^m e^{-a Δ_j h_4} m_m` are the exact convolution of
      `p_k(λ_j |u|)` with the Taylor coefficients of `exp(R_j)`. -/
theorem spinZ_L7_part2 {C1 Cstar : ℝ} (hC1 : 0 < C1) (hCstar : 0 < Cstar) :
    ∃ a₀ Crem C13 : ℝ, 2 ≤ a₀ ∧ 0 < Crem ∧ 0 < C13 ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {j : ℕ}, j ≤ airyJ2 C1 Cstar a →
      ∀ {u : ℝ}, u ∈ Icc (-airyLn a) 0 →
      let Δ := (j : ℝ) / (2 * a)
      let bt := btOf kappaStar Δ
      let x := √(bt ^ 2 + (airyScale a / (4 * a)) * (-u))
      let v := √(Real.sinh (π * x) ^ 2 - aOfBt bt) / Real.cosh (π * x)
      ∀ {ζ : ℂ}, (ζ = Complex.I * (v : ℂ) ∨ ζ = -Complex.I * (v : ℂ)) →
        (∀ {qt : ℂ}, ‖qt‖ ≤ 6 →
          ‖airyRem a j ζ (u : ℂ) qt‖ ≤
            Crem * a ^ (-(1 / 3 : ℝ)) * (airyLambda a j ^ 2 * |u| + airyLambda a j * |u| ^ (3 / 2 : ℝ)) ∧
          ‖airyRem a j ζ (u : ℂ) qt‖ ≤ C13 * a ^ (-(1 / 13 : ℝ))) ∧
        (∀ m : ℕ,
          (q0 : ℂ) ^ m * Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
              multCoeff (a * Δ) (p4DataHat ζ).P m =
            ∑ kl ∈ antidiagonal m,
              ((poissonCoeff (airyLambda a j * |u|) kl.1 : ℝ) : ℂ) *
                (iteratedDeriv kl.2 (fun qt => Complex.exp (airyRem a j ζ (u : ℂ) qt)) 0 /
                  (kl.2.factorial : ℂ))) := by
  obtain ⟨δ₀, ρ₀, Crem, hδ₀, hρ₀, hCrem, hDisc⟩ := spinZ_L7_part2_disc
  obtain ⟨a₁, CJ, ha₁2, hCJ, hJ2⟩ := airyJ2_div_two_a_le hC1 hCstar
  have hcg := cg_pos
  have hαC := airyAlphaConst_pos
  -- Bound `λ_j = (cg * airyAlphaConst) * a^{1/3} * Δ_j ≤ (cg * airyAlphaConst * CJ) * (log a)^{1/3}`.
  set δm : ℝ := min δ₀ (xiStar ^ 2 / 2) with hδm
  have hδm_pos : 0 < δm := lt_min hδ₀ (by have := xiStar_pos; positivity)
  set CL : ℝ := cg * airyAlphaConst * CJ with hCL
  have hCL_pos : 0 < CL := by positivity
  set a₀ : ℝ := max (max a₁ (Real.exp 1))
    (max ((2 * CJ / δm) ^ 6) ((1 / ρ₀) ^ 2)) with ha₀
  have ha₀2 : 2 ≤ a₀ := le_trans ha₁2 ((le_max_left _ _).trans (le_max_left _ _))
  set C13 : ℝ := Crem * (CL ^ 2 * (16 : ℝ) ^ (2 / 3 : ℝ) + CL * (52 : ℝ) ^ (1 / 3 : ℝ)) with hC13
  have hC13_pos : 0 < C13 := by positivity
  refine ⟨a₀, Crem, C13, ha₀2, hCrem, hC13_pos, ?_⟩
  intro a ha j hj u hu Δ bt x v ζ hζ_cases
  have ha1 : a₁ ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha
  have hae : Real.exp 1 ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
  have ha_ge1 : 1 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have hlog1 : 1 ≤ Real.log a := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) hae
  have hlog0 : 0 ≤ Real.log a := by linarith
  -- `Δ ≤ δm = min δ₀ (xiStar² / 2)`
  have hΔ_bd := hJ2 ha1 hj
  have hΔ_le_δm : Δ ≤ δm := by
    have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
      have := log_le_rpow_div ha_ge1 (by norm_num : (0 : ℝ) < 1 / 2); linarith
    have hlog_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
      norm_num at h1
      have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact h1.trans (mul_le_mul_of_nonneg_right h213 (by positivity))
    have h1 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (-(1 / 6 : ℝ)) := by
      have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)
          ≤ a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_13 (by positivity)
        _ = 2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
        _ = 2 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
    have h2 : (2 * CJ / δm) ^ 6 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
    have h3 : 2 * CJ / δm ≤ a ^ (1 / 6 : ℝ) := by
      calc 2 * CJ / δm = ((2 * CJ / δm) ^ 6) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : 2 * CJ * a ^ (-(1 / 6 : ℝ)) ≤ δm := by
      rw [Real.rpow_neg ha_pos.le]
      rw [div_le_iff₀ hδm_pos] at h3
      rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith
    calc Δ ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hΔ_bd
      _ = CJ * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ CJ * (2 * a ^ (-(1 / 6 : ℝ))) := mul_le_mul_of_nonneg_left h1 hCJ.le
      _ = 2 * CJ * a ^ (-(1 / 6 : ℝ)) := by ring
      _ ≤ δm := h4
  have hΔ_le_δ₀ : Δ ≤ δ₀ := hΔ_le_δm.trans (min_le_left _ _)
  have hΔx : Δ ≤ xiStar ^ 2 / 2 := hΔ_le_δm.trans (min_le_right _ _)
  -- `|u| ≤ L_n = a^{1/6}`, hence `a^{-2/3} ‖u‖ ≤ a^{-1/2} ≤ ρ₀` and `‖u‖ ≤ a^{2/3}`.
  have hu_abs : |u| ≤ a ^ (1 / 6 : ℝ) := by
    rw [abs_of_nonpos hu.2]; have := hu.1; unfold airyLn at this; linarith
  have hu_norm : ‖(u : ℂ)‖ = |u| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hu_rho : a ^ (-(2 / 3 : ℝ)) * ‖(u : ℂ)‖ ≤ ρ₀ := by
    rw [hu_norm]
    have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have h1 : a ^ (-(2 / 3 : ℝ)) * |u| ≤ a ^ (-(1 / 2 : ℝ)) := by
      calc a ^ (-(2 / 3 : ℝ)) * |u| ≤ a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) :=
            mul_le_mul_of_nonneg_left hu_abs (by positivity)
        _ = a ^ (-(1 / 2 : ℝ)) := hp
    have h2 : (1 / ρ₀) ^ 2 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
    have h3 : 1 / ρ₀ ≤ a ^ (1 / 2 : ℝ) := by
      calc 1 / ρ₀ = ((1 / ρ₀) ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : a ^ (-(1 / 2 : ℝ)) ≤ ρ₀ := by
      rw [Real.rpow_neg ha_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos ha_pos _) hρ₀]
      simpa [one_div] using h3
    exact h1.trans h4
  have hu_a23 : ‖(u : ℂ)‖ ≤ a ^ (2 / 3 : ℝ) := by
    rw [hu_norm]
    exact hu_abs.trans (Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num))
  -- Real-band slit-face facts
  have hfaces := airyZeta_realBand_slitFace (Δ := Δ) ha_pos hu.2
  have hζ_re_sq : 0 ≤ ζ.re ∧ ζ ^ 2 = chartSq bt ((bt : ℂ) - airyB a Δ (u : ℂ)) := by
    rcases hζ_cases with rfl | rfl
    · exact hfaces.2.2.2.2.2.1
    · exact hfaces.2.2.2.2.2.2
  obtain ⟨hw, hq_disc⟩ := hDisc ha_ge1 hΔ_le_δ₀ hu_rho hu_a23 hζ_re_sq.1 hζ_re_sq.2
  -- Bound `λ_j ≤ CL * (log a)^{1/3}`
  have hlam_bd : airyLambda a j ≤ CL * (Real.log a) ^ (1 / 3 : ℝ) := by
    have h1 := airyDelta_eq_lambda ha_pos j
    have hlam_eq : airyLambda a j = cg * airyAlphaConst * a ^ (1 / 3 : ℝ) * Δ := by
      have hp : a ^ (1 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add ha_pos]; norm_num
      have hne : cg * airyAlphaConst ≠ 0 := (mul_pos hcg hαC).ne'
      calc airyLambda a j
          = cg * airyAlphaConst * a ^ (1 / 3 : ℝ) *
              ((cg * airyAlphaConst)⁻¹ * a ^ (-(1 / 3 : ℝ)) * airyLambda a j) := by
              rw [show cg * airyAlphaConst * a ^ (1 / 3 : ℝ) *
                ((cg * airyAlphaConst)⁻¹ * a ^ (-(1 / 3 : ℝ)) * airyLambda a j) =
                (cg * airyAlphaConst * (cg * airyAlphaConst)⁻¹) *
                (a ^ (1 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ))) * airyLambda a j by ring,
                mul_inv_cancel₀ hne, hp, one_mul, one_mul]
        _ = cg * airyAlphaConst * a ^ (1 / 3 : ℝ) * Δ := by rw [← h1]
    rw [hlam_eq, hCL]
    have hp : a ^ (1 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add ha_pos]; norm_num
    calc cg * airyAlphaConst * a ^ (1 / 3 : ℝ) * Δ
        ≤ cg * airyAlphaConst * a ^ (1 / 3 : ℝ) *
            (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hΔ_bd (by positivity)
      _ = cg * airyAlphaConst * CJ * (a ^ (1 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ))) *
            (Real.log a) ^ (1 / 3 : ℝ) := by ring
      _ = cg * airyAlphaConst * CJ * (Real.log a) ^ (1 / 3 : ℝ) := by rw [hp, mul_one]
  -- Bound `a^{-1/3} (λ_j² |u| + λ_j |u|^{3/2}) ≤ (CL² 16^{2/3} + CL 52^{1/3}) a^{-1/13}`.
  have h13_bound : a ^ (-(1 / 3 : ℝ)) * (airyLambda a j ^ 2 * |u| + airyLambda a j * |u| ^ (3 / 2 : ℝ)) ≤
      (CL ^ 2 * (16 : ℝ) ^ (2 / 3 : ℝ) + CL * (52 : ℝ) ^ (1 / 3 : ℝ)) * a ^ (-(1 / 13 : ℝ)) := by
    have hlam0 := airyLambda_nonneg ha_pos j
    -- First term: `a^{-1/3} λ_j² |u| ≤ CL² a^{-1/6} (log a)^{2/3} ≤ CL² 16^{2/3} a^{-1/8} ≤ CL² 16^{2/3} a^{-1/13}`
    have ht1 : a ^ (-(1 / 3 : ℝ)) * (airyLambda a j ^ 2 * |u|) ≤
        CL ^ 2 * (16 : ℝ) ^ (2 / 3 : ℝ) * a ^ (-(1 / 13 : ℝ)) := by
      have hlam2 : airyLambda a j ^ 2 ≤ CL ^ 2 * (Real.log a) ^ (2 / 3 : ℝ) := by
        have h1 := pow_le_pow_left₀ hlam0 hlam_bd 2
        have h2 : ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 = (Real.log a) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0]; norm_num
        calc airyLambda a j ^ 2 ≤ (CL * (Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := h1
          _ = CL ^ 2 * ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by ring
          _ = CL ^ 2 * (Real.log a) ^ (2 / 3 : ℝ) := by rw [h2]
      have hlog16 : Real.log a ≤ 16 * a ^ (1 / 16 : ℝ) := by
        have := log_le_rpow_div ha_ge1 (by norm_num : (0 : ℝ) < 1 / 16); linarith
      have hlog23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ (16 : ℝ) ^ (2 / 3 : ℝ) * a ^ (1 / 24 : ℝ) := by
        have h1 := Real.rpow_le_rpow hlog0 hlog16 (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
        norm_num at h1; exact h1
      have hp1 : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      have hp2 : a ^ (-(1 / 6 : ℝ)) * a ^ (1 / 24 : ℝ) = a ^ (-(1 / 8 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      have hpow_le : a ^ (-(1 / 8 : ℝ)) ≤ a ^ (-(1 / 13 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num)
      calc a ^ (-(1 / 3 : ℝ)) * (airyLambda a j ^ 2 * |u|)
          ≤ a ^ (-(1 / 3 : ℝ)) * ((CL ^ 2 * (Real.log a) ^ (2 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by
            gcongr
        _ = CL ^ 2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) := by ring
        _ = CL ^ 2 * a ^ (-(1 / 6 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) := by rw [hp1]
        _ ≤ CL ^ 2 * a ^ (-(1 / 6 : ℝ)) * ((16 : ℝ) ^ (2 / 3 : ℝ) * a ^ (1 / 24 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog23 (by positivity)
        _ = CL ^ 2 * (16 : ℝ) ^ (2 / 3 : ℝ) * (a ^ (-(1 / 6 : ℝ)) * a ^ (1 / 24 : ℝ)) := by ring
        _ = CL ^ 2 * (16 : ℝ) ^ (2 / 3 : ℝ) * a ^ (-(1 / 8 : ℝ)) := by rw [hp2]
        _ ≤ CL ^ 2 * (16 : ℝ) ^ (2 / 3 : ℝ) * a ^ (-(1 / 13 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    -- Second term: `a^{-1/3} λ_j |u|^{3/2} ≤ CL a^{-1/12} (log a)^{1/3} ≤ CL 52^{1/3} a^{-1/13}`
    have ht2 : a ^ (-(1 / 3 : ℝ)) * (airyLambda a j * |u| ^ (3 / 2 : ℝ)) ≤
        CL * (52 : ℝ) ^ (1 / 3 : ℝ) * a ^ (-(1 / 13 : ℝ)) := by
      have hu32 : |u| ^ (3 / 2 : ℝ) ≤ a ^ (1 / 4 : ℝ) := by
        have h1 := Real.rpow_le_rpow (abs_nonneg u) hu_abs (by norm_num : (0 : ℝ) ≤ 3 / 2)
        rw [← Real.rpow_mul ha_pos.le] at h1; norm_num at h1; exact h1
      have hlog52 : Real.log a ≤ 52 * a ^ (1 / 52 : ℝ) := by
        have := log_le_rpow_div ha_ge1 (by norm_num : (0 : ℝ) < 1 / 52); linarith
      have hlog13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ (52 : ℝ) ^ (1 / 3 : ℝ) * a ^ (1 / 156 : ℝ) := by
        have h1 := Real.rpow_le_rpow hlog0 hlog52 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
        norm_num at h1; exact h1
      have hp1 : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 4 : ℝ) = a ^ (-(1 / 12 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      have hp2 : a ^ (-(1 / 12 : ℝ)) * a ^ (1 / 156 : ℝ) = a ^ (-(1 / 13 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      calc a ^ (-(1 / 3 : ℝ)) * (airyLambda a j * |u| ^ (3 / 2 : ℝ))
          ≤ a ^ (-(1 / 3 : ℝ)) * ((CL * (Real.log a) ^ (1 / 3 : ℝ)) * a ^ (1 / 4 : ℝ)) := by
            gcongr
        _ = CL * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 4 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := by ring
        _ = CL * a ^ (-(1 / 12 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := by rw [hp1]
        _ ≤ CL * a ^ (-(1 / 12 : ℝ)) * ((52 : ℝ) ^ (1 / 3 : ℝ) * a ^ (1 / 156 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog13 (by positivity)
        _ = CL * (52 : ℝ) ^ (1 / 3 : ℝ) * (a ^ (-(1 / 12 : ℝ)) * a ^ (1 / 156 : ℝ)) := by ring
        _ = CL * (52 : ℝ) ^ (1 / 3 : ℝ) * a ^ (-(1 / 13 : ℝ)) := by rw [hp2]
    linarith
  refine ⟨fun {qt} hqt => ?_, fun m => spinZ_L7_part2_poisson_convolution hu.2 j hw m⟩
  have h1 := (hq_disc hqt).2
  rw [hu_norm] at h1
  refine ⟨h1, h1.trans ?_⟩
  rw [hC13]
  have h2 := mul_le_mul_of_nonneg_left h13_bound hCrem.le
  linarith

/-! ### Cauchy coefficient bounds for downstream L.7(3)–(5) -/

private lemma norm_exp_sub_one_le_mul_exp (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  -- Use `Complex.exp_eq_exp_ℂ` and the power series `exp z - 1 = ∑_{n≥0} z^{n+1} / (n+1)!`.
  -- Elementary integral / MVT proof on the line segment `[0, 1] → t • z`:
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * z)) (z * Complex.exp ((t : ℂ) * z)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      have := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
      simpa using this
    simpa [mul_comm] using h1.cexp
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖z * Complex.exp ((t : ℂ) * z)‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * z).re ≤ ‖z‖ := by
      calc ((t : ℂ) * z).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
        _ = t * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
        _ = ‖z‖ := one_mul _
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hre) (norm_nonneg z)
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun s : ℝ => Complex.exp ((s : ℂ) * z)) (s := Icc (0 : ℝ) 1) (C := ‖z‖ * Real.exp ‖z‖)
    (fun t ht => (hd t ht).differentiableAt)
    (fun t ht => by rw [(hd t ht).deriv]; exact hbd t ht)
    (convex_Icc 0 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa using hm

/-- **Cauchy bound at `|q| = 3/2` for forward and inverse normalized coefficients**
(`spinnotes:L7`(2) proof end, lines 882–883, and L.7(4) lines 1011–1012):
there exist `δ₀, ρ₀, C > 0` such that for all `a > 0`, `j : ℕ` with `Δ_j = j/(2a) ≤ δ₀`,
`u : ℂ` with `a^{-2/3} ‖u‖ ≤ ρ₀`, and any `ζ` with `0 ≤ Re ζ` and
`ζ² = chartSq b_t (b_t - airyB a Δ_j u)`:
`|e^{∓ a Δ_j h_4(ζ)} m_m^{(±1)}(ζ)| ≤ (3/2)^{-m} exp(C λ_j ‖u‖)`. -/
theorem spinZ_L7_part2_cauchy_three_halves : ∃ δ₀ ρ₀ C : ℝ, 0 < δ₀ ∧ 0 < ρ₀ ∧ 0 < C ∧
    ∀ {a : ℝ}, 0 < a → ∀ {j : ℕ}, (j : ℝ) / (2 * a) ≤ δ₀ →
    ∀ {u ζ : ℂ}, a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ ρ₀ → 0 ≤ ζ.re →
      ζ ^ 2 = chartSq (btOf kappaStar ((j : ℝ) / (2 * a)))
        ((btOf kappaStar ((j : ℝ) / (2 * a)) : ℂ) - airyB a ((j : ℝ) / (2 * a)) u) →
      ∀ m : ℕ,
        ‖Complex.exp (-((a * ((j : ℝ) / (2 * a)) : ℝ) : ℂ) * (p4DataHat ζ).h) *
            multCoeff (a * ((j : ℝ) / (2 * a))) (p4DataHat ζ).P m‖ ≤
          (3 / 2 : ℝ)⁻¹ ^ m * Real.exp (C * airyLambda a j * ‖u‖) ∧
        ‖Complex.exp (((a * ((j : ℝ) / (2 * a)) : ℝ) : ℂ) * (p4DataHat ζ).h) *
            multCoeff (-(a * ((j : ℝ) / (2 * a)))) (p4DataHat ζ).P m‖ ≤
          (3 / 2 : ℝ)⁻¹ ^ m * Real.exp (C * airyLambda a j * ‖u‖) := by
  obtain ⟨δj, Cj, hδj, hCj, hJet⟩ := p4_tip_jet
  obtain ⟨δK, Kinv, hδK, hKinv, hCost⟩ := p4_tip_inversion_cost
  obtain ⟨Cη, hCη, hEta⟩ := airyChartEta_bound
  have hαC := airyAlphaConst_pos
  have hcg := cg_pos
  set δm : ℝ := min δj δK with hδm
  have hδm_pos : 0 < δm := lt_min hδj hδK
  set δ₀ : ℝ := min (xiStar ^ 2 / 2) (1 / (4 * Cη)) with hδ₀
  set ρ₀ : ℝ := min (min airyChartRho0 (1 / (4 * Cη))) (δm ^ 2 / (2 * airyAlphaConst)) with hρ₀
  set C : ℝ := 3 / 2 * Kinv / cg + 1 with hCdef
  refine ⟨δ₀, ρ₀, C, lt_min (by have := xiStar_pos; positivity) (by positivity),
    lt_min (lt_min airyChartRho0_pos (by positivity)) (by positivity), by positivity, ?_⟩
  intro a ha j hΔ u ζ hu_rho hζre hζsq m
  set Δ := (j : ℝ) / (2 * a) with hΔdef
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔx : Δ ≤ xiStar ^ 2 / 2 := hΔ.trans (min_le_left _ _)
  have hΔη : Δ ≤ 1 / (4 * Cη) := hΔ.trans (min_le_right _ _)
  have hu_ch : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0 :=
    hu_rho.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hu_η : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 1 / (4 * Cη) :=
    hu_rho.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hu_δm : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ δm ^ 2 / (2 * airyAlphaConst) :=
    hu_rho.trans (min_le_right _ _)
  have hη_half : ‖airyChartEta a Δ u‖ ≤ 1 / 2 := by
    have h1 := hEta ha hΔ0 hΔx hu_ch
    have h2 : Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) ≤ Cη * (1 / (4 * Cη) + 1 / (4 * Cη)) :=
      mul_le_mul_of_nonneg_left (by linarith) hCη.le
    have h3 : Cη * (1 / (4 * Cη) + 1 / (4 * Cη)) = 1 / 2 := by field_simp [hCη.ne']; ring
    linarith
  obtain ⟨hζ_sq, _⟩ := airyZeta_norm_sq_le_of_sq ha hΔ0 hΔx hu_ch hη_half hζsq
  have hζ_le_δm : ‖ζ‖ ≤ δm := by
    have h1 : ‖ζ‖ ^ 2 ≤ δm ^ 2 := by
      calc ‖ζ‖ ^ 2 ≤ 3 / 2 * airyAlpha a * ‖u‖ := hζ_sq
        _ = 3 / 2 * airyAlphaConst * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
              rw [airyAlpha_eq_const ha]; ring
        _ ≤ 3 / 2 * airyAlphaConst * (δm ^ 2 / (2 * airyAlphaConst)) :=
              mul_le_mul_of_nonneg_left hu_δm (by positivity)
        _ = 3 / 4 * δm ^ 2 := by field_simp [hαC.ne']; ring
        _ ≤ δm ^ 2 := by nlinarith [sq_nonneg δm]
    exact le_of_sq_le_sq h1 hδm_pos.le
  have hw : ‖(p4DataHat ζ).w‖ ≤ 1 / 2 := (hJet ζ hζre (hζ_le_δm.trans (min_le_left _ _))).1
  have hPdiff : DifferentiableOn ℂ (p4DataHat ζ).P (ball 0 2) := fun q hq => by
    rw [mem_ball_zero_iff] at hq
    exact ((p4DataHat ζ).differentiableAt_P (by
      rw [norm_mul]; nlinarith [norm_nonneg (p4DataHat ζ).w, norm_nonneg q])).differentiableWithinAt
  have hbound_exp : ∀ q : ℂ, ‖q‖ ≤ 3 / 2 →
      ‖((a * Δ : ℝ) : ℂ) * ((p4DataHat ζ).P q - (p4DataHat ζ).h)‖ ≤ C * airyLambda a j * ‖u‖ := by
    intro q hq
    have h1 := hCost ζ hζre (hζ_le_δm.trans (min_le_right _ _)) q hq Δ hΔ0
    have haΔ_eq : a * Δ = airyLambda a j / (cg * airyAlpha a) := by
      rw [hΔdef, ← airy_linear_coeff_eq ha j]
      have : cg * airyAlpha a ≠ 0 := (mul_pos hcg (airyAlpha_pos ha)).ne'
      field_simp [hcg.ne', (airyAlpha_pos ha).ne']
    have hαpos := airyAlpha_pos ha
    calc ‖((a * Δ : ℝ) : ℂ) * ((p4DataHat ζ).P q - (p4DataHat ζ).h)‖
        = a * ‖(Δ : ℂ) * ((p4DataHat ζ).P q - (p4DataHat ζ).h)‖ := by
            rw [show ((a * Δ : ℝ) : ℂ) * ((p4DataHat ζ).P q - (p4DataHat ζ).h) =
              (a : ℂ) * ((Δ : ℂ) * ((p4DataHat ζ).P q - (p4DataHat ζ).h)) by push_cast; ring,
              norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      _ ≤ a * (Kinv * Δ * ‖ζ‖ ^ 2) := mul_le_mul_of_nonneg_left h1 ha.le
      _ = Kinv * (a * Δ) * ‖ζ‖ ^ 2 := by ring
      _ ≤ Kinv * (a * Δ) * (3 / 2 * airyAlpha a * ‖u‖) :=
            mul_le_mul_of_nonneg_left hζ_sq (by positivity)
      _ = (3 / 2 * Kinv / cg) * airyLambda a j * ‖u‖ := by
            rw [haΔ_eq]; field_simp [hcg.ne', hαpos.ne']
      _ ≤ C * airyLambda a j * ‖u‖ := by
            have hnn : 0 ≤ airyLambda a j * ‖u‖ := mul_nonneg (airyLambda_nonneg ha j) (norm_nonneg u)
            rw [hCdef]; nlinarith
  -- Apply Cauchy on `sphere 0 (3 / 2)` for both signs `s ∈ {1, -1}`.
  have hcauchy_sign : ∀ s : ℝ, |s| = 1 →
      ‖Complex.exp (-(((s * (a * Δ)) : ℝ) : ℂ) * (p4DataHat ζ).h) *
          multCoeff (s * (a * Δ)) (p4DataHat ζ).P m‖ ≤
        (3 / 2 : ℝ)⁻¹ ^ m * Real.exp (C * airyLambda a j * ‖u‖) := by
    intro s hs
    set F : ℂ → ℂ := fun q =>
      Complex.exp (-(((s * (a * Δ)) : ℝ) : ℂ) * (p4DataHat ζ).h) *
        Complex.exp ((((s * (a * Δ)) : ℝ) : ℂ) * (p4DataHat ζ).P q)
    have hF_diff : DiffContOnCl ℂ F (ball (0 : ℂ) (3 / 2)) := by
      have hsub : closedBall (0 : ℂ) (3 / 2) ⊆ ball (0 : ℂ) 2 := closedBall_subset_ball (by norm_num)
      refine ((hPdiff.mono hsub).const_mul _ |>.cexp.const_mul _).diffContOnCl_ball le_rfl
    have hF_bd : ∀ q ∈ sphere (0 : ℂ) (3 / 2), ‖F q‖ ≤ Real.exp (C * airyLambda a j * ‖u‖) := by
      intro q hq
      have hqn : ‖q‖ = 3 / 2 := by simpa using hq
      dsimp only [F]
      rw [← Complex.exp_add, Complex.norm_exp]
      apply Real.exp_le_exp.2
      refine (Complex.re_le_norm _).trans ?_
      have he : -(((s * (a * Δ)) : ℝ) : ℂ) * (p4DataHat ζ).h +
          (((s * (a * Δ)) : ℝ) : ℂ) * (p4DataHat ζ).P q =
          (s : ℂ) * (((a * Δ : ℝ) : ℂ) * ((p4DataHat ζ).P q - (p4DataHat ζ).h)) := by
        push_cast; ring
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, hs, one_mul]
      exact hbound_exp q hqn.le
    have hC_est := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
      (by norm_num : (0 : ℝ) < 3 / 2) hF_diff hF_bd
    have hF_iter : iteratedDeriv m F 0 / (m.factorial : ℂ) =
        Complex.exp (-(((s * (a * Δ)) : ℝ) : ℂ) * (p4DataHat ζ).h) *
          multCoeff (s * (a * Δ)) (p4DataHat ζ).P m := by
      dsimp only [F]; rw [iteratedDeriv_const_mul_field]; unfold multCoeff; ring
    rw [← hF_iter, norm_div]
    have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hfn : ‖(m.factorial : ℂ)‖ = m.factorial := by simp
    rw [hfn, div_le_iff₀ hfac]
    calc ‖iteratedDeriv m F 0‖
        ≤ m.factorial * Real.exp (C * airyLambda a j * ‖u‖) / (3 / 2 : ℝ) ^ m := hC_est
      _ = (3 / 2 : ℝ)⁻¹ ^ m * Real.exp (C * airyLambda a j * ‖u‖) * m.factorial := by
            rw [inv_pow]; field_simp
  refine ⟨?_, ?_⟩
  · simpa using hcauchy_sign 1 (by norm_num)
  · simpa using hcauchy_sign (-1) (by norm_num)

/-- **Cauchy bound at `|qt| = 6` for the remainder coefficients `r_{j,ℓ}` of `exp(R_j) - 1`**
(`spinnotes:L7`(3), line 1074): if `‖(p4DataHat ζ).w‖ ≤ 1/2` and `‖airyRem a j ζ u qt‖ ≤ M_R`
for all `‖qt‖ = 6`, then every Taylor coefficient `ℓ` of `qt ↦ exp(R_j(qt; u)) - 1` satisfies
`‖r_{j,ℓ}‖ ≤ 6^{-ℓ} M_R exp(M_R)`. -/
theorem spinZ_L7_part2_cauchy_rem {a M_R : ℝ} (hM : 0 ≤ M_R) (j : ℕ) {ζ u : ℂ}
    (hw : ‖(p4DataHat ζ).w‖ ≤ 1 / 2)
    (hrem : ∀ qt : ℂ, ‖qt‖ = 6 → ‖airyRem a j ζ u qt‖ ≤ M_R) (ℓ : ℕ) :
    ‖iteratedDeriv ℓ (fun qt => Complex.exp (airyRem a j ζ u qt) - 1) 0 / (ℓ.factorial : ℂ)‖ ≤
      (6 : ℝ)⁻¹ ^ ℓ * (M_R * Real.exp M_R) := by
  have hPdiff : DifferentiableOn ℂ (fun qt => (p4DataHat ζ).P ((q0 : ℂ) * qt)) (ball 0 7) := by
    intro qt hqt
    rw [mem_ball_zero_iff] at hqt
    have hwq : ‖(p4DataHat ζ).w * ((q0 : ℂ) * qt)‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q0_pos]
      have h1 : q0 * ‖qt‖ < 7 * q0 := by linarith [mul_lt_mul_of_pos_left hqt q0_pos]
      have h2 : 7 * q0 ≤ 7 / 4 := by linarith [six_mul_q0_le]
      nlinarith [norm_nonneg (p4DataHat ζ).w, norm_nonneg qt, q0_pos]
    exact (((p4DataHat ζ).differentiableAt_P hwq).comp qt
      ((differentiableAt_const _).mul differentiableAt_id)).differentiableWithinAt
  have hG_diff : DiffContOnCl ℂ (fun qt => Complex.exp (airyRem a j ζ u qt) - 1) (ball 0 6) := by
    have hsub : closedBall (0 : ℂ) 6 ⊆ ball (0 : ℂ) 7 := closedBall_subset_ball (by norm_num)
    have hR : DifferentiableOn ℂ (airyRem a j ζ u) (closedBall 0 6) := by
      unfold airyRem
      exact (((differentiableOn_const _).mul ((hPdiff.mono hsub).sub (differentiableOn_const _))).sub
        ((differentiableOn_const _).mul (differentiableOn_id.sub (differentiableOn_const _))))
    exact (hR.cexp.sub (differentiableOn_const _)).diffContOnCl_ball le_rfl
  have hG_bd : ∀ qt ∈ sphere (0 : ℂ) 6,
      ‖Complex.exp (airyRem a j ζ u qt) - 1‖ ≤ M_R * Real.exp M_R := by
    intro qt hqt
    have hn : ‖qt‖ = 6 := by simpa using hqt
    have h1 := norm_exp_sub_one_le_mul_exp (airyRem a j ζ u qt)
    have h2 := hrem qt hn
    exact h1.trans (mul_le_mul h2 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le hM)
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le ℓ
    (by norm_num : (0 : ℝ) < 6) hG_diff hG_bd
  rw [norm_div]
  have hfac : (0 : ℝ) < ℓ.factorial := by exact_mod_cast Nat.factorial_pos ℓ
  have hfn : ‖(ℓ.factorial : ℂ)‖ = ℓ.factorial := by simp
  rw [hfn, div_le_iff₀ hfac]
  calc ‖iteratedDeriv ℓ (fun qt => Complex.exp (airyRem a j ζ u qt) - 1) 0‖
      ≤ ℓ.factorial * (M_R * Real.exp M_R) / (6 : ℝ) ^ ℓ := hC
    _ = (6 : ℝ)⁻¹ ^ ℓ * (M_R * Real.exp M_R) * ℓ.factorial := by rw [inv_pow]; field_simp

/-- **Cauchy bound at `|q| = 6 q_0` for normalized inverse coefficients** (`spinnotes:L7`(4),
line 1121): there exists `δ_6 > 0` such that for all `a ≥ 0`, `Δ ≥ 0`, `ζ : ℂ` with `0 ≤ Re ζ`
and `‖ζ‖ ≤ δ_6`, and every `k : ℕ`:
`‖q_0^k e^{a Δ h_4(ζ)} m_k^{(-1)}(ζ)‖ ≤ 6^{-k} exp(8 a Δ ‖ζ‖²)`.
Uses `c_g < 1` (`cg_lt_one`) and `|q/q_0 - 1| ≤ 7`, absorbing the `O(‖ζ‖³)` jet error into `8 - 7 c_g > 1`. -/
theorem spinZ_L7_part2_cauchy_six_q0 : ∃ δ6 : ℝ, 0 < δ6 ∧
    ∀ {a Δ : ℝ}, 0 ≤ a → 0 ≤ Δ → ∀ {ζ : ℂ}, 0 ≤ ζ.re → ‖ζ‖ ≤ δ6 → ∀ k : ℕ,
      ‖(q0 : ℂ) ^ k * Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
          multCoeff (-(a * Δ)) (p4DataHat ζ).P k‖ ≤
        (6 : ℝ)⁻¹ ^ k * Real.exp (8 * a * Δ * ‖ζ‖ ^ 2) := by
  obtain ⟨δj, Cj, hδj, hCj, hJet⟩ := p4_tip_jet
  have hcg1 : cg < 1 := cg_lt_one
  set δ6 : ℝ := min δj ((8 - 7 * cg) / (Cj + 1)) with hδ6
  have hδ6_pos : 0 < δ6 := lt_min hδj (div_pos (by linarith) (by positivity))
  refine ⟨δ6, hδ6_pos, ?_⟩
  intro a Δ ha hΔ ζ hζre hζ k
  obtain ⟨hw, hJet_q⟩ := hJet ζ hζre (hζ.trans (min_le_left _ _))
  set F : ℂ → ℂ := fun qt =>
    Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
      Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).P ((q0 : ℂ) * qt))
  have hPdiff : DifferentiableOn ℂ (fun qt => (p4DataHat ζ).P ((q0 : ℂ) * qt)) (ball 0 7) := by
    intro qt hqt
    rw [mem_ball_zero_iff] at hqt
    have hwq : ‖(p4DataHat ζ).w * ((q0 : ℂ) * qt)‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q0_pos]
      have h1 : q0 * ‖qt‖ < 7 * q0 := by linarith [mul_lt_mul_of_pos_left hqt q0_pos]
      have h2 : 7 * q0 ≤ 7 / 4 := by linarith [six_mul_q0_le]
      nlinarith [norm_nonneg (p4DataHat ζ).w, norm_nonneg qt, q0_pos]
    exact (((p4DataHat ζ).differentiableAt_P hwq).comp qt
      ((differentiableAt_const _).mul differentiableAt_id)).differentiableWithinAt
  have hF_diff : DiffContOnCl ℂ F (ball (0 : ℂ) 6) := by
    have hsub : closedBall (0 : ℂ) 6 ⊆ ball (0 : ℂ) 7 := closedBall_subset_ball (by norm_num)
    exact ((hPdiff.mono hsub).const_mul _ |>.cexp.const_mul _).diffContOnCl_ball le_rfl
  have hF_bd : ∀ qt ∈ sphere (0 : ℂ) 6, ‖F qt‖ ≤ Real.exp (8 * a * Δ * ‖ζ‖ ^ 2) := by
    intro qt hqt
    have hqtn : ‖qt‖ = 6 := by simpa using hqt
    have hq_norm : ‖(q0 : ℂ) * qt‖ ≤ 3 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q0_pos, hqtn]
      linarith [six_mul_q0_le]
    have hPjet := (hJet_q ((q0 : ℂ) * qt) hq_norm).2
    have hq0ne : (q0 : ℂ) ≠ 0 := by exact_mod_cast q0_pos.ne'
    rw [mul_div_cancel_left₀ qt hq0ne] at hPjet
    have hqt1 : ‖qt - 1‖ ≤ 7 := by
      have := norm_sub_le qt 1; rw [norm_one] at this; linarith
    have hdiff_le : ‖(p4DataHat ζ).P ((q0 : ℂ) * qt) - (p4DataHat ζ).h‖ ≤ 8 * ‖ζ‖ ^ 2 := by
      have htri := norm_sub_le
        ((p4DataHat ζ).P ((q0 : ℂ) * qt) - (p4DataHat ζ).h + (cg : ℂ) * ζ ^ 2 * (qt - 1))
        ((cg : ℂ) * ζ ^ 2 * (qt - 1))
      rw [add_sub_cancel_right] at htri
      have hlead : ‖(cg : ℂ) * ζ ^ 2 * (qt - 1)‖ ≤ 7 * cg * ‖ζ‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos cg_pos]
        have := mul_le_mul_of_nonneg_left hqt1 (by have := cg_pos; positivity : 0 ≤ cg * ‖ζ‖ ^ 2)
        linarith
      have hCζ : Cj * ‖ζ‖ ≤ 8 - 7 * cg := by
        have h1 : ‖ζ‖ ≤ (8 - 7 * cg) / (Cj + 1) := hζ.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h1
        nlinarith [norm_nonneg ζ]
      have hcub : Cj * ‖ζ‖ ^ 3 ≤ (8 - 7 * cg) * ‖ζ‖ ^ 2 := by
        have : Cj * ‖ζ‖ ^ 3 = (Cj * ‖ζ‖) * ‖ζ‖ ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hCζ (sq_nonneg _)
      linarith
    dsimp only [F]
    rw [← Complex.exp_add, Complex.norm_exp]
    apply Real.exp_le_exp.2
    refine (Complex.re_le_norm _).trans ?_
    have he : ((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h +
        -((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).P ((q0 : ℂ) * qt) =
        -((a * Δ : ℝ) : ℂ) * ((p4DataHat ζ).P ((q0 : ℂ) * qt) - (p4DataHat ζ).h) := by ring
    rw [he, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left hdiff_le (by positivity : 0 ≤ a * Δ)
    linarith
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by norm_num : (0 : ℝ) < 6) hF_diff hF_bd
  have hPdiff_base : DifferentiableOn ℂ (p4DataHat ζ).P (ball 0 2) := fun q hq => by
    rw [mem_ball_zero_iff] at hq
    exact ((p4DataHat ζ).differentiableAt_P (by
      rw [norm_mul]; nlinarith [norm_nonneg (p4DataHat ζ).w, norm_nonneg q])).differentiableWithinAt
  have hF_iter : iteratedDeriv k F 0 / (k.factorial : ℂ) =
      (q0 : ℂ) ^ k * Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
        multCoeff (-(a * Δ)) (p4DataHat ζ).P k := by
    have hF_eq : F = fun qt => Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
        Complex.exp (((-(a * Δ) : ℝ) : ℂ) * (p4DataHat ζ).P ((q0 : ℂ) * qt)) := by
      funext qt; dsimp only [F]; push_cast; rfl
    rw [hF_eq]
    exact taylorCoeff0_exp_mul_rescale (by norm_num : (0 : ℝ) < 2) hPdiff_base k
  rw [← hF_iter, norm_div]
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfn : ‖(k.factorial : ℂ)‖ = k.factorial := by simp
  rw [hfn, div_le_iff₀ hfac]
  calc ‖iteratedDeriv k F 0‖
      ≤ k.factorial * Real.exp (8 * a * Δ * ‖ζ‖ ^ 2) / (6 : ℝ) ^ k := hC
    _ = (6 : ℝ)⁻¹ ^ k * Real.exp (8 * a * Δ * ‖ζ‖ ^ 2) * k.factorial := by rw [inv_pow]; field_simp

/-! ### Guard checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.critical_slit_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms critical_slit_witnesses

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.airyPotV_le_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyPotV_le_of_witness

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_part1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_part1

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_part2_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_part2_disc

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_part2_poisson_convolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_part2_poisson_convolution

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_part2_poisson_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_part2_poisson_split

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_part2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_part2

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_part2_cauchy_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_part2_cauchy_three_halves

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_part2_cauchy_rem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_part2_cauchy_rem

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_part2_cauchy_six_q0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_part2_cauchy_six_q0

/-- **`spinnotes:L7`(1), `eq:L34`**, from the enclosure inputs only (`slitNearTipCapHyp_holds`). -/
theorem spinZ_L7_part1_of_enclosures (E_enc : SpinZEnclosures) {K2 C1 Cstar : ℝ}
    (hK2 : 0 < K2) (hC1 : 0 < C1) (hCstar : 0 < Cstar) :
    ∃ a₀ C v₁ Ccap : ℝ, 2 ≤ a₀ ∧ 0 < C ∧ 0 < v₁ ∧ v₁ ≤ 1 / 2 ∧ 0 ≤ Ccap ∧
      (∀ {a : ℝ}, a₀ ≤ a → ∀ {j : ℕ}, j ≤ airyJ2 C1 Cstar a →
        let Δ := (j : ℝ) / (2 * a)
        ∃ E S : ℝ → ℝ, CriticalSlitWitness Δ v₁ Ccap E S ∧
          ∀ {u : ℂ}, u ∈ Complex.slitPlane → ‖u‖ ≤ K2 * (Real.log a) ^ (2 / 3 : ℝ) →
            airyPotV a Δ E S u ≤
              -(4 / 3) * (csqrt u ^ 3).re - 40 * a * Δ ^ 2 * (airyZeta a Δ u).re +
              C * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) ∧
      Tendsto (fun a : ℝ => C * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) atTop (𝓝 0) :=
  spinZ_L7_part1 E_enc slitNearTipCapHyp_holds hK2 hC1 hCstar

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_part1_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_part1_of_enclosures

end FormalResearch.ModularBootstrap.Spin.SpinZ
