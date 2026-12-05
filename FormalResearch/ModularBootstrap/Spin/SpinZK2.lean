module

public import FormalResearch.ModularBootstrap.Spin.SpinZK1Slit

/-!
# SPIN-Z: Lemma K.2 — Zero-slack polynomial multipliers `P_{K, 0}` (`spinnotes:K2`, `eq:K18`)

Paper II, `CFT/modular_bootstrap/paper/spinning_integer_exact_slope.tex`, Lemma K.2 (`spinnotes:K2`),
display `eq:K18`, and parts (1)–(2):

For `K ≥ 2` and real polynomials `p_2, ..., p_K` of degree `d` (`coef : ℕ → ℕ → ℝ`), define the
zero-slack polynomial symbol on `{Re ζ ≥ 0} \ {±i}`:

`P_{K, 0}(q; ζ) = g_{1, 0}(ζ) q + ∑_{r = 2}^K g_{r, 0}(ζ) (q^r - r q_*(ζ)^{r - 1} q)`
`               = ∑_{r = 1}^K tilde g_{r, 0}(ζ) q^r`,

with `g_{1, 0}(ζ) = g1Hat ζ = (G_1 * bCothHat ζ - 2) * exp(FStarHat ζ)` and
`g_{r, 0}(ζ) = B(ζ)^3 * (1 - exp(-FStarHat ζ))^2 * p_r(τ(ζ))` (`r ≥ 2`), and
`h_{K, 0}(ζ) = P_{K, 0}(q_*(ζ); ζ)`, `W_{K, 0}(ζ) = ∑_{r = 1}^K ‖tilde g_{r, 0}(ζ)‖`.

This module proves **unconditionally** (with no `K1PosHyp` / `k1_pos` input anywhere):
1. **Exact identification with `P40Data` / `p40Fam`** (`SpinZEnclosures`) at `K = 4, d = 2, p40Coef`.
2. **Holomorphy, continuity, symmetry, regularity at `∞`, and cap growth `W = O(1 + R)` (`K.2`(1)):**
   - `pk0TildeG_differentiableOn`, `pk0H_differentiableOn` on `{Re ζ > 0}`;
   - `pk0TildeG_continuousOn`, `pk0H_continuousOn` on `{Re ζ ≥ 0} \ {±i}`;
   - finite limits at `∞` (`pk0TildeG_tendsto_infty`, `pk0H_tendsto_infty`);
   - corner decay `g_{r, 0}(ζ_{b_t}(R + i y)) = O((1 + R)⁻²)` (`r ≥ 2`, via `norm_one_sub_qsHat_corner_le`),
     global Wiener bound `pk0W_le_global`, vertical end-cap bound `pk0W_zetaB_le` (`O(1 + |Re b|)`
     uniformly in `b_t > 0`), strip-edge growth `pk0W_edge_le_edgeU0` / `pk0W_edge_le_edgeU`,
     slit growth `pk0W_slit_le_slitX_one`, and `‖h_{K, 0}‖ ≤ W_{K, 0}`.
3. **Multiplied slice, damped upper Poisson–Jensen, `eq:K14`, and inversion (`K.2`(1)):**
   - `pk0MultSlice`, `norm_pk0MultSlice_le`, `pk0MultSlice_neg`, `pk0MultSlice_conj`,
     `pk0MultSlice_differentiableOn`, `pk0MultSlice_damped_poissonJensen`,
     `pk0Edge_eqK14_majorant` / `pk0Edge_eqK14` / `pk0Edge_eqK14_paper` / `p40Fam_eqK14_majorant`,
     and `pk0MultSlice_inversion` (`isl:eq-H28`).
4. **Weighted slit `L¹` bound `eq:K15` with the radius-2 tail (`K.2`(1)):**
   - Reusing `summable_and_tsum_slit_envelope_le` from `SpinZK1Slit`, proves `pk0_eqK15_witness`,
     `pk0_eqK15_norm_witness`, `pk0_eqK15_of_cauchy` directly from `SpinZEnclosures.IsSlitMajCauchy`
     (only `ρ > 0` needed for polynomials), and `p40Fam_eqK15_of_cauchy` matching `k2_slit`.
5. **Analytic continuation on `|ζ| < 1`, tip vanishing to order `≥ 2`, and `O(Δ |ζ|²)` costs (`K.2`(2)):**
   - `bTip`, `bCothTip`, `FStarTip`, `pk0TildeGTip`, `pk0HTip` holomorphic on `Metric.ball 0 1`,
     agreeing with the global right-half-plane functions on `{Re ζ ≥ 0} ∩ Metric.ball 0 1`;
   - `pk0TildeGTip` (`1 ≤ r ≤ K`) and `pk0HTip` satisfy `f 0 = 0 ∧ deriv f 0 = 0` and
     `‖f ζ‖ ≤ C * ‖ζ‖²` on `closedBall 0 r₀` (`0 < r₀ < 1`);
   - Cauchy inversion at `|q| = 3 / 2` and reinstatement of `h` both cost `O(Δ |ζ|²)`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Finset Metric
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen

/-! ### Section 1: Zero-slack polynomial family `P_{K, 0}` (`eq:K18`) and `p40Fam` identification -/

/-- Real-coefficient polynomial `p_r(τ) = ∑_{i=0}^d coef r i * τ^i` in `P_{K, 0}` (`eq:K18`). -/
noncomputable def pk0Poly (d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) (τ : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (d + 1), (coef r i : ℂ) * τ ^ i

/-- Raw coefficient `g_{r, 0}(ζ)` of `P_{K, 0}` (`eq:K18`):
`g_{1, 0}(ζ) = (G_1 * bCothHat ζ - 2) * exp(FStarHat ζ)`,
`g_{r, 0}(ζ) = B(ζ)^3 * (1 - exp(-FStarHat ζ))^2 * p_r(τ(ζ))` for `r ≥ 2`. -/
noncomputable def pk0G (d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) (ζ : ℂ) : ℂ :=
  if r = 1 then g1Hat ζ
  else if 2 ≤ r then
    BC ζ ^ 3 * (1 - Complex.exp (-FStarHat ζ)) ^ 2 * pk0Poly d coef r (tauC ζ)
  else 0

/-- Monomial coefficient `tilde g_{r, 0}(ζ)` of `P_{K, 0}(q; ζ) = ∑_{r=1}^K tilde g_{r, 0}(ζ) q^r`
(`eq:K18`). -/
noncomputable def pk0TildeG (K d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) (ζ : ℂ) : ℂ :=
  if r = 1 then
    g1Hat ζ - ∑ m ∈ Finset.Icc 2 K,
      (m : ℂ) * Complex.exp (-FStarHat ζ) ^ (m - 1) * pk0G d coef m ζ
  else if r ∈ Finset.Icc 2 K then pk0G d coef r ζ
  else 0

/-- Zero-slack polynomial symbol `P_{K, 0}(q; ζ)` (`eq:K18`). -/
noncomputable def pk0P (K d : ℕ) (coef : ℕ → ℕ → ℝ) (ζ q : ℂ) : ℂ :=
  g1Hat ζ * q + ∑ r ∈ Finset.Icc 2 K,
    pk0G d coef r ζ * (q ^ r - (r : ℂ) * Complex.exp (-FStarHat ζ) ^ (r - 1) * q)

/-- Saddle/tip value `h_{K, 0}(ζ) = P_{K, 0}(q_*(ζ); ζ)` (`eq:K18`). -/
noncomputable def pk0H (K d : ℕ) (coef : ℕ → ℕ → ℝ) (ζ : ℂ) : ℂ :=
  pk0P K d coef ζ (Complex.exp (-FStarHat ζ))

/-- Exact Wiener norm `W_{K, 0}(ζ) = ∑_{r=1}^K ‖tilde g_{r, 0}(ζ)‖` (`eq:K18`). -/
noncomputable def pk0W (K d : ℕ) (coef : ℕ → ℕ → ℝ) (ζ : ℂ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 K, ‖pk0TildeG K d coef r ζ‖

/-- Scaled boundary family `Δ * P_{K, 0}` as a `SpinZEnclosures.Fam`. -/
noncomputable def pk0Fam (K d : ℕ) (coef : ℕ → ℕ → ℝ) (Δ : ℝ) : Fam where
  slitP v q := (Δ : ℂ) * pk0P K d coef (-Complex.I * (v : ℂ)) q
  slitH v := (Δ : ℂ) * pk0H K d coef (-Complex.I * (v : ℂ))
  edgeP s q := (Δ : ℂ) * pk0P K d coef (-Complex.I / (s : ℂ)) q
  edgeH s := (Δ : ℂ) * pk0H K d coef (-Complex.I / (s : ℂ))
  edgeW s := Δ * pk0W K d coef (-Complex.I / (s : ℂ))

/-- Exact monomial expansion `P_{K, 0}(q; ζ) = ∑_{r=1}^K tilde g_{r, 0}(ζ) q^r` (`eq:K18`)
for every `1 ≤ K`. -/
theorem pk0P_eq_symbolP {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) (ζ q : ℂ) :
    pk0P K d coef ζ q = symbolP K (fun r => pk0TildeG K d coef r ζ) q := by
  unfold pk0P symbolP
  have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 K := by simp
  rw [hsplit, Finset.sum_insert h1not, pow_one]
  have ht1 : pk0TildeG K d coef 1 ζ =
      g1Hat ζ - ∑ m ∈ Finset.Icc 2 K,
        (m : ℂ) * Complex.exp (-FStarHat ζ) ^ (m - 1) * pk0G d coef m ζ := by
    simp [pk0TildeG]
  have htr : ∑ r ∈ Finset.Icc 2 K, pk0TildeG K d coef r ζ * q ^ r =
      ∑ r ∈ Finset.Icc 2 K, pk0G d coef r ζ * q ^ r := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr1 : r ≠ 1 := by omega
    simp [pk0TildeG, hr1, hr]
  dsimp only
  rw [ht1, htr, sub_mul, Finset.sum_mul]
  have hsub : ∑ r ∈ Finset.Icc 2 K,
        pk0G d coef r ζ * (q ^ r - (r : ℂ) * Complex.exp (-FStarHat ζ) ^ (r - 1) * q) =
      (∑ r ∈ Finset.Icc 2 K, pk0G d coef r ζ * q ^ r) -
        ∑ r ∈ Finset.Icc 2 K,
          (r : ℂ) * Complex.exp (-FStarHat ζ) ^ (r - 1) * pk0G d coef r ζ * q := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hsub]; ring

lemma pk0P_zero {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) (ζ : ℂ) :
    pk0P K d coef ζ 0 = 0 := by
  rw [pk0P_eq_symbolP hK]
  unfold symbolP
  refine Finset.sum_eq_zero fun r hr => ?_
  have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
  rw [zero_pow hr0, mul_zero]

lemma pk0P_differentiable {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) (ζ : ℂ) :
    Differentiable ℂ (pk0P K d coef ζ) := by
  have heq : pk0P K d coef ζ = symbolP K (fun r => pk0TildeG K d coef r ζ) :=
    funext (pk0P_eq_symbolP hK d coef ζ)
  rw [heq]; exact differentiable_symbolP K _

lemma pk0W_nonneg (K d : ℕ) (coef : ℕ → ℕ → ℝ) (ζ : ℂ) : 0 ≤ pk0W K d coef ζ :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Exact `K = 4, d = 2` coefficient table matching `SpinZEnclosures.p40Row` / `p40Data` / `p40Fam`. -/
noncomputable def p40Coef (r i : ℕ) : ℝ :=
  if hr : 2 ≤ r ∧ r ≤ 4 then
    if hi : i ≤ 2 then p40Row ⟨r - 2, by omega⟩ ⟨i, by omega⟩ else 0
  else 0

lemma pk0Poly_p40Coef_eq (r : Fin 3) (τ : ℂ) :
    pk0Poly 2 p40Coef (r.1 + 2) τ = p40Poly r τ := by
  unfold pk0Poly p40Poly
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  have hr2 : 2 ≤ r.1 + 2 ∧ r.1 + 2 ≤ 4 := by omega
  simp only [p40Coef, hr2, and_self, ↓reduceDIte, Nat.add_sub_cancel, show (0 : ℕ) ≤ 2 by omega,
    show (1 : ℕ) ≤ 2 by omega, show (2 : ℕ) ≤ 2 by omega, pow_zero, mul_one, pow_one]
  rfl

/-- Exact identification of `pk0P 4 2 p40Coef` with `P40Data.P` on the slit (`v ∈ [0, 1)`). -/
theorem pk0P_p40_slit {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (q : ℂ) :
    pk0P 4 2 p40Coef (-Complex.I * (v : ℂ)) q =
      (p40Data (-Complex.I * (v : ℂ)) (slitX 1 v : ℂ) (slitFStar v)).P q := by
  have hIcc : Finset.Icc 2 4 = {2, 3, 4} := by decide
  unfold pk0P P40Data.P p40Data
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [pk0G, show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 1 by decide,
    show (4 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≤ 2 by decide, show (2 : ℕ) ≤ 3 by decide,
    show (2 : ℕ) ≤ 4 by decide, ↓reduceIte]
  rw [g1Hat_slit hv0 hv1, FStarHat_slit_Ico hv0 hv1]
  have hp2 := pk0Poly_p40Coef_eq 0 (tauC (-Complex.I * (v : ℂ)))
  have hp3 := pk0Poly_p40Coef_eq 1 (tauC (-Complex.I * (v : ℂ)))
  have hp4 := pk0Poly_p40Coef_eq 2 (tauC (-Complex.I * (v : ℂ)))
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hp2 hp3 hp4
  rw [hp2, hp3, hp4]
  push_cast
  ring

/-- Exact identification of `pk0H 4 2 p40Coef` with `P40Data.h` on the slit (`v ∈ [0, 1)`). -/
theorem pk0H_p40_slit {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    pk0H 4 2 p40Coef (-Complex.I * (v : ℂ)) =
      (p40Data (-Complex.I * (v : ℂ)) (slitX 1 v : ℂ) (slitFStar v)).h := by
  unfold pk0H P40Data.h
  rw [FStarHat_slit_Ico hv0 hv1, pk0P_p40_slit hv0 hv1]
  rfl

/-- Exact identification of `pk0P 4 2 p40Coef` with `P40Data.P` on the strip edge (`s ∈ (0, 1)`). -/
theorem pk0P_p40_edge {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (q : ℂ) :
    pk0P 4 2 p40Coef (-Complex.I / (s : ℂ)) q =
      (p40Data (-Complex.I / (s : ℂ)) ((edgeU0 s : ℂ) + Complex.I / 2) (edgeFStar s)).P q := by
  have hIcc : Finset.Icc 2 4 = {2, 3, 4} := by decide
  unfold pk0P P40Data.P p40Data
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [pk0G, show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 1 by decide,
    show (4 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≤ 2 by decide, show (2 : ℕ) ≤ 3 by decide,
    show (2 : ℕ) ≤ 4 by decide, ↓reduceIte]
  rw [g1Hat_edge hs0 hs1, FStarHat_edge hs0 hs1]
  have hp2 := pk0Poly_p40Coef_eq 0 (tauC (-Complex.I / (s : ℂ)))
  have hp3 := pk0Poly_p40Coef_eq 1 (tauC (-Complex.I / (s : ℂ)))
  have hp4 := pk0Poly_p40Coef_eq 2 (tauC (-Complex.I / (s : ℂ)))
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hp2 hp3 hp4
  rw [hp2, hp3, hp4]
  push_cast
  ring

/-- Exact identification of `pk0H 4 2 p40Coef` with `P40Data.h` on the strip edge (`s ∈ (0, 1)`). -/
theorem pk0H_p40_edge {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    pk0H 4 2 p40Coef (-Complex.I / (s : ℂ)) =
      (p40Data (-Complex.I / (s : ℂ)) ((edgeU0 s : ℂ) + Complex.I / 2) (edgeFStar s)).h := by
  unfold pk0H P40Data.h
  rw [FStarHat_edge hs0 hs1, pk0P_p40_edge hs0 hs1]
  rfl

/-- Exact identification of `pk0W 4 2 p40Coef` with `P40Data.W` on the strip edge (`s ∈ (0, 1)`). -/
theorem pk0W_p40_edge {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    pk0W 4 2 p40Coef (-Complex.I / (s : ℂ)) =
      (p40Data (-Complex.I / (s : ℂ)) ((edgeU0 s : ℂ) + Complex.I / 2) (edgeFStar s)).W := by
  have hIcc1 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hIcc2 : Finset.Icc 2 4 = {2, 3, 4} := by decide
  unfold pk0W P40Data.W p40Data
  rw [hIcc1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [pk0TildeG, hIcc2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
    ↓reduceIte, show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 1 by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [pk0G, show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 1 by decide,
    show (4 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≤ 2 by decide, show (2 : ℕ) ≤ 3 by decide,
    show (2 : ℕ) ≤ 4 by decide, ↓reduceIte]
  rw [g1Hat_edge hs0 hs1, FStarHat_edge hs0 hs1]
  have hp2 := pk0Poly_p40Coef_eq 0 (tauC (-Complex.I / (s : ℂ)))
  have hp3 := pk0Poly_p40Coef_eq 1 (tauC (-Complex.I / (s : ℂ)))
  have hp4 := pk0Poly_p40Coef_eq 2 (tauC (-Complex.I / (s : ℂ)))
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hp2 hp3 hp4
  rw [hp2, hp3, hp4]
  have h1 : g1Of ((edgeU0 s : ℂ) + Complex.I / 2) (edgeFStar s) -
      (2 * Complex.exp (-edgeFStar s) ^ 1 *
          (BC (-Complex.I / (s : ℂ)) ^ 3 * (1 - Complex.exp (-edgeFStar s)) ^ 2 *
            p40Poly 0 (tauC (-Complex.I / (s : ℂ)))) +
        (3 * Complex.exp (-edgeFStar s) ^ 2 *
            (BC (-Complex.I / (s : ℂ)) ^ 3 * (1 - Complex.exp (-edgeFStar s)) ^ 2 *
              p40Poly 1 (tauC (-Complex.I / (s : ℂ)))) +
          4 * Complex.exp (-edgeFStar s) ^ 3 *
            (BC (-Complex.I / (s : ℂ)) ^ 3 * (1 - Complex.exp (-edgeFStar s)) ^ 2 *
              p40Poly 2 (tauC (-Complex.I / (s : ℂ)))))) =
      g1Of ((edgeU0 s : ℂ) + Complex.I / 2) (edgeFStar s) -
        2 * Complex.exp (-edgeFStar s) *
          (BC (-Complex.I / (s : ℂ)) ^ 3 * (1 - Complex.exp (-edgeFStar s)) ^ 2 *
            p40Poly 0 (tauC (-Complex.I / (s : ℂ)))) -
        3 * Complex.exp (-edgeFStar s) ^ 2 *
          (BC (-Complex.I / (s : ℂ)) ^ 3 * (1 - Complex.exp (-edgeFStar s)) ^ 2 *
            p40Poly 1 (tauC (-Complex.I / (s : ℂ)))) -
        4 * Complex.exp (-edgeFStar s) ^ 3 *
          (BC (-Complex.I / (s : ℂ)) ^ 3 * (1 - Complex.exp (-edgeFStar s)) ^ 2 *
            p40Poly 2 (tauC (-Complex.I / (s : ℂ)))) := by
    ring
  push_cast
  rw [h1]
  ring

/-! ### Section 2: Holomorphy, continuity, symmetry, limits at `∞`, and `W = O(1 + R)` (`K.2`(1)) -/

lemma pk0Poly_conj (d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) (τ : ℂ) :
    pk0Poly d coef r (starRingEnd ℂ τ) = starRingEnd ℂ (pk0Poly d coef r τ) := by
  unfold pk0Poly
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, Complex.conj_ofReal]

lemma pk0Poly_differentiable (d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) :
    Differentiable ℂ (pk0Poly d coef r) := by
  unfold pk0Poly
  fun_prop

lemma norm_pk0Poly_le (d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) {τ : ℂ} (hτ : ‖τ‖ ≤ 1) :
    ‖pk0Poly d coef r τ‖ ≤ ∑ i ∈ Finset.range (d + 1), |coef r i| :=
  norm_aeval_le_sum hτ

lemma g1Hat_conj {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    g1Hat (starRingEnd ℂ ζ) = starRingEnd ℂ (g1Hat ζ) := by
  unfold g1Hat
  rw [bCothHat_conj hζ, FStarHat_conj hζ]
  simp [map_mul, map_sub, map_ofNat, Complex.exp_conj]

lemma pk0G_conj (d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    pk0G d coef r (starRingEnd ℂ ζ) = starRingEnd ℂ (pk0G d coef r ζ) := by
  unfold pk0G
  split_ifs
  · exact g1Hat_conj hζ
  · rw [BC_conj, FStarHat_conj hζ, tauC_conj, pk0Poly_conj, ← map_neg, Complex.exp_conj]
    simp [map_mul, map_pow, map_sub]
  · simp

lemma pk0TildeG_conj (K d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    pk0TildeG K d coef r (starRingEnd ℂ ζ) = starRingEnd ℂ (pk0TildeG K d coef r ζ) := by
  unfold pk0TildeG
  split_ifs
  · rw [g1Hat_conj hζ, FStarHat_conj hζ, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pk0G_conj d coef m hζ, ← map_neg, Complex.exp_conj]
    simp [map_mul, map_pow]
  · exact pk0G_conj d coef r hζ
  · simp

lemma pk0W_conj (K d : ℕ) (coef : ℕ → ℕ → ℝ) {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    pk0W K d coef (starRingEnd ℂ ζ) = pk0W K d coef ζ := by
  unfold pk0W
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pk0TildeG_conj K d coef r hζ, RCLike.norm_conj]

lemma pk0H_conj {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    pk0H K d coef (starRingEnd ℂ ζ) = starRingEnd ℂ (pk0H K d coef ζ) := by
  unfold pk0H
  rw [pk0P_eq_symbolP hK, pk0P_eq_symbolP hK]
  unfold symbolP
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only
  rw [pk0TildeG_conj K d coef r hζ, FStarHat_conj hζ, ← map_neg, Complex.exp_conj]
  simp [map_mul, map_pow]

/-- **Holomorphy of `pk0G d coef r` on `{Re ζ > 0}`** (`spinnotes:K2`(1)). -/
theorem pk0G_differentiableOn (d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) :
    DifferentiableOn ℂ (pk0G d coef r) {ζ : ℂ | 0 < ζ.re} := by
  unfold pk0G
  split_ifs
  · exact p4DataHat_fields_differentiableOn.1
  · intro ζ hζ
    have hζ0 : 0 ≤ ζ.re := hζ.le
    have hBC : DifferentiableWithinAt ℂ BC {z : ℂ | 0 < z.re} ζ :=
      (BC_differentiableAt hζ0).differentiableWithinAt
    have hτ : DifferentiableWithinAt ℂ tauC {z : ℂ | 0 < z.re} ζ :=
      (differentiableAt_tau (by
        have := add_ofReal_ne_zero hζ0 (c := 1) one_pos; simpa using this)).differentiableWithinAt
    have hF : DifferentiableWithinAt ℂ FStarHat {z : ℂ | 0 < z.re} ζ :=
      FStarHat_differentiableOn ζ hζ
    have hz : DifferentiableWithinAt ℂ (fun z => 1 - Complex.exp (-FStarHat z)) {z : ℂ | 0 < z.re} ζ :=
      (differentiableWithinAt_const _).sub hF.neg.cexp
    have hp : DifferentiableWithinAt ℂ (fun z => pk0Poly d coef r (tauC z)) {z : ℂ | 0 < z.re} ζ :=
      ((pk0Poly_differentiable d coef r) (tauC ζ)).comp_differentiableWithinAt ζ hτ
    exact ((hBC.pow 3).mul (hz.pow 2)).mul hp
  · exact differentiableOn_const 0

/-- **Holomorphy of every monomial coefficient `tilde g_{r, 0}` on `{Re ζ > 0}`**
(`spinnotes:K2`(1), `eq:K18`). -/
theorem pk0TildeG_differentiableOn (K d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) :
    DifferentiableOn ℂ (pk0TildeG K d coef r) {ζ : ℂ | 0 < ζ.re} := by
  unfold pk0TildeG
  split_ifs
  · intro ζ hζ
    have hg1 : DifferentiableWithinAt ℂ g1Hat {z : ℂ | 0 < z.re} ζ :=
      p4DataHat_fields_differentiableOn.1 ζ hζ
    have hF : DifferentiableWithinAt ℂ FStarHat {z : ℂ | 0 < z.re} ζ :=
      FStarHat_differentiableOn ζ hζ
    have hsum : DifferentiableWithinAt ℂ
        (fun z => ∑ m ∈ Finset.Icc 2 K,
          (m : ℂ) * Complex.exp (-FStarHat z) ^ (m - 1) * pk0G d coef m z)
        {z : ℂ | 0 < z.re} ζ :=
      DifferentiableWithinAt.fun_sum fun m _ =>
        ((differentiableWithinAt_const _).mul (hF.neg.cexp.pow (m - 1))).mul
          (pk0G_differentiableOn d coef m ζ hζ)
    exact hg1.sub hsum
  · exact pk0G_differentiableOn d coef r
  · exact differentiableOn_const 0

/-- **Holomorphy of `h_{K, 0}(ζ) = P_{K, 0}(q_*(ζ); ζ)` on `{Re ζ > 0}`** (`spinnotes:K2`(1)). -/
theorem pk0H_differentiableOn {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) :
    DifferentiableOn ℂ (pk0H K d coef) {ζ : ℂ | 0 < ζ.re} := by
  have heq : pk0H K d coef = fun ζ =>
      ∑ r ∈ Finset.Icc 1 K, pk0TildeG K d coef r ζ * Complex.exp (-FStarHat ζ) ^ r := by
    ext ζ; unfold pk0H; rw [pk0P_eq_symbolP hK]; rfl
  rw [heq]
  intro ζ hζ
  exact DifferentiableWithinAt.fun_sum fun r _ =>
    (pk0TildeG_differentiableOn K d coef r ζ hζ).mul
      ((FStarHat_differentiableOn ζ hζ).neg.cexp.pow r)

private lemma tendsto_finset_sum_pk0 {ι α E : Type*} [NormedAddCommGroup E] {l : Filter α}
    (s : Finset ι) (f : ι → α → E) (a : ι → E)
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Continuity of `pk0G d coef r` on `{Re ζ ≥ 0} \ {±i}` (for `r ≥ 2`, on all `{Re ζ ≥ 0}`). -/
lemma pk0G_continuousOn (d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) :
    ContinuousOn (pk0G d coef r) ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
  unfold pk0G
  split_ifs
  · exact p4DataHat_fields_continuousOn.1
  · intro ζ hζ
    have hBC : ContinuousWithinAt BC ({z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}) ζ :=
      (BC_differentiableAt hζ.1).continuousAt.continuousWithinAt
    have hτ : ContinuousWithinAt tauC ({z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}) ζ :=
      (differentiableAt_tau (by
        have := add_ofReal_ne_zero hζ.1 (c := 1) one_pos; simpa using this)).continuousAt.continuousWithinAt
    have hF : ContinuousWithinAt FStarHat ({z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}) ζ :=
      (FStarHat_continuousOn ζ hζ.1).mono Set.sdiff_subset
    have hz : ContinuousWithinAt (fun z => 1 - Complex.exp (-FStarHat z))
        ({z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}) ζ :=
      continuousWithinAt_const.sub hF.neg.cexp
    have hp : ContinuousWithinAt (fun z => pk0Poly d coef r (tauC z))
        ({z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}) ζ :=
      ((pk0Poly_differentiable d coef r).continuous.continuousAt).comp_continuousWithinAt hτ
    exact ((hBC.pow 3).mul (hz.pow 2)).mul hp
  · exact continuousOn_const

/-- Continuity of `tilde g_{r, 0}` on `{Re ζ ≥ 0} \ {±i}` (`spinnotes:K2`(1)). -/
theorem pk0TildeG_continuousOn (K d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) :
    ContinuousOn (pk0TildeG K d coef r) ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
  unfold pk0TildeG
  split_ifs
  · intro ζ hζ
    have hg1 := p4DataHat_fields_continuousOn.1 ζ hζ
    have hF : ContinuousWithinAt FStarHat ({z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}) ζ :=
      (FStarHat_continuousOn ζ hζ.1).mono Set.sdiff_subset
    have hsum : ContinuousWithinAt
        (fun z => ∑ m ∈ Finset.Icc 2 K,
          (m : ℂ) * Complex.exp (-FStarHat z) ^ (m - 1) * pk0G d coef m z)
        ({z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}) ζ :=
      tendsto_finset_sum_pk0 _ _ _ fun m _ =>
        (continuousWithinAt_const.mul (hF.neg.cexp.pow (m - 1))).mul
          (pk0G_continuousOn d coef m ζ hζ)
    exact hg1.sub hsum
  · exact pk0G_continuousOn d coef r
  · exact continuousOn_const

/-- Continuity of `h_{K, 0}` on `{Re ζ ≥ 0} \ {±i}` (`spinnotes:K2`(1)). -/
theorem pk0H_continuousOn {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) :
    ContinuousOn (pk0H K d coef) ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
  have heq : pk0H K d coef = fun ζ =>
      ∑ r ∈ Finset.Icc 1 K, pk0TildeG K d coef r ζ * Complex.exp (-FStarHat ζ) ^ r := by
    ext ζ; unfold pk0H; rw [pk0P_eq_symbolP hK]; rfl
  rw [heq]
  intro ζ hζ
  have hF : ContinuousWithinAt FStarHat ({z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}) ζ :=
    (FStarHat_continuousOn ζ hζ.1).mono Set.sdiff_subset
  exact tendsto_finset_sum_pk0 _ _ _ fun r _ =>
    (pk0TildeG_continuousOn K d coef r ζ hζ).mul (hF.neg.cexp.pow r)

/-- Finite limit at `∞` (`Re ζ ≥ 0, ‖ζ‖ → ∞`) for `g1Hat`:
`g1Hat ζ → -2 * exp(4 π xiStar)` (`spinnotes:K2`(1)). -/
lemma g1Hat_tendsto_infty :
    Tendsto g1Hat (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re})
      (𝓝 ((-2 : ℂ) * Complex.exp (((4 * π * xiStar : ℝ) : ℂ)))) := by
  unfold g1Hat
  have h1 : Tendsto (fun ζ => (G1 : ℂ) * bCothHat ζ - 2)
      (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re}) (𝓝 (-2 : ℂ)) := by
    have := ((tendsto_const_nhds (x := (G1 : ℂ))).mul bCothHat_tendsto_infty).sub
      (tendsto_const_nhds (x := (2 : ℂ)))
    simpa using this
  have h2 : Tendsto (fun ζ => Complex.exp (FStarHat ζ))
      (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re})
      (𝓝 (Complex.exp (((4 * π * xiStar : ℝ) : ℂ)))) :=
    (Complex.continuous_exp.tendsto _).comp FStarHat_tendsto_infty
  exact h1.mul h2

/-- Finite limit at `∞` (`Re ζ ≥ 0, ‖ζ‖ → ∞`) for `pk0G d coef r` (`r ≥ 2`): `pk0G → 0`
(`spinnotes:K2`(1)). -/
lemma pk0G_tendsto_infty_of_ge_two (d : ℕ) (coef : ℕ → ℕ → ℝ) {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (pk0G d coef r) (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re}) (𝓝 0) := by
  have hr1 : r ≠ 1 := by omega
  have heq : pk0G d coef r = fun ζ =>
      BC ζ ^ 3 * (1 - Complex.exp (-FStarHat ζ)) ^ 2 * pk0Poly d coef r (tauC ζ) := by
    ext ζ; simp [pk0G, hr1, hr]
  rw [heq]
  set M : ℝ := 4 * (∑ i ∈ Finset.range (d + 1), |coef r i|)
  have hM : 0 ≤ M := by
    dsimp [M]; positivity
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun ζ => ‖BC ζ‖ ^ 3 * M)
        (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re}) (𝓝 0) by
      have hB : Tendsto (fun ζ => ‖BC ζ‖)
          (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re}) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp BC_tendsto_infty
      simpa using (hB.pow 3).mul_const M)
  filter_upwards [Filter.mem_inf_of_right (mem_principal_self _)] with ζ hζ
  have hζ0 : 0 ≤ ζ.re := hζ
  have hqs : ‖1 - Complex.exp (-FStarHat ζ)‖ ≤ 2 := by
    have hq1 : ‖Complex.exp (-FStarHat ζ)‖ ≤ 1 := norm_p4DataHat_qs_le_one hζ0
    calc ‖1 - Complex.exp (-FStarHat ζ)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-FStarHat ζ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hp : ‖pk0Poly d coef r (tauC ζ)‖ ≤ ∑ i ∈ Finset.range (d + 1), |coef r i| :=
    norm_pk0Poly_le d coef r (norm_tauC_le_one hζ0)
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have hz2 : ‖1 - Complex.exp (-FStarHat ζ)‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - Complex.exp (-FStarHat ζ))]
  calc ‖BC ζ‖ ^ 3 * ‖1 - Complex.exp (-FStarHat ζ)‖ ^ 2 * ‖pk0Poly d coef r (tauC ζ)‖
      ≤ ‖BC ζ‖ ^ 3 * 4 * (∑ i ∈ Finset.range (d + 1), |coef r i|) := by
        have h1 : ‖BC ζ‖ ^ 3 * ‖1 - Complex.exp (-FStarHat ζ)‖ ^ 2 ≤ ‖BC ζ‖ ^ 3 * 4 :=
          mul_le_mul_of_nonneg_left hz2 (by positivity)
        exact mul_le_mul h1 hp (norm_nonneg _) (by positivity)
    _ = ‖BC ζ‖ ^ 3 * M := by dsimp [M]; ring

/-- Regularity / finite limit at `∞` for `tilde g_{r, 0}` and `h_{K, 0}` (`spinnotes:K2`(1)):
`tilde g_{1, 0} → -2 exp(4 π xiStar)`, `tilde g_{r, 0} → 0` (`r ≥ 2`), and `h_{K, 0} → -2`. -/
theorem pk0TildeG_tendsto_infty (K d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) :
    Tendsto (pk0TildeG K d coef r) (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re})
      (𝓝 (if r = 1 then (-2 : ℂ) * Complex.exp (((4 * π * xiStar : ℝ) : ℂ)) else 0)) := by
  unfold pk0TildeG
  split_ifs with hr1 hr2
  · have hsum : Tendsto (fun ζ => ∑ m ∈ Finset.Icc 2 K,
        (m : ℂ) * Complex.exp (-FStarHat ζ) ^ (m - 1) * pk0G d coef m ζ)
        (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re}) (𝓝 0) := by
      have h0 : (0 : ℂ) = ∑ _m ∈ Finset.Icc 2 K, (0 : ℂ) := by simp
      rw [h0]
      refine tendsto_finset_sum_pk0 _ _ _ fun m hm => ?_
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hF : Tendsto (fun ζ => (m : ℂ) * Complex.exp (-FStarHat ζ) ^ (m - 1))
          (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re})
          (𝓝 ((m : ℂ) * Complex.exp (-(((4 * π * xiStar : ℝ) : ℂ))) ^ (m - 1))) :=
        tendsto_const_nhds.mul (((Complex.continuous_exp.tendsto _).comp FStarHat_tendsto_infty.neg).pow _)
      simpa using hF.mul (pk0G_tendsto_infty_of_ge_two d coef hm2)
    simpa using g1Hat_tendsto_infty.sub hsum
  · exact pk0G_tendsto_infty_of_ge_two d coef (Finset.mem_Icc.mp hr2).1
  · exact tendsto_const_nhds

theorem pk0H_tendsto_infty {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) :
    Tendsto (pk0H K d coef) (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re}) (𝓝 (-2 : ℂ)) := by
  have heq : pk0H K d coef = fun ζ =>
      ∑ r ∈ Finset.Icc 1 K, pk0TildeG K d coef r ζ * Complex.exp (-FStarHat ζ) ^ r := by
    ext ζ; unfold pk0H; rw [pk0P_eq_symbolP hK]; rfl
  rw [heq]
  have hF : Tendsto (fun ζ => Complex.exp (-FStarHat ζ))
      (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re})
      (𝓝 (Complex.exp (-(((4 * π * xiStar : ℝ) : ℂ))))) :=
    (Complex.continuous_exp.tendsto _).comp FStarHat_tendsto_infty.neg
  have hsum := tendsto_finset_sum_pk0 (Finset.Icc 1 K)
    (fun r ζ => pk0TildeG K d coef r ζ * Complex.exp (-FStarHat ζ) ^ r)
    (fun r => (if r = 1 then (-2 : ℂ) * Complex.exp (((4 * π * xiStar : ℝ) : ℂ)) else 0) *
      Complex.exp (-(((4 * π * xiStar : ℝ) : ℂ))) ^ r)
    (fun r _ => (pk0TildeG_tendsto_infty K d coef r).mul (hF.pow r))
  have hval : (∑ r ∈ Finset.Icc 1 K,
      (if r = 1 then (-2 : ℂ) * Complex.exp (((4 * π * xiStar : ℝ) : ℂ)) else 0) *
        Complex.exp (-(((4 * π * xiStar : ℝ) : ℂ))) ^ r) = -2 := by
    rw [Finset.sum_eq_single 1]
    · simp only [↓reduceIte, pow_one, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
        mul_one]
    · intro r _ hr1; simp [hr1]
    · intro h1; exact False.elim (h1 (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩))
  rwa [hval] at hsum

/-! #### Corner decay of `g_{r, 0}` (`r ≥ 2`) and global `W_{K, 0}` growth (`K.2`(1)) -/

/-- Uniform bound on `g_{r, 0}` (`r ≥ 2`) on the closed right half-plane `{Re ζ ≥ 0}`. -/
lemma norm_pk0G_le_bdd (d : ℕ) (coef : ℕ → ℕ → ℝ) {r : ℕ} (hr : 2 ≤ r) {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    ‖pk0G d coef r ζ‖ ≤ 4 * ∑ i ∈ Finset.range (d + 1), |coef r i| := by
  have hr1 : r ≠ 1 := by omega
  simp only [pk0G, hr1, hr, ↓reduceIte, norm_mul, norm_pow]
  have hB : ‖BC ζ‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_BC_le_one hζ)
  have hqs : ‖1 - Complex.exp (-FStarHat ζ)‖ ≤ 2 := by
    have hq1 : ‖Complex.exp (-FStarHat ζ)‖ ≤ 1 := norm_p4DataHat_qs_le_one hζ
    calc ‖1 - Complex.exp (-FStarHat ζ)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-FStarHat ζ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hz2 : ‖1 - Complex.exp (-FStarHat ζ)‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (1 - Complex.exp (-FStarHat ζ))]
  have hp := norm_pk0Poly_le d coef r (norm_tauC_le_one hζ)
  calc ‖BC ζ‖ ^ 3 * ‖1 - Complex.exp (-FStarHat ζ)‖ ^ 2 * ‖pk0Poly d coef r (tauC ζ)‖
      ≤ (1 * 4) * (∑ i ∈ Finset.range (d + 1), |coef r i|) :=
        mul_le_mul (mul_le_mul hB hz2 (by positivity) zero_le_one) hp (norm_nonneg _) (by positivity)
    _ = 4 * ∑ i ∈ Finset.range (d + 1), |coef r i| := by ring

/-- **Corner decay `g_{r, 0}(ζ) = O(1 / (1 + |log ‖ζ + i‖|)²)` (`r ≥ 2`)** (`spinnotes:K2`(1),
citing `eq:K11` via `norm_one_sub_qsHat_corner_le`). -/
theorem norm_pk0G_corner_le (d : ℕ) (coef : ℕ → ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℕ}, 2 ≤ r → ∀ ζ ∈ closedFourthQuad, ζ ≠ -Complex.I →
      ‖ζ + Complex.I‖ ≤ 1 / 4 →
      ‖pk0G d coef r ζ‖ ≤
        C * (∑ i ∈ Finset.range (d + 1), |coef r i|) / (1 + |Real.log ‖ζ + Complex.I‖|) ^ 2 := by
  obtain ⟨Cq, hCq_pos, hCq⟩ := norm_one_sub_qsHat_corner_le
  refine ⟨Cq ^ 2, by positivity, fun {r} hr ζ hζ hne hr4 => ?_⟩
  have hr1 : r ≠ 1 := by omega
  simp only [pk0G, hr1, hr, ↓reduceIte, norm_mul, norm_pow]
  have hB : ‖BC ζ‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_BC_le_one hζ.1)
  have hz := hCq ζ hζ hne hr4
  have hz2 : ‖1 - Complex.exp (-FStarHat ζ)‖ ^ 2 ≤ (Cq / (1 + |Real.log ‖ζ + Complex.I‖|)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hp := norm_pk0Poly_le d coef r (norm_tauC_le_one hζ.1)
  calc ‖BC ζ‖ ^ 3 * ‖1 - Complex.exp (-FStarHat ζ)‖ ^ 2 * ‖pk0Poly d coef r (tauC ζ)‖
      ≤ (1 * (Cq / (1 + |Real.log ‖ζ + Complex.I‖|)) ^ 2) *
          (∑ i ∈ Finset.range (d + 1), |coef r i|) :=
        mul_le_mul (mul_le_mul hB hz2 (by positivity) zero_le_one) hp (norm_nonneg _) (by positivity)
    _ = Cq ^ 2 * (∑ i ∈ Finset.range (d + 1), |coef r i|) /
          (1 + |Real.log ‖ζ + Complex.I‖|) ^ 2 := by rw [div_pow]; ring

/-- **Vertical end-cap decay `g_{r, 0}(ζ_{b_t}(R + i y)) = O((1 + R)⁻²)` (`r ≥ 2`)**
(`spinnotes:K2`(1), uniform for `0 < bt ≤ bt_hi`). -/
theorem norm_pk0G_zetaB_cap_le (d : ℕ) (coef : ℕ → ℕ → ℝ) {bt_hi : ℝ} (hhi : 0 < bt_hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt : ℝ}, 0 < bt → bt ≤ bt_hi → ∀ {b : ℂ}, b ∈ slitStrip bt →
      ∀ {r : ℕ}, 2 ≤ r →
      ‖pk0G d coef r (zetaB (aOfBt bt) b)‖ ≤
        C * (∑ i ∈ Finset.range (d + 1), |coef r i|) / (1 + |b.re|) ^ 2 := by
  obtain ⟨Ccor, hCcor_pos, hCcor⟩ := norm_pk0G_corner_le d coef
  set A_hi : ℝ := aOfBt bt_hi
  have hAhi_nn : 0 ≤ A_hi := (aOfBt_pos hhi).le
  set M_A : ℝ := 16 * (1 + A_hi) with hMA_def
  have hMA_ge : 16 ≤ M_A := by dsimp [M_A]; linarith
  -- Choose threshold `R₀ ≥ 1` so `M_A * exp(-2 π R₀) ≤ 1/4` and `2 π R - log M_A ≥ π R` for `R ≥ R₀`
  set R₀ : ℝ := max 1 (Real.log (4 * M_A) / π) with hR₀_def
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := by linarith
  set C_tot : ℝ := max (4 * (1 + R₀) ^ 2) Ccor
  refine ⟨C_tot, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {bt} hbt hbt_hi {b} hb {r} hr => ?_⟩
  set M_r : ℝ := ∑ i ∈ Finset.range (d + 1), |coef r i|
  have hMr_nn : 0 ≤ M_r := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set ζ : ℂ := zetaB (aOfBt bt) b with hζ_def
  have hζ_re : 0 < ζ.re := zetaB_re_pos hbt hb
  by_cases hR : |b.re| < R₀
  · have h1 : 1 + |b.re| ≤ 1 + R₀ := by linarith
    have h2 : (1 + |b.re|) ^ 2 ≤ (1 + R₀) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    calc ‖pk0G d coef r ζ‖ ≤ 4 * M_r := norm_pk0G_le_bdd d coef hr hζ_re.le
      _ = 4 * (1 + |b.re|) ^ 2 * M_r / (1 + |b.re|) ^ 2 := by
          field_simp [(show (1 + |b.re|) ^ 2 ≠ 0 by positivity)]
      _ ≤ 4 * (1 + R₀) ^ 2 * M_r / (1 + |b.re|) ^ 2 := by gcongr
      _ ≤ C_tot * M_r / (1 + |b.re|) ^ 2 := by
          gcongr; exact le_max_left _ _
  · push Not at hR
    -- Use conjugation symmetry to reduce to `ζ.im ≤ 0`
    set z : ℂ := if ζ.im ≤ 0 then ζ else starRingEnd ℂ ζ with hz_def
    have hz_Q : z ∈ closedFourthQuad := by
      dsimp only [z]; split_ifs with h
      · exact ⟨hζ_re.le, h⟩
      · exact ⟨by simpa using hζ_re.le, by simp; linarith⟩
    have hz_re : 0 < z.re := by dsimp only [z]; split_ifs <;> simpa using hζ_re
    have hz_ne : z ≠ -Complex.I := by intro h; rw [h] at hz_re; simp at hz_re
    have hz_norm_eq : ‖pk0G d coef r ζ‖ = ‖pk0G d coef r z‖ := by
      dsimp only [z]; split_ifs
      · rfl
      · rw [pk0G_conj d coef r hζ_re.le, RCLike.norm_conj]
    have hz_sq_eq : ‖z ^ 2 + 1‖ = ‖ζ ^ 2 + 1‖ := by
      dsimp only [z]; split_ifs
      · rfl
      · rw [show (starRingEnd ℂ ζ) ^ 2 + 1 = starRingEnd ℂ (ζ ^ 2 + 1) by simp [map_pow],
          RCLike.norm_conj]
    have hcosh_ge : Real.exp (π * |b.re|) / 4 ≤ ‖Complex.cosh ((π : ℂ) * b)‖ := by
      have hre_eq : |((π : ℂ) * b).re| = π * |b.re| := by
        simp [Complex.mul_re, abs_mul, abs_of_pos Real.pi_pos]
      have hge_sh : Real.sinh (π * |b.re|) ≤ ‖Complex.cosh ((π : ℂ) * b)‖ := by
        -- `‖cosh(x + iy)‖² = sinh² x + cos² y ≥ sinh² x`
        have hns : Complex.normSq (Complex.cosh ((π : ℂ) * b)) =
            Real.sinh (π * b.re) ^ 2 + Real.cos (π * b.im) ^ 2 := by
          have hw : (π : ℂ) * b = ((π * b.re : ℝ) : ℂ) + ((π * b.im : ℝ) : ℂ) * Complex.I := by
            apply Complex.ext <;> simp
          rw [hw, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
            ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin]
          simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
          have hch : Real.cosh (π * b.re) ^ 2 = 1 + Real.sinh (π * b.re) ^ 2 := by
            rw [Real.cosh_sq]; ring
          have hsc : Real.sin (π * b.im) ^ 2 + Real.cos (π * b.im) ^ 2 = 1 :=
            Real.sin_sq_add_cos_sq _
          nlinarith
        have h1 : Real.sinh (π * |b.re|) ^ 2 ≤ ‖Complex.cosh ((π : ℂ) * b)‖ ^ 2 := by
          rw [Complex.sq_norm, hns]
          have habs : Real.sinh (π * |b.re|) ^ 2 = Real.sinh (π * b.re) ^ 2 := by
            rcases le_total 0 b.re with h | h
            · rw [abs_of_nonneg h]
            · rw [abs_of_nonpos h, mul_neg, Real.sinh_neg, neg_sq]
          rw [habs]; linarith [sq_nonneg (Real.cos (π * b.im))]
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (by positivity)),
          Real.sqrt_sq (norm_nonneg _)] at h2
        exact h2
      have hsh_ge : Real.exp (π * |b.re|) / 4 ≤ Real.sinh (π * |b.re|) := by
        rw [Real.sinh_eq]
        have hpi1 : 1 ≤ π * |b.re| := by nlinarith [Real.pi_gt_three]
        have hexp2 : 2 ≤ Real.exp (2 * (π * |b.re|)) := by
          have := Real.add_one_le_exp (2 * (π * |b.re|)); linarith
        have hprod : Real.exp (2 * (π * |b.re|)) * Real.exp (-(π * |b.re|)) = Real.exp (π * |b.re|) := by
          rw [← Real.exp_add]; congr 1; ring
        have hneg : 2 * Real.exp (-(π * |b.re|)) ≤ Real.exp (π * |b.re|) := by
          nlinarith [Real.exp_pos (-(π * |b.re|))]
        linarith
      exact hsh_ge.trans hge_sh
    have hA_le : aOfBt bt ≤ A_hi := by
      unfold A_hi aOfBt
      have h1 : Real.sinh (π * bt) ≤ Real.sinh (π * bt_hi) :=
        Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hbt_hi Real.pi_pos.le)
      exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by positivity)) h1 2
    have hsq_le : ‖z ^ 2 + 1‖ ≤ M_A * Real.exp (-(2 * π * |b.re|)) := by
      rw [hz_sq_eq, hζ_def, zetaB_sq_add_one hb, norm_div, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (show 0 < 1 + aOfBt bt by linarith [aOfBt_pos hbt])]
      have hsq_c : Real.exp (2 * π * |b.re|) / 16 ≤ ‖Complex.cosh ((π : ℂ) * b)‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hcosh_ge 2
        have h2 : (Real.exp (π * |b.re|) / 4) ^ 2 = Real.exp (2 * π * |b.re|) / 16 := by
          rw [div_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (π * |b.re|) = 2 * π * |b.re| by push_cast; ring]
          norm_num
        rwa [h2] at h1
      calc (1 + aOfBt bt) / ‖Complex.cosh ((π : ℂ) * b)‖ ^ 2
          ≤ (1 + A_hi) / (Real.exp (2 * π * |b.re|) / 16) :=
            div_le_div₀ (by linarith) (by linarith) (by positivity) hsq_c
        _ = M_A * Real.exp (-(2 * π * |b.re|)) := by
            rw [hMA_def, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
    have hzpI_le : ‖z + Complex.I‖ ≤ ‖z ^ 2 + 1‖ := by
      have hfac : z ^ 2 + 1 = (z + Complex.I) * (z - Complex.I) := by
        ring_nf; rw [Complex.I_sq]; ring
      have hzmI : 1 ≤ ‖z - Complex.I‖ := by
        have h1 : 1 ≤ |(z - Complex.I).im| := by
          simp only [Complex.sub_im, Complex.I_im]
          rw [abs_of_nonpos (by linarith [hz_Q.2])]; linarith [hz_Q.2]
        exact h1.trans (Complex.abs_im_le_norm _)
      rw [hfac, norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) hzmI
    have hzpI_pos : 0 < ‖z + Complex.I‖ := norm_pos_iff.mpr (by intro h; apply hz_ne; linear_combination h)
    have hπR : Real.log (4 * M_A) ≤ π * |b.re| := by
      have h1 : Real.log (4 * M_A) / π ≤ |b.re| := (le_max_right _ _).trans hR
      rw [mul_comm π]
      exact (div_le_iff₀ Real.pi_pos).mp h1
    have hzpI_quarter : ‖z + Complex.I‖ ≤ 1 / 4 := by
      have hexp_le : 4 * M_A ≤ Real.exp (π * |b.re|) := by
        have := Real.exp_le_exp.mpr hπR
        rwa [Real.exp_log (by positivity)] at this
      have h2exp : Real.exp (π * |b.re|) ≤ Real.exp (2 * π * |b.re|) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, abs_nonneg b.re])
      have hM_le : M_A * Real.exp (-(2 * π * |b.re|)) ≤ 1 / 4 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith
      exact (hzpI_le.trans hsq_le).trans hM_le
    have hden_ge : 1 + |b.re| ≤ 1 + |Real.log ‖z + Complex.I‖| := by
      have hnp : Real.log ‖z + Complex.I‖ ≤ 0 := Real.log_nonpos hzpI_pos.le (by linarith)
      rw [abs_of_nonpos hnp]
      have hmono := Real.log_le_log hzpI_pos (hzpI_le.trans hsq_le)
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hmono
      have hlog4 : Real.log M_A ≤ Real.log (4 * M_A) :=
        Real.log_le_log (by positivity) (by linarith)
      nlinarith [Real.pi_gt_three]
    rw [hz_norm_eq]
    have hcor := hCcor hr z hz_Q hz_ne hzpI_quarter
    have hsq_den : (1 + |b.re|) ^ 2 ≤ (1 + |Real.log ‖z + Complex.I‖|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hden_ge 2
    calc ‖pk0G d coef r z‖
        ≤ Ccor * M_r / (1 + |Real.log ‖z + Complex.I‖|) ^ 2 := hcor
      _ ≤ Ccor * M_r / (1 + |b.re|) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_den
      _ ≤ C_tot * M_r / (1 + |b.re|) ^ 2 := by
          gcongr; exact le_max_right _ _

/-- Boundedness of `bCothHat` on `{Re ζ ≥ 0}` away from `±i` (`‖ζ ± i‖ ≥ 1/4`). -/
lemma bCothHat_away_bdd :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, 0 ≤ ζ.re → 1 / 4 ≤ ‖ζ + Complex.I‖ → 1 / 4 ≤ ‖ζ - Complex.I‖ →
      ‖bCothHat ζ‖ ≤ C := by
  have hlim := bCothHat_tendsto_infty
  rw [Metric.tendsto_nhds] at hlim
  have h1 := hlim 1 one_pos
  rw [Filter.eventually_inf_principal, Filter.eventually_comap, Filter.eventually_atTop] at h1
  obtain ⟨R, hR⟩ := h1
  set R₁ : ℝ := max R 2
  set Kset : Set ℂ := Metric.closedBall (0 : ℂ) R₁ ∩
      ({ζ : ℂ | 0 ≤ ζ.re} ∩ {ζ : ℂ | 1 / 4 ≤ ‖ζ + Complex.I‖} ∩
        {ζ : ℂ | 1 / 4 ≤ ‖ζ - Complex.I‖})
  have hK_closed : IsClosed Kset :=
    isClosed_closedBall.inter (((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le continuous_const (continuous_norm.comp (continuous_id.add continuous_const)))).inter
      (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))))
  have hK_compact : IsCompact Kset :=
    (isCompact_closedBall (0 : ℂ) R₁).of_isClosed_subset hK_closed Set.inter_subset_left
  have hK_sub : Kset ⊆ {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I} := by
    intro ζ hζ
    refine ⟨hζ.2.1.1, ?_⟩
    rintro (rfl | rfl)
    · have := hζ.2.1.2; simp at this; linarith
    · have := hζ.2.2; simp at this; linarith
  obtain ⟨C₀, hC₀⟩ := hK_compact.exists_bound_of_continuousOn (bCothHat_continuousOn.mono hK_sub)
  refine ⟨max 1 C₀, lt_of_lt_of_le one_pos (le_max_left _ _), fun ζ hζ h1 h2 => ?_⟩
  by_cases hnorm : ‖ζ‖ ≤ R₁
  · exact (hC₀ ζ ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm, ⟨⟨hζ, h1⟩, h2⟩⟩).trans
      (le_max_right _ _)
  · push Not at hnorm
    have hRle : R ≤ ‖ζ‖ := (le_max_left R 2).trans hnorm.le
    have hlt := hR ‖ζ‖ hRle ζ rfl hζ
    rw [dist_zero_right] at hlt
    exact hlt.le.trans (le_max_left _ _)

/-- **Global Wiener-norm bound for `P_{K, 0}` on `{Re ζ ≥ 0} \ {±i}`** (`spinnotes:K2`(1), `eq:K18`):
`pk0W K d coef ζ ≤ C * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖))`. -/
theorem pk0W_le_global (K d : ℕ) (coef : ℕ → ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, 0 ≤ ζ.re → ζ ≠ -Complex.I → ζ ≠ Complex.I →
      pk0W K d coef ζ ≤ C * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := by
  obtain ⟨CF, hCF⟩ := FStarHat_bdd
  have hCF_nn : 0 ≤ CF := (norm_nonneg _).trans (hCF 0 (by simp))
  obtain ⟨Cbc_cor, hCbc_cor_pos, hCbc_cor⟩ := norm_bCothHat_corner_le
  obtain ⟨Cbc_aw, hCbc_aw_pos, hCbc_aw⟩ := bCothHat_away_bdd
  set M_poly : ℝ := ∑ m ∈ Finset.Icc 2 K,
      ((m : ℝ) + 1) * (4 * ∑ i ∈ Finset.range (d + 1), |coef m i|)
  have hMp_nn : 0 ≤ M_poly := Finset.sum_nonneg fun _ _ => by positivity
  -- Bound `pk0W K d coef ζ` in terms of `‖bCothHat ζ‖` and `M_poly`
  have hW_via_bc : ∀ ζ : ℂ, 0 ≤ ζ.re →
      pk0W K d coef ζ ≤ (|G1| * ‖bCothHat ζ‖ + 2) * Real.exp CF + M_poly := by
    intro ζ hζ
    have hF_le : ‖Complex.exp (FStarHat ζ)‖ ≤ Real.exp CF := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hCF ζ hζ))
    have hg1_le : ‖g1Hat ζ‖ ≤ (|G1| * ‖bCothHat ζ‖ + 2) * Real.exp CF := by
      unfold g1Hat
      rw [norm_mul]
      have h1 : ‖(G1 : ℂ) * bCothHat ζ - 2‖ ≤ |G1| * ‖bCothHat ζ‖ + 2 := by
        calc ‖(G1 : ℂ) * bCothHat ζ - 2‖
            ≤ ‖(G1 : ℂ) * bCothHat ζ‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
          _ = |G1| * ‖bCothHat ζ‖ + 2 := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      exact mul_le_mul h1 hF_le (norm_nonneg _) (by positivity)
    have hqs1 : ‖Complex.exp (-FStarHat ζ)‖ ≤ 1 := norm_p4DataHat_qs_le_one hζ
    unfold pk0W
    by_cases hK : K = 0
    · subst hK; simp; positivity
    · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
      have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have ht1 : ‖pk0TildeG K d coef 1 ζ‖ ≤
          ‖g1Hat ζ‖ + ∑ m ∈ Finset.Icc 2 K, (m : ℝ) * ‖pk0G d coef m ζ‖ := by
        simp only [pk0TildeG, ↓reduceIte]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        have hqp : ‖Complex.exp (-FStarHat ζ)‖ ^ (m - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hqs1
        calc (m : ℝ) * ‖Complex.exp (-FStarHat ζ)‖ ^ (m - 1) * ‖pk0G d coef m ζ‖
            ≤ (m : ℝ) * 1 * ‖pk0G d coef m ζ‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqp (by positivity)) (norm_nonneg _)
          _ = (m : ℝ) * ‖pk0G d coef m ζ‖ := by ring
      have htr : ∑ r ∈ Finset.Icc 2 K, ‖pk0TildeG K d coef r ζ‖ =
          ∑ r ∈ Finset.Icc 2 K, ‖pk0G d coef r ζ‖ := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr1 : r ≠ 1 := by have := (Finset.mem_Icc.mp hr).1; omega
        simp [pk0TildeG, hr1, hr]
      have hsum_bd : (∑ m ∈ Finset.Icc 2 K, (m : ℝ) * ‖pk0G d coef m ζ‖) +
          (∑ m ∈ Finset.Icc 2 K, ‖pk0G d coef m ζ‖) ≤ M_poly := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m hm => ?_
        have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
        have hgm := norm_pk0G_le_bdd d coef hm2 hζ
        calc (m : ℝ) * ‖pk0G d coef m ζ‖ + ‖pk0G d coef m ζ‖
            = ((m : ℝ) + 1) * ‖pk0G d coef m ζ‖ := by ring
          _ ≤ ((m : ℝ) + 1) * (4 * ∑ i ∈ Finset.range (d + 1), |coef m i|) :=
              mul_le_mul_of_nonneg_left hgm (by positivity)
      rw [htr]; linarith
  -- Combine corner and away bounds for `bCothHat`
  set C_cor : ℝ := (|G1| * Cbc_cor + 2) * Real.exp CF + M_poly
  set C_aw : ℝ := (|G1| * Cbc_aw + 2) * Real.exp CF + M_poly
  have hCcor_pos : 0 < C_cor := by dsimp [C_cor]; positivity
  have hCaw_pos : 0 < C_aw := by dsimp [C_aw]; positivity
  refine ⟨max C_aw (2 * C_cor), lt_of_lt_of_le hCaw_pos (le_max_left _ _), fun ζ hζ hI1 hI2 => ?_⟩
  have hlog_nine_four : Real.log (9 / 4 : ℝ) ≤ 1 := by
    have h1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
  have h1sq : ∀ z : ℂ, z ^ 2 + 1 = (z + Complex.I) * (z - Complex.I) := fun z => by
    ring_nf; rw [Complex.I_sq]; ring
  have hcor_step : ∀ z : ℂ, z ∈ closedFourthQuad → z ≠ -Complex.I → ‖z + Complex.I‖ < 1 / 4 →
      pk0W K d coef z ≤ C_cor * (1 + |Real.log ‖z + Complex.I‖|) := by
    intro z hz hzne hzr
    have hL1 : 1 ≤ 1 + |Real.log ‖z + Complex.I‖| := by linarith [abs_nonneg (Real.log ‖z + Complex.I‖)]
    have hbc := hCbc_cor z hz hzne hzr.le
    calc pk0W K d coef z
        ≤ (|G1| * ‖bCothHat z‖ + 2) * Real.exp CF + M_poly := hW_via_bc z hz.1
      _ ≤ (|G1| * (Cbc_cor * (1 + |Real.log ‖z + Complex.I‖|)) + 2 * (1 + |Real.log ‖z + Complex.I‖|)) *
            Real.exp CF + M_poly * (1 + |Real.log ‖z + Complex.I‖|) := by
          have h1 : |G1| * ‖bCothHat z‖ ≤ |G1| * (Cbc_cor * (1 + |Real.log ‖z + Complex.I‖|)) :=
            mul_le_mul_of_nonneg_left hbc (abs_nonneg _)
          have h2 : (2 : ℝ) ≤ 2 * (1 + |Real.log ‖z + Complex.I‖|) := by linarith
          have h3 : M_poly ≤ M_poly * (1 + |Real.log ‖z + Complex.I‖|) := le_mul_of_one_le_right hMp_nn hL1
          have h4 := mul_le_mul_of_nonneg_right (add_le_add h1 h2) (Real.exp_pos CF).le
          linarith
      _ = C_cor * (1 + |Real.log ‖z + Complex.I‖|) := by dsimp [C_cor]; ring
  by_cases h1 : ‖ζ + Complex.I‖ < 1 / 4
  · have him : ζ.im ≤ 0 := by
      have h := Complex.abs_im_le_norm (ζ + Complex.I)
      simp only [Complex.add_im, Complex.I_im] at h
      linarith [(abs_le.mp (h.trans h1.le)).2]
    have hζmI : ‖ζ - Complex.I‖ ≤ 9 / 4 := by
      have heq : ζ - Complex.I = (ζ + Complex.I) - 2 * Complex.I := by ring
      rw [heq]
      calc ‖(ζ + Complex.I) - 2 * Complex.I‖
          ≤ ‖ζ + Complex.I‖ + ‖2 * Complex.I‖ := norm_sub_le _ _
        _ = ‖ζ + Complex.I‖ + 2 := by rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
        _ ≤ 9 / 4 := by linarith
    have hr_pos : 0 < ‖ζ + Complex.I‖ := norm_pos_iff.mpr (by intro h; apply hI1; linear_combination h)
    have hsq_pos : 0 < ‖ζ ^ 2 + 1‖ := by
      rw [h1sq, norm_mul]; exact mul_pos hr_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hI2))
    have hsq_le : ‖ζ ^ 2 + 1‖ ≤ (9 / 4) * ‖ζ + Complex.I‖ := by
      rw [h1sq, norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hζmI hr_pos.le
    have hlog_le : 1 + |Real.log ‖ζ + Complex.I‖| ≤ 2 * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := by
      have hnp : Real.log ‖ζ + Complex.I‖ ≤ 0 := Real.log_nonpos hr_pos.le (by linarith)
      rw [abs_of_nonpos hnp]
      have hmono := Real.log_le_log hsq_pos hsq_le
      rw [Real.log_mul (by norm_num) hr_pos.ne'] at hmono
      linarith [le_max_right (0 : ℝ) (-Real.log ‖ζ ^ 2 + 1‖),
        le_max_left (0 : ℝ) (-Real.log ‖ζ ^ 2 + 1‖)]
    calc pk0W K d coef ζ
        ≤ C_cor * (1 + |Real.log ‖ζ + Complex.I‖|) := hcor_step ζ ⟨hζ, him⟩ hI1 h1
      _ ≤ C_cor * (2 * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖))) :=
          mul_le_mul_of_nonneg_left hlog_le hCcor_pos.le
      _ = (2 * C_cor) * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := by ring
      _ ≤ max C_aw (2 * C_cor) * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [le_max_left (0 : ℝ) (-Real.log ‖ζ ^ 2 + 1‖)])
  · by_cases h2 : ‖ζ - Complex.I‖ < 1 / 4
    · set z : ℂ := starRingEnd ℂ ζ with hz_def
      have hz_re : 0 ≤ z.re := by simpa [hz_def] using hζ
      have hz_pI : ‖z + Complex.I‖ = ‖ζ - Complex.I‖ := by
        have : z + Complex.I = starRingEnd ℂ (ζ - Complex.I) := by simp [hz_def]
        rw [this, RCLike.norm_conj]
      have hz_sq : ‖z ^ 2 + 1‖ = ‖ζ ^ 2 + 1‖ := by
        have : z ^ 2 + 1 = starRingEnd ℂ (ζ ^ 2 + 1) := by simp [hz_def, map_pow]
        rw [this, RCLike.norm_conj]
      have hz_im : z.im ≤ 0 := by
        have h := Complex.abs_im_le_norm (z + Complex.I)
        simp only [Complex.add_im, Complex.I_im] at h
        linarith [(abs_le.mp (h.trans (hz_pI ▸ h2).le)).2]
      have hz_ne1 : z ≠ -Complex.I := by
        intro h; apply hI2; have := congrArg (starRingEnd ℂ) h; simpa [hz_def] using this
      have hz_ne2 : z ≠ Complex.I := by
        intro h; apply hI1; have := congrArg (starRingEnd ℂ) h; simpa [hz_def] using this
      have hzmI_le : ‖z - Complex.I‖ ≤ 9 / 4 := by
        have heq : z - Complex.I = (z + Complex.I) - 2 * Complex.I := by ring
        rw [heq]
        calc ‖(z + Complex.I) - 2 * Complex.I‖
            ≤ ‖z + Complex.I‖ + ‖2 * Complex.I‖ := norm_sub_le _ _
          _ = ‖z + Complex.I‖ + 2 := by rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
          _ ≤ 9 / 4 := by linarith [hz_pI]
      have hr_pos : 0 < ‖z + Complex.I‖ := norm_pos_iff.mpr (by intro h; apply hz_ne1; linear_combination h)
      have hsq_pos : 0 < ‖z ^ 2 + 1‖ := by
        rw [h1sq, norm_mul]; exact mul_pos hr_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne2))
      have hsq_le : ‖z ^ 2 + 1‖ ≤ (9 / 4) * ‖z + Complex.I‖ := by
        rw [h1sq, norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hzmI_le hr_pos.le
      have hlog_le : 1 + |Real.log ‖z + Complex.I‖| ≤ 2 * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := by
        have hnp : Real.log ‖z + Complex.I‖ ≤ 0 := Real.log_nonpos hr_pos.le (by linarith [hz_pI])
        rw [abs_of_nonpos hnp]
        have hmono := Real.log_le_log hsq_pos hsq_le
        rw [Real.log_mul (by norm_num) hr_pos.ne', hz_sq] at hmono
        linarith [le_max_right (0 : ℝ) (-Real.log ‖ζ ^ 2 + 1‖),
          le_max_left (0 : ℝ) (-Real.log ‖ζ ^ 2 + 1‖)]
      rw [← pk0W_conj K d coef hζ, ← hz_def]
      calc pk0W K d coef z
          ≤ C_cor * (1 + |Real.log ‖z + Complex.I‖|) := hcor_step z ⟨hz_re, hz_im⟩ hz_ne1 (hz_pI ▸ h2)
        _ ≤ C_cor * (2 * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖))) :=
            mul_le_mul_of_nonneg_left hlog_le hCcor_pos.le
        _ = (2 * C_cor) * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := by ring
        _ ≤ max C_aw (2 * C_cor) * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (by linarith [le_max_left (0 : ℝ) (-Real.log ‖ζ ^ 2 + 1‖)])
    · push Not at h1 h2
      have hge1 : 1 ≤ 1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖) := by
        linarith [le_max_left (0 : ℝ) (-Real.log ‖ζ ^ 2 + 1‖)]
      have hbc := hCbc_aw ζ hζ h1 h2
      have hW_le : pk0W K d coef ζ ≤ C_aw := by
        calc pk0W K d coef ζ
            ≤ (|G1| * ‖bCothHat ζ‖ + 2) * Real.exp CF + M_poly := hW_via_bc ζ hζ
          _ ≤ (|G1| * Cbc_aw + 2) * Real.exp CF + M_poly := by
              have := mul_le_mul_of_nonneg_left hbc (abs_nonneg G1)
              have := mul_le_mul_of_nonneg_right (add_le_add_right this 2) (Real.exp_pos CF).le
              linarith
      calc pk0W K d coef ζ ≤ C_aw := hW_le
        _ ≤ max C_aw (2 * C_cor) := le_max_left _ _
        _ ≤ max C_aw (2 * C_cor) * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) :=
            le_mul_of_one_le_right (le_trans hCaw_pos.le (le_max_left _ _)) hge1

/-- **Vertical end-cap / slit-strip Wiener growth `W_{K, 0}(ζ_{b_t}(R + i y)) = O(1 + R)`**
(`spinnotes:K2`(1), universal constant independent of `b_t > 0`). -/
theorem pk0W_zetaB_le (K d : ℕ) (coef : ℕ → ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt : ℝ}, 0 < bt → ∀ {b : ℂ}, b ∈ slitStrip bt →
      pk0W K d coef (zetaB (aOfBt bt) b) ≤ C * (1 + |b.re|) := by
  obtain ⟨Cg, hCg_pos, hCg⟩ := pk0W_le_global K d coef
  refine ⟨Cg * (2 * π), by positivity, fun {bt} hbt {b} hb => ?_⟩
  set ζ : ℂ := zetaB (aOfBt bt) b with hζ_def
  have hζ_re : 0 < ζ.re := zetaB_re_pos hbt hb
  have hI1 : ζ ≠ -Complex.I := by intro h; rw [h] at hζ_re; simp at hζ_re
  have hI2 : ζ ≠ Complex.I := by intro h; rw [h] at hζ_re; simp at hζ_re
  have hcosh_le : ‖Complex.cosh ((π : ℂ) * b)‖ ≤ Real.exp (π * |b.re|) := by
    have h1 := bCoth_norm_cosh_le_cosh_re ((π : ℂ) * b)
    have hre : ((π : ℂ) * b).re = π * b.re := by simp
    rw [hre, ← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos] at h1
    refine h1.trans ?_
    rw [Real.cosh_eq]
    have hneg : Real.exp (-(π * |b.re|)) ≤ Real.exp (π * |b.re|) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, abs_nonneg b.re])
    linarith
  have hsq_ge : Real.exp (-(2 * π * |b.re|)) ≤ ‖ζ ^ 2 + 1‖ := by
    rw [hζ_def, zetaB_sq_add_one hb, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hA_pos : 0 < aOfBt bt := aOfBt_pos hbt
    rw [abs_of_pos (show 0 < 1 + aOfBt bt by linarith)]
    have hc_pos : 0 < ‖Complex.cosh ((π : ℂ) * b)‖ := norm_pos_iff.mpr (cosh_ne_zero hb.1)
    have hsq_c : ‖Complex.cosh ((π : ℂ) * b)‖ ^ 2 ≤ Real.exp (2 * π * |b.re|) := by
      have h2 := pow_le_pow_left₀ hc_pos.le hcosh_le 2
      have hexp2 : Real.exp (π * |b.re|) ^ 2 = Real.exp (2 * π * |b.re|) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rwa [hexp2] at h2
    calc Real.exp (-(2 * π * |b.re|))
        = 1 / Real.exp (2 * π * |b.re|) := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / ‖Complex.cosh ((π : ℂ) * b)‖ ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hsq_c
      _ ≤ (1 + aOfBt bt) / ‖Complex.cosh ((π : ℂ) * b)‖ ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hneg_log : -Real.log ‖ζ ^ 2 + 1‖ ≤ 2 * π * |b.re| := by
    have h1 := Real.log_le_log (Real.exp_pos _) hsq_ge
    rw [Real.log_exp] at h1
    linarith
  have hmax : 1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖) ≤ 2 * π * (1 + |b.re|) := by
    have : max 0 (-Real.log ‖ζ ^ 2 + 1‖) ≤ 2 * π * |b.re| := max_le (by positivity) hneg_log
    nlinarith [Real.pi_gt_three]
  calc pk0W K d coef ζ
      ≤ Cg * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := hCg ζ hζ_re.le hI1 hI2
    _ ≤ Cg * (2 * π * (1 + |b.re|)) := mul_le_mul_of_nonneg_left hmax hCg_pos.le
    _ = Cg * (2 * π) * (1 + |b.re|) := by ring

/-- **Strip-edge Wiener growth `W_{K, 0}(-i/s) = O(1 + u_0(s))`** (`spinnotes:K2`(1)). -/
theorem pk0W_edge_le_edgeU0 (K d : ℕ) (coef : ℕ → ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ioo (0 : ℝ) 1,
      pk0W K d coef (-Complex.I / (s : ℂ)) ≤ C * (1 + edgeU0 s) := by
  obtain ⟨Cg, hCg_pos, hCg⟩ := pk0W_le_global K d coef
  refine ⟨Cg * (2 * π), by positivity, fun s hs => ?_⟩
  set ζ : ℂ := -Complex.I / (s : ℂ) with hζ_def
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.1.ne'
  have hre : 0 ≤ ζ.re := by rw [hζ_def, Complex.div_ofReal_re]; simp
  have hI1 : ζ ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h
    rw [hζ_def, Complex.div_ofReal_im] at this
    simp only [Complex.neg_im, Complex.I_im] at this
    have : s = 1 := by field_simp [hs.1.ne'] at this; linarith
    linarith [hs.2]
  have hI2 : ζ ≠ Complex.I := by
    intro h; have := congrArg Complex.im h
    rw [hζ_def, Complex.div_ofReal_im] at this
    simp only [Complex.neg_im, Complex.I_im] at this
    have hneg : (-1 : ℝ) / s < 0 := div_neg_of_neg_of_pos (by norm_num) hs.1
    linarith
  have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hsq : ‖ζ ^ 2 + 1‖ = (1 - s ^ 2) / s ^ 2 := by
    have h1 : ζ ^ 2 + 1 = -(((1 - s ^ 2) / s ^ 2 : ℝ) : ℂ) := by
      rw [hζ_def, div_pow, neg_sq, Complex.I_sq]; push_cast; field_simp [hsC]; ring
    rw [h1, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hu0_nn : 0 ≤ edgeU0 s := by
    unfold edgeU0
    exact div_nonneg (Real.arsinh_nonneg_iff.mpr
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs.1.le) (Real.sqrt_nonneg _))) Real.pi_pos.le
  have hch_sq : Real.cosh (π * edgeU0 s) ^ 2 = (1 + s ^ 2) / (1 - s ^ 2) := by
    have hsh : Real.sinh (π * edgeU0 s) = √2 * s / √(1 - s ^ 2) := by
      unfold edgeU0; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
    rw [Real.cosh_sq, hsh, div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt h1ms2.le]
    field_simp [h1ms2.ne']; ring
  have hch_le : Real.cosh (π * edgeU0 s) ≤ Real.exp (π * edgeU0 s) := by
    rw [Real.cosh_eq]
    have : Real.exp (-(π * edgeU0 s)) ≤ Real.exp (π * edgeU0 s) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith
  have hsq_ge : Real.exp (-(2 * π * edgeU0 s)) ≤ ‖ζ ^ 2 + 1‖ := by
    rw [hsq]
    have h1 : (1 + s ^ 2) / (1 - s ^ 2) ≤ Real.exp (2 * π * edgeU0 s) := by
      rw [← hch_sq]
      have h2 := pow_le_pow_left₀ (Real.cosh_pos _).le hch_le 2
      have hexp2 : Real.exp (π * edgeU0 s) ^ 2 = Real.exp (2 * π * edgeU0 s) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rwa [hexp2] at h2
    have hs2_le : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have h2 : (1 - s ^ 2) / (1 + s ^ 2) ≤ (1 - s ^ 2) / s ^ 2 :=
      div_le_div_of_nonneg_left h1ms2.le (pow_pos hs.1 2) (by nlinarith)
    calc Real.exp (-(2 * π * edgeU0 s))
        = 1 / Real.exp (2 * π * edgeU0 s) := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / ((1 + s ^ 2) / (1 - s ^ 2)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) h1
      _ = (1 - s ^ 2) / (1 + s ^ 2) := by rw [one_div_div]
      _ ≤ (1 - s ^ 2) / s ^ 2 := h2
  have hneg_log : -Real.log ‖ζ ^ 2 + 1‖ ≤ 2 * π * edgeU0 s := by
    have h1 := Real.log_le_log (Real.exp_pos _) hsq_ge
    rw [Real.log_exp] at h1
    linarith
  have hmax : 1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖) ≤ 2 * π * (1 + edgeU0 s) := by
    have : max 0 (-Real.log ‖ζ ^ 2 + 1‖) ≤ 2 * π * edgeU0 s := max_le (by positivity) hneg_log
    nlinarith [Real.pi_gt_three]
  calc pk0W K d coef ζ
      ≤ Cg * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := hCg ζ hre hI1 hI2
    _ ≤ Cg * (2 * π * (1 + edgeU0 s)) := mul_le_mul_of_nonneg_left hmax hCg_pos.le
    _ = Cg * (2 * π) * (1 + edgeU0 s) := by ring

/-- **Strip-edge Wiener growth `W_{K, 0}(-i/s) = O(1 + u(s; A))`** (`spinnotes:K2`(1), `A ≥ 0`). -/
theorem pk0W_edge_le_edgeU (K d : ℕ) (coef : ℕ → ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ}, 0 ≤ A → ∀ s ∈ Ioo (0 : ℝ) 1,
      pk0W K d coef (-Complex.I / (s : ℂ)) ≤ C * (1 + edgeU A s) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := pk0W_edge_le_edgeU0 K d coef
  refine ⟨2 * C0, by positivity, fun {A} hA s hs => ?_⟩
  have hu := edgeU0_le_edgeU_add_one hA hs.1 hs.2
  have h1 : 1 + edgeU0 s ≤ 2 * (1 + edgeU A s) := by
    have hu_nn : 0 ≤ edgeU A s := by
      unfold edgeU
      have hsh0 : 0 ≤ Real.sinh (π * edgeU0 s) := by
        unfold edgeU0; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
        exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs.1.le) (Real.sqrt_nonneg _)
      exact div_nonneg (Real.arsinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg _) hsh0)) Real.pi_pos.le
    linarith
  calc pk0W K d coef (-Complex.I / (s : ℂ))
      ≤ C0 * (1 + edgeU0 s) := hC0 s hs
    _ ≤ C0 * (2 * (1 + edgeU A s)) := mul_le_mul_of_nonneg_left h1 hC0_pos.le
    _ = 2 * C0 * (1 + edgeU A s) := by ring

/-- **Slit Wiener growth `W_{K, 0}(-i v) = O(1 + slitX 1 v)`** (`spinnotes:K2`(1)). -/
theorem pk0W_slit_le_slitX_one (K d : ℕ) (coef : ℕ → ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Ico (0 : ℝ) 1,
      pk0W K d coef (-Complex.I * (v : ℂ)) ≤ C * (1 + slitX 1 v) := by
  obtain ⟨Cg, hCg_pos, hCg⟩ := pk0W_le_global K d coef
  refine ⟨Cg * (2 * π), by positivity, fun v hv => ?_⟩
  set ζ : ℂ := -Complex.I * (v : ℂ) with hζ_def
  have hre : 0 ≤ ζ.re := by simp [hζ_def]
  have hI1 : ζ ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h; simp [hζ_def] at this; linarith [hv.2]
  have hI2 : ζ ≠ Complex.I := by
    intro h; have := congrArg Complex.im h; simp [hζ_def] at this; linarith [hv.1]
  have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hsq : ‖ζ ^ 2 + 1‖ = 1 - v ^ 2 := by
    have h1 : ζ ^ 2 + 1 = ((1 - v ^ 2 : ℝ) : ℂ) := by
      rw [hζ_def]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [h1, Complex.norm_real, Real.norm_of_nonneg h1mv2.le]
  set x0 : ℝ := slitX 1 v with hx0_def
  have hx0_nn : 0 ≤ x0 := by
    rw [hx0_def]; unfold slitX
    exact div_nonneg (Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _)) Real.pi_pos.le
  have hch_sq : Real.cosh (π * x0) ^ 2 = 2 / (1 - v ^ 2) := by
    have hsh : Real.sinh (π * x0) ^ 2 = (1 + v ^ 2) / (1 - v ^ 2) := by
      rw [hx0_def, sinh_slitX, Real.sq_sqrt (by positivity)]
    rw [Real.cosh_sq, hsh]; field_simp [h1mv2.ne']; ring
  have hch_le : Real.cosh (π * x0) ≤ Real.exp (π * x0) := by
    rw [Real.cosh_eq]
    have : Real.exp (-(π * x0)) ≤ Real.exp (π * x0) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith
  have hsq_ge : Real.exp (-(2 * π * x0)) ≤ ‖ζ ^ 2 + 1‖ := by
    rw [hsq]
    have h1 : 2 / (1 - v ^ 2) ≤ Real.exp (2 * π * x0) := by
      rw [← hch_sq]
      have h2 := pow_le_pow_left₀ (Real.cosh_pos _).le hch_le 2
      have hexp2 : Real.exp (π * x0) ^ 2 = Real.exp (2 * π * x0) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rwa [hexp2] at h2
    calc Real.exp (-(2 * π * x0))
        = 1 / Real.exp (2 * π * x0) := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / (2 / (1 - v ^ 2)) := div_le_div_of_nonneg_left zero_le_one (by positivity) h1
      _ = (1 - v ^ 2) / 2 := by rw [one_div_div]
      _ ≤ 1 - v ^ 2 := by linarith
  have hneg_log : -Real.log ‖ζ ^ 2 + 1‖ ≤ 2 * π * x0 := by
    have h1 := Real.log_le_log (Real.exp_pos _) hsq_ge
    rw [Real.log_exp] at h1
    linarith
  have hmax : 1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖) ≤ 2 * π * (1 + x0) := by
    have : max 0 (-Real.log ‖ζ ^ 2 + 1‖) ≤ 2 * π * x0 := max_le (by positivity) hneg_log
    nlinarith [Real.pi_gt_three]
  calc pk0W K d coef ζ
      ≤ Cg * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := hCg ζ hre hI1 hI2
    _ ≤ Cg * (2 * π * (1 + x0)) := mul_le_mul_of_nonneg_left hmax hCg_pos.le
    _ = Cg * (2 * π) * (1 + x0) := by ring

/-- Pointwise bound `‖h_{K, 0}(ζ)‖ ≤ W_{K, 0}(ζ)` on `{Re ζ ≥ 0}` (since `‖q_*‖ ≤ 1`). -/
lemma norm_pk0H_le_pk0W {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    ‖pk0H K d coef ζ‖ ≤ pk0W K d coef ζ := by
  unfold pk0H pk0W
  rw [pk0P_eq_symbolP hK]
  unfold symbolP
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_mul, norm_pow]
  have hq : ‖Complex.exp (-FStarHat ζ)‖ ^ r ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (norm_p4DataHat_qs_le_one hζ)
  calc ‖pk0TildeG K d coef r ζ‖ * ‖Complex.exp (-FStarHat ζ)‖ ^ r
      ≤ ‖pk0TildeG K d coef r ζ‖ * 1 := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    _ = ‖pk0TildeG K d coef r ζ‖ := mul_one _

/-- **At-most-linear growth of `h_{K, 0}(ζ_{b_t}(b))` on `slitStrip bt`** (`spinnotes:K2`(1),
"The same cap argument applies to `h`"). -/
theorem norm_pk0H_zetaB_le {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt : ℝ}, 0 < bt → ∀ {b : ℂ}, b ∈ slitStrip bt →
      ‖pk0H K d coef (zetaB (aOfBt bt) b)‖ ≤ C * (1 + |b.re|) := by
  obtain ⟨C, hC_pos, hC⟩ := pk0W_zetaB_le K d coef
  refine ⟨C, hC_pos, fun {bt} hbt {b} hb => ?_⟩
  exact (norm_pk0H_le_pk0W hK d coef (zetaB_re_pos hbt hb).le).trans (hC hbt hb)

/-! ### Section 3: Multiplied slice, upper Poisson–Jensen, `eq:K14`, and inversion (`K.2`(1)) -/

/-- The `P_{K, 0}`-multiplied `(N, μ)`-step slice on `slitStrip bt` (`spinnotes:K2`(1)):
`F^{(M_{K,0}, k)}_{Φ, j}(b) = ∑' n, m_n(ζ_{b_t}(b)) * H^{(8, N, μ)}_{Φ, j + k + n}(b)`. -/
noncomputable def pk0MultSlice (K d : ℕ) (coef : ℕ → ℕ → ℝ) (bt a : ℝ) (Φ : ℝ × ℝ → ℝ)
    (N μ j k : ℕ) (b : ℂ) : ℂ :=
  let Δ : ℝ := (j : ℝ) / (2 * a)
  let ζ : ℂ := zetaB (aOfBt bt) b
  multSlice a Φ N μ j k (multCoeff (a * Δ) (pk0P K d coef ζ)) b

lemma pk0_summable_and_tsum_norm_multCoeff {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    (c : ℝ) (ζ : ℂ) :
    Summable (fun n : ℕ => ‖multCoeff c (pk0P K d coef ζ) n‖) ∧
    ∑' n : ℕ, ‖multCoeff c (pk0P K d coef ζ) n‖ ≤ Real.exp (|c| * pk0W K d coef ζ) := by
  have heq : pk0P K d coef ζ = symbolP K (fun r => pk0TildeG K d coef r ζ) :=
    funext (pk0P_eq_symbolP hK d coef ζ)
  rw [heq]
  exact summable_and_tsum_norm_multCoeff_symbolP_le c K (fun r => pk0TildeG K d coef r ζ)

/-- **Vertical end-cap / global growth of `pk0MultSlice` on `slitStrip bt`** (`spinnotes:K2`(1)):
`‖F^{(M_{K,0}, k)}_{Φ, j}(b)‖ ≤ 204800 π² N² μ a² M[Φ] exp(a Δ C_W (1 + |Re b|))`. -/
theorem norm_pk0MultSlice_le {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) :
    ∃ CW : ℝ, 0 < CW ∧ ∀ {bt a : ℝ}, 0 < bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {b : ℂ}, b ∈ slitStrip bt →
        ‖pk0MultSlice K d coef bt a Φ N μ j k b‖ ≤
          204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
            (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            Real.exp (a * ((j : ℝ) / (2 * a)) * CW * (1 + |b.re|)) := by
  obtain ⟨CW, hCW_pos, hCW⟩ := pk0W_zetaB_le K d coef
  refine ⟨CW, hCW_pos, fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ {b} hb => ?_⟩
  set Δ : ℝ := (j : ℝ) / (2 * a)
  set ζ : ℂ := zetaB (aOfBt bt) b
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
    dsimp [B]; positivity
  obtain ⟨hsum_m, htsum_m⟩ := pk0_summable_and_tsum_norm_multCoeff hK d coef (a * Δ) ζ
  have haΔ_nn : 0 ≤ a * Δ := by dsimp [Δ]; positivity
  have hsum_term : Summable fun n : ℕ =>
      ‖multCoeff (a * Δ) (pk0P K d coef ζ) n * h8F a Φ N μ (j + k + n) b‖ :=
    (hsum_m.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) hb.1.le hΦ) (norm_nonneg _)
  have h1 : ‖pk0MultSlice K d coef bt a Φ N μ j k b‖ ≤
      ∑' n : ℕ, ‖multCoeff (a * Δ) (pk0P K d coef ζ) n * h8F a Φ N μ (j + k + n) b‖ :=
    norm_tsum_le_tsum_norm hsum_term
  have h2 : ∑' n : ℕ, ‖multCoeff (a * Δ) (pk0P K d coef ζ) n * h8F a Φ N μ (j + k + n) b‖ ≤
      ∑' n : ℕ, ‖multCoeff (a * Δ) (pk0P K d coef ζ) n‖ * B :=
    hsum_term.tsum_le_tsum (fun n => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) hb.1.le hΦ) (norm_nonneg _))
      (hsum_m.mul_right B)
  rw [tsum_mul_right] at h2
  have hW_bd := hCW hbt hb
  have htsum_le : ∑' n : ℕ, ‖multCoeff (a * Δ) (pk0P K d coef ζ) n‖ ≤
      Real.exp (a * Δ * CW * (1 + |b.re|)) := by
    refine htsum_m.trans (Real.exp_le_exp.mpr ?_)
    rw [abs_of_nonneg haΔ_nn, mul_assoc (a * Δ)]
    exact mul_le_mul_of_nonneg_left hW_bd haΔ_nn
  calc ‖pk0MultSlice K d coef bt a Φ N μ j k b‖
      ≤ (∑' n : ℕ, ‖multCoeff (a * Δ) (pk0P K d coef ζ) n‖) * B := h1.trans h2
    _ ≤ Real.exp (a * Δ * CW * (1 + |b.re|)) * B := mul_le_mul_of_nonneg_right htsum_le hB_nn
    _ = B * Real.exp (a * Δ * CW * (1 + |b.re|)) := mul_comm _ _

/-- Evenness of `pk0MultSlice` on `ℂ`. -/
theorem pk0MultSlice_neg {K : ℕ} (d : ℕ) (coef : ℕ → ℕ → ℝ) {bt a : ℝ} (ha : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {N : ℕ} (hN1 : 1 ≤ N) (μ j k : ℕ) (b : ℂ) :
    pk0MultSlice K d coef bt a Φ N μ j k (-b) = pk0MultSlice K d coef bt a Φ N μ j k b := by
  unfold pk0MultSlice multSlice
  refine tsum_congr fun n => ?_
  rw [zetaB_neg, (spinZ_H8_strip ha hΦ hN1 μ (j + k + n)).2.2 b]

/-- Conjugation symmetry of `pk0MultSlice` on `slitStrip bt`. -/
theorem pk0MultSlice_conj {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) {bt a : ℝ}
    (hbt : 0 < bt) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) {b : ℂ} (hb : b ∈ slitStrip bt) :
    pk0MultSlice K d coef bt a Φ N μ j k (starRingEnd ℂ b) =
      starRingEnd ℂ (pk0MultSlice K d coef bt a Φ N μ j k b) := by
  unfold pk0MultSlice multSlice
  have hζ_re : 0 < (zetaB (aOfBt bt) b).re := zetaB_re_pos hbt hb
  rw [zetaB_conj (sub_sinh_sq_mem_slitPlane hbt hb), Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [map_mul, h8F_conj a Φ N μ (j + k + n) b]
  congr 1
  have heq1 : pk0P K d coef (starRingEnd ℂ (zetaB (aOfBt bt) b)) =
      symbolP K (fun r => pk0TildeG K d coef r (starRingEnd ℂ (zetaB (aOfBt bt) b))) :=
    funext (pk0P_eq_symbolP hK d coef _)
  have heq2 : pk0P K d coef (zetaB (aOfBt bt) b) =
      symbolP K (fun r => pk0TildeG K d coef r (zetaB (aOfBt bt) b)) :=
    funext (pk0P_eq_symbolP hK d coef _)
  rw [heq1, heq2, ← conj_multCoeff_symbolP]
  congr 2
  ext r
  exact pk0TildeG_conj K d coef r hζ_re.le

lemma multCoeff_pk0P_differentiableOn {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    (c : ℝ) (n : ℕ) :
    DifferentiableOn ℂ (fun ζ => multCoeff c (pk0P K d coef ζ) n) {ζ : ℂ | 0 < ζ.re} := by
  have heq : (fun ζ => multCoeff c (pk0P K d coef ζ) n) =
      fun ζ => multCoeff c (symbolP K (fun r => pk0TildeG K d coef r ζ)) n := by
    ext ζ; congr 1; exact funext (pk0P_eq_symbolP hK d coef ζ)
  rw [heq]
  exact differentiableOn_multCoeff_symbolP c (fun r ζ => pk0TildeG K d coef r ζ) K
    (fun r _ _ => pk0TildeG_differentiableOn K d coef r) n

lemma multCoeff_pk0P_continuousOn {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    (c : ℝ) (n : ℕ) :
    ContinuousOn (fun ζ => multCoeff c (pk0P K d coef ζ) n)
      ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
  have heq : (fun ζ => multCoeff c (pk0P K d coef ζ) n) =
      fun ζ => multCoeff c (symbolP K (fun r => pk0TildeG K d coef r ζ)) n := by
    ext ζ; congr 1; exact funext (pk0P_eq_symbolP hK d coef ζ)
  rw [heq]
  exact continuousOn_multCoeff_symbolP c (fun r ζ => pk0TildeG K d coef r ζ) K
    (fun r _ _ => pk0TildeG_continuousOn K d coef r) n

/-- Locally uniform Cauchy bound for `multCoeff c (pk0P K d coef ζ) n` at radius `ρ = 2` near any
`ζ₀ ∈ {Re ζ ≥ 0} \ {±i}` (for uniform convergence and holomorphy / boundary limits). -/
lemma exists_local_cauchy_bound_pk0P {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) (c : ℝ)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ ζ ∈ ({z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}),
      ‖ζ - ζ₀‖ < δ → ∀ n : ℕ, ‖multCoeff c (pk0P K d coef ζ) n‖ ≤ (1 / 2 : ℝ) ^ n * M := by
  have hW_cont : ContinuousWithinAt (pk0W K d coef) ({z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}) ζ₀ :=
    tendsto_finset_sum_pk0 _ _ _ fun r _ => (pk0TildeG_continuousOn K d coef r ζ₀ hζ₀).norm
  have hW_ev := hW_cont.eventually (Iio_mem_nhds (lt_add_one (pk0W K d coef ζ₀)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hW_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := hW_ev
  set W0 : ℝ := pk0W K d coef ζ₀ + 1
  have hW0_nn : 0 ≤ W0 := by dsimp [W0]; linarith [pk0W_nonneg K d coef ζ₀]
  refine ⟨δ, Real.exp (|c| * ((2 : ℝ) ^ K * W0)), hδ_pos, (Real.exp_pos _).le,
    fun ζ hζ hdist n => ?_⟩
  have hW_le : pk0W K d coef ζ ≤ W0 := (hδ (by rwa [dist_eq_norm]) hζ).le
  have hC : ‖multCoeff c (pk0P K d coef ζ) n‖ ≤
      (2 : ℝ)⁻¹ ^ n * Real.exp (|c| * ((2 : ℝ) ^ K * W0)) := by
    have heq : pk0P K d coef ζ = symbolP K (fun r => pk0TildeG K d coef r ζ) :=
      funext (pk0P_eq_symbolP hK d coef ζ)
    rw [heq]
    -- Use `multCoeff_cauchy` on `q ↦ (c / |c|)` or `multCoeff_cauchy` directly for `|c|` / `c`
    have hbd : ∀ q : ℂ, ‖q‖ = 2 →
        ((c : ℂ) * symbolP K (fun r => pk0TildeG K d coef r ζ) q).re ≤ |c| * ((2 : ℝ) ^ K * W0) := by
      intro q hq
      have hP : ‖symbolP K (fun r => pk0TildeG K d coef r ζ) q‖ ≤ (2 : ℝ) ^ K * W0 := by
        unfold symbolP
        calc ‖∑ r ∈ Finset.Icc 1 K, pk0TildeG K d coef r ζ * q ^ r‖
            ≤ ∑ r ∈ Finset.Icc 1 K, ‖pk0TildeG K d coef r ζ * q ^ r‖ := norm_sum_le _ _
          _ ≤ ∑ r ∈ Finset.Icc 1 K, ‖pk0TildeG K d coef r ζ‖ * (2 : ℝ) ^ K := by
              refine Finset.sum_le_sum fun r hr => ?_
              rw [norm_mul, norm_pow, hq]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ one_le_two (Finset.mem_Icc.mp hr).2) (norm_nonneg _)
          _ = (2 : ℝ) ^ K * pk0W K d coef ζ := by rw [← Finset.sum_mul, mul_comm]; rfl
          _ ≤ (2 : ℝ) ^ K * W0 := mul_le_mul_of_nonneg_left hW_le (by positivity)
      calc ((c : ℂ) * symbolP K (fun r => pk0TildeG K d coef r ζ) q).re
          ≤ ‖(c : ℂ) * symbolP K (fun r => pk0TildeG K d coef r ζ) q‖ := Complex.re_le_norm _
        _ = |c| * ‖symbolP K (fun r => pk0TildeG K d coef r ζ) q‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |c| * ((2 : ℝ) ^ K * W0) := mul_le_mul_of_nonneg_left hP (abs_nonneg c)
    have hmc := multCoeff_cauchy (a := 1) zero_le_one
      (P := fun q => (c : ℂ) * symbolP K (fun r => pk0TildeG K d coef r ζ) q)
      ((differentiable_const _).mul (differentiable_symbolP K _)) two_pos hbd n
    have hmc_eq : multCoeff 1 (fun q => (c : ℂ) * symbolP K (fun r => pk0TildeG K d coef r ζ) q) n =
        multCoeff c (symbolP K (fun r => pk0TildeG K d coef r ζ)) n := by
      unfold multCoeff; congr 3; ext q; simp
    rw [hmc_eq, one_mul] at hmc
    exact hmc
  simpa [one_div] using hC

/-- **Holomorphy of `pk0MultSlice` on `slitStrip bt`** (`spinnotes:K2`(1)). -/
theorem pk0MultSlice_differentiableOn {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a) {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    (hμ : 1 ≤ μ) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    DifferentiableOn ℂ (pk0MultSlice K d coef bt a Φ N μ j k) (slitStrip bt) := by
  set Δ : ℝ := (j : ℝ) / (2 * a)
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
    dsimp [B]; positivity
  intro b₀ hb₀
  set ζ₀ : ℂ := zetaB (aOfBt bt) b₀
  have hζ₀_re : 0 < ζ₀.re := zetaB_re_pos hbt hb₀
  have hζ₀_mem : ζ₀ ∈ {z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I} := by
    refine ⟨hζ₀_re.le, ?_⟩
    rintro (h | h) <;> (rw [h] at hζ₀_re; simp at hζ₀_re)
  obtain ⟨δ, M, hδ_pos, hM_nn, hbd⟩ := exists_local_cauchy_bound_pk0P hK d coef (a * Δ) hζ₀_mem
  have hζ_cont : ContinuousAt (zetaB (aOfBt bt)) b₀ := (zetaB_differentiableAt_slit hbt hb₀).continuousAt
  have hev_slit : ∀ᶠ b in 𝓝 b₀, b ∈ slitStrip bt := (isOpen_slitStrip bt).mem_nhds hb₀
  have hball_ev : ∀ᶠ b in 𝓝 b₀, b ∈ slitStrip bt ∧ zetaB (aOfBt bt) b ∈ Metric.ball ζ₀ δ :=
    hev_slit.and (hζ_cont.tendsto.eventually (Metric.ball_mem_nhds ζ₀ hδ_pos))
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hball_ev
  have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ
      (fun b => multCoeff (a * Δ) (pk0P K d coef (zetaB (aOfBt bt) b)) n *
        h8F a Φ N μ (j + k + n) b) (Metric.ball b₀ ε) := fun n => by
    intro b hb
    have hb_slit : b ∈ slitStrip bt := (hε (Metric.mem_ball.mp hb)).1
    have h1 : DifferentiableAt ℂ (fun w => multCoeff (a * Δ) (pk0P K d coef (zetaB (aOfBt bt) w)) n) b :=
      ((multCoeff_pk0P_differentiableOn hK d coef (a * Δ) n).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (zetaB_re_pos hbt hb_slit))).comp
        b (zetaB_differentiableAt_slit hbt hb_slit)
    have h2 : DifferentiableAt ℂ (h8F a Φ N μ (j + k + n)) b :=
      (spinZ_H8_strip (by linarith) hΦ hN1 μ (j + k + n)).1.differentiableAt
        ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hb_slit.1)
    exact (h1.mul h2).differentiableWithinAt
  have hbound : ∀ n : ℕ, ∀ b ∈ Metric.ball b₀ ε,
      ‖multCoeff (a * Δ) (pk0P K d coef (zetaB (aOfBt bt) b)) n *
        h8F a Φ N μ (j + k + n) b‖ ≤ (1 / 2 : ℝ) ^ n * (M * B) := by
    intro n b hb
    have ⟨hstrip, hball⟩ := hε (Metric.mem_ball.mp hb)
    have hdist : ‖zetaB (aOfBt bt) b - ζ₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hball
    have hζ_re : 0 < (zetaB (aOfBt bt) b).re := zetaB_re_pos hbt hstrip
    have hζ_mem : zetaB (aOfBt bt) b ∈ {z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I} := by
      refine ⟨hζ_re.le, ?_⟩
      rintro (h | h) <;> (rw [h] at hζ_re; simp at hζ_re)
    rw [norm_mul]
    calc ‖multCoeff (a * Δ) (pk0P K d coef (zetaB (aOfBt bt) b)) n‖ * ‖h8F a Φ N μ (j + k + n) b‖
        ≤ ((1 / 2 : ℝ) ^ n * M) * B :=
          mul_le_mul (hbd _ hζ_mem hdist n)
            (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) hstrip.1.le hΦ) (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) ^ n * (M * B) := by ring
  have hsum_u : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * (M * B)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hdiff_ball : DifferentiableOn ℂ (pk0MultSlice K d coef bt a Φ N μ j k) (Metric.ball b₀ ε) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum_u hterm_diff isOpen_ball hbound
  exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds b₀ hε_pos)).differentiableWithinAt

/-- Boundary convergence of `pk0MultSlice` along `quarterStrip` whenever `zetaB` converges to
`ζ₀ ∈ {Re ζ ≥ 0} \ {±i}`. -/
lemma pk0MultSlice_tendsto_of_zetaB {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a) {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    (hμ : 1 ≤ μ) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {b₀ ζ₀ : ℂ} (hb₀_im : |b₀.im| ≤ 1 / 2)
    (hζ₀ : ζ₀ ∈ {z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I})
    (hζ_lim : Tendsto (zetaB (aOfBt bt)) (𝓝[quarterStrip] b₀) (𝓝 ζ₀)) :
    Tendsto (pk0MultSlice K d coef bt a Φ N μ j k) (𝓝[quarterStrip] b₀)
      (𝓝 (multSlice a Φ N μ j k (multCoeff (a * ((j : ℝ) / (2 * a))) (pk0P K d coef ζ₀)) b₀)) := by
  set Δ : ℝ := (j : ℝ) / (2 * a)
  set U : Set ℂ := {z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
    dsimp [B]; positivity
  obtain ⟨δ, M, hδ_pos, hM_nn, hbd⟩ := exists_local_cauchy_bound_pk0P hK d coef (a * Δ) hζ₀
  have hsum_u : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * (M * B)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hζ_within : Tendsto (zetaB (aOfBt bt)) (𝓝[quarterStrip] b₀) (𝓝[U] ζ₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζ_lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hre := zetaB_re_pos hbt (slitStrip_of_quarter hb)
    refine ⟨hre.le, ?_⟩
    rintro (h | h) <;> (rw [h] at hre; simp at hre)
  have hb_strip : Tendsto id (𝓝[quarterStrip] b₀) (𝓝[{b : ℂ | |b.im| ≤ 1 / 2}] b₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    show |b.im| ≤ 1 / 2
    rw [abs_of_pos hb.2.1]; exact hb.2.2.le
  unfold pk0MultSlice multSlice
  refine tendsto_tsum_of_dominated_convergence hsum_u (fun n => ?_) ?_
  · have h1 := ((multCoeff_pk0P_continuousOn hK d coef (a * Δ) n ζ₀ hζ₀).tendsto).comp hζ_within
    have h2 := ((h8F_continuousOn_strip (by linarith) hΦ hN1 μ (j + k + n) b₀ hb₀_im).tendsto).comp
      hb_strip
    exact h1.mul h2
  · have hball : ∀ᶠ b in 𝓝[quarterStrip] b₀, zetaB (aOfBt bt) b ∈ Metric.ball ζ₀ δ :=
      hζ_lim.eventually (Metric.ball_mem_nhds ζ₀ hδ_pos)
    filter_upwards [self_mem_nhdsWithin, hball] with b hb hball_b n
    have hre := zetaB_re_pos hbt (slitStrip_of_quarter hb)
    have hmem : zetaB (aOfBt bt) b ∈ U := by
      refine ⟨hre.le, ?_⟩
      rintro (h | h) <;> (rw [h] at hre; simp at hre)
    have hdist : ‖zetaB (aOfBt bt) b - ζ₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hball_b
    have hb_im : |b.im| ≤ 1 / 2 := by rw [abs_of_pos hb.2.1]; exact hb.2.2.le
    rw [norm_mul]
    calc ‖multCoeff (a * Δ) (pk0P K d coef (zetaB (aOfBt bt) b)) n‖ * ‖h8F a Φ N μ (j + k + n) b‖
        ≤ ((1 / 2 : ℝ) ^ n * M) * B :=
          mul_le_mul (hbd _ hmem hdist n)
            (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) hb_im hΦ) (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) ^ n * (M * B) := by ring

/-- **Damped upper Poisson–Jensen inequality for `pk0MultSlice`** (`spinnotes:K2`(1)):
at every `b ∈ slitStrip bt` with `pk0MultSlice ... b ≠ 0`, `log ‖F^{(M_{K,0}, k)}_{Φ, j}(b)‖` is
bounded above by the folded Poisson integral of its slit and edge boundary values (positive
vertical end-cap contribution vanishes). -/
theorem pk0MultSlice_damped_poissonJensen {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a) {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    (hμ : 1 ≤ μ) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {b : ℂ} (hb : b ∈ slitStrip bt) (hFb : pk0MultSlice K d coef bt a Φ N μ j k b ≠ 0) :
    let A := aOfBt bt
    let Δ : ℝ := (j : ℝ) / (2 * a)
    let ζ := zetaB A b
    let h_slit : ℝ → ℂ := fun v =>
      multSlice a Φ N μ j k (multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (v : ℂ)))) (slitX A v : ℂ)
    let h_edge : ℝ → ℂ := fun s =>
      multSlice a Φ N μ j k (multCoeff (a * Δ) (pk0P K d coef (-Complex.I / (s : ℂ))))
        ((edgeU A s : ℂ) + Complex.I / 2)
    IntegrableOn (fun v : ℝ => Real.log ‖h_slit v‖ * foldedSlitKernel ζ v) (Ioo 0 1) ∧
    IntegrableOn (fun s : ℝ => Real.log ‖h_edge s‖ * foldedEdgeKernel ζ s) (Ioo 0 1) ∧
    (∀ᵐ v : ℝ ∂(volume.restrict (Ioo 0 1)), h_slit v ≠ 0) ∧
    (∀ᵐ s : ℝ ∂(volume.restrict (Ioo 0 1)), h_edge s ≠ 0) ∧
    Real.log ‖pk0MultSlice K d coef bt a Φ N μ j k b‖ ≤
      (∫ v in Ioo (0 : ℝ) 1, Real.log ‖h_slit v‖ * foldedSlitKernel ζ v) +
      (∫ s in Ioo (0 : ℝ) 1, Real.log ‖h_edge s‖ * foldedEdgeKernel ζ s) := by
  intro A Δ ζ h_slit h_edge
  obtain ⟨CW, hCW_pos, hCW⟩ := norm_pk0MultSlice_le hK d coef
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  set K_gr : ℝ := Real.log (max 1 B) + a * Δ * CW with hKgr_def
  have hKgr_nn : 0 ≤ K_gr := by
    have hlog : 0 ≤ Real.log (max 1 B) := Real.log_nonneg (le_max_left 1 B)
    have hΔ_nn : 0 ≤ a * Δ := by dsimp [Δ]; positivity
    nlinarith
  have hgrowth : ∀ w ∈ slitStrip bt, ‖pk0MultSlice K d coef bt a Φ N μ j k w‖ ≤
      Real.exp (K_gr * (1 + |w.re|)) := by
    intro w hw
    have h1 := hCW (j := j) (k := k) hbt ha hN hN1 hμ hΦ hw
    have hB_le : B ≤ Real.exp (Real.log (max 1 B)) := by
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 B))]
      exact le_max_right 1 B
    have hlog_nn : 0 ≤ Real.log (max 1 B) := Real.log_nonneg (le_max_left 1 B)
    have hlog_le : Real.log (max 1 B) ≤ Real.log (max 1 B) * (1 + |w.re|) :=
      le_mul_of_one_le_right hlog_nn (by linarith [abs_nonneg w.re])
    calc ‖pk0MultSlice K d coef bt a Φ N μ j k w‖
        ≤ B * Real.exp (a * Δ * CW * (1 + |w.re|)) := h1
      _ ≤ Real.exp (Real.log (max 1 B)) * Real.exp (a * Δ * CW * (1 + |w.re|)) :=
          mul_le_mul_of_nonneg_right hB_le (Real.exp_pos _).le
      _ = Real.exp (Real.log (max 1 B) + a * Δ * CW * (1 + |w.re|)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (K_gr * (1 + |w.re|)) := by
          refine Real.exp_le_exp.mpr ?_; rw [hKgr_def]; linarith
  let vOf : ℝ → ℝ := fun x => Real.sqrt (Real.sinh (π * x) ^ 2 - A) / Real.cosh (π * x)
  let sOf : ℝ → ℝ := fun u => Real.sinh (π * u) / Real.sqrt (A + Real.cosh (π * u) ^ 2)
  let bdySlit : ℝ → ℂ := fun x =>
    multSlice a Φ N μ j k (multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (vOf x : ℂ)))) (x : ℂ)
  let bdyEdge : ℝ → ℂ := fun u =>
    multSlice a Φ N μ j k (multCoeff (a * Δ) (pk0P K d coef (-Complex.I / (sOf u : ℂ))))
      ((u : ℂ) + Complex.I / 2)
  have hlim_slit : ∀ x : ℝ, bt < x →
      Tendsto (pk0MultSlice K d coef bt a Φ N μ j k) (𝓝[quarterStrip] (x : ℂ)) (𝓝 (bdySlit x)) := by
    intro x hx
    obtain ⟨hv0, hv1, _, hζ_lim⟩ := zetaB_tendsto_slit_quarter hbt hx
    have hζ₀ : -Complex.I * (vOf x : ℂ) ∈ {z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I} := by
      refine ⟨by simp, ?_⟩
      rintro (h | h) <;> (have := congrArg Complex.im h; simp at this; linarith)
    exact pk0MultSlice_tendsto_of_zetaB hK d coef (j := j) (k := k) hbt ha hN hN1 hμ hΦ
      (by simp) hζ₀ hζ_lim
  have hlim_edge : ∀ u : ℝ, 0 < u →
      Tendsto (pk0MultSlice K d coef bt a Φ N μ j k) (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2))
        (𝓝 (bdyEdge u)) := by
    intro u hu
    obtain ⟨hs0, hs1, _, hζ_lim⟩ := zetaB_tendsto_edge_quarter hbt hu
    have hζ₀ : -Complex.I / (sOf u : ℂ) ∈ {z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I} := by
      refine ⟨show 0 ≤ (-Complex.I / (sOf u : ℂ)).re by rw [Complex.div_ofReal_re]; simp, ?_⟩
      rintro (h | h)
      · have := congrArg Complex.im h; rw [Complex.div_ofReal_im] at this
        simp only [Complex.neg_im, Complex.I_im] at this
        have : sOf u = 1 := by field_simp [(show 0 < sOf u from hs0).ne'] at this; linarith
        linarith
      · have := congrArg Complex.im h; rw [Complex.div_ofReal_im] at this
        simp only [Complex.neg_im, Complex.I_im] at this
        have hneg : (-1 : ℝ) / sOf u < 0 := div_neg_of_neg_of_pos (by norm_num) hs0
        linarith
    exact pk0MultSlice_tendsto_of_zetaB hK d coef (j := j) (k := k) hbt ha hN hN1 hμ hΦ
      (by simp only [Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im,
        zero_add, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact le_rfl)
      hζ₀ hζ_lim
  have hpj := slitStrip_damped_poissonJensen hbt hKgr_nn
    (pk0MultSlice_differentiableOn hK d coef hbt ha hN hN1 hμ hΦ)
    (fun w _ => pk0MultSlice_neg d coef (by linarith) hΦ hN1 μ j k w)
    (fun w hw => pk0MultSlice_conj hK d coef hbt Φ N μ j k hw)
    hgrowth hlim_slit hlim_edge hb hFb
  have hv_id : ∀ v ∈ Ioo (0 : ℝ) 1, vOf (slitX A v) = v := fun v hv => slitV_slitX hbt hv
  have hs_id : ∀ s ∈ Ioo (0 : ℝ) 1, sOf (edgeU A s) = s := by
    intro s hs
    have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hA_pos : 0 < A := aOfBt_pos hbt
    have hsh : Real.sinh (π * edgeU A s) = s * Real.sqrt ((1 + A) / (1 - s ^ 2)) :=
      sinh_edgeU hA_pos.le hs.1 hs.2
    have hsh2 : Real.sinh (π * edgeU A s) ^ 2 = s ^ 2 * ((1 + A) / (1 - s ^ 2)) := by
      rw [hsh, mul_pow, Real.sq_sqrt (by positivity)]
    have hden : A + Real.cosh (π * edgeU A s) ^ 2 = (1 + A) / (1 - s ^ 2) := by
      rw [Real.cosh_sq, hsh2]; field_simp [h1ms2.ne']; ring
    dsimp only [sOf]; rw [hsh, hden]
    exact mul_div_cancel_right₀ s (Real.sqrt_pos.mpr (by positivity)).ne'
  have hslit_eq : ∀ v ∈ Ioo (0 : ℝ) 1, bdySlit (slitX A v) = h_slit v := fun v hv => by
    dsimp only [bdySlit, h_slit]; rw [hv_id v hv]
  have hedge_eq : ∀ s ∈ Ioo (0 : ℝ) 1, bdyEdge (edgeU A s) = h_edge s := fun s hs => by
    dsimp only [bdyEdge, h_edge]; rw [hs_id s hs]
  obtain ⟨hI1, hI2, hae1, hae2, hineq⟩ := hpj
  refine ⟨hI1.congr_fun (fun v hv => by
        change Real.log ‖bdySlit (slitX A v)‖ * foldedSlitKernel ζ v = _
        rw [hslit_eq v hv]) measurableSet_Ioo,
    hI2.congr_fun (fun s hs => by
        change Real.log ‖bdyEdge (edgeU A s)‖ * foldedEdgeKernel ζ s = _
        rw [hedge_eq s hs]) measurableSet_Ioo,
    ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hae1] with v hv hne
    rwa [← hslit_eq v hv]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hae2] with s hs hne
    rwa [← hedge_eq s hs]
  · have hEq1 : (∫ v in Ioo (0 : ℝ) 1, Real.log ‖bdySlit (slitX A v)‖ * foldedSlitKernel ζ v) =
        ∫ v in Ioo (0 : ℝ) 1, Real.log ‖h_slit v‖ * foldedSlitKernel ζ v :=
      setIntegral_congr_fun measurableSet_Ioo (fun v hv => by rw [hslit_eq v hv])
    have hEq2 : (∫ s in Ioo (0 : ℝ) 1, Real.log ‖bdyEdge (edgeU A s)‖ * foldedEdgeKernel ζ s) =
        ∫ s in Ioo (0 : ℝ) 1, Real.log ‖h_edge s‖ * foldedEdgeKernel ζ s :=
      setIntegral_congr_fun measurableSet_Ioo (fun s hs => by rw [hedge_eq s hs])
    rw [← hEq1, ← hEq2]
    exact hineq

/-- Taylor-coefficient summability and exact Wiener-norm bound for `Δ * pk0P K d coef ζ`. -/
lemma pk0P_taylorCoeff_summable_and_tsum_le {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    (ζ : ℂ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Summable (fun r : ℕ => ‖iteratedDeriv r (fun q => (Δ : ℂ) * pk0P K d coef ζ q) 0 / r.factorial‖) ∧
    (∑' r : ℕ, ‖iteratedDeriv r (fun q => (Δ : ℂ) * pk0P K d coef ζ q) 0 / r.factorial‖) ≤
      Δ * pk0W K d coef ζ := by
  have heq : (fun q => (Δ : ℂ) * pk0P K d coef ζ q) =
      symbolP K (fun r => (Δ : ℂ) * pk0TildeG K d coef r ζ) := by
    ext q; rw [pk0P_eq_symbolP hK]; unfold symbolP; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [heq]
  have hterm : ∀ r : ℕ,
      ‖iteratedDeriv r (symbolP K (fun m => (Δ : ℂ) * pk0TildeG K d coef m ζ)) 0 / r.factorial‖ =
        if r ∈ Finset.Icc 1 K then Δ * ‖pk0TildeG K d coef r ζ‖ else 0 := by
    intro r
    by_cases hr : r ≤ K
    · rw [iteratedDeriv_symbolP_zero K _ hr]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hmem : r ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr0, hr⟩
        have hfac : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
        simp only [hr0, ↓reduceIte, hmem, mul_div_cancel_right₀ _ hfac, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hΔ]
    · push Not at hr
      have hnot : r ∉ Finset.Icc 1 K := by simp only [Finset.mem_Icc, not_and_or]; right; omega
      simp only [hnot, ↓reduceIte]
      have hderiv0 : iteratedDeriv r (symbolP K (fun m => (Δ : ℂ) * pk0TildeG K d coef m ζ)) 0 = 0 := by
        unfold symbolP
        rw [iteratedDeriv_fun_sum (fun m _ => by fun_prop)]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
        have hmK : m ≤ K := (Finset.mem_Icc.mp hm).2
        simp [show r ≠ m by omega]
      rw [hderiv0, zero_div, norm_zero]
  simp_rw [hterm]
  have hsum : Summable (fun r : ℕ => if r ∈ Finset.Icc 1 K then Δ * ‖pk0TildeG K d coef r ζ‖ else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 K) fun r hr => by simp [hr]
  refine ⟨hsum, ?_⟩
  rw [tsum_eq_sum (s := Finset.Icc 1 K) (fun r hr => by simp [hr])]
  have h1 : ∑ r ∈ Finset.Icc 1 K, (if r ∈ Finset.Icc 1 K then Δ * ‖pk0TildeG K d coef r ζ‖ else 0) =
      Δ * pk0W K d coef ζ := by
    unfold pk0W; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr => by simp [hr]
  exact le_of_eq h1

/-- **`eq:K14` (`spinnotes:K2`(1), majorant form for `P_{K, 0}`):**
directly matches `SpinZEnclosures.IsEdgeMaj (pk0Fam K d coef Δ) κ Δ Em` (valid for all `Δ ≤ 2/25`,
in particular `0 < Δ ≤ 0.0038`). -/
theorem pk0Edge_eqK14_majorant {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    {a u Emaj : ℝ} {N μ j k : ℕ} (ha : 100 ≤ a) (hu : 0 ≤ u)
    (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ) (hΔ1 : (j : ℝ) / (2 * a) ≤ 2 / 25)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {s : ℝ}
    (hEmaj : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Ioo (-(π / 2)) (π / 2),
      edgeQuad u ((j : ℝ) / (2 * a)) r θ +
        ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
          pk0P K d coef (-Complex.I / (s : ℂ)) (qEdge u ((j : ℝ) / (2 * a)) r θ)).re ≤ Emaj) :
    let Δ : ℝ := (j : ℝ) / (2 * a)
    let W : ℝ := Δ * pk0W K d coef (-Complex.I / (s : ℂ))
    ‖multSlice a Φ N μ j k (multCoeff (a * Δ) (pk0P K d coef (-Complex.I / (s : ℂ))))
        ((u : ℂ) + Complex.I / 2)‖ ≤
      2000000 * π ^ 2 * (1 + W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
        Real.log (2 + a) * Real.exp (a * max Emaj (W - gammaK)) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  intro Δ W
  have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hP : DifferentiableOn ℂ (fun q => (Δ : ℂ) * pk0P K d coef (-Complex.I / (s : ℂ)) q)
      (Metric.ball 0 2) :=
    ((differentiable_const _).mul (pk0P_differentiable hK d coef _)).differentiableOn
  have hP0 : (Δ : ℂ) * pk0P K d coef (-Complex.I / (s : ℂ)) 0 = 0 := by
    rw [pk0P_zero hK, mul_zero]
  obtain ⟨hp, hW⟩ := pk0P_taylorCoeff_summable_and_tsum_le hK d coef (-Complex.I / (s : ℂ)) hΔ0
  have hres := spinZ_eqH15_wiener (k := k) one_lt_two hP hP0 hp hW ha hu hN hN1 hμ hΔ1 hΦ hEmaj
  have hmc : multCoeff a (fun q => (Δ : ℂ) * pk0P K d coef (-Complex.I / (s : ℂ)) q) =
      multCoeff (a * Δ) (pk0P K d coef (-Complex.I / (s : ℂ))) :=
    funext (multCoeff_const_mul a Δ _)
  rwa [hmc] at hres

/-- **`eq:K14` (`spinnotes:K2`(1), paper `a³ (1 + u)⁴` prefactor form for `P_{K, 0}` at `u = edgeU A s`):**
discharging `W ≤ CW * (1 + u)` via `pk0W_edge_le_edgeU`. -/
theorem pk0Edge_eqK14_paper {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) :
    ∃ C4 : ℝ, 0 < C4 ∧
      ∀ {A a : ℝ} {N μ j k : ℕ} {Φ : ℝ × ℝ → ℝ} {s : ℝ},
        0 ≤ A → 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (j : ℝ) / (2 * a) ≤ 2 / 25 →
        SpinTestClass a Φ → s ∈ Ioo (0 : ℝ) 1 →
        let u : ℝ := edgeU A s
        let Δ : ℝ := (j : ℝ) / (2 * a)
        let ζ : ℂ := -Complex.I / (s : ℂ)
        let Eeff : ℝ := max (eRawOf (fun q => (Δ : ℂ) * pk0P K d coef ζ q) u Δ)
          (Δ * pk0W K d coef ζ - gammaK)
        ‖multSlice a Φ N μ j k (multCoeff (a * Δ) (pk0P K d coef ζ)) ((u : ℂ) + Complex.I / 2)‖ ≤
          C4 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 3 * (1 + u) ^ 4 * Real.log (2 + a) *
            Real.exp (a * Eeff) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨CW, hCW_pos, hCW⟩ := pk0W_edge_le_edgeU K d coef
  refine ⟨2000000 * π ^ 2 * (1 + CW), by positivity,
    fun {A a N μ j k Φ s} hA ha hN hN1 hμ hΔ hΦ hs => ?_⟩
  intro u Δ ζ Eeff
  have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hΔ1 : Δ ≤ 1 := by dsimp [Δ]; linarith
  have hu_nn : 0 ≤ u := by
    dsimp [u]; unfold edgeU
    have hsh0 : 0 ≤ Real.sinh (π * edgeU0 s) := by
      unfold edgeU0; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs.1.le) (Real.sqrt_nonneg _)
    exact div_nonneg (Real.arsinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg _) hsh0)) Real.pi_pos.le
  have hP : DifferentiableOn ℂ (fun q => (Δ : ℂ) * pk0P K d coef ζ q) (Metric.ball 0 2) :=
    ((differentiable_const _).mul (pk0P_differentiable hK d coef ζ)).differentiableOn
  have hP0 : (Δ : ℂ) * pk0P K d coef ζ 0 = 0 := by rw [pk0P_zero hK, mul_zero]
  obtain ⟨hp, hW⟩ := pk0P_taylorCoeff_summable_and_tsum_le hK d coef ζ hΔ0
  have hres := spinZ_eqH15_wiener_eRaw (k := k) one_lt_two hP hP0 hp hW ha hu_nn hN hN1 hμ hΔ hΦ
  have hmc : multCoeff a (fun q => (Δ : ℂ) * pk0P K d coef ζ q) =
      multCoeff (a * Δ) (pk0P K d coef ζ) :=
    funext (multCoeff_const_mul a Δ _)
  rw [hmc] at hres
  refine hres.trans ?_
  have hSW := hCW hA s hs
  have h1W : 1 + Δ * pk0W K d coef ζ ≤ (1 + CW) * (1 + u) := by
    have h2 : Δ * pk0W K d coef ζ ≤ 1 * (CW * (1 + u)) :=
      mul_le_mul hΔ1 hSW (pk0W_nonneg K d coef ζ) zero_le_one
    nlinarith
  have ha23 : a ^ 2 ≤ a ^ 3 := by nlinarith
  have h1u : 1 ≤ 1 + u := by linarith
  have hu34 : (1 + u) * (1 + u) ^ 2 ≤ (1 + u) ^ 4 := by
    calc (1 + u) * (1 + u) ^ 2 = (1 + u) ^ 3 * 1 := by ring
      _ ≤ (1 + u) ^ 3 * (1 + u) := by gcongr
      _ = (1 + u) ^ 4 := by ring
  have hmu_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
  have hL_nn : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  have hcore : (1 + Δ * pk0W K d coef ζ) * a ^ 2 * (1 + u) ^ 2 ≤ (1 + CW) * a ^ 3 * (1 + u) ^ 4 := by
    calc (1 + Δ * pk0W K d coef ζ) * a ^ 2 * (1 + u) ^ 2
        ≤ ((1 + CW) * (1 + u)) * a ^ 3 * (1 + u) ^ 2 := by gcongr
      _ = (1 + CW) * a ^ 3 * ((1 + u) * (1 + u) ^ 2) := by ring
      _ ≤ (1 + CW) * a ^ 3 * (1 + u) ^ 4 := by gcongr
  have hrest_nn : 0 ≤ 2000000 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a) *
      Real.exp (a * Eeff) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by positivity
  calc 2000000 * π ^ 2 * (1 + Δ * pk0W K d coef ζ) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
        Real.log (2 + a) * Real.exp (a * Eeff) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
      = ((1 + Δ * pk0W K d coef ζ) * a ^ 2 * (1 + u) ^ 2) *
          (2000000 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a) *
            Real.exp (a * Eeff) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by ring
    _ ≤ ((1 + CW) * a ^ 3 * (1 + u) ^ 4) *
          (2000000 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a) *
            Real.exp (a * Eeff) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
        mul_le_mul_of_nonneg_right hcore hrest_nn
    _ = _ := by ring

/-- **`eq:K14` directly instantiated for `SpinZEnclosures.p40Fam Δ`** from `IsEdgeMaj (p40Fam Δ) κ Δ Em`
(exact hypothesis of `SpinZEnclosures.k2_edge`). -/
theorem p40Fam_eqK14_majorant {κ a : ℝ} {N μ j k : ℕ} (ha : 100 ≤ a)
    (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ) (hΔ1 : (j : ℝ) / (2 * a) ≤ 2 / 25)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {Em : ℝ → ℝ} (hEm : IsEdgeMaj (p40Fam ((j : ℝ) / (2 * a))) κ ((j : ℝ) / (2 * a)) Em)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    let Δ : ℝ := (j : ℝ) / (2 * a)
    let u : ℝ := edgeU (AOf κ Δ) s
    let W : ℝ := (p40Fam Δ).edgeW s
    ‖multSlice a Φ N μ j k (multCoeff (a * Δ) (pk0P 4 2 p40Coef (-Complex.I / (s : ℂ))))
        ((u : ℂ) + Complex.I / 2)‖ ≤
      2000000 * π ^ 2 * (1 + W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
        Real.log (2 + a) * Real.exp (a * max (Em s) (W - gammaK)) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  intro Δ u W
  have hu_nn : 0 ≤ u := by
    dsimp [u]; unfold edgeU
    have hsh0 : 0 ≤ Real.sinh (π * edgeU0 s) := by
      unfold edgeU0; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs.1.le) (Real.sqrt_nonneg _)
    exact div_nonneg (Real.arsinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg _) hsh0)) Real.pi_pos.le
  have hW_eq : W = Δ * pk0W 4 2 p40Coef (-Complex.I / (s : ℂ)) := by
    dsimp [W, p40Fam]; rw [pk0W_p40_edge hs.1 hs.2]
  rw [hW_eq]
  refine pk0Edge_eqK14_majorant (by norm_num) 2 p40Coef (k := k) ha hu_nn hN hN1 hμ hΔ1 hΦ
    (fun r hr θ hθ => ?_)
  have h1 := hEm s hs r hr θ hθ
  dsimp only [p40Fam] at h1
  rwa [← pk0P_p40_edge hs.1 hs.2] at h1

/-- **Interior exact inversion of `M_{K, 0}` on `slitStrip bt`** (`spinnotes:K2`(1), `isl:eq-H28`):
`∑' k, m_k^{(-1)}(ζ_{b_t}(b)) * F^{(M_{K,0}, k)}_{Φ, j}(b) = H^{(8, N, μ)}_{Φ, j}(b)`. -/
theorem pk0MultSlice_inversion {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    {bt a : ℝ} (ha : 100 ≤ a) {N μ j : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {b : ℂ} (hb : |b.im| ≤ 1 / 2) :
    let Δ : ℝ := (j : ℝ) / (2 * a)
    let ζ : ℂ := zetaB (aOfBt bt) b
    ∑' k : ℕ, multCoeff (-(a * Δ)) (pk0P K d coef ζ) k *
        pk0MultSlice K d coef bt a Φ N μ j k b =
      h8F a Φ N μ j b := by
  intro Δ ζ
  have hinv := (pk0_summable_and_tsum_norm_multCoeff hK d coef (-(a * Δ)) ζ).1
  have hfwd := (pk0_summable_and_tsum_norm_multCoeff hK d coef (a * Δ) ζ).1
  have hB : ∀ m : ℕ, ‖h8F a Φ N μ (j + m) b‖ ≤
      204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := fun m =>
    norm_h8F_le_muPlus ha hN hN1 hμ (j + m) hb hΦ
  have h := multiplier_inversion_exp (a := a * Δ) (pk0P_differentiable hK d coef ζ) hB hinv hfwd
  simpa [pk0MultSlice, multSlice, Nat.add_assoc] using h

/-! ### Section 4: Weighted slit `L¹` bound `eq:K15` with the radius-2 tail (`K.2`(1)) -/

/-- The `P_{K, 0}`-multiplied slice evaluated on the upper slit edge `x > bt` (`spinnotes:K2`(1)). -/
noncomputable def pk0SlitSlice (K d : ℕ) (coef : ℕ → ℕ → ℝ) (bt a : ℝ) (Φ : ℝ × ℝ → ℝ)
    (N μ j k : ℕ) (x : ℝ) : ℂ :=
  let Δ : ℝ := (j : ℝ) / (2 * a)
  multSlice a Φ N μ j k (multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (slitV bt x : ℂ)))) (x : ℂ)

/-- Raw `n = 0` coefficient of `exp(c * P_{K, 0})` is `1` (`P_{K, 0}(0; ζ) = 0`). -/
lemma pk0_multCoeff_zero {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) (c : ℝ) (ζ : ℂ) :
    multCoeff c (pk0P K d coef ζ) 0 = 1 := by
  unfold multCoeff; simp [pk0P_zero hK]

/-- **Radius-2 bound on the slit** (`spinnotes:K2`(1)):
for `bt_lo > 0`, there is `C_2 > 0` such that for all `bt ≥ bt_lo`, `v ∈ (0, 1)`, and `‖q‖ = 2`:
`‖pk0P K d coef (-i v) q‖ ≤ C_2 * (1 + slitX (aOfBt bt) v)`. -/
theorem pk0Slit_radius_two_bound {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C_2 : ℝ, 0 < C_2 ∧ ∀ {bt : ℝ}, bt_lo ≤ bt → ∀ v ∈ Ioo (0 : ℝ) 1,
      ∀ q : ℂ, ‖q‖ = 2 →
        ‖pk0P K d coef (-Complex.I * (v : ℂ)) q‖ ≤ C_2 * (1 + slitX (aOfBt bt) v) := by
  obtain ⟨CW, hCW_pos, hCW⟩ := pk0W_slit_le_slitX_one K d coef
  obtain ⟨C_comp, hCc1, hCc⟩ := one_add_slitX_one_le hlo
  refine ⟨(2 : ℝ) ^ K * CW * C_comp, by positivity, fun {bt} hbt v hv q hq => ?_⟩
  rw [pk0P_eq_symbolP hK]
  unfold symbolP
  have hP : ‖∑ r ∈ Finset.Icc 1 K, pk0TildeG K d coef r (-Complex.I * (v : ℂ)) * q ^ r‖ ≤
      (2 : ℝ) ^ K * pk0W K d coef (-Complex.I * (v : ℂ)) := by
    calc ‖∑ r ∈ Finset.Icc 1 K, pk0TildeG K d coef r (-Complex.I * (v : ℂ)) * q ^ r‖
        ≤ ∑ r ∈ Finset.Icc 1 K, ‖pk0TildeG K d coef r (-Complex.I * (v : ℂ)) * q ^ r‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.Icc 1 K, ‖pk0TildeG K d coef r (-Complex.I * (v : ℂ))‖ * (2 : ℝ) ^ K := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [norm_mul, norm_pow, hq]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ one_le_two (Finset.mem_Icc.mp hr).2) (norm_nonneg _)
      _ = (2 : ℝ) ^ K * pk0W K d coef (-Complex.I * (v : ℂ)) := by
          rw [← Finset.sum_mul, mul_comm]; rfl
  calc ‖∑ r ∈ Finset.Icc 1 K, pk0TildeG K d coef r (-Complex.I * (v : ℂ)) * q ^ r‖
      ≤ (2 : ℝ) ^ K * pk0W K d coef (-Complex.I * (v : ℂ)) := hP
    _ ≤ (2 : ℝ) ^ K * (CW * (1 + slitX 1 v)) :=
        mul_le_mul_of_nonneg_left (hCW v ⟨hv.1.le, hv.2⟩) (by positivity)
    _ ≤ (2 : ℝ) ^ K * (CW * (C_comp * (1 + slitX (aOfBt bt) v))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCc hbt v hv) hCW_pos.le) (by positivity)
    _ = (2 : ℝ) ^ K * CW * C_comp * (1 + slitX (aOfBt bt) v) := by ring

/-- Pointwise `g_n(x)` envelope bound for `P_{K, 0}` via the radius-2 tail (`spinnotes:K2`(1)),
feeding directly into `SpinZK1Slit.summable_and_tsum_slit_envelope_le` with
`M₁ = 4 * C_2` and `M₂ = 6144`. -/
lemma pk0Slit_gn_envelope_bound {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    {C_2 a Δ x u₀ S_x : ℝ} {ζ : ℂ}
    (hC2_pos : 0 < C_2) (ha : 0 < a) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hx : 0 ≤ x)
    (hP_bd : ∀ q : ℂ, ‖q‖ = 2 → ‖pk0P K d coef ζ q‖ ≤ C_2 * (1 + x))
    (hwit : ∀ n : ℕ, ‖multCoeff (a * Δ) (pk0P K d coef ζ) n‖ ≤
      Real.exp (a * (S_x + slitFx Δ x (u₀ + (n : ℝ) / a)))) (n : ℕ) :
    (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * Δ) (pk0P K d coef ζ) n‖ *
        Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x) ≤
      if n = 0 then 1
      else min 1 ((4 * C_2 * a / (n : ℝ)) ^ 2) + min 1 (6144 / (n : ℝ) ^ 4) := by
  have h1x_ge1 : 1 ≤ 1 + x := by linarith
  have h1x_pos : 0 < 1 + x := by linarith
  have hinv_le1 : (1 + x)⁻¹ ^ 8 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1x_ge1)
  have hbase : (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * Δ) (pk0P K d coef ζ) n‖ *
      Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x) ≤ (1 + x)⁻¹ ^ 8 := by
    have h1 := hwit n
    have h2 : ‖multCoeff (a * Δ) (pk0P K d coef ζ) n‖ *
        Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x) ≤ 1 := by
      calc ‖multCoeff (a * Δ) (pk0P K d coef ζ) n‖ *
            Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x)
          ≤ Real.exp (a * (S_x + slitFx Δ x (u₀ + (n : ℝ) / a))) *
            Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp 0 := by rw [← Real.exp_add]; congr 1; ring
        _ = 1 := Real.exp_zero
    calc (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * Δ) (pk0P K d coef ζ) n‖ *
          Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x)
        = (1 + x)⁻¹ ^ 8 * (‖multCoeff (a * Δ) (pk0P K d coef ζ) n‖ *
          Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x)) := by ring
      _ ≤ (1 + x)⁻¹ ^ 8 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 + x)⁻¹ ^ 8 := mul_one _
  by_cases hn0 : n = 0
  · subst hn0; simp only [↓reduceIte]; exact hbase.trans hinv_le1
  · simp only [hn0, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    -- From `n = 0` and `m_0 = 1`, we get `-slitFx Δ x u₀ ≤ S_x`
    have hS_ge : -slitFx Δ x u₀ ≤ S_x := by
      have h0 := hwit 0
      rw [pk0_multCoeff_zero hK, norm_one, Nat.cast_zero, zero_div, add_zero,
        Real.one_le_exp_iff] at h0
      have hsum_nn : 0 ≤ S_x + slitFx Δ x u₀ := nonneg_of_mul_nonneg_right h0 ha
      linarith
    have hmin1_nn : 0 ≤ min 1 ((4 * C_2 * a / (n : ℝ)) ^ 2) := le_min zero_le_one (sq_nonneg _)
    have hmin2_nn : 0 ≤ min 1 (6144 / (n : ℝ) ^ 4) := le_min zero_le_one (by positivity)
    by_cases hrange : (n : ℝ) ≤ 4 * C_2 * a * (1 + x)
    · refine le_trans ?_ (le_add_of_nonneg_right hmin2_nn)
      refine le_min (hbase.trans hinv_le1) (hbase.trans ?_)
      have h1 : (n : ℝ) / (4 * C_2 * a) ≤ 1 + x :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have h2 : ((n : ℝ) / (4 * C_2 * a)) ^ 2 ≤ (1 + x) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h28 : (1 + x) ^ 2 ≤ (1 + x) ^ 8 := pow_le_pow_right₀ h1x_ge1 (by norm_num)
      have hinv : (1 + x)⁻¹ ^ 8 ≤ (4 * C_2 * a / (n : ℝ)) ^ 2 := by
        rw [inv_pow]
        have hrew : (4 * C_2 * a / (n : ℝ)) ^ 2 = (((n : ℝ) / (4 * C_2 * a)) ^ 2)⁻¹ := by
          rw [← inv_pow, inv_div]
        rw [hrew]
        exact inv_anti₀ (by positivity) (h2.trans h28)
      exact hinv
    · push Not at hrange
      refine le_trans ?_ (le_add_of_nonneg_left hmin1_nn)
      refine le_min (hbase.trans hinv_le1) ?_
      -- Cauchy bound at radius `ρ = 2`
      have hCauchy : ‖multCoeff (a * Δ) (pk0P K d coef ζ) n‖ ≤
          (2 : ℝ)⁻¹ ^ n * Real.exp (a * (C_2 * (1 + x))) := by
        have h1 := multCoeff_cauchy (a := a * Δ) (by positivity)
          (pk0P_differentiable hK d coef ζ) two_pos
          (fun q hq => (Complex.re_le_norm _).trans (hP_bd q hq)) n
        refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
        have : a * Δ * (C_2 * (1 + x)) ≤ a * 1 * (C_2 * (1 + x)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ1 ha.le) (by positivity)
        linarith
      have h2_pow : (2 : ℝ)⁻¹ ^ n = Real.exp (-(n : ℝ) * Real.log 2) := by
        conv_lhs => rw [← Real.exp_log two_pos]
        rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
      have hexp_mon : -a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x ≤ 0 := by
        have hmono := slitFx_mono (Δ := Δ) (x := x) (show u₀ ≤ u₀ + (n : ℝ) / a by
          linarith [div_nonneg hn_pos.le ha.le])
        nlinarith
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hrate : -(n : ℝ) * Real.log 2 + a * (C_2 * (1 + x)) ≤ -((n : ℝ) / 4) := by
        have h1 : (n : ℝ) / 2 ≤ (n : ℝ) * Real.log 2 := by nlinarith
        have h2 : a * (C_2 * (1 + x)) ≤ (n : ℝ) / 4 := by linarith
        linarith
      set T : ℝ := (n : ℝ) / 4 with hT_def
      have hT_pos : 0 < T := by positivity
      have hexp_T : Real.exp (-T) ≤ 24 / T ^ 4 := by
        have hpow := Real.pow_div_factorial_le_exp T hT_pos.le 4
        have hfac4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
        rw [hfac4] at hpow
        rw [Real.exp_neg, le_div_iff₀ (by positivity)]
        have h2 := mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr (Real.exp_pos T).le)
        rw [mul_inv_cancel₀ (Real.exp_pos T).ne'] at h2
        have h3 : T ^ 4 / 24 * (Real.exp T)⁻¹ = (Real.exp T)⁻¹ * T ^ 4 / 24 := by ring
        rw [h3] at h2
        linarith
      have hfinal : Real.exp (-T) ≤ 6144 / (n : ℝ) ^ 4 := by
        refine hexp_T.trans (le_of_eq ?_)
        rw [hT_def]; field_simp [hn_pos.ne']; ring
      calc (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * Δ) (pk0P K d coef ζ) n‖ *
            Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x)
          ≤ 1 * ((2 : ℝ)⁻¹ ^ n * Real.exp (a * (C_2 * (1 + x)))) * 1 := by
            have h1 : (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * Δ) (pk0P K d coef ζ) n‖ ≤
                1 * ((2 : ℝ)⁻¹ ^ n * Real.exp (a * (C_2 * (1 + x)))) :=
              mul_le_mul hinv_le1 hCauchy (norm_nonneg _) zero_le_one
            have h2 : Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x) ≤ 1 :=
              Real.exp_le_one_iff.mpr hexp_mon
            exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = Real.exp (-(n : ℝ) * Real.log 2 + a * (C_2 * (1 + x))) := by
            rw [one_mul, mul_one, h2_pow, ← Real.exp_add]
        _ ≤ Real.exp (-T) := Real.exp_le_exp.mpr hrate
        _ ≤ 6144 / (n : ℝ) ^ 4 := hfinal

lemma aestronglyMeasurable_pk0SlitSlice {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a) {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    (hμ : 1 ≤ μ) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    AEStronglyMeasurable (pk0SlitSlice K d coef bt a Φ N μ j k) (volume.restrict (Ioi bt)) := by
  set Δ : ℝ := (j : ℝ) / (2 * a)
  have hterm_cont : ∀ n : ℕ, ContinuousOn
      (fun x : ℝ => multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (slitV bt x : ℂ))) n *
        h8F a Φ N μ (j + k + n) (x : ℂ)) (Ioi bt) := by
    intro n
    have hmaps : MapsTo (fun x : ℝ => -Complex.I * ((slitV bt x : ℝ) : ℂ)) (Ioi bt)
        ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
      intro x hx
      have hv := slitV_mem_Ioo hbt hx
      refine ⟨by simp, ?_⟩
      rintro (h | h) <;> (have := congrArg Complex.im h; simp at this; linarith [hv.1, hv.2])
    have h1 : ContinuousOn
        (fun x : ℝ => multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (slitV bt x : ℂ))) n)
        (Ioi bt) :=
      (multCoeff_pk0P_continuousOn hK d coef (a * Δ) n).comp
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (slitV_continuousOn bt)))
        hmaps
    have h2 : ContinuousOn (fun x : ℝ => h8F a Φ N μ (j + k + n) (x : ℂ)) (Ioi bt) :=
      (h8F_continuousOn_strip (by linarith) hΦ hN1 μ (j + k + n)).comp
        Complex.continuous_ofReal.continuousOn (fun x _ => by simp)
    exact h1.mul h2
  have hpart_meas : ∀ M : ℕ, AEStronglyMeasurable
      (fun x : ℝ => ∑ n ∈ Finset.range M,
        multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (slitV bt x : ℂ))) n *
          h8F a Φ N μ (j + k + n) (x : ℂ)) (volume.restrict (Ioi bt)) := fun M =>
    Finset.aestronglyMeasurable_fun_sum _ fun n _ =>
      (hterm_cont n).aestronglyMeasurable measurableSet_Ioi
  refine aestronglyMeasurable_of_tendsto_ae atTop hpart_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hsum_m := (pk0_summable_and_tsum_norm_multCoeff hK d coef (a * Δ)
    (-Complex.I * (slitV bt x : ℂ))).1
  have hsum : Summable fun n : ℕ =>
      multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (slitV bt x : ℂ))) n *
        h8F a Φ N μ (j + k + n) (x : ℂ) := by
    refine Summable.of_norm ((hsum_m.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) (by simp) hΦ) (norm_nonneg _)
  exact hsum.hasSum.tendsto_sum_nat

/-- **`eq:K15` (`spinnotes:K2`(1), unnormalised witness form for `P_{K, 0}`, sharper `a²` rate):**
uses the radius-2 tail and reuses `SpinZK1Slit.summable_and_tsum_slit_envelope_le` + `spinZ_eqF29`
+ Tonelli (unconditional; no `K1PosHyp`). -/
theorem pk0_eqK15_witness {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt a : ℝ}, bt_lo ≤ bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {S : ℝ → ℝ}, Measurable S →
      (∀ x : ℝ, bt < x → ∀ n : ℕ,
        ‖multCoeff (a * ((j : ℝ) / (2 * a))) (pk0P K d coef (-Complex.I * (slitV bt x : ℂ))) n‖ ≤
          Real.exp (a * (S x + slitFx ((j : ℝ) / (2 * a)) x ((k : ℝ) / a + (n : ℝ) / a)))) →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let f : ℝ → ℝ := fun x =>
        ‖pk0SlitSlice K d coef bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) * Real.exp (-a * S x)
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C_2, hC2_pos, hrad2⟩ := pk0Slit_radius_two_bound hK d coef hlo
  obtain ⟨C_sum, hCsum_pos, hCsum⟩ :=
    summable_and_tsum_slit_envelope_le (M₁ := 4 * C_2) (M₂ := 6144) (by positivity) (by positivity)
  obtain ⟨C_F29, hCF29_pos, hF29⟩ := spinZ_eqF29
  refine ⟨C_F29 * C_sum, by positivity,
    fun {bt a} hbt ha {N μ j k} hN hN1 hμ hNμ hΔ {Φ} hΦ {S} hS_meas hwit => ?_⟩
  intro Δ f
  have hbt_pos : 0 < bt := lt_of_lt_of_le hlo hbt
  have ha_pos : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hM_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
  let B_env : ℕ → ℝ := fun n =>
    if n = 0 then 1
    else min 1 ((4 * C_2 * a / (n : ℝ)) ^ 2) + min 1 (6144 / (n : ℝ) ^ 4)
  have hB_nn : ∀ n : ℕ, 0 ≤ B_env n := fun n => by
    by_cases hn : n = 0
    · simp [B_env, hn]
    · simp only [B_env, hn, ↓reduceIte]
      exact add_nonneg (le_min zero_le_one (sq_nonneg _)) (le_min zero_le_one (by positivity))
  obtain ⟨hB_sum, hB_tsum⟩ := hCsum (show 1 ≤ a by linarith)
  let fF29 : ℕ → ℝ → ℝ := fun n x =>
    ‖h8F a Φ N μ (j + (k + n)) (x : ℂ)‖ * slitW0 x *
      Real.exp (4 * π * a * (Real.sqrt (x ^ 2 + Δ + ((k + n : ℕ) : ℝ) / (2 * a)) + x))
  have hfF29_nn : ∀ n x, 0 ≤ fF29 n x := fun n x =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (slitW0_nonneg x)) (Real.exp_pos _).le
  have hfF29_meas : ∀ n : ℕ, Measurable (fun x => ENNReal.ofReal (B_env n * fF29 n x)) := by
    intro n
    have hcont_h8 : Continuous (fun x : ℝ => ‖h8F a Φ N μ (j + (k + n)) (x : ℂ)‖) := by
      have heq : (fun x : ℝ => ‖h8F a Φ N μ (j + (k + n)) (x : ℂ)‖) =
          fun x => |h8Shift a Φ N μ (j + (k + n)) x| := by
        ext x; rw [h8F_eq_shift_real ha_pos hΦ N μ (j + (k + n)) x, Complex.norm_real, Real.norm_eq_abs]
      rw [heq]; exact (continuous_h8Shift hΦ N μ (j + (k + n))).abs
    have hcont_w : Continuous slitW0 := by
      unfold slitW0
      exact (continuous_const.min (continuous_pow 2)).div (continuous_const.add continuous_abs)
        fun x => by positivity
    have hcont_e : Continuous (fun x : ℝ =>
        Real.exp (4 * π * a * (Real.sqrt (x ^ 2 + Δ + ((k + n : ℕ) : ℝ) / (2 * a)) + x))) := by
      fun_prop
    exact ENNReal.continuous_ofReal.comp (continuous_const.mul ((hcont_h8.mul hcont_w).mul hcont_e)) |>.measurable
  have hpt : ∀ x ∈ Ioi bt, ENNReal.ofReal (f x) ≤ ∑' n : ℕ, ENNReal.ofReal (B_env n * fF29 n x) := by
    intro x hx
    have hx_gt : bt < x := hx
    have hx_pos : 0 < x := hbt_pos.trans hx_gt
    set v : ℝ := slitV bt x with hv_def
    have hv : v ∈ Ioo (0 : ℝ) 1 := slitV_mem_Ioo hbt_pos hx_gt
    have hxv : slitX (aOfBt bt) v = x := slitX_slitV hbt_pos hx_gt
    have hP_bd : ∀ q : ℂ, ‖q‖ = 2 → ‖pk0P K d coef (-Complex.I * (v : ℂ)) q‖ ≤ C_2 * (1 + x) := by
      intro q hq; rw [← hxv]; exact hrad2 hbt v hv q hq
    have hgn : ∀ n : ℕ,
        (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (v : ℂ))) n‖ *
            Real.exp (-a * slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a) - a * S x) ≤ B_env n := fun n =>
      pk0Slit_gn_envelope_bound hK d coef hC2_pos ha_pos hΔ0 hΔ hx_pos.le hP_bd (hwit x hx_gt) n
    set B_h8 : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
    have hsum_m := (pk0_summable_and_tsum_norm_multCoeff hK d coef (a * Δ) (-Complex.I * (v : ℂ))).1
    have hsum_term : Summable fun n : ℕ =>
        ‖multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (v : ℂ))) n *
          h8F a Φ N μ (j + k + n) (x : ℂ)‖ :=
      (hsum_m.mul_right B_h8).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) (by simp) hΦ) (norm_nonneg _)
    set W_x : ℝ := (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) * Real.exp (-a * S x)
    have hWx_nn : 0 ≤ W_x := by have := slitW0_nonneg x; positivity
    have hnorm_slice : ‖pk0SlitSlice K d coef bt a Φ N μ j k x‖ ≤
        ∑' n : ℕ, ‖multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (v : ℂ))) n *
          h8F a Φ N μ (j + k + n) (x : ℂ)‖ :=
      norm_tsum_le_tsum_norm hsum_term
    have hf_le_tsum : f x ≤ ∑' n : ℕ,
        ‖multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (v : ℂ))) n *
          h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x := by
      calc f x = ‖pk0SlitSlice K d coef bt a Φ N μ j k x‖ * W_x := by dsimp [f, W_x]; ring
        _ ≤ (∑' n, ‖multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (v : ℂ))) n *
              h8F a Φ N μ (j + k + n) (x : ℂ)‖) * W_x :=
            mul_le_mul_of_nonneg_right hnorm_slice hWx_nn
        _ = ∑' n, ‖multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (v : ℂ))) n *
              h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x := tsum_mul_right.symm
    have hterm_le : ∀ n : ℕ,
        ‖multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (v : ℂ))) n *
          h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x ≤ B_env n * fF29 n x := by
      intro n
      have harg_eq : x ^ 2 + Δ + ((k + n : ℕ) : ℝ) / (2 * a) =
          x ^ 2 + Δ + ((k : ℝ) / a + (n : ℝ) / a) / 2 := by
        push_cast; field_simp [ha_pos.ne']
      have hexp_eq : Real.exp (12 * a * spinL Δ x) * Real.exp (-a * S x) =
          Real.exp (-a * slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a) - a * S x) *
            Real.exp (4 * π * a * (Real.sqrt (x ^ 2 + Δ + ((k + n : ℕ) : ℝ) / (2 * a)) + x)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        unfold spinL slitFx; rw [abs_of_pos hx_pos, harg_eq]; ring
      have hrew : ‖multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (v : ℂ))) n *
            h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x =
          ((1 + x)⁻¹ ^ 8 * ‖multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (v : ℂ))) n‖ *
            Real.exp (-a * slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a) - a * S x)) * fF29 n x := by
        dsimp only [W_x, fF29]
        rw [norm_mul, show j + (k + n) = j + k + n by omega]
        have h1 : slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8 * Real.exp (-a * S x) =
            (1 + x)⁻¹ ^ 8 * slitW0 x * (Real.exp (12 * a * spinL Δ x) * Real.exp (-a * S x)) := by
          rw [inv_pow]; ring
        rw [h1, hexp_eq]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (hgn n) (hfF29_nn n x)
    calc ENNReal.ofReal (f x)
        ≤ ENNReal.ofReal (∑' n, ‖multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (v : ℂ))) n *
            h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x) := ENNReal.ofReal_le_ofReal hf_le_tsum
      _ = ∑' n, ENNReal.ofReal (‖multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (v : ℂ))) n *
            h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x) :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) hWx_nn)
            (hsum_term.mul_right W_x)
      _ ≤ ∑' n, ENNReal.ofReal (B_env n * fF29 n x) :=
          tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hterm_le n)
  -- Tonelli + `spinZ_eqF29`
  have hlint_le : ∫⁻ x in Ioi bt, ENNReal.ofReal (f x) ≤
      ENNReal.ofReal (C_F29 * C_sum * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
    have hstep1 : ∫⁻ x in Ioi bt, ENNReal.ofReal (f x) ≤
        ∫⁻ x in Ioi bt, ∑' n : ℕ, ENNReal.ofReal (B_env n * fF29 n x) :=
      setLIntegral_mono' measurableSet_Ioi hpt
    rw [lintegral_tsum (fun n => (hfF29_meas n).aemeasurable)] at hstep1
    have hterm_int : ∀ n : ℕ,
        ∫⁻ x in Ioi bt, ENNReal.ofReal (B_env n * fF29 n x) ≤
          ENNReal.ofReal ((C_F29 * a * (1 + Real.sqrt ((k : ℝ) / a)) *
            ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            ((1 + Real.sqrt ((n : ℝ) / a)) * B_env n)) := by
      intro n
      obtain ⟨hInt_n, hBnd_n⟩ := hF29 ha hNμ hΔ hbt_pos.le (ℓ := k + n) hΦ
      have hInt_Bn : IntegrableOn (fun x => B_env n * fF29 n x) (Ioi bt) :=
        hInt_n.const_mul (B_env n)
      rw [← ofReal_integral_eq_lintegral_ofReal hInt_Bn
        (Eventually.of_forall fun x => mul_nonneg (hB_nn n) (hfF29_nn n x))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_const_mul]
      have hsqrt_split : 1 + Real.sqrt (((k + n : ℕ) : ℝ) / a) ≤
          (1 + Real.sqrt ((k : ℝ) / a)) * (1 + Real.sqrt ((n : ℝ) / a)) := by
        have hadd : ((k + n : ℕ) : ℝ) / a = (k : ℝ) / a + (n : ℝ) / a := by push_cast; ring
        rw [hadd]
        exact one_add_sqrt_add_le (by positivity) (by positivity)
      calc B_env n * ∫ x in Ioi bt, fF29 n x
          ≤ B_env n * (C_F29 * a * (1 + Real.sqrt (((k + n : ℕ) : ℝ) / a)) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
            mul_le_mul_of_nonneg_left hBnd_n (hB_nn n)
        _ ≤ B_env n * (C_F29 * a * ((1 + Real.sqrt ((k : ℝ) / a)) * (1 + Real.sqrt ((n : ℝ) / a))) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
            have h1 : C_F29 * a * (1 + Real.sqrt (((k + n : ℕ) : ℝ) / a)) *
                  ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) ≤
                C_F29 * a * ((1 + Real.sqrt ((k : ℝ) / a)) * (1 + Real.sqrt ((n : ℝ) / a))) *
                  ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by gcongr
            exact mul_le_mul_of_nonneg_left h1 (hB_nn n)
        _ = (C_F29 * a * (1 + Real.sqrt ((k : ℝ) / a)) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            ((1 + Real.sqrt ((n : ℝ) / a)) * B_env n) := by ring
    set P : ℝ := C_F29 * a * (1 + Real.sqrt ((k : ℝ) / a)) *
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
    have hP_nn : 0 ≤ P := by positivity
    calc ∫⁻ x in Ioi bt, ENNReal.ofReal (f x)
        ≤ ∑' n : ℕ, ∫⁻ x in Ioi bt, ENNReal.ofReal (B_env n * fF29 n x) := hstep1
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (P * ((1 + Real.sqrt ((n : ℝ) / a)) * B_env n)) :=
          tsum_le_tsum hterm_int
      _ = ENNReal.ofReal (∑' n : ℕ, P * ((1 + Real.sqrt ((n : ℝ) / a)) * B_env n)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hP_nn
            (mul_nonneg (by positivity) (hB_nn n))) (hB_sum.mul_left P)).symm
      _ ≤ ENNReal.ofReal (C_F29 * C_sum * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
            ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left]
          calc P * ∑' n : ℕ, (1 + Real.sqrt ((n : ℝ) / a)) * B_env n
              ≤ P * (C_sum * a) := mul_le_mul_of_nonneg_left hB_tsum hP_nn
            _ = C_F29 * C_sum * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
                  ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by dsimp [P]; ring
  have hf_nn : ∀ x ∈ Ioi bt, 0 ≤ f x := fun x hx => by
    have hx0 : 0 < x := hbt_pos.trans hx
    have hw := slitW0_nonneg x
    dsimp [f]; positivity
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi bt)) := by
    have h1 := (aestronglyMeasurable_pk0SlitSlice hK d coef hbt_pos ha (j := j) (k := k) hN hN1 hμ hΦ).norm
    have h2 : ContinuousOn (fun x : ℝ => slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8)
        (Ioi bt) := by
      have hw : Continuous slitW0 := by
        unfold slitW0
        exact (continuous_const.min (continuous_pow 2)).div (continuous_const.add continuous_abs)
          fun x => by positivity
      have he : Continuous (fun x : ℝ => Real.exp (12 * a * spinL Δ x)) := by unfold spinL; fun_prop
      exact ((hw.mul he).continuousOn).div (by fun_prop)
        (fun x hx => by have : 0 < x := hbt_pos.trans hx; positivity)
    have h3 : Measurable (fun x : ℝ => Real.exp (-a * S x)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hS_meas)
    exact (h1.mul (h2.aestronglyMeasurable measurableSet_Ioi)).mul h3.aestronglyMeasurable
  have hf_int : IntegrableOn f (Ioi bt) := by
    refine ⟨hf_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hf_nn x hx)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hf_nn x hx)] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le

/-- **`eq:K15` (`spinnotes:K2`(1), normalised witness form for `P_{K, 0}`):**
for any measurable scaling `H : ℝ → ℂ` and measurable real-valued `S : ℝ → ℝ` (reduces to
`pk0_eqK15_witness` via `S_raw x = S x + (H x).re`, never claiming `mbar_0 = 1`). -/
theorem pk0_eqK15_norm_witness {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt a : ℝ}, bt_lo ≤ bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {H : ℝ → ℂ} {S : ℝ → ℝ}, Measurable (fun x => (H x).re) → Measurable S →
      (∀ x : ℝ, bt < x → ∀ n : ℕ,
        ‖Complex.exp (-(a : ℂ) * H x) *
            multCoeff (a * ((j : ℝ) / (2 * a))) (pk0P K d coef (-Complex.I * (slitV bt x : ℂ))) n‖ ≤
          Real.exp (a * (S x + slitFx ((j : ℝ) / (2 * a)) x ((k : ℝ) / a + (n : ℝ) / a)))) →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let f : ℝ → ℝ := fun x =>
        ‖Complex.exp (-(a : ℂ) * H x) * pk0SlitSlice K d coef bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) * Real.exp (-a * S x)
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC_pos, hK15⟩ := pk0_eqK15_witness hK d coef hlo
  refine ⟨C, hC_pos, fun {bt a} hbt ha {N μ j k} hN hN1 hμ hNμ hΔ {Φ} hΦ {H S} hH_meas hS_meas hwit => ?_⟩
  intro Δ f
  let S_raw : ℝ → ℝ := fun x => S x + (H x).re
  have hSraw_meas : Measurable S_raw := hS_meas.add hH_meas
  have hwit_raw : ∀ x : ℝ, bt < x → ∀ n : ℕ,
      ‖multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (slitV bt x : ℂ))) n‖ ≤
        Real.exp (a * (S_raw x + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a))) := by
    intro x hx n
    have h1 := hwit x hx n
    rw [norm_mul, Complex.norm_exp, show (-(a : ℂ) * H x).re = -a * (H x).re by
      rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a * (H x).re)).le
    have hlhs : Real.exp (a * (H x).re) *
        (Real.exp (-a * (H x).re) *
          ‖multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (slitV bt x : ℂ))) n‖) =
        ‖multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (slitV bt x : ℂ))) n‖ := by
      rw [← mul_assoc, ← Real.exp_add, show a * (H x).re + -a * (H x).re = 0 by ring,
        Real.exp_zero, one_mul]
    have hrhs : Real.exp (a * (H x).re) *
        Real.exp (a * (S x + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a))) =
        Real.exp (a * (S_raw x + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a))) := by
      rw [← Real.exp_add]; congr 1; dsimp [S_raw]; ring
    rwa [hlhs, hrhs] at h2
  have hres := hK15 hbt ha hN hN1 hμ hNμ hΔ hΦ hSraw_meas hwit_raw
  have hf_eq : f = fun x =>
      ‖pk0SlitSlice K d coef bt a Φ N μ j k x‖ *
        (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) * Real.exp (-a * S_raw x) := by
    ext x; dsimp only [f, S_raw]
    rw [norm_mul, Complex.norm_exp, show (-(a : ℂ) * H x).re = -a * (H x).re by
      rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]]
    have hexp : Real.exp (-a * (H x).re) * Real.exp (-a * S x) =
        Real.exp (-a * (S x + (H x).re)) := by rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-a * (H x).re) * ‖pk0SlitSlice K d coef bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) * Real.exp (-a * S x)
        = ‖pk0SlitSlice K d coef bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
          (Real.exp (-a * (H x).re) * Real.exp (-a * S x)) := by ring
      _ = _ := by rw [hexp]
  rwa [hf_eq]

lemma measurable_pk0H_slit_re {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    {bt : ℝ} (hbt : 0 < bt) (Δ : ℝ) :
    Measurable (fun x : ℝ => if bt < x then ((Δ : ℂ) * pk0H K d coef (-Complex.I * (slitV bt x : ℂ))).re else 0) := by
  have hcont : ContinuousOn (fun x : ℝ => ((Δ : ℂ) * pk0H K d coef (-Complex.I * (slitV bt x : ℂ))).re)
      (Ioi bt) := by
    have hmaps : MapsTo (fun x : ℝ => -Complex.I * ((slitV bt x : ℝ) : ℂ)) (Ioi bt)
        ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
      intro x hx
      have hv := slitV_mem_Ioo hbt hx
      refine ⟨by simp, ?_⟩
      rintro (h | h) <;> (have := congrArg Complex.im h; simp at this; linarith [hv.1, hv.2])
    have hc := (pk0H_continuousOn hK d coef).comp
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (slitV_continuousOn bt)))
      hmaps
    exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hc)
  refine measurable_of_isOpen fun U hU => ?_
  by_cases h0 : (0 : ℝ) ∈ U
  · have hpre : (fun x : ℝ => if bt < x then ((Δ : ℂ) * pk0H K d coef (-Complex.I * (slitV bt x : ℂ))).re else 0) ⁻¹' U =
        ((Ioi bt) ∩ (fun x : ℝ => ((Δ : ℂ) * pk0H K d coef (-Complex.I * (slitV bt x : ℂ))).re) ⁻¹' U) ∪
          (Ioi bt)ᶜ := by
      ext x; by_cases hx : bt < x <;> simp [hx, h0, Set.mem_Ioi]
      exact not_lt.mp hx
    rw [hpre]
    exact (hcont.isOpen_inter_preimage isOpen_Ioi hU).measurableSet.union measurableSet_Ioi.compl
  · have hpre : (fun x : ℝ => if bt < x then ((Δ : ℂ) * pk0H K d coef (-Complex.I * (slitV bt x : ℂ))).re else 0) ⁻¹' U =
        (Ioi bt) ∩ (fun x : ℝ => ((Δ : ℂ) * pk0H K d coef (-Complex.I * (slitV bt x : ℂ))).re) ⁻¹' U := by
      ext x; by_cases hx : bt < x <;> simp [hx, h0, Set.mem_Ioi]
    rw [hpre]
    exact (hcont.isOpen_inter_preimage isOpen_Ioi hU).measurableSet

/-- **`eq:K15` (`spinnotes:K2`(1), directly from `SpinZEnclosures.IsSlitMajCauchy (pk0Fam K d coef Δ) κ Δ Sm`):**
because `P_{K, 0}` is an entire polynomial in `q`, `IsSlitMajCauchy` (only `ρ > 0`) suffices with no
pole-disc side condition, yielding the sharp `a²` rate directly. -/
theorem pk0_eqK15_of_cauchy {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ a : ℝ}, 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {Sm : ℝ → ℝ}, Measurable Sm →
      IsSlitMajCauchy (pk0Fam K d coef ((j : ℝ) / (2 * a))) κ ((j : ℝ) / (2 * a)) Sm →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let bt : ℝ := btOf κ Δ
      let f : ℝ → ℝ := fun x =>
        ‖Complex.exp (-(a : ℂ) * ((Δ : ℂ) * pk0H K d coef (-Complex.I * (slitV bt x : ℂ)))) *
            pk0SlitSlice K d coef bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
          Real.exp (-a * Sm (slitV bt x))
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC_pos, hK15⟩ := pk0_eqK15_norm_witness hK d coef hlo
  refine ⟨C, hC_pos, fun {κ a} ha {N μ j k} hN hN1 hμ hNμ hΔ hbt {Φ} hΦ {Sm} hSm_meas hcauchy => ?_⟩
  intro Δ bt f
  have hbt_pos : 0 < bt := lt_of_lt_of_le hlo hbt
  have ha_pos : 0 < a := by linarith
  have hA_eq : aOfBt bt = AOf κ Δ := rfl
  let H : ℝ → ℂ := fun x =>
    if bt < x then (Δ : ℂ) * pk0H K d coef (-Complex.I * (slitV bt x : ℂ)) else 0
  have hH_meas : Measurable (fun x => (H x).re) := by
    have heq : (fun x => (H x).re) =
        fun x => if bt < x then ((Δ : ℂ) * pk0H K d coef (-Complex.I * (slitV bt x : ℂ))).re else 0 := by
      ext x; dsimp only [H]; split_ifs <;> simp
    rw [heq]; exact measurable_pk0H_slit_re hK d coef hbt_pos Δ
  have hSv_meas : Measurable (fun x => Sm (slitV bt x)) :=
    hSm_meas.comp ((Real.continuous_sqrt.comp (by fun_prop)).div (by fun_prop)
      (fun x => (Real.cosh_pos _).ne')).measurable
  have hcoef : ∀ x : ℝ, bt < x → ∀ n : ℕ,
      ‖Complex.exp (-(a : ℂ) * H x) *
          multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (slitV bt x : ℂ))) n‖ ≤
        Real.exp (a * (Sm (slitV bt x) + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a))) := by
    intro x hx n
    simp only [H, hx, ↓reduceIte]
    set v : ℝ := slitV bt x
    have hv : v ∈ Ioo (0 : ℝ) 1 := slitV_mem_Ioo hbt_pos hx
    have hxv : slitX (AOf κ Δ) v = x := by rw [← hA_eq]; exact slitX_slitV hbt_pos hx
    obtain ⟨ρ, hρ_pos, hρ_bd⟩ := (hcauchy v hv).2 ((n : ℝ) / a) (by positivity)
    set M : ℝ := Sm v + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a) +
      ((n : ℝ) / a) * Real.log ρ + ((Δ : ℂ) * pk0H K d coef (-Complex.I * (v : ℂ))).re
    have hM : ∀ q : ℂ, ‖q‖ = ρ →
        ((Δ : ℂ) * pk0P K d coef (-Complex.I * (v : ℂ)) q).re ≤ M := by
      intro q hq
      have hq_polar : q = (ρ : ℂ) * Complex.exp ((q.arg : ℂ) * Complex.I) := by
        rw [← hq, Complex.norm_mul_exp_arg_mul_I]
      have h1 := hρ_bd q.arg
      dsimp only [pk0Fam] at h1
      rw [hxv, ← hq_polar] at h1
      have hfx_mono : slitFx Δ x ((n : ℝ) / a) ≤ slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a) :=
        slitFx_mono (by linarith [show (0 : ℝ) ≤ (k : ℝ) / a by positivity])
      unfold slitFx at hfx_mono
      dsimp only [M, slitFx, Δ] at h1 hfx_mono ⊢
      linarith
    have hC := multCoeff_cauchy (a := a) ha_pos.le
      (P := fun q => (Δ : ℂ) * pk0P K d coef (-Complex.I * (v : ℂ)) q)
      ((differentiable_const _).mul (pk0P_differentiable hK d coef _)) hρ_pos hM n
    rw [multCoeff_const_mul a Δ] at hC
    rw [norm_mul, Complex.norm_exp, show (-(a : ℂ) * ((Δ : ℂ) * pk0H K d coef (-Complex.I * (v : ℂ)))).re =
      -a * ((Δ : ℂ) * pk0H K d coef (-Complex.I * (v : ℂ))).re by
      rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]]
    calc Real.exp (-a * ((Δ : ℂ) * pk0H K d coef (-Complex.I * (v : ℂ))).re) *
            ‖multCoeff (a * Δ) (pk0P K d coef (-Complex.I * (v : ℂ))) n‖
        ≤ Real.exp (-a * ((Δ : ℂ) * pk0H K d coef (-Complex.I * (v : ℂ))).re) *
            (ρ⁻¹ ^ n * Real.exp (a * M)) :=
          mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le
      _ = Real.exp (a * (Sm v + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a))) := by
          have hρ_pow : ρ⁻¹ ^ n = Real.exp (-(n : ℝ) * Real.log ρ) := by
            conv_lhs => rw [← Real.exp_log hρ_pos]
            rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
          rw [hρ_pow, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 1; dsimp only [M]; field_simp [ha_pos.ne']; ring
  have hres := hK15 hbt ha hN hN1 hμ hNμ hΔ hΦ hH_meas hSv_meas hcoef
  have heq_Ioi : EqOn (fun x =>
      ‖Complex.exp (-(a : ℂ) * H x) * pk0SlitSlice K d coef bt a Φ N μ j k x‖ *
        (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
        Real.exp (-a * Sm (slitV bt x))) f (Ioi bt) := fun x hx => by
    have hx' : bt < x := hx
    simp only [H, f, hx', ↓reduceIte]
  refine ⟨hres.1.congr_fun heq_Ioi measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq_Ioi]
  exact hres.2

/-- **`eq:K15` directly instantiated for `SpinZEnclosures.p40Fam Δ`** from
`IsSlitMajCauchy (p40Fam Δ) κ Δ Sm` (exact hypothesis of `SpinZEnclosures.k2_slit`). -/
theorem p40Fam_eqK15_of_cauchy {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ a : ℝ}, 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {Sm : ℝ → ℝ}, Measurable Sm →
      IsSlitMajCauchy (p40Fam ((j : ℝ) / (2 * a))) κ ((j : ℝ) / (2 * a)) Sm →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let bt : ℝ := btOf κ Δ
      let f : ℝ → ℝ := fun x =>
        ‖Complex.exp (-(a : ℂ) * (p40Fam Δ).slitH (slitV bt x)) *
            pk0SlitSlice 4 2 p40Coef bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
          Real.exp (-a * Sm (slitV bt x))
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC_pos, hK15⟩ := pk0_eqK15_of_cauchy (K := 4) (by norm_num) 2 p40Coef hlo
  refine ⟨C, hC_pos, fun {κ a} ha {N μ j k} hN hN1 hμ hNμ hΔ hbt {Φ} hΦ {Sm} hSm_meas hcauchy => ?_⟩
  intro Δ bt f
  have hbt_pos : 0 < bt := lt_of_lt_of_le hlo hbt
  have hcauchy' : IsSlitMajCauchy (pk0Fam 4 2 p40Coef Δ) κ Δ Sm := by
    intro v hv
    refine ⟨(hcauchy v hv).1, fun u hu => ?_⟩
    obtain ⟨ρ, hρ_pos, hρ_bd⟩ := (hcauchy v hv).2 u hu
    refine ⟨ρ, hρ_pos, fun θ => ?_⟩
    have h1 := hρ_bd θ
    dsimp only [p40Fam, pk0Fam] at h1 ⊢
    rwa [← pk0P_p40_slit hv.1.le hv.2, ← pk0H_p40_slit hv.1.le hv.2] at h1
  have hres := hK15 (k := k) ha hN hN1 hμ hNμ hΔ hbt hΦ hSm_meas hcauchy'
  have heq : EqOn (fun x =>
      ‖Complex.exp (-(a : ℂ) * ((Δ : ℂ) * pk0H 4 2 p40Coef (-Complex.I * (slitV bt x : ℂ)))) *
          pk0SlitSlice 4 2 p40Coef bt a Φ N μ j k x‖ *
        (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
        Real.exp (-a * Sm (slitV bt x))) f (Ioi bt) := fun x hx => by
    have hv := slitV_mem_Ioo hbt_pos hx
    dsimp only [f, p40Fam]
    rw [pk0H_p40_slit hv.1.le hv.2]
  refine ⟨hres.1.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq]
  exact hres.2

/-! ### Section 5: Lemma K.2(2) — Analytic continuation on `|ζ| < 1`, tip vanishing to order `≥ 2`,
and `O(Δ |ζ|²)` inversion & reinstatement costs -/

/-! #### Analytic continuations of `b`, `bCothHat`, and `FStarHat` on `Metric.ball 0 1` -/

/-- Holomorphic `√(1 - ζ²)` on `Metric.ball 0 1`. -/
noncomputable def sNTip (ζ : ℂ) : ℂ := csqrt (1 - ζ ^ 2)

/-- Holomorphic `√(1 + ζ²)` on `Metric.ball 0 1`. -/
noncomputable def sDTip (ζ : ℂ) : ℂ := csqrt (1 + ζ ^ 2)

/-- Holomorphic `(√2 + √(1 - ζ²)) / √(1 + ζ²)` on `Metric.ball 0 1`. -/
noncomputable def eTip (ζ : ℂ) : ℂ := (((√2 : ℝ) : ℂ) + sNTip ζ) / sDTip ζ

/-- Holomorphic inverse chart `b(ζ) = log(eTip ζ) / π` on `Metric.ball 0 1` (`spinnotes:K2`(2)). -/
noncomputable def bTip (ζ : ℂ) : ℂ := Complex.log (eTip ζ) / (π : ℂ)

/-- Holomorphic `b(ζ) coth(π b(ζ))` on `Metric.ball 0 1`. -/
noncomputable def bCothTip (ζ : ℂ) : ℂ := bCoth (bTip ζ)

/-- Auxiliary holomorphic function `g(ζ) = (√(1 - ζ²) - i √2 ζ) / √(1 + ζ²)` on `Metric.ball 0 1`,
satisfying `g(ζ) * ((√(1 - ζ²) + i √2 ζ) / √(1 + ζ²)) = 1` and `g(ζ) ∈ Complex.slitPlane`. -/
noncomputable def gUTip (ζ : ℂ) : ℂ :=
  (sNTip ζ - Complex.I * ((√2 : ℝ) : ℂ) * ζ) / sDTip ζ

/-- Analytic continuation of `FStarHat` on `Metric.ball 0 1` (`spinnotes:K2`(1)–(2)):
`FStarTip ζ = (π - 2 i log(gUTip ζ)) / bTip ζ`. -/
noncomputable def FStarTip (ζ : ℂ) : ℂ :=
  ((π : ℂ) - 2 * Complex.I * Complex.log (gUTip ζ)) / bTip ζ

lemma one_sub_sq_re_pos {ζ : ℂ} (hζ : ‖ζ‖ < 1) : 0 < (1 - ζ ^ 2).re := by
  have h1 : (ζ ^ 2).re ≤ ‖ζ ^ 2‖ := Complex.re_le_norm _
  rw [norm_pow] at h1
  have h2 : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
  simp only [Complex.sub_re, Complex.one_re]; linarith

lemma one_add_sq_re_pos {ζ : ℂ} (hζ : ‖ζ‖ < 1) : 0 < (1 + ζ ^ 2).re := by
  have h1 : -(ζ ^ 2).re ≤ ‖ζ ^ 2‖ := by
    have := Complex.abs_re_le_norm (ζ ^ 2); linarith [(abs_le.mp this).1]
  rw [norm_pow] at h1
  have h2 : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
  simp only [Complex.add_re, Complex.one_re]; linarith

lemma csqrt_abs_im_lt_re {w : ℂ} (hw : 0 < w.re) : |(csqrt w).im| < (csqrt w).re := by
  have hre : 0 < (csqrt w).re := csqrt_re_pos_of_re_pos hw
  have hsq : (csqrt w).re ^ 2 - (csqrt w).im ^ 2 = w.re := by
    have := congrArg Complex.re (csqrt_sq w)
    rwa [sq_re] at this
  have hlt : (csqrt w).im ^ 2 < (csqrt w).re ^ 2 := by linarith
  have := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hre.le] at this

lemma csqrt_differentiableAt_of_re_pos {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ csqrt w := by
  have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
  have hev : csqrt =ᶠ[𝓝 w] fun z => Complex.exp (Complex.log z * (1 / 2 : ℂ)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with z hz
    exact csqrt_eq_exp (by intro h; rw [h] at hz; simp at hz)
  exact (((differentiableAt_id.clog hslit).mul_const (1 / 2 : ℂ)).cexp).congr_of_eventuallyEq hev

lemma sNTip_differentiableOn : DifferentiableOn ℂ sNTip (Metric.ball 0 1) := fun ζ hζ => by
  have hnorm : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
  have h1 := csqrt_differentiableAt_of_re_pos (one_sub_sq_re_pos hnorm)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) - z ^ 2) ζ := by fun_prop
  exact (h1.comp ζ h2).differentiableWithinAt

lemma sDTip_differentiableOn : DifferentiableOn ℂ sDTip (Metric.ball 0 1) := fun ζ hζ => by
  have hnorm : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
  have h1 := csqrt_differentiableAt_of_re_pos (one_add_sq_re_pos hnorm)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) + z ^ 2) ζ := by fun_prop
  exact (h1.comp ζ h2).differentiableWithinAt

lemma sDTip_ne_zero {ζ : ℂ} (hζ : ‖ζ‖ < 1) : sDTip ζ ≠ 0 := by
  have hre : 0 < (sDTip ζ).re := csqrt_re_pos_of_re_pos (one_add_sq_re_pos hζ)
  intro h; rw [h] at hre; simp at hre

lemma div_re_pos_of_abs_im_lt_re {u v : ℂ} (hu : |u.im| < u.re) (hv : |v.im| < v.re) :
    0 < (u / v).re := by
  have hure : 0 < u.re := lt_of_le_of_lt (abs_nonneg _) hu
  have hvre : 0 < v.re := lt_of_le_of_lt (abs_nonneg _) hv
  have hv0 : v ≠ 0 := by intro h; rw [h] at hvre; simp at hvre
  rw [Complex.div_re]
  have hns : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv0
  have hprod : |u.im * v.im| < u.re * v.re := by
    rw [abs_mul]; exact mul_lt_mul'' hu hv (abs_nonneg _) (abs_nonneg _)
  have hnum : 0 < u.re * v.re + u.im * v.im := by linarith [(abs_lt.mp hprod).1]
  have heq : u.re * v.re / Complex.normSq v + u.im * v.im / Complex.normSq v =
      (u.re * v.re + u.im * v.im) / Complex.normSq v := by ring
  rw [heq]; exact div_pos hnum hns

lemma eTip_re_pos {ζ : ℂ} (hζ : ‖ζ‖ < 1) : 0 < (eTip ζ).re := by
  have hN := csqrt_abs_im_lt_re (one_sub_sq_re_pos hζ)
  have hD := csqrt_abs_im_lt_re (one_add_sq_re_pos hζ)
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hnum : |(((√2 : ℝ) : ℂ) + sNTip ζ).im| < (((√2 : ℝ) : ℂ) + sNTip ζ).re := by
    unfold sNTip
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.add_re, Complex.ofReal_re]
    linarith
  exact div_re_pos_of_abs_im_lt_re hnum hD

lemma bTip_differentiableOn : DifferentiableOn ℂ bTip (Metric.ball 0 1) := by
  have he_diff : DifferentiableOn ℂ eTip (Metric.ball 0 1) := fun ζ hζ => by
    have hnorm : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    exact ((differentiableWithinAt_const _).add (sNTip_differentiableOn ζ hζ)).div
      (sDTip_differentiableOn ζ hζ) (sDTip_ne_zero hnorm)
  intro ζ hζ
  have hnorm : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
  have hslit : eTip ζ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (eTip_re_pos hnorm))
  exact ((he_diff ζ hζ).clog hslit).div_const (π : ℂ)

lemma bTip_neg (ζ : ℂ) : bTip (-ζ) = bTip ζ := by
  unfold bTip eTip sNTip sDTip
  rw [neg_sq]

lemma bTip_abs_im_lt_half {ζ : ℂ} (hζ : ‖ζ‖ < 1) : |(bTip ζ).im| < 1 / 2 := by
  have hre : 0 < (eTip ζ).re := eTip_re_pos hζ
  have harg : |(eTip ζ).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  unfold bTip
  rw [Complex.div_ofReal_im, Complex.log_im, abs_div, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  linarith

lemma bTip_ne_zero {ζ : ℂ} (hζ : ‖ζ‖ < 1) : bTip ζ ≠ 0 := by
  intro h0
  unfold bTip at h0
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hlog : Complex.log (eTip ζ) = 0 := (div_eq_zero_iff.mp h0).resolve_right hpi
  have he1 : eTip ζ = 1 := by
    have hne : eTip ζ ≠ 0 := by
      have hre := eTip_re_pos hζ; intro h; rw [h] at hre; simp at hre
    rw [← Complex.exp_log hne, hlog, Complex.exp_zero]
  have hDne : sDTip ζ ≠ 0 := sDTip_ne_zero hζ
  have hsum : ((√2 : ℝ) : ℂ) + sNTip ζ = sDTip ζ := by
    unfold eTip at he1; exact (div_eq_one_iff_eq hDne).mp he1
  have hsq : (((√2 : ℝ) : ℂ) + sNTip ζ) ^ 2 = sDTip ζ ^ 2 := congrArg (· ^ 2) hsum
  have hNsq : sNTip ζ ^ 2 = 1 - ζ ^ 2 := csqrt_sq _
  have hDsq : sDTip ζ ^ 2 = 1 + ζ ^ 2 := csqrt_sq _
  have hrel : 1 + ((√2 : ℝ) : ℂ) * sNTip ζ = ζ ^ 2 := by
    have h2 : (((√2 : ℝ) : ℂ) + sNTip ζ) ^ 2 = 2 + 2 * ((√2 : ℝ) : ℂ) * sNTip ζ + sNTip ζ ^ 2 := by
      calc (((√2 : ℝ) : ℂ) + sNTip ζ) ^ 2
          = ((√2 : ℝ) : ℂ) ^ 2 + 2 * ((√2 : ℝ) : ℂ) * sNTip ζ + sNTip ζ ^ 2 := by ring
        _ = 2 + 2 * ((√2 : ℝ) : ℂ) * sNTip ζ + sNTip ζ ^ 2 := by rw [sqrt_two_sq_C]
    rw [h2, hNsq, hDsq] at hsq
    linear_combination hsq / 2
  have hre_eq := congrArg Complex.re hrel
  have hNre : 0 < (sNTip ζ).re := csqrt_re_pos_of_re_pos (one_sub_sq_re_pos hζ)
  have hLHS : 1 < (1 + ((√2 : ℝ) : ℂ) * sNTip ζ).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
    nlinarith [Real.sqrt_pos.mpr zero_lt_two]
  have hRHS : (ζ ^ 2).re < 1 := by
    have h1 : (ζ ^ 2).re ≤ ‖ζ ^ 2‖ := Complex.re_le_norm _
    rw [norm_pow] at h1
    nlinarith [norm_nonneg ζ]
  linarith

lemma bTip_zero : bTip 0 = (xiStar : ℂ) := by
  have hN0 : sNTip 0 = 1 := by unfold sNTip csqrt; simp
  have hD0 : sDTip 0 = 1 := by unfold sDTip csqrt; simp
  have hE0 : eTip 0 = ((√2 + 1 : ℝ) : ℂ) := by
    unfold eTip; rw [hN0, hD0, div_one]; push_cast; ring
  have hs2p1_pos : (0 : ℝ) < √2 + 1 := by linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hlogE0 : Real.log (√2 + 1) = π * xiStar := by
    have h1 : Real.arsinh 1 = Real.log (√2 + 1) := by unfold Real.arsinh; norm_num; ring_nf
    unfold xiStar; rw [← h1]; field_simp [Real.pi_ne_zero]
  unfold bTip
  rw [hE0, ← Complex.ofReal_log hs2p1_pos.le, hlogE0]
  push_cast
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi]

lemma bCothTip_differentiableOn : DifferentiableOn ℂ bCothTip (Metric.ball 0 1) :=
  bCoth_differentiableOn.comp bTip_differentiableOn fun ζ hζ => by
    have hnorm : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    show |(bTip ζ).im| < 1
    linarith [bTip_abs_im_lt_half hnorm]

lemma bCothTip_neg (ζ : ℂ) : bCothTip (-ζ) = bCothTip ζ := by
  unfold bCothTip; rw [bTip_neg]

lemma gUTip_mul_inv {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    gUTip ζ * ((sNTip ζ + Complex.I * ((√2 : ℝ) : ℂ) * ζ) / sDTip ζ) = 1 := by
  have hDne : sDTip ζ ≠ 0 := sDTip_ne_zero hζ
  unfold gUTip
  rw [div_mul_div_comm, ← pow_two]
  have hnum : (sNTip ζ - Complex.I * ((√2 : ℝ) : ℂ) * ζ) *
      (sNTip ζ + Complex.I * ((√2 : ℝ) : ℂ) * ζ) = sDTip ζ ^ 2 := by
    have h1 : (sNTip ζ - Complex.I * ((√2 : ℝ) : ℂ) * ζ) *
        (sNTip ζ + Complex.I * ((√2 : ℝ) : ℂ) * ζ) =
        sNTip ζ ^ 2 - Complex.I ^ 2 * ((√2 : ℝ) : ℂ) ^ 2 * ζ ^ 2 := by ring
    rw [h1, Complex.I_sq, sqrt_two_sq_C, show sNTip ζ ^ 2 = 1 - ζ ^ 2 from csqrt_sq _,
      show sDTip ζ ^ 2 = 1 + ζ ^ 2 from csqrt_sq _]
    ring
  rw [hnum, div_self (pow_ne_zero 2 hDne)]

lemma gUTip_mem_slitPlane {ζ : ℂ} (hζ : ‖ζ‖ < 1) : gUTip ζ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨hre_le, him_eq⟩ := hnot
  have hprod := gUTip_mul_inv hζ
  have hg_ne : gUTip ζ ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hg_inv : (gUTip ζ)⁻¹ = (sNTip ζ + Complex.I * ((√2 : ℝ) : ℂ) * ζ) / sDTip ζ :=
    inv_eq_of_mul_eq_one_right hprod
  have hsum_eq : gUTip ζ + (gUTip ζ)⁻¹ = 2 * (sNTip ζ / sDTip ζ) := by
    rw [hg_inv]; unfold gUTip; ring
  have hre_pos : 0 < (gUTip ζ + (gUTip ζ)⁻¹).re := by
    rw [hsum_eq, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    have hdiv := div_re_pos_of_abs_im_lt_re
      (csqrt_abs_im_lt_re (one_sub_sq_re_pos hζ))
      (csqrt_abs_im_lt_re (one_add_sq_re_pos hζ))
    unfold sNTip sDTip
    linarith
  have hg_real : gUTip ζ = ((gUTip ζ).re : ℂ) := Complex.ext rfl (by simp [him_eq])
  have ht_neg : (gUTip ζ).re < 0 := lt_of_le_of_ne hre_le (fun h => hg_ne (by rw [hg_real, h]; simp))
  have hre_neg : (gUTip ζ + (gUTip ζ)⁻¹).re < 0 := by
    rw [hg_real, ← Complex.ofReal_inv, ← Complex.ofReal_add, Complex.ofReal_re]
    linarith [inv_neg''.mpr ht_neg]
  linarith

lemma FStarTip_differentiableOn : DifferentiableOn ℂ FStarTip (Metric.ball 0 1) := by
  have hg_diff : DifferentiableOn ℂ gUTip (Metric.ball 0 1) := fun ζ hζ => by
    have hnorm : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hlin : DifferentiableWithinAt ℂ (fun z : ℂ => Complex.I * ((√2 : ℝ) : ℂ) * z)
        (Metric.ball 0 1) ζ := by fun_prop
    exact ((sNTip_differentiableOn ζ hζ).sub hlin).div (sDTip_differentiableOn ζ hζ)
      (sDTip_ne_zero hnorm)
  intro ζ hζ
  have hnorm : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
  have hlog : DifferentiableWithinAt ℂ (fun z => Complex.log (gUTip z)) (Metric.ball 0 1) ζ :=
    (hg_diff ζ hζ).clog (gUTip_mem_slitPlane hnorm)
  exact ((differentiableWithinAt_const _).sub ((differentiableWithinAt_const _).mul hlog)).div
    (bTip_differentiableOn ζ hζ) (bTip_ne_zero hnorm)

lemma bTip_eq_fB_real {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    bTip (r : ℂ) = fB (r : ℂ) := by
  have h1m : 0 < 1 - r ^ 2 := by nlinarith
  have h1p : 0 < 1 + r ^ 2 := by positivity
  have hN : sNTip (r : ℂ) = fN (r : ℂ) := by
    unfold sNTip fN
    rw [show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring,
      sqrtUpper_ofReal_nonneg h1m.le]
    have hsq : ((√(1 - r ^ 2) : ℝ) : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt h1m.le]
    rw [← hsq, csqrt_sq_of_re_pos (by simp [Real.sqrt_pos.mpr h1m])]
  have hD : sDTip (r : ℂ) = fD (r : ℂ) := by
    unfold sDTip fD
    rw [show (1 : ℂ) + (r : ℂ) ^ 2 = ((1 + r ^ 2 : ℝ) : ℂ) by push_cast; ring,
      sqrtLower_ofReal_nonneg h1p.le]
    have hsq : ((√(1 + r ^ 2) : ℝ) : ℂ) ^ 2 = ((1 + r ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt h1p.le]
    rw [← hsq, csqrt_sq_of_re_pos (by simp [Real.sqrt_pos.mpr h1p])]
  unfold bTip fB eTip fE
  rw [hN, hD]

lemma bCothTip_eq_bCothHat_real {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    bCothTip (r : ℂ) = bCothHat (r : ℂ) := by
  unfold bCothTip bCothHat
  simp only [Complex.ofReal_im, le_refl, ↓reduceIte]
  rw [bTip_eq_fB_real hr0 hr1]

lemma FStarTip_eq_FStarHat_real {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    FStarTip (r : ℂ) = FStarHat (r : ℂ) := by
  have h1m : 0 < 1 - r ^ 2 := by nlinarith
  have h1p : 0 < 1 + r ^ 2 := by positivity
  have hN_val : sNTip (r : ℂ) = ((√(1 - r ^ 2) : ℝ) : ℂ) := by
    unfold sNTip
    rw [show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring]
    have hsq : ((√(1 - r ^ 2) : ℝ) : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt h1m.le]
    rw [← hsq, csqrt_sq_of_re_pos (by simp [Real.sqrt_pos.mpr h1m])]
  have hD_val : sDTip (r : ℂ) = ((√(1 + r ^ 2) : ℝ) : ℂ) := by
    unfold sDTip
    rw [show (1 : ℂ) + (r : ℂ) ^ 2 = ((1 + r ^ 2 : ℝ) : ℂ) by push_cast; ring]
    have hsq : ((√(1 + r ^ 2) : ℝ) : ℂ) ^ 2 = ((1 + r ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt h1p.le]
    rw [← hsq, csqrt_sq_of_re_pos (by simp [Real.sqrt_pos.mpr h1p])]
  have hfN_val : fN (r : ℂ) = sNTip (r : ℂ) := by
    unfold fN; rw [show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring,
      sqrtUpper_ofReal_nonneg h1m.le, hN_val]
  have hfD_val : fD (r : ℂ) = sDTip (r : ℂ) := by
    unfold fD; rw [show (1 : ℂ) + (r : ℂ) ^ 2 = ((1 + r ^ 2 : ℝ) : ℂ) by push_cast; ring,
      sqrtLower_ofReal_nonneg h1p.le, hD_val]
  have hU_eq : fU (r : ℂ) = Complex.I * gUTip (r : ℂ) := by
    unfold fU gUTip
    rw [hfN_val, hfD_val]
    have hI2 : Complex.I * (-Complex.I * ((√2 : ℝ) : ℂ) * (r : ℂ)) = ((√2 : ℝ) : ℂ) * (r : ℂ) := by
      calc Complex.I * (-Complex.I * ((√2 : ℝ) : ℂ) * (r : ℂ))
          = -(Complex.I ^ 2) * ((√2 : ℝ) : ℂ) * (r : ℂ) := by ring
        _ = ((√2 : ℝ) : ℂ) * (r : ℂ) := by rw [Complex.I_sq]; ring
    rw [mul_div_assoc', mul_sub, mul_comm Complex.I (sNTip (r : ℂ))]
    linear_combination (congrArg (· / sDTip (r : ℂ)) hI2).symm
  have hg_re : 0 < (gUTip (r : ℂ)).re := by
    unfold gUTip; rw [hN_val, hD_val, Complex.div_ofReal_re]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, sub_self]
    exact div_pos (Real.sqrt_pos.mpr h1m) (Real.sqrt_pos.mpr h1p)
  have hg_im : (gUTip (r : ℂ)).im < 0 := by
    unfold gUTip; rw [hN_val, hD_val, Complex.div_ofReal_im]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, one_mul, zero_add, zero_sub]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hr0))
      (Real.sqrt_pos.mpr h1p)
  have hg_ne : gUTip (r : ℂ) ≠ 0 := by intro h; rw [h] at hg_re; simp at hg_re
  have harg_gt : -(π / 2) < (gUTip (r : ℂ)).arg :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hg_re))).1
  have harg_lt : (gUTip (r : ℂ)).arg < 0 := Complex.arg_neg_iff.mpr hg_im
  have hlog_eq : Complex.log (fU (r : ℂ)) = Complex.log (gUTip (r : ℂ)) + Complex.I * ((π / 2 : ℝ) : ℂ) := by
    set w : ℂ := Complex.log (gUTip (r : ℂ)) + Complex.I * ((π / 2 : ℝ) : ℂ)
    have hexp : Complex.exp w = fU (r : ℂ) := by
      dsimp only [w]
      rw [Complex.exp_add, Complex.exp_log hg_ne, mul_comm Complex.I]
      push_cast
      rw [Complex.exp_pi_div_two_mul_I, mul_comm, hU_eq]
    have him_lo : -π < w.im := by
      dsimp only [w]; simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.I_re,
        Complex.ofReal_im, mul_zero, Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
      linarith [Real.pi_pos]
    have him_hi : w.im ≤ π := by
      dsimp only [w]; simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.I_re,
        Complex.ofReal_im, mul_zero, Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
      linarith [Real.pi_pos]
    rw [← hexp, Complex.log_exp him_lo him_hi]
  have hne1 : (r : ℂ) ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hneI : (r : ℂ) ≠ -Complex.I := by intro h; have := congrArg Complex.im h; simp at this
  unfold FStarHat FStarHatQ
  simp only [Complex.ofReal_im, le_refl, ↓reduceIte, hne1, hneI]
  rw [← bTip_eq_fB_real hr0 hr1, hlog_eq]
  unfold FStarTip
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Identity-principle agreement on `{0 ≤ Re ζ} ∩ ball 0 1` for holomorphic functions matching on
`(0, 1) ⊂ ℝ`. -/
lemma eqOn_rhp_ball_of_eq_real {f g : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg_diff : DifferentiableOn ℂ g {ζ : ℂ | 0 < ζ.re})
    (hg_cont : ContinuousOn g ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}))
    (hreal : ∀ r : ℝ, 0 < r → r < 1 → f (r : ℂ) = g (r : ℂ)) :
    ∀ ζ : ℂ, 0 ≤ ζ.re → ‖ζ‖ < 1 → f ζ = g ζ := by
  set U : Set ℂ := {ζ : ℂ | 0 < ζ.re} ∩ Metric.ball (0 : ℂ) 1
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  have hU_preconn : IsPreconnected U :=
    ((convex_halfSpace_re_gt (0 : ℝ)).inter (convex_ball (0 : ℂ) 1)).isPreconnected
  have hf_an : AnalyticOnNhd ℂ f U :=
    (hf_diff.mono Set.inter_subset_right).analyticOnNhd hU_open
  have hg_an : AnalyticOnNhd ℂ g U :=
    (hg_diff.mono Set.inter_subset_left).analyticOnNhd hU_open
  have hz0 : ((1 / 2 : ℝ) : ℂ) ∈ U := by
    refine ⟨by norm_num, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), f z = g z := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [mem_nhdsWithin_iff] at hs
    obtain ⟨ε, hε_pos, hε⟩ := hs
    set t : ℝ := min (ε / 2) (1 / 4)
    have ht_pos : 0 < t := lt_min (half_pos hε_pos) (by norm_num)
    have ht_lt : t < ε := (min_le_left _ _).trans_lt (by linarith)
    have ht_le : t ≤ 1 / 4 := min_le_right _ _
    refine ⟨(((1 / 2 : ℝ) + t : ℝ) : ℂ), ?_, hreal _ (by linarith) (by linarith)⟩
    apply hε
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub,
        show (1 / 2 : ℝ) + t - 1 / 2 = t by ring, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact ht_lt
    · intro heq; have := congrArg Complex.re heq; simp at this; linarith
  have hEq_open : EqOn f g U := hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hU_preconn hz0 hfreq
  intro ζ hζ hnorm
  have hpath0 : Tendsto (fun ε : ℝ => ζ + (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 ζ) := by
    have h1 : Tendsto (fun ε : ℝ => ζ + (ε : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (ζ + 0)) :=
      tendsto_const_nhds.add Complex.continuous_ofReal.continuousAt
    simpa using h1.mono_left nhdsWithin_le_nhds
  have hpathU : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ζ + (ε : ℂ) ∈ U := by
    have hlt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 - ‖ζ‖ :=
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 - ‖ζ‖ by linarith))
    filter_upwards [self_mem_nhdsWithin, hlt] with ε hε_pos hε_lt
    have hε0 : 0 < ε := hε_pos
    refine ⟨show 0 < (ζ + (ε : ℂ)).re by simp only [Complex.add_re, Complex.ofReal_re]; linarith, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖ζ + (ε : ℂ)‖ ≤ ‖ζ‖ + ‖(ε : ℂ)‖ := norm_add_le _ _
      _ = ‖ζ‖ + ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
      _ < 1 := by linarith
  have hζ_mem : ζ ∈ ({z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}) := by
    refine ⟨hζ, ?_⟩
    rintro (rfl | rfl) <;> simp at hnorm
  have hf_lim : Tendsto (fun ε : ℝ => f (ζ + (ε : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (f ζ)) :=
    ((hf_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right]; exact hnorm))).tendsto).comp hpath0
  have hg_lim : Tendsto (fun ε : ℝ => g (ζ + (ε : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (g ζ)) := by
    refine (hg_cont ζ hζ_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpath0 ?_)
    filter_upwards [hpathU] with ε hε
    have hre : 0 < (ζ + (ε : ℂ)).re := hε.1
    refine ⟨hre.le, ?_⟩
    rintro (h | h) <;> (rw [h] at hre; simp at hre)
  exact tendsto_nhds_unique hf_lim (hg_lim.congr' (hpathU.mono fun ε hε => (hEq_open hε).symm))

/-- `bCothTip` agrees with `bCothHat` on `{0 ≤ Re ζ} ∩ ball 0 1` (`spinnotes:K2`(1)–(2)). -/
theorem bCothTip_eq_bCothHat {ζ : ℂ} (hζ : 0 ≤ ζ.re) (hnorm : ‖ζ‖ < 1) :
    bCothTip ζ = bCothHat ζ :=
  eqOn_rhp_ball_of_eq_real bCothTip_differentiableOn bCothHat_differentiableOn bCothHat_continuousOn
    (fun _ h0 h1 => bCothTip_eq_bCothHat_real h0 h1) ζ hζ hnorm

/-- `FStarTip` agrees with `FStarHat` on `{0 ≤ Re ζ} ∩ ball 0 1` (`spinnotes:K2`(1)–(2)). -/
theorem FStarTip_eq_FStarHat {ζ : ℂ} (hζ : 0 ≤ ζ.re) (hnorm : ‖ζ‖ < 1) :
    FStarTip ζ = FStarHat ζ :=
  eqOn_rhp_ball_of_eq_real FStarTip_differentiableOn FStarHat_differentiableOn
    (FStarHat_continuousOn.mono Set.sdiff_subset)
    (fun _ h0 h1 => FStarTip_eq_FStarHat_real h0 h1) ζ hζ hnorm

/-! #### Analytic continuation of `P_{K, 0}` coefficients and `h_{K, 0}` on `Metric.ball 0 1`, and order `≥ 2` vanishing -/

/-- Analytic continuation of `g_{1, 0}` on `Metric.ball 0 1`. -/
noncomputable def g1Tip (ζ : ℂ) : ℂ :=
  ((G1 : ℂ) * bCothTip ζ - 2) * Complex.exp (FStarTip ζ)

/-- Analytic continuation of `g_{r, 0}` on `Metric.ball 0 1`. -/
noncomputable def pk0GTip (d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) (ζ : ℂ) : ℂ :=
  if r = 1 then g1Tip ζ
  else if 2 ≤ r then
    BC ζ ^ 3 * (1 - Complex.exp (-FStarTip ζ)) ^ 2 * pk0Poly d coef r (tauC ζ)
  else 0

/-- Analytic continuation of `tilde g_{r, 0}` on `Metric.ball 0 1` (`spinnotes:K2`(1)–(2)). -/
noncomputable def pk0TildeGTip (K d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) (ζ : ℂ) : ℂ :=
  if r = 1 then
    g1Tip ζ - ∑ m ∈ Finset.Icc 2 K,
      (m : ℂ) * Complex.exp (-FStarTip ζ) ^ (m - 1) * pk0GTip d coef m ζ
  else if r ∈ Finset.Icc 2 K then pk0GTip d coef r ζ
  else 0

/-- Analytic continuation of `h_{K, 0}` on `Metric.ball 0 1` (`spinnotes:K2`(1)–(2)). -/
noncomputable def pk0HTip (K d : ℕ) (coef : ℕ → ℕ → ℝ) (ζ : ℂ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 K, pk0TildeGTip K d coef r ζ * Complex.exp (-FStarTip ζ) ^ r

lemma zeta_add_one_ne_zero_of_norm_lt_one {ζ : ℂ} (hζ : ‖ζ‖ < 1) : ζ + 1 ≠ 0 := by
  intro h
  have h1 : ζ = -1 := eq_neg_of_add_eq_zero_left h
  rw [h1, norm_neg, norm_one] at hζ
  exact lt_irrefl 1 hζ

lemma g1Tip_differentiableOn : DifferentiableOn ℂ g1Tip (Metric.ball 0 1) := fun ζ hζ =>
  (((differentiableWithinAt_const _).mul (bCothTip_differentiableOn ζ hζ)).sub
    (differentiableWithinAt_const _)).mul (FStarTip_differentiableOn ζ hζ).cexp

lemma pk0GTip_differentiableOn (d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) :
    DifferentiableOn ℂ (pk0GTip d coef r) (Metric.ball 0 1) := by
  unfold pk0GTip
  split_ifs
  · exact g1Tip_differentiableOn
  · intro ζ hζ
    have hnorm : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hne : ζ + 1 ≠ 0 := zeta_add_one_ne_zero_of_norm_lt_one hnorm
    have hBC : DifferentiableWithinAt ℂ BC (Metric.ball 0 1) ζ := by
      unfold BC
      exact (DifferentiableAt.div ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id)
        ((differentiableAt_id.add_const (1 : ℂ)).pow 2) (pow_ne_zero 2 hne)).differentiableWithinAt
    have hτ : DifferentiableWithinAt ℂ tauC (Metric.ball 0 1) ζ :=
      (differentiableAt_tau hne).differentiableWithinAt
    have hz : DifferentiableWithinAt ℂ (fun z => 1 - Complex.exp (-FStarTip z)) (Metric.ball 0 1) ζ :=
      (differentiableWithinAt_const _).sub (FStarTip_differentiableOn ζ hζ).neg.cexp
    have hp : DifferentiableWithinAt ℂ (fun z => pk0Poly d coef r (tauC z)) (Metric.ball 0 1) ζ :=
      ((pk0Poly_differentiable d coef r) (tauC ζ)).comp_differentiableWithinAt ζ hτ
    exact ((hBC.pow 3).mul (hz.pow 2)).mul hp
  · exact differentiableOn_const 0

/-- **Analytic continuation on `|ζ| < 1`**: `pk0TildeGTip` and `pk0HTip` are holomorphic on
`Metric.ball 0 1` (`spinnotes:K2`(1)–(2)). -/
theorem pk0TildeGTip_differentiableOn (K d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) :
    DifferentiableOn ℂ (pk0TildeGTip K d coef r) (Metric.ball 0 1) := by
  unfold pk0TildeGTip
  split_ifs
  · intro ζ hζ
    have hsum : DifferentiableWithinAt ℂ
        (fun z => ∑ m ∈ Finset.Icc 2 K,
          (m : ℂ) * Complex.exp (-FStarTip z) ^ (m - 1) * pk0GTip d coef m z)
        (Metric.ball 0 1) ζ :=
      DifferentiableWithinAt.fun_sum fun m _ =>
        ((differentiableWithinAt_const _).mul ((FStarTip_differentiableOn ζ hζ).neg.cexp.pow (m - 1))).mul
          (pk0GTip_differentiableOn d coef m ζ hζ)
    exact (g1Tip_differentiableOn ζ hζ).sub hsum
  · exact pk0GTip_differentiableOn d coef r
  · exact differentiableOn_const 0

theorem pk0HTip_differentiableOn (K d : ℕ) (coef : ℕ → ℕ → ℝ) :
    DifferentiableOn ℂ (pk0HTip K d coef) (Metric.ball 0 1) := by
  unfold pk0HTip
  intro ζ hζ
  exact DifferentiableWithinAt.fun_sum fun r _ =>
    (pk0TildeGTip_differentiableOn K d coef r ζ hζ).mul
      ((FStarTip_differentiableOn ζ hζ).neg.cexp.pow r)

/-- Exact agreement of `pk0TildeGTip` and `pk0HTip` with `pk0TildeG` and `pk0H` on
`{0 ≤ Re ζ} ∩ Metric.ball 0 1`. -/
theorem pk0TildeGTip_eq_pk0TildeG (K d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ)
    {ζ : ℂ} (hζ : 0 ≤ ζ.re) (hnorm : ‖ζ‖ < 1) :
    pk0TildeGTip K d coef r ζ = pk0TildeG K d coef r ζ := by
  have hg1 : g1Tip ζ = g1Hat ζ := by
    unfold g1Tip g1Hat; rw [bCothTip_eq_bCothHat hζ hnorm, FStarTip_eq_FStarHat hζ hnorm]
  have hG : ∀ m, pk0GTip d coef m ζ = pk0G d coef m ζ := fun m => by
    unfold pk0GTip pk0G
    split_ifs
    · exact hg1
    · rw [FStarTip_eq_FStarHat hζ hnorm]
    · rfl
  unfold pk0TildeGTip pk0TildeG
  split_ifs
  · rw [hg1, FStarTip_eq_FStarHat hζ hnorm]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by rw [hG m]
  · exact hG r
  · rfl

theorem pk0HTip_eq_pk0H {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    {ζ : ℂ} (hζ : 0 ≤ ζ.re) (hnorm : ‖ζ‖ < 1) :
    pk0HTip K d coef ζ = pk0H K d coef ζ := by
  unfold pk0HTip pk0H
  rw [pk0P_eq_symbolP hK]
  unfold symbolP
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pk0TildeGTip_eq_pk0TildeG K d coef r hζ hnorm, FStarTip_eq_FStarHat hζ hnorm]

/-- Derivative at `0` of an even differentiable function vanishes. -/
lemma deriv_zero_of_even {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) (heven : ∀ ζ, f (-ζ) = f ζ) :
    deriv f 0 = 0 := by
  have hcomp : HasDerivAt (fun ζ => f (-ζ)) (deriv f 0 * (-1)) 0 := by
    have h1 : HasDerivAt f (deriv f 0) (-0) := by simpa using hf.hasDerivAt
    exact h1.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
  have heq : (fun ζ => f (-ζ)) = f := funext heven
  rw [heq] at hcomp
  have h2 : deriv f 0 * (-1) = deriv f 0 := hcomp.deriv.symm
  have h3 : -(deriv f 0) = deriv f 0 := by linear_combination h2
  have h4 : (2 : ℂ) * deriv f 0 = 0 := by linear_combination -h3
  exact (mul_eq_zero.mp h4).resolve_left two_ne_zero

/-- `G_1 * bCothTip 0 - 2 = 0` (`spinnotes:K2`(2)). -/
lemma G1_mul_bCothTip_zero_sub_two : (G1 : ℂ) * bCothTip 0 - 2 = 0 := by
  have hxi_ne : (xiStar : ℂ) ≠ 0 := by exact_mod_cast xiStar_pos.ne'
  have hsh : Real.sinh (π * xiStar) = 1 := by
    unfold xiStar; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
  have hch : Real.cosh (π * xiStar) = √2 := by
    have hsq : Real.cosh (π * xiStar) ^ 2 = (√2) ^ 2 := by
      rw [Real.cosh_sq, hsh, Real.sq_sqrt zero_le_two]; norm_num
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (Real.cosh_pos _).le, Real.sqrt_sq (Real.sqrt_nonneg 2)] at h1
  have hbc0 : bCothTip 0 = ((xiStar * √2 : ℝ) : ℂ) := by
    unfold bCothTip
    rw [bTip_zero, bCoth_of_ne_zero hxi_ne]
    unfold cothC
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, hch, hsh]
    push_cast; simp
  rw [hbc0]
  unfold G1
  push_cast
  field_simp [hxi_ne]
  rw [sqrt_two_sq_C]
  ring

/-- `g1Tip` vanishes to order `≥ 2` at `ζ = 0` (`g1Tip 0 = 0` and `deriv g1Tip 0 = 0`). -/
lemma g1Tip_vanish_order_two : g1Tip 0 = 0 ∧ deriv g1Tip 0 = 0 := by
  let φ : ℂ → ℂ := fun ζ => (G1 : ℂ) * bCothTip ζ - 2
  have hφ0 : φ 0 = 0 := G1_mul_bCothTip_zero_sub_two
  have hφ_diff : DifferentiableAt ℂ φ 0 :=
    ((differentiableAt_const _).mul
      (bCothTip_differentiableOn.differentiableAt (Metric.ball_mem_nhds 0 one_pos))).sub
      (differentiableAt_const _)
  have hφ_even : ∀ ζ, φ (-ζ) = φ ζ := fun ζ => by dsimp [φ]; rw [bCothTip_neg]
  have hφ_deriv : deriv φ 0 = 0 := deriv_zero_of_even hφ_diff hφ_even
  have he_diff : DifferentiableAt ℂ (fun ζ => Complex.exp (FStarTip ζ)) 0 :=
    (FStarTip_differentiableOn.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).cexp
  refine ⟨by unfold g1Tip; rw [G1_mul_bCothTip_zero_sub_two, zero_mul], ?_⟩
  have hprod : HasDerivAt g1Tip
      (deriv φ 0 * Complex.exp (FStarTip 0) + φ 0 * deriv (fun ζ => Complex.exp (FStarTip ζ)) 0) 0 :=
    hφ_diff.hasDerivAt.mul he_diff.hasDerivAt
  rw [hprod.deriv, hφ_deriv, hφ0, zero_mul, zero_mul, add_zero]

/-- `pk0GTip d coef r` vanishes to order `≥ 2` at `ζ = 0` for every `r` (`r = 1` via evenness of
`G_1 b coth(π b) - 2`; `r ≥ 2` via `BC(ζ)^3 = O(ζ^3)`). -/
lemma pk0GTip_vanish_order_two (d : ℕ) (coef : ℕ → ℕ → ℝ) (r : ℕ) :
    pk0GTip d coef r 0 = 0 ∧ deriv (pk0GTip d coef r) 0 = 0 := by
  unfold pk0GTip
  split_ifs
  · exact g1Tip_vanish_order_two
  · have hBC0 : BC 0 = 0 := by unfold BC; simp
    have hBC_diff : DifferentiableAt ℂ BC 0 := BC_differentiableAt (by simp)
    have hB3_0 : BC 0 ^ 3 = 0 := by rw [hBC0]; norm_num
    have hB3_deriv : HasDerivAt (fun ζ => BC ζ ^ 3) 0 0 := by
      have h1 := hBC_diff.hasDerivAt.fun_pow 3
      simpa [hBC0] using h1
    have hrest_diff : DifferentiableAt ℂ
        (fun ζ => (1 - Complex.exp (-FStarTip ζ)) ^ 2 * pk0Poly d coef r (tauC ζ)) 0 := by
      have hF := FStarTip_differentiableOn.differentiableAt (Metric.ball_mem_nhds 0 one_pos)
      have hτ := differentiableAt_tau (zeta_add_one_ne_zero_of_norm_lt_one (ζ := 0) (by norm_num))
      exact (((differentiableAt_const _).sub hF.neg.cexp).pow 2).mul
        (((pk0Poly_differentiable d coef r) (tauC 0)).comp 0 hτ)
    have hprod : HasDerivAt
        (fun ζ => BC ζ ^ 3 * (1 - Complex.exp (-FStarTip ζ)) ^ 2 * pk0Poly d coef r (tauC ζ))
        (0 * ((1 - Complex.exp (-FStarTip 0)) ^ 2 * pk0Poly d coef r (tauC 0)) +
          BC 0 ^ 3 * deriv (fun ζ => (1 - Complex.exp (-FStarTip ζ)) ^ 2 * pk0Poly d coef r (tauC ζ)) 0) 0 := by
      have heq : (fun ζ => BC ζ ^ 3 * (1 - Complex.exp (-FStarTip ζ)) ^ 2 * pk0Poly d coef r (tauC ζ)) =
          fun ζ => BC ζ ^ 3 * ((1 - Complex.exp (-FStarTip ζ)) ^ 2 * pk0Poly d coef r (tauC ζ)) := by
        ext ζ; ring
      rw [heq]
      exact hB3_deriv.mul hrest_diff.hasDerivAt
    refine ⟨by simp [hBC0], ?_⟩
    rw [hprod.deriv, hB3_0, zero_mul, zero_mul, add_zero]
  · exact ⟨rfl, deriv_const 0 0⟩

/-- Order-`≥ 2` vanishing helper: if `f` is holomorphic on `Metric.ball 0 1` with `f 0 = 0` and
`deriv f 0 = 0`, then on every closed subdisc `closedBall 0 r₀` (`0 < r₀ < 1`), `‖f ζ‖ ≤ C ‖ζ‖²`. -/
lemma norm_le_const_mul_sq_of_vanish_order_two {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0)
    {r₀ : ℝ} (hr₀ : r₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ ∈ Metric.closedBall (0 : ℂ) r₀, ‖f ζ‖ ≤ C * ‖ζ‖ ^ 2 := by
  let f₁ : ℂ → ℂ := dslope f 0
  have hf₁_diff : DifferentiableOn ℂ f₁ (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 one_pos)).mpr hf
  have hf₁_0 : f₁ 0 = 0 := by simp [f₁, dslope_same, hdf0]
  let f₂ : ℂ → ℂ := dslope f₁ 0
  have hf₂_diff : DifferentiableOn ℂ f₂ (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 one_pos)).mpr hf₁_diff
  have hsub : Metric.closedBall (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr₀
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn
    (hf₂_diff.continuousOn.mono hsub)
  refine ⟨max 1 C₀, lt_of_lt_of_le one_pos (le_max_left _ _), fun ζ hζ => ?_⟩
  have h1 : f ζ = ζ * f₁ ζ := by
    have := sub_smul_dslope f 0 ζ
    simpa [f₁, hf0] using this.symm
  have h2 : f₁ ζ = ζ * f₂ ζ := by
    have := sub_smul_dslope f₁ 0 ζ
    simpa [f₂, hf₁_0] using this.symm
  rw [h1, h2, ← mul_assoc, ← sq, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC₀ ζ hζ).trans (le_max_right _ _)) (sq_nonneg _)

/-- **Lemma K.2(2) — Tip vanishing to order `≥ 2` at `ζ = 0` (`spinnotes:K2`(2))**:
each `tilde g_{r, 0}` (`pk0TildeGTip`) and `h_{K, 0}` (`pk0HTip`) is holomorphic on `Metric.ball 0 1`,
agrees with `pk0TildeG` / `pk0H` on `{0 ≤ Re ζ} ∩ ball 0 1`, satisfies `f 0 = 0 ∧ deriv f 0 = 0`,
and obeys `‖f ζ‖ ≤ C * ‖ζ‖²` on every `closedBall 0 r₀` (`r₀ < 1`). -/
theorem pk0_tip_vanishing_order_two (K d : ℕ) (coef : ℕ → ℕ → ℝ) :
    (∀ r : ℕ, pk0TildeGTip K d coef r 0 = 0 ∧ deriv (pk0TildeGTip K d coef r) 0 = 0) ∧
    (pk0HTip K d coef 0 = 0 ∧ deriv (pk0HTip K d coef) 0 = 0) := by
  have htilde : ∀ r : ℕ, pk0TildeGTip K d coef r 0 = 0 ∧ deriv (pk0TildeGTip K d coef r) 0 = 0 := by
    intro r
    unfold pk0TildeGTip
    split_ifs
    · have hF_diff : DifferentiableAt ℂ FStarTip 0 :=
        FStarTip_differentiableOn.differentiableAt (Metric.ball_mem_nhds 0 one_pos)
      have hterm : ∀ m ∈ Finset.Icc 2 K,
          ((m : ℂ) * Complex.exp (-FStarTip 0) ^ (m - 1) * pk0GTip d coef m 0 = 0) ∧
          HasDerivAt (fun z => (m : ℂ) * Complex.exp (-FStarTip z) ^ (m - 1) * pk0GTip d coef m z) 0 0 := by
        intro m _
        obtain ⟨hm0, hmd0⟩ := pk0GTip_vanish_order_two d coef m
        have hm_diff : DifferentiableAt ℂ (pk0GTip d coef m) 0 :=
          (pk0GTip_differentiableOn d coef m).differentiableAt (Metric.ball_mem_nhds 0 one_pos)
        have hq_diff : DifferentiableAt ℂ (fun z => (m : ℂ) * Complex.exp (-FStarTip z) ^ (m - 1)) 0 :=
          (differentiableAt_const _).mul (hF_diff.neg.cexp.pow (m - 1))
        refine ⟨by rw [hm0, mul_zero], ?_⟩
        have hmul := hq_diff.hasDerivAt.fun_mul hm_diff.hasDerivAt
        simpa [hm0, hmd0] using hmul
      have hsum0 : (∑ m ∈ Finset.Icc 2 K,
          (m : ℂ) * Complex.exp (-FStarTip 0) ^ (m - 1) * pk0GTip d coef m 0) = 0 :=
        Finset.sum_eq_zero fun m hm => (hterm m hm).1
      have hsum_d : HasDerivAt (fun z => ∑ m ∈ Finset.Icc 2 K,
          (m : ℂ) * Complex.exp (-FStarTip z) ^ (m - 1) * pk0GTip d coef m z) 0 0 := by
        simpa using HasDerivAt.fun_sum (u := Finset.Icc 2 K) fun m hm => (hterm m hm).2
      have hg1_diff : DifferentiableAt ℂ g1Tip 0 :=
        g1Tip_differentiableOn.differentiableAt (Metric.ball_mem_nhds 0 one_pos)
      have hg1_d : HasDerivAt g1Tip 0 0 := by
        simpa [g1Tip_vanish_order_two.2] using hg1_diff.hasDerivAt
      refine ⟨by rw [g1Tip_vanish_order_two.1, hsum0, sub_zero], ?_⟩
      simpa using (hg1_d.fun_sub hsum_d).deriv
    · exact pk0GTip_vanish_order_two d coef r
    · exact ⟨rfl, deriv_const 0 0⟩
  refine ⟨htilde, ?_⟩
  have hF_diff : DifferentiableAt ℂ FStarTip 0 :=
    FStarTip_differentiableOn.differentiableAt (Metric.ball_mem_nhds 0 one_pos)
  have hterm : ∀ r ∈ Finset.Icc 1 K,
      (pk0TildeGTip K d coef r 0 * Complex.exp (-FStarTip 0) ^ r = 0) ∧
      HasDerivAt (fun z => pk0TildeGTip K d coef r z * Complex.exp (-FStarTip z) ^ r) 0 0 := by
    intro r _
    obtain ⟨hr0, hrd0⟩ := htilde r
    have hr_diff : DifferentiableAt ℂ (pk0TildeGTip K d coef r) 0 :=
      (pk0TildeGTip_differentiableOn K d coef r).differentiableAt (Metric.ball_mem_nhds 0 one_pos)
    have hq_diff : DifferentiableAt ℂ (fun z => Complex.exp (-FStarTip z) ^ r) 0 :=
      hF_diff.neg.cexp.pow r
    refine ⟨by rw [hr0, zero_mul], ?_⟩
    simpa [hr0, hrd0] using hr_diff.hasDerivAt.fun_mul hq_diff.hasDerivAt
  refine ⟨Finset.sum_eq_zero fun r hr => (hterm r hr).1, ?_⟩
  have hsum_d : HasDerivAt (pk0HTip K d coef) 0 0 := by
    unfold pk0HTip
    simpa using HasDerivAt.fun_sum (u := Finset.Icc 1 K) fun r hr => (hterm r hr).2
  exact hsum_d.deriv

/-- **Lemma K.2(2) — Quantitative `O(‖ζ‖²)` tip bounds, inversion cost at `|q| = 3 / 2`, and
reinstatement cost for `h` (`spinnotes:K2`(2))**:
for any `0 < r₀ < 1`, there is `C > 0` such that for every `ζ` with `0 ≤ ζ.re` and `‖ζ‖ ≤ r₀`,
and every `a ≥ 0`, `Δ ≥ 0`, `n : ℕ`:
1. `pk0W K d coef ζ ≤ C * ‖ζ‖²` (each `‖tilde g_{r, 0}(ζ)‖ = O(‖ζ‖²)`),
2. **Reinstatement cost:** `‖(Δ : ℂ) * pk0H K d coef ζ‖ ≤ C * Δ * ‖ζ‖²`,
3. **Inversion cost at `|q| = 3 / 2`:**
   `‖multCoeff (-(a * Δ)) (pk0P K d coef ζ) n‖ ≤ (2 / 3) ^ n * exp(a * Δ * ((3 / 2)^K * C) * ‖ζ‖²)`. -/
theorem pk0_tip_inversion_and_reinstatement_cost {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    {r₀ : ℝ} (hr₀ : r₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ζ : ℂ}, 0 ≤ ζ.re → ‖ζ‖ ≤ r₀ →
      pk0W K d coef ζ ≤ C * ‖ζ‖ ^ 2 ∧
      (∀ {Δ : ℝ}, 0 ≤ Δ → ‖(Δ : ℂ) * pk0H K d coef ζ‖ ≤ C * Δ * ‖ζ‖ ^ 2) ∧
      (∀ {a Δ : ℝ}, 0 ≤ a → 0 ≤ Δ → ∀ n : ℕ,
        ‖multCoeff (-(a * Δ)) (pk0P K d coef ζ) n‖ ≤
          (2 / 3 : ℝ) ^ n * Real.exp (a * Δ * ((3 / 2 : ℝ) ^ K * C) * ‖ζ‖ ^ 2)) := by
  have hvan := pk0_tip_vanishing_order_two K d coef
  have hper : ∀ r : ℕ, ∃ C_r : ℝ, 0 < C_r ∧ ∀ ζ ∈ Metric.closedBall (0 : ℂ) r₀,
      ‖pk0TildeGTip K d coef r ζ‖ ≤ C_r * ‖ζ‖ ^ 2 := fun r =>
    norm_le_const_mul_sq_of_vanish_order_two (pk0TildeGTip_differentiableOn K d coef r)
      (hvan.1 r).1 (hvan.1 r).2 hr₀
  choose C_r hCr_pos hCr using hper
  set C : ℝ := ∑ r ∈ Finset.Icc 1 K, C_r r
  have hC_pos : 0 < C := by
    have h1 : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
    exact lt_of_lt_of_le (hCr_pos 1)
      (Finset.single_le_sum (fun r _ => (hCr_pos r).le) h1)
  refine ⟨C, hC_pos, fun {ζ} hζ hnorm => ?_⟩
  have hball : ζ ∈ Metric.closedBall (0 : ℂ) r₀ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
  have hlt1 : ‖ζ‖ < 1 := lt_of_le_of_lt hnorm hr₀
  have hW_le : pk0W K d coef ζ ≤ C * ‖ζ‖ ^ 2 := by
    unfold pk0W
    calc ∑ r ∈ Finset.Icc 1 K, ‖pk0TildeG K d coef r ζ‖
        = ∑ r ∈ Finset.Icc 1 K, ‖pk0TildeGTip K d coef r ζ‖ :=
          Finset.sum_congr rfl fun r _ => by rw [pk0TildeGTip_eq_pk0TildeG K d coef r hζ hlt1]
      _ ≤ ∑ r ∈ Finset.Icc 1 K, C_r r * ‖ζ‖ ^ 2 :=
          Finset.sum_le_sum fun r _ => hCr r ζ hball
      _ = C * ‖ζ‖ ^ 2 := by rw [← Finset.sum_mul]
  refine ⟨hW_le, fun {Δ} hΔ => ?_, fun {a Δ} ha hΔ n => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ]
    calc Δ * ‖pk0H K d coef ζ‖ ≤ Δ * pk0W K d coef ζ :=
          mul_le_mul_of_nonneg_left (norm_pk0H_le_pk0W hK d coef hζ) hΔ
      _ ≤ Δ * (C * ‖ζ‖ ^ 2) := mul_le_mul_of_nonneg_left hW_le hΔ
      _ = C * Δ * ‖ζ‖ ^ 2 := by ring
  · have heq : pk0P K d coef ζ = symbolP K (fun r => pk0TildeG K d coef r ζ) :=
      funext (pk0P_eq_symbolP hK d coef ζ)
    rw [heq]
    have hC_inv := multCoeffInv_cauchy_poly (a := a * Δ) (mul_nonneg ha hΔ) K
      (fun r => pk0TildeG K d coef r ζ) (ρ := 3 / 2) (by norm_num) n
    have hinv32 : ((3 / 2 : ℝ)⁻¹) = 2 / 3 := by norm_num
    rw [hinv32] at hC_inv
    refine hC_inv.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsum_le : ∑ r ∈ Finset.Icc 1 K, ‖pk0TildeG K d coef r ζ‖ * (3 / 2 : ℝ) ^ r ≤
        (3 / 2 : ℝ) ^ K * C * ‖ζ‖ ^ 2 := by
      calc ∑ r ∈ Finset.Icc 1 K, ‖pk0TildeG K d coef r ζ‖ * (3 / 2 : ℝ) ^ r
          ≤ ∑ r ∈ Finset.Icc 1 K, ‖pk0TildeG K d coef r ζ‖ * (3 / 2 : ℝ) ^ K := by
            refine Finset.sum_le_sum fun r hr =>
              mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hr).2) (norm_nonneg _)
        _ = (3 / 2 : ℝ) ^ K * pk0W K d coef ζ := by rw [← Finset.sum_mul, mul_comm]; rfl
        _ ≤ (3 / 2 : ℝ) ^ K * (C * ‖ζ‖ ^ 2) := mul_le_mul_of_nonneg_left hW_le (by positivity)
        _ = (3 / 2 : ℝ) ^ K * C * ‖ζ‖ ^ 2 := by ring
    calc a * Δ * ∑ r ∈ Finset.Icc 1 K, ‖pk0TildeG K d coef r ζ‖ * (3 / 2 : ℝ) ^ r
        ≤ a * Δ * ((3 / 2 : ℝ) ^ K * C * ‖ζ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg ha hΔ)
      _ = a * Δ * ((3 / 2 : ℝ) ^ K * C) * ‖ζ‖ ^ 2 := by ring

/-! ### Section 6: Dependency checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.pk0P_eq_symbolP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.pk0P_eq_symbolP

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.pk0TildeG_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.pk0TildeG_differentiableOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.pk0H_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.pk0H_differentiableOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.pk0W_zetaB_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.pk0W_zetaB_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_pk0G_zetaB_cap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_pk0G_zetaB_cap_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.pk0MultSlice_damped_poissonJensen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.pk0MultSlice_damped_poissonJensen

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.pk0Edge_eqK14_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.pk0Edge_eqK14_paper

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p40Fam_eqK14_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.p40Fam_eqK14_majorant

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.pk0MultSlice_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.pk0MultSlice_inversion

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.pk0_eqK15_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.pk0_eqK15_of_cauchy

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p40Fam_eqK15_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.p40Fam_eqK15_of_cauchy

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.pk0_tip_vanishing_order_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.pk0_tip_vanishing_order_two

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.pk0_tip_inversion_and_reinstatement_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.pk0_tip_inversion_and_reinstatement_cost

end FormalResearch.ModularBootstrap.Spin.SpinZ
