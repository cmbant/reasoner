module

public import FormalResearch.ModularBootstrap.Upper.FiniteReal.Design
public import FormalResearch.ModularBootstrap.TwoLevel.IdealApproxWindow

/-!
# General `m`-zero ideal windows and locally uniform approximation (`upper_transfer.tex`, `ut:ideal` (a))

Source: `CFT/modular_bootstrap/paper/upper_transfer.tex`, Lemma "ideal windows" (`ut:ideal`, lines 507--526).

For any `m ≥ 1`:
* `MIdealDatum m`: ordered real zeros `p_1 > ... > p_m =: q` with `q < 0`, cutoff `K ≥ m`, and centres
  `b_k < 0` (`m < k ≤ K`; `b_k = a_k` and coincident centres allowed);
* `familyFm m`: the family `ℱ_m` of Airy windows `W(u)` from `FiniteRealDesign m (m - 1) n` with
  `p_1 > ... > p_m = q < 0`, on-band pair sites `u_k < 0`, and positive widths `ε_k > 0`;
* `MIdealDatum.H_C`, `MIdealDatum.H`: the entire ideal window
  `H(u) = (-1)^m Ai(u)^2 (∏_{i=1}^m (u - p_i) / ∏_{i=1}^m (u - a_i)^2) ∏_{m < k ≤ K} ((u - b_k)/(u - a_k))^2`
  in `𝒢_{-m - 1/2}` (`H_C_differentiable`, `H_C_bound`, `H_integrable`);
* `MIdealDatum.approxDesign δ j`: explicit sequence in `ℱ_m` (`approxDesign_mem_familyFm`), nonnegative on
  `(-∞, q]` (`approxDesign_nonneg_of_le`);
* `approxDesign_tendstoUniformlyOn` and `approxDesign_tendstoLocallyUniformly`: uniform convergence on every
  compact set (via `airyH N₀` factorisation and uniform tail estimates, avoiding the maximum principle),
  plus `H_nonneg_of_le` (`u ≤ δ.q → 0 ≤ δ.H u`).

All results are proved unconditionally.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.Upper.FiniteReal

open FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Window
open FormalResearch.ModularBootstrap.TwoLevel
open FormalResearch.ModularBootstrap.TwoLevel.IdealApprox
open FormalResearch.ModularBootstrap.TwoLevel.NegativeVacuum
open FiniteRealDesign

/-! ### 1. General `m`-zero family `ℱ_m` and ideal datum (`ut:ideal`) -/

/-- The family `ℱ_m` (`ut:Fm`) of Airy windows of admissible `(m, m - 1)` finite-real-factor designs with
ordered real zeros `p_1 > ... > p_m =: q < 0`, on-band pair sites `u_k < 0`, and positive pair widths `ε_k > 0`. -/
def familyFm (m : ℕ) : Set (ℝ → ℝ) :=
  {W : ℝ → ℝ | ∃ (hm : 1 ≤ m) (p : Fin m → ℝ), StrictAnti p ∧ p ⟨m - 1, by omega⟩ < 0 ∧
    ∃ (n : ℕ) (d : FiniteRealDesign m (m - 1) n),
      (∀ j : Fin (m - 1), d.p j = p ⟨j.1, by omega⟩) ∧
      d.q = p ⟨m - 1, by omega⟩ ∧
      (∀ i : Fin n, d.s i < 0) ∧ (∀ i : Fin n, 0 < d.e i) ∧
      W = d.Wr}

/-- Data of an ideal window at general `m ≥ 1` (`ut:ideal` (a)):
real zeros `p_1 > ... > p_m =: q < 0`, cutoff `K ≥ m`, and centres `b_k < 0` (`m < k ≤ K`, `b_k = a_k` allowed). -/
structure MIdealDatum (m : ℕ) where
  hm : 1 ≤ m
  p : Fin m → ℝ
  hp : StrictAnti p
  hq : p ⟨m - 1, by omega⟩ < 0
  K : ℕ
  hK : m ≤ K
  b : ℕ → ℝ
  hb : ∀ k : ℕ, m < k → k ≤ K → b k < 0

namespace MIdealDatum

variable {m : ℕ}

/-- The terminal real zero `q = p_m < 0`. -/
def q (δ : MIdealDatum m) : ℝ := δ.p ⟨m - 1, by have := δ.hm; omega⟩

/-- The `m - 1` extra real zeros `p_1 > ... > p_{m-1} > q`. -/
def pTop (δ : MIdealDatum m) : Fin (m - 1) → ℝ := fun j => δ.p ⟨j.1, by have := δ.hm; omega⟩

lemma q_lt_pTop (δ : MIdealDatum m) (j : Fin (m - 1)) : δ.q < δ.pTop j := by
  have hm := δ.hm
  exact δ.hp (show (⟨j.1, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ from Fin.mk_lt_mk.mpr j.2)

/-- Limit sites `S_∞(k)`: `b_k` for `m < k ≤ K`, Airy zeros `a_k` for `k > K`. -/
noncomputable def idealLimM (m : ℕ) (b : ℕ → ℝ) (K k : ℕ) : ℝ :=
  if m < k then (if k ≤ K then b k else airyZero k) else uWKB k

/-- Approximating sites `S_j(k)` with `n` modified pairs (`m < k ≤ m + n`). -/
noncomputable def idealSiteM (m : ℕ) (b : ℕ → ℝ) (K n k : ℕ) : ℝ :=
  if m < k ∧ k ≤ m + n then (if k ≤ K then b k else airyZero k) else uWKB k

/-- Approximating half-widths `W_j(k)` with `n` modified pairs and parameter `η`. -/
noncomputable def idealWidthM (m n : ℕ) (η : ℝ) (k : ℕ) : ℝ :=
  (if m < k ∧ k ≤ m + n then η else 1 / 4) * gapWKB k

/-- Sign identity `-(u - q) ∏_{j < m - 1} (p_j - u) = (-1)^m ∏_{i < m} (u - p_i)`. -/
lemma prod_zeros_eq (δ : MIdealDatum m) (u : ℂ) :
    (∏ j : Fin (m - 1), ((δ.pTop j : ℂ) - u)) * (-(u - (δ.q : ℂ))) =
      (-1 : ℂ) ^ m * ∏ i : Fin m, (u - (δ.p i : ℂ)) := by
  have hm := δ.hm
  have h1 : ∏ j : Fin (m - 1), ((δ.pTop j : ℂ) - u) =
      (-1 : ℂ) ^ (m - 1) * ∏ j : Fin (m - 1), (u - (δ.pTop j : ℂ)) := by
    calc ∏ j : Fin (m - 1), ((δ.pTop j : ℂ) - u)
        = ∏ j : Fin (m - 1), ((-1 : ℂ) * (u - (δ.pTop j : ℂ))) :=
          Finset.prod_congr rfl fun j _ => by ring
      _ = (∏ _ : Fin (m - 1), (-1 : ℂ)) * ∏ j : Fin (m - 1), (u - (δ.pTop j : ℂ)) :=
          Finset.prod_mul_distrib
      _ = (-1 : ℂ) ^ (m - 1) * ∏ j : Fin (m - 1), (u - (δ.pTop j : ℂ)) := by simp
  have hsplit : ∏ i : Fin m, (u - (δ.p i : ℂ)) =
      (∏ j : Fin (m - 1), (u - (δ.pTop j : ℂ))) * (u - (δ.q : ℂ)) := by
    have heq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    cases m with
    | zero => omega
    | succ m' =>
      rw [Fin.prod_univ_castSucc]
      rfl
  rw [h1, hsplit]
  have hpow : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  rw [hpow]; ring

/-- Complex ideal window `H_C(u)` (`ut:ideal` (a)), entire on `ℂ`. -/
noncomputable def H_C (δ : MIdealDatum m) (u : ℂ) : ℂ :=
  (∏ j : Fin (m - 1), ((δ.pTop j : ℂ) - u)) *
    airyWindowProd m δ.q (idealLimM m δ.b δ.K) (fun _ => 0) u

/-- Real ideal window `H(u) = Re H_C(u)`. -/
noncomputable def H (δ : MIdealDatum m) (u : ℝ) : ℝ := (δ.H_C (u : ℂ)).re

lemma tailHyp_idealLimM (δ : MIdealDatum m) :
    AiryProdTailHypothesis m (idealLimM m δ.b δ.K) (fun _ => 0) := by
  obtain ⟨A₀, hA₀, hb⟩ := uniform_wkb_bound
  refine tailHyp_of_bound (M := δ.K) (C := A₀) hA₀ fun k hk => ?_
  have hk1 : 1 ≤ k := by have := δ.hm; have := δ.hK; omega
  have hkm : m < k := by have := δ.hK; omega
  have hkK : ¬(k ≤ δ.K) := by omega
  unfold idealLimM
  simp only [hkm, ↓reduceIte, hkK, abs_zero]
  exact ⟨(hb k hk1).1, by positivity⟩

/-- Explicit paper formula for `H_C(u)` off the Airy zeros (`ut:ideal` (a)). -/
theorem H_C_eq_of_ne (δ : MIdealDatum m) {u : ℂ} (hu : ∀ k : ℕ, 1 ≤ k → u ≠ (airyZero k : ℂ)) :
    δ.H_C u = (-1 : ℂ) ^ m * airyAiC u ^ 2 *
      ((∏ i : Fin m, (u - (δ.p i : ℂ))) / (∏ k ∈ Finset.Icc 1 m, (u - (airyZero k : ℂ)) ^ 2)) *
      ∏ k ∈ Finset.Ioc m δ.K, ((u - (δ.b k : ℂ)) / (u - (airyZero k : ℂ))) ^ 2 := by
  have hm := δ.hm
  have hK := δ.hK
  have htail : airyProdTail m (idealLimM m δ.b δ.K) (fun _ => 0) u =
      ∏ k ∈ Finset.Ioc m δ.K, ((u - (δ.b k : ℂ)) / (u - (airyZero k : ℂ))) ^ 2 := by
    have hfin : ∀ n : ℕ, δ.K - m ≤ n →
        airyProdFactor (idealLimM m δ.b δ.K) (fun _ => 0) (m + 1 + n) u = 1 := fun n hn => by
      unfold airyProdFactor idealLimM
      have h1 : m < m + 1 + n := by omega
      have h2 : ¬(m + 1 + n ≤ δ.K) := by omega
      simp only [h1, ↓reduceIte, h2, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      exact div_self (pow_ne_zero 2 (sub_ne_zero.mpr (hu _ (by omega))))
    have hp : HasProd (fun n : ℕ => airyProdFactor (idealLimM m δ.b δ.K) (fun _ => 0) (m + 1 + n) u)
        (∏ n ∈ Finset.range (δ.K - m), airyProdFactor (idealLimM m δ.b δ.K) (fun _ => 0) (m + 1 + n) u) :=
      hasProd_prod_of_ne_finset_one fun n hn => hfin n (by simpa [Finset.mem_range] using hn)
    unfold airyProdTail
    rw [hp.tprod_eq]
    have hIoc : Finset.Ioc m δ.K = Finset.Ico (m + 1) (δ.K + 1) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hIoc, Finset.prod_Ico_eq_prod_range, show δ.K + 1 - (m + 1) = δ.K - m by omega]
    refine Finset.prod_congr rfl fun n hn => ?_
    have hn' := Finset.mem_range.mp hn
    unfold airyProdFactor idealLimM
    have h1 : m < m + 1 + n := by omega
    have h2 : m + 1 + n ≤ δ.K := by omega
    simp only [h1, h2, ↓reduceIte, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    rw [div_pow]
  unfold H_C
  rw [airyWindowProd_eq_of_ne m δ.q (idealLimM m δ.b δ.K) (fun _ => 0) hu, htail]
  have hz := δ.prod_zeros_eq u
  have hden : (∏ k ∈ Finset.Icc 1 m, (u - (airyZero k : ℂ)) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => pow_ne_zero 2 (sub_ne_zero.mpr (hu k (Finset.mem_Icc.mp hk).1))
  calc (∏ j : Fin (m - 1), ((δ.pTop j : ℂ) - u)) *
          (-airyAiC u ^ 2 * (u - (δ.q : ℂ)) /
            (∏ k ∈ Finset.Icc 1 m, (u - (airyZero k : ℂ)) ^ 2) *
            ∏ k ∈ Finset.Ioc m δ.K, ((u - (δ.b k : ℂ)) / (u - (airyZero k : ℂ))) ^ 2)
      = airyAiC u ^ 2 * ((∏ j : Fin (m - 1), ((δ.pTop j : ℂ) - u)) * (-(u - (δ.q : ℂ)))) /
          (∏ k ∈ Finset.Icc 1 m, (u - (airyZero k : ℂ)) ^ 2) *
          ∏ k ∈ Finset.Ioc m δ.K, ((u - (δ.b k : ℂ)) / (u - (airyZero k : ℂ))) ^ 2 := by ring
    _ = airyAiC u ^ 2 * ((-1 : ℂ) ^ m * ∏ i : Fin m, (u - (δ.p i : ℂ))) /
          (∏ k ∈ Finset.Icc 1 m, (u - (airyZero k : ℂ)) ^ 2) *
          ∏ k ∈ Finset.Ioc m δ.K, ((u - (δ.b k : ℂ)) / (u - (airyZero k : ℂ))) ^ 2 := by rw [hz]
    _ = _ := by ring

/-- `H_C` is entire on `ℂ`. -/
theorem H_C_differentiable (δ : MIdealDatum m) : Differentiable ℂ δ.H_C := by
  unfold H_C
  have h1 : Differentiable ℂ (fun u : ℂ => ∏ j : Fin (m - 1), ((δ.pTop j : ℂ) - u)) := by fun_prop
  exact h1.mul (airyWindowProd_differentiable m δ.hm δ.q _ _ δ.tailHyp_idealLimM)

/-- **`H ∈ 𝒢_{-m - 1/2}`** (`ut:ideal` (a)): `‖H_C u‖ ≤ C (1 + ‖u‖)^{-(m + 1/2)} airyEnv u` for all `u ∈ ℂ`. -/
theorem H_C_bound (δ : MIdealDatum m) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ, ‖δ.H_C u‖ ≤ C * (1 + ‖u‖) ^ (-((m : ℝ) + 1 / 2)) * airyEnv u := by
  obtain ⟨C₀, hC₀, hb⟩ := airyWindowProd_bound m δ.hm δ.q (idealLimM m δ.b δ.K) (fun _ => 0) δ.tailHyp_idealLimM
  set P : ℝ := ∏ j : Fin (m - 1), max 1 |δ.pTop j| with hPdef
  have hPpos : 0 < P := Finset.prod_pos fun j _ => lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨P * C₀, mul_pos hPpos hC₀, fun u => ?_⟩
  have h1u : 0 < 1 + ‖u‖ := by positivity
  have hprod : ‖∏ j : Fin (m - 1), ((δ.pTop j : ℂ) - u)‖ ≤ P * (1 + ‖u‖) ^ (m - 1) := by
    rw [norm_prod]
    calc ∏ j : Fin (m - 1), ‖(δ.pTop j : ℂ) - u‖
        ≤ ∏ j : Fin (m - 1), (max 1 |δ.pTop j| * (1 + ‖u‖)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
          have h1 : ‖(δ.pTop j : ℂ) - u‖ ≤ |δ.pTop j| + ‖u‖ := by
            calc ‖(δ.pTop j : ℂ) - u‖ ≤ ‖(δ.pTop j : ℂ)‖ + ‖u‖ := norm_sub_le _ _
              _ = |δ.pTop j| + ‖u‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
          have hm1 : 1 ≤ max 1 |δ.pTop j| := le_max_left _ _
          have hm2 : |δ.pTop j| ≤ max 1 |δ.pTop j| := le_max_right _ _
          nlinarith only [h1, hm1, hm2, norm_nonneg u]
      _ = P * (1 + ‖u‖) ^ (m - 1) := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hexp : (1 + ‖u‖) ^ (m - 1) * (1 + ‖u‖) ^ (-(2 * (m : ℝ) - 1 / 2)) =
      (1 + ‖u‖) ^ (-((m : ℝ) + 1 / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h1u]
    congr 1
    rw [Nat.cast_sub δ.hm, Nat.cast_one]
    ring
  unfold H_C
  rw [norm_mul]
  calc ‖∏ j : Fin (m - 1), ((δ.pTop j : ℂ) - u)‖ * ‖airyWindowProd m δ.q (idealLimM m δ.b δ.K) (fun _ => 0) u‖
      ≤ (P * (1 + ‖u‖) ^ (m - 1)) * (C₀ * (1 + ‖u‖) ^ (-(2 * (m : ℝ) - 1 / 2)) * airyEnv u) :=
        mul_le_mul hprod (hb u) (norm_nonneg _) (by positivity)
    _ = P * C₀ * ((1 + ‖u‖) ^ (m - 1) * (1 + ‖u‖) ^ (-(2 * (m : ℝ) - 1 / 2))) * airyEnv u := by ring
    _ = P * C₀ * (1 + ‖u‖) ^ (-((m : ℝ) + 1 / 2)) * airyEnv u := by rw [hexp]

lemma H_C_integrable (δ : MIdealDatum m) : Integrable (fun u : ℝ => δ.H_C (u : ℂ)) := by
  obtain ⟨C, hC, hb⟩ := δ.H_C_bound
  have h1m : (1 : ℝ) ≤ m := by exact_mod_cast δ.hm
  exact airy_integrable_real δ.H_C_differentiable hC.le (by linarith only [h1m]) hb

lemma H_integrable (δ : MIdealDatum m) : Integrable δ.H := δ.H_C_integrable.re

lemma H_continuous (δ : MIdealDatum m) : Continuous δ.H :=
  Complex.continuous_re.comp (δ.H_C_differentiable.continuous.comp Complex.continuous_ofReal)

/-! ### 2. Explicit approximating designs `approxDesign δ j ∈ ℱ_m` -/

/-- Width parameter `η_j = 1 / (j + 4) ∈ (0, 1/4]`. -/
noncomputable def etaSeq (j : ℕ) : ℝ := 1 / ((j : ℝ) + 4)

lemma etaSeq_pos (j : ℕ) : 0 < etaSeq j := by unfold etaSeq; positivity

lemma etaSeq_le_quarter (j : ℕ) : etaSeq j ≤ 1 / 4 := by
  unfold etaSeq
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hj])

lemma tendsto_etaSeq : Tendsto etaSeq atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => ((j : ℝ) + 4)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact h1.congr fun j => by unfold etaSeq; rw [one_div]

/-- The `j`-th approximating design of `δ` (`n_j = K - m + 1 + j`, `η_j = 1 / (j + 4)`). -/
noncomputable def approxDesign (δ : MIdealDatum m) (j : ℕ) :
    FiniteRealDesign m (m - 1) (δ.K - m + 1 + j) where
  p := δ.pTop
  q := δ.q
  s := fun i => if m + 1 + (i : ℕ) ≤ δ.K then δ.b (m + 1 + (i : ℕ)) else airyZero (m + 1 + (i : ℕ))
  e := fun i => etaSeq j * gapWKB (m + 1 + (i : ℕ))

lemma approxDesign_site (δ : MIdealDatum m) (j : ℕ) :
    (δ.approxDesign j).site = idealSiteM m δ.b δ.K (δ.K - m + 1 + j) := by
  funext k
  unfold FiniteRealDesign.site idealSiteM approxDesign
  by_cases h : m + 1 ≤ k ∧ k ≤ m + (δ.K - m + 1 + j)
  · have h' : m < k ∧ k ≤ m + (δ.K - m + 1 + j) := ⟨by omega, h.2⟩
    have hk : m + 1 + (k - (m + 1)) = k := by omega
    simp [h, h', hk]
  · have h' : ¬(m < k ∧ k ≤ m + (δ.K - m + 1 + j)) := by omega
    simp [h']

lemma approxDesign_width (δ : MIdealDatum m) (j : ℕ) :
    (δ.approxDesign j).width = idealWidthM m (δ.K - m + 1 + j) (etaSeq j) := by
  funext k
  unfold FiniteRealDesign.width idealWidthM approxDesign
  by_cases h : m + 1 ≤ k ∧ k ≤ m + (δ.K - m + 1 + j)
  · have h' : m < k ∧ k ≤ m + (δ.K - m + 1 + j) := ⟨by omega, h.2⟩
    have hk : m + 1 + (k - (m + 1)) = k := by omega
    simp [h, h', hk]
  · have h' : ¬(m < k ∧ k ≤ m + (δ.K - m + 1 + j)) := by omega
    simp [h']

lemma approxDesign_adm (δ : MIdealDatum m) (j : ℕ) : (δ.approxDesign j).Adm :=
  ⟨fun r => δ.q_lt_pTop r, fun i => mul_pos (etaSeq_pos j) (gapWKB_pos (by omega))⟩

lemma approxDesign_mem_familyFm (δ : MIdealDatum m) (j : ℕ) :
    (δ.approxDesign j).Wr ∈ familyFm m := by
  refine ⟨δ.hm, δ.p, δ.hp, δ.hq, δ.K - m + 1 + j, δ.approxDesign j,
    fun _ => rfl, rfl, fun i => ?_, fun i => mul_pos (etaSeq_pos j) (gapWKB_pos (by omega)), rfl⟩
  show (if m + 1 + (i : ℕ) ≤ δ.K then δ.b (m + 1 + (i : ℕ)) else airyZero (m + 1 + (i : ℕ))) < 0
  split_ifs with h
  · exact δ.hb _ (by omega) h
  · exact airyZero_neg _

lemma approxDesign_nonneg_of_le (δ : MIdealDatum m) (j : ℕ) {u : ℝ} (hu : u ≤ δ.q) :
    0 ≤ (δ.approxDesign j).Wr u :=
  (δ.approxDesign j).Wr_nonneg_of_le (δ.approxDesign_adm j) hu

lemma unifTail_approxDesign (δ : MIdealDatum m) :
    UnifTail (fun j => idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
      (fun j => idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) := by
  obtain ⟨A₀, hA₀, hb⟩ := uniform_wkb_bound
  set SB : ℝ := ∑ k ∈ Finset.Ioc m δ.K, |δ.b k - airyZero k| * (k : ℝ) ^ (4 / 3 : ℝ) with hSB
  have hSB0 : 0 ≤ SB := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨A₀ + SB, by positivity, fun j k hk1 => ⟨?_, ?_⟩⟩
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    unfold idealSiteM
    by_cases h : m < k ∧ k ≤ m + (δ.K - m + 1 + j)
    · by_cases hkK : k ≤ δ.K
      · simp only [h, and_self, ↓reduceIte, hkK]
        have hle : |δ.b k - airyZero k| * (k : ℝ) ^ (4 / 3 : ℝ) ≤ SB :=
          Finset.single_le_sum (f := fun k => |δ.b k - airyZero k| * (k : ℝ) ^ (4 / 3 : ℝ))
            (fun _ _ => by positivity) (Finset.mem_Ioc.mpr ⟨h.1, hkK⟩)
        have e : (k : ℝ) ^ (4 / 3 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ)) = 1 := by
          rw [← Real.rpow_add hk0]; simp
        calc |δ.b k - airyZero k|
            = (|δ.b k - airyZero k| * (k : ℝ) ^ (4 / 3 : ℝ)) * (k : ℝ) ^ (-(4 / 3 : ℝ)) := by
              rw [mul_assoc, e, mul_one]
          _ ≤ SB * (k : ℝ) ^ (-(4 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hle (by positivity)
          _ ≤ (A₀ + SB) * (k : ℝ) ^ (-(4 / 3 : ℝ)) := by gcongr; linarith only [hA₀]
      · simp only [h, and_self, ↓reduceIte, hkK, sub_self, abs_zero]; positivity
    · simp only [h, ↓reduceIte]; rw [abs_sub_comm]
      exact (hb k hk1).1.trans (by gcongr; linarith only [hSB0])
  · unfold idealWidthM
    have hg := (gapWKB_pos hk1).le
    rw [abs_mul, abs_of_nonneg hg]
    have hη : |(if m < k ∧ k ≤ m + (δ.K - m + 1 + j) then etaSeq j else (1 / 4 : ℝ))| ≤ 1 := by
      split_ifs
      · rw [abs_of_pos (etaSeq_pos j)]; linarith only [etaSeq_le_quarter j]
      · norm_num
    calc _ ≤ 1 * gapWKB k := mul_le_mul_of_nonneg_right hη hg
      _ ≤ A₀ * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by linarith only [(hb k hk1).2]
      _ ≤ (A₀ + SB) * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by gcongr; linarith only [hSB0]

/-! ### 3. General `m` `airyH` factorisation and locally uniform convergence (`ut:ideal` (a)) -/

/-- General `m` finite polynomial factor `∏_{m < k ≤ N} ((u - S_k)² + W_k²)`. -/
noncomputable def finQM (m : ℕ) (S W : ℕ → ℝ) (N : ℕ) (u : ℂ) : ℂ :=
  ∏ k ∈ Finset.Ioc m N, ((u - (S k : ℂ)) ^ 2 + (W k : ℂ) ^ 2)

lemma windowD_split_m {m N : ℕ} (hmN : m ≤ N) (u : ℂ) :
    windowD N u = (∏ k ∈ Finset.Icc 1 m, (u - (airyZero k : ℂ))) *
      ∏ k ∈ Finset.Ioc m N, (u - (airyZero k : ℂ)) := by
  unfold windowD
  have h1 : Finset.Icc 1 m = Finset.Ioc 0 m := by ext k; simp; omega
  have h3 : Finset.Icc 1 N = Finset.Ioc 0 N := by ext k; simp; omega
  rw [h1, h3]
  exact (Finset.prod_Ioc_consecutive _ (Nat.zero_le m) hmN).symm

lemma airyProdTail_split {m N : ℕ} (hmN : m ≤ N) {S W : ℕ → ℝ} (hH : AiryProdTailHypothesis N S W)
    {u : ℂ} (hu : ∀ k : ℕ, N < k → u ≠ (airyZero k : ℂ)) :
    airyProdTail m S W u = (∏ k ∈ Finset.Ioc m N, airyProdFactor S W k u) * airyProdTail N S W u := by
  have hp := hasProd_airyProdTail hH hu
  have hm : Multipliable (fun n : ℕ => airyProdFactor S W (m + 1 + (n + (N - m))) u) := by
    have : (fun n : ℕ => airyProdFactor S W (m + 1 + (n + (N - m))) u) =
        fun n => airyProdFactor S W (N + 1 + n) u := by funext n; congr 1; omega
    rw [this]; exact hp.multipliable
  have hmul := Multipliable.prod_mul_tprod_nat_mul' (f := fun n => airyProdFactor S W (m + 1 + n) u)
    (k := N - m) hm
  unfold airyProdTail
  rw [← hmul]
  congr 1
  · have hIoc : Finset.Ioc m N = Finset.Ico (m + 1) (N + 1) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hIoc, Finset.prod_Ico_eq_prod_range, show N + 1 - (m + 1) = N - m by omega]
  · refine tprod_congr fun n => ?_; congr 1; omega

/-- Factorisation of `airyWindowProd m` on a ball avoiding `{a_k : k > N}` (works at Airy zeros `a_1, …, a_N`). -/
lemma airyWindowProd_eq_airyH {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (q : ℝ) {S W : ℕ → ℝ}
    (hH : AiryProdTailHypothesis m S W) {R : ℝ}
    (hR : ∀ k : ℕ, N < k → ∀ u : ℂ, ‖u‖ < R → u ≠ (airyZero k : ℂ)) {u : ℂ} (hu : ‖u‖ < R) :
    airyWindowProd m q S W u = -(u - (q : ℂ)) * airyH N u * finQM m S W N u * airyProdTail N S W u := by
  have hHN := tailHyp_mono hmN hH
  have hoff : ∀ v : ℂ, (∀ k : ℕ, 1 ≤ k → v ≠ (airyZero k : ℂ)) →
      airyWindowProd m q S W v = -(v - (q : ℂ)) * airyH N v * finQM m S W N v * airyProdTail N S W v := by
    intro v hv
    have hsp := airyProdTail_split hmN hHN (fun k hk => hv k (by omega))
    have hspec := airyH_spec N v
    rw [windowD_split_m hmN, mul_pow] at hspec
    rw [airyWindowProd_eq_of_ne m q S W hv, hsp, hspec]
    unfold finQM airyProdFactor
    rw [Finset.prod_div_distrib, ← Finset.prod_pow, ← Finset.prod_pow]
    have hA1 : (∏ k ∈ Finset.Icc 1 m, (v - (airyZero k : ℂ)) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk => pow_ne_zero 2 (sub_ne_zero.mpr (hv k (Finset.mem_Icc.mp hk).1))
    have hA2 : (∏ k ∈ Finset.Ioc m N, (v - (airyZero k : ℂ)) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk =>
        pow_ne_zero 2 (sub_ne_zero.mpr (hv k (by have := (Finset.mem_Ioc.mp hk).1; omega)))
    field_simp
  by_cases him : u.im = 0
  · refine eq_of_continuousAt_of_im_ne_zero him
      (airyWindowProd_differentiable m hm q S W hH).continuous.continuousAt ?_
      (fun v hv => hoff v (fun k _ => airyZero_ne_of_im_ne_zero hv k))
    have hd := differentiableOn_airyProdTail N S W hHN
    have hmem : Metric.ball (0 : ℂ) R ⊆ {v : ℂ | ∀ k : ℕ, N < k → v ≠ (airyZero k : ℂ)} :=
      fun v hv k hk => hR k hk v (by simpa using hv)
    have hT : ContinuousAt (airyProdTail N S W) u :=
      ((hd.mono hmem).differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using hu))).continuousAt
    have hc1 : Continuous (fun v : ℂ => -(v - (q : ℂ)) * airyH N v * finQM m S W N v) := by
      have := (differentiable_airyH N).continuous
      unfold finQM; fun_prop
    exact hc1.continuousAt.mul hT
  · exact hoff u (fun k _ => airyZero_ne_of_im_ne_zero him k)

/-- **Uniform convergence `airyProdTail N₀ → 1` on `‖u‖ ≤ R`** for the approximating designs of `δ`. -/
lemma tendstoUniformlyOn_airyProdTail_approx (δ : MIdealDatum m) (R : ℝ) :
    ∃ N₀ : ℕ, max δ.K 2 ≤ N₀ ∧
      (∀ k : ℕ, N₀ < k → ∀ u : ℂ, ‖u‖ < max R 0 + 1 → u ≠ (airyZero k : ℂ)) ∧
      TendstoUniformlyOn
        (fun j u => airyProdTail N₀ (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
          (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) u)
        (fun _ => (1 : ℂ)) atTop (Metric.closedBall (0 : ℂ) (max R 0)) := by
  have hU := δ.unifTail_approxDesign
  obtain ⟨A, hA, hbU⟩ := hU
  obtain ⟨N₁, hN₁2, C, hC, hbd⟩ := exists_tail_bound ⟨A, hA, hbU⟩ (max R 0)
  obtain ⟨K₀, hK₀2, hK₀⟩ := norm_sub_airyZero_ge_eventually (max R 0 + 1)
  set N₀ : ℕ := max (max δ.K 2) (max N₁ K₀) with hN₀def
  have hN₀K : δ.K ≤ N₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN₀N₁ : N₁ ≤ N₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN₀K₀ : K₀ ≤ N₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have havoid : ∀ k : ℕ, N₀ < k → ∀ u : ℂ, ‖u‖ < max R 0 + 1 → u ≠ (airyZero k : ℂ) := fun k hk u hu h => by
    have := hK₀ k (by omega) u hu.le
    rw [h, sub_self, norm_zero] at this
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have := Real.rpow_pos_of_pos hk0 (2 / 3 : ℝ)
    linarith only [this, ‹(k : ℝ) ^ (2 / 3 : ℝ) ≤ 0›]
  refine ⟨N₀, le_max_left _ _, havoid, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- Split the tail at a large fixed `N₂ ≥ N₀` so the far tail is `≤ ε / 3` uniformly in `j` and `u`.
  have hsum := (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)).mul_left C
  have htail_lim : Tendsto (fun N : ℕ => ∑' n : ℕ, C * (1 / ((n + N : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) :=
    tendsto_sum_nat_add (f := fun n : ℕ => C * (1 / (n : ℝ) ^ 2))
  have hδpos : 0 < Real.log (1 + min (ε / 3) 1) :=
    Real.log_pos (by have : 0 < min (ε / 3) 1 := lt_min (by positivity) one_pos; linarith only [this])
  obtain ⟨N₂', hN₂', hN₂'1⟩ := ((htail_lim.eventually (eventually_lt_nhds hδpos)).and (eventually_ge_atTop 1)).exists
  set N₂ : ℕ := max N₀ N₂' with hN₂def
  have hN₀N₂ : N₀ ≤ N₂ := le_max_left _ _
  have htail_sum : ∑' n : ℕ, C / ((N₂ + 1 + n : ℕ) : ℝ) ^ 2 ≤ Real.log (1 + min (ε / 3) 1) := by
    have hle : ∀ n : ℕ, C / ((N₂ + 1 + n : ℕ) : ℝ) ^ 2 ≤ C * (1 / ((n + N₂' : ℕ) : ℝ) ^ 2) := fun n => by
      rw [mul_one_div]
      have h1 : ((n + N₂' : ℕ) : ℝ) ≤ ((N₂ + 1 + n : ℕ) : ℝ) := by
        exact_mod_cast (show n + N₂' ≤ N₂ + 1 + n by omega)
      have hpos : (0 : ℝ) < ((n + N₂' : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + N₂')
      exact div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hpos.le h1 2)
    have hs1 : Summable (fun n : ℕ => C / ((N₂ + 1 + n : ℕ) : ℝ) ^ 2) :=
      (summable_bound C).of_nonneg_of_le (fun _ => by positivity) (fun n => bound_le hC N₂ n)
    have hs2 : Summable (fun n : ℕ => C * (1 / ((n + N₂' : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff N₂').2 hsum
    exact (hs1.tsum_le_tsum hle hs2).trans hN₂'.le
  -- Wait: if `N₂' = 0`, `n = 0` gives `0` on the RHS while LHS is `C / (N₂+1)^2`! So take `N₂' ≥ 1` above.
  -- Fix `j ≥ N₂`: for `N₀ < k ≤ N₂`, `S_j k = a_k` and `W_j k = η_j * gapWKB k`, so the finite product `→ 1` uniformly!
  set G : ℝ := ∑ k ∈ Finset.Ioc N₀ N₂, gapWKB k ^ 2 with hGdef
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfin_ev : ∀ᶠ j : ℕ in atTop, N₂ ≤ j ∧ etaSeq j ^ 2 * G ≤ Real.log (1 + ε / 6) := by
    have h2 : Tendsto (fun j : ℕ => etaSeq j ^ 2 * G) atTop (𝓝 0) := by
      simpa using (tendsto_etaSeq.pow 2).mul_const G
    exact (eventually_ge_atTop N₂).and
      (h2.eventually_le_const (Real.log_pos (by linarith only [hε])))
  filter_upwards [hfin_ev] with j ⟨hjN₂, hηG⟩ u hu
  have huR : ‖u‖ ≤ max R 0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hult : ‖u‖ < max R 0 + 1 := by linarith only [huR]
  have hH_j : AiryProdTailHypothesis N₂ (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
      (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) :=
    tailHyp_of_unif hA (fun k hk => hbU j k hk) N₂
  have hsplit := airyProdTail_split hN₀N₂ hH_j (fun k hk => havoid k (by omega) u hult)
  -- Bound 1: tail beyond `N₂` is within `min (ε / 3) 1` of `1`.
  have hT2 : ‖airyProdTail N₂ (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
      (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) u - 1‖ ≤ min (ε / 3) 1 := by
    have hp := hasProd_airyProdTail hH_j (fun k hk => havoid k (by omega) u hult)
    have hnorm : Tendsto (fun s : Finset ℕ =>
        ‖∏ n ∈ s, airyProdFactor (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
          (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) (N₂ + 1 + n) u - 1‖)
        atTop (𝓝 ‖airyProdTail N₂ (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
          (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) u - 1‖) :=
      (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hp
    have hs1 : Summable (fun n : ℕ => C / ((N₂ + 1 + n : ℕ) : ℝ) ^ 2) :=
      (summable_bound C).of_nonneg_of_le (fun _ => by positivity) (fun n => bound_le hC N₂ n)
    have hle : ‖airyProdTail N₂ (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
        (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) u - 1‖ ≤
        Real.exp (∑' n : ℕ, C / ((N₂ + 1 + n : ℕ) : ℝ) ^ 2) - 1 := by
      refine le_of_tendsto hnorm (Eventually.of_forall fun s => ?_)
      have := Finset.norm_prod_one_add_sub_one_le s (fun n =>
        airyProdFactor (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
          (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) (N₂ + 1 + n) u - 1)
      simp only [add_sub_cancel] at this
      refine this.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
      calc ∑ n ∈ s, ‖airyProdFactor _ _ (N₂ + 1 + n) u - 1‖
          ≤ ∑ n ∈ s, C / ((N₂ + 1 + n : ℕ) : ℝ) ^ 2 :=
            Finset.sum_le_sum fun n _ => hbd j u huR (N₂ + 1 + n) (by omega)
        _ ≤ ∑' n : ℕ, C / ((N₂ + 1 + n : ℕ) : ℝ) ^ 2 := hs1.sum_le_tsum _ fun _ _ => by positivity
    have h1 : Real.exp (∑' n : ℕ, C / ((N₂ + 1 + n : ℕ) : ℝ) ^ 2) ≤ 1 + min (ε / 3) 1 :=
      (Real.exp_le_exp.mpr htail_sum).trans (le_of_eq (Real.exp_log (by positivity)))
    linarith only [hle, h1]
  -- Bound 2: finite product over `Ioc N₀ N₂` is within `ε / 6` of `1`.
  have hF1 : ‖(∏ k ∈ Finset.Ioc N₀ N₂, airyProdFactor (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
      (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) k u) - 1‖ ≤ ε / 6 := by
    have h1 := Finset.norm_prod_one_add_sub_one_le (Finset.Ioc N₀ N₂) (fun k =>
      airyProdFactor (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
        (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) k u - 1)
    simp only [add_sub_cancel] at h1
    have hsum_le : ∑ k ∈ Finset.Ioc N₀ N₂, ‖airyProdFactor (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
        (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) k u - 1‖ ≤ etaSeq j ^ 2 * G := by
      rw [hGdef, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_Ioc.mp hk
      have hkm : m < k := by have := δ.hK; omega
      have hkn : k ≤ m + (δ.K - m + 1 + j) := by have := δ.hK; omega
      have hkK : ¬(k ≤ δ.K) := by omega
      have hSk : idealSiteM m δ.b δ.K (δ.K - m + 1 + j) k = airyZero k := by
        unfold idealSiteM; simp [hkm, hkn, hkK]
      have hWk : idealWidthM m (δ.K - m + 1 + j) (etaSeq j) k = etaSeq j * gapWKB k := by
        unfold idealWidthM; simp [hkm, hkn]
      have hden : 1 ≤ ‖u - (airyZero k : ℂ)‖ := by
        have hk0 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have h1' : (1 : ℝ) ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hk0 (by norm_num)
        exact h1'.trans (hK₀ k (by omega) u hult.le)
      have hden0 : u - (airyZero k : ℂ) ≠ 0 := by
        intro h; rw [h, norm_zero] at hden; linarith only [hden]
      unfold airyProdFactor
      rw [hSk, hWk, add_div, div_self (pow_ne_zero 2 hden0), add_sub_cancel_left, norm_div, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsq : 1 ≤ ‖u - (airyZero k : ℂ)‖ ^ 2 := by nlinarith only [hden]
      exact (div_le_self (by positivity) hsq).trans (le_of_eq (by ring))
    have hexp : Real.exp (etaSeq j ^ 2 * G) ≤ 1 + ε / 6 :=
      (Real.exp_le_exp.mpr hηG).trans (le_of_eq (Real.exp_log (by positivity)))
    linarith only [h1, Real.exp_le_exp.mpr hsum_le, hexp]
  -- Combine `‖F * T - 1‖ ≤ ‖F - 1‖ * ‖T‖ + ‖T - 1‖ < ε`.
  rw [dist_comm, dist_eq_norm, hsplit]
  set F := ∏ k ∈ Finset.Ioc N₀ N₂, airyProdFactor (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
      (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) k u
  set T := airyProdTail N₂ (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
      (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) u
  have hTnorm : ‖T‖ ≤ 2 := by
    have : ‖T‖ ≤ 1 + ‖T - 1‖ := by simpa using norm_add_le (1 : ℂ) (T - 1)
    linarith only [this, hT2, min_le_right (ε / 3) 1]
  have hT2' : ‖T - 1‖ ≤ ε / 3 := hT2.trans (min_le_left _ _)
  calc ‖F * T - 1‖ = ‖(F - 1) * T + (T - 1)‖ := by congr 1; ring
    _ ≤ ‖(F - 1) * T‖ + ‖T - 1‖ := norm_add_le _ _
    _ = ‖F - 1‖ * ‖T‖ + ‖T - 1‖ := by rw [norm_mul]
    _ ≤ (ε / 6) * 2 + ε / 3 := add_le_add (mul_le_mul hF1 hTnorm (norm_nonneg _) (by positivity)) hT2'
    _ < ε := by linarith only [hε]

/-- Product of two uniformly convergent sequences of bounded complex functions on a set `S`. -/
lemma tendstoUniformlyOn_mul_bounded {S : Set ℂ} {f g : ℕ → ℂ → ℂ} {f₀ g₀ : ℂ → ℂ}
    (hf : TendstoUniformlyOn f f₀ atTop S) (hg : TendstoUniformlyOn g g₀ atTop S)
    {Bf Bg : ℝ} (hBf : ∀ u ∈ S, ‖f₀ u‖ ≤ Bf) (hBg : ∀ u ∈ S, ‖g₀ u‖ ≤ Bg) :
    TendstoUniformlyOn (fun j u => f j u * g j u) (fun u => f₀ u * g₀ u) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢
  intro ε hε
  set M : ℝ := max Bf 0 + max Bg 0 + 1 with hMdef
  have hMpos : 0 < M := by rw [hMdef]; positivity
  set δ : ℝ := min 1 (ε / (2 * M)) with hδdef
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  filter_upwards [hf δ hδpos, hg δ hδpos] with j hfj hgj u hu
  have h1 : ‖f j u - f₀ u‖ < δ := by simpa [dist_comm, dist_eq_norm] using hfj u hu
  have h2 : ‖g j u - g₀ u‖ < δ := by simpa [dist_comm, dist_eq_norm] using hgj u hu
  have hgj_bd : ‖g j u‖ ≤ max Bg 0 + 1 := by
    have : ‖g j u‖ ≤ ‖g₀ u‖ + ‖g j u - g₀ u‖ := by
      have e : g j u = g₀ u + (g j u - g₀ u) := by ring
      calc ‖g j u‖ = ‖g₀ u + (g j u - g₀ u)‖ := by rw [← e]
        _ ≤ _ := norm_add_le _ _
    have hδ1 : δ ≤ 1 := min_le_left _ _
    linarith only [this, hBg u hu, le_max_left Bg 0, h2, hδ1]
  have hf0_bd : ‖f₀ u‖ ≤ max Bf 0 := (hBf u hu).trans (le_max_left _ _)
  have hδM : δ * M ≤ ε / 2 := by
    have h2' : δ * M ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hMpos.le
    have h3' : ε / (2 * M) * M = ε / 2 := by field_simp
    linarith only [h2', h3']
  rw [dist_comm, dist_eq_norm]
  calc ‖f j u * g j u - f₀ u * g₀ u‖
      = ‖(f j u - f₀ u) * g j u + f₀ u * (g j u - g₀ u)‖ := by congr 1; ring
    _ ≤ ‖(f j u - f₀ u) * g j u‖ + ‖f₀ u * (g j u - g₀ u)‖ := norm_add_le _ _
    _ = ‖f j u - f₀ u‖ * ‖g j u‖ + ‖f₀ u‖ * ‖g j u - g₀ u‖ := by rw [norm_mul, norm_mul]
    _ ≤ δ * (max Bg 0 + 1) + (max Bf 0) * δ :=
        add_le_add (mul_le_mul h1.le hgj_bd (norm_nonneg _) hδpos.le)
          (mul_le_mul hf0_bd h2.le (norm_nonneg _) (le_max_right _ _))
    _ = δ * M := by rw [hMdef]; ring
    _ ≤ ε / 2 := hδM
    _ < ε := half_lt_self hε

lemma tendstoUniformlyOn_const_seq {S : Set ℂ} (f : ℂ → ℂ) :
    TendstoUniformlyOn (fun _ : ℕ => f) f atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  exact fun _ hε => Eventually.of_forall fun _ _ _ => by simpa using hε

/-- **Uniform convergence `(δ.approxDesign j).W → δ.H_C` on every closed ball `‖u‖ ≤ R` (`ut:ideal` (a))**. -/
theorem approxDesign_W_tendstoUniformlyOn (δ : MIdealDatum m) (R : ℝ) :
    TendstoUniformlyOn (fun j u => (δ.approxDesign j).W u) δ.H_C atTop
      (Metric.closedBall (0 : ℂ) (max R 0)) := by
  obtain ⟨N₀, hN₀, havoid, hT⟩ := tendstoUniformlyOn_airyProdTail_approx δ R
  have hN₀m : m ≤ N₀ := le_trans δ.hK (le_trans (le_max_left _ _) hN₀)
  have hN₀K : δ.K ≤ N₀ := le_trans (le_max_left _ _) hN₀
  set P₀ : ℂ → ℂ := fun u => (∏ j : Fin (m - 1), ((δ.pTop j : ℂ) - u)) * (-(u - (δ.q : ℂ))) * airyH N₀ u
  have hP₀_cont : Continuous P₀ := by
    have := (differentiable_airyH N₀).continuous
    fun_prop
  set Q_inf : ℂ → ℂ := finQM m (idealLimM m δ.b δ.K) (fun _ => 0) N₀
  have hQ_inf_cont : Continuous Q_inf := by unfold Q_inf finQM; fun_prop
  have hH_eq : ∀ u ∈ Metric.closedBall (0 : ℂ) (max R 0), δ.H_C u = P₀ u * Q_inf u * 1 := by
    intro u hu
    have huR : ‖u‖ ≤ max R 0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hult : ‖u‖ < max R 0 + 1 := by linarith only [huR]
    unfold H_C
    rw [airyWindowProd_eq_airyH δ.hm hN₀m δ.q δ.tailHyp_idealLimM havoid hult]
    have htail1 : airyProdTail N₀ (idealLimM m δ.b δ.K) (fun _ => 0) u = 1 := by
      unfold airyProdTail
      have h1 : ∀ n : ℕ, airyProdFactor (idealLimM m δ.b δ.K) (fun _ => 0) (N₀ + 1 + n) u = 1 := fun n => by
        unfold airyProdFactor idealLimM
        have hkm : m < N₀ + 1 + n := by omega
        have hkK : ¬(N₀ + 1 + n ≤ δ.K) := by omega
        simp only [hkm, ↓reduceIte, hkK, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero]
        exact div_self (pow_ne_zero 2 (sub_ne_zero.mpr (havoid _ (by omega) u hult)))
      simp [h1]
    rw [htail1]; dsimp only [P₀, Q_inf]; ring
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (max R 0)) := isCompact_closedBall _ _
  have hQ_unif : TendstoUniformlyOn
      (fun j u => finQM m (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
        (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) N₀ u)
      Q_inf atTop (Metric.closedBall (0 : ℂ) (max R 0)) := by
    have hfac : ∀ k ∈ Finset.Ioc m N₀, TendstoUniformlyOn
        (fun j u => (u - (idealSiteM m δ.b δ.K (δ.K - m + 1 + j) k : ℂ)) ^ 2 +
          (idealWidthM m (δ.K - m + 1 + j) (etaSeq j) k : ℂ) ^ 2)
        (fun u => (u - (idealLimM m δ.b δ.K k : ℂ)) ^ 2 + ((0 : ℝ) : ℂ) ^ 2)
        atTop (Metric.closedBall (0 : ℂ) (max R 0)) := by
      intro k hk
      have hk' := Finset.mem_Ioc.mp hk
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h2 : Tendsto (fun j : ℕ => (etaSeq j * gapWKB k) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_etaSeq.mul_const (gapWKB k)).pow 2
      filter_upwards [eventually_ge_atTop N₀, h2.eventually (eventually_lt_nhds hε)] with j hj hη u _
      have hkn : k ≤ m + (δ.K - m + 1 + j) := by have := δ.hK; omega
      have hS : idealSiteM m δ.b δ.K (δ.K - m + 1 + j) k = idealLimM m δ.b δ.K k := by
        unfold idealSiteM idealLimM; simp [hk'.1, hkn]
      have hW : idealWidthM m (δ.K - m + 1 + j) (etaSeq j) k = etaSeq j * gapWKB k := by
        unfold idealWidthM; simp [hk'.1, hkn]
      rw [hS, hW, dist_comm, dist_eq_norm]
      simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, add_sub_cancel_left, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact hη
    have hprod_unif : ∀ s : Finset ℕ, (∀ k ∈ s,
        TendstoUniformlyOn
          (fun j u => (u - (idealSiteM m δ.b δ.K (δ.K - m + 1 + j) k : ℂ)) ^ 2 +
            (idealWidthM m (δ.K - m + 1 + j) (etaSeq j) k : ℂ) ^ 2)
          (fun u => (u - (idealLimM m δ.b δ.K k : ℂ)) ^ 2 + ((0 : ℝ) : ℂ) ^ 2)
          atTop (Metric.closedBall (0 : ℂ) (max R 0))) →
        TendstoUniformlyOn
          (fun j u => ∏ k ∈ s, ((u - (idealSiteM m δ.b δ.K (δ.K - m + 1 + j) k : ℂ)) ^ 2 +
            (idealWidthM m (δ.K - m + 1 + j) (etaSeq j) k : ℂ) ^ 2))
          (fun u => ∏ k ∈ s, ((u - (idealLimM m δ.b δ.K k : ℂ)) ^ 2 + ((0 : ℝ) : ℂ) ^ 2))
          atTop (Metric.closedBall (0 : ℂ) (max R 0)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simpa using tendstoUniformlyOn_const_seq (S := Metric.closedBall (0 : ℂ) (max R 0)) (fun _ => (1 : ℂ))
      | insert a s ha ih =>
        intro hf
        have h1 := hf a (Finset.mem_insert_self a s)
        have h2 := ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
        have hc1 : ContinuousOn (fun u : ℂ => (u - (idealLimM m δ.b δ.K a : ℂ)) ^ 2 + ((0 : ℝ) : ℂ) ^ 2)
            (Metric.closedBall 0 (max R 0)) := by fun_prop
        have hc2 : ContinuousOn (fun u : ℂ => ∏ k ∈ s, ((u - (idealLimM m δ.b δ.K k : ℂ)) ^ 2 +
            ((0 : ℝ) : ℂ) ^ 2)) (Metric.closedBall 0 (max R 0)) := by fun_prop
        obtain ⟨B1, hB1⟩ := hcomp.exists_bound_of_continuousOn hc1
        obtain ⟨B2, hB2⟩ := hcomp.exists_bound_of_continuousOn hc2
        have hm := tendstoUniformlyOn_mul_bounded h1 h2 hB1 hB2
        rw [Metric.tendstoUniformlyOn_iff] at hm ⊢
        intro ε hε
        filter_upwards [hm ε hε] with j hj u hu
        simpa [Finset.prod_insert ha] using hj u hu
    exact hprod_unif (Finset.Ioc m N₀) hfac
  obtain ⟨BP, hBP⟩ := hcomp.exists_bound_of_continuousOn hP₀_cont.continuousOn
  obtain ⟨BQ, hBQ⟩ := hcomp.exists_bound_of_continuousOn hQ_inf_cont.continuousOn
  obtain ⟨BPQ, hBPQ⟩ := hcomp.exists_bound_of_continuousOn (hP₀_cont.mul hQ_inf_cont).continuousOn
  have hPQ := tendstoUniformlyOn_mul_bounded (tendstoUniformlyOn_const_seq P₀) hQ_unif hBP hBQ
  have hPQT := tendstoUniformlyOn_mul_bounded hPQ hT hBPQ (Bg := 1) (fun _ _ => by simp)
  rw [Metric.tendstoUniformlyOn_iff] at hPQT ⊢
  intro ε hε
  filter_upwards [hPQT ε hε] with j hj u hu
  have huR : ‖u‖ ≤ max R 0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hult : ‖u‖ < max R 0 + 1 := by linarith only [huR]
  have hW_eq : (δ.approxDesign j).W u = P₀ u *
      finQM m (idealSiteM m δ.b δ.K (δ.K - m + 1 + j)) (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) N₀ u *
      airyProdTail N₀ (idealSiteM m δ.b δ.K (δ.K - m + 1 + j)) (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) u := by
    unfold FiniteRealDesign.W FiniteRealDesign.P
    rw [δ.approxDesign_site j, δ.approxDesign_width j]
    have hH_j : AiryProdTailHypothesis m (idealSiteM m δ.b δ.K (δ.K - m + 1 + j))
        (idealWidthM m (δ.K - m + 1 + j) (etaSeq j)) := by
      obtain ⟨A, hA, hbU⟩ := δ.unifTail_approxDesign
      exact tailHyp_of_unif hA (fun k hk => hbU j k hk) m
    dsimp only [approxDesign]
    rw [airyWindowProd_eq_airyH δ.hm hN₀m δ.q hH_j havoid hult]
    dsimp only [P₀]
    ring
  rw [hH_eq u hu, hW_eq]
  exact hj u hu

/-- **Uniform convergence `(δ.approxDesign j).Wr → δ.H` on every compact interval `[-R, R]` (`ut:ideal` (a))**. -/
theorem approxDesign_tendstoUniformlyOn (δ : MIdealDatum m) (R : ℝ) :
    TendstoUniformlyOn (fun j u => (δ.approxDesign j).Wr u) δ.H atTop (Icc (-R) R) := by
  have h := δ.approxDesign_W_tendstoUniformlyOn R
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with j hj u hu
  have huB : (u : ℂ) ∈ Metric.closedBall (0 : ℂ) (max R 0) := by
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr hu).trans (le_max_left _ _)
  have h1 := hj (u : ℂ) huB
  rw [dist_eq_norm, Real.norm_eq_abs]
  rw [dist_eq_norm] at h1
  unfold H FiniteRealDesign.Wr
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans_lt h1

/-- **Locally uniform convergence `(δ.approxDesign j).Wr → δ.H` on `ℝ` (`ut:ideal` (a))**. -/
theorem approxDesign_tendstoLocallyUniformly (δ : MIdealDatum m) :
    TendstoLocallyUniformly (fun j u => (δ.approxDesign j).Wr u) δ.H atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine (δ.approxDesign_tendstoUniformlyOn (max R 0)).mono fun u hu => ?_
  have h1 : |u| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR hu
  exact abs_le.mp (h1.trans (le_max_left _ _))

/-- **`H` is nonnegative on `(-∞, q]`** (`ut:ideal` (a)): immediate from pointwise convergence of `W_j ≥ 0`. -/
theorem H_nonneg_of_le (δ : MIdealDatum m) {u : ℝ} (hu : u ≤ δ.q) : 0 ≤ δ.H u :=
  ge_of_tendsto ((δ.approxDesign_tendstoUniformlyOn |u|).tendsto_at ⟨neg_abs_le u, le_abs_self u⟩)
    (Eventually.of_forall fun j => δ.approxDesign_nonneg_of_le j hu)

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.MIdealDatum.H_C_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MIdealDatum.H_C_bound

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.MIdealDatum.approxDesign_tendstoLocallyUniformly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MIdealDatum.approxDesign_tendstoLocallyUniformly

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.MIdealDatum.H_nonneg_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MIdealDatum.H_nonneg_of_le

end MIdealDatum

end FormalResearch.ModularBootstrap.Upper.FiniteReal
