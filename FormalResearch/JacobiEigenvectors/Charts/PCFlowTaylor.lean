module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCLadderExpansion
public import FormalResearch.JacobiEigenvectors.Charts.ODEFlowParam

/-!
# Paper J, Phase III soft half: explicit `h^2` PC flow expansion and Duhamel shift identity

Source: `charts.tex` `eq:cha-mushift`, `eq:cha-weberOlver`; `app_engine.tex` `app:cha-PCcoord` (2).

Constructs the exact `C^∞` coefficient functions `pcFlowU1`, `pcFlowU1'`, `pcFlowU2Zero`,
`pcFlowU2Zero'` of the `h`-expansion of `wFlow Z (μ₀ + h² μ₂) h s` via entire power series
`weberSeries c m w = ∑' n, c n * w^n / (2n + m)!`, with zero integrals and no division by `q₀`:

1. **General entire series** (`weberSeries`, `weberSeries_contDiff`, `hasDerivAt_pow_mul_weberSeries`,
   `forcedODE_pow_mul_weberSeries`):
   `(s^{m+1} weberSeries c (m+1) (q s²))' = s^m weberSeries c m (q s²)`, and
   `y'' - q y = s^m weberSeries (Δc) m (q s²)`.
2. **Exact `FlowSol` with shift `μ₂`** (`pcFlowSol_exact`):
   - `u₀(s) = weberFlowA q s`
   - `u₁(s) = (Z / 2) * s³ * weberSeries (fun n => (n + 1)²) 3 (q s²)`
   - `u₂(s) = pcFlowU2Zero q Z s - μ₂ * ((1/2) * s * weberFlowB q s)`
   solves `FlowSol q 0 (-μ₂) (Z/2) 0 1 0`.
3. **Exact `h^2` coefficient of the PC `0`-defect** (`pcDefectA2Zero`, `pcDefect0_h2_coeff`):
   for `μh(h) = μ₀ + h² μ₂`, `pp(s, h) = P₀(s) + h² P₂(s)`, `qq(u, h) = Q₀(u) + h² Q₂(u)`,
   `g₀ = pcG0 P₀ ζ μ₀`, and `Q₀ = pcLanger0 P₀ ζ μ₀`, the `h²` coefficient of `defectRow ... 0` is
   `pcDefectA2Zero - μ₂ * ζ'(u) * √(pcV0bar P₀ ζ μ₀ u)` (`eq:cha-mushift`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology FormalMultilinearSeries
open FormalResearch.JacobiEigenvectors.Engine

/-! ### Section 1: Entire power series `weberSeries` and exact `ForcedODE` -/

/-- Entire power series `∑' n, c n * w^n / (2n + m)!`. -/
def weberSeries (c : ℕ → ℝ) (m : ℕ) (w : ℝ) : ℝ :=
  ∑' n : ℕ, c n * w ^ n / ((2 * n + m).factorial : ℝ)

lemma weberSeries_eq_ofScalarsSum (c : ℕ → ℝ) (m : ℕ) :
    weberSeries c m = ofScalarsSum (𝕜 := ℝ) (E := ℝ) (fun n : ℕ => c n / ((2 * n + m).factorial : ℝ)) := by
  rw [ofScalarsSum_eq_tsum]; funext w; unfold weberSeries; congr 1; ext n; ring

lemma ofScalars_radius_top_weberSeries {c : ℕ → ℝ} {M : ℝ} (hpos : ∀ n, 0 < c n)
    (hratio : ∀ n, c (n + 1) ≤ M * c n) (m : ℕ) :
    (ofScalars ℝ (fun n : ℕ => c n / ((2 * n + m).factorial : ℝ))).radius = ⊤ := by
  have hM : 0 ≤ M := by
    have h1 := hratio 0; have h2 := hpos 0; have h3 := hpos 1; nlinarith
  refine ofScalars_radius_eq_top_of_tendsto ℝ _
    (Eventually.of_forall fun n => (div_pos (hpos n) (by positivity)).ne') ?_
  have hle : ∀ n : ℕ, ‖c n.succ / ((2 * n.succ + m).factorial : ℝ)‖ / ‖c n / ((2 * n + m).factorial : ℝ)‖ ≤
      M / (((2 * n + m + 1 : ℕ) : ℝ) * ((2 * n + m + 2 : ℕ) : ℝ)) := by
    intro n
    have e : 2 * n.succ + m = (2 * n + m) + 2 := by omega
    rw [e, Nat.factorial_succ, Nat.factorial_succ,
      Real.norm_of_nonneg (div_nonneg (hpos _).le (by positivity)),
      Real.norm_of_nonneg (div_nonneg (hpos _).le (by positivity))]
    push_cast
    have hcn : 0 < c n := hpos n
    have hden : 0 < ((2 * n + m).factorial : ℝ) := by positivity
    have h12 : 0 < (2 * (n : ℝ) + (m : ℝ) + 1) * (2 * (n : ℝ) + (m : ℝ) + 2) := by positivity
    rw [div_div_div_eq]
    have hsimp : c (n + 1) * ((2 * n + m).factorial : ℝ) /
        ((2 * (n : ℝ) + (m : ℝ) + 1 + 1) * ((2 * (n : ℝ) + (m : ℝ) + 1) * ((2 * n + m).factorial : ℝ)) * c n) =
        (c (n + 1) / c n) / ((2 * (n : ℝ) + (m : ℝ) + 1) * (2 * (n : ℝ) + (m : ℝ) + 2)) := by
      field_simp [hcn.ne', hden.ne']; ring
    rw [show n.succ = n + 1 from rfl, hsimp]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hcn).mpr (hratio n)) h12.le
  refine squeeze_zero (fun n => by positivity) hle ?_
  refine tendsto_const_nhds.div_atTop ?_
  refine Tendsto.atTop_mul_atTop₀ ?_ ?_
  · exact tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n + m + 1)) tendsto_id)
  · exact tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n + m + 2)) tendsto_id)

/-- `weberSeries c m` is entire (`ContDiff ℝ n`) whenever `c > 0` has bounded step ratio. -/
lemma weberSeries_contDiff {c : ℕ → ℝ} {M : ℝ} (hpos : ∀ n, 0 < c n)
    (hratio : ∀ n, c (n + 1) ≤ M * c n) (m : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (weberSeries c m) := by
  rw [weberSeries_eq_ofScalarsSum]
  exact contDiff_ofScalarsSum_of_radius (ofScalars_radius_top_weberSeries hpos hratio m)

lemma weberSeries_summable {c : ℕ → ℝ} {M : ℝ} (hpos : ∀ n, 0 < c n)
    (hratio : ∀ n, c (n + 1) ≤ M * c n) (m : ℕ) (w : ℝ) :
    Summable (fun n : ℕ => c n * w ^ n / ((2 * n + m).factorial : ℝ)) := by
  have hr := ofScalars_radius_top_weberSeries hpos hratio m
  have hb := (ofScalars ℝ (fun n : ℕ => c n / ((2 * n + m).factorial : ℝ))).hasFPowerSeriesOnBall
    (by rw [hr]; exact WithTop.top_pos)
  have hmem : (w : ℝ) ∈ Metric.eball 0 (ofScalars ℝ (fun n : ℕ => c n / ((2 * n + m).factorial : ℝ))).radius := by
    rw [hr]; simp
  have hs := (hb.hasSum hmem).summable
  refine hs.congr fun n => ?_
  simp [FormalMultilinearSeries.ofScalars, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
    List.ofFn_const, List.prod_replicate]
  ring

/-- Key derivative identity:
`d/ds (s^{m+1} * weberSeries c (m+1) (q * s^2)) = s^m * weberSeries c m (q * s^2)`. -/
lemma hasDerivAt_pow_mul_weberSeries {c : ℕ → ℝ} {M : ℝ} (hpos : ∀ n, 0 < c n)
    (hratio : ∀ n, c (n + 1) ≤ M * c n) (m : ℕ) (q s : ℝ) :
    HasDerivAt (fun x => x ^ (m + 1) * weberSeries c (m + 1) (q * x ^ 2))
      (s ^ m * weberSeries c m (q * s ^ 2)) s := by
  let F : ℕ → ℝ → ℝ := fun n x => c n * q ^ n * x ^ (2 * n + m + 1) / ((2 * n + (m + 1)).factorial : ℝ)
  let F' : ℕ → ℝ → ℝ := fun n x => c n * q ^ n * x ^ (2 * n + m) / ((2 * n + m).factorial : ℝ)
  let R : ℝ := |s| + 1
  have hR : 0 < R := by positivity
  let bound : ℕ → ℝ := fun n => R ^ m * (c n * (|q| * R ^ 2) ^ n / ((2 * n + m).factorial : ℝ))
  have hbound_sum : Summable bound :=
    (weberSeries_summable hpos hratio m (|q| * R ^ 2)).mul_left (R ^ m)
  have hF_sum : Summable (fun n => F n 0) := by
    have h0 : (fun n => F n 0) = fun _ => 0 := by ext n; dsimp only [F]; simp
    rw [h0]; exact summable_zero
  have hF_deriv : ∀ n x, x ∈ Ioo (-R) R → HasDerivAt (F n) (F' n x) x := by
    intro n x _
    have h1 : HasDerivAt (fun y : ℝ => y ^ (2 * n + m + 1)) (((2 * n + m + 1 : ℕ) : ℝ) * x ^ (2 * n + m)) x :=
      hasDerivAt_pow (2 * n + m + 1) x
    have h2 := (h1.const_mul (c n * q ^ n)).div_const ((2 * n + (m + 1)).factorial : ℝ)
    refine h2.congr_deriv ?_
    dsimp only [F']
    have e : 2 * n + (m + 1) = (2 * n + m) + 1 := by omega
    rw [e, Nat.factorial_succ]
    push_cast; field_simp
  have hF'_le : ∀ n x, x ∈ Ioo (-R) R → ‖F' n x‖ ≤ bound n := by
    intro n x hx
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_pos (hpos n), abs_of_pos (by positivity : (0 : ℝ) < ((2 * n + m).factorial : ℝ))]
    have hxR : |x| ≤ R := (abs_lt.mpr ⟨hx.1, hx.2⟩).le
    have hpow : |x| ^ (2 * n + m) ≤ R ^ (2 * n + m) := pow_le_pow_left₀ (abs_nonneg _) hxR _
    have hRpow : R ^ (2 * n + m) = R ^ m * (R ^ 2) ^ n := by rw [pow_add, pow_mul]; ring
    rw [mul_pow]
    calc c n * |q| ^ n * |x| ^ (2 * n + m) / ((2 * n + m).factorial : ℝ)
        ≤ c n * |q| ^ n * R ^ (2 * n + m) / ((2 * n + m).factorial : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (mul_nonneg (hpos n).le (by positivity))) (by positivity)
      _ = R ^ m * (c n * (|q| ^ n * (R ^ 2) ^ n) / ((2 * n + m).factorial : ℝ)) := by rw [hRpow]; ring
  have hts := hasDerivAt_tsum_of_isPreconnected hbound_sum isOpen_Ioo isPreconnected_Ioo
    hF_deriv hF'_le (show (0 : ℝ) ∈ Ioo (-R) R from ⟨by linarith, by linarith⟩) hF_sum
    (show s ∈ Ioo (-R) R from ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩)
  have hFeq : ∀ x, (∑' n, F n x) = x ^ (m + 1) * weberSeries c (m + 1) (q * x ^ 2) := fun x => by
    rw [weberSeries, ← tsum_mul_left]
    congr 1; ext n; dsimp only [F]
    rw [mul_pow, ← pow_mul]
    have hpow : x ^ (2 * n + m + 1) = x ^ (m + 1) * x ^ (2 * n) := by rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  have hF'eq : (∑' n, F' n s) = s ^ m * weberSeries c m (q * s ^ 2) := by
    rw [weberSeries, ← tsum_mul_left]
    congr 1; ext n; dsimp only [F']
    rw [mul_pow, ← pow_mul]
    have hpow : s ^ (2 * n + m) = s ^ m * s ^ (2 * n) := by rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  rw [hF'eq] at hts
  exact hts.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (hFeq x).symm)

/-- Second-order ODE identity for `y(s) = s^{m+2} * weberSeries c (m+2) (q * s^2)`:
`y'' - q * y = s^m * ∑' n, (c n - c (n-1)) * (q * s^2)^n / (2n + m)!`. -/
lemma forcedODE_pow_mul_weberSeries {c : ℕ → ℝ} {M : ℝ} (hpos : ∀ n, 0 < c n)
    (hratio : ∀ n, c (n + 1) ≤ M * c n) (m : ℕ) (q : ℝ) :
    ForcedODE (fun _ => q)
      (fun s => s ^ m * weberSeries (fun n => match n with | 0 => c 0 | k + 1 => c (k + 1) - c k) m (q * s ^ 2))
      (fun s => s ^ (m + 2) * weberSeries c (m + 2) (q * s ^ 2))
      (fun s => s ^ (m + 1) * weberSeries c (m + 1) (q * s ^ 2)) := by
  intro s
  refine ⟨hasDerivAt_pow_mul_weberSeries hpos hratio (m + 1) q s, ?_⟩
  refine (hasDerivAt_pow_mul_weberSeries hpos hratio m q s).congr_deriv ?_
  -- `s^m * weberSeries c m (q s^2) = q * s^(m+2) * weberSeries c (m+2) (q s^2) + s^m * weberSeries (Δc) m (q s^2)`
  have hsA := (weberSeries_summable hpos hratio m (q * s ^ 2)).mul_left (s ^ m)
  have hsB := (weberSeries_summable hpos hratio (m + 2) (q * s ^ 2)).mul_left (q * s ^ (m + 2))
  let gB : ℕ → ℝ := fun k => match k with
    | 0 => 0
    | n + 1 => s ^ m * (c n * (q * s ^ 2) ^ (n + 1) / ((2 * (n + 1) + m).factorial : ℝ))
  have hgB_eq : ∀ n : ℕ, gB (n + 1) = q * s ^ (m + 2) *
      (c n * (q * s ^ 2) ^ n / ((2 * n + (m + 2)).factorial : ℝ)) := by
    intro n; dsimp only [gB]
    have e : 2 * (n + 1) + m = 2 * n + (m + 2) := by omega
    rw [e]; ring
  have hsB' : Summable gB := (summable_nat_add_iff 1).mp (hsB.congr fun n => (hgB_eq n).symm)
  have htsumB : q * (s ^ (m + 2) * weberSeries c (m + 2) (q * s ^ 2)) = ∑' k : ℕ, gB k := by
    rw [← mul_assoc, weberSeries, ← tsum_mul_left, hsB'.tsum_eq_zero_add, show gB 0 = 0 from rfl, zero_add]
    congr 1; ext n; exact (hgB_eq n).symm
  have hsD : Summable (fun k : ℕ => s ^ m * ((match k with | 0 => c 0 | n + 1 => c (n + 1) - c n) *
      (q * s ^ 2) ^ k / ((2 * k + m).factorial : ℝ))) := by
    refine (hsA.sub hsB').congr fun k => ?_
    cases k with
    | zero => dsimp only [gB]; ring
    | succ n => dsimp only [gB]; ring
  rw [htsumB]
  unfold weberSeries
  dsimp only
  rw [← tsum_mul_left, ← tsum_mul_left, ← hsB'.tsum_add hsD]
  congr 1; ext k
  cases k with
  | zero => dsimp only [gB]; ring
  | succ n => dsimp only [gB]; ring

/-! ### Section 2: Exact `C^∞` `FlowSol` for the PC ladder -/

/-- Sequence `c₁(n) = (n + 1)²` for `u₁` (`c₁(n) - c₁(n-1) = 2n + 1`). -/
def pcSeq1 (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2

/-- Sequence `c₂a(n) = (n + 1)(n + 2)(4n + 3) / 3` for the `s² A(s) / 4` part of `u₂`. -/
def pcSeq2a (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * (4 * (n : ℝ) + 3) / 3

/-- Sequence `c₂b(n) = ∑_{j=0}^n (2j + 4)(j + 1)²` for the `(Z/2) s u₁(s)` part of `u₂`. -/
def pcSeq2b (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) + 4) * ((j + 1 : ℕ) : ℝ) ^ 2

lemma pcSeq1_pos (n : ℕ) : 0 < pcSeq1 n := by unfold pcSeq1; positivity
lemma pcSeq1_ratio (n : ℕ) : pcSeq1 (n + 1) ≤ 4 * pcSeq1 n := by
  unfold pcSeq1; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma pcSeq2a_pos (n : ℕ) : 0 < pcSeq2a n := by unfold pcSeq2a; positivity
lemma pcSeq2a_ratio (n : ℕ) : pcSeq2a (n + 1) ≤ 12 * pcSeq2a n := by
  unfold pcSeq2a; push_cast
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [sq_nonneg (n : ℝ)]

lemma pcSeq2b_pos (n : ℕ) : 0 < pcSeq2b n := by
  unfold pcSeq2b
  rw [Finset.sum_range_succ]
  have h1 : 0 ≤ ∑ j ∈ Finset.range n, (2 * (j : ℝ) + 4) * ((j + 1 : ℕ) : ℝ) ^ 2 :=
    Finset.sum_nonneg fun j _ => by positivity
  have h2 : 0 < (2 * (n : ℝ) + 4) * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  linarith

lemma pcSeq2b_ratio (n : ℕ) : pcSeq2b (n + 1) ≤ 10 * pcSeq2b n := by
  unfold pcSeq2b
  rw [Finset.sum_range_succ (n := n + 1)]
  have hge : (2 * (n : ℝ) + 4) * ((n + 1 : ℕ) : ℝ) ^ 2 ≤
      ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) + 4) * ((j + 1 : ℕ) : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun j : ℕ => (2 * (j : ℝ) + 4) * ((j + 1 : ℕ) : ℝ) ^ 2)
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hterm : (2 * ((n + 1 : ℕ) : ℝ) + 4) * (((n + 1) + 1 : ℕ) : ℝ) ^ 2 ≤
      9 * ((2 * (n : ℝ) + 4) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    push_cast
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : 2 * ((n : ℝ) + 1) + 4 ≤ 2 * (2 * (n : ℝ) + 4) := by linarith
    have h3 : ((n : ℝ) + 1 + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith
    have h13 := mul_le_mul h1 h3 (by positivity) (by positivity)
    linarith [show (0 : ℝ) ≤ (2 * (n : ℝ) + 4) * ((n : ℝ) + 1) ^ 2 by positivity]
  linarith

/-- First-order flow coefficient `u₁(q, Z, s)` solving `u₁'' - q u₁ = (Z/2) s weberFlowA q s`. -/
def pcFlowU1 (q Z s : ℝ) : ℝ := (Z / 2) * (s ^ 3 * weberSeries pcSeq1 3 (q * s ^ 2))

/-- Derivative `u₁'(q, Z, s)`. -/
def pcFlowU1' (q Z s : ℝ) : ℝ := (Z / 2) * (s ^ 2 * weberSeries pcSeq1 2 (q * s ^ 2))

/-- Second-order flow coefficient `u₂^{(0)}(q, Z, s)` at `μ₂ = 0`. -/
def pcFlowU2Zero (q Z s : ℝ) : ℝ :=
  (1 / 4) * (s ^ 4 * weberSeries pcSeq2a 4 (q * s ^ 2)) +
  (Z ^ 2 / 4) * (s ^ 6 * weberSeries pcSeq2b 6 (q * s ^ 2))

/-- Derivative `(u₂^{(0)})'(q, Z, s)`. -/
def pcFlowU2Zero' (q Z s : ℝ) : ℝ :=
  (1 / 4) * (s ^ 3 * weberSeries pcSeq2a 3 (q * s ^ 2)) +
  (Z ^ 2 / 4) * (s ^ 5 * weberSeries pcSeq2b 5 (q * s ^ 2))

lemma pcFlowU1_contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : Fin 3 → ℝ => pcFlowU1 (x 0) (x 1) (x 2)) := by
  unfold pcFlowU1
  have h0 : ContDiff ℝ n (fun x : Fin 3 → ℝ => x 0) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
  have h1 : ContDiff ℝ n (fun x : Fin 3 → ℝ => x 1) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
  have h2 : ContDiff ℝ n (fun x : Fin 3 → ℝ => x 2) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2
  exact (h1.div_const 2).mul ((h2.pow 3).mul ((weberSeries_contDiff pcSeq1_pos pcSeq1_ratio 3).comp (h0.mul (h2.pow 2))))

lemma pcFlowU1'_contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : Fin 3 → ℝ => pcFlowU1' (x 0) (x 1) (x 2)) := by
  unfold pcFlowU1'
  have h0 : ContDiff ℝ n (fun x : Fin 3 → ℝ => x 0) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
  have h1 : ContDiff ℝ n (fun x : Fin 3 → ℝ => x 1) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
  have h2 : ContDiff ℝ n (fun x : Fin 3 → ℝ => x 2) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2
  exact (h1.div_const 2).mul ((h2.pow 2).mul ((weberSeries_contDiff pcSeq1_pos pcSeq1_ratio 2).comp (h0.mul (h2.pow 2))))

lemma pcFlowU2Zero_contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : Fin 3 → ℝ => pcFlowU2Zero (x 0) (x 1) (x 2)) := by
  unfold pcFlowU2Zero
  have h0 : ContDiff ℝ n (fun x : Fin 3 → ℝ => x 0) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
  have h1 : ContDiff ℝ n (fun x : Fin 3 → ℝ => x 1) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
  have h2 : ContDiff ℝ n (fun x : Fin 3 → ℝ => x 2) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2
  exact (contDiff_const.mul ((h2.pow 4).mul ((weberSeries_contDiff pcSeq2a_pos pcSeq2a_ratio 4).comp (h0.mul (h2.pow 2))))).add
    (((h1.pow 2).div_const 4).mul ((h2.pow 6).mul ((weberSeries_contDiff pcSeq2b_pos pcSeq2b_ratio 6).comp (h0.mul (h2.pow 2)))))

/-- Exact shift solution: `v₂(s) = (1/2) s weberFlowB q s` solves `v₂'' - q v₂ = weberFlowA q s`
with `v₂(0) = v₂'(0) = 0` (`eq:cha-mushift`). -/
lemma weberFlow_shift_ode (q : ℝ) :
    ForcedODE (fun _ => q) (weberFlowA q)
      (fun s => (1 / 2) * s * weberFlowB q s)
      (fun s => (1 / 2) * (weberFlowB q s + s * weberFlowA q s)) := by
  intro s
  have hA := (weberFlow_hasDerivAt q s).1
  have hB := (weberFlow_hasDerivAt q s).2
  refine ⟨?_, ?_⟩
  · have h1 := ((hasDerivAt_id s).const_mul (1 / 2 : ℝ)).mul hB
    refine h1.congr_deriv ?_; dsimp only [_root_.id]; ring
  · have h2 := (hB.add ((hasDerivAt_id s).mul hA)).const_mul (1 / 2 : ℝ)
    refine h2.congr_deriv ?_; dsimp only [_root_.id]; ring

/-- **Exact `FlowSol` for the PC ladder** (`qWeb Z (μ₀ + h² μ₂) h`):
`u₀ = weberFlowA q`, `u₁ = pcFlowU1 q Z`, `u₂ = pcFlowU2Zero q Z - μ₂ * ((1/2) s weberFlowB q s)`. -/
theorem pcFlowSol_exact (q Z μ2 : ℝ) :
    FlowSol q 0 (-μ2) (Z / 2) 0 1 0
      (weberFlowA q) (fun s => q * weberFlowB q s)
      (pcFlowU1 q Z) (pcFlowU1' q Z)
      (fun s => pcFlowU2Zero q Z s - μ2 * ((1 / 2) * s * weberFlowB q s))
      (fun s => pcFlowU2Zero' q Z s - μ2 * ((1 / 2) * (weberFlowB q s + s * weberFlowA q s))) := by
  have hA_ser : ∀ s, weberFlowA q s = weberSeries (fun _ => 1) 0 (q * s ^ 2) := fun s => by
    unfold weberFlowA weberF1 weberSeries; simp
  have hu0 : ForcedODE (fun _ => q) (fun _ => 0) (weberFlowA q) (fun s => q * weberFlowB q s) := fun s =>
    ⟨(weberFlow_hasDerivAt q s).1, by simpa using (weberFlow_hasDerivAt q s).2.const_mul q⟩
  have hu1 : ForcedODE (fun _ => q) (fun s => (0 + Z / 2 * s) * weberFlowA q s) (pcFlowU1 q Z) (pcFlowU1' q Z) := by
    have hbase := forcedODE_pow_mul_weberSeries pcSeq1_pos pcSeq1_ratio 1 q
    intro s
    obtain ⟨h1, h2⟩ := hbase s
    refine ⟨h1.const_mul (Z / 2), (h2.const_mul (Z / 2)).congr_deriv ?_⟩
    have hdiff : weberSeries (fun n => match n with | 0 => pcSeq1 0 | k + 1 => pcSeq1 (k + 1) - pcSeq1 k) 1 (q * s ^ 2) =
        weberFlowA q s := by
      rw [hA_ser s]; unfold weberSeries; congr 1; ext n
      cases n with
      | zero => simp [pcSeq1]
      | succ k =>
        have e : pcSeq1 (k + 1) - pcSeq1 k = ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
          unfold pcSeq1; push_cast; ring
        have hfac : ((2 * (k + 1) + 1).factorial : ℝ) = ((2 * (k + 1) + 1 : ℕ) : ℝ) * ((2 * (k + 1)).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        dsimp only; rw [e, hfac]; field_simp; simp
    dsimp only; rw [hdiff]; unfold pcFlowU1; ring
  have hu2a := forcedODE_pow_mul_weberSeries pcSeq2a_pos pcSeq2a_ratio 2 q
  have hu2b := forcedODE_pow_mul_weberSeries pcSeq2b_pos pcSeq2b_ratio 4 q
  have hsh := weberFlow_shift_ode q
  have hu2 : ForcedODE (fun _ => q)
      (fun s => (0 + Z / 2 * s) * pcFlowU1 q Z s + (-μ2 + 0 * s + s ^ 2 / 4) * weberFlowA q s)
      (fun s => pcFlowU2Zero q Z s - μ2 * ((1 / 2) * s * weberFlowB q s))
      (fun s => pcFlowU2Zero' q Z s - μ2 * ((1 / 2) * (weberFlowB q s + s * weberFlowA q s))) := by
    intro s
    obtain ⟨ha1, ha2⟩ := hu2a s
    obtain ⟨hb1, hb2⟩ := hu2b s
    obtain ⟨hs1, hs2⟩ := hsh s
    refine ⟨((ha1.const_mul (1 / 4)).add (hb1.const_mul (Z ^ 2 / 4))).sub (hs1.const_mul μ2),
      (((ha2.const_mul (1 / 4)).add (hb2.const_mul (Z ^ 2 / 4))).sub (hs2.const_mul μ2)).congr_deriv ?_⟩
    have hda : weberSeries (fun n => match n with | 0 => pcSeq2a 0 | k + 1 => pcSeq2a (k + 1) - pcSeq2a k) 2 (q * s ^ 2) =
        weberFlowA q s := by
      rw [hA_ser s]; unfold weberSeries; congr 1; ext n
      cases n with
      | zero => simp [pcSeq2a]
      | succ k =>
        have e : pcSeq2a (k + 1) - pcSeq2a k = ((2 * (k + 1) + 2 : ℕ) : ℝ) * ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
          unfold pcSeq2a; push_cast; ring
        have hfac : ((2 * (k + 1) + 2).factorial : ℝ) =
            ((2 * (k + 1) + 2 : ℕ) : ℝ) * ((2 * (k + 1) + 1 : ℕ) : ℝ) * ((2 * (k + 1)).factorial : ℝ) := by
          rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        dsimp only; rw [e, hfac]; field_simp; simp
    have hdb : weberSeries (fun n => match n with | 0 => pcSeq2b 0 | k + 1 => pcSeq2b (k + 1) - pcSeq2b k) 4 (q * s ^ 2) =
        weberSeries pcSeq1 3 (q * s ^ 2) := by
      unfold weberSeries; congr 1; ext n
      cases n with
      | zero => simp [pcSeq2b, pcSeq1]; norm_num
      | succ k =>
        have e : pcSeq2b (k + 1) - pcSeq2b k = ((2 * (k + 1) + 4 : ℕ) : ℝ) * pcSeq1 (k + 1) := by
          unfold pcSeq2b pcSeq1; rw [Finset.sum_range_succ (n := k + 1)]; push_cast; ring
        have hfac : ((2 * (k + 1) + 4).factorial : ℝ) =
            ((2 * (k + 1) + 4 : ℕ) : ℝ) * ((2 * (k + 1) + 3).factorial : ℝ) := by
          rw [show 2 * (k + 1) + 4 = (2 * (k + 1) + 3) + 1 by omega, Nat.factorial_succ]; push_cast; ring
        dsimp only; rw [e, hfac]; field_simp
    dsimp only; rw [hda, hdb]; unfold pcFlowU1 pcFlowU2Zero; ring
  exact ⟨hu0, weberFlowA_zero q, by simp [weberFlowB_zero],
    hu1, by simp [pcFlowU1], by simp [pcFlowU1'],
    hu2, by simp [pcFlowU2Zero, weberFlowB_zero], by simp [pcFlowU2Zero', weberFlowB_zero]⟩

/-! ### Section 3: Exact `h^2` coefficient of `pcPiP_{0,0}` and `defectRow ... 0` (`eq:cha-mushift`) -/

/-- Exact `h^1` coefficient of `pcPiP ζ (fun h => μ0 + h^2 * μ2) u h 0 0`. -/
def pcPiPCoeff1 (q z z1 z2 : ℝ) : ℝ :=
  (1 / 2) * z2 * (q * weberFlowB q z1) + pcFlowU1 q z z1

/-- Exact `h^2` coefficient of `pcPiP ζ (fun _ => μ0) u h 0 0` (at `μ2 = 0`). -/
def pcPiPCoeff2Zero (q z z1 z2 z3 : ℝ) : ℝ :=
  (1 / 6) * z3 * (q * weberFlowB q z1) + (1 / 8) * z2 ^ 2 * (q * weberFlowA q z1) +
    (1 / 2) * z2 * pcFlowU1' q z z1 + pcFlowU2Zero q z z1

/-- Exact `h^2` coefficient of `defectRow ... 0` at `μ2 = 0` (`A_2^{kn}` of `eq:cha-mushift`). -/
def pcDefectA2Zero (p0 p0' p0'' p2 q2 g g' g'' z z1 z2 z3 μ0 : ℝ) : ℝ :=
  let q := z ^ 2 / 4 - μ0
  let c0 := weberFlowA q z1
  let c1 := pcPiPCoeff1 q z z1 z2
  let c2 := pcPiPCoeff2Zero q z z1 z2 z3
  2 * (((1 / 8) * p0'' + p2) * g * c0 + (1 / 2) * p0' * g' * c0 + (1 / 2) * p0' * g * c1 +
    p0 * ((1 / 2) * g'' * c0 + g' * c1 + g * c2)) - q2 * g

/-- Pointwise order-3 Taylor expansion at `h = 0`: `f(h) = a₀ + a₁ h + a₂ h² + O(|h|³)`. -/
def IsO3 (f : ℝ → ℝ) (a0 a1 a2 : ℝ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ → |f h - (a0 + a1 * h + a2 * h ^ 2)| ≤ C * |h| ^ 3

lemma IsO3.congr {f g : ℝ → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (hf : IsO3 f a0 a1 a2)
    (hfg : ∀ h, f h = g h) (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) : IsO3 g b0 b1 b2 := by
  subst h0; subst h1; subst h2
  obtain ⟨C, δ, hδ, H⟩ := hf
  exact ⟨C, δ, hδ, fun h hh => by rw [← hfg h]; exact H h hh⟩

lemma IsO3.add {f g : ℝ → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (hf : IsO3 f a0 a1 a2) (hg : IsO3 g b0 b1 b2) :
    IsO3 (fun h => f h + g h) (a0 + b0) (a1 + b1) (a2 + b2) := by
  obtain ⟨Cf, df, hdf, Hf⟩ := hf
  obtain ⟨Cg, dg, hdg, Hg⟩ := hg
  refine ⟨Cf + Cg, min df dg, lt_min hdf hdg, fun h hh => ?_⟩
  have h1 := Hf h (lt_of_lt_of_le hh (min_le_left _ _))
  have h2 := Hg h (lt_of_lt_of_le hh (min_le_right _ _))
  have e : f h + g h - (a0 + b0 + (a1 + b1) * h + (a2 + b2) * h ^ 2) =
      (f h - (a0 + a1 * h + a2 * h ^ 2)) + (g h - (b0 + b1 * h + b2 * h ^ 2)) := by ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ Cf * |h| ^ 3 + Cg * |h| ^ 3 := add_le_add h1 h2
    _ = (Cf + Cg) * |h| ^ 3 := by ring

lemma IsO3.sub {f g : ℝ → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (hf : IsO3 f a0 a1 a2) (hg : IsO3 g b0 b1 b2) :
    IsO3 (fun h => f h - g h) (a0 - b0) (a1 - b1) (a2 - b2) := by
  obtain ⟨Cf, df, hdf, Hf⟩ := hf
  obtain ⟨Cg, dg, hdg, Hg⟩ := hg
  refine ⟨Cf + Cg, min df dg, lt_min hdf hdg, fun h hh => ?_⟩
  have h1 := Hf h (lt_of_lt_of_le hh (min_le_left _ _))
  have h2 := Hg h (lt_of_lt_of_le hh (min_le_right _ _))
  have e : f h - g h - (a0 - b0 + (a1 - b1) * h + (a2 - b2) * h ^ 2) =
      (f h - (a0 + a1 * h + a2 * h ^ 2)) - (g h - (b0 + b1 * h + b2 * h ^ 2)) := by ring
  rw [e]
  calc _ ≤ _ := abs_sub _ _
    _ ≤ Cf * |h| ^ 3 + Cg * |h| ^ 3 := add_le_add h1 h2
    _ = (Cf + Cg) * |h| ^ 3 := by ring

lemma IsO3.mul {f g : ℝ → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (hf : IsO3 f a0 a1 a2) (hg : IsO3 g b0 b1 b2) :
    IsO3 (fun h => f h * g h) (a0 * b0) (a0 * b1 + a1 * b0) (a0 * b2 + a1 * b1 + a2 * b0) := by
  obtain ⟨Cf, df, hdf, Hf⟩ := hf
  obtain ⟨Cg, dg, hdg, Hg⟩ := hg
  set d := min (min df dg) 1
  have hd : 0 < d := lt_min (lt_min hdf hdg) one_pos
  set Bf := |a0| + |a1| + |a2| + |Cf|
  set Bg := |b0| + |b1| + |b2| + |Cg|
  refine ⟨|Cf| * Bg + Bf * |Cg| + |a1 * b2 + a2 * b1| + |a2 * b2|, d, hd, fun h hh => ?_⟩
  have h1 := Hf h (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _)))
  have h2 := Hg h (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _)))
  have hh1 : |h| ≤ 1 := (lt_of_lt_of_le hh (min_le_right _ _)).le
  set pf := a0 + a1 * h + a2 * h ^ 2
  set pg := b0 + b1 * h + b2 * h ^ 2
  set rf := f h - pf
  set rg := g h - pg
  have hrf : |rf| ≤ |Cf| * |h| ^ 3 := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hrg : |rg| ≤ |Cg| * |h| ^ 3 := h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hpf : |pf| ≤ Bf := by
    have hsq : |h| ^ 2 ≤ 1 := by nlinarith [abs_nonneg h]
    calc |a0 + a1 * h + a2 * h ^ 2| ≤ |a0 + a1 * h| + |a2 * h ^ 2| := abs_add_le _ _
      _ ≤ (|a0| + |a1 * h|) + |a2 * h ^ 2| := add_le_add (abs_add_le _ _) le_rfl
      _ = |a0| + |a1| * |h| + |a2| * |h| ^ 2 := by rw [abs_mul, abs_mul, abs_pow]
      _ ≤ |a0| + |a1| * 1 + |a2| * 1 := by nlinarith [abs_nonneg a1, abs_nonneg a2]
      _ ≤ Bf := by linarith [abs_nonneg Cf]
  have hgb : |g h| ≤ Bg := by
    have hsq : |h| ^ 2 ≤ 1 := by nlinarith [abs_nonneg h]
    have hcb : |h| ^ 3 ≤ 1 := by nlinarith [abs_nonneg h]
    have hpg : |pg| ≤ |b0| + |b1| + |b2| := by
      calc |b0 + b1 * h + b2 * h ^ 2| ≤ |b0 + b1 * h| + |b2 * h ^ 2| := abs_add_le _ _
        _ ≤ (|b0| + |b1 * h|) + |b2 * h ^ 2| := add_le_add (abs_add_le _ _) le_rfl
        _ = |b0| + |b1| * |h| + |b2| * |h| ^ 2 := by rw [abs_mul, abs_mul, abs_pow]
        _ ≤ |b0| + |b1| * 1 + |b2| * 1 := by nlinarith [abs_nonneg b1, abs_nonneg b2]
        _ = _ := by ring
    calc |g h| = |pg + rg| := by congr 1; dsimp only [rg]; ring
      _ ≤ |pg| + |rg| := abs_add_le _ _
      _ ≤ (|b0| + |b1| + |b2|) + |Cg| * |h| ^ 3 := add_le_add hpg hrg
      _ ≤ Bg := by nlinarith [abs_nonneg Cg]
  have e : f h * g h - (a0 * b0 + (a0 * b1 + a1 * b0) * h + (a0 * b2 + a1 * b1 + a2 * b0) * h ^ 2) =
      rf * g h + pf * rg + (a1 * b2 + a2 * b1) * h ^ 3 + (a2 * b2) * h ^ 4 := by
    dsimp only [rf, rg, pf, pg]; ring
  rw [e]
  have ht1 : |rf * g h| ≤ |Cf| * Bg * |h| ^ 3 := by
    rw [abs_mul]
    calc |rf| * |g h| ≤ (|Cf| * |h| ^ 3) * Bg := mul_le_mul hrf hgb (abs_nonneg _) (by positivity)
      _ = |Cf| * Bg * |h| ^ 3 := by ring
  have ht2 : |pf * rg| ≤ Bf * |Cg| * |h| ^ 3 := by
    rw [abs_mul]
    calc |pf| * |rg| ≤ Bf * (|Cg| * |h| ^ 3) := mul_le_mul hpf hrg (abs_nonneg _) (by positivity)
      _ = Bf * |Cg| * |h| ^ 3 := by ring
  have ht3 : |(a1 * b2 + a2 * b1) * h ^ 3| = |a1 * b2 + a2 * b1| * |h| ^ 3 := by rw [abs_mul, abs_pow]
  have ht4 : |(a2 * b2) * h ^ 4| ≤ |a2 * b2| * |h| ^ 3 := by
    rw [abs_mul, abs_pow]
    have h4 : |h| ^ 4 ≤ |h| ^ 3 := by
      have : |h| ^ 4 = |h| ^ 3 * |h| := by ring
      rw [this]; nlinarith [pow_nonneg (abs_nonneg h) 3]
    exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
  calc |rf * g h + pf * rg + (a1 * b2 + a2 * b1) * h ^ 3 + a2 * b2 * h ^ 4|
      ≤ |rf * g h + pf * rg + (a1 * b2 + a2 * b1) * h ^ 3| + |a2 * b2 * h ^ 4| := abs_add_le _ _
    _ ≤ (|rf * g h + pf * rg| + |(a1 * b2 + a2 * b1) * h ^ 3|) + |a2 * b2 * h ^ 4| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((|rf * g h| + |pf * rg|) + |(a1 * b2 + a2 * b1) * h ^ 3|) + |a2 * b2 * h ^ 4| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ ((|Cf| * Bg * |h| ^ 3 + Bf * |Cg| * |h| ^ 3) + |a1 * b2 + a2 * b1| * |h| ^ 3) + |a2 * b2| * |h| ^ 3 := by
        linarith
    _ = _ := by ring

lemma IsO3.neg_h {f : ℝ → ℝ} {a0 a1 a2 : ℝ} (hf : IsO3 f a0 a1 a2) :
    IsO3 (fun h => f (-h)) a0 (-a1) a2 := by
  obtain ⟨C, δ, hδ, H⟩ := hf
  refine ⟨C, δ, hδ, fun h hh => ?_⟩
  have h1 := H (-h) (by rwa [abs_neg])
  rw [abs_neg] at h1
  convert h1 using 2; ring

lemma isO3_poly (a0 a1 a2 : ℝ) : IsO3 (fun h => a0 + a1 * h + a2 * h ^ 2) a0 a1 a2 :=
  ⟨0, 1, one_pos, fun h _ => by simp⟩

lemma isO3_contDiffAt3 {f : ℝ → ℝ} {u : ℝ} (hf : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) f u) (c : ℝ) :
    IsO3 (fun h => f (u + c * h)) (f u) (c * deriv f u) (c ^ 2 / 2 * deriv^[2] f u) := by
  obtain ⟨r, hr, hcd⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by simp : ((3 : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞)))
  have hI : ∀ v ∈ Icc (u - r / 2) (u + r / 2), ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) f v := fun v hv =>
    hcd (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2]))
  obtain ⟨B, hB0, hB⟩ := exists_bsb_of_bsmoothOn (bsmoothOn_of_contDiffAt (N := 3) isCompact_Icc hI)
  have hδ : 0 < (r / 4) / (|c| + 1) := by positivity
  refine ⟨B * |c| ^ 3, (r / 4) / (|c| + 1), hδ, fun h hh => ?_⟩
  have hch : |c * h| ≤ r / 4 := by
    rw [abs_mul]
    have h1 : |h| * (|c| + 1) < r / 4 := (lt_div_iff₀ (by positivity)).mp hh
    nlinarith [abs_nonneg h, abs_nonneg c]
  have ht := taylor_bsb (L := u - r / 2) (R := u + r / 2) (a' := u - r / 4) (b' := u + r / 4)
    (by linarith) (by linarith) hB0 hB u ⟨by linarith, by linarith⟩ (c * h)
    (hch.trans (le_min (by linarith) (by linarith)))
  simp only [tay, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_zero, id_eq,
    Function.iterate_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, pow_one, div_one] at ht
  have heq : f u + deriv f u * (c * h) + deriv^[2] f u / 2 * (c * h) ^ 2 =
      f u + c * deriv f u * h + c ^ 2 / 2 * deriv^[2] f u * h ^ 2 := by ring
  rw [← heq]
  rw [abs_mul, mul_pow] at ht
  calc _ ≤ B * (|c| ^ 3 * |h| ^ 3) := by convert ht using 2 <;> ring
    _ = B * |c| ^ 3 * |h| ^ 3 := by ring

lemma isO3_pcStepUp {ζ : ℝ → ℝ} {u : ℝ} (hζ : ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) ζ u) :
    IsO3 (fun h => pcStepUp ζ u h) (deriv ζ u) (deriv^[2] ζ u / 2) (deriv^[3] ζ u / 6) := by
  obtain ⟨r, hr, hcd⟩ := Metric.mem_nhds_iff.mp (hζ.eventually (by simp : ((4 : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞)))
  have hI : ∀ v ∈ Icc (u - r / 2) (u + r / 2), ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) ζ v := fun v hv =>
    hcd (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2]))
  obtain ⟨B, hB0, hB⟩ := exists_bsb_of_bsmoothOn (bsmoothOn_of_contDiffAt (N := 4) isCompact_Icc hI)
  refine ⟨B, r / 4, by linarith, fun h hh => ?_⟩
  by_cases h0 : h = 0
  · subst h0; simp [pcStepUp]
  · unfold pcStepUp; simp only [h0, ↓reduceIte]
    have ht := taylor_bsb (L := u - r / 2) (R := u + r / 2) (a' := u - r / 4) (b' := u + r / 4)
      (by linarith) (by linarith) hB0 hB u ⟨by linarith, by linarith⟩ h
      (hh.le.trans (le_min (by linarith) (by linarith)))
    simp only [tay, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_zero, id_eq,
      Function.iterate_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, div_one] at ht
    have hfact3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [hfact3] at ht
    have hdiv : (ζ (u + h) - ζ u) / h - (deriv ζ u + deriv^[2] ζ u / 2 * h + deriv^[3] ζ u / 6 * h ^ 2) =
        (ζ (u + h) - (ζ u + deriv ζ u * h + deriv^[2] ζ u / 2 * h ^ 2 + deriv^[3] ζ u / 6 * h ^ 3)) / h := by
      field_simp [h0]; ring
    rw [hdiv, abs_div, div_le_iff₀ (abs_pos.mpr h0)]
    calc _ ≤ B * |h| ^ 4 := by convert ht using 2; ring
      _ = B * |h| ^ 3 * |h| := by ring

/-- **Pointwise `O(|h|^3)` Taylor expansion of `pcPiP ζ (fun h => μ0 + h^2 * μ2) u h 0 0`**
at a single point `u` where `ζ` is `C^4` (`flow_expansion_bound` + `weber_taylor_entries`). -/
theorem pcPiP_taylor_00 {ζ : ℝ → ℝ} {μ0 μ2 u : ℝ}
    (hζ : ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) ζ u) :
    IsO3 (fun h => pcPiP ζ (fun h => μ0 + h ^ 2 * μ2) u h 0 0)
      (weberFlowA (ζ u ^ 2 / 4 - μ0) (deriv ζ u))
      (pcPiPCoeff1 (ζ u ^ 2 / 4 - μ0) (ζ u) (deriv ζ u) (deriv^[2] ζ u))
      (pcPiPCoeff2Zero (ζ u ^ 2 / 4 - μ0) (ζ u) (deriv ζ u) (deriv^[2] ζ u) (deriv^[3] ζ u) -
        μ2 * ((1 / 2) * deriv ζ u * weberFlowB (ζ u ^ 2 / 4 - μ0) (deriv ζ u))) := by
  set z := ζ u
  set z1 := deriv ζ u
  set z2 := deriv^[2] ζ u
  set z3 := deriv^[3] ζ u
  set q := z ^ 2 / 4 - μ0
  -- Step 1: `wFlow z (μ0 + h^2 * μ2) h z1 0 0` and `1 0` via `flow_expansion_bound`
  set M : ℝ := max (max |q| |μ2|) (|z / 2| + 1)
  have hM0 : 0 ≤ M := le_trans (by positivity : (0 : ℝ) ≤ |z / 2| + 1) (le_max_right _ _)
  set S0 : ℝ := |z1| + 1
  have hS0 : 0 ≤ S0 := by positivity
  have hbd_ex : ∃ G : ℝ, 0 ≤ G ∧ ∀ s, |s| ≤ S0 →
      |weberFlowA q s| ≤ G ∧ |q * weberFlowB q s| ≤ G ∧
      |pcFlowU1 q z s| ≤ G ∧ |pcFlowU1' q z s| ≤ G ∧
      |pcFlowU2Zero q z s - μ2 * ((1 / 2) * s * weberFlowB q s)| ≤ G ∧
      |pcFlowU2Zero' q z s - μ2 * ((1 / 2) * (weberFlowB q s + s * weberFlowA q s))| ≤ G := by
    have hcont : Continuous (fun s => |weberFlowA q s| + |q * weberFlowB q s| + |pcFlowU1 q z s| +
        |pcFlowU1' q z s| + |pcFlowU2Zero q z s - μ2 * ((1 / 2) * s * weberFlowB q s)| +
        |pcFlowU2Zero' q z s - μ2 * ((1 / 2) * (weberFlowB q s + s * weberFlowA q s))|) := by
      have hA : Continuous (weberFlowA q) := by unfold weberFlowA; exact weberF1_continuous.comp (by fun_prop)
      have hB : Continuous (weberFlowB q) := by unfold weberFlowB; exact continuous_id.mul (weberF2_continuous.comp (by fun_prop))
      have hU1 : Continuous (pcFlowU1 q z) := by
        unfold pcFlowU1
        exact continuous_const.mul ((continuous_pow 3).mul
          ((weberSeries_contDiff pcSeq1_pos pcSeq1_ratio 3 (n := 0)).continuous.comp (by fun_prop)))
      have hU1' : Continuous (pcFlowU1' q z) := by
        unfold pcFlowU1'
        exact continuous_const.mul ((continuous_pow 2).mul
          ((weberSeries_contDiff pcSeq1_pos pcSeq1_ratio 2 (n := 0)).continuous.comp (by fun_prop)))
      have hU2 : Continuous (pcFlowU2Zero q z) := by
        unfold pcFlowU2Zero
        exact (continuous_const.mul ((continuous_pow 4).mul
          ((weberSeries_contDiff pcSeq2a_pos pcSeq2a_ratio 4 (n := 0)).continuous.comp (by fun_prop)))).add
          (continuous_const.mul ((continuous_pow 6).mul
            ((weberSeries_contDiff pcSeq2b_pos pcSeq2b_ratio 6 (n := 0)).continuous.comp (by fun_prop))))
      have hU2' : Continuous (pcFlowU2Zero' q z) := by
        unfold pcFlowU2Zero'
        exact (continuous_const.mul ((continuous_pow 3).mul
          ((weberSeries_contDiff pcSeq2a_pos pcSeq2a_ratio 3 (n := 0)).continuous.comp (by fun_prop)))).add
          (continuous_const.mul ((continuous_pow 5).mul
            ((weberSeries_contDiff pcSeq2b_pos pcSeq2b_ratio 5 (n := 0)).continuous.comp (by fun_prop))))
      fun_prop
    obtain ⟨G, hG⟩ := (isCompact_Icc (a := -S0) (b := S0)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max G 0, le_max_right _ _, fun s hs => ?_⟩
    have h1 := hG s (abs_le.mp hs)
    rw [Real.norm_of_nonneg (by positivity)] at h1
    have h2 : |weberFlowA q s| + |q * weberFlowB q s| + |pcFlowU1 q z s| + |pcFlowU1' q z s| +
        |pcFlowU2Zero q z s - μ2 * ((1 / 2) * s * weberFlowB q s)| +
        |pcFlowU2Zero' q z s - μ2 * ((1 / 2) * (weberFlowB q s + s * weberFlowA q s))| ≤ max G 0 :=
      h1.trans (le_max_left _ _)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [abs_nonneg (weberFlowA q s), abs_nonneg (q * weberFlowB q s),
      abs_nonneg (pcFlowU1 q z s), abs_nonneg (pcFlowU1' q z s),
      abs_nonneg (pcFlowU2Zero q z s - μ2 * ((1 / 2) * s * weberFlowB q s)),
      abs_nonneg (pcFlowU2Zero' q z s - μ2 * ((1 / 2) * (weberFlowB q s + s * weberFlowA q s)))]
  obtain ⟨G, hG0, hGbd⟩ := hbd_ex
  obtain ⟨Cf, hCf0, hCf⟩ := flow_expansion_bound M S0 0 G hM0 hS0 le_rfl hG0
  have hfix : ∀ h : ℝ, |h| ≤ 1 →
      |wFlow z (μ0 + h ^ 2 * μ2) h z1 0 0 -
        (weberFlowA q z1 + pcFlowU1 q z z1 * h +
          (pcFlowU2Zero q z z1 - μ2 * ((1 / 2) * z1 * weberFlowB q z1)) * h ^ 2)| ≤ Cf * |h| ^ 3 ∧
      |wFlow z (μ0 + h ^ 2 * μ2) h z1 1 0 -
        (q * weberFlowB q z1 + pcFlowU1' q z z1 * h +
          (pcFlowU2Zero' q z z1 - μ2 * ((1 / 2) * (weberFlowB q z1 + z1 * weberFlowA q z1))) * h ^ 2)| ≤ Cf * |h| ^ 3 := by
    intro h hh
    have hq_eq : qWeb z (μ0 + h ^ 2 * μ2) h = fun s =>
        (q + 0 * h + (-μ2) * h ^ 2 + 0) + h * s * (z / 2 + 0 * h + 0) + h ^ 2 * s ^ 2 / 4 := by
      funext s; unfold qWeb; dsimp only [q]; ring
    have hode := wFlow_forced z (μ0 + h ^ 2 * μ2) h 0
    rw [hq_eq] at hode
    have hres := hCf q 0 (-μ2) (z / 2) 0 1 0 0 0 h _ _ _ _ _ _ _ _
      ((le_max_left _ _).trans (le_max_left _ _)) (by simp [hM0])
      (by rw [abs_neg]; exact (le_max_right |q| |μ2|).trans (le_max_left _ _))
      (le_trans (by linarith) (le_max_right _ _)) (by simp [hM0])
      hh (by simp) (by simp) (pcFlowSol_exact q z μ2) hGbd hode
      (by simp [wFlow_zero_entry]) (by simp [wFlow_zero_entry]) z1 (by dsimp only [S0]; linarith)
    refine ⟨?_, ?_⟩
    · convert hres.1 using 2; ring
    · convert hres.2 using 2; ring
  have hO0 : IsO3 (fun h => wFlow z (μ0 + h ^ 2 * μ2) h z1 0 0)
      (weberFlowA q z1) (pcFlowU1 q z z1) (pcFlowU2Zero q z z1 - μ2 * ((1 / 2) * z1 * weberFlowB q z1)) :=
    ⟨Cf, 1, one_pos, fun h hh => (hfix h hh.le).1⟩
  have hO1 : IsO3 (fun h => wFlow z (μ0 + h ^ 2 * μ2) h z1 1 0)
      (q * weberFlowB q z1) (pcFlowU1' q z z1)
      (pcFlowU2Zero' q z z1 - μ2 * ((1 / 2) * (weberFlowB q z1 + z1 * weberFlowA q z1))) :=
    ⟨Cf, 1, one_pos, fun h hh => (hfix h hh.le).2⟩
  have hOq : IsO3 (fun h => qWeb z (μ0 + h ^ 2 * μ2) h z1) q (z * z1 / 2) (z1 ^ 2 / 4 - μ2) :=
    (isO3_poly q (z * z1 / 2) (z1 ^ 2 / 4 - μ2)).congr (fun h => by unfold qWeb; dsimp only [q]; ring) rfl rfl rfl
  have hδ : IsO3 (fun h => pcStepUp ζ u h - z1) 0 (z2 / 2) (z3 / 6) :=
    ((isO3_pcStepUp hζ).sub (isO3_poly z1 0 0)).congr (fun _ => by ring) (by ring) (by ring) (by ring)
  -- Step 2: Taylor approximation `T(h) = w0 + w1 * δ + qWeb * w0 * δ^2 / 2`
  have hT : IsO3 (fun h => wFlow z (μ0 + h ^ 2 * μ2) h z1 0 0 +
      wFlow z (μ0 + h ^ 2 * μ2) h z1 1 0 * (pcStepUp ζ u h - z1) +
      qWeb z (μ0 + h ^ 2 * μ2) h z1 * wFlow z (μ0 + h ^ 2 * μ2) h z1 0 0 * (pcStepUp ζ u h - z1) ^ 2 / 2)
      (weberFlowA q z1) (pcPiPCoeff1 q z z1 z2)
      (pcPiPCoeff2Zero q z z1 z2 z3 - μ2 * ((1 / 2) * z1 * weberFlowB q z1)) := by
    have h1 := hO1.mul hδ
    have h2 := ((hOq.mul hO0).mul (hδ.mul hδ)).mul (isO3_poly (1 / 2) 0 0)
    refine ((hO0.add h1).add h2).congr (fun h => by ring) (by ring)
      (by unfold pcPiPCoeff1; ring) (by unfold pcPiPCoeff2Zero; ring)
  -- Step 3: `|pcPiP - T| ≤ Ct * |δ|^3 = O(|h|^3)` via `weber_taylor_entries`
  obtain ⟨Ct, hCt0, hCt⟩ := weber_taylor_entries |z| (|μ0| + |μ2|) |z1| (abs_nonneg _) (by positivity) (abs_nonneg _)
  obtain ⟨Cδ, dδ, hdδ, Hδ⟩ := hδ
  obtain ⟨CT, dT, hdT, HT⟩ := hT
  set Kδ : ℝ := |z2 / 2| + |z3 / 6| + |Cδ|
  set d_all : ℝ := min (min dδ dT) (min 1 (1 / (Kδ + 1)))
  have hd_all : 0 < d_all := lt_min (lt_min hdδ hdT) (lt_min one_pos (by positivity))
  refine ⟨CT + Ct * Kδ ^ 3, d_all, hd_all, fun h hh => ?_⟩
  have hh_δ : |h| < dδ := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _))
  have hh_T : |h| < dT := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _))
  have hh_1 : |h| ≤ 1 := (lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_left _ _))).le
  have hh_K : |h| * Kδ ≤ 1 := by
    have h1 : |h| < 1 / (Kδ + 1) := lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : |h| * (Kδ + 1) < 1 := (lt_div_iff₀ (by positivity)).mp h1
    nlinarith [abs_nonneg h]
  have hδ_bd : |pcStepUp ζ u h - z1| ≤ Kδ * |h| := by
    have h1 := Hδ h hh_δ
    have hsq : |h| ^ 2 ≤ |h| := by nlinarith [abs_nonneg h]
    have hcb : |h| ^ 3 ≤ |h| := by nlinarith [abs_nonneg h, sq_nonneg |h|]
    have htri : |pcStepUp ζ u h - z1| ≤ |z2 / 2 * h + z3 / 6 * h ^ 2| + |Cδ| * |h| ^ 3 := by
      have e : pcStepUp ζ u h - z1 = (pcStepUp ζ u h - z1 - (0 + z2 / 2 * h + z3 / 6 * h ^ 2)) +
          (z2 / 2 * h + z3 / 6 * h ^ 2) := by ring
      calc |pcStepUp ζ u h - z1| ≤ |pcStepUp ζ u h - z1 - (0 + z2 / 2 * h + z3 / 6 * h ^ 2)| +
            |z2 / 2 * h + z3 / 6 * h ^ 2| := by
              calc |pcStepUp ζ u h - z1| = |(pcStepUp ζ u h - z1 - (0 + z2 / 2 * h + z3 / 6 * h ^ 2)) +
                    (z2 / 2 * h + z3 / 6 * h ^ 2)| := by rw [← e]
                _ ≤ _ := abs_add_le _ _
        _ ≤ Cδ * |h| ^ 3 + |z2 / 2 * h + z3 / 6 * h ^ 2| := add_le_add h1 le_rfl
        _ ≤ |Cδ| * |h| ^ 3 + |z2 / 2 * h + z3 / 6 * h ^ 2| :=
            add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) le_rfl
        _ = _ := add_comm _ _
    have hp : |z2 / 2 * h + z3 / 6 * h ^ 2| ≤ (|z2 / 2| + |z3 / 6|) * |h| := by
      calc |z2 / 2 * h + z3 / 6 * h ^ 2| ≤ |z2 / 2 * h| + |z3 / 6 * h ^ 2| := abs_add_le _ _
        _ = |z2 / 2| * |h| + |z3 / 6| * |h| ^ 2 := by rw [abs_mul, abs_mul, abs_pow]
        _ ≤ |z2 / 2| * |h| + |z3 / 6| * |h| := by nlinarith [abs_nonneg (z3 / 6)]
        _ = _ := by ring
    calc |pcStepUp ζ u h - z1| ≤ (|z2 / 2| + |z3 / 6|) * |h| + |Cδ| * |h| ^ 3 := by linarith
      _ ≤ (|z2 / 2| + |z3 / 6|) * |h| + |Cδ| * |h| := by nlinarith [abs_nonneg Cδ]
      _ = Kδ * |h| := by dsimp only [Kδ]; ring
  have hV_bd : |μ0 + h ^ 2 * μ2| ≤ |μ0| + |μ2| := by
    have hsq : |h| ^ 2 ≤ 1 := by nlinarith [abs_nonneg h]
    calc |μ0 + h ^ 2 * μ2| ≤ |μ0| + |h ^ 2 * μ2| := abs_add_le _ _
      _ = |μ0| + |h| ^ 2 * |μ2| := by rw [abs_mul, abs_pow]
      _ ≤ |μ0| + 1 * |μ2| := by nlinarith [abs_nonneg μ2]
      _ = |μ0| + |μ2| := by ring
  have hwt := (hCt z (μ0 + h ^ 2 * μ2) h z1 (pcStepUp ζ u h - z1) 0 le_rfl hV_bd hh_1 le_rfl
    (hδ_bd.trans (by linarith))).1
  rw [add_sub_cancel] at hwt
  have hpi : pcPiP ζ (fun h => μ0 + h ^ 2 * μ2) u h 0 0 =
      wFlow z (μ0 + h ^ 2 * μ2) h (pcStepUp ζ u h) 0 0 :=
    congrFun (congrFun (pcPiP_eq_wFlow ζ (fun h => μ0 + h ^ 2 * μ2) u h) 0) 0
  rw [← hpi] at hwt
  have hT_bd := HT h hh_T
  have hwt' : |pcPiP ζ (fun h => μ0 + h ^ 2 * μ2) u h 0 0 -
      (wFlow z (μ0 + h ^ 2 * μ2) h z1 0 0 +
        wFlow z (μ0 + h ^ 2 * μ2) h z1 1 0 * (pcStepUp ζ u h - z1) +
        qWeb z (μ0 + h ^ 2 * μ2) h z1 * wFlow z (μ0 + h ^ 2 * μ2) h z1 0 0 * (pcStepUp ζ u h - z1) ^ 2 / 2)| ≤
      Ct * Kδ ^ 3 * |h| ^ 3 := by
    calc _ ≤ Ct * |pcStepUp ζ u h - z1| ^ 3 := hwt
      _ ≤ Ct * (Kδ * |h|) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hδ_bd 3) hCt0
      _ = Ct * Kδ ^ 3 * |h| ^ 3 := by ring
  calc |pcPiP ζ (fun h => μ0 + h ^ 2 * μ2) u h 0 0 - _|
      ≤ |pcPiP ζ (fun h => μ0 + h ^ 2 * μ2) u h 0 0 -
          (wFlow z (μ0 + h ^ 2 * μ2) h z1 0 0 +
            wFlow z (μ0 + h ^ 2 * μ2) h z1 1 0 * (pcStepUp ζ u h - z1) +
            qWeb z (μ0 + h ^ 2 * μ2) h z1 * wFlow z (μ0 + h ^ 2 * μ2) h z1 0 0 * (pcStepUp ζ u h - z1) ^ 2 / 2)| +
        |(wFlow z (μ0 + h ^ 2 * μ2) h z1 0 0 +
            wFlow z (μ0 + h ^ 2 * μ2) h z1 1 0 * (pcStepUp ζ u h - z1) +
            qWeb z (μ0 + h ^ 2 * μ2) h z1 * wFlow z (μ0 + h ^ 2 * μ2) h z1 0 0 * (pcStepUp ζ u h - z1) ^ 2 / 2) - _| :=
        abs_sub_le _ _ _
    _ ≤ Ct * Kδ ^ 3 * |h| ^ 3 + CT * |h| ^ 3 := add_le_add hwt' hT_bd
    _ = (CT + Ct * Kδ ^ 3) * |h| ^ 3 := by ring

/-- **Exact `h^2` coefficient of the PC `0`-defect (`eq:cha-mushift`)**:
for `μh(h) = μ0 + h^2 * μ2`, `pp(s, h) = P0(s) + h^2 * P2(s)`, `qq(u, h) = pcLanger0 P0 ζ μ0 u + h^2 * Q2(u)`,
and `g0 = pcG0 P0 ζ μ0` (with `pcV0bar P0 ζ μ0 u > 0`),
`defectRow pp qq (fun u _ => g0 u) (fun _ _ => 0) (pcPiP ζ μh) (pcPiM ζ μh) u h 0 = h^2 * (pcDefectA2Zero - μ2 * ζ'(u) * √(pcV0bar P0 ζ μ0 u)) + O(|h|^3)`. -/
theorem pcDefect0_h2_coeff {ζ P0 P2 Q2 : ℝ → ℝ} {μ0 μ2 u : ℝ}
    (hζ : ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) ζ u)
    (hP0 : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) P0 u)
    (hP2 : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) P2 u)
    (hV : 0 < pcV0bar P0 ζ μ0 u) :
    IsO3 (fun h => defectRow (fun s h => P0 s + h ^ 2 * P2 s)
        (fun v h => pcLanger0 P0 ζ μ0 v + h ^ 2 * Q2 v)
        (fun v _ => pcG0 P0 ζ μ0 v) (fun _ _ => 0)
        (pcPiP ζ (fun h => μ0 + h ^ 2 * μ2)) (pcPiM ζ (fun h => μ0 + h ^ 2 * μ2)) u h 0)
      0 0 (pcDefectA2Zero (P0 u) (deriv P0 u) (deriv^[2] P0 u) (P2 u) (Q2 u)
        (pcG0 P0 ζ μ0 u) (deriv (pcG0 P0 ζ μ0) u) (deriv^[2] (pcG0 P0 ζ μ0) u)
        (ζ u) (deriv ζ u) (deriv^[2] ζ u) (deriv^[3] ζ u) μ0 -
        μ2 * deriv ζ u * Real.sqrt (pcV0bar P0 ζ μ0 u)) := by
  have hG : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (pcG0 P0 ζ μ0) u := pcG0_contDiffAt hζ hP0 hV
  have hpp_p : IsO3 (fun h => P0 (u + (1 / 2) * h) + h ^ 2 * P2 (u + (1 / 2) * h))
      (P0 u) ((1 / 2) * deriv P0 u) ((1 / 8) * deriv^[2] P0 u + P2 u) := by
    have h1 := isO3_contDiffAt3 hP0 (1 / 2)
    have h2 := (isO3_poly 0 0 1).mul (isO3_contDiffAt3 hP2 (1 / 2))
    exact (h1.add h2).congr (fun h => by ring) (by ring) (by ring) (by ring)
  have hgp : IsO3 (fun h => pcG0 P0 ζ μ0 (u + 1 * h))
      (pcG0 P0 ζ μ0 u) (deriv (pcG0 P0 ζ μ0) u) ((1 / 2) * deriv^[2] (pcG0 P0 ζ μ0) u) :=
    (isO3_contDiffAt3 hG 1).congr (fun _ => rfl) rfl (by ring) (by ring)
  have hPiP := pcPiP_taylor_00 (μ0 := μ0) (μ2 := μ2) hζ
  have hplus := (hpp_p.mul hgp).mul hPiP
  have hminus := hplus.neg_h
  -- `pcPiM u h 0 0 = pcPiP u (-h) 0 0` by `pc_par_Pi`
  have hPiM_eq : ∀ h : ℝ, pcPiM ζ (fun h => μ0 + h ^ 2 * μ2) u h 0 0 =
      pcPiP ζ (fun h => μ0 + h ^ 2 * μ2) u (-h) 0 0 := fun h => by
    have hμe : ∀ t, μ0 + (-t) ^ 2 * μ2 = μ0 + t ^ 2 * μ2 := fun t => by rw [neg_sq]
    have hp := pc_par_Pi ζ (fun t => μ0 + t ^ 2 * μ2) hμe u h
    have h00 := congrFun (congrFun hp 0) 0
    simp only [Sg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_mul, add_zero, one_mul, mul_one] at h00
    exact h00.symm
  have hq : IsO3 (fun h => (pcLanger0 P0 ζ μ0 u + h ^ 2 * Q2 u) * pcG0 P0 ζ μ0 u)
      (pcLanger0 P0 ζ μ0 u * pcG0 P0 ζ μ0 u) 0 (Q2 u * pcG0 P0 ζ μ0 u) :=
    (isO3_poly (pcLanger0 P0 ζ μ0 u * pcG0 P0 ζ μ0 u) 0 (Q2 u * pcG0 P0 ζ μ0 u)).congr
      (fun h => by ring) rfl rfl rfl
  refine ((hplus.add hminus).sub hq).congr (fun h => ?_) ?_ ?_ ?_
  · simp only [defectRow, vrow, rowMul, Matrix.cons_val_zero, Matrix.cons_val_one, hPiM_eq h]
    have h1 : u + 1 / 2 * h = u + h / 2 := by ring
    have h2 : u + 1 / 2 * -h = u - h / 2 := by ring
    have h3 : u + 1 * h = u + h := by ring
    have h4 : u + 1 * -h = u - h := by ring
    rw [h1, h2, h3, h4, neg_sq]; ring
  · unfold pcLanger0; ring
  · ring
  · have hVsq : P0 u * pcG0 P0 ζ μ0 u * weberFlowB (ζ u ^ 2 / 4 - μ0) (deriv ζ u) =
        Real.sqrt (pcV0bar P0 ζ μ0 u) := by
      have h1 : P0 u * weberFlowB (ζ u ^ 2 / 4 - μ0) (deriv ζ u) = pcV0bar P0 ζ μ0 u := rfl
      have h2 : pcG0 P0 ζ μ0 u = 1 / Real.sqrt (pcV0bar P0 ζ μ0 u) := by
        unfold pcG0; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hs : 0 < Real.sqrt (pcV0bar P0 ζ μ0 u) := Real.sqrt_pos.mpr hV
      calc P0 u * pcG0 P0 ζ μ0 u * weberFlowB (ζ u ^ 2 / 4 - μ0) (deriv ζ u)
          = (P0 u * weberFlowB (ζ u ^ 2 / 4 - μ0) (deriv ζ u)) * pcG0 P0 ζ μ0 u := by ring
        _ = pcV0bar P0 ζ μ0 u * (1 / Real.sqrt (pcV0bar P0 ζ μ0 u)) := by rw [h1, h2]
        _ = Real.sqrt (pcV0bar P0 ζ μ0 u) := by
            field_simp [hs.ne']; exact (Real.sq_sqrt hV.le).symm
    unfold pcDefectA2Zero
    dsimp only
    linear_combination -μ2 * deriv ζ u * hVsq

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.pcFlowSol_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcFlowSol_exact

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.pcDefect0_h2_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcDefect0_h2_coeff

end FormalResearch.JacobiEigenvectors.Charts


