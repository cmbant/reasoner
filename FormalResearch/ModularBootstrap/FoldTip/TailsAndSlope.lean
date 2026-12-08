module

public import FormalResearch.ModularBootstrap.FoldTip.ChartCalculus
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Uniform Tails (Lemma 1, `ft:L1`), Slope Bound `(C1)`, and Chart Coverage (`ft:FT`)

Formalises Lemma 1 (`ft:L1`), conclusion `(C1)` (`ft:C1`) of Theorem FT (`ft:FT`,
`CFT/sign_uncertainty/paper/fold_tip_universality.tex`), and the derivation of `FoldChart.ChartCoverage`
from `H1` and `H2`.

## Main results
* `FoldTipMeasurable`: standard Lebesgue integrability `IntegrableOn (S.Psi c g) (Ioi 0)` of the
  normalized signed density (implicit in the paper's `M[g] < ∞`, omitted by `FoldTipSetting.normPos`).
* `ftEta`, `ftEta_tendsto_zero`, `ftEta_exp_decay`: the tail majorant `η_K(R)`, its vanishing as
  `R → ∞`, and exponential decay `η_K(R) = O(e^{-R^{3/2}/2})`.
* `ft_L1` (**Lemma 1**, `ft:L1`): `∫_{u_c(x/c) > R} |Ψ_g| dx ≤ η_K(R) + 2 A_c² C₀ e^{-κ c} + δ_lobe(K, c)`.
* `ft_C1` (**Conclusion `(C1)`**, `ft:C1`): every feasible `g` has `T ≥ ξ_* c - C c^{1/3}` for `c ≥ c₁`
  (and `thresholdEReal S c ≥ ξ_* c - C c^{1/3}`).
* `ft_chartCoverage_of_H1_H2`: derives `FoldChart.ChartCoverage` for `ch.toFoldChart` directly from
  `FTH1`, `FTH2`, and `FoldTipMeasurable`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FoldTip

open FormalResearch.Special

/-! ### Measurability of `Ψ_g` and `EReal` threshold -/

/-- Standard Lebesgue integrability of `Ψ_g = g ρ_c / M[g]` on `(0, ∞)` for every feasible competitor.
In Paper I (`fold_tip_universality.tex:16-18, 37`), admissible real functions `g` and weights `ρ_c`
are implicitly measurable, so `0 < M[g] = ∫ |g| ρ_c < ∞` immediately gives `Ψ_g ∈ L¹((0, ∞))`.
`FoldTipSetting.normPos` only states `0 < ∫ |ev g| * rho`, which in Mathlib's Bochner integral
implies `IntegrableOn (|ev g| * rho) (Ioi 0)` without `AEStronglyMeasurable (ev g * rho)`;
`FoldTipMeasurable` makes that implicit measurability hypothesis explicit. (Throughout `FoldTip`,
the index `c` is identified with the paper's effective large parameter `c̃ = c → ∞`.) -/
def FoldTipMeasurable (S : FoldTipSetting) : Prop :=
  ∀ c : ℝ, S.cMin ≤ c → ∀ (T : ℝ) (g : S.Comp), S.feasible c T g →
    IntegrableOn (S.Psi c g) (Ioi 0)

/-- The paper's threshold `T_c ∈ EReal`, equal to `⊤` when no feasible competitor exists. -/
noncomputable def FoldTipSetting.thresholdEReal (S : FoldTipSetting) (c : ℝ) : EReal :=
  sInf ((fun T : ℝ => (T : EReal)) '' {T : ℝ | ∃ g : S.Comp, S.feasible c T g})

/-- For a feasible competitor `g`, `∫_{Ioi 0} |Ψ_g| = 1`. -/
lemma FoldTipSetting.integral_abs_Psi_eq_one (S : FoldTipSetting) {c T : ℝ} {g : S.Comp}
    (hc : S.cMin ≤ c) (hf : S.feasible c T g) :
    ∫ x in Ioi (0 : ℝ), |S.Psi c g x| = 1 := by
  have hM : 0 < S.M c g := S.normPos c hc T g hf
  have heq : EqOn (fun x => |S.Psi c g x|)
      (fun x => (|S.ev g x| * S.rho c x) / S.M c g) (Ioi 0) := by
    intro x hx
    dsimp only
    unfold FoldTipSetting.Psi
    rw [abs_div, abs_mul, abs_of_pos (S.rho_pos c hc x hx), abs_of_pos hM]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_div]
  exact div_self hM.ne'

/-- Negative-part mass lower bound: `∫_{Ioi 0} max 0 (-Ψ_g) ≥ (1 - ∫ Ψ_g) / 2`. -/
lemma FoldTipSetting.neg_mass_ge (S : FoldTipSetting) (hM : FoldTipMeasurable S)
    {c T : ℝ} {g : S.Comp} (hc : S.cMin ≤ c) (hf : S.feasible c T g) :
    (1 - S.mass c g) / 2 ≤ ∫ x in Ioi (0 : ℝ), max 0 (-S.Psi c g x) := by
  have hint : IntegrableOn (S.Psi c g) (Ioi 0) := hM c hc T g hf
  have h1 : ∫ x in Ioi (0 : ℝ), |S.Psi c g x| = 1 := S.integral_abs_Psi_eq_one hc hf
  have hsplit : (fun x => |S.Psi c g x| - S.Psi c g x) = fun x => 2 * max 0 (-S.Psi c g x) := by
    ext x
    rcases le_total 0 (S.Psi c g x) with h | h
    · rw [abs_of_nonneg h, max_eq_left (by linarith only [h]), sub_self, mul_zero]
    · rw [abs_of_nonpos h, max_eq_right (by linarith only [h])]; ring
  have hsub := integral_sub hint.abs hint
  rw [hsplit, integral_const_mul, h1] at hsub
  change (1 - ∫ x in Ioi (0 : ℝ), S.Psi c g x) / 2 ≤ _
  linarith only [hsub]

/-- Nonnegativity of `Ψ_g` on `[T, ∞) ∩ (0, ∞)`. -/
lemma FoldTipSetting.Psi_nonneg_of_feasible (S : FoldTipSetting) {c T : ℝ} {g : S.Comp}
    (hc : S.cMin ≤ c) (hf : S.feasible c T g) {x : ℝ} (hx0 : 0 < x) (hxT : T ≤ x) :
    0 ≤ S.Psi c g x := by
  unfold FoldTipSetting.Psi
  have hM : 0 < S.M c g := S.normPos c hc T g hf
  have hρ : 0 < S.rho c x := S.rho_pos c hc x hx0
  have hg : 0 ≤ S.ev g x := S.feasible_nonneg c T g hf x hxT
  positivity

/-! ### The tail region `{u_c(x/c) > R}` and the tail majorant `η_K(R)` -/

/-- The region `{x > 0 : u_c(x/c) > R}`, with the `H2` convention that `x/c ≤ ξ_* - r₀` counts as
`u_c = +∞`. -/
def FTChart.tailRegion {sc : FoldTipScale} (ch : FTChart sc) (c R : ℝ) : Set ℝ :=
  {x : ℝ | 0 < x ∧ (x / c ≤ sc.slope - ch.r0 ∨
    (|x / c - sc.slope| < ch.r0 ∧ R < (ch.uc c ((x / c : ℝ) : ℂ)).re))}

lemma FTChart.lobe_eq_tailRegion {sc : FoldTipScale} (ch : FTChart sc) (a0 c : ℝ) :
    ch.lobe a0 c = ch.tailRegion c (discRadius a0 c) := rfl

lemma FTChart.tailRegion_mono {sc : FoldTipScale} (ch : FTChart sc) {c R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    ch.tailRegion c R₂ ⊆ ch.tailRegion c R₁ := fun _ ⟨hx0, hmem⟩ =>
  ⟨hx0, hmem.imp id fun ⟨h1, h2⟩ => ⟨h1, lt_of_le_of_lt h h2⟩⟩

/-- The integrand of `η_K(R)` in Lemma 1 (`ft:L1`): `exp(-(4/3) v^{3/2} + α_bar √v) (1 + v)^{N₀} v^{-q/2}`. -/
noncomputable def ftEtaIntegrand (α_bar N0 q v : ℝ) : ℝ :=
  Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + α_bar * √v) * (1 + v) ^ N0 * v ^ (-(q / 2))

/-- The tail majorant `η_K(R) = C₀ ∫_R^∞ ftEtaIntegrand α_bar N₀ q v dv` of Lemma 1 (`ft:L1`). -/
noncomputable def ftEta (C0 α_bar N0 q R : ℝ) : ℝ :=
  C0 * ∫ v in Ioi R, ftEtaIntegrand α_bar N0 q v

lemma ftEtaIntegrand_nonneg {α_bar N0 q v : ℝ} (hv : 0 < v) :
    0 ≤ ftEtaIntegrand α_bar N0 q v := by
  unfold ftEtaIntegrand; positivity

/-- Elementary bound: for any `R > 0`, `ftEtaIntegrand α_bar N₀ q v` is dominated by a constant times
`exp(-v)` on `[R, ∞)` (hence integrable on `(R, ∞)`). -/
lemma ftEtaIntegrand_dom_exp {α_bar N0 q R : ℝ} (hR : 0 < R) (hα : 0 ≤ α_bar)
    (hN₀ : 0 ≤ N0) (hq : 0 ≤ q) :
    ∃ M : ℝ, 0 < M ∧ ∀ v : ℝ, R ≤ v →
      ftEtaIntegrand α_bar N0 q v ≤ M * Real.exp (-v) := by
  let n : ℕ := ⌈N0⌉₊
  have hn : N0 ≤ n := Nat.le_ceil N0
  let V₀ : ℝ := max (max 1 R) ((2 + α_bar) ^ 2)
  have hV₀_ge1 : 1 ≤ V₀ := (le_max_left 1 R).trans (le_max_left _ _)
  have hV₀_geR : R ≤ V₀ := (le_max_right 1 R).trans (le_max_left _ _)
  have hpow_le_exp : ∀ v : ℝ, 1 ≤ v → (1 + v) ^ N0 ≤ (2 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp v := by
    intro v hv1
    have h1v : 1 + v ≤ 2 * v := by linarith only [hv1]
    have h2 : (1 + v) ^ N0 ≤ (2 * v) ^ (n : ℝ) := by
      calc (1 + v) ^ N0 ≤ (2 * v) ^ N0 := Real.rpow_le_rpow (by linarith only [hv1]) h1v hN₀
        _ ≤ (2 * v) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hv1]) hn
    rw [Real.rpow_natCast, mul_pow] at h2
    have hvn : v ^ n / (n.factorial : ℝ) ≤ Real.exp v :=
      Real.pow_div_factorial_le_exp v (by linarith only [hv1]) n
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hvn' : v ^ n ≤ (n.factorial : ℝ) * Real.exp v := by
      have := (div_le_iff₀ hfac).mp hvn; linarith only [this]
    calc (1 + v) ^ N0 ≤ 2 ^ n * v ^ n := h2
      _ ≤ 2 ^ n * ((n.factorial : ℝ) * Real.exp v) := mul_le_mul_of_nonneg_left hvn' (by positivity)
      _ = 2 ^ n * (n.factorial : ℝ) * Real.exp v := by ring
  let M_tail : ℝ := (2 : ℝ) ^ n * (n.factorial : ℝ) * R ^ (-(q / 2))
  let M_near : ℝ := Real.exp (α_bar * √V₀ + V₀) * (1 + V₀) ^ N0 * R ^ (-(q / 2))
  refine ⟨max M_tail M_near + 1, by positivity, fun v hv => ?_⟩
  have hv_pos : 0 < v := lt_of_lt_of_le hR hv
  have hq_le : v ^ (-(q / 2)) ≤ R ^ (-(q / 2)) := by
    rw [Real.rpow_neg hv_pos.le, Real.rpow_neg hR.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hR _) (Real.rpow_le_rpow hR.le hv (by positivity))
  by_cases hbig : V₀ ≤ v
  · have hv1 : 1 ≤ v := hV₀_ge1.trans hbig
    have hsv_ge : 2 + α_bar ≤ √v :=
      Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hbig)
    have hv32 : v ^ (3 / 2 : ℝ) = v * √v := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hv_pos.le (by norm_num)]; norm_num
    have hexp_arg : -(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + α_bar * √v ≤ -2 * v := by
      rw [hv32]
      have hsv_le : √v ≤ v :=
        Real.sqrt_le_iff.mpr ⟨hv_pos.le, by nlinarith only [hv1]⟩
      have h1 : (2 + α_bar) * v ≤ v * √v := by nlinarith only [hsv_ge, hv1]
      have h2 : α_bar * √v ≤ α_bar * v := mul_le_mul_of_nonneg_left hsv_le hα
      nlinarith only [h1, h2, hv1, hα]
    have h1 := hpow_le_exp v hv1
    have h2 : Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + α_bar * √v) ≤ Real.exp (-2 * v) :=
      Real.exp_le_exp.mpr hexp_arg
    have hprod : Real.exp (-2 * v) * Real.exp v = Real.exp (-v) := by
      rw [← Real.exp_add]; congr 1; ring
    have hstep : ftEtaIntegrand α_bar N0 q v ≤ M_tail * Real.exp (-v) := by
      unfold ftEtaIntegrand
      calc Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + α_bar * √v) * (1 + v) ^ N0 * v ^ (-(q / 2))
          ≤ Real.exp (-2 * v) * ((2 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp v) * R ^ (-(q / 2)) := by gcongr
        _ = M_tail * (Real.exp (-2 * v) * Real.exp v) := by dsimp [M_tail]; ring
        _ = M_tail * Real.exp (-v) := by rw [hprod]
    have hM_le : M_tail ≤ max M_tail M_near + 1 := by linarith only [le_max_left M_tail M_near]
    nlinarith only [hstep, hM_le, Real.exp_pos (-v)]
  · push Not at hbig
    have hsv_le : √v ≤ √V₀ := Real.sqrt_le_sqrt hbig.le
    have hexp_le : Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + α_bar * √v) ≤
        Real.exp (α_bar * √V₀ + V₀) * Real.exp (-v) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hv32_nn : 0 ≤ v ^ (3 / 2 : ℝ) := Real.rpow_nonneg hv_pos.le _
      nlinarith only [hv32_nn, hsv_le, hα, hbig]
    have h1v_le : (1 + v) ^ N0 ≤ (1 + V₀) ^ N0 :=
      Real.rpow_le_rpow (by linarith only [hv_pos]) (by linarith only [hbig]) hN₀
    have hstep : ftEtaIntegrand α_bar N0 q v ≤ M_near * Real.exp (-v) := by
      unfold ftEtaIntegrand
      calc Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + α_bar * √v) * (1 + v) ^ N0 * v ^ (-(q / 2))
          ≤ (Real.exp (α_bar * √V₀ + V₀) * Real.exp (-v)) * (1 + V₀) ^ N0 * R ^ (-(q / 2)) := by gcongr
        _ = M_near * Real.exp (-v) := by dsimp [M_near]; ring
    have hM_le : M_near ≤ max M_tail M_near + 1 := by linarith only [le_max_right M_tail M_near]
    nlinarith only [hstep, hM_le, Real.exp_pos (-v)]

lemma ftEtaIntegrand_integrableOn {α_bar N0 q R : ℝ} (hR : 0 < R) (hα : 0 ≤ α_bar)
    (hN₀ : 0 ≤ N0) (hq : 0 ≤ q) :
    IntegrableOn (ftEtaIntegrand α_bar N0 q) (Ioi R) := by
  obtain ⟨M, _, hM⟩ := ftEtaIntegrand_dom_exp hR hα hN₀ hq
  have hexp_int : IntegrableOn (fun v : ℝ => M * Real.exp (-v)) (Ioi R) :=
    (integrableOn_exp_neg_Ioi R).const_mul M
  have hcont : ContinuousOn (ftEtaIntegrand α_bar N0 q) (Ioi R) := by
    unfold ftEtaIntegrand
    intro v hv
    have hv_pos : 0 < v := lt_trans hR hv
    have h1 : ContinuousAt (fun t : ℝ => -(4 / 3 : ℝ) * t ^ (3 / 2 : ℝ) + α_bar * √t) v :=
      (continuousAt_const.mul (Real.continuousAt_rpow_const v (3 / 2) (Or.inl hv_pos.ne'))).add
        (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
    have h2 : ContinuousAt (fun t : ℝ => (1 + t) ^ N0) v :=
      (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by show (1 : ℝ) + v ≠ 0; linarith only [hv_pos]))
    have h3 : ContinuousAt (fun t : ℝ => t ^ (-(q / 2))) v :=
      Real.continuousAt_rpow_const v _ (Or.inl hv_pos.ne')
    exact ((Real.continuous_exp.continuousAt.comp h1).mul h2 |>.mul h3).continuousWithinAt
  refine hexp_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun v hv => by
    rw [Real.norm_of_nonneg (ftEtaIntegrand_nonneg (lt_trans hR hv))]
    exact hM v hv.le

/-- `ftEta C₀ α_bar N₀ q R → 0` as `R → ∞` (for Lemma 1, `ft:L1`). -/
theorem ftEta_tendsto_zero {C0 α_bar N0 q : ℝ} (hC0 : 0 ≤ C0) (hα : 0 ≤ α_bar)
    (hN₀ : 0 ≤ N0) (hq : 0 ≤ q) :
    Tendsto (ftEta C0 α_bar N0 q) atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := ftEtaIntegrand_dom_exp (R := 1) zero_lt_one hα hN₀ hq
  have hexp_lim : Tendsto (fun R : ℝ => C0 * (M * Real.exp (-R))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => Real.exp (-R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa only [mul_zero] using (h1.const_mul M).const_mul C0
  refine squeeze_zero' ?_ ?_ hexp_lim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    unfold ftEta
    exact mul_nonneg hC0 (setIntegral_nonneg measurableSet_Ioi fun v hv =>
      ftEtaIntegrand_nonneg (lt_of_lt_of_le (by linarith only [hR]) (mem_Ioi.mp hv).le))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    unfold ftEta
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have hle : ∫ v in Ioi R, ftEtaIntegrand α_bar N0 q v ≤ ∫ v in Ioi R, M * Real.exp (-v) :=
      setIntegral_mono_on (ftEtaIntegrand_integrableOn (by linarith only [hR]) hα hN₀ hq)
        ((integrableOn_exp_neg_Ioi R).const_mul M) measurableSet_Ioi fun v hv =>
          hM v (le_trans hR hv.le)
    have heval : ∫ v in Ioi R, M * Real.exp (-v) = M * Real.exp (-R) := by
      rw [integral_const_mul, integral_exp_neg_Ioi]
    linarith only [hle, heval]

/-- Exponential decay of `ftEta` at large `R`: for `R ≥ 1`, `ftEta C₀ α_bar N₀ q R ≤ C' exp(-R^{3/2}/2)`. -/
theorem ftEta_exp_decay {C0 α_bar N0 q : ℝ} (hC0 : 0 ≤ C0) (hα : 0 ≤ α_bar)
    (hN₀ : 0 ≤ N0) (hq : 0 ≤ q) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ R : ℝ, 1 ≤ R →
      ftEta C0 α_bar N0 q R ≤ C' * Real.exp (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) := by
  obtain ⟨M, hM_pos, hM⟩ := ftEtaIntegrand_dom_exp (R := 1) zero_lt_one (α_bar := 2 * α_bar) (by linarith only [hα])
    (N0 := 2 * N0) (by linarith only [hN₀]) (q := 2 * q) (by linarith only [hq])
  refine ⟨C0 * (2 * √M), by positivity, fun R hR => ?_⟩
  unfold ftEta
  have hbound : ∀ v : ℝ, R ≤ v →
      ftEtaIntegrand α_bar N0 q v ≤
        Real.exp (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) * (√M * Real.exp (-(v / 2))) := by
    intro v hv
    have hv1 : 1 ≤ v := hR.trans hv
    have hv_pos : 0 < v := by linarith only [hv1]
    have h2 := hM v hv1
    have hsq : ftEtaIntegrand α_bar N0 q v ^ 2 ≤
        Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ)) * ftEtaIntegrand (2 * α_bar) (2 * N0) (2 * q) v := by
      unfold ftEtaIntegrand
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
        ← Real.rpow_natCast ((1 + v) ^ N0) 2, ← Real.rpow_mul (by linarith only [hv_pos]),
        ← Real.rpow_natCast (v ^ (-(q / 2))) 2, ← Real.rpow_mul hv_pos.le]
      have e1 : (N0 * (2 : ℕ)) = 2 * N0 := by push_cast; ring
      have e2 : (-(q / 2) * (2 : ℕ)) = -(2 * q / 2) := by push_cast; ring
      rw [e1, e2]
      have hexp_eq : Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ)) *
          (Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + 2 * α_bar * √v) * (1 + v) ^ (2 * N0) * v ^ (-(2 * q / 2))) =
          Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + 2 * α_bar * √v)) *
            (1 + v) ^ (2 * N0) * v ^ (-(2 * q / 2)) := by
        simp only [Real.exp_add]; ring
      rw [hexp_eq]
      have hexp_le : Real.exp ((2 : ℕ) * (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + α_bar * √v)) ≤
          Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ) + 2 * α_bar * √v)) := by
        apply Real.exp_le_exp.mpr
        push_cast; linarith only []
      gcongr
    have hsq2 : ftEtaIntegrand α_bar N0 q v ^ 2 ≤
        (Real.exp (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) * (√M * Real.exp (-(v / 2)))) ^ 2 := by
      have hR32 : R ^ (3 / 2 : ℝ) ≤ v ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith only [hR]) hv (by norm_num)
      have he1 : Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ)) ≤
          Real.exp (-(1 : ℝ) * R ^ (3 / 2 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hv32_nn : 0 ≤ v ^ (3 / 2 : ℝ) := Real.rpow_nonneg hv_pos.le _
        nlinarith only [hR32, hv32_nn]
      have hprod_sq : (Real.exp (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) * (√M * Real.exp (-(v / 2)))) ^ 2 =
          Real.exp (-(1 : ℝ) * R ^ (3 / 2 : ℝ)) * (M * Real.exp (-v)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hM_pos.le, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have a1 : (2 : ℕ) * (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) = -(1 : ℝ) * R ^ (3 / 2 : ℝ) := by push_cast; ring
        have a2 : (2 : ℕ) * (-(v / 2)) = -v := by push_cast; ring
        rw [a1, a2]
      rw [hprod_sq]
      exact hsq.trans (mul_le_mul he1 h2 (ftEtaIntegrand_nonneg hv_pos) (Real.exp_pos _).le)
    exact (pow_le_pow_iff_left₀ (ftEtaIntegrand_nonneg hv_pos) (by positivity) two_ne_zero).mp hsq2
  have hint_rhs : IntegrableOn (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) *
      (√M * Real.exp (-(v / 2)))) (Ioi R) := by
    have h1 : IntegrableOn (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v)) (Ioi R) := by
      simpa using integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) R
    have h2 : (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) * (√M * Real.exp (-(v / 2)))) =
        fun v => (Real.exp (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) * √M) * Real.exp (-(1 / 2 : ℝ) * v) := by
      ext v
      have harg : -(v / 2) = -(1 / 2 : ℝ) * v := by ring
      rw [harg, mul_assoc]
    rw [h2]
    exact h1.const_mul _
  have hint_le : ∫ v in Ioi R, ftEtaIntegrand α_bar N0 q v ≤
      ∫ v in Ioi R, Real.exp (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) * (√M * Real.exp (-(v / 2))) :=
    setIntegral_mono_on (ftEtaIntegrand_integrableOn (by linarith only [hR]) hα hN₀ hq)
      hint_rhs measurableSet_Ioi fun v hv => hbound v hv.le
  have heval : ∫ v in Ioi R, Real.exp (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) * (√M * Real.exp (-(v / 2))) ≤
      2 * √M * Real.exp (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) := by
    have h2 : (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) * (√M * Real.exp (-(v / 2)))) =
        fun v => (Real.exp (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) * √M) * Real.exp (-(1 / 2 : ℝ) * v) := by
      ext v
      have harg : -(v / 2) = -(1 / 2 : ℝ) * v := by ring
      rw [harg, mul_assoc]
    rw [h2, integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) R]
    have hle1 : Real.exp (-(1 / 2 : ℝ) * R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hR])
    have heval' : -Real.exp (-(1 / 2 : ℝ) * R) / -(1 / 2 : ℝ) = 2 * Real.exp (-(1 / 2 : ℝ) * R) := by ring
    rw [heval']
    have hnn : 0 ≤ Real.exp (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) * √M := by positivity
    nlinarith only [hle1, hnn]
  calc C0 * ∫ v in Ioi R, ftEtaIntegrand α_bar N0 q v
      ≤ C0 * (2 * √M * Real.exp (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hint_le.trans heval) hC0
    _ = C0 * (2 * √M) * Real.exp (-(1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) := by ring

/-! ### Lemma 1 (`ft:L1`): Uniform tails -/

/-- Helper: on the positive real axis, the `H2` envelope reduces to `C₀ * ftEtaIntegrand α_bar N₀ q v`. -/
lemma airyEnv_ofReal_pos {v : ℝ} (hv : 0 < v) :
    airyEnv (v : ℂ) = Real.exp (-(4 / 3 : ℝ) * v ^ (3 / 2 : ℝ)) ∧
      airySqrtRe (v : ℂ) = √v := by
  have h1 : ((v : ℂ) ^ (3 / 2 : ℂ)) = ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    have := (Complex.ofReal_cpow hv.le (3 / 2 : ℝ)).symm
    simpa using this
  have h2 : ((v : ℂ) ^ (1 / 2 : ℂ)) = ((v ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have := (Complex.ofReal_cpow hv.le (1 / 2 : ℝ)).symm
    simpa using this
  refine ⟨?_, ?_⟩
  · unfold airyEnv; rw [h1, Complex.ofReal_re]
  · unfold airySqrtRe; rw [h2, Complex.ofReal_re, Real.sqrt_eq_rpow]

/-- **Lemma 1 (`ft:L1`, uniform tails)**: under `FTH2`, for every `K > 0` with envelope constants
`C₀, κ > 0`, any `α_bar ≥ 0`, every `c ≥ max c₀ S.cMin` with `ς c ≤ α_bar`, every `g` with
`S.Below c K g`, and every `R > 0`,
`∫_{u_c(x/c) > R} |Ψ_g(x)| dx ≤ η_K(R) + 2 A_c² C₀ e^{-κ c} + δ_lobe(K, c)`. -/
theorem ft_L1 {S : FoldTipSetting} {ch : FTChart S.scale} {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ}
    {δ : ℝ → ℝ → ℝ} (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {K C0 κ α_bar : ℝ} (hK : 0 < K) (hC0 : 0 < C0) (hα : 0 ≤ α_bar)
    (hEnv : ∀ c, c0 ≤ c → ∀ g : S.Comp, S.Below c K g →
      ch.EnvAt S a0 N0 q ς C0 (C0 * Real.exp (-κ * c)) c g)
    {c : ℝ} (hc0 : c0 ≤ c) (hcMin : S.cMin ≤ c) (hς_le : ς c ≤ α_bar)
    {g : S.Comp} (hg : S.Below c K g) {R : ℝ} (hR : 0 < R) :
    ∫ x in ch.tailRegion c R, |S.Psi c g x| ≤
      ftEta C0 α_bar N0 q R + 2 * discRadius a0 c * C0 * Real.exp (-κ * c) + δ K c := by
  have hc_pos : 0 < c := lt_of_lt_of_le hH2.c0_pos hc0
  have hdisc := hH2.disc c hc0
  have hlobe_le : ∫ x in ch.lobe a0 c, |S.Psi c g x| ≤ δ K c :=
    (hH2.lobe K hK).2 c hc0 g hg
  have hPsi_abs_int : IntegrableOn (fun x => |S.Psi c g x|) (Ioi 0) := by
    have h1 : ∫ x in Ioi (0 : ℝ), |S.Psi c g x| = 1 := by
      obtain ⟨T, -, hf⟩ := hg; exact S.integral_abs_Psi_eq_one hcMin hf
    exact integrable_of_integral_eq_one h1
  by_cases hRA : discRadius a0 c ≤ R
  · have hsub : ch.tailRegion c R ⊆ ch.lobe a0 c := ch.tailRegion_mono hRA
    have h1 : ∫ x in ch.tailRegion c R, |S.Psi c g x| ≤ ∫ x in ch.lobe a0 c, |S.Psi c g x| :=
      setIntegral_mono_set (hPsi_abs_int.mono_set fun x hx => hx.1)
        (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hsub)
    have hη_nn : 0 ≤ ftEta C0 α_bar N0 q R := mul_nonneg hC0.le
      (setIntegral_nonneg measurableSet_Ioi fun v hv => ftEtaIntegrand_nonneg (lt_trans hR hv))
    have hrem_nn : 0 ≤ 2 * discRadius a0 c * C0 * Real.exp (-κ * c) := by
      unfold discRadius; positivity
    linarith only [h1, hlobe_le, hη_nn, hrem_nn]
  · push Not at hRA
    obtain ⟨hprops, hanti⟩ := ch.xic_real_properties hc_pos hdisc
    obtain ⟨Ψh, _, hΨ_real, hΨ_bd⟩ := hEnv c hc0 g hg
    let xLo : ℝ := c * (ch.xic c ((discRadius a0 c : ℝ) : ℂ)).re
    let xHi : ℝ := c * (ch.xic c ((R : ℝ) : ℂ)).re
    let mid : Set ℝ := Ioi 0 ∩ Icc xLo xHi
    have hmid_meas : MeasurableSet mid := measurableSet_Ioi.inter measurableSet_Icc
    have hsub_union : ch.tailRegion c R ⊆ mid ∪ ch.lobe a0 c := by
      intro x ⟨hx0, hx⟩
      rcases hx with hleft | ⟨hball, hgt⟩
      · exact Or.inr ⟨hx0, Or.inl hleft⟩
      · by_cases hle : (ch.uc c ((x / c : ℝ) : ℂ)).re ≤ discRadius a0 c
        · left
          refine ⟨hx0, ?_⟩
          set u : ℝ := (ch.uc c ((x / c : ℝ) : ℂ)).re
          have hu_eq : ch.uc c ((x / c : ℝ) : ℂ) = (u : ℂ) := by
            refine Complex.ext rfl ?_
            unfold FTChart.uc
            rw [ch.uInf_ofReal_eq hball]
            simp
          have hx_eq : x = c * (ch.xic c (u : ℂ)).re := by
            have hc23 : ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hc_pos _).ne'
            have hinj : InjOn (ch.uc c) (ball (S.scale.slope : ℂ) ch.r0) := fun a ha b hb hab =>
              ch.injOn ha hb (mul_left_cancel₀ hc23 hab)
            have h1 : ch.xic c (u : ℂ) = ((x / c : ℝ) : ℂ) := by
              rw [← hu_eq]; exact hinj.leftInvOn_invFunOn (ch.ofReal_mem_ball hball)
            rw [h1, Complex.ofReal_re]; field_simp [hc_pos.ne']
          have hR_nn : -discRadius a0 c ≤ R := by linarith only [hR, hRA]
          have hu_mem : u ∈ Icc (-discRadius a0 c) (discRadius a0 c) := ⟨by linarith only [hR_nn, hgt], hle⟩
          have hR_mem : R ∈ Icc (-discRadius a0 c) (discRadius a0 c) := ⟨hR_nn, hRA.le⟩
          have hA_mem : discRadius a0 c ∈ Icc (-discRadius a0 c) (discRadius a0 c) := ⟨by linarith only [hR, hRA], le_rfl⟩
          rw [hx_eq]
          exact ⟨mul_le_mul_of_nonneg_left
            (if h : u = discRadius a0 c then h ▸ le_rfl else (hanti hu_mem hA_mem (lt_of_le_of_ne hle h)).le) hc_pos.le,
            mul_le_mul_of_nonneg_left (hanti hR_mem hu_mem hgt).le hc_pos.le⟩
        · exact Or.inr ⟨hx0, Or.inr ⟨hball, not_le.mp hle⟩⟩
    have hsplit_le : ∫ x in ch.tailRegion c R, |S.Psi c g x| ≤
        (∫ x in mid, |S.Psi c g x|) + ∫ x in ch.lobe a0 c, |S.Psi c g x| := by
      have hmid_int : IntegrableOn (fun x => |S.Psi c g x|) mid := hPsi_abs_int.mono_set inter_subset_left
      have hlobe_int : IntegrableOn (fun x => |S.Psi c g x|) (ch.lobe a0 c) :=
        hPsi_abs_int.mono_set fun _ hx => hx.1
      have h1 : ∫ x in ch.tailRegion c R, |S.Psi c g x| ≤
          ∫ x in mid ∪ ch.lobe a0 c, |S.Psi c g x| :=
        setIntegral_mono_set (hmid_int.union hlobe_int)
          (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hsub_union)
      have hunion_eq : mid ∪ ch.lobe a0 c = (ch.lobe a0 c \ mid) ∪ mid := by
        rw [union_comm, sdiff_union_self]
      have hdiff_le : ∫ x in ch.lobe a0 c \ mid, |S.Psi c g x| ≤ ∫ x in ch.lobe a0 c, |S.Psi c g x| :=
        setIntegral_mono_set hlobe_int (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall sdiff_subset)
      have hsplit2 : ∫ x in mid ∪ ch.lobe a0 c, |S.Psi c g x| =
          (∫ x in ch.lobe a0 c \ mid, |S.Psi c g x|) + ∫ x in mid, |S.Psi c g x| := by
        rw [hunion_eq]
        exact setIntegral_union disjoint_sdiff_self_left hmid_meas
          (hlobe_int.mono_set sdiff_subset) hmid_int
      linarith only [h1, hsplit2, hdiff_le]
    -- Rewrite `∫ x in mid, |Ψ_g|` via `φ = (Ioi 0).indicator |Ψ_g|` and change of variables
    let φ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun x => |S.Psi c g x|)
    have hφ_int_all : Integrable φ := (integrable_indicator_iff measurableSet_Ioi).mpr hPsi_abs_int
    have hmid_eq : ∫ x in mid, |S.Psi c g x| = ∫ x in Icc xLo xHi, φ x := by
      rw [setIntegral_indicator measurableSet_Ioi, inter_comm]
    have hcov := ch.integral_change_of_vars hc_pos hdisc hRA.le (by linarith only [hR, hRA]) le_rfl φ
    -- Integrability of the pulled-back integrand on `Icc R (discRadius a0 c)`
    let f : ℝ → ℝ := fun u => c * (ch.xic c (u : ℂ)).re
    let f' : ℝ → ℝ := fun u => c * (deriv (ch.xic c) (u : ℂ)).re
    have hsubI : Icc R (discRadius a0 c) ⊆ Icc (-discRadius a0 c) (discRadius a0 c) :=
      Icc_subset_Icc (by linarith only [hR, hRA]) le_rfl
    have hderiv : ∀ u ∈ Icc R (discRadius a0 c), HasDerivWithinAt f (f' u) (Icc R (discRadius a0 c)) u :=
      fun u hu => ((hprops u (abs_le.mpr (hsubI hu))).2.2.1.const_mul c).hasDerivWithinAt
    have hinj : InjOn f (Icc R (discRadius a0 c)) := by
      have hanti_f : StrictAntiOn f (Icc R (discRadius a0 c)) := fun x hx y hy hxy =>
        mul_lt_mul_of_pos_left (hanti (hsubI hx) (hsubI hy) hxy) hc_pos
      exact hanti_f.injOn
    have himg : f '' Icc R (discRadius a0 c) = Icc xLo xHi := by
      have hcont : ContinuousOn f (Icc R (discRadius a0 c)) := fun u hu => (hderiv u hu).continuousWithinAt
      have hanti_f : StrictAntiOn f (Icc R (discRadius a0 c)) := fun x hx y hy hxy =>
        mul_lt_mul_of_pos_left (hanti (hsubI hx) (hsubI hy) hxy) hc_pos
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨if h : u = discRadius a0 c then h ▸ le_rfl else (hanti_f hu ⟨hRA.le, le_rfl⟩ (lt_of_le_of_ne hu.2 h)).le,
          if h : R = u then h ▸ le_rfl else (hanti_f ⟨le_rfl, hRA.le⟩ hu (lt_of_le_of_ne hu.1 h)).le⟩
      · intro x hx
        exact intermediate_value_Icc' hRA.le hcont hx
    have hpull_int : IntegrableOn (fun u => φ (f u) * (c * ‖deriv (ch.xic c) (u : ℂ)‖))
        (Icc R (discRadius a0 c)) := by
      have h1 : IntegrableOn (fun u => |f' u| • φ (f u)) (Icc R (discRadius a0 c)) := by
        rw [← MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hderiv hinj, himg]
        exact hφ_int_all.integrableOn
      refine h1.congr_fun (fun u hu => ?_) measurableSet_Icc
      have habs : |u| ≤ discRadius a0 c := abs_le.mpr (hsubI hu)
      dsimp only [f', smul_eq_mul]
      rw [abs_mul, abs_of_pos hc_pos, abs_of_neg (hprops u habs).2.2.2.2.1,
        ← (hprops u habs).2.2.2.2.2, mul_comm]
    -- Pointwise envelope bound on `Icc R (discRadius a0 c)`
    let rem : ℝ := C0 * Real.exp (-κ * c)
    have hpt : ∀ u ∈ Icc R (discRadius a0 c),
        φ (f u) * (c * ‖deriv (ch.xic c) (u : ℂ)‖) ≤
          C0 * ftEtaIntegrand α_bar N0 q u + rem := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hR hu.1
      have hu_abs : |u| ≤ discRadius a0 c := abs_le.mpr (hsubI hu)
      have hφ_le : φ (f u) * (c * ‖deriv (ch.xic c) (u : ℂ)‖) ≤ |ch.PsiT S c g u| := by
        dsimp only [φ, f, Set.indicator]
        split_ifs
        · unfold FTChart.PsiT
          rw [abs_mul, abs_of_nonneg (mul_nonneg hc_pos.le (norm_nonneg _))]
        · rw [zero_mul]; exact abs_nonneg _
      have hdiff := (hΨ_real u hu_abs).2
      have hre_le : |(Ψh (u : ℂ)).re| ≤ ‖Ψh (u : ℂ)‖ := Complex.abs_re_le_norm _
      have hpsi_le : |ch.PsiT S c g u| ≤ ‖Ψh (u : ℂ)‖ + rem := by
        have h1 : |ch.PsiT S c g u| - |(Ψh (u : ℂ)).re| ≤ |ch.PsiT S c g u - (Ψh (u : ℂ)).re| :=
          abs_sub_abs_le_abs_sub _ _
        linarith only [h1, hdiff, hre_le]
      have hu_ball : (u : ℂ) ∈ closedBall (0 : ℂ) (discRadius a0 c) := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hu_abs
      have hu_ncut : ¬ ((u : ℂ).im = 0 ∧ (u : ℂ).re ≤ 0) := fun h => by
        simp only [Complex.ofReal_re] at h; linarith only [hu_pos, h.2]
      have henv := hΨ_bd (u : ℂ) hu_ball hu_ncut
      obtain ⟨he_eq, hs_eq⟩ := airyEnv_ofReal_pos hu_pos
      have hu_norm : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      have hq_eq : (√u) ^ (-q) = u ^ (-(q / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu_pos.le]; congr 1; ring
      have hς_exp : Real.exp (ς c * √u) ≤ Real.exp (α_bar * √u) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hς_le (Real.sqrt_nonneg u))
      have henv' : ‖Ψh (u : ℂ)‖ ≤ C0 * ftEtaIntegrand α_bar N0 q u := by
        have hs_eq' : ((u : ℂ) ^ (1 / 2 : ℂ)).re = √u := hs_eq
        have h1 : ‖Ψh (u : ℂ)‖ ≤ C0 * Real.exp (-(4 / 3 : ℝ) * u ^ (3 / 2 : ℝ)) *
            Real.exp (ς c * √u) * (1 + u) ^ N0 * u ^ (-(q / 2)) := by
          simpa only [he_eq, hs_eq', hu_norm, hq_eq] using henv
        have h2 : C0 * Real.exp (-(4 / 3 : ℝ) * u ^ (3 / 2 : ℝ)) * Real.exp (ς c * √u) *
            (1 + u) ^ N0 * u ^ (-(q / 2)) ≤ C0 * ftEtaIntegrand α_bar N0 q u := by
          unfold ftEtaIntegrand
          rw [Real.exp_add]
          have hassoc : C0 * (Real.exp (-(4 / 3 : ℝ) * u ^ (3 / 2 : ℝ)) * Real.exp (α_bar * √u) *
              (1 + u) ^ N0 * u ^ (-(q / 2))) =
              C0 * Real.exp (-(4 / 3 : ℝ) * u ^ (3 / 2 : ℝ)) * Real.exp (α_bar * √u) *
                (1 + u) ^ N0 * u ^ (-(q / 2)) := by ring
          rw [hassoc]
          gcongr
        exact h1.trans h2
      linarith only [hφ_le, hpsi_le, henv']
    -- Integrate the pointwise bound over `Icc R (discRadius a0 c)`
    have heta_int_Icc : IntegrableOn (fun u => C0 * ftEtaIntegrand α_bar N0 q u)
        (Icc R (discRadius a0 c)) := by
      have hI : IntegrableOn (ftEtaIntegrand α_bar N0 q) (Ioi (R / 2)) :=
        ftEtaIntegrand_integrableOn (half_pos hR) hα hH2.N0_nonneg hH2.q_nonneg
      exact (hI.mono_set fun u hu => mem_Ioi.mpr (by linarith only [hu.1, hR])).const_mul C0
    have hmid_bd : ∫ x in mid, |S.Psi c g x| ≤
        ftEta C0 α_bar N0 q R + 2 * discRadius a0 c * rem := by
      rw [hmid_eq, ← hcov]
      have hle1 : ∫ u in Icc R (discRadius a0 c), φ (f u) * (c * ‖deriv (ch.xic c) (u : ℂ)‖) ≤
          ∫ u in Icc R (discRadius a0 c), (C0 * ftEtaIntegrand α_bar N0 q u + rem) :=
        setIntegral_mono_on hpull_int (heta_int_Icc.add continuousOn_const.integrableOn_Icc)
          measurableSet_Icc hpt
      rw [integral_add heta_int_Icc continuousOn_const.integrableOn_Icc, integral_const_mul,
        setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith only [hRA])] at hle1
      have hIcc_le_Ioi : ∫ u in Icc R (discRadius a0 c), ftEtaIntegrand α_bar N0 q u ≤
          ∫ u in Ioi R, ftEtaIntegrand α_bar N0 q u := by
        have hIoc : ∫ u in Icc R (discRadius a0 c), ftEtaIntegrand α_bar N0 q u =
            ∫ u in Ioc R (discRadius a0 c), ftEtaIntegrand α_bar N0 q u :=
          integral_Icc_eq_integral_Ioc
        rw [hIoc]
        exact setIntegral_mono_set
          (ftEtaIntegrand_integrableOn hR hα hH2.N0_nonneg hH2.q_nonneg)
          (by
            show ∀ᵐ v ∂volume.restrict (Ioi R), 0 ≤ ftEtaIntegrand α_bar N0 q v
            rw [ae_restrict_iff' measurableSet_Ioi]
            exact Eventually.of_forall fun v hv => ftEtaIntegrand_nonneg (lt_trans hR hv))
          (Eventually.of_forall Ioc_subset_Ioi_self)
      have hlen_le : (discRadius a0 c - R) * rem ≤ 2 * discRadius a0 c * rem := by
        have hrem_nn : 0 ≤ rem := by positivity
        nlinarith only [hR, hRA, hrem_nn]
      unfold ftEta
      nlinarith only [hle1, hIcc_le_Ioi, hC0, hlen_le]
    have hrem_eq : 2 * discRadius a0 c * rem = 2 * discRadius a0 c * C0 * Real.exp (-κ * c) := by
      dsimp only [rem]; ring
    linarith only [hsplit_le, hmid_bd, hlobe_le, hrem_eq]

/-! ### Conclusion `(C1)` (`ft:C1`): Slope bound -/

/-- **Conclusion `(C1)` of Theorem FT (`ft:C1`)**: under `H1`, `H2`, and `FoldTipMeasurable`,
there exist `C ≥ 0` and `c₁ ≥ max c₀ S.cMin` such that every competitor `g` feasible at `T` for
`c ≥ c₁` obeys `T ≥ ξ_* c - C c^{1/3}`. -/
theorem ft_C1 {S : FoldTipSetting} {ch : FTChart S.scale} {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ}
    {δ : ℝ → ℝ → ℝ} (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ) :
    ∃ C c₁ : ℝ, 0 ≤ C ∧ max c0 S.cMin ≤ c₁ ∧
      ∀ c : ℝ, c₁ ≤ c → ∀ (T : ℝ) (g : S.Comp), S.feasible c T g →
        S.scale.slope * c - C * c ^ (1 / 3 : ℝ) ≤ T := by
  obtain ⟨η, hη_lim, hη_with⟩ := hH1.exists_eta
  obtain ⟨C0, hC0, κ, hκ, hEnv1⟩ := hH2.envelope 1 zero_lt_one
  obtain ⟨a0', Cξ, ha0'_pos, ha0'_le, hCξ, hsub_a0', hinv_a0'⟩ := ch.exists_shrunk_a0 hH2.a0_pos
  -- Choose `R₀ ≥ 1` with `ftEta C0 1 N0 q R₀ < 1/8`
  have hη_zero := ftEta_tendsto_zero hC0.le zero_le_one hH2.N0_nonneg hH2.q_nonneg
  obtain ⟨R₀_raw, hR₀_raw⟩ := eventually_atTop.mp (hη_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  let R₀ : ℝ := max R₀_raw 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hη_lt : ftEta C0 1 N0 q R₀ < 1 / 8 := hR₀_raw R₀ (le_max_left _ _)
  -- Asymptotic thresholds in `c`
  have hrem_zero : Tendsto (fun c : ℝ => 2 * discRadius a0 c * C0 * Real.exp (-κ * c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ => c * Real.exp (-κ * c)) atTop (𝓝 0) := by
      have hκc : Tendsto (fun c : ℝ => κ * c) atTop atTop :=
        tendsto_id.const_mul_atTop hκ
      have hexp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hκc
      have hdiv := hexp.div_const κ
      simp only [zero_div, pow_one, Function.comp_apply] at hdiv
      refine hdiv.congr' (Eventually.of_forall fun c => ?_)
      rw [show -(κ * c) = -κ * c by ring]; field_simp [hκ.ne']
    refine squeeze_zero' (Eventually.of_forall fun c => by unfold discRadius; positivity) ?_
      (by simpa only [mul_zero] using h1.const_mul (2 * a0 ^ 2 * C0))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
    have hrad : discRadius a0 c = a0 ^ 2 * c ^ (2 / 3 : ℝ) := by
      unfold discRadius
      rw [mul_pow, ← Real.rpow_natCast (c ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul (by linarith only [hc1])]
      norm_num
    have hc23 : c ^ (2 / 3 : ℝ) ≤ c := by
      conv_rhs => rw [← Real.rpow_one c]
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    rw [hrad]
    have hnn : 0 ≤ 2 * a0 ^ 2 * C0 * Real.exp (-κ * c) := by positivity
    nlinarith only [hc23, hnn]
  have hev : ∀ᶠ c : ℝ in atTop,
      max c0 S.cMin ≤ c ∧ 1 ≤ c ∧
      (∀ (T : ℝ) (g : S.Comp), S.feasible c T g → S.mass c g ≤ η c) ∧
      η c < 1 / 4 ∧
      ς c ≤ 1 ∧
      2 * discRadius a0 c * C0 * Real.exp (-κ * c) < 1 / 16 ∧
      δ 1 c < 1 / 16 ∧
      R₀ ≤ discRadius a0' c ∧
      Cξ * c ^ (-(1 / 3 : ℝ)) * R₀ ^ 2 ≤ c ^ (1 / 3 : ℝ) := by
    have hrad_top : Tendsto (fun c : ℝ => discRadius a0' c) atTop atTop := by
      have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop (sq_pos_of_pos ha0'_pos)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
      unfold discRadius
      rw [mul_pow, ← Real.rpow_natCast (c ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul (by linarith only [hc1])]
      norm_num
    have hq_ev : ∀ᶠ c : ℝ in atTop, Cξ * c ^ (-(1 / 3 : ℝ)) * R₀ ^ 2 ≤ c ^ (1 / 3 : ℝ) := by
      have h1 : Tendsto (fun c : ℝ => c ^ (1 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
      filter_upwards [eventually_ge_atTop (1 : ℝ), h1.eventually_ge_atTop (Cξ * R₀ ^ 2)] with c hc1 hge
      have hle1 : c ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
      have hnn : 0 ≤ Cξ * R₀ ^ 2 := by positivity
      nlinarith only [hle1, hnn, hge]
    exact (eventually_ge_atTop (max c0 S.cMin)).and <|
      (eventually_ge_atTop (1 : ℝ)).and <|
      hη_with.and <|
      (hη_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and <|
      (hH2.varsigma_tendsto.eventually (Iic_mem_nhds zero_lt_one)).and <|
      (hrem_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))).and <|
      ((hH2.lobe 1 zero_lt_one).1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))).and <|
      (hrad_top.eventually_ge_atTop R₀).and hq_ev
  obtain ⟨c₁_raw, hc₁_raw⟩ := eventually_atTop.mp hev
  let c₁ : ℝ := max c₁_raw (max c0 S.cMin)
  let C : ℝ := R₀ / S.scale.beta + 1
  refine ⟨C, c₁, by dsimp [C]; have := S.scale.beta_pos; positivity, le_max_right _ _, fun c hc T g hf => ?_⟩
  obtain ⟨hc_max, hc1, hmass_le, hη_small, hς_le1, hrem_lt, hδ_lt, hR₀_le, hq_le⟩ :=
    hc₁_raw c ((le_max_left _ _).trans hc)
  have hc0 : c0 ≤ c := (le_max_left _ _).trans hc_max
  have hcMin : S.cMin ≤ c := (le_max_right _ _).trans hc_max
  have hc_pos : 0 < c := by linarith only [hc1]
  have hdisc := hH2.disc c hc0
  -- Compare `T` with `x₀ := c Re ξ_c(R₀)`
  let x₀ : ℝ := c * (ch.xic c (R₀ : ℂ)).re
  have hR₀_abs : |R₀| ≤ discRadius a0' c := by rw [abs_of_pos hR₀_pos]; exact hR₀_le
  have hx₀_asymp := ch.xic_asymp_bound hc_pos hCξ hsub_a0' hinv_a0' R₀ hR₀_abs
  have hx₀_ge : S.scale.slope * c - C * c ^ (1 / 3 : ℝ) ≤ x₀ := by
    have h1 := (abs_le.mp hx₀_asymp.2).1
    dsimp only [C, x₀]
    nlinarith only [h1, hq_le]
  have hx₀_le : x₀ ≤ S.scale.slope * c + 1 * c ^ (1 / 3 : ℝ) := by
    have h1 := (abs_le.mp hx₀_asymp.2).2
    have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
    have hβ_pos : 0 < S.scale.beta := S.scale.beta_pos
    have hRβ : 0 < (R₀ / S.scale.beta) * c ^ (1 / 3 : ℝ) := by positivity
    dsimp only [x₀]
    nlinarith only [h1, hq_le, hRβ]
  by_contra hbad
  push Not at hbad
  have hT_lt : T < x₀ := lt_of_lt_of_le hbad hx₀_ge
  have hBelow : S.Below c 1 g := ⟨T, hT_lt.le.trans hx₀_le, hf⟩
  -- Negative part of `Ψ_g` lies in `(0, T) ⊆ tailRegion c R₀`
  have hneg_mass := S.neg_mass_ge hM hcMin hf
  have hmass_bd : S.mass c g ≤ η c := hmass_le T g hf
  have hneg_gt : (3 / 8 : ℝ) < ∫ x in Ioi (0 : ℝ), max 0 (-S.Psi c g x) := by
    linarith only [hneg_mass, hmass_bd, hη_small]
  -- Every `x ∈ (0, T)` lies in `tailRegion c R₀`
  have hIoo_sub : Ioo (0 : ℝ) T ⊆ ch.tailRegion c R₀ := by
    intro x ⟨hx0, hxT⟩
    refine ⟨hx0, ?_⟩
    by_cases hleft : x / c ≤ S.scale.slope - ch.r0
    · exact Or.inl hleft
    · right
      push Not at hleft
      have hx_lt_x0 : x / c < (ch.xic c (R₀ : ℂ)).re := by
        rw [div_lt_iff₀ hc_pos]
        calc x < T := hxT
          _ < x₀ := hT_lt
          _ = (ch.xic c (R₀ : ℂ)).re * c := by dsimp [x₀]; ring
      have ha0'_disc : discRadius a0' c ≤ discRadius a0 c := by
        unfold discRadius
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right ha0'_le (Real.rpow_nonneg hc_pos.le _)) 2
      have hR₀_props := (ch.xic_real_properties hc_pos hdisc).1 R₀ (hR₀_abs.trans ha0'_disc)
      have hξ0_mem : (ch.xic c (R₀ : ℂ)).re ∈ Ioo (S.scale.slope - ch.r0) (S.scale.slope + ch.r0) := by
        have := abs_lt.mp hR₀_props.2.1; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
      have hx_mem : x / c ∈ Ioo (S.scale.slope - ch.r0) (S.scale.slope + ch.r0) :=
        ⟨hleft, lt_trans hx_lt_x0 hξ0_mem.2⟩
      have hx_abs : |x / c - S.scale.slope| < ch.r0 :=
        abs_lt.mpr ⟨by linarith only [hx_mem.1], by linarith only [hx_mem.2]⟩
      refine ⟨hx_abs, ?_⟩
      have hanti_u := ch.uInfR_strictAnti hx_mem hξ0_mem hx_lt_x0
      have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
      have hu_x : (ch.uc c ((x / c : ℝ) : ℂ)).re = c ^ (2 / 3 : ℝ) * ch.uInfR (x / c) := by
        unfold FTChart.uc FTChart.uInfR
        rw [Complex.re_ofReal_mul]
      have hu_x0 : (ch.uc c (((ch.xic c (R₀ : ℂ)).re : ℝ) : ℂ)).re = R₀ := by
        have hξ_eq : (((ch.xic c (R₀ : ℂ)).re : ℝ) : ℂ) = ch.xic c (R₀ : ℂ) :=
          Complex.ext rfl hR₀_props.1.symm
        rw [hξ_eq, (ch.xic_analyticOnNhd hc_pos hdisc).2 (R₀ : ℂ)
          (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hR₀_abs.trans ha0'_disc) |>.2]
        simp only [Complex.ofReal_re]
      have hu_x0' : c ^ (2 / 3 : ℝ) * ch.uInfR (ch.xic c (R₀ : ℂ)).re = R₀ := by
        have htmp : (ch.uc c (((ch.xic c (R₀ : ℂ)).re : ℝ) : ℂ)).re =
            c ^ (2 / 3 : ℝ) * ch.uInfR (ch.xic c (R₀ : ℂ)).re := by
          unfold FTChart.uc FTChart.uInfR; rw [Complex.re_ofReal_mul]
        linarith only [htmp, hu_x0]
      rw [hu_x, ← hu_x0']
      exact mul_lt_mul_of_pos_left hanti_u hc23_pos
  -- Bound `∫_{Ioi 0} max 0 (-Ψ_g)` by `∫_{tailRegion c R₀} |Ψ_g|`
  have hPsi_int : IntegrableOn (S.Psi c g) (Ioi 0) := hM c hcMin T g hf
  have hneg_int : IntegrableOn (fun x => max 0 (-S.Psi c g x)) (Ioi 0) :=
    hPsi_int.abs.mono' ((continuous_const.max continuous_neg).comp_aestronglyMeasurable
      hPsi_int.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le (abs_nonneg _) (neg_le_abs _))
  have hneg_eq_Ioo : ∫ x in Ioi (0 : ℝ), max 0 (-S.Psi c g x) =
      ∫ x in Ioo (0 : ℝ) T, max 0 (-S.Psi c g x) := by
    have hsplit : Ioi (0 : ℝ) = Ioo (0 : ℝ) T ∪ (Ioi (0 : ℝ) ∩ Ici T) := by
      ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_inter_iff, mem_Ici]
      constructor
      · intro hx0; rcases lt_or_ge x T with h | h; exact Or.inl ⟨hx0, h⟩; exact Or.inr ⟨hx0, h⟩
      · rintro (⟨hx0, _⟩ | ⟨hx0, _⟩) <;> exact hx0
    have hdisj : Disjoint (Ioo (0 : ℝ) T) (Ioi (0 : ℝ) ∩ Ici T) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1.2 h2.2
    have hzero : ∫ x in Ioi (0 : ℝ) ∩ Ici T, max 0 (-S.Psi c g x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
        max_eq_left (by linarith only [S.Psi_nonneg_of_feasible hcMin hf hx.1 hx.2])
    rw [hsplit, setIntegral_union hdisj (measurableSet_Ioi.inter measurableSet_Ici)
      (hneg_int.mono_set Ioo_subset_Ioi_self) (hneg_int.mono_set inter_subset_left), hzero, add_zero]
  have hneg_le_tail : ∫ x in Ioi (0 : ℝ), max 0 (-S.Psi c g x) ≤
      ∫ x in ch.tailRegion c R₀, |S.Psi c g x| := by
    rw [hneg_eq_Ioo]
    calc ∫ x in Ioo (0 : ℝ) T, max 0 (-S.Psi c g x)
        ≤ ∫ x in Ioo (0 : ℝ) T, |S.Psi c g x| :=
          setIntegral_mono_on (hneg_int.mono_set Ioo_subset_Ioi_self)
            (IntegrableOn.mono_set hPsi_int.abs Ioo_subset_Ioi_self) measurableSet_Ioo fun _ _ =>
              max_le (abs_nonneg _) (neg_le_abs _)
      _ ≤ ∫ x in ch.tailRegion c R₀, |S.Psi c g x| :=
          setIntegral_mono_set (IntegrableOn.mono_set hPsi_int.abs fun _ hx => hx.1)
            (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hIoo_sub)
  have hL1 := ft_L1 hH2 zero_lt_one hC0 zero_le_one hEnv1 hc0 hcMin hς_le1 hBelow hR₀_pos
  linarith only [hneg_gt, hneg_le_tail, hL1, hη_lt, hrem_lt, hδ_lt]

/-- `EReal` threshold form of `(C1)`: `thresholdEReal S c ≥ ξ_* c - C c^{1/3}` for `c ≥ c₁`
(holds even when no feasible competitor exists at `c`, since `thresholdEReal S c = ⊤`). -/
theorem ft_C1_threshold {S : FoldTipSetting} {ch : FTChart S.scale} {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ}
    {δ : ℝ → ℝ → ℝ} (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ) :
    ∃ C c₁ : ℝ, 0 ≤ C ∧ max c0 S.cMin ≤ c₁ ∧
      ∀ c : ℝ, c₁ ≤ c →
        ((S.scale.slope * c - C * c ^ (1 / 3 : ℝ) : ℝ) : EReal) ≤ S.thresholdEReal c := by
  obtain ⟨C, c₁, hC, hc₁, hlow⟩ := ft_C1 hM hH1 hH2
  refine ⟨C, c₁, hC, hc₁, fun c hc => ?_⟩
  unfold FoldTipSetting.thresholdEReal
  refine le_sInf ?_
  rintro _ ⟨T, ⟨g, hf⟩, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hlow c hc T g hf)

/-! ### Deriving `FoldChart.ChartCoverage` from `H1` and `H2` (for `fto1:thm`, `fto1:sub`) -/

/-- **Chart coverage derived from `H1` and `H2`**: for any `u_* < 0` and the `FoldChart` built
from `ch : FTChart S.scale` (via `exists_shrunk_a0`), `FoldChart.ChartCoverage` holds for
`Feasible c T := ∃ g, S.feasible c T g` (or any stronger feasibility predicate `P c T → ∃ g, S.feasible c T g`)
for all sufficiently large `c`. -/
theorem ft_chartCoverage_of_H1_H2 {S : FoldTipSetting} {ch : FTChart S.scale} {c0 a0 N0 q : ℝ}
    {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ} (hM : FoldTipMeasurable S) (hH1 : FTH1 S)
    (hH2 : FTH2 S ch c0 a0 N0 q ς δ) (ustar : ℝ)
    (Feasible : ℝ → ℝ → Prop) (hFeas : ∀ c T, Feasible c T → ∃ g : S.Comp, S.feasible c T g) :
    ∃ (a0' Cξ : ℝ) (hCξ : 0 ≤ Cξ)
      (hsub : closedBall (0 : ℂ) (a0' ^ 2) ⊆ ch.uInf '' ball (S.scale.slope : ℂ) ch.r0)
      (hinv : ∀ w ∈ closedBall (0 : ℂ) (a0' ^ 2),
        S.scale.slope / 2 ≤ (ch.xiInf w).re ∧
        ‖ch.xiInf w - ((S.scale.slope : ℂ) - w / (S.scale.beta : ℂ))‖ ≤ Cξ * ‖w‖ ^ 2)
      (C1 : ℝ),
      max (ch.toFoldChart hCξ hsub hinv).C0 (max c0 S.cMin) ≤ C1 ∧
      (∀ c : ℝ, C1 ≤ c → |ustar| ≤ (ch.toFoldChart hCξ hsub hinv).U c) ∧
      (ch.toFoldChart hCξ hsub hinv).ChartCoverage Feasible ustar C1 := by
  obtain ⟨A₁, c₁, hA₁, hc₁, hC1⟩ := ft_C1 hM hH1 hH2
  obtain ⟨a0', Cξ, ha0'_pos, ha0'_le, hCξ, hsub, hinv⟩ := ch.exists_shrunk_a0 hH2.a0_pos
  -- For large `c`: `|ustar| ≤ A_c'²`, and `Δ(A_c'²) ≤ ξ_* c - A₁ c^{1/3}`
  -- Note `Δ(A_c'²) = c Re ξ_c(A_c'²) ≤ ξ_* c - (A_c'² / β) c^{1/3} + Cξ c^{-1/3} (A_c'²)²`
  -- Wait: on `w = a0'^2`, `ξ_∞(a0'^2) < ξ_∞(0) = ξ_*`! So `c Re ξ_c(A_c'²) = c * (ξ_∞(a0'^2)).re ≤ ξ_* c - δ₀ c`!
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) (a0' ^ 2) := mem_closedBall_self (sq_nonneg _)
  have ha_mem : ((a0' ^ 2 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) (a0' ^ 2) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hxi_lt : (ch.xiInf ((a0' ^ 2 : ℝ) : ℂ)).re < S.scale.slope := by
    have hdisc1 : closedBall (0 : ℂ) (discRadius a0' 1) ⊆ ch.uc 1 '' ball (S.scale.slope : ℂ) ch.r0 := by
      intro v hv
      have hrad1 : discRadius a0' 1 = a0' ^ 2 := by unfold discRadius; simp
      rw [hrad1] at hv
      obtain ⟨ξ, hξ, hEq⟩ := hsub hv
      exact ⟨ξ, hξ, by unfold FTChart.uc; simpa using hEq⟩
    have hanti1 := (ch.xic_real_properties zero_lt_one hdisc1).2
    have hrad1 : discRadius a0' 1 = a0' ^ 2 := by unfold discRadius; simp
    have h1 := hanti1 (by rw [hrad1]; exact ⟨by linarith only [sq_nonneg a0'], sq_nonneg a0'⟩)
      (by rw [hrad1]; exact ⟨by linarith only [sq_nonneg a0'], le_rfl⟩) (sq_pos_of_pos ha0'_pos)
    have hx0 : (ch.xic 1 0).re = S.scale.slope := by
      rw [ch.xic_eq_xiInf zero_lt_one (hdisc1 (by rw [hrad1]; exact h0_mem))]
      simp only [Real.one_rpow, Complex.ofReal_one, div_one]
      rw [← ch.uInf_slope, ch.xiInf_analyticOnNhd.2.2.2 _ (mem_ball_self ch.r0_pos)]
      rfl
    have hxa : (ch.xic 1 ((a0' ^ 2 : ℝ) : ℂ)).re = (ch.xiInf ((a0' ^ 2 : ℝ) : ℂ)).re := by
      rw [ch.xic_eq_xiInf zero_lt_one (hdisc1 (by rw [hrad1]; exact ha_mem))]
      simp
    simp only [Complex.ofReal_zero] at h1
    linarith only [h1, hx0, hxa]
  set δ₀ : ℝ := S.scale.slope - (ch.xiInf ((a0' ^ 2 : ℝ) : ℂ)).re
  have hδ₀_pos : 0 < δ₀ := sub_pos.mpr hxi_lt
  have hev : ∀ᶠ c : ℝ in atTop,
      max 1 (max c₁ (max c0 S.cMin)) ≤ c ∧
      |ustar| ≤ discRadius a0' c ∧
      A₁ * c ^ (1 / 3 : ℝ) ≤ δ₀ * c := by
    have hrad_top : Tendsto (fun c : ℝ => discRadius a0' c) atTop atTop := by
      have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop (sq_pos_of_pos ha0'_pos)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
      unfold discRadius
      rw [mul_pow, ← Real.rpow_natCast (c ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul (by linarith only [hc1])]
      norm_num
    have h23_top : Tendsto (fun c : ℝ => c ^ (2 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    have hlin : ∀ᶠ c : ℝ in atTop, A₁ * c ^ (1 / 3 : ℝ) ≤ δ₀ * c := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), h23_top.eventually_ge_atTop (A₁ / δ₀)] with c hc1 hge
      have hc_pos : 0 < c := by linarith only [hc1]
      have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
      have hprod : c ^ (1 / 3 : ℝ) * c ^ (2 / 3 : ℝ) = c := by rw [← Real.rpow_add hc_pos]; norm_num
      have h1 : A₁ ≤ δ₀ * c ^ (2 / 3 : ℝ) := (div_le_iff₀ hδ₀_pos).mp hge |> fun h => by linarith only [h]
      have h2 := mul_le_mul_of_nonneg_right h1 hc13_pos.le
      have h3 : δ₀ * c ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) = δ₀ * c := by
        calc δ₀ * c ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) = δ₀ * (c ^ (1 / 3 : ℝ) * c ^ (2 / 3 : ℝ)) := by ring
          _ = δ₀ * c := by rw [hprod]
      linarith only [h2, h3]
    exact (eventually_ge_atTop _).and <| (hrad_top.eventually_ge_atTop |ustar|).and hlin
  obtain ⟨C1_raw, hC1_raw⟩ := eventually_atTop.mp hev
  let C1 : ℝ := max C1_raw (max 1 (max c₁ (max c0 S.cMin)))
  refine ⟨a0', Cξ, hCξ, hsub, hinv, C1, ?_, ?_, ?_⟩
  · show max 1 (max c0 S.cMin) ≤ C1
    exact max_le ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · intro c hc
    exact (hC1_raw c ((le_max_left _ _).trans hc)).2.1
  · refine (ch.toFoldChart hCξ hsub hinv).chartCoverage_of_C1 (A₁ := A₁)
      (fun c hc => (hC1_raw c ((le_max_left _ _).trans hc)).2.1) ?_ ?_ ?_
    · intro c hc
      have h1 := (hC1_raw c ((le_max_left _ _).trans hc)).1
      have hc0 : c0 ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h1)))
      have hc_pos : 0 < c := lt_of_lt_of_le hH2.c0_pos hc0
      have ha0'_disc : discRadius a0' c ≤ discRadius a0 c := by
        unfold discRadius
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right ha0'_le (Real.rpow_nonneg hc_pos.le _)) 2
      have han := (ch.xic_analyticOnNhd hc_pos (hH2.disc c hc0)).1
      have hU : |ustar| ≤ discRadius a0' c := (hC1_raw c ((le_max_left _ _).trans hc)).2.1
      refine continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        (han.continuousOn.comp continuous_ofReal.continuousOn fun u hu => ?_))
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have hu' : ustar ≤ u ∧ u ≤ discRadius a0' c := hu
      exact (abs_le.mpr ⟨by linarith only [hu'.1, neg_abs_le ustar, hU], hu'.2⟩).trans ha0'_disc
    · intro c hc
      obtain ⟨h1, _, hlin⟩ := hC1_raw c ((le_max_left _ _).trans hc)
      have hc0 : c0 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h1))
      have hc_pos : 0 < c := lt_of_lt_of_le hH2.c0_pos hc0
      have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
      have hrad : discRadius a0' c = a0' ^ 2 * c ^ (2 / 3 : ℝ) := by
        unfold discRadius
        rw [mul_pow, ← Real.rpow_natCast (c ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hc_pos.le]
        norm_num
      have hdisc_a0' : closedBall (0 : ℂ) (discRadius a0' c) ⊆ ch.uc c '' ball (S.scale.slope : ℂ) ch.r0 :=
        (closedBall_subset_closedBall (by
          unfold discRadius
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right ha0'_le (Real.rpow_nonneg hc_pos.le _)) 2)).trans (hH2.disc c hc0)
      have hmem : ((discRadius a0' c : ℝ) : ℂ) ∈ closedBall (0 : ℂ) (discRadius a0' c) := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by unfold discRadius; positivity)]
      change c * (ch.xic c ((discRadius a0' c : ℝ) : ℂ)).re ≤ S.scale.slope * c - A₁ * c ^ (1 / 3 : ℝ)
      rw [ch.xic_eq_xiInf hc_pos (hdisc_a0' hmem)]
      have hdiv : ((discRadius a0' c : ℝ) : ℂ) / ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) = ((a0' ^ 2 : ℝ) : ℂ) := by
        rw [hrad, Complex.ofReal_mul]
        exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hc23_pos.ne')
      rw [hdiv]
      dsimp only [δ₀] at hlin
      nlinarith only [hlin]
    · intro c hc T hFT
      have h1 := (hC1_raw c ((le_max_left _ _).trans hc)).1
      have hc₁' : c₁ ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
      obtain ⟨g, hf⟩ := hFeas c T hFT
      exact hC1 c hc₁' T g hf

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_L1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_L1

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C1

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C1_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C1_threshold

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_chartCoverage_of_H1_H2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_chartCoverage_of_H1_H2

end FormalResearch.ModularBootstrap.FoldTip
