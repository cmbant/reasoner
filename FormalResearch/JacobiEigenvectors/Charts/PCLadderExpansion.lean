module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCLadder
public import FormalResearch.JacobiEigenvectors.Charts.WeberFlowExpansion
public import FormalResearch.JacobiEigenvectors.Charts.WeberLangerZero
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrectorEngine

/-!
# Paper J, Phase III soft half: PC ladder `h`-expansion, `V̄₀ > 0`, and `K = 0` engine

Source: `charts.tex` `lem:cha-PCcoord`, `thm:cha-PC`, `eq:cha-defect-odd`; `engine.tex` `thm:eng-corr`.

Establishes the parabolic-cylinder analogue of `WeberLadderExpansion.lean` + `BulkWeberCorrectorEngine.lean`:

1. **Flow identification & `h = 0` evaluation** (`pcPiP_eq_wFlow`, `pcPiM_eq_wFlow`, `pcPiP_zero`,
   `pcPiM_zero`, `pcV0bar`, `pcLanger0`, `V0fun_pc`, `M0fun_pc`):
   `qPC ζ μh u h s = qWeb (ζ u) (μh h) h s`, so `pcPiP` and `pcPiM` are literally `wFlow`
   at `Z = ζ u`, `V = μh h`, and `s = pcStepUp / pcStepDn`. At `h = 0`:
   `V_0(u) = P_0(u) Π_-(u, 0)_{0,1} = -P_0(u) weberFlowB (ζ(u)^2/4 - μh(0)) (ζ'(u)) = -pcV0bar`.
2. **Strict positivity of `pcV0bar`** (`weberF2_ge_sin_one`, `pcV0bar_ge_of_bounds`):
   for `w ≥ -1`, `weberF2 w ≥ sin 1 > 0`, so `pcV0bar ≥ e0 * dm * sin 1 > 0` whenever
   `P_0 ≥ e0 > 0`, `0 < dm ≤ ζ' ≤ dp`, and `μ_0 * dp^2 ≤ 1`.
3. **Uniform `PAF S 3` expansion** (`pc_symbolExp_family`, `pc_model_family_facts`):
   by `weber_flow_paf` and `paf_dquot`, all entries of `pcPiP`, `pcPiM`, `Fcas`, and `defectRow`
   have uniform order-3 expansions in `h`.
4. **Parity upgrade & `K = 0` engine** (`paf3_odd_of_sq_bound`, `pc_K0_engine`):
   `LocalCorrSetting 0` + `LocalCorrectors 0` with `c_0 = -1` and `g_0 = (pcV0bar)^{-1/2}` gives
   `Fcas = -1 + O(h^2)` and `defectRow ... 1 = O(h^3)` (from parity + `O(h^2)`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology
open FormalResearch.JacobiEigenvectors.Engine

/-! ### Section 1: Flow identification and `h = 0` formulas -/

lemma qPC_eq_qWeb (ζ μh : ℝ → ℝ) (u h : ℝ) : qPC ζ μh u h = qWeb (ζ u) (μh h) h := by
  funext s; unfold qPC qWeb; ring

private lemma odeFund_eq_of_eq {q1 q2 : ℝ → ℝ} (h1 : Continuous q1) (h2 : Continuous q2)
    (h : q1 = q2) (a b : ℝ) : odeFund q1 h1 a b = odeFund q2 h2 a b := by
  subst h; rfl

lemma pcPiP_eq_wFlow (ζ μh : ℝ → ℝ) (u h : ℝ) :
    pcPiP ζ μh u h = wFlow (ζ u) (μh h) h (pcStepUp ζ u h) :=
  odeFund_eq_of_eq (continuous_qPC ζ μh u h) (continuous_qWeb (ζ u) (μh h) h)
    (qPC_eq_qWeb ζ μh u h) 0 (pcStepUp ζ u h)

lemma pcPiM_eq_wFlow (ζ μh : ℝ → ℝ) (u h : ℝ) :
    pcPiM ζ μh u h = wFlow (ζ u) (μh h) h (pcStepDn ζ u h) :=
  odeFund_eq_of_eq (continuous_qPC ζ μh u h) (continuous_qWeb (ζ u) (μh h) h)
    (qPC_eq_qWeb ζ μh u h) 0 (pcStepDn ζ u h)

lemma pcStepUp_eq (ζ : ℝ → ℝ) (u h : ℝ) :
    pcStepUp ζ u h = if h = 0 then (1 - 0) * deriv ζ u else (ζ (u + 1 * h) - ζ (u + 0 * h)) / h := by
  unfold pcStepUp; split_ifs <;> simp

lemma pcStepDn_eq (ζ : ℝ → ℝ) (u h : ℝ) :
    pcStepDn ζ u h = if h = 0 then (-1 - 0) * deriv ζ u else (ζ (u + (-1) * h) - ζ (u + 0 * h)) / h := by
  unfold pcStepDn; split_ifs <;> simp [sub_eq_add_neg]

lemma pcStepDn_shift (ζ : ℝ → ℝ) (s h : ℝ) :
    pcStepDn ζ (s + h / 2) h =
      if h = 0 then (-1 / 2 - 1 / 2) * deriv ζ s else (ζ (s + (-1 / 2) * h) - ζ (s + (1 / 2) * h)) / h := by
  unfold pcStepDn
  split_ifs with hh
  · simp [hh]; ring
  · congr 1; ring_nf

/-- `pcPiP` at `h = 0` equals the constant-coefficient fundamental matrix at `q = ζ(u)^2/4 - μh(0)`. -/
lemma pcPiP_zero (ζ μh : ℝ → ℝ) (u : ℝ) :
    pcPiP ζ μh u 0 =
      !![weberFlowA (ζ u ^ 2 / 4 - μh 0) (deriv ζ u),
         weberFlowB (ζ u ^ 2 / 4 - μh 0) (deriv ζ u);
        (ζ u ^ 2 / 4 - μh 0) * weberFlowB (ζ u ^ 2 / 4 - μh 0) (deriv ζ u),
         weberFlowA (ζ u ^ 2 / 4 - μh 0) (deriv ζ u)] := by
  rw [pcPiP_eq_wFlow]
  have hc : ∀ s, qWeb (ζ u) (μh 0) 0 s = ζ u ^ 2 / 4 - μh 0 := fun s => by unfold qWeb; ring
  have h := odeFund_const (qWeb (ζ u) (μh 0) 0) (continuous_qWeb _ _ _) _ hc (pcStepUp ζ u 0)
  simpa [wFlow, pcStepUp] using h

/-- `pcPiM` at `h = 0` equals the constant-coefficient fundamental matrix at `q = ζ(u)^2/4 - μh(0)`
evaluated at `-deriv ζ u`. -/
lemma pcPiM_zero (ζ μh : ℝ → ℝ) (u : ℝ) :
    pcPiM ζ μh u 0 =
      !![weberFlowA (ζ u ^ 2 / 4 - μh 0) (deriv ζ u),
         -weberFlowB (ζ u ^ 2 / 4 - μh 0) (deriv ζ u);
        -((ζ u ^ 2 / 4 - μh 0) * weberFlowB (ζ u ^ 2 / 4 - μh 0) (deriv ζ u)),
         weberFlowA (ζ u ^ 2 / 4 - μh 0) (deriv ζ u)] := by
  rw [pcPiM_eq_wFlow]
  have hc : ∀ s, qWeb (ζ u) (μh 0) 0 s = ζ u ^ 2 / 4 - μh 0 := fun s => by unfold qWeb; ring
  have h := odeFund_const (qWeb (ζ u) (μh 0) 0) (continuous_qWeb _ _ _) _ hc (pcStepDn ζ u 0)
  simpa [wFlow, pcStepDn, weberFlowA_neg, weberFlowB_neg] using h

/-- Positive PC transport weight `V̄₀(u) = P₀(u) · weberFlowB(ζ(u)^2/4 - μ₀, ζ'(u))`. -/
def pcV0bar (pp0 ζ : ℝ → ℝ) (μ0 u : ℝ) : ℝ :=
  pp0 u * weberFlowB (ζ u ^ 2 / 4 - μ0) (deriv ζ u)

/-- PC leading corrector `g₀ = V̄₀^{-1/2} = √(1 / V̄₀)`. -/
def pcG0 (pp0 ζ : ℝ → ℝ) (μ0 u : ℝ) : ℝ :=
  Real.sqrt (1 / pcV0bar pp0 ζ μ0 u)

/-- PC Langer symbol `2 P₀(u) · weberFlowA(ζ(u)^2/4 - μ₀, ζ'(u))`. -/
def pcLanger0 (pp0 ζ : ℝ → ℝ) (μ0 u : ℝ) : ℝ :=
  2 * pp0 u * weberFlowA (ζ u ^ 2 / 4 - μ0) (deriv ζ u)

lemma V0fun_pc (pp : ℝ → ℝ → ℝ) (ζ μh : ℝ → ℝ) (u : ℝ) :
    V0fun pp (pcPiM ζ μh) u = -pcV0bar (fun s => pp s 0) ζ (μh 0) u := by
  unfold V0fun pcV0bar
  rw [pcPiM_zero]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg]

lemma pcPiP_add_pcPiM_zero (pp : ℝ → ℝ → ℝ) (ζ μh : ℝ → ℝ) (u : ℝ) :
    pp u 0 * (pcPiP ζ μh u 0 0 0 + pcPiM ζ μh u 0 0 0) =
      pcLanger0 (fun s => pp s 0) ζ (μh 0) u := by
  rw [pcPiP_zero, pcPiM_zero]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, pcLanger0]
  ring

lemma M0fun_pc (pp : ℝ → ℝ → ℝ) (ζ μh : ℝ → ℝ) (u : ℝ) :
    M0fun pp (pcPiM ζ μh) u =
      -(pp u 0 * ((ζ u ^ 2 / 4 - μh 0) * weberFlowB (ζ u ^ 2 / 4 - μh 0) (deriv ζ u))) := by
  unfold M0fun
  rw [pcPiM_zero]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### Section 2: Strict positivity of `weberF2` on `[-1, ∞)` and `pcV0bar > 0` -/

/-- For all `w ≥ -1`, `Real.sin 1 ≤ weberF2 w`. -/
lemma weberF2_ge_sin_one {w : ℝ} (hw : -1 ≤ w) : Real.sin 1 ≤ weberF2 w := by
  rcases lt_trichotomy w 0 with hneg | rfl | hpos
  · rw [weberF2_of_neg hneg]
    set t : ℝ := Real.sqrt (-w)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
    have ht_le1 : t ≤ 1 := by
      have : -w ≤ 1 := by linarith
      calc t = Real.sqrt (-w) := rfl
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
        _ = 1 := Real.sqrt_one
    rw [le_div_iff₀ ht_pos]
    -- `t * sin 1 ≤ sin t` for `t ∈ (0, 1]` by concavity of `sin` on `[0, π]`
    have hconc : ConcaveOn ℝ (Icc 0 Real.pi) Real.sin :=
      concaveOn_of_deriv2_nonpos (convex_Icc 0 Real.pi) Real.continuous_sin.continuousOn (by fun_prop) (by fun_prop)
        fun x hx => by
          rw [interior_Icc] at hx
          have h1 : deriv (deriv Real.sin) x = -Real.sin x := by
            rw [Real.deriv_sin, Real.deriv_cos]
          change deriv (deriv Real.sin) x ≤ 0
          rw [h1]
          linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le]
    have h0mem : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have h1mem : (1 : ℝ) ∈ Icc 0 Real.pi := ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩
    have hcomb := hconc.2 h0mem h1mem (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.sin_zero] at hcomb
    linarith
  · rw [weberF2_zero]
    exact Real.sin_le_one 1
  · rw [weberF2_of_pos hpos]
    set t : ℝ := Real.sqrt w
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hpos
    have h1 : 1 ≤ Real.sinh t / t := by
      rw [one_le_div ht_pos]
      -- `t ≤ sinh t` for `t ≥ 0` since `(sinh t - t)' = cosh t - 1 ≥ 0`
      have hmono : MonotoneOn (fun x => Real.sinh x - x) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x _ => by
          have hd : HasDerivAt (fun x => Real.sinh x - x) (Real.cosh x - 1) x :=
            (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
          rw [hd.deriv]
          linarith [Real.one_le_cosh x]
      have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht_pos.le ht_pos.le
      simp only [Real.sinh_zero, sub_zero] at h0
      linarith
    exact (Real.sin_le_one 1).trans h1

/-- Uniform lower bound on `pcV0bar` when `pp0 ≥ e0 > 0`, `0 < dm ≤ ζ' ≤ dp`, and `μ0 * dp^2 ≤ 1`. -/
lemma pcV0bar_ge_of_bounds {pp0 ζ : ℝ → ℝ} {μ0 e0 dm dp u : ℝ}
    (he0 : 0 < e0) (hdm : 0 < dm) (hpp : e0 ≤ pp0 u)
    (hd1 : dm ≤ deriv ζ u) (hd2 : deriv ζ u ≤ dp) (hμ : μ0 * dp ^ 2 ≤ 1) :
    e0 * (dm * Real.sin 1) ≤ pcV0bar pp0 ζ μ0 u := by
  unfold pcV0bar weberFlowB
  have hdpos : 0 < deriv ζ u := lt_of_lt_of_le hdm hd1
  have hw : -1 ≤ (ζ u ^ 2 / 4 - μ0) * deriv ζ u ^ 2 := by
    have hsq : deriv ζ u ^ 2 ≤ dp ^ 2 := pow_le_pow_left₀ hdpos.le hd2 2
    have h1 : μ0 * deriv ζ u ^ 2 ≤ 1 := by
      rcases le_or_gt μ0 0 with hle | hpos
      · exact (mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)).trans zero_le_one
      · exact (mul_le_mul_of_nonneg_left hsq hpos.le).trans hμ
    nlinarith [sq_nonneg (ζ u), sq_nonneg (deriv ζ u)]
  have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hF2 : Real.sin 1 ≤ weberF2 ((ζ u ^ 2 / 4 - μ0) * deriv ζ u ^ 2) := weberF2_ge_sin_one hw
  have hB : dm * Real.sin 1 ≤ deriv ζ u * weberF2 ((ζ u ^ 2 / 4 - μ0) * deriv ζ u ^ 2) :=
    mul_le_mul hd1 hF2 hsin.le hdpos.le
  exact mul_le_mul hpp hB (by positivity) (he0.le.trans hpp)

/-! ### Section 3: Smoothness of `pcV0bar`, `pcG0`, `M0fun_pc`, and `pc_adj_Pi` -/

lemma pcV0bar_contDiffAt {pp0 ζ : ℝ → ℝ} {μ0 u : ℝ} {n : ℕ}
    (hζ : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) ζ u)
    (hP : ContDiffAt ℝ (n : WithTop ℕ∞) pp0 u) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (pcV0bar pp0 ζ μ0) u := by
  have hζ' : ContDiffAt ℝ (n : WithTop ℕ∞) (deriv ζ) u :=
    hζ.derivWithin (m := (n : WithTop ℕ∞)) (by exact_mod_cast le_rfl)
  have hζn : ContDiffAt ℝ (n : WithTop ℕ∞) ζ u := hζ.of_le (by exact_mod_cast Nat.le_succ n)
  have hq : ContDiffAt ℝ (n : WithTop ℕ∞) (fun v => (ζ v ^ 2 / 4 - μ0) * deriv ζ v ^ 2) u :=
    (((hζn.pow 2).div_const 4).sub contDiffAt_const).mul (hζ'.pow 2)
  exact hP.mul (hζ'.mul (weberF2_contDiff.contDiffAt.comp u hq))

lemma pcG0_contDiffAt {pp0 ζ : ℝ → ℝ} {μ0 u : ℝ} {n : ℕ}
    (hζ : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) ζ u)
    (hP : ContDiffAt ℝ (n : WithTop ℕ∞) pp0 u)
    (hV : 0 < pcV0bar pp0 ζ μ0 u) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (pcG0 pp0 ζ μ0) u :=
  ((contDiffAt_const.div (pcV0bar_contDiffAt hζ hP) hV.ne').sqrt (div_pos one_pos hV).ne')

lemma pc_adj_Pi (ζ μh : ℝ → ℝ) (u h : ℝ) :
    pcPiP ζ μh u h = Matrix.adjugate (pcPiM ζ μh (u + h) h) := by
  have heq : ∀ t, qPC ζ μh (u + h) h t = qPC ζ μh u h (t + pcStepUp ζ u h) := fun t => by
    dsimp [qPC, pcStepUp]
    by_cases hh : h = 0
    · simp [hh]
    · simp only [hh, ↓reduceIte]
      have : ζ (u + h) + h * t = ζ u + h * (t + (ζ (u + h) - ζ u) / h) := by field_simp [hh]; ring
      rw [this]
  have hstep : pcStepDn ζ (u + h) h = -pcStepUp ζ u h := by
    dsimp [pcStepDn, pcStepUp]
    by_cases hh : h = 0
    · simp [hh]
    · simp [hh, add_sub_cancel_right]; ring
  have hprod : pcPiM ζ μh (u + h) h * pcPiP ζ μh u h = 1 := by
    rw [pcPiM, pcPiP, hstep]
    exact odeFund_shift_mul_cancel (continuous_qPC ζ μh u h) (continuous_qPC ζ μh (u + h) h)
      (pcStepUp ζ u h) heq
  have hdet : (pcPiM ζ μh (u + h) h).det = 1 :=
    odeFund_det (qPC ζ μh (u + h) h) (continuous_qPC ζ μh (u + h) h) 0 (pcStepDn ζ (u + h) h)
  have hadj : Matrix.adjugate (pcPiM ζ μh (u + h) h) * pcPiM ζ μh (u + h) h = 1 := by
    rw [Matrix.adjugate_mul, hdet, one_smul]
  calc pcPiP ζ μh u h = 1 * pcPiP ζ μh u h := (Matrix.one_mul _).symm
    _ = (Matrix.adjugate (pcPiM ζ μh (u + h) h) * pcPiM ζ μh (u + h) h) * pcPiP ζ μh u h := by rw [hadj]
    _ = Matrix.adjugate (pcPiM ζ μh (u + h) h) * (pcPiM ζ μh (u + h) h * pcPiP ζ μh u h) := Matrix.mul_assoc _ _ _
    _ = Matrix.adjugate (pcPiM ζ μh (u + h) h) := by rw [hprod, Matrix.mul_one]

lemma pc_par_Pi (ζ μh : ℝ → ℝ) (hμ_even : ∀ h, μh (-h) = μh h) (u h : ℝ) :
    pcPiP ζ μh u (-h) = Sg * pcPiM ζ μh u h * Sg := by
  have heq : ∀ s, qPC ζ μh u (-h) (-s) = qPC ζ μh u h s := fun s => by
    dsimp [qPC]; rw [hμ_even h]; ring
  have hstep : -pcStepDn ζ u h = pcStepUp ζ u (-h) := by
    dsimp [pcStepDn, pcStepUp]
    by_cases hh : h = 0
    · simp [hh]
    · have hh' : -h ≠ 0 := neg_ne_zero.mpr hh
      simp only [hh, hh', ↓reduceIte]
      rw [← sub_eq_add_neg]; ring
  rw [pcPiP, pcPiM, ← hstep]
  exact (odeFund_conj_sg (continuous_qPC ζ μh u (-h)) (continuous_qPC ζ μh u h) heq (pcStepDn ζ u h)).symm

/-! ### Section 4: Uniform `PAF S 3` expansion for PC propagators, `Fcas`, and `defectRow` -/

section Family

variable {α : Type*} {S : Set α}

/-- **Uniform order-3 `h`-expansion of the PC propagators** (`weber_flow_paf` + `paf_dquot`). -/
theorem pc_props_paf {L R a' b' B : ℝ} (hL : L < a') (hR : b' < R) (hB : 0 ≤ B)
    (ζ : α → ℝ → ℝ) (μh : α → ℝ → ℝ) (U : α → ℝ)
    (hζ : ∀ a ∈ S, BSB (Icc L R) 4 B (ζ a)) (hμ : PAF S 3 μh)
    (hU : ∀ a ∈ S, U a ∈ Icc a' b') :
    (∀ i j : Fin 2, PAF S 3 (fun a h => pcPiP (ζ a) (μh a) (U a) h i j)) ∧
    (∀ i j : Fin 2, PAF S 3 (fun a h => pcPiM (ζ a) (μh a) (U a) h i j)) ∧
    (∀ i j : Fin 2, PAF S 3 (fun a h => pcPiM (ζ a) (μh a) (U a + h / 2) h i j)) := by
  have hZ : PAF S 3 (fun a _ => ζ a (U a)) :=
    (PAF.shift hL hR hB ζ U (fun a ha => (hζ a ha).mono (by norm_num : 3 ≤ 4)) hU 0).congr fun a _ _ => by simp
  have hZp : PAF S 3 (fun a h => ζ a (U a + h / 2)) :=
    (PAF.shift hL hR hB ζ U (fun a ha => (hζ a ha).mono (by norm_num : 3 ≤ 4)) hU (1 / 2)).congr
      fun a _ h => by ring_nf
  have hup : PAF S 3 (fun a h => pcStepUp (ζ a) (U a) h) :=
    (paf_dquot hL hR hB ζ U hζ hU 1 0).congr fun a _ _ => (pcStepUp_eq _ _ _).symm
  have hdn : PAF S 3 (fun a h => pcStepDn (ζ a) (U a) h) :=
    (paf_dquot hL hR hB ζ U hζ hU (-1) 0).congr fun a _ _ => (pcStepDn_eq _ _ _).symm
  have hdn_sh : PAF S 3 (fun a h => pcStepDn (ζ a) (U a + h / 2) h) :=
    (paf_dquot hL hR hB ζ U hζ hU (-1 / 2) (1 / 2)).congr fun a _ _ => (pcStepDn_shift _ _ _).symm
  refine ⟨fun i j => (weber_flow_paf hZ hμ hup i j).congr fun a _ h => (congrFun (congrFun (pcPiP_eq_wFlow _ _ _ _) i) j).symm,
    fun i j => (weber_flow_paf hZ hμ hdn i j).congr fun a _ h => (congrFun (congrFun (pcPiM_eq_wFlow _ _ _ _) i) j).symm,
    fun i j => (weber_flow_paf hZp hμ hdn_sh i j).congr fun a _ h => (congrFun (congrFun (pcPiM_eq_wFlow _ _ _ _) i) j).symm⟩

/-- **Uniform order-3 `h`-expansion of the PC model defect rows and Casoratian** (`K = 0`, row `(g0, 0)`). -/
theorem pc_model_family_facts {L R a' b' B : ℝ} (hL : L < a') (hR : b' < R) (hB : 0 ≤ B)
    (ζ g0 : α → ℝ → ℝ) (μh : α → ℝ → ℝ) (pp qq : α → ℝ → ℝ → ℝ) (U : α → ℝ)
    (hζ : ∀ a ∈ S, BSB (Icc L R) 4 B (ζ a)) (hg : ∀ a ∈ S, BSB (Icc L R) 3 B (g0 a))
    (hμ : PAF S 3 μh)
    (hpp_p : PAF S 3 (fun a h => pp a (U a + h / 2) h))
    (hpp_m : PAF S 3 (fun a h => pp a (U a - h / 2) h))
    (hpp_0 : PAF S 3 (fun a h => pp a (U a) h))
    (hqq : PAF S 3 (fun a h => qq a (U a) h))
    (hU : ∀ a ∈ S, U a ∈ Icc a' b') :
    (∀ k : Fin 2, PAF S 3 (fun a h => defectRow (pp a) (qq a)
      (fun u _ => g0 a u) (fun _ _ => 0) (pcPiP (ζ a) (μh a)) (pcPiM (ζ a) (μh a)) (U a) h k)) ∧
    PAF S 3 (fun a h => Fcas (pp a) (fun u _ => g0 a u) (fun _ _ => 0) (pcPiM (ζ a) (μh a)) (U a) h) ∧
    (∃ Bp δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ h : ℝ, |h| < δ → ∀ i j,
      |pcPiP (ζ a) (μh a) (U a) h i j| ≤ Bp ∧ |pcPiM (ζ a) (μh a) (U a) h i j| ≤ Bp) := by
  obtain ⟨hP, hM, hMsh⟩ := pc_props_paf hL hR hB ζ μh U hζ hμ hU
  have sh : ∀ c : ℝ, PAF S 3 (fun a h => g0 a (U a + c * h)) := fun c =>
    PAF.shift hL hR hB g0 U hg hU c
  have gp : PAF S 3 (fun a h => g0 a (U a + h)) := (sh 1).congr fun a _ h => by ring_nf
  have gm : PAF S 3 (fun a h => g0 a (U a - h)) := (sh (-1)).congr fun a _ h => by ring_nf
  have g0' : PAF S 3 (fun a h => g0 a (U a)) := (sh 0).congr fun a _ h => by simp
  have gph : PAF S 3 (fun a h => g0 a (U a + h / 2)) := (sh (1 / 2)).congr fun a _ h => by ring_nf
  have gmh : PAF S 3 (fun a h => g0 a (U a - h / 2)) := (sh (-1 / 2)).congr fun a _ h => by ring_nf
  refine ⟨fun k => ?_, ?_, ?_⟩
  · fin_cases k
    · refine (((hpp_p.mul (gp.mul (hP 0 0))).add (hpp_m.mul (gm.mul (hM 0 0)))).sub (hqq.mul g0')).congr
        fun a _ h => by simp [defectRow, vrow, rowMul]
    · refine ((hpp_p.mul (gp.mul (hP 0 1))).add (hpp_m.mul (gm.mul (hM 0 1)))).congr
        fun a _ h => by simp [defectRow, vrow, rowMul]
  · refine (hpp_0.mul (gph.mul (gmh.mul (hMsh 0 1)))).congr
      fun a _ h => by simp [Fcas, rowDet, vrow, rowMul]
  · have key : ∀ i j : Fin 2, ∃ Bf δf : ℝ, 0 < δf ∧ ∀ a ∈ S, ∀ h : ℝ, |h| < δf →
        |pcPiP (ζ a) (μh a) (U a) h i j| ≤ Bf ∧ |pcPiM (ζ a) (μh a) (U a) h i j| ≤ Bf := by
      intro i j
      obtain ⟨b1, d1, hd1, H1⟩ := (hP i j).bdd
      obtain ⟨b2, d2, hd2, H2⟩ := (hM i j).bdd
      refine ⟨max b1 b2, min d1 d2, lt_min hd1 hd2, fun a ha h hh => ⟨?_, ?_⟩⟩
      · exact (H1 a ha h (lt_of_lt_of_le hh (min_le_left _ _))).trans (le_max_left _ _)
      · exact (H2 a ha h (lt_of_lt_of_le hh (min_le_right _ _))).trans (le_max_right _ _)
    obtain ⟨b00, d00, hd00, H00⟩ := key 0 0
    obtain ⟨b01, d01, hd01, H01⟩ := key 0 1
    obtain ⟨b10, d10, hd10, H10⟩ := key 1 0
    obtain ⟨b11, d11, hd11, H11⟩ := key 1 1
    refine ⟨max (max b00 b01) (max b10 b11), min (min d00 d01) (min d10 d11),
      lt_min (lt_min hd00 hd01) (lt_min hd10 hd11), fun a ha h hh i j => ?_⟩
    fin_cases i <;> fin_cases j
    · have := H00 a ha h (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _)))
      exact ⟨this.1.trans ((le_max_left _ _).trans (le_max_left _ _)),
        this.2.trans ((le_max_left _ _).trans (le_max_left _ _))⟩
    · have := H01 a ha h (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _)))
      exact ⟨this.1.trans ((le_max_right _ _).trans (le_max_left _ _)),
        this.2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    · have := H10 a ha h (lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_left _ _)))
      exact ⟨this.1.trans ((le_max_left _ _).trans (le_max_right _ _)),
        this.2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · have := H11 a ha h (lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_right _ _)))
      exact ⟨this.1.trans ((le_max_right _ _).trans (le_max_right _ _)),
        this.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- **Parity upgrade for `PAF S 3`**: if `f` has a uniform order-3 expansion, is odd in `h`,
and is pointwise `O(|h|^2)`, then `f` is uniformly `O(|h|^3)`. -/
theorem paf3_odd_of_sq_bound {f : α → ℝ → ℝ} (hf : PAF S 3 f)
    (hodd : ∀ a ∈ S, ∀ h : ℝ, f a (-h) = -f a h)
    (hpt : ∀ a ∈ S, ∃ C δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ → |f a h| ≤ C * |h| ^ 2) :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ h : ℝ, |h| < δ → |f a h| ≤ K * |h| ^ 3 := by
  obtain ⟨c, C, K, δ, _, _, hδ, _, _, hrem⟩ := hf.trunc
  refine ⟨K, δ, hδ, fun a ha h hh => ?_⟩
  have hsum : ∀ h' : ℝ, ∑ n ∈ Finset.range 3, c n a * h' ^ n = c 0 a + c 1 a * h' + c 2 a * h' ^ 2 :=
    fun h' => by simp [Finset.sum_range_succ]
  -- Show `c 0 a = 0`, `c 1 a = 0`, `c 2 a = 0`
  obtain ⟨Cp, δp, hδp, Hpt⟩ := hpt a ha
  have hc0 : c 0 a = 0 := by
    have h0 := Hpt 0 (by simpa using hδp)
    have hr0 := hrem a ha 0 (by simpa using hδ)
    rw [hsum 0] at hr0
    simp only [mul_zero, add_zero, abs_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0)] at h0 hr0
    have hf0 : f a 0 = 0 := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
    rw [hf0, zero_sub, abs_neg] at hr0
    exact abs_eq_zero.mp (le_antisymm hr0 (abs_nonneg _))
  have hc1 : c 1 a = 0 := by
    by_contra hne
    have hpos : 0 < |c 1 a| := abs_pos.mpr hne
    set M : ℝ := |c 2 a| + |Cp| + |K| + 1
    set t : ℝ := min (min (δ / 2) (δp / 2)) (min (1 / 2) (|c 1 a| / (2 * M)))
    have ht_pos : 0 < t := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by norm_num) (by positivity))
    have ht_δ : |t| < δ := by
      rw [abs_of_pos ht_pos]
      have h1 : t ≤ δ / 2 :=
        (min_le_left (min (δ / 2) (δp / 2)) (min (1 / 2 : ℝ) (|c 1 a| / (2 * M)))).trans (min_le_left (δ / 2) (δp / 2))
      linarith
    have ht_δp : |t| < δp := by
      rw [abs_of_pos ht_pos]
      have h1 : t ≤ δp / 2 :=
        (min_le_left (min (δ / 2) (δp / 2)) (min (1 / 2 : ℝ) (|c 1 a| / (2 * M)))).trans (min_le_right (δ / 2) (δp / 2))
      linarith
    have ht_1 : t ≤ 1 / 2 := (min_le_right (min (δ / 2) (δp / 2)) (min (1 / 2 : ℝ) (|c 1 a| / (2 * M)))).trans (min_le_left _ _)
    have ht_M : t * M ≤ |c 1 a| / 2 := by
      have h1 : t ≤ |c 1 a| / (2 * M) :=
        (min_le_right (min (δ / 2) (δp / 2)) (min (1 / 2 : ℝ) (|c 1 a| / (2 * M)))).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    have hr := hrem a ha t ht_δ
    have hp := Hpt t ht_δp
    rw [hsum t, hc0, zero_add, abs_of_pos ht_pos] at hr
    rw [abs_of_pos ht_pos] at hp
    have htri : |c 1 a| * t ≤ |f a t| + |c 2 a| * t ^ 2 + K * t ^ 3 := by
      have h1 : |c 1 a * t| ≤ |f a t - (c 1 a * t + c 2 a * t ^ 2)| + |f a t| + |c 2 a * t ^ 2| := by
        have e : c 1 a * t = -(f a t - (c 1 a * t + c 2 a * t ^ 2)) + f a t - c 2 a * t ^ 2 := by ring
        calc |c 1 a * t| = |-(f a t - (c 1 a * t + c 2 a * t ^ 2)) + f a t - c 2 a * t ^ 2| := by conv_lhs => rw [e]
          _ ≤ |-(f a t - (c 1 a * t + c 2 a * t ^ 2)) + f a t| + |c 2 a * t ^ 2| := abs_sub _ _
          _ ≤ (|-(f a t - (c 1 a * t + c 2 a * t ^ 2))| + |f a t|) + |c 2 a * t ^ 2| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ = _ := by rw [abs_neg]
      rw [abs_mul, abs_of_pos ht_pos, abs_mul, abs_of_pos (sq_pos_of_pos ht_pos)] at h1
      linarith
    have hK_le : K * t ^ 3 ≤ |K| * t ^ 2 := by
      have h1 : t ^ 3 ≤ t ^ 2 := by nlinarith
      calc K * t ^ 3 ≤ |K| * t ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
        _ ≤ |K| * t ^ 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hCp_le : Cp * t ^ 2 ≤ |Cp| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self Cp) (sq_nonneg _)
    have hbd : |c 1 a| * t ≤ M * t ^ 2 := by
      have : |f a t| + |c 2 a| * t ^ 2 + K * t ^ 3 ≤ (|Cp| + |c 2 a| + |K|) * t ^ 2 := by linarith
      nlinarith [sq_nonneg t]
    have hdiv : |c 1 a| ≤ M * t := by nlinarith
    linarith
  have hc2 : c 2 a = 0 := by
    by_contra hne
    have hpos : 0 < |c 2 a| := abs_pos.mpr hne
    set t : ℝ := min (δ / 2) (|c 2 a| / (2 * (|K| + 1)))
    have ht_pos : 0 < t := lt_min (by linarith) (by positivity)
    have ht_δ : |t| < δ := by rw [abs_of_pos ht_pos]; linarith [min_le_left (δ / 2) (|c 2 a| / (2 * (|K| + 1)))]
    have hnt_δ : |-t| < δ := by rwa [abs_neg]
    have hr1 := hrem a ha t ht_δ
    have hr2 := hrem a ha (-t) hnt_δ
    rw [hsum t, hc0, hc1, zero_mul, zero_add, zero_add, abs_of_pos ht_pos] at hr1
    rw [hsum (-t), hc0, hc1, zero_mul, zero_add, zero_add, neg_sq, hodd a ha t, abs_neg, abs_of_pos ht_pos] at hr2
    have h2 : |2 * (c 2 a * t ^ 2)| ≤ 2 * K * t ^ 3 := by
      have e : 2 * (c 2 a * t ^ 2) = -(f a t - c 2 a * t ^ 2) - (-f a t - c 2 a * t ^ 2) := by ring
      calc |2 * (c 2 a * t ^ 2)| = |-(f a t - c 2 a * t ^ 2) - (-f a t - c 2 a * t ^ 2)| := by rw [e]
        _ ≤ |-(f a t - c 2 a * t ^ 2)| + |-f a t - c 2 a * t ^ 2| := abs_sub _ _
        _ = |f a t - c 2 a * t ^ 2| + |-f a t - c 2 a * t ^ 2| := by rw [abs_neg]
        _ ≤ K * t ^ 3 + K * t ^ 3 := add_le_add hr1 hr2
        _ = 2 * K * t ^ 3 := by ring
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (sq_pos_of_pos ht_pos)] at h2
    have h3 : |c 2 a| ≤ |K| * t := by
      have : |c 2 a| * t ^ 2 ≤ |K| * t * t ^ 2 := by
        have hK1 : K * t ^ 3 ≤ |K| * t ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
        nlinarith
      nlinarith [sq_pos_of_pos ht_pos]
    have ht_le : t * (|K| + 1) ≤ |c 2 a| / 2 := by
      have h1 : t ≤ |c 2 a| / (2 * (|K| + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    nlinarith
  have hr := hrem a ha h hh
  rw [hsum h, hc0, hc1, hc2] at hr
  simpa using hr

end Family

/-! ### Section 5: Pointwise `K = 0` engine for the PC ladder (`c₀ = -1`) -/

/-- **Pointwise `K = 0` corrector theorem for the PC ladder** (`thm:eng-corr`, `c₀ = -1`, `g₀ = V̄₀^{-1/2}`):
for even smooth symbols `pp`, `qq` with `pp u 0 = pp0 u`, `qq u 0 = pcLanger0 pp0 ζ (μh 0) u`, and
`pcV0bar > 0`, the model row `(g0, 0)` has `defectRow ... k = O(|h|^2)` on `[a, b]` and
`Fcas = -1 + O(|h|^2)` on `[a - η/2, b + η/2]`. -/
theorem pc_K0_engine {ζ μh : ℝ → ℝ} {pp qq : ℝ → ℝ → ℝ} {a b η : ℝ}
    (hab : a ≤ b) (hη : 0 < η)
    (hμ_even : ∀ h, μh (-h) = μh h) (hμ_paf : PAF (Set.univ : Set Unit) 3 (fun _ h => μh h))
    (hpp_even : ∀ s h, pp s (-h) = pp s h) (hqq_even : ∀ u h, qq u (-h) = qq u h)
    (hζ : ∀ u ∈ Icc (a - 2 * η) (b + 2 * η), ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) ζ u)
    (hP0 : ∀ u ∈ Icc (a - 2 * η) (b + 2 * η), ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (fun s => pp s 0) u)
    (hV : ∀ u ∈ Icc (a - 2 * η) (b + 2 * η), 0 < pcV0bar (fun s => pp s 0) ζ (μh 0) u)
    (hLanger : ∀ u ∈ Icc (a - η) (b + η), qq u 0 = pcLanger0 (fun s => pp s 0) ζ (μh 0) u)
    (hpp_paf : ∀ c : ℝ, PAF (Icc (a - η) (b + η)) 3 (fun u h => pp (u + c * h) h))
    (hqq_paf : PAF (Icc (a - η) (b + η)) 3 (fun u h => qq u h)) :
    (∀ k : Fin 2, ∃ C δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc a b, ∀ h : ℝ, |h| < δ →
      |defectRow pp qq (fun u _ => pcG0 (fun s => pp s 0) ζ (μh 0) u) (fun _ _ => 0)
        (pcPiP ζ μh) (pcPiM ζ μh) u h k| ≤ C * |h| ^ 2) ∧
    (∃ C δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (a - η / 2) (b + η / 2), ∀ h : ℝ, |h| < δ →
      |Fcas pp (fun u _ => pcG0 (fun s => pp s 0) ζ (μh 0) u) (fun _ _ => 0)
        (pcPiM ζ μh) s h - (-1)| ≤ C * |h| ^ 2) := by
  have hIc : IsCompact (Icc (a - 2 * η) (b + 2 * η)) := isCompact_Icc
  have hsub : ∀ u ∈ Icc (a - η) (b + η), u ∈ Icc (a - 2 * η) (b + 2 * η) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨Bζ, hBζ0, hBζ⟩ := exists_bsb_of_bsmoothOn (bsmoothOn_of_contDiffAt (N := 4) hIc hζ)
  -- Lift `hμ_paf : PAF univ 3` to `PAF (Icc (a - η) (b + η)) 3`
  have hμ_I : PAF (Icc (a - η) (b + η)) 3 (fun _ h => μh h) := by
    obtain ⟨c, C, K, δ, _, _, hδ, _, hc, hr⟩ := hμ_paf.trunc
    exact PAF.of_three (fun _ => c 0 ()) (fun _ => c 1 ()) (fun _ => c 2 ())
      (fun _ _ => ⟨hc 0 () (Set.mem_univ ()), hc 1 () (Set.mem_univ ()), hc 2 () (Set.mem_univ ())⟩)
      K δ hδ fun _ _ h hh => by
        have h1 := hr () (Set.mem_univ ()) h hh
        have e : ∑ n ∈ Finset.range 3, c n () * h ^ n = c 0 () + h * c 1 () + h ^ 2 * c 2 () := by
          simp [Finset.sum_range_succ]; ring
        rwa [e] at h1
  obtain ⟨hP, hM, hMsh⟩ := pc_props_paf (S := Icc (a - η) (b + η))
    (L := a - 2 * η) (R := b + 2 * η) (a' := a - η) (b' := b + η) (B := Bζ)
    (by linarith) (by linarith) hBζ0 (fun _ => ζ) (fun _ => μh) (fun u => u)
    (fun _ _ => hBζ) hμ_I (fun _ hu => hu)
  have hpp_p : PAF (Icc (a - η) (b + η)) 3 (fun u h => pp (u + h / 2) h) :=
    (hpp_paf (1 / 2)).congr fun u _ h => by ring_nf
  have hpp_m : PAF (Icc (a - η) (b + η)) 3 (fun u h => pp (u - h / 2) h) :=
    (hpp_paf (-1 / 2)).congr fun u _ h => by ring_nf
  have hpp_0 : PAF (Icc (a - η) (b + η)) 3 (fun u h => pp u h) :=
    (hpp_paf 0).congr fun u _ h => by simp
  have hexp : SymbolExpOn (Icc (a - η) (b + η)) 3 pp qq (pcPiP ζ μh) (pcPiM ζ μh) :=
    { sP := fun i j => papproxOn_iff_paf.mpr (hpp_p.mul (hP i j))
      sM := fun i j => papproxOn_iff_paf.mpr (hpp_m.mul (hM i j))
      qe := papproxOn_iff_paf.mpr hqq_paf
      cM := fun i j => papproxOn_iff_paf.mpr (hpp_0.mul (hMsh i j))
      bddP := fun i j => (papproxOn_iff_paf.mpr (hP i j)).bdd
      bddM := fun i j => (papproxOn_iff_paf.mpr (hM i j)).bdd }
  have hM0_sm : BSmoothOn (Icc (a - η) (b + η)) 2 (M0fun pp (pcPiM ζ μh)) := by
    refine bsmoothOn_of_contDiffAt (N := 2) isCompact_Icc fun u hu => ?_
    have h1 : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞)
        (fun v => -(pp v 0 * ((ζ v ^ 2 / 4 - μh 0) * weberFlowB (ζ v ^ 2 / 4 - μh 0) (deriv ζ v)))) u := by
      have hζ2 : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) ζ u := (hζ u (hsub u hu)).of_le (by norm_num)
      have hζ3 : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) ζ u := (hζ u (hsub u hu)).of_le (by norm_num)
      have hζ' : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (deriv ζ) u :=
        hζ3.derivWithin (m := ((2 : ℕ) : WithTop ℕ∞)) (by exact_mod_cast le_rfl)
      have hq : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (fun v => ζ v ^ 2 / 4 - μh 0) u :=
        ((hζ2.pow 2).div_const 4).sub contDiffAt_const
      have hB : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (fun v => weberFlowB (ζ v ^ 2 / 4 - μh 0) (deriv ζ v)) u :=
        hζ'.mul (weberF2_contDiff.contDiffAt.comp u (hq.mul (hζ'.pow 2)))
      exact (((hP0 u (hsub u hu)).of_le (by norm_num)).mul (hq.mul hB)).neg
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => M0fun_pc pp ζ μh v)
  have hS : LocalCorrSetting 0 a b η pp qq (pcPiP ζ μh) (pcPiM ζ μh) :=
    { ha := hab
      hη := hη
      par_Pi := pc_par_Pi ζ μh hμ_even
      adj_Pi := pc_adj_Pi ζ μh
      pp_even := hpp_even
      qq_even := hqq_even
      exp := hexp
      langer := fun u hu => by
        rw [pcPiP_add_pcPiM_zero, hLanger u hu]
      M0_smooth := hM0_sm }
  have hGcd : ∀ u ∈ Icc (a - η) (b + η), ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (pcG0 (fun s => pp s 0) ζ (μh 0)) u :=
    fun u hu => pcG0_contDiffAt (hζ u (hsub u hu)) (hP0 u (hsub u hu)) (hV u (hsub u hu))
  have hC : LocalCorrectors 0 a b η pp (pcPiP ζ μh) (pcPiM ζ μh) qq
      (fun _ => pcG0 (fun s => pp s 0) ζ (μh 0)) (fun _ _ => 0) (fun _ => -1) :=
    { g0 := fun u _ => by
        unfold pcG0
        rw [V0fun_pc pp ζ μh u]
        congr 1; ring
      c0_sign := fun u hu => by
        rw [V0fun_pc pp ζ μh u]
        have hVp := hV u (hsub u hu)
        rw [neg_div_neg_eq]
        exact div_pos one_pos hVp
      g0_pos := by
        have hcont : ContinuousOn (pcG0 (fun s => pp s 0) ζ (μh 0)) (Icc (a - η) (b + η)) :=
          fun u hu => (hGcd u hu).continuousAt.continuousWithinAt
        obtain ⟨u0, hu0, hmin⟩ := isCompact_Icc.exists_isMinOn
          (⟨a, by constructor <;> linarith⟩ : (Icc (a - η) (b + η)).Nonempty) hcont
        exact ⟨pcG0 (fun s => pp s 0) ζ (μh 0) u0,
          Real.sqrt_pos.mpr (one_div_pos.mpr (hV u0 (hsub u0 hu0))), fun u hu => hmin hu⟩
      g_reg := fun i hi => by
        obtain rfl : i = 0 := by omega
        exact bsmoothOn_of_contDiffAt (N := 3) isCompact_Icc hGcd
      b_reg := fun _ _ h2 => absurd h2 (by omega)
      transport := fun _ _ h2 => absurd h2 (by omega)
      flux := fun _ _ h2 => absurd h2 (by omega) }
  refine ⟨fun k => ?_, ?_⟩
  · have := localized_defect_UOOn hS hC (m := 1) le_rfl (by norm_num) k
    rw [Ahat_one, Bhat_one] at this
    obtain ⟨C0, δ, hδ, H⟩ := this
    exact ⟨C0, δ, hδ, fun u hu h hh => by simpa using H u hu h hh⟩
  · have := (PInvOn_all hS hC 0 le_rfl).2.2
    obtain ⟨C0, δ, hδ, H⟩ := this
    refine ⟨C0, δ, hδ, fun s hs h hh => ?_⟩
    have := H s (by constructor <;> linarith [hs.1, hs.2]) h hh
    simpa [FF, Pc, Aans_one, Bans_zero] using this

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.pc_model_family_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pc_model_family_facts

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.paf3_odd_of_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paf3_odd_of_sq_bound

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.pc_K0_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pc_K0_engine

end FormalResearch.JacobiEigenvectors.Charts
