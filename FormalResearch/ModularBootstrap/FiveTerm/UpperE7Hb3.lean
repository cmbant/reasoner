module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7IntClause
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7LobeInt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7NearInt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7DiffSigma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Assembly

/-!
# FIVE-U package E7, part 70: the integral clause `hb3` of `E7Body`

* `integral_clause_split_ae`: `integral_clause_split` with the pointwise bound `Df ≤ A(1+|σ|)^{1/2} + B(1+|σ|) + Nf` required only off a
  finite set `Z`.
* `lobe_integral_bound`: the lobe `[lo, ξ_*]`: `∫ W · A λ² (1+|σ̂|) σ̂' ≤ C A λ²` (`lobe_integral_clause`, `wtip_env_lobe`, `wtip_env_real`).
* `e7_hb3`: the integral over `[ξ_* - r_*, x_split]` of `‖W‖ |ΔΞ| σ̂'` is `≲ c^{-4/3} log c`, from the lobe bound, the right-part clause with
  `A λ²`, `B c^{-5/3}` and the near-site term `nearSite_int`.  Class: proved.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.Special

theorem integral_clause_split_ae {lo X : ℝ} (hlo : lo ≤ X) {σ σ' Wf Df Nf : ℝ → ℝ} {σm Cg A B : ℝ} {Z : Set ℝ}
    (hZ : Z.Finite) (hσm : 0 ≤ σm) (hCg : 0 ≤ Cg) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hσ : ∀ x ∈ Icc lo X, HasDerivAt σ (σ' x) x) (hσ'c : ContinuousOn σ' (Icc lo X))
    (hσ'0 : ∀ x ∈ Icc lo X, 0 ≤ σ' x) (hlow : ∀ x ∈ Icc lo X, -σm ≤ σ x)
    (hWc : ContinuousOn Wf (Icc lo X))
    (hW0 : ∀ x ∈ Icc lo X, 0 ≤ Wf x) (hWb : ∀ x ∈ Icc lo X, Wf x ≤ Cg * (1 + |σ x|) ^ (-(3 / 2) : ℝ))
    (hDb : ∀ x ∈ Icc lo X, x ∉ Z → Df x ≤ (A * (1 + |σ x|) ^ (1 / 2 : ℝ) + B * (1 + |σ x|)) + Nf x)
    (hg : IntervalIntegrable (fun x => Wf x * Df x * σ' x) volume lo X)
    (hN : IntervalIntegrable (fun x => Wf x * Nf x * σ' x) volume lo X) :
    ∫ x in lo..X, Wf x * Df x * σ' x ≤
      (Cg * A * (1 + σm) * Real.log (1 + σm + σ X) + 2 * (Cg * B * √(1 + σm)) * √(1 + σm + σ X)) +
        ∫ x in lo..X, Wf x * Nf x * σ' x := by
  set Phi : ℝ → ℝ := fun x => A * (1 + |σ x|) ^ (1 / 2 : ℝ) + B * (1 + |σ x|) with hPhi
  have hσc : ContinuousOn σ (Icc lo X) := fun x hx => (hσ x hx).continuousAt.continuousWithinAt
  have hPc : ContinuousOn Phi (Icc lo X) := by
    have h1 : ContinuousOn (fun x => 1 + |σ x|) (Icc lo X) := continuousOn_const.add hσc.abs
    refine (continuousOn_const.mul (h1.rpow_const fun x _ => Or.inr (by norm_num))).add
      (continuousOn_const.mul h1)
  have hgP : IntervalIntegrable (fun x => Wf x * Phi x * σ' x) volume lo X :=
    (((hWc.mul hPc).mul hσ'c)).intervalIntegrable_of_Icc hlo
  have hmain := integral_clause_abstract hlo (σ := σ) (σ' := σ') (Wf := Wf) (Df := Phi) (σm := σm) (Cg := Cg) (A := A)
    (B := B) hσm hCg hA hB hσ hσ'c hσ'0 hlow hW0 hWb
    (fun x hx => by
      have h1 : 0 ≤ Phi x := by
        have h2 : 0 ≤ (1 + |σ x|) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
        simp only [hPhi]; positivity
      exact h1)
    (fun x hx => le_rfl) hgP
  have hle : ∫ x in lo..X, Wf x * Df x * σ' x ≤
      ∫ x in lo..X, (Wf x * Phi x * σ' x + Wf x * Nf x * σ' x) := by
    refine intervalIntegral.integral_mono_ae_restrict hlo hg (hgP.add hN) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hZ.countable.ae_notMem volume)] with x hx hxZ
    have h1 := hDb x hx hxZ
    have h2 : Df x ≤ Phi x + Nf x := h1
    have h3 : 0 ≤ Wf x * σ' x := mul_nonneg (hW0 x hx) (hσ'0 x hx)
    show Wf x * Df x * σ' x ≤ Wf x * Phi x * σ' x + Wf x * Nf x * σ' x
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  rw [intervalIntegral.integral_add hgP hN] at hle
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.integral_clause_split_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_clause_split_ae

lemma lobe_pointwise {Wv s κ C1 C2 : ℝ} (hκ : 0 < κ) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hW : 0 ≤ Wv) (hs : s ≤ 1 / κ)
    (h1 : s ≤ 0 → Wv * (1 + |s|) ≤ C1 * (1 + |s|) ^ (-(3 / 2) : ℝ))
    (h2 : Wv ≤ C2 * (1 + |s|) ^ (-(3 / 2) : ℝ)) :
    Wv * (1 + |s|) ≤ ((C1 + C2) * (1 + 1 / κ) ^ (3 / 2 : ℝ)) * (1 + 1 / κ - s) ^ (-(3 / 2) : ℝ) := by
  set a : ℝ := 1 + 1 / κ with ha
  have hκ' : 0 < 1 / κ := by positivity
  have ha1 : 1 ≤ a := by linarith
  have hapos : 0 < a := by linarith
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have has : 0 < a - s := by
    have : s ≤ 1 / κ := hs
    linarith
  have hge1 : 1 ≤ a - s := by linarith
  have hC : 0 ≤ (C1 + C2) * a ^ (3 / 2 : ℝ) := by positivity
  by_cases hneg : s ≤ 0
  · have hb := h1 hneg
    -- (1 + |s|)^{-3/2} ≤ a^{3/2} (a - s)^{-3/2}
    have hle : a - s ≤ a * (1 + |s|) := by
      rw [abs_of_nonpos hneg]; nlinarith
    have hp : (a * (1 + |s|)) ^ (-(3 / 2) : ℝ) ≤ (a - s) ^ (-(3 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos has hle (by norm_num)
    rw [Real.mul_rpow hapos.le (by positivity)] at hp
    have hapow : a ^ (-(3 / 2) : ℝ) * a ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hapos]; norm_num
    have hp0 : 0 ≤ (1 + |s|) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by positivity) _
    have hm : 0 ≤ a ^ (3 / 2 : ℝ) := by positivity
    have h3 : (1 + |s|) ^ (-(3 / 2) : ℝ) ≤ a ^ (3 / 2 : ℝ) * (a - s) ^ (-(3 / 2) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hp hm
      have e : a ^ (3 / 2 : ℝ) * (a ^ (-(3 / 2) : ℝ) * (1 + |s|) ^ (-(3 / 2) : ℝ)) = (1 + |s|) ^ (-(3 / 2) : ℝ) := by
        rw [← mul_assoc, mul_comm (a ^ (3 / 2 : ℝ)), hapow, one_mul]
      linarith
    have hpos : 0 ≤ (a - s) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg has.le _
    calc Wv * (1 + |s|) ≤ C1 * (1 + |s|) ^ (-(3 / 2) : ℝ) := hb
      _ ≤ C1 * (a ^ (3 / 2 : ℝ) * (a - s) ^ (-(3 / 2) : ℝ)) := mul_le_mul_of_nonneg_left h3 hC1
      _ ≤ (C1 + C2) * (a ^ (3 / 2 : ℝ) * (a - s) ^ (-(3 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  · push Not at hneg
    have habs : |s| = s := abs_of_pos hneg
    -- Wv (1+s) ≤ C2 (1+s)^{-1/2} ≤ C2
    have hpos1 : 0 < 1 + |s| := by positivity
    have e1 : (1 + |s|) ^ (-(3 / 2) : ℝ) * (1 + |s|) = (1 + |s|) ^ (-(1 / 2) : ℝ) := by
      have := Real.rpow_add hpos1 (-(3 / 2) : ℝ) 1
      rw [Real.rpow_one] at this
      rw [← this]; norm_num
    have e2 : (1 + |s|) ^ (-(1 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h4 : Wv * (1 + |s|) ≤ C2 := by
      calc Wv * (1 + |s|) ≤ C2 * (1 + |s|) ^ (-(3 / 2) : ℝ) * (1 + |s|) := mul_le_mul_of_nonneg_right h2 hpos1.le
        _ = C2 * ((1 + |s|) ^ (-(3 / 2) : ℝ) * (1 + |s|)) := by ring
        _ ≤ C2 * 1 := by rw [e1]; exact mul_le_mul_of_nonneg_left e2 hC2
        _ = C2 := mul_one _
    -- 1 ≤ a^{3/2} (a - s)^{-3/2}  since a - s ≤ a
    have hle : a - s ≤ a := by linarith
    have hp : a ^ (-(3 / 2) : ℝ) ≤ (a - s) ^ (-(3 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos has hle (by norm_num)
    have hapow : a ^ (-(3 / 2) : ℝ) * a ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hapos]; norm_num
    have h5 : 1 ≤ a ^ (3 / 2 : ℝ) * (a - s) ^ (-(3 / 2) : ℝ) := by
      have hm : 0 ≤ a ^ (3 / 2 : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hp hm
      have e : a ^ (3 / 2 : ℝ) * a ^ (-(3 / 2) : ℝ) = 1 := by rw [mul_comm]; exact hapow
      linarith
    calc Wv * (1 + |s|) ≤ C2 := h4
      _ ≤ C2 * (a ^ (3 / 2 : ℝ) * (a - s) ^ (-(3 / 2) : ℝ)) := by
          nlinarith [mul_le_mul_of_nonneg_left h5 hC2]
      _ ≤ (C1 + C2) * (a ^ (3 / 2 : ℝ) * (a - s) ^ (-(3 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

theorem lobe_integral_bound {lo X0 : ℝ} (hlo : lo ≤ X0) {σ σ' Wf : ℝ → ℝ} {κ C1 C2 A : ℝ} (hκ : 0 < κ)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hA : 0 ≤ A)
    (hσ : ∀ x ∈ Icc lo X0, HasDerivAt σ (σ' x) x) (hσ'c : ContinuousOn σ' (Icc lo X0))
    (hσ'0 : ∀ x ∈ Icc lo X0, 0 ≤ σ' x) (hup : ∀ x ∈ Icc lo X0, σ x ≤ 1 / κ)
    (hWc : ContinuousOn Wf (Icc lo X0)) (hW0 : ∀ x ∈ Icc lo X0, 0 ≤ Wf x)
    (h1 : ∀ x ∈ Icc lo X0, σ x ≤ 0 → Wf x * (1 + |σ x|) ≤ C1 * (1 + |σ x|) ^ (-(3 / 2) : ℝ))
    (h2 : ∀ x ∈ Icc lo X0, Wf x ≤ C2 * (1 + |σ x|) ^ (-(3 / 2) : ℝ)) :
    ∫ x in lo..X0, Wf x * (A * (1 + |σ x|)) * σ' x ≤ 2 * (A * ((C1 + C2) * (1 + 1 / κ) ^ (3 / 2 : ℝ))) := by
  have hσc : ContinuousOn σ (Icc lo X0) := fun x hx => (hσ x hx).continuousAt.continuousWithinAt
  have hκ' : 0 < 1 / κ := by positivity
  refine lobe_integral_clause hlo (a := 1 + 1 / κ) (by positivity) hσ hσ'c (fun x hx => by linarith [hup x hx]) ?_ ?_
  · intro x hx
    have h := lobe_pointwise hκ hC1 hC2 (hW0 x hx) (hup x hx) (h1 x hx) (h2 x hx)
    have h3 := mul_le_mul_of_nonneg_left h hA
    have h4 := mul_le_mul_of_nonneg_right h3 (hσ'0 x hx)
    calc Wf x * (A * (1 + |σ x|)) * σ' x = A * (Wf x * (1 + |σ x|)) * σ' x := by ring
      _ ≤ A * (((C1 + C2) * (1 + 1 / κ) ^ (3 / 2 : ℝ)) * (1 + 1 / κ - σ x) ^ (-(3 / 2) : ℝ)) * σ' x := h4
      _ = _ := by ring
  · refine ContinuousOn.intervalIntegrable_of_Icc hlo ?_
    exact (hWc.mul (continuousOn_const.mul (continuousOn_const.add hσc.abs))).mul hσ'c

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.lobe_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lobe_integral_bound

lemma right_scalar {c L2 σm s Cg Ad Bd2 K T k4 M : ℝ} {N : ℕ}
    (hc3 : 3 ≤ c) (hL2 : L2 = k4 * c ^ (-(4 / 3) : ℝ)) (hk4 : 0 ≤ k4)
    (hσm : 0 ≤ σm) (hCg : 0 ≤ Cg) (hAd : 0 ≤ Ad) (hBd2 : 0 ≤ Bd2) (hK : 0 ≤ K) (hT : 1 ≤ T)
    (hs0 : 0 ≤ s) (hs : s ≤ T * c ^ (2 / 3 : ℝ)) (hN : (N : ℝ) ≤ M * c) (hM : 1 ≤ M) (hN1 : 1 ≤ N) :
    Cg * (Ad * L2) * (1 + σm) * Real.log (1 + σm + s) + 2 * (Cg * (Bd2 * c ^ (-(5 / 3) : ℝ)) * √(1 + σm)) * √(1 + σm + s) +
      K * L2 * (1 + Real.log N) ≤
    (Cg * Ad * k4 * (1 + σm) * (1 + Real.log (1 + σm + T)) + 2 * Cg * Bd2 * √(1 + σm) * √(1 + σm + T) +
      K * k4 * (2 + Real.log M)) * c ^ (-(4 / 3) : ℝ) * Real.log c := by
  have hc0 : 0 < c := by linarith
  have hlogc : 1 ≤ Real.log c := by
    have : Real.exp 1 ≤ c := by
      have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log c := Real.log_le_log (Real.exp_pos 1) this
  have hq : 0 < c ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hc23 : 1 ≤ c ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  set q := c ^ (-(4 / 3) : ℝ) with hqdef
  set σ1 := 1 + σm with hσ1
  have hσ1p : 1 ≤ σ1 := by linarith
  have hsum0 : 0 < 1 + σm + s := by linarith
  have hsumT : 1 + σm + s ≤ (1 + σm + T) * c ^ (2 / 3 : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hc23 (by linarith : (0 : ℝ) ≤ 1 + σm)]
  -- logarithm
  have hlog1 : Real.log (1 + σm + s) ≤ (1 + Real.log (1 + σm + T)) * Real.log c := by
    have h1 : Real.log (1 + σm + s) ≤ Real.log ((1 + σm + T) * c ^ (2 / 3 : ℝ)) := Real.log_le_log hsum0 hsumT
    rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow hc0] at h1
    have h2 : 0 ≤ Real.log (1 + σm + T) := Real.log_nonneg (by linarith)
    nlinarith [mul_nonneg h2 (by linarith : (0 : ℝ) ≤ Real.log c - 1)]
  -- sqrt
  have hsq : √(1 + σm + s) ≤ √(1 + σm + T) * c ^ (1 / 3 : ℝ) := by
    have h1 : √(1 + σm + s) ≤ √((1 + σm + T) * c ^ (2 / 3 : ℝ)) := Real.sqrt_le_sqrt hsumT
    rw [Real.sqrt_mul (by linarith)] at h1
    have h2 : √(c ^ (2 / 3 : ℝ)) = c ^ (1 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc0.le]; norm_num
    rwa [h2] at h1
  have hexp : c ^ (-(5 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = q := by
    rw [← Real.rpow_add hc0, hqdef]; norm_num
  -- N
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlogN : Real.log N ≤ Real.log M + Real.log c := by
    have h1 : Real.log N ≤ Real.log (M * c) := Real.log_le_log hN0 hN
    rwa [Real.log_mul (by linarith) hc0.ne'] at h1
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  -- assemble
  have hT1 : Cg * (Ad * L2) * σ1 * Real.log (1 + σm + s) ≤
      Cg * Ad * k4 * σ1 * (1 + Real.log (1 + σm + T)) * q * Real.log c := by
    rw [hL2]
    have h0 : 0 ≤ Cg * (Ad * (k4 * q)) * σ1 := by positivity
    calc Cg * (Ad * (k4 * q)) * σ1 * Real.log (1 + σm + s) ≤ Cg * (Ad * (k4 * q)) * σ1 * ((1 + Real.log (1 + σm + T)) * Real.log c) :=
          mul_le_mul_of_nonneg_left hlog1 h0
      _ = _ := by ring
  have hT2 : 2 * (Cg * (Bd2 * c ^ (-(5 / 3) : ℝ)) * √σ1) * √(1 + σm + s) ≤
      2 * Cg * Bd2 * √σ1 * √(1 + σm + T) * q * Real.log c := by
    have h0 : 0 ≤ 2 * (Cg * (Bd2 * c ^ (-(5 / 3) : ℝ)) * √σ1) := by
      have := Real.rpow_nonneg hc0.le (-(5 / 3) : ℝ); positivity
    calc 2 * (Cg * (Bd2 * c ^ (-(5 / 3) : ℝ)) * √σ1) * √(1 + σm + s) ≤
          2 * (Cg * (Bd2 * c ^ (-(5 / 3) : ℝ)) * √σ1) * (√(1 + σm + T) * c ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq h0
      _ = 2 * Cg * Bd2 * √σ1 * √(1 + σm + T) * (c ^ (-(5 / 3) : ℝ) * c ^ (1 / 3 : ℝ)) := by ring
      _ = 2 * Cg * Bd2 * √σ1 * √(1 + σm + T) * q := by rw [hexp]
      _ ≤ _ := by
          have h1 : 0 ≤ 2 * Cg * Bd2 * √σ1 * √(1 + σm + T) * q := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hlogc h1]
  have hT3 : K * L2 * (1 + Real.log N) ≤ K * k4 * (2 + Real.log M) * q * Real.log c := by
    rw [hL2]
    have h1 : 1 + Real.log N ≤ (2 + Real.log M) * Real.log c := by
      nlinarith [mul_nonneg hlogM (by linarith : (0 : ℝ) ≤ Real.log c - 1)]
    have h0 : 0 ≤ K * (k4 * q) := by positivity
    calc K * (k4 * q) * (1 + Real.log N) ≤ K * (k4 * q) * ((2 + Real.log M) * Real.log c) := mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by ring
  calc _ ≤ Cg * Ad * k4 * σ1 * (1 + Real.log (1 + σm + T)) * q * Real.log c +
        2 * Cg * Bd2 * √σ1 * √(1 + σm + T) * q * Real.log c + K * k4 * (2 + Real.log M) * q * Real.log c := by
        linarith [hT1, hT2, hT3]
    _ = _ := by rw [hσ1]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.right_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms right_scalar

lemma sigmaX_le {κ s M c a : ℝ} {N : ℕ} (hκ : 0 < κ) (hs : κ * s = -a) (ha : (-a) ^ 3 ≤ 23 * (N : ℝ) ^ 2)
    (hNc : (N : ℝ) ≤ M * c) (hM : 1 ≤ M) (hc : 1 ≤ c) (hna : 0 ≤ -a) :
    0 ≤ s ∧ s ≤ max 1 (23 * M ^ 2 / κ ^ 3) * c ^ (2 / 3 : ℝ) := by
  have hc0 : 0 < c := by linarith
  have hs0 : 0 ≤ s := by
    by_contra h; push Not at h
    have := mul_neg_of_pos_of_neg hκ h
    linarith
  refine ⟨hs0, ?_⟩
  set T := max 1 (23 * M ^ 2 / κ ^ 3) with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT2 : 23 * M ^ 2 / κ ^ 3 ≤ T := le_max_right _ _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (κ * s) ^ 3 ≤ 23 * (M * c) ^ 2 := by
    rw [hs]
    refine ha.trans ?_
    have : (N : ℝ) ^ 2 ≤ (M * c) ^ 2 := pow_le_pow_left₀ hN0 hNc 2
    linarith
  have h2 : s ^ 3 ≤ T * c ^ 2 := by
    have hk3 : 0 < κ ^ 3 := by positivity
    have : κ ^ 3 * s ^ 3 ≤ κ ^ 3 * (T * c ^ 2) := by
      calc κ ^ 3 * s ^ 3 = (κ * s) ^ 3 := by ring
        _ ≤ 23 * (M * c) ^ 2 := h1
        _ = (23 * M ^ 2 / κ ^ 3) * κ ^ 3 * c ^ 2 := by field_simp
        _ ≤ T * κ ^ 3 * c ^ 2 := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hk3
  have hc3 : (c ^ (2 / 3 : ℝ)) ^ 3 = c ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
  rw [mul_pow, hc3]
  nlinarith [sq_nonneg T, mul_nonneg (by linarith : (0 : ℝ) ≤ T - 1) (sq_nonneg c), mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ T - 1) (by linarith : (0 : ℝ) ≤ T)) (sq_nonneg c), sq_nonneg c]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaX_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaX_le

set_option maxHeartbeats 1600000 in
theorem e7_hb3 : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce Cs Cwe : ℝ, 0 ≤ Cs → 0 ≤ Cwe →
    ∃ C₁ ρ c1 : ℝ, 0 ≤ C₁ ∧ 0 < ρ ∧ ρ < xiStar ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      ∀ d : ℝ, |d| ≤ 1 / 100 →
      (∀ u : ℂ, ‖Wtip P c d u‖ ≤ Cwe * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) →
      ∀ lo : ℝ, xiStar - ρ ≤ lo → lo ≤ xiStar → ∀ Xi : ℝ → ℝ, Continuous Xi → ∀ Z : Set ℝ, Z.Finite → xiStar ∉ Z →
      (∀ x : ℝ, lo ≤ x → x ≤ xsplit P.toCutoffParams c → x ∉ Z →
        Xi x = ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k x) →
      (∀ x : ℝ, xiStar ≤ x → x ≤ xsplit P.toCutoffParams c → x ∉ Z →
        (∀ k : ℕ, 1 ≤ k → -(kappaComb * sigmaHat P.toCutoffParams c x) ≠ airyZero k) ∧
        ∀ m : ℕ, 2 ≤ m → m ≤ Nsplit P.toCutoffParams c → x ≠ chiTilde P.toCutoffParams c (m : ℝ)) →
      ∫ x in lo..xsplit P.toCutoffParams c, ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ *
          |Xi x - Xi xiStar| * deriv (sigmaHat P.toCutoffParams c) x ≤ C₁ * c ^ (-(4 / 3) : ℝ) * Real.log c := by
  obtain ⟨νs, hνs, hνs10, Km, hdiff⟩ := xiDet_diff_sigma
  refine ⟨νs, hνs, hνs10, Km, fun P hP hK hCI Ce Cs Cwe hCs hCwe => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := hν
  have hk := kTip_pos
  have hκ := kappaComb_pos
  have hν0 := P.ν0_pos
  obtain ⟨Ad, Bd2, c1d, hAd, hBd2, hc1d, hd⟩ := hdiff P hP hK hCI Ce
  obtain ⟨ρl, Al, c1l, hρl, hρlξ, hAl, hc1l, hlob⟩ := xiDet_diff_lobe P hν (Ce := Ce)
  have hmin0 : 0 < min 1 kappaComb := lt_min one_pos hκ
  set Cg : ℝ := Cwe * (min 1 kappaComb) ^ (-(3 / 2) : ℝ) with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  obtain ⟨Cn, K, c1n, hCn, hK0, hc1n, hnear⟩ := nearSite_int P hν Ce Cs Cg hCs hCg0
  obtain ⟨ρh, c1h, hρh, hρhξ, hc1h, hint⟩ := e7_hint P
  obtain ⟨r1, hr1, hr1ξ, c1w, hc1w, hwin⟩ := sigmaHat_window P.toCutoffParams hν'
  obtain ⟨rs, hrs, c1x, hc1x, hxge⟩ := xsplit_ge P.toCutoffParams hν'
  obtain ⟨ρm, c1m, hρm, hρmξ, hc1m, hmono⟩ := sigmaHat_le_iff P.toCutoffParams
  obtain ⟨c1a, hc1a, harg⟩ := airyArg_xiStar_le P.toCutoffParams
  obtain ⟨ρσ, c1σ, hρσ, hρσξ, hc1σ, hσc⟩ := sigmaHat_c1_window P.toCutoffParams
  obtain ⟨c1u, hc1u, hU⟩ := uSite_eq_chart P.toCutoffParams hν'
  obtain ⟨c1χ, hc1χ, hχm⟩ := UpperE8.chiTilde_mono P.toCutoffParams hν'
  set M : ℝ := max 1 kTip with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  set T : ℝ := max 1 (23 * M ^ 2 / kappaComb ^ 3) with hT
  set σm : ℝ := 1 / kappaComb with hσm
  have hσm0 : 0 ≤ σm := by positivity
  set k4 : ℝ := kTip ^ (-(4 / 3) : ℝ) with hk4
  have hk40 : 0 ≤ k4 := by positivity
  set C1l : ℝ := Cg * (2 + 1 / ((4 / 3) * kappaComb ^ (3 / 2 : ℝ))) with hC1l
  have hC1l0 : 0 ≤ C1l := by positivity
  set Rc : ℝ := Cg * Ad * k4 * (1 + σm) * (1 + Real.log (1 + σm + T)) +
    2 * Cg * Bd2 * √(1 + σm) * √(1 + σm + T) + K * k4 * (2 + Real.log M) with hRc
  have hlogT : 0 ≤ Real.log (1 + σm + T) := Real.log_nonneg (by linarith [le_max_left (1 : ℝ) (23 * M ^ 2 / kappaComb ^ 3)])
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hRc0 : 0 ≤ Rc := by positivity
  set Lc : ℝ := 2 * (Al * k4 * ((C1l + Cg) * (1 + 1 / kappaComb) ^ (3 / 2 : ℝ))) with hLc
  have hLc0 : 0 ≤ Lc := by positivity
  obtain ⟨ρ, hρ0, hρξ, hρ1, hρ2, hρ3, hρ4, hρ5⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ρ ≤ ρl ∧ ρ ≤ ρh ∧ ρ ≤ r1 ∧
      ρ ≤ ρm ∧ ρ ≤ ρσ :=
    ⟨min (min (min ρl ρh) (min r1 ρm)) ρσ, lt_min (lt_min (lt_min hρl hρh) (lt_min hr1 hρm)) hρσ,
      lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hρlξ,
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), min_le_right _ _⟩
  refine ⟨Rc + Lc, ρ, max (max (max (max c1d c1l) (max c1n c1h)) (max (max c1w c1x) (max c1m c1a)))
    (max (max (max c1σ c1u) (max c1χ 3)) (4 / P.ν0)), by positivity, hρ0, hρξ, ?_, ?_⟩
  · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left hc1d)))
  intro c hc hH hdisp d hd1 hWenv lo hlo1 hlo2 Xi hXi Z hZfin hξZ hXiZ hZ
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcd, hcl⟩, ⟨hcn, hch⟩⟩, ⟨⟨hcw, hcx⟩, ⟨hcm, hca⟩⟩⟩, ⟨⟨⟨hcσ, hcu⟩, ⟨hcχ, hc3⟩⟩, hc4⟩⟩ := hc
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := lam_pos7 hc0
  have hcN : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  obtain ⟨hN1, hN2⟩ := nsplit_ge P.toCutoffParams hcN
  have hN2' : 2 ≤ Nsplit P.toCutoffParams c := by
    have h4 : 4 ≤ P.ν0 * c := by rwa [div_le_iff₀ hν0, mul_comm] at hc4
    have : (2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨hXs1, hwd⟩ := hwin c hcw
  have hXge : xiStar ≤ xsplit P.toCutoffParams c := by linarith [hxge c hcx]
  have hNle : (Nsplit P.toCutoffParams c : ℝ) ≤ M * c := by
    have h1 : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    have h2 : P.ν0 * c ≤ kTip / 10 * c := mul_le_mul_of_nonneg_right hν hc0.le
    have h3 : kTip ≤ M := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h3 hc0.le]
  have hsX : kappaComb * sigmaHat P.toCutoffParams c (xsplit P.toCutoffParams c) =
      -airyZero (Nsplit P.toCutoffParams c) := by
    have h1 := hU c hcu (Nsplit P.toCutoffParams c) hN2' (by omega)
    have h2 : uSite P.toCutoffParams c (Nsplit P.toCutoffParams c) = airyZero (Nsplit P.toCutoffParams c) := by
      unfold uSite; exact if_pos (le_refl _)
    rw [h2] at h1
    show kappaComb * sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ)) = _
    linarith
  obtain ⟨hs0, hsT⟩ := sigmaX_le (c := c) (M := M) hκ hsX (airyZero_abs_cube_bounds hN2').2 hNle hM1
    (by linarith) (by linarith [airyZero_neg (Nsplit P.toCutoffParams c)])
  set X := xsplit P.toCutoffParams c with hX
  set N := Nsplit P.toCutoffParams c with hN
  set σ := sigmaHat P.toCutoffParams c with hσ
  have hsub1 : ∀ x, lo ≤ x → x ≤ X → x ∈ Icc (xiStar - ρσ) (xiStar + 2) ∧ x ∈ Icc (xiStar - ρm) (xiStar + 2) :=
    fun x h1 h2 => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hder : ∀ x, lo ≤ x → x ≤ X → HasDerivAt σ (deriv σ x) x ∧ 0 ≤ deriv σ x := by
    intro x h1 h2
    obtain ⟨d', hd', hpos⟩ := hwd x (by linarith) h2
    rw [hd'.deriv]; exact ⟨hd', hpos.le⟩
  obtain ⟨hσcont, hσ'cont⟩ := hσc c hcσ
  have hsubI : ∀ a b, xiStar - ρ ≤ a → b ≤ X → Icc a b ⊆ Icc (xiStar - ρσ) (xiStar + 2) :=
    fun a b ha hb x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmo : ∀ x y, lo ≤ x → x ≤ y → y ≤ X → σ x ≤ σ y := fun x y h1 h2 h3 =>
    (hmono c hcm x (hsub1 x h1 (h2.trans h3)).2 y (hsub1 y (h1.trans h2) h3).2).1 h2
  have hA := harg c hca
  have hσup : σ xiStar ≤ σm := by
    have := (abs_le.1 hA).2
    rw [hσm, le_div_iff₀ hκ]; linarith [mul_comm kappaComb (σ xiStar)]
  have hσlow : -σm ≤ σ xiStar := by
    have := (abs_le.1 hA).1
    have h2 : -σm = (-1) / kappaComb := by rw [hσm]; ring
    rw [h2, div_le_iff₀ hκ]; linarith [mul_comm kappaComb (σ xiStar)]
  have hWreal : ∀ s : ℝ, ‖Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)‖ ≤ Cg * (1 + |s|) ^ (-(3 / 2) : ℝ) :=
    fun s => wtip_env_real hCwe hWenv s
  have hWbd : ∀ s : ℝ, ‖Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)‖ ≤ Cg := fun s => (hWreal s).trans (by
    have : (1 + |s|) ^ (-(3 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg s]) (by norm_num)
    nlinarith)
  have hWC : ∀ a b, xiStar - ρ ≤ a → b ≤ X →
      ContinuousOn (fun x => ‖Wtip P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖) (Icc a b) := fun a b ha hb =>
    ((continuous_Wtip P c d).comp_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.mul (hσcont.mono (hsubI a b ha hb))).neg))).norm
  have hint_full := hint c d hch Xi hXi lo X (by linarith) (hlo2.trans hXge) (by linarith)
  have hI1 := hint_full.mono_set (c := lo) (d := xiStar)
    (by rw [uIcc_of_le hlo2, uIcc_of_le (hlo2.trans hXge)]; exact Icc_subset_Icc le_rfl hXge)
  have hI2 := hint_full.mono_set (c := xiStar) (d := X)
    (by rw [uIcc_of_le hXge, uIcc_of_le (hlo2.trans hXge)]; exact Icc_subset_Icc hlo2 le_rfl)
  obtain ⟨hNint, hNpt, hNbd⟩ := hnear c hcn hH hdisp d hd1 hWbd Z hZfin hZ
  have hxe : ∀ x, lo ≤ x → x ≤ X → x ∉ Z → |Xi x - Xi xiStar| =
      |∑ k ∈ Finset.Icc 2 (2 * N), XiDet P c k x - ∑ k ∈ Finset.Icc 2 (2 * N), XiDet P c k xiStar| := by
    intro x h1 h2 h3
    rw [hXiZ x h1 h2 h3, hXiZ xiStar hlo2 hXge hξZ]
  have hDb : ∀ x ∈ Icc xiStar X, x ∉ Z → |Xi x - Xi xiStar| ≤
      ((Ad * lam c ^ 2) * (1 + |σ x|) ^ (1 / 2 : ℝ) + (Bd2 * c ^ (-(5 / 3) : ℝ)) * (1 + |σ x|)) +
        nearNf P c Cn N x := by
    intro x hx hxZ
    obtain ⟨n', hn2, hnN, hnl, hnr⟩ := xcell_exists hN2' (chiTilde P.toCutoffParams c)
      (fun a b ha hab => (hχm c hcχ).1 (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab) hx.2
    have h1 := hd c hcd hH n' x hn2 hnN hx.1 hnl hnr
    have h2 := hNpt x hx.1 hx.2 hxZ n' hn2 hnN hnl hnr
    rw [hxe x (hlo2.trans hx.1) hx.2 hxZ]
    linarith
  have hR := integral_clause_split_ae hXge (σ := σ) (σ' := deriv σ)
    (Wf := fun x => ‖Wtip P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖) (Df := fun x => |Xi x - Xi xiStar|)
    (Nf := nearNf P c Cn N) (σm := σm) (Cg := Cg) (A := Ad * lam c ^ 2) (B := Bd2 * c ^ (-(5 / 3) : ℝ))
    (Z := Z) hZfin hσm0 hCg0 (by positivity) (by positivity)
    (fun x hx => (hder x (hlo2.trans hx.1) hx.2).1)
    (hσ'cont.mono (hsubI _ _ (by linarith) le_rfl))
    (fun x hx => (hder x (hlo2.trans hx.1) hx.2).2)
    (fun x hx => by
      have := hmo xiStar x hlo2 hx.1 hx.2
      linarith)
    (hWC _ _ (by linarith) le_rfl) (fun x _ => norm_nonneg _) (fun x _ => hWreal (σ x)) hDb hI2 hNint
  have hlogc : 1 ≤ Real.log c := by
    have : Real.exp 1 ≤ c := by
      have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log c := Real.log_le_log (Real.exp_pos 1) this
  have hq : 0 < c ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hL2 : lam c ^ 2 = k4 * c ^ (-(4 / 3) : ℝ) := by
    rw [UpperE1.lam_eq hc0, mul_pow, hk4, ← Real.rpow_natCast (kTip ^ _) 2, ← Real.rpow_natCast (c ^ _) 2,
      ← Real.rpow_mul hk.le, ← Real.rpow_mul hc0.le]
    norm_num
  have hRs := right_scalar (c := c) (L2 := lam c ^ 2) (σm := σm) (s := σ X) (Cg := Cg) (Ad := Ad) (Bd2 := Bd2)
    (K := K) (T := T) (k4 := k4) (M := M) (N := N) hc3 hL2 hk40 hσm0 hCg0 hAd hBd2 hK0
    (le_max_left _ _) hs0 hsT hNle hM1 (by omega)
  -- lobe
  have hLob := lobe_integral_bound (lo := lo) (X0 := xiStar) hlo2 (σ := σ) (σ' := deriv σ)
    (Wf := fun x => ‖Wtip P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖) (κ := kappaComb) (C1 := C1l) (C2 := Cg)
    (A := Al * lam c ^ 2) hκ hC1l0 hCg0 (by positivity)
    (fun x hx => (hder x hx.1 (hx.2.trans hXge)).1)
    (hσ'cont.mono (hsubI _ _ (by linarith) hXge))
    (fun x hx => (hder x hx.1 (hx.2.trans hXge)).2)
    (fun x hx => (hmo x xiStar hx.1 hx.2 hXge).trans hσup)
    (hWC _ _ (by linarith) hXge) (fun x _ => norm_nonneg _)
    (fun x hx hs => wtip_env_lobe hCwe hWenv (σ x) hs) (fun x _ => hWreal (σ x))
  have hLle : ∫ x in lo..xiStar, ‖Wtip P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| * deriv σ x ≤
      ∫ x in lo..xiStar, ‖Wtip P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖ * ((Al * lam c ^ 2) * (1 + |σ x|)) *
        deriv σ x := by
    refine intervalIntegral.integral_mono_ae_restrict hlo2 hI1 ?_ ?_
    · exact ContinuousOn.intervalIntegrable_of_Icc hlo2 (((hWC _ _ (by linarith) hXge).mul
        (continuousOn_const.mul (continuousOn_const.add
          (hσcont.mono (hsubI _ _ (by linarith) hXge)).abs))).mul (hσ'cont.mono (hsubI _ _ (by linarith) hXge)))
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (hZfin.countable.ae_notMem volume)] with x hx hxZ
      have h1 := hlob c hcl hH x (by linarith [hx.1]) hx.2
      rw [← hxe x hx.1 (hx.2.trans hXge) hxZ] at h1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        (hder x hx.1 (hx.2.trans hXge)).2
  have hLq : 2 * ((Al * lam c ^ 2) * ((C1l + Cg) * (1 + 1 / kappaComb) ^ (3 / 2 : ℝ))) =
      Lc * c ^ (-(4 / 3) : ℝ) := by rw [hL2, hLc]; ring
  have hLq2 : Lc * c ^ (-(4 / 3) : ℝ) ≤ Lc * c ^ (-(4 / 3) : ℝ) * Real.log c := by
    calc Lc * c ^ (-(4 / 3) : ℝ) = Lc * c ^ (-(4 / 3) : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogc (mul_nonneg hLc0 hq.le)
  have hRs' : Cg * (Ad * lam c ^ 2) * (1 + σm) * Real.log (1 + σm + σ X) +
      2 * (Cg * (Bd2 * c ^ (-(5 / 3) : ℝ)) * √(1 + σm)) * √(1 + σm + σ X) +
        K * lam c ^ 2 * (1 + Real.log N) ≤ Rc * c ^ (-(4 / 3) : ℝ) * Real.log c := hRs
  have hfin : (Rc + Lc) * c ^ (-(4 / 3) : ℝ) * Real.log c =
      Rc * c ^ (-(4 / 3) : ℝ) * Real.log c + Lc * c ^ (-(4 / 3) : ℝ) * Real.log c := by ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  beta_reduce at hR hLob
  linarith only [hLle, hLob, hLq, hLq2, hRs', hR, hNbd, hfin]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_hb3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_hb3

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

set_option maxHeartbeats 1600000 in
theorem e7_hb3Of (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce Cs Cwe : ℝ, 0 ≤ Cs → 0 ≤ Cwe →
    ∃ C₁ ρ c1 : ℝ, 0 ≤ C₁ ∧ 0 < ρ ∧ ρ < xiStar ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      ∀ d : ℝ, |d| ≤ 1 / 100 →
      (∀ u : ℂ, ‖UpperE8.WtipOf D P c d u‖ ≤ Cwe * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) →
      ∀ lo : ℝ, xiStar - ρ ≤ lo → lo ≤ xiStar → ∀ Xi : ℝ → ℝ, Continuous Xi → ∀ Z : Set ℝ, Z.Finite → xiStar ∉ Z →
      (∀ x : ℝ, lo ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → x ∉ Z →
        Xi x = ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k x) →
      (∀ x : ℝ, xiStar ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → x ∉ Z →
        (∀ k : ℕ, 1 ≤ k → -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ≠ airyZero k) ∧
        ∀ m : ℕ, 2 ≤ m → m ≤ Nsplit P.toCutoffParams c → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ)) →
      ∫ x in lo..xsplitOf D.toOuterTipDatum P.toCutoffParams c, ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ *
          |Xi x - Xi xiStar| * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x ≤ C₁ * c ^ (-(4 / 3) : ℝ) * Real.log c := by
  obtain ⟨νs, hνs, hνs10, Km, hdiff⟩ := xiDet_diff_sigmaOf D
  refine ⟨νs, hνs, hνs10, Km, fun P hP hK hCI Ce Cs Cwe hCs hCwe => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := hν
  have hk := kTip_pos
  have hκ := kappaComb_pos
  have hν0 := P.ν0_pos
  obtain ⟨Ad, Bd2, c1d, hAd, hBd2, hc1d, hd⟩ := hdiff P hP hK hCI Ce
  obtain ⟨ρl, Al, c1l, hρl, hρlξ, hAl, hc1l, hlob⟩ := xiDet_diff_lobeOf D P hν (Ce := Ce)
  have hmin0 : 0 < min 1 kappaComb := lt_min one_pos hκ
  set Cg : ℝ := Cwe * (min 1 kappaComb) ^ (-(3 / 2) : ℝ) with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  obtain ⟨Cn, K, c1n, hCn, hK0, hc1n, hnear⟩ := nearSite_intOf D P hν Ce Cs Cg hCs hCg0
  obtain ⟨ρh, c1h, hρh, hρhξ, hc1h, hint⟩ := e7_hintOf D P
  obtain ⟨r1, hr1, hr1ξ, c1w, hc1w, hwin⟩ := sigmaHatOf_window D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨rs, hrs, c1x, hc1x, hxge⟩ := xsplit_geOf D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨ρm, c1m, hρm, hρmξ, hc1m, hmono⟩ := sigmaHat_le_iffOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1a, hc1a, harg⟩ := airyArg_xiStar_leOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨ρσ, c1σ, hρσ, hρσξ, hc1σ, hσc⟩ := sigmaHat_c1_windowOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1u, hc1u, hU⟩ := uSiteOf_eq_chart D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨c1χ, hc1χ, hχm⟩ := UpperE8.chiTildeOf_mono D.toOuterTipDatum P.toCutoffParams hν'
  set M : ℝ := max 1 kTip with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  set T : ℝ := max 1 (23 * M ^ 2 / kappaComb ^ 3) with hT
  set σm : ℝ := 1 / kappaComb with hσm
  have hσm0 : 0 ≤ σm := by positivity
  set k4 : ℝ := kTip ^ (-(4 / 3) : ℝ) with hk4
  have hk40 : 0 ≤ k4 := by positivity
  set C1l : ℝ := Cg * (2 + 1 / ((4 / 3) * kappaComb ^ (3 / 2 : ℝ))) with hC1l
  have hC1l0 : 0 ≤ C1l := by positivity
  set Rc : ℝ := Cg * Ad * k4 * (1 + σm) * (1 + Real.log (1 + σm + T)) +
    2 * Cg * Bd2 * √(1 + σm) * √(1 + σm + T) + K * k4 * (2 + Real.log M) with hRc
  have hlogT : 0 ≤ Real.log (1 + σm + T) := Real.log_nonneg (by linarith [le_max_left (1 : ℝ) (23 * M ^ 2 / kappaComb ^ 3)])
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hRc0 : 0 ≤ Rc := by positivity
  set Lc : ℝ := 2 * (Al * k4 * ((C1l + Cg) * (1 + 1 / kappaComb) ^ (3 / 2 : ℝ))) with hLc
  have hLc0 : 0 ≤ Lc := by positivity
  obtain ⟨ρ, hρ0, hρξ, hρ1, hρ2, hρ3, hρ4, hρ5⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ρ ≤ ρl ∧ ρ ≤ ρh ∧ ρ ≤ r1 ∧
      ρ ≤ ρm ∧ ρ ≤ ρσ :=
    ⟨min (min (min ρl ρh) (min r1 ρm)) ρσ, lt_min (lt_min (lt_min hρl hρh) (lt_min hr1 hρm)) hρσ,
      lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hρlξ,
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), min_le_right _ _⟩
  refine ⟨Rc + Lc, ρ, max (max (max (max c1d c1l) (max c1n c1h)) (max (max c1w c1x) (max c1m c1a)))
    (max (max (max c1σ c1u) (max c1χ 3)) (4 / P.ν0)), by positivity, hρ0, hρξ, ?_, ?_⟩
  · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left hc1d)))
  intro c hc hH hdisp d hd1 hWenv lo hlo1 hlo2 Xi hXi Z hZfin hξZ hXiZ hZ
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcd, hcl⟩, ⟨hcn, hch⟩⟩, ⟨⟨hcw, hcx⟩, ⟨hcm, hca⟩⟩⟩, ⟨⟨⟨hcσ, hcu⟩, ⟨hcχ, hc3⟩⟩, hc4⟩⟩ := hc
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := lam_pos7 hc0
  have hcN : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  obtain ⟨hN1, hN2⟩ := nsplit_ge P.toCutoffParams hcN
  have hN2' : 2 ≤ Nsplit P.toCutoffParams c := by
    have h4 : 4 ≤ P.ν0 * c := by rwa [div_le_iff₀ hν0, mul_comm] at hc4
    have : (2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨hXs1, hwd⟩ := hwin c hcw
  have hXge : xiStar ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c := by linarith [hxge c hcx]
  have hNle : (Nsplit P.toCutoffParams c : ℝ) ≤ M * c := by
    have h1 : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    have h2 : P.ν0 * c ≤ kTip / 10 * c := mul_le_mul_of_nonneg_right hν hc0.le
    have h3 : kTip ≤ M := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h3 hc0.le]
  have hsX : kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (xsplitOf D.toOuterTipDatum P.toCutoffParams c) =
      -airyZero (Nsplit P.toCutoffParams c) := by
    have h1 := hU c hcu (Nsplit P.toCutoffParams c) hN2' (by omega)
    have h2 : UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c) = airyZero (Nsplit P.toCutoffParams c) := by
      unfold UpperE8.uSiteOf; exact if_pos (le_refl _)
    rw [h2] at h1
    show kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ)) = _
    linarith
  obtain ⟨hs0, hsT⟩ := sigmaX_le (c := c) (M := M) hκ hsX (airyZero_abs_cube_bounds hN2').2 hNle hM1
    (by linarith) (by linarith [airyZero_neg (Nsplit P.toCutoffParams c)])
  set X := xsplitOf D.toOuterTipDatum P.toCutoffParams c with hX
  set N := Nsplit P.toCutoffParams c with hN
  set σ := sigmaHatOf D.toOuterTipDatum P.toCutoffParams c with hσ
  have hsub1 : ∀ x, lo ≤ x → x ≤ X → x ∈ Icc (xiStar - ρσ) (xiStar + 2) ∧ x ∈ Icc (xiStar - ρm) (xiStar + 2) :=
    fun x h1 h2 => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hder : ∀ x, lo ≤ x → x ≤ X → HasDerivAt σ (deriv σ x) x ∧ 0 ≤ deriv σ x := by
    intro x h1 h2
    obtain ⟨d', hd', hpos⟩ := hwd x (by linarith) h2
    rw [hd'.deriv]; exact ⟨hd', hpos.le⟩
  obtain ⟨hσcont, hσ'cont⟩ := hσc c hcσ
  have hsubI : ∀ a b, xiStar - ρ ≤ a → b ≤ X → Icc a b ⊆ Icc (xiStar - ρσ) (xiStar + 2) :=
    fun a b ha hb x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmo : ∀ x y, lo ≤ x → x ≤ y → y ≤ X → σ x ≤ σ y := fun x y h1 h2 h3 =>
    (hmono c hcm x (hsub1 x h1 (h2.trans h3)).2 y (hsub1 y (h1.trans h2) h3).2).1 h2
  have hA := harg c hca
  have hσup : σ xiStar ≤ σm := by
    have := (abs_le.1 hA).2
    rw [hσm, le_div_iff₀ hκ]; linarith [mul_comm kappaComb (σ xiStar)]
  have hσlow : -σm ≤ σ xiStar := by
    have := (abs_le.1 hA).1
    have h2 : -σm = (-1) / kappaComb := by rw [hσm]; ring
    rw [h2, div_le_iff₀ hκ]; linarith [mul_comm kappaComb (σ xiStar)]
  have hWreal : ∀ s : ℝ, ‖UpperE8.WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)‖ ≤ Cg * (1 + |s|) ^ (-(3 / 2) : ℝ) :=
    fun s => wtip_env_realOf D hCwe hWenv s
  have hWbd : ∀ s : ℝ, ‖UpperE8.WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)‖ ≤ Cg := fun s => (hWreal s).trans (by
    have : (1 + |s|) ^ (-(3 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg s]) (by norm_num)
    nlinarith)
  have hWC : ∀ a b, xiStar - ρ ≤ a → b ≤ X →
      ContinuousOn (fun x => ‖UpperE8.WtipOf D P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖) (Icc a b) := fun a b ha hb =>
    ((continuous_WtipOf D P c d).comp_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.mul (hσcont.mono (hsubI a b ha hb))).neg))).norm
  have hint_full := hint c d hch Xi hXi lo X (by linarith) (hlo2.trans hXge) (by linarith)
  have hI1 := hint_full.mono_set (c := lo) (d := xiStar)
    (by rw [uIcc_of_le hlo2, uIcc_of_le (hlo2.trans hXge)]; exact Icc_subset_Icc le_rfl hXge)
  have hI2 := hint_full.mono_set (c := xiStar) (d := X)
    (by rw [uIcc_of_le hXge, uIcc_of_le (hlo2.trans hXge)]; exact Icc_subset_Icc hlo2 le_rfl)
  obtain ⟨hNint, hNpt, hNbd⟩ := hnear c hcn hH hdisp d hd1 hWbd Z hZfin hZ
  have hxe : ∀ x, lo ≤ x → x ≤ X → x ∉ Z → |Xi x - Xi xiStar| =
      |∑ k ∈ Finset.Icc 2 (2 * N), XiDetOf D P c k x - ∑ k ∈ Finset.Icc 2 (2 * N), XiDetOf D P c k xiStar| := by
    intro x h1 h2 h3
    rw [hXiZ x h1 h2 h3, hXiZ xiStar hlo2 hXge hξZ]
  have hDb : ∀ x ∈ Icc xiStar X, x ∉ Z → |Xi x - Xi xiStar| ≤
      ((Ad * lam c ^ 2) * (1 + |σ x|) ^ (1 / 2 : ℝ) + (Bd2 * c ^ (-(5 / 3) : ℝ)) * (1 + |σ x|)) +
        nearNfOf D P c Cn N x := by
    intro x hx hxZ
    obtain ⟨n', hn2, hnN, hnl, hnr⟩ := xcell_exists hN2' (chiTildeOf D.toOuterTipDatum P.toCutoffParams c)
      (fun a b ha hab => (hχm c hcχ).1 (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab) hx.2
    have h1 := hd c hcd hH n' x hn2 hnN hx.1 hnl hnr
    have h2 := hNpt x hx.1 hx.2 hxZ n' hn2 hnN hnl hnr
    rw [hxe x (hlo2.trans hx.1) hx.2 hxZ]
    linarith
  have hR := integral_clause_split_ae hXge (σ := σ) (σ' := deriv σ)
    (Wf := fun x => ‖UpperE8.WtipOf D P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖) (Df := fun x => |Xi x - Xi xiStar|)
    (Nf := nearNfOf D P c Cn N) (σm := σm) (Cg := Cg) (A := Ad * lam c ^ 2) (B := Bd2 * c ^ (-(5 / 3) : ℝ))
    (Z := Z) hZfin hσm0 hCg0 (by positivity) (by positivity)
    (fun x hx => (hder x (hlo2.trans hx.1) hx.2).1)
    (hσ'cont.mono (hsubI _ _ (by linarith) le_rfl))
    (fun x hx => (hder x (hlo2.trans hx.1) hx.2).2)
    (fun x hx => by
      have := hmo xiStar x hlo2 hx.1 hx.2
      linarith)
    (hWC _ _ (by linarith) le_rfl) (fun x _ => norm_nonneg _) (fun x _ => hWreal (σ x)) hDb hI2 hNint
  have hlogc : 1 ≤ Real.log c := by
    have : Real.exp 1 ≤ c := by
      have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log c := Real.log_le_log (Real.exp_pos 1) this
  have hq : 0 < c ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hL2 : lam c ^ 2 = k4 * c ^ (-(4 / 3) : ℝ) := by
    rw [UpperE1.lam_eq hc0, mul_pow, hk4, ← Real.rpow_natCast (kTip ^ _) 2, ← Real.rpow_natCast (c ^ _) 2,
      ← Real.rpow_mul hk.le, ← Real.rpow_mul hc0.le]
    norm_num
  have hRs := right_scalar (c := c) (L2 := lam c ^ 2) (σm := σm) (s := σ X) (Cg := Cg) (Ad := Ad) (Bd2 := Bd2)
    (K := K) (T := T) (k4 := k4) (M := M) (N := N) hc3 hL2 hk40 hσm0 hCg0 hAd hBd2 hK0
    (le_max_left _ _) hs0 hsT hNle hM1 (by omega)
  -- lobe
  have hLob := lobe_integral_bound (lo := lo) (X0 := xiStar) hlo2 (σ := σ) (σ' := deriv σ)
    (Wf := fun x => ‖UpperE8.WtipOf D P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖) (κ := kappaComb) (C1 := C1l) (C2 := Cg)
    (A := Al * lam c ^ 2) hκ hC1l0 hCg0 (by positivity)
    (fun x hx => (hder x hx.1 (hx.2.trans hXge)).1)
    (hσ'cont.mono (hsubI _ _ (by linarith) hXge))
    (fun x hx => (hder x hx.1 (hx.2.trans hXge)).2)
    (fun x hx => (hmo x xiStar hx.1 hx.2 hXge).trans hσup)
    (hWC _ _ (by linarith) hXge) (fun x _ => norm_nonneg _)
    (fun x hx hs => wtip_env_lobeOf D hCwe hWenv (σ x) hs) (fun x _ => hWreal (σ x))
  have hLle : ∫ x in lo..xiStar, ‖UpperE8.WtipOf D P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| * deriv σ x ≤
      ∫ x in lo..xiStar, ‖UpperE8.WtipOf D P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖ * ((Al * lam c ^ 2) * (1 + |σ x|)) *
        deriv σ x := by
    refine intervalIntegral.integral_mono_ae_restrict hlo2 hI1 ?_ ?_
    · exact ContinuousOn.intervalIntegrable_of_Icc hlo2 (((hWC _ _ (by linarith) hXge).mul
        (continuousOn_const.mul (continuousOn_const.add
          (hσcont.mono (hsubI _ _ (by linarith) hXge)).abs))).mul (hσ'cont.mono (hsubI _ _ (by linarith) hXge)))
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (hZfin.countable.ae_notMem volume)] with x hx hxZ
      have h1 := hlob c hcl hH x (by linarith [hx.1]) hx.2
      rw [← hxe x hx.1 (hx.2.trans hXge) hxZ] at h1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        (hder x hx.1 (hx.2.trans hXge)).2
  have hLq : 2 * ((Al * lam c ^ 2) * ((C1l + Cg) * (1 + 1 / kappaComb) ^ (3 / 2 : ℝ))) =
      Lc * c ^ (-(4 / 3) : ℝ) := by rw [hL2, hLc]; ring
  have hLq2 : Lc * c ^ (-(4 / 3) : ℝ) ≤ Lc * c ^ (-(4 / 3) : ℝ) * Real.log c := by
    calc Lc * c ^ (-(4 / 3) : ℝ) = Lc * c ^ (-(4 / 3) : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogc (mul_nonneg hLc0 hq.le)
  have hRs' : Cg * (Ad * lam c ^ 2) * (1 + σm) * Real.log (1 + σm + σ X) +
      2 * (Cg * (Bd2 * c ^ (-(5 / 3) : ℝ)) * √(1 + σm)) * √(1 + σm + σ X) +
        K * lam c ^ 2 * (1 + Real.log N) ≤ Rc * c ^ (-(4 / 3) : ℝ) * Real.log c := hRs
  have hfin : (Rc + Lc) * c ^ (-(4 / 3) : ℝ) * Real.log c =
      Rc * c ^ (-(4 / 3) : ℝ) * Real.log c + Lc * c ^ (-(4 / 3) : ℝ) * Real.log c := by ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  beta_reduce at hR hLob
  linarith only [hLle, hLob, hLq, hLq2, hRs', hR, hNbd, hfin]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_hb3Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_hb3Of

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
