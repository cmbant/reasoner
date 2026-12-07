module

public import FormalResearch.ModularBootstrap.FiveTerm.OuterEndpointI
public import FormalResearch.ModularBootstrap.Mixtures.JetsOuter
public import FormalResearch.ModularBootstrap.Mixtures.CtuCommonRegularisation

/-!
# Two-sided endpoint bound near `z = ±i` for `GoutWA w A` and `ctu:common-functional` (Lemma ctu.2a)

`constant_term_universality.tex`, Lemma ctu.2a (`ctu:common-functional`):
* Two-sided endpoint bound near `z = ±i` for `G_outer^{(w, A)}` (`w ≥ 1`, `JetAmplitude A`):
  `|GoutWA w A z| ≍ |1 + z²|⁻¹ (1 + |log |1 + z²||)^{w - 1/2}` (`goutWA_near_I_two_sided`),
  logarithmic form `log |GoutWA w A z| + log |1 + z²| - (w - 1/2) log (1 + |log |1 + z²||) = O(1)`
  (`goutWA_near_I_log_O1`).
* The `(w, A)`-independent conjugated class `HConj H h1` (holomorphic on `Ω`, continuous on
  `closure Ω ∖ {±i, 1}`, real-symmetric, `H(z) = 1 + h₁ z + O(|z|²)` at `0`, bounded near `1`,
  and `|H(z)| = O(|1 + z²|^b)` near `±i` for some `b > -1/2`).
* Class independence (`ctu:common-functional` (1)): `HAdm F c1 ↔ HConj (G · F) (c1 + g1)`
  (`HAdm.mul_goutWA`, `HConj.div_goutWA`, `ctu_common_class_iff`, `ctu_common_class_eq`).
* Unified statement `ctu_common_functional` assembling all three clauses (1)-(3) of Lemma ctu.2a:
  (1) defect identity, phase + modulus defect split, and class independence;
  (2) exact minimum `α_tip g₁(w, A)`, attainment at `F_* = (1 + z²)/G`, detuning ratio `q(y)`,
      and equality criterion;
  (3) full regularisation clause (`ctu_common_regularisation`).

All results are proved unconditionally.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter

namespace FormalResearch.ModularBootstrap.Mixtures

/-! ### 1. Exact two-sided strip-amplitude bounds for `aW` and `aWA w A` -/

lemma aW_log_bounds :
    ∃ m M : ℝ, ∀ τ : ℝ,
      2 * Real.log (1 + |τ|) + m ≤ aW τ ∧ aW τ ≤ 2 * Real.log (1 + |τ|) + M := by
  obtain ⟨m, M, hXb⟩ := aXb_log_bounds
  refine ⟨4 * m, 4 * M, fun τ => ?_⟩
  have heq : aW τ = 4 * OuterStrip.aXb τ := by
    unfold aW OuterStrip.aXb
    rw [Real.log_div (xT_pos τ).ne' xiStar_pos.ne', Real.log_div (bT_pos τ).ne' xiStar_pos.ne']
    ring
  rw [heq]
  obtain ⟨h1, h2⟩ := hXb τ
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

/-- Exact two-sided asymptotic of `aWA w A`:
`aWA w A τ = (π / 2) |τ| + (w - 1 / 2) log (1 + |τ|) + O(1)` for `w ≥ 1` and `JetAmplitude A`. -/
theorem aWA_exact_bounds (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    ∃ m M : ℝ, ∀ τ : ℝ,
      (π / 2) * |τ| + ((w : ℝ) - 1 / 2) * Real.log (1 + |τ|) + m ≤ aWA w A τ ∧
      aWA w A τ ≤ (π / 2) * |τ| + ((w : ℝ) - 1 / 2) * Real.log (1 + |τ|) + M := by
  obtain ⟨mW, MW, hW⟩ := aW_log_bounds
  obtain ⟨mR, MR, hR⟩ := aRel_bounds hA
  set Lmax : ℝ := Real.log (1 / (1 - Real.exp (-(4 * π * xiStar))))
  set c_w : ℝ := (2 * ((w - 1 : ℕ) : ℝ) + 1) / 4
  have hcw_pos : 0 < c_w := by positivity
  have hcw_two : 2 * c_w = (w : ℝ) - 1 / 2 := by
    have hw' : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by rw [Nat.cast_sub hw, Nat.cast_one]
    dsimp only [c_w]; rw [hw']; ring
  refine ⟨-((13 / 4) * Real.log 2) - 2 * Lmax + c_w * mW + mR,
    ((1 / 2) * Real.log 2 - 2 * Real.log (1 - Real.exp (-(4 * π * xiStar)))) + c_w * MW + MR,
    fun τ => ?_⟩
  have hre : aWA w A τ =
      (OuterStrip.aRest τ - 2 * Real.log (lamT τ)) + c_w * aW τ + aRel A τ := by
    have hxb : OuterStrip.aXb τ = (1 / 4) * aW τ := by
      unfold OuterStrip.aXb aW
      rw [Real.log_div (xT_pos τ).ne' xiStar_pos.ne', Real.log_div (bT_pos τ).ne' xiStar_pos.ne']
      ring
    unfold aWA
    rw [OuterStrip.aAmp_eq_aXb_add_aRest τ, hxb]
    dsimp only [c_w]; ring
  rw [hre]
  have hrest1 := aRest_linear_lower τ
  have hrest2 := OuterStrip.aRest_le τ
  obtain ⟨hlam1, hlam2⟩ := lamLog_bounds τ
  obtain ⟨hW1, hW2⟩ := hW τ
  obtain ⟨hR1, hR2⟩ := hR τ
  have hW1' : ((w : ℝ) - 1 / 2) * Real.log (1 + |τ|) + c_w * mW ≤ c_w * aW τ := by
    have := mul_le_mul_of_nonneg_left hW1 hcw_pos.le
    rw [← hcw_two]; linarith only [this]
  have hW2' : c_w * aW τ ≤ ((w : ℝ) - 1 / 2) * Real.log (1 + |τ|) + c_w * MW := by
    have := mul_le_mul_of_nonneg_left hW2 hcw_pos.le
    rw [← hcw_two]; linarith only [this]
  constructor
  · linarith only [hrest1, hlam2, hW1', hR1]
  · linarith only [hrest2, hlam1, hW2', hR2]

/-! ### 2. Two-sided endpoint bound near `z = ±i` for `GoutWA w A` -/

/-- **`ctu:common-functional` / `ctu:jets`, two-sided endpoint bound near `z = ±i`** (multiplicative form):
for `w ≥ 1` and `JetAmplitude A`, `|G_outer^{(w,A)}(z)| ≍ |1 + z²|⁻¹ (1 + |log |1 + z²||)^{w - 1/2}`
near `z = ±i` on `closure Ω ∖ {±i}`. -/
theorem goutWA_near_I_two_sided (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    ∃ C c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ z ∈ closure halfDisc, z ≠ Complex.I → z ≠ -Complex.I →
      (‖z - Complex.I‖ < r ∨ ‖z + Complex.I‖ < r) →
      c * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ ((w : ℝ) - 1 / 2) ≤ ‖GoutWA w A z‖ ∧
      ‖GoutWA w A z‖ ≤ C * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ ((w : ℝ) - 1 / 2) := by
  obtain ⟨m, M, hamp⟩ := aWA_exact_bounds w hw hA
  have hpi := Real.pi_pos
  set β : ℝ := (w : ℝ) - 1 / 2
  have hβ_pos : 0 < β := by
    have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    dsimp only [β]; linarith only [hw1]
  obtain ⟨κ, hκ0, hκ⟩ := re_hbarA_log_bounds (amp_aWA w hA) (by positivity : (0 : ℝ) ≤ π / 2)
    hβ_pos.le (fun t => (hamp t).1) (fun t => (hamp t).2)
  set p : ℝ := -((2 * ((w - 1 : ℕ) : ℝ) + 1) / 4)
  set c_e : ℝ := Real.exp (m - (π / 2 + β) * κ) * (1 / 3 : ℝ) ^ β
  set C_e : ℝ := Real.exp (M + (π / 2 + β) * κ) * 4 * (3 : ℝ) ^ β
  set n1 : ℝ := (11 / 12 : ℝ) ^ (1 / 2 : ℝ)
  set n2 : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ)
  set q1 : ℝ := min ((1 / Cq) ^ p) (Cq ^ p)
  set q2 : ℝ := max ((1 / Cq) ^ p) (Cq ^ p)
  have hCq := Cq_pos
  have hc_e : 0 < c_e := by positivity
  have hq1 : 0 < q1 := lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hCq _)
  have hn1 : 0 < n1 := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C_e * n2 * q2, c_e * n1 * q1 / 4, 1 / 12, by positivity, by norm_num,
    fun z hz hzI hzI' hr => ?_⟩
  have hz1 : z ≠ 1 := by
    intro h; subst h
    have hsq2 : (1 : ℝ) < √2 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1 : ‖(1 : ℂ) - Complex.I‖ = √2 := by rw [Complex.norm_def, Complex.normSq_apply]; norm_num
    have h2 : ‖(1 : ℂ) + Complex.I‖ = √2 := by rw [Complex.norm_def, Complex.normSq_apply]; norm_num
    rcases hr with h | h <;> [rw [h1] at h; rw [h2] at h] <;> linarith only [h, hsq2]
  have hzD : z ∈ closure halfDisc \ singPts := by
    refine ⟨hz, fun h => ?_⟩
    simp only [singPts, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    tauto
  have hstrip := sInv_mem_closedStrip' hzD
  obtain ⟨hElo, hEhi⟩ := hκ (sInv z) hstrip
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_strip_equiv_norm_one_add_sq hz hzI hzI'
  obtain ⟨hlog_lo, hlog_hi⟩ := one_add_strip_im_equiv_log hz hzI hzI'
  have hLpos : 0 < 1 + |Real.log ‖1 + z ^ 2‖| := by positivity
  have hSpos : 0 < 1 + |(sInv z).im| := by positivity
  have hNpos : 0 < ‖1 + z ^ 2‖ := by
    rw [norm_one_add_sq_eq]
    exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzI))
      (norm_pos_iff.mpr (fun h => hzI' (eq_neg_of_add_eq_zero_left h)))
  have hexp_log : Real.exp (β * Real.log (1 + |(sInv z).im|)) = (1 + |(sInv z).im|) ^ β := by
    rw [mul_comm, ← Real.rpow_def_of_pos hSpos]
  have hpow_lo : (1 / 3 : ℝ) ^ β * (1 + |Real.log ‖1 + z ^ 2‖|) ^ β ≤ (1 + |(sInv z).im|) ^ β := by
    rw [← Real.mul_rpow (by norm_num) hLpos.le]
    exact Real.rpow_le_rpow (by positivity) hlog_lo hβ_pos.le
  have hpow_hi : (1 + |(sInv z).im|) ^ β ≤ (3 : ℝ) ^ β * (1 + |Real.log ‖1 + z ^ 2‖|) ^ β := by
    rw [← Real.mul_rpow (by norm_num) hLpos.le]
    exact Real.rpow_le_rpow hSpos.le hlog_hi hβ_pos.le
  have hExp_lo : c_e * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ β ≤
      Real.exp (hbarA (aWA w A) (sInv z)).re := by
    have hsplit : Real.exp ((π / 2) * |(sInv z).im| + β * Real.log (1 + |(sInv z).im|) +
          m - (π / 2 + β) * κ) =
        Real.exp (m - (π / 2 + β) * κ) * Real.exp (π * |(sInv z).im| / 2) *
          (1 + |(sInv z).im|) ^ β := by
      rw [← hexp_log, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc c_e * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ β
        = Real.exp (m - (π / 2 + β) * κ) * ‖1 + z ^ 2‖⁻¹ *
            ((1 / 3 : ℝ) ^ β * (1 + |Real.log ‖1 + z ^ 2‖|) ^ β) := by
          dsimp only [c_e]; ring
      _ ≤ Real.exp (m - (π / 2 + β) * κ) * Real.exp (π * |(sInv z).im| / 2) *
            (1 + |(sInv z).im|) ^ β := by
          gcongr
      _ = Real.exp ((π / 2) * |(sInv z).im| + β * Real.log (1 + |(sInv z).im|) +
            m - (π / 2 + β) * κ) := hsplit.symm
      _ ≤ Real.exp (hbarA (aWA w A) (sInv z)).re := Real.exp_le_exp.mpr hElo
  have hExp_hi : Real.exp (hbarA (aWA w A) (sInv z)).re ≤
      C_e * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ β := by
    have hsplit : Real.exp ((π / 2) * |(sInv z).im| + β * Real.log (1 + |(sInv z).im|) +
          M + (π / 2 + β) * κ) =
        Real.exp (M + (π / 2 + β) * κ) * Real.exp (π * |(sInv z).im| / 2) *
          (1 + |(sInv z).im|) ^ β := by
      rw [← hexp_log, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (hbarA (aWA w A) (sInv z)).re
        ≤ Real.exp ((π / 2) * |(sInv z).im| + β * Real.log (1 + |(sInv z).im|) +
            M + (π / 2 + β) * κ) := Real.exp_le_exp.mpr hEhi
      _ = Real.exp (M + (π / 2 + β) * κ) * Real.exp (π * |(sInv z).im| / 2) *
            (1 + |(sInv z).im|) ^ β := hsplit
      _ ≤ Real.exp (M + (π / 2 + β) * κ) * (4 * ‖1 + z ^ 2‖⁻¹) *
            ((3 : ℝ) ^ β * (1 + |Real.log ‖1 + z ^ 2‖|) ^ β) := by
          gcongr
      _ = C_e * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ β := by
          dsimp only [C_e]; ring
  have hre : z.re < 1 / 12 := by
    rcases hr with h | h
    · have := Complex.re_le_norm (z - Complex.I); simp at this; linarith only [this, h]
    · have := Complex.re_le_norm (z + Complex.I); simp at this; linarith only [this, h]
  have hsub1 : 11 / 12 ≤ ‖1 - z‖ := by
    have : (1 - z).re ≤ ‖1 - z‖ := Complex.re_le_norm _
    simp at this; linarith only [this, hre]
  have hN1 : n1 ≤ ‖1 - z‖ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hsub1 (by norm_num)
  have hN2 : ‖1 - z‖ ^ (1 / 2 : ℝ) ≤ n2 :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_one_sub_le hz) (by norm_num)
  have hqb := norm_qBd_bounds_near_I hz hzI hzI' hr
  have hQb := rpow_between p (by positivity : 0 < 1 / Cq) hqb.1 hqb.2
  have hDD : (1 : ℝ) ≤ ‖1 + z‖ ^ 2 ∧ ‖1 + z‖ ^ 2 ≤ 4 :=
    ⟨by nlinarith only [one_le_norm_one_add hz],
      by nlinarith only [norm_one_add_le hz, norm_nonneg (1 + z)]⟩
  have hpb := prod_bounds (E := Real.exp (hbarA (aWA w A) (sInv z)).re * ‖1 - z‖ ^ (1 / 2 : ℝ))
    (Q := ‖qBd z‖ ^ p) (D := ‖1 + z‖ ^ 2)
    (e1 := c_e * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ β * n1)
    (e2 := C_e * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ β * n2)
    (q1 := q1) (q2 := q2) (d1 := 1) (d2 := 4)
    (by positivity) hq1 one_pos
    ⟨mul_le_mul hExp_lo hN1 hn1.le (Real.exp_pos _).le,
      mul_le_mul hExp_hi hN2 (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)⟩
    hQb hDD
  rw [norm_goutWA w A hzD]
  have hgeq : Real.exp (hbarA (aWA w A) (sInv z)).re * ‖1 - z‖ ^ (1 / 2 : ℝ) / ‖1 + z‖ ^ 2 *
      ‖qBd z‖ ^ p =
      (Real.exp (hbarA (aWA w A) (sInv z)).re * ‖1 - z‖ ^ (1 / 2 : ℝ)) * ‖qBd z‖ ^ p /
        ‖1 + z‖ ^ 2 := by ring
  rw [hgeq]
  constructor
  · exact le_trans (by ring_nf; rfl) hpb.1
  · exact hpb.2.trans_eq (by ring)

/-- **`ctu:common-functional`, logarithmic endpoint bound near `z = ±i`** for `GoutWA w A`:
`log |G_outer^{(w,A)}(z)| + log |1 + z²| - (w - 1/2) log (1 + |log |1 + z²||) = O(1)` near `±i`. -/
theorem goutWA_near_I_log_O1 (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    ∃ M r : ℝ, 0 < r ∧ ∀ z ∈ closure halfDisc, z ≠ Complex.I → z ≠ -Complex.I →
      (‖z - Complex.I‖ < r ∨ ‖z + Complex.I‖ < r) →
      |Real.log ‖GoutWA w A z‖ + Real.log ‖1 + z ^ 2‖ -
        ((w : ℝ) - 1 / 2) * Real.log (1 + |Real.log ‖1 + z ^ 2‖|)| ≤ M := by
  obtain ⟨C, c, r, hc, hr, hb⟩ := goutWA_near_I_two_sided w hw hA
  refine ⟨max |Real.log c| |Real.log C|, r, hr, fun z hz hzI hzI' hzr => ?_⟩
  obtain ⟨hlo, hhi⟩ := hb z hz hzI hzI' hzr
  have hNpos : 0 < ‖1 + z ^ 2‖ := by
    rw [norm_one_add_sq_eq]
    exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzI))
      (norm_pos_iff.mpr (fun h => hzI' (eq_neg_of_add_eq_zero_left h)))
  have hLpos : 0 < 1 + |Real.log ‖1 + z ^ 2‖| := by positivity
  have hGpos : 0 < ‖GoutWA w A z‖ := lt_of_lt_of_le (by positivity) hlo
  have hCpos : 0 < C := by
    have hP : 0 < ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ ((w : ℝ) - 1 / 2) := by positivity
    have hle : c * (‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ ((w : ℝ) - 1 / 2)) ≤
        C * (‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ ((w : ℝ) - 1 / 2)) := by
      linarith only [hlo, hhi]
    exact lt_of_lt_of_le hc (le_of_mul_le_mul_right hle hP)
  have h1 : Real.log c - Real.log ‖1 + z ^ 2‖ + ((w : ℝ) - 1 / 2) * Real.log (1 + |Real.log ‖1 + z ^ 2‖|) ≤
      Real.log ‖GoutWA w A z‖ := by
    have := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hc.ne' (inv_pos.mpr hNpos).ne',
      Real.log_inv, Real.log_rpow hLpos] at this
    linarith only [this]
  have h2 : Real.log ‖GoutWA w A z‖ ≤
      Real.log C - Real.log ‖1 + z ^ 2‖ + ((w : ℝ) - 1 / 2) * Real.log (1 + |Real.log ‖1 + z ^ 2‖|) := by
    have := Real.log_le_log hGpos hhi
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hCpos.ne' (inv_pos.mpr hNpos).ne',
      Real.log_inv, Real.log_rpow hLpos] at this
    linarith only [this]
  rw [abs_le]
  exact ⟨by linarith only [h1, neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log C|],
    by linarith only [h2, le_abs_self (Real.log C), le_max_right |Real.log c| |Real.log C|]⟩

/-! ### 3. The common conjugated class `HConj` (`ctu:common-functional` (1)) -/

/-- The `(w, A)`-independent conjugated class of Lemma ctu.2a (`ctu:common-functional` (1)):
`H` holomorphic on `Ω`, continuous on `closure Ω ∖ {±i, 1}`, real-symmetric,
`H(z) = 1 + h₁ z + O(|z|²)` at `0`, bounded near `1`, and `|H(z)| = O(|1 + z²|^b)` near `±i`
for some exponent `b > -1/2`. -/
structure HConj (H : ℂ → ℂ) (h1 : ℝ) : Prop where
  diff : DifferentiableOn ℂ H halfDisc
  cont : ContinuousOn H (closure halfDisc \ singPts)
  conj : ∀ z ∈ halfDisc, H (starRingEnd ℂ z) = starRingEnd ℂ (H z)
  jet : ∃ C r : ℝ, 0 < r ∧ ∀ z ∈ closure halfDisc, ‖z‖ < r → ‖H z - 1 - h1 * z‖ ≤ C * ‖z‖ ^ 2
  near_one : ∃ C r : ℝ, 0 < r ∧ ∀ z ∈ closure halfDisc, z ≠ 1 → ‖z - 1‖ < r → ‖H z‖ ≤ C
  near_I : ∃ C r b : ℝ, 0 < r ∧ -(1 / 2 : ℝ) < b ∧
    ∀ z ∈ closure halfDisc, z ≠ Complex.I → z ≠ -Complex.I →
      (‖z - Complex.I‖ < r ∨ ‖z + Complex.I‖ < r) → ‖H z‖ ≤ C * ‖1 + z ^ 2‖ ^ b

/-- Any logarithmic power `(1 + |log t|)^p` (`p ≥ 0`) is absorbed by any positive power `t^δ` (`δ > 0`) on `(0, 2]`. -/
lemma rpow_mul_log_bdd {δ p : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 2 → t ^ δ * (1 + |Real.log t|) ^ p ≤ C := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · refine ⟨(2 : ℝ) ^ δ, Real.rpow_pos_of_pos (by norm_num) _, fun t ht ht2 => ?_⟩
    simpa using Real.rpow_le_rpow ht.le ht2 hδ.le
  · set α : ℝ := δ / p
    have hα : 0 < α := div_pos hδ hp_pos
    set M : ℝ := max ((2 : ℝ) ^ α * 2) (1 + α⁻¹)
    have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    refine ⟨M ^ p, Real.rpow_pos_of_pos hM _, fun t ht ht2 => ?_⟩
    have hbase : t ^ α * (1 + |Real.log t|) ≤ M := by
      rcases le_total 1 t with ht1 | ht1
      · have hlog : |Real.log t| ≤ 1 := by
          rw [abs_of_nonneg (Real.log_nonneg ht1)]
          have h1 : Real.log t ≤ Real.log 2 := Real.log_le_log ht ht2
          have h2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith only [this]
          linarith only [h1, h2]
        have htp : t ^ α ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow ht.le ht2 hα.le
        have h1 : t ^ α * (1 + |Real.log t|) ≤ (2 : ℝ) ^ α * 2 :=
          mul_le_mul htp (by linarith only [hlog]) (by positivity) (by positivity)
        exact h1.trans (le_max_left _ _)
      · have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
        have habs : |Real.log t| = Real.log t⁻¹ := by
          rw [abs_of_nonpos hlog_neg, Real.log_inv]
        have hpow_le : t ^ α ≤ 1 := Real.rpow_le_one ht.le ht1 hα.le
        have hlog_ub : Real.log t⁻¹ ≤ α⁻¹ * (t⁻¹) ^ α := by
          have hu : 0 < (t⁻¹) ^ α := Real.rpow_pos_of_pos (inv_pos.mpr ht) _
          have h1 := Real.log_le_sub_one_of_pos hu
          rw [Real.log_rpow (inv_pos.mpr ht)] at h1
          have h2 : α * Real.log t⁻¹ ≤ (t⁻¹) ^ α := by linarith only [h1]
          rw [← le_div_iff₀' hα] at h2
          simpa [div_eq_inv_mul] using h2
        have hprod : t ^ α * (t⁻¹) ^ α = 1 := by
          rw [← Real.mul_rpow ht.le (inv_pos.mpr ht).le, mul_inv_cancel₀ ht.ne', Real.one_rpow]
        have h1 : t ^ α * (1 + |Real.log t|) ≤ 1 + α⁻¹ := by
          rw [habs]
          calc t ^ α * (1 + Real.log t⁻¹)
              ≤ t ^ α * (1 + α⁻¹ * (t⁻¹) ^ α) :=
                mul_le_mul_of_nonneg_left (by linarith only [hlog_ub]) (Real.rpow_nonneg ht.le _)
            _ = t ^ α + α⁻¹ * (t ^ α * (t⁻¹) ^ α) := by ring
            _ = t ^ α + α⁻¹ := by rw [hprod, mul_one]
            _ ≤ 1 + α⁻¹ := by linarith only [hpow_le]
        exact h1.trans (le_max_right _ _)
    have hrewrite : t ^ δ * (1 + |Real.log t|) ^ p = (t ^ α * (1 + |Real.log t|)) ^ p := by
      rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (by positivity), ← Real.rpow_mul ht.le]
      congr 2; dsimp only [α]; field_simp
    rw [hrewrite]
    exact Real.rpow_le_rpow (by positivity) hbase hp_pos.le

/-- Second-order jet of a quotient `H / G` at `0`. -/
lemma jet_div {H G : ℂ → ℂ} {h1 g1 : ℝ}
    (hH : ∃ C r : ℝ, 0 < r ∧ ∀ z ∈ closure halfDisc, ‖z‖ < r → ‖H z - 1 - h1 * z‖ ≤ C * ‖z‖ ^ 2)
    (hG : ∃ C r : ℝ, 0 < r ∧ ∀ z ∈ closure halfDisc, ‖z‖ < r → ‖G z - 1 - g1 * z‖ ≤ C * ‖z‖ ^ 2) :
    ∃ C r : ℝ, 0 < r ∧ ∀ z ∈ closure halfDisc, ‖z‖ < r →
      ‖H z / G z - 1 - ((h1 - g1 : ℝ) : ℂ) * z‖ ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨CH, rH, hrH, hHj⟩ := hH
  obtain ⟨CG, rG, hrG, hGj⟩ := hG
  set r0 : ℝ := min (min rH rG) (min 1 (1 / (4 * (|g1| + |CG| + 1))))
  have hr0 : 0 < r0 := lt_min (lt_min hrH hrG) (lt_min one_pos (by positivity))
  refine ⟨2 * (|CH| + |CG| + |h1 - g1| * |g1| + |h1 - g1| * |CG|), r0, hr0, fun z hz hzr => ?_⟩
  have hzH : ‖z‖ < rH := hzr.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hzG : ‖z‖ < rG := hzr.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hz1 : ‖z‖ < 1 := hzr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzD : ‖z‖ < 1 / (4 * (|g1| + |CG| + 1)) :=
    hzr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set eH : ℂ := H z - 1 - (h1 : ℂ) * z
  set eG : ℂ := G z - 1 - (g1 : ℂ) * z
  have heH : ‖eH‖ ≤ |CH| * ‖z‖ ^ 2 :=
    (hHj z hz hzH).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have heG : ‖eG‖ ≤ |CG| * ‖z‖ ^ 2 :=
    (hGj z hz hzG).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have hGsub : ‖G z - 1‖ ≤ 1 / 4 := by
    have hsplit : G z - 1 = (g1 : ℂ) * z + eG := by dsimp only [eG]; ring
    rw [hsplit]
    have h1 : ‖(g1 : ℂ) * z + eG‖ ≤ |g1| * ‖z‖ + |CG| * ‖z‖ ^ 2 := by
      calc ‖(g1 : ℂ) * z + eG‖ ≤ ‖(g1 : ℂ) * z‖ + ‖eG‖ := norm_add_le _ _
        _ = |g1| * ‖z‖ + ‖eG‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |g1| * ‖z‖ + |CG| * ‖z‖ ^ 2 := by linarith only [heG]
    have hsq : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith only [hz1, norm_nonneg z]
    have h2 : |g1| * ‖z‖ + |CG| * ‖z‖ ^ 2 ≤ (|g1| + |CG| + 1) * ‖z‖ := by
      nlinarith only [hsq, abs_nonneg CG, norm_nonneg z]
    have h3 : (|g1| + |CG| + 1) * ‖z‖ < 1 / 4 := by
      have hpos : 0 < |g1| + |CG| + 1 := by positivity
      calc (|g1| + |CG| + 1) * ‖z‖ < (|g1| + |CG| + 1) * (1 / (4 * (|g1| + |CG| + 1))) :=
            mul_lt_mul_of_pos_left hzD hpos
        _ = 1 / 4 := by field_simp
    linarith only [h1, h2, h3]
  have hGnorm : 1 / 2 ≤ ‖G z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (G z)
    rw [norm_one, norm_sub_rev] at this
    linarith only [this, hGsub]
  have hGne : G z ≠ 0 := norm_pos_iff.mp (by linarith only [hGnorm])
  have hid : H z / G z - 1 - ((h1 - g1 : ℝ) : ℂ) * z =
      (eH - eG - (((h1 - g1) * g1 : ℝ) : ℂ) * z ^ 2 - ((h1 - g1 : ℝ) : ℂ) * z * eG) / G z := by
    dsimp only [eH, eG]
    push_cast
    field_simp [hGne]
    ring
  rw [hid, norm_div]
  have hnum : ‖eH - eG - (((h1 - g1) * g1 : ℝ) : ℂ) * z ^ 2 - ((h1 - g1 : ℝ) : ℂ) * z * eG‖ ≤
      (|CH| + |CG| + |h1 - g1| * |g1| + |h1 - g1| * |CG|) * ‖z‖ ^ 2 := by
    have htri : ‖eH - eG - (((h1 - g1) * g1 : ℝ) : ℂ) * z ^ 2 - ((h1 - g1 : ℝ) : ℂ) * z * eG‖ ≤
        ‖eH‖ + ‖eG‖ + ‖(((h1 - g1) * g1 : ℝ) : ℂ) * z ^ 2‖ + ‖((h1 - g1 : ℝ) : ℂ) * z * eG‖ := by
      calc ‖eH - eG - (((h1 - g1) * g1 : ℝ) : ℂ) * z ^ 2 - ((h1 - g1 : ℝ) : ℂ) * z * eG‖
          ≤ ‖eH - eG - (((h1 - g1) * g1 : ℝ) : ℂ) * z ^ 2‖ + ‖((h1 - g1 : ℝ) : ℂ) * z * eG‖ :=
            norm_sub_le _ _
        _ ≤ ‖eH - eG‖ + ‖(((h1 - g1) * g1 : ℝ) : ℂ) * z ^ 2‖ + ‖((h1 - g1 : ℝ) : ℂ) * z * eG‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖eH‖ + ‖eG‖ + ‖(((h1 - g1) * g1 : ℝ) : ℂ) * z ^ 2‖ + ‖((h1 - g1 : ℝ) : ℂ) * z * eG‖ := by
            gcongr; exact norm_sub_le _ _
    have ht3 : ‖(((h1 - g1) * g1 : ℝ) : ℂ) * z ^ 2‖ = |h1 - g1| * |g1| * ‖z‖ ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have ht4 : ‖((h1 - g1 : ℝ) : ℂ) * z * eG‖ ≤ |h1 - g1| * |CG| * ‖z‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |h1 - g1| * ‖z‖ * ‖eG‖ ≤ |h1 - g1| * 1 * (|CG| * ‖z‖ ^ 2) := by gcongr
        _ = |h1 - g1| * |CG| * ‖z‖ ^ 2 := by ring
    linarith only [htri, heH, heG, ht3, ht4]
  calc ‖eH - eG - (((h1 - g1) * g1 : ℝ) : ℂ) * z ^ 2 - ((h1 - g1 : ℝ) : ℂ) * z * eG‖ / ‖G z‖
      ≤ ((|CH| + |CG| + |h1 - g1| * |g1| + |h1 - g1| * |CG|) * ‖z‖ ^ 2) / (1 / 2) := by
        exact div_le_div₀ (by positivity) hnum (by norm_num) hGnorm
    _ = 2 * (|CH| + |CG| + |h1 - g1| * |g1| + |h1 - g1| * |CG|) * ‖z‖ ^ 2 := by ring

lemma HConj.congr {H₁ H₂ : ℂ → ℂ} {h1 : ℝ}
    (heq : ∀ z ∈ closure halfDisc \ singPts, H₁ z = H₂ z) (h : HConj H₁ h1) :
    HConj H₂ h1 := by
  have hhd : ∀ z ∈ halfDisc, H₁ z = H₂ z := fun z hz =>
    heq z ⟨subset_closure hz, not_mem_singPts_of_halfDisc hz⟩
  refine ⟨h.diff.congr (fun z hz => (hhd z hz).symm),
    h.cont.congr (fun z hz => (heq z hz).symm),
    fun z hz => by rw [← hhd z hz, ← hhd _ (halfDisc_conj hz)]; exact h.conj z hz, ?_, ?_, ?_⟩
  · obtain ⟨C, r, hr, hj⟩ := h.jet
    refine ⟨C, min r 1, lt_min hr one_pos, fun z hz hzr => ?_⟩
    have hz1 : ‖z‖ < 1 := hzr.trans_le (min_le_right _ _)
    have hns : z ∉ singPts := by
      simp only [singPts, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl) <;> simp at hz1
    rw [← heq z ⟨hz, hns⟩]
    exact hj z hz (hzr.trans_le (min_le_left _ _))
  · obtain ⟨C, r, hr, h1'⟩ := h.near_one
    refine ⟨C, min r 1, lt_min hr one_pos, fun z hz hz1 hzr => ?_⟩
    have hzr1 : ‖z - 1‖ < 1 := hzr.trans_le (min_le_right _ _)
    have hns : z ∉ singPts := by
      simp only [singPts, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl)
      · have := Complex.abs_im_le_norm (Complex.I - 1); simp at this; linarith only [this, hzr1]
      · have := Complex.abs_im_le_norm (-Complex.I - 1); simp at this; linarith only [this, hzr1]
      · exact hz1 rfl
    rw [← heq z ⟨hz, hns⟩]
    exact h1' z hz hz1 (hzr.trans_le (min_le_left _ _))
  · obtain ⟨C, r, b, hr, hb, hI'⟩ := h.near_I
    refine ⟨C, min r 1, b, lt_min hr one_pos, hb, fun z hz hzI hzI' hzr => ?_⟩
    have hzr1 : ‖z - Complex.I‖ < 1 ∨ ‖z + Complex.I‖ < 1 :=
      hzr.imp (fun h => h.trans_le (min_le_right _ _)) (fun h => h.trans_le (min_le_right _ _))
    have hns : z ∉ singPts := by
      simp only [singPts, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl)
      · exact hzI rfl
      · exact hzI' rfl
      · rcases hzr1 with h | h
        · have := Complex.abs_im_le_norm ((1 : ℂ) - Complex.I); simp at this; linarith only [this, h]
        · have := Complex.abs_im_le_norm ((1 : ℂ) + Complex.I); simp at this; linarith only [this, h]
    rw [← heq z ⟨hz, hns⟩]
    exact hI' z hz hzI hzI'
      (hzr.imp (fun h => h.trans_le (min_le_left _ _)) (fun h => h.trans_le (min_le_left _ _)))

/-- **`ctu:common-functional` (1), forward direction**: for `F ∈ H_adm(Ω)` with `F'(0) = c₁`,
the conjugated function `H = G_outer^{(w, A)} · F` lies in the `(w, A)`-independent class `HConj`
with `h₁ = c₁ + g₁(w, A)`. -/
theorem HAdm.mul_goutWA (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A)
    {F : ℂ → ℂ} {c1 : ℝ} (hF : HAdm F c1) :
    HConj (fun z => GoutWA w A z * F z) (c1 + g1OutWA w hw hA) := by
  have hG := goutWA_outerDatum_g1OutWA w hw hA
  refine ⟨hG.diff.mul hF.diff, hG.cont.mul hF.cont,
    fun z hz => by simp only [hG.conj z hz, hF.conj z hz, map_mul], ?_, ?_, ?_⟩
  · obtain ⟨C, r, hr, hj⟩ := jet_mul hF.jet hG.jet
    refine ⟨C, r, hr, fun z hz hzr => ?_⟩
    simpa [mul_comm] using hj z hz hzr
  · obtain ⟨CF, rF, hrF, hF1⟩ := hF.near_one
    obtain ⟨CG, cG, rG, _, hrG, hG1⟩ := hG.near_one
    refine ⟨|CG| * |CF|, min rF rG, lt_min hrF hrG, fun z hz hz1 hzr => ?_⟩
    have hs : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
    rw [norm_mul, mul_comm]
    exact prod_bound_at_one hs (hF1 z hz hz1 (hzr.trans_le (min_le_left _ _)))
      (hG1 z hz hz1 (hzr.trans_le (min_le_right _ _))).2 (norm_nonneg _)
  · obtain ⟨CF, rF, a, hrF, ha, hFI⟩ := hF.near_I
    obtain ⟨CG, cG, rG, hcG, hrG, hGI⟩ := goutWA_near_I_two_sided w hw hA
    set δ : ℝ := (a - 1 / 2) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith only [ha]
    set b : ℝ := a - 1 - δ
    have hb : -(1 / 2 : ℝ) < b := by dsimp only [b, δ]; linarith only [ha]
    have hw_nn : 0 ≤ (w : ℝ) - 1 / 2 := by
      have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      linarith only [hw1]
    obtain ⟨CL, hCL, hlog⟩ := rpow_mul_log_bdd hδ hw_nn
    refine ⟨|CG| * |CF| * CL, min rF rG, b, lt_min hrF hrG, hb, fun z hz hzI hzI' hzr => ?_⟩
    have hNpos : 0 < ‖1 + z ^ 2‖ := norm_pos_iff.mpr (one_add_sq_ne_zero hzI hzI')
    have hN2 : ‖1 + z ^ 2‖ ≤ 2 := norm_one_add_sq_le_two hz
    have h1 := hFI z hz hzI hzI'
      (hzr.imp (fun h => h.trans_le (min_le_left _ _)) (fun h => h.trans_le (min_le_left _ _)))
    have h2 := (hGI z hz hzI hzI'
      (hzr.imp (fun h => h.trans_le (min_le_right _ _)) (fun h => h.trans_le (min_le_right _ _)))).2
    have h1' : ‖F z‖ ≤ |CF| * ‖1 + z ^ 2‖ ^ a :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hNpos.le _))
    have h2' : ‖GoutWA w A z‖ ≤ |CG| * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ ((w : ℝ) - 1 / 2) :=
      h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.mpr hNpos.le))
        (Real.rpow_nonneg (by positivity) _))
    have hpow_eq : ‖1 + z ^ 2‖⁻¹ * ‖1 + z ^ 2‖ ^ a = ‖1 + z ^ 2‖ ^ δ * ‖1 + z ^ 2‖ ^ b := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1; dsimp only [b]; ring
    rw [norm_mul]
    calc ‖GoutWA w A z‖ * ‖F z‖
        ≤ (|CG| * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ ((w : ℝ) - 1 / 2)) *
            (|CF| * ‖1 + z ^ 2‖ ^ a) :=
          mul_le_mul h2' h1' (norm_nonneg _) (by positivity)
      _ = |CG| * |CF| * ((‖1 + z ^ 2‖⁻¹ * ‖1 + z ^ 2‖ ^ a) *
            (1 + |Real.log ‖1 + z ^ 2‖|) ^ ((w : ℝ) - 1 / 2)) := by ring
      _ = |CG| * |CF| * ((‖1 + z ^ 2‖ ^ δ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ ((w : ℝ) - 1 / 2)) *
            ‖1 + z ^ 2‖ ^ b) := by rw [hpow_eq]; ring
      _ ≤ |CG| * |CF| * (CL * ‖1 + z ^ 2‖ ^ b) := by
          gcongr; exact hlog ‖1 + z ^ 2‖ hNpos hN2
      _ = |CG| * |CF| * CL * ‖1 + z ^ 2‖ ^ b := by ring

/-- **`ctu:common-functional` (1), converse direction**: for any `H ∈ HConj H h₁`,
`F = H / G_outer^{(w, A)}` lies in `H_adm(Ω)` with `F'(0) = h₁ - g₁(w, A)`. -/
theorem HConj.div_goutWA (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A)
    {H : ℂ → ℂ} {h1 : ℝ} (hH : HConj H h1) :
    HAdm (fun z => H z / GoutWA w A z) (h1 - g1OutWA w hw hA) := by
  have hG := goutWA_outerDatum_g1OutWA w hw hA
  refine ⟨hH.diff.div hG.diff (fun z hz => hG.ne_zero z ⟨subset_closure hz, not_mem_singPts_of_halfDisc hz⟩),
    hH.cont.div hG.cont hG.ne_zero,
    fun z hz => by simp only [hH.conj z hz, hG.conj z hz, map_div₀],
    jet_div hH.jet hG.jet, ?_, ?_⟩
  · obtain ⟨CH, rH, hrH, hH1⟩ := hH.near_one
    obtain ⟨CG, cG, rG, hcG, hrG, hG1⟩ := hG.near_one
    refine ⟨|CH| / cG, min rH rG, lt_min hrH hrG, fun z hz hz1 hzr => ?_⟩
    have hs : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
    have hHle : ‖H z‖ ≤ |CH| := (hH1 z hz hz1 (hzr.trans_le (min_le_left _ _))).trans (le_abs_self _)
    have hGge : cG * ‖z - 1‖ ^ (1 / 2 : ℝ) ≤ ‖GoutWA w A z‖ :=
      (hG1 z hz hz1 (hzr.trans_le (min_le_right _ _))).1
    have hGpos : 0 < ‖GoutWA w A z‖ := lt_of_lt_of_le (by positivity) hGge
    rw [norm_div, div_mul_eq_mul_div, div_le_div_iff₀ hGpos hcG]
    calc ‖H z‖ * ‖z - 1‖ ^ (1 / 2 : ℝ) * cG
        = ‖H z‖ * (cG * ‖z - 1‖ ^ (1 / 2 : ℝ)) := by ring
      _ ≤ |CH| * ‖GoutWA w A z‖ :=
          mul_le_mul hHle hGge (by positivity) (abs_nonneg _)
  · obtain ⟨CH, rH, b, hrH, hb, hHI⟩ := hH.near_I
    obtain ⟨CG, cG, rG, hcG, hrG, hGI⟩ := goutWA_near_I_two_sided w hw hA
    have hw_nn : 0 ≤ (w : ℝ) - 1 / 2 := by
      have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      linarith only [hw1]
    refine ⟨|CH| / cG, min rH rG, b + 1, lt_min hrH hrG, by linarith only [hb],
      fun z hz hzI hzI' hzr => ?_⟩
    have hNpos : 0 < ‖1 + z ^ 2‖ := norm_pos_iff.mpr (one_add_sq_ne_zero hzI hzI')
    have hHle : ‖H z‖ ≤ |CH| * ‖1 + z ^ 2‖ ^ b :=
      (hHI z hz hzI hzI'
        (hzr.imp (fun h => h.trans_le (min_le_left _ _)) (fun h => h.trans_le (min_le_left _ _)))).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hNpos.le _))
    have hGge_raw := (hGI z hz hzI hzI'
      (hzr.imp (fun h => h.trans_le (min_le_right _ _)) (fun h => h.trans_le (min_le_right _ _)))).1
    have hlog_ge_one : 1 ≤ (1 + |Real.log ‖1 + z ^ 2‖|) ^ ((w : ℝ) - 1 / 2) :=
      Real.one_le_rpow (by linarith only [abs_nonneg (Real.log ‖1 + z ^ 2‖)]) hw_nn
    have hGge : cG * ‖1 + z ^ 2‖⁻¹ ≤ ‖GoutWA w A z‖ := by
      calc cG * ‖1 + z ^ 2‖⁻¹ = cG * ‖1 + z ^ 2‖⁻¹ * 1 := (mul_one _).symm
        _ ≤ cG * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ ((w : ℝ) - 1 / 2) :=
            mul_le_mul_of_nonneg_left hlog_ge_one (by positivity)
        _ ≤ ‖GoutWA w A z‖ := hGge_raw
    have hGpos : 0 < ‖GoutWA w A z‖ := lt_of_lt_of_le (by positivity) hGge
    rw [norm_div]
    calc ‖H z‖ / ‖GoutWA w A z‖
        ≤ (|CH| * ‖1 + z ^ 2‖ ^ b) / (cG * ‖1 + z ^ 2‖⁻¹) :=
          div_le_div₀ (by positivity) hHle (by positivity) hGge
      _ = (|CH| / cG) * (‖1 + z ^ 2‖ ^ b * ‖1 + z ^ 2‖) := by field_simp
      _ = (|CH| / cG) * ‖1 + z ^ 2‖ ^ (b + 1) := by
          rw [Real.rpow_add hNpos, Real.rpow_one]

/-- **`ctu:common-functional` (1), class equivalence**: for every `w ≥ 1` and `JetAmplitude A`,
`H` lies in the `(w, A)`-independent class `HConj · h₁` if and only if `H = G_outer^{(w, A)} · F`
on `closure Ω ∖ {±i, 1}` for some `F ∈ H_adm(Ω)` with `F'(0) = h₁ - g₁(w, A)`. -/
theorem ctu_common_class_iff (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A)
    {H : ℂ → ℂ} {h1 : ℝ} :
    HConj H h1 ↔ ∃ F : ℂ → ℂ, HAdm F (h1 - g1OutWA w hw hA) ∧
      ∀ z ∈ closure halfDisc \ singPts, H z = GoutWA w A z * F z := by
  constructor
  · intro hH
    refine ⟨fun z => H z / GoutWA w A z, hH.div_goutWA w hw hA, fun z hz => ?_⟩
    exact (mul_div_cancel₀ _ (goutWA_ne_zero w hz)).symm
  · rintro ⟨F, hF, hEq⟩
    have hH := HAdm.mul_goutWA w hw hA hF
    rw [sub_add_cancel] at hH
    exact hH.congr (fun z hz => (hEq z hz).symm)

/-- **`ctu:common-functional` (1), class independence across all `(w, A)`**:
the set of admissible conjugated functions `H = G_outer^{(w, A)} · F` (`F ∈ H_adm(Ω)`) is identical
for all `(w, A)` with `w ≥ 1` and `JetAmplitude A`. -/
theorem ctu_common_class_eq (w₁ w₂ : ℕ) (hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂)
    {A₁ A₂ : ℝ → ℝ} (hA₁ : JetAmplitude A₁) (hA₂ : JetAmplitude A₂) :
    {H : ℂ → ℂ | ∃ F : ℂ → ℂ, ∃ c1 : ℝ, HAdm F c1 ∧
        ∀ z ∈ closure halfDisc \ singPts, H z = GoutWA w₁ A₁ z * F z} =
    {H : ℂ → ℂ | ∃ F : ℂ → ℂ, ∃ c1 : ℝ, HAdm F c1 ∧
        ∀ z ∈ closure halfDisc \ singPts, H z = GoutWA w₂ A₂ z * F z} := by
  ext H
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨F, c1, hF, hEq⟩
    have hH : HConj H (c1 + g1OutWA w₁ hw₁ hA₁) :=
      (HAdm.mul_goutWA w₁ hw₁ hA₁ hF).congr (fun z hz => (hEq z hz).symm)
    obtain ⟨F₂, hF₂, hEq₂⟩ := (ctu_common_class_iff w₂ hw₂ hA₂).mp hH
    exact ⟨F₂, _, hF₂, hEq₂⟩
  · rintro ⟨F, c1, hF, hEq⟩
    have hH : HConj H (c1 + g1OutWA w₂ hw₂ hA₂) :=
      (HAdm.mul_goutWA w₂ hw₂ hA₂ hF).congr (fun z hz => (hEq z hz).symm)
    obtain ⟨F₁, hF₁, hEq₁⟩ := (ctu_common_class_iff w₁ hw₁ hA₁).mp hH
    exact ⟨F₁, _, hF₁, hEq₁⟩

/-! ### 4. Complete statement of `ctu:common-functional` (Lemma ctu.2a) -/

/-- Phase-defect + modulus-defect split of `defectNum`:
`max(|H(iy)|, |B_H(y)|) - Re B_H(y) = (|B_H(y)| - Re B_H(y)) + max(|H(iy)| - |B_H(y)|, 0)`. -/
lemma defectNum_split (H : ℂ → ℂ) (y : ℝ) :
    defectNum H y =
      (‖edgeSum H y‖ - (edgeSum H y).re) + max (‖H (Complex.I * (y : ℂ))‖ - ‖edgeSum H y‖) 0 ∧
      0 ≤ ‖edgeSum H y‖ - (edgeSum H y).re ∧
      0 ≤ max (‖H (Complex.I * (y : ℂ))‖ - ‖edgeSum H y‖) 0 := by
  unfold defectNum
  refine ⟨?_, sub_nonneg.mpr (Complex.re_le_norm _), le_max_right _ _⟩
  rcases le_total ‖H (Complex.I * (y : ℂ))‖ ‖edgeSum H y‖ with h | h
  · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring

/-- **`ctu:common-functional` (Lemma ctu.2a of `constant_term_universality.tex`)**, complete statement
for `w ≥ 1` and `JetAmplitude A`:
* (1) Defect identity (`ctu:common-defect`), phase + modulus split, and class independence
      (`H = G · F` ranges over the `(w, A)`-independent class `HConj`);
* (2) Exact minimum `α_tip g₁(w, A)`, attained at `F_* = (1 + z²)/G` (with `H_* = 1 + z²`,
      detuning ratio `q(y) = 4y²/(1+y²)²`), and exact equality criterion;
* (3) Full regularisation clause (`ctu_common_regularisation`). -/
theorem ctu_common_functional (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    -- (1) Defect identity, phase + modulus split, and `(w, A)`-independent conjugated class
    (∀ {F : ℂ → ℂ} {c1 : ℝ}, HAdm F c1 →
      0 ≤ combJ (WslitWA w A) (KedgeW w) F - alphaTip * g1OutWA w hw hA ∧
      combJ (WslitWA w A) (KedgeW w) F = alphaTip * g1OutWA w hw hA +
        alphaC * ∫ y in Ioo (0 : ℝ) 1, defectInt (fun z => F z * GoutWA w A z) y) ∧
    (∀ (H : ℂ → ℂ) (y : ℝ),
      defectNum H y =
        (‖edgeSum H y‖ - (edgeSum H y).re) + max (‖H (Complex.I * (y : ℂ))‖ - ‖edgeSum H y‖) 0 ∧
      0 ≤ ‖edgeSum H y‖ - (edgeSum H y).re ∧
      0 ≤ max (‖H (Complex.I * (y : ℂ))‖ - ‖edgeSum H y‖) 0) ∧
    (∀ (H : ℂ → ℂ) (h1 : ℝ),
      HConj H h1 ↔ ∃ F : ℂ → ℂ, HAdm F (h1 - g1OutWA w hw hA) ∧
        ∀ z ∈ closure halfDisc \ singPts, H z = GoutWA w A z * F z) ∧
    -- (2) Minimum, attainment at `F_* = (1 + z²)/G`, detuning ratio, and equality criterion
    (IsLeast {x : ℝ | ∃ (F : ℂ → ℂ) (c1 : ℝ), HAdm F c1 ∧ combJ (WslitWA w A) (KedgeW w) F = x}
        (alphaTip * g1OutWA w hw hA) ∧
      HAdm (fStar (GoutWA w A)) (-g1OutWA w hw hA) ∧
      combJ (WslitWA w A) (KedgeW w) (fStar (GoutWA w A)) = alphaTip * g1OutWA w hw hA ∧
      (∀ y ∈ Ioo (0 : ℝ) 1,
        ‖fStar (GoutWA w A) (Complex.I * (y : ℂ)) +
            KedgeW w y * fStar (GoutWA w A) (starRingEnd ℂ (wPt y))‖ =
          (1 + 4 * y ^ 2 / (1 + y ^ 2) ^ 2) * ‖fStar (GoutWA w A) (Complex.I * (y : ℂ))‖) ∧
      (∀ {F : ℂ → ℂ} {c1 : ℝ}, HAdm F c1 →
        (combJ (WslitWA w A) (KedgeW w) F = alphaTip * g1OutWA w hw hA ↔
          ∀ y ∈ Ioo (0 : ℝ) 1,
            (edgeSum (fun z => F z * GoutWA w A z) y).im = 0 ∧
            0 ≤ (edgeSum (fun z => F z * GoutWA w A z) y).re ∧
            ‖F (Complex.I * (y : ℂ)) * GoutWA w A (Complex.I * (y : ℂ))‖ ≤
              (edgeSum (fun z => F z * GoutWA w A z) y).re))) ∧
    -- (3) Regularisation (`ctu_common_regularisation`)
    (∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      (HAdm (fun z => mEps ε z * fStar (GoutWA w A) z) (-g1OutWA w hw hA - ε / 2) ∧
        alphaTip * g1OutWA w hw hA ≤
          combJ (WslitWA w A) (KedgeW w) (fun z => mEps ε z * fStar (GoutWA w A) z) ∧
        combJ (WslitWA w A) (KedgeW w) (fun z => mEps ε z * fStar (GoutWA w A) z) ≤
          alphaTip * g1OutWA w hw hA + 25 * alphaC * ε ^ 2) ∧
      (∃ (Fe : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ Fe (ball (1 : ℂ) ρ) ∧
        (∀ z ∈ ball (1 : ℂ) ρ, Fe z ≠ 0) ∧
        ∀ z ∈ closure halfDisc \ singPts, ‖z - 1‖ < ρ → mEps ε z * fStar (GoutWA w A) z = Fe z) ∧
      ∀ y : ℝ, y ∈ Ioo (0 : ℝ) 1 →
        ‖mEps ε (Complex.I * (y : ℂ)) * fStar (GoutWA w A) (Complex.I * (y : ℂ)) +
            KedgeW w y * (mEps ε (starRingEnd ℂ (wPt y)) * fStar (GoutWA w A) (starRingEnd ℂ (wPt y)))‖ =
          detEps ε y * ‖mEps ε (Complex.I * (y : ℂ)) * fStar (GoutWA w A) (Complex.I * (y : ℂ))‖ ∧
        1 < detEps ε y ∧ detEps ε y ≤ 1 + √2 ∧ 1 + √2 < Real.cosh (π / 2) ∧
        detEps ε y ≤ 1 + rEps ε y ∧ rEps ε y / 12 ≤ detEps ε y - 1 ∧
        (1 / 2 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)) ≤ rEps ε y ∧
          rEps ε y ≤ 8 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ))) ∧
        (1 / 24 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)) ≤ detEps ε y - 1 ∧
          detEps ε y - 1 ≤ 8 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)))) :=
  ⟨fun hF => comb_defect_WA w hw hA hF,
    defectNum_split,
    fun _ _ => ctu_common_class_iff w hw hA,
    ⟨comb_minimum_WA w hw hA,
      fStar_hAdm (goutWA_outerDatum_g1OutWA w hw hA),
      comb_attained (goutWA_outerDatum_g1OutWA w hw hA),
      fun _ hy => fStar_detuning_WA w hw hA hy,
      fun hF => comb_equality_iff_WA w hw hA hF⟩,
    fun hε0 hε1 => ctu_common_regularisation w hw hA hε0 hε1⟩

end FormalResearch.ModularBootstrap.Mixtures

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.goutWA_near_I_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.goutWA_near_I_two_sided

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.goutWA_near_I_log_O1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.goutWA_near_I_log_O1

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ctu_common_class_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.ctu_common_class_iff

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ctu_common_class_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.ctu_common_class_eq

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ctu_common_functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.ctu_common_functional
