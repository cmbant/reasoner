module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10Disc
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Main
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartD2
public import FormalResearch.ModularBootstrap.Upper.Ramped.LangerKernelAux
public import FormalResearch.ModularBootstrap.Upper.Ramped.LangerTauSpec

/-!
# FIVE-U `E10`: `TipWindowBoundOf D` is proved, so `e10_discOf D` holds unconditionally (`ctu:tip-kernel` (2))

Parametrised over `D : OuterTipDatum` (`psiDeltaOf_zero_uniform`, `psiDeltaOf_d2`, `tipWindowBoundOf`,
`e10_disc'Of`), with the Virasoro declarations (`psiDelta_zero_uniform`, `tipWindowBound`, `e10_disc'`)
re-derived by instantiating at `virasoroOuterTipDatum`.

Class: proved (no hypothesis added).
-/

@[expose] public section

open Set Metric Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE10Disc

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Upper.Ramped

lemma kTip_le_five_thirds : kTip ≤ 5 / 3 := by
  have h2 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hπ : (1 : ℝ) ≤ Real.sqrt Real.pi := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
    rwa [Real.sqrt_one] at this
  unfold kTip
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- `|Ψ_δ^{(D)}(0)| ≤ C_0` uniformly in `δ ∈ (0, 1/4)` for any `D : OuterTipDatum`. -/
lemma psiDeltaOf_zero_uniform (D : OuterTipDatum) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → |UpperE0.psiDeltaOf D δ 0| ≤ C0 := by
  obtain ⟨-, τe, Ce, hτe, hCe, hE⟩ := UpperE0.e0Of D
  refine ⟨Ce, hCe, fun δ hδ0 hδ1 => ?_⟩
  obtain ⟨⟨Ψc, -, hreal, hbd, -⟩, -⟩ := hE δ hδ0 hδ1
  have h0 : Ψc 0 = (UpperE0.psiDeltaOf D δ 0 : ℂ) := by simpa using hreal 0 (by simpa using hτe)
  have h1 := hbd 0 (by rw [mem_ball_zero_iff, norm_zero]; exact hτe)
  rw [h0, Complex.norm_real, Real.norm_eq_abs] at h1
  exact h1

/-- `|Ψ_δ(0)| ≤ C_0` uniformly in `δ ∈ (0, 1/4)`, Virasoro specialization. -/
lemma psiDelta_zero_uniform : ∃ C0 : ℝ, 0 < C0 ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → |psiDelta δ 0| ≤ C0 := by
  obtain ⟨C0, hC0, h⟩ := psiDeltaOf_zero_uniform virasoroOuterTipDatum
  refine ⟨C0, hC0, fun δ hδ0 hδ1 => ?_⟩
  have h0 : UpperE0.psiDeltaOf virasoroOuterTipDatum δ 0 = psiDelta δ 0 := by
    unfold UpperE0.psiDeltaOf psiDelta; simp only [lt_irrefl, ↓reduceIte]; rfl
  rw [← h0]
  exact h δ hδ0 hδ1

/-- Uniform `C²` bounds for `psiDeltaOf D` on `(-τ_0/4, ∞)` for any `D : OuterTipDatum`
(`UpperE7.psiDeltaOf_d2`, the general form of `UpperE7.psiDelta_d2`). -/
theorem psiDeltaOf_d2 (D : OuterTipDatum) :
    ∃ τ0 M : ℝ, 0 < τ0 ∧ 0 < M ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ τ : ℝ, -(τ0 / 4) < τ →
      DifferentiableAt ℝ (UpperE0.psiDeltaOf D δ) τ ∧
      DifferentiableAt ℝ (deriv (UpperE0.psiDeltaOf D δ)) τ ∧
      |deriv (UpperE0.psiDeltaOf D δ) τ| ≤ M ∧
      |deriv (deriv (UpperE0.psiDeltaOf D δ)) τ| ≤ M :=
  UpperE7.psiDeltaOf_d2 D

/-- **`TipWindowBoundOf D` holds for any `D : OuterTipDatum`** (`ctu:tip-kernel` (2)). -/
theorem tipWindowBoundOf (D : OuterTipDatum) : TipWindowBoundOf D := by
  obtain ⟨C0, hC0, hψ0⟩ := psiDeltaOf_zero_uniform D
  obtain ⟨τ0, M, hτ0, hM, hψ⟩ := psiDeltaOf_d2 D
  have hxs : 0 < xiStar := xiStar_pos
  obtain ⟨B, hB⟩ := langerTau_deriv_bound_compact3 (a := xiStar / 2) (b := xiStar + 2) (by linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB xiStar ⟨by linarith, by linarith⟩).1
  set ρ : ℝ := min (xiStar / 2) (τ0 / (4 * (B + 1))) with hρdef
  have hρ0 : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρ1 : ρ ≤ xiStar / 2 := min_le_left _ _
  have hρ2 : ρ ≤ τ0 / (4 * (B + 1)) := min_le_right _ _
  have hρB : B * ρ < τ0 / 4 := by
    have hpos : 0 < τ0 / (4 * (B + 1)) := by positivity
    calc B * ρ ≤ B * (τ0 / (4 * (B + 1))) := mul_le_mul_of_nonneg_left hρ2 hB0
      _ < (B + 1) * (τ0 / (4 * (B + 1))) := mul_lt_mul_of_pos_right (by linarith) hpos
      _ = τ0 / 4 := by field_simp
  have hτlip : ∀ x : ℝ, xiStar / 2 ≤ x → x ≤ xiStar + 2 → |langerTau x| ≤ B * |x - xiStar| := by
    intro x hx1 hx2
    have key := (convex_Icc (xiStar / 2) (xiStar + 2)).norm_image_sub_le_of_norm_deriv_le
      (f := langerTau) (C := B)
      (fun y hy => (hasDerivAt_langerTau_pos (by linarith [hy.1])).differentiableAt)
      (fun y hy => by rw [Real.norm_eq_abs]; exact (hB y hy).1)
      (show xiStar ∈ Icc (xiStar / 2) (xiStar + 2) from ⟨by linarith, by linarith⟩)
      (show x ∈ Icc (xiStar / 2) (xiStar + 2) from ⟨hx1, hx2⟩)
    rw [langerTau_xiStar, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at key
    exact key
  have hΨlip : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ τ : ℝ, -(τ0 / 4) < τ →
      |UpperE0.psiDeltaOf D δ τ| ≤ C0 + M * |τ| := by
    intro δ hδ0 hδ1 τ hτ
    have key := (convex_Ioi (-(τ0 / 4))).norm_image_sub_le_of_norm_deriv_le
      (f := UpperE0.psiDeltaOf D δ) (C := M)
      (fun y hy => (hψ δ hδ0 hδ1 y (Set.mem_Ioi.mp hy)).1)
      (fun y hy => by rw [Real.norm_eq_abs]; exact (hψ δ hδ0 hδ1 y (Set.mem_Ioi.mp hy)).2.2.1)
      (show (0 : ℝ) ∈ Ioi (-(τ0 / 4)) from Set.mem_Ioi.mpr (by linarith))
      (show τ ∈ Ioi (-(τ0 / 4)) from Set.mem_Ioi.mpr hτ)
    have h1 : |UpperE0.psiDeltaOf D δ τ - UpperE0.psiDeltaOf D δ 0| ≤ M * |τ| := by
      simpa [Real.norm_eq_abs, sub_zero] using key
    have h2 : |UpperE0.psiDeltaOf D δ τ| ≤
        |UpperE0.psiDeltaOf D δ τ - UpperE0.psiDeltaOf D δ 0| + |UpperE0.psiDeltaOf D δ 0| := by
      simpa using abs_add_le (UpperE0.psiDeltaOf D δ τ - UpperE0.psiDeltaOf D δ 0) (UpperE0.psiDeltaOf D δ 0)
    linarith [hψ0 δ hδ0 hδ1]
  refine ⟨B + 1, ρ, by linarith, hρ0, fun P0 hP0 => ?_⟩
  have hν0 : 0 < P0.ν0 := P0.ν0_pos
  have hν23 : 0 < P0.ν0 ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hν0 _
  have hν6 : P0.ν0 ≤ 1 / 6 := by linarith [kTip_le_five_thirds]
  obtain ⟨c1X, -, hX⟩ := UpperE1.xsplit_ltOf D P0 hP0 (r := 2) (by norm_num)
    (by have : (2 : ℝ) ^ 2 / 24 = 1 / 6 := by norm_num
        rw [this]; exact hν6)
  refine ⟨max (max 2 ((16 * P0.Kδ) ^ 2 + 1)) (max c1X (max (C0 / P0.ν0 ^ (2 / 3 : ℝ)) (M * B))),
    fun c hc x hx1 hx2 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨h2c, hKc⟩, hcX, hQc, hMBc⟩ := hc
  have hc1 : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  have hδ0 : 0 < delta P0 c := UpperE1.delta_pos P0 hc1
  have hδ1 : delta P0 c < 1 / 4 := UpperE1.delta_lt_quarter P0 hKc
  have hC0c : C0 ≤ c * P0.ν0 ^ (2 / 3 : ℝ) := (div_le_iff₀ hν23).mp hQc
  have hxsp : UpperE1.xsplitOf D P0 c < xiStar + 2 := hX c hcX
  have hxB : x ≤ xiStar + 2 := by linarith
  have hxL : xiStar / 2 ≤ x := by linarith
  have hτx : |langerTau x| ≤ B * |x - xiStar| := hτlip x hxL hxB
  have hτge : -(τ0 / 4) < langerTau x := by
    rcases le_or_gt x xiStar with h | h
    · have habs : |x - xiStar| ≤ ρ := by rw [abs_le]; constructor <;> linarith
      have hb : B * |x - xiStar| ≤ B * ρ := mul_le_mul_of_nonneg_left habs hB0
      have := abs_le.mp (le_trans hτx hb)
      linarith [this.1]
    · have := langerTau_pos_of_gt h
      linarith
  have hA0 : 0 ≤ |x - xiStar| := abs_nonneg _
  have h2 : |UpperE0.psiDeltaOf D (delta P0 c) (langerTau x)| ≤ C0 + M * (B * |x - xiStar|) :=
    (hΨlip _ hδ0 hδ1 _ hτge).trans (by linarith [mul_le_mul_of_nonneg_left hτx hM.le])
  have ht0 : 0 < c⁻¹ := inv_pos.mpr hc0
  have ht1 : c⁻¹ * C0 ≤ P0.ν0 ^ (2 / 3 : ℝ) := by
    rw [inv_mul_le_iff₀ hc0]; linarith
  have ht2 : c⁻¹ * (M * B) ≤ 1 := by
    rw [inv_mul_le_iff₀ hc0]; linarith
  have h3 : |UpperE1.tauHatOf D P0 c x| ≤
      |langerTau x| + c⁻¹ * |UpperE0.psiDeltaOf D (delta P0 c) (langerTau x)| := by
    unfold UpperE1.tauHatOf
    calc |langerTau x + c⁻¹ * UpperE0.psiDeltaOf D (delta P0 c) (langerTau x)|
        ≤ |langerTau x| + |c⁻¹ * UpperE0.psiDeltaOf D (delta P0 c) (langerTau x)| := abs_add_le _ _
      _ = |langerTau x| + c⁻¹ * |UpperE0.psiDeltaOf D (delta P0 c) (langerTau x)| := by
        rw [abs_mul, abs_of_pos ht0]
  have h4 : c⁻¹ * |UpperE0.psiDeltaOf D (delta P0 c) (langerTau x)| ≤
      c⁻¹ * (C0 + M * (B * |x - xiStar|)) :=
    mul_le_mul_of_nonneg_left h2 ht0.le
  have h5 : c⁻¹ * (C0 + M * (B * |x - xiStar|)) = c⁻¹ * C0 + (c⁻¹ * (M * B)) * |x - xiStar| := by ring
  have h6 : (c⁻¹ * (M * B)) * |x - xiStar| ≤ |x - xiStar| := by
    have := mul_le_mul_of_nonneg_right ht2 hA0
    linarith
  have h7 : 0 ≤ B * P0.ν0 ^ (2 / 3 : ℝ) := mul_nonneg hB0 hν23.le
  have h8 : (B + 1) * (P0.ν0 ^ (2 / 3 : ℝ) + |x - xiStar|)
      = B * P0.ν0 ^ (2 / 3 : ℝ) + B * |x - xiStar| + P0.ν0 ^ (2 / 3 : ℝ) + |x - xiStar| := by ring
  rw [h8]
  linarith [h3, h4, h5, h6, h7, ht1, hτx]

/-- **`E10` clause (1) over `D : OuterTipDatum`**, with the tip-window input discharged (`ctu:tip-kernel` (2)). -/
theorem e10_disc'Of (D : OuterTipDatum) (τ0 : ℝ) (hτ0 : 0 < τ0) :
    ∃ r0 νmax : ℝ, 0 < r0 ∧ 0 < νmax ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ νmax → ∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c →
      ∀ rs : ℝ, 0 < rs → rs ≤ r0 →
        |airyZero (Nsplit P0 c + 1)| < kappaComb * τ0 / (2 * lam c) ∧
        ∀ x : ℝ, xiStar - rs ≤ x → x ≤ UpperE1.xsplitOf D P0 c →
          |kappaComb * UpperE1.sigmaHatOf D P0 c x| < kappaComb * τ0 / (2 * lam c) :=
  e10_discOf D (tipWindowBoundOf D) τ0 hτ0

/-- **`TipWindowBound` holds** (Virasoro specialization, re-derived from `tipWindowBoundOf virasoroOuterTipDatum`). -/
theorem tipWindowBound : TipWindowBound := by
  obtain ⟨Cw, ρ, hCw, hρ, hT⟩ := tipWindowBoundOf virasoroOuterTipDatum
  obtain ⟨ρe, hρe, -, heq⟩ := virasoro_tauHatOf_eq_near
  refine ⟨Cw, min ρ ρe, hCw, lt_min hρ hρe, fun P0 hP0 => ?_⟩
  obtain ⟨c1, hc1⟩ := hT P0 hP0
  refine ⟨max c1 (max 1 (2 / P0.ν0 + 1)), fun c hc x hx1 hx2 => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hc)]
  have hcν : 2 / P0.ν0 ≤ c := by linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hc)]
  obtain ⟨hN1, -⟩ := UpperE1.nsplit_ge P0 hcν
  have hxsp : UpperE1.xsplitOf virasoroOuterTipDatum P0 c = xsplit P0 c :=
    UpperE1.xsplitOf_virasoro P0 c (UpperE1.chiSh_spec_half P0 hc0 (by linarith)).1.le
  have hxρe : xiStar - ρe ≤ x := by linarith [min_le_right ρ ρe]
  have hxρ : xiStar - ρ ≤ x := by linarith [min_le_left ρ ρe]
  rw [← (heq P0 c x hxρe).1]
  exact hc1 c hc1' x hxρ (hxsp ▸ hx2)

/-- **`E10` clause (1)**, Virasoro specialization with the tip-window input discharged. -/
theorem e10_disc' (τ0 : ℝ) (hτ0 : 0 < τ0) :
    ∃ r0 νmax : ℝ, 0 < r0 ∧ 0 < νmax ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ νmax → ∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c →
      ∀ rs : ℝ, 0 < rs → rs ≤ r0 →
        |airyZero (Nsplit P0 c + 1)| < kappaComb * τ0 / (2 * lam c) ∧
        ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P0 c →
          |kappaComb * sigmaHat P0 c x| < kappaComb * τ0 / (2 * lam c) :=
  e10_disc tipWindowBound τ0 hτ0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10Disc.tipWindowBoundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipWindowBoundOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10Disc.e10_disc'Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e10_disc'Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10Disc.tipWindowBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipWindowBound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10Disc.e10_disc'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e10_disc'

end FormalResearch.ModularBootstrap.FiveTerm.UpperE10Disc
