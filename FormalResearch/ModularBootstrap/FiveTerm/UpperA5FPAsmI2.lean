module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPGfinLoc
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2X
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPhiData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartX

/-! # A5 assembly: the `I2` integral to the finite-part integral on the chart

For a tip chart `G` (`τ(G t) = t`, `t > -ε`), `x(w) = G(s w)`, `Φ = phiOf F G s` and `v(w) = w + e(w)` with `V(x(w)) = v(w)` on `[-1/2, W]`:
`∫_{lo}^{hi} F gfin(V) = ∫_{-1/2}^W Φ gfin(v)` (`i2_x_eq_w`) and this differs from `∫_0^W Φ (k w^{-1/2})` by the `gfin_shift_loc` budget with
`P₀ = F₀ s/m`, `P₁ = F₁ (s/m)² + F₀ s² M₂/m³`.  Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPAsmI2

open UpperA5FPGfin UpperA5HatAssembly UpperA5FPGfinLoc UpperA5FPI2X UpperA5FPPhiCalc UpperA5FPPhiData UpperA5FPChartX
  UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped

theorem phi_cd {F G : ℝ → ℝ} {s ε a : ℝ} (hs : 0 < s)
    (hG : ∀ t, -ε < t → 0 < G t ∧ langerTau (G t) = t ∧ 0 < deriv langerTau (G t) ∧
      HasDerivAt G (deriv langerTau (G t))⁻¹ t)
    (hsa : s * a ≤ ε) (hFc : ContDiffOn ℝ 1 F (Ioi 0)) : ContDiffOn ℝ 1 (phiOf F G s) (Ioi (-a)) := by
  refine (phiOf_contDiffOn (G := G) (ε := ε) (fun t ht => (hG t ht).1) (fun t ht => (hG t ht).2.2.2) hFc).mono ?_
  intro w hw
  have : -a < w := hw
  show -ε < s * w
  nlinarith only [this, hsa, hs]

theorem i2_reduce {F G V e : ℝ → ℝ} {s ε a lo hi W F0 F1 m M2 e0 d1 : ℝ}
    (hs : 0 < s) (hm : 0 < m)
    (hG : ∀ t, -ε < t → 0 < G t ∧ langerTau (G t) = t ∧ 0 < deriv langerTau (G t) ∧
      HasDerivAt G (deriv langerTau (G t))⁻¹ t)
    (ha : 1 / 2 < a) (hsa : s * a ≤ ε)
    (hFc : ContDiffOn ℝ 1 F (Ioi 0)) (he : ContDiff ℝ 2 e)
    (hW : 3 ≤ W) (he0 : 0 ≤ e0) (he0' : e0 ≤ 1 / 4) (hd1 : 0 ≤ d1) (hd1' : d1 ≤ 1 / 4)
    (heb : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, |e w| ≤ e0 ∧ |deriv e w| ≤ d1)
    (hV : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, V (G (s * w)) = w + e w)
    (hlo : lo ≤ G (s * (-(1 / 2)))) (hhi : G (s * W) = hi)
    (hzero : ∀ u ∈ Icc lo (G (s * (-(1 / 2)))), V u ≤ 0)
    (hτm : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, m ≤ deriv langerTau (G (s * w)))
    (hM2 : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, |deriv (deriv langerTau) (G (s * w))| ≤ M2)
    (hF0 : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, |F (G (s * w))| ≤ F0)
    (hF1 : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, |deriv F (G (s * w))| ≤ F1) :
    |(∫ u in lo..hi, F u * gfin (V u)) - ∫ w in (0 : ℝ)..W, phiOf F G s w * (kGfin * w ^ (-(1 / 2) : ℝ))| ≤
      kGfin * (3 * (2 * (F0 * (s / m)) * d1 + (F1 * (s / m) ^ 2 + F0 * (s ^ 2 * M2 / m ^ 3)) * e0) * √(W - 1) +
          2 * (F0 * (s / m)) * e0 / √(W - 1)) +
        4 * (F0 * (s / m)) * kGfin * e0 * W ^ (-(3 / 2) : ℝ) := by
  set P0 : ℝ := F0 * (s / m) with hP0
  set P1 : ℝ := F1 * (s / m) ^ 2 + F0 * (s ^ 2 * M2 / m ^ 3) with hP1
  set v : ℝ → ℝ := fun w => w + e w with hv
  have hwin : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, -ε < s * w := fun w hw => by
    have : -a < w := by linarith only [hw.1, ha]
    nlinarith only [this, hsa, hs]
  -- pointwise data
  have hpt : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, |phiOf F G s w| ≤ P0 ∧ |deriv (phiOf F G s) w| ≤ P1 := fun w hw => by
    obtain ⟨hpos, -, -, hGd⟩ := hG (s * w) (hwin w hw)
    have hF : HasDerivAt F (deriv F (G (s * w))) (G (s * w)) :=
      ((hFc.differentiableOn (by norm_num)) _ hpos).differentiableAt (isOpen_Ioi.mem_nhds hpos) |>.hasDerivAt
    exact phi_pointwise hs hm hGd hpos (hτm w hw) (hM2 w hw) hF (hF0 w hw) (hF1 w hw)
  have hΦcd : ContDiffOn ℝ 1 (phiOf F G s) (Ioi (-a)) := phi_cd hs hG hsa hFc
  have hvcd : ContDiffOn ℝ 1 v (Ioi (-a)) :=
    ((contDiff_id.add (he.of_le (by norm_num))).contDiffOn)
  have hed : ∀ w : ℝ, HasDerivAt e (deriv e w) w := fun w =>
    ((he.differentiable (by norm_num)) w).hasDerivAt
  have hvd : ∀ w : ℝ, HasDerivAt v (1 + deriv e w) w := fun w => (hasDerivAt_id w).add (hed w)
  have hvdv : ∀ w : ℝ, deriv v w = 1 + deriv e w := fun w => (hvd w).deriv
  have hve : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, |v w - w| ≤ e0 := fun w hw => by
    simpa [hv] using (heb w hw).1
  have hvd1 : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, |deriv v w - 1| ≤ d1 := fun w hw => by
    rw [hvdv]; simpa using (heb w hw).2
  have hvd34 : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, 3 / 4 ≤ deriv v w := fun w hw => by
    have := (abs_le.mp (hvd1 w hw)).1
    linarith only [this, hd1']
  -- the x → w substitution
  have hxd : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, HasDerivAt (fun w => G (s * w)) (s * (deriv langerTau (G (s * w)))⁻¹) w :=
    fun w hw => x_deriv (hG (s * w) (hwin w hw)).2.2.2
  have hpos' : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, 0 < s * (deriv langerTau (G (s * w)))⁻¹ := fun w hw => by
    have := (hG (s * w) (hwin w hw)).2.2.1
    positivity
  have hΦc : ContinuousOn (phiOf F G s) (Icc (-(1 / 2) : ℝ) W) :=
    hΦcd.continuousOn.mono (fun w hw => by show -a < w; linarith only [hw.1, ha])
  have hint0 : IntervalIntegrable (fun w => phiOf F G s w * UpperA5FPGfin.kern kGfin (v w)) volume (-(1 / 2)) W :=
    integ_comp hΦc (hvcd.continuousOn.mono (fun w hw => by show -a < w; linarith only [hw.1, ha]))
      (fun w _ => hvd w |>.congr_deriv (hvdv w).symm)
      (fun w hw => (hpt w hw).1) hve hvd34 he0' (by linarith only [hW]) kGfin_nonneg
  have hint : IntervalIntegrable (fun w => F (G (s * w)) * gfin (V (G (s * w))) * (s * (deriv langerTau (G (s * w)))⁻¹))
      volume (-(1 / 2)) W := by
    refine hint0.congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun w hw => ?_)
    have hw' : w ∈ Icc (-(1 / 2) : ℝ) W := by
      rw [uIoc_of_le (by linarith only [hW])] at hw
      exact ⟨hw.1.le, hw.2⟩
    beta_reduce
    rw [hV w hw', ← gfin_eq_kern]
    simp only [phiOf, hv]; ring
  have h1 := i2_x_eq_w (F := F) (V := V) (xf := fun w => G (s * w))
    (x' := fun w => s * (deriv langerTau (G (s * w)))⁻¹) (lo := lo) (hi := hi) (W := W)
    (by linarith only [hW]) hxd hpos' hlo hhi hzero hint
  have h2 := gfin_shift_loc (Φ := phiOf F G s) (v := v) (W := W) (P0 := P0) (P1 := P1) (e0 := e0) (d1 := d1) ha
    hΦcd hvcd (fun w hw => (hpt w hw).1) (fun w hw => (hpt w hw).2) hve hvd1 he0 he0' hd1 hd1' hW
  have h3 : (∫ w in (-(1 / 2) : ℝ)..W, F (G (s * w)) * gfin (V (G (s * w))) * (s * (deriv langerTau (G (s * w)))⁻¹)) =
      ∫ w in (-(1 / 2) : ℝ)..W, phiOf F G s w * gfin (v w) := by
    refine intervalIntegral.integral_congr (fun w hw => ?_)
    have hw' : w ∈ Icc (-(1 / 2) : ℝ) W := by rwa [uIcc_of_le (by linarith only [hW])] at hw
    simp only [phiOf, hv]
    rw [hV w hw']; ring
  rw [h1, h3]
  exact h2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPAsmI2.i2_reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms i2_reduce

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPAsmI2
