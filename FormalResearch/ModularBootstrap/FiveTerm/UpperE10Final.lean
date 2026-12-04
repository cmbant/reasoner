module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10TipWin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10Geo
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10Inverse
public import Mathlib.Analysis.Complex.Schwarz

/-!
# FIVE-U E10 (`cts:upper-vac`, `ctu:tip-kernel` (2))

The full amplitude and its jet are first estimated in the unshifted chart.
The fixed-disc inverse then transports those estimates to the Airy coordinate.

Parametrised over `D : OuterTipDatum` and `T : TipThermalDatum D` (`E10Of D T`, `e10Of D T`),
with the Virasoro headline `e10 : E10` re-derived by instantiating at
`virasoroOuterTipDatum` and `virasoroTipThermalDatum`.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE10

open UpperDesign OuterStrip FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- Parametrised `E10` contract over `D : OuterTipDatum` and `T : TipThermalDatum D`
(`cts:upper-vac`, `ctu:tip-kernel` (2)). -/
def E10Of (D : OuterTipDatum) (T : TipThermalDatum D) : Prop :=
  ∃ τ0 : ℝ, 0 < τ0 ∧ UniformEst fun rs C P c _d =>
    let P0 := P.toCutoffParams
    let δ := delta P0 c
    let R' : ℝ := kappaComb * τ0 / (2 * lam c)
    |airyZero (Nsplit P0 c + 1)| < R' ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ UpperE1.xsplitOf D P0 c →
      |kappaComb * UpperE1.sigmaHatOf D P0 c x| < R') ∧
    ∃ (A : ℂ → ℂ) (g1 : ℝ),
      DifferentiableOn ℂ A (ball (0 : ℂ) R') ∧
      (∀ u ∈ ball (0 : ℂ) R', ‖A u‖ ≤ C) ∧
      (∀ x : ℝ, xiStar - rs ≤ x → x ≤ UpperE1.xsplitOf D P0 c →
        A (((-(kappaComb * UpperE1.sigmaHatOf D P0 c x) : ℝ) : ℂ)) =
          ((GgeoOf D T P0 c x *
            Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar)) : ℝ) : ℂ)) ∧
      |g1 - g1GeoZero| ≤ C * δ ∧
      ∀ u ∈ ball (0 : ℂ) R',
        ‖A u - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * u / (kappaComb : ℂ))‖ ≤
          C * (lam c ^ 2 * (1 + ‖u‖ ^ 2) + c⁻¹)

private lemma tipFirstBound {F : ℂ → ℂ} {r M : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 r)) (hr : 0 < r)
    (hM : ∀ z ∈ ball 0 r, ‖F z‖ ≤ M) :
    (∀ z ∈ ball 0 r, ‖dslope F 0 z‖ ≤ 2 * M / r) ∧
      ∀ z ∈ ball 0 r, ‖F z - F 0‖ ≤ (2 * M / r) * ‖z‖ := by
  have h0 := hM 0 (mem_ball_self hr)
  have hm : MapsTo F (ball 0 r) (closedBall (F 0) (2 * M)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [hM z hz, h0])
  refine ⟨fun z hz => Complex.norm_dslope_le_div_of_mapsTo_ball hF hm hz, fun z hz => ?_⟩
  have hd := Complex.dist_le_div_mul_dist_of_mapsTo_ball hF hm hz
  simpa only [dist_eq_norm, sub_zero] using hd

private lemma tipTaylorBound {F : ℂ → ℂ} {r M : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 r)) (hr : 0 < r)
    (hM : ∀ z ∈ ball 0 r, ‖F z‖ ≤ M) :
    ∀ z ∈ ball 0 r, ‖F z - F 0 - deriv F 0 * z‖ ≤ (4 * M / r ^ 2) * ‖z‖ ^ 2 := by
  have hd := ((hF.analyticOnNhd isOpen_ball).dslope (0 : ℂ)).differentiableOn
  have hS := (tipFirstBound hd hr (tipFirstBound hF hr hM).1).2
  intro z hz
  rcases eq_or_ne z 0 with rfl | hn
  · simp only [sub_self, mul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), le_refl]
  have he : F z - F 0 - deriv F 0 * z = (dslope F 0 z - dslope F 0 0) * z := by
    rw [dslope_same, dslope_of_ne _ hn, slope_def_field, sub_zero]
    field_simp
  rw [he, norm_mul, pow_two]
  calc ‖dslope F 0 z - dslope F 0 0‖ * ‖z‖ ≤
      (2 * (2 * M / r) / r) * ‖z‖ * ‖z‖ :=
    mul_le_mul_of_nonneg_right (hS z hz) (norm_nonneg _)
  _ = _ := by ring

private lemma tipPhaseInverse {r M c : ℝ} {Ψ : ℂ → ℂ} (hr : 0 < r) (hc : 0 < c)
    (hlarge : 4 * M / r ≤ c) (hΨ : DifferentiableOn ℂ Ψ (ball 0 (2 * r)))
    (hΨb : ∀ z ∈ ball 0 (2 * r), ‖Ψ z‖ ≤ M) :
    let h : ℂ → ℂ := fun z => (c⁻¹ : ℝ) * Ψ z
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (ball 0 (r / 2)) ∧
      (∀ w ∈ ball 0 (r / 2), T w ∈ ball 0 (3 * r / 4) ∧
        T w + h (T w) = w ∧ ‖T w - w‖ ≤ M * c⁻¹) ∧
      ∀ z ∈ ball 0 (3 * r / 4), z + h z ∈ ball 0 (r / 2) → T (z + h z) = z := by
  let h : ℂ → ℂ := fun z => (c⁻¹ : ℝ) * Ψ z
  change ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (ball 0 (r / 2)) ∧
      (∀ w ∈ ball 0 (r / 2), T w ∈ ball 0 (3 * r / 4) ∧
        T w + h (T w) = w ∧ ‖T w - w‖ ≤ M * c⁻¹) ∧
      ∀ z ∈ ball 0 (3 * r / 4), z + h z ∈ ball 0 (r / 2) → T (z + h z) = z
  have hsz : M * c⁻¹ ≤ r / 4 := by
    have hh := (div_le_iff₀ hr).mp hlarge
    rw [← div_eq_mul_inv, div_le_iff₀ hc]
    linarith only [hh]
  have hsub : ball (0 : ℂ) r ⊆ ball 0 (2 * r) := ball_subset_ball (by linarith only [hr])
  have hd : DifferentiableOn ℂ h (ball 0 (2 * r)) :=
    (hΨ.const_mul ((c⁻¹ : ℝ) : ℂ))
  refine shiftedTipInverse hr (hd.mono hsub) hsz ?_ ?_
  · intro z hz
    change ‖((c⁻¹ : ℝ) : ℂ) * Ψ z‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), mul_comm]
    exact mul_le_mul_of_nonneg_right (hΨb z (hsub hz)) (inv_nonneg.mpr hc.le)
  · intro z hz
    have hs : closedBall z r ⊆ ball (0 : ℂ) (2 * r) := by
      intro v hv
      have hDist := dist_triangle v z (0 : ℂ)
      have hzr := mem_closedBall.mp hz
      have hvz := mem_closedBall.mp hv
      exact mem_ball.mpr (by linarith only [hDist, hzr, hvz, hr])
    have hB : ‖deriv Ψ z‖ ≤ M / r :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hΨ.diffContOnCl_ball hs)
        (fun v hv => hΨb v (hs (sphere_subset_closedBall hv)))
    have hdiff := (hΨ.differentiableAt (isOpen_ball.mem_nhds (hs (mem_closedBall_self hr.le))))
    have hder : HasDerivAt h (((c⁻¹ : ℝ) : ℂ) * deriv Ψ z) z := hdiff.hasDerivAt.const_mul _
    rw [hder.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    calc c⁻¹ * ‖deriv Ψ z‖ ≤ c⁻¹ * (M / r) :=
      mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hc.le)
    _ = M * c⁻¹ / r := by ring
    _ ≤ (r / 4) / r := div_le_div_of_nonneg_right hsz hr.le
    _ ≤ 1 / 2 := by rw [div_div_cancel_left₀ hr.ne']; norm_num

private lemma tipFullOf (D : OuterTipDatum) (T : TipThermalDatum D) :
    ∃ r B L : ℝ, 0 < r ∧ 0 < B ∧ 0 < L ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∃ (F : ℝ → ℂ → ℂ) (g : ℝ), |g - g1GeoZero| ≤ B * δ ∧ |g| ≤ B ∧
        (∀ l : ℝ, 0 ≤ l → l ≤ L → DifferentiableOn ℂ (F l) (ball 0 r) ∧
          ∀ z ∈ ball 0 r, ‖F l z‖ ≤ B ∧
            ‖F l z - 1 - (l : ℂ) * (cSmTip : ℂ) - (g : ℂ) * z‖ ≤ B * (l ^ 2 + ‖z‖ ^ 2)) ∧
        ∀ (P : CutoffParams) (c x l : ℝ), delta P c = δ → 0 < x →
          |langerTau x| < r → F l (langerTau x : ℂ) =
            ((GgeoOf D T P c x * Real.exp (-(|airyZero 1| * l / kappaComb *
              deriv (fun y => langerK x y) xiStar)) : ℝ) : ℂ) := by
  obtain ⟨rG, M, hrG, hM, hGeo⟩ := tipGeoOf D T
  obtain ⟨rK, hrK, -, hK, -, -, hK0, hk⟩ := tipKernel
  let H : ℂ → ℂ := fun z => ((-(|airyZero 1| / kappaComb) : ℝ) : ℂ) * tipKernelDerivative z
  have hH0 : H 0 = (cSmTip : ℂ) := by
    change ((-(|airyZero 1| / kappaComb) : ℝ) : ℂ) * tipKernelDerivative 0 = _
    rw [hK0, ← Complex.ofReal_mul]
    rfl
  let N := ‖H 0‖ + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  have hHd : DifferentiableOn ℂ H (ball 0 rK) := hK.const_mul _
  have hHn : ‖H 0‖ < N := by dsimp only [N]; linarith
  obtain ⟨rH, hrH, hHB⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hHd.differentiableAt (ball_mem_nhds 0 hrK)).continuousAt.norm.eventually (gt_mem_nhds hHn))
  let r := min (min rG rK) rH
  have hr : 0 < r := lt_min (lt_min hrG hrK) hrH
  have hrG' : r ≤ rG := (min_le_left _ _).trans (min_le_left _ _)
  have hrK' : r ≤ rK := (min_le_left _ _).trans (min_le_right _ _)
  have hHb : ∀ z ∈ ball (0 : ℂ) r, ‖H z‖ ≤ N :=
    fun z hz => (hHB z (ball_subset_ball (min_le_right _ _) hz)).le
  have hHdiff := hHd.mono (ball_subset_ball hrK')
  have hHL := (tipFirstBound hHdiff hr hHb).2
  let D' := 2 * M / r
  let J := 4 * M / r ^ 2
  let S := 2 * N / r + D' * (2 * N)
  let B := 3 * M + D' + J + N ^ 2 + S
  have hD : 0 < D' := by dsimp only [D']; positivity
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hS : 0 < S := by dsimp only [S]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨r, B, 1 / N, hr, hB, one_div_pos.mpr hN, fun δ hδ hδq => ?_⟩
  obtain ⟨G, g, hG, hG0, hG1, hg, hGb, hGr⟩ := hGeo δ hδ hδq
  have hGdiff := hG.mono (ball_subset_ball hrG')
  have hGB : ∀ z ∈ ball (0 : ℂ) r, ‖G z‖ ≤ M := fun z hz => hGb z (ball_subset_ball hrG' hz)
  obtain ⟨hGder, hGL⟩ := tipFirstBound hGdiff hr hGB
  have hgAbs : |g| ≤ D' := by
    have h := hGder 0 (mem_ball_self hr)
    rw [dslope_same, hG1, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  let F : ℝ → ℂ → ℂ := fun l z => G z * Complex.exp ((l : ℂ) * H z)
  have hBM : M ≤ B := by dsimp only [B]; linarith only [hM, hD, hJ, sq_nonneg N, hS]
  have hBD : D' ≤ B := by dsimp only [B]; linarith only [hM, hJ, sq_nonneg N, hS]
  have hB3 : 3 * M ≤ B := by dsimp only [B]; linarith only [hD, hJ, sq_nonneg N, hS]
  refine ⟨F, g, hg.trans (mul_le_mul_of_nonneg_right hBM hδ.le), hgAbs.trans hBD, ?_, ?_⟩
  · intro l hl hlN
    refine ⟨hGdiff.mul ((hHdiff.const_mul (l : ℂ)).cexp), fun z hz => ?_⟩
    let p := (l : ℂ) * H z
    let E := Complex.exp p
    have hlH : ‖p‖ ≤ l * N := by
      change ‖(l : ℂ) * H z‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl]
      exact mul_le_mul_of_nonneg_left (hHb z hz) hl
    have hp1 : ‖p‖ ≤ 1 := hlH.trans ((le_div_iff₀ hN).mp hlN)
    have hE1 : ‖E - 1‖ ≤ 2 * (l * N) :=
      (Complex.norm_exp_sub_one_le hp1).trans (mul_le_mul_of_nonneg_left hlH two_pos.le)
    have hEn : ‖E‖ ≤ 3 := by
      have key := norm_add_le (E - 1) (1 : ℂ)
      rw [sub_add_cancel, norm_one] at key
      have := Complex.norm_exp_sub_one_le hp1
      linarith only [key, this, hp1]
    refine ⟨?_, ?_⟩
    · change ‖G z * E‖ ≤ B
      rw [norm_mul]
      exact (mul_le_mul (hGB z hz) hEn (norm_nonneg _) hM.le).trans (by linarith only [hB3])
    · have hJb := tipTaylorBound hGdiff hr hGB z hz
      rw [hG0, hG1] at hJb
      have hE2 : ‖E - 1 - p‖ ≤ N ^ 2 * l ^ 2 :=
        (Complex.norm_exp_sub_one_sub_id_le hp1).trans (by
          rw [mul_comm, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) hlH 2)
      have hHc : ‖(l : ℂ) * (H z - (cSmTip : ℂ))‖ ≤ (2 * N / r) * (l * ‖z‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl, ← hH0]
        calc _ ≤ l * ((2 * N / r) * ‖z‖) := mul_le_mul_of_nonneg_left (hHL z hz) hl
          _ = _ := by ring
      have hG1b := hGL z hz
      rw [hG0] at hG1b
      have hMix : ‖(G z - 1) * (E - 1)‖ ≤ (D' * (2 * N)) * (l * ‖z‖) := by
        rw [norm_mul]
        calc _ ≤ (D' * ‖z‖) * (2 * (l * N)) :=
          mul_le_mul hG1b hE1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
      have he : F l z - 1 - (l : ℂ) * (cSmTip : ℂ) - (g : ℂ) * z =
          (((G z - 1 - (g : ℂ) * z) + (E - 1 - p)) + (l : ℂ) * (H z - (cSmTip : ℂ))) +
            (G z - 1) * (E - 1) := by
        change G z * E - 1 - (l : ℂ) * (cSmTip : ℂ) - (g : ℂ) * z = _
        dsimp only [p]
        ring
      rw [he]
      have hj : ‖G z - 1 - (g : ℂ) * z‖ ≤ J * ‖z‖ ^ 2 := hJb
      have hsum := add_le_add (add_le_add (add_le_add hj hE2) hHc) hMix
      have h2 : l * ‖z‖ ≤ l ^ 2 + ‖z‖ ^ 2 := by nlinarith only [sq_nonneg (l - ‖z‖), sq_nonneg l, sq_nonneg ‖z‖]
      calc _ ≤ ‖G z - 1 - (g : ℂ) * z‖ + ‖E - 1 - p‖ +
          ‖(l : ℂ) * (H z - (cSmTip : ℂ))‖ + ‖(G z - 1) * (E - 1)‖ :=
            (norm_add_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
        _ ≤ J * ‖z‖ ^ 2 + N ^ 2 * l ^ 2 + (2 * N / r) * (l * ‖z‖) +
            (D' * (2 * N)) * (l * ‖z‖) := hsum
        _ ≤ B * (l ^ 2 + ‖z‖ ^ 2) := by
          have hL : 0 ≤ l ^ 2 + ‖z‖ ^ 2 := by positivity
          have u := mul_le_mul_of_nonneg_left h2 hS.le
          have v := mul_nonneg (show 0 ≤ 3 * M + D' by positivity) hL
          have w := mul_nonneg hJ.le (sq_nonneg l)
          have x := mul_nonneg (sq_nonneg N) (sq_nonneg ‖z‖)
          dsimp only [B, S] at u v ⊢
          linarith only [u, v, w, x]
  · intro P c x l hδ' hx hτ
    change G (langerTau x : ℂ) * Complex.exp ((l : ℂ) * H (langerTau x : ℂ)) = _
    rw [hGr P c x hδ' hx (hτ.trans_le hrG')]
    change _ * Complex.exp ((l : ℂ) *
      (((-(|airyZero 1| / kappaComb) : ℝ) : ℂ) * tipKernelDerivative (langerTau x : ℂ))) = _
    rw [(hk x hx (hτ.trans_le hrK')).2]
    push_cast
    congr 2
    ring

/-- The holomorphic tip factor on the Airy disc with its uniform two-term jet, for any
`D : OuterTipDatum` and `T : TipThermalDatum D` (`cts:upper-vac`, `ctu:tip-kernel` (2)). -/
theorem e10Of (D : OuterTipDatum) (T : TipThermalDatum D) : E10Of D T := by
  obtain ⟨rF, B, L, hrF, hB, hL, hfull⟩ := tipFullOf D T
  obtain ⟨-, rΨ, M, hrΨ, hM, hE0⟩ := UpperE0.e0Of D
  let r := min rF (rΨ / 2)
  have hr : 0 < r := lt_min hrF (half_pos hrΨ)
  have hrF' : r ≤ rF := min_le_left _ _
  have hrΨ' : 2 * r ≤ rΨ := by have h := min_le_right rF (rΨ / 2); linarith only [h]
  have hκ := kappaComb_pos
  have hκn : (kappaComb : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  obtain ⟨rD, νD, hrD, hνD, hDisc⟩ := UpperE10Disc.e10_disc'Of D r hr
  obtain ⟨ρ, hρ, hρξ, hτ⟩ := UpperE7.langerTau_near_tip hr
  obtain ⟨cL, hcL⟩ := eventually_atTop.mp
    (tendsto_lambdaComb_atTop.eventually_le_const hL)
  let νmax := min νD (min (kTip / 10) (ρ ^ 2 / 24))
  let R : ParamRange := ⟨νmax, fun _ => 0, 0, 0⟩
  have hνmax : 0 < νmax := lt_min hνD (lt_min (by have h := kTip_pos; positivity) (by positivity))
  let C := 1 + B * (1 + 2 / kappaComb ^ 2 + 2 * M ^ 2 + M)
  have hC' : B ≤ C := by
    have h : 0 ≤ B * (2 / kappaComb ^ 2 + 2 * M ^ 2 + M) := by positivity
    dsimp only [C]
    linarith only [h]
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨r, hr, min rD ρ, lt_min hrD hρ, fun rs hrs hrsr => ⟨R, hνmax, ?_⟩⟩
  intro P0 hP0
  have hν : P0.ν0 ≤ νmax := hP0.1
  obtain ⟨cDisc, hDisc'⟩ := hDisc P0 (hν.trans (min_le_left _ _))
  obtain ⟨cX, -, hX⟩ := UpperE1.xsplit_ltOf D P0
    (hν.trans ((min_le_right _ _).trans (min_le_left _ _))) hρ
    (hν.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨C, hC, fun P hP _ Dbuf hDbuf =>
    ⟨max (max cDisc cX) (max cL (max 2 (max ((16 * P0.Kδ) ^ 2 + 1) (4 * M / r)))),
      fun c hc d hd => ?_⟩⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcDisc, hcX⟩, hcl, hc2, hcδ, hcI⟩ := hc
  have hc0 : 0 < c := by linarith only [hc2]
  have hδ := UpperE1.delta_pos P0 (by linarith only [hc2] : 1 < c)
  have hδq := UpperE1.delta_lt_quarter P0 hcδ
  have hl : 0 < lam c := by unfold lam lambdaComb; have h := kTip_pos; positivity
  have hlL : lam c ≤ L := hcL _ hcl
  obtain ⟨⟨Ψ, hΨd, hΨr, hΨb, -⟩, -⟩ := hE0 _ hδ hδq
  have hSub : ball (0 : ℂ) (2 * r) ⊆ ball 0 rΨ := ball_subset_ball hrΨ'
  obtain ⟨Tinv, hT, hTspec, hTleft⟩ :=
    tipPhaseInverse hr hc0 hcI (hΨd.mono hSub) (fun z hz => hΨb z (hSub hz))
  obtain ⟨F, g, hg, hgB, hF, hFr⟩ := hfull _ hδ hδq
  obtain ⟨hFd, hFb⟩ := hF (lam c) hl.le hlL
  let rU : ℝ := kappaComb * r / (2 * lam c)
  let scale : ℂ → ℂ := fun u => -(lam c : ℂ) * u / (kappaComb : ℂ)
  let A : ℂ → ℂ := fun u => F (lam c) (Tinv (scale u))
  have hscaleN (u : ℂ) : ‖scale u‖ = lam c * ‖u‖ / kappaComb := by
    change ‖-(lam c : ℂ) * u / (kappaComb : ℂ)‖ = _
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hl.le, Real.norm_of_nonneg hκ.le]
  have hscale : MapsTo scale (ball 0 rU) (ball 0 (r / 2)) := by
    intro u hu
    have hu' := mem_ball_zero_iff.mp hu
    change ‖u‖ < kappaComb * r / (2 * lam c) at hu'
    rw [mem_ball_zero_iff, hscaleN u, div_lt_iff₀ hκ]
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * lam c)).mp hu'
    linarith only [h]
  have hTmap : MapsTo Tinv (ball (0 : ℂ) (r / 2)) (ball 0 rF) := by
    intro w hw
    have hr' : 3 * r / 4 ≤ rF := by linarith only [hr, hrF']
    exact ball_subset_ball hr' (hTspec w hw).1
  have hscD : Differentiable ℂ scale := by
    change Differentiable ℂ (fun u : ℂ => -(lam c : ℂ) * u / (kappaComb : ℂ))
    exact (differentiable_id.const_mul _).div_const _
  obtain ⟨hN, hwin⟩ := hDisc' c hcDisc rs hrs (hrsr.trans (min_le_left _ _))
  simp only [hP]
  refine ⟨hN, hwin, A, g, (hFd.comp hT hTmap).comp hscD.differentiableOn hscale, ?_, ?_,
    hg.trans (mul_le_mul_of_nonneg_right hC' hδ.le), ?_⟩
  · intro u hu
    exact (hFb _ (hTmap (hscale hu))).1.trans hC'
  · intro x hx₁ hx₂
    let t := langerTau x
    let v : ℝ := -(kappaComb * UpperE1.sigmaHatOf D P0 c x)
    have hxnear : |x - xiStar| ≤ ρ := by
      have h₁ := hrsr.trans (min_le_right rD ρ)
      have h₂ := hX c hcX
      exact abs_le.mpr ⟨by linarith only [h₁, hx₁], by linarith only [hx₂, h₂]⟩
    have hx : 0 < x := by linarith only [(abs_le.mp hxnear).1, hρξ]
    have ht : |t| < r / 2 := (hτ x hxnear).1
    have htB : (t : ℂ) ∈ ball (0 : ℂ) (3 * r / 4) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      linarith only [ht, hr]
    have hvB : (v : ℂ) ∈ ball (0 : ℂ) rU := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      change |-(kappaComb * UpperE1.sigmaHatOf D P0 c x)| < rU
      rw [abs_neg]
      exact hwin _ hx₁ hx₂
    have hv : scale (v : ℂ) = (t : ℂ) + ((c⁻¹ : ℝ) : ℂ) * Ψ (t : ℂ) := by
      have hr' : |t| < rΨ := by linarith only [hr, ht, hrΨ']
      rw [hΨr _ hr']
      change -(lam c : ℂ) * (v : ℂ) / (kappaComb : ℂ) =
        (t : ℂ) + ((c⁻¹ : ℝ) : ℂ) * (UpperE0.psiDeltaOf D (delta P0 c) t : ℂ)
      have hv' : v = -(kappaComb * ((t + c⁻¹ * UpperE0.psiDeltaOf D (delta P0 c) t) / lam c)) := rfl
      rw [hv']
      push_cast
      have hln : (lam c : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      field_simp [hln, hκn]
    have hTin : Tinv (scale (v : ℂ)) = (t : ℂ) := by
      have hs := hscale hvB
      rw [hv] at hs ⊢
      exact hTleft (t : ℂ) htB hs
    change F (lam c) (Tinv (scale (v : ℂ))) = _
    rw [hTin]
    exact hFr P0 c x (lam c) rfl hx (by linarith only [ht, hr, hrF'])
  · intro u hu
    let w := scale u
    let z := Tinv w
    have hw : w ∈ ball (0 : ℂ) (r / 2) := hscale hu
    have hZ := hTspec w hw
    have hFj := (hFb z (hTmap hw)).2
    have hzerr : ‖z - w‖ ≤ M * c⁻¹ := hZ.2.2
    have hwN : ‖w‖ = lam c * ‖u‖ / kappaComb := hscaleN u
    have hcInv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
    have hcInv1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hc2])
    have hcInv2 : c⁻¹ ^ 2 ≤ c⁻¹ := by
      have h := mul_le_mul_of_nonneg_left hcInv1 hcInv
      nlinarith only [h]
    have hzN : ‖z‖ ≤ ‖w‖ + M * c⁻¹ := by
      have key := norm_add_le (z - w) w
      rw [sub_add_cancel] at key
      linarith only [key, hzerr]
    have hz2 : ‖z‖ ^ 2 ≤ (2 / kappaComb ^ 2) * (lam c ^ 2 * ‖u‖ ^ 2) + (2 * M ^ 2) * c⁻¹ := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hzN 2
      have h2 : (‖w‖ + M * c⁻¹) ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * (M * c⁻¹) ^ 2 := by
        nlinarith only [sq_nonneg (‖w‖ - M * c⁻¹)]
      have h3 := mul_le_mul_of_nonneg_left hcInv2 (show 0 ≤ 2 * M ^ 2 by positivity)
      calc ‖z‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * (M * c⁻¹) ^ 2 := h1.trans h2
        _ = (2 / kappaComb ^ 2) * (lam c ^ 2 * ‖u‖ ^ 2) + (2 * M ^ 2) * c⁻¹ ^ 2 := by
          rw [hwN]
          ring
        _ ≤ _ := add_le_add le_rfl h3
    have hg_err : ‖(g : ℂ) * (z - w)‖ ≤ B * (M * c⁻¹) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hgB hzerr (norm_nonneg _) hB.le
    have he : A u - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g : ℂ) * u / (kappaComb : ℂ)) =
        (F (lam c) z - 1 - (lam c : ℂ) * (cSmTip : ℂ) - (g : ℂ) * z) + (g : ℂ) * (z - w) := by
      change F (lam c) z - 1 - (lam c : ℂ) * _ = _
      dsimp only [w, scale]
      ring
    rw [he]
    calc _ ≤ B * (lam c ^ 2 + ‖z‖ ^ 2) + B * (M * c⁻¹) :=
          (norm_add_le _ _).trans (add_le_add hFj hg_err)
      _ ≤ B * (lam c ^ 2 + ((2 / kappaComb ^ 2) * (lam c ^ 2 * ‖u‖ ^ 2) +
          (2 * M ^ 2) * c⁻¹)) + B * (M * c⁻¹) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hz2) hB.le) le_rfl
      _ ≤ C * (lam c ^ 2 * (1 + ‖u‖ ^ 2) + c⁻¹) := by
        let K := 1 + 2 / kappaComb ^ 2 + 2 * M ^ 2 + M
        have hK1 : 1 ≤ K := by
          have a : 0 ≤ 2 / kappaComb ^ 2 + 2 * M ^ 2 + M := by positivity
          dsimp only [K]
          linarith only [a]
        have hK2 : 2 / kappaComb ^ 2 ≤ K := by
          have h := sq_nonneg M
          dsimp only [K]
          linarith only [h, hM]
        have hK3 : 2 * M ^ 2 + M ≤ K := by
          have h : 0 ≤ 2 / kappaComb ^ 2 := by positivity
          dsimp only [K]
          linarith only [h]
        have h1 := mul_le_mul_of_nonneg_right hK1 (sq_nonneg (lam c))
        have h2 := mul_le_mul_of_nonneg_right hK2 (show 0 ≤ lam c ^ 2 * ‖u‖ ^ 2 by positivity)
        have h3 := mul_le_mul_of_nonneg_right hK3 hcInv
        have h := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hB.le
        have hR : 0 ≤ lam c ^ 2 * (1 + ‖u‖ ^ 2) + c⁻¹ := by positivity
        change _ ≤ (1 + B * K) * _
        linarith only [h, hR]

/-- The holomorphic tip factor on the Airy disc with its uniform two-term jet (Virasoro
specialization, re-derived from `e10Of virasoroOuterTipDatum virasoroTipThermalDatum`). -/
theorem e10 : E10 := by
  obtain ⟨τ0, hτ0, r0, hr0, hE⟩ := e10Of virasoroOuterTipDatum virasoroTipThermalDatum
  obtain ⟨rτ, hrτ, hψ⟩ := UpperE0.psiDeltaOf_virasoro_eq_near
  obtain ⟨ρ, hρ, -, hτ⟩ := UpperE7.langerTau_near_tip hrτ
  refine ⟨τ0, hτ0, min r0 ρ, lt_min hr0 hρ, fun rs hrs hrsr => ?_⟩
  obtain ⟨R, hR, hP0⟩ := hE rs hrs (hrsr.trans (min_le_left _ _))
  refine ⟨R, hR, fun P0 hP0ok => ?_⟩
  obtain ⟨C, hC, hP⟩ := hP0 P0 hP0ok
  refine ⟨C, hC, fun P hPe hPok Dbuf hDbuf => ?_⟩
  obtain ⟨c0, hc0⟩ := hP P hPe hPok Dbuf hDbuf
  refine ⟨max c0 (max 1 (2 / P0.ν0 + 1)), fun c hc d hd => ?_⟩
  have hc0' : c0 ≤ c := (le_max_left _ _).trans hc
  have hc1 : 0 < c := by linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hc)]
  have hcν : 2 / P0.ν0 ≤ c := by linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hc)]
  obtain ⟨hN1, -⟩ := UpperE1.nsplit_ge P0 hcν
  have hxsp : UpperE1.xsplitOf virasoroOuterTipDatum P0 c = xsplit P0 c :=
    UpperE1.xsplitOf_virasoro P0 c (UpperE1.chiSh_spec_half P0 hc1 (by linarith)).1.le
  have hxeq : ∀ x : ℝ, xiStar - rs ≤ x →
      UpperE1.sigmaHatOf virasoroOuterTipDatum P0 c x = sigmaHat P0 c x ∧
      GgeoOf virasoroOuterTipDatum virasoroTipThermalDatum P0 c x = Ggeo P0 c x := by
    intro x hx1
    rcases le_or_gt xiStar x with hge | hlt
    · exact ⟨UpperE1.sigmaHatOf_virasoro P0 c hge, GgeoOf_virasoro_ge P0 c hge⟩
    · have hnear : |x - xiStar| ≤ ρ := by
        have h1 : rs ≤ ρ := hrsr.trans (min_le_right _ _)
        rw [abs_le]; constructor <;> linarith
      have ht : |langerTau x| < rτ := by linarith [(hτ x hnear).1, hrτ]
      have hψeq := hψ (delta P0 c) (langerTau x) ht
      constructor
      · unfold UpperE1.sigmaHatOf sigmaHat UpperE1.tauHatOf tauHat
        rw [hψeq]
      · unfold GgeoOf Ggeo FexactOf Fexact
        rw [hψeq]
        rfl
  obtain ⟨hN, hwin, A, g1, hAd, hAb, hAtr, hg1, hAjet⟩ := hc0 c hc0' d hd
  simp only [hPe] at hN hwin hAtr hg1 ⊢
  refine ⟨hN, fun x hx1 hx2 => ?_, A, g1, hAd, hAb, fun x hx1 hx2 => ?_, hg1, hAjet⟩
  · rw [← (hxeq x hx1).1]
    exact hwin x hx1 (hxsp ▸ hx2)
  · rw [← (hxeq x hx1).1, ← (hxeq x hx1).2]
    exact hAtr x hx1 (hxsp ▸ hx2)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.e10Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e10Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.e10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e10

end FormalResearch.ModularBootstrap.FiveTerm.UpperE10
