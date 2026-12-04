module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7BodyEsm
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif
public import FormalResearch.ModularBootstrap.FiveTerm.UpperFexactOf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Fexact
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif4
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif2

/-!
# FIVE-U package E7, part 74: uniform-radius versions of the radius feeders of `e7_assembly` and `e7_hb3`

Each `_unif` lemma here takes its window radius from the absolute lemmas of `UpperE7Unif` (`tauHat_lip_unif`,
`sigmaHat_window_unif`, ...) and quantifies it before `P`; only the thresholds `c_1` depend on `P`.  The proofs are the
original ones with the absolute facts moved before `intro P`.

* `tauHat_sub_ge_unif` (radius of `tauHat_sub_ge`);
* `tauHat_deriv_upper_unif` (radius of `tauHat_deriv_upper`);
* `sigmaHat_le_iff_unif` (radius of `sigmaHat_le_iff`).

Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open Finset Real

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm.UpperE8

/-- **Uniform strict monotonicity of `σ̂` on a window.**  The radius is absolute (from `sigmaHat_window_unif`). -/
theorem sigmaHat_strictMonoOn_unif : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 →
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ lo : ℝ, xiStar - r1 ≤ lo →
      StrictMonoOn (sigmaHat P c) (Icc lo (xsplit P c)) := by
  obtain ⟨r1, hr1, hr1ξ, swU⟩ := sigmaHat_window_unif
  refine ⟨r1, hr1, hr1ξ, fun P hν => ?_⟩
  obtain ⟨c1, hc1, h⟩ := swU P hν
  refine ⟨c1, hc1, fun c hc lo hlo => ?_⟩
  obtain ⟨-, hd⟩ := h c hc
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · intro x hx
    obtain ⟨d, hdx, -⟩ := hd x (by linarith [hx.1]) hx.2
    exact hdx.continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨d, hdx, hd0⟩ := hd x (by linarith [hx.1]) hx.2.le
    rw [hdx.deriv]; exact hd0


/-- **Uniform `Tred` window.**  The radius is `min r1 r1'` of the absolute `σ̂` windows; `c_1` depends on `P`. -/
theorem tred_spec_unif : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 →
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ lo : ℝ, xiStar - r1 ≤ lo → lo ≤ xiStar →
      ∀ d : ℝ, |d| ≤ 1 / 100 →
        ContinuousOn (Tred P c d) (Icc lo (xsplit P c)) ∧ (∀ x ∈ Icc lo (xsplit P c), 0 < Tred P c d x) ∧
        ∀ x ∈ Icc lo (xsplit P c),
          firstFac P c d x = (sigmaHat P c x - sigmaHat P c (chi1 P c d)) * Tred P c d x := by
  obtain ⟨r1, hr1, hr1ξ, swU⟩ := sigmaHat_window_unif
  obtain ⟨r1', hr1', hr1ξ', smU⟩ := sigmaHat_strictMonoOn_unif
  refine ⟨min r1 r1', lt_min hr1 hr1', lt_of_le_of_lt (min_le_left _ _) hr1ξ, fun P hν => ?_⟩
  obtain ⟨c1a, hc1a, hw⟩ := swU P hν
  obtain ⟨c1b, hc1b, hm⟩ := smU P hν
  obtain ⟨rg, hrg, c1e, hc1e, hge⟩ := xsplit_ge P hν
  obtain ⟨Q, c1c, hQ, hc1c, hcl⟩ := UpperE6.chi1_close P
  obtain ⟨c1d, hc1d, hlam⟩ := UpperE1.lam_le_of_large (ε := rg / (Q + 1)) (by positivity)
  refine ⟨max (max (max c1a c1b) (max c1c c1d)) c1e, ?_, fun c hc lo hlo hloξ d hd => ?_⟩
  · have := le_max_left c1a c1b
    have := le_max_left (max c1a c1b) (max c1c c1d)
    linarith [le_max_left (max (max c1a c1b) (max c1c c1d)) c1e]
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hca, hcb⟩, hcc, hcd⟩, hce⟩ := hc
  have hc0 : 0 < c := by linarith
  have hlo1 : xiStar - r1 ≤ lo := le_trans (by linarith [min_le_left r1 r1']) hlo
  have hlo2 : xiStar - r1' ≤ lo := le_trans (by linarith [min_le_right r1 r1']) hlo
  have hlop : 0 < lo := by linarith [min_le_left r1 r1', xiStar_pos]
  obtain ⟨-, hd1⟩ := hw c hca
  have hmono := hm c hcb lo hlo2
  obtain ⟨hξa, hQa⟩ := hcl c hcc d hd
  have hlamc := hlam c hcd
  have hQl : Q * lam c ≤ rg := by
    have h1 : lam c * (Q + 1) ≤ rg := by
      have := mul_le_mul_of_nonneg_right hlamc (show (0 : ℝ) ≤ Q + 1 by linarith)
      rwa [div_mul_cancel₀ _ (by linarith : Q + 1 ≠ 0)] at this
    nlinarith only [h1, lam_pos' hc0, hQ]
  have hasp : chi1 P c d ≤ xsplit P c := by linarith [hge c hce]
  set a := chi1 P c d with ha
  have haW : a ∈ Icc lo (xsplit P c) := ⟨by linarith, hasp⟩
  obtain ⟨da, hda, hda0⟩ := hd1 a (by linarith) hasp
  have hDpos : ∀ x ∈ Icc lo (xsplit P c), 0 < dslope (sigmaHat P c) a x := fun x hx =>
    dslope_pos_of_strictMonoOn hmono haW hx hda hda0
  have hApos : ∀ x : ℝ, 0 < dslope (tanhShift a) a x := fun x => dslope_tanhShift_pos
  have hTpos : ∀ x ∈ Icc lo (xsplit P c), 0 < Real.tanh (π * (x + a) / 2) := fun x hx =>
    tanh_sign (by nlinarith [Real.pi_pos, hx.1])
  have hcg : Continuous (tanhShift a) := by
    unfold tanhShift; exact continuous_tanh'.comp (by fun_prop)
  have hcσ : ∀ x ∈ Icc lo (xsplit P c), ContinuousWithinAt (sigmaHat P c) (Icc lo (xsplit P c)) x := by
    intro x hx
    obtain ⟨dx, hdx, -⟩ := hd1 x (by linarith [hx.1]) hx.2
    exact hdx.continuousAt.continuousWithinAt
  have hcD : ContinuousOn (dslope (sigmaHat P c) a) (Icc lo (xsplit P c)) := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa
      exact ((continuousAt_dslope_same).2 hda.differentiableAt).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hxa).2 (hcσ x hx)
  have hcA : ContinuousOn (dslope (tanhShift a) a) (Icc lo (xsplit P c)) := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa
      exact ((continuousAt_dslope_same).2 (hasDerivAt_tanhShift a).differentiableAt).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hxa).2 hcg.continuousWithinAt
  have hcT : ContinuousOn (fun x : ℝ => Real.tanh (π * (x + a) / 2)) (Icc lo (xsplit P c)) :=
    (continuous_tanh'.comp (by fun_prop)).continuousOn
  refine ⟨(hcA.mul hcT).div hcD (fun x hx => (hDpos x hx).ne'), fun x hx => ?_, fun x hx => ?_⟩
  · unfold Tred; exact div_pos (mul_pos (hApos x) (hTpos x hx)) (hDpos x hx)
  · have h1 := sub_smul_dslope (tanhShift a) a x
    have h2 := sub_smul_dslope (sigmaHat P c) a x
    simp only [smul_eq_mul] at h1 h2
    have h0 : tanhShift a a = 0 := by unfold tanhShift; simp
    rw [h0, sub_zero] at h1
    unfold firstFac Tred
    have hD := (hDpos x hx).ne'
    rw [← h2]
    have : Real.tanh (π * (x - a) / 2) = tanhShift a x := rfl
    rw [this, ← h1, ← ha]
    field_simp


/-- **Uniform positivity window, abstract form.**  If `ψ δ` is continuous on `(-τ_0, ∞)` with bounded derivative on `|τ| < τ_0/2`, and
`fn δ` is continuous and positive on `x > 0`, then `fn δ x · exp(-3π k_tip (max(-τ(x),0))^{1/2} ψ δ (τ(x)))` is positive and continuous
on `[lo, hi]` for `lo ≥ ξ_* - r_1`, with `r_1` absolute (from `langerTau_near_tip`); `c_1` depends on `P`.  Instances: `fexact_window_unif`
(Virasoro `Fexact`) and `fexact_window_unifOf` (`FexactOf D`).  Class: proved. -/
theorem fexact_window_unif_of_ext {fn ψ : ℝ → ℝ → ℝ}
    (hψ : ∃ τ0 M : ℝ, 0 < τ0 ∧ 0 < M ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ContinuousOn (ψ δ) (Ioi (-τ0)) ∧
        ∀ τ : ℝ, |τ| < τ0 / 2 → ∃ d : ℝ, HasDerivAt (ψ δ) d τ ∧ |d| ≤ M)
    (hfc : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ lo hi : ℝ, 0 < lo → ContinuousOn (fn δ) (Icc lo hi))
    (hfp : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ x : ℝ, 0 < x → 0 < fn δ x) :
    ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → ∀ lo hi : ℝ, xiStar - r1 ≤ lo →
        ContinuousOn (fun x => fn (delta P c) x *
          Real.exp (-(3 * π * kTip * (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ) * ψ (delta P c) (langerTau x))))
          (Icc lo hi) ∧
        ∀ x ∈ Icc lo hi, 0 < fn (delta P c) x *
          Real.exp (-(3 * π * kTip * (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ) * ψ (delta P c) (langerTau x))) := by
  obtain ⟨τ0, M, hτ0, hM, hψ⟩ := hψ
  obtain ⟨ρ, hρ, hρξ, hnear⟩ := langerTau_near_tip hτ0
  refine ⟨ρ, hρ, hρξ, fun P => ⟨(16 * P.Kδ) ^ 2 + 1, by nlinarith [sq_nonneg (16 * P.Kδ), P.Kδ_pos],
    fun c hc lo hi hlo => ?_⟩⟩
  have hKd := P.Kδ_pos
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hδ0 := UpperE1.delta_pos P hc1
  have hδ1 := UpperE1.delta_lt_quarter P hc
  have hlo0 : 0 < lo := by linarith
  have htau : ∀ x ∈ Icc lo hi, -τ0 < langerTau x := by
    intro x hx
    rcases le_or_gt xiStar x with h | h
    · have : 0 ≤ langerTau x := by
        rcases h.eq_or_lt with he | hl
        · rw [← he, langerTau_xiStar]
        · exact (langerTau_pos_of_gt hl).le
      linarith
    · have := (hnear x (by rw [abs_le]; constructor <;> linarith [hx.1])).1
      linarith [(abs_lt.1 this).1]
  refine ⟨?_, fun x hx => ?_⟩
  · have hτc : ContinuousOn langerTau (Icc lo hi) :=
      (contDiffOn_langerTau 0).continuousOn.mono (fun x hx => lt_of_lt_of_le hlo0 hx.1)
    have hmax : ContinuousOn (fun x => max (-(langerTau x)) 0) (Icc lo hi) := (hτc.neg).sup continuousOn_const
    have hpow : ContinuousOn (fun x => (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ)) (Icc lo hi) :=
      hmax.rpow_const (fun x _ => Or.inr (by norm_num))
    have hpsi : ContinuousOn (fun x => ψ (delta P c) (langerTau x)) (Icc lo hi) :=
      ((hψ _ hδ0 hδ1).1).comp hτc (fun x hx => htau x hx)
    exact (hfc _ hδ0 hδ1 lo hi hlo0).mul
      (Real.continuous_exp.comp_continuousOn (((continuousOn_const.mul hpow).mul hpsi).neg))
  · exact mul_pos (hfp _ hδ0 hδ1 x (lt_of_lt_of_le hlo0 hx.1)) (Real.exp_pos _)

/-- **Uniform positivity window of `Fexact`.**  The radius is absolute (from `langerTau_near_tip`); `c_1` depends on `P`.
Virasoro instance of `fexact_window_unif_of_ext`. -/
theorem fexact_window_unif : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ lo hi : ℝ, xiStar - r1 ≤ lo →
      ContinuousOn (Fexact P c) (Icc lo hi) ∧ ∀ x ∈ Icc lo hi, 0 < Fexact P c x :=
  fexact_window_unif_of_ext (fn := fun δ x => ‖fDelta Gout δ (zetaD (x : ℂ))‖) (ψ := psiDelta) psiDelta_near_zero
    (fun _ hδ0 hδ1 _ _ hlo => continuousOn_fnorm hδ0 hδ1 hlo)
    (fun _ hδ0 hδ1 _ hx => fnorm_pos hδ0 hδ1 hx)

/-- **Uniform `E`-window of `E7`.**  The radius is the minimum of absolute window radii; `c_1` depends on `P`, `ν`. -/
theorem e7_E_window_unif : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∀ (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10),
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < epsPrime P c k) → (∀ k : ℕ, 2 ≤ k → epsPrime P c k ≤ 1 / 8) → ∀ d : ℝ, |d| ≤ 1 / 100 →
      ∀ lo : ℝ, xiStar - r1 ≤ lo → lo ≤ xiStar →
      ∃ E : ℝ → ℝ, Continuous E ∧ (∀ x : ℝ, lo ≤ x → x ≤ xsplit P.toCutoffParams c → E x = Ewin P c d x) ∧
        ∀ x : ℝ, lo ≤ x → x ≤ xsplit P.toCutoffParams c →
        uProf P c d x * Real.exp (c * Lfun x) = prefE7 P c d x * Real.exp (tipE7 c x + E x) := by
  obtain ⟨r1a, hr1a, hr1aξ, tredU⟩ := tred_spec_unif
  obtain ⟨r1b, hr1b, hr1bξ, fexU⟩ := fexact_window_unif
  obtain ⟨r1c, hr1c, hr1cξ, swU⟩ := sigmaHat_window_unif
  obtain ⟨r1m, hr1m, hr1mξ, smU⟩ := sigmaHat_strictMonoOn_unif
  refine ⟨min (min (min r1a r1b) (min r1c r1m)) (xiStar / 8), lt_min (lt_min (lt_min hr1a hr1b) (lt_min hr1c hr1m)) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), fun P hν => ?_⟩
  obtain ⟨c1a, hc1a, hT⟩ := tredU P.toCutoffParams hν
  obtain ⟨c1b, hc1b, hF⟩ := fexU P.toCutoffParams
  obtain ⟨c1c, hc1c, hW⟩ := swU P.toCutoffParams hν
  obtain ⟨c1m, hc1m, hM⟩ := smU P.toCutoffParams hν
  obtain ⟨c1s, hc1s, hS⟩ := sred_spec P hν
  obtain ⟨c1n, hc1n, hnN⟩ := tail_numer_pos P hν
  obtain ⟨c1u, hc1u, hU⟩ := uSite_eq_chart P.toCutoffParams hν
  obtain ⟨c1v, hc1v, hV⟩ := u1_eq_chart P.toCutoffParams
  obtain ⟨rg, hrg, c1g, hc1g, hg⟩ := UpperE1.xsplit_ge P.toCutoffParams hν
  have hKd := P.Kδ_pos
  have hξ := xiStar_pos
  refine ⟨max (max (max (max c1a c1b) (max c1c c1m)) (max c1s c1n)) (max (max c1u c1v) (max c1g ((21 * P.Kδ) ^ 2 + 1))),
    ?_, fun c hc hpos h8 d hd lo hlo hloξ => ?_⟩
  · have := le_max_left c1a c1b
    have := le_max_left (max c1a c1b) (max c1c c1m)
    have := le_max_left (max (max c1a c1b) (max c1c c1m)) (max c1s c1n)
    linarith [le_max_left (max (max (max c1a c1b) (max c1c c1m)) (max c1s c1n)) (max (max c1u c1v) (max c1g ((21 * P.Kδ) ^ 2 + 1))), hc1a]
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hca, hcb⟩, hcc, hcm⟩, hcs, hcn⟩, ⟨hcu, hcv⟩, hcg, hcK⟩ := hc
  have hm0 := min_le_left (min (min r1a r1b) (min r1c r1m)) (xiStar / 8)
  have hm8 := min_le_right (min (min r1a r1b) (min r1c r1m)) (xiStar / 8)
  have hlo_a : xiStar - r1a ≤ lo := le_trans (by linarith [min_le_left (min r1a r1b) (min r1c r1m), min_le_left r1a r1b]) hlo
  have hlo_b : xiStar - r1b ≤ lo := le_trans (by linarith [min_le_left (min r1a r1b) (min r1c r1m), min_le_right r1a r1b]) hlo
  have hlo_c : xiStar - r1c ≤ lo := le_trans (by linarith [min_le_right (min r1a r1b) (min r1c r1m), min_le_left r1c r1m]) hlo
  have hlo_m : xiStar - r1m ≤ lo := le_trans (by linarith [min_le_right (min r1a r1b) (min r1c r1m), min_le_right r1c r1m]) hlo
  have htip : ContinuousOn (tipE7 c) (Icc lo (xsplit P.toCutoffParams c)) :=
    (continuousOn_tipE7 c).mono fun x hx => by
      show 3 * xiStar / 4 < x
      linarith [hx.1]
  have hc1 : 1 < c := by nlinarith [sq_nonneg (21 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  set P0 := P.toCutoffParams with hP0
  set X := xsplit P0 c with hX
  have hlo0 : 0 < lo := by linarith [hr1aξ]
  have hloX : lo ≤ X := by linarith [hg c hcg]
  have hδ0 := delta_pos P0 hc1
  have hδ4 : delta P0 c < 1 / 4 := delta_lt_quarter P0 (by nlinarith [sq_nonneg (21 * P.Kδ), sq_nonneg (16 * P.Kδ)])
  have hδ1 : delta P0 c < 1 / 10 := by
    have h1 := delta_le P0 hc1.le
    have hs : 21 * P.Kδ ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (21 * P.Kδ)])
    have hsp : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
    calc delta P0 c ≤ 2 * P.Kδ / Real.sqrt c := h1
      _ < 1 / 10 := by rw [div_lt_iff₀ hsp]; nlinarith
  obtain ⟨hTc, hTpos, hTid⟩ := hT c hca lo hlo_a hloξ d hd
  obtain ⟨hFc, hFpos⟩ := hF c hcb lo X hlo_b
  obtain ⟨hxs, hder⟩ := hW c hcc
  have hmono := hM c hcm lo hlo_m
  obtain ⟨hN2, hnum⟩ := hnN c hcn hpos
  obtain ⟨hSc, hSpos, hSid⟩ := hS c hcs hpos d hd
  have hu1 := hV c hcv d hd
  set N := Nsplit P0 c with hN
  have hUN : airyZero N = -(kappaComb * sigmaHat P0 c X) := by
    have h1 := hU c hcu N hN2 (by omega)
    have hle : N ≤ Nsplit P0 c := le_refl _
    have h2 : uSite P0 c N = airyZero N := by unfold uSite; simp only [hle, ↓reduceIte]
    rw [← h2, h1]
    simp only [hX, xsplit, hN]
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hlam : 0 < lam c := lam_pos' hc0
  -- continuity of σ̂ on the window
  have hσc : ContinuousOn (sigmaHat P0 c) (Icc lo X) := fun x hx => by
    obtain ⟨dd, hdd, -⟩ := hder x (by linarith [hx.1]) hx.2
    exact hdd.continuousAt.continuousWithinAt
  have hmemI : ∀ x ∈ Icc lo X, x ∈ Icc lo X := fun x hx => hx
  have hWr : ContinuousOn (fun x => Sred P c d (-(kappaComb * sigmaHat P0 c x))) (Icc lo X) :=
    hSc.comp_continuousOn (continuousOn_const.mul hσc).neg
  set A : ℝ := (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) with hA
  set B : ℝ := 4 * π * Real.sqrt kappaComb with hB
  have hApos : 0 < A := by rw [hA]; positivity
  have hBpos : 0 < B := by rw [hB]; have := Real.sqrt_pos.2 hκ; positivity
  set Ee : ℝ → ℝ := fun x => (EeExt (delta P0 c) (x : ℂ)).re with hEe
  have hEec : Continuous Ee := continuous_ee_re hδ0 hδ1
  have hEepos : ∀ x, 0 < Ee x := fun x => (EeExt_real_pos hδ0 hδ4 x).1
  set Num : ℝ → ℝ := fun x => Ee x * Tred P0 c d x * pairProdR P c x * Real.exp (c * Lfun x) with hNum
  set Den : ℝ → ℝ := fun x => A * Real.exp (-(3 / 2 * Ks x)) * B * kappaComb * kappaComb *
    Sred P c d (-(kappaComb * sigmaHat P0 c x)) * Fexact P0 c x with hDen
  have hpair_c := continuous_pairProdR P hc0 (fun k hk => (hpos k hk).le) h8
  have hLc : Continuous (fun x : ℝ => Real.exp (c * Lfun x)) := by unfold Lfun; fun_prop
  have hNumc : ContinuousOn Num (Icc lo X) :=
    ((hEec.continuousOn.mul hTc).mul hpair_c.continuousOn).mul hLc.continuousOn
  have hKsc : ContinuousOn (fun x => Real.exp (-(3 / 2 * Ks x))) (Icc lo X) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_Ks.mono (fun x (hx : x ∈ Icc lo X) => lt_of_lt_of_le hlo0 hx.1))).neg
  have hDenc : ContinuousOn Den (Icc lo X) :=
    (((((continuousOn_const.mul hKsc).mul continuousOn_const).mul continuousOn_const).mul
      continuousOn_const).mul hWr).mul hFc
  have hNumpos : ∀ x ∈ Icc lo X, 0 < Num x := fun x hx =>
    mul_pos (mul_pos (mul_pos (hEepos x) (hTpos x hx)) (pairProdR_pos P hc0 hpos h8 x)) (Real.exp_pos _)
  have hWrpos : ∀ x ∈ Icc lo X, 0 < Sred P c d (-(kappaComb * sigmaHat P0 c x)) := fun x hx => by
    apply hSpos
    have : sigmaHat P0 c x ≤ sigmaHat P0 c X := hmono.monotoneOn hx ⟨hloX, le_rfl⟩ hx.2
    rw [hUN]
    nlinarith only [this, hκ]
  have hDenpos : ∀ x ∈ Icc lo X, 0 < Den x := fun x hx =>
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hApos (Real.exp_pos _)) hBpos) hκ) hκ)
      (hWrpos x hx)) (hFpos x hx)
  set Elog : ℝ → ℝ := fun x => Real.log (Num x / Den x) - tipE7 c x with hElog
  have hElogc : ContinuousOn Elog (Icc lo X) :=
    ((hNumc.div hDenc (fun x hx => (hDenpos x hx).ne')).log
      (fun x hx => (div_pos (hNumpos x hx) (hDenpos x hx)).ne')).sub htip
  set cl : ℝ → ℝ := fun x => max lo (min x X) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclmem : ∀ x, cl x ∈ Icc lo X := fun x => ⟨le_max_left _ _, max_le hloX (min_le_right _ _)⟩
  have hcx' : ∀ x, lo ≤ x → x ≤ X → cl x = x := fun x hx1 hx2 => by
    simp only [hcl, min_eq_left hx2, max_eq_right hx1]
  refine ⟨fun x => Elog (cl x), hElogc.comp_continuous hclc hclmem, fun x hx1 hx2 => ?_, fun x hx1 hx2 => ?_⟩
  · show Elog (cl x) = Ewin P c d x
    rw [hcx' x hx1 hx2]
    rfl
  have hxI : x ∈ Icc lo X := ⟨hx1, hx2⟩
  have hcx : cl x = x := hcx' x hx1 hx2
  show uProf P c d x * Real.exp (c * Lfun x) = prefE7 P c d x * Real.exp (tipE7 c x + Elog (cl x))
  rw [hcx]
  have h1 : tipE7 c x + Elog x = Real.log (Num x / Den x) := by simp only [hElog]; ring
  rw [h1, Real.exp_log (div_pos (hNumpos x hxI) (hDenpos x hxI))]
  obtain ⟨-, hu⟩ := BD_real P hc0 d (fun k hk => (hpos k hk).le) h8 x
  rw [hu, hTid x hxI]
  have hw : (Wtip P c d ((-(kappaComb * sigmaHat P0 c x) : ℝ) : ℂ)).re =
      kappaComb * (sigmaHat P0 c x - sigmaHat P0 c (chi1 P0 c d)) *
        Sred P c d (-(kappaComb * sigmaHat P0 c x)) := by
    have := hSid (-(kappaComb * sigmaHat P0 c x))
    unfold wReal at this
    rw [this, hu1]; ring
  unfold prefE7
  rw [hw]
  have hDne : Den x ≠ 0 := (hDenpos x hxI).ne'
  calc Ee x * ((sigmaHat P0 c x - sigmaHat P0 c (chi1 P0 c d)) * Tred P0 c d x * pairProdR P c x) *
        Real.exp (c * Lfun x)
      = (sigmaHat P0 c x - sigmaHat P0 c (chi1 P0 c d)) * Num x := by simp only [hNum]; ring
    _ = (sigmaHat P0 c x - sigmaHat P0 c (chi1 P0 c d)) * Den x * (Num x / Den x) := by field_simp
    _ = _ := by simp only [hDen]; ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_strictMonoOn_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_strictMonoOn_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tred_spec_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tred_spec_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.fexact_window_unif_of_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fexact_window_unif_of_ext

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.fexact_window_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fexact_window_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_E_window_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_E_window_unif

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Uniform strict monotonicity of `σ̂` on a window.**  The radius is absolute (from `sigmaHat_window_unif`). -/
theorem sigmaHat_strictMonoOn_unifOf (D : OuterTipDatum) : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 →
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ lo : ℝ, xiStar - r1 ≤ lo →
      StrictMonoOn (sigmaHatOf D P c) (Icc lo (xsplitOf D P c)) := by
  obtain ⟨r1, hr1, hr1ξ, swU⟩ := sigmaHat_window_unifOf D
  refine ⟨r1, hr1, hr1ξ, fun P hν => ?_⟩
  obtain ⟨c1, hc1, h⟩ := swU P hν
  refine ⟨c1, hc1, fun c hc lo hlo => ?_⟩
  obtain ⟨-, hd⟩ := h c hc
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · intro x hx
    obtain ⟨d, hdx, -⟩ := hd x (by linarith [hx.1]) hx.2
    exact hdx.continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨d, hdx, hd0⟩ := hd x (by linarith [hx.1]) hx.2.le
    rw [hdx.deriv]; exact hd0



/-- **Uniform `Tred` window.**  The radius is `min r1 r1'` of the absolute `σ̂` windows; `c_1` depends on `P`. -/
theorem tred_spec_unifOf (D : OuterTipDatum) : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 →
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ lo : ℝ, xiStar - r1 ≤ lo → lo ≤ xiStar →
      ∀ d : ℝ, |d| ≤ 1 / 100 →
        ContinuousOn (TredOf D P c d) (Icc lo (xsplitOf D P c)) ∧ (∀ x ∈ Icc lo (xsplitOf D P c), 0 < TredOf D P c d x) ∧
        ∀ x ∈ Icc lo (xsplitOf D P c),
          firstFacOf D P c d x = (sigmaHatOf D P c x - sigmaHatOf D P c (chi1Of D P c d)) * TredOf D P c d x := by
  obtain ⟨r1, hr1, hr1ξ, swU⟩ := sigmaHat_window_unifOf D
  obtain ⟨r1', hr1', hr1ξ', smU⟩ := sigmaHat_strictMonoOn_unifOf D
  refine ⟨min r1 r1', lt_min hr1 hr1', lt_of_le_of_lt (min_le_left _ _) hr1ξ, fun P hν => ?_⟩
  obtain ⟨c1a, hc1a, hw⟩ := swU P hν
  obtain ⟨c1b, hc1b, hm⟩ := smU P hν
  obtain ⟨rg, hrg, c1e, hc1e, hge⟩ := xsplit_geOf D P hν
  obtain ⟨Q, c1c, hQ, hc1c, hcl⟩ := UpperE6.chi1Of_close D P
  obtain ⟨c1d, hc1d, hlam⟩ := UpperE1.lam_le_of_large (ε := rg / (Q + 1)) (by positivity)
  refine ⟨max (max (max c1a c1b) (max c1c c1d)) c1e, ?_, fun c hc lo hlo hloξ d hd => ?_⟩
  · have := le_max_left c1a c1b
    have := le_max_left (max c1a c1b) (max c1c c1d)
    linarith [le_max_left (max (max c1a c1b) (max c1c c1d)) c1e]
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hca, hcb⟩, hcc, hcd⟩, hce⟩ := hc
  have hc0 : 0 < c := by linarith
  have hlo1 : xiStar - r1 ≤ lo := le_trans (by linarith [min_le_left r1 r1']) hlo
  have hlo2 : xiStar - r1' ≤ lo := le_trans (by linarith [min_le_right r1 r1']) hlo
  have hlop : 0 < lo := by linarith [min_le_left r1 r1', xiStar_pos]
  obtain ⟨-, hd1⟩ := hw c hca
  have hmono := hm c hcb lo hlo2
  obtain ⟨hξa, hQa⟩ := hcl c hcc d hd
  have hlamc := hlam c hcd
  have hQl : Q * lam c ≤ rg := by
    have h1 : lam c * (Q + 1) ≤ rg := by
      have := mul_le_mul_of_nonneg_right hlamc (show (0 : ℝ) ≤ Q + 1 by linarith)
      rwa [div_mul_cancel₀ _ (by linarith : Q + 1 ≠ 0)] at this
    nlinarith only [h1, lam_pos' hc0, hQ]
  have hasp : chi1Of D P c d ≤ xsplitOf D P c := by linarith [hge c hce]
  set a := chi1Of D P c d with ha
  have haW : a ∈ Icc lo (xsplitOf D P c) := ⟨by linarith, hasp⟩
  obtain ⟨da, hda, hda0⟩ := hd1 a (by linarith) hasp
  have hDpos : ∀ x ∈ Icc lo (xsplitOf D P c), 0 < dslope (sigmaHatOf D P c) a x := fun x hx =>
    dslope_pos_of_strictMonoOn hmono haW hx hda hda0
  have hApos : ∀ x : ℝ, 0 < dslope (tanhShift a) a x := fun x => dslope_tanhShift_pos
  have hTpos : ∀ x ∈ Icc lo (xsplitOf D P c), 0 < Real.tanh (π * (x + a) / 2) := fun x hx =>
    tanh_sign (by nlinarith [Real.pi_pos, hx.1])
  have hcg : Continuous (tanhShift a) := by
    unfold tanhShift; exact continuous_tanh'.comp (by fun_prop)
  have hcσ : ∀ x ∈ Icc lo (xsplitOf D P c), ContinuousWithinAt (sigmaHatOf D P c) (Icc lo (xsplitOf D P c)) x := by
    intro x hx
    obtain ⟨dx, hdx, -⟩ := hd1 x (by linarith [hx.1]) hx.2
    exact hdx.continuousAt.continuousWithinAt
  have hcD : ContinuousOn (dslope (sigmaHatOf D P c) a) (Icc lo (xsplitOf D P c)) := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa
      exact ((continuousAt_dslope_same).2 hda.differentiableAt).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hxa).2 (hcσ x hx)
  have hcA : ContinuousOn (dslope (tanhShift a) a) (Icc lo (xsplitOf D P c)) := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa
      exact ((continuousAt_dslope_same).2 (hasDerivAt_tanhShift a).differentiableAt).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hxa).2 hcg.continuousWithinAt
  have hcT : ContinuousOn (fun x : ℝ => Real.tanh (π * (x + a) / 2)) (Icc lo (xsplitOf D P c)) :=
    (continuous_tanh'.comp (by fun_prop)).continuousOn
  refine ⟨(hcA.mul hcT).div hcD (fun x hx => (hDpos x hx).ne'), fun x hx => ?_, fun x hx => ?_⟩
  · unfold TredOf; exact div_pos (mul_pos (hApos x) (hTpos x hx)) (hDpos x hx)
  · have h1 := sub_smul_dslope (tanhShift a) a x
    have h2 := sub_smul_dslope (sigmaHatOf D P c) a x
    simp only [smul_eq_mul] at h1 h2
    have h0 : tanhShift a a = 0 := by unfold tanhShift; simp
    rw [h0, sub_zero] at h1
    unfold firstFacOf TredOf
    have hD := (hDpos x hx).ne'
    rw [← h2]
    have : Real.tanh (π * (x - a) / 2) = tanhShift a x := rfl
    rw [this, ← h1, ← ha]
    field_simp



/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_strictMonoOn_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_strictMonoOn_unifOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tred_spec_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tred_spec_unifOf

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Uniform positivity window of `FexactOf D`**: the radius is absolute and `c_1` depends on `P`.  Instance of
`fexact_window_unif_of_ext` (the datum fields `hfDelta_cont`, `hEeExt_modulus_lobe` through `continuousOn_fnormOf`, `fnorm_posOf`;
`E0Of` is `UpperE0.e0Of`). -/
theorem fexact_window_unifOf (D : UpperDatum) : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ lo hi : ℝ, xiStar - r1 ≤ lo →
      ContinuousOn (UpperE10.FexactOf D.toOuterTipDatum P c) (Icc lo hi) ∧
        ∀ x ∈ Icc lo hi, 0 < UpperE10.FexactOf D.toOuterTipDatum P c x :=
  fexact_window_unif_of_ext (fn := fun δ x => ‖fDelta D.Gout δ (zetaD (x : ℂ))‖)
    (ψ := UpperE0.psiDeltaOf D.toOuterTipDatum)
    (psiDeltaOf_near_zero D.toOuterTipDatum (UpperE0.e0Of D.toOuterTipDatum))
    (fun _ hδ0 hδ1 _ _ hlo => continuousOn_fnormOf D hδ0 hδ1 hlo)
    (fun _ hδ0 hδ1 _ hx => fnorm_posOf D hδ0 hδ1 hx)

/-- **Uniform `E`-window of `E7`.**  The radius is the minimum of absolute window radii; `c_1` depends on `P`, `ν`. -/
theorem e7_E_window_unifOf (D : UpperDatum) : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∀ (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10),
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < epsPrimeOf D P c k) → (∀ k : ℕ, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8) → ∀ d : ℝ, |d| ≤ 1 / 100 →
      ∀ lo : ℝ, xiStar - r1 ≤ lo → lo ≤ xiStar →
      ∃ E : ℝ → ℝ, Continuous E ∧ (∀ x : ℝ, lo ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → E x = EwinOf D P c d x) ∧
        ∀ x : ℝ, lo ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
        uProfOf D P c d x * Real.exp (c * Lfun x) = prefE7Of D P c d x * Real.exp (tipE7 c x + E x) := by
  obtain ⟨r1a, hr1a, hr1aξ, tredU⟩ := tred_spec_unifOf D.toOuterTipDatum
  obtain ⟨r1b, hr1b, hr1bξ, fexU⟩ := fexact_window_unifOf D
  obtain ⟨r1c, hr1c, hr1cξ, swU⟩ := sigmaHat_window_unifOf D.toOuterTipDatum
  obtain ⟨r1m, hr1m, hr1mξ, smU⟩ := sigmaHat_strictMonoOn_unifOf D.toOuterTipDatum
  refine ⟨min (min (min r1a r1b) (min r1c r1m)) (xiStar / 8), lt_min (lt_min (lt_min hr1a hr1b) (lt_min hr1c hr1m)) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), fun P hν => ?_⟩
  obtain ⟨c1a, hc1a, hT⟩ := tredU P.toCutoffParams hν
  obtain ⟨c1b, hc1b, hF⟩ := fexU P.toCutoffParams
  obtain ⟨c1c, hc1c, hW⟩ := swU P.toCutoffParams hν
  obtain ⟨c1m, hc1m, hM⟩ := smU P.toCutoffParams hν
  obtain ⟨c1s, hc1s, hS⟩ := sred_specOf D P hν
  obtain ⟨c1n, hc1n, hnN⟩ := tail_numer_posOf D P hν
  obtain ⟨c1u, hc1u, hU⟩ := uSiteOf_eq_chart D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨c1v, hc1v, hV⟩ := u1Of_eq_chart D.toOuterTipDatum P.toCutoffParams
  obtain ⟨rg, hrg, c1g, hc1g, hg⟩ := UpperE1.xsplit_geOf D.toOuterTipDatum P.toCutoffParams hν
  have hKd := P.Kδ_pos
  have hξ := xiStar_pos
  refine ⟨max (max (max (max c1a c1b) (max c1c c1m)) (max c1s c1n)) (max (max c1u c1v) (max c1g ((21 * P.Kδ) ^ 2 + 1))),
    ?_, fun c hc hpos h8 d hd lo hlo hloξ => ?_⟩
  · have := le_max_left c1a c1b
    have := le_max_left (max c1a c1b) (max c1c c1m)
    have := le_max_left (max (max c1a c1b) (max c1c c1m)) (max c1s c1n)
    linarith [le_max_left (max (max (max c1a c1b) (max c1c c1m)) (max c1s c1n)) (max (max c1u c1v) (max c1g ((21 * P.Kδ) ^ 2 + 1))), hc1a]
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hca, hcb⟩, hcc, hcm⟩, hcs, hcn⟩, ⟨hcu, hcv⟩, hcg, hcK⟩ := hc
  have hm0 := min_le_left (min (min r1a r1b) (min r1c r1m)) (xiStar / 8)
  have hm8 := min_le_right (min (min r1a r1b) (min r1c r1m)) (xiStar / 8)
  have hlo_a : xiStar - r1a ≤ lo := le_trans (by linarith [min_le_left (min r1a r1b) (min r1c r1m), min_le_left r1a r1b]) hlo
  have hlo_b : xiStar - r1b ≤ lo := le_trans (by linarith [min_le_left (min r1a r1b) (min r1c r1m), min_le_right r1a r1b]) hlo
  have hlo_c : xiStar - r1c ≤ lo := le_trans (by linarith [min_le_right (min r1a r1b) (min r1c r1m), min_le_left r1c r1m]) hlo
  have hlo_m : xiStar - r1m ≤ lo := le_trans (by linarith [min_le_right (min r1a r1b) (min r1c r1m), min_le_right r1c r1m]) hlo
  have htip : ContinuousOn (tipE7 c) (Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) :=
    (continuousOn_tipE7 c).mono fun x hx => by
      show 3 * xiStar / 4 < x
      linarith [hx.1]
  have hc1 : 1 < c := by nlinarith [sq_nonneg (21 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  set P0 := P.toCutoffParams with hP0
  set X := xsplitOf D.toOuterTipDatum P0 c with hX
  have hlo0 : 0 < lo := by linarith [hr1aξ]
  have hloX : lo ≤ X := by linarith [hg c hcg]
  have hδ0 := delta_pos P0 hc1
  have hδ4 : delta P0 c < 1 / 4 := delta_lt_quarter P0 (by nlinarith [sq_nonneg (21 * P.Kδ), sq_nonneg (16 * P.Kδ)])
  have hδ1 : delta P0 c < 1 / 10 := by
    have h1 := delta_le P0 hc1.le
    have hs : 21 * P.Kδ ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (21 * P.Kδ)])
    have hsp : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
    calc delta P0 c ≤ 2 * P.Kδ / Real.sqrt c := h1
      _ < 1 / 10 := by rw [div_lt_iff₀ hsp]; nlinarith
  obtain ⟨hTc, hTpos, hTid⟩ := hT c hca lo hlo_a hloξ d hd
  obtain ⟨hFc, hFpos⟩ := hF c hcb lo X hlo_b
  obtain ⟨hxs, hder⟩ := hW c hcc
  have hmono := hM c hcm lo hlo_m
  obtain ⟨hN2, hnum⟩ := hnN c hcn hpos
  obtain ⟨hSc, hSpos, hSid⟩ := hS c hcs hpos d hd
  have hu1 := hV c hcv d hd
  set N := Nsplit P0 c with hN
  have hUN : airyZero N = -(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c X) := by
    have h1 := hU c hcu N hN2 (by omega)
    have hle : N ≤ Nsplit P0 c := le_refl _
    have h2 : UpperE8.uSiteOf D.toOuterTipDatum P0 c N = airyZero N := by unfold UpperE8.uSiteOf; simp only [hle, ↓reduceIte]
    rw [← h2, h1]
    simp only [hX, xsplitOf, hN]
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hlam : 0 < lam c := lam_pos' hc0
  -- continuity of σ̂ on the window
  have hσc : ContinuousOn (sigmaHatOf D.toOuterTipDatum P0 c) (Icc lo X) := fun x hx => by
    obtain ⟨dd, hdd, -⟩ := hder x (by linarith [hx.1]) hx.2
    exact hdd.continuousAt.continuousWithinAt
  have hmemI : ∀ x ∈ Icc lo X, x ∈ Icc lo X := fun x hx => hx
  have hWr : ContinuousOn (fun x => SredOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x))) (Icc lo X) :=
    hSc.comp_continuousOn (continuousOn_const.mul hσc).neg
  set A : ℝ := (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) with hA
  set B : ℝ := 4 * π * Real.sqrt kappaComb with hB
  have hApos : 0 < A := by rw [hA]; positivity
  have hBpos : 0 < B := by rw [hB]; have := Real.sqrt_pos.2 hκ; positivity
  set Ee : ℝ → ℝ := fun x => (D.EeExt (delta P0 c) (x : ℂ)).re with hEe
  have hEec : Continuous Ee := continuous_ee_reOf D hδ0 hδ1
  have hEepos : ∀ x, 0 < Ee x := fun x => (D.hEeExt_real hδ0 hδ4 x).1
  set Num : ℝ → ℝ := fun x => Ee x * TredOf D.toOuterTipDatum P0 c d x * pairProdROf D P c x * Real.exp (c * Lfun x) with hNum
  set Den : ℝ → ℝ := fun x => A * Real.exp (-(3 / 2 * Ks x)) * B * kappaComb * kappaComb *
    SredOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)) * UpperE10.FexactOf D.toOuterTipDatum P0 c x with hDen
  have hpair_c := continuous_pairProdROf D P hc0 (fun k hk => (hpos k hk).le) h8
  have hLc : Continuous (fun x : ℝ => Real.exp (c * Lfun x)) := by unfold Lfun; fun_prop
  have hNumc : ContinuousOn Num (Icc lo X) :=
    ((hEec.continuousOn.mul hTc).mul hpair_c.continuousOn).mul hLc.continuousOn
  have hKsc : ContinuousOn (fun x => Real.exp (-(3 / 2 * Ks x))) (Icc lo X) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_Ks.mono (fun x (hx : x ∈ Icc lo X) => lt_of_lt_of_le hlo0 hx.1))).neg
  have hDenc : ContinuousOn Den (Icc lo X) :=
    (((((continuousOn_const.mul hKsc).mul continuousOn_const).mul continuousOn_const).mul
      continuousOn_const).mul hWr).mul hFc
  have hNumpos : ∀ x ∈ Icc lo X, 0 < Num x := fun x hx =>
    mul_pos (mul_pos (mul_pos (hEepos x) (hTpos x hx)) (pairProdROf_pos D P hc0 hpos h8 x)) (Real.exp_pos _)
  have hWrpos : ∀ x ∈ Icc lo X, 0 < SredOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)) := fun x hx => by
    apply hSpos
    have : sigmaHatOf D.toOuterTipDatum P0 c x ≤ sigmaHatOf D.toOuterTipDatum P0 c X := hmono.monotoneOn hx ⟨hloX, le_rfl⟩ hx.2
    rw [hUN]
    nlinarith only [this, hκ]
  have hDenpos : ∀ x ∈ Icc lo X, 0 < Den x := fun x hx =>
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hApos (Real.exp_pos _)) hBpos) hκ) hκ)
      (hWrpos x hx)) (hFpos x hx)
  set Elog : ℝ → ℝ := fun x => Real.log (Num x / Den x) - tipE7 c x with hElog
  have hElogc : ContinuousOn Elog (Icc lo X) :=
    ((hNumc.div hDenc (fun x hx => (hDenpos x hx).ne')).log
      (fun x hx => (div_pos (hNumpos x hx) (hDenpos x hx)).ne')).sub htip
  set cl : ℝ → ℝ := fun x => max lo (min x X) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclmem : ∀ x, cl x ∈ Icc lo X := fun x => ⟨le_max_left _ _, max_le hloX (min_le_right _ _)⟩
  have hcx' : ∀ x, lo ≤ x → x ≤ X → cl x = x := fun x hx1 hx2 => by
    simp only [hcl, min_eq_left hx2, max_eq_right hx1]
  refine ⟨fun x => Elog (cl x), hElogc.comp_continuous hclc hclmem, fun x hx1 hx2 => ?_, fun x hx1 hx2 => ?_⟩
  · show Elog (cl x) = EwinOf D P c d x
    rw [hcx' x hx1 hx2]
    rfl
  have hxI : x ∈ Icc lo X := ⟨hx1, hx2⟩
  have hcx : cl x = x := hcx' x hx1 hx2
  show uProfOf D P c d x * Real.exp (c * Lfun x) = prefE7Of D P c d x * Real.exp (tipE7 c x + Elog (cl x))
  rw [hcx]
  have h1 : tipE7 c x + Elog x = Real.log (Num x / Den x) := by simp only [hElog]; ring
  rw [h1, Real.exp_log (div_pos (hNumpos x hxI) (hDenpos x hxI))]
  obtain ⟨-, hu⟩ := BD_realOf D P hc0 d (fun k hk => (hpos k hk).le) h8 x
  rw [hu, hTid x hxI]
  have hw : (UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x) : ℝ) : ℂ)).re =
      kappaComb * (sigmaHatOf D.toOuterTipDatum P0 c x - sigmaHatOf D.toOuterTipDatum P0 c (chi1Of D.toOuterTipDatum P0 c d)) *
        SredOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)) := by
    have := hSid (-(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x))
    unfold wRealOf at this
    rw [this, hu1]; ring
  unfold prefE7Of
  rw [hw]
  have hDne : Den x ≠ 0 := (hDenpos x hxI).ne'
  calc Ee x * ((sigmaHatOf D.toOuterTipDatum P0 c x - sigmaHatOf D.toOuterTipDatum P0 c (chi1Of D.toOuterTipDatum P0 c d)) * TredOf D.toOuterTipDatum P0 c d x * pairProdROf D P c x) *
        Real.exp (c * Lfun x)
      = (sigmaHatOf D.toOuterTipDatum P0 c x - sigmaHatOf D.toOuterTipDatum P0 c (chi1Of D.toOuterTipDatum P0 c d)) * Num x := by simp only [hNum]; ring
    _ = (sigmaHatOf D.toOuterTipDatum P0 c x - sigmaHatOf D.toOuterTipDatum P0 c (chi1Of D.toOuterTipDatum P0 c d)) * Den x * (Num x / Den x) := by field_simp
    _ = _ := by simp only [hDen]; ring



/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_E_window_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_E_window_unifOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
