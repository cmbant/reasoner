module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordSoft
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkPhasesPC
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkLocalOmod
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkLocalEta

/-!
# Paper J, Phase II (WP3b, Part 1): Hestenes extension, oscillatory model action, and the scalar implicit equation at a turning point / collision

Source: Paper J `app_smooth.tex` Sections `sec:smo-swc` (`eq:smo-SWC.4`--`eq:smo-SWC.15`) and
`sec:smo-rsw` (`eq:smo-RS.2`--`eq:smo-RS.8`, `lem:smo-refl`).

Items 1–2 are in `WeberCoordBulkLocalOmod.lean` and item 3 in `WeberCoordBulkLocalEta.lean`, both
imported here; this file proves the headline `local_weber_coord_eq_action`. Together the three files
provide the local analytic machinery for the bulk Weber–Langer coordinate `Y(u; X)`
through simple turning points and hard-edge collisions (`X = B_0(0)`):
1. `hestenes4`: explicit 5-point Hestenes `C^4` reflection extension past `u = 0` (`lem:smo-refl`).
2. `Omod`: the oscillatory model action `int_z^{2 sqrt u} sqrt(u - t^2 / 4) dt`, its derivatives,
   strict monotonicity, and unique inversion `existsUnique_Omod_eq`.
3. The scalar implicit equation `eq:smo-SWC.15`:
   `Lfun x ρ η = Rfun q ustar ρ x`, where `Hfac x ρ y = 4 - 4 ρ y - x y^2`,
   `Lfun x ρ η = (1/2) int_0^η sqrt(Hfac x ρ y) dy`, and
   `Rfun q ustar ρ x = 2 int_0^1 t^2 Dfun q ustar ρ (t^2 x) dt`.
   We prove the exact identities at `x = 0` (`etaStar`), the `(x ∂_x + 3/2)` differential
   identities, `ContDiffOn ℝ 3` of `Lfun` and `Rfun` via `ContDiffOn.parametric_integral`,
   and that any `C^1` solution `η` produces `Z_loc(u) = 2 ρ + (u - u_*) η(u - u_*)` satisfying
   both `matchO` (`u ≥ u_*`) and `matchF` (`0 < u ≤ u_*`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting

/-- **Local Langer equation implies matched actions** (`app_smooth.tex` Section `sec:smo-swc`,
Proof of Lemma `lem:cha-weber-coord`): if `η` is `C^1` on an open interval `I ∋ 0` and solves
`Lfun x ρ (η x) = Rfun q ustar ρ x` on `I` with `Hfac x ρ y > 0` on the integration segments
from `0` to `η x` and `qHadamard q ustar x`, then `Z_loc(u) = 2 ρ + (u - u_*) η(u - u_*)`
satisfies:
1. `4 u - Z_loc(u)^2 = (u - u_*) * Hfac (u - u_*) ρ (η (u - u_*))`;
2. On `u_* ≤ u` (`u - u_* ∈ I`), `Omod u (Z_loc u) = Omod u_* (2 ρ) + ∫ s in u_*..u, Real.arccos (q s / (2 * Real.sqrt s))`;
3. On `0 < u ≤ u_*` (`u - u_* ∈ I`, `ε ∈ {-1, 1}` with `ε * ρ > 0`),
   `Fmod u (ε * Z_loc u) = ∫ s in u..u_*, arccoshR (ε * q s / (2 * Real.sqrt s))`. -/
theorem local_weber_coord_eq_action {q η : ℝ → ℝ} {ustar ρ : ℝ} {I : Set ℝ}
    (hustar : ustar = ρ ^ 2) (hqu : q ustar = 2 * ρ)
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (h0I : (0 : ℝ) ∈ I)
    (hq_cd : ContDiffOn ℝ 2 q ((fun x => ustar + x) '' I))
    (hη_cd : ContDiffOn ℝ 1 η I)
    (hH_η : ∀ x ∈ I, ∀ y ∈ uIcc 0 (η x), 0 < Hfac x ρ y)
    (hH_q : ∀ x ∈ I, ∀ y ∈ uIcc 0 (qHadamard q ustar x), 0 < Hfac x ρ y)
    (hsol : ∀ x ∈ I, Lfun x ρ (η x) = Rfun q ustar ρ x) :
    let Z : ℝ → ℝ := fun u => 2 * ρ + (u - ustar) * η (u - ustar)
    (∀ u, 4 * u - Z u ^ 2 = (u - ustar) * Hfac (u - ustar) ρ (η (u - ustar))) ∧
    (∀ u, ustar ≤ u → u - ustar ∈ I →
      |Z u| ≤ 2 * Real.sqrt u ∧
      Omod u (Z u) = Omod ustar (2 * ρ) + ∫ s in ustar..u, Real.arccos (q s / (2 * Real.sqrt s))) ∧
    (∀ ε : ℝ, (ε = 1 ∨ ε = -1) → 0 < ε * ρ →
      ∀ u, 0 < u → u ≤ ustar → u - ustar ∈ I →
        2 * Real.sqrt u ≤ ε * Z u ∧
        Fmod u (ε * Z u) = ∫ s in u..ustar, arccoshR (ε * q s / (2 * Real.sqrt s))) := by
  intro Z
  -- 1. Factorisation
  have hfac : ∀ u, 4 * u - Z u ^ 2 = (u - ustar) * Hfac (u - ustar) ρ (η (u - ustar)) := by
    intro u
    have h := turn_factor_eq ρ (u - ustar) (η (u - ustar))
    have hu : ρ ^ 2 + (u - ustar) = u := by rw [← hustar]; ring
    simpa only [Z, hu] using h
  -- Auxiliary: `Dfun q ustar ρ` is `C^1` on `I`
  have hI_img_open : IsOpen ((fun x => ustar + x) '' I) := by
    have : (fun x => ustar + x) '' I = (fun u => u - ustar) ⁻¹' I := by
      ext u
      exact ⟨fun ⟨x, hx, he⟩ => by simpa [← he] using hx, fun hu => ⟨u - ustar, hu, by ring⟩⟩
    rw [this]; exact hI_open.preimage (continuous_id.sub continuous_const)
  have hq_deriv : ∀ u ∈ (fun x => ustar + x) '' I, HasDerivAt q (deriv q u) u := fun u hu =>
    ((hq_cd.differentiableOn (by norm_num) u hu).differentiableAt (hI_img_open.mem_nhds hu)).hasDerivAt
  have hq'_cd : ContDiffOn ℝ 1 (deriv q) ((fun x => ustar + x) '' I) := by
    have h2 : ContDiffOn ℝ ((1 : ℕ∞) + 1) q ((fun x => ustar + x) '' I) := hq_cd
    exact ((contDiffOn_succ_iff_derivWithin hI_img_open.uniqueDiffOn).mp h2).2.2.congr
      (fun u hu => (derivWithin_of_isOpen hI_img_open hu).symm)
  have hq1_cd : ContDiffOn ℝ 1 (qHadamard q ustar) I := by
    have hrew : qHadamard q ustar = fun x => ∫ t in Ioc (0 : ℝ) 1, deriv q (ustar + t * x) := by
      ext x; unfold qHadamard; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [hrew]
    refine ContDiffOn.parametric_integral hI_open isCompact_Icc Ioc_subset_Icc_self ?_ (by simp)
    refine hq'_cd.comp (contDiffOn_const.add (contDiffOn_snd.mul contDiffOn_fst)) ?_
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    refine ⟨t * x, ?_, rfl⟩
    have hconv := hI_conv h0I hx (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
    simpa [smul_eq_mul] using hconv
  have hD_cd : ContDiffOn ℝ 1 (Dfun q ustar ρ) I := by
    have hrew : Dfun q ustar ρ = fun x => qHadamard q ustar x *
        ∫ s in Ioc (0 : ℝ) 1, 1 / Real.sqrt (Hfac x ρ (s * qHadamard q ustar x)) := by
      ext x; unfold Dfun; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [hrew]
    refine hq1_cd.mul (ContDiffOn.parametric_integral hI_open isCompact_Icc Ioc_subset_Icc_self ?_ (by simp))
    have hH_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => Hfac p.1 ρ (p.2 * qHadamard q ustar p.1)) (I ×ˢ Icc 0 1) := by
      unfold Hfac
      have hq1p : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => qHadamard q ustar p.1) (I ×ˢ Icc 0 1) :=
        hq1_cd.comp contDiffOn_fst (fun p hp => hp.1)
      exact (contDiffOn_const.sub ((contDiffOn_const.mul (contDiffOn_snd.mul hq1p)))).sub
        (contDiffOn_fst.mul ((contDiffOn_snd.mul hq1p).pow 2))
    have hH_pos : ∀ p ∈ I ×ˢ Icc (0 : ℝ) 1, 0 < Hfac p.1 ρ (p.2 * qHadamard q ustar p.1) := by
      rintro ⟨x, s⟩ ⟨hx, hs⟩
      apply hH_q x hx
      rcases le_total 0 (qHadamard q ustar x) with h | h
      · rw [uIcc_of_le h]; exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      · rw [uIcc_of_ge h]; exact ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
    exact contDiffOn_const.div (hH_cd.sqrt (fun p hp => (hH_pos p hp).ne'))
      (fun p hp => (Real.sqrt_pos.mpr (hH_pos p hp)).ne')
  -- Key ODE identity on `I`: `(1/2) sqrt(H(x, ρ, η x)) * Z'(u) = ∫_{η x}^{q_1 x} H(x, ρ, y)^{-1/2} dy`
  have hLanger_ode : ∀ x ∈ I,
      (1 / 2) * Real.sqrt (Hfac x ρ (η x)) * (η x + x * deriv η x) =
        ∫ y in (η x)..(qHadamard q ustar x), 1 / Real.sqrt (Hfac x ρ y) := by
    intro x hx
    have hηd : HasDerivAt η (deriv η x) x :=
      ((hη_cd.differentiableOn one_ne_zero x hx).differentiableAt (hI_open.mem_nhds hx)).hasDerivAt
    have ⟨hLd, hLeul⟩ := euler_op_Lfun rfl hηd (hH_η x hx)
    have hsub_uIcc : uIcc 0 x ⊆ I := hI_conv.ordConnected.uIcc_subset h0I hx
    have ⟨hRd, hReul⟩ := euler_op_Rfun hI_open hsub_uIcc hD_cd
    have hev : (fun s => Lfun s ρ (η s)) =ᶠ[𝓝 x] (fun s => Rfun q ustar ρ s) := by
      filter_upwards [hI_open.mem_nhds hx] with s hs
      exact hsol s hs
    have hderiv_eq : ((1 / 2) * ∫ y in (0 : ℝ)..(η x), -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y))) +
        ((1 / 2) * Real.sqrt (Hfac x ρ (η x))) * deriv η x =
        2 * ∫ t in (0 : ℝ)..1, t ^ 4 * deriv (Dfun q ustar ρ) (t ^ 2 * x) :=
      (hLd.congr_of_eventuallyEq hev.symm).unique hRd
    have hval_eq : Lfun x ρ (η x) = Rfun q ustar ρ x := hsol x hx
    have hD_eq : (1 / 2) * Real.sqrt (Hfac x ρ (η x)) * (η x + x * deriv η x) +
        ∫ y in (0 : ℝ)..(η x), 1 / Real.sqrt (Hfac x ρ y) = Dfun q ustar ρ x := by
      unfold Rfun at hval_eq
      rw [hderiv_eq, hval_eq] at hLeul
      linarith only [hLeul, hReul]
    rw [Dfun_eq_integral] at hD_eq
    have hint1 : IntervalIntegrable (fun y => 1 / Real.sqrt (Hfac x ρ y)) volume 0 (η x) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
      intro y hy; exact (Real.sqrt_pos.mpr (hH_η x hx y hy)).ne'
    have hint2 : IntervalIntegrable (fun y => 1 / Real.sqrt (Hfac x ρ y)) volume (η x) (qHadamard q ustar x) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
      intro y hy
      have hmem : y ∈ uIcc 0 (η x) ∪ uIcc 0 (qHadamard q ustar x) := by
        rcases le_total 0 y with hy0 | hy0
        · rcases le_total (η x) (qHadamard q ustar x) with hle | hle
          · rw [uIcc_of_le hle] at hy
            exact Or.inr (by rw [uIcc_of_le (le_trans hy0 hy.2)]; exact ⟨hy0, hy.2⟩)
          · rw [uIcc_of_ge hle] at hy
            exact Or.inl (by rw [uIcc_of_le (le_trans hy0 hy.2)]; exact ⟨hy0, hy.2⟩)
        · rcases le_total (η x) (qHadamard q ustar x) with hle | hle
          · rw [uIcc_of_le hle] at hy
            exact Or.inl (by rw [uIcc_of_ge (le_trans hy.1 hy0)]; exact ⟨hy.1, hy0⟩)
          · rw [uIcc_of_ge hle] at hy
            exact Or.inr (by rw [uIcc_of_ge (le_trans hy.1 hy0)]; exact ⟨hy.1, hy0⟩)
      rcases hmem with h1 | h2
      · exact (Real.sqrt_pos.mpr (hH_η x hx y h1)).ne'
      · exact (Real.sqrt_pos.mpr (hH_q x hx y h2)).ne'
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    linarith
  -- Helper: `Hfac x ρ y > 0` on `uIcc (η x) (qHadamard q ustar x)`
  have hH_seg : ∀ x ∈ I, ∀ y ∈ uIcc (η x) (qHadamard q ustar x), 0 < Hfac x ρ y := by
    intro x hx y hy
    rcases le_total 0 y with hy0 | hy0
    · rcases le_total (η x) (qHadamard q ustar x) with hle | hle
      · rw [uIcc_of_le hle] at hy
        exact hH_q x hx y (by rw [uIcc_of_le (le_trans hy0 hy.2)]; exact ⟨hy0, hy.2⟩)
      · rw [uIcc_of_ge hle] at hy
        exact hH_η x hx y (by rw [uIcc_of_le (le_trans hy0 hy.2)]; exact ⟨hy0, hy.2⟩)
    · rcases le_total (η x) (qHadamard q ustar x) with hle | hle
      · rw [uIcc_of_le hle] at hy
        exact hH_η x hx y (by rw [uIcc_of_ge (le_trans hy.1 hy0)]; exact ⟨hy.1, hy0⟩)
      · rw [uIcc_of_ge hle] at hy
        exact hH_q x hx y (by rw [uIcc_of_ge (le_trans hy.1 hy0)]; exact ⟨hy.1, hy0⟩)
  -- Helper: Hadamard identity on `I`: `q (ustar + x) = 2 ρ + x * qHadamard q ustar x`
  have hq_had : ∀ x ∈ I, q (ustar + x) = 2 * ρ + x * qHadamard q ustar x := by
    intro x hx
    have hsub : uIcc ustar (ustar + x) ⊆ (fun s => ustar + s) '' I := by
      intro u hu
      refine ⟨u - ustar, ?_, by ring⟩
      have hconv := hI_conv.ordConnected.uIcc_subset h0I hx
      apply hconv
      rcases le_total 0 x with h | h
      · rw [uIcc_of_le (by linarith)] at hu; rw [uIcc_of_le h]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · rw [uIcc_of_ge (by linarith)] at hu; rw [uIcc_of_ge h]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [← hqu]
    exact hadamard_eq ((hq_cd.of_le (by norm_num)).mono hsub) (fun s hs => hq_deriv s (hsub hs))
  refine ⟨hfac, ?_, ?_⟩
  · -- 2. Oscillatory side `ustar ≤ u`
    intro u hu huI
    have hZ_le : |Z u| ≤ 2 * Real.sqrt u := by
      have h4 : 0 ≤ 4 * u - Z u ^ 2 := by
        rw [hfac u]
        exact mul_nonneg (by linarith) (hH_η (u - ustar) huI (η (u - ustar)) right_mem_uIcc).le
      have hu0 : 0 ≤ u := by rw [hustar] at hu; linarith [sq_nonneg ρ]
      have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by rw [mul_pow, Real.sq_sqrt hu0]; ring
      rw [abs_le]
      constructor <;> nlinarith only [h4, hsq, Real.sqrt_nonneg u]
    refine ⟨hZ_le, ?_⟩
    rcases hu.eq_or_lt with rfl | hult
    · simp [Z]
    · -- Prove by FTC on `s ∈ [ustar, u]`!
      have hI_seg : ∀ s ∈ Icc ustar u, s - ustar ∈ I := fun s hs =>
        hI_conv.ordConnected.uIcc_subset h0I huI (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hcont_O : ContinuousOn (fun s => Omod s (Z s)) (Icc ustar u) := by
        -- `s ↦ Omod s (Z s)` is continuous on `[ustar, u]`
        have hZ_cont : ContinuousOn Z (Icc ustar u) := by
          unfold Z
          refine continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul ?_)
          exact hη_cd.continuousOn.comp (continuousOn_id.sub continuousOn_const) hI_seg
        -- `Omod s z = ∫ t in z..(2√s), √(s - t^2/4) = (2√s - z) ∫ w in 0..1, √(s - (z + w(2√s - z))^2/4)`
        rw [continuousOn_iff_continuous_domRestrict]
        have hrew : (fun p : Icc ustar u => Omod p.1 (Z p.1)) =
            fun p : Icc ustar u => (2 * Real.sqrt p.1 - Z p.1) *
              ∫ w in (0 : ℝ)..1, Real.sqrt (p.1 - (Z p.1 + w * (2 * Real.sqrt p.1 - Z p.1)) ^ 2 / 4) := by
          ext ⟨s, hs⟩
          unfold Omod
          set d := 2 * Real.sqrt s - Z s with hd_def
          rcases eq_or_ne d 0 with hd | hd
          · have heq : 2 * Real.sqrt s = Z s := by linarith only [hd, hd_def]
            rw [heq, integral_same, hd, zero_mul]
          · have h1 := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
              (fun y => Real.sqrt (s - (Z s + y) ^ 2 / 4)) hd
            simp only [zero_mul, one_mul, smul_eq_mul] at h1
            have h2 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := d)
              (fun t => Real.sqrt (s - t ^ 2 / 4)) (Z s)
            simp only [add_zero, show Z s + d = 2 * Real.sqrt s by linarith only [hd_def]] at h2
            rw [← h2, h1]; field_simp
        change Continuous (fun p : Icc ustar u => Omod p.1 (Z p.1))
        rw [hrew]
        refine ((continuous_const.mul (Real.continuous_sqrt.comp continuous_subtype_val)).sub
          (continuousOn_iff_continuous_domRestrict.mp hZ_cont)).mul ?_
        refine continuous_integral_Icc_of_continuous zero_le_one ?_
        have hZc : Continuous (fun q : Icc ustar u × Icc (0 : ℝ) 1 => Z q.1.1) :=
          (continuousOn_iff_continuous_domRestrict.mp hZ_cont).comp continuous_fst
        have h1c : Continuous (fun q : Icc ustar u × Icc (0 : ℝ) 1 => (q.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have h2c : Continuous (fun q : Icc ustar u × Icc (0 : ℝ) 1 => (q.2 : ℝ)) :=
          continuous_subtype_val.comp continuous_snd
        exact (h1c.sub (((hZc.add (h2c.mul ((continuous_const.mul h1c.sqrt).sub hZc))).pow 2).div_const 4)).sqrt
      have hd_O : ∀ s ∈ Ioo ustar u, HasDerivAt (fun v => Omod v (Z v)) (Real.arccos (q s / (2 * Real.sqrt s))) s := by
        intro s hs
        have hxI : s - ustar ∈ I := hI_seg s ⟨hs.1.le, hs.2.le⟩
        have hs_pos : 0 < s := by rw [hustar] at hs; linarith [sq_nonneg ρ, hs.1]
        have hZ_lt : |Z s| < 2 * Real.sqrt s := by
          have h4 : 0 < 4 * s - Z s ^ 2 := by
            rw [hfac s]; exact mul_pos (by linarith [hs.1]) (hH_η (s - ustar) hxI (η (s - ustar)) right_mem_uIcc)
          have hsq : (2 * Real.sqrt s) ^ 2 = 4 * s := by rw [mul_pow, Real.sq_sqrt hs_pos.le]; ring
          rw [abs_lt]; constructor <;> nlinarith only [h4, hsq, Real.sqrt_nonneg s]
        -- Total derivative of `v ↦ Omod v (Z v)` at `s`
        have hZ_d : HasDerivAt Z (η (s - ustar) + (s - ustar) * deriv η (s - ustar)) s := by
          have hηd : HasDerivAt η (deriv η (s - ustar)) (s - ustar) :=
            ((hη_cd.differentiableOn one_ne_zero _ hxI).differentiableAt (hI_open.mem_nhds hxI)).hasDerivAt
          have hsub : HasDerivAt (fun v : ℝ => v - ustar) 1 s := by
            simpa using (hasDerivAt_id' s).sub_const ustar
          have hprod := hsub.mul (hηd.comp s hsub)
          have hfull := (hasDerivAt_const s (2 * ρ)).add hprod
          refine hfull.congr_deriv ?_; simp only [Function.comp_apply]; ring
        -- `Omod` is `C^1` at `(s, Z s)` since `Omod v z = v (arccos(z/(2√v)) - (z/(2√v)) √(1 - (z/(2√v))^2))` near `(s, Z s)`
        have hO_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Omod p.1 p.2) (s, Z s) := by
          have hev : (fun p : ℝ × ℝ => Omod p.1 p.2) =ᶠ[𝓝 (s, Z s)]
              (fun p : ℝ × ℝ => p.1 * (Real.arccos (p.2 / (2 * Real.sqrt p.1)) -
                (p.2 / (2 * Real.sqrt p.1)) * Real.sqrt (1 - (p.2 / (2 * Real.sqrt p.1)) ^ 2))) := by
            have hcont1 : ContinuousAt (fun p : ℝ × ℝ => p.1) (s, Z s) := continuousAt_fst
            have hcont2 : ContinuousAt (fun p : ℝ × ℝ => 2 * Real.sqrt p.1 - |p.2|) (s, Z s) := by fun_prop
            filter_upwards [Filter.Tendsto.eventually_const_lt hs_pos hcont1,
              Filter.Tendsto.eventually_const_lt (by linarith : 0 < 2 * Real.sqrt s - |Z s|) hcont2] with p hp1 hp2
            exact Omod_eq_arccos hp1 (by linarith)
          refine ContDiffAt.congr_of_eventuallyEq ?_ hev
          have ht_abs : |Z s / (2 * Real.sqrt s)| < 1 := by
            have h2s : 0 < 2 * Real.sqrt s := by positivity
            rw [abs_div, abs_of_pos h2s, div_lt_one h2s]; exact hZ_lt
          have hsq1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.sqrt p.1) (s, Z s) :=
            contDiffAt_fst.sqrt hs_pos.ne'
          have ht_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => p.2 / (2 * Real.sqrt p.1)) (s, Z s) :=
            contDiffAt_snd.div (contDiffAt_const.mul hsq1) (by positivity)
          have h1mt : 0 < 1 - (Z s / (2 * Real.sqrt s)) ^ 2 := by
            have := abs_lt.mp ht_abs; nlinarith only [this.1, this.2]
          have harc_base : ContDiffAt ℝ 1 Real.arccos (Z s / (2 * Real.sqrt s)) :=
            Real.contDiffAt_arccos (abs_lt.mp ht_abs).1.ne' (abs_lt.mp ht_abs).2.ne
          have harc : ContDiffAt ℝ 1 (Real.arccos ∘ fun p : ℝ × ℝ => p.2 / (2 * Real.sqrt p.1)) (s, Z s) :=
            harc_base.comp (s, Z s) ht_cd
          have hsq2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.sqrt (1 - (p.2 / (2 * Real.sqrt p.1)) ^ 2)) (s, Z s) :=
            (contDiffAt_const.sub (ht_cd.pow 2)).sqrt h1mt.ne'
          exact contDiffAt_fst.mul (harc.sub (ht_cd.mul hsq2))
        have hfd := (hO_cd.differentiableAt one_ne_zero).hasFDerivAt
        have hO1 : fderiv ℝ (fun p : ℝ × ℝ => Omod p.1 p.2) (s, Z s) (1, 0) = Real.arccos (Z s / (2 * Real.sqrt s)) := by
          have hc := hfd.comp s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (Z s))).hasFDerivAt
          have h := hc.hasDerivAt.unique (hasDerivAt_Omod_u hs_pos hZ_lt)
          dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply] at h
          rw [one_smul] at h
          exact h
        have hO2 : fderiv ℝ (fun p : ℝ × ℝ => Omod p.1 p.2) (s, Z s) (0, 1) = -(1 / 2) * Real.sqrt (4 * s - Z s ^ 2) := by
          have hc := hfd.comp (Z s) ((hasDerivAt_const (Z s) s).prodMk (hasDerivAt_id (Z s))).hasFDerivAt
          simpa using hc.hasDerivAt.unique (hasDerivAt_Omod_z hs_pos hZ_lt)
        have hcomp := (hfd.comp s ((hasDerivAt_id' s).prodMk hZ_d).hasFDerivAt).hasDerivAt
        refine hcomp.congr_deriv ?_
        have hsplit : ((1 : ℝ), η (s - ustar) + (s - ustar) * deriv η (s - ustar)) =
            (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (η (s - ustar) + (s - ustar) * deriv η (s - ustar)) • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        rw [hsplit, map_add, map_smul, map_smul, hO1, hO2]
        simp only [smul_eq_mul, one_mul]
        set x := s - ustar with hx_def
        have hx_pos : 0 < x := by linarith [hs.1]
        have hode := hLanger_ode x hxI
        have h4s : Real.sqrt (4 * s - Z s ^ 2) = Real.sqrt x * Real.sqrt (Hfac x ρ (η x)) := by
          rw [hfac s, Real.sqrt_mul hx_pos.le]
        have hint_arc : Real.sqrt x * ∫ y in (η x)..(qHadamard q ustar x), 1 / Real.sqrt (Hfac x ρ y) =
            Real.arccos (Z s / (2 * Real.sqrt s)) - Real.arccos (q s / (2 * Real.sqrt s)) := by
          have hd_arc : ∀ y ∈ uIcc (η x) (qHadamard q ustar x),
              HasDerivAt (fun w : ℝ => -Real.arccos ((2 * ρ + x * w) / (2 * Real.sqrt s)))
                (Real.sqrt x / Real.sqrt (Hfac x ρ y)) y := by
            intro y hy
            have hHpos : 0 < Hfac x ρ y := hH_seg x hxI y hy
            have h4y : 4 * s - (2 * ρ + x * y) ^ 2 = x * Hfac x ρ y := by
              have h := turn_factor_eq ρ x y
              have : ρ ^ 2 + x = s := by rw [← hustar, hx_def]; ring
              rwa [this] at h
            have h4y_pos : 0 < 4 * s - (2 * ρ + x * y) ^ 2 := by rw [h4y]; exact mul_pos hx_pos hHpos
            have h2s : 0 < 2 * Real.sqrt s := by positivity
            have hsq2s : (2 * Real.sqrt s) ^ 2 = 4 * s := by rw [mul_pow, Real.sq_sqrt hs_pos.le]; ring
            have habs : |(2 * ρ + x * y) / (2 * Real.sqrt s)| < 1 := by
              rw [abs_div, abs_of_pos h2s, div_lt_one h2s, abs_lt]
              constructor <;> nlinarith only [h4y_pos, hsq2s, h2s]
            have hlin : HasDerivAt (fun w : ℝ => (2 * ρ + x * w) / (2 * Real.sqrt s)) (x / (2 * Real.sqrt s)) y := by
              have h := ((hasDerivAt_const y (2 * ρ)).add ((hasDerivAt_id' y).const_mul x)).div_const (2 * Real.sqrt s)
              refine h.congr_deriv ?_; ring
            have harc := ((Real.hasDerivAt_arccos (abs_lt.mp habs).1.ne' (abs_lt.mp habs).2.ne).comp y hlin).neg
            refine harc.congr_deriv ?_
            have hsqrt_rel : Real.sqrt (1 - ((2 * ρ + x * y) / (2 * Real.sqrt s)) ^ 2) =
                Real.sqrt x * Real.sqrt (Hfac x ρ y) / (2 * Real.sqrt s) := by
              have h1 : 1 - ((2 * ρ + x * y) / (2 * Real.sqrt s)) ^ 2 = (x * Hfac x ρ y) / (2 * Real.sqrt s) ^ 2 := by
                field_simp; nlinarith only [h4y, hsq2s]
              rw [h1, Real.sqrt_div (mul_pos hx_pos hHpos).le, Real.sqrt_mul hx_pos.le, Real.sqrt_sq h2s.le]
            rw [hsqrt_rel]
            have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
            have hne1 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
            have hne2 : Real.sqrt (Hfac x ρ y) ≠ 0 := (Real.sqrt_pos.mpr hHpos).ne'
            have hne3 : 2 * Real.sqrt s ≠ 0 := h2s.ne'
            field_simp
            nlinarith only [hsqx]
          have hcont_i : ContinuousOn (fun y => Real.sqrt x / Real.sqrt (Hfac x ρ y)) (uIcc (η x) (qHadamard q ustar x)) := by
            refine continuousOn_const.div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
            intro y hy; exact (Real.sqrt_pos.mpr (hH_seg x hxI y hy)).ne'
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_arc hcont_i.intervalIntegrable
          have htop : 2 * ρ + x * qHadamard q ustar x = q s := by
            have := hq_had x hxI
            have hux : ustar + x = s := by rw [hx_def]; ring
            rw [hux] at this; exact this.symm
          have hbot : 2 * ρ + x * η x = Z s := rfl
          rw [htop, hbot] at hftc
          have hmul : (∫ y in (η x)..(qHadamard q ustar x), Real.sqrt x / Real.sqrt (Hfac x ρ y)) =
              Real.sqrt x * ∫ y in (η x)..(qHadamard q ustar x), 1 / Real.sqrt (Hfac x ρ y) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun y _ => by ring
          linarith only [hftc, hmul]
        have hprod_eq : (η x + x * deriv η x) * (-(1 / 2) * Real.sqrt (4 * s - Z s ^ 2)) =
            -(Real.sqrt x * ((1 / 2) * Real.sqrt (Hfac x ρ (η x)) * (η x + x * deriv η x))) := by
          rw [h4s]; ring
        rw [hode, hint_arc] at hprod_eq
        linarith only [hprod_eq]
      -- Integrability of `s ↦ arccos(q s / (2 √s))` on `[ustar, u]`
      have hint_arc_s : IntervalIntegrable (fun s => Real.arccos (q s / (2 * Real.sqrt s))) volume ustar u := by
        refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
        have hmeas : AEStronglyMeasurable (fun s => Real.arccos (q s / (2 * Real.sqrt s))) (volume.restrict (uIcc ustar u)) := by
          have hcont_ioo : ContinuousOn (fun s => Real.arccos (q s / (2 * Real.sqrt s))) (Ioo ustar u) := by
            have hsub : Ioo ustar u ⊆ (fun x => ustar + x) '' I := fun s hs =>
              ⟨s - ustar, hI_seg s ⟨hs.1.le, hs.2.le⟩, by ring⟩
            have hqc : ContinuousOn q (Ioo ustar u) := hq_cd.continuousOn.mono hsub
            refine Real.continuous_arccos.comp_continuousOn (hqc.div (Continuous.continuousOn (by fun_prop)) ?_)
            intro s hs
            have hs_pos : 0 < s := by rw [hustar] at hs; linarith [sq_nonneg ρ, hs.1]
            positivity
          rw [uIcc_of_le hult.le]
          have hae : Measure.restrict volume (Icc ustar u) = Measure.restrict volume (Ioo ustar u) :=
            Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc.symm
          rw [hae]
          exact hcont_ioo.aestronglyMeasurable measurableSet_Ioo
        refine MeasureTheory.Integrable.mono' (MeasureTheory.integrableOn_const (C := Real.pi)
          (hs := by rw [uIcc_of_le hult.le]; exact measure_Icc_lt_top.ne)) hmeas ?_
        filter_upwards with s
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.arccos_nonneg _)]
        exact Real.arccos_le_pi _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hult.le hcont_O hd_O hint_arc_s
      have hZ0 : Z ustar = 2 * ρ := by simp [Z]
      rw [hZ0] at hftc
      linarith
  · -- 3. Forbidden side `0 < u ≤ ustar` with `ε ∈ {1, -1}`, `ε * ρ > 0`
    intro ε hε hερ u hu0 hu huI
    have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hεsq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hZ_ge : 2 * Real.sqrt u ≤ ε * Z u := by
      have hI_seg : ∀ s ∈ Icc u ustar, s - ustar ∈ I := fun s hs =>
        hI_conv.ordConnected.uIcc_subset h0I huI (by rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hZ_cont : ContinuousOn (fun s => ε * Z s) (Icc u ustar) := by
        refine continuousOn_const.mul (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul ?_))
        exact hη_cd.continuousOn.comp (continuousOn_id.sub continuousOn_const) hI_seg
      have hne0 : ∀ s ∈ Icc u ustar, ε * Z s ≠ 0 := by
        intro s hs hzero
        have hZs0 : Z s = 0 := (mul_eq_zero.mp hzero).resolve_left hεne
        have h4 : 4 * s - Z s ^ 2 ≤ 0 := by
          rw [hfac s]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (hH_η (s - ustar) (hI_seg s hs) (η (s - ustar)) right_mem_uIcc).le
        rw [hZs0] at h4
        linarith [hs.1, hu0]
      have hpos_end : 0 < ε * Z ustar := by simp [Z]; linarith
      have hpos_u : 0 < ε * Z u := by
        by_contra hle
        push Not at hle
        have hmem : (0 : ℝ) ∈ Icc (ε * Z u) (ε * Z ustar) := ⟨hle, hpos_end.le⟩
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hu hZ_cont hmem
        exact hne0 s hs hs0
      have h4u : 4 * u ≤ (ε * Z u) ^ 2 := by
        have h4 : 4 * u - Z u ^ 2 ≤ 0 := by
          rw [hfac u]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hH_η (u - ustar) huI (η (u - ustar)) right_mem_uIcc).le
        rw [mul_pow, hεsq, one_mul]; linarith
      have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by rw [mul_pow, Real.sq_sqrt hu0.le]; ring
      nlinarith only [h4u, hsq, hpos_u, Real.sqrt_nonneg u]
    refine ⟨hZ_ge, ?_⟩
    rcases hu.eq_or_lt with rfl | hult
    · simp only [integral_same]
      have hZu : ε * Z u = 2 * Real.sqrt u := by
        have hZ0 : Z u = 2 * ρ := by simp [Z]
        rw [hZ0, hustar, Real.sqrt_sq_eq_abs]
        have hρ_abs : |ρ| = ε * ρ := by
          rcases hε with rfl | rfl
          · rw [one_mul] at hερ ⊢; exact abs_of_pos hερ
          · rw [neg_one_mul] at hερ ⊢; exact abs_of_neg (by linarith)
        linarith
      rw [hZu, Fmod_diag hu0.le]
    · -- Prove by FTC on `s ∈ [u, ustar]`!
      have hI_seg : ∀ s ∈ Icc u ustar, s - ustar ∈ I := fun s hs =>
        hI_conv.ordConnected.uIcc_subset h0I huI (by rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hZ_cont : ContinuousOn (fun s => ε * Z s) (Icc u ustar) := by
        refine continuousOn_const.mul (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul ?_))
        exact hη_cd.continuousOn.comp (continuousOn_id.sub continuousOn_const) hI_seg
      have hZ_pos_seg : ∀ s ∈ Icc u ustar, 0 < ε * Z s ∧ 4 * s ≤ (ε * Z s) ^ 2 := by
        intro s hs
        have h4s : 4 * s - Z s ^ 2 ≤ 0 := by
          rw [hfac s]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (hH_η (s - ustar) (hI_seg s hs) (η (s - ustar)) right_mem_uIcc).le
        have hsq : 4 * s ≤ (ε * Z s) ^ 2 := by rw [mul_pow, hεsq, one_mul]; linarith
        have hne0 : ∀ t ∈ Icc s ustar, ε * Z t ≠ 0 := by
          intro t ht hzero
          have hZt0 : Z t = 0 := (mul_eq_zero.mp hzero).resolve_left hεne
          have h4t : 4 * t - Z t ^ 2 ≤ 0 := by
            rw [hfac t]
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (hH_η (t - ustar) (hI_seg t ⟨le_trans hs.1 ht.1, ht.2⟩) (η (t - ustar)) right_mem_uIcc).le
          rw [hZt0] at h4t; linarith [ht.1, hs.1, hu0]
        have hpos_end : 0 < ε * Z ustar := by simp [Z]; linarith
        have hpos_s : 0 < ε * Z s := by
          by_contra hle; push Not at hle
          obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hs.2 (hZ_cont.mono (Icc_subset_Icc hs.1 le_rfl)) ⟨hle, hpos_end.le⟩
          exact hne0 t ht ht0
        exact ⟨hpos_s, hsq⟩
      have hcont_F : ContinuousOn (fun s => -Fmod s (ε * Z s)) (Icc u ustar) := by
        unfold Fmod Ftilde
        have hsq : ContinuousOn (fun s => Real.sqrt ((ε * Z s) ^ 2 - 4 * s)) (Icc u ustar) :=
          ((hZ_cont.pow 2).sub (continuousOn_const.mul continuousOn_id)).sqrt
        have hlog1 : ContinuousOn (fun s => Real.log (ε * Z s + Real.sqrt ((ε * Z s) ^ 2 - 4 * s))) (Icc u ustar) :=
          (hZ_cont.add hsq).log (fun s hs => (by have := (hZ_pos_seg s hs).1; positivity :
            0 < ε * Z s + Real.sqrt ((ε * Z s) ^ 2 - 4 * s)).ne')
        have hlog2 : ContinuousOn (fun s => Real.log s) (Icc u ustar) :=
          continuousOn_id.log (fun s hs => (lt_of_lt_of_le hu0 hs.1).ne')
        exact ((((hZ_cont.div_const 4).mul hsq).sub (continuousOn_id.mul hlog1)).add
          (continuousOn_id.mul continuousOn_const)).add ((continuousOn_const.mul continuousOn_id).mul hlog2) |>.neg
      have hd_F : ∀ s ∈ Ioo u ustar,
          HasDerivAt (fun v => -Fmod v (ε * Z v)) (arccoshR (ε * q s / (2 * Real.sqrt s))) s := by
        intro s hs
        have hs_pos : 0 < s := lt_trans hu0 hs.1
        have hxI : s - ustar ∈ I := hI_seg s ⟨hs.1.le, hs.2.le⟩
        set x := s - ustar with hx_def
        have hx_neg : x < 0 := by linarith [hs.2]
        have hZpos : 0 < ε * Z s := (hZ_pos_seg s ⟨hs.1.le, hs.2.le⟩).1
        have h4s_lt : 4 * s < (ε * Z s) ^ 2 := by
          have h4 : 4 * s - Z s ^ 2 < 0 := by
            rw [hfac s]
            exact mul_neg_of_neg_of_pos hx_neg (hH_η x hxI (η x) right_mem_uIcc)
          rw [mul_pow, hεsq, one_mul]; linarith
        have hZ_d : HasDerivAt (fun v => ε * Z v) (ε * (η x + x * deriv η x)) s := by
          have hηd : HasDerivAt η (deriv η x) x :=
            ((hη_cd.differentiableOn one_ne_zero _ hxI).differentiableAt (hI_open.mem_nhds hxI)).hasDerivAt
          have hsub : HasDerivAt (fun v : ℝ => v - ustar) 1 s := by
            simpa using (hasDerivAt_id' s).sub_const ustar
          have hfull := ((hasDerivAt_const s (2 * ρ)).add (hsub.mul (hηd.comp s hsub))).const_mul ε
          refine hfull.congr_deriv ?_; simp only [Function.comp_apply, hx_def]; ring
        have hF_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Fmod p.1 p.2) (s, ε * Z s) := by
          unfold Fmod Ftilde
          have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.sqrt (p.2 ^ 2 - 4 * p.1)) (s, ε * Z s) :=
            ((contDiffAt_snd.pow 2).sub (contDiffAt_const.mul contDiffAt_fst)).sqrt (by linarith)
          have h2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.log (p.2 + Real.sqrt (p.2 ^ 2 - 4 * p.1))) (s, ε * Z s) :=
            (contDiffAt_snd.add h1).log (by positivity : 0 < ε * Z s + Real.sqrt ((ε * Z s) ^ 2 - 4 * s)).ne'
          have h3 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.log p.1) (s, ε * Z s) :=
            contDiffAt_fst.log hs_pos.ne'
          fun_prop
        have hfd := (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
        have hF1 : fderiv ℝ (fun p : ℝ × ℝ => Fmod p.1 p.2) (s, ε * Z s) (1, 0) =
            -arccoshR (ε * Z s / (2 * Real.sqrt s)) := by
          have hFt := hasDerivAt_Ftilde_u hZpos h4s_lt
          have hlog : HasDerivAt (fun v => (1 / 2) * v * Real.log v) ((1 / 2) * Real.log s + 1 / 2) s := by
            have h1 := ((hasDerivAt_id' s).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_log hs_pos.ne')
            refine h1.congr_deriv ?_; field_simp
          have hFm : HasDerivAt (fun v => Fmod v (ε * Z s)) (-arccoshR (ε * Z s / (2 * Real.sqrt s))) s := by
            refine (hFt.add hlog).congr_deriv ?_
            rw [arccoshR_div_two_sqrt hs_pos h4s_lt.le hZpos,
              Real.log_div (by positivity : 0 < ε * Z s + Real.sqrt ((ε * Z s) ^ 2 - 4 * s)).ne' (by norm_num)]
            ring
          have hc := hfd.comp s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (ε * Z s))).hasFDerivAt
          simpa using hc.hasDerivAt.unique hFm
        have hF2 : fderiv ℝ (fun p : ℝ × ℝ => Fmod p.1 p.2) (s, ε * Z s) (0, 1) =
            (1 / 2) * Real.sqrt ((ε * Z s) ^ 2 - 4 * s) := by
          have hFm : HasDerivAt (Fmod s) ((1 / 2) * Real.sqrt ((ε * Z s) ^ 2 - 4 * s)) (ε * Z s) := by
            unfold Fmod
            simpa using (hasDerivAt_Ftilde_z hZpos h4s_lt).add_const ((1 / 2) * s * Real.log s)
          have hc := hfd.comp (ε * Z s) ((hasDerivAt_const (ε * Z s) s).prodMk (hasDerivAt_id (ε * Z s))).hasFDerivAt
          simpa using hc.hasDerivAt.unique hFm
        have hcomp := ((hfd.comp s ((hasDerivAt_id' s).prodMk hZ_d).hasFDerivAt).hasDerivAt).neg
        refine hcomp.congr_deriv ?_
        have hsplit : ((1 : ℝ), ε * (η x + x * deriv η x)) =
            (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (ε * (η x + x * deriv η x)) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        rw [hsplit, map_add, map_smul, map_smul, hF1, hF2]
        simp only [smul_eq_mul, one_mul]
        have hode := hLanger_ode x hxI
        have h4s : Real.sqrt ((ε * Z s) ^ 2 - 4 * s) = Real.sqrt (-x) * Real.sqrt (Hfac x ρ (η x)) := by
          have hrew : (ε * Z s) ^ 2 - 4 * s = (-x) * Hfac x ρ (η x) := by
            have := hfac s; rw [mul_pow, hεsq, one_mul]; linarith
          rw [hrew, Real.sqrt_mul (by linarith)]
        have hpos_seg_y : ∀ y ∈ uIcc (η x) (qHadamard q ustar x), 0 < ε * (2 * ρ + x * y) := by
          have hcont_y : ContinuousOn (fun y => ε * (2 * ρ + x * y)) (uIcc (η x) (qHadamard q ustar x)) := by fun_prop
          have hne_y : ∀ y ∈ uIcc (η x) (qHadamard q ustar x), ε * (2 * ρ + x * y) ≠ 0 := by
            intro y hy h0
            have h2y : 2 * ρ + x * y = 0 := (mul_eq_zero.mp h0).resolve_left hεne
            have h4y : 4 * s - (2 * ρ + x * y) ^ 2 = x * Hfac x ρ y := by
              have h := turn_factor_eq ρ x y
              have : ρ ^ 2 + x = s := by rw [← hustar, hx_def]; ring
              rwa [this] at h
            have hneg : x * Hfac x ρ y < 0 := mul_neg_of_neg_of_pos hx_neg (hH_seg x hxI y hy)
            rw [h2y] at h4y; linarith
          intro y hy
          by_contra hle; push Not at hle
          have hpos_η : 0 < ε * (2 * ρ + x * η x) := hZpos
          have hsub_uIcc : uIcc (η x) y ⊆ uIcc (η x) (qHadamard q ustar x) :=
            (convex_uIcc _ _).ordConnected.uIcc_subset left_mem_uIcc hy
          rcases le_total (η x) y with hly | hly
          · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hly (hcont_y.mono (by rw [← uIcc_of_le hly]; exact hsub_uIcc)) ⟨hle, hpos_η.le⟩
            exact hne_y w (hsub_uIcc (by rwa [uIcc_of_le hly])) hw0
          · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hly (hcont_y.mono (by rw [← uIcc_of_ge hly]; exact hsub_uIcc)) ⟨hle, hpos_η.le⟩
            exact hne_y w (hsub_uIcc (by rwa [uIcc_of_ge hly])) hw0
        have hint_cosh : Real.sqrt (-x) * ∫ y in (η x)..(qHadamard q ustar x), 1 / Real.sqrt (Hfac x ρ y) =
            ε * (arccoshR (ε * Z s / (2 * Real.sqrt s)) - arccoshR (ε * q s / (2 * Real.sqrt s))) := by
          have hd_c : ∀ y ∈ uIcc (η x) (qHadamard q ustar x),
              HasDerivAt (fun w : ℝ => -ε * arccoshR (ε * (2 * ρ + x * w) / (2 * Real.sqrt s)))
                (Real.sqrt (-x) / Real.sqrt (Hfac x ρ y)) y := by
            intro y hy
            have hHpos : 0 < Hfac x ρ y := hH_seg x hxI y hy
            have hpy : 0 < ε * (2 * ρ + x * y) := hpos_seg_y y hy
            have h4y : (ε * (2 * ρ + x * y)) ^ 2 - 4 * s = (-x) * Hfac x ρ y := by
              have h := turn_factor_eq ρ x y
              have : ρ ^ 2 + x = s := by rw [← hustar, hx_def]; ring
              rw [this] at h; rw [mul_pow, hεsq, one_mul]; linarith
            have h4y_pos : 0 < (ε * (2 * ρ + x * y)) ^ 2 - 4 * s := by
              rw [h4y]; exact mul_pos (by linarith) hHpos
            have hev_c : (fun w => -ε * arccoshR (ε * (2 * ρ + x * w) / (2 * Real.sqrt s))) =ᶠ[𝓝 y]
                (fun w => -ε * (Real.log (ε * (2 * ρ + x * w) + Real.sqrt ((ε * (2 * ρ + x * w)) ^ 2 - 4 * s)) -
                  Real.log 2 - (1 / 2) * Real.log s)) := by
              have hc1 : ContinuousAt (fun w => ε * (2 * ρ + x * w)) y := by fun_prop
              have hc2 : ContinuousAt (fun w => (ε * (2 * ρ + x * w)) ^ 2 - 4 * s) y := by fun_prop
              filter_upwards [Filter.Tendsto.eventually_const_lt hpy hc1,
                Filter.Tendsto.eventually_const_lt h4y_pos hc2] with w hw1 hw2
              rw [arccoshR_div_two_sqrt hs_pos (by linarith) hw1]
            refine HasDerivAt.congr_of_eventuallyEq ?_ hev_c
            have hlin : HasDerivAt (fun w => ε * (2 * ρ + x * w)) (ε * x) y := by
              have h := ((hasDerivAt_const y (2 * ρ)).add ((hasDerivAt_id' y).const_mul x)).const_mul ε
              refine h.congr_deriv ?_; ring
            have hsq_d : HasDerivAt (fun w => Real.sqrt ((ε * (2 * ρ + x * w)) ^ 2 - 4 * s))
                ((ε * (2 * ρ + x * y)) * (ε * x) / Real.sqrt ((ε * (2 * ρ + x * y)) ^ 2 - 4 * s)) y := by
              have h := ((hlin.pow 2).sub_const (4 * s)).sqrt h4y_pos.ne'
              refine h.congr_deriv ?_; simp only [Pi.pow_apply]; ring
            have hlog_d : HasDerivAt (fun w => Real.log (ε * (2 * ρ + x * w) +
                Real.sqrt ((ε * (2 * ρ + x * w)) ^ 2 - 4 * s)) - Real.log 2 - (1 / 2) * Real.log s)
                ((ε * x + (ε * (2 * ρ + x * y)) * (ε * x) / Real.sqrt ((ε * (2 * ρ + x * y)) ^ 2 - 4 * s)) /
                  (ε * (2 * ρ + x * y) + Real.sqrt ((ε * (2 * ρ + x * y)) ^ 2 - 4 * s))) y := by
              have h := (((hlin.add hsq_d).log (by positivity :
                0 < ε * (2 * ρ + x * y) + Real.sqrt ((ε * (2 * ρ + x * y)) ^ 2 - 4 * s)).ne').sub_const (Real.log 2)).sub_const
                  ((1 / 2) * Real.log s)
              exact h
            refine (hlog_d.const_mul (-ε)).congr_deriv ?_
            have hsqrt_rel : Real.sqrt ((ε * (2 * ρ + x * y)) ^ 2 - 4 * s) =
                Real.sqrt (-x) * Real.sqrt (Hfac x ρ y) := by
              rw [h4y, Real.sqrt_mul (by linarith)]
            rw [hsqrt_rel]
            have hsqx : Real.sqrt (-x) ^ 2 = -x := Real.sq_sqrt (by linarith)
            have hne1 : Real.sqrt (-x) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
            have hne2 : Real.sqrt (Hfac x ρ y) ≠ 0 := (Real.sqrt_pos.mpr hHpos).ne'
            have hne3 : ε * (2 * ρ + x * y) + Real.sqrt (-x) * Real.sqrt (Hfac x ρ y) ≠ 0 := by positivity
            field_simp
            rw [hεsq, hsqx]; ring
          have hcont_i : ContinuousOn (fun y => Real.sqrt (-x) / Real.sqrt (Hfac x ρ y)) (uIcc (η x) (qHadamard q ustar x)) := by
            refine continuousOn_const.div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
            intro y hy; exact (Real.sqrt_pos.mpr (hH_seg x hxI y hy)).ne'
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_c hcont_i.intervalIntegrable
          have htop : 2 * ρ + x * qHadamard q ustar x = q s := by
            have := hq_had x hxI
            have hux : ustar + x = s := by rw [hx_def]; ring
            rw [hux] at this; exact this.symm
          have hbot : 2 * ρ + x * η x = Z s := rfl
          rw [htop, hbot] at hftc
          have hmul : (∫ y in (η x)..(qHadamard q ustar x), Real.sqrt (-x) / Real.sqrt (Hfac x ρ y)) =
              Real.sqrt (-x) * ∫ y in (η x)..(qHadamard q ustar x), 1 / Real.sqrt (Hfac x ρ y) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun y _ => by ring
          linarith only [hftc, hmul]
        have h1 : (1 / 2) * Real.sqrt ((ε * Z s) ^ 2 - 4 * s) * (ε * (η x + x * deriv η x)) =
            ε * (Real.sqrt (-x) * ((1 / 2) * Real.sqrt (Hfac x ρ (η x)) * (η x + x * deriv η x))) := by
          rw [h4s]; ring
        rw [hode, hint_cosh] at h1
        have h1' : (1 / 2) * Real.sqrt ((ε * Z s) ^ 2 - 4 * s) * (ε * (η x + x * deriv η x)) =
            arccoshR (ε * Z s / (2 * Real.sqrt s)) - arccoshR (ε * q s / (2 * Real.sqrt s)) := by
          rw [h1, ← mul_assoc, ← sq, hεsq, one_mul]
        linarith only [h1']
      -- Integrability of `s ↦ arccoshR(ε * q s / (2 √s))` on `[u, ustar]`
      have hint_cosh_s : IntervalIntegrable (fun s => arccoshR (ε * q s / (2 * Real.sqrt s))) volume u ustar := by
        refine ContinuousOn.intervalIntegrable_of_Icc hult.le ?_
        have hsub : Icc u ustar ⊆ (fun x => ustar + x) '' I := fun s hs =>
          ⟨s - ustar, hI_seg s hs, by ring⟩
        have hqc : ContinuousOn q (Icc u ustar) := hq_cd.continuousOn.mono hsub
        have hrat : ContinuousOn (fun s => ε * q s / (2 * Real.sqrt s)) (Icc u ustar) := by
          refine (continuousOn_const.mul hqc).div (Continuous.continuousOn (by fun_prop)) ?_
          intro s hs; have hs_pos : 0 < s := lt_of_lt_of_le hu0 hs.1; positivity
        unfold arccoshR
        refine (hrat.add ((hrat.pow 2).sub continuousOn_const).sqrt).log ?_
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le hu0 hs.1
        have hqs_pos : 0 < ε * q s := by
          rcases hs.2.eq_or_lt with rfl | hslt
          · rw [hqu]; linarith
          · have hne_q : ∀ t ∈ Icc s ustar, ε * q t ≠ 0 := by
              intro t ht h0
              have hqt0 : q t = 0 := (mul_eq_zero.mp h0).resolve_left hεne
              have htx := hI_seg t ⟨le_trans hs.1 ht.1, ht.2⟩
              have hqt := hq_had (t - ustar) htx
              have h1 : ustar + (t - ustar) = t := by ring
              rw [h1] at hqt
              have h4t : 4 * t - q t ^ 2 = (t - ustar) * Hfac (t - ustar) ρ (qHadamard q ustar (t - ustar)) := by
                have h := turn_factor_eq ρ (t - ustar) (qHadamard q ustar (t - ustar))
                have h2 : ρ ^ 2 + (t - ustar) = t := by rw [← hustar]; ring
                rwa [h2, ← hqt] at h
              have hle0 : (t - ustar) * Hfac (t - ustar) ρ (qHadamard q ustar (t - ustar)) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (hH_q (t - ustar) htx _ right_mem_uIcc).le
              rw [hqt0] at h4t; linarith [ht.1, hs.1, hu0]
            by_contra hle; push Not at hle
            have hpos_end : 0 < ε * q ustar := by rw [hqu]; linarith
            obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hs.2
              ((continuousOn_const.mul hqc).mono (Icc_subset_Icc hs.1 le_rfl)) ⟨hle, hpos_end.le⟩
            exact hne_q t ht ht0
        exact (by positivity : 0 < ε * q s / (2 * Real.sqrt s) +
          Real.sqrt ((ε * q s / (2 * Real.sqrt s)) ^ 2 - 1)).ne'
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hult.le hcont_F hd_F hint_cosh_s
      have htop : Fmod ustar (ε * Z ustar) = 0 := by
        have hZu : ε * Z ustar = 2 * Real.sqrt ustar := by
          simp only [Z, sub_self, zero_mul, add_zero]
          rw [hustar, Real.sqrt_sq_eq_abs]
          have hρ_abs : |ρ| = ε * ρ := by
            rcases hε with rfl | rfl
            · rw [one_mul] at hερ ⊢; exact abs_of_pos hερ
            · rw [neg_one_mul] at hερ ⊢; exact abs_of_neg (by linarith)
          linarith
        rw [hZu, Fmod_diag (by rw [hustar]; exact sq_nonneg ρ)]
      linarith

end FormalResearch.JacobiEigenvectors.Charts
