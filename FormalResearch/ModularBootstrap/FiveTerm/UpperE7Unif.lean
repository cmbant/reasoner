module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Integrable
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Tred
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauLip2

/-!
# FIVE-U package E7, part 73: uniform-radius versions of the E7 window lemmas

The E7 shell chooses its window radius before the cutoff parameters `P`.  The lemmas here give the window radius
as an absolute constant, quantified before `P`; only the threshold `c_1` (and the amplitude `M` where it depends on
the jet of `τ̂` at `P`) is chosen after `P`.  Absolute sources: `langerTau_near_tip` with the `δ`-uniform radii of
`psiDelta_near_zero`, `psiDelta_d2`, `psiDelta_d3`, and `langerTau_deriv_bound_compact3`.

* `tauHat_deriv_quarter_unif` (the radius of `tauHat_deriv_quarter` is absolute);
* `tauHat_lip_unif` (the radius and the Lipschitz constant of `tauHat_lip` are absolute);
* `tauHat_lip2_unif` (the radius of `tauHat_lip2` is absolute; its constant `M` depends on the `P`-jet `tauHat_jet P`);
* `sigmaHat_window_unif`, `sigmaHat_c1_window_unif`, `e7_hint_unif`: the window statements built on them.

Each proof is the original proof with the absolute facts moved before `intro P`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm.UpperE8

/-- **Uniform window of `τ̂' ≥ 1/4`.**  The radius `r1` is absolute; `c_1` depends on `P`. -/
theorem tauHat_deriv_quarter_unif : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar - r1 ≤ x → x ≤ xiStar + 1 →
      ∃ d : ℝ, HasDerivAt (tauHat P c) d x ∧ 1 / 4 ≤ d := by
  obtain ⟨τ0, M, hτ0, hM, hψ⟩ := psiDelta_near_zero
  obtain ⟨ρ, hρ, hρξ, hnear⟩ := langerTau_near_tip hτ0
  refine ⟨ρ, hρ, hρξ, fun P => ?_⟩
  obtain ⟨B, Kw, hB, hKw, c1', hc1', hj⟩ := tauHat_jet2 P
  refine ⟨max (max c1' (2 * M)) (max (Kw / ρ + 1) ((16 * P.Kδ) ^ 2 + 1)), ?_, fun c hc x hx1 hx2 => ?_⟩
  · have := le_max_left c1' (2 * M)
    have := le_max_left (max c1' (2 * M)) (max (Kw / ρ + 1) ((16 * P.Kδ) ^ 2 + 1))
    linarith
  have hcA : c1' ≤ c := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hc)
  have hcM : 2 * M ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hc)
  have hcK : Kw / ρ + 1 ≤ c := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hc)
  have hcD : (16 * P.Kδ) ^ 2 + 1 ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc)
  have hKd := P.Kδ_pos
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1
  have hδ1 := delta_lt_quarter P hcD
  by_cases hnr : x ≤ xiStar + ρ
  · obtain ⟨hτ, hτ'⟩ := hnear x (by rw [abs_le]; constructor <;> linarith)
    obtain ⟨d, hd, hdM⟩ := (hψ (delta P c) hδ0 hδ1).2 (langerTau x) (by linarith)
    have hx0 : 0 < x := by linarith [xiStar_pos]
    have hτd : HasDerivAt langerTau (deriv langerTau x) x :=
      (((contDiffOn_langerTau 1).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hx0)).hasDerivAt
    have hcomp := (hd.comp x hτd)
    have hsum := hτd.add (hcomp.const_mul c⁻¹)
    refine ⟨_, hsum, ?_⟩
    have hcc : 0 < c⁻¹ := inv_pos.2 hc0
    have hdc : |c⁻¹ * d| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hcc]
      calc c⁻¹ * |d| ≤ c⁻¹ * M := mul_le_mul_of_nonneg_left hdM hcc.le
        _ ≤ 1 / 2 := by rw [inv_mul_le_iff₀ hc0]; linarith
    have hge : -(1 / 2) ≤ c⁻¹ * d := by linarith [(abs_le.1 hdc).1]
    show 1 / 4 ≤ deriv langerTau x + c⁻¹ * (d * deriv langerTau x)
    nlinarith only [hge, hτ']
  · push Not at hnr
    obtain ⟨t1, t2, t3, hch, hb⟩ := hj c hcA
    have hKc : Kw / c ≤ ρ := by
      rw [div_le_iff₀ hc0]
      have : Kw / ρ * ρ = Kw := by field_simp
      nlinarith only [this, hcK, hρ]
    have := (hb x (by linarith) hx2).1
    exact ⟨t1 x, (hch x (by linarith [xiStar_pos, hρ, hKc, show 0 < Kw / c by positivity])).1, by linarith⟩

/-- **Uniform `τ̂` Lipschitz window.**  The radius `ρ` and the Lipschitz constant `M` are absolute; `c_1` depends on `P`. -/
theorem tauHat_lip_unif : ∃ ρ M : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < M ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc (xiStar - ρ) (xiStar + 2), DifferentiableAt ℝ (tauHat P c) t ∧
      1 / 4 ≤ deriv (tauHat P c) t ∧
      ∀ s ∈ Icc (xiStar - ρ) (xiStar + 2), |deriv (tauHat P c) t - deriv (tauHat P c) s| ≤ M * |t - s| := by
  have hxs := xiStar_pos
  obtain ⟨τ0, M0, hτ0, hM0, hψ⟩ := psiDelta_d2
  obtain ⟨ρ1, hρ1, hρ1ξ, hnear⟩ := langerTau_near_tip (τ0 := τ0 / 2) (by positivity)
  obtain ⟨r1, hr1, hr1ξ, hq⟩ := tauHat_deriv_quarter_unif
  set ρ := min ρ1 r1 with hρdef
  have hρ0 : 0 < ρ := lt_min hρ1 hr1
  have hρξ : ρ < xiStar := lt_of_le_of_lt (min_le_left _ _) hρ1ξ
  have hρ1' : ρ ≤ ρ1 := min_le_left _ _
  have hρ2' : ρ ≤ r1 := min_le_right _ _
  obtain ⟨B, hB⟩ := langerTau_deriv_bound_compact3 (a := xiStar - ρ) (b := xiStar + 2) (by linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB xiStar ⟨by linarith, by linarith⟩).1
  set M : ℝ := B * (1 + M0) + B ^ 2 * M0 with hMdef
  have hM0' : 0 ≤ M := by positivity
  refine ⟨ρ, M + 1, hρ0, hρξ, by positivity, fun P => ?_⟩
  obtain ⟨c1q, hc1q, hq⟩ := hq P
  refine ⟨max c1q (max (max 1 ((16 * P.Kδ) ^ 2 + 1)) (2 * M0)), le_max_of_le_right (le_max_of_le_left (le_max_left _ _)), ?_⟩
  intro c hc t ht
  have hcq : c1q ≤ c := (le_max_left _ _).trans hc
  have hcD : (16 * P.Kδ) ^ 2 + 1 ≤ c :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hcM : 2 * M0 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hKd := P.Kδ_pos
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1
  have hδ1 := delta_lt_quarter P hcD
  have hcinv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1.le
  have hcinv0 : 0 < c⁻¹ := inv_pos.2 hc0
  -- pointwise facts on the interval
  have hpt : ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), 0 < y ∧ -(τ0 / 4) < langerTau y := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    refine ⟨hy0, ?_⟩
    rcases le_or_gt xiStar y with h | h
    · have := langerTau_strictMonoOn.monotoneOn (Set.mem_Ioi.2 hxs) (Set.mem_Ioi.2 hy0) h
      rw [langerTau_xiStar] at this
      linarith
    · have := (hnear y (by rw [abs_le]; constructor <;> linarith [hy.1])).1
      have h2 := (abs_lt.1 this).1
      linarith
  set g : ℝ → ℝ := fun y => deriv langerTau y +
    c⁻¹ * (deriv (psiDelta (delta P c)) (langerTau y) * deriv langerTau y) with hg
  have hTd : ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), HasDerivAt (tauHat P c) (g y) y := by
    intro y hy
    obtain ⟨hy0, hyτ⟩ := hpt y hy
    obtain ⟨hd1, -, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau y) hyτ
    have h1 := hd1.hasDerivAt.comp y (hasDerivAt_langerTau_pos hy0)
    exact (hasDerivAt_langerTau_pos hy0).add (h1.const_mul c⁻¹)
  have hD2 : ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), HasDerivAt g
      (deriv (deriv langerTau) y + c⁻¹ * (deriv (deriv (psiDelta (delta P c))) (langerTau y) * deriv langerTau y *
        deriv langerTau y + deriv (psiDelta (delta P c)) (langerTau y) * deriv (deriv langerTau) y)) y := by
    intro y hy
    obtain ⟨hy0, hyτ⟩ := hpt y hy
    obtain ⟨-, hd2, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau y) hyτ
    have h1 := hd2.hasDerivAt.comp y (hasDerivAt_langerTau_pos hy0)
    have h2 := h1.mul (hasDerivAt_deriv_langerTau hy0)
    exact (hasDerivAt_deriv_langerTau hy0).add (h2.const_mul c⁻¹)
  have hbd : ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2),
      ‖deriv (deriv langerTau) y + c⁻¹ * (deriv (deriv (psiDelta (delta P c))) (langerTau y) * deriv langerTau y *
        deriv langerTau y + deriv (psiDelta (delta P c)) (langerTau y) * deriv (deriv langerTau) y)‖ ≤ M + 1 := by
    intro y hy
    obtain ⟨hy0, hyτ⟩ := hpt y hy
    obtain ⟨-, -, hb1, hb2⟩ := hψ (delta P c) hδ0 hδ1 (langerTau y) hyτ
    obtain ⟨hB1, hB2, -⟩ := hB y hy
    rw [Real.norm_eq_abs]
    set a1 := deriv langerTau y
    set a2 := deriv (deriv langerTau) y
    set p1 := deriv (psiDelta (delta P c)) (langerTau y)
    set p2 := deriv (deriv (psiDelta (delta P c))) (langerTau y)
    have e1 : |p2 * a1 * a1| ≤ M0 * B ^ 2 := by
      rw [abs_mul, abs_mul]
      have : |a1| * |a1| ≤ B * B := mul_le_mul hB1 hB1 (abs_nonneg _) hB0
      calc |p2| * |a1| * |a1| = |p2| * (|a1| * |a1|) := by ring
        _ ≤ M0 * (B * B) := mul_le_mul hb2 this (by positivity) hM0.le
        _ = M0 * B ^ 2 := by ring
    have e2 : |p1 * a2| ≤ M0 * B := by
      rw [abs_mul]; exact mul_le_mul hb1 hB2 (abs_nonneg _) hM0.le
    have e3 : |p2 * a1 * a1 + p1 * a2| ≤ M0 * B ^ 2 + M0 * B := (abs_add_le _ _).trans (add_le_add e1 e2)
    have e4 : |c⁻¹ * (p2 * a1 * a1 + p1 * a2)| ≤ M0 * B ^ 2 + M0 * B := by
      rw [abs_mul, abs_of_pos hcinv0]
      calc c⁻¹ * |p2 * a1 * a1 + p1 * a2| ≤ 1 * (M0 * B ^ 2 + M0 * B) :=
            mul_le_mul hcinv e3 (abs_nonneg _) zero_le_one
        _ = _ := by ring
    calc |a2 + c⁻¹ * (p2 * a1 * a1 + p1 * a2)| ≤ |a2| + |c⁻¹ * (p2 * a1 * a1 + p1 * a2)| := abs_add_le _ _
      _ ≤ B + (M0 * B ^ 2 + M0 * B) := add_le_add hB2 e4
      _ ≤ M + 1 := by nlinarith only [hMdef, hB0, hM0]
  have hfg : ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), deriv (tauHat P c) y = g y := fun y hy => (hTd y hy).deriv
  refine ⟨(hTd t ht).differentiableAt, ?_, fun s hs => ?_⟩
  · rcases lt_or_ge (xiStar + 1) t with h1 | h1
    · rw [hfg t ht]
      obtain ⟨hy0, hyτ⟩ := hpt t ht
      obtain ⟨-, -, hb1, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau t) hyτ
      have hge := langerTau_deriv_ge (x := t) (by linarith)
      have hdc : |c⁻¹ * deriv (psiDelta (delta P c)) (langerTau t)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hcinv0]
        calc c⁻¹ * |deriv (psiDelta (delta P c)) (langerTau t)| ≤ c⁻¹ * M0 :=
              mul_le_mul_of_nonneg_left hb1 hcinv0.le
          _ ≤ 1 / 2 := by rw [inv_mul_le_iff₀ hc0]; linarith
      have := (abs_le.1 hdc).1
      show 1 / 4 ≤ deriv langerTau t + c⁻¹ * (deriv (psiDelta (delta P c)) (langerTau t) * deriv langerTau t)
      nlinarith only [this, hge]
    · obtain ⟨d, hd, hd4⟩ := hq c (le_trans (le_max_left _ _) hc) t (by linarith [ht.1]) h1
      rw [hd.deriv]; exact hd4
  · have key := (convex_Icc (xiStar - ρ) (xiStar + 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv (tauHat P c)) (f' := fun y => deriv (deriv langerTau) y + c⁻¹ *
        (deriv (deriv (psiDelta (delta P c))) (langerTau y) * deriv langerTau y * deriv langerTau y +
          deriv (psiDelta (delta P c)) (langerTau y) * deriv (deriv langerTau) y)) (C := M + 1)
      (fun y hy => ((hD2 y hy).hasDerivWithinAt).congr (fun z hz => hfg z hz) (hfg y hy)) hbd hs ht
    simpa [Real.norm_eq_abs] using key

/-- **Uniform `τ̂''` window.**  The radius `ρ` is absolute; `M` and `c_1` depend on `P` (through the jet `tauHat_jet P`). -/
theorem tauHat_lip2_unif : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : CutoffParams, ∃ M c1 : ℝ, 0 < M ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1), DifferentiableAt ℝ (deriv (tauHat P c)) t ∧
      DifferentiableAt ℝ (deriv (deriv (tauHat P c))) t ∧ |deriv (deriv (tauHat P c)) t| ≤ M ∧
      ∀ s ∈ Icc (xiStar - ρ) (xiStar + 1),
        |deriv (deriv (tauHat P c)) t - deriv (deriv (tauHat P c)) s| ≤ M * |t - s| := by
  have hxs := xiStar_pos
  obtain ⟨τ0, M0, hτ0, hM0, hψ⟩ := psiDelta_d3
  obtain ⟨ρ1, hρ1, hρ1ξ, hnear⟩ := langerTau_near_tip (τ0 := τ0 / 4) (by positivity)
  obtain ⟨B, hB⟩ := langerTau_deriv_bound_compact3 (a := xiStar / 2) (b := xiStar + 1) (by linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB xiStar ⟨by linarith, by linarith⟩).1
  set ρ := ρ1 / 2 with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρξ : ρ < xiStar := by linarith
  refine ⟨ρ, hρ0, hρξ, fun P => ?_⟩
  obtain ⟨Bτ, BΨ, hBτ, hBΨ, c1j, hc1j, hj⟩ := tauHat_jet P
  set M3 : ℝ := B + M0 * (B ^ 3 + 3 * B ^ 2 + B) + (Bτ + BΨ * (ρ1 ^ 3)⁻¹) with hM3
  have hM3' : 0 ≤ M3 := by positivity
  have hM3a : B + M0 * (B ^ 2 + B) ≤ M3 := by
    have h1 : 0 ≤ BΨ * (ρ1 ^ 3)⁻¹ := by positivity
    have h2 : B ^ 2 ≤ B ^ 3 + B ^ 2 := by nlinarith [pow_nonneg hB0 3, sq_nonneg B]
    nlinarith [mul_le_mul_of_nonneg_left h2 hM0.le, mul_nonneg hM0.le (pow_nonneg hB0 3),
      mul_nonneg hM0.le (sq_nonneg B), mul_nonneg hM0.le hB0]
  have hM3b : Bτ + BΨ * (ρ1 ^ 3)⁻¹ ≤ M3 := by
    have : 0 ≤ B + M0 * (B ^ 3 + 3 * B ^ 2 + B) := by positivity
    linarith
  -- bound on `T2` away from the tip is needed too
  set M2 : ℝ := Bτ + BΨ * ((ρ1 ^ 2)⁻¹) with hM2
  refine ⟨max M3 M2 + 1, max c1j (max 1 ((16 * P.Kδ) ^ 2 + 1)), by positivity,
    le_max_of_le_right (le_max_left _ _), ?_⟩
  intro c hc
  have hcj : c1j ≤ c := (le_max_left _ _).trans hc
  have hcD : (16 * P.Kδ) ^ 2 + 1 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hKd := P.Kδ_pos
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hcinv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1.le
  have hcinv0 : 0 < c⁻¹ := inv_pos.2 hc0
  have hδ0 := delta_pos P hc1
  have hδ1 := delta_lt_quarter P hcD
  obtain ⟨T1, T2, T3, hch, hbj⟩ := hj c hcj
  set F := deriv (deriv (tauHat P c)) with hF
  have hcore : ∀ y ∈ Icc (xiStar - ρ) (xiStar + 1), ∃ G : ℝ, HasDerivAt F G y ∧ DifferentiableAt ℝ (deriv (tauHat P c)) y ∧ |G| ≤ M3 ∧ |F y| ≤ max M3 M2 := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    rcases lt_or_ge (y - xiStar) ρ1 with hA | hBr
    · -- near the tip
      set N : Set ℝ := {z | |z - xiStar| < ρ1} with hNdef
      have hNo : IsOpen N := isOpen_lt (by fun_prop) continuous_const
      have hyN : y ∈ N := by
        show |y - xiStar| < ρ1
        rw [abs_lt]; constructor <;> linarith [hy.1]
      have hpt : ∀ z ∈ N, 0 < z ∧ |langerTau z| < τ0 / 8 := by
        intro z hz
        have hz' : |z - xiStar| < ρ1 := hz
        have := (abs_lt.1 hz')
        refine ⟨by linarith, ?_⟩
        have h := (hnear z hz'.le).1
        linarith
      set g : ℝ → ℝ := fun z => deriv langerTau z +
        c⁻¹ * (deriv (psiDelta (delta P c)) (langerTau z) * deriv langerTau z) with hg
      have hTd : ∀ z ∈ N, HasDerivAt (tauHat P c) (g z) z := by
        intro z hz
        obtain ⟨hz0, hzτ⟩ := hpt z hz
        obtain ⟨hd1, -, -, -, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau z) hzτ
        have h1 := hd1.comp z (hasDerivAt_langerTau_pos hz0)
        exact (hasDerivAt_langerTau_pos hz0).add (h1.const_mul c⁻¹)
      set g2 : ℝ → ℝ := fun z => deriv (deriv langerTau) z + c⁻¹ * (deriv (deriv (psiDelta (delta P c))) (langerTau z) *
        deriv langerTau z * deriv langerTau z + deriv (psiDelta (delta P c)) (langerTau z) * deriv (deriv langerTau) z)
        with hg2
      have hgd : ∀ z ∈ N, HasDerivAt g (g2 z) z := by
        intro z hz
        obtain ⟨hz0, hzτ⟩ := hpt z hz
        obtain ⟨-, hd2, -, -, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau z) hzτ
        have h1 := hd2.comp z (hasDerivAt_langerTau_pos hz0)
        have h2 := h1.mul (hasDerivAt_deriv_langerTau hz0)
        exact (hasDerivAt_deriv_langerTau hz0).add (h2.const_mul c⁻¹)
      have hFg : ∀ z ∈ N, F z = g2 z := by
        intro z hz
        have hev : deriv (tauHat P c) =ᶠ[𝓝 z] g := by
          filter_upwards [hNo.mem_nhds hz] with w hw using (hTd w hw).deriv
        rw [hF, hev.deriv_eq]
        exact (hgd z hz).deriv
      have hFev : F =ᶠ[𝓝 y] g2 := by
        filter_upwards [hNo.mem_nhds hyN] with w hw using hFg w hw
      obtain ⟨hy0', hyτ⟩ := hpt y hyN
      obtain ⟨-, hd2, hd3, hb1, hb2, hb3⟩ := hψ (delta P c) hδ0 hδ1 (langerTau y) hyτ
      have hyI : y ∈ Icc (xiStar / 2) (xiStar + 1) := ⟨by linarith [hy.1], hy.2⟩
      obtain ⟨hB1, hB2, hB3⟩ := hB y hyI
      set a1 := deriv langerTau y
      set a2 := deriv (deriv langerTau) y
      set a3 := deriv (deriv (deriv langerTau)) y
      set p1 := deriv (psiDelta (delta P c)) (langerTau y)
      set p2 := deriv (deriv (psiDelta (delta P c))) (langerTau y)
      set p3 := deriv (deriv (deriv (psiDelta (delta P c)))) (langerTau y)
      have h2 := hd3.comp y (hasDerivAt_langerTau_pos hy0)
      have h2' := hd2.comp y (hasDerivAt_langerTau_pos hy0)
      have hmul1 := (h2.mul (hasDerivAt_deriv_langerTau hy0)).mul (hasDerivAt_deriv_langerTau hy0)
      have hmul2 := h2'.mul (hasDerivAt_deriv2_langerTau hy0)
      have hGd : HasDerivAt g2 (a3 + c⁻¹ * ((((p3 * a1) * a1 + p2 * a2) * a1 + (p2 * a1) * a2) +
          ((p2 * a1) * a2 + p1 * a3))) y :=
        (hasDerivAt_deriv2_langerTau hy0).add ((hmul1.add hmul2).const_mul c⁻¹)
      have hdev : deriv (tauHat P c) =ᶠ[𝓝 y] g := by
        filter_upwards [hNo.mem_nhds hyN] with w hw using (hTd w hw).deriv
      refine ⟨_, hGd.congr_of_eventuallyEq hFev, ((hgd y hyN).congr_of_eventuallyEq hdev).differentiableAt, ?_, ?_⟩
      · have t1 : |p3 * a1 * a1 * a1| ≤ M0 * B * B * B := by simp only [abs_mul]; gcongr
        have t2 : |p2 * a2 * a1| ≤ M0 * B * B := by simp only [abs_mul]; gcongr
        have t3 : |p2 * a1 * a2| ≤ M0 * B * B := by simp only [abs_mul]; gcongr
        have t4 : |p1 * a3| ≤ M0 * B := by simp only [abs_mul]; gcongr
        have e : (((p3 * a1) * a1 + p2 * a2) * a1 + (p2 * a1) * a2) + ((p2 * a1) * a2 + p1 * a3) =
            p3 * a1 * a1 * a1 + p2 * a2 * a1 + p2 * a1 * a2 + p2 * a1 * a2 + p1 * a3 := by ring
        have hin : |(((p3 * a1) * a1 + p2 * a2) * a1 + (p2 * a1) * a2) + ((p2 * a1) * a2 + p1 * a3)| ≤
            M0 * (B ^ 3 + 3 * B ^ 2 + B) := by
          rw [e]
          have := abs_le.1 t1; have := abs_le.1 t2; have := abs_le.1 t3; have := abs_le.1 t4
          rw [abs_le]; constructor <;> linarith
        have hc' : |c⁻¹ * ((((p3 * a1) * a1 + p2 * a2) * a1 + (p2 * a1) * a2) + ((p2 * a1) * a2 + p1 * a3))| ≤
            M0 * (B ^ 3 + 3 * B ^ 2 + B) := by
          rw [abs_mul, abs_of_pos hcinv0]
          calc _ ≤ 1 * |(((p3 * a1) * a1 + p2 * a2) * a1 + (p2 * a1) * a2) + ((p2 * a1) * a2 + p1 * a3)| :=
                mul_le_mul hcinv le_rfl (abs_nonneg _) zero_le_one
            _ ≤ _ := by rw [one_mul]; exact hin
        refine (abs_add_le _ _).trans ?_
        have h5 := add_le_add hB3 hc'
        have : 0 ≤ BΨ * (ρ1 ^ 3)⁻¹ := by positivity
        have : 0 ≤ Bτ := hBτ.le
        rw [hM3]; linarith
      · rw [hF] at hFg ⊢
        have : deriv (deriv (tauHat P c)) y = g2 y := hFg y hyN
        rw [this]
        have t1 : |p2 * a1 * a1| ≤ M0 * B * B := by simp only [abs_mul]; gcongr
        have t2 : |p1 * a2| ≤ M0 * B := by simp only [abs_mul]; gcongr
        have hc' : |c⁻¹ * (p2 * a1 * a1 + p1 * a2)| ≤ M0 * B * B + M0 * B := by
          rw [abs_mul, abs_of_pos hcinv0]
          calc _ ≤ 1 * |p2 * a1 * a1 + p1 * a2| := mul_le_mul hcinv le_rfl (abs_nonneg _) zero_le_one
            _ ≤ _ := by
              rw [one_mul]
              exact (abs_add_le _ _).trans (add_le_add t1 t2)
        refine le_trans ?_ (le_max_left _ _)
        refine (abs_add_le _ _).trans ?_
        have h5 := add_le_add hB2 hc'
        have : M0 * B * B = M0 * B ^ 2 := by ring
        linarith
    · -- away from the tip
      have hyx : xiStar < y := by linarith
      have hy1 : y - xiStar ≤ 1 := by linarith [hy.2]
      have hFev : F =ᶠ[𝓝 y] T2 := by
        filter_upwards [Ioi_mem_nhds hyx] with w hw
        have hev : deriv (tauHat P c) =ᶠ[𝓝 w] T1 := by
          filter_upwards [Ioi_mem_nhds hw] with v hv using (hch v hv).1.deriv
        rw [hF, hev.deriv_eq]
        exact (hch w hw).2.1.deriv
      obtain ⟨-, -, b2, b3, -, -, -⟩ := hbj y hyx hy1
      have hr0 : 0 < y - xiStar := by linarith
      have hinv3 : ((y - xiStar) ^ 3)⁻¹ ≤ (ρ1 ^ 3)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ1.le hBr 3)
      have hinv2 : ((y - xiStar) ^ 2)⁻¹ ≤ (ρ1 ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ1.le hBr 2)
      have hτ3 : |deriv (deriv (deriv langerTau)) y| ≤ Bτ := by
        obtain ⟨-, -, -, -, -, -, h⟩ := hbj y hyx hy1; exact h
      have hτ2 : |deriv (deriv langerTau) y| ≤ Bτ := by
        obtain ⟨-, -, -, -, -, h, -⟩ := hbj y hyx hy1; exact h
      have hdev : deriv (tauHat P c) =ᶠ[𝓝 y] T1 := by
        filter_upwards [Ioi_mem_nhds hyx] with v hv using (hch v hv).1.deriv
      refine ⟨T3 y, ((hch y hyx).2.2).congr_of_eventuallyEq hFev,
        ((hch y hyx).2.1.congr_of_eventuallyEq hdev).differentiableAt, ?_, ?_⟩
      · have h1 : |T3 y| ≤ |T3 y - deriv (deriv (deriv langerTau)) y| + |deriv (deriv (deriv langerTau)) y| := by
          have := abs_add_le (T3 y - deriv (deriv (deriv langerTau)) y) (deriv (deriv (deriv langerTau)) y)
          simpa using this
        have h2 : BΨ * (c⁻¹ * ((y - xiStar) ^ 3)⁻¹) ≤ BΨ * (ρ1 ^ 3)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ hBΨ.le
          calc c⁻¹ * ((y - xiStar) ^ 3)⁻¹ ≤ 1 * (ρ1 ^ 3)⁻¹ :=
                mul_le_mul hcinv hinv3 (by positivity) zero_le_one
            _ = _ := one_mul _
        linarith
      · have hFy : F y = T2 y := hFev.eq_of_nhds
        rw [hFy]
        have h1 : |T2 y| ≤ |T2 y - deriv (deriv langerTau) y| + |deriv (deriv langerTau) y| := by
          have := abs_add_le (T2 y - deriv (deriv langerTau) y) (deriv (deriv langerTau) y)
          simpa using this
        have h2 : BΨ * (c⁻¹ * ((y - xiStar) ^ 2)⁻¹) ≤ BΨ * (ρ1 ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ hBΨ.le
          calc c⁻¹ * ((y - xiStar) ^ 2)⁻¹ ≤ 1 * (ρ1 ^ 2)⁻¹ :=
                mul_le_mul hcinv hinv2 (by positivity) zero_le_one
            _ = _ := one_mul _
        refine le_trans ?_ (le_max_right _ _)
        rw [hM2]; linarith
  choose! G hGd hGdf hGb hFb using hcore
  intro t ht
  refine ⟨hGdf t ht, (hGd t ht).differentiableAt, ?_, fun s hs => ?_⟩
  · have := hFb t ht
    linarith
  · have key := (convex_Icc (xiStar - ρ) (xiStar + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F) (f' := G) (C := max M3 M2 + 1) (fun y hy => (hGd y hy).hasDerivWithinAt)
      (fun y hy => by rw [Real.norm_eq_abs]; have := hGb y hy; have := le_max_left M3 M2; linarith) hs ht
    simpa [Real.norm_eq_abs] using key


/-- **Uniform `σ̂' > 0` window.**  The radius `r1` is absolute; `c_1` depends on `P`. -/
theorem sigmaHat_window_unif : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 →
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      xsplit P c ≤ xiStar + 1 ∧ ∀ x : ℝ, xiStar - r1 ≤ x → x ≤ xsplit P c →
        ∃ d : ℝ, HasDerivAt (sigmaHat P c) d x ∧ 0 < d := by
  obtain ⟨r1, hr1, hr1ξ, hq⟩ := tauHat_deriv_quarter_unif
  refine ⟨r1, hr1, hr1ξ, fun P hν => ?_⟩
  obtain ⟨c1a, hc1a, h⟩ := hq P
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, ht⟩ := tilde_derivs P hν
  refine ⟨max (max c1a c1t) (2 / P.ν0), ?_, fun c hc => ?_⟩
  · have := le_max_left c1a c1t
    linarith [le_max_left (max c1a c1t) (2 / P.ν0)]
  have hca : c1a ≤ c := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hc)
  have hct : c1t ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hc)
  have hcN : 2 / P.ν0 ≤ c := le_trans (le_max_right _ _) hc
  have hc0 : 0 < c := by linarith
  obtain ⟨t1, t2, t3, -, -, hN⟩ := ht c hct
  have hNge := (nsplit_ge P hcN).1
  have hxs : xsplit P c ≤ xiStar + 1 := by
    obtain ⟨-, h2, -⟩ := hN (Nsplit P c : ℝ) hNge (by
      have : (Nsplit P c : ℝ) ≤ 2 * (Nsplit P c : ℝ) := by linarith
      exact this)
    exact h2
  refine ⟨hxs, fun x hx1 hx2 => ?_⟩
  obtain ⟨d, hd, hd4⟩ := h c hca x hx1 (by linarith)
  refine ⟨d / lam c, hd.div_const (lam c), ?_⟩
  have := lam_pos' hc0
  positivity

/-- **Uniform `σ̂` is `C¹` on a window.**  The radius `ρ` and the bound `M` are absolute; `c_1` depends on `P`. -/
theorem sigmaHat_c1_window_unif : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ContinuousOn (sigmaHat P c) (Icc (xiStar - ρ) (xiStar + 2)) ∧
      ContinuousOn (deriv (sigmaHat P c)) (Icc (xiStar - ρ) (xiStar + 2)) := by
  obtain ⟨ρ, M, hρ, hρξ, hM, h⟩ := tauHat_lip_unif
  refine ⟨ρ, hρ, hρξ, fun P => ?_⟩
  obtain ⟨c1, hc1, h'⟩ := h P
  refine ⟨c1, hc1, fun c hc => ⟨?_, ?_⟩⟩
  · intro t ht
    exact ((h' c hc t ht).1.div_const (lam c)).continuousAt.continuousWithinAt
  · have hd : ∀ t, deriv (sigmaHat P c) t = deriv (tauHat P c) t / lam c := fun t => by
      unfold sigmaHat; exact deriv_div_const _
    have hlip : LipschitzOnWith ⟨M, hM.le⟩ (deriv (tauHat P c)) (Icc (xiStar - ρ) (xiStar + 2)) := by
      refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
      rw [Real.dist_eq, Real.dist_eq]
      exact (h' c hc t ht).2.2 s hs
    have hc2 : ContinuousOn (deriv (tauHat P c)) (Icc (xiStar - ρ) (xiStar + 2)) := hlip.continuousOn
    rw [continuousOn_congr (fun t _ => hd t)]
    exact hc2.div_const _

/-- **Uniform interval integrability** of the integrand of the integral clause of `E7`; the radius `ρ` is absolute. -/
theorem e7_hint_unif : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : UpperParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c d : ℝ, c1 ≤ c → ∀ (Xi : ℝ → ℝ), Continuous Xi → ∀ lo X : ℝ, xiStar - ρ ≤ lo → lo ≤ X → X ≤ xiStar + 2 →
    IntervalIntegrable (fun x =>
      ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| *
        deriv (sigmaHat P.toCutoffParams c) x) volume lo X := by
  obtain ⟨ρ, hρ, hρξ, h⟩ := sigmaHat_c1_window_unif
  refine ⟨ρ, hρ, hρξ, fun P => ?_⟩
  obtain ⟨c1, hc1, h'⟩ := h P.toCutoffParams
  refine ⟨c1, hc1, fun c d hc Xi hXi lo X hlo hloX hX => ?_⟩
  obtain ⟨hσ, hσ'⟩ := h' c hc
  have hsub : Icc lo X ⊆ Icc (xiStar - ρ) (xiStar + 2) := Icc_subset_Icc hlo hX
  refine ContinuousOn.intervalIntegrable_of_Icc hloX ?_
  have hW : ContinuousOn (fun x => ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖) (Icc lo X) :=
    ((continuous_Wtip P c d).comp_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul (hσ.mono hsub)).neg))).norm
  exact (hW.mul ((hXi.sub continuous_const).abs.continuousOn)).mul (hσ'.mono hsub)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_deriv_quarter_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_deriv_quarter_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_lip_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_lip_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_lip2_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_lip2_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_window_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_window_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_c1_window_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_c1_window_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_hint_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_hint_unif

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Uniform window of `τ̂' ≥ 1/4`.**  The radius `r1` is absolute; `c_1` depends on `P`. -/
theorem tauHat_deriv_quarter_unifOf (D : OuterTipDatum) : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar - r1 ≤ x → x ≤ xiStar + 1 →
      ∃ d : ℝ, HasDerivAt (tauHatOf D P c) d x ∧ 1 / 4 ≤ d := by
  obtain ⟨τ0, M, hτ0, hM, hψ⟩ := psiDeltaOf_near_zero D (UpperE0.e0Of D)
  obtain ⟨ρ, hρ, hρξ, hnear⟩ := langerTau_near_tip hτ0
  refine ⟨ρ, hρ, hρξ, fun P => ?_⟩
  obtain ⟨B, Kw, hB, hKw, c1', hc1', hj⟩ := tauHatOf_jet2 D P
  refine ⟨max (max c1' (2 * M)) (max (Kw / ρ + 1) ((16 * P.Kδ) ^ 2 + 1)), ?_, fun c hc x hx1 hx2 => ?_⟩
  · have := le_max_left c1' (2 * M)
    have := le_max_left (max c1' (2 * M)) (max (Kw / ρ + 1) ((16 * P.Kδ) ^ 2 + 1))
    linarith
  have hcA : c1' ≤ c := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hc)
  have hcM : 2 * M ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hc)
  have hcK : Kw / ρ + 1 ≤ c := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hc)
  have hcD : (16 * P.Kδ) ^ 2 + 1 ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc)
  have hKd := P.Kδ_pos
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1
  have hδ1 := delta_lt_quarter P hcD
  by_cases hnr : x ≤ xiStar + ρ
  · obtain ⟨hτ, hτ'⟩ := hnear x (by rw [abs_le]; constructor <;> linarith)
    obtain ⟨d, hd, hdM⟩ := (hψ (delta P c) hδ0 hδ1).2 (langerTau x) (by linarith)
    have hx0 : 0 < x := by linarith [xiStar_pos]
    have hτd : HasDerivAt langerTau (deriv langerTau x) x :=
      (((contDiffOn_langerTau 1).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hx0)).hasDerivAt
    have hcomp := (hd.comp x hτd)
    have hsum := hτd.add (hcomp.const_mul c⁻¹)
    refine ⟨_, hsum, ?_⟩
    have hcc : 0 < c⁻¹ := inv_pos.2 hc0
    have hdc : |c⁻¹ * d| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hcc]
      calc c⁻¹ * |d| ≤ c⁻¹ * M := mul_le_mul_of_nonneg_left hdM hcc.le
        _ ≤ 1 / 2 := by rw [inv_mul_le_iff₀ hc0]; linarith
    have hge : -(1 / 2) ≤ c⁻¹ * d := by linarith [(abs_le.1 hdc).1]
    show 1 / 4 ≤ deriv langerTau x + c⁻¹ * (d * deriv langerTau x)
    nlinarith only [hge, hτ']
  · push Not at hnr
    obtain ⟨t1, t2, t3, hch, hb⟩ := hj c hcA
    have hKc : Kw / c ≤ ρ := by
      rw [div_le_iff₀ hc0]
      have : Kw / ρ * ρ = Kw := by field_simp
      nlinarith only [this, hcK, hρ]
    have := (hb x (by linarith) hx2).1
    exact ⟨t1 x, (hch x (by linarith [xiStar_pos, hρ, hKc, show 0 < Kw / c by positivity])).1, by linarith⟩


/-- **Uniform `τ̂` Lipschitz window.**  The radius `ρ` and the Lipschitz constant `M` are absolute; `c_1` depends on `P`. -/
theorem tauHat_lip_unifOf (D : OuterTipDatum) : ∃ ρ M : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < M ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc (xiStar - ρ) (xiStar + 2), DifferentiableAt ℝ (tauHatOf D P c) t ∧
      1 / 4 ≤ deriv (tauHatOf D P c) t ∧
      ∀ s ∈ Icc (xiStar - ρ) (xiStar + 2), |deriv (tauHatOf D P c) t - deriv (tauHatOf D P c) s| ≤ M * |t - s| := by
  have hxs := xiStar_pos
  obtain ⟨τ0, M0, hτ0, hM0, hψ⟩ := psiDeltaOf_d2 D
  obtain ⟨ρ1, hρ1, hρ1ξ, hnear⟩ := langerTau_near_tip (τ0 := τ0 / 2) (by positivity)
  obtain ⟨r1, hr1, hr1ξ, hq⟩ := tauHat_deriv_quarter_unifOf D
  set ρ := min ρ1 r1 with hρdef
  have hρ0 : 0 < ρ := lt_min hρ1 hr1
  have hρξ : ρ < xiStar := lt_of_le_of_lt (min_le_left _ _) hρ1ξ
  have hρ1' : ρ ≤ ρ1 := min_le_left _ _
  have hρ2' : ρ ≤ r1 := min_le_right _ _
  obtain ⟨B, hB⟩ := langerTau_deriv_bound_compact3 (a := xiStar - ρ) (b := xiStar + 2) (by linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB xiStar ⟨by linarith, by linarith⟩).1
  set M : ℝ := B * (1 + M0) + B ^ 2 * M0 with hMdef
  have hM0' : 0 ≤ M := by positivity
  refine ⟨ρ, M + 1, hρ0, hρξ, by positivity, fun P => ?_⟩
  obtain ⟨c1q, hc1q, hq⟩ := hq P
  refine ⟨max c1q (max (max 1 ((16 * P.Kδ) ^ 2 + 1)) (2 * M0)), le_max_of_le_right (le_max_of_le_left (le_max_left _ _)), ?_⟩
  intro c hc t ht
  have hcq : c1q ≤ c := (le_max_left _ _).trans hc
  have hcD : (16 * P.Kδ) ^ 2 + 1 ≤ c :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hcM : 2 * M0 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hKd := P.Kδ_pos
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1
  have hδ1 := delta_lt_quarter P hcD
  have hcinv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1.le
  have hcinv0 : 0 < c⁻¹ := inv_pos.2 hc0
  -- pointwise facts on the interval
  have hpt : ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), 0 < y ∧ -(τ0 / 4) < langerTau y := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    refine ⟨hy0, ?_⟩
    rcases le_or_gt xiStar y with h | h
    · have := langerTau_strictMonoOn.monotoneOn (Set.mem_Ioi.2 hxs) (Set.mem_Ioi.2 hy0) h
      rw [langerTau_xiStar] at this
      linarith
    · have := (hnear y (by rw [abs_le]; constructor <;> linarith [hy.1])).1
      have h2 := (abs_lt.1 this).1
      linarith
  set g : ℝ → ℝ := fun y => deriv langerTau y +
    c⁻¹ * (deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau y) * deriv langerTau y) with hg
  have hTd : ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), HasDerivAt (tauHatOf D P c) (g y) y := by
    intro y hy
    obtain ⟨hy0, hyτ⟩ := hpt y hy
    obtain ⟨hd1, -, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau y) hyτ
    have h1 := hd1.hasDerivAt.comp y (hasDerivAt_langerTau_pos hy0)
    exact (hasDerivAt_langerTau_pos hy0).add (h1.const_mul c⁻¹)
  have hD2 : ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), HasDerivAt g
      (deriv (deriv langerTau) y + c⁻¹ * (deriv (deriv (UpperE0.psiDeltaOf D (delta P c))) (langerTau y) * deriv langerTau y *
        deriv langerTau y + deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau y) * deriv (deriv langerTau) y)) y := by
    intro y hy
    obtain ⟨hy0, hyτ⟩ := hpt y hy
    obtain ⟨-, hd2, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau y) hyτ
    have h1 := hd2.hasDerivAt.comp y (hasDerivAt_langerTau_pos hy0)
    have h2 := h1.mul (hasDerivAt_deriv_langerTau hy0)
    exact (hasDerivAt_deriv_langerTau hy0).add (h2.const_mul c⁻¹)
  have hbd : ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2),
      ‖deriv (deriv langerTau) y + c⁻¹ * (deriv (deriv (UpperE0.psiDeltaOf D (delta P c))) (langerTau y) * deriv langerTau y *
        deriv langerTau y + deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau y) * deriv (deriv langerTau) y)‖ ≤ M + 1 := by
    intro y hy
    obtain ⟨hy0, hyτ⟩ := hpt y hy
    obtain ⟨-, -, hb1, hb2⟩ := hψ (delta P c) hδ0 hδ1 (langerTau y) hyτ
    obtain ⟨hB1, hB2, -⟩ := hB y hy
    rw [Real.norm_eq_abs]
    set a1 := deriv langerTau y
    set a2 := deriv (deriv langerTau) y
    set p1 := deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau y)
    set p2 := deriv (deriv (UpperE0.psiDeltaOf D (delta P c))) (langerTau y)
    have e1 : |p2 * a1 * a1| ≤ M0 * B ^ 2 := by
      rw [abs_mul, abs_mul]
      have : |a1| * |a1| ≤ B * B := mul_le_mul hB1 hB1 (abs_nonneg _) hB0
      calc |p2| * |a1| * |a1| = |p2| * (|a1| * |a1|) := by ring
        _ ≤ M0 * (B * B) := mul_le_mul hb2 this (by positivity) hM0.le
        _ = M0 * B ^ 2 := by ring
    have e2 : |p1 * a2| ≤ M0 * B := by
      rw [abs_mul]; exact mul_le_mul hb1 hB2 (abs_nonneg _) hM0.le
    have e3 : |p2 * a1 * a1 + p1 * a2| ≤ M0 * B ^ 2 + M0 * B := (abs_add_le _ _).trans (add_le_add e1 e2)
    have e4 : |c⁻¹ * (p2 * a1 * a1 + p1 * a2)| ≤ M0 * B ^ 2 + M0 * B := by
      rw [abs_mul, abs_of_pos hcinv0]
      calc c⁻¹ * |p2 * a1 * a1 + p1 * a2| ≤ 1 * (M0 * B ^ 2 + M0 * B) :=
            mul_le_mul hcinv e3 (abs_nonneg _) zero_le_one
        _ = _ := by ring
    calc |a2 + c⁻¹ * (p2 * a1 * a1 + p1 * a2)| ≤ |a2| + |c⁻¹ * (p2 * a1 * a1 + p1 * a2)| := abs_add_le _ _
      _ ≤ B + (M0 * B ^ 2 + M0 * B) := add_le_add hB2 e4
      _ ≤ M + 1 := by nlinarith only [hMdef, hB0, hM0]
  have hfg : ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), deriv (tauHatOf D P c) y = g y := fun y hy => (hTd y hy).deriv
  refine ⟨(hTd t ht).differentiableAt, ?_, fun s hs => ?_⟩
  · rcases lt_or_ge (xiStar + 1) t with h1 | h1
    · rw [hfg t ht]
      obtain ⟨hy0, hyτ⟩ := hpt t ht
      obtain ⟨-, -, hb1, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau t) hyτ
      have hge := langerTau_deriv_ge (x := t) (by linarith)
      have hdc : |c⁻¹ * deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau t)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hcinv0]
        calc c⁻¹ * |deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau t)| ≤ c⁻¹ * M0 :=
              mul_le_mul_of_nonneg_left hb1 hcinv0.le
          _ ≤ 1 / 2 := by rw [inv_mul_le_iff₀ hc0]; linarith
      have := (abs_le.1 hdc).1
      show 1 / 4 ≤ deriv langerTau t + c⁻¹ * (deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau t) * deriv langerTau t)
      nlinarith only [this, hge]
    · obtain ⟨d, hd, hd4⟩ := hq c (le_trans (le_max_left _ _) hc) t (by linarith [ht.1]) h1
      rw [hd.deriv]; exact hd4
  · have key := (convex_Icc (xiStar - ρ) (xiStar + 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv (tauHatOf D P c)) (f' := fun y => deriv (deriv langerTau) y + c⁻¹ *
        (deriv (deriv (UpperE0.psiDeltaOf D (delta P c))) (langerTau y) * deriv langerTau y * deriv langerTau y +
          deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau y) * deriv (deriv langerTau) y)) (C := M + 1)
      (fun y hy => ((hD2 y hy).hasDerivWithinAt).congr (fun z hz => hfg z hz) (hfg y hy)) hbd hs ht
    simpa [Real.norm_eq_abs] using key


/-- **Uniform `τ̂''` window.**  The radius `ρ` is absolute; `M` and `c_1` depend on `P` (through the jet `tauHat_jet P`). -/
theorem tauHat_lip2_unifOf (D : OuterTipDatum) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : CutoffParams, ∃ M c1 : ℝ, 0 < M ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1), DifferentiableAt ℝ (deriv (tauHatOf D P c)) t ∧
      DifferentiableAt ℝ (deriv (deriv (tauHatOf D P c))) t ∧ |deriv (deriv (tauHatOf D P c)) t| ≤ M ∧
      ∀ s ∈ Icc (xiStar - ρ) (xiStar + 1),
        |deriv (deriv (tauHatOf D P c)) t - deriv (deriv (tauHatOf D P c)) s| ≤ M * |t - s| := by
  have hxs := xiStar_pos
  obtain ⟨τ0, M0, hτ0, hM0, hψ⟩ := psiDeltaOf_d3 D
  obtain ⟨ρ1, hρ1, hρ1ξ, hnear⟩ := langerTau_near_tip (τ0 := τ0 / 4) (by positivity)
  obtain ⟨B, hB⟩ := langerTau_deriv_bound_compact3 (a := xiStar / 2) (b := xiStar + 1) (by linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB xiStar ⟨by linarith, by linarith⟩).1
  set ρ := ρ1 / 2 with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρξ : ρ < xiStar := by linarith
  refine ⟨ρ, hρ0, hρξ, fun P => ?_⟩
  obtain ⟨Bτ, BΨ, hBτ, hBΨ, c1j, hc1j, hj⟩ := tauHatOf_jet D P
  set M3 : ℝ := B + M0 * (B ^ 3 + 3 * B ^ 2 + B) + (Bτ + BΨ * (ρ1 ^ 3)⁻¹) with hM3
  have hM3' : 0 ≤ M3 := by positivity
  have hM3a : B + M0 * (B ^ 2 + B) ≤ M3 := by
    have h1 : 0 ≤ BΨ * (ρ1 ^ 3)⁻¹ := by positivity
    have h2 : B ^ 2 ≤ B ^ 3 + B ^ 2 := by nlinarith [pow_nonneg hB0 3, sq_nonneg B]
    nlinarith [mul_le_mul_of_nonneg_left h2 hM0.le, mul_nonneg hM0.le (pow_nonneg hB0 3),
      mul_nonneg hM0.le (sq_nonneg B), mul_nonneg hM0.le hB0]
  have hM3b : Bτ + BΨ * (ρ1 ^ 3)⁻¹ ≤ M3 := by
    have : 0 ≤ B + M0 * (B ^ 3 + 3 * B ^ 2 + B) := by positivity
    linarith
  -- bound on `T2` away from the tip is needed too
  set M2 : ℝ := Bτ + BΨ * ((ρ1 ^ 2)⁻¹) with hM2
  refine ⟨max M3 M2 + 1, max c1j (max 1 ((16 * P.Kδ) ^ 2 + 1)), by positivity,
    le_max_of_le_right (le_max_left _ _), ?_⟩
  intro c hc
  have hcj : c1j ≤ c := (le_max_left _ _).trans hc
  have hcD : (16 * P.Kδ) ^ 2 + 1 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hKd := P.Kδ_pos
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hcinv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1.le
  have hcinv0 : 0 < c⁻¹ := inv_pos.2 hc0
  have hδ0 := delta_pos P hc1
  have hδ1 := delta_lt_quarter P hcD
  obtain ⟨T1, T2, T3, hch, hbj⟩ := hj c hcj
  set F := deriv (deriv (tauHatOf D P c)) with hF
  have hcore : ∀ y ∈ Icc (xiStar - ρ) (xiStar + 1), ∃ G : ℝ, HasDerivAt F G y ∧ DifferentiableAt ℝ (deriv (tauHatOf D P c)) y ∧ |G| ≤ M3 ∧ |F y| ≤ max M3 M2 := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    rcases lt_or_ge (y - xiStar) ρ1 with hA | hBr
    · -- near the tip
      set N : Set ℝ := {z | |z - xiStar| < ρ1} with hNdef
      have hNo : IsOpen N := isOpen_lt (by fun_prop) continuous_const
      have hyN : y ∈ N := by
        show |y - xiStar| < ρ1
        rw [abs_lt]; constructor <;> linarith [hy.1]
      have hpt : ∀ z ∈ N, 0 < z ∧ |langerTau z| < τ0 / 8 := by
        intro z hz
        have hz' : |z - xiStar| < ρ1 := hz
        have := (abs_lt.1 hz')
        refine ⟨by linarith, ?_⟩
        have h := (hnear z hz'.le).1
        linarith
      set g : ℝ → ℝ := fun z => deriv langerTau z +
        c⁻¹ * (deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau z) * deriv langerTau z) with hg
      have hTd : ∀ z ∈ N, HasDerivAt (tauHatOf D P c) (g z) z := by
        intro z hz
        obtain ⟨hz0, hzτ⟩ := hpt z hz
        obtain ⟨hd1, -, -, -, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau z) hzτ
        have h1 := hd1.comp z (hasDerivAt_langerTau_pos hz0)
        exact (hasDerivAt_langerTau_pos hz0).add (h1.const_mul c⁻¹)
      set g2 : ℝ → ℝ := fun z => deriv (deriv langerTau) z + c⁻¹ * (deriv (deriv (UpperE0.psiDeltaOf D (delta P c))) (langerTau z) *
        deriv langerTau z * deriv langerTau z + deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau z) * deriv (deriv langerTau) z)
        with hg2
      have hgd : ∀ z ∈ N, HasDerivAt g (g2 z) z := by
        intro z hz
        obtain ⟨hz0, hzτ⟩ := hpt z hz
        obtain ⟨-, hd2, -, -, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau z) hzτ
        have h1 := hd2.comp z (hasDerivAt_langerTau_pos hz0)
        have h2 := h1.mul (hasDerivAt_deriv_langerTau hz0)
        exact (hasDerivAt_deriv_langerTau hz0).add (h2.const_mul c⁻¹)
      have hFg : ∀ z ∈ N, F z = g2 z := by
        intro z hz
        have hev : deriv (tauHatOf D P c) =ᶠ[𝓝 z] g := by
          filter_upwards [hNo.mem_nhds hz] with w hw using (hTd w hw).deriv
        rw [hF, hev.deriv_eq]
        exact (hgd z hz).deriv
      have hFev : F =ᶠ[𝓝 y] g2 := by
        filter_upwards [hNo.mem_nhds hyN] with w hw using hFg w hw
      obtain ⟨hy0', hyτ⟩ := hpt y hyN
      obtain ⟨-, hd2, hd3, hb1, hb2, hb3⟩ := hψ (delta P c) hδ0 hδ1 (langerTau y) hyτ
      have hyI : y ∈ Icc (xiStar / 2) (xiStar + 1) := ⟨by linarith [hy.1], hy.2⟩
      obtain ⟨hB1, hB2, hB3⟩ := hB y hyI
      set a1 := deriv langerTau y
      set a2 := deriv (deriv langerTau) y
      set a3 := deriv (deriv (deriv langerTau)) y
      set p1 := deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau y)
      set p2 := deriv (deriv (UpperE0.psiDeltaOf D (delta P c))) (langerTau y)
      set p3 := deriv (deriv (deriv (UpperE0.psiDeltaOf D (delta P c)))) (langerTau y)
      have h2 := hd3.comp y (hasDerivAt_langerTau_pos hy0)
      have h2' := hd2.comp y (hasDerivAt_langerTau_pos hy0)
      have hmul1 := (h2.mul (hasDerivAt_deriv_langerTau hy0)).mul (hasDerivAt_deriv_langerTau hy0)
      have hmul2 := h2'.mul (hasDerivAt_deriv2_langerTau hy0)
      have hGd : HasDerivAt g2 (a3 + c⁻¹ * ((((p3 * a1) * a1 + p2 * a2) * a1 + (p2 * a1) * a2) +
          ((p2 * a1) * a2 + p1 * a3))) y :=
        (hasDerivAt_deriv2_langerTau hy0).add ((hmul1.add hmul2).const_mul c⁻¹)
      have hdev : deriv (tauHatOf D P c) =ᶠ[𝓝 y] g := by
        filter_upwards [hNo.mem_nhds hyN] with w hw using (hTd w hw).deriv
      refine ⟨_, hGd.congr_of_eventuallyEq hFev, ((hgd y hyN).congr_of_eventuallyEq hdev).differentiableAt, ?_, ?_⟩
      · have t1 : |p3 * a1 * a1 * a1| ≤ M0 * B * B * B := by simp only [abs_mul]; gcongr
        have t2 : |p2 * a2 * a1| ≤ M0 * B * B := by simp only [abs_mul]; gcongr
        have t3 : |p2 * a1 * a2| ≤ M0 * B * B := by simp only [abs_mul]; gcongr
        have t4 : |p1 * a3| ≤ M0 * B := by simp only [abs_mul]; gcongr
        have e : (((p3 * a1) * a1 + p2 * a2) * a1 + (p2 * a1) * a2) + ((p2 * a1) * a2 + p1 * a3) =
            p3 * a1 * a1 * a1 + p2 * a2 * a1 + p2 * a1 * a2 + p2 * a1 * a2 + p1 * a3 := by ring
        have hin : |(((p3 * a1) * a1 + p2 * a2) * a1 + (p2 * a1) * a2) + ((p2 * a1) * a2 + p1 * a3)| ≤
            M0 * (B ^ 3 + 3 * B ^ 2 + B) := by
          rw [e]
          have := abs_le.1 t1; have := abs_le.1 t2; have := abs_le.1 t3; have := abs_le.1 t4
          rw [abs_le]; constructor <;> linarith
        have hc' : |c⁻¹ * ((((p3 * a1) * a1 + p2 * a2) * a1 + (p2 * a1) * a2) + ((p2 * a1) * a2 + p1 * a3))| ≤
            M0 * (B ^ 3 + 3 * B ^ 2 + B) := by
          rw [abs_mul, abs_of_pos hcinv0]
          calc _ ≤ 1 * |(((p3 * a1) * a1 + p2 * a2) * a1 + (p2 * a1) * a2) + ((p2 * a1) * a2 + p1 * a3)| :=
                mul_le_mul hcinv le_rfl (abs_nonneg _) zero_le_one
            _ ≤ _ := by rw [one_mul]; exact hin
        refine (abs_add_le _ _).trans ?_
        have h5 := add_le_add hB3 hc'
        have : 0 ≤ BΨ * (ρ1 ^ 3)⁻¹ := by positivity
        have : 0 ≤ Bτ := hBτ.le
        rw [hM3]; linarith
      · rw [hF] at hFg ⊢
        have : deriv (deriv (tauHatOf D P c)) y = g2 y := hFg y hyN
        rw [this]
        have t1 : |p2 * a1 * a1| ≤ M0 * B * B := by simp only [abs_mul]; gcongr
        have t2 : |p1 * a2| ≤ M0 * B := by simp only [abs_mul]; gcongr
        have hc' : |c⁻¹ * (p2 * a1 * a1 + p1 * a2)| ≤ M0 * B * B + M0 * B := by
          rw [abs_mul, abs_of_pos hcinv0]
          calc _ ≤ 1 * |p2 * a1 * a1 + p1 * a2| := mul_le_mul hcinv le_rfl (abs_nonneg _) zero_le_one
            _ ≤ _ := by
              rw [one_mul]
              exact (abs_add_le _ _).trans (add_le_add t1 t2)
        refine le_trans ?_ (le_max_left _ _)
        refine (abs_add_le _ _).trans ?_
        have h5 := add_le_add hB2 hc'
        have : M0 * B * B = M0 * B ^ 2 := by ring
        linarith
    · -- away from the tip
      have hyx : xiStar < y := by linarith
      have hy1 : y - xiStar ≤ 1 := by linarith [hy.2]
      have hFev : F =ᶠ[𝓝 y] T2 := by
        filter_upwards [Ioi_mem_nhds hyx] with w hw
        have hev : deriv (tauHatOf D P c) =ᶠ[𝓝 w] T1 := by
          filter_upwards [Ioi_mem_nhds hw] with v hv using (hch v hv).1.deriv
        rw [hF, hev.deriv_eq]
        exact (hch w hw).2.1.deriv
      obtain ⟨-, -, b2, b3, -, -, -⟩ := hbj y hyx hy1
      have hr0 : 0 < y - xiStar := by linarith
      have hinv3 : ((y - xiStar) ^ 3)⁻¹ ≤ (ρ1 ^ 3)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ1.le hBr 3)
      have hinv2 : ((y - xiStar) ^ 2)⁻¹ ≤ (ρ1 ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ1.le hBr 2)
      have hτ3 : |deriv (deriv (deriv langerTau)) y| ≤ Bτ := by
        obtain ⟨-, -, -, -, -, -, h⟩ := hbj y hyx hy1; exact h
      have hτ2 : |deriv (deriv langerTau) y| ≤ Bτ := by
        obtain ⟨-, -, -, -, -, h, -⟩ := hbj y hyx hy1; exact h
      have hdev : deriv (tauHatOf D P c) =ᶠ[𝓝 y] T1 := by
        filter_upwards [Ioi_mem_nhds hyx] with v hv using (hch v hv).1.deriv
      refine ⟨T3 y, ((hch y hyx).2.2).congr_of_eventuallyEq hFev,
        ((hch y hyx).2.1.congr_of_eventuallyEq hdev).differentiableAt, ?_, ?_⟩
      · have h1 : |T3 y| ≤ |T3 y - deriv (deriv (deriv langerTau)) y| + |deriv (deriv (deriv langerTau)) y| := by
          have := abs_add_le (T3 y - deriv (deriv (deriv langerTau)) y) (deriv (deriv (deriv langerTau)) y)
          simpa using this
        have h2 : BΨ * (c⁻¹ * ((y - xiStar) ^ 3)⁻¹) ≤ BΨ * (ρ1 ^ 3)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ hBΨ.le
          calc c⁻¹ * ((y - xiStar) ^ 3)⁻¹ ≤ 1 * (ρ1 ^ 3)⁻¹ :=
                mul_le_mul hcinv hinv3 (by positivity) zero_le_one
            _ = _ := one_mul _
        linarith
      · have hFy : F y = T2 y := hFev.eq_of_nhds
        rw [hFy]
        have h1 : |T2 y| ≤ |T2 y - deriv (deriv langerTau) y| + |deriv (deriv langerTau) y| := by
          have := abs_add_le (T2 y - deriv (deriv langerTau) y) (deriv (deriv langerTau) y)
          simpa using this
        have h2 : BΨ * (c⁻¹ * ((y - xiStar) ^ 2)⁻¹) ≤ BΨ * (ρ1 ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ hBΨ.le
          calc c⁻¹ * ((y - xiStar) ^ 2)⁻¹ ≤ 1 * (ρ1 ^ 2)⁻¹ :=
                mul_le_mul hcinv hinv2 (by positivity) zero_le_one
            _ = _ := one_mul _
        refine le_trans ?_ (le_max_right _ _)
        rw [hM2]; linarith
  choose! G hGd hGdf hGb hFb using hcore
  intro t ht
  refine ⟨hGdf t ht, (hGd t ht).differentiableAt, ?_, fun s hs => ?_⟩
  · have := hFb t ht
    linarith
  · have key := (convex_Icc (xiStar - ρ) (xiStar + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F) (f' := G) (C := max M3 M2 + 1) (fun y hy => (hGd y hy).hasDerivWithinAt)
      (fun y hy => by rw [Real.norm_eq_abs]; have := hGb y hy; have := le_max_left M3 M2; linarith) hs ht
    simpa [Real.norm_eq_abs] using key



/-- **Uniform `σ̂' > 0` window.**  The radius `r1` is absolute; `c_1` depends on `P`. -/
theorem sigmaHat_window_unifOf (D : OuterTipDatum) : ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 →
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      xsplitOf D P c ≤ xiStar + 1 ∧ ∀ x : ℝ, xiStar - r1 ≤ x → x ≤ xsplitOf D P c →
        ∃ d : ℝ, HasDerivAt (sigmaHatOf D P c) d x ∧ 0 < d := by
  obtain ⟨r1, hr1, hr1ξ, hq⟩ := tauHat_deriv_quarter_unifOf D
  refine ⟨r1, hr1, hr1ξ, fun P hν => ?_⟩
  obtain ⟨c1a, hc1a, h⟩ := hq P
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, ht⟩ := tilde_derivsOf D P hν
  refine ⟨max (max c1a c1t) (2 / P.ν0), ?_, fun c hc => ?_⟩
  · have := le_max_left c1a c1t
    linarith [le_max_left (max c1a c1t) (2 / P.ν0)]
  have hca : c1a ≤ c := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hc)
  have hct : c1t ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hc)
  have hcN : 2 / P.ν0 ≤ c := le_trans (le_max_right _ _) hc
  have hc0 : 0 < c := by linarith
  obtain ⟨t1, t2, t3, -, -, hN⟩ := ht c hct
  have hNge := (nsplit_ge P hcN).1
  have hxs : xsplitOf D P c ≤ xiStar + 1 := by
    obtain ⟨-, h2, -⟩ := hN (Nsplit P c : ℝ) hNge (by
      have : (Nsplit P c : ℝ) ≤ 2 * (Nsplit P c : ℝ) := by linarith
      exact this)
    exact h2
  refine ⟨hxs, fun x hx1 hx2 => ?_⟩
  obtain ⟨d, hd, hd4⟩ := h c hca x hx1 (by linarith)
  refine ⟨d / lam c, hd.div_const (lam c), ?_⟩
  have := lam_pos' hc0
  positivity


/-- **Uniform `σ̂` is `C¹` on a window.**  The radius `ρ` and the bound `M` are absolute; `c_1` depends on `P`. -/
theorem sigmaHat_c1_window_unifOf (D : OuterTipDatum) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ContinuousOn (sigmaHatOf D P c) (Icc (xiStar - ρ) (xiStar + 2)) ∧
      ContinuousOn (deriv (sigmaHatOf D P c)) (Icc (xiStar - ρ) (xiStar + 2)) := by
  obtain ⟨ρ, M, hρ, hρξ, hM, h⟩ := tauHat_lip_unifOf D
  refine ⟨ρ, hρ, hρξ, fun P => ?_⟩
  obtain ⟨c1, hc1, h'⟩ := h P
  refine ⟨c1, hc1, fun c hc => ⟨?_, ?_⟩⟩
  · intro t ht
    exact ((h' c hc t ht).1.div_const (lam c)).continuousAt.continuousWithinAt
  · have hd : ∀ t, deriv (sigmaHatOf D P c) t = deriv (tauHatOf D P c) t / lam c := fun t => by
      unfold sigmaHatOf; exact deriv_div_const _
    have hlip : LipschitzOnWith ⟨M, hM.le⟩ (deriv (tauHatOf D P c)) (Icc (xiStar - ρ) (xiStar + 2)) := by
      refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
      rw [Real.dist_eq, Real.dist_eq]
      exact (h' c hc t ht).2.2 s hs
    have hc2 : ContinuousOn (deriv (tauHatOf D P c)) (Icc (xiStar - ρ) (xiStar + 2)) := hlip.continuousOn
    rw [continuousOn_congr (fun t _ => hd t)]
    exact hc2.div_const _


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_deriv_quarter_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_deriv_quarter_unifOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_lip_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_lip_unifOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_lip2_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_lip2_unifOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_window_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_window_unifOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_c1_window_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_c1_window_unifOf

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Uniform interval integrability** of the integrand of the integral clause of `E7`; the radius `ρ` is absolute. -/
theorem e7_hint_unifOf (D : UpperDatum) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : UpperParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c d : ℝ, c1 ≤ c → ∀ (Xi : ℝ → ℝ), Continuous Xi → ∀ lo X : ℝ, xiStar - ρ ≤ lo → lo ≤ X → X ≤ xiStar + 2 →
    IntervalIntegrable (fun x =>
      ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| *
        deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) volume lo X := by
  obtain ⟨ρ, hρ, hρξ, h⟩ := sigmaHat_c1_window_unifOf D.toOuterTipDatum
  refine ⟨ρ, hρ, hρξ, fun P => ?_⟩
  obtain ⟨c1, hc1, h'⟩ := h P.toCutoffParams
  refine ⟨c1, hc1, fun c d hc Xi hXi lo X hlo hloX hX => ?_⟩
  obtain ⟨hσ, hσ'⟩ := h' c hc
  have hsub : Icc lo X ⊆ Icc (xiStar - ρ) (xiStar + 2) := Icc_subset_Icc hlo hX
  refine ContinuousOn.intervalIntegrable_of_Icc hloX ?_
  have hW : ContinuousOn (fun x => ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖) (Icc lo X) :=
    ((continuous_WtipOf D P c d).comp_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul (hσ.mono hsub)).neg))).norm
  exact (hW.mul ((hXi.sub continuous_const).abs.continuousOn)).mul (hσ'.mono hsub)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_hint_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_hint_unifOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
