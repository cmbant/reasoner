module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartD2
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiBound

/-!
# FIVE-U package E7, part 20: `τ̂'` is Lipschitz on `[ξ_* - ρ, ξ_* + 2]` (E7.7d)

`tauHat_lip`: there are `ρ ∈ (0, ξ_*)`, `M > 0`, `c_1` such that for `c ≥ c_1` and `s, t ∈ [ξ_* - ρ, ξ_* + 2]`:
`τ̂` is differentiable at `t`, `τ̂'(t) ≥ 1/4` and `|τ̂'(t) - τ̂'(s)| ≤ M |t - s|`.  The constants depend only on the cutoff
parameters (not on `c`, `d`).  The second derivative is `τ''(1 + Ψ'/c) + τ'² Ψ''/c` with the bounded jets of `psiDelta_d2`.
With `lin_approx`/`xiDet_near` (`UpperE7XiBound`) this makes the near-pair bound instantiable on the window.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem tauHat_lip (P : CutoffParams) : ∃ ρ M c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < M ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc (xiStar - ρ) (xiStar + 2), DifferentiableAt ℝ (tauHat P c) t ∧
      1 / 4 ≤ deriv (tauHat P c) t ∧
      ∀ s ∈ Icc (xiStar - ρ) (xiStar + 2), |deriv (tauHat P c) t - deriv (tauHat P c) s| ≤ M * |t - s| := by
  have hxs := xiStar_pos
  obtain ⟨τ0, M0, hτ0, hM0, hψ⟩ := psiDelta_d2
  obtain ⟨ρ1, hρ1, hρ1ξ, hnear⟩ := langerTau_near_tip (τ0 := τ0 / 2) (by positivity)
  obtain ⟨r1, hr1, hr1ξ, c1q, hc1q, hq⟩ := tauHat_deriv_quarter P
  set ρ := min ρ1 r1 with hρdef
  have hρ0 : 0 < ρ := lt_min hρ1 hr1
  have hρξ : ρ < xiStar := lt_of_le_of_lt (min_le_left _ _) hρ1ξ
  have hρ1' : ρ ≤ ρ1 := min_le_left _ _
  have hρ2' : ρ ≤ r1 := min_le_right _ _
  obtain ⟨B, hB⟩ := langerTau_deriv_bound_compact3 (a := xiStar - ρ) (b := xiStar + 2) (by linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB xiStar ⟨by linarith, by linarith⟩).1
  set M : ℝ := B * (1 + M0) + B ^ 2 * M0 with hMdef
  have hM0' : 0 ≤ M := by positivity
  refine ⟨ρ, M + 1, max c1q (max (max 1 ((16 * P.Kδ) ^ 2 + 1)) (2 * M0)), hρ0, hρξ, by positivity, ?_, ?_⟩
  · exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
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

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_lip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_lip

/-- **Near pairs on the window, absolute constants**: for `x ∈ [ξ_* - ρ, ξ_* + 2]`, a site `χ̃_k ∈ [ξ_*, ξ_* + 2]` with
`|x - χ̃_k| ≤ d_1` and `0 < ε'_k ≤ 1/8`:
`|XiDet_k(x)| ≤ C_R ε'² e^{-π|x - χ̃_k|} + C_1 (|x - χ̃_k| + ε'²) T_k`, `T_k = ε̃²/(D̂² + ε̃²)`.
The constants depend only on the cutoff parameters. -/
theorem xiDet_near_win (P : UpperParams) : ∃ ρ C1 CR d1 c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < C1 ∧ 0 < CR ∧ 0 < d1 ∧
    d1 ≤ 1 / 10 ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ {k : ℕ} {x : ℝ}, x ∈ Icc (xiStar - ρ) (xiStar + 2) →
      chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 2) → x ≠ chiTilde P.toCutoffParams c (k : ℝ) →
      |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ d1 → 0 < epsPrime P c k → epsPrime P c k ≤ 1 / 8 →
      |XiDet P c k x| ≤ CR * epsPrime P c k ^ 2 * Real.exp (-π * |x - chiTilde P.toCutoffParams c (k : ℝ)|) +
        C1 * (|x - chiTilde P.toCutoffParams c (k : ℝ)| + epsPrime P c k ^ 2) *
          nearT (epsTil P c k) (dHat P c k x) := by
  have hxs := xiStar_pos
  obtain ⟨ρ0, M, c1, hρ0, hρξ, hM, hc1, hlip⟩ := tauHat_lip P.toCutoffParams
  obtain ⟨CR, hCR, hnear⟩ := xiDet_near
  set ρ := min ρ0 (xiStar / 2) with hρ
  have hρp : 0 < ρ := lt_min hρ0 (by positivity)
  set d1 : ℝ := min (1 / 10) (1 / (40 * M)) with hd1
  have hd1p : 0 < d1 := lt_min (by norm_num) (by positivity)
  refine ⟨ρ, 24 * M + 4, CR, d1, c1, hρp, lt_of_le_of_lt (min_le_left _ _) hρξ, by positivity, hCR, hd1p,
    min_le_left _ _, hc1, fun c hc k x hx hy hxy hd he0 he8 => ?_⟩
  have hρ0' : ρ ≤ ρ0 := min_le_left _ _
  have hρ2 : ρ ≤ xiStar / 2 := min_le_right _ _
  have hx' : x ∈ Icc (xiStar - ρ0) (xiStar + 2) := ⟨by linarith [hx.1], hx.2⟩
  have hy' : chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ0) (xiStar + 2) :=
    ⟨by linarith [hy.1], hy.2⟩
  have hdd : |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ 1 / 10 := hd.trans (min_le_left _ _)
  have hMd : M * |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ 1 / 4 / 10 := by
    have h1 : |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ 1 / (40 * M) := hd.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hcT := hnear P (by linarith) (a := xiStar - ρ0) (b := xiStar + 2) (L := M) (cτ := 1 / 4) (by norm_num) hM.le
    (fun t ht => (hlip c hc t ht).1)
    (fun t ht s hs => (hlip c hc t ht).2.2 s hs) (fun t ht => (hlip c hc t ht).2.1) hx' hy'
    (by linarith [hx.1]) hy.1 hxy hdd hMd he0 he8
  refine hcT.trans ?_
  have hd0 := abs_nonneg (x - chiTilde P.toCutoffParams c (k : ℝ))
  have hT0 := nearT_nonneg (epsTil P c k) (dHat P c k x)
  have hcoef : 2 * (3 * (M * |x - chiTilde P.toCutoffParams c (k : ℝ)| / (1 / 4)) + 2 * epsPrime P c k ^ 2 +
      |x - chiTilde P.toCutoffParams c (k : ℝ)|) ≤
      (24 * M + 4) * (|x - chiTilde P.toCutoffParams c (k : ℝ)| + epsPrime P c k ^ 2) := by
    nlinarith only [hd0, sq_nonneg (epsPrime P c k), hM, mul_nonneg hM.le hd0]
  have := mul_le_mul_of_nonneg_right hcoef hT0
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_near_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_near_win

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem tauHat_lipOf (D : OuterTipDatum) (P : CutoffParams) : ∃ ρ M c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < M ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc (xiStar - ρ) (xiStar + 2), DifferentiableAt ℝ (tauHatOf D P c) t ∧
      1 / 4 ≤ deriv (tauHatOf D P c) t ∧
      ∀ s ∈ Icc (xiStar - ρ) (xiStar + 2), |deriv (tauHatOf D P c) t - deriv (tauHatOf D P c) s| ≤ M * |t - s| := by
  have hxs := xiStar_pos
  obtain ⟨τ0, M0, hτ0, hM0, hψ⟩ := psiDeltaOf_d2 D
  obtain ⟨ρ1, hρ1, hρ1ξ, hnear⟩ := langerTau_near_tip (τ0 := τ0 / 2) (by positivity)
  obtain ⟨r1, hr1, hr1ξ, c1q, hc1q, hq⟩ := tauHatOf_deriv_quarter D P
  set ρ := min ρ1 r1 with hρdef
  have hρ0 : 0 < ρ := lt_min hρ1 hr1
  have hρξ : ρ < xiStar := lt_of_le_of_lt (min_le_left _ _) hρ1ξ
  have hρ1' : ρ ≤ ρ1 := min_le_left _ _
  have hρ2' : ρ ≤ r1 := min_le_right _ _
  obtain ⟨B, hB⟩ := langerTau_deriv_bound_compact3 (a := xiStar - ρ) (b := xiStar + 2) (by linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB xiStar ⟨by linarith, by linarith⟩).1
  set M : ℝ := B * (1 + M0) + B ^ 2 * M0 with hMdef
  have hM0' : 0 ≤ M := by positivity
  refine ⟨ρ, M + 1, max c1q (max (max 1 ((16 * P.Kδ) ^ 2 + 1)) (2 * M0)), hρ0, hρξ, by positivity, ?_, ?_⟩
  · exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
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


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_lipOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_lipOf

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Near pairs on the window, absolute constants**: for `x ∈ [ξ_* - ρ, ξ_* + 2]`, a site `χ̃_k ∈ [ξ_*, ξ_* + 2]` with
`|x - χ̃_k| ≤ d_1` and `0 < ε'_k ≤ 1/8`:
`|XiDet_k(x)| ≤ C_R ε'² e^{-π|x - χ̃_k|} + C_1 (|x - χ̃_k| + ε'²) T_k`, `T_k = ε̃²/(D̂² + ε̃²)`.
The constants depend only on the cutoff parameters. -/
theorem xiDet_near_winOf (D : UpperDatum) (P : UpperParams) : ∃ ρ C1 CR d1 c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < C1 ∧ 0 < CR ∧ 0 < d1 ∧
    d1 ≤ 1 / 10 ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ {k : ℕ} {x : ℝ}, x ∈ Icc (xiStar - ρ) (xiStar + 2) →
      chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 2) → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) →
      |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ d1 → 0 < epsPrimeOf D P c k → epsPrimeOf D P c k ≤ 1 / 8 →
      |XiDetOf D P c k x| ≤ CR * epsPrimeOf D P c k ^ 2 * Real.exp (-π * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|) +
        C1 * (|x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| + epsPrimeOf D P c k ^ 2) *
          nearT (epsTilOf D P c k) (dHatOf D P c k x) := by
  have hxs := xiStar_pos
  obtain ⟨ρ0, M, c1, hρ0, hρξ, hM, hc1, hlip⟩ := tauHat_lipOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨CR, hCR, hnear⟩ := xiDet_nearOf D
  set ρ := min ρ0 (xiStar / 2) with hρ
  have hρp : 0 < ρ := lt_min hρ0 (by positivity)
  set d1 : ℝ := min (1 / 10) (1 / (40 * M)) with hd1
  have hd1p : 0 < d1 := lt_min (by norm_num) (by positivity)
  refine ⟨ρ, 24 * M + 4, CR, d1, c1, hρp, lt_of_le_of_lt (min_le_left _ _) hρξ, by positivity, hCR, hd1p,
    min_le_left _ _, hc1, fun c hc k x hx hy hxy hd he0 he8 => ?_⟩
  have hρ0' : ρ ≤ ρ0 := min_le_left _ _
  have hρ2 : ρ ≤ xiStar / 2 := min_le_right _ _
  have hx' : x ∈ Icc (xiStar - ρ0) (xiStar + 2) := ⟨by linarith [hx.1], hx.2⟩
  have hy' : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ0) (xiStar + 2) :=
    ⟨by linarith [hy.1], hy.2⟩
  have hdd : |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ 1 / 10 := hd.trans (min_le_left _ _)
  have hMd : M * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ 1 / 4 / 10 := by
    have h1 : |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ 1 / (40 * M) := hd.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hcT := hnear P (by linarith) (a := xiStar - ρ0) (b := xiStar + 2) (L := M) (cτ := 1 / 4) (by norm_num) hM.le
    (fun t ht => (hlip c hc t ht).1)
    (fun t ht s hs => (hlip c hc t ht).2.2 s hs) (fun t ht => (hlip c hc t ht).2.1) hx' hy'
    (by linarith [hx.1]) hy.1 hxy hdd hMd he0 he8
  refine hcT.trans ?_
  have hd0 := abs_nonneg (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))
  have hT0 := nearT_nonneg (epsTilOf D P c k) (dHatOf D P c k x)
  have hcoef : 2 * (3 * (M * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| / (1 / 4)) + 2 * epsPrimeOf D P c k ^ 2 +
      |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|) ≤
      (24 * M + 4) * (|x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| + epsPrimeOf D P c k ^ 2) := by
    nlinarith only [hd0, sq_nonneg (epsPrimeOf D P c k), hM, mul_nonneg hM.le hd0]
  have := mul_le_mul_of_nonneg_right hcoef hT0
  linarith


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_near_winOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_near_winOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
