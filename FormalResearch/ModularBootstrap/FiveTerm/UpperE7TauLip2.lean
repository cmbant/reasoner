module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartD3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauLip
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TauJet

/-!
# FIVE-U package E7, part 22: `τ̂''` is bounded and Lipschitz on `[ξ_* - ρ, ξ_* + 1]` (E7.8 input)

`tauHat_lip2`: there are `ρ ∈ (0, ξ_*)`, `M > 0`, `c_1` such that for `c ≥ c_1` and `s, t ∈ [ξ_* - ρ, ξ_* + 1]`:
`τ̂'` is differentiable at `t` with `|τ̂''(t)| ≤ M` and `|τ̂''(t) - τ̂''(s)| ≤ M |t - s|`.
Near the tip (`x < ξ_* + ρ_1`) this uses `τ̂ = τ + c^{-1} Ψ_δ(τ)` with `psiDelta_d3`; away from it (`x ≥ ξ_* + ρ_1`)
the `T_3` bound of `tauHat_jet`.  Constants depend only on the cutoff parameters.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1

lemma abs_mul3_le {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    |x * y * z| ≤ X * Y * Z := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hX) hz (abs_nonneg _) (by positivity)

lemma abs_mul2_le {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hX : 0 ≤ X) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hX

theorem tauHat_lip2 (P : CutoffParams) : ∃ ρ M c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < M ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1), DifferentiableAt ℝ (deriv (tauHat P c)) t ∧
      DifferentiableAt ℝ (deriv (deriv (tauHat P c))) t ∧ |deriv (deriv (tauHat P c)) t| ≤ M ∧
      ∀ s ∈ Icc (xiStar - ρ) (xiStar + 1),
        |deriv (deriv (tauHat P c)) t - deriv (deriv (tauHat P c)) s| ≤ M * |t - s| := by
  have hxs := xiStar_pos
  obtain ⟨τ0, M0, hτ0, hM0, hψ⟩ := psiDelta_d3
  obtain ⟨ρ1, hρ1, hρ1ξ, hnear⟩ := langerTau_near_tip (τ0 := τ0 / 4) (by positivity)
  obtain ⟨Bτ, BΨ, hBτ, hBΨ, c1j, hc1j, hj⟩ := tauHat_jet P
  obtain ⟨B, hB⟩ := langerTau_deriv_bound_compact3 (a := xiStar / 2) (b := xiStar + 1) (by linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB xiStar ⟨by linarith, by linarith⟩).1
  set ρ := ρ1 / 2 with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρξ : ρ < xiStar := by linarith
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
  refine ⟨ρ, max M3 M2 + 1, max c1j (max 1 ((16 * P.Kδ) ^ 2 + 1)), hρ0, hρξ, by positivity,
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

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_lip2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_lip2

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem tauHat_lip2Of (D : OuterTipDatum) (P : CutoffParams) : ∃ ρ M c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < M ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1), DifferentiableAt ℝ (deriv (tauHatOf D P c)) t ∧
      DifferentiableAt ℝ (deriv (deriv (tauHatOf D P c))) t ∧ |deriv (deriv (tauHatOf D P c)) t| ≤ M ∧
      ∀ s ∈ Icc (xiStar - ρ) (xiStar + 1),
        |deriv (deriv (tauHatOf D P c)) t - deriv (deriv (tauHatOf D P c)) s| ≤ M * |t - s| := by
  have hxs := xiStar_pos
  obtain ⟨τ0, M0, hτ0, hM0, hψ⟩ := psiDeltaOf_d3 D
  obtain ⟨ρ1, hρ1, hρ1ξ, hnear⟩ := langerTau_near_tip (τ0 := τ0 / 4) (by positivity)
  obtain ⟨Bτ, BΨ, hBτ, hBΨ, c1j, hc1j, hj⟩ := tauHatOf_jet D P
  obtain ⟨B, hB⟩ := langerTau_deriv_bound_compact3 (a := xiStar / 2) (b := xiStar + 1) (by linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB xiStar ⟨by linarith, by linarith⟩).1
  set ρ := ρ1 / 2 with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρξ : ρ < xiStar := by linarith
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
  refine ⟨ρ, max M3 M2 + 1, max c1j (max 1 ((16 * P.Kδ) ^ 2 + 1)), hρ0, hρξ, by positivity,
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


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_lip2Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_lip2Of

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
