module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpKLink
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpS5
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDivQLemmas
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubSecant
public import FormalResearch.ModularBootstrap.FiveTerm.UpperAmpOdd
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Amp

/-!
# The `k`-links of the secant coefficients `C_1`, `B_1` (`cts:regI-vdC`; `E4`)

`E4`'s `C^up_sub` and `B_1` are built from the explicit amplitude with the Hankel parameter `k = c`, whereas the Hankel identity of
`upperCfu_hankel_of_edgeHyp` carries `k_x = 4π c x/3`.  The parameter enters `ampB` only through `1 + ε_H(k b̄)`
(`ampB_k_close`), so the secant coefficients of `ampB(·, a)` for two values of `k` differ by `O(1/k + 1/k')`:

* `secants_k_close`: for `rs` below a fixed radius, `‖C_0^{(k)} - C_0^{(k')}‖ ≤ K'`, `‖C_1^{(k)} - C_1^{(k')}‖ ≤ 3K'/rs²` and
  `‖B_1^{(k)} - B_1^{(k')}‖ ≤ 2K'/rs` with
  `K' = C e^{M + Ψ r}(1/k + 1/k')` (linearity of `divQ`, `evenPart`, `oddPartI`, and `sec_coeff_bounds` applied to the difference).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.FineOrderSigned

noncomputable section

/-- `ampB` depends on the phase only through its value at `a`. -/
lemma ampB_phase_const (δ k : ℝ) (F ψ : ℂ → ℂ) (s a : ℂ) :
    ampB δ k F ψ s a = ampB δ k F (fun _ => ψ a) s a := rfl

/-- **The `k`-link of `C_1`, `B_1`.**  Class: proved. -/
theorem secants_k_close : ∃ r δ₀ C R : ℝ, 0 < r ∧ 0 < δ₀ ∧ 0 < C ∧ 0 < R ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r →
    ∀ (δ k k' M Ψ : ℝ) (F ψt : ℂ → ℂ) (a : ℝ) (ah σ : ℂ), 0 < δ → δ < δ₀ → 0 < k → 0 < k' →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψt (ball (0 : ℂ) rs) → (∀ a' ∈ ball (0 : ℂ) rs, ‖ψt a'‖ ≤ Ψ) → |a| < rs →
      ‖-ah‖ ≤ rs ^ 2 / 8 → ‖-σ ^ 2‖ ≤ rs ^ 2 / 8 →
        ‖secC0 (ampBa δ k F ψt a) ah - secC0 (ampBa δ k' F ψt a) ah‖ ≤ C * Real.exp (M + Ψ * R) * (1 / k + 1 / k') ∧
        ‖secC1 (ampBa δ k F ψt a) rs ah σ - secC1 (ampBa δ k' F ψt a) rs ah σ‖ ≤
            3 * (C * Real.exp (M + Ψ * R) * (1 / k + 1 / k')) / rs ^ 2 ∧
        ‖secB1 (ampBa δ k F ψt a) ah - secB1 (ampBa δ k' F ψt a) ah‖ ≤
            2 * (C * Real.exp (M + Ψ * R) * (1 / k + 1 / k')) / rs := by
  obtain ⟨rk, δk, Ck, hrk, hδk, hCk, hkc⟩ := ampB_k_close
  obtain ⟨rB, δB, CB, hrB, hδB, hCB, hsm⟩ := ampB_smooth_le
  refine ⟨min rk rB, min δk δB, Ck, rk, lt_min hrk hrB, lt_min hδk hδB, hCk, hrk, ?_⟩
  intro rs hrs hrsr δ k k' M Ψ F ψt a ah σ hδ hδδ hk hk' hFd hFb hψd hψb ha h1 h2
  have hrsk : rs ≤ rk := hrsr.trans (min_le_left _ _)
  have hrsB : rs ≤ rB := hrsr.trans (min_le_right _ _)
  have hδk' : δ < δk := hδδ.trans_le (min_le_left _ _)
  have hδB' : δ < δB := hδδ.trans_le (min_le_right _ _)
  have haC : ‖(a : ℂ)‖ < rs := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hψa : ‖ψt (a : ℂ)‖ ≤ Ψ := hψb _ (mem_ball_zero_iff.mpr haC)
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans hψa
  -- holomorphy of both amplitudes on `ball 0 rs`
  have hhol : ∀ k₀ : ℝ, 0 < k₀ → DifferentiableOn ℂ (ampBa δ k₀ F ψt a) (ball (0 : ℂ) rs) := fun k₀ hk₀ s hs =>
    (ampB_diffAt_s (hsm rs hrs hrsB δ k₀ M Ψ F ψt hδ hδB' hk₀ hFd hFb hψd hψb s (a : ℂ)
      (mem_ball_zero_iff.mp hs) haC).2).differentiableWithinAt
  have hd1 := hhol k hk
  have hd2 := hhol k' hk'
  have hDd : DifferentiableOn ℂ (fun s => ampBa δ k F ψt a s - ampBa δ k' F ψt a s) (ball (0 : ℂ) rs) := hd1.sub hd2
  -- the bound on the difference
  set K' : ℝ := Ck * Real.exp (M + Ψ * rk) * (1 / k + 1 / k') with hK'
  have hFb' : ∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M := hFb
  have hDb : ∀ w ∈ ball (0 : ℂ) rs, ‖ampBa δ k F ψt a w - ampBa δ k' F ψt a w‖ ≤ K' := by
    intro w hw
    have hwr : ‖w‖ < rk := (mem_ball_zero_iff.mp hw).trans_le hrsk
    have har : ‖(a : ℂ)‖ < rk := haC.trans_le hrsk
    have := hkc δ k k' M Ψ F (fun _ => ψt (a : ℂ)) hδ hδk' hk hk' hFb' (fun _ _ => hψa) w (a : ℂ) hwr har
    exact this
  obtain ⟨hC0, hC1, hB1⟩ := sec_coeff_bounds hrs hDd hDb h1 h2
  have hlin1 : secC1 (fun s => ampBa δ k F ψt a s - ampBa δ k' F ψt a s) rs ah σ =
      secC1 (ampBa δ k F ψt a) rs ah σ - secC1 (ampBa δ k' F ψt a) rs ah σ := by
    unfold secC1
    have e : evenPart (fun s => ampBa δ k F ψt a s - ampBa δ k' F ψt a s) =
        fun q => evenPart (ampBa δ k F ψt a) q - evenPart (ampBa δ k' F ψt a) q := funext (evenPart_sub' _ _)
    rw [e]
    have hS : (0 : ℝ) < secS rs := by unfold secS; positivity
    have hev : ∀ k₀ : ℝ, 0 < k₀ → ContinuousOn (evenPart (ampBa δ k₀ F ψt a)) (sphere (0 : ℂ) (secS rs)) := by
      intro k₀ hk₀
      refine (differentiableOn_evenPart hrs (hhol k₀ hk₀)).continuousOn.mono fun z hz => ?_
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]
      exact secS_lt_sq hrs
    have hlt : rs ^ 2 / 8 < secS rs := by unfold secS; nlinarith only [sq_nonneg rs, hrs]
    exact divQ_sub hS (hev k hk) (hev k' hk') (by linarith only [h1, hlt, norm_neg ah]) (by linarith only [h2, hlt, norm_neg (σ ^ 2)])
  have hlin2 : secB1 (fun s => ampBa δ k F ψt a s - ampBa δ k' F ψt a s) ah =
      secB1 (ampBa δ k F ψt a) ah - secB1 (ampBa δ k' F ψt a) ah := by
    unfold secB1
    exact oddPartI_sub hrs hd1 hd2 (-ah)
  have hlin0 : secC0 (fun s => ampBa δ k F ψt a s - ampBa δ k' F ψt a s) ah =
      secC0 (ampBa δ k F ψt a) ah - secC0 (ampBa δ k' F ψt a) ah := by
    unfold secC0
    exact evenPart_sub' _ _ _
  rw [hlin0] at hC0
  rw [hlin1] at hC1
  rw [hlin2] at hB1
  exact ⟨hC0, hC1, hB1⟩

/-- **`ampB(·, a)` is holomorphic on `ball 0 rs`** for `rs ≤ r`, `|a| < rs`, and a phase holomorphic and bounded on `ball 0 rs`.  Class: proved
(`ampB_smooth_le`). -/
theorem ampBa_holo : ∃ r δ₀ : ℝ, 0 < r ∧ 0 < δ₀ ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r →
    ∀ (δ k M Ψ : ℝ) (F ψt : ℂ → ℂ) (a : ℝ), 0 < δ → δ < δ₀ → 0 < k →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψt (ball (0 : ℂ) rs) → (∀ a' ∈ ball (0 : ℂ) rs, ‖ψt a'‖ ≤ Ψ) → |a| < rs →
        DifferentiableOn ℂ (ampBa δ k F ψt a) (ball (0 : ℂ) rs) := by
  obtain ⟨rB, δB, CB, hrB, hδB, hCB, hsm⟩ := ampB_smooth_le
  refine ⟨rB, δB, hrB, hδB, fun rs hrs hrsB δ k M Ψ F ψt a hδ hδδ hk hFd hFb hψd hψb ha => ?_⟩
  have haC : ‖(a : ℂ)‖ < rs := by rwa [Complex.norm_real, Real.norm_eq_abs]
  exact fun s hs => (ampB_diffAt_s (hsm rs hrs hrsB δ k M Ψ F ψt hδ hδδ hk hFd hFb hψd hψb s (a : ℂ)
    (mem_ball_zero_iff.mp hs) haC).2).differentiableWithinAt

/-- **General-weight `k`-link of `C_0, C_1, B_1`** (`ctu:upper-transfer`, `cts:regI-vdC`), for `k, k' ≥ k₀(D)`. -/
theorem secants_k_closeOf (D : UpperDatum) :
    ∃ r δ₀ k₀ C R : ℝ, 0 < r ∧ 0 < δ₀ ∧ 8 ≤ k₀ ∧ 0 < C ∧ 0 < R ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r →
      ∀ (δ k k' M Ψ : ℝ) (F ψt : ℂ → ℂ) (a : ℝ) (ah σ : ℂ), 0 < δ → δ < δ₀ → k₀ ≤ k → k₀ ≤ k' →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        DifferentiableOn ℂ ψt (ball (0 : ℂ) rs) → (∀ a' ∈ ball (0 : ℂ) rs, ‖ψt a'‖ ≤ Ψ) → |a| < rs →
        ‖-ah‖ ≤ rs ^ 2 / 8 → ‖-σ ^ 2‖ ≤ rs ^ 2 / 8 →
          ‖secC0 (ampBaOf D δ k F ψt a) ah - secC0 (ampBaOf D δ k' F ψt a) ah‖ ≤
              C * Real.exp (M + Ψ * R) * (1 / k + 1 / k') ∧
          ‖secC1 (ampBaOf D δ k F ψt a) rs ah σ - secC1 (ampBaOf D δ k' F ψt a) rs ah σ‖ ≤
              3 * (C * Real.exp (M + Ψ * R) * (1 / k + 1 / k')) / rs ^ 2 ∧
          ‖secB1 (ampBaOf D δ k F ψt a) ah - secB1 (ampBaOf D δ k' F ψt a) ah‖ ≤
              2 * (C * Real.exp (M + Ψ * R) * (1 / k + 1 / k')) / rs := by
  obtain ⟨rk, δk, kk, Ck, hrk, hδk, hkk, hCk, hkc⟩ := ampBOf_k_close D
  obtain ⟨rB, δB, kB, CB, hrB, hδB, hkB, hCB, hsm⟩ := ampBOf_smooth_le D
  refine ⟨min rk rB, min δk δB, max kk kB, Ck, rk, lt_min hrk hrB, lt_min hδk hδB, hkk.trans (le_max_left _ _),
    hCk, hrk, ?_⟩
  intro rs hrs hrsr δ k k' M Ψ F ψt a ah σ hδ hδδ hk hk' hFd hFb hψd hψb ha h1 h2
  have hrsk : rs ≤ rk := hrsr.trans (min_le_left _ _)
  have hrsB : rs ≤ rB := hrsr.trans (min_le_right _ _)
  have hδk' : δ < δk := hδδ.trans_le (min_le_left _ _)
  have hδB' : δ < δB := hδδ.trans_le (min_le_right _ _)
  have hkk1 : kk ≤ k := (le_max_left _ _).trans hk
  have hkB1 : kB ≤ k := (le_max_right _ _).trans hk
  have hkk2 : kk ≤ k' := (le_max_left _ _).trans hk'
  have hkB2 : kB ≤ k' := (le_max_right _ _).trans hk'
  have haC : ‖(a : ℂ)‖ < rs := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hψa : ‖ψt (a : ℂ)‖ ≤ Ψ := hψb _ (mem_ball_zero_iff.mpr haC)
  have hhol : ∀ k₁ : ℝ, kB ≤ k₁ → DifferentiableOn ℂ (ampBaOf D δ k₁ F ψt a) (ball (0 : ℂ) rs) := fun k₁ hk₁ s hs =>
    (ampBOf_diffAt_s (hsm rs hrs hrsB δ k₁ M Ψ F ψt hδ hδB' hk₁ hFd hFb hψd hψb s (a : ℂ)
      (mem_ball_zero_iff.mp hs) haC).2).differentiableWithinAt
  have hd1 := hhol k hkB1
  have hd2 := hhol k' hkB2
  have hDd : DifferentiableOn ℂ (fun s => ampBaOf D δ k F ψt a s - ampBaOf D δ k' F ψt a s) (ball (0 : ℂ) rs) :=
    hd1.sub hd2
  set K' : ℝ := Ck * Real.exp (M + Ψ * rk) * (1 / k + 1 / k') with hK'
  have hDb : ∀ w ∈ ball (0 : ℂ) rs, ‖ampBaOf D δ k F ψt a w - ampBaOf D δ k' F ψt a w‖ ≤ K' := fun w hw => by
    have hwr : ‖w‖ < rk := (mem_ball_zero_iff.mp hw).trans_le hrsk
    have har : ‖(a : ℂ)‖ < rk := haC.trans_le hrsk
    exact hkc δ k k' M Ψ F (fun _ => ψt (a : ℂ)) hδ hδk' hkk1 hkk2 hFb (fun _ _ => hψa) w (a : ℂ) hwr har
  obtain ⟨hC0, hC1, hB1⟩ := sec_coeff_bounds hrs hDd hDb h1 h2
  have hlin1 : secC1 (fun s => ampBaOf D δ k F ψt a s - ampBaOf D δ k' F ψt a s) rs ah σ =
      secC1 (ampBaOf D δ k F ψt a) rs ah σ - secC1 (ampBaOf D δ k' F ψt a) rs ah σ := by
    unfold secC1
    have e : evenPart (fun s => ampBaOf D δ k F ψt a s - ampBaOf D δ k' F ψt a s) =
        fun q => evenPart (ampBaOf D δ k F ψt a) q - evenPart (ampBaOf D δ k' F ψt a) q := funext (evenPart_sub' _ _)
    rw [e]
    have hS : (0 : ℝ) < secS rs := by unfold secS; positivity
    have hev : ∀ k₁ : ℝ, kB ≤ k₁ → ContinuousOn (evenPart (ampBaOf D δ k₁ F ψt a)) (sphere (0 : ℂ) (secS rs)) := by
      intro k₁ hk₁
      refine (differentiableOn_evenPart hrs (hhol k₁ hk₁)).continuousOn.mono fun z hz => ?_
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact secS_lt_sq hrs
    have hlt : rs ^ 2 / 8 < secS rs := by unfold secS; nlinarith only [sq_nonneg rs, hrs]
    exact divQ_sub hS (hev k hkB1) (hev k' hkB2) (by linarith only [h1, hlt, norm_neg ah]) (by linarith only [h2, hlt, norm_neg (σ ^ 2)])
  have hlin2 : secB1 (fun s => ampBaOf D δ k F ψt a s - ampBaOf D δ k' F ψt a s) ah =
      secB1 (ampBaOf D δ k F ψt a) ah - secB1 (ampBaOf D δ k' F ψt a) ah := by
    unfold secB1; exact oddPartI_sub hrs hd1 hd2 (-ah)
  have hlin0 : secC0 (fun s => ampBaOf D δ k F ψt a s - ampBaOf D δ k' F ψt a s) ah =
      secC0 (ampBaOf D δ k F ψt a) ah - secC0 (ampBaOf D δ k' F ψt a) ah := by
    unfold secC0; exact evenPart_sub' _ _ _
  rw [hlin0] at hC0; rw [hlin1] at hC1; rw [hlin2] at hB1
  exact ⟨hC0, hC1, hB1⟩

/-- **General-weight holomorphy of `ampBaOf D δ k F ψt a` on `ball 0 rs`** for `k ≥ k₀(D)`. -/
theorem ampBaOf_holo (D : UpperDatum) :
    ∃ r δ₀ k₀ : ℝ, 0 < r ∧ 0 < δ₀ ∧ 8 ≤ k₀ ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r →
      ∀ (δ k M Ψ : ℝ) (F ψt : ℂ → ℂ) (a : ℝ), 0 < δ → δ < δ₀ → k₀ ≤ k →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        DifferentiableOn ℂ ψt (ball (0 : ℂ) rs) → (∀ a' ∈ ball (0 : ℂ) rs, ‖ψt a'‖ ≤ Ψ) → |a| < rs →
          DifferentiableOn ℂ (ampBaOf D δ k F ψt a) (ball (0 : ℂ) rs) := by
  obtain ⟨rB, δB, kB, CB, hrB, hδB, hkB, hCB, hsm⟩ := ampBOf_smooth_le D
  refine ⟨rB, δB, kB, hrB, hδB, hkB, fun rs hrs hrsB δ k M Ψ F ψt a hδ hδδ hk hFd hFb hψd hψb ha => ?_⟩
  have haC : ‖(a : ℂ)‖ < rs := by rwa [Complex.norm_real, Real.norm_eq_abs]
  exact fun s hs => (ampBOf_diffAt_s (hsm rs hrs hrsB δ k M Ψ F ψt hδ hδδ hk hFd hFb hψd hψb s (a : ℂ)
    (mem_ball_zero_iff.mp hs) haC).2).differentiableWithinAt

end

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.secants_k_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms secants_k_close

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampBa_holo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampBa_holo

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.secants_k_closeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms secants_k_closeOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampBaOf_holo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampBaOf_holo

end FormalResearch.ModularBootstrap.FiveTerm
