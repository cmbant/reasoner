module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL6Circle
public import FormalResearch.ModularBootstrap.Spin.SpinZSmallSpin
public import FormalResearch.ModularBootstrap.Spin.SpinZNearTipSlit
public import FormalResearch.ModularBootstrap.Spin.SpinZK4Clamp
public import FormalResearch.ModularBootstrap.Spin.SpinZTipUnif

/-!
# SPIN-Z Part L (L6): `eq:L-scaled-tip` of Lemma L.3a, outright for the `P_4` symbol

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.3a
(`spinnotes:L3a`), the last paragraph of its proof ("for the small-spin specialization").

This module instantiates the conditional circle bound `SpinZL6Circle.tip_average_scaled_p4`
with the small-spin witnesses of the K.4 clamping wrapper (`SpinZK4Clamp`), the near-tip slit cap
(`SpinZNearTipSlit`) and the uniform tip expansion (`SpinZTipUnif.tip_uniform`), and proves the
plain-slice case `δ ≥ Δ` (`M ≡ 1`, `E = S = 0`, `K = 0`) directly from `isl:eq-F29a` applied to the
row `H_j` itself.  The only unproved inputs are the certified enclosures `SpinZEnclosures`.

Contents.
* Section 1: the plain row `H_j` (`trivP4`, `plainRow_bound`, `tip_average_scaled_plain`).
* Section 2: one pair of measurable witnesses for the `P_4` case satisfying `CircleData` and the
  small-spin budgets (`p4_witnesses`).
* Section 3: the parameter range (`exists_range`), the exponent bookkeeping (`finish_exp`).
* Section 4: the headline `spinZ_scaledTip`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: the plain row (`M ≡ 1`, `E = S = 0`, `K = 0`) -/

/-- The trivial symbol: `P ≡ 0`, `W = 0`. -/
def trivP4 : P4Data := ⟨0, 0, 0, 0, 0, 0⟩

lemma trivP4_P (q : ℂ) : trivP4.P q = 0 := by simp [trivP4, P4Data.P]

lemma trivP4_W : trivP4.W = 0 := by simp [trivP4, P4Data.W]

lemma multCoeff_trivP4 (c : ℝ) : multCoeff c trivP4.P = fun n => if n = 0 then 1 else 0 := by
  funext n
  have h0 : trivP4.P = fun _ => 0 := funext trivP4_P
  unfold multCoeff
  rw [h0]
  simp only [mul_zero, Complex.exp_zero]
  rw [iteratedDeriv_const]
  split_ifs with h
  · subst h; simp
  · simp

lemma multSlice_trivP4 (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j : ℕ) (c : ℝ) (b : ℂ) :
    multSlice a Φ N μ j 0 (multCoeff c trivP4.P) b = h8F a Φ N μ j b := by
  rw [multCoeff_trivP4]
  unfold multSlice
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

/-- `eq:K14` for the plain row on the strip edge (trivial symbol, `E = 0`):
`‖H_j(u + i/2)‖ ≤ 2·10⁶ π² N² μ a² log(2+a) (1+u)³ M[Φ]`. -/
lemma plainEdge_bound {a : ℝ} (ha : 100 ≤ a) {N μ j : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    (hΔ : (j : ℝ) / (2 * a) ≤ 2 / 25) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {u : ℝ}
    (hu : 0 < u) :
    ‖h8F a Φ N μ j ((u : ℂ) + Complex.I / 2)‖ ≤
      2000000 * π ^ 2 * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * (1 + u) ^ 3 := by
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ (j : ℝ) / (2 * a) := by positivity
  have hw : ‖trivP4.w‖ < 1 := by simp [trivP4]
  have hqs : ‖trivP4.qs‖ ≤ 1 := by simp [trivP4]
  have h := spinZ_eqK14_majorant (k := 0) trivP4 hw hqs (u := u) (Emaj := 0) ha hu.le hN hN1 hμ hΔ hΦ
    (fun r hr θ hθ => by
      simp only [trivP4_P, mul_zero, Complex.zero_re, add_zero]
      exact edgeQuad_nonpos hu.le hΔ0 (by linarith) hr)
  dsimp only at h
  rw [multSlice_trivP4, trivP4_W] at h
  have hγ : 0 < gammaK := by have := gammaK_gt; linarith
  have hm : max (0 : ℝ) ((j : ℝ) / (2 * a) * 0 - gammaK) = 0 := max_eq_left (by nlinarith)
  rw [hm] at h
  simp only [mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have hM0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
  have hL0 : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  have hu1 : (1 + u) ^ 2 ≤ (1 + u) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine h.trans ?_
  have hnn : 0 ≤ 2000000 * π ^ 2 * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by positivity
  calc 2000000 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 * Real.log (2 + a) *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
      = (2000000 * π ^ 2 * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))) * (1 + u) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu1 hnn

/-- `isl:eq-F29` for the plain row, in the `slitWeight 8` form that `isl:eq-F29a` consumes
(`ℓ = 0`, `S = 0`): `∫_{b_t}^∞ ‖H_j(x)‖ w_8(x) exp(12 a L_Δ(x)) dx ≤ C a M[Φ]`. -/
lemma plainSlit_bound : ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 100 ≤ a →
    ∀ {N μ j : ℕ}, (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 → ∀ {bt : ℝ}, 0 ≤ bt →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      IntegrableOn (fun x : ℝ => ‖h8F a Φ N μ j (x : ℂ)‖ * slitWeight 8 x *
        Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x - 0))) (Ioi bt) ∧
      ∫ x in Ioi bt, ‖h8F a Φ N μ j (x : ℂ)‖ * slitWeight 8 x *
        Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x - 0)) ≤
        C * a * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C0, hC0, hF⟩ := spinZ_eqF29
  refine ⟨C0, hC0, fun {a} ha {N μ j} hNμ hΔ {bt} hbt {Φ} hΦ => ?_⟩
  have h := hF ha (N := N) (μ := μ) (j := j) (ℓ := 0) hNμ hΔ hbt hΦ
  simp only [add_zero, Nat.cast_zero, zero_div] at h
  obtain ⟨hint, hle⟩ := h
  set g : ℝ → ℝ := fun x => ‖h8F a Φ N μ j (x : ℂ)‖ * slitW0 x *
    Real.exp (4 * π * a * (Real.sqrt (x ^ 2 + (j : ℝ) / (2 * a)) + x)) with hg
  set f : ℝ → ℝ := fun x => ‖h8F a Φ N μ j (x : ℂ)‖ * slitWeight 8 x *
    Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x - 0)) with hf
  have hfg : ∀ x ∈ Ioi bt, f x = g x / (1 + x) ^ 8 := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt hbt hx
    have hw := slitW0_div_eq_slitWeight hx0
    have hsp : 12 * spinL ((j : ℝ) / (2 * a)) x = 4 * π * (Real.sqrt (x ^ 2 + (j : ℝ) / (2 * a)) + x) := by
      unfold spinL; rw [abs_of_pos hx0]; ring
    simp only [hf, hg, sub_zero, hsp]
    rw [← hw]
    have : Real.exp (a * (4 * π * (Real.sqrt (x ^ 2 + (j : ℝ) / (2 * a)) + x))) =
        Real.exp (4 * π * a * (Real.sqrt (x ^ 2 + (j : ℝ) / (2 * a)) + x)) := by
      congr 1; ring
    rw [this]; ring
  have hfle : ∀ x ∈ Ioi bt, f x ≤ g x := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt hbt hx
    rw [hfg x hx]
    have hg0 : 0 ≤ g x := by
      simp only [hg]
      have : 0 ≤ slitW0 x := by unfold slitW0; positivity
      positivity
    have h1 : (1 : ℝ) ≤ (1 + x) ^ 8 := one_le_pow₀ (by linarith)
    exact div_le_self hg0 h1
  have hf0 : ∀ x ∈ Ioi bt, 0 ≤ f x := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt hbt hx
    simp only [hf]
    have := slitWeight_pos (q := 8) hx0
    positivity
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioi bt)) := by
    have h1 : AEStronglyMeasurable (fun x => g x * ((1 + x) ^ 8)⁻¹) (volume.restrict (Ioi bt)) :=
      hint.aestronglyMeasurable.mul
        (((measurable_const.add measurable_id).pow_const 8).inv.aestronglyMeasurable)
    refine h1.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    rw [hfg x hx, div_eq_mul_inv]
  have hfint : IntegrableOn f (Ioi bt) := by
    refine Integrable.mono' hint hmeas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_of_nonneg (hf0 x hx)]
    exact hfle x hx
  refine ⟨hfint, ?_⟩
  refine le_trans (setIntegral_mono_on hfint hint measurableSet_Ioi hfle) ?_
  simpa [hg] using hle


/-- **The row estimate of `spinnotes:L3a` for the plain row** (`M ≡ 1`, `E = S = 0`; `isl:eq-F29a`
applied to `H_j` itself with the `eq:F29`/`eq:K14` boundary data): for `b ∈ Ω_{b_t}` with
`‖ζ‖ ≤ Z`, `‖H_j(b)‖ ≤ C (1 + (Re ζ)⁻¹)^P N² μ a² log(2+a) M[Φ] exp(a V(b))`,
`V` the harmonic extension of `-12 L_Δ` on the slit, `0` on the edge. -/
theorem plainRow_bound {B0 Z : ℝ} (hB0 : 0 ≤ B0) (hZ : 0 < Z) :
    ∃ C P : ℝ, 0 < C ∧ 0 ≤ P ∧ ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ}, 100 ≤ a → 6 ∣ N → 1 ≤ N →
      1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 2 / 25 → SpinTestClass a Φ →
      ∀ {bt : ℝ}, 0 < bt → bt ≤ B0 → ∀ {b : ℂ}, b ∈ slitStrip bt →
        ‖zetaB (aOfBt bt) b‖ ≤ Z →
        ‖h8F a Φ N μ j b‖ ≤
          C * (1 + (zetaB (aOfBt bt) b).re⁻¹) ^ P *
            ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            Real.exp (a * slitHarmonicExt (aOfBt bt) ((j : ℝ) / (2 * a)) (fun _ => 0) (fun _ => 0)
              (zetaB (aOfBt bt) b)) := by
  obtain ⟨CF, PF, hCF, hPF, hF⟩ := spinZ_eqF29a B0 Z 3 8 hB0 hZ (by norm_num) (by norm_num)
  obtain ⟨CS, hCS, hS⟩ := plainSlit_bound
  have hCm : 0 < max CS 2000000 := lt_max_of_lt_left hCS
  refine ⟨CF * max CS (2000000 * π ^ 2), PF, by positivity, hPF, ?_⟩
  intro a N μ j Φ ha hN hN1 hμ hNμ hΔ hΦ bt hbt hbtB b hb hZb
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔdef
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by positivity
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one ha
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hμ1' : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  set T : ℝ := (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hfac : (1 : ℝ) ≤ (N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1'
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 * (μ : ℝ) := by nlinarith
    nlinarith
  set CE : ℝ := 2000000 * π ^ 2 with hCE
  set Bs : ℝ := CS * a * M with hBs
  set Be : ℝ := CE * T with hBe
  have hBs0 : 0 ≤ Bs := by positivity
  have hBe0 : 0 ≤ Be := by positivity
  set Bmax : ℝ := max CS CE * T with hBmax
  have hBmax0 : 0 ≤ Bmax := by positivity
  have hBs_le : Bs ≤ Bmax := by
    have h1 : CS * a * M ≤ CS * (a * M * ((N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a))) * a := by
      have : 0 ≤ CS * (a * M) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hfac this]
    have h2 : CS ≤ max CS CE := le_max_left _ _
    calc Bs ≤ CS * (a * M * ((N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a))) * a := h1
      _ = CS * T := by rw [hTdef]; ring
      _ ≤ Bmax := by rw [hBmax]; exact mul_le_mul_of_nonneg_right h2 hT0
  have hBe_le : Be ≤ Bmax := by
    have h2 : CE ≤ max CS CE := le_max_right _ _
    exact mul_le_mul_of_nonneg_right h2 hT0
  -- hypotheses of `eq:F29a`
  have hΔ1 : Δ ≤ 1 := by linarith
  have hgrowthK : ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ slitStrip bt, ‖h8F a Φ N μ j w‖ ≤
      Real.exp (K * (1 + |w.re|)) := by
    set B : ℝ := 2 * ((4 * a + 8 * π ^ 2) * N) ^ 2 * spinM2 a Φ with hB
    have hlog : 0 ≤ Real.log (max 1 B) := Real.log_nonneg (le_max_left 1 B)
    refine ⟨Real.log (max 1 B), hlog, fun w hw => ?_⟩
    have h1 := (spinZ_H8_strip (by linarith) hΦ hN1 μ j).2.1 w (le_of_lt hw.1)
    have hB_le : B ≤ Real.exp (Real.log (max 1 B)) := by
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 B))]
      exact le_max_right 1 B
    have hlog_le : Real.log (max 1 B) ≤ Real.log (max 1 B) * (1 + |w.re|) :=
      le_mul_of_one_le_right hlog (by linarith [abs_nonneg w.re])
    exact h1.trans (hB_le.trans (Real.exp_le_exp.2 hlog_le))
  obtain ⟨K, hK0, hK⟩ := hgrowthK
  obtain ⟨hint, hle⟩ := hS ha hNμ hΔ1 hbt.le hΦ
  have hedge : ∀ u : ℝ, 0 < u → ‖h8F a Φ N μ j ((u : ℂ) + Complex.I / 2)‖ ≤
      Be * (1 + u) ^ (3 : ℝ) * Real.exp (a * (fun _ : ℝ => (0 : ℝ)) u) := by
    intro u hu
    have h1 := plainEdge_bound ha hN hN1 hμ hΔ hΦ hu
    have h3 : (1 + u) ^ (3 : ℝ) = (1 + u) ^ 3 := by
      rw [← Real.rpow_natCast]; norm_num
    rw [h3]
    simp only [mul_zero, Real.exp_zero, mul_one]
    refine h1.trans (le_of_eq ?_)
    rw [hBe, hCE, hTdef]
  have hhol : DifferentiableOn ℂ (h8F a Φ N μ j) (slitStrip bt) :=
    (spinZ_H8_strip (by linarith) hΦ hN1 μ j).1.mono (fun w hw => by
      have : |w.im| < 1 / 2 := hw.1
      exact this)
  have hcont := h8F_continuousOn_strip (by linarith : 2 ≤ a) hΦ hN1 μ j
  have hmain := hF hbt hbtB (a := a) (Δ := Δ) (Bs := Bs) (Be := Be) (K := K) (KS := 0) (KE := 0)
    hΔ0 hBs0 hBe0 hK0 le_rfl le_rfl (S := fun _ => 0) (E := fun _ => 0) measurable_const
    measurable_const (fun x _ => by simp) (fun u _ => by simp) (h := h8F a Φ N μ j)
    (h_slit := fun x => h8F a Φ N μ j (x : ℂ)) (h_edge := fun u => h8F a Φ N μ j ((u : ℂ) + Complex.I / 2))
    hhol (fun w _ => (spinZ_H8_strip (by linarith) hΦ hN1 μ j).2.2 w)
    (fun w _ => h8F_conj a Φ N μ j w) hK
    (fun x _ => by
      have hx : (x : ℂ) ∈ {b : ℂ | |b.im| ≤ 1 / 2} := by simp
      exact ((hcont _ hx).tendsto).mono_left (nhdsWithin_mono _ (fun w hw => by
        have h1 := hw.2.2; have h2 := hw.2.1
        show |w.im| ≤ 1 / 2; rw [abs_of_pos h2]; linarith)))
    (fun u _ => by
      have hx : ((u : ℂ) + Complex.I / 2) ∈ {b : ℂ | |b.im| ≤ 1 / 2} := by
        simp
      exact ((hcont _ hx).tendsto).mono_left (nhdsWithin_mono _ (fun w hw => by
        have h1 := hw.2.2; have h2 := hw.2.1
        show |w.im| ≤ 1 / 2; rw [abs_of_pos h2]; linarith)))
    hint hle hedge hb hZb
  dsimp only at hmain
  set ζ : ℂ := zetaB (aOfBt bt) b with hζdef
  have hζ : 0 < ζ.re := zetaB_re_pos hbt hb
  set m : ℝ := slitHarmonicMass ζ with hm
  have hm0 : 0 < m := slitHarmonicMass_pos hζ
  have hm1 : m < 1 := slitHarmonicMass_lt_one hζ
  have hprod : Bs ^ m * Be ^ (1 - m) ≤ Bmax := by
    calc Bs ^ m * Be ^ (1 - m) ≤ Bmax ^ m * Bmax ^ (1 - m) :=
          mul_le_mul (Real.rpow_le_rpow hBs0 hBs_le hm0.le)
            (Real.rpow_le_rpow hBe0 hBe_le (by linarith)) (by positivity) (by positivity)
      _ = Bmax ^ (m + (1 - m)) := (Real.rpow_add' hBmax0 (by linarith)).symm
      _ = Bmax := by rw [add_sub_cancel, Real.rpow_one]
  have hX : 0 ≤ (1 + ζ.re⁻¹) ^ PF := Real.rpow_nonneg (by have := inv_pos.2 hζ; linarith) _
  have hexp := (Real.exp_pos (a * slitHarmonicExt (aOfBt bt) Δ (fun _ => 0) (fun _ => 0) ζ)).le
  calc ‖h8F a Φ N μ j b‖
      ≤ CF * (1 + ζ.re⁻¹) ^ PF * Bs ^ m * Be ^ (1 - m) * Real.exp (a * slitHarmonicExt (aOfBt bt) Δ
          (fun _ => 0) (fun _ => 0) ζ) := hmain
    _ = CF * (1 + ζ.re⁻¹) ^ PF * (Bs ^ m * Be ^ (1 - m)) * Real.exp (a * slitHarmonicExt (aOfBt bt) Δ
          (fun _ => 0) (fun _ => 0) ζ) := by ring
    _ ≤ CF * (1 + ζ.re⁻¹) ^ PF * Bmax * Real.exp (a * slitHarmonicExt (aOfBt bt) Δ
          (fun _ => 0) (fun _ => 0) ζ) := by gcongr
    _ = _ := by rw [hBmax, hCE]; ring


/-- **`eq:L-scaled-tip` for the plain row, in norm form** (`M ≡ 1`, `E = S = 0`, `K = 0`;
`plainRow_bound` + `exponent_bound` with zero boundary excesses + `tip_mm_scaled_zetaB`):
for `cs d ≤ σ = -12 C₁^orig`, `‖b' - b_t‖ ≤ ε² d / 4`. -/
theorem tip_average_scaled_plain {B0 r Mt Nt : ℝ} (hB0 : 0 ≤ B0) (hr : 0 < r) :
    ∃ C P ζ0 : ℝ, 0 < C ∧ 0 ≤ P ∧ 0 < ζ0 ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {bt : ℝ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 2 / 25 → SpinTestClass a Φ → 0 < bt → bt ≤ B0 →
      TipHyp (tipG (aOfBt bt) ((j : ℝ) / (2 * a))) (tipF (aOfBt bt) ((j : ℝ) / (2 * a))) r Mt Nt →
      ∀ {vc Mc d ε cs : ℝ} {m : ℕ},
        0 < vc → vc ≤ 2 * π * Real.tanh (π * bt) → 24 * π * (1 + aOfBt bt) ≤ Mc → 0 < d → 0 < ε →
        ε ^ 2 * d ≤ vc / (64 * Mc) → 2 * (ε ^ 2 * d) < bt → √Mc * √(ε ^ 2 * d) ≤ ζ0 → 0 ≤ cs →
        cs * d ≤ -(12 * szC1 bt ((j : ℝ) / (2 * a))) → max 1 P ≤ (m : ℝ) →
        ∀ {b' : ℂ}, ‖b' - bt‖ ≤ ε ^ 2 * d / 4 →
          ‖tipRow a Φ N μ j ((j : ℝ) / (2 * a)) b'‖ ≤
            C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            ((2 + (√vc / 2 * (ε * √d) / 2)⁻¹) / (1 - 1 / 4)) ^ m *
            Real.exp (a * ((‖tipC3 (tipG (aOfBt bt) ((j : ℝ) / (2 * a)))
                (tipF (aOfBt bt) ((j : ℝ) / (2 * a)))‖ + tipCbound r Mt Nt) *
                (√Mc * (ε * √d)) ^ 3 + 0 * (√Mc * (ε * √d)) ^ 2) -
              a * cs * d * (√vc / 2 * (ε * √d) / 2) * (1 - 1 / 4)) := by
  set ζ0 : ℝ := min (r / 2) (1 / 2) with hζ0
  have hζ0pos : 0 < ζ0 := lt_min (by linarith) (by norm_num)
  obtain ⟨CF, PF, hCF, hPF, hF⟩ := plainRow_bound hB0 hζ0pos
  refine ⟨CF, PF, ζ0, hCF, hPF, hζ0pos, ?_⟩
  intro a N μ j Φ bt ha hN hN1 hμ hNμ hΔ hΦ hbt hbtB hH vc Mc d ε cs m hvc hv hM hd hε hρ0 hρbt hρζ
    hcs hσ hm b' hb'
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔdef
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by positivity
  have hρ : 0 < ε ^ 2 * d := mul_pos (pow_pos hε 2) hd
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one ha
  set T : ℝ := (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hD3 : 0 ≤ ‖tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ)‖ + tipCbound r Mt Nt :=
    add_nonneg (norm_nonneg _) (tipCbound_nonneg hH)
  -- the pointwise bound of `‖H_j e^{12 a L}‖`
  have hpt : ∀ {b : ℂ}, b ∈ slitStrip bt → 0 < b.re → ‖zetaB (aOfBt bt) b‖ ≤ ζ0 →
      ‖tipRow a Φ N μ j Δ b‖ ≤ CF * T * (1 + ((zetaB (aOfBt bt) b).re)⁻¹) ^ PF *
        Real.exp (a * (-(-(12 * szC1 bt Δ)) * (zetaB (aOfBt bt) b).re +
          (‖tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ)‖ + tipCbound r Mt Nt) *
            ‖zetaB (aOfBt bt) b‖ ^ 3)) := by
    intro b hb hre hn
    set ζ : ℂ := zetaB (aOfBt bt) b with hζdef
    have hζre : 0 < ζ.re := zetaB_re_pos hbt hb
    have h1 := hF ha hN hN1 hμ hNμ hΔ hΦ hbt hbtB hb hn
    have hexpo := exponent_bound (bt := bt) (Δ := Δ) (r := r) (M := Mt) (N := Nt) (v0 := 1) (B1 := 0)
      (KS := 0) hbt hΔ0 hH one_pos le_rfl le_rfl le_rfl (Tm := fun _ => 0) (Eh := fun _ => 0)
      measurable_const (by simp) (by simp) (fun v _ => by simp) (fun x _ => by simp) hb hre
      (hn.trans (by simp [hζ0]))
    simp only [integral_zero, abs_zero, add_zero, zero_div, mul_zero, zero_mul] at hexpo
    rw [norm_tipRow]
    have hX : 0 ≤ (1 + ζ.re⁻¹) ^ PF := Real.rpow_nonneg (by have := inv_pos.2 hζre; linarith) _
    have hV : 0 ≤ CF * (1 + ζ.re⁻¹) ^ PF * T := by positivity
    calc ‖h8F a Φ N μ j b‖ * Real.exp (12 * a * (spinLC Δ b).re)
        ≤ (CF * (1 + ζ.re⁻¹) ^ PF * T * Real.exp (a * slitHarmonicExt (aOfBt bt) Δ (fun _ => 0)
            (fun _ => 0) ζ)) * Real.exp (12 * a * (spinLC Δ b).re) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = CF * T * (1 + ζ.re⁻¹) ^ PF * Real.exp (a * (slitHarmonicExt (aOfBt bt) Δ (fun _ => 0)
            (fun _ => 0) ζ + 12 * (spinLC Δ b).re)) := by
          rw [mul_add, Real.exp_add]; ring_nf
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          have := mul_le_mul_of_nonneg_left hexpo ha0.le
          nlinarith [this]
  -- geometry of the closed disc
  have hgeo := fun (b : ℂ) (hb : ‖b - bt‖ ≤ ε ^ 2 * d) =>
    circle_disc_geometry hbt hvc hv hM hρ hρ0 hρbt hb
  have hΦdiff : DifferentiableOn ℂ (tipRow a Φ N μ j Δ) (closedBall (bt : ℂ) (ε ^ 2 * d)) := by
    intro b hb
    have hb' : ‖b - bt‖ ≤ ε ^ 2 * d := by simpa [dist_eq_norm] using hb
    obtain ⟨him, hre⟩ := hgeo b hb'
    have h1 : DifferentiableWithinAt ℂ (h8F a Φ N μ j) (closedBall (bt : ℂ) (ε ^ 2 * d)) b :=
      ((spinZ_H8_strip (by linarith) hΦ hN1 μ j).1.mono
        (fun x hx => by
          have hx' : ‖x - bt‖ ≤ ε ^ 2 * d := by simpa [dist_eq_norm] using hx
          exact (hgeo x hx').1)) b hb
    have hmem : b ^ 2 + (Δ : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have : (b ^ 2 + (Δ : ℂ)).re = b.re ^ 2 - b.im ^ 2 + Δ := by
        simp [sq, Complex.mul_re]
      rw [this]
      have h3 : b.im ^ 2 < b.re ^ 2 := by
        have := abs_lt.mp (show |b.im| < b.re from hre)
        nlinarith [this.1, this.2]
      linarith
    have h2 : DifferentiableAt ℂ (spinLC Δ) b := by
      unfold spinLC
      exact (differentiableAt_const _).mul
        ((csqrt_differentiableAt (f := fun b : ℂ => b ^ 2 + (Δ : ℂ)) (by fun_prop) hmem).add
          differentiableAt_id)
    have h3 : DifferentiableAt ℂ (fun b => Complex.exp (((12 * a : ℝ) : ℂ) * spinLC Δ b)) b :=
      ((differentiableAt_const _).mul h2).cexp
    exact h1.mul h3.differentiableWithinAt
  have hcirc : ∀ b : ℂ, ‖b - bt‖ = ε ^ 2 * d → b ≠ (bt : ℂ) + (ε ^ 2 * d : ℝ) →
      ‖tipRow a Φ N μ j Δ b‖ ≤ (CF * T) * (1 + ((zetaB (aOfBt bt) b).re)⁻¹) ^ PF *
        Real.exp (a * (-(-(12 * szC1 bt Δ)) * (zetaB (aOfBt bt) b).re +
          (‖tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ)‖ + tipCbound r Mt Nt) *
            ‖zetaB (aOfBt bt) b‖ ^ 3 + 0 * ‖zetaB (aOfBt bt) b‖ ^ 2)) := by
    intro b hb hne
    obtain ⟨him, hre⟩ := hgeo b hb.le
    have hbmem : b ∈ slitStrip bt := by
      refine ⟨him, ?_⟩
      rintro ⟨h0, hle⟩
      have hbr : b = ((b.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using h0)
      have hnorm : |b.re - bt| = ε ^ 2 * d := by
        have : ‖b - bt‖ = |b.re - bt| := by
          rw [hbr]
          simp [← Complex.ofReal_sub, Complex.norm_real]
        rw [← this]; exact hb
      rcases abs_cases (b.re - bt) with ⟨h1, _⟩ | ⟨h1, _⟩
      · apply hne
        rw [hbr]
        have : b.re = bt + ε ^ 2 * d := by linarith
        rw [this]; push_cast; rfl
      · rw [abs_of_pos (by linarith)] at hle
        linarith
    have hzn := (zetaB_chart hbt hvc hv hM hρ hρ0).2 b hb
    have h := hpt hbmem (lt_of_le_of_lt (abs_nonneg _) hre) (hzn.trans hρζ)
    refine h.trans (le_of_eq ?_)
    ring_nf
  have hσ' : cs * d ≤ -(12 * szC1 bt Δ) := hσ
  have hB : 0 ≤ CF * T := by positivity
  exact tip_mm_scaled_zetaB hbt hvc hv hM hρ0 hd hε ha0.le hcs hσ' hD3 le_rfl hB hm hΦdiff hcirc hb'


/-! ### Section 2: one pair of measurable witnesses for the `P_4` case -/

/-- **One pair of measurable witnesses for `CircleData` and the small-spin budgets, `P_4` case.**
There are `v₁ ∈ (0, 1/2]` and `C_cap, K_S, K_E ≥ 0` such that for `0 ≤ δ ≤ Δ`, `0 < Δ ≤ 1/20000`
and `κ = κ_* - δ` there are `Em`, `Eh`, `Tm` with: `Tm`, `Eh` measurable; `IsEdgeMaj`,
`IsSlitMajTrial`; `Eh` dominates the strip-edge exponent of the subtracted row; `Tm ≥ 0` on `(0,1)`,
the linear caps `|Tm(v(x))| ≤ K_S Δ (1+|x|)`, `|Eh(s(u))| ≤ K_E Δ (1+|u|)`, the near-tip cap
`Tm ≤ C_cap Δ² v²` on `(0, v₁]`, integrability, `σ = -12 C₁^eff ≥ 7 (δ + Δ²)`,
`‖Eh‖₁ ≤ 7π` and `B_S ≤ (C_cap + 5.47π) Δ²`.  `Eh` is the clamped `Ẽ₀` of `k1_edge_clamped`;
`Tm` is the `k1_slit_clamped` witness re-clamped by the minimum of the near-tip cap
(`slit_trial_cap`) and `p4SlitCap` (`clamp_isSlitMajTrial`). -/
theorem p4_witnesses (E : SpinZEnclosures) :
    ∃ v₁ Ccap KS KE : ℝ, 0 < v₁ ∧ v₁ ≤ 1 / 2 ∧ 0 ≤ Ccap ∧ 0 ≤ KS ∧ 0 ≤ KE ∧
      ∀ δ Δ : ℝ, 0 ≤ δ → δ ≤ Δ → 0 < Δ → Δ ≤ 1 / 20000 →
      ∃ Em Eh Tm : ℝ → ℝ,
        Measurable Tm ∧ Measurable Eh ∧
        IsEdgeMaj (p4Fam Δ) (kappaStar - δ) Δ Em ∧
        IsSlitMajTrial (p4Fam Δ) (kappaStar - δ) Δ Tm ∧
        (∀ s ∈ Ioo (0 : ℝ) 1,
          max (Em s) (Δ * (p4Edge s).W - gammaK) - Δ * (p4Edge s).h.re ≤ Eh s) ∧
        (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Tm v) ∧
        (∀ x : ℝ, btOf (kappaStar - δ) Δ < x →
          |Tm (slitV (btOf (kappaStar - δ) Δ) x)| ≤ (KS * Δ) * (1 + |x|)) ∧
        (∀ u : ℝ, 0 < u →
          |Eh (edgeS (btOf (kappaStar - δ) Δ) u)| ≤ (KE * Δ) * (1 + |u|)) ∧
        IntegrableOn (fun v => Tm v / v ^ 2) (Ioo 0 1) ∧ IntegrableOn Eh (Ioo 0 1) ∧
        (∀ v ∈ Ioc (0 : ℝ) v₁, |Tm v| ≤ (Ccap * Δ ^ 2) * v ^ 2) ∧
        7 * (δ + Δ ^ 2) ≤ circleSigma (btOf (kappaStar - δ) Δ) Δ Tm Eh ∧
        (∫ s in Ioo (0 : ℝ) 1, |Eh s|) ≤ 7 * π ∧
        Ccap * Δ ^ 2 + (∫ v in (0 : ℝ)..1, Tm v / v ^ 2) ≤ (Ccap + 547 / 100 * π) * Δ ^ 2 := by
  have hk : K1PosHyp := E.k1_pos
  obtain ⟨v₁, Cn, hv₁, hv₁h, hCn, htc⟩ := slit_trial_cap
  obtain ⟨CW, hCW_pos, hCW⟩ := p4Edge_W_le_edgeU hk
  obtain ⟨KS, hKS_pos, hKS⟩ := k1_slit_linear_growth hk
  refine ⟨v₁, Cn, KS, max (2 * CW) 8, hv₁, hv₁h, hCn, hKS_pos.le, by positivity, ?_⟩
  intro δ Δ hδ0 hδΔ hΔ0 hΔ1
  have hδ1 : δ ≤ 1 / 10000 := by linarith
  have hκ : kappaStar - δ ∈ Icc (kappaStar - 1 / 10000) kappaStar := ⟨by linarith, by linarith⟩
  have hκle : kappaStar - δ ≤ kappaStar := by linarith
  have hΔ1' : Δ ≤ 1 := by linarith
  obtain ⟨Em', e', Etilde0, hEm'_m, he'_m, hEt_m, hEm'_maj, hEqs, he'_bd, hEm'_bd, hEi, hEb⟩ :=
    k1_edge_clamped E hκ hΔ0 (by linarith) hΔ1
  obtain ⟨Tm', hTm'_m, hTm'_maj, hTm'_cap, hTi, hTb⟩ :=
    k1_slit_clamped E hκ hΔ0 (by linarith) hΔ1
  -- the near-tip cap
  set cap : ℝ → ℝ := fun v => if v ≤ v₁ then min (Cn * Δ ^ 2 * v ^ 2) (p4SlitCap Δ v)
    else p4SlitCap Δ v with hcapdef
  have hcap_meas : Measurable cap := by
    refine Measurable.ite measurableSet_Iic ?_ (measurable_p4SlitCap hk Δ)
    exact (by fun_prop : Measurable fun v : ℝ => Cn * Δ ^ 2 * v ^ 2).min (measurable_p4SlitCap hk Δ)
  have hcap_valid : IsSlitMajTrial (p4Fam Δ) (kappaStar - δ) Δ cap := by
    intro v hv
    have hp := isSlitMajTrial_p4SlitCap hk (κ := kappaStar - δ) hΔ0.le v hv
    by_cases h : v ≤ v₁
    · simp only [hcapdef, h, ite_true]
      exact ⟨le_min (by have := hv.1; positivity) hp.1, fun t ht θ =>
        le_min (htc (kappaStar - δ) Δ hκle hΔ0 hΔ1' v hv.1 h t ht θ) (hp.2 t ht θ)⟩
    · simp only [hcapdef, h, ite_false]; exact hp
  obtain ⟨Tm, hTm_m, hTm_maj, hTm_cap, -, hTm_i, hTm_le⟩ :=
    clamp_isSlitMajTrial hTm'_maj hcap_meas hcap_valid hTi
  have hTm_p4 : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Tm v ∧ Tm v ≤ 2 * Δ * (p4Slit v).W := by
    intro v hv
    refine ⟨(hTm_cap v hv).1, (hTm_cap v hv).2.trans ?_⟩
    simp only [hcapdef]
    have : p4SlitCap Δ v = 2 * Δ * (p4Slit v).W := by simp [p4SlitCap, hv]
    split_ifs with h
    · exact (min_le_right _ _).trans this.le
    · exact this.le
  have hbt19 : 1 / 9 ≤ btOf (kappaStar - δ) Δ := by
    obtain ⟨hb0, hbx, hb2, hsq⟩ := btOf_facts hκ.1 hκ.2 hΔ0.le hΔ1
    by_contra hlt
    have hlt := not_le.mp hlt
    nlinarith
  -- edge linear cap
  have hEt_cap : ∀ s ∈ Ioo (0 : ℝ) 1,
      |Etilde0 s| ≤ max (2 * CW) 8 * Δ * (1 + edgeU (AOf (kappaStar - δ) Δ) s) := by
    intro s hs
    have hu_nn : 0 ≤ edgeU (AOf (kappaStar - δ) Δ) s := edgeU_nonneg_of_mem_Ioo (AOf_nonneg _ _) hs
    have hW : (p4Edge s).W ≤ CW * (1 + edgeU (AOf (kappaStar - δ) Δ) s) := hCW (AOf_nonneg _ _) s hs
    have hr : rStar (edgeU0 s) ≤ 8 := (rStar_le_of_nonneg (edgeU0_nonneg hs.1.le)).trans (by norm_num)
    have h1 : 2 * (p4Fam Δ).edgeW s ≤ max (2 * CW) 8 * Δ * (1 + edgeU (AOf (kappaStar - δ) Δ) s) := by
      dsimp only [p4Fam]
      calc 2 * (Δ * (p4Edge s).W)
          ≤ 2 * (Δ * (CW * (1 + edgeU (AOf (kappaStar - δ) Δ) s))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hΔ0.le) (by norm_num)
        _ = (2 * CW) * (Δ * (1 + edgeU (AOf (kappaStar - δ) Δ) s)) := by ring
        _ ≤ max (2 * CW) 8 * (Δ * (1 + edgeU (AOf (kappaStar - δ) Δ) s)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = max (2 * CW) 8 * Δ * (1 + edgeU (AOf (kappaStar - δ) Δ) s) := by ring
    have h2 : Δ * rStar (edgeU0 s) ≤ max (2 * CW) 8 * Δ * (1 + edgeU (AOf (kappaStar - δ) Δ) s) := by
      calc Δ * rStar (edgeU0 s)
          ≤ Δ * 8 := mul_le_mul_of_nonneg_left hr hΔ0.le
        _ ≤ Δ * (8 * (1 + edgeU (AOf (kappaStar - δ) Δ) s)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hΔ0.le
        _ = 8 * (Δ * (1 + edgeU (AOf (kappaStar - δ) Δ) s)) := by ring
        _ ≤ max (2 * CW) 8 * (Δ * (1 + edgeU (AOf (kappaStar - δ) Δ) s)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = max (2 * CW) 8 * Δ * (1 + edgeU (AOf (kappaStar - δ) Δ) s) := by ring
    exact (hEm'_bd s hs).2.2.trans (max_le h1 h2)
  have hEt_eq : ∀ s ∈ Ioo (0 : ℝ) 1, Etilde0 s = EhOf Δ Em' s := by
    intro s hs
    obtain ⟨-, h2, h3, -⟩ := hEqs s hs
    unfold EhOf
    rw [h3, h2]
  have hbt0 : 0 < btOf (kappaStar - δ) Δ := by linarith
  -- integrability on `(0,1)`
  have hTm_i' : IntegrableOn (fun v => Tm v / v ^ 2) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hTm_i
  have hEmax_i : IntegrableOn (fun s => max 0 (edgeG (p4Fam Δ) Em'
      (fun s => Δ * rStar (edgeU0 s)) s)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hEi
  have hrS_i : IntegrableOn (fun s => Δ * rStar (edgeU0 s)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (rStar_edgeU0_intervalIntegrable.const_mul Δ)
  have hEt_ae : ∀ s ∈ Ioo (0 : ℝ) 1, Etilde0 s =
      max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s) - Δ * rStar (edgeU0 s) := by
    intro s hs
    obtain ⟨-, h2, h3, -⟩ := hEqs s hs
    rw [h3, ← h2]
  have hEt_i : IntegrableOn Etilde0 (Ioo 0 1) :=
    (hEmax_i.sub hrS_i).congr_fun (fun s hs => (hEt_ae s hs).symm) measurableSet_Ioo
  -- the budget `σ ≥ 7 d`
  have hf := szF12_small_spin E.k4a_quad hδ0 hδ1 hΔ0.le hΔ1
  have hint : ∫ s in (0 : ℝ)..1, (max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s) -
      Δ * rStar (edgeU0 s)) =
      (∫ s in (0 : ℝ)..1, max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s)) -
        ∫ s in (0 : ℝ)..1, Δ * rStar (edgeU0 s) :=
    intervalIntegral.integral_sub hEi (rStar_edgeU0_intervalIntegrable.const_mul Δ)
  have hr := rStar_edgeU0_integral_eq Δ
  have hπ : 0 < π := Real.pi_pos
  have hTmI : 2 / π * ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 ≤ 1094 / 100 * Δ ^ 2 :=
    (mul_le_mul_of_nonneg_left hTm_le (by positivity)).trans hTb
  have hcomb : szF12 (kappaStar - δ) Δ +
      2 / π * (∫ s in (0 : ℝ)..1, (max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s) -
        Δ * rStar (edgeU0 s))) + 2 / π * ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 ≤ -(7 * (δ + Δ ^ 2)) := by
    have : 2 / π * ∫ s in (0 : ℝ)..1,
        (max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s) - Δ * rStar (edgeU0 s)) =
        2 / π * (∫ s in (0 : ℝ)..1, max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s)) -
          Δ * szD0 := by
      rw [hint, mul_sub, hr]
    rw [this]
    nlinarith [sq_nonneg Δ]
  have hsig : 7 * (δ + Δ ^ 2) ≤ circleSigma (btOf (kappaStar - δ) Δ) Δ Tm Etilde0 := by
    have h1 := circleSigma_ge (κ := kappaStar - δ) (Δ := Δ) (c := 7 * (δ + Δ ^ 2)) (Em := Em') (Tm := Tm)
      (by linarith [hcomb])
    have h2 : circleSigma (btOf (kappaStar - δ) Δ) Δ Tm Etilde0 =
        circleSigma (btOf (kappaStar - δ) Δ) Δ Tm (EhOf Δ Em') := by
      unfold circleSigma
      rw [setIntegral_congr_fun measurableSet_Ioo (fun s hs => hEt_eq s hs)]
    rw [h2]; exact h1
  -- `‖Eh‖₁ ≤ 7π`
  have hnorm : (∫ s in Ioo (0 : ℝ) 1, |Etilde0 s|) ≤ 7 * π := by
    have hpt : ∀ s ∈ Ioo (0 : ℝ) 1, |Etilde0 s| ≤
        max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s) + Δ * rStar (edgeU0 s) := by
      intro s hs
      have h0 : 0 ≤ Δ * rStar (edgeU0 s) := mul_nonneg hΔ0.le (rStar_edgeU0_nonneg hs)
      rw [hEt_ae s hs, abs_le]
      constructor <;> linarith [le_max_left 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s),
        le_max_right 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s)]
    have h1 := setIntegral_mono_on hEt_i.abs (hEmax_i.add hrS_i) measurableSet_Ioo hpt
    simp only [Pi.add_apply] at h1
    rw [integral_add hEmax_i hrS_i] at h1
    have e1 : (∫ s in Ioo (0 : ℝ) 1, max 0 (edgeG (p4Fam Δ) Em'
        (fun s => Δ * rStar (edgeU0 s)) s)) = ∫ s in (0 : ℝ)..1, max 0 (edgeG (p4Fam Δ) Em'
        (fun s => Δ * rStar (edgeU0 s)) s) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have e2 : (∫ s in Ioo (0 : ℝ) 1, Δ * rStar (edgeU0 s)) = ∫ s in (0 : ℝ)..1, Δ * rStar (edgeU0 s) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rw [e1, e2] at h1
    have hd5 := szD0_le_five
    have hπ2 : 0 < π / 2 := by positivity
    have hA : (∫ s in (0 : ℝ)..1, max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s)) ≤
        π / 2 * (373 / 100 * Δ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hEb hπ2.le
      have e : π / 2 * (2 / π * ∫ s in (0 : ℝ)..1, max 0 (edgeG (p4Fam Δ) Em'
          (fun s => Δ * rStar (edgeU0 s)) s)) = ∫ s in (0 : ℝ)..1, max 0 (edgeG (p4Fam Δ) Em'
          (fun s => Δ * rStar (edgeU0 s)) s) := by field_simp
      rw [e] at this; exact this
    have hB : (∫ s in (0 : ℝ)..1, Δ * rStar (edgeU0 s)) ≤ π / 2 * (5 * Δ) := by
      have e : (∫ s in (0 : ℝ)..1, Δ * rStar (edgeU0 s)) = π / 2 * (Δ * szD0) := by
        rw [← hr]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by nlinarith [hd5]) hπ2.le
    nlinarith [mul_pos hπ hΔ0, mul_nonneg hπ.le (sq_nonneg Δ)]
  -- `B_S`
  have hBS : Cn * Δ ^ 2 + (∫ v in (0 : ℝ)..1, Tm v / v ^ 2) ≤ (Cn + 547 / 100 * π) * Δ ^ 2 := by
    have hbud' : ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 ≤ 547 / 100 * π * Δ ^ 2 := by
      have h2 : 2 / π * (∫ v in (0 : ℝ)..1, Tm v / v ^ 2) * (π / 2) ≤ 1094 / 100 * Δ ^ 2 * (π / 2) :=
        mul_le_mul_of_nonneg_right hTmI (by positivity)
      have e : 2 / π * (∫ v in (0 : ℝ)..1, Tm v / v ^ 2) * (π / 2) = ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 := by
        field_simp
      rw [e] at h2; linarith
    nlinarith
  refine ⟨Em', Etilde0, Tm, hTm_m, hEt_m, hEm'_maj, hTm_maj, ?_, fun v hv => (hTm_cap v hv).1, ?_, ?_,
    hTm_i', hEt_i, ?_, hsig, hnorm, hBS⟩
  · intro s hs
    rw [hEt_eq s hs]
    exact edge_dom_EhOf Δ Em' s
  · intro x hx
    exact hKS hΔ0.le hbt19 hTm_p4 x hx
  · intro u hu
    obtain ⟨hs0, hs1, hsu, -⟩ := zetaB_tendsto_edge_quarter hbt0 hu
    have h1 := hEt_cap (edgeS (btOf (kappaStar - δ) Δ) u) ⟨hs0, hs1⟩
    have hA : AOf (kappaStar - δ) Δ = aOfBt (btOf (kappaStar - δ) Δ) := rfl
    have hsu' : edgeU (aOfBt (btOf (kappaStar - δ) Δ)) (edgeS (btOf (kappaStar - δ) Δ) u) = u := hsu
    rw [hA, hsu'] at h1
    rw [abs_of_pos hu]
    exact h1
  · intro v hv
    have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, by linarith [hv.2]⟩
    rw [abs_of_nonneg (hTm_cap v hv1).1]
    refine (hTm_cap v hv1).2.trans ?_
    simp only [hcapdef, hv.2, ite_true]
    exact min_le_left _ _


/-! ### Section 3: parameter range and exponent bookkeeping -/

lemma continuous_aOfBt_btOf : Continuous (fun p : ℝ × ℝ => aOfBt (btOf (kappaStar - p.1) p.2)) := by
  unfold aOfBt btOf
  fun_prop

/-- **Parameter range.** For every `δ_t > 0` there is `η ∈ (0, 1/20000]`, `η < δ_t`, such that
`0 ≤ δ, Δ ≤ η` give `|A - 1| < δ_t` for `A = aOfBt (btOf (κ_* - δ) Δ)` (continuity at
`(δ, Δ) = (0, 0)`, `b_t(κ_*, 0) = ξ_*`, `A(ξ_*) = 1`). -/
lemma exists_range {δt : ℝ} (hδt : 0 < δt) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 20000 ∧ η < δt ∧
    ∀ δ Δ : ℝ, 0 ≤ δ → δ ≤ η → 0 ≤ Δ → Δ ≤ η →
      |aOfBt (btOf (kappaStar - δ) Δ) - 1| < δt := by
  have hc := continuous_aOfBt_btOf.continuousAt (x := ((0 : ℝ), (0 : ℝ)))
  obtain ⟨ρ, hρ, hρδ⟩ := Metric.continuousAt_iff.1 hc δt hδt
  have h0 : aOfBt (btOf (kappaStar - 0) 0) = 1 := by
    rw [sub_zero, btOf_kappaStar_zero]; exact aOfBt_xiStar
  refine ⟨min (min (ρ / 2) (1 / 20000)) (δt / 2), lt_min (lt_min (by positivity) (by norm_num))
    (by positivity), (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
  · exact (min_le_right _ _).trans_lt (by linarith)
  · intro δ Δ hδ0 hδ hΔ0 hΔ
    have hη : min (min (ρ / 2) (1 / 20000)) (δt / 2) ≤ ρ / 2 :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hd : dist ((δ, Δ) : ℝ × ℝ) (0, 0) < ρ := by
      rw [Prod.dist_eq]
      simp only [Real.dist_eq, sub_zero]
      refine max_lt ?_ ?_
      · rw [abs_of_nonneg hδ0]; linarith
      · rw [abs_of_nonneg hΔ0]; linarith
    have h1 := hρδ hd
    rw [Real.dist_eq] at h1
    have h2 : |aOfBt (btOf (kappaStar - δ) Δ) - aOfBt (btOf (kappaStar - 0) 0)| < δt := h1
    rwa [h0] at h2

lemma tanh_pi_ninth_le {bt : ℝ} (h : 1 / 9 ≤ bt) :
    Real.tanh (π / 9) ≤ Real.tanh (π * bt) :=
  tanh_mono' (by nlinarith [Real.pi_pos])

lemma aOfBt_le_one {bt : ℝ} (h0 : 0 < bt) (h : bt ≤ xiStar) : aOfBt bt ≤ 1 := by
  rw [← aOfBt_xiStar]
  unfold aOfBt
  have hs : Real.sinh (π * bt) ≤ Real.sinh (π * xiStar) :=
    Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left h Real.pi_pos.le)
  have h1 : 0 ≤ Real.sinh (π * bt) := (Real.sinh_pos_iff.2 (by positivity)).le
  exact pow_le_pow_left₀ h1 hs 2

/-- **Exponent bookkeeping for `eq:L-scaled-tip`.** For `D₃ ≤ D₃ᵐ`, `D₂ ≤ D₂ᵐ √d`, `0 < d ≤ 1`
there are `ε, c, K_c > 0` (depending only on `v_c, M_c, ζ₀, D₃ᵐ, D₂ᵐ`) with
`B ((2+η⁻¹)/(3/4))^m exp(a(D₃(√M_c ε√d)³ + D₂(√M_c ε√d)²) - a·2d·η·(3/4)) ≤
B K_c^m d^{-m} exp(-c a d^{3/2})`, `η = (√v_c/2)(ε√d)/2`. -/
lemma finish_exp {vc Mc ζ0 D3m D2m : ℝ} (hvc : 0 < vc) (hMc : 0 < Mc) (hζ0 : 0 < ζ0)
    (hD3m : 0 ≤ D3m) (hD2m : 0 ≤ D2m) :
    ∃ ε c Kc : ℝ, 0 < ε ∧ ε ≤ 1 / 5 ∧ 0 < c ∧ 0 < Kc ∧ ε ^ 2 ≤ vc / (64 * Mc) ∧
      √Mc * ε ≤ ζ0 ∧
      ∀ {d a D3 D2 B : ℝ} {m : ℕ}, 0 < d → d ≤ 1 → 0 ≤ a → 0 ≤ D3 → D3 ≤ D3m → 0 ≤ D2 →
        D2 ≤ D2m * √d → 0 ≤ B →
        B * ((2 + (√vc / 2 * (ε * √d) / 2)⁻¹) / (1 - 1 / 4)) ^ m *
          Real.exp (a * (D3 * (√Mc * (ε * √d)) ^ 3 + D2 * (√Mc * (ε * √d)) ^ 2) -
            a * 2 * d * (√vc / 2 * (ε * √d) / 2) * (1 - 1 / 4)) ≤
        B * Kc ^ m * (d ^ m)⁻¹ * Real.exp (-(c * a * (d * √d))) := by
  have hq : 0 < √Mc := Real.sqrt_pos.2 hMc
  have hsv : 0 < √vc := Real.sqrt_pos.2 hvc
  set q : ℝ := √Mc with hqdef
  set sv : ℝ := √vc with hsvdef
  set Q : ℝ := D3m * q ^ 3 + D2m * q ^ 2 + 1 with hQ
  have hQpos : 0 < Q := by positivity
  set ε : ℝ := min (min (1 / 5) (sv / (4 * Q))) (min (√(vc / (64 * Mc))) (ζ0 / q)) with hεdef
  have hε0 : 0 < ε := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (Real.sqrt_pos.2 (by positivity)) (by positivity))
  have hε1 : ε ≤ 1 / 5 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ sv / (4 * Q) := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ √(vc / (64 * Mc)) := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ ζ0 / q := (min_le_right _ _).trans (min_le_right _ _)
  have hεsq : ε ^ 2 ≤ vc / (64 * Mc) := by
    have h1 : ε ^ 2 ≤ (√(vc / (64 * Mc))) ^ 2 := pow_le_pow_left₀ hε0.le hε3 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hεq : q * ε ≤ ζ0 := by
    have := mul_le_mul_of_nonneg_left hε4 hq.le
    rwa [mul_div_cancel₀ _ hq.ne'] at this
  set c : ℝ := ε * sv / 8 with hc
  set Kc : ℝ := 8 / 3 * (1 + 2 / (sv * ε)) with hKc
  have hKcpos : 0 < Kc := by positivity
  refine ⟨ε, c, Kc, hε0, hε1, by positivity, hKcpos, hεsq, hεq, ?_⟩
  clear_value c Kc ε Q q sv
  intro d a D3 D2 B m hd hd1 ha hD3 hD3le hD2 hD2le hB
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = √d := ⟨_, rfl⟩
  rw [← hsdef] at hD2le ⊢
  have hs0 : 0 < s := hsdef ▸ Real.sqrt_pos.2 hd
  have hs1 : s ≤ 1 := hsdef ▸ Real.sqrt_le_one.2 hd1
  have hds : d = s ^ 2 := by rw [hsdef]; exact (Real.sq_sqrt hd.le).symm
  -- the exponent
  have hkey : D3m * q ^ 3 * ε ^ 3 + D2m * q ^ 2 * ε ^ 2 ≤ sv / 4 * ε := by
    have h1 : ε * (4 * Q) ≤ sv := by
      rw [le_div_iff₀ (by positivity)] at hε2; exact hε2
    have hε5 : ε ≤ 1 := by linarith
    have h3 : ε ^ 2 ≤ ε := by nlinarith
    have h4 : ε ^ 3 ≤ ε := by nlinarith
    have hA : D3m * q ^ 3 * ε ^ 3 ≤ D3m * q ^ 3 * ε := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hB' : D2m * q ^ 2 * ε ^ 2 ≤ D2m * q ^ 2 * ε := mul_le_mul_of_nonneg_left h3 (by positivity)
    have : (D3m * q ^ 3 + D2m * q ^ 2) * ε ≤ ε * Q := by rw [hQ]; nlinarith
    nlinarith
  have e1 : D3 * (q * (ε * s)) ^ 3 ≤ D3m * q ^ 3 * ε ^ 3 * s ^ 3 := by
    have : (q * (ε * s)) ^ 3 = q ^ 3 * ε ^ 3 * s ^ 3 := by ring
    rw [this]
    calc D3 * (q ^ 3 * ε ^ 3 * s ^ 3) ≤ D3m * (q ^ 3 * ε ^ 3 * s ^ 3) :=
          mul_le_mul_of_nonneg_right hD3le (by positivity)
      _ = _ := by ring
  have e2 : D2 * (q * (ε * s)) ^ 2 ≤ D2m * q ^ 2 * ε ^ 2 * s ^ 3 := by
    calc D2 * (q * (ε * s)) ^ 2 ≤ D2m * s * (q * (ε * s)) ^ 2 :=
          mul_le_mul_of_nonneg_right hD2le (sq_nonneg _)
      _ = _ := by ring
  have e3 : a * 2 * d * (sv / 2 * (ε * s) / 2) * (1 - 1 / 4) = a * (3 / 8) * sv * ε * s ^ 3 := by
    rw [hds]; ring
  have hs3 : 0 ≤ s ^ 3 := by positivity
  have hexp : a * (D3 * (q * (ε * s)) ^ 3 + D2 * (q * (ε * s)) ^ 2) -
      a * 2 * d * (sv / 2 * (ε * s) / 2) * (1 - 1 / 4) ≤ -(c * a * (d * s)) := by
    rw [e3]
    have h1 : a * (D3 * (q * (ε * s)) ^ 3 + D2 * (q * (ε * s)) ^ 2) ≤
        a * ((D3m * q ^ 3 * ε ^ 3 + D2m * q ^ 2 * ε ^ 2) * s ^ 3) := by
      refine mul_le_mul_of_nonneg_left ?_ ha
      calc D3 * (q * (ε * s)) ^ 3 + D2 * (q * (ε * s)) ^ 2
          ≤ D3m * q ^ 3 * ε ^ 3 * s ^ 3 + D2m * q ^ 2 * ε ^ 2 * s ^ 3 := add_le_add e1 e2
        _ = _ := by ring
    have h2 : a * ((D3m * q ^ 3 * ε ^ 3 + D2m * q ^ 2 * ε ^ 2) * s ^ 3) ≤ a * (sv / 4 * ε * s ^ 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkey hs3) ha
    have h3 : c * a * (d * s) = a * (sv * ε / 8 * s ^ 3) := by rw [hc, hds]; ring
    have h4 : a * (sv / 4 * ε * s ^ 3) - a * (3 / 8) * sv * ε * s ^ 3 = -(a * (sv * ε / 8 * s ^ 3)) := by
      ring
    rw [h3]
    linarith only [h1, h2, h4]
  -- the prefactor
  have hη : 0 < sv / 2 * (ε * s) / 2 := by positivity
  have hpre : (2 + (sv / 2 * (ε * s) / 2)⁻¹) / (1 - 1 / 4) ≤ Kc / s := by
    have hsi : 1 ≤ s⁻¹ := by rw [one_le_inv₀ hs0]; exact hs1
    have e : (2 + (sv / 2 * (ε * s) / 2)⁻¹) / (1 - 1 / 4) =
        8 / 3 * (1 + (2 / (sv * ε)) * s⁻¹) := by
      field_simp; ring
    have e' : Kc / s = 8 / 3 * (s⁻¹ + (2 / (sv * ε)) * s⁻¹) := by
      rw [hKc, div_eq_mul_inv]; ring
    rw [e, e']
    have ht : 0 ≤ 2 / (sv * ε) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    linarith only [hsi]
  have hpre0 : 0 ≤ (2 + (sv / 2 * (ε * s) / 2)⁻¹) / (1 - 1 / 4) := by
    have := inv_pos.2 hη
    positivity
  have hpm : ((2 + (sv / 2 * (ε * s) / 2)⁻¹) / (1 - 1 / 4)) ^ m ≤ Kc ^ m * (d ^ m)⁻¹ := by
    calc ((2 + (sv / 2 * (ε * s) / 2)⁻¹) / (1 - 1 / 4)) ^ m ≤ (Kc / s) ^ m :=
          pow_le_pow_left₀ hpre0 hpre m
      _ = Kc ^ m * (s ^ m)⁻¹ := by rw [div_pow, div_eq_mul_inv]
      _ ≤ Kc ^ m * (d ^ m)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hKcpos.le m)
          refine inv_anti₀ (pow_pos hd m) ?_
          have : d ≤ s := by rw [hds]; nlinarith only [hs0, hs1]
          exact pow_le_pow_left₀ hd.le this m
  calc B * ((2 + (sv / 2 * (ε * s) / 2)⁻¹) / (1 - 1 / 4)) ^ m *
        Real.exp (a * (D3 * (q * (ε * s)) ^ 3 + D2 * (q * (ε * s)) ^ 2) -
          a * 2 * d * (sv / 2 * (ε * s) / 2) * (1 - 1 / 4))
      ≤ B * (Kc ^ m * (d ^ m)⁻¹) * Real.exp (-(c * a * (d * s))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpm hB) (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le
          (mul_nonneg hB (mul_nonneg (pow_nonneg hKcpos.le m) (inv_nonneg.2 (pow_nonneg hd.le m))))
    _ = _ := by ring


/-! ### Section 4: the headline -/

lemma comb_le {C1 C T Kc dm E : ℝ} (h : C1 ≤ C) (hT : 0 ≤ T) (hKc : 0 ≤ Kc) (hdm : 0 ≤ dm)
    (hE : 0 ≤ E) : C1 * T * Kc * dm * E ≤ C * Kc * T * dm * E := by
  have := mul_le_mul_of_nonneg_right h (mul_nonneg (mul_nonneg (mul_nonneg hKc hT) hdm) hE)
  calc C1 * T * Kc * dm * E = C1 * (Kc * T * dm * E) := by ring
    _ ≤ C * (Kc * T * dm * E) := this
    _ = C * Kc * T * dm * E := by ring


/-- **`eq:L-scaled-tip` of Lemma L.3a for the `P_4` symbol, outright** (`spinnotes:L3a`, last
paragraph of the proof; the small-spin specialisation).  There are absolute constants
`η ∈ (0, 1/20000]`, `C, c, ε > 0` and `m ∈ ℕ` such that for `0 ≤ δ = κ_* - κ ≤ η`,
`Δ = j/(2a) ≤ η`, `d = δ + Δ² > 0`, `b_t = b_t(κ, Δ)` and every `b'` with
`|b' - b_t| ≤ ε² d / 4`,
`|H_j(b')| e^{12 a L_Δ(b')} ≤ C N² μ a² log(2+a) M[Φ] · d^{-m} · exp(-c a d^{3/2})`,
`d^{3/2} = d √d`.  Both regimes are covered: `δ ≥ Δ` (plain row, `σ ≥ 2d`, `M ≡ 1`, `E = S = 0`,
`K = 0`) and `δ ≤ Δ`, `Δ > 0` (`P_4` symbol, `σ ≥ 7d`, `‖E‖₁ = O(1)`, `B_S = O(Δ²)`,
`K = O(Δ)`).  The prefactor `N² μ a² log(2+a)` is `O(a^{P})` for `N, μ ≤ a`
(`N + μ ≤ a`), i.e. the paper's `a^P`.  The parameter range is the paper's `Δ ≤ 5·10⁻⁵`,
`δ ≤ 10⁻⁴` shrunk to `η` (the range of the uniform tip expansion `tip_uniform`); the paper only
needs small `d`.  Only the certified enclosures `SpinZEnclosures` are assumed. -/
theorem spinZ_scaledTip (E : SpinZEnclosures) :
    ∃ η C ε c : ℝ, ∃ m : ℕ, 0 < η ∧ η ≤ 1 / 20000 ∧ 0 < C ∧ 0 < ε ∧ 0 < c ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {δ Δ d : ℝ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ →
        (N + μ : ℝ) ≤ a → SpinTestClass a Φ → Δ = (j : ℝ) / (2 * a) → 0 ≤ δ → δ ≤ η → Δ ≤ η →
        d = δ + Δ ^ 2 → 0 < d →
        ∀ {b' : ℂ}, ‖b' - ((btOf (kappaStar - δ) Δ : ℝ) : ℂ)‖ ≤ ε ^ 2 * d / 4 →
          ‖tipRow a Φ N μ j Δ b'‖ ≤
            C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * (d ^ m)⁻¹ *
              Real.exp (-(c * a * (d * √d))) := by
  have hk : K1PosHyp := E.k1_pos
  obtain ⟨δt, r, Mt, Nt, Ct, hδt, hr, hr1, hCt, hTU⟩ := tip_uniform
  obtain ⟨η, hη0, hη1, hηδ, hηA⟩ := exists_range hδt
  obtain ⟨v₁, Ccap, KS, KE, hv₁, hv₁h, hCcap, hKS, hKE, hW⟩ := p4_witnesses E
  have hξ := xiStar_pos
  obtain ⟨CA, PA, ζA, K', hCA, hPA, hζA, hK', hA⟩ := tip_average_scaled_p4 hk
    (bt_lo := 1 / 9) (B0 := xiStar) (r := r) (Mt := Mt) (Nt := Nt) (v0 := v₁) (by norm_num)
    hξ.le hr hv₁ (by linarith)
  obtain ⟨CB, PB, ζB, hCB, hPB, hζB, hB⟩ := tip_average_scaled_plain (B0 := xiStar) (r := r)
    (Mt := Mt) (Nt := Nt) hξ.le hr
  have hπ := Real.pi_pos
  set vc : ℝ := 2 * π * Real.tanh (π / 9) with hvcdef
  have hvc : 0 < vc := by
    have := tanh_pos_of_pos (show 0 < π / 9 by positivity)
    positivity
  set Mc : ℝ := 48 * π with hMcdef
  have hMc : 0 < Mc := by positivity
  set ζ0 : ℝ := min ζA ζB with hζ0def
  have hζ0 : 0 < ζ0 := lt_min hζA hζB
  have hCb0 : 0 ≤ tipCbound r Mt Nt := by
    have h1 := (hTU 1 0 (by simpa using hδt) le_rfl hδt).1
    exact tipCbound_nonneg h1
  set D3m : ℝ := 32 / (3 * π) + Ct * (2 * δt) + tipCbound r Mt Nt + 7 * π with hD3mdef
  have hD3m : 0 ≤ D3m := by positivity
  set D2m : ℝ := max (6 / v₁ ^ 2) 1 * ((Ccap + 547 / 100 * π) + K') with hD2mdef
  have hD2m : 0 ≤ D2m := by positivity
  obtain ⟨ε, c, Kc, hε0, hε5, hc, hKc, hε2, hεq, hfin⟩ := finish_exp hvc hMc hζ0 hD3m hD2m
  set m : ℕ := ⌈max 1 (max PA PB)⌉₊ with hmdef
  have hmA : max 1 PA ≤ (m : ℝ) :=
    (max_le_max le_rfl (le_max_left _ _)).trans (Nat.le_ceil _)
  have hmB : max 1 PB ≤ (m : ℝ) :=
    (max_le_max le_rfl (le_max_right _ _)).trans (Nat.le_ceil _)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := (le_max_left _ _).trans (Nat.le_ceil _)
    exact_mod_cast this
  refine ⟨η, max CA CB * Kc ^ m, ε, c, m, hη0, hη1, by positivity, hε0, hc, ?_⟩
  intro a N μ j Φ δ Δ d ha hN hN1 hμ hNμ hΦ hΔdef hδ0 hδη hΔη hd hd0 b' hb'
  subst hΔdef
  subst hd
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔ
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by positivity
  have hδ1 : δ ≤ 1 / 20000 := hδη.trans hη1
  have hΔ1 : Δ ≤ 1 / 20000 := hΔη.trans hη1
  have hΔ2 : Δ ≤ 2 / 25 := by linarith
  have hκ : kappaStar - δ ∈ Icc (kappaStar - 1 / 10000) kappaStar :=
    ⟨by linarith, by linarith⟩
  obtain ⟨hb0, hbx, hb2, hsq⟩ := btOf_facts hκ.1 hκ.2 hΔ0 hΔ1
  set bt : ℝ := btOf (kappaStar - δ) Δ with hbtdef
  have hbt19 : 1 / 9 ≤ bt := by
    by_contra h
    have h := not_le.mp h
    nlinarith only [h, hb0, hb2, mul_pos (sub_pos.2 h) (by positivity : 0 < 1 / 9 + bt)]
  have hAlt : |aOfBt bt - 1| < δt := hηA δ Δ hδ0 hδη hΔ0 hΔη
  obtain ⟨hH, hc3⟩ := hTU (aOfBt bt) Δ hAlt hΔ0 (lt_of_le_of_lt hΔη hηδ)
  have hc3n : ‖tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ)‖ ≤ 32 / (3 * π) + Ct * (2 * δt) := by
    have h1 := norm_sub_norm_le (tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ))
      (((-32 / (3 * π) : ℝ) : ℂ))
    have h2 : ‖(((-32 / (3 * π) : ℝ) : ℂ))‖ = 32 / (3 * π) := by
      have h3π : 0 < 3 * π := by positivity
      have hneg : (-32 / (3 * π) : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) h3π
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg]
      ring
    have h3 : Ct * (|aOfBt bt - 1| + Δ) ≤ Ct * (2 * δt) :=
      mul_le_mul_of_nonneg_left (by linarith only [lt_of_le_of_lt hΔη hηδ, hAlt]) hCt
    linarith only [h1, h2, h3, hc3]
  have hd1 : δ + Δ ^ 2 ≤ 1 := by
    nlinarith only [hδ1, hΔ1, hΔ0, mul_nonneg hΔ0 (sub_nonneg.2 hΔ1)]
  have hAle : aOfBt bt ≤ 1 := aOfBt_le_one hb0 hbx
  have hvc' : vc ≤ 2 * π * Real.tanh (π * bt) :=
    mul_le_mul_of_nonneg_left (tanh_pi_ninth_le hbt19) (by positivity)
  have hM' : 24 * π * (1 + aOfBt bt) ≤ Mc := by
    rw [hMcdef]; nlinarith only [mul_nonneg hπ.le (sub_nonneg.2 hAle)]
  have hεd : ε ^ 2 * (δ + Δ ^ 2) ≤ vc / (64 * Mc) :=
    (mul_le_mul_of_nonneg_left hd1 (sq_nonneg ε)).trans (by linarith [hε2])
  have hρbt : 2 * (ε ^ 2 * (δ + Δ ^ 2)) < bt := by
    have h1 : ε ^ 2 ≤ 1 / 25 := by nlinarith only [hε5, hε0]
    have h2 : ε ^ 2 * (δ + Δ ^ 2) ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hd1 (sq_nonneg ε)
    linarith only [h1, h2, hbt19]
  have hsqrt : √Mc * √(ε ^ 2 * (δ + Δ ^ 2)) ≤ ζ0 := by
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0.le]
    have hs1 : √(δ + Δ ^ 2) ≤ 1 := Real.sqrt_le_one.2 hd1
    calc √Mc * (ε * √(δ + Δ ^ 2)) ≤ √Mc * (ε * 1) := by
          gcongr
      _ ≤ ζ0 := by linarith only [hεq]
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one ha
  set T : ℝ := (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hExp0 : 0 ≤ Real.exp (-(c * a * ((δ + Δ ^ 2) * √(δ + Δ ^ 2)))) := (Real.exp_pos _).le
  have hdm0 : 0 ≤ ((δ + Δ ^ 2) ^ m)⁻¹ := inv_nonneg.2 (pow_nonneg hd0.le m)
  by_cases hΔδ : Δ ≤ δ
  · -- plain slice `δ ≥ Δ`
    have hσ : 2 * (δ + Δ ^ 2) ≤ -(12 * szC1 bt Δ) := by
      have := szF12_le_neg_two_d E.k4a_quad (by linarith) hΔ0 hΔ1 hΔδ
      have h12 : szF12 (kappaStar - δ) Δ = 12 * szC1 bt Δ := rfl
      linarith
    have h1 := hB ha hN hN1 hμ hNμ hΔ2 hΦ hb0 hbx hH hvc hvc' hM' hd0 hε0 hεd hρbt
      (hsqrt.trans (min_le_right _ _)) (cs := 2) (m := m) (by norm_num) hσ hmB hb'
    have hD3 : 0 ≤ ‖tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ)‖ + tipCbound r Mt Nt :=
      add_nonneg (norm_nonneg _) hCb0
    have hD3le : ‖tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ)‖ + tipCbound r Mt Nt ≤ D3m := by
      rw [hD3mdef]; linarith only [hc3n, hπ]
    have h2 := hfin (d := δ + Δ ^ 2) (a := a) (D3 := ‖tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ)‖ +
      tipCbound r Mt Nt) (D2 := 0) (B := CB * T) (m := m) hd0 hd1 ha0.le hD3 hD3le le_rfl
      (by positivity) (mul_nonneg hCB.le hT0)
    refine (h1.trans h2).trans ?_
    have := comb_le (C1 := CB) (C := max CA CB) (T := T) (Kc := Kc ^ m)
      (dm := ((δ + Δ ^ 2) ^ m)⁻¹) (E := Real.exp (-(c * a * ((δ + Δ ^ 2) * √(δ + Δ ^ 2)))))
      (le_max_right _ _) hT0 (pow_nonneg hKc.le m) hdm0 hExp0
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  · -- `P_4` regime `δ < Δ`
    have hδΔ : δ < Δ := not_le.mp hΔδ
    have hΔpos : 0 < Δ := hδ0.trans_lt hδΔ
    obtain ⟨Em, Eh, Tm, hTm_m, hEh_m, hEm, hTm, hdom, hTm0, hScap, hEcap, hSi, hEi, hSB, hsig, hEn,
      hBS⟩ := hW δ Δ hδ0 hδΔ.le hΔpos hΔ1
    have hκ2 : 0 < kappaStar - δ - 2 * Δ := by
      have : 0 < (kappaStar - δ - 2 * Δ) / 4 := hsq ▸ pow_pos hb0 2
      linarith
    have hD : CircleData (kappaStar - δ) a N μ j Φ Em Eh Tm (KS * Δ) (KE * Δ) :=
      ⟨ha, hN, hN1, hμ, hNμ, hΔ2, hκ2, hΦ, hEm, hTm, hTm_m, hEh_m, hdom, mul_nonneg hKS hΔ0,
        mul_nonneg hKE hΔ0, hScap, hEcap⟩
    have hB1 : 0 ≤ Ccap * Δ ^ 2 := by positivity
    have hσ2 : 2 * (δ + Δ ^ 2) ≤ circleSigma bt Δ Tm Eh := by linarith only [hsig, hd0]
    have h1 := hA hD hbt19 hbx hH hB1 hSi hEi hSB hvc hvc' hM' hd0 hε0 hεd hρbt
      (hsqrt.trans (min_le_left _ _)) (cs := 2) (m := m) (by norm_num) hσ2 hmA hb'
    have hD3 : 0 ≤ circleD3 r Mt Nt bt Δ Eh := by
      unfold circleD3
      have h2 : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, |Eh s| := integral_nonneg fun _ => abs_nonneg _
      exact add_nonneg (add_nonneg (norm_nonneg _) hCb0) h2
    have hD3le : circleD3 r Mt Nt bt Δ Eh ≤ D3m := by
      unfold circleD3
      rw [hD3mdef]; linarith only [hc3n, hEn, hπ]
    have hD2 : 0 ≤ circleD2 v₁ (Ccap * Δ ^ 2) K' Δ Tm := by
      unfold circleD2
      have h2 : 0 ≤ ∫ v in Ioo (0 : ℝ) 1, |Tm v| / v ^ 2 :=
        integral_nonneg fun v => by positivity
      positivity
    have hD2le : circleD2 v₁ (Ccap * Δ ^ 2) K' Δ Tm ≤ D2m * √(δ + Δ ^ 2) := by
      rw [hD2mdef]
      exact circleD2_le_sqrt hv₁ hK' hΔ0 (by linarith) hδ0 (by positivity) hTm0 hB1 hBS
    have h2 := hfin (d := δ + Δ ^ 2) (a := a) (D3 := circleD3 r Mt Nt bt Δ Eh)
      (D2 := circleD2 v₁ (Ccap * Δ ^ 2) K' Δ Tm) (B := CA * T) (m := m) hd0 hd1 ha0.le hD3 hD3le hD2
      hD2le (mul_nonneg hCA.le hT0)
    refine (h1.trans h2).trans ?_
    have := comb_le (C1 := CA) (C := max CA CB) (T := T) (Kc := Kc ^ m)
      (dm := ((δ + Δ ^ 2) ^ m)⁻¹) (E := Real.exp (-(c * a * ((δ + Δ ^ 2) * √(δ + Δ ^ 2)))))
      (le_max_left _ _) hT0 (pow_nonneg hKc.le m) hdm0 hExp0
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))


lemma prefactor_le_a_pow {a : ℝ} {N μ : ℕ} (ha : 100 ≤ a) (hNμ : (N + μ : ℝ) ≤ a) :
    (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) ≤ 2 * a ^ 6 := by
  have ha0 : 0 < a := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
  have hN : (N : ℝ) ≤ a := by linarith
  have hμa : (μ : ℝ) ≤ a := by linarith
  have hlog : Real.log (2 + a) ≤ 2 * a := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + a by linarith)
    linarith
  have h1 : (N : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hN0 hN 2
  have h2 : (N : ℝ) ^ 2 * (μ : ℝ) ≤ a ^ 2 * a := mul_le_mul h1 hμa hμ0 (by positivity)
  have hl0 : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  calc (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a)
      ≤ (a ^ 2 * a * a ^ 2) * (2 * a) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity)) hlog hl0 (by positivity)
    _ = 2 * a ^ 6 := by ring

/-- **`eq:L-scaled-tip` in the paper's `a^P` form** (`N + μ ≤ a` so `N² μ a² log(2+a) ≤ 2 a⁶`):
`|H_j(b')| e^{12 a L_Δ(b')} ≤ C a⁶ d^{-m} e^{-c a d^{3/2}} M[Φ]`. -/
theorem spinZ_scaledTip_poly (E : SpinZEnclosures) :
    ∃ η C ε c : ℝ, ∃ m : ℕ, 0 < η ∧ η ≤ 1 / 20000 ∧ 0 < C ∧ 0 < ε ∧ 0 < c ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {δ Δ d : ℝ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ →
        (N + μ : ℝ) ≤ a → SpinTestClass a Φ → Δ = (j : ℝ) / (2 * a) → 0 ≤ δ → δ ≤ η → Δ ≤ η →
        d = δ + Δ ^ 2 → 0 < d →
        ∀ {b' : ℂ}, ‖b' - ((btOf (kappaStar - δ) Δ : ℝ) : ℂ)‖ ≤ ε ^ 2 * d / 4 →
          ‖tipRow a Φ N μ j Δ b'‖ ≤
            C * a ^ 6 * (d ^ m)⁻¹ * Real.exp (-(c * a * (d * √d))) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨η, C, ε, c, m, hη0, hη1, hC, hε, hc, h⟩ := spinZ_scaledTip E
  refine ⟨η, 2 * C, ε, c, m, hη0, hη1, by positivity, hε, hc, ?_⟩
  intro a N μ j Φ δ Δ d ha hN hN1 hμ hNμ hΦ hΔ hδ0 hδη hΔη hd hd0 b' hb'
  have h1 := h ha hN hN1 hμ hNμ hΦ hΔ hδ0 hδη hΔη hd hd0 hb'
  have hpre := prefactor_le_a_pow ha hNμ
  have hM0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
  have hdm0 : 0 ≤ (d ^ m)⁻¹ := inv_nonneg.2 (pow_nonneg hd0.le m)
  have hE0 := (Real.exp_pos (-(c * a * (d * √d)))).le
  refine h1.trans ?_
  have := mul_le_mul_of_nonneg_right hpre hM0
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC.le)
    (mul_nonneg hdm0 hE0)
  calc C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * (d ^ m)⁻¹ * Real.exp (-(c * a * (d * √d)))
      = C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * ((d ^ m)⁻¹ * Real.exp (-(c * a * (d * √d)))) := by
        ring
    _ ≤ C * (2 * a ^ 6 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
        ((d ^ m)⁻¹ * Real.exp (-(c * a * (d * √d)))) := h3
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.plainRow_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms plainRow_bound

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_average_scaled_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_average_scaled_plain

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p4_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms p4_witnesses

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.finish_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finish_exp

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_scaledTip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_scaledTip

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.exists_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_range

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_scaledTip_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_scaledTip_poly

end FormalResearch.ModularBootstrap.Spin.SpinZ
