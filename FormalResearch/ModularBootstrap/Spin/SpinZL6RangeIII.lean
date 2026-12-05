module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL6Box
public import FormalResearch.ModularBootstrap.Spin.SpinZL4Beff
public import FormalResearch.ModularBootstrap.Spin.SpinZL4PartIc
public import FormalResearch.ModularBootstrap.Spin.SpinZTipCompact

/-!
# SPIN-Z Part L (L8, `spinnotes:L6`): range (iii), `Δ > 0.072`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.6 (`spinnotes:L6`),
range (iii): "For `Δ ≥ 0.072` with `b_t ≥ r/8`, the plain slope (`M ≡ 1`, `E = S = 0`, `K = 0`) of
`spinnotes:K4a`(2) and `eq:L29c` give `e^{-ca}`."

Proves the named Prop `L6RangeIII CT K1 ρ` of `SpinZL6Box` (the absolute `ν̃_V` mass of the
`(6K, 3K)` row `H_n` on `l6RegIII`: `Δ = j/(2a) > 0.072`, `b' > ρ`, `l6Low ≤ t < T`) for **every**
`ρ > 0`, so the threshold of `L6RangeIV` (`l6_rangeIV_exists`) can be used: `l6_rangeIII_iv`.

**Route.**
* `tip_average_scaled_plain_all`: `tip_average_scaled_plain` with `plainRow_bound_all` (all
  `Δ ≤ 1`) in place of `plainRow_bound` (`Δ ≤ 2/25`); the proof is that of `SpinZL6Scaled`.
* `plainTip_fixed` (`eq:L29c` for the plain row): at `κ = κ_*`, `Δ ∈ [0.072, 1]`, `b_t ≥ ρ/2`,
  `‖H_j e^{12 a L_Δ}‖ ≤ C N² μ a² log(2+a) M[Φ] e^{-ca}` on `|b' - b_t| ≤ R/4`, from the uniform
  tip expansion (`tip_uniform_compact`, `A ∈ [sinh²(πρ/2) ∧ 1, 1]`), `szF12_far_le`
  (`12 C₁^orig ≤ -1/200`, `K.4a`(2)) and the exponent bookkeeping `finish_exp` with `d = min(1/400, ρ/16)`.
* `l6_transfer`: the `ν̃_V` slice transfer for an arbitrary measurable region and `(N, μ)` (the second
  half of `l6_rangeIV`); `l6_window_small`: `K₁ (log a)^{2/3} + C_T ≤ θ a^{2/3}` eventually.
* `l6_rangeIII`: on a slice `(J, E)` of `l6RegIII`, `κ_* - 2Δ > 3ρ²` (so `b_t ≥ ρ/2`) and
  `|b' - b_t| ≤ θ/(4ρ) ≤ R/4`, then `plainTip_fixed` and `l6_transfer`.

Class: proved; the only inputs are the certified enclosures `SpinZEnclosures` (through
`szF12_far_le`).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: the plain tip average for every `Δ ≤ 1` -/

/-- **`eq:L-scaled-tip` for the plain row, `Δ ≤ 1`** (`tip_average_scaled_plain` with
`plainRow_bound_all` in place of `plainRow_bound`: the strip-edge input is the `M[Φ]` bound, valid
for every `j`). -/
theorem tip_average_scaled_plain_all {B0 r Mt Nt : ℝ} (hB0 : 0 ≤ B0) (hr : 0 < r) :
    ∃ C P ζ0 : ℝ, 0 < C ∧ 0 ≤ P ∧ 0 < ζ0 ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {bt : ℝ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 → SpinTestClass a Φ → 0 < bt → bt ≤ B0 →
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
  obtain ⟨CF, PF, hCF, hPF, hF⟩ := plainRow_bound_all hB0 hζ0pos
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




lemma aOfBt_mono_of_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : aOfBt x ≤ aOfBt y := by
  unfold aOfBt
  have h1 : 0 ≤ Real.sinh (π * x) := Real.sinh_nonneg_iff.2 (by positivity)
  exact pow_le_pow_left₀ h1 (Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left h Real.pi_pos.le)) 2

/-! ### Section 2: the fixed-radius tip bound for the plain row at `κ = κ_*`, `Δ ≥ 0.072` -/

/-- **`eq:L29c` for the plain row, `Δ ∈ [0.072, 1]`** (`spinnotes:L3a` with `M ≡ 1`, `E = S = 0`,
`K = 0`; `spinnotes:K4a`(2) through `szF12_far_le`).  For every `ρ > 0` there are `R, c, C > 0`
such that, for `κ = κ_*`, `Δ = j/(2a) ∈ [0.072, 1]` and `b_t = b_t(κ_*, Δ) ≥ ρ/2`, every
`b'` with `|b' - b_t| ≤ R/4` has
`|H_j(b')| e^{12 a L_Δ(b')} ≤ C N² μ a² log(2+a) M[Φ] e^{-c a}`. -/
theorem plainTip_fixed (E : SpinZEnclosures) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ R c C : ℝ, 0 < R ∧ 0 < c ∧ 0 < C ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ →
        (N + μ : ℝ) ≤ a → SpinTestClass a Φ →
        72 / 1000 ≤ (j : ℝ) / (2 * a) → (j : ℝ) / (2 * a) ≤ 1 →
        ρ / 2 ≤ btOf kappaStar ((j : ℝ) / (2 * a)) →
        ∀ {b' : ℂ}, ‖b' - ((btOf kappaStar ((j : ℝ) / (2 * a)) : ℝ) : ℂ)‖ ≤ R / 4 →
          ‖tipRow a Φ N μ j ((j : ℝ) / (2 * a)) b'‖ ≤
            C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (-(c * a)) := by
  set A₁ : ℝ := min (aOfBt (ρ / 2)) 1 with hA₁
  have hA₁pos : 0 < A₁ := by
    refine lt_min ?_ one_pos
    unfold aOfBt
    have := Real.sinh_pos_iff.2 (by positivity : 0 < π * (ρ / 2))
    positivity
  obtain ⟨r, Mt, Nt, Cc, hr, hr1, hCc, hTU⟩ :=
    tip_uniform_compact (A₁ := A₁) (A₂ := 1) (Δ₂ := 1) hA₁pos (min_le_right _ _) zero_le_one
  have hξ := xiStar_pos
  obtain ⟨CB, PB, ζB, hCB, hPB, hζB, hB⟩ := tip_average_scaled_plain_all (B0 := xiStar) (r := r)
    (Mt := Mt) (Nt := Nt) hξ.le hr
  have hπ := Real.pi_pos
  set vc : ℝ := 2 * π * Real.tanh (π * (ρ / 2)) with hvcdef
  have hvc : 0 < vc := by
    have := tanh_pos_of_pos (show 0 < π * (ρ / 2) by positivity)
    positivity
  set Mc : ℝ := 48 * π with hMcdef
  have hMc : 0 < Mc := by positivity
  have hCb0 : 0 ≤ tipCbound r Mt Nt := by
    have h1 := (hTU 1 0 (min_le_right _ _) le_rfl le_rfl zero_le_one).1
    exact tipCbound_nonneg h1
  set D3m : ℝ := Cc + tipCbound r Mt Nt with hD3mdef
  have hD3m : 0 ≤ D3m := by positivity
  obtain ⟨ε, c, Kc, hε0, hε5, hc, hKc, hε2, hεq, hfin⟩ :=
    finish_exp hvc hMc hζB hD3m (D2m := 0) le_rfl
  set d : ℝ := min (1 / 400) (ρ / 16) with hddef
  have hd0 : 0 < d := lt_min (by norm_num) (by positivity)
  have hd400 : d ≤ 1 / 400 := min_le_left _ _
  have hdρ : d ≤ ρ / 16 := min_le_right _ _
  have hd1 : d ≤ 1 := by linarith
  set m : ℕ := ⌈max 1 PB⌉₊ with hmdef
  have hm : max 1 PB ≤ (m : ℝ) := Nat.le_ceil _
  refine ⟨ε ^ 2 * d, c * (d * √d), CB * Kc ^ m * (d ^ m)⁻¹, by positivity,
    by positivity, by positivity, ?_⟩
  intro a N μ j Φ ha hN hN1 hμ hNμ hΦ hΔ72 hΔ1 hbtρ b' hb'
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔ
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by positivity
  set bt : ℝ := btOf kappaStar Δ with hbtdef
  have hbt0 : 0 < bt := lt_of_lt_of_le (by positivity) hbtρ
  have hκ : kappaStar ∈ Icc (kappaStar - 1 / 10000) kappaStar := ⟨by linarith, le_rfl⟩
  have hbx : bt ≤ xiStar := btOf_le_xiStar le_rfl hΔ0
  have hAle : aOfBt bt ≤ 1 := aOfBt_le_one hbt0 hbx
  have hAge : A₁ ≤ aOfBt bt := (min_le_left _ _).trans (aOfBt_mono_of_le (by positivity) hbtρ)
  obtain ⟨hH, hc3n⟩ := hTU (aOfBt bt) Δ hAge hAle hΔ0 hΔ1
  have hΔκ : Δ < kappaStar / 2 := by
    by_contra h
    push Not at h
    have : bt = 0 := by
      rw [hbtdef]; unfold btOf; rw [max_eq_left (by linarith)]; simp
    linarith
  have hσ : 2 * d ≤ -(12 * szC1 bt Δ) := by
    have := szF12_far_le E hκ hΔ72 hΔκ
    have h12 : szF12 kappaStar Δ = 12 * szC1 bt Δ := rfl
    linarith
  have hvc' : vc ≤ 2 * π * Real.tanh (π * bt) :=
    mul_le_mul_of_nonneg_left (tanh_mono' (mul_le_mul_of_nonneg_left hbtρ hπ.le)) (by positivity)
  have hM' : 24 * π * (1 + aOfBt bt) ≤ Mc := by
    rw [hMcdef]; nlinarith only [mul_nonneg hπ.le (sub_nonneg.2 hAle)]
  have hεd : ε ^ 2 * d ≤ vc / (64 * Mc) :=
    (mul_le_mul_of_nonneg_left hd1 (sq_nonneg ε)).trans (by linarith [hε2])
  have hρbt : 2 * (ε ^ 2 * d) < bt := by
    have h1 : ε ^ 2 ≤ 1 / 25 := by nlinarith only [hε5, hε0]
    have h2 : ε ^ 2 * d ≤ (1 / 25) * (ρ / 16) :=
      mul_le_mul h1 hdρ hd0.le (by norm_num)
    linarith only [h2, hbtρ, hρ]
  have hsqrt : √Mc * √(ε ^ 2 * d) ≤ ζB := by
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0.le]
    have hs1 : √d ≤ 1 := Real.sqrt_le_one.2 hd1
    calc √Mc * (ε * √d) ≤ √Mc * (ε * 1) := by gcongr
      _ ≤ ζB := by linarith only [hεq]
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one ha
  set T : ℝ := (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M with hTdef
  have hT0 : 0 ≤ T := by positivity
  have h1 := hB ha hN hN1 hμ hNμ hΔ1 hΦ hbt0 hbx hH hvc hvc' hM' hd0 hε0 hεd hρbt hsqrt
    (cs := 2) (m := m) (by norm_num) hσ hm hb'
  have hD3 : 0 ≤ ‖tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ)‖ + tipCbound r Mt Nt :=
    add_nonneg (norm_nonneg _) hCb0
  have hD3le : ‖tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ)‖ + tipCbound r Mt Nt ≤ D3m := by
    rw [hD3mdef]; linarith only [hc3n]
  have h2 := hfin (d := d) (a := a) (D3 := ‖tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ)‖ +
    tipCbound r Mt Nt) (D2 := 0) (B := CB * T) (m := m) hd0 hd1 ha0.le hD3 hD3le le_rfl
    (by simp) (mul_nonneg hCB.le hT0)
  refine (h1.trans h2).trans (le_of_eq ?_)
  rw [show c * a * (d * √d) = c * (d * √d) * a by ring]
  ring

/-! ### Section 3: the `ν̃_V` transfer for an arbitrary measurable region -/

/-- **Slice transfer** (the `ν̃_V` mass of a region from a pointwise slice bound).  If
`S ⊆ {t < T} ∩ {t ≥ 2}` is measurable and `|H_n| e^{2π(√(2a t_L) + √(2a t_R))} ≤ Bnd` at every slice
point `sliceMap J E ∈ S`, then `∫_S |H_n| dν̃_V ≤ 64 π⁴ T Bnd · T (2⌈T⌉ + 1)`.  This is the second half
of `l6_rangeIV`, for an arbitrary region and `(N, μ)`. -/
lemma l6_transfer {a T : ℝ} (ha : 2 ≤ a) (hT0 : 0 < T) {N μ : ℕ} {Φ : ℝ × ℝ → ℝ}
    (hΦc : Continuous (spinEvalT Φ)) {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S)
    (hST : S ⊆ {p : ℝ × ℝ | p.1 + p.2 < T}) (hS2 : S ⊆ {p : ℝ × ℝ | 2 ≤ p.1 + p.2})
    {Bnd : ℝ} (hBnd : 0 ≤ Bnd)
    (hpt : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → E < T → sliceMap J E ∈ S →
      |nuTildeHn a (spinEvalT Φ) N μ (sliceMap J E)| *
        Real.exp (2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
          2 * π * Real.sqrt (2 * a * ((E - J) / 2))) ≤ Bnd) :
    ∫⁻ p in S, ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N μ p| ∂(nuTildeV a) ≤
      ENNReal.ofReal (64 * π ^ 4 * T * Bnd * T * (2 * (⌈T⌉₊ : ℝ) + 1)) := by
  set F : ℝ × ℝ → ENNReal := S.indicator
    (fun q => ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N μ q|) with hF
  have hHm : Measurable fun q : ℝ × ℝ => ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N μ q| :=
    ((measurable_nuTildeHn a N μ hΦc.measurable).abs).ennreal_ofReal
  have hFm : Measurable F := hHm.indicator hSm
  have hslice : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → E < T →
      F (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E)) ≤
        ENNReal.ofReal (64 * π ^ 4 * T * Bnd) := by
    intro J E hJE hET
    by_cases hmem : sliceMap J E ∈ S
    · have h2 := hS2 hmem
      have hsumE : (sliceMap J E).1 + (sliceMap J E).2 = E := by
        simp only [sliceMap]; ring
      have hE2 : 2 ≤ E := by
        have : 2 ≤ (sliceMap J E).1 + (sliceMap J E).2 := h2
        linarith
      have hmax : 2 ≤ E + J ∨ 2 ≤ E - J := by
        by_contra hcon
        push Not at hcon
        linarith [hcon.1, hcon.2]
      have hρ := rhoV_le_exp (a := a) (E := E) (J := J) ha hJE
      have hG := nuTildeG_mul_le_rhoV (a := a) (E := E) (J := J) ha hJE hmax
      have hdens : nuTildeDens a (sliceMap J E) ≤ 64 * π ^ 4 * E *
          Real.exp (2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
            2 * π * Real.sqrt (2 * a * ((E - J) / 2))) := by
        have h1 : nuTildeDens a (sliceMap J E) =
            nuTildeG a ((E + J) / 2) * nuTildeG a ((E - J) / 2) := rfl
        rw [h1]
        nlinarith [hG, hρ]
      have hH := hpt J E hJE hET hmem
      rw [hF, Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc |nuTildeHn a (spinEvalT Φ) N μ (sliceMap J E)| * nuTildeDens a (sliceMap J E)
          ≤ |nuTildeHn a (spinEvalT Φ) N μ (sliceMap J E)| * (64 * π ^ 4 * E *
              Real.exp (2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
                2 * π * Real.sqrt (2 * a * ((E - J) / 2)))) :=
            mul_le_mul_of_nonneg_left hdens (abs_nonneg _)
        _ = 64 * π ^ 4 * E * (|nuTildeHn a (spinEvalT Φ) N μ (sliceMap J E)| *
              Real.exp (2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
                2 * π * Real.sqrt (2 * a * ((E - J) / 2)))) := by ring
        _ ≤ 64 * π ^ 4 * E * Bnd := mul_le_mul_of_nonneg_left hH (by positivity)
        _ ≤ 64 * π ^ 4 * T * Bnd := by gcongr
    · rw [hF, Set.indicator_of_notMem hmem, zero_mul]
      exact zero_le
  have hc0 : 0 ≤ 64 * π ^ 4 * T * Bnd := mul_nonneg (mul_nonneg (by positivity) hT0.le) hBnd
  have key := lintegral_nuTildeV_le_of_slice (a := a) (T := T) (c := 64 * π ^ 4 * T * Bnd)
    hc0 hT0 hFm hslice
  have hLHS : ∫⁻ p in S, ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N μ p| ∂(nuTildeV a) =
      ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, F p ∂(nuTildeV a) := by
    rw [hF, setLIntegral_indicator hSm, Set.inter_eq_left.2 hST]
  rw [hLHS]
  exact key

/-! ### Section 4: the window and the region -/

lemma measurableSet_l6RegIII (K1 ρ a T : ℝ) : MeasurableSet (l6RegIII K1 ρ a T) := by
  have hn : Measurable (fun p : ℝ × ℝ => (((round (p.1 - p.2)).natAbs : ℕ) : ℝ)) :=
    measurable_natAbs_round_sub
  have hsq : Measurable (fun p : ℝ × ℝ => Real.sqrt (min p.1 p.2 / (2 * a))) := by fun_prop
  have hEq : l6RegIII K1 ρ a T =
      {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 < T} ∩
      {p : ℝ × ℝ | 2 ≤ p.1 + p.2} ∩ {p : ℝ × ℝ | ρ < Real.sqrt (min p.1 p.2 / (2 * a))} ∩
      {p : ℝ × ℝ | 72 / 1000 < (((round (p.1 - p.2)).natAbs : ℕ) : ℝ) / (2 * a)} := by
    ext p
    simp only [l6RegIII, Set.mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [hEq]
  exact ((((measurableSet_le measurable_const (measurable_fst.add measurable_snd)).inter
    (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)).inter
    (measurableSet_le measurable_const (measurable_fst.add measurable_snd))).inter
    (measurableSet_lt measurable_const hsq)).inter
    (measurableSet_lt measurable_const (hn.div_const _))

/-- For large `a`, the Airy-window width is small against `a^{2/3}`:
`K₁ (log a)^{2/3} + C_T ≤ θ a^{2/3}`, written with the cube roots `a^{1/3}`, `(log a)^{1/3}`. -/
lemma l6_window_small {K1 CT θ : ℝ} (hK1 : 0 ≤ K1) (hθ : 0 < θ) :
    ∃ a1 : ℝ, 1 ≤ a1 ∧ ∀ a : ℝ, a1 ≤ a →
      K1 * ((Real.log a) ^ ((1 : ℝ) / 3)) ^ 2 + CT ≤ θ * (a ^ ((1 : ℝ) / 3)) ^ 2 := by
  set u : ℝ := min 1 (θ / (2 * K1 + 2)) with hudef
  have hu0 : 0 < u := lt_min one_pos (by positivity)
  have hu1 : u ≤ 1 := min_le_left _ _
  have huθ : u ≤ θ / (2 * K1 + 2) := min_le_right _ _
  set X : ℝ := max 1 (2 * CT / θ) with hXdef
  have hX1 : 1 ≤ X := le_max_left _ _
  have hXc : 2 * CT / θ ≤ X := le_max_right _ _
  set a1 : ℝ := max (max 4 ((2 / u ^ 3) ^ 2)) (X ^ 3) with ha1def
  have ha1X : X ^ 3 ≤ a1 := le_max_right _ _
  have ha14 : 4 ≤ a1 := (le_max_left _ _).trans (le_max_left _ _)
  have ha1s : (2 / u ^ 3) ^ 2 ≤ a1 := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨a1, by linarith, fun a ha => ?_⟩
  have ha0 : 0 < a := by linarith
  have ha1' : 1 ≤ a := by linarith
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha1'
  set t : ℝ := a ^ ((1 : ℝ) / 3) with htdef
  set s : ℝ := (Real.log a) ^ ((1 : ℝ) / 3) with hsdef
  have ht3 : t ^ 3 = a := l6_cube_root ha0.le
  have hs3 : s ^ 3 = Real.log a := l6_cube_root hlog0
  have ht0 : 0 ≤ t := Real.rpow_nonneg ha0.le _
  have hs0 : 0 ≤ s := Real.rpow_nonneg hlog0 _
  -- `log a ≤ u³ a`
  have hsa : (2 / u ^ 3) ≤ √a := by
    apply Real.le_sqrt_of_sq_le
    exact ha1s.trans ha
  have hsq : √a * √a = a := Real.mul_self_sqrt ha0.le
  have hlogle : Real.log a ≤ u ^ 3 * a := by
    have h1 : Real.log a = 2 * Real.log (√a) := by rw [Real.log_sqrt ha0.le]; ring
    have h2 : Real.log (√a) ≤ √a - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ha0)
    have h3 : 2 ≤ u ^ 3 * √a := by
      have := mul_le_mul_of_nonneg_left hsa (by positivity : 0 ≤ u ^ 3)
      rwa [mul_div_cancel₀ _ (by positivity : u ^ 3 ≠ 0)] at this
    calc Real.log a ≤ 2 * √a := by linarith
      _ ≤ (u ^ 3 * √a) * √a := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
      _ = u ^ 3 * (√a * √a) := by ring
      _ = u ^ 3 * a := by rw [hsq]
  have hsut : s ≤ u * t := by
    by_contra h
    push Not at h
    have : (u * t) ^ 3 < s ^ 3 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [mul_pow, ht3, hs3] at this
    linarith
  have htX : X ≤ t := by
    by_contra h
    push Not at h
    have : t ^ 3 < X ^ 3 := pow_lt_pow_left₀ h ht0 (by norm_num)
    linarith
  have ht1 : 1 ≤ t := hX1.trans htX
  have hCt : CT ≤ θ / 2 * t ^ 2 := by
    have h1 : 2 * CT / θ ≤ t ^ 2 := by nlinarith
    rw [div_le_iff₀ hθ] at h1
    linarith
  have hKs : K1 * s ^ 2 ≤ θ / 2 * t ^ 2 := by
    have h1 : s ^ 2 ≤ (u * t) ^ 2 := pow_le_pow_left₀ hs0 hsut 2
    have h2 : (u * t) ^ 2 ≤ u * t ^ 2 := by nlinarith [sq_nonneg t]
    have h3 : u ≤ θ / (2 * K1 + 2) := huθ
    have h4 : K1 * (u * t ^ 2) ≤ θ / 2 * t ^ 2 := by
      have h5 : K1 * u ≤ θ / 2 := by
        have : K1 * u ≤ K1 * (θ / (2 * K1 + 2)) := mul_le_mul_of_nonneg_left h3 hK1
        refine this.trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith [sq_nonneg t]
    calc K1 * s ^ 2 ≤ K1 * (u * t ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hK1
      _ ≤ _ := h4
  linarith

/-! ### Section 5: range (iii) -/

/-- **Range (iii) of Lemma L.6 (proved from `plainTip_fixed`).**  For every `ρ > 0` and `K₁ > 0`,
the absolute mass of `H_n = nuTildeHn a Φ (6K) (3K)` against `dν̃_V` on `l6RegIII K1 ρ a T`
(`Δ = j/(2a) > 0.072`, `b' > ρ`, `l6Low ≤ t < T`) is `O(a^{-20}) M[Φ]`, for `T` in the window
`|T - κ_* a| ≤ C_T a^{1/3}`.  Plain slope (`M ≡ 1`, `E = S = 0`, `K = 0`) of `K.4a`(2) with `eq:L29c`. -/
theorem l6_rangeIII (E : SpinZEnclosures) {CT K1 ρ : ℝ} (hρ : 0 < ρ) (hK1 : 0 < K1) :
    L6RangeIII CT K1 ρ := by
  set CT' : ℝ := max CT 0 with hCT'def
  have hCT0 : 0 ≤ CT' := le_max_right _ _
  obtain ⟨R, c, C, hR, hc, hC, hfix⟩ := plainTip_fixed E hρ
  obtain ⟨a1, ha1, hK⟩ := l6_eventually_K
  obtain ⟨a2, ha2, hwin⟩ := l6_window hCT0
  obtain ⟨a3, ha3, hexp⟩ := l6_exp_pow_le 29 hc
  set θ : ℝ := min (ρ ^ 2) (R * ρ) with hθdef
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hθρ : θ ≤ ρ ^ 2 := min_le_left _ _
  have hθR : θ ≤ R * ρ := min_le_right _ _
  obtain ⟨a4, ha4, hsm⟩ := l6_window_small (K1 := K1) (CT := CT') hK1.le hθ
  refine ⟨max (max a1 a2) (max a3 a4), 3584 * π ^ 4 * C, by positivity, ?_⟩
  intro a ha T hTw Φ hΦ
  have ha1' : a1 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha2' : a2 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have ha3' : a3 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have ha4' : a4 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  have ha100 : (100 : ℝ) ≤ a := le_trans ha1 ha1'
  have ha0 : 0 < a := by linarith
  have ha1le : (1 : ℝ) ≤ a := by linarith
  have hA2 : (2 : ℝ) ≤ a := by linarith
  obtain ⟨hK1N, h9⟩ := hK a ha1'
  have hTw' : |T - kappaStar * a| ≤ CT' * a ^ ((1 : ℝ) / 3) :=
    hTw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha0.le _))
  obtain ⟨hT0, hT2⟩ := hwin a ha2' T hTw'
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha1le
  set t : ℝ := a ^ ((1 : ℝ) / 3) with htdef
  set s : ℝ := (Real.log a) ^ ((1 : ℝ) / 3) with hsdef
  have ht3 : t ^ 3 = a := l6_cube_root ha0.le
  have ht0 : 0 ≤ t := Real.rpow_nonneg ha0.le _
  have hL2 : (Real.log a) ^ ((2 : ℝ) / 3) = s ^ 2 := l6_rpow_two_thirds hlog0
  have hLow : l6Low K1 a = kappaStar * a - K1 * t * s ^ 2 := by
    unfold l6Low
    rw [hL2, ← htdef]
  have hsm' : K1 * s ^ 2 + CT' ≤ θ * t ^ 2 := hsm a ha4'
  have hWθ : (K1 * s ^ 2 + CT') * t ≤ θ * a := by
    calc (K1 * s ^ 2 + CT') * t ≤ θ * t ^ 2 * t := mul_le_mul_of_nonneg_right hsm' ht0
      _ = θ * t ^ 3 := by ring
      _ = θ * a := by rw [ht3]
  have hM0 : 0 ≤ ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have hΦc : Continuous (spinEvalT Φ) := continuous_spinEvalT hΦ
  set M : ℝ := ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) with hMdef
  set Bnd : ℝ := C * ((((6 * nuTildeK a : ℕ) : ℝ)) ^ 2 * (((3 * nuTildeK a : ℕ) : ℝ)) * a ^ 2 *
    Real.log (2 + a) * M) * Real.exp (-(c * a)) with hBnd
  have hBnd0 : 0 ≤ Bnd := by
    have : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
    rw [hBnd]; positivity
  have hNμ : (((6 * nuTildeK a : ℕ) : ℝ) + ((3 * nuTildeK a : ℕ) : ℝ)) ≤ a := by
    push_cast; linarith
  have hS2 : l6RegIII K1 ρ a T ⊆ {p : ℝ × ℝ | 2 ≤ p.1 + p.2} := fun p hp => hp.2.2.1
  have hST : l6RegIII K1 ρ a T ⊆ {p : ℝ × ℝ | p.1 + p.2 < T} := fun p hp => hp.2.1
  have key := l6_transfer (a := a) (T := T) hA2 hT0 (N := 6 * nuTildeK a) (μ := 3 * nuTildeK a)
    hΦc (measurableSet_l6RegIII K1 ρ a T) hST hS2 hBnd0 (fun J E hJE hET hmem => by
      have hmem0 := hmem
      simp only [l6RegIII, Set.mem_ofPred_eq] at hmem0
      obtain ⟨hlow, _, h2, hρb, hΔ72⟩ := hmem0
      have hsumE : (sliceMap J E).1 + (sliceMap J E).2 = E := by
        simp only [sliceMap]; ring
      have hm0 : 0 ≤ (E - |(J : ℝ)|) / 2 := by linarith
      have hminEq : min (sliceMap J E).1 (sliceMap J E).2 = (E - |(J : ℝ)|) / 2 := by
        simp only [sliceMap]
        rcases abs_cases (J : ℝ) with ⟨habs, hJnn⟩ | ⟨habs, hJneg⟩
        · rw [habs]; exact min_eq_right (by linarith)
        · rw [habs]
          have e : (E - -(J : ℝ)) / 2 = (E + (J : ℝ)) / 2 := by ring
          rw [e]; exact min_eq_left (by linarith)
      have hnat : (round ((sliceMap J E).1 - (sliceMap J E).2)).natAbs = J.natAbs := by
        have h1 : (sliceMap J E).1 - (sliceMap J E).2 = (J : ℝ) := by
          simp only [sliceMap]; ring
        rw [h1, round_intCast]
      have hDj : ((J.natAbs : ℕ) : ℝ) = |(J : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [hminEq] at hρb
      rw [hnat, hDj] at hΔ72
      set x : ℝ := |(J : ℝ)| with hxdef
      have hx0 : 0 ≤ x := abs_nonneg _
      set Δ : ℝ := (J.natAbs : ℝ) / (2 * a) with hΔdef
      have hΔx : Δ = x / (2 * a) := by rw [hΔdef, hDj]
      have hΔ0 : 0 ≤ Δ := by rw [hΔx]; positivity
      have hΔ72' : 72 / 1000 ≤ Δ := by rw [hΔx]; exact hΔ72.le
      set b : ℝ := Real.sqrt ((E - x) / 2 / (2 * a)) with hbdef
      have hb0 : 0 ≤ b := Real.sqrt_nonneg _
      have hb2 : b ^ 2 = (E - x) / 2 / (2 * a) :=
        Real.sq_sqrt (div_nonneg hm0 (by positivity))
      have hElow : kappaStar * a - K1 * t * s ^ 2 ≤ E := by
        rw [hsumE] at hlow; rw [← hLow]; exact hlow
      have hEup : E - kappaStar * a ≤ CT' * t := by
        have := (abs_le.1 hTw').2
        linarith
      have hEabs : |E - kappaStar * a| ≤ (K1 * s ^ 2 + CT') * t := by
        have e1 : (K1 * s ^ 2 + CT') * t = K1 * t * s ^ 2 + CT' * t := by ring
        have f1 : 0 ≤ CT' * t := mul_nonneg hCT0 ht0
        have f2 : 0 ≤ K1 * t * s ^ 2 := mul_nonneg (mul_nonneg hK1.le ht0) (sq_nonneg s)
        rw [abs_le]
        constructor <;> linarith
      have hEθ : |E - kappaStar * a| ≤ θ * a := hEabs.trans hWθ
      have hEθ' := abs_le.1 hEθ
      -- `κ_* - 2Δ > 3ρ²`
      have hρ2 : ρ ^ 2 < b ^ 2 := pow_lt_pow_left₀ hρb hρ.le (by norm_num)
      have hxlt : x < E - 4 * a * ρ ^ 2 := by
        rw [hb2] at hρ2
        have h4 : ρ ^ 2 * (2 * a) < (E - x) / 2 := (lt_div_iff₀ (by positivity)).1 hρ2
        linarith
      have hκΔ : 3 * ρ ^ 2 < kappaStar - 2 * Δ := by
        rw [hΔx]
        have h1 : x / a < kappaStar - 3 * ρ ^ 2 := by
          rw [div_lt_iff₀ ha0]
          have hθa : θ * a ≤ ρ ^ 2 * a := mul_le_mul_of_nonneg_right hθρ ha0.le
          linarith [hEθ'.2]
        have : 2 * (x / (2 * a)) = x / a := by field_simp
        linarith
      have hρsq : 0 < ρ ^ 2 := by positivity
      have hκΔ0 : 0 ≤ kappaStar - 2 * Δ := by linarith
      have hΔκ : Δ < kappaStar / 2 := by linarith
      have hΔ1 : Δ ≤ 1 := by linarith [kappaStar_lt_one]
      set bt : ℝ := btOf kappaStar Δ with hbtdef
      have hbt2 : bt = Real.sqrt ((kappaStar - 2 * Δ) / 4) := by
        rw [hbtdef]; unfold btOf; rw [max_eq_right hκΔ0]
      have hbt2' : bt ^ 2 = (kappaStar - 2 * Δ) / 4 := by
        rw [hbt2]; exact Real.sq_sqrt (by linarith)
      have hbtρ : ρ / 2 ≤ bt := by
        rw [hbt2]
        apply Real.le_sqrt_of_sq_le
        have : (ρ / 2) ^ 2 = ρ ^ 2 / 4 := by ring
        rw [this]; linarith
      have hbt0 : 0 < bt := lt_of_lt_of_le (by positivity) hbtρ
      have hdiff : b ^ 2 - bt ^ 2 = (E - kappaStar * a) / (4 * a) := by
        rw [hb2, hbt2', hΔx]; field_simp; ring
      have hprod : |b - bt| * (b + bt) = |(E - kappaStar * a) / (4 * a)| := by
        rw [← hdiff, ← abs_of_nonneg (add_nonneg hb0 hbt0.le), ← abs_mul]
        congr 1; ring
      have hwin1 : |b - bt| * ρ ≤ θ / 4 := by
        have h1 : |b - bt| * ρ ≤ |b - bt| * (b + bt) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        rw [hprod, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * a)] at h1
        refine h1.trans ?_
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hwin : |b - bt| ≤ R / 4 := by
        have : |b - bt| * ρ ≤ (R / 4) * ρ := by linarith
        exact le_of_mul_le_mul_right this hρ
      have hbR : ‖(b : ℂ) - ((btOf kappaStar ((J.natAbs : ℝ) / (2 * a)) : ℝ) : ℂ)‖ ≤ R / 4 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hwin
      have hfx := hfix (a := a) (N := 6 * nuTildeK a) (μ := 3 * nuTildeK a) (j := J.natAbs)
        (Φ := Φ) ha100 (dvd_mul_right 6 _) (by omega) (by omega) hNμ hΦ
        (by rw [← hΔdef]; exact hΔ72') (by rw [← hΔdef]; exact hΔ1)
        (by rw [← hΔdef]; exact hbtρ) (b' := (b : ℂ)) hbR
      rw [norm_tipRow, ← hΔdef] at hfx
      have hlc : (spinLC Δ (b : ℂ)).re = spinL Δ b := spinLC_ofReal hΔ0 hb0
      rw [hlc, h8F_eq_shift_real ha0 hΦ, Complex.norm_real, Real.norm_eq_abs] at hfx
      have hW := l6_weight_identity (a := a) (m := (E - x) / 2) (D := x) ha0 hm0 hx0
      rw [hΔx, hW] at hfx
      have hnu : nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E) =
          h8Shift a Φ (6 * nuTildeK a) (3 * nuTildeK a) J.natAbs b := by
        rw [nuTildeHn_spinEvalT, hnat, hminEq]
      have hexp_eq : 2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
          2 * π * Real.sqrt (2 * a * ((E - J) / 2)) =
          2 * π * (Real.sqrt (2 * a * ((E - x) / 2 + x)) +
            Real.sqrt (2 * a * ((E - x) / 2))) := by
        rcases abs_cases (J : ℝ) with ⟨habs, hJnn⟩ | ⟨habs, hJneg⟩
        · rw [hxdef, habs]
          have e1 : (E - (J : ℝ)) / 2 + (J : ℝ) = (E + (J : ℝ)) / 2 := by ring
          rw [e1]; ring
        · rw [hxdef, habs]
          have e1 : (E - -(J : ℝ)) / 2 + -(J : ℝ) = (E - (J : ℝ)) / 2 := by ring
          have e2 : (E - -(J : ℝ)) / 2 = (E + (J : ℝ)) / 2 := by ring
          rw [e1, e2]; ring
      rw [hexp_eq, hnu]
      exact hfx)
  -- the arithmetic
  have hceil : (⌈T⌉₊ : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one hT0.le).le
  have hP : 2 * (⌈T⌉₊ : ℝ) + 1 ≤ 7 * a := by linarith
  have hTT : T * T ≤ 4 * a ^ 2 := by nlinarith
  have hpre := prefactor_le_a_pow (N := 6 * nuTildeK a) (μ := 3 * nuTildeK a) ha100 hNμ
  have hq : a ^ 9 * Real.exp (-(c * a)) ≤ (a ^ 20)⁻¹ := by
    have h1 : a ^ 9 * Real.exp (-(c * a)) =
        (a ^ 29 * Real.exp (-c * a)) * (a ^ 20)⁻¹ := by
      rw [show (29 : ℕ) = 9 + 20 from rfl, pow_add, neg_mul]
      field_simp
    rw [h1]
    exact mul_le_of_le_one_left (by positivity) (hexp a ha3')
  have hE0 := (Real.exp_pos (-(c * a))).le
  have hBle : Bnd ≤ C * (2 * a ^ 6 * M) * Real.exp (-(c * a)) := by
    rw [hBnd]
    have := mul_le_mul_of_nonneg_right hpre hM0
    gcongr
  have hnum : 64 * π ^ 4 * T * Bnd * T * (2 * (⌈T⌉₊ : ℝ) + 1) ≤
      3584 * π ^ 4 * C * (a ^ 20)⁻¹ * M := by
    have hX : 0 ≤ Real.exp (-(c * a)) := hE0
    calc 64 * π ^ 4 * T * Bnd * T * (2 * (⌈T⌉₊ : ℝ) + 1)
        = (64 * π ^ 4 * Bnd) * (T * T) * (2 * (⌈T⌉₊ : ℝ) + 1) := by ring
      _ ≤ (64 * π ^ 4 * (C * (2 * a ^ 6 * M) * Real.exp (-(c * a)))) * (4 * a ^ 2) * (7 * a) := by
          gcongr
      _ = 3584 * π ^ 4 * C * M * (a ^ 9 * Real.exp (-(c * a))) := by ring
      _ ≤ 3584 * π ^ 4 * C * M * (a ^ 20)⁻¹ :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 3584 * π ^ 4 * C * (a ^ 20)⁻¹ * M := by ring
  exact key.trans (ENNReal.ofReal_le_ofReal hnum)

/-- **Range (iii) and range (iv) at one threshold**: the `ρ` of `l6_rangeIV_exists` serves range
(iii) for every window and every `K₁ > 0`, so `L6OutsideMissing` can be assembled with one `ρ`. -/
theorem l6_rangeIII_iv (E : SpinZEnclosures) :
    ∃ ρ : ℝ, 0 < ρ ∧ L6RangeIV ρ ∧ ∀ CT K1 : ℝ, 0 < K1 → L6RangeIII CT K1 ρ := by
  obtain ⟨ρ, hρ, h4⟩ := l6_rangeIV_exists
  exact ⟨ρ, hρ, h4, fun CT K1 hK1 => l6_rangeIII E hρ hK1⟩

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_average_scaled_plain_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_average_scaled_plain_all

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.plainTip_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms plainTip_fixed

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l6_transfer

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6_rangeIII' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l6_rangeIII

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6_rangeIII_iv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l6_rangeIII_iv

end FormalResearch.ModularBootstrap.Spin.SpinZ
