module

public import FormalResearch.ModularBootstrap.Spin.SpinZFStarPos
public import FormalResearch.ModularBootstrap.Spin.SpinZBCoth
public import FormalResearch.ModularBootstrap.Spin.SpinZSlitPJ
public import FormalResearch.ModularBootstrap.Spin.SpinZEqK13
public import FormalResearch.ModularBootstrap.Spin.SpinZEqK14
public import FormalResearch.ModularBootstrap.Spin.SpinZMultiplierFamily

/-!
# SPIN-Z: global `P_4` symbol, `Re e_a > 0`, corner bounds, and `W_4 = O(1 + R)` (`spinnotes:K1`(1)–(2))

Paper II, `CFT/modular_bootstrap/paper/spinning_integer_exact_slope.tex`, Lemma K.1
(`spinnotes:K1`) parts (1)–(2) (and `K.1`(4) inversion instantiation), in the form of the
corner bounds `eq:K11`:

1. **Global `bCothHat` on the reference chart (removable value of `b coth(πb)` at `b = 0`):**
   `bCothHat ζ := if ζ.im ≤ 0 then bCoth (fB ζ) else conj (bCoth (fB (conj ζ)))`.
   Holomorphy on `{Re ζ > 0}` and the pullback identity `bCothHat (zetaB (aOfBt xiStar) b) = bCoth b`
   are proved by applying `exists_descent` to the bounded even real-symmetric function
   `outerB0 (zetaB (aOfBt xiStar) b) * bCoth b` on `slitStrip xiStar`, then dividing by
   `outerB0 ζ ≠ 0`.  Boundary values match `slitX 1 v * cothC (slitX 1 v)` on `ζ = -i v` and
   `(edgeU0 s + i/2) * cothC (edgeU0 s + i/2)` on `ζ = -i / s`, with limit `0` at `∞`.

2. **Global `P_4` symbol `p4DataHat`, `eaHat`, and `Re e_a > 0` (`spinnotes:K1`(1)):**
   `eaHat ζ := eaOf ζ (FStarHat ζ)` is holomorphic on `{Re ζ > 0}`, continuous and bounded on
   `{Re ζ ≥ 0}`, vanishes at `±i`, has positive real limit `(1/100)(1 - exp(-4 π ξ_*))^2 + 1/50`
   at `∞`, and matches `eaOf (-i v) (slitFStar v)` and `eaOf (-i / s) (edgeFStar s)` on the
   imaginary axis.  Under `k1_pos` (parts 1 and 3), `rhp_poisson_re` gives `0 < (eaHat ζ).re` and
   `‖(p4DataHat ζ).w‖ < 1` throughout `{Re ζ > 0}`.

3. **Generic Poisson-mass corner lower bound and corner bounds near `ζ = -i` (`§7`, "Corner bounds"):**
   * `rhp_poisson_corner_lower`: any bounded holomorphic `Ghat` on `{Re ζ > 0}` (continuous on
     `{Re ζ ≥ 0}`) with `Re Ghat(-i t) ≥ 0` and `Re Ghat(-i t) ≥ c / (1 + |log |t - 1||)^p` on
     `[1/2, 3/2] \ {1}` obeys `Re Ghat ζ ≥ (c / (4 π 2^p)) / (1 + |log ‖ζ + i‖|)^p` on
     `0 < ζ.re`, `‖ζ + i‖ ≤ 1/4`.
   * Applied with `p = 1` to `FStarHat` and `p = 2` to `eaHat`, together with the corner upper bound
     `‖1 - exp(-FStarHat ζ)‖ ≤ C / (1 + |log ‖ζ + i‖|)` (from the eventual identity inside
     `FStarHatQ_continuousWithinAt_neg_I`) and `‖bCothHat ζ‖ ≤ C (1 + |log ‖ζ + i‖|)`.

4. **Global, end-cap, and strip-edge growth of `W_4` (`spinnotes:K1`(2), `eq:K12`):**
   * `p4DataHat_W_le_global`: `(p4DataHat ζ).W ≤ C (1 + max 0 (-log ‖ζ^2 + 1‖))` on
     `{Re ζ ≥ 0} \ {±i}`.
   * `p4DataHat_W_zetaB_le`: universal constant `C > 0` (independent of `b_t > 0`) such that
     `(p4DataHat (zetaB (aOfBt bt) b)).W ≤ C (1 + |b.re|)` for all `b ∈ slitStrip bt`.
   * `p4Edge_W_le_edgeU0` / `p4Edge_W_le_edgeU`: `(p4Edge s).W ≤ C (1 + edgeU0 s)` and
     `≤ C (1 + edgeU A s)` for all `A ≥ 0`, `s ∈ (0, 1)`.
   * `norm_h4Hat_zetaB_le`: linear cap growth `‖(p4DataHat (zetaB (aOfBt bt) b)).h‖ ≤ C (1 + |b.re|)`.

5. **Multiplied slice `p4MultSlice` (`spinnotes:K1`(2), `eq:K14`, upper Poisson–Jensen, and `K.1`(4)):**
   Holomorphy on `slitStrip bt`, evenness, real-symmetry, exponential-linear growth
   `‖F‖ ≤ C N^2 μ a^2 M[Φ] exp(a Δ C_W (1 + |Re b|))`, boundary limits on slit and edge, upper
   Poisson–Jensen via `slitStrip_damped_poissonJensen`, plus `eq:K14` (`p4Edge_eqK14_paper`) and
   exact interior inversion (`p4MultSlice_inversion`).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen

/-! ### Section 1: Descent of `bCoth` to the reference chart (`bCothHat`) -/

/-- The descended patched function `b coth(π b)` on the closed right half-plane `{Re ζ ≥ 0} \ {±i}`,
built on the fourth quadrant via `fB` and extended by Schwarz reflection (`spinnotes:K1`, `eq:K8`). -/
noncomputable def bCothHat (ζ : ℂ) : ℂ :=
  if ζ.im ≤ 0 then bCoth (fB ζ) else starRingEnd ℂ (bCoth (fB (starRingEnd ℂ ζ)))

lemma fB_continuousOn_closedFourthQuad :
    ContinuousOn fB (closedFourthQuad \ {-Complex.I}) := by
  intro ζ hζ
  have hmem : ζ ∈ closedFourthQuad := hζ.1
  have hne : ζ ≠ -Complex.I := hζ.2
  have hE_cont : ContinuousAt fE ζ := by
    unfold fE
    exact (continuousAt_const.add (fN_continuousAt hmem)).div (fD_continuousAt hmem)
      (fD_ne_zero hmem hne)
  have hlog_cont : ContinuousAt Complex.log (fE ζ) :=
    (differentiableAt_id.clog (fE_mem_slitPlane hmem hne)).continuousAt
  have hfB_cont : ContinuousAt fB ζ := (hlog_cont.comp hE_cont).div_const (π : ℂ)
  exact hfB_cont.continuousWithinAt

lemma abs_fB_im_lt_one {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (hne : ζ ≠ -Complex.I) :
    |(fB ζ).im| < 1 := by
  have hslit : fE ζ ∈ Complex.slitPlane := fE_mem_slitPlane hζ hne
  have harg_ne : (fE ζ).arg ≠ π := by
    intro hpi
    have hre : (fE ζ).re < 0 ∧ (fE ζ).im = 0 := Complex.arg_eq_pi_iff.mp hpi
    rcases Complex.mem_slitPlane_iff.mp hslit with hpos | him
    · linarith
    · exact him hre.2
  have harg_lt : (fE ζ).arg < π := lt_of_le_of_ne (Complex.arg_le_pi _) harg_ne
  have harg_gt : -π < (fE ζ).arg := Complex.neg_pi_lt_arg _
  have habs : |(fE ζ).arg| < π := abs_lt.mpr ⟨harg_gt, harg_lt⟩
  have him_eq : (fB ζ).im = (fE ζ).arg / π := by
    unfold fB
    rw [Complex.div_ofReal_im, Complex.log_im]
  rw [him_eq, abs_div, abs_of_pos Real.pi_pos, div_lt_one Real.pi_pos]
  exact habs

lemma fB_ofReal_bCoth_im {x : ℝ} (hx : 0 ≤ x) : (bCoth (fB (x : ℂ))).im = 0 := by
  have h1px : 0 < 1 + x ^ 2 := by positivity
  have hD : fD (x : ℂ) = ((√(1 + x ^ 2) : ℝ) : ℂ) := by
    unfold fD
    rw [show (1 : ℂ) + (x : ℂ) ^ 2 = ((1 + x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      sqrtLower_ofReal_nonneg h1px.le]
  rcases le_total x 1 with hx1 | hx1
  · have h1mx : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hN : fN (x : ℂ) = ((√(1 - x ^ 2) : ℝ) : ℂ) := by
      unfold fN
      rw [show (1 : ℂ) - (x : ℂ) ^ 2 = ((1 - x ^ 2 : ℝ) : ℂ) by push_cast; ring,
        sqrtUpper_ofReal_nonneg h1mx]
    have hE_pos : 0 < (√2 + √(1 - x ^ 2)) / √(1 + x ^ 2) :=
      div_pos (by linarith [Real.sqrt_pos.mpr zero_lt_two, Real.sqrt_nonneg (1 - x ^ 2)])
        (Real.sqrt_pos.mpr h1px)
    have hE : fE (x : ℂ) = (((√2 + √(1 - x ^ 2)) / √(1 + x ^ 2) : ℝ) : ℂ) := by
      unfold fE; rw [hN, hD]; push_cast; ring
    have hfB : fB (x : ℂ) = ((Real.log ((√2 + √(1 - x ^ 2)) / √(1 + x ^ 2)) / π : ℝ) : ℂ) := by
      unfold fB
      rw [hE, ← Complex.ofReal_log hE_pos.le]
      push_cast; ring
    rw [hfB]
    exact bCoth_im_ofReal _
  · have h1mx : 1 - x ^ 2 ≤ 0 := by nlinarith
    have hxm1 : 0 ≤ x ^ 2 - 1 := by nlinarith
    have hN : fN (x : ℂ) = Complex.I * ((√(x ^ 2 - 1) : ℝ) : ℂ) := by
      unfold fN
      rw [show (1 : ℂ) - (x : ℂ) ^ 2 = ((1 - x ^ 2 : ℝ) : ℂ) by push_cast; ring,
        sqrtUpper_ofReal_nonpos h1mx, show -(1 - x ^ 2) = x ^ 2 - 1 by ring]
    have hnormE_sq : ‖fE (x : ℂ)‖ ^ 2 = 1 := by
      unfold fE
      rw [hN, hD, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (((√2 : ℝ) : ℂ) + Complex.I * ((√(x ^ 2 - 1) : ℝ) : ℂ)).re = √2 := by simp
      have him : (((√2 : ℝ) : ℂ) + Complex.I * ((√(x ^ 2 - 1) : ℝ) : ℂ)).im = √(x ^ 2 - 1) := by simp
      rw [hre, him, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt h1px.le, ← pow_two, ← pow_two, Real.sq_sqrt zero_le_two, Real.sq_sqrt hxm1]
      field_simp [h1px.ne']
      ring
    have hnormE : ‖fE (x : ℂ)‖ = 1 := by nlinarith [norm_nonneg (fE (x : ℂ))]
    have hfB_re : (fB (x : ℂ)).re = 0 := by
      unfold fB
      rw [Complex.div_ofReal_re, Complex.log_re, hnormE, Real.log_one, zero_div]
    have hconj_fB : starRingEnd ℂ (fB (x : ℂ)) = -(fB (x : ℂ)) := by
      apply Complex.ext
      · simp [hfB_re]
      · simp
    have hconj_bCoth : starRingEnd ℂ (bCoth (fB (x : ℂ))) = bCoth (fB (x : ℂ)) := by
      rw [← bCoth_conj, hconj_fB, bCoth_neg]
    exact Complex.conj_eq_iff_im.mp hconj_bCoth

lemma bCothHat_conj {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    bCothHat (starRingEnd ℂ ζ) = starRingEnd ℂ (bCothHat ζ) := by
  by_cases him : ζ.im < 0
  · have hc_im : ¬ (starRingEnd ℂ ζ).im ≤ 0 := by simp; linarith
    simp only [bCothHat, him.le, ↓reduceIte, hc_im, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  · push Not at him
    rcases eq_or_lt_of_le him with h0 | hpos
    · have hζ_eq : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simpa using h0.symm)
      rw [hζ_eq, Complex.conj_ofReal]
      simp only [bCothHat, Complex.ofReal_im, le_refl, ↓reduceIte]
      exact (Complex.conj_eq_iff_im.mpr (fB_ofReal_bCoth_im hζ)).symm
    · have hc_im : (starRingEnd ℂ ζ).im ≤ 0 := by simp; linarith
      simp only [bCothHat, hc_im, ↓reduceIte, not_le.mpr hpos, starRingEnd_self_apply]

lemma bCothHat_continuousOn :
    ContinuousOn bCothHat ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
  have hQ_cont : ContinuousOn (fun ζ => bCoth (fB ζ)) (closedFourthQuad \ {-Complex.I}) := by
    intro ζ hζ
    have h1 := fB_continuousOn_closedFourthQuad ζ hζ
    have h2 : ContinuousAt bCoth (fB ζ) :=
      (bCoth_differentiableOn.differentiableAt
        ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
          (abs_fB_im_lt_one hζ.1 hζ.2))).continuousAt
    exact h2.comp_continuousWithinAt h1
  set U : Set ℂ := {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I} with hU_def
  set S₁ : Set ℂ := U ∩ {ζ : ℂ | ζ.im ≤ 0} with hS₁_def
  set S₂ : Set ℂ := U ∩ {ζ : ℂ | 0 ≤ ζ.im} with hS₂_def
  have hU_eq : U = S₁ ∪ S₂ := by
    ext ζ
    simp only [S₁, S₂, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h; rcases le_total ζ.im 0 with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hsub1 : S₁ ⊆ closedFourthQuad \ {-Complex.I} := by
    intro ζ hζ
    exact ⟨⟨hζ.1.1, hζ.2⟩, fun h => hζ.1.2 (Or.inl h)⟩
  have hc1 : ContinuousOn bCothHat S₁ :=
    (hQ_cont.mono hsub1).congr fun ζ hζ => by simp [bCothHat, show ζ.im ≤ 0 from hζ.2]
  have hc2 : ContinuousOn bCothHat S₂ := by
    have hmaps : MapsTo (starRingEnd ℂ) S₂ (closedFourthQuad \ {-Complex.I}) := by
      intro ζ hζ
      have hre : 0 ≤ ζ.re := hζ.1.1
      have him : 0 ≤ ζ.im := hζ.2
      refine ⟨⟨by simpa using hre, by simp; linarith⟩, fun h => hζ.1.2 (Or.inr ?_)⟩
      have := congrArg (starRingEnd ℂ) h
      simpa using this
    have hcomp : ContinuousOn (fun ζ => starRingEnd ℂ (bCoth (fB (starRingEnd ℂ ζ)))) S₂ :=
      Complex.continuous_conj.comp_continuousOn
        (hQ_cont.comp Complex.continuous_conj.continuousOn hmaps)
    refine hcomp.congr fun ζ hζ => ?_
    have him : 0 ≤ ζ.im := hζ.2
    rcases eq_or_lt_of_le him with h0 | hpos
    · have hζ_eq : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simpa using h0.symm)
      simp only [bCothHat, h0.symm, le_refl, ↓reduceIte]
      rw [hζ_eq, Complex.conj_ofReal]
      exact (Complex.conj_eq_iff_im.mpr (fB_ofReal_bCoth_im hζ.1.1)).symm
    · simp [bCothHat, not_le.mpr hpos]
  intro ζ hζ
  -- Directly via `ContinuousWithinAt` on each half
  rcases lt_trichotomy ζ.im 0 with hlt | heq | hgt
  · have hopen : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have hnhds : {z : ℂ | z.im < 0} ∈ 𝓝 ζ := hopen.mem_nhds hlt
    have h1 := hc1 ζ ⟨hζ, hlt.le⟩
    refine h1.mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z hz1 hz2
    exact ⟨hz2, hz1.le⟩
  · have h1 := hc1 ζ ⟨hζ, heq.le⟩
    have h2 := hc2 ζ ⟨hζ, heq.ge⟩
    rw [hU_eq]
    exact h1.union h2
  · have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hnhds : {z : ℂ | 0 < z.im} ∈ 𝓝 ζ := hopen.mem_nhds hgt
    have h2 := hc2 ζ ⟨hζ, hgt.le⟩
    refine h2.mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z hz1 hz2
    exact ⟨hz2, hz1.le⟩

lemma fB_eq_psiB_one {ζ : ℂ} (hζ : ζ ∈ fourthQuadrant) : fB ζ = psiB 1 ζ := by
  have hζ2 : (ζ ^ 2).im < 0 := by rw [sq_im]; nlinarith [hζ.1, hζ.2]
  have hN_eq : fN ζ = psiN 1 ζ := by
    unfold fN psiN
    exact sqrtUpper_eq_csqrt (by simp; linarith)
  have hD_eq : fD ζ = psiD ζ := by
    unfold fD psiD
    exact sqrtLower_eq_csqrt (by simp; linarith)
  unfold fB fE psiB psiK
  rw [hN_eq, hD_eq]
  norm_num

/-- **Holomorphy of `bCothHat` on `{Re ζ > 0}` and pullback identity on `Omega_{xi_*}`**
(`spinnotes:K1`, `eq:K8`, removable value of `b coth(πb)` at `b = 0`):
constructed by applying `exists_descent` to the bounded even real-symmetric function
`outerB0 (zetaB (aOfBt xiStar) b) * bCoth b`, then dividing by `outerB0 ζ ≠ 0`. -/
theorem bCothHat_differentiableOn_and_zetaB :
    DifferentiableOn ℂ bCothHat {ζ : ℂ | 0 < ζ.re} ∧
      ∀ {b : ℂ}, b ∈ slitStrip xiStar → bCothHat (zetaB (aOfBt xiStar) b) = bCoth b := by
  set A := aOfBt xiStar with hA_def
  let G : ℂ → ℂ := fun b => outerB0 (zetaB A b) * bCoth b
  have hG_diff : DifferentiableOn ℂ G (slitStrip xiStar) := by
    intro b hb
    have hdz : DifferentiableAt ℂ (zetaB A) b := zetaB_differentiableAt_slit xiStar_pos hb
    have hre : 0 < (zetaB A b).re := zetaB_re_pos xiStar_pos hb
    have hden : (zetaB A b + 1) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (add_one_ne_zero_of_re_nonneg hre.le)
    have hB0 : DifferentiableAt ℂ outerB0 (zetaB A b) := by
      unfold outerB0
      exact ((differentiableAt_id.pow 2).add (differentiableAt_const _)).div
        ((differentiableAt_id.add (differentiableAt_const _)).pow 2) hden
    have hbC : DifferentiableAt ℂ bCoth b :=
      bCoth_differentiableOn.differentiableAt
        ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
          (by show |b.im| < 1; linarith [hb.1]))
    exact ((hB0.comp b hdz).mul hbC).differentiableWithinAt
  have hG_even : ∀ b ∈ slitStrip xiStar, G (-b) = G b := by
    intro b _
    simp only [G, zetaB_neg, bCoth_neg]
  have hG_symm : ∀ b ∈ slitStrip xiStar, G (starRingEnd ℂ b) = starRingEnd ℂ (G b) := by
    intro b hb
    simp only [G]
    rw [zetaB_conj (sub_sinh_sq_mem_slitPlane xiStar_pos hb), outerB0_conj, bCoth_conj, map_mul]
  obtain ⟨Cb, hCb_pos, hCb⟩ := bCoth_linear_bound
  have hG_bdd : ∃ C : ℝ, ∀ b ∈ slitStrip xiStar, ‖G b‖ ≤ C := by
    refine ⟨max (2 * Cb) (16 * (1 + A) * Cb), fun b hb => ?_⟩
    have him : |b.im| ≤ 1 / 2 := hb.1.le
    have hbc : ‖bCoth b‖ ≤ Cb * (1 + |b.re|) := hCb b him
    by_cases hre : |b.re| ≤ 1
    · refine le_trans ?_ (le_max_left _ _)
      simp only [G, norm_mul]
      have hB1 : ‖outerB0 (zetaB A b)‖ ≤ 1 :=
        norm_outerB0_le_one (zetaB_re_pos xiStar_pos hb).le
      calc ‖outerB0 (zetaB A b)‖ * ‖bCoth b‖
          ≤ 1 * (Cb * (1 + |b.re|)) :=
            mul_le_mul hB1 hbc (norm_nonneg _) zero_le_one
        _ ≤ 1 * (Cb * (1 + 1)) := by nlinarith
        _ = 2 * Cb := by ring
    · push Not at hre
      refine le_trans ?_ (le_max_right _ _)
      simp only [G, norm_mul]
      have hB := norm_outerB0_zetaB_le xiStar_pos hb hre.le
      have hexp : (1 + |b.re|) * Real.exp (-2 * π * |b.re|) ≤ 1 := by
        have h1 : 1 + |b.re| ≤ Real.exp |b.re| := by linarith [Real.add_one_le_exp |b.re|]
        have h2 : Real.exp |b.re| ≤ Real.exp (2 * π * |b.re|) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, abs_nonneg b.re])
        have h3 : 1 + |b.re| ≤ Real.exp (2 * π * |b.re|) := h1.trans h2
        have h4 : Real.exp (-2 * π * |b.re|) = (Real.exp (2 * π * |b.re|))⁻¹ := by
          rw [show -2 * π * |b.re| = -(2 * π * |b.re|) by ring, Real.exp_neg]
        rw [h4]
        exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
      have hA_nn : 0 ≤ 1 + A := by rw [hA_def]; linarith [aOfBt_pos xiStar_pos]
      calc ‖outerB0 (zetaB A b)‖ * ‖bCoth b‖
          ≤ (16 * (1 + A) * Real.exp (-2 * π * |b.re|)) * (Cb * (1 + |b.re|)) :=
            mul_le_mul hB hbc (norm_nonneg _) (by positivity)
        _ = 16 * (1 + A) * Cb * ((1 + |b.re|) * Real.exp (-2 * π * |b.re|)) := by ring
        _ ≤ 16 * (1 + A) * Cb * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 16 * (1 + A) * Cb := mul_one _
  obtain ⟨C, hC⟩ := hG_bdd
  obtain ⟨Ghat, hGhat_diff, _, hGhat_conj, hGhat_rel⟩ :=
    exists_descent xiStar_pos hG_diff hC hG_even hG_symm
  let H : ℂ → ℂ := fun ζ => Ghat ζ / outerB0 ζ
  have hH_diff : DifferentiableOn ℂ H {ζ : ℂ | 0 < ζ.re} := by
    intro ζ hζ
    have hB0 : DifferentiableAt ℂ outerB0 ζ := by
      unfold outerB0
      exact ((differentiableAt_id.pow 2).add (differentiableAt_const _)).div
        ((differentiableAt_id.add (differentiableAt_const _)).pow 2)
        (pow_ne_zero 2 (add_one_ne_zero_of_re_nonneg hζ.le))
    exact ((hGhat_diff ζ hζ).div hB0.differentiableWithinAt (outerB0_ne_zero_of_re_pos hζ))
  have hH_conj : ∀ ζ : ℂ, 0 < ζ.re → H (starRingEnd ℂ ζ) = starRingEnd ℂ (H ζ) := by
    intro ζ hζ
    simp only [H, hGhat_conj ζ hζ, outerB0_conj, map_div₀]
  have hH_rel : ∀ b ∈ slitStrip xiStar, H (zetaB A b) = bCoth b := by
    intro b hb
    dsimp only [H]
    rw [hA_def, hGhat_rel b hb]
    dsimp only [G]
    rw [← hA_def]
    exact mul_div_cancel_left₀ _ (outerB0_ne_zero_of_re_pos (zetaB_re_pos xiStar_pos hb))
  have hEq_Q : ∀ ζ ∈ fourthQuadrant, bCothHat ζ = H ζ := by
    intro ζ hζ
    have hA1 : A = 1 := aOfBt_xiStar
    have hb_q : fB ζ ∈ quarterStrip := by
      rw [fB_eq_psiB_one hζ]; exact psiB_mem_quarterStrip zero_lt_one hζ
    have hζ_eq : zetaB A (fB ζ) = ζ := by
      rw [hA1, fB_eq_psiB_one hζ]; exact zetaB_psiB zero_lt_one hζ
    have h1 := hH_rel (fB ζ) (slitStrip_of_quarter hb_q)
    rw [hζ_eq] at h1
    simp only [bCothHat, hζ.2.le, ↓reduceIte, h1]
  have hEq_all : ∀ ζ : ℂ, 0 < ζ.re → bCothHat ζ = H ζ := by
    intro ζ hζ
    rcases lt_trichotomy ζ.im 0 with hlt | heq | hgt
    · exact hEq_Q ζ ⟨hζ, hlt⟩
    · -- Approach `ζ` from `fourthQuadrant` along `ζ - i ε` (`ε → 0+`)
      let path : ℝ → ℂ := fun ε => ζ - (ε : ℂ) * Complex.I
      have hpath0 : Tendsto path (𝓝[>] 0) (𝓝 ζ) := by
        have hc : Continuous path := by fun_prop
        simpa [path] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hpathQ : ∀ᶠ ε : ℝ in 𝓝[>] 0, path ε ∈ fourthQuadrant := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε_pos : 0 < ε := hε
        refine ⟨?_, ?_⟩
        · simp [path, hζ]
        · simp [path, heq, hε_pos]
      have hH_cont : ContinuousAt H ζ :=
        (hH_diff.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hζ)).continuousAt
      have hU_mem : ({z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}) ∈ 𝓝 ζ := by
        have hopen : IsOpen ({z : ℂ | 0 < z.re}) := isOpen_lt continuous_const Complex.continuous_re
        refine Filter.mem_of_superset (hopen.mem_nhds hζ) fun z hz => ?_
        have hz_re : 0 < z.re := hz
        refine ⟨show 0 ≤ z.re from hz_re.le, ?_⟩
        rintro (rfl | rfl) <;> simp at hz_re
      have hbC_cont : ContinuousAt bCothHat ζ :=
        bCothHat_continuousOn.continuousAt hU_mem
      have h1 : Tendsto (fun ε => bCothHat (path ε)) (𝓝[>] 0) (𝓝 (bCothHat ζ)) :=
        hbC_cont.tendsto.comp hpath0
      have h2 : Tendsto (fun ε => H (path ε)) (𝓝[>] 0) (𝓝 (H ζ)) :=
        hH_cont.tendsto.comp hpath0
      exact tendsto_nhds_unique h1 (h2.congr' (hpathQ.mono fun ε hε => (hEq_Q _ hε).symm))
    · have hconj_Q : starRingEnd ℂ ζ ∈ fourthQuadrant := ⟨by simpa using hζ, by simp; linarith⟩
      have h1 := hEq_Q (starRingEnd ℂ ζ) hconj_Q
      rw [bCothHat_conj hζ.le, hH_conj ζ hζ] at h1
      exact (starRingEnd ℂ).injective h1
  refine ⟨hH_diff.congr (fun ζ hζ => hEq_all ζ hζ), fun {b} hb => ?_⟩
  rw [hEq_all _ (zetaB_re_pos xiStar_pos hb)]
  exact hH_rel b hb

/-- **Holomorphy of `bCothHat` on `{Re ζ > 0}`** (`spinnotes:K1`, `eq:K8`). -/
theorem bCothHat_differentiableOn : DifferentiableOn ℂ bCothHat {ζ : ℂ | 0 < ζ.re} :=
  bCothHat_differentiableOn_and_zetaB.1

/-- **Pullback identity for `bCothHat` on `Omega_{xi_*}`**: `bCothHat (zetaB (aOfBt xiStar) b) = bCoth b`. -/
theorem bCothHat_zetaB {b : ℂ} (hb : b ∈ slitStrip xiStar) :
    bCothHat (zetaB (aOfBt xiStar) b) = bCoth b :=
  bCothHat_differentiableOn_and_zetaB.2 hb

lemma slitX_one_zero : slitX 1 0 = xiStar := by
  unfold slitX xiStar
  norm_num

lemma fB_zero : fB 0 = (xiStar : ℂ) := by
  have hN0 : fN 0 = 1 := by
    unfold fN; simpa using sqrtUpper_ofReal_nonneg (x := 1) zero_le_one
  have hD0 : fD 0 = 1 := by
    unfold fD; simpa using sqrtLower_ofReal_nonneg (x := 1) zero_le_one
  have hE0 : fE 0 = ((√2 + 1 : ℝ) : ℂ) := by
    unfold fE; rw [hN0, hD0, div_one]; push_cast; ring
  have hs2p1_pos : (0 : ℝ) < √2 + 1 := by linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hlogE0 : Real.log (√2 + 1) = π * xiStar := by
    have h1 : Real.arsinh 1 = Real.log (√2 + 1) := by
      unfold Real.arsinh; norm_num; ring_nf
    unfold xiStar
    rw [← h1]
    field_simp [Real.pi_ne_zero]
  unfold fB
  rw [hE0, ← Complex.ofReal_log hs2p1_pos.le, hlogE0]
  push_cast
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi]

lemma fB_slit {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    fB (-Complex.I * (v : ℂ)) = (slitX 1 v : ℂ) := by
  rcases eq_or_lt_of_le hv0 with rfl | hv_pos
  · simp [slitX_one_zero, fB_zero]
  · set ζ : ℂ := -Complex.I * (v : ℂ) with hζ_def
    have h1mv : 0 < 1 - v ^ 2 := by nlinarith
    have h1pv : 0 < 1 + v ^ 2 := by positivity
    have hsq : ζ ^ 2 = ((-(v ^ 2) : ℝ) : ℂ) := by
      rw [hζ_def]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hN : fN ζ = ((√(1 + v ^ 2) : ℝ) : ℂ) := by
      unfold fN
      rw [show (1 : ℂ) - ζ ^ 2 = ((1 + v ^ 2 : ℝ) : ℂ) by rw [hsq]; push_cast; ring,
        sqrtUpper_ofReal_nonneg h1pv.le]
    have hD : fD ζ = ((√(1 - v ^ 2) : ℝ) : ℂ) := by
      unfold fD
      rw [show (1 : ℂ) + ζ ^ 2 = ((1 - v ^ 2 : ℝ) : ℂ) by rw [hsq]; push_cast; ring,
        sqrtLower_ofReal_nonneg h1mv.le]
    set x : ℝ := slitX 1 v with hx_def
    have hsh : Real.sinh (π * x) = √(1 + v ^ 2) / √(1 - v ^ 2) := by
      rw [hx_def, sinh_slitX, Real.sqrt_div h1pv.le]
    have hch : Real.cosh (π * x) = √2 / √(1 - v ^ 2) := by
      have hsq_c : Real.cosh (π * x) ^ 2 = (√2 / √(1 - v ^ 2)) ^ 2 := by
        rw [Real.cosh_sq, hsh, div_pow, div_pow, Real.sq_sqrt h1pv.le, Real.sq_sqrt h1mv.le,
          Real.sq_sqrt zero_le_two]
        field_simp [h1mv.ne']
        ring
      have hpos1 : 0 ≤ Real.cosh (π * x) := (Real.cosh_pos _).le
      have hpos2 : 0 ≤ √2 / √(1 - v ^ 2) := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hexp_x : Real.exp (π * x) = (√2 + √(1 + v ^ 2)) / √(1 - v ^ 2) := by
      rw [← Real.cosh_add_sinh, hch, hsh]; ring
    have hE_eq : fE ζ = ((Real.exp (π * x) : ℝ) : ℂ) := by
      unfold fE; rw [hN, hD, hexp_x]; push_cast; ring
    unfold fB
    rw [hE_eq, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    push_cast
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hpi]

lemma fB_edge {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    fB (-Complex.I / (s : ℂ)) = (edgeU0 s : ℂ) + Complex.I / 2 := by
  set ζ : ℂ := -Complex.I / (s : ℂ) with hζ_def
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have h1ms : 0 < 1 - s ^ 2 := by nlinarith
  have h1ps : 0 < 1 + s ^ 2 := by positivity
  have hsq : ζ ^ 2 = ((-(1 / s ^ 2) : ℝ) : ℂ) := by
    rw [hζ_def]; push_cast; field_simp [hsC]; ring_nf; rw [Complex.I_sq]
  have h1sub : (1 : ℂ) - ζ ^ 2 = (((1 + s ^ 2) / s ^ 2 : ℝ) : ℂ) := by
    rw [hsq]; push_cast; field_simp [hsC]; ring
  have h1add : (1 : ℂ) + ζ ^ 2 = (((-(1 - s ^ 2)) / s ^ 2 : ℝ) : ℂ) := by
    rw [hsq]; push_cast; field_simp [hsC]; ring
  have hN : fN ζ = ((√(1 + s ^ 2) / s : ℝ) : ℂ) := by
    unfold fN
    rw [h1sub, sqrtUpper_ofReal_nonneg (by positivity), Real.sqrt_div h1ps.le, Real.sqrt_sq hs0.le]
  have hD : fD ζ = -Complex.I * ((√(1 - s ^ 2) / s : ℝ) : ℂ) := by
    unfold fD
    rw [h1add, sqrtLower_ofReal_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg s))]
    congr 2
    rw [show -(-(1 - s ^ 2) / s ^ 2) = (1 - s ^ 2) / s ^ 2 by ring,
      Real.sqrt_div h1ms.le, Real.sqrt_sq hs0.le]
  set u : ℝ := edgeU0 s with hu_def
  have hsh : Real.sinh (π * u) = √2 * s / √(1 - s ^ 2) := by
    rw [hu_def]; unfold edgeU0
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
  have hch : Real.cosh (π * u) = √(1 + s ^ 2) / √(1 - s ^ 2) := by
    have hsq_c : Real.cosh (π * u) ^ 2 = (√(1 + s ^ 2) / √(1 - s ^ 2)) ^ 2 := by
      rw [Real.cosh_sq, hsh, div_pow, mul_pow, div_pow, Real.sq_sqrt zero_le_two,
        Real.sq_sqrt h1ms.le, Real.sq_sqrt h1ps.le]
      field_simp [h1ms.ne']
      ring
    have hpos1 : 0 ≤ Real.cosh (π * u) := (Real.cosh_pos _).le
    have hpos2 : 0 ≤ √(1 + s ^ 2) / √(1 - s ^ 2) :=
      div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hexp_u : Real.exp (π * u) = (√2 * s + √(1 + s ^ 2)) / √(1 - s ^ 2) := by
    rw [← Real.cosh_add_sinh, hch, hsh]; ring
  have hE_eq : fE ζ = Complex.I * ((Real.exp (π * u) : ℝ) : ℂ) := by
    unfold fE
    rw [hN, hD, hexp_u]
    have hr : ((√(1 - s ^ 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr h1ms).ne'
    have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    push_cast
    field_simp [hsC, hr, hI]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hlogE : Complex.log (fE ζ) = ((π * u : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I := by
    have hexp : Complex.exp (((π * u : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I) = fE ζ := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      rw [hE_eq]; push_cast; ring
    rw [← hexp, Complex.log_exp] <;> simp <;> linarith [Real.pi_pos]
  unfold fB
  rw [hlogE]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hpi]

lemma bCothHat_slit {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    bCothHat (-Complex.I * (v : ℂ)) = (slitX 1 v : ℂ) * cothC (slitX 1 v : ℂ) := by
  have him : (-Complex.I * (v : ℂ)).im ≤ 0 := by simp; linarith
  have hx_pos : 0 < slitX 1 v := by
    rcases eq_or_lt_of_le hv0 with rfl | hpos
    · rw [slitX_one_zero]; exact xiStar_pos
    · exact slitX_one_pos hpos hv1
  have hx_ne : (slitX 1 v : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
  simp only [bCothHat, him, ↓reduceIte, fB_slit hv0 hv1, bCoth_of_ne_zero hx_ne]

lemma bCothHat_edge {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    bCothHat (-Complex.I / (s : ℂ)) =
      ((edgeU0 s : ℂ) + Complex.I / 2) * cothC ((edgeU0 s : ℂ) + Complex.I / 2) := by
  have him : (-Complex.I / (s : ℂ)).im ≤ 0 := by
    rw [Complex.div_ofReal_im]; simp only [Complex.neg_im, Complex.I_im]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hs0.le
  have hb_ne : (edgeU0 s : ℂ) + Complex.I / 2 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  simp only [bCothHat, him, ↓reduceIte, fB_edge hs0 hs1, bCoth_of_ne_zero hb_ne]

lemma fB_tendsto_infty :
    Tendsto fB (Filter.comap norm atTop ⊓ 𝓟 closedFourthQuad) (𝓝 (Complex.I / 2)) := by
  set l : Filter ℂ := Filter.comap norm atTop ⊓ 𝓟 closedFourthQuad with hl
  have hnorm_atTop : Tendsto (norm : ℂ → ℝ) l atTop := tendsto_comap.mono_left inf_le_left
  have hinv_zero : Tendsto (fun ζ : ℂ => ζ⁻¹) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := tendsto_inv_atTop_zero.comp hnorm_atTop
    simpa [Function.comp_def, norm_inv] using h
  have h1c : csqrt (1 : ℂ) = 1 := by simpa using csqrt_ofReal (x := 1) zero_le_one
  have h1slit : (1 : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have hcsqrt_c : ContinuousAt csqrt (1 : ℂ) := continuousAt_cpow_const h1slit
  have hsm : Tendsto (fun ζ : ℂ => csqrt (1 - ζ⁻¹ ^ 2)) l (𝓝 1) := by
    have h1 : Tendsto (fun ζ : ℂ => (1 : ℂ) - ζ⁻¹ ^ 2) l (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hinv_zero.pow 2)
    have h2 := hcsqrt_c.tendsto.comp h1
    simpa [Function.comp_def, h1c] using h2
  have hsp : Tendsto (fun ζ : ℂ => csqrt (1 + ζ⁻¹ ^ 2)) l (𝓝 1) := by
    have h1 : Tendsto (fun ζ : ℂ => (1 : ℂ) + ζ⁻¹ ^ 2) l (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hinv_zero.pow 2)
    have h2 := hcsqrt_c.tendsto.comp h1
    simpa [Function.comp_def, h1c] using h2
  have hev : ∀ᶠ ζ : ℂ in l, ζ ∈ closedFourthQuad ∧ 2 ≤ ‖ζ‖ := by
    have h2 : ∀ᶠ ζ : ℂ in l, 2 ≤ ‖ζ‖ := hnorm_atTop.eventually (Filter.eventually_ge_atTop 2)
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _), h2] with ζ h1 h2
    exact ⟨h1, h2⟩
  have hE_tendsto : Tendsto fE l (𝓝 Complex.I) := by
    have hnum : Tendsto (fun ζ : ℂ => ((√2 : ℝ) : ℂ) * ζ⁻¹ + Complex.I * csqrt (1 - ζ⁻¹ ^ 2))
        l (𝓝 Complex.I) := by
      have h := (hinv_zero.const_mul ((√2 : ℝ) : ℂ)).add (hsm.const_mul Complex.I)
      simpa using h
    have h1 : Tendsto (fun ζ : ℂ => (((√2 : ℝ) : ℂ) * ζ⁻¹ + Complex.I * csqrt (1 - ζ⁻¹ ^ 2)) /
        csqrt (1 + ζ⁻¹ ^ 2)) l (𝓝 Complex.I) := by
      have h := hnum.div hsp one_ne_zero
      rwa [div_one] at h
    refine h1.congr' (hev.mono fun ζ ⟨hζQ, h2⟩ => ?_)
    have hζ0 : ζ ≠ 0 := by intro e; rw [e, norm_zero] at h2; linarith
    unfold fE
    rw [fN_large hζQ h2, fD_large hζQ h2]
    field_simp [hζ0]
  have hlogI : ContinuousAt Complex.log Complex.I :=
    (differentiableAt_id.clog (by simp [Complex.mem_slitPlane_iff])).continuousAt
  have hdiv := (hlogI.tendsto.comp hE_tendsto).div_const (π : ℂ)
  have hval : Complex.log Complex.I / (π : ℂ) = Complex.I / 2 := by
    rw [Complex.log_I]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hpi]
  rwa [hval] at hdiv

lemma bCoth_I_div_two : bCoth (Complex.I / 2) = 0 := by
  have hne : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
  rw [bCoth_of_ne_zero hne]
  unfold cothC
  have hcosh : Complex.cosh ((π : ℂ) * (Complex.I / 2)) = 0 := by
    rw [show (π : ℂ) * (Complex.I / 2) = ((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  rw [hcosh, zero_div, mul_zero]

lemma bCothHat_tendsto_infty :
    Tendsto bCothHat (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re}) (𝓝 0) := by
  have hbC_cont : ContinuousAt bCoth (Complex.I / 2) :=
    (bCoth_differentiableOn.differentiableAt
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
        (by show |(Complex.I / 2 : ℂ).im| < 1; norm_num))).continuousAt
  have hQ : Tendsto (fun ζ => bCoth (fB ζ)) (Filter.comap norm atTop ⊓ 𝓟 closedFourthQuad) (𝓝 0) := by
    have hcomp := hbC_cont.tendsto.comp fB_tendsto_infty
    rw [bCoth_I_div_two] at hcomp
    exact hcomp
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hQ_ev := (Metric.tendsto_nhds.mp hQ ε hε)
  rw [Filter.eventually_inf_principal, Filter.eventually_comap] at hQ_ev
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hQ_ev
  rw [Filter.eventually_inf_principal, Filter.eventually_comap]
  refine Filter.eventually_atTop.mpr ⟨R, fun r hr ζ hζr hζre => ?_⟩
  rw [← hζr] at hr
  by_cases him : ζ.im ≤ 0
  · have h1 := hR ‖ζ‖ hr ζ rfl ⟨hζre, him⟩
    simpa [bCothHat, him] using h1
  · have hQ_conj : starRingEnd ℂ ζ ∈ closedFourthQuad := ⟨by simpa using hζre, by simp; linarith⟩
    have h1 := hR ‖starRingEnd ℂ ζ‖ (by simpa using hr) (starRingEnd ℂ ζ) rfl hQ_conj
    rw [dist_zero_right] at h1 ⊢
    simpa [bCothHat, him] using h1

/-! ### Section 2: Global `P_4` symbol `p4DataHat`, `eaHat`, and `Re e_a > 0` (`spinnotes:K1`(1)) -/

/-- The boundary positivity and tail-lower-bound hypothesis `k1_pos` of Lemma K.1
(`spinnotes:K1`, certified in `spinnotes:K4`(1); definitionally equal to `SpinZEnclosures.k1_pos`). -/
def K1PosHyp : Prop :=
  (∀ v ∈ Ico (0 : ℝ) 1,
      0 < (eaOf (-Complex.I * v) (slitFStar v)).re) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ v ∈ Ico (0 : ℝ) 1, 6 ≤ slitX 1 v →
      c / slitX 1 v ^ 2 ≤ (eaOf (-Complex.I * v) (slitFStar v)).re) ∧
  (∀ s ∈ Ioo (0 : ℝ) 1, 0 < (eaOf (-Complex.I / s) (edgeFStar s)).re) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ s ∈ Ioo (0 : ℝ) 1, 10 ≤ edgeU0 s →
      c / edgeU0 s ^ 2 ≤ (eaOf (-Complex.I / s) (edgeFStar s)).re)

/-- Global `g_1(ζ) = (G_1 b(ζ) coth(π b(ζ)) - 2) exp(F_*(ζ))` on the reference chart
(`spinnotes:K1`, `eq:K8`). -/
noncomputable def g1Hat (ζ : ℂ) : ℂ :=
  ((G1 : ℂ) * bCothHat ζ - 2) * Complex.exp (FStarHat ζ)

/-- Global pole-decay exponent `e_a(ζ)` on the reference chart (`spinnotes:K1`, `eq:K10`). -/
noncomputable def eaHat (ζ : ℂ) : ℂ :=
  eaOf ζ (FStarHat ζ)

/-- Global `P_4` symbol data on the reference chart `{Re ζ ≥ 0} \ {±i}` built from `bCothHat` and
`FStarHat` (`spinnotes:K1`, `eq:K7`–`eq:K10`). -/
noncomputable def p4DataHat (ζ : ℂ) : P4Data :=
  let F := FStarHat ζ
  let z : ℂ := 1 - Complex.exp (-F)
  let B := BC ζ
  let τ := tauC ζ
  { g1 := g1Hat ζ
    A4 := B ^ 6 * 13 * z * (1 + (1 / 4) * csqrt z * τ)
    w := Complex.exp (-(eaHat ζ))
    g2 := B ^ 3 * z ^ 2 * pOmB p2Tuple τ B
    g3 := B ^ 3 * z ^ 2 * pOmB p3Tuple τ B
    qs := Complex.exp (-F) }

/-- The limiting value `e_a(∞) = (1/100)(1 - exp(-4 π ξ_*))^2 + 1/50 > 0` (`spinnotes:K1`). -/
noncomputable def eaInfty : ℝ :=
  (1 / 100 : ℝ) * (1 - Real.exp (-(4 * π * xiStar))) ^ 2 + 1 / 50

lemma eaInfty_pos : 0 < eaInfty := by
  unfold eaInfty
  positivity

lemma slitFStar_zero : slitFStar 0 = ((π / xiStar : ℝ) : ℂ) := by
  unfold slitFStar arccoshR
  rw [slitX_one_zero]
  have hsh : Real.sinh (π * xiStar) = 1 := by
    unfold xiStar
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
  rw [hsh]
  norm_num

lemma FStarHat_slit_Ico {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    FStarHat (-Complex.I * (v : ℂ)) = slitFStar v := by
  rcases eq_or_lt_of_le hv0 with rfl | hpos
  · simp [FStarHat_zero, slitFStar_zero]
  · exact FStarHat_slit hpos hv1

lemma g1Hat_slit {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    g1Hat (-Complex.I * (v : ℂ)) = g1Of (slitX 1 v : ℂ) (slitFStar v) := by
  unfold g1Hat g1Of
  rw [bCothHat_slit hv0 hv1, FStarHat_slit_Ico hv0 hv1]
  ring

lemma g1Hat_edge {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    g1Hat (-Complex.I / (s : ℂ)) = g1Of ((edgeU0 s : ℂ) + Complex.I / 2) (edgeFStar s) := by
  unfold g1Hat g1Of
  rw [bCothHat_edge hs0 hs1, FStarHat_edge hs0 hs1]
  ring

/-- Boundary identification on the upper slit: `p4DataHat (-i v) = p4Slit v` for `v ∈ [0, 1)`. -/
theorem p4DataHat_slit {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    p4DataHat (-Complex.I * (v : ℂ)) = p4Slit v := by
  unfold p4DataHat p4Slit p4Data eaHat
  rw [g1Hat_slit hv0 hv1, FStarHat_slit_Ico hv0 hv1]

/-- Boundary identification on the upper strip edge: `p4DataHat (-i / s) = p4Edge s` for `s ∈ (0, 1)`. -/
theorem p4DataHat_edge {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    p4DataHat (-Complex.I / (s : ℂ)) = p4Edge s := by
  unfold p4DataHat p4Edge p4Data eaHat
  rw [g1Hat_edge hs0 hs1, FStarHat_edge hs0 hs1]

/-! #### Elementary helpers for `csqrt`, `BC`, `tauC`, and `1 - q_*` -/

lemma csqrt_re_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (csqrt z).re := by
  have h1 := csqrt_abs_im_le_re hz.le
  have hnn : 0 ≤ (csqrt z).re := (abs_nonneg _).trans h1
  refine lt_of_le_of_ne hnn fun h0 => ?_
  have him : (csqrt z).im = 0 := abs_nonpos_iff.mp (h1.trans h0.symm.le)
  have hsq : csqrt z ^ 2 = z := by
    have hz0 : z ≠ 0 := by intro e; rw [e] at hz; simp at hz
    unfold csqrt
    rw [← Complex.cpow_nat_mul]
    norm_num
  have hcz0 : csqrt z = 0 := Complex.ext h0.symm him
  rw [hcz0] at hsq
  simp at hsq
  rw [← hsq] at hz
  simp at hz

lemma csqrt_conj_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) :
    csqrt (starRingEnd ℂ z) = starRingEnd ℂ (csqrt z) := by
  by_cases h0 : z = 0
  · subst h0; simp [csqrt]
  · have hslit : z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases eq_or_lt_of_le hz with hre | hre
      · right
        intro him
        exact h0 (Complex.ext hre.symm him)
      · exact Or.inl hre
    unfold csqrt
    have h := Complex.cpow_conj z (1 / 2 : ℂ) (Complex.mem_slitPlane_iff_arg.mp hslit).1
    have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp [map_ofNat]
    rw [hhalf] at h
    have h2 := congrArg (starRingEnd ℂ) h
    simpa using h2.symm

lemma BC_neg_I : BC (-Complex.I) = 1 := by
  unfold BC
  have hden : (-Complex.I + 1 : ℂ) ^ 2 = -2 * Complex.I := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hden]
  have hI : (-2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp [hI]

lemma BC_conj (ζ : ℂ) : BC (starRingEnd ℂ ζ) = starRingEnd ℂ (BC ζ) := by
  unfold BC
  simp [map_div₀, map_mul, map_pow, map_add, map_ofNat]

lemma tauC_conj (ζ : ℂ) : tauC (starRingEnd ℂ ζ) = starRingEnd ℂ (tauC ζ) := by
  unfold tauC
  simp [map_div₀, map_sub, map_add]

lemma pOmB_conj (c : Fin 5 → ℝ) (τ B : ℂ) :
    pOmB c (starRingEnd ℂ τ) (starRingEnd ℂ B) = starRingEnd ℂ (pOmB c τ B) := by
  unfold pOmB
  simp [map_add, map_mul, map_sub, map_pow]

lemma norm_BC_le_one {ζ : ℂ} (hζ : 0 ≤ ζ.re) : ‖BC ζ‖ ≤ 1 := by
  unfold BC
  have hden : (ζ + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (add_one_ne_zero_of_re_nonneg hζ)
  rw [norm_div, div_le_one (norm_pos_iff.mpr hden)]
  have hsq : ‖2 * ζ‖ ^ 2 ≤ ‖(ζ + 1) ^ 2‖ ^ 2 := by
    rw [norm_mul, norm_pow, mul_pow, Complex.norm_ofNat, pow_right_comm,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith [sq_nonneg (ζ.re - 1), sq_nonneg ζ.im, sq_nonneg (ζ.re ^ 2 + ζ.im ^ 2 - 1)]
  nlinarith [norm_nonneg (2 * ζ), norm_nonneg ((ζ + 1) ^ 2)]

lemma BC_differentiableAt {ζ : ℂ} (hζ : 0 ≤ ζ.re) : DifferentiableAt ℂ BC ζ := by
  unfold BC
  exact (differentiableAt_id.const_mul 2).div ((differentiableAt_id.add_const 1).pow 2)
    (pow_ne_zero 2 (add_one_ne_zero_of_re_nonneg hζ))

lemma BC_tendsto_infty :
    Tendsto BC (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re}) (𝓝 0) := by
  set l : Filter ℂ := Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re}
  have hnorm : Tendsto (norm : ℂ → ℝ) l atTop := tendsto_comap.mono_left inf_le_left
  have hinv : Tendsto (fun ζ : ℂ => 2 / ‖ζ‖) l (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp hnorm).const_mul (2 : ℝ)
    simp only [mul_zero] at h0
    refine h0.congr fun ζ => by simp [div_eq_mul_inv]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hinv
  have h1 : ∀ᶠ ζ : ℂ in l, 1 ≤ ‖ζ‖ := hnorm.eventually (Filter.eventually_ge_atTop 1)
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _), h1] with ζ hζre hζ1
  have hζ0 : 0 < ‖ζ‖ := by linarith
  have hden1 : ‖ζ‖ ≤ ‖ζ + 1‖ := by
    have h := norm_le_norm_add_pos hζre (c := 1) one_pos
    simpa using h
  have hden2 : ‖ζ‖ ^ 2 ≤ ‖(ζ + 1) ^ 2‖ := by
    rw [norm_pow]; exact pow_le_pow_left₀ hζ0.le hden1 2
  unfold BC
  rw [norm_div, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖ζ‖ / ‖(ζ + 1) ^ 2‖
      ≤ 2 * ‖ζ‖ / ‖ζ‖ ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
    _ = 2 / ‖ζ‖ := by field_simp [hζ0.ne']

lemma FStarHat_re_nonneg {ζ : ℂ} (hζ : 0 ≤ ζ.re) : 0 ≤ (FStarHat ζ).re := by
  rcases eq_or_lt_of_le hζ with h0 | hpos
  · have hζ_eq : ζ = -Complex.I * ((-ζ.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [← h0]
    rw [hζ_eq]
    exact FStarHat_imag_re_nonneg (-ζ.im)
  · exact (FStarHat_re_pos hpos).le

lemma one_sub_exp_neg_FStarHat_re_nonneg {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    0 ≤ (1 - Complex.exp (-FStarHat ζ)).re := by
  rw [Complex.sub_re, Complex.one_re]
  have h1 : (Complex.exp (-FStarHat ζ)).re ≤ ‖Complex.exp (-FStarHat ζ)‖ := Complex.re_le_norm _
  have h2 : ‖Complex.exp (-FStarHat ζ)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
    linarith [FStarHat_re_nonneg hζ]
  linarith

lemma eaDen_ne_zero {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    ζ + (3 / 100 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ)) ≠ 0 := by
  rcases eq_or_lt_of_le hζ with h0 | hpos
  · by_cases hI : ζ = -Complex.I ∨ ζ = Complex.I
    · rcases hI with rfl | rfl
      · have hz : 1 - Complex.exp (-FStarHat (-Complex.I)) = 0 := by
          rw [FStarHat_neg_I, show -(2 * (π : ℂ) * Complex.I) = -(2 * π * Complex.I) by ring,
            Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, sub_self]
        rw [hz]; simp [csqrt]
      · have hz : 1 - Complex.exp (-FStarHat Complex.I) = 0 := by
          rw [FStarHat_I, neg_neg, Complex.exp_two_pi_mul_I, sub_self]
        rw [hz]; simp [csqrt]
    · push Not at hI
      have hζ_eq : ζ = -Complex.I * ((-ζ.im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [← h0]
      have hne1 : |-ζ.im| ≠ 1 := by
        intro habs
        rw [abs_neg] at habs
        rcases eq_or_eq_neg_of_abs_eq habs with him1 | him1
        · exact hI.2 (Complex.ext (by simp [← h0]) (by simp [him1]))
        · exact hI.1 (Complex.ext (by simp [← h0]) (by simp [him1]))
      have hFre : 0 < (FStarHat ζ).re := by
        rw [hζ_eq]; exact FStarHat_imag_re_pos hne1
      have hzre : 0 < (1 - Complex.exp (-FStarHat ζ)).re := by
        rw [Complex.sub_re, Complex.one_re]
        have h1 : (Complex.exp (-FStarHat ζ)).re ≤ ‖Complex.exp (-FStarHat ζ)‖ :=
          Complex.re_le_norm _
        have h2 : ‖Complex.exp (-FStarHat ζ)‖ < 1 := by
          rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; linarith
        linarith
      have hcs : 0 < (csqrt (1 - Complex.exp (-FStarHat ζ))).re := csqrt_re_pos_of_re_pos hzre
      intro hzero
      have h3100 : ((3 / 100 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ))).re =
          (3 / 100 : ℝ) * (csqrt (1 - Complex.exp (-FStarHat ζ))).re := by
        have : (3 / 100 : ℂ) = ((3 / 100 : ℝ) : ℂ) := by norm_num
        rw [this, Complex.re_ofReal_mul]
      have hre2 : ζ.re + (3 / 100 : ℝ) * (csqrt (1 - Complex.exp (-FStarHat ζ))).re = 0 := by
        have := congrArg Complex.re hzero
        rwa [Complex.add_re, h3100, Complex.zero_re] at this
      linarith
  · have hzre : 0 < (1 - Complex.exp (-FStarHat ζ)).re := one_sub_exp_neg_FStarHat_re_pos hpos
    have hcs : 0 < (csqrt (1 - Complex.exp (-FStarHat ζ))).re := csqrt_re_pos_of_re_pos hzre
    intro hzero
    have h3100 : ((3 / 100 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ))).re =
        (3 / 100 : ℝ) * (csqrt (1 - Complex.exp (-FStarHat ζ))).re := by
      have : (3 / 100 : ℂ) = ((3 / 100 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.re_ofReal_mul]
    have hre2 : ζ.re + (3 / 100 : ℝ) * (csqrt (1 - Complex.exp (-FStarHat ζ))).re = 0 := by
      have := congrArg Complex.re hzero
      rwa [Complex.add_re, h3100, Complex.zero_re] at this
    linarith

lemma eaHat_neg_I : eaHat (-Complex.I) = 0 := by
  unfold eaHat eaOf
  rw [FStarHat_neg_I, BC_neg_I]
  have hexp : Complex.exp (-(2 * (π : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  simp [hexp]

lemma eaHat_conj {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    eaHat (starRingEnd ℂ ζ) = starRingEnd ℂ (eaHat ζ) := by
  unfold eaHat eaOf
  dsimp only
  have hF := FStarHat_conj hζ
  have hz_conj : 1 - Complex.exp (-FStarHat (starRingEnd ℂ ζ)) =
      starRingEnd ℂ (1 - Complex.exp (-FStarHat ζ)) := by
    rw [hF, map_sub, map_one, ← Complex.exp_conj, map_neg]
  have hcs_conj : csqrt (1 - Complex.exp (-FStarHat (starRingEnd ℂ ζ))) =
      starRingEnd ℂ (csqrt (1 - Complex.exp (-FStarHat ζ))) := by
    rw [hz_conj]
    exact csqrt_conj_of_re_nonneg (one_sub_exp_neg_FStarHat_re_nonneg hζ)
  rw [hcs_conj, hz_conj, BC_conj]
  simp [map_add, map_mul, map_sub, map_div₀, map_ofNat]

lemma eaHat_I : eaHat Complex.I = 0 := by
  have h := eaHat_conj (ζ := -Complex.I) (by simp)
  rw [show starRingEnd ℂ (-Complex.I) = Complex.I by simp, eaHat_neg_I, map_zero] at h
  exact h

/-- **Holomorphy of `eaHat` on `{Re ζ > 0}`** (`spinnotes:K1`(1)). -/
theorem eaHat_differentiableOn : DifferentiableOn ℂ eaHat {ζ : ℂ | 0 < ζ.re} := by
  intro ζ hζ
  have hF : DifferentiableAt ℂ FStarHat ζ :=
    FStarHat_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hζ)
  have hz : DifferentiableAt ℂ (fun w => 1 - Complex.exp (-FStarHat w)) ζ :=
    (differentiableAt_const _).sub (hF.neg.cexp)
  have hz_slit : 1 - Complex.exp (-FStarHat ζ) ∈ Complex.slitPlane :=
    Or.inl (one_sub_exp_neg_FStarHat_re_pos hζ)
  have hcs : DifferentiableAt ℂ (fun w => csqrt (1 - Complex.exp (-FStarHat w))) ζ :=
    csqrt_differentiableAt hz hz_slit
  have hden : DifferentiableAt ℂ
      (fun w => w + (3 / 100 : ℂ) * csqrt (1 - Complex.exp (-FStarHat w))) ζ :=
    differentiableAt_id.add (hcs.const_mul _)
  have hfrac : DifferentiableAt ℂ
      (fun w => (3 / 20 : ℂ) * csqrt (1 - Complex.exp (-FStarHat w)) /
        (w + (3 / 100 : ℂ) * csqrt (1 - Complex.exp (-FStarHat w)))) ζ :=
    (hcs.const_mul _).div hden (eaDen_ne_zero hζ.le)
  have hBC : DifferentiableAt ℂ BC ζ := BC_differentiableAt hζ.le
  have h1 : DifferentiableAt ℂ eaHat ζ := by
    unfold eaHat eaOf
    exact (hz.mul ((hz.div_const 100).add hfrac)).add
      (((differentiableAt_const (1 : ℂ)).sub hBC).const_mul (1 / 50 : ℂ))
  exact h1.differentiableWithinAt

/-- **Continuity of `eaHat` on the closed right half-plane `{Re ζ ≥ 0}`** (`spinnotes:K1`(1)). -/
theorem eaHat_continuousOn : ContinuousOn eaHat {ζ : ℂ | 0 ≤ ζ.re} := by
  intro ζ hζ
  have hF : ContinuousWithinAt FStarHat {z : ℂ | 0 ≤ z.re} ζ := FStarHat_continuousOn ζ hζ
  have hz : ContinuousWithinAt (fun w => 1 - Complex.exp (-FStarHat w)) {z : ℂ | 0 ≤ z.re} ζ :=
    continuousWithinAt_const.sub (Complex.continuous_exp.continuousAt.comp_continuousWithinAt hF.neg)
  have hcs : ContinuousWithinAt (fun w => csqrt (1 - Complex.exp (-FStarHat w)))
      {z : ℂ | 0 ≤ z.re} ζ :=
    ContinuousAt.comp_continuousWithinAt (g := csqrt)
      (f := fun w => 1 - Complex.exp (-FStarHat w))
      (csqrt_continuousAt_of_re_nonneg (one_sub_exp_neg_FStarHat_re_nonneg hζ)) hz
  have hden : ContinuousWithinAt
      (fun w => w + (3 / 100 : ℂ) * csqrt (1 - Complex.exp (-FStarHat w)))
      {z : ℂ | 0 ≤ z.re} ζ :=
    continuousWithinAt_id.add (continuousWithinAt_const.mul hcs)
  have hfrac : ContinuousWithinAt
      (fun w => (3 / 20 : ℂ) * csqrt (1 - Complex.exp (-FStarHat w)) /
        (w + (3 / 100 : ℂ) * csqrt (1 - Complex.exp (-FStarHat w))))
      {z : ℂ | 0 ≤ z.re} ζ :=
    (continuousWithinAt_const.mul hcs).div hden (eaDen_ne_zero hζ)
  have hBC : ContinuousWithinAt BC {z : ℂ | 0 ≤ z.re} ζ :=
    (BC_differentiableAt hζ).continuousAt.continuousWithinAt
  unfold eaHat eaOf
  exact (hz.mul ((hz.div_const 100).add hfrac)).add
    (continuousWithinAt_const.mul (continuousWithinAt_const.sub hBC))

lemma FStarHat_tendsto_infty :
    Tendsto FStarHat (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re})
      (𝓝 ((4 * π * xiStar : ℝ) : ℂ)) := by
  have hQ := FStarHatQ_tendsto_infty
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hQ_ev := Metric.tendsto_nhds.mp hQ ε hε
  rw [Filter.eventually_inf_principal, Filter.eventually_comap] at hQ_ev
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hQ_ev
  rw [Filter.eventually_inf_principal, Filter.eventually_comap]
  refine Filter.eventually_atTop.mpr ⟨R, fun r hr ζ hζr hζre => ?_⟩
  rw [← hζr] at hr
  by_cases him : ζ.im ≤ 0
  · have h1 := hR ‖ζ‖ hr ζ rfl ⟨hζre, him⟩
    simpa [FStarHat, him] using h1
  · have hQ_conj : starRingEnd ℂ ζ ∈ closedFourthQuad := ⟨by simpa using hζre, by simp; linarith⟩
    have h1 := hR ‖starRingEnd ℂ ζ‖ (by simpa using hr) (starRingEnd ℂ ζ) rfl hQ_conj
    have hdist : dist (FStarHat ζ) ((4 * π * xiStar : ℝ) : ℂ) =
        dist (FStarHatQ (starRingEnd ℂ ζ)) ((4 * π * xiStar : ℝ) : ℂ) := by
      simp only [FStarHat, him, ↓reduceIte, dist_eq_norm]
      have : starRingEnd ℂ (FStarHatQ (starRingEnd ℂ ζ)) - ((4 * π * xiStar : ℝ) : ℂ) =
          starRingEnd ℂ (FStarHatQ (starRingEnd ℂ ζ) - ((4 * π * xiStar : ℝ) : ℂ)) := by
        rw [map_sub, Complex.conj_ofReal]
      rw [this, RCLike.norm_conj]
    rwa [hdist]

/-- Limit of `eaHat` at infinity in `{Re ζ ≥ 0}`: `eaHat ζ → eaInfty > 0` (`spinnotes:K1`). -/
theorem eaHat_tendsto_infty :
    Tendsto eaHat (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re}) (𝓝 ((eaInfty : ℝ) : ℂ)) := by
  set l : Filter ℂ := Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re}
  set z0 : ℝ := 1 - Real.exp (-(4 * π * xiStar)) with hz0_def
  have hz0_pos : 0 < z0 := by
    rw [hz0_def, sub_pos, Real.exp_lt_one_iff]
    have := xiStar_pos
    nlinarith [Real.pi_pos]
  have hz_lim : Tendsto (fun ζ => 1 - Complex.exp (-FStarHat ζ)) l (𝓝 (z0 : ℂ)) := by
    have h1 := tendsto_const_nhds (x := (1 : ℂ)) |>.sub
      (Complex.continuous_exp.continuousAt.tendsto.comp FStarHat_tendsto_infty.neg)
    have hval : (1 : ℂ) - Complex.exp (-((4 * π * xiStar : ℝ) : ℂ)) = (z0 : ℂ) := by
      rw [hz0_def, ← Complex.ofReal_neg, ← Complex.ofReal_exp]; push_cast; rfl
    rwa [hval] at h1
  have hcs_lim : Tendsto (fun ζ => csqrt (1 - Complex.exp (-FStarHat ζ))) l (𝓝 (csqrt (z0 : ℂ))) :=
    (csqrt_continuousAt_of_re_nonneg (by simpa using hz0_pos.le)).tendsto.comp hz_lim
  have hden_atTop : Tendsto (fun ζ => ‖ζ + (3 / 100 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ))‖)
      l atTop := by
    have hnorm : Tendsto (norm : ℂ → ℝ) l atTop := tendsto_comap.mono_left inf_le_left
    have hcs_norm : Tendsto (fun ζ => -‖(3 / 100 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ))‖)
        l (𝓝 (-‖(3 / 100 : ℂ) * csqrt (z0 : ℂ)‖)) := (hcs_lim.const_mul _).norm.neg
    have hsub := hnorm.atTop_add hcs_norm
    refine tendsto_atTop_mono (fun ζ => ?_) hsub
    have htri := norm_sub_norm_le ζ (-((3 / 100 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ))))
    rw [sub_neg_eq_add, norm_neg, sub_eq_add_neg] at htri
    exact htri
  have hfrac_zero : Tendsto (fun ζ => (3 / 20 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ)) /
      (ζ + (3 / 100 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ)))) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := (hcs_lim.const_mul (3 / 20 : ℂ)).norm
    have h2 : Tendsto (fun ζ => (‖ζ + (3 / 100 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ))‖)⁻¹)
        l (𝓝 0) := tendsto_inv_atTop_zero.comp hden_atTop
    have h3 := h1.mul h2
    simp only [mul_zero] at h3
    refine h3.congr' (Eventually.of_forall fun ζ => ?_)
    dsimp only
    rw [norm_div, div_eq_mul_inv]
    rfl
  have h1 := (hz_lim.mul ((hz_lim.div_const 100).add hfrac_zero)).add
    ((tendsto_const_nhds (x := (1 : ℂ)).sub BC_tendsto_infty).const_mul (1 / 50 : ℂ))
  have hval : (z0 : ℂ) * ((z0 : ℂ) / 100 + 0) + (1 / 50 : ℂ) * (1 - 0) = ((eaInfty : ℝ) : ℂ) := by
    unfold eaInfty; rw [← hz0_def]; push_cast; ring
  rw [hval] at h1
  exact h1

/-- **Uniform boundedness of `eaHat` on `{Re ζ ≥ 0}`** (`spinnotes:K1`(1)). -/
theorem eaHat_bdd : ∃ C : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.re → ‖eaHat ζ‖ ≤ C := by
  have hball : Metric.ball ((eaInfty : ℝ) : ℂ) 1 ∈ 𝓝 ((eaInfty : ℝ) : ℂ) :=
    Metric.ball_mem_nhds _ one_pos
  have hev := eaHat_tendsto_infty.eventually hball
  rw [Filter.eventually_inf_principal, Filter.eventually_comap] at hev
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
  set S_bd := {ζ : ℂ | 0 ≤ ζ.re} ∩ Metric.closedBall (0 : ℂ) (max R 0)
  have hS_compact : IsCompact S_bd :=
    (isCompact_closedBall (0 : ℂ) (max R 0)).inter_left (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨C₁, hC₁⟩ := hS_compact.exists_bound_of_continuousOn
    (eaHat_continuousOn.mono inter_subset_left)
  refine ⟨max C₁ (‖((eaInfty : ℝ) : ℂ)‖ + 1), fun ζ hζ => ?_⟩
  by_cases hle : ‖ζ‖ ≤ max R 0
  · exact (hC₁ ζ ⟨hζ, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩).trans
      (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hgt : R ≤ ‖ζ‖ := le_trans (le_max_left R 0) (not_le.mp hle).le
    have hdist : dist (eaHat ζ) ((eaInfty : ℝ) : ℂ) < 1 := hR ‖ζ‖ hgt ζ rfl hζ
    rw [dist_eq_norm] at hdist
    have htri := norm_sub_norm_le (eaHat ζ) ((eaInfty : ℝ) : ℂ)
    linarith

lemma eaHat_imag_re_even (t : ℝ) :
    (eaHat (-Complex.I * ((-t : ℝ) : ℂ))).re = (eaHat (-Complex.I * (t : ℂ))).re := by
  have hconj := eaHat_conj (ζ := -Complex.I * (t : ℂ)) (by simp)
  have heq : starRingEnd ℂ (-Complex.I * (t : ℂ)) = -Complex.I * ((-t : ℝ) : ℂ) := by simp
  rw [heq] at hconj
  rw [hconj, Complex.conj_re]

lemma eaHat_imag_re_pos (hk : K1PosHyp) {t : ℝ} (ht : |t| ≠ 1) :
    0 < (eaHat (-Complex.I * (t : ℂ))).re := by
  have hnonneg : ∀ s : ℝ, 0 ≤ s → s ≠ 1 → 0 < (eaHat (-Complex.I * (s : ℂ))).re := by
    intro s hs0 hs1
    rcases lt_or_gt_of_ne hs1 with hlt | hgt
    · unfold eaHat
      rw [FStarHat_slit_Ico hs0 hlt]
      exact hk.1 s ⟨hs0, hlt⟩
    · have hs_pos : 0 < s := by linarith
      have hs_inv0 : 0 < s⁻¹ := inv_pos.mpr hs_pos
      have hs_inv1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      have harg : -Complex.I * (s : ℂ) = -Complex.I / ((s⁻¹ : ℝ) : ℂ) := by
        push_cast; rw [div_inv_eq_mul]
      rw [harg]
      unfold eaHat
      rw [FStarHat_edge hs_inv0 hs_inv1]
      exact hk.2.2.1 s⁻¹ ⟨hs_inv0, hs_inv1⟩
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    exact hnonneg t h ht
  · rw [abs_of_nonpos h] at ht
    have hev := eaHat_imag_re_even (-t)
    rw [neg_neg] at hev
    rw [hev]
    exact hnonneg (-t) (by linarith) ht

lemma eaHat_imag_re_nonneg (hk : K1PosHyp) (t : ℝ) :
    0 ≤ (eaHat (-Complex.I * (t : ℂ))).re := by
  by_cases ht : |t| = 1
  · rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl
    · simp [eaHat_neg_I]
    · simp [eaHat_I]
  · exact (eaHat_imag_re_pos hk ht).le

/-- **Positivity of `Re e_a` on `{Re ζ > 0}`** (`spinnotes:K1`(1)):
proved from `rhp_poisson_re` using `eaHat_continuousOn`, `eaHat_differentiableOn`, `eaHat_bdd`,
and the boundary positivity `K1PosHyp` (`SpinZEnclosures.k1_pos`). -/
theorem eaHat_re_pos (hk : K1PosHyp) {ζ : ℂ} (hζ : 0 < ζ.re) : 0 < (eaHat ζ).re := by
  obtain ⟨C, hC⟩ := eaHat_bdd
  rw [rhp_poisson_re eaHat_continuousOn eaHat_differentiableOn hC hζ]
  set f : ℝ → ℝ := fun t => poissonKernel (-ζ.im) ζ.re t * (eaHat (-Complex.I * (t : ℂ))).re
  have hcont : Continuous f := by
    have h1 : Continuous (fun t : ℝ => eaHat (-Complex.I * (t : ℂ))) :=
      eaHat_continuousOn.comp_continuous (continuous_const.mul Complex.continuous_ofReal)
        (fun t => by simp)
    exact (continuous_poissonKernel (-ζ.im) hζ).mul (Complex.continuous_re.comp h1)
  have hint : Integrable f := by
    refine Integrable.mono' ((integrable_poissonKernel (-ζ.im) hζ).mul_const C)
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    dsimp only [f]
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_nonneg hζ.le t)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hC _ (by simp)))
      (poissonKernel_nonneg hζ.le t)
  have hnonneg : ∀ t : ℝ, 0 ≤ f t := fun t =>
    mul_nonneg (poissonKernel_nonneg hζ.le t) (eaHat_imag_re_nonneg hk t)
  have hf0 : f 0 ≠ 0 := by
    have hpk : 0 < poissonKernel (-ζ.im) ζ.re 0 := by
      unfold poissonKernel
      exact div_pos hζ (mul_pos Real.pi_pos (by positivity))
    have he0 : 0 < (eaHat (-Complex.I * ((0 : ℝ) : ℂ))).re :=
      eaHat_imag_re_pos hk (by norm_num)
    exact (mul_pos hpk he0).ne'
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint hnonneg hf0

/-- **`|w(ζ)| < 1` on `{Re ζ > 0}`** (`spinnotes:K1`(1)). -/
theorem norm_p4DataHat_w_lt_one (hk : K1PosHyp) {ζ : ℂ} (hζ : 0 < ζ.re) :
    ‖(p4DataHat ζ).w‖ < 1 := by
  simp only [p4DataHat, Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
  linarith [eaHat_re_pos hk hζ]

/-- **`|w(ζ)| < 1` on `{Re ζ ≥ 0} \ {±i}`** (`spinnotes:K1`(1)–(2)). -/
theorem norm_p4DataHat_w_lt_one_closed (hk : K1PosHyp) {ζ : ℂ} (hζ : 0 ≤ ζ.re)
    (hI1 : ζ ≠ -Complex.I) (hI2 : ζ ≠ Complex.I) :
    ‖(p4DataHat ζ).w‖ < 1 := by
  simp only [p4DataHat, Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
  rcases eq_or_lt_of_le hζ with h0 | hpos
  · have hζ_eq : ζ = -Complex.I * ((-ζ.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [← h0]
    have hne1 : |-ζ.im| ≠ 1 := by
      intro habs
      rw [abs_neg] at habs
      rcases eq_or_eq_neg_of_abs_eq habs with him1 | him1
      · exact hI2 (Complex.ext (by simp [← h0]) (by simp [him1]))
      · exact hI1 (Complex.ext (by simp [← h0]) (by simp [him1]))
    rw [hζ_eq]
    linarith [eaHat_imag_re_pos hk hne1]
  · linarith [eaHat_re_pos hk hpos]

/-- **`|q_*(ζ)| ≤ 1` on `{Re ζ ≥ 0}`** (`spinnotes:K1`(1)–(2)). -/
theorem norm_p4DataHat_qs_le_one {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    ‖(p4DataHat ζ).qs‖ ≤ 1 := by
  simp only [p4DataHat, Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
  linarith [FStarHat_re_nonneg hζ]

/-! #### Holomorphy and real-symmetry of all `p4DataHat` fields and `h_4` -/

lemma p4DataHat_fields_differentiableOn :
    DifferentiableOn ℂ (fun ζ => (p4DataHat ζ).g1) {ζ : ℂ | 0 < ζ.re} ∧
    DifferentiableOn ℂ (fun ζ => (p4DataHat ζ).A4) {ζ : ℂ | 0 < ζ.re} ∧
    DifferentiableOn ℂ (fun ζ => (p4DataHat ζ).w) {ζ : ℂ | 0 < ζ.re} ∧
    DifferentiableOn ℂ (fun ζ => (p4DataHat ζ).g2) {ζ : ℂ | 0 < ζ.re} ∧
    DifferentiableOn ℂ (fun ζ => (p4DataHat ζ).g3) {ζ : ℂ | 0 < ζ.re} ∧
    DifferentiableOn ℂ (fun ζ => (p4DataHat ζ).qs) {ζ : ℂ | 0 < ζ.re} := by
  have hopen : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg1 : DifferentiableOn ℂ (fun ζ => (p4DataHat ζ).g1) {ζ : ℂ | 0 < ζ.re} := by
    intro ζ hζ
    have h1 := bCothHat_differentiableOn.differentiableAt (hopen.mem_nhds hζ)
    have h2 := FStarHat_differentiableOn.differentiableAt (hopen.mem_nhds hζ)
    show DifferentiableWithinAt ℂ g1Hat _ ζ
    unfold g1Hat
    exact (((h1.const_mul _).sub_const 2).mul h2.cexp).differentiableWithinAt
  have hA4 : DifferentiableOn ℂ (fun ζ => (p4DataHat ζ).A4) {ζ : ℂ | 0 < ζ.re} := by
    intro ζ hζ
    have hF := FStarHat_differentiableOn.differentiableAt (hopen.mem_nhds hζ)
    have hz : DifferentiableAt ℂ (fun w => 1 - Complex.exp (-FStarHat w)) ζ :=
      (differentiableAt_const _).sub hF.neg.cexp
    have hcs := csqrt_differentiableAt hz (Or.inl (one_sub_exp_neg_FStarHat_re_pos hζ))
    have hB := BC_differentiableAt hζ.le
    have hτ := differentiableAt_tau (add_one_ne_zero_of_re_nonneg hζ.le)
    show DifferentiableWithinAt ℂ (fun w => BC w ^ 6 * 13 * (1 - Complex.exp (-FStarHat w)) *
      (1 + (1 / 4) * csqrt (1 - Complex.exp (-FStarHat w)) * tauC w)) _ ζ
    exact ((((hB.pow 6).mul_const 13).mul hz).mul
      ((differentiableAt_const 1).add ((hcs.const_mul _).mul hτ))).differentiableWithinAt
  have hw : DifferentiableOn ℂ (fun ζ => (p4DataHat ζ).w) {ζ : ℂ | 0 < ζ.re} := by
    intro ζ hζ
    have he := eaHat_differentiableOn.differentiableAt (hopen.mem_nhds hζ)
    exact he.neg.cexp.differentiableWithinAt
  have hg_poly : ∀ c : Fin 5 → ℝ, DifferentiableOn ℂ
      (fun ζ => BC ζ ^ 3 * (1 - Complex.exp (-FStarHat ζ)) ^ 2 * pOmB c (tauC ζ) (BC ζ))
      {ζ : ℂ | 0 < ζ.re} := by
    intro c ζ hζ
    have hF := FStarHat_differentiableOn.differentiableAt (hopen.mem_nhds hζ)
    have hz : DifferentiableAt ℂ (fun w => 1 - Complex.exp (-FStarHat w)) ζ :=
      (differentiableAt_const _).sub hF.neg.cexp
    have hB := BC_differentiableAt hζ.le
    have hτ := differentiableAt_tau (add_one_ne_zero_of_re_nonneg hζ.le)
    have hp : DifferentiableAt ℂ (fun w => pOmB c (tauC w) (BC w)) ζ := by
      unfold pOmB
      exact ((differentiableAt_const _).add (hτ.const_mul _)).add
        (((differentiableAt_const 1).sub hB).mul
          (((differentiableAt_const _).add (hτ.const_mul _)).add ((hτ.pow 2).const_mul _)))
    exact (((hB.pow 3).mul (hz.pow 2)).mul hp).differentiableWithinAt
  have hqs : DifferentiableOn ℂ (fun ζ => (p4DataHat ζ).qs) {ζ : ℂ | 0 < ζ.re} := by
    intro ζ hζ
    exact (FStarHat_differentiableOn.differentiableAt (hopen.mem_nhds hζ)).neg.cexp.differentiableWithinAt
  exact ⟨hg1, hA4, hw, hg_poly p2Tuple, hg_poly p3Tuple, hqs⟩

/-- **Holomorphy of `h_4(ζ) = P_4(q_*(ζ); ζ)` on `{Re ζ > 0}`** (`spinnotes:K1`(1)–(2)). -/
theorem h4Hat_differentiableOn (hk : K1PosHyp) :
    DifferentiableOn ℂ (fun ζ => (p4DataHat ζ).h) {ζ : ℂ | 0 < ζ.re} := by
  obtain ⟨hg1, hA4, hw, hg2, hg3, hqs⟩ := p4DataHat_fields_differentiableOn
  intro ζ hζ
  have hne : 1 - (p4DataHat ζ).w * (p4DataHat ζ).qs ≠ 0 := by
    have h := (p4DataHat ζ).w_mul_qs_ne_one (norm_p4DataHat_w_lt_one hk hζ)
      (norm_p4DataHat_qs_le_one hζ.le)
    exact sub_ne_zero.mpr h.symm
  have h1 := (hg1 ζ hζ).mul (hqs ζ hζ)
  have hnum := (hw ζ hζ).mul (hqs ζ hζ)
  have hden := (differentiableWithinAt_const (1 : ℂ)).sub hnum
  have hA := (hA4 ζ hζ).mul ((hnum.div hden hne).sub (hnum.div (hden.pow 2) (pow_ne_zero 2 hne)))
  have h2 := (hg2 ζ hζ).mul (((hqs ζ hζ).pow 2).sub
    (((differentiableWithinAt_const (2 : ℂ)).mul (hqs ζ hζ)).mul (hqs ζ hζ)))
  have h3 := (hg3 ζ hζ).mul (((hqs ζ hζ).pow 3).sub
    (((differentiableWithinAt_const (3 : ℂ)).mul ((hqs ζ hζ).pow 2)).mul (hqs ζ hζ)))
  exact ((h1.add hA).add h2).add h3

lemma p4DataHat_conj_fields {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    (p4DataHat (starRingEnd ℂ ζ)).g1 = starRingEnd ℂ (p4DataHat ζ).g1 ∧
    (p4DataHat (starRingEnd ℂ ζ)).A4 = starRingEnd ℂ (p4DataHat ζ).A4 ∧
    (p4DataHat (starRingEnd ℂ ζ)).w = starRingEnd ℂ (p4DataHat ζ).w ∧
    (p4DataHat (starRingEnd ℂ ζ)).g2 = starRingEnd ℂ (p4DataHat ζ).g2 ∧
    (p4DataHat (starRingEnd ℂ ζ)).g3 = starRingEnd ℂ (p4DataHat ζ).g3 ∧
    (p4DataHat (starRingEnd ℂ ζ)).qs = starRingEnd ℂ (p4DataHat ζ).qs := by
  have hF := FStarHat_conj hζ
  have hbC := bCothHat_conj hζ
  have hea := eaHat_conj hζ
  have hz : 1 - Complex.exp (-FStarHat (starRingEnd ℂ ζ)) =
      starRingEnd ℂ (1 - Complex.exp (-FStarHat ζ)) := by
    rw [hF, map_sub, map_one, ← Complex.exp_conj, map_neg]
  have hcs : csqrt (1 - Complex.exp (-FStarHat (starRingEnd ℂ ζ))) =
      starRingEnd ℂ (csqrt (1 - Complex.exp (-FStarHat ζ))) := by
    rw [hz]; exact csqrt_conj_of_re_nonneg (one_sub_exp_neg_FStarHat_re_nonneg hζ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show g1Hat (starRingEnd ℂ ζ) = starRingEnd ℂ (g1Hat ζ)
    unfold g1Hat
    rw [hbC, hF, Complex.exp_conj]
    simp [map_mul, map_sub, map_ofNat]
  · show BC (starRingEnd ℂ ζ) ^ 6 * 13 * (1 - Complex.exp (-FStarHat (starRingEnd ℂ ζ))) *
        (1 + (1 / 4) * csqrt (1 - Complex.exp (-FStarHat (starRingEnd ℂ ζ))) * tauC (starRingEnd ℂ ζ)) =
      starRingEnd ℂ (p4DataHat ζ).A4
    dsimp only [p4DataHat]
    rw [BC_conj, tauC_conj, hcs, hz]
    simp [map_add, map_mul, map_pow, map_ofNat]
  · show Complex.exp (-eaHat (starRingEnd ℂ ζ)) = starRingEnd ℂ (Complex.exp (-eaHat ζ))
    rw [hea, ← map_neg, Complex.exp_conj]
  · show BC (starRingEnd ℂ ζ) ^ 3 * (1 - Complex.exp (-FStarHat (starRingEnd ℂ ζ))) ^ 2 *
        pOmB p2Tuple (tauC (starRingEnd ℂ ζ)) (BC (starRingEnd ℂ ζ)) = starRingEnd ℂ (p4DataHat ζ).g2
    dsimp only [p4DataHat]
    rw [BC_conj, tauC_conj, hz, pOmB_conj]
    simp only [map_mul, map_pow]
  · show BC (starRingEnd ℂ ζ) ^ 3 * (1 - Complex.exp (-FStarHat (starRingEnd ℂ ζ))) ^ 2 *
        pOmB p3Tuple (tauC (starRingEnd ℂ ζ)) (BC (starRingEnd ℂ ζ)) = starRingEnd ℂ (p4DataHat ζ).g3
    dsimp only [p4DataHat]
    rw [BC_conj, tauC_conj, hz, pOmB_conj]
    simp only [map_mul, map_pow]
  · show Complex.exp (-FStarHat (starRingEnd ℂ ζ)) = starRingEnd ℂ (Complex.exp (-FStarHat ζ))
    rw [hF, ← map_neg, Complex.exp_conj]

lemma p4DataHat_W_conj {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    (p4DataHat (starRingEnd ℂ ζ)).W = (p4DataHat ζ).W := by
  obtain ⟨hg1, hA4, hw, hg2, hg3, hqs⟩ := p4DataHat_conj_fields hζ
  unfold P4Data.W
  rw [hg1, hA4, hw, hg2, hg3, hqs]
  have h1 : 1 - (starRingEnd ℂ) (p4DataHat ζ).w * (starRingEnd ℂ) (p4DataHat ζ).qs =
      starRingEnd ℂ (1 - (p4DataHat ζ).w * (p4DataHat ζ).qs) := by
    simp [map_sub, map_mul]
  rw [h1]
  simp only [RCLike.norm_conj]

/-! ### Section 3: Generic Poisson-mass corner lower bound and corner bounds near `ζ = -i` -/

/-- **Generic right-half-plane Poisson-mass corner lower bound (`spinnotes:K1`, `eq:K11`):**
if `Ghat` is continuous and bounded on `{Re ζ ≥ 0}`, holomorphic on `{Re ζ > 0}`, with
`Re Ghat (-i t) ≥ 0` on `ℝ` and `Re Ghat (-i t) ≥ c / (1 + |log |t - 1||)^p` on `[1/2, 3/2] \ {1}`,
then for every `ζ` with `0 < ζ.re` and `‖ζ + i‖ ≤ 1/4`:
`Re Ghat ζ ≥ (c / (4 π 2^p)) / (1 + |log ‖ζ + i‖|)^p`. -/
theorem rhp_poisson_corner_lower {Ghat : ℂ → ℂ} {C c : ℝ} {p : ℕ}
    (hc : ContinuousOn Ghat {ζ : ℂ | 0 ≤ ζ.re})
    (hd : DifferentiableOn ℂ Ghat {ζ : ℂ | 0 < ζ.re})
    (hC : ∀ ζ : ℂ, 0 ≤ ζ.re → ‖Ghat ζ‖ ≤ C)
    (hnn : ∀ t : ℝ, 0 ≤ (Ghat (-Complex.I * (t : ℂ))).re)
    (hc_pos : 0 < c)
    (hbdy : ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 2), t ≠ 1 →
      c / (1 + |Real.log (|t - 1|)|) ^ p ≤ (Ghat (-Complex.I * (t : ℂ))).re)
    {ζ : ℂ} (hζ : 0 < ζ.re) (hr : ‖ζ + Complex.I‖ ≤ 1 / 4) :
    (c / (4 * π * 2 ^ p)) / (1 + |Real.log ‖ζ + Complex.I‖|) ^ p ≤ (Ghat ζ).re := by
  rw [rhp_poisson_re hc hd hC hζ]
  set x : ℝ := ζ.re with hx_def
  set s₀ : ℝ := -ζ.im with hs₀_def
  set r : ℝ := ‖ζ + Complex.I‖ with hr_def
  have hx_pos : 0 < x := hζ
  have hr_sq : x ^ 2 + (s₀ - 1) ^ 2 = r ^ 2 := by
    rw [hr_def, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, add_zero, hx_def, hs₀_def]
    ring
  have hx_le_r : x ≤ r := by
    have : x ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (s₀ - 1)]
    nlinarith [norm_nonneg (ζ + Complex.I)]
  have hs_le_r : |s₀ - 1| ≤ r := by
    have : (s₀ - 1) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg x]
    have h1 : |s₀ - 1| ^ 2 ≤ r ^ 2 := by simpa [sq_abs] using this
    nlinarith [abs_nonneg (s₀ - 1), norm_nonneg (ζ + Complex.I)]
  have hr_pos : 0 < r := lt_of_lt_of_le hx_pos hx_le_r
  set a : ℝ := if 1 ≤ s₀ then s₀ + x / 2 else s₀ - x with ha_def
  set b : ℝ := if 1 ≤ s₀ then s₀ + x else s₀ - x / 2 with hb_def
  have hab : a ≤ b := by
    by_cases h1 : 1 ≤ s₀ <;> simp [ha_def, hb_def, h1] <;> linarith
  have hba : b - a = x / 2 := by
    by_cases h1 : 1 ≤ s₀ <;> simp [ha_def, hb_def, h1] <;> ring
  set f : ℝ → ℝ := fun t => poissonKernel s₀ x t * (Ghat (-Complex.I * (t : ℂ))).re with hf_def
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun t : ℝ => Ghat (-Complex.I * (t : ℂ))) :=
      hc.comp_continuous (continuous_const.mul Complex.continuous_ofReal) (fun t => by simp)
    exact (continuous_poissonKernel s₀ hx_pos).mul (Complex.continuous_re.comp h1)
  have hf_int : Integrable f := by
    refine Integrable.mono' ((integrable_poissonKernel s₀ hx_pos).mul_const C)
      hf_cont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    dsimp only [f]
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_nonneg hx_pos.le t)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hC _ (by simp)))
      (poissonKernel_nonneg hx_pos.le t)
  have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun t => mul_nonneg (poissonKernel_nonneg hx_pos.le t) (hnn t)
  set M : ℝ := (1 / (2 * π * x)) * (c / (2 * (1 + |Real.log r|)) ^ p) with hM_def
  have hf_ge : ∀ t ∈ Icc a b, M ≤ f t := by
    intro t ht
    have hts : |t - s₀| ≤ x := by
      by_cases h1 : 1 ≤ s₀
      · simp only [ha_def, hb_def, h1, ↓reduceIte, mem_Icc] at ht
        rw [abs_le]; constructor <;> linarith
      · simp only [ha_def, hb_def, h1, ↓reduceIte, mem_Icc] at ht
        rw [abs_le]; constructor <;> linarith
    have hpk : 1 / (2 * π * x) ≤ poissonKernel s₀ x t := by
      unfold poissonKernel
      have hsq_le : (t - s₀) ^ 2 ≤ x ^ 2 := by
        have : |t - s₀| ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hts 2
        simpa [sq_abs] using this
      have hden_pos : 0 < π * (x ^ 2 + (t - s₀) ^ 2) := by positivity
      have hden_le : π * (x ^ 2 + (t - s₀) ^ 2) ≤ π * (2 * x ^ 2) := by nlinarith [Real.pi_pos]
      calc 1 / (2 * π * x) = x / (π * (2 * x ^ 2)) := by field_simp [hx_pos.ne', Real.pi_ne_zero]
        _ ≤ x / (π * (x ^ 2 + (t - s₀) ^ 2)) :=
            div_le_div_of_nonneg_left hx_pos.le hden_pos hden_le
        _ = x / (π * ((t - s₀) ^ 2 + x ^ 2)) := by ring
    have ht_dist : r / 2 ≤ |t - 1| ∧ |t - 1| ≤ 2 * r := by
      by_cases h1 : 1 ≤ s₀
      · simp only [ha_def, hb_def, h1, ↓reduceIte, mem_Icc] at ht
        have hpos_t : 0 ≤ t - 1 := by linarith
        rw [abs_of_nonneg hpos_t]
        have hs0 : 0 ≤ s₀ - 1 := by linarith
        have hs_upper : s₀ - 1 ≤ r := by rwa [abs_of_nonneg hs0] at hs_le_r
        constructor
        · have h4 : r ^ 2 ≤ 4 * ((s₀ - 1) + x / 2) ^ 2 := by nlinarith
          have h5 : (r / 2) ^ 2 ≤ (t - 1) ^ 2 := by nlinarith
          nlinarith
        · linarith
      · push Not at h1
        simp only [ha_def, hb_def, not_le.mpr h1, ↓reduceIte, mem_Icc] at ht
        have hneg_t : t - 1 ≤ 0 := by linarith
        rw [abs_of_nonpos hneg_t]
        have hs0 : 0 ≤ 1 - s₀ := by linarith
        have hs_upper : 1 - s₀ ≤ r := by
          have : |s₀ - 1| = 1 - s₀ := by rw [abs_of_nonpos (by linarith)]; ring
          rwa [this] at hs_le_r
        constructor
        · have h4 : r ^ 2 ≤ 4 * ((1 - s₀) + x / 2) ^ 2 := by nlinarith
          have h5 : (r / 2) ^ 2 ≤ (1 - t) ^ 2 := by nlinarith
          nlinarith
        · linarith
    have ht_mem : t ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
      have habs : |t - 1| ≤ 1 / 2 := ht_dist.2.trans (by linarith)
      rw [abs_le] at habs
      exact ⟨by linarith, by linarith⟩
    have ht_ne : t ≠ 1 := by
      intro h
      rw [h, sub_self, abs_zero] at ht_dist
      linarith
    have hlog_le : 1 + |Real.log (|t - 1|)| ≤ 2 * (1 + |Real.log r|) := by
      have ht_pos : 0 < |t - 1| := by linarith [ht_dist.1]
      have ht_lt1 : |t - 1| ≤ 1 := ht_dist.2.trans (by linarith)
      have hlog_t_np : Real.log |t - 1| ≤ 0 := Real.log_nonpos ht_pos.le ht_lt1
      have hlog_r_np : Real.log r ≤ 0 := Real.log_nonpos hr_pos.le (by linarith)
      rw [abs_of_nonpos hlog_t_np, abs_of_nonpos hlog_r_np]
      have hmono : Real.log (r / 2) ≤ Real.log |t - 1| := Real.log_le_log (by positivity) ht_dist.1
      rw [Real.log_div hr_pos.ne' two_ne_zero] at hmono
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hpow_le : (1 + |Real.log (|t - 1|)|) ^ p ≤ (2 * (1 + |Real.log r|)) ^ p :=
      pow_le_pow_left₀ (by positivity) hlog_le p
    have hg_ge : c / (2 * (1 + |Real.log r|)) ^ p ≤ (Ghat (-Complex.I * (t : ℂ))).re :=
      (div_le_div_of_nonneg_left hc_pos.le (by positivity) hpow_le).trans (hbdy t ht_mem ht_ne)
    exact mul_le_mul hpk hg_ge (by positivity) (poissonKernel_nonneg hx_pos.le t)
  have h1 : (∫ t in Icc a b, M) ≤ ∫ t in Icc a b, f t := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hf_int.integrableOn measurableSet_Icc hf_ge
  have h2 : (∫ t in Icc a b, f t) ≤ ∫ t : ℝ, f t :=
    setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)
  have hconst : (∫ _ in Icc a b, M) = (b - a) * M := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
  have hcalc : (b - a) * M = (c / (4 * π * 2 ^ p)) / (1 + |Real.log r|) ^ p := by
    rw [hba, hM_def, mul_pow]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hx0 : x ≠ 0 := hx_pos.ne'
    have hL0 : (1 + |Real.log r|) ^ p ≠ 0 := by positivity
    have h2p : (2 : ℝ) ^ p ≠ 0 := by positivity
    field_simp [hpi, hx0, hL0, h2p]
    norm_num
  linarith [h1.trans h2]

/-! #### Boundary log bounds for `slitX 1`, `edgeU0`, `Re FStarHat`, and `Re eaHat` near `t = 1` -/

lemma arsinh_le_log_three_mul {y : ℝ} (hy : 1 ≤ y) : Real.arsinh y ≤ Real.log (3 * y) := by
  unfold Real.arsinh
  refine Real.log_le_log (by positivity) ?_
  have hsq : √(1 + y ^ 2) ≤ 2 * y := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  linarith

lemma log_six_le_three : Real.log 6 ≤ 3 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (6 : ℝ) ≤ Real.exp 3 := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1 3]
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2

lemma log_nine_le_four : Real.log 9 ≤ 4 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (9 : ℝ) ≤ Real.exp 4 := by
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1 4]
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2

lemma slitX_one_le_corner {v : ℝ} (hv0 : 1 / 2 ≤ v) (hv1 : v < 1) :
    slitX 1 v ≤ 1 + |Real.log (|v - 1|)| := by
  have h1mv : 0 < 1 - v := by linarith
  have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith
  set y : ℝ := √((1 + v ^ 2) / (1 - v ^ 2)) with hy_def
  have hy1 : 1 ≤ y := by
    rw [hy_def, Real.one_le_sqrt, one_le_div h1mv2]
    nlinarith
  have hy_le : y ≤ 2 / (1 - v) := by
    rw [hy_def, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, div_le_div_iff₀ h1mv2 (by positivity)]
    have : 1 - v ^ 2 = (1 - v) * (1 + v) := by ring
    rw [this]
    nlinarith
  have hars : Real.arsinh y ≤ Real.log (6 / (1 - v)) := by
    refine (arsinh_le_log_three_mul hy1).trans (Real.log_le_log (by positivity) ?_)
    linarith [show 3 * (2 / (1 - v)) = 6 / (1 - v) by ring]
  have habs_eq : |v - 1| = 1 - v := by rw [abs_of_nonpos (by linarith)]; ring
  have hlog_np : Real.log (1 - v) ≤ 0 := Real.log_nonpos h1mv.le (by linarith)
  have hlog_split : Real.log (6 / (1 - v)) = Real.log 6 + |Real.log (|v - 1|)| := by
    rw [Real.log_div (by norm_num) h1mv.ne', habs_eq, abs_of_nonpos hlog_np]; ring
  unfold slitX
  rw [← hy_def]
  have hpi : 3 < π := Real.pi_gt_three
  calc Real.arsinh y / π
      ≤ (Real.log 6 + |Real.log (|v - 1|)|) / π :=
        div_le_div_of_nonneg_right (hlog_split ▸ hars) Real.pi_pos.le
    _ ≤ (3 + |Real.log (|v - 1|)|) / π :=
        div_le_div_of_nonneg_right (by linarith [log_six_le_three]) Real.pi_pos.le
    _ ≤ 1 + |Real.log (|v - 1|)| := by
        rw [div_le_iff₀ Real.pi_pos]
        nlinarith [abs_nonneg (Real.log (|v - 1|))]

lemma edgeU0_inv_le_corner {t : ℝ} (ht1 : 1 < t) (ht2 : t ≤ 3 / 2) :
    edgeU0 t⁻¹ ≤ 2 * (1 + |Real.log (|t - 1|)|) := by
  have ht_pos : 0 < t := by linarith
  set s : ℝ := t⁻¹ with hs_def
  have hs_lo : 2 / 3 ≤ s := by
    rw [hs_def, le_inv_comm₀ (by norm_num) ht_pos]; linarith
  have hs_lt1 : s < 1 := inv_lt_one_of_one_lt₀ ht1
  have h1ms : 0 < 1 - s := by linarith
  have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith
  set y : ℝ := √2 * s / √(1 - s ^ 2) with hy_def
  have hy1 : 1 ≤ y := by
    rw [hy_def, one_le_div (Real.sqrt_pos.mpr h1ms2)]
    have hsq : 1 - s ^ 2 ≤ (√2 * s) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have h1ms_ge : 2 / 3 * (t - 1) ≤ 1 - s := by
    have : 1 - s = (t - 1) / t := by rw [hs_def]; field_simp [ht_pos.ne']
    rw [this, le_div_iff₀ ht_pos]; nlinarith
  have hy_le : y ≤ 3 / (t - 1) := by
    have hsq : y ^ 2 ≤ (3 / (t - 1)) ^ 2 := by
      rw [hy_def, div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt h1ms2.le, div_pow,
        div_le_div_iff₀ h1ms2 (by positivity)]
      have h1 : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
      have h2 : 2 / 3 * (t - 1) ≤ 1 - s ^ 2 := by nlinarith
      nlinarith
    have hy_nn : 0 ≤ y := by positivity
    nlinarith [show (0 : ℝ) ≤ 3 / (t - 1) by positivity]
  have hars : Real.arsinh y ≤ Real.log (9 / (t - 1)) := by
    refine (arsinh_le_log_three_mul hy1).trans (Real.log_le_log (by positivity) ?_)
    linarith [show 3 * (3 / (t - 1)) = 9 / (t - 1) by ring]
  have habs_eq : |t - 1| = t - 1 := abs_of_pos (by linarith)
  have hlog_np : Real.log (t - 1) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hlog_split : Real.log (9 / (t - 1)) = Real.log 9 + |Real.log (|t - 1|)| := by
    rw [Real.log_div (by norm_num) (by linarith), habs_eq, abs_of_nonpos hlog_np]; ring
  unfold edgeU0
  rw [← hy_def]
  have hpi : 3 < π := Real.pi_gt_three
  calc Real.arsinh y / π
      ≤ (Real.log 9 + |Real.log (|t - 1|)|) / π :=
        div_le_div_of_nonneg_right (hlog_split ▸ hars) Real.pi_pos.le
    _ ≤ (4 + |Real.log (|t - 1|)|) / π :=
        div_le_div_of_nonneg_right (by linarith [log_nine_le_four]) Real.pi_pos.le
    _ ≤ 2 * (1 + |Real.log (|t - 1|)|) := by
        rw [div_le_iff₀ Real.pi_pos]
        nlinarith [abs_nonneg (Real.log (|t - 1|))]

lemma rStar_half_ge {u : ℝ} (hu : 0 ≤ u) :
    (min (Real.arsinh 1) π / 2) / (1 + u) ≤ rStar u / 2 := by
  have hch_ge1 : 1 ≤ Real.cosh (π * u) := Real.one_le_cosh _
  have hch_ge_sh : Real.sinh (π * u) ≤ Real.cosh (π * u) := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(π * u))]
  have ha1 : Real.arsinh 1 ≤ Real.arsinh (Real.cosh (π * u)) :=
    Real.arsinh_strictMono.monotone hch_ge1
  have ha2 : π * u ≤ Real.arsinh (Real.cosh (π * u)) := by
    have := Real.arsinh_strictMono.monotone hch_ge_sh
    rwa [Real.arsinh_sinh] at this
  set c0 : ℝ := min (Real.arsinh 1) π
  have hc0_pos : 0 < c0 := lt_min (arsinh_pos_of_pos one_pos) Real.pi_pos
  have hnum : c0 / 2 * (1 + u) ≤ Real.arsinh (Real.cosh (π * u)) := by
    have h1 : c0 ≤ Real.arsinh 1 := min_le_left _ _
    have h2 : c0 ≤ π := min_le_right _ _
    nlinarith
  have hden : u ^ 2 + 1 / 4 ≤ (1 + u) ^ 2 := by nlinarith
  have hr_eq : rStar u / 2 = Real.arsinh (Real.cosh (π * u)) / (u ^ 2 + 1 / 4) := by
    unfold rStar; ring
  rw [hr_eq]
  calc (c0 / 2) / (1 + u)
      = (c0 / 2 * (1 + u)) / (1 + u) ^ 2 := by field_simp [show (1 + u) ≠ 0 by linarith]
    _ ≤ Real.arsinh (Real.cosh (π * u)) / (1 + u) ^ 2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ Real.arsinh (Real.cosh (π * u)) / (u ^ 2 + 1 / 4) :=
        div_le_div_of_nonneg_left (by linarith [arsinh_pos_of_pos one_pos]) (by positivity) hden

lemma FStarHat_imag_re_corner_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 2), t ≠ 1 →
      c / (1 + |Real.log (|t - 1|)|) ≤ (FStarHat (-Complex.I * (t : ℂ))).re := by
  set c_edge : ℝ := min (Real.arsinh 1) π / 2 with hc_def
  have hc_pos : 0 < c_edge := div_pos (lt_min (arsinh_pos_of_pos one_pos) Real.pi_pos) two_pos
  refine ⟨min π (c_edge / 3), lt_min Real.pi_pos (by positivity), fun t ht hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ht0 : 0 < t := by linarith [ht.1]
    rw [FStarHat_slit_re ht0 hlt]
    have hx_pos : 0 < slitX 1 t := slitX_one_pos ht0 hlt
    have hx_le := slitX_one_le_corner ht.1 hlt
    calc min π (c_edge / 3) / (1 + |Real.log (|t - 1|)|)
        ≤ π / (1 + |Real.log (|t - 1|)|) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ π / slitX 1 t :=
          div_le_div_of_nonneg_left Real.pi_pos.le hx_pos hx_le
  · have ht_pos : 0 < t := by linarith
    have hs0 : 0 < t⁻¹ := inv_pos.mpr ht_pos
    have hs1 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have harg : -Complex.I * (t : ℂ) = -Complex.I / ((t⁻¹ : ℝ) : ℂ) := by
      push_cast; rw [div_inv_eq_mul]
    rw [harg, FStarHat_edge_re hs0 hs1]
    have hu_nn : 0 ≤ edgeU0 t⁻¹ := by
      unfold edgeU0
      exact div_nonneg (Real.arsinh_nonneg_iff.mpr (by positivity)) Real.pi_pos.le
    have hu_le := edgeU0_inv_le_corner hgt ht.2
    have h1u : 1 + edgeU0 t⁻¹ ≤ 3 * (1 + |Real.log (|t - 1|)|) := by
      linarith [abs_nonneg (Real.log (|t - 1|))]
    calc min π (c_edge / 3) / (1 + |Real.log (|t - 1|)|)
        ≤ (c_edge / 3) / (1 + |Real.log (|t - 1|)|) :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c_edge / (3 * (1 + |Real.log (|t - 1|)|)) := by rw [div_div]
      _ ≤ c_edge / (1 + edgeU0 t⁻¹) :=
          div_le_div_of_nonneg_left hc_pos.le (by linarith) h1u
      _ ≤ rStar (edgeU0 t⁻¹) / 2 := rStar_half_ge hu_nn

/-- **Quantitative corner lower bound for `Re FStarHat`** near `ζ = -i` (`spinnotes:K1`, `eq:K11`):
`∃ c > 0, ∀ ζ, 0 < ζ.re → ‖ζ + i‖ ≤ 1/4 → c / (1 + |log ‖ζ + i‖|) ≤ Re FStarHat ζ`. -/
theorem FStarHat_re_corner_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ ζ : ℂ, 0 < ζ.re → ‖ζ + Complex.I‖ ≤ 1 / 4 →
      c / (1 + |Real.log ‖ζ + Complex.I‖|) ≤ (FStarHat ζ).re := by
  obtain ⟨C, hC⟩ := FStarHat_bdd
  obtain ⟨c0, hc0_pos, hc0⟩ := FStarHat_imag_re_corner_lower
  refine ⟨c0 / (4 * π * 2 ^ 1), by positivity, fun ζ hζ hr => ?_⟩
  simpa using rhp_poisson_corner_lower (p := 1) FStarHat_continuousOn FStarHat_differentiableOn hC
    FStarHat_imag_re_nonneg hc0_pos (by simpa using hc0) hζ hr

lemma eaHat_imag_re_corner_lower (hk : K1PosHyp) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 2), t ≠ 1 →
      c / (1 + |Real.log (|t - 1|)|) ^ 2 ≤ (eaHat (-Complex.I * (t : ℂ))).re := by
  obtain ⟨c_s, hc_s_pos, hc_s⟩ := hk.2.1
  obtain ⟨c_e, hc_e_pos, hc_e⟩ := hk.2.2.2
  -- Compact piece on the slit: `slitX 1 v < 6` forces `v ≤ v_cap < 1`
  set S6 : ℝ := Real.sinh (6 * π) with hS6_def
  have hS6_gt1 : 1 < S6 := by
    have h6 : 1 < 6 * π := by nlinarith [Real.pi_gt_three]
    have hsh : 1 < Real.sinh 1 := by
      rw [Real.sinh_eq]
      have h1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
      linarith
    exact hsh.trans (Real.sinh_strictMono h6)
  set v_cap : ℝ := 1 - 1 / (2 * S6 ^ 2) with hv_cap_def
  have hv_cap_lt1 : v_cap < 1 := by
    rw [hv_cap_def]; linarith [show (0 : ℝ) < 1 / (2 * S6 ^ 2) by positivity]
  have hv_cap_ge : 1 / 2 ≤ v_cap := by
    rw [hv_cap_def]
    have : 1 / (2 * S6 ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith
  have hcont_ea : Continuous (fun t : ℝ => (eaHat (-Complex.I * (t : ℂ))).re) :=
    Complex.continuous_re.comp
      (eaHat_continuousOn.comp_continuous (continuous_const.mul Complex.continuous_ofReal)
        (fun t => by simp))
  obtain ⟨v_min, hv_min_mem, hv_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hv_cap_ge) hcont_ea.continuousOn
  set m₁ : ℝ := (eaHat (-Complex.I * (v_min : ℂ))).re with hm₁_def
  have hm₁_pos : 0 < m₁ := by
    rw [hm₁_def]
    refine eaHat_imag_re_pos hk ?_
    rw [abs_of_pos (by linarith [hv_min_mem.1])]
    linarith [hv_min_mem.2, hv_cap_lt1]
  -- Compact piece on the edge: `edgeU0 (t⁻¹) < 10` forces `t ≥ t_cap > 1`
  set S10 : ℝ := Real.sinh (10 * π) with hS10_def
  have hS10_gt2 : 2 < S10 := by
    have h10 : 2 < 10 * π := by nlinarith [Real.pi_gt_three]
    have hsh : 2 < Real.sinh 2 := by
      rw [Real.sinh_eq]
      have h1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (6 : ℝ) < Real.exp 2 := by
        have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith
      have h3 : Real.exp (-2) < 1 := by
        rw [Real.exp_neg, inv_lt_one_iff₀]; right; linarith
      linarith
    exact hsh.trans (Real.sinh_strictMono h10)
  set t_cap : ℝ := 1 + 1 / (4 * S10 ^ 2) with ht_cap_def
  have ht_cap_gt1 : 1 < t_cap := by
    rw [ht_cap_def]; linarith [show (0 : ℝ) < 1 / (4 * S10 ^ 2) by positivity]
  have ht_cap_le : t_cap ≤ 3 / 2 := by
    rw [ht_cap_def]
    have : 1 / (4 * S10 ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith
  obtain ⟨t_min, ht_min_mem, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht_cap_le) hcont_ea.continuousOn
  set m₂ : ℝ := (eaHat (-Complex.I * (t_min : ℂ))).re with hm₂_def
  have hm₂_pos : 0 < m₂ := by
    rw [hm₂_def]
    refine eaHat_imag_re_pos hk ?_
    rw [abs_of_pos (by linarith [ht_min_mem.1])]
    linarith [ht_min_mem.1, ht_cap_gt1]
  set c_all : ℝ := min (min m₁ c_s) (min m₂ (c_e / 4)) with hc_all_def
  have hc_all_pos : 0 < c_all := by
    rw [hc_all_def]; positivity
  refine ⟨c_all, hc_all_pos, fun t ht hne => ?_⟩
  have hL1 : 1 ≤ 1 + |Real.log (|t - 1|)| := by linarith [abs_nonneg (Real.log (|t - 1|))]
  have hL2 : 1 ≤ (1 + |Real.log (|t - 1|)|) ^ 2 := by nlinarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hx6 : 6 ≤ slitX 1 t
    · have h1 := hc_s t ⟨by linarith [ht.1], hlt⟩ hx6
      have hEq : eaHat (-Complex.I * (t : ℂ)) = eaOf (-Complex.I * (t : ℂ)) (slitFStar t) := by
        unfold eaHat; rw [FStarHat_slit_Ico (by linarith [ht.1]) hlt]
      rw [hEq]
      have hx_pos : 0 < slitX 1 t := by linarith
      have hx_le := slitX_one_le_corner ht.1 hlt
      calc c_all / (1 + |Real.log (|t - 1|)|) ^ 2
          ≤ c_s / (1 + |Real.log (|t - 1|)|) ^ 2 :=
            div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by positivity)
        _ ≤ c_s / slitX 1 t ^ 2 :=
            div_le_div_of_nonneg_left hc_s_pos.le (by positivity)
              (pow_le_pow_left₀ hx_pos.le hx_le 2)
        _ ≤ (eaOf (-Complex.I * (t : ℂ)) (slitFStar t)).re := h1
    · push Not at hx6
      have ht_le_cap : t ≤ v_cap := by
        have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
        have hsh_lt : Real.sinh (π * slitX 1 t) ≤ S6 :=
          Real.sinh_strictMono.monotone (by nlinarith [Real.pi_pos])
        have hsh_eq : Real.sinh (π * slitX 1 t) ^ 2 = (1 + t ^ 2) / (1 - t ^ 2) := by
          rw [sinh_slitX, Real.sq_sqrt (by positivity)]
        have hsq_le : (1 + t ^ 2) / (1 - t ^ 2) ≤ S6 ^ 2 := by
          rw [← hsh_eq]
          exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by
            have := slitX_one_pos (by linarith [ht.1]) hlt; positivity)) hsh_lt 2
        have h1 : 1 ≤ S6 ^ 2 * (1 - t ^ 2) := by
          have := (div_le_iff₀ h1mt2).mp hsq_le
          nlinarith
        have h2 : 1 - t ^ 2 ≤ 2 * (1 - t) := by nlinarith [ht.1]
        have h3 : 1 / (2 * S6 ^ 2) ≤ 1 - t := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        rw [hv_cap_def]; linarith
      have hm_le : m₁ ≤ (eaHat (-Complex.I * (t : ℂ))).re := hv_min ⟨ht.1, ht_le_cap⟩
      calc c_all / (1 + |Real.log (|t - 1|)|) ^ 2
          ≤ c_all := div_le_self hc_all_pos.le hL2
        _ ≤ m₁ := (min_le_left _ _).trans (min_le_left _ _)
        _ ≤ (eaHat (-Complex.I * (t : ℂ))).re := hm_le
  · have ht_pos : 0 < t := by linarith
    have hs0 : 0 < t⁻¹ := inv_pos.mpr ht_pos
    have hs1 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    by_cases hu10 : 10 ≤ edgeU0 t⁻¹
    · have h1 := hc_e t⁻¹ ⟨hs0, hs1⟩ hu10
      have harg : -Complex.I * (t : ℂ) = -Complex.I / ((t⁻¹ : ℝ) : ℂ) := by
        push_cast; rw [div_inv_eq_mul]
      have hEq : eaHat (-Complex.I * (t : ℂ)) = eaOf (-Complex.I / ((t⁻¹ : ℝ) : ℂ)) (edgeFStar t⁻¹) := by
        rw [harg]; unfold eaHat; rw [FStarHat_edge hs0 hs1]
      rw [hEq]
      have hu_pos : 0 < edgeU0 t⁻¹ := by linarith
      have hu_le := edgeU0_inv_le_corner hgt ht.2
      calc c_all / (1 + |Real.log (|t - 1|)|) ^ 2
          ≤ (c_e / 4) / (1 + |Real.log (|t - 1|)|) ^ 2 :=
            div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
        _ = c_e / (2 * (1 + |Real.log (|t - 1|)|)) ^ 2 := by
            rw [mul_pow, div_div]; norm_num
        _ ≤ c_e / edgeU0 t⁻¹ ^ 2 :=
            div_le_div_of_nonneg_left hc_e_pos.le (by positivity)
              (pow_le_pow_left₀ hu_pos.le hu_le 2)
        _ ≤ (eaOf (-Complex.I / ((t⁻¹ : ℝ) : ℂ)) (edgeFStar t⁻¹)).re := h1
    · push Not at hu10
      have ht_ge_cap : t_cap ≤ t := by
        set s : ℝ := t⁻¹
        have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith
        have hsh_lt : Real.sinh (π * edgeU0 s) ≤ S10 :=
          Real.sinh_strictMono.monotone (by nlinarith [Real.pi_pos])
        have hsh_eq : Real.sinh (π * edgeU0 s) = √2 * s / √(1 - s ^ 2) := by
          unfold edgeU0; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
        have hsq_le : 2 * s ^ 2 / (1 - s ^ 2) ≤ S10 ^ 2 := by
          have h1 : (√2 * s / √(1 - s ^ 2)) ^ 2 ≤ S10 ^ 2 := by
            rw [← hsh_eq]
            exact pow_le_pow_left₀ (by rw [hsh_eq]; positivity) hsh_lt 2
          rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt h1ms2.le] at h1
          exact h1
        have h1 : 2 * s ^ 2 ≤ S10 ^ 2 * (1 - s ^ 2) := (div_le_iff₀ h1ms2).mp hsq_le
        have hs_ge : 2 / 3 ≤ s := by
          rw [le_inv_comm₀ (by norm_num) ht_pos]; linarith [ht.2]
        have h2 : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
        have h3 : 1 - s = (t - 1) / t := by
          show 1 - t⁻¹ = (t - 1) / t
          field_simp [ht_pos.ne']
        have h4 : 1 - s ^ 2 ≤ 2 * (t - 1) := by
          rw [h2, h3]
          have hdiv : (t - 1) / t ≤ t - 1 := div_le_self (by linarith) hgt.le
          have hs1' : 1 + s ≤ 2 := by linarith
          have ht1' : 0 ≤ (t - 1) / t := div_nonneg (by linarith) ht_pos.le
          calc (t - 1) / t * (1 + s) ≤ (t - 1) * 2 :=
                mul_le_mul hdiv hs1' (by linarith) (by linarith)
            _ = 2 * (t - 1) := by ring
        have h5 : 1 / 2 ≤ 2 * s ^ 2 := by
          have hs_sq : (2 / 3 : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hs_ge 2
          linarith
        have hS10_sq_pos : 0 < S10 ^ 2 := sq_pos_of_pos (by linarith)
        have h6a : 1 / 2 ≤ S10 ^ 2 * (2 * (t - 1)) :=
          h5.trans (h1.trans (mul_le_mul_of_nonneg_left h4 hS10_sq_pos.le))
        have h6 : 1 / (4 * S10 ^ 2) ≤ t - 1 := by
          rw [div_le_iff₀ (by linarith : 0 < 4 * S10 ^ 2)]
          linarith
        rw [ht_cap_def]; linarith
      have hm_le : m₂ ≤ (eaHat (-Complex.I * (t : ℂ))).re := ht_min ⟨ht_ge_cap, ht.2⟩
      calc c_all / (1 + |Real.log (|t - 1|)|) ^ 2
          ≤ c_all := div_le_self hc_all_pos.le hL2
        _ ≤ m₂ := (min_le_right _ _).trans (min_le_left _ _)
        _ ≤ (eaHat (-Complex.I * (t : ℂ))).re := hm_le

/-- **Quantitative corner lower bound for `Re eaHat`** near `ζ = -i` (`spinnotes:K1`, `eq:K11`):
`∃ c > 0, ∀ ζ, 0 < ζ.re → ‖ζ + i‖ ≤ 1/4 → c / (1 + |log ‖ζ + i‖|)^2 ≤ Re eaHat ζ`. -/
theorem eaHat_re_corner_lower (hk : K1PosHyp) :
    ∃ c : ℝ, 0 < c ∧ ∀ ζ : ℂ, 0 < ζ.re → ‖ζ + Complex.I‖ ≤ 1 / 4 →
      c / (1 + |Real.log ‖ζ + Complex.I‖|) ^ 2 ≤ (eaHat ζ).re := by
  obtain ⟨C, hC⟩ := eaHat_bdd
  obtain ⟨c0, hc0_pos, hc0⟩ := eaHat_imag_re_corner_lower hk
  refine ⟨c0 / (4 * π * 2 ^ 2), by positivity, fun ζ hζ hr => ?_⟩
  exact rhp_poisson_corner_lower eaHat_continuousOn eaHat_differentiableOn hC
    (eaHat_imag_re_nonneg hk) hc0_pos hc0 hζ hr

/-! #### Corner upper bounds for `fB`, `FStarHat - 2 π i`, `1 - q_*`, and `bCothHat` near `ζ = -i` -/

lemma fB_re_corner_bounds {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (hne : ζ ≠ -Complex.I)
    (hr : ‖ζ + Complex.I‖ ≤ 1 / 4) :
    (1 / (8 * π)) * (1 + |Real.log ‖ζ + Complex.I‖|) ≤ (fB ζ).re ∧
    (fB ζ).re ≤ (2 / π) * (1 + |Real.log ‖ζ + Complex.I‖|) := by
  set r : ℝ := ‖ζ + Complex.I‖ with hr_def
  have hr_pos : 0 < r := norm_pos_iff.mpr (by intro h; apply hne; linear_combination h)
  have hlog_np : Real.log r ≤ 0 := Real.log_nonpos hr_pos.le (by linarith)
  have habs_log : |Real.log r| = -Real.log r := abs_of_nonpos hlog_np
  have hlog4_ge1 : 1 ≤ -Real.log r := by
    have h4 : Real.log r ≤ Real.log (1 / 4) := Real.log_le_log hr_pos hr
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h1 : (1 : ℝ) ≤ Real.log 4 := (Real.le_log_iff_exp_le (by norm_num)).mpr he4
    have h2 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by rw [one_div, Real.log_inv]
    linarith
  have hζmI_le : ‖ζ - Complex.I‖ ≤ 9 / 4 := by
    have h1 : ζ - Complex.I = (ζ + Complex.I) - 2 * Complex.I := by ring
    rw [h1]
    calc ‖(ζ + Complex.I) - 2 * Complex.I‖
        ≤ ‖ζ + Complex.I‖ + ‖2 * Complex.I‖ := norm_sub_le _ _
      _ = r + 2 := by rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      _ ≤ 9 / 4 := by linarith
  have hζmI_ge : 7 / 4 ≤ ‖ζ - Complex.I‖ := by
    have h1 : 2 * Complex.I = (ζ + Complex.I) - (ζ - Complex.I) := by ring
    have h2 : ‖(2 : ℂ) * Complex.I‖ ≤ ‖ζ + Complex.I‖ + ‖ζ - Complex.I‖ := by
      rw [h1]; exact norm_sub_le _ _
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one] at h2
    linarith
  have h1sq : (1 : ℂ) + ζ ^ 2 = (ζ + Complex.I) * (ζ - Complex.I) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hD_norm : ‖fD ζ‖ = √(r * ‖ζ - Complex.I‖) := by
    have h1 : ‖fD ζ‖ ^ 2 = ‖(1 : ℂ) + ζ ^ 2‖ := by
      rw [← norm_pow, fD_sq]
    rw [h1sq, norm_mul, ← hr_def] at h1
    have h2 : √(‖fD ζ‖ ^ 2) = √(r * ‖ζ - Complex.I‖) := congrArg Real.sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg _)] at h2
  have hD_le : ‖fD ζ‖ ≤ √(3 * r) := by
    rw [hD_norm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hD_ge : √r ≤ ‖fD ζ‖ := by
    rw [hD_norm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hD_pos : 0 < ‖fD ζ‖ := norm_pos_iff.mpr (fD_ne_zero hζ hne)
  have ha_ge : √2 ≤ ‖((√2 : ℝ) : ℂ) + fN ζ‖ := by
    have hre : √2 ≤ (((√2 : ℝ) : ℂ) + fN ζ).re := by
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith [(fN_re_im_nonneg hζ).1]
    exact hre.trans (Complex.re_le_norm _)
  have ha_le : ‖((√2 : ℝ) : ℂ) + fN ζ‖ ≤ 4 := by
    have hζ_norm : ‖ζ‖ ≤ 5 / 4 := by
      have h1 : ζ = (ζ + Complex.I) - Complex.I := by ring
      rw [h1]
      calc ‖(ζ + Complex.I) - Complex.I‖ ≤ ‖ζ + Complex.I‖ + ‖Complex.I‖ := norm_sub_le _ _
        _ = r + 1 := by rw [Complex.norm_I]
        _ ≤ 5 / 4 := by linarith
    have hN_sq : ‖fN ζ‖ ^ 2 ≤ 3 := by
      rw [← norm_pow, fN_sq]
      calc ‖(1 : ℂ) - ζ ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ 2‖ := norm_sub_le _ _
        _ = 1 + ‖ζ‖ ^ 2 := by rw [norm_one, norm_pow]
        _ ≤ 1 + (5 / 4) ^ 2 := by nlinarith [norm_nonneg ζ]
        _ ≤ 3 := by norm_num
    have hN_le : ‖fN ζ‖ ≤ 2 := by nlinarith [norm_nonneg (fN ζ)]
    have hs2 : √2 ≤ 2 := by
      have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 4 by norm_num)
      linarith [show √(4 : ℝ) = 2 by norm_num]
    calc ‖((√2 : ℝ) : ℂ) + fN ζ‖
        ≤ ‖((√2 : ℝ) : ℂ)‖ + ‖fN ζ‖ := norm_add_le _ _
      _ = √2 + ‖fN ζ‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 4 := by linarith
  have hE_ge : √2 / √(3 * r) ≤ ‖fE ζ‖ := by
    unfold fE; rw [norm_div]
    calc √2 / √(3 * r) ≤ √2 / ‖fD ζ‖ :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg 2) hD_pos hD_le
      _ ≤ ‖((√2 : ℝ) : ℂ) + fN ζ‖ / ‖fD ζ‖ :=
          div_le_div_of_nonneg_right ha_ge hD_pos.le
  have hE_le : ‖fE ζ‖ ≤ 4 / √r := by
    unfold fE; rw [norm_div]
    calc ‖((√2 : ℝ) : ℂ) + fN ζ‖ / ‖fD ζ‖
        ≤ 4 / ‖fD ζ‖ := div_le_div_of_nonneg_right ha_le hD_pos.le
      _ ≤ 4 / √r := div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hr_pos) hD_ge
  have hB_re : (fB ζ).re = Real.log ‖fE ζ‖ / π := by
    unfold fB; rw [Complex.div_ofReal_re, Complex.log_re]
  rw [hB_re]
  constructor
  · have hlog_E : Real.log (√2 / √(3 * r)) ≤ Real.log ‖fE ζ‖ :=
      Real.log_le_log (by positivity) hE_ge
    have hlog_calc : Real.log (√2 / √(3 * r)) =
        -(1 / 4) * Real.log r + (1 / 4) * Real.log (4 / (9 * r)) := by
      rw [Real.log_div (Real.sqrt_pos.mpr zero_lt_two).ne' (Real.sqrt_pos.mpr (by positivity)).ne',
        Real.log_sqrt zero_le_two, Real.log_sqrt (by positivity),
        Real.log_mul (by norm_num) hr_pos.ne',
        Real.log_div (by norm_num) (by positivity),
        Real.log_mul (by norm_num) hr_pos.ne',
        show (4 : ℝ) = 2 ^ 2 by norm_num, show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    have hlog_pos : 0 ≤ Real.log (4 / (9 * r)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
    have hlow : (1 / 8) * (1 + |Real.log r|) ≤ Real.log ‖fE ζ‖ := by
      rw [habs_log]
      linarith
    calc (1 / (8 * π)) * (1 + |Real.log r|)
        = ((1 / 8) * (1 + |Real.log r|)) / π := by ring
      _ ≤ Real.log ‖fE ζ‖ / π := div_le_div_of_nonneg_right hlow Real.pi_pos.le
  · have hlog_E : Real.log ‖fE ζ‖ ≤ Real.log (4 / √r) :=
      Real.log_le_log (norm_pos_iff.mpr (Complex.slitPlane_ne_zero (fE_mem_slitPlane hζ hne))) hE_le
    have hlog_calc : Real.log (4 / √r) = Real.log 4 - (1 / 2) * Real.log r := by
      rw [Real.log_div (by norm_num) (Real.sqrt_pos.mpr hr_pos).ne', Real.log_sqrt hr_pos.le]
      ring
    have hlog4_le : Real.log 4 ≤ 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (4 : ℝ) ≤ Real.exp 2 := by
        have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2
    have hup : Real.log ‖fE ζ‖ ≤ 2 * (1 + |Real.log r|) := by
      rw [habs_log]
      linarith
    calc Real.log ‖fE ζ‖ / π
        ≤ (2 * (1 + |Real.log r|)) / π := div_le_div_of_nonneg_right hup Real.pi_pos.le
      _ = (2 / π) * (1 + |Real.log r|) := by ring

lemma fB_im_mem_Icc {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (hne : ζ ≠ -Complex.I) :
    0 ≤ (fB ζ).im ∧ (fB ζ).im ≤ 1 / 2 := by
  let path : ℝ → ℂ := fun ε => ζ + (ε : ℂ) * (1 - Complex.I)
  have hpath0 : Tendsto path (𝓝[>] 0) (𝓝 ζ) := by
    have hc : Continuous path := by fun_prop
    simpa [path] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpathQ : ∀ᶠ ε : ℝ in 𝓝[>] 0, path ε ∈ fourthQuadrant := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    refine ⟨?_, ?_⟩
    · simp only [path, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.one_re, Complex.I_re, Complex.sub_im, Complex.one_im, Complex.I_im]
      linarith [hζ.1]
    · simp only [path, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.one_re, Complex.I_re, Complex.sub_im, Complex.one_im, Complex.I_im]
      linarith [hζ.2]
  have hpath_mem : ∀ᶠ ε : ℝ in 𝓝[>] 0, path ε ∈ closedFourthQuad \ {-Complex.I} := by
    filter_upwards [hpathQ] with ε hε
    refine ⟨⟨hε.1.le, hε.2.le⟩, fun h => ?_⟩
    have := hε.1; rw [h] at this; simp at this
  have hlim : Tendsto (fun ε => (fB (path ε)).im) (𝓝[>] 0) (𝓝 (fB ζ).im) := by
    have h1 := fB_continuousOn_closedFourthQuad ζ ⟨hζ, hne⟩
    exact (Complex.continuous_im.continuousAt.tendsto.comp
      (h1.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpath0 hpath_mem)))
  have hlo : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ (fB (path ε)).im := by
    filter_upwards [hpathQ] with ε hε
    rw [fB_eq_psiB_one hε]
    exact (psiB_mem_quarterStrip zero_lt_one hε).2.1.le
  have hhi : ∀ᶠ ε : ℝ in 𝓝[>] 0, (fB (path ε)).im ≤ 1 / 2 := by
    filter_upwards [hpathQ] with ε hε
    rw [fB_eq_psiB_one hε]
    exact (psiB_mem_quarterStrip zero_lt_one hε).2.2.le
  exact ⟨ge_of_tendsto hlim hlo, le_of_tendsto hlim hhi⟩

/-- **Corner upper bound for `bCothHat` near `ζ = -i`** (`spinnotes:K1`(2)):
`‖bCothHat ζ‖ ≤ C (1 + |log ‖ζ + i‖|)` on `closedFourthQuad \ {-i}` with `‖ζ + i‖ ≤ 1/4`. -/
theorem norm_bCothHat_corner_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ ∈ closedFourthQuad, ζ ≠ -Complex.I → ‖ζ + Complex.I‖ ≤ 1 / 4 →
      ‖bCothHat ζ‖ ≤ C * (1 + |Real.log ‖ζ + Complex.I‖|) := by
  obtain ⟨Cb, hCb_pos, hCb⟩ := bCoth_linear_bound
  refine ⟨Cb * (1 + 2 / π), by positivity, fun ζ hζ hne hr => ?_⟩
  have him := fB_im_mem_Icc hζ hne
  have habs_im : |(fB ζ).im| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [him.1], him.2⟩
  have hre := fB_re_corner_bounds hζ hne hr
  have hre_nn : 0 ≤ (fB ζ).re := (by positivity : (0 : ℝ) ≤ (1 / (8 * π)) * (1 + |Real.log ‖ζ + Complex.I‖|)).trans hre.1
  have habs_re : |(fB ζ).re| ≤ (2 / π) * (1 + |Real.log ‖ζ + Complex.I‖|) := by
    rw [abs_of_nonneg hre_nn]; exact hre.2
  have hEq : bCothHat ζ = bCoth (fB ζ) := by simp [bCothHat, hζ.2]
  rw [hEq]
  have hL1 : 1 ≤ 1 + |Real.log ‖ζ + Complex.I‖| := by linarith [abs_nonneg (Real.log ‖ζ + Complex.I‖)]
  calc ‖bCoth (fB ζ)‖
      ≤ Cb * (1 + |(fB ζ).re|) := hCb (fB ζ) habs_im
    _ ≤ Cb * ((1 + |Real.log ‖ζ + Complex.I‖|) + (2 / π) * (1 + |Real.log ‖ζ + Complex.I‖|)) := by
        nlinarith
    _ = Cb * (1 + 2 / π) * (1 + |Real.log ‖ζ + Complex.I‖|) := by ring

/-- **Corner upper bound for `FStarHat ζ - 2 π i` near `ζ = -i`** (`spinnotes:K1`, `eq:K11`):
reusing the eventual logarithmic identity `FStarHatQ ζ = 2 π i + (-2 i log (W ζ)) / fB ζ` inside
`FStarHatQ_continuousWithinAt_neg_I` together with `‖fB ζ‖ ≥ (1/(8 π))(1 + |log ‖ζ + i‖|)`. -/
theorem norm_FStarHat_sub_two_pi_I_corner_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ ∈ closedFourthQuad, ζ ≠ -Complex.I → ‖ζ + Complex.I‖ ≤ 1 / 4 →
      ‖FStarHat ζ - 2 * (π : ℂ) * Complex.I‖ ≤ C / (1 + |Real.log ‖ζ + Complex.I‖|) := by
  have hmemI : (-Complex.I : ℂ) ∈ closedFourthQuad := by simp [closedFourthQuad]
  have hfN_I : fN (-Complex.I) = ((√2 : ℝ) : ℂ) := by
    unfold fN
    have : (1 : ℂ) - (-Complex.I) ^ 2 = ((2 : ℝ) : ℂ) := by
      rw [neg_sq, Complex.I_sq]; norm_num
    rw [this, sqrtUpper_ofReal_nonneg zero_le_two]
  set a : ℂ → ℂ := fun ζ => ((√2 : ℝ) : ℂ) + fN ζ with ha_def
  set q : ℂ → ℂ := fun ζ => ((√2 : ℝ) : ℂ) * ζ - Complex.I * fN ζ with hq_def
  set c : ℂ → ℂ := fun ζ => (q ζ)⁻¹ with hc_def
  set W : ℂ → ℂ := fun ζ => a ζ * c ζ with hW_def
  have ha_I : a (-Complex.I) = ((2 * √2 : ℝ) : ℂ) := by
    simp only [ha_def, hfN_I]; push_cast; ring
  have hq_I : q (-Complex.I) = -Complex.I * ((2 * √2 : ℝ) : ℂ) := by
    simp only [hq_def, hfN_I]; push_cast; ring
  have hc_I : c (-Complex.I) = Complex.I / ((2 * √2 : ℝ) : ℂ) := by
    simp only [hc_def, hq_I]
    have h2 : ((2 * √2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)).ne'
    have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    field_simp [h2, hI]
    simp [Complex.I_sq]
  have hW_I : W (-Complex.I) = Complex.I := by
    simp only [hW_def, ha_I, hc_I]
    have h2 : ((2 * √2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)).ne'
    field_simp [h2]
  have ha_cont : ContinuousAt a (-Complex.I) := continuousAt_const.add (fN_continuousAt hmemI)
  have hq_cont : ContinuousAt q (-Complex.I) :=
    (continuousAt_const.mul continuousAt_id).sub (continuousAt_const.mul (fN_continuousAt hmemI))
  have hq_ne : q (-Complex.I) ≠ 0 := by
    rw [hq_I]
    refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_
    exact_mod_cast (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)).ne'
  have hc_cont : ContinuousAt c (-Complex.I) := hq_cont.inv₀ hq_ne
  have hW_cont : ContinuousAt W (-Complex.I) := ha_cont.mul hc_cont
  have ha_slit : a (-Complex.I) ∈ Complex.slitPlane := by
    rw [ha_I, Complex.mem_slitPlane_iff]; left; simp
  have hc_slit : c (-Complex.I) ∈ Complex.slitPlane := by
    rw [hc_I, Complex.mem_slitPlane_iff]; right
    rw [Complex.div_ofReal_im]; simp only [Complex.I_im]
    exact (div_pos one_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two))).ne'
  have ha_arg0 : (a (-Complex.I)).arg = 0 := by
    rw [ha_I]
    exact Complex.arg_ofReal_of_nonneg (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)).le
  have hc_arg0 : (c (-Complex.I)).arg = π / 2 := by
    rw [hc_I, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.arg_real_mul _
      (inv_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two))), Complex.arg_I]
  have ha_arg_ev : ∀ᶠ ζ in 𝓝 (-Complex.I), -(π / 4) < (a ζ).arg ∧ (a ζ).arg < π / 4 := by
    have hcont : ContinuousAt (fun ζ => (a ζ).arg) (-Complex.I) :=
      (Complex.continuousAt_arg ha_slit).comp ha_cont
    have hmem : Set.Ioo (-(π / 4)) (π / 4) ∈ 𝓝 (a (-Complex.I)).arg := by
      rw [ha_arg0]
      exact Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    exact hcont.tendsto.eventually hmem
  have hc_arg_ev : ∀ᶠ ζ in 𝓝 (-Complex.I), π / 4 < (c ζ).arg ∧ (c ζ).arg < 3 * π / 4 := by
    have hcont : ContinuousAt (fun ζ => (c ζ).arg) (-Complex.I) :=
      (Complex.continuousAt_arg hc_slit).comp hc_cont
    have hmem : Set.Ioo (π / 4) (3 * π / 4) ∈ 𝓝 (c (-Complex.I)).arg := by
      rw [hc_arg0]
      exact Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    exact hcont.tendsto.eventually hmem
  have ha_ne_ev : ∀ᶠ ζ in 𝓝 (-Complex.I), a ζ ≠ 0 :=
    ha_cont.eventually_ne (Complex.slitPlane_ne_zero ha_slit)
  have hq_ne_ev : ∀ᶠ ζ in 𝓝 (-Complex.I), q ζ ≠ 0 := hq_cont.eventually_ne hq_ne
  have hne1_ev : ∀ᶠ ζ in 𝓝 (-Complex.I), ζ ≠ 1 :=
    continuousAt_id.eventually_ne (by intro h; have := congrArg Complex.im h; simp at this)
  have hW_log_bd_ev : ∀ᶠ ζ in 𝓝 (-Complex.I), ‖-2 * Complex.I * Complex.log (W ζ)‖ ≤ π + 1 := by
    have hW_slit : W (-Complex.I) ∈ Complex.slitPlane := by
      rw [hW_I]; simp [Complex.mem_slitPlane_iff]
    have hlog_c : ContinuousAt Complex.log (W (-Complex.I)) :=
      (differentiableAt_id.clog hW_slit).continuousAt
    have hcont : ContinuousAt (fun ζ => ‖-2 * Complex.I * Complex.log (W ζ)‖) (-Complex.I) :=
      (continuousAt_const.mul (hlog_c.comp hW_cont)).norm
    have hval : ‖-2 * Complex.I * Complex.log (W (-Complex.I))‖ = π := by
      rw [hW_I, Complex.log_I]
      have hcalc : -2 * Complex.I * ((π : ℂ) / 2 * Complex.I) = (π : ℂ) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [hcalc, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hlt : ‖-2 * Complex.I * Complex.log (W (-Complex.I))‖ < π + 1 := by linarith
    exact (hcont.tendsto.eventually (Iio_mem_nhds hlt)).mono fun _ h => le_of_lt h
  have hall_ev : ∀ᶠ ζ in 𝓝 (-Complex.I),
      ζ ≠ 1 ∧ a ζ ≠ 0 ∧ q ζ ≠ 0 ∧
      (-(π / 4) < (a ζ).arg ∧ (a ζ).arg < π / 4) ∧
      (π / 4 < (c ζ).arg ∧ (c ζ).arg < 3 * π / 4) ∧
      ‖-2 * Complex.I * Complex.log (W ζ)‖ ≤ π + 1 := by
    filter_upwards [hne1_ev, ha_ne_ev, hq_ne_ev, ha_arg_ev, hc_arg_ev, hW_log_bd_ev] with
      ζ h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hall_ev
  set δ₀ : ℝ := min (δ / 2) (1 / 4) with hδ₀_def
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) (by norm_num)
  have hδ₀_lt : δ₀ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  obtain ⟨CF, hCF⟩ := FStarHat_bdd
  have hCF_nn : 0 ≤ CF := (norm_nonneg _).trans (hCF 0 (by simp))
  set C_big : ℝ := max (8 * π * (π + 1)) ((CF + 2 * π) * (1 + |Real.log δ₀|)) with hC_big_def
  refine ⟨C_big, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun ζ hζ hne hr => ?_⟩
  by_cases hsmall : ‖ζ + Complex.I‖ ≤ δ₀
  · have hdist : dist ζ (-Complex.I) < δ := by
      rw [dist_eq_norm, sub_neg_eq_add]; exact hsmall.trans_lt hδ₀_lt
    obtain ⟨hne1, ha0, hq0, haa, hca, hlogW_bd⟩ := hδ_ball hdist
    have hD0 := fD_ne_zero hζ hne
    have hc0 : c ζ ≠ 0 := inv_ne_zero hq0
    obtain ⟨hDr, hDi⟩ := fD_re_nonneg_im_nonpos hζ
    obtain ⟨hd1, hd2⟩ := arg_mem_Icc_of_re_nonneg_im_nonpos hD0 hDr hDi
    have hU_eq : fU ζ = c ζ * fD ζ := by
      unfold fU
      rw [hc_def, inv_mul_eq_div]
      have hprod : (((√2 : ℝ) : ℂ) * ζ + Complex.I * fN ζ) * q ζ = fD ζ ^ 2 := by
        rw [hq_def]
        have : (((√2 : ℝ) : ℂ) * ζ + Complex.I * fN ζ) * (((√2 : ℝ) : ℂ) * ζ - Complex.I * fN ζ) =
            ((√2 : ℝ) : ℂ) ^ 2 * ζ ^ 2 + fN ζ ^ 2 := by
          ring_nf; rw [Complex.I_sq]; ring
        rw [this, sqrt_two_sq_C, fN_sq, fD_sq]; ring
      field_simp [hD0, hq0]
      linear_combination hprod
    have hlogE : Complex.log (fE ζ) = Complex.log (a ζ) - Complex.log (fD ζ) := by
      show Complex.log (a ζ / fD ζ) = _
      exact clog_div_of_arg ha0 hD0 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hlogU : Complex.log (fU ζ) = Complex.log (c ζ) + Complex.log (fD ζ) := by
      rw [hU_eq]
      exact clog_mul_of_arg hc0 hD0 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hlogW : Complex.log (W ζ) = Complex.log (a ζ) + Complex.log (c ζ) :=
      clog_mul_of_arg ha0 hc0 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hsum_log : Complex.log (fU ζ) = Complex.log (W ζ) - Complex.log (fE ζ) := by
      rw [hlogU, hlogW, hlogE]; ring
    have hfB0 : fB ζ ≠ 0 := fB_ne_zero hζ hne1 hne
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hlogE_eq : Complex.log (fE ζ) = (π : ℂ) * fB ζ := by unfold fB; field_simp
    have hF_eq : FStarHat ζ - 2 * (π : ℂ) * Complex.I =
        (-2 * Complex.I * Complex.log (W ζ)) / fB ζ := by
      have hQ : FStarHat ζ = FStarHatQ ζ := by simp [FStarHat, hζ.2]
      rw [hQ]
      unfold FStarHatQ
      simp only [hne1, hne, ↓reduceIte]
      rw [hsum_log, hlogE_eq]
      field_simp [hfB0]
      ring
    have hB_ge : (1 / (8 * π)) * (1 + |Real.log ‖ζ + Complex.I‖|) ≤ ‖fB ζ‖ :=
      (fB_re_corner_bounds hζ hne hr).1.trans (Complex.re_le_norm _)
    rw [hF_eq, norm_div]
    calc ‖-2 * Complex.I * Complex.log (W ζ)‖ / ‖fB ζ‖
        ≤ (π + 1) / ‖fB ζ‖ := div_le_div_of_nonneg_right hlogW_bd (norm_nonneg _)
      _ ≤ (π + 1) / ((1 / (8 * π)) * (1 + |Real.log ‖ζ + Complex.I‖|)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hB_ge
      _ = (8 * π * (π + 1)) / (1 + |Real.log ‖ζ + Complex.I‖|) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ C_big / (1 + |Real.log ‖ζ + Complex.I‖|) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hsmall
    have hL_le : 1 + |Real.log ‖ζ + Complex.I‖| ≤ 1 + |Real.log δ₀| := by
      have hr_pos : 0 < ‖ζ + Complex.I‖ := hδ₀_pos.trans hsmall
      have hlog1 : Real.log δ₀ ≤ Real.log ‖ζ + Complex.I‖ := Real.log_le_log hδ₀_pos hsmall.le
      have hlog2 : Real.log ‖ζ + Complex.I‖ ≤ 0 := Real.log_nonpos hr_pos.le (by linarith)
      have hlog3 : Real.log δ₀ ≤ 0 := Real.log_nonpos hδ₀_pos.le ((min_le_right _ _).trans (by norm_num))
      rw [abs_of_nonpos hlog2, abs_of_nonpos hlog3]
      linarith
    have hnorm_sub : ‖FStarHat ζ - 2 * (π : ℂ) * Complex.I‖ ≤ CF + 2 * π := by
      calc ‖FStarHat ζ - 2 * (π : ℂ) * Complex.I‖
          ≤ ‖FStarHat ζ‖ + ‖2 * (π : ℂ) * Complex.I‖ := norm_sub_le _ _
        _ ≤ CF + 2 * π := by
            have h1 := hCF ζ hζ.1
            have h2 : ‖2 * (π : ℂ) * Complex.I‖ = 2 * π := by
              rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
            linarith
    have hden_pos : 0 < 1 + |Real.log ‖ζ + Complex.I‖| := by positivity
    rw [le_div_iff₀ hden_pos]
    calc ‖FStarHat ζ - 2 * (π : ℂ) * Complex.I‖ * (1 + |Real.log ‖ζ + Complex.I‖|)
        ≤ (CF + 2 * π) * (1 + |Real.log δ₀|) :=
          mul_le_mul hnorm_sub hL_le hden_pos.le (by positivity)
      _ ≤ C_big := le_max_right _ _

/-- **Corner upper bound `|1 - q_*(ζ)| ≲ 1 / (1 + |log ‖ζ + i‖|)`** (`spinnotes:K1`, `eq:K11`):
valid on the entire closed fourth-quadrant corner `closedFourthQuad \ {-i}` with `‖ζ + i‖ ≤ 1/4`
(covering both `{0 < Re ζ}` and boundary points `-i v`, `-i / s`). -/
theorem norm_one_sub_qsHat_corner_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ ∈ closedFourthQuad, ζ ≠ -Complex.I → ‖ζ + Complex.I‖ ≤ 1 / 4 →
      ‖1 - Complex.exp (-FStarHat ζ)‖ ≤ C / (1 + |Real.log ‖ζ + Complex.I‖|) := by
  obtain ⟨C, hC_pos, hC⟩ := norm_FStarHat_sub_two_pi_I_corner_le
  refine ⟨2 * C, by positivity, fun ζ hζ hne hr => ?_⟩
  set w : ℂ := -(FStarHat ζ - 2 * (π : ℂ) * Complex.I) with hw_def
  have hexp_eq : Complex.exp (-FStarHat ζ) = Complex.exp w := by
    have hsplit : -FStarHat ζ = w - 2 * (π : ℂ) * Complex.I := by rw [hw_def]; ring
    rw [hsplit, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hstep : ‖1 - Complex.exp w‖ ≤ 2 * ‖w‖ := by
    by_cases hw1 : ‖w‖ ≤ 1
    · rw [norm_sub_rev]
      exact Complex.norm_exp_sub_one_le hw1
    · push Not at hw1
      have hqs1 : ‖Complex.exp w‖ ≤ 1 := by
        rw [← hexp_eq]; exact norm_p4DataHat_qs_le_one hζ.1
      calc ‖1 - Complex.exp w‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp w‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ ≤ 2 * ‖w‖ := by linarith
  rw [hexp_eq]
  have hwn : ‖w‖ = ‖FStarHat ζ - 2 * (π : ℂ) * Complex.I‖ := by rw [hw_def, norm_neg]
  calc ‖1 - Complex.exp w‖ ≤ 2 * ‖w‖ := hstep
    _ = 2 * ‖FStarHat ζ - 2 * (π : ℂ) * Complex.I‖ := by rw [hwn]
    _ ≤ 2 * (C / (1 + |Real.log ‖ζ + Complex.I‖|)) :=
        mul_le_mul_of_nonneg_left (hC ζ hζ hne hr) two_pos.le
    _ = (2 * C) / (1 + |Real.log ‖ζ + Complex.I‖|) := by ring

/-! ### Section 4: Global, vertical end-cap, and strip-edge growth of `W_4` and `h_4` (`spinnotes:K1`(2)) -/

lemma div_one_add_le_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have h3 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [show 1 + x ≠ 0 by linarith]; ring
  linarith

lemma FStarHat_re_corner_lower_closed :
    ∃ c : ℝ, 0 < c ∧ ∀ ζ ∈ closedFourthQuad, ζ ≠ -Complex.I → ‖ζ + Complex.I‖ ≤ 1 / 4 →
      c / (1 + |Real.log ‖ζ + Complex.I‖|) ≤ (FStarHat ζ).re := by
  obtain ⟨c1, hc1_pos, hc1⟩ := FStarHat_re_corner_lower
  obtain ⟨c2, hc2_pos, hc2⟩ := FStarHat_imag_re_corner_lower
  refine ⟨min c1 c2, lt_min hc1_pos hc2_pos, fun ζ hζ hne hr => ?_⟩
  rcases eq_or_lt_of_le hζ.1 with hre0 | hre_pos
  · set t : ℝ := -ζ.im with ht_def
    have hζ_eq : ζ = -Complex.I * (t : ℂ) := by
      apply Complex.ext <;> simp [← hre0, ht_def]
    have hnorm_eq : ‖ζ + Complex.I‖ = |t - 1| := by
      have h1 : ζ + Complex.I = Complex.I * (((1 - t : ℝ) : ℂ)) := by
        rw [hζ_eq]; push_cast; ring
      rw [h1, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have ht_mem : t ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
      have habs : |t - 1| ≤ 1 / 4 := hnorm_eq ▸ hr
      rw [abs_le] at habs
      exact ⟨by linarith, by linarith⟩
    have ht_ne : t ≠ 1 := by
      intro h; apply hne
      rw [hζ_eq, h]; simp
    rw [hnorm_eq, hζ_eq]
    exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans (hc2 t ht_mem ht_ne)
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hc1 ζ hre_pos hr)

lemma eaHat_re_corner_lower_closed (hk : K1PosHyp) :
    ∃ c : ℝ, 0 < c ∧ ∀ ζ ∈ closedFourthQuad, ζ ≠ -Complex.I → ‖ζ + Complex.I‖ ≤ 1 / 4 →
      c / (1 + |Real.log ‖ζ + Complex.I‖|) ^ 2 ≤ (eaHat ζ).re := by
  obtain ⟨c1, hc1_pos, hc1⟩ := eaHat_re_corner_lower hk
  obtain ⟨c2, hc2_pos, hc2⟩ := eaHat_imag_re_corner_lower hk
  refine ⟨min c1 c2, lt_min hc1_pos hc2_pos, fun ζ hζ hne hr => ?_⟩
  rcases eq_or_lt_of_le hζ.1 with hre0 | hre_pos
  · set t : ℝ := -ζ.im with ht_def
    have hζ_eq : ζ = -Complex.I * (t : ℂ) := by
      apply Complex.ext <;> simp [← hre0, ht_def]
    have hnorm_eq : ‖ζ + Complex.I‖ = |t - 1| := by
      have h1 : ζ + Complex.I = Complex.I * (((1 - t : ℝ) : ℂ)) := by
        rw [hζ_eq]; push_cast; ring
      rw [h1, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have ht_mem : t ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
      have habs : |t - 1| ≤ 1 / 4 := hnorm_eq ▸ hr
      rw [abs_le] at habs
      exact ⟨by linarith, by linarith⟩
    have ht_ne : t ≠ 1 := by
      intro h; apply hne
      rw [hζ_eq, h]; simp
    rw [hnorm_eq, hζ_eq]
    exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans (hc2 t ht_mem ht_ne)
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hc1 ζ hre_pos hr)

lemma norm_pOmB_le (c : Fin 5 → ℝ) {τ B : ℂ} (hτ : ‖τ‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖pOmB c τ B‖ ≤ |c 0| + |c 1| + 2 * (|c 2| + |c 3| + |c 4|) := by
  unfold pOmB
  have h1mB : ‖1 - B‖ ≤ 2 := by
    calc ‖1 - B‖ ≤ ‖(1 : ℂ)‖ + ‖B‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hτ2 : ‖τ ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hτ
  have hp1 : ‖(c 0 : ℂ) + (c 1 : ℂ) * τ‖ ≤ |c 0| + |c 1| := by
    calc ‖(c 0 : ℂ) + (c 1 : ℂ) * τ‖
        ≤ ‖(c 0 : ℂ)‖ + ‖(c 1 : ℂ) * τ‖ := norm_add_le _ _
      _ = |c 0| + |c 1| * ‖τ‖ := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |c 0| + |c 1| := by nlinarith [abs_nonneg (c 1)]
  have hp2 : ‖(c 2 : ℂ) + (c 3 : ℂ) * τ + (c 4 : ℂ) * τ ^ 2‖ ≤ |c 2| + |c 3| + |c 4| := by
    calc ‖(c 2 : ℂ) + (c 3 : ℂ) * τ + (c 4 : ℂ) * τ ^ 2‖
        ≤ ‖(c 2 : ℂ) + (c 3 : ℂ) * τ‖ + ‖(c 4 : ℂ) * τ ^ 2‖ := norm_add_le _ _
      _ ≤ (‖(c 2 : ℂ)‖ + ‖(c 3 : ℂ) * τ‖) + ‖(c 4 : ℂ) * τ ^ 2‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = |c 2| + |c 3| * ‖τ‖ + |c 4| * ‖τ ^ 2‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |c 2| + |c 3| + |c 4| := by nlinarith [abs_nonneg (c 3), abs_nonneg (c 4)]
  calc ‖(c 0 : ℂ) + (c 1 : ℂ) * τ + (1 - B) * ((c 2 : ℂ) + (c 3 : ℂ) * τ + (c 4 : ℂ) * τ ^ 2)‖
      ≤ ‖(c 0 : ℂ) + (c 1 : ℂ) * τ‖ +
          ‖1 - B‖ * ‖(c 2 : ℂ) + (c 3 : ℂ) * τ + (c 4 : ℂ) * τ ^ 2‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ (|c 0| + |c 1|) + 2 * (|c 2| + |c 3| + |c 4|) :=
        add_le_add hp1 (mul_le_mul h1mB hp2 (norm_nonneg _) zero_le_two)
    _ = |c 0| + |c 1| + 2 * (|c 2| + |c 3| + |c 4|) := by ring

lemma p4DataHat_g2_g3_bdd :
    ∃ C23 : ℝ, 0 < C23 ∧ ∀ ζ : ℂ, 0 ≤ ζ.re →
      3 * ‖(p4DataHat ζ).g2‖ + 4 * ‖(p4DataHat ζ).g3‖ ≤ C23 := by
  set M2 : ℝ := |p2Tuple 0| + |p2Tuple 1| + 2 * (|p2Tuple 2| + |p2Tuple 3| + |p2Tuple 4|)
  set M3 : ℝ := |p3Tuple 0| + |p3Tuple 1| + 2 * (|p3Tuple 2| + |p3Tuple 3| + |p3Tuple 4|)
  refine ⟨1 + 12 * M2 + 16 * M3, by positivity, fun ζ hζ => ?_⟩
  have hB : ‖BC ζ‖ ≤ 1 := norm_BC_le_one hζ
  have hτ : ‖tauC ζ‖ ≤ 1 := norm_tauC_le_one hζ
  have hz : ‖1 - Complex.exp (-FStarHat ζ)‖ ≤ 2 := by
    have hqs : ‖Complex.exp (-FStarHat ζ)‖ ≤ 1 := norm_p4DataHat_qs_le_one hζ
    calc ‖1 - Complex.exp (-FStarHat ζ)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-FStarHat ζ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hB3 : ‖BC ζ ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hB
  have hz2 : ‖(1 - Complex.exp (-FStarHat ζ)) ^ 2‖ ≤ 4 := by
    rw [norm_pow]; nlinarith [norm_nonneg (1 - Complex.exp (-FStarHat ζ))]
  have hg2 : ‖(p4DataHat ζ).g2‖ ≤ 4 * M2 := by
    show ‖BC ζ ^ 3 * (1 - Complex.exp (-FStarHat ζ)) ^ 2 * pOmB p2Tuple (tauC ζ) (BC ζ)‖ ≤ _
    rw [norm_mul, norm_mul]
    calc ‖BC ζ ^ 3‖ * ‖(1 - Complex.exp (-FStarHat ζ)) ^ 2‖ * ‖pOmB p2Tuple (tauC ζ) (BC ζ)‖
        ≤ 1 * 4 * M2 :=
          mul_le_mul (mul_le_mul hB3 hz2 (norm_nonneg _) zero_le_one)
            (norm_pOmB_le p2Tuple hτ hB) (norm_nonneg _) (by norm_num)
      _ = 4 * M2 := by ring
  have hg3 : ‖(p4DataHat ζ).g3‖ ≤ 4 * M3 := by
    show ‖BC ζ ^ 3 * (1 - Complex.exp (-FStarHat ζ)) ^ 2 * pOmB p3Tuple (tauC ζ) (BC ζ)‖ ≤ _
    rw [norm_mul, norm_mul]
    calc ‖BC ζ ^ 3‖ * ‖(1 - Complex.exp (-FStarHat ζ)) ^ 2‖ * ‖pOmB p3Tuple (tauC ζ) (BC ζ)‖
        ≤ 1 * 4 * M3 :=
          mul_le_mul (mul_le_mul hB3 hz2 (norm_nonneg _) zero_le_one)
            (norm_pOmB_le p3Tuple hτ hB) (norm_nonneg _) (by norm_num)
      _ = 4 * M3 := by ring
  linarith

lemma norm_p4DataHat_A4_le {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    ‖(p4DataHat ζ).A4‖ ≤ 26 * ‖1 - Complex.exp (-FStarHat ζ)‖ := by
  have hB : ‖BC ζ‖ ≤ 1 := norm_BC_le_one hζ
  have hτ : ‖tauC ζ‖ ≤ 1 := norm_tauC_le_one hζ
  have hB6 : ‖BC ζ ^ 6‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hB
  have hz : ‖1 - Complex.exp (-FStarHat ζ)‖ ≤ 2 := by
    have hqs : ‖Complex.exp (-FStarHat ζ)‖ ≤ 1 := norm_p4DataHat_qs_le_one hζ
    calc ‖1 - Complex.exp (-FStarHat ζ)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-FStarHat ζ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hcs : ‖csqrt (1 - Complex.exp (-FStarHat ζ))‖ ≤ 2 := by
    rw [norm_csqrt]
    have := Real.sqrt_le_sqrt (hz.trans (by norm_num : (2 : ℝ) ≤ 4))
    linarith [show √(4 : ℝ) = 2 by norm_num]
  have hfac : ‖(1 : ℂ) + (1 / 4 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ)) * tauC ζ‖ ≤ 2 := by
    have hquarter : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    calc ‖(1 : ℂ) + (1 / 4 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ)) * tauC ζ‖
        ≤ ‖(1 : ℂ)‖ + ‖(1 / 4 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ)) * tauC ζ‖ :=
          norm_add_le _ _
      _ = 1 + (1 / 4) * ‖csqrt (1 - Complex.exp (-FStarHat ζ))‖ * ‖tauC ζ‖ := by
          rw [norm_one, norm_mul, norm_mul, hquarter]
      _ ≤ 1 + (1 / 4) * 2 * 1 := by
          have : (1 / 4 : ℝ) * ‖csqrt (1 - Complex.exp (-FStarHat ζ))‖ * ‖tauC ζ‖ ≤
              (1 / 4) * 2 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcs (by norm_num)) hτ (norm_nonneg _) (by norm_num)
          linarith
      _ ≤ 2 := by norm_num
  show ‖BC ζ ^ 6 * 13 * (1 - Complex.exp (-FStarHat ζ)) *
      (1 + (1 / 4 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ)) * tauC ζ)‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc ‖BC ζ ^ 6‖ * 13 * ‖1 - Complex.exp (-FStarHat ζ)‖ *
        ‖(1 : ℂ) + (1 / 4 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ)) * tauC ζ‖
      ≤ 1 * 13 * ‖1 - Complex.exp (-FStarHat ζ)‖ * 2 := by
        have h1 : ‖BC ζ ^ 6‖ * 13 ≤ 1 * 13 := by linarith
        have h2 : ‖BC ζ ^ 6‖ * 13 * ‖1 - Complex.exp (-FStarHat ζ)‖ ≤
            1 * 13 * ‖1 - Complex.exp (-FStarHat ζ)‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        exact mul_le_mul h2 hfac (norm_nonneg _) (by positivity)
    _ = 26 * ‖1 - Complex.exp (-FStarHat ζ)‖ := by ring

lemma p4DataHat_W_corner_le (hk : K1PosHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ ∈ closedFourthQuad, ζ ≠ -Complex.I → ‖ζ + Complex.I‖ ≤ 1 / 4 →
      (p4DataHat ζ).W ≤ C * (1 + |Real.log ‖ζ + Complex.I‖|) := by
  obtain ⟨CF, hCF⟩ := FStarHat_bdd
  obtain ⟨Cb, hCb_pos, hCb⟩ := norm_bCothHat_corner_le
  obtain ⟨Cz, hCz_pos, hCz⟩ := norm_one_sub_qsHat_corner_le
  obtain ⟨cF, hcF_pos, hcF⟩ := FStarHat_re_corner_lower_closed
  obtain ⟨ce, hce_pos, hce⟩ := eaHat_re_corner_lower_closed hk
  obtain ⟨C23, hC23_pos, hC23⟩ := p4DataHat_g2_g3_bdd
  set cF' : ℝ := cF / (1 + cF) with hcF'_def
  set ce' : ℝ := ce / (1 + ce) with hce'_def
  have hcF'_pos : 0 < cF' := by positivity
  have hce'_pos : 0 < ce' := by positivity
  have hG1_nn : 0 ≤ G1 := by unfold G1; exact div_nonneg (Real.sqrt_nonneg _) xiStar_pos.le
  set C1 : ℝ := (G1 * Cb + 2) * Real.exp CF
  set CA : ℝ := 26 * Cz * (1 / ce' + 1 / cF' ^ 2)
  refine ⟨C1 + CA + C23, by positivity, fun ζ hζ hne hr => ?_⟩
  set L : ℝ := 1 + |Real.log ‖ζ + Complex.I‖| with hL_def
  have hL1 : 1 ≤ L := by rw [hL_def]; linarith [abs_nonneg (Real.log ‖ζ + Complex.I‖)]
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hg1 : ‖(p4DataHat ζ).g1‖ ≤ C1 * L := by
    show ‖((G1 : ℂ) * bCothHat ζ - 2) * Complex.exp (FStarHat ζ)‖ ≤ _
    rw [norm_mul, Complex.norm_exp]
    have h1 : ‖(G1 : ℂ) * bCothHat ζ - 2‖ ≤ (G1 * Cb + 2) * L := by
      calc ‖(G1 : ℂ) * bCothHat ζ - 2‖
          ≤ ‖(G1 : ℂ) * bCothHat ζ‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
        _ = G1 * ‖bCothHat ζ‖ + 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hG1_nn, Complex.norm_ofNat]
        _ ≤ G1 * (Cb * L) + 2 * L := by
            have := hCb ζ hζ hne hr
            nlinarith
        _ = (G1 * Cb + 2) * L := by ring
    have h2 : Real.exp (FStarHat ζ).re ≤ Real.exp CF :=
      Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hCF ζ hζ.1))
    calc ‖(G1 : ℂ) * bCothHat ζ - 2‖ * Real.exp (FStarHat ζ).re
        ≤ ((G1 * Cb + 2) * L) * Real.exp CF :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = C1 * L := by ring
  have hA4 : ‖(p4DataHat ζ).A4‖ ≤ (26 * Cz) / L := by
    refine (norm_p4DataHat_A4_le hζ.1).trans ?_
    calc 26 * ‖1 - Complex.exp (-FStarHat ζ)‖
        ≤ 26 * (Cz / L) := mul_le_mul_of_nonneg_left (hCz ζ hζ hne hr) (by norm_num)
      _ = (26 * Cz) / L := by ring
  have hea_ge : ce / L ^ 2 ≤ (eaHat ζ).re := hce ζ hζ hne hr
  have hea_nn : 0 ≤ (eaHat ζ).re := (by positivity : 0 ≤ ce / L ^ 2).trans hea_ge
  have hw_le1 : ‖(p4DataHat ζ).w‖ ≤ 1 := by
    show ‖Complex.exp (-eaHat ζ)‖ ≤ 1
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]; linarith
  have h1mw_ge : ce' / L ^ 2 ≤ 1 - ‖(p4DataHat ζ).w‖ := by
    have h1 : (eaHat ζ).re / (1 + (eaHat ζ).re) ≤ 1 - ‖(p4DataHat ζ).w‖ := by
      show _ ≤ 1 - ‖Complex.exp (-eaHat ζ)‖
      rw [Complex.norm_exp, Complex.neg_re]
      exact div_one_add_le_one_sub_exp_neg hea_nn
    have h2 : ce' / L ^ 2 ≤ (eaHat ζ).re / (1 + (eaHat ζ).re) := by
      rw [hce'_def, div_div, div_le_div_iff₀ (by positivity) (by linarith)]
      have h3 : ce ≤ (eaHat ζ).re * L ^ 2 := (div_le_iff₀ (by positivity)).mp hea_ge
      have h4 : ce * (eaHat ζ).re ≤ ce * (eaHat ζ).re * L ^ 2 :=
        le_mul_of_one_le_right (mul_nonneg hce_pos.le hea_nn) hL2
      linarith
    exact h2.trans h1
  have hF_ge : cF / L ≤ (FStarHat ζ).re := hcF ζ hζ hne hr
  have hF_nn : 0 ≤ (FStarHat ζ).re := (by positivity : 0 ≤ cF / L).trans hF_ge
  have h1mwq_ge : cF' / L ≤ ‖1 - (p4DataHat ζ).w * (p4DataHat ζ).qs‖ := by
    have htri : 1 - ‖(p4DataHat ζ).w * (p4DataHat ζ).qs‖ ≤
        ‖1 - (p4DataHat ζ).w * (p4DataHat ζ).qs‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((p4DataHat ζ).w * (p4DataHat ζ).qs)
      rwa [norm_one] at this
    have hprod : ‖(p4DataHat ζ).w * (p4DataHat ζ).qs‖ ≤ Real.exp (-(FStarHat ζ).re) := by
      rw [norm_mul]
      calc ‖(p4DataHat ζ).w‖ * ‖(p4DataHat ζ).qs‖
          ≤ 1 * ‖(p4DataHat ζ).qs‖ := mul_le_mul_of_nonneg_right hw_le1 (norm_nonneg _)
        _ = Real.exp (-(FStarHat ζ).re) := by
            show 1 * ‖Complex.exp (-FStarHat ζ)‖ = _
            rw [one_mul, Complex.norm_exp, Complex.neg_re]
    have h1 : (FStarHat ζ).re / (1 + (FStarHat ζ).re) ≤ 1 - Real.exp (-(FStarHat ζ).re) :=
      div_one_add_le_one_sub_exp_neg hF_nn
    have h2 : cF' / L ≤ (FStarHat ζ).re / (1 + (FStarHat ζ).re) := by
      rw [hcF'_def, div_div, div_le_div_iff₀ (by positivity) (by linarith)]
      have h3 : cF ≤ (FStarHat ζ).re * L := (div_le_iff₀ (by positivity)).mp hF_ge
      have h4 : cF * (FStarHat ζ).re ≤ cF * (FStarHat ζ).re * L :=
        le_mul_of_one_le_right (mul_nonneg hcF_pos.le hF_nn) hL1
      linarith
    linarith
  have hterm1 : ‖(p4DataHat ζ).w‖ / (1 - ‖(p4DataHat ζ).w‖) ≤ (1 / ce') * L ^ 2 := by
    calc ‖(p4DataHat ζ).w‖ / (1 - ‖(p4DataHat ζ).w‖)
        ≤ 1 / (ce' / L ^ 2) :=
          (div_le_div_of_nonneg_right hw_le1 (by linarith [show 0 < ce' / L ^ 2 by positivity])).trans
            (div_le_div_of_nonneg_left zero_le_one (by positivity) h1mw_ge)
      _ = (1 / ce') * L ^ 2 := by field_simp [hce'_pos.ne']
  have hterm2 : ‖(p4DataHat ζ).w‖ / ‖1 - (p4DataHat ζ).w * (p4DataHat ζ).qs‖ ^ 2 ≤
      (1 / cF' ^ 2) * L ^ 2 := by
    have hsq : (cF' / L) ^ 2 ≤ ‖1 - (p4DataHat ζ).w * (p4DataHat ζ).qs‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1mwq_ge 2
    calc ‖(p4DataHat ζ).w‖ / ‖1 - (p4DataHat ζ).w * (p4DataHat ζ).qs‖ ^ 2
        ≤ 1 / (cF' / L) ^ 2 :=
          (div_le_div_of_nonneg_right hw_le1 (by positivity)).trans
            (div_le_div_of_nonneg_left zero_le_one (by positivity) hsq)
      _ = (1 / cF' ^ 2) * L ^ 2 := by field_simp [hcF'_pos.ne']
  have hA4_tot : ‖(p4DataHat ζ).A4‖ *
      (‖(p4DataHat ζ).w‖ / (1 - ‖(p4DataHat ζ).w‖) +
        ‖(p4DataHat ζ).w‖ / ‖1 - (p4DataHat ζ).w * (p4DataHat ζ).qs‖ ^ 2) ≤ CA * L := by
    calc ‖(p4DataHat ζ).A4‖ *
          (‖(p4DataHat ζ).w‖ / (1 - ‖(p4DataHat ζ).w‖) +
            ‖(p4DataHat ζ).w‖ / ‖1 - (p4DataHat ζ).w * (p4DataHat ζ).qs‖ ^ 2)
        ≤ ((26 * Cz) / L) * ((1 / ce') * L ^ 2 + (1 / cF' ^ 2) * L ^ 2) :=
          mul_le_mul hA4 (add_le_add hterm1 hterm2)
            (add_nonneg (div_nonneg (norm_nonneg _) (by linarith [show 0 < ce' / L ^ 2 by positivity]))
              (div_nonneg (norm_nonneg _) (sq_nonneg _)))
            (by positivity)
      _ = CA * L := by
          dsimp only [CA]; field_simp [show L ≠ 0 by linarith]
  have h23 : 3 * ‖(p4DataHat ζ).g2‖ + 4 * ‖(p4DataHat ζ).g3‖ ≤ C23 * L :=
    (hC23 ζ hζ.1).trans (by nlinarith)
  unfold P4Data.W
  linarith

lemma p4DataHat_W_away_bdd (hk : K1PosHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, 0 ≤ ζ.re →
      1 / 4 ≤ ‖ζ + Complex.I‖ → 1 / 4 ≤ ‖ζ - Complex.I‖ → (p4DataHat ζ).W ≤ C := by
  have hev_ea := eaHat_tendsto_infty.eventually
    (Metric.ball_mem_nhds ((eaInfty : ℝ) : ℂ) (half_pos eaInfty_pos))
  have hev_bC := bCothHat_tendsto_infty.eventually (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  rw [Filter.eventually_inf_principal, Filter.eventually_comap] at hev_ea hev_bC
  obtain ⟨R1, hR1⟩ := Filter.eventually_atTop.mp hev_ea
  obtain ⟨R2, hR2⟩ := Filter.eventually_atTop.mp hev_bC
  set R : ℝ := max (max R1 R2) 2 with hR_def
  set K : Set ℂ := {ζ : ℂ | 0 ≤ ζ.re} ∩ Metric.closedBall (0 : ℂ) R ∩
    {ζ : ℂ | 1 / 4 ≤ ‖ζ + Complex.I‖} ∩ {ζ : ℂ | 1 / 4 ≤ ‖ζ - Complex.I‖} with hK_def
  have hK_closed : IsClosed K := by
    refine (((isClosed_le continuous_const Complex.continuous_re).inter
      Metric.isClosed_closedBall).inter ?_).inter ?_
    · exact isClosed_le continuous_const (continuous_id.add continuous_const).norm
    · exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hK_closed fun ζ hζ => hζ.1.1.2
  have hK_ne : K.Nonempty := by
    refine ⟨0, ⟨⟨⟨by simp, ?_⟩, ?_⟩, ?_⟩⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_zero]
      exact le_trans (by norm_num) (le_max_right _ _)
    · simp only [mem_ofPred_eq, zero_add, Complex.norm_I]; norm_num
    · simp only [mem_ofPred_eq, zero_sub, norm_neg, Complex.norm_I]; norm_num
  have hK_sub_bC : K ⊆ {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I} := by
    intro ζ hζ
    refine ⟨hζ.1.1.1, ?_⟩
    rintro (rfl | rfl)
    · have := hζ.1.2; simp at this; linarith
    · have := hζ.2; simp at this; linarith
  obtain ⟨B1, hB1⟩ := hK_compact.exists_bound_of_continuousOn
    (bCothHat_continuousOn.mono hK_sub_bC)
  have hea_cont_K : ContinuousOn (fun ζ => (eaHat ζ).re) K :=
    Complex.continuous_re.comp_continuousOn (eaHat_continuousOn.mono fun ζ hζ => hζ.1.1.1)
  obtain ⟨ζm, hζm_mem, hζm_min⟩ := hK_compact.exists_isMinOn hK_ne hea_cont_K
  have hm_pos : 0 < (eaHat ζm).re := by
    have hre : 0 ≤ ζm.re := hζm_mem.1.1.1
    rcases eq_or_lt_of_le hre with h0 | hpos
    · have hζ_eq : ζm = -Complex.I * ((-ζm.im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [← h0]
      have hne1 : |-ζm.im| ≠ 1 := by
        intro habs
        rw [abs_neg] at habs
        rcases eq_or_eq_neg_of_abs_eq habs with him1 | him1
        · have heq : ζm = Complex.I := Complex.ext (by simp [← h0]) (by simp [him1])
          have h := hζm_mem.2; rw [heq] at h; simp at h; linarith
        · have heq : ζm = -Complex.I := Complex.ext (by simp [← h0]) (by simp [him1])
          have h := hζm_mem.1.2; rw [heq] at h; simp at h; linarith
      rw [hζ_eq]; exact eaHat_imag_re_pos hk hne1
    · exact eaHat_re_pos hk hpos
  set m : ℝ := min (eaHat ζm).re (eaInfty / 2) with hm_def
  have hm_gt0 : 0 < m := lt_min hm_pos (half_pos eaInfty_pos)
  set c_gap : ℝ := 1 - Real.exp (-m) with hc_gap_def
  have hc_gap_pos : 0 < c_gap := by
    rw [hc_gap_def, sub_pos, Real.exp_lt_one_iff]; linarith
  obtain ⟨CF, hCF⟩ := FStarHat_bdd
  obtain ⟨C23, hC23_pos, hC23⟩ := p4DataHat_g2_g3_bdd
  have hG1_nn : 0 ≤ G1 := by unfold G1; exact div_nonneg (Real.sqrt_nonneg _) xiStar_pos.le
  set B_bC : ℝ := max (max B1 1) 0
  set C_g1 : ℝ := (G1 * B_bC + 2) * Real.exp CF
  set C_A4 : ℝ := 52 * (1 / c_gap + 1 / c_gap ^ 2)
  refine ⟨C_g1 + C_A4 + C23, by positivity, fun ζ hζ hI1 hI2 => ?_⟩
  have hbC_le : ‖bCothHat ζ‖ ≤ B_bC := by
    by_cases hle : ‖ζ‖ ≤ R
    · have hmem : ζ ∈ K := ⟨⟨⟨hζ, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩,
        hI1⟩, hI2⟩
      exact (hB1 ζ hmem).trans ((le_max_left B1 1).trans (le_max_left _ 0))
    · push Not at hle
      have hr2 : R2 ≤ ‖ζ‖ := (le_max_right R1 R2).trans ((le_max_left _ 2).trans hle.le)
      have hdist : dist (bCothHat ζ) 0 < 1 := hR2 ‖ζ‖ hr2 ζ rfl hζ
      rw [dist_zero_right] at hdist
      exact hdist.le.trans ((le_max_right B1 1).trans (le_max_left _ 0))
  have hea_ge : m ≤ (eaHat ζ).re := by
    by_cases hle : ‖ζ‖ ≤ R
    · have hmem : ζ ∈ K := ⟨⟨⟨hζ, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩,
        hI1⟩, hI2⟩
      exact (min_le_left _ _).trans (hζm_min hmem)
    · push Not at hle
      have hr1 : R1 ≤ ‖ζ‖ := (le_max_left R1 R2).trans ((le_max_left _ 2).trans hle.le)
      have hdist : dist (eaHat ζ) ((eaInfty : ℝ) : ℂ) < eaInfty / 2 := hR1 ‖ζ‖ hr1 ζ rfl hζ
      rw [dist_eq_norm] at hdist
      have hre_diff : |(eaHat ζ).re - eaInfty| < eaInfty / 2 := by
        have h1 := Complex.abs_re_le_norm (eaHat ζ - ((eaInfty : ℝ) : ℂ))
        simp only [Complex.sub_re, Complex.ofReal_re] at h1
        exact lt_of_le_of_lt h1 hdist
      have h2 := (abs_lt.mp hre_diff).1
      exact (min_le_right _ _).trans (by linarith)
  have hw_le : ‖(p4DataHat ζ).w‖ ≤ Real.exp (-m) := by
    show ‖Complex.exp (-eaHat ζ)‖ ≤ _
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr (by linarith)
  have hw_le1 : ‖(p4DataHat ζ).w‖ ≤ 1 := hw_le.trans (Real.exp_le_one_iff.mpr (by linarith))
  have h1mw : c_gap ≤ 1 - ‖(p4DataHat ζ).w‖ := by rw [hc_gap_def]; linarith
  have h1mwq : c_gap ≤ ‖1 - (p4DataHat ζ).w * (p4DataHat ζ).qs‖ := by
    have htri : 1 - ‖(p4DataHat ζ).w * (p4DataHat ζ).qs‖ ≤
        ‖1 - (p4DataHat ζ).w * (p4DataHat ζ).qs‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((p4DataHat ζ).w * (p4DataHat ζ).qs)
      rwa [norm_one] at this
    have hprod : ‖(p4DataHat ζ).w * (p4DataHat ζ).qs‖ ≤ ‖(p4DataHat ζ).w‖ := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_p4DataHat_qs_le_one hζ) (norm_nonneg _)).trans
        (le_of_eq (mul_one _))
    linarith
  have hg1 : ‖(p4DataHat ζ).g1‖ ≤ C_g1 := by
    show ‖((G1 : ℂ) * bCothHat ζ - 2) * Complex.exp (FStarHat ζ)‖ ≤ _
    rw [norm_mul, Complex.norm_exp]
    have h1 : ‖(G1 : ℂ) * bCothHat ζ - 2‖ ≤ G1 * B_bC + 2 := by
      calc ‖(G1 : ℂ) * bCothHat ζ - 2‖
          ≤ ‖(G1 : ℂ) * bCothHat ζ‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
        _ = G1 * ‖bCothHat ζ‖ + 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hG1_nn, Complex.norm_ofNat]
        _ ≤ G1 * B_bC + 2 := by nlinarith
    have h2 : Real.exp (FStarHat ζ).re ≤ Real.exp CF :=
      Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hCF ζ hζ))
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  have hA4 : ‖(p4DataHat ζ).A4‖ ≤ 52 := by
    refine (norm_p4DataHat_A4_le hζ).trans ?_
    have hz : ‖1 - Complex.exp (-FStarHat ζ)‖ ≤ 2 := by
      have hqs : ‖Complex.exp (-FStarHat ζ)‖ ≤ 1 := norm_p4DataHat_qs_le_one hζ
      calc ‖1 - Complex.exp (-FStarHat ζ)‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-FStarHat ζ)‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    linarith
  have ht1 : ‖(p4DataHat ζ).w‖ / (1 - ‖(p4DataHat ζ).w‖) ≤ 1 / c_gap :=
    (div_le_div_of_nonneg_right hw_le1 (by linarith)).trans
      (div_le_div_of_nonneg_left zero_le_one hc_gap_pos h1mw)
  have ht2 : ‖(p4DataHat ζ).w‖ / ‖1 - (p4DataHat ζ).w * (p4DataHat ζ).qs‖ ^ 2 ≤ 1 / c_gap ^ 2 :=
    (div_le_div_of_nonneg_right hw_le1 (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ hc_gap_pos.le h1mwq 2))
  have hA4_tot : ‖(p4DataHat ζ).A4‖ *
      (‖(p4DataHat ζ).w‖ / (1 - ‖(p4DataHat ζ).w‖) +
        ‖(p4DataHat ζ).w‖ / ‖1 - (p4DataHat ζ).w * (p4DataHat ζ).qs‖ ^ 2) ≤ C_A4 :=
    mul_le_mul hA4 (add_le_add ht1 ht2)
      (add_nonneg (div_nonneg (norm_nonneg _) (by linarith))
        (div_nonneg (norm_nonneg _) (sq_nonneg _)))
      (by norm_num)
  unfold P4Data.W
  linarith [hC23 ζ hζ]

/-- **Global Wiener-norm bound on `{Re ζ ≥ 0} \ {±i}`** (`spinnotes:K1`(2), `eq:K12`):
`(p4DataHat ζ).W ≤ C * (1 + max 0 (-log ‖ζ^2 + 1‖))`. -/
theorem p4DataHat_W_le_global (hk : K1PosHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, 0 ≤ ζ.re → ζ ≠ -Complex.I → ζ ≠ Complex.I →
      (p4DataHat ζ).W ≤ C * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := by
  obtain ⟨C_cor, hC_cor_pos, hC_cor⟩ := p4DataHat_W_corner_le hk
  obtain ⟨C_aw, hC_aw_pos, hC_aw⟩ := p4DataHat_W_away_bdd hk
  refine ⟨max C_aw (2 * C_cor), lt_of_lt_of_le hC_aw_pos (le_max_left _ _),
    fun ζ hζ hI1 hI2 => ?_⟩
  have hlog_nine_four : Real.log (9 / 4 : ℝ) ≤ 1 := by
    have h1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
  have h1sq : ∀ z : ℂ, z ^ 2 + 1 = (z + Complex.I) * (z - Complex.I) := fun z => by
    ring_nf; rw [Complex.I_sq]; ring
  by_cases h1 : ‖ζ + Complex.I‖ < 1 / 4
  · have him : ζ.im ≤ 0 := by
      have h := Complex.abs_im_le_norm (ζ + Complex.I)
      simp only [Complex.add_im, Complex.I_im] at h
      have h2 := (abs_le.mp (h.trans h1.le)).2
      linarith
    have hζmI : ‖ζ - Complex.I‖ ≤ 9 / 4 := by
      have heq : ζ - Complex.I = (ζ + Complex.I) - 2 * Complex.I := by ring
      rw [heq]
      calc ‖(ζ + Complex.I) - 2 * Complex.I‖
          ≤ ‖ζ + Complex.I‖ + ‖2 * Complex.I‖ := norm_sub_le _ _
        _ = ‖ζ + Complex.I‖ + 2 := by rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
        _ ≤ 9 / 4 := by linarith
    have hr_pos : 0 < ‖ζ + Complex.I‖ := norm_pos_iff.mpr (by intro h; apply hI1; linear_combination h)
    have hsq_pos : 0 < ‖ζ ^ 2 + 1‖ := by
      rw [h1sq, norm_mul]
      exact mul_pos hr_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hI2))
    have hsq_le : ‖ζ ^ 2 + 1‖ ≤ (9 / 4) * ‖ζ + Complex.I‖ := by
      rw [h1sq, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hζmI hr_pos.le
    have hlog_le : 1 + |Real.log ‖ζ + Complex.I‖| ≤ 2 * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := by
      have hnp : Real.log ‖ζ + Complex.I‖ ≤ 0 := Real.log_nonpos hr_pos.le (by linarith)
      rw [abs_of_nonpos hnp]
      have hmono := Real.log_le_log hsq_pos hsq_le
      rw [Real.log_mul (by norm_num) hr_pos.ne'] at hmono
      linarith [le_max_right (0 : ℝ) (-Real.log ‖ζ ^ 2 + 1‖),
        le_max_left (0 : ℝ) (-Real.log ‖ζ ^ 2 + 1‖)]
    calc (p4DataHat ζ).W
        ≤ C_cor * (1 + |Real.log ‖ζ + Complex.I‖|) := hC_cor ζ ⟨hζ, him⟩ hI1 h1.le
      _ ≤ C_cor * (2 * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖))) :=
          mul_le_mul_of_nonneg_left hlog_le hC_cor_pos.le
      _ = (2 * C_cor) * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := by ring
      _ ≤ max C_aw (2 * C_cor) * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [le_max_left (0 : ℝ) (-Real.log ‖ζ ^ 2 + 1‖)])
  · by_cases h2 : ‖ζ - Complex.I‖ < 1 / 4
    · set z : ℂ := starRingEnd ℂ ζ with hz_def
      have hz_re : 0 ≤ z.re := by simpa [hz_def] using hζ
      have hz_pI : ‖z + Complex.I‖ = ‖ζ - Complex.I‖ := by
        have : z + Complex.I = starRingEnd ℂ (ζ - Complex.I) := by simp [hz_def]
        rw [this, RCLike.norm_conj]
      have hz_mI : ‖z - Complex.I‖ = ‖ζ + Complex.I‖ := by
        have : z - Complex.I = starRingEnd ℂ (ζ + Complex.I) := by simp [hz_def]; ring
        rw [this, RCLike.norm_conj]
      have hz_sq : ‖z ^ 2 + 1‖ = ‖ζ ^ 2 + 1‖ := by
        have : z ^ 2 + 1 = starRingEnd ℂ (ζ ^ 2 + 1) := by simp [hz_def, map_pow]
        rw [this, RCLike.norm_conj]
      have hz_im : z.im ≤ 0 := by
        have h := Complex.abs_im_le_norm (z + Complex.I)
        simp only [Complex.add_im, Complex.I_im] at h
        have h3 := (abs_le.mp (h.trans (hz_pI ▸ h2).le)).2
        linarith
      have hz_ne1 : z ≠ -Complex.I := by
        intro h; apply hI2
        have := congrArg (starRingEnd ℂ) h; simpa [hz_def] using this
      have hz_ne2 : z ≠ Complex.I := by
        intro h; apply hI1
        have := congrArg (starRingEnd ℂ) h; simpa [hz_def] using this
      have hzmI_le : ‖z - Complex.I‖ ≤ 9 / 4 := by
        have heq : z - Complex.I = (z + Complex.I) - 2 * Complex.I := by ring
        rw [heq]
        calc ‖(z + Complex.I) - 2 * Complex.I‖
            ≤ ‖z + Complex.I‖ + ‖2 * Complex.I‖ := norm_sub_le _ _
          _ = ‖z + Complex.I‖ + 2 := by rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
          _ ≤ 9 / 4 := by linarith [hz_pI]
      have hr_pos : 0 < ‖z + Complex.I‖ := norm_pos_iff.mpr (by intro h; apply hz_ne1; linear_combination h)
      have hsq_pos : 0 < ‖z ^ 2 + 1‖ := by
        rw [h1sq, norm_mul]
        exact mul_pos hr_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne2))
      have hsq_le : ‖z ^ 2 + 1‖ ≤ (9 / 4) * ‖z + Complex.I‖ := by
        rw [h1sq, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hzmI_le hr_pos.le
      have hlog_le : 1 + |Real.log ‖z + Complex.I‖| ≤ 2 * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := by
        have hnp : Real.log ‖z + Complex.I‖ ≤ 0 := Real.log_nonpos hr_pos.le (by linarith [hz_pI])
        rw [abs_of_nonpos hnp]
        have hmono := Real.log_le_log hsq_pos hsq_le
        rw [Real.log_mul (by norm_num) hr_pos.ne', hz_sq] at hmono
        linarith [le_max_right (0 : ℝ) (-Real.log ‖ζ ^ 2 + 1‖),
          le_max_left (0 : ℝ) (-Real.log ‖ζ ^ 2 + 1‖)]
      rw [← p4DataHat_W_conj hζ, ← hz_def]
      calc (p4DataHat z).W
          ≤ C_cor * (1 + |Real.log ‖z + Complex.I‖|) := hC_cor z ⟨hz_re, hz_im⟩ hz_ne1 (hz_pI ▸ h2).le
        _ ≤ C_cor * (2 * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖))) :=
            mul_le_mul_of_nonneg_left hlog_le hC_cor_pos.le
        _ = (2 * C_cor) * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := by ring
        _ ≤ max C_aw (2 * C_cor) * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (by linarith [le_max_left (0 : ℝ) (-Real.log ‖ζ ^ 2 + 1‖)])
    · push Not at h1 h2
      have hge1 : 1 ≤ 1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖) := by
        linarith [le_max_left (0 : ℝ) (-Real.log ‖ζ ^ 2 + 1‖)]
      calc (p4DataHat ζ).W ≤ C_aw := hC_aw ζ hζ h1 h2
        _ ≤ max C_aw (2 * C_cor) := le_max_left _ _
        _ ≤ max C_aw (2 * C_cor) * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) :=
            le_mul_of_one_le_right (le_trans hC_aw_pos.le (le_max_left _ _)) hge1

/-- **Vertical end-cap / slit-strip growth `W_4(ζ_{b_t}(R + i y)) = O(1 + R)`** (`spinnotes:K1`(2),
`eq:K12`): there is a **universal** constant `C > 0` (independent of `b_t > 0`) such that for
every `b_t > 0` and every `b ∈ slitStrip bt`,
`(p4DataHat (zetaB (aOfBt bt) b)).W ≤ C * (1 + |b.re|)`. -/
theorem p4DataHat_W_zetaB_le (hk : K1PosHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt : ℝ}, 0 < bt → ∀ {b : ℂ}, b ∈ slitStrip bt →
      (p4DataHat (zetaB (aOfBt bt) b)).W ≤ C * (1 + |b.re|) := by
  obtain ⟨Cg, hCg_pos, hCg⟩ := p4DataHat_W_le_global hk
  refine ⟨Cg * (2 * π), by positivity, fun {bt} hbt {b} hb => ?_⟩
  set ζ : ℂ := zetaB (aOfBt bt) b with hζ_def
  have hζ_re : 0 < ζ.re := zetaB_re_pos hbt hb
  have hI1 : ζ ≠ -Complex.I := by intro h; rw [h] at hζ_re; simp at hζ_re
  have hI2 : ζ ≠ Complex.I := by intro h; rw [h] at hζ_re; simp at hζ_re
  have hcosh_le : ‖Complex.cosh ((π : ℂ) * b)‖ ≤ Real.exp (π * |b.re|) := by
    have h1 := bCoth_norm_cosh_le_cosh_re ((π : ℂ) * b)
    have hre : ((π : ℂ) * b).re = π * b.re := by simp
    rw [hre, ← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos] at h1
    refine h1.trans ?_
    rw [Real.cosh_eq]
    have hneg : Real.exp (-(π * |b.re|)) ≤ Real.exp (π * |b.re|) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, abs_nonneg b.re])
    linarith
  have hsq_ge : Real.exp (-(2 * π * |b.re|)) ≤ ‖ζ ^ 2 + 1‖ := by
    rw [hζ_def, zetaB_sq_add_one hb, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hA_pos : 0 < aOfBt bt := aOfBt_pos hbt
    rw [abs_of_pos (show 0 < 1 + aOfBt bt by linarith)]
    have hc_pos : 0 < ‖Complex.cosh ((π : ℂ) * b)‖ := norm_pos_iff.mpr (cosh_ne_zero hb.1)
    have hsq_c : ‖Complex.cosh ((π : ℂ) * b)‖ ^ 2 ≤ Real.exp (2 * π * |b.re|) := by
      have h2 := pow_le_pow_left₀ hc_pos.le hcosh_le 2
      have hexp2 : Real.exp (π * |b.re|) ^ 2 = Real.exp (2 * π * |b.re|) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rwa [hexp2] at h2
    calc Real.exp (-(2 * π * |b.re|))
        = 1 / Real.exp (2 * π * |b.re|) := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / ‖Complex.cosh ((π : ℂ) * b)‖ ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hsq_c
      _ ≤ (1 + aOfBt bt) / ‖Complex.cosh ((π : ℂ) * b)‖ ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hneg_log : -Real.log ‖ζ ^ 2 + 1‖ ≤ 2 * π * |b.re| := by
    have h1 := Real.log_le_log (Real.exp_pos _) hsq_ge
    rw [Real.log_exp] at h1
    linarith
  have hmax : 1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖) ≤ 2 * π * (1 + |b.re|) := by
    have hpi : 3 < π := Real.pi_gt_three
    have : max 0 (-Real.log ‖ζ ^ 2 + 1‖) ≤ 2 * π * |b.re| :=
      max_le (by positivity) hneg_log
    nlinarith
  calc (p4DataHat ζ).W
      ≤ Cg * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := hCg ζ hζ_re.le hI1 hI2
    _ ≤ Cg * (2 * π * (1 + |b.re|)) := mul_le_mul_of_nonneg_left hmax hCg_pos.le
    _ = Cg * (2 * π) * (1 + |b.re|) := by ring

/-- **Strip-edge Wiener growth `W_4(-i/s) = O(1 + u_0(s))`** (`spinnotes:K1`(2)). -/
theorem p4Edge_W_le_edgeU0 (hk : K1PosHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ioo (0 : ℝ) 1, (p4Edge s).W ≤ C * (1 + edgeU0 s) := by
  obtain ⟨Cg, hCg_pos, hCg⟩ := p4DataHat_W_le_global hk
  refine ⟨Cg * (2 * π), by positivity, fun s hs => ?_⟩
  set ζ : ℂ := -Complex.I / (s : ℂ) with hζ_def
  rw [← p4DataHat_edge hs.1 hs.2, ← hζ_def]
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.1.ne'
  have hre : 0 ≤ ζ.re := by rw [hζ_def, Complex.div_ofReal_re]; simp
  have hI1 : ζ ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h
    rw [hζ_def, Complex.div_ofReal_im] at this
    simp only [Complex.neg_im, Complex.I_im] at this
    have : s = 1 := by field_simp [hs.1.ne'] at this; linarith
    linarith [hs.2]
  have hI2 : ζ ≠ Complex.I := by
    intro h; have := congrArg Complex.im h
    rw [hζ_def, Complex.div_ofReal_im] at this
    simp only [Complex.neg_im, Complex.I_im] at this
    have hpos : (0 : ℝ) < (-1) / s := by linarith
    have : (-1 : ℝ) / s < 0 := div_neg_of_neg_of_pos (by norm_num) hs.1
    linarith
  have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hu_nn : 0 ≤ edgeU0 s := by
    unfold edgeU0
    exact div_nonneg (Real.arsinh_nonneg_iff.mpr
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs.1.le) (Real.sqrt_nonneg _))) Real.pi_pos.le
  have hsq_eq : ‖ζ ^ 2 + 1‖ = (1 - s ^ 2) / s ^ 2 := by
    have hcalc : ζ ^ 2 + 1 = (((s ^ 2 - 1) / s ^ 2 : ℝ) : ℂ) := by
      rw [hζ_def]; push_cast; field_simp [hsC]; ring_nf; rw [Complex.I_sq]
    rw [hcalc, Complex.norm_real, Real.norm_eq_abs,
      show (s ^ 2 - 1) / s ^ 2 = -((1 - s ^ 2) / s ^ 2) by ring, abs_neg,
      abs_of_pos (div_pos h1ms2 (sq_pos_of_pos hs.1))]
  have hsh_sq : Real.sinh (π * edgeU0 s) ^ 2 = 2 * s ^ 2 / (1 - s ^ 2) := by
    unfold edgeU0
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh, div_pow, mul_pow,
      Real.sq_sqrt zero_le_two, Real.sq_sqrt h1ms2.le]
  have hsh_le_exp : Real.sinh (π * edgeU0 s) ≤ Real.exp (π * edgeU0 s) := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-(π * edgeU0 s)), Real.exp_pos (π * edgeU0 s)]
  have hsh_sq_le : Real.sinh (π * edgeU0 s) ^ 2 ≤ Real.exp (2 * π * edgeU0 s) := by
    have h1 := pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by positivity)) hsh_le_exp 2
    have h2 : Real.exp (π * edgeU0 s) ^ 2 = Real.exp (2 * π * edgeU0 s) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rwa [h2] at h1
  have hsq_ge : Real.exp (-(2 * π * edgeU0 s)) ≤ ‖ζ ^ 2 + 1‖ := by
    rw [hsq_eq]
    have h2s : 2 * s ^ 2 / (1 - s ^ 2) ≤ Real.exp (2 * π * edgeU0 s) := hsh_sq ▸ hsh_sq_le
    have hinv : 2 * Real.exp (-(2 * π * edgeU0 s)) ≤ (1 - s ^ 2) / s ^ 2 := by
      rw [Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hs.1)]
      have h3 := (div_le_iff₀ h1ms2).mp h2s
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (Real.exp_pos (2 * π * edgeU0 s)).le)
      have h5 : (Real.exp (2 * π * edgeU0 s))⁻¹ * (Real.exp (2 * π * edgeU0 s) * (1 - s ^ 2)) =
          1 - s ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
      linarith
    linarith [Real.exp_pos (-(2 * π * edgeU0 s))]
  have hneg_log : -Real.log ‖ζ ^ 2 + 1‖ ≤ 2 * π * edgeU0 s := by
    have h1 := Real.log_le_log (Real.exp_pos _) hsq_ge
    rw [Real.log_exp] at h1
    linarith
  have hmax : 1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖) ≤ 2 * π * (1 + edgeU0 s) := by
    have hpi : 3 < π := Real.pi_gt_three
    have : max 0 (-Real.log ‖ζ ^ 2 + 1‖) ≤ 2 * π * edgeU0 s := max_le (by positivity) hneg_log
    nlinarith
  calc (p4DataHat ζ).W
      ≤ Cg * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := hCg ζ hre hI1 hI2
    _ ≤ Cg * (2 * π * (1 + edgeU0 s)) := mul_le_mul_of_nonneg_left hmax hCg_pos.le
    _ = Cg * (2 * π) * (1 + edgeU0 s) := by ring

lemma edgeU0_le_edgeU_add_one {A : ℝ} (hA : 0 ≤ A) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    edgeU0 s ≤ edgeU A s + 1 := by
  have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith
  have hsh0 : Real.sinh (π * edgeU0 s) = √2 * s / √(1 - s ^ 2) := by
    unfold edgeU0; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
  have hsh0_nn : 0 ≤ Real.sinh (π * edgeU0 s) := by rw [hsh0]; positivity
  have hshA : Real.sinh (π * edgeU A s) = √((1 + A) / 2) * Real.sinh (π * edgeU0 s) := by
    unfold edgeU; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
  have hshA_ge : Real.sinh (π * edgeU0 s) ≤ √2 * Real.sinh (π * edgeU A s) := by
    rw [hshA, ← mul_assoc]
    have h1 : 1 ≤ √2 * √((1 + A) / 2) := by
      rw [← Real.sqrt_mul zero_le_two, Real.one_le_sqrt]; linarith
    nlinarith
  have hcosh1_ge : √2 ≤ Real.cosh 1 := by
    have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hne : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have h1 : Real.cosh 1 = (Real.exp 1 + (Real.exp 1)⁻¹) / 2 := by
      rw [Real.cosh_eq, Real.exp_neg]
    have hinv : 1 / 3 ≤ (Real.exp 1)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hne (by linarith [Real.exp_one_lt_d9])
    have hch : 1415 / 1000 ≤ Real.cosh 1 := by
      have : (5 / 2 + 1 / 3) / 2 ≤ (Real.exp 1 + (Real.exp 1)⁻¹) / 2 := by linarith
      linarith
    have hs2 : √2 ≤ 1415 / 1000 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith
  have hshA_nn : 0 ≤ Real.sinh (π * edgeU A s) := by
    rw [hshA]; exact mul_nonneg (Real.sqrt_nonneg _) hsh0_nn
  have hsh_add : Real.sinh (π * edgeU0 s) ≤ Real.sinh (π * (edgeU A s + 1)) := by
    have h1 : Real.sinh (π * edgeU A s + 1) =
        Real.sinh (π * edgeU A s) * Real.cosh 1 + Real.cosh (π * edgeU A s) * Real.sinh 1 :=
      Real.sinh_add _ _
    have h2 : √2 * Real.sinh (π * edgeU A s) ≤ Real.sinh (π * edgeU A s + 1) := by
      rw [h1]
      have hsh1_nn : 0 ≤ Real.sinh 1 := Real.sinh_nonneg_iff.mpr zero_le_one
      have hch_nn : 0 ≤ Real.cosh (π * edgeU A s) := (Real.cosh_pos _).le
      nlinarith
    have h3 : Real.sinh (π * edgeU A s + 1) ≤ Real.sinh (π * (edgeU A s + 1)) :=
      Real.sinh_strictMono.monotone (by nlinarith [Real.pi_gt_three])
    exact hshA_ge.trans (h2.trans h3)
  have hpi := Real.sinh_strictMono.le_iff_le.mp hsh_add
  exact (mul_le_mul_iff_right₀ Real.pi_pos).mp hpi

/-- **Strip-edge Wiener growth `W_4(-i/s) = O(1 + u(s; A))` uniformly for all `A ≥ 0`**
(`spinnotes:K1`(2), directly discharging the `S.W ≤ CW * (1 + u)` hypothesis of `spinZ_eqK14_paper`). -/
theorem p4Edge_W_le_edgeU (hk : K1PosHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ}, 0 ≤ A → ∀ s ∈ Ioo (0 : ℝ) 1,
      (p4Edge s).W ≤ C * (1 + edgeU A s) := by
  obtain ⟨C, hC_pos, hC⟩ := p4Edge_W_le_edgeU0 hk
  refine ⟨2 * C, by positivity, fun {A} hA s hs => ?_⟩
  have h1 := edgeU0_le_edgeU_add_one hA hs.1 hs.2
  have huA_nn : 0 ≤ edgeU A s := by
    unfold edgeU
    have hsh0 : 0 ≤ Real.sinh (π * edgeU0 s) := by
      unfold edgeU0; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs.1.le) (Real.sqrt_nonneg _)
    exact div_nonneg (Real.arsinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg _) hsh0)) Real.pi_pos.le
  calc (p4Edge s).W ≤ C * (1 + edgeU0 s) := hC s hs
    _ ≤ C * (2 * (1 + edgeU A s)) := mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
    _ = (2 * C) * (1 + edgeU A s) := by ring

/-- Pointwise bound `‖S.h‖ ≤ S.W` for any `S : P4Data` with `‖S.w‖ < 1` and `‖S.qs‖ ≤ 1`. -/
lemma P4Data.norm_h_le_W (S : P4Data) (hw : ‖S.w‖ < 1) (hqs : ‖S.qs‖ ≤ 1) : ‖S.h‖ ≤ S.W := by
  have hq : ‖S.w * S.qs‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hqs (norm_nonneg _)).trans_lt (by rwa [mul_one])
  have hsum := S.hasSum_P hq
  have hnorm_sum := (S.summable_and_tsum_norm_taylorCoeff_le hw).1
  have hterm : ∀ r : ℕ, ‖S.taylorCoeff r * S.qs ^ r‖ ≤ ‖S.taylorCoeff r‖ := fun r => by
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hqs) (norm_nonneg _)).trans
      (le_of_eq (mul_one _))
  have hsum_n : Summable fun r => ‖S.taylorCoeff r * S.qs ^ r‖ :=
    hnorm_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  unfold P4Data.h
  rw [← hsum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum_n).trans
    ((hsum_n.tsum_le_tsum hterm hnorm_sum).trans (S.tsum_norm_taylorCoeff_le_W hw hqs))

/-- **Linear cap growth of `h_4(ζ_{b_t}(b))`** (`spinnotes:K1`(2) parenthetical for harmonic
subtraction in `spinnotes:L3a`): `‖(p4DataHat (zetaB (aOfBt bt) b)).h‖ ≤ C * (1 + |b.re|)`. -/
theorem norm_h4Hat_zetaB_le (hk : K1PosHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt : ℝ}, 0 < bt → ∀ {b : ℂ}, b ∈ slitStrip bt →
      ‖(p4DataHat (zetaB (aOfBt bt) b)).h‖ ≤ C * (1 + |b.re|) := by
  obtain ⟨C, hC_pos, hC⟩ := p4DataHat_W_zetaB_le hk
  refine ⟨C, hC_pos, fun {bt} hbt {b} hb => ?_⟩
  have hζ := zetaB_re_pos hbt hb
  exact ((p4DataHat (zetaB (aOfBt bt) b)).norm_h_le_W (norm_p4DataHat_w_lt_one hk hζ)
    (norm_p4DataHat_qs_le_one hζ.le)).trans (hC hbt hb)

/-! ### Section 5: Multiplied slice `p4MultSlice` — holomorphy, growth, PJ, `eq:K14`, and inversion -/

/-- The `P_4`-multiplied `(N, μ)`-step slice on `Ω_{b_t}` (`spinnotes:K1`(2), `isl:eq-H5`):
`F^{(M_4, k)}_{Φ, j}(b) = ∑' n, m_n(ζ_{b_t}(b)) H^{(8, N, μ)}_{Φ, j + k + n}(b)`
with `Δ = j / (2 a)` and `m_n(ζ) = multCoeff (a * Δ) (p4DataHat ζ).P n`. -/
noncomputable def p4MultSlice (bt a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (b : ℂ) : ℂ :=
  let Δ : ℝ := (j : ℝ) / (2 * a)
  multSlice a Φ N μ j k (multCoeff (a * Δ) (p4DataHat (zetaB (aOfBt bt) b)).P) b

/-- **Vertical end-cap / slit-strip exponential-linear growth of `F^{(M_4, k)}_{Φ, j}`**
(`spinnotes:K1`(2)): there is a universal constant `C_W > 0` such that for all `a ≥ 100`, `6 ∣ N`,
`1 ≤ N`, `1 ≤ μ`, `0 < bt`, `Φ ∈ SpinTestClass a`, and `b ∈ slitStrip bt`:
`‖F^{(M_4, k)}_{Φ, j}(b)‖ ≤ 204800 π² N² μ a² M[Φ] exp(a Δ C_W (1 + |Re b|))`. -/
theorem norm_p4MultSlice_le (hk : K1PosHyp) :
    ∃ CW : ℝ, 0 < CW ∧ ∀ {bt a : ℝ}, 0 < bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {b : ℂ}, b ∈ slitStrip bt →
        let Δ : ℝ := (j : ℝ) / (2 * a)
        ‖p4MultSlice bt a Φ N μ j k b‖ ≤
          204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
            (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            Real.exp (a * Δ * CW * (1 + |b.re|)) := by
  obtain ⟨CW, hCW_pos, hCW⟩ := p4DataHat_W_zetaB_le hk
  refine ⟨CW, hCW_pos, fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ {b} hb => ?_⟩
  intro Δ
  set S : P4Data := p4DataHat (zetaB (aOfBt bt) b) with hS_def
  have hζ : 0 < (zetaB (aOfBt bt) b).re := zetaB_re_pos hbt hb
  have hw : ‖S.w‖ < 1 := norm_p4DataHat_w_lt_one hk hζ
  have hqs : ‖S.qs‖ ≤ 1 := norm_p4DataHat_qs_le_one hζ.le
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hB_def
  have hB_nn : 0 ≤ B := by
    rw [hB_def]
    have hmu_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
      integral_nonneg fun _ => abs_nonneg _
    positivity
  have hH_le : ∀ n : ℕ, ‖h8F a Φ N μ (j + k + n) b‖ ≤ B := fun n =>
    norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) hb.1.le hΦ
  have hsum_m := S.summable_norm_multCoeff hw (a * Δ)
  have hterm_le : ∀ n : ℕ, ‖multCoeff (a * Δ) S.P n * h8F a Φ N μ (j + k + n) b‖ ≤
      ‖multCoeff (a * Δ) S.P n‖ * B := fun n => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hH_le n) (norm_nonneg _)
  have hsum_t : Summable fun n : ℕ => ‖multCoeff (a * Δ) S.P n * h8F a Φ N μ (j + k + n) b‖ :=
    (hsum_m.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  have hΔ_nn : 0 ≤ a * Δ := by dsimp [Δ]; positivity
  have htsum_m : ∑' n, ‖multCoeff (a * Δ) S.P n‖ ≤ Real.exp (a * Δ * S.W) := by
    have h := S.tsum_norm_multCoeff_mul_le_W hw hqs a Δ
    rwa [abs_of_nonneg hΔ_nn] at h
  have hW_le : S.W ≤ CW * (1 + |b.re|) := hCW hbt hb
  unfold p4MultSlice multSlice
  rw [← hS_def]
  calc ‖∑' n, multCoeff (a * Δ) S.P n * h8F a Φ N μ (j + k + n) b‖
      ≤ ∑' n, ‖multCoeff (a * Δ) S.P n * h8F a Φ N μ (j + k + n) b‖ := norm_tsum_le_tsum_norm hsum_t
    _ ≤ ∑' n, ‖multCoeff (a * Δ) S.P n‖ * B := hsum_t.tsum_le_tsum hterm_le (hsum_m.mul_right B)
    _ = (∑' n, ‖multCoeff (a * Δ) S.P n‖) * B := tsum_mul_right
    _ ≤ Real.exp (a * Δ * S.W) * B := mul_le_mul_of_nonneg_right htsum_m hB_nn
    _ ≤ Real.exp (a * Δ * (CW * (1 + |b.re|))) * B :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hW_le hΔ_nn)) hB_nn
    _ = B * Real.exp (a * Δ * CW * (1 + |b.re|)) := by rw [mul_comm]; congr 2; ring

/-! #### Holomorphy, continuity, and conjugation of `multCoeff c (p4DataHat ζ).P n` -/

lemma multCoeff_symbolP_zero (c : ℝ) (g : ℕ → ℂ) (m : ℕ) :
    multCoeff c (symbolP 0 g) m = if m = 0 then 1 else 0 := by
  have h0 : symbolP 0 g = fun _ => 0 := by funext q; simp [symbolP]
  unfold multCoeff
  rw [h0]
  simp only [mul_zero, Complex.exp_zero]
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [iteratedDeriv_const]
    simp

lemma multCoeff_symbolP_succ (c : ℝ) (g : ℕ → ℂ) (K m : ℕ) :
    multCoeff c (symbolP (K + 1) g) m =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m,
        multCoeff c (symbolP K g) kl.1 *
          multCoeff c (fun q => g (K + 1) * q ^ (K + 1)) kl.2 := by
  have hsplit : symbolP (K + 1) g = fun q => symbolP K g q + g (K + 1) * q ^ (K + 1) := by
    funext q; unfold symbolP
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos K)]
  have hmul : (fun q => Complex.exp ((c : ℂ) * symbolP (K + 1) g q)) =
      (fun q => Complex.exp ((c : ℂ) * symbolP K g q)) *
        (fun q => Complex.exp ((c : ℂ) * (g (K + 1) * q ^ (K + 1)))) := by
    funext q; rw [hsplit, Pi.mul_apply, mul_add, Complex.exp_add]
  have h1 : ContDiffAt ℂ m (fun q => Complex.exp ((c : ℂ) * symbolP K g q)) 0 := by
    have hd : Differentiable ℂ (fun q => Complex.exp ((c : ℂ) * symbolP K g q)) :=
      ((differentiable_symbolP K g).const_mul (c : ℂ)).cexp
    exact hd.contDiff.contDiffAt
  have h2 : ContDiffAt ℂ m (fun q => Complex.exp ((c : ℂ) * (g (K + 1) * q ^ (K + 1)))) 0 := by
    have hd : Differentiable ℂ (fun q => Complex.exp ((c : ℂ) * (g (K + 1) * q ^ (K + 1)))) := by
      fun_prop
    exact hd.contDiff.contDiffAt
  unfold multCoeff
  rw [hmul]
  exact taylorCoeff0_mul h1 h2

lemma differentiableOn_multCoeff_symbolP (c : ℝ) (g : ℕ → ℂ → ℂ) {U : Set ℂ} :
    ∀ K : ℕ, (∀ r : ℕ, 1 ≤ r → r ≤ K → DifferentiableOn ℂ (g r) U) →
      ∀ m : ℕ, DifferentiableOn ℂ (fun ζ => multCoeff c (symbolP K (fun r => g r ζ)) m) U := by
  intro K
  induction K with
  | zero =>
    intro _ m
    have heq : (fun ζ => multCoeff c (symbolP 0 (fun r => g r ζ)) m) =
        fun _ => if m = 0 then (1 : ℂ) else 0 := funext fun ζ => multCoeff_symbolP_zero c _ m
    rw [heq]; exact differentiableOn_const _
  | succ K ih =>
    intro hg m
    have heq : (fun ζ => multCoeff c (symbolP (K + 1) (fun r => g r ζ)) m) =
        fun ζ => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m,
          multCoeff c (symbolP K (fun r => g r ζ)) kl.1 *
            multCoeff c (fun q => g (K + 1) ζ * q ^ (K + 1)) kl.2 :=
      funext fun ζ => multCoeff_symbolP_succ c (fun r => g r ζ) K m
    rw [heq]
    refine DifferentiableOn.fun_sum fun kl _ => ?_
    refine (ih (fun r hr1 hr2 => hg r hr1 (hr2.trans (Nat.le_succ K))) kl.1).mul ?_
    have hmono : (fun ζ => multCoeff c (fun q => g (K + 1) ζ * q ^ (K + 1)) kl.2) =
        fun ζ => if (K + 1) ∣ kl.2 then
          ((c : ℂ) * g (K + 1) ζ) ^ (kl.2 / (K + 1)) / (kl.2 / (K + 1)).factorial else 0 :=
      funext fun ζ => multCoeff_monomial c (g (K + 1) ζ) (Nat.succ_pos K) kl.2
    rw [hmono]
    by_cases hdvd : (K + 1) ∣ kl.2
    · simp only [hdvd, ↓reduceIte]
      exact ((((hg (K + 1) (Nat.succ_pos K) le_rfl).const_mul (c : ℂ)).pow _).div_const _)
    · simp only [hdvd, ↓reduceIte]
      exact differentiableOn_const 0

lemma continuousOn_multCoeff_symbolP (c : ℝ) (g : ℕ → ℂ → ℂ) {U : Set ℂ} :
    ∀ K : ℕ, (∀ r : ℕ, 1 ≤ r → r ≤ K → ContinuousOn (g r) U) →
      ∀ m : ℕ, ContinuousOn (fun ζ => multCoeff c (symbolP K (fun r => g r ζ)) m) U := by
  intro K
  induction K with
  | zero =>
    intro _ m
    have heq : (fun ζ => multCoeff c (symbolP 0 (fun r => g r ζ)) m) =
        fun _ => if m = 0 then (1 : ℂ) else 0 := funext fun ζ => multCoeff_symbolP_zero c _ m
    rw [heq]; exact continuousOn_const
  | succ K ih =>
    intro hg m
    have heq : (fun ζ => multCoeff c (symbolP (K + 1) (fun r => g r ζ)) m) =
        fun ζ => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m,
          multCoeff c (symbolP K (fun r => g r ζ)) kl.1 *
            multCoeff c (fun q => g (K + 1) ζ * q ^ (K + 1)) kl.2 :=
      funext fun ζ => multCoeff_symbolP_succ c (fun r => g r ζ) K m
    rw [heq]
    refine Finset.induction_on (Finset.HasAntidiagonal.antidiagonal m)
      (by simp only [Finset.sum_empty]; exact continuousOn_const)
      fun kl s hkl hs => ?_
    simp_rw [Finset.sum_insert hkl]
    refine ContinuousOn.add ?_ hs
    refine (ih (fun r hr1 hr2 => hg r hr1 (hr2.trans (Nat.le_succ K))) kl.1).mul ?_
    have hmono : (fun ζ => multCoeff c (fun q => g (K + 1) ζ * q ^ (K + 1)) kl.2) =
        fun ζ => if (K + 1) ∣ kl.2 then
          ((c : ℂ) * g (K + 1) ζ) ^ (kl.2 / (K + 1)) / (kl.2 / (K + 1)).factorial else 0 :=
      funext fun ζ => multCoeff_monomial c (g (K + 1) ζ) (Nat.succ_pos K) kl.2
    rw [hmono]
    by_cases hdvd : (K + 1) ∣ kl.2
    · simp only [hdvd, ↓reduceIte]
      exact ((continuousOn_const.mul (hg (K + 1) (Nat.succ_pos K) le_rfl)).pow _).div_const _
    · simp only [hdvd, ↓reduceIte]
      exact continuousOn_const

lemma conj_multCoeff_symbolP (c : ℝ) (g : ℕ → ℂ) :
    ∀ K m : ℕ,
      multCoeff c (symbolP K (fun r => starRingEnd ℂ (g r))) m =
        starRingEnd ℂ (multCoeff c (symbolP K g) m) := by
  intro K
  induction K with
  | zero =>
    intro m
    rw [multCoeff_symbolP_zero, multCoeff_symbolP_zero]
    split_ifs <;> simp
  | succ K ih =>
    intro m
    rw [multCoeff_symbolP_succ, multCoeff_symbolP_succ, map_sum]
    refine Finset.sum_congr rfl fun kl _ => ?_
    rw [ih kl.1, map_mul]
    congr 1
    rw [multCoeff_monomial c _ (Nat.succ_pos K), multCoeff_monomial c _ (Nat.succ_pos K)]
    split_ifs <;> simp [map_div₀, map_pow, map_mul]

lemma P4Data.multCoeff_eq_symbolP (S : P4Data) (hw : ‖S.w‖ < 1) (c : ℝ) (n : ℕ) :
    multCoeff c S.P n = multCoeff c (symbolP n S.taylorCoeff) n := by
  have hR : 0 < 2 / (1 + ‖S.w‖) := zero_lt_one.trans (one_lt_p4_radius hw)
  have hAn : AnalyticAt ℂ S.P 0 :=
    (S.differentiableOn_P hw).analyticAt (Metric.ball_mem_nhds (0 : ℂ) hR)
  have hP0 : S.P 0 = 0 := by simp [P4Data.P]
  rw [multCoeff_eq_symbolP_of_le c hAn hP0 le_rfl]
  congr 1
  funext q
  unfold symbolP
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only
  rw [S.iteratedDeriv_P_div_factorial hw r]

lemma p4DataHat_fields_continuousOn :
    let U : Set ℂ := {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}
    ContinuousOn (fun ζ => (p4DataHat ζ).g1) U ∧
    ContinuousOn (fun ζ => (p4DataHat ζ).A4) U ∧
    ContinuousOn (fun ζ => (p4DataHat ζ).w) U ∧
    ContinuousOn (fun ζ => (p4DataHat ζ).g2) U ∧
    ContinuousOn (fun ζ => (p4DataHat ζ).g3) U ∧
    ContinuousOn (fun ζ => (p4DataHat ζ).qs) U := by
  intro U
  have hU_sub : U ⊆ {ζ : ℂ | 0 ≤ ζ.re} := fun _ h => h.1
  have hF : ContinuousOn FStarHat U := FStarHat_continuousOn.mono hU_sub
  have hz : ContinuousOn (fun w => 1 - Complex.exp (-FStarHat w)) U :=
    continuousOn_const.sub (Complex.continuous_exp.comp_continuousOn hF.neg)
  have hcs : ContinuousOn (fun w => csqrt (1 - Complex.exp (-FStarHat w))) U := fun ζ hζ =>
    ContinuousAt.comp_continuousWithinAt (g := csqrt)
      (f := fun w => 1 - Complex.exp (-FStarHat w))
      (csqrt_continuousAt_of_re_nonneg (one_sub_exp_neg_FStarHat_re_nonneg hζ.1)) (hz ζ hζ)
  have hB : ContinuousOn BC U := fun ζ hζ => (BC_differentiableAt hζ.1).continuousAt.continuousWithinAt
  have hτ : ContinuousOn tauC U := fun ζ hζ =>
    (differentiableAt_tau (add_one_ne_zero_of_re_nonneg hζ.1)).continuousAt.continuousWithinAt
  have hg1 : ContinuousOn (fun ζ => (p4DataHat ζ).g1) U :=
    ((continuousOn_const.mul bCothHat_continuousOn).sub continuousOn_const).mul
      (Complex.continuous_exp.comp_continuousOn hF)
  have hA4 : ContinuousOn (fun ζ => (p4DataHat ζ).A4) U :=
    (((hB.pow 6).mul continuousOn_const).mul hz).mul
      (continuousOn_const.add ((continuousOn_const.mul hcs).mul hτ))
  have hw : ContinuousOn (fun ζ => (p4DataHat ζ).w) U :=
    Complex.continuous_exp.comp_continuousOn (eaHat_continuousOn.mono hU_sub).neg
  have hg_poly : ∀ c : Fin 5 → ℝ, ContinuousOn
      (fun ζ => BC ζ ^ 3 * (1 - Complex.exp (-FStarHat ζ)) ^ 2 * pOmB c (tauC ζ) (BC ζ)) U := by
    intro c
    have hp : ContinuousOn (fun w => pOmB c (tauC w) (BC w)) U := by
      unfold pOmB
      exact (continuousOn_const.add (continuousOn_const.mul hτ)).add
        ((continuousOn_const.sub hB).mul
          ((continuousOn_const.add (continuousOn_const.mul hτ)).add
            (continuousOn_const.mul (hτ.pow 2))))
    exact ((hB.pow 3).mul (hz.pow 2)).mul hp
  have hqs : ContinuousOn (fun ζ => (p4DataHat ζ).qs) U :=
    Complex.continuous_exp.comp_continuousOn hF.neg
  exact ⟨hg1, hA4, hw, hg_poly p2Tuple, hg_poly p3Tuple, hqs⟩

lemma multCoeff_p4DataHat_differentiableOn (hk : K1PosHyp) (c : ℝ) (n : ℕ) :
    DifferentiableOn ℂ (fun ζ => multCoeff c (p4DataHat ζ).P n) {ζ : ℂ | 0 < ζ.re} := by
  obtain ⟨hg1, hA4, hw, hg2, hg3, hqs⟩ := p4DataHat_fields_differentiableOn
  have htc : ∀ r : ℕ, 1 ≤ r → r ≤ n →
      DifferentiableOn ℂ (fun ζ => (p4DataHat ζ).taylorCoeff r) {ζ : ℂ | 0 < ζ.re} := by
    intro r _ _
    match r with
    | 0 => exact differentiableOn_const 0
    | 1 =>
      intro ζ hζ
      have hne : 1 - (p4DataHat ζ).w * (p4DataHat ζ).qs ≠ 0 :=
        sub_ne_zero.mpr ((p4DataHat ζ).w_mul_qs_ne_one (norm_p4DataHat_w_lt_one hk hζ)
          (norm_p4DataHat_qs_le_one hζ.le)).symm
      have hden := ((differentiableWithinAt_const (1 : ℂ)).sub ((hw ζ hζ).mul (hqs ζ hζ))).pow 2
      have h1 := (hg1 ζ hζ).add ((hA4 ζ hζ).mul ((hw ζ hζ).sub ((hw ζ hζ).div hden (pow_ne_zero 2 hne))))
      have h2 := h1.sub (((differentiableWithinAt_const (2 : ℂ)).mul (hg2 ζ hζ)).mul (hqs ζ hζ))
      exact h2.sub (((differentiableWithinAt_const (3 : ℂ)).mul (hg3 ζ hζ)).mul ((hqs ζ hζ).pow 2))
    | 2 => exact (hA4.mul (hw.pow 2)).add hg2
    | 3 => exact (hA4.mul (hw.pow 3)).add hg3
    | k + 4 => exact hA4.mul (hw.pow (k + 4))
  have hpoly := differentiableOn_multCoeff_symbolP c (fun r ζ => (p4DataHat ζ).taylorCoeff r) n htc n
  refine hpoly.congr fun ζ hζ => ?_
  exact (p4DataHat ζ).multCoeff_eq_symbolP (norm_p4DataHat_w_lt_one hk hζ) c n

lemma multCoeff_p4DataHat_continuousOn (hk : K1PosHyp) (c : ℝ) (n : ℕ) :
    ContinuousOn (fun ζ => multCoeff c (p4DataHat ζ).P n)
      ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
  obtain ⟨hg1, hA4, hw, hg2, hg3, hqs⟩ := p4DataHat_fields_continuousOn
  set U : Set ℂ := {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}
  have htc : ∀ r : ℕ, 1 ≤ r → r ≤ n →
      ContinuousOn (fun ζ => (p4DataHat ζ).taylorCoeff r) U := by
    intro r _ _
    match r with
    | 0 => exact continuousOn_const
    | 1 =>
      intro ζ hζ
      have hne : 1 - (p4DataHat ζ).w * (p4DataHat ζ).qs ≠ 0 :=
        sub_ne_zero.mpr ((p4DataHat ζ).w_mul_qs_ne_one
          (norm_p4DataHat_w_lt_one_closed hk hζ.1 (fun h => hζ.2 (Or.inl h))
            (fun h => hζ.2 (Or.inr h)))
          (norm_p4DataHat_qs_le_one hζ.1)).symm
      have hden := ((continuousWithinAt_const (b := (1 : ℂ))).sub ((hw ζ hζ).mul (hqs ζ hζ))).pow 2
      have h1 := (hg1 ζ hζ).add ((hA4 ζ hζ).mul ((hw ζ hζ).sub ((hw ζ hζ).div hden (pow_ne_zero 2 hne))))
      have h2 := h1.sub (((continuousWithinAt_const (b := (2 : ℂ))).mul (hg2 ζ hζ)).mul (hqs ζ hζ))
      exact h2.sub (((continuousWithinAt_const (b := (3 : ℂ))).mul (hg3 ζ hζ)).mul ((hqs ζ hζ).pow 2))
    | 2 => exact (hA4.mul (hw.pow 2)).add hg2
    | 3 => exact (hA4.mul (hw.pow 3)).add hg3
    | k + 4 => exact hA4.mul (hw.pow (k + 4))
  have hpoly := continuousOn_multCoeff_symbolP c (fun r ζ => (p4DataHat ζ).taylorCoeff r) n htc n
  refine hpoly.congr fun ζ hζ => ?_
  exact (p4DataHat ζ).multCoeff_eq_symbolP
    (norm_p4DataHat_w_lt_one_closed hk hζ.1 (fun h => hζ.2 (Or.inl h)) (fun h => hζ.2 (Or.inr h))) c n

lemma multCoeff_p4DataHat_conj (hk : K1PosHyp) (c : ℝ) (n : ℕ) {ζ : ℂ} (hζ : 0 ≤ ζ.re)
    (hI1 : ζ ≠ -Complex.I) (hI2 : ζ ≠ Complex.I) :
    multCoeff c (p4DataHat (starRingEnd ℂ ζ)).P n =
      starRingEnd ℂ (multCoeff c (p4DataHat ζ).P n) := by
  have hc_re : 0 ≤ (starRingEnd ℂ ζ).re := by simpa using hζ
  have hc_I1 : starRingEnd ℂ ζ ≠ -Complex.I := by
    intro h; apply hI2; have := congrArg (starRingEnd ℂ) h; simpa using this
  have hc_I2 : starRingEnd ℂ ζ ≠ Complex.I := by
    intro h; apply hI1; have := congrArg (starRingEnd ℂ) h; simpa using this
  rw [(p4DataHat (starRingEnd ℂ ζ)).multCoeff_eq_symbolP
      (norm_p4DataHat_w_lt_one_closed hk hc_re hc_I1 hc_I2) c n,
    (p4DataHat ζ).multCoeff_eq_symbolP (norm_p4DataHat_w_lt_one_closed hk hζ hI1 hI2) c n,
    ← conj_multCoeff_symbolP]
  congr 2
  funext r
  obtain ⟨hg1, hA4, hw, hg2, hg3, hqs⟩ := p4DataHat_conj_fields hζ
  match r with
  | 0 => simp [P4Data.taylorCoeff]
  | 1 =>
    simp only [P4Data.taylorCoeff, hg1, hA4, hw, hg2, hg3, hqs]
    simp [map_sub, map_add, map_mul, map_div₀, map_pow, map_ofNat]
  | 2 =>
    simp only [P4Data.taylorCoeff, hA4, hw, hg2]
    simp [map_add, map_mul, map_pow]
  | 3 =>
    simp only [P4Data.taylorCoeff, hA4, hw, hg3]
    simp [map_add, map_mul, map_pow]
  | k + 4 =>
    simp only [P4Data.taylorCoeff, hA4, hw]
    simp [map_mul, map_pow]

/-- Evenness of `p4MultSlice` on `slitStrip bt` (`spinnotes:K1`(2)). -/
theorem p4MultSlice_neg {bt a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {N : ℕ} (hN : 1 ≤ N) (μ j k : ℕ) {b : ℂ} :
    p4MultSlice bt a Φ N μ j k (-b) = p4MultSlice bt a Φ N μ j k b := by
  unfold p4MultSlice multSlice
  rw [zetaB_neg]
  refine tsum_congr fun n => ?_
  rw [(spinZ_H8_strip ha hΦ hN μ (j + k + n)).2.2 b]

/-- Real symmetry of `p4MultSlice` on `slitStrip bt` (`spinnotes:K1`(2)). -/
theorem p4MultSlice_conj (hk : K1PosHyp) {bt a : ℝ} (hbt : 0 < bt) (Φ : ℝ × ℝ → ℝ)
    (N μ j k : ℕ) {b : ℂ} (hb : b ∈ slitStrip bt) :
    p4MultSlice bt a Φ N μ j k (starRingEnd ℂ b) =
      starRingEnd ℂ (p4MultSlice bt a Φ N μ j k b) := by
  have hζ : 0 < (zetaB (aOfBt bt) b).re := zetaB_re_pos hbt hb
  have hI1 : zetaB (aOfBt bt) b ≠ -Complex.I := by intro h; rw [h] at hζ; simp at hζ
  have hI2 : zetaB (aOfBt bt) b ≠ Complex.I := by intro h; rw [h] at hζ; simp at hζ
  unfold p4MultSlice multSlice
  rw [zetaB_conj (sub_sinh_sq_mem_slitPlane hbt hb)]
  have hterm : ∀ n : ℕ,
      multCoeff (a * ((j : ℝ) / (2 * a))) (p4DataHat (starRingEnd ℂ (zetaB (aOfBt bt) b))).P n *
        h8F a Φ N μ (j + k + n) (starRingEnd ℂ b) =
      starRingEnd ℂ
        (multCoeff (a * ((j : ℝ) / (2 * a))) (p4DataHat (zetaB (aOfBt bt) b)).P n *
          h8F a Φ N μ (j + k + n) b) := fun n => by
    rw [multCoeff_p4DataHat_conj hk _ n hζ.le hI1 hI2, h8F_conj, map_mul]
  simp_rw [hterm]
  exact (Complex.conj_tsum _).symm

/-! #### Uniform local Cauchy bound and holomorphy of `p4MultSlice` -/

lemma P4Data.norm_multCoeff_cauchy_uniform (S : P4Data) {wmax M0 : ℝ}
    (hw0 : 0 ≤ wmax) (hw1 : wmax < 1) (hw : ‖S.w‖ ≤ wmax) (hqs : ‖S.qs‖ ≤ 1)
    (hM0 : ‖S.g1‖ + ‖S.A4‖ + ‖S.g2‖ + ‖S.g3‖ ≤ M0) (c : ℝ) (n : ℕ) :
    let ρ : ℝ := (1 + 2 / (1 + wmax)) / 2
    let M : ℝ := M0 * (ρ + (ρ / ((1 - wmax) / (1 + wmax)) + ρ / (1 - wmax) ^ 2) +
      (ρ ^ 2 + 2 * ρ) + (ρ ^ 3 + 3 * ρ))
    ‖multCoeff c S.P n‖ ≤ ρ⁻¹ ^ n * Real.exp (|c| * M) := by
  intro ρ M
  have h1pw : 0 < 1 + wmax := by linarith
  have h2div : 1 < 2 / (1 + wmax) := by rw [lt_div_iff₀ h1pw]; linarith
  have hρ_gt1 : 1 < ρ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  have hρ_lt : ρ < 2 / (1 + ‖S.w‖) := by
    have h1 : 2 / (1 + wmax) ≤ 2 / (1 + ‖S.w‖) :=
      div_le_div_of_nonneg_left zero_le_two (by linarith [norm_nonneg S.w]) (by linarith)
    dsimp [ρ]; linarith
  have hdiff_cl : DiffContOnCl ℂ (fun q => Complex.exp ((c : ℂ) * S.P q)) (Metric.ball 0 ρ) := by
    have hsub : closure (Metric.ball (0 : ℂ) ρ) ⊆ Metric.ball (0 : ℂ) (2 / (1 + ‖S.w‖)) := by
      rw [closure_ball (0 : ℂ) hρ_pos.ne']
      intro q hq
      rw [Metric.mem_closedBall, dist_zero_right] at hq
      rw [Metric.mem_ball, dist_zero_right]
      exact hq.trans_lt hρ_lt
    have hdiff_ball : DifferentiableOn ℂ (fun q => Complex.exp ((c : ℂ) * S.P q))
        (Metric.ball (0 : ℂ) (2 / (1 + ‖S.w‖))) :=
      ((S.differentiableOn_P (hw.trans_lt hw1)).const_mul (c : ℂ)).cexp
    exact (hdiff_ball.mono hsub).diffContOnCl
  have hC_sphere : ∀ q ∈ Metric.sphere (0 : ℂ) ρ,
      ‖Complex.exp ((c : ℂ) * S.P q)‖ ≤ Real.exp (|c| * M) := by
    intro q hq
    have hqn : ‖q‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hq
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre_le : ((c : ℂ) * S.P q).re ≤ |c| * ‖S.P q‖ := by
      calc ((c : ℂ) * S.P q).re ≤ ‖(c : ℂ) * S.P q‖ := Complex.re_le_norm _
        _ = |c| * ‖S.P q‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine hre_le.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c))
    have hden1 : (1 - wmax) / (1 + wmax) ≤ ‖1 - S.w * q‖ := by
      have hwq : ‖S.w * q‖ ≤ 2 * wmax / (1 + wmax) := by
        rw [norm_mul, hqn]
        have hρ_le : ρ ≤ 2 / (1 + wmax) := by dsimp [ρ]; linarith
        calc ‖S.w‖ * ρ ≤ wmax * (2 / (1 + wmax)) :=
              mul_le_mul hw hρ_le hρ_pos.le hw0
          _ = 2 * wmax / (1 + wmax) := by ring
      have htri : 1 - ‖S.w * q‖ ≤ ‖1 - S.w * q‖ := by
        have := norm_sub_norm_le (1 : ℂ) (S.w * q); rwa [norm_one] at this
      have hgap : (1 - wmax) / (1 + wmax) = 1 - 2 * wmax / (1 + wmax) := by
        field_simp [h1pw.ne']; ring
      linarith
    have hden2 : 1 - wmax ≤ ‖1 - S.w * S.qs‖ := by
      have hwqs : ‖S.w * S.qs‖ ≤ wmax := by
        rw [norm_mul]
        calc ‖S.w‖ * ‖S.qs‖ ≤ wmax * 1 := mul_le_mul hw hqs (norm_nonneg _) hw0
          _ = wmax := mul_one _
      have htri : 1 - ‖S.w * S.qs‖ ≤ ‖1 - S.w * S.qs‖ := by
        have := norm_sub_norm_le (1 : ℂ) (S.w * S.qs); rwa [norm_one] at this
      linarith
    have h1mw_pos : 0 < 1 - wmax := by linarith
    have hgap_pos : 0 < (1 - wmax) / (1 + wmax) := div_pos h1mw_pos h1pw
    have hg1_le : ‖S.g1‖ ≤ M0 := by linarith [norm_nonneg S.A4, norm_nonneg S.g2, norm_nonneg S.g3]
    have hA4_le : ‖S.A4‖ ≤ M0 := by linarith [norm_nonneg S.g1, norm_nonneg S.g2, norm_nonneg S.g3]
    have hg2_le : ‖S.g2‖ ≤ M0 := by linarith [norm_nonneg S.g1, norm_nonneg S.A4, norm_nonneg S.g3]
    have hg3_le : ‖S.g3‖ ≤ M0 := by linarith [norm_nonneg S.g1, norm_nonneg S.A4, norm_nonneg S.g2]
    have hw_le1 : ‖S.w‖ ≤ 1 := hw.trans hw1.le
    have hM0_nn : 0 ≤ M0 := by linarith [norm_nonneg S.g1, norm_nonneg S.A4, norm_nonneg S.g2, norm_nonneg S.g3]
    have ht1 : ‖S.g1 * q‖ ≤ M0 * ρ := by
      rw [norm_mul, hqn]; exact mul_le_mul_of_nonneg_right hg1_le hρ_pos.le
    have htA : ‖S.A4 * (S.w * q / (1 - S.w * q) - S.w * q / (1 - S.w * S.qs) ^ 2)‖ ≤
        M0 * (ρ / ((1 - wmax) / (1 + wmax)) + ρ / (1 - wmax) ^ 2) := by
      rw [norm_mul]
      have hnum : ‖S.w * q‖ ≤ ρ := by
        rw [norm_mul, hqn]
        exact (mul_le_mul_of_nonneg_right hw_le1 hρ_pos.le).trans (le_of_eq (one_mul _))
      have hf1 : ‖S.w * q / (1 - S.w * q)‖ ≤ ρ / ((1 - wmax) / (1 + wmax)) := by
        rw [norm_div]
        exact (div_le_div_of_nonneg_right hnum (hgap_pos.le.trans hden1)).trans
          (div_le_div_of_nonneg_left hρ_pos.le hgap_pos hden1)
      have hf2 : ‖S.w * q / (1 - S.w * S.qs) ^ 2‖ ≤ ρ / (1 - wmax) ^ 2 := by
        rw [norm_div, norm_pow]
        exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
          (div_le_div_of_nonneg_left hρ_pos.le (by positivity) (pow_le_pow_left₀ h1mw_pos.le hden2 2))
      have hsub : ‖S.w * q / (1 - S.w * q) - S.w * q / (1 - S.w * S.qs) ^ 2‖ ≤
          ρ / ((1 - wmax) / (1 + wmax)) + ρ / (1 - wmax) ^ 2 :=
        (norm_sub_le _ _).trans (add_le_add hf1 hf2)
      exact mul_le_mul hA4_le hsub (norm_nonneg _) hM0_nn
    have ht2 : ‖S.g2 * (q ^ 2 - 2 * S.qs * q)‖ ≤ M0 * (ρ ^ 2 + 2 * ρ) := by
      rw [norm_mul]
      have hq2 : ‖q ^ 2 - 2 * S.qs * q‖ ≤ ρ ^ 2 + 2 * ρ := by
        calc ‖q ^ 2 - 2 * S.qs * q‖
            ≤ ‖q ^ 2‖ + ‖2 * S.qs * q‖ := norm_sub_le _ _
          _ = ρ ^ 2 + 2 * ‖S.qs‖ * ρ := by
              rw [norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, hqn]
          _ ≤ ρ ^ 2 + 2 * 1 * ρ := by nlinarith
          _ = ρ ^ 2 + 2 * ρ := by ring
      exact mul_le_mul hg2_le hq2 (norm_nonneg _) hM0_nn
    have ht3 : ‖S.g3 * (q ^ 3 - 3 * S.qs ^ 2 * q)‖ ≤ M0 * (ρ ^ 3 + 3 * ρ) := by
      rw [norm_mul]
      have hqs2 : ‖S.qs‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hqs
      have hq3 : ‖q ^ 3 - 3 * S.qs ^ 2 * q‖ ≤ ρ ^ 3 + 3 * ρ := by
        calc ‖q ^ 3 - 3 * S.qs ^ 2 * q‖
            ≤ ‖q ^ 3‖ + ‖3 * S.qs ^ 2 * q‖ := norm_sub_le _ _
          _ = ρ ^ 3 + 3 * ‖S.qs‖ ^ 2 * ρ := by
              rw [norm_pow, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, hqn]
          _ ≤ ρ ^ 3 + 3 * 1 * ρ := by nlinarith
          _ = ρ ^ 3 + 3 * ρ := by ring
      exact mul_le_mul hg3_le hq3 (norm_nonneg _) hM0_nn
    unfold P4Data.P
    have htot := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 htA)) ht2)) ht3)
    dsimp only [M]
    linarith
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ_pos hdiff_cl hC_sphere
  unfold multCoeff
  rw [norm_div]
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hfacC : ‖(n.factorial : ℂ)‖ = n.factorial := by simp
  rw [hfacC, div_le_iff₀ hfac]
  calc ‖iteratedDeriv n (fun q => Complex.exp ((c : ℂ) * S.P q)) 0‖
      ≤ n.factorial * Real.exp (|c| * M) / ρ ^ n := hC
    _ = ρ⁻¹ ^ n * Real.exp (|c| * M) * n.factorial := by rw [inv_pow]; field_simp

lemma exists_local_cauchy_bound_p4DataHat (hk : K1PosHyp) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) :
    ∃ δ ρ M : ℝ, 0 < δ ∧ 1 < ρ ∧ 0 ≤ M ∧
      ∀ ζ ∈ {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}, ‖ζ - ζ₀‖ < δ →
        ∀ (c : ℝ) (n : ℕ), ‖multCoeff c (p4DataHat ζ).P n‖ ≤ ρ⁻¹ ^ n * Real.exp (|c| * M) := by
  set U : Set ℂ := {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}
  obtain ⟨hg1, hA4, hw, hg2, hg3, _⟩ := p4DataHat_fields_continuousOn
  have hw0 : ‖(p4DataHat ζ₀).w‖ < 1 :=
    norm_p4DataHat_w_lt_one_closed hk hζ₀.1 (fun h => hζ₀.2 (Or.inl h)) (fun h => hζ₀.2 (Or.inr h))
  set wmax : ℝ := (1 + ‖(p4DataHat ζ₀).w‖) / 2 with hwmax_def
  have hwmax_lt1 : wmax < 1 := by rw [hwmax_def]; linarith
  have hwmax_nn : 0 ≤ wmax := by rw [hwmax_def]; linarith [norm_nonneg (p4DataHat ζ₀).w]
  have hw_ev : ∀ᶠ ζ in 𝓝[U] ζ₀, ‖(p4DataHat ζ).w‖ < wmax :=
    (hw ζ₀ hζ₀).norm.tendsto.eventually (Iio_mem_nhds (by rw [hwmax_def]; linarith))
  set M0 : ℝ := ‖(p4DataHat ζ₀).g1‖ + ‖(p4DataHat ζ₀).A4‖ + ‖(p4DataHat ζ₀).g2‖ +
    ‖(p4DataHat ζ₀).g3‖ + 1 with hM0_def
  have hsum_cont : ContinuousWithinAt
      (fun ζ => ‖(p4DataHat ζ).g1‖ + ‖(p4DataHat ζ).A4‖ + ‖(p4DataHat ζ).g2‖ + ‖(p4DataHat ζ).g3‖)
      U ζ₀ := (((hg1 ζ₀ hζ₀).norm.add (hA4 ζ₀ hζ₀).norm).add (hg2 ζ₀ hζ₀).norm).add (hg3 ζ₀ hζ₀).norm
  have hM0_ev : ∀ᶠ ζ in 𝓝[U] ζ₀,
      ‖(p4DataHat ζ).g1‖ + ‖(p4DataHat ζ).A4‖ + ‖(p4DataHat ζ).g2‖ + ‖(p4DataHat ζ).g3‖ < M0 :=
    hsum_cont.tendsto.eventually (Iio_mem_nhds (by rw [hM0_def]; linarith))
  have hall_ev := hw_ev.and hM0_ev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := hall_ev
  set ρ : ℝ := (1 + 2 / (1 + wmax)) / 2 with hρ_def
  set M : ℝ := M0 * (ρ + (ρ / ((1 - wmax) / (1 + wmax)) + ρ / (1 - wmax) ^ 2) +
    (ρ ^ 2 + 2 * ρ) + (ρ ^ 3 + 3 * ρ)) with hM_def
  have h1pw : 0 < 1 + wmax := by linarith
  have h2div : 1 < 2 / (1 + wmax) := by rw [lt_div_iff₀ h1pw]; linarith
  have hρ_gt1 : 1 < ρ := by rw [hρ_def]; linarith
  have hM0_nn : 0 ≤ M0 := by
    rw [hM0_def]; positivity
  have hM_nn : 0 ≤ M := by
    rw [hM_def]
    have h1mw : 0 < 1 - wmax := by linarith
    positivity
  refine ⟨δ, ρ, M, hδ_pos, hρ_gt1, hM_nn, fun ζ hζ hdist c n => ?_⟩
  have hball : dist ζ ζ₀ < δ := by rwa [dist_eq_norm]
  obtain ⟨hw_lt, hM_lt⟩ := hδ hball hζ
  exact (p4DataHat ζ).norm_multCoeff_cauchy_uniform hwmax_nn hwmax_lt1 hw_lt.le
    (norm_p4DataHat_qs_le_one hζ.1) hM_lt.le c n

/-- **Holomorphy of `p4MultSlice` on `slitStrip bt`** (`spinnotes:K1`(2)). -/
theorem p4MultSlice_differentiableOn (hk : K1PosHyp) {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a)
    {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    DifferentiableOn ℂ (p4MultSlice bt a Φ N μ j k) (slitStrip bt) := by
  intro b₀ hb₀
  set A : ℝ := aOfBt bt with hA_def
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔ_def
  set ζ₀ : ℂ := zetaB A b₀ with hζ₀_def
  have hζ₀_re : 0 < ζ₀.re := zetaB_re_pos hbt hb₀
  have hζ₀_mem : ζ₀ ∈ {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I} := by
    refine ⟨hζ₀_re.le, ?_⟩
    rintro (h | h) <;> (rw [h] at hζ₀_re; simp at hζ₀_re)
  obtain ⟨δ, ρ, M, hδ_pos, hρ_gt1, _, hCauchy⟩ := exists_local_cauchy_bound_p4DataHat hk hζ₀_mem
  have hζ_cont : ContinuousAt (zetaB A) b₀ := (zetaB_differentiableAt_slit hbt hb₀).continuousAt
  have hball_mem : Metric.ball ζ₀ δ ∈ 𝓝 (zetaB A b₀) := Metric.ball_mem_nhds ζ₀ hδ_pos
  have hev_slit : ∀ᶠ b in 𝓝 b₀, b ∈ slitStrip bt := (isOpen_slitStrip bt).mem_nhds hb₀
  have hev_b : ∀ᶠ b in 𝓝 b₀, b ∈ slitStrip bt ∧ zetaB A b ∈ Metric.ball ζ₀ δ :=
    hev_slit.and (hζ_cont.tendsto.eventually hball_mem)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hev_b
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hB_def
  have hB_nn : 0 ≤ B := by
    rw [hB_def]
    have hmu_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
      integral_nonneg fun _ => abs_nonneg _
    positivity
  have hρ_inv_lt1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ_gt1
  have hu_sum : Summable fun n : ℕ => (ρ⁻¹ ^ n * Real.exp (|a * Δ| * M)) * B :=
    ((summable_geometric_of_lt_one (inv_nonneg.mpr (zero_le_one.trans hρ_gt1.le)) hρ_inv_lt1).mul_right
      (Real.exp (|a * Δ| * M))).mul_right B
  have hdiff_ball : DifferentiableOn ℂ (p4MultSlice bt a Φ N μ j k) (Metric.ball b₀ r) := by
    unfold p4MultSlice multSlice
    refine Complex.differentiableOn_tsum_of_summable_norm hu_sum (fun n => ?_) Metric.isOpen_ball
      fun n b hb => ?_
    · intro b hb
      have hb_slit : b ∈ slitStrip bt := (hr_sub (Metric.mem_ball.mp hb)).1
      have h1 : DifferentiableAt ℂ (fun w => multCoeff (a * Δ) (p4DataHat (zetaB A w)).P n) b :=
        ((multCoeff_p4DataHat_differentiableOn hk (a * Δ) n).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (zetaB_re_pos hbt hb_slit))).comp
          b (zetaB_differentiableAt_slit hbt hb_slit)
      have h2 : DifferentiableAt ℂ (h8F a Φ N μ (j + k + n)) b :=
        (spinZ_H8_strip (by linarith) hΦ hN1 μ (j + k + n)).1.differentiableAt
          ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hb_slit.1)
      exact (h1.mul h2).differentiableWithinAt
    · obtain ⟨hb_slit, hb_ball⟩ := hr_sub (Metric.mem_ball.mp hb)
      have hζ_re : 0 < (zetaB A b).re := zetaB_re_pos hbt hb_slit
      have hζ_mem : zetaB A b ∈ {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I} := by
        refine ⟨hζ_re.le, ?_⟩
        rintro (h | h) <;> (rw [h] at hζ_re; simp at hζ_re)
      have hdist : ‖zetaB A b - ζ₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hb_ball
      rw [norm_mul]
      exact mul_le_mul (hCauchy (zetaB A b) hζ_mem hdist (a * Δ) n)
        (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) hb_slit.1.le hΦ)
        (norm_nonneg _) (by positivity)
  exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds b₀ hr_pos)).differentiableWithinAt

/-! #### Boundary limits of `zetaB` and `p4MultSlice` from `quarterStrip` -/

lemma zetaB_tendsto_slit_quarter {bt x : ℝ} (hbt : 0 < bt) (hx : bt < x) :
    let v := Real.sqrt (Real.sinh (π * x) ^ 2 - aOfBt bt) / Real.cosh (π * x)
    0 < v ∧ v < 1 ∧ slitX (aOfBt bt) v = x ∧
      Tendsto (zetaB (aOfBt bt)) (𝓝[quarterStrip] (x : ℂ)) (𝓝 (-Complex.I * (v : ℂ))) := by
  set A : ℝ := aOfBt bt with hA_def
  have hA_pos : 0 < A := aOfBt_pos hbt
  have hx_pos : 0 < x := hbt.trans hx
  have hS_gt : Real.sinh (π * bt) < Real.sinh (π * x) :=
    Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hx Real.pi_pos)
  have hS_pos : 0 < Real.sinh (π * x) := Real.sinh_pos_iff.mpr (by positivity)
  have hS2_gt : A < Real.sinh (π * x) ^ 2 := by
    unfold aOfBt at hA_def
    have hsb : 0 < Real.sinh (π * bt) := Real.sinh_pos_iff.mpr (by positivity)
    rw [hA_def]; nlinarith
  set r : ℝ := Real.sinh (π * x) ^ 2 - A with hr_def
  have hr_pos : 0 < r := sub_pos.mpr hS2_gt
  have hC_pos : 0 < Real.cosh (π * x) := Real.cosh_pos _
  set v : ℝ := Real.sqrt r / Real.cosh (π * x) with hv_def
  have hv0 : 0 < v := div_pos (Real.sqrt_pos.mpr hr_pos) hC_pos
  have hv1 : v < 1 := by
    rw [hv_def, div_lt_one hC_pos]
    have hC2 : Real.cosh (π * x) ^ 2 = 1 + Real.sinh (π * x) ^ 2 := by rw [Real.cosh_sq]; ring
    have hr_lt : r < Real.cosh (π * x) ^ 2 := by linarith
    have := Real.sqrt_lt_sqrt hr_pos.le hr_lt
    rwa [Real.sqrt_sq hC_pos.le] at this
  have hxv : slitX A v = x := by
    unfold slitX
    have hv2 : v ^ 2 = r / Real.cosh (π * x) ^ 2 := by
      rw [hv_def, div_pow, Real.sq_sqrt hr_pos.le]
    have hC2 : Real.cosh (π * x) ^ 2 = 1 + Real.sinh (π * x) ^ 2 := by rw [Real.cosh_sq]; ring
    have h1v2 : 1 - v ^ 2 = (1 + A) / Real.cosh (π * x) ^ 2 := by
      rw [hv2, hr_def, hC2]; field_simp [hC_pos.ne']; ring
    have hAv2 : A + v ^ 2 = (1 + A) * Real.sinh (π * x) ^ 2 / Real.cosh (π * x) ^ 2 := by
      rw [hv2, hr_def, hC2]; field_simp [hC_pos.ne']; ring
    have hquot : (A + v ^ 2) / (1 - v ^ 2) = Real.sinh (π * x) ^ 2 := by
      rw [hAv2, h1v2]; field_simp [hC_pos.ne', (show (1 + A) ≠ 0 by linarith)]
    rw [hquot, Real.sqrt_sq hS_pos.le, Real.arsinh_sinh]
    field_simp [Real.pi_pos.ne']
  refine ⟨hv0, hv1, hxv, ?_⟩
  let N : ℂ → ℂ := fun b => -(A - Complex.sinh (π * b) ^ 2)
  let D : ℂ → ℂ := fun b => Complex.cosh (π * b)
  have hN0 : N (x : ℂ) = (r : ℂ) := by
    simp only [N, hr_def]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
    push_cast; ring
  have hD0 : D (x : ℂ) = ((Real.cosh (π * x) : ℝ) : ℂ) := by
    simp only [D]; rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
  have hN_cont : ContinuousAt (fun b : ℂ => csqrt (N b)) (x : ℂ) := by
    have hslit : N (x : ℂ) ∈ Complex.slitPlane := by
      rw [hN0]; exact Or.inl (by simpa using hr_pos)
    exact ContinuousAt.comp (g := csqrt) (f := N) (continuousAt_cpow_const hslit) (by fun_prop)
  have hD_cont : ContinuousAt D (x : ℂ) := by dsimp [D]; fun_prop
  have hD_ne : D (x : ℂ) ≠ 0 := by rw [hD0]; exact_mod_cast hC_pos.ne'
  have hlim : Tendsto (fun b : ℂ => (-Complex.I * csqrt (N b)) / D b) (𝓝 (x : ℂ))
      (𝓝 ((-Complex.I * csqrt (r : ℂ)) / ((Real.cosh (π * x) : ℝ) : ℂ))) := by
    have := ((hN_cont.tendsto.const_mul (-Complex.I)).div hD_cont.tendsto hD_ne)
    rwa [hN0, hD0] at this
  have hval : (-Complex.I * csqrt (r : ℂ)) / ((Real.cosh (π * x) : ℝ) : ℂ) =
      -Complex.I * (v : ℂ) := by
    rw [csqrt_ofReal hr_pos.le, hv_def]; push_cast; ring
  rw [hval] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  obtain ⟨hsr, hsi, _, _⟩ := sinh_cosh_quadrant hb
  have him : ((A : ℂ) - Complex.sinh (π * b) ^ 2).im < 0 := by
    simp only [Complex.sub_im, Complex.ofReal_im, sq_im]
    nlinarith [mul_pos hsr hsi]
  show -Complex.I * csqrt (N b) / D b = zetaB A b
  unfold zetaB
  rw [csqrt_of_im_neg him]

lemma zetaB_tendsto_edge_quarter {bt u : ℝ} (hbt : 0 < bt) (hu : 0 < u) :
    let s := Real.sinh (π * u) / Real.sqrt (aOfBt bt + Real.cosh (π * u) ^ 2)
    0 < s ∧ s < 1 ∧ edgeU (aOfBt bt) s = u ∧
      Tendsto (zetaB (aOfBt bt)) (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2))
        (𝓝 (-Complex.I / (s : ℂ))) := by
  set A : ℝ := aOfBt bt with hA_def
  have hA_pos : 0 < A := aOfBt_pos hbt
  have hS_pos : 0 < Real.sinh (π * u) := Real.sinh_pos_iff.mpr (by positivity)
  have hC_pos : 0 < Real.cosh (π * u) := Real.cosh_pos _
  have hden_pos : 0 < A + Real.cosh (π * u) ^ 2 := by positivity
  set s : ℝ := Real.sinh (π * u) / Real.sqrt (A + Real.cosh (π * u) ^ 2) with hs_def
  have hs0 : 0 < s := div_pos hS_pos (Real.sqrt_pos.mpr hden_pos)
  have hs1 : s < 1 := by
    rw [hs_def, div_lt_one (Real.sqrt_pos.mpr hden_pos)]
    have hC2 : Real.cosh (π * u) ^ 2 = 1 + Real.sinh (π * u) ^ 2 := by rw [Real.cosh_sq]; ring
    have hlt : Real.sinh (π * u) ^ 2 < A + Real.cosh (π * u) ^ 2 := by linarith
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    rwa [Real.sqrt_sq hS_pos.le] at this
  have hu_eq : edgeU A s = u := by
    have h1ms2 : 1 - s ^ 2 = (1 + A) / (A + Real.cosh (π * u) ^ 2) := by
      rw [hs_def, div_pow, Real.sq_sqrt hden_pos.le]
      have hC2 : Real.cosh (π * u) ^ 2 = 1 + Real.sinh (π * u) ^ 2 := by rw [Real.cosh_sq]; ring
      field_simp [hden_pos.ne']; linarith
    have hsh : Real.sinh (π * edgeU A s) = Real.sinh (π * u) := by
      rw [sinh_edgeU hA_pos.le hs0 hs1, hs_def, h1ms2]
      have h1 : (1 + A) / ((1 + A) / (A + Real.cosh (π * u) ^ 2)) = A + Real.cosh (π * u) ^ 2 := by
        field_simp [hden_pos.ne', (show (1 + A) ≠ 0 by linarith)]
      rw [h1]
      field_simp [(Real.sqrt_pos.mpr hden_pos).ne']
    have hpi := Real.sinh_strictMono.injective hsh
    exact mul_left_cancel₀ Real.pi_ne_zero hpi
  refine ⟨hs0, hs1, hu_eq, ?_⟩
  have hval : ((A : ℂ) - Complex.sinh (π * ((u : ℂ) + Complex.I / 2)) ^ 2) =
      ((A + Real.cosh (π * u) ^ 2 : ℝ) : ℂ) := by
    have hb : (u : ℂ) + Complex.I / 2 = (u : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hb, sinh_pi_add_I, show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    push_cast; ring_nf; simp [Complex.I_sq]
  have hDval : Complex.cosh (π * ((u : ℂ) + Complex.I / 2)) =
      ((Real.sinh (π * u) : ℝ) : ℂ) * Complex.I := by
    have hb : (u : ℂ) + Complex.I / 2 = (u : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hb, cosh_pi_add_I, show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    push_cast; ring
  have hD_ne : Complex.cosh (π * ((u : ℂ) + Complex.I / 2)) ≠ 0 := by
    rw [hDval]; exact mul_ne_zero (by exact_mod_cast hS_pos.ne') Complex.I_ne_zero
  have hζ_cont : ContinuousAt (zetaB A) ((u : ℂ) + Complex.I / 2) := by
    unfold zetaB
    have hslit : ((A : ℂ) - Complex.sinh (π * ((u : ℂ) + Complex.I / 2)) ^ 2) ∈
        Complex.slitPlane := by
      rw [hval]; exact Or.inl (by rw [Complex.ofReal_re]; exact hden_pos)
    exact (ContinuousAt.comp (g := csqrt)
      (f := fun b : ℂ => (A : ℂ) - Complex.sinh (π * b) ^ 2)
      (continuousAt_cpow_const hslit) (by fun_prop)).div (by fun_prop) hD_ne
  have hζ_val : zetaB A ((u : ℂ) + Complex.I / 2) = -Complex.I / (s : ℂ) := by
    rw [← hu_eq]
    exact zetaB_edge hA_pos.le hs0 hs1 (sinh_edgeU hA_pos.le hs0 hs1)
  rw [← hζ_val]
  exact hζ_cont.tendsto.mono_left nhdsWithin_le_nhds

lemma p4MultSlice_tendsto_of_zetaB (hk : K1PosHyp) {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a)
    {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {b₀ ζ₀ : ℂ} (hb₀_im : |b₀.im| ≤ 1 / 2)
    (hζ₀ : ζ₀ ∈ {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I})
    (hζ_lim : Tendsto (zetaB (aOfBt bt)) (𝓝[quarterStrip] b₀) (𝓝 ζ₀)) :
    let Δ : ℝ := (j : ℝ) / (2 * a)
    Tendsto (p4MultSlice bt a Φ N μ j k) (𝓝[quarterStrip] b₀)
      (𝓝 (multSlice a Φ N μ j k (multCoeff (a * Δ) (p4DataHat ζ₀).P) b₀)) := by
  intro Δ
  set A : ℝ := aOfBt bt
  set U : Set ℂ := {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}
  obtain ⟨δ, ρ, M, hδ_pos, hρ_gt1, _, hCauchy⟩ := exists_local_cauchy_bound_p4DataHat hk hζ₀
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hB_nn : 0 ≤ B := by
    have hmu_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
      integral_nonneg fun _ => abs_nonneg _
    positivity
  have hρ_inv_lt1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ_gt1
  have hu_sum : Summable fun n : ℕ => (ρ⁻¹ ^ n * Real.exp (|a * Δ| * M)) * B :=
    ((summable_geometric_of_lt_one (inv_nonneg.mpr (zero_le_one.trans hρ_gt1.le)) hρ_inv_lt1).mul_right
      (Real.exp (|a * Δ| * M))).mul_right B
  have hζ_within : Tendsto (zetaB A) (𝓝[quarterStrip] b₀) (𝓝[U] ζ₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζ_lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hre := zetaB_re_pos hbt (slitStrip_of_quarter hb)
    refine ⟨hre.le, ?_⟩
    rintro (h | h) <;> (rw [h] at hre; simp at hre)
  have hb_strip : Tendsto id (𝓝[quarterStrip] b₀) (𝓝[{b : ℂ | |b.im| ≤ 1 / 2}] b₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    show |b.im| ≤ 1 / 2
    rw [abs_of_pos hb.2.1]; exact hb.2.2.le
  unfold p4MultSlice multSlice
  refine tendsto_tsum_of_dominated_convergence hu_sum (fun n => ?_) ?_
  · have h1 := ((multCoeff_p4DataHat_continuousOn hk (a * Δ) n ζ₀ hζ₀).tendsto).comp hζ_within
    have h2 := ((h8F_continuousOn_strip (by linarith) hΦ hN1 μ (j + k + n) b₀ hb₀_im).tendsto).comp
      hb_strip
    exact h1.mul h2
  · have hball : ∀ᶠ b in 𝓝[quarterStrip] b₀, zetaB A b ∈ Metric.ball ζ₀ δ :=
      hζ_lim.eventually (Metric.ball_mem_nhds ζ₀ hδ_pos)
    filter_upwards [self_mem_nhdsWithin, hball] with b hb hball_b n
    have hre := zetaB_re_pos hbt (slitStrip_of_quarter hb)
    have hmem : zetaB A b ∈ U := by
      refine ⟨hre.le, ?_⟩
      rintro (h | h) <;> (rw [h] at hre; simp at hre)
    have hdist : ‖zetaB A b - ζ₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hball_b
    have hb_im : |b.im| ≤ 1 / 2 := by rw [abs_of_pos hb.2.1]; exact hb.2.2.le
    rw [norm_mul]
    exact mul_le_mul (hCauchy (zetaB A b) hmem hdist (a * Δ) n)
      (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) hb_im hΦ)
      (norm_nonneg _) (by positivity)

/-- **Upper Poisson–Jensen inequality for `F^{(M_4, k)}_{Φ, j}` on `slitStrip bt`**
(`spinnotes:K1`(2), via `slitStrip_damped_poissonJensen`, showing the positive vertical end-cap
contribution vanishes): at every `b ∈ slitStrip bt` with `p4MultSlice bt a Φ N μ j k b ≠ 0`,
`log ‖F(b)‖` is bounded above by the folded Poisson integral of `log ‖F‖` on the slit (`p4Slit`)
and the strip edge (`p4Edge`). -/
theorem p4MultSlice_damped_poissonJensen (hk : K1PosHyp) {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a)
    {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {b : ℂ} (hb : b ∈ slitStrip bt) (hFb : p4MultSlice bt a Φ N μ j k b ≠ 0) :
    let A := aOfBt bt
    let Δ : ℝ := (j : ℝ) / (2 * a)
    let ζ := zetaB A b
    let h_slit : ℝ → ℂ := fun v =>
      multSlice a Φ N μ j k (multCoeff (a * Δ) (p4Slit v).P) (slitX A v : ℂ)
    let h_edge : ℝ → ℂ := fun s =>
      multSlice a Φ N μ j k (multCoeff (a * Δ) (p4Edge s).P) ((edgeU A s : ℂ) + Complex.I / 2)
    IntegrableOn (fun v : ℝ => Real.log ‖h_slit v‖ * foldedSlitKernel ζ v) (Ioo 0 1) ∧
    IntegrableOn (fun s : ℝ => Real.log ‖h_edge s‖ * foldedEdgeKernel ζ s) (Ioo 0 1) ∧
    (∀ᵐ v : ℝ ∂(volume.restrict (Ioo 0 1)), h_slit v ≠ 0) ∧
    (∀ᵐ s : ℝ ∂(volume.restrict (Ioo 0 1)), h_edge s ≠ 0) ∧
    Real.log ‖p4MultSlice bt a Φ N μ j k b‖ ≤
      (∫ v in Ioo (0 : ℝ) 1, Real.log ‖h_slit v‖ * foldedSlitKernel ζ v) +
      (∫ s in Ioo (0 : ℝ) 1, Real.log ‖h_edge s‖ * foldedEdgeKernel ζ s) := by
  intro A Δ ζ h_slit h_edge
  obtain ⟨CW, hCW_pos, hCW⟩ := norm_p4MultSlice_le hk
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hB_def
  set K : ℝ := Real.log (max 1 B) + a * Δ * CW with hK_def
  have hK_nn : 0 ≤ K := by
    have hlog : 0 ≤ Real.log (max 1 B) := Real.log_nonneg (le_max_left 1 B)
    have hΔ_nn : 0 ≤ a * Δ := by dsimp [Δ]; positivity
    nlinarith
  have hgrowth : ∀ w ∈ slitStrip bt, ‖p4MultSlice bt a Φ N μ j k w‖ ≤ Real.exp (K * (1 + |w.re|)) := by
    intro w hw
    have h1 := hCW (j := j) (k := k) hbt ha hN hN1 hμ hΦ hw
    have hB_le : B ≤ Real.exp (Real.log (max 1 B)) := by
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 B))]
      exact le_max_right 1 B
    have hlog_nn : 0 ≤ Real.log (max 1 B) := Real.log_nonneg (le_max_left 1 B)
    have hlog_le : Real.log (max 1 B) ≤ Real.log (max 1 B) * (1 + |w.re|) :=
      le_mul_of_one_le_right hlog_nn (by linarith [abs_nonneg w.re])
    calc ‖p4MultSlice bt a Φ N μ j k w‖
        ≤ B * Real.exp (a * Δ * CW * (1 + |w.re|)) := h1
      _ ≤ Real.exp (Real.log (max 1 B)) * Real.exp (a * Δ * CW * (1 + |w.re|)) :=
          mul_le_mul_of_nonneg_right hB_le (Real.exp_pos _).le
      _ = Real.exp (Real.log (max 1 B) + a * Δ * CW * (1 + |w.re|)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (K * (1 + |w.re|)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hK_def]; linarith
  -- Define boundary functions on `(bt, ∞)` and `(0, ∞)` in `x` and `u` coordinates
  let vOf : ℝ → ℝ := fun x => Real.sqrt (Real.sinh (π * x) ^ 2 - A) / Real.cosh (π * x)
  let sOf : ℝ → ℝ := fun u => Real.sinh (π * u) / Real.sqrt (A + Real.cosh (π * u) ^ 2)
  let bdySlit : ℝ → ℂ := fun x =>
    multSlice a Φ N μ j k (multCoeff (a * Δ) (p4Slit (vOf x)).P) (x : ℂ)
  let bdyEdge : ℝ → ℂ := fun u =>
    multSlice a Φ N μ j k (multCoeff (a * Δ) (p4Edge (sOf u)).P) ((u : ℂ) + Complex.I / 2)
  have hlim_slit : ∀ x : ℝ, bt < x →
      Tendsto (p4MultSlice bt a Φ N μ j k) (𝓝[quarterStrip] (x : ℂ)) (𝓝 (bdySlit x)) := by
    intro x hx
    obtain ⟨hv0, hv1, _, hζ_lim⟩ := zetaB_tendsto_slit_quarter hbt hx
    have hζ₀ : -Complex.I * (vOf x : ℂ) ∈ {z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I} := by
      refine ⟨by simp, ?_⟩
      rintro (h | h)
      · have := congrArg Complex.im h; simp at this; linarith
      · have := congrArg Complex.im h; simp at this; linarith
    have h1 := p4MultSlice_tendsto_of_zetaB (j := j) (k := k) hk hbt ha hN hN1 hμ hΦ (by simp) hζ₀ hζ_lim
    rwa [p4DataHat_slit hv0.le hv1] at h1
  have hlim_edge : ∀ u : ℝ, 0 < u →
      Tendsto (p4MultSlice bt a Φ N μ j k) (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2))
        (𝓝 (bdyEdge u)) := by
    intro u hu
    obtain ⟨hs0, hs1, _, hζ_lim⟩ := zetaB_tendsto_edge_quarter hbt hu
    have hs0' : 0 < sOf u := hs0
    have hs1' : sOf u < 1 := hs1
    have hζ₀ : -Complex.I / (sOf u : ℂ) ∈ {z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I} := by
      refine ⟨show 0 ≤ (-Complex.I / (sOf u : ℂ)).re by rw [Complex.div_ofReal_re]; simp, ?_⟩
      rintro (h | h)
      · have := congrArg Complex.im h
        rw [Complex.div_ofReal_im] at this
        simp only [Complex.neg_im, Complex.I_im] at this
        have : sOf u = 1 := by field_simp [hs0'.ne'] at this; linarith
        linarith
      · have := congrArg Complex.im h
        rw [Complex.div_ofReal_im] at this
        simp only [Complex.neg_im, Complex.I_im] at this
        have hneg : (-1 : ℝ) / sOf u < 0 := div_neg_of_neg_of_pos (by norm_num) hs0'
        linarith
    have h1 := p4MultSlice_tendsto_of_zetaB (j := j) (k := k) hk hbt ha hN hN1 hμ hΦ
      (by simp only [Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im,
        zero_add, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact le_rfl)
      hζ₀ hζ_lim
    rwa [p4DataHat_edge hs0 hs1] at h1
  have hpj := slitStrip_damped_poissonJensen hbt hK_nn
    (p4MultSlice_differentiableOn hk hbt ha hN hN1 hμ hΦ)
    (fun w _ => p4MultSlice_neg (by linarith) hΦ hN1 μ j k)
    (fun w hw => p4MultSlice_conj hk hbt Φ N μ j k hw)
    hgrowth hlim_slit hlim_edge hb hFb
  -- Identify `bdySlit (slitX A v) = h_slit v` and `bdyEdge (edgeU A s) = h_edge s` on `(0, 1)`
  have hv_id : ∀ v ∈ Ioo (0 : ℝ) 1, vOf (slitX A v) = v := by
    intro v hv
    have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    have hA_pos : 0 < A := aOfBt_pos hbt
    have hsh2 : Real.sinh (π * slitX A v) ^ 2 = (A + v ^ 2) / (1 - v ^ 2) := by
      rw [sinh_slitX, Real.sq_sqrt (by positivity)]
    have hch2 : Real.cosh (π * slitX A v) ^ 2 = (1 + A) / (1 - v ^ 2) := by
      rw [Real.cosh_sq, hsh2]; field_simp [h1mv2.ne']; ring
    have hdiff : Real.sinh (π * slitX A v) ^ 2 - A = v ^ 2 * ((1 + A) / (1 - v ^ 2)) := by
      rw [hsh2]; field_simp [h1mv2.ne']; ring
    have hch_eq : Real.cosh (π * slitX A v) = Real.sqrt ((1 + A) / (1 - v ^ 2)) := by
      have h1 := congrArg Real.sqrt hch2
      rwa [Real.sqrt_sq (Real.cosh_pos _).le] at h1
    dsimp only [vOf]
    rw [hdiff, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv.1.le, hch_eq]
    exact mul_div_cancel_right₀ v (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs_id : ∀ s ∈ Ioo (0 : ℝ) 1, sOf (edgeU A s) = s := by
    intro s hs
    have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hA_pos : 0 < A := aOfBt_pos hbt
    have hsh : Real.sinh (π * edgeU A s) = s * Real.sqrt ((1 + A) / (1 - s ^ 2)) :=
      sinh_edgeU hA_pos.le hs.1 hs.2
    have hsh2 : Real.sinh (π * edgeU A s) ^ 2 = s ^ 2 * ((1 + A) / (1 - s ^ 2)) := by
      rw [hsh, mul_pow, Real.sq_sqrt (by positivity)]
    have hden : A + Real.cosh (π * edgeU A s) ^ 2 = (1 + A) / (1 - s ^ 2) := by
      rw [Real.cosh_sq, hsh2]; field_simp [h1ms2.ne']; ring
    dsimp only [sOf]
    rw [hsh, hden]
    exact mul_div_cancel_right₀ s (Real.sqrt_pos.mpr (by positivity)).ne'
  have hslit_eq : ∀ v ∈ Ioo (0 : ℝ) 1, bdySlit (slitX A v) = h_slit v := fun v hv => by
    dsimp only [bdySlit, h_slit]; rw [hv_id v hv]
  have hedge_eq : ∀ s ∈ Ioo (0 : ℝ) 1, bdyEdge (edgeU A s) = h_edge s := fun s hs => by
    dsimp only [bdyEdge, h_edge]; rw [hs_id s hs]
  obtain ⟨hI1, hI2, hae1, hae2, hineq⟩ := hpj
  refine ⟨hI1.congr_fun (fun v hv => by
        change Real.log ‖bdySlit (slitX A v)‖ * foldedSlitKernel ζ v = _
        rw [hslit_eq v hv]) measurableSet_Ioo,
    hI2.congr_fun (fun s hs => by
        change Real.log ‖bdyEdge (edgeU A s)‖ * foldedEdgeKernel ζ s = _
        rw [hedge_eq s hs]) measurableSet_Ioo,
    ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hae1] with v hv hne
    rwa [← hslit_eq v hv]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hae2] with s hs hne
    rwa [← hedge_eq s hs]
  · have hEq1 : (∫ v in Ioo (0 : ℝ) 1, Real.log ‖bdySlit (slitX A v)‖ * foldedSlitKernel ζ v) =
        ∫ v in Ioo (0 : ℝ) 1, Real.log ‖h_slit v‖ * foldedSlitKernel ζ v :=
      setIntegral_congr_fun measurableSet_Ioo (fun v hv => by rw [hslit_eq v hv])
    have hEq2 : (∫ s in Ioo (0 : ℝ) 1, Real.log ‖bdyEdge (edgeU A s)‖ * foldedEdgeKernel ζ s) =
        ∫ s in Ioo (0 : ℝ) 1, Real.log ‖h_edge s‖ * foldedEdgeKernel ζ s :=
      setIntegral_congr_fun measurableSet_Ioo (fun s hs => by rw [hedge_eq s hs])
    rw [← hEq1, ← hEq2]
    exact hineq

/-- **Instantiation of `eq:K14` (`spinnotes:K1`(2)) for the concrete symbol `p4Edge s` at
`u = edgeU A s`** (`A ≥ 0`, `s ∈ (0, 1)`), discharging `S.W ≤ CW * (1 + u)` via `p4Edge_W_le_edgeU`. -/
theorem p4Edge_eqK14_paper (hk : K1PosHyp) :
    ∃ C4 : ℝ, 0 < C4 ∧
      ∀ {A a : ℝ} {N μ j k : ℕ} {Φ : ℝ × ℝ → ℝ} {s : ℝ},
        0 ≤ A → 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (j : ℝ) / (2 * a) ≤ 2 / 25 →
        SpinTestClass a Φ → s ∈ Ioo (0 : ℝ) 1 →
        let u : ℝ := edgeU A s
        let Δ : ℝ := (j : ℝ) / (2 * a)
        let Eeff : ℝ := max (eRawOf (fun q => (Δ : ℂ) * (p4Edge s).P q) u Δ)
          (Δ * (p4Edge s).W - gammaK)
        ‖multSlice a Φ N μ j k (multCoeff (a * Δ) (p4Edge s).P) ((u : ℂ) + Complex.I / 2)‖ ≤
          C4 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 3 * (1 + u) ^ 4 * Real.log (2 + a) *
            Real.exp (a * Eeff) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨CW, hCW_pos, hCW⟩ := p4Edge_W_le_edgeU hk
  obtain ⟨C4, hC4_pos, hC4⟩ := spinZ_eqK14_paper hCW_pos.le
  refine ⟨C4, hC4_pos, fun {A a N μ j k Φ s} hA ha hN hN1 hμ hΔ hΦ hs => ?_⟩
  have hu_nn : 0 ≤ edgeU A s := by
    unfold edgeU
    have hsh0 : 0 ≤ Real.sinh (π * edgeU0 s) := by
      unfold edgeU0; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs.1.le) (Real.sqrt_nonneg _)
    exact div_nonneg (Real.arsinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg _) hsh0)) Real.pi_pos.le
  have hζ_re : 0 ≤ (-Complex.I / (s : ℂ)).re := by rw [Complex.div_ofReal_re]; simp
  have hI1 : -Complex.I / (s : ℂ) ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h
    rw [Complex.div_ofReal_im] at this
    simp only [Complex.neg_im, Complex.I_im] at this
    have : s = 1 := by field_simp [hs.1.ne'] at this; linarith
    linarith [hs.2]
  have hI2 : -Complex.I / (s : ℂ) ≠ Complex.I := by
    intro h; have := congrArg Complex.im h
    rw [Complex.div_ofReal_im] at this
    simp only [Complex.neg_im, Complex.I_im] at this
    have hneg : (-1 : ℝ) / s < 0 := div_neg_of_neg_of_pos (by norm_num) hs.1
    linarith
  have hw : ‖(p4Edge s).w‖ < 1 := by
    rw [← p4DataHat_edge hs.1 hs.2]
    exact norm_p4DataHat_w_lt_one_closed hk hζ_re hI1 hI2
  have hqs : ‖(p4Edge s).qs‖ ≤ 1 := by
    rw [← p4DataHat_edge hs.1 hs.2]
    exact norm_p4DataHat_qs_le_one hζ_re
  exact hC4 ha hu_nn hN hN1 hμ hΔ hΦ hw hqs (hCW hA s hs)

/-- **Interior exact inversion of `M_4` on `slitStrip bt`** (`spinnotes:K1`(4), `isl:eq-H28`):
for `a ≥ 100`, `6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `0 < bt`, `Φ ∈ SpinTestClass a`, and `b ∈ slitStrip bt`,
`∑' k, m_k^{(-1)}(ζ_{b_t}(b)) * F^{(M_4, k)}_{Φ, j}(b) = H^{(8, N, μ)}_{Φ, j}(b)`. -/
theorem p4MultSlice_inversion (hk : K1PosHyp) {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a)
    {N μ j : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {b : ℂ} (hb : b ∈ slitStrip bt) :
    let Δ : ℝ := (j : ℝ) / (2 * a)
    ∑' k : ℕ, multCoeff (-(a * Δ)) (p4DataHat (zetaB (aOfBt bt) b)).P k *
        p4MultSlice bt a Φ N μ j k b = h8F a Φ N μ j b := by
  intro Δ
  have hζ : 0 < (zetaB (aOfBt bt) b).re := zetaB_re_pos hbt hb
  have hw : ‖(p4DataHat (zetaB (aOfBt bt) b)).w‖ < 1 := norm_p4DataHat_w_lt_one hk hζ
  have hbd : ∀ n : ℕ, ‖h8F a Φ N μ (j + n) b‖ ≤
      204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    fun n => norm_h8F_le_muPlus ha hN hN1 hμ (j + n) hb.1.le hΦ
  have hinv := (p4DataHat (zetaB (aOfBt bt) b)).multiplier_inversion_P hw (a * Δ) hbd
  simpa [p4MultSlice, multSlice, add_assoc] using hinv

/-! ### Dependency checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.bCothHat_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.bCothHat_differentiableOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eaHat_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eaHat_differentiableOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eaHat_re_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eaHat_re_pos

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_p4DataHat_w_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_p4DataHat_w_lt_one

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.h4Hat_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.h4Hat_differentiableOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhp_poisson_corner_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhp_poisson_corner_lower

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_one_sub_qsHat_corner_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_one_sub_qsHat_corner_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p4DataHat_W_le_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.p4DataHat_W_le_global

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p4DataHat_W_zetaB_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.p4DataHat_W_zetaB_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p4Edge_W_le_edgeU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.p4Edge_W_le_edgeU

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_h4Hat_zetaB_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_h4Hat_zetaB_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_p4MultSlice_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_p4MultSlice_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p4MultSlice_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.p4MultSlice_differentiableOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p4MultSlice_damped_poissonJensen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.p4MultSlice_damped_poissonJensen

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p4Edge_eqK14_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.p4Edge_eqK14_paper

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p4MultSlice_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.p4MultSlice_inversion

end FormalResearch.ModularBootstrap.Spin.SpinZ
