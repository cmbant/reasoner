module

public import FormalResearch.ModularBootstrap.Upper.FiniteReal.RegionTwo
public import FormalResearch.ModularBootstrap.TwoLevel.TwoZeroBumpPositivity

/-!
# Propositions I and III (`ut:I`, `ut:III`) for general `(f, r)` designs at every fixed weight

Source: `CFT/modular_bootstrap/paper/upper_transfer.tex`, Proposition I (`ut:I`, lines 325--337) and
Proposition III (`ut:III`, lines 346--352).

Fix `f ≥ 1` and `r ≥ 0` with `γ = 2f - 1/2 - r ≥ 3/2` (`r + 2 ≤ 2 f`), and let `𝒦` be a compact family of
admissible `FiniteRealDesign f r n`.

* `regionOne_a_lower_FR`: compact Airy window `χ'_f + C λ c^{1/2 - 2γ/3} ≤ x ≤ ξ_* + λ Σ₀` (uniform Lemma R
  at level `f` times `P_r ≥ c₂ λ^r` beats `K₁ √c`);
* `regionOne_b_lower_FR`: overshoot interval `ξ_* + λ Σ₀ ≤ x ≤ ξ_* + c^{-2/5}` (`designProfile_overshoot_lower`
  at level `f` times `P_r ≥ c₁ (x - ξ_*)^r` gives `(x - ξ_*)^{-γ} ≥ c^{2γ/5} ≫ √c` since `2γ/5 ≥ 3/5 > 1/2`);
* `re_profile_bump_FR`: `Re (sech² P_r B^{(p)})(x) = R · Re (sech² P_r B)(x)` with `1 ≤ R ≤ C_p` and
  `R ≤ 1 + C'/c` on `x ≤ ξ_* + r_p` (`fw:e3.3`);
* `proposition_I_of_global` (**Proposition I**, `ut:I`): given any global transform bound
  `|H_tr| e^{c' L} ≤ C_tr √c'` on `x ≥ ξ_*/2`, `h_r^{(p)} - H_tr > 0` in Region I once
  `x - χ'_f ≥ C λ c'^{1/2 - 2γ/3}`, and in particular for `t ≥ t_f + 1`;
* `proposition_I`: instantiation of `ut:I` with `H_tr = 𝓗_{p+1} h_r^{(p)}` via `bumpComb_globalP`;
* `frBumpB`, `frBumpG`: the bumped comb and order-`w` odd test `g_w = ½(h_r^{(p)} - ℋ_w h_r^{(p)})`;
* `proposition_III` (**Proposition III**, `ut:III`): for every fixed `(w, Q)`, `g_w(t) > 0` for all
  `t ≥ t_f + 1`, and indeed for `t - t_f ≥ C c'^{5/6 - 2γ/3}`, uniformly on `𝒦`.

All results are proved unconditionally.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.Upper.FiniteReal

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Hankel FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.Upper.Bump FormalResearch.ModularBootstrap.Upper.Positivity
open FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Upper.Window.Cardy
open FormalResearch.ModularBootstrap.Upper.Assembly FormalResearch.ModularBootstrap.TwoLevel
open FiniteRealDesign

/-! ### 1. Profile identities and `λ^r K̃_c^{(f)}` scaling -/

lemma re_profile_eq_FR {f r n : ℕ} (d : FiniteRealDesign f r n) (c' x : ℝ) :
    (sechSqProfile (x : ℂ) * d.fullComb c' (x : ℂ)).re =
      tFacProd c' d.p x * (sechSqProfile (x : ℂ) * d.comb c' (x : ℂ)).re := by
  unfold fullComb
  rw [tFacProd_eq, show sechSqProfile (x : ℂ) * (((tFacProd c' d.p x : ℝ) : ℂ) * d.comb c' (x : ℂ)) =
    ((tFacProd c' d.p x : ℝ) : ℂ) * (sechSqProfile (x : ℂ) * d.comb c' (x : ℂ)) by ring,
    Complex.re_ofReal_mul]

lemma re_sech_comb_eq_FR {f r n : ℕ} (d : FiniteRealDesign f r n) (c' x : ℝ) :
    (sechSqProfile (x : ℂ) * d.comb c' (x : ℂ)).re = modifiedH0 f (f + n) d.toModified c' x := by
  unfold modifiedH0
  rw [d.comb_eq_modifiedCombB, Upper.Positivity.sechSqProfile_ofReal, Complex.re_ofReal_mul]

/-- Exact scaling `λ^r K̃_c^{(f)} = c_K c^{2γ/3}` (`ut:I` Region I(a)). -/
lemma lambda_pow_mul_normK (f r : ℕ) :
    ∃ cK : ℝ, 0 < cK ∧ ∀ {c' : ℝ}, 0 < c' →
      lambdaComb c' ^ r * windowNormKTilde f c' = cK * c' ^ (2 * gammaFR f r / 3) := by
  have hξ := xiStar_pos
  have hπ := Real.pi_pos
  have hk := kTip_pos
  set cK : ℝ := (1 / Real.cosh (π * xiStar / 2) ^ 2) * (2 * √2 / π) ^ (2 * n1Comb f) *
      kTip ^ (2 * gammaFR f r / 3) with hcK
  have hcKpos : 0 < cK := by rw [hcK]; positivity
  refine ⟨cK, hcKpos, fun {c'} hc' => ?_⟩
  have hl := lambdaComb_pos' hc'
  have h2n : 2 * n1Comb f = gammaFR f r + (r : ℝ) := by unfold n1Comb gammaFR; ring
  have hdiv : (2 * √2 / (π * lambdaComb c')) ^ (2 * n1Comb f) =
      (2 * √2 / π) ^ (2 * n1Comb f) * lambdaComb c' ^ (-(2 * n1Comb f)) := by
    rw [show 2 * √2 / (π * lambdaComb c') = (2 * √2 / π) / lambdaComb c' by field_simp,
      Real.div_rpow (by positivity) hl.le, div_eq_mul_inv, ← Real.rpow_neg hl.le]
  have hlam_pow : lambdaComb c' ^ r * lambdaComb c' ^ (-(2 * n1Comb f)) =
      lambdaComb c' ^ (-gammaFR f r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hl, h2n]
    congr 1; ring
  have hlam_c : lambdaComb c' ^ (-gammaFR f r) =
      kTip ^ (2 * gammaFR f r / 3) * c' ^ (2 * gammaFR f r / 3) := by
    unfold lambdaComb
    rw [← Real.rpow_mul (mul_pos hk hc').le,
      show -(2 / 3 : ℝ) * (-gammaFR f r) = 2 * gammaFR f r / 3 by ring,
      Real.mul_rpow hk.le hc'.le]
  unfold windowNormKTilde
  have hn1_eq : (2 * ((f : ℝ) - 1 / 4)) = 2 * n1Comb f := rfl
  rw [hn1_eq, hdiv]
  calc lambdaComb c' ^ r * (1 / Real.cosh (π * xiStar / 2) ^ 2 *
          ((2 * √2 / π) ^ (2 * n1Comb f) * lambdaComb c' ^ (-(2 * n1Comb f))))
      = (1 / Real.cosh (π * xiStar / 2) ^ 2) * (2 * √2 / π) ^ (2 * n1Comb f) *
          (lambdaComb c' ^ r * lambdaComb c' ^ (-(2 * n1Comb f))) := by ring
    _ = (1 / Real.cosh (π * xiStar / 2) ^ 2) * (2 * √2 / π) ^ (2 * n1Comb f) *
          (kTip ^ (2 * gammaFR f r / 3) * c' ^ (2 * gammaFR f r / 3)) := by rw [hlam_pow, hlam_c]
    _ = cK * c' ^ (2 * gammaFR f r / 3) := by rw [hcK]; ring

/-! ### 2. Region I(a) and Region I(b) lower bounds for the unbumped comb `P_r · B_D^{(f)}` -/

/-- **Region I(a) lower bound** (`ut:I`): for any `Σ₀` and `K₁ ≥ 0`, there is `C > 0` such that
eventually for all `d ∈ 𝒦` and `χ'_f + C λ c'^{1/2 - 2γ/3} ≤ x ≤ ξ_* + λ Σ₀`,
`ξ_*/2 ≤ x` and `K₁ √c' < Re(sech² P_r B_D^{(f)})(x) e^{c' L(x)}`. -/
theorem regionOne_a_lower_FR {f r n : ℕ} (hf : 1 ≤ f) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) (Sg0 K₁ : ℝ) (hK₁ : 0 ≤ K₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ c' : ℝ in atTop, ∀ d ∈ 𝒦, ∀ x : ℝ,
      xiStar + lambdaComb c' * d.sigmaF + C * lambdaComb c' * c' ^ (1 / 2 - 2 * gammaFR f r / 3) ≤ x →
      x ≤ xiStar + lambdaComb c' * Sg0 →
      xiStar / 2 ≤ x ∧ K₁ * √c' <
        (sechSqProfile (x : ℂ) * d.fullComb c' (x : ℂ)).re * Real.exp (c' * edgeL x) := by
  obtain ⟨c₂, hc₂, hT⟩ := tFacProd_ge_window hK hA Sg0
  obtain ⟨w0, hw0, C₀, hR⟩ := lemma_R_lower_unif hf hK hA Sg0
  obtain ⟨cK, hcK, hlK⟩ := lambda_pow_mul_normK f r
  obtain ⟨M, _, _, _, hb⟩ := hK.exists_comb_bounds hA
  set C : ℝ := (K₁ + 1) / (c₂ * w0 * cK) with hCdef
  have hCpos : 0 < C := by rw [hCdef]; positivity
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hT, eventually_ge_atTop C₀, TwoZeroDesign.eventually_lambda_small M,
    eventually_gt_atTop (0 : ℝ)] with c' hTc hc0 ⟨hl, hlM⟩ hcpos d hd x hx1 hx2
  set σ : ℝ := (x - xiStar) / lambdaComb c' with hσ
  have hxσ : xiStar + lambdaComb c' * σ = x := by rw [hσ]; field_simp; ring
  have hcpow : 0 < c' ^ (1 / 2 - 2 * gammaFR f r / 3) := Real.rpow_pos_of_pos hcpos _
  have hgap : C * c' ^ (1 / 2 - 2 * gammaFR f r / 3) ≤ σ - d.sigmaF := by
    have h1 : C * lambdaComb c' * c' ^ (1 / 2 - 2 * gammaFR f r / 3) ≤ lambdaComb c' * (σ - d.sigmaF) := by
      have : lambdaComb c' * (σ - d.sigmaF) = x - xiStar - lambdaComb c' * d.sigmaF := by
        rw [mul_sub, ← hxσ]; ring
      rw [this]; linarith only [hx1]
    exact le_of_mul_le_mul_left (by linarith only [h1]) hl
  have hσF : d.sigmaF < σ := by
    have : 0 < C * c' ^ (1 / 2 - 2 * gammaFR f r / 3) := by positivity
    linarith only [hgap, this]
  have hσS : σ ≤ Sg0 := le_of_mul_le_mul_left (by linarith only [hx2, hxσ]) hl
  have hσFM : |d.sigmaF| ≤ M := by
    have := (hb d hd).1 f le_rfl (Nat.le_add_right f n)
    simpa [FiniteRealDesign.sigmaSeq] using this
  have hxhalf : xiStar / 2 ≤ x := by
    have h1 : 0 ≤ C * lambdaComb c' * c' ^ (1 / 2 - 2 * gammaFR f r / 3) := by positivity
    have h2 : -(lambdaComb c' * M) ≤ lambdaComb c' * d.sigmaF := by
      have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hσFM) hl.le
      linarith only [this]
    linarith only [hx1, h1, h2, hlM]
  have hx0 : 0 < x := lt_of_lt_of_le (half_pos xiStar_pos) hxhalf
  have hRlow := hR hc0 d hd σ hσF hσS
  rw [hxσ, exp_slitL_eq_edgeL hx0.le] at hRlow
  have hTlow := hTc d hd σ hσF.le hσS
  rw [hxσ] at hTlow
  have hK' := windowNormKTilde_pos f hcpos
  have hs : 0 < σ - d.sigmaF := sub_pos.2 hσF
  have hTpos : 0 ≤ tFacProd c' d.p x := (by positivity : (0 : ℝ) ≤ c₂ * lambdaComb c' ^ r).trans hTlow
  have hre := re_profile_eq_FR d c' x
  rw [re_sech_comb_eq_FR] at hre
  have hQ : c₂ * lambdaComb c' ^ r * (windowNormKTilde f c' * w0 * (σ - d.sigmaF)) ≤
      (sechSqProfile (x : ℂ) * d.fullComb c' (x : ℂ)).re * Real.exp (c' * edgeL x) := by
    rw [hre]
    have h0 : 0 ≤ windowNormKTilde f c' * w0 * (σ - d.sigmaF) := by positivity
    calc c₂ * lambdaComb c' ^ r * (windowNormKTilde f c' * w0 * (σ - d.sigmaF))
        ≤ tFacProd c' d.p x * (windowNormKTilde f c' * w0 * (σ - d.sigmaF)) :=
          mul_le_mul_of_nonneg_right hTlow h0
      _ ≤ tFacProd c' d.p x * (modifiedH0 f (f + n) d.toModified c' x * Real.exp (c' * edgeL x)) :=
          mul_le_mul_of_nonneg_left hRlow hTpos
      _ = _ := by ring
  have hsqrt : c' ^ (2 * gammaFR f r / 3) * c' ^ (1 / 2 - 2 * gammaFR f r / 3) = √c' := by
    rw [← Real.rpow_add hcpos, Real.sqrt_eq_rpow]
    congr 1; ring
  have hbig : K₁ * √c' < c₂ * lambdaComb c' ^ r * (windowNormKTilde f c' * w0 * (σ - d.sigmaF)) := by
    have hsc : 0 < √c' := Real.sqrt_pos.2 hcpos
    have e1 : c₂ * lambdaComb c' ^ r * (windowNormKTilde f c' * w0 * (σ - d.sigmaF)) =
        c₂ * w0 * (cK * c' ^ (2 * gammaFR f r / 3)) * (σ - d.sigmaF) := by
      have := hlK hcpos
      calc c₂ * lambdaComb c' ^ r * (windowNormKTilde f c' * w0 * (σ - d.sigmaF))
          = c₂ * w0 * (lambdaComb c' ^ r * windowNormKTilde f c') * (σ - d.sigmaF) := by ring
        _ = c₂ * w0 * (cK * c' ^ (2 * gammaFR f r / 3)) * (σ - d.sigmaF) := by rw [this]
    rw [e1]
    have e2 : c₂ * w0 * (cK * c' ^ (2 * gammaFR f r / 3)) *
        (C * c' ^ (1 / 2 - 2 * gammaFR f r / 3)) = (K₁ + 1) * √c' := by
      calc c₂ * w0 * (cK * c' ^ (2 * gammaFR f r / 3)) * (C * c' ^ (1 / 2 - 2 * gammaFR f r / 3))
          = (c₂ * w0 * cK * C) * (c' ^ (2 * gammaFR f r / 3) * c' ^ (1 / 2 - 2 * gammaFR f r / 3)) := by ring
        _ = (K₁ + 1) * √c' := by rw [hsqrt, hCdef]; field_simp
    have hpos : 0 < c₂ * w0 * (cK * c' ^ (2 * gammaFR f r / 3)) := by
      have := Real.rpow_pos_of_pos hcpos (2 * gammaFR f r / 3); positivity
    calc K₁ * √c' < (K₁ + 1) * √c' := by nlinarith only [hsc]
      _ = c₂ * w0 * (cK * c' ^ (2 * gammaFR f r / 3)) * (C * c' ^ (1 / 2 - 2 * gammaFR f r / 3)) := e2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap hpos.le
  exact ⟨hxhalf, lt_of_lt_of_le hbig hQ⟩

/-- **Region I(b) lower bound** (`ut:I`): for `γ ≥ 3/2` (`r + 2 ≤ 2 f`) and any `K₁`, there is `Σ₀ > 0`
such that eventually for all `d ∈ 𝒦` and `ξ_* + λ Σ₀ ≤ x ≤ ξ_* + c'^{-2/5}`,
`ξ_*/2 ≤ x` and `K₁ √c' < Re(sech² P_r B_D^{(f)})(x) e^{c' L(x)}`. -/
theorem regionOne_b_lower_FR {f r n : ℕ} (hfr : r + 2 ≤ 2 * f) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) (K₁ : ℝ) :
    ∃ Sg0 : ℝ, 0 < Sg0 ∧ ∀ᶠ c' : ℝ in atTop, ∀ d ∈ 𝒦, ∀ x : ℝ,
      xiStar + lambdaComb c' * Sg0 ≤ x → x ≤ xiStar + c' ^ (-(2 / 5 : ℝ)) →
      xiStar / 2 ≤ x ∧ K₁ * √c' <
        (sechSqProfile (x : ℂ) * d.fullComb c' (x : ℂ)).re * Real.exp (c' * edgeL x) := by
  have hf := one_le_f_of_cond hfr
  have hγ := three_halves_le_gammaFR hfr
  obtain ⟨M, E, _, _, hb⟩ := hK.exists_comb_bounds hA
  obtain ⟨R_p, hRp0, hRpb⟩ := hK.exists_bound
  obtain ⟨Sgb, cc, hSgb, hcc, hov⟩ :=
    designProfile_overshoot_lower f (f + n) hf (Nat.le_add_right f n) M E
  obtain ⟨c₁, Sg1, hc₁, hSg1, hT⟩ := tFacProd_ge_beyond r R_p hRp0
  have hξ := xiStar_pos
  have hπ := Real.pi_pos
  refine ⟨max Sgb Sg1, lt_of_lt_of_le hSgb (le_max_left _ _), ?_⟩
  set κ₂ : ℝ := c₁ * cc * ((2 / π) ^ r * (2 / π) ^ (gammaFR f r)) with hκ₂
  have hκ₂pos : 0 < κ₂ := by rw [hκ₂]; positivity
  have hexp_pos : (0 : ℝ) < 2 * gammaFR f r / 5 - 1 / 2 := by linarith only [hγ]
  have hbigc : ∀ᶠ c' : ℝ in atTop, K₁ / κ₂ < c' ^ (2 * gammaFR f r / 5 - 1 / 2) :=
    (tendsto_rpow_atTop hexp_pos).eventually_gt_atTop _
  filter_upwards [hov, hT, hbigc, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 : ℝ)]
    with c' hovc hTc hbc hcpos hc1 d hd x hx1 hx2
  have hl := lambdaComb_pos' hcpos
  have hu1 : c' ^ (-(2 / 5 : ℝ)) ≤ 1 := rpow_neg_two_fifths_le_one hc1
  have hSgb' : xiStar + lambdaComb c' * Sgb ≤ x :=
    le_trans (by have := mul_le_mul_of_nonneg_left (le_max_left Sgb Sg1) hl.le; linarith only [this]) hx1
  have hSg1' : xiStar + lambdaComb c' * Sg1 ≤ x :=
    le_trans (by have := mul_le_mul_of_nonneg_left (le_max_right Sgb Sg1) hl.le; linarith only [this]) hx1
  have hupos : 0 < x - xiStar := by
    have h1 := mul_pos hl (lt_of_lt_of_le hSgb (le_max_left Sgb Sg1))
    linarith only [h1, hx1]
  have huup : x - xiStar ≤ c' ^ (-(2 / 5 : ℝ)) := by linarith only [hx2]
  obtain ⟨hσ, hε⟩ := comb_family_bounds hl (hb d hd)
  have hov' := hovc d.sigmaSeq (fun k => lambdaComb c' * d.epsHatSite k)
    (fun k hk hkN => hσ k hk hkN) (fun k hk hkN => hε k hk hkN) x hSgb' hx2
  have hTlow := hTc d.p (hRpb d hd).1 x hSg1' (by linarith only [hx2, hu1])
  have hre := re_profile_eq_FR d c' x
  have hT0 : 0 ≤ tFacProd c' d.p x := (by positivity : (0 : ℝ) ≤ c₁ * (x - xiStar) ^ r).trans hTlow
  have h2n : 2 * n1Comb f = gammaFR f r + (r : ℝ) := by unfold n1Comb gammaFR; ring
  have hPi : 0 < 2 / (π * (x - xiStar)) := by positivity
  have hpow_ge : (2 / π) ^ (gammaFR f r) * c' ^ (2 * gammaFR f r / 5) ≤
      (2 / (π * (x - xiStar))) ^ (gammaFR f r) := by
    have h := pow_overshoot_gen (a := gammaFR f r) hcpos hupos huup (by linarith only [hγ])
    have e : (2 / 5 : ℝ) * gammaFR f r = 2 * gammaFR f r / 5 := by ring
    rwa [e] at h
  have hsplit : (2 / (π * (x - xiStar))) ^ (2 * n1Comb f) =
      (2 / (π * (x - xiStar))) ^ (gammaFR f r) * (2 / (π * (x - xiStar))) ^ r := by
    rw [h2n, Real.rpow_add hPi, Real.rpow_natCast]
  have hQ : κ₂ * c' ^ (2 * gammaFR f r / 5) ≤
      (sechSqProfile (x : ℂ) * d.fullComb c' (x : ℂ)).re * Real.exp (c' * edgeL x) := by
    rw [hre]
    have hP0 : 0 ≤ cc * (2 / (π * (x - xiStar))) ^ (2 * n1Comb f) :=
      mul_nonneg hcc.le (Real.rpow_nonneg hPi.le _)
    have hPe : (sechSqProfile (x : ℂ) * d.comb c' (x : ℂ)).re * Real.exp (c' * edgeL x) =
        (designProfile c' f (f + n) (1 / 4) d.sigmaSeq (fun k => lambdaComb c' * d.epsHatSite k)
          (x : ℂ)).re * Real.exp (c' * edgeL x) := rfl
    calc κ₂ * c' ^ (2 * gammaFR f r / 5)
        ≤ c₁ * (x - xiStar) ^ r * (cc * (2 / (π * (x - xiStar))) ^ (2 * n1Comb f)) := by
          rw [hsplit, hκ₂]
          have hcancel : (x - xiStar) ^ r * (2 / (π * (x - xiStar))) ^ r = (2 / π) ^ r := by
            rw [← mul_pow]; congr 1; field_simp
          have e : c₁ * (x - xiStar) ^ r * (cc * ((2 / (π * (x - xiStar))) ^ (gammaFR f r) *
              (2 / (π * (x - xiStar))) ^ r)) =
              c₁ * cc * (2 / π) ^ r * (2 / (π * (x - xiStar))) ^ (gammaFR f r) := by
            calc c₁ * (x - xiStar) ^ r * (cc * ((2 / (π * (x - xiStar))) ^ (gammaFR f r) *
                    (2 / (π * (x - xiStar))) ^ r))
                = c₁ * cc * ((x - xiStar) ^ r * (2 / (π * (x - xiStar))) ^ r) *
                    (2 / (π * (x - xiStar))) ^ (gammaFR f r) := by ring
              _ = c₁ * cc * (2 / π) ^ r * (2 / (π * (x - xiStar))) ^ (gammaFR f r) := by rw [hcancel]
          rw [e]
          have h1 := mul_le_mul_of_nonneg_left hpow_ge (show 0 ≤ c₁ * cc * (2 / π) ^ r by positivity)
          linarith only [h1]
      _ ≤ tFacProd c' d.p x * (cc * (2 / (π * (x - xiStar))) ^ (2 * n1Comb f)) :=
          mul_le_mul_of_nonneg_right hTlow hP0
      _ ≤ tFacProd c' d.p x * ((designProfile c' f (f + n) (1 / 4) d.sigmaSeq
            (fun k => lambdaComb c' * d.epsHatSite k) (x : ℂ)).re * Real.exp (c' * edgeL x)) :=
          mul_le_mul_of_nonneg_left hov' hT0
      _ = _ := by rw [← hPe]; ring
  have hbig : K₁ * √c' < κ₂ * c' ^ (2 * gammaFR f r / 5) := by
    have hsc : 0 < √c' := Real.sqrt_pos.2 hcpos
    have h1 : K₁ < κ₂ * c' ^ (2 * gammaFR f r / 5 - 1 / 2) := by
      rwa [div_lt_iff₀ hκ₂pos, mul_comm] at hbc
    have h2 : c' ^ (2 * gammaFR f r / 5) = c' ^ (2 * gammaFR f r / 5 - 1 / 2) * √c' := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hcpos]; congr 1; ring
    calc K₁ * √c' < κ₂ * c' ^ (2 * gammaFR f r / 5 - 1 / 2) * √c' := mul_lt_mul_of_pos_right h1 hsc
      _ = κ₂ * c' ^ (2 * gammaFR f r / 5) := by rw [h2]; ring
  exact ⟨by linarith only [hupos, hξ], lt_of_lt_of_le hbig hQ⟩

/-! ### 3. The bump on the real axis (`fw:e3.3`) -/

/-- `Re (sech² P_r B_D^{(f),(p)})(x) = R · Re (sech² P_r B_D^{(f)})(x)` with `1 ≤ R ≤ C_p` and
`R ≤ 1 + C'/c` for `x ≤ ξ_* + r_p` (`fw:e3.3`). -/
theorem re_profile_bump_FR {f r n : ℕ} (_hf : 1 ≤ f) (bd : BumpData) :
    ∃ Cp C' : ℝ, ∀ᶠ c in atTop, ∀ d : FiniteRealDesign f r n, ∀ N' : ℕ, f + n ≤ N' →
      ∀ x : ℝ, 0 ≤ x → ∃ R : ℝ, 1 ≤ R ∧ R ≤ Cp ∧ (x ≤ xiStar + bd.r → R ≤ 1 + C' / c) ∧
        (sechSqProfile (x : ℂ) * d.bumpComb bd c N' (x : ℂ)).re =
          R * (sechSqProfile (x : ℂ) * d.fullComb c (x : ℂ)).re := by
  refine ⟨bumpC bd (1 / 4), bumpC' bd (1 / 4), ?_⟩
  filter_upwards [bump_lemma bd (η₀ := 1 / 4) (by norm_num) le_rfl] with c hb d N' hN' x hx
  obtain ⟨hc, hbm, h1, h2, h3⟩ := hb f (f + n) N' d.sigmaSeq
    (fun k => lambdaComb c * d.epsHatSite k) x (Nat.le_add_right f n) hN' hx
  refine ⟨_, h1, h2, h3, ?_⟩
  have e1 : d.bumpComb bd c N' (x : ℂ) = (((tFacProd c d.p x *
      (bumpFactor bd c (1 / 4) (f + n) N' x *
        combReal c f (f + n) (1 / 4) d.sigmaSeq (fun k => lambdaComb c * d.epsHatSite k) x)) : ℝ) : ℂ) := by
    unfold bumpComb bumpedBase
    rw [hbm, tFacProd_eq]; push_cast; ring
  have e2 : d.fullComb c (x : ℂ) = (((tFacProd c d.p x *
        combReal c f (f + n) (1 / 4) d.sigmaSeq (fun k => lambdaComb c * d.epsHatSite k) x) : ℝ) : ℂ) := by
    unfold fullComb comb
    rw [hc, tFacProd_eq]; push_cast; ring
  rw [e1, e2, Upper.Positivity.sechSqProfile_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_re]
  ring

/-! ### 4. Proposition I (`ut:I`) -/

/-- **Proposition I (`ut:I`, `upper_transfer.tex` lines 325--337)** — *positivity in Region I with finite real
factors*: for any `f ≥ 1, r ≥ 0` with `γ = 2f - 1/2 - r ≥ 3/2`, compact family `𝒦` of admissible
`FiniteRealDesign f r n`, bump `bd : BumpData`, and any transform `H_tr` satisfying the global bound
`|H_tr(c, d, N', c x²/3)| e^{c L(x)} ≤ C_tr √c` on `x ≥ ξ_*/2`, there is `C > 0` such that eventually
`h_r^{(p)}(x) - H_tr(c x²/3) > 0` in Region I once `x - χ'_f ≥ C λ c^{1/2 - 2γ/3}`
(and in particular for `t ≥ t_f + 1` with `x ≤ ξ_* + c^{-2/5}`). -/
theorem proposition_I_of_global {f r n : ℕ} (hfr : r + 2 ≤ 2 * f) (bd : BumpData)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm)
    {H_tr : ℝ → FiniteRealDesign f r n → ℕ → ℝ → ℝ} {C_tr : ℝ} (hCtr : 0 ≤ C_tr)
    (hglob : ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' → ∀ x : ℝ, xiStar / 2 ≤ x →
      |H_tr c d N' (c * x ^ 2 / 3)| * Real.exp (c * edgeL x) ≤ C_tr * √c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' → ∀ x : ℝ,
      xiStar + lambdaComb c * d.sigmaF + C * lambdaComb c * c ^ (1 / 2 - 2 * gammaFR f r / 3) ≤ x →
      x ≤ xiStar + c ^ (-(2 / 5 : ℝ)) →
      0 < (sechSqProfile (x : ℂ) * d.bumpComb bd c N' (x : ℂ)).re - H_tr c d N' (c * x ^ 2 / 3) := by
  have hf := one_le_f_of_cond hfr
  obtain ⟨Sg0, _, hb⟩ := regionOne_b_lower_FR hfr hK hA C_tr
  obtain ⟨C, hC, ha⟩ := regionOne_a_lower_FR hf hK hA Sg0 C_tr hCtr
  obtain ⟨_, _, hRb⟩ := re_profile_bump_FR (f := f) (r := r) (n := n) hf bd
  refine ⟨C, hC, ?_⟩
  filter_upwards [ha, hb, hglob, hRb, eventually_gt_atTop (0 : ℝ)]
    with c hac hbc hgc hR hcpos d hd N' hN' x hx1 hx2
  have hlow : xiStar / 2 ≤ x ∧ C_tr * √c <
      (sechSqProfile (x : ℂ) * d.fullComb c (x : ℂ)).re * Real.exp (c * edgeL x) := by
    by_cases h : x ≤ xiStar + lambdaComb c * Sg0
    · exact hac d hd x hx1 h
    · exact hbc d hd x (not_le.1 h).le hx2
  obtain ⟨hxhalf, hlow⟩ := hlow
  have hx0 : 0 < x := lt_of_lt_of_le (half_pos xiStar_pos) hxhalf
  obtain ⟨R, hR1, -, -, hRe⟩ := hR d N' hN' x hx0.le
  have hE := Real.exp_pos (c * edgeL x)
  have hQ : C_tr * √c <
      (sechSqProfile (x : ℂ) * d.bumpComb bd c N' (x : ℂ)).re * Real.exp (c * edgeL x) := by
    rw [hRe]
    have hre : 0 ≤ (sechSqProfile (x : ℂ) * d.fullComb c (x : ℂ)).re := by
      by_contra hneg
      push Not at hneg
      have hnegmul := mul_neg_of_neg_of_pos hneg hE
      have hnonneg : 0 ≤ C_tr * √c := by positivity
      linarith only [hlow, hnonneg, hnegmul]
    calc C_tr * √c
        < (sechSqProfile (x : ℂ) * d.fullComb c (x : ℂ)).re * Real.exp (c * edgeL x) := hlow
      _ ≤ (R * (sechSqProfile (x : ℂ) * d.fullComb c (x : ℂ)).re) * Real.exp (c * edgeL x) := by
          gcongr; nlinarith only [hR1, hre]
  have htr := hgc d hd N' hN' x hxhalf
  have htr' : H_tr c d N' (c * x ^ 2 / 3) * Real.exp (c * edgeL x) ≤ C_tr * √c :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hE.le).trans htr
  have hdiff : 0 < ((sechSqProfile (x : ℂ) * d.bumpComb bd c N' (x : ℂ)).re -
      H_tr c d N' (c * x ^ 2 / 3)) * Real.exp (c * edgeL x) := by
    linarith only [hQ, htr']
  exact pos_of_mul_pos_left hdiff hE.le

/-- **Proposition I (`ut:I`) for the order-`p` Hankel transform `𝓗_{p+1} h_r^{(p)}`**, discharging the global
bound via `bumpComb_globalP`. -/
theorem proposition_I {f r n : ℕ} (hfr : r + 2 ≤ 2 * f) (bd : BumpData) (p : ℕ)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' → ∀ x : ℝ,
      xiStar + lambdaComb c * d.sigmaF + C * lambdaComb c * c ^ (1 / 2 - 2 * gammaFR f r / 3) ≤ x →
      x ≤ xiStar + c ^ (-(2 / 5 : ℝ)) →
      0 < (sechSqProfile (x : ℂ) * d.bumpComb bd c N' (x : ℂ) -
        edgeHankelP p c (fun b => sechSqProfile b * d.bumpComb bd c N' b) (c * x ^ 2 / 3)).re := by
  have hf := one_le_f_of_cond hfr
  obtain ⟨Kg, hKg0, hKg⟩ := bumpComb_globalP hf bd p hK hA
  have hξ := xiStar_pos
  set C_tr : ℝ := Kg * (2 / xiStar) ^ p * √(2 / xiStar) with hCtr_def
  have hCtr0 : 0 ≤ C_tr := by rw [hCtr_def]; positivity
  have hglob : ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' → ∀ x : ℝ, xiStar / 2 ≤ x →
      |(edgeHankelP p c (fun b => sechSqProfile b * d.bumpComb bd c N' b) (c * x ^ 2 / 3)).re| *
        Real.exp (c * edgeL x) ≤ C_tr * √c := by
    filter_upwards [hKg, eventually_ge_atTop (3 / (2 * π * xiStar)),
      eventually_gt_atTop (0 : ℝ)] with c hKc hc3 hcpos d hd N' hN' x hxhalf
    have hx0 : 0 < x := lt_of_lt_of_le (half_pos hξ) hxhalf
    have hpi := Real.pi_pos
    have hk : 1 ≤ 4 * π * c * x / 3 := by
      have h1 : 3 / (2 * π * xiStar) * (2 * π * xiStar) = 3 := by field_simp
      have h2 : 3 ≤ c * (2 * π * xiStar) := by
        calc (3 : ℝ) = 3 / (2 * π * xiStar) * (2 * π * xiStar) := h1.symm
          _ ≤ c * (2 * π * xiStar) := mul_le_mul_of_nonneg_right hc3 (by positivity)
      have h3 : 2 * π * xiStar ≤ 4 * π * x := by nlinarith only [hxhalf, hpi]
      have h4 : c * (2 * π * xiStar) ≤ c * (4 * π * x) := mul_le_mul_of_nonneg_left h3 hcpos.le
      linarith only [h2, h4]
    have hgb := hKc d hd N' hN' x hx0 hk
    have hpow : (1 / x) ^ p ≤ (2 / xiStar) ^ p := by
      refine pow_le_pow_left₀ (by positivity) ?_ p
      rw [div_le_div_iff₀ hx0 hξ]; linarith only [hxhalf]
    have hsq : √(c / x) ≤ √(2 / xiStar) * √c := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hx0 hξ]
      nlinarith only [hxhalf, hcpos]
    have hre_le : |(edgeHankelP p c (fun b => sechSqProfile b * d.bumpComb bd c N' b) (c * x ^ 2 / 3)).re| ≤
        ‖edgeHankelP p c (fun b => sechSqProfile b * d.bumpComb bd c N' b) (c * x ^ 2 / 3)‖ :=
      Complex.abs_re_le_norm _
    have hE := (Real.exp_pos (c * edgeL x)).le
    calc |(edgeHankelP p c (fun b => sechSqProfile b * d.bumpComb bd c N' b) (c * x ^ 2 / 3)).re| *
            Real.exp (c * edgeL x)
        ≤ Real.exp (c * edgeL x) *
            ‖edgeHankelP p c (fun b => sechSqProfile b * d.bumpComb bd c N' b) (c * x ^ 2 / 3)‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hre_le hE
      _ ≤ Kg * √(c / x) * (1 / x) ^ p := hgb
      _ ≤ Kg * (√(2 / xiStar) * √c) * (2 / xiStar) ^ p := by gcongr
      _ = C_tr * √c := by rw [hCtr_def]; ring
  obtain ⟨C, hC, hI⟩ := proposition_I_of_global hfr bd hK hA
    (H_tr := fun c d N' t =>
      (edgeHankelP p c (fun b => sechSqProfile b * d.bumpComb bd c N' b) t).re) hCtr0 hglob
  refine ⟨C, hC, ?_⟩
  filter_upwards [hI] with c hc d hd N' hN' x hx1 hx2
  rw [Complex.sub_re]
  exact hc d hd N' hN' x hx1 hx2

/-- Passage from `x - χ'_f ≥ C λ c^{1/2 - 2γ/3}` to energy coordinates `t - t_f ≥ C' c^{5/6 - 2γ/3}` and to
`t ≥ t_f + 1` (`ut:I` last sentence, `ut:Vac`). -/
theorem regionOne_energy_of_x {f r n : ℕ} (hfr : r + 2 ≤ 2 * f) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) {ι : Type}
    {Q : ℝ → FiniteRealDesign f r n → ι → ℝ → Prop} {C : ℝ} (hC : 0 < C)
    (hI : ∀ᶠ c' : ℝ in atTop, ∀ d ∈ 𝒦, ∀ i : ι, ∀ x : ℝ,
      xiStar + lambdaComb c' * d.sigmaF + C * lambdaComb c' * c' ^ (1 / 2 - 2 * gammaFR f r / 3) ≤ x →
      x ≤ xiStar + c' ^ (-(2 / 5 : ℝ)) → Q c' d i x) :
    ∃ C_t : ℝ, 0 < C_t ∧
      (∀ᶠ c' : ℝ in atTop, ∀ d ∈ 𝒦, ∀ i : ι, ∀ x : ℝ, 0 ≤ x →
        c' * (xiStar + lambdaComb c' * d.sigmaF) ^ 2 / 3 +
            C_t * c' ^ (5 / 6 - 2 * gammaFR f r / 3) ≤ c' * x ^ 2 / 3 →
        x ≤ xiStar + c' ^ (-(2 / 5 : ℝ)) → Q c' d i x) ∧
      (∀ᶠ c' : ℝ in atTop, ∀ d ∈ 𝒦, ∀ i : ι, ∀ x : ℝ, 0 ≤ x →
        c' * (xiStar + lambdaComb c' * d.sigmaF) ^ 2 / 3 + 1 ≤ c' * x ^ 2 / 3 →
        x ≤ xiStar + c' ^ (-(2 / 5 : ℝ)) → Q c' d i x) := by
  have hγ := three_halves_le_gammaFR hfr
  obtain ⟨M, _, _, _, hb⟩ := hK.exists_comb_bounds hA
  have hξ := xiStar_pos
  have hk := kTip_pos
  set B : ℝ := 2 * xiStar + 2 with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith only [hξ]
  set C_t : ℝ := C * kTip ^ (-(2 / 3 : ℝ)) * (2 * B + 1) / 3 with hCt_def
  have hCt_pos : 0 < C_t := by rw [hCt_def]; positivity
  have h_part1 : ∀ᶠ c' : ℝ in atTop, ∀ d ∈ 𝒦, ∀ i : ι, ∀ x : ℝ, 0 ≤ x →
      c' * (xiStar + lambdaComb c' * d.sigmaF) ^ 2 / 3 +
          C_t * c' ^ (5 / 6 - 2 * gammaFR f r / 3) ≤ c' * x ^ 2 / 3 →
      x ≤ xiStar + c' ^ (-(2 / 5 : ℝ)) → Q c' d i x := by
    have hpow_neg : 5 / 6 - 2 * gammaFR f r / 3 < 0 := by linarith only [hγ]
    have hCt_small : ∀ᶠ c' : ℝ in atTop, 3 * C_t * c' ^ (5 / 6 - 2 * gammaFR f r / 3) ≤ 1 := by
      have h := (tendsto_rpow_neg_atTop (show 0 < -(5 / 6 - 2 * gammaFR f r / 3) by linarith only [hpow_neg])).const_mul (3 * C_t)
      rw [mul_zero] at h
      filter_upwards [h.eventually_le_const one_pos] with c' hc'
      rwa [neg_neg] at hc'
    filter_upwards [hI, TwoZeroDesign.eventually_lambda_small M, hCt_small,
      tendsto_lambdaComb_atTop.eventually_le_const (zero_lt_one : (0 : ℝ) < 1),
      eventually_gt_atTop (1 : ℝ)] with c' hIc ⟨hl, hlM⟩ hcts hl1 hc1 d hd i x hx0 hx hx2
    have hcpos : 0 < c' := by linarith only [hc1]
    have hσFM : |d.sigmaF| ≤ M := by
      have := (hb d hd).1 f le_rfl (Nat.le_add_right f n)
      simpa [FiniteRealDesign.sigmaSeq] using this
    set χ : ℝ := xiStar + lambdaComb c' * d.sigmaF with hχdef
    have hχ1 : xiStar / 2 ≤ χ := by
      have h2 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hσFM) hl.le
      rw [hχdef]; linarith only [h2, hlM]
    have hχpos : 0 < χ := by linarith only [hχ1, hξ]
    have hχB : χ ≤ B := by
      have h2 := mul_le_mul_of_nonneg_left (le_of_abs_le hσFM) hl.le
      have hM : lambdaComb c' * M ≤ xiStar / 2 := hlM
      rw [hχdef, hB]; linarith only [h2, hM, hξ]
    have hδpos : 0 < 3 * C_t * c' ^ (5 / 6 - 2 * gammaFR f r / 3) := by positivity
    have hxsq : c' * χ ^ 2 + 3 * C_t * c' ^ (5 / 6 - 2 * gammaFR f r / 3) ≤ c' * x ^ 2 := by
      linarith only [hx]
    have hχx : χ ≤ x := by
      by_contra hlt
      push Not at hlt
      have h1 : x ^ 2 < χ ^ 2 := by nlinarith only [hx0, hχpos, hlt]
      nlinarith only [mul_lt_mul_of_pos_left h1 hcpos, hxsq, hδpos]
    have hlam_eq : lambdaComb c' = kTip ^ (-(2 / 3 : ℝ)) * c' ^ (-(2 / 3 : ℝ)) := by
      unfold lambdaComb; exact Real.mul_rpow hk.le hcpos.le
    have hgap_eq : C * lambdaComb c' * c' ^ (1 / 2 - 2 * gammaFR f r / 3) =
        3 * C_t * c' ^ (5 / 6 - 2 * gammaFR f r / 3) / (c' * (2 * B + 1)) := by
      have hce : c' ^ (5 / 6 - 2 * gammaFR f r / 3) / c' =
          c' ^ (-(2 / 3 : ℝ)) * c' ^ (1 / 2 - 2 * gammaFR f r / 3) := by
        rw [← Real.rpow_add hcpos, div_eq_mul_inv, ← Real.rpow_neg_one c', ← Real.rpow_add hcpos]
        congr 1; ring
      rw [hlam_eq, hCt_def]
      have hBpos : (2 * B + 1 : ℝ) ≠ 0 := by positivity
      calc C * (kTip ^ (-(2 / 3 : ℝ)) * c' ^ (-(2 / 3 : ℝ))) * c' ^ (1 / 2 - 2 * gammaFR f r / 3)
          = (C * kTip ^ (-(2 / 3 : ℝ))) * (c' ^ (-(2 / 3 : ℝ)) * c' ^ (1 / 2 - 2 * gammaFR f r / 3)) := by ring
        _ = (C * kTip ^ (-(2 / 3 : ℝ))) * (c' ^ (5 / 6 - 2 * gammaFR f r / 3) / c') := by rw [← hce]
        _ = 3 * (C * kTip ^ (-(2 / 3 : ℝ)) * (2 * B + 1) / 3) *
              c' ^ (5 / 6 - 2 * gammaFR f r / 3) / (c' * (2 * B + 1)) := by field_simp
    refine hIc d hd i x ?_ hx2
    by_cases hx1 : x ≤ χ + 1
    · have hsum : x + χ ≤ 2 * B + 1 := by linarith only [hx1, hχB]
      have hmul : 3 * C_t * c' ^ (5 / 6 - 2 * gammaFR f r / 3) ≤ c' * (2 * B + 1) * (x - χ) := by
        have hdiff : c' * (x - χ) * (x + χ) = c' * x ^ 2 - c' * χ ^ 2 := by ring
        have h1 : 3 * C_t * c' ^ (5 / 6 - 2 * gammaFR f r / 3) ≤ c' * (x - χ) * (x + χ) := by
          linarith only [hxsq, hdiff]
        have h2 : c' * (x - χ) * (x + χ) ≤ c' * (x - χ) * (2 * B + 1) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg hcpos.le (sub_nonneg.2 hχx))
        linarith only [h1, h2]
      have h3 : 3 * C_t * c' ^ (5 / 6 - 2 * gammaFR f r / 3) / (c' * (2 * B + 1)) ≤ x - χ := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < c' * (2 * B + 1))]; linarith only [hmul]
      rw [hgap_eq]; linarith only [h3, hχdef]
    · push Not at hx1
      have h1 : 3 * C_t * c' ^ (5 / 6 - 2 * gammaFR f r / 3) / (c' * (2 * B + 1)) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < c' * (2 * B + 1))]
        have : 1 ≤ c' * (2 * B + 1) := by nlinarith only [hc1, hB1]
        linarith only [hcts, this]
      rw [hgap_eq]; linarith only [hx1, h1, hχdef]
  have hpow_neg : 5 / 6 - 2 * gammaFR f r / 3 < 0 := by linarith only [hγ]
  have hle1 : ∀ᶠ c' : ℝ in atTop, C_t * c' ^ (5 / 6 - 2 * gammaFR f r / 3) ≤ 1 := by
    have h := (tendsto_rpow_neg_atTop (show 0 < -(5 / 6 - 2 * gammaFR f r / 3) by linarith only [hpow_neg])).const_mul C_t
    rw [mul_zero] at h
    filter_upwards [h.eventually_le_const one_pos] with c' hc'
    rwa [neg_neg] at hc'
  refine ⟨C_t, hCt_pos, h_part1, ?_⟩
  filter_upwards [h_part1, hle1] with c' hp h1 d hd i x hx0 hx hx2
  exact hp d hd i x hx0 (by linarith only [hx, h1]) hx2

/-! ### 5. Proposition III (`ut:III`): full positivity of `g_w` at every fixed `(w, Q)` -/

/-- The bumped comb `P_r · B_D^{(f),(p)}` at weight `prob.w` with the cut `bumpCut` above the bump block. -/
noncomputable def frBumpB (prob : FixedWeightProblem) {f r n : ℕ} (d : FiniteRealDesign f r n)
    (c : ℝ) : ℂ → ℂ :=
  d.bumpComb (probBump prob) c (bumpCut (probBump prob) (f + n) c)

/-- The order-`w` odd test `g_w = ½(h_r^{(p)} - ℋ_w h_r^{(p)})` of `ut:III` and `ut:Vac`. -/
noncomputable def frBumpG (prob : FixedWeightProblem) {f r n : ℕ} (d : FiniteRealDesign f r n)
    (c : ℝ) : ℝ → ℝ :=
  pairOdd (combProfile c (frBumpB prob d c))
    (hankelTransform prob.w (combProfile c (frBumpB prob d c)))

lemma tAiry_eq_chi_FR {f r n : ℕ} (d : FiniteRealDesign f r n) {c : ℝ} (hc : 0 < c)
    (hχ : 0 ≤ xiStar + lambdaComb c * d.sigmaF) :
    tAiry c d.q = c * (xiStar + lambdaComb c * d.sigmaF) ^ 2 / 3 := by
  unfold FiniteRealDesign.sigmaF sigmaOfAiry at hχ ⊢
  exact tAiry_eq hc hχ

/-- **Proposition III (`ut:III`, `upper_transfer.tex` lines 346--352)** — *positivity of `g_w` at fixed `(w, Q)`*:
for every fixed-weight problem `prob`, every `f ≥ 1, r ≥ 0` with `γ = 2f - 1/2 - r ≥ 3/2` (`r + 2 ≤ 2 f`),
and every compact family `𝒦` of admissible `FiniteRealDesign f r n`:
there is `C_t > 0` such that eventually for all `d ∈ 𝒦`,
1. `g_w(t) > 0` for all `t ≥ t_f + C_t c'^{5/6 - 2γ/3}` (where `t_f = tAiry c d.q = c' (χ'_f)^2 / 3`);
2. in particular `g_w(t) > 0` for all `t ≥ t_f + 1`. -/
theorem proposition_III (prob : FixedWeightProblem) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ C_t : ℝ, 0 < C_t ∧
      (∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ t : ℝ,
        tAiry c d.q + C_t * c ^ (5 / 6 - 2 * gammaFR f r / 3) ≤ t → 0 < frBumpG prob d c t) ∧
      (∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ t : ℝ,
        tAiry c d.q + 1 ≤ t → 0 < frBumpG prob d c t) := by
  have hf := one_le_f_of_cond hfr
  set P := rpParams (prob.w - 1)
  obtain ⟨M, _, _, _, hb⟩ := hK.exists_comb_bounds hA
  obtain ⟨C, hC, hI⟩ := proposition_I hfr P.bumpData (prob.w - 1) hK hA
  obtain ⟨C_t, hCt, hIt_sharp, hIt_one⟩ := regionOne_energy_of_x hfr hK hA (ι := ℕ)
    (Q := fun c d N' x => f + n ≤ N' →
      0 < (sechSqProfile (x : ℂ) * d.bumpComb P.bumpData c N' (x : ℂ) -
        edgeHankelP (prob.w - 1) c (fun b => sechSqProfile b * d.bumpComb P.bumpData c N' b)
          (c * x ^ 2 / 3)).re)
    hC (hI.mono fun c h d hd N' x h1 h2 hN => h d hd N' hN x h1 h2)
  have h2g : ∀ {c : ℝ} {d : FiniteRealDesign f r n} {t C_d : ℝ},
      0 < c → 0 < t → InnerCombHyp c (frBumpB prob d c) →
      DecayBound c C_d (combProfile c (frBumpB prob d c)) →
      0 < (sechSqProfile ((xOf c t : ℝ) : ℂ) * frBumpB prob d c ((xOf c t : ℝ) : ℂ) -
        edgeHankelP (prob.w - 1) c (fun b => sechSqProfile b * frBumpB prob d c b) t).re →
      0 < frBumpG prob d c t := by
    intro c d t C_d hc ht0 hI' hd1 hpos
    have e1 : combH0 (frBumpB prob d c) ((xOf c t : ℝ) : ℂ) = (combProfile c (frBumpB prob d c) t : ℂ) :=
      hI'.combProfile_eq ht0
    have e2 := hI'.edgeHankelP_eq (prob.w - 1) hc hd1 ht0
    rw [Nat.sub_add_cancel prob.hw] at e2
    show 0 < pairOdd (combProfile c (frBumpB prob d c))
      (hankelTransform prob.w (combProfile c (frBumpB prob d c))) t
    unfold pairOdd
    have h1' : 0 < (((combProfile c (frBumpB prob d c) t : ℝ) : ℂ) -
        ((hankelTransform prob.w (combProfile c (frBumpB prob d c)) t : ℝ) : ℂ)).re := by
      rw [← e1, ← e2]; exact hpos
    rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h1'
    linarith only [h1']
  refine ⟨C_t, hCt, ?_, ?_⟩
  · filter_upwards [hIt_sharp, bumped_regionII_FR_pos (prob.w - 1) P hfr hK hA,
      bumpComb_k7W hf prob (probBump prob) hK hA, bumpComb_innerCombHyp hf (probBump prob) hK hA,
      TwoZeroDesign.eventually_lambda_small M, eventually_gt_atTop (0 : ℝ)]
      with c hI1 hII hk7 hin ⟨hl, hlM⟩ hc d hd t ht
    have hσFM : |d.sigmaF| ≤ M := by
      have := (hb d hd).1 f le_rfl (Nat.le_add_right f n)
      simpa [FiniteRealDesign.sigmaSeq] using this
    have hχ0 : 0 ≤ xiStar + lambdaComb c * d.sigmaF := by
      have h2 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hσFM) hl.le
      linarith only [h2, hlM, xiStar_pos]
    have htq := tAiry_eq_chi_FR d hc hχ0
    have hdt : 0 < C_t * c ^ (5 / 6 - 2 * gammaFR f r / 3) := by positivity
    have hq0 : 0 ≤ tAiry c d.q := tAiry_nonneg hc d.q
    have ht0 : 0 < t := by linarith only [hq0, hdt, ht]
    have hx0 : 0 ≤ xOf c t := Real.sqrt_nonneg _
    have hxsq : c * xOf c t ^ 2 / 3 = t := by rw [sq_xOf hc ht0.le]; field_simp
    have hN' := le_bumpCut (probBump prob) (f + n) c
    have hcut := bumpCut_spec (probBump prob) (f + n) hc
    obtain ⟨_, _, hd1, -⟩ := hk7 d hd _ hN'
    have hpos_x : 0 < (sechSqProfile ((xOf c t : ℝ) : ℂ) * frBumpB prob d c ((xOf c t : ℝ) : ℂ) -
        edgeHankelP (prob.w - 1) c (fun b => sechSqProfile b * frBumpB prob d c b) t).re := by
      have key : 0 < (sechSqProfile ((xOf c t : ℝ) : ℂ) * frBumpB prob d c ((xOf c t : ℝ) : ℂ) -
          edgeHankelP (prob.w - 1) c (fun b => sechSqProfile b * frBumpB prob d c b)
            (c * xOf c t ^ 2 / 3)).re := by
        by_cases h : xOf c t ≤ xiStar + c ^ (-(2 / 5 : ℝ))
        · exact hI1 d hd _ (xOf c t) hx0 (by rw [hxsq, ← htq]; exact ht) h hN'
        · exact hII d hd _ hN' hcut (xOf c t) (not_le.1 h).le
      rwa [hxsq] at key
    exact h2g hc ht0 (hin d hd _ hN') hd1 hpos_x
  · filter_upwards [hIt_one, bumped_regionII_FR_pos (prob.w - 1) P hfr hK hA,
      bumpComb_k7W hf prob (probBump prob) hK hA, bumpComb_innerCombHyp hf (probBump prob) hK hA,
      TwoZeroDesign.eventually_lambda_small M, eventually_gt_atTop (0 : ℝ)]
      with c hI1 hII hk7 hin ⟨hl, hlM⟩ hc d hd t ht
    have hσFM : |d.sigmaF| ≤ M := by
      have := (hb d hd).1 f le_rfl (Nat.le_add_right f n)
      simpa [FiniteRealDesign.sigmaSeq] using this
    have hχ0 : 0 ≤ xiStar + lambdaComb c * d.sigmaF := by
      have h2 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hσFM) hl.le
      linarith only [h2, hlM, xiStar_pos]
    have htq := tAiry_eq_chi_FR d hc hχ0
    have hq0 : 0 ≤ tAiry c d.q := tAiry_nonneg hc d.q
    have ht0 : 0 < t := by linarith only [hq0, ht]
    have hx0 : 0 ≤ xOf c t := Real.sqrt_nonneg _
    have hxsq : c * xOf c t ^ 2 / 3 = t := by rw [sq_xOf hc ht0.le]; field_simp
    have hN' := le_bumpCut (probBump prob) (f + n) c
    have hcut := bumpCut_spec (probBump prob) (f + n) hc
    obtain ⟨_, _, hd1, -⟩ := hk7 d hd _ hN'
    have hpos_x : 0 < (sechSqProfile ((xOf c t : ℝ) : ℂ) * frBumpB prob d c ((xOf c t : ℝ) : ℂ) -
        edgeHankelP (prob.w - 1) c (fun b => sechSqProfile b * frBumpB prob d c b) t).re := by
      have key : 0 < (sechSqProfile ((xOf c t : ℝ) : ℂ) * frBumpB prob d c ((xOf c t : ℝ) : ℂ) -
          edgeHankelP (prob.w - 1) c (fun b => sechSqProfile b * frBumpB prob d c b)
            (c * xOf c t ^ 2 / 3)).re := by
        by_cases h : xOf c t ≤ xiStar + c ^ (-(2 / 5 : ℝ))
        · exact hI1 d hd _ (xOf c t) hx0 (by rw [hxsq, ← htq]; exact ht) h hN'
        · exact hII d hd _ hN' hcut (xOf c t) (not_le.1 h).le
      rwa [hxsq] at key
    exact h2g hc ht0 (hin d hd _ hN') hd1 hpos_x

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.proposition_I_of_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proposition_I_of_global

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.proposition_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proposition_I

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.proposition_III' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proposition_III

end FormalResearch.ModularBootstrap.Upper.FiniteReal
