module

public import FormalResearch.ModularBootstrap.Upper.FiniteReal.WindowLimit
public import FormalResearch.ModularBootstrap.TwoLevel.TwoZeroBumpBands

/-!
# Cardy tails for general `(f, r)` designs at every fixed weight (`upper_transfer.tex`, Lemma T `ut:T`, `ut:Vac`)

Source: `CFT/modular_bootstrap/paper/upper_transfer.tex`, Lemma T (`ut:T`, lines 457--475).

For any `FixedWeightProblem`, any `f ≥ 1, r ≥ 0` with `γ = 2f - 1/2 - r ≥ 3/2` (`r + 2 ≤ 2 f`), and any compact
family `𝒦` of admissible `FiniteRealDesign f r n`:

* `comb_le_ref_lobe_FR`: `‖B_D^{(f)}(x)‖ ≤ C ‖B_ref^{(f)}(x)‖` on `[0, ξ_*]` for arbitrary `f ≥ 1`;
* `lobe_pointwise_FR`: `‖P_r(x) B_D^{(f)}(x)‖ e^{c L(x)} ≤ K (ξ_* - x)^{-γ} e^{c (U+L)(x)}` on `0 ≤ x ≤ ξ_* - S₁ λ`;
* `lobe_bound_FR`: `∫_{0 < t ≤ t_S} |h_r^{(p)}| V dt ≤ F_{f,r} (C_L S^{1-γ} + ε)`;
* `band_bound_FR`: `∫_{χ_{N₁+1} ≤ x ≤ ξ_* + r₀} |h_r^{(p)}| V dt ≤ F_{f,r} C_T N₁^{(2/3)(1-γ)}`;
* `far_bound_FR`: `∫_{x ≥ ξ_* + r₀} |h_r^{(p)}| V dt ≤ C_far √c`.

All results are proved unconditionally.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.Upper.FiniteReal

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Holes FormalResearch.ModularBootstrap.Upper.Positivity
open FormalResearch.ModularBootstrap.Upper.Window.Cardy FormalResearch.ModularBootstrap.Upper.Window.Tail
open FormalResearch.ModularBootstrap.Upper.Bump FormalResearch.ModularBootstrap.TwoLevel
open FiniteRealDesign

/-! ### 1. Complex bump ratio on the real axis -/

theorem bumpComb_ofReal_FR {f r n : ℕ} (_hf : 1 ≤ f) (bd : BumpData) :
    ∃ Cp C' : ℝ, ∀ᶠ c in atTop, ∀ d : FiniteRealDesign f r n, ∀ N' : ℕ, f + n ≤ N' →
      ∀ x : ℝ, 0 ≤ x → ∃ R : ℝ, 1 ≤ R ∧ R ≤ Cp ∧ (x ≤ xiStar + bd.r → R ≤ 1 + C' / c) ∧
        d.bumpComb bd c N' (x : ℂ) = (R : ℂ) * d.fullComb c (x : ℂ) := by
  refine ⟨bumpC bd (1 / 4), bumpC' bd (1 / 4), ?_⟩
  filter_upwards [bump_lemma bd (η₀ := 1 / 4) (by norm_num) le_rfl] with c hb d N' hN' x hx
  obtain ⟨hc, hbm, h1, h2, h3⟩ := hb f (f + n) N' d.sigmaSeq
    (fun k => lambdaComb c * d.epsHatSite k) x (Nat.le_add_right f n) hN' hx
  refine ⟨_, h1, h2, h3, ?_⟩
  have e1 : d.bumpComb bd c N' (x : ℂ) = (((tFacProd c d.p x *
      (bumpFactor bd c (1 / 4) (f + n) N' x *
        combReal c f (f + n) (1 / 4) d.sigmaSeq (fun k => lambdaComb c * d.epsHatSite k) x)) : ℝ) : ℂ) := by
    unfold bumpComb bumpedBase; rw [hbm, tFacProd_eq]; push_cast; ring
  have e2 : d.fullComb c (x : ℂ) = (((tFacProd c d.p x *
      combReal c f (f + n) (1 / 4) d.sigmaSeq (fun k => lambdaComb c * d.epsHatSite k) x) : ℝ) : ℂ) := by
    unfold fullComb comb; rw [hc, tFacProd_eq]; push_cast; ring
  rw [e1, e2]; push_cast; ring

theorem combProfile_bump_ratio_FR {f r n : ℕ} (hf : 1 ≤ f) (bd : BumpData) :
    ∃ Cp C' : ℝ, ∀ᶠ c in atTop, ∀ d : FiniteRealDesign f r n, ∀ N' : ℕ, f + n ≤ N' → ∀ t : ℝ,
      ∃ R : ℝ, 1 ≤ R ∧ R ≤ Cp ∧ (xOf c t ≤ xiStar + bd.r → R ≤ 1 + C' / c) ∧
        combProfile c (d.bumpComb bd c N') t = R * combProfile c (d.fullComb c) t := by
  obtain ⟨Cp, C', h⟩ := re_profile_bump_FR (f := f) (r := r) (n := n) hf bd
  refine ⟨Cp, C', ?_⟩
  filter_upwards [h] with c hc d N' hN' t
  exact hc d N' hN' (xOf c t) (xOf_nonneg c t)

lemma norm_fullComb_ofReal {f r n : ℕ} (d : FiniteRealDesign f r n) (c x : ℝ) :
    ‖d.fullComb c (x : ℂ)‖ = |tFacProd c d.p x| * ‖d.comb c (x : ℂ)‖ := by
  unfold fullComb
  rw [norm_mul, norm_realFactorProd_ofReal]

lemma fullComb_innerCombHyp {f r n : ℕ} (hf : 1 ≤ f) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦, InnerCombHyp c (d.fullComb c) := by
  obtain ⟨M, E, _, _, hb⟩ := hK.exists_comb_bounds hA
  filter_upwards [finiteRealComb_innerCombHyp f (f + n) r hf (Nat.le_add_right f n) M E,
    eventually_gt_atTop (0 : ℝ)] with c hin hc d hd
  have hl := lambdaComb_pos' hc
  have hfb := comb_family_bounds hl (hb d hd)
  exact hin d.sigmaSeq (fun k => lambdaComb c * d.epsHatSite k) hfb.1 hfb.2 d.p

/-! ### 2. Lobe ratio `‖B_D^{(f)}‖ ≤ C ‖B_ref^{(f)}‖` for every `f ≥ 1` -/

/-- `1/2 ≤ Φ_k` for every `k ≥ 1`. -/
lemma half_le_phiQuantile {k : ℕ} (hk : 1 ≤ k) : (1 / 2 : ℝ) ≤ phiQuantile (k : ℝ) := by
  unfold phiQuantile
  have h1 : (3 / 4 : ℝ) ≤ (k : ℝ) - 1 / 4 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [this]
  have h2 : (1 / 2 : ℝ) ^ (3 : ℕ) ≤ ((3 / 4 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast ((3 / 4 : ℝ) ^ (2 / 3 : ℝ)), ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) ^ (2 / 3 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h4 : ((3 / 4 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) < (1 / 2 : ℝ) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith only [h2, h4]
  exact h3.trans (Real.rpow_le_rpow (by norm_num) h1 (by norm_num))

/-- `χ_k ≥ ξ_* + λ / 4` for all `k ≥ 1` when `λ Φ_k ≤ 1`. -/
lemma chiQuantile_ge_quarter {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k)
    (hΦ : lambdaComb c * phiQuantile (k : ℝ) ≤ 1) :
    xiStar + lambdaComb c / 4 ≤ chiQuantile c (k : ℝ) := by
  have hk4 : (1 / 4 : ℝ) ≤ (k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [this]
  have hlam := lambdaComb_pos' hc
  obtain ⟨hlo, -⟩ := siteRadius_bounds hc hk4
  unfold siteRadius at hlo
  have hΦhalf : (1 / 2 : ℝ) ≤ phiQuantile (k : ℝ) := half_le_phiQuantile hk
  have hc1 := c1K0_le
  have hc0 := c1K0_pos
  set u := lambdaComb c * phiQuantile (k : ℝ) with hu
  have hu1 : lambdaComb c / 2 ≤ u := by rw [hu]; nlinarith only [hlam, hΦhalf]
  have hu0 : 0 ≤ u := by linarith only [hlam, hu1]
  have h1 : u / 2 ≤ u * (1 - (2 * c1K0 / 3) * u) := by
    have : (2 * c1K0 / 3) * u ≤ 1 / 2 := by nlinarith only [hc0, hc1, hΦ, hu0]
    nlinarith only [this, hu0]
  linarith only [hlo, hu1, h1]

/-- Simple-zero lobe ratio with `χ₀ ≥ ξ_* + λ/4`: `|T_{χ'}(x)| ≤ ((π/2) max(4M, 1) / lobeCLin) |T_{χ₀}(x)|`. -/
lemma abs_tFac_ratio_le_quarter {x χ' χ₀ lam M : ℝ} (hx0 : 0 ≤ x) (hxξ : x ≤ xiStar) (hlam : 0 < lam)
    (hχ' : |χ' - xiStar| ≤ M * lam) (hχ₀ : xiStar + lam / 4 ≤ χ₀) (hχ₀u : χ₀ ≤ xiStar + 1) :
    |tFac χ' x| ≤ ((π / 2) * max (4 * M) 1 / lobeCLin) * |tFac χ₀ x| := by
  have hπ := Real.pi_pos
  have hcl := lobeCLin_pos
  have hlow := abs_tFac_ge (χ := χ₀) hx0 (by linarith only [hxξ, hχ₀, hlam])
    (by linarith only [hχ₀, hlam]) (by linarith only [hx0, hχ₀u])
  refine (abs_tFac_le _ _).trans ?_
  have h1 : |x - χ'| ≤ M * lam + (xiStar - x) := by
    have : x - χ' = (x - xiStar) - (χ' - xiStar) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonpos (by linarith only [hxξ] : x - xiStar ≤ 0)]
    linarith only [hχ']
  have h2 : M * lam + (xiStar - x) ≤ max (4 * M) 1 * (lam / 4 + (xiStar - x)) := by
    have hm1 : 4 * M ≤ max (4 * M) 1 := le_max_left _ _
    have hm2 : 1 ≤ max (4 * M) 1 := le_max_right _ _
    nlinarith only [hm1, hm2, hlam, hxξ]
  have h3 : lam / 4 + (xiStar - x) ≤ χ₀ - x := by linarith only [hχ₀]
  have hmax : 0 ≤ max (4 * M) 1 := le_trans zero_le_one (le_max_right _ _)
  calc π * |x - χ'| / 2 ≤ π * (max (4 * M) 1 * (χ₀ - x)) / 2 := by
        have : |x - χ'| ≤ max (4 * M) 1 * (χ₀ - x) :=
          h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hmax))
        gcongr
    _ = (π / 2 * max (4 * M) 1 / lobeCLin) * (lobeCLin * (χ₀ - x)) := by field_simp
    _ ≤ _ := by gcongr

/-- **`‖B_D^{(f)}(x)‖ ≤ C ‖B_ref^{(f)}(x)‖` on the lobe `[0, ξ_*]`**, for arbitrary `f ≥ 1`. -/
theorem comb_le_ref_lobe_FR {f r n : ℕ} (hf : 1 ≤ f) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ x : ℝ, 0 ≤ x → x ≤ xiStar →
      ‖d.comb c (x : ℂ)‖ ≤ C * ‖refComb c f (1 / 4) (x : ℂ)‖ := by
  obtain ⟨M, E, _, _, hb⟩ := hK.exists_comb_bounds hA
  obtain ⟨_, -, hgev⟩ := siteGap_eventually_le
  have hCz : 0 ≤ (π / 2) * max (4 * M) 1 / lobeCLin := by
    have := lobeCLin_pos; have := Real.pi_pos
    have : (0 : ℝ) ≤ max (4 * M) 1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  have hCp := pairRatioConst_nonneg M E
  refine ⟨((π / 2) * max (4 * M) 1 / lobeCLin) * pairRatioConst M E ^ (f + n - f), by positivity, ?_⟩
  set Φm : ℝ := phiQuantile (((f + n : ℕ) : ℝ) + 2) with hΦm
  have hsm : ∀ᶠ c in atTop, lambdaComb c * Φm ≤ 1 ∧ lambdaComb c * M ≤ 1 ∧ lambdaComb c * E ≤ 1 / 2 := by
    have h := tendsto_lambdaComb_atTop
    have h1 := h.mul_const Φm; have h2 := h.mul_const M; have h3 := h.mul_const E
    rw [zero_mul] at h1 h2 h3
    exact (h1.eventually_le_const one_pos).and
      ((h2.eventually_le_const one_pos).and (h3.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)))
  filter_upwards [refComb_eq_split f (f + n) (Nat.le_add_right f n) (η₀ := 1 / 4) (by norm_num) le_rfl,
    hgev, hsm, eventually_gt_atTop (0 : ℝ)] with c hsp hgap hsm' hc d hd x hx0 hxξ
  obtain ⟨hlΦ, hlM, hlE⟩ := hsm'
  obtain ⟨hgk, -, -, hg1⟩ := hgap
  have hlam := lambdaComb_pos' hc
  have hbim : |((x : ℂ)).im| < 7 / 8 := by simp
  have hsp' := hsp hbim
  have hphi_le : ∀ k : ℕ, 1 ≤ k → k ≤ f + n → lambdaComb c * phiQuantile (k : ℝ) ≤ 1 ∧
      chiQuantile c (k : ℝ) ≤ xiStar + 1 := fun k hk1 hk => by
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hle : phiQuantile (k : ℝ) ≤ Φm := by
      rw [hΦm]; unfold phiQuantile
      apply Real.rpow_le_rpow (by linarith only [hk1r]) _ (by norm_num)
      have : (k : ℝ) ≤ ((f + n : ℕ) : ℝ) := by exact_mod_cast hk
      linarith only [this]
    have h1 : lambdaComb c * phiQuantile (k : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hle hlam.le).trans hlΦ
    refine ⟨h1, ?_⟩
    have := (refSite_bounds hc (k := k) (N := f + n) hk1 hk).2
    rw [← hΦm] at this
    linarith only [this, hlΦ]
  have hzero : ‖blaschkeT (designSite c d.sigmaSeq f : ℂ) (x : ℂ)‖ ≤
      ((π / 2) * max (4 * M) 1 / lobeCLin) * ‖blaschkeT (chiQuantile c (f : ℝ) : ℂ) (x : ℂ)‖ := by
    rw [tFac_eq, tFac_eq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    obtain ⟨h1, h3⟩ := hphi_le f hf (Nat.le_add_right f n)
    refine abs_tFac_ratio_le_quarter (lam := lambdaComb c) (M := M) hx0 hxξ hlam ?_
      (chiQuantile_ge_quarter hc hf h1) h3
    have := (hb d hd).1 f le_rfl (Nat.le_add_right f n)
    unfold designSite
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hlam, mul_comm]
    exact mul_le_mul_of_nonneg_right this hlam.le
  have hpair : ∀ i ∈ Finset.range (f + n - f),
      ‖pairT (designSite c d.sigmaSeq (f + 1 + i)) (lambdaComb c * d.epsHatSite (f + 1 + i)) (x : ℂ)‖ ≤
        pairRatioConst M E *
          ‖pairT (chiQuantile c ((f + 1 + i : ℕ) : ℝ)) (1 / 4 * siteGap c (f + 1 + i)) (x : ℂ)‖ := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [norm_pairT_ofReal, norm_pairT_ofReal]
    obtain ⟨h1, h3⟩ := hphi_le (f + 1 + i) (by omega) (by omega)
    have h2 := chiQuantile_ge_half hc (k := f + 1 + i) (by omega) h1
    have hε := (hb d hd).2 (f + 1 + i) (by omega) (by omega)
    have hsg0 := siteGap_nonneg hc (k := f + 1 + i) (by omega)
    have hsg1 := (hgk (f + 1 + i) (by omega)).trans hg1
    refine pair_ratio_le (lam := lambdaComb c) (M := M) (E := E) hx0 hxξ hlam ?_
      (by rw [mul_comm]; exact hlM) h2 h3 (mul_nonneg hlam.le hε.1) ?_
      (by rw [mul_comm]; exact hlE) (by positivity) (by linarith only [hsg1])
    · have := (hb d hd).1 (f + 1 + i) (by omega) (by omega)
      unfold designSite
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hlam, mul_comm]
      exact mul_le_mul_of_nonneg_right this hlam.le
    · have := mul_le_mul_of_nonneg_left hε.2 hlam.le
      linarith only [this]
  have hprod : ∏ i ∈ Finset.range (f + n - f),
      ‖pairT (designSite c d.sigmaSeq (f + 1 + i)) (lambdaComb c * d.epsHatSite (f + 1 + i)) (x : ℂ)‖ ≤
      pairRatioConst M E ^ (f + n - f) * ∏ i ∈ Finset.range (f + n - f),
        ‖pairT (chiQuantile c ((f + 1 + i : ℕ) : ℝ)) (1 / 4 * siteGap c (f + 1 + i)) (x : ℂ)‖ := by
    calc _ ≤ ∏ i ∈ Finset.range (f + n - f), (pairRatioConst M E *
          ‖pairT (chiQuantile c ((f + 1 + i : ℕ) : ℝ)) (1 / 4 * siteGap c (f + 1 + i)) (x : ℂ)‖) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hpair
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  unfold FiniteRealDesign.comb designComb
  rw [hsp', norm_mul, norm_mul, norm_mul, norm_mul, norm_prod, norm_prod]
  have ht := norm_nonneg (combTail c (f + n) (1 / 4) (x : ℂ))
  have hP0 : 0 ≤ ∏ i ∈ Finset.range (f + n - f),
      ‖pairT (designSite c d.sigmaSeq (f + 1 + i)) (lambdaComb c * d.epsHatSite (f + 1 + i)) (x : ℂ)‖ :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc ‖blaschkeT (designSite c d.sigmaSeq f : ℂ) (x : ℂ)‖ * _ * ‖combTail c (f + n) (1 / 4) (x : ℂ)‖
      ≤ (((π / 2) * max (4 * M) 1 / lobeCLin) * ‖blaschkeT (chiQuantile c (f : ℝ) : ℂ) (x : ℂ)‖) *
        (pairRatioConst M E ^ (f + n - f) * ∏ i ∈ Finset.range (f + n - f),
          ‖pairT (chiQuantile c ((f + 1 + i : ℕ) : ℝ)) (1 / 4 * siteGap c (f + 1 + i)) (x : ℂ)‖) *
        ‖combTail c (f + n) (1 / 4) (x : ℂ)‖ :=
        mul_le_mul (mul_le_mul hzero hprod hP0 (by positivity)) le_rfl ht (by positivity)
    _ = _ := by ring

/-! ### 3. Deep lobe estimate for general `(f, r)` at every fixed weight -/

/-- Pointwise lobe bound (`ut:T` proof): for `0 ≤ x < ξ_*` with `λ S₁ ≤ ξ_* - x`,
`‖P_r(x) B_D^{(f)}(x)‖ e^{c L(x)} ≤ K (ξ_* - x)^{-γ} e^{c (U+L)(x)}`. -/
theorem lobe_pointwise_FR {f r n : ℕ} (hf : 1 ≤ f) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ K S₁ : ℝ, 0 ≤ K ∧ 0 ≤ S₁ ∧ ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ x : ℝ, 0 ≤ x → x < xiStar →
      lambdaComb c * S₁ ≤ xiStar - x →
      ‖d.fullComb c (x : ℂ)‖ * Real.exp (c * Bessel.besselL x) ≤
        K * (xiStar - x) ^ (-gammaFR f r) * Real.exp (c * (majorantReal x + slitL x)) := by
  obtain ⟨C6, hC6, h6⟩ := lobe_upper_K6b_blaschke
  obtain ⟨Cr, hCr0, hr⟩ := comb_le_ref_lobe_FR hf hK hA
  obtain ⟨S₁, hS₁0, hS₁⟩ := hK.exists_sigmaP_bound
  have hπ := Real.pi_pos
  have hcl := lobeCLin_pos
  refine ⟨π ^ r * Cr * C6 * lobeCLin ^ (-(2 * n1Comb f)), S₁, by positivity, hS₁0, ?_⟩
  filter_upwards [h6, hr, eventually_gt_atTop (0 : ℝ)] with c h6c hrc hc d hd x hx0 hxξ hdx
  have hlam := lambdaComb_pos' hc
  have hd0 : 0 < xiStar - x := by linarith only [hxξ]
  have hTb := abs_tFacProd_le_lobe hlam (hS₁ d hd) hxξ hdx
  have hB1 := hrc d hd x hx0 hxξ.le
  have hK6 := h6c f (1 / 4) x hf (by norm_num) le_rfl ⟨hx0, hxξ⟩
  have hsl : slitL x = Bessel.besselL x := slitL_eq_besselL hx0
  have hlow := abs_tFac_ge (χ := xiStar) hx0 hxξ.le le_rfl (by linarith only [hx0])
  have hTx : ‖blaschkeT (xiStar : ℂ) (x : ℂ)‖ = |tFac xiStar x| := by
    rw [tFac_eq, Complex.norm_real, Real.norm_eq_abs]
  have hTpos : 0 < lobeCLin * (xiStar - x) := mul_pos hcl hd0
  have h2n_pos : (0 : ℝ) ≤ 2 * n1Comb f := by
    unfold n1Comb
    have h1f : (1 : ℝ) ≤ f := by exact_mod_cast hf
    linarith only [h1f]
  have hpow : ‖blaschkeT (xiStar : ℂ) (x : ℂ)‖ ^ (-(2 * n1Comb f)) ≤
      (lobeCLin * (xiStar - x)) ^ (-(2 * n1Comb f)) := by
    rw [hTx]; exact Real.rpow_le_rpow_of_nonpos hTpos hlow (by linarith only [h2n_pos])
  have hexp : 0 < Real.exp (c * (majorantReal x + slitL x)) := Real.exp_pos _
  have hmain : ‖refComb c f (1 / 4) (x : ℂ)‖ * Real.exp (c * Bessel.besselL x) ≤
      C6 * (lobeCLin * (xiStar - x)) ^ (-(2 * n1Comb f)) * Real.exp (c * (majorantReal x + slitL x)) := by
    rw [← hsl]
    refine hK6.1.trans (hK6.2.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC6.le) hexp.le
  rw [norm_fullComb_ofReal]
  have hE0 := (Real.exp_pos (c * Bessel.besselL x)).le
  calc |tFacProd c d.p x| * ‖d.comb c (x : ℂ)‖ * Real.exp (c * Bessel.besselL x)
      ≤ (π ^ r * (xiStar - x) ^ r) * (Cr * ‖refComb c f (1 / 4) (x : ℂ)‖) *
          Real.exp (c * Bessel.besselL x) := by gcongr
    _ = (π ^ r * (xiStar - x) ^ r) * Cr *
          (‖refComb c f (1 / 4) (x : ℂ)‖ * Real.exp (c * Bessel.besselL x)) := by ring
    _ ≤ (π ^ r * (xiStar - x) ^ r) * Cr *
          (C6 * (lobeCLin * (xiStar - x)) ^ (-(2 * n1Comb f)) *
            Real.exp (c * (majorantReal x + slitL x))) := by gcongr
    _ = π ^ r * Cr * C6 * lobeCLin ^ (-(2 * n1Comb f)) * (xiStar - x) ^ (-gammaFR f r) *
          Real.exp (c * (majorantReal x + slitL x)) := by
        rw [Real.mul_rpow hcl.le hd0.le]
        have e : (xiStar - x) ^ r * (xiStar - x) ^ (-(2 * n1Comb f)) = (xiStar - x) ^ (-gammaFR f r) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hd0]
          congr 1; unfold n1Comb gammaFR; ring
        calc _ = π ^ r * Cr * C6 * lobeCLin ^ (-(2 * n1Comb f)) *
              ((xiStar - x) ^ r * (xiStar - x) ^ (-(2 * n1Comb f))) *
              Real.exp (c * (majorantReal x + slitL x)) := by ring
          _ = _ := by rw [e]

/-- **Deep lobe estimate (`ut:T`, lobe part)** for general `(f, r)` at every fixed weight:
`∫_{0 < t ≤ t_S} |h_r^{(p)}| V dt ≤ F_{f,r} (C_L S^{1-γ} + ε)`. -/
theorem lobe_bound_FR (prob : FixedWeightProblem) (bd : BumpData) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ C_L S₀ : ℝ, 0 ≤ C_L ∧ 0 < S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' →
        (∫ t in Ioc 0 (c * (xiStar + lambdaComb c * (-S)) ^ 2 / 3),
            |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t) ≤
          normF prob f r c * (C_L * S ^ (1 - gammaFR f r) + ε) := by
  have hf := one_le_f_of_cond hfr
  have hγ := three_halves_le_gammaFR hfr
  obtain ⟨K, S₁, hK0, hS₁0, hpt⟩ := lobe_pointwise_FR hf hK hA
  obtain ⟨_, C', hbump⟩ := bumpComb_ofReal_FR (f := f) (r := r) (n := n) hf bd
  have hξ := xiStar_pos
  obtain ⟨CF, cF, hCF, hFb⟩ := cardyFarBoundP_prob prob (x₀ := xiStar / 2) (half_pos hξ)
  have hFc := normFConst_pos prob f r
  set C'' : ℝ := max C' 0 with hC''
  have hC''0 : 0 ≤ C'' := le_max_right _ _
  set CF' : ℝ := CF * (1 + xiStar) ^ (prob.w - 1) with hCF'
  have hCF'0 : 0 ≤ CF' := by rw [hCF']; positivity
  set Kb : ℝ := 2 * K with hKb
  have hKb0 : 0 ≤ Kb := by rw [hKb]; positivity
  set K₁ : ℝ := Kb * (xiStar / 2) ^ (-gammaFR f r) * xiStar ^ (prob.w - 1) with hK₁
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hγ1 : 0 < gammaFR f r - 1 := by linarith only [hγ]
  set CL : ℝ := Kb * CF' * √xiStar * kTip ^ ((2 * gammaFR f r - 2) / 3) /
      ((gammaFR f r - 1) * normFConst prob f r) with hCL
  have hCL0 : 0 ≤ CL := by rw [hCL]; have := kTip_pos; positivity
  refine ⟨CL, S₁ + 1, hCL0, by linarith only [hS₁0], fun S hS ε hε => ?_⟩
  have hS1 : 0 < S := by linarith only [hS₁0, hS]
  have hexp_decay : Tendsto (fun c : ℝ => c * Real.exp (-(c * lobeGamma))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := (h1.comp (tendsto_id.atTop_mul_const lobeGamma_pos)).div_const lobeGamma
    rw [zero_div] at h2
    refine h2.congr fun c => ?_
    dsimp only [Function.comp_def, id_eq]; have := lobeGamma_pos.ne'; field_simp
  have hsmall_ev : ∀ᶠ c in atTop,
      (xiStar / 2) ^ 2 / 3 * K₁ * (c * Real.exp (-(c * lobeGamma))) ≤ ε * normFConst prob f r := by
    have h := hexp_decay.const_mul ((xiStar / 2) ^ 2 / 3 * K₁)
    rw [mul_zero] at h
    exact h.eventually_le_const (by positivity)
  have hlam_S : ∀ᶠ c in atTop, lambdaComb c * S ≤ xiStar / 2 := by
    have h := tendsto_lambdaComb_atTop.mul_const S; rw [zero_mul] at h
    exact h.eventually_le_const (half_pos hξ)
  filter_upwards [hpt, hbump, hsmall_ev, hlam_S, bumpComb_innerCombHyp hf bd hK hA,
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (12 * prob.totalShift), eventually_ge_atTop cF,
    eventually_ge_atTop C''] with c hptc hbm hsm_ev hsm hI hc1 hcS hcF hcC d hd N' hN'
  have hc : 0 < c := lt_of_lt_of_le one_pos hc1
  have hlam := lambdaComb_pos' hc
  have hpt_b : ∀ x : ℝ, 0 ≤ x → x < xiStar → lambdaComb c * S₁ ≤ xiStar - x →
      ‖d.bumpComb bd c N' (x : ℂ)‖ * Real.exp (c * Bessel.besselL x) ≤
        Kb * (xiStar - x) ^ (-gammaFR f r) * Real.exp (c * (majorantReal x + slitL x)) := by
    intro x hx0 hxξ hdx
    obtain ⟨R, hR1, -, hRn, hRe⟩ := hbm d N' hN' x hx0
    have hR2 : R ≤ 2 := by
      have h1 := hRn (by linarith only [hxξ, bd.r_pos])
      have h2 : C' / c ≤ C'' / c := div_le_div_of_nonneg_right (le_max_left _ _) hc.le
      have h3 : C'' / c ≤ 1 := by rw [div_le_one hc]; exact hcC
      linarith only [h1, h2, h3]
    have hnorm : ‖d.bumpComb bd c N' (x : ℂ)‖ = R * ‖d.fullComb c (x : ℂ)‖ := by
      rw [hRe, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hR1])]
    rw [hnorm, hKb]
    have h4 := hptc d hd x hx0 hxξ hdx
    have hkp : 0 ≤ K * (xiStar - x) ^ (-gammaFR f r) * Real.exp (c * (majorantReal x + slitL x)) := by
      have : 0 < xiStar - x := by linarith only [hxξ]
      positivity
    calc R * ‖d.fullComb c (x : ℂ)‖ * Real.exp (c * Bessel.besselL x)
        = R * (‖d.fullComb c (x : ℂ)‖ * Real.exp (c * Bessel.besselL x)) := by ring
      _ ≤ R * (K * (xiStar - x) ^ (-gammaFR f r) * Real.exp (c * (majorantReal x + slitL x))) :=
          mul_le_mul_of_nonneg_left h4 (by linarith only [hR1])
      _ ≤ 2 * (K * (xiStar - x) ^ (-gammaFR f r) * Real.exp (c * (majorantReal x + slitL x))) :=
          mul_le_mul_of_nonneg_right hR2 hkp
      _ = _ := by ring
  -- Part 1: x ≤ ξ_*/2
  have hsmS₁ : lambdaComb c * S₁ ≤ xiStar / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hS] : S₁ ≤ S) hlam.le).trans hsm
  have hsmall_int : (∫ t in Ioc 0 (c * (xiStar / 2) ^ 2 / 3),
      |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t) ≤
      ε * normF prob f r c := by
    have hbd : ∀ t ∈ Ioc 0 (c * (xiStar / 2) ^ 2 / 3),
        ‖|combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t‖ ≤
          K₁ * Real.exp (-(c * lobeGamma)) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1.le
      set x : ℝ := xOf c t with hx
      have hx0 : 0 ≤ x := xOf_nonneg c t
      have hxt : c * x ^ 2 / 3 = t := by rw [hx, sq_xOf hc ht0]; field_simp
      have hxle : x ≤ xiStar / 2 := by
        have hsq : x ^ 2 ≤ (xiStar / 2) ^ 2 := by
          have : c * x ^ 2 ≤ c * (xiStar / 2) ^ 2 := by linarith only [hxt, ht.2]
          exact le_of_mul_le_mul_left this hc
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      have hB := hpt_b x hx0 (by linarith only [hxle, hξ]) (by linarith only [hxle, hsmS₁])
      have hV := cardyV_le_pow_exp prob hc (by linarith only [hcS]) hx0
      have hV0 : 0 ≤ prob.cardyV (c / 12) (c * x ^ 2 / 3) :=
        prob.cardyV_nonneg (by linarith only [hcS]) (by positivity)
      rw [← hxt, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hV0)]
      have hcp := abs_combProfile_le_sech (d.bumpComb bd c N') hc hx0
      have hsech : 1 / Real.cosh (π * x / 2) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; have := Real.one_le_cosh (π * x / 2); nlinarith only [this]
      have hcp' : |combProfile c (d.bumpComb bd c N') (c * x ^ 2 / 3)| ≤
          ‖d.bumpComb bd c N' (x : ℂ)‖ :=
        hcp.trans (by nlinarith only [hsech, norm_nonneg (d.bumpComb bd c N' (x : ℂ))])
      have hmaj := majorant_add_L_le_neg hx0 hxle
      have hpow : (xiStar - x) ^ (-gammaFR f r) ≤ (xiStar / 2) ^ (-gammaFR f r) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hxle]) (by linarith only [hγ])
      have hex : Real.exp (c * (majorantReal x + slitL x)) ≤ Real.exp (-(c * lobeGamma)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hc, hmaj])
      have h2x : (2 * x) ^ (prob.w - 1) ≤ xiStar ^ (prob.w - 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hxle]) _
      have hnb : 0 ≤ ‖d.bumpComb bd c N' (x : ℂ)‖ * Real.exp (c * Bessel.besselL x) := by positivity
      calc |combProfile c (d.bumpComb bd c N') (c * x ^ 2 / 3)| * prob.cardyV (c / 12) (c * x ^ 2 / 3)
          ≤ ‖d.bumpComb bd c N' (x : ℂ)‖ * ((2 * x) ^ (prob.w - 1) * Real.exp (c * Bessel.besselL x)) :=
            mul_le_mul hcp' hV hV0 (norm_nonneg _)
        _ = (2 * x) ^ (prob.w - 1) * (‖d.bumpComb bd c N' (x : ℂ)‖ * Real.exp (c * Bessel.besselL x)) := by ring
        _ ≤ xiStar ^ (prob.w - 1) *
            (Kb * (xiStar - x) ^ (-gammaFR f r) * Real.exp (c * (majorantReal x + slitL x))) :=
            mul_le_mul h2x hB hnb (by positivity)
        _ ≤ xiStar ^ (prob.w - 1) * (Kb * (xiStar / 2) ^ (-gammaFR f r) * Real.exp (-(c * lobeGamma))) := by
            gcongr
        _ = K₁ * Real.exp (-(c * lobeGamma)) := by rw [hK₁]; ring
    have hfin : volume (Ioc (0 : ℝ) (c * (xiStar / 2) ^ 2 / 3)) < ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have hvol : volume.real (Ioc (0 : ℝ) (c * (xiStar / 2) ^ 2 / 3)) = c * (xiStar / 2) ^ 2 / 3 := by
      rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
    have hnorm_le := norm_setIntegral_le_of_norm_le_const hfin hbd
    rw [hvol] at hnorm_le
    have hc_pow : (1 : ℝ) ≤ c ^ (2 * gammaFR f r / 3 - 1 / 6) :=
      Real.one_le_rpow hc1 (by linarith only [hγ])
    rw [normF_eq_const_mul prob f r hc]
    calc ∫ t in Ioc 0 (c * (xiStar / 2) ^ 2 / 3),
            |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t
        ≤ ‖∫ t in Ioc 0 (c * (xiStar / 2) ^ 2 / 3),
            |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t‖ := le_abs_self _
      _ ≤ (K₁ * Real.exp (-(c * lobeGamma))) * (c * (xiStar / 2) ^ 2 / 3) := hnorm_le
      _ = (xiStar / 2) ^ 2 / 3 * K₁ * (c * Real.exp (-(c * lobeGamma))) := by ring
      _ ≤ ε * normFConst prob f r := hsm_ev
      _ ≤ ε * (normFConst prob f r * c ^ (2 * gammaFR f r / 3 - 1 / 6)) := by
          have : 0 ≤ ε * normFConst prob f r := by positivity
          nlinarith only [this, hc_pow]
  -- Part 2: ξ_*/2 ≤ x ≤ ξ_* - λ S
  have hab : xiStar / 2 ≤ xiStar + lambdaComb c * (-S) := by nlinarith only [hsm]
  have hbξ : xiStar + lambdaComb c * (-S) < xiStar := by nlinarith only [hlam, hS1]
  have hnear_int : (∫ t in Icc (c * (xiStar / 2) ^ 2 / 3) (c * (xiStar + lambdaComb c * (-S)) ^ 2 / 3),
      |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t) ≤
      normF prob f r c * (CL * S ^ (1 - gammaFR f r)) := by
    rw [integral_Icc_comp_sq hc (half_pos hξ) hab
      (fun t => |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t)]
    set Kd : ℝ := Kb * CF' * √c * √xiStar with hKd
    have hKd0 : 0 ≤ Kd := by positivity
    have hcont : ContinuousOn (fun x : ℝ => Kd * (xiStar - x) ^ (-gammaFR f r))
        (Icc (xiStar / 2) (xiStar + lambdaComb c * (-S))) := by
      refine continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun x hx => ?_)
      left; linarith only [hx.2, hbξ]
    have hpt2 : ∀ x ∈ Icc (xiStar / 2) (xiStar + lambdaComb c * (-S)),
        (2 * c * x / 3) * (|combProfile c (d.bumpComb bd c N') (c * x ^ 2 / 3)| *
          prob.cardyV (c / 12) (c * x ^ 2 / 3)) ≤ Kd * (xiStar - x) ^ (-gammaFR f r) := by
      intro x hx
      have hx0 : 0 < x := by linarith only [hx.1, hξ]
      have hxξ : x < xiStar := lt_of_le_of_lt hx.2 hbξ
      obtain ⟨hv0, hw⟩ := hFb c hcF x hx.1
      have hB := hpt_b x hx0.le hxξ (by nlinarith only [hx.2, hlam, hS])
      have hcp := abs_combProfile_le_sech (d.bumpComb bd c N') hc hx0.le
      have hsech : 1 / Real.cosh (π * x / 2) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; have := Real.one_le_cosh (π * x / 2); nlinarith only [this]
      have hcp' : |combProfile c (d.bumpComb bd c N') (c * x ^ 2 / 3)| ≤
          ‖d.bumpComb bd c N' (x : ℂ)‖ :=
        hcp.trans (by nlinarith only [hsech, norm_nonneg (d.bumpComb bd c N' (x : ℂ))])
      have hmaj : Real.exp (c * (majorantReal x + slitL x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le (majorant_add_L_le_zero hx0.le hxξ.le))
      have hB' : ‖d.bumpComb bd c N' (x : ℂ)‖ * Real.exp (c * Bessel.besselL x) ≤
          Kb * (xiStar - x) ^ (-gammaFR f r) :=
        hB.trans (by
          have : 0 ≤ Kb * (xiStar - x) ^ (-gammaFR f r) := by
            have : 0 < xiStar - x := by linarith only [hxξ]
            positivity
          nlinarith only [this, hmaj])
      have h1x : (1 + x) ^ (prob.w - 1) ≤ (1 + xiStar) ^ (prob.w - 1) :=
        pow_le_pow_left₀ (by linarith only [hx0]) (by linarith only [hxξ]) _
      have hw' : prob.cardyV (c / 12) (c * x ^ 2 / 3) * Real.exp (-(c * Bessel.besselL x)) *
          (2 / 3 * c * x) ≤ CF' * √c * √xiStar := by
        have hsqx : √x ≤ √xiStar := Real.sqrt_le_sqrt hxξ.le
        calc prob.cardyV (c / 12) (c * x ^ 2 / 3) * Real.exp (-(c * Bessel.besselL x)) * (2 / 3 * c * x)
            ≤ CF * √c * √x * (1 + x) ^ (prob.w - 1) := hw
          _ ≤ CF * √c * √xiStar * (1 + xiStar) ^ (prob.w - 1) := by gcongr
          _ = CF' * √c * √xiStar := by rw [hCF']; ring
      have hEpos := Real.exp_pos (c * Bessel.besselL x)
      have heq : (2 * c * x / 3) * (|combProfile c (d.bumpComb bd c N') (c * x ^ 2 / 3)| *
          prob.cardyV (c / 12) (c * x ^ 2 / 3)) =
          (|combProfile c (d.bumpComb bd c N') (c * x ^ 2 / 3)| * Real.exp (c * Bessel.besselL x)) *
            (prob.cardyV (c / 12) (c * x ^ 2 / 3) * Real.exp (-(c * Bessel.besselL x)) * (2 / 3 * c * x)) := by
        rw [Real.exp_neg]; field_simp
      rw [heq]
      calc (|combProfile c (d.bumpComb bd c N') (c * x ^ 2 / 3)| * Real.exp (c * Bessel.besselL x)) *
              (prob.cardyV (c / 12) (c * x ^ 2 / 3) * Real.exp (-(c * Bessel.besselL x)) * (2 / 3 * c * x))
          ≤ (Kb * (xiStar - x) ^ (-gammaFR f r)) * (CF' * √c * √xiStar) :=
            mul_le_mul ((mul_le_mul_of_nonneg_right hcp' hEpos.le).trans hB') hw'
              (by have := Real.exp_pos (-(c * Bessel.besselL x)); positivity)
              (mul_nonneg hKb0 (Real.rpow_nonneg (by linarith only [hxξ]) _))
        _ = Kd * (xiStar - x) ^ (-gammaFR f r) := by rw [hKd]; ring
    calc ∫ x in Icc (xiStar / 2) (xiStar + lambdaComb c * (-S)), (2 * c * x / 3) *
            (|combProfile c (d.bumpComb bd c N') (c * x ^ 2 / 3)| * prob.cardyV (c / 12) (c * x ^ 2 / 3))
        ≤ ∫ x in Icc (xiStar / 2) (xiStar + lambdaComb c * (-S)), Kd * (xiStar - x) ^ (-gammaFR f r) := by
          refine integral_mono_of_nonneg ?_ hcont.integrableOn_Icc ?_
          · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun x hx => ?_)
            have hx0 : 0 < x := by linarith only [hx.1, hξ]
            have hv0 : 0 ≤ prob.cardyV (c / 12) (c * x ^ 2 / 3) :=
              prob.cardyV_nonneg (by linarith only [hcS]) (by positivity)
            positivity
          · exact (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hpt2)
      _ = Kd * ∫ x in Icc (xiStar / 2) (xiStar + lambdaComb c * (-S)), (xiStar - x) ^ (-gammaFR f r) :=
          integral_const_mul _ _
      _ ≤ Kd * ((xiStar - (xiStar + lambdaComb c * (-S))) ^ (1 - gammaFR f r) / (gammaFR f r - 1)) :=
          mul_le_mul_of_nonneg_left (integral_Icc_rpow_neg_le_left (by linarith only [hγ]) hbξ hab) hKd0
      _ = normF prob f r c * (CL * S ^ (1 - gammaFR f r)) := by
          have e1 : xiStar - (xiStar + lambdaComb c * (-S)) = lambdaComb c * S := by ring
          have e2 : (lambdaComb c * S) ^ (1 - gammaFR f r) =
              lambdaComb c ^ (1 - gammaFR f r) * S ^ (1 - gammaFR f r) :=
            Real.mul_rpow hlam.le hS1.le
          have e3 : lambdaComb c ^ (1 - gammaFR f r) =
              kTip ^ ((2 * gammaFR f r - 2) / 3) * c ^ ((2 * gammaFR f r - 2) / 3) := by
            unfold lambdaComb
            rw [← Real.rpow_mul (mul_pos kTip_pos hc).le,
              show -(2 / 3 : ℝ) * (1 - gammaFR f r) = (2 * gammaFR f r - 2) / 3 by ring,
              Real.mul_rpow kTip_pos.le hc.le]
          have e4 : √c * c ^ ((2 * gammaFR f r - 2) / 3) = c ^ (2 * gammaFR f r / 3 - 1 / 6) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc]; congr 1; ring
          rw [e1, e2, e3, normF_eq_const_mul prob f r hc, hKd, hCL]
          calc Kb * CF' * √c * √xiStar *
                  (kTip ^ ((2 * gammaFR f r - 2) / 3) * c ^ ((2 * gammaFR f r - 2) / 3) *
                    S ^ (1 - gammaFR f r) / (gammaFR f r - 1))
              = Kb * CF' * √xiStar * kTip ^ ((2 * gammaFR f r - 2) / 3) / (gammaFR f r - 1) *
                  (√c * c ^ ((2 * gammaFR f r - 2) / 3)) * S ^ (1 - gammaFR f r) := by ring
            _ = Kb * CF' * √xiStar * kTip ^ ((2 * gammaFR f r - 2) / 3) / (gammaFR f r - 1) *
                  c ^ (2 * gammaFR f r / 3 - 1 / 6) * S ^ (1 - gammaFR f r) := by rw [e4]
            _ = normFConst prob f r * c ^ (2 * gammaFR f r / 3 - 1 / 6) *
                  (Kb * CF' * √xiStar * kTip ^ ((2 * gammaFR f r - 2) / 3) /
                    ((gammaFR f r - 1) * normFConst prob f r) * S ^ (1 - gammaFR f r)) := by
                have hFc' := hFc.ne'; field_simp
  -- Combine parts 1 and 2
  have hc' := hI d hd N' hN'
  have ht1 : c * (xiStar / 2) ^ 2 / 3 ≤ c * (xiStar + lambdaComb c * (-S)) ^ 2 / 3 := by
    have : (xiStar / 2) ^ 2 ≤ (xiStar + lambdaComb c * (-S)) ^ 2 := pow_le_pow_left₀ (by positivity) hab 2
    nlinarith only [hc, this]
  have hcont : ContinuousOn (fun t => |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t) (Ici 0) :=
    (hc'.continuousOn_combProfile hc).abs.mul (Crossing.continuous_cardyV prob (c / 12)).continuousOn
  have hint : IntegrableOn (fun t => |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t)
      (Ioc 0 (c * (xiStar + lambdaComb c * (-S)) ^ 2 / 3)) :=
    (ContinuousOn.integrableOn_Icc (hcont.mono fun t ht => ht.1)).mono_set Ioc_subset_Icc_self
  have hsplit : (∫ t in Ioc 0 (c * (xiStar + lambdaComb c * (-S)) ^ 2 / 3),
      |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t) =
      (∫ t in Ioc 0 (c * (xiStar / 2) ^ 2 / 3),
        |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t) +
      ∫ t in Ioc (c * (xiStar / 2) ^ 2 / 3) (c * (xiStar + lambdaComb c * (-S)) ^ 2 / 3),
        |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t := by
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set (Ioc_subset_Ioc_right ht1)) (hint.mono_set (Ioc_subset_Ioc_left (by positivity))),
      Ioc_union_Ioc_eq_Ioc (by positivity) ht1]
  have hnear' : (∫ t in Ioc (c * (xiStar / 2) ^ 2 / 3) (c * (xiStar + lambdaComb c * (-S)) ^ 2 / 3),
      |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t) ≤
      ∫ t in Icc (c * (xiStar / 2) ^ 2 / 3) (c * (xiStar + lambdaComb c * (-S)) ^ 2 / 3),
        |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t := by
    refine setIntegral_mono_set ?_ ?_ Ioc_subset_Icc_self.eventuallySubset
    · exact ContinuousOn.integrableOn_Icc (hcont.mono fun t ht =>
        le_trans (by positivity : (0 : ℝ) ≤ c * (xiStar / 2) ^ 2 / 3) ht.1)
    · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => ?_)
      have h0 : (0 : ℝ) ≤ c * (xiStar / 2) ^ 2 / 3 := by positivity
      exact mul_nonneg (abs_nonneg _) (prob.cardyV_nonneg (by linarith only [hcS]) (h0.trans ht.1))
  rw [hsplit]
  calc _ ≤ ε * normF prob f r c + normF prob f r c * (CL * S ^ (1 - gammaFR f r)) :=
        add_le_add hsmall_int (hnear'.trans hnear_int)
    _ = _ := by ring

/-! ### 4. Intermediate band and far band for general `(f, r)` at every fixed weight -/

/-- **Intermediate band estimate (`ut:T`, band part)** for the unbumped comb `P_r · B_D^{(f)}` at every weight:
`∫_{χ_{N₁+1} ≤ x ≤ ξ_* + r₀} |h_r| V dt ≤ F_{f,r} C_T N₁^{(2/3)(1-γ)}`. -/
theorem band_bound_unbumped_FR (prob : FixedWeightProblem) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {f r n : ℕ} (hfr : r + 2 ≤ 2 * f) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ N₂ : ℕ, ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ N₁ : ℕ, N₂ ≤ N₁ → ∀ᶠ c in atTop, ∀ d ∈ 𝒦,
      (∫ t in Icc (c * chiQuantile c ((N₁ + 1 : ℕ) : ℝ) ^ 2 / 3) (c * (xiStar + r₀) ^ 2 / 3),
          |combProfile c (d.fullComb c) t| * prob.cardyV (c / 12) t) ≤
        normF prob f r c * C_T * (N₁ : ℝ) ^ ((2 / 3 : ℝ) * (1 - gammaFR f r)) := by
  have hf := one_le_f_of_cond hfr
  have hγ := three_halves_le_gammaFR hfr
  obtain ⟨CA, cA, hCA, hWb⟩ := cardyWindowBound_prob prob (qProb_pos prob) hr₀
  obtain ⟨CR, hCR, hRb⟩ := refComb_band_bound (f := f) hf (r₀ := r₀) (η₀ := 1 / 4) (by norm_num) le_rfl
  obtain ⟨M, E, _, _, hb⟩ := hK.exists_comb_bounds hA
  obtain ⟨S₁, hS₁0, hS₁⟩ := hK.exists_sigmaP_bound
  obtain ⟨Kd, hKd0, hDev⟩ := designComb_norm_le_exp_ref f (f + n) hf (Nat.le_add_right f n) M E
    (η₀ := 1 / 4) (by norm_num) le_rfl
  set s₀ : ℝ := max (phiQuantile (((f + n : ℕ) : ℝ) + 2)) M with hs₀_def
  set s : ℝ := max s₀ S₁ with hs_def
  have hs₀ : 0 < s₀ := lt_of_lt_of_le (phiQuantile_succ_succ_pos (f + n)) (le_max_left _ _)
  have hs : 0 < s := lt_of_lt_of_le hs₀ (le_max_left _ _)
  have hs₀s : s₀ ≤ s := le_max_left _ _
  have hS₁s : S₁ ≤ s := le_max_right _ _
  have hκ : 0 < (1 + c1K0) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos (by linarith only [c1K0_pos]) _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N₂, hN₂⟩ := exists_N₂ (max (4 * s) (Kd / Real.log 2) / (1 + c1K0) ^ (-(2 / 3 : ℝ)))
  have hπ := Real.pi_pos
  set D : ℝ := 4 * √2 * Real.cosh (π * r₀ / 2) with hD_def
  have hD : 0 < D := by rw [hD_def]; have := Real.cosh_pos (π * r₀ / 2); positivity
  set CR' : ℝ := CR * (2 * D / π) ^ r with hCR'
  have hCR'0 : 0 ≤ CR' := by rw [hCR']; positivity
  set C_T : ℝ := 2 * CR' * CA * (D / (2 * √2)) ^ (gammaFR f r) *
      ((1 + c1K0) ^ (-(2 / 3 : ℝ))) ^ (1 - gammaFR f r) / (gammaFR f r - 1) with hCT_def
  have hCT0 : 0 ≤ C_T := by
    rw [hCT_def]
    have : 0 < gammaFR f r - 1 := by linarith only [hγ]
    positivity
  refine ⟨max N₂ (max (4 * f) 8), C_T, hCT0, fun N₁ hN₁ => ?_⟩
  have hΘ := hN₂ N₁ ((le_max_left _ _).trans hN₁)
  have hN1b := (le_max_right N₂ (max (4 * f) 8)).trans hN₁
  have hN1 : 1 ≤ N₁ := by omega
  have hN1pos : (0 : ℝ) < N₁ := by exact_mod_cast hN1
  have hN14s : (1 / 4 : ℝ) < ((N₁ + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((N₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₁ + 1)
    linarith only [this]
  have hΦ : max (4 * s) (Kd / Real.log 2) ≤
      (1 + c1K0) ^ (-(2 / 3 : ℝ)) * phiQuantile ((N₁ + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hκ] at hΘ; linarith only [hΘ]
  filter_upwards [hRb N₁ (by omega), hDev, eventually_ge_atTop cA,
    eventually_siteRadius_le_one (((N₁ + 1 : ℕ) : ℝ)), eventually_gt_atTop (0 : ℝ)]
    with c hRb' hDev' hcA hr1 hc d hd
  have hlam := lambdaComb_pos' hc
  have hgeo := band_geometry hc hKd0 hs hN1 (hr1 hN14s.le) hΦ
  have hξa : xiStar < chiQuantile c ((N₁ + 1 : ℕ) : ℝ) := xiStar_lt_chiQuantile hc hN14s
  have hW0 : 0 < FVc (qProb prob) c := FVc_pos (qProb_pos prob) hc
  have hFb := comb_family_bounds hlam (hb d hd)
  rw [normF_eq_FVc prob f r hc]
  by_cases hab : chiQuantile c ((N₁ + 1 : ℕ) : ℝ) ≤ xiStar + r₀
  · have hKc0 : 0 ≤ 2 * CR' * CA * (D / π) ^ (gammaFR f r) * FVc (qProb prob) c / lambdaComb c := by
      positivity
    have hfin : ∀ x ∈ Icc (chiQuantile c ((N₁ + 1 : ℕ) : ℝ)) (xiStar + r₀), 0 < x ∧
        0 ≤ prob.cardyV (c / 12) (c * x ^ 2 / 3) ∧
        (2 * c * x / 3) * (|combProfile c (d.fullComb c) (c * x ^ 2 / 3)| *
            prob.cardyV (c / 12) (c * x ^ 2 / 3)) ≤
          2 * CR' * CA * (D / π) ^ (gammaFR f r) * FVc (qProb prob) c / lambdaComb c *
            (x - xiStar) ^ (-gammaFR f r) := by
      intro x hx
      have hxpos : 0 < x := lt_trans xiStar_pos (lt_of_lt_of_le hξa hx.1)
      have hxξ0 : 0 < x - xiStar := by linarith only [hξa, hx.1]
      obtain ⟨hv0, hw⟩ := hWb c hcA x (by linarith only [xiStar_pos, hξa, hx.1]) hx.2
      obtain ⟨h4s, hlog⟩ := hgeo.2 x hx.1
      have h4s₀ : xiStar + 4 * max (phiQuantile (((f + n : ℕ) : ℝ) + 2)) M * lambdaComb c ≤ x := by
        rw [← hs₀_def]
        have := mul_le_mul_of_nonneg_right hs₀s hlam.le
        nlinarith only [this, h4s]
      have hBn1 := norm_le_two_of_exp (norm_nonneg _)
        (hDev' d.sigmaSeq (fun k => lambdaComb c * d.epsHatSite k) hFb.1 hFb.2 x h4s₀) hlog
      have hRx := hRb' x hx.1 hx.2
      have hTb := abs_tFacProd_le_band hlam (fun j => (hS₁ d hd j).trans hS₁s) h4s
      have hBn : ‖d.fullComb c (x : ℂ)‖ ≤
          2 * (2 ^ r * (x - xiStar) ^ r * ‖refComb c f (1 / 4) (x : ℂ)‖) := by
        rw [norm_fullComb_ofReal]
        calc |tFacProd c d.p x| * ‖d.comb c (x : ℂ)‖
            ≤ (2 ^ r * (x - xiStar) ^ r) * (2 * ‖refComb c f (1 / 4) (x : ℂ)‖) :=
              mul_le_mul hTb hBn1 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hR' : (2 ^ r * (x - xiStar) ^ r * ‖refComb c f (1 / 4) (x : ℂ)‖) *
          Real.exp (c * Bessel.besselL x) ≤ CR' * (D / (π * (x - xiStar))) ^ (gammaFR f r) := by
        have hbase : 0 < D / (π * (x - xiStar)) := by positivity
        have h2n : 2 * ((f : ℝ) - 1 / 4) = gammaFR f r + (r : ℝ) := by unfold gammaFR; ring
        have hsplit : (D / (π * (x - xiStar))) ^ (2 * ((f : ℝ) - 1 / 4)) =
            (D / (π * (x - xiStar))) ^ (gammaFR f r) * (D / (π * (x - xiStar))) ^ r := by
          rw [h2n, Real.rpow_add hbase, Real.rpow_natCast]
        have hcancel : 2 ^ r * (x - xiStar) ^ r * (D / (π * (x - xiStar))) ^ r = (2 * D / π) ^ r := by
          rw [← mul_pow, ← mul_pow]; congr 1; field_simp
        calc (2 ^ r * (x - xiStar) ^ r * ‖refComb c f (1 / 4) (x : ℂ)‖) * Real.exp (c * Bessel.besselL x)
            = (2 ^ r * (x - xiStar) ^ r) * (‖refComb c f (1 / 4) (x : ℂ)‖ * Real.exp (c * Bessel.besselL x)) := by ring
          _ ≤ (2 ^ r * (x - xiStar) ^ r) * (CR * (D / (π * (x - xiStar))) ^ (2 * ((f : ℝ) - 1 / 4))) :=
              mul_le_mul_of_nonneg_left hRx (by positivity)
          _ = CR * (2 ^ r * (x - xiStar) ^ r * (D / (π * (x - xiStar))) ^ r) *
                (D / (π * (x - xiStar))) ^ (gammaFR f r) := by rw [hsplit]; ring
          _ = CR' * (D / (π * (x - xiStar))) ^ (gammaFR f r) := by rw [hcancel, hCR']
      exact ⟨hxpos, hv0, band_pointwise hc hxpos hxξ0 rfl hv0 hw hBn hR' hD.le⟩
    refine (band_integral_le (V := fun c t => prob.cardyV (c / 12) t) hc hξa hab
      (by linarith only [hγ]) hKc0 hfin).trans ?_
    have halg := band_final_algebra (p := gammaFR f r) (lam := lambdaComb c)
      (κ := (1 + c1K0) ^ (-(2 / 3 : ℝ))) (W := FVc (qProb prob) c) (CR := CR') (CA := CA) (D := D)
      (N1 := (N₁ : ℝ)) (u0 := chiQuantile c ((N₁ + 1 : ℕ) : ℝ) - xiStar) (by linarith only [hγ])
      hlam hκ hN1pos hW0.le hCR'0 hCA.le hD hgeo.1
    refine halg.trans (le_of_eq ?_)
    rw [hCT_def]
  · have hx1 : (c * (xiStar + r₀) ^ 2 / 3) < c * chiQuantile c ((N₁ + 1 : ℕ) : ℝ) ^ 2 / 3 := by
      have h1 : xiStar + r₀ < chiQuantile c ((N₁ + 1 : ℕ) : ℝ) := not_le.mp hab
      have h0' : 0 < xiStar + r₀ := by linarith only [xiStar_pos, hr₀]
      have : (xiStar + r₀) ^ 2 < chiQuantile c ((N₁ + 1 : ℕ) : ℝ) ^ 2 := by nlinarith only [h0', h1]
      nlinarith only [hc, this]
    rw [Set.Icc_eq_empty (not_le.mpr hx1), Measure.restrict_empty, integral_zero_measure]
    have : 0 < (2 * √2 / (π * lambdaComb c)) ^ (gammaFR f r) := by positivity
    positivity

/-- **Intermediate band estimate (`ut:T`, band part)** for the bumped comb `P_r · B_D^{(f),(p)}`. -/
theorem band_bound_FR (prob : FixedWeightProblem) (bd : BumpData) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {f r n : ℕ} (hfr : r + 2 ≤ 2 * f) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ N₂ : ℕ, ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ N₁ : ℕ, N₂ ≤ N₁ → ∀ᶠ c in atTop, ∀ d ∈ 𝒦,
      ∀ N' : ℕ, f + n ≤ N' →
      (∫ t in Icc (c * chiQuantile c ((N₁ + 1 : ℕ) : ℝ) ^ 2 / 3) (c * (xiStar + r₀) ^ 2 / 3),
          |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t) ≤
        normF prob f r c * C_T * (N₁ : ℝ) ^ ((2 / 3 : ℝ) * (1 - gammaFR f r)) := by
  have hf := one_le_f_of_cond hfr
  obtain ⟨N₂, C_T, hCT, h⟩ := band_bound_unbumped_FR prob hr₀ hfr hK hA
  obtain ⟨Cp, _, hrat⟩ := combProfile_bump_ratio_FR (f := f) (r := r) (n := n) hf bd
  set Cp' : ℝ := max Cp 0 with hCp'
  have hCp'0 : 0 ≤ Cp' := le_max_right _ _
  refine ⟨N₂, Cp' * C_T, by positivity, fun N₁ hN₁ => ?_⟩
  filter_upwards [h N₁ hN₁, hrat, bumpComb_innerCombHyp hf bd hK hA, fullComb_innerCombHyp hf hK hA,
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (12 * prob.totalShift)]
    with c hb hr hIb hI0 hc hcS d hd N' hN'
  have hχ : 0 ≤ c * chiQuantile c ((N₁ + 1 : ℕ) : ℝ) ^ 2 / 3 := by positivity
  have hcb : ContinuousOn (fun t => |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t) (Ici 0) :=
    ((hIb d hd N' hN').continuousOn_combProfile hc).abs.mul
      (Crossing.continuous_cardyV prob (c / 12)).continuousOn
  have hc0' : ContinuousOn (fun t => |combProfile c (d.fullComb c) t| * prob.cardyV (c / 12) t) (Ici 0) :=
    ((hI0 d hd).continuousOn_combProfile hc).abs.mul
      (Crossing.continuous_cardyV prob (c / 12)).continuousOn
  have hfi : IntegrableOn (fun t => |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t)
      (Icc (c * chiQuantile c ((N₁ + 1 : ℕ) : ℝ) ^ 2 / 3) (c * (xiStar + r₀) ^ 2 / 3)) :=
    ContinuousOn.integrableOn_Icc (hcb.mono fun t ht => hχ.trans ht.1)
  have hg0 : IntegrableOn (fun t => |combProfile c (d.fullComb c) t| * prob.cardyV (c / 12) t)
      (Icc (c * chiQuantile c ((N₁ + 1 : ℕ) : ℝ) ^ 2 / 3) (c * (xiStar + r₀) ^ 2 / 3)) :=
    ContinuousOn.integrableOn_Icc (hc0'.mono fun t ht => hχ.trans ht.1)
  calc ∫ t in Icc (c * chiQuantile c ((N₁ + 1 : ℕ) : ℝ) ^ 2 / 3) (c * (xiStar + r₀) ^ 2 / 3),
          |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t
      ≤ ∫ t in Icc (c * chiQuantile c ((N₁ + 1 : ℕ) : ℝ) ^ 2 / 3) (c * (xiStar + r₀) ^ 2 / 3),
          Cp' * (|combProfile c (d.fullComb c) t| * prob.cardyV (c / 12) t) := by
        refine setIntegral_mono_on hfi (hg0.const_mul Cp') measurableSet_Icc fun t ht => ?_
        obtain ⟨R, hR1, hRC, -, hRe⟩ := hr d N' hN' t
        have hV0 : 0 ≤ prob.cardyV (c / 12) t := prob.cardyV_nonneg (by linarith only [hcS]) (hχ.trans ht.1)
        rw [hRe, abs_mul, abs_of_nonneg (by linarith only [hR1])]
        have hR' : R ≤ Cp' := hRC.trans (le_max_left _ _)
        calc R * |combProfile c (d.fullComb c) t| * prob.cardyV (c / 12) t
            = R * (|combProfile c (d.fullComb c) t| * prob.cardyV (c / 12) t) := by ring
          _ ≤ Cp' * (|combProfile c (d.fullComb c) t| * prob.cardyV (c / 12) t) :=
              mul_le_mul_of_nonneg_right hR' (mul_nonneg (abs_nonneg _) hV0)
    _ = Cp' * ∫ t in Icc (c * chiQuantile c ((N₁ + 1 : ℕ) : ℝ) ^ 2 / 3) (c * (xiStar + r₀) ^ 2 / 3),
          |combProfile c (d.fullComb c) t| * prob.cardyV (c / 12) t := integral_const_mul _ _
    _ ≤ Cp' * (normF prob f r c * C_T * (N₁ : ℝ) ^ ((2 / 3 : ℝ) * (1 - gammaFR f r))) :=
        mul_le_mul_of_nonneg_left (hb d hd) hCp'0
    _ = normF prob f r c * (Cp' * C_T) * (N₁ : ℝ) ^ ((2 / 3 : ℝ) * (1 - gammaFR f r)) := by ring

/-- **Far band estimate (`ut:T`, far band)** for the bumped comb `P_r · B_D^{(f),(p)}` at every fixed weight:
`∫_{x ≥ ξ_* + r₀} |h_r^{(p)}| V dt ≤ C_far √c`. -/
theorem far_bound_FR (prob : FixedWeightProblem) (bd : BumpData) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {f r n : ℕ} (hf : 1 ≤ f) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ C_far : ℝ, 0 ≤ C_far ∧ ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' →
      (∫ t in Ici (c * (xiStar + r₀) ^ 2 / 3), |combProfile c (d.bumpComb bd c N') t| *
          prob.cardyV (c / 12) t) ≤ C_far * √c := by
  have hξ := xiStar_pos
  have hx0 : 0 < xiStar + r₀ := by linarith only [hξ, hr₀]
  obtain ⟨CF, cF, hCF, hFb⟩ := cardyFarBoundP_prob prob (x₀ := xiStar + r₀) hx0
  obtain ⟨Cr, hCr, hrfar⟩ := refComb_far_bound (f := f) hf (η₀ := 1 / 4) (r₀ := r₀) (by norm_num) le_rfl hr₀
  obtain ⟨M, E, _, _, hb⟩ := hK.exists_comb_bounds hA
  obtain ⟨Kd, _, hDev⟩ := designComb_norm_le_exp_ref f (f + n) hf (Nat.le_add_right f n) M E
    (η₀ := 1 / 4) (by norm_num) le_rfl
  obtain ⟨Cp, _, hbc⟩ := bumpComb_ofReal_FR (f := f) (r := r) (n := n) hf bd
  set Cp' : ℝ := max Cp 0 with hCp'
  have hCp'0 : 0 ≤ Cp' := le_max_right _ _
  set s : ℝ := max (phiQuantile (((f + n : ℕ) : ℝ) + 2)) M with hs_def
  have hs : 0 < s := lt_of_lt_of_le (phiQuantile_succ_succ_pos (f + n)) (le_max_left _ _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlam_ev : ∀ᶠ c in atTop, lambdaComb c ≤ r₀ / (4 * s) ∧ Kd * lambdaComb c ≤ r₀ * Real.log 2 := by
    have e1 := tendsto_lambdaComb_atTop.eventually
      (eventually_le_nhds (show (0 : ℝ) < r₀ / (4 * s) by positivity))
    have h2 := tendsto_lambdaComb_atTop.const_mul Kd
    rw [mul_zero] at h2
    exact e1.and (h2.eventually (eventually_le_nhds (show (0 : ℝ) < r₀ * Real.log 2 by positivity)))
  refine ⟨4 * (Cp' * (2 * Cr)) * CF * farConstP (prob.w - 1), ?_, ?_⟩
  · have := farConstP_nonneg (prob.w - 1); positivity
  filter_upwards [hDev, hrfar, hbc, hlam_ev, eventually_ge_atTop cF, eventually_gt_atTop (0 : ℝ)]
    with c hDev' hrfar' hbc' hlam hcF hc d hd N' hN'
  have hlampos := lambdaComb_pos' hc
  have hFb' := comb_family_bounds hlampos (hb d hd)
  have hfin : ∀ x ∈ Ici (xiStar + r₀), 0 < x ∧
      0 ≤ |combProfile c (d.bumpComb bd c N') (c * x ^ 2 / 3)| * prob.cardyV (c / 12) (c * x ^ 2 / 3) ∧
      (2 * c * x / 3) * (|combProfile c (d.bumpComb bd c N') (c * x ^ 2 / 3)| *
          prob.cardyV (c / 12) (c * x ^ 2 / 3)) ≤
        4 * (Cp' * (2 * Cr)) * CF * √c * (x ^ (1 / 2 : ℝ) * (1 + x) ^ (prob.w - 1) * Real.exp (-π * x)) := by
    intro x hx
    have hx' : xiStar + r₀ ≤ x := hx
    have hxpos : 0 < x := lt_of_lt_of_le hx0 hx'
    have hxξ : r₀ ≤ x - xiStar := by linarith only [hx']
    have hxξ0 : 0 < x - xiStar := lt_of_lt_of_le hr₀ hxξ
    obtain ⟨hv0, hw⟩ := hFb c hcF x hx'
    refine ⟨hxpos, mul_nonneg (abs_nonneg _) hv0, ?_⟩
    have h4s : xiStar + 4 * max (phiQuantile (((f + n : ℕ) : ℝ) + 2)) M * lambdaComb c ≤ x := by
      rw [← hs_def]
      have : 4 * s * lambdaComb c ≤ r₀ := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * s)).mp hlam.1
        linarith only [this]
      linarith only [this, hx']
    have hlog : Kd * (lambdaComb c / (x - xiStar)) ≤ Real.log 2 := by
      calc Kd * (lambdaComb c / (x - xiStar)) = (Kd * lambdaComb c) / (x - xiStar) := by ring
        _ ≤ (r₀ * Real.log 2) / (x - xiStar) := div_le_div_of_nonneg_right hlam.2 hxξ0.le
        _ ≤ (r₀ * Real.log 2) / r₀ := div_le_div_of_nonneg_left (by positivity) hr₀ hxξ
        _ = Real.log 2 := by field_simp
    have hBn1 : ‖d.comb c (x : ℂ)‖ ≤ 2 * ‖refComb c f (1 / 4) (x : ℂ)‖ := norm_le_two_of_exp (norm_nonneg _)
      (hDev' d.sigmaSeq (fun k => lambdaComb c * d.epsHatSite k) hFb'.1 hFb'.2 x h4s) hlog
    have hnorm0 : ‖d.fullComb c (x : ℂ)‖ * Real.exp (c * Bessel.besselL x) ≤ 2 * Cr := by
      rw [norm_fullComb_ofReal]
      have hT1 := abs_tFacProd_le_one c d.p x
      have hre := hrfar' x hx'
      calc |tFacProd c d.p x| * ‖d.comb c (x : ℂ)‖ * Real.exp (c * Bessel.besselL x)
          ≤ 1 * (2 * ‖refComb c f (1 / 4) (x : ℂ)‖) * Real.exp (c * Bessel.besselL x) := by gcongr
        _ = 2 * (‖refComb c f (1 / 4) (x : ℂ)‖ * Real.exp (c * Bessel.besselL x)) := by ring
        _ ≤ 2 * Cr := by linarith only [hre]
    obtain ⟨R, hR1, hRC, -, hRe⟩ := hbc' d N' hN' x hxpos.le
    have hB : ‖d.bumpComb bd c N' (x : ℂ)‖ * Real.exp (c * Bessel.besselL x) ≤ Cp' * (2 * Cr) := by
      rw [hRe, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hR1])]
      have hRp : R ≤ Cp' := hRC.trans (le_max_left _ _)
      calc R * ‖d.fullComb c (x : ℂ)‖ * Real.exp (c * Bessel.besselL x)
          = R * (‖d.fullComb c (x : ℂ)‖ * Real.exp (c * Bessel.besselL x)) := by ring
        _ ≤ Cp' * (2 * Cr) := mul_le_mul hRp hnorm0 (by positivity) hCp'0
    exact integrand_far_leP (prob.w - 1) (B := d.bumpComb bd c N') hc hxpos hv0 hB hw
  have := far_integral_leP (prob.w - 1) (c' := c) (x1 := xiStar + r₀)
    (g := fun t => |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t) hc hx0
    (by positivity : (0 : ℝ) ≤ 4 * (Cp' * (2 * Cr)) * CF * √c) hfin
  refine this.trans (le_of_eq ?_)
  ring

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.lobe_bound_FR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lobe_bound_FR

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.band_bound_FR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_bound_FR

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.far_bound_FR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms far_bound_FR

end FormalResearch.ModularBootstrap.Upper.FiniteReal
