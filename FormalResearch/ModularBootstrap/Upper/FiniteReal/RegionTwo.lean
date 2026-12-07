module

public import FormalResearch.ModularBootstrap.Upper.FiniteReal.FactorProd
public import FormalResearch.ModularBootstrap.TwoLevel.TwoZeroBumpRegionTwo

/-!
# Lemma II-F (`ut:IIF`) and Region II of Proposition III (`ut:III`) for general `(f, r)`

Source: `CFT/modular_bootstrap/paper/upper_transfer.tex`, Lemma II-F (`ut:IIF`, lines 290--314) and
Proposition III (`ut:III`, Region II, lines 346--352).

Fix `f ≥ 1` and `r ≥ 0` with `n_eff = f - 1/4 - r/2 ≥ 3/4` (i.e. `r + 2 ≤ 2 f`).  Let `B_D^{(f)}` range over a
compact family of finite modifications (`|σ_k| ≤ M`, `0 ≤ ε_k ≤ E λ`, `f ≤ N`) and let `p : Fin r → ℝ` range over a
compact Airy window (`|p_j| ≤ P_M`).  With `P_r(b) = ∏_{j=1}^r T_{χ(p_j)}(b)`, `h = sech²(πb/2) P_r B_D^{(f)}`, and
`Lev_r(x) = P_r(x) Lev^{(f)}(x) > 0` on `x ≥ ξ_I = ξ_* + c'^{-2/5}`:

* `vRhoInfty_add_mul_half`: `vρ_∞(x; n + r/2) = vρ_∞(x; n) T_{ξ_*}(x)^r`;
* `proposition_II_floor_eps`: for every `ε > 0`, eventually `(1 - ε) μ₄(1/4) ≤ h₀^D(x) / Lev^{(f)}(x)` uniformly on
  compact families and `x ≥ ξ_I`;
* `lemma_IIF` (**Lemma II-F**, `ut:IIF`): all three conclusions simultaneously —
  1. `∀ ε > 0`, eventually `0 < Lev_r(x)` and `(1 - ε) μ₄(1/4) ≤ h(x) / Lev_r(x)`;
  2. `∀ ε > 0`, eventually `‖ĥ(c' x²/3)‖ / Lev_r(x) ≤ (1 + ε) vρ_∞(x; n_eff)`;
  3. eventually `13/100 ≤ 2 g(c' x²/3) / Lev_r(x)` (`2 g = h - ĥ`);
* `bumped_regionII_FR`, `bumped_regionII_FR_pos`: Region II of **Proposition III** (`ut:III`) for the bumped
  general `(f, r)` comb at every fixed weight `w = p + 1` (`1/20 · Lev_r ≤ 2 g_w`).

All results are proved unconditionally.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.Upper.FiniteReal

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Positivity
open FormalResearch.ModularBootstrap.Upper.Holes FormalResearch.ModularBootstrap.Upper.Hankel
open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.Upper.Bump
open FormalResearch.ModularBootstrap.TwoLevel

/-! ### 1. Exponent shift for `vρ_∞` and `Lev_r` -/

/-- Level `Lev_r(x) = P_r(x) Lev^{(f)}(x)` of Lemma II-F (`ut:IIF`). -/
noncomputable def levR {r : ℕ} (c' : ℝ) (f : ℕ) (p : Fin r → ℝ) (x : ℝ) : ℝ :=
  tFacProd c' p x * levComb c' f x

/-- Exponent shift by `r / 2`: `vρ_∞(x; n + r/2) = vρ_∞(x; n) T_{ξ_*}(x)^r`. -/
lemma vRhoInfty_add_mul_half {x : ℝ} (hx : xiStar < x) (n : ℝ) (r : ℕ) :
    vRhoInfty x (n + (r : ℝ) / 2) = vRhoInfty x n * tFac xiStar x ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e : n + ((r + 1 : ℕ) : ℝ) / 2 = (n + (r : ℝ) / 2) + 1 / 2 := by push_cast; ring
    rw [e, vRhoInfty_add_half hx, ih, pow_succ]
    ring

lemma n1Comb_eq_nEff_add (f r : ℕ) : n1Comb f = nEff f r + (r : ℝ) / 2 := by
  unfold n1Comb nEff; ring

/-! ### 2. Arbitrary-accuracy floor `h₀^D / Lev^{(f)} ≥ (1 - ε) μ₄(1/4)` -/

/-- For every `δ ∈ (0, 1)`, `(1 - δ)³ ≥ 1 - 3 δ` and `e^{-2 δ} ≥ 1 - 2 δ`. -/
lemma floor_eps_arith {μ δ c₁ eL l : ℝ} (hμ : 0 < μ) (_hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8)
    (hc₁ : c₁ ≤ δ) (heL : eL ≤ δ) (hl : |l| ≤ δ) :
    (1 - 4 * δ) * μ ≤ μ * (1 - c₁) * Real.exp (-2 * eL) * Real.exp (-l) := by
  have ha1 : 1 - δ ≤ 1 - c₁ := by linarith only [hc₁]
  have ha2 : 1 - 2 * δ ≤ Real.exp (-2 * eL) := by
    have := Real.add_one_le_exp (-2 * eL)
    linarith only [this, heL]
  have ha3 : 1 - δ ≤ Real.exp (-l) := by
    have := Real.add_one_le_exp (-l)
    have h1 := (abs_le.mp hl).2
    linarith only [this, h1]
  have h1 : (1 - δ) * (1 - 2 * δ) * (1 - δ) ≤ (1 - c₁) * Real.exp (-2 * eL) * Real.exp (-l) := by
    have p1 : 0 ≤ 1 - δ := by linarith only [hδ1]
    have p2 : 0 ≤ 1 - 2 * δ := by linarith only [hδ1]
    have m1 : (1 - δ) * (1 - 2 * δ) ≤ (1 - c₁) * Real.exp (-2 * eL) :=
      mul_le_mul ha1 ha2 p2 (p1.trans ha1)
    exact mul_le_mul m1 ha3 p1 (mul_nonneg (p1.trans ha1) (p2.trans ha2))
  have hpoly : 1 - 4 * δ ≤ (1 - δ) * (1 - 2 * δ) * (1 - δ) := by
    have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
    nlinarith only [hδ1, hsq]
  calc (1 - 4 * δ) * μ
      = μ * (1 - 4 * δ) := by ring
    _ ≤ μ * ((1 - δ) * (1 - 2 * δ) * (1 - δ)) := mul_le_mul_of_nonneg_left hpoly hμ.le
    _ ≤ μ * ((1 - c₁) * Real.exp (-2 * eL) * Real.exp (-l)) := mul_le_mul_of_nonneg_left h1 hμ.le
    _ = μ * (1 - c₁) * Real.exp (-2 * eL) * Real.exp (-l) := by ring

/-- **Arbitrary-accuracy Region-II floor for `B_D^{(f)}`** (`ut:IIF` first display):
for every `ε > 0`, eventually uniformly on the compact family and `x ≥ ξ_* + c'^{-2/5}`,
`x > χ_{f+1/2}`, `B_D^{(f)}(x) = r > 0` is real, and
`(1 - ε) μ₄(1/4) Lev^{(f)}(x) ≤ sech²(πx/2) r`. -/
theorem proposition_II_floor_eps (f N : ℕ) (hf : 1 ≤ f) (hfN : f ≤ N) (M E : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c' in atTop, ∀ σ ε' : ℕ → ℝ, (∀ k, f ≤ k → k ≤ N → |σ k| ≤ M) →
      (∀ k, f < k → k ≤ N → 0 ≤ ε' k ∧ ε' k ≤ E * lambdaComb c') →
      ∀ x : ℝ, xiStar + c' ^ (-(2 / 5 : ℝ)) ≤ x →
        chiQuantile c' ((f : ℝ) + 1 / 2) < x ∧
        ∃ r : ℝ, 0 < r ∧ designComb c' f N (1 / 4) σ ε' (x : ℂ) = (r : ℂ) ∧
          (1 - ε) * muHole 4 (1 / 4) * levComb c' f x ≤ 1 / Real.cosh (π * x / 2) ^ 2 * r := by
  obtain ⟨CP, hCP, hP⟩ := lemma_P_b f N hf hfN M E
  obtain ⟨CL, hCL, hL⟩ := eLeftComb_bounds
  obtain ⟨N₄, C₄, _, hC₄, hfloor⟩ :=
    hole_floor_K5 (j := 4) (η₀ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Cg, hCg, hgapev⟩ := siteGap_eventually_le
  set δ : ℝ := min (ε / 4) (1 / 8) with hδdef
  have hδpos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 8 := min_le_right _ _
  have hδ4 : 4 * δ ≤ ε := by have := min_le_left (ε / 4) (1 / 8 : ℝ); linarith only [this]
  have hμpos : 0 < muHole 4 (1 / 4) := lt_trans (by norm_num : (0 : ℝ) < 7 / 10) muHole_four_quarter_gt
  set s : ℝ := max (phiQuantile ((N : ℝ) + 2)) M with hs
  set n₀ : ℕ := ⌈2 * C₄ / δ⌉₊ + 1 with hn₀
  set M0 : ℕ := max (max N₄ (f + 4)) n₀ with hM0
  have hM0pos : 1 ≤ M0 := by
    have : f + 4 ≤ M0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) le_rfl
    omega
  have e1 := eventually_mul_lambda_le (4 * s) 1 one_pos
  have e2 := eventually_mul_lambda_le (phiQuantile ((M0 : ℝ) + 2)) 1 one_pos
  have e3 := eventually_mul_lambda_le CL δ hδpos
  have e4 := eventually_mul_lambda_le CP δ hδpos
  have e5 := eventually_mul_lambda_le (C₄ * Cg) (δ / 2) (half_pos hδpos)
  have e6 := eventually_mul_lambda_le M xiStar xiStar_pos
  have e7 := eventually_mul_lambda_le E (1 / 2) (by norm_num)
  filter_upwards [hP (η₀ := 1 / 4) (by norm_num) (by norm_num), hL, hfloor, hgapev,
    tail_ne_zero_of_refComb_ne_zero f N hfN (η₀ := 1 / 4) (by norm_num) (by norm_num),
    e1, e2, e3, e4, e5, e6, e7, eventually_ge_atTop (1 : ℝ)]
    with c' hPc hLc hflc hgc htailc he1 he2 he3 he4 he5 he6 he7 hc1 σ ε' hσ hε' x hx
  obtain ⟨hgap_k, hgap_1, hcd, hgap_half⟩ := hgc
  have hc' : 0 < c' := lt_of_lt_of_le one_pos hc1
  set u : ℝ := c' ^ (-(2 / 5 : ℝ))
  have hu0 : 0 < u := Real.rpow_pos_of_pos hc' _
  have hu1 : u ≤ 1 := rpow_neg_two_fifths_le_one hc1
  have hlam0 : 0 ≤ lambdaComb c' := (Real.rpow_pos_of_pos (mul_pos kTip_pos hc') _).le
  have hxu : u ≤ x - xiStar := by linarith only [hx]
  have hxi : xiStar < x := by linarith only [hx, hu0]
  have hχM0 : chiQuantile c' (M0 : ℝ) ≤ x := by
    have h := (refSite_bounds hc' hM0pos (le_refl M0)).2
    linarith only [h, he2, hx]
  obtain ⟨n, hnmax, hn_n0, hcell, hχf, hχf2⟩ := cell_facts hc' hf hχM0
  have hn1 : 1 ≤ n := by
    have : f + 4 ≤ max N₄ (f + 4) := le_max_right _ _
    omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hMl : lambdaComb c' * M ≤ xiStar := by
    have h' : xiStar * u ≤ xiStar := by nlinarith only [hu1, xiStar_pos]
    linarith only [he6, h']
  have hsite := design_site_facts (s := s) (x := x) hlam0 hMl (by rw [hs]; exact le_max_right _ M)
    he1 hu0 (by linarith only [hx]) hσ
  have hεw : ∀ k, f < k → k ≤ N → 0 ≤ ε' k ∧ ε' k ≤ 1 / 2 := fun k hk hkN =>
    ⟨(hε' k hk hkN).1, by linarith only [(hε' k hk hkN).2, he7, hu1]⟩
  obtain ⟨-, -, -, -, h0_norm⟩ :=
    refComb_re_nonneg_of_gt hc' (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hgap_half hf hχf
  have hlev := levComb_pos c' f x
  have hfl := hflc f n x hf hnmax hcell
  have hsg : siteGap c' n ≤ Cg * lambdaComb c' := (hgap_k n hn1).trans (hgap_1.trans hcd)
  have hnC : C₄ / (n : ℝ) ≤ δ / 2 := by
    have h1 : 2 * C₄ / δ ≤ (n₀ : ℝ) := by
      have := Nat.le_ceil (2 * C₄ / δ)
      have h2 : (⌈2 * C₄ / δ⌉₊ : ℝ) + 1 = (n₀ : ℝ) := by rw [hn₀]; push_cast; ring
      linarith only [this, h2]
    have h2 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn_n0
    have h3 : 2 * C₄ / δ ≤ (n : ℝ) := h1.trans h2
    rw [div_le_iff₀ hδpos] at h3
    rw [div_le_iff₀ hnR]
    linarith only [h3]
  have hδc₁ : C₄ * (1 / (n : ℝ) + siteGap c' n) ≤ δ := by
    have h1 : C₄ * siteGap c' n ≤ C₄ * (Cg * lambdaComb c') :=
      mul_le_mul_of_nonneg_left hsg hC₄.le
    have h2 : C₄ * Cg * lambdaComb c' ≤ δ / 2 * u := he5
    have h3 : C₄ * (1 / (n : ℝ) + siteGap c' n) = C₄ / n + C₄ * siteGap c' n := by ring
    have h4 : C₄ * (Cg * lambdaComb c') = C₄ * Cg * lambdaComb c' := by ring
    rw [h3]
    nlinarith only [h1, h2, h4, hnC, hu1, hδpos]
  have hLbd := (hLc f n 4 x hf hxi).2
  have hδeL : eLeftComb c' f n 4 x ≤ δ := hLbd.trans (div_le_of_mul_le hu0 hδpos.le he3 hxu)
  have hpos_fl : 0 < muHole 4 (1 / 4) * (1 - C₄ * (1 / (n : ℝ) + siteGap c' n)) *
      Real.exp (-2 * eLeftComb c' f n 4 x) := by
    have : 0 < 1 - C₄ * (1 / (n : ℝ) + siteGap c' n) := by linarith only [hδc₁, hδ1]
    positivity
  have hq1pos : 0 < h0Comb c' f (1 / 4) x := by
    have := lt_of_lt_of_le hpos_fl hfl
    rwa [lt_div_iff₀ hlev, zero_mul] at this
  have hsech : 0 < 1 / Real.cosh (π * x / 2) ^ 2 := by positivity
  have href_pos : 0 < ‖refComb c' f (1 / 4) (x : ℂ)‖ := by
    rw [h0_norm] at hq1pos
    exact pos_of_mul_pos_right hq1pos hsech.le
  obtain ⟨r, hr, hr0, hrpos⟩ := designComb_ofReal hc' (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num) hgap_half f N σ ε' hsite hεw hfN
  have hrp : 0 < r := hrpos (htailc x (norm_pos_iff.mp href_pos))
  have hnormD : ‖designComb c' f N (1 / 4) σ ε' (x : ℂ)‖ = r := by
    rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hPbd := hPc σ ε' hσ hε' x (by linarith only [he1, hx])
  rw [hnormD] at hPbd
  have hlogbd : |Real.log (r / ‖refComb c' f (1 / 4) (x : ℂ)‖)| ≤ δ := by
    have h := div_le_of_mul_le hu0 hδpos.le he4 hxu
    rw [mul_div_assoc] at h
    exact hPbd.trans h
  have hratio : Real.exp (-|Real.log (r / ‖refComb c' f (1 / 4) (x : ℂ)‖)|) *
      ‖refComb c' f (1 / 4) (x : ℂ)‖ ≤ r := by
    have hrR : 0 < r / ‖refComb c' f (1 / 4) (x : ℂ)‖ := div_pos hrp href_pos
    have h1 : -|Real.log (r / ‖refComb c' f (1 / 4) (x : ℂ)‖)| ≤
        Real.log (r / ‖refComb c' f (1 / 4) (x : ℂ)‖) := neg_abs_le _
    have h2 : Real.exp (-|Real.log (r / ‖refComb c' f (1 / 4) (x : ℂ)‖)|) ≤
        r / ‖refComb c' f (1 / 4) (x : ℂ)‖ := by
      calc Real.exp (-|Real.log (r / ‖refComb c' f (1 / 4) (x : ℂ)‖)|)
          ≤ Real.exp (Real.log (r / ‖refComb c' f (1 / 4) (x : ℂ)‖)) := Real.exp_le_exp.mpr h1
        _ = r / ‖refComb c' f (1 / 4) (x : ℂ)‖ := Real.exp_log hrR
    exact (le_div_iff₀ href_pos).mp h2
  have harith := floor_eps_arith hμpos hδpos hδ1 hδc₁ hδeL (l := |Real.log (r / ‖refComb c' f (1 / 4) (x : ℂ)‖)|)
    (by rwa [abs_abs])
  have hfl' : muHole 4 (1 / 4) * (1 - C₄ * (1 / (n : ℝ) + siteGap c' n)) *
      Real.exp (-2 * eLeftComb c' f n 4 x) * levComb c' f x ≤
      1 / Real.cosh (π * x / 2) ^ 2 * ‖refComb c' f (1 / 4) (x : ℂ)‖ := by
    rw [← h0_norm]; exact (le_div_iff₀ hlev).mp hfl
  refine ⟨hχf2, r, hrp, hr, ?_⟩
  calc (1 - ε) * muHole 4 (1 / 4) * levComb c' f x
      ≤ (1 - 4 * δ) * muHole 4 (1 / 4) * levComb c' f x := by
        have : 1 - ε ≤ 1 - 4 * δ := by linarith only [hδ4]
        gcongr
    _ ≤ (muHole 4 (1 / 4) * (1 - C₄ * (1 / (n : ℝ) + siteGap c' n)) *
          Real.exp (-2 * eLeftComb c' f n 4 x) *
          Real.exp (-|Real.log (r / ‖refComb c' f (1 / 4) (x : ℂ)‖)|)) * levComb c' f x := by
        gcongr
    _ = Real.exp (-|Real.log (r / ‖refComb c' f (1 / 4) (x : ℂ)‖)|) *
          (muHole 4 (1 / 4) * (1 - C₄ * (1 / (n : ℝ) + siteGap c' n)) *
          Real.exp (-2 * eLeftComb c' f n 4 x) * levComb c' f x) := by ring
    _ ≤ Real.exp (-|Real.log (r / ‖refComb c' f (1 / 4) (x : ℂ)‖)|) *
          (1 / Real.cosh (π * x / 2) ^ 2 * ‖refComb c' f (1 / 4) (x : ℂ)‖) := by gcongr
    _ = 1 / Real.cosh (π * x / 2) ^ 2 *
          (Real.exp (-|Real.log (r / ‖refComb c' f (1 / 4) (x : ℂ)‖)|) *
          ‖refComb c' f (1 / 4) (x : ℂ)‖) := by ring
    _ ≤ 1 / Real.cosh (π * x / 2) ^ 2 * r := by gcongr

/-! ### 3. Lemma II-F (`ut:IIF`) -/

/-- **Lemma II-F (`ut:IIF`, `upper_transfer.tex` lines 290--314)** — *finite real-factor transfer in Region II*:
Fix `f ≥ 1` and `r ≥ 0` with `n_eff = f - 1/4 - r/2 ≥ 3/4` (`r + 2 ≤ 2 f`).  Let `B_D^{(f)}` range over a compact
family of finite modifications (`|σ_k| ≤ M`, `0 ≤ ε_k ≤ E λ`, `f ≤ N`) and let `p : Fin r → ℝ` range over a compact
Airy window (`|p_j| ≤ P_M`).  With `h(b) = sech²(πb/2) P_r(b) B_D^{(f)}(b)`, `Lev_r(x) = P_r(x) Lev^{(f)}(x) > 0`,
and `2 g = h - ĥ`, uniformly over the compact family and `x ≥ ξ_I = ξ_* + c'^{-2/5}`:
1. `∀ ε > 0`, eventually `0 < Lev_r(x)` and `(1 - ε) μ₄(1/4) ≤ h(x) / Lev_r(x)`;
2. `∀ ε > 0`, eventually `‖ĥ(c' x²/3)‖ / Lev_r(x) ≤ (1 + ε) vρ_∞(x; n_eff)`;
3. consequently, eventually `13/100 ≤ 2 g(c' x²/3) / Lev_r(x)`.

The uniform saddle hypothesis of `esd:lemma` for `h` is discharged unconditionally by `finiteRealComb_transform`. -/
theorem lemma_IIF (f N r : ℕ) (hfr : r + 2 ≤ 2 * f) (hfN : f ≤ N) (M E P_M : ℝ) (hP : 0 ≤ P_M) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c' in atTop, ∀ σ ε' : ℕ → ℝ,
      (∀ k, f ≤ k → k ≤ N → |σ k| ≤ M) →
      (∀ k, f < k → k ≤ N → 0 ≤ ε' k ∧ ε' k ≤ E * lambdaComb c') →
      ∀ p : Fin r → ℝ, (∀ j, |p j| ≤ P_M) → ∀ x : ℝ, xiStar + c' ^ (-(2 / 5 : ℝ)) ≤ x →
        0 < levR c' f p x ∧
        (1 - ε) * muHole 4 (1 / 4) ≤
          (sechSqProfile (x : ℂ) * finiteRealComb c' f N (1 / 4) σ ε' p (x : ℂ)).re /
            levR c' f p x) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c' in atTop, ∀ σ ε' : ℕ → ℝ,
      (∀ k, f ≤ k → k ≤ N → |σ k| ≤ M) →
      (∀ k, f < k → k ≤ N → 0 ≤ ε' k ∧ ε' k ≤ E * lambdaComb c') →
      ∀ p : Fin r → ℝ, (∀ j, |p j| ≤ P_M) → ∀ x : ℝ, xiStar + c' ^ (-(2 / 5 : ℝ)) ≤ x →
        ‖edgeHankel c' (fun b => sechSqProfile b * finiteRealComb c' f N (1 / 4) σ ε' p b)
            (c' * x ^ 2 / 3)‖ / levR c' f p x ≤
          (1 + ε) * vRhoInfty x (nEff f r)) ∧
    (∀ᶠ c' in atTop, ∀ σ ε' : ℕ → ℝ,
      (∀ k, f ≤ k → k ≤ N → |σ k| ≤ M) →
      (∀ k, f < k → k ≤ N → 0 ≤ ε' k ∧ ε' k ≤ E * lambdaComb c') →
      ∀ p : Fin r → ℝ, (∀ j, |p j| ≤ P_M) → ∀ x : ℝ, xiStar + c' ^ (-(2 / 5 : ℝ)) ≤ x →
        13 / 100 ≤
          (sechSqProfile (x : ℂ) * finiteRealComb c' f N (1 / 4) σ ε' p (x : ℂ) -
            edgeHankel c' (fun b => sechSqProfile b * finiteRealComb c' f N (1 / 4) σ ε' p b)
              (c' * x ^ 2 / 3)).re / levR c' f p x) := by
  have hf := one_le_f_of_cond hfr
  have hneff := three_quarters_le_nEff hfr
  have hpart1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ c' in atTop, ∀ σ ε' : ℕ → ℝ,
      (∀ k, f ≤ k → k ≤ N → |σ k| ≤ M) →
      (∀ k, f < k → k ≤ N → 0 ≤ ε' k ∧ ε' k ≤ E * lambdaComb c') →
      ∀ p : Fin r → ℝ, (∀ j, |p j| ≤ P_M) → ∀ x : ℝ, xiStar + c' ^ (-(2 / 5 : ℝ)) ≤ x →
        0 < levR c' f p x ∧
        (1 - ε) * muHole 4 (1 / 4) ≤
          (sechSqProfile (x : ℂ) * finiteRealComb c' f N (1 / 4) σ ε' p (x : ℂ)).re /
            levR c' f p x := by
    intro ε hε
    filter_upwards [proposition_II_floor_eps f N hf hfN M E hε,
      tFacProd_ratio_le_eps r P_M hP one_pos] with c' hfl hrat σ ε' hσ hε' p hp x hx
    obtain ⟨_, r₀, hr₀, hcomb, hfloor⟩ := hfl σ ε' hσ hε' x hx
    obtain ⟨hPpos, _⟩ := hrat p hp x hx
    have hlev := levComb_pos c' f x
    have hlevR : 0 < levR c' f p x := mul_pos hPpos hlev
    have hre : (sechSqProfile (x : ℂ) * finiteRealComb c' f N (1 / 4) σ ε' p (x : ℂ)).re =
        tFacProd c' p x * (1 / Real.cosh (π * x / 2) ^ 2 * r₀) := by
      unfold finiteRealComb
      rw [tFacProd_eq, hcomb, Upper.Positivity.sechSqProfile_ofReal]
      have : ((1 / Real.cosh (π * x / 2) ^ 2 : ℝ) : ℂ) * (((tFacProd c' p x : ℝ) : ℂ) * (r₀ : ℂ)) =
          (((tFacProd c' p x * (1 / Real.cosh (π * x / 2) ^ 2 * r₀)) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    refine ⟨hlevR, ?_⟩
    rw [hre, le_div_iff₀ hlevR]
    unfold levR
    calc (1 - ε) * muHole 4 (1 / 4) * (tFacProd c' p x * levComb c' f x)
        = tFacProd c' p x * ((1 - ε) * muHole 4 (1 / 4) * levComb c' f x) := by ring
      _ ≤ tFacProd c' p x * (1 / Real.cosh (π * x / 2) ^ 2 * r₀) :=
          mul_le_mul_of_nonneg_left hfloor hPpos.le
  have hpart2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ c' in atTop, ∀ σ ε' : ℕ → ℝ,
      (∀ k, f ≤ k → k ≤ N → |σ k| ≤ M) →
      (∀ k, f < k → k ≤ N → 0 ≤ ε' k ∧ ε' k ≤ E * lambdaComb c') →
      ∀ p : Fin r → ℝ, (∀ j, |p j| ≤ P_M) → ∀ x : ℝ, xiStar + c' ^ (-(2 / 5 : ℝ)) ≤ x →
        ‖edgeHankel c' (fun b => sechSqProfile b * finiteRealComb c' f N (1 / 4) σ ε' p b)
            (c' * x ^ 2 / 3)‖ / levR c' f p x ≤
          (1 + ε) * vRhoInfty x (nEff f r) := by
    intro ε hε
    obtain ⟨C, hC, hΦ⟩ := finiteRealComb_transform f N r hf hfN M E P_M hP (θ := 2 / 5)
      (by norm_num) (by norm_num)
    have hexp : (-1 + 3 * (2 / 5 : ℝ) / 2) = -(2 / 5 : ℝ) := by norm_num
    set δ : ℝ := min (ε / 3) 1 with hδdef
    have hδpos : 0 < δ := lt_min (by positivity) one_pos
    have hδsq : (1 + δ) * (1 + δ) ≤ 1 + ε := by
      have h1 : δ ≤ ε / 3 := min_le_left _ _
      have h2 : δ ≤ 1 := min_le_right _ _
      nlinarith only [hδpos, h1, h2]
    have heC : ∀ᶠ c' in atTop, C * c' ^ (-(2 / 5 : ℝ)) ≤ δ := by
      have h := tendsto_rpow_neg_two_fifths.const_mul C
      rw [mul_zero] at h
      exact h.eventually_le_const hδpos
    filter_upwards [hΦ, heC, proposition_II_floor_eps f N hf hfN M E one_pos,
      tFacProd_ratio_le_eps r P_M hP hδpos, eventually_gt_atTop (0 : ℝ)]
      with c' hΦc heCc hfl hrat hc' σ ε' hσ hε' p hp x hx
    have hu0 : 0 < c' ^ (-(2 / 5 : ℝ)) := Real.rpow_pos_of_pos hc' _
    have hxi : xiStar < x := by linarith only [hx, hu0]
    have hnode := (hfl σ ε' hσ hε' x hx).1
    obtain ⟨hPpos, hPle⟩ := hrat p hp x hx
    have hlev := levComb_pos c' f x
    have hlevR : 0 < levR c' f p x := mul_pos hPpos hlev
    have hΦx := hΦc σ ε' hσ hε' p hp x hx
    rw [hexp] at hΦx
    have hA1 := combAmplitude_le_vRhoInfty_mul_levComb hc' hf hnode
    rw [n1Comb_eq_nEff_add f r, vRhoInfty_add_mul_half hxi] at hA1
    have hA0 : 0 ≤ combAmplitude c' x := by unfold combAmplitude sdvPrefactor; positivity
    have hv0 : 0 ≤ vRhoInfty x (nEff f r) := by
      have hTξ : 0 < tFac xiStar x ^ r := pow_pos (tFac_pos xiStar_pos.le hxi) r
      have hprod : 0 ≤ vRhoInfty x (nEff f r) * (tFac xiStar x ^ r * levComb c' f x) := by
        linarith only [hA0, hA1]
      exact nonneg_of_mul_nonneg_left hprod (mul_pos hTξ hlev)
    rw [div_le_iff₀ hlevR]
    calc ‖edgeHankel c' (fun b => sechSqProfile b * finiteRealComb c' f N (1 / 4) σ ε' p b)
            (c' * x ^ 2 / 3)‖
        ≤ combAmplitude c' x * (1 + C * c' ^ (-(2 / 5 : ℝ))) := hΦx
      _ ≤ combAmplitude c' x * (1 + δ) :=
          mul_le_mul_of_nonneg_left (by linarith only [heCc]) hA0
      _ ≤ (vRhoInfty x (nEff f r) * tFac xiStar x ^ r * levComb c' f x) * (1 + δ) :=
          mul_le_mul_of_nonneg_right hA1 (by linarith only [hδpos])
      _ = vRhoInfty x (nEff f r) * (tFac xiStar x ^ r * levComb c' f x) * (1 + δ) := by ring
      _ ≤ vRhoInfty x (nEff f r) * (((1 + δ) * tFacProd c' p x) * levComb c' f x) * (1 + δ) := by
          have h1 : tFac xiStar x ^ r * levComb c' f x ≤ ((1 + δ) * tFacProd c' p x) * levComb c' f x :=
            mul_le_mul_of_nonneg_right hPle hlev.le
          gcongr
      _ = ((1 + δ) * (1 + δ)) * vRhoInfty x (nEff f r) * levR c' f p x := by unfold levR; ring
      _ ≤ (1 + ε) * vRhoInfty x (nEff f r) * levR c' f p x := by gcongr
  refine ⟨hpart1, hpart2, ?_⟩
  filter_upwards [hpart1 (1 / 100) (by norm_num), hpart2 (1 / 50) (by norm_num),
    eventually_gt_atTop (0 : ℝ)] with c' h1 h2 hc' σ ε' hσ hε' p hp x hx
  have hu0 : 0 < c' ^ (-(2 / 5 : ℝ)) := Real.rpow_pos_of_pos hc' _
  have hxi : xiStar < x := by linarith only [hx, hu0]
  obtain ⟨hlevR, hfloor⟩ := h1 σ ε' hσ hε' p hp x hx
  have hhat := h2 σ ε' hσ hε' p hp x hx
  obtain ⟨hv1, hv2, hv3, -⟩ := vRhoInfty_le hneff hxi
  have hv : vRhoInfty x (nEff f r) ≤ 542 / 1000 := by linarith only [hv1, hv2, hv3]
  have hμ : (7 / 10 : ℝ) < muHole 4 (1 / 4) := muHole_four_quarter_gt
  have hre_le : (edgeHankel c' (fun b => sechSqProfile b * finiteRealComb c' f N (1 / 4) σ ε' p b)
      (c' * x ^ 2 / 3)).re / levR c' f p x ≤ (1 + 1 / 50) * (542 / 1000) := by
    have h3 : (edgeHankel c' (fun b => sechSqProfile b * finiteRealComb c' f N (1 / 4) σ ε' p b)
        (c' * x ^ 2 / 3)).re / levR c' f p x ≤
        ‖edgeHankel c' (fun b => sechSqProfile b * finiteRealComb c' f N (1 / 4) σ ε' p b)
          (c' * x ^ 2 / 3)‖ / levR c' f p x :=
      div_le_div_of_nonneg_right (Complex.re_le_norm _) hlevR.le
    have h4 : (1 + 1 / 50 : ℝ) * vRhoInfty x (nEff f r) ≤ (1 + 1 / 50) * (542 / 1000) :=
      mul_le_mul_of_nonneg_left hv (by norm_num)
    exact h3.trans (hhat.trans h4)
  rw [Complex.sub_re, sub_div]
  linarith only [hfloor, hμ, hre_le]

/-! ### 4. Region II for bumped general `(f, r)` designs at every weight (`ut:III`) -/

open FiniteRealDesign

/-- The order-`p` transform against the level `Lev_r = P_r Lev^{(f)}` (`fw:e1.6`, `ut:IIF`, `ut:III`). -/
lemma norm_le_rhoRp_mul_lev_FR {c x T : ℝ} (hc : 0 < c) {f r : ℕ} (hfr : r + 2 ≤ 2 * f)
    (hx : chiQuantile c ((f : ℝ) + 1 / 2) < x) (hxi : xiStar < x) (p : ℕ) {nh w : ℝ} (hw : 0 ≤ w)
    (hT : tFac xiStar x ^ r ≤ (1001 / 1000 : ℝ) * T)
    (h : nh ≤ combAmplitude c x * fwsdRatio p x * (1 + w)) :
    nh ≤ (rhoRp p x * (1001 / 1000)) * (1 + w) * (T * levComb c f x) := by
  have hf := one_le_f_of_cond hfr
  have hneff := three_quarters_le_nEff hfr
  have hA := combAmplitude_le_vRhoInfty_mul_levComb hc hf hx
  rw [n1Comb_eq_nEff_add f r, vRhoInfty_add_mul_half hxi] at hA
  have hR := rhoRp_neff_le p hneff hxi
  have hR0 : 0 ≤ rAmp p x := rAmp_nonneg p (xiStar_pos.trans hxi).le
  have hlev := levComb_pos c f x
  have hTξ : 0 ≤ tFac xiStar x ^ r := pow_nonneg (tFac_pos xiStar_pos.le hxi).le r
  rw [fwsdRatio_eq_rAmp p hxi] at h
  refine h.trans ?_
  have h1 : combAmplitude c x * rAmp p x ≤
      vRhoInfty x (nEff f r) * tFac xiStar x ^ r * levComb c f x * rAmp p x :=
    mul_le_mul_of_nonneg_right hA hR0
  have h2 : vRhoInfty x (nEff f r) * tFac xiStar x ^ r * levComb c f x * rAmp p x ≤
      rhoRp p x * (tFac xiStar x ^ r * levComb c f x) := by
    have e : vRhoInfty x (nEff f r) * tFac xiStar x ^ r * levComb c f x * rAmp p x =
        (vRhoInfty x (nEff f r) * rAmp p x) * (tFac xiStar x ^ r * levComb c f x) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hR (mul_nonneg hTξ hlev.le)
  have h3 : tFac xiStar x ^ r * levComb c f x ≤ (1001 / 1000 : ℝ) * (T * levComb c f x) := by
    nlinarith only [hT, hlev]
  have hq0 : 0 ≤ rhoRp p x := rhoRp_nonneg p hxi
  have h4 : combAmplitude c x * rAmp p x ≤ rhoRp p x * ((1001 / 1000 : ℝ) * (T * levComb c f x)) :=
    h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hq0))
  calc combAmplitude c x * rAmp p x * (1 + w) ≤
      (rhoRp p x * ((1001 / 1000 : ℝ) * (T * levComb c f x))) * (1 + w) :=
        mul_le_mul_of_nonneg_right h4 (by linarith only [hw])
    _ = (rhoRp p x * (1001 / 1000)) * (1 + w) * (T * levComb c f x) := by ring

/-- **Region II of Proposition III (`ut:III`) at every fixed weight `w = p + 1` for general `(f, r)` designs**:
for `c` large, every `d ∈ 𝒦`, every cut `N' ≥ f + n` above `P.X` and every `x ≥ ξ_* + c^{-2/5}`,
`Lev_r(x)/20 ≤ 2 g_w(c x²/3)`. -/
theorem bumped_regionII_FR (p : ℕ) (P : RpParams p) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' →
      (∀ k : ℕ, 1 ≤ k → chiQuantile c (k : ℝ) ≤ P.X → k ≤ N') →
      ∀ x : ℝ, xiStar + c ^ (-(2 / 5 : ℝ)) ≤ x →
        1 / 20 * levR c f d.p x ≤
          (sechSqProfile (x : ℂ) * d.bumpComb P.bumpData c N' (x : ℂ) -
            edgeHankelP p c (fun b => sechSqProfile b * d.bumpComb P.bumpData c N' b)
              (c * x ^ 2 / 3)).re := by
  have hf := one_le_f_of_cond hfr
  obtain ⟨M, E, _, _, hb⟩ := hK.exists_comb_bounds hA
  obtain ⟨R_p, hRp0, hRpb⟩ := hK.exists_bound
  obtain ⟨C, hC, htr⟩ := bumpComb_transformP hf P.bumpData p hK hA (θ := 2 / 5) (by norm_num) (by norm_num)
  have hexp : (-1 + 3 * (2 / 5 : ℝ) / 2) = -(2 / 5 : ℝ) := by norm_num
  have e8 : ∀ᶠ c in atTop, C * c ^ (-(2 / 5 : ℝ)) ≤ 1 / 50 :=
    (tendsto_rpow_neg_two_fifths.const_mul C).eventually_le_const (by norm_num)
  filter_upwards [htr, e8, proposition_II_floor f (f + n) hf (Nat.le_add_right f n) M E,
    bump_floor_family P.bumpData f (f + n) hf (Nat.le_add_right f n) M E (τ := 1 / 100) (by norm_num),
    bumped_value P.bumpData (η₀ := 1 / 4) (by norm_num) le_rfl,
    bumpFactor_one_le P.bumpData (η₀ := 1 / 4) (by norm_num) le_rfl,
    tFacProd_ratio_le_eps r R_p hRp0 (by norm_num : (0 : ℝ) < 1 / 1000),
    eventually_ge_atTop (1 : ℝ)]
    with c htrc he8 hII hfloorfam hv hR1 hrat hc1 d hd N' hN' hcut x hx
  have hc : 0 < c := lt_of_lt_of_le one_pos hc1
  have hu0 : 0 < c ^ (-(2 / 5 : ℝ)) := Real.rpow_pos_of_pos hc _
  have hxi : xiStar < x := by linarith only [hx, hu0]
  have hl : 0 < lambdaComb c := Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  obtain ⟨hσ, hε⟩ := comb_family_bounds hl (hb d hd)
  obtain ⟨hnode, R, r₀, hR, hr₀, hD, hfl, hlog⟩ :=
    hII d.sigmaSeq (fun k => lambdaComb c * d.epsHatSite k) hσ hε x hx
  obtain ⟨hTpos, hTle⟩ := hrat d.p (hRpb d hd).1 x hx
  have hTle' : tFac xiStar x ^ r ≤ (1001 / 1000 : ℝ) * tFacProd c d.p x := by
    have : (1 + 1 / 1000 : ℝ) = 1001 / 1000 := by norm_num
    rwa [this] at hTle
  obtain ⟨hbase, hbump⟩ := hv f (f + n) N' d.sigmaSeq (fun k => lambdaComb c * d.epsHatSite k) x
    (Nat.le_add_right f n) hN'
  have hrr : r₀ = combReal c f (f + n) (1 / 4) d.sigmaSeq (fun k => lambdaComb c * d.epsHatSite k) x := by
    have := hD.symm.trans hbase
    exact_mod_cast this
  set Rb := bumpFactor P.bumpData c (1 / 4) (f + n) N' x
  have hRb1 : 1 ≤ Rb := hR1 (f + n) N' x
  set T : ℝ := tFacProd c d.p x
  set s : ℝ := 1 / Real.cosh (π * x / 2) ^ 2 with hs
  have hspos : 0 < s := by positivity
  have hLev := levComb_pos c f x
  have hTL : 0 < T * levComb c f x := mul_pos hTpos hLev
  have hbc : d.bumpComb P.bumpData c N' (x : ℂ) = ((T * (Rb * r₀) : ℝ) : ℂ) := by
    unfold bumpComb bumpedBase
    rw [hbump, hrr, tFacProd_eq]
    push_cast; ring
  have hre : (sechSqProfile (x : ℂ) * d.bumpComb P.bumpData c N' (x : ℂ)).re = s * (T * (Rb * r₀)) := by
    rw [Upper.Positivity.sechSqProfile_ofReal, hbc, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hbfl := base_floor_nu hspos.le hR hr₀ hfl hlog
  have hmono : s * r₀ ≤ s * (Rb * r₀) := by
    refine mul_le_mul_of_nonneg_left ?_ hspos.le
    nlinarith only [hRb1, hr₀]
  have hlow0 : (7 / 10 : ℝ) * (998 / 1000) * (998 / 1000) * (999 / 1000) * (T * levComb c f x) ≤
      s * (T * (Rb * r₀)) := by
    have := mul_le_mul_of_nonneg_left (hbfl.trans hmono) hTpos.le
    nlinarith only [this]
  have hw0 : 0 ≤ C * c ^ (-(2 / 5 : ℝ)) := mul_nonneg hC hu0.le
  have hw1 : C * c ^ (-(2 / 5 : ℝ)) ≤ 1 / 50 := he8
  have htx := htrc d hd N' hN' x hx
  rw [hexp] at htx
  have hnorm := norm_le_rhoRp_mul_lev_FR hc hfr hnode hxi p (T := T) hw0 hTle' htx
  have hhh := (Complex.re_le_norm _).trans hnorm
  have hq0 : 0 ≤ rhoRp p x * (1001 / 1000) := mul_nonneg (rhoRp_nonneg p hxi) (by norm_num)
  unfold levR
  rw [Complex.sub_re, hre]
  by_cases hnear : x ≤ xiStar + 3 * P.r
  · have hq : rhoRp p x ≤ 1 / 10 := P.near x hxi (by linarith only [hnear, P.r_pos])
    exact close_of_bounds hTL hq0 hw0 hhh hlow0
      (margin_aux (rhoRp_nonneg p hxi) hq hw0 hw1 nu_margin_near')
  · push Not at hnear
    by_cases hmac : x ≤ P.X - 1
    · have hq : rhoRp p x ≤ P.M := P.macro_le ⟨hnear.le, hmac⟩
      obtain ⟨rb, hrb, hfin⟩ := hfloorfam N' d.sigmaSeq (fun k => lambdaComb c * d.epsHatSite k)
        hN' hcut hσ hε x hnear.le hmac
      have hrb' : rb = Rb * r₀ := by
        have h1 : bumpedComb P.bumpData c f (f + n) N' (1 / 4) d.sigmaSeq
            (fun k => lambdaComb c * d.epsHatSite k) (x : ℂ) = (rb : ℂ) := hrb
        have h2 := h1.symm.trans hbump
        have h3 : rb = Rb * combReal c f (f + n) (1 / 4) d.sigmaSeq
            (fun k => lambdaComb c * d.epsHatSite k) x := by exact_mod_cast h2
        rw [h3, hrr]
      rw [hrb'] at hfin
      have hfin' := mul_le_mul_of_nonneg_left hfin hTpos.le
      refine close_of_bounds hTL hq0 hw0 hhh
        (c := (1 - 1 / 100 : ℝ) * ((16 / 5) * (P.bumpData.H ^ 2 + 1 / 4)) *
          ((7 / 10 : ℝ) * (998 / 1000) * (998 / 1000) * (999 / 1000))) ?_ ?_
      · calc _ = T * ((1 - 1 / 100 : ℝ) * ((16 / 5) * (P.bumpData.H ^ 2 + 1 / 4)) *
              ((7 / 10 : ℝ) * (998 / 1000) * (998 / 1000) * (999 / 1000) * levComb c f x)) := by ring
          _ ≤ T * (1 / Real.cosh (π * x / 2) ^ 2 * (Rb * r₀)) := hfin'
          _ = s * (T * (Rb * r₀)) := by rw [hs]; ring
      · have hmg := macro_margin' P.M_nonneg P.floor_gt
        have hHd : P.bumpData.H = P.eta := rfl
        rw [hHd]
        exact margin_aux (rhoRp_nonneg p hxi) hq hw0 hw1 hmg
    · push Not at hmac
      have hq : rhoRp p x ≤ 6 / 10 := P.far x hmac.le
      exact close_of_bounds hTL hq0 hw0 hhh hlow0
        (margin_aux (rhoRp_nonneg p hxi) hq hw0 hw1 nu_margin_far')

/-- Positivity form of `bumped_regionII_FR`: `2 g_w > 0` on Region II `x ≥ ξ_* + c^{-2/5}`. -/
theorem bumped_regionII_FR_pos (p : ℕ) (P : RpParams p) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' →
      (∀ k : ℕ, 1 ≤ k → chiQuantile c (k : ℝ) ≤ P.X → k ≤ N') →
      ∀ x : ℝ, xiStar + c ^ (-(2 / 5 : ℝ)) ≤ x →
        0 < (sechSqProfile (x : ℂ) * d.bumpComb P.bumpData c N' (x : ℂ) -
          edgeHankelP p c (fun b => sechSqProfile b * d.bumpComb P.bumpData c N' b)
            (c * x ^ 2 / 3)).re := by
  obtain ⟨R_p, hRp0, hRpb⟩ := hK.exists_bound
  filter_upwards [bumped_regionII_FR p P hfr hK hA,
    tFacProd_ratio_le_eps r R_p hRp0 one_pos] with c h hr d hd N' hN' hcut x hx
  have hpos : 0 < levR c f d.p x := mul_pos (hr d.p (hRpb d hd).1 x hx).1 (levComb_pos c f x)
  have := h d hd N' hN' hcut x hx
  linarith only [this, hpos]

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.lemma_IIF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lemma_IIF

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.bumped_regionII_FR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bumped_regionII_FR

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.bumped_regionII_FR_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bumped_regionII_FR_pos

end FormalResearch.ModularBootstrap.Upper.FiniteReal
