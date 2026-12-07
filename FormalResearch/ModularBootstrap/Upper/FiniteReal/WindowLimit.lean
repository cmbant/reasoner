module

public import FormalResearch.ModularBootstrap.Upper.FiniteReal.RegionOne
public import FormalResearch.ModularBootstrap.TwoLevel.TwoZeroBumpWindow

/-!
# Normalisation `F_{f,r}` and locally uniform window limit for general `(f, r)` (`upper_transfer.tex`, `ut:Vac`)

Source: `CFT/modular_bootstrap/paper/upper_transfer.tex`, Proposition V (`ut:Vac`, lines 477--505).

For `f ≥ 1`, `r ≥ 0` with `γ = 2f - 1/2 - r ≥ 3/2` (`r + 2 ≤ 2 f`):
* `normF prob f r c = FK_c^{(f)} (π λ / (2√2))^r = normFConst prob f r * c^{2γ/3 - 1/6}`;
* `normC f r = C_*^{(f)} / (2 κ^r)`;
* `hat_window_bound_FR`: `|ℋ_w h_r^{(p)}(t)| V(t) (2 c x / 3) ≤ K c` on `x ≥ ξ_*/2`, uniformly on `𝒦` and in `N'`;
* `window_comb_FR`: `|F_{f,r}^{-1} h_r^{(p)}(t) V(t) (dt/dσ) - (C_*^{(f)} κ / κ^r) W_{f,r}(-κσ)| ≤ ε`
  uniformly on `σ ∈ [-S, Φ_{N₁+1}]`, `d ∈ 𝒦`, `N' ≥ f + n`;
* `window_limit_FR`: `|F_{f,r}^{-1} Ψ_{g_w}(u) - C_{f,r} W_{f,r}(u)| ≤ ε` uniformly on `u ∈ [-R, R]` and `d ∈ 𝒦`
  (first display of `ut:fixed-transfer`).

All results are proved unconditionally.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.Upper.FiniteReal

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Hankel FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.Upper.Positivity FormalResearch.ModularBootstrap.Upper.Assembly
open FormalResearch.ModularBootstrap.Upper.Window.Cardy FormalResearch.ModularBootstrap.Upper.Bump
open FormalResearch.ModularBootstrap.TwoLevel
open FiniteRealDesign

/-! ### 1. Normalisations `F_{f,r}` and `C_{f,r}` (`ut:Vac`) -/

/-- `F_{f,r}(c) = FK_c^{(f)} (π λ / (2√2))^r` (`ut:Vac`). -/
noncomputable def normF (prob : FixedWeightProblem) (f r : ℕ) (c : ℝ) : ℝ :=
  FKc (qProb prob) f c * (π * lambdaComb c / (2 * √2)) ^ r

/-- `C_{f,r} = C_*^{(f)} / (2 κ^r)` (`ut:Vac`). -/
noncomputable def normC (f r : ℕ) : ℝ := CStarF f / (2 * kappaAiry ^ r)

lemma normC_pos (f r : ℕ) : 0 < normC f r := by
  have := CStarF_pos f
  have := kappaAiry_pos
  unfold normC; positivity

/-- Leading constant of `F_{f,r}(c) = normFConst * c^{2γ/3 - 1/6}`. -/
noncomputable def normFConst (prob : FixedWeightProblem) (f r : ℕ) : ℝ :=
  qProb prob * (√xiStar * (1 - Real.exp (-(4 * π * xiStar))) ^ 2 *
    (1 / Real.cosh (π * xiStar / 2) ^ 2) / (√3 * π)) *
    (2 * √2 / π) ^ (gammaFR f r) * kTip ^ ((2 * gammaFR f r - 2) / 3)

lemma normFConst_pos (prob : FixedWeightProblem) (f r : ℕ) : 0 < normFConst prob f r := by
  have := qProb_pos prob
  have := xiStar_pos
  have := one_sub_exp_xiStar_pos
  have := kTip_pos
  unfold normFConst; positivity

/-- Exact formula `F_{f,r}(c) = FV_c (2√2 / (π λ))^γ`. -/
lemma normF_eq_FVc (prob : FixedWeightProblem) (f r : ℕ) {c : ℝ} (hc : 0 < c) :
    normF prob f r c = FVc (qProb prob) c * (2 * √2 / (π * lambdaComb c)) ^ (gammaFR f r) := by
  have hl := lambdaComb_pos' hc
  have hbase : 0 < 2 * √2 / (π * lambdaComb c) := by positivity
  have h2n : 2 * ((f : ℝ) - 1 / 4) = gammaFR f r + (r : ℝ) := by unfold gammaFR; ring
  unfold normF FKc
  rw [h2n, Real.rpow_add hbase, Real.rpow_natCast]
  have hinv : (2 * √2 / (π * lambdaComb c)) ^ r * (π * lambdaComb c / (2 * √2)) ^ r = 1 := by
    rw [← mul_pow]
    have h1 : (2 * √2 / (π * lambdaComb c)) * (π * lambdaComb c / (2 * √2)) = 1 := by field_simp
    rw [h1, one_pow]
  calc FVc (qProb prob) c * ((2 * √2 / (π * lambdaComb c)) ^ gammaFR f r *
          (2 * √2 / (π * lambdaComb c)) ^ r) * (π * lambdaComb c / (2 * √2)) ^ r
      = FVc (qProb prob) c * (2 * √2 / (π * lambdaComb c)) ^ gammaFR f r *
          ((2 * √2 / (π * lambdaComb c)) ^ r * (π * lambdaComb c / (2 * √2)) ^ r) := by ring
    _ = FVc (qProb prob) c * (2 * √2 / (π * lambdaComb c)) ^ gammaFR f r := by rw [hinv, mul_one]

/-- Exact power law **`F_{f,r}(c) = normFConst * c^{2γ/3 - 1/6}`** for all `c > 0`. -/
theorem normF_eq_const_mul (prob : FixedWeightProblem) (f r : ℕ) {c : ℝ} (hc : 0 < c) :
    normF prob f r c = normFConst prob f r * c ^ (2 * gammaFR f r / 3 - 1 / 6) := by
  rw [normF_eq_FVc prob f r hc]
  have hl := lambdaComb_pos' hc
  have hk := kTip_pos
  have hπ := Real.pi_pos
  have hdiv : (2 * √2 / (π * lambdaComb c)) ^ (gammaFR f r) =
      (2 * √2 / π) ^ (gammaFR f r) * lambdaComb c ^ (-gammaFR f r) := by
    rw [show 2 * √2 / (π * lambdaComb c) = (2 * √2 / π) / lambdaComb c by field_simp,
      Real.div_rpow (by positivity) hl.le, div_eq_mul_inv, ← Real.rpow_neg hl.le]
  have hlam : lambdaComb c * lambdaComb c ^ (-gammaFR f r) =
      kTip ^ ((2 * gammaFR f r - 2) / 3) * c ^ ((2 * gammaFR f r - 2) / 3) := by
    have h1 : lambdaComb c * lambdaComb c ^ (-gammaFR f r) = lambdaComb c ^ (1 - gammaFR f r) := by
      rw [show 1 - gammaFR f r = 1 + (-gammaFR f r) by ring, Real.rpow_add hl, Real.rpow_one]
    rw [h1]
    unfold lambdaComb
    rw [← Real.rpow_mul (mul_pos hk hc).le,
      show -(2 / 3 : ℝ) * (1 - gammaFR f r) = (2 * gammaFR f r - 2) / 3 by ring,
      Real.mul_rpow hk.le hc.le]
  have hc_pow : √c * c ^ ((2 * gammaFR f r - 2) / 3) = c ^ (2 * gammaFR f r / 3 - 1 / 6) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc]; congr 1; ring
  unfold FVc normFConst
  rw [hdiv]
  calc qProb prob * (√c * lambdaComb c * √xiStar *
        (1 - Real.exp (-(4 * π * xiStar))) ^ 2 * (1 / Real.cosh (π * xiStar / 2) ^ 2)) / (√3 * π) *
        ((2 * √2 / π) ^ gammaFR f r * lambdaComb c ^ (-gammaFR f r))
      = qProb prob * (√xiStar * (1 - Real.exp (-(4 * π * xiStar))) ^ 2 *
          (1 / Real.cosh (π * xiStar / 2) ^ 2) / (√3 * π)) *
          (2 * √2 / π) ^ gammaFR f r * √c * (lambdaComb c * lambdaComb c ^ (-gammaFR f r)) := by ring
    _ = qProb prob * (√xiStar * (1 - Real.exp (-(4 * π * xiStar))) ^ 2 *
          (1 / Real.cosh (π * xiStar / 2) ^ 2) / (√3 * π)) *
          (2 * √2 / π) ^ gammaFR f r * kTip ^ ((2 * gammaFR f r - 2) / 3) *
          (√c * c ^ ((2 * gammaFR f r - 2) / 3)) := by rw [hlam]; ring
    _ = _ := by rw [hc_pow]

lemma normF_pos (prob : FixedWeightProblem) (f r : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < normF prob f r c := by
  rw [normF_eq_const_mul prob f r hc]
  have := normFConst_pos prob f r
  positivity

lemma normF_eq_windowMeasureNormK (prob : FixedWeightProblem) (f r : ℕ) {c : ℝ} (hc : 0 < c) :
    normF prob f r c = windowMeasureNormK prob f c * (π * lambdaComb c / (2 * √2)) ^ r := by
  rw [windowMeasureNormK_eq_FKc prob f hc]; rfl

lemma normF_eventually_ge (prob : FixedWeightProblem) {f r : ℕ} (hfr : r + 2 ≤ 2 * f) (B : ℝ) :
    ∀ᶠ c in atTop, B ≤ normF prob f r c := by
  have hγ := three_halves_le_gammaFR hfr
  have hexp : (0 : ℝ) < 2 * gammaFR f r / 3 - 1 / 6 := by linarith only [hγ]
  have hFc := normFConst_pos prob f r
  have hgt : ∀ᶠ c : ℝ in atTop, B ≤ normFConst prob f r * c ^ (2 * gammaFR f r / 3 - 1 / 6) :=
    (Filter.Tendsto.atTop_mul_const hFc (tendsto_rpow_atTop hexp)).eventually_ge_atTop B |>
      fun h => h.mono fun c hc => by linarith only [hc]
  filter_upwards [hgt, eventually_gt_atTop (0 : ℝ)] with c hc hc0
  rwa [normF_eq_const_mul prob f r hc0]

/-! ### 2. The test `g_w` for an arbitrary bump and cut, and the `SD_G` window bound -/

/-- The test `g_w = ½(h_r^{(p)} - ℋ_w h_r^{(p)})` for an arbitrary bump `bd` and cut `N'`. -/
noncomputable def frBumpGN (prob : FixedWeightProblem) (bd : BumpData) {f r n : ℕ}
    (d : FiniteRealDesign f r n) (c : ℝ) (N' : ℕ) : ℝ → ℝ :=
  pairOdd (combProfile c (d.bumpComb bd c N'))
    (hankelTransform prob.w (combProfile c (d.bumpComb bd c N')))

lemma frBumpG_eq (prob : FixedWeightProblem) {f r n : ℕ} (d : FiniteRealDesign f r n) (c : ℝ) :
    frBumpG prob d c = frBumpGN prob (probBump prob) d c (bumpCut (probBump prob) (f + n) c) := rfl

lemma fullComb_profile_eq {f r n : ℕ} (d : FiniteRealDesign f r n) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    combProfile c (d.fullComb c) (c * x ^ 2 / 3) =
      tFacProd c d.p x * modifiedH0 f (f + n) d.toModified c x := by
  unfold combProfile combH0 modifiedH0
  rw [xOf_comp hc hx]
  unfold fullComb
  rw [d.comb_eq_modifiedCombB, Upper.Membership.sechSqProfile_ofReal, tFacProd_eq, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

/-- **Lemma `SD_G` against the far Cardy bound for general `(f, r)`**:
`|ℋ_w h_r^{(p)}(t)| V(t) (2 c x / 3) ≤ K c` on `x ≥ ξ_*/2`, uniformly on `𝒦` and in `N'`. -/
theorem hat_window_bound_FR (prob : FixedWeightProblem) (bd : BumpData) {f r n : ℕ} (hf : 1 ≤ f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' → ∀ x : ℝ, xiStar / 2 ≤ x →
      |hankelTransform prob.w (combProfile c (d.bumpComb bd c N')) (c * x ^ 2 / 3) *
        prob.cardyV (c / 12) (c * x ^ 2 / 3) * (2 * c * x / 3)| ≤ K * c := by
  obtain ⟨KG, hKG, hglobal⟩ := bumpComb_globalP hf bd (prob.w - 1) hK hA
  obtain ⟨C, c₀, hC, hfar⟩ := cardyFarBoundP_prob prob (x₀ := xiStar / 2) (half_pos xiStar_pos)
  have hξ := xiStar_pos
  refine ⟨KG * C * (1 + 2 / xiStar) ^ (prob.w - 1), by positivity, ?_⟩
  filter_upwards [hglobal, bumpComb_k7W hf prob bd hK hA, bumpComb_innerCombHyp hf bd hK hA,
    eventually_ge_atTop c₀, eventually_ge_atTop (3 / (2 * π * xiStar)),
    eventually_gt_atTop (0 : ℝ)] with c hp hk7 hin hc₀ hc3 hcpos d hd N' hNN' x hx
  have hxpos : 0 < x := lt_of_lt_of_le (half_pos hξ) hx
  obtain ⟨_, _, hd1, -⟩ := hk7 d hd N' hNN'
  have ht0 : 0 < c * x ^ 2 / 3 := by positivity
  have hone : 1 ≤ 4 * π * c * x / 3 := by
    have h1 : 3 / (2 * π * xiStar) * (2 * π * xiStar) = 3 := by field_simp
    have h2 : 3 ≤ c * (2 * π * xiStar) := by
      have := mul_le_mul_of_nonneg_right hc3 (by positivity : 0 ≤ 2 * π * xiStar)
      linarith only [h1, this]
    have h4 : 2 * π * xiStar ≤ 4 * π * x := by
      nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx)]
    have h3 : c * (2 * π * xiStar) ≤ c * (4 * π * x) := mul_le_mul_of_nonneg_left h4 hcpos.le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    linarith only [h2, h3]
  have hht := hp d hd N' hNN' x hxpos hone
  have e2 := (hin d hd N' hNN').edgeHankelP_eq (prob.w - 1) hcpos hd1 ht0
  rw [Nat.sub_add_cancel prob.hw] at e2
  have e3 : edgeHankelP (prob.w - 1) c (fun b => sechSqProfile b * d.bumpComb bd c N' b) (c * x ^ 2 / 3) =
      ((hankelTransform prob.w (combProfile c (d.bumpComb bd c N')) (c * x ^ 2 / 3) : ℝ) : ℂ) := e2
  rw [e3, Complex.norm_real, Real.norm_eq_abs] at hht
  obtain ⟨hV0, hVb⟩ := hfar c hc₀ x hx
  rw [besselL_eq_edgeL] at hVb
  set p := prob.w - 1
  set A' : ℝ := |hankelTransform prob.w (combProfile c (d.bumpComb bd c N')) (c * x ^ 2 / 3)| with hA'
  set V : ℝ := prob.cardyV (c / 12) (c * x ^ 2 / 3)
  have hx3 : 0 ≤ 2 * c * x / 3 := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hV0, abs_of_nonneg hx3, ← hA']
  have h1 : A' * V * (2 * c * x / 3) =
      (Real.exp (c * edgeL x) * A') * (V * Real.exp (-(c * edgeL x)) * (2 / 3 * c * x)) := by
    rw [Real.exp_neg]; have := Real.exp_pos (c * edgeL x); field_simp
  rw [h1]
  have h2 : (Real.exp (c * edgeL x) * A') * (V * Real.exp (-(c * edgeL x)) * (2 / 3 * c * x)) ≤
      (KG * √(c / x) * (1 / x) ^ p) * (C * √c * √x * (1 + x) ^ p) :=
    mul_le_mul hht hVb (by have := Real.exp_pos (-(c * edgeL x)); positivity) (by positivity)
  have e1 : √(c / x) * √x = √c := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hxpos.ne']
  have e1' : √c * √c = c := Real.mul_self_sqrt hcpos.le
  have h3 : (KG * √(c / x) * (1 / x) ^ p) * (C * √c * √x * (1 + x) ^ p) =
      KG * C * c * ((1 / x) * (1 + x)) ^ p := by
    calc (KG * √(c / x) * (1 / x) ^ p) * (C * √c * √x * (1 + x) ^ p)
        = KG * C * ((√(c / x) * √x) * √c) * ((1 / x) ^ p * (1 + x) ^ p) := by ring
      _ = KG * C * c * ((1 / x) * (1 + x)) ^ p := by rw [e1, e1', mul_pow]
  have h4 : ((1 / x) * (1 + x)) ^ p ≤ (1 + 2 / xiStar) ^ p := by
    refine pow_le_pow_left₀ (by positivity) ?_ p
    have h5 : 1 / x ≤ 2 / xiStar := by
      have := one_div_le_one_div_of_le (half_pos hξ) hx
      rwa [one_div_div] at this
    have h6 : (1 / x) * (1 + x) = 1 / x + 1 := by field_simp
    rw [h6]; linarith only [h5]
  calc (Real.exp (c * edgeL x) * A') * (V * Real.exp (-(c * edgeL x)) * (2 / 3 * c * x))
      ≤ (KG * √(c / x) * (1 / x) ^ p) * (C * √c * √x * (1 + x) ^ p) := h2
    _ = KG * C * c * ((1 / x) * (1 + x)) ^ p := h3
    _ ≤ KG * C * c * (1 + 2 / xiStar) ^ p := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = KG * C * (1 + 2 / xiStar) ^ p * c := by ring

/-! ### 3. The comb part of the window limit on `[-S, Φ_{N₁+1}]` and the full window limit -/

/-- Algebra helper for product of bumped `P_r` and base comb in the window:
`|R * P_r / q - s| ≤ η` and `|B / F - W| ≤ ε₁` with `|s| ≤ M_s`, `|W| ≤ B₀` give
`|(R * P_r) / q * (B / F) - s * W| ≤ (M_s + η) * ε₁ + η * B₀`. -/
lemma window_prod_arith {A B s W η ε₁ Ms B₀ : ℝ}
    (hA : |A - s| ≤ η) (hB : |B - W| ≤ ε₁) (hs : |s| ≤ Ms) (hW : |W| ≤ B₀)
    (hη : 0 ≤ η) (_hε : 0 ≤ ε₁) :
    |A * B - s * W| ≤ (Ms + η) * ε₁ + η * B₀ := by
  have hA_le : |A| ≤ Ms + η := by
    calc |A| = |s + (A - s)| := by ring_nf
      _ ≤ |s| + |A - s| := abs_add_le _ _
      _ ≤ Ms + η := add_le_add hs hA
  have e : A * B - s * W = A * (B - W) + (A - s) * W := by ring
  rw [e]
  calc |A * (B - W) + (A - s) * W|
      ≤ |A * (B - W)| + |(A - s) * W| := abs_add_le _ _
    _ = |A| * |B - W| + |A - s| * |W| := by rw [abs_mul, abs_mul]
    _ ≤ (Ms + η) * ε₁ + η * B₀ := add_le_add
        (mul_le_mul hA_le hB (abs_nonneg _) (by linarith only [abs_nonneg s, hs, hη]))
        (mul_le_mul hA hW (abs_nonneg _) hη)

/-- **The comb part of the window limit on `[-S, Φ_{N₁+1}]`** (`ut:Vac`, every weight):
`|F_{f,r}^{-1} h_r^{(p)}(t) V(t) (dt/dσ) - (C_*^{(f)} κ / κ^r) W_{f,r}(-κσ)| ≤ ε`,
uniformly on `σ ∈ [-S, Φ_{N₁+1}]`, `d ∈ 𝒦`, `N' ≥ f + n`. -/
theorem window_comb_FR (prob : FixedWeightProblem) (bd : BumpData) {f r n : ℕ} (hf : 1 ≤ f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm)
    {S : ℝ} (hS : 0 ≤ S) (n1 : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' → ∀ σ ∈ Icc (-S) (phiWKB (n1 + 1)),
      |(normF prob f r c)⁻¹ * (combProfile c (d.bumpComb bd c N') (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
          prob.cardyV (c / 12) (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
          ((2 * c * (xiStar + lambdaComb c * σ) / 3) * lambdaComb c)) -
        CStarF f * kappaAiry / kappaAiry ^ r * d.Wr (-kappaAiry * σ)| ≤ ε := by
  have hκ := kappaAiry_pos
  have hξ := xiStar_pos
  have hπ := Real.pi_pos
  set S' : ℝ := max S (phiWKB (n1 + 1)) with hS'
  have hS'0 : 0 ≤ S' := le_max_of_le_left hS
  obtain ⟨S₁, hS₁0, hS₁⟩ := hK.exists_sigmaP_bound
  set S_tot : ℝ := S' + S₁ with hStot
  have hStot0 : 0 ≤ S_tot := by positivity
  obtain ⟨CT, hCT0, hTev⟩ := tFacProd_window_bound r S_tot hStot0
  obtain ⟨B₀, hB₀, hBb⟩ := CompactCombFamily.tildeW_bound (toModifiedFamily hf hK hA) hS'0
  obtain ⟨_, C', hrat⟩ := re_profile_bump_FR (f := f) (r := r) (n := n) hf bd
  set Ms : ℝ := (2 * S_tot) ^ r with hMs
  have hMs0 : 0 ≤ Ms := by positivity
  set M_q : ℝ := CT * (2 * √2 / π) ^ r with hMq
  have hMq0 : 0 ≤ M_q := by positivity
  set C'' : ℝ := max C' 0 with hC''
  have hC''0 : 0 ≤ C'' := le_max_right _ _
  set η : ℝ := min 1 (ε / (2 * (B₀ + 1))) with hη
  have hηpos : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηB : η * B₀ ≤ ε / 2 := by
    have h1 : η ≤ ε / (2 * (B₀ + 1)) := min_le_right _ _
    have h2 : η * (2 * (B₀ + 1)) ≤ ε := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (B₀ + 1))).mp h1
    nlinarith only [h2, hηpos]
  set ε₁ : ℝ := ε / (2 * (Ms + 1)) with hε₁
  have hε₁pos : 0 < ε₁ := by positivity
  have hε₁M : (Ms + η) * ε₁ ≤ ε / 2 := by
    have h1 : (Ms + η) * ε₁ ≤ (Ms + 1) * ε₁ := mul_le_mul_of_nonneg_right (by linarith only [hη1]) hε₁pos.le
    have h2 : (Ms + 1) * ε₁ = ε / 2 := by rw [hε₁]; field_simp
    linarith only [h1, h2]
  obtain ⟨C₀, _, hWm⟩ := lemma_W_measure prob (toModifiedFamily hf hK hA) hS n1 ε₁ hε₁pos
  have hlam_M : ∀ᶠ c in atTop, M_q * lambdaComb c ≤ η / 2 := by
    have h := tendsto_lambdaComb_atTop.const_mul M_q; rw [mul_zero] at h
    exact h.eventually_le_const (half_pos hηpos)
  have hlam_r : ∀ᶠ c in atTop, S' * lambdaComb c ≤ bd.r := by
    have h := tendsto_lambdaComb_atTop.const_mul S'; rw [mul_zero] at h
    exact h.eventually_le_const bd.r_pos
  have hlam_S : ∀ᶠ c in atTop, S * lambdaComb c ≤ xiStar / 2 := by
    have h := tendsto_lambdaComb_atTop.const_mul S; rw [mul_zero] at h
    exact h.eventually_le_const (half_pos hξ)
  filter_upwards [hTev, hrat, eventually_ge_atTop C₀, hlam_M, hlam_r, hlam_S,
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * C'' * (Ms + 1) / η)]
    with c hTc hrc hc₀ hlM hlr hlS hc0 hcδ d hd N' hN' σ hσ
  have hlam := lambdaComb_pos' hc0
  have hσS' : |σ| ≤ S' := abs_le.2 ⟨by linarith only [hσ.1, le_max_left S (phiWKB (n1 + 1))],
    by linarith only [hσ.2, le_max_right S (phiWKB (n1 + 1))]⟩
  have hσStot : |σ| ≤ S_tot := hσS'.trans (by linarith only [hS₁0])
  have hσI' : σ ∈ Icc (-S') S' := abs_le.1 hσS'
  have hx : xiStar / 2 ≤ xiStar + lambdaComb c * σ := by
    have := mul_le_mul_of_nonneg_left hσ.1 hlam.le
    linarith only [this, hlS]
  have hx0 : 0 ≤ xiStar + lambdaComb c * σ := by linarith only [hx, hξ]
  have hxr : xiStar + lambdaComb c * σ ≤ xiStar + bd.r := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 hσS').2 hlam.le
    linarith only [this, hlr]
  have hFKpos : 0 < windowMeasureNormK prob f c := by
    rw [windowMeasureNormK_eq_FKc prob f hc0]; exact FKc_pos (qProb_pos prob) f hc0
  have hq₀pos : 0 < (π * lambdaComb c / (2 * √2)) ^ r := by positivity
  have hF := normF_eq_windowMeasureNormK prob f r hc0
  have hB := hWm hc₀ d.toModified (toModifiedFamily_mem hf hK hA hd) σ hσ
  simp only [] at hB
  have hWtb := hBb d.toModified (toModifiedFamily_mem hf hK hA hd) σ hσI'
  have hpStot : ∀ j : Fin r, |sigmaOfAiry (d.p j)| ≤ S_tot := fun j =>
    (hS₁ d hd j).trans (by linarith only [hS'0])
  set s_prod : ℝ := ∏ j : Fin r, (σ - sigmaOfAiry (d.p j)) with hsprod
  have hs_le : |s_prod| ≤ Ms := by
    rw [hsprod, Finset.abs_prod, hMs]
    calc ∏ j : Fin r, |σ - sigmaOfAiry (d.p j)|
        ≤ ∏ _j : Fin r, (2 * S_tot) := by
          gcongr with j _
          exact (abs_sub _ _).trans (by linarith only [hσStot, hpStot j])
      _ = (2 * S_tot) ^ r := by simp
  have hPdiff : |tFacProd c d.p (xiStar + lambdaComb c * σ) / (π * lambdaComb c / (2 * √2)) ^ r - s_prod| ≤
      η / 2 := by
    have hT := hTc σ hσStot d.p hpStot
    have heq : tFacProd c d.p (xiStar + lambdaComb c * σ) / (π * lambdaComb c / (2 * √2)) ^ r - s_prod =
        (tFacProd c d.p (xiStar + lambdaComb c * σ) - (π * lambdaComb c / (2 * √2)) ^ r * s_prod) /
          (π * lambdaComb c / (2 * √2)) ^ r := by field_simp
    rw [heq, abs_div, abs_of_pos hq₀pos, div_le_iff₀ hq₀pos]
    have hpow : M_q * lambdaComb c * (π * lambdaComb c / (2 * √2)) ^ r =
        CT * lambdaComb c ^ (r + 1) := by
      rw [hMq, pow_succ]
      have h1 : (2 * √2 / π) ^ r * (π * lambdaComb c / (2 * √2)) ^ r = lambdaComb c ^ r := by
        rw [← mul_pow]; congr 1; field_simp
      calc CT * (2 * √2 / π) ^ r * lambdaComb c * (π * lambdaComb c / (2 * √2)) ^ r
          = CT * ((2 * √2 / π) ^ r * (π * lambdaComb c / (2 * √2)) ^ r) * lambdaComb c := by ring
        _ = CT * lambdaComb c ^ r * lambdaComb c := by rw [h1]
        _ = CT * (lambdaComb c ^ r * lambdaComb c) := by ring
    calc |tFacProd c d.p (xiStar + lambdaComb c * σ) - (π * lambdaComb c / (2 * √2)) ^ r * s_prod|
        ≤ CT * lambdaComb c ^ (r + 1) := hT
      _ = M_q * lambdaComb c * (π * lambdaComb c / (2 * √2)) ^ r := hpow.symm
      _ ≤ (η / 2) * (π * lambdaComb c / (2 * √2)) ^ r := mul_le_mul_of_nonneg_right hlM hq₀pos.le
  obtain ⟨Rb, hR1, -, hRn, hRe⟩ := hrc d N' hN' (xiStar + lambdaComb c * σ) hx0
  have hRb_le : Rb - 1 ≤ C'' / c := by
    have h1 := hRn hxr
    have h2 : C' / c ≤ C'' / c := div_le_div_of_nonneg_right (le_max_left _ _) hc0.le
    linarith only [h1, h2]
  have hA_diff : |Rb * tFacProd c d.p (xiStar + lambdaComb c * σ) / (π * lambdaComb c / (2 * √2)) ^ r - s_prod| ≤
      η := by
    set A0 : ℝ := tFacProd c d.p (xiStar + lambdaComb c * σ) / (π * lambdaComb c / (2 * √2)) ^ r
    have hA0_le : |A0| ≤ Ms + 1 := by
      have h1 : |A0| ≤ |s_prod| + |A0 - s_prod| := by
        calc |A0| = |s_prod + (A0 - s_prod)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith only [h1, hs_le, hPdiff, hη1]
    have hsplit : Rb * tFacProd c d.p (xiStar + lambdaComb c * σ) / (π * lambdaComb c / (2 * √2)) ^ r - s_prod =
        (Rb - 1) * A0 + (A0 - s_prod) := by dsimp only [A0]; ring
    rw [hsplit]
    have hC_eta : (C'' / c) * (Ms + 1) ≤ η / 2 := by
      have h1 : 2 * C'' * (Ms + 1) ≤ η * c := by
        have := (div_le_iff₀ hηpos).mp hcδ
        linarith only [this]
      rw [div_mul_eq_mul_div, div_le_iff₀ hc0]
      linarith only [h1]
    calc |(Rb - 1) * A0 + (A0 - s_prod)|
        ≤ |(Rb - 1) * A0| + |A0 - s_prod| := abs_add_le _ _
      _ = (Rb - 1) * |A0| + |A0 - s_prod| := by rw [abs_mul, abs_of_nonneg (by linarith only [hR1])]
      _ ≤ (C'' / c) * (Ms + 1) + η / 2 := add_le_add
          (mul_le_mul hRb_le hA0_le (abs_nonneg _) (by positivity)) hPdiff
      _ ≤ η := by linarith only [hC_eta]
  have hprof : combProfile c (d.bumpComb bd c N') (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) =
      Rb * (tFacProd c d.p (xiStar + lambdaComb c * σ) *
        modifiedH0 f (f + n) d.toModified c (xiStar + lambdaComb c * σ)) := by
    rw [← fullComb_profile_eq d hc0 hx0]
    unfold combProfile combH0
    rw [xOf_comp hc0 hx0]
    exact hRe
  have hID := d.tildeW_toModified_Wr hf σ
  have hC_eq : CStarF f * kappaAiry / kappaAiry ^ r * d.Wr (-kappaAiry * σ) =
      s_prod * tildeW f d.toModified.sigmaFLim d.toModified.allSigmaLim d.toModified.allEpsLim σ := by
    rw [← hID, hsprod, mul_comm]
  rw [hprof, hC_eq, hF]
  have hrw : (windowMeasureNormK prob f c * (π * lambdaComb c / (2 * √2)) ^ r)⁻¹ *
      (Rb * (tFacProd c d.p (xiStar + lambdaComb c * σ) *
          modifiedH0 f (f + n) d.toModified c (xiStar + lambdaComb c * σ)) *
        prob.cardyV (c / 12) (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
        ((2 * c * (xiStar + lambdaComb c * σ) / 3) * lambdaComb c)) =
      (Rb * tFacProd c d.p (xiStar + lambdaComb c * σ) / (π * lambdaComb c / (2 * √2)) ^ r) *
        ((modifiedH0 f (f + n) d.toModified c (xiStar + lambdaComb c * σ) *
          prob.cardyV (c / 12) (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
          ((2 * c * (xiStar + lambdaComb c * σ) / 3) * lambdaComb c)) / windowMeasureNormK prob f c) := by
    field_simp
  rw [hrw]
  exact (window_prod_arith hA_diff hB hs_le hWtb hηpos.le hε₁pos.le).trans (by linarith only [hε₁M, hηB])

/-- **Locally uniform window limit (`ut:Vac` first display of `ut:fixed-transfer`)**:
for any `f ≥ 1, r ≥ 0` with `r + 2 ≤ 2 f`, compact family `𝒦` of admissible `FiniteRealDesign f r n`,
`R ≥ 0` and `ε > 0`, eventually `|F_{f,r}^{-1} Ψ_{g_w}(u) - C_{f,r} W_{f,r}(u)| ≤ ε`
for all `d ∈ 𝒦`, `N' ≥ f + n`, and `u ∈ [-R, R]`. -/
theorem window_limit_FR (prob : FixedWeightProblem) (bd : BumpData) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm)
    {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' → ∀ u ∈ Icc (-R) R,
      |(normF prob f r c)⁻¹ * psiAiry prob c (frBumpGN prob bd d c N') u - normC f r * d.Wr u| ≤ ε := by
  have hf := one_le_f_of_cond hfr
  have hγ := three_halves_le_gammaFR hfr
  have hκ := kappaAiry_pos
  have hξ := xiStar_pos
  set S : ℝ := R / kappaAiry with hSdef
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  obtain ⟨n1, hn1⟩ := (phiWKB_succ_tendsto.eventually_ge_atTop S).exists
  obtain ⟨K, hK0, hKev⟩ := hat_window_bound_FR prob bd hf hK hA
  have hFc := normFConst_pos prob f r
  have hexp_pos : (0 : ℝ) < 2 * gammaFR f r / 3 - 1 / 2 := by linarith only [hγ]
  have hhat_small : ∀ᶠ c in atTop,
      K * kTip ^ (-(2 / 3 : ℝ)) / (2 * kappaAiry * normFConst prob f r) *
        c ^ (-(2 * gammaFR f r / 3 - 1 / 2)) ≤ ε / 2 := by
    have h := (tendsto_rpow_neg_atTop hexp_pos).const_mul
      (K * kTip ^ (-(2 / 3 : ℝ)) / (2 * kappaAiry * normFConst prob f r))
    rw [mul_zero] at h
    exact h.eventually_le_const (half_pos hε)
  have hlam_S : ∀ᶠ c in atTop, S * lambdaComb c ≤ xiStar / 2 := by
    have h := tendsto_lambdaComb_atTop.const_mul S; rw [mul_zero] at h
    exact h.eventually_le_const (half_pos hξ)
  filter_upwards [window_comb_FR prob bd hf hK hA hS0 n1 (ε := kappaAiry * ε) (by positivity),
    hKev, hhat_small, hlam_S, eventually_gt_atTop (0 : ℝ)]
    with c hwc hKc hhs hlS hc0 d hd N' hN' u hu
  have hlam := lambdaComb_pos' hc0
  set σ : ℝ := -u / kappaAiry with hσ
  have hWu : -kappaAiry * σ = u := by rw [hσ]; field_simp
  have hσS : |σ| ≤ S := by
    rw [hσ, abs_div, abs_neg, abs_of_pos hκ, hSdef]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨hu.1, hu.2⟩) hκ.le
  have hσI : σ ∈ Icc (-S) (phiWKB (n1 + 1)) := ⟨(abs_le.1 hσS).1, (abs_le.1 hσS).2.trans hn1⟩
  have hx : xiStar / 2 ≤ xiStar + lambdaComb c * σ := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 hσS).1 hlam.le
    linarith only [this, hlS]
  have hx0 : 0 ≤ xiStar + lambdaComb c * σ := by linarith only [hx, hξ]
  have hFpos := normF_pos prob f r hc0
  have hpsi : psiAiry prob c (frBumpGN prob bd d c N') u =
      ((combProfile c (d.bumpComb bd c N') (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) -
          hankelTransform prob.w (combProfile c (d.bumpComb bd c N'))
            (c * (xiStar + lambdaComb c * σ) ^ 2 / 3)) / 2) *
        prob.cardyV (c / 12) (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
        (((2 * c * (xiStar + lambdaComb c * σ) / 3) * lambdaComb c) / kappaAiry) := by
    unfold frBumpGN
    rw [psiAiry_pairOdd_eq prob hc0 _ _ (u := u) (by rw [← hσ]; exact hx0), ← hσ]
  have hcomb_bd := hwc d hd N' hN' σ hσI
  rw [hWu] at hcomb_bd
  have hhat_bd : |(normF prob f r c)⁻¹ *
      (hankelTransform prob.w (combProfile c (d.bumpComb bd c N'))
          (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
        prob.cardyV (c / 12) (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
        (2 * c * (xiStar + lambdaComb c * σ) / 3) * lambdaComb c) / (2 * kappaAiry)| ≤ ε / 2 := by
    have hK' := hKc d hd N' hN' _ hx
    have hlam_eq : lambdaComb c = kTip ^ (-(2 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) := by
      unfold lambdaComb; exact Real.mul_rpow kTip_pos.le hc0.le
    have hpow_c : c * c ^ (-(2 / 3 : ℝ)) / c ^ (2 * gammaFR f r / 3 - 1 / 6) =
        c ^ (-(2 * gammaFR f r / 3 - 1 / 2)) := by
      calc c * c ^ (-(2 / 3 : ℝ)) / c ^ (2 * gammaFR f r / 3 - 1 / 6)
          = c ^ (1 : ℝ) * c ^ (-(2 / 3 : ℝ)) * c ^ (-(2 * gammaFR f r / 3 - 1 / 6)) := by
            rw [Real.rpow_one, div_eq_mul_inv, Real.rpow_neg hc0.le (2 * gammaFR f r / 3 - 1 / 6)]
        _ = c ^ (1 + -(2 / 3 : ℝ) + -(2 * gammaFR f r / 3 - 1 / 6)) := by
            rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]
        _ = c ^ (-(2 * gammaFR f r / 3 - 1 / 2)) := by congr 1; ring
    rw [abs_div, abs_of_pos (show 0 < 2 * kappaAiry by positivity),
      abs_mul, abs_of_pos (inv_pos.2 hFpos), abs_mul, abs_of_pos hlam]
    calc (normF prob f r c)⁻¹ *
            (|hankelTransform prob.w (combProfile c (d.bumpComb bd c N'))
                (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
              prob.cardyV (c / 12) (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
              (2 * c * (xiStar + lambdaComb c * σ) / 3)| * lambdaComb c) / (2 * kappaAiry)
        ≤ (normF prob f r c)⁻¹ * ((K * c) * lambdaComb c) / (2 * kappaAiry) := by gcongr
      _ = K * kTip ^ (-(2 / 3 : ℝ)) / (2 * kappaAiry * normFConst prob f r) *
            (c * c ^ (-(2 / 3 : ℝ)) / c ^ (2 * gammaFR f r / 3 - 1 / 6)) := by
          rw [normF_eq_const_mul prob f r hc0, hlam_eq]; field_simp
      _ = K * kTip ^ (-(2 / 3 : ℝ)) / (2 * kappaAiry * normFConst prob f r) *
            c ^ (-(2 * gammaFR f r / 3 - 1 / 2)) := by rw [hpow_c]
      _ ≤ ε / 2 := hhs
  have hsplit : (normF prob f r c)⁻¹ * psiAiry prob c (frBumpGN prob bd d c N') u - normC f r * d.Wr u =
      ((normF prob f r c)⁻¹ * (combProfile c (d.bumpComb bd c N') (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
          prob.cardyV (c / 12) (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
          ((2 * c * (xiStar + lambdaComb c * σ) / 3) * lambdaComb c)) -
        CStarF f * kappaAiry / kappaAiry ^ r * d.Wr u) / (2 * kappaAiry) -
      (normF prob f r c)⁻¹ *
        (hankelTransform prob.w (combProfile c (d.bumpComb bd c N'))
            (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
          prob.cardyV (c / 12) (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
          (2 * c * (xiStar + lambdaComb c * σ) / 3) * lambdaComb c) / (2 * kappaAiry) := by
    rw [hpsi]; unfold normC; field_simp; ring
  rw [hsplit]
  have h1 : |((normF prob f r c)⁻¹ * (combProfile c (d.bumpComb bd c N') (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
        prob.cardyV (c / 12) (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
        ((2 * c * (xiStar + lambdaComb c * σ) / 3) * lambdaComb c)) -
      CStarF f * kappaAiry / kappaAiry ^ r * d.Wr u) / (2 * kappaAiry)| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos (show 0 < 2 * kappaAiry by positivity),
      div_le_iff₀ (show 0 < 2 * kappaAiry by positivity)]
    linarith only [hcomb_bd]
  exact (abs_sub _ _).trans (by linarith only [h1, hhat_bd])

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.normF_eq_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normF_eq_const_mul

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.window_comb_FR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_comb_FR

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.window_limit_FR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_limit_FR

end FormalResearch.ModularBootstrap.Upper.FiniteReal
