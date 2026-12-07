module

public import FormalResearch.ModularBootstrap.TwoLevel.TwoZeroDict
public import FormalResearch.ModularBootstrap.Upper.Ramped.ProfileBound
public import FormalResearch.ModularBootstrap.Upper.Rigidity.Design

/-!
# General finite-real-factor designs (`upper_transfer.tex`, `ut:IIF`, `ut:I`, `ut:III`, `ut:Vac`, `ut:ideal`)

A *general finite-real-factor design* `d : FiniteRealDesign f r n` (`f ≥ 1`, `r ≥ 0`, `r + 2 ≤ 2 f`, so
`n_eff = f - 1/4 - r/2 ≥ 3/4` and `γ = 2f - 1/2 - r ≥ 3/2`) consists of:
* `r` extra real zeros `p : Fin r → ℝ` (entering the comb via `P_r(b) = ∏_{j} T_{χ(p_j)}(b)` and the Airy window via
  `∏_j (p_j - u)`);
* a terminal simple zero `q : ℝ` (the simple zero `u_f` of the index-`f` finite modification `B_D^{(f)}`, placed at
  `χ'_f = χ(q) = ξ_* - λ q / κ`);
* `n` modified conjugate pairs at sites `s : Fin n → ℝ` and half-widths `e : Fin n → ℝ` (at indices `f < k ≤ f + n`),
  with reference pairs (`u_k = u_k^W`, `ε_k = gap_k / 4`) for `k > f + n`.

The Airy window is `W_{f,r}(u) = W^{(f)}(u) ∏_{j=1}^r (p_j - u)`.  This module sets up the design type, its window
bounds (both pointwise and uniform on compact families via `airyWindowProd_bound_unif`), its quadrature, its
dictionary to `ModifiedCombData f (f + n)`, and the uniform Lemma R lower bound (`lemma_R_lower_unif`) on compact
families at arbitrary `f ≥ 1`.

All results are proved unconditionally.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.Upper.FiniteReal

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.TwoLevel

/-! ### 1. Exponents and Airy-to-comb coordinates -/

/-- Effective absent-charge exponent `n_eff = f - 1/4 - r/2` (`ut:IIF`). -/
noncomputable def nEff (f r : ℕ) : ℝ := (f : ℝ) - 1 / 4 - (r : ℝ) / 2

/-- Combined window decay exponent `γ = 2f - 1/2 - r = 2 n_eff` (`ut:I`, `ut:Vac`). -/
noncomputable def gammaFR (f r : ℕ) : ℝ := 2 * (f : ℝ) - 1 / 2 - (r : ℝ)

lemma gammaFR_eq_two_mul_nEff (f r : ℕ) : gammaFR f r = 2 * nEff f r := by
  unfold gammaFR nEff; ring

lemma three_quarters_le_nEff {f r : ℕ} (h : r + 2 ≤ 2 * f) : (3 / 4 : ℝ) ≤ nEff f r := by
  unfold nEff
  have hR : (r : ℝ) + 2 ≤ 2 * (f : ℝ) := by exact_mod_cast h
  linarith only [hR]

lemma three_halves_le_gammaFR {f r : ℕ} (h : r + 2 ≤ 2 * f) : (3 / 2 : ℝ) ≤ gammaFR f r := by
  rw [gammaFR_eq_two_mul_nEff]
  linarith only [three_quarters_le_nEff h]

lemma one_le_f_of_cond {f r : ℕ} (h : r + 2 ≤ 2 * f) : 1 ≤ f := by omega

/-- Scaled coordinate `σ(p) = -p / κ` corresponding to an Airy-window point `p`. -/
noncomputable def sigmaOfAiry (p : ℝ) : ℝ := -p / kappaAiry

/-- Comb coordinate `χ(p) = ξ_* - λ p / κ = ξ_* + λ σ(p)` (`ut:IIF`). -/
noncomputable def chiOfAiry (c p : ℝ) : ℝ := xiStar + lambdaComb c * sigmaOfAiry p

lemma chiOfAiry_eq (c p : ℝ) : chiOfAiry c p = xiStar - lambdaComb c * p / kappaAiry := by
  unfold chiOfAiry sigmaOfAiry; ring

/-! ### 2. The general `(f, r, n)` design structure -/

/-- A fixed design with index-`f` reference comb, `r` extra real factors, and `n` modified conjugate pairs
(`ut:IIF`, `ut:I`, `ut:III`, `ut:Vac`, `ut:ideal`). -/
structure FiniteRealDesign (f r n : ℕ) where
  p : Fin r → ℝ
  q : ℝ
  s : Fin n → ℝ
  e : Fin n → ℝ

namespace FiniteRealDesign

variable {f r n : ℕ}

/-- Parameter tuple for the compact-family topology. -/
def toTuple (d : FiniteRealDesign f r n) : (Fin r → ℝ) × ℝ × (Fin n → ℝ) × (Fin n → ℝ) :=
  (d.p, d.q, d.s, d.e)

/-- Admissibility for `ut:I`, `ut:III`, `ut:Vac`: every extra real zero lies strictly above `q = u_f`, and every
modified pair has positive half-width.  The real zeros `p_j` may be positive, and pair sites `s_i` are unrestricted. -/
def Adm (d : FiniteRealDesign f r n) : Prop :=
  (∀ j : Fin r, d.q < d.p j) ∧ (∀ i : Fin n, 0 < d.e i)

/-- Compact family of designs: its parameter tuple image is compact. -/
def IsCompactFamily (𝒦 : Set (FiniteRealDesign f r n)) : Prop := IsCompact (toTuple '' 𝒦)

lemma isCompactFamily_singleton (d : FiniteRealDesign f r n) : IsCompactFamily ({d} : Set (FiniteRealDesign f r n)) := by
  unfold IsCompactFamily
  rw [Set.image_singleton]
  exact isCompact_singleton

/-- The site `u_k` (`k > f` modified for `k ≤ f + n`, WKB reference otherwise). -/
noncomputable def site (d : FiniteRealDesign f r n) (k : ℕ) : ℝ :=
  if h : f + 1 ≤ k ∧ k ≤ f + n then d.s ⟨k - (f + 1), by omega⟩ else uWKB k

/-- The half-width `ε_k` (`k > f` modified for `k ≤ f + n`, `gap_k / 4` otherwise). -/
noncomputable def width (d : FiniteRealDesign f r n) (k : ℕ) : ℝ :=
  if h : f + 1 ≤ k ∧ k ≤ f + n then d.e ⟨k - (f + 1), by omega⟩ else (1 / 4) * gapWKB k

lemma site_eq (d : FiniteRealDesign f r n) {k : ℕ} (h : f + 1 ≤ k ∧ k ≤ f + n) :
    d.site k = d.s ⟨k - (f + 1), by omega⟩ := by
  unfold site; simp only [h, and_self, dite_true]

lemma width_eq (d : FiniteRealDesign f r n) {k : ℕ} (h : f + 1 ≤ k ∧ k ≤ f + n) :
    d.width k = d.e ⟨k - (f + 1), by omega⟩ := by
  unfold width; simp only [h, and_self, dite_true]

lemma site_of_gt (d : FiniteRealDesign f r n) {k : ℕ} (hk : f + n < k) : d.site k = uWKB k := by
  unfold site; simp only [show ¬(f + 1 ≤ k ∧ k ≤ f + n) from by omega, dite_false]

lemma width_of_gt (d : FiniteRealDesign f r n) {k : ℕ} (hk : f + n < k) :
    d.width k = (1 / 4) * gapWKB k := by
  unfold width; simp only [show ¬(f + 1 ≤ k ∧ k ≤ f + n) from by omega, dite_false]

lemma site_mem (d : FiniteRealDesign f r n) {k : ℕ} (h1 : f + 1 ≤ k) (h2 : k ≤ f + n) :
    ∃ i : Fin n, d.site k = d.s i ∧ d.width k = d.e i :=
  ⟨⟨k - (f + 1), by omega⟩, d.site_eq ⟨h1, h2⟩, d.width_eq ⟨h1, h2⟩⟩

lemma width_ne_zero (d : FiniteRealDesign f r n) (hd : d.Adm) {k : ℕ} (hk : f < k) :
    d.width k ≠ 0 := by
  unfold width
  split_ifs with h
  · exact (hd.2 _).ne'
  · have := gapWKB_pos (by omega : 1 ≤ k)
    positivity

lemma tail (d : FiniteRealDesign f r n) : AiryProdTailHypothesis f d.site d.width :=
  TwoZeroDesign.tail_of_reference (M := f + n) (fun _ hk => d.site_of_gt hk)
    (fun _ hk => d.width_of_gt hk)

/-! ### 3. The Airy window `W_{f,r}` and its uniform growth bound -/

/-- The base index-`f` Airy product `W^{(f)}(u)`. -/
noncomputable def P (d : FiniteRealDesign f r n) (u : ℂ) : ℂ :=
  airyWindowProd f d.q d.site d.width u

/-- The complex window `W_{f,r}(u) = W^{(f)}(u) ∏_{j=1}^r (p_j - u)` (`ut:Vac`). -/
noncomputable def W (d : FiniteRealDesign f r n) (u : ℂ) : ℂ :=
  d.P u * ∏ j : Fin r, ((d.p j : ℂ) - u)

/-- The real window `W_{f,r}` on `ℝ`. -/
noncomputable def Wr (d : FiniteRealDesign f r n) (u : ℝ) : ℝ := (d.W (u : ℂ)).re

lemma W_differentiable (hf : 1 ≤ f) (d : FiniteRealDesign f r n) : Differentiable ℂ d.W := by
  unfold W P
  exact (airyWindowProd_differentiable f hf d.q d.site d.width d.tail).mul (by fun_prop)

lemma norm_prod_sub_le (p : Fin r → ℝ) {R : ℝ} (hR : 0 ≤ R) (hp : ∀ j, |p j| ≤ R) (u : ℂ) :
    ‖∏ j : Fin r, ((p j : ℂ) - u)‖ ≤ (1 + R) ^ r * (1 + ‖u‖) ^ r := by
  rw [norm_prod, ← mul_pow]
  calc ∏ j : Fin r, ‖(p j : ℂ) - u‖
      ≤ ∏ _j : Fin r, ((1 + R) * (1 + ‖u‖)) := by
        gcongr with j _
        have h1 : ‖(p j : ℂ) - u‖ ≤ |p j| + ‖u‖ := by
          calc ‖(p j : ℂ) - u‖ ≤ ‖(p j : ℂ)‖ + ‖u‖ := norm_sub_le _ _
            _ = |p j| + ‖u‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        have hj := hp j
        have hu := norm_nonneg u
        nlinarith only [h1, hj, hR, hu]
    _ = ((1 + R) * (1 + ‖u‖)) ^ r := by simp

lemma W_bound (hf : 1 ≤ f) (d : FiniteRealDesign f r n) :
    ∃ C > 0, ∀ u : ℂ, ‖d.W u‖ ≤ C * (1 + ‖u‖) ^ (-gammaFR f r) * airyEnv u := by
  obtain ⟨C, hC, hbd⟩ := airyWindowProd_bound f hf d.q d.site d.width d.tail
  set R : ℝ := ∑ j : Fin r, |d.p j| with hRdef
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpR : ∀ j : Fin r, |d.p j| ≤ R := fun j =>
    Finset.single_le_sum (f := fun j => |d.p j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  refine ⟨C * (1 + R) ^ r, by positivity, fun u => ?_⟩
  have h1 := hbd u
  have h2 := norm_prod_sub_le d.p hR0 hpR u
  have hx : 0 < 1 + ‖u‖ := by positivity
  have hexp : (1 + ‖u‖) ^ (-gammaFR f r) =
      (1 + ‖u‖) ^ (-((2 * (f : ℝ) - 1 / 2))) * (1 + ‖u‖) ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]
    congr 1; unfold gammaFR; ring
  unfold W P
  rw [norm_mul, hexp]
  calc ‖airyWindowProd f d.q d.site d.width u‖ * ‖∏ j : Fin r, ((d.p j : ℂ) - u)‖
      ≤ (C * (1 + ‖u‖) ^ (-((2 * (f : ℝ) - 1 / 2))) * airyEnv u) *
          ((1 + R) ^ r * (1 + ‖u‖) ^ r) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by have := airyEnv_pos u; positivity)
    _ = C * (1 + R) ^ r * ((1 + ‖u‖) ^ (-((2 * (f : ℝ) - 1 / 2))) * (1 + ‖u‖) ^ r) * airyEnv u := by
        ring

lemma W_integrable (hfr : r + 2 ≤ 2 * f) (d : FiniteRealDesign f r n) :
    Integrable fun x : ℝ => d.W (x : ℂ) := by
  have hf := one_le_f_of_cond hfr
  obtain ⟨C, hC, hbd⟩ := d.W_bound hf
  have hγ : -gammaFR f r < -1 := by linarith only [three_halves_le_gammaFR hfr]
  exact airy_integrable_real (d.W_differentiable hf) hC.le hγ hbd

lemma W_hasSum (hfr : r + 2 ≤ 2 * f) (d : FiniteRealDesign f r n) :
    HasSum (fun m : ℕ => d.W (airyZero (m + 1) : ℂ) / (deriv airyAiC (airyZero (m + 1) : ℂ)) ^ 2)
      (∫ x : ℝ, d.W (x : ℂ)) := by
  have hf := one_le_f_of_cond hfr
  obtain ⟨C, hC, hbd⟩ := d.W_bound hf
  have hγ : -gammaFR f r < -1 := by linarith only [three_halves_le_gammaFR hfr]
  exact airy_quadrature (d.W_differentiable hf) hC.le hγ hbd

lemma Wr_eq_re_mul_prod (d : FiniteRealDesign f r n) (u : ℝ) :
    d.Wr u = (d.P (u : ℂ)).re * ∏ j : Fin r, (d.p j - u) := by
  unfold Wr W
  have hprod : (∏ j : Fin r, ((d.p j : ℂ) - (u : ℂ))) = (((∏ j : Fin r, (d.p j - u)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hprod, mul_comm, Complex.re_ofReal_mul, mul_comm]

lemma Wr_eq (d : FiniteRealDesign f r n) (hd : d.Adm) (u : ℝ) :
    ∃ S : ℝ, 0 < S ∧ d.Wr u = (-(u - d.q)) * (∏ j : Fin r, (d.p j - u)) * S := by
  obtain ⟨S, hS, h⟩ := airyWindowProd_eq_neg_mul_pos d.q d.tail
    (fun k hk => d.width_ne_zero hd hk) u
  refine ⟨S, hS, ?_⟩
  rw [d.Wr_eq_re_mul_prod u]
  unfold P
  rw [h, Complex.ofReal_re]
  ring

lemma continuous_Wr (hf : 1 ≤ f) (d : FiniteRealDesign f r n) : Continuous d.Wr :=
  Complex.continuous_re.comp ((d.W_differentiable hf).continuous.comp Complex.continuous_ofReal)

lemma integrable_Wr (hfr : r + 2 ≤ 2 * f) (d : FiniteRealDesign f r n) : Integrable d.Wr :=
  (d.W_integrable hfr).re

lemma Wr_hasSum (hfr : r + 2 ≤ 2 * f) (d : FiniteRealDesign f r n) :
    HasSum (fun i : ℕ => d.Wr (airyNode i) * airyNodeWeight i) (∫ u, d.Wr u) := by
  have h1 := Complex.reCLM.hasSum (d.W_hasSum hfr)
  have hr : (∫ u, d.Wr u) = ∫ x : ℝ, (d.W (x : ℂ)).re := rfl
  rw [hr]
  have h3 : ∫ x : ℝ, (d.W (x : ℂ)).re = (∫ x : ℝ, d.W (x : ℂ)).re := by
    simpa using integral_re (d.W_integrable hfr)
  have h2 : Complex.reCLM (∫ x : ℝ, d.W (x : ℂ)) = ∫ x : ℝ, (d.W (x : ℂ)).re := by
    simp only [Complex.reCLM_apply]; exact h3.symm
  rw [h2] at h1
  convert h1 using 2 with i
  have hd : deriv airyAiC (airyZero (i + 1) : ℂ) = (airyAi' (airyZero (i + 1)) : ℂ) :=
    deriv_airyAiC_ofReal _
  have hnode : airyNode i = airyZero (i + 1) := rfl
  simp only [Complex.reCLM_apply, airyNodeWeight, hnode, Wr]
  rw [hd, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  ring

lemma Wr_pos_of_lt (d : FiniteRealDesign f r n) (hd : d.Adm) {u : ℝ} (hu : u < d.q) :
    0 < d.Wr u := by
  obtain ⟨S, hS, h⟩ := d.Wr_eq hd u
  rw [h]
  have h1 : 0 < -(u - d.q) := by linarith only [hu]
  have h2 : 0 < ∏ j : Fin r, (d.p j - u) := Finset.prod_pos fun j _ => by linarith only [hd.1 j, hu]
  positivity

lemma Wr_nonneg_of_le (d : FiniteRealDesign f r n) (hd : d.Adm) {u : ℝ} (hu : u ≤ d.q) :
    0 ≤ d.Wr u := by
  rcases hu.lt_or_eq with h | h
  · exact (d.Wr_pos_of_lt hd h).le
  · obtain ⟨S, _, e⟩ := d.Wr_eq hd u
    rw [e, h]; simp

/-! ### 4. Uniform bounds on compact families -/

lemma IsCompactFamily.exists_bound {𝒦 : Set (FiniteRealDesign f r n)} (h : IsCompactFamily 𝒦) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ d ∈ 𝒦, (∀ j, |d.p j| ≤ R) ∧ |d.q| ≤ R ∧
      ∀ i, |d.s i| ≤ R ∧ |d.e i| ≤ R := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h.isBounded
  refine ⟨max C 0, le_max_right _ _, fun d hd => ?_⟩
  have h1 : ‖toTuple d‖ ≤ C := hC _ ⟨d, hd, rfl⟩
  have h2 : C ≤ max C 0 := le_max_left _ _
  have ht : toTuple d = (d.p, d.q, d.s, d.e) := rfl
  rw [ht] at h1
  have hp : ∀ j, ‖d.p j‖ ≤ ‖(d.p, d.q, d.s, d.e)‖ := fun j =>
    (norm_le_pi_norm d.p j).trans (norm_fst_le (d.p, d.q, d.s, d.e))
  have hq : ‖d.q‖ ≤ ‖(d.p, d.q, d.s, d.e)‖ :=
    (norm_fst_le (d.q, d.s, d.e)).trans (norm_snd_le (d.p, d.q, d.s, d.e))
  have hs : ∀ i, ‖d.s i‖ ≤ ‖(d.p, d.q, d.s, d.e)‖ := fun i =>
    (norm_le_pi_norm d.s i).trans ((norm_fst_le (d.s, d.e)).trans
      ((norm_snd_le (d.q, d.s, d.e)).trans (norm_snd_le (d.p, d.q, d.s, d.e))))
  have he : ∀ i, ‖d.e i‖ ≤ ‖(d.p, d.q, d.s, d.e)‖ := fun i =>
    (norm_le_pi_norm d.e i).trans ((norm_snd_le (d.s, d.e)).trans
      ((norm_snd_le (d.q, d.s, d.e)).trans (norm_snd_le (d.p, d.q, d.s, d.e))))
  refine ⟨fun j => ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [← Real.norm_eq_abs]; linarith only [hp j, h1, h2]
  · rw [← Real.norm_eq_abs]; linarith only [hq, h1, h2]
  · rw [← Real.norm_eq_abs]; linarith only [hs i, h1, h2]
  · rw [← Real.norm_eq_abs]; linarith only [he i, h1, h2]

/-- A compact family of admissible designs has uniform positive separation `p_j - q ≥ c₀` and positive pair widths
`e_i ≥ c₀`. -/
lemma IsCompactFamily.exists_margins {𝒦 : Set (FiniteRealDesign f r n)} (h : IsCompactFamily 𝒦)
    (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ d ∈ 𝒦, (∀ j : Fin r, c₀ ≤ d.p j - d.q) ∧ ∀ i : Fin n, c₀ ≤ d.e i := by
  set H : (Fin r → ℝ) × ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun t =>
    (∑ j : Fin r, (t.1 j - t.2.1)⁻¹) + ∑ i : Fin n, (t.2.2.2 i)⁻¹ with hH
  have hS : ∀ t ∈ toTuple '' 𝒦, (∀ j, 0 < t.1 j - t.2.1) ∧ ∀ i, 0 < t.2.2.2 i := by
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨h1, h2⟩ := hA d hd
    exact ⟨fun j => by simp only [toTuple]; linarith only [h1 j], h2⟩
  have hcont : ContinuousOn H (toTuple '' 𝒦) := by
    refine (continuousOn_finsetSum _ fun j _ => ContinuousOn.inv₀ (by fun_prop)
      fun t ht => (hS t ht).1 j |>.ne').add
      (continuousOn_finsetSum _ fun i _ => ContinuousOn.inv₀ (by fun_prop)
        fun t ht => (hS t ht).2 i |>.ne')
  obtain ⟨B, hB⟩ := h.exists_bound_of_continuousOn hcont
  have hB1 : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / max B 1, by positivity, fun d hd => ?_⟩
  have hmem : toTuple d ∈ toTuple '' 𝒦 := ⟨d, hd, rfl⟩
  obtain ⟨p1, p2⟩ := hS _ hmem
  have hHle : H (toTuple d) ≤ max B 1 :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB _ hmem).trans (le_max_left _ _))
  have hsum1 : 0 ≤ ∑ j : Fin r, ((toTuple d).1 j - (toTuple d).2.1)⁻¹ :=
    Finset.sum_nonneg fun j _ => inv_nonneg.2 (p1 j).le
  have hsum2 : 0 ≤ ∑ i : Fin n, ((toTuple d).2.2.2 i)⁻¹ :=
    Finset.sum_nonneg fun i _ => inv_nonneg.2 (p2 i).le
  have hinv : ∀ x : ℝ, 0 < x → x⁻¹ ≤ max B 1 → 1 / max B 1 ≤ x := fun x hx hle => by
    rw [div_le_iff₀ hB1]
    have := mul_le_mul_of_nonneg_left hle hx.le
    rw [mul_inv_cancel₀ hx.ne'] at this
    linarith only [this]
  refine ⟨fun j => hinv _ (p1 j) ?_, fun i => hinv _ (p2 i) ?_⟩
  · show (d.toTuple.1 j - d.toTuple.2.1)⁻¹ ≤ max B 1
    have hj := Finset.single_le_sum (f := fun j => ((toTuple d).1 j - (toTuple d).2.1)⁻¹)
      (fun j _ => inv_nonneg.2 (p1 j).le) (Finset.mem_univ j)
    simp only [hH] at hHle
    linarith only [hj, hsum2, hHle]
  · show (d.toTuple.2.2.2 i)⁻¹ ≤ max B 1
    have hi := Finset.single_le_sum (f := fun i => ((toTuple d).2.2.2 i)⁻¹)
      (fun i _ => inv_nonneg.2 (p2 i).le) (Finset.mem_univ i)
    simp only [hH] at hHle
    linarith only [hi, hsum1, hHle]

/-- Uniform `ProfHyp` constant for a compact family of admissible designs. -/
lemma IsCompactFamily.exists_profHyp {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦)
    (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ C₀ > 0, ∀ d ∈ 𝒦, ProfHyp C₀ d.site d.width := by
  obtain ⟨R, hR0, hRb⟩ := hK.exists_bound
  obtain ⟨C_Z, hC_Z, hZ⟩ := deltaWKB_le_exists
  set C₁ : ℝ := (2 / 3 : ℝ) * kappaAiry * (4 / 3 : ℝ) ^ (1 / 3 : ℝ)
  have hC₁ : 0 < C₁ := by have := kappaAiry_pos; positivity
  set B : ℝ := ∑ k ∈ Finset.Icc 2 (f + n),
    ((R + |airyZero k|) * (k : ℝ) ^ (4 / 3 : ℝ) + R * (k : ℝ) ^ (1 / 3 : ℝ))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => by positivity
  refine ⟨C_Z + C₁ + B + 1, by positivity, fun d hd k hk2 => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : 1 ≤ k := by omega
  have hp43 : 0 < (k : ℝ) ^ (-(4 / 3 : ℝ)) := Real.rpow_pos_of_pos hk0 _
  have hp13 : 0 < (k : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hk0 _
  by_cases hmod : f + 1 ≤ k ∧ k ≤ f + n
  · obtain ⟨i, hi1, hi2⟩ := d.site_mem hmod.1 hmod.2
    obtain ⟨_, _, hse⟩ := hRb d hd
    have hkr : k ∈ Finset.Icc 2 (f + n) := Finset.mem_Icc.2 ⟨hk2, hmod.2⟩
    have hle := Finset.single_le_sum
      (f := fun k => (R + |airyZero k|) * (k : ℝ) ^ (4 / 3 : ℝ) + R * (k : ℝ) ^ (1 / 3 : ℝ))
      (fun j _ => by positivity) hkr
    have e43 : (k : ℝ) ^ (4 / 3 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add hk0]; simp
    have e13 : (k : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add hk0]; simp
    have hsB : |d.site k - airyZero k| ≤ R + |airyZero k| := by
      rw [hi1]; exact (abs_sub _ _).trans (add_le_add (hse i).1 le_rfl)
    have hepos : 0 ≤ d.width k := by rw [hi2]; exact ((hA d hd).2 i).le
    have heR : d.width k ≤ R := by
      rw [hi2]; exact (le_abs_self _).trans (hse i).2
    refine ⟨?_, hepos, ?_⟩
    · calc |d.site k - airyZero k|
          = (|d.site k - airyZero k| * (k : ℝ) ^ (4 / 3 : ℝ)) * (k : ℝ) ^ (-(4 / 3 : ℝ)) := by
            rw [mul_assoc, e43, mul_one]
        _ ≤ ((R + |airyZero k|) * (k : ℝ) ^ (4 / 3 : ℝ)) * (k : ℝ) ^ (-(4 / 3 : ℝ)) := by gcongr
        _ ≤ B * (k : ℝ) ^ (-(4 / 3 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ hp43.le
            have : 0 ≤ R * (k : ℝ) ^ (1 / 3 : ℝ) := by positivity
            linarith only [hle, this]
        _ ≤ (C_Z + C₁ + B + 1) * (k : ℝ) ^ (-(4 / 3 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ hp43.le; linarith only [hC_Z, hC₁]
    · calc d.width k
          = (d.width k * (k : ℝ) ^ (1 / 3 : ℝ)) * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
            rw [mul_assoc, e13, mul_one]
        _ ≤ (R * (k : ℝ) ^ (1 / 3 : ℝ)) * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by gcongr
        _ ≤ B * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ hp13.le
            have : 0 ≤ (R + |airyZero k|) * (k : ℝ) ^ (4 / 3 : ℝ) := by positivity
            linarith only [hle, this]
        _ ≤ (C_Z + C₁ + B + 1) * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ hp13.le; linarith only [hC_Z, hC₁]
  · have hs : d.site k = uWKB k := by unfold site; simp only [hmod, dite_false]
    have hw : d.width k = (1 / 4) * gapWKB k := by unfold width; simp only [hmod, dite_false]
    rw [hs, hw]
    have hZk := hZ k hk1
    unfold deltaWKB at hZk
    rw [abs_sub_comm] at hZk
    have hgap := gapWKB_le_mul_rpow hk1
    have hgp := (gapWKB_pos hk1).le
    refine ⟨?_, by positivity, ?_⟩
    · exact hZk.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₁, hB0]) hp43.le)
    · calc (1 / 4) * gapWKB k ≤ C₁ * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
            have : 0 ≤ gapWKB k := hgp
            dsimp only [C₁]
            linarith only [hgap, this]
        _ ≤ (C_Z + C₁ + B + 1) * (k : ℝ) ^ (-(1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC_Z, hB0]) hp13.le

/-- **Uniform entire-plane growth bound on a compact family** (`ut:Vac` proof, via `airyWindowProd_bound_unif`):
`‖W_{f,r}(u)‖ ≤ C (1 + ‖u‖)^{-γ} e(u)` for all `d ∈ 𝒦` and `u ∈ ℂ`. -/
theorem IsCompactFamily.W_bound_unif (hf : 1 ≤ f) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ C > 0, ∀ d ∈ 𝒦, ∀ u : ℂ, ‖d.W u‖ ≤ C * (1 + ‖u‖) ^ (-gammaFR f r) * airyEnv u := by
  obtain ⟨R, hR0, hRb⟩ := hK.exists_bound
  obtain ⟨C₀, hC₀, hProf⟩ := hK.exists_profHyp hA
  obtain ⟨C₁, hC₁, hbd⟩ := airyWindowProd_bound_unif f hf hC₀ hR0
  refine ⟨C₁ * (1 + R) ^ r, by positivity, fun d hd u => ?_⟩
  obtain ⟨hp, hq, _⟩ := hRb d hd
  have h1 := hbd d.q hq d.site d.width (hProf d hd) u
  have h2 := norm_prod_sub_le d.p hR0 hp u
  have hx : 0 < 1 + ‖u‖ := by positivity
  have hexp : (1 + ‖u‖) ^ (-gammaFR f r) =
      (1 + ‖u‖) ^ (-((2 * (f : ℝ) - 1 / 2))) * (1 + ‖u‖) ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]
    congr 1; unfold gammaFR; ring
  unfold W P
  rw [norm_mul, hexp]
  calc ‖airyWindowProd f d.q d.site d.width u‖ * ‖∏ j : Fin r, ((d.p j : ℂ) - u)‖
      ≤ (C₁ * (1 + ‖u‖) ^ (-((2 * (f : ℝ) - 1 / 2))) * airyEnv u) *
          ((1 + R) ^ r * (1 + ‖u‖) ^ r) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by have := airyEnv_pos u; positivity)
    _ = C₁ * (1 + R) ^ r * ((1 + ‖u‖) ^ (-((2 * (f : ℝ) - 1 / 2))) * (1 + ‖u‖) ^ r) * airyEnv u := by
        ring

/-! ### 5. Dictionary to `ModifiedCombData f (f + n)` and `designComb` -/

/-- The scaled terminal zero `σ_f = -q / κ`. -/
noncomputable def sigmaF (d : FiniteRealDesign f r n) : ℝ := sigmaOfAiry d.q

/-- The scaled pair site `σ_k = -u_k / κ`. -/
noncomputable def sigmaSite (d : FiniteRealDesign f r n) (k : ℕ) : ℝ := -d.site k / kappaAiry

/-- The scaled pair half-width `ε̂_k = ε_k / κ`. -/
noncomputable def epsHatSite (d : FiniteRealDesign f r n) (k : ℕ) : ℝ := d.width k / kappaAiry

/-- Full scaled sequence: `σ_f = -q/κ`, `σ_k = -u_k/κ` otherwise. -/
noncomputable def sigmaSeq (d : FiniteRealDesign f r n) (k : ℕ) : ℝ :=
  if k = f then d.sigmaF else d.sigmaSite k

/-- The base comb `B_D^{(f)}` as `ModifiedCombData f (f + n)`. -/
noncomputable def toModified (d : FiniteRealDesign f r n) : ModifiedCombData f (f + n) where
  sigmaF _ := d.sigmaF
  sigmaK _ k := d.sigmaSite k
  epsHat _ k := d.epsHatSite k
  eta0 := 1 / 4
  sigmaFLim := d.sigmaF
  sigmaKLim k := d.sigmaSite k
  epsHatLim k := d.epsHatSite k

lemma toModified_eta0_nonneg (d : FiniteRealDesign f r n) : 0 ≤ d.toModified.eta0 := by
  show (0 : ℝ) ≤ 1 / 4; norm_num

lemma toModified_eta0_le (d : FiniteRealDesign f r n) : d.toModified.eta0 ≤ 1 / 4 := le_rfl

lemma toModified_allSigmaLim (d : FiniteRealDesign f r n) {k : ℕ} (_hk : f < k) :
    -kappaAiry * d.toModified.allSigmaLim k = d.site k := by
  have hκ := kappaAiry_pos
  unfold ModifiedCombData.allSigmaLim
  by_cases hkN : k ≤ f + n
  · simp only [hkN, ↓reduceIte]
    show -kappaAiry * (-d.site k / kappaAiry) = d.site k
    field_simp
  · simp only [hkN, ↓reduceIte]
    rw [d.site_of_gt (by omega)]
    rfl

lemma toModified_allEpsLim (d : FiniteRealDesign f r n) {k : ℕ} (_hk : f < k) :
    kappaAiry * d.toModified.allEpsLim k = d.width k := by
  have hκ := kappaAiry_pos
  unfold ModifiedCombData.allEpsLim
  by_cases hkN : k ≤ f + n
  · simp only [hkN, ↓reduceIte]
    show kappaAiry * (d.width k / kappaAiry) = d.width k
    field_simp
  · simp only [hkN, ↓reduceIte]
    rw [d.width_of_gt (by omega)]
    show kappaAiry * (1 / 4 * (phiWKB (k + 1) - phiWKB k)) = 1 / 4 * gapWKB k
    unfold gapWKB uWKB
    ring

lemma toModified_sigmaFLim (d : FiniteRealDesign f r n) :
    -kappaAiry * d.toModified.sigmaFLim = d.q := by
  have hκ := kappaAiry_pos
  show -kappaAiry * (-d.q / kappaAiry) = d.q
  field_simp

lemma airyWindowProd_toModified (d : FiniteRealDesign f r n) (u : ℂ) :
    airyWindowProd f (-kappaAiry * d.toModified.sigmaFLim)
      (fun k => -kappaAiry * d.toModified.allSigmaLim k)
      (fun k => kappaAiry * d.toModified.allEpsLim k) u = d.P u := by
  rw [d.toModified_sigmaFLim]
  exact airyWindowProd_congr (fun k hk => d.toModified_allSigmaLim hk)
    (fun k hk => d.toModified_allEpsLim hk) u

/-- **`ut:ID` at general `f ≥ 1` for the base design comb**:
`W̃^{±(f)}(σ) = C_*^{(f)} κ Re W^{(f)}(-κσ)`. -/
theorem tildeW_toModified (hf : 1 ≤ f) (d : FiniteRealDesign f r n) (σ : ℝ) :
    tildeW f d.toModified.sigmaFLim d.toModified.allSigmaLim d.toModified.allEpsLim σ =
      CStarF f * kappaAiry * (d.P ((-kappaAiry * σ : ℝ) : ℂ)).re := by
  rw [lemma_ID_modified f (f + n) hf (Nat.le_add_right f n) d.toModified
    d.toModified_eta0_nonneg d.toModified_eta0_le σ, airyWindowProd_toModified]

/-- **`ut:ID` with the `r` real factors**:
`W̃^{±(f)}(σ) ∏_{j=1}^r (σ - σ(p_j)) = (C_*^{(f)} / κ^{r-1}) W_{f,r}(-κσ)`. -/
theorem tildeW_toModified_Wr (hf : 1 ≤ f) (d : FiniteRealDesign f r n) (σ : ℝ) :
    tildeW f d.toModified.sigmaFLim d.toModified.allSigmaLim d.toModified.allEpsLim σ *
        (∏ j : Fin r, (σ - sigmaOfAiry (d.p j))) =
      CStarF f * kappaAiry / kappaAiry ^ r * d.Wr (-kappaAiry * σ) := by
  have hκ := kappaAiry_pos
  rw [d.tildeW_toModified hf σ, d.Wr_eq_re_mul_prod (-kappaAiry * σ)]
  have hprod : ∏ j : Fin r, (σ - sigmaOfAiry (d.p j)) =
      (∏ j : Fin r, (d.p j - (-kappaAiry * σ))) / kappaAiry ^ r := by
    have hterm : ∀ j : Fin r, σ - sigmaOfAiry (d.p j) = (d.p j - (-kappaAiry * σ)) / kappaAiry :=
      fun j => by unfold sigmaOfAiry; field_simp; ring
    simp_rw [hterm]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  ring

lemma toModified_bounds (d : FiniteRealDesign f r n) (hd : d.Adm) {R : ℝ}
    (hq : |d.q| ≤ R) (hse : ∀ i, |d.s i| ≤ R ∧ |d.e i| ≤ R) :
    |d.sigmaF| ≤ R / kappaAiry + 1 ∧ ∀ k ∈ Finset.Icc (f + 1) (f + n),
      |d.sigmaSite k| ≤ R / kappaAiry + 1 ∧ 0 ≤ d.epsHatSite k ∧
        d.epsHatSite k ≤ R / kappaAiry + 1 := by
  have hκ := kappaAiry_pos
  have hdiv : ∀ x : ℝ, |x| ≤ R → |x| / kappaAiry ≤ R / kappaAiry + 1 := fun x hx =>
    (div_le_div_of_nonneg_right hx hκ.le).trans (by linarith only)
  refine ⟨?_, fun k hk => ?_⟩
  · show |-d.q / kappaAiry| ≤ _
    rw [abs_div, abs_neg, abs_of_pos hκ]
    exact hdiv _ hq
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    obtain ⟨i, hi1, hi2⟩ := d.site_mem h1 h2
    refine ⟨?_, ?_, ?_⟩
    · show |-d.site k / kappaAiry| ≤ _
      rw [abs_div, abs_neg, abs_of_pos hκ, hi1]
      exact hdiv _ (hse i).1
    · show 0 ≤ d.width k / kappaAiry
      rw [hi2]; exact (div_pos (hd.2 i) hκ).le
    · show d.width k / kappaAiry ≤ _
      rw [hi2]
      have := hdiv _ (hse i).2
      rwa [abs_of_pos (hd.2 i)] at this

/-- A compact family of admissible designs as a `CompactCombFamily f (f + n)`. -/
noncomputable def toModifiedFamily (hf : 1 ≤ f) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) : CompactCombFamily f (f + n) where
  members := toModified '' 𝒦
  hf := hf
  hN := Nat.le_add_right f n
  M := (IsCompactFamily.exists_bound hK).choose / kappaAiry + 1
  hM := by
    have := (IsCompactFamily.exists_bound hK).choose_spec.1
    have := kappaAiry_pos
    positivity
  eta0_bounds := by
    rintro _ ⟨d, _, rfl⟩
    exact ⟨d.toModified_eta0_nonneg, d.toModified_eta0_le⟩
  finite_bounds := by
    rintro _ ⟨d, hd, rfl⟩ c' _
    obtain ⟨_, hq, hse⟩ := (IsCompactFamily.exists_bound hK).choose_spec.2 d hd
    exact d.toModified_bounds (hA d hd) hq hse
  lim_bounds := by
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨_, hq, hse⟩ := (IsCompactFamily.exists_bound hK).choose_spec.2 d hd
    exact d.toModified_bounds (hA d hd) hq hse
  uniform_tendsto := by
    intro ε hε
    refine ⟨1, one_pos, fun _ d hd => ?_⟩
    rcases hd with ⟨d, _, rfl⟩
    simp [toModified, hε.le]

lemma toModifiedFamily_mem (hf : 1 ≤ f) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) {d : FiniteRealDesign f r n} (hd : d ∈ 𝒦) :
    d.toModified ∈ (toModifiedFamily hf hK hA).members := ⟨d, hd, rfl⟩

/-- The base design comb `B_D^{(f)}`. -/
noncomputable def comb (d : FiniteRealDesign f r n) (c' : ℝ) (b : ℂ) : ℂ :=
  designComb c' f (f + n) (1 / 4) d.sigmaSeq (fun k => lambdaComb c' * d.epsHatSite k) b

lemma comb_eq_modifiedCombB (d : FiniteRealDesign f r n) (c' : ℝ) (z : ℂ) :
    d.comb c' z = modifiedCombB f (f + n) d.toModified c' z := by
  unfold comb designComb modifiedCombB
  have hprod : (∏ i ∈ Finset.range (f + n - f), pairT (designSite c' d.sigmaSeq (f + 1 + i))
        (lambdaComb c' * d.epsHatSite (f + 1 + i)) z) =
      ∏ k ∈ Finset.Icc (f + 1) (f + n),
        blaschkeT (((xiStar + lambdaComb c' * d.toModified.sigmaK c' k : ℝ) : ℂ) +
          ((lambdaComb c' * d.toModified.epsHat c' k : ℝ) : ℂ) * Complex.I) z *
        blaschkeT (((xiStar + lambdaComb c' * d.toModified.sigmaK c' k : ℝ) : ℂ) -
          ((lambdaComb c' * d.toModified.epsHat c' k : ℝ) : ℂ) * Complex.I) z := by
    have hIcc : Finset.Icc (f + 1) (f + n) = Finset.Ico (f + 1) (f + n + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Finset.prod_Ico_eq_prod_range]
    have hlen : f + n + 1 - (f + 1) = f + n - f := by omega
    rw [hlen]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold pairT designSite sigmaSeq
    simp only [show f + 1 + i ≠ f by omega, ↓reduceIte]
    rfl
  rw [hprod]
  have hf0 : designSite c' d.sigmaSeq f = xiStar + lambdaComb c' * d.toModified.sigmaF c' := by
    unfold designSite sigmaSeq toModified; simp
  rw [hf0]
  rfl

lemma toModified_posLimitWidths (d : FiniteRealDesign f r n) (hd : d.Adm) :
    PosLimitWidths d.toModified := fun k hk h0 => by
  have h := d.toModified_allEpsLim hk
  rw [h0, mul_zero] at h
  exact d.width_ne_zero hd hk h.symm

/-- Uniform bounds on `σ_k`, `ε̂_k` for the base comb of a compact family. -/
lemma IsCompactFamily.exists_comb_bounds {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ M E : ℝ, 0 ≤ M ∧ 0 ≤ E ∧ ∀ d ∈ 𝒦,
      (∀ k, f ≤ k → k ≤ f + n → |d.sigmaSeq k| ≤ M) ∧
      ∀ k, f < k → k ≤ f + n → 0 ≤ d.epsHatSite k ∧ d.epsHatSite k ≤ E := by
  obtain ⟨R, hR0, hRb⟩ := hK.exists_bound
  have hκ := kappaAiry_pos
  refine ⟨R / kappaAiry + 1, R / kappaAiry + 1, by positivity, by positivity, fun d hd => ?_⟩
  obtain ⟨_, hq, hse⟩ := hRb d hd
  obtain ⟨h1, h2⟩ := d.toModified_bounds (hA d hd) hq hse
  refine ⟨fun k hfk hkN => ?_, fun k hfk hkN => ?_⟩
  · unfold sigmaSeq
    split_ifs with h
    · exact h1
    · exact (h2 k (Finset.mem_Icc.2 ⟨by omega, hkN⟩)).1
  · exact (h2 k (Finset.mem_Icc.2 ⟨by omega, hkN⟩)).2

lemma comb_family_bounds {d : FiniteRealDesign f r n} {M E c' : ℝ} (hl : 0 < lambdaComb c')
    (h : (∀ k, f ≤ k → k ≤ f + n → |d.sigmaSeq k| ≤ M) ∧
      ∀ k, f < k → k ≤ f + n → 0 ≤ d.epsHatSite k ∧ d.epsHatSite k ≤ E) :
    (∀ k, f ≤ k → k ≤ f + n → |d.sigmaSeq k| ≤ M) ∧
    ∀ k, f < k → k ≤ f + n → 0 ≤ lambdaComb c' * d.epsHatSite k ∧
      lambdaComb c' * d.epsHatSite k ≤ E * lambdaComb c' :=
  ⟨h.1, fun k h1 h2 => ⟨mul_nonneg hl.le (h.2 k h1 h2).1, by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (h.2 k h1 h2).2 hl.le⟩⟩

lemma IsCompactFamily.exists_sigmaP_bound {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ d ∈ 𝒦, ∀ j : Fin r, |sigmaOfAiry (d.p j)| ≤ S := by
  obtain ⟨R, hR0, hRb⟩ := hK.exists_bound
  have hκ := kappaAiry_pos
  refine ⟨R / kappaAiry, by positivity, fun d hd j => ?_⟩
  unfold sigmaOfAiry
  rw [abs_div, abs_neg, abs_of_pos hκ]
  exact div_le_div_of_nonneg_right ((hRb d hd).1 j) hκ.le

/-! ### 6. Uniform Lemma R at general `f ≥ 1` on a compact family -/

/-- Diagonal `ModifiedCombData` for a `c'`-indexed family converging to `d₀`. -/
noncomputable def diagData (D : ℝ → FiniteRealDesign f r n) (d₀ : FiniteRealDesign f r n) :
    ModifiedCombData f (f + n) where
  sigmaF c' := (D c').sigmaF
  sigmaK c' k := (D c').sigmaSite k
  epsHat c' k := (D c').epsHatSite k
  eta0 := 1 / 4
  sigmaFLim := d₀.sigmaF
  sigmaKLim k := d₀.sigmaSite k
  epsHatLim k := d₀.epsHatSite k

lemma modifiedH0_diagData (D : ℝ → FiniteRealDesign f r n) (d₀ : FiniteRealDesign f r n) (c' x : ℝ) :
    modifiedH0 f (f + n) (diagData D d₀) c' x = modifiedH0 f (f + n) (D c').toModified c' x := rfl

noncomputable def diagFamily (hf : 1 ≤ f) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm)
    (D : ℝ → FiniteRealDesign f r n) (hD : ∀ c', D c' ∈ 𝒦) (d₀ : FiniteRealDesign f r n)
    (hd₀ : d₀ ∈ 𝒦) (hlim : Tendsto (fun c' => toTuple (D c')) atTop (𝓝 (toTuple d₀))) :
    CompactCombFamily f (f + n) where
  members := {diagData D d₀}
  hf := hf
  hN := Nat.le_add_right f n
  M := (IsCompactFamily.exists_bound hK).choose / kappaAiry + 1
  hM := by
    have := (IsCompactFamily.exists_bound hK).choose_spec.1
    have := kappaAiry_pos
    positivity
  eta0_bounds := by
    rintro _ rfl
    exact ⟨by show (0 : ℝ) ≤ 1 / 4; norm_num, by show (1 / 4 : ℝ) ≤ 1 / 4; exact le_rfl⟩
  finite_bounds := by
    rintro _ rfl c' _
    obtain ⟨_, hq, hse⟩ := (IsCompactFamily.exists_bound hK).choose_spec.2 (D c') (hD c')
    exact (D c').toModified_bounds (hA _ (hD c')) hq hse
  lim_bounds := by
    rintro _ rfl
    obtain ⟨_, hq, hse⟩ := (IsCompactFamily.exists_bound hK).choose_spec.2 d₀ hd₀
    exact d₀.toModified_bounds (hA _ hd₀) hq hse
  uniform_tendsto := by
    intro ε hε
    have hκ := kappaAiry_pos
    have hq : Tendsto (fun c' => (D c').q) atTop (𝓝 d₀.q) :=
      ((continuous_fst.comp continuous_snd).continuousAt.tendsto).comp hlim
    have hs : ∀ i, Tendsto (fun c' => (D c').s i) atTop (𝓝 (d₀.s i)) := fun i =>
      ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp hlim
    have he : ∀ i, Tendsto (fun c' => (D c').e i) atTop (𝓝 (d₀.e i)) := fun i =>
      ((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp hlim
    have hnear : ∀ (g : ℝ → ℝ) (a : ℝ), Tendsto g atTop (𝓝 a) →
        ∀ᶠ c' in atTop, |(-g c') / kappaAiry - (-a) / kappaAiry| ≤ ε := by
      intro g a hg
      have := (hg.const_sub 0 |>.div_const kappaAiry).eventually
        (Metric.closedBall_mem_nhds ((0 - a) / kappaAiry) hε)
      filter_upwards [this] with c' hc'
      simpa [Real.dist_eq, zero_sub] using hc'
    have hF : ∀ᶠ c' in atTop, |(D c').sigmaF - d₀.sigmaF| ≤ ε := hnear _ _ hq
    have hK3 : ∀ᶠ c' in atTop, ∀ k ∈ Finset.Icc (f + 1) (f + n),
        |(D c').sigmaSite k - d₀.sigmaSite k| ≤ ε ∧ |(D c').epsHatSite k - d₀.epsHatSite k| ≤ ε := by
      rw [Filter.eventually_all_finset]
      intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
      have hk' : f + 1 ≤ k ∧ k ≤ f + n := ⟨h1, h2⟩
      have e1 := hnear _ _ (hs ⟨k - (f + 1), by omega⟩)
      have e2 := (((he ⟨k - (f + 1), by omega⟩).div_const kappaAiry).eventually
        (Metric.closedBall_mem_nhds (d₀.e ⟨k - (f + 1), by omega⟩ / kappaAiry) hε))
      filter_upwards [e1, e2] with c' hc1 hc2
      refine ⟨?_, ?_⟩
      · unfold sigmaSite; rw [site_eq _ hk', site_eq _ hk']; exact hc1
      · unfold epsHatSite; rw [width_eq _ hk', width_eq _ hk']
        simpa [Real.dist_eq] using hc2
    obtain ⟨C, hC⟩ := eventually_atTop.1 (hF.and hK3)
    refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun {c'} hc' d hd => ?_⟩
    rw [Set.mem_singleton_iff.1 hd]
    exact hC c' ((le_max_left _ _).trans hc')

/-- **Lemma R at general `f ≥ 1`, uniform on a compact family** (`ut:R`, `ut:I` Region I):
there exist `w₀ > 0` and `C₀` such that for all `c' ≥ C₀`, `d ∈ 𝒦`, and `σ_f(d) < σ ≤ Σ₀`,
`K̃_c^{(f)} w₀ (σ - σ_f) ≤ h₀^{(f)}(ξ_* + λσ) e^{c' L(ξ_* + λσ)}`. -/
theorem lemma_R_lower_unif (hf : 1 ≤ f) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) (Sg0 : ℝ) :
    ∃ w0 : ℝ, 0 < w0 ∧ ∃ C₀ : ℝ, ∀ {c' : ℝ}, C₀ ≤ c' → ∀ d ∈ 𝒦, ∀ σ : ℝ, d.sigmaF < σ → σ ≤ Sg0 →
      windowNormKTilde f c' * w0 * (σ - d.sigmaF) ≤
        modifiedH0 f (f + n) d.toModified c' (xiStar + lambdaComb c' * σ) *
          Real.exp (c' * slitL (xiStar + lambdaComb c' * σ)) := by
  by_contra hneg
  push Not at hneg
  have hbad : ∀ (m : ℕ) (C : ℝ), ∃ (c' : ℝ) (d : FiniteRealDesign f r n) (σ : ℝ),
      C ≤ c' ∧ d ∈ 𝒦 ∧ d.sigmaF < σ ∧ σ ≤ Sg0 ∧
      modifiedH0 f (f + n) d.toModified c' (xiStar + lambdaComb c' * σ) *
          Real.exp (c' * slitL (xiStar + lambdaComb c' * σ)) <
        windowNormKTilde f c' * (1 / ((m : ℝ) + 1)) * (σ - d.sigmaF) := by
    intro m C
    obtain ⟨c', hc', d, hd, σ, h1, h2, h3⟩ := hneg (1 / ((m : ℝ) + 1)) (by positivity) C
    exact ⟨c', d, σ, hc', hd, h1, h2, h3⟩
  choose cB dB σB hB using hbad
  let thr : ℕ → ℝ := fun m => Nat.rec 0 (fun m ih => cB m ih + 1) m
  have hthr : ∀ m, thr (m + 1) = cB m (thr m) + 1 := fun _ => rfl
  let cs : ℕ → ℝ := fun m => cB m (thr m)
  let ds : ℕ → FiniteRealDesign f r n := fun m => dB m (thr m)
  let σs : ℕ → ℝ := fun m => σB m (thr m)
  have hcs_ge : ∀ m, thr m ≤ cs m := fun m => (hB m (thr m)).1
  have hcs_succ : ∀ m, cs m + 1 ≤ cs (m + 1) := fun m => by
    have := hcs_ge (m + 1); rw [hthr] at this; exact this
  have hcs_mono : StrictMono cs := strictMono_nat_of_lt_succ fun m => by linarith only [hcs_succ m]
  have hcs0 : 0 ≤ cs 0 := hcs_ge 0
  have hcs_idx : ∀ m : ℕ, (m : ℝ) ≤ cs m := by
    intro m
    induction m with
    | zero => simpa using hcs0
    | succ m ih => push_cast; linarith only [ih, hcs_succ m]
  obtain ⟨t, ht, φ, hφ, hlimφ⟩ := hK.tendsto_subseq (x := fun m => toTuple (ds m))
    (fun m => ⟨ds m, (hB m (thr m)).2.1, rfl⟩)
  obtain ⟨d₀, hd₀, rfl⟩ := ht
  let P : ℝ → ℕ → Prop := fun c' j => cs (φ j) ≤ c'
  classical
  let J : ℝ → ℕ := fun c' => Nat.findGreatest (P c') ⌈c'⌉₊
  have hφcs : ∀ j : ℕ, (j : ℝ) ≤ cs (φ j) := fun j =>
    (Nat.cast_le.2 (hφ.id_le j)).trans (hcs_idx (φ j))
  have hJeq : ∀ j, J (cs (φ j)) = j := by
    intro j
    show Nat.findGreatest (P (cs (φ j))) ⌈cs (φ j)⌉₊ = j
    rw [Nat.findGreatest_eq_iff]
    refine ⟨?_, fun _ => le_rfl, fun m hjm _ hPm => ?_⟩
    · exact Nat.cast_le.1 ((hφcs j).trans (Nat.le_ceil _))
    · exact absurd hPm (not_le.2 (hcs_mono (hφ hjm)))
  have hJtend : Tendsto J atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop (cs (φ N))] with c' hc'
    exact Nat.le_findGreatest (Nat.cast_le.1 ((hφcs N).trans hc' |>.trans (Nat.le_ceil c')))
      (show cs (φ N) ≤ c' from hc')
  let D : ℝ → FiniteRealDesign f r n := fun c' => ds (φ (J c'))
  have hD : ∀ c', D c' ∈ 𝒦 := fun c' => (hB (φ (J c')) (thr (φ (J c')))).2.1
  have hDlim : Tendsto (fun c' => toTuple (D c')) atTop (𝓝 (toTuple d₀)) := hlimφ.comp hJtend
  let 𝒦' := diagFamily hf hK hA D hD d₀ hd₀ hDlim
  have hmem : diagData D d₀ ∈ 𝒦'.members := rfl
  have hpos : PosLimitWidths (diagData D d₀) := d₀.toModified_posLimitWidths (hA d₀ hd₀)
  obtain ⟨w0, hw0, C₀, hlow⟩ := lemma_R_lower 𝒦' hmem hpos Sg0
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m : ℕ, 1 / w0 ≤ (m : ℝ) ∧ C₀ ≤ (m : ℝ) ∧ 1 ≤ (m : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_ge (max (max (1 / w0) C₀) 1)
    exact ⟨m, (le_max_left _ _).trans ((le_max_left _ _).trans hm),
      (le_max_right _ _).trans ((le_max_left _ _).trans hm), (le_max_right _ _).trans hm⟩
  obtain ⟨_, _, hσ1, hσ2, hlt⟩ := hB (φ m) (thr (φ m))
  have hφm : (m : ℝ) ≤ cs (φ m) := (Nat.cast_le.2 (hφ.id_le m)).trans (hcs_idx (φ m))
  have hc' : C₀ ≤ cs (φ m) := hm2.trans hφm
  have hcpos : 0 < cs (φ m) := lt_of_lt_of_le one_pos (hm3.trans hφm)
  have hDm : D (cs (φ m)) = ds (φ m) := by
    show ds (φ (J (cs (φ m)))) = ds (φ m)
    rw [hJeq]
  have hσF : (diagData D d₀).sigmaF (cs (φ m)) = (ds (φ m)).sigmaF := by
    show (D (cs (φ m))).sigmaF = _
    rw [hDm]
  have hlow' := hlow hc' (σs (φ m)) (by rw [hσF]; exact hσ1) hσ2
  rw [modifiedH0_diagData, hDm, hσF] at hlow'
  have hKpos := windowNormKTilde_pos f hcpos
  have hs : 0 < σs (φ m) - (ds (φ m)).sigmaF := sub_pos.2 hσ1
  have hw : 1 / (((φ m : ℕ) : ℝ) + 1) ≤ w0 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (m : ℝ) ≤ ((φ m : ℕ) : ℝ) := Nat.cast_le.2 (hφ.id_le m)
    have h2 : 1 ≤ w0 * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm1 hw0.le
      rwa [mul_one_div_cancel hw0.ne'] at this
    nlinarith only [h1, h2, hw0]
  have hcmp : windowNormKTilde f (cs (φ m)) * (1 / (((φ m : ℕ) : ℝ) + 1)) *
      (σs (φ m) - (ds (φ m)).sigmaF) ≤
      windowNormKTilde f (cs (φ m)) * w0 * (σs (φ m) - (ds (φ m)).sigmaF) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hKpos.le) hs.le
  linarith only [hlow', hcmp, hlt]

end FiniteRealDesign

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.FiniteRealDesign.IsCompactFamily.W_bound_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteRealDesign.IsCompactFamily.W_bound_unif

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.FiniteRealDesign.tildeW_toModified_Wr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteRealDesign.tildeW_toModified_Wr

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.FiniteRealDesign.lemma_R_lower_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteRealDesign.lemma_R_lower_unif

end FormalResearch.ModularBootstrap.Upper.FiniteReal
