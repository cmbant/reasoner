module

public import FormalResearch.ModularBootstrap.Upper.FiniteReal.VacuumLimit
public import FormalResearch.ModularBootstrap.Mixtures.VacTwoZeroCore
public import FormalResearch.ModularBootstrap.Mixtures.FloorSufficiency

/-!
# Proposition PM.9 (`pmix:vac`) for general `(f, r)` and Corollary PM-S (`pmix:dominated`) (a)

Source: `CFT/modular_bootstrap/paper/positive_mixtures.tex`, Proposition PM.9 (`pmix:vac`,
lines 385–396) and Corollary PM-S (`pmix:dominated`, clause (a), line 684).

Note on logical dependency: as noted at `positive_mixtures.tex:383`, the downstream deduction of
spectral rigidity (`pmix:rigidity` (a)–(c) and `pmix:dominated` (c)) uses only `(f, r) = (1, 0)`
(`Mixtures/VacProp`) and `(f, r) = (2, 1)` (`Mixtures/VacTwoZero`).  However, Corollary PM-S
(`pmix:dominated`) clause (a)'s **own statement** (`positive_mixtures.tex:684`) explicitly asserts
that Proposition PM.9 (`pmix:vac`, for every `(f, r)` with `γ = 2f - 1/2 - r ≥ 3/2`, i.e.
`r + 2 ≤ 2 f`, and with **both** limits of `(pmix:fixed-transfer)` two-sided) holds with
`V = V_n`, `n' = n`, and amplitude `A`.

This module transfers `Upper.FiniteReal.proposition_V` (`Upper/FiniteReal/VacuumTransfer.lean`) and
`vacuum_limit_FR_unif` (`Upper/FiniteReal/VacuumLimit.lean`) from `C.src.triv` (`Q ≡ 1`) to every
`C : CommonSource` (and hence every Laplace-positive signed shift source of `pmix:dominated` via
`CommonSource.ofCriterion`), following the proof of `pmix:vac` (`positive_mixtures.tex:398–404`):

1. `normFSrc src f r c = FKc src.qMix f c * (π * lambdaComb c / (2 * √2)) ^ r
     = src.ampl xiStar * normF src.triv f r c`.
2. `lemma_T_FR_src`: outside-window Cardy tail (`positive_mixtures.tex:401`),
   `∫_{|x - ξ_*| > S λ} |h_r^{(p)}| V_s dt ≤ normFSrc (C_T' S^{1 - γ} + ε)` from `lemma_T_FR` at
   `C.src.triv` and `0 ≤ V_s ≤ ‖λ‖_TV V_triv` (`cmp_global`).
3. `window_limit_FR_src`: locally uniform window limit
   `|(normFSrc)⁻¹ Ψ_{g_w}^{src}(u) - C_{f,r} W_{f,r}(u)| ≤ ε` on `[-R, R]` via `cmp_window`.
4. `vacuum_core_FR_src` & `vacuum_integral_limit_FR_src`: two-sided global integral limit
   `|(normFSrc)⁻¹ ∫ Ψ_{g_w}^{src} du - C_{f,r} ∫ W_{f,r} du| ≤ ε` and sharp `g_vac` limit
   `vacuum_limit_FR_unif_src`.
5. `pmix_vac_fr_src` & `pmix_dominated_vac`: full Proposition PM.9 (`pmix:vac`) for `CommonSource`
   and for Corollary PM-S (`pmix:dominated`) (a).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Hankel FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.Upper.Positivity FormalResearch.ModularBootstrap.Upper.Assembly
open FormalResearch.ModularBootstrap.Upper.Window.Cardy FormalResearch.ModularBootstrap.Upper.Bump
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.FiniteReal
open FiniteRealDesign

/-! ### 1. Source normalisation `F_{f,r}^{mix}` (`pmix:vac`) -/

/-- Mixed normalisation `F_{f,r}^{mix}(c) = FKc src.qMix f c · (π λ_c / (2√2))^r` (`pmix:vac`). -/
noncomputable def normFSrc (src : ShiftSource) (f r : ℕ) (c : ℝ) : ℝ :=
  FKc src.qMix f c * (π * lambdaComb c / (2 * √2)) ^ r

lemma normFSrc_eq (src : ShiftSource) (f r : ℕ) (c : ℝ) :
    normFSrc src f r c = src.ampl xiStar * normF src.triv f r c := by
  unfold normFSrc normF
  rw [src.qMix_eq, FKc_scale, FKc_scale (qProb src.triv)]
  ring

lemma normFSrc_pos (C : CommonSource) (f r : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < normFSrc C.src f r c := by
  rw [normFSrc_eq]
  exact mul_pos (C.ampl_pos xiStar_pos) (normF_pos C.src.triv f r hc)

lemma normFSrc_eventually_ge (C : CommonSource) {f r : ℕ} (hfr : r + 2 ≤ 2 * f) (B : ℝ) :
    ∀ᶠ c in atTop, B ≤ normFSrc C.src f r c := by
  have hAs := C.ampl_pos xiStar_pos
  filter_upwards [normF_eventually_ge C.src.triv hfr (B / C.src.ampl xiStar)] with c hc
  rw [normFSrc_eq]
  have := (div_le_iff₀ hAs).mp hc
  linarith

/-- Uniform pointwise bound `|d.Wr u| ≤ M` across `d ∈ 𝒦` and `u ∈ ℝ` (`hK.W_bound_unif`). -/
private lemma Wr_unif_bound {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d ∈ 𝒦, ∀ u : ℝ, |d.Wr u| ≤ M := by
  have hf := one_le_f_of_cond hfr
  have hγ := three_halves_le_gammaFR hfr
  obtain ⟨C, hC0, hCb⟩ := hK.W_bound_unif hf hA
  refine ⟨C, hC0.le, fun d hd u => ?_⟩
  have h1 := hCb d hd (u : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 : |d.Wr u| ≤ ‖d.W (u : ℂ)‖ := Complex.abs_re_le_norm _
  have h3 : airyEnv (u : ℂ) ≤ 1 := airyEnv_ofReal_le_one u
  have h4 : (1 + |u|) ^ (-gammaFR f r) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg u]) (by linarith only [hγ])
  have h5 : 0 ≤ C * (1 + |u|) ^ (-gammaFR f r) := by positivity
  calc |d.Wr u| ≤ C * (1 + |u|) ^ (-gammaFR f r) * airyEnv (u : ℂ) := h2.trans h1
    _ ≤ C * (1 + |u|) ^ (-gammaFR f r) := by nlinarith only [h3, h5]
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left h4 hC0.le
    _ = C := mul_one C

/-! ### 2. Outside-window tail (`lemma_T_FR_src`) and window limits (`window_comb_FR_src`, `window_limit_FR_src`) -/

/-- **Outside-window Cardy tail for `CommonSource`** (`positive_mixtures.tex:401`, Lemma T transfer):
`∫_{|x - ξ_*| > S λ} |h_r^{(p)}| V_s dt ≤ normFSrc C.src f r c · ((‖λ‖_TV / A(ξ_*)) C_T S^{1 - γ} + ε)`. -/
theorem lemma_T_FR_src (C : CommonSource) (bd : BumpData) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ C_T S₀ : ℝ, 0 ≤ C_T ∧ 0 < S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' →
        (∫ t in {t : ℝ | 0 < t ∧ S * lambdaComb c < |xOf c t - xiStar|},
            |combProfile c (d.bumpComb bd c N') t| * C.src.cardyV (c / 12) t) ≤
          normFSrc C.src f r c * (C_T * S ^ (1 - gammaFR f r) + ε) := by
  have hf := one_le_f_of_cond hfr
  have hAs := C.ampl_pos xiStar_pos
  have htv := (C.at_ (le_refl C.a₀)).tv_pos
  obtain ⟨C_T, S₀, hCT, hS₀, hT⟩ := lemma_T_FR C.src.triv bd hfr hK hA
  refine ⟨C.src.tv / C.src.ampl xiStar * C_T, S₀, by positivity, hS₀, fun S hS ε hε => ?_⟩
  have hε' : 0 < C.src.ampl xiStar / C.src.tv * ε := by positivity
  filter_upwards [hT S hS _ hε', integrand_props_FR C.src.triv bd hf hK hA,
    bumpComb_innerCombHyp hf bd hK hA, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (12 * C.src.triv.totalShift),
    eventually_ge_atTop (12 * C.a₀)] with c hTc hprops hI hc hcS hcA0 d hd N' hN'
  have hcA : C.a₀ ≤ c / 12 := by linarith
  set E := {t : ℝ | 0 < t ∧ S * lambdaComb c < |xOf c t - xiStar|}
  have hx_cont : Continuous (xOf c) := by unfold xOf; fun_prop
  have hEm : MeasurableSet E :=
    measurableSet_Ioi.inter (isOpen_lt continuous_const
      ((hx_cont.sub continuous_const).abs) |>.measurableSet)
  have hcontH := (hI d hd N' hN').continuousOn_combProfile hc
  obtain ⟨-, hintP⟩ := hprops d hd N' hN'
  have h1 := int_abs_src_le C hc hcA hcontH hintP hEm (fun _ ht => ht.1)
  have heq_s : ∀ t ∈ E,
      |combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t| =
        |combProfile c (d.bumpComb bd c N') t| * C.src.cardyV (c / 12) t := fun t ht => by
    rw [abs_mul, abs_of_nonneg (cmp_global (C := C) hcA ht.1.le).1]
  have heq_t : ∀ t ∈ E,
      |combProfile c (d.bumpComb bd c N') t * C.src.triv.cardyV (c / 12) t| =
        |combProfile c (d.bumpComb bd c N') t| * C.src.triv.cardyV (c / 12) t := fun t ht => by
    rw [abs_mul, abs_of_nonneg (triv_cardyV_nonneg C.src hc ht.1.le)]
  rw [setIntegral_congr_fun hEm heq_s] at h1
  rw [setIntegral_congr_fun hEm heq_t] at h1
  have h2 := mul_le_mul_of_nonneg_left (hTc d hd N' hN') htv.le
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [normFSrc_eq]
  field_simp

/-- **Comb window limit for `CommonSource` at general `(f, r)`** (`window_comb_FR` transferred via
`cmp_window`). -/
theorem window_comb_FR_src (C : CommonSource) (bd : BumpData) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm)
    {S : ℝ} (hS : 0 ≤ S) (n1 : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' → ∀ σ ∈ Icc (-S) (phiWKB (n1 + 1)),
      |(normFSrc C.src f r c)⁻¹ *
          (combProfile c (d.bumpComb bd c N') (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
            C.src.cardyV (c / 12) (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
            ((2 * c * (xiStar + lambdaComb c * σ) / 3) * lambdaComb c)) -
        CStarF f * kappaAiry / kappaAiry ^ r * d.Wr (-kappaAiry * σ)| ≤ ε := by
  have hf := one_le_f_of_cond hfr
  have hκ := kappaAiry_pos
  have hCF := CStarF_pos f
  have hAs := C.ampl_pos xiStar_pos
  set As : ℝ := C.src.ampl xiStar
  set S' : ℝ := max S (phiWKB (n1 + 1))
  obtain ⟨M₀, hM₀0, hM₀⟩ := Wr_unif_bound hfr hK hA
  set M : ℝ := CStarF f * kappaAiry / kappaAiry ^ r * M₀
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hMe : 0 < M + ε / 2 := by positivity
  set δ : ℝ := As * (ε / 2) / (M + ε / 2) with hδdef
  have hδ : 0 < δ := by positivity
  have hδM : δ / As * (M + ε / 2) ≤ ε / 2 := by
    have : δ / As = (ε / 2) / (M + ε / 2) := by rw [hδdef]; field_simp
    rw [this, div_mul_cancel₀ _ hMe.ne']
  filter_upwards [window_comb_FR C.src.triv bd hf hK hA hS n1 (half_pos hε),
    cmp_window C S' hδ, eventually_gt_atTop (0 : ℝ), lambda_mul_le S (half_pos xiStar_pos)]
    with c h1 hcmp hc0 hlS d hd N' hN' σ hσ
  have hσ' : σ ∈ Icc (-S') S' :=
    ⟨by linarith [hσ.1, le_max_left S (phiWKB (n1 + 1))],
      by linarith [hσ.2, le_max_right S (phiWKB (n1 + 1))]⟩
  obtain ⟨hVt, hVs⟩ := hcmp σ hσ'
  have hP := h1 d hd N' hN' σ hσ
  have hlam := lambdaComb_pos' hc0
  have hx : 0 ≤ xiStar + lambdaComb c * σ := by
    have h1' := mul_le_mul_of_nonneg_left hσ.1 hlam.le
    have h2' : lambdaComb c * (-S) = -(lambdaComb c * S) := mul_neg _ _
    linarith [xiStar_pos, hlS]
  have hFt := normF_pos C.src.triv f r hc0
  have hD : 0 ≤ (2 * c * (xiStar + lambdaComb c * σ) / 3) * lambdaComb c := by positivity
  set h : ℝ := combProfile c (d.bumpComb bd c N') (c * (xiStar + lambdaComb c * σ) ^ 2 / 3)
  set Vs := C.src.cardyV (c / 12) (c * (xiStar + lambdaComb c * σ) ^ 2 / 3)
  set Vt := C.src.triv.cardyV (c / 12) (c * (xiStar + lambdaComb c * σ) ^ 2 / 3)
  set D : ℝ := (2 * c * (xiStar + lambdaComb c * σ) / 3) * lambdaComb c
  set Ft : ℝ := normF C.src.triv f r c
  set w0 : ℝ := CStarF f * kappaAiry / kappaAiry ^ r * d.Wr (-kappaAiry * σ)
  have hw0 : |w0| ≤ M := by
    dsimp [w0, M]
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM₀ d hd _) (by positivity)
  have hQ := ratio_aux (A := As) (Vs := Vs) (Vt := Vt) (k := Ft⁻¹ * D) (y := h) (δ := δ)
    hAs hVt (mul_nonneg (inv_nonneg.2 hFt.le) hD) hVs
  have hPe : Ft⁻¹ * D * h * Vt = Ft⁻¹ * (h * Vt * D) := by ring
  have hPabs : |Ft⁻¹ * D * h * Vt| ≤ M + ε / 2 := by
    rw [hPe]
    have := abs_sub_abs_le_abs_sub (Ft⁻¹ * (h * Vt * D)) w0
    linarith
  have hQP : |Ft⁻¹ * D / As * h * Vs - Ft⁻¹ * D * h * Vt| ≤ ε / 2 :=
    hQ.trans ((mul_le_mul_of_nonneg_left hPabs (div_nonneg hδ.le hAs.le)).trans hδM)
  have hFs : normFSrc C.src f r c = As * Ft := normFSrc_eq C.src f r c
  have e : (normFSrc C.src f r c)⁻¹ * (h * Vs * D) = Ft⁻¹ * D / As * h * Vs := by
    rw [hFs]; field_simp
  rw [e]
  calc |Ft⁻¹ * D / As * h * Vs - w0|
      = |(Ft⁻¹ * D / As * h * Vs - Ft⁻¹ * D * h * Vt) + (Ft⁻¹ * (h * Vt * D) - w0)| := by
        rw [← hPe]; ring_nf
    _ ≤ |Ft⁻¹ * D / As * h * Vs - Ft⁻¹ * D * h * Vt| + |Ft⁻¹ * (h * Vt * D) - w0| := abs_add_le _ _
    _ ≤ ε := by linarith

/-- **First limit of `pmix:fixed-transfer` (`pmix:vac`) for general `(f, r)`**: locally uniform
convergence `(normFSrc C.src f r c)⁻¹ Ψ_{g_w}^{src}(u) → C_{f,r} W_{f,r}(u)` on `[-R, R]`. -/
theorem window_limit_FR_src (C : CommonSource) (bd : BumpData) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm)
    {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' → ∀ u ∈ Icc (-R) R,
      |(normFSrc C.src f r c)⁻¹ * psiAirySrc C.src c (frBumpGN C.src.triv bd d c N') u -
        normC f r * d.Wr u| ≤ ε := by
  have hAs := C.ampl_pos xiStar_pos
  have hκ := kappaAiry_pos
  have hCpos := normC_pos f r
  set As : ℝ := C.src.ampl xiStar
  obtain ⟨M₀, hM₀0, hM₀⟩ := Wr_unif_bound hfr hK hA
  set M : ℝ := normC f r * M₀
  have hMe : 0 < M + ε / 2 := by dsimp [M]; positivity
  set δ : ℝ := As * (ε / 2) / (M + ε / 2) with hδdef
  have hδ : 0 < δ := by positivity
  have hδM : δ / As * (M + ε / 2) ≤ ε / 2 := by
    have : δ / As = (ε / 2) / (M + ε / 2) := by rw [hδdef]; field_simp
    rw [this, div_mul_cancel₀ _ hMe.ne']
  filter_upwards [window_limit_FR C.src.triv bd hfr hK hA hR (half_pos hε),
    cmp_window C (R / kappaAiry) hδ, eventually_gt_atTop (0 : ℝ),
    lambda_mul_le (R / kappaAiry) (half_pos xiStar_pos)] with c h1 hcmp hc0 hlS d hd N' hN' u hu
  have hlam := lambdaComb_pos' hc0
  have hσ : -u / kappaAiry ∈ Icc (-(R / kappaAiry)) (R / kappaAiry) := by
    constructor
    · rw [show -(R / kappaAiry) = -R / kappaAiry by ring]
      exact div_le_div_of_nonneg_right (by linarith [hu.2]) hκ.le
    · exact div_le_div_of_nonneg_right (by linarith [hu.1]) hκ.le
  have hx : 0 ≤ xiStar + lambdaComb c * (-u / kappaAiry) := by
    have h1' := mul_le_mul_of_nonneg_left hσ.1 hlam.le
    have h2' : lambdaComb c * (-(R / kappaAiry)) = -(lambdaComb c * (R / kappaAiry)) := mul_neg _ _
    linarith [xiStar_pos]
  have ht := tAiry_eq hc0 hx
  obtain ⟨hVt, hVs⟩ := hcmp _ hσ
  have hVs' : |C.src.cardyV (c / 12) (tAiry c u) -
      As * C.src.triv.cardyV (c / 12) (tAiry c u)| ≤ δ * C.src.triv.cardyV (c / 12) (tAiry c u) := by
    rw [ht]; exact hVs
  have hVt' : 0 < C.src.triv.cardyV (c / 12) (tAiry c u) := by rw [ht]; exact hVt
  have htpos : 0 < tAiry c u := by
    rw [ht]; have : 0 < xiStar + lambdaComb c * (-u / kappaAiry) := by
      have h1' := mul_le_mul_of_nonneg_left hσ.1 hlam.le
      have h2' : lambdaComb c * (-(R / kappaAiry)) = -(lambdaComb c * (R / kappaAiry)) := mul_neg _ _
      linarith [xiStar_pos]
    positivity
  have hJ := jAiry_pos hc0 htpos
  have hFt := normF_pos C.src.triv f r hc0
  have hP := h1 d hd N' hN' u hu
  set t := tAiry c u
  set g := frBumpGN C.src.triv bd d c N'
  set Vs := C.src.cardyV (c / 12) t
  set Vt := C.src.triv.cardyV (c / 12) t
  set J := jAiry c t
  set Ft : ℝ := normF C.src.triv f r c
  set k : ℝ := Ft⁻¹ * J with hk
  have hk0 : 0 ≤ k := mul_nonneg (inv_nonneg.2 hFt.le) hJ.le
  have hQ := ratio_aux (A := As) (Vs := Vs) (Vt := Vt) (k := k) (y := g t) (δ := δ)
    hAs hVt' hk0 hVs'
  have e1 : Ft⁻¹ * psiAiry C.src.triv c g u = k * g t * Vt := by
    unfold psiAiry; rw [hk]; ring
  have e2 : (normFSrc C.src f r c)⁻¹ * psiAirySrc C.src c g u = k / As * g t * Vs := by
    have hs : normFSrc C.src f r c = As * Ft := normFSrc_eq C.src f r c
    unfold psiAirySrc; rw [hs, hk]
    show (As * Ft)⁻¹ * (g t * Vs * J) = Ft⁻¹ * J / As * g t * Vs
    field_simp
  rw [e1] at hP
  rw [e2]
  have hW : |normC f r * d.Wr u| ≤ M := by
    dsimp [M]; rw [abs_mul, abs_of_pos hCpos]
    exact mul_le_mul_of_nonneg_left (hM₀ d hd u) hCpos.le
  have hPabs : |k * g t * Vt| ≤ M + ε / 2 := by
    have := abs_sub_abs_le_abs_sub (k * g t * Vt) (normC f r * d.Wr u)
    linarith
  calc |k / As * g t * Vs - normC f r * d.Wr u|
      = |(k / As * g t * Vs - k * g t * Vt) + (k * g t * Vt - normC f r * d.Wr u)| := by ring_nf
    _ ≤ |k / As * g t * Vs - k * g t * Vt| + |k * g t * Vt - normC f r * d.Wr u| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add
        (hQ.trans ((mul_le_mul_of_nonneg_left hPabs (div_nonneg hδ.le hAs.le)).trans hδM)) hP
    _ = ε := by ring

/-! ### 3. Two-sided global integral limit and complete `pmix:vac` transfer -/

/-- **Two-sided convergence of `(normFSrc)⁻¹ ∫_0^∞ h_r^{(p)} V_s dt`** to `2 C_{f,r} ∫ W_{f,r} du`
for general `(f, r)` (`r + 2 ≤ 2 f`). -/
theorem vacuum_core_FR_src (C : CommonSource) (bd : BumpData) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' →
      |(normFSrc C.src f r c)⁻¹ *
          (∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t) -
        2 * normC f r * ∫ u, d.Wr u| ≤ ε := by
  have hf := one_le_f_of_cond hfr
  have hγ := three_halves_le_gammaFR hfr
  have hξ := xiStar_pos
  have hκ := kappaAiry_pos
  have hCpos := normC_pos f r
  have hAs := C.ampl_pos hξ
  have htv := (C.at_ (le_refl C.a₀)).tv_pos
  set tv : ℝ := C.src.tv
  set As : ℝ := C.src.ampl xiStar
  obtain ⟨C_L, S₀, hCL, hS₀, hlobe⟩ := lobe_bound_FR C.src.triv bd hfr hK hA
  obtain ⟨N₂, C_B, hCB, hband⟩ := band_bound_FR C.src.triv bd (r₀ := 3 / 10) (by norm_num) hfr hK hA
  obtain ⟨C_far, hCfar, hfar⟩ := far_bound_FR C.src.triv bd (r₀ := 3 / 10) (by norm_num) hf hK hA
  obtain ⟨C_W, hCW, hWtail⟩ := Wr_tail_bound_unif hfr hK hA
  have hγ1 : (0 : ℝ) < gammaFR f r - 1 := by linarith only [hγ]
  have h1 : ∀ᶠ m : ℕ in atTop, N₂ ≤ m ∧ 1 ≤ m ∧ S₀ ≤ (m : ℝ) :=
    (eventually_ge_atTop N₂).and
      ((eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop S₀))
  have h2 : ∀ᶠ m : ℕ in atTop, (tv / As * C_L) * (m : ℝ) ^ (1 - gammaFR f r) ≤ ε / 8 := by
    have h := ((tendsto_rpow_neg_atTop hγ1).comp tendsto_natCast_atTop_atTop).const_mul (tv / As * C_L)
    rw [mul_zero] at h
    exact (h.eventually_le_const (by positivity : (0 : ℝ) < ε / 8)).mono fun m hm => by
      simpa [show -(gammaFR f r - 1) = 1 - gammaFR f r by ring] using hm
  have h3 : ∀ᶠ m : ℕ in atTop,
      (tv / As * C_B) * (m : ℝ) ^ ((2 / 3 : ℝ) * (1 - gammaFR f r)) ≤ ε / 8 := by
    have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 * (gammaFR f r - 1) by positivity)).comp
      tendsto_natCast_atTop_atTop).const_mul (tv / As * C_B)
    rw [mul_zero] at h
    exact (h.eventually_le_const (by positivity : (0 : ℝ) < ε / 8)).mono fun m hm => by
      simpa [show -(2 / 3 * (gammaFR f r - 1)) = (2 / 3 : ℝ) * (1 - gammaFR f r) by ring] using hm
  have h4 : ∀ᶠ m : ℕ in atTop,
      2 * normC f r * C_W * ((kappaAiry * phiWKB (m + 1)) ^ (1 - gammaFR f r) +
        (kappaAiry * (m : ℝ)) ^ (1 - gammaFR f r)) ≤ ε / 4 := by
    have ha : Tendsto (fun m : ℕ => (kappaAiry * phiWKB (m + 1)) ^ (1 - gammaFR f r)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop hγ1).comp (phiWKB_succ_tendsto.const_mul_atTop hκ)
      exact h.congr fun m => by simp [show -(gammaFR f r - 1) = 1 - gammaFR f r by ring]
    have hb : Tendsto (fun m : ℕ => (kappaAiry * (m : ℝ)) ^ (1 - gammaFR f r)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop hγ1).comp (tendsto_natCast_atTop_atTop.const_mul_atTop hκ)
      exact h.congr fun m => by simp [show -(gammaFR f r - 1) = 1 - gammaFR f r by ring]
    have h := (ha.add hb).const_mul (2 * normC f r * C_W)
    rw [add_zero, mul_zero] at h
    exact h.eventually_le_const (by positivity)
  obtain ⟨m, ⟨⟨⟨hmN, hm1, hmS⟩, hmL⟩, hmB⟩, hmW⟩ := (h1.and h2 |>.and h3 |>.and h4).exists
  set Φ : ℝ := phiWKB (m + 1) with hΦdef
  have hΦpos : 0 < Φ := by
    rw [hΦdef, phiWKB_eq_phiQuantile (m + 1)]
    have : (1 / 2 : ℝ) ≤ phiQuantile ((m + 1 : ℕ) : ℝ) := half_le_phiQuantile (by omega)
    linarith only [this]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  set e1 : ℝ := ε / 8 / (Φ + m + 1) with he1
  have he1pos : 0 < e1 := by rw [he1]; positivity
  have he1le : e1 * (Φ + m) ≤ ε / 8 := by
    rw [he1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [hε, hΦpos, hmpos]
  filter_upwards [hlobe (m : ℝ) hmS (As / tv * (ε / 8)) (by positivity), hband m hmN, hfar,
    far_small_FR C.src.triv hfr (C_far := tv / As * C_far) (by positivity : (0 : ℝ) < ε / 8),
    window_comb_FR_src C bd hfr hK hA hmpos.le m he1pos,
    integrand_props_FR C.src.triv bd hf hK hA,
    bumpComb_innerCombHyp hf bd hK hA,
    lambda_mul_le (m : ℝ) (half_pos hξ), lambda_mul_le Φ (by norm_num : (0 : ℝ) < 3 / 10),
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (12 * C.src.triv.totalShift),
    eventually_ge_atTop (12 * C.a₀)]
    with c hLb hBb hFr hFs hWc hprops hI hlm hlΦ hc hcS hcA0 d hd N' hN'
  have hcA : C.a₀ ≤ c / 12 := by linarith
  obtain ⟨-, hintP⟩ := hprops d hd N' hN'
  have hcontH := (hI d hd N' hN').continuousOn_combProfile hc
  have hcont : ContinuousOn
      (fun t => combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t) (Ici 0) :=
    hcontH.mul (C.src.continuous_cardyV (c / 12)).continuousOn
  have hint := integrableOn_src C hc hcA hcontH hintP measurableSet_Ioi (subset_refl _)
  have hlam := lambdaComb_pos' hc
  have hFpos := normFSrc_pos C f r hc
  have hFs_eq : normFSrc C.src f r c = As * normF C.src.triv f r c := normFSrc_eq C.src f r c
  have ha : (1 / 4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    linarith only [this]
  have hχ1 : xiStar ≤ chiQuantile c ((m + 1 : ℕ) : ℝ) := (chiQuantile_spec hc ha).1
  have hχ2 : chiQuantile c ((m + 1 : ℕ) : ℝ) ≤ xiStar + lambdaComb c * Φ := by
    have h := (siteRadius_bounds hc ha).2
    unfold siteRadius at h
    rw [hΦdef, phiWKB_eq_phiQuantile (m + 1)]
    linarith only [h]
  obtain ⟨hSΦ, hNΦ, hΦR⟩ := core_geom hc hlam hξ hχ1 hχ2 hlm hlΦ hΦpos.le hmpos.le
  set tS := c * (xiStar + lambdaComb c * (-(m : ℝ))) ^ 2 / 3
  set tΦ := c * (xiStar + lambdaComb c * Φ) ^ 2 / 3
  set tN := c * chiQuantile c ((m + 1 : ℕ) : ℝ) ^ 2 / 3
  set tR := c * (xiStar + 3 / 10) ^ 2 / 3
  have htNpos : 0 < tN := by
    have : 0 < chiQuantile c ((m + 1 : ℕ) : ℝ) := lt_of_lt_of_le hξ hχ1; positivity
  have htRpos : 0 < tR := by positivity
  have hsp := split_integral_abs_sub_le (by positivity : 0 ≤ tS) htNpos hSΦ hNΦ hΦR hint
  have hlobe' : ∫ t in Ioc 0 tS,
      |combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t| ≤
      normFSrc C.src f r c * (ε / 4) := by
    have h1 := int_abs_src_le C hc hcA hcontH hintP (s := Ioc 0 tS) measurableSet_Ioc (fun _ ht => ht.1)
    rw [setIntegral_abs_profile C.src.triv hcS _ measurableSet_Ioc fun _ ht => ht.1.le] at h1
    have h2 := mul_le_mul_of_nonneg_left (hLb d hd N' hN') htv.le
    refine h1.trans (h2.trans ?_)
    have heq : tv * (normF C.src.triv f r c * (C_L * (m : ℝ) ^ (1 - gammaFR f r) + As / tv * (ε / 8))) =
        normFSrc C.src f r c * ((tv / As * C_L) * (m : ℝ) ^ (1 - gammaFR f r) + ε / 8) := by
      rw [hFs_eq]; field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith only [hmL]) hFpos.le
  have hband' : ∫ t in Icc tN tR,
      |combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t| ≤
      normFSrc C.src f r c * (ε / 8) := by
    have h1 := int_abs_src_le C hc hcA hcontH hintP (s := Icc tN tR) measurableSet_Icc
      (fun _ ht => lt_of_lt_of_le htNpos ht.1)
    rw [setIntegral_abs_profile C.src.triv hcS _ measurableSet_Icc
      fun _ ht => htNpos.le.trans ht.1] at h1
    have h2 := mul_le_mul_of_nonneg_left (hBb d hd N' hN') htv.le
    refine h1.trans (h2.trans ?_)
    have heq : tv * (normF C.src.triv f r c * C_B * (m : ℝ) ^ ((2 / 3 : ℝ) * (1 - gammaFR f r))) =
        normFSrc C.src f r c * ((tv / As * C_B) * (m : ℝ) ^ ((2 / 3 : ℝ) * (1 - gammaFR f r))) := by
      rw [hFs_eq]; field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left hmB hFpos.le
  have hfar' : ∫ t in Ici tR,
      |combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t| ≤
      normFSrc C.src f r c * (ε / 8) := by
    have h1 := int_abs_src_le C hc hcA hcontH hintP (s := Ici tR) measurableSet_Ici
      (fun _ ht => lt_of_lt_of_le htRpos ht)
    rw [setIntegral_abs_profile C.src.triv hcS _ measurableSet_Ici
      fun _ ht => htRpos.le.trans ht] at h1
    have h2 := mul_le_mul_of_nonneg_left (hFr d hd N' hN') htv.le
    have h3 := mul_le_mul_of_nonneg_left hFs hAs.le
    refine h1.trans (h2.trans ?_)
    rw [hFs_eq]
    have e : As * (tv / As * C_far * √c) = tv * (C_far * √c) := by field_simp
    nlinarith only [h3, e]
  have hwcont : Continuous fun σ : ℝ => CStarF f * kappaAiry / kappaAiry ^ r * d.Wr (-kappaAiry * σ) :=
    continuous_const.mul ((d.continuous_Wr hf).comp (by fun_prop))
  have hwin := window_piece_abs hc.le hFpos hcont hwcont (by linarith only [hΦpos, hmpos])
    (fun σ hσ => hWc d hd N' hN' σ ⟨hσ.1, hσ.2.trans hΦdef.le⟩)
  rw [window_Wr_change_of_var d (m : ℝ) Φ] at hwin
  have hWdiff : |2 * normC f r * (∫ u in (-(kappaAiry * Φ))..(kappaAiry * (m : ℝ)), d.Wr u) -
      2 * normC f r * ∫ u, d.Wr u| ≤ ε / 4 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * normC f r)]
    have ht := hWtail d hd (mul_pos hκ hΦpos) (mul_pos hκ hmpos)
    calc 2 * normC f r * |(∫ u in (-(kappaAiry * Φ))..(kappaAiry * (m : ℝ)), d.Wr u) - ∫ u, d.Wr u|
        ≤ 2 * normC f r * (C_W * ((kappaAiry * Φ) ^ (1 - gammaFR f r) +
            (kappaAiry * (m : ℝ)) ^ (1 - gammaFR f r))) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
      _ = 2 * normC f r * C_W * ((kappaAiry * Φ) ^ (1 - gammaFR f r) +
            (kappaAiry * (m : ℝ)) ^ (1 - gammaFR f r)) := by ring
      _ ≤ ε / 4 := hmW
  have hI_diff : |(∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t) -
      normFSrc C.src f r c * (2 * normC f r * ∫ u, d.Wr u)| ≤ normFSrc C.src f r c * ε := by
    have htr : |(∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t) -
        normFSrc C.src f r c * (2 * normC f r * ∫ u, d.Wr u)| ≤
        |(∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t) -
          ∫ t in tS..tΦ, combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t| +
        |(∫ t in tS..tΦ, combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t) -
          normFSrc C.src f r c *
            (2 * normC f r * ∫ u in (-(kappaAiry * Φ))..(kappaAiry * (m : ℝ)), d.Wr u)| +
        |normFSrc C.src f r c *
          (2 * normC f r * (∫ u in (-(kappaAiry * Φ))..(kappaAiry * (m : ℝ)), d.Wr u) -
            2 * normC f r * ∫ u, d.Wr u)| := by
      calc |(∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t) -
              normFSrc C.src f r c * (2 * normC f r * ∫ u, d.Wr u)|
          = |((∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t) -
                ∫ t in tS..tΦ, combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t) +
              ((∫ t in tS..tΦ, combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t) -
                normFSrc C.src f r c *
                  (2 * normC f r * ∫ u in (-(kappaAiry * Φ))..(kappaAiry * (m : ℝ)), d.Wr u)) +
              normFSrc C.src f r c *
                (2 * normC f r * (∫ u in (-(kappaAiry * Φ))..(kappaAiry * (m : ℝ)), d.Wr u) -
                  2 * normC f r * ∫ u, d.Wr u)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_mul, abs_of_pos hFpos] at htr
    have hwin' := hwin.trans (mul_le_mul_of_nonneg_left he1le hFpos.le)
    have hW' := mul_le_mul_of_nonneg_left hWdiff hFpos.le
    linarith only [htr, hsp, hlobe', hband', hfar', hwin', hW', mul_pos hFpos hε]
  have hrw : (normFSrc C.src f r c)⁻¹ *
      (∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t) -
      2 * normC f r * ∫ u, d.Wr u =
      (normFSrc C.src f r c)⁻¹ *
        ((∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t) -
          normFSrc C.src f r c * (2 * normC f r * ∫ u, d.Wr u)) := by
    have := hFpos.ne'; field_simp
  rw [hrw, abs_mul, abs_of_pos (inv_pos.2 hFpos)]
  calc (normFSrc C.src f r c)⁻¹ *
        |(∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t) -
          normFSrc C.src f r c * (2 * normC f r * ∫ u, d.Wr u)|
      ≤ (normFSrc C.src f r c)⁻¹ * (normFSrc C.src f r c * ε) :=
        mul_le_mul_of_nonneg_left hI_diff (inv_pos.2 hFpos).le
    _ = ε := inv_mul_cancel_left₀ hFpos.ne' ε

/-- **Vacuum identity of `K7` for general `(f, r)` and any `CommonSource`** (`pmix:crossing` (b)):
`TestClass C.src` membership and `|g_vac + π ∫_0^∞ h_r^{(p)} V_s dt| ≤ ‖λ‖_TV`. -/
theorem gVac_bounds_FR_src (C : CommonSource) (bd : BumpData) {f r n : ℕ} (hf : 1 ≤ f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' →
      TestClass C.src (c / 12) (frBumpGN C.src.triv bd d c N') ∧
      |C.src.gVac (c / 12) (frBumpGN C.src.triv bd d c N') + π * (∫ t in Ioi 0,
        combProfile c (d.bumpComb bd c N') t * C.src.cardyV (c / 12) t)| ≤ C.src.tv := by
  filter_upwards [bumpComb_k7W hf C.src.triv bd hK hA, bumpComb_innerCombHyp hf bd hK hA,
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (12 * C.a₀)]
    with c hK7 hI hc hcA0 d hd N' hN'
  have hcA : C.a₀ ≤ c / 12 := by linarith
  obtain ⟨hTest, hid, hn⟩ := k7_src hc (C.at_ hcA) (hI d hd N' hN') (hK7 d hd N' hN')
  refine ⟨hTest, ?_⟩
  have hre := congrArg Complex.re hid
  rw [Complex.ofReal_re, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  have h3 := (Complex.abs_re_le_norm _).trans hn
  have htriv_w : C.src.triv.w = C.src.w := rfl
  unfold frBumpGN
  rw [htriv_w]
  convert h3 using 2
  linarith only [hre]

/-- **Second display of `pmix:fixed-transfer` (`pmix:vac`), two-sided integral limit**:
`|(normFSrc C.src f r c)⁻¹ * ∫ Ψ_{g_w}^{src} du - C_{f,r} ∫ W_{f,r} du| ≤ ε`, uniformly on `𝒦`. -/
theorem vacuum_integral_limit_FR_src (C : CommonSource) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦,
      |(normFSrc C.src f r c)⁻¹ * (∫ u, psiAirySrc C.src c (frBumpG C.src.triv d c) u) -
        normC f r * ∫ u, d.Wr u| ≤ ε := by
  have hf := one_le_f_of_cond hfr
  have hπ := Real.pi_pos
  have htv := (C.at_ (le_refl C.a₀)).tv_pos
  filter_upwards [vacuum_core_FR_src C (probBump C.src.triv) hfr hK hA hε,
    gVac_bounds_FR_src C (probBump C.src.triv) hf hK hA,
    eventually_gt_atTop (0 : ℝ),
    normFSrc_eventually_ge C hfr (C.src.tv / (π * ε))] with c hV hg hc hFbig d hd
  have hFpos := normFSrc_pos C f r hc
  have hN := le_bumpCut (probBump C.src.triv) (f + n) c
  have hV' := hV d hd _ hN
  have hg' := (hg d hd _ hN).2
  have hge : frBumpG C.src.triv d c =
      frBumpGN C.src.triv (probBump C.src.triv) d c (bumpCut (probBump C.src.triv) (f + n) c) := rfl
  rw [integral_psiAirySrc C.src hc, hge]
  set I := ∫ t in Ioi 0,
    combProfile c (d.bumpComb (probBump C.src.triv) c
      (bumpCut (probBump C.src.triv) (f + n) c)) t * C.src.cardyV (c / 12) t
  set gv := C.src.gVac (c / 12)
    (frBumpGN C.src.triv (probBump C.src.triv) d c (bumpCut (probBump C.src.triv) (f + n) c))
  have hsplit : (normFSrc C.src f r c)⁻¹ * (-gv / (2 * π)) - normC f r * ∫ u, d.Wr u =
      ((normFSrc C.src f r c)⁻¹ * I - 2 * normC f r * ∫ u, d.Wr u) / 2 -
      (gv + π * I) / (2 * π * normFSrc C.src f r c) := by
    have := hFpos.ne'; field_simp; ring
  rw [hsplit]
  have h1 : |(gv + π * I) / (2 * π * normFSrc C.src f r c)| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π * normFSrc C.src f r c),
      div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hFbig
    linarith only [hg', hFbig]
  have hdiv : |((normFSrc C.src f r c)⁻¹ * I - 2 * normC f r * ∫ u, d.Wr u) / 2| =
      |(normFSrc C.src f r c)⁻¹ * I - 2 * normC f r * ∫ u, d.Wr u| / 2 := by
    rw [abs_div, abs_of_pos (a := (2 : ℝ)) two_pos]
  calc |((normFSrc C.src f r c)⁻¹ * I - 2 * normC f r * ∫ u, d.Wr u) / 2 -
          (gv + π * I) / (2 * π * normFSrc C.src f r c)|
      ≤ |((normFSrc C.src f r c)⁻¹ * I - 2 * normC f r * ∫ u, d.Wr u) / 2| +
        |(gv + π * I) / (2 * π * normFSrc C.src f r c)| := abs_sub _ _
    _ = |(normFSrc C.src f r c)⁻¹ * I - 2 * normC f r * ∫ u, d.Wr u| / 2 +
        |(gv + π * I) / (2 * π * normFSrc C.src f r c)| := by rw [hdiv]
    _ ≤ ε / 2 + ε / 2 := add_le_add (by linarith only [hV']) h1
    _ = ε := by ring

/-- **Proposition PM.9 (`pmix:vac`, fixed-design transfer for the common source class)** for general
`(f, r)` with `γ = 2f - 1/2 - r ≥ 3/2` (`r + 2 ≤ 2 f`) and any compact admissible family `𝒦` of
`FiniteRealDesign f r n`:
1. `g_w ∈ Ā_{w,src}` (`TestClass`), exponential decay, positivity for
   `t ≥ t_f + C_t c^{5/6 - 2γ/3}` and `t ≥ t_f + 1`, and `Ψ_{g_w}^{src} ∈ L¹(du)`;
2. locally uniform window limit `(F_{f,r}^{mix})⁻¹ Ψ_{g_w}^{src} → C_{f,r} W_{f,r}` on `[-R, R]`;
3. **two-sided** global integral limit
   `(F_{f,r}^{mix})⁻¹ ∫ Ψ_{g_w}^{src} du → C_{f,r} ∫ W_{f,r} du`;
4. uniform vacuum positivity `g_{w,vac,src} ≥ π C_{f,r} δ F_{f,r}^{mix}` whenever `∫ W_{f,r} ≤ -δ`. -/
theorem pmix_vac_fr_src (C : CommonSource) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    (∃ C_t : ℝ, 0 < C_t ∧ ∀ᶠ c : ℝ in atTop, 0 < c ∧ ∀ d ∈ 𝒦,
      TestClass C.src (c / 12) (frBumpG C.src.triv d c) ∧
      (∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ t : ℝ, 0 ≤ t →
        |frBumpG C.src.triv d c t| ≤
          C0 * Real.exp (-4 * π * Real.sqrt (c / 12 * t) - π * Real.sqrt (3 * t / c))) ∧
      (∀ t : ℝ, tAiry c d.q + C_t * c ^ (5 / 6 - 2 * gammaFR f r / 3) ≤ t →
        0 < frBumpG C.src.triv d c t) ∧
      (∀ t : ℝ, tAiry c d.q + 1 ≤ t → 0 < frBumpG C.src.triv d c t) ∧
      Integrable (psiAirySrc C.src c (frBumpG C.src.triv d c))) ∧
    (∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε → ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ u ∈ Icc (-R) R,
      |(normFSrc C.src f r c)⁻¹ * psiAirySrc C.src c (frBumpG C.src.triv d c) u -
        normC f r * d.Wr u| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c in atTop, ∀ d ∈ 𝒦,
      |(normFSrc C.src f r c)⁻¹ * (∫ u, psiAirySrc C.src c (frBumpG C.src.triv d c) u) -
        normC f r * ∫ u, d.Wr u| ≤ ε) ∧
    (∀ δ : ℝ, 0 < δ → (∀ d ∈ 𝒦, ∫ u, d.Wr u ≤ -δ) →
      ∀ᶠ c in atTop, ∀ d ∈ 𝒦,
        π * normC f r * δ * normFSrc C.src f r c ≤
          C.src.gVac (c / 12) (frBumpG C.src.triv d c)) := by
  obtain ⟨⟨C_t, hCt, h1⟩, -, -, -⟩ := proposition_V C.src.triv hfr hK hA
  refine ⟨⟨C_t, hCt, ?_⟩, ?_, fun ε hε => vacuum_integral_limit_FR_src C hfr hK hA hε, ?_⟩
  · filter_upwards [h1, eventually_ge_atTop (12 * C.a₀)] with c ⟨hc, hd_all⟩ hcA0
    have hcA : C.a₀ ≤ c / 12 := by linarith
    refine ⟨hc, fun d hd => ?_⟩
    obtain ⟨hT, hdec, hp1, hp2, -⟩ := hd_all d hd
    have hTs : TestClass C.src (c / 12) (frBumpG C.src.triv d c) :=
      (C.at_ hcA).testClass_of_trivial hT
    exact ⟨hTs, hdec, hp1, hp2, integrable_psiAirySrc hc (C.at_ hcA) hTs⟩
  · intro R hR ε hε
    filter_upwards [window_limit_FR_src C (probBump C.src.triv) hfr hK hA hR hε]
      with c hc d hd u hu
    exact hc d hd _ (le_bumpCut (probBump C.src.triv) (f + n) c) u hu
  · intro δ hδ hW
    have hCpos := normC_pos f r
    have hπ := Real.pi_pos
    filter_upwards [vacuum_integral_limit_FR_src C hfr hK hA (ε := normC f r * δ / 2)
      (by positivity), eventually_gt_atTop (0 : ℝ)] with c hc hc0 d hd
    have hFpos := normFSrc_pos C f r hc0
    have h := hc d hd
    rw [integral_psiAirySrc C.src hc0] at h
    have hupper := (abs_le.mp h).2
    have hWd := hW d hd
    have hle1 : (normFSrc C.src f r c)⁻¹ * (-C.src.gVac (c / 12) (frBumpG C.src.triv d c) / (2 * π)) ≤
        -(normC f r * δ / 2) := by
      have : normC f r * ∫ u, d.Wr u ≤ -(normC f r * δ) := by
        have := mul_le_mul_of_nonneg_left hWd hCpos.le; linarith
      linarith
    have hle2 : -C.src.gVac (c / 12) (frBumpG C.src.triv d c) / (2 * π) ≤
        -(normC f r * δ / 2) * normFSrc C.src f r c := by
      have := mul_le_mul_of_nonneg_left hle1 hFpos.le
      rw [mul_inv_cancel_left₀ hFpos.ne'] at this
      linarith
    have hle3 : -C.src.gVac (c / 12) (frBumpG C.src.triv d c) ≤
        -(π * normC f r * δ * normFSrc C.src f r c) := by
      have := mul_le_mul_of_nonneg_right hle2 (by positivity : (0 : ℝ) ≤ 2 * π)
      rw [div_mul_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)] at this
      linarith
    linarith

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.lemma_T_FR_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lemma_T_FR_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_vac_fr_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_vac_fr_src

/-- **`pmix:dominated` (a), `pmix:vac` fixed-design transfer for Laplace-positive signed shift
sources** (`positive_mixtures.tex:684`, `n' = n`, `V = V_n`, amplitude `A = src.ampl`). -/
theorem pmix_dominated_vac (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA0 : ∀ x : ℝ, 0 < x → 0 < src.ampl x) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    (∃ C_t : ℝ, 0 < C_t ∧ ∀ᶠ c : ℝ in atTop, 0 < c ∧ ∀ d ∈ 𝒦,
      TestClass src (c / 12) (frBumpG src.triv d c) ∧
      (∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ t : ℝ, 0 ≤ t →
        |frBumpG src.triv d c t| ≤
          C0 * Real.exp (-4 * π * Real.sqrt (c / 12 * t) - π * Real.sqrt (3 * t / c))) ∧
      (∀ t : ℝ, tAiry c d.q + C_t * c ^ (5 / 6 - 2 * gammaFR f r / 3) ≤ t →
        0 < frBumpG src.triv d c t) ∧
      (∀ t : ℝ, tAiry c d.q + 1 ≤ t → 0 < frBumpG src.triv d c t) ∧
      Integrable (psiAirySrc src c (frBumpG src.triv d c))) ∧
    (∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε → ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ u ∈ Icc (-R) R,
      |(normFSrc src f r c)⁻¹ * psiAirySrc src c (frBumpG src.triv d c) u -
        normC f r * d.Wr u| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c in atTop, ∀ d ∈ 𝒦,
      |(normFSrc src f r c)⁻¹ * (∫ u, psiAirySrc src c (frBumpG src.triv d c) u) -
        normC f r * ∫ u, d.Wr u| ≤ ε) ∧
    (∀ δ : ℝ, 0 < δ → (∀ d ∈ 𝒦, ∫ u, d.Wr u ≤ -δ) →
      ∀ᶠ c in atTop, ∀ d ∈ 𝒦,
        π * normC f r * δ * normFSrc src f r c ≤ src.gVac (c / 12) (frBumpG src.triv d c)) :=
  pmix_vac_fr_src (CommonSource.ofCriterion src hZ hA0) hfr hK hA

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_vac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_vac

end FormalResearch.ModularBootstrap.Mixtures
