module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7WredB
public import FormalResearch.Special.AiryCftZeros

/-!
# FIVE-U package E7, part 11: the reduced window factor `S_red`

`Re W_D^tip(u) = -(u - u_1) S_red(u)` with `u_1 = a_1 - d`, where `S_red := -dslope (Re W) u_1` is **continuous on `ℝ`** and
**strictly positive on `u ≥ a_N`** (`N = N_split`; the window `u = -κσ̂(x)`, `x ≤ x_split`, lies there).  Away from `u_1`
positivity is `window_eq_neg_mul_pos'`; at `u_1` it is a local computation: near `u_1` (no zero `a_k`, `k ≥ 2`)
`S_red = (dslope Ai a_1)^2 · Re(tail)`, both factors continuous and positive at `u_1`.  Class: proved.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE8 FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- The real window product `u ↦ Re W(u)` of the tapered Airy product with sites `uS` and widths `eS` and first zero `a_1 - d`
(abstract form, `FIVE-W` U9). -/
noncomputable def wRealG (uS eS : ℕ → ℝ) (d u : ℝ) : ℝ :=
  (airyWindowProd 1 (airyZero 1 - d) uS eS (u : ℂ)).re

/-- The reduced window factor `S_red = -dslope (Re W) u_1` (abstract form). -/
noncomputable def SredG (uS eS : ℕ → ℝ) (d u : ℝ) : ℝ := -dslope (wRealG uS eS d) (airyZero 1 - d) u

/-- The real window product `u ↦ Re W_D^tip(u)`. -/
noncomputable def wReal (P : UpperParams) (c d u : ℝ) : ℝ := (Wtip P c d (u : ℂ)).re

/-- The reduced window factor. -/
noncomputable def Sred (P : UpperParams) (c d u : ℝ) : ℝ := -dslope (wReal P c d) (airyZero 1 - d) u

/-- The real window product over `D : UpperDatum`. -/
noncomputable def wRealOf (D : UpperDatum) (P : UpperParams) (c d u : ℝ) : ℝ := (WtipOf D P c d (u : ℂ)).re

/-- The reduced window factor over `D : UpperDatum`. -/
noncomputable def SredOf (D : UpperDatum) (P : UpperParams) (c d u : ℝ) : ℝ :=
  -dslope (wRealOf D P c d) (airyZero 1 - d) u

lemma wReal_eq_G (P : UpperParams) (c d : ℝ) :
    wReal P c d = wRealG (uSite P.toCutoffParams c) (epsU P c) d := rfl

lemma Sred_eq_G (P : UpperParams) (c d : ℝ) :
    Sred P c d = SredG (uSite P.toCutoffParams c) (epsU P c) d := rfl

lemma wRealOf_eq_G (D : UpperDatum) (P : UpperParams) (c d : ℝ) :
    wRealOf D P c d = wRealG (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c) d := rfl

lemma SredOf_eq_G (D : UpperDatum) (P : UpperParams) (c d : ℝ) :
    SredOf D P c d = SredG (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c) d := rfl

lemma airyZero_le_two {N : ℕ} (hN : 2 ≤ N) : airyZero N ≤ airyZero 2 := airyZero_anti (by omega) hN

lemma differentiable_wRealG {uS eS : ℕ → ℝ} (d : ℝ) (hH : AiryProdTailHypothesis 1 uS eS) :
    Differentiable ℝ (wRealG uS eS d) := by
  have hWd : Differentiable ℂ (airyWindowProd 1 (airyZero 1 - d) uS eS) :=
    airyWindowProd_differentiable 1 le_rfl _ _ _ hH
  have h1 : Differentiable ℝ (fun u : ℝ => airyWindowProd 1 (airyZero 1 - d) uS eS (u : ℂ)) :=
    fun u => (hWd u).hasDerivAt.comp_ofReal.differentiableAt
  exact Complex.reCLM.differentiable.comp h1

lemma differentiable_wReal (P : UpperParams) (c d : ℝ) : Differentiable ℝ (wReal P c d) :=
  differentiable_wRealG d (wtip_tail_hyp P c)

/-- Positivity of all tail numerators at a real `u ≥ a_N`, abstract form (`FIVE-W` U9): positive widths on `2 ≤ k ≤ 2N`, WKB sites and
zero widths beyond `2N`, and `N ≥ N_0` with `u_k^W < a_N` for `k > N ≥ N_0`. -/
lemma tail_numer_posG {uS eS : ℕ → ℝ} {N N0 : ℕ} (hN0N : N0 ≤ N)
    (hN0 : ∀ N k : ℕ, N0 ≤ N → N < k → uWKB k < airyZero N)
    (hpos : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * N → 0 < eS k) (hu : ∀ k : ℕ, 2 * N < k → uS k = uWKB k)
    (he : ∀ k : ℕ, 2 * N < k → eS k = 0) :
    ∀ u : ℝ, airyZero N ≤ u → ∀ k : ℕ, 1 < k → 0 < (u - uS k) ^ 2 + eS k ^ 2 := by
  intro u hu' k hk
  by_cases hk2 : k ≤ 2 * N
  · have := hpos k (by omega) hk2
    have h2 := sq_nonneg (u - uS k)
    have h3 : 0 < eS k ^ 2 := by positivity
    linarith
  · rw [he k (by omega), hu k (by omega)]
    have hlt := hN0 N k hN0N (by omega)
    have : 0 < u - uWKB k := by linarith
    positivity

/-- Positivity of all tail numerators at a real `u ≥ a_N` (`N = N_split` large). -/
lemma tail_numer_pos (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → (∀ k : ℕ, 2 ≤ k → 0 < epsPrime P c k) →
      2 ≤ Nsplit P.toCutoffParams c ∧ ∀ u : ℝ, airyZero (Nsplit P.toCutoffParams c) ≤ u →
        ∀ k : ℕ, 1 < k → 0 < (u - uSite P.toCutoffParams c k) ^ 2 + epsU P c k ^ 2 := by
  obtain ⟨N0, hN0⟩ := uWKB_lt_airyZero
  obtain ⟨c1e, hc1e, he⟩ := epsU_pos P hν
  have hν0 := P.toCutoffParams.ν0_pos
  refine ⟨max c1e (2 * ((N0 : ℝ) + 2) / P.toCutoffParams.ν0), le_trans hc1e (le_max_left _ _),
    fun c hc hpos => ?_⟩
  have hce : c1e ≤ c := (le_max_left _ _).trans hc
  have hcN : 2 * ((N0 : ℝ) + 2) / P.toCutoffParams.ν0 ≤ c := (le_max_right _ _).trans hc
  have hcN' : 2 / P.toCutoffParams.ν0 ≤ c := by
    refine le_trans ?_ hcN
    exact div_le_div_of_nonneg_right (by nlinarith [(by positivity : (0 : ℝ) ≤ N0)]) hν0.le
  have hNge := (nsplit_ge P.toCutoffParams hcN').2
  have hNbig : (N0 : ℝ) + 2 ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have : (N0 : ℝ) + 2 ≤ P.toCutoffParams.ν0 * c / 2 := by
      rw [div_le_iff₀ hν0] at hcN
      linarith
    linarith
  have hN2 : 2 ≤ Nsplit P.toCutoffParams c := by
    have : (2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by
      linarith [(by positivity : (0 : ℝ) ≤ N0)]
    exact_mod_cast this
  have hN0N : N0 ≤ Nsplit P.toCutoffParams c := by
    have : (N0 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨hN2, tail_numer_posG hN0N hN0 (fun k hk1 hk2 => he c hce hpos k hk1 hk2) (fun k hk => ?_) (fun k hk => ?_)⟩
  · unfold uSite
    have h1 : ¬ k ≤ Nsplit P.toCutoffParams c := by omega
    simp only [h1, hk.not_ge, ↓reduceIte]
  · unfold epsU
    have : ¬ (2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c) := fun h => by omega
    simp only [this, ↓reduceIte]

/-- Positivity of all tail numerators at a real `u ≥ a_N` over `D : UpperDatum` (`FIVE-W` U9). -/
lemma tail_numer_posOf (D : UpperDatum) (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → (∀ k : ℕ, 2 ≤ k → 0 < epsPrimeOf D P c k) →
      2 ≤ Nsplit P.toCutoffParams c ∧ ∀ u : ℝ, airyZero (Nsplit P.toCutoffParams c) ≤ u →
        ∀ k : ℕ, 1 < k → 0 < (u - uSiteOf D.toOuterTipDatum P.toCutoffParams c k) ^ 2 + epsUOf D P c k ^ 2 := by
  obtain ⟨N0, hN0⟩ := uWKB_lt_airyZero
  obtain ⟨c1e, hc1e, he⟩ := epsUOf_pos D P hν
  have hν0 := P.toCutoffParams.ν0_pos
  refine ⟨max c1e (2 * ((N0 : ℝ) + 2) / P.toCutoffParams.ν0), le_trans hc1e (le_max_left _ _),
    fun c hc hpos => ?_⟩
  have hce : c1e ≤ c := (le_max_left _ _).trans hc
  have hcN : 2 * ((N0 : ℝ) + 2) / P.toCutoffParams.ν0 ≤ c := (le_max_right _ _).trans hc
  have hcN' : 2 / P.toCutoffParams.ν0 ≤ c := by
    refine le_trans ?_ hcN
    exact div_le_div_of_nonneg_right (by nlinarith [(by positivity : (0 : ℝ) ≤ N0)]) hν0.le
  have hNge := (nsplit_ge P.toCutoffParams hcN').2
  have hNbig : (N0 : ℝ) + 2 ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have : (N0 : ℝ) + 2 ≤ P.toCutoffParams.ν0 * c / 2 := by
      rw [div_le_iff₀ hν0] at hcN
      linarith
    linarith
  have hN2 : 2 ≤ Nsplit P.toCutoffParams c := by
    have : (2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by
      linarith [(by positivity : (0 : ℝ) ≤ N0)]
    exact_mod_cast this
  have hN0N : N0 ≤ Nsplit P.toCutoffParams c := by
    have : (N0 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨hN2, tail_numer_posG hN0N hN0 (fun k hk1 hk2 => he c hce hpos k hk1 hk2) (fun k hk => ?_) (fun k hk => ?_)⟩
  · unfold uSiteOf
    have h1 : ¬ k ≤ Nsplit P.toCutoffParams c := by omega
    simp only [h1, hk.not_ge, ↓reduceIte]
  · unfold epsUOf
    have : ¬ (2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c) := fun h => by omega
    simp only [this, ↓reduceIte]

/-- **The reduced window factor, abstract form** (`FIVE-W` U9): for sites `uS` and widths `eS` satisfying the tail hypothesis and
with all tail numerators positive at real `u ≥ a_N` (`2 ≤ N`), `S_red` is continuous, positive on `u ≥ a_N`, and
`Re W(u) = -(u - u_1) S_red(u)` for every real `u` (`|d| ≤ 1/100`). -/
theorem sred_specG {uS eS : ℕ → ℝ} {N : ℕ} (d : ℝ) (hd : |d| ≤ 1 / 100) (hN2 : 2 ≤ N)
    (hH : AiryProdTailHypothesis 1 uS eS)
    (hnum : ∀ u : ℝ, airyZero N ≤ u → ∀ k : ℕ, 1 < k → 0 < (u - uS k) ^ 2 + eS k ^ 2) :
    Continuous (SredG uS eS d) ∧ (∀ u : ℝ, airyZero N ≤ u → 0 < SredG uS eS d u) ∧
      ∀ u : ℝ, wRealG uS eS d u = -(u - (airyZero 1 - d)) * SredG uS eS d u := by
  set a : ℝ := airyZero 1 - d with ha
  have ha1 := airyZero_one
  have ha2 := airyZero_two
  have hd' := abs_le.mp hd
  have hNa : airyZero N ≤ airyZero 2 := airyZero_le_two hN2
  have hu1N : airyZero N ≤ a := by rw [ha]; linarith [ha2.2, ha1.1, hd'.2]
  have ha2lt : airyZero 2 < a := by rw [ha]; linarith [ha2.2, ha1.1, hd'.2]
  -- the real value away from `a`
  have hwpos : ∀ u : ℝ, airyZero N ≤ u → ∃ S : ℝ, 0 < S ∧ wRealG uS eS d u = -(u - a) * S := by
    intro u hu
    obtain ⟨S, hS, hW⟩ := window_eq_neg_mul_pos' (f := 1) a hH u (fun k hk => hnum u hu k hk)
    refine ⟨S, hS, ?_⟩
    unfold wRealG
    rw [hW, Complex.ofReal_re]
  obtain ⟨S1, -, hw1⟩ := hwpos a hu1N
  have hwa : wRealG uS eS d a = 0 := by rw [hw1]; ring
  have hwd := differentiable_wRealG d hH
  have hdsl : ∀ u : ℝ, u ≠ a → dslope (wRealG uS eS d) a u = (u - a)⁻¹ * wRealG uS eS d u := by
    intro u hu
    rw [dslope_of_ne _ hu, slope_def_field, hwa, sub_zero]
    ring
  have hcont : Continuous (SredG uS eS d) := by
    unfold SredG
    refine (continuous_iff_continuousAt.2 fun u => ?_).neg
    by_cases hu : u = a
    · rw [hu]; exact continuousAt_dslope_same.2 (hwd a)
    · exact (continuousAt_dslope_of_ne hu).2 hwd.continuous.continuousAt
  have hid : ∀ u : ℝ, wRealG uS eS d u = -(u - a) * SredG uS eS d u := by
    intro u
    by_cases hu : u = a
    · rw [hu, hwa]; ring
    · have := hdsl u hu
      unfold SredG
      rw [this]
      field_simp [sub_ne_zero.mpr hu]
  refine ⟨hcont, ?_, hid⟩
  intro u hu
  by_cases hua : u = a
  swap
  · obtain ⟨S, hS, hw⟩ := hwpos u hu
    have h1 := hid u
    have hne : u - a ≠ 0 := sub_ne_zero.mpr hua
    rw [hw] at h1
    have : S = SredG uS eS d u := by
      have := mul_left_cancel₀ (neg_ne_zero.2 hne) h1
      exact this
    rw [← this]; exact hS
  -- the point `a = u_1`
  rw [hua]
  set T : ℝ → ℝ := fun u => (airyProdTail 1 (uS) (eS) (u : ℂ)).re with hT
  set g : ℝ → ℝ := dslope airyAi (airyZero 1) with hg
  have hAiAt : ∀ x : ℝ, HasDerivAt airyAi (airyAi' x) x := hasDerivAt_airyAi
  have hgc : ContinuousAt g a := by
    by_cases h : a = airyZero 1
    · rw [h]; exact continuousAt_dslope_same.2 (hAiAt _).differentiableAt
    · exact (continuousAt_dslope_of_ne h).2 (hAiAt a).continuousAt
  have hUopen : IsOpen {z : ℂ | airyZero 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub : {z : ℂ | airyZero 2 < z.re} ⊆ {u : ℂ | ∀ k : ℕ, 1 < k → u ≠ (airyZero k : ℂ)} := by
    intro z hz k hk hzk
    have h1 := airyZero_le_two (N := k) (by omega)
    have h2 : z.re = airyZero k := by rw [hzk]; simp
    change airyZero 2 < z.re at hz
    linarith
  have hdiffT := (differentiableOn_airyProdTail 1 (uS) (eS) hH).mono hsub
  have hcz : ContinuousAt (airyProdTail 1 (uS) (eS)) (a : ℂ) :=
    (hdiffT.differentiableAt (hUopen.mem_nhds (by simpa using ha2lt))).continuousAt
  have hTc : ContinuousAt T a :=
    Complex.continuous_re.continuousAt.comp (hcz.comp Complex.continuous_ofReal.continuousAt)
  have hne_k : ∀ u : ℝ, airyZero 2 < u → ∀ k : ℕ, 1 < k → u ≠ airyZero k := by
    intro u hu k hk h
    have := airyZero_le_two (N := k) (by omega)
    linarith
  have hTpos : 0 < T a := by
    obtain ⟨Pp, hPp, hPe⟩ := airyProdTail_real_pos' hH (u := a) (hne_k a ha2lt) (hnum a hu1N)
    simp only [hT, hPe, Complex.ofReal_re]
    exact hPp
  have hAneg : a < 0 := by rw [ha]; linarith [ha1.2, hd'.1]
  have hga : g a ≠ 0 := by
    by_cases h : a = airyZero 1
    · have hderiv : airyAi' (airyZero 1) ≠ 0 := fun h0 =>
        airyAi_ne_zero_of_deriv_zero h0 (airyAi_airyZero 1)
      simp only [hg, h, dslope_same, (hAiAt _).deriv]
      exact hderiv
    · simp only [hg, dslope_of_ne _ h, slope_def_field, airyAi_airyZero 1, sub_zero]
      refine div_ne_zero ?_ (sub_ne_zero.mpr h)
      intro h0
      obtain ⟨n, hn, hun⟩ := exists_airyZero_eq h0 hAneg.le
      by_cases hn1 : n = 1
      · subst hn1; exact h hun
      · have := airyZero_le_two (N := n) (by omega)
        linarith
  have hne1 : ∀ᶠ u in 𝓝[≠] a, u ≠ airyZero 1 := by
    by_cases h : a = airyZero 1
    · filter_upwards [self_mem_nhdsWithin] with u hu
      rw [← h]; exact hu
    · exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
  have hn2 : ∀ᶠ u in 𝓝[≠] a, airyZero 2 < u :=
    (eventually_gt_nhds ha2lt).filter_mono nhdsWithin_le_nhds
  have heq : ∀ᶠ u in 𝓝[≠] a, SredG uS eS d u = g u ^ 2 * T u := by
    filter_upwards [self_mem_nhdsWithin, hne1, hn2] with u hu_ne hu1 hu2
    have hua' : u ≠ a := hu_ne
    have hunk := hne_k u hu2
    have huall : ∀ n : ℕ, 1 ≤ n → (u : ℂ) ≠ (airyZero n : ℂ) := fun n hn h => by
      have h' : u = airyZero n := by exact_mod_cast h
      by_cases hn1 : n = 1
      · subst hn1; exact hu1 h'
      · exact hunk n (by omega) h'
    have hnu : airyZero N ≤ u := by linarith
    obtain ⟨Pp, hPp, hPe⟩ := airyProdTail_real_pos' hH (u := u) hunk (fun k hk => hnum u hnu k hk)
    have hW := airyWindowProd_eq_of_ne 1 a (uS) (eS) huall
    have hwu : wRealG uS eS d u = -(airyAi u) ^ 2 * (u - a) / (u - airyZero 1) ^ 2 * Pp := by
      unfold wRealG
      rw [hW, hPe]
      have : (-airyAiC (u : ℂ) ^ 2 * ((u : ℂ) - (a : ℂ)) /
          (∏ k ∈ Finset.Icc 1 1, ((u : ℂ) - (airyZero k : ℂ)) ^ 2) * (Pp : ℂ)) =
          ((-(airyAi u) ^ 2 * (u - a) / (u - airyZero 1) ^ 2 * Pp : ℝ) : ℂ) := by
        simp only [Finset.Icc_self, Finset.prod_singleton, airyAiC_ofReal]
        push_cast; ring
      rw [this, Complex.ofReal_re]
    have h1 := hid u
    rw [hwu] at h1
    have hne : u - a ≠ 0 := sub_ne_zero.mpr hua'
    have hne1' : u - airyZero 1 ≠ 0 := sub_ne_zero.mpr hu1
    have hTu : T u = Pp := by simp only [hT, hPe, Complex.ofReal_re]
    have hgu : g u = airyAi u / (u - airyZero 1) := by
      simp only [hg, dslope_of_ne _ hu1, slope_def_field, airyAi_airyZero 1, sub_zero]
    rw [hTu, hgu]
    have h2 : (u - a) * SredG uS eS d u = (u - a) * ((airyAi u / (u - airyZero 1)) ^ 2 * Pp) := by
      field_simp
      field_simp at h1
      linarith
    exact mul_left_cancel₀ hne h2
  have h1 := (hcont.continuousAt (x := a)).tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  have h2 : Tendsto (fun u => g u ^ 2 * T u) (𝓝[≠] a) (𝓝 (g a ^ 2 * T a)) :=
    ((hgc.pow 2).mul hTc).tendsto.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique_of_eventuallyEq h1 h2 heq
  rw [this]
  have : 0 < g a ^ 2 := by positivity
  positivity

/-- `Re W_D^tip(u) = -(u - u_1) S_red(u)` with `S_red` continuous and positive on `u ≥ a_{N_split}`
(Virasoro instance of `sred_specG`). -/
theorem sred_spec (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → (∀ k : ℕ, 2 ≤ k → 0 < epsPrime P c k) → ∀ d : ℝ, |d| ≤ 1 / 100 →
      Continuous (Sred P c d) ∧
      (∀ u : ℝ, airyZero (Nsplit P.toCutoffParams c) ≤ u → 0 < Sred P c d u) ∧
      ∀ u : ℝ, wReal P c d u = -(u - (airyZero 1 - d)) * Sred P c d u := by
  obtain ⟨c1, hc1, h⟩ := tail_numer_pos P hν
  refine ⟨c1, hc1, fun c hc hpos d hd => ?_⟩
  obtain ⟨hN2, hnum⟩ := h c hc hpos
  exact sred_specG d hd hN2 (wtip_tail_hyp P c) hnum

/-- **`Re W_D^{tip,(D)}(u) = -(u - u_1) S_red^{(D)}(u)`** over `D : UpperDatum` (`FIVE-W` U9; instance of `sred_specG`). -/
theorem sred_specOf (D : UpperDatum) (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → (∀ k : ℕ, 2 ≤ k → 0 < epsPrimeOf D P c k) → ∀ d : ℝ, |d| ≤ 1 / 100 →
      Continuous (SredOf D P c d) ∧
      (∀ u : ℝ, airyZero (Nsplit P.toCutoffParams c) ≤ u → 0 < SredOf D P c d u) ∧
      ∀ u : ℝ, wRealOf D P c d u = -(u - (airyZero 1 - d)) * SredOf D P c d u := by
  obtain ⟨c1, hc1, h⟩ := tail_numer_posOf D P hν
  refine ⟨c1, hc1, fun c hc hpos d hd => ?_⟩
  obtain ⟨hN2, hnum⟩ := h c hc hpos
  exact sred_specG d hd hN2 (wtip_tail_hypOf D P c) hnum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sred_specOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sred_specOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sred_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sred_spec

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tail_numer_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_numer_pos

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
