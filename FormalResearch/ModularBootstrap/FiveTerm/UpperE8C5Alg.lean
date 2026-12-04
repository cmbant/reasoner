module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Arc
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Vac

/-!
# FIVE-U package E8, part 33: exact algebra of the cell value `Π_n(0)` (step C5.1)

`Π_n(0) = Q_n T_n / g_n` (`wtip_at_zero`) with `Q_n = (a_n - u_n)² + ε_n²`, `g_n = a_1 - a_n` and `T_n` the Airy tail omitting `n`.
`tail_split` splits `T_n` multiplicatively, without logarithms and without any positivity hypothesis on the factors:
`T_n = (∏_{2 ≤ k ≤ L, k ≠ n} (1 + ε_k²/(a_n - a_k)²)) (1 + R)` with `|R| ≤ exp S - 1`, where `S` bounds all partial sums of the
displacement terms `defectTerm = 2|δ_k|/|a_n - a_k| + δ_k²/(a_n - a_k)²` (`δ_k = a_k - u_k`) and `ε_k = 0` for `k > L`.
The factor identity behind it is `factor_ratio_sub_one`: `|((x+δ)² + ε²)/(x² + ε²) - 1| ≤ 2|δ|/|x| + δ²/x²`.
`pi0_split` states the result for `Pi0 P c n`.  The comb product `∏ (1 + ε_k²/x_k²)` is then analysed in step C5.3.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special

/-- `|((x+δ)² + ε²)/(x² + ε²) - 1| ≤ 2|δ|/|x| + δ²/x²`. -/
lemma factor_ratio_sub_one {x δ ε : ℝ} (hx : x ≠ 0) :
    |((x + δ) ^ 2 + ε ^ 2) / (x ^ 2 + ε ^ 2) - 1| ≤ 2 * |δ| / |x| + δ ^ 2 / x ^ 2 := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hD : 0 < x ^ 2 + ε ^ 2 := by positivity
  have e : ((x + δ) ^ 2 + ε ^ 2) / (x ^ 2 + ε ^ 2) - 1 = (2 * x * δ + δ ^ 2) / (x ^ 2 + ε ^ 2) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hD]
  have hnum : |2 * x * δ + δ ^ 2| ≤ 2 * |x| * |δ| + δ ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg δ)]
  have hxa : 0 < |x| := abs_pos.mpr hx
  calc |2 * x * δ + δ ^ 2| / (x ^ 2 + ε ^ 2) ≤ (2 * |x| * |δ| + δ ^ 2) / (x ^ 2 + ε ^ 2) :=
        div_le_div_of_nonneg_right hnum hD.le
    _ ≤ (2 * |x| * |δ| + δ ^ 2) / x ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hx2 (by nlinarith only [sq_nonneg ε])
    _ = 2 * |δ| / |x| + δ ^ 2 / x ^ 2 := by
        rw [← sq_abs x]; field_simp

/-- The displacement term of the factor `k` at the node `a_n` (zero unless `2 ≤ k`, `k ≠ n`). -/
noncomputable def defectTerm (u : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if 2 ≤ k ∧ k ≠ n then
    2 * |airyZero k - u k| / |airyZero n - airyZero k| + (airyZero k - u k) ^ 2 / (airyZero n - airyZero k) ^ 2
  else 0

lemma defectTerm_nonneg (u : ℕ → ℝ) (n k : ℕ) : 0 ≤ defectTerm u n k := by
  unfold defectTerm
  split_ifs
  · positivity
  · exact le_rfl

/-- **Multiplicative splitting of the tail omitting `n`.** -/
lemma tail_split {u e : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u e) {n L : ℕ} (hn : 2 ≤ n)
    (hL : ∀ k : ℕ, L < k → e k = 0) {S : ℝ} (hsum : Summable (defectTerm u n))
    (hS : ∑' k, defectTerm u n k ≤ S) {T : ℝ}
    (hT : airyProdTailExcept 1 n u e (airyZero n : ℂ) = (T : ℂ)) :
    ∃ R : ℝ, T = (∏ k ∈ (Finset.Icc 2 L).erase n, (1 + e k ^ 2 / (airyZero n - airyZero k) ^ 2)) * (1 + R) ∧
      |R| ≤ Real.exp S - 1 := by
  have hn1 : 1 ≤ n := by omega
  have hne' : ∀ k : ℕ, 1 < k → k ≠ n → ((airyZero n : ℝ) : ℂ) ≠ (airyZero k : ℂ) := fun k hk hkn h =>
    airyZero_ne_of_ne hn1 (by omega) (Ne.symm hkn) (Complex.ofReal_injective h)
  have hP := hasProd_airyProdTailExcept (n := n) hH hne'
  rw [hT] at hP
  -- real factors
  set p : ℕ → ℝ := fun m => if 1 + 1 + m = n then 1 else
    ((airyZero n - u (1 + 1 + m)) ^ 2 + e (1 + 1 + m) ^ 2) / (airyZero n - airyZero (1 + 1 + m)) ^ 2 with hp
  have hfun : (fun m : ℕ => if 1 + 1 + m = n then (1 : ℂ) else
      airyProdFactor u e (1 + 1 + m) ((airyZero n : ℝ) : ℂ)) = fun m => ((p m : ℝ) : ℂ) := by
    funext m
    by_cases hs : 1 + 1 + m = n
    · simp [hp, hs]
    · simp [hp, hs, airyProdFactor_ofReal]
  rw [hfun] at hP
  have htend : Tendsto (fun s : Finset ℕ => ∏ b ∈ s, p b) atTop (𝓝 T) := by
    have h1 := (Complex.continuous_re.tendsto _).comp hP
    have e1 : ∀ s : Finset ℕ, (∏ b ∈ s, ((p b : ℝ) : ℂ)) = ((∏ b ∈ s, p b : ℝ) : ℂ) := fun s => by
      push_cast; rfl
    simp only [Function.comp_def, e1, Complex.ofReal_re] at h1
    exact h1
  -- the comb factors
  set cm : ℕ → ℝ := fun m => if 1 + 1 + m = n then 1 else
    1 + e (1 + 1 + m) ^ 2 / (airyZero n - airyZero (1 + 1 + m)) ^ 2 with hcm
  have hcm1 : ∀ m, 1 ≤ cm m := fun m => by
    simp only [hcm]; split_ifs
    · exact le_rfl
    · have : 0 ≤ e (1 + 1 + m) ^ 2 / (airyZero n - airyZero (1 + 1 + m)) ^ 2 := by positivity
      linarith
  have hcm0 : ∀ m, 0 < cm m := fun m => lt_of_lt_of_le one_pos (hcm1 m)
  set Tc : ℝ := ∏ m ∈ Finset.range (L - 1), cm m with hTc
  have hTc1 : 1 ≤ Tc := by
    have : ∏ m ∈ Finset.range (L - 1), (1 : ℝ) ≤ Tc :=
      Finset.prod_le_prod₀ (f := fun _ => (1 : ℝ)) (g := cm) (fun _ _ => zero_le_one) fun m _ => hcm1 m
    simpa using this
  have hTc0 : 0 < Tc := lt_of_lt_of_le one_pos hTc1
  have hcm_out : ∀ m, L - 1 ≤ m → cm m = 1 := fun m hm => by
    simp only [hcm]; split_ifs with h1
    · rfl
    · have : e (1 + 1 + m) = 0 := hL _ (by omega)
      rw [this]; simp
  -- the ratio factors
  set q : ℕ → ℝ := fun m => p m / cm m with hq
  have hqd : ∀ m, |q m - 1| ≤ defectTerm u n (1 + 1 + m) := by
    intro m
    by_cases hs : 1 + 1 + m = n
    · have : q m = 1 := by simp [hq, hp, hcm, hs]
      rw [this]; simp only [sub_self, abs_zero]; exact defectTerm_nonneg _ _ _
    · have hx : airyZero n - airyZero (1 + 1 + m) ≠ 0 := by
        have := airyZero_ne_of_ne hn1 (by omega : 1 ≤ 1 + 1 + m) (Ne.symm hs)
        exact sub_ne_zero.mpr this
      have hx2 : 0 < (airyZero n - airyZero (1 + 1 + m)) ^ 2 := by positivity
      have hqe : q m = (((airyZero n - airyZero (1 + 1 + m)) + (airyZero (1 + 1 + m) - u (1 + 1 + m))) ^ 2 +
          e (1 + 1 + m) ^ 2) / ((airyZero n - airyZero (1 + 1 + m)) ^ 2 + e (1 + 1 + m) ^ 2) := by
        simp only [hq, hp, hcm, hs, ↓reduceIte]
        have : (airyZero n - airyZero (1 + 1 + m)) + (airyZero (1 + 1 + m) - u (1 + 1 + m)) =
          airyZero n - u (1 + 1 + m) := by ring
        rw [this]
        field_simp
      have hdt : defectTerm u n (1 + 1 + m) =
          2 * |airyZero (1 + 1 + m) - u (1 + 1 + m)| / |airyZero n - airyZero (1 + 1 + m)| +
            (airyZero (1 + 1 + m) - u (1 + 1 + m)) ^ 2 / (airyZero n - airyZero (1 + 1 + m)) ^ 2 := by
        have hc : 2 ≤ 1 + 1 + m ∧ 1 + 1 + m ≠ n := ⟨by omega, hs⟩
        unfold defectTerm
        simp only [show (2 ≤ 1 + 1 + m ∧ 1 + 1 + m ≠ n) = True from eq_true hc, ↓reduceIte]
      rw [hqe, hdt]
      exact factor_ratio_sub_one hx
  -- all `s ⊇ range (L-1)`: `∏_s p = Tc * ∏_s q`, and `|∏_s q - 1| ≤ exp S - 1`
  have hev : ∀ᶠ s : Finset ℕ in atTop, Finset.range (L - 1) ⊆ s := eventually_ge_atTop _
  have hprod : ∀ s : Finset ℕ, Finset.range (L - 1) ⊆ s → ∏ b ∈ s, p b = Tc * ∏ b ∈ s, q b := by
    intro s hs
    have h1 : ∏ b ∈ s, cm b = Tc := by
      rw [hTc]
      refine (Finset.prod_subset hs fun m _ hm => hcm_out m ?_).symm
      simpa using hm
    rw [← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp only [hq]; field_simp [(hcm0 m).ne']
  have hbound : ∀ s : Finset ℕ, |∏ b ∈ s, q b - 1| ≤ Real.exp S - 1 := by
    intro s
    have h := norm_prod_sub_one_le s (fun m => ((q m - 1 : ℝ) : ℂ))
    have e1 : (∏ i ∈ s, (1 + ((q i - 1 : ℝ) : ℂ))) = ((∏ i ∈ s, q i : ℝ) : ℂ) := by
      push_cast; refine Finset.prod_congr rfl fun i _ => ?_; ring
    rw [e1, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    refine h.trans ?_
    have hsm : ∑ i ∈ s, ‖((q i - 1 : ℝ) : ℂ)‖ ≤ S := by
      calc ∑ i ∈ s, ‖((q i - 1 : ℝ) : ℂ)‖ ≤ ∑ i ∈ s, defectTerm u n (1 + 1 + i) :=
            Finset.sum_le_sum fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hqd i
        _ = ∑ k ∈ s.map ⟨fun i => 1 + 1 + i, fun a b h => by simpa using h⟩, defectTerm u n k := by
            rw [Finset.sum_map]; rfl
        _ ≤ ∑' k, defectTerm u n k := hsum.sum_le_tsum _ fun k _ => defectTerm_nonneg _ _ _
        _ ≤ S := hS
    linarith [Real.exp_le_exp.mpr hsm]
  -- limit
  have hq_t : Tendsto (fun s : Finset ℕ => ∏ b ∈ s, q b) atTop (𝓝 (T / Tc)) := by
    have h1 := htend.div_const Tc
    refine h1.congr' ?_
    filter_upwards [hev] with s hs
    rw [hprod s hs]; field_simp
  have hlim : |T / Tc - 1| ≤ Real.exp S - 1 := by
    have ht : Tendsto (fun s : Finset ℕ => |∏ b ∈ s, q b - 1|) atTop (𝓝 |T / Tc - 1|) :=
      ((continuous_abs.comp (continuous_id.sub continuous_const)).tendsto _).comp hq_t
    exact le_of_tendsto' ht hbound
  refine ⟨T / Tc - 1, ?_, by simpa using hlim⟩
  have hTc' : Tc = ∏ k ∈ (Finset.Icc 2 L).erase n, (1 + e k ^ 2 / (airyZero n - airyZero k) ^ 2) := by
    have h1 : Tc = ∏ k ∈ Finset.Ico 2 (L + 1), (if k = n then 1 else
        1 + e k ^ 2 / (airyZero n - airyZero k) ^ 2) := by
      rw [hTc, Finset.prod_Ico_eq_prod_range]
      have : L + 1 - 2 = L - 1 := by omega
      rw [this]
    have h2 : Finset.Ico 2 (L + 1) = Finset.Icc 2 L := by
      ext; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [h1, h2]
    refine (Finset.prod_erase (Finset.Icc 2 L) (f := fun k => if k = n then (1 : ℝ) else
        1 + e k ^ 2 / (airyZero n - airyZero k) ^ 2) (a := n) (by simp)).symm.trans ?_
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [Finset.ne_of_mem_erase hk, ↓reduceIte]
  rw [← hTc']
  field_simp
  ring

/-- **`Π_n^{(D)}(0)` split over `D : UpperDatum`.** -/
lemma pi0_splitOf (D : OuterStrip.UpperDatum) (P : UpperParams) (c : ℝ) {n : ℕ} (hn : 2 ≤ n) {L : ℕ}
    (hL : ∀ k : ℕ, L < k → epsUOf D P c k = 0) {S : ℝ}
    (hsum : Summable (defectTerm (uSiteOf D.toOuterTipDatum P.toCutoffParams c) n))
    (hS : ∑' k, defectTerm (uSiteOf D.toOuterTipDatum P.toCutoffParams c) n k ≤ S) :
    ∃ R : ℝ, Pi0Of D P c n = ((airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 + epsUOf D P c n ^ 2) *
        ((∏ k ∈ (Finset.Icc 2 L).erase n, (1 + epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2)) * (1 + R)) /
        (airyZero 1 - airyZero n) ∧ |R| ≤ Real.exp S - 1 := by
  obtain ⟨T, -, hT, -, hpi⟩ := wtip_at_zeroOf D P c hn
  obtain ⟨R, hR, hR'⟩ := tail_split (wtip_tail_hypOf D P c) hn hL hsum hS hT
  exact ⟨R, by rw [hpi, hR], hR'⟩

/-- **`Π_n(0)` split.** -/
lemma pi0_split (P : UpperParams) (c : ℝ) {n : ℕ} (hn : 2 ≤ n) {L : ℕ}
    (hL : ∀ k : ℕ, L < k → epsU P c k = 0) {S : ℝ}
    (hsum : Summable (defectTerm (uSite P.toCutoffParams c) n))
    (hS : ∑' k, defectTerm (uSite P.toCutoffParams c) n k ≤ S) :
    ∃ R : ℝ, Pi0 P c n = ((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2) *
        ((∏ k ∈ (Finset.Icc 2 L).erase n, (1 + epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2)) * (1 + R)) /
        (airyZero 1 - airyZero n) ∧ |R| ≤ Real.exp S - 1 := by
  obtain ⟨T, -, hT, -, hpi⟩ := wtip_at_zero P c hn
  obtain ⟨R, hR, hR'⟩ := tail_split (wtip_tail_hyp P c) hn hL hsum hS hT
  exact ⟨R, by rw [hpi, hR], hR'⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.pi0_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi0_split

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
