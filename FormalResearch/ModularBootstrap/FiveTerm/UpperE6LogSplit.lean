module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6LogBD
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6LogSumm

/-!
# FIVE-U package E6, step S8 (D): splitting `log B_D(x)` into the zero-width sum and the width corrections

`tsum_shift_split`: `∑'_k g(k+2) = ∑_{k=2}^{M} g k + ∑'_m g(M+1+m)` (`M ≥ 1`, `k ↦ g(k+2)` summable).
`log_comb_decomp`: on `x > χ'_1`, `x ≥ x₀ > 0`, `x ≠ χ̃_k`, widths `|e_k| ≤ 1/8` with `∑ e_k²/(1+(x-χ̃_k)²) < ∞`,
`BDw e (x) = r > 0` and, with `F_k = log |T_{χ̃_k}(x)|`, for `1 ≤ K₁ ≤ M`,

`log r = F(χ'_1) + 2 ∑_{k=2}^{K₁} F_k + 2 (∑_{k=K₁+1}^{M} F_k + ∑'_m F_{M+1+m}) + ∑'_k (log Q_{k+2} - 2 F_{k+2})`,

the last series being the width corrections (`pairQ_log_corr_w`: `= log(1 + e²/(x-χ̃)²) + O(e²/(1+(x-χ̃)²))`).  Class: proved.
-/

@[expose] public section

open Set Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

lemma tsum_shift_split {g : ℕ → ℝ} (hg : Summable fun k : ℕ => g (k + 2)) {M : ℕ} (hM : 1 ≤ M) :
    ∑' k : ℕ, g (k + 2) = ∑ k ∈ Finset.Icc 2 M, g k + ∑' m : ℕ, g (M + 1 + m) := by
  have h := hg.sum_add_tsum_nat_add (M - 1)
  rw [← h]
  congr 1
  · rw [show Finset.Icc 2 M = Finset.Ico 2 (M + 1) by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by congr 1) (fun i _ => ?_)
    rw [add_comm]
  · refine tsum_congr (fun m => ?_)
    congr 1
    omega

lemma sum_Icc_split {g : ℕ → ℝ} {K1 M : ℕ} (h1 : 1 ≤ K1) (hK : K1 ≤ M) :
    ∑ k ∈ Finset.Icc 2 M, g k = ∑ k ∈ Finset.Icc 2 K1, g k + ∑ k ∈ Finset.Icc (K1 + 1) M, g k := by
  rw [show Finset.Icc 2 M = Finset.Ico 2 (M + 1) by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    show Finset.Icc 2 K1 = Finset.Ico 2 (K1 + 1) by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    show Finset.Icc (K1 + 1) M = Finset.Ico (K1 + 1) (M + 1) by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    Finset.sum_Ico_consecutive _ (by omega) (by omega)]

theorem log_comb_decompOf (D : OuterStrip.OuterTipDatum) {x0 : ℝ} (hx0 : 0 < x0) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (e : ℕ → ℝ)
    (h8 : ∀ k, |e k| ≤ 1 / 8) {x : ℝ} (hx : x0 ≤ x) (hx1 : UpperE1.chi1Of D P.toCutoffParams c d < x)
    (he2 : Summable fun k : ℕ => e (k + 2) ^ 2 /
      (1 + (x - UpperE1.chiTildeOf D P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) ^ 2))
    (hne : ∀ k : ℕ, x ≠ UpperE1.chiTildeOf D P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) {K1 M : ℕ} (h1 : 1 ≤ K1) (hK : K1 ≤ M) :
    ∃ r : ℝ, 0 < r ∧ BDwOf D P c d e (x : ℂ) = (r : ℂ) ∧
      Real.log r = realLogT x (UpperE1.chi1Of D P.toCutoffParams c d) +
        2 * ∑ k ∈ Finset.Icc 2 K1, realLogT x (UpperE1.chiTildeOf D P.toCutoffParams c (k : ℝ)) +
        2 * (∑ k ∈ Finset.Icc (K1 + 1) M, realLogT x (UpperE1.chiTildeOf D P.toCutoffParams c (k : ℝ)) +
          ∑' m : ℕ, realLogT x (UpperE1.chiTildeOf D P.toCutoffParams c (((M + 1 + m : ℕ) : ℝ)))) +
        ∑' k : ℕ, (Real.log (blaschkePairQ (UpperE1.chiTildeOf D P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x) -
          2 * realLogT x (UpperE1.chiTildeOf D P.toCutoffParams c ((k + 2 : ℕ) : ℝ))) := by
  obtain ⟨hq, hs⟩ := pairQ_summable_wOf D hx0 P.toCutoffParams hc e h8 hx he2 hne
  obtain ⟨r, hr0, hr, hlog⟩ := log_bdwOf D P hc d e h8 hx1 hq hs
  refine ⟨r, hr0, hr, ?_⟩
  have hF := summable_realLogT_chiTildeOf D P.toCutoffParams hc (show 0 ≤ x by linarith)
  have hM : 1 ≤ M := h1.trans hK
  have hsplit := hs.tsum_sub (hF.mul_left 2)
  rw [tsum_mul_left] at hsplit
  set G : ℕ → ℝ := fun k : ℕ => realLogT x (UpperE1.chiTildeOf D P.toCutoffParams c (k : ℝ)) with hG
  have hg : Summable fun k : ℕ => G (k + 2) := hF
  have h2 := tsum_shift_split hg hM
  have h3 := sum_Icc_split (g := G) h1 hK
  rw [h3] at h2
  simp only [hG] at h2
  linarith only [hlog, hsplit, h2]

theorem log_comb_decomp {x0 : ℝ} (hx0 : 0 < x0) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (e : ℕ → ℝ)
    (h8 : ∀ k, |e k| ≤ 1 / 8) {x : ℝ} (hx : x0 ≤ x) (hx1 : chi1 P.toCutoffParams c d < x)
    (he2 : Summable fun k : ℕ => e (k + 2) ^ 2 /
      (1 + (x - chiTilde P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) ^ 2))
    (hne : ∀ k : ℕ, x ≠ chiTilde P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) {K1 M : ℕ} (h1 : 1 ≤ K1) (hK : K1 ≤ M) :
    ∃ r : ℝ, 0 < r ∧ BDw P c d e (x : ℂ) = (r : ℂ) ∧
      Real.log r = realLogT x (chi1 P.toCutoffParams c d) +
        2 * ∑ k ∈ Finset.Icc 2 K1, realLogT x (chiTilde P.toCutoffParams c (k : ℝ)) +
        2 * (∑ k ∈ Finset.Icc (K1 + 1) M, realLogT x (chiTilde P.toCutoffParams c (k : ℝ)) +
          ∑' m : ℕ, realLogT x (chiTilde P.toCutoffParams c (((M + 1 + m : ℕ) : ℝ)))) +
        ∑' k : ℕ, (Real.log (blaschkePairQ (chiTilde P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x) -
          2 * realLogT x (chiTilde P.toCutoffParams c ((k + 2 : ℕ) : ℝ))) := by
  have hfun := chiTildeOf_virasoro_fun P.toCutoffParams hc
  have h1' : UpperE1.chi1Of OuterStrip.virasoroOuterTipDatum P.toCutoffParams c d < x := by
    rwa [UpperE1.chi1Of_virasoro]
  have he2' : Summable fun k : ℕ => e (k + 2) ^ 2 /
      (1 + (x - UpperE1.chiTildeOf OuterStrip.virasoroOuterTipDatum P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) ^ 2) := by
    simpa only [hfun] using he2
  have hne' : ∀ k : ℕ, x ≠ UpperE1.chiTildeOf OuterStrip.virasoroOuterTipDatum P.toCutoffParams c ((k + 2 : ℕ) : ℝ) := by
    simpa only [hfun] using hne
  obtain ⟨r, hr0, hr, hlog⟩ := log_comb_decompOf OuterStrip.virasoroOuterTipDatum hx0 P hc d e h8 hx h1' he2' hne' h1 hK
  rw [BDwOf_virasoro P hc] at hr
  rw [UpperE1.chi1Of_virasoro, hfun] at hlog
  exact ⟨r, hr0, hr, hlog⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.log_comb_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_comb_decomp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
