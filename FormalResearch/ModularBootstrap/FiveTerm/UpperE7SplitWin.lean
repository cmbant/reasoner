module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Wred

/-!
# FIVE-U package E7, part 15: exact splitting of the reduced window factor (E7.5, step 2)

For real `u` that is no Airy zero, `u ≠ u_1`, with all tail numerators positive, the reduced window factor is
`S_red(u) = (Ai(u)/(u - a_1))^2 · ∏_{k=2}^{K+1} ((u-u_k)^2+ε_k^2)/(u-a_k)^2 · tail_K(u)` with `tail_K > 0`
(`sred_split`): the *Hadamard `Ai²` part* `(Ai/(u-a_1))^2`, the first `K` window pairs and a positive tail.
The tail is `Re ∏_{k>K+1} ((u-u_k)^2+ε_k^2)/(u-a_k)^2`.  Class: proved.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE8 FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

lemma tailHyp_mono {f g : ℕ} {s e : ℕ → ℝ} (h : AiryProdTailHypothesis f s e) (hfg : f ≤ g) :
    AiryProdTailHypothesis g s e := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun k hk => h k (lt_of_le_of_lt hfg hk)⟩

/-- The tail of the window product, abstract form: `Re ∏_{k > K+1} ((u-u_k)^2+ε_k^2)/(u-a_k)^2` (`FIVE-W` U9). -/
noncomputable def wTailG (uS eS : ℕ → ℝ) (K : ℕ) (u : ℝ) : ℝ := (airyProdTail (1 + K) uS eS (u : ℂ)).re

/-- The window pair factor at the real point `u`, abstract form. -/
noncomputable def wPairG (uS eS : ℕ → ℝ) (k : ℕ) (u : ℝ) : ℝ := ((u - uS k) ^ 2 + eS k ^ 2) / (u - airyZero k) ^ 2

/-- The tail of the window product: `Re ∏_{k > K+1} ((u-u_k)^2+ε_k^2)/(u-a_k)^2`. -/
noncomputable def wTail (P : UpperParams) (c : ℝ) (K : ℕ) (u : ℝ) : ℝ :=
  (airyProdTail (1 + K) (uSite P.toCutoffParams c) (epsU P c) (u : ℂ)).re

/-- The window pair factor at the real point `u`. -/
noncomputable def wPair (P : UpperParams) (c : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  ((u - uSite P.toCutoffParams c k) ^ 2 + epsU P c k ^ 2) / (u - airyZero k) ^ 2

/-- The tail of the window product over `D : UpperDatum`. -/
noncomputable def wTailOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (K : ℕ) (u : ℝ) : ℝ :=
  (airyProdTail (1 + K) (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c) (u : ℂ)).re

/-- The window pair factor at the real point `u` over `D : UpperDatum`. -/
noncomputable def wPairOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  ((u - uSiteOf D.toOuterTipDatum P.toCutoffParams c k) ^ 2 + epsUOf D P c k ^ 2) / (u - airyZero k) ^ 2

/-- **E7.5 (window side), abstract form** (`FIVE-W` U9): `S_red(u) = (Ai(u)/(u - a_1))^2 ∏_{k=2}^{K+1} wPair_k · wTail_K` with
`wTail_K > 0`, for sites `uS` and widths `eS` with the tail hypothesis, at a real `u` that is no Airy zero and `≠ u_1`. -/
theorem sred_splitG {uS eS : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 uS eS) (d : ℝ) (K : ℕ) {u : ℝ}
    (hz : ∀ n : ℕ, 1 ≤ n → u ≠ airyZero n) (hu1 : u ≠ airyZero 1 - d)
    (hpos : ∀ k : ℕ, 1 < k → 0 < (u - uS k) ^ 2 + eS k ^ 2)
    (hSid : wRealG uS eS d u = -(u - (airyZero 1 - d)) * SredG uS eS d u) :
    SredG uS eS d u = airyAi u ^ 2 / (u - airyZero 1) ^ 2 *
        (∏ j ∈ Finset.range K, wPairG uS eS (j + 2) u) * wTailG uS eS K u ∧ 0 < wTailG uS eS K u := by
  have hH' : AiryProdTailHypothesis (1 + K) (uS) (eS) := tailHyp_mono hH (by omega)
  have hz' : ∀ n : ℕ, 1 ≤ n → (u : ℂ) ≠ (airyZero n : ℂ) := fun n hn h =>
    hz n hn (Complex.ofReal_injective h)
  obtain ⟨P', hP', hPe⟩ := airyProdTail_real_pos' hH' (u := u) (fun k hk h => hz k (by omega) h)
    (fun k hk => hpos k (by omega))
  have hhas := hasProd_airyProdTail hH' (u := (u : ℂ)) (fun k hk => hz' k (by omega))
  have hsplit : airyProdTail 1 (uS) (eS) (u : ℂ) =
      (∏ j ∈ Finset.range K, airyProdFactor (uS) (eS) (j + 2) (u : ℂ)) * (P' : ℂ) := by
    have h2 := (Multipliable.prod_mul_tprod_nat_mul' (f := fun m : ℕ =>
      airyProdFactor (uS) (eS) (1 + 1 + m) (u : ℂ)) (k := K)
      (by
        refine (hhas.multipliable).congr fun m => ?_
        congr 1; omega))
    unfold airyProdTail at hPe ⊢
    rw [← hPe, ← h2]
    congr 1
    · exact Finset.prod_congr rfl fun j _ => by congr 1; omega
    · refine tprod_congr fun m => ?_
      congr 1
      omega
  have hfac : ∀ k : ℕ, airyProdFactor (uS) (eS) k (u : ℂ) =
      ((wPairG uS eS k u : ℝ) : ℂ) := fun k => by
    unfold airyProdFactor wPairG; push_cast; ring
  have hW : airyWindowProd 1 (airyZero 1 - d) uS eS (u : ℂ) = ((-(airyAi u ^ 2 * (u - (airyZero 1 - d)) / (u - airyZero 1) ^ 2 *
      ((∏ j ∈ Finset.range K, wPairG uS eS (j + 2) u) * P')) : ℝ) : ℂ) := by
    rw [airyWindowProd_eq_of_ne 1 _ _ _ hz', airyAiC_ofReal, hsplit]
    simp only [hfac, Finset.Icc_self, Finset.prod_singleton, ← Complex.ofReal_prod]
    push_cast
    ring
  have hwr : wRealG uS eS d u = -(airyAi u ^ 2 * (u - (airyZero 1 - d)) / (u - airyZero 1) ^ 2 *
      ((∏ j ∈ Finset.range K, wPairG uS eS (j + 2) u) * P')) := by
    unfold wRealG; rw [hW, Complex.ofReal_re]
  have hsub : u - (airyZero 1 - d) ≠ 0 := sub_ne_zero.mpr hu1
  have hS : SredG uS eS d u = airyAi u ^ 2 / (u - airyZero 1) ^ 2 *
      ((∏ j ∈ Finset.range K, wPairG uS eS (j + 2) u) * P') := by
    have := hwr.symm.trans hSid
    have h3 : (u - (airyZero 1 - d)) * (airyAi u ^ 2 / (u - airyZero 1) ^ 2 *
        ((∏ j ∈ Finset.range K, wPairG uS eS (j + 2) u) * P')) =
        (u - (airyZero 1 - d)) * SredG uS eS d u := by
      have e := neg_inj.1 (this.trans (neg_mul _ _))
      rw [← e]; ring
    exact (mul_left_cancel₀ hsub h3).symm
  have hwT : wTailG uS eS K u = P' := by unfold wTailG; rw [hPe, Complex.ofReal_re]
  rw [hwT]
  exact ⟨by rw [hS]; ring, hP'⟩


/-- **E7.5 (window side).** -/
theorem sred_split (P : UpperParams) (c d : ℝ) (K : ℕ) {u : ℝ} (hz : ∀ n : ℕ, 1 ≤ n → u ≠ airyZero n)
    (hu1 : u ≠ airyZero 1 - d)
    (hpos : ∀ k : ℕ, 1 < k → 0 < (u - uSite P.toCutoffParams c k) ^ 2 + epsU P c k ^ 2)
    (hSid : wReal P c d u = -(u - (airyZero 1 - d)) * Sred P c d u) :
    Sred P c d u = airyAi u ^ 2 / (u - airyZero 1) ^ 2 *
        (∏ j ∈ Finset.range K, wPair P c (j + 2) u) * wTail P c K u ∧ 0 < wTail P c K u :=
  sred_splitG (wtip_tail_hyp P c) d K hz hu1 hpos hSid

/-- **E7.5 (window side) over `D : UpperDatum`** (instance of `sred_splitG`). -/
theorem sred_splitOf (D : UpperDatum) (P : UpperParams) (c d : ℝ) (K : ℕ) {u : ℝ}
    (hz : ∀ n : ℕ, 1 ≤ n → u ≠ airyZero n) (hu1 : u ≠ airyZero 1 - d)
    (hpos : ∀ k : ℕ, 1 < k → 0 < (u - uSiteOf D.toOuterTipDatum P.toCutoffParams c k) ^ 2 + epsUOf D P c k ^ 2)
    (hSid : wRealOf D P c d u = -(u - (airyZero 1 - d)) * SredOf D P c d u) :
    SredOf D P c d u = airyAi u ^ 2 / (u - airyZero 1) ^ 2 *
        (∏ j ∈ Finset.range K, wPairOf D P c (j + 2) u) * wTailOf D P c K u ∧ 0 < wTailOf D P c K u :=
  sred_splitG (wtip_tail_hypOf D P c) d K hz hu1 hpos hSid

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sred_splitOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sred_splitOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sred_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sred_split

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
