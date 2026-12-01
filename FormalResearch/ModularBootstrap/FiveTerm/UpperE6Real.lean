module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuProduct
public import FormalResearch.ModularBootstrap.Upper.Positivity.DesignReal

/-!
# FIVE-U package E6, step S0-S1: the comb on the real axis and monotonicity in the widths
(Lemma C12 (1), `cts:regII-fl`, TeX lines 1017-1027)

For real `x` the pair factors `T_{χ+iε}(x) T_{χ-iε}(x)` of the comb `B_D` are the nonnegative reals
`blaschkePairQ χ ε x`, so `B_D(x)` is a nonnegative real number once `x ≥ χ'_1`.  Because
`blaschkePairQ χ ε x` is nondecreasing in `ε ∈ [0, 1/2]` (`blaschkePairQ_mono_eps`), replacing the widths of a
comb by smaller ones can only decrease its value on the real axis (the comparison `B_D ≥ B_D^{II}` of the proof of
C12 (1)).  Class: proved.

* `pairProd_real`: for `0 ≤ ε_k ≤ 1/8` the infinite pair product at a real point is a real number `r ≥ 0`, the limit of the
  finite products of `blaschkePairQ`.
* `pairProd_real_mono`: `ε_k ≤ ε'_k` implies `r ≤ r'`.
* `BDw`: the concrete comb with the widths replaced by an arbitrary sequence; `BDw P c d (epsPrime P c) = BD P c d`.
* `bdw_real_mono`: monotonicity of the real value of `BDw` in the widths, on `x > χ'_1`; `bd_ge_comparison` is the
  comparison `B_D^{II} ≤ B_D`; `uProf_eq`: `u = Re ℰ_δ · B_D(x)` with `B_D(x) ≥ 0` real.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Design
open FormalResearch.ModularBootstrap.Upper.Positivity FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- The pair product at a real point is the limit of the finite products of `blaschkePairQ`: a real number `r ≥ 0`. -/
theorem pairProd_real (χ ε : ℕ → ℝ) (hχ : ∀ k, 0 ≤ χ k) (hε : ∀ k, |ε k| ≤ 1 / 8)
    (hsum : Summable fun k => Real.exp (-π * χ k)) (x : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∏' k, pairT (χ k) (ε k) (x : ℂ) = (r : ℂ) ∧
      Tendsto (fun s : Finset ℕ => ∏ k ∈ s, blaschkePairQ (χ k) (ε k) x) atTop (𝓝 r) := by
  have hhas : HasProd (fun k => pairT (χ k) (ε k) (x : ℂ)) (∏' k, pairT (χ k) (ε k) (x : ℂ)) :=
    (comb_pairProd_hasProdLocallyUniformlyOn χ ε hχ hε hsum).hasProd
      (by simp : (x : ℂ) ∈ {b : ℂ | |b.im| < 7 / 8})
  have hq0 : ∀ k, 0 ≤ blaschkePairQ (χ k) (ε k) x := fun k => by
    unfold blaschkePairQ; positivity
  have hpart : ∀ s : Finset ℕ, ∏ k ∈ s, pairT (χ k) (ε k) (x : ℂ) =
      ((∏ k ∈ s, blaschkePairQ (χ k) (ε k) x : ℝ) : ℂ) := fun s => by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun k _ => pairT_ofReal _ _ _
  have hre : Tendsto (fun s : Finset ℕ => ∏ k ∈ s, blaschkePairQ (χ k) (ε k) x) atTop
      (𝓝 (∏' k, pairT (χ k) (ε k) (x : ℂ)).re) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp hhas
    refine h1.congr (fun s => ?_)
    simp only [Function.comp, hpart s, Complex.ofReal_re]
  have him : (∏' k, pairT (χ k) (ε k) (x : ℂ)).im = 0 := by
    have h1 := Complex.continuous_im.continuousAt.tendsto.comp hhas
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr (fun s => ?_))
    simp only [Function.comp, hpart s, Complex.ofReal_im]
  refine ⟨(∏' k, pairT (χ k) (ε k) (x : ℂ)).re, ?_, ?_, hre⟩
  · exact ge_of_tendsto hre (Eventually.of_forall fun s => Finset.prod_nonneg fun k _ => hq0 k)
  · exact Complex.ext (by simp) (by simp [him])

/-- **Monotonicity of the real pair product in the widths** (`blaschkePairQ_mono_eps` termwise). -/
theorem pairProd_real_mono (χ ε ε' : ℕ → ℝ) (hχ : ∀ k, 0 ≤ χ k) (hε0 : ∀ k, 0 ≤ ε k)
    (hεε' : ∀ k, ε k ≤ ε' k) (hε' : ∀ k, ε' k ≤ 1 / 8)
    (hsum : Summable fun k => Real.exp (-π * χ k)) (x : ℝ) :
    ∃ r r' : ℝ, 0 ≤ r ∧ r ≤ r' ∧ ∏' k, pairT (χ k) (ε k) (x : ℂ) = (r : ℂ) ∧
      ∏' k, pairT (χ k) (ε' k) (x : ℂ) = (r' : ℂ) := by
  have hb : ∀ k, |ε k| ≤ 1 / 8 := fun k => by
    rw [abs_of_nonneg (hε0 k)]; exact (hεε' k).trans (hε' k)
  have hb' : ∀ k, |ε' k| ≤ 1 / 8 := fun k => by
    rw [abs_of_nonneg ((hε0 k).trans (hεε' k))]; exact hε' k
  obtain ⟨r, hr0, hr, hrt⟩ := pairProd_real χ ε hχ hb hsum x
  obtain ⟨r', hr0', hr', hrt'⟩ := pairProd_real χ ε' hχ hb' hsum x
  refine ⟨r, r', hr0, ?_, hr, hr'⟩
  refine le_of_tendsto_of_tendsto hrt hrt' (Eventually.of_forall fun s => ?_)
  show ∏ k ∈ s, blaschkePairQ (χ k) (ε k) x ≤ ∏ k ∈ s, blaschkePairQ (χ k) (ε' k) x
  apply Finset.prod_le_prod₀
  · intro k _; unfold blaschkePairQ; exact norm_nonneg _
  · intro k _
    exact blaschkePairQ_mono_eps (χ k) x (hε0 k) (hεε' k) ((hε' k).trans (by norm_num))

/-- The concrete comb with the pair widths `ε'_k` replaced by an arbitrary sequence `e`
(`BDw P c d (epsPrime P c) = BD P c d`). -/
noncomputable def BDw (P : UpperParams) (c d : ℝ) (e : ℕ → ℝ) (b : ℂ) : ℂ :=
  blaschkeT (chi1 P.toCutoffParams c d : ℂ) b *
    ∏' j : ℕ, pairT (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (e (j + 2)) b

lemma BDw_epsPrime (P : UpperParams) (c d : ℝ) : BDw P c d (epsPrime P c) = BD P c d := rfl

lemma sInf_nn (f : ℝ → Prop) : 0 ≤ sInf {x : ℝ | xiStar ≤ x ∧ f x} :=
  Real.sInf_nonneg fun _ hx => xiStar_pos.le.trans hx.1

lemma chiTilde_nn (P : CutoffParams) (c a : ℝ) : 0 ≤ chiTilde P c a := by
  unfold chiTilde tauHatInv
  split <;> exact sInf_nn _

lemma chi1_nn (P : CutoffParams) (c d : ℝ) : 0 ≤ chi1 P c d := by
  unfold chi1 tauHatInv
  exact sInf_nn _

/-- On `x > χ'_1` the value of the comb is a real number `T_{χ'_1}(x) · r ≥ 0`, and it is monotone in the widths:
`e ≤ e'` (both in `[0, 1/8]`) gives `BDw e (x) ≤ BDw e' (x)`. -/
theorem bdw_real_mono (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (e e' : ℕ → ℝ)
    (h0 : ∀ k, 2 ≤ k → 0 ≤ e k) (hee : ∀ k, 2 ≤ k → e k ≤ e' k) (h8 : ∀ k, 2 ≤ k → e' k ≤ 1 / 8) {x : ℝ}
    (hx : chi1 P.toCutoffParams c d < x) :
    ∃ r r' : ℝ, 0 ≤ r ∧ r ≤ r' ∧ BDw P c d e (x : ℂ) = (r : ℂ) ∧ BDw P c d e' (x : ℂ) = (r' : ℂ) := by
  obtain ⟨p, p', hp0, hpp, hp, hp'⟩ := pairProd_real_mono
    (fun j => chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (fun j => e (j + 2)) (fun j => e' (j + 2))
    (fun _ => chiTilde_nn ..) (fun j => h0 _ (by omega)) (fun j => hee _ (by omega)) (fun j => h8 _ (by omega))
    (by simpa only [neg_mul] using summable_exp_neg_pi_chiTilde P.toCutoffParams hc) x
  set t : ℝ := Real.tanh (π * (x - chi1 P.toCutoffParams c d) / 2) *
    Real.tanh (π * (x + chi1 P.toCutoffParams c d) / 2) with ht
  have hT : blaschkeT (chi1 P.toCutoffParams c d : ℂ) (x : ℂ) = (t : ℂ) := blaschkeT_ofReal_eq _ _
  have ht0 : 0 < t := tanh_prod_pos_of_lt (chi1_nn _ _ _) hx
  refine ⟨t * p, t * p', mul_nonneg ht0.le hp0, mul_le_mul_of_nonneg_left hpp ht0.le, ?_, ?_⟩
  · unfold BDw; rw [hT, hp]; push_cast; ring
  · unfold BDw; rw [hT, hp']; push_cast; ring

/-- **Comparison of `B_D` with a comb of smaller widths** (the step "replacing the heights can only decrease `B_D(x)`" of
the proof of C12 (1)): if `0 ≤ e_k ≤ ε'_k ≤ 1/8` then on `x > χ'_1` both values are real and `BDw e (x) ≤ B_D(x)`. -/
theorem bd_ge_comparison (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (e : ℕ → ℝ)
    (h0 : ∀ k, 2 ≤ k → 0 ≤ e k) (hle : ∀ k, 2 ≤ k → e k ≤ epsPrime P c k) (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) {x : ℝ}
    (hx : chi1 P.toCutoffParams c d < x) :
    ∃ r r' : ℝ, 0 ≤ r ∧ r ≤ r' ∧ BDw P c d e (x : ℂ) = (r : ℂ) ∧ BD P c d (x : ℂ) = (r' : ℂ) :=
  bdw_real_mono P hc d e (epsPrime P c) h0 hle h8 hx

/-- **The profile on the real axis** (`S0`): for `x > χ'_1` (and `0 ≤ ε' ≤ 1/8`) `B_D(x) = r' ≥ 0` is real and
`u(x) = Re(ℰ_δ(x)) · r'`, `u = uProf = Re h_0`, so `u e^{c'L}` is `Re ℰ_δ(x) e^{c'L(x)}` times the nonnegative real
comb value. -/
theorem uProf_eq (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (h0 : ∀ k, 2 ≤ k → 0 ≤ epsPrime P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) {x : ℝ} (hx : chi1 P.toCutoffParams c d < x) :
    ∃ r : ℝ, 0 ≤ r ∧ BD P c d (x : ℂ) = (r : ℂ) ∧
      uProf P c d x = (EeExt (delta P.toCutoffParams c) (x : ℂ)).re * r := by
  obtain ⟨r, r', hr0, hrr, -, hr'⟩ := bdw_real_mono P hc d (epsPrime P c) (epsPrime P c) h0 (fun _ _ => le_rfl) h8 hx
  have hBD : BD P c d (x : ℂ) = (r' : ℂ) := hr'
  refine ⟨r', hr0.trans hrr, hBD, ?_⟩
  unfold uProf h0Vir
  rw [hBD, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.pairProd_real_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairProd_real_mono

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.bdw_real_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdw_real_mono

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.bd_ge_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bd_ge_comparison

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.uProf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uProf_eq

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
