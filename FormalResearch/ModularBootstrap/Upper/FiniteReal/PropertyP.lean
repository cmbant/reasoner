module

public import FormalResearch.ModularBootstrap.Upper.FiniteReal.VacuumTransfer
public import FormalResearch.ModularBootstrap.Upper.FiniteReal.IdealApproxM
public import FormalResearch.ModularBootstrap.Upper.Assembly.DesignWindow
public import FormalResearch.ModularBootstrap.Upper.Assembly.Chart

/-!
# Property `sr:P` for the general finite-real-factor designs (`ut:Vac`, `(P1)`-`(P4)`)

`upper_transfer.tex` (`ut:Vac`): "for `r = 0` this gives `(P1)`-`(P4)` of `sr:P`".  Here every admissible
`FiniteRealDesign f r n` with `r + 2 ≤ 2 f` (all `r`, not only `r = 0`) defines an abstract design window
`W_{f,r} = d.Wr`, `u_f = d.q`, and Proposition V (`proposition_V`) gives the eventual comb data
`EventualCombData` for every `FixedWeightProblem`, hence a `CombDesignData S` and a `DesignTest` for the spectral
measures of every `CrossingSequence S`.

* `FiniteRealDesign.window`: the abstract `Window` of a design;
* `frEventual`: `EventualCombData prob d.window` with test `g = frBumpG prob d`, scale `1/(C_{f,r} F_{f,r})`;
* `frClass`, `designPropertyP_FR`: `DesignPropertyP S.μS (frClass f r n)`.

All results are proved unconditionally.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.Upper.FiniteReal

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.TwoLevel
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Upper.Assembly

namespace FiniteRealDesign

variable {f r n : ℕ}

/-- The abstract design window `W_𝔇 = W_{f,r}` of an admissible `FiniteRealDesign f r n`, `r + 2 ≤ 2 f`, with
first kept site `u_f = q`. -/
noncomputable def window (hfr : r + 2 ≤ 2 * f) (d : FiniteRealDesign f r n) (hd : d.Adm) : Window where
  W := d.Wr
  uF := d.q
  continuous := d.continuous_Wr (one_le_f_of_cond hfr)
  integrable := d.integrable_Wr hfr
  nonneg_left := fun _ hu => d.Wr_nonneg_of_le hd hu
  hasSum := d.Wr_hasSum hfr

lemma window_W (hfr : r + 2 ≤ 2 * f) (d : FiniteRealDesign f r n) (hd : d.Adm) :
    (d.window hfr hd).W = d.Wr := rfl

lemma window_uF (hfr : r + 2 ≤ 2 * f) (d : FiniteRealDesign f r n) (hd : d.Adm) :
    (d.window hfr hd).uF = d.q := rfl

lemma window_V (hfr : r + 2 ≤ 2 * f) (d : FiniteRealDesign f r n) (hd : d.Adm) :
    (d.window hfr hd).V = ∫ u, d.Wr u := rfl

end FiniteRealDesign

/-- `u(t_f + 1) → q` for `t_f = tAiry c q` (`θ_c → u_f`). -/
lemma uAiry_tAiry_succ_tendsto (q : ℝ) :
    Tendsto (fun c => uAiry c (tAiry c q + 1)) atTop (𝓝 q) := by
  have hκ := kappaAiry_pos
  have h := uAiry_sigTf (fun _ => -q / kappaAiry)
  have e : -(kappaAiry * (-q / kappaAiry)) = q := by field_simp
  rw [e] at h
  refine h.congr' ?_
  have hx : ∀ᶠ c : ℝ in atTop, 0 ≤ xiStar + lambdaComb c * (-q / kappaAiry) := by
    have h0 := tendsto_lambdaComb_atTop.mul_const (-q / kappaAiry)
    rw [zero_mul] at h0
    have h1 := h0.const_add xiStar
    rw [add_zero] at h1
    exact h1.eventually (Ici_mem_nhds (show (0 : ℝ) < xiStar from xiStar_pos))
  filter_upwards [hx, eventually_gt_atTop (0 : ℝ)] with c hc hc0
  unfold sigTf designSite
  rw [tAiry_eq hc0 hc]

/-- The eventual comb data of a general design `d` at every `FixedWeightProblem`:
test `g_c = frBumpG prob d c`, scale `(C_{f,r} F_{f,r}(c))⁻¹`, `t_f = tAiry c q`. -/
noncomputable def frEventual (prob : FixedWeightProblem) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    (d : FiniteRealDesign f r n) (hd : d.Adm) : EventualCombData prob (d.window hfr hd) where
  g := frBumpG prob d
  scale := fun c => (normC f r * normF prob f r c)⁻¹
  tf := fun c => tAiry c d.q
  good := by
    have hK : FiniteRealDesign.IsCompactFamily ({d} : Set (FiniteRealDesign f r n)) := FiniteRealDesign.isCompactFamily_singleton d
    have hA : ∀ d' ∈ ({d} : Set (FiniteRealDesign f r n)), d'.Adm := fun d' h => by
      rw [Set.mem_singleton_iff] at h; exact h ▸ hd
    obtain ⟨C_t, hCt, hV⟩ := (proposition_V prob hfr hK hA).1
    filter_upwards [hV] with c hc
    obtain ⟨hc0, h⟩ := hc
    obtain ⟨hT, hdec, -, hpos, -⟩ := h d (Set.mem_singleton d)
    refine ⟨hc0, ?_, hT, hdec, ?_, fun t ht => (hpos t ht).le⟩
    · have := normC_pos f r
      have := normF_pos prob f r hc0
      positivity
    · have := tAiry_nonneg hc0 d.q
      linarith only [this]
  theta := uAiry_tAiry_succ_tendsto d.q
  window := by
    intro R hR ε hε
    have hCp := normC_pos f r
    have hK : FiniteRealDesign.IsCompactFamily ({d} : Set (FiniteRealDesign f r n)) := FiniteRealDesign.isCompactFamily_singleton d
    have hA : ∀ d' ∈ ({d} : Set (FiniteRealDesign f r n)), d'.Adm := fun d' h => by
      rw [Set.mem_singleton_iff] at h; exact h ▸ hd
    filter_upwards [(proposition_V prob hfr hK hA).2.1 R hR (normC f r * ε) (by positivity)] with c hc u hu
    have h1 := hc d (Set.mem_singleton d) u hu
    have e : (normC f r * normF prob f r c)⁻¹ * psiAiry prob c (frBumpG prob d c) u - (d.window hfr hd).W u =
        (normC f r)⁻¹ * ((normF prob f r c)⁻¹ * psiAiry prob c (frBumpG prob d c) u - normC f r * d.Wr u) := by
      rw [FiniteRealDesign.window_W, mul_inv]
      field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hCp), inv_mul_le_iff₀ hCp]
    exact h1
  limsup := by
    intro ε hε
    have hCp := normC_pos f r
    have hK : FiniteRealDesign.IsCompactFamily ({d} : Set (FiniteRealDesign f r n)) := FiniteRealDesign.isCompactFamily_singleton d
    have hA : ∀ d' ∈ ({d} : Set (FiniteRealDesign f r n)), d'.Adm := fun d' h => by
      rw [Set.mem_singleton_iff] at h; exact h ▸ hd
    filter_upwards [(proposition_V prob hfr hK hA).2.2.1 (normC f r * ε) (by positivity),
      eventually_gt_atTop (0 : ℝ)] with c hc hc0
    have h1 := (abs_le.1 (hc d (Set.mem_singleton d))).2
    have hF := normF_pos prob f r hc0
    rw [integral_const_mul, FiniteRealDesign.window_V]
    have h2 : (normF prob f r c)⁻¹ * (∫ u, psiAiry prob c (frBumpG prob d c) u) ≤
        normC f r * (∫ u, d.Wr u) + normC f r * ε := by linarith only [h1]
    have e : (normC f r * normF prob f r c)⁻¹ * (∫ u, psiAiry prob c (frBumpG prob d c) u) =
        (normC f r)⁻¹ * ((normF prob f r c)⁻¹ * (∫ u, psiAiry prob c (frBumpG prob d c) u)) := by
      rw [mul_inv]; ring
    rw [e]
    calc (normC f r)⁻¹ * ((normF prob f r c)⁻¹ * (∫ u, psiAiry prob c (frBumpG prob d c) u))
        ≤ (normC f r)⁻¹ * (normC f r * (∫ u, d.Wr u) + normC f r * ε) :=
          mul_le_mul_of_nonneg_left h2 (inv_pos.2 hCp).le
      _ = (∫ u, d.Wr u) + ε := by field_simp

/-- **`(P1)`-`(P4)` for the general designs (`ut:Vac`, `sr:P`)**: every admissible `FiniteRealDesign f r n`
with `r + 2 ≤ 2 f` has comb data for every crossing sequence of every fixed-weight problem. -/
noncomputable def combDesignData_FR (prob : FixedWeightProblem) (S : CrossingSequence prob) {f r n : ℕ}
    (hfr : r + 2 ≤ 2 * f) (d : FiniteRealDesign f r n) (hd : d.Adm) :
    CombDesignData S (d.window hfr hd) :=
  (frEventual prob hfr d hd).toComb S

/-- The class of design windows of admissible `FiniteRealDesign f r n` (`r + 2 ≤ 2 f`). -/
def frClass (f r n : ℕ) : Set Window :=
  {D | ∃ (hfr : r + 2 ≤ 2 * f) (d : FiniteRealDesign f r n) (hd : d.Adm), D = d.window hfr hd}

/-- **Property `sr:P` for the general designs (`ut:Vac`)**: every window of `frClass f r n`, `r + 2 ≤ 2 f`
(in particular `r = 0`), carries a design test `(P1)`-`(P4)` for the spectral measures of every crossing sequence
of every `FixedWeightProblem`. -/
theorem designPropertyP_FR (prob : FixedWeightProblem) (S : CrossingSequence prob) (f r n : ℕ) :
    DesignPropertyP S.μS (frClass f r n) := by
  refine designPropertyP_of_comb S fun D hD => ?_
  obtain ⟨hfr, d, hd, rfl⟩ := hD
  exact ⟨combDesignData_FR prob S hfr d hd⟩

/-! ### Windows of `ℱ_m` carry design tests (`ut:ideal`, `ut:Vac`) -/

/-- Every window `W ∈ ℱ_m` is `d.Wr` of an admissible `FiniteRealDesign m (m - 1) n` with `(m - 1) + 2 ≤ 2 m`,
the hypotheses of `proposition_V` (`f = m`, `r = m - 1`, `γ = m + 1/2 ≥ 3/2`). -/
lemma familyFm_exists_design {m : ℕ} {W : ℝ → ℝ} (hW : W ∈ familyFm m) :
    ∃ (n : ℕ) (d : FiniteRealDesign m (m - 1) n), (m - 1) + 2 ≤ 2 * m ∧ d.Adm ∧ W = d.Wr := by
  obtain ⟨hm, p, hp, hq, n, d, hpd, hqd, -, he, rfl⟩ := hW
  refine ⟨n, d, by omega, ⟨fun j => ?_, he⟩, rfl⟩
  rw [hpd j, hqd]
  exact hp (show (⟨j.1, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ from Fin.mk_lt_mk.mpr j.2)

/-- **Every window of `ℱ_m` carries a design test (`ut:ideal`, `ut:Vac`, `sr:P`)**: for every crossing sequence
of every fixed-weight problem there is an abstract design window `D` with `D.W = W`, in `frClass m (m - 1) n`,
carrying `(P1)`-`(P4)`. -/
theorem familyFm_designTest (prob : FixedWeightProblem) (S : CrossingSequence prob) {m : ℕ} {W : ℝ → ℝ}
    (hW : W ∈ familyFm m) :
    ∃ (n : ℕ) (D : Window), D.W = W ∧ D ∈ frClass m (m - 1) n ∧ Nonempty (DesignTest S.μS D) := by
  obtain ⟨n, d, hfr, hd, rfl⟩ := familyFm_exists_design hW
  exact ⟨n, d.window hfr hd, rfl, ⟨hfr, d, hd, rfl⟩, designPropertyP_FR prob S m (m - 1) n _ ⟨hfr, d, hd, rfl⟩⟩

/-! ### Bridge to `TwoLevel.TwoZeroDesign` (`f = 2`, `r = 1`) -/

/-- A two-zero design as a `FiniteRealDesign 2 1 n` (`p_1 = p`, terminal zero `q`). -/
def ofTwoZero {n : ℕ} (d : TwoZeroDesign n) : FiniteRealDesign 2 1 n where
  p := fun _ => d.p
  q := d.q
  s := d.s
  e := d.e

/-- A `FiniteRealDesign 2 1 n` as a two-zero design. -/
def toTwoZero {n : ℕ} (d : FiniteRealDesign 2 1 n) : TwoZeroDesign n where
  p := d.p 0
  q := d.q
  s := d.s
  e := d.e

lemma toTwoZero_ofTwoZero {n : ℕ} (d : TwoZeroDesign n) : toTwoZero (ofTwoZero d) = d := rfl

lemma ofTwoZero_toTwoZero {n : ℕ} (d : FiniteRealDesign 2 1 n) : ofTwoZero (toTwoZero d) = d := by
  obtain ⟨p, q, s, e⟩ := d
  have : (fun _ : Fin 1 => p 0) = p := funext fun j => by rw [Subsingleton.elim j 0]
  simp only [ofTwoZero, toTwoZero, this]

lemma ofTwoZero_site {n : ℕ} (d : TwoZeroDesign n) (k : ℕ) : (ofTwoZero d).site k = d.site k := by
  unfold FiniteRealDesign.site TwoZeroDesign.site ofTwoZero
  by_cases h : 3 ≤ k ∧ k ≤ n + 2
  · have h' : 2 + 1 ≤ k ∧ k ≤ 2 + n := ⟨by omega, by omega⟩
    simp only [h, h', and_self, dite_true]
  · have h' : ¬(2 + 1 ≤ k ∧ k ≤ 2 + n) := by omega
    simp only [h, h', dite_false]

lemma ofTwoZero_width {n : ℕ} (d : TwoZeroDesign n) (k : ℕ) : (ofTwoZero d).width k = d.width k := by
  unfold FiniteRealDesign.width TwoZeroDesign.width ofTwoZero
  by_cases h : 3 ≤ k ∧ k ≤ n + 2
  · have h' : 2 + 1 ≤ k ∧ k ≤ 2 + n := ⟨by omega, by omega⟩
    simp only [h, h', and_self, dite_true]
  · have h' : ¬(2 + 1 ≤ k ∧ k ≤ 2 + n) := by omega
    simp only [h, h', dite_false]

/-- The `f = 2, r = 1` window of `FiniteRealDesign` is the two-zero window `W_2` of `TwoLevel`. -/
lemma ofTwoZero_W {n : ℕ} (d : TwoZeroDesign n) (u : ℂ) : (ofTwoZero d).W u = d.W u := by
  unfold FiniteRealDesign.W FiniteRealDesign.P TwoZeroDesign.W
  have hs : (ofTwoZero d).site = d.site := funext (ofTwoZero_site d)
  have hw : (ofTwoZero d).width = d.width := funext (ofTwoZero_width d)
  rw [hs, hw]
  simp only [ofTwoZero, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  ring

lemma ofTwoZero_Wr {n : ℕ} (d : TwoZeroDesign n) (u : ℝ) : (ofTwoZero d).Wr u = d.Wr u := by
  unfold FiniteRealDesign.Wr TwoZeroDesign.Wr; rw [ofTwoZero_W]

lemma ofTwoZero_adm {n : ℕ} {d : TwoZeroDesign n} (hd : d.Adm) : (ofTwoZero d).Adm :=
  ⟨fun _ => hd.1, hd.2.2.2.2⟩

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.familyFm_designTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms familyFm_designTest

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.designPropertyP_FR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms designPropertyP_FR

end FormalResearch.ModularBootstrap.Upper.FiniteReal
