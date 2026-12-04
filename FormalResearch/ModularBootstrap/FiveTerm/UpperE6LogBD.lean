module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Real
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6PairLog

/-!
# FIVE-U package E6, step S8 (C): `log B_D(x)` as a sum of logarithms of pair factors

`prod_eq_exp_tsum`: finite products `∏_{k∈s} q_k → r` with `q_k > 0` and `Σ log q_k` summable give `r > 0` and
`log r = Σ' log q_k`.  `log_bdw`: on `x > χ'_1`, for widths `|e_k| ≤ 1/8` with every pair factor positive at `x` and
`log Q_k` summable, `BDw e (x) = r` is a positive real with `log r = log T_{χ'_1}(x) + Σ'_k log Q(χ̃_{k+2}, e_{k+2}, x)`.
Together with `pairQ_log_corr` this is the starting point of the sum decomposition `D` of the assembly.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Design
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Upper.Positivity

theorem prod_eq_exp_tsum {q : ℕ → ℝ} (hq : ∀ k, 0 < q k) (hs : Summable fun k => Real.log (q k)) {r : ℝ}
    (ht : Tendsto (fun s : Finset ℕ => ∏ k ∈ s, q k) atTop (𝓝 r)) :
    0 < r ∧ Real.log r = ∑' k, Real.log (q k) := by
  have h1 : Tendsto (fun s : Finset ℕ => ∏ k ∈ s, q k) atTop (𝓝 (Real.exp (∑' k, Real.log (q k)))) := by
    have := (Real.continuous_exp.tendsto _).comp hs.hasSum
    refine this.congr (fun s => ?_)
    simp only [Function.comp, Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ => Real.exp_log (hq k)
  have hr : r = Real.exp (∑' k, Real.log (q k)) := tendsto_nhds_unique ht h1
  rw [hr]
  exact ⟨Real.exp_pos _, Real.log_exp _⟩

theorem log_bdwOf (D : OuterTipDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (e : ℕ → ℝ)
    (h8 : ∀ k, |e k| ≤ 1 / 8) {x : ℝ} (hx : UpperE1.chi1Of D P.toCutoffParams c d < x)
    (hq : ∀ k : ℕ, 0 < blaschkePairQ (UpperE1.chiTildeOf D P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x)
    (hs : Summable fun k : ℕ => Real.log (blaschkePairQ (UpperE1.chiTildeOf D P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x)) :
    ∃ r : ℝ, 0 < r ∧ BDwOf D P c d e (x : ℂ) = (r : ℂ) ∧
      Real.log r = realLogT x (UpperE1.chi1Of D P.toCutoffParams c d) +
        ∑' k : ℕ, Real.log (blaschkePairQ (UpperE1.chiTildeOf D P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x) := by
  obtain ⟨p, hp0, hp, hpt⟩ := pairProd_real (fun j => UpperE1.chiTildeOf D P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
    (fun j => e (j + 2)) (fun j => chiTildeOf_nn D ..) (fun j => h8 _)
    (by simpa only [neg_mul] using summable_exp_neg_pi_chiTildeOf_e6 D P.toCutoffParams hc) x
  obtain ⟨hppos, hplog⟩ := prod_eq_exp_tsum hq hs hpt
  set t : ℝ := Real.tanh (π * (x - UpperE1.chi1Of D P.toCutoffParams c d) / 2) *
    Real.tanh (π * (x + UpperE1.chi1Of D P.toCutoffParams c d) / 2) with ht
  have hT : blaschkeT (UpperE1.chi1Of D P.toCutoffParams c d : ℂ) (x : ℂ) = (t : ℂ) := blaschkeT_ofReal_eq _ _
  have ht0 : 0 < t := tanh_prod_pos_of_lt (chi1Of_nn D ..) hx
  refine ⟨t * p, mul_pos ht0 hppos, ?_, ?_⟩
  · unfold BDwOf; rw [hT, hp]; push_cast; ring
  · rw [Real.log_mul ht0.ne' hppos.ne', hplog]
    unfold realLogT
    rw [hT, Complex.norm_real, Real.norm_of_nonneg ht0.le]

theorem log_bdw (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (e : ℕ → ℝ) (h8 : ∀ k, |e k| ≤ 1 / 8) {x : ℝ}
    (hx : chi1 P.toCutoffParams c d < x)
    (hq : ∀ k : ℕ, 0 < blaschkePairQ (chiTilde P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x)
    (hs : Summable fun k : ℕ => Real.log (blaschkePairQ (chiTilde P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x)) :
    ∃ r : ℝ, 0 < r ∧ BDw P c d e (x : ℂ) = (r : ℂ) ∧
      Real.log r = realLogT x (chi1 P.toCutoffParams c d) +
        ∑' k : ℕ, Real.log (blaschkePairQ (chiTilde P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x) := by
  have hx' : UpperE1.chi1Of virasoroOuterTipDatum P.toCutoffParams c d < x := by
    rwa [UpperE1.chi1Of_virasoro]
  have hq' : ∀ k : ℕ, 0 < blaschkePairQ (UpperE1.chiTildeOf virasoroOuterTipDatum P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x := fun k => by
    rw [chiTildeOf_virasoro_pos P.toCutoffParams hc]; exact hq k
  have hs' : Summable fun k : ℕ => Real.log (blaschkePairQ (UpperE1.chiTildeOf virasoroOuterTipDatum P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x) := by
    simpa only [chiTildeOf_virasoro_pos P.toCutoffParams hc] using hs
  obtain ⟨r, hr0, hBD, hlog⟩ := log_bdwOf virasoroOuterTipDatum P hc d e h8 hx' hq' hs'
  rw [BDwOf_virasoro P hc] at hBD
  rw [UpperE1.chi1Of_virasoro] at hlog
  simp only [chiTildeOf_virasoro_pos P.toCutoffParams hc] at hlog
  exact ⟨r, hr0, hBD, hlog⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.log_bdw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_bdw

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
