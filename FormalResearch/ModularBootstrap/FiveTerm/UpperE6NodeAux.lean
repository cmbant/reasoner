module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6S7
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6RatioSharp
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# FIVE-U package E6, S8: node closure, generic part

* `ge_of_countable_exc`: an inequality `g ≤ f` between functions continuous on `[a, ∞)` that holds off a countable set holds
  everywhere on `[a, ∞)` (a countable set has dense complement);
* `aTilde_continuousOn`: `ã = χ̃⁻¹` is continuous on `[x_split, ∞)` (a monotone surjective extension to `ℝ`);
* `exc_countable`: the set of nodes `x = χ̃_k` and of the points with `cos 2πς_n(x) = 1` is countable.

Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1

theorem ge_of_countable_exc {f g : ℝ → ℝ} {a : ℝ} {ex : Set ℝ} (hex : ex.Countable)
    (hf : ContinuousOn f (Ici a)) (hg : ContinuousOn g (Ici a))
    (h : ∀ x : ℝ, a ≤ x → x ∉ ex → g x ≤ f x) : ∀ x : ℝ, a ≤ x → g x ≤ f x := by
  have hdense : Dense exᶜ := hex.dense_compl ℝ
  have hcl : IsClosed (Ici a ∩ (fun x => f x - g x) ⁻¹' Ici 0) :=
    (hf.sub hg).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hsub : Ici a ∩ exᶜ ⊆ Ici a ∩ (fun x => f x - g x) ⁻¹' Ici 0 :=
    fun x hx => ⟨hx.1, sub_nonneg.2 (h x hx.1 hx.2)⟩
  have h1 : Ioi a ⊆ closure (Ici a ∩ exᶜ) :=
    (hdense.open_subset_closure_inter isOpen_Ioi).trans
      (closure_mono (inter_subset_inter_left _ Ioi_subset_Ici_self))
  have h2 : Ici a ⊆ closure (Ici a ∩ exᶜ) := by
    calc Ici a = closure (Ioi a) := (closure_Ioi a).symm
      _ ⊆ closure (Ici a ∩ exᶜ) := closure_minimal h1 isClosed_closure
  intro x hx
  have := (closure_minimal hsub hcl) (h2 hx)
  exact sub_nonneg.1 this.2

theorem aTildeOf_continuousOn (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ContinuousOn (aTildeOf D P c) (Ici (xsplitOf D P c)) := by
  obtain ⟨c1a, hc1a, haT⟩ := aTildeOf_spec D P hν
  obtain ⟨C0, c1s, hc1s, hs⟩ := chiTildeOf_scaleHyp D P hν
  refine ⟨max (max c1a c1s) (4 / P.ν0), le_trans hc1a (le_trans (le_max_left _ _) (le_max_left _ _)), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hca, hcs⟩, hc4⟩ := hc
  have hν0 := P.ν0_pos
  have hsh := hs c hcs
  have hmono := s_strictMono hsh
  have hspec := haT c hca
  set N : ℝ := (Nsplit P c : ℝ) with hN
  set g : ℝ → ℝ := fun x => if xsplitOf D P c ≤ x then aTildeOf D P c x else N + (x - xsplitOf D P c) with hg
  have hNx : N ≤ aTildeOf D P c (xsplitOf D P c) := (hspec _ le_rfl).2.2
  have hN1' : (1 : ℝ) ≤ N := by
    have h2c : 2 / P.ν0 ≤ c := by
      have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
      linarith
    have h4 : 4 ≤ P.ν0 * c := by
      have := (div_le_iff₀ hν0).mp hc4; linarith
    have := (nsplit_ge P h2c).2
    linarith
  have hgmono : Monotone g := by
    intro x y hxy
    simp only [hg]
    by_cases hx : xsplitOf D P c ≤ x
    · have hy : xsplitOf D P c ≤ y := le_trans hx hxy
      rw [ite_eq_left hx, ite_eq_left hy]
      obtain ⟨hx1, hxχ, hxN⟩ := hspec x hx
      obtain ⟨hy1, hyχ, hyN⟩ := hspec y hy
      by_contra hlt
      have := hmono (mem_Ici.2 hy1) (mem_Ici.2 hx1) (not_le.1 hlt)
      linarith
    · rw [ite_eq_right hx]
      by_cases hy : xsplitOf D P c ≤ y
      · rw [ite_eq_left hy]
        have := (hspec y hy).2.2
        linarith [not_le.1 hx]
      · rw [ite_eq_right hy]; linarith
  have hgsurj : Function.Surjective g := by
    intro b
    by_cases hb : N ≤ b
    · have hb1 : 1 ≤ b := by linarith
      have hN1 : (1 : ℝ) ≤ N := hN1'
      have hxs : xsplitOf D P c ≤ chiTildeOf D P c b :=
        hmono.monotoneOn (mem_Ici.2 hN1) (mem_Ici.2 hb1) hb
      obtain ⟨ha1, haχ, -⟩ := hspec _ hxs
      have hab : aTildeOf D P c (chiTildeOf D P c b) = b :=
        hmono.injOn (mem_Ici.2 ha1) (mem_Ici.2 hb1) haχ
      exact ⟨chiTildeOf D P c b, by simp only [hg]; rw [ite_eq_left hxs]; exact hab⟩
    · exact ⟨xsplitOf D P c + (b - N), by simp only [hg]; rw [ite_eq_right (by linarith)]; ring⟩
  have hgc := hgmono.continuous_of_surjective hgsurj
  refine hgc.continuousOn.congr fun x hx => ?_
  simp only [hg]; exact (ite_eq_left hx).symm

theorem aTilde_continuousOn (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ContinuousOn (aTilde P c) (Ici (xsplit P c)) := by
  obtain ⟨c1, hc1, h⟩ := aTildeOf_continuousOn OuterStrip.virasoroOuterTipDatum P hν
  refine ⟨c1, hc1, fun c hc => ?_⟩
  have hc0 : 0 < c := by linarith
  have h1 := h c hc
  rw [xsplitOf_virasoro_pos P hc0] at h1
  exact h1.congr fun x _ => (aTildeOf_virasoro P hc0 x).symm

/-- The nodes `x = χ̃_{k+2}^{(D)}` and the points `x = χ̃_n^{(D)} - m (χ̃_n^{(D)})'`. -/
def excSetOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (c : ℝ) : Set ℝ :=
  {x | ∃ k : ℕ, x = chiTildeOf D P c ((k + 2 : ℕ) : ℝ)} ∪
    {x | ∃ (n : ℕ) (m : ℤ), x = chiTildeOf D P c (n : ℝ) - m * deriv (chiTildeOf D P c) (n : ℝ)}

theorem excSetOf_countable (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (c : ℝ) :
    (excSetOf D P c).Countable := by
  have h1 : {x | ∃ k : ℕ, x = chiTildeOf D P c ((k + 2 : ℕ) : ℝ)} ⊆
      range (fun k : ℕ => chiTildeOf D P c ((k + 2 : ℕ) : ℝ)) := fun x ⟨k, hk⟩ => ⟨k, hk.symm⟩
  have h2 : {x | ∃ (n : ℕ) (m : ℤ), x = chiTildeOf D P c (n : ℝ) - m * deriv (chiTildeOf D P c) (n : ℝ)} ⊆
      range (fun p : ℕ × ℤ => chiTildeOf D P c (p.1 : ℝ) - p.2 * deriv (chiTildeOf D P c) (p.1 : ℝ)) :=
    fun x ⟨n, m, hx⟩ => ⟨(n, m), hx.symm⟩
  exact ((countable_range _).mono h1).union ((countable_range _).mono h2)

theorem cos_ne_one_of_not_excOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (c : ℝ) {x : ℝ}
    (hx : x ∉ excSetOf D P c) {n : ℕ} (hn : deriv (chiTildeOf D P c) (n : ℝ) ≠ 0) :
    Real.cos (2 * π * ((chiTildeOf D P c n - x) / deriv (chiTildeOf D P c) n)) ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := Real.cos_eq_one_iff _ |>.1 h
  apply hx
  right
  refine ⟨n, m, ?_⟩
  have h2 : (chiTildeOf D P c n - x) / deriv (chiTildeOf D P c) n = m := by
    have : (m : ℝ) * (2 * π) = 2 * π * ((chiTildeOf D P c n - x) / deriv (chiTildeOf D P c) n) := hm
    have hπ : (2 * π : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hπ; linarith
  rw [div_eq_iff hn] at h2
  linarith

/-- The nodes `x = χ̃_{k+2}` and the points `x = χ̃_n - m χ̃'_n` (`cos 2πς_n(x) = 1`). -/
def excSet (P : CutoffParams) (c : ℝ) : Set ℝ :=
  {x | ∃ k : ℕ, x = chiTilde P c ((k + 2 : ℕ) : ℝ)} ∪
    {x | ∃ (n : ℕ) (m : ℤ), x = chiTilde P c (n : ℝ) - m * deriv (chiTilde P c) (n : ℝ)}

theorem excSet_countable (P : CutoffParams) (c : ℝ) : (excSet P c).Countable := by
  have h1 : {x | ∃ k : ℕ, x = chiTilde P c ((k + 2 : ℕ) : ℝ)} ⊆
      range (fun k : ℕ => chiTilde P c ((k + 2 : ℕ) : ℝ)) := fun x ⟨k, hk⟩ => ⟨k, hk.symm⟩
  have h2 : {x | ∃ (n : ℕ) (m : ℤ), x = chiTilde P c (n : ℝ) - m * deriv (chiTilde P c) (n : ℝ)} ⊆
      range (fun p : ℕ × ℤ => chiTilde P c (p.1 : ℝ) - p.2 * deriv (chiTilde P c) (p.1 : ℝ)) :=
    fun x ⟨n, m, hx⟩ => ⟨(n, m), hx.symm⟩
  exact ((countable_range _).mono h1).union ((countable_range _).mono h2)

theorem cos_ne_one_of_not_exc (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : x ∉ excSet P c) {n : ℕ}
    (hn : deriv (chiTilde P c) (n : ℝ) ≠ 0) :
    Real.cos (2 * π * ((chiTilde P c n - x) / deriv (chiTilde P c) n)) ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := Real.cos_eq_one_iff _ |>.1 h
  apply hx
  right
  refine ⟨n, m, ?_⟩
  have h2 : (chiTilde P c n - x) / deriv (chiTilde P c) n = m := by
    have : (m : ℝ) * (2 * π) = 2 * π * ((chiTilde P c n - x) / deriv (chiTilde P c) n) := hm
    have hπ : (2 * π : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hπ; linarith
  rw [div_eq_iff hn] at h2
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.ge_of_countable_exc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ge_of_countable_exc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.aTilde_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aTilde_continuousOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.excSet_countable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms excSet_countable

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.cos_ne_one_of_not_exc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cos_ne_one_of_not_exc

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
