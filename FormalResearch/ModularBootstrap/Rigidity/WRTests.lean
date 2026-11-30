module

public import FormalResearch.ModularBootstrap.Rigidity.WRSplit
public import FormalResearch.ModularBootstrap.FoldTip.DualMeasures

/-!
# Exactness of the Lemma WR test functions on an abstract measure (PM-3A, WR factors)

`paper: positive_mixtures.tex`, proof of Theorem PM.12 (`pmix:rigidity`) (c); `recalled_paper1.tex`, Lemma WR (`sr:WR`).

For a Hermite-Biehler level `D : ShellHBData` (`G_N = ± N² / ∏_{t∈S} (t - u)`, `m = |S|`) and `ν` locally finite,
carried by `(-∞, B₀]`, with the ideal inequality for every admissible two-zero datum:

* `hb_simple_exact`: for `z ∈ S` and every real `p`, the test `Re hbSimpleTest D z p` (`= (u - p)/(u - z) · G_N`) is
  `ν`-integrable and `∫ · dν = ∫ · du`.  Taking `p = z` gives `G_N` itself (`hb_G_exact`).
* `hb_paired_exact`: for `k ≥ m` and all real `b, q`, the same for `Re hbPairedTest D k b q`
  (`= ((u - b)/(u - z_k))² ((u - q)/(u - t_m)) G_N`).

Method (`wr_split_exact`): split the denominator nodes into two groups so that the test is `ℓ f g` with
`f = a N / ∏_{W₂ ∪ A}`, `g = b N / ∏_{W₂ ∪ A'}` (`m = 2d + 2`: `ℓ` constant; `m = 2d + 1`: `ℓ` linear, the `u`-weighted
identity), every degree budget being tight.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.FoldTip

lemma exists_split_finset (W : Finset ℝ) (n : ℕ) (h : n ≤ W.card) :
    ∃ A A' : Finset ℝ, Disjoint A A' ∧ A ∪ A' = W ∧ A.card = n ∧ A'.card = W.card - n := by
  classical
  obtain ⟨A, hA, hc⟩ := Finset.exists_subset_card_eq h
  refine ⟨A, W \ A, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA, hc, ?_⟩
  rw [Finset.card_sdiff_of_subset hA, hc]

lemma bound_const_one (z : ℂ) : ‖(1 : ℂ)‖ ≤ 1 * (1 + ‖z‖) ^ 0 := by simp

lemma bound_sub (p : ℝ) (z : ℂ) : ‖z - (p : ℂ)‖ ≤ (1 + |p|) * (1 + ‖z‖) ^ 1 := by
  rw [pow_one]
  have h := norm_sub_le z (p : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  nlinarith [norm_nonneg z, abs_nonneg p]

lemma bound_sub_mul (p q : ℝ) (z : ℂ) :
    ‖(z - (p : ℂ)) * (z - (q : ℂ))‖ ≤ ((1 + |p|) * (1 + |q|)) * (1 + ‖z‖) ^ 2 := by
  rw [norm_mul]
  have h1 := bound_sub p z
  have h2 := bound_sub q z
  rw [pow_one] at h1 h2
  calc ‖z - (p : ℂ)‖ * ‖z - (q : ℂ)‖ ≤ ((1 + |p|) * (1 + ‖z‖)) * ((1 + |q|) * (1 + ‖z‖)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma hbSimpleTest_eq_of_ne (D : ShellHBData) {z : ℝ} (hz : z ∈ D.S) (p : ℝ) {x : ℝ} (hx : x ≠ z) :
    hbSimpleTest D z p (x : ℂ) = (((x : ℂ) - p) / ((x : ℂ) - z)) * D.G (x : ℂ) := by
  have hne : (x : ℂ) ≠ (z : ℂ) := fun h => hx (Complex.ofReal_injective h)
  have hne' : (x : ℂ) - (z : ℂ) ≠ 0 := sub_ne_zero.mpr hne
  unfold hbSimpleTest
  rw [dslope_of_ne _ hne, slope_def_field, D.G_eq_zero_on_S z hz, sub_zero]
  push_cast
  field_simp
  ring

/-- Real-valuedness and the entire structure of `N = P Ai + Q Ai'`. -/
lemma airyPQN_real (D : ShellHBData) (x : ℝ) : (airyPQN D.P D.Q (x : ℂ)).im = 0 := by
  rw [airyPQN_ofReal, Complex.ofReal_im]

lemma hb_sign_abs (D : ShellHBData) : |((-1 : ℝ) ^ D.S.card)| = 1 := by simp

lemma hb_sign_ne (D : ShellHBData) : ((-1 : ℝ) ^ D.S.card) ≠ 0 := pow_ne_zero _ (by norm_num)

/-! ### Simple tests -/

/-- Exactness of the simple test `Re hbSimpleTest D z p`, `z ∈ S`, `p` real. -/
theorem hb_simple_exact {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B₀ : ℝ} (hB₀ : ν (Ioi B₀) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B₀ δ.win δ.q (∫ u, δ.win u))
    (D : ShellHBData) {z : ℝ} (hz : z ∈ D.S) (p : ℝ) :
    Integrable (fun x : ℝ => (hbSimpleTest D z p (x : ℂ)).re) ν ∧
      ∫ x : ℝ, (hbSimpleTest D z p (x : ℂ)).re ∂ν = ∫ x : ℝ, (hbSimpleTest D z p (x : ℂ)).re := by
  classical
  set ε : ℝ := (-1 : ℝ) ^ D.S.card with hε
  have hNd := differentiable_airyPQN D.P D.Q
  obtain ⟨hcl, -, -, -, -⟩ := hb_simple_test_props D hz p
  set W₁ : Finset ℝ := D.S.erase z with hW₁
  have hW₁card : W₁.card = D.S.card - 1 := Finset.card_erase_of_mem hz
  have hpos : 0 < D.S.card := D.S_nonempty.card_pos
  have hzW : ∀ A : Finset ℝ, A ⊆ W₁ → Disjoint ({z} : Finset ℝ) A := fun A hA =>
    Finset.disjoint_singleton_left.2 fun h => by simpa [hW₁] using hA h
  have hprS : ∀ x : ℝ, at47_pr D.S (x : ℂ) = ((x : ℂ) - z) * at47_pr W₁ (x : ℂ) := fun x => by
    unfold at47_pr; exact (Finset.mul_prod_erase D.S (fun t => (x : ℂ) - t) hz).symm
  have hform : ∀ x : ℝ, x ∉ ({z} : Finset ℝ) →
      hbSimpleTest D z p (x : ℂ) * (at47_pr {z} (x : ℂ) ^ 2 * at47_pr W₁ (x : ℂ)) =
        ((x : ℂ) - p) * (ε * airyPQN D.P D.Q (x : ℂ) ^ 2) := fun x hx => by
    have hxz : x ≠ z := by simpa using hx
    have hx' : (x : ℂ) - z ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxz)
    have hG := D.G_prod_eq (x : ℂ)
    rw [hprS x] at hG
    rw [hbSimpleTest_eq_of_ne D hz p hxz]
    have hp1 : at47_pr {z} (x : ℂ) = (x : ℂ) - z := by simp [at47_pr]
    rw [hp1]
    calc ((x : ℂ) - p) / ((x : ℂ) - z) * D.G (x : ℂ) * (((x : ℂ) - z) ^ 2 * at47_pr W₁ (x : ℂ))
        = ((x : ℂ) - p) * (D.G (x : ℂ) * (((x : ℂ) - z) * at47_pr W₁ (x : ℂ))) := by
          field_simp
      _ = _ := by rw [hG]
  rcases Nat.even_or_odd' D.S.card with ⟨d, hd | hd⟩
  · -- `m = 2 d`, `d ≥ 1`: `|A| = d - 1`, `|A'| = d`
    have hd1 : 1 ≤ d := by omega
    obtain ⟨A, A', hAA', hU, hA, hA'⟩ := exists_split_finset W₁ (d - 1) (by omega)
    have hAW : A ⊆ W₁ := hU ▸ Finset.subset_union_left
    have hA'W : A' ⊆ W₁ := hU ▸ Finset.subset_union_right
    refine wr_split_exact hB₀ hI D.G_inAiryClass hNd (airyPQN_real D) (hb_sign_abs D) D.G_prod_eq
      {z} A A' (hzW A hAW) (hzW A' hA'W) hAA' ?_ (a := fun _ => 1) (b := fun w => w - (p : ℂ))
      (da := 0) (db := 1) (Ca := 1) (Cb := 1 + |p|) (differentiable_const (1 : ℂ)) (fun x => by simp)
      (differentiable_id.sub_const _) (fun x => by simp) (fun z => bound_const_one z)
      (fun z => bound_sub p z) 0 ε hcl.1 {z} ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_union, Finset.mem_singleton] at ht
      rcases ht with rfl | h | h
      · exact D.S_zero hz
      · exact D.S_zero (Finset.mem_of_mem_erase (hAW h))
      · exact D.S_zero (Finset.mem_of_mem_erase (hA'W h))
    · intro x hx
      rw [hU, hform x hx]
      push_cast
      field_simp
      ring
    · simp only [↓reduceIte, Finset.card_singleton, hA]; omega
    · simp only [↓reduceIte, Finset.card_singleton, hA']; omega
  · -- `m = 2 d + 1`: `|A| = |A'| = d`
    obtain ⟨A, A', hAA', hU, hA, hA'⟩ := exists_split_finset W₁ d (by omega)
    have hAW : A ⊆ W₁ := hU ▸ Finset.subset_union_left
    have hA'W : A' ⊆ W₁ := hU ▸ Finset.subset_union_right
    have hεne : ε ≠ 0 := hb_sign_ne D
    refine wr_split_exact hB₀ hI D.G_inAiryClass hNd (airyPQN_real D) (hb_sign_abs D) D.G_prod_eq
      {z} A A' (hzW A hAW) (hzW A' hA'W) hAA' ?_ (a := fun _ => 1) (b := fun _ => 1)
      (da := 0) (db := 0) (Ca := 1) (Cb := 1) (differentiable_const (1 : ℂ)) (fun x => by simp)
      (differentiable_const (1 : ℂ)) (fun x => by simp) (fun z => bound_const_one z) (fun z => bound_const_one z)
      ε (-(ε * p)) hcl.1 {z} ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_union, Finset.mem_singleton] at ht
      rcases ht with rfl | h | h
      · exact D.S_zero hz
      · exact D.S_zero (Finset.mem_of_mem_erase (hAW h))
      · exact D.S_zero (Finset.mem_of_mem_erase (hA'W h))
    · intro x hx
      rw [hU, hform x hx]
      have hxz : (x : ℂ) - z ≠ 0 := sub_ne_zero.mpr (by
        have : x ≠ z := by simpa using hx
        exact_mod_cast this)
      push_cast
      field_simp
      ring
    · simp only [hεne, ite_false, hA]; simp only [Finset.card_singleton]; omega
    · simp only [hεne, ite_false, hA']; simp only [Finset.card_singleton]; omega

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.hb_simple_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_simple_exact

/-- The top prescribed site `t_m = D.tm` gives back `G_N` itself: `hbSimpleTest D tm tm = G`. -/
lemma hbSimpleTest_self (D : ShellHBData) (u : ℂ) : hbSimpleTest D D.tm D.tm u = D.G u := by
  simp [hbSimpleTest]

/-- Exactness of `G_N` (the case `p = z = t_m` of `hb_simple_exact`): `Re G_N ∈ L¹(ν)` and
`∫ Re G_N dν = ∫ Re G_N du (= 0)`. -/
theorem hb_G_exact {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B₀ : ℝ} (hB₀ : ν (Ioi B₀) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B₀ δ.win δ.q (∫ u, δ.win u)) (D : ShellHBData) :
    Integrable (fun x : ℝ => (D.G (x : ℂ)).re) ν ∧
      ∫ x : ℝ, (D.G (x : ℂ)).re ∂ν = ∫ x : ℝ, (D.G (x : ℂ)).re := by
  have := hb_simple_exact hB₀ hI D D.tm_mem D.tm
  simpa only [hbSimpleTest_self] using this

/-! ### Paired tests -/

/-- Exactness of the paired test `Re hbPairedTest D k b q`, `k ≥ |S|`, `b, q` real. -/
theorem hb_paired_exact {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B₀ : ℝ} (hB₀ : ν (Ioi B₀) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B₀ δ.win δ.q (∫ u, δ.win u))
    (D : ShellHBData) {k : ℕ} (hk : D.S.card ≤ k) (b q : ℝ) :
    Integrable (fun x : ℝ => (hbPairedTest D k b q (x : ℂ)).re) ν ∧
      ∫ x : ℝ, (hbPairedTest D k b q (x : ℂ)).re ∂ν =
        ∫ x : ℝ, (hbPairedTest D k b q (x : ℂ)).re := by
  classical
  set ε : ℝ := (-1 : ℝ) ^ D.S.card with hε
  have hNd := differentiable_airyPQN D.P D.Q
  have hpr := hb_paired_test_props D hk b q
  dsimp only at hpr
  obtain ⟨hcl, hform, -, -⟩ := hpr
  set zk : ℝ := hbZeroEnum D k with hzk
  have ht : IsHbZeroEnum D.P D.Q (hbZeroEnum D) := hbZeroEnum_spec D
  have hpos : 0 < D.S.card := D.S_nonempty.card_pos
  have hm0_lt : D.S.card - 1 < k := by omega
  have htm_eq : hbZeroEnum D (D.S.card - 1) = D.tm := (D.tm_eq_hbNode ht).symm
  have hzk_lt : zk < D.tm := htm_eq ▸ ht.1 hm0_lt
  have hzkS : zk ∉ D.S := fun h => not_le.mpr hzk_lt (D.tm_min zk h)
  have hzk_ne : zk ≠ D.tm := hzk_lt.ne
  have hNzk : airyPQN D.P D.Q (zk : ℂ) = 0 := (nodeZero_iff D zk).2 ((ht.2 zk).2 ⟨k, rfl⟩)
  set W₁ : Finset ℝ := D.S.erase D.tm with hW₁
  have hW₁card : W₁.card = D.S.card - 1 := Finset.card_erase_of_mem D.tm_mem
  have hW₂disj : ∀ A : Finset ℝ, A ⊆ W₁ → Disjoint ({zk, D.tm} : Finset ℝ) A := fun A hA => by
    rw [Finset.disjoint_left]
    intro t ht' htA
    have htS : t ∈ D.S.erase D.tm := hA htA
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl
    · exact hzkS (Finset.mem_of_mem_erase htS)
    · exact (Finset.notMem_erase _ _) htS
  have hprS : ∀ x : ℝ, at47_pr D.S (x : ℂ) = ((x : ℂ) - D.tm) * at47_pr W₁ (x : ℂ) := fun x => by
    unfold at47_pr; exact (Finset.mul_prod_erase D.S (fun t => (x : ℂ) - t) D.tm_mem).symm
  have hprW : ∀ x : ℝ, at47_pr ({zk, D.tm} : Finset ℝ) (x : ℂ) = ((x : ℂ) - zk) * ((x : ℂ) - D.tm) := fun x => by
    unfold at47_pr; rw [Finset.prod_pair hzk_ne]
  have hT : ∀ x : ℝ, x ∉ ({zk, D.tm} : Finset ℝ) →
      hbPairedTest D k b q (x : ℂ) * (at47_pr ({zk, D.tm} : Finset ℝ) (x : ℂ) ^ 2 * at47_pr W₁ (x : ℂ)) =
        ((x : ℂ) - b) ^ 2 * ((x : ℂ) - q) * (ε * airyPQN D.P D.Q (x : ℂ) ^ 2) := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨hxk, hxm⟩ := hx
    have hxk' : (x : ℂ) - zk ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxk)
    have hxm' : (x : ℂ) - D.tm ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxm)
    have hG := D.G_prod_eq (x : ℂ)
    rw [hprS x] at hG
    have hTre : hbPairedTest D k b q (x : ℂ) =
        (((x : ℂ) - b) / ((x : ℂ) - zk)) ^ 2 * (((x : ℂ) - q) / ((x : ℂ) - D.tm)) * D.G (x : ℂ) := by
      have h1 : hbPairedTest D k b q (x : ℂ) = (((hbPairedTest D k b q (x : ℂ)).re : ℝ) : ℂ) :=
        Complex.ext rfl (hcl.2.2.2 x)
      have h2 : D.G (x : ℂ) = (((D.G (x : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (D.G_real x)
      rw [h1, hform x hxk hxm, h2]
      push_cast
      rfl
    rw [hTre, hprW x]
    calc (((x : ℂ) - b) / ((x : ℂ) - zk)) ^ 2 * (((x : ℂ) - q) / ((x : ℂ) - D.tm)) * D.G (x : ℂ) *
          ((((x : ℂ) - zk) * ((x : ℂ) - D.tm)) ^ 2 * at47_pr W₁ (x : ℂ))
        = ((x : ℂ) - b) ^ 2 * ((x : ℂ) - q) *
            (D.G (x : ℂ) * (((x : ℂ) - D.tm) * at47_pr W₁ (x : ℂ))) := by
          field_simp
      _ = _ := by rw [hG]
  have hnodes : ∀ A A' : Finset ℝ, A ⊆ W₁ → A' ⊆ W₁ →
      ∀ t ∈ ({zk, D.tm} : Finset ℝ) ∪ (A ∪ A'), airyPQN D.P D.Q (t : ℂ) = 0 := by
    intro A A' hA hA' t ht'
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with (rfl | rfl) | h | h
    · exact hNzk
    · exact D.S_zero D.tm_mem
    · exact D.S_zero (Finset.mem_of_mem_erase (hA h))
    · exact D.S_zero (Finset.mem_of_mem_erase (hA' h))
  rcases Nat.even_or_odd' D.S.card with ⟨d, hd | hd⟩
  · -- `m = 2 d`: `|A| = d - 1`, `|A'| = d`
    obtain ⟨A, A', hAA', hU, hA, hA'⟩ := exists_split_finset W₁ (d - 1) (by omega)
    have hAW : A ⊆ W₁ := hU ▸ Finset.subset_union_left
    have hA'W : A' ⊆ W₁ := hU ▸ Finset.subset_union_right
    have hW2 : ({zk, D.tm} : Finset ℝ).card = 2 := Finset.card_pair hzk_ne
    refine wr_split_exact hB₀ hI D.G_inAiryClass hNd (airyPQN_real D) (hb_sign_abs D) D.G_prod_eq
      {zk, D.tm} A A' (hW₂disj A hAW) (hW₂disj A' hA'W) hAA' (hnodes A A' hAW hA'W)
      (a := fun w => w - (b : ℂ)) (b := fun w => (w - (b : ℂ)) * (w - (q : ℂ)))
      (da := 1) (db := 2) (Ca := 1 + |b|) (Cb := (1 + |b|) * (1 + |q|))
      (differentiable_id.sub_const _) (fun x => by simp)
      ((differentiable_id.sub_const _).mul (differentiable_id.sub_const _)) (fun x => by simp)
      (fun z => bound_sub b z) (fun z => bound_sub_mul b q z) 0 ε hcl.1 {zk, D.tm} ?_ ?_ ?_
    · intro x hx
      rw [hU, hT x hx]
      push_cast
      ring
    · simp only [↓reduceIte, hW2, hA]; omega
    · simp only [↓reduceIte, hW2, hA']; omega
  · -- `m = 2 d + 1`: `|A| = |A'| = d`
    obtain ⟨A, A', hAA', hU, hA, hA'⟩ := exists_split_finset W₁ d (by omega)
    have hAW : A ⊆ W₁ := hU ▸ Finset.subset_union_left
    have hA'W : A' ⊆ W₁ := hU ▸ Finset.subset_union_right
    have hW2 : ({zk, D.tm} : Finset ℝ).card = 2 := Finset.card_pair hzk_ne
    have hεne : ε ≠ 0 := hb_sign_ne D
    refine wr_split_exact hB₀ hI D.G_inAiryClass hNd (airyPQN_real D) (hb_sign_abs D) D.G_prod_eq
      {zk, D.tm} A A' (hW₂disj A hAW) (hW₂disj A' hA'W) hAA' (hnodes A A' hAW hA'W)
      (a := fun w => w - (b : ℂ)) (b := fun w => w - (b : ℂ))
      (da := 1) (db := 1) (Ca := 1 + |b|) (Cb := 1 + |b|)
      (differentiable_id.sub_const _) (fun x => by simp)
      (differentiable_id.sub_const _) (fun x => by simp)
      (fun z => bound_sub b z) (fun z => bound_sub b z) ε (-(ε * q)) hcl.1 {zk, D.tm} ?_ ?_ ?_
    · intro x hx
      rw [hU, hT x hx]
      push_cast
      ring
    · simp only [hεne, ite_false, hW2, hA]; omega
    · simp only [hεne, ite_false, hW2, hA']; omega

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.hb_G_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_G_exact

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.hb_paired_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_paired_exact

end FormalResearch.ModularBootstrap.Rigidity
