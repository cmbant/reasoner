module

public import FormalResearch.ModularBootstrap.Poincare.BottomRows
public import Mathlib.Data.ZMod.Units
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Row indexing of the Poincare sum and the Mobius formula (package P1b)

The primitive rows `v = (c, d)` of `SL(2, Z)` with `c > 0` are indexed bijectively by triples
`(c, d0, n)` with `c : PNat`, `d0 : (ZMod c)ˣ` and `n : Z`, through `d = d0.val + c n`
(`rowCD`).  The rows `(0, ±1)` give the identity term and the rows with `c < 0` pair with `c > 0`
through `negRow`, so for a `T`-periodic seed with absolutely summable `liftSeed`

`poincareSum ψ τ = ψ τ + ∑' c : ℕ+, ∑ d0 : (ZMod c)ˣ, ∑' n : ℤ, ψ (γ_{c,d0,n} • τ)`

(`poincareSum_eq_seed_add_tsum`).  For `c ≠ 0` the Mobius map is
`γ • τ = a / c - 1 / (c^2 (τ + d / c))` with `a` the actual top-left entry
(`moebius_eq_sub_inv`), and `a ≡ d⁻¹ (mod c)` (`zmod_topLeft_eq_inv`), so phases `e^{2πi J a / c}`
depend on `d0` only.
-/

@[expose] public section

open UpperHalfPlane ModularGroup EisensteinSeries Filter
open scoped MatrixGroups UpperHalfPlane Matrix

namespace FormalResearch.ModularBootstrap.Poincare

/-- The primitive row `(c, d0.val + c n)` for `c : ℕ+`, `d0 : (ZMod c)ˣ`, `n : ℤ`. -/
def rowCD (c : ℕ+) (d0 : (ZMod c)ˣ) (n : ℤ) : gammaSet 1 1 0 :=
  ⟨![(c : ℤ), ((d0 : ZMod c).val : ℤ) + (c : ℤ) * n], by
    rw [mem_gammaSet_one]
    have h : IsCoprime ((c : ℕ) : ℤ) (((d0 : ZMod c).val : ℤ)) := by
      rw [← ZMod.isUnit_intCast_iff_isCoprime]
      simp
    simpa using h.add_mul_left_right n⟩

lemma rowCD_zero (c : ℕ+) (d0 : (ZMod c)ˣ) (n : ℤ) : (rowCD c d0 n).1 0 = ((c : ℕ) : ℤ) := rfl

lemma rowCD_one (c : ℕ+) (d0 : (ZMod c)ˣ) (n : ℤ) :
    (rowCD c d0 n).1 1 = ((d0 : ZMod c).val : ℤ) + ((c : ℕ) : ℤ) * n := rfl

/-- The map from index triples to positive rows. -/
def posRow (p : Σ c : ℕ+, Σ _ : (ZMod c)ˣ, ℤ) : {v : gammaSet 1 1 0 // 0 < v.1 0} :=
  ⟨rowCD p.1 p.2.1 p.2.2, by rw [rowCD_zero]; exact_mod_cast p.1.pos⟩

lemma posRow_bijective : Function.Bijective posRow := by
  constructor
  · rintro ⟨c, d0, n⟩ ⟨c', d0', n'⟩ h
    have h0 := congrArg (fun w => w.1.1 0) h
    have h1 := congrArg (fun w => w.1.1 1) h
    simp only [posRow, rowCD_zero, rowCD_one] at h0 h1
    have hc : c = c' := PNat.coe_injective (by exact_mod_cast h0)
    subst hc
    have hd : d0 = d0' := by
      have := congrArg (fun z : ℤ => (z : ZMod c)) h1
      simp at this
      exact Units.ext (by simpa [ZMod.natCast_zmod_val] using this)
    subst hd
    have hn : n = n' := by
      have hc0 : ((c : ℕ) : ℤ) ≠ 0 := by exact_mod_cast c.ne_zero
      exact mul_left_cancel₀ hc0 (add_left_cancel h1)
    subst hn; rfl
  · rintro ⟨v, hv⟩
    have hv' : 0 < (v.1 0).toNat := by omega
    set c : ℕ+ := ⟨(v.1 0).toNat, hv'⟩ with hcdef
    have hcv : ((c : ℕ) : ℤ) = v.1 0 := by simp [hcdef]; omega
    have hcop : IsCoprime ((c : ℕ) : ℤ) (v.1 1) := by
      rw [hcv]; exact (mem_gammaSet_one v.1).1 v.2
    obtain ⟨u, hu⟩ : IsUnit ((v.1 1 : ℤ) : ZMod c) :=
      (ZMod.isUnit_intCast_iff_isCoprime _ _).2 hcop
    have hdvd : ((c : ℕ) : ℤ) ∣ v.1 1 - ((u : ZMod c).val : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp [hu]
    obtain ⟨n, hn⟩ := hdvd
    refine ⟨⟨c, u, n⟩, Subtype.ext (Subtype.ext ?_)⟩
    ext j; fin_cases j
    · simpa [posRow, rowCD] using hcv
    · show ((u : ZMod c).val : ℤ) + ((c : ℕ) : ℤ) * n = v.1 1
      linarith

/-- The positive-row equivalence. -/
noncomputable def posRowEquiv : (Σ c : ℕ+, Σ _ : (ZMod c)ˣ, ℤ) ≃ {v : gammaSet 1 1 0 // 0 < v.1 0} :=
  Equiv.ofBijective posRow posRow_bijective

/-- The rows with `c < 0` are the negatives of the rows with `c > 0`. -/
def negPosEquiv : {v : gammaSet 1 1 0 // 0 < v.1 0} ≃ {v : gammaSet 1 1 0 // v.1 0 < 0} where
  toFun v := ⟨negRow v.1, by simpa [negRow] using v.2⟩
  invFun v := ⟨negRow v.1, by simpa [negRow] using v.2⟩
  left_inv v := by ext j; simp [negRow]
  right_inv v := by ext j; simp [negRow]

/-- The identity row `(0, 1)`. -/
def idRow : gammaSet 1 1 0 :=
  ⟨![0, 1], by rw [mem_gammaSet_one]; simpa using isCoprime_one_right⟩

lemma liftSeed_idRow {ψ : ℍ → ℂ} (hT : ∀ τ : ℍ, ψ (T • τ) = ψ τ) (τ : ℍ) :
    liftSeed ψ idRow τ = ψ τ := by
  have h := liftSeed_eq_of_bottom hT 1 idRow (by ext j; fin_cases j <;> simp [idRow]) τ
  rw [← h, one_smul]

lemma eq_idRow_or_neg {v : gammaSet 1 1 0} (h : v.1 0 = 0) : v = idRow ∨ v = negRow idRow := by
  have h1 : IsUnit (v.1 1) := by
    have := isCoprime_row v
    rwa [h, isCoprime_zero_left] at this
  rcases Int.isUnit_iff.mp h1 with h1 | h1
  · left; apply Subtype.ext; ext j; fin_cases j <;> simp [idRow, h, h1]
  · right; apply Subtype.ext; ext j; fin_cases j <;> simp [idRow, negRow, h, h1]

lemma tsum_zero_rows {ψ : ℍ → ℂ} (hT : ∀ τ : ℍ, ψ (T • τ) = ψ τ) (τ : ℍ) :
    ∑' x : {v : gammaSet 1 1 0 | v.1 0 = 0}, liftSeed ψ x τ = 2 * ψ τ := by
  have hset : {v : gammaSet 1 1 0 | v.1 0 = 0} = ↑({idRow, negRow idRow} : Finset (gammaSet 1 1 0)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · exact eq_idRow_or_neg
    · rintro (rfl | rfl) <;> simp [idRow, negRow]
  have hfin := Finset.tsum_subtype' ({idRow, negRow idRow} : Finset (gammaSet 1 1 0))
    (fun x => liftSeed ψ x τ)
  refine (tsum_congr_set_coe (fun x => liftSeed ψ x τ) hset).trans (hfin.trans ?_)
  have hne : idRow ≠ negRow idRow := by
    intro h
    have := congrArg (fun w : gammaSet 1 1 0 => w.1 1) h
    simp [idRow, negRow] at this
  rw [Finset.sum_pair hne, liftSeed_neg hT, liftSeed_idRow hT]; ring

/-- The sum over the rows with `c > 0` in `(c, d0, n)` coordinates. -/
lemma tsum_pos_rows {ψ : ℍ → ℂ} {τ : ℍ} (hs : Summable fun v : gammaSet 1 1 0 => liftSeed ψ v τ) :
    ∑' x : {v : gammaSet 1 1 0 // 0 < v.1 0}, liftSeed ψ x.1 τ =
      ∑' c : ℕ+, ∑ d0 : (ZMod c)ˣ, ∑' n : ℤ, liftSeed ψ (rowCD c d0 n) τ := by
  rw [← posRowEquiv.tsum_eq (fun x => liftSeed ψ x.1 τ)]
  have hg : Summable fun p : Σ c : ℕ+, Σ _ : (ZMod c)ˣ, ℤ => liftSeed ψ (posRowEquiv p).1 τ :=
    (posRowEquiv.summable_iff (f := fun x : {v : gammaSet 1 1 0 // 0 < v.1 0} => liftSeed ψ x.1 τ)).2
      (hs.subtype (fun v : gammaSet 1 1 0 => 0 < v.1 0))
  rw [hg.tsum_sigma' (fun c => hg.sigma_factor c)]
  refine tsum_congr fun c => ?_
  have hc := hg.sigma_factor c
  rw [hc.tsum_sigma' (fun d0 => hc.sigma_factor d0), tsum_fintype]
  rfl

/-- **Row decomposition of the Poincare sum.**  For a `T`-periodic seed with absolutely summable
`liftSeed`, the rows `(0, ±1)` give `ψ τ` and the rows with `c ≠ 0` are indexed by
`(c, d0, n)`, `c : ℕ+`, `d0 : (ZMod c)ˣ`, `n : ℤ`, with `d = d0.val + c n` (`rowCD`). -/
theorem poincareSum_eq_seed_add_tsum {ψ : ℍ → ℂ} (hT : ∀ τ : ℍ, ψ (T • τ) = ψ τ) {τ : ℍ}
    (hsum : Summable fun v : gammaSet 1 1 0 => ‖liftSeed ψ v τ‖) :
    poincareSum ψ τ = ψ τ + ∑' c : ℕ+, ∑ d0 : (ZMod c)ˣ, ∑' n : ℤ, liftSeed ψ (rowCD c d0 n) τ := by
  have hs : Summable fun v : gammaSet 1 1 0 => liftSeed ψ v τ := hsum.of_norm
  set Z : Set (gammaSet 1 1 0) := {v | v.1 0 = 0}
  set P : Set (gammaSet 1 1 0) := {v | 0 < v.1 0}
  set N : Set (gammaSet 1 1 0) := {v | v.1 0 < 0}
  have hZP : Disjoint Z P := Set.disjoint_left.2 fun v h1 h2 => by
    simp only [Z, P, Set.mem_ofPred_eq] at h1 h2; omega
  have hZPN : Disjoint (Z ∪ P) N := Set.disjoint_left.2 fun v h1 h2 => by
    simp only [Z, P, N, Set.mem_union, Set.mem_ofPred_eq] at h1 h2; omega
  have hU : Z ∪ P ∪ N = Set.univ := by
    ext v; simp only [Z, P, N, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
  have hsub : ∀ S : Set (gammaSet 1 1 0), Summable (fun x : S => liftSeed ψ x τ) :=
    fun S => hs.subtype (· ∈ S)
  have h1 : ∑' v : gammaSet 1 1 0, liftSeed ψ v τ =
      ∑' x : Z, liftSeed ψ x τ + ∑' x : P, liftSeed ψ x τ + ∑' x : N, liftSeed ψ x τ := by
    have e1 := tsum_univ (fun v : gammaSet 1 1 0 => liftSeed ψ v τ)
    have e2 := tsum_congr_set_coe (fun v : gammaSet 1 1 0 => liftSeed ψ v τ) hU
    have e3 := Summable.tsum_union_of_disjoint (f := fun v : gammaSet 1 1 0 => liftSeed ψ v τ)
      hZPN ((hsub (Z ∪ P))) (hsub N)
    have e4 := Summable.tsum_union_of_disjoint (f := fun v : gammaSet 1 1 0 => liftSeed ψ v τ)
      hZP (hsub Z) (hsub P)
    rw [← e1, ← e2, e3, e4]
  have hN : ∑' x : N, liftSeed ψ x τ = ∑' x : P, liftSeed ψ x τ := by
    calc ∑' x : N, liftSeed ψ x τ
        = ∑' x : {v : gammaSet 1 1 0 // v.1 0 < 0}, liftSeed ψ x.1 τ := rfl
      _ = ∑' x : {v : gammaSet 1 1 0 // 0 < v.1 0}, liftSeed ψ (negPosEquiv x).1 τ :=
          (negPosEquiv.tsum_eq (fun x : {v : gammaSet 1 1 0 // v.1 0 < 0} => liftSeed ψ x.1 τ)).symm
      _ = ∑' x : P, liftSeed ψ x τ := tsum_congr fun x => liftSeed_neg hT x.1 τ
  have hP := tsum_pos_rows hs
  have hZ : ∑' x : Z, liftSeed ψ x τ = 2 * ψ τ := tsum_zero_rows hT τ
  have hP' : ∑' x : P, liftSeed ψ x τ =
      ∑' x : {v : gammaSet 1 1 0 // 0 < v.1 0}, liftSeed ψ x.1 τ := rfl
  unfold poincareSum
  rw [h1, hN, hZ, hP', hP]
  ring

/-- The same with any `SL(2, ℤ)` matrices `γ c d0 n` with bottom row `(c, d0.val + c n)`. -/
theorem poincareSum_eq_seed_add_tsum_of_matrices {ψ : ℍ → ℂ} (hT : ∀ τ : ℍ, ψ (T • τ) = ψ τ)
    {τ : ℍ} (hsum : Summable fun v : gammaSet 1 1 0 => ‖liftSeed ψ v τ‖)
    (γ : (c : ℕ+) → (ZMod c)ˣ → ℤ → SL(2, ℤ))
    (hγ0 : ∀ c d0 n, (γ c d0 n : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = ((c : ℕ) : ℤ))
    (hγ1 : ∀ c d0 n, (γ c d0 n : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
      ((d0 : ZMod c).val : ℤ) + ((c : ℕ) : ℤ) * n) :
    poincareSum ψ τ = ψ τ + ∑' c : ℕ+, ∑ d0 : (ZMod c)ˣ, ∑' n : ℤ, ψ (γ c d0 n • τ) := by
  have key : ∀ c d0 n, ψ (γ c d0 n • τ) = liftSeed ψ (rowCD c d0 n) τ := fun c d0 n =>
    liftSeed_eq_of_bottom hT _ _ (by
      ext j; fin_cases j
      · exact hγ0 c d0 n
      · exact hγ1 c d0 n) τ
  simp only [key]
  exact poincareSum_eq_seed_add_tsum hT hsum

/-! ### The Mobius formula -/

/-- `γ • τ = a / c - 1 / (c² (τ + d / c))` for `γ = (a b; c d) ∈ SL(2, ℤ)`, `c ≠ 0`
(`a` the actual top-left entry). -/
lemma moebius_eq_sub_inv (γ : SL(2, ℤ)) (τ : ℍ) (hc : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ≠ 0) :
    ((γ • τ : ℍ) : ℂ) =
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) / ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) -
        1 / (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) ^ 2 *
          ((τ : ℂ) + ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) /
            ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ))) := by
  have hdet : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  have hc' : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have hden : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      UpperHalfPlane.coe_im, UpperHalfPlane.coe_re, zero_mul, add_zero, Complex.zero_im] at h2
    have h3 : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) = 0 := by
      rcases mul_eq_zero.1 h2 with h4 | h4
      · exact h4
      · exact absurd h4 τ.im_pos.ne'
    exact hc (by exact_mod_cast h3)
  have hτ : (τ : ℂ) + ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) /
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) ≠ 0 := by
    intro h
    apply hden
    have : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * ((τ : ℂ) + ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) /
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ)) = 0 := by rw [h, mul_zero]
    rw [← this]; field_simp
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  have hden' : (τ : ℂ) * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ≠ 0 := by rwa [mul_comm]
  have hden'' : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ≠ 0 := hden
  field_simp
  linear_combination (-1 : ℂ) * hdet

/-- `a d ≡ 1 (mod c)` for the entries of `γ ∈ SL(2, ℤ)` with `c = γ 1 0`. -/
lemma topLeft_mul_bottomRight_modEq (γ : SL(2, ℤ)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ≡ 1
      [ZMOD (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0] := by
  have := γ.det_coe
  rw [Matrix.det_fin_two] at this
  rw [Int.modEq_iff_dvd]
  exact ⟨-(γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1, by linear_combination (-1 : ℤ) * this⟩

/-- Residue lemma: if `c = γ 1 0` equals the natural number `n` (so `c ≥ 0`), then
`a ≡ d⁻¹` in `ZMod n`, so a phase `e^{2πi J a / c}` depends only on the unit `d mod c`. -/
lemma zmod_topLeft_eq_inv (γ : SL(2, ℤ)) {n : ℕ} (hn : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = n)
    (d0 : (ZMod n)ˣ) (hd : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ZMod n) = (d0 : ZMod n)) :
    (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod n) = ((d0⁻¹ : (ZMod n)ˣ) : ZMod n) := by
  have h := (ZMod.intCast_eq_intCast_iff _ _ n).2
    (hn ▸ topLeft_mul_bottomRight_modEq γ)
  push_cast at h
  rw [hd] at h
  calc (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod n)
      = ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) * ((d0 : ZMod n) * ((d0⁻¹ : (ZMod n)ˣ) : ZMod n)) := by
        simp
    _ = (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) * (d0 : ZMod n)) * ((d0⁻¹ : (ZMod n)ˣ) : ZMod n) := by
        ring
    _ = _ := by rw [h]; simp

/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Poincare.poincareSum_eq_seed_add_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms poincareSum_eq_seed_add_tsum

/-- info: 'FormalResearch.ModularBootstrap.Poincare.poincareSum_eq_seed_add_tsum_of_matrices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms poincareSum_eq_seed_add_tsum_of_matrices

/-- info: 'FormalResearch.ModularBootstrap.Poincare.moebius_eq_sub_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moebius_eq_sub_inv

/-- info: 'FormalResearch.ModularBootstrap.Poincare.zmod_topLeft_eq_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zmod_topLeft_eq_inv

/-- info: 'FormalResearch.ModularBootstrap.Poincare.posRow_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms posRow_bijective

end FormalResearch.ModularBootstrap.Poincare
