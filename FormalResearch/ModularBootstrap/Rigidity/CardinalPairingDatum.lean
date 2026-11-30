module

public import FormalResearch.ModularBootstrap.Rigidity.CardinalPairingCore
public import FormalResearch.ModularBootstrap.TwoLevel.ClarkRigidityData
public import FormalResearch.SignUncertainty.AirySquareKernel

/-!
# Two-zero ideal windows with a pair of surviving poles (PM-3A, Step 3 data)

For `m ≠ n` and `q < min p 0` there is an admissible ideal datum `δ = (p, q, K, s)` with
`K = max(m+1, n+1, 2)` whose sites `s_k` (`3 ≤ k ≤ K`) run through the Airy zeros `a_l`, `l ≤ K`, `l ≠ m+1, n+1`, so that
`Re F_δ (u) = (u - p)(u - q) P(u)` with `P = (k_m - k_n)² / (a_{m+1} - a_{n+1})²`, `k_i` the signed Airy cardinals
(`airyCardinalR`).  Consequently an ideal-window family for all admissible data gives `PairingFamily ν B P`.

* `exists_pairDatum`, `pairDatum_win`, `pairingFamily_cardinalSqDiff`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity

/-- The weight `P_{mn} = (k_m - k_n)² / (a_m - a_n)²` (`= Ai² / ((u - a_m)²(u - a_n)²)` off the nodes). -/
noncomputable def cardPairWeight (m n : ℕ) (u : ℝ) : ℝ :=
  (airyCardinalR m u - airyCardinalR n u) ^ 2 / (airyZ m - airyZ n) ^ 2

lemma continuous_cardPairWeight (m n : ℕ) : Continuous (cardPairWeight m n) := by
  unfold cardPairWeight
  have := continuous_airyCardinalR m; have := continuous_airyCardinalR n
  fun_prop

lemma cardPairWeight_nonneg (m n : ℕ) (u : ℝ) : 0 ≤ cardPairWeight m n u := by
  unfold cardPairWeight; positivity

lemma airyZ_ne {m n : ℕ} (h : m ≠ n) : airyZ m - airyZ n ≠ 0 :=
  sub_ne_zero.mpr fun he => h (airyZ_injective he)

/-- `(x - a_m)(x - a_n) (k_m - k_n)(x) = (a_m - a_n) Ai(x)`. -/
lemma cardinal_diff_mul (m n : ℕ) (x : ℝ) :
    (x - airyZ m) * (x - airyZ n) * (airyCardinalR m x - airyCardinalR n x) =
      (airyZ m - airyZ n) * airyAi x := by
  have hm := mul_airyCardinal m (x : ℂ)
  have hn := mul_airyCardinal n (x : ℂ)
  rw [← ofReal_airyCardinalR, airyAiC_ofReal] at hm hn
  have hm' : (x - airyZ m) * airyCardinalR m x = airyAi x := by exact_mod_cast hm
  have hn' : (x - airyZ n) * airyCardinalR n x = airyAi x := by exact_mod_cast hn
  linear_combination (x - airyZ n) * hm' - (x - airyZ m) * hn'

lemma cardPairWeight_mul_sq {m n : ℕ} (h : m ≠ n) (x : ℝ) :
    cardPairWeight m n x * ((x - airyZ m) * (x - airyZ n)) ^ 2 = airyAi x ^ 2 := by
  have h1 := cardinal_diff_mul m n x
  have h2 := airyZ_ne h
  unfold cardPairWeight
  field_simp
  have : ((x - airyZ m) * (x - airyZ n) * (airyCardinalR m x - airyCardinalR n x)) ^ 2 =
      ((airyZ m - airyZ n) * airyAi x) ^ 2 := by rw [h1]
  linear_combination this

/-- Existence of the datum: sites enumerate the Airy zeros other than `a_{m+1}`, `a_{n+1}` among the first `K`. -/
theorem exists_pairDatum {m n : ℕ} (hmn : m ≠ n) {p q : ℝ} (hqp : q < p) (hq : q < 0) :
    ∃ δ : IdealDatum, δ.Adm ∧ δ.p = p ∧ δ.q = q ∧ ∀ x : ℝ,
      windowDr δ.K x = (x - airyZ m) * (x - airyZ n) * ∏ k ∈ Finset.Icc 3 δ.K, (x - δ.s k) := by
  classical
  set K : ℕ := max (max (m + 1) (n + 1)) 2 with hK
  set T : Finset ℕ := ((Finset.Icc 1 K).erase (m + 1)).erase (n + 1) with hT
  have hmK : m + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hnK : n + 1 ∈ (Finset.Icc 1 K).erase (m + 1) :=
    Finset.mem_erase.2 ⟨by omega, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have hcard : T.card = K - 2 := by
    rw [hT, Finset.card_erase_of_mem hnK, Finset.card_erase_of_mem hmK]; simp; omega
  have hcard' : (Finset.Icc 3 K).card = K - 2 := by simp
  obtain ⟨σ, hσ⟩ := Set.Finite.exists_bijOn_of_encard_eq (s := ((Finset.Icc 3 K : Finset ℕ) : Set ℕ))
    (t := (T : Set ℕ)) (Finset.finite_toSet _) (by
      rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, hcard, hcard'])
  have hσT : ∀ k ∈ Finset.Icc 3 K, σ k ∈ T := fun k hk => hσ.mapsTo (by simpa using hk)
  have hTmem : ∀ l ∈ T, 1 ≤ l ∧ l ≤ K ∧ l ≠ m + 1 ∧ l ≠ n + 1 := fun l hl => by
    simp only [hT, Finset.mem_erase, Finset.mem_Icc] at hl
    exact ⟨hl.2.2.1, hl.2.2.2, hl.2.1, hl.1⟩
  let δ : IdealDatum := ⟨p, q, K, fun k => airyZero (σ k)⟩
  have hprod : ∀ x : ℝ, ∏ k ∈ Finset.Icc 3 K, (x - airyZero (σ k)) = ∏ l ∈ T, (x - airyZero l) := fun x =>
    Finset.prod_nbij σ hσT (fun a ha b hb h => hσ.injOn (by simpa using ha) (by simpa using hb) h)
      (fun l hl => by
        obtain ⟨k, hk, rfl⟩ := hσ.surjOn (show l ∈ (T : Set ℕ) from hl)
        exact ⟨k, by simpa using hk, rfl⟩) (fun _ _ => rfl)
  refine ⟨δ, ⟨hqp, hq, by simp [δ, hK], fun k hk3 hkK => airyZero_neg _, ?_, ?_⟩, rfl, rfl, fun x => ?_⟩
  · intro j k hj hjK hk hkK hjk
    change j ≤ K at hjK
    change k ≤ K at hkK
    have hj' := hTmem _ (hσT j (by simp [hj, hjK]))
    have hk' := hTmem _ (hσT k (by simp [hk, hkK]))
    exact hσ.injOn (by simp [hj, hjK])
      (by simp [hk, hkK])
      (airyZero_inj hj'.1 hk'.1 hjk)
  · intro k hk3 hkK j hj hjeq
    change k ≤ K at hkK
    change K < j at hj
    have hk' := hTmem _ (hσT k (by simp [hk3, hkK]))
    have := airyZero_inj hk'.1 (by omega) hjeq
    have h2 := hk'.2.1
    omega
  · simp only [δ, windowDr]
    rw [hprod, ← Finset.mul_prod_erase (Finset.Icc 1 K) _ hmK,
      ← Finset.mul_prod_erase ((Finset.Icc 1 K).erase (m + 1)) _ hnK]
    simp only [airyZ]; ring

/-- The ideal window of the pair datum is `(u - p)(u - q) P_{mn}(u)`. -/
theorem pairDatum_win {m n : ℕ} (hmn : m ≠ n) {δ : IdealDatum}
    (hD : ∀ x : ℝ, windowDr δ.K x = (x - airyZ m) * (x - airyZ n) * ∏ k ∈ Finset.Icc 3 δ.K, (x - δ.s k))
    (x : ℝ) : δ.win x = (x - δ.p) * (x - δ.q) * cardPairWeight m n x := by
  have hcont : Continuous (fun x => (x - δ.p) * (x - δ.q) * cardPairWeight m n x) := by
    have := continuous_cardPairWeight m n; fun_prop
  have hdense : Dense {x : ℝ | windowDr δ.K x ≠ 0} := by
    have hcnt : (airyZero '' (Finset.Icc 1 δ.K : Set ℕ)).Countable :=
      ((Finset.Icc 1 δ.K : Set ℕ).toFinite.image _).countable
    refine (Set.Countable.dense_compl ℝ hcnt).mono fun x hx => ?_
    show windowDr δ.K x ≠ 0
    unfold windowDr
    refine Finset.prod_ne_zero_iff.2 fun j hj h0 => hx ⟨j, by simpa using hj, (sub_eq_zero.1 h0).symm⟩
  refine congrFun (Continuous.ext_on hdense δ.continuous_win hcont fun x hx => ?_) x
  have hx : windowDr δ.K x ≠ 0 := hx
  have hspec := δ.win_spec x
  set E : ℝ := ∏ k ∈ Finset.Icc 3 δ.K, (x - δ.s k) with hE
  have hNr : δ.Nr x = (x - δ.p) * (x - δ.q) * E ^ 2 := by
    unfold IdealDatum.Nr; rw [hE, Finset.prod_pow]
  have hW : (x - airyZ m) * (x - airyZ n) ≠ 0 := by
    intro h0; apply hx; rw [hD x, h0, zero_mul]
  have hE0 : E ≠ 0 := by
    intro h0; apply hx; rw [hD x]; exact mul_eq_zero_of_right _ h0
  have hcp := cardPairWeight_mul_sq hmn x
  rw [hD x, hNr] at hspec
  have hW2 : ((x - airyZ m) * (x - airyZ n)) ^ 2 ≠ 0 := pow_ne_zero 2 hW
  have hE2 : E ^ 2 ≠ 0 := pow_ne_zero 2 hE0
  apply mul_right_cancel₀ (mul_ne_zero hW2 hE2)
  have : δ.win x * (((x - airyZ m) * (x - airyZ n)) ^ 2 * E ^ 2) =
      airyAi x ^ 2 * ((x - δ.p) * (x - δ.q) * E ^ 2) := by linear_combination hspec
  rw [this, ← hcp]; ring

/-- **Step 3 data**: if `ν` satisfies the ideal inequality for every admissible two-zero ideal datum, then
`(u - p)(u - q) P_{mn}` is an ideal window for every `q < min p 0`. -/
theorem pairingFamily_cardPairWeight {ν : Measure ℝ} {B : ℝ}
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B δ.win δ.q (∫ u, δ.win u))
    {m n : ℕ} (hmn : m ≠ n) : PairingFamily ν B (cardPairWeight m n) := by
  intro p q hqp hq
  obtain ⟨δ, hadm, rfl, rfl, hD⟩ := exists_pairDatum hmn hqp hq
  have hw : δ.win = fun u => (u - δ.p) * (u - δ.q) * cardPairWeight m n u :=
    funext (pairDatum_win hmn hD)
  have := hI δ hadm
  rwa [hw] at this


/-- info: 'FormalResearch.ModularBootstrap.Rigidity.pairingFamily_cardPairWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairingFamily_cardPairWeight

end FormalResearch.ModularBootstrap.Rigidity
