module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Height
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5UpsReal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Real

/-! # A5 step (2): the buffer-free mid-band height is a `WOn` function (`cts:upper-vac`,
`ctu:upper-transfer`)

`midCleanOf_wOn D`: `W(a) = U(a) (R_δ(χ̃^{(D)}_a) Θ^{(D)}(a) - q^{(D)}(a))` is `WOn (3 N)`, with a
constant independent of any buffer, matching the buffer-free height of `coshm1Of_mid_eq` at every
integer `2 a_0 ≤ k ≤ N` and its real-index formula on `[2 a_0, N]`. The Virasoro `midClean_wOn`
is re-derived from `midCleanOf_wOn virasoroUpperDatum`. Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open OuterStrip UpperDesign UpperE1 FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

/-- General-weight buffer-free mid-band height is `WOn (3 N)` over `D : UpperDatum`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem midCleanOf_wOn (D : UpperDatum) :
    ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → ∃ W : ℝ → ℝ, WOn (3 * (Nsplit P c : ℝ)) W K ∧
        (∀ k : ℕ, 2 * a0 ≤ (k : ℝ) → (k : ℝ) ≤ (Nsplit P c : ℝ) →
          W k = Upsilon c (chiTildeOf D.toOuterTipDatum P c (k : ℝ)) k *
            (Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c (k : ℝ)) *
                (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTildeOf D.toOuterTipDatum P c (k : ℝ))) * |airyZero k|))) -
              qSubOf D P c (chiTildeOf D.toOuterTipDatum P c (k : ℝ)))) ∧
        ∀ a : ℝ, 2 * a0 ≤ a → a ≤ (Nsplit P c : ℝ) →
          W a = (1 - airySite 1 / airySite a) *
            Real.exp (|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK (chiTildeOf D.toOuterTipDatum P c a) y) xiStar) *
            (Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c a) *
                (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTildeOf D.toOuterTipDatum P c a)) * (kappaComb * airySite a)))) -
              qsAmpOf D P c a) := by
  obtain ⟨a0, ha0, νu, hνu, hU⟩ := upsilonOf_wOn_real D.toOuterTipDatum
  obtain ⟨νr, hνr, hR⟩ := rdelAOf_wOn D.toOuterTipDatum
  obtain ⟨νθ, hνθ, hθ⟩ := thetaAOf_wOn D.toOuterTipDatum
  obtain ⟨νq, hνq, hq⟩ := qsub_regOf D
  have hk := kTip_pos
  refine ⟨a0, ha0, min (min νu νr) (min νθ (min νq (kTip / 16))),
    lt_min (lt_min hνu hνr) (lt_min hνθ (lt_min hνq (by positivity))), fun P hν => ?_⟩
  have h1 : P.ν0 ≤ νu := hν.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : P.ν0 ≤ νr := hν.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : P.ν0 ≤ νθ := hν.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h5 : P.ν0 ≤ νq := hν.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h6 : P.ν0 ≤ kTip / 10 := by
    have := hν.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))); linarith only [this, hk]
  obtain ⟨KU, c1u, hKU, hc1u, hUc⟩ := hU P h1
  obtain ⟨KR, c1r, hKR, hc1r, hRc⟩ := hR P h2
  obtain ⟨Kθ, c1θ, hKθ, hc1θ, hθc⟩ := hθ P h3
  obtain ⟨Kq, c1q, hKq, hc1q, hqc⟩ := hq P h5
  obtain ⟨c1m, hc1m, hqeq⟩ := qs_eq_qSubOf D P h6
  set KT : ℝ := KR + Kθ + 2 * KR * Kθ with hKT
  have hKT0 : 0 ≤ KT := by positivity
  refine ⟨2 * ((KU + KT + 2 * KU * KT) + (KU / 2 + 2 * KU * Kq + Kq)),
    max (max (max c1u c1r) (max c1θ c1q)) (max c1m 2), by positivity,
    le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _)), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcu, hcr⟩, hcθ, hcq⟩, hcm, hc2⟩ := hc
  have hc1 : 1 < c := by linarith
  obtain ⟨U, hUw, hUk⟩ := hUc c hcu
  have hRw := hRc c hcr
  have hθw := hθc c hcθ
  have hT := hRw.mul hθw
  obtain ⟨q1, q2, hqd⟩ := hqc c hcq
  have hfin := perturb_prod (T := fun a => Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c a) * thAmpOf D.toOuterTipDatum P c a)
    (qs := qsAmpOf D P c) (q1 := q1) (q2 := q2) hUw hT hKq (fun a ha haA => by
      have hRp := hRw.pos ha haA
      have hθp := hθw.pos ha haA
      exact ⟨(mul_pos hRp hθp).le, le_rfl⟩)
    (fun a ha haA => (hqd a ha haA).1) (fun a ha haA => (hqd a ha haA).2.1)
    (fun a ha haA => (hqd a ha haA).2.2.1) (fun a ha haA => (hqd a ha haA).2.2.2.1)
    (fun a ha haA => (hqd a ha haA).2.2.2.2)
  have hWreal : ∀ a : ℝ, 2 * a0 ≤ a → a ≤ (Nsplit P c : ℝ) →
      U a * (Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c a) * thAmpOf D.toOuterTipDatum P c a) + -(U a * qsAmpOf D P c a) =
        (1 - airySite 1 / airySite a) *
          Real.exp (|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK (chiTildeOf D.toOuterTipDatum P c a) y) xiStar) *
          (Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c a) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTildeOf D.toOuterTipDatum P c a)) * (kappaComb * airySite a)))) -
            qsAmpOf D P c a) := by
    intro a ha2 haN
    have hN0 : (0 : ℝ) ≤ (Nsplit P c : ℝ) := Nat.cast_nonneg _
    rw [hUk a ha2 (by linarith only [haN, hN0])]
    unfold thAmpOf eAmpOf ampAvOf
    ring
  refine ⟨_, hfin, fun k hk2 hkN => ?_, fun a ha2 haN => hWreal a ha2 haN⟩
  have hk2' : (2 : ℝ) ≤ k := by linarith only [ha0, hk2]
  have hN0 : (0 : ℝ) ≤ (Nsplit P c : ℝ) := Nat.cast_nonneg _
  have hk2n : 2 ≤ k := by exact_mod_cast hk2'
  have hkNn : k ≤ Nsplit P c := by exact_mod_cast hkN
  have hqe := hqeq c hcm k hk2n hkNn
  have habs := abs_airyZero_eq k (by omega)
  have hUk' : U k = Upsilon c (chiTildeOf D.toOuterTipDatum P c (k : ℝ)) k := by
    rw [hUk k hk2 (by linarith only [hkN, hN0])]
    have hs1 := airySite_nodes (k := 1) le_rfl
    simp only [Nat.cast_one] at hs1
    unfold Upsilon
    rw [airySite_nodes (by omega), hs1]
    have hκ := kappaComb_pos
    have hz : 0 < |airyZero k| := abs_pos.2 (airyZero_neg k).ne
    have e1 : (1 - |airyZero 1| / kappaComb / (|airyZero k| / kappaComb)) = 1 - |airyZero 1| / |airyZero k| := by
      field_simp
    rw [e1]
  show U k * (Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c (k : ℝ)) * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) *
        tauReg P c (aOfX (chiTildeOf D.toOuterTipDatum P c (k : ℝ))) * (kappaComb * airySite (k : ℝ))))))
      + -(U k * qsAmpOf D P c (k : ℝ)) = _
  rw [hUk', hqe, habs]
  ring

/-- Virasoro buffer-free mid-band height is `WOn (3 N)` (re-derived from `midCleanOf_wOn`). -/
theorem midClean_wOn : ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∃ W : ℝ → ℝ, WOn (3 * (Nsplit P c : ℝ)) W K ∧
      (∀ k : ℕ, 2 * a0 ≤ (k : ℝ) → (k : ℝ) ≤ (Nsplit P c : ℝ) →
        W k = Upsilon c (chiTilde P c (k : ℝ)) k *
          (Rdel (delta P c) (chiTilde P c (k : ℝ)) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTilde P c (k : ℝ))) * |airyZero k|))) -
            qSub P c (chiTilde P c (k : ℝ))) ) ∧
      ∀ a : ℝ, 2 * a0 ≤ a → a ≤ (Nsplit P c : ℝ) →
        W a = (1 - airySite 1 / airySite a) *
          Real.exp (|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK (chiTilde P c a) y) xiStar) *
          (Rdel (delta P c) (chiTilde P c a) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTilde P c a)) * (kappaComb * airySite a)))) -
            qsAmp P c a) := by
  obtain ⟨a0, ha0, νs, hνs, h⟩ := midCleanOf_wOn virasoroUpperDatum
  have hk := kTip_pos
  refine ⟨a0, ha0, min νs (kTip / 10), lt_min hνs (by positivity), fun P hν => ?_⟩
  obtain ⟨K, c1, hK, hc1, hc⟩ := h P (hν.trans (min_le_left _ _))
  obtain ⟨c1m, hc1m, hm⟩ := chiTildeOf_mono virasoroOuterTipDatum P (hν.trans (min_le_right _ _))
  refine ⟨K, max c1 c1m, hK, le_trans hc1 (le_max_left _ _), fun c hcc => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hcc
  have hcm : c1m ≤ c := (le_max_right _ _).trans hcc
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (hc1.trans hcc1)
  obtain ⟨W, hW, hWk, hWa⟩ := hc c hcc1
  have hfun := UpperE6.chiTildeOf_virasoro_fun P hc0
  have hqfun := qsAmpOf_virasoro_fun P hc0
  refine ⟨W, hW, fun k hk2 hkN => ?_, fun a ha2 haN => ?_⟩
  · have h1 := hWk k hk2 hkN
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith only [ha0, hk2]
    have hxi : xiStar < chiTilde P c (k : ℝ) := by
      have := (hm c hcm).2 (k : ℝ) hk1
      simpa only [hfun] using this
    rw [virasoroUpperDatum_toOuterTipDatum, hfun, qSubOf_virasoro P c hxi.le] at h1
    exact h1
  · have h1 := hWa a ha2 haN
    rw [virasoroUpperDatum_toOuterTipDatum, hfun, hqfun] at h1
    exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.midCleanOf_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midCleanOf_wOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.midClean_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midClean_wOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
