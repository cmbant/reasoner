module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Height
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5UpsReal

/-! # A5 step (2): the buffer-free mid-band height is a `WOn` function

`midClean_wOn`: `W(a) = U(a) (R_δ(χ̃_a) Θ(a) - q(a))` (`U = Υ`, `Θ = 1 - e^{-A}`, `q = q_sub` at real index) is `WOn (3N)`, with a
constant independent of any buffer, and at every integer `2 a_0 ≤ k ≤ N` it is `Υ_k (R(1 - e^{-2^{2/3} τ_reg |a_k|}) - q_sub)`, i.e.
the height of `coshm1_mid_eq` without its `C_I` buffers.  Class: proved (the proof of `midH_wOn` with `P_0 = T`). -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open OuterStrip UpperDesign UpperE1 FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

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
  obtain ⟨a0, ha0, νu, hνu, hU⟩ := upsilon_wOn_real
  obtain ⟨νr, hνr, hR⟩ := rdelA_wOn
  obtain ⟨νθ, hνθ, hθ⟩ := thetaA_wOn
  obtain ⟨νq, hνq, hq⟩ := qsub_reg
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
  obtain ⟨D, c1q, hD, hc1q, hqc⟩ := hq P h5
  obtain ⟨c1m, hc1m, hqeq⟩ := qs_eq_qSub P h6
  set KT : ℝ := KR + Kθ + 2 * KR * Kθ with hKT
  have hKT0 : 0 ≤ KT := by positivity
  refine ⟨2 * ((KU + KT + 2 * KU * KT) + (KU / 2 + 2 * KU * D + D)),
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
  have hfin := perturb_prod (T := fun a => Rdel (delta P c) (chiTilde P c a) * thAmp P c a) (qs := qsAmp P c)
    (q1 := q1) (q2 := q2) hUw hT hD (fun a ha haA => by
      have hRp := hRw.pos ha haA
      have hθp := hθw.pos ha haA
      exact ⟨(mul_pos hRp hθp).le, le_rfl⟩)
    (fun a ha haA => (hqd a ha haA).1) (fun a ha haA => (hqd a ha haA).2.1)
    (fun a ha haA => (hqd a ha haA).2.2.1) (fun a ha haA => (hqd a ha haA).2.2.2.1)
    (fun a ha haA => (hqd a ha haA).2.2.2.2)
  have hWreal : ∀ a : ℝ, 2 * a0 ≤ a → a ≤ (Nsplit P c : ℝ) →
      U a * (Rdel (delta P c) (chiTilde P c a) * thAmp P c a) + -(U a * qsAmp P c a) =
        (1 - airySite 1 / airySite a) *
          Real.exp (|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK (chiTilde P c a) y) xiStar) *
          (Rdel (delta P c) (chiTilde P c a) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTilde P c a)) * (kappaComb * airySite a)))) -
            qsAmp P c a) := by
    intro a ha2 haN
    have hN0 : (0 : ℝ) ≤ (Nsplit P c : ℝ) := Nat.cast_nonneg _
    rw [hUk a ha2 (by linarith only [haN, hN0])]
    unfold thAmp eAmp ampAv
    ring
  refine ⟨_, hfin, fun k hk2 hkN => ?_, fun a ha2 haN => hWreal a ha2 haN⟩
  have hk2' : (2 : ℝ) ≤ k := by linarith only [ha0, hk2]
  have hN0 : (0 : ℝ) ≤ (Nsplit P c : ℝ) := Nat.cast_nonneg _
  have hk2n : 2 ≤ k := by exact_mod_cast hk2'
  have hkNn : k ≤ Nsplit P c := by exact_mod_cast hkN
  have hqe := hqeq c hcm k hk2n hkNn
  have habs := abs_airyZero_eq k (by omega)
  have hUk' : U k = Upsilon c (chiTilde P c (k : ℝ)) k := by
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
  show U k * (Rdel (delta P c) (chiTilde P c (k : ℝ)) * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) *
        tauReg P c (aOfX (chiTilde P c (k : ℝ))) * (kappaComb * airySite (k : ℝ))))))
      + -(U k * qsAmp P c (k : ℝ)) = _
  rw [hUk', hqe, habs]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.midClean_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midClean_wOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
