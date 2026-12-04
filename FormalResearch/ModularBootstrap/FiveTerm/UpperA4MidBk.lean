module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOrd
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidQsub

/-!
# FIVE-U assembly A4, Mid cells (far): `coshm1 = Υ_n · Bk`

For `n_0 < k ≤ N_split`, `coshm1 P c k = Υ_k(χ̃_k) · Bk` with `Bk = r_n (1 + C_I ε_b) - q_n + C_I Z`, where
`r_n = R_δ(χ̃_k)(1 - e^{-2^{2/3} τ_k |a_k|})`, `q_n = q_sub(χ̃_k)`, `ε_b = epsB c k λ`
(`k^{-2} + c^{-1/3}k^{-2/3} + λ k^{-1/3} + c^{-1} log c`) and `Z = c^{-2/3} τ_k k^{-2/3} + c^{-4/3} k^{1/3} + c^{-5/3} k^{2/3} + c^{-2} k`
(`τ_k = τ_reg(a(χ̃_k))`): the unfolding of the definition (`ring`).  Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBk

open UpperDesign UpperA4MidOrd FormalResearch.Special

theorem coshm1_far_eq (P : UpperParams) (c : ℝ) (k : ℕ) (h1 : P.n0 < k) (h2 : k ≤ Nsplit P.toCutoffParams c) :
    coshm1 P c k = Upsilon c (chiTilde P.toCutoffParams c (k : ℝ)) k *
      (Rdel (delta P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c (aOfX (chiTilde P.toCutoffParams c (k : ℝ))) *
            |airyZero k|))) *
          (1 + P.CI * epsB c (k : ℝ) (lam c)) -
        qSub P.toCutoffParams c (chiTilde P.toCutoffParams c (k : ℝ)) +
        P.CI * ((c ^ (-(2 / 3) : ℝ) * tauReg P.toCutoffParams c (aOfX (chiTilde P.toCutoffParams c (k : ℝ))) *
            (k : ℝ) ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) +
            c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * (k : ℝ)))) := by
  unfold coshm1 epsB
  rw [if_neg (by omega), if_pos h2]
  ring

/-- **The far-cell identity over `D`**: `coshm1Of D = Υ_k · Bk` with the datum objects `χ̃_k^{(D)}`, `q_sub^{(D)}`. -/
theorem coshm1Of_far_eq (D : OuterStrip.UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) (h1 : P.n0 < k) (h2 : k ≤ Nsplit P.toCutoffParams c) :
    OuterStrip.coshm1Of D P c k = Upsilon c (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) k *
      (Rdel (delta P.toCutoffParams c) (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) *
          (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c (aOfX (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) *
            |airyZero k|))) *
          (1 + P.CI * epsB c (k : ℝ) (lam c)) -
        OuterStrip.qSubOf D P.toCutoffParams c (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) +
        P.CI * ((c ^ (-(2 / 3) : ℝ) * tauReg P.toCutoffParams c (aOfX (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) *
            (k : ℝ) ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) +
            c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * (k : ℝ)))) := by
  unfold OuterStrip.coshm1Of epsB
  rw [if_neg (by omega), if_pos h2]
  ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBk.coshm1_far_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coshm1_far_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBk.coshm1Of_far_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coshm1Of_far_eq

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBk
