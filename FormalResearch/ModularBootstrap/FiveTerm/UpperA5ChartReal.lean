module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Sites
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5QSig
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Real

/-! # A5 step (3) input: the chart at real index (`cts:upper-vac`, `ctu:upper-transfer`)

For real `1 ≤ a ≤ N_split`: `τ̂^{(D)}(χ̃^{(D)}_a) = λ s_Ai(a)` (so `κ σ̂^{(D)}(χ̃^{(D)}_a) = κ s_Ai(a)`),
and the signed `q_sub` function `qsAmpOf D` equals `qSubOf D (χ̃^{(D)}_a)` at every REAL index.
The Virasoro declarations are re-derived from the `Of` forms. Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign OuterStrip UpperE1 FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

/-- General-weight chart equation `τ̂^{(D)}(χ̃^{(D)}_a) = λ s_Ai(a)` at real index `1 ≤ a ≤ N_split`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem tauHatOf_chiTildeOf_real (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      ∀ a : ℝ, 1 ≤ a → a ≤ (Nsplit P c : ℝ) →
        tauHatOf D P c (chiTildeOf D P c a) = lam c * airySite a := by
  obtain ⟨B, Kw, hB, hKw, c1, hc1, hv⟩ := tilde_derivsOf D P hν
  refine ⟨c1, hc1, fun c hc a ha haN => ?_⟩
  obtain ⟨t1, t2, t3, -, -, h⟩ := hv c hc
  have hN : (0 : ℝ) ≤ (Nsplit P c : ℝ) := Nat.cast_nonneg _
  have h1 := (h a ha (by linarith only [haN, hN])).2.2.1
  rw [h1]
  exact UpperE7.SfunOf_eq_of_le D P c a haN (by linarith only [ha, haN])

/-- General-weight Langer chart equation `σ̂^{(D)}(χ̃^{(D)}_a) = s_Ai(a)` at real index `1 ≤ a ≤ N_split`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem sigmaHatOf_chiTildeOf_real (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      ∀ a : ℝ, 1 ≤ a → a ≤ (Nsplit P c : ℝ) →
        sigmaHatOf D P c (chiTildeOf D P c a) = airySite a := by
  obtain ⟨c1, hc1, h⟩ := tauHatOf_chiTildeOf_real D P hν
  refine ⟨c1, hc1, fun c hc a ha haN => ?_⟩
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  unfold sigmaHatOf; rw [h c hc a ha haN]; field_simp

/-- General-weight real-index identity `qsAmpOf D P c a = qSubOf D P c (χ̃^{(D)}_a)` on `1 ≤ a ≤ N_split`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem qsAmpOf_eq_qSubOf_real (D : UpperDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      ∀ a : ℝ, 1 ≤ a → a ≤ (Nsplit P c : ℝ) →
        qsAmpOf D P c a = qSubOf D P c (chiTildeOf D.toOuterTipDatum P c a) := by
  obtain ⟨c1, hc1, h⟩ := sigmaHatOf_chiTildeOf_real D.toOuterTipDatum P hν
  refine ⟨c1, hc1, fun c hc a ha haN => ?_⟩
  have hsig := h c hc a ha haN
  unfold qsAmpOf gAmpOf eAmpOf ampAvOf qSubOf phiFOf combAmpOf
  rw [hsig, mul_assoc (2 ^ (2 / 3 : ℝ)) kappaComb (airySite a)]
  simp only [div_eq_mul_inv, mul_inv_rev, neg_div]
  ring_nf

/-- Virasoro chart equation `τ̂(χ̃_a) = λ s_Ai(a)` at real index (re-derived from
`tauHatOf_chiTildeOf_real`). -/
theorem tauHat_chiTilde_real (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ (Nsplit P c : ℝ) → tauHat P c (chiTilde P c a) = lam c * airySite a := by
  obtain ⟨c1, hc1, h⟩ := tauHatOf_chiTildeOf_real virasoroOuterTipDatum P hν
  obtain ⟨c1m, hc1m, hm⟩ := chiTildeOf_mono virasoroOuterTipDatum P hν
  refine ⟨max c1 c1m, le_trans hc1 (le_max_left _ _), fun c hc a ha haN => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hcm : c1m ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (hc1.trans hc1')
  have hct : chiTildeOf virasoroOuterTipDatum P c a = chiTilde P c a :=
    UpperE6.chiTildeOf_virasoro_pos P hc0 a
  have hxi : xiStar < chiTilde P c a := hct ▸ (hm c hcm).2 a ha
  have h1 := h c hc1' a ha haN
  rwa [hct, tauHatOf_virasoro P c hxi.le] at h1

/-- Virasoro Langer chart equation `σ̂(χ̃_a) = s_Ai(a)` at real index (re-derived from
`sigmaHatOf_chiTildeOf_real`). -/
theorem sigmaHat_chiTilde_real (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ (Nsplit P c : ℝ) → sigmaHat P c (chiTilde P c a) = airySite a := by
  obtain ⟨c1, hc1, h⟩ := sigmaHatOf_chiTildeOf_real virasoroOuterTipDatum P hν
  obtain ⟨c1m, hc1m, hm⟩ := chiTildeOf_mono virasoroOuterTipDatum P hν
  refine ⟨max c1 c1m, le_trans hc1 (le_max_left _ _), fun c hc a ha haN => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hcm : c1m ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (hc1.trans hc1')
  have hct : chiTildeOf virasoroOuterTipDatum P c a = chiTilde P c a :=
    UpperE6.chiTildeOf_virasoro_pos P hc0 a
  have hxi : xiStar < chiTilde P c a := hct ▸ (hm c hcm).2 a ha
  have h1 := h c hc1' a ha haN
  rwa [hct, sigmaHatOf_virasoro P c hxi.le] at h1

/-- Virasoro real-index identity `qsAmp P c a = qSub P c (χ̃_a)` (re-derived from
`qsAmpOf_eq_qSubOf_real`). -/
theorem qsAmp_eq_qSub_real (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ (Nsplit P c : ℝ) → qsAmp P c a = qSub P c (chiTilde P c a) := by
  obtain ⟨c1, hc1, h⟩ := qsAmpOf_eq_qSubOf_real virasoroUpperDatum P hν
  obtain ⟨c1m, hc1m, hm⟩ := chiTildeOf_mono virasoroOuterTipDatum P hν
  refine ⟨max c1 c1m, le_trans hc1 (le_max_left _ _), fun c hc a ha haN => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hcm : c1m ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (hc1.trans hc1')
  have hct : chiTildeOf virasoroOuterTipDatum P c a = chiTilde P c a :=
    UpperE6.chiTildeOf_virasoro_pos P hc0 a
  have hxi : xiStar < chiTilde P c a := hct ▸ (hm c hcm).2 a ha
  have h1 := h c hc1' a ha haN
  rw [virasoroUpperDatum_toOuterTipDatum, hct, qSubOf_virasoro P c hxi.le] at h1
  rwa [show qsAmpOf virasoroUpperDatum P c a = qsAmp P c a from congrFun (qsAmpOf_virasoro_fun P hc0) a] at h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.tauHatOf_chiTildeOf_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHatOf_chiTildeOf_real

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.sigmaHatOf_chiTildeOf_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHatOf_chiTildeOf_real

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.qsAmpOf_eq_qSubOf_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qsAmpOf_eq_qSubOf_real

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.qsAmp_eq_qSub_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qsAmp_eq_qSub_real

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.sigmaHat_chiTilde_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_chiTilde_real

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
