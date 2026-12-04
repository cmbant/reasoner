module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCellComb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidChain
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAiry
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Wpt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CellLow

/-!
# FIVE-U assembly A4: the pointwise Mid cell floor at a point of a curve cell

`mid_pt_core`: the plumbing of `E8cellMid` at one point `v` of the Voronoi cell of `a_n` (`n_0 < n ≤ N`) that also lies in the
curve cell `[κ s(n - 1/2), κ s(n + 1/2)]` of `airySite`, `v ≠ |a_n|`, `|ς| ≤ 3/4`:
`(1 - E) (Ai(-v)² pref + ½ A_base coshm1_n) ≤ Re W_D^tip(-v; d)`, with `E` of the shape of `cellRelErr` (the `E8 (iii)` terms plus
`C |v - |a_n|| n^{-2/3}`).  The data hypotheses are those of `UpperE8.cell_low`.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCore

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.Special
  FormalResearch.ModularBootstrap.FiveTerm.UpperE8 FormalResearch.ModularBootstrap.FiveTerm.UpperA4Wpt
  FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidChain

/-- A point of the Voronoi cell of `a_n` other than `|a_n|` is not an Airy node. -/
lemma cell_ne {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hc : AiryCell n v) (hv : v ≠ |airyZero n|) :
    ∀ k : ℕ, 1 ≤ k → -v ≠ airyZero k := by
  intro k hk h
  obtain ⟨h1, h2⟩ := hc
  have hneg : ∀ m : ℕ, |airyZero m| = -airyZero m := fun m => abs_of_neg (airyZero_neg m)
  have hvk : v = |airyZero k| := by rw [hneg k]; linarith only [h]
  rcases lt_trichotomy k n with hlt | heq | hgt
  · have hk' : k ≤ n - 1 := by omega
    have hmono : |airyZero k| ≤ |airyZero (n - 1)| := by
      rcases hk'.eq_or_lt with h' | h'
      · rw [h']
      · have := airyZero_lt_of_lt hk h'
        rw [hneg, hneg]; linarith only [this]
    have hs : |airyZero (n - 1)| < |airyZero n| := by
      have := airyZero_lt_of_lt (n := n - 1) (m := n) (by omega) (by omega)
      rw [hneg, hneg]; linarith only [this]
    linarith only [hmono, hs, h1, hvk]
  · exact hv (heq ▸ hvk)
  · have hk' : n + 1 ≤ k := by omega
    have hmono : |airyZero (n + 1)| ≤ |airyZero k| := by
      rcases hk'.eq_or_lt with h' | h'
      · rw [h']
      · have := airyZero_lt_of_lt (n := n + 1) (m := k) (by omega) h'
        rw [hneg, hneg]; linarith only [this]
    have hs : |airyZero n| < |airyZero (n + 1)| := by
      have := airyZero_lt_of_lt (n := n) (m := n + 1) (by omega) (by omega)
      rw [hneg, hneg]; linarith only [this]
    linarith only [hmono, hs, h2, hvk]

/-- No integer offset: `ς = (a - v)/σ`, `v ≠ a`, `|ς| ≤ 3/4`. -/
lemma varsigma_not_int {a v σ : ℝ} (hσ : 0 < σ) (hne : v ≠ a) (hb : |(a - v) / σ| ≤ 3 / 4) :
    ∀ m : ℤ, (a - v) / σ ≠ m := by
  intro m hm
  have hm34 : |(m : ℝ)| ≤ 3 / 4 := hm ▸ hb
  have hm0 : m = 0 := by
    have h1 := abs_lt.1 (show |(m : ℝ)| < 1 by linarith only [hm34])
    have h2 : (-1 : ℤ) < m := by exact_mod_cast h1.1
    have h3 : m < 1 := by exact_mod_cast h1.2
    omega
  subst hm0
  have h0 : (a - v) / σ = 0 := by rw [hm]; simp
  have : a - v = 0 := by
    rcases div_eq_zero_iff.1 h0 with h | h
    · exact h
    · exact absurd h hσ.ne'
  exact hne (by linarith only [this])

/-- `sin(π ς) ≠ 0` for a non-integer `ς`. -/
lemma sin_ne_zero_of_not_int {ς : ℝ} (h : ∀ m : ℤ, ς ≠ m) : Real.sin (π * ς) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
  apply h m
  have : (m : ℝ) * π = π * ς := hm
  exact mul_right_cancel₀ Real.pi_pos.ne' (by linarith only [this] : ς * π = (m : ℝ) * π)

/-- Transfer of the comb inequality from `v'` to `v`. -/
lemma comb_shift {Eu Eu' E1 Pr Pr' Eov : ℝ} (hEu : 0 ≤ Eu) (hEu' : 0 < Eu')
    (hcb : Eu' * Real.exp (-E1) ≤ Pr') (hsh : Eu * Pr' ≤ Real.exp Eov * Eu' * Pr) :
    Eu * Real.exp (-(E1 + Eov)) ≤ Pr := by
  have h1 : Eu * (Eu' * Real.exp (-E1)) ≤ Eu * Pr' := mul_le_mul_of_nonneg_left hcb hEu
  have h2 : Eu' * (Eu * Real.exp (-E1)) ≤ Eu' * (Real.exp Eov * Pr) := by nlinarith only [h1, hsh]
  have h3 : Eu * Real.exp (-E1) ≤ Real.exp Eov * Pr := le_of_mul_le_mul_left h2 hEu'
  have e : Real.exp (-(E1 + Eov)) = Real.exp (-E1) * Real.exp (-Eov) := by rw [neg_add, Real.exp_add]
  have e2 : Real.exp Eov * Real.exp (-Eov) = 1 := by rw [← Real.exp_add]; simp
  calc Eu * Real.exp (-(E1 + Eov)) = (Eu * Real.exp (-E1)) * Real.exp (-Eov) := by rw [e]; ring
    _ ≤ (Real.exp Eov * Pr) * Real.exp (-Eov) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Pr := by linear_combination Pr * e2

/-- `2 sinh²(π η) = cosh(2π η) - 1`, in the form used by `mid_chain`. -/
lemma coshm1_eq_sinh_gen {r : ℝ} (h : 0 < r) : r = 2 * Real.sinh (π * etaOfCoshm1 r) ^ 2 := by
  have h1 : Real.cosh (2 * π * etaOfCoshm1 r) = 1 + r := cosh_two_pi_eta h
  have h2 : Real.cosh (2 * π * etaOfCoshm1 r) = 1 + 2 * Real.sinh (π * etaOfCoshm1 r) ^ 2 := by
    rw [show 2 * π * etaOfCoshm1 r = 2 * (π * etaOfCoshm1 r) by ring, Real.cosh_two_mul, Real.cosh_sq]; ring
  linarith only [h1, h2]

lemma coshm1_eq_sinh {P : UpperParams} {c : ℝ} {n : ℕ} (h : 0 < coshm1 P c n) :
    coshm1 P c n = 2 * Real.sinh (π * eta P c n) ^ 2 :=
  coshm1_eq_sinh_gen h


set_option maxHeartbeats 1600000 in
set_option maxHeartbeats 1600000 in
theorem mid_pt_core_genU {C0 C1 Cs CT Ca K a0 : ℝ} {na : ℕ} (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1)
    (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca) (hK : 0 ≤ K) :
    ∃ n1 A B B0 Ea : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ B0 ∧ 0 ≤ Ea ∧
      ∀ (P : UpperParams) (c Cθ : ℝ) (t t1 t2 t3 w w1 w2 : ℝ → ℝ) (n : ℕ) (d v v' Eov : ℝ) (ew : ℕ → ℝ) (η cm : ℝ) (u e : ℕ → ℝ) (dchi x1 : ℝ),
        Upper.Window.AiryProdTailHypothesis 1 u e →
        (∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c → u k = airyZero k) →
        (∀ k : ℕ, 2 * Nsplit P.toCutoffParams c < k → e k = 0) →
        0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c → 3 * a0 ≤ (P.n0 : ℝ) →
        ScaleHyp t t1 t2 t3 C0 →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → t k = -u k) →
        WeightHyp w w1 w2 C0 →
        (∀ k : ℕ, P.n0 < k → n - n / 3 ≤ k → k ≤ Nsplit P.toCutoffParams c →
          w (k : ℝ) = ew k ^ 2) →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < k → 2 * k ≤ 3 * Nsplit P.toCutoffParams c →
          |w (k : ℝ) - ew k ^ 2| ≤
            Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * t1 (k : ℝ) ^ 2) →
        ew n = t1 (n : ℝ) / dchi * (η * x1) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → ew k ^ 2 ≤ e k ^ 2) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - u k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        (∀ m : ℕ, 3 ≤ m → m + 1 ≤ 2 * Nsplit P.toCutoffParams c → 8 / 3 * C0 * Real.exp C0 ≤ (m : ℝ) ^ 2 →
          |t1 (m : ℝ) - kappaComb * airySite1 m| ≤
            (24 * Cs / kappaComb * lam c * (m : ℝ) ^ (-(1 / 3) : ℝ) + 2 * C0 * Real.exp C0 / (m : ℝ) ^ 2) *
              (kappaComb * airySite1 m)) →
        (∀ k : ℕ, ew k ^ 2 ≤ Cs * lam c) →
        5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
            (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * (Cs * lam c) ^ 2 ≤
          K * (c⁻¹ * Real.log c) →
        K * (c⁻¹ * Real.log c) ≤ 1 →
        (∀ m : ℕ, na ≤ m → |1 / airyAi' (airyZero m) ^ 2 - kappaComb * airySite1 m| ≤
          Ca * (m : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 m)) →
        n1 ≤ (n : ℝ) → n ≤ Nsplit P.toCutoffParams c → P.n0 < n →
        0 < cm → 0 ≤ η → cm = 2 * Real.sinh (π * η) ^ 2 → η < 1 / 4 →
        η ^ 2 ≤ C1 * lam c * (n : ℝ) ^ (2 / 3 : ℝ) →
        0 < x1 →
        |dchi / x1 - 1| ≤
          CT * (n : ℝ) ^ (-2 : ℝ) →
        A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) ≤ 1 / 2 →
        AiryCell n v → v ≠ |airyZero n| → 0 ≤ v - |airyZero 1| - d →
        0 ≤ Eov → v' ≠ |airyZero n| → airySite ((n : ℝ) - 1 / 2) ≤ v' / kappaComb →
        v' / kappaComb ≤ airySite ((n : ℝ) + 1 / 2) →
        |(|airyZero n| - v) / (kappaComb * airySite1 n)| ≤ 3 / 4 →
        (Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 *
          ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + ew k ^ 2 / (-v' - airyZero k) ^ 2) ≤
        Real.exp Eov *
          ((Real.sin (π * ((|airyZero n| - v') / (kappaComb * airySite1 n))) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v') / (kappaComb * airySite1 n))) ^ 2) *
          ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + ew k ^ 2 / (-v - airyZero k) ^ 2) →
        (1 - (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) + Eov)) *
          (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
            1 / 2 * AbaseWtip d v * cm) ≤
        (Upper.Window.airyWindowProd 1 (airyZero 1 - d) u e ((-v : ℝ) : ℂ)).re := by
  have hκ : 0 < kappaComb := kappaComb_pos
  have hpi := Real.pi_pos
  have hC00 : 0 ≤ C0 := by linarith only [hC0]
  obtain ⟨Cc, n1c, hCc, hcomb⟩ := comb_prod_cell (C0 := C0) (c0 := max 1 (3 * C1)) hC0 (le_max_left _ _)
  obtain ⟨Ea, na2, hEa, hamp⟩ := UpperA4MidAiry.airy_cell_amp
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = Ea + 2 * Ea * Ca + 32 * (2 * C0 * Real.exp C0 + CT) + 8 * Ca :=
    ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 768 * Cs / kappaComb + 3 * C1 * (Cc + 12) := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hB00 : 0 ≤ 128 * Cc * (1 + Real.exp C0) * Cs / kappaComb ^ 2 := by positivity
  refine ⟨max (max (max n1c (8 / 3 * C0 * Real.exp C0 + 4)) (max (3 * a0) na)) (max na2 (3 * C0 + 2)),
    max α (max β (8 * K)), 8 * Cc * Real.exp (2 * C0), 128 * Cc * (1 + Real.exp C0) * Cs / kappaComb ^ 2, Ea,
    le_trans hα0 (le_max_left _ _), by positivity, hB00, hEa, ?_⟩
  intro P c Cθ t t1 t2 t3 w w1 w2 n d v v' Eov ew η cm u e dchi x1 hH hu0 he0 hCθ hν hc h3a hS hnode hW hwex hwbr hxd hesm hdisp ht1 hAe hS5 hS1 hinv hn hnN hnn0
    hcosh hη0 hcmη hη4 hη2 hxj hq hΛ hcell hvne hpref hEov hv'ne hx1 hx2 hςb hshift
  have hc0 : 0 < c := by linarith only [hc]
  simp only [max_le_iff] at hn
  obtain ⟨⟨⟨hn1c, hn8⟩, hn3a, hnna⟩, hnna2, hn3C⟩ := hn
  have hn4 : (4 : ℝ) ≤ n := by
    have : 0 ≤ 8 / 3 * C0 * Real.exp C0 := by positivity
    linarith only [hn8, this]
  have hn0r : (0 : ℝ) < n := by linarith only [hn4]
  have hn4' : 4 ≤ n := by exact_mod_cast hn4
  have hnaN : na ≤ n := by exact_mod_cast hnna
  have hnN' : (n : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hnN
  have hN1 : 1 ≤ Nsplit P.toCutoffParams c := by omega
  have hlam := lam_pos' hc0
  have hε0 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.2 hc0.le) (Real.log_nonneg hc)
  have hNp : (0 : ℝ) < Nsplit P.toCutoffParams c := by linarith only [hnN', hn0r]
  have hNn1 : (0 : ℝ) < (Nsplit P.toCutoffParams c : ℝ) - n + 1 := by linarith only [hnN']
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = kappaComb * airySite1 n := ⟨_, rfl⟩
  have hs1 := airySite1_lower (t := (n : ℝ)) (by linarith only [hn4])
  have hs3 : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0r _
  have hσ : 0 < σ := by
    rw [hσdef]; exact mul_pos hκ (lt_of_lt_of_le (by positivity) hs1)
  have hp : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := rpow_neg_two_eq hn0r
  have hp0 : 0 < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hn0r _
  obtain ⟨Ax, hAx⟩ : ∃ x : ℝ, x = 24 * Cs / kappaComb * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
      2 * C0 * Real.exp C0 * (n : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Ay, hAy⟩ : ∃ x : ℝ, x = CT * (n : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Az, hAz⟩ : ∃ x : ℝ, x = Ca * (n : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ x : ℝ, x = 3 * C1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Jb, hJb⟩ : ∃ x : ℝ, x = 4 * Real.exp (2 * C0) * Cθ *
      (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨J0, hJ0d⟩ : ∃ x : ℝ, x = (1 + Real.exp C0) * Cs * lam c / σ ^ 2 := ⟨_, rfl⟩
  have hJ00 : 0 ≤ J0 := by rw [hJ0d]; positivity
  have hnn0r : (P.n0 : ℝ) < n := by exact_mod_cast hnn0
  have hnn0p : 0 < (n : ℝ) - P.n0 := by linarith only [hnn0r]
  have hAx0 : 0 ≤ Ax := by rw [hAx]; positivity
  have hAy0 : 0 ≤ Ay := by rw [hAy]; positivity
  have hAz0 : 0 ≤ Az := by rw [hAz]; positivity
  have hWb0 : 0 ≤ Wb := by rw [hWb]; positivity
  have hJb0 : 0 ≤ Jb := by rw [hJb]; positivity
  have hWn : Wb / n = 3 * C1 * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by
    have : Wb / n = 3 * C1 * lam c * ((n : ℝ) ^ (2 / 3 : ℝ) / n) := by rw [hWb]; ring
    rw [this, rpow_two_thirds_div hn0r]; ring
  have hs3sq : ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0r.le, ← Real.rpow_add hn0r]; norm_num
  have hinvσ : 1 / σ ^ 2 ≤ 64 * (n : ℝ) ^ (2 / 3 : ℝ) / kappaComb ^ 2 := by
    have h1 : kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8 ≤ σ := by
      rw [hσdef]; have := mul_le_mul_of_nonneg_left hs1 hκ.le; linarith only [this]
    have h2 : 0 < kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8 := by positivity
    have h3 : (kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ h2.le h1 2
    calc 1 / σ ^ 2 ≤ 1 / (kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) h3
      _ = 64 * (n : ℝ) ^ (2 / 3 : ℝ) / kappaComb ^ 2 := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          linear_combination (-(kappaComb ^ 2)) * hs3sq
  have hJ0le : 2 * J0 / ((n : ℝ) - P.n0) ≤
      (128 * (1 + Real.exp C0) * Cs / kappaComb ^ 2) * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := by
    have h1 : J0 ≤ (1 + Real.exp C0) * Cs * lam c * (64 * (n : ℝ) ^ (2 / 3 : ℝ) / kappaComb ^ 2) := by
      rw [hJ0d, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinvσ (by positivity)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hnn0p]
    calc 2 * J0 ≤ 2 * ((1 + Real.exp C0) * Cs * lam c * (64 * (n : ℝ) ^ (2 / 3 : ℝ) / kappaComb ^ 2)) := by
          linarith only [h1]
      _ = _ := by ring
  have hB0t : Cc * (2 * J0 / ((n : ℝ) - P.n0)) ≤ (128 * Cc * (1 + Real.exp C0) * Cs / kappaComb ^ 2) *
      (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := by
    have := mul_le_mul_of_nonneg_left hJ0le hCc
    calc _ ≤ _ := this
      _ = _ := by ring
  -- the error budget
  obtain ⟨δv, hδv⟩ : ∃ x : ℝ, x = abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ) := ⟨_, rfl⟩
  have hδv0 : 0 ≤ δv := by rw [hδv]; positivity
  obtain ⟨Tj, hTj⟩ : ∃ x : ℝ, x = Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
      ((Nsplit P.toCutoffParams c : ℝ) - n + 1) := ⟨_, rfl⟩
  have hTj0 : 0 ≤ Tj := by rw [hTj]; positivity
  have hBTj : 8 * Cc * Real.exp (2 * C0) * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
      ((Nsplit P.toCutoffParams c : ℝ) - n + 1) = 8 * Cc * Real.exp (2 * C0) * Tj := by
    rw [hTj]; ring
  obtain ⟨Ecb, hEcb⟩ : ∃ x : ℝ, x = Cc * (Wb / n + 2 * Jb / ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
        2 * J0 / ((n : ℝ) - P.n0)) + 12 * Wb / n := ⟨_, rfl⟩
  have hEcb' : Ecb = Cc * (Wb / n) + 8 * Cc * Real.exp (2 * C0) * Tj + Cc * (2 * J0 / ((n : ℝ) - P.n0)) +
      12 * (Wb / n) := by
    rw [hEcb, hJb, hTj]; ring
  obtain ⟨Ebud, hEbud⟩ : ∃ x : ℝ, x = Ea * ((n : ℝ) ^ (-2 : ℝ) + 2 * Az) + 32 * (Ax + Ay) + Ecb +
      8 * (K * (c⁻¹ * Real.log c)) := ⟨_, rfl⟩
  have hidn : Ebud + 8 * Az = α * (n : ℝ) ^ (-2 : ℝ) + β * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) +
      8 * K * (c⁻¹ * Real.log c) + 8 * Cc * Real.exp (2 * C0) * Tj +
      Cc * (2 * J0 / ((n : ℝ) - P.n0)) := by
    rw [hEbud, hEcb', hWn, hAx, hAy, hAz, hα, hβ]
    ring
  have hle : Ebud + 8 * Az ≤
      max α (max β (8 * K)) * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
        8 * Cc * Real.exp (2 * C0) * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
          ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
        (128 * Cc * (1 + Real.exp C0) * Cs / kappaComb ^ 2) *
          (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := by
    rw [hidn, hBTj]
    have h1 : α ≤ max α (max β (8 * K)) := le_max_left _ _
    have h2 : β ≤ max α (max β (8 * K)) := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : 8 * K ≤ max α (max β (8 * K)) := (le_max_right _ _).trans (le_max_right _ _)
    have q1 : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right h1 hp0.le, mul_le_mul_of_nonneg_right h2 q1,
      mul_le_mul_of_nonneg_right h3 hε0, hB0t]
  have hΛ1 : Ebud + 8 * Az ≤ 1 / 2 := hle.trans hΛ
  have hEa0 : 0 ≤ Ea * ((n : ℝ) ^ (-2 : ℝ) + 2 * Az) := by positivity
  have hEcb0 : 0 ≤ Ecb := by rw [hEcb]; positivity
  have hKε0 : 0 ≤ K * (c⁻¹ * Real.log c) := mul_nonneg hK hε0
  have hAz16 : Az ≤ 1 / 16 := by
    have : 0 ≤ 32 * (Ax + Ay) := by positivity
    rw [hEbud] at hΛ1; linarith only [hΛ1, hEa0, this, hEcb0, hKε0]
  have hAxy : Ax + Ay ≤ 1 / 64 := by
    rw [hEbud] at hΛ1; linarith only [hΛ1, hEa0, hAz0, hEcb0, hKε0]
  have hKε : 8 * (K * (c⁻¹ * Real.log c)) ≤ 1 / 2 := by
    have : 0 ≤ 32 * (Ax + Ay) := by positivity
    rw [hEbud] at hΛ1; linarith only [hΛ1, hEa0, hAz0, hEcb0, this]
  have hAx4 : Ax ≤ 1 / 4 := by linarith only [hAxy, hAy0]
  have hAy4 : Ay ≤ 1 / 4 := by linarith only [hAxy, hAx0]
  -- the displacement of the taper curve
  have hA8 : 8 / 3 * C0 * Real.exp C0 ≤ (n : ℝ) ^ 2 := by
    nlinarith only [hn8, hn4, show 0 ≤ 8 / 3 * C0 * Real.exp C0 by positivity]
  have hrel := ht1 n (by omega) (by omega) hA8
  have hp' : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := hp
  have hAxe : Ax = 24 * Cs / kappaComb * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
      2 * C0 * Real.exp C0 / (n : ℝ) ^ 2 := by rw [hAx, hp']; ring
  have ht : |t1 (n : ℝ) - σ| ≤ Ax * σ := by rw [hAxe, hσdef]; exact hrel
  have hAk : ∀ k : ℕ, ew k ^ 2 ≤ Cs * lam c := hAe
  have hT1 : ∀ k : ℕ, Nsplit P.toCutoffParams c < k → k ≤ n + n / 3 →
      t1 (k : ℝ) ^ 2 ≤ 4 * Real.exp (2 * C0) * σ ^ 2 := fun k hk1 hk2 => by
    have h3 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
    have hk2' : (k : ℝ) ≤ n + n / 3 := by
      have : ((3 * (n / 3) : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
      push_cast at this
      have h4 : (k : ℝ) ≤ n + ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hk2
      linarith only [this, h4]
    have hk1' : (n : ℝ) ≤ k := by exact_mod_cast (by omega : n ≤ k)
    refine t1_sq_le hS (by linarith only [hn4]) ?_ hσ (by linarith only [hAx4]) ht
    rw [abs_le]; constructor <;> linarith only [hk1', hk2', hn0r]
  have hJ : ∀ k : ℕ, Nsplit P.toCutoffParams c < k → k ≤ n + n / 3 →
      |ew k ^ 2 - w (k : ℝ)| ≤ Jb * (kappaComb * airySite1 n) ^ 2 := fun k hk1 hk2 => by
    rw [← hσdef, abs_sub_comm]
    have h1 := hwbr k hk1 (by omega)
    have h2 := hT1 k hk1 hk2
    rw [Real.rpow_neg_one] at h1
    calc |w (k : ℝ) - ew k ^ 2| ≤ _ := h1
      _ ≤ Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * (4 * Real.exp (2 * C0) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Jb * σ ^ 2 := by rw [hJb]; ring
  -- the width of the cell
  have hq1 : |dchi / x1 - 1| ≤ Ay * 1 := by
    rw [hAy, mul_one]; exact hq
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = dchi / x1 :=
    ⟨_, rfl⟩
  rw [← hqd] at hq1
  have hq34 : 3 / 4 ≤ q := by have := (abs_le.mp hq1).1; linarith only [this, hAy4]
  have hqp : 0 < q := by linarith only [hq34]
  have hηp : 0 < η := by
    rcases hη0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hcmη; simp at hcmη; linarith only [hcmη, hcosh]
  have hη1 : η ≤ 1 := by linarith only [hη4]
  have hε : ew n = η * (t1 (n : ℝ) / q) := by
    rw [hxd]
    have : dchi = q * x1 := by
      rw [hqd]; field_simp
    rw [this]; field_simp
  have hQ : ew n ^ 2 = η ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2) := by rw [hε]; ring
  have hz : |1 / airyAi' (airyZero n) ^ 2 - σ| ≤ Az * σ := by
    have := hinv n hnaN
    rw [hAz, hσdef]; exact this
  have hvp : 0 < 1 / airyAi' (airyZero n) ^ 2 := by
    have := (abs_le.mp hz).1
    nlinarith only [this, hAz16, hσ]
  have hrho := rho_alg (t := t1 (n : ℝ)) (v := 1 / airyAi' (airyZero n) ^ 2) (σ := σ) (q := q)
    (x := Ax) (y := Ay) (z := Az) hσ ht hq1 hz (by linarith only [hAx4]) (by linarith only [hAy4])
    (by linarith only [hAz16])
  have hxy : 4 * (Ax + Ay) ≤ 1 := by linarith only [hAxy]
  have hu := hrho.2 hxy
  have hwn : w (n : ℝ) = ew n ^ 2 :=
    hwex n hnn0 (by omega) hnN
  have hex : ∀ k : ℕ, P.n0 < k → n - n / 3 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      w (k : ℝ) = ew k ^ 2 :=
    fun k hk0 hk1 hk2 => hwex k hk0 hk1 hk2
  have hex0 : ∀ k : ℕ, k ≤ P.n0 → n - n / 3 ≤ k →
      |ew k ^ 2 - w (k : ℝ)| ≤ J0 * (kappaComb * airySite1 n) ^ 2 := fun k hk0 hk1 => by
    rw [← hσdef, hJ0d, div_mul_cancel₀ _ (by positivity)]
    have h3 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
    have hk1' : (n : ℝ) - n / 3 ≤ k := by
      have : ((3 * (n / 3) : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
      push_cast at this
      have h4 : ((n - n / 3 : ℕ) : ℝ) = (n : ℝ) - ((n / 3 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      have h5 : ((n - n / 3 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk1
      linarith only [this, h4, h5]
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
    have hr := ratio_bounds hW.c0 hW.d0 hW.pos hW.b1 (n := (n : ℝ)) (ξ := (k : ℝ))
      (by linarith only [hn4]) (by rw [abs_le]; constructor <;> linarith only [hk1', hkn, hn0r])
    have hwk0 := hW.pos (k : ℝ) (by linarith only [hk1', hn4])
    have e1 := hAk k
    have hwle : w (k : ℝ) ≤ Real.exp C0 * (Cs * lam c) :=
      hr.2.trans (mul_le_mul_of_nonneg_left (by rw [hwn]; exact hAk n) (Real.exp_pos _).le)
    rw [abs_le]; constructor <;> nlinarith only [e1, hwle, hwk0, sq_nonneg (ew k), Real.exp_pos C0, hCs, hlam]
  have hu3 : t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2 ≤ 3 := by
    have := (abs_le.mp hu).2; linarith only [this, hxy]
  have hW3 : w (n : ℝ) / (kappaComb * airySite1 n) ^ 2 ≤ Wb := by
    rw [← hσdef, hwn, hQ, hWb]
    have e : η ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2) / σ ^ 2 =
        η ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2) := by ring
    rw [e]
    have h1 : η ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2) ≤ η ^ 2 * 3 :=
      mul_le_mul_of_nonneg_left hu3 (sq_nonneg _)
    nlinarith only [h1, hη2]
  have hWc : Wb ≤ max 1 (3 * C1) := by
    have h1 := lam_Npow_le P.toCutoffParams hν hc0 hnN'
    rw [hWb]
    have : 3 * C1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ 3 * C1 := by nlinarith only [h1, hC1]
    exact this.trans (le_max_right _ _)
  -- the comb against the Euler product
  have hςb' : |(|airyZero n| - v') / (kappaComb * airySite1 n)| ≤ 3 / 4 := by
    have hs := scaleHyp_mono airySite_scaleHyp hC0
    have h := hs.varsigma_le (n := (n : ℝ)) (x := v' / kappaComb) hn3C hx1 hx2
    have hsn : airySite n = |airyZero n| / kappaComb := airySite_nodes (by omega)
    have hne1 : airySite1 n ≠ 0 := (hs.pos n (by linarith only [hn4])).ne'
    have e : (airySite n - v' / kappaComb) / airySite1 n = (|airyZero n| - v') / (kappaComb * airySite1 n) := by
      rw [hsn]; field_simp
    rwa [e] at h
  have hςn : ∀ m : ℤ, (|airyZero n| - v) / (kappaComb * airySite1 n) ≠ m :=
    varsigma_not_int (hσdef ▸ hσ) hvne hςb
  have hςn' : ∀ m : ℤ, (|airyZero n| - v') / (kappaComb * airySite1 n) ≠ m :=
    varsigma_not_int (hσdef ▸ hσ) hv'ne hςb'
  have hcb := hcomb w w1 w2 (ew) hW n (Nsplit P.toCutoffParams c) P.n0 Wb Jb J0 v' hn1c hnN hnn0 hJb0 hJ00 hW3
    hWc hx1 hx2 hex hex0 hJ hwn.symm hςn' hςb'
  -- the factorisation of `Re W`
  have hne := cell_ne (by omega) hcell hvne
  have hL : ∀ k : ℕ, 2 * Nsplit P.toCutoffParams c < k → e k = 0 := he0
  obtain ⟨hsum, hle'⟩ := pt_defect_le (u := u) (D := Cs * lam c) (by positivity) hN1
    (by omega) hnN hu0 (fun k hk => hdisp k (by omega)) hcell
  have hS4 : ∑' k, defectPt u (-v) k ≤ 4 * (K * (c⁻¹ * Real.log c)) :=
    hle'.trans (by linarith only [hS5])
  obtain ⟨R, hRe, hR, hT0⟩ := wtip_pt_factor_gen u e hH d hne (L := 2 * Nsplit P.toCutoffParams c) hL hsum hS4
  have hρ : |R| ≤ 8 * (K * (c⁻¹ * Real.log c)) := by
    have hS0 : 0 ≤ 4 * (K * (c⁻¹ * Real.log c)) := by positivity
    have := Real.abs_exp_sub_one_le (x := 4 * (K * (c⁻¹ * Real.log c))) (by rw [abs_of_nonneg hS0]; linarith only [hKε])
    rw [abs_of_nonneg hS0] at this
    have h2 : Real.exp (4 * (K * (c⁻¹ * Real.log c))) - 1 ≤ 2 * (4 * (K * (c⁻¹ * Real.log c))) :=
      (le_abs_self _).trans this
    exact hR.trans (by linarith only [h2])
  -- the Airy amplitude
  have hA' : 0 < airyAi' (airyZero n) ^ 2 := by
    have : 0 < 1 / airyAi' (airyZero n) ^ 2 := hvp
    rcases (sq_nonneg (airyAi' (airyZero n))).lt_or_eq with h | h
    · exact h
    · rw [← h] at this; simp at this
  have hθ : |σ * airyAi' (airyZero n) ^ 2 - 1| ≤ 2 * Az := by
    set A' := airyAi' (airyZero n) ^ 2 with hA'def
    have hv0 : (1 - Az) * σ ≤ 1 / A' := by
      have := (abs_le.mp hz).1; linarith only [this]
    have hAle : A' ≤ 2 / σ := by
      have h1 : σ / 2 ≤ 1 / A' := by nlinarith only [hv0, hAz16, hσ]
      rw [le_div_iff₀ hσ]
      have h2 : (σ / 2) * A' ≤ 1 / A' * A' := mul_le_mul_of_nonneg_right h1 hA'.le
      rw [one_div_mul_cancel hA'.ne'] at h2
      linarith only [h2]
    have e : σ * A' - 1 = (σ - 1 / A') * A' := by field_simp
    rw [e, abs_mul, abs_of_pos hA']
    have h3 : |σ - 1 / A'| ≤ Az * σ := by rw [abs_sub_comm]; exact hz
    calc |σ - 1 / A'| * A' ≤ (Az * σ) * (2 / σ) := mul_le_mul h3 hAle hA'.le (by positivity)
      _ = 2 * Az := by field_simp
  have hamp' := hamp n (by linarith only [hnna2]) v σ (2 * Az) hcell hσ hθ (by linarith only [hAz16])
  rw [mul_div_assoc] at hamp'
  -- the chain
  have hvpos : 0 < v := by
    obtain ⟨h1, -⟩ := hcell
    have : 0 < |airyZero (n - 1)| := abs_pos.2 (airyZero_neg (n - 1)).ne
    have : 0 < |airyZero n| := abs_pos.2 (airyZero_neg n).ne
    linarith only [h1, ‹0 < |airyZero (n - 1)|›, this]
  have hpref0 : 0 ≤ (v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2 := by positivity
  have hcm := hcmη
  have hδ1 : 8 * (Ax + Ay) ≤ 1 := by linarith only [hAxy]
  have hWη : (1 - 8 * (Ax + Ay)) * η ^ 2 ≤ w n / (kappaComb * airySite1 n) ^ 2 := by
    rw [← hσdef, hwn, hQ]
    have e : η ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2) / σ ^ 2 =
        η ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2) := by ring
    rw [e]
    have := (abs_le.mp hu).1
    nlinarith only [this, sq_nonneg (η)]
  have hsin := sin_ne_zero_of_not_int hςn
  have hsin' := sin_ne_zero_of_not_int hςn'
  have hEulv0 : 0 ≤ (Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 := by positivity
  have hEul'p : 0 < (Real.sin (π * ((|airyZero n| - v') / (kappaComb * airySite1 n))) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v') / (kappaComb * airySite1 n))) ^ 2 := by
    have : 0 < Real.sin (π * ((|airyZero n| - v') / (kappaComb * airySite1 n))) ^ 2 := by positivity
    positivity
  have hcb2 := comb_shift hEulv0 hEul'p hcb hshift
  have hEc0 : 0 ≤ Ecb := hEcb0
  have hR1 : 0 ≤ 1 + R := by have := (abs_le.mp hρ).1; linarith only [this, hKε]
  have hPrn : 0 ≤ ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + ew k ^ 2 / (-v - airyZero k) ^ 2) :=
    Finset.prod_nonneg fun k _ => by positivity
  have hfin : airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) *
      ((∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + ew k ^ 2 / (-v - airyZero k) ^ 2)) * (1 + R)) ≤
      (Upper.Window.airyWindowProd 1 (airyZero 1 - d) u e ((-v : ℝ) : ℂ)).re := by
    rw [hRe]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hpref0)
    refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun k _ => by positivity) fun k hk => ?_) hR1
    have hk' := Finset.mem_Icc.mp hk
    have := hesm k hk'.1 hk'.2
    gcongr
  have hchain := mid_chain (Rw := airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) *
      ((∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + ew k ^ 2 / (-v - airyZero k) ^ 2)) * (1 + R))) (A2 := airyAi (-v) ^ 2)
    (pref := (v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) (v := v)
    (ς := (|airyZero n| - v) / (kappaComb * airySite1 n)) (W := w n / (kappaComb * airySite1 n) ^ 2)
    (η := η) (δ := 8 * (Ax + Ay)) (Pr := ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
      (1 + ew k ^ 2 / (-v - airyZero k) ^ 2)) (R := R)
    (ea := Ea * ((n : ℝ) ^ (-2 : ℝ) + abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ) + 2 * Az))
    (Ec := Ecb + Eov) (ρ := 8 * (K * (c⁻¹ * Real.log c))) (cm := cm) hvpos hpref0 (sq_nonneg _) hsin
    (div_nonneg (hW.pos n (by linarith only [hn4])).le (sq_nonneg _)) hηp (by linarith only [hη4])
    (by linarith only [hAx0, hAy0]) hδ1 hWη (mul_nonneg hEa (by positivity)) (by linarith only [hEc0, hEov])
    (by linarith only [hKε0]) hρ (mul_nonneg hPrn hR1) rfl
    (by rw [hEcb]; exact hcb2) (by rw [← hσdef]; exact hamp') hcm
  have hB0 : 0 ≤ airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
      1 / 2 * AbaseWtip d v * cm := by
    have : 0 ≤ AbaseWtip d v := by
      unfold AbaseWtip; positivity
    have := hcosh.le
    positivity
  have hAb : AbaseWtip d v = v ^ (-(1 / 2) : ℝ) / π * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) := rfl
  rw [hAb] at hB0 ⊢
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hB0) (hchain.trans hfin)
  have hfinal : Ea * ((n : ℝ) ^ (-2 : ℝ) + abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ) + 2 * Az) +
      4 * (8 * (Ax + Ay)) + Ecb + 8 * (K * (c⁻¹ * Real.log c)) ≤
      max α (max β (8 * K)) * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
        Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
        8 * Cc * Real.exp (2 * C0) * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
          ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
        (128 * Cc * (1 + Real.exp C0) * Cs / kappaComb ^ 2) *
          (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := by
    rw [hEbud] at hle
    nlinarith only [hle, hAz0]
  linarith only [hfinal]




set_option maxHeartbeats 1600000 in
set_option maxHeartbeats 1600000 in
theorem mid_pt_core_gen {C0 C1 Cs CT Ca K a0 : ℝ} {na : ℕ} (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1)
    (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca) (hK : 0 ≤ K) :
    ∃ n1 A B B0 Ea : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ B0 ∧ 0 ≤ Ea ∧
      ∀ (P : UpperParams) (c Cθ : ℝ) (t t1 t2 t3 w w1 w2 : ℝ → ℝ) (n : ℕ) (d v v' Eov : ℝ) (ew : ℕ → ℝ) (η cm : ℝ),
        0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c → 3 * a0 ≤ (P.n0 : ℝ) →
        ScaleHyp t t1 t2 t3 C0 →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → t k = -uSite P.toCutoffParams c k) →
        WeightHyp w w1 w2 C0 →
        (∀ k : ℕ, P.n0 < k → n - n / 3 ≤ k → k ≤ Nsplit P.toCutoffParams c →
          w (k : ℝ) = ew k ^ 2) →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < k → 2 * k ≤ 3 * Nsplit P.toCutoffParams c →
          |w (k : ℝ) - ew k ^ 2| ≤
            Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * t1 (k : ℝ) ^ 2) →
        ew n = t1 (n : ℝ) / deriv (chiTilde P.toCutoffParams c) (n : ℝ) * (η * xj1 P.toCutoffParams c (n : ℝ)) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → ew k ^ 2 ≤ epsU P c k ^ 2) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        (∀ k : ℕ, ew k ^ 2 ≤ Cs * lam c) →
        5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
            (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * (Cs * lam c) ^ 2 ≤
          K * (c⁻¹ * Real.log c) →
        K * (c⁻¹ * Real.log c) ≤ 1 →
        (∀ m : ℕ, na ≤ m → |1 / airyAi' (airyZero m) ^ 2 - kappaComb * airySite1 m| ≤
          Ca * (m : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 m)) →
        n1 ≤ (n : ℝ) → n ≤ Nsplit P.toCutoffParams c → P.n0 < n →
        0 < cm → 0 ≤ η → cm = 2 * Real.sinh (π * η) ^ 2 → η < 1 / 4 →
        η ^ 2 ≤ C1 * lam c * (n : ℝ) ^ (2 / 3 : ℝ) →
        0 < xj1 P.toCutoffParams c n →
        |deriv (chiTilde P.toCutoffParams c) n / xj1 P.toCutoffParams c n - 1| ≤
          CT * (n : ℝ) ^ (-2 : ℝ) →
        A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) ≤ 1 / 2 →
        AiryCell n v → v ≠ |airyZero n| → 0 ≤ v - |airyZero 1| - d →
        0 ≤ Eov → v' ≠ |airyZero n| → airySite ((n : ℝ) - 1 / 2) ≤ v' / kappaComb →
        v' / kappaComb ≤ airySite ((n : ℝ) + 1 / 2) →
        |(|airyZero n| - v) / (kappaComb * airySite1 n)| ≤ 3 / 4 →
        (Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 *
          ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + ew k ^ 2 / (-v' - airyZero k) ^ 2) ≤
        Real.exp Eov *
          ((Real.sin (π * ((|airyZero n| - v') / (kappaComb * airySite1 n))) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v') / (kappaComb * airySite1 n))) ^ 2) *
          ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + ew k ^ 2 / (-v - airyZero k) ^ 2) →
        (1 - (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) + Eov)) *
          (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
            1 / 2 * AbaseWtip d v * cm) ≤
        (Wtip P c d ((-v : ℝ) : ℂ)).re := by
  obtain ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, h⟩ := mid_pt_core_genU (C0 := C0) (C1 := C1) (Cs := Cs) (CT := CT)
    (Ca := Ca) (K := K) (a0 := a0) (na := na) hC0 ha0 hC1 hCs hCT hCa hK
  refine ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, ?_⟩
  intro P c Cθ t t1 t2 t3 w w1 w2 n d v v' Eov ew η cm hCθ hν hc h3a hS hnode hW hwex hwbr hxd hesm hdisp
  exact h P c Cθ t t1 t2 t3 w w1 w2 n d v v' Eov ew η cm (uSite P.toCutoffParams c) (epsU P c)
    (deriv (chiTilde P.toCutoffParams c) (n : ℝ)) (xj1 P.toCutoffParams c (n : ℝ)) (UpperE8.wtip_tail_hyp P c)
    (fun k _ hk => by unfold uSite; exact ite_eq_left_iff.2 (fun h => absurd hk h))
    (fun k hk => by unfold epsU; rw [ite_eq_right_iff.2]; intro h; omega) hCθ hν hc h3a hS hnode hW hwex hwbr hxd hesm hdisp
    (fun m h3 h4 hA => UpperE8.t1_rel_airy hC0 hS P.toCutoffParams c hnode (Cd := Cs) (Λ := lam c) hdisp
      (n := m) h3 h4 hA)

set_option maxHeartbeats 1600000 in
theorem mid_pt_core {C0 C1 Cs CT Ca K a0 : ℝ} {na : ℕ} (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1)
    (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca) (hK : 0 ≤ K) :
    ∃ n1 A B B0 Ea : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ B0 ∧ 0 ≤ Ea ∧
      ∀ (P : UpperParams) (c Cθ : ℝ) (t t1 t2 t3 w w1 w2 : ℝ → ℝ) (n : ℕ) (d v v' Eov : ℝ),
        0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c → 3 * a0 ≤ (P.n0 : ℝ) →
        ScaleHyp t t1 t2 t3 C0 →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → t k = -uSite P.toCutoffParams c k) →
        WeightHyp w w1 w2 C0 →
        (∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → k ≤ Nsplit P.toCutoffParams c →
          w (k : ℝ) = epsU P c k ^ 2) →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < k → 2 * k ≤ 3 * Nsplit P.toCutoffParams c →
          |w (k : ℝ) - epsU P c k ^ 2| ≤
            Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * t1 (k : ℝ) ^ 2) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
          epsU P c k = t1 (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ) *
            (eta P c k * xj1 P.toCutoffParams c (k : ℝ))) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        (∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) →
        5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
            (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * (Cs * lam c) ^ 2 ≤
          K * (c⁻¹ * Real.log c) →
        K * (c⁻¹ * Real.log c) ≤ 1 →
        (∀ m : ℕ, na ≤ m → |1 / airyAi' (airyZero m) ^ 2 - kappaComb * airySite1 m| ≤
          Ca * (m : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 m)) →
        n1 ≤ (n : ℝ) → n ≤ Nsplit P.toCutoffParams c → P.n0 < n →
        0 < coshm1 P c n → eta P c n < 1 / 4 →
        eta P c n ^ 2 ≤ C1 * lam c * (n : ℝ) ^ (2 / 3 : ℝ) →
        0 < xj1 P.toCutoffParams c n →
        |deriv (chiTilde P.toCutoffParams c) n / xj1 P.toCutoffParams c n - 1| ≤
          CT * (n : ℝ) ^ (-2 : ℝ) →
        A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) ≤ 1 / 2 →
        AiryCell n v → v ≠ |airyZero n| → 0 ≤ v - |airyZero 1| - d →
        0 ≤ Eov → v' ≠ |airyZero n| → airySite ((n : ℝ) - 1 / 2) ≤ v' / kappaComb →
        v' / kappaComb ≤ airySite ((n : ℝ) + 1 / 2) →
        |(|airyZero n| - v) / (kappaComb * airySite1 n)| ≤ 3 / 4 →
        (Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 *
          ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + epsU P c k ^ 2 / (-v' - airyZero k) ^ 2) ≤
        Real.exp Eov *
          ((Real.sin (π * ((|airyZero n| - v') / (kappaComb * airySite1 n))) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v') / (kappaComb * airySite1 n))) ^ 2) *
          ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + epsU P c k ^ 2 / (-v - airyZero k) ^ 2) →
        (1 - (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) + Eov)) *
          (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
            1 / 2 * AbaseWtip d v * coshm1 P c n) ≤
        (Wtip P c d ((-v : ℝ) : ℂ)).re := by
  obtain ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, h⟩ := mid_pt_core_gen (C0 := C0) (C1 := C1) (Cs := Cs) (CT := CT)
    (Ca := Ca) (K := K) (a0 := a0) (na := na) hC0 ha0 hC1 hCs hCT hCa hK
  refine ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, ?_⟩
  intro P c Cθ t t1 t2 t3 w w1 w2 n d v v' Eov hCθ hν hc h3a hS hnode hW hwex hwbr hxd hdisp hAe hS5 hS1 hinv hn hnN
    hnn0 hcosh hη4 hη2 hxj hq hΛ hcell hvne hpref hEov hv'ne hx1 hx2 hςb hshift
  have hn2 : 2 ≤ n := by have := P.two_le_n0; omega
  have hη0 : 0 ≤ eta P c n := by
    unfold eta etaOfCoshm1
    exact div_nonneg (Real.arcosh_nonneg (by linarith only [le_max_right (coshm1 P c n) 0])) (by positivity)
  refine h P c Cθ t t1 t2 t3 w w1 w2 n d v v' Eov (epsU P c) (eta P c n) (coshm1 P c n) hCθ hν hc h3a hS hnode hW
    (fun k hk0 hk1 hk2 => hwex k hk0 (by have h3 : (P.n0 : ℝ) < k := (by exact_mod_cast hk0); linarith only [h3, h3a, ha0]) hk2) hwbr (hxd n hn2 (by omega)) (fun k _ _ => le_rfl) hdisp (fun k => ?_) hS5 hS1 hinv hn hnN hnn0 hcosh hη0
    (coshm1_eq_sinh hcosh) hη4 hη2 hxj hq hΛ hcell hvne hpref hEov hv'ne hx1 hx2 hςb hshift
  by_cases hk : 2 ≤ k
  · exact hAe k hk
  · have : epsU P c k = 0 := by
      have h : ¬(2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c) := fun h => hk h.1
      simp only [epsU, h, ite_false]
    rw [this, zero_pow two_ne_zero]; exact mul_nonneg hCs (lam_pos' (by linarith only [hc])).le

set_option maxHeartbeats 1600000 in
set_option maxHeartbeats 1600000 in
theorem mid_pt_coreOf (D : OuterStrip.UpperDatum) {C0 C1 Cs CT Ca K a0 : ℝ} {na : ℕ} (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1)
    (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca) (hK : 0 ≤ K) :
    ∃ n1 A B B0 Ea : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ B0 ∧ 0 ≤ Ea ∧
      ∀ (P : UpperParams) (c Cθ : ℝ) (t t1 t2 t3 w w1 w2 : ℝ → ℝ) (n : ℕ) (d v v' Eov : ℝ),
        0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c → 3 * a0 ≤ (P.n0 : ℝ) →
        ScaleHyp t t1 t2 t3 C0 →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → t k = -UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k) →
        WeightHyp w w1 w2 C0 →
        (∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → k ≤ Nsplit P.toCutoffParams c →
          w (k : ℝ) = UpperE8.epsUOf D P c k ^ 2) →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < k → 2 * k ≤ 3 * Nsplit P.toCutoffParams c →
          |w (k : ℝ) - UpperE8.epsUOf D P c k ^ 2| ≤
            Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * t1 (k : ℝ) ^ 2) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
          UpperE8.epsUOf D P c k = t1 (k : ℝ) / deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ) *
            (OuterStrip.etaOf D P c k * UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ))) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        (∀ k : ℕ, 2 ≤ k → UpperE8.epsUOf D P c k ^ 2 ≤ Cs * lam c) →
        5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
            (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * (Cs * lam c) ^ 2 ≤
          K * (c⁻¹ * Real.log c) →
        K * (c⁻¹ * Real.log c) ≤ 1 →
        (∀ m : ℕ, na ≤ m → |1 / airyAi' (airyZero m) ^ 2 - kappaComb * airySite1 m| ≤
          Ca * (m : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 m)) →
        n1 ≤ (n : ℝ) → n ≤ Nsplit P.toCutoffParams c → P.n0 < n →
        0 < OuterStrip.coshm1Of D P c n → OuterStrip.etaOf D P c n < 1 / 4 →
        OuterStrip.etaOf D P c n ^ 2 ≤ C1 * lam c * (n : ℝ) ^ (2 / 3 : ℝ) →
        0 < UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c n →
        |deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n / UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c n - 1| ≤
          CT * (n : ℝ) ^ (-2 : ℝ) →
        A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) ≤ 1 / 2 →
        AiryCell n v → v ≠ |airyZero n| → 0 ≤ v - |airyZero 1| - d →
        0 ≤ Eov → v' ≠ |airyZero n| → airySite ((n : ℝ) - 1 / 2) ≤ v' / kappaComb →
        v' / kappaComb ≤ airySite ((n : ℝ) + 1 / 2) →
        |(|airyZero n| - v) / (kappaComb * airySite1 n)| ≤ 3 / 4 →
        (Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 *
          ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + UpperE8.epsUOf D P c k ^ 2 / (-v' - airyZero k) ^ 2) ≤
        Real.exp Eov *
          ((Real.sin (π * ((|airyZero n| - v') / (kappaComb * airySite1 n))) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v') / (kappaComb * airySite1 n))) ^ 2) *
          ∏ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), (1 + UpperE8.epsUOf D P c k ^ 2 / (-v - airyZero k) ^ 2) →
        (1 - (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) + Eov)) *
          (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
            1 / 2 * AbaseWtip d v * OuterStrip.coshm1Of D P c n) ≤
        (UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)).re := by
  obtain ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, h⟩ := mid_pt_core_genU (C0 := C0) (C1 := C1) (Cs := Cs) (CT := CT)
    (Ca := Ca) (K := K) (a0 := a0) (na := na) hC0 ha0 hC1 hCs hCT hCa hK
  refine ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, ?_⟩
  intro P c Cθ t t1 t2 t3 w w1 w2 n d v v' Eov hCθ hν hc h3a hS hnode hW hwex hwbr hxd hdisp hAe hS5 hS1 hinv hn hnN
    hnn0 hcosh hη4 hη2 hxj hq hΛ hcell hvne hpref hEov hv'ne hx1 hx2 hςb hshift
  have hn2 : 2 ≤ n := by have := P.two_le_n0; omega
  have hη0 : 0 ≤ OuterStrip.etaOf D P c n := by
    unfold OuterStrip.etaOf etaOfCoshm1
    exact div_nonneg (Real.arcosh_nonneg (by linarith only [le_max_right (OuterStrip.coshm1Of D P c n) 0])) (by positivity)
  refine h P c Cθ t t1 t2 t3 w w1 w2 n d v v' Eov (UpperE8.epsUOf D P c) (OuterStrip.etaOf D P c n)
    (OuterStrip.coshm1Of D P c n) (UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c) (UpperE8.epsUOf D P c)
    (deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (n : ℝ))
    (UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ)) (UpperE8.wtip_tail_hypOf D P c)
    (fun k _ hk => by unfold UpperE8.uSiteOf; rw [if_pos hk])
    (fun k hk => by unfold UpperE8.epsUOf; rw [if_neg (fun h => absurd h.2 (by omega))])
    hCθ hν hc h3a hS hnode hW (fun k hk0 hk1 hk2 => hwex k hk0 (by have h3 : (P.n0 : ℝ) < k := (by exact_mod_cast hk0); linarith only [h3, h3a, ha0]) hk2) hwbr (hxd n hn2 (by omega)) (fun k _ _ => le_rfl) hdisp
    (fun m h3 h4 hA => UpperE8.t1_rel_airyOf D.toOuterTipDatum hC0 hS P.toCutoffParams c hnode (Cd := Cs) (Λ := lam c) hdisp
      (n := m) h3 h4 hA) (fun k => ?_) hS5 hS1 hinv hn hnN hnn0 hcosh hη0
    (coshm1_eq_sinh_gen hcosh) hη4 hη2 hxj hq hΛ hcell hvne hpref hEov hv'ne hx1 hx2 hςb hshift
  by_cases hk : 2 ≤ k
  · exact hAe k hk
  · have : UpperE8.epsUOf D P c k = 0 := by
      have h : ¬(2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c) := fun h => hk h.1
      simp only [UpperE8.epsUOf, h, ite_false]
    rw [this, zero_pow two_ne_zero]; exact mul_nonneg hCs (lam_pos' (by linarith only [hc])).le


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCore.mid_pt_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_pt_core

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCore.mid_pt_coreOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_pt_coreOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCore
