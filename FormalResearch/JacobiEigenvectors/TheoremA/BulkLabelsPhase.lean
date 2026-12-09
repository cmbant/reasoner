module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCPhase
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkPhases
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkLabelsAmpReal

/-!
# Paper J, Phase III P5b: the bulk phase with the explicit amplitude (`lem:smo-bulkphase` (1), G7)

Source: Paper J `app_thmA.tex`, `lem:smo-bulkphase` (1): "`psi-hat^L_n = rho_L(u_n) [cos(Theta_L(u_n)/h - pi/4) + O(h)]` with `rho_L > 0` continuous in `X` and `rho(u_{n+1}) = rho(u_n)(1 + O(h))`".

`bulk_phase_left` (`TheoremA/BulkPhases.lean`) proves the phase with an *existential* amplitude (the `g(mu)` of `phase_osc` is existential), so `rho(u_{n+1}) = rho(u_n)(1 + O(h))` (note G7 of the Phase III
scoping) is not available from it.  For the actual `pcU` the amplitude function is explicit (Hermite Plancherel-Rotach, `Charts/PCPhase.lean`), and then `kappa_bal(a_n) 2 g(mu_n) = pi^{1/4} sqrt(2/pi) (2n+1)^{-1/4}` exactly
(`kappa_gExp`: `kappa_bal(-(n+1/2)) = (n!)^{-1/2}` and `2 g = pi^{1/4} sqrt(n!) sqrt(2/pi) (2n+1)^{-1/4}`).

## Proved here (axiom-pinned)

* `gExp`, `gExp_pos`, `pc_phase_osc_gExp`: `pc_phase_osc_lattice` with the explicit amplitude `gExp` (the same proof, the witness named).
* `phase_pack_of_g`: `phase_pack` for a *given* amplitude function `g` satisfying the phase estimate (the body of `phase_pack` after its first `obtain`).
* `kappa_gExp`: the product `kappa_bal 2 g` on the lattice.
* `bulk_phase_row_amp`: `bulk_phase_left` for `U = pcU` with the amplitude `ampRow (AA(u_n)) n (Y(u_n)/(2 sqrt u_n))`, where `ampRow A n t = A pi^{1/4} sqrt(2/pi) (2n+1)^{-1/4} (1 - t^2)^{-1/4}` and its one-step regularity `ampRow_step` (`rho(u_{n+1}) = rho(u_n)(1 + O(h))`) are in `TheoremA/BulkLabelsAmpReal.lean`.

## Differences from the paper

The paper obtains the ratio from the Stirling series of `n!` and the smooth chart data; here the explicit amplitude of the actual `pcU` replaces Stirling.  The row regularity of `AA` and `Y` is an input
(`BulkAmpReg`, `TheoremA/BulkLabelsRow.lean`), not derived here.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Finset Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts FormalResearch.JacobiEigenvectors.Engine
open DLMF.Confluent FormalResearch.Special

/-- The explicit amplitude function of `phase_osc` for `pcU`: `2 g(mu) = pi^{1/4} sqrt(n!) sqrt(2/pi) (2n+1)^{-1/4}`, `n = floor((mu^2-1)/2)`. -/
def gExp (μ : ℝ) : ℝ :=
  (1 / 2) * (Real.pi ^ (1 / 4 : ℝ) * Real.sqrt ((⌊(μ ^ 2 - 1) / 2⌋₊).factorial : ℝ))
    * (Real.sqrt (2 / Real.pi) * (2 * (⌊(μ ^ 2 - 1) / 2⌋₊ : ℝ) + 1) ^ (-(1 / 4 : ℝ)))

lemma gExp_pos (μ : ℝ) : 0 < gExp μ := by unfold gExp; positivity

/-- `pc_phase_osc_lattice` with the explicit amplitude `gExp`. -/
theorem pc_phase_osc_gExp (eps : ℝ) (hε0 : 0 < eps) (hε1 : eps < 1) :
    ∃ C μ0 : ℝ, ∀ μ : ℝ, μ0 ≤ μ → (∃ n : ℕ, μ ^ 2 = 2 * n + 1) →
      ∀ t : ℝ, |t| ≤ 1 - eps →
      |pcU (-(μ ^ 2) / 2) (μ * t * Real.sqrt 2) - 2 * gExp μ / (1 - t ^ 2) ^ ((1 : ℝ) / 4)
        * Real.cos (μ ^ 2 * ((Real.arccos t - t * Real.sqrt (1 - t ^ 2)) / 2) - Real.pi / 4)|
        ≤ C * μ⁻¹ ^ 2 * (2 * gExp μ / (1 - t ^ 2) ^ ((1 : ℝ) / 4)) := by
  obtain ⟨C, hC, hPR⟩ := hermite_bulk_PR eps hε0 hε1.le
  refine ⟨2 * C, 0, ?_⟩
  · rintro μ hμ0 ⟨n, hn⟩ t ht
    have hfl : ⌊(μ ^ 2 - 1) / 2⌋₊ = n := by
      rw [show (μ ^ 2 - 1) / 2 = (n : ℝ) by linarith]; exact Nat.floor_natCast n
    simp only [gExp, hfl]
    have hL : (0 : ℝ) < 2 * n + 1 := by positivity
    have hμpos : 0 < μ := by
      rcases hμ0.lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h] at hn; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hsL : Real.sqrt (2 * (n : ℝ) + 1) = μ := by rw [← hn]; exact Real.sqrt_sq hμpos.le
    have ht1 : |t| ≤ 1 := by linarith
    have ht1' : |t| < 1 := by linarith
    have hx : |μ * t| ≤ (1 - eps) * Real.sqrt (2 * (n : ℝ) + 1) := by
      rw [hsL, abs_mul, abs_of_pos hμpos]; nlinarith
    obtain ⟨R, hR, hφ⟩ := hPR n (μ * t) hx
    have hz : μ * t * Real.sqrt 2 = Real.sqrt 2 * (μ * t) := by ring
    have ha : -(μ ^ 2) / 2 = -(n : ℝ) - 1 / 2 := by rw [hn]; ring
    rw [hz, ha, pcU_eq_hermitePhi, hφ]
    have hang : hpr_angle (μ * t) n = Real.arccos t := by
      unfold hpr_angle; rw [hsL]; congr 1; field_simp
    have ht1a : -1 ≤ t ∧ t ≤ 1 := abs_le.mp ht1
    have hsin : Real.sin (Real.arccos t) = Real.sqrt (1 - t ^ 2) := Real.sin_arccos t
    have hcos : Real.cos (Real.arccos t) = t := Real.cos_arccos ht1a.1 ht1a.2
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
    have hph : hpr_phase (μ * t) n = μ ^ 2 * ((Real.arccos t - t * Real.sqrt (1 - t ^ 2)) / 2) - Real.pi / 4 := by
      unfold hpr_phase; rw [hang, Real.sin_two_mul, hsin, hcos, hn]; ring
    have hsr : Real.sqrt (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) = ((1 - t ^ 2) ^ ((1 : ℝ) / 4))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le, ← Real.rpow_neg_one, ← Real.rpow_mul hpos.le]
      norm_num
    rw [hang, hsin, hsr, hph]
    set amp : ℝ := Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (n.factorial : ℝ) *
      (Real.sqrt (2 / Real.pi) * (2 * (n : ℝ) + 1) ^ (-(1 / 4 : ℝ))) / (1 - t ^ 2) ^ ((1 : ℝ) / 4) with hamp
    have hamp0 : 0 < amp := by
      have : 0 < (1 - t ^ 2) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hpos _
      rw [hamp]; positivity
    have e : Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (n.factorial : ℝ) *
          (Real.sqrt (2 / Real.pi) * (2 * (n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * ((1 - t ^ 2) ^ ((1 : ℝ) / 4))⁻¹ *
            (Real.cos (μ ^ 2 * ((Real.arccos t - t * Real.sqrt (1 - t ^ 2)) / 2) - Real.pi / 4) + R)) -
        2 * (1 / 2 * (Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (n.factorial : ℝ)) *
          (Real.sqrt (2 / Real.pi) * (2 * (n : ℝ) + 1) ^ (-(1 / 4 : ℝ)))) / (1 - t ^ 2) ^ ((1 : ℝ) / 4) *
          Real.cos (μ ^ 2 * ((Real.arccos t - t * Real.sqrt (1 - t ^ 2)) / 2) - Real.pi / 4) = amp * R := by
      rw [hamp]; ring
    have e2 : 2 * (1 / 2 * (Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (n.factorial : ℝ)) *
          (Real.sqrt (2 / Real.pi) * (2 * (n : ℝ) + 1) ^ (-(1 / 4 : ℝ)))) / (1 - t ^ 2) ^ ((1 : ℝ) / 4) = amp := by
      rw [hamp]; ring
    rw [e, e2, abs_mul, abs_of_pos hamp0]
    have hμi : μ⁻¹ ^ 2 = 1 / (2 * (n : ℝ) + 1) := by rw [inv_pow, hn]; simp
    rw [hμi]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hb : |R| ≤ 2 * C * (1 / (2 * (n : ℝ) + 1)) := by
      refine hR.trans ?_
      rw [div_le_iff₀ hn1]
      field_simp
      nlinarith [hC, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    calc amp * |R| ≤ amp * (2 * C * (1 / (2 * (n : ℝ) + 1))) := mul_le_mul_of_nonneg_left hb hamp0.le
      _ = 2 * C * (1 / (2 * (n : ℝ) + 1)) * amp := by ring




/-! ### The packaged Weber facts for a given amplitude function -/

section Pack

variable {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}

/-- `phase_pack` (`TheoremA/BulkPhasesPC.lean`) for a *given* positive amplitude function `g` that satisfies the phase estimate with margin `eps/2` (the existential `g` of `phase_osc` is not
needed): the same bounds (i) the phase estimate, (ii) `|U'| <= Cd mu 2 g`, (iii) `M_bal <= Cm kappa_bal 2 g`, for `|t| <= 1 - eps`, `mu >= mu_1` on the lattice. -/
theorem phase_pack_of_g (PC : ParabolicCylinderFacts U V cPC CPC) {ε C0 μ0 : ℝ} {g : ℝ → ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hg : ∀ μ, 0 < g μ)
    (hph : ∀ μ : ℝ, μ0 ≤ μ → (∃ n : ℕ, μ ^ 2 = 2 * n + 1) → ∀ t : ℝ, |t| ≤ 1 - ε / 2 →
      |U (-(μ ^ 2) / 2) (μ * t * Real.sqrt 2) - 2 * g μ / (1 - t ^ 2) ^ ((1 : ℝ) / 4)
        * Real.cos (μ ^ 2 * ((Real.arccos t - t * Real.sqrt (1 - t ^ 2)) / 2) - Real.pi / 4)|
        ≤ C0 * μ⁻¹ ^ 2 * (2 * g μ / (1 - t ^ 2) ^ ((1 : ℝ) / 4))) :
    ∃ C Cd Cm μ1 : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧ 0 ≤ Cm ∧ 1 ≤ μ1 ∧
      ∀ μ : ℝ, μ1 ≤ μ → (∃ n : ℕ, μ ^ 2 = 2 * n + 1) → ∀ t : ℝ, |t| ≤ 1 - ε →
        |U (-(μ ^ 2) / 2) (μ * t * Real.sqrt 2) - 2 * g μ / (1 - t ^ 2) ^ ((1 : ℝ) / 4)
          * Real.cos (μ ^ 2 * ((Real.arccos t - t * Real.sqrt (1 - t ^ 2)) / 2) - Real.pi / 4)|
          ≤ C * μ⁻¹ ^ 2 * (2 * g μ / (1 - t ^ 2) ^ ((1 : ℝ) / 4)) ∧
        |deriv (U (-(μ ^ 2) / 2)) (μ * t * Real.sqrt 2)| ≤ Cd * μ * (2 * g μ) ∧
        Mbal (-(μ ^ 2) / 2) (μ * t * Real.sqrt 2) ≤ Cm * kappaBal (-(μ ^ 2) / 2) * (2 * g μ) := by
  set C := max C0 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  have hph' : ∀ μ : ℝ, μ0 ≤ μ → (∃ n : ℕ, μ ^ 2 = 2 * n + 1) → ∀ t : ℝ, |t| ≤ 1 - ε / 2 →
      |U (-(μ ^ 2) / 2) (μ * t * Real.sqrt 2) - 2 * g μ / (1 - t ^ 2) ^ ((1 : ℝ) / 4)
        * Real.cos (μ ^ 2 * ((Real.arccos t - t * Real.sqrt (1 - t ^ 2)) / 2) - Real.pi / 4)|
        ≤ C * μ⁻¹ ^ 2 * (2 * g μ / (1 - t ^ 2) ^ ((1 : ℝ) / 4)) := by
    intro μ hμ hL t ht
    refine (hph μ hμ hL t ht).trans ?_
    have hpos : 0 ≤ μ⁻¹ ^ 2 * (2 * g μ / (1 - t ^ 2) ^ ((1 : ℝ) / 4)) := by
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
      have := hg μ
      have : 0 < (1 - t ^ 2) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos h1t _
      positivity
    have := mul_le_mul_of_nonneg_right (le_max_left C0 0) hpos
    linarith
  set B' : ℝ := (2 / ε) ^ ((1 : ℝ) / 4) * (1 + C) with hB'
  have hB'0 : 0 ≤ B' := by rw [hB']; positivity
  have hCPC : 0 < CPC := lt_of_lt_of_le PC.cPC_pos PC.cPC_le
  set c1 : ℝ := (Real.sqrt (Real.pi / 2) + 1) * CPC with hc1
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  refine ⟨C, 3 * B', c1 * B' * Real.sqrt (1 + 18 / ε), max (max μ0 1) (2 / ε), hC, by positivity,
    by positivity, le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro μ hμ hμL t ht
  have hμ0 : μ0 ≤ μ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hμ
  have hμ1 : 1 ≤ μ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hμ
  have hμ2 : 2 / ε ≤ μ := le_trans (le_max_right _ _) hμ
  have hμpos : 0 < μ := by linarith
  have hμε : 2 / ε ≤ μ ^ 2 := by nlinarith
  have htε : |t| ≤ 1 - ε / 2 := by linarith
  obtain ⟨hv, hd⟩ := phase_value_deriv_bound PC hε0 hε1 hg hph' hC hμ0 hμL hμ1 hμε ht
  have hgpos := hg μ
  refine ⟨hph' μ hμ0 hμL t htε, ?_, ?_⟩
  · have : 3 * ((2 / ε) ^ ((1 : ℝ) / 4) * (1 + C) * (2 * g μ)) * μ = 3 * B' * μ * (2 * g μ) := by rw [hB']; ring
    rw [← this] at *
    simpa [hB'] using hd
  · have h := pack_Mbal PC hε0 hε1 hμ1 hμε ht (B := B' * (2 * g μ)) (by positivity)
      (by rw [hB']; exact hv) (by rw [hB']; exact hd)
    have e : (Real.sqrt (Real.pi / 2) + 1) * CPC * Real.sqrt (1 + 18 / ε) * kappaBal (-(μ ^ 2) / 2) * (B' * (2 * g μ))
        = c1 * B' * Real.sqrt (1 + 18 / ε) * kappaBal (-(μ ^ 2) / 2) * (2 * g μ) := by rw [hc1]; ring
    exact h.trans e.le

end Pack

/-! ### The amplitude product on the lattice and the explicit row amplitude -/

/-- On the lattice `mu^2 = 2n + 1`: `kappa_bal(-(n + 1/2)) 2 g(mu) = pi^{1/4} sqrt(2/pi) (2n+1)^{-1/4}` (`kappa_bal(a) = Gamma(1/2 - a)^{-1/2}` for `a <= 0`, `Gamma(n+1) = n!`). -/
lemma kappa_gExp {n : ℕ} {μ : ℝ} (hμ : μ ^ 2 = 2 * n + 1) :
    kappaBal (-((n : ℝ) + 1 / 2)) * (2 * gExp μ)
      = Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) * (2 * (n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
  have hfl : ⌊(μ ^ 2 - 1) / 2⌋₊ = n := by
    rw [show (μ ^ 2 - 1) / 2 = (n : ℝ) by linarith]; exact Nat.floor_natCast n
  have hk : kappaBal (-((n : ℝ) + 1 / 2)) = ((n.factorial : ℝ)) ^ (-(1 : ℝ) / 2) := by
    unfold kappaBal
    simp only [show -((n : ℝ) + 1 / 2) ≤ 0 by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith, ↓reduceIte]
    have : (1 / 2 : ℝ) - -((n : ℝ) + 1 / 2) = (n : ℝ) + 1 := by ring
    rw [this, Real.Gamma_nat_eq_factorial]
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hsq : Real.sqrt (n.factorial : ℝ) = (n.factorial : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hmul : ((n.factorial : ℝ)) ^ (-(1 : ℝ) / 2) * (n.factorial : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hfac]; norm_num
  unfold gExp
  rw [hk, hfl]
  rw [hsq]
  calc ((n.factorial : ℝ)) ^ (-(1 : ℝ) / 2) * (2 * (1 / 2 * (Real.pi ^ (1 / 4 : ℝ) * (n.factorial : ℝ) ^ (1 / 2 : ℝ)) *
        (Real.sqrt (2 / Real.pi) * (2 * (n : ℝ) + 1) ^ (-(1 / 4 : ℝ)))))
      = (((n.factorial : ℝ)) ^ (-(1 : ℝ) / 2) * (n.factorial : ℝ) ^ (1 / 2 : ℝ)) *
        (Real.pi ^ (1 / 4 : ℝ) * (Real.sqrt (2 / Real.pi) * (2 * (n : ℝ) + 1) ^ (-(1 / 4 : ℝ)))) := by ring
    _ = _ := by rw [hmul]; ring

/-! ### The bulk phase of one row with the explicit amplitude -/

section Chart

variable {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {P : Set Par} {Jlo Jhi : ℝ} {m : ℕ}

/-- **`lem:smo-bulkphase` (1) for `pcU`, with the explicit amplitude** (`bulk_phase_left` with `rho = ampRow (AA(u_n)) n (Y(u_n)/(2 sqrt u_n))`): for `h <= h0` and every row `n` of the oscillatory overlap,
`c_1 h^{1/4} <= rho` and `|psi-hat^L_n - rho cos(Theta_L(u_n)/h - pi/4)| <= C_1 h rho`. -/
theorem bulk_phase_row_amp (C : BulkWeberChart F P Jlo Jhi m pcU pcV) {cPC CPC : ℝ} (PC : ParabolicCylinderFacts pcU pcV cPC CPC) :
    ∃ c1 C1 h0 : ℝ, 0 < c1 ∧ 0 ≤ C1 ∧ 0 < h0 ∧ ∀ μ ∈ P, ∀ X ∈ Icc Jlo Jhi, ∀ N : ℕ, C.N0 ≤ N → F.step N ≤ h0 →
      ∀ n : ℤ, 0 ≤ n → n ≤ (C.chain μ X N).NR → C.c' ≤ uNode (F.step N) n →
      c1 * F.step N ^ ((1 : ℝ) / 4) ≤ ampRow ((C.chain μ X N).AA 1 (uNode (F.step N) n) (F.step N)) n
          (C.Y μ X (uNode (F.step N) n) / (2 * Real.sqrt (uNode (F.step N) n))) ∧
        |C.psiHatL μ X N n - ampRow ((C.chain μ X N).AA 1 (uNode (F.step N) n) (F.step N)) n
            (C.Y μ X (uNode (F.step N) n) / (2 * Real.sqrt (uNode (F.step N) n))) *
            Real.cos (thetaL F.L (F.G 0 μ) (F.B 0 μ) X (uNode (F.step N) n) / F.step N - Real.pi / 4)|
          ≤ C1 * F.step N * ampRow ((C.chain μ X N).AA 1 (uNode (F.step N) n) (F.step N)) n
            (C.Y μ X (uNode (F.step N) n) / (2 * Real.sqrt (uNode (F.step N) n))) := by
  obtain ⟨hc'pos, hc'c, hσ, hcσ, hcH, hcM, hcMCM, -, -, -⟩ := C.consts_pos
  have hcpos : 0 < C.c := lt_trans hc'pos hc'c
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = C.σ * C.cH / (4 * C.c) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  obtain ⟨ε0, hε0⟩ : ∃ ε0 : ℝ, ε0 = min (δ / 2) (1 / 2) := ⟨_, rfl⟩
  have hε0pos : 0 < ε0 := by rw [hε0]; exact lt_min (by positivity) (by norm_num)
  have hε0lt : ε0 < 1 := by rw [hε0]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε0δ : ε0 ≤ δ / 2 := by rw [hε0]; exact min_le_left _ _
  obtain ⟨C0, μ0, hph0⟩ := pc_phase_osc_gExp (ε0 / 2) (by positivity) (by linarith)
  obtain ⟨Cp, Cd, Cm, μ1, hCp, hCd, hCm, hμ1, hpack⟩ := phase_pack_of_g PC hε0pos hε0lt gExp_pos hph0
  obtain ⟨cg, Cg0, hcg, g0, hcorr⟩ := C.corr_lead
  obtain ⟨Cg, hCgdef⟩ : ∃ Cg : ℝ, Cg = max Cg0 0 := ⟨_, rfl⟩
  have hCg : 0 ≤ Cg := by rw [hCgdef]; exact le_max_right _ _
  have hCg0 : Cg0 ≤ Cg := by rw [hCgdef]; exact le_max_left _ _
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = Cp / (2 * C.c') + 2 * Cg * Cd * Real.sqrt (2 * C.c) / cg := ⟨_, rfl⟩
  have hC1nn : 0 ≤ C1 := by rw [hC1]; positivity
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = cg / 2 * C.cM / (Cm + 1) := ⟨_, rfl⟩
  have hc1pos : 0 < c1 := by rw [hc1]; positivity
  have hμ1pos : 0 < μ1 := by linarith
  obtain ⟨h0, hh0⟩ : ∃ h0 : ℝ, h0 = min (min 1 (cg / (2 * (Cg + 1)))) (2 * C.c' / μ1 ^ 2) := ⟨_, rfl⟩
  have hh0pos : 0 < h0 := by rw [hh0]; exact lt_min (lt_min one_pos (by positivity)) (by positivity)
  refine ⟨c1, C1, h0, hc1pos, hC1nn, hh0pos, ?_⟩
  intro μ hμ X hX N hN hstep n hn0 hnNR hov
  -- chart facts at the row
  have hnm : n ∈ Finset.Icc (0 : ℤ) (C.chain μ X N).NR := Finset.mem_Icc.mpr ⟨hn0, hnNR⟩
  obtain ⟨-, -, -, hNRc, -⟩ := C.shape μ hμ X hX N hN
  have hhpos : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hu2 : uNode (F.step N) n ≤ C.c := (uNode_le_of_le hhpos.le hnNR).trans hNRc
  have hrow := psiHatL_row C hμ hX hN hnm
  have hcorr' := hcorr μ hμ X hX N hN n hnm
  have hMdef := C.M_def μ hμ X hX N hN n hnm
  have hMosc := (C.M_osc μ hμ X hX N hN n hnm hov).1
  obtain ⟨hw1, -⟩ := C.overlap_in_well μ hμ X hX
  have hth := thetaL_eq C hμ hX (u := uNode (F.step N) n) (by linarith) hu2 (lt_of_lt_of_le hc'pos hov)
  obtain ⟨hsu_ne, ht2⟩ := overlap_t_bound C hμ hX hov hu2
  -- abstract the numbers
  generalize hhdef : F.step N = h at *
  generalize hudef : uNode h n = u at *
  generalize hYdef : C.Y μ X u = Y at *
  generalize hAdef : (C.chain μ X N).AA 1 u h = A at *
  generalize hBdef : (C.chain μ X N).BB 1 u h = Bc at *
  generalize hΘ : thetaL F.L (F.G 0 μ) (F.B 0 μ) X u = Θ at *
  generalize hMn : (C.chain μ X N).M n = Mn at *
  have hhmin := hstep
  rw [hh0] at hhmin
  have hh1 : h ≤ 1 := hhmin.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhA : h ≤ cg / (2 * (Cg + 1)) := hhmin.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hhB : h ≤ 2 * C.c' / μ1 ^ 2 := hhmin.trans (min_le_right _ _)
  have hupos : 0 < u := lt_of_lt_of_le hc'pos hov
  have hn12 : 0 < (n : ℝ) + 1 / 2 := by
    have : (0 : ℝ) ≤ n := by exact_mod_cast hn0
    linarith
  have hu_eq : u = ((n : ℝ) + 1 / 2) * h := by rw [← hudef]; rfl
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = Y / (2 * Real.sqrt u) := ⟨_, rfl⟩
  rw [← htdef] at ht2 hth ⊢
  have ht2' : t ^ 2 ≤ 1 - δ := by rw [hδ]; exact ht2
  have htabs : |t| ≤ 1 - ε0 := by
    have hsq : (1 - ε0) ^ 2 = 1 - 2 * ε0 + ε0 ^ 2 := by ring
    refine abs_le_of_sq_le_sq ?_ (by linarith only [hε0lt])
    rw [hsq]
    linarith only [ht2', hε0δ, sq_nonneg ε0]
  have ht1 : |t| ≤ 1 := by linarith only [htabs, hε0pos]
  have ht1sq : t ^ 2 < 1 := by linarith only [ht2', hδpos]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.sqrt ((n : ℝ) + 1 / 2) := ⟨_, rfl⟩
  have hqpos : 0 < q := by rw [hq]; exact Real.sqrt_pos.mpr hn12
  have hq2 : q ^ 2 = (n : ℝ) + 1 / 2 := by rw [hq]; exact Real.sq_sqrt hn12.le
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt h := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hhpos
  have hs2 : s ^ 2 = h := by rw [hs]; exact Real.sq_sqrt hhpos.le
  have hsqu : Real.sqrt u = q * s := by
    rw [hu_eq, ← hq2, ← hs2, ← mul_pow, Real.sqrt_sq (by positivity)]
  obtain ⟨μv, hμv⟩ : ∃ μv : ℝ, μv = Real.sqrt 2 * q := ⟨_, rfl⟩
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2pos : 0 < Real.sqrt 2 := by positivity
  have hμv2 : μv ^ 2 = 2 * ((n : ℝ) + 1 / 2) := by rw [hμv, mul_pow, hsq2, hq2]
  have hμvpos : 0 < μv := by rw [hμv]; positivity
  have hμh : μv ^ 2 * h = 2 * u := by rw [hμv2, hu_eq]; ring
  have hμge : μ1 ≤ μv := by
    have h2 : h * μ1 ^ 2 ≤ 2 * C.c' := (le_div_iff₀ (by positivity : (0 : ℝ) < μ1 ^ 2)).mp hhB
    have h4 : μ1 ^ 2 * h ≤ μv ^ 2 * h := by
      rw [hμh]
      linarith only [h2, hov]
    have h5 : μ1 ^ 2 ≤ μv ^ 2 := le_of_mul_le_mul_right h4 hhpos
    exact (pow_le_pow_iff_left₀ hμ1pos.le hμvpos.le (by norm_num)).mp h5
  have ha_eq : -(μv ^ 2) / 2 = -((n : ℝ) + 1 / 2) := by rw [hμv2]; ring
  have hZ_eq : μv * t * Real.sqrt 2 = Y / Real.sqrt h := by
    rw [htdef, hsqu, hμv, ← hs]
    field_simp
    linear_combination Y * hsq2
  have hμvL : ∃ k : ℕ, μv ^ 2 = 2 * k + 1 :=
    ⟨n.toNat, by rw [hμv2]; have : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn0
                 rw [this]; ring⟩
  obtain ⟨hval, hder, hMb⟩ := hpack μv hμge hμvL t htabs
  rw [ha_eq, hZ_eq] at hval hder hMb
  clear hpack hcorr
  have hμinv : μv ^ 2 = 2 * u / h := by field_simp; linarith [hμh]
  have hphase : μv ^ 2 * ((Real.arccos t - t * Real.sqrt (1 - t ^ 2)) / 2) - Real.pi / 4 = Θ / h - Real.pi / 4 := by
    rw [hth ht1, hμinv]
    field_simp
  rw [hphase] at hval
  -- the amplitude
  have ha0 : -((n : ℝ) + 1 / 2) ≤ 0 := by linarith
  obtain ⟨hκ, -⟩ := kappaBal_nonpos ha0
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = kappaBal (-((n : ℝ) + 1 / 2)) := ⟨_, rfl⟩
  rw [← hκdef] at hMb hrow hκ
  have h1t : 0 < 1 - t ^ 2 := by linarith
  have hr0 : 0 < (1 - t ^ 2) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos h1t _
  have hr1 : (1 - t ^ 2) ^ ((1 : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one h1t.le (by have := sq_nonneg t; linarith only [this]) (by norm_num)
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = ((1 - t ^ 2) ^ ((1 : ℝ) / 4))⁻¹ := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := by rw [hwdef]; exact one_le_inv_iff₀.mpr ⟨hr0, hr1⟩
  have hgp := gExp_pos μv
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 * gExp μv := ⟨_, rfl⟩
  have hGpos : 0 < G := by rw [hG]; positivity
  have hampw : 2 * gExp μv / (1 - t ^ 2) ^ ((1 : ℝ) / 4) = G * w := by rw [hG, hwdef, div_eq_mul_inv]
  rw [hampw] at hval
  rw [← hG] at hder hMb
  -- corrector row
  obtain ⟨hg0, hAg, hBg⟩ := hcorr'
  have hCgh : Cg0 * h ^ 2 ≤ cg / 2 := by
    have h1 : Cg0 * h ^ 2 ≤ Cg * h := by
      calc Cg0 * h ^ 2 ≤ Cg * h ^ 2 := mul_le_mul_of_nonneg_right hCg0 (sq_nonneg _)
        _ ≤ Cg * h := by
          have : h ^ 2 ≤ h := pow_le_of_le_one hhpos.le hh1 (by norm_num)
          exact mul_le_mul_of_nonneg_left this hCg
    have h2 : Cg * h ≤ cg / 2 := by
      have := mul_le_mul_of_nonneg_left hhA hCg
      calc Cg * h ≤ Cg * (cg / (2 * (Cg + 1))) := this
        _ = cg / 2 * (Cg / (Cg + 1)) := by field_simp
        _ ≤ cg / 2 * 1 := mul_le_mul_of_nonneg_left (by rw [div_le_one (by linarith only [hCg])]; linarith only [hCg]) (by positivity)
        _ = cg / 2 := by ring
    linarith only [h1, h2]
  have hAcg : cg / 2 ≤ A := by
    have := (abs_le.mp hAg).1
    linarith only [this, hg0, hCgh]
  have hBc : |h * Bc| ≤ Cg * h := by
    rw [abs_mul, abs_of_pos hhpos]
    calc h * |Bc| ≤ h * Cg := mul_le_mul_of_nonneg_left (hBg.trans hCg0) hhpos.le
      _ = Cg * h := by ring
  -- error terms
  have hμinv2 : Cp * μv⁻¹ ^ 2 ≤ Cp * (h / (2 * C.c')) := by
    have : μv⁻¹ ^ 2 = h / (2 * u) := by rw [inv_pow, hμinv]; field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hCp
    exact div_le_div_of_nonneg_left hhpos.le (by positivity) (by linarith only [hov])
  have hU' : |pcU (-((n : ℝ) + 1 / 2)) (Y / Real.sqrt h) - G * w * Real.cos (Θ / h - Real.pi / 4)|
      ≤ Cp * (h / (2 * C.c')) * (G * w) := by
    refine hval.trans ?_
    exact mul_le_mul_of_nonneg_right hμinv2 (by positivity)
  have hqh : μv * Real.sqrt h ≤ Real.sqrt (2 * C.c) := by
    rw [← hs]
    apply Real.le_sqrt_of_sq_le
    calc (μv * s) ^ 2 = μv ^ 2 * h := by rw [mul_pow, hs2]
      _ = 2 * u := hμh
      _ ≤ 2 * C.c := by linarith only [hu2]
  have hmain := phase_arith (A := A) (κ := κ) (G := G) (w := w)
    (cs := Real.cos (Θ / h - Real.pi / 4)) (Uv := pcU (-((n : ℝ) + 1 / 2)) (Y / Real.sqrt h))
    (Ud := deriv (pcU (-((n : ℝ) + 1 / 2))) (Y / Real.sqrt h)) (h := h) (q := μv) (Bc := Bc) (cg := cg) (Cg := Cg)
    (Cp := Cp) (Cd := Cd) (c' := C.c') (cc := C.c) hAcg hcg hκ hGpos hw1 hhpos hBc hCg hCp hCd hμvpos hU' hc'pos hder hqh
  have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
  have hkG : κ * G = Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) * (2 * (n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
    have h1 := kappa_gExp (n := n.toNat) (μ := μv) (by rw [hμv2, hcast]; ring)
    rw [hcast] at h1
    rw [hκdef, hG]
    exact h1
  have hρ : A * κ * (G * w) = ampRow A n t := by
    unfold ampRow
    rw [hwdef]
    calc A * κ * (G * ((1 - t ^ 2) ^ ((1 : ℝ) / 4))⁻¹) = A * ((κ * G) * ((1 - t ^ 2) ^ ((1 : ℝ) / 4))⁻¹) := by ring
      _ = _ := by rw [hkG]
  rw [← hρ]
  refine ⟨?_, ?_⟩
  · -- the lower bound `rho >= c1 h^{1/4}`
    have h1 : C.cM * h ^ ((1 : ℝ) / 4) ≤ (Cm + 1) * (κ * G) := by
      have h2 : Mn ≤ Cm * κ * G := by rw [hMdef]; exact hMb
      have h3 : Cm * κ * G ≤ (Cm + 1) * (κ * G) := by nlinarith only [mul_pos hκ hGpos]
      linarith only [hMosc, h2, h3]
    have h4 : cg / 2 * (κ * G) ≤ A * κ * (G * w) := by
      have h5 : κ * G ≤ κ * G * w := le_mul_of_one_le_right (by positivity) hw1
      calc cg / 2 * (κ * G) ≤ A * (κ * G) := mul_le_mul_of_nonneg_right hAcg (by positivity)
        _ ≤ A * (κ * G * w) := mul_le_mul_of_nonneg_left h5 (by linarith only [hAcg, hcg])
        _ = A * κ * (G * w) := by ring
    rw [hc1, div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hCm])]
    have hcg2 : 0 ≤ cg / 2 := by positivity
    calc cg / 2 * C.cM * h ^ ((1 : ℝ) / 4) = cg / 2 * (C.cM * h ^ ((1 : ℝ) / 4)) := by ring
      _ ≤ cg / 2 * ((Cm + 1) * (κ * G)) := mul_le_mul_of_nonneg_left h1 hcg2
      _ = (Cm + 1) * (cg / 2 * (κ * G)) := by ring
      _ ≤ (Cm + 1) * (A * κ * (G * w)) := mul_le_mul_of_nonneg_left h4 (by linarith only [hCm])
      _ = A * κ * (G * w) * (Cm + 1) := by ring
  · rw [hrow]
    have e : C1 = Cp / (2 * C.c') + 2 * Cg * Cd * Real.sqrt (2 * C.c) / cg := hC1
    rw [e]
    exact hmain


end Chart

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.pc_phase_osc_gExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.pc_phase_osc_gExp

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.kappa_gExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.kappa_gExp

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulk_phase_row_amp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bulk_phase_row_amp

end FormalResearch.JacobiEigenvectors.TheoremA

end
