module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7NearSite
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7NearSiteB

/-!
# FIVE-U package E7, part 65: the near-site bound for `W` on a whole Airy cell (E7.9b, assembled)

`wtip_cell_bound`: given the displacement bound `|a_k - u_k| ≤ C_s λ k^{-2/3}` (`k ≥ 2`; the content of `site_data3`, passed as a
hypothesis), for `c` large, `2 ≤ n ≤ N_split`, `v` in the Airy cell of `a_n` off the zeros, `|d| ≤ 1/100`:
`‖W_D^tip(-v)‖ ≤ K n^{-1/3} ((v - |a_n|)² + ε_{n,u}²)` with `K = K(P, C_e, C_s)`.
It combines `wtip_near_site`, `nearSite_B_bound` (the comb constant) and `pt_defect_le` (the displacement sum is `≤ 4(55 C_s + 40 C_s²)`
for `λ ≤ 1`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperA4Wpt FormalResearch.Special

/-- `N^{-1/3} (5 + log 2N) ≤ 11` for `N ≥ 1`. -/
lemma nearS_nlog_le {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) ≤ 11 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set m : ℝ := (N : ℝ) ^ (1 / 3 : ℝ) with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos hN0 _
  have hm1 : 1 ≤ m := Real.one_le_rpow hN1 (by norm_num)
  have hneg : (N : ℝ) ^ (-(1 / 3) : ℝ) = m⁻¹ := by rw [Real.rpow_neg hN0.le]
  have h2 : Real.log (2 * N) ≤ 3 * (2 * m) := by
    have := Real.log_le_rpow_div (show (0 : ℝ) ≤ 2 * N by positivity) (show (0 : ℝ) < 1 / 3 by norm_num)
    rw [Real.mul_rpow (by norm_num) hN0.le] at this
    have h2le : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by simp
    calc Real.log (2 * N) ≤ (2 ^ (1 / 3 : ℝ) * N ^ (1 / 3 : ℝ)) / (1 / 3) := this
      _ ≤ (2 * m) / (1 / 3) := by gcongr
      _ = 3 * (2 * m) := by ring
  rw [hneg]
  have : m⁻¹ * (5 + Real.log (2 * N)) ≤ m⁻¹ * (5 + 3 * (2 * m)) := by gcongr
  have e : m⁻¹ * (5 + 3 * (2 * m)) = 5 * m⁻¹ + 6 := by field_simp; ring
  have h5 : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  nlinarith

theorem wtip_cell_bound (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce Cs : ℝ) (hCs : 0 ≤ Cs) :
    ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      ∀ d : ℝ, |d| ≤ 1 / 100 → ∀ n : ℕ, 2 ≤ n → n ≤ Nsplit P.toCutoffParams c → ∀ v : ℝ, AiryCell n v →
        (∀ k : ℕ, 1 ≤ k → -v ≠ airyZero k) →
        ‖Wtip P c d ((-v : ℝ) : ℂ)‖ ≤
          K * (n : ℝ) ^ (-(1 / 3) : ℝ) * ((v - |airyZero n|) ^ 2 + epsU P c n ^ 2) := by
  obtain ⟨K0, hK0, hK⟩ := wtip_near_site
  obtain ⟨B0, c1B, hB0, hBc⟩ := nearSite_B_bound P hν Ce
  obtain ⟨c1l, hc1l, hlam⟩ := lam_le_of_large (ε := 1) one_pos
  set S0 : ℝ := 4 * (55 * Cs + 40 * Cs ^ 2) with hS0
  refine ⟨K0 * Real.exp (4 * B0 + S0), max (max c1B c1l) 1, by positivity, le_max_right _ _,
    fun c hc hH hdisp d hd n hn hnN v hv hne => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcB, hcl⟩, hc1⟩ := hc
  have hc0 : 0 < c := by linarith
  have hl1 : lam c ≤ 1 := hlam c hcl
  have hl0 : 0 < lam c := lam_pos7 hc0
  set N := Nsplit P.toCutoffParams c with hN
  have hN1 : 1 ≤ N := by omega
  have hD : 0 ≤ Cs * lam c := by positivity
  obtain ⟨hsum, hle⟩ := pt_defect_le (u := uSite P.toCutoffParams c) hD hN1 hn hnN
    (fun k _ hk => by unfold uSite; exact if_pos hk) (fun k hk => hdisp k (by omega)) hv
  have hX := nearS_nlog_le hN1
  have hX0 : 0 ≤ (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) := by
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have h1 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have h2 := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ N) (-(1 / 3) : ℝ)
    positivity
  have hS : ∑' k, defectPt (uSite P.toCutoffParams c) (-v) k ≤ S0 := by
    refine hle.trans ?_
    set X := (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) with hXdef
    have e : 5 * (Cs * lam c) * (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) = 5 * (Cs * lam c) * X := by
      rw [hXdef]; ring
    rw [e, hS0]
    have h1 : Cs * lam c ≤ Cs := by nlinarith only [hl1, hCs]
    have h2 : (Cs * lam c) ^ 2 ≤ Cs ^ 2 := by
      have := mul_le_mul h1 h1 hD hCs
      nlinarith only [this]
    have h3 : 5 * (Cs * lam c) * X ≤ 5 * Cs * 11 := by
      have := mul_le_mul (by nlinarith only [h1] : 5 * (Cs * lam c) ≤ 5 * Cs) hX hX0 (by positivity)
      nlinarith only [this]
    nlinarith only [h3, h2]
  have hL : ∀ k : ℕ, 2 * N < k → epsU P c k = 0 := fun k hk => by
    unfold epsU; rw [if_neg]; omega
  have hBd := hBc c hcB hH n (2 * N) (by omega) (by omega)
  have hW := hK P c d hd hn (by omega : n ≤ 2 * N) hL hv hne hsum hS hBd
  refine hW.trans (le_of_eq ?_)
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.wtip_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_cell_bound

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem wtip_cell_boundOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce Cs : ℝ) (hCs : 0 ≤ Cs) :
    ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      ∀ d : ℝ, |d| ≤ 1 / 100 → ∀ n : ℕ, 2 ≤ n → n ≤ Nsplit P.toCutoffParams c → ∀ v : ℝ, AiryCell n v →
        (∀ k : ℕ, 1 ≤ k → -v ≠ airyZero k) →
        ‖UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)‖ ≤
          K * (n : ℝ) ^ (-(1 / 3) : ℝ) * ((v - |airyZero n|) ^ 2 + UpperE8.epsUOf D P c n ^ 2) := by
  obtain ⟨K0, hK0, hK⟩ := wtip_near_siteOf D
  obtain ⟨B0, c1B, hB0, hBc⟩ := nearSite_B_boundOf D P hν Ce
  obtain ⟨c1l, hc1l, hlam⟩ := lam_le_of_large (ε := 1) one_pos
  set S0 : ℝ := 4 * (55 * Cs + 40 * Cs ^ 2) with hS0
  refine ⟨K0 * Real.exp (4 * B0 + S0), max (max c1B c1l) 1, by positivity, le_max_right _ _,
    fun c hc hH hdisp d hd n hn hnN v hv hne => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcB, hcl⟩, hc1⟩ := hc
  have hc0 : 0 < c := by linarith
  have hl1 : lam c ≤ 1 := hlam c hcl
  have hl0 : 0 < lam c := lam_pos7 hc0
  set N := Nsplit P.toCutoffParams c with hN
  have hN1 : 1 ≤ N := by omega
  have hD : 0 ≤ Cs * lam c := by positivity
  obtain ⟨hsum, hle⟩ := pt_defect_le (u := UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c) hD hN1 hn hnN
    (fun k _ hk => by unfold UpperE8.uSiteOf; exact if_pos hk) (fun k hk => hdisp k (by omega)) hv
  have hX := nearS_nlog_le hN1
  have hX0 : 0 ≤ (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) := by
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have h1 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have h2 := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ N) (-(1 / 3) : ℝ)
    positivity
  have hS : ∑' k, defectPt (UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c) (-v) k ≤ S0 := by
    refine hle.trans ?_
    set X := (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) with hXdef
    have e : 5 * (Cs * lam c) * (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) = 5 * (Cs * lam c) * X := by
      rw [hXdef]; ring
    rw [e, hS0]
    have h1 : Cs * lam c ≤ Cs := by nlinarith only [hl1, hCs]
    have h2 : (Cs * lam c) ^ 2 ≤ Cs ^ 2 := by
      have := mul_le_mul h1 h1 hD hCs
      nlinarith only [this]
    have h3 : 5 * (Cs * lam c) * X ≤ 5 * Cs * 11 := by
      have := mul_le_mul (by nlinarith only [h1] : 5 * (Cs * lam c) ≤ 5 * Cs) hX hX0 (by positivity)
      nlinarith only [this]
    nlinarith only [h3, h2]
  have hL : ∀ k : ℕ, 2 * N < k → UpperE8.epsUOf D P c k = 0 := fun k hk => by
    unfold UpperE8.epsUOf; rw [if_neg]; omega
  have hBd := hBc c hcB hH n (2 * N) (by omega) (by omega)
  have hW := hK P c d hd hn (by omega : n ≤ 2 * N) hL hv hne hsum hS hBd
  refine hW.trans (le_of_eq ?_)
  ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.wtip_cell_boundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_cell_boundOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
