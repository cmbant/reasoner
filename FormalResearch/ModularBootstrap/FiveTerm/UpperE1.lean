module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Ray3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Height
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Summable
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tau

/-!
# FIVE-U package E1: the assembly (Lemma C11 (1), `cts:upper-design`)

`e1_of_hyps : E1TaperDeriv → E1MiddleBand → E1` assembles `E1` from the proved pieces
(`quantile_clauses`, `first_site_slope`, `ray_bounds`, `ray_third`, `sigmaHat_spacing`, `sigmaHat_site_error`, `taper_zeroth`,
`chi_sum`, `chi1_spec`, `heights_low`, `heights_high`, `eps_of_eta`, `summable_chiTilde`) and two explicit hypotheses, which are
exactly the parts of `E1` not yet proved in Lean:

* `E1TaperDeriv`: the first, second and third derivative clauses of the taper `χ̃` (the `j = 1, 2, 3` versions of
  `taper_zeroth`);
* `E1MiddleBand`: the pair heights `n_0 < k ≤ N_split` (the `CsubUp` bound near the tip, an `E0`/`E4` input).

Class: proved under the two explicit hypotheses.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- **Taper derivative clauses** (`E1`, ninth conjunct, orders `1, 2, 3`), uniformly in `P_0` with `ν_0 ≤ k_tip/10`.
Class: open (hypothesis). -/
def E1TaperDeriv : Prop :=
  ∀ P0 : CutoffParams, P0.ν0 ≤ kTip / 10 → ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) →
      0 ≤ deriv (chiTilde P0 c) a ∧
      |deriv (chiTilde P0 c) a / deriv (chiSh P0 c) a - 1| ≤
          C * (a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ)) ∧
      |deriv (deriv (chiTilde P0 c)) a| ≤ C * deriv (chiTilde P0 c) a / a ∧
      |deriv (deriv (deriv (chiTilde P0 c))) a| ≤ C * deriv (chiTilde P0 c) a / a ^ 2

/-- **Middle-band heights** (`E1`, twelfth and thirteenth conjuncts for `n_0 < k ≤ N_split`): the parameter range, the
constant `C` (before `P`, depending on the cutoff parameters only) and the threshold `c_1` (after `P`).  Class: open
(hypothesis). -/
def E1MiddleBand : Prop :=
  ∃ νM : ℝ, 0 < νM ∧ ∃ KminM : ℝ → ℝ, ∃ CIlinM : ℝ, ∃ n0minM : ℕ,
    ∀ P0 : CutoffParams, P0.ν0 ≤ νM → KminM P0.ν0 ≤ P0.Kδ → ∃ C : ℝ, 1 ≤ C ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → 2 * P.Cbuf + CIlinM ≤ P.CI → n0minM ≤ P.n0 →
        ∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, P.n0 < k → k ≤ Nsplit P0 c →
          0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ eta P c k ^ 2 ≤ C * lam c * (k : ℝ) ^ (2 / 3 : ℝ)

/-- `|d| ≤ D c^{-4/3} log c` forces `|d| ≤ 1/100` for large `c`. -/
lemma d_small (D : ℝ) : ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ,
    |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c → |d| ≤ 1 / 100 := by
  refine ⟨max 1 (300 * |D| + 1), le_max_left _ _, fun c hc d hd => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc3 : 300 * |D| + 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hl := Real.log_le_rpow_div hc0.le (by norm_num : (0 : ℝ) < 1 / 3)
  have hl0 : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hp : c ^ (-(4 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = c⁻¹ := by
    rw [← Real.rpow_add hc0, show (-(4 / 3) : ℝ) + 1 / 3 = -1 by norm_num, Real.rpow_neg_one]
  have hp0 : 0 ≤ c ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  have h1 : D * c ^ (-(4 / 3) : ℝ) * Real.log c ≤ |D| * (c ^ (-(4 / 3) : ℝ) * (c ^ (1 / 3 : ℝ) / (1 / 3))) := by
    calc D * c ^ (-(4 / 3) : ℝ) * Real.log c ≤ |D| * c ^ (-(4 / 3) : ℝ) * Real.log c :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self D) hp0) hl0
      _ = |D| * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hp0) (abs_nonneg D)
  have h2 : |D| * (c ^ (-(4 / 3) : ℝ) * (c ^ (1 / 3 : ℝ) / (1 / 3))) = 3 * |D| / c := by
    rw [← mul_div_assoc, hp]
    field_simp
  have h3 : 3 * |D| / c ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hc0 (by norm_num)]
    nlinarith only [hc3, abs_nonneg D]
  linarith only [hd, h1, h2, h3]


/-- **`E1`, assembled** (Lemma C11 (1)): `E1` follows from the proved pieces and the two explicit hypotheses
`E1TaperDeriv` (taper derivative clauses) and `E1MiddleBand` (heights for `n_0 < k ≤ N_split`).
Class: proved under explicit hypotheses. -/
theorem e1_of_hyps (hT : E1TaperDeriv) (hM : E1MiddleBand) : E1 := by
  obtain ⟨νM, hνM, KminM, CIlinM, n0minM, hM⟩ := hM
  have hk := kTip_pos
  refine ⟨1, one_pos, fun rs hrs hrs1 => ?_⟩
  refine ⟨⟨min (kTip / 10) νM, KminM, CIlinM, n0minM⟩, lt_min (by positivity) hνM, fun P0 hP0 => ?_⟩
  obtain ⟨hν1, hK1⟩ := hP0
  have hν : P0.ν0 ≤ kTip / 10 := hν1.trans (min_le_left _ _)
  have hν' : P0.ν0 ≤ νM := hν1.trans (min_le_right _ _)
  -- the P0-level pieces
  obtain ⟨c1q, hc1q, hq⟩ := quantile_clauses P0
  obtain ⟨C6, hC6, c1f, hc1f, hf⟩ := first_site_slope P0
  obtain ⟨rx, hrx, c1x, hc1x, hx⟩ := xsplit_ge P0 hν
  obtain ⟨C7, hC7, c17, hc17, h7⟩ := ray_bounds P0 hrx
  obtain ⟨C8, hC8, c18, hc18, h8⟩ := ray_third P0 hrx
  obtain ⟨c1sp, hc1sp, hsp⟩ := sigmaHat_spacing P0
  obtain ⟨Cse, hCse, c1se, hc1se, hse⟩ := sigmaHat_site_error P0
  obtain ⟨Ct, hCt, c1t, hc1t, ht⟩ := taper_zeroth P0 hν
  obtain ⟨Cd, hCd, c1d, hc1d, hd⟩ := hT P0 hν
  obtain ⟨Cs, hCs, c1cs, hc1cs, hcs⟩ := chi_sum P0 hν
  obtain ⟨c1c, hc1c, hch⟩ := chi1_spec P0
  obtain ⟨c1sm, hc1sm, hsm⟩ := summable_chiTilde P0 hν
  obtain ⟨Kr, hKr, hHigh⟩ := heights_high
  obtain ⟨CM, hCM, hMP⟩ := hM P0 hν' hK1
  refine ⟨16 + C6 + C7 + C8 + Cse + Ct + Cd + Cs + Kr + CM + 12 + 10, by linarith, ?_⟩
  set C : ℝ := 16 + C6 + C7 + C8 + Cse + Ct + Cd + Cs + Kr + CM + 12 + 10 with hCdef
  have hC16 : 16 ≤ C := by linarith
  have hC12 : 12 ≤ C := by linarith
  have hC10 : 10 ≤ C := by linarith
  have hC0 : 0 < C := by linarith
  intro P hP hok D hD
  subst hP
  obtain ⟨⟨-, -⟩, hCI, hn0⟩ := hok
  obtain ⟨c1M, hM'⟩ := hMP P rfl hCI hn0
  obtain ⟨c1lo, hc1lo, hlo⟩ := heights_low P
  obtain ⟨c1hi, hc1hi, hhi⟩ := hHigh P
  obtain ⟨c1e, hc1e, heps⟩ := eps_of_eta P
  obtain ⟨c1D, hc1D, hdD⟩ := d_small D
  refine ⟨c1q + c1f + c1x + c17 + c18 + c1sp + c1se + c1t + c1d + c1cs + c1c + c1sm + |c1M| + c1lo + c1hi + c1e + c1D,
    fun c hc d hdd => ?_⟩
  have hM0 := abs_nonneg c1M
  have hM1 := le_abs_self c1M
  have hcq : c1q ≤ c := by linarith
  have hcf : c1f ≤ c := by linarith
  have hcx : c1x ≤ c := by linarith
  have hc7 : c17 ≤ c := by linarith
  have hc8 : c18 ≤ c := by linarith
  have hcsp : c1sp ≤ c := by linarith
  have hcse : c1se ≤ c := by linarith
  have hct : c1t ≤ c := by linarith
  have hcd : c1d ≤ c := by linarith
  have hccs : c1cs ≤ c := by linarith
  have hcc : c1c ≤ c := by linarith
  have hcsm : c1sm ≤ c := by linarith
  have hcM : c1M ≤ c := by linarith
  have hclo : c1lo ≤ c := by linarith
  have hchi : c1hi ≤ c := by linarith
  have hce : c1e ≤ c := by linarith
  have hcD : c1D ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 ≤ lam c := by unfold lam lambdaComb; positivity
  have hd100 := hdD c hcD d hdd
  dsimp only
  have hKey : ∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 := by
    intro k hk2
    by_cases h1 : k ≤ P.n0
    · exact ⟨(hlo c hclo k hk2 h1).1, (hlo c hclo k hk2 h1).2.1⟩
    · by_cases h2 : k ≤ Nsplit P.toCutoffParams c
      · exact ⟨(hM' c hcM k (not_le.mp h1) h2).1, (hM' c hcM k (not_le.mp h1) h2).2.1⟩
      · exact ⟨(hhi c hchi k (not_le.mp h2)).1, (hhi c hchi k (not_le.mp h2)).2.1⟩
  have hBig : ∀ k : ℕ, P.n0 < k → eta P c k ^ 2 ≤ C * lam c * (k : ℝ) ^ (2 / 3 : ℝ) := by
    intro k hk
    have hp : 0 ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg k) _
    by_cases h2 : k ≤ Nsplit P.toCutoffParams c
    · exact (hM' c hcM k hk h2).2.2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hlam0) hp)
    · exact (hhi c hchi k (not_le.mp h2)).2.2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hlam0) hp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq c hcq a ha
    have ha0 : 0 < a := by linarith
    refine ⟨h1, h2, ?_, h4.trans hC16, ?_, ?_⟩
    · exact (inv_anti₀ (by norm_num) hC16).trans h3
    · exact h5.trans (div_le_div_of_nonneg_right hC16 ha0.le)
    · exact h6.trans (div_le_div_of_nonneg_right hC16 ha0.le)
  · exact (hf c hcf).trans (mul_le_mul_of_nonneg_right (by linarith) hlam0)
  · intro x hxs
    have hxr : xiStar + rx ≤ x := (hx c hcx).trans hxs
    obtain ⟨b1, b2, b3⟩ := h7 c hc7 x hxr
    obtain ⟨-, b4⟩ := h8 c hc8 x hxr
    have hx0 : 0 < 1 + x := by have := xiStar_pos; linarith
    have hcx0 : 0 ≤ c * (1 + x) := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (inv_anti₀ (lt_of_lt_of_le one_pos hC7) (by linarith : C7 ≤ C)) hcx0).trans b1
    · exact b2.trans (mul_le_mul_of_nonneg_right (by linarith) hcx0)
    · exact b3.trans (mul_le_mul_of_nonneg_right (by linarith) hc0.le)
    · exact b4.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hc0.le) hx0.le)
  · intro k hk1 hk4
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    obtain ⟨s1, s2⟩ := hsp c hcsp k hk1
    obtain ⟨-, s3⟩ := hse c hcse (k : ℝ) hk1'
    have hp0 : 0 ≤ (k : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg k) _
    have hp1 : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
    have hp2 : 0 ≤ (k : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg k) _
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hC12) hp0).trans s1
    · exact s2.trans (mul_le_mul_of_nonneg_right hC12 hp0)
    · exact s3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp1) hp2)
  · intro a ha ha2
    have ha0 : 0 < a := by linarith
    obtain ⟨d0, d1, d2, d3⟩ := hd c hcd a ha ha2
    have t0 := ht c hct a ha ha2
    have hS : 0 ≤ a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) := by positivity
    have hS' : 0 ≤ a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact t0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hlam0) hS)
    · exact d1.trans (mul_le_mul_of_nonneg_right (by linarith) hS')
    · exact d2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) d0) ha0.le)
    · exact d3.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) d0) (by positivity))
  · exact (hcs c hccs d hd100).trans (mul_le_mul_of_nonneg_right (by linarith) hlam0)
  · exact (hch c hcc d hd100).1
  · exact (hch c hcc d hd100).2
  · intro k hk2
    have hk1 : 1 ≤ k := by omega
    obtain ⟨hk3, hk4⟩ := hKey k hk2
    obtain ⟨e1, e2, e3⟩ := heps c hce k hk1 hk4.le
    exact ⟨hk3, hk4, e1, e2, e3.trans (mul_le_mul_of_nonneg_right (by linarith) hlam0)⟩
  · intro k hk _
    exact hBig k hk
  · intro k hk2 hkn
    exact (hlo c hclo k hk2 hkn).2.2
  · exact hsm c hcsm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.e1_of_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e1_of_hyps

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
