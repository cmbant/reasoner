module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Eb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Exp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Low
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Skeleton

/-!
# FIVE-U package E8, part 56: the factor `Υ` of the mid-band height is `WOn` (step C5.2d, step 3)

`upsilon_wOn`: for `ν_0` small there are `a_0, K, c_1` (`K, a_0` depend on `P` only through the cutoff constants) such that for `c ≥ c_1` the real-index
`Υ(a) = gt(a) · exp(|a_1| λ/(κ τ(χ̃_a)) - ε_tip(χ̃_a))` is `WOn (3 N_split)` (`gt` the regular positive extension of `1 - |a_1|/(κ s(a))` below `2 a_0`,
`wOn_extend_below`), and equals the design's `Upsilon c (χ̃_k) k` at every integer `2 a_0 ≤ k ≤ 3N` (`tip_exponent_eq`, `airySite_nodes`).
Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1 UpperE6 FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

theorem upsilonOf_wOn (D : OuterStrip.OuterTipDatum) :
    ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∃ U : ℝ → ℝ, WOn (3 * (Nsplit P c : ℝ)) U K ∧
      ∀ k : ℕ, 2 * a0 ≤ (k : ℝ) → (k : ℝ) ≤ 3 * (Nsplit P c : ℝ) → U k = Upsilon c (chiTildeOf D P c k) k := by
  obtain ⟨Ce, hCe, hEps⟩ := epsTip_wOn (r := 1) one_pos
  obtain ⟨Ct, hCt, hTau⟩ := tauInv_wOn
  obtain ⟨a0, Kg, ha0, hKg, hgt⟩ := upsFactor_wOn
  have hk := kTip_pos
  refine ⟨a0, ha0, min (kTip / 16) (kTip / 3 * (2 / 5 : ℝ) ^ (3 / 2 : ℝ)), lt_min (by positivity) (by positivity), fun P hν => ?_⟩
  have hν16 : P.ν0 ≤ kTip / 16 := hν.trans (min_le_left _ _)
  have hν0 := P.ν0_pos
  have hνr : 5 / 2 * (3 * P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ 1 := by
    have h1 : 3 * P.ν0 / kTip ≤ (2 / 5 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hk]
      have := hν.trans (min_le_right _ _)
      nlinarith only [this, hk]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    linarith only [h2]
  obtain ⟨c1w, hc1w, hw⟩ := chiTildeOf_window D P hν16
  obtain ⟨c1m, hc1m, hm⟩ := chiTildeOf_mono D P (by linarith)
  obtain ⟨K, c1c, hK, hc1c, hc⟩ := chiTildeOf_comp D P (by linarith)
  obtain ⟨M, c1b, hM, hc1b, hbd⟩ := expo_boundOf D P (by linarith)
  have hκ := kappaComb_pos
  have ha1 : 0 < |airyZero 1| := abs_pos.2 (airyZero_neg 1).ne
  refine ⟨Kg + (2 * (max (Ce * K + Ce * K ^ 2 + Ce * K) (Ct * K + Ct * K ^ 2 + Ct * K)) * M +
      (2 * (max (Ce * K + Ce * K ^ 2 + Ce * K) (Ct * K + Ct * K ^ 2 + Ct * K)) * M) ^ 2) +
    2 * Kg * (2 * (max (Ce * K + Ce * K ^ 2 + Ce * K) (Ct * K + Ct * K ^ 2 + Ct * K)) * M +
      (2 * (max (Ce * K + Ce * K ^ 2 + Ce * K) (Ct * K + Ct * K ^ 2 + Ct * K)) * M) ^ 2), max (max (max c1w c1m) (max c1c c1b))
    (2 * a0 / P.ν0 + 2 / P.ν0), ?_, ?_, fun c hcc => ?_⟩
  · positivity
  · exact le_trans hc1w (le_trans ((le_max_left _ _).trans (le_max_left _ _)) (le_max_left _ _))
  simp only [max_le_iff] at hcc
  obtain ⟨⟨⟨hcw, hcm⟩, hcc1, hcb⟩, hcN⟩ := hcc
  have hc0 : 0 < c := by
    have : 0 < 2 * a0 / P.ν0 := by positivity
    have : 0 < 2 / P.ν0 := by positivity
    linarith
  have hcN2 : 2 / P.ν0 ≤ c := by
    have : 0 < 2 * a0 / P.ν0 := by positivity
    linarith
  have hNge := nsplit_ge P hcN2
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  set N : ℝ := (Nsplit P c : ℝ) with hN
  have ha0N : a0 ≤ 3 * N := by
    have h1 : 2 * a0 / P.ν0 ≤ c := by linarith [show 0 < 2 / P.ν0 by positivity]
    rw [div_le_iff₀ hν0] at h1
    nlinarith only [hNge.2, h1, hν0, ha0]
  have h3c : 3 * N ≤ kTip / 4 * c := by nlinarith only [hNle, mul_nonneg (sub_nonneg.2 hν16) hc0.le, hk, hc0]
  obtain ⟨hmono, hxi⟩ := hm c hcm
  set u1 := chiTildeOf D P c 1 - xiStar with hu1
  have hu1p : 0 < u1 := sub_pos.2 (hxi 1 le_rfl)
  have hrange : ∀ a : ℝ, 1 ≤ a → a ≤ 3 * N → 1 / (1 / u1) ≤ chiTildeOf D P c a - xiStar ∧ chiTildeOf D P c a - xiStar ≤ 1 := fun a ha haN =>
    ⟨by rw [one_div_one_div]; exact sub_le_sub_right (hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ha) ha) _,
      (hw c hcw a ha haN).trans hνr⟩
  have hBpos : 0 < 1 / u1 := by positivity
  have hfs := hEps c hc0 (1 / u1)
  have hgs := (hTau 1 one_pos le_rfl (1 / u1)).const_mul (|airyZero 1| * lam c / kappaComb)
    (by have : 0 < lam c := by unfold lam lambdaComb; positivity
        positivity)
  have hfc := (hc c hcc1 (3 * N) (1 / u1) 1 Ce _ one_pos hBpos hfs (fun a ha haN => hrange a ha haN))
  have hgc := (hc c hcc1 (3 * N) (1 / u1) 1 Ct _ one_pos hBpos hgs (fun a ha haN => hrange a ha haN))
  have hlam : 0 < lam c := by unfold lam lambdaComb; positivity
  have hfc' : WOn (3 * N) (fun a => epsTip c (chiTildeOf D P c a)) (Ce * K + Ce * K ^ 2 + Ce * K) := by
    refine hfc.congr_pos fun a _ => ?_
    simp only [div_div_cancel₀ one_ne_zero, add_sub_cancel]
  have hgc' : WOn (3 * N) (fun a => |airyZero 1| * lam c / kappaComb * (langerTau (chiTildeOf D P c a))⁻¹)
      (Ct * K + Ct * K ^ 2 + Ct * K) := by
    refine hgc.congr_pos fun a _ => ?_
    simp only [div_div_cancel₀ one_ne_zero, add_sub_cancel]
  set Cm := max (Ce * K + Ce * K ^ 2 + Ce * K) (Ct * K + Ct * K ^ 2 + Ct * K) with hCm
  have hf2 : WOn (3 * N) _ Cm := hfc'.mono (le_max_left _ _)
  have hg2 : WOn (3 * N) _ Cm := hgc'.mono (le_max_right _ _)
  have hMb : ∀ a : ℝ, 1 ≤ a → a ≤ 3 * N → epsTip c (chiTildeOf D P c a) ≤ M ∧
      |airyZero 1| * lam c / kappaComb * (langerTau (chiTildeOf D P c a))⁻¹ ≤ M := fun a ha haN => by
    obtain ⟨h1, h2⟩ := hbd c hcb a ha (haN.trans h3c) (hrange a ha haN).2
    refine ⟨h1, ?_⟩
    rw [show |airyZero 1| * lam c / kappaComb * (langerTau (chiTildeOf D P c a))⁻¹ =
      |airyZero 1| * lam c / (kappaComb * langerTau (chiTildeOf D P c a)) by field_simp]
    exact h2
  have hexp := WOn.exp_sub hM hf2 hg2 hMb
  obtain ⟨gt, hgtW, hgtE⟩ := hgt (3 * N) ha0N
  refine ⟨fun a => gt a * Real.exp (|airyZero 1| * lam c / kappaComb * (langerTau (chiTildeOf D P c a))⁻¹ -
    epsTip c (chiTildeOf D P c a)), hgtW.mul hexp, fun k hk2 hkN => ?_⟩
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hkx : xiStar < chiTildeOf D P c k := hxi k (by exact_mod_cast hk1)
  have htip := tip_exponent_eq hc0 hkx
  show gt k * _ = _
  rw [hgtE k hk2]
  unfold Upsilon
  have hs1 := airySite_nodes (k := 1) le_rfl
  simp only [Nat.cast_one] at hs1
  rw [airySite_nodes hk1, hs1]
  have e1 : (1 - |airyZero 1| / kappaComb / (|airyZero k| / kappaComb)) = 1 - |airyZero 1| / |airyZero k| := by
    field_simp
  have e2 : |airyZero 1| * lam c / kappaComb * (langerTau (chiTildeOf D P c k))⁻¹ - epsTip c (chiTildeOf D P c k) =
      |airyZero 1| * lam c / kappaComb * deriv (fun y => langerK (chiTildeOf D P c k) y) xiStar := by
    have : |airyZero 1| * lam c / (kappaComb * langerTau (chiTildeOf D P c k)) =
      |airyZero 1| * lam c / kappaComb * (langerTau (chiTildeOf D P c k))⁻¹ := by field_simp
    linarith only [htip, this]
  rw [e1, e2]

theorem upsilon_wOn : ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∃ U : ℝ → ℝ, WOn (3 * (Nsplit P c : ℝ)) U K ∧
      ∀ k : ℕ, 2 * a0 ≤ (k : ℝ) → (k : ℝ) ≤ 3 * (Nsplit P c : ℝ) → U k = Upsilon c (chiTilde P c k) k := by
  obtain ⟨a0, ha0, νs, hνs, h⟩ := upsilonOf_wOn OuterStrip.virasoroOuterTipDatum
  refine ⟨a0, ha0, νs, hνs, fun P hν => ?_⟩
  obtain ⟨K, c1, hK, hc1, hc⟩ := h P hν
  refine ⟨K, c1, hK, hc1, fun c hcc => ?_⟩
  obtain ⟨U, hU, hUk⟩ := hc c hcc
  have hfun := UpperE6.chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  exact ⟨U, hU, fun k hk2 hkN => by simpa only [hfun] using hUk k hk2 hkN⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.upsilon_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upsilon_wOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
