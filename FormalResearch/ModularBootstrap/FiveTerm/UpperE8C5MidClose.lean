module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Lower
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HeightUp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Weight

/-!
# FIVE-U package E8, part 67: the mid-band heights are `c⁻¹ log c`-close to the comparison heights (join input)

`mid_close`: for `ν_0` small, `K_δ ≥ K_min(ν_0)`, `C_I ≥ 2C_buf + 8` and `c` large (depending on `P`), for every integer `N_split < 2k`, `k ≤ N_split`:
`|η_k² - η♯_k²| ≤ C c⁻¹ log c` (`η♯_k = etaSharp P c k`, the height of `coshm1II` at `χ̃_k`), from the two-sided closeness
`0 ≤ coshm1 - coshm1II ≤ C c⁻¹ log c` (`coshm1_ge_II`, `coshm1_le_II`) and the `1/(2π²)`-Lipschitz bound `arcosh_sq_lip`
(no lower bound on the heights is used).  At the single index `k = N_split` also `η♯² ≤ η² ≤ 2 η♯²` and `η♯ > 0`
(`coshm1II_lower`; the lower bound on `χ̃_N - ξ_*` is `chiTilde_eps_lower`), which bounds the log-ratio of the two weights on the
join region.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1 UpperE6 OuterStrip FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Comb

/-- `c⁻¹ log c ≤ ε` for `c` large. -/
lemma ell_le_eps {ε : ℝ} (hε : 0 < ε) : ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → c ^ (-1 : ℝ) * Real.log c ≤ ε := by
  obtain ⟨c0, hc0, h⟩ := exists_rpow_neg_le (p := 1 / 3) (ε := min 1 (ε / 3)) (by norm_num) (lt_min one_pos (by positivity))
  refine ⟨c0, hc0, fun c hc => ?_⟩
  have hc0' : 0 < c := by linarith
  have hz := h c hc
  have hz1 : c ^ (-(1 / 3) : ℝ) ≤ 1 := hz.trans (min_le_left _ _)
  have hz3 : c ^ (-(1 / 3) : ℝ) ≤ ε / 3 := hz.trans (min_le_right _ _)
  have hl := log_zc_le hc0'
  have e1 : c ^ (-1 : ℝ) = (c ^ (-(1 / 3) : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0'.le]; norm_num
  have hzp : 0 < c ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hc0' _
  rw [e1]
  set z := c ^ (-(1 / 3) : ℝ)
  have : z ^ 3 * Real.log c = z * (Real.log c * z ^ 2) := by ring
  rw [this]
  calc z * (Real.log c * z ^ 2) ≤ z * (3 * z) := mul_le_mul_of_nonneg_left hl hzp.le
    _ = 3 * z * z := by ring
    _ ≤ ε := by nlinarith only [hz1, hz3, hzp]

/-- Lower bound `λ N^{2/3} ≥ (ν_0/(2 k_tip))^{2/3}` for `N = N_split`. -/
lemma lam_mul_pow_ge (P : CutoffParams) {c : ℝ} (hc : 2 / P.ν0 ≤ c) :
    (P.ν0 / (2 * kTip)) ^ (2 / 3 : ℝ) ≤ lam c * (Nsplit P c : ℝ) ^ (2 / 3 : ℝ) := by
  have hk := kTip_pos
  have hν := P.ν0_pos
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hN := (nsplit_ge P hc).2
  have h1 : (P.ν0 * c / 2) ^ (2 / 3 : ℝ) ≤ (Nsplit P c : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hN (by norm_num)
  have h2 : lam c * (P.ν0 * c / 2) ^ (2 / 3 : ℝ) = (P.ν0 / (2 * kTip)) ^ (2 / 3 : ℝ) := by
    unfold lam lambdaComb
    rw [Real.rpow_neg (by positivity)]
    rw [← div_eq_inv_mul, ← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [← h2]
  exact mul_le_mul_of_nonneg_left h1 (by unfold lam lambdaComb; positivity)

theorem mid_closeOf (D : OuterStrip.UpperDatum) :
    ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
    2 * P.Cbuf + 8 ≤ P.CI → ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
        0 < coshm1II P c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) ∧
          |etaOf D P c k ^ 2 - etaSharpOf D.toOuterTipDatum P c k ^ 2| ≤ C * (c ^ (-1 : ℝ) * Real.log c)) ∧
      (0 < etaSharpOf D.toOuterTipDatum P c (Nsplit P.toCutoffParams c : ℕ) ∧
        etaSharpOf D.toOuterTipDatum P c (Nsplit P.toCutoffParams c : ℕ) ^ 2 ≤ etaOf D P c (Nsplit P.toCutoffParams c) ^ 2 ∧
        etaOf D P c (Nsplit P.toCutoffParams c) ^ 2 ≤ 2 * etaSharpOf D.toOuterTipDatum P c (Nsplit P.toCutoffParams c : ℕ) ^ 2) := by
  obtain ⟨νL, hνL, KmL, hL⟩ := coshm1Of_le_II D
  obtain ⟨νG, hνG, KmG, hG⟩ := coshm1Of_ge_II D
  have hkt := kTip_pos
  refine ⟨min (min νL νG) (kTip / 10), lt_min (lt_min hνL hνG) (by positivity), fun ν => max (KmL ν) (KmG ν),
    fun P hν hK hCI => ?_⟩
  have hνLG : P.ν0 ≤ min νL νG := hν.trans (min_le_left _ _)
  have hν10 : P.ν0 ≤ kTip / 10 := hν.trans (min_le_right _ _)
  have hν0 := P.ν0_pos
  obtain ⟨C, c1L, hC, hc1L, hLc⟩ := hL P (hνLG.trans (min_le_left _ _)) ((le_max_left _ _).trans hK) hCI
  obtain ⟨c1G, hc1G, hGc⟩ := hG P (hνLG.trans (min_le_right _ _)) ((le_max_right _ _).trans hK) hCI
  obtain ⟨Kw, c1w, hKw, hc1w, hw⟩ := chiTildeOf_eps_lower D.toOuterTipDatum P.toCutoffParams hν10
  obtain ⟨B, Kw', hB, hKw', c1t, hc1t, htd⟩ := tilde_derivsOf D.toOuterTipDatum P.toCutoffParams hν10
  obtain ⟨KA, hKA, hepsT⟩ := epsTip_le
  set e0 : ℝ := (P.ν0 / (2 * kTip)) ^ (2 / 3 : ℝ) with he0
  have he00 : 0 < e0 := by positivity
  set ρ0 : ℝ := e0 / Kw with hρ0
  have hKw0 : 0 < Kw := by linarith
  have hρ00 : 0 < ρ0 := by positivity
  obtain ⟨y1, hy1, hy1c⟩ := coshm1II_lower hρ00
  obtain ⟨cl, hcl, hlam⟩ := lam_le_of_large (show 0 < ρ0 / KA by positivity)
  set g1 : ℝ := 2 * (y1 / (1 + y1)) / (4 * π ^ 2) with hg1
  have hg10 : 0 < g1 := by positivity
  obtain ⟨cell, hcell, hell⟩ := ell_le_eps (show 0 < g1 / (C + 1) by positivity)
  refine ⟨C, max (max (max c1L c1G) (max c1w c1t)) (max (max cl cell) (max (2 / P.ν0) ((8 * P.Kδ) ^ 2 + 1))), hC,
    le_trans hc1L ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcL, hcG⟩, hcw, hct⟩, ⟨hccl, hcell⟩, hcN, hc8⟩ := hc
  have hKp := P.Kδ_pos
  have hc1 : 1 < c := lt_of_lt_of_le (lt_add_of_pos_left 1 (by positivity)) hc8
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ4 := delta_le_quarter P.toCutoffParams hc8
  obtain ⟨t1, t2, t3, -, -, hav⟩ := htd c hct
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hxi : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) →
      xiStar < chiTildeOf D.toOuterTipDatum P.toCutoffParams c a := fun a ha ha2 => by
    have h1 : 0 < Kw' / c := div_pos (by linarith) hc0
    linarith [(hav a ha ha2).1]
  have hY : ∀ k : ℕ, Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
      0 < coshm1II P c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) ∧
        |etaOf D P c k ^ 2 - etaSharpOf D.toOuterTipDatum P c k ^ 2| ≤ C * (c ^ (-1 : ℝ) * Real.log c) := fun k hk2 hkN => by
    have hk1 : (1 : ℝ) ≤ k := by
      have h1 : 1 ≤ Nsplit P.toCutoffParams c := by exact_mod_cast hNge.1
      have : 1 ≤ k := by omega
      exact_mod_cast this
    have hkN' : (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by
      have : (k : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hkN
      linarith [hNge.1]
    have hYpos := (coshm1II_facts P hc1 (hxi k hk1 hkN') hδ0 hδ4).1
    have hge := hGc c hcG k hk2 hkN
    have hle := hLc c hcL k hk2 hkN
    have hX : 0 < coshm1Of D P c k := lt_of_lt_of_le hYpos hge
    refine ⟨hYpos, ?_⟩
    rw [etaOf_sq_eq D P c k hX]
    have hes : etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 =
        Real.arcosh (1 + coshm1II P c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k)) ^ 2 / (4 * π ^ 2) := by
      unfold etaSharpOf; rw [div_pow, mul_pow]; ring
    rw [hes, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * π ^ 2), div_le_iff₀ (by positivity)]
    have := arcosh_sq_lip hX hYpos
    rw [abs_of_nonneg (by linarith : 0 ≤ coshm1Of D P c k - coshm1II P c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k))] at this
    have hpi := Real.pi_gt_three
    have hCl : 0 ≤ C * (c ^ (-1 : ℝ) * Real.log c) := by
      have := Real.log_nonneg hc1.le
      have := Real.rpow_pos_of_pos hc0 (-1 : ℝ)
      positivity
    have hp2 : (2 : ℝ) ≤ 4 * π ^ 2 := by nlinarith only [hpi]
    have h2 := mul_le_mul_of_nonneg_left hp2 hCl
    linarith only [this, hle, h2]
  refine ⟨fun k hk2 hkN => hY k hk2 hkN, ?_⟩
  set N := Nsplit P.toCutoffParams c with hN
  have hN1 : (1 : ℝ) ≤ N := hNge.1
  have hN2 : N < 2 * N := by
    have : (1 : ℝ) ≤ N := hN1
    have : 1 ≤ N := by exact_mod_cast this
    omega
  obtain ⟨hYp, hdiff⟩ := hY N hN2 le_rfl
  have hgeN := hGc c hcG N hN2 le_rfl
  have hxN := hxi N hN1 (by linarith)
  have hNk : (N : ℝ) ≤ kTip / 4 * c := by
    have : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    nlinarith only [this, hν10, hc0]
  have hρN : ρ0 ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c N - xiStar := by
    rw [hρ0, div_le_iff₀ (by linarith : 0 < Kw)]
    have h1 := hw c hcw N hN1 hNk
    have h2 := lam_mul_pow_ge P.toCutoffParams hcN
    unfold epsA at h1
    nlinarith only [h1, h2, he0]
  have hxle : chiTildeOf D.toOuterTipDatum P.toCutoffParams c N ≤ xiStar + 1 := (hav N hN1 (by linarith)).2.1
  have heps : epsTip c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N) ≤ 1 := by
    have h1 := hepsT c hc0 _ hxN (by linarith)
    refine h1.trans ?_
    have h2 := hlam c hccl
    have h3 : KA * lam c / (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N - xiStar) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have e : KA * (ρ0 / KA) = ρ0 := by field_simp
      have := mul_le_mul_of_nonneg_left h2 hKA.le
      linarith only [this, e, hρN]
    exact h3
  have hYl := hy1c P c _ hc1 hδ0 hδ4 (by linarith) heps
  set Y := coshm1II P c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c N) with hYdef
  have hes : etaSharpOf D.toOuterTipDatum P c (N : ℝ) ^ 2 = Real.arcosh (1 + Y) ^ 2 / (4 * π ^ 2) := by
    unfold etaSharpOf; rw [div_pow, mul_pow]; ring
  have hlow : g1 ≤ etaSharpOf D.toOuterTipDatum P c (N : ℝ) ^ 2 := by
    rw [hes, hg1]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ (arcosh_sq_ge hYp)
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hYl, hy1]
  have hCℓ : C * (c ^ (-1 : ℝ) * Real.log c) ≤ g1 := by
    have h := hell c hcell
    rw [le_div_iff₀ (by positivity)] at h
    have hl0 : 0 ≤ c ^ (-1 : ℝ) * Real.log c := by
      have := Real.log_nonneg hc1.le
      have := Real.rpow_pos_of_pos hc0 (-1 : ℝ)
      positivity
    nlinarith only [h, hC, hl0]
  have hpos : 0 < etaSharpOf D.toOuterTipDatum P c (N : ℝ) := by
    unfold etaSharpOf
    exact div_pos (Real.arcosh_pos (by linarith)) (by positivity)
  have hd := abs_le.mp hdiff
  refine ⟨hpos, ?_, ?_⟩
  · have hX : 0 < coshm1Of D P c N := lt_of_lt_of_le hYp hgeN
    rw [etaOf_sq_eq D P c N hX, hes]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 := (Real.arcosh_le_arcosh (by linarith : (0 : ℝ) < 1 + Y) (by linarith : (0 : ℝ) < 1 + coshm1Of D P c N)).2
      (by linarith : 1 + Y ≤ 1 + coshm1Of D P c N)
    have h0 : 0 ≤ Real.arcosh (1 + Y) := (Real.arcosh_pos (by linarith)).le
    nlinarith only [h1, h0]
  · nlinarith only [hd.2, hCℓ, hlow]

theorem mid_close : ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
    2 * P.Cbuf + 8 ≤ P.CI → ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
        0 < coshm1II P c (chiTilde P.toCutoffParams c k) ∧
          |eta P c k ^ 2 - etaSharp P c k ^ 2| ≤ C * (c ^ (-1 : ℝ) * Real.log c)) ∧
      (0 < etaSharp P c (Nsplit P.toCutoffParams c : ℕ) ∧
        etaSharp P c (Nsplit P.toCutoffParams c : ℕ) ^ 2 ≤ eta P c (Nsplit P.toCutoffParams c) ^ 2 ∧
        eta P c (Nsplit P.toCutoffParams c) ^ 2 ≤ 2 * etaSharp P c (Nsplit P.toCutoffParams c : ℕ) ^ 2) := by
  obtain ⟨νL, hνL, KmL, hL⟩ := coshm1_le_II
  obtain ⟨νG, hνG, KmG, hG⟩ := coshm1_ge_II
  have hkt := kTip_pos
  refine ⟨min (min νL νG) (kTip / 10), lt_min (lt_min hνL hνG) (by positivity), fun ν => max (KmL ν) (KmG ν),
    fun P hν hK hCI => ?_⟩
  have hνLG : P.ν0 ≤ min νL νG := hν.trans (min_le_left _ _)
  have hν10 : P.ν0 ≤ kTip / 10 := hν.trans (min_le_right _ _)
  have hν0 := P.ν0_pos
  obtain ⟨C, c1L, hC, hc1L, hLc⟩ := hL P (hνLG.trans (min_le_left _ _)) ((le_max_left _ _).trans hK) hCI
  obtain ⟨c1G, hc1G, hGc⟩ := hG P (hνLG.trans (min_le_right _ _)) ((le_max_right _ _).trans hK) hCI
  obtain ⟨Kw, c1w, hKw, hc1w, hw⟩ := chiTilde_eps_lower P.toCutoffParams hν10
  obtain ⟨B, Kw', hB, hKw', c1t, hc1t, htd⟩ := tilde_derivs P.toCutoffParams hν10
  obtain ⟨KA, hKA, hepsT⟩ := epsTip_le
  set e0 : ℝ := (P.ν0 / (2 * kTip)) ^ (2 / 3 : ℝ) with he0
  have he00 : 0 < e0 := by positivity
  set ρ0 : ℝ := e0 / Kw with hρ0
  have hKw0 : 0 < Kw := by linarith
  have hρ00 : 0 < ρ0 := by positivity
  obtain ⟨y1, hy1, hy1c⟩ := coshm1II_lower hρ00
  obtain ⟨cl, hcl, hlam⟩ := lam_le_of_large (show 0 < ρ0 / KA by positivity)
  set g1 : ℝ := 2 * (y1 / (1 + y1)) / (4 * π ^ 2) with hg1
  have hg10 : 0 < g1 := by positivity
  obtain ⟨cell, hcell, hell⟩ := ell_le_eps (show 0 < g1 / (C + 1) by positivity)
  refine ⟨C, max (max (max c1L c1G) (max c1w c1t)) (max (max cl cell) (max (2 / P.ν0) ((8 * P.Kδ) ^ 2 + 1))), hC,
    le_trans hc1L ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcL, hcG⟩, hcw, hct⟩, ⟨hccl, hcell⟩, hcN, hc8⟩ := hc
  have hKp := P.Kδ_pos
  have hc1 : 1 < c := lt_of_lt_of_le (lt_add_of_pos_left 1 (by positivity)) hc8
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ4 := delta_le_quarter P.toCutoffParams hc8
  obtain ⟨t1, t2, t3, -, -, hav⟩ := htd c hct
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hxi : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) → xiStar < chiTilde P.toCutoffParams c a := fun a ha ha2 => by
    have h1 : 0 < Kw' / c := div_pos (by linarith) hc0
    linarith [(hav a ha ha2).1]
  have hY : ∀ k : ℕ, Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
      0 < coshm1II P c (chiTilde P.toCutoffParams c k) ∧
        |eta P c k ^ 2 - etaSharp P c k ^ 2| ≤ C * (c ^ (-1 : ℝ) * Real.log c) := fun k hk2 hkN => by
    have hk1 : (1 : ℝ) ≤ k := by
      have h1 : 1 ≤ Nsplit P.toCutoffParams c := by exact_mod_cast hNge.1
      have : 1 ≤ k := by omega
      exact_mod_cast this
    have hkN' : (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by
      have : (k : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hkN
      linarith [hNge.1]
    have hYpos := (coshm1II_facts P hc1 (hxi k hk1 hkN') hδ0 hδ4).1
    have hge := hGc c hcG k hk2 hkN
    have hle := hLc c hcL k hk2 hkN
    have hX : 0 < coshm1 P c k := lt_of_lt_of_le hYpos hge
    refine ⟨hYpos, ?_⟩
    rw [eta_sq_eq P c k hX]
    have hes : etaSharp P c (k : ℝ) ^ 2 = Real.arcosh (1 + coshm1II P c (chiTilde P.toCutoffParams c k)) ^ 2 / (4 * π ^ 2) := by
      unfold etaSharp; rw [div_pow, mul_pow]; ring
    rw [hes, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * π ^ 2), div_le_iff₀ (by positivity)]
    have := arcosh_sq_lip hX hYpos
    rw [abs_of_nonneg (by linarith : 0 ≤ coshm1 P c k - coshm1II P c (chiTilde P.toCutoffParams c k))] at this
    have hpi := Real.pi_gt_three
    have hCl : 0 ≤ C * (c ^ (-1 : ℝ) * Real.log c) := by
      have := Real.log_nonneg hc1.le
      have := Real.rpow_pos_of_pos hc0 (-1 : ℝ)
      positivity
    have hp2 : (2 : ℝ) ≤ 4 * π ^ 2 := by nlinarith only [hpi]
    have h2 := mul_le_mul_of_nonneg_left hp2 hCl
    linarith only [this, hle, h2]
  refine ⟨fun k hk2 hkN => hY k hk2 hkN, ?_⟩
  -- the single index `k = N`
  set N := Nsplit P.toCutoffParams c with hN
  have hN1 : (1 : ℝ) ≤ N := hNge.1
  have hN2 : N < 2 * N := by
    have : (1 : ℝ) ≤ N := hN1
    have : 1 ≤ N := by exact_mod_cast this
    omega
  obtain ⟨hYp, hdiff⟩ := hY N hN2 le_rfl
  have hgeN := hGc c hcG N hN2 le_rfl
  have hxN := hxi N hN1 (by linarith)
  have hNk : (N : ℝ) ≤ kTip / 4 * c := by
    have : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    nlinarith only [this, hν10, hc0]
  have hρN : ρ0 ≤ chiTilde P.toCutoffParams c N - xiStar := by
    rw [hρ0, div_le_iff₀ (by linarith : 0 < Kw)]
    have h1 := hw c hcw N hN1 hNk
    have h2 := lam_mul_pow_ge P.toCutoffParams hcN
    unfold epsA at h1
    nlinarith only [h1, h2, he0]
  have hxle : chiTilde P.toCutoffParams c N ≤ xiStar + 1 := (hav N hN1 (by linarith)).2.1
  have heps : epsTip c (chiTilde P.toCutoffParams c N) ≤ 1 := by
    have h1 := hepsT c hc0 _ hxN (by linarith)
    refine h1.trans ?_
    have h2 := hlam c hccl
    have h3 : KA * lam c / (chiTilde P.toCutoffParams c N - xiStar) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have e : KA * (ρ0 / KA) = ρ0 := by field_simp
      have := mul_le_mul_of_nonneg_left h2 hKA.le
      linarith only [this, e, hρN]
    exact h3
  have hYl := hy1c P c _ hc1 hδ0 hδ4 (by linarith) heps
  set Y := coshm1II P c (chiTilde P.toCutoffParams c N) with hYdef
  have hes : etaSharp P c (N : ℝ) ^ 2 = Real.arcosh (1 + Y) ^ 2 / (4 * π ^ 2) := by
    unfold etaSharp; rw [div_pow, mul_pow]; ring
  have hlow : g1 ≤ etaSharp P c (N : ℝ) ^ 2 := by
    rw [hes, hg1]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ (arcosh_sq_ge hYp)
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hYl, hy1]
  have hCℓ : C * (c ^ (-1 : ℝ) * Real.log c) ≤ g1 := by
    have h := hell c hcell
    rw [le_div_iff₀ (by positivity)] at h
    have hl0 : 0 ≤ c ^ (-1 : ℝ) * Real.log c := by
      have := Real.log_nonneg hc1.le
      have := Real.rpow_pos_of_pos hc0 (-1 : ℝ)
      positivity
    nlinarith only [h, hC, hl0]
  have hpos : 0 < etaSharp P c (N : ℝ) := by
    unfold etaSharp
    exact div_pos (Real.arcosh_pos (by linarith)) (by positivity)
  have hd := abs_le.mp hdiff
  refine ⟨hpos, ?_, ?_⟩
  · have := hgeN
    -- `η² ≥ η♯²` from `X ≥ Y`
    have hX : 0 < coshm1 P c N := lt_of_lt_of_le hYp hgeN
    rw [eta_sq_eq P c N hX, hes]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 := (Real.arcosh_le_arcosh (by linarith : (0 : ℝ) < 1 + Y) (by linarith : (0 : ℝ) < 1 + coshm1 P c N)).2
      (by linarith : 1 + Y ≤ 1 + coshm1 P c N)
    have h0 : 0 ≤ Real.arcosh (1 + Y) := (Real.arcosh_pos (by linarith)).le
    nlinarith only [h1, h0]
  · nlinarith only [hd.2, hCℓ, hlow]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.mid_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_close

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
