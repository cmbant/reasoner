module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7BodyEsm
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif5

/-!
# FIVE-U package E7, part 74: uniform-radius versions of the radius feeders of `e7_assembly` and `e7_hb3`

Each `_unif` lemma here takes its window radius from the absolute lemmas of `UpperE7Unif` (`tauHat_lip_unif`,
`sigmaHat_window_unif`, ...) and quantifies it before `P`; only the thresholds `c_1` depend on `P`.  The proofs are the
original ones with the absolute facts moved before `intro P`.

* `tauHat_sub_ge_unif` (radius of `tauHat_sub_ge`);
* `tauHat_deriv_upper_unif` (radius of `tauHat_deriv_upper`);
* `sigmaHat_le_iff_unif` (radius of `sigmaHat_le_iff`).

Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7


open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm.UpperE8

set_option maxHeartbeats 600000 in
theorem e7_assembly_unif : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c → ∀ d : ℝ, |d| ≤ 1 / 100 → ∀ lo : ℝ, xiStar - ρ ≤ lo → lo ≤ xiStar →
      ∃ E : ℝ → ℝ, Continuous E ∧
        (∀ x : ℝ, lo ≤ x → x ≤ xsplit P.toCutoffParams c →
          uProf P c d x * Real.exp (c * Lfun x) = prefE7 P c d x * Real.exp (tipE7 c x + E x)) ∧
        ∃ Z : Set ℝ, Z.Finite ∧ xiStar ∉ Z ∧
          (∀ x : ℝ, xiStar ≤ x → x ≤ xsplit P.toCutoffParams c → x ∉ Z →
            (∀ k : ℕ, 1 ≤ k → -(kappaComb * sigmaHat P.toCutoffParams c x) ≠ airyZero k) ∧
            ∀ m : ℕ, 2 ≤ m → m ≤ Nsplit P.toCutoffParams c → x ≠ chiTilde P.toCutoffParams c (m : ℝ)) ∧
          (∀ x : ℝ, lo ≤ x → x ≤ xsplit P.toCutoffParams c → x ∉ Z →
            E x - Esm2 P c d x = ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k x) ∧
          (∀ x : ℝ, lo ≤ x → x ≤ xsplit P.toCutoffParams c → x ∉ Z → ¬ Bad7 P c x) ∧
          ∀ Esm : ℝ → ℝ, Continuous Esm →
            (∀ x : ℝ, lo ≤ x → x ≤ xsplit P.toCutoffParams c → ¬ Bad7 P c x → Esm x = Esm2 P c d x) →
            |E xiStar - Esm xiStar| ≤ C / c ∧
            ∀ x : ℝ, lo ≤ x → x ≤ xsplit P.toCutoffParams c →
              |E x - Esm x| ≤ C * (lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) := by
  obtain ⟨νs, hνs, hνs10, Km, ρs, hρs, hρsξ, hsum⟩ := xiDet_sum_window_unif
  obtain ⟨r1, hr1, hr1ξ, eWU⟩ := e7_E_window_unif
  obtain ⟨ρt, hρt, hρtξ, tsU⟩ := tauHat_sub_ge_unif
  obtain ⟨r1m, hr1m, hr1mξ, smU⟩ := sigmaHat_strictMonoOn_unif
  obtain ⟨r1c, hr1c, hr1cξ, swU⟩ := sigmaHat_window_unif
  obtain ⟨r1a, hr1a, hr1aξ, tU⟩ := tred_spec_unif
  have hρ0 : 0 < min (min (min r1 ρs) (min ρt r1m)) (min r1c r1a) :=
    lt_min (lt_min (lt_min hr1 hρs) (lt_min hρt hr1m)) (lt_min hr1c hr1a)
  have hρξ : min (min (min r1 ρs) (min ρt r1m)) (min r1c r1a) < xiStar :=
    lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hr1ξ
  refine ⟨νs, hνs, hνs10, Km, min (min (min r1 ρs) (min ρt r1m)) (min r1c r1a), hρ0, hρξ,
    fun P hP hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := hν
  have hk := kTip_pos
  have hKd := P.Kδ_pos
  obtain ⟨Cs, c1s, hCs, hc1s, hsw⟩ := hsum P hP hK hCI Ce
  obtain ⟨c1w, hc1w, hwin⟩ := eWU P hν'
  obtain ⟨C2, c12, hC2, h2N⟩ := xiDet_xiStar_sum2N_of_data P hν' (Ce := Ce)
  obtain ⟨E0, B0, Lc, c1d, hE0, hB0, hLc, hc1d, hsd⟩ := xiDet_site_data P hν' (Ce := Ce)
  obtain ⟨c1t, hc1t, htau⟩ := tsU P.toCutoffParams
  obtain ⟨c1m, hc1m, hM⟩ := smU P.toCutoffParams hν'
  obtain ⟨c1c, hc1c, hW⟩ := swU P.toCutoffParams hν'
  obtain ⟨c1a, hc1a, hT⟩ := tU P.toCutoffParams hν'
  obtain ⟨c1s', hc1s', hS⟩ := sred_spec P hν'
  obtain ⟨c1n, hc1n, hnN⟩ := tail_numer_pos P hν'
  obtain ⟨c1u, hc1u, hU⟩ := uSite_eq_chart P.toCutoffParams hν'
  obtain ⟨c1v, hc1v, hV⟩ := u1_eq_chart P.toCutoffParams
  obtain ⟨rg, hrg, c1g, hc1g, hg⟩ := UpperE1.xsplit_ge P.toCutoffParams hν'
  obtain ⟨c1M, hc1M, hMc⟩ := UpperE1.invMc_le P.toCutoffParams
  obtain ⟨c1x, hc1x, hxarg⟩ := airyArg_xiStar_le P.toCutoffParams
  set ρ := min (min (min r1 ρs) (min ρt r1m)) (min r1c r1a) with hρdef
  have hρ1 : ρ ≤ r1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ2 : ρ ≤ ρs := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ3 : ρ ≤ ρt := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ ≤ r1m := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ5 : ρ ≤ r1c := (min_le_right _ _).trans (min_le_left _ _)
  have hρ6 : ρ ≤ r1a := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨max Cs C2, c1s + max c12 1 + c1w + c1d + c1t + c1m + c1c + c1a + c1s' + c1n + c1u + c1v + c1g + c1M + c1x +
    ((21 * P.Kδ) ^ 2 + 1), le_trans hCs (le_max_left _ _), by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1], ?_⟩
  intro c hc hH d hd lo hlo1 hlo2
  have hcs : c1s ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hc12' : c12 ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcw : c1w ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcd : c1d ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hct : c1t ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcm : c1m ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcc : c1c ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hca : c1a ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcS : c1s' ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcn : c1n ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcu : c1u ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcv : c1v ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcg : c1g ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcM : c1M ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcx : c1x ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcK : (21 * P.Kδ) ^ 2 + 1 ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hc1 : 1 < c := by linarith [sq_pos_of_pos (by linarith : 0 < 21 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hlo_r1 : xiStar - r1 ≤ lo := by linarith
  have hlo_s : xiStar - ρs ≤ lo := by linarith
  have hlo_t : xiStar - ρt ≤ lo := by linarith
  have hlo_m : xiStar - r1m ≤ lo := by linarith
  have hlo_c : xiStar - r1c ≤ lo := by linarith
  have hlo_a : xiStar - r1a ≤ lo := by linarith
  have hξ := xiStar_pos
  have hlo0 : 0 < lo := by linarith
  have hpos : ∀ k : ℕ, 2 ≤ k → 0 < epsPrime P c k := fun k hk =>
    epsPrime_pos P (hH.1 k hk).1 (hMc c hcM (k : ℝ) (by exact_mod_cast (by omega : 1 ≤ k))).1
  have h8 : ∀ k : ℕ, 2 ≤ k → epsPrime P c k ≤ 1 / 8 := fun k hk => (hH.1 k hk).2.2.2
  obtain ⟨E, hEc, hEw, hEid⟩ := hwin c hcw hpos h8 d hd lo hlo_r1 hlo2
  refine ⟨E, hEc, hEid, ?_⟩
  obtain ⟨hl1, hdata⟩ := hsd c hcd hH.1 hH.2.1 hH.2.2
  obtain ⟨hxs, hder⟩ := hW c hcc
  have hmono := hM c hcm lo hlo_m
  obtain ⟨hN2, hnum⟩ := hnN c hcn hpos
  obtain ⟨hSc, hSpos, hSid⟩ := hS c hcS hpos d hd
  obtain ⟨hTc, hTpos, hTid⟩ := hT c hca lo hlo_a hlo2 d hd
  have hu1 := hV c hcv d hd
  have hξX : xiStar + rg ≤ xsplit P.toCutoffParams c := hg c hcg
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hUN : airyZero (Nsplit P.toCutoffParams c) = -(kappaComb * sigmaHat P.toCutoffParams c (xsplit P.toCutoffParams c)) := by
    have h1 := hU c hcu (Nsplit P.toCutoffParams c) hN2 (by omega)
    have hle : (Nsplit P.toCutoffParams c) ≤ Nsplit P.toCutoffParams c := le_refl _
    have h2 : uSite P.toCutoffParams c (Nsplit P.toCutoffParams c) = airyZero (Nsplit P.toCutoffParams c) := by unfold uSite; simp only [hle, ↓reduceIte]
    rw [← h2, h1]
    simp only [xsplit]
  have hσc : ContinuousOn (sigmaHat P.toCutoffParams c) (Icc lo (xsplit P.toCutoffParams c)) := fun x hx => by
    obtain ⟨dd, hdd, -⟩ := hder x (by linarith [hx.1]) hx.2
    exact hdd.continuousAt.continuousWithinAt
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ4 : delta P.toCutoffParams c < 1 / 4 :=
    delta_lt_quarter P.toCutoffParams (by nlinarith [sq_nonneg (21 * P.Kδ), sq_nonneg (16 * P.Kδ)])
  have hgeU : ∀ x ∈ Icc lo (xsplit P.toCutoffParams c), airyZero (Nsplit P.toCutoffParams c) ≤ -(kappaComb * sigmaHat P.toCutoffParams c x) := fun x hx => by
    have : sigmaHat P.toCutoffParams c x ≤ sigmaHat P.toCutoffParams c (xsplit P.toCutoffParams c) := hmono.monotoneOn hx ⟨by linarith, le_rfl⟩ hx.2
    rw [hUN]
    nlinarith only [this, hκ]
  -- the exceptional set
  set Z : Set ℝ := (↑((Finset.Icc 2 (2 * (Nsplit P.toCutoffParams c))).image fun k : ℕ => chiTilde P.toCutoffParams c (k : ℝ)) : Set ℝ) ∪
    (⋃ n ∈ ((Finset.Icc 1 (Nsplit P.toCutoffParams c) : Finset ℕ) : Set ℕ),
      {x | x ∈ Icc lo (xsplit P.toCutoffParams c) ∧ sigmaHat P.toCutoffParams c x = -(airyZero n) / kappaComb}) ∪
    {x | x ∈ Icc lo (xsplit P.toCutoffParams c) ∧ sigmaHat P.toCutoffParams c x = -(airyZero 1 - d) / kappaComb} with hZ
  have hZfin : Z.Finite :=
    ((Finset.finite_toSet _).union (Set.Finite.biUnion (Finset.finite_toSet _)
      fun n _ => finite_fiber_of_strictMonoOn hmono _)).union (finite_fiber_of_strictMonoOn hmono _)
  have hid : ∀ x : ℝ, lo ≤ x → x ≤ (xsplit P.toCutoffParams c) → x ∉ Z →
      E x - Esm2 P c d x = ∑ k ∈ Finset.Icc 2 (2 * (Nsplit P.toCutoffParams c)), XiDet P c k x := by
    intro x hx1 hx2 hxZ
    have hxI : x ∈ Icc lo (xsplit P.toCutoffParams c) := ⟨hx1, hx2⟩
    have hx0 : 0 < x := by linarith
    have hxsite : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * (Nsplit P.toCutoffParams c) → x ≠ chiTilde P.toCutoffParams c (k : ℝ) := fun k hk hk2 hxe =>
      hxZ (Or.inl (Or.inl (by
        simp only [Finset.coe_image, Finset.coe_Icc, mem_image, mem_Icc]
        exact ⟨k, ⟨hk, hk2⟩, hxe.symm⟩)))
    have hgx := hgeU x hxI
    have hz : ∀ n : ℕ, 1 ≤ n → -(kappaComb * sigmaHat P.toCutoffParams c x) ≠ airyZero n := by
      intro n hn heq
      by_cases hnN' : n ≤ (Nsplit P.toCutoffParams c)
      · apply hxZ
        refine Or.inl (Or.inr ?_)
        simp only [mem_iUnion]
        refine ⟨n, by simp only [Finset.coe_Icc, mem_Icc]; exact ⟨hn, hnN'⟩, hxI, ?_⟩
        rw [← heq]; field_simp
      · push Not at hnN'
        have h1 : airyZero n ≤ airyZero ((Nsplit P.toCutoffParams c) + 1) := airyZero_anti (by omega) (by omega)
        have h2 : airyZero ((Nsplit P.toCutoffParams c) + 1) < airyZero (Nsplit P.toCutoffParams c) := airyZero_strictAnti (by omega)
        linarith
    have hu1x : -(kappaComb * sigmaHat P.toCutoffParams c x) ≠ airyZero 1 - d := by
      intro heq
      apply hxZ
      refine Or.inr ⟨hxI, ?_⟩
      rw [← heq]; field_simp
    have hsite : ∀ k : ℕ, 2 ≤ k → k ≤ (2 * (Nsplit P.toCutoffParams c) - 1) + 1 → uSite P.toCutoffParams c k = -(kappaComb * sHat P c k) :=
      fun k hk hk2 => hU c hcu k hk (by omega)
    have hy : ∀ j < 2 * (Nsplit P.toCutoffParams c) - 1, 0 < chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := fun j hj => by
      have := (hdata (j + 2) (by omega) (by omega)).1.1
      linarith
    have hDh : ∀ j < 2 * (Nsplit P.toCutoffParams c) - 1, dHat P c (j + 2) x ≠ 0 := by
      intro j hj
      have hxe := hxsite (j + 2) (by omega) (by omega)
      have hmem := (hdata (j + 2) (by omega) (by omega)).1
      have h4 := htau c hct x ⟨by linarith [hx1], by linarith [hx2, hxs]⟩ (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hpos' : 0 < |x - chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)| := abs_pos.2 (sub_ne_zero.2 hxe)
      unfold dHat
      intro h0
      rw [h0, abs_zero] at h4
      linarith
    have key := ewin_split_det P hc0 d hpos h8 hδ0 hδ4 hx0 (2 * (Nsplit P.toCutoffParams c) - 1) (hTpos x hxI) (hSpos _ hgx) hsite
      (by omega) hz hu1x (fun k hk => hnum _ hgx k hk) (hSid _) hy
      (fun j hj => hxsite (j + 2) (by omega) (by omega)) hDh
    rw [sum_Icc_two_eq_range _ (Nsplit P.toCutoffParams c) (by omega)]
    unfold Esm2
    have hEx := hEw x hx1 hx2
    linarith [key, hEx]
  have hξmem : xiStar ∈ Icc lo (xsplit P.toCutoffParams c) := ⟨hlo2, by linarith⟩
  have hξZ : xiStar ∉ Z := by
    intro hZm
    rcases hZm with (h | h) | h
    · simp only [Finset.coe_image, Finset.coe_Icc, mem_image, mem_Icc] at h
      obtain ⟨k, ⟨hk1, hk2⟩, hke⟩ := h
      obtain ⟨hm, hgap, -⟩ := hdata k hk1 hk2
      have : 0 < lam c * (k : ℝ) ^ (2 / 3 : ℝ) / Lc :=
        div_pos (mul_pos (lam_pos' hc0) (Real.rpow_pos_of_pos (by have : (2 : ℝ) ≤ k := by exact_mod_cast hk1
                                                                  linarith) _)) hLc
      linarith
    · simp only [mem_iUnion, Finset.coe_Icc, mem_Icc] at h
      obtain ⟨n, ⟨hn1, -⟩, -, hσ⟩ := h
      have h1 := hxarg c hcx
      rw [hσ, show kappaComb * (-(airyZero n) / kappaComb) = -(airyZero n) by field_simp, abs_neg] at h1
      have h2 : airyZero n ≤ airyZero 1 := airyZero_anti le_rfl hn1
      have := airyZero_one
      rw [abs_of_neg (by linarith [this.2])] at h1
      linarith [this.1]
    · obtain ⟨-, hσ⟩ := h
      have h1 := hxarg c hcx
      rw [hσ, show kappaComb * (-(airyZero 1 - d) / kappaComb) = -(airyZero 1 - d) by field_simp, abs_neg] at h1
      have := airyZero_one
      have hd' := abs_le.mp hd
      rw [abs_of_neg (by linarith [this.2, hd'.1, hd'.2])] at h1
      linarith [this.1, hd'.1, hd'.2]
  have hZdesc : ∀ x : ℝ, xiStar ≤ x → x ≤ xsplit P.toCutoffParams c → x ∉ Z →
      (∀ k : ℕ, 1 ≤ k → -(kappaComb * sigmaHat P.toCutoffParams c x) ≠ airyZero k) ∧
      ∀ m : ℕ, 2 ≤ m → m ≤ Nsplit P.toCutoffParams c → x ≠ chiTilde P.toCutoffParams c (m : ℝ) := by
    intro x hx1 hx2 hxZ
    refine ⟨fun k hk heq => ?_, fun m hm hmN hxm => hxZ (Or.inl (Or.inl ?_))⟩
    · by_cases hkN : k ≤ Nsplit P.toCutoffParams c
      · refine hxZ (Or.inl (Or.inr ?_))
        simp only [mem_iUnion, Finset.coe_Icc, mem_Icc]
        refine ⟨k, ⟨hk, hkN⟩, ⟨by linarith, hx2⟩, ?_⟩
        rw [eq_div_iff hκ.ne']
        linarith [mul_comm kappaComb (sigmaHat P.toCutoffParams c x)]
      · push Not at hkN
        have h1 := hgeU x ⟨by linarith, hx2⟩
        have h2 := airyZero_lt_of_lt (by omega : 1 ≤ Nsplit P.toCutoffParams c) hkN
        linarith
    · simp only [Finset.coe_image, Finset.coe_Icc, mem_image, mem_Icc]
      exact ⟨m, ⟨hm, by omega⟩, hxm.symm⟩
  have hnb : ∀ x : ℝ, lo ≤ x → x ≤ xsplit P.toCutoffParams c → x ∉ Z → ¬ Bad7 P c x := by
    intro x hx1 hx2 hxZ hB
    have hxI : x ∈ Icc lo (xsplit P.toCutoffParams c) := ⟨hx1, hx2⟩
    rcases hB with ⟨k, hk, heq⟩ | ⟨m, hm, hmN, hxm⟩
    · by_cases hkN : k ≤ Nsplit P.toCutoffParams c
      · refine hxZ (Or.inl (Or.inr ?_))
        simp only [mem_iUnion, Finset.coe_Icc, mem_Icc]
        refine ⟨k, ⟨hk, hkN⟩, hxI, ?_⟩
        rw [eq_div_iff hκ.ne']
        linarith [mul_comm kappaComb (sigmaHat P.toCutoffParams c x)]
      · push Not at hkN
        have h1 := hgeU x hxI
        have h2 := airyZero_lt_of_lt (by omega : 1 ≤ Nsplit P.toCutoffParams c) hkN
        linarith
    · refine hxZ (Or.inl (Or.inl ?_))
      simp only [Finset.coe_image, Finset.coe_Icc, mem_image, mem_Icc]
      exact ⟨m, ⟨hm, by omega⟩, hxm.symm⟩
  refine ⟨Z, hZfin, hξZ, hZdesc, hid, hnb, fun Esm hEsmc hEsm => ?_⟩
  have hXi : ∀ x : ℝ, lo ≤ x → x ≤ (xsplit P.toCutoffParams c) → x ∉ Z →
      E x - Esm x = ∑ k ∈ Finset.Icc 2 (2 * (Nsplit P.toCutoffParams c)), XiDet P c k x := fun x h1 h2 h3 => by
    rw [hEsm x h1 h2 (hnb x h1 h2 h3)]; exact hid x h1 h2 h3
  constructor
  · rw [hXi xiStar hlo2 (by linarith) hξZ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((h2N c hc12' hH.1 hH.2.1 hH.2.2).trans ?_)
    gcongr
    exact le_max_right _ _
  · have hFc : ContinuousOn (fun x => |E x - Esm x|) (Icc lo (xsplit P.toCutoffParams c)) := (hEc.sub hEsmc).abs.continuousOn
    have hGc : ContinuousOn (fun x => max Cs C2 * (lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹))
        (Icc lo (xsplit P.toCutoffParams c)) :=
      continuousOn_const.mul ((continuousOn_const.mul
        ((continuousOn_const.add hσc.abs).rpow_const (fun x _ => Or.inl (ne_of_gt (by have := abs_nonneg (sigmaHat P.toCutoffParams c x); show 0 < 1 + |sigmaHat P.toCutoffParams c x|; linarith))))).add continuousOn_const)
    have hle := le_on_Icc_of_off_finite (by linarith : lo < (xsplit P.toCutoffParams c)) hFc hGc hZfin (fun x hx hxZ => by
      show |E x - Esm x| ≤ _
      rw [hXi x hx.1 hx.2 hxZ]
      have hb := hsw c hcs hH x (by linarith [hx.1]) hx.2 (fun k hk hk2 hxe => hxZ (Or.inl (Or.inl (by
        simp only [Finset.coe_image, Finset.coe_Icc, mem_image, mem_Icc]
        exact ⟨k, ⟨hk, hk2⟩, hxe.symm⟩))))
      refine hb.trans ?_
      have hnn : 0 ≤ lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹ := by
        have := lam_pos' hc0
        positivity
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
    intro x hx1 hx2
    exact hle x ⟨hx1, hx2⟩


set_option maxHeartbeats 1600000 in
theorem e7_hb3_unif : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce Cs Cwe : ℝ, 0 ≤ Cs → 0 ≤ Cwe →
    ∃ C₁ c1 : ℝ, 0 ≤ C₁ ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      ∀ d : ℝ, |d| ≤ 1 / 100 →
      (∀ u : ℂ, ‖Wtip P c d u‖ ≤ Cwe * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) →
      ∀ lo : ℝ, xiStar - ρ ≤ lo → lo ≤ xiStar → ∀ Xi : ℝ → ℝ, Continuous Xi → ∀ Z : Set ℝ, Z.Finite → xiStar ∉ Z →
      (∀ x : ℝ, lo ≤ x → x ≤ xsplit P.toCutoffParams c → x ∉ Z →
        Xi x = ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k x) →
      (∀ x : ℝ, xiStar ≤ x → x ≤ xsplit P.toCutoffParams c → x ∉ Z →
        (∀ k : ℕ, 1 ≤ k → -(kappaComb * sigmaHat P.toCutoffParams c x) ≠ airyZero k) ∧
        ∀ m : ℕ, 2 ≤ m → m ≤ Nsplit P.toCutoffParams c → x ≠ chiTilde P.toCutoffParams c (m : ℝ)) →
      ∫ x in lo..xsplit P.toCutoffParams c, ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ *
          |Xi x - Xi xiStar| * deriv (sigmaHat P.toCutoffParams c) x ≤ C₁ * c ^ (-(4 / 3) : ℝ) * Real.log c := by
  obtain ⟨νs, hνs, hνs10, Km, hdiff⟩ := xiDet_diff_sigma
  obtain ⟨ρl, hρl, hρlξ, dlU⟩ := xiDet_diff_lobe_unif
  obtain ⟨ρh, hρh, hρhξ, hintU⟩ := e7_hint_unif
  obtain ⟨r1, hr1, hr1ξ, swU⟩ := sigmaHat_window_unif
  obtain ⟨ρm, hρm, hρmξ, smU⟩ := sigmaHat_le_iff_unif
  obtain ⟨ρσ, hρσ, hρσξ, σU⟩ := sigmaHat_c1_window_unif
  have hρ0 : 0 < min (min (min ρl ρh) (min r1 ρm)) ρσ :=
    lt_min (lt_min (lt_min hρl hρh) (lt_min hr1 hρm)) hρσ
  have hρξ : min (min (min ρl ρh) (min r1 ρm)) ρσ < xiStar :=
    lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hρlξ
  refine ⟨νs, hνs, hνs10, Km, min (min (min ρl ρh) (min r1 ρm)) ρσ, hρ0, hρξ,
    fun P hP hK hCI Ce Cs Cwe hCs hCwe => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := hν
  have hk := kTip_pos
  have hκ := kappaComb_pos
  have hν0 := P.ν0_pos
  obtain ⟨Ad, Bd2, c1d, hAd, hBd2, hc1d, hd⟩ := hdiff P hP hK hCI Ce
  obtain ⟨Al, c1l, hAl, hc1l, hlob⟩ := dlU P hν Ce
  have hmin0 : 0 < min 1 kappaComb := lt_min one_pos hκ
  set Cg : ℝ := Cwe * (min 1 kappaComb) ^ (-(3 / 2) : ℝ) with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  obtain ⟨Cn, K, c1n, hCn, hK0, hc1n, hnear⟩ := nearSite_int P hν Ce Cs Cg hCs hCg0
  obtain ⟨c1h, hc1h, hint⟩ := hintU P
  obtain ⟨c1w, hc1w, hwin⟩ := swU P.toCutoffParams hν'
  obtain ⟨rs, hrs, c1x, hc1x, hxge⟩ := xsplit_ge P.toCutoffParams hν'
  obtain ⟨c1m, hc1m, hmono⟩ := smU P.toCutoffParams
  obtain ⟨c1a, hc1a, harg⟩ := airyArg_xiStar_le P.toCutoffParams
  obtain ⟨c1σ, hc1σ, hσc⟩ := σU P.toCutoffParams
  obtain ⟨c1u, hc1u, hU⟩ := uSite_eq_chart P.toCutoffParams hν'
  obtain ⟨c1χ, hc1χ, hχm⟩ := UpperE8.chiTilde_mono P.toCutoffParams hν'
  set M : ℝ := max 1 kTip with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  set T : ℝ := max 1 (23 * M ^ 2 / kappaComb ^ 3) with hT
  set σm : ℝ := 1 / kappaComb with hσm
  have hσm0 : 0 ≤ σm := by positivity
  set k4 : ℝ := kTip ^ (-(4 / 3) : ℝ) with hk4
  have hk40 : 0 ≤ k4 := by positivity
  set C1l : ℝ := Cg * (2 + 1 / ((4 / 3) * kappaComb ^ (3 / 2 : ℝ))) with hC1l
  have hC1l0 : 0 ≤ C1l := by positivity
  set Rc : ℝ := Cg * Ad * k4 * (1 + σm) * (1 + Real.log (1 + σm + T)) +
    2 * Cg * Bd2 * √(1 + σm) * √(1 + σm + T) + K * k4 * (2 + Real.log M) with hRc
  have hlogT : 0 ≤ Real.log (1 + σm + T) := Real.log_nonneg (by linarith [le_max_left (1 : ℝ) (23 * M ^ 2 / kappaComb ^ 3)])
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hRc0 : 0 ≤ Rc := by positivity
  set Lc : ℝ := 2 * (Al * k4 * ((C1l + Cg) * (1 + 1 / kappaComb) ^ (3 / 2 : ℝ))) with hLc
  have hLc0 : 0 ≤ Lc := by positivity
  set ρ : ℝ := min (min (min ρl ρh) (min r1 ρm)) ρσ with hρdef
  have hρ1 : ρ ≤ ρl := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ2 : ρ ≤ ρh := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ3 : ρ ≤ r1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ ≤ ρm := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ5 : ρ ≤ ρσ := min_le_right _ _
  refine ⟨Rc + Lc, max (max (max (max c1d c1l) (max c1n c1h)) (max (max c1w c1x) (max c1m c1a)))
    (max (max (max c1σ c1u) (max c1χ 3)) (4 / P.ν0)), by positivity, ?_, ?_⟩
  · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left hc1d)))
  intro c hc hH hdisp d hd1 hWenv lo hlo1 hlo2 Xi hXi Z hZfin hξZ hXiZ hZ
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcd, hcl⟩, ⟨hcn, hch⟩⟩, ⟨⟨hcw, hcx⟩, ⟨hcm, hca⟩⟩⟩, ⟨⟨⟨hcσ, hcu⟩, ⟨hcχ, hc3⟩⟩, hc4⟩⟩ := hc
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := lam_pos7 hc0
  have hcN : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  obtain ⟨hN1, hN2⟩ := nsplit_ge P.toCutoffParams hcN
  have hN2' : 2 ≤ Nsplit P.toCutoffParams c := by
    have h4 : 4 ≤ P.ν0 * c := by rwa [div_le_iff₀ hν0, mul_comm] at hc4
    have : (2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨hXs1, hwd⟩ := hwin c hcw
  have hXge : xiStar ≤ xsplit P.toCutoffParams c := by linarith [hxge c hcx]
  have hNle : (Nsplit P.toCutoffParams c : ℝ) ≤ M * c := by
    have h1 : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    have h2 : P.ν0 * c ≤ kTip / 10 * c := mul_le_mul_of_nonneg_right hν hc0.le
    have h3 : kTip ≤ M := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h3 hc0.le]
  have hsX : kappaComb * sigmaHat P.toCutoffParams c (xsplit P.toCutoffParams c) =
      -airyZero (Nsplit P.toCutoffParams c) := by
    have h1 := hU c hcu (Nsplit P.toCutoffParams c) hN2' (by omega)
    have h2 : uSite P.toCutoffParams c (Nsplit P.toCutoffParams c) = airyZero (Nsplit P.toCutoffParams c) := by
      unfold uSite; exact if_pos (le_refl _)
    rw [h2] at h1
    show kappaComb * sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ)) = _
    linarith
  obtain ⟨hs0, hsT⟩ := sigmaX_le (c := c) (M := M) hκ hsX (airyZero_abs_cube_bounds hN2').2 hNle hM1
    (by linarith) (by linarith [airyZero_neg (Nsplit P.toCutoffParams c)])
  set X := xsplit P.toCutoffParams c with hX
  set N := Nsplit P.toCutoffParams c with hN
  set σ := sigmaHat P.toCutoffParams c with hσ
  have hsub1 : ∀ x, lo ≤ x → x ≤ X → x ∈ Icc (xiStar - ρσ) (xiStar + 2) ∧ x ∈ Icc (xiStar - ρm) (xiStar + 2) :=
    fun x h1 h2 => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hder : ∀ x, lo ≤ x → x ≤ X → HasDerivAt σ (deriv σ x) x ∧ 0 ≤ deriv σ x := by
    intro x h1 h2
    obtain ⟨d', hd', hpos⟩ := hwd x (by linarith) h2
    rw [hd'.deriv]; exact ⟨hd', hpos.le⟩
  obtain ⟨hσcont, hσ'cont⟩ := hσc c hcσ
  have hsubI : ∀ a b, xiStar - ρ ≤ a → b ≤ X → Icc a b ⊆ Icc (xiStar - ρσ) (xiStar + 2) :=
    fun a b ha hb x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmo : ∀ x y, lo ≤ x → x ≤ y → y ≤ X → σ x ≤ σ y := fun x y h1 h2 h3 =>
    (hmono c hcm x (hsub1 x h1 (h2.trans h3)).2 y (hsub1 y (h1.trans h2) h3).2).1 h2
  have hA := harg c hca
  have hσup : σ xiStar ≤ σm := by
    have := (abs_le.1 hA).2
    rw [hσm, le_div_iff₀ hκ]; linarith [mul_comm kappaComb (σ xiStar)]
  have hσlow : -σm ≤ σ xiStar := by
    have := (abs_le.1 hA).1
    have h2 : -σm = (-1) / kappaComb := by rw [hσm]; ring
    rw [h2, div_le_iff₀ hκ]; linarith [mul_comm kappaComb (σ xiStar)]
  have hWreal : ∀ s : ℝ, ‖Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)‖ ≤ Cg * (1 + |s|) ^ (-(3 / 2) : ℝ) :=
    fun s => wtip_env_real hCwe hWenv s
  have hWbd : ∀ s : ℝ, ‖Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)‖ ≤ Cg := fun s => (hWreal s).trans (by
    have : (1 + |s|) ^ (-(3 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg s]) (by norm_num)
    nlinarith)
  have hWC : ∀ a b, xiStar - ρ ≤ a → b ≤ X →
      ContinuousOn (fun x => ‖Wtip P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖) (Icc a b) := fun a b ha hb =>
    ((continuous_Wtip P c d).comp_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.mul (hσcont.mono (hsubI a b ha hb))).neg))).norm
  have hint_full := hint c d hch Xi hXi lo X (by linarith) (hlo2.trans hXge) (by linarith)
  have hI1 := hint_full.mono_set (c := lo) (d := xiStar)
    (by rw [uIcc_of_le hlo2, uIcc_of_le (hlo2.trans hXge)]; exact Icc_subset_Icc le_rfl hXge)
  have hI2 := hint_full.mono_set (c := xiStar) (d := X)
    (by rw [uIcc_of_le hXge, uIcc_of_le (hlo2.trans hXge)]; exact Icc_subset_Icc hlo2 le_rfl)
  obtain ⟨hNint, hNpt, hNbd⟩ := hnear c hcn hH hdisp d hd1 hWbd Z hZfin hZ
  have hxe : ∀ x, lo ≤ x → x ≤ X → x ∉ Z → |Xi x - Xi xiStar| =
      |∑ k ∈ Finset.Icc 2 (2 * N), XiDet P c k x - ∑ k ∈ Finset.Icc 2 (2 * N), XiDet P c k xiStar| := by
    intro x h1 h2 h3
    rw [hXiZ x h1 h2 h3, hXiZ xiStar hlo2 hXge hξZ]
  have hDb : ∀ x ∈ Icc xiStar X, x ∉ Z → |Xi x - Xi xiStar| ≤
      ((Ad * lam c ^ 2) * (1 + |σ x|) ^ (1 / 2 : ℝ) + (Bd2 * c ^ (-(5 / 3) : ℝ)) * (1 + |σ x|)) +
        nearNf P c Cn N x := by
    intro x hx hxZ
    obtain ⟨n', hn2, hnN, hnl, hnr⟩ := xcell_exists hN2' (chiTilde P.toCutoffParams c)
      (fun a b ha hab => (hχm c hcχ).1 (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab) hx.2
    have h1 := hd c hcd hH n' x hn2 hnN hx.1 hnl hnr
    have h2 := hNpt x hx.1 hx.2 hxZ n' hn2 hnN hnl hnr
    rw [hxe x (hlo2.trans hx.1) hx.2 hxZ]
    linarith
  have hR := integral_clause_split_ae hXge (σ := σ) (σ' := deriv σ)
    (Wf := fun x => ‖Wtip P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖) (Df := fun x => |Xi x - Xi xiStar|)
    (Nf := nearNf P c Cn N) (σm := σm) (Cg := Cg) (A := Ad * lam c ^ 2) (B := Bd2 * c ^ (-(5 / 3) : ℝ))
    (Z := Z) hZfin hσm0 hCg0 (by positivity) (by positivity)
    (fun x hx => (hder x (hlo2.trans hx.1) hx.2).1)
    (hσ'cont.mono (hsubI _ _ (by linarith) le_rfl))
    (fun x hx => (hder x (hlo2.trans hx.1) hx.2).2)
    (fun x hx => by
      have := hmo xiStar x hlo2 hx.1 hx.2
      linarith)
    (hWC _ _ (by linarith) le_rfl) (fun x _ => norm_nonneg _) (fun x _ => hWreal (σ x)) hDb hI2 hNint
  have hlogc : 1 ≤ Real.log c := by
    have : Real.exp 1 ≤ c := by
      have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log c := Real.log_le_log (Real.exp_pos 1) this
  have hq : 0 < c ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hL2 : lam c ^ 2 = k4 * c ^ (-(4 / 3) : ℝ) := by
    rw [UpperE1.lam_eq hc0, mul_pow, hk4, ← Real.rpow_natCast (kTip ^ _) 2, ← Real.rpow_natCast (c ^ _) 2,
      ← Real.rpow_mul hk.le, ← Real.rpow_mul hc0.le]
    norm_num
  have hRs := right_scalar (c := c) (L2 := lam c ^ 2) (σm := σm) (s := σ X) (Cg := Cg) (Ad := Ad) (Bd2 := Bd2)
    (K := K) (T := T) (k4 := k4) (M := M) (N := N) hc3 hL2 hk40 hσm0 hCg0 hAd hBd2 hK0
    (le_max_left _ _) hs0 hsT hNle hM1 (by omega)
  -- lobe
  have hLob := lobe_integral_bound (lo := lo) (X0 := xiStar) hlo2 (σ := σ) (σ' := deriv σ)
    (Wf := fun x => ‖Wtip P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖) (κ := kappaComb) (C1 := C1l) (C2 := Cg)
    (A := Al * lam c ^ 2) hκ hC1l0 hCg0 (by positivity)
    (fun x hx => (hder x hx.1 (hx.2.trans hXge)).1)
    (hσ'cont.mono (hsubI _ _ (by linarith) hXge))
    (fun x hx => (hder x hx.1 (hx.2.trans hXge)).2)
    (fun x hx => (hmo x xiStar hx.1 hx.2 hXge).trans hσup)
    (hWC _ _ (by linarith) hXge) (fun x _ => norm_nonneg _)
    (fun x hx hs => wtip_env_lobe hCwe hWenv (σ x) hs) (fun x _ => hWreal (σ x))
  have hLle : ∫ x in lo..xiStar, ‖Wtip P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| * deriv σ x ≤
      ∫ x in lo..xiStar, ‖Wtip P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖ * ((Al * lam c ^ 2) * (1 + |σ x|)) *
        deriv σ x := by
    refine intervalIntegral.integral_mono_ae_restrict hlo2 hI1 ?_ ?_
    · exact ContinuousOn.intervalIntegrable_of_Icc hlo2 (((hWC _ _ (by linarith) hXge).mul
        (continuousOn_const.mul (continuousOn_const.add
          (hσcont.mono (hsubI _ _ (by linarith) hXge)).abs))).mul (hσ'cont.mono (hsubI _ _ (by linarith) hXge)))
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (hZfin.countable.ae_notMem volume)] with x hx hxZ
      have h1 := hlob c hcl hH x (by linarith [hx.1]) hx.2
      rw [← hxe x hx.1 (hx.2.trans hXge) hxZ] at h1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        (hder x hx.1 (hx.2.trans hXge)).2
  have hLq : 2 * ((Al * lam c ^ 2) * ((C1l + Cg) * (1 + 1 / kappaComb) ^ (3 / 2 : ℝ))) =
      Lc * c ^ (-(4 / 3) : ℝ) := by rw [hL2, hLc]; ring
  have hLq2 : Lc * c ^ (-(4 / 3) : ℝ) ≤ Lc * c ^ (-(4 / 3) : ℝ) * Real.log c := by
    calc Lc * c ^ (-(4 / 3) : ℝ) = Lc * c ^ (-(4 / 3) : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogc (mul_nonneg hLc0 hq.le)
  have hRs' : Cg * (Ad * lam c ^ 2) * (1 + σm) * Real.log (1 + σm + σ X) +
      2 * (Cg * (Bd2 * c ^ (-(5 / 3) : ℝ)) * √(1 + σm)) * √(1 + σm + σ X) +
        K * lam c ^ 2 * (1 + Real.log N) ≤ Rc * c ^ (-(4 / 3) : ℝ) * Real.log c := hRs
  have hfin : (Rc + Lc) * c ^ (-(4 / 3) : ℝ) * Real.log c =
      Rc * c ^ (-(4 / 3) : ℝ) * Real.log c + Lc * c ^ (-(4 / 3) : ℝ) * Real.log c := by ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  beta_reduce at hR hLob
  linarith only [hLle, hLob, hLq, hLq2, hRs', hR, hNbd, hfin]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_assembly_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_assembly_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_hb3_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_hb3_unif

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

set_option maxHeartbeats 600000 in
theorem e7_assembly_unifOf (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c → ∀ d : ℝ, |d| ≤ 1 / 100 → ∀ lo : ℝ, xiStar - ρ ≤ lo → lo ≤ xiStar →
      ∃ E : ℝ → ℝ, Continuous E ∧
        (∀ x : ℝ, lo ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
          uProfOf D P c d x * Real.exp (c * Lfun x) = prefE7Of D P c d x * Real.exp (tipE7 c x + E x)) ∧
        ∃ Z : Set ℝ, Z.Finite ∧ xiStar ∉ Z ∧
          (∀ x : ℝ, xiStar ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → x ∉ Z →
            (∀ k : ℕ, 1 ≤ k → -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ≠ airyZero k) ∧
            ∀ m : ℕ, 2 ≤ m → m ≤ Nsplit P.toCutoffParams c → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ)) ∧
          (∀ x : ℝ, lo ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → x ∉ Z →
            E x - Esm2Of D P c d x = ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k x) ∧
          (∀ x : ℝ, lo ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → x ∉ Z → ¬ Bad7Of D.toOuterTipDatum P c x) ∧
          ∀ Esm : ℝ → ℝ, Continuous Esm →
            (∀ x : ℝ, lo ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → ¬ Bad7Of D.toOuterTipDatum P c x → Esm x = Esm2Of D P c d x) →
            |E xiStar - Esm xiStar| ≤ C / c ∧
            ∀ x : ℝ, lo ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
              |E x - Esm x| ≤ C * (lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) := by
  obtain ⟨νs, hνs, hνs10, Km, ρs, hρs, hρsξ, hsum⟩ := xiDet_sum_window_unifOf D
  obtain ⟨r1, hr1, hr1ξ, eWU⟩ := e7_E_window_unifOf D
  obtain ⟨ρt, hρt, hρtξ, tsU⟩ := tauHat_sub_ge_unifOf D.toOuterTipDatum
  obtain ⟨r1m, hr1m, hr1mξ, smU⟩ := sigmaHat_strictMonoOn_unifOf D.toOuterTipDatum
  obtain ⟨r1c, hr1c, hr1cξ, swU⟩ := sigmaHat_window_unifOf D.toOuterTipDatum
  obtain ⟨r1a, hr1a, hr1aξ, tU⟩ := tred_spec_unifOf D.toOuterTipDatum
  have hρ0 : 0 < min (min (min r1 ρs) (min ρt r1m)) (min r1c r1a) :=
    lt_min (lt_min (lt_min hr1 hρs) (lt_min hρt hr1m)) (lt_min hr1c hr1a)
  have hρξ : min (min (min r1 ρs) (min ρt r1m)) (min r1c r1a) < xiStar :=
    lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hr1ξ
  refine ⟨νs, hνs, hνs10, Km, min (min (min r1 ρs) (min ρt r1m)) (min r1c r1a), hρ0, hρξ,
    fun P hP hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := hν
  have hk := kTip_pos
  have hKd := P.Kδ_pos
  obtain ⟨Cs, c1s, hCs, hc1s, hsw⟩ := hsum P hP hK hCI Ce
  obtain ⟨c1w, hc1w, hwin⟩ := eWU P hν'
  obtain ⟨C2, c12, hC2, h2N⟩ := xiDet_xiStar_sum2N_of_dataOf D P hν' (Ce := Ce)
  obtain ⟨E0, B0, Lc, c1d, hE0, hB0, hLc, hc1d, hsd⟩ := xiDet_site_dataOf D P hν' (Ce := Ce)
  obtain ⟨c1t, hc1t, htau⟩ := tsU P.toCutoffParams
  obtain ⟨c1m, hc1m, hM⟩ := smU P.toCutoffParams hν'
  obtain ⟨c1c, hc1c, hW⟩ := swU P.toCutoffParams hν'
  obtain ⟨c1a, hc1a, hT⟩ := tU P.toCutoffParams hν'
  obtain ⟨c1s', hc1s', hS⟩ := sred_specOf D P hν'
  obtain ⟨c1n, hc1n, hnN⟩ := tail_numer_posOf D P hν'
  obtain ⟨c1u, hc1u, hU⟩ := uSiteOf_eq_chart D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨c1v, hc1v, hV⟩ := u1Of_eq_chart D.toOuterTipDatum P.toCutoffParams
  obtain ⟨rg, hrg, c1g, hc1g, hg⟩ := UpperE1.xsplit_geOf D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨c1M, hc1M, hMc⟩ := UpperE1.invMcOf_le D.toOuterStripDatum P.toCutoffParams
  obtain ⟨c1x, hc1x, hxarg⟩ := airyArg_xiStar_leOf D.toOuterTipDatum P.toCutoffParams
  set ρ := min (min (min r1 ρs) (min ρt r1m)) (min r1c r1a) with hρdef
  have hρ1 : ρ ≤ r1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ2 : ρ ≤ ρs := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ3 : ρ ≤ ρt := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ ≤ r1m := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ5 : ρ ≤ r1c := (min_le_right _ _).trans (min_le_left _ _)
  have hρ6 : ρ ≤ r1a := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨max Cs C2, c1s + max c12 1 + c1w + c1d + c1t + c1m + c1c + c1a + c1s' + c1n + c1u + c1v + c1g + c1M + c1x +
    ((21 * P.Kδ) ^ 2 + 1), le_trans hCs (le_max_left _ _), by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1], ?_⟩
  intro c hc hH d hd lo hlo1 hlo2
  have hcs : c1s ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hc12' : c12 ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcw : c1w ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcd : c1d ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hct : c1t ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcm : c1m ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcc : c1c ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hca : c1a ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcS : c1s' ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcn : c1n ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcu : c1u ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcv : c1v ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcg : c1g ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcM : c1M ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcx : c1x ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hcK : (21 * P.Kδ) ^ 2 + 1 ≤ c := by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1]
  have hc1 : 1 < c := by linarith [sq_pos_of_pos (by linarith : 0 < 21 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hlo_r1 : xiStar - r1 ≤ lo := by linarith
  have hlo_s : xiStar - ρs ≤ lo := by linarith
  have hlo_t : xiStar - ρt ≤ lo := by linarith
  have hlo_m : xiStar - r1m ≤ lo := by linarith
  have hlo_c : xiStar - r1c ≤ lo := by linarith
  have hlo_a : xiStar - r1a ≤ lo := by linarith
  have hξ := xiStar_pos
  have hlo0 : 0 < lo := by linarith
  have hpos : ∀ k : ℕ, 2 ≤ k → 0 < epsPrimeOf D P c k := fun k hk =>
    epsPrimeOf_pos D P (hH.1 k hk).1 (hMc c hcM (k : ℝ) (by exact_mod_cast (by omega : 1 ≤ k))).1
  have h8 : ∀ k : ℕ, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8 := fun k hk => (hH.1 k hk).2.2.2
  obtain ⟨E, hEc, hEw, hEid⟩ := hwin c hcw hpos h8 d hd lo hlo_r1 hlo2
  refine ⟨E, hEc, hEid, ?_⟩
  obtain ⟨hl1, hdata⟩ := hsd c hcd hH.1 hH.2.1 hH.2.2
  obtain ⟨hxs, hder⟩ := hW c hcc
  have hmono := hM c hcm lo hlo_m
  obtain ⟨hN2, hnum⟩ := hnN c hcn hpos
  obtain ⟨hSc, hSpos, hSid⟩ := hS c hcS hpos d hd
  obtain ⟨hTc, hTpos, hTid⟩ := hT c hca lo hlo_a hlo2 d hd
  have hu1 := hV c hcv d hd
  have hξX : xiStar + rg ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c := hg c hcg
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hUN : airyZero (Nsplit P.toCutoffParams c) = -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) := by
    have h1 := hU c hcu (Nsplit P.toCutoffParams c) hN2 (by omega)
    have hle : (Nsplit P.toCutoffParams c) ≤ Nsplit P.toCutoffParams c := le_refl _
    have h2 : UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c) = airyZero (Nsplit P.toCutoffParams c) := by unfold UpperE8.uSiteOf; simp only [hle, ↓reduceIte]
    rw [← h2, h1]
    simp only [xsplitOf]
  have hσc : ContinuousOn (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) (Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) := fun x hx => by
    obtain ⟨dd, hdd, -⟩ := hder x (by linarith [hx.1]) hx.2
    exact hdd.continuousAt.continuousWithinAt
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ4 : delta P.toCutoffParams c < 1 / 4 :=
    delta_lt_quarter P.toCutoffParams (by nlinarith [sq_nonneg (21 * P.Kδ), sq_nonneg (16 * P.Kδ)])
  have hgeU : ∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), airyZero (Nsplit P.toCutoffParams c) ≤ -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) := fun x hx => by
    have : sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x ≤ sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (xsplitOf D.toOuterTipDatum P.toCutoffParams c) := hmono.monotoneOn hx ⟨by linarith, le_rfl⟩ hx.2
    rw [hUN]
    nlinarith only [this, hκ]
  -- the exceptional set
  set Z : Set ℝ := (↑((Finset.Icc 2 (2 * (Nsplit P.toCutoffParams c))).image fun k : ℕ => chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) : Set ℝ) ∪
    (⋃ n ∈ ((Finset.Icc 1 (Nsplit P.toCutoffParams c) : Finset ℕ) : Set ℕ),
      {x | x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ∧ sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x = -(airyZero n) / kappaComb}) ∪
    {x | x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ∧ sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x = -(airyZero 1 - d) / kappaComb} with hZ
  have hZfin : Z.Finite :=
    ((Finset.finite_toSet _).union (Set.Finite.biUnion (Finset.finite_toSet _)
      fun n _ => finite_fiber_of_strictMonoOn hmono _)).union (finite_fiber_of_strictMonoOn hmono _)
  have hid : ∀ x : ℝ, lo ≤ x → x ≤ (xsplitOf D.toOuterTipDatum P.toCutoffParams c) → x ∉ Z →
      E x - Esm2Of D P c d x = ∑ k ∈ Finset.Icc 2 (2 * (Nsplit P.toCutoffParams c)), XiDetOf D P c k x := by
    intro x hx1 hx2 hxZ
    have hxI : x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c) := ⟨hx1, hx2⟩
    have hx0 : 0 < x := by linarith
    have hxsite : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * (Nsplit P.toCutoffParams c) → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) := fun k hk hk2 hxe =>
      hxZ (Or.inl (Or.inl (by
        simp only [Finset.coe_image, Finset.coe_Icc, mem_image, mem_Icc]
        exact ⟨k, ⟨hk, hk2⟩, hxe.symm⟩)))
    have hgx := hgeU x hxI
    have hz : ∀ n : ℕ, 1 ≤ n → -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ≠ airyZero n := by
      intro n hn heq
      by_cases hnN' : n ≤ (Nsplit P.toCutoffParams c)
      · apply hxZ
        refine Or.inl (Or.inr ?_)
        simp only [mem_iUnion]
        refine ⟨n, by simp only [Finset.coe_Icc, mem_Icc]; exact ⟨hn, hnN'⟩, hxI, ?_⟩
        rw [← heq]; field_simp
      · push Not at hnN'
        have h1 : airyZero n ≤ airyZero ((Nsplit P.toCutoffParams c) + 1) := airyZero_anti (by omega) (by omega)
        have h2 : airyZero ((Nsplit P.toCutoffParams c) + 1) < airyZero (Nsplit P.toCutoffParams c) := airyZero_strictAnti (by omega)
        linarith
    have hu1x : -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ≠ airyZero 1 - d := by
      intro heq
      apply hxZ
      refine Or.inr ⟨hxI, ?_⟩
      rw [← heq]; field_simp
    have hsite : ∀ k : ℕ, 2 ≤ k → k ≤ (2 * (Nsplit P.toCutoffParams c) - 1) + 1 → UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k = -(kappaComb * sHatOf D P c k) :=
      fun k hk hk2 => hU c hcu k hk (by omega)
    have hy : ∀ j < 2 * (Nsplit P.toCutoffParams c) - 1, 0 < chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := fun j hj => by
      have := (hdata (j + 2) (by omega) (by omega)).1.1
      linarith
    have hDh : ∀ j < 2 * (Nsplit P.toCutoffParams c) - 1, dHatOf D P c (j + 2) x ≠ 0 := by
      intro j hj
      have hxe := hxsite (j + 2) (by omega) (by omega)
      have hmem := (hdata (j + 2) (by omega) (by omega)).1
      have h4 := htau c hct x ⟨by linarith [hx1], by linarith [hx2, hxs]⟩ (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hpos' : 0 < |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ)| := abs_pos.2 (sub_ne_zero.2 hxe)
      unfold dHatOf
      intro h0
      rw [h0, abs_zero] at h4
      linarith
    have key := ewin_split_detOf D P hc0 d hpos h8 hδ0 hδ4 hx0 (2 * (Nsplit P.toCutoffParams c) - 1) (hTpos x hxI) (hSpos _ hgx) hsite
      (by omega) hz hu1x (fun k hk => hnum _ hgx k hk) (hSid _) hy
      (fun j hj => hxsite (j + 2) (by omega) (by omega)) hDh
    rw [sum_Icc_two_eq_range _ (Nsplit P.toCutoffParams c) (by omega)]
    unfold Esm2Of
    have hEx := hEw x hx1 hx2
    linarith [key, hEx]
  have hξmem : xiStar ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c) := ⟨hlo2, by linarith⟩
  have hξZ : xiStar ∉ Z := by
    intro hZm
    rcases hZm with (h | h) | h
    · simp only [Finset.coe_image, Finset.coe_Icc, mem_image, mem_Icc] at h
      obtain ⟨k, ⟨hk1, hk2⟩, hke⟩ := h
      obtain ⟨hm, hgap, -⟩ := hdata k hk1 hk2
      have : 0 < lam c * (k : ℝ) ^ (2 / 3 : ℝ) / Lc :=
        div_pos (mul_pos (lam_pos' hc0) (Real.rpow_pos_of_pos (by have : (2 : ℝ) ≤ k := by exact_mod_cast hk1
                                                                  linarith) _)) hLc
      linarith
    · simp only [mem_iUnion, Finset.coe_Icc, mem_Icc] at h
      obtain ⟨n, ⟨hn1, -⟩, -, hσ⟩ := h
      have h1 := hxarg c hcx
      rw [hσ, show kappaComb * (-(airyZero n) / kappaComb) = -(airyZero n) by field_simp, abs_neg] at h1
      have h2 : airyZero n ≤ airyZero 1 := airyZero_anti le_rfl hn1
      have := airyZero_one
      rw [abs_of_neg (by linarith [this.2])] at h1
      linarith [this.1]
    · obtain ⟨-, hσ⟩ := h
      have h1 := hxarg c hcx
      rw [hσ, show kappaComb * (-(airyZero 1 - d) / kappaComb) = -(airyZero 1 - d) by field_simp, abs_neg] at h1
      have := airyZero_one
      have hd' := abs_le.mp hd
      rw [abs_of_neg (by linarith [this.2, hd'.1, hd'.2])] at h1
      linarith [this.1, hd'.1, hd'.2]
  have hZdesc : ∀ x : ℝ, xiStar ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → x ∉ Z →
      (∀ k : ℕ, 1 ≤ k → -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ≠ airyZero k) ∧
      ∀ m : ℕ, 2 ≤ m → m ≤ Nsplit P.toCutoffParams c → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ) := by
    intro x hx1 hx2 hxZ
    refine ⟨fun k hk heq => ?_, fun m hm hmN hxm => hxZ (Or.inl (Or.inl ?_))⟩
    · by_cases hkN : k ≤ Nsplit P.toCutoffParams c
      · refine hxZ (Or.inl (Or.inr ?_))
        simp only [mem_iUnion, Finset.coe_Icc, mem_Icc]
        refine ⟨k, ⟨hk, hkN⟩, ⟨by linarith, hx2⟩, ?_⟩
        rw [eq_div_iff hκ.ne']
        linarith [mul_comm kappaComb (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)]
      · push Not at hkN
        have h1 := hgeU x ⟨by linarith, hx2⟩
        have h2 := airyZero_lt_of_lt (by omega : 1 ≤ Nsplit P.toCutoffParams c) hkN
        linarith
    · simp only [Finset.coe_image, Finset.coe_Icc, mem_image, mem_Icc]
      exact ⟨m, ⟨hm, by omega⟩, hxm.symm⟩
  have hnb : ∀ x : ℝ, lo ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → x ∉ Z → ¬ Bad7Of D.toOuterTipDatum P c x := by
    intro x hx1 hx2 hxZ hB
    have hxI : x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c) := ⟨hx1, hx2⟩
    rcases hB with ⟨k, hk, heq⟩ | ⟨m, hm, hmN, hxm⟩
    · by_cases hkN : k ≤ Nsplit P.toCutoffParams c
      · refine hxZ (Or.inl (Or.inr ?_))
        simp only [mem_iUnion, Finset.coe_Icc, mem_Icc]
        refine ⟨k, ⟨hk, hkN⟩, hxI, ?_⟩
        rw [eq_div_iff hκ.ne']
        linarith [mul_comm kappaComb (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)]
      · push Not at hkN
        have h1 := hgeU x hxI
        have h2 := airyZero_lt_of_lt (by omega : 1 ≤ Nsplit P.toCutoffParams c) hkN
        linarith
    · refine hxZ (Or.inl (Or.inl ?_))
      simp only [Finset.coe_image, Finset.coe_Icc, mem_image, mem_Icc]
      exact ⟨m, ⟨hm, by omega⟩, hxm.symm⟩
  refine ⟨Z, hZfin, hξZ, hZdesc, hid, hnb, fun Esm hEsmc hEsm => ?_⟩
  have hXi : ∀ x : ℝ, lo ≤ x → x ≤ (xsplitOf D.toOuterTipDatum P.toCutoffParams c) → x ∉ Z →
      E x - Esm x = ∑ k ∈ Finset.Icc 2 (2 * (Nsplit P.toCutoffParams c)), XiDetOf D P c k x := fun x h1 h2 h3 => by
    rw [hEsm x h1 h2 (hnb x h1 h2 h3)]; exact hid x h1 h2 h3
  constructor
  · rw [hXi xiStar hlo2 (by linarith) hξZ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((h2N c hc12' hH.1 hH.2.1 hH.2.2).trans ?_)
    gcongr
    exact le_max_right _ _
  · have hFc : ContinuousOn (fun x => |E x - Esm x|) (Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) := (hEc.sub hEsmc).abs.continuousOn
    have hGc : ContinuousOn (fun x => max Cs C2 * (lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹))
        (Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) :=
      continuousOn_const.mul ((continuousOn_const.mul
        ((continuousOn_const.add hσc.abs).rpow_const (fun x _ => Or.inl (ne_of_gt (by have := abs_nonneg (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x); show 0 < 1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|; linarith))))).add continuousOn_const)
    have hle := le_on_Icc_of_off_finite (by linarith : lo < (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) hFc hGc hZfin (fun x hx hxZ => by
      show |E x - Esm x| ≤ _
      rw [hXi x hx.1 hx.2 hxZ]
      have hb := hsw c hcs hH x (by linarith [hx.1]) hx.2 (fun k hk hk2 hxe => hxZ (Or.inl (Or.inl (by
        simp only [Finset.coe_image, Finset.coe_Icc, mem_image, mem_Icc]
        exact ⟨k, ⟨hk, hk2⟩, hxe.symm⟩))))
      refine hb.trans ?_
      have hnn : 0 ≤ lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹ := by
        have := lam_pos' hc0
        positivity
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
    intro x hx1 hx2
    exact hle x ⟨hx1, hx2⟩



set_option maxHeartbeats 1600000 in
theorem e7_hb3_unifOf (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce Cs Cwe : ℝ, 0 ≤ Cs → 0 ≤ Cwe →
    ∃ C₁ c1 : ℝ, 0 ≤ C₁ ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      ∀ d : ℝ, |d| ≤ 1 / 100 →
      (∀ u : ℂ, ‖UpperE8.WtipOf D P c d u‖ ≤ Cwe * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) →
      ∀ lo : ℝ, xiStar - ρ ≤ lo → lo ≤ xiStar → ∀ Xi : ℝ → ℝ, Continuous Xi → ∀ Z : Set ℝ, Z.Finite → xiStar ∉ Z →
      (∀ x : ℝ, lo ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → x ∉ Z →
        Xi x = ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k x) →
      (∀ x : ℝ, xiStar ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → x ∉ Z →
        (∀ k : ℕ, 1 ≤ k → -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ≠ airyZero k) ∧
        ∀ m : ℕ, 2 ≤ m → m ≤ Nsplit P.toCutoffParams c → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ)) →
      ∫ x in lo..xsplitOf D.toOuterTipDatum P.toCutoffParams c, ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ *
          |Xi x - Xi xiStar| * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x ≤ C₁ * c ^ (-(4 / 3) : ℝ) * Real.log c := by
  obtain ⟨νs, hνs, hνs10, Km, hdiff⟩ := xiDet_diff_sigmaOf D
  obtain ⟨ρl, hρl, hρlξ, dlU⟩ := xiDet_diff_lobe_unifOf D
  obtain ⟨ρh, hρh, hρhξ, hintU⟩ := e7_hint_unifOf D
  obtain ⟨r1, hr1, hr1ξ, swU⟩ := sigmaHat_window_unifOf D.toOuterTipDatum
  obtain ⟨ρm, hρm, hρmξ, smU⟩ := sigmaHat_le_iff_unifOf D.toOuterTipDatum
  obtain ⟨ρσ, hρσ, hρσξ, σU⟩ := sigmaHat_c1_window_unifOf D.toOuterTipDatum
  have hρ0 : 0 < min (min (min ρl ρh) (min r1 ρm)) ρσ :=
    lt_min (lt_min (lt_min hρl hρh) (lt_min hr1 hρm)) hρσ
  have hρξ : min (min (min ρl ρh) (min r1 ρm)) ρσ < xiStar :=
    lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hρlξ
  refine ⟨νs, hνs, hνs10, Km, min (min (min ρl ρh) (min r1 ρm)) ρσ, hρ0, hρξ,
    fun P hP hK hCI Ce Cs Cwe hCs hCwe => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := hν
  have hk := kTip_pos
  have hκ := kappaComb_pos
  have hν0 := P.ν0_pos
  obtain ⟨Ad, Bd2, c1d, hAd, hBd2, hc1d, hd⟩ := hdiff P hP hK hCI Ce
  obtain ⟨Al, c1l, hAl, hc1l, hlob⟩ := dlU P hν Ce
  have hmin0 : 0 < min 1 kappaComb := lt_min one_pos hκ
  set Cg : ℝ := Cwe * (min 1 kappaComb) ^ (-(3 / 2) : ℝ) with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  obtain ⟨Cn, K, c1n, hCn, hK0, hc1n, hnear⟩ := nearSite_intOf D P hν Ce Cs Cg hCs hCg0
  obtain ⟨c1h, hc1h, hint⟩ := hintU P
  obtain ⟨c1w, hc1w, hwin⟩ := swU P.toCutoffParams hν'
  obtain ⟨rs, hrs, c1x, hc1x, hxge⟩ := xsplit_geOf D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨c1m, hc1m, hmono⟩ := smU P.toCutoffParams
  obtain ⟨c1a, hc1a, harg⟩ := airyArg_xiStar_leOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1σ, hc1σ, hσc⟩ := σU P.toCutoffParams
  obtain ⟨c1u, hc1u, hU⟩ := uSiteOf_eq_chart D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨c1χ, hc1χ, hχm⟩ := UpperE8.chiTildeOf_mono D.toOuterTipDatum P.toCutoffParams hν'
  set M : ℝ := max 1 kTip with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  set T : ℝ := max 1 (23 * M ^ 2 / kappaComb ^ 3) with hT
  set σm : ℝ := 1 / kappaComb with hσm
  have hσm0 : 0 ≤ σm := by positivity
  set k4 : ℝ := kTip ^ (-(4 / 3) : ℝ) with hk4
  have hk40 : 0 ≤ k4 := by positivity
  set C1l : ℝ := Cg * (2 + 1 / ((4 / 3) * kappaComb ^ (3 / 2 : ℝ))) with hC1l
  have hC1l0 : 0 ≤ C1l := by positivity
  set Rc : ℝ := Cg * Ad * k4 * (1 + σm) * (1 + Real.log (1 + σm + T)) +
    2 * Cg * Bd2 * √(1 + σm) * √(1 + σm + T) + K * k4 * (2 + Real.log M) with hRc
  have hlogT : 0 ≤ Real.log (1 + σm + T) := Real.log_nonneg (by linarith [le_max_left (1 : ℝ) (23 * M ^ 2 / kappaComb ^ 3)])
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hRc0 : 0 ≤ Rc := by positivity
  set Lc : ℝ := 2 * (Al * k4 * ((C1l + Cg) * (1 + 1 / kappaComb) ^ (3 / 2 : ℝ))) with hLc
  have hLc0 : 0 ≤ Lc := by positivity
  set ρ : ℝ := min (min (min ρl ρh) (min r1 ρm)) ρσ with hρdef
  have hρ1 : ρ ≤ ρl := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ2 : ρ ≤ ρh := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ3 : ρ ≤ r1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ ≤ ρm := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ5 : ρ ≤ ρσ := min_le_right _ _
  refine ⟨Rc + Lc, max (max (max (max c1d c1l) (max c1n c1h)) (max (max c1w c1x) (max c1m c1a)))
    (max (max (max c1σ c1u) (max c1χ 3)) (4 / P.ν0)), by positivity, ?_, ?_⟩
  · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left hc1d)))
  intro c hc hH hdisp d hd1 hWenv lo hlo1 hlo2 Xi hXi Z hZfin hξZ hXiZ hZ
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcd, hcl⟩, ⟨hcn, hch⟩⟩, ⟨⟨hcw, hcx⟩, ⟨hcm, hca⟩⟩⟩, ⟨⟨⟨hcσ, hcu⟩, ⟨hcχ, hc3⟩⟩, hc4⟩⟩ := hc
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := lam_pos7 hc0
  have hcN : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  obtain ⟨hN1, hN2⟩ := nsplit_ge P.toCutoffParams hcN
  have hN2' : 2 ≤ Nsplit P.toCutoffParams c := by
    have h4 : 4 ≤ P.ν0 * c := by rwa [div_le_iff₀ hν0, mul_comm] at hc4
    have : (2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨hXs1, hwd⟩ := hwin c hcw
  have hXge : xiStar ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c := by linarith [hxge c hcx]
  have hNle : (Nsplit P.toCutoffParams c : ℝ) ≤ M * c := by
    have h1 : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    have h2 : P.ν0 * c ≤ kTip / 10 * c := mul_le_mul_of_nonneg_right hν hc0.le
    have h3 : kTip ≤ M := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h3 hc0.le]
  have hsX : kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (xsplitOf D.toOuterTipDatum P.toCutoffParams c) =
      -airyZero (Nsplit P.toCutoffParams c) := by
    have h1 := hU c hcu (Nsplit P.toCutoffParams c) hN2' (by omega)
    have h2 : UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c) = airyZero (Nsplit P.toCutoffParams c) := by
      unfold UpperE8.uSiteOf; exact if_pos (le_refl _)
    rw [h2] at h1
    show kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ)) = _
    linarith
  obtain ⟨hs0, hsT⟩ := sigmaX_le (c := c) (M := M) hκ hsX (airyZero_abs_cube_bounds hN2').2 hNle hM1
    (by linarith) (by linarith [airyZero_neg (Nsplit P.toCutoffParams c)])
  set X := xsplitOf D.toOuterTipDatum P.toCutoffParams c with hX
  set N := Nsplit P.toCutoffParams c with hN
  set σ := sigmaHatOf D.toOuterTipDatum P.toCutoffParams c with hσ
  have hsub1 : ∀ x, lo ≤ x → x ≤ X → x ∈ Icc (xiStar - ρσ) (xiStar + 2) ∧ x ∈ Icc (xiStar - ρm) (xiStar + 2) :=
    fun x h1 h2 => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hder : ∀ x, lo ≤ x → x ≤ X → HasDerivAt σ (deriv σ x) x ∧ 0 ≤ deriv σ x := by
    intro x h1 h2
    obtain ⟨d', hd', hpos⟩ := hwd x (by linarith) h2
    rw [hd'.deriv]; exact ⟨hd', hpos.le⟩
  obtain ⟨hσcont, hσ'cont⟩ := hσc c hcσ
  have hsubI : ∀ a b, xiStar - ρ ≤ a → b ≤ X → Icc a b ⊆ Icc (xiStar - ρσ) (xiStar + 2) :=
    fun a b ha hb x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmo : ∀ x y, lo ≤ x → x ≤ y → y ≤ X → σ x ≤ σ y := fun x y h1 h2 h3 =>
    (hmono c hcm x (hsub1 x h1 (h2.trans h3)).2 y (hsub1 y (h1.trans h2) h3).2).1 h2
  have hA := harg c hca
  have hσup : σ xiStar ≤ σm := by
    have := (abs_le.1 hA).2
    rw [hσm, le_div_iff₀ hκ]; linarith [mul_comm kappaComb (σ xiStar)]
  have hσlow : -σm ≤ σ xiStar := by
    have := (abs_le.1 hA).1
    have h2 : -σm = (-1) / kappaComb := by rw [hσm]; ring
    rw [h2, div_le_iff₀ hκ]; linarith [mul_comm kappaComb (σ xiStar)]
  have hWreal : ∀ s : ℝ, ‖UpperE8.WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)‖ ≤ Cg * (1 + |s|) ^ (-(3 / 2) : ℝ) :=
    fun s => wtip_env_realOf D hCwe hWenv s
  have hWbd : ∀ s : ℝ, ‖UpperE8.WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)‖ ≤ Cg := fun s => (hWreal s).trans (by
    have : (1 + |s|) ^ (-(3 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg s]) (by norm_num)
    nlinarith)
  have hWC : ∀ a b, xiStar - ρ ≤ a → b ≤ X →
      ContinuousOn (fun x => ‖UpperE8.WtipOf D P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖) (Icc a b) := fun a b ha hb =>
    ((continuous_WtipOf D P c d).comp_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.mul (hσcont.mono (hsubI a b ha hb))).neg))).norm
  have hint_full := hint c d hch Xi hXi lo X (by linarith) (hlo2.trans hXge) (by linarith)
  have hI1 := hint_full.mono_set (c := lo) (d := xiStar)
    (by rw [uIcc_of_le hlo2, uIcc_of_le (hlo2.trans hXge)]; exact Icc_subset_Icc le_rfl hXge)
  have hI2 := hint_full.mono_set (c := xiStar) (d := X)
    (by rw [uIcc_of_le hXge, uIcc_of_le (hlo2.trans hXge)]; exact Icc_subset_Icc hlo2 le_rfl)
  obtain ⟨hNint, hNpt, hNbd⟩ := hnear c hcn hH hdisp d hd1 hWbd Z hZfin hZ
  have hxe : ∀ x, lo ≤ x → x ≤ X → x ∉ Z → |Xi x - Xi xiStar| =
      |∑ k ∈ Finset.Icc 2 (2 * N), XiDetOf D P c k x - ∑ k ∈ Finset.Icc 2 (2 * N), XiDetOf D P c k xiStar| := by
    intro x h1 h2 h3
    rw [hXiZ x h1 h2 h3, hXiZ xiStar hlo2 hXge hξZ]
  have hDb : ∀ x ∈ Icc xiStar X, x ∉ Z → |Xi x - Xi xiStar| ≤
      ((Ad * lam c ^ 2) * (1 + |σ x|) ^ (1 / 2 : ℝ) + (Bd2 * c ^ (-(5 / 3) : ℝ)) * (1 + |σ x|)) +
        nearNfOf D P c Cn N x := by
    intro x hx hxZ
    obtain ⟨n', hn2, hnN, hnl, hnr⟩ := xcell_exists hN2' (chiTildeOf D.toOuterTipDatum P.toCutoffParams c)
      (fun a b ha hab => (hχm c hcχ).1 (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab) hx.2
    have h1 := hd c hcd hH n' x hn2 hnN hx.1 hnl hnr
    have h2 := hNpt x hx.1 hx.2 hxZ n' hn2 hnN hnl hnr
    rw [hxe x (hlo2.trans hx.1) hx.2 hxZ]
    linarith
  have hR := integral_clause_split_ae hXge (σ := σ) (σ' := deriv σ)
    (Wf := fun x => ‖UpperE8.WtipOf D P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖) (Df := fun x => |Xi x - Xi xiStar|)
    (Nf := nearNfOf D P c Cn N) (σm := σm) (Cg := Cg) (A := Ad * lam c ^ 2) (B := Bd2 * c ^ (-(5 / 3) : ℝ))
    (Z := Z) hZfin hσm0 hCg0 (by positivity) (by positivity)
    (fun x hx => (hder x (hlo2.trans hx.1) hx.2).1)
    (hσ'cont.mono (hsubI _ _ (by linarith) le_rfl))
    (fun x hx => (hder x (hlo2.trans hx.1) hx.2).2)
    (fun x hx => by
      have := hmo xiStar x hlo2 hx.1 hx.2
      linarith)
    (hWC _ _ (by linarith) le_rfl) (fun x _ => norm_nonneg _) (fun x _ => hWreal (σ x)) hDb hI2 hNint
  have hlogc : 1 ≤ Real.log c := by
    have : Real.exp 1 ≤ c := by
      have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log c := Real.log_le_log (Real.exp_pos 1) this
  have hq : 0 < c ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hL2 : lam c ^ 2 = k4 * c ^ (-(4 / 3) : ℝ) := by
    rw [UpperE1.lam_eq hc0, mul_pow, hk4, ← Real.rpow_natCast (kTip ^ _) 2, ← Real.rpow_natCast (c ^ _) 2,
      ← Real.rpow_mul hk.le, ← Real.rpow_mul hc0.le]
    norm_num
  have hRs := right_scalar (c := c) (L2 := lam c ^ 2) (σm := σm) (s := σ X) (Cg := Cg) (Ad := Ad) (Bd2 := Bd2)
    (K := K) (T := T) (k4 := k4) (M := M) (N := N) hc3 hL2 hk40 hσm0 hCg0 hAd hBd2 hK0
    (le_max_left _ _) hs0 hsT hNle hM1 (by omega)
  -- lobe
  have hLob := lobe_integral_bound (lo := lo) (X0 := xiStar) hlo2 (σ := σ) (σ' := deriv σ)
    (Wf := fun x => ‖UpperE8.WtipOf D P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖) (κ := kappaComb) (C1 := C1l) (C2 := Cg)
    (A := Al * lam c ^ 2) hκ hC1l0 hCg0 (by positivity)
    (fun x hx => (hder x hx.1 (hx.2.trans hXge)).1)
    (hσ'cont.mono (hsubI _ _ (by linarith) hXge))
    (fun x hx => (hder x hx.1 (hx.2.trans hXge)).2)
    (fun x hx => (hmo x xiStar hx.1 hx.2 hXge).trans hσup)
    (hWC _ _ (by linarith) hXge) (fun x _ => norm_nonneg _)
    (fun x hx hs => wtip_env_lobeOf D hCwe hWenv (σ x) hs) (fun x _ => hWreal (σ x))
  have hLle : ∫ x in lo..xiStar, ‖UpperE8.WtipOf D P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| * deriv σ x ≤
      ∫ x in lo..xiStar, ‖UpperE8.WtipOf D P c d ((-(kappaComb * σ x) : ℝ) : ℂ)‖ * ((Al * lam c ^ 2) * (1 + |σ x|)) *
        deriv σ x := by
    refine intervalIntegral.integral_mono_ae_restrict hlo2 hI1 ?_ ?_
    · exact ContinuousOn.intervalIntegrable_of_Icc hlo2 (((hWC _ _ (by linarith) hXge).mul
        (continuousOn_const.mul (continuousOn_const.add
          (hσcont.mono (hsubI _ _ (by linarith) hXge)).abs))).mul (hσ'cont.mono (hsubI _ _ (by linarith) hXge)))
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (hZfin.countable.ae_notMem volume)] with x hx hxZ
      have h1 := hlob c hcl hH x (by linarith [hx.1]) hx.2
      rw [← hxe x hx.1 (hx.2.trans hXge) hxZ] at h1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        (hder x hx.1 (hx.2.trans hXge)).2
  have hLq : 2 * ((Al * lam c ^ 2) * ((C1l + Cg) * (1 + 1 / kappaComb) ^ (3 / 2 : ℝ))) =
      Lc * c ^ (-(4 / 3) : ℝ) := by rw [hL2, hLc]; ring
  have hLq2 : Lc * c ^ (-(4 / 3) : ℝ) ≤ Lc * c ^ (-(4 / 3) : ℝ) * Real.log c := by
    calc Lc * c ^ (-(4 / 3) : ℝ) = Lc * c ^ (-(4 / 3) : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogc (mul_nonneg hLc0 hq.le)
  have hRs' : Cg * (Ad * lam c ^ 2) * (1 + σm) * Real.log (1 + σm + σ X) +
      2 * (Cg * (Bd2 * c ^ (-(5 / 3) : ℝ)) * √(1 + σm)) * √(1 + σm + σ X) +
        K * lam c ^ 2 * (1 + Real.log N) ≤ Rc * c ^ (-(4 / 3) : ℝ) * Real.log c := hRs
  have hfin : (Rc + Lc) * c ^ (-(4 / 3) : ℝ) * Real.log c =
      Rc * c ^ (-(4 / 3) : ℝ) * Real.log c + Lc * c ^ (-(4 / 3) : ℝ) * Real.log c := by ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  beta_reduce at hR hLob
  linarith only [hLle, hLob, hLq, hLq2, hRs', hR, hNbd, hfin]



/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_assembly_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_assembly_unifOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_hb3_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_hb3_unifOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
