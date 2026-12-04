module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Of
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TipArg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Window
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiDet
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PointSum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Dense
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiStar2N
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiSite

/-!
# FIVE-U package E7, part 42: assembly of `E_win = E_sm + Ξ` (E7.6 reduced to the smooth part)

With `K = 2N - 1`, `Esm2 := EsmK K + Σ_{j<K} GPair_{j+2}` (the smooth object of E7.6) and `E` the continuous function of
`e7_E_window`, `ewin_split_det` gives `E - Esm2 = Σ_{k=2}^{2N} XiDet_k` off a finite exceptional set `Z` (the sites and the
points where `-κσ̂` is an Airy zero or `a_1 - d`).  `e7_assembly` then yields, for any continuous `Esm` equal to `Esm2` on
the window: `|E - Esm| ≤ C(λ(1+|σ̂|)^{-1/2} + 1/c)` on the window (by `xiDet_sum_window` and `le_on_Icc_of_off_finite`) and
`|E(ξ_*) - Esm(ξ_*)| ≤ C/c` (by `xiDet_xiStar_sum2N_of_data`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.Special

/-- The smooth object of E7.6: `Esm2 = EsmK (2N-1) + Σ_{j<2N-1} GPair_{j+2}` (`E_sm` of the TeX, up to the cutoff
extension). -/
noncomputable def Esm2 (P : UpperParams) (c d x : ℝ) : ℝ :=
  EsmK P c d (2 * Nsplit P.toCutoffParams c - 1) x +
    ∑ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1), GPair P c (j + 2) x

/-- The points of the window where `Esm2` has junk (`log 0 = 0`) values: `-κσ̂(x)` an Airy zero (the terms `2 log Ai(u)`, `2 log(u - a_k)` are
both junk there, so `Esm2` has a removable jump of `2 log |Ai'(a_k)|`) or `x` a chart site (`GPair`).  `Esm2` is only the smooth function
`Esm` OFF this set. -/
def Bad7 (P : UpperParams) (c x : ℝ) : Prop :=
  (∃ k : ℕ, 1 ≤ k ∧ -(kappaComb * sigmaHat P.toCutoffParams c x) = airyZero k) ∨
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ Nsplit P.toCutoffParams c ∧ x = chiTilde P.toCutoffParams c (m : ℝ)

set_option maxHeartbeats 600000 in
theorem e7_assembly : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 1 ≤ c1 ∧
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
  obtain ⟨νs, hνs, hνs10, Km, hsum⟩ := xiDet_sum_window
  refine ⟨νs, hνs, hνs10, Km, fun P hP hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := hν
  have hk := kTip_pos
  have hKd := P.Kδ_pos
  obtain ⟨ρs, Cs, c1s, hρs, hρsξ, hCs, hc1s, hsw⟩ := hsum P hP hK hCI Ce
  obtain ⟨r1, hr1, hr1ξ, c1w, hc1w, hwin⟩ := e7_E_window P hν'
  obtain ⟨C2, c12, hC2, h2N⟩ := xiDet_xiStar_sum2N_of_data P hν' (Ce := Ce)
  obtain ⟨E0, B0, Lc, c1d, hE0, hB0, hLc, hc1d, hsd⟩ := xiDet_site_data P hν' (Ce := Ce)
  obtain ⟨ρt, c1t, hρt, hρtξ, hc1t, htau⟩ := tauHat_sub_ge P.toCutoffParams
  obtain ⟨r1m, hr1m, hr1mξ, c1m, hc1m, hM⟩ := sigmaHat_strictMonoOn P.toCutoffParams hν'
  obtain ⟨r1c, hr1c, hr1cξ, c1c, hc1c, hW⟩ := sigmaHat_window P.toCutoffParams hν'
  obtain ⟨r1a, hr1a, hr1aξ, c1a, hc1a, hT⟩ := tred_spec P.toCutoffParams hν'
  obtain ⟨c1s', hc1s', hS⟩ := sred_spec P hν'
  obtain ⟨c1n, hc1n, hnN⟩ := tail_numer_pos P hν'
  obtain ⟨c1u, hc1u, hU⟩ := uSite_eq_chart P.toCutoffParams hν'
  obtain ⟨c1v, hc1v, hV⟩ := u1_eq_chart P.toCutoffParams
  obtain ⟨rg, hrg, c1g, hc1g, hg⟩ := UpperE1.xsplit_ge P.toCutoffParams hν'
  obtain ⟨c1M, hc1M, hMc⟩ := UpperE1.invMc_le P.toCutoffParams
  obtain ⟨c1x, hc1x, hxarg⟩ := airyArg_xiStar_le P.toCutoffParams
  have hρ0 : 0 < min (min (min r1 ρs) (min ρt r1m)) (min r1c r1a) :=
    lt_min (lt_min (lt_min hr1 hρs) (lt_min hρt hr1m)) (lt_min hr1c hr1a)
  set ρ := min (min (min r1 ρs) (min ρt r1m)) (min r1c r1a) with hρdef
  have hρ1 : ρ ≤ r1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ2 : ρ ≤ ρs := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ3 : ρ ≤ ρt := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ ≤ r1m := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ5 : ρ ≤ r1c := (min_le_right _ _).trans (min_le_left _ _)
  have hρ6 : ρ ≤ r1a := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, max Cs C2, c1s + max c12 1 + c1w + c1d + c1t + c1m + c1c + c1a + c1s' + c1n + c1u + c1v + c1g + c1M + c1x +
    ((21 * P.Kδ) ^ 2 + 1), hρ0, lt_of_le_of_lt hρ1 hr1ξ, le_trans hCs (le_max_left _ _), by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1], ?_⟩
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

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_assembly

/-- **`E7Body` from the split.**  Given the continuous `E` (identity on the window), a `C¹` function `Esm` with
`|Esm| + |Esm'| ≤ C₂/c` on the window, and for `Xi := E - Esm` the pointwise clauses (`e7_assembly`) and the integral
clause, `E7Body rs C P c d` holds for every `C ≥ C₁ + C₂`.  This is the last mechanical step of `E7`: what remains is
E7.6 (`Esm`) and the integral clause. -/
theorem e7Body_of_split {rs C C₁ C₂ : ℝ} {P : UpperParams} {c d : ℝ} (hc : 1 < c) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC : C₁ + C₂ ≤ C) (E Esm : ℝ → ℝ) (hE : Continuous E) (hEsm : ContDiff ℝ 1 Esm)
    (hid : ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P.toCutoffParams c →
      uProf P c d x * Real.exp (c * Lfun x) = prefE7 P c d x * Real.exp (tipE7 c x + E x))
    (hEs : ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P.toCutoffParams c → |Esm x| + |deriv Esm x| ≤ C₂ / c)
    (hb1 : |E xiStar - Esm xiStar| ≤ C₁ / c)
    (hb2 : ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P.toCutoffParams c →
      |E x - Esm x| ≤ C₁ * (lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹))
    (hint : IntervalIntegrable (fun x =>
      ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ *
        |(E x - Esm x) - (E xiStar - Esm xiStar)| * deriv (sigmaHat P.toCutoffParams c) x) volume (xiStar - rs)
        (xsplit P.toCutoffParams c))
    (hb3 : ∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
      ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ *
        |(E x - Esm x) - (E xiStar - Esm xiStar)| * deriv (sigmaHat P.toCutoffParams c) x ≤
      C₁ * c ^ (-(4 / 3) : ℝ) * Real.log c) :
    E7Body rs C P c d := by
  have hc0 : 0 < c := by linarith
  have hlam : 0 ≤ lam c := (lam_pos' hc0).le
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc.le
  have hcr : 0 ≤ c⁻¹ := by positivity
  refine ⟨Esm, fun x => E x - Esm x, hEsm, hE.sub hEsm.continuous, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    exact hint
  · intro x hx1 hx2
    rw [hid x hx1 hx2]
    unfold prefE7 tipE7
    simp only [add_sub_cancel]
  · intro x hx1 hx2
    have hw : 0 ≤ lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) :=
      mul_nonneg hlam (Real.rpow_nonneg (by positivity) _)
    have h2 := hb2 x hx1 hx2
    have h3 := hEs x hx1 hx2
    have h4 : |Esm x| ≤ C₂ / c := by linarith [abs_nonneg (deriv Esm x)]
    have hdiv : C₂ / c = C₂ * c⁻¹ := div_eq_mul_inv _ _
    refine ⟨?_, ?_, ?_⟩
    · calc |Esm x| + |deriv Esm x| ≤ C₂ / c := h3
        _ ≤ C / c := by gcongr; linarith
    · calc |E x - Esm x| ≤ _ := h2
        _ ≤ C * (lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) := by
          nlinarith only [mul_nonneg (sub_nonneg.2 hC) (add_nonneg hcr hw), mul_nonneg hC₁ hw, mul_nonneg hC₁ hcr, mul_nonneg hC₂ hw, mul_nonneg hC₂ hcr, hC]
    · have e : Esm x + (E x - Esm x) = E x := by ring
      simp only [e]
      calc |E x| = |(E x - Esm x) + Esm x| := by ring_nf
        _ ≤ |E x - Esm x| + |Esm x| := abs_add_le _ _
        _ ≤ C₁ * (lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) + C₂ * c⁻¹ := by
          rw [← hdiv]; exact add_le_add h2 h4
        _ ≤ C * (c⁻¹ + lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ)) := by
          nlinarith only [mul_nonneg (sub_nonneg.2 hC) (add_nonneg hcr hw), mul_nonneg hC₁ hw, mul_nonneg hC₁ hcr, mul_nonneg hC₂ hw, mul_nonneg hC₂ hcr, hC]
  · show |E xiStar - Esm xiStar| ≤ C / c
    calc _ ≤ C₁ / c := hb1
      _ ≤ C / c := by gcongr; linarith
  · refine hb3.trans ?_
    have h43 : 0 ≤ c ^ (-(4 / 3) : ℝ) * Real.log c := mul_nonneg (Real.rpow_nonneg hc0.le _) hlog
    nlinarith only [mul_nonneg (sub_nonneg.2 (show C₁ ≤ C by linarith)) h43, mul_nonneg hC₂ h43]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7Body_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7Body_of_split

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The points of the window where `Esm2` has junk (`log 0 = 0`) values: `-κσ̂(x)` an Airy zero (the terms `2 log Ai(u)`, `2 log(u - a_k)` are
both junk there, so `Esm2` has a removable jump of `2 log |Ai'(a_k)|`) or `x` a chart site (`GPair`).  `Esm2` is only the smooth function
`Esm` OFF this set. -/
def Bad7Of (D : OuterTipDatum) (P : UpperParams) (c x : ℝ) : Prop :=
  (∃ k : ℕ, 1 ≤ k ∧ -(kappaComb * sigmaHatOf D P.toCutoffParams c x) = airyZero k) ∨
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ Nsplit P.toCutoffParams c ∧ x = chiTildeOf D P.toCutoffParams c (m : ℝ)




/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The smooth object of E7.6: `Esm2 = EsmK (2N-1) + Σ_{j<2N-1} GPair_{j+2}` (`E_sm` of the TeX, up to the cutoff
extension). -/
noncomputable def Esm2Of (D : UpperDatum) (P : UpperParams) (c d x : ℝ) : ℝ :=
  EsmKOf D P c d (2 * Nsplit P.toCutoffParams c - 1) x +
    ∑ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1), GPairOf D P c (j + 2) x


set_option maxHeartbeats 600000 in
theorem e7_assemblyOf (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 1 ≤ c1 ∧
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
  obtain ⟨νs, hνs, hνs10, Km, hsum⟩ := xiDet_sum_windowOf D
  refine ⟨νs, hνs, hνs10, Km, fun P hP hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := hν
  have hk := kTip_pos
  have hKd := P.Kδ_pos
  obtain ⟨ρs, Cs, c1s, hρs, hρsξ, hCs, hc1s, hsw⟩ := hsum P hP hK hCI Ce
  obtain ⟨r1, hr1, hr1ξ, c1w, hc1w, hwin⟩ := e7Of_E_window D P hν'
  obtain ⟨C2, c12, hC2, h2N⟩ := xiDet_xiStar_sum2N_of_dataOf D P hν' (Ce := Ce)
  obtain ⟨E0, B0, Lc, c1d, hE0, hB0, hLc, hc1d, hsd⟩ := xiDet_site_dataOf D P hν' (Ce := Ce)
  obtain ⟨ρt, c1t, hρt, hρtξ, hc1t, htau⟩ := tauHat_sub_geOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨r1m, hr1m, hr1mξ, c1m, hc1m, hM⟩ := sigmaHatOf_strictMonoOn D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨r1c, hr1c, hr1cξ, c1c, hc1c, hW⟩ := sigmaHatOf_window D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨r1a, hr1a, hr1aξ, c1a, hc1a, hT⟩ := tredOf_spec D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨c1s', hc1s', hS⟩ := sred_specOf D P hν'
  obtain ⟨c1n, hc1n, hnN⟩ := tail_numer_posOf D P hν'
  obtain ⟨c1u, hc1u, hU⟩ := uSiteOf_eq_chart D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨c1v, hc1v, hV⟩ := u1Of_eq_chart D.toOuterTipDatum P.toCutoffParams
  obtain ⟨rg, hrg, c1g, hc1g, hg⟩ := UpperE1.xsplit_geOf D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨c1M, hc1M, hMc⟩ := UpperE1.invMcOf_le D.toOuterStripDatum P.toCutoffParams
  obtain ⟨c1x, hc1x, hxarg⟩ := airyArg_xiStar_leOf D.toOuterTipDatum P.toCutoffParams
  have hρ0 : 0 < min (min (min r1 ρs) (min ρt r1m)) (min r1c r1a) :=
    lt_min (lt_min (lt_min hr1 hρs) (lt_min hρt hr1m)) (lt_min hr1c hr1a)
  set ρ := min (min (min r1 ρs) (min ρt r1m)) (min r1c r1a) with hρdef
  have hρ1 : ρ ≤ r1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ2 : ρ ≤ ρs := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ3 : ρ ≤ ρt := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ ≤ r1m := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ5 : ρ ≤ r1c := (min_le_right _ _).trans (min_le_left _ _)
  have hρ6 : ρ ≤ r1a := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, max Cs C2, c1s + max c12 1 + c1w + c1d + c1t + c1m + c1c + c1a + c1s' + c1n + c1u + c1v + c1g + c1M + c1x +
    ((21 * P.Kδ) ^ 2 + 1), hρ0, lt_of_le_of_lt hρ1 hr1ξ, le_trans hCs (le_max_left _ _), by linarith [sq_nonneg (21 * P.Kδ), le_max_left c12 1, le_max_right c12 1], ?_⟩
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


/-- **`E7Body` from the split.**  Given the continuous `E` (identity on the window), a `C¹` function `Esm` with
`|Esm| + |Esm'| ≤ C₂/c` on the window, and for `Xi := E - Esm` the pointwise clauses (`e7_assembly`) and the integral
clause, `E7Body rs C P c d` holds for every `C ≥ C₁ + C₂`.  This is the last mechanical step of `E7`: what remains is
E7.6 (`Esm`) and the integral clause. -/
theorem e7Body_of_splitOf (D : UpperDatum) {rs C C₁ C₂ : ℝ} {P : UpperParams} {c d : ℝ} (hc : 1 < c) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC : C₁ + C₂ ≤ C) (E Esm : ℝ → ℝ) (hE : Continuous E) (hEsm : ContDiff ℝ 1 Esm)
    (hid : ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
      uProfOf D P c d x * Real.exp (c * Lfun x) = prefE7Of D P c d x * Real.exp (tipE7 c x + E x))
    (hEs : ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → |Esm x| + |deriv Esm x| ≤ C₂ / c)
    (hb1 : |E xiStar - Esm xiStar| ≤ C₁ / c)
    (hb2 : ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
      |E x - Esm x| ≤ C₁ * (lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹))
    (hint : IntervalIntegrable (fun x =>
      ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ *
        |(E x - Esm x) - (E xiStar - Esm xiStar)| * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) volume (xiStar - rs)
        (xsplitOf D.toOuterTipDatum P.toCutoffParams c))
    (hb3 : ∫ x in (xiStar - rs)..(xsplitOf D.toOuterTipDatum P.toCutoffParams c),
      ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ *
        |(E x - Esm x) - (E xiStar - Esm xiStar)| * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x ≤
      C₁ * c ^ (-(4 / 3) : ℝ) * Real.log c) :
    E7BodyOf D rs C P c d := by
  have hc0 : 0 < c := by linarith
  have hlam : 0 ≤ lam c := (lam_pos' hc0).le
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc.le
  have hcr : 0 ≤ c⁻¹ := by positivity
  refine ⟨Esm, fun x => E x - Esm x, hEsm, hE.sub hEsm.continuous, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    exact hint
  · intro x hx1 hx2
    rw [hid x hx1 hx2]
    unfold prefE7Of tipE7
    simp only [add_sub_cancel]
  · intro x hx1 hx2
    have hw : 0 ≤ lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) :=
      mul_nonneg hlam (Real.rpow_nonneg (by positivity) _)
    have h2 := hb2 x hx1 hx2
    have h3 := hEs x hx1 hx2
    have h4 : |Esm x| ≤ C₂ / c := by linarith [abs_nonneg (deriv Esm x)]
    have hdiv : C₂ / c = C₂ * c⁻¹ := div_eq_mul_inv _ _
    refine ⟨?_, ?_, ?_⟩
    · calc |Esm x| + |deriv Esm x| ≤ C₂ / c := h3
        _ ≤ C / c := by gcongr; linarith
    · calc |E x - Esm x| ≤ _ := h2
        _ ≤ C * (lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) := by
          nlinarith only [mul_nonneg (sub_nonneg.2 hC) (add_nonneg hcr hw), mul_nonneg hC₁ hw, mul_nonneg hC₁ hcr, mul_nonneg hC₂ hw, mul_nonneg hC₂ hcr, hC]
    · have e : Esm x + (E x - Esm x) = E x := by ring
      simp only [e]
      calc |E x| = |(E x - Esm x) + Esm x| := by ring_nf
        _ ≤ |E x - Esm x| + |Esm x| := abs_add_le _ _
        _ ≤ C₁ * (lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) + C₂ * c⁻¹ := by
          rw [← hdiv]; exact add_le_add h2 h4
        _ ≤ C * (c⁻¹ + lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ)) := by
          nlinarith only [mul_nonneg (sub_nonneg.2 hC) (add_nonneg hcr hw), mul_nonneg hC₁ hw, mul_nonneg hC₁ hcr, mul_nonneg hC₂ hw, mul_nonneg hC₂ hcr, hC]
  · show |E xiStar - Esm xiStar| ≤ C / c
    calc _ ≤ C₁ / c := hb1
      _ ≤ C / c := by gcongr; linarith
  · refine hb3.trans ?_
    have h43 : 0 ≤ c ^ (-(4 / 3) : ℝ) * Real.log c := mul_nonneg (Real.rpow_nonneg hc0.le _) hlog
    nlinarith only [mul_nonneg (sub_nonneg.2 (show C₁ ≤ C by linarith)) h43, mul_nonneg hC₂ h43]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_assemblyOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_assemblyOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7Body_of_splitOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7Body_of_splitOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
