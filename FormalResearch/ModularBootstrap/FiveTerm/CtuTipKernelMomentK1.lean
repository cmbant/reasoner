module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelMoment
public import FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelCutAlg

/-!
# `ctu:tip-kernel` (2): the linear moment at the paper's cut `K_1 = ⌊N_split/2⌋`

`CtuTipKernelMoment.linear_moment_cut` is the linear moment at `K = 2 N_split`.  Here the cut `K_1 = ⌊N_split/2⌋` of
`cts:regionII-floor` is obtained by a difference of cuts.  With `g = y - ξ_*`, `g = t(τ̂ - τ̂(ξ_*)) + g₂` (`t = 1/τ̂'(ξ_*)`,
`g₂` = `g2funOf`), and `Lin(K) = (χ'_1 - ξ_*) + 2∑_{k=2}^K (χ̃_k - ξ_*) - ∫_{(ξ_*, χ^sh_{K+1/2}]} 2 M_c' (y - ξ_*)`:

* `Lin(K) = R_0 + P_g(K)`, `R_0` independent of `K` (change of variables `chiSh_cov_IocOf` and the union of `(ξ_*, χ^sh_1]` and `(χ^sh_1, χ^sh_{K+1/2}]`);
* `P_g = t P_τ̂ + P_{g₂} + t τ̂(ξ_*)` (`CtuTipKernelCutAlg.pf_decomp`);
* `P_τ̂(K) - P_τ̂(2N) = O(1/c)` from `tip_linear_momentOf` (at `K_1 ≤ N_split`) and `tip_linear_moment_extOf` (at `2N_split`);
* `P_{g₂}(K) = 2 ∑ (g₂(χ̃_k) - ∫_{cell} g₂∘χ^sh) - 2 ∫_1^{3/2} g₂∘χ^sh`, the sum `O(1/c)` by `piece_sitesOf` at every `K ≤ 2N_split`
  (`g2_sites_cut`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelMomentK1

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.FiveTerm.UpperE2
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.ModularBootstrap.FiveTerm.UpperE7
  FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.Special
  FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelCutAlg

/-- **Comb sites against cells for `g₂`, at every cut `K ≤ 2 N_split`** (`g = y - ξ_*`). -/
theorem g2_sites_cut (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ A c1 : ℝ, 0 ≤ A ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ K : ℕ, K ≤ 2 * Nsplit P c →
      |∑ k ∈ Finset.Icc 2 K, (g2funOf D P c (fun y => y - xiStar) (chiTildeOf D P c k) -
          ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2),
            g2funOf D P c (fun y => y - xiStar) (chiShOf D.toOuterStripDatum P c t))| ≤ A * c⁻¹ := by
  obtain ⟨M, c1g, hM, hc1g, hjet⟩ := g2_jetOf D P
  obtain ⟨c1w, hc1w, hwin⟩ := chiSh_windowOf D P hν
  obtain ⟨Ks, c1s, hKs, hc1s, hsites⟩ := piece_sitesOf D P hν
  obtain ⟨Bt, Kw, hBt, hKw, c1t, hc1t, htd⟩ := tilde_derivsOf D P hν
  refine ⟨(1 + 4 * M) * Ks, max (max c1g c1w) (max c1s c1t),
    by positivity, le_trans hc1g ((le_max_left _ _).trans (le_max_left _ _)), fun c hc K hKN => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcg, hcw⟩, hcs, hct⟩ := hc
  have hc0 : 0 < c := by linarith [hc1g.trans' (le_refl 1) |>.trans hcg]
  have hg2 : ContDiffOn ℝ 2 (fun y : ℝ => y - xiStar) kerWin := by fun_prop
  have hder : ∀ y : ℝ, deriv (fun y : ℝ => y - xiStar) y = 1 := fun y => by simp
  have hder2 : ∀ y : ℝ, deriv (deriv (fun y : ℝ => y - xiStar)) y = 0 := fun y => by
    have : deriv (fun y : ℝ => y - xiStar) = fun _ => 1 := funext hder
    rw [this]; simp
  obtain ⟨hz0, hz1, hz⟩ := hjet c hcg (fun y => y - xiStar) 1 zero_le_one hg2
    (fun y _ => by rw [hder, hder2]; simp)
  obtain ⟨hN1', hw⟩ := hwin c hcw
  set A : ℝ := 1 * (1 + 4 * M) with hA
  have hA0 : 0 ≤ A := by positivity
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  have hKr : (K : ℝ) ≤ 2 * (Nsplit P c : ℝ) := by exact_mod_cast hKN
  have hN1 : (1 : ℝ) ≤ (Nsplit P c : ℝ) := by exact_mod_cast hN1'
  have := hsites c hcs K hKN (g2funOf D P c (fun y => y - xiStar)) (g2d1Of D P c (fun y => y - xiStar))
    (g2d2Of D P c (fun y => y - xiStar)) A (xiStar + 1) hA0 (fun t ht => ?_) (fun k hk' => ?_) (fun y hy => ?_)
  · have e : (1 + 4 * M) * Ks * c⁻¹ = A * Ks * c⁻¹ := by rw [hA]; ring
    rw [e]; exact this
  · have : t ≤ 2 * (Nsplit P c : ℝ) + 1 / 2 := by linarith [ht.2]
    exact (hw t (by linarith [ht.1]) this).2
  · obtain ⟨t1, t2, t3, -, -, hchi⟩ := htd c hct
    have hk2N : (k : ℝ) ≤ 2 * (Nsplit P c : ℝ) := by
      have := (Finset.mem_Icc.mp hk').2
      have h2 : (k : ℝ) ≤ K := by exact_mod_cast this
      linarith
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk').1; omega : 1 ≤ k)
    exact (hchi (k : ℝ) hk1 hk2N).2.1
  · obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := hz y ⟨hy1.le, hy2⟩
    refine ⟨h1, h2, h3.trans ?_, h4⟩
    have : 0 ≤ y - xiStar := by linarith
    nlinarith only [hA0, hci, this]

/-- **Splitting `(ξ_*, χ^sh_{K+1/2}]`**: for `g = y - ξ_*`, `1 ≤ K ≤ 2 N_split`. -/
theorem int_split_cut (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ K : ℕ, 1 ≤ K → K ≤ 2 * Nsplit P c →
      (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c ((K : ℝ) + 1 / 2)),
          2 * deriv (McOf D.toOuterStripDatum P c) y * (y - xiStar)) =
        (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1),
          2 * deriv (McOf D.toOuterStripDatum P c) y * (y - xiStar)) +
        2 * ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), (chiShOf D.toOuterStripDatum P c a - xiStar) := by
  obtain ⟨c1w, hc1w, hwin⟩ := chiSh_windowOf D P hν
  obtain ⟨c1v, hc1v, hcov⟩ := chiSh_cov_IocOf D P
  have hKd := P.Kδ_pos
  refine ⟨max (max c1w c1v) ((16 * P.Kδ) ^ 2 + 1), le_trans hc1w ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc K hK1 hKN => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcw, hcv⟩, hc4⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hc4
  obtain ⟨hN1', hw⟩ := hwin c hcw
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKN' : (K : ℝ) ≤ 2 * (Nsplit P c : ℝ) := by exact_mod_cast hKN
  have hb : (1 : ℝ) ≤ (K : ℝ) + 1 / 2 := by linarith
  have hgc : ContinuousOn (fun y : ℝ => y - xiStar) (Ioi xiStar) := by fun_prop
  obtain ⟨hle, hIc1, hIc2⟩ := hcov c hcv ((K : ℝ) + 1 / 2) hb _ hgc
  obtain ⟨hlt1, -⟩ := hw 1 le_rfl (by linarith)
  have hmtip : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y)
      (Ioc xiStar (chiShOf D.toOuterStripDatum P c 1)) :=
    (integrableOn_deriv_McOf_Ioc D.toOuterStripDatum P (x := chiShOf D.toOuterStripDatum P c 1) rfl hδ0 hδ1).const_mul 2
  have hAint : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * (y - xiStar))
      (Ioc xiStar (chiShOf D.toOuterStripDatum P c 1)) := by
    have hI : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y)
        (Icc xiStar (chiShOf D.toOuterStripDatum P c 1)) :=
      (integrableOn_Icc_iff_integrableOn_Ioc (ha := eNorm_ne_top)).mpr hmtip
    have hgc' : ContinuousOn (fun y : ℝ => y - xiStar) (Icc xiStar (chiShOf D.toOuterStripDatum P c 1)) := by
      fun_prop
    exact (hI.mul_continuousOn hgc' isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hU : Ioc xiStar (chiShOf D.toOuterStripDatum P c 1) ∪
      Ioc (chiShOf D.toOuterStripDatum P c 1) (chiShOf D.toOuterStripDatum P c ((K : ℝ) + 1 / 2)) =
      Ioc xiStar (chiShOf D.toOuterStripDatum P c ((K : ℝ) + 1 / 2)) := Ioc_union_Ioc_eq_Ioc hlt1.le hle
  have hDj : Disjoint (Ioc xiStar (chiShOf D.toOuterStripDatum P c 1))
      (Ioc (chiShOf D.toOuterStripDatum P c 1) (chiShOf D.toOuterStripDatum P c ((K : ℝ) + 1 / 2))) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  rw [← hU, setIntegral_union hDj measurableSet_Ioc hAint hIc1, hIc2]

/-- **The linear moment at the cut `K_1 = ⌊N_split/2⌋`** of `ctu:tip-kernel` (2) (`cts:regionII-floor`). -/
theorem linear_moment_cut_K1 (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      |((chi1Of D P c d - xiStar) +
          2 * ∑ k ∈ Finset.Icc 2 (Nsplit P c / 2), (chiTildeOf D P c k - xiStar) -
          ∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c (((Nsplit P c / 2 : ℕ) : ℝ) + 1 / 2)),
            2 * deriv (McOf D.toOuterStripDatum P c) y * (y - xiStar)) -
        (-(|airyZero 1| * lam c / kappaComb))| ≤ C / c := by
  have hν0 := P.ν0_pos
  obtain ⟨C0, c10, hC0, hc10, h0⟩ := CtuTipKernelMoment.linear_moment_cut D P hν
  obtain ⟨Cl1, c1l1, hCl1, hc1l1, hmom1⟩ := tip_linear_momentOf D P hν (8 / P.ν0 + 1)
    (by have : 0 < 8 / P.ν0 := by positivity
        linarith)
  obtain ⟨Cl2, c1l2, hCl2, hc1l2, hmom2⟩ := tip_linear_moment_extOf D P hν
  obtain ⟨A, c1a, hA, hc1a, hsites⟩ := g2_sites_cut D P hν
  obtain ⟨c1i, hc1i, hint⟩ := int_split_cut D P hν
  obtain ⟨Md, c1d, hMd, hc1d, hder⟩ := tauHat_deriv_xiStarOf D P
  obtain ⟨Mj, c1g, hMj, hc1g, hjet⟩ := g2_jetOf D P
  obtain ⟨c1w, hc1w, hwin⟩ := chiSh_windowOf D P hν
  obtain ⟨c1j, hc1j, hcal⟩ := chiShOf_calculus D.toOuterStripDatum P
  refine ⟨C0 + 2 * (Cl1 + Cl2) + 4 * A,
    max (max (max c10 (max c1l1 c1l2)) (max c1a c1i)) (max (max c1d (2 * Md)) (max c1g (max c1w (max c1j (8 / P.ν0))))),
    by positivity, ?_, fun c hc d hd hd3 => ?_⟩
  · exact hc10.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hc0', ⟨hcl1, hcl2⟩⟩, hca, hci⟩, ⟨hcd, hcM⟩, hcg, hcw, hcj, hc8⟩ := hc
  have hc1 : 1 ≤ c := hc10.trans hc0'
  have hc0 : 0 < c := by linarith
  have hcinv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  -- the full cut
  have hfull := h0 c hc0' d hd hd3
  -- sizes
  obtain ⟨hN1', hw⟩ := hwin c hcw
  set N := Nsplit P c with hNdef
  have hNg : P.ν0 / 2 * c ≤ (N : ℝ) := nsplit_ge_half P (by
    have : 8 / P.ν0 ≥ 2 / P.ν0 := by gcongr; norm_num
    linarith)
  have hν8 : 8 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc8; linarith
  have hN4r : (4 : ℝ) ≤ N := by linarith
  have hN4 : 4 ≤ N := by exact_mod_cast hN4r
  set K1 : ℕ := N / 2 with hK1def
  have hK1a : 2 ≤ K1 := by omega
  have hK1b : K1 ≤ N := by omega
  have hK1c : N ≤ 2 * K1 + 1 := by omega
  have hK1r : (N : ℝ) ≤ 2 * (K1 : ℝ) + 1 := by exact_mod_cast hK1c
  have hK1M : c ≤ (8 / P.ν0 + 1) * (K1 : ℝ) := by
    have hq : 8 / P.ν0 * P.ν0 = 8 := by field_simp
    have hK1ge : 3 / 16 * (P.ν0 * c) ≤ (K1 : ℝ) := by nlinarith only [hNg, hK1r, hN4r]
    have hq0 : 0 ≤ 8 / P.ν0 := by positivity
    have hK0 : (0 : ℝ) ≤ K1 := Nat.cast_nonneg _
    calc c ≤ 8 / P.ν0 * (3 / 16 * (P.ν0 * c)) := by nlinarith only [hq, hc0]
      _ ≤ 8 / P.ν0 * (K1 : ℝ) := mul_le_mul_of_nonneg_left hK1ge hq0
      _ ≤ _ := by nlinarith only [hK0]
  have h2N' : 2 ≤ 2 * N := by omega
  have hK1N2 : K1 ≤ 2 * N := by omega
  -- continuity along the curve
  have hchc : ContinuousOn (chiShOf D.toOuterStripDatum P c) (Icc 1 (2 * (N : ℝ) + 1 / 2)) := fun a ha =>
    ((hcal c hcj).1 a (by linarith [ha.1])).1.continuousAt.continuousWithinAt
  have hcomp : ∀ h : ℝ → ℝ, ContinuousOn h (Ioc xiStar (xiStar + 1)) → ∀ b : ℝ, b ≤ 2 * (N : ℝ) + 1 / 2 →
      ContinuousOn (fun a => h (chiShOf D.toOuterStripDatum P c a)) (Icc 1 b) := by
    intro h hh b hb
    refine hh.comp (hchc.mono (Icc_subset_Icc le_rfl hb)) (fun a ha => ?_)
    obtain ⟨h1, h2⟩ := hw a ha.1 (ha.2.trans hb)
    exact ⟨h1, h2⟩
  -- `g`, `τ̂`, `g₂`
  have hg2 : ContDiffOn ℝ 2 (fun y : ℝ => y - xiStar) kerWin := by fun_prop
  have hdg : ∀ y : ℝ, deriv (fun y : ℝ => y - xiStar) y = 1 := fun y => by simp
  have hdg2 : ∀ y : ℝ, deriv (deriv (fun y : ℝ => y - xiStar)) y = 0 := fun y => by
    have : deriv (fun y : ℝ => y - xiStar) = fun _ => 1 := funext hdg
    rw [this]; simp
  obtain ⟨-, -, hz⟩ := hjet c hcg (fun y => y - xiStar) 1 zero_le_one hg2
    (fun y _ => by rw [hdg, hdg2]; simp)
  have hg2c : ContinuousOn (g2funOf D P c (fun y => y - xiStar)) (Ioc xiStar (xiStar + 1)) := fun y hy =>
    (hz y ⟨hy.1.le, hy.2⟩).1.continuousAt.continuousWithinAt
  have hτc : ContinuousOn (tauHatOf D P c) (Ioc xiStar (xiStar + 1)) :=
    (continuousOn_tauHatOf D P c).mono (fun y hy => hy.1)
  -- the slope `t`
  obtain ⟨-, hdt⟩ := hder c hcd
  set t : ℝ := deriv (fun y : ℝ => y - xiStar) xiStar / deriv (tauHatOf D P c) xiStar with htdef
  have hdt1 : 1 / 2 ≤ deriv (tauHatOf D P c) xiStar := by
    have h1 : Md / c ≤ 1 / 2 := by rw [div_le_iff₀ hc0]; linarith
    linarith [abs_le.mp hdt]
  have ht2 : |t| ≤ 2 := by
    rw [htdef, hdg, abs_of_pos (by positivity), div_le_iff₀ (by linarith)]
    linarith
  have hgdec : ∀ y : ℝ, (fun y : ℝ => y - xiStar) y =
      t * tauHatOf D P c y + g2funOf D P c (fun y => y - xiStar) y - t * tauHatOf D P c xiStar := by
    intro y; simp only [g2funOf]; rw [← htdef]; ring
  -- the objects
  obtain ⟨Pt, hPt⟩ : ∃ f : ℕ → ℝ, ∀ K, f K = 2 * ∑ k ∈ Finset.Icc 2 K, tauHatOf D P c (chiTildeOf D P c k) -
      2 * ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), tauHatOf D P c (chiShOf D.toOuterStripDatum P c a) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Sd, hSd⟩ : ∃ f : ℕ → ℝ, ∀ K, f K = ∑ k ∈ Finset.Icc 2 K,
      (g2funOf D P c (fun y => y - xiStar) (chiTildeOf D P c k) -
        ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2),
          g2funOf D P c (fun y => y - xiStar) (chiShOf D.toOuterStripDatum P c t)) := ⟨_, fun _ => rfl⟩
  set H : ℝ := ∫ a in (1 : ℝ)..(3 / 2), g2funOf D P c (fun y => y - xiStar) (chiShOf D.toOuterStripDatum P c a) with hH
  set Itip : ℝ := ∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1),
    2 * deriv (McOf D.toOuterStripDatum P c) y * (y - xiStar) with hItip
  -- `Lin K = R₀ + t P_τ + 2 S_d - 2H + t τ̂(ξ_*)`
  have key : ∀ K : ℕ, 2 ≤ K → K ≤ 2 * N →
      ((chi1Of D P c d - xiStar) +
          2 * ∑ k ∈ Finset.Icc 2 K, (chiTildeOf D P c k - xiStar) -
          ∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c ((K : ℝ) + 1 / 2)),
            2 * deriv (McOf D.toOuterStripDatum P c) y * (y - xiStar)) =
        ((chi1Of D P c d - xiStar) - Itip) + (t * Pt K + (2 * Sd K - 2 * H) + t * tauHatOf D P c xiStar) := by
    intro K hK2 hKN
    have hK1' : 1 ≤ K := by omega
    have hKr : (K : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hKN
    have hKr1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1'
    have hb : (K : ℝ) + 1 / 2 ≤ 2 * (N : ℝ) + 1 / 2 := by linarith
    have hsp := hint c hci K hK1' hKN
    have hdec := pf_decomp (g := fun y : ℝ => y - xiStar) (τ := tauHatOf D P c)
      (g₂ := g2funOf D P c (fun y => y - xiStar)) (χ := chiShOf D.toOuterStripDatum P c)
      (χt := fun k : ℕ => chiTildeOf D P c (k : ℝ)) (t := t) (τ0 := tauHatOf D P c xiStar) hK1' hgdec
      ((hcomp _ hτc _ hb).intervalIntegrable_of_Icc (by linarith))
      ((hcomp _ hg2c _ hb).intervalIntegrable_of_Icc (by linarith))
    have hcel := pf_cells (G := g2funOf D P c (fun y => y - xiStar)) (χ := chiShOf D.toOuterStripDatum P c)
      (χt := fun k : ℕ => chiTildeOf D P c (k : ℝ)) hK1' (hcomp _ hg2c _ hb)
    beta_reduce at hdec hcel
    rw [hsp, hPt, hSd]
    linear_combination hdec + hcel
  -- the two cuts
  have k1 := key K1 hK1a hK1N2
  have k2 := key (2 * N) h2N' le_rfl
  push_cast at k2
  rw [k2] at hfull
  rw [k1]
  have hS1 : |Sd K1| ≤ A * c⁻¹ := by rw [hSd]; exact hsites c hca K1 hK1N2
  have hS2 : |Sd (2 * N)| ≤ A * c⁻¹ := by rw [hSd]; exact hsites c hca (2 * N) le_rfl
  have hP1 := hmom1 c hcl1 K1 hK1a hK1b hK1M d hd
  have hP2 := hmom2 c hcl2 d hd
  have hPd : |Pt K1 - Pt (2 * N)| ≤ (Cl1 + Cl2) * c⁻¹ := by
    rw [hPt, hPt]; push_cast
    have e1 := abs_le.mp hP1
    have e2 := abs_le.mp hP2
    rw [abs_le]; constructor <;> nlinarith only [e1.1, e1.2, e2.1, e2.2]
  have hprod : |t * (Pt K1 - Pt (2 * N))| ≤ 2 * ((Cl1 + Cl2) * c⁻¹) := by
    rw [abs_mul]
    exact mul_le_mul ht2 hPd (abs_nonneg _) (by norm_num)
  have e3 := abs_le.mp hprod
  have e4 := abs_le.mp hS1
  have e5 := abs_le.mp hS2
  have e6 := abs_le.mp hfull
  simp only [div_eq_mul_inv] at e6 ⊢
  rw [abs_le]
  constructor <;> nlinarith only [e3.1, e3.2, e4.1, e4.2, e5.1, e5.2, e6.1, e6.2]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelMomentK1.linear_moment_cut_K1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linear_moment_cut_K1

end FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelMomentK1
