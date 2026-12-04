module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Wred
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Fexact
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Sites
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Tip
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Quantile
public import FormalResearch.ModularBootstrap.Upper.Ramped.CombToAiryCont

/-!
# FIVE-U package E7, part 12: the window identity with `E := log (ratio) - tip`, and its continuity

On the window `[lo, x_split]` (`lo ≥ ξ_* - r_1`) put
`Num = Re ℰ_δ · T_red · r · e^{cL}`, `Den = A e^{-3K_s/2} B κ κ S_red(-κσ̂) F_exact` (`A, B` the constants of `prefE7`).
Both are continuous and strictly positive; the profile identity of `E7` then holds **by definition** for
`E := log(Num/Den) - tipE7` (`e7_E_window`), and `E` extends to a continuous function on `ℝ`.
The continuity of the tip exponent `tipE7 c` on the window is `UpperE7Tip.continuousOn_tipE7`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.Special

lemma continuous_ee_re {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    Continuous (fun x : ℝ => (EeExt δ (x : ℂ)).re) := by
  have hη := (etaDelta_mem hδ0 (by linarith)).1
  have hd := differentiableOn_EeExt hδ0 hδ1
  have h2 : Continuous (fun x : ℝ => EeExt δ (x : ℂ)) := by
    refine continuousOn_univ.mp ?_
    refine hd.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun x _ => ?_)
    change |((x : ℂ)).im| < 1 / 2 + etaDelta δ
    simp only [Complex.ofReal_im, abs_zero]
    linarith
  exact Complex.continuous_re.comp h2

lemma continuousOn_Ks : ContinuousOn Ks (Ioi 0) := fun _ hx =>
  ((continuousAt_langerK_xiStar hx).sub continuousAt_const).continuousWithinAt

/-- The numerator `Re ℰ_δ · T_red · r · e^{cL}` of the window ratio. -/
noncomputable def numE7 (P : UpperParams) (c d x : ℝ) : ℝ :=
  (EeExt (delta P.toCutoffParams c) (x : ℂ)).re * Tred P.toCutoffParams c d x * pairProdR P c x *
    Real.exp (c * Lfun x)

/-- The denominator `A e^{-3K_s/2} B κ κ S_red(-κσ̂) F_exact` of the window ratio. -/
noncomputable def denE7 (P : UpperParams) (c d x : ℝ) : ℝ :=
  (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
    kappaComb * kappaComb * Sred P c d (-(kappaComb * sigmaHat P.toCutoffParams c x)) *
      Fexact P.toCutoffParams c x

/-- The window log-ratio `E = log (Num/Den) - tipE7` (the function `E` of `E7Body`, on the window). -/
noncomputable def Ewin (P : UpperParams) (c d x : ℝ) : ℝ :=
  Real.log (numE7 P c d x / denE7 P c d x) - tipE7 c x

theorem e7_E_window (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) :
    ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < epsPrime P c k) → (∀ k : ℕ, 2 ≤ k → epsPrime P c k ≤ 1 / 8) → ∀ d : ℝ, |d| ≤ 1 / 100 →
      ∀ lo : ℝ, xiStar - r1 ≤ lo → lo ≤ xiStar →
      ∃ E : ℝ → ℝ, Continuous E ∧ (∀ x : ℝ, lo ≤ x → x ≤ xsplit P.toCutoffParams c → E x = Ewin P c d x) ∧
        ∀ x : ℝ, lo ≤ x → x ≤ xsplit P.toCutoffParams c →
        uProf P c d x * Real.exp (c * Lfun x) = prefE7 P c d x * Real.exp (tipE7 c x + E x) := by
  obtain ⟨r1a, hr1a, hr1aξ, c1a, hc1a, hT⟩ := tred_spec P.toCutoffParams hν
  obtain ⟨r1b, hr1b, hr1bξ, c1b, hc1b, hF⟩ := fexact_window P.toCutoffParams
  obtain ⟨r1c, hr1c, hr1cξ, c1c, hc1c, hW⟩ := sigmaHat_window P.toCutoffParams hν
  obtain ⟨r1m, hr1m, hr1mξ, c1m, hc1m, hM⟩ := sigmaHat_strictMonoOn P.toCutoffParams hν
  obtain ⟨c1s, hc1s, hS⟩ := sred_spec P hν
  obtain ⟨c1n, hc1n, hnN⟩ := tail_numer_pos P hν
  obtain ⟨c1u, hc1u, hU⟩ := uSite_eq_chart P.toCutoffParams hν
  obtain ⟨c1v, hc1v, hV⟩ := u1_eq_chart P.toCutoffParams
  obtain ⟨rg, hrg, c1g, hc1g, hg⟩ := UpperE1.xsplit_ge P.toCutoffParams hν
  have hKd := P.Kδ_pos
  have hξ := xiStar_pos
  refine ⟨min (min (min r1a r1b) (min r1c r1m)) (xiStar / 8), lt_min (lt_min (lt_min hr1a hr1b) (lt_min hr1c hr1m)) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith),
    max (max (max (max c1a c1b) (max c1c c1m)) (max c1s c1n)) (max (max c1u c1v) (max c1g ((21 * P.Kδ) ^ 2 + 1))),
    ?_, fun c hc hpos h8 d hd lo hlo hloξ => ?_⟩
  · have := le_max_left c1a c1b
    have := le_max_left (max c1a c1b) (max c1c c1m)
    have := le_max_left (max (max c1a c1b) (max c1c c1m)) (max c1s c1n)
    linarith [le_max_left (max (max (max c1a c1b) (max c1c c1m)) (max c1s c1n)) (max (max c1u c1v) (max c1g ((21 * P.Kδ) ^ 2 + 1))), hc1a]
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hca, hcb⟩, hcc, hcm⟩, hcs, hcn⟩, ⟨hcu, hcv⟩, hcg, hcK⟩ := hc
  have hm0 := min_le_left (min (min r1a r1b) (min r1c r1m)) (xiStar / 8)
  have hm8 := min_le_right (min (min r1a r1b) (min r1c r1m)) (xiStar / 8)
  have hlo_a : xiStar - r1a ≤ lo := le_trans (by linarith [min_le_left (min r1a r1b) (min r1c r1m), min_le_left r1a r1b]) hlo
  have hlo_b : xiStar - r1b ≤ lo := le_trans (by linarith [min_le_left (min r1a r1b) (min r1c r1m), min_le_right r1a r1b]) hlo
  have hlo_c : xiStar - r1c ≤ lo := le_trans (by linarith [min_le_right (min r1a r1b) (min r1c r1m), min_le_left r1c r1m]) hlo
  have hlo_m : xiStar - r1m ≤ lo := le_trans (by linarith [min_le_right (min r1a r1b) (min r1c r1m), min_le_right r1c r1m]) hlo
  have htip : ContinuousOn (tipE7 c) (Icc lo (xsplit P.toCutoffParams c)) :=
    (continuousOn_tipE7 c).mono fun x hx => by
      show 3 * xiStar / 4 < x
      linarith [hx.1]
  have hc1 : 1 < c := by nlinarith [sq_nonneg (21 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  set P0 := P.toCutoffParams with hP0
  set X := xsplit P0 c with hX
  have hlo0 : 0 < lo := by linarith [hr1aξ]
  have hloX : lo ≤ X := by linarith [hg c hcg]
  have hδ0 := delta_pos P0 hc1
  have hδ4 : delta P0 c < 1 / 4 := delta_lt_quarter P0 (by nlinarith [sq_nonneg (21 * P.Kδ), sq_nonneg (16 * P.Kδ)])
  have hδ1 : delta P0 c < 1 / 10 := by
    have h1 := delta_le P0 hc1.le
    have hs : 21 * P.Kδ ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (21 * P.Kδ)])
    have hsp : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
    calc delta P0 c ≤ 2 * P.Kδ / Real.sqrt c := h1
      _ < 1 / 10 := by rw [div_lt_iff₀ hsp]; nlinarith
  obtain ⟨hTc, hTpos, hTid⟩ := hT c hca lo hlo_a hloξ d hd
  obtain ⟨hFc, hFpos⟩ := hF c hcb lo X hlo_b
  obtain ⟨hxs, hder⟩ := hW c hcc
  have hmono := hM c hcm lo hlo_m
  obtain ⟨hN2, hnum⟩ := hnN c hcn hpos
  obtain ⟨hSc, hSpos, hSid⟩ := hS c hcs hpos d hd
  have hu1 := hV c hcv d hd
  set N := Nsplit P0 c with hN
  have hUN : airyZero N = -(kappaComb * sigmaHat P0 c X) := by
    have h1 := hU c hcu N hN2 (by omega)
    have hle : N ≤ Nsplit P0 c := le_refl _
    have h2 : uSite P0 c N = airyZero N := by unfold uSite; simp only [hle, ↓reduceIte]
    rw [← h2, h1]
    simp only [hX, xsplit, hN]
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hlam : 0 < lam c := lam_pos' hc0
  -- continuity of σ̂ on the window
  have hσc : ContinuousOn (sigmaHat P0 c) (Icc lo X) := fun x hx => by
    obtain ⟨dd, hdd, -⟩ := hder x (by linarith [hx.1]) hx.2
    exact hdd.continuousAt.continuousWithinAt
  have hmemI : ∀ x ∈ Icc lo X, x ∈ Icc lo X := fun x hx => hx
  have hWr : ContinuousOn (fun x => Sred P c d (-(kappaComb * sigmaHat P0 c x))) (Icc lo X) :=
    hSc.comp_continuousOn (continuousOn_const.mul hσc).neg
  set A : ℝ := (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) with hA
  set B : ℝ := 4 * π * Real.sqrt kappaComb with hB
  have hApos : 0 < A := by rw [hA]; positivity
  have hBpos : 0 < B := by rw [hB]; have := Real.sqrt_pos.2 hκ; positivity
  set Ee : ℝ → ℝ := fun x => (EeExt (delta P0 c) (x : ℂ)).re with hEe
  have hEec : Continuous Ee := continuous_ee_re hδ0 hδ1
  have hEepos : ∀ x, 0 < Ee x := fun x => (EeExt_real_pos hδ0 hδ4 x).1
  set Num : ℝ → ℝ := fun x => Ee x * Tred P0 c d x * pairProdR P c x * Real.exp (c * Lfun x) with hNum
  set Den : ℝ → ℝ := fun x => A * Real.exp (-(3 / 2 * Ks x)) * B * kappaComb * kappaComb *
    Sred P c d (-(kappaComb * sigmaHat P0 c x)) * Fexact P0 c x with hDen
  have hpair_c := continuous_pairProdR P hc0 (fun k hk => (hpos k hk).le) h8
  have hLc : Continuous (fun x : ℝ => Real.exp (c * Lfun x)) := by unfold Lfun; fun_prop
  have hNumc : ContinuousOn Num (Icc lo X) :=
    ((hEec.continuousOn.mul hTc).mul hpair_c.continuousOn).mul hLc.continuousOn
  have hKsc : ContinuousOn (fun x => Real.exp (-(3 / 2 * Ks x))) (Icc lo X) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_Ks.mono (fun x (hx : x ∈ Icc lo X) => lt_of_lt_of_le hlo0 hx.1))).neg
  have hDenc : ContinuousOn Den (Icc lo X) :=
    (((((continuousOn_const.mul hKsc).mul continuousOn_const).mul continuousOn_const).mul
      continuousOn_const).mul hWr).mul hFc
  have hNumpos : ∀ x ∈ Icc lo X, 0 < Num x := fun x hx =>
    mul_pos (mul_pos (mul_pos (hEepos x) (hTpos x hx)) (pairProdR_pos P hc0 hpos h8 x)) (Real.exp_pos _)
  have hWrpos : ∀ x ∈ Icc lo X, 0 < Sred P c d (-(kappaComb * sigmaHat P0 c x)) := fun x hx => by
    apply hSpos
    have : sigmaHat P0 c x ≤ sigmaHat P0 c X := hmono.monotoneOn hx ⟨hloX, le_rfl⟩ hx.2
    rw [hUN]
    nlinarith only [this, hκ]
  have hDenpos : ∀ x ∈ Icc lo X, 0 < Den x := fun x hx =>
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hApos (Real.exp_pos _)) hBpos) hκ) hκ)
      (hWrpos x hx)) (hFpos x hx)
  set Elog : ℝ → ℝ := fun x => Real.log (Num x / Den x) - tipE7 c x with hElog
  have hElogc : ContinuousOn Elog (Icc lo X) :=
    ((hNumc.div hDenc (fun x hx => (hDenpos x hx).ne')).log
      (fun x hx => (div_pos (hNumpos x hx) (hDenpos x hx)).ne')).sub htip
  set cl : ℝ → ℝ := fun x => max lo (min x X) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclmem : ∀ x, cl x ∈ Icc lo X := fun x => ⟨le_max_left _ _, max_le hloX (min_le_right _ _)⟩
  have hcx' : ∀ x, lo ≤ x → x ≤ X → cl x = x := fun x hx1 hx2 => by
    simp only [hcl, min_eq_left hx2, max_eq_right hx1]
  refine ⟨fun x => Elog (cl x), hElogc.comp_continuous hclc hclmem, fun x hx1 hx2 => ?_, fun x hx1 hx2 => ?_⟩
  · show Elog (cl x) = Ewin P c d x
    rw [hcx' x hx1 hx2]
    rfl
  have hxI : x ∈ Icc lo X := ⟨hx1, hx2⟩
  have hcx : cl x = x := hcx' x hx1 hx2
  show uProf P c d x * Real.exp (c * Lfun x) = prefE7 P c d x * Real.exp (tipE7 c x + Elog (cl x))
  rw [hcx]
  have h1 : tipE7 c x + Elog x = Real.log (Num x / Den x) := by simp only [hElog]; ring
  rw [h1, Real.exp_log (div_pos (hNumpos x hxI) (hDenpos x hxI))]
  obtain ⟨-, hu⟩ := BD_real P hc0 d (fun k hk => (hpos k hk).le) h8 x
  rw [hu, hTid x hxI]
  have hw : (Wtip P c d ((-(kappaComb * sigmaHat P0 c x) : ℝ) : ℂ)).re =
      kappaComb * (sigmaHat P0 c x - sigmaHat P0 c (chi1 P0 c d)) *
        Sred P c d (-(kappaComb * sigmaHat P0 c x)) := by
    have := hSid (-(kappaComb * sigmaHat P0 c x))
    unfold wReal at this
    rw [this, hu1]; ring
  unfold prefE7
  rw [hw]
  have hDne : Den x ≠ 0 := (hDenpos x hxI).ne'
  calc Ee x * ((sigmaHat P0 c x - sigmaHat P0 c (chi1 P0 c d)) * Tred P0 c d x * pairProdR P c x) *
        Real.exp (c * Lfun x)
      = (sigmaHat P0 c x - sigmaHat P0 c (chi1 P0 c d)) * Num x := by simp only [hNum]; ring
    _ = (sigmaHat P0 c x - sigmaHat P0 c (chi1 P0 c d)) * Den x * (Num x / Den x) := by field_simp
    _ = _ := by simp only [hDen]; ring

/-! ### Over a datum (`FIVE-W` U9) -/

/-- The right-hand-side prefactor `A e^{-3K_s/2} B κ Re W_D^{tip,(D)}(-κσ̂^{(D)}) F_even^{exact,(D)}` of `E7Of` (without the `exp (E_win)` factor). -/
noncomputable def prefE7Of (D : UpperDatum) (P : UpperParams) (c d x : ℝ) : ℝ :=
  (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
    kappaComb * (UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
      UpperE10.FexactOf D.toOuterTipDatum P.toCutoffParams c x

/-- The numerator `Re ℰ_δ^{(D)} · T_red · r · e^{cL}` of the window ratio over `D : UpperDatum`. -/
noncomputable def numE7Of (D : UpperDatum) (P : UpperParams) (c d x : ℝ) : ℝ :=
  (D.EeExt (delta P.toCutoffParams c) (x : ℂ)).re * TredOf D.toOuterTipDatum P.toCutoffParams c d x *
    pairProdROf D P c x * Real.exp (c * Lfun x)

/-- The denominator `A e^{-3K_s/2} B κ κ S_red(-κσ̂) F_exact` of the window ratio over `D : UpperDatum`. -/
noncomputable def denE7Of (D : UpperDatum) (P : UpperParams) (c d x : ℝ) : ℝ :=
  (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
    kappaComb * kappaComb * SredOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) *
      UpperE10.FexactOf D.toOuterTipDatum P.toCutoffParams c x

/-- The window log-ratio `E = log (Num/Den) - tipE7` over `D : UpperDatum`. -/
noncomputable def EwinOf (D : UpperDatum) (P : UpperParams) (c d x : ℝ) : ℝ :=
  Real.log (numE7Of D P c d x / denE7Of D P c d x) - tipE7 c x

lemma continuous_ee_reOf (D : UpperDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    Continuous (fun x : ℝ => (D.EeExt δ (x : ℂ)).re) := by
  have hη := (etaDelta_mem hδ0 (by linarith)).1
  have hd := D.hEeExt_diff hδ0 hδ1
  have h2 : Continuous (fun x : ℝ => D.EeExt δ (x : ℂ)) := by
    refine continuousOn_univ.mp ?_
    refine hd.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun x _ => ?_)
    change |((x : ℂ)).im| < 1 / 2 + etaDelta δ
    simp only [Complex.ofReal_im, abs_zero]
    linarith
  exact Complex.continuous_re.comp h2

/-- **The window identity of `E7Of` with `E := log (ratio) - tip`**, over `D : UpperDatum` (`FIVE-W` U9; Virasoro `e7_E_window`). -/
theorem e7Of_E_window (D : UpperDatum) (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) :
    ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < epsPrimeOf D P c k) → (∀ k : ℕ, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8) → ∀ d : ℝ, |d| ≤ 1 / 100 →
      ∀ lo : ℝ, xiStar - r1 ≤ lo → lo ≤ xiStar →
      ∃ E : ℝ → ℝ, Continuous E ∧ (∀ x : ℝ, lo ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → E x = EwinOf D P c d x) ∧
        ∀ x : ℝ, lo ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
        uProfOf D P c d x * Real.exp (c * Lfun x) = prefE7Of D P c d x * Real.exp (tipE7 c x + E x) := by
  obtain ⟨r1a, hr1a, hr1aξ, c1a, hc1a, hT⟩ := tredOf_spec D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨r1b, hr1b, hr1bξ, c1b, hc1b, hF⟩ := fexactOf_window D (UpperE0.e0Of D.toOuterTipDatum) P.toCutoffParams
  obtain ⟨r1c, hr1c, hr1cξ, c1c, hc1c, hW⟩ := sigmaHatOf_window D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨r1m, hr1m, hr1mξ, c1m, hc1m, hM⟩ := sigmaHatOf_strictMonoOn D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨c1s, hc1s, hS⟩ := sred_specOf D P hν
  obtain ⟨c1n, hc1n, hnN⟩ := tail_numer_posOf D P hν
  obtain ⟨c1u, hc1u, hU⟩ := uSiteOf_eq_chart D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨c1v, hc1v, hV⟩ := u1Of_eq_chart D.toOuterTipDatum P.toCutoffParams
  obtain ⟨rg, hrg, c1g, hc1g, hg⟩ := UpperE1.xsplit_geOf D.toOuterTipDatum P.toCutoffParams hν
  have hKd := P.Kδ_pos
  have hξ := xiStar_pos
  refine ⟨min (min (min r1a r1b) (min r1c r1m)) (xiStar / 8), lt_min (lt_min (lt_min hr1a hr1b) (lt_min hr1c hr1m)) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith),
    max (max (max (max c1a c1b) (max c1c c1m)) (max c1s c1n)) (max (max c1u c1v) (max c1g ((21 * P.Kδ) ^ 2 + 1))),
    ?_, fun c hc hpos h8 d hd lo hlo hloξ => ?_⟩
  · have := le_max_left c1a c1b
    have := le_max_left (max c1a c1b) (max c1c c1m)
    have := le_max_left (max (max c1a c1b) (max c1c c1m)) (max c1s c1n)
    linarith [le_max_left (max (max (max c1a c1b) (max c1c c1m)) (max c1s c1n)) (max (max c1u c1v) (max c1g ((21 * P.Kδ) ^ 2 + 1))), hc1a]
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hca, hcb⟩, hcc, hcm⟩, hcs, hcn⟩, ⟨hcu, hcv⟩, hcg, hcK⟩ := hc
  have hm0 := min_le_left (min (min r1a r1b) (min r1c r1m)) (xiStar / 8)
  have hm8 := min_le_right (min (min r1a r1b) (min r1c r1m)) (xiStar / 8)
  have hlo_a : xiStar - r1a ≤ lo := le_trans (by linarith [min_le_left (min r1a r1b) (min r1c r1m), min_le_left r1a r1b]) hlo
  have hlo_b : xiStar - r1b ≤ lo := le_trans (by linarith [min_le_left (min r1a r1b) (min r1c r1m), min_le_right r1a r1b]) hlo
  have hlo_c : xiStar - r1c ≤ lo := le_trans (by linarith [min_le_right (min r1a r1b) (min r1c r1m), min_le_left r1c r1m]) hlo
  have hlo_m : xiStar - r1m ≤ lo := le_trans (by linarith [min_le_right (min r1a r1b) (min r1c r1m), min_le_right r1c r1m]) hlo
  have htip : ContinuousOn (tipE7 c) (Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) :=
    (continuousOn_tipE7 c).mono fun x hx => by
      show 3 * xiStar / 4 < x
      linarith [hx.1]
  have hc1 : 1 < c := by nlinarith [sq_nonneg (21 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  set P0 := P.toCutoffParams with hP0
  set X := xsplitOf D.toOuterTipDatum P0 c with hX
  have hlo0 : 0 < lo := by linarith [hr1aξ]
  have hloX : lo ≤ X := by linarith [hg c hcg]
  have hδ0 := delta_pos P0 hc1
  have hδ4 : delta P0 c < 1 / 4 := delta_lt_quarter P0 (by nlinarith [sq_nonneg (21 * P.Kδ), sq_nonneg (16 * P.Kδ)])
  have hδ1 : delta P0 c < 1 / 10 := by
    have h1 := delta_le P0 hc1.le
    have hs : 21 * P.Kδ ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (21 * P.Kδ)])
    have hsp : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
    calc delta P0 c ≤ 2 * P.Kδ / Real.sqrt c := h1
      _ < 1 / 10 := by rw [div_lt_iff₀ hsp]; nlinarith
  obtain ⟨hTc, hTpos, hTid⟩ := hT c hca lo hlo_a hloξ d hd
  obtain ⟨hFc, hFpos⟩ := hF c hcb lo X hlo_b
  obtain ⟨hxs, hder⟩ := hW c hcc
  have hmono := hM c hcm lo hlo_m
  obtain ⟨hN2, hnum⟩ := hnN c hcn hpos
  obtain ⟨hSc, hSpos, hSid⟩ := hS c hcs hpos d hd
  have hu1 := hV c hcv d hd
  set N := Nsplit P0 c with hN
  have hUN : airyZero N = -(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c X) := by
    have h1 := hU c hcu N hN2 (by omega)
    have hle : N ≤ Nsplit P0 c := le_refl _
    have h2 : UpperE8.uSiteOf D.toOuterTipDatum P0 c N = airyZero N := by unfold UpperE8.uSiteOf; simp only [hle, ↓reduceIte]
    rw [← h2, h1]
    simp only [hX, xsplitOf, hN]
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hlam : 0 < lam c := lam_pos' hc0
  -- continuity of σ̂ on the window
  have hσc : ContinuousOn (sigmaHatOf D.toOuterTipDatum P0 c) (Icc lo X) := fun x hx => by
    obtain ⟨dd, hdd, -⟩ := hder x (by linarith [hx.1]) hx.2
    exact hdd.continuousAt.continuousWithinAt
  have hmemI : ∀ x ∈ Icc lo X, x ∈ Icc lo X := fun x hx => hx
  have hWr : ContinuousOn (fun x => SredOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x))) (Icc lo X) :=
    hSc.comp_continuousOn (continuousOn_const.mul hσc).neg
  set A : ℝ := (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) with hA
  set B : ℝ := 4 * π * Real.sqrt kappaComb with hB
  have hApos : 0 < A := by rw [hA]; positivity
  have hBpos : 0 < B := by rw [hB]; have := Real.sqrt_pos.2 hκ; positivity
  set Ee : ℝ → ℝ := fun x => (D.EeExt (delta P0 c) (x : ℂ)).re with hEe
  have hEec : Continuous Ee := continuous_ee_reOf D hδ0 hδ1
  have hEepos : ∀ x, 0 < Ee x := fun x => (D.hEeExt_real hδ0 hδ4 x).1
  set Num : ℝ → ℝ := fun x => Ee x * TredOf D.toOuterTipDatum P0 c d x * pairProdROf D P c x * Real.exp (c * Lfun x) with hNum
  set Den : ℝ → ℝ := fun x => A * Real.exp (-(3 / 2 * Ks x)) * B * kappaComb * kappaComb *
    SredOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)) * UpperE10.FexactOf D.toOuterTipDatum P0 c x with hDen
  have hpair_c := continuous_pairProdROf D P hc0 (fun k hk => (hpos k hk).le) h8
  have hLc : Continuous (fun x : ℝ => Real.exp (c * Lfun x)) := by unfold Lfun; fun_prop
  have hNumc : ContinuousOn Num (Icc lo X) :=
    ((hEec.continuousOn.mul hTc).mul hpair_c.continuousOn).mul hLc.continuousOn
  have hKsc : ContinuousOn (fun x => Real.exp (-(3 / 2 * Ks x))) (Icc lo X) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_Ks.mono (fun x (hx : x ∈ Icc lo X) => lt_of_lt_of_le hlo0 hx.1))).neg
  have hDenc : ContinuousOn Den (Icc lo X) :=
    (((((continuousOn_const.mul hKsc).mul continuousOn_const).mul continuousOn_const).mul
      continuousOn_const).mul hWr).mul hFc
  have hNumpos : ∀ x ∈ Icc lo X, 0 < Num x := fun x hx =>
    mul_pos (mul_pos (mul_pos (hEepos x) (hTpos x hx)) (pairProdROf_pos D P hc0 hpos h8 x)) (Real.exp_pos _)
  have hWrpos : ∀ x ∈ Icc lo X, 0 < SredOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)) := fun x hx => by
    apply hSpos
    have : sigmaHatOf D.toOuterTipDatum P0 c x ≤ sigmaHatOf D.toOuterTipDatum P0 c X := hmono.monotoneOn hx ⟨hloX, le_rfl⟩ hx.2
    rw [hUN]
    nlinarith only [this, hκ]
  have hDenpos : ∀ x ∈ Icc lo X, 0 < Den x := fun x hx =>
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hApos (Real.exp_pos _)) hBpos) hκ) hκ)
      (hWrpos x hx)) (hFpos x hx)
  set Elog : ℝ → ℝ := fun x => Real.log (Num x / Den x) - tipE7 c x with hElog
  have hElogc : ContinuousOn Elog (Icc lo X) :=
    ((hNumc.div hDenc (fun x hx => (hDenpos x hx).ne')).log
      (fun x hx => (div_pos (hNumpos x hx) (hDenpos x hx)).ne')).sub htip
  set cl : ℝ → ℝ := fun x => max lo (min x X) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclmem : ∀ x, cl x ∈ Icc lo X := fun x => ⟨le_max_left _ _, max_le hloX (min_le_right _ _)⟩
  have hcx' : ∀ x, lo ≤ x → x ≤ X → cl x = x := fun x hx1 hx2 => by
    simp only [hcl, min_eq_left hx2, max_eq_right hx1]
  refine ⟨fun x => Elog (cl x), hElogc.comp_continuous hclc hclmem, fun x hx1 hx2 => ?_, fun x hx1 hx2 => ?_⟩
  · show Elog (cl x) = EwinOf D P c d x
    rw [hcx' x hx1 hx2]
    rfl
  have hxI : x ∈ Icc lo X := ⟨hx1, hx2⟩
  have hcx : cl x = x := hcx' x hx1 hx2
  show uProfOf D P c d x * Real.exp (c * Lfun x) = prefE7Of D P c d x * Real.exp (tipE7 c x + Elog (cl x))
  rw [hcx]
  have h1 : tipE7 c x + Elog x = Real.log (Num x / Den x) := by simp only [hElog]; ring
  rw [h1, Real.exp_log (div_pos (hNumpos x hxI) (hDenpos x hxI))]
  obtain ⟨-, hu⟩ := BD_realOf D P hc0 d (fun k hk => (hpos k hk).le) h8 x
  rw [hu, hTid x hxI]
  have hw : (UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x) : ℝ) : ℂ)).re =
      kappaComb * (sigmaHatOf D.toOuterTipDatum P0 c x - sigmaHatOf D.toOuterTipDatum P0 c (chi1Of D.toOuterTipDatum P0 c d)) *
        SredOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x)) := by
    have := hSid (-(kappaComb * sigmaHatOf D.toOuterTipDatum P0 c x))
    unfold wRealOf at this
    rw [this, hu1]; ring
  unfold prefE7Of
  rw [hw]
  have hDne : Den x ≠ 0 := (hDenpos x hxI).ne'
  calc Ee x * ((sigmaHatOf D.toOuterTipDatum P0 c x - sigmaHatOf D.toOuterTipDatum P0 c (chi1Of D.toOuterTipDatum P0 c d)) * TredOf D.toOuterTipDatum P0 c d x * pairProdROf D P c x) *
        Real.exp (c * Lfun x)
      = (sigmaHatOf D.toOuterTipDatum P0 c x - sigmaHatOf D.toOuterTipDatum P0 c (chi1Of D.toOuterTipDatum P0 c d)) * Num x := by simp only [hNum]; ring
    _ = (sigmaHatOf D.toOuterTipDatum P0 c x - sigmaHatOf D.toOuterTipDatum P0 c (chi1Of D.toOuterTipDatum P0 c d)) * Den x * (Num x / Den x) := by field_simp
    _ = _ := by simp only [hDen]; ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7Of_E_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7Of_E_window

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_E_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_E_window

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
