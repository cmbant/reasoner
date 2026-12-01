module

public import FormalResearch.ModularBootstrap.Integrality.HBIntegerMeasure
public import FormalResearch.ModularBootstrap.Integrality.HBIntegerGeom
public import FormalResearch.ModularBootstrap.Integrality.HBRoundShell
public import FormalResearch.ModularBootstrap.Integrality.HBSiteMass

/-!
# Near-attaining integer spectra at the prescribed sites (`int:hb-integer`)

`integrality.tex`, Theorem INT-3HB (`int:hb-integer`), proof.  With `η = e^{-L(ξ_*) c + C c^{2/3}}` and
`T = B(c) - η`, the reserve measure of `int:hb-reserve` (`int_hb_reserve_measure`), the masses `≥ 1` at the
prescribed sites (`hb_site_mass_ge_one`), the wide-cell rounding estimates (`HBRoundNumerics`) and the
shell construction (`hb_integer_measure`) give an integer counting crossing measure on
`{prescribed sites} ∪ [T, ∞)` with mass `≥ 1` at every site.

`hb_integer_near_attaining`: the construction at the charge `c`, for all large `c`.

All statements are **proved**.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.TwoLevel
open FormalResearch.SignUncertainty

/-- `hbCellBound` is nonnegative on a nondegenerate cell. -/
lemma hbCellBound_nonneg (M : ℕ) {u v d : ℝ} (huv : u < v) : 0 ≤ hbCellBound M u v d := by
  unfold hbCellBound
  have hvu : 0 < v - u := sub_pos.2 huv
  exact mul_nonneg (div_nonneg zero_le_two hvu.le) (by positivity)

/-- `hbSiteSet` is the coercion of the finite set of site values. -/
lemma hbSiteSet_eq_coe (D : ShellHBData) (s : ℝ → ℝ) :
    hbSiteSet D s = (((D.S.erase D.tm).image s : Finset ℝ) : Set ℝ) := by
  ext y
  simp only [hbSiteSet, Set.mem_image, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_erase,
    Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]

/-- `exp (-L r³ + C₀ r²) ≤ 1` for large `r`. -/
lemma exp_hb_eta_le_one (C0 : ℝ) {r : ℝ} (hr : C0 / intL ≤ r) :
    Real.exp (-intL * r ^ 3 + C0 * r ^ 2) ≤ 1 := by
  have hL := intL_pos
  rw [Real.exp_le_one_iff]
  have h1 : C0 ≤ intL * r := by rwa [div_le_iff₀ hL, mul_comm] at hr
  have h2 : C0 * r ^ 2 ≤ intL * r * r ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg r)
  nlinarith

/-- **Near-attaining integer spectra at the prescribed Hermite--Biehler sites** (`int:hb-integer`,
Theorem INT-3HB, construction; `CommonSource`, strict level `D`, site family `F`).  There is `C₁` such
that for all large `c`, with `η = exp(-L(ξ_*) c + C₁ c^{2/3}) ≤ 1` (`L(ξ_*) = intL = (2/3) arsinh 1`),
`T = B(c) - η > 0` is the terminal gap of an integer counting crossing measure carried by
`{prescribed sites} ∪ [T, ∞)` with mass at least `1` at every prescribed site.  Fixed weight is the
`CommonSource.ofProblem` case (`fixedWeightCommonSource`). -/
theorem hb_integer_near_attaining (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) :
    ∃ C₁ : ℝ, ∀ᶠ c : ℝ in atTop,
      0 < F.B C c - Real.exp (-intL * c + C₁ * c ^ ((2 : ℝ) / 3)) ∧
      Real.exp (-intL * c + C₁ * c ^ ((2 : ℝ) / 3)) ≤ 1 ∧
      ∃ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪
          Ici (F.B C c - Real.exp (-intL * c + C₁ * c ^ ((2 : ℝ) / 3))))ᶜ = 0 ∧
        IsIntegerCounting meas.ν ∧ ∀ z ∈ D.S, z ≠ D.tm → 1 ≤ meas.ν.real {F.s c z} := by
  obtain ⟨K, a₁, hK, hmain⟩ := hb_integer_measure C
  obtain ⟨cv, a_star, hcv, ha_star, hlow⟩ := commonSource_cardyDensity_lower C
  have hW := hbWin_ge_two D
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * hbWin D := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = hbKappa D / hbPN D / 2 := ⟨_, rfl⟩
  have hκ : 0 < κ := by
    have := hbKappa_pos D; have := hbPN_pos D; rw [hκdef]; positivity
  obtain ⟨rS, -, hshell⟩ := hb_round_shell C.src.w hcv hκ hE0 hK.le
  obtain ⟨R1, hR1⟩ := ((Finset.range (D.S.card + 1)).image fun ns =>
    Classical.choose (hb_round_hpos C.src.w ns hcv hκ hE0)).exists_le
  obtain ⟨R2, hR2⟩ := ((Finset.range (D.S.card + 1)).image fun ns =>
    Classical.choose (hb_round_htail C.src.w ns hcv hκ hE0)).exists_le
  refine ⟨hbRoundC0 E, ?_⟩
  have hlim : Tendsto (fun c : ℝ => c ^ ((1 : ℝ) / 3)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hHo : (fun _ : ℝ => (1 : ℝ)) =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3) :=
    Asymptotics.isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hlim))
  filter_upwards [int_hb_reserve_measure C D F (ε := 1 / 2) (by norm_num) (by norm_num) hHo,
    hb_site_mass_ge_one C D F, hb_site_window C D F, hb_threshold_window C D F,
    hlim.eventually_ge_atTop (max (max R1 R2) (max rS (hbRoundC0 E / intL))),
    eventually_ge_atTop (12 * max C.a₀ (max a₁ a_star)),
    eventually_le_levelTime (-hbWin D) (max 1 (C.src.w : ℝ))] with c hres hmass hsw htw hrbig hca hB0w
  obtain ⟨hc1, hwin⟩ := htw
  obtain ⟨-, hsite⟩ := hsw
  have hc0 : 0 < c := by linarith
  set r : ℝ := c ^ ((1 : ℝ) / 3) with hr
  have hr1 : 1 ≤ r := one_le_rpow_third hc1
  have hc3 : r ^ 3 = c := rpow_third_cube hc0.le
  have hr2 : r ^ 2 = c ^ ((2 : ℝ) / 3) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hrR1 : R1 ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hrbig
  have hrR2 : R2 ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hrbig
  have hrS : rS ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hrbig
  have hrC : hbRoundC0 E / intL ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hrbig
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Real.exp (-intL * r ^ 3 + hbRoundC0 E * r ^ 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact Real.exp_pos _
  have hη1 : η ≤ 1 := by rw [hη]; exact exp_hb_eta_le_one _ hrC
  have hηeq : Real.exp (-intL * c + hbRoundC0 E * c ^ ((2 : ℝ) / 3)) = η := by
    rw [hη, hc3, hr2]
  obtain ⟨meas, hsupp0, hres0⟩ := hres η hη0 (by simpa using hη1)
  obtain ⟨hBlo, hBhi⟩ := hwin η hη0.le hη1
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ, S = (D.S.erase D.tm).image (F.s c) := ⟨_, rfl⟩
  have hSset : hbSiteSet D (F.s c) = (S : Set ℝ) := by rw [hS]; exact hbSiteSet_eq_coe D _
  have hScard : S.card ≤ D.S.card := by
    rw [hS]; exact Finset.card_image_le.trans (Finset.card_erase_le)
  have hmem : S.card ∈ Finset.range (D.S.card + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hScard)
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℝ, B0 = xiBar * c - hbWin D * r := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = F.B C c - η := ⟨_, rfl⟩
  have hΛr : 0 ≤ hbWin D * r := mul_nonneg (by linarith) (by linarith)
  have hB0T : B0 ≤ T := by rw [hB0, hT]; linarith
  have hB0lo : xiBar * r ^ 3 - E * r ≤ B0 := by rw [hc3, hB0, hE]; linarith
  have hTB0 : T - B0 ≤ E * r := by rw [hT, hB0, hE]; linarith
  have hThi : T ≤ xiBar * r ^ 3 + E * r := by rw [hc3, hT, hE]; linarith
  have hB0w' : max 1 (C.src.w : ℝ) ≤ B0 := by
    unfold levelTime at hB0w
    rw [hB0]; linarith
  have hB0pos : 1 ≤ B0 := (le_max_left _ _).trans hB0w'
  have hTpos : 0 < T := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈hbRoundK * c⌉₊ := ⟨_, rfl⟩
  have hK0 : 0 ≤ hbRoundK * c := mul_nonneg (by linarith [two_thousand_le_hbRoundK]) hc0.le
  have hMlo : hbRoundK * r ^ 3 ≤ M := by rw [hc3, hM]; exact Nat.le_ceil _
  have hMhi : (M : ℝ) ≤ hbRoundK * r ^ 3 + 1 := by
    rw [hc3, hM]; exact (Nat.ceil_lt_add_one hK0).le
  -- the constants of the wide cell
  have hpos := (Classical.choose_spec (hb_round_hpos C.src.w S.card hcv hκ hE0)).2
    (le_trans (hR1 _ (Finset.mem_image_of_mem _ hmem)) hrR1) hB0lo hB0T hTB0 hThi hMhi
  have hrR2' : Classical.choose (hb_round_htail C.src.w S.card hcv hκ hE0) ≤ r :=
    le_trans (hR2 _ (Finset.mem_image_of_mem _ hmem)) hrR2
  obtain ⟨⟨hδ0, hδ1⟩, hT96, hx, hlm, h1⟩ := hshell hrS hB0lo hB0T hThi
  rw [hc3] at hpos hT96 hx hlm h1
  have hTBw : T < T + c + 1 := by linarith
  have hS' : ∀ x ∈ S, B0 ≤ x ∧ x < T := by
    intro x hx
    rw [hS] at hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hzt, hzS⟩ := Finset.mem_erase.1 hz
    have := hsite z hzS hzt η hη0.le hη1
    rw [hB0, hT]; exact this
  have hcoef : (1 - 1 / 2 : ℝ) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η) =
      hbRoundDelta κ E r := by
    unfold hbRoundDelta
    rw [Real.rpow_neg hc0.le, ← hr, hκdef, ← hη]; ring
  rw [hcoef, ← hT] at hres0
  have ha₁c : a₁ ≤ c / 12 := by
    have : a₁ ≤ max C.a₀ (max a₁ a_star) := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hastar : a_star ≤ c / 12 := by
    have : a_star ≤ max C.a₀ (max a₁ a_star) := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hTa8 : c / 12 / 8 ≤ T := by linarith
  have hρ : ∀ s, T ≤ s → cv * rhoLowerCore C.src.w (c / 12) s ≤ C.src.cardyDensity (c / 12) s :=
    fun s hs => hlow hastar (by linarith)
  have hsuppS : meas.ν ((S : Set ℝ) ∪ Ici T)ᶜ = 0 := by rw [← hSset, hT]; exact hsupp0
  have hm1 : ∀ x ∈ S, 1 ≤ meas.ν.real {x} := by
    intro x hx
    rw [hS] at hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hzt, hzS⟩ := Finset.mem_erase.1 hz
    exact hmass η hη0.le hη1 meas hsupp0 z hzS hzt
  have hKk : ∀ x ∈ S, ∀ t ∈ Icc T (T + c + 1),
      |cellKernel M T (T + c + 1) x t| ≤ hbCellBound M T (T + c + 1) (T - B0) :=
    fun x hx t ht => abs_cellKernel_le_hbCellBound M hTBw (hS' x hx).1 (hS' x hx).2 ht
  obtain ⟨measZ, hZsupp, hZint, hZmass⟩ := hmain S M ha₁c hB0w' hB0T hTa8 hTBw hδ0 hδ1 hcv.le hρ hS'
    meas hsuppS hres0 hm1 hKk hpos (fun t ht => by
      have := (Classical.choose_spec (hb_round_htail C.src.w S.card hcv hκ hE0)).2 hrR2' hB0lo hB0T
        hTB0 hThi hMlo hMhi (t := t) (by rw [hc3]; exact ht)
      rw [hc3] at this
      exact this) hx hlm h1
  rw [hηeq]
  refine ⟨by rw [← hT]; exact hTpos, hη1, measZ, ?_, hZint, ?_⟩
  · rw [← hT, hSset]; exact hZsupp
  · intro z hz hzt
    apply hZmass
    rw [hS]
    exact Finset.mem_image.2 ⟨z, Finset.mem_erase.2 ⟨hzt, hz⟩, rfl⟩

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_integer_near_attaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_integer_near_attaining

end FormalResearch.ModularBootstrap.Integrality
