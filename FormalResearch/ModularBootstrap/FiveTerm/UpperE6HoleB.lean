module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HoleStitch
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6RatioSharp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6VsPhase
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6ExpAux
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Weight
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5HiClose
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5MidClose
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Amp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit

/-!
# FIVE-U package E6, step S8 (N4): the hole bracket against the comparison bracket

For `x ≥ x_split`, `x = χ̃(a)`, `|a - n| ≤ 1/2`, `n ≥ N_split`:
`|(cosh(2π√W) - cos 2πς) - (1 + coshm1II(x) - cos(2π(a - ⌊a⌋)))| ≤ K/c`, `W = cmbW_n/χ̃'(n)²`, `ς = (χ̃_n - x)/χ̃'(n)`
(`tilde_ratio_sharp` for `√W = η♯_n (1 + O(1/c))`, Lipschitz bound `coshm1II_lip` over the cell `|χ̃_n - x| ≤ χ̃'(n) ≤ A/c`,
`vs_phase`).  Class: proved.
-/

@[expose] public section

open Set Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb UpperDesign UpperE1 OuterStrip FormalResearch.Special

set_option maxHeartbeats 1000000 in
theorem hole_bracketOf (D : OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xsplitOf D P.toCutoffParams c ≤ x → ∀ (a : ℝ) (n : ℕ),
      (Nsplit P.toCutoffParams c : ℝ) ≤ n → chiTildeOf D P.toCutoffParams c a = x → |a - n| ≤ 1 / 2 →
      |(Real.cosh (2 * π * Real.sqrt (cmbWOf D P c n / deriv (chiTildeOf D P.toCutoffParams c) n ^ 2)) -
          Real.cos (2 * π * ((chiTildeOf D P.toCutoffParams c n - x) / deriv (chiTildeOf D P.toCutoffParams c) n))) -
        (1 + coshm1II P c x - Real.cos (2 * π * (a - ⌊a⌋)))| ≤ K / c := by
  obtain ⟨C0, c1h, hC0, hc1h, hhyp⟩ := hole_hypsOf D P0 hν
  obtain ⟨Cr, c1r, hCr, hc1r, hrat⟩ := tilde_ratio_sharpOf D P0 hν
  obtain ⟨A, c1z, hA, hc1z, hsize⟩ := s1_size_lowOf D P0 hν
  obtain ⟨c1m, hc1m, hm⟩ := UpperE8.chiTildeOf_mono D P0 hν
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_geOf D P0 hν
  obtain ⟨cA, hAc⟩ := Acoef_le_one
  have hν0 : 0 < P0.ν0 := P0.ν0_pos
  set E0 : ℝ := C0 * (1 + Real.exp C0) with hE0
  have hE00 : 0 ≤ E0 := by positivity
  refine ⟨Real.sinh (6 * π) * (2 * π * (4 * Cr)) + 18 / rx * A + π * E0 / P0.ν0, by positivity, fun P hP => ?_⟩
  subst hP
  obtain ⟨c1e, hc1e, heta⟩ := etaSharp_le P
  have hKd := P.Kδ_pos
  have hCb1 := P.one_le_Cbuf
  obtain ⟨cb, hcb, hb⟩ := UpperE8.ell_le_eps (show 0 < 1 / (4 * P.Cbuf) by positivity)
  refine ⟨max (max (max c1h c1r) (max c1z c1e)) (max (max c1m c1x) (max (max cA cb) (max ((16 * P.Kδ) ^ 2 + 1)
      (max (4 * Cr + 2) ((E0 + 4) / P.ν0 + 2 / P.ν0))))),
    le_trans hc1h (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)), ?_⟩
  intro c hc x hx a n hnN hax han
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hch, hcr⟩, hcz, hce⟩, ⟨hcm, hcx⟩, ⟨hcA, hcb'⟩, hcd, hcCr, hcE⟩ := hc
  set P0 := P.toCutoffParams with hP0
  have hc1 : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  have h2c : 2 / P.ν0 ≤ c := by
    have : 0 ≤ (E0 + 4) / P.ν0 := by positivity
    linarith
  have hNge := nsplit_ge P0 h2c
  have hnn : P.ν0 * c / 2 ≤ (n : ℝ) := le_trans hNge.2 hnN
  have hcE' : E0 + 4 ≤ P.ν0 * c := by
    have h1 : (E0 + 4) / P.ν0 ≤ c := by
      have : 0 ≤ 2 / P.ν0 := by positivity
      linarith
    exact (div_le_iff₀ hν0).1 h1 |>.trans (le_of_eq (by ring))
  have hn2 : (2 : ℝ) ≤ n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  obtain ⟨hscale, -⟩ := hhyp P rfl c hch
  have hs1pos : 0 < deriv (chiTildeOf D P0 c) (n : ℝ) := hscale.pos n hn1
  obtain ⟨hxj0, -, -, hs1A, -⟩ := hsize c hcz (n : ℝ) (by linarith)
  obtain ⟨-, hr⟩ := hrat c hcr (n : ℝ) hnN
  set s1n := deriv (chiTildeOf D P0 c) (n : ℝ) with hs1n
  set xjn := xj1Of D.toOuterStripDatum P0 c (n : ℝ) with hxjn
  have hCrc : Cr / c ≤ 1 / 4 := by
    rw [div_le_iff₀ hc0]; linarith
  have hr1 := abs_le.1 (hr.trans hCrc |> fun h => h)
  have hrr := abs_le.1 hr
  -- ratio `q = xj1Of D.toOuterStripDatum/s1`
  have hr_lo : 1 / 2 ≤ s1n / xjn := by linarith [hrr.1]
  have hq_def : xjn / s1n = (s1n / xjn)⁻¹ := by rw [inv_div]
  have hq_le : |xjn / s1n - 1| ≤ 2 * (Cr / c) := by
    have h1 : xjn / s1n - 1 = (1 - s1n / xjn) / (s1n / xjn) := by field_simp
    rw [h1, abs_div, abs_of_pos (by linarith : (0 : ℝ) < s1n / xjn), div_le_iff₀ (by linarith)]
    have : |1 - s1n / xjn| ≤ Cr / c := by rw [abs_sub_comm]; exact hr
    nlinarith only [this, hr_lo, abs_nonneg (1 - s1n / xjn)]
  -- heights
  have hδ0 := delta_pos P0 hc1
  have hδ1 := (delta_lt_quarter P0 hcd).le
  have hxin : xiStar < chiTildeOf D P0 c (n : ℝ) := (hm c hcm).2 _ hn1
  obtain ⟨he0, he2⟩ := heta c hce _ hxin
  set Y := coshm1II P c (chiTildeOf D P0 c (n : ℝ)) with hY
  have hY0 := (coshm1II_facts P hc1 hxin hδ0 hδ1).1
  set η : ℝ := etaSharpOf D P c (n : ℝ) with hη
  have hη0 : 0 ≤ η := he0
  have hη2 : η ≤ 2 := he2
  have hcoshη : Real.cosh (2 * π * η) = 1 + Y := by
    have : 2 * π * η = Real.arcosh (1 + Y) := by
      show 2 * π * (Real.arcosh (1 + Y) / (2 * π)) = _
      field_simp
    rw [this, Real.cosh_arcosh (by linarith)]
  -- `√W = η q`
  have hq0 : 0 ≤ xjn / s1n := by positivity
  have hsqrt : Real.sqrt (cmbWOf D P c n / s1n ^ 2) = η * (xjn / s1n) := by
    have : cmbWOf D P c n / s1n ^ 2 = (η * (xjn / s1n)) ^ 2 := by
      show (η * xjn) ^ 2 / s1n ^ 2 = (η * (xjn / s1n)) ^ 2
      field_simp
    rw [this, Real.sqrt_sq (mul_nonneg hη0 hq0)]
  have hdiff : |η * (xjn / s1n) - η| ≤ 4 * (Cr / c) := by
    have : η * (xjn / s1n) - η = η * (xjn / s1n - 1) := by ring
    rw [this, abs_mul, abs_of_nonneg hη0]
    have h4 := mul_nonneg (sub_nonneg.2 hη2) (abs_nonneg (xjn / s1n - 1))
    nlinarith only [hη2, hq_le, hη0, abs_nonneg (xjn / s1n - 1), h4]
  have hu : 0 ≤ 2 * π * (η * (xjn / s1n)) := by positivity
  have hv : 0 ≤ 2 * π * η := by positivity
  have hCrc4 : 4 * (Cr / c) ≤ 1 := by linarith
  have hsc1 : 2 * π * (η * (xjn / s1n)) ≤ 6 * π := by
    have := (abs_le.1 hdiff).2
    nlinarith only [this, hη2, Real.pi_pos, hCrc4]
  have hsc2 : 2 * π * η ≤ 6 * π := by nlinarith only [hη2, Real.pi_pos]
  have hT1 : |Real.cosh (2 * π * (η * (xjn / s1n))) - (1 + Y)| ≤ Real.sinh (6 * π) * (2 * π * (4 * (Cr / c))) := by
    rw [← hcoshη]
    refine (abs_cosh_sub_cosh_le hu hv hsc1 hsc2).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sinh_nonneg_iff.2 (by positivity))
    have : 2 * π * (η * (xjn / s1n)) - 2 * π * η = 2 * π * (η * (xjn / s1n) - η) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    exact mul_le_mul_of_nonneg_left hdiff (by positivity)
  -- the cell
  have hxeq : x = chiTildeOf D P0 c a := hax.symm
  have hvo := vs_offset hscale hn2 han
  have hcellrel : |(chiTildeOf D P0 c n - x) / s1n| ≤ 1 := by
    rw [hxeq]
    have h1 : E0 / (4 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hnn, hcE', hν0, hE00]
    have h2 := abs_le.1 han
    have h3 := abs_le.1 hvo
    rw [abs_le]
    constructor <;> nlinarith only [h2.1, h2.2, h3.1, h3.2, h1, hE0]
  have hcell : |chiTildeOf D P0 c n - x| ≤ A / c := by
    have : |chiTildeOf D P0 c n - x| = |(chiTildeOf D P0 c n - x) / s1n| * s1n := by
      rw [abs_div, abs_of_pos hs1pos]; field_simp
    rw [this]
    calc |(chiTildeOf D P0 c n - x) / s1n| * s1n ≤ 1 * s1n := mul_le_mul_of_nonneg_right hcellrel hs1pos.le
      _ ≤ A / c := by linarith
  -- Lipschitz
  have hρx : xiStar + rx ≤ x := le_trans (hxs c hcx) hx
  have hρn : xiStar + rx ≤ chiTildeOf D P0 c (n : ℝ) := by
    have hmono := (hm c hcm).1
    have : chiTildeOf D P0 c (Nsplit P0 c : ℝ) ≤ chiTildeOf D P0 c (n : ℝ) :=
      hmono (mem_Ici.2 hNge.1) (mem_Ici.2 hn1) hnN
    exact le_trans (hxs c hcx) this
  have hCb : P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ 1 / 4 := by
    have := hb c hcb'
    calc P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ P.Cbuf * (1 / (4 * P.Cbuf)) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = 1 / 4 := by field_simp
  have hlip := UpperE8.coshm1II_lip P hc1 hrx hδ0 hδ1 hCb (hAc c hcA) hρn hρx
  have hT2 : |Y - coshm1II P c x| ≤ 18 / rx * (A / c) :=
    hlip.trans (mul_le_mul_of_nonneg_left hcell (by positivity))
  -- phase
  have hph := vs_phase hscale hn2 han
  rw [← hxeq] at hph
  have hfrac : Real.cos (2 * π * (a - ⌊a⌋)) = Real.cos (2 * π * a) := by
    rw [← Real.cos_sub_int_mul_two_pi (2 * π * a) ⌊a⌋]; congr 1; ring
  have hT3 : |Real.cos (2 * π * ((chiTildeOf D P0 c n - x) / s1n)) - Real.cos (2 * π * (a - ⌊a⌋))| ≤ π * E0 / (P.ν0 * c) := by
    rw [hfrac]
    refine hph.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ π * C0 * (1 + Real.exp C0) := by positivity
    nlinarith only [this, hnn, hν0, hE0]
  rw [hsqrt]
  have hKc : (Real.sinh (6 * π) * (2 * π * (4 * Cr)) + 18 / rx * A + π * E0 / P.ν0) / c =
      Real.sinh (6 * π) * (2 * π * (4 * (Cr / c))) + 18 / rx * (A / c) + π * E0 / (P.ν0 * c) := by
    field_simp
  rw [hKc]
  have e1 := abs_le.1 hT1
  have e2 := abs_le.1 hT2
  have e3 := abs_le.1 hT3
  rw [abs_le]
  constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

theorem hole_bracket (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xsplit P.toCutoffParams c ≤ x → ∀ (a : ℝ) (n : ℕ),
      (Nsplit P.toCutoffParams c : ℝ) ≤ n → chiTilde P.toCutoffParams c a = x → |a - n| ≤ 1 / 2 →
      |(Real.cosh (2 * π * Real.sqrt (cmbW P c n / deriv (chiTilde P.toCutoffParams c) n ^ 2)) -
          Real.cos (2 * π * ((chiTilde P.toCutoffParams c n - x) / deriv (chiTilde P.toCutoffParams c) n))) -
        (1 + coshm1II P c x - Real.cos (2 * π * (a - ⌊a⌋)))| ≤ K / c := by
  obtain ⟨K, hK, h⟩ := hole_bracketOf virasoroOuterTipDatum P0 hν
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨c1, hc1, hc⟩ := h P hP
  refine ⟨c1, hc1, fun c hcc x hx a n hnN hax han => ?_⟩
  have hc0 : 0 < c := by linarith
  have hfun := chiTildeOf_virasoro_fun P.toCutoffParams hc0
  have hx' : xsplitOf virasoroOuterTipDatum P.toCutoffParams c ≤ x := by rwa [xsplitOf_virasoro_pos P.toCutoffParams hc0]
  have h1 := hc c hcc x hx' a n hnN (by simpa only [hfun] using hax) han
  rw [hfun, cmbWOf_virasoro P hc0] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.hole_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hole_bracket

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
