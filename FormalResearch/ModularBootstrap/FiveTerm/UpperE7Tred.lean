module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartPsi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipClose
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit

/-!
# FIVE-U package E7, part 5: `σ̂` strictly increasing on the window, and the reduced first factor `T_red`

On `[x_-, x_split]`, `x_- = ξ_* - r_*` (including the tip lobe `x < ξ_*`) the chart `σ̂` is differentiable with
`σ̂' > 0` (`sigmaHat_window`).  The first Blaschke factor `t(x) = tanh(π(x-χ'_1)/2) tanh(π(x+χ'_1)/2)` vanishes exactly
at `χ'_1` as does `σ̂(x) - σ̂(χ'_1)`; `Tred := t / (σ̂ - σ̂(χ'_1))` (defined by `dslope`s) is continuous and positive on the
window, with `t = (σ̂ - σ̂(χ'_1)) Tred` (`tred_spec`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

lemma lam_pos' {c : ℝ} (hc : 0 < c) : 0 < lam c := by
  have := kTip_pos
  unfold lam lambdaComb; positivity

/-! ### Over a datum (`FIVE-W` U9) -/

/-- **`σ̂^{(D)}' > 0` on `[ξ_* - r_1, x_split^{(D)}]`** over `D : OuterTipDatum` (`FIVE-W` U9). -/
theorem sigmaHatOf_window (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      xsplitOf D P c ≤ xiStar + 1 ∧ ∀ x : ℝ, xiStar - r1 ≤ x → x ≤ xsplitOf D P c →
        ∃ d : ℝ, HasDerivAt (sigmaHatOf D P c) d x ∧ 0 < d := by
  obtain ⟨r1, hr1, hr1ξ, c1a, hc1a, h⟩ := tauHatOf_deriv_quarter D P
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, ht⟩ := tilde_derivsOf D P hν
  refine ⟨r1, hr1, hr1ξ, max (max c1a c1t) (2 / P.ν0), ?_, fun c hc => ?_⟩
  · have := le_max_left c1a c1t
    linarith [le_max_left (max c1a c1t) (2 / P.ν0)]
  have hca : c1a ≤ c := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hc)
  have hct : c1t ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hc)
  have hcN : 2 / P.ν0 ≤ c := le_trans (le_max_right _ _) hc
  have hc0 : 0 < c := by linarith
  obtain ⟨t1, t2, t3, -, -, hN⟩ := ht c hct
  have hNge := (nsplit_ge P hcN).1
  have hxs : xsplitOf D P c ≤ xiStar + 1 := by
    obtain ⟨-, h2, -⟩ := hN (Nsplit P c : ℝ) hNge (by
      have : (Nsplit P c : ℝ) ≤ 2 * (Nsplit P c : ℝ) := by linarith
      exact this)
    exact h2
  refine ⟨hxs, fun x hx1 hx2 => ?_⟩
  obtain ⟨d, hd, hd4⟩ := h c hca x hx1 (by linarith)
  refine ⟨d / lam c, hd.div_const (lam c), ?_⟩
  have := lam_pos' hc0
  positivity

/-- A strict-monotone `σ̂^{(D)}` on any window `[lo, x_split^{(D)}]` with `lo ≥ ξ_* - r_1`. -/
theorem sigmaHatOf_strictMonoOn (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ lo : ℝ, xiStar - r1 ≤ lo →
      StrictMonoOn (sigmaHatOf D P c) (Icc lo (xsplitOf D P c)) := by
  obtain ⟨r1, hr1, hr1ξ, c1, hc1, h⟩ := sigmaHatOf_window D P hν
  refine ⟨r1, hr1, hr1ξ, c1, hc1, fun c hc lo hlo => ?_⟩
  obtain ⟨-, hd⟩ := h c hc
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · intro x hx
    obtain ⟨d, hdx, -⟩ := hd x (by linarith [hx.1]) hx.2
    exact hdx.continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨d, hdx, hd0⟩ := hd x (by linarith [hx.1]) hx.2.le
    rw [hdx.deriv]; exact hd0


/-- **`σ̂' > 0` on `[ξ_* - r_1, x_split]`** (Virasoro instance of `sigmaHatOf_window`, through `virasoro_tip_window_eq`). -/
theorem sigmaHat_window (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      xsplit P c ≤ xiStar + 1 ∧ ∀ x : ℝ, xiStar - r1 ≤ x → x ≤ xsplit P c →
        ∃ d : ℝ, HasDerivAt (sigmaHat P c) d x ∧ 0 < d := by
  obtain ⟨r1, hr1, hr1ξ, c1, hc1, h⟩ := sigmaHatOf_window virasoroOuterTipDatum P hν
  obtain ⟨ρ, hρ, hwin⟩ := virasoro_tip_window_eq
  refine ⟨min r1 (ρ / 2), lt_min hr1 (half_pos hρ), (min_le_left _ _).trans_lt hr1ξ, c1, hc1, fun c hc => ?_⟩
  have hc0 : 0 < c := by linarith
  have hxs := UpperE6.xsplitOf_virasoro_pos P hc0
  obtain ⟨h1, h2⟩ := h c hc
  rw [hxs] at h1 h2
  refine ⟨h1, fun x hx1 hx2 => ?_⟩
  obtain ⟨d, hd, hd0⟩ := h2 x (by linarith [min_le_left r1 (ρ / 2)]) hx2
  refine ⟨d, hd.congr_of_eventuallyEq ?_, hd0⟩
  filter_upwards [Ioi_mem_nhds (show xiStar - ρ < x by linarith [min_le_right r1 (ρ / 2)])] with y hy
  unfold sigmaHat sigmaHatOf
  rw [(hwin P c y hy).1]

/-- A strict-monotone `σ̂` on any window `[lo, x_split]` with `lo ≥ ξ_* - r_1`. -/
theorem sigmaHat_strictMonoOn (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ lo : ℝ, xiStar - r1 ≤ lo →
      StrictMonoOn (sigmaHat P c) (Icc lo (xsplit P c)) := by
  obtain ⟨r1, hr1, hr1ξ, c1, hc1, h⟩ := sigmaHat_window P hν
  refine ⟨r1, hr1, hr1ξ, c1, hc1, fun c hc lo hlo => ?_⟩
  obtain ⟨-, hd⟩ := h c hc
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · intro x hx
    obtain ⟨d, hdx, -⟩ := hd x (by linarith [hx.1]) hx.2
    exact hdx.continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨d, hdx, hd0⟩ := hd x (by linarith [hx.1]) hx.2.le
    rw [hdx.deriv]; exact hd0


lemma tanh_sign {u : ℝ} (hu : 0 < u) : 0 < Real.tanh u := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 hu) (Real.cosh_pos u)

lemma tanh_sign_neg {u : ℝ} (hu : u < 0) : Real.tanh u < 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_neg_of_neg_of_pos (Real.sinh_neg_iff.2 hu) (Real.cosh_pos u)

lemma continuous_tanh' : Continuous Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := by funext x; exact Real.tanh_eq_sinh_div_cosh x
  rw [this]; exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')

/-- The shifted `tanh` factor `g_a(y) = tanh(π (y-a)/2)`. -/
noncomputable def tanhShift (a y : ℝ) : ℝ := Real.tanh (π * (y - a) / 2)

lemma hasDerivAt_tanhShift (a : ℝ) : HasDerivAt (tanhShift a) (π / 2) a := by
  have hu : HasDerivAt (fun y : ℝ => π * (y - a) / 2) (π / 2) a := by
    simpa using (((hasDerivAt_id a).sub_const a).const_mul π).div_const 2
  have hs := (Real.hasDerivAt_sinh (π * (a - a) / 2)).comp a hu
  have hco := (Real.hasDerivAt_cosh (π * (a - a) / 2)).comp a hu
  have hq := hs.div hco (Real.cosh_pos _).ne'
  have e : tanhShift a = fun y => Real.sinh (π * (y - a) / 2) / Real.cosh (π * (y - a) / 2) := by
    funext y; unfold tanhShift; rw [Real.tanh_eq_sinh_div_cosh]
  rw [e]
  refine (hq.congr_deriv ?_)
  simp

lemma dslope_tanhShift_pos {a x : ℝ} : 0 < dslope (tanhShift a) a x := by
  by_cases hx : x = a
  · subst hx
    rw [dslope_same, (hasDerivAt_tanhShift x).deriv]; positivity
  · rw [dslope_of_ne _ hx, slope_def_field]
    have h0 : tanhShift a a = 0 := by unfold tanhShift; simp
    rw [h0, sub_zero]
    rcases lt_or_gt_of_ne hx with h | h
    · exact div_pos_of_neg_of_neg (tanh_sign_neg (by nlinarith [Real.pi_pos])) (by linarith)
    · exact div_pos (tanh_sign (by nlinarith [Real.pi_pos])) (by linarith)

lemma dslope_pos_of_strictMonoOn {f : ℝ → ℝ} {S : Set ℝ} {a x d : ℝ} (hf : StrictMonoOn f S) (ha : a ∈ S)
    (hx : x ∈ S) (hd : HasDerivAt f d a) (hd0 : 0 < d) : 0 < dslope f a x := by
  by_cases h : x = a
  · subst h; rw [dslope_same, hd.deriv]; exact hd0
  · rw [dslope_of_ne _ h, slope_def_field]
    rcases lt_or_gt_of_ne h with h' | h'
    · exact div_pos_of_neg_of_neg (by linarith [hf hx ha h']) (by linarith)
    · exact div_pos (by linarith [hf ha hx h']) (by linarith)

/-- The reduced first factor `T_red(x) = t(x)/(σ̂(x) - σ̂(χ'_1))` (by `dslope`s: finite at `x = χ'_1`). -/
noncomputable def Tred (P : CutoffParams) (c d x : ℝ) : ℝ :=
  dslope (tanhShift (chi1 P c d)) (chi1 P c d) x * Real.tanh (π * (x + chi1 P c d) / 2) /
    dslope (sigmaHat P c) (chi1 P c d) x

/-- **`T_red`: continuous, positive, and `t = (σ̂ - σ̂(χ'_1)) T_red` on the window** `[lo, x_split]`, `lo ≥ ξ_* - r_1`. -/
theorem tred_spec (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ lo : ℝ, xiStar - r1 ≤ lo → lo ≤ xiStar →
      ∀ d : ℝ, |d| ≤ 1 / 100 →
        ContinuousOn (Tred P c d) (Icc lo (xsplit P c)) ∧ (∀ x ∈ Icc lo (xsplit P c), 0 < Tred P c d x) ∧
        ∀ x ∈ Icc lo (xsplit P c),
          firstFac P c d x = (sigmaHat P c x - sigmaHat P c (chi1 P c d)) * Tred P c d x := by
  obtain ⟨r1, hr1, hr1ξ, c1a, hc1a, hw⟩ := sigmaHat_window P hν
  obtain ⟨r1', hr1', hr1ξ', c1b, hc1b, hm⟩ := sigmaHat_strictMonoOn P hν
  obtain ⟨rg, hrg, c1e, hc1e, hge⟩ := xsplit_ge P hν
  obtain ⟨Q, c1c, hQ, hc1c, hcl⟩ := UpperE6.chi1_close P
  obtain ⟨c1d, hc1d, hlam⟩ := UpperE1.lam_le_of_large (ε := rg / (Q + 1)) (by positivity)
  refine ⟨min r1 r1', lt_min hr1 hr1', lt_of_le_of_lt (min_le_left _ _) hr1ξ,
    max (max (max c1a c1b) (max c1c c1d)) c1e, ?_, fun c hc lo hlo hloξ d hd => ?_⟩
  · have := le_max_left c1a c1b
    have := le_max_left (max c1a c1b) (max c1c c1d)
    linarith [le_max_left (max (max c1a c1b) (max c1c c1d)) c1e]
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hca, hcb⟩, hcc, hcd⟩, hce⟩ := hc
  have hc0 : 0 < c := by linarith
  have hlo1 : xiStar - r1 ≤ lo := le_trans (by linarith [min_le_left r1 r1']) hlo
  have hlo2 : xiStar - r1' ≤ lo := le_trans (by linarith [min_le_right r1 r1']) hlo
  have hlop : 0 < lo := by linarith [min_le_left r1 r1', xiStar_pos]
  obtain ⟨-, hd1⟩ := hw c hca
  have hmono := hm c hcb lo hlo2
  obtain ⟨hξa, hQa⟩ := hcl c hcc d hd
  have hlamc := hlam c hcd
  have hQl : Q * lam c ≤ rg := by
    have h1 : lam c * (Q + 1) ≤ rg := by
      have := mul_le_mul_of_nonneg_right hlamc (show (0 : ℝ) ≤ Q + 1 by linarith)
      rwa [div_mul_cancel₀ _ (by linarith : Q + 1 ≠ 0)] at this
    nlinarith only [h1, lam_pos' hc0, hQ]
  have hasp : chi1 P c d ≤ xsplit P c := by linarith [hge c hce]
  set a := chi1 P c d with ha
  have haW : a ∈ Icc lo (xsplit P c) := ⟨by linarith, hasp⟩
  obtain ⟨da, hda, hda0⟩ := hd1 a (by linarith) hasp
  have hDpos : ∀ x ∈ Icc lo (xsplit P c), 0 < dslope (sigmaHat P c) a x := fun x hx =>
    dslope_pos_of_strictMonoOn hmono haW hx hda hda0
  have hApos : ∀ x : ℝ, 0 < dslope (tanhShift a) a x := fun x => dslope_tanhShift_pos
  have hTpos : ∀ x ∈ Icc lo (xsplit P c), 0 < Real.tanh (π * (x + a) / 2) := fun x hx =>
    tanh_sign (by nlinarith [Real.pi_pos, hx.1])
  have hcg : Continuous (tanhShift a) := by
    unfold tanhShift; exact continuous_tanh'.comp (by fun_prop)
  have hcσ : ∀ x ∈ Icc lo (xsplit P c), ContinuousWithinAt (sigmaHat P c) (Icc lo (xsplit P c)) x := by
    intro x hx
    obtain ⟨dx, hdx, -⟩ := hd1 x (by linarith [hx.1]) hx.2
    exact hdx.continuousAt.continuousWithinAt
  have hcD : ContinuousOn (dslope (sigmaHat P c) a) (Icc lo (xsplit P c)) := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa
      exact ((continuousAt_dslope_same).2 hda.differentiableAt).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hxa).2 (hcσ x hx)
  have hcA : ContinuousOn (dslope (tanhShift a) a) (Icc lo (xsplit P c)) := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa
      exact ((continuousAt_dslope_same).2 (hasDerivAt_tanhShift a).differentiableAt).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hxa).2 hcg.continuousWithinAt
  have hcT : ContinuousOn (fun x : ℝ => Real.tanh (π * (x + a) / 2)) (Icc lo (xsplit P c)) :=
    (continuous_tanh'.comp (by fun_prop)).continuousOn
  refine ⟨(hcA.mul hcT).div hcD (fun x hx => (hDpos x hx).ne'), fun x hx => ?_, fun x hx => ?_⟩
  · unfold Tred; exact div_pos (mul_pos (hApos x) (hTpos x hx)) (hDpos x hx)
  · have h1 := sub_smul_dslope (tanhShift a) a x
    have h2 := sub_smul_dslope (sigmaHat P c) a x
    simp only [smul_eq_mul] at h1 h2
    have h0 : tanhShift a a = 0 := by unfold tanhShift; simp
    rw [h0, sub_zero] at h1
    unfold firstFac Tred
    have hD := (hDpos x hx).ne'
    rw [← h2]
    have : Real.tanh (π * (x - a) / 2) = tanhShift a x := rfl
    rw [this, ← h1, ← ha]
    field_simp


/-- The reduced first factor `T_red^{(D)}(x) = t(x)/(σ̂^{(D)}(x) - σ̂^{(D)}(χ'_1))` over `D : OuterTipDatum`. -/
noncomputable def TredOf (D : OuterTipDatum) (P : CutoffParams) (c d x : ℝ) : ℝ :=
  dslope (tanhShift (chi1Of D P c d)) (chi1Of D P c d) x * Real.tanh (π * (x + chi1Of D P c d) / 2) /
    dslope (sigmaHatOf D P c) (chi1Of D P c d) x

/-- **`T_red^{(D)}`: continuous, positive, and `t = (σ̂ - σ̂(χ'_1)) T_red` on the window** `[lo, x_split^{(D)}]`, `lo ≥ ξ_* - r_1`. -/
theorem tredOf_spec (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ r1 : ℝ, 0 < r1 ∧ r1 < xiStar ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ lo : ℝ, xiStar - r1 ≤ lo → lo ≤ xiStar →
      ∀ d : ℝ, |d| ≤ 1 / 100 →
        ContinuousOn (TredOf D P c d) (Icc lo (xsplitOf D P c)) ∧ (∀ x ∈ Icc lo (xsplitOf D P c), 0 < TredOf D P c d x) ∧
        ∀ x ∈ Icc lo (xsplitOf D P c),
          firstFacOf D P c d x = (sigmaHatOf D P c x - sigmaHatOf D P c (chi1Of D P c d)) * TredOf D P c d x := by
  obtain ⟨r1, hr1, hr1ξ, c1a, hc1a, hw⟩ := sigmaHatOf_window D P hν
  obtain ⟨r1', hr1', hr1ξ', c1b, hc1b, hm⟩ := sigmaHatOf_strictMonoOn D P hν
  obtain ⟨rg, hrg, c1e, hc1e, hge⟩ := xsplit_geOf D P hν
  obtain ⟨Q, c1c, hQ, hc1c, hcl⟩ := UpperE6.chi1Of_close D P
  obtain ⟨c1d, hc1d, hlam⟩ := UpperE1.lam_le_of_large (ε := rg / (Q + 1)) (by positivity)
  refine ⟨min r1 r1', lt_min hr1 hr1', lt_of_le_of_lt (min_le_left _ _) hr1ξ,
    max (max (max c1a c1b) (max c1c c1d)) c1e, ?_, fun c hc lo hlo hloξ d hd => ?_⟩
  · have := le_max_left c1a c1b
    have := le_max_left (max c1a c1b) (max c1c c1d)
    linarith [le_max_left (max (max c1a c1b) (max c1c c1d)) c1e]
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hca, hcb⟩, hcc, hcd⟩, hce⟩ := hc
  have hc0 : 0 < c := by linarith
  have hlo1 : xiStar - r1 ≤ lo := le_trans (by linarith [min_le_left r1 r1']) hlo
  have hlo2 : xiStar - r1' ≤ lo := le_trans (by linarith [min_le_right r1 r1']) hlo
  have hlop : 0 < lo := by linarith [min_le_left r1 r1', xiStar_pos]
  obtain ⟨-, hd1⟩ := hw c hca
  have hmono := hm c hcb lo hlo2
  obtain ⟨hξa, hQa⟩ := hcl c hcc d hd
  have hlamc := hlam c hcd
  have hQl : Q * lam c ≤ rg := by
    have h1 : lam c * (Q + 1) ≤ rg := by
      have := mul_le_mul_of_nonneg_right hlamc (show (0 : ℝ) ≤ Q + 1 by linarith)
      rwa [div_mul_cancel₀ _ (by linarith : Q + 1 ≠ 0)] at this
    nlinarith only [h1, lam_pos' hc0, hQ]
  have hasp : chi1Of D P c d ≤ xsplitOf D P c := by linarith [hge c hce]
  set a := chi1Of D P c d with ha
  have haW : a ∈ Icc lo (xsplitOf D P c) := ⟨by linarith, hasp⟩
  obtain ⟨da, hda, hda0⟩ := hd1 a (by linarith) hasp
  have hDpos : ∀ x ∈ Icc lo (xsplitOf D P c), 0 < dslope (sigmaHatOf D P c) a x := fun x hx =>
    dslope_pos_of_strictMonoOn hmono haW hx hda hda0
  have hApos : ∀ x : ℝ, 0 < dslope (tanhShift a) a x := fun x => dslope_tanhShift_pos
  have hTpos : ∀ x ∈ Icc lo (xsplitOf D P c), 0 < Real.tanh (π * (x + a) / 2) := fun x hx =>
    tanh_sign (by nlinarith [Real.pi_pos, hx.1])
  have hcg : Continuous (tanhShift a) := by
    unfold tanhShift; exact continuous_tanh'.comp (by fun_prop)
  have hcσ : ∀ x ∈ Icc lo (xsplitOf D P c), ContinuousWithinAt (sigmaHatOf D P c) (Icc lo (xsplitOf D P c)) x := by
    intro x hx
    obtain ⟨dx, hdx, -⟩ := hd1 x (by linarith [hx.1]) hx.2
    exact hdx.continuousAt.continuousWithinAt
  have hcD : ContinuousOn (dslope (sigmaHatOf D P c) a) (Icc lo (xsplitOf D P c)) := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa
      exact ((continuousAt_dslope_same).2 hda.differentiableAt).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hxa).2 (hcσ x hx)
  have hcA : ContinuousOn (dslope (tanhShift a) a) (Icc lo (xsplitOf D P c)) := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa
      exact ((continuousAt_dslope_same).2 (hasDerivAt_tanhShift a).differentiableAt).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hxa).2 hcg.continuousWithinAt
  have hcT : ContinuousOn (fun x : ℝ => Real.tanh (π * (x + a) / 2)) (Icc lo (xsplitOf D P c)) :=
    (continuous_tanh'.comp (by fun_prop)).continuousOn
  refine ⟨(hcA.mul hcT).div hcD (fun x hx => (hDpos x hx).ne'), fun x hx => ?_, fun x hx => ?_⟩
  · unfold TredOf; exact div_pos (mul_pos (hApos x) (hTpos x hx)) (hDpos x hx)
  · have h1 := sub_smul_dslope (tanhShift a) a x
    have h2 := sub_smul_dslope (sigmaHatOf D P c) a x
    simp only [smul_eq_mul] at h1 h2
    have h0 : tanhShift a a = 0 := by unfold tanhShift; simp
    rw [h0, sub_zero] at h1
    unfold firstFacOf TredOf
    have hD := (hDpos x hx).ne'
    rw [← h2]
    have : Real.tanh (π * (x - a) / 2) = tanhShift a x := rfl
    rw [this, ← h1, ← ha]
    field_simp



/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tredOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tredOf_spec

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHatOf_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHatOf_strictMonoOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tred_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tred_spec

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_strictMonoOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
