module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Quantile
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Ext
public import FormalResearch.ModularBootstrap.Upper.Ramped.RampedRegionOneAiry

/-!
# FIVE-U `E10`, clause (1): the disc `|u| < κ τ_0/(2λ)` (C14 proof, step (a); `ctu:tip-kernel` (2))

Clause (1) of `E10` (`UpperEstimatesA5.lean`, section 3) for `R' = κ τ_0/(2λ)`:
* `|a_{N_split+1}| < R'`, and
* `|κ σ̂(x)| < R'` for `ξ_* - r_* ≤ x ≤ x_split`.

Parametrised over `D : OuterTipDatum` (`TipWindowBoundOf D`, `e10_discOf D`), with the Virasoro
declaration `e10_disc` re-derived by instantiating at `virasoroOuterTipDatum`.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE10Disc

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- **Input (uniform tip-window bound over `D : OuterTipDatum`).** There are `C_w, ρ > 0` such that
for every `P_0` with `ν_0 ≤ k_tip/10` there is `c_1` with `|τ̂_D(x)| ≤ C_w (ν_0^{2/3} + |x - ξ_*|)`
for all `c ≥ c_1` and all `x ∈ [ξ_* - ρ, x_split_D]`. -/
def TipWindowBoundOf (D : OuterTipDatum) : Prop :=
  ∃ Cw ρ : ℝ, 0 < Cw ∧ 0 < ρ ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ kTip / 10 → ∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c →
    ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ UpperE1.xsplitOf D P0 c →
      |UpperE1.tauHatOf D P0 c x| ≤ Cw * (P0.ν0 ^ (2 / 3 : ℝ) + |x - xiStar|)

/-- **Input (uniform tip-window bound; Virasoro specialization).** -/
def TipWindowBound : Prop :=
  ∃ Cw ρ : ℝ, 0 < Cw ∧ 0 < ρ ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ kTip / 10 → ∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c →
    ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xsplit P0 c →
      |tauHat P0 c x| ≤ Cw * (P0.ν0 ^ (2 / 3 : ℝ) + |x - xiStar|)

/-- Agreement of `tauHatOf virasoroOuterTipDatum` and `sigmaHatOf virasoroOuterTipDatum` with the
Virasoro `tauHat` and `sigmaHat` on `x ≥ ξ_* - ρ` (including the near-tip lobe `x < ξ_*`). -/
lemma virasoro_tauHatOf_eq_near :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ (P0 : CutoffParams) (c x : ℝ), xiStar - ρ ≤ x →
      UpperE1.tauHatOf virasoroOuterTipDatum P0 c x = tauHat P0 c x ∧
      UpperE1.sigmaHatOf virasoroOuterTipDatum P0 c x = sigmaHat P0 c x := by
  obtain ⟨rτ, hrτ, hψ⟩ := UpperE0.psiDeltaOf_virasoro_eq_near
  have hcont : ContinuousAt langerTau xiStar :=
    (contDiffOn_langerTau 1).continuousOn.continuousAt (Ioi_mem_nhds xiStar_pos)
  have hev : ∀ᶠ x in 𝓝 xiStar, |langerTau x| < rτ := by
    have := hcont.eventually (Metric.ball_mem_nhds (langerTau xiStar) hrτ)
    filter_upwards [this] with x hx
    simpa only [Real.dist_eq, langerTau_xiStar, sub_zero] using hx
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨min (ε / 2) (xiStar / 2), lt_min (half_pos hε) (half_pos xiStar_pos),
    (min_le_right _ _).trans_lt (half_lt_self xiStar_pos), fun P0 c x hx => ?_⟩
  have htau : UpperE1.tauHatOf virasoroOuterTipDatum P0 c x = tauHat P0 c x := by
    rcases le_or_gt xiStar x with hge | hlt
    · exact UpperE1.tauHatOf_virasoro P0 c hge
    · have hmem : x ∈ Metric.ball xiStar ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : min (ε / 2) (xiStar / 2) ≤ ε / 2 := min_le_left _ _
        constructor <;> linarith
      unfold UpperE1.tauHatOf tauHat
      rw [hψ (delta P0 c) (langerTau x) (hball x hmem)]
  exact ⟨htau, by unfold UpperE1.sigmaHatOf sigmaHat; rw [htau]⟩

/-- **`E10` clause (1) over `D : OuterTipDatum`**, in the `UniformEst` shape: `τ_0` first, then
`r_0, ν_max`, then `c_1` after `P_0` and uniform in `r_s` (`ctu:tip-kernel` (2)). -/
theorem e10_discOf (D : OuterTipDatum) (hTip : TipWindowBoundOf D) (τ0 : ℝ) (hτ0 : 0 < τ0) :
    ∃ r0 νmax : ℝ, 0 < r0 ∧ 0 < νmax ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ νmax → ∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c →
      ∀ rs : ℝ, 0 < rs → rs ≤ r0 →
        |airyZero (Nsplit P0 c + 1)| < kappaComb * τ0 / (2 * lam c) ∧
        ∀ x : ℝ, xiStar - rs ≤ x → x ≤ UpperE1.xsplitOf D P0 c →
          |kappaComb * UpperE1.sigmaHatOf D P0 c x| < kappaComb * τ0 / (2 * lam c) := by
  obtain ⟨Cw, ρ, hCw, hρ, hT⟩ := hTip
  have hk : 0 < kTip := kTip_pos
  have hκ : 0 < kappaComb := kappaComb_pos
  have hr : 0 < τ0 / (8 * Cw) := by positivity
  have hCwr : Cw * (τ0 / (8 * Cw) + τ0 / (8 * Cw)) = τ0 / 4 := by field_simp; ring
  have hB : 0 < kappaComb * τ0 / 2 := by positivity
  have hq : 0 < min 1 ((kappaComb * τ0 / 2) ^ 3) := lt_min one_pos (by positivity)
  have hq1 : min 1 ((kappaComb * τ0 / 2) ^ 3) ≤ 1 := min_le_left _ _
  have hqB : min 1 ((kappaComb * τ0 / 2) ^ 3) ≤ (kappaComb * τ0 / 2) ^ 3 := min_le_right _ _
  set r : ℝ := τ0 / (8 * Cw) with hr_def
  set B : ℝ := kappaComb * τ0 / 2 with hB_def
  set q : ℝ := min 1 (B ^ 3) with hq_def
  have hr32 : 0 < r ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hr _
  refine ⟨min ρ r, min (kTip / 10) (min (r ^ 2 / 24) (min (kTip * q / 11) (r ^ (3 / 2 : ℝ)))),
    lt_min hρ hr, lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) hr32)), ?_⟩
  intro P0 hP0
  have hν1 : P0.ν0 ≤ kTip / 10 := hP0.trans (min_le_left _ _)
  have hν2 : P0.ν0 ≤ r ^ 2 / 24 := hP0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hν3 : P0.ν0 ≤ kTip * q / 11 :=
    hP0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hν4 : P0.ν0 ≤ r ^ (3 / 2 : ℝ) :=
    hP0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hν0 : 0 < P0.ν0 := P0.ν0_pos
  have hνr : P0.ν0 ^ (2 / 3 : ℝ) ≤ r := by
    calc P0.ν0 ^ (2 / 3 : ℝ) ≤ (r ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow hν0.le hν4 (by norm_num)
      _ = r := by rw [← Real.rpow_mul hr.le]; norm_num
  obtain ⟨c1X, -, hX⟩ := UpperE1.xsplit_ltOf D P0 hν1 hr hν2
  obtain ⟨c1T, hT1⟩ := hT P0 hν1
  refine ⟨max (max c1X c1T) (max 1 (1 / P0.ν0)), fun c hc => ?_⟩
  have hcX : c1X ≤ c := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hc)
  have hcT : c1T ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hc)
  have hcA : max 1 (1 / P0.ν0) ≤ c := le_trans (le_max_right _ _) hc
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcA
  have hc0 : 0 < c := by linarith
  have hνc : 1 ≤ P0.ν0 * c := by
    have h1 : 1 / P0.ν0 ≤ c := (le_max_right _ _).trans hcA
    rw [div_le_iff₀ hν0] at h1
    linarith [mul_comm c P0.ν0]
  have hl : 0 < lam c := by
    unfold lam lambdaComb; have := hk; positivity
  intro rs hrs hrsr
  refine ⟨?_, ?_⟩
  · have hNle : ((Nsplit P0 c : ℕ) : ℝ) ≤ P0.ν0 * c := Nat.floor_le (by positivity)
    have hNlt : P0.ν0 * c < ((Nsplit P0 c : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one (P0.ν0 * c)
    have hn1 : 1 ≤ Nsplit P0 c + 1 := by omega
    have h1 := Upper.Ramped.airyZero_abs_le_pow hn1
    have hnc : ((Nsplit P0 c + 1 : ℕ) : ℝ) ≤ 2 * (P0.ν0 * c) := by
      push_cast; linarith
    have h0 : 0 ≤ |airyZero (Nsplit P0 c + 1)| := abs_nonneg _
    have hcube1 : |airyZero (Nsplit P0 c + 1)| ^ 3 ≤ (3 * ((Nsplit P0 c + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ h0 h1 3
    have hpow : (((Nsplit P0 c + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = ((Nsplit P0 c + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hcube2 : |airyZero (Nsplit P0 c + 1)| ^ 3 ≤ 27 * (2 * (P0.ν0 * c)) ^ 2 := by
      have hsq : ((Nsplit P0 c + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (P0.ν0 * c)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hnc 2
      calc |airyZero (Nsplit P0 c + 1)| ^ 3 ≤ (3 * ((Nsplit P0 c + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := hcube1
        _ = 27 * (((Nsplit P0 c + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by ring
        _ = 27 * ((Nsplit P0 c + 1 : ℕ) : ℝ) ^ 2 := by rw [hpow]
        _ ≤ 27 * (2 * (P0.ν0 * c)) ^ 2 := by linarith
    have hcubeL : lam c ^ 3 = 1 / (kTip * c) ^ 2 := UpperE1.lambdaComb_cube hc0
    have hcomp : (lam c * |airyZero (Nsplit P0 c + 1)|) ^ 3 < B ^ 3 := by
      have hkey : 108 * P0.ν0 ^ 2 / kTip ^ 2 ≤ 108 * q ^ 2 / 121 := by
        have hsq : P0.ν0 ^ 2 ≤ (kTip * q / 11) ^ 2 := pow_le_pow_left₀ hν0.le hν3 2
        have hexp : (kTip * q / 11) ^ 2 = kTip ^ 2 * q ^ 2 / 121 := by ring
        rw [div_le_iff₀ (by positivity)]
        linarith [hsq, hexp]
      have hqsq : q ^ 2 ≤ q := by
        have : q ^ 2 = q * q := by ring
        have hq1' : q * q ≤ q * 1 := mul_le_mul_of_nonneg_left hq1 hq.le
        linarith
      have hq2 : 108 * q ^ 2 / 121 < q := by linarith
      have hval : lam c ^ 3 * (27 * (2 * (P0.ν0 * c)) ^ 2) = 108 * P0.ν0 ^ 2 / kTip ^ 2 := by
        rw [hcubeL]; field_simp; ring
      calc (lam c * |airyZero (Nsplit P0 c + 1)|) ^ 3
          = lam c ^ 3 * |airyZero (Nsplit P0 c + 1)| ^ 3 := by ring
        _ ≤ lam c ^ 3 * (27 * (2 * (P0.ν0 * c)) ^ 2) :=
            mul_le_mul_of_nonneg_left hcube2 (by positivity)
        _ = 108 * P0.ν0 ^ 2 / kTip ^ 2 := hval
        _ ≤ 108 * q ^ 2 / 121 := hkey
        _ < q := hq2
        _ ≤ B ^ 3 := hqB
    have hlB : lam c * |airyZero (Nsplit P0 c + 1)| < B :=
      lt_of_pow_lt_pow_left₀ 3 hB.le hcomp
    rw [lt_div_iff₀ (by positivity)]
    have hκτ : kappaComb * τ0 = 2 * B := by rw [hB_def]; ring
    have e : |airyZero (Nsplit P0 c + 1)| * (2 * lam c) = 2 * (lam c * |airyZero (Nsplit P0 c + 1)|) := by ring
    rw [e, hκτ]
    linarith [hlB]
  · intro x hx1 hx2
    have hxr : |x - xiStar| ≤ r := by
      rcases le_total xiStar x with h | h
      · rw [abs_of_nonneg (by linarith)]
        have := hX c hcX
        linarith
      · rw [abs_of_nonpos (by linarith)]
        have := min_le_right ρ r
        linarith
    have hxρ : xiStar - ρ ≤ x := by
      have := min_le_left ρ r
      linarith
    have hτ : |UpperE1.tauHatOf D P0 c x| ≤ τ0 / 4 := by
      calc |UpperE1.tauHatOf D P0 c x| ≤ Cw * (P0.ν0 ^ (2 / 3 : ℝ) + |x - xiStar|) := hT1 c hcT x hxρ hx2
        _ ≤ Cw * (r + r) := mul_le_mul_of_nonneg_left (add_le_add hνr hxr) hCw.le
        _ = τ0 / 4 := hCwr
    have hsig : |kappaComb * UpperE1.sigmaHatOf D P0 c x| =
        kappaComb * |UpperE1.tauHatOf D P0 c x| / lam c := by
      unfold UpperE1.sigmaHatOf
      rw [abs_mul, abs_div, abs_of_pos hκ, abs_of_pos hl]
      ring
    rw [hsig, div_lt_div_iff₀ hl (by positivity)]
    have h1 : kappaComb * |UpperE1.tauHatOf D P0 c x| ≤ kappaComb * (τ0 / 4) :=
      mul_le_mul_of_nonneg_left hτ hκ.le
    have h2 : kappaComb * |UpperE1.tauHatOf D P0 c x| * (2 * lam c) ≤
        kappaComb * (τ0 / 4) * (2 * lam c) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : 0 < kappaComb * τ0 * lam c := by positivity
    linarith [h2, h3]

/-- **`E10` clause (1)**, Virasoro specialization re-derived from `e10_discOf virasoroOuterTipDatum`. -/
theorem e10_disc (hTip : TipWindowBound) (τ0 : ℝ) (hτ0 : 0 < τ0) :
    ∃ r0 νmax : ℝ, 0 < r0 ∧ 0 < νmax ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ νmax → ∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c →
      ∀ rs : ℝ, 0 < rs → rs ≤ r0 →
        |airyZero (Nsplit P0 c + 1)| < kappaComb * τ0 / (2 * lam c) ∧
        ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P0 c →
          |kappaComb * sigmaHat P0 c x| < kappaComb * τ0 / (2 * lam c) := by
  obtain ⟨ρe, hρe, -, heq⟩ := virasoro_tauHatOf_eq_near
  have hTipOf : TipWindowBoundOf virasoroOuterTipDatum := by
    obtain ⟨Cw, ρ, hCw, hρ, hT⟩ := hTip
    refine ⟨Cw, min ρ ρe, hCw, lt_min hρ hρe, fun P0 hP0 => ?_⟩
    obtain ⟨c1, hc1⟩ := hT P0 hP0
    refine ⟨max c1 (max 1 (2 / P0.ν0 + 1)), fun c hc x hx1 hx2 => ?_⟩
    have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
    have hc0 : 0 < c := by linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hc)]
    have hcν : 2 / P0.ν0 ≤ c := by linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hc)]
    obtain ⟨hN1, -⟩ := UpperE1.nsplit_ge P0 hcν
    have hxsp : UpperE1.xsplitOf virasoroOuterTipDatum P0 c = xsplit P0 c :=
      UpperE1.xsplitOf_virasoro P0 c (UpperE1.chiSh_spec_half P0 hc0 (by linarith)).1.le
    rw [hxsp] at hx2
    have hxρe : xiStar - ρe ≤ x := by linarith [min_le_right ρ ρe]
    have hxρ : xiStar - ρ ≤ x := by linarith [min_le_left ρ ρe]
    rw [(heq P0 c x hxρe).1]
    exact hc1 c hc1' x hxρ hx2
  obtain ⟨r0, νmax, hr0, hνmax, hD⟩ := e10_discOf virasoroOuterTipDatum hTipOf τ0 hτ0
  refine ⟨min r0 ρe, νmax, lt_min hr0 hρe, hνmax, fun P0 hP0 => ?_⟩
  obtain ⟨c1, hc1⟩ := hD P0 hP0
  refine ⟨max c1 (max 1 (2 / P0.ν0 + 1)), fun c hc rs hrs hrsr => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hc)]
  have hcν : 2 / P0.ν0 ≤ c := by linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hc)]
  obtain ⟨hN1, -⟩ := UpperE1.nsplit_ge P0 hcν
  have hxsp : UpperE1.xsplitOf virasoroOuterTipDatum P0 c = xsplit P0 c :=
    UpperE1.xsplitOf_virasoro P0 c (UpperE1.chiSh_spec_half P0 hc0 (by linarith)).1.le
  obtain ⟨hA, hW⟩ := hc1 c hc1' rs hrs (hrsr.trans (min_le_left _ _))
  refine ⟨hA, fun x hx1 hx2 => ?_⟩
  have hxρe : xiStar - ρe ≤ x := by linarith [hrsr.trans (min_le_right _ _)]
  rw [← (heq P0 c x hxρe).2]
  exact hW x hx1 (hxsp ▸ hx2)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10Disc.e10_discOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e10_discOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10Disc.e10_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e10_disc

end FormalResearch.ModularBootstrap.FiveTerm.UpperE10Disc
