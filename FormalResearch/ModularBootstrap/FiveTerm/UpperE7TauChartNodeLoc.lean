module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartK4Reg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1XSize

/-!
# FIVE-U package E7, part 103 (K4): the uniform node location `NodeLocAll`

This discharges the one input of `UpperE7TauChartK4Reg`: `NodeLocAll`, hence
`tauChartKernel_reg : TauChartKernel`.

Route.  Fix a window `w > 0` and choose `ν > 0` (uniform in `P`) with `ν ≤ k_tip/12` and
`(5/2)(3ν/k_tip)^{2/3} ≤ w/2`.  For `P` with `ν_0 ≤ ν` and `c` large (threshold `c_1` depending on `P`):

* every `a` with `1 ≤ a ≤ 3νc` has `ξ_* < χ^sh_a` and `χ^sh_a - ξ_* ≤ w/2` (`chiSh_sizes`, uniform in `P`);
* the tapered sites `χ̃_a`, `1 ≤ a ≤ 2N_split`, satisfy `|χ̃_a - χ^sh_a| ≤ 2 C λ` (`taper_zeroth`, with `C` depending
  on `P`), so `|χ̃_a - ξ_*| ≤ 2Cλ + w/2`;
* `λ(c) ≤ w/(4(C+1))` for `c ≥ c_1` (`lam_le_of_large`), which makes all these bounds at most `w`;
* `χ'_1(d)` is within `λ` of `χ̃_1` (`chi1_close`), and `x_split = χ̃_{N_split}`, `Y_c = χ^sh_{2N+1/2}` (`chiSh` bound).

Class: proved (no numerical input).
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Comb

/-- `ε = λ a^{2/3}` is at most `(3ν/k_tip)^{2/3}` when `a ≤ 3νc` (`c > 0`, `a ≥ 0`). -/
theorem nl_epsA_le {c a ν : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (h : a ≤ 3 * ν * c) :
    UpperE1.epsA c a ≤ (3 * ν / kTip) ^ (2 / 3 : ℝ) := by
  have hk := kTip_pos
  have hkc : 0 < kTip * c := mul_pos hk hc
  have key : UpperE1.epsA c a = (a / (kTip * c)) ^ (2 / 3 : ℝ) := by
    unfold UpperE1.epsA lam lambdaComb
    rw [Real.div_rpow ha hkc.le, Real.rpow_neg hkc.le]
    ring
  have hle : a / (kTip * c) ≤ 3 * ν / kTip := by
    rw [div_le_div_iff₀ hkc hk]
    nlinarith [mul_le_mul_of_nonneg_right h hk.le]
  rw [key]
  exact Real.rpow_le_rpow (div_nonneg ha hkc.le) hle (by norm_num)

/-- Choice of the uniform window: for `w > 0` some `0 < ν ≤ k_tip/12` with `(5/2)(3ν/k_tip)^{2/3} ≤ w/2`. -/
theorem nl_exists_nu {w : ℝ} (hw : 0 < w) :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ kTip / 12 ∧ 5 / 2 * (3 * ν / kTip) ^ (2 / 3 : ℝ) ≤ w / 2 := by
  have hk := kTip_pos
  have hcont : Continuous (fun ν : ℝ => 5 / 2 * (3 * ν / kTip) ^ (2 / 3 : ℝ)) := by
    apply Continuous.mul continuous_const
    apply Continuous.rpow_const
    · fun_prop
    · intro x
      right
      norm_num
  have h0 : 5 / 2 * (3 * (0 : ℝ) / kTip) ^ (2 / 3 : ℝ) = 0 := by
    rw [mul_zero, zero_div, Real.zero_rpow (by norm_num), mul_zero]
  have ht : Tendsto (fun ν : ℝ => 5 / 2 * (3 * ν / kTip) ^ (2 / 3 : ℝ)) (𝓝 0) (𝓝 0) := by
    have := hcont.tendsto 0
    rwa [h0] at this
  have hpos : (0 : ℝ) < w / 2 := by linarith
  have h1 : ∀ᶠ ν in 𝓝[>] (0 : ℝ), 5 / 2 * (3 * ν / kTip) ^ (2 / 3 : ℝ) < w / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (ht.eventually (gt_mem_nhds hpos))
  have h2 : ∀ᶠ ν in 𝓝[>] (0 : ℝ), ν ∈ Set.Ioo (0 : ℝ) (kTip / 12) :=
    Ioo_mem_nhdsGT (div_pos hk (by norm_num))
  obtain ⟨ν, hνg, hνI⟩ := (h1.and h2).exists
  exact ⟨ν, hνI.1, hνI.2.le, hνg.le⟩

/-- The shifted quantiles on `1 ≤ a ≤ 3νc` lie in `(ξ_*, ξ_* + w/2]`, for `c` large (threshold depends on `P`
only through the `chiSh_sizes` constant), uniformly in `P` once `ν` is fixed. -/
theorem nl_chiSh_unif (P : CutoffParams) {ν w : ℝ} (hνk : ν ≤ kTip / 12)
    (hνg : 5 / 2 * (3 * ν / kTip) ^ (2 / 3 : ℝ) ≤ w / 2) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a → a ≤ 3 * ν * c →
      xiStar < chiSh P c a ∧ chiSh P c a - xiStar ≤ w / 2 := by
  obtain ⟨K, -, c1s, -, hsz⟩ := UpperE1.chiSh_sizes P
  refine ⟨max c1s 1, le_max_right _ _, fun c hc a ha1 ha => ?_⟩
  have hc1 : c1s ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by
    have := le_max_right c1s 1
    linarith
  have hk := kTip_pos
  have hA : a ≤ kTip / 4 * c := by
    have h3 : 3 * ν ≤ kTip / 4 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hc0.le]
  have hs := hsz c hc1 a ha1 hA
  have he := nl_epsA_le hc0 (by linarith) ha
  have h5 : 5 / 2 * UpperE1.epsA c a ≤ 5 / 2 * (3 * ν / kTip) ^ (2 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left he (by norm_num)
  exact ⟨hs.1, by linarith [hs.2.2.1]⟩

/-- **Uniform node location** for every window `w > 0` (the statement of `NodeLoc w`). -/
theorem nl_nodeLoc (w : ℝ) (hw : 0 < w) : NodeLoc w := by
  obtain ⟨ν, hν0, hνk, hνg⟩ := nl_exists_nu hw
  have hk := kTip_pos
  refine ⟨ν, hν0, fun P hP => ?_⟩
  have hPk : P.ν0 ≤ kTip / 10 := hP.trans (hνk.trans (by linarith))
  obtain ⟨c1u, hc1u, hU⟩ := nl_chiSh_unif P.toCutoffParams hνk hνg
  obtain ⟨C, hC, c1t, hc1t, hT⟩ := UpperE1.taper_zeroth P.toCutoffParams hPk
  obtain ⟨c1l, hc1l, hL⟩ :=
    UpperE1.lam_le_of_large (ε := w / (4 * (C + 1))) (div_pos hw (by linarith))
  obtain ⟨c1x, hc1x, hX⟩ := UpperE1.chi1_close P.toCutoffParams
  refine ⟨max (max c1u c1t) (max (max c1l c1x) (max 1 (max (1 / P.ν0) (1 / (2 * ν))))), ?_,
    fun c hc d hd _ => ?_⟩
  · exact le_trans (le_max_left 1 _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · simp only [max_le_iff] at hc
    obtain ⟨⟨hcu, hct⟩, ⟨hcl, hcx⟩, hc1, hA, hB⟩ := hc
    have hc0 : 0 < c := by linarith
    have hNpos : 1 ≤ Nsplit P.toCutoffParams c := by
      unfold Nsplit
      refine Nat.le_floor ?_
      have h1 : 1 ≤ c * P.ν0 := (div_le_iff₀ P.ν0_pos).mp hA
      rw [Nat.cast_one]
      linarith
    have hνc : 0 ≤ ν * c := mul_nonneg hν0.le hc0.le
    have hNle : ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ≤ ν * c := by
      have h1 : ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ≤ P.ν0 * c :=
        Nat.floor_le (mul_nonneg P.ν0_pos.le hc0.le)
      have h2 : P.ν0 * c ≤ ν * c := mul_le_mul_of_nonneg_right hP hc0.le
      linarith
    have hwin : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) → a ≤ 3 * ν * c := by
      intro a _ ha
      linarith
    have hhalf : (1 : ℝ) / 2 ≤ ν * c := by
      have hmid : 1 ≤ c * (2 * ν) := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * ν)).mp hB
      linarith
    have hlam0 : 0 ≤ lam c := Real.rpow_nonneg (mul_nonneg kTip_pos.le hc0.le) _
    have hlamc : lam c ≤ w / (4 * (C + 1)) := hL c hcl
    have h4 : 4 * (C + 1) * lam c ≤ w := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (C + 1))).mp hlamc
      linarith
    have hCl : 0 ≤ C * lam c := mul_nonneg hC.le hlam0
    have hw4 : 4 * (C * lam c) ≤ w := by linarith
    have hbr' : ∀ a : ℝ, 1 ≤ a →
        a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) ≤ 2 := by
      intro a ha
      have h1 : a ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
      have h2 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
      have h3 : a ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
      have h5 : 0 ≤ a ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg (by linarith) _
      have h6 := mul_le_mul h2 h3 h5 zero_le_one
      linarith
    -- the tapered and first sites: `|χ̃_a - ξ_*| ≤ 2Cλ + w/2`
    have site : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) →
        |chiTilde P.toCutoffParams c a - xiStar| ≤ 2 * (C * lam c) + w / 2 := by
      intro a ha1 ha2
      obtain ⟨hxs, hsh⟩ := hU c hcu a ha1 (hwin a ha1 ha2)
      have hm := mul_le_mul_of_nonneg_left (hbr' a ha1) hCl
      have hab := abs_le.mp ((hT c hct a ha1 ha2).trans hm)
      rw [abs_le]
      constructor <;> linarith [hab.1, hab.2]
    refine ⟨hNpos, fun j hj => ?_, ?_, ?_, ?_⟩
    · rw [Finset.mem_range] at hj
      have hjN : j + 2 ≤ 2 * Nsplit P.toCutoffParams c := by omega
      have hc2 : ((j + 2 : ℕ) : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by
        exact_mod_cast hjN
      have h1 : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
      have := site _ h1 hc2
      linarith
    · have hN1 : (1 : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by
        have : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := Nat.one_le_cast.mpr hNpos
        linarith
      have hch := hX c hcx d hd hNpos
      have hs := site 1 le_rfl hN1
      have hab := abs_le.mp hch
      have hab2 := abs_le.mp hs
      have hCl' : 0 ≤ lam c := hlam0
      rw [abs_le]
      constructor <;> linarith [hab.1, hab.2, hab2.1, hab2.2]
    · unfold xsplit
      have hN1 : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := Nat.one_le_cast.mpr hNpos
      have := site _ hN1 (by linarith)
      linarith
    · unfold pieceYc
      have hA2 : (1 : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) + 1 / 2 := by
        have : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := Nat.one_le_cast.mpr hNpos
        linarith
      obtain ⟨hxs, hsh⟩ := hU c hcu _ hA2 (by linarith)
      rw [abs_le]
      constructor <;> linarith

/-- **The uniform node location input**, `NodeLocAll`. -/
theorem nodeLocAll : NodeLocAll := fun w hw => nl_nodeLoc w hw

/-- **`TauChartKernel`, unconditionally**: the regular-chart kernel input, from the uniform node location. -/
theorem tauChartKernel_reg : TauChartKernel := tauChartKernel_of_nodeLoc nodeLocAll

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartKernel_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartKernel_reg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.nodeLocAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nodeLocAll

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The shifted quantiles on `1 ≤ a ≤ 3νc` lie in `(ξ_*, ξ_* + w/2]`, for `c` large (threshold depends on `P`
only through the `chiSh_sizes` constant), uniformly in `P` once `ν` is fixed. -/
theorem nl_chiSh_unifOf (D : OuterTipDatum) (P : CutoffParams) {ν w : ℝ} (hνk : ν ≤ kTip / 12)
    (hνg : 5 / 2 * (3 * ν / kTip) ^ (2 / 3 : ℝ) ≤ w / 2) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a → a ≤ 3 * ν * c →
      xiStar < chiShOf D.toOuterStripDatum P c a ∧ chiShOf D.toOuterStripDatum P c a - xiStar ≤ w / 2 := by
  obtain ⟨K, -, c1s, -, hsz⟩ := UpperE1.chiShOf_sizes D.toOuterStripDatum P
  refine ⟨max c1s 1, le_max_right _ _, fun c hc a ha1 ha => ?_⟩
  have hc1 : c1s ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by
    have := le_max_right c1s 1
    linarith
  have hk := kTip_pos
  have hA : a ≤ kTip / 4 * c := by
    have h3 : 3 * ν ≤ kTip / 4 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hc0.le]
  have hs := hsz c hc1 a ha1 hA
  have he := nl_epsA_le hc0 (by linarith) ha
  have h5 : 5 / 2 * UpperE1.epsA c a ≤ 5 / 2 * (3 * ν / kTip) ^ (2 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left he (by norm_num)
  exact ⟨hs.1, by linarith [hs.2.2.1]⟩


/-- **Uniform node location** for every window `w > 0` (the statement of `NodeLoc w`). -/
theorem nl_nodeLocOf (D : OuterTipDatum) (w : ℝ) (hw : 0 < w) : NodeLocOf D w := by
  obtain ⟨ν, hν0, hνk, hνg⟩ := nl_exists_nu hw
  have hk := kTip_pos
  refine ⟨ν, hν0, fun P hP => ?_⟩
  have hPk : P.ν0 ≤ kTip / 10 := hP.trans (hνk.trans (by linarith))
  obtain ⟨c1u, hc1u, hU⟩ := nl_chiSh_unifOf D P.toCutoffParams hνk hνg
  obtain ⟨C, hC, c1t, hc1t, hT⟩ := UpperE1.taperOf_zeroth D P.toCutoffParams hPk
  obtain ⟨c1l, hc1l, hL⟩ :=
    UpperE1.lam_le_of_large (ε := w / (4 * (C + 1))) (div_pos hw (by linarith))
  obtain ⟨c1x, hc1x, hX⟩ := UpperE1.chi1Of_close D P.toCutoffParams
  refine ⟨max (max c1u c1t) (max (max c1l c1x) (max 1 (max (1 / P.ν0) (1 / (2 * ν))))), ?_,
    fun c hc d hd _ => ?_⟩
  · exact le_trans (le_max_left 1 _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · simp only [max_le_iff] at hc
    obtain ⟨⟨hcu, hct⟩, ⟨hcl, hcx⟩, hc1, hA, hB⟩ := hc
    have hc0 : 0 < c := by linarith
    have hNpos : 1 ≤ Nsplit P.toCutoffParams c := by
      unfold Nsplit
      refine Nat.le_floor ?_
      have h1 : 1 ≤ c * P.ν0 := (div_le_iff₀ P.ν0_pos).mp hA
      rw [Nat.cast_one]
      linarith
    have hνc : 0 ≤ ν * c := mul_nonneg hν0.le hc0.le
    have hNle : ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ≤ ν * c := by
      have h1 : ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ≤ P.ν0 * c :=
        Nat.floor_le (mul_nonneg P.ν0_pos.le hc0.le)
      have h2 : P.ν0 * c ≤ ν * c := mul_le_mul_of_nonneg_right hP hc0.le
      linarith
    have hwin : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) → a ≤ 3 * ν * c := by
      intro a _ ha
      linarith
    have hhalf : (1 : ℝ) / 2 ≤ ν * c := by
      have hmid : 1 ≤ c * (2 * ν) := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * ν)).mp hB
      linarith
    have hlam0 : 0 ≤ lam c := Real.rpow_nonneg (mul_nonneg kTip_pos.le hc0.le) _
    have hlamc : lam c ≤ w / (4 * (C + 1)) := hL c hcl
    have h4 : 4 * (C + 1) * lam c ≤ w := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (C + 1))).mp hlamc
      linarith
    have hCl : 0 ≤ C * lam c := mul_nonneg hC.le hlam0
    have hw4 : 4 * (C * lam c) ≤ w := by linarith
    have hbr' : ∀ a : ℝ, 1 ≤ a →
        a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) ≤ 2 := by
      intro a ha
      have h1 : a ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
      have h2 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
      have h3 : a ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
      have h5 : 0 ≤ a ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg (by linarith) _
      have h6 := mul_le_mul h2 h3 h5 zero_le_one
      linarith
    -- the tapered and first sites: `|χ̃_a - ξ_*| ≤ 2Cλ + w/2`
    have site : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) →
        |chiTildeOf D P.toCutoffParams c a - xiStar| ≤ 2 * (C * lam c) + w / 2 := by
      intro a ha1 ha2
      obtain ⟨hxs, hsh⟩ := hU c hcu a ha1 (hwin a ha1 ha2)
      have hm := mul_le_mul_of_nonneg_left (hbr' a ha1) hCl
      have hab := abs_le.mp ((hT c hct a ha1 ha2).trans hm)
      rw [abs_le]
      constructor <;> linarith [hab.1, hab.2]
    refine ⟨hNpos, fun j hj => ?_, ?_, ?_, ?_⟩
    · rw [Finset.mem_range] at hj
      have hjN : j + 2 ≤ 2 * Nsplit P.toCutoffParams c := by omega
      have hc2 : ((j + 2 : ℕ) : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by
        exact_mod_cast hjN
      have h1 : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
      have := site _ h1 hc2
      linarith
    · have hN1 : (1 : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by
        have : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := Nat.one_le_cast.mpr hNpos
        linarith
      have hch := hX c hcx d hd hNpos
      have hs := site 1 le_rfl hN1
      have hab := abs_le.mp hch
      have hab2 := abs_le.mp hs
      have hCl' : 0 ≤ lam c := hlam0
      rw [abs_le]
      constructor <;> linarith [hab.1, hab.2, hab2.1, hab2.2]
    · unfold xsplitOf
      have hN1 : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := Nat.one_le_cast.mpr hNpos
      have := site _ hN1 (by linarith)
      linarith
    · unfold pieceYcOf
      have hA2 : (1 : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) + 1 / 2 := by
        have : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := Nat.one_le_cast.mpr hNpos
        linarith
      obtain ⟨hxs, hsh⟩ := hU c hcu _ hA2 (by linarith)
      rw [abs_le]
      constructor <;> linarith


/-- **The uniform node location input**, `NodeLocAll`. -/
theorem nodeLocAllOf (D : OuterTipDatum) : NodeLocAllOf D := fun w hw => nl_nodeLocOf D w hw


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.nl_chiSh_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nl_chiSh_unifOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.nl_nodeLocOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nl_nodeLocOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.nodeLocAllOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nodeLocAllOf

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`TauChartKernel`, unconditionally**: the regular-chart kernel input, from the uniform node location. -/
theorem tauChartKernel_regOf (D : UpperDatum) : TauChartKernelOf D := tauChartKernel_of_nodeLocOf D (nodeLocAllOf D.toOuterTipDatum)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartKernel_regOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartKernel_regOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
