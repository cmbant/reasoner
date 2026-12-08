module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.ThmAi
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbStable
public import FormalResearch.JacobiEigenvectors.TheoremA.GlobalCountGap
public import FormalResearch.JacobiEigenvectors.TheoremA.GlobalCountLip
public import FormalResearch.JacobiEigenvectors.Charts.ChartCores

/-!
# Paper J, `lem:tha-global-count` in Lean, part 2: the gap bound `EigGapBound` from the order-1 chart data

Source: Paper J `app_thmA.tex`, Lemma `lem:tha-global-count` (Global spectral brackets), consequence "`X_k - X_{k+1} >= c h`" in the form `EigGapBound F K` (`TheoremB/ThbStable.lean`, used by `cor:thb-stable`).

## Map of the paper's proof to existing Lean (for the lemma's four ingredients)

* (a) two-sided slope bounds of `S_0`: the **upper** bound is new (`GlobalCountLip.lean`, `actionS0_lip_on`); the lower bound `|S_0'| >= c` is not needed by the gap argument.
  (`BandSlope`, `SmoothExt` of `CorEigenBase` assume it as a hypothesis; the soft side has `mu0_slope` / `muS0_sub_le`.)
* (b) the bulk Casoratian sign change at order 1: **not available from the chart data** (see below); it enters as the premise `hbulk`, the labelled bulk quantisation `BulkWindowLabels` per block.
  (`BulkWindowLabels` is proved from `BulkPhaseInputs` in `Assembly/Labels.lean`, which is exactly what is to be avoided.)
* (c) the soft-bracket sign change: not needed.  The soft labels `|mu_0 + sum h^{2s} mu_{2s} - (i + 1/2) h| <= Cc h^{M+1}` are proved from the soft charts (`softLabels_of_chart`, `softLabelsLo_of_chart`, order 1).
* (d) the counting step: replaced by a gap argument that needs labels in all three regions and the upper Lipschitz bound only (`pair_gap_abstract`, `GlobalCountGap.lean`); the cover of the spectrum is
  `spectrumCovered_of_dm1`.  No existence of eigenvalues in the brackets is needed.

## Proved here (axiom-pinned)

* `eigGapBound_of_labels`: `EigGapBound F K` from `ChartInputs` at order 1, the standing assumptions on a radius `t0'`, an upper Lipschitz bound of the frozen action on `[Jlo, Jhi]`, and `hbulk`.
* `eigGapBound_of_charts`: the same with `t0'`, the standing assumptions and the Lipschitz bound derived (`HypMorse.frozenStandard`, `actionS0_lip_on`, the band condition from the chart field `cover`).
* `eigGapBound_of_cores`: `EigGapBound F K` from `ChartCores F K Kidx t0 1 (2 Kidx)` (via `ChartInputs.ofCore`); no `Layer4Inputs`, `BulkPhaseInputs`, `SoftPhaseInputs`.

## The one named premise: `hbulk`

`hbulk : forall nu, BulkWindowLabels (frozenFamily F Kidx) K t0 (lo nu) (hi nu)`: every eigenvalue `X_k` of the matrix at `t = h` in the block `[lo nu, hi nu]` satisfies
`|S_0(X_k) - pi h (k + 1/2)| <= C h^2`.  The paper obtains it from the sign change of the Casoratian on a bulk bracket (`eq:tha-cas` at order 1) and the intermediate value theorem.  It does not follow from the
chart data: `BulkWeberCore` / `BulkWeberChart` carry the oscillation of the comparison sequences (`phase_osc`) but no amplitude regularity (Lipschitz dependence in `u` of the Weber coordinate and of `g_0`,
and `g(mu_{n+1}) kappa(a_{n+1}) / (g(mu_n) kappa(a_n)) = 1 + O(h)` from the shift relations), which is what the paper's `lem:smo-bulkphase` (2) uses to get a positive prefactor and the leading sine
of `eq:tha-cas`.  With that field, the sign change of the Casoratian at the two ends of a bracket and the discrete intermediate value argument give `hbulk`.

## Differences from the paper

* The statement is the gap `X_k - X_{k+1} >= c h` for `h <= h0`, not the full bracket statement (one eigenvalue in each bracket).  The bracket statement is not needed for `EigGapBound`.
* The Lipschitz bound is proved on the bulk range `[Jlo, Jhi]` only (inside the open band), not across the band ends.
* `t0` positive is an explicit premise `ht0` of `eigGapBound_of_charts`/`eigGapBound_of_cores`, and `hK`, `hH`, `hD : DM F K (2 Kidx + 1)` are the standing hypotheses of `FrozenStandard`.

## Not formalised

The bulk Casoratian sign change (b); hence `hbulk` stays a premise.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology Finset FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts
  FormalResearch.JacobiEigenvectors.TheoremB

variable {Par : Type*} [TopologicalSpace Par]

/-- A positive continuous function on a compact set is bounded below by a positive constant. -/
lemma exists_pos_lower_on {X : Type*} [TopologicalSpace X] {P : Set X} (hP : IsCompact P) {g : X → ℝ} (hg : ContinuousOn g P)
    (hpos : ∀ p ∈ P, 0 < g p) : ∃ e : ℝ, 0 < e ∧ ∀ p ∈ P, e ≤ g p := by
  rcases P.eq_empty_or_nonempty with hE | hNe
  · exact ⟨1, one_pos, fun p hp => absurd hp (by simp [hE])⟩
  obtain ⟨p0, hp0, hmin⟩ := hP.exists_isMinOn hNe hg
  exact ⟨g p0, hpos p0 hp0, fun p hp => hmin hp⟩

/-- Arithmetic of a window gap: `h - 2 A h^2 <= Cm d`, `4 A h <= 1` and `c <= 1/(2 Cm)` give `c h <= d`. -/
lemma gap_from_const {c h Cm Aq d : ℝ} (hCm : 0 < Cm) (hh : 0 < h) (hc : c ≤ 1 / (2 * Cm)) (hA : 4 * Aq * h ≤ 1)
    (hgap : h - 2 * Aq * h ^ 2 ≤ Cm * d) : c * h ≤ d := by
  have h1 : h / 2 ≤ h - 2 * Aq * h ^ 2 := by nlinarith only [hA, hh, mul_pos hh hh]
  have h2 : h / 2 ≤ Cm * d := h1.trans hgap
  have h3 : c * h ≤ 1 / (2 * Cm) * h := mul_le_mul_of_nonneg_right hc hh.le
  have h4 : 1 / (2 * Cm) * h ≤ d := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith only [h2]
  exact h3.trans h4

/-- **The three cases exhaust the spectrum, in the form used by the gap count**: from `spectrumCovered_of_dm1`, every eigenvalue of `J_h` is in the bulk range `[Jlo, Jhi]`, or above
`Jhi` within `delta_u` of `X_s^+(mu, h)`, or below `Jlo` within `delta_l` of `X_s^-(mu, h)` (frozen bands). -/
lemma cover3 {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}
    (CI : ChartInputs F K Kidx t0 1 (2 * Kidx) U V cPC CPC) {μ : Par} {N : ℕ} {X : Fin (N + 1) → ℝ}
    (hc : ∀ k : Fin (N + 1),
      (∃ ν, CI.lo ν ≤ X k ∧ X k ≤ CI.hi ν) ∨
        ((¬ ∃ ν, CI.lo ν ≤ X k ∧ X k ≤ CI.hi ν) ∧ CI.Jhi < X k ∧
          |X k - (frozenFamily F Kidx).bandHi (atStep F μ N)| ≤ CI.softUpL.δ0) ∨
        ((¬ ∃ ν, CI.lo ν ≤ X k ∧ X k ≤ CI.hi ν) ∧ ¬ CI.Jhi < X k ∧
          |-X k - (negFamily (frozenFamily F Kidx)).bandHi (atStep F μ N)| ≤ CI.softLoL.δ0)) (k : Fin (N + 1)) :
    (CI.Jlo ≤ X k ∧ X k ≤ CI.Jhi) ∨
      (CI.Jhi < X k ∧ |X k - (frozenFamily F Kidx).bandHi (μ, F.step N)| ≤ CI.softUpL.δ0) ∨
      (X k < CI.Jlo ∧ |X k - (frozenFamily F Kidx).bandLo (μ, F.step N)| ≤ CI.softLoL.δ0) := by
  rcases hc k with ⟨ν, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨hnb, h1, h2⟩
  · obtain ⟨hl, -, hh⟩ := CI.blocks_in_J ν
    exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · by_contra hcon
      replace hcon := not_lt.mp hcon
      obtain ⟨ν, hν1, hν2, -⟩ := CI.cover_bulk (X k) hcon (not_lt.mp h1)
      exact hnb ⟨ν, hν1, hν2⟩
    · have e : (negFamily (frozenFamily F Kidx)).bandHi (atStep F μ N) = -(frozenFamily F Kidx).bandLo (μ, F.step N) :=
        negFrozen_bandHi F Kidx (μ, F.step N)
      rw [e] at h2
      have : |-X k - -(frozenFamily F Kidx).bandLo (μ, F.step N)| = |X k - (frozenFamily F Kidx).bandLo (μ, F.step N)| := by
        rw [← abs_neg]; congr 1; ring
      rw [this] at h2
      exact h2

/-- **`EigGapBound` from the charts, the bulk labels and the Lipschitz bound of the action** (the assembly of `lem:tha-global-count`; see the end of the file for the status of the premises):
`CI` the chart data at order `1` (`ChartInputs`, e.g. `ChartInputs.ofCore D`), `t0'` a parameter radius below the chart's `t0` at which the standing assumptions hold (`hstd`), `hlip` an upper Lipschitz
bound of the frozen action on the bulk range, `hbulk` the labelled quantisation of the bulk eigenvalues. -/
theorem eigGapBound_of_labels {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}
    (CI : ChartInputs F K Kidx t0 1 (2 * Kidx) U V cPC CPC) {t0' : ℝ} (ht0' : 0 < t0') (hle : t0' ≤ t0) (hle1 : t0' ≤ 1)
    (hK : IsCompact K) (hH : HypOn F K) (hD : DM F K (2 * Kidx + 1))
    (hstd : ∃ r, StdAssump (frozenFamily F Kidx) (paramSet K t0') Kidx r)
    (hlip : ∃ Lam : ℝ, 0 < Lam ∧ ∀ p ∈ paramSet K t0', ∀ x ∈ Icc CI.Jlo CI.Jhi, ∀ y ∈ Icc CI.Jlo CI.Jhi,
      |actionS0 (frozenFamily F Kidx) p x - actionS0 (frozenFamily F Kidx) p y| ≤ Lam * |x - y|)
    (hbulk : ∀ ν, BulkWindowLabels (frozenFamily F Kidx) K t0 (CI.lo ν) (CI.hi ν)) : EigGapBound F K := by
  classical
  have hP : IsCompact (paramSet K t0') := hK.prod isCompact_Icc
  -- soft labels (proved from the charts: `propThaW2_proved` and Step 0)
  have hlabU : SoftLabels F Kidx K 1 CI.softUpL := softLabels_of_chart (M := 1) (CI.restrict hle) ht0' le_rfl le_rfl hstd
  have hlabL : SoftLabelsLo F Kidx K 1 CI.softLoL := softLabelsLo_of_chart (M := 1) (CI.restrict hle) ht0' le_rfl le_rfl hstd
  obtain ⟨Cu, h0u, hh0u, hU⟩ := hlabU
  obtain ⟨Cl, h0l, hh0l, hL⟩ := hlabL
  obtain ⟨Lam, hLam, hlipp⟩ := hlip
  -- bulk labels, uniformly over the blocks
  choose Cb h0b hh0b hbl using hbulk
  obtain ⟨Bb, hBb⟩ := exists_unif_le Cb
  obtain ⟨hbm, hbm_pos, hbm_le⟩ := exists_unif_pos h0b hh0b
  -- the cover of the spectrum
  obtain ⟨h0c, hh0c, hcov⟩ := spectrumCovered_of_dm1 CI hK hH (dm_mono F K (by omega) hK hD)
  -- uniform margins of the cover
  have hR : CoreReg (frozenFamily F Kidx) (paramSet K 1) 2 :=
    coreReg_of_EK (hK.prod isCompact_Icc) (HypMorse.EK_frozen_of_reg 1 (HypMorse.frozenReg_of_dm hD))
  have hmono : paramSet K t0' ⊆ paramSet K 1 := paramSet_mono K hle1
  have hconHi : ContinuousOn (frozenFamily F Kidx).bandHi (paramSet K t0') :=
    (continuousOn_iff_continuous_domRestrict.mpr hR.contBandHi).mono hmono
  have hconLo : ContinuousOn (frozenFamily F Kidx).bandLo (paramSet K t0') := by
    have hNeg : ContinuousOn (fun p => -((negFamily (frozenFamily F Kidx)).bandHi p)) (paramSet K 1) :=
      (continuousOn_iff_continuous_domRestrict.mpr (hR.neg).contBandHi).neg
    have heq : (fun p : Par × ℝ => -((negFamily (frozenFamily F Kidx)).bandHi p)) = (frozenFamily F Kidx).bandLo := by
      funext p
      rw [negFamily_bandHi, neg_neg]
    rw [heq] at hNeg
    exact hNeg.mono hmono
  obtain ⟨eA, heA, hgA⟩ := exists_pos_lower_on hP (g := fun p => CI.Jhi + CI.softUpL.δ0 - (frozenFamily F Kidx).bandHi p)
    (continuousOn_const.add continuousOn_const |>.sub hconHi) (fun p hp => by
      have := (CI.cover p (paramSet_mono K hle hp)).2.2.2.1
      show 0 < CI.Jhi + CI.softUpL.δ0 - (frozenFamily F Kidx).bandHi p
      linarith)
  obtain ⟨eC, heC, hgC⟩ := exists_pos_lower_on hP (g := fun p => (frozenFamily F Kidx).bandLo p + CI.softLoL.δ0 - CI.Jlo)
    ((hconLo.add continuousOn_const).sub continuousOn_const) (fun p hp => by
      have := (CI.cover p (paramSet_mono K hle hp)).2.2.2.2
      show 0 < (frozenFamily F Kidx).bandLo p + CI.softLoL.δ0 - CI.Jlo
      linarith)
  set e := min eA eC with he
  have hepos : 0 < e := lt_min heA heC
  -- constants of the soft charts
  obtain ⟨hcm0u, -⟩ := CI.softUpL.consts_pos5
  obtain ⟨hcm0l, -⟩ := CI.softLoL.consts_pos5
  obtain ⟨hCmuu, -⟩ := CI.softUpL.consts_pos2
  obtain ⟨hCmul, -⟩ := CI.softLoL.consts_pos2
  set Cm0u := CI.softUpL.Cmu0 with hCm0u
  set Cm0l := CI.softLoL.Cmu0 with hCm0l
  have hCm0u_pos : 0 < Cm0u := lt_of_lt_of_le hcm0u (CI.softUpL.consts_pos5.2)
  have hCm0l_pos : 0 < Cm0l := lt_of_lt_of_le hcm0l (CI.softLoL.consts_pos5.2)
  set Au : ℝ := |Cu| + ((2 * Kidx / 2 : ℕ) : ℝ) * CI.softUpL.Cmu with hAu
  set Al : ℝ := |Cl| + ((2 * Kidx / 2 : ℕ) : ℝ) * CI.softLoL.Cmu with hAl
  have hAu0 : 0 ≤ Au := by positivity
  have hAl0 : 0 ≤ Al := by positivity
  set c : ℝ := min (min (1 / (2 * Cm0u)) (1 / (2 * Cm0l))) (Real.pi / (2 * Lam)) with hc
  have hcpos : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hc1 : c ≤ 1 / (2 * Cm0u) := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ 1 / (2 * Cm0l) := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ Real.pi / (2 * Lam) := min_le_right _ _
  set h0 : ℝ := min (min (min h0c h0u) (min h0l hbm)) (min (min (min t0' 1) (min (1 / (4 * (Au + 1))) (1 / (4 * (Al + 1)))))
    (min (Real.pi / (4 * (|Bb| + 1))) (e / c))) with hh0def
  have hh0pos : 0 < h0 := by
    refine lt_min (lt_min (lt_min hh0c hh0u) (lt_min hh0l hbm_pos)) (lt_min (lt_min (lt_min ht0' one_pos)
      (lt_min (by positivity) (by positivity))) (lt_min (by positivity) (by positivity)))
  refine ⟨c, h0, hcpos, hh0pos, ?_⟩
  intro μ hμ N hN X Um hE i j hij
  simp only [hh0def, le_min_iff] at hN
  obtain ⟨⟨⟨hNc, hNu⟩, hNl, hNb⟩, ⟨⟨hNt, hN1⟩, hNa1, hNa2⟩, hNa3, hNe⟩ := hN
  have hhpos : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  set h := F.step N with hh
  have hp' : (μ, h) ∈ paramSet K t0' := ⟨hμ, ⟨by linarith, hNt⟩⟩
  have hp : (μ, h) ∈ paramSet K t0 := paramSet_mono K hle hp'
  have hEf : IsEigenSystem ((frozenFamily F Kidx).jacobiMat (μ, h) N) X Um := by
    rw [hh, frozenFamily_jacobiMat_at_step]; exact hE
  have hij' : i < j := by rw [Fin.lt_def]; omega
  have hxy : X j < X i := hE.anti hij'
  -- thresholds
  have hAu4 : 4 * Au * h ≤ 1 := by
    have : h ≤ 1 / (4 * (Au + 1)) := hNa1
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith only [this, hAu0, hhpos]
  have hAl4 : 4 * Al * h ≤ 1 := by
    have : h ≤ 1 / (4 * (Al + 1)) := hNa2
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith only [this, hAl0, hhpos]
  have hBb4 : 4 * |Bb| * h ≤ Real.pi := by
    have : h ≤ Real.pi / (4 * (|Bb| + 1)) := hNa3
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith only [this, abs_nonneg Bb, hhpos, Real.pi_pos]
  have hce : c * h ≤ e := by
    have : h ≤ e / c := hNe
    rwa [le_div_iff₀ hcpos, mul_comm] at this
  -- the margins at `(mu, h)`
  have hmu : (frozenFamily F Kidx).bandHi (μ, h) - CI.softUpL.δ0 ≤ CI.Jhi - e := by
    have h1 : eA ≤ CI.Jhi + CI.softUpL.δ0 - (frozenFamily F Kidx).bandHi (μ, h) := hgA (μ, h) hp'
    have h2 := min_le_left eA eC
    linarith
  have hml : CI.Jlo + e ≤ (frozenFamily F Kidx).bandLo (μ, h) + CI.softLoL.δ0 := by
    have h1 : eC ≤ (frozenFamily F Kidx).bandLo (μ, h) + CI.softLoL.δ0 - CI.Jlo := hgC (μ, h) hp'
    have h2 := min_le_right eA eC
    linarith
  have hJ : CI.Jlo ≤ CI.Jhi := (CI.cover (μ, h) hp).2.1
  have hcov' := cover3 CI (μ := μ) (N := N) (X := X) (hcov μ hμ N hNc (hNt.trans hle) X Um hE)
  -- upper soft window
  have hup : |X i - (frozenFamily F Kidx).bandHi (μ, h)| ≤ CI.softUpL.δ0 → |X j - (frozenFamily F Kidx).bandHi (μ, h)| ≤ CI.softUpL.δ0 →
      c * h ≤ X i - X j := by
    intro hx hy
    have hli := hU μ hμ N hNu X Um hE i hx
    have hlj := hU μ hμ N hNu X Um hE j hy
    rw [hij] at hlj
    have hcc : Cu * h ^ 2 ≤ |Cu| * h ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hg := soft_pair_gap CI.softUpL hp hhpos hN1 hx hy hxy (Cc := |Cu|) (k := (i : ℕ)) (hli.trans hcc) (hlj.trans hcc)
    exact gap_from_const hCm0u_pos hhpos hc1 hAu4 hg
  -- lower soft window, through the gauge family
  have hbn : (negFamily (frozenFamily F Kidx)).bandHi (μ, h) = -(frozenFamily F Kidx).bandLo (μ, h) :=
    negFrozen_bandHi F Kidx (μ, h)
  have hlo : |X i - (frozenFamily F Kidx).bandLo (μ, h)| ≤ CI.softLoL.δ0 → |X j - (frozenFamily F Kidx).bandLo (μ, h)| ≤ CI.softLoL.δ0 →
      c * h ≤ X i - X j := by
    intro hx hy
    have hEn : IsEigenSystem ((negFamily (frozenFamily F Kidx)).jacobiMat (μ, F.step N) N) (negX X) (negU Um) :=
      IsEigenSystem.neg_frozen (Kidx := Kidx) hE
    have hrv : ∀ a : Fin (N + 1), |X a - (frozenFamily F Kidx).bandLo (μ, h)| ≤ CI.softLoL.δ0 →
        |negX X (Fin.rev a) - (negFamily (frozenFamily F Kidx)).bandHi (μ, h)| ≤ CI.softLoL.δ0 := by
      intro a ha
      rw [negX_rev, hbn]
      have : |-X a - -(frozenFamily F Kidx).bandLo (μ, h)| = |X a - (frozenFamily F Kidx).bandLo (μ, h)| := by
        rw [← abs_neg]; congr 1; ring
      rw [this]; exact ha
    have hl1 := hL μ hμ N hNl (negX X) (negU Um) hEn (Fin.rev j) (hrv j hy)
    have hl2 := hL μ hμ N hNl (negX X) (negU Um) hEn (Fin.rev i) (hrv i hx)
    have hrev : ((Fin.rev i : Fin (N + 1)) : ℕ) = ((Fin.rev j : Fin (N + 1)) : ℕ) + 1 := by
      simp only [Fin.val_rev]; omega
    rw [hrev] at hl2
    have hcc : Cl * h ^ 2 ≤ |Cl| * h ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hg := soft_pair_gap CI.softLoL hp hhpos hN1 (hrv j hy) (hrv i hx) (Cc := |Cl|) (k := ((Fin.rev j : Fin (N + 1)) : ℕ))
      (by rw [negX_rev, negX_rev]; linarith) (hl1.trans hcc) (hl2.trans hcc)
    rw [negX_rev, negX_rev] at hg
    have e : CI.softLoL.Cmu0 * (-X j - -X i) = CI.softLoL.Cmu0 * (X i - X j) := by ring
    rw [e] at hg
    exact gap_from_const hCm0l_pos hhpos hc2 hAl4 hg
  -- the bulk range
  have hbk : CI.Jlo ≤ X j → X i ≤ CI.Jhi → c * h ≤ X i - X j := by
    intro hyl hxu
    have hxl : CI.Jlo ≤ X i := hyl.trans hxy.le
    have hyu : X j ≤ CI.Jhi := hxy.le.trans hxu
    obtain ⟨νi, hli, hui, -⟩ := CI.cover_bulk (X i) hxl hxu
    obtain ⟨νj, hlj, huj, -⟩ := CI.cover_bulk (X j) hyl hyu
    have hht : h ∈ Icc (-t0) t0 := ⟨by linarith, hNt.trans hle⟩
    have hl1 := hbl νi μ hμ h hht N (hNb.trans (hbm_le νi)) rfl X Um hEf i ⟨hli, hui⟩
    have hl2 := hbl νj μ hμ h hht N (hNb.trans (hbm_le νj)) rfl X Um hEf j ⟨hlj, huj⟩
    rw [hij] at hl2
    have hb1 : Cb νi * h ^ 2 ≤ |Bb| * h ^ 2 :=
      mul_le_mul_of_nonneg_right ((hBb νi).trans (le_abs_self _)) (by positivity)
    have hb2 : Cb νj * h ^ 2 ≤ |Bb| * h ^ 2 :=
      mul_le_mul_of_nonneg_right ((hBb νj).trans (le_abs_self _)) (by positivity)
    have hLip := hlipp (μ, h) hp' (X j) ⟨hyl, hyu⟩ (X i) ⟨hxl, hxu⟩
    rw [abs_of_neg (sub_neg.mpr hxy)] at hLip
    have hlip' : actionS0 (frozenFamily F Kidx) (μ, h) (X j) - actionS0 (frozenFamily F Kidx) (μ, h) (X i) ≤ Lam * (X i - X j) := by
      refine (le_abs_self _).trans (hLip.trans (le_of_eq ?_))
      ring
    have hg := bulk_pair_gap (S := fun x => actionS0 (frozenFamily F Kidx) (μ, h) x) (k := (i : ℕ)) (x1 := X i) (x2 := X j)
      (Lam := Lam) (h := h) (Cl := |Bb|) hlip' (hl1.trans hb1) (hl2.trans hb2)
    have h1 : Real.pi * h / 2 ≤ Real.pi * h - 2 * |Bb| * h ^ 2 := by nlinarith only [hBb4, hhpos, mul_pos hhpos hhpos]
    have h2 : Real.pi * h / 2 ≤ Lam * (X i - X j) := h1.trans hg
    have h3 : c * h ≤ Real.pi / (2 * Lam) * h := mul_le_mul_of_nonneg_right hc3 hhpos.le
    have h4 : Real.pi / (2 * Lam) * h ≤ X i - X j := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [h2]
    exact h3.trans h4
  exact pair_gap_abstract hxy hJ hmu hml (hcov' i) (hcov' j) hup hlo hbk hce

/-- **`EigGapBound` from the order-1 charts and the bulk labels** (`lem:tha-global-count`): the parameter radius `t0'`, the standing assumptions on it (`HypMorse.frozenStandard`,
`stdAssump_restrict`) and the upper Lipschitz bound of the action (`actionS0_lip_on`, with the band condition from `CI.cover`) are all derived.  The only premise beyond the paper's
hypotheses is `hbulk`, the labelled quantisation of the bulk eigenvalues, one block `[lo nu, hi nu]` at a time (see the docstring at the end of the file). -/
theorem eigGapBound_of_charts {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}
    (CI : ChartInputs F K Kidx t0 1 (2 * Kidx) U V cPC CPC) (ht0 : 0 < t0)
    (hK : IsCompact K) (hH : HypOn F K) (hD : DM F K (2 * Kidx + 1))
    (hbulk : ∀ ν, BulkWindowLabels (frozenFamily F Kidx) K t0 (CI.lo ν) (CI.hi ν)) : EigGapBound F K := by
  obtain ⟨t1, ht1, r, hs1⟩ := HypMorse.frozenStandard F K Kidx hK hH hD
  set t0' : ℝ := min t0 (min t1 1) with ht0'def
  have ht0' : 0 < t0' := lt_min ht0 (lt_min ht1 one_pos)
  have hle : t0' ≤ t0 := min_le_left _ _
  have hle1 : t0' ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hle2 : t0' ≤ t1 := (min_le_right _ _).trans (min_le_left _ _)
  have hs' : StdAssump (frozenFamily F Kidx) (paramSet K t0') Kidx r :=
    stdAssump_restrict hs1 (paramSet_mono K hle2) (hK.prod isCompact_Icc)
  have hband : ∀ p ∈ paramSet K t0', (frozenFamily F Kidx).bandLo p < CI.Jlo ∧ CI.Jhi < (frozenFamily F Kidx).bandHi p :=
    fun p hp => let h := CI.cover p (paramSet_mono K hle hp); ⟨h.1, h.2.2.1⟩
  exact eigGapBound_of_labels CI ht0' hle hle1 hK hH hD ⟨r, hs'⟩ (actionS0_lip_on hs' hband) hbulk

/-- **`lem:tha-global-count`, from the chart cores at order `1`**: `EigGapBound F K` for the charts `ChartInputs.ofCore D`.  No `Layer4Inputs`, `BulkPhaseInputs` or `SoftPhaseInputs`;
the premise `hbulk` (the labelled bulk quantisation, `BulkWindowLabels`, per block) is the one piece the chart data does not give (see the docstring at the end of the file). -/
theorem eigGapBound_of_cores {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ}
    (D : ChartCores F K Kidx t0 1 (2 * Kidx)) (ht0 : 0 < t0)
    (hK : IsCompact K) (hH : HypOn F K) (hD : DM F K (2 * Kidx + 1))
    (hbulk : ∀ ν, BulkWindowLabels (frozenFamily F Kidx) K t0 ((ChartInputs.ofCore D).lo ν) ((ChartInputs.ofCore D).hi ν)) :
    EigGapBound F K :=
  eigGapBound_of_charts (ChartInputs.ofCore D) ht0 hK hH hD hbulk

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.eigGapBound_of_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.eigGapBound_of_labels

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.eigGapBound_of_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.eigGapBound_of_charts

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.eigGapBound_of_cores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.eigGapBound_of_cores

end FormalResearch.JacobiEigenvectors.TheoremA

end


