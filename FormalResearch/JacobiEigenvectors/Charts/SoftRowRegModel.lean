module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SoftRowRegPoint

/-!
# Paper J, charts (soft row regularity): the model rows of the PC chain, generic in `μ₂`

Source: `thmB.tex` *Local residual* (divide the smooth defect coefficients by `h^{m+1}`; one further row derivative),
`engine.tex` `thm:eng-defect`; `charts.tex` `thm:cha-PC`.

`soft_row_model` collects, uniformly in `μ ∈ K`, `|α| ≤ δ₂`, for `h = step N` small, for the model chain of the soft PC patch
`(P₀ + h² P₂, Q₀ + h² Q₂, g₀ = pcG0, 0, Π_±(ζ, μ₀ + h² μ₂))` with an *arbitrary* bounded `μ₂`:

* `|g₀| ≤ B_g` and `|Π_±| ≤ B_Π` on the thick collar `[-2η - ε_c, 2η + ε_c]`;
* the one-step difference `|Π_+(x + h, h) - Π_+(x, h)| ≤ L_Π h` for `x, x + h ∈ [-2η, 2η]` (`pcPi_lip`);
* both model defect rows are `O(h²)` on the thick collar (`soft_row_pointwise` and `uniform_of_paf_pointwise`);
* the one-step difference of the model defect rows is `O(h³)` for `x, x + h ∈ [-2η, 2η]`: row `1` is `O(h³)` by parity
  (`paf3_odd_of_sq_bound`), row `0` by `paf_rowdiff` (the expansions at `x` and at `x + h`, `soft_row_paf`; the model defect is `O(h²)`
  and continuous in `x`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.Engine
open FormalResearch.JacobiEigenvectors.TheoremA

variable {Par : Type*} [TopologicalSpace Par]

set_option maxHeartbeats 800000 in
/-- **Model row data of the soft PC patch** (module docstring). -/
theorem soft_row_model (F : SymbolFamily Par) {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) {r : ℕ} (hEK : EK F K 1 r)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (D : SoftPCCoordC6Data F K η uc) {mu2 : Par → ℝ → ℝ} {δ2 Cmu2 : ℝ} (hδ2 : 0 < δ2) (hδ2_le0 : δ2 ≤ D.δ0)
    (hδ2_μ : δ2 ≤ 1 / (4 * D.Cmu0 * D.dp ^ 2)) (hmu2_bd : ∀ μ ∈ K, ∀ α, |α| ≤ δ2 → |mu2 μ α| ≤ Cmu2) :
    ∃ εc Bg Bp Lp C0 C1 δm : ℝ, 0 < εc ∧ εc ≤ D.ε / 2 ∧ 0 ≤ Bg ∧ 0 ≤ Bp ∧ 0 ≤ Lp ∧ 0 ≤ C0 ∧ 0 ≤ C1 ∧
      0 < δm ∧ δm ≤ εc / 2 ∧ δm ≤ 1 ∧
      ∀ μ ∈ K, ∀ α ∈ Icc (-δ2) δ2,
        (∀ x ∈ Icc (-2 * η - εc) (2 * η + εc), |pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x| ≤ Bg) ∧
        (∀ x ∈ Icc (-2 * η - εc) (2 * η + εc), ∀ h : ℝ, 0 < h → h < δm → ∀ i j : Fin 2,
          |pcPiP (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) x h i j| ≤ Bp ∧
          |pcPiM (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) x h i j| ≤ Bp) ∧
        (∀ x : ℝ, -2 * η ≤ x → ∀ h : ℝ, 0 < h → h < δm → x + h ≤ 2 * η → ∀ i j : Fin 2,
          |pcPiP (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) (x + h) h i j -
            pcPiP (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) x h i j| ≤ Lp * h) ∧
        (∀ x ∈ Icc (-2 * η - εc) (2 * η + εc), ∀ h : ℝ, 0 < h → h < δm → ∀ k : Fin 2,
          |pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ x h k| ≤ C0 * h ^ 2) ∧
        (∀ x : ℝ, -2 * η ≤ x → ∀ h : ℝ, 0 < h → h < δm → x + h ≤ 2 * η → ∀ k : Fin 2,
          |pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ (x + h) h k -
            pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ x h k| ≤ C1 * h ^ 3) := by
  obtain ⟨ε1, B, hε1, hε1D, hB0, hBSB⟩ := soft_thick_data F hK hH hEK hη uc huc_spec D hδ2 hδ2_le0 hδ2_μ
  have hζB := fun μ (hμ : μ ∈ K) α (hα : α ∈ Icc (-δ2) δ2) => (hBSB μ hμ α hα).1
  have hgB := fun μ (hμ : μ ∈ K) α (hα : α ∈ Icc (-δ2) δ2) => (hBSB μ hμ α hα).2.1
  have hP0B := fun μ (hμ : μ ∈ K) α (hα : α ∈ Icc (-δ2) δ2) => (hBSB μ hμ α hα).2.2.1
  have hP2B := fun μ (hμ : μ ∈ K) α (hα : α ∈ Icc (-δ2) δ2) => (hBSB μ hμ α hα).2.2.2.1
  have hQ2B := fun μ (hμ : μ ∈ K) α (hα : α ∈ Icc (-δ2) δ2) => (hBSB μ hμ α hα).2.2.2.2.1
  have hLB := fun μ (hμ : μ ∈ K) α (hα : α ∈ Icc (-δ2) δ2) => (hBSB μ hμ α hα).2.2.2.2.2.1
  have hpt := fun μ (hμ : μ ∈ K) α (hα : α ∈ Icc (-δ2) δ2) => (hBSB μ hμ α hα).2.2.2.2.2.2
  set εc : ℝ := ε1 / 16 with hεc_def
  have hεc : 0 < εc := by positivity
  set T : Set (Par × ℝ) := K ×ˢ Icc (-δ2) δ2 with hT_def
  set S : Set ((Par × ℝ) × ℝ) := T ×ˢ Icc (-2 * η - εc) (2 * η + εc) with hS_def
  have hSb : ∀ a ∈ S, (Prod.fst a).1 ∈ K ∧ (Prod.fst a).2 ∈ Icc (-δ2) δ2 := fun a ha => ha.1
  have hSU : ∀ a ∈ S, Prod.snd a ∈ Icc (-2 * η - εc) (2 * η + εc) := fun a ha => ha.2
  -- uniform `O(h²)` of both rows
  have hrow_pt : ∀ (a : (Par × ℝ) × ℝ), a ∈ S → ∀ k : Fin 2, ∃ C δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      |pcRowM F uc (D.zeta a.1.1 a.1.2) (D.mu0 a.1.1 a.1.2) (mu2 a.1.1 a.1.2) a.1.1 a.2 h k| ≤ C * |h| ^ 2 :=
    fun a ha k => soft_row_pointwise F uc D hB0 hε1 hP0B hP2B hQ2B hLB hpt (hSb a ha).1 (hSb a ha).2
      ⟨by linarith [(hSU a ha).1], by linarith [(hSU a ha).2]⟩ k
  have hpaf0 : ∀ k : Fin 2, PAF S 3 (fun a h => pcRowM F uc (D.zeta a.1.1 a.1.2) (D.mu0 a.1.1 a.1.2)
      (mu2 a.1.1 a.1.2) a.1.1 a.2 h k) := fun k =>
    (soft_row_paf (S := S) F uc D hδ2_le0 hmu2_bd hB0 (a' := -2 * η - εc) (b' := 2 * η + εc)
      (by linarith) (by linarith) hζB hgB hP0B hP2B hQ2B hLB Prod.fst hSb Prod.snd hSU 0 k).congr
      fun a _ h => by simp
  have hrow_unif : ∀ k : Fin 2, ∃ C δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ h : ℝ, |h| < δ →
      |pcRowM F uc (D.zeta a.1.1 a.1.2) (D.mu0 a.1.1 a.1.2) (mu2 a.1.1 a.1.2) a.1.1 a.2 h k| ≤ C * |h| ^ 2 :=
    fun k => uniform_of_paf_pointwise (hpaf0 k) (fun a ha => hrow_pt a ha k)
  have hrow1_cube : ∃ C δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ h : ℝ, |h| < δ →
      |pcRowM F uc (D.zeta a.1.1 a.1.2) (D.mu0 a.1.1 a.1.2) (mu2 a.1.1 a.1.2) a.1.1 a.2 h 1| ≤ C * |h| ^ 3 :=
    paf3_odd_of_sq_bound (hpaf0 1) (fun a _ h => pcRowM_odd F uc _ _ _ _ _ _) (fun a ha => hrow_pt a ha 1)
  obtain ⟨C0a, δ0a, hδ0a, H0a⟩ := hrow_unif 0
  obtain ⟨C0b, δ0b, hδ0b, H0b⟩ := hrow_unif 1
  obtain ⟨C1c, δ1c, hδ1c, H1c⟩ := hrow1_cube
  -- propagators
  obtain ⟨Bp, δp, hδp, hPi⟩ := soft_pi_bdd (S := S) F uc D hδ2_le0 hmu2_bd hB0 (a' := -2 * η - εc) (b' := 2 * η + εc)
    (by linarith) (by linarith) hζB Prod.fst hSb Prod.snd hSU
  obtain ⟨CL, hCL0, hCL⟩ := pcPi_lip (L := -2 * η - ε1 / 2) (R := 2 * η + ε1 / 2) (B := B) (BV := D.Cmu + |Cmu2|)
    hB0 (by linarith [D.hCmu, abs_nonneg Cmu2])
  -- the row step of row 0
  set x0 : ℝ := 2 * η + εc with hx0
  set c1 : ℝ := 4 * η + εc with hc1
  set c2 : ℝ := 4 * η + 2 * εc with hc2
  let f : (Par × ℝ) → ℝ → ℝ → ℝ := fun b v h =>
    pcRowM F uc (D.zeta b.1 b.2) (D.mu0 b.1 b.2) (mu2 b.1 b.2) b.1 (v - x0) h 0
  have H1 : PAF (T ×ˢ Icc 0 c2) 3 (fun a h => f a.1 a.2 h) :=
    (soft_row_paf (S := T ×ˢ Icc 0 c2) F uc D hδ2_le0 hmu2_bd hB0 (a' := -2 * η - εc) (b' := 2 * η + εc)
      (by linarith) (by linarith) hζB hgB hP0B hP2B hQ2B hLB Prod.fst (fun a ha => ha.1) (fun a => a.2 - x0)
      (fun a ha => ⟨by linarith [ha.2.1], by linarith [ha.2.2]⟩) 0 0).congr fun a _ h => by simp [f]
  have H2 : PAF (T ×ˢ Icc 0 c1) 3 (fun a h => f a.1 (a.2 + h) h) :=
    (soft_row_paf (S := T ×ˢ Icc 0 c1) F uc D hδ2_le0 hmu2_bd hB0 (a' := -2 * η - εc) (b' := 2 * η)
      (by linarith) (by linarith) hζB hgB hP0B hP2B hQ2B hLB Prod.fst (fun a ha => ha.1) (fun a => a.2 - x0)
      (fun a ha => ⟨by linarith [ha.2.1], by linarith [ha.2.2]⟩) 1 0).congr fun a _ h => by
        simp only [f]; rw [show a.2 + h - x0 = a.2 - x0 + 1 * h by ring]
  have H3 : ∃ C δ : ℝ, 0 < δ ∧ ∀ b ∈ T, ∀ v ∈ Icc 0 c2, ∀ h : ℝ, 0 < h → h < δ → |f b v h| ≤ C * h ^ 2 :=
    ⟨C0a, δ0a, hδ0a, fun b hb v hv h hh0 hh => by
      have := H0a (b, v - x0) ⟨hb, ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩ h (by rwa [abs_of_pos hh0])
      rwa [abs_of_pos hh0] at this⟩
  have H4 : ∃ δ4 : ℝ, 0 < δ4 ∧ ∀ b ∈ T, ∀ h : ℝ, 0 < h → h < δ4 → ContinuousOn (fun v => f b v h) (Icc 0 c2) := by
    refine ⟨min εc 1, lt_min hεc one_pos, fun b hb h hh0 hh => ?_⟩
    have hhε : h < εc := lt_of_lt_of_le hh (min_le_left _ _)
    have hh1 : h ≤ 1 := (lt_of_lt_of_le hh (min_le_right _ _)).le
    have cont : ∀ {G : ℝ → ℝ} {N : ℕ} {Bd : ℝ}, BSB (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) (N + 1) Bd G →
        ContinuousOn G (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) :=
      fun hG x hx => (hG.diff x hx).continuousAt.continuousWithinAt
    have hP : ContinuousOn (fun s => pcPPM F uc b.1 s h) (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) :=
      (cont (hP0B b.1 hb.1 b.2 hb.2)).add (continuousOn_const.mul (cont (hP2B b.1 hb.1 b.2 hb.2)))
    have hQ : ContinuousOn (fun s => pcQQM F uc (D.zeta b.1 b.2) (D.mu0 b.1 b.2) b.1 s h)
        (Icc (-2 * η - ε1 / 2) (2 * η + ε1 / 2)) :=
      (cont (hLB b.1 hb.1 b.2 hb.2)).add (continuousOn_const.mul (cont (hQ2B b.1 hb.1 b.2 hb.2)))
    have hrow := continuousOn_pc_row (L := -2 * η - ε1 / 2) (R := 2 * η + ε1 / 2) hh0 hh1
      (s := Icc (-2 * η - εc) (2 * η + εc)) (fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩) hP
      (cont (hgB b.1 hb.1 b.2 hb.2)) hQ (cont (hζB b.1 hb.1 b.2 hb.2)) (μh := pcMuM (D.mu0 b.1 b.2) (mu2 b.1 b.2)) 0
    exact hrow.comp (continuousOn_id.sub continuousOn_const) (fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  obtain ⟨δ4, hδ4, hH4⟩ := H4
  obtain ⟨CD0, δD0, hδD0, HD0⟩ := paf_rowdiff (T := T) (c1 := c1) (c2 := c2) (by linarith) (f := f) H1 H2 H3 ⟨δ4, hδ4, hH4⟩
  -- constants
  set δm : ℝ := min (min (min δ0a δ0b) (min δ1c δp)) (min (min δD0 δ4) (min (εc / 2) 1)) with hδm
  have hδm_pos : 0 < δm := lt_min (lt_min (lt_min hδ0a hδ0b) (lt_min hδ1c hδp))
    (lt_min (lt_min hδD0 hδ4) (lt_min (by positivity) one_pos))
  have hδm_le : δm ≤ δ0a ∧ δm ≤ δ0b ∧ δm ≤ δ1c ∧ δm ≤ δp ∧ δm ≤ δD0 ∧ δm ≤ δ4 ∧ δm ≤ εc / 2 ∧ δm ≤ 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hδm, min_le_iff, le_refl, true_or, or_true]
  obtain ⟨hδa, hδb, hδc, hδp', hδD, -, hδε, hδ1⟩ := hδm_le
  refine ⟨εc, B, max Bp 0, CL, max (max C0a C0b) 0, max (max CD0 (2 * C1c)) 0, δm, hεc,
    by linarith [hε1D, D.hε], hB0, le_max_right _ _, hCL0, le_max_right _ _, le_max_right _ _, hδm_pos, hδε, hδ1,
    fun μ hμ α hα => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    exact (hgB μ hμ α hα).bdd x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx h hh0 hh i j
    have := hPi ((μ, α), x) ⟨⟨hμ, hα⟩, hx⟩ h (by rw [abs_of_pos hh0]; exact lt_of_lt_of_le hh hδp') i j
    exact ⟨this.1.trans (le_max_left _ _), this.2.trans (le_max_left _ _)⟩
  · intro x hx0 h hh0 hh hxh i j
    have hh1 : h ≤ 1 := (lt_of_lt_of_le hh hδ1).le
    have hhε : h < εc / 2 := lt_of_lt_of_le hh hδε
    have hmu0 := D.mu0_bd μ hμ α ((abs_le.mpr hα).trans hδ2_le0)
    have hmu2 := hmu2_bd μ hμ α (abs_le.mpr hα)
    have hV : |pcMuM (D.mu0 μ α) (mu2 μ α) h| ≤ D.Cmu + |Cmu2| := by
      calc _ ≤ |D.mu0 μ α| + |h ^ 2 * mu2 μ α| := abs_add_le _ _
        _ = |D.mu0 μ α| + h ^ 2 * |mu2 μ α| := by rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
        _ ≤ D.Cmu + |Cmu2| := by
          have h2 : h ^ 2 ≤ 1 := by nlinarith only [hh0, hh1]
          have h3 : |mu2 μ α| ≤ |Cmu2| := hmu2.trans (le_abs_self _)
          nlinarith only [hmu0, h2, h3, abs_nonneg (mu2 μ α), abs_nonneg Cmu2, sq_nonneg h]
    exact hCL (D.zeta μ α) (pcMuM (D.mu0 μ α) (mu2 μ α)) x h ((hζB μ hμ α hα).mono (by norm_num)) hV hh0 hh1
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ i j
  · intro x hx h hh0 hh k
    have habs : |h| < δm := by rwa [abs_of_pos hh0]
    fin_cases k
    · have := H0a ((μ, α), x) ⟨⟨hμ, hα⟩, hx⟩ h (habs.trans_le hδa)
      rw [abs_of_pos hh0] at this
      exact this.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (sq_nonneg h))
    · have := H0b ((μ, α), x) ⟨⟨hμ, hα⟩, hx⟩ h (habs.trans_le hδb)
      rw [abs_of_pos hh0] at this
      exact this.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (sq_nonneg h))
  · intro x hx0 h hh0 hh hxh k
    have habs : |h| < δm := by rwa [abs_of_pos hh0]
    have hh3 : 0 ≤ h ^ 3 := by positivity
    have hεh : h < εc := by linarith [lt_of_lt_of_le hh hδε]
    fin_cases k
    · have hu : x + x0 ∈ Icc 0 c1 := ⟨by linarith, by linarith⟩
      have := HD0 (μ, α) ⟨hμ, hα⟩ (x + x0) hu h hh0 (lt_of_lt_of_le hh hδD)
      simp only [f] at this
      rw [show x + x0 + h - x0 = x + h by ring, show x + x0 - x0 = x by ring] at this
      exact this.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hh3)
    · have h1 := H1c ((μ, α), x + h) ⟨⟨hμ, hα⟩, ⟨by linarith, by linarith⟩⟩ h (habs.trans_le hδc)
      have h2 := H1c ((μ, α), x) ⟨⟨hμ, hα⟩, ⟨by linarith, by linarith⟩⟩ h (habs.trans_le hδc)
      rw [abs_of_pos hh0] at h1 h2
      have h3 := abs_sub (pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ (x + h) h 1)
        (pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ x h 1)
      have h4 : 2 * C1c * h ^ 3 ≤ max (max CD0 (2 * C1c)) 0 * h ^ 3 :=
        mul_le_mul_of_nonneg_right ((le_max_right CD0 (2 * C1c)).trans (le_max_left _ _)) hh3
      have h1' : |pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ (x + h) h 1| ≤ C1c * h ^ 3 := h1
      have h2' : |pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ x h 1| ≤ C1c * h ^ 3 := h2
      show |pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ (x + h) h 1 -
        pcRowM F uc (D.zeta μ α) (D.mu0 μ α) (mu2 μ α) μ x h 1| ≤ _
      linarith only [h3, h1', h2', h4]

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.soft_row_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms soft_row_model

end FormalResearch.JacobiEigenvectors.Charts
