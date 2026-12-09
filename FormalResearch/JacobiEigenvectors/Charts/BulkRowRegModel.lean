module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkRowRegData
public import FormalResearch.JacobiEigenvectors.Charts.PafRowDiff
public import FormalResearch.JacobiEigenvectors.Charts.WeberLadderShift
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrectorUniform

/-!
# Paper J, Phase III P5a: the one-step row differences of the model chain of a bulk block

Source: `thmB.tex` *Local residual* ("divide its smooth defect coefficients by `h^{m+1}` and use the integral Taylor remainder with
one further row derivative"), `engine.tex` `thm:eng-defect`; gap G4 of the bulk package.

`bulk_row_model` collects, for the model chain `(P₀, 𝒬₀, g₀, 0)` of a bulk block with the Weber propagators `Π_±` of the extended
coordinate `Y = bulkWeberYExt`, uniformly in `(μ, X) ∈ K × [Jlo, Jhi]` and `h = step N` small:

* bounds and the Lipschitz bound of `g₀`, the bound of `P₀`;
* the bound `|Π_±| ≤ B_Π` and the row step `|Π_±(u + h, h) - Π_±(u, h)| ≤ L_Π h` (`weberPi_lip`);
* **the one-step row difference of the model defect**
  `|D(u + h, h) - D(u, h)| ≤ C h³` for both components (`paf_rowdiff`): the model defect is `O(h²)` (`bulk_model_uniform`),
  has the uniform order-3 expansions at the base points `u` and `u + h` (`model_rows_family_shift`), and is continuous in
  `u` for fixed `h` (`wFlow_continuous`), so the `h²` coefficient is continuous and the shifted expansion has no `h²` term.

The enlargement `c ↦ c + σ/2` of the block gives room for the shift `u + h` and for the expansions at the base points `u ≤ c`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
open FormalResearch.JacobiEigenvectors.Engine

/-! ### Continuity in `u` of the propagators and of the model defect -/

lemma continuous_weberM_up (h : ℝ) (l j : Fin 2) : Continuous (fun x : ℝ × ℝ => weberM_up x.1 h x.2 l j) := by
  fin_cases l <;> fin_cases j <;> simp [weberM_up] <;> fun_prop

lemma continuous_weberM_dn (h : ℝ) (l j : Fin 2) : Continuous (fun x : ℝ × ℝ => weberM_dn x.1 h x.2 l j) := by
  fin_cases l <;> fin_cases j <;> simp [weberM_dn] <;> fun_prop

lemma continuousOn_weberPiP {Y : ℝ → ℝ} {s : Set ℝ} {h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1) (hY0 : ContinuousOn Y s)
    (hYp : ContinuousOn (fun v => Y (v + h)) s) (i j : Fin 2) :
    ContinuousOn (fun v => weberPiP Y v h i j) s := by
  have e : ∀ v, weberPiP Y v h i j = ∑ l : Fin 2, wFlow (Y v) (v + h) h ((Y (v + h) - Y v) / h) i l *
      weberM_up v h (Y v) l j := by
    intro v
    show (wFlow (Y v) (v + h) h (weberStepUp Y v h) * weberM_up v h (Y v)) i j = _
    simp [Matrix.mul_apply, weberStepUp, hh0.ne']
  have hf : ContinuousOn (fun v => (Y v, v + h, (Y (v + h) - Y v) / h)) s :=
    hY0.prodMk ((continuousOn_id.add continuousOn_const).prodMk ((hYp.sub hY0).div_const h))
  have hW : ∀ l : Fin 2, ContinuousOn (fun v => wFlow (Y v) (v + h) h ((Y (v + h) - Y v) / h) i l) s := fun l => by
    have hc := wFlow_continuous (h := h) (by rwa [abs_of_pos hh0]) i l
    have := hc.comp_continuousOn hf
    exact this
  have hM : ∀ l : Fin 2, ContinuousOn (fun v => weberM_up v h (Y v) l j) s := fun l =>
    (continuous_weberM_up h l j).comp_continuousOn (continuousOn_id.prodMk hY0)
  have key : ContinuousOn (fun v => ∑ l : Fin 2, wFlow (Y v) (v + h) h ((Y (v + h) - Y v) / h) i l *
      weberM_up v h (Y v) l j) s := continuousOn_finsetSum _ fun l _ => (hW l).mul (hM l)
  exact key.congr (fun v _ => e v)

lemma continuousOn_weberPiM {Y : ℝ → ℝ} {s : Set ℝ} {h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1) (hY0 : ContinuousOn Y s)
    (hYm : ContinuousOn (fun v => Y (v - h)) s) (i j : Fin 2) :
    ContinuousOn (fun v => weberPiM Y v h i j) s := by
  have e : ∀ v, weberPiM Y v h i j = ∑ l : Fin 2, wFlow (Y v) (v - h) h ((Y (v - h) - Y v) / h) i l *
      weberM_dn v h (Y v) l j := by
    intro v
    show (wFlow (Y v) (v - h) h (weberStepDn Y v h) * weberM_dn v h (Y v)) i j = _
    simp [Matrix.mul_apply, weberStepDn, hh0.ne']
  have hf : ContinuousOn (fun v => (Y v, v - h, (Y (v - h) - Y v) / h)) s :=
    hY0.prodMk ((continuousOn_id.sub continuousOn_const).prodMk ((hYm.sub hY0).div_const h))
  have hW : ∀ l : Fin 2, ContinuousOn (fun v => wFlow (Y v) (v - h) h ((Y (v - h) - Y v) / h) i l) s := fun l => by
    have hc := wFlow_continuous (h := h) (by rwa [abs_of_pos hh0]) i l
    have := hc.comp_continuousOn hf
    exact this
  have hM : ∀ l : Fin 2, ContinuousOn (fun v => weberM_dn v h (Y v) l j) s := fun l =>
    (continuous_weberM_dn h l j).comp_continuousOn (continuousOn_id.prodMk hY0)
  have key : ContinuousOn (fun v => ∑ l : Fin 2, wFlow (Y v) (v - h) h ((Y (v - h) - Y v) / h) i l *
      weberM_dn v h (Y v) l j) s := continuousOn_finsetSum _ fun l _ => (hW l).mul (hM l)
  exact key.congr (fun v _ => e v)

/-- The model defect row `(g₀, 0)` is continuous in `u` for fixed small `h > 0`. -/
lemma continuousOn_model_row {L R h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1) {s : Set ℝ}
    (hs : ∀ v ∈ s, L ≤ v - h ∧ v + h ≤ R) {P g Q Y : ℝ → ℝ} (hP : ContinuousOn P (Icc L R))
    (hg : ContinuousOn g (Icc L R)) (hQ : ContinuousOn Q (Icc L R)) (hY : ContinuousOn Y (Icc L R)) (k : Fin 2) :
    ContinuousOn (fun v => defectRow (fun s _ => P s) (fun u _ => Q u) (fun u _ => g u) (fun _ _ => 0)
      (weberPiP Y) (weberPiM Y) v h k) s := by
  have shift : ∀ {F : ℝ → ℝ}, ContinuousOn F (Icc L R) → ∀ c : ℝ, |c| ≤ 1 → ContinuousOn (fun v => F (v + c * h)) s :=
    fun hF c hc => hF.comp (continuousOn_id.add continuousOn_const) (fun v hv => by
      have h1 := hs v hv
      have h2 := abs_le.mp hc
      have h3 : c * h ≤ h := by nlinarith [h2.2]
      have h4 : -h ≤ c * h := by nlinarith [h2.1]
      exact ⟨by linarith, by linarith⟩)
  have hY0 : ContinuousOn Y s := by simpa using shift hY 0 (by simp)
  have hYp : ContinuousOn (fun v => Y (v + h)) s := by simpa using shift hY 1 (by simp)
  have hYm : ContinuousOn (fun v => Y (v - h)) s := by simpa [sub_eq_add_neg] using shift hY (-1) (by simp)
  have Pp : ContinuousOn (fun v => P (v + h / 2)) s := by
    have := shift hP (1 / 2) (by norm_num)
    refine this.congr fun v _ => ?_
    ring_nf
  have Pm : ContinuousOn (fun v => P (v - h / 2)) s := by
    have := shift hP (-1 / 2) (by norm_num)
    refine this.congr fun v _ => ?_
    ring_nf
  have gp : ContinuousOn (fun v => g (v + h)) s := by simpa using shift hg 1 (by simp)
  have gm : ContinuousOn (fun v => g (v - h)) s := by simpa [sub_eq_add_neg] using shift hg (-1) (by simp)
  have g0 : ContinuousOn g s := by simpa using shift hg 0 (by simp)
  have Q0 : ContinuousOn Q s := by simpa using shift hQ 0 (by simp)
  have e : ∀ v, defectRow (fun s _ => P s) (fun u _ => Q u) (fun u _ => g u) (fun _ _ => 0)
      (weberPiP Y) (weberPiM Y) v h k = P (v + h / 2) * (g (v + h) * weberPiP Y v h 0 k) +
        P (v - h / 2) * (g (v - h) * weberPiM Y v h 0 k) - Q v * (g v * (if k = 0 then 1 else 0)) := fun v => by
    fin_cases k <;> simp [defectRow, vrow, rowMul]
  have key : ContinuousOn (fun v => P (v + h / 2) * (g (v + h) * weberPiP Y v h 0 k) +
        P (v - h / 2) * (g (v - h) * weberPiM Y v h 0 k) - Q v * (g v * (if k = 0 then 1 else 0))) s :=
    ((Pp.mul (gp.mul (continuousOn_weberPiP hh0 hh hY0 hYp 0 k))).add
      (Pm.mul (gm.mul (continuousOn_weberPiM hh0 hh hY0 hYm 0 k)))).sub (Q0.mul (g0.mul continuousOn_const))
  exact key.congr (fun v _ => e v)

/-! ### The row data of the model chain -/

variable {Par : Type*} [TopologicalSpace Par]

/-- **Row data of the model chain of a bulk block** (module docstring): uniformly in `(μ, X) ∈ K × [Jlo, Jhi]`, for `h < δ`, `u ∈ [0, c]`. -/
theorem bulk_row_model {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 5)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) :
    ∃ δ Bg Lg BP Bp Lp CD : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ Bg ∧ 0 ≤ Lg ∧ 0 ≤ BP ∧ 0 ≤ Bp ∧ 0 ≤ Lp ∧ 0 ≤ CD ∧
      ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi,
        (∀ x ∈ Icc (-δ) (c + δ), |bulkG0 F μ X x| ≤ Bg) ∧
        (∀ x ∈ Icc (-δ) (c + δ), |bulkP0Ext F μ x| ≤ BP) ∧
        (∀ x ∈ Icc (-δ) (c + δ), ∀ y ∈ Icc (-δ) (c + δ), |bulkG0 F μ X y - bulkG0 F μ X x| ≤ Lg * |y - x|) ∧
        (∀ u ∈ Icc 0 c, ∀ h : ℝ, 0 < h → h < δ → ∀ i j : Fin 2,
          |weberPiP (bulkWeberYExt F μ X) u h i j| ≤ Bp ∧ |weberPiM (bulkWeberYExt F μ X) u h i j| ≤ Bp ∧
          |weberPiP (bulkWeberYExt F μ X) (u + h) h i j - weberPiP (bulkWeberYExt F μ X) u h i j| ≤ Lp * h ∧
          |weberPiM (bulkWeberYExt F μ X) (u + h) h i j - weberPiM (bulkWeberYExt F μ X) u h i j| ≤ Lp * h) ∧
        (∀ u ∈ Icc 0 c, ∀ h : ℝ, 0 < h → h < δ → ∀ k : Fin 2,
          |defectRow (fun s _ => bulkP0Ext F μ s) (fun u _ => bulkQQ0 F μ X u) (fun u _ => bulkG0 F μ X u)
              (fun _ _ => 0) (weberPiP (bulkWeberYExt F μ X)) (weberPiM (bulkWeberYExt F μ X)) (u + h) h k -
            defectRow (fun s _ => bulkP0Ext F μ s) (fun u _ => bulkQQ0 F μ X u) (fun u _ => bulkG0 F μ X u)
              (fun _ _ => 0) (weberPiP (bulkWeberYExt F μ X)) (weberPiM (bulkWeberYExt F μ X)) u h k| ≤ CD * h ^ 3) := by
  classical
  have hσ : 0 < σ := hgeom.2.2.1
  have hc0 : 0 < c := by linarith [hgeom.1, hgeom.2.1]
  obtain ⟨cB, hcB⟩ : ∃ cB, cB = c + σ / 2 := ⟨_, rfl⟩
  have hcBc : c < cB := by rw [hcB]; linarith
  have hgeomB : 0 < c' ∧ c' < cB ∧ 0 < σ / 2 ∧ cB + σ / 2 < F.L := by
    rw [hcB]; exact ⟨hgeom.1, by linarith [hgeom.2.1], by positivity, by linarith [hgeom.2.2.2]⟩
  have hoverlapB : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ / 2 ≤ c' ∧ cB + σ / 2 < F.uPlus μ X :=
    fun μ hμ X hX => by
      have := hoverlap μ hμ X hX
      rw [hcB]; constructor <;> linarith [this.1, this.2]
  obtain ⟨η, vlo, vhi, B, hη, hη4, hη32, hvlo, hB0, hV, hBY, hBP, hBG, hBQ⟩ :=
    bulk_uniform_data hK hhyp hreg hband hgeomB hoverlapB
  obtain ⟨BQ, hBQ0, hBQb⟩ := bulk_Q0_bsb hK hhyp hreg hband hgeomB hoverlapB hη hη4 hη32
  obtain ⟨η2, Bg2, Bp2, cg, C1, C2, δ2, hη2, -, hδ2, hcg, hg2, hPi2, hrow2, -⟩ :=
    bulk_model_uniform hK hhyp hreg hband hgeomB hoverlapB
  obtain ⟨Bf, hBf⟩ : ∃ Bf, Bf = max B BQ := ⟨_, rfl⟩
  have hBf0 : 0 ≤ Bf := by rw [hBf]; exact le_max_of_le_left hB0
  have hBfB : B ≤ Bf := by rw [hBf]; exact le_max_left _ _
  have hBfQ : BQ ≤ Bf := by rw [hBf]; exact le_max_right _ _
  obtain ⟨L, hLdef⟩ : ∃ L, L = -(2 * η) := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R, R = cB + 2 * η := ⟨_, rfl⟩
  have hL : L < 0 := by rw [hLdef]; linarith
  have hR : cB < R := by rw [hRdef]; linarith
  obtain ⟨T, hT⟩ : ∃ T : Set (Par × ℝ), T = K ×ˢ Icc Jlo Jhi := ⟨_, rfl⟩
  have hTmem : ∀ b ∈ T, b.1 ∈ K ∧ b.2 ∈ Icc Jlo Jhi := fun b hb => by rw [hT] at hb; exact hb
  have hsub12 : T ×ˢ Icc 0 c ⊆ T ×ˢ Icc 0 cB := prod_mono le_rfl (Icc_subset_Icc le_rfl hcBc.le)
  have hY : ∀ a ∈ T ×ˢ Icc 0 cB, BSB (Icc L R) 4 Bf (bulkWeberYExt F a.1.1 a.1.2) := fun a ha => by
    have := hTmem _ ha.1
    rw [hLdef, hRdef]; exact (hBY _ this.1 _ this.2).of_le hBfB
  have hpp : ∀ a ∈ T ×ˢ Icc 0 cB, BSB (Icc L R) 3 Bf (bulkP0Ext F a.1.1) := fun a ha => by
    have := hTmem _ ha.1
    rw [hLdef, hRdef]; exact (hBP _ this.1 _ this.2).of_le hBfB
  have hqq : ∀ a ∈ T ×ˢ Icc 0 cB, BSB (Icc L R) 3 Bf (bulkQQ0 F a.1.1 a.1.2) := fun a ha => by
    have := hTmem _ ha.1
    rw [hLdef, hRdef]; exact (hBQb _ this.1 _ this.2).of_le hBfQ
  have hgg : ∀ a ∈ T ×ˢ Icc 0 cB, BSB (Icc L R) 3 Bf (bulkG0 F a.1.1 a.1.2) := fun a ha => by
    have := hTmem _ ha.1
    rw [hLdef, hRdef]; exact (hBG _ this.1 _ this.2).of_le hBfB
  have hU2 : ∀ a ∈ T ×ˢ Icc 0 cB, a.2 ∈ Icc 0 cB := fun a ha => ha.2
  have hU1 : ∀ a ∈ T ×ˢ Icc 0 c, a.2 ∈ Icc 0 cB := fun a ha => hU2 a (hsub12 ha)
  -- the model defect rows as a family
  let f : Fin 2 → (Par × ℝ) → ℝ → ℝ → ℝ := fun k b v h =>
    defectRow (fun s _ => bulkP0Ext F b.1 s) (fun u _ => bulkQQ0 F b.1 b.2 u) (fun u _ => bulkG0 F b.1 b.2 u)
      (fun _ _ => 0) (weberPiP (bulkWeberYExt F b.1 b.2)) (weberPiM (bulkWeberYExt F b.1 b.2)) v h k
  have H1 : ∀ k, PAF (T ×ˢ Icc 0 cB) 3 (fun a h => f k a.1 a.2 h) := fun k =>
    (model_rows_family_shift (S := T ×ˢ Icc 0 cB) (a' := 0) (b' := cB) hL hR hBf0 0
      (fun a => bulkWeberYExt F a.1.1 a.1.2) (fun a => bulkP0Ext F a.1.1) (fun a => bulkQQ0 F a.1.1 a.1.2)
      (fun a => bulkG0 F a.1.1 a.1.2) (fun a => a.2) hY hpp hqq hgg hU2 k).congr fun a _ h => by simp [f]
  have H2 : ∀ k, PAF (T ×ˢ Icc 0 c) 3 (fun a h => f k a.1 (a.2 + h) h) := fun k =>
    (model_rows_family_shift (S := T ×ˢ Icc 0 c) (a' := 0) (b' := cB) hL hR hBf0 1
      (fun a => bulkWeberYExt F a.1.1 a.1.2) (fun a => bulkP0Ext F a.1.1) (fun a => bulkQQ0 F a.1.1 a.1.2)
      (fun a => bulkG0 F a.1.1 a.1.2) (fun a => a.2) (fun a ha => hY a (hsub12 ha)) (fun a ha => hpp a (hsub12 ha))
      (fun a ha => hqq a (hsub12 ha)) (fun a ha => hgg a (hsub12 ha)) hU1 k).congr fun a _ h => by simp [f]
  have H3 : ∀ k, ∃ C δ : ℝ, 0 < δ ∧ ∀ b ∈ T, ∀ v ∈ Icc 0 cB, ∀ h : ℝ, 0 < h → h < δ → |f k b v h| ≤ C * h ^ 2 :=
    fun k => ⟨C1, δ2, hδ2, fun b hb v hv h hh0 hh => by
      have := hrow2 b.1 (hTmem b hb).1 b.2 (hTmem b hb).2 v hv h (by rwa [abs_of_pos hh0]) k
      rwa [abs_of_pos hh0] at this⟩
  have H4 : ∀ k, ∃ δ4 : ℝ, 0 < δ4 ∧ ∀ b ∈ T, ∀ h : ℝ, 0 < h → h < δ4 →
      ContinuousOn (fun v => f k b v h) (Icc 0 cB) := fun k =>
    ⟨min η 1, lt_min hη one_pos, fun b hb h hh0 hh => by
      have hη' : h < η := lt_of_lt_of_le hh (min_le_left _ _)
      have h1 : h ≤ 1 := (lt_of_lt_of_le hh (min_le_right _ _)).le
      have hbk := hTmem b hb
      have cont : ∀ {G : ℝ → ℝ} {N : ℕ} {Bd : ℝ}, BSB (Icc L R) (N + 1) Bd G → ContinuousOn G (Icc L R) :=
        fun hG x hx => (hG.diff x hx).continuousAt.continuousWithinAt
      have hYb := hBY b.1 hbk.1 b.2 hbk.2
      have hPb := hBP b.1 hbk.1 b.2 hbk.2
      have hGb := hBG b.1 hbk.1 b.2 hbk.2
      have hQb := hBQb b.1 hbk.1 b.2 hbk.2
      rw [← hLdef, ← hRdef] at hYb hPb hGb hQb
      exact continuousOn_model_row hh0 h1 (s := Icc 0 cB)
        (fun v hv => ⟨by rw [hLdef]; linarith [hv.1], by rw [hRdef]; linarith [hv.2]⟩)
        (cont hPb) (cont hGb) (cont hQb) (cont hYb) k⟩
  have hcc : c < cB := hcBc
  obtain ⟨CD0, δD0, hδD0, HD0⟩ := paf_rowdiff (T := T) (c1 := c) (c2 := cB) hcc (f := f 0) (H1 0) (H2 0) (H3 0) (H4 0)
  obtain ⟨CD1, δD1, hδD1, HD1⟩ := paf_rowdiff (T := T) (c1 := c) (c2 := cB) hcc (f := f 1) (H1 1) (H2 1) (H3 1) (H4 1)
  obtain ⟨CL, hCL0, hCL⟩ := weberPi_lip (L := L) (R := R) hB0
  -- constants
  have hδpos : 0 < min (min (min δD0 δD1) (min δ2 η)) (min η2 1) :=
    lt_min (lt_min (lt_min hδD0 hδD1) (lt_min hδ2 hη)) (lt_min hη2 one_pos)
  set δ := min (min (min δD0 δD1) (min δ2 η)) (min η2 1) with hδ
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hδη : δ ≤ η := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδη2 : δ ≤ η2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2' : δ ≤ δ2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδD0' : δ ≤ δD0 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδD1' : δ ≤ δD1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  refine ⟨δ, |Bg2|, B, B, |Bp2|, CL, max (max CD0 CD1) 0, hδpos, hδ1, abs_nonneg _, hB0, hB0, abs_nonneg _, hCL0,
    le_max_right _ _, fun μ hμ X hX => ?_⟩
  have hxB : ∀ x ∈ Icc (-δ) (c + δ), x ∈ Icc (-(2 * η)) (cB + 2 * η) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hxB2 : ∀ x ∈ Icc (-δ) (c + δ), x ∈ Icc (-(2 * η2)) (cB + 2 * η2) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy => ?_, fun u hu h hh0 hh i j => ?_, fun u hu h hh0 hh k => ?_⟩
  · have := hg2 μ hμ X hX x (hxB2 x hx)
    rw [abs_of_pos (lt_of_lt_of_le hcg this.1)]
    exact this.2.trans (le_abs_self _)
  · exact (hBP μ hμ X hX).bdd x (hxB x hx)
  · exact (hBG μ hμ X hX).lip (hxB x hx) (hxB y hy)
  · have huB : u ∈ Icc 0 cB := ⟨hu.1, hu.2.trans hcBc.le⟩
    have hhδ2 : |h| < η2 := by rw [abs_of_pos hh0]; exact lt_of_lt_of_le hh hδη2
    have hhδ : |h| < δ2 := by rw [abs_of_pos hh0]; exact lt_of_lt_of_le hh hδ2'
    have hb := hPi2 μ hμ X hX u huB h hhδ i j
    have hYB : BSB (Icc L R) 4 B (bulkWeberYExt F μ X) := by rw [hLdef, hRdef]; exact hBY μ hμ X hX
    have hlip := hCL (bulkWeberYExt F μ X) u h (hYB.mono (by norm_num)) hh0 (by linarith)
      ⟨by rw [hLdef]; linarith [hu.1, hδη], by rw [hRdef]; linarith [hu.2]⟩
      ⟨by rw [hLdef]; linarith [hu.1, hδη], by rw [hRdef]; linarith [hu.2, hδη, hcB]⟩
    exact ⟨hb.1.trans (le_abs_self _), hb.2.trans (le_abs_self _), hlip.1 i j, hlip.2 i j⟩
  · have hb : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by fin_cases k <;> simp
    have hh3 : 0 ≤ h ^ 3 := by positivity
    rcases hb k with rfl | rfl
    · have := HD0 (μ, X) (by rw [hT]; exact ⟨hμ, hX⟩) u hu h hh0 (lt_of_lt_of_le hh hδD0')
      exact this.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hh3)
    · have := HD1 (μ, X) (by rw [hT]; exact ⟨hμ, hX⟩) u hu h hh0 (lt_of_lt_of_le hh hδD1')
      exact this.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hh3)

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulk_row_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulk_row_model

end FormalResearch.JacobiEigenvectors.Charts
