module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkRowRegModel
public import FormalResearch.JacobiEigenvectors.Charts.PCLadderExpansion
public import FormalResearch.JacobiEigenvectors.Charts.WeberFlowLip

/-!
# Paper J, charts (soft row regularity): the PC propagators `Π_±` at a moving base point

Source: `thmB.tex` *Local residual* (`O(h)` row step of `Π_+`, `O(h^{m+2})` row step of the defect), `lem:cha-weber-ladder`.

PC analogues of `weberPi_lip` / `continuousOn_weberPiP` / `weber_Pi_family_shift`:

* `pcPi_lip`: `|Π_+(u + h, h) - Π_+(u, h)| ≤ C h` for `ζ` with `BSB` of order two (via `wFlow_lip`);
* `continuousOn_pcPiP`, `continuousOn_pcPiM`, `continuousOn_pc_row`: continuity in `u` of the propagators and of the
  model defect row `(g₀, 0)` for fixed `h > 0`;
* `pc_props_paf_shift`, `pc_model_rows_family_shift`: the uniform order-3 `h`-expansion of `Π_±` and of the model defect row
  at the base point `U + κ h`.
-/

@[expose] public section

noncomputable section

open Set Finset

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Engine

/-! ### Lipschitz step of `Π_+` -/

/-- **`Π_+` of the PC ladder has an `O(h)` one-step difference** (`wFlow_lip`). -/
theorem pcPi_lip {L R B BV : ℝ} (hB : 0 ≤ B) (hBV : 0 ≤ BV) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ μh : ℝ → ℝ) (u h : ℝ), BSB (Icc L R) 2 B ζ → |μh h| ≤ BV → 0 < h → h ≤ 1 →
      u ∈ Icc L R → u + 2 * h ∈ Icc L R → ∀ i j : Fin 2,
      |pcPiP ζ μh (u + h) h i j - pcPiP ζ μh u h i j| ≤ C * h := by
  obtain ⟨C, hC0, hC⟩ := wFlow_lip B BV B hB hBV hB
  refine ⟨C * (2 * B), by positivity, fun ζ μh u h hζ hV hh0 hh1 hu hu2 i j => ?_⟩
  have hh : |h| ≤ 1 := by rw [abs_of_pos hh0]; exact hh1
  have p1 : u + h ∈ Icc L R := ⟨by linarith [hu.1, hh0], by linarith [hu2.2, hh0]⟩
  have e : ∀ x, pcPiP ζ μh x h i j = wFlow (ζ x) (μh h) h (pcStepUp ζ x h) i j := fun x => by
    rw [pcPiP_eq_wFlow]
  rw [e, e]
  have hs : ∀ x, pcStepUp ζ x h = (ζ (x + h) - ζ x) / h := fun x => by simp [pcStepUp, hh0.ne']
  have lip1 : |ζ (u + h) - ζ u| ≤ B * h := by
    have := hζ.lip hu p1
    rwa [show u + h - u = h by ring, abs_of_pos hh0] at this
  have lip2 : |ζ (u + 2 * h) - ζ (u + h)| ≤ B * h := by
    have := hζ.lip p1 hu2
    rwa [show u + 2 * h - (u + h) = h by ring, abs_of_pos hh0] at this
  have sd : |ζ (u + 2 * h) - 2 * ζ (u + h) + ζ u| ≤ B * h ^ 2 := hζ.second_diff hh0.le hu hu2
  have hdiv : ∀ a : ℝ, |a| ≤ B * h → |a / h| ≤ B := fun a ha => by
    rw [abs_div, abs_of_pos hh0, div_le_iff₀ hh0]; exact ha
  have hσ1 : |pcStepUp ζ (u + h) h| ≤ B := by
    rw [hs, show u + h + h = u + 2 * h by ring]; exact hdiv _ lip2
  have hσ2 : |pcStepUp ζ u h| ≤ B := by rw [hs]; exact hdiv _ lip1
  have hσd : |pcStepUp ζ (u + h) h - pcStepUp ζ u h| ≤ B * h := by
    rw [hs, hs, ← sub_div, show u + h + h = u + 2 * h by ring, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    calc _ = |ζ (u + 2 * h) - 2 * ζ (u + h) + ζ u| := by ring_nf
      _ ≤ B * h ^ 2 := sd
      _ = B * h * h := by ring
  have key := hC (ζ (u + h)) (μh h) (ζ u) (μh h) h (pcStepUp ζ (u + h) h) (pcStepUp ζ u h) i j
    (hζ.bdd _ p1) hV (hζ.bdd _ hu) hV hh hσ1 hσ2
  have h3 : |ζ (u + h) - ζ u| + |μh h - μh h| + |pcStepUp ζ (u + h) h - pcStepUp ζ u h| ≤ 2 * B * h := by
    rw [sub_self, abs_zero]; linarith only [lip1, hσd]
  calc _ ≤ C * (|ζ (u + h) - ζ u| + |μh h - μh h| + |pcStepUp ζ (u + h) h - pcStepUp ζ u h|) := key
    _ ≤ C * (2 * B * h) := mul_le_mul_of_nonneg_left h3 hC0
    _ = _ := by ring

/-! ### Continuity in the base point -/

lemma continuousOn_pcPiP {ζ μh : ℝ → ℝ} {s : Set ℝ} {h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1) (hζ0 : ContinuousOn ζ s)
    (hζp : ContinuousOn (fun v => ζ (v + h)) s) (i j : Fin 2) :
    ContinuousOn (fun v => pcPiP ζ μh v h i j) s := by
  have e : ∀ v, pcPiP ζ μh v h i j = wFlow (ζ v) (μh h) h ((ζ (v + h) - ζ v) / h) i j := fun v => by
    rw [pcPiP_eq_wFlow]; simp [pcStepUp, hh0.ne']
  have hf : ContinuousOn (fun v => (ζ v, μh h, (ζ (v + h) - ζ v) / h)) s :=
    hζ0.prodMk (continuousOn_const.prodMk ((hζp.sub hζ0).div_const h))
  have := (wFlow_continuous (h := h) (by rwa [abs_of_pos hh0]) i j).comp_continuousOn hf
  exact this.congr (fun v _ => e v)

lemma continuousOn_pcPiM {ζ μh : ℝ → ℝ} {s : Set ℝ} {h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1) (hζ0 : ContinuousOn ζ s)
    (hζm : ContinuousOn (fun v => ζ (v - h)) s) (i j : Fin 2) :
    ContinuousOn (fun v => pcPiM ζ μh v h i j) s := by
  have e : ∀ v, pcPiM ζ μh v h i j = wFlow (ζ v) (μh h) h ((ζ (v - h) - ζ v) / h) i j := fun v => by
    rw [pcPiM_eq_wFlow]; simp [pcStepDn, hh0.ne']
  have hf : ContinuousOn (fun v => (ζ v, μh h, (ζ (v - h) - ζ v) / h)) s :=
    hζ0.prodMk (continuousOn_const.prodMk ((hζm.sub hζ0).div_const h))
  have := (wFlow_continuous (h := h) (by rwa [abs_of_pos hh0]) i j).comp_continuousOn hf
  exact this.congr (fun v _ => e v)

/-- The PC model defect row `(g₀, 0)` is continuous in `u` for fixed small `h > 0`. -/
lemma continuousOn_pc_row {L R h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1) {s : Set ℝ}
    (hs : ∀ v ∈ s, L ≤ v - h ∧ v + h ≤ R) {P Q g ζ μh : ℝ → ℝ} (hP : ContinuousOn P (Icc L R))
    (hg : ContinuousOn g (Icc L R)) (hQ : ContinuousOn Q (Icc L R)) (hζ : ContinuousOn ζ (Icc L R)) (k : Fin 2) :
    ContinuousOn (fun v => defectRow (fun s _ => P s) (fun u _ => Q u) (fun u _ => g u) (fun _ _ => 0)
      (pcPiP ζ μh) (pcPiM ζ μh) v h k) s := by
  have shift : ∀ {F : ℝ → ℝ}, ContinuousOn F (Icc L R) → ∀ c : ℝ, |c| ≤ 1 → ContinuousOn (fun v => F (v + c * h)) s :=
    fun hF c hc => hF.comp (continuousOn_id.add continuousOn_const) (fun v hv => by
      have h1 := hs v hv
      have h2 := abs_le.mp hc
      have h3 : c * h ≤ h := by nlinarith [h2.2]
      have h4 : -h ≤ c * h := by nlinarith [h2.1]
      exact ⟨by linarith, by linarith⟩)
  have hζ0 : ContinuousOn ζ s := by simpa using shift hζ 0 (by simp)
  have hζp : ContinuousOn (fun v => ζ (v + h)) s := by simpa using shift hζ 1 (by simp)
  have hζm : ContinuousOn (fun v => ζ (v - h)) s := by simpa [sub_eq_add_neg] using shift hζ (-1) (by simp)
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
      (pcPiP ζ μh) (pcPiM ζ μh) v h k = P (v + h / 2) * (g (v + h) * pcPiP ζ μh v h 0 k) +
        P (v - h / 2) * (g (v - h) * pcPiM ζ μh v h 0 k) - Q v * (g v * (if k = 0 then 1 else 0)) := fun v => by
    fin_cases k <;> simp [defectRow, vrow, rowMul]
  have key : ContinuousOn (fun v => P (v + h / 2) * (g (v + h) * pcPiP ζ μh v h 0 k) +
        P (v - h / 2) * (g (v - h) * pcPiM ζ μh v h 0 k) - Q v * (g v * (if k = 0 then 1 else 0))) s :=
    ((Pp.mul (gp.mul (continuousOn_pcPiP hh0 hh hζ0 hζp 0 k))).add
      (Pm.mul (gm.mul (continuousOn_pcPiM hh0 hh hζ0 hζm 0 k)))).sub (Q0.mul (g0.mul continuousOn_const))
  exact key.congr (fun v _ => e v)

/-! ### Expansions at the base point `U + κ h` -/

section Family

variable {α : Type*} {S : Set α}

/-- **Uniform order-3 `h`-expansion of the PC propagators at the base point `U + κ h`.** -/
theorem pc_props_paf_shift {L R a' b' B : ℝ} (hL : L < a') (hR : b' < R) (hB : 0 ≤ B)
    (ζ μh : α → ℝ → ℝ) (U : α → ℝ) (κ : ℝ)
    (hζ : ∀ a ∈ S, BSB (Icc L R) 4 B (ζ a)) (hμ : PAF S 3 μh) (hU : ∀ a ∈ S, U a ∈ Icc a' b') :
    (∀ i j : Fin 2, PAF S 3 (fun a h => pcPiP (ζ a) (μh a) (U a + κ * h) h i j)) ∧
    (∀ i j : Fin 2, PAF S 3 (fun a h => pcPiM (ζ a) (μh a) (U a + κ * h) h i j)) := by
  have hZ : PAF S 3 (fun a h => ζ a (U a + κ * h)) :=
    PAF.shift hL hR hB ζ U (fun a ha => (hζ a ha).mono (by norm_num : 3 ≤ 4)) hU κ
  have hup : PAF S 3 (fun a h => pcStepUp (ζ a) (U a + κ * h) h) :=
    (paf_dquot hL hR hB ζ U hζ hU (κ + 1) κ).congr fun a _ h => by
      unfold dquot pcStepUp
      by_cases h0 : h = 0
      · simp [h0]
      · simp only [h0, ite_false]; ring_nf
  have hdn : PAF S 3 (fun a h => pcStepDn (ζ a) (U a + κ * h) h) :=
    (paf_dquot hL hR hB ζ U hζ hU (κ - 1) κ).congr fun a _ h => by
      unfold dquot pcStepDn
      by_cases h0 : h = 0
      · simp [h0]
      · simp only [h0, ite_false]; ring_nf
  exact ⟨fun i j => (weber_flow_paf hZ hμ hup i j).congr fun a _ h =>
      (congrFun (congrFun (pcPiP_eq_wFlow _ _ _ _) i) j).symm,
    fun i j => (weber_flow_paf hZ hμ hdn i j).congr fun a _ h =>
      (congrFun (congrFun (pcPiM_eq_wFlow _ _ _ _) i) j).symm⟩

/-- **Uniform order-3 `h`-expansion of the PC model defect rows `(g₀, 0)` at the base point `U + κ h`.** -/
theorem pc_model_rows_family_shift {L R a' b' B : ℝ} (hL : L < a') (hR : b' < R) (hB : 0 ≤ B) (κ : ℝ)
    (ζ g0 μh : α → ℝ → ℝ) (pp qq : α → ℝ → ℝ → ℝ) (U : α → ℝ)
    (hζ : ∀ a ∈ S, BSB (Icc L R) 4 B (ζ a)) (hg : ∀ a ∈ S, BSB (Icc L R) 3 B (g0 a)) (hμ : PAF S 3 μh)
    (hpp_p : PAF S 3 (fun a h => pp a (U a + κ * h + h / 2) h))
    (hpp_m : PAF S 3 (fun a h => pp a (U a + κ * h - h / 2) h))
    (hqq : PAF S 3 (fun a h => qq a (U a + κ * h) h))
    (hU : ∀ a ∈ S, U a ∈ Icc a' b') (k : Fin 2) :
    PAF S 3 (fun a h => defectRow (pp a) (qq a) (fun u _ => g0 a u) (fun _ _ => 0)
      (pcPiP (ζ a) (μh a)) (pcPiM (ζ a) (μh a)) (U a + κ * h) h k) := by
  obtain ⟨hP, hM⟩ := pc_props_paf_shift hL hR hB ζ μh U κ hζ hμ hU
  have sh : ∀ c : ℝ, PAF S 3 (fun a h => g0 a (U a + c * h)) := fun c => PAF.shift hL hR hB g0 U hg hU c
  have gp : PAF S 3 (fun a h => g0 a (U a + κ * h + h)) := (sh (κ + 1)).congr fun a _ h => by ring_nf
  have gm : PAF S 3 (fun a h => g0 a (U a + κ * h - h)) := (sh (κ - 1)).congr fun a _ h => by ring_nf
  have g0' : PAF S 3 (fun a h => g0 a (U a + κ * h)) := sh κ
  fin_cases k
  · refine (((hpp_p.mul (gp.mul (hP 0 0))).add (hpp_m.mul (gm.mul (hM 0 0)))).sub (hqq.mul g0')).congr
      fun a _ h => by simp [defectRow, vrow, rowMul]
  · refine ((hpp_p.mul (gp.mul (hP 0 1))).add (hpp_m.mul (gm.mul (hM 0 1)))).congr
      fun a _ h => by simp [defectRow, vrow, rowMul]

end Family

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.pcPi_lip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcPi_lip

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.pc_model_rows_family_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pc_model_rows_family_shift

end FormalResearch.JacobiEigenvectors.Charts
