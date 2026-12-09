module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrectorFam
public import FormalResearch.JacobiEigenvectors.Charts.WeberLadder
public import FormalResearch.JacobiEigenvectors.Engine.CorrectorLocal
public import FormalResearch.JacobiEigenvectors.Engine.CorrectorUniform

/-!
# Paper J, Phase III P4: the corrector theorem at `K = 0`, `m = 1` for the model Weber chain

Source: `engine.tex` `thm:eng-corr`, `charts.tex` `thm:cha-I`, `lem:cha-L`.

For a coordinate `Y` and a model symbol `P₀` (both smooth on a thickening `[-2η, c + 2η]` of the block `[0, c]`) with
`V₀ > 0` on `[-η, c + η]`, set `g₀ = √(1/V₀)` and `qq₀ = P₀ · weberLanger0` (`weberG0`, `weberQQ0`).  `weber_K0_engine`
builds `LocalCorrSetting 0` (`weber_symbolExpOn`, `weber_adj_Pi`, the Langer condition by definition of `qq₀`) and
`LocalCorrectors 0` (`row (g₀, 0)`: the transport and flux equations are vacuous at `K = 0`), and reads off, from
`localized_eng_corr` and `PInvOn_all`, the order-`1` defect `O(h²)` of both rows and the Casoratian
`F_cas = c₀ + O(h²)`, `c₀ = 1`, for the model chain `(P₀, qq₀, g₀, 0)` with the propagators `Π_± = weberPiP/weberPiM Y`.
The constants here depend on the datum; their uniformity in `(μ, X)` is `BulkWeberCorrector.lean`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Finset
open FormalResearch.JacobiEigenvectors.Engine

/-- The leading corrector `g₀ = √(c₀ / V₀)` with `c₀ = 1`. -/
def weberG0 (pp0 Y : ℝ → ℝ) (u : ℝ) : ℝ := Real.sqrt (1 / V0fun (fun s _ => pp0 s) (weberPiM Y) u)

/-- The Langer symbol `qq₀ = P₀ · weberLanger0 (Y, Y', u)` (`= pp₀ (Π₊₁₁ + Π₋₁₁)(·, 0)`). -/
def weberQQ0 (pp0 Y : ℝ → ℝ) (u : ℝ) : ℝ := pp0 u * weberLanger0 (Y u) (deriv Y u) u

lemma Ahat_one (g : ℕ → ℝ → ℝ) : Ahat g 1 = fun u _ => g 0 u := by
  funext u h
  simp [Ahat, Aans]

lemma Bhat_one (b : ℕ → ℝ → ℝ) : Bhat b 1 = fun _ _ => 0 := by
  funext u h
  simp [Bhat, Bans]

/-- **`LocalCorrSetting 0` and `LocalCorrectors 0` for the model Weber chain.** -/
theorem weber_K0_setting {Y pp0 : ℝ → ℝ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hY : ∀ u ∈ Icc (-(2 * η)) (c + 2 * η), ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) Y u)
    (hP : ∀ u ∈ Icc (-(2 * η)) (c + 2 * η), ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) pp0 u)
    (hV : ∀ u ∈ Icc (-(2 * η)) (c + 2 * η), 0 < V0fun (fun s _ => pp0 s) (weberPiM Y) u) :
    LocalCorrSetting 0 0 c η (fun s _ => pp0 s) (fun u _ => weberQQ0 pp0 Y u) (weberPiP Y) (weberPiM Y) ∧
    LocalCorrectors 0 0 c η (fun s _ => pp0 s) (weberPiP Y) (weberPiM Y) (fun u _ => weberQQ0 pp0 Y u)
      (fun _ => weberG0 pp0 Y) (fun _ _ => 0) (fun _ => 1) := by
  have hIc : IsCompact (Icc (-(2 * η)) (c + 2 * η)) := isCompact_Icc
  have hsub : ∀ u ∈ Icc (0 - η) (c + η), u ∈ Icc (-(2 * η)) (c + 2 * η) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hsub' : Icc (0 - η) (c + η) ⊆ Icc (-(2 * η)) (c + 2 * η) := hsub
  have hBY := bsmoothOn_of_contDiffAt (N := 4) hIc hY
  have hBP := bsmoothOn_of_contDiffAt (N := 3) hIc hP
  have hS : LocalCorrSetting 0 0 c η (fun s _ => pp0 s) (fun u _ => weberQQ0 pp0 Y u) (weberPiP Y) (weberPiM Y) := by
    refine
      { ha := hc.le
        hη := hη
        par_Pi := (weber_symplecticLadder Y (pp := fun s _ => pp0 s) (qq := fun u _ => weberQQ0 pp0 Y u)).par_Pi
        adj_Pi := weber_adj_Pi Y
        pp_even := fun _ _ => rfl
        qq_even := fun _ _ => rfl
        exp := ?_
        langer := ?_
        M0_smooth := ?_ }
    · have hq : BSmoothOn (Icc (0 - η) (c + η)) 0 (weberQQ0 pp0 Y) := by
        refine bsmoothOn_of_contDiffAt (N := 0) isCompact_Icc fun u hu => ?_
        have hu' := hsub u hu
        exact (hP u hu').of_le (by exact_mod_cast (by norm_num : 0 ≤ 3)) |>.mul
          (weberLanger0_contDiffAt (n := 0) ((hY u hu').of_le (by exact_mod_cast (by norm_num : 1 ≤ 4))))
      exact weber_symbolExpOn (L := -(2 * η)) (R := c + 2 * η) (by linarith) (by linarith) hBY hBP hq
    · intro u hu
      simp only [weberQQ0, weberPiP_add_weberPiM_zero]
    · exact weber_M0_bsmoothOn isCompact_Icc
        (fun u hu => (hY u (hsub u hu)).of_le (by exact_mod_cast (by norm_num : 3 ≤ 4)))
        (fun u hu => (hP u (hsub u hu)).of_le (by exact_mod_cast (by norm_num : 2 ≤ 3)))
  refine ⟨hS, ?_⟩
  refine
    { g0 := fun u _ => rfl
      c0_sign := fun u hu => by simpa using hV u (hsub u hu)
      g0_pos := ?_
      g_reg := fun i hi => ?_
      b_reg := fun i h1 h2 => absurd h2 (by omega)
      transport := fun k h1 h2 => absurd h2 (by omega)
      flux := fun k h1 h2 => absurd h2 (by omega) }
  · -- a positive lower bound on the compact interval, by continuity
    have hcont : ContinuousOn (weberG0 pp0 Y) (Icc (0 - η) (c + η)) := by
      intro u hu
      have hu' := hsub u hu
      have hV3 : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (V0fun (fun s _ => pp0 s) (weberPiM Y)) u :=
        V0fun_contDiffAt (n := 3) (pp := fun s _ => pp0 s) (hY u hu') (hP u hu')
      have hne := (hV u hu').ne'
      exact ((contDiffAt_const.div hV3 hne).sqrt (one_div_ne_zero hne)).continuousAt.continuousWithinAt
    obtain ⟨u0, hu0, hmin⟩ := isCompact_Icc.exists_isMinOn (⟨0, by constructor <;> linarith⟩ :
      (Icc (0 - η) (c + η)).Nonempty) hcont
    refine ⟨weberG0 pp0 Y u0, ?_, fun u hu => hmin hu⟩
    have := hV u0 (hsub u0 hu0)
    exact Real.sqrt_pos.mpr (one_div_pos.mpr this)
  · have hi0 : i = 0 := by omega
    subst hi0
    refine weber_g0_bsmoothOn (I := Icc (0 - η) (c + η)) (pp := fun s _ => pp0 s) (Y := Y) isCompact_Icc 1
      (fun u hu => hY u (hsub u hu)) (fun u hu => hP u (hsub u hu)) (fun u hu => ?_)
    simpa using hV u (hsub u hu)

lemma Aans_one (g : ℕ → ℝ → ℝ) : Aans g 1 = fun u _ => g 0 u := by
  funext u h
  simp [Aans]

lemma Bans_zero (b : ℕ → ℝ → ℝ) : Bans b 0 = fun _ _ => 0 := by
  funext u h
  simp [Bans]

/-- **Order-`1` defect and Casoratian of the model Weber chain** (`thm:eng-corr` at `K = 0`, `m = 1`, `PInvOn_all` at `j = 0`):
both rows of the defect are `O(h²)` uniformly on `[0, c]`, and `F_cas = 1 + O(h²)` uniformly on `[-η/2, c + η/2]`.
Constants depend on the datum (uniformity in the parameters is `BulkWeberCorrector.lean`). -/
theorem weber_K0_engine {Y pp0 : ℝ → ℝ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hY : ∀ u ∈ Icc (-(2 * η)) (c + 2 * η), ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) Y u)
    (hP : ∀ u ∈ Icc (-(2 * η)) (c + 2 * η), ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) pp0 u)
    (hV : ∀ u ∈ Icc (-(2 * η)) (c + 2 * η), 0 < V0fun (fun s _ => pp0 s) (weberPiM Y) u) :
    (∀ k : Fin 2, ∃ C δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc 0 c, ∀ h : ℝ, |h| < δ →
      |defectRow (fun s _ => pp0 s) (fun u _ => weberQQ0 pp0 Y u) (fun u _ => weberG0 pp0 Y u) (fun _ _ => 0)
        (weberPiP Y) (weberPiM Y) u h k| ≤ C * |h| ^ 2) ∧
    (∃ C δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (-(η / 2)) (c + η / 2), ∀ h : ℝ, |h| < δ →
      |Fcas (fun s _ => pp0 s) (fun u _ => weberG0 pp0 Y u) (fun _ _ => 0) (weberPiM Y) s h - 1| ≤ C * |h| ^ 2) := by
  obtain ⟨S, C⟩ := weber_K0_setting hc hη hY hP hV
  refine ⟨fun k => ?_, ?_⟩
  · have := localized_defect_UOOn S C (m := 1) le_rfl (by norm_num) k
    rw [Ahat_one, Bhat_one] at this
    obtain ⟨C0, δ, hδ, H⟩ := this
    exact ⟨C0, δ, hδ, fun u hu h hh => by simpa using H u hu h hh⟩
  · have := (PInvOn_all S C 0 le_rfl).2.2
    obtain ⟨C0, δ, hδ, H⟩ := this
    refine ⟨C0, δ, hδ, fun s hs h hh => ?_⟩
    have := H s (by constructor <;> linarith [hs.1, hs.2]) h hh
    simpa [FF, Pc, Aans_one, Bans_zero] using this

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weber_K0_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weber_K0_engine

end FormalResearch.JacobiEigenvectors.Charts
