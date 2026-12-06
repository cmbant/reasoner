module

public import FormalResearch.SignUncertainty.HeadlineDefs
import all FormalResearch.SignUncertainty.CeHbLift

/-!
# `thm:ce-hb-lift` with strict shell signs (Paper I; `ce_radius.tex`, `cor:ce-schwartz-shells` (2))

Source: `CFT/sign_uncertainty/paper/ce_hb_lift.tex` (`thm:ce-hb-lift`, strict signs at the prescribed shells) and
`ce_radius.tex` (`cor:ce-schwartz-shells`: "the canonical bounded-remainder lift `thm:ce-hb-lift` uses strict signs
on `X`").

* `IsShellStrictAdmissible D r d R h`, `ceShellStrictRadiusSet D r d`: the prescribed-shell Cohn-Elkies class of
  `Radii.lean` with `h < 0` (instead of `h ≤ 0`) at the shells `‖x‖²/2 = shellSite t (r t) d`.
* `CeHbLiftStrict D`: the statement of `CeHbLift D` (`HeadlineDefs.lean`) with `R ∈ ceShellStrictRadiusSet D r d`.
* `ce_hb_lift_strict_proved D : CeHbLiftStrict D` (proved, unconditional).  It is `ce_hb_lift_proved` with its last
  stanza unweakened; the private lemmas of `CeHbLift.lean` are used through `import all`.  At the next rebuild
  of `CeHbLift.lean` the weak theorem should be re-derived from this one (`ceShellStrictRadiusSet ⊆ ceShellRadiusSet`,
  `CeHbLiftStrict.toWeak`) and the copy of the proof deleted.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Complex
open scoped Real BigOperators

namespace FormalResearch.SignUncertainty

open FormalResearch.CohnElkies FormalResearch.Special

/-- The prescribed-shell Cohn-Elkies class with strict signs: as `IsShellAdmissible`, but `h < 0` at the shells
`‖x‖²/2 = shellSite t (r t) d`, `t ∈ D.S`, `t ≠ D.tm`. -/
structure IsShellStrictAdmissible (D : ShellHBData) (r : ℝ → ℕ → ℝ) (d : ℕ) (R : ℝ) (h : Euc d → ℝ) : Prop
    extends IsContinuousL1CEAdmissible d R h where
  radial : ∀ x y : Euc d, ‖x‖ = ‖y‖ → h x = h y
  shells_strict : ∀ t ∈ D.S, t ≠ D.tm → ∀ x : Euc d, ‖x‖ ^ 2 / 2 = shellSite t (r t) d → h x < 0

/-- A strict-shell admissible pair is a (weak-shell) admissible pair. -/
theorem IsShellStrictAdmissible.toWeak {D : ShellHBData} {r : ℝ → ℕ → ℝ} {d : ℕ} {R : ℝ} {h : Euc d → ℝ}
    (H : IsShellStrictAdmissible D r d R h) : IsShellAdmissible D r d R h :=
  ⟨H.toIsContinuousL1CEAdmissible, H.radial, fun t ht htm x hx => (H.shells_strict t ht htm x hx).le⟩

/-- The admissible radii of the strict-shell problem. -/
def ceShellStrictRadiusSet (D : ShellHBData) (r : ℝ → ℕ → ℝ) (d : ℕ) : Set ℝ :=
  {R : ℝ | ∃ h : Euc d → ℝ, IsShellStrictAdmissible D r d R h}

theorem ceShellStrictRadiusSet_subset (D : ShellHBData) (r : ℝ → ℕ → ℝ) (d : ℕ) :
    ceShellStrictRadiusSet D r d ⊆ ceShellRadiusSet D r d :=
  fun _ ⟨h, H⟩ => ⟨h, H.toWeak⟩

/-- `thm:ce-hb-lift` with strict shell signs: the statement of `CeHbLift D` with the radius in
`ceShellStrictRadiusSet D r d`, i.e. `h < 0` at every prescribed shell. -/
def CeHbLiftStrict (D : ShellHBData) : Prop :=
  (∀ y : ℝ, 0 < y → 0 ≤ airyLaplace (fun u => -(D.G (u : ℂ)).re) y) →
    ∀ R_off : ℝ, 0 ≤ R_off → ∃ (K₀ : ℝ) (d₀ : ℕ), ∀ d : ℕ, d₀ ≤ d →
      ∀ r : ℝ → ℕ → ℝ, (∀ t d', |r t d'| ≤ R_off) →
        ∃ (R : ℝ), R ∈ ceShellStrictRadiusSet D r d ∧
          R ^ 2 / 2 ≤ (d : ℝ) / (2 * π ^ 2) - (D.tm / hankelBeta1) * ((d : ℝ) / 2) ^ (1 / 3 : ℝ) + K₀

/-- **Theorem `thm:ce-hb-lift`, strict shell signs** (`ce_hb_lift.tex`; `ce_radius.tex`, `cor:ce-schwartz-shells`
(2)): unconditional proof of `CeHbLiftStrict D` for every `D : ShellHBData`. The proof is that of `ce_hb_lift_proved`
(`CeHbLift.lean`, imported `all` for its private dual-system lemmas), whose last stanza already has the strict
inequality `h < 0` at the shells before weakening it. -/
theorem ce_hb_lift_strict_proved (D : ShellHBData) : CeHbLiftStrict D := by
  intro hL R_off hR
  obtain ⟨sys⟩ := ce_hb_dual_system_exists D hL
  obtain ⟨K_o6, hKo6, htail_of_K⟩ := ceHb_tail_pos_exists sys
  obtain ⟨K_win, hKwin, hwin_of_K⟩ := ceHb_window_pos_exists sys hR
  let K : ℝ := max sys.K_post (max K_o6 K_win)
  have hK_post : sys.K_post ≤ K := le_max_left _ _
  have hK_o6 : K_o6 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK_win : K_win ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K₀_tail, c_tail, hK₀t, hct_2k, hct_8K, hct_δ, hct_η, htail_pos⟩ := htail_of_K hK_o6
  obtain ⟨c_win, hcw_32k, hcw_8K, hcw_δ, hcw_η, hwin_pos⟩ := hwin_of_K hK_win
  let c_req : ℝ := max (sys.c_min K) (max c_tail c_win)
  let K₀ : ℝ := max K₀_tail 1
  let d₀ : ℕ := max (⌈2 * c_req⌉₊ + 2) (⌈2 * Real.pi ^ 2 * (|K₀| + 1)⌉₊ + 2)
  refine ⟨K₀, d₀, fun d hd r hr => ?_⟩
  let c : ℝ := (d : ℝ) / 2
  have hc_ge : c_req ≤ c := by
    have hd_r : 2 * c_req ≤ (d : ℝ) := by
      have hceil : 2 * c_req ≤ (⌈2 * c_req⌉₊ : ℝ) := Nat.le_ceil _
      have hdd : (⌈2 * c_req⌉₊ : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans (Nat.le_add_right _ 2) (le_trans (le_max_left _ _) hd)
      linarith
    dsimp [c]; linarith
  have hc_min : sys.c_min K ≤ c := (le_max_left _ _).trans hc_ge
  have hc_tail : c_tail ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc_ge)
  have hc_win : c_win ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc_ge)
  have hc0 : 0 < c := by linarith [sys.hc_min_2k hK_post]
  have hd2 : 2 ≤ d := le_trans (le_trans (by omega : 2 ≤ ⌈2 * c_req⌉₊ + 2) (le_max_left _ _)) hd
  let n : ℕ := d - 1
  have hn : 1 ≤ n := by omega
  have hnd : n + 1 = d := by omega
  have hc_eq : ((n : ℝ) + 1) / 2 = c := by
    have : ((n + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hnd
    push_cast at this; dsimp [c]; linarith
  have hc12 : 1 / 2 < c := by linarith [sys.hc_min_2k hK_post]
  let G : ℝ → ℝ := fun Δ => (sys.fp K c Δ + sys.fm K c Δ) / 2
  let T : ℝ := (d : ℝ) / (2 * π ^ 2) - (D.tm / hankelBeta1) * ((d : ℝ) / 2) ^ (1 / 3 : ℝ) + K₀
  have hT_pos : 0 < T := by
    have hK₀1 : 1 ≤ K₀ := le_max_right _ _
    have htm_nn : 0 ≤ -(D.tm / hankelBeta1) * ((d : ℝ) / 2) ^ (1 / 3 : ℝ) := by
      have htm_neg : D.tm < 0 := lt_of_le_of_lt D.tm_le_airyZero_one (by linarith [airyZero_one.2])
      have hdiv_nn : 0 ≤ -(D.tm / hankelBeta1) :=
        neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg htm_neg.le hankelBeta1_pos.le)
      exact mul_nonneg hdiv_nn (Real.rpow_nonneg hc0.le _)
    have hd_pos : 0 < (d : ℝ) / (2 * π ^ 2) := by positivity
    dsimp [T]; linarith
  have hG_tail : ∀ Δ : ℝ, T ≤ Δ → G Δ ≤ 0 := by
    intro Δ hΔ
    have hT' : c / π ^ 2 - (D.tm / hankelBeta1) * c ^ (1 / 3 : ℝ) + K₀_tail ≤ Δ := by
      have h1 : K₀_tail ≤ K₀ := le_max_left _ _
      have h2 : (d : ℝ) / (2 * π ^ 2) = c / π ^ 2 := by dsimp [c]; ring
      dsimp [T] at hΔ; linarith
    have hΔ0 : 0 < Δ := lt_of_lt_of_le hT_pos hΔ
    have hξ0 : 0 < Δ / c := div_pos hΔ0 hc0
    have hphys := congrArg Complex.re (sys.hphys_neg_eq hK_post hc_min hξ0)
    rw [Complex.ofReal_re] at hphys
    have hpos := htail_pos hc_tail hT'
    rw [← hphys] at hpos
    have hpre : 0 < c ^ (1 / 3 : ℝ) * hankelRho0 c (c * (Δ / c)) :=
      mul_pos (Real.rpow_pos_of_pos hc0 _) (hankelRho0_pos hc0 (by positivity))
    have hcξ : c * (Δ / c) = Δ := by field_simp [hc0.ne']
    rw [hcξ] at hpos hpre
    have hneg : 0 < -(sys.fp K c Δ + sys.fm K c Δ) / 2 := pos_of_mul_pos_right hpos hpre.le
    dsimp [G]; linarith
  have hpair := ceHankelPair_of_eigenfns (T := T) hc12 (sys.hp hK_post hc_min) (sys.hm hK_post hc_min)
    (sys.hfm0 hK_post hc_min) (sys.hfp0 hK_post hc_min)
    (fun Δ hΔ => by linarith [sys.hhat_pos hK_post hc_min hΔ])
    (fun Δ hΔ => by linarith [show (sys.fp K c Δ + sys.fm K c Δ) / 2 ≤ 0 from hG_tail Δ hΔ])
  have hL1 := ceAdmissible_of_hankelPair n hn hT_pos hpair.1
    (by simpa [hc_eq] using hpair.2.1) (by simpa [hc_eq] using hpair.2.2.1)
    (by simpa [hc_eq] using hpair.2.2.2.1) hpair.2.2.2.2.1
    (by simpa [hc_eq] using hpair.2.2.2.2.2.1) hpair.2.2.2.2.2.2
  have hL1d : IsContinuousL1CEAdmissible d (√(2 * T)) (fun x : Euc d => G (‖x‖ ^ 2 / 2)) := by
    have hd_eq : n + 1 = d := hnd
    rw [← hd_eq]; exact hL1
  have hsh : IsShellStrictAdmissible D r d (√(2 * T)) (fun x : Euc d => G (‖x‖ ^ 2 / 2)) := by
    refine ⟨hL1d, fun x y hxy => by rw [hxy], fun t htS htm x hx => ?_⟩
    rw [hx]
    have hsite_eq : shellSite t (r t) d = c / π ^ 2 - (t / hankelBeta1) * c ^ (1 / 3 : ℝ) + r t d := by
      dsimp [shellSite, c]; ring
    rw [hsite_eq]
    obtain ⟨hΔ_pos, hpos⟩ := hwin_pos (hc_win.trans (le_rfl)) htS htm (hr t d)
    have hξ0 : 0 < (c / π ^ 2 - (t / hankelBeta1) * c ^ (1 / 3 : ℝ) + r t d) / c := div_pos hΔ_pos hc0
    have hphys := congrArg Complex.re (sys.hphys_neg_eq hK_post hc_min hξ0)
    rw [Complex.ofReal_re] at hphys
    rw [← hphys] at hpos
    set Δ := c / π ^ 2 - (t / hankelBeta1) * c ^ (1 / 3 : ℝ) + r t d
    have hpre : 0 < c ^ (1 / 3 : ℝ) * hankelRho0 c (c * (Δ / c)) :=
      mul_pos (Real.rpow_pos_of_pos hc0 _) (hankelRho0_pos hc0 (by positivity))
    have hcξ : c * (Δ / c) = Δ := by field_simp [hc0.ne']
    rw [hcξ] at hpos hpre
    have hneg : 0 < -(sys.fp K c Δ + sys.fm K c Δ) / 2 := pos_of_mul_pos_right hpos hpre.le
    dsimp [G]; linarith
  refine ⟨√(2 * T), ⟨_, hsh⟩, ?_⟩
  rw [Real.sq_sqrt (by linarith)]
  dsimp [T]; linarith

/-- info: 'FormalResearch.SignUncertainty.ce_hb_lift_strict_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ce_hb_lift_strict_proved

end FormalResearch.SignUncertainty
