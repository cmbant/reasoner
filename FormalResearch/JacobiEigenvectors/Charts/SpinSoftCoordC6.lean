module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SpinSoftHyp
public import FormalResearch.JacobiEigenvectors.Charts.PCForcing
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordSpin

/-!
# Paper J, M0b (soft half): the premise `SoftPCCoordC6` of the spin chain reduced to one scalar statement

For a family with the spin-chain principal symbols (`IsSpinPrincipal`: `L = 1`, `G_0 = 1`, `B_0 = 0`, so `u_c = 1/2`, `X_s^+ = 1`,
`2 P_0(x) = √(1 - 4 x²)`), the coordinate premise `SoftPCCoordC6 F K η (fun _ => 1/2)` (`Charts/PCForcing.lean`) reduces to a statement about
one function `ζ(α, x)` of two real variables.  Everything about `μ_0` is explicit and proved here: `μ_0(α) = α / 2` for all `α`
(`μ_0'  = 1/2`, `μ_0(0) = 0`, and `π μ_0(α) = ∫_0^1 arccos((1-α)/(2√(u(1-u)))) du` for `0 ≤ α ≤ δ_0` is `spin_action_integral`).

`SpinZetaData η` is the content that is *not* elementary: the Moser coordinate of the spin chain, i.e. the `C^6` family `ζ(α, ·)` with
`2 √(1/4 - x²) · A(ζ²/4 - α/2, ζ') = 1 - α` (`A = weberFlowA`, `A(q, y) = cosh(√q y)` for `q > 0`, `cos(√(-q) y)` for `q < 0`).  It is the scalar
ODE `(ζ²/4 - α/2) ζ'² = Ψ(x, α)`, `F1(Ψ) = (1-α)/√(1-4x²)`, with a turning point of `Ψ` and of `ζ²/4 - α/2` at the same place
(a Moser / Chester-Friedman-Ursell problem; at `α = 0`: `ζ = 2 sgn x √(x artanh 2x + (1/4) log(1 - 4x²))`).
There is no closed form for `α ≠ 0`: the equivalent area equation is `μ_0 (φ + sin φ cos φ) = Λ(x, α)` with `ζ = 2 √μ_0 sin φ` (`Λ` an elementary
integral of `arccos`), a transcendental relation.  `softPCCoordC6_of_spinZeta` proves that this single statement implies `SoftPCCoordC6`.

`ζ` is only constrained on `|x| ≤ 2η + ε`; outside, the data uses its clamp `ζ(α, clamp x)`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

/-- **The scalar Moser coordinate of the spin chain** (module docstring): constants and a `C^6` jet family `ζ(α, ·)` on the thickened collar
`[-(2η+ε), 2η+ε]`, `|α| ≤ δ_0`, with the dispersion identity on `|x| ≤ 2η`.  `μ_0 = α/2`. -/
structure SpinZetaData (η : ℝ) where
  δ0 : ℝ
  dm : ℝ
  dp : ℝ
  cZ : ℝ
  cz1 : ℝ
  cT : ℝ
  ε : ℝ
  zeta : ℝ → ℝ → ℝ
  hδ0 : 0 < δ0
  hδ0_half : δ0 ≤ 1 / 2
  hdm : 0 < dm
  hdmp : dm ≤ dp
  hcZ : 0 < cZ
  hcz1 : 0 < cz1
  hcT : 0 < cT
  hε : 0 < ε
  hεη : 2 * η + ε < 1 / 2
  hsmall : cZ ^ 2 * δ0 ≤ 1 / 4
  zeta_deriv : ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η → dm ≤ deriv (zeta α) x ∧ deriv (zeta α) x ≤ dp
  zeta_zero : ∀ α, |α| ≤ δ0 → |zeta α 0| ≤ cZ * |α|
  zeta_far : ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η + ε → η / 4 ≤ |x| → 4 * max (α / 2) 0 + cz1 ≤ zeta α x ^ 2
  zeta_sign : ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η + ε → η / 4 ≤ |x| → (x < 0 → zeta α x ≤ 0) ∧ (0 < x → 0 ≤ zeta α x)
  zeta_T : ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η → 1 - 4 * x ^ 2 - (1 - α) ^ 2 ≤ 0 →
    cT * (-(1 - 4 * x ^ 2 - (1 - α) ^ 2)) ≤ zeta α x ^ 2 / 4 - α / 2
  zeta_jet : JetFam (Icc (-δ0) δ0) (Icc (-(2 * η + ε)) (2 * η + ε)) 6 zeta
  disp : ∀ α ∈ Icc (-δ0) δ0, ∀ x ∈ Icc (-2 * η) (2 * η),
    2 * Real.sqrt (1 / 4 - x ^ 2) * weberFlowA (zeta α x ^ 2 / 4 - α / 2) (deriv (zeta α) x) = 1 - α

/-- Re-indexing a `JetFam` along a parameter map. -/
lemma JetFam.comp_param {Q Q' : Type*} [TopologicalSpace Q] [TopologicalSpace Q'] {S : Set Q} {S' : Set Q'} {J : Set ℝ} {k : ℕ}
    {φ : Q → ℝ → ℝ} (h : JetFam S J k φ) (g : Q' → Q) (hg : ContinuousOn g S') (hmap : MapsTo g S' S) :
    JetFam S' J k (fun p => φ (g p)) := by
  refine ⟨fun p hp => h.1 (g p) (hmap hp), fun j hj => ?_⟩
  have hc : ContinuousOn (fun w : Q' × ℝ => (g w.1, w.2)) (S' ×ˢ J) :=
    (hg.comp continuousOn_fst (fun (w : Q' × ℝ) (hw : w ∈ S' ×ˢ J) => hw.1)).prodMk continuousOn_snd
  exact (h.2 j hj).comp hc (fun w hw => ⟨hmap hw.1, hw.2⟩)

variable {Par : Type*} [TopologicalSpace Par]

/-- Clamp to `[-b, b]`. -/
def clampB (b x : ℝ) : ℝ := max (-b) (min b x)

lemma clampB_abs_le {b : ℝ} (hb : 0 < b) (x : ℝ) : |clampB b x| ≤ b := by
  unfold clampB; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clampB_of_abs_le {b x : ℝ} (h : |x| ≤ b) : clampB b x = x := by
  have h1 := abs_le.mp h
  unfold clampB; rw [min_eq_right h1.2, max_eq_right h1.1]

lemma clampB_neg {b x : ℝ} (hb : 0 < b) (hx : x < 0) : clampB b x < 0 := by
  unfold clampB; exact max_lt (by linarith) ((min_le_right _ _).trans_lt hx)

lemma clampB_pos {b x : ℝ} (hb : 0 < b) (hx : 0 < x) : 0 < clampB b x := by
  unfold clampB; exact lt_max_of_lt_right (lt_min hb hx)

lemma le_abs_clampB {b m x : ℝ} (hb : 0 < b) (hm : m ≤ b) (h : m ≤ |x|) : m ≤ |clampB b x| := by
  by_cases hx : |x| ≤ b
  · rw [clampB_of_abs_le hx]; exact h
  · rw [not_le] at hx
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx
      have : clampB b x = b := by unfold clampB; rw [min_eq_left hx.le, max_eq_right (by linarith)]
      rw [this, abs_of_pos hb]; exact hm
    · rw [abs_of_neg h0] at hx
      have : clampB b x = -b := by unfold clampB; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [this, abs_neg, abs_of_pos hb]; exact hm

lemma deriv_clampB {b : ℝ} (f : ℝ → ℝ) {x : ℝ} (hx : |x| < b) :
    deriv (fun y => f (clampB b y)) x = deriv f x := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have hopen : IsOpen {y : ℝ | |y| < b} := isOpen_lt continuous_abs continuous_const
  filter_upwards [hopen.mem_nhds hx] with y hy
  simp only [clampB_of_abs_le (le_of_lt (show |y| < b from hy))]

/-- **`SoftPCCoordC6` of the spin chain from the scalar Moser coordinate** (module docstring).  Premises: a family with the spin-chain principal
symbols (`IsSpinPrincipal`, e.g. `spinFamily`, `spinFrozen`), any `K`, and `SpinZetaData η`. -/
theorem softPCCoordC6_of_spinZeta {F : SymbolFamily Par} (hF : IsSpinPrincipal F) (K : Set Par) {η : ℝ} (hη : 0 < η)
    (D : SpinZetaData η) : SoftPCCoordC6 F K η (fun _ => 1 / 2) := by
  set b : ℝ := 2 * η + D.ε with hbdef
  have hb : 0 < b := by have := D.hε; linarith
  have hηb : η / 4 ≤ b := by have := D.hε; linarith
  have hbη : 2 * η < b := by have := D.hε; linarith
  have hbhalf : b < 1 / 2 := D.hεη
  have hα2 : ∀ α : ℝ, |α| ≤ D.δ0 → |α| ≤ 1 / 2 := fun α h => h.trans D.hδ0_half
  have hT : ∀ (μ : Par) (α x : ℝ), Tfun F.L (F.G 0 μ) (F.B 0 μ) (F.bandHi μ - α) (1 / 2 + x) = 1 - 4 * x ^ 2 - (1 - α) ^ 2 := by
    intro μ α x
    unfold Tfun
    rw [hF.E0, hF.bandHi, hF.B0_eq]; ring
  refine ⟨{ δ0 := D.δ0, dm := D.dm, dp := D.dp, cZ := D.cZ, Cmu := 1 / 2, cz1 := D.cz1, cmu0 := 1 / 2, Cmu0 := 1 / 2, cT := D.cT,
            ε := D.ε, zeta := fun _ α x => D.zeta α (clampB b x), mu0 := fun _ α => α / 2,
            hδ0 := D.hδ0, hdm := D.hdm, hdmp := D.hdmp, hcZ := D.hcZ, hCmu := by norm_num, hcz1 := D.hcz1,
            hcmu0 := by norm_num, hCmu0 := le_rfl, hcT := D.hcT, hε := D.hε, delta0_small := ?_, uc_eps := ?_,
            zeta_deriv := ?_, zeta_alpha := ?_, mu0_bd := ?_, zeta_far := ?_, zeta_far_out := ?_, zeta_sign_out := ?_,
            mu0_zero := ?_, mu0_deriv := ?_, mu0_slope := ?_, mu0_S0 := ?_, zeta_T := ?_, zeta_jet := ?_, mu0_cont := ?_,
            disp := ?_ }⟩
  · nlinarith only [D.hsmall]
  · intro μ _
    rw [hF.L_eq]; constructor <;> nlinarith only [hbdef, hbhalf]
  · intro μ _ α hα x hx
    have hx' : |x| < b := lt_of_le_of_lt hx hbη
    show D.dm ≤ deriv (fun y => D.zeta α (clampB b y)) x ∧ deriv (fun y => D.zeta α (clampB b y)) x ≤ D.dp
    rw [deriv_clampB (D.zeta α) hx']
    exact D.zeta_deriv α hα x hx
  · intro μ _ α hα
    show |D.zeta α (clampB b 0)| ≤ D.cZ * |α|
    rw [clampB_of_abs_le (by simpa using hb.le)]
    exact D.zeta_zero α hα
  · intro μ _ α hα
    show |α / 2| ≤ 1 / 2
    rw [abs_div, abs_two]; linarith [hα2 α hα]
  · intro μ _ α hα x hx hfar
    show 4 * max (α / 2) 0 + D.cz1 ≤ D.zeta α (clampB b x) ^ 2
    rw [clampB_of_abs_le (hx.trans hbη.le)]
    exact D.zeta_far α hα x (hx.trans hbη.le) hfar
  · intro μ _ α hα x hx _ _
    show 4 * max (α / 2) 0 + D.cz1 ≤ D.zeta α (clampB b x) ^ 2
    have h1 : η / 4 ≤ |x| := by linarith
    exact D.zeta_far α hα _ (clampB_abs_le hb x) (le_abs_clampB hb hηb h1)
  · intro μ _ α hα x hx _ _
    show (x < 0 → D.zeta α (clampB b x) ≤ 0) ∧ (0 < x → 0 ≤ D.zeta α (clampB b x))
    have hc := clampB_abs_le hb x
    have hcf := le_abs_clampB hb hηb hx
    exact ⟨fun h => (D.zeta_sign α hα _ hc hcf).1 (clampB_neg hb h), fun h => (D.zeta_sign α hα _ hc hcf).2 (clampB_pos hb h)⟩
  · intro μ _; show (0 : ℝ) / 2 = 0; simp
  · intro μ _
    have hd : deriv (fun α : ℝ => α / 2) = fun _ => (1 / 2 : ℝ) := by
      funext α; simp [deriv_div_const]
    refine ⟨?_, ?_⟩
    · exact (contDiff_id.div_const 2)
    · rw [hd]; norm_num
  · intro μ _ α _
    have hd : deriv (fun α : ℝ => α / 2) α = 1 / 2 := by simp [deriv_div_const]
    rw [hd]; exact ⟨le_rfl, le_rfl⟩
  · intro μ _ X hX hXδ
    rw [hF.bandHi] at hX hXδ ⊢
    show Real.pi * ((1 - X) / 2) = _
    have hX0 : 0 < X := by linarith [D.hδ0_half]
    have hint : (fun u : ℝ => Real.arccos ((X - F.B 0 μ u) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) u)))) =
        fun u => Real.arccos (X / (2 * Real.sqrt (u * (1 - u)))) := by
      funext u; rw [hF.E0, hF.B0_eq]; simp
    rw [hint, hF.L_eq, spin_action_integral hX0 hX]; ring
  · intro μ _ α hα x hx _ _ hTle
    have hx2 : |x| ≤ 2 * η := hx
    have hTeq := hT μ α x
    show D.cT * -(Tfun F.L (F.G 0 μ) (F.B 0 μ) (F.bandHi μ - α) (1 / 2 + x)) ≤ D.zeta α (clampB b x) ^ 2 / 4 - α / 2
    rw [hTeq, clampB_of_abs_le (hx2.trans hbη.le)]
    rw [hTeq] at hTle
    exact D.zeta_T α hα x hx2 hTle
  · have hI : Icc (-2 * η - D.ε) (2 * η + D.ε) = Icc (-b) b := by
      rw [hbdef, show -2 * η - D.ε = -(2 * η + D.ε) by ring]
    rw [hI]
    have h0 := D.zeta_jet.comp_param (fun p : Par × ℝ => p.2) (S' := K ×ˢ Icc (-D.δ0) D.δ0) continuousOn_snd
      (fun p hp => hp.2)
    refine h0.congr (fun p hp x hx => ?_)
    show D.zeta p.2 x = D.zeta p.2 (clampB b x)
    rw [clampB_of_abs_le (abs_le.mpr hx)]
  · exact (continuousOn_snd.div_const 2)
  · intro μ _ α hα x hx
    have hx2 : |x| ≤ 2 * η := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hx' : |x| < b := lt_of_le_of_lt hx2 hbη
    unfold pcLanger0 pcP0
    show 2 * Real.sqrt (E0 F.L (F.G 0 μ) (1 / 2 + x)) *
        weberFlowA (D.zeta α (clampB b x) ^ 2 / 4 - α / 2) (deriv (fun y => D.zeta α (clampB b y)) x) =
        F.bandHi μ - α - F.B 0 μ (1 / 2 + x)
    rw [deriv_clampB (D.zeta α) hx', clampB_of_abs_le (hx2.trans hbη.le), hF.E0, hF.bandHi, hF.B0_eq]
    have hsq : (1 / 2 + x) * (1 - (1 / 2 + x)) = 1 / 4 - x ^ 2 := by ring
    rw [hsq]
    have := D.disp α hα x hx
    simp only [sub_zero] at *
    linarith [this]

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.softPCCoordC6_of_spinZeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms softPCCoordC6_of_spinZeta

end FormalResearch.JacobiEigenvectors.Charts
