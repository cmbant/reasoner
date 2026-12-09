module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.ODEForced

/-!
# Paper J, charts: second-order `h`-expansion of the Weber-type flow at a fixed time

For the family `q_h(s) = α + a h s β + h² s²/4` (`α = a₀ + a₁ h + a₂ h² + ρ`, `β = b₀ + b₁ h + ρ_β`,
`ρ = O(h³)`, `ρ_β = O(h²)`) this file proves that the solution of `y'' = q_h y` differs from
`u₀ + h u₁ + h² u₂` by `O(|h|³)`, uniformly in `|s| ≤ S` and in all parameters bounded by `M`, `K`.
Here `u₀, u₁, u₂` are the solutions of the successive forced equations (`FlowSol`), which exist with
bounds depending on `M, S` only (`exists_flow_sol`).  The proof is the a-posteriori Grönwall argument:
the remainder `E = y - Σ hᵏ uₖ` solves `E'' = q_h E + G` with `G = O(h³)` (`flow_expansion_bound`).

This is the parameter-dependence input of `weber_symbolExpOn` (the fundamental solution of the Weber
ODE depends on `h` to order three); `odeFund` itself is only an existence statement.
-/

@[expose] public section

noncomputable section

open Set

namespace FormalResearch.JacobiEigenvectors.Charts

/-- The successive coefficient solutions: `u₀'' = a₀ u₀` with data `(d₀, d₁)`, and the forced equations
`uₖ'' = a₀ uₖ + (lower terms)` with zero data. -/
def FlowSol (a0 a1 a2 b0 b1 d0 d1 : ℝ) (u0 u0' u1 u1' u2 u2' : ℝ → ℝ) : Prop :=
  ForcedODE (fun _ => a0) (fun _ => 0) u0 u0' ∧ u0 0 = d0 ∧ u0' 0 = d1 ∧
  ForcedODE (fun _ => a0) (fun s => (a1 + b0 * s) * u0 s) u1 u1' ∧ u1 0 = 0 ∧ u1' 0 = 0 ∧
  ForcedODE (fun _ => a0) (fun s => (a1 + b0 * s) * u1 s + (a2 + b1 * s + s ^ 2 / 4) * u0 s) u2 u2' ∧
    u2 0 = 0 ∧ u2' 0 = 0

lemma gronwallBound_nonneg {δ K ε x : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    0 ≤ gronwallBound δ K ε x := by
  unfold gronwallBound
  split_ifs with h0
  · positivity
  · have hK' : 0 < K := lt_of_le_of_ne hK (Ne.symm h0)
    have : 1 ≤ Real.exp (K * x) := Real.one_le_exp (by positivity)
    have : 0 ≤ Real.exp (K * x) - 1 := by linarith
    positivity

private lemma abs_mul_le' {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) (hA : 0 ≤ A) : |a * c| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hA

lemma bound_q1 {a1 b0 s M S : ℝ} (h1 : |a1| ≤ M) (h3 : |b0| ≤ M) (hs : |s| ≤ S) (hM : 0 ≤ M) :
    |a1 + b0 * s| ≤ M * (1 + S) := by
  calc |a1 + b0 * s| ≤ |a1| + |b0 * s| := abs_add_le _ _
    _ ≤ M + M * S := add_le_add h1 (by rw [abs_mul]; exact mul_le_mul h3 hs (abs_nonneg _) hM)
    _ = M * (1 + S) := by ring

lemma bound_q2 {a2 b1 s M S : ℝ} (h2 : |a2| ≤ M) (h4 : |b1| ≤ M) (hs : |s| ≤ S) (hM : 0 ≤ M) :
    |a2 + b1 * s + s ^ 2 / 4| ≤ M * (1 + S) + S ^ 2 / 4 := by
  have hs2 : s ^ 2 ≤ S ^ 2 := by
    have := sq_le_sq' (by linarith [abs_le.mp hs]) (abs_le.mp hs).2
    exact this
  calc |a2 + b1 * s + s ^ 2 / 4| ≤ |a2 + b1 * s| + |s ^ 2 / 4| := abs_add_le _ _
    _ ≤ (|a2| + |b1 * s|) + |s ^ 2 / 4| := by gcongr; exact abs_add_le _ _
    _ ≤ (M + M * S) + S ^ 2 / 4 := by
        refine add_le_add (add_le_add h2 ?_) ?_
        · rw [abs_mul]; exact mul_le_mul h4 hs (abs_nonneg _) hM
        · rw [abs_div, abs_pow, sq_abs]; norm_num; linarith
    _ = M * (1 + S) + S ^ 2 / 4 := by ring

/-- Existence of the coefficient solutions with bounds depending on `M, S` only. -/
theorem exists_flow_sol (M S : ℝ) (hM : 0 ≤ M) (hS : 0 ≤ S) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ a0 a1 a2 b0 b1 d0 d1 : ℝ, |a0| ≤ M → |a1| ≤ M → |a2| ≤ M → |b0| ≤ M →
      |b1| ≤ M → |d0| ≤ 1 → |d1| ≤ 1 →
      ∃ u0 u0' u1 u1' u2 u2' : ℝ → ℝ, FlowSol a0 a1 a2 b0 b1 d0 d1 u0 u0' u1 u1' u2 u2' ∧
        ∀ s, |s| ≤ S → |u0 s| ≤ G ∧ |u0' s| ≤ G ∧ |u1 s| ≤ G ∧ |u1' s| ≤ G ∧ |u2 s| ≤ G ∧
          |u2' s| ≤ G := by
  set G0 := gronwallBound 1 (1 + M) 0 S with hG0
  set F1 := M * (1 + S) * G0 with hF1
  set G1 := gronwallBound 0 (1 + M) F1 S with hG1
  set Q2 := M * (1 + S) + S ^ 2 / 4 with hQ2
  set F2 := M * (1 + S) * G1 + Q2 * G0 with hF2
  set G2 := gronwallBound 0 (1 + M) F2 S with hG2
  have hK : 0 ≤ 1 + M := by linarith
  have hG0n : 0 ≤ G0 := gronwallBound_nonneg zero_le_one hK le_rfl hS
  have hF1n : 0 ≤ F1 := by positivity
  have hG1n : 0 ≤ G1 := gronwallBound_nonneg le_rfl hK hF1n hS
  have hQ2n : 0 ≤ Q2 := by positivity
  have hF2n : 0 ≤ F2 := by positivity
  refine ⟨max G0 (max G1 G2), le_max_of_le_left hG0n, ?_⟩
  intro a0 a1 a2 b0 b1 d0 d1 h0 h1 h2 h3 h4 hd0 hd1
  obtain ⟨u0, u0', e0, e0', hu0⟩ := exists_second_order_ode (fun _ => a0) continuous_const 0 d0 d1
  have fu0 : ForcedODE (fun _ => a0) (fun _ => 0) u0 u0' := fun s => ⟨(hu0 s).1, by simpa using (hu0 s).2⟩
  have cu0 := fu0.continuous
  have b0' := ode_bound fu0 (Q := M) (F := 0) (S := S) (d := 1) (fun s _ => h0) (fun s _ => by simp)
    (by rw [e0]; exact hd0) (by rw [e0']; exact hd1) hM le_rfl zero_le_one
  have f1c : Continuous fun s => (a1 + b0 * s) * u0 s :=
    (continuous_const.add (continuous_const.mul continuous_id)).mul cu0
  obtain ⟨u1, u1', e1, e1', fu1⟩ := exists_forced (q := fun _ => a0) continuous_const f1c
  have b1' := ode_bound fu1 (Q := M) (F := F1) (S := S) (d := 0) (fun s _ => h0)
    (fun s hs => by
      have := abs_mul_le' (bound_q1 h1 h3 hs hM) (b0' s hs).1 (by positivity)
      exact this) (by rw [e1]; simp) (by rw [e1']; simp) hM hF1n le_rfl
  have f2c : Continuous fun s => (a1 + b0 * s) * u1 s + (a2 + b1 * s + s ^ 2 / 4) * u0 s :=
    ((continuous_const.add (continuous_const.mul continuous_id)).mul fu1.continuous).add
      ((((continuous_const.add (continuous_const.mul continuous_id))).add
        (continuous_id.pow 2 |>.div_const 4)).mul cu0)
  obtain ⟨u2, u2', e2, e2', fu2⟩ := exists_forced (q := fun _ => a0) continuous_const f2c
  have b2' := ode_bound fu2 (Q := M) (F := F2) (S := S) (d := 0) (fun s _ => h0)
    (fun s hs => by
      have t1 := abs_mul_le' (bound_q1 h1 h3 hs hM) (b1' s hs).1 (by positivity)
      have t2 := abs_mul_le' (bound_q2 h2 h4 hs hM) (b0' s hs).1 (by positivity)
      calc _ ≤ |(a1 + b0 * s) * u1 s| + |(a2 + b1 * s + s ^ 2 / 4) * u0 s| := abs_add_le _ _
        _ ≤ _ := add_le_add t1 t2) (by rw [e2]; simp) (by rw [e2']; simp) hM hF2n le_rfl
  refine ⟨u0, u0', u1, u1', u2, u2', ⟨fu0, e0, e0', fu1, e1, e1', fu2, e2, e2'⟩, fun s hs => ?_⟩
  have c0 := b0' s hs
  have c1 := b1' s hs
  have c2 := b2' s hs
  exact ⟨c0.1.trans (le_max_left _ _), c0.2.trans (le_max_left _ _),
    c1.1.trans ((le_max_left _ _).trans (le_max_right _ _)),
    c1.2.trans ((le_max_left _ _).trans (le_max_right _ _)),
    c2.1.trans ((le_max_right _ _).trans (le_max_right _ _)),
    c2.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private lemma abs_h2s2_le {h s S : ℝ} (hh : |h| ≤ 1) (hs : |s| ≤ S) : |h ^ 2 * s ^ 2 / 4| ≤ S ^ 2 / 4 := by
  have h1 : |h| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg h) hh
  have h2 : |s| ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (abs_nonneg s) hs 2
  have e : |h ^ 2 * s ^ 2 / 4| = |h| ^ 2 * |s| ^ 2 / 4 := by
    rw [abs_div, abs_mul, abs_pow, abs_pow]; norm_num
  rw [e]
  have h3 : 0 ≤ |s| ^ 2 := by positivity
  nlinarith only [h1, h2, h3]

/-- **A-posteriori expansion.**  The solution `y` of `y'' = q_h y` with `q_h(s) = α + h s β + h² s²/4`,
`α = a₀ + a₁ h + a₂ h² + ρ`, `β = b₀ + b₁ h + ρ_β`, differs from `u₀ + h u₁ + h² u₂` by `C |h|³`, uniformly
in `|s| ≤ S`, with `C` depending only on `M, S, K, G`. -/
theorem flow_expansion_bound (M S K G : ℝ) (hM : 0 ≤ M) (hS : 0 ≤ S) (hK : 0 ≤ K) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a0 a1 a2 b0 b1 d0 d1 ρ ρβ h : ℝ) (u0 u0' u1 u1' u2 u2' y y' : ℝ → ℝ),
      |a0| ≤ M → |a1| ≤ M → |a2| ≤ M → |b0| ≤ M → |b1| ≤ M → |h| ≤ 1 →
      |ρ| ≤ K * |h| ^ 3 → |ρβ| ≤ K * |h| ^ 2 →
      FlowSol a0 a1 a2 b0 b1 d0 d1 u0 u0' u1 u1' u2 u2' →
      (∀ s, |s| ≤ S → |u0 s| ≤ G ∧ |u0' s| ≤ G ∧ |u1 s| ≤ G ∧ |u1' s| ≤ G ∧ |u2 s| ≤ G ∧
        |u2' s| ≤ G) →
      ForcedODE (fun s => (a0 + a1 * h + a2 * h ^ 2 + ρ) + h * s * (b0 + b1 * h + ρβ) + h ^ 2 * s ^ 2 / 4)
        (fun _ => 0) y y' → y 0 = d0 → y' 0 = d1 →
      ∀ s, |s| ≤ S → |y s - (u0 s + h * u1 s + h ^ 2 * u2 s)| ≤ C * |h| ^ 3 ∧
        |y' s - (u0' s + h * u1' s + h ^ 2 * u2' s)| ≤ C * |h| ^ 3 := by
  set Q1 := M * (1 + S) with hQ1
  set Q2 := M * (1 + S) + S ^ 2 / 4 with hQ2
  set CG := K * (1 + S) * (3 * G) + (Q1 + Q2) * G + Q2 * G with hCG
  set Q := 3 * M + K + S * (2 * M + K) + S ^ 2 / 4 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hCG0 : 0 ≤ CG := by positivity
  refine ⟨CG * gronwallBound 0 (1 + Q) 1 S, mul_nonneg hCG0
    (gronwallBound_nonneg le_rfl (by linarith) zero_le_one hS), ?_⟩
  intro a0 a1 a2 b0 b1 d0 d1 ρ ρβ h u0 u0' u1 u1' u2 u2' y y' h0 h1 h2 h3 h4 hh hρ hρβ hfs hub hy hy0 hy0'
  obtain ⟨fu0, e0, e0', fu1, e1, e1', fu2, e2, e2'⟩ := hfs
  have ah0 : 0 ≤ |h| := abs_nonneg h
  have hp2 : |h| ^ 2 ≤ 1 := pow_le_one₀ ah0 hh
  have hp3 : |h| ^ 3 ≤ 1 := pow_le_one₀ ah0 hh
  have hp34 : |h| ^ 4 ≤ |h| ^ 3 := pow_le_pow_of_le_one ah0 hh (by norm_num)
  -- the remainder equation
  set qh : ℝ → ℝ := fun s => (a0 + a1 * h + a2 * h ^ 2 + ρ) + h * s * (b0 + b1 * h + ρβ) + h ^ 2 * s ^ 2 / 4
    with hqh
  set Gf : ℝ → ℝ := fun s => (ρ + h * s * ρβ) * (u0 s + h * u1 s + h ^ 2 * u2 s) +
    h ^ 3 * ((a1 + b0 * s) * u2 s + (a2 + b1 * s + s ^ 2 / 4) * u1 s) +
    h ^ 4 * ((a2 + b1 * s + s ^ 2 / 4) * u2 s) with hGf
  have hE : ForcedODE qh Gf (fun s => y s - (u0 s + h * u1 s + h ^ 2 * u2 s))
      (fun s => y' s - (u0' s + h * u1' s + h ^ 2 * u2' s)) := by
    intro s
    refine ⟨?_, ?_⟩
    · exact ((hy s).1.sub (((fu0 s).1.add ((fu1 s).1.const_mul h)).add ((fu2 s).1.const_mul (h ^ 2))))
    · have := ((hy s).2.sub (((fu0 s).2.add ((fu1 s).2.const_mul h)).add ((fu2 s).2.const_mul (h ^ 2))))
      refine this.congr_deriv ?_
      simp only [hqh, hGf]
      ring
  -- bounds
  have hq : ∀ s, |s| ≤ S → |qh s| ≤ Q := by
    intro s hs
    have t1 : |a0 + a1 * h + a2 * h ^ 2 + ρ| ≤ 3 * M + K := by
      calc _ ≤ |a0| + |a1 * h| + |a2 * h ^ 2| + |ρ| := by
            refine (abs_add_le _ _).trans ?_
            gcongr
            exact abs_add_three _ _ _
        _ ≤ M + M + M + K := by
            refine add_le_add (add_le_add (add_le_add h0 ?_) ?_) ?_
            · rw [abs_mul]; nlinarith only [h1, hh, ah0, hM]
            · rw [abs_mul, abs_pow]; nlinarith only [h2, hp2, hM]
            · nlinarith only [hρ, hp3, hK]
        _ = 3 * M + K := by ring
    have t2 : |b0 + b1 * h + ρβ| ≤ 2 * M + K := by
      calc _ ≤ |b0| + |b1 * h| + |ρβ| := abs_add_three _ _ _
        _ ≤ M + M + K := by
            refine add_le_add (add_le_add h3 ?_) ?_
            · rw [abs_mul]; nlinarith only [h4, hh, ah0, hM]
            · nlinarith only [hρβ, hp2, hK]
        _ = 2 * M + K := by ring
    have t3 : |h * s * (b0 + b1 * h + ρβ)| ≤ S * (2 * M + K) := by
      rw [abs_mul, abs_mul]
      have a1' : |h| * |s| ≤ S := by nlinarith only [hh, hs, ah0, abs_nonneg s]
      have : 0 ≤ 2 * M + K := by positivity
      exact mul_le_mul a1' t2 (abs_nonneg _) hS
    have t4 : |h ^ 2 * s ^ 2 / 4| ≤ S ^ 2 / 4 := abs_h2s2_le hh hs
    exact (abs_add_three _ _ _).trans (by linarith only [t1, t3, t4, hQ])
  have hGb : ∀ s, |s| ≤ S → |Gf s| ≤ CG * |h| ^ 3 := by
    intro s hs
    obtain ⟨g0, -, g1, -, g2, -⟩ := hub s hs
    have q1 := bound_q1 h1 h3 hs hM
    have q2 := bound_q2 h2 h4 hs hM
    have hR : |ρ + h * s * ρβ| ≤ K * (1 + S) * |h| ^ 3 := by
      have t : |h * s * ρβ| ≤ K * S * |h| ^ 3 := by
        rw [abs_mul, abs_mul]
        have := mul_le_mul (mul_le_mul_of_nonneg_left hs ah0) hρβ (abs_nonneg _) (by positivity)
        calc _ ≤ |h| * S * (K * |h| ^ 2) := this
          _ = K * S * |h| ^ 3 := by ring
      calc _ ≤ |ρ| + |h * s * ρβ| := abs_add_le _ _
        _ ≤ K * |h| ^ 3 + K * S * |h| ^ 3 := add_le_add hρ t
        _ = _ := by ring
    have hSig : |u0 s + h * u1 s + h ^ 2 * u2 s| ≤ 3 * G := by
      calc _ ≤ |u0 s| + |h * u1 s| + |h ^ 2 * u2 s| := abs_add_three _ _ _
        _ ≤ G + G + G := by
            refine add_le_add (add_le_add g0 ?_) ?_
            · rw [abs_mul]; nlinarith only [g1, hh, ah0, hG]
            · rw [abs_mul, abs_pow]; nlinarith only [g2, hp2, hG]
        _ = 3 * G := by ring
    have tA : |(ρ + h * s * ρβ) * (u0 s + h * u1 s + h ^ 2 * u2 s)| ≤ K * (1 + S) * |h| ^ 3 * (3 * G) :=
      abs_mul_le' hR hSig (by positivity)
    have tB : |h ^ 3 * ((a1 + b0 * s) * u2 s + (a2 + b1 * s + s ^ 2 / 4) * u1 s)| ≤
        |h| ^ 3 * ((Q1 + Q2) * G) := by
      rw [abs_mul, abs_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc _ ≤ |(a1 + b0 * s) * u2 s| + |(a2 + b1 * s + s ^ 2 / 4) * u1 s| := abs_add_le _ _
        _ ≤ Q1 * G + Q2 * G := add_le_add (abs_mul_le' q1 g2 (by positivity)) (abs_mul_le' q2 g1 (by positivity))
        _ = _ := by ring
    have tC : |h ^ 4 * ((a2 + b1 * s + s ^ 2 / 4) * u2 s)| ≤ |h| ^ 3 * (Q2 * G) := by
      rw [abs_mul, abs_pow]
      calc _ ≤ |h| ^ 4 * (Q2 * G) :=
            mul_le_mul_of_nonneg_left (abs_mul_le' q2 g2 (by positivity)) (by positivity)
        _ ≤ |h| ^ 3 * (Q2 * G) := mul_le_mul_of_nonneg_right hp34 (by positivity)
    show |(ρ + h * s * ρβ) * (u0 s + h * u1 s + h ^ 2 * u2 s) +
      h ^ 3 * ((a1 + b0 * s) * u2 s + (a2 + b1 * s + s ^ 2 / 4) * u1 s) +
      h ^ 4 * ((a2 + b1 * s + s ^ 2 / 4) * u2 s)| ≤ CG * |h| ^ 3
    refine (abs_add_three _ _ _).trans ?_
    rw [hCG]
    nlinarith only [tA, tB, tC]
  have hb := ode_bound hE (Q := Q) (F := CG * |h| ^ 3) (S := S) (d := 0) hq hGb
    (by simp [hy0, e0, e1, e2]) (by simp [hy0', e0', e1', e2']) hQ0 (by positivity) le_rfl
  intro s hs
  obtain ⟨b1, b2⟩ := hb s hs
  rw [gronwallBound_zero_mul] at b1 b2
  have e : CG * |h| ^ 3 * gronwallBound 0 (1 + Q) 1 S = CG * gronwallBound 0 (1 + Q) 1 S * |h| ^ 3 := by ring
  rw [e] at b1 b2
  exact ⟨b1, b2⟩

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.flow_expansion_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.flow_expansion_bound

end FormalResearch.JacobiEigenvectors.Charts
