module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8TailInt

/-!
# FIVE-U package E8, part 27: the negative tail of `Re W` from the quadrature and the local defect (`E8 (v)`, V1)

`neg_tail_red` (abstract in `W`): for a continuous `W` with `Re W` integrable on `ℝ`, `∫ Re W = ∑ Re W(a_n)/Ai'(a_n)²`,
`|Re W(u)| ≤ K e(u)` on `[10, ∞)`, and the local quadrature `‖∫_{-R}^R (W - f_*) - ∑_{k ≤ N} W(a_k)/Ai'(a_k)²‖ ≤ E`
(`E8 (iv)` with `A = 1`):

`|∫_{(-∞,-R]} Re W - (∑_{m ≥ 0} Re W(a_{N+1+m})/Ai'² + ∫_R^∞ Ai(-t)²/(t - |a_1|) dt)| ≤ E + (K + 9) R^{-2}`.

(`∫ f_* = 0`, the positive tails of `W` and `f_*` are `O(R^{-2})`.)  Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set intervalIntegral
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-- Splitting of an integrable function: `∫_{(-∞,-R]} + ∫_{-R}^R + ∫_{(R,∞)} = ∫`. -/
lemma split_three {F : ℝ → ℝ} (hF : Integrable F) (R : ℝ) :
    (∫ u in Iic (-R), F u) + (∫ u in (-R)..R, F u) + (∫ u in Ioi R, F u) = ∫ u, F u := by
  have h1 : IntegrableOn F (Iic (-R)) := hF.integrableOn
  have h2 : IntegrableOn F (Iic R) := hF.integrableOn
  have h3 : IntegrableOn F (Ioi R) := hF.integrableOn
  have e1 := intervalIntegral.integral_Iic_sub_Iic h1 h2
  have e2 := integral_Iic_add_Ioi h2 h3
  linarith

/-- Real part of a local quadrature error. -/
lemma re_local {W : ℂ → ℂ} (hW : Continuous W) (R : ℝ) (hR : 0 ≤ R) {N : ℕ} {E : ℝ}
    (hE : ‖(∫ u : ℝ in (-R)..R, (W (u : ℂ) - fAiry (u : ℂ))) -
        ∑ k ∈ Finset.Icc 1 N, W (airyZero k : ℂ) / ((airyAi' (airyZero k) ^ 2 : ℝ) : ℂ)‖ ≤ E) :
    |(∫ u : ℝ in (-R)..R, (W (u : ℂ)).re) - (∫ u : ℝ in (-R)..R, (fAiry (u : ℂ)).re) -
        ∑ k ∈ Finset.Icc 1 N, (W (airyZero k : ℂ)).re / airyAi' (airyZero k) ^ 2| ≤ E := by
  have hcW : Continuous fun u : ℝ => W (u : ℂ) := hW.comp Complex.continuous_ofReal
  have hcf : Continuous fun u : ℝ => fAiry (u : ℂ) := fAiry_differentiable.continuous.comp Complex.continuous_ofReal
  have hiW : IntervalIntegrable (fun u : ℝ => W (u : ℂ)) volume (-R) R := hcW.intervalIntegrable _ _
  have hif : IntervalIntegrable (fun u : ℝ => fAiry (u : ℂ)) volume (-R) R := hcf.intervalIntegrable _ _
  have h1 : (∫ u : ℝ in (-R)..R, (W (u : ℂ) - fAiry (u : ℂ))).re =
      (∫ u : ℝ in (-R)..R, (W (u : ℂ)).re) - (∫ u : ℝ in (-R)..R, (fAiry (u : ℂ)).re) := by
    rw [intervalIntegral.integral_sub hiW hif]
    have hre : ∀ g : ℝ → ℂ, IntervalIntegrable g volume (-R) R →
        (∫ u : ℝ in (-R)..R, g u).re = ∫ u : ℝ in (-R)..R, (g u).re := by
      intro g hg
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
      exact (integral_re ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hg)).symm
    rw [Complex.sub_re, hre _ hiW, hre _ hif]
  have h2 : (∑ k ∈ Finset.Icc 1 N, W (airyZero k : ℂ) / ((airyAi' (airyZero k) ^ 2 : ℝ) : ℂ)).re =
      ∑ k ∈ Finset.Icc 1 N, (W (airyZero k : ℂ)).re / airyAi' (airyZero k) ^ 2 := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => Complex.div_ofReal_re _ _
  have := (abs_re_le_norm _).trans hE
  rw [Complex.sub_re, h1, h2] at this
  exact this

/-- **The negative tail of `Re W`** (abstract reduction, V1 of the notes). -/
theorem neg_tail_red {W : ℂ → ℂ} (hW : Continuous W) {K R E : ℝ} (hK : 0 ≤ K) (hR : 10 ≤ R) {N : ℕ}
    (hint : Integrable (fun u : ℝ => (W (u : ℂ)).re))
    (hq : HasSum (fun n : ℕ => (W (airyZero (n + 1) : ℂ)).re / airyAi' (airyZero (n + 1)) ^ 2)
      (∫ u : ℝ, (W (u : ℂ)).re))
    (hb : ∀ u : ℝ, R ≤ u → |(W (u : ℂ)).re| ≤ K * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)))
    (hE : ‖(∫ u : ℝ in (-R)..R, (W (u : ℂ) - fAiry (u : ℂ))) -
        ∑ k ∈ Finset.Icc 1 N, W (airyZero k : ℂ) / ((airyAi' (airyZero k) ^ 2 : ℝ) : ℂ)‖ ≤ E) :
    |(∫ u in Iic (-R), (W (u : ℂ)).re) -
        ((∑' m : ℕ, (W (airyZero (N + 1 + m) : ℂ)).re / airyAi' (airyZero (N + 1 + m)) ^ 2) +
          ∫ t in Ioi R, airyAi (-t) ^ 2 / (t - -airyZero 1))| ≤ E + (K + 9) * R ^ (-2 : ℝ) := by
  have hR0 : 0 < R := by linarith
  have hcW : Continuous fun u : ℝ => (W (u : ℂ)).re := Complex.continuous_re.comp (hW.comp Complex.continuous_ofReal)
  obtain ⟨hfi, hf0⟩ := fAiry_integral_zero
  have hfre : Integrable (fun u : ℝ => (fAiry (u : ℂ)).re) := hfi.re
  have hf0' : ∫ u : ℝ, (fAiry (u : ℂ)).re = 0 := by
    have h := integral_re hfi
    rw [hf0] at h
    simpa using h
  have hcf : Continuous fun u : ℝ => (fAiry (u : ℂ)).re :=
    Complex.continuous_re.comp (fAiry_differentiable.continuous.comp Complex.continuous_ofReal)
  -- positive tails
  obtain ⟨-, hCW⟩ := tail_pos hcW hR hK hb
  obtain ⟨-, hCf⟩ := tail_pos hcf hR (by norm_num : (0 : ℝ) ≤ 9) fun u hu => fAiry_pos_le (hR.trans hu)
  have sW := split_three hint R
  have sf := split_three hfre R
  have hloc := re_local hW R hR0.le hE
  -- the sum
  have hsplit := hq.summable.sum_add_tsum_nat_add N
  have hsum : ∑ k ∈ Finset.Icc 1 N, (W (airyZero k : ℂ)).re / airyAi' (airyZero k) ^ 2 =
      ∑ n ∈ Finset.range N, (W (airyZero (n + 1) : ℂ)).re / airyAi' (airyZero (n + 1)) ^ 2 := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k => (W (airyZero k : ℂ)).re / airyAi' (airyZero k) ^ 2) 0 N 1]
    simp [Finset.Ico_add_one_right_eq_Icc]
  have hT : ∑' m : ℕ, (W (airyZero (N + 1 + m) : ℂ)).re / airyAi' (airyZero (N + 1 + m)) ^ 2 =
      ∑' i : ℕ, (W (airyZero (i + N + 1) : ℂ)).re / airyAi' (airyZero (i + N + 1)) ^ 2 :=
    tsum_congr fun m => by rw [show N + 1 + m = m + N + 1 by omega]
  have hsplit' : (∑ k ∈ Finset.Icc 1 N, (W (airyZero k : ℂ)).re / airyAi' (airyZero k) ^ 2) +
      ∑' m : ℕ, (W (airyZero (N + 1 + m) : ℂ)).re / airyAi' (airyZero (N + 1 + m)) ^ 2 =
      ∫ u : ℝ, (W (u : ℂ)).re := by
    rw [hsum, hT, ← hq.tsum_eq, ← hsplit]
  have hneg := fAiry_neg_tail R
  rw [← hneg]
  rw [abs_le] at hCW hCf hloc ⊢
  constructor <;> nlinarith only [hCW, hCf, hloc, sW, sf, hf0', hsplit', hK, hR0]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.neg_tail_red' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms neg_tail_red

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
