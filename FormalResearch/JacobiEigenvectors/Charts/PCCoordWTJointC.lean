module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWTCn
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordInner

/-!
# Paper J, WP4: Weighted Transport with Full `JointC ... m` Regularity (`thm:smo-WT2`)

Builds on `Charts/PCCoordWTCn.lean` (`wtSolR_Cm`, `wtGreenZero_Cm`, `wt_ode_higher_deriv_ind`) to prove:
* `wtSolR_JointC`: `JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m` for the remainder solver `wtSolR` (`1 ≤ m`, `m + 2 ≤ q`).
* `wt_transport_solve_JointC`: full `thm:smo-WT2` solver at arbitrary order `m ≥ 1` (`q = m + 2`),
  producing `(c, b)` with `b ∈ JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m`, `c` `C^1` in `α` and jointly
  continuous, `c(μ, 0) = g(μ, 0, 0)`, exact ODE `(x^2 - α) b' + λ x b = g - c`, and uniform bounds.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set Filter Topology

namespace FormalResearch.JacobiEigenvectors.Charts

/-- Natural power of a `JointC` function. -/
lemma JointC.pow {P : Type*} [TopologicalSpace P] {K : Set P} {a b : ℝ} (hab : a < b) {n : ℕ}
    {f : P → ℝ → ℝ} (hf : JointC K a b n f) :
    ∀ k : ℕ, JointC K a b n (fun p x => (f p x) ^ k) := by
  intro k
  induction k with
  | zero =>
    simpa only [pow_zero] using JointC.const hab n (continuousOn_const (c := (1 : ℝ)))
  | succ k ih =>
    exact (ih.mul hab hf).congr fun p _ x _ => by rw [pow_succ]

/-- `JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m` for the remainder solver `wtSolR` (`1 ≤ m`, `m + 2 ≤ q`). -/
theorem wtSolR_JointC {P : Type*} [TopologicalSpace P] {K : Set P}
    {lam R0 α0 M : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) (hM : 0 ≤ M) (h4α0 : 4 * α0 ≤ R0 ^ 2)
    {m q : ℕ} (hm : 1 ≤ m) (hq : m + 2 ≤ q) {R : P → ℝ → ℝ → ℝ}
    (hR_J : JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m (fun p x => R p.1 p.2 x))
    (hRbd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ i ≤ m, ∀ x ∈ Icc (-R0) R0,
      |iteratedDerivWithin i (R μ α) (Icc (-R0) R0) x| ≤ M * |x| ^ (q - i)) :
    JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m (fun p x => wtSolR lam (R p.1 p.2) p.2 x) := by
  have hq3 : 3 ≤ q := by omega
  have hR0_lt : -R0 < R0 := by linarith only [hR0]
  obtain ⟨C, hC, hCm⟩ := wtSolR_Cm hlam hR0 h4α0 hm hq
  have hR0bd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ x ∈ Icc (-R0) R0, |R μ α x| ≤ M * |x| ^ q :=
    fun μ hμ α hα x hx => by simpa [iteratedDerivWithin_zero] using hRbd μ hμ α hα 0 (Nat.zero_le _) x hx
  have hR_cont : ContinuousOn (fun p : P × ℝ × ℝ => R p.1 p.2.1 p.2.2) (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) :=
    hR_J.continuousOn.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd) |>.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      (fun p hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  have hobs_cont : ContinuousOn (fun p : P × ℝ => wtObsR lam (R p.1 p.2) p.2) (K ×ˢ Icc (-α0) α0) :=
    wtObsR_continuousOn hlam hR0 hM h4α0 hq3 hR_cont hR0bd
  have hsol_cont0 : ContinuousOn (fun p : (P × ℝ) × ℝ => wtSolR lam (R p.1.1 p.1.2) p.1.2 p.2)
      ((K ×ˢ Icc (-α0) α0) ×ˢ Icc (-R0) R0) := by
    have h0 := wtSolR_continuousOn hlam hR0 hM h4α0 hq3 hR_cont hR0bd
    exact h0.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1.1, hp.1.2, hp.2⟩)
  refine ⟨fun p hp => (hCm hM (hR_J.1 p hp) (hRbd p.1 hp.1 p.2 hp.2) p.2 hp.2).1, ?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind n ihn =>
    intro hn
    intro ⟨⟨μ0, α0'⟩, x0⟩ ⟨⟨hμ0, hα0'⟩, hx0⟩
    cases n with
    | zero =>
      have h0 := hsol_cont0 ⟨⟨μ0, α0'⟩, x0⟩ ⟨⟨hμ0, hα0'⟩, hx0⟩
      exact h0.congr (fun _ _ => by simp [iteratedDerivWithin_zero]) (by simp [iteratedDerivWithin_zero])
    | succ i =>
      by_cases hzero_pt : α0' = 0 ∧ x0 = 0
      · rcases hzero_pt with ⟨rfl, rfl⟩
        have hval0 : iteratedDerivWithin (i + 1) (wtSolR lam (R μ0 0) 0) (Icc (-R0) R0) 0 = 0 := by
          have hsol0 : wtSolR lam (R μ0 0) 0 = wtGreenZero lam (R μ0 0) := by ext y; simp [wtSolR]
          rw [hsol0]
          obtain ⟨_, _, hgz⟩ := wtGreenZero_Cm hlam hR0 m hq3 hq
          exact (hgz hM (hR_J.1 (μ0, 0) ⟨hμ0, hα0'⟩) (hRbd μ0 hμ0 0 hα0')).2.1 (i + 1) hn
        rw [ContinuousWithinAt, hval0]
        have hlim : Tendsto (fun p : (P × ℝ) × ℝ => C * M * (max |p.2| (Real.sqrt |p.1.2|)) ^ (q - 1 - (i + 1)))
            (𝓝[(K ×ˢ Icc (-α0) α0) ×ˢ Icc (-R0) R0] ((μ0, 0), 0)) (𝓝 0) := by
          have hc : ContinuousAt (fun p : (P × ℝ) × ℝ => C * M * (max |p.2| (Real.sqrt |p.1.2|)) ^ (q - 1 - (i + 1))) ((μ0, 0), 0) := by
            fun_prop
          simpa only [abs_zero, Real.sqrt_zero, max_self, zero_pow (by omega : q - 1 - (i + 1) ≠ 0), mul_zero] using
            hc.tendsto.mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ hlim
        filter_upwards [self_mem_nhdsWithin] with ⟨⟨μ, α⟩, x⟩ ⟨⟨hμ, hα⟩, hx⟩
        rw [Real.norm_eq_abs]
        exact (hCm hM (hR_J.1 (μ, α) ⟨hμ, hα⟩) (hRbd μ hμ α hα) α hα).2.2 (i + 1) hn x hx
      · by_cases hxa : x0 ^ 2 - α0' ≠ 0
        · have hopen : IsOpen {p : (P × ℝ) × ℝ | p.2 ^ 2 - p.1.2 ≠ 0} :=
            isOpen_ne.preimage (by fun_prop)
          have hmem_nhds : {p : (P × ℝ) × ℝ | p.2 ^ 2 - p.1.2 ≠ 0} ∈ 𝓝 ((μ0, α0'), x0) :=
            hopen.mem_nhds hxa
          cases i with
          | zero =>
            have hc_rhs : ContinuousWithinAt (fun p : (P × ℝ) × ℝ =>
                (R p.1.1 p.1.2 p.2 - wtObsR lam (R p.1.1 p.1.2) p.1.2 -
                  lam * p.2 * wtSolR lam (R p.1.1 p.1.2) p.1.2 p.2) / (p.2 ^ 2 - p.1.2))
                ((K ×ˢ Icc (-α0) α0) ×ˢ Icc (-R0) R0) ((μ0, α0'), x0) := by
              have h1 := hR_J.continuousOn ⟨⟨μ0, α0'⟩, x0⟩ ⟨⟨hμ0, hα0'⟩, hx0⟩
              have h2 := (hobs_cont.comp (continuousOn_fst (s := (K ×ˢ Icc (-α0) α0) ×ˢ Icc (-R0) R0)) (fun p hp => hp.1)) ⟨⟨μ0, α0'⟩, x0⟩ ⟨⟨hμ0, hα0'⟩, hx0⟩
              have h3 := hsol_cont0 ⟨⟨μ0, α0'⟩, x0⟩ ⟨⟨hμ0, hα0'⟩, hx0⟩
              exact ((h1.sub h2).sub ((continuousWithinAt_const.mul continuousWithinAt_snd).mul h3)).div
                ((continuousWithinAt_snd.pow 2).sub ((continuous_snd.comp continuous_fst).continuousWithinAt)) hxa
            refine hc_rhs.congr_of_eventuallyEq ?_ ?_
            · filter_upwards [nhdsWithin_le_nhds hmem_nhds, self_mem_nhdsWithin] with ⟨⟨μ, α⟩, x⟩ hne ⟨⟨hμ, hα⟩, hx⟩
              have hode := (hCm hM (hR_J.1 (μ, α) ⟨hμ, hα⟩) (hRbd μ hμ α hα) α hα).2.1 x hx
              rw [iteratedDerivWithin_one, eq_div_iff hne]; linarith only [hode]
            · have hode := (hCm hM (hR_J.1 (μ0, α0') ⟨hμ0, hα0'⟩) (hRbd μ0 hμ0 α0' hα0') α0' hα0').2.1 x0 hx0
              rw [iteratedDerivWithin_one, eq_div_iff hxa]; linarith only [hode]
          | succ j =>
            set k := j + 1
            have hc_R : ContinuousWithinAt (fun p : (P × ℝ) × ℝ => iteratedDerivWithin k (R p.1.1 p.1.2) (Icc (-R0) R0) p.2)
                ((K ×ˢ Icc (-α0) α0) ×ˢ Icc (-R0) R0) ((μ0, α0'), x0) :=
              hR_J.2 k (Nat.le_of_succ_le hn) ⟨⟨μ0, α0'⟩, x0⟩ ⟨⟨hμ0, hα0'⟩, hx0⟩
            have hc_bk := ihn k (Nat.lt_succ_self k) (Nat.le_of_succ_le hn) ⟨⟨μ0, α0'⟩, x0⟩ ⟨⟨hμ0, hα0'⟩, hx0⟩
            have hc_bkm1 := ihn (k - 1) (by omega) (by omega) ⟨⟨μ0, α0'⟩, x0⟩ ⟨⟨hμ0, hα0'⟩, hx0⟩
            have hc_rhs : ContinuousWithinAt (fun p : (P × ℝ) × ℝ =>
                (iteratedDerivWithin k (R p.1.1 p.1.2) (Icc (-R0) R0) p.2 -
                  (2 * (k : ℝ) + lam) * p.2 * iteratedDerivWithin k (wtSolR lam (R p.1.1 p.1.2) p.1.2) (Icc (-R0) R0) p.2 -
                  ((k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * lam) *
                    iteratedDerivWithin (k - 1) (wtSolR lam (R p.1.1 p.1.2) p.1.2) (Icc (-R0) R0) p.2) /
                (p.2 ^ 2 - p.1.2))
                ((K ×ˢ Icc (-α0) α0) ×ˢ Icc (-R0) R0) ((μ0, α0'), x0) :=
              ((hc_R.sub ((continuousWithinAt_const.mul continuousWithinAt_snd).mul hc_bk)).sub
                (continuousWithinAt_const.mul hc_bkm1)).div
                ((continuousWithinAt_snd.pow 2).sub ((continuous_snd.comp continuous_fst).continuousWithinAt)) hxa
            have hEq_at : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ x ∈ Icc (-R0) R0, x ^ 2 - α ≠ 0 →
                iteratedDerivWithin (k + 1) (wtSolR lam (R μ α) α) (Icc (-R0) R0) x =
                  (iteratedDerivWithin k (R μ α) (Icc (-R0) R0) x -
                    (2 * (k : ℝ) + lam) * x * iteratedDerivWithin k (wtSolR lam (R μ α) α) (Icc (-R0) R0) x -
                    ((k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * lam) *
                      iteratedDerivWithin (k - 1) (wtSolR lam (R μ α) α) (Icc (-R0) R0) x) / (x ^ 2 - α) := by
              intro μ hμ α hα x hx hne
              have ⟨hcd, hode, _⟩ := hCm hM (hR_J.1 (μ, α) ⟨hμ, hα⟩) (hRbd μ hμ α hα) α hα
              have hind := wt_ode_higher_deriv_ind (lam := lam) (α := α) hR0 k (by omega)
                ((hR_J.1 (μ, α) ⟨hμ, hα⟩).of_le (by exact_mod_cast Nat.le_of_succ_le hn) |>.sub contDiffOn_const)
                (hcd.of_le (by exact_mod_cast hn)) hode x hx
              rw [iteratedDerivWithin_sub_const_Icc hR0_lt (by omega)
                ((hR_J.1 (μ, α) ⟨hμ, hα⟩).of_le (by exact_mod_cast Nat.le_of_succ_le hn)) x hx] at hind
              rw [eq_div_iff hne]; linarith only [hind]
            refine hc_rhs.congr_of_eventuallyEq ?_ (hEq_at μ0 hμ0 α0' hα0' x0 hx0 hxa)
            filter_upwards [nhdsWithin_le_nhds hmem_nhds, self_mem_nhdsWithin] with ⟨⟨μ, α⟩, x⟩ hne ⟨⟨hμ, hα⟩, hx⟩
            exact hEq_at μ hμ α hα x hx hne
        · push_neg at hxa
          have hα0_pos : 0 < α0' := by
            rcases eq_or_lt_of_le (sq_nonneg x0) with h0 | hpos
            · exfalso; apply hzero_pt
              have hx00 : x0 = 0 := by nlinarith only [h0]
              exact ⟨by linarith only [hxa, h0], hx00⟩
            · linarith only [hxa, hpos]
          set αlo := α0' / 2
          have hαlo : 0 < αlo := half_pos hα0_pos
          set KPp := K ×ˢ Icc αlo α0
          have hKPp_sub : KPp ⊆ K ×ˢ Icc (-α0) α0 := Set.prod_mono subset_rfl (Icc_subset_Icc (by linarith only [hα0'.1, hα0'.2, hαlo]) le_rfl)
          have hwtR_J : ∀ {F : P → ℝ → ℝ → ℝ}, JointC KPp (-R0) R0 m (fun p x => F p.1 p.2 x) →
              JointC KPp 0 R0 m (fun p x => wtGreenR lam (Real.sqrt p.2) (F p.1 p.2) x) := by
            intro F hFJ
            have ha_cont : ContinuousOn (fun p : P × ℝ => Real.sqrt p.2) KPp :=
              (Real.continuous_sqrt.comp continuous_snd).continuousOn
            have ha_pos : ∀ p ∈ KPp, 0 < Real.sqrt p.2 := fun p hp => Real.sqrt_pos.mpr (lt_of_lt_of_le hαlo hp.2.1)
            have ha_le : ∀ p ∈ KPp, Real.sqrt p.2 ≤ R0 := fun p hp => by
              have hsq : (Real.sqrt p.2) ^ 2 = p.2 := Real.sq_sqrt (lt_of_lt_of_le hαlo hp.2.1).le
              nlinarith only [hsq, hp.2.2, h4α0, Real.sqrt_nonneg p.2, hR0]
            have hpre_J : JointC KPp 0 R0 m (fun p x => 2 * (x + Real.sqrt p.2) ^ (-lam / 2)) := by
              have harg : JointC KPp 0 R0 m (fun p x => x + Real.sqrt p.2) :=
                (JointC.id hR0 m).add hR0 (JointC.const hR0 m ha_cont)
              have hlo : Real.sqrt αlo < R0 + Real.sqrt α0 + 1 := by
                have : Real.sqrt αlo ≤ Real.sqrt α0 := Real.sqrt_le_sqrt (by dsimp only [αlo]; linarith only [hα0'.2, hα0_pos])
                linarith only [this, hR0]
              have hrpow := JointC.comp_fixed hR0 hlo (contDiffOn_rpow_const_pos (p := -lam / 2) (Real.sqrt_pos.mpr hαlo) m)
                harg (fun p hp x hx => ⟨by
                  have := Real.sqrt_le_sqrt hp.2.1; linarith only [this, hx.1],
                  by have := Real.sqrt_le_sqrt hp.2.2; linarith only [this, hx.2]⟩)
              exact (JointC.const hR0 m continuousOn_const).mul hR0 hrpow
            have hint_J : JointC KPp 0 R0 m (fun p x =>
                ∫ u in (0 : ℝ)..1, u ^ (lam - 1) * (2 * Real.sqrt p.2 + u ^ 2 * (x - Real.sqrt p.2)) ^ (lam / 2 - 1) *
                  F p.1 p.2 (Real.sqrt p.2 + u ^ 2 * (x - Real.sqrt p.2))) := by
              set KPpu := KPp ×ˢ Icc (0 : ℝ) 1
              have hu_cont : ContinuousOn (fun q : (P × ℝ) × ℝ => q.2) KPpu := continuousOn_snd
              have ha_cont' : ContinuousOn (fun q : (P × ℝ) × ℝ => Real.sqrt q.1.2) KPpu :=
                ha_cont.comp (continuousOn_fst (s := KPpu)) (fun q hq => hq.1)
              have harg1 : JointC KPpu 0 R0 m (fun q x => 2 * Real.sqrt q.1.2 + q.2 ^ 2 * (x - Real.sqrt q.1.2)) :=
                ((JointC.const hR0 m continuousOn_const).mul hR0 (JointC.const hR0 m ha_cont')).add hR0
                  ((JointC.const hR0 m (hu_cont.pow 2)).mul hR0 ((JointC.id hR0 m).sub hR0 (JointC.const hR0 m ha_cont')))
              have hlo1 : Real.sqrt αlo < 2 * Real.sqrt α0 + R0 + 1 := by
                have := Real.sqrt_le_sqrt (by dsimp only [αlo]; linarith only [hα0'.2, hα0_pos] : αlo ≤ α0)
                linarith only [this, hR0, Real.sqrt_nonneg α0]
              have hpow1 := JointC.comp_fixed hR0 hlo1 (contDiffOn_rpow_const_pos (p := lam / 2 - 1) (Real.sqrt_pos.mpr hαlo) m)
                harg1 (fun q hq x hx => by
                  have hu2 : 0 ≤ q.2 ^ 2 ∧ q.2 ^ 2 ≤ 1 := ⟨sq_nonneg q.2, by nlinarith only [hq.2.1, hq.2.2]⟩
                  have h1 : Real.sqrt αlo ≤ Real.sqrt q.1.2 := Real.sqrt_le_sqrt hq.1.2.1
                  have h2 : Real.sqrt q.1.2 ≤ Real.sqrt α0 := Real.sqrt_le_sqrt hq.1.2.2
                  constructor
                  · nlinarith only [hu2.1, hu2.2, hx.1, h1, Real.sqrt_nonneg αlo]
                  · nlinarith only [hu2.1, hu2.2, hx.2, h2, hR0, Real.sqrt_nonneg q.1.2])
              have harg2 : JointC KPpu 0 R0 m (fun q x => Real.sqrt q.1.2 + q.2 ^ 2 * (x - Real.sqrt q.1.2)) :=
                (JointC.const hR0 m ha_cont').add hR0
                  ((JointC.const hR0 m (hu_cont.pow 2)).mul hR0 ((JointC.id hR0 m).sub hR0 (JointC.const hR0 m ha_cont')))
              have hFJ' : JointC KPpu (-R0) R0 m (fun q x => F q.1.1 q.1.2 x) :=
                ⟨fun q hq => hFJ.1 q.1 hq.1, fun r hr =>
                  (hFJ.2 r hr).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
                    (fun w hw => ⟨hw.1.1, hw.2⟩)⟩
              have hFcomp : JointC KPpu 0 R0 m (fun q x => F q.1.1 q.1.2 (Real.sqrt q.1.2 + q.2 ^ 2 * (x - Real.sqrt q.1.2))) :=
                JointC.comp hR0 hR0_lt hFJ' harg2 (fun q hq x hx => by
                  have hu2 : 0 ≤ q.2 ^ 2 ∧ q.2 ^ 2 ≤ 1 := ⟨sq_nonneg q.2, by nlinarith only [hq.2.1, hq.2.2]⟩
                  have ha0 := ha_pos q.1 hq.1
                  have haR' := ha_le q.1 hq.1
                  exact ⟨by nlinarith only [hu2.1, hu2.2, hx.1, ha0, hR0], by nlinarith only [hu2.1, hu2.2, hx.2, haR']⟩)
              have hupow : JointC KPpu 0 R0 m (fun q _ => q.2 ^ (lam - 1)) :=
                JointC.const hR0 m (hu_cont.rpow_const fun q hq => Or.inr (by linarith only [hlam]))
              exact JointC.integral_unit hR0 ((hupow.mul hR0 hpow1).mul hR0 hFcomp)
            exact (hpre_J.mul hR0 hint_J).congr (fun p _ x _ => rfl)
          have hR_Kp : JointC KPp (-R0) R0 m (fun p x => R p.1 p.2 x) :=
            ⟨fun p hp => hR_J.1 p (hKPp_sub hp), fun r hr => (hR_J.2 r hr).mono (Set.prod_mono hKPp_sub subset_rfl)⟩
          have hF_J : JointC KPp (-R0) R0 m (fun p x => R p.1 p.2 x - wtObsR lam (R p.1 p.2) p.2) :=
            hR_Kp.sub hR0_lt (JointC.const hR0_lt m (hobs_cont.mono hKPp_sub))
          rcases lt_or_gt_of_ne (show x0 ≠ 0 by intro h0; rw [h0] at hxa; linarith only [hxa, hα0_pos]) with hx0neg | hx0pos
          · have hFn_J : JointC KPp (-R0) R0 m (fun p x => R p.1 p.2 (-x) - wtObsR lam (R p.1 p.2) p.2) :=
              JointC.comp hR0_lt hR0_lt hF_J (JointC.id hR0_lt m |>.neg hR0_lt)
                (fun _ _ x hx => ⟨by linarith only [hx.2], by linarith only [hx.1]⟩)
            have hG_J := hwtR_J (F := fun μ α x => R μ α (-x) - wtObsR lam (R μ α) α) hFn_J
            have hL_J : JointC KPp (-R0) 0 m (fun p x => -wtGreenR lam (Real.sqrt p.2) (fun s => R p.1 p.2 (-s) - wtObsR lam (R p.1 p.2) p.2) (-x)) :=
              (JointC.comp (by linarith only [hR0]) hR0 hG_J (JointC.id (by linarith only [hR0]) m |>.neg (by linarith only [hR0]))
                (fun _ _ x hx => ⟨by linarith only [hx.2], by linarith only [hx.1]⟩)).neg (by linarith only [hR0])
            have hcL := hL_J.2 (i + 1) hn ⟨⟨μ0, α0'⟩, x0⟩ ⟨⟨hμ0, by dsimp only [αlo]; linarith only [hα0_pos], hα0'.2⟩, hx0.1, hx0neg.le⟩
            have hopen_nbhd : (univ ×ˢ Ioi αlo) ×ˢ Iio (0 : ℝ) ∈ 𝓝 ((μ0, α0'), x0) :=
              ((isOpen_univ.prod isOpen_Ioi).prod isOpen_Iio).mem_nhds
                ⟨⟨trivial, show αlo < α0' by dsimp only [αlo]; linarith only [hα0_pos]⟩, hx0neg⟩
            have hsub_eq : ∀ μ ∈ K, ∀ α ∈ Icc αlo α0, ∀ x ∈ Icc (-R0) 0, x < 0 →
                iteratedDerivWithin (i + 1) (wtSolR lam (R μ α) α) (Icc (-R0) R0) x =
                  iteratedDerivWithin (i + 1) (fun y => -wtGreenR lam (Real.sqrt α)
                    (fun s => R μ α (-s) - wtObsR lam (R μ α) α) (-y)) (Icc (-R0) 0) x := by
              intro μ hμ α hα x hx _
              have hαp : 0 < α := lt_of_lt_of_le hαlo hα.1
              have hα_in : α ∈ Icc (-α0) α0 := (hKPp_sub (show (μ, α) ∈ KPp from ⟨hμ, hα⟩)).2
              have hcd := (hCm hM (hR_J.1 (μ, α) ⟨hμ, hα_in⟩) (hRbd μ hμ α hα_in) α hα_in).1
              rw [← iteratedDerivWithin_Icc_subset (by linarith only [hR0]) hR0_lt (Icc_subset_Icc le_rfl hR0.le)
                (hcd.of_le (by exact_mod_cast hn)) hx]
              refine iteratedDerivWithin_congr (fun y hy => ?_) hx
              unfold wtSolR wtObsR
              rw [ite_eq_left hαp, ite_eq_left hαp]
              unfold wtGreenPos
              rcases hy.2.eq_or_lt with rfl | hylt
              · rw [ite_eq_left le_rfl]
                have ha := Real.sqrt_pos.mpr hαp
                have ha2 : Real.sqrt α ^ 2 = α := Real.sq_sqrt hαp.le
                have haR : 2 * Real.sqrt α ≤ R0 := by nlinarith only [ha2, hα.2, h4α0, ha, hR0]
                have hmean0 : wtMean lam (fun s => R μ α s - wtMean lam (R μ α) α) (Real.sqrt α ^ 2) = 0 := by
                  rw [ha2, wtMean_sub hlam ((hR_J.1 (μ, α) (hKPp_sub ⟨hμ, hα⟩)).continuousOn.mono
                    (Icc_subset_Icc (by linarith only [haR, ha]) (by linarith only [haR, ha]))) continuousOn_const,
                    wtMean_const hlam, sub_self]
                exact wtGreenR_eq_wtGreenL hlam ha (by linarith only [ha]) ha
                  (((hR_J.1 (μ, α) (hKPp_sub ⟨hμ, hα⟩)).continuousOn.sub continuousOn_const).mono
                    (Icc_subset_Icc (by linarith only [haR, ha]) (by linarith only [haR, ha]))) hmean0
              · rw [ite_eq_right (not_le.mpr hylt)]; rfl
            have hcL' : ContinuousWithinAt (fun p : (P × ℝ) × ℝ =>
                iteratedDerivWithin (i + 1) (fun y => -wtGreenR lam (Real.sqrt p.1.2)
                  (fun s => R p.1.1 p.1.2 (-s) - wtObsR lam (R p.1.1 p.1.2) p.1.2) (-y)) (Icc (-R0) 0) p.2)
                ((K ×ˢ Icc (-α0) α0) ×ˢ Icc (-R0) R0) ((μ0, α0'), x0) :=
              hcL.mono_of_mem_nhdsWithin (by
                filter_upwards [nhdsWithin_le_nhds hopen_nbhd, self_mem_nhdsWithin] with ⟨⟨μ, α⟩, x⟩ ⟨⟨_, hαgt⟩, hxlt⟩ ⟨⟨hμ, hα⟩, hx⟩
                exact ⟨⟨hμ, hαgt.le, hα.2⟩, hx.1, hxlt.le⟩)
            refine hcL'.congr_of_eventuallyEq ?_ (hsub_eq μ0 hμ0 α0' ⟨by dsimp only [αlo]; linarith only [hα0_pos], hα0'.2⟩ x0 ⟨hx0.1, hx0neg.le⟩ hx0neg)
            filter_upwards [nhdsWithin_le_nhds hopen_nbhd, self_mem_nhdsWithin] with ⟨⟨μ, α⟩, x⟩ ⟨⟨_, hαgt⟩, hxlt⟩ ⟨⟨hμ, hα⟩, hx⟩
            exact hsub_eq μ hμ α ⟨hαgt.le, hα.2⟩ x ⟨hx.1, hxlt.le⟩ hxlt
          · have hR_J' := hwtR_J (F := fun μ α x => R μ α x - wtObsR lam (R μ α) α) hF_J
            have hcR := hR_J'.2 (i + 1) hn ⟨⟨μ0, α0'⟩, x0⟩ ⟨⟨hμ0, by dsimp only [αlo]; linarith only [hα0_pos], hα0'.2⟩, hx0pos.le, hx0.2⟩
            have hopen_nbhd : (univ ×ˢ Ioi αlo) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 ((μ0, α0'), x0) :=
              ((isOpen_univ.prod isOpen_Ioi).prod isOpen_Ioi).mem_nhds
                ⟨⟨trivial, show αlo < α0' by dsimp only [αlo]; linarith only [hα0_pos]⟩, hx0pos⟩
            have hsub_eq : ∀ μ ∈ K, ∀ α ∈ Icc αlo α0, ∀ x ∈ Icc 0 R0,
                iteratedDerivWithin (i + 1) (wtSolR lam (R μ α) α) (Icc (-R0) R0) x =
                  iteratedDerivWithin (i + 1) (wtGreenR lam (Real.sqrt α)
                    (fun s => R μ α s - wtObsR lam (R μ α) α)) (Icc 0 R0) x := by
              intro μ hμ α hα x hx
              have hαp : 0 < α := lt_of_lt_of_le hαlo hα.1
              have hα_in : α ∈ Icc (-α0) α0 := (hKPp_sub (show (μ, α) ∈ KPp from ⟨hμ, hα⟩)).2
              have hcd := (hCm hM (hR_J.1 (μ, α) ⟨hμ, hα_in⟩) (hRbd μ hμ α hα_in) α hα_in).1
              rw [← iteratedDerivWithin_Icc_subset hR0 hR0_lt (Icc_subset_Icc (by linarith only [hR0]) le_rfl)
                (hcd.of_le (by exact_mod_cast hn)) hx]
              refine iteratedDerivWithin_congr (fun y hy => ?_) hx
              unfold wtSolR wtObsR wtGreenPos
              rw [ite_eq_left hαp, ite_eq_left hαp, ite_eq_left hy.1]
            have hcR' : ContinuousWithinAt (fun p : (P × ℝ) × ℝ =>
                iteratedDerivWithin (i + 1) (wtGreenR lam (Real.sqrt p.1.2)
                  (fun s => R p.1.1 p.1.2 s - wtObsR lam (R p.1.1 p.1.2) p.1.2)) (Icc 0 R0) p.2)
                ((K ×ˢ Icc (-α0) α0) ×ˢ Icc (-R0) R0) ((μ0, α0'), x0) :=
              hcR.mono_of_mem_nhdsWithin (by
                filter_upwards [nhdsWithin_le_nhds hopen_nbhd, self_mem_nhdsWithin] with ⟨⟨μ, α⟩, x⟩ ⟨⟨_, hαgt⟩, hxgt⟩ ⟨⟨hμ, hα⟩, hx⟩
                exact ⟨⟨hμ, hαgt.le, hα.2⟩, hxgt.le, hx.2⟩)
            refine hcR'.congr_of_eventuallyEq ?_ (hsub_eq μ0 hμ0 α0' ⟨by dsimp only [αlo]; linarith only [hα0_pos], hα0'.2⟩ x0 ⟨hx0pos.le, hx0.2⟩)
            filter_upwards [nhdsWithin_le_nhds hopen_nbhd, self_mem_nhdsWithin] with ⟨⟨μ, α⟩, x⟩ ⟨⟨_, hαgt⟩, hxgt⟩ ⟨⟨hμ, hα⟩, hx⟩
            exact hsub_eq μ hμ α ⟨hαgt.le, hα.2⟩ x ⟨hxgt.le, hx.2⟩

/-- **Weighted Transport Theorem (`thm:smo-WT2`) at arbitrary order `m ≥ 1` with full `JointC ... m` regularity**:
for `g ∈ JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 (m + 2)` with `α`-derivative `gα`, produces `(c, b)` with
`b ∈ JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m`, `c` `C^1` in `α` and jointly continuous, `c(μ, 0) = g(μ, 0, 0)`,
exact ODE `(x^2 - α) b' + λ x b = g - c`, and uniform bounds on `c`, `c'`, and `b`. -/
theorem wt_transport_solve_JointC {P : Type*} [TopologicalSpace P] {K : Set P}
    {lam R0 α0 M Mα : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) (hα0 : 0 < α0) (hM : 0 ≤ M) (hMα : 0 ≤ Mα)
    (h4α0 : 4 * α0 ≤ R0 ^ 2) {m : ℕ} (hm : 1 ≤ m) {g gα : P → ℝ → ℝ → ℝ}
    (hg_J : JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 (m + 2) (fun p x => g p.1 p.2 x))
    (hg_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ j ≤ m + 2, ∀ x ∈ Icc (-R0) R0,
      |iteratedDerivWithin j (g μ α) (Icc (-R0) R0) x| ≤ M)
    (hgα_cd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ContDiffOn ℝ ((m + 2 : ℕ) : WithTop ℕ∞) (gα μ α) (Icc (-R0) R0))
    (hgα_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ j ≤ m + 2, ∀ x ∈ Icc (-R0) R0,
      |iteratedDerivWithin j (gα μ α) (Icc (-R0) R0) x| ≤ Mα)
    (hgα_cont : ContinuousOn (fun p : P × ℝ × ℝ => gα p.1 p.2.1 p.2.2) (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0))
    (hg_dα : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ x ∈ Icc (-R0) R0,
      HasDerivWithinAt (fun β => g μ β x) (gα μ α x) (Icc (-α0) α0) α)
    (hg0_dα : ∀ μ ∈ K, ∀ j < m + 2, ∀ α ∈ Icc (-α0) α0,
      HasDerivWithinAt (fun β => iteratedDerivWithin j (g μ β) (Icc (-R0) R0) 0)
        (iteratedDerivWithin j (gα μ α) (Icc (-R0) R0) 0) (Icc (-α0) α0) α)
    (hgα0_cont : ∀ j < m + 2, ContinuousOn (fun p : P × ℝ => iteratedDerivWithin j (gα p.1 p.2) (Icc (-R0) R0) 0)
      (K ×ˢ Icc (-α0) α0)) :
    ∃ (c : P → ℝ → ℝ) (b : P → ℝ → ℝ → ℝ) (Cc Cc' Cb : ℝ),
      0 ≤ Cc ∧ 0 ≤ Cc' ∧ 0 ≤ Cb ∧
      JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m (fun p x => b p.1 p.2 x) ∧
      (∀ μ ∈ K, ContDiffOn ℝ 1 (c μ) (Icc (-α0) α0)) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ x ∈ Icc (-R0) R0,
        (x ^ 2 - α) * derivWithin (b μ α) (Icc (-R0) R0) x + lam * x * b μ α x = g μ α x - c μ α) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, |c μ α| ≤ Cc) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, |derivWithin (c μ) (Icc (-α0) α0) α| ≤ Cc') ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ i ≤ m, ∀ x ∈ Icc (-R0) R0,
        |iteratedDerivWithin i (b μ α) (Icc (-R0) R0) x| ≤ Cb) ∧
      ContinuousOn (fun p : P × ℝ => c p.1 p.2) (K ×ˢ Icc (-α0) α0) ∧
      (∀ μ ∈ K, c μ 0 = g μ 0 0) ∧
      (∀ μ α, c μ α = wtObs lam R0 (m + 2) (g μ α) α) := by
  set q := m + 2
  have hq3 : 3 ≤ q := by omega
  have hR0_lt : -R0 < R0 := by linarith only [hR0]
  have hud : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc hR0_lt
  set c : P → ℝ → ℝ := fun μ α => wtObs lam R0 q (g μ α) α
  set b : P → ℝ → ℝ → ℝ := fun μ α x => wtSol lam R0 q (g μ α) α x
  set R : P → ℝ → ℝ → ℝ := fun μ α x => taylorRemAtZero (g μ α) R0 q x
  set Rα : P → ℝ → ℝ → ℝ := fun μ α x => taylorRemAtZero (gα μ α) R0 q x
  have h0_mem : (0 : ℝ) ∈ Icc (-R0) R0 := ⟨by linarith only [hR0], hR0.le⟩
  have hpoly_J : JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m
      (fun p x => taylorPolyAtZero (g p.1 p.2) R0 q x) := by
    have hsum : ∀ N : ℕ, N ≤ q → JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m
        (fun p x => ∑ j ∈ Finset.range N, (iteratedDerivWithin j (g p.1 p.2) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * x ^ j) := by
      intro N; induction N with
      | zero => intro _; simpa using JointC.const hR0_lt m (continuousOn_const (c := (0 : ℝ)))
      | succ N ihN =>
        intro hNq
        have hterm_c : ContinuousOn (fun p : P × ℝ => iteratedDerivWithin N (g p.1 p.2) (Icc (-R0) R0) 0 / (Nat.factorial N : ℝ))
            (K ×ˢ Icc (-α0) α0) :=
          ((hg_J.2 N (Nat.le_of_succ_le hNq)).comp (continuousOn_id.prodMk continuousOn_const) (fun p hp => ⟨hp, h0_mem⟩)).div_const _
        have hterm_J : JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m
            (fun p x => (iteratedDerivWithin N (g p.1 p.2) (Icc (-R0) R0) 0 / (Nat.factorial N : ℝ)) * x ^ N) :=
          (JointC.const hR0_lt m hterm_c).mul hR0_lt (JointC.pow hR0_lt (JointC.id hR0_lt m) N)
        refine ((ihN (Nat.le_of_succ_le hNq)).add hR0_lt hterm_J).congr fun p _ x _ => ?_
        rw [Finset.sum_range_succ]
    exact hsum q le_rfl
  have hR_J : JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m (fun p x => R p.1 p.2 x) :=
    (hg_J.of_le (by omega)).sub hR0_lt hpoly_J
  have hR_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ i ≤ m, ∀ x ∈ Icc (-R0) R0,
      |iteratedDerivWithin i (R μ α) (Icc (-R0) R0) x| ≤ M * |x| ^ (q - i) := by
    intro μ hμ α hα i hi x hx
    have h1 := taylorRemAtZero_deriv_bound hR0 hM (hg_J.1 (μ, α) ⟨hμ, hα⟩)
      (fun y hy => hg_bd μ hμ α hα q le_rfl y hy) (by omega : i ≤ q) hx
    have hfac : (1 : ℝ) ≤ (Nat.factorial (q - i) : ℝ) := by exact_mod_cast Nat.factorial_pos (q - i)
    exact h1.trans (div_le_self (by positivity) hfac)
  have hwtSolR_J : JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m (fun p x => wtSolR lam (R p.1 p.2) p.2 x) :=
    wtSolR_JointC hlam hR0 hM h4α0 hm le_rfl hR_J hR_bd
  have hpolyB_J : JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m
      (fun p x => ∑ j ∈ Finset.range q, (iteratedDerivWithin j (g p.1 p.2) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j x p.2) := by
    have hsum : ∀ N : ℕ, N ≤ q → JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m
        (fun p x => ∑ j ∈ Finset.range N, (iteratedDerivWithin j (g p.1 p.2) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j x p.2) := by
      intro N; induction N with
      | zero => intro _; simpa using JointC.const hR0_lt m (continuousOn_const (c := (0 : ℝ)))
      | succ N ihN =>
        intro hNq
        have hcoeff_c : ContinuousOn (fun p : P × ℝ => iteratedDerivWithin N (g p.1 p.2) (Icc (-R0) R0) 0 / (Nat.factorial N : ℝ))
            (K ×ˢ Icc (-α0) α0) :=
          ((hg_J.2 N (Nat.le_of_succ_le hNq)).comp (continuousOn_id.prodMk continuousOn_const) (fun p hp => ⟨hp, h0_mem⟩)).div_const _
        have hPB_J : JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m (fun p x => wtPolyB lam N x p.2) := by
          unfold wtPolyB; split_ifs with hN0
          · simpa using JointC.const hR0_lt m (continuousOn_const (c := (0 : ℝ)))
          · have hsum_k : ∀ K0 : ℕ, JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m
                (fun p x => ∑ k ∈ Finset.range K0, wtCoeff lam N k * p.2 ^ k * x ^ (N - 1 - 2 * k)) := by
              intro K0; induction K0 with
              | zero => simpa using JointC.const hR0_lt m (continuousOn_const (c := (0 : ℝ)))
              | succ K0 ihK =>
                have hk_c : ContinuousOn (fun p : P × ℝ => wtCoeff lam N K0 * p.2 ^ K0) (K ×ˢ Icc (-α0) α0) :=
                  continuousOn_const.mul (continuousOn_snd.pow K0)
                have hk_J := (JointC.const hR0_lt m hk_c).mul hR0_lt (JointC.pow hR0_lt (JointC.id hR0_lt m) (N - 1 - 2 * K0))
                refine (ihK.add hR0_lt hk_J).congr fun p _ x _ => by rw [Finset.sum_range_succ]
            exact hsum_k ((N - 1) / 2 + 1)
        refine ((ihN (Nat.le_of_succ_le hNq)).add hR0_lt ((JointC.const hR0_lt m hcoeff_c).mul hR0_lt hPB_J)).congr fun p _ x _ => ?_
        rw [Finset.sum_range_succ]
    exact hsum q le_rfl
  have hb_J : JointC (K ×ˢ Icc (-α0) α0) (-R0) R0 m (fun p x => b p.1 p.2 x) :=
    hpolyB_J.add hR0_lt hwtSolR_J
  obtain ⟨Cb_r, hCb_r, hCm⟩ := wtSolR_Cm hlam hR0 h4α0 hm le_rfl
  have hPC_bd : ∀ j : ℕ, ∃ Cj Cj' : ℝ, 0 ≤ Cj ∧ 0 ≤ Cj' ∧ ∀ α ∈ Icc (-α0) α0,
      |wtPolyC lam j α| ≤ Cj ∧ |deriv (wtPolyC lam j) α| ≤ Cj' := by
    intro j
    have hc1 : Continuous (wtPolyC lam j) := by unfold wtPolyC; split_ifs <;> fun_prop
    have hc2 : Continuous (deriv (wtPolyC lam j)) := (wtPolyC_contDiff lam j ⊤).continuous_deriv (by simp)
    obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1.continuousOn
    obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2.continuousOn
    exact ⟨max B1 0, max B2 0, le_max_right _ _, le_max_right _ _, fun α hα =>
      ⟨(by simpa [Real.norm_eq_abs] using hB1 α hα : |wtPolyC lam j α| ≤ B1).trans (le_max_left _ _),
       (by simpa [Real.norm_eq_abs] using hB2 α hα : |deriv (wtPolyC lam j) α| ≤ B2).trans (le_max_left _ _)⟩⟩
  choose Cj Cj' hCj_nn hCj'_nn hCj_bd using hPC_bd
  have hPB_bd' : ∀ j : ℕ, ∃ Bj : ℝ, 0 ≤ Bj ∧ ∀ α ∈ Icc (-α0) α0, ∀ i ≤ m, ∀ x ∈ Icc (-R0) R0,
      |iteratedDerivWithin i (fun y => wtPolyB lam j y α) (Icc (-R0) R0) x| ≤ Bj := by
    intro j
    have hJ : JointC (Icc (-α0) α0) (-R0) R0 m (fun α x => wtPolyB lam j x α) := by
      unfold wtPolyB; split_ifs
      · simpa using JointC.const hR0_lt m (continuousOn_const (c := (0 : ℝ)))
      · have hsum_k : ∀ K0 : ℕ, JointC (Icc (-α0) α0) (-R0) R0 m
            (fun α x => ∑ k ∈ Finset.range K0, wtCoeff lam j k * α ^ k * x ^ (j - 1 - 2 * k)) := by
          intro K0; induction K0 with
          | zero => simpa using JointC.const hR0_lt m (continuousOn_const (c := (0 : ℝ)))
          | succ K0 ihK =>
            exact (ihK.add hR0_lt ((JointC.const hR0_lt m (continuousOn_const.mul (continuousOn_id.pow K0))).mul hR0_lt
              (JointC.pow hR0_lt (JointC.id hR0_lt m) (j - 1 - 2 * K0)))).congr (fun _ _ _ _ => by rw [Finset.sum_range_succ]; rfl)
        exact hsum_k ((j - 1) / 2 + 1)
    exact hJ.exists_uniform_bound isCompact_Icc hR0_lt.le
  choose Bj' hBj'_nn hBj'_bd using hPB_bd'
  have hR_cont : ContinuousOn (fun p : P × ℝ × ℝ => R p.1 p.2.1 p.2.2) (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) :=
    hR_J.continuousOn.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd) |>.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      (fun p hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  have hobsR_cont : ContinuousOn (fun p : P × ℝ => wtObsR lam (R p.1 p.2) p.2) (K ×ˢ Icc (-α0) α0) :=
    wtObsR_continuousOn hlam hR0 hM h4α0 hq3 hR_cont (fun μ hμ α hα x hx => by
      simpa [iteratedDerivWithin_zero] using hR_bd μ hμ α hα 0 (Nat.zero_le _) x hx)
  have hc_cont : ContinuousOn (fun p : P × ℝ => c p.1 p.2) (K ×ˢ Icc (-α0) α0) := by
    have hpoly_c : ContinuousOn (fun p : P × ℝ =>
        ∑ j ∈ Finset.range q, (iteratedDerivWithin j (g p.1 p.2) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j p.2)
        (K ×ˢ Icc (-α0) α0) := by
      have hsum : ∀ N : ℕ, N ≤ q → ContinuousOn (fun p : P × ℝ =>
          ∑ j ∈ Finset.range N, (iteratedDerivWithin j (g p.1 p.2) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j p.2)
          (K ×ˢ Icc (-α0) α0) := by
        intro N; induction N with
        | zero => intro _; simpa using continuousOn_const
        | succ N ihN =>
          intro hNq
          have h1 := ((hg_J.2 N (Nat.le_of_succ_le hNq)).comp (continuousOn_id.prodMk continuousOn_const) (fun p hp => ⟨hp, h0_mem⟩)).div_const (Nat.factorial N : ℝ)
          have h2 : ContinuousOn (fun p : P × ℝ => wtPolyC lam N p.2) (K ×ˢ Icc (-α0) α0) :=
            ((by unfold wtPolyC; split_ifs <;> fun_prop : Continuous (wtPolyC lam N)).comp continuous_snd).continuousOn
          exact ((ihN (Nat.le_of_succ_le hNq)).add (h1.mul h2)).congr (fun p _ => by rw [Finset.sum_range_succ]; rfl)
      exact hsum q le_rfl
    exact hpoly_c.add hobsR_cont
  have hobsR_C1 : ∃ Cr' : ℝ, 0 ≤ Cr' ∧ ∀ μ ∈ K, ContDiffOn ℝ 1 (fun α => wtObsR lam (R μ α) α) (Icc (-α0) α0) ∧
      ∀ α ∈ Icc (-α0) α0, |derivWithin (fun β => wtObsR lam (R μ β) β) (Icc (-α0) α0) α| ≤ Cr' := by
    set Cr' := Mα * (Real.sqrt α0) ^ q + M / 2 * (Real.sqrt α0) ^ (q - 2)
    refine ⟨Cr', by positivity, fun μ hμ => ?_⟩
    have hRα_bd : ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0, |Rα μ α s| ≤ Mα * |s| ^ q := by
      intro α hα s hs
      have h1 := taylorRemAtZero_deriv_bound hR0 hMα (hgα_cd μ hμ α hα)
        (fun y hy => hgα_bd μ hμ α hα q le_rfl y hy) (Nat.zero_le q) hs
      simp only [iteratedDerivWithin_zero, Nat.sub_zero] at h1
      exact h1.trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos q))
    have hR_dα : ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0,
        HasDerivWithinAt (fun β => R μ β s) (Rα μ α s) (Icc (-α0) α0) α := by
      intro α hα s hs
      have hpoly_d : HasDerivWithinAt (fun β => taylorPolyAtZero (g μ β) R0 q s)
          (taylorPolyAtZero (gα μ α) R0 q s) (Icc (-α0) α0) α := by
        unfold taylorPolyAtZero
        have hsum : ∀ N : ℕ, N ≤ q → HasDerivWithinAt
            (fun β => ∑ j ∈ Finset.range N, (iteratedDerivWithin j (g μ β) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * s ^ j)
            (∑ j ∈ Finset.range N, (iteratedDerivWithin j (gα μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * s ^ j)
            (Icc (-α0) α0) α := by
          intro N; induction N with
          | zero => intro _; simpa using hasDerivWithinAt_const α (Icc (-α0) α0) (0 : ℝ)
          | succ N ihN =>
            intro hNq
            have h1 := ((hg0_dα μ hμ N (Nat.lt_of_succ_le hNq) α hα).div_const (Nat.factorial N : ℝ)).mul_const (s ^ N)
            have hadd := (ihN (Nat.le_of_succ_le hNq)).add h1
            have hcongr1 : ∀ β ∈ Icc (-α0) α0,
                (∑ j ∈ Finset.range (N + 1), (iteratedDerivWithin j (g μ β) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * s ^ j) =
                (∑ j ∈ Finset.range N, (iteratedDerivWithin j (g μ β) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * s ^ j) +
                  (iteratedDerivWithin N (g μ β) (Icc (-R0) R0) 0 / (Nat.factorial N : ℝ)) * s ^ N :=
              fun β _ => Finset.sum_range_succ _ N
            rw [Finset.sum_range_succ]
            exact hadd.congr hcongr1 (hcongr1 α hα)
        exact hsum q le_rfl
      exact (hg_dα μ hμ α hα s hs).sub hpoly_d
    have hRα_cont : ContinuousOn (fun p : ℝ × ℝ => Rα μ p.1 p.2) (Icc (-α0) α0 ×ˢ Icc (-R0) R0) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => gα μ p.1 p.2) (Icc (-α0) α0 ×ˢ Icc (-R0) R0) :=
        hgα_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun p hp => ⟨hμ, hp.1, hp.2⟩)
      have hpoly : ContinuousOn (fun p : ℝ × ℝ => taylorPolyAtZero (gα μ p.1) R0 q p.2) (Icc (-α0) α0 ×ˢ Icc (-R0) R0) := by
        have hsum : ∀ N : ℕ, N ≤ q → ContinuousOn (fun p : ℝ × ℝ =>
            ∑ j ∈ Finset.range N, (iteratedDerivWithin j (gα μ p.1) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * p.2 ^ j)
            (Icc (-α0) α0 ×ˢ Icc (-R0) R0) := by
          intro N; induction N with
          | zero => intro _; simpa using continuousOn_const
          | succ N ihN =>
            intro hNq
            have h2 : ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin N (gα μ p.1) (Icc (-R0) R0) 0 / (Nat.factorial N : ℝ))
                (Icc (-α0) α0 ×ˢ Icc (-R0) R0) :=
              ((hgα0_cont N (Nat.lt_of_succ_le hNq)).comp (continuousOn_const.prodMk (continuousOn_fst (s := Icc (-α0) α0 ×ˢ Icc (-R0) R0)))
                (fun p hp => ⟨hμ, hp.1⟩)).div_const _
            exact ((ihN (Nat.le_of_succ_le hNq)).add (h2.mul (continuousOn_snd.pow N))).congr (fun p _ => by rw [Finset.sum_range_succ]; rfl)
        exact hsum q le_rfl
      exact h1.sub hpoly
    have hR_cont_μ : ContinuousOn (fun p : ℝ × ℝ => R μ p.1 p.2) (Icc (-α0) α0 ×ˢ Icc (-R0) R0) :=
      hR_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun p hp => ⟨hμ, hp.1, hp.2⟩)
    have hRx_cont_μ : ContinuousOn (fun p : ℝ × ℝ => derivWithin (R μ p.1) (Icc (-R0) R0) p.2) (Icc (-α0) α0 ×ˢ Icc (-R0) R0) :=
      ((hR_J.2 1 hm).comp ((continuousOn_const.prodMk (continuousOn_fst (s := Icc (-α0) α0 ×ˢ Icc (-R0) R0))).prodMk continuousOn_snd)
        (fun p hp => ⟨⟨hμ, hp.1⟩, hp.2⟩)).congr (fun p _ => by simp [iteratedDerivWithin_one])
    obtain ⟨hcd1, _, hd_bd⟩ := wtObsR_contDiffOn_alpha hlam hR0 hM hMα hα0 h4α0 hq3
      hR_cont_μ hRα_cont hRx_cont_μ hR_dα
      (fun α hα s hs => (((hR_J.1 (μ, α) ⟨hμ, hα⟩).of_le (by exact_mod_cast hm)).differentiableOn one_ne_zero s hs).hasDerivWithinAt)
      (fun α hα s hs => by simpa [iteratedDerivWithin_zero] using hR_bd μ hμ α hα 0 (Nat.zero_le _) s hs)
      hRα_bd
      (fun α hα s hs => by
        have h1 := hR_bd μ hμ α hα 1 hm s hs
        rwa [iteratedDerivWithin_one] at h1)
    exact ⟨hcd1, hd_bd⟩
  obtain ⟨Cr', hCr', hobsR_C1⟩ := hobsR_C1
  set Cc := (∑ j ∈ Finset.range q, M * Cj j) + M * (Real.sqrt α0) ^ q
  set Cc' := (∑ j ∈ Finset.range q, (Mα * Cj j + M * Cj' j)) + Cr'
  set Cb := (∑ j ∈ Finset.range q, M * Bj' j) + Cb_r * M * (max (max R0 (Real.sqrt α0)) 1) ^ (q - 1)
  have hCc_nn : 0 ≤ Cc := add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg hM (hCj_nn j)) (by positivity)
  have hCc'_nn : 0 ≤ Cc' := add_nonneg (Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg hMα (hCj_nn j)) (mul_nonneg hM (hCj'_nn j))) hCr'
  have hCb_nn : 0 ≤ Cb := add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg hM (hBj'_nn j)) (by positivity)
  refine ⟨c, b, Cc, Cc', Cb, hCc_nn, hCc'_nn, hCb_nn, hb_J, ?_, ?_, ?_, ?_, ?_, hc_cont,
    fun μ _ => wtObs_zero_alpha (by omega) (g μ 0), fun _ _ => rfl⟩
  · intro μ hμ
    have hα_lt : -α0 < α0 := by linarith only [hα0]
    have hudα : UniqueDiffOn ℝ (Icc (-α0) α0) := uniqueDiffOn_Icc hα_lt
    have hpoly_C1 : ContDiffOn ℝ 1 (fun α => ∑ j ∈ Finset.range q,
        (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α) (Icc (-α0) α0) := by
      have hsum : ∀ N : ℕ, N ≤ q → ContDiffOn ℝ 1 (fun α => ∑ j ∈ Finset.range N,
          (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α) (Icc (-α0) α0) := by
        intro N; induction N with
        | zero => intro _; simpa using contDiffOn_const
        | succ N ihN =>
          intro hNq
          have hcoeff_C1 : ContDiffOn ℝ 1 (fun α => iteratedDerivWithin N (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial N : ℝ)) (Icc (-α0) α0) := by
            rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hudα]
            refine ⟨fun α hα => ((hg0_dα μ hμ N (Nat.lt_of_succ_le hNq) α hα).div_const _).differentiableWithinAt,
              by simp, contDiffOn_zero.mpr ?_⟩
            have hc' : ContinuousOn (fun α => iteratedDerivWithin N (gα μ α) (Icc (-R0) R0) 0 / (Nat.factorial N : ℝ)) (Icc (-α0) α0) :=
              ((hgα0_cont N (Nat.lt_of_succ_le hNq)).comp (continuousOn_const.prodMk continuousOn_id) (fun α hα => ⟨hμ, hα⟩)).div_const _
            exact hc'.congr fun α hα => ((hg0_dα μ hμ N (Nat.lt_of_succ_le hNq) α hα).div_const _).derivWithin (hudα α hα)
          have hterm_C1 := hcoeff_C1.mul ((wtPolyC_contDiff lam N 1).contDiffOn)
          exact ((ihN (Nat.le_of_succ_le hNq)).add hterm_C1).congr (fun α _ => by rw [Finset.sum_range_succ])
      exact hsum q le_rfl
    exact hpoly_C1.add (hobsR_C1 μ hμ).1
  · intro μ hμ α hα x hx
    have hpoly_d : HasDerivWithinAt (fun y => ∑ j ∈ Finset.range q,
        (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j y α)
        (∑ j ∈ Finset.range q, (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) *
          deriv (fun y => wtPolyB lam j y α) x) (Icc (-R0) R0) x := by
      have hsum : ∀ N : ℕ, HasDerivWithinAt (fun y => ∑ j ∈ Finset.range N,
          (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j y α)
          (∑ j ∈ Finset.range N, (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) *
            deriv (fun y => wtPolyB lam j y α) x) (Icc (-R0) R0) x := by
        intro N; induction N with
        | zero => simpa using hasDerivWithinAt_const x (Icc (-R0) R0) (0 : ℝ)
        | succ N ihN =>
          have hdN : HasDerivWithinAt
              (fun y => (iteratedDerivWithin N (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial N : ℝ)) * wtPolyB lam N y α)
              ((iteratedDerivWithin N (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial N : ℝ)) * deriv (fun y => wtPolyB lam N y α) x)
              (Icc (-R0) R0) x :=
            (((wtPolyB_contDiff lam N α 1).differentiable one_ne_zero x).hasDerivAt.const_mul _).hasDerivWithinAt
          rw [Finset.sum_range_succ]
          exact (ihN.add hdN).congr (fun y _ => Finset.sum_range_succ _ N) (Finset.sum_range_succ _ N)
      exact hsum q
    have hR_cd := (hCm hM (hR_J.1 (μ, α) ⟨hμ, hα⟩) (hR_bd μ hμ α hα) α hα).1
    have hR_ode := (hCm hM (hR_J.1 (μ, α) ⟨hμ, hα⟩) (hR_bd μ hμ α hα) α hα).2.1 x hx
    have hR_d : HasDerivWithinAt (wtSolR lam (R μ α) α) (derivWithin (wtSolR lam (R μ α) α) (Icc (-R0) R0) x) (Icc (-R0) R0) x :=
      ((hR_cd.of_le (by exact_mod_cast hm)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hb_deriv : derivWithin (b μ α) (Icc (-R0) R0) x =
        (∑ j ∈ Finset.range q, (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) *
          deriv (fun y => wtPolyB lam j y α) x) + derivWithin (wtSolR lam (R μ α) α) (Icc (-R0) R0) x :=
      (hpoly_d.add hR_d).derivWithin (hud x hx)
    rw [hb_deriv]
    have hpoly_ode : (x ^ 2 - α) * (∑ j ∈ Finset.range q, (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) *
          deriv (fun y => wtPolyB lam j y α) x) +
        lam * x * (∑ j ∈ Finset.range q, (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) *
          wtPolyB lam j x α) =
        taylorPolyAtZero (g μ α) R0 q x -
          ∑ j ∈ Finset.range q, (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      unfold taylorPolyAtZero
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hode_j := wtPoly_eq (by linarith only [hlam]) j x α
      calc (x ^ 2 - α) * (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ) * deriv (fun y => wtPolyB lam j y α) x) +
            lam * x * (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ) * wtPolyB lam j x α)
          = (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) *
              ((x ^ 2 - α) * deriv (fun y => wtPolyB lam j y α) x + lam * x * wtPolyB lam j x α) := by ring
        _ = (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * (x ^ j - wtPolyC lam j α) := by rw [hode_j]
        _ = iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ) * x ^ j -
            iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ) * wtPolyC lam j α := by ring
    have h1 : (x ^ 2 - α) * ((∑ j ∈ Finset.range q, (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) *
          deriv (fun y => wtPolyB lam j y α) x) + derivWithin (wtSolR lam (R μ α) α) (Icc (-R0) R0) x) +
        lam * x * ((∑ j ∈ Finset.range q, (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) *
          wtPolyB lam j x α) + wtSolR lam (R μ α) α x) = g μ α x - c μ α := by
      have hdefR : R μ α x = g μ α x - taylorPolyAtZero (g μ α) R0 q x := rfl
      have hdefc : c μ α = (∑ j ∈ Finset.range q, (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α) + wtObsR lam (R μ α) α := rfl
      dsimp only at hR_ode
      rw [hdefR] at hR_ode
      rw [hdefc]
      linarith only [hpoly_ode, hR_ode]
    exact h1
  · intro μ hμ α hα
    dsimp only [c, wtObs]
    have h1 : |∑ j ∈ Finset.range q, (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α| ≤
        ∑ j ∈ Finset.range q, M * Cj j := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hfac : (1 : ℝ) ≤ (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
      rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < (Nat.factorial j : ℝ) by linarith only [hfac])]
      exact mul_le_mul ((div_le_self (abs_nonneg _) hfac).trans (hg_bd μ hμ α hα j (Nat.le_of_lt (Finset.mem_range.mp hj)) 0 h0_mem))
        (hCj_bd j α hα).1 (abs_nonneg _) hM
    have h2 : |wtObsR lam (R μ α) α| ≤ M * (Real.sqrt α0) ^ q := by
      unfold wtObsR; split_ifs with hαpos
      · have haR : Real.sqrt α ≤ R0 := by
          have hsq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hαpos.le
          nlinarith only [hsq, hα.2, h4α0, Real.sqrt_nonneg α, hR0]
        have hwm := wtMean_abs_le hlam ((hR_J.1 (μ, α) ⟨hμ, hα⟩).continuousOn.mono (Icc_subset_Icc (by linarith only [haR]) haR))
          (fun s hs => by
            have h1 : |R μ α s| ≤ M * |s| ^ q := by
              simpa [iteratedDerivWithin_zero] using hR_bd μ hμ α hα 0 (Nat.zero_le _) s
                ⟨by linarith only [hs.1, haR], hs.2.trans haR⟩
            exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) q) hM))
        have h1' : (Real.sqrt α) ^ q ≤ (Real.sqrt α0) ^ q :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hα.2) q
        exact hwm.trans (mul_le_mul_of_nonneg_left h1' hM)
      · rw [abs_zero]; positivity
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · intro μ hμ α hα
    have hudα : UniqueDiffOn ℝ (Icc (-α0) α0) := uniqueDiffOn_Icc (by linarith only [hα0])
    have hpoly_d : HasDerivWithinAt (fun β => ∑ j ∈ Finset.range q,
        (iteratedDerivWithin j (g μ β) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j β)
        (∑ j ∈ Finset.range q, ((iteratedDerivWithin j (gα μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α +
          (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * deriv (wtPolyC lam j) α))
        (Icc (-α0) α0) α := by
      have hsum : ∀ N : ℕ, N ≤ q → HasDerivWithinAt (fun β => ∑ j ∈ Finset.range N,
          (iteratedDerivWithin j (g μ β) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j β)
          (∑ j ∈ Finset.range N, ((iteratedDerivWithin j (gα μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α +
            (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * deriv (wtPolyC lam j) α))
          (Icc (-α0) α0) α := by
        intro N; induction N with
        | zero => intro _; simpa using hasDerivWithinAt_const α (Icc (-α0) α0) (0 : ℝ)
        | succ N ihN =>
          intro hNq
          have h1 := (hg0_dα μ hμ N (Nat.lt_of_succ_le hNq) α hα).div_const (Nat.factorial N : ℝ)
          have h2 : HasDerivWithinAt (wtPolyC lam N) (deriv (wtPolyC lam N) α) (Icc (-α0) α0) α :=
            ((wtPolyC_contDiff lam N 1).differentiable one_ne_zero α).hasDerivAt.hasDerivWithinAt
          rw [Finset.sum_range_succ]
          exact ((ihN (Nat.le_of_succ_le hNq)).add (h1.mul h2)).congr (fun β _ => Finset.sum_range_succ _ N) (Finset.sum_range_succ _ N)
      exact hsum q le_rfl
    have hobs_d : HasDerivWithinAt (fun β => wtObsR lam (R μ β) β)
        (derivWithin (fun β => wtObsR lam (R μ β) β) (Icc (-α0) α0) α) (Icc (-α0) α0) α :=
      ((hobsR_C1 μ hμ).1.differentiableOn one_ne_zero α hα).hasDerivWithinAt
    have hc_d : derivWithin (c μ) (Icc (-α0) α0) α =
        (∑ j ∈ Finset.range q, ((iteratedDerivWithin j (gα μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α +
          (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * deriv (wtPolyC lam j) α)) +
        derivWithin (fun β => wtObsR lam (R μ β) β) (Icc (-α0) α0) α :=
      (hpoly_d.add hobs_d).derivWithin (hudα α hα)
    rw [hc_d]
    have h1 : |∑ j ∈ Finset.range q, ((iteratedDerivWithin j (gα μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyC lam j α +
        (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * deriv (wtPolyC lam j) α)| ≤
        ∑ j ∈ Finset.range q, (Mα * Cj j + M * Cj' j) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hj_le : j ≤ q := Nat.le_of_lt (Finset.mem_range.mp hj)
      have hfac : (1 : ℝ) ≤ (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < (Nat.factorial j : ℝ) by linarith only [hfac])]
        exact mul_le_mul ((div_le_self (abs_nonneg _) hfac).trans (hgα_bd μ hμ α hα j hj_le 0 h0_mem))
          (hCj_bd j α hα).1 (abs_nonneg _) hMα
      · rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < (Nat.factorial j : ℝ) by linarith only [hfac])]
        exact mul_le_mul ((div_le_self (abs_nonneg _) hfac).trans (hg_bd μ hμ α hα j hj_le 0 h0_mem))
          (hCj_bd j α hα).2 (abs_nonneg _) hM
    exact (abs_add_le _ _).trans (add_le_add h1 ((hobsR_C1 μ hμ).2 α hα))
  · intro μ hμ α hα i hi x hx
    have hpoly_cd : ContDiffOn ℝ (i : WithTop ℕ∞) (fun y => ∑ j ∈ Finset.range q,
        (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j y α) (Icc (-R0) R0) :=
      (hpolyB_J.1 (μ, α) ⟨hμ, hα⟩).of_le (by exact_mod_cast hi)
    have hsolR_cd : ContDiffOn ℝ (i : WithTop ℕ∞) (wtSolR lam (R μ α) α) (Icc (-R0) R0) :=
      ((hCm hM (hR_J.1 (μ, α) ⟨hμ, hα⟩) (hR_bd μ hμ α hα) α hα).1).of_le (by exact_mod_cast hi)
    dsimp only [b, wtSol]
    rw [iteratedDerivWithin_fun_add hx hud (hpoly_cd x hx) (hsolR_cd x hx)]
    have h1 : |iteratedDerivWithin i (fun y => ∑ j ∈ Finset.range q,
        (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j y α) (Icc (-R0) R0) x| ≤
        ∑ j ∈ Finset.range q, M * Bj' j := by
      have hsum : ∀ N : ℕ, N ≤ q → |iteratedDerivWithin i (fun y => ∑ j ∈ Finset.range N,
          (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j y α) (Icc (-R0) R0) x| ≤
          ∑ j ∈ Finset.range N, M * Bj' j := by
        intro N; induction N with
        | zero =>
          intro _
          have h0 : iteratedDerivWithin i (fun _ : ℝ => (0 : ℝ)) (Icc (-R0) R0) x = 0 := by
            clear hpoly_cd hsolR_cd hi
            induction i generalizing x with
            | zero => simp
            | succ i ihi =>
              rw [iteratedDerivWithin_succ']
              have h0' : EqOn (derivWithin (fun _ : ℝ => (0 : ℝ)) (Icc (-R0) R0)) (fun _ => 0) (Icc (-R0) R0) :=
                fun y hy => (hasDerivWithinAt_const y (Icc (-R0) R0) _).derivWithin (hud y hy)
              rw [iteratedDerivWithin_congr h0' hx]
              exact ihi x hx
          simp [h0]
        | succ N ihN =>
          intro hNq
          have hsum_cd : ContDiffOn ℝ (i : WithTop ℕ∞) (fun y => ∑ j ∈ Finset.range N,
              (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j y α) (Icc (-R0) R0) :=
            ContDiffOn.sum fun j _ => contDiffOn_const.mul ((wtPolyB_contDiff lam j α i).contDiffOn)
          have hterm_cd : ContDiffOn ℝ (i : WithTop ℕ∞) (fun y =>
              (iteratedDerivWithin N (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial N : ℝ)) * wtPolyB lam N y α) (Icc (-R0) R0) :=
            contDiffOn_const.mul ((wtPolyB_contDiff lam N α i).contDiffOn)
          have heq : (fun y => ∑ j ∈ Finset.range (N + 1),
              (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j y α) =
              fun y => (∑ j ∈ Finset.range N, (iteratedDerivWithin j (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial j : ℝ)) * wtPolyB lam j y α) +
                (iteratedDerivWithin N (g μ α) (Icc (-R0) R0) 0 / (Nat.factorial N : ℝ)) * wtPolyB lam N y α := by
            ext y; exact Finset.sum_range_succ _ N
          rw [heq, iteratedDerivWithin_fun_add hx hud (hsum_cd x hx) (hterm_cd x hx), Finset.sum_range_succ]
          refine (abs_add_le _ _).trans (add_le_add (ihN (Nat.le_of_succ_le hNq)) ?_)
          have hfac : (1 : ℝ) ≤ (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
          rw [iteratedDerivWithin_const_mul_field, abs_mul, abs_div,
            abs_of_pos (show (0 : ℝ) < (Nat.factorial N : ℝ) by linarith only [hfac])]
          exact mul_le_mul ((div_le_self (abs_nonneg _) hfac).trans (hg_bd μ hμ α hα N (Nat.le_of_succ_le hNq) 0 h0_mem))
            (hBj'_bd N α hα i hi x hx) (abs_nonneg _) hM
      exact hsum q le_rfl
    have h2 : |iteratedDerivWithin i (wtSolR lam (R μ α) α) (Icc (-R0) R0) x| ≤
        Cb_r * M * (max (max R0 (Real.sqrt α0)) 1) ^ (q - 1) := by
      have hbd := (hCm hM (hR_J.1 (μ, α) ⟨hμ, hα⟩) (hR_bd μ hμ α hα) α hα).2.2 i hi x hx
      have hρ_le : max |x| (Real.sqrt |α|) ≤ max (max R0 (Real.sqrt α0)) 1 :=
        (max_le_max (abs_le.mpr hx) (Real.sqrt_le_sqrt (abs_le.mpr hα))).trans (le_max_left _ _)
      have hmax_le : (max |x| (Real.sqrt |α|)) ^ (q - 1 - i) ≤ (max (max R0 (Real.sqrt α0)) 1) ^ (q - 1) :=
        (pow_le_pow_left₀ (le_trans (abs_nonneg x) (le_max_left _ _)) hρ_le (q - 1 - i)).trans
          (pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le (q - 1) i))
      exact hbd.trans (mul_le_mul_of_nonneg_left hmax_le (mul_nonneg hCb_r hM))
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.wt_transport_solve_JointC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wt_transport_solve_JointC

end FormalResearch.JacobiEigenvectors.Charts
