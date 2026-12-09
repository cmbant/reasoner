module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Setting.JacobiFamily
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeber
public import FormalResearch.JacobiEigenvectors.TheoremA.GeometrySoftUnif
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordSoftModel
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWTGreen
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWTDeriv
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordFlow

/-!
# Paper J, Phase II (WP4): Joint `C^n` toolkit, analytic factor `pcA`, and Morse coordinate

Provides:
* `JointC`: a compact closure toolkit for parameter-dependent `C^n` functions on `[a, b]` with
  jointly continuous derivatives up to order `n` (addition, multiplication, composition, fixed
  `C^n` post-composition, differentiation, unit-interval integration, and `C^n` 1D inversion).
* `pcA`: the analytic function `v ↦ ∫_0^1 (1 + v s^2 / 4)^{-1/2} ds` on `(-4, ∞)`, with its
  exact identities `√v * pcA v = arccoshR (1 + v / 2)` (`v ≥ 0`) and
  `√(-v) * pcA v = arccos (1 + v / 2)` (`-4 < v ≤ 0`).
* `exists_morse_pc_data`: constructs the 1D Morse coordinate `t(μ, x)` near the fold `u_c(μ)`
  from `HypOn F K` and `PrincipalReg F K 8`, its inverse `x_of_t(μ, τ)`, and the smooth positive
  factor `K(μ, α, τ)` feeding `exists_moser_pc_coord` (`Charts/PCCoordMoser.lean`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

/-! ### Section 1: Joint `C^n` regularity toolkit on compact intervals -/

/-- Parameter-dependent `C^n` regularity on `Icc a b` with jointly continuous derivatives up to
order `n` on `K ×ˢ Icc a b`. -/
def JointC {P : Type*} [TopologicalSpace P] (K : Set P) (a b : ℝ) (n : ℕ) (f : P → ℝ → ℝ) : Prop :=
  (∀ μ ∈ K, ContDiffOn ℝ (n : WithTop ℕ∞) (f μ) (Icc a b)) ∧
  ∀ i ≤ n, ContinuousOn (fun p : P × ℝ => iteratedDerivWithin i (f p.1) (Icc a b) p.2) (K ×ˢ Icc a b)

lemma JointC.of_le {P : Type*} [TopologicalSpace P] {K : Set P} {a b : ℝ} {m n : ℕ}
    {f : P → ℝ → ℝ} (hmn : m ≤ n) (hf : JointC K a b n f) : JointC K a b m f :=
  ⟨fun μ hμ => (hf.1 μ hμ).of_le (by exact_mod_cast hmn), fun i hi => hf.2 i (hi.trans hmn)⟩

lemma JointC.continuousOn {P : Type*} [TopologicalSpace P] {K : Set P} {a b : ℝ} {n : ℕ}
    {f : P → ℝ → ℝ} (hf : JointC K a b n f) :
    ContinuousOn (fun p : P × ℝ => f p.1 p.2) (K ×ˢ Icc a b) := by
  simpa only [iteratedDerivWithin_zero] using hf.2 0 (Nat.zero_le n)

lemma JointC.congr {P : Type*} [TopologicalSpace P] {K : Set P} {a b : ℝ} {n : ℕ}
    {f g : P → ℝ → ℝ} (hf : JointC K a b n f)
    (heq : ∀ μ ∈ K, ∀ x ∈ Icc a b, g μ x = f μ x) : JointC K a b n g := by
  refine ⟨fun μ hμ => (hf.1 μ hμ).congr (heq μ hμ), fun i hi => ?_⟩
  refine (hf.2 i hi).congr ?_
  rintro ⟨μ, x⟩ ⟨hμ, hx⟩
  exact iteratedDerivWithin_congr (heq μ hμ) hx

lemma JointC.deriv' {P : Type*} [TopologicalSpace P] {K : Set P} {a b : ℝ} {n : ℕ}
    {f : P → ℝ → ℝ} (hab : a < b) (hf : JointC K a b (n + 1) f) :
    JointC K a b n (fun μ => derivWithin (f μ) (Icc a b)) := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨fun μ hμ => (hf.1 μ hμ).derivWithin hud (by norm_cast), fun i hi => ?_⟩
  refine (hf.2 (i + 1) (Nat.succ_le_succ hi)).congr ?_
  rintro ⟨μ, x⟩ ⟨_, _⟩
  exact (congrFun (iteratedDerivWithin_succ' (n := i) (f := f μ) (s := Icc a b)) x).symm

lemma JointC.of_deriv {P : Type*} [TopologicalSpace P] {K : Set P} {a b : ℝ} {n : ℕ}
    {f : P → ℝ → ℝ}
    (hcd : ∀ μ ∈ K, ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (f μ) (Icc a b))
    (h0 : ContinuousOn (fun p : P × ℝ => f p.1 p.2) (K ×ˢ Icc a b))
    (hd : JointC K a b n (fun μ => derivWithin (f μ) (Icc a b))) :
    JointC K a b (n + 1) f := by
  refine ⟨hcd, fun i hi => ?_⟩
  cases i with
  | zero => simpa only [iteratedDerivWithin_zero] using h0
  | succ j =>
    refine (hd.2 j (Nat.le_of_succ_le_succ hi)).congr ?_
    rintro ⟨μ, x⟩ ⟨_, _⟩
    exact congrFun (iteratedDerivWithin_succ' (n := j) (f := f μ) (s := Icc a b)) x

lemma JointC.const {P : Type*} [TopologicalSpace P] {K : Set P} {a b : ℝ} (hab : a < b)
    (n : ℕ) {c : P → ℝ} (hc : ContinuousOn c K) : JointC K a b n (fun μ _ => c μ) := by
  have hc_prod : ContinuousOn (fun p : P × ℝ => c p.1) (K ×ˢ Icc a b) :=
    hc.comp continuousOn_fst (fun p hp => hp.1)
  induction n with
  | zero =>
    refine ⟨fun _ _ => contDiffOn_const, fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simpa only [iteratedDerivWithin_zero] using hc_prod
  | succ n _ =>
    refine JointC.of_deriv (fun _ _ => contDiffOn_const) hc_prod ?_
    have h0 : JointC K a b n (fun _ _ => (0 : ℝ)) := by
      refine ⟨fun _ _ => contDiffOn_const, fun i _ => ?_⟩
      refine (continuousOn_const (c := (0 : ℝ))).congr ?_
      rintro ⟨μ, x⟩ ⟨_, hx⟩
      cases i with
      | zero => simp
      | succ j =>
        dsimp only
        rw [congrFun (iteratedDerivWithin_succ' (n := j) (f := fun _ : ℝ => (0 : ℝ)) (s := Icc a b)) x]
        have hzd : ∀ m : ℕ, ∀ y ∈ Icc a b, iteratedDerivWithin m (fun _ : ℝ => (0 : ℝ)) (Icc a b) y = 0 := by
          intro m
          induction m with
          | zero => intro y _; simp
          | succ m ihm =>
            intro y hy
            rw [congrFun (iteratedDerivWithin_succ' (n := m) (f := fun _ : ℝ => (0 : ℝ)) (s := Icc a b)) y]
            have heq : EqOn (derivWithin (fun _ : ℝ => (0 : ℝ)) (Icc a b)) (fun _ => 0) (Icc a b) :=
              fun z hz => (hasDerivWithinAt_const z (Icc a b) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hab z hz)
            rw [iteratedDerivWithin_congr heq hy]
            exact ihm y hy
        rw [iteratedDerivWithin_congr (fun z hz =>
          (hasDerivWithinAt_const z (Icc a b) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hab z hz)) hx]
        exact hzd j x hx
    exact h0.congr (fun μ _ x hx =>
      (hasDerivWithinAt_const x (Icc a b) (c μ)).derivWithin (uniqueDiffOn_Icc hab x hx))

lemma JointC.id {P : Type*} [TopologicalSpace P] {K : Set P} {a b : ℝ} (hab : a < b) (n : ℕ) :
    JointC K a b n (fun _ x => x) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => contDiffOn_id, fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simpa only [iteratedDerivWithin_zero] using continuousOn_snd
  | succ n _ =>
    refine JointC.of_deriv (fun _ _ => contDiffOn_id) continuousOn_snd ?_
    exact (JointC.const hab n (continuousOn_const (c := (1 : ℝ)))).congr (fun _ _ x hx =>
      (hasDerivWithinAt_id x (Icc a b)).derivWithin (uniqueDiffOn_Icc hab x hx))

lemma JointC.add {P : Type*} [TopologicalSpace P] {K : Set P} {a b : ℝ} (hab : a < b) :
    ∀ {n : ℕ} {f g : P → ℝ → ℝ}, JointC K a b n f → JointC K a b n g →
      JointC K a b n (fun μ x => f μ x + g μ x) := by
  intro n
  induction n with
  | zero =>
    intro f g hf hg
    refine ⟨fun μ hμ => (hf.1 μ hμ).add (hg.1 μ hμ), fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simp only [iteratedDerivWithin_zero]
    exact hf.continuousOn.add hg.continuousOn
  | succ n ih =>
    intro f g hf hg
    have hud := uniqueDiffOn_Icc hab
    refine JointC.of_deriv (fun μ hμ => (hf.1 μ hμ).add (hg.1 μ hμ))
      (hf.continuousOn.add hg.continuousOn) ?_
    refine (ih (hf.deriv' hab) (hg.deriv' hab)).congr (fun μ hμ x hx => ?_)
    have hfd : HasDerivWithinAt (f μ) (derivWithin (f μ) (Icc a b) x) (Icc a b) x :=
      (((hf.1 μ hμ).of_le (by exact_mod_cast Nat.succ_pos n)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hgd : HasDerivWithinAt (g μ) (derivWithin (g μ) (Icc a b) x) (Icc a b) x :=
      (((hg.1 μ hμ).of_le (by exact_mod_cast Nat.succ_pos n)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    exact (hfd.add hgd).derivWithin (hud x hx)

lemma JointC.neg {P : Type*} [TopologicalSpace P] {K : Set P} {a b : ℝ} (hab : a < b) :
    ∀ {n : ℕ} {f : P → ℝ → ℝ}, JointC K a b n f → JointC K a b n (fun μ x => -f μ x) := by
  intro n
  induction n with
  | zero =>
    intro f hf
    refine ⟨fun μ hμ => (hf.1 μ hμ).neg, fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simp only [iteratedDerivWithin_zero]
    exact hf.continuousOn.neg
  | succ n ih =>
    intro f hf
    have hud := uniqueDiffOn_Icc hab
    refine JointC.of_deriv (fun μ hμ => (hf.1 μ hμ).neg) hf.continuousOn.neg ?_
    refine (ih (hf.deriv' hab)).congr (fun μ hμ x hx => ?_)
    have hfd : HasDerivWithinAt (f μ) (derivWithin (f μ) (Icc a b) x) (Icc a b) x :=
      (((hf.1 μ hμ).of_le (by exact_mod_cast Nat.succ_pos n)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    exact hfd.neg.derivWithin (hud x hx)

lemma JointC.sub {P : Type*} [TopologicalSpace P] {K : Set P} {a b : ℝ} (hab : a < b) {n : ℕ}
    {f g : P → ℝ → ℝ} (hf : JointC K a b n f) (hg : JointC K a b n g) :
    JointC K a b n (fun μ x => f μ x - g μ x) := by
  simpa only [sub_eq_add_neg] using hf.add hab (hg.neg hab)

lemma JointC.mul {P : Type*} [TopologicalSpace P] {K : Set P} {a b : ℝ} (hab : a < b) :
    ∀ {n : ℕ} {f g : P → ℝ → ℝ}, JointC K a b n f → JointC K a b n g →
      JointC K a b n (fun μ x => f μ x * g μ x) := by
  intro n
  induction n with
  | zero =>
    intro f g hf hg
    refine ⟨fun μ hμ => (hf.1 μ hμ).mul (hg.1 μ hμ), fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simp only [iteratedDerivWithin_zero]
    exact hf.continuousOn.mul hg.continuousOn
  | succ n ih =>
    intro f g hf hg
    have hud := uniqueDiffOn_Icc hab
    refine JointC.of_deriv (fun μ hμ => (hf.1 μ hμ).mul (hg.1 μ hμ))
      (hf.continuousOn.mul hg.continuousOn) ?_
    have h1 := ih (hf.deriv' hab) (hg.of_le (Nat.le_succ n))
    have h2 := ih (hf.of_le (Nat.le_succ n)) (hg.deriv' hab)
    refine (h1.add hab h2).congr (fun μ hμ x hx => ?_)
    have hfd : HasDerivWithinAt (f μ) (derivWithin (f μ) (Icc a b) x) (Icc a b) x :=
      (((hf.1 μ hμ).of_le (by exact_mod_cast Nat.succ_pos n)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hgd : HasDerivWithinAt (g μ) (derivWithin (g μ) (Icc a b) x) (Icc a b) x :=
      (((hg.1 μ hμ).of_le (by exact_mod_cast Nat.succ_pos n)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    exact (hfd.mul hgd).derivWithin (hud x hx)

lemma JointC.subinterval {P : Type*} [TopologicalSpace P] {K : Set P} {a b A B : ℝ}
    (hab : a < b) (ha : A ≤ a) (hb : b ≤ B) {n : ℕ} {f : P → ℝ → ℝ}
    (hf : JointC K A B n f) : JointC K a b n f := by
  have hsub : Icc a b ⊆ Icc A B := Icc_subset_Icc ha hb
  have hAB : A < B := lt_of_le_of_lt ha (lt_of_lt_of_le hab hb)
  refine ⟨fun μ hμ => (hf.1 μ hμ).mono hsub, fun i hi => ?_⟩
  refine ((hf.2 i hi).mono (prod_mono Subset.rfl hsub)).congr ?_
  rintro ⟨μ, x⟩ ⟨hμ, hx⟩
  exact iteratedDerivWithin_Icc_subset hab hAB hsub ((hf.1 μ hμ).of_le (by exact_mod_cast hi)) hx

lemma JointC.comp {P : Type*} [TopologicalSpace P] {K : Set P} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    ∀ {n : ℕ} {f g : P → ℝ → ℝ}, JointC K c d n f → JointC K a b n g →
      (∀ μ ∈ K, ∀ x ∈ Icc a b, g μ x ∈ Icc c d) →
      JointC K a b n (fun μ x => f μ (g μ x)) := by
  intro n
  induction n with
  | zero =>
    intro f g hf hg hmaps
    refine ⟨fun μ hμ => (hf.1 μ hμ).comp (hg.1 μ hμ) (hmaps μ hμ), fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simp only [iteratedDerivWithin_zero]
    exact hf.continuousOn.comp (continuousOn_fst.prodMk hg.continuousOn) (fun p hp => ⟨hp.1, hmaps p.1 hp.1 p.2 hp.2⟩)
  | succ n ih =>
    intro f g hf hg hmaps
    have hud := uniqueDiffOn_Icc hab
    refine JointC.of_deriv (fun μ hμ => (hf.1 μ hμ).comp (hg.1 μ hμ) (hmaps μ hμ))
      (hf.continuousOn.comp (continuousOn_fst.prodMk hg.continuousOn)
        (fun p hp => ⟨hp.1, hmaps p.1 hp.1 p.2 hp.2⟩)) ?_
    have hcomp := ih (hf.deriv' hcd) (hg.of_le (Nat.le_succ n)) hmaps
    refine (hcomp.mul hab (hg.deriv' hab)).congr (fun μ hμ x hx => ?_)
    have hfd : HasDerivWithinAt (f μ) (derivWithin (f μ) (Icc c d) (g μ x)) (Icc c d) (g μ x) :=
      (((hf.1 μ hμ).of_le (by exact_mod_cast Nat.succ_pos n)).differentiableOn one_ne_zero (g μ x) (hmaps μ hμ x hx)).hasDerivWithinAt
    have hgd : HasDerivWithinAt (g μ) (derivWithin (g μ) (Icc a b) x) (Icc a b) x :=
      (((hg.1 μ hμ).of_le (by exact_mod_cast Nat.succ_pos n)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    exact (hfd.comp x hgd (hmaps μ hμ)).derivWithin (hud x hx)

lemma JointC.comp_fixed {P : Type*} [TopologicalSpace P] {K : Set P} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) {n : ℕ} {φ : ℝ → ℝ} {g : P → ℝ → ℝ}
    (hφ : ContDiffOn ℝ (n : WithTop ℕ∞) φ (Icc c d)) (hg : JointC K a b n g)
    (hmaps : ∀ μ ∈ K, ∀ x ∈ Icc a b, g μ x ∈ Icc c d) :
    JointC K a b n (fun μ x => φ (g μ x)) := by
  have hf : JointC K c d n (fun _ => φ) := by
    refine ⟨fun _ _ => hφ, fun i hi => ?_⟩
    have hci : ContinuousOn (iteratedDerivWithin i φ (Icc c d)) (Icc c d) :=
      hφ.continuousOn_iteratedDerivWithin (by exact_mod_cast hi) (uniqueDiffOn_Icc hcd)
    exact hci.comp continuousOn_snd (fun p hp => hp.2)
  exact hf.comp hab hcd hg hmaps

/-- Continuity of a parametric integral over `[0, 1]` on an arbitrary topological parameter space. -/
lemma continuousOn_integral_unit_param {Q : Type*} [TopologicalSpace Q] {S : Set Q}
    {G : Q → ℝ → ℝ} (hG : ContinuousOn (fun p : Q × ℝ => G p.1 p.2) (S ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun q => ∫ s in (0 : ℝ)..1, G q s) S := by
  intro q0 hq0
  show Tendsto (fun q => ∫ s in (0 : ℝ)..1, G q s) (𝓝[S] q0) (𝓝 (∫ s in (0 : ℝ)..1, G q0 s))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htube : ∀ᶠ q in 𝓝[S] q0, ∀ t ∈ Icc (0 : ℝ) 1, |G q t - G q0 t| < ε / 2 := by
    have hpt : ∀ s ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝[S] q0, ∃ V : Set ℝ, IsOpen V ∧ s ∈ V ∧
        ∀ q ∈ U, ∀ t ∈ V ∩ Icc (0 : ℝ) 1, |G q t - G q0 s| < ε / 4 := by
      intro s hs
      have hc := Metric.tendsto_nhds.mp (hG (q0, s) ⟨hq0, hs⟩) (ε / 4) (by positivity)
      rw [nhdsWithin_prod_eq, Filter.eventually_prod_iff] at hc
      obtain ⟨p1, hp1, p2, hp2, h⟩ := hc
      obtain ⟨V, hVo, hsV, hVsub⟩ := mem_nhdsWithin.mp hp2
      exact ⟨{q | p1 q}, hp1, V, hVo, hsV, fun q hq t ht => by
        simpa [Real.dist_eq] using h hq (hVsub ht)⟩
    choose U hU V hVo hsV hbd using hpt
    set V' : ℝ → Set ℝ := fun s => if h : s ∈ Icc (0 : ℝ) 1 then V s h else ∅
    set U' : ℝ → Set Q := fun s => if h : s ∈ Icc (0 : ℝ) 1 then U s h else univ
    have hV'o : ∀ s ∈ Icc (0 : ℝ) 1, IsOpen (V' s) := fun s hs => by
      change IsOpen (if h : s ∈ Icc (0 : ℝ) 1 then V s h else ∅)
      simp only [hs, ↓reduceDIte]; exact hVo s hs
    have hV'cov : Icc (0 : ℝ) 1 ⊆ ⋃ s ∈ Icc (0 : ℝ) 1, V' s := fun s hs =>
      mem_biUnion hs (by
        change s ∈ (if h : s ∈ Icc (0 : ℝ) 1 then V s h else ∅)
        simp only [hs, ↓reduceDIte]; exact hsV s hs)
    obtain ⟨F, hFsub, hFfin, hFcov⟩ := isCompact_Icc.elim_finite_subcover_image hV'o hV'cov
    have hUfin : ⋂ s ∈ F, U' s ∈ 𝓝[S] q0 :=
      (Filter.biInter_mem hFfin).mpr (fun s hs => by
        have hsI : s ∈ Icc (0 : ℝ) 1 := hFsub hs
        change (if h : s ∈ Icc (0 : ℝ) 1 then U s h else univ) ∈ 𝓝[S] q0
        simp only [hsI, ↓reduceDIte]; exact hU s hsI)
    filter_upwards [hUfin, self_mem_nhdsWithin] with q hq _ t ht
    obtain ⟨s, hsF, htV'⟩ := mem_iUnion₂.mp (hFcov ht)
    have hsI : s ∈ Icc (0 : ℝ) 1 := hFsub hsF
    have htV : t ∈ V s hsI := by
      change t ∈ (if h : s ∈ Icc (0 : ℝ) 1 then V s h else ∅) at htV'
      simpa only [hsI, ↓reduceDIte] using htV'
    have hqU : q ∈ U s hsI := by
      have h1 := mem_iInter₂.mp hq s hsF
      change q ∈ (if h : s ∈ Icc (0 : ℝ) 1 then U s h else univ) at h1
      simpa only [hsI, ↓reduceDIte] using h1
    have h1 := hbd s hsI q hqU t ⟨htV, ht⟩
    have h2 := hbd s hsI q0 (mem_of_mem_nhdsWithin hq0 (hU s hsI)) t ⟨htV, ht⟩
    have htri := abs_sub_le (G q t) (G q0 s) (G q0 t)
    rw [abs_sub_comm (G q0 s)] at htri
    linarith
  filter_upwards [htube, self_mem_nhdsWithin] with q hq hqS
  rw [Real.dist_eq]
  have hint_q : IntervalIntegrable (G q) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hG.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hqS, hs⟩)
  have hint_q0 : IntervalIntegrable (G q0) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hG.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hq0, hs⟩)
  rw [← intervalIntegral.integral_sub hint_q hint_q0]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s => G q s - G q0 s) (C := ε / 2) (fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      simpa [Real.norm_eq_abs] using (hq s ⟨hs.1.le, hs.2⟩).le)
  simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hle
  linarith

lemma JointC.integral_unit {P : Type*} [TopologicalSpace P] {K : Set P} {a b : ℝ} (hab : a < b)
    {n : ℕ} {F : P → ℝ → ℝ → ℝ}
    (hF : JointC (K ×ˢ Icc (0 : ℝ) 1) a b n (fun p x => F p.1 x p.2)) :
    JointC K a b n (fun μ x => ∫ s in (0 : ℝ)..1, F μ x s) := by
  have hpt : ∀ μ ∈ K, ContDiffOn ℝ (n : WithTop ℕ∞) (fun x => ∫ s in (0 : ℝ)..1, F μ x s) (Icc a b) ∧
      ∀ i ≤ n, ∀ x ∈ Icc a b,
        iteratedDerivWithin i (fun y => ∫ s in (0 : ℝ)..1, F μ y s) (Icc a b) x =
          ∫ s in (0 : ℝ)..1, iteratedDerivWithin i (fun y => F μ y s) (Icc a b) x := fun μ hμ => by
    refine contDiffOn_integral_Icc hab n (fun x s => F μ x s)
      (fun s hs => hF.1 (μ, s) ⟨hμ, hs⟩) (fun i hi => ?_)
    have hci := hF.2 i hi
    exact hci.comp (continuousOn_const.prodMk continuousOn_snd |>.prodMk continuousOn_fst)
      (fun p hp => ⟨⟨hμ, hp.2⟩, hp.1⟩)
  refine ⟨fun μ hμ => (hpt μ hμ).1, fun i hi => ?_⟩
  have hci : ContinuousOn (fun q : (P × ℝ) × ℝ =>
      iteratedDerivWithin i (fun y => F q.1.1 y q.2) (Icc a b) q.1.2) ((K ×ˢ Icc a b) ×ˢ Icc 0 1) :=
    (hF.2 i hi).comp
      (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)).continuousOn
      (fun q hq => ⟨⟨hq.1.1, hq.2⟩, hq.1.2⟩)
  exact (continuousOn_integral_unit_param hci).congr (fun p hp => (hpt p.1 hp.1).2 i hi p.2 hp.2)

/-- `C^n` 1D inversion with joint continuity of all derivatives up to order `n`. -/
lemma JointC.inv1D {P : Type*} [TopologicalSpace P] {K : Set P} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) {n : ℕ} (hn : 1 ≤ n)
    {t u : P → ℝ → ℝ} (ht : JointC K a b n t)
    (ht'_pos : ∀ μ ∈ K, ∀ x ∈ Icc a b, 0 < derivWithin (t μ) (Icc a b) x)
    (hu_mem : ∀ μ ∈ K, ∀ y ∈ Icc c d, u μ y ∈ Ioo a b)
    (htu : ∀ μ ∈ K, ∀ y ∈ Icc c d, t μ (u μ y) = y)
    (hu_cont : ContinuousOn (fun p : P × ℝ => u p.1 p.2) (K ×ˢ Icc c d)) :
    JointC K c d n u ∧
    ∀ μ ∈ K, ∀ y ∈ Icc c d,
      derivWithin (u μ) (Icc c d) y = (derivWithin (t μ) (Icc a b) (u μ y))⁻¹ := by
  have hud_cd := uniqueDiffOn_Icc hcd
  have hcd_u : ∀ μ ∈ K, ContDiffOn ℝ (n : WithTop ℕ∞) (u μ) (Icc c d) ∧
      ∀ y ∈ Icc c d, derivWithin (u μ) (Icc c d) y = (derivWithin (t μ) (Icc a b) (u μ y))⁻¹ := by
    intro μ hμ
    have htu_cd : ∀ y ∈ Icc c d, ContDiffWithinAt ℝ (n : WithTop ℕ∞) (u μ) (Icc c d) y ∧
        HasDerivWithinAt (u μ) (derivWithin (t μ) (Icc a b) (u μ y))⁻¹ (Icc c d) y := by
      intro y hy
      set x := u μ y
      have hx_ioo : x ∈ Ioo a b := hu_mem μ hμ y hy
      have hx_icc : x ∈ Icc a b := ⟨hx_ioo.1.le, hx_ioo.2.le⟩
      have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx_ioo.1 hx_ioo.2
      have ht_at : ContDiffAt ℝ (n : WithTop ℕ∞) (t μ) x := (ht.1 μ hμ x hx_icc).contDiffAt hnhds
      have ht'_eq : deriv (t μ) x = derivWithin (t μ) (Icc a b) x :=
        (derivWithin_of_mem_nhds hnhds).symm
      have ht'_ne : deriv (t μ) x ≠ 0 := by rw [ht'_eq]; exact (ht'_pos μ hμ x hx_icc).ne'
      have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have ht_hd : HasDerivAt (t μ) (deriv (t μ) x) x :=
        (ht_at.differentiableAt hn0).hasDerivAt
      have hstrict : HasStrictDerivAt (t μ) (deriv (t μ) x) x := by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
          (ht_at.hasStrictFDerivAt ht_hd.hasFDerivAt hn0).hasStrictDerivAt
      set g := hstrict.localInverse (t μ) (deriv (t μ) x) x ht'_ne
      have hg_cd : ContDiffAt ℝ (n : WithTop ℕ∞) g y := by
        rw [← htu μ hμ y hy]
        exact ht_at.to_localInverse (hstrict.hasStrictFDerivAt_equiv ht'_ne).hasFDerivAt hn0
      have hg_d : HasDerivAt g (deriv (t μ) x)⁻¹ y := by
        rw [← htu μ hμ y hy]
        exact hstrict.to_localInverse ht'_ne |>.hasDerivAt
      have hev_t : ∀ᶠ z in 𝓝 x, g (t μ z) = z := hstrict.eventually_left_inverse ht'_ne
      have hu_c_y : ContinuousWithinAt (u μ) (Icc c d) y :=
        (hu_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨hμ, hz⟩)) y hy
      have hev_u : ∀ᶠ z in 𝓝[Icc c d] y, u μ z = g z := by
        filter_upwards [hu_c_y.eventually hev_t, self_mem_nhdsWithin] with z hz hzm
        rw [← hz, htu μ hμ z hzm]
      refine ⟨hg_cd.contDiffWithinAt.congr_of_eventuallyEq hev_u (hev_u.self_of_nhdsWithin hy), ?_⟩
      rw [← ht'_eq]
      exact hg_d.hasDerivWithinAt.congr_of_eventuallyEq hev_u (hev_u.self_of_nhdsWithin hy)
    exact ⟨fun y hy => (htu_cd y hy).1, fun y hy => (htu_cd y hy).2.derivWithin (hud_cd y hy)⟩
  -- Induction on m ≤ n for joint continuity of `iteratedDerivWithin m (u μ)`
  have hJ : ∀ m ≤ n, JointC K c d m u := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun μ hμ => (hcd_u μ hμ).1.of_le (by norm_cast), fun i hi => ?_⟩
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      simpa only [iteratedDerivWithin_zero] using hu_cont
    | succ m ih =>
      intro hm
      have hJm : JointC K c d m u := ih (Nat.le_of_succ_le hm)
      have ht' : JointC K a b m (fun μ => derivWithin (t μ) (Icc a b)) :=
        (ht.of_le hm).deriv' hab
      have ht'_comp : JointC K c d m (fun μ y => derivWithin (t μ) (Icc a b) (u μ y)) :=
        ht'.comp hcd hab hJm (fun μ hμ y hy => ⟨(hu_mem μ hμ y hy).1.le, (hu_mem μ hμ y hy).2.le⟩)
      have hinv : ∀ {k : ℕ} {g : P → ℝ → ℝ}, JointC K c d k g →
          (∀ μ ∈ K, ∀ y ∈ Icc c d, g μ y ≠ 0) → JointC K c d k (fun μ y => (g μ y)⁻¹) := by
        intro k
        induction k with
        | zero =>
          intro g hg hne
          refine ⟨fun μ hμ => (hg.1 μ hμ).inv (hne μ hμ), fun i hi => ?_⟩
          obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
          simp only [iteratedDerivWithin_zero]
          exact hg.continuousOn.inv₀ (fun p hp => hne p.1 hp.1 p.2 hp.2)
        | succ k ihk =>
          intro g hg hne
          refine JointC.of_deriv (fun μ hμ => (hg.1 μ hμ).inv (hne μ hμ))
            (hg.continuousOn.inv₀ (fun p hp => hne p.1 hp.1 p.2 hp.2)) ?_
          have hginv := ihk (hg.of_le (Nat.le_succ k)) hne
          have hrhs := ((hg.deriv' hcd).mul hcd (hginv.mul hcd hginv)).neg hcd
          refine hrhs.congr (fun μ hμ y hy => ?_)
          have hgd : HasDerivWithinAt (g μ) (derivWithin (g μ) (Icc c d) y) (Icc c d) y :=
            (((hg.1 μ hμ).of_le (by exact_mod_cast Nat.succ_pos k)).differentiableOn one_ne_zero y hy).hasDerivWithinAt
          have hdi : HasDerivWithinAt (fun z => (g μ z)⁻¹) (-derivWithin (g μ) (Icc c d) y / g μ y ^ 2) (Icc c d) y :=
            hgd.inv (hne μ hμ y hy)
          rw [hdi.derivWithin (hud_cd y hy)]
          ring
      refine JointC.of_deriv (fun μ hμ => (hcd_u μ hμ).1.of_le (by exact_mod_cast hm)) hu_cont ?_
      refine (hinv ht'_comp (fun μ hμ y hy =>
        (ht'_pos μ hμ (u μ y) ⟨(hu_mem μ hμ y hy).1.le, (hu_mem μ hμ y hy).2.le⟩).ne')).congr ?_
      exact fun μ hμ y hy => (hcd_u μ hμ).2 y hy
  exact ⟨hJ n le_rfl, fun μ hμ => (hcd_u μ hμ).2⟩

/-! ### Section 2: The analytic factor `pcA(v) = ∫_0^1 (1 + v s^2 / 4)^{-1/2} ds` -/

/-- The analytic dispersion factor `A(v) = ∫_0^1 (1 + v s^2 / 4)^{-1/2} ds` for `v > -4`. -/
def pcA (v : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, (1 + v * s ^ 2 / 4) ^ (-(1 / 2 : ℝ))

lemma pcA_arg_pos {v s : ℝ} (hv : -4 < v) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < 1 + v * s ^ 2 / 4 := by
  have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hs2_le : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  rcases hs2_nn.eq_or_lt with h0 | hpos
  · rw [← h0]; norm_num
  · have h1 : -4 * s ^ 2 < v * s ^ 2 := mul_lt_mul_of_pos_right hv hpos
    linarith

lemma pcA_zero : pcA 0 = 1 := by
  simp [pcA]

lemma pcA_pos {v : ℝ} (hv : -4 < v) : 0 < pcA v := by
  unfold pcA
  refine intervalIntegral.integral_pos zero_lt_one ?_
    (fun s hs => Real.rpow_nonneg (pcA_arg_pos hv ⟨hs.1.le, hs.2⟩).le _)
    ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, Real.rpow_pos_of_pos (pcA_arg_pos hv ⟨by norm_num, by norm_num⟩) _⟩
  refine ContinuousOn.rpow_const ?_ (fun s hs => Or.inl (pcA_arg_pos hv hs).ne')
  fun_prop

lemma contDiffOn_rpow_const_pos {c d p : ℝ} (hc : 0 < c) (n : ℕ) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (fun w : ℝ => w ^ p) (Icc c d) := fun _ hw =>
  (Real.contDiffAt_rpow_const (Or.inl (lt_of_lt_of_le hc hw.1).ne')).contDiffWithinAt

lemma contDiffOn_sqrt_pos {c d : ℝ} (hc : 0 < c) (n : ℕ) :
    ContDiffOn ℝ (n : WithTop ℕ∞) Real.sqrt (Icc c d) :=
  (contDiffOn_rpow_const_pos (p := (1 / 2 : ℝ)) hc n).congr (fun w _ => Real.sqrt_eq_rpow w)

lemma pcA_contDiffOn {a b : ℝ} (ha : -4 < a) (hab : a < b) (n : ℕ) :
    ContDiffOn ℝ (n : WithTop ℕ∞) pcA (Icc a b) := by
  have hJ_lin : JointC (Icc (0 : ℝ) 1) a b n (fun s v => 1 + v * s ^ 2 / 4) := by
    have h1 : JointC (Icc (0 : ℝ) 1) a b n (fun _ _ => (1 : ℝ)) := JointC.const hab n continuousOn_const
    have hv : JointC (Icc (0 : ℝ) 1) a b n (fun _ v => v) := JointC.id hab n
    have hs2 : JointC (Icc (0 : ℝ) 1) a b n (fun s _ => s ^ 2 / 4) :=
      JointC.const hab n ((continuousOn_id.pow 2).div_const 4)
    refine (h1.add hab (hv.mul hab hs2)).congr (fun s _ v _ => by ring)
  set c0 : ℝ := (1 + min a 0 / 4) / 2
  set d0 : ℝ := 1 + max b 0 / 4 + 1
  have hmin_gt : -4 < min a 0 := lt_min ha (by norm_num)
  have hmin_le0 : min a 0 ≤ 0 := min_le_right a 0
  have hmax_ge0 : 0 ≤ max b 0 := le_max_right b 0
  have hc0_pos : 0 < c0 := by dsimp only [c0]; linarith
  have hc0d0 : c0 < d0 := by dsimp only [c0, d0]; linarith
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc a b, 1 + v * s ^ 2 / 4 ∈ Icc c0 d0 := by
    intro s hs v hv
    have hs2 : 0 ≤ s ^ 2 ∧ s ^ 2 ≤ 1 := ⟨sq_nonneg s, by nlinarith [hs.1, hs.2]⟩
    have hv_lo : min a 0 ≤ v := (min_le_left a 0).trans hv.1
    have hv_hi : v ≤ max b 0 := hv.2.trans (le_max_left b 0)
    have hlo : min a 0 / 4 ≤ v * s ^ 2 / 4 := by nlinarith [hs2.1, hs2.2, hv_lo, hmin_le0]
    have hhi : v * s ^ 2 / 4 ≤ max b 0 / 4 := by nlinarith [hs2.1, hs2.2, hv_hi, hmax_ge0]
    constructor <;> dsimp only [c0, d0] <;> linarith
  have hφ : ContDiffOn ℝ (n : WithTop ℕ∞) (fun w : ℝ => w ^ (-(1 / 2 : ℝ))) (Icc c0 d0) :=
    contDiffOn_rpow_const_pos hc0_pos n
  have hJ := JointC.comp_fixed hab hc0d0 hφ hJ_lin hmaps
  refine (contDiffOn_integral_Icc hab n (fun v s => (1 + v * s ^ 2 / 4) ^ (-(1 / 2 : ℝ)))
    (fun s hs => hJ.1 s hs) (fun i hi => ?_)).1
  have hcomp : ContinuousOn ((fun p : ℝ × ℝ => iteratedDerivWithin i (fun x => (1 + x * p.1 ^ 2 / 4) ^ (-(1 / 2 : ℝ))) (Icc a b) p.2) ∘
      fun p : ℝ × ℝ => (p.2, p.1)) (Icc a b ×ˢ Icc 0 1) :=
    (hJ.2 i hi).comp (continuousOn_snd.prodMk continuousOn_fst) (fun p hp => ⟨hp.2, hp.1⟩)
  exact hcomp.congr (fun _ _ => rfl)

/-- Exact identity for `v ≥ 0`: `√v * pcA v = arccoshR (1 + v / 2)`. -/
lemma sqrt_mul_pcA_eq_arccoshR {v : ℝ} (hv : 0 ≤ v) :
    Real.sqrt v * pcA v = arccoshR (1 + v / 2) := by
  rcases hv.eq_or_lt with rfl | hv_pos
  · simp [pcA_zero, arccoshR]
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  set F : ℝ → ℝ := fun s => 2 * Real.log (Real.sqrt v * s / 2 + Real.sqrt ((Real.sqrt v * s / 2) ^ 2 + 1))
  have hF_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt F (Real.sqrt v * (1 + v * s ^ 2 / 4) ^ (-(1 / 2 : ℝ))) s := by
    intro s hs
    set u := Real.sqrt v * s / 2
    have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg hsv.le hs.1) (by norm_num)
    have hsq_pos : 0 < u ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg u) zero_lt_one
    have hsum_pos : 0 < u + Real.sqrt (u ^ 2 + 1) :=
      add_pos_of_nonneg_of_pos hu_nn (Real.sqrt_pos.mpr hsq_pos)
    have h1 : HasDerivAt (fun s => Real.sqrt v * s / 2) (Real.sqrt v / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul (Real.sqrt v)).div_const 2
    have h2 : HasDerivAt (fun s => (Real.sqrt v * s / 2) ^ 2 + 1) (2 * u * (Real.sqrt v / 2)) s := by
      simpa using ((h1.pow 2).add_const 1)
    have h3 : HasDerivAt (fun s => Real.sqrt ((Real.sqrt v * s / 2) ^ 2 + 1))
        (2 * u * (Real.sqrt v / 2) / (2 * Real.sqrt (u ^ 2 + 1))) s := h2.sqrt hsq_pos.ne'
    have h4 : HasDerivAt (fun s => Real.sqrt v * s / 2 + Real.sqrt ((Real.sqrt v * s / 2) ^ 2 + 1))
        (Real.sqrt v / 2 + 2 * u * (Real.sqrt v / 2) / (2 * Real.sqrt (u ^ 2 + 1))) s := h1.add h3
    have h5 : HasDerivAt F
        (2 * ((Real.sqrt v / 2 + 2 * u * (Real.sqrt v / 2) / (2 * Real.sqrt (u ^ 2 + 1))) /
          (u + Real.sqrt (u ^ 2 + 1)))) s := (h4.log hsum_pos.ne').const_mul 2
    refine h5.congr_deriv ?_
    have harg : u ^ 2 + 1 = 1 + v * s ^ 2 / 4 := by
      dsimp only [u]; rw [div_pow, mul_pow, Real.sq_sqrt hv_pos.le]; ring
    have hpos : 0 < 1 + v * s ^ 2 / 4 := pcA_arg_pos (by linarith) hs
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← harg]
    have hsr : 0 < Real.sqrt (u ^ 2 + 1) := Real.sqrt_pos.mpr hsq_pos
    field_simp [hsum_pos.ne', hsr.ne']
    have hsq_u : Real.sqrt (u ^ 2 + 1) ^ 2 = u ^ 2 + 1 := Real.sq_sqrt hsq_pos.le
    nlinarith [hsq_u]
  have hint : IntervalIntegrable (fun s => Real.sqrt v * (1 + v * s ^ 2 / 4) ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) (fun s hs =>
      Or.inl (pcA_arg_pos (by linarith) hs).ne'))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun s hs => hF_deriv s (by rwa [uIcc_of_le zero_le_one] at hs)) hint
  have hlhs : ∫ s in (0 : ℝ)..1, Real.sqrt v * (1 + v * s ^ 2 / 4) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt v * pcA v := intervalIntegral.integral_const_mul _ _
  rw [hlhs] at hftc
  rw [hftc]
  dsimp only [F]
  simp only [mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Real.sqrt_one, Real.log_one, sub_zero, mul_one]
  rw [arccoshR]
  rw [show (2 : ℝ) * Real.log (Real.sqrt v / 2 + Real.sqrt ((Real.sqrt v / 2) ^ 2 + 1)) =
      Real.log ((Real.sqrt v / 2 + Real.sqrt ((Real.sqrt v / 2) ^ 2 + 1)) ^ 2) by
    rw [Real.log_pow]; ring]
  congr 1
  have hsq1 : (Real.sqrt v / 2) ^ 2 = v / 4 := by rw [div_pow, Real.sq_sqrt hv_pos.le]; norm_num
  have hsq2 : Real.sqrt ((Real.sqrt v / 2) ^ 2 + 1) ^ 2 = v / 4 + 1 := by
    rw [Real.sq_sqrt (by positivity), hsq1]
  have hprod : Real.sqrt v * Real.sqrt ((Real.sqrt v / 2) ^ 2 + 1) =
      Real.sqrt ((1 + v / 2) ^ 2 - 1) := by
    rw [← Real.sqrt_mul hv_pos.le, hsq1]
    congr 1; ring
  calc (Real.sqrt v / 2 + Real.sqrt ((Real.sqrt v / 2) ^ 2 + 1)) ^ 2
      = (Real.sqrt v / 2) ^ 2 + Real.sqrt ((Real.sqrt v / 2) ^ 2 + 1) ^ 2 +
          Real.sqrt v * Real.sqrt ((Real.sqrt v / 2) ^ 2 + 1) := by ring
    _ = (1 + v / 2) + Real.sqrt ((1 + v / 2) ^ 2 - 1) := by rw [hsq2, hprod, hsq1]; ring

/-- Exact identity for `-4 < v ≤ 0`: `√(-v) * pcA v = arccos (1 + v / 2)`. -/
lemma sqrt_neg_mul_pcA_eq_arccos {v : ℝ} (hv_lo : -4 < v) (hv_hi : v ≤ 0) :
    Real.sqrt (-v) * pcA v = Real.arccos (1 + v / 2) := by
  rcases hv_hi.eq_or_lt with rfl | hv_neg
  · simp [pcA_zero]
  have hnv : 0 < -v := neg_pos.mpr hv_neg
  have hsv : 0 < Real.sqrt (-v) := Real.sqrt_pos.mpr hnv
  set F : ℝ → ℝ := fun s => 2 * Real.arcsin (Real.sqrt (-v) * s / 2)
  have hlt1 : ∀ s ∈ Icc (0 : ℝ) 1, Real.sqrt (-v) * s / 2 < 1 := fun s hs => by
    have h1 : Real.sqrt (-v) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    nlinarith [hs.1, hs.2]
  have hF_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt F (Real.sqrt (-v) * (1 + v * s ^ 2 / 4) ^ (-(1 / 2 : ℝ))) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => Real.sqrt (-v) * s / 2) (Real.sqrt (-v) / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul (Real.sqrt (-v))).div_const 2
    have hne1 : Real.sqrt (-v) * s / 2 ≠ -1 := by
      have : 0 ≤ Real.sqrt (-v) * s / 2 := div_nonneg (mul_nonneg hsv.le hs.1) (by norm_num)
      linarith
    have hne2 : Real.sqrt (-v) * s / 2 ≠ 1 := (hlt1 s hs).ne
    have h2 : HasDerivAt F (2 * ((Real.sqrt (1 - (Real.sqrt (-v) * s / 2) ^ 2))⁻¹ * (Real.sqrt (-v) / 2))) s := by
      have ha : HasDerivAt (fun t => Real.arcsin (Real.sqrt (-v) * t / 2))
          ((Real.sqrt (1 - (Real.sqrt (-v) * s / 2) ^ 2))⁻¹ * (Real.sqrt (-v) / 2)) s := by
        simpa only [Function.comp_def, one_div] using (Real.hasDerivAt_arcsin hne1 hne2).comp s h1
      exact ha.const_mul 2
    refine h2.congr_deriv ?_
    have harg : 1 - (Real.sqrt (-v) * s / 2) ^ 2 = 1 + v * s ^ 2 / 4 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hnv.le]; ring
    have hpos : 0 < 1 + v * s ^ 2 / 4 := pcA_arg_pos hv_lo hs
    rw [harg, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    ring
  have hint : IntervalIntegrable (fun s => Real.sqrt (-v) * (1 + v * s ^ 2 / 4) ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) (fun s hs =>
      Or.inl (pcA_arg_pos hv_lo hs).ne'))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun s hs => hF_deriv s (by rwa [uIcc_of_le zero_le_one] at hs)) hint
  have hlhs : ∫ s in (0 : ℝ)..1, Real.sqrt (-v) * (1 + v * s ^ 2 / 4) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (-v) * pcA v := intervalIntegral.integral_const_mul _ _
  rw [hlhs] at hftc
  rw [hftc]
  dsimp only [F]
  rw [mul_zero, zero_div, Real.arcsin_zero, mul_zero, sub_zero, mul_one]
  set θ := Real.arcsin (Real.sqrt (-v) / 2)
  have hθ_nn : 0 ≤ θ := Real.arcsin_nonneg.mpr (by positivity)
  have hθ_le : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin : Real.sin θ = Real.sqrt (-v) / 2 :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg (-v)]) (by linarith [hlt1 1 ⟨zero_le_one, le_rfl⟩])
  have hcos : Real.cos (2 * θ) = 1 + v / 2 := by
    rw [Real.cos_two_mul', hsin, div_pow, Real.sq_sqrt hnv.le]
    have := Real.sin_sq_add_cos_sq θ
    rw [hsin, div_pow, Real.sq_sqrt hnv.le] at this
    linarith
  rw [← hcos, Real.arccos_cos (by linarith) (by linarith)]

lemma cosh_arccoshR {x : ℝ} (hx : 1 ≤ x) : Real.cosh (arccoshR x) = x := by
  rw [arccoshR, Real.cosh_eq]
  have ha : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  rw [Real.exp_log ha, Real.exp_neg, Real.exp_log ha]
  have hprod : (x + Real.sqrt (x ^ 2 - 1)) * (x - Real.sqrt (x ^ 2 - 1)) = 1 := by
    have hsq : Real.sqrt (x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    nlinarith
  have hinv : (x + Real.sqrt (x ^ 2 - 1))⁻¹ = x - Real.sqrt (x ^ 2 - 1) := by
    rw [inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_right (by linarith [hprod])
  rw [hinv]; ring

/-! ### Section 3: 1D Morse coordinate and `K(μ, α, τ)` from `HypOn` + `PrincipalReg` -/

/-- Taylor with integral remainder at `0` for `C^2` functions with `g'(0) = 0`:
`g(0) - g(x) = x^2 * ∫_0^1 (1 - s) * (-g''(s x)) ds`. -/
private lemma taylor_zero_quad {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc (-r) r)) (hg'0 : derivWithin g (Icc (-r) r) 0 = 0)
    {x : ℝ} (hx : x ∈ Icc (-r) r) :
    g 0 - g x = x ^ 2 * ∫ s in (0 : ℝ)..1,
      (1 - s) * (-iteratedDerivWithin 2 g (Icc (-r) r) (s * x)) := by
  have hud := uniqueDiffOn_Icc (by linarith : -r < r)
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, s * x ∈ Icc (-r) r := fun s hs => by
    constructor <;> nlinarith [hs.1, hs.2, hx.1, hx.2]
  set g' := derivWithin g (Icc (-r) r)
  set g'' := iteratedDerivWithin 2 g (Icc (-r) r)
  have hg'_cd : ContDiffOn ℝ 1 g' (Icc (-r) r) := hg.derivWithin hud (by norm_num)
  have hg''_cont : ContinuousOn g'' (Icc (-r) r) :=
    hg.continuousOn_iteratedDerivWithin (by norm_num) hud
  set F : ℝ → ℝ := fun s => g (s * x) + (1 - s) * x * g' (s * x)
  have hF_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F ((1 - s) * x ^ 2 * g'' (s * x)) (Icc 0 1) s := by
    intro s hs
    have hlin : HasDerivWithinAt (fun s => s * x) x (Icc 0 1) s := by
      simpa using (hasDerivWithinAt_id s (Icc 0 1)).mul_const x
    have hg1 : HasDerivWithinAt g (g' (s * x)) (Icc (-r) r) (s * x) :=
      ((hg.of_le (by norm_num)).differentiableOn one_ne_zero (s * x) (hmaps s hs)).hasDerivWithinAt
    have hg2 : HasDerivWithinAt g' (g'' (s * x)) (Icc (-r) r) (s * x) := by
      have hd := (hg'_cd.differentiableOn one_ne_zero (s * x) (hmaps s hs)).hasDerivWithinAt
      have heq : derivWithin g' (Icc (-r) r) (s * x) = g'' (s * x) := by
        dsimp only [g', g'']
        rw [congrFun (iteratedDerivWithin_succ' (n := 1) (f := g) (s := Icc (-r) r)) (s * x), iteratedDerivWithin_one]
      rwa [heq] at hd
    have hcomp1 : HasDerivWithinAt (fun s => g (s * x)) (g' (s * x) * x) (Icc 0 1) s := by
      simpa only [Function.comp_def] using hg1.comp s hlin hmaps
    have hcomp2 : HasDerivWithinAt (fun s => g' (s * x)) (g'' (s * x) * x) (Icc 0 1) s := by
      simpa only [Function.comp_def] using hg2.comp s hlin hmaps
    have hcoef : HasDerivWithinAt (fun s => (1 - s) * x) (-x) (Icc 0 1) s := by
      simpa using ((hasDerivWithinAt_id s (Icc 0 1)).const_sub 1).mul_const x
    have htot := hcomp1.add (hcoef.mul hcomp2)
    refine htot.congr_deriv ?_; ring
  have hint : IntervalIntegrable (fun s => (1 - s) * x ^ 2 * g'' (s * x)) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine (by fun_prop : ContinuousOn (fun s => (1 - s) * x ^ 2) (Icc 0 1)).mul ?_
    exact hg''_cont.comp (by fun_prop) hmaps
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (HasDerivWithinAt.continuousOn hF_d)
    (fun s hs => (hF_d s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hint
  have hF1 : F 1 = g x := by simp [F]
  have hF0 : F 0 = g 0 := by simp [F, hg'0]
  rw [hF1, hF0] at hftc
  have hrhs : ∫ s in (0 : ℝ)..1, (1 - s) * x ^ 2 * g'' (s * x) =
      -(x ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * (-g'' (s * x))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun s _ => by ring)
  linarith

/-- Interchanging parameter differentiation `∂_α` with spatial `iteratedDerivWithin j` via FTC
and differentiation under the integral sign. -/
lemma hasDerivWithinAt_iteratedDerivWithin_param {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    {k : ℕ} {F G : ℝ → ℝ → ℝ}
    (hF_cd : ∀ α ∈ Icc (-δ) δ, ContDiffOn ℝ (k : WithTop ℕ∞) (F α) (Icc (-R) R))
    (hG : JointC (Icc (-δ) δ) (-R) R k G)
    (hdα : ∀ α ∈ Icc (-δ) δ, ∀ t ∈ Icc (-R) R, HasDerivWithinAt (fun β => F β t) (G α t) (Icc (-δ) δ) α)
    {j : ℕ} (hj : j ≤ k) {t : ℝ} (ht : t ∈ Icc (-R) R) {α : ℝ} (hα : α ∈ Icc (-δ) δ) :
    HasDerivWithinAt (fun β => iteratedDerivWithin j (F β) (Icc (-R) R) t)
      (iteratedDerivWithin j (G α) (Icc (-R) R) t) (Icc (-δ) δ) α := by
  have hR_lt : -R < R := by linarith
  -- For every `β ∈ [-δ, δ]`, `F β y = F 0 y + β * ∫ s in 0..1, G (s * β) y` on `[-R, R]`
  have hftc_eq : ∀ β ∈ Icc (-δ) δ, ∀ y ∈ Icc (-R) R,
      F β y = F 0 y + β * ∫ s in (0 : ℝ)..1, G (s * β) y := by
    intro β hβ y hy
    have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, s * β ∈ Icc (-δ) δ := fun s hs => by
      constructor <;> nlinarith [hs.1, hs.2, hβ.1, hβ.2]
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => F (s * β) y) (G (s * β) y * β) (Icc 0 1) s := by
      intro s hs
      have hlin : HasDerivWithinAt (fun s => s * β) β (Icc 0 1) s := by
        simpa using (hasDerivWithinAt_id s (Icc 0 1)).mul_const β
      simpa only [Function.comp_def] using (hdα (s * β) (hmaps s hs) y hy).comp s hlin hmaps
    have hint : IntervalIntegrable (fun s => G (s * β) y * β) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact (hG.continuousOn.comp ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
        (fun s hs => ⟨hmaps s hs, hy⟩)).mul continuousOn_const
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (HasDerivWithinAt.continuousOn hd)
      (fun s hs => (hd s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hint
    rw [one_mul, zero_mul, intervalIntegral.integral_mul_const] at h
    linarith
  -- Differentiate `j` times in `y` at `t` using `contDiffOn_integral_Icc`
  have hiter_eq : ∀ β ∈ Icc (-δ) δ,
      iteratedDerivWithin j (F β) (Icc (-R) R) t =
        iteratedDerivWithin j (F 0) (Icc (-R) R) t +
          ∫ u in (0 : ℝ)..β, iteratedDerivWithin j (G u) (Icc (-R) R) t := by
    intro β hβ
    have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, s * β ∈ Icc (-δ) δ := fun s hs => by
      constructor <;> nlinarith [hs.1, hs.2, hβ.1, hβ.2]
    have hint_cd := contDiffOn_integral_Icc hR_lt k (fun y s => G (s * β) y)
      (fun s hs => hG.1 (s * β) (hmaps s hs))
      (fun i hi => (hG.2 i hi).comp ((continuousOn_snd.mul continuousOn_const).prodMk continuousOn_fst)
        (fun p hp => ⟨hmaps p.2 hp.2, hp.1⟩))
    have heq_fn : EqOn (F β) (fun y => F 0 y + β * ∫ s in (0 : ℝ)..1, G (s * β) y) (Icc (-R) R) :=
      hftc_eq β hβ
    rw [iteratedDerivWithin_congr heq_fn ht]
    have h0R : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
    have h1 := iteratedDerivWithin_add ht (uniqueDiffOn_Icc hR_lt)
      (((hF_cd 0 h0R).of_le (by exact_mod_cast hj)) t ht)
      ((((contDiffOn_const (c := β)).mul hint_cd.1).of_le (by exact_mod_cast hj)) t ht)
    change iteratedDerivWithin j (F 0 + fun x => β * ∫ (u : ℝ) in 0..1, G (u * β) x) (Icc (-R) R) t = _
    have hcm := iteratedDerivWithin_const_mul (n := j) (c := β) ht (uniqueDiffOn_Icc hR_lt)
      ((hint_cd.1.of_le (by exact_mod_cast hj)) t ht)
    rw [h1, hcm, hint_cd.2 j hj t ht]
    congr 1
    by_cases hβ0 : β = 0
    · simp [hβ0]
    · have hsub := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
        (fun u => iteratedDerivWithin j (G u) (Icc (-R) R) t) hβ0
      rw [zero_mul, one_mul, smul_eq_mul] at hsub
      have hmul := congrArg (β * ·) hsub
      rw [← mul_assoc, mul_inv_cancel₀ hβ0, one_mul] at hmul
      exact hmul
  -- Now differentiate `β ↦ const + ∫ u in 0..β, g u` using FTC
  set g : ℝ → ℝ := fun u => iteratedDerivWithin j (G u) (Icc (-R) R) t
  have hg_cont : ContinuousOn g (Icc (-δ) δ) :=
    (hG.2 j hj).comp (continuousOn_id.prodMk continuousOn_const) (fun u hu => ⟨hu, ht⟩)
  have hFTC : HasDerivWithinAt (fun β => ∫ u in (0 : ℝ)..β, g u) (g α) (Icc (-δ) δ) α :=
    hasDerivWithinAt_integral_right_Icc ⟨by linarith, by linarith⟩ hg_cont hα
  exact (hFTC.const_add (iteratedDerivWithin j (F 0) (Icc (-R) R) t)).congr
    hiter_eq (hiter_eq α hα)

lemma JointC.lift_fst {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {K : Set P} {S : Set Q} {a b : ℝ} {n : ℕ} {f : P → ℝ → ℝ}
    (hf : JointC K a b n f) : JointC (K ×ˢ S) a b n (fun p x => f p.1 x) := by
  refine ⟨fun p hp => hf.1 p.1 hp.1, fun i hi => ?_⟩
  have hcomp : ContinuousOn ((fun q : P × ℝ => iteratedDerivWithin i (f q.1) (Icc a b) q.2) ∘
      fun q : (P × Q) × ℝ => (q.1.1, q.2)) ((K ×ˢ S) ×ˢ Icc a b) :=
    (hf.2 i hi).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun q hq => ⟨hq.1.1, hq.2⟩)
  exact hcomp.congr (fun _ _ => rfl)

lemma JointC.fix_fst {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {K : Set P} {S : Set Q} {a b : ℝ} {n : ℕ} {f : P × Q → ℝ → ℝ}
    (hf : JointC (K ×ˢ S) a b n f) {μ : P} (hμ : μ ∈ K) :
    JointC S a b n (fun β x => f (μ, β) x) := by
  refine ⟨fun β hβ => hf.1 (μ, β) ⟨hμ, hβ⟩, fun i hi => ?_⟩
  have hcomp : ContinuousOn ((fun q : (P × Q) × ℝ => iteratedDerivWithin i (f q.1) (Icc a b) q.2) ∘
      fun q : Q × ℝ => ((μ, q.1), q.2)) (S ×ˢ Icc a b) :=
    (hf.2 i hi).comp ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
      (fun q hq => ⟨⟨hμ, hq.1⟩, hq.2⟩)
  exact hcomp.congr (fun _ _ => rfl)

/-- Constructs the Morse quadratic quotient `H(μ, x)` near the fold `u_c(μ)` (`x = u - u_c(μ)`):
`bandHi μ - fPlus(uc μ + x) = x^2 * H(μ, x)` with `H ≥ h_lo > 0` on `[-r_u, r_u]`. -/
private lemma exists_morse_H {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hKne : K.Nonempty) (hH : HypOn F K) (hR : PrincipalReg F K 8)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (hucη : ∀ μ ∈ K, 0 < uc μ - 2 * η ∧ uc μ + 2 * η < F.L) :
    ∃ (r_u h_lo h_hi MH' e_lo e_hi : ℝ) (H : Par → ℝ → ℝ),
      0 < r_u ∧ r_u ≤ η / 4 ∧ 0 < h_lo ∧ h_lo < h_hi ∧ 0 < MH' ∧ r_u ≤ h_lo / MH' ∧
      0 < e_lo ∧ e_lo < e_hi ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-2 * η) (2 * η), E0 F.L (F.G 0 μ) (uc μ + x) ∈ Icc e_lo e_hi) ∧
      JointC K (-2 * η) (2 * η) 8 (fun μ x => E0 F.L (F.G 0 μ) (uc μ + x)) ∧
      JointC K (-r_u) r_u 6 H ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, H μ x ∈ Icc h_lo h_hi) ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, |derivWithin (H μ) (Icc (-r_u) r_u) x| ≤ MH') ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u,
        F.bandHi μ - fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x) = x ^ 2 * H μ x) := by
  have hR2 : PrincipalReg F K 2 :=
    ⟨⟨fun μ hμ => (hR.1.1 μ hμ).of_le (by norm_num), fun i hi => hR.1.2 i (by omega)⟩,
     ⟨fun μ hμ => (hR.2.1 μ hμ).of_le (by norm_num), fun i hi => hR.2.2 i (by omega)⟩⟩
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  obtain ⟨gstar, hHg⟩ := hH
  have h2η : -2 * η < 2 * η := by linarith
  -- Step 1: Uniform positive lower bound `e_lo` for `E0(uc μ + x)` on `K × [-2η, 2η]`
  have hE0_cont : ContinuousOn (fun p : Par × ℝ => E0 F.L (F.G 0 p.1) (uc p.1 + p.2))
      (K ×ˢ Icc (-2 * η) (2 * η)) := by
    have hG0 : ContinuousOn (fun p : Par × ℝ => F.G 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
      simpa only [iteratedDerivWithin_zero] using hR.1.2 0 (Nat.zero_le 8)
    have huc_prod : ContinuousOn (fun p : Par × ℝ => uc p.1) (K ×ˢ Icc (-2 * η) (2 * η)) :=
      huc_cont.comp continuousOn_fst (fun p hp => hp.1)
    have hucx : ContinuousOn (fun p : Par × ℝ => uc p.1 + p.2) (K ×ˢ Icc (-2 * η) (2 * η)) :=
      huc_prod.add continuousOn_snd
    have hshift : ContinuousOn (fun p : Par × ℝ => (p.1, uc p.1 + p.2)) (K ×ˢ Icc (-2 * η) (2 * η)) :=
      continuousOn_fst.prodMk hucx
    have hmaps : MapsTo (fun p : Par × ℝ => (p.1, uc p.1 + p.2)) (K ×ˢ Icc (-2 * η) (2 * η)) (K ×ˢ Icc 0 F.L) := by
      rintro ⟨μ, x⟩ ⟨hμ, hx⟩
      have h1 := hucη μ hμ
      exact ⟨hμ, by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩
    have hG0c := hG0.comp hshift hmaps
    exact (hucx.mul (continuousOn_const.sub hucx)).mul hG0c
  have hE0_pos : ∀ p ∈ K ×ˢ Icc (-2 * η) (2 * η), 0 < E0 F.L (F.G 0 p.1) (uc p.1 + p.2) := by
    rintro ⟨μ, x⟩ ⟨hμ, hx⟩
    have h1 := hucη μ hμ
    have hu_in : uc μ + x ∈ Icc 0 F.L := ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩
    have hGpos : 0 < F.G 0 μ (uc μ + x) :=
      lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb _ hu_in)
    have hu0 : 0 < uc μ + x := by linarith [hx.1, h1.1]
    have huL : 0 < F.L - (uc μ + x) := by linarith [hx.2, h1.2]
    dsimp only [E0]; positivity
  have hK2η_comp : IsCompact (K ×ˢ Icc (-2 * η) (2 * η)) := hK.prod isCompact_Icc
  have hK2η_ne : (K ×ˢ Icc (-2 * η) (2 * η)).Nonempty :=
    hKne.prod ⟨0, by constructor <;> linarith⟩
  obtain ⟨pE, hpE_mem, hpE_min⟩ := hK2η_comp.exists_isMinOn hK2η_ne hE0_cont
  set e_lo := E0 F.L (F.G 0 pE.1) (uc pE.1 + pE.2)
  have he_lo_pos : 0 < e_lo := hE0_pos pE hpE_mem
  have hE0_lb : ∀ μ ∈ K, ∀ x ∈ Icc (-2 * η) (2 * η), e_lo ≤ E0 F.L (F.G 0 μ) (uc μ + x) :=
    fun μ hμ x hx => isMinOn_iff.mp hpE_min (μ, x) ⟨hμ, hx⟩
  -- Step 2: `JointC K (-2*η) (2*η) 8` for `G0_c`, `B0_c`, `E0_c`, `fPlus_c`
  have hG0_J : JointC K (-2 * η) (2 * η) 8 (fun μ x => F.G 0 μ (uc μ + x)) := by
    have hG : JointC K 0 F.L 8 (F.G 0) := hR.1
    have hsh : JointC K (-2 * η) (2 * η) 8 (fun μ x => uc μ + x) :=
      (JointC.const h2η 8 huc_cont).add h2η (JointC.id h2η 8)
    exact hG.comp h2η F.L_pos hsh (fun μ hμ x hx => by
      have h1 := hucη μ hμ; exact ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩)
  have hB0_J : JointC K (-2 * η) (2 * η) 8 (fun μ x => F.B 0 μ (uc μ + x)) := by
    have hB : JointC K 0 F.L 8 (F.B 0) := hR.2
    have hsh : JointC K (-2 * η) (2 * η) 8 (fun μ x => uc μ + x) :=
      (JointC.const h2η 8 huc_cont).add h2η (JointC.id h2η 8)
    exact hB.comp h2η F.L_pos hsh (fun μ hμ x hx => by
      have h1 := hucη μ hμ; exact ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩)
  have hsh_J : JointC K (-2 * η) (2 * η) 8 (fun μ x => uc μ + x) :=
    (JointC.const h2η 8 huc_cont).add h2η (JointC.id h2η 8)
  have hE0_J : JointC K (-2 * η) (2 * η) 8 (fun μ x => E0 F.L (F.G 0 μ) (uc μ + x)) :=
    (hsh_J.mul h2η ((JointC.const h2η 8 (continuousOn_const (c := F.L))).sub h2η hsh_J)).mul h2η hG0_J
  obtain ⟨pEmax, hpEmax_mem, hpEmax⟩ := hK2η_comp.exists_isMaxOn hK2η_ne hE0_cont
  set e_hi := E0 F.L (F.G 0 pEmax.1) (uc pEmax.1 + pEmax.2) + 1
  have he_lt : e_lo < e_hi := by
    have : e_lo ≤ E0 F.L (F.G 0 pEmax.1) (uc pEmax.1 + pEmax.2) := hE0_lb pEmax.1 hpEmax_mem.1 pEmax.2 hpEmax_mem.2
    dsimp only [e_hi]; linarith
  have hE0_maps : ∀ μ ∈ K, ∀ x ∈ Icc (-2 * η) (2 * η),
      E0 F.L (F.G 0 μ) (uc μ + x) ∈ Icc e_lo e_hi := fun μ hμ x hx =>
    ⟨hE0_lb μ hμ x hx, by have := isMaxOn_iff.mp hpEmax (μ, x) ⟨hμ, hx⟩; dsimp only [e_hi]; linarith⟩
  have hsqrtE0_J : JointC K (-2 * η) (2 * η) 8 (fun μ x => Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))) :=
    JointC.comp_fixed h2η he_lt (contDiffOn_sqrt_pos he_lo_pos 8) hE0_J hE0_maps
  set fPlus_c : Par → ℝ → ℝ := fun μ x => fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x)
  have hfPlus_J : JointC K (-2 * η) (2 * η) 8 fPlus_c :=
    hB0_J.add h2η ((JointC.const h2η 8 (continuousOn_const (c := (2 : ℝ)))).mul h2η hsqrtE0_J)
  -- Step 3: `H(μ, x) = ∫_0^1 (1 - s) (-fPlus_c''(μ, s x)) ds` is `JointC K (-2η) (2η) 6` and `> 0` at `x = 0`
  obtain ⟨fpp, hfpp_def⟩ : ∃ fpp : Par → ℝ → ℝ,
      ∀ μ x, fpp μ x = iteratedDerivWithin 2 (fPlus_c μ) (Icc (-2 * η) (2 * η)) x :=
    ⟨fun μ x => iteratedDerivWithin 2 (fPlus_c μ) (Icc (-2 * η) (2 * η)) x, fun _ _ => rfl⟩
  have hfpp_J : JointC K (-2 * η) (2 * η) 6 fpp := by
    have h1 := hfPlus_J.deriv' h2η
    have h2 := h1.deriv' h2η
    exact JointC.congr (g := fpp) h2 (fun μ _ x _ => by
      rw [hfpp_def, congrFun (iteratedDerivWithin_succ' (n := 1) (f := fPlus_c μ) (s := Icc (-2 * η) (2 * η))) x,
        iteratedDerivWithin_one])
  set H : Par → ℝ → ℝ := fun μ x => ∫ s in (0 : ℝ)..1, (1 - s) * (-fpp μ (s * x))
  have hH_J : JointC K (-2 * η) (2 * η) 6 H := by
    have hfpp_p : JointC (K ×ˢ Icc (0 : ℝ) 1) (-2 * η) (2 * η) 6 (fun p x => fpp p.1 x) :=
      hfpp_J.lift_fst
    have hsx_p : JointC (K ×ˢ Icc (0 : ℝ) 1) (-2 * η) (2 * η) 6 (fun p x => p.2 * x) :=
      (JointC.const h2η 6 continuousOn_snd).mul h2η (JointC.id h2η 6)
    have hcomp_p : JointC (K ×ˢ Icc (0 : ℝ) 1) (-2 * η) (2 * η) 6 (fun p x => fpp p.1 (p.2 * x)) :=
      hfpp_p.comp h2η h2η hsx_p (fun p hp x hx => by
        constructor <;> nlinarith [hp.2.1, hp.2.2, hx.1, hx.2])
    have h1ms : JointC (K ×ˢ Icc (0 : ℝ) 1) (-2 * η) (2 * η) 6 (fun p _ => 1 - p.2) :=
      JointC.const h2η 6 (continuousOn_const.sub continuousOn_snd)
    exact JointC.integral_unit h2η (h1ms.mul h2η (hcomp_p.neg h2η))
  -- `fPlus_c'(μ, 0) = 0` and `H(μ, 0) = -f_+''(uc μ) / 2 > 0`
  have hf'_zero : ∀ μ ∈ K, derivWithin (fPlus_c μ) (Icc (-2 * η) (2 * η)) 0 = 0 := by
    intro μ hμ
    have hmax : IsLocalMax (fPlus_c μ) 0 := by
      filter_upwards [Icc_mem_nhds (by linarith : -2 * η < 0) (by linarith : (0 : ℝ) < 2 * η)] with x hx
      have h1 := hucη μ hμ
      have hu_in : uc μ + x ∈ Icc 0 F.L := ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩
      dsimp only [fPlus_c]
      rw [add_zero, (huc_spec μ hμ).2.2]
      have hbd : BddAbove (fPlus F.L (F.G 0 μ) (F.B 0 μ) '' Icc 0 F.L) :=
        (isCompact_Icc.image_of_continuousOn
          ((hR.2.1 μ hμ).continuousOn.add (continuousOn_const.mul
            ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (hR.1.1 μ hμ).continuousOn).sqrt))).bddAbove
      exact le_csSup hbd ⟨uc μ + x, hu_in, rfl⟩
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))]
    exact hmax.deriv_eq_zero
  have hH0_pos : ∀ μ ∈ K, 0 < H μ 0 := by
    intro μ hμ
    obtain ⟨uc', huc'0, huc'L, huc'_uniq, hfpp_neg⟩ := (hHg μ hμ).H3p
    have huc_eq : uc μ = uc' := (huc'_uniq (uc μ) ⟨(huc_spec μ hμ).1.le, (huc_spec μ hμ).2.1.le⟩).mp
      (huc_spec μ hμ).2.2
    have hnhds : Icc (-2 * η) (2 * η) ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
    have hfpp0 : fpp μ 0 = deriv (deriv (fPlus F.L (F.G 0 μ) (F.B 0 μ))) (uc μ) := by
      rw [hfpp_def]
      have hcd2 : ContDiffAt ℝ (2 : ℕ) (fPlus_c μ) 0 :=
        ((hfPlus_J.1 μ hμ 0 ⟨by linarith, by linarith⟩).contDiffAt hnhds).of_le (by norm_num)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc h2η) hcd2 ⟨by linarith, by linarith⟩,
        iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fPlus_c μ) = fun y => deriv (fPlus F.L (F.G 0 μ) (F.B 0 μ)) (uc μ + y) := by
        ext y; exact deriv_comp_const_add (fPlus F.L (F.G 0 μ) (F.B 0 μ)) (uc μ) y
      rw [hd1, deriv_comp_const_add, add_zero]
    have hH0 : H μ 0 = -fpp μ 0 / 2 := by
      dsimp only [H]
      simp only [mul_zero, intervalIntegral.integral_mul_const]
      have h1 : ∫ s in (0 : ℝ)..1, (1 - s : ℝ) = 1 / 2 := by
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
          (f := fun s : ℝ => s - s ^ 2 / 2) (f' := fun s : ℝ => 1 - s)
          (fun s _ => by
            have := (hasDerivAt_id s).sub (((hasDerivAt_pow 2 s).div_const 2))
            refine this.congr_deriv ?_; ring)
          ((by fun_prop : Continuous (fun s : ℝ => 1 - s)).intervalIntegrable 0 1)
        rw [this]; norm_num
      rw [h1]; ring
    rw [hH0, hfpp0, huc_eq]; linarith
  -- Step 4: Shrink `r_u ∈ (0, η/4]` so `H ≥ h_lo > 0` and `t' ≥ c_t > 0` on `K × [-r_u, r_u]`
  have hH0_cont : ContinuousOn (fun μ => H μ 0) K :=
    hH_J.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) (fun μ hμ => ⟨hμ, by linarith, by linarith⟩)
  obtain ⟨μH, hμH_mem, hμH_min⟩ := hK.exists_isMinOn hKne hH0_cont
  set h0_min := H μH 0
  have hh0_pos : 0 < h0_min := hH0_pos μH hμH_mem
  -- Bound `|H' μ x|` on `K × [-2η, 2η]`
  have hH'_cont : ContinuousOn (fun p : Par × ℝ => derivWithin (H p.1) (Icc (-2 * η) (2 * η)) p.2)
      (K ×ˢ Icc (-2 * η) (2 * η)) := (hH_J.deriv' h2η).continuousOn
  obtain ⟨pH', _, hpH'_max⟩ := hK2η_comp.exists_isMaxOn hK2η_ne hH'_cont.abs
  set MH' := |derivWithin (H pH'.1) (Icc (-2 * η) (2 * η)) pH'.2| + 1
  have hMH'_pos : 0 < MH' := by positivity
  set r_u1 := min (η / 4) (h0_min / (2 * MH'))
  have hr_u1_pos : 0 < r_u1 := lt_min (by positivity) (by positivity)
  have hH_lb1 : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u1) r_u1, h0_min / 2 ≤ H μ x := by
    intro μ hμ x hx
    have hlip := lipschitzOnWith_Icc_of_hasDerivWithinAt_le (M := MH') hMH'_pos.le
      (fun y hy => (((hH_J.1 μ hμ).of_le (by norm_num)).differentiableOn one_ne_zero y hy).hasDerivWithinAt)
      (fun y hy => by have := isMaxOn_iff.mp hpH'_max (μ, y) ⟨hμ, hy⟩; dsimp only [MH']; linarith)
    have hx2 : x ∈ Icc (-2 * η) (2 * η) := by
      have : r_u1 ≤ η / 4 := min_le_left _ _
      constructor <;> linarith [hx.1, hx.2]
    have hdist := hlip.dist_le_mul x hx2 0 ⟨by linarith, by linarith⟩
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hdist
    have h1 : |x| ≤ h0_min / (2 * MH') := abs_le.mpr ⟨by linarith [hx.1, min_le_right (η / 4) (h0_min / (2 * MH'))],
      by linarith [hx.2, min_le_right (η / 4) (h0_min / (2 * MH'))]⟩
    have h2 : MH' * |x| ≤ h0_min / 2 := by
      calc MH' * |x| ≤ MH' * (h0_min / (2 * MH')) := mul_le_mul_of_nonneg_left h1 hMH'_pos.le
        _ = h0_min / 2 := by field_simp
    have h3 : h0_min ≤ H μ 0 := isMinOn_iff.mp hμH_min μ hμ
    linarith [(abs_le.mp (hdist.trans h2)).1, h3]
  -- Further shrink `r_u ≤ r_u1` so `t'(μ, x) = √(H μ x) + x * H'(μ, x) / (2 √(H μ x)) ≥ √(h0_min / 2) / 2`
  set h_lo := h0_min / 2
  have hh_lo_pos : 0 < h_lo := half_pos hh0_pos
  set r_u := min r_u1 (h_lo / MH')
  have hr_u_pos : 0 < r_u := lt_min hr_u1_pos (by positivity)
  have hr_u_le : r_u ≤ η / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hru_lt : -r_u < r_u := by linarith
  have hH_lb : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, h_lo ≤ H μ x := fun μ hμ x hx =>
    hH_lb1 μ hμ x ⟨by linarith [hx.1, min_le_left r_u1 (h_lo / MH')],
      by linarith [hx.2, min_le_left r_u1 (h_lo / MH')]⟩
  have hH_Jru : JointC K (-r_u) r_u 6 H :=
    hH_J.subinterval hru_lt (by linarith) (by linarith)
  -- Upper bound on `H` on `K × [-r_u, r_u]` for `JointC.comp_fixed` with `sqrt`
  obtain ⟨pHmax, hpHmax_mem, hpHmax⟩ := (hK.prod (isCompact_Icc (a := -r_u) (b := r_u))).exists_isMaxOn
    (hKne.prod ⟨0, by constructor <;> linarith⟩) hH_Jru.continuousOn
  set h_hi := H pHmax.1 pHmax.2 + 1
  have hh_lt : h_lo < h_hi := by
    have : h_lo ≤ H pHmax.1 pHmax.2 := hH_lb pHmax.1 hpHmax_mem.1 pHmax.2 hpHmax_mem.2
    dsimp only [h_hi]; linarith
  have hH_maps : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, H μ x ∈ Icc h_lo h_hi := fun μ hμ x hx =>
    ⟨hH_lb μ hμ x hx, by have := isMaxOn_iff.mp hpHmax (μ, x) ⟨hμ, hx⟩; dsimp only [h_hi]; linarith⟩
  have hH'_bd_ru : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, |derivWithin (H μ) (Icc (-r_u) r_u) x| ≤ MH' := by
    intro μ hμ x hx
    have hH'_eq : derivWithin (H μ) (Icc (-r_u) r_u) x = derivWithin (H μ) (Icc (-2 * η) (2 * η)) x := by
      simpa only [iteratedDerivWithin_one] using
        iteratedDerivWithin_Icc_subset (n := 1) hru_lt h2η (Icc_subset_Icc (by linarith) (by linarith))
          ((hH_J.1 μ hμ).of_le (by norm_num)) hx
    rw [hH'_eq]
    have := isMaxOn_iff.mp hpH'_max (μ, x) ⟨hμ, by constructor <;> linarith [hx.1, hx.2]⟩
    dsimp only [MH']; linarith
  have hH_tay : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u,
      F.bandHi μ - fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x) = x ^ 2 * H μ x := by
    intro μ hμ x hx
    have hneg : (-2 * η : ℝ) = -(2 * η) := neg_mul 2 η
    have hx2 : x ∈ Icc (-(2 * η)) (2 * η) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have htay := taylor_zero_quad (by linarith : 0 < 2 * η)
      (hneg ▸ (hfPlus_J.1 μ hμ).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 8))
      (hneg ▸ hf'_zero μ hμ) hx2
    have h0 : fPlus_c μ 0 = F.bandHi μ := by
      dsimp only [fPlus_c]; rw [add_zero]; exact (huc_spec μ hμ).2.2
    rw [h0] at htay
    have hHeq : H μ x = ∫ s in (0 : ℝ)..1, (1 - s) * (-iteratedDerivWithin 2 (fPlus_c μ) (Icc (-(2 * η)) (2 * η)) (s * x)) := by
      dsimp only [H]; rw [← hneg]; refine intervalIntegral.integral_congr (fun s _ => by rw [hfpp_def])
    rw [hHeq]; exact htay
  exact ⟨r_u, h_lo, h_hi, MH', e_lo, e_hi, H,
    hr_u_pos, hr_u_le, hh_lo_pos, hh_lt, hMH'_pos, min_le_right _ _,
    he_lo_pos, he_lt, hE0_maps, hE0_J, hH_Jru, hH_maps, hH'_bd_ru, hH_tay⟩

/-- Constructs the 1D Morse coordinate `t(μ, x) = x √(H(μ, x))` and its `C^6` inverse `x_of_t(μ, τ)`. -/
private lemma exists_morse_coord_t {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hKne : K.Nonempty) (hH : HypOn F K) (hR : PrincipalReg F K 8)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (hucη : ∀ μ ∈ K, 0 < uc μ - 2 * η ∧ uc μ + 2 * η < F.L) :
    ∃ (r_u R c_t e_lo e_hi : ℝ) (t x_of_t : Par → ℝ → ℝ),
      0 < r_u ∧ r_u ≤ η / 4 ∧ 0 < R ∧ 0 < c_t ∧ 0 < e_lo ∧ e_lo < e_hi ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-2 * η) (2 * η), E0 F.L (F.G 0 μ) (uc μ + x) ∈ Icc e_lo e_hi) ∧
      JointC K (-2 * η) (2 * η) 8 (fun μ x => E0 F.L (F.G 0 μ) (uc μ + x)) ∧
      JointC K (-r_u) r_u 6 t ∧
      (∀ μ ∈ K, t μ 0 = 0) ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, c_t ≤ derivWithin (t μ) (Icc (-r_u) r_u) x) ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u,
        F.bandHi μ - fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x) = t μ x ^ 2) ∧
      JointC K (-R) R 6 x_of_t ∧
      (∀ μ ∈ K, x_of_t μ 0 = 0) ∧
      (∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, x_of_t μ τ ∈ Ioo (-r_u) r_u ∧ t μ (x_of_t μ τ) = τ) ∧
      (∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, 0 < derivWithin (x_of_t μ) (Icc (-R) R) τ) := by
  obtain ⟨r_u, h_lo, h_hi, MH', e_lo, e_hi, H,
      hr_u_pos, hr_u_le, hh_lo_pos, hh_lt, hMH'_pos, hr_u_MH',
      he_lo_pos, he_lt, hE0_maps, hE0_J, hH_Jru, hH_maps, hH'_bd_ru, hH_tay⟩ :=
    exists_morse_H F hK hKne hH hR hη uc huc_spec hucη
  have hru_lt : -r_u < r_u := by linarith
  have hH_lb : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, h_lo ≤ H μ x := fun μ hμ x hx => (hH_maps μ hμ x hx).1
  have hsqrtH_J : JointC K (-r_u) r_u 6 (fun μ x => Real.sqrt (H μ x)) :=
    JointC.comp_fixed hru_lt hh_lt (contDiffOn_sqrt_pos hh_lo_pos 6) hH_Jru hH_maps
  set t : Par → ℝ → ℝ := fun μ x => x * Real.sqrt (H μ x)
  have ht_J : JointC K (-r_u) r_u 6 t := (JointC.id hru_lt 6).mul hru_lt hsqrtH_J
  have ht_zero : ∀ μ ∈ K, t μ 0 = 0 := fun _ _ => by simp [t]
  set c_t := Real.sqrt h_lo / 2
  have hc_t_pos : 0 < c_t := by positivity
  have ht'_lb : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, c_t ≤ derivWithin (t μ) (Icc (-r_u) r_u) x := by
    intro μ hμ x hx
    have hHpos : 0 < H μ x := lt_of_lt_of_le hh_lo_pos (hH_lb μ hμ x hx)
    have hHd : HasDerivWithinAt (H μ) (derivWithin (H μ) (Icc (-r_u) r_u) x) (Icc (-r_u) r_u) x :=
      ((hH_Jru.1 μ hμ).of_le (by norm_num)).differentiableOn one_ne_zero x hx |>.hasDerivWithinAt
    have hsqd : HasDerivWithinAt (fun y => Real.sqrt (H μ y))
        (derivWithin (H μ) (Icc (-r_u) r_u) x / (2 * Real.sqrt (H μ x))) (Icc (-r_u) r_u) x :=
      hHd.sqrt hHpos.ne'
    have htd : HasDerivWithinAt (t μ) (1 * Real.sqrt (H μ x) + x * (derivWithin (H μ) (Icc (-r_u) r_u) x / (2 * Real.sqrt (H μ x)))) (Icc (-r_u) r_u) x :=
      (hasDerivWithinAt_id x (Icc (-r_u) r_u)).mul hsqd
    rw [htd.derivWithin (uniqueDiffOn_Icc hru_lt x hx), one_mul]
    have hH'_bd : |derivWithin (H μ) (Icc (-r_u) r_u) x| ≤ MH' := hH'_bd_ru μ hμ x hx
    have hx_bd : |x| ≤ h_lo / MH' := abs_le.mpr ⟨by linarith [hx.1, hr_u_MH'], by linarith [hx.2, hr_u_MH']⟩
    have hterm : |x * (derivWithin (H μ) (Icc (-r_u) r_u) x / (2 * Real.sqrt (H μ x)))| ≤
        Real.sqrt (H μ x) / 2 := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (H μ x))]
      have h1 : |x| * |derivWithin (H μ) (Icc (-r_u) r_u) x| ≤ h_lo := by
        calc |x| * |derivWithin (H μ) (Icc (-r_u) r_u) x| ≤ (h_lo / MH') * MH' :=
              mul_le_mul hx_bd hH'_bd (abs_nonneg _) (by positivity)
          _ = h_lo := by field_simp
      have h2 : h_lo ≤ H μ x := hH_lb μ hμ x hx
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsq : Real.sqrt (H μ x) * Real.sqrt (H μ x) = H μ x := Real.mul_self_sqrt hHpos.le
      nlinarith
    have hsq_lo : Real.sqrt h_lo ≤ Real.sqrt (H μ x) := Real.sqrt_le_sqrt (hH_lb μ hμ x hx)
    dsimp only [c_t]; linarith [(abs_le.mp hterm).1, hsq_lo]
  have ht_sq : ∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u,
      F.bandHi μ - fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x) = t μ x ^ 2 := by
    intro μ hμ x hx
    dsimp only [t]
    rw [mul_pow, Real.sq_sqrt (lt_of_lt_of_le hh_lo_pos (hH_lb μ hμ x hx)).le]
    exact hH_tay μ hμ x hx
  -- Step 5: Invert `t(μ, ·)` on `Icc (-R) R` with `R = c_t * r_u / 2`
  set R := c_t * r_u / 2
  have hR_pos : 0 < R := by positivity
  have hR_lt : -R < R := by linarith
  have ht_strict : ∀ μ ∈ K, StrictMonoOn (t μ) (Icc (-r_u) r_u) := fun μ hμ =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (ht_J.1 μ hμ).continuousOn (fun x hx => by
      rw [interior_Icc] at hx
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact lt_of_lt_of_le hc_t_pos (ht'_lb μ hμ x ⟨hx.1.le, hx.2.le⟩))
  have ht_diff : ∀ μ ∈ K, ∀ x₁ ∈ Icc (-r_u) r_u, ∀ x₂ ∈ Icc (-r_u) r_u, x₁ ≤ x₂ →
      c_t * (x₂ - x₁) ≤ t μ x₂ - t μ x₁ := by
    intro μ hμ x₁ hx₁ x₂ hx₂ hle
    rcases hle.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (t μ) (deriv (t μ)) hlt
      ((ht_J.1 μ hμ).continuousOn.mono (Icc_subset_Icc hx₁.1 hx₂.2))
      (fun z hz => by
        have hnh : Icc (-r_u) r_u ∈ 𝓝 z := Icc_mem_nhds (lt_of_le_of_lt hx₁.1 hz.1) (lt_of_lt_of_le hz.2 hx₂.2)
        have hd := (((ht_J.1 μ hμ).of_le (by norm_num)).differentiableOn one_ne_zero z
          ⟨(lt_of_le_of_lt hx₁.1 hz.1).le, (lt_of_lt_of_le hz.2 hx₂.2).le⟩).hasDerivWithinAt.hasDerivAt hnh
        rwa [derivWithin_of_mem_nhds hnh] at hd)
    have hξ_nh : Icc (-r_u) r_u ∈ 𝓝 ξ := Icc_mem_nhds (lt_of_le_of_lt hx₁.1 hξ.1) (lt_of_lt_of_le hξ.2 hx₂.2)
    have hξ_lb : c_t ≤ deriv (t μ) ξ := by
      rw [← derivWithin_of_mem_nhds hξ_nh]
      exact ht'_lb μ hμ ξ ⟨(lt_of_le_of_lt hx₁.1 hξ.1).le, (lt_of_lt_of_le hξ.2 hx₂.2).le⟩
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
    nlinarith
  have ht_surj : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, ∃ x ∈ Ioo (-r_u) r_u, t μ x = τ := by
    intro μ hμ τ hτ
    have hlo : t μ (-r_u) < τ := by
      have h1 := ht_diff μ hμ (-r_u) (left_mem_Icc.mpr hru_lt.le) 0 ⟨by linarith, by linarith⟩ (by linarith)
      rw [ht_zero μ hμ] at h1
      have h2 := hτ.1; dsimp only [R] at h2; nlinarith [hc_t_pos, hr_u_pos]
    have hhi : τ < t μ r_u := by
      have h1 := ht_diff μ hμ 0 ⟨by linarith, by linarith⟩ r_u (right_mem_Icc.mpr hru_lt.le) (by linarith)
      rw [ht_zero μ hμ] at h1
      have h2 := hτ.2; dsimp only [R] at h2; nlinarith [hc_t_pos, hr_u_pos]
    obtain ⟨x, hx_mem, htx⟩ := intermediate_value_Icc hru_lt.le (ht_J.1 μ hμ).continuousOn ⟨hlo.le, hhi.le⟩
    refine ⟨x, ⟨lt_of_le_of_ne hx_mem.1 (fun h => by rw [← h] at htx; linarith),
      lt_of_le_of_ne hx_mem.2 (fun h => by rw [h] at htx; linarith)⟩, htx⟩
  have hsurj' : ∀ μ τ, ∃ x : ℝ, (μ ∈ K ∧ τ ∈ Icc (-R) R) → x ∈ Ioo (-r_u) r_u ∧ t μ x = τ := by
    intro μ τ
    by_cases h : μ ∈ K ∧ τ ∈ Icc (-R) R
    · obtain ⟨x, hx1, hx2⟩ := ht_surj μ h.1 τ h.2
      exact ⟨x, fun _ => ⟨hx1, hx2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose x_of_t hx_spec using hsurj'
  have hx_mem : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, x_of_t μ τ ∈ Ioo (-r_u) r_u := fun μ hμ τ hτ =>
    (hx_spec μ τ ⟨hμ, hτ⟩).1
  have htx_eq : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, t μ (x_of_t μ τ) = τ := fun μ hμ τ hτ =>
    (hx_spec μ τ ⟨hμ, hτ⟩).2
  have hx_zero : ∀ μ ∈ K, x_of_t μ 0 = 0 := fun μ hμ => by
    have h0R : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
    have hm := hx_mem μ hμ 0 h0R
    exact (ht_strict μ hμ).injOn ⟨hm.1.le, hm.2.le⟩ ⟨by linarith, by linarith⟩
      ((htx_eq μ hμ 0 h0R).trans (ht_zero μ hμ).symm)
  -- Joint continuity of `x_of_t` on `K × [-R, R]` via `ht_diff`
  have hx_cont : ContinuousOn (fun p : Par × ℝ => x_of_t p.1 p.2) (K ×ˢ Icc (-R) R) := by
    intro ⟨μ0, τ0⟩ ⟨hμ0, hτ0⟩
    show Tendsto (fun p : Par × ℝ => x_of_t p.1 p.2) (𝓝[K ×ˢ Icc (-R) R] (μ0, τ0)) (𝓝 (x_of_t μ0 τ0))
    rw [Metric.tendsto_nhds]
    intro ε hε
    set x0 := x_of_t μ0 τ0
    have hx0_icc : x0 ∈ Icc (-r_u) r_u := ⟨(hx_mem μ0 hμ0 τ0 hτ0).1.le, (hx_mem μ0 hμ0 τ0 hτ0).2.le⟩
    have ht_c : ContinuousWithinAt (fun μ => t μ x0) K μ0 :=
      (ht_J.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun μ hμ => ⟨hμ, hx0_icc⟩)) μ0 hμ0
    have hev_μ : ∀ᶠ μ in 𝓝[K] μ0, |t μ x0 - t μ0 x0| < c_t * ε / 2 :=
      Metric.tendsto_nhds.mp ht_c (c_t * ε / 2) (by positivity)
    have hev_τ : ∀ᶠ τ in 𝓝[Icc (-R) R] τ0, |τ - τ0| < c_t * ε / 2 :=
      Metric.tendsto_nhds.mp continuousWithinAt_id (c_t * ε / 2) (by positivity)
    have hprod : ∀ᶠ p : Par × ℝ in 𝓝[K ×ˢ Icc (-R) R] (μ0, τ0),
        |t p.1 x0 - t μ0 x0| < c_t * ε / 2 ∧ |p.2 - τ0| < c_t * ε / 2 := by
      rw [nhdsWithin_prod_eq]
      exact hev_μ.prod_mk hev_τ
    filter_upwards [hprod, self_mem_nhdsWithin] with ⟨μ, τ⟩ ⟨h1, h2⟩ ⟨hμ, hτ⟩
    have hxm : x_of_t μ τ ∈ Icc (-r_u) r_u := ⟨(hx_mem μ hμ τ hτ).1.le, (hx_mem μ hμ τ hτ).2.le⟩
    have hdiff : c_t * |x_of_t μ τ - x0| ≤ |t μ (x_of_t μ τ) - t μ x0| := by
      rcases le_total (x_of_t μ τ) x0 with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have h := ht_diff μ hμ (x_of_t μ τ) hxm x0 hx0_icc hle
        rw [abs_sub_comm]; exact h.trans (le_abs_self _)
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact (ht_diff μ hμ x0 hx0_icc (x_of_t μ τ) hxm hle).trans (le_abs_self _)
    have htri : |t μ (x_of_t μ τ) - t μ x0| < c_t * ε := by
      rw [htx_eq μ hμ τ hτ]
      have h0 : t μ0 x0 = τ0 := htx_eq μ0 hμ0 τ0 hτ0
      have h1' : |t μ x0 - τ0| < c_t * ε / 2 := by simpa only [h0] using h1
      have h2' : |τ - τ0| < c_t * ε / 2 := h2
      have := abs_add_le (τ - τ0) (τ0 - t μ x0)
      rw [show τ - τ0 + (τ0 - t μ x0) = τ - t μ x0 by ring, abs_sub_comm τ0] at this
      linarith
    rw [Real.dist_eq]; nlinarith
  obtain ⟨hx_J, hx_deriv⟩ := JointC.inv1D hru_lt hR_lt (by norm_num : 1 ≤ 6) ht_J
    (fun μ hμ x hx => lt_of_lt_of_le hc_t_pos (ht'_lb μ hμ x hx)) hx_mem htx_eq hx_cont
  have hx'_pos : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, 0 < derivWithin (x_of_t μ) (Icc (-R) R) τ := by
    intro μ hμ τ hτ
    rw [hx_deriv μ hμ τ hτ]
    exact inv_pos.mpr (lt_of_lt_of_le hc_t_pos
      (ht'_lb μ hμ (x_of_t μ τ) ⟨(hx_mem μ hμ τ hτ).1.le, (hx_mem μ hμ τ hτ).2.le⟩))
  exact ⟨r_u, R, c_t, e_lo, e_hi, t, x_of_t,
    hr_u_pos, hr_u_le, hR_pos, hc_t_pos, he_lo_pos, he_lt,
    hE0_maps, hE0_J, ht_J, ht_zero, ht'_lb, ht_sq, hx_J, hx_zero,
    fun μ hμ τ hτ => ⟨hx_mem μ hμ τ hτ, htx_eq μ hμ τ hτ⟩, hx'_pos⟩

/-- Constructs the 1D Morse coordinate `t(μ, x)` near the fold `u_c(μ)` (`x = u - u_c(μ)`),
its inverse `x_of_t(μ, τ)`, and the smooth positive dispersion factor `K(μ, α, τ)` with its
`α`-derivative `Kα(μ, α, τ)` satisfying all hypotheses of `exists_moser_pc_coord`. -/
theorem exists_morse_pc_data {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hR : PrincipalReg F K 8)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (hucη : ∀ μ ∈ K, 0 < uc μ - 2 * η ∧ uc μ + 2 * η < F.L) :
    ∃ (r_u R δ_K k_lo c_t e_lo : ℝ) (t x_of_t : Par → ℝ → ℝ) (Kf Kα : Par → ℝ → ℝ → ℝ),
      0 < r_u ∧ r_u ≤ η / 4 ∧ 0 < R ∧ 0 < δ_K ∧ 0 < k_lo ∧ 0 < c_t ∧ 0 < e_lo ∧
      -- `E0` lower bound on the collar `Icc (-2*η) (2*η)`
      (∀ μ ∈ K, ∀ x ∈ Icc (-2 * η) (2 * η), e_lo ≤ E0 F.L (F.G 0 μ) (uc μ + x)) ∧
      -- Morse coordinate `t(μ, x)` on `Icc (-r_u) r_u`
      JointC K (-r_u) r_u 6 t ∧
      (∀ μ ∈ K, t μ 0 = 0) ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u, c_t ≤ derivWithin (t μ) (Icc (-r_u) r_u) x) ∧
      (∀ μ ∈ K, ∀ x ∈ Icc (-r_u) r_u,
        F.bandHi μ - fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ + x) = t μ x ^ 2) ∧
      -- Inverse `x_of_t(μ, τ)` on `Icc (-R) R`
      JointC K (-R) R 6 x_of_t ∧
      (∀ μ ∈ K, x_of_t μ 0 = 0) ∧
      (∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, x_of_t μ τ ∈ Ioo (-r_u) r_u ∧ t μ (x_of_t μ τ) = τ) ∧
      (∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, 0 < derivWithin (x_of_t μ) (Icc (-R) R) τ) ∧
      -- `Kf`, `Kα` on `K × [-δ_K, δ_K] × [-R, R]`
      JointC (K ×ˢ Icc (-δ_K) δ_K) (-R) R 5 (fun p τ => Kf p.1 p.2 τ) ∧
      JointC (K ×ˢ Icc (-δ_K) δ_K) (-R) R 5 (fun p τ => Kα p.1 p.2 τ) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-δ_K) δ_K, ∀ τ ∈ Icc (-R) R, k_lo ≤ Kf μ α τ) ∧
      (∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, ∀ α ∈ Icc (-δ_K) δ_K,
        HasDerivWithinAt (fun α' => Kf μ α' τ) (Kα μ α τ) (Icc (-δ_K) δ_K) α) ∧
      (∀ μ ∈ K, ∀ j < 5, ∀ α ∈ Icc (-δ_K) δ_K,
        HasDerivWithinAt (fun β => iteratedDerivWithin j (Kf μ β) (Icc (-R) R) 0)
          (iteratedDerivWithin j (Kα μ α) (Icc (-R) R) 0) (Icc (-δ_K) δ_K) α) ∧
      -- Exact dispersion identities for `Kf`
      (∀ μ ∈ K, ∀ α ∈ Icc (-δ_K) δ_K, ∀ τ ∈ Icc (-R) R,
        let u := uc μ + x_of_t μ τ
        let X := F.bandHi μ - α
        let Υ := (X - F.B 0 μ u) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) u))
        (α ≤ τ ^ 2 → Real.sqrt (τ ^ 2 - α) * Kf μ α τ =
          arccoshR Υ * derivWithin (x_of_t μ) (Icc (-R) R) τ ∧ 1 ≤ Υ) ∧
        (τ ^ 2 ≤ α → Real.sqrt (α - τ ^ 2) * Kf μ α τ =
          Real.arccos Υ * derivWithin (x_of_t μ) (Icc (-R) R) τ ∧ -1 < Υ ∧ Υ ≤ 1)) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨η / 4, 1, 1, 1, 1, 1, fun _ x => x, fun _ τ => τ,
      fun _ _ _ => 1, fun _ _ _ => 0,
      by positivity, le_rfl, one_pos, one_pos, one_pos, one_pos, one_pos,
      by simp, ⟨by simp, fun i _ => by simp⟩, by simp, by simp, by simp,
      ⟨by simp, fun i _ => by simp⟩, by simp, by simp, by simp,
      ⟨by simp, fun i _ => by simp⟩, ⟨by simp, fun i _ => by simp⟩,
      by simp, by simp, by simp, by simp⟩
  obtain ⟨r_u, R, c_t, e_lo, e_hi, t, x_of_t,
      hr_u_pos, hr_u_le, hR_pos, hc_t_pos, he_lo_pos, he_lt,
      hE0_maps, hE0_J, ht_J, ht_zero, ht'_lb, ht_sq, hx_J, hx_zero, hx_inv, hx'_pos⟩ :=
    exists_morse_coord_t F hK hKne hH hR hη uc huc_spec hucη
  have hx_mem : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, x_of_t μ τ ∈ Ioo (-r_u) r_u := fun μ hμ τ hτ => (hx_inv μ hμ τ hτ).1
  have htx_eq : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, t μ (x_of_t μ τ) = τ := fun μ hμ τ hτ => (hx_inv μ hμ τ hτ).2
  have hE0_lb : ∀ μ ∈ K, ∀ x ∈ Icc (-2 * η) (2 * η), e_lo ≤ E0 F.L (F.G 0 μ) (uc μ + x) :=
    fun μ hμ x hx => (hE0_maps μ hμ x hx).1
  have hR_lt : -R < R := by linarith
  have h2η : -2 * η < 2 * η := by linarith
  -- Step 6: Build `Kf(μ, α, τ)` and `Kα(μ, α, τ)` on `K × [-δ_K, δ_K] × [-R, R]`
  set δ_K := 2 * Real.sqrt e_lo
  have hδ_K_pos : 0 < δ_K := by positivity
  set E0t : Par → ℝ → ℝ := fun μ τ => E0 F.L (F.G 0 μ) (uc μ + x_of_t μ τ)
  have hE0t_J : JointC K (-R) R 6 E0t :=
    (hE0_J.of_le (by omega)).comp hR_lt h2η hx_J (fun μ hμ τ hτ => by
      have hm := hx_mem μ hμ τ hτ; constructor <;> linarith [hm.1, hm.2])
  have hE0t_maps : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, E0t μ τ ∈ Icc e_lo e_hi := fun μ hμ τ hτ =>
    hE0_maps μ hμ (x_of_t μ τ) (by have hm := hx_mem μ hμ τ hτ; constructor <;> linarith [hm.1, hm.2])
  -- `v(μ, α, τ) = (τ^2 - α) / √(E0t μ τ)` lies in `[v_lo, v_hi]` with `-4 < v_lo`
  set v_lo : ℝ := -3
  set v_hi : ℝ := (R ^ 2 + δ_K) / Real.sqrt e_lo + 1
  have hv_lt : v_lo < v_hi := by
    dsimp only [v_lo, v_hi]
    linarith [div_nonneg (show 0 ≤ R ^ 2 + δ_K by positivity) (Real.sqrt_nonneg e_lo)]
  have hv_maps : ∀ μ ∈ K, ∀ α ∈ Icc (-δ_K) δ_K, ∀ τ ∈ Icc (-R) R,
      (τ ^ 2 - α) / Real.sqrt (E0t μ τ) ∈ Icc v_lo v_hi := by
    intro μ hμ α hα τ hτ
    have hsqE : Real.sqrt e_lo ≤ Real.sqrt (E0t μ τ) := Real.sqrt_le_sqrt (hE0t_maps μ hμ τ hτ).1
    have hsqE_pos : 0 < Real.sqrt (E0t μ τ) := lt_of_lt_of_le (by positivity) hsqE
    constructor
    · dsimp only [v_lo]
      rw [le_div_iff₀ hsqE_pos]
      nlinarith [sq_nonneg τ, hα.2]
    · dsimp only [v_hi]
      have h1 : τ ^ 2 - α ≤ R ^ 2 + δ_K := by nlinarith [hτ.1, hτ.2, hα.1]
      have h2 : (τ ^ 2 - α) / Real.sqrt (E0t μ τ) ≤ (R ^ 2 + δ_K) / Real.sqrt e_lo :=
        div_le_div₀ (by positivity) h1 (by positivity) hsqE
      linarith
  -- `pcA` is `C^6` on `Icc v_lo v_hi`, so `pcA' = derivWithin pcA (Icc v_lo v_hi)` is `C^5`
  have hpcA_cd6 : ContDiffOn ℝ (6 : WithTop ℕ∞) pcA (Icc v_lo v_hi) :=
    pcA_contDiffOn (by norm_num : (-4 : ℝ) < v_lo) hv_lt 6
  set pcA' : ℝ → ℝ := derivWithin pcA (Icc v_lo v_hi)
  have hpcA'_cd5 : ContDiffOn ℝ (5 : WithTop ℕ∞) pcA' (Icc v_lo v_hi) :=
    hpcA_cd6.derivWithin (uniqueDiffOn_Icc hv_lt) (by norm_num)
  -- Lift `x_of_t'`, `E0t^{-1/4}`, `E0t^{-1/2}`, `E0t^{-3/4}`, `v` to `JointC (K ×ˢ Icc (-δ_K) δ_K) (-R) R 5`
  set KP := K ×ˢ Icc (-δ_K) δ_K
  have hx'_J : JointC KP (-R) R 5 (fun p τ => derivWithin (x_of_t p.1) (Icc (-R) R) τ) :=
    (hx_J.deriv' hR_lt).lift_fst
  have hE0t_p14 : JointC KP (-R) R 5 (fun p τ => (E0t p.1 τ) ^ (-(1 / 4 : ℝ))) :=
    (JointC.comp_fixed hR_lt he_lt (contDiffOn_rpow_const_pos he_lo_pos 5)
      (hE0t_J.of_le (by omega)) hE0t_maps).lift_fst
  have hE0t_p12 : JointC KP (-R) R 5 (fun p τ => (E0t p.1 τ) ^ (-(1 / 2 : ℝ))) :=
    (JointC.comp_fixed hR_lt he_lt (contDiffOn_rpow_const_pos he_lo_pos 5)
      (hE0t_J.of_le (by omega)) hE0t_maps).lift_fst
  have hE0t_p34 : JointC KP (-R) R 5 (fun p τ => (E0t p.1 τ) ^ (-(3 / 4 : ℝ))) :=
    (JointC.comp_fixed hR_lt he_lt (contDiffOn_rpow_const_pos he_lo_pos 5)
      (hE0t_J.of_le (by omega)) hE0t_maps).lift_fst
  have hv_J : JointC KP (-R) R 5 (fun p τ => (τ ^ 2 - p.2) / Real.sqrt (E0t p.1 τ)) := by
    have hτ2 : JointC KP (-R) R 5 (fun _ τ => τ ^ 2) := by
      simpa only [sq] using (JointC.id hR_lt 5).mul hR_lt (JointC.id hR_lt 5)
    have hαc : JointC KP (-R) R 5 (fun p _ => p.2) := JointC.const hR_lt 5 continuousOn_snd
    refine ((hτ2.sub hR_lt hαc).mul hR_lt hE0t_p12).congr (fun p hp τ hτ => ?_)
    have hpos : 0 < E0t p.1 τ := lt_of_lt_of_le he_lo_pos (hE0t_maps p.1 hp.1 τ hτ).1
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  set Kf : Par → ℝ → ℝ → ℝ := fun μ α τ =>
    derivWithin (x_of_t μ) (Icc (-R) R) τ * (E0t μ τ) ^ (-(1 / 4 : ℝ)) *
      pcA ((τ ^ 2 - α) / Real.sqrt (E0t μ τ))
  set Kα : Par → ℝ → ℝ → ℝ := fun μ α τ =>
    -(derivWithin (x_of_t μ) (Icc (-R) R) τ * (E0t μ τ) ^ (-(3 / 4 : ℝ)) *
      pcA' ((τ ^ 2 - α) / Real.sqrt (E0t μ τ)))
  have hKf_J : JointC KP (-R) R 5 (fun p τ => Kf p.1 p.2 τ) :=
    (hx'_J.mul hR_lt hE0t_p14).mul hR_lt
      (JointC.comp_fixed hR_lt hv_lt (hpcA_cd6.of_le (by norm_num)) hv_J
        (fun p hp τ hτ => hv_maps p.1 hp.1 p.2 hp.2 τ hτ))
  have hKα_J : JointC KP (-R) R 5 (fun p τ => Kα p.1 p.2 τ) :=
    ((hx'_J.mul hR_lt hE0t_p34).mul hR_lt
      (JointC.comp_fixed hR_lt hv_lt hpcA'_cd5 hv_J
        (fun p hp τ hτ => hv_maps p.1 hp.1 p.2 hp.2 τ hτ))).neg hR_lt
  -- Uniform lower bound `k_lo > 0` for `Kf` on compact `KP × [-R, R]`
  have hKf_pos : ∀ q ∈ KP ×ˢ Icc (-R) R, 0 < Kf q.1.1 q.1.2 q.2 := by
    rintro ⟨⟨μ, α⟩, τ⟩ ⟨⟨hμ, hα⟩, hτ⟩
    have h1 : 0 < derivWithin (x_of_t μ) (Icc (-R) R) τ := hx'_pos μ hμ τ hτ
    have h2 : 0 < (E0t μ τ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le he_lo_pos (hE0t_maps μ hμ τ hτ).1) _
    have h3 : 0 < pcA ((τ ^ 2 - α) / Real.sqrt (E0t μ τ)) :=
      pcA_pos (lt_of_lt_of_le (by norm_num : (-4 : ℝ) < v_lo) (hv_maps μ hμ α hα τ hτ).1)
    dsimp only [Kf]; positivity
  obtain ⟨qK, hqK_mem, hqK_min⟩ :=
    ((hK.prod isCompact_Icc).prod isCompact_Icc).exists_isMinOn
      ((hKne.prod ⟨0, by constructor <;> linarith⟩).prod ⟨0, by constructor <;> linarith⟩) hKf_J.continuousOn
  set k_lo := Kf qK.1.1 qK.1.2 qK.2
  have hk_lo_pos : 0 < k_lo := hKf_pos qK hqK_mem
  have hKf_lb : ∀ μ ∈ K, ∀ α ∈ Icc (-δ_K) δ_K, ∀ τ ∈ Icc (-R) R, k_lo ≤ Kf μ α τ :=
    fun μ hμ α hα τ hτ => isMinOn_iff.mp hqK_min ((μ, α), τ) ⟨⟨hμ, hα⟩, hτ⟩
  -- `HasDerivWithinAt` of `α ↦ Kf μ α τ` = `Kα μ α τ`
  have hKf_dα : ∀ μ ∈ K, ∀ τ ∈ Icc (-R) R, ∀ α ∈ Icc (-δ_K) δ_K,
      HasDerivWithinAt (fun α' => Kf μ α' τ) (Kα μ α τ) (Icc (-δ_K) δ_K) α := by
    intro μ hμ τ hτ α hα
    have hEpos : 0 < E0t μ τ := lt_of_lt_of_le he_lo_pos (hE0t_maps μ hμ τ hτ).1
    have harg : HasDerivWithinAt (fun α' => (τ ^ 2 - α') / Real.sqrt (E0t μ τ))
        (-(1 / Real.sqrt (E0t μ τ))) (Icc (-δ_K) δ_K) α := by
      have h1 := ((hasDerivWithinAt_id α (Icc (-δ_K) δ_K)).const_sub (τ ^ 2)).div_const (Real.sqrt (E0t μ τ))
      refine h1.congr_deriv ?_; ring
    have hpcA_d : HasDerivWithinAt pcA (pcA' ((τ ^ 2 - α) / Real.sqrt (E0t μ τ)))
        (Icc v_lo v_hi) ((τ ^ 2 - α) / Real.sqrt (E0t μ τ)) :=
      ((hpcA_cd6.of_le (by norm_num)).differentiableOn one_ne_zero _ (hv_maps μ hμ α hα τ hτ)).hasDerivWithinAt
    have hcomp := (hpcA_d.comp α harg (fun α' hα' => hv_maps μ hμ α' hα' τ hτ)).const_mul
      (derivWithin (x_of_t μ) (Icc (-R) R) τ * (E0t μ τ) ^ (-(1 / 4 : ℝ)))
    refine hcomp.congr_deriv ?_
    dsimp only [Kα]
    have hpow : (E0t μ τ) ^ (-(1 / 4 : ℝ)) * (Real.sqrt (E0t μ τ))⁻¹ = (E0t μ τ) ^ (-(3 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hEpos.le, ← Real.rpow_add hEpos]
      congr 1; norm_num
    calc derivWithin (x_of_t μ) (Icc (-R) R) τ * (E0t μ τ) ^ (-(1 / 4 : ℝ)) *
          (pcA' ((τ ^ 2 - α) / Real.sqrt (E0t μ τ)) * -(1 / Real.sqrt (E0t μ τ)))
        = -(derivWithin (x_of_t μ) (Icc (-R) R) τ *
          ((E0t μ τ) ^ (-(1 / 4 : ℝ)) * (Real.sqrt (E0t μ τ))⁻¹) *
          pcA' ((τ ^ 2 - α) / Real.sqrt (E0t μ τ))) := by ring
      _ = -(derivWithin (x_of_t μ) (Icc (-R) R) τ * (E0t μ τ) ^ (-(3 / 4 : ℝ)) *
          pcA' ((τ ^ 2 - α) / Real.sqrt (E0t μ τ))) := by rw [hpow]
  -- Exact dispersion identities
  have hdisp : ∀ μ ∈ K, ∀ α ∈ Icc (-δ_K) δ_K, ∀ τ ∈ Icc (-R) R,
      let u := uc μ + x_of_t μ τ
      let X := F.bandHi μ - α
      let Υ := (X - F.B 0 μ u) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) u))
      (α ≤ τ ^ 2 → Real.sqrt (τ ^ 2 - α) * Kf μ α τ =
        arccoshR Υ * derivWithin (x_of_t μ) (Icc (-R) R) τ ∧ 1 ≤ Υ) ∧
      (τ ^ 2 ≤ α → Real.sqrt (α - τ ^ 2) * Kf μ α τ =
        Real.arccos Υ * derivWithin (x_of_t μ) (Icc (-R) R) τ ∧ -1 < Υ ∧ Υ ≤ 1) := by
    intro μ hμ α hα τ hτ
    dsimp only
    set u := uc μ + x_of_t μ τ
    set v := (τ ^ 2 - α) / Real.sqrt (E0t μ τ)
    have hEpos : 0 < E0t μ τ := lt_of_lt_of_le he_lo_pos (hE0t_maps μ hμ τ hτ).1
    have hsqE : 0 < Real.sqrt (E0t μ τ) := Real.sqrt_pos.mpr hEpos
    have hΥ : (F.bandHi μ - α - F.B 0 μ u) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) u)) = 1 + v / 2 := by
      have hsq := ht_sq μ hμ (x_of_t μ τ) ⟨(hx_mem μ hμ τ hτ).1.le, (hx_mem μ hμ τ hτ).2.le⟩
      rw [htx_eq μ hμ τ hτ] at hsq
      have hf : fPlus F.L (F.G 0 μ) (F.B 0 μ) u = F.B 0 μ u + 2 * Real.sqrt (E0t μ τ) := rfl
      have hnum : F.bandHi μ - α - F.B 0 μ u = 2 * Real.sqrt (E0t μ τ) + (τ ^ 2 - α) := by
        linarith
      change (F.bandHi μ - α - F.B 0 μ u) / (2 * Real.sqrt (E0t μ τ)) = 1 + v / 2
      rw [hnum]; dsimp only [v]; field_simp
    have hpow4 : Real.sqrt (Real.sqrt (E0t μ τ))⁻¹ = (E0t μ τ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg hEpos.le, ← Real.rpow_mul hEpos.le]
      congr 1; norm_num
    rw [hΥ]
    constructor
    · intro hle
      have hv_nn : 0 ≤ v := div_nonneg (sub_nonneg.mpr hle) hsqE.le
      refine ⟨?_, by linarith⟩
      rw [← sqrt_mul_pcA_eq_arccoshR hv_nn]
      have hsqv : Real.sqrt v = Real.sqrt (τ ^ 2 - α) * (E0t μ τ) ^ (-(1 / 4 : ℝ)) := by
        dsimp only [v]
        rw [div_eq_mul_inv, Real.sqrt_mul (sub_nonneg.mpr hle), hpow4]
      rw [hsqv]; dsimp only [Kf]; ring
    · intro hle
      have hv_np : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hsqE.le
      have hv_lo' : -4 < v := lt_of_lt_of_le (by norm_num : (-4 : ℝ) < v_lo) (hv_maps μ hμ α hα τ hτ).1
      refine ⟨?_, by linarith, by linarith⟩
      rw [← sqrt_neg_mul_pcA_eq_arccos hv_lo' hv_np]
      have hsqv : Real.sqrt (-v) = Real.sqrt (α - τ ^ 2) * (E0t μ τ) ^ (-(1 / 4 : ℝ)) := by
        have hnv : -v = (α - τ ^ 2) * (Real.sqrt (E0t μ τ))⁻¹ := by dsimp only [v]; ring
        rw [hnv, Real.sqrt_mul (sub_nonneg.mpr hle), hpow4]
      rw [hsqv]; dsimp only [Kf]; ring
  have hKf0_dα : ∀ μ ∈ K, ∀ j < 5, ∀ α ∈ Icc (-δ_K) δ_K,
      HasDerivWithinAt (fun β => iteratedDerivWithin j (Kf μ β) (Icc (-R) R) 0)
        (iteratedDerivWithin j (Kα μ α) (Icc (-R) R) 0) (Icc (-δ_K) δ_K) α := by
    intro μ hμ j hj α hα
    have hG_J : JointC (Icc (-δ_K) δ_K) (-R) R 5 (fun β τ => Kα μ β τ) :=
      hKα_J.fix_fst hμ
    exact hasDerivWithinAt_iteratedDerivWithin_param hδ_K_pos hR_pos
      (fun β hβ => hKf_J.1 (μ, β) ⟨hμ, hβ⟩) hG_J
      (fun β hβ τ hτ => hKf_dα μ hμ τ hτ β hβ) hj.le ⟨by linarith, by linarith⟩ hα
  exact ⟨r_u, R, δ_K, k_lo, c_t, e_lo, t, x_of_t, Kf, Kα,
    hr_u_pos, hr_u_le, hR_pos, hδ_K_pos, hk_lo_pos, hc_t_pos, he_lo_pos,
    hE0_lb, ht_J, ht_zero, ht'_lb, ht_sq, hx_J, hx_zero,
    fun μ hμ τ hτ => ⟨hx_mem μ hμ τ hτ, htx_eq μ hμ τ hτ⟩, hx'_pos,
    hKf_J, hKα_J, hKf_lb, hKf_dα, hKf0_dα, hdisp⟩

end FormalResearch.JacobiEigenvectors.Charts
