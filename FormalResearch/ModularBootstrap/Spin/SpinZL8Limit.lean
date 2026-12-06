module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL8NoCancel
public import FormalResearch.ModularBootstrap.SlitStrip.EntropyAndDeficit
public import FormalResearch.Special.AiryCftLemHp
public import FormalResearch.Special.AiryCftSignUncertainty

/-!
# SPIN-Z Part L (L11, second module): the limit argument of Theorem L.8, abstractly

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, proof of Theorem L.8
(`spinnotes:L8`). This module is the SPIN-Z-free part of the proof: from a sequence of row systems
`H n j` (the rows `H̃_j` of `eq:L32`), `F n j` (the rows `F̃_{n,j}`), weights `ω n j` and the six
analytic facts collected in `L8Limit` (normal family, `ℓ¹` bound, nonnegativity on `(-∞, u₁]`, signed
mass, nontriviality, raw average, Hardy control), it derives `u₁ ≤ a₁` (`L8Limit.le_airyZero`):
diagonal Montel (`montel_exhaustion_entire`), Fatou, `airy_lemHp_class`, the no-cancellation lemma of
`SpinZL8NoCancel` and `airy_sign_uncertainty`.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.Special FormalResearch.ModularBootstrap

/-- **The row-level analytic input of the Theorem L.8 limit argument** (rows `H n j`, `F n j`,
weights `ω n j`, near-slit densities `W n`): the facts about the concrete rows that do not involve
the feasibility threshold `u₁`. Each field is one step of the proof of `spinnotes:L8`, stated for the
weighted sums `𝓗 n = ∑_{j < J n} ω n j H n j`, `Ψ n = ∑_j ω n j F n j`. They are proved for the
concrete Airy rows in `SpinZL8Rows` and `SpinZL8Hardy`. -/
structure L8RowFacts (J : ℕ → ℕ) (H F : ℕ → ℕ → ℂ → ℂ) (ω : ℕ → ℕ → ℝ)
    (W : ℕ → ℝ → ℝ) : Prop where
  ω_nonneg : ∀ n j, 0 ≤ ω n j
  ω_le_one : ∀ n j, ω n j ≤ 1
  /-- rows are holomorphic on every disc, eventually -/
  hol : ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop, ∀ j < J n, DifferentiableOn ℂ (H n j) (ball 0 R)
  /-- rows are real-symmetric -/
  conj_symm : ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop, ∀ j < J n, ∀ z ∈ ball (0 : ℂ) R,
    H n j (conj z) = conj (H n j z)
  /-- the `ℓ¹` row sum is locally bounded (`eq:L-damped-inverse` and `∑ D_j ≤ C`) -/
  bdd : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) R,
    ∑ j ∈ Finset.range (J n), ‖H n j z‖ ≤ C
  /-- `∫_{-R}^R |𝓗 n| ≤ C`, uniformly in `R` (Fatou step) -/
  l1 : ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop,
    ∫ x in (-R)..R, ‖rowSum (J n) (ω n) (H n) (x : ℂ)‖ ≤ C
  /-- the raw average `Ψ n - 𝓗 n → 0` locally uniformly on the slit plane (`eq:L-raw-average`) -/
  raw : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) R, z ∈ Complex.slitPlane →
    ‖rowSum (J n) (ω n) (F n) z - rowSum (J n) (ω n) (H n) z‖ ≤ ε
  /-- the near-slit densities `W n` (`|t| ∑_j ω_j |F̃_{n,j}(-t²)|` on `|t| < √L_n`) -/
  W_meas : ∀ n, AEMeasurable (W n) volume
  W_nonneg : ∀ n t, 0 ≤ W n t
  /-- the total mass of the near-slit densities is bounded (`eq:airy-band-mass`) -/
  W_mass : ∃ CW : ℝ, ∀ n, ∫⁻ t, ENNReal.ofReal (W n t) ≤ ENNReal.ofReal CW
  /-- Hardy control (`eq:L41` summed over rows, with the `(1 + o(1))` factors and `E₁`) -/
  hardy : ∀ y : ℝ, 0 < y → ∀ X : ℝ, 0 < X → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Icc (-X) X,
    ENNReal.ofReal ‖airyQG (rowSum (J n) (ω n) (F n)) ((x : ℂ) + (y : ℂ) * I)‖ ≤
      ENNReal.ofReal (1 + ε) *
        (∫⁻ t, ENNReal.ofReal (poissonKernel x y t) * ENNReal.ofReal (W n t)) + ENNReal.ofReal ε

/-- **The analytic input of the Theorem L.8 limit argument**: the row facts `L8RowFacts` together with
the three facts about the feasible band `ũ ≤ u₁` (negative mass, signed mass, nontriviality). -/
structure L8Limit (J : ℕ → ℕ) (H F : ℕ → ℕ → ℂ → ℂ) (ω : ℕ → ℕ → ℝ) (u₁ : ℝ)
    (W : ℕ → ℝ → ℝ) : Prop extends L8RowFacts J H F ω W where
  /-- the negative mass on the feasible band vanishes: `∑_j ω ∫_{-R}^{u₁} (Re H_j)_- → 0` -/
  neg : ∀ R : ℝ, -R < u₁ → Tendsto (fun n => ∑ j ∈ Finset.range (J n),
    ω n j * ∫ x in (-R)..u₁, max (-(H n j (x : ℂ)).re) 0) atTop (𝓝 0)
  /-- the signed mass `∫_{-R}^R 𝓗 n ≤ C e^{-c R^{3/2}} + o(1)` -/
  signed : ∃ C c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R → ∀ ε > 0, ∀ᶠ n in atTop,
    ∫ x in (-R)..R, (rowSum (J n) (ω n) (H n) (x : ℂ)).re ≤ C * Real.exp (-c * R ^ (3 / 2 : ℝ)) + ε
  /-- nontriviality: the weighted absolute mass on `[-R, R]` stays `≥ 1/16` -/
  nontriv : ∃ R₁ : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ᶠ n in atTop,
    1 / 16 ≤ ∑ j ∈ Finset.range (J n), ω n j * ∫ x in (-R)..R, ‖H n j (x : ℂ)‖

/-! ### Measure-theoretic helpers for the Hardy step -/

/-- **Fatou step.** If `a m x → φ x` on `[-X, X]` and `a m x ≤ c · Qe m x + e` eventually uniformly,
with `∫ Qe m ≤ M`, then `∫_{[-X,X]} φ ≤ c M + e · 2X`. -/
lemma fatou_poisson {φ : ℝ → ℝ≥0∞} {Qe a : ℕ → ℝ → ℝ≥0∞} {X : ℝ} {c e M : ℝ≥0∞}
    (hmeas : ∀ m, AEMeasurable (Qe m) volume)
    (hlim : ∀ x ∈ Icc (-X) X, Tendsto (fun m => a m x) atTop (𝓝 (φ x)))
    (hbound : ∀ᶠ m in atTop, ∀ x ∈ Icc (-X) X, a m x ≤ c * Qe m x + e)
    (hQ : ∀ m, ∫⁻ x, Qe m x ≤ M) :
    ∫⁻ x in Icc (-X) X, φ x ≤ c * M + e * ENNReal.ofReal (X - -X) := by
  set h : ℕ → ℝ → ℝ≥0∞ := fun m x => c * Qe m x + e with hh
  have hhm : ∀ m, AEMeasurable (h m) volume := fun m => ((hmeas m).const_mul c).add_const e
  have h1 : ∀ x ∈ Icc (-X) X, φ x ≤ liminf (fun m => h m x) atTop := by
    intro x hx
    have := (hlim x hx).liminf_eq
    rw [← this]
    exact Filter.liminf_le_liminf ((hbound.mono fun m hm => hm x hx))
  calc ∫⁻ x in Icc (-X) X, φ x
      ≤ ∫⁻ x in Icc (-X) X, liminf (fun m => h m x) atTop :=
        setLIntegral_mono' measurableSet_Icc h1
    _ ≤ liminf (fun m => ∫⁻ x in Icc (-X) X, h m x) atTop :=
        lintegral_liminf_le' fun m => (hhm m).restrict
    _ ≤ c * M + e * ENNReal.ofReal (X - -X) := by
        refine liminf_le_of_frequently_le' (Eventually.of_forall fun m => ?_).frequently
        calc ∫⁻ x in Icc (-X) X, h m x
            = c * (∫⁻ x in Icc (-X) X, Qe m x) + e * volume (Icc (-X) X) := by
              simp only [hh]
              rw [lintegral_add_right _ measurable_const, lintegral_const_mul'' c ((hmeas m).restrict),
                setLIntegral_const]
          _ ≤ c * M + e * ENNReal.ofReal (X - -X) := by
              rw [Real.volume_Icc]
              exact add_le_add (mul_le_mul_right
                ((setLIntegral_le_lintegral (Icc (-X) X) (Qe m)).trans (hQ m)) c) le_rfl

/-- The `x`-integral of the Poisson kernel is `1`. -/
lemma lintegral_poissonKernel_x {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (poissonKernel x y t) = 1 := by
  have hsymm : ∀ x, poissonKernel x y t = poissonKernel t y x := fun x => by
    unfold poissonKernel; ring_nf
  simp_rw [hsymm]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_poissonKernel t hy)
    (Eventually.of_forall fun σ => poissonKernel_nonneg hy.le σ), integral_poissonKernel t hy]
  simp

/-- Tonelli: the Poisson transform of an `L¹` density has `x`-mass at most the density's mass. -/
lemma lintegral_poisson_transform_le {y : ℝ} (hy : 0 < y) {W : ℝ → ℝ} (hW : AEMeasurable W volume) :
    ∫⁻ x, ∫⁻ t, ENNReal.ofReal (poissonKernel x y t) * ENNReal.ofReal (W t) =
      ∫⁻ t, ENNReal.ofReal (W t) := by
  have hmeasP : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (poissonKernel p.1 y p.2)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold poissonKernel; fun_prop
  have hWs : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (W p.2)) (volume.prod volume) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hW).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hjoint : AEMeasurable (Function.uncurry fun x t : ℝ =>
      ENNReal.ofReal (poissonKernel x y t) * ENNReal.ofReal (W t)) (volume.prod volume) :=
    hmeasP.aemeasurable.mul hWs
  rw [lintegral_lintegral_swap hjoint]
  refine lintegral_congr fun t => ?_
  have hmx : Measurable (fun x : ℝ => ENNReal.ofReal (poissonKernel x y t)) :=
    ENNReal.measurable_ofReal.comp (by unfold poissonKernel; fun_prop)
  rw [lintegral_mul_const _ hmx, lintegral_poissonKernel_x hy t, one_mul]

namespace L8RowFacts

variable {J : ℕ → ℕ} {H F : ℕ → ℕ → ℂ → ℂ} {ω : ℕ → ℕ → ℝ} {W : ℕ → ℝ → ℝ}

/-- Diagonal Montel for `𝓗 n` from `L8RowFacts` alone. -/
lemma exists_limit (h : L8RowFacts J H F ω W) :
    ∃ (θ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono θ ∧ Differentiable ℂ f ∧
      TendstoLocallyUniformlyOn (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ := by
  have hhol : ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop,
      DifferentiableOn ℂ (rowSum (J n) (ω n) (H n)) (ball 0 R) := by
    intro R hR
    refine (h.hol R hR).mono fun n hn => ?_
    unfold rowSum
    exact DifferentiableOn.fun_sum fun j hj =>
      (differentiableOn_const _).mul (hn j (Finset.mem_range.1 hj))
  have hbdd : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) R,
      ‖rowSum (J n) (ω n) (H n) z‖ ≤ M := by
    intro R hR
    obtain ⟨C, hC⟩ := h.bdd R hR
    refine ⟨C, hC.mono fun n hn z hz => ?_⟩
    unfold rowSum
    calc ‖∑ j ∈ Finset.range (J n), (ω n j : ℂ) * H n j z‖
        ≤ ∑ j ∈ Finset.range (J n), ‖(ω n j : ℂ) * H n j z‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (J n), ‖H n j z‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.ω_nonneg _ _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (h.ω_le_one _ _)
      _ ≤ C := hn z hz
  obtain ⟨θ, f, hθ, hf, hlim⟩ := montel_exhaustion_entire (fun n => rowSum (J n) (ω n) (H n)) hhol hbdd
  exact ⟨θ, f, hθ, hf, hlim⟩

/-- Reindexing `L8RowFacts` along a strictly monotone subsequence preserves all fields. -/
lemma comp_strictMono (h : L8RowFacts J H F ω W) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    L8RowFacts (J ∘ φ) (H ∘ φ) (F ∘ φ) (ω ∘ φ) (W ∘ φ) := by
  have ht := hφ.tendsto_atTop
  refine ⟨fun n j => h.ω_nonneg (φ n) j, fun n j => h.ω_le_one (φ n) j,
    fun R hR => ht.eventually (h.hol R hR),
    fun R hR => ht.eventually (h.conj_symm R hR),
    fun R hR => let ⟨C, hC⟩ := h.bdd R hR; ⟨C, ht.eventually hC⟩,
    let ⟨C, hC⟩ := h.l1; ⟨C, fun R hR => ht.eventually (hC R hR)⟩,
    fun R hR ε hε => ht.eventually (h.raw R hR ε hε),
    fun n => h.W_meas (φ n), fun n t => h.W_nonneg (φ n) t,
    let ⟨CW, hCW⟩ := h.W_mass; ⟨CW, fun n => hCW (φ n)⟩,
    fun y hy X hX ε hε => ht.eventually (h.hardy y hy X hX ε hε)⟩

/-- Every subsequence of `𝓗 n` admits a further locally uniformly convergent entire subsequence. -/
lemma exists_subseq_limit (h : L8RowFacts J H F ω W) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono ψ ∧ Differentiable ℂ f ∧
      TendstoLocallyUniformlyOn
        (fun m => rowSum (J (φ (ψ m))) (ω (φ (ψ m))) (H (φ (ψ m)))) f atTop univ :=
  (h.comp_strictMono hφ).exists_limit

section limit
variable {θ : ℕ → ℕ} {f : ℂ → ℂ}

/-- Uniform convergence of the extracted subsequence on closed discs. -/
lemma unif_closedBall (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ z ∈ closedBall (0 : ℂ) R,
      ‖rowSum (J (θ m)) (ω (θ m)) (H (θ m)) z - f z‖ ≤ ε := by
  have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hlim
    (closedBall 0 R) (Set.subset_univ _) (isCompact_closedBall _ _)
  have h2 := Metric.tendstoUniformlyOn_iff.1 h1 ε hε
  refine h2.mono fun m hm z hz => ?_
  have := hm z hz
  rw [dist_eq_norm, ← norm_neg, neg_sub] at this
  exact this.le

/-- The limit is real-symmetric. -/
lemma limit_conj (h : L8RowFacts J H F ω W) (hθ : StrictMono θ)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) (z : ℂ) :
    f (conj z) = conj (f z) := by
  have h1 : Tendsto (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (conj z)) atTop (𝓝 (f (conj z))) :=
    hlim.tendsto_at (mem_univ _)
  have h2 : Tendsto (fun m => conj (rowSum (J (θ m)) (ω (θ m)) (H (θ m)) z)) atTop
      (𝓝 (conj (f z))) :=
    (Complex.continuous_conj.tendsto _).comp (hlim.tendsto_at (mem_univ _))
  have hev : ∀ᶠ m in atTop, rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (conj z) =
      conj (rowSum (J (θ m)) (ω (θ m)) (H (θ m)) z) := by
    have hR : (0 : ℝ) ≤ ‖z‖ + 1 := by positivity
    have hz : z ∈ ball (0 : ℂ) (‖z‖ + 1) := by rw [mem_ball_zero_iff]; linarith
    filter_upwards [hθ.tendsto_atTop.eventually (h.conj_symm (‖z‖ + 1) hR)] with m hm
    unfold rowSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_mul, Complex.conj_ofReal, hm j (Finset.mem_range.1 hj) z hz]
  exact tendsto_nhds_unique (h1.congr' hev) h2

/-- Eventually `𝓗 (θ m)` is continuous on the real segment `[-R, R]`. -/
lemma eventually_continuousOn (h : L8RowFacts J H F ω W) (hθ : StrictMono θ) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ m in atTop, ContinuousOn (fun x : ℝ => rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (x : ℂ))
      (Icc (-R) R) := by
  have hmem : ∀ y ∈ Icc (-R) R, (y : ℂ) ∈ ball (0 : ℂ) (R + 1) := by
    intro y hy
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have : |y| ≤ R := abs_le.2 ⟨hy.1, hy.2⟩
    linarith
  filter_upwards [hθ.tendsto_atTop.eventually (h.hol (R + 1) (by linarith))] with m hm
  have hd : DifferentiableOn ℂ (rowSum (J (θ m)) (ω (θ m)) (H (θ m))) (ball 0 (R + 1)) := by
    unfold rowSum
    exact DifferentiableOn.fun_sum fun j hj =>
      (differentiableOn_const _).mul (hm j (Finset.mem_range.1 hj))
  exact hd.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun y hy => hmem y hy)

/-- `∫_{-R}^R ‖f‖ ≤ C` for the limit. -/
lemma limit_l1_bound (h : L8RowFacts J H F ω W) (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) :
    ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R → ∫ x in (-R)..R, ‖f (x : ℂ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.l1
  refine ⟨C, fun R hR => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (2 * R + 1) := by positivity
  obtain ⟨m, hm1, hm2, hm3⟩ := ((hθ.tendsto_atTop.eventually (hC R hR)).and
    ((eventually_continuousOn h hθ R hR).and (unif_closedBall hlim R hε'))).exists
  have hfc : Continuous fun x : ℝ => ‖f (x : ℂ)‖ :=
    (hf.continuous.comp Complex.continuous_ofReal).norm
  have hint1 : IntervalIntegrable (fun x : ℝ => ‖f (x : ℂ)‖) volume (-R) R :=
    hfc.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x : ℝ =>
      ‖rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (x : ℂ)‖ + ε / (2 * R + 1)) volume (-R) R :=
    (hm2.norm.intervalIntegrable_of_Icc (by linarith)).add intervalIntegrable_const
  calc ∫ x in (-R)..R, ‖f (x : ℂ)‖
      ≤ ∫ x in (-R)..R, (‖rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (x : ℂ)‖ + ε / (2 * R + 1)) := by
        refine intervalIntegral.integral_mono_on (by linarith) hint1 hint2 fun x hx => ?_
        have := hm3 (x : ℂ) (by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.2 ⟨hx.1, hx.2⟩)
        have h4 : ‖f (x : ℂ)‖ ≤ ‖rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (x : ℂ)‖ +
            ‖rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (x : ℂ) - f (x : ℂ)‖ := by
          calc ‖f (x : ℂ)‖ = ‖rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (x : ℂ) -
                (rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (x : ℂ) - f (x : ℂ))‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _
        linarith
    _ = (∫ x in (-R)..R, ‖rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (x : ℂ)‖) + (R - -R) * (ε / (2 * R + 1)) := by
        rw [intervalIntegral.integral_add (hm2.norm.intervalIntegrable_of_Icc (by linarith))
          intervalIntegrable_const]
        simp only [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ C + ε := by
        have h5 : (R - -R) * (ε / (2 * R + 1)) ≤ ε := by
          rw [show R - -R = 2 * R by ring, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        linarith

/-- The limit is integrable on `ℝ`. -/
lemma limit_integrable (h : L8RowFacts J H F ω W) (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) :
    Integrable (fun x : ℝ => f (x : ℂ)) := by
  obtain ⟨C, hC⟩ := limit_l1_bound h hθ hf hlim
  have hfc : Continuous fun x : ℝ => f (x : ℂ) := hf.continuous.comp Complex.continuous_ofReal
  refine integrable_of_intervalIntegral_norm_bounded (a := fun i : ℕ => -(i : ℝ))
    (b := fun i : ℕ => (i : ℝ)) (l := atTop) C
    (fun i => hfc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop ?_
  filter_upwards [Eventually.of_forall fun i : ℕ => (Nat.cast_nonneg i : (0 : ℝ) ≤ i)] with i hi
  simpa using hC (i : ℝ) hi

/-- The raw average `Ψ n → f` pointwise on the slit plane. -/
lemma psi_tendsto (h : L8RowFacts J H F ω W) (hθ : StrictMono θ)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ)
    {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    Tendsto (fun m => rowSum (J (θ m)) (ω (θ m)) (F (θ m)) w) atTop (𝓝 (f w)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hR : (0 : ℝ) ≤ ‖w‖ + 1 := by positivity
  have hwb : w ∈ ball (0 : ℂ) (‖w‖ + 1) := by rw [mem_ball_zero_iff]; linarith
  filter_upwards [hθ.tendsto_atTop.eventually (h.raw (‖w‖ + 1) hR (ε / 3) (by positivity)),
    unif_closedBall hlim (‖w‖ + 1) (show 0 < ε / 3 by positivity)] with m h1 h2
  have h3 := h1 w hwb hw
  have h4 := h2 w (mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hwb).le)
  rw [dist_eq_norm]
  calc ‖rowSum (J (θ m)) (ω (θ m)) (F (θ m)) w - f w‖
      = ‖(rowSum (J (θ m)) (ω (θ m)) (F (θ m)) w - rowSum (J (θ m)) (ω (θ m)) (H (θ m)) w) +
          (rowSum (J (θ m)) (ω (θ m)) (H (θ m)) w - f w)‖ := by congr 1; ring
    _ ≤ ε / 3 + ε / 3 := (norm_add_le _ _).trans (add_le_add h3 h4)
    _ < ε := by linarith

/-- `-z²` lies in the slit plane for `Im z > 0`. -/
lemma neg_sq_mem_slitPlane {z : ℂ} (hz : 0 < z.im) : -(z ^ 2) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hx : z.re = 0
  · left
    have : (-(z ^ 2)).re = z.im ^ 2 := by simp [sq, hx]
    rw [this]; positivity
  · right
    have : (-(z ^ 2)).im = -(2 * z.re * z.im) := by simp [sq]; ring
    rw [this]
    have : z.re * z.im ≠ 0 := mul_ne_zero hx hz.ne'
    intro h0; apply this; linarith

/-- **Hardy control of the limit** (the `∫|z f(-z²) E₁|` bound of the paper). -/
lemma limit_hardy (h : L8RowFacts J H F ω W) (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 0 < y →
      ∫⁻ x : ℝ, ‖airyQG f ((x : ℂ) + (y : ℂ) * I)‖ₑ ≤ ENNReal.ofReal B := by
  obtain ⟨CW, hCW⟩ := h.W_mass
  set B : ℝ := max CW 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  refine ⟨B, hB0, fun y hy => ?_⟩
  set φ : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ‖airyQG f ((x : ℂ) + (y : ℂ) * I)‖ with hφ
  have hφm : Measurable φ := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine Continuous.measurable ?_
    unfold airyQG
    have : Continuous fun x : ℝ => ((x : ℂ) + (y : ℂ) * I) := by fun_prop
    have hfc := hf.continuous
    fun_prop
  -- the bound on `[-X, X]`
  have hX : ∀ X : ℝ, 0 < X → ∫⁻ x in Icc (-X) X, φ x ≤ ENNReal.ofReal B := by
    intro X hXpos
    refine ENNReal.le_of_forall_pos_le_add fun ε' hε' _ => ?_
    set ε : ℝ := (ε' : ℝ) / (B + 2 * X + 1) with hε
    have hε0 : 0 < ε := by
      have : (0 : ℝ) < ε' := by exact_mod_cast hε'
      rw [hε]; positivity
    have hmain := fatou_poisson (φ := φ) (X := X)
      (Qe := fun m x => ∫⁻ t, ENNReal.ofReal (poissonKernel x y t) * ENNReal.ofReal (W (θ m) t))
      (a := fun m x => ENNReal.ofReal ‖airyQG (rowSum (J (θ m)) (ω (θ m)) (F (θ m)))
        ((x : ℂ) + (y : ℂ) * I)‖)
      (c := ENNReal.ofReal (1 + ε)) (e := ENNReal.ofReal ε) (M := ENNReal.ofReal B)
      (by
        intro m
        have hWs : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (W (θ m) p.2)) (volume.prod volume) :=
          (ENNReal.measurable_ofReal.comp_aemeasurable (h.W_meas (θ m))).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd
        have hjoint : AEMeasurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal (poissonKernel p.1 y p.2) * ENNReal.ofReal (W (θ m) p.2))
            (volume.prod volume) := by
          refine (Measurable.aemeasurable ?_).mul hWs
          refine ENNReal.measurable_ofReal.comp ?_
          unfold poissonKernel; fun_prop
        exact hjoint.lintegral_prod_right')
      (by
        intro x _
        have hz : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simpa using hy
        have hpsi := psi_tendsto h hθ hlim (neg_sq_mem_slitPlane hz)
        refine ENNReal.tendsto_ofReal ?_
        unfold airyQG
        exact (((tendsto_const_nhds.mul hpsi).mul tendsto_const_nhds).norm))
      (by
        filter_upwards [hθ.tendsto_atTop.eventually (h.hardy y hy X hXpos ε hε0)] with m hm x hx
        exact hm x hx)
      (by
        intro m
        rw [lintegral_poisson_transform_le hy (h.W_meas (θ m))]
        exact (hCW (θ m)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    refine hmain.trans ?_
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hε0.le, ← ENNReal.ofReal_add
      (mul_nonneg (by linarith) hB0) (mul_nonneg hε0.le (by linarith))]
    have h1 : (1 + ε) * B + ε * (X - -X) = B + ε * (B + 2 * X) := by ring
    have h2 : ε * (B + 2 * X) ≤ (ε' : ℝ) := by
      rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : 0 ≤ (ε' : ℝ) := ε'.2
      nlinarith
    calc ENNReal.ofReal ((1 + ε) * B + ε * (X - -X)) ≤ ENNReal.ofReal (B + ε') := by
          apply ENNReal.ofReal_le_ofReal; linarith
      _ = ENNReal.ofReal B + ε' := by
          rw [ENNReal.ofReal_add hB0 (NNReal.coe_nonneg ε'), ENNReal.ofReal_coe_nnreal]
  -- `X → ∞`
  have hpt : ∀ x : ℝ, Tendsto (fun k : ℕ => Set.indicator (Icc (-(k : ℝ)) k) φ x) atTop (𝓝 (φ x)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with k hk
    have : |x| ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    rw [Set.indicator_of_mem (by exact ⟨by linarith [(abs_le.1 this).1], (abs_le.1 this).2⟩)]
  have hfat := lintegral_liminf_le (μ := volume)
    (f := fun (k : ℕ) x => Set.indicator (Icc (-(k : ℝ)) k) φ x) (u := atTop)
    (fun k => hφm.indicator measurableSet_Icc)
  have heq : (fun x => liminf (fun k : ℕ => Set.indicator (Icc (-(k : ℝ)) k) φ x) atTop) = φ :=
    funext fun x => (hpt x).liminf_eq
  rw [heq] at hfat
  have hrhs : liminf (fun k : ℕ => ∫⁻ x, Set.indicator (Icc (-(k : ℝ)) k) φ x) atTop ≤
      ENNReal.ofReal B := by
    refine liminf_le_of_frequently_le' ?_
    refine (Filter.eventually_ge_atTop 1).frequently.mono fun k hk => ?_
    rw [lintegral_indicator measurableSet_Icc]
    exact hX k (by exact_mod_cast hk)
  have hfin : ∫⁻ x, φ x ≤ ENNReal.ofReal B := hfat.trans hrhs
  simpa [hφ, ofReal_norm] using hfin

end limit

end L8RowFacts

namespace L8Limit

variable {J : ℕ → ℕ} {H F : ℕ → ℕ → ℂ → ℂ} {ω : ℕ → ℕ → ℝ} {u₁ : ℝ} {W : ℕ → ℝ → ℝ}

/-- Diagonal Montel for `𝓗 n`. -/
lemma exists_limit (h : L8Limit J H F ω u₁ W) :
    ∃ (θ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono θ ∧ Differentiable ℂ f ∧
      TendstoLocallyUniformlyOn (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ :=
  h.toL8RowFacts.exists_limit

section limit
variable {θ : ℕ → ℕ} {f : ℂ → ℂ}

/-- Uniform convergence of the extracted subsequence on closed discs. -/
lemma unif_closedBall (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ z ∈ closedBall (0 : ℂ) R,
      ‖rowSum (J (θ m)) (ω (θ m)) (H (θ m)) z - f z‖ ≤ ε :=
  L8RowFacts.unif_closedBall hlim R hε

/-- The limit is real-symmetric. -/
lemma limit_conj (h : L8Limit J H F ω u₁ W) (hθ : StrictMono θ)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) (z : ℂ) :
    f (conj z) = conj (f z) :=
  h.toL8RowFacts.limit_conj hθ hlim z

/-- Eventually `𝓗 (θ m)` is continuous on the real segment `[-R, R]`. -/
lemma eventually_continuousOn (h : L8Limit J H F ω u₁ W) (hθ : StrictMono θ) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ m in atTop, ContinuousOn (fun x : ℝ => rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (x : ℂ))
      (Icc (-R) R) :=
  h.toL8RowFacts.eventually_continuousOn hθ R hR

/-- `∫_{-R}^R ‖f‖ ≤ C` for the limit. -/
lemma limit_l1_bound (h : L8Limit J H F ω u₁ W) (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) :
    ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R → ∫ x in (-R)..R, ‖f (x : ℂ)‖ ≤ C :=
  h.toL8RowFacts.limit_l1_bound hθ hf hlim

/-- The limit is integrable on `ℝ`. -/
lemma limit_integrable (h : L8Limit J H F ω u₁ W) (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) :
    Integrable (fun x : ℝ => f (x : ℂ)) :=
  h.toL8RowFacts.limit_integrable hθ hf hlim

/-- Signed mass: `∫_ℝ Re f ≤ 0`. -/
lemma limit_signed (h : L8Limit J H F ω u₁ W) (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) :
    (∫ x : ℝ, (f (x : ℂ)).re) ≤ 0 := by
  obtain ⟨Cs, cs, hcs, hS⟩ := h.signed
  have hfint := limit_integrable h hθ hf hlim
  have hreint : Integrable (fun x : ℝ => (f (x : ℂ)).re) := hfint.re
  have hbound : ∀ R : ℝ, 1 ≤ R →
      ∫ x in (-R)..R, (f (x : ℂ)).re ≤ Cs * Real.exp (-cs * R ^ (3 / 2 : ℝ)) := by
    intro R hR1
    have hR : 0 ≤ R := by linarith
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε' : 0 < ε / (2 * (2 * R + 1)) := by positivity
    obtain ⟨m, hm1, hm2, hm3⟩ := ((hθ.tendsto_atTop.eventually (hS R hR1 (ε / 2) (by positivity))).and
      ((eventually_continuousOn h hθ R hR).and (unif_closedBall hlim R hε'))).exists
    have hfc : Continuous fun x : ℝ => (f (x : ℂ)).re :=
      Complex.continuous_re.comp (hf.continuous.comp Complex.continuous_ofReal)
    have hint1 : IntervalIntegrable (fun x : ℝ => (f (x : ℂ)).re) volume (-R) R :=
      hfc.intervalIntegrable _ _
    have hm2' : ContinuousOn (fun x : ℝ =>
        (rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (x : ℂ)).re) (Icc (-R) R) :=
      Complex.continuous_re.comp_continuousOn hm2
    have hint2 : IntervalIntegrable (fun x : ℝ =>
        (rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (x : ℂ)).re + ε / (2 * (2 * R + 1))) volume (-R) R :=
      (hm2'.intervalIntegrable_of_Icc (by linarith)).add intervalIntegrable_const
    calc ∫ x in (-R)..R, (f (x : ℂ)).re
        ≤ ∫ x in (-R)..R, ((rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (x : ℂ)).re + ε / (2 * (2 * R + 1))) := by
          refine intervalIntegral.integral_mono_on (by linarith) hint1 hint2 fun x hx => ?_
          have := hm3 (x : ℂ) (by
            rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
            exact abs_le.2 ⟨hx.1, hx.2⟩)
          have h4 := Complex.abs_re_le_norm (rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (x : ℂ) - f (x : ℂ))
          rw [Complex.sub_re] at h4
          have h5 := (abs_le.1 (h4.trans this)).1
          linarith
      _ = (∫ x in (-R)..R, (rowSum (J (θ m)) (ω (θ m)) (H (θ m)) (x : ℂ)).re) +
            (R - -R) * (ε / (2 * (2 * R + 1))) := by
          rw [intervalIntegral.integral_add (hm2'.intervalIntegrable_of_Icc (by linarith))
            intervalIntegrable_const]
          simp only [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (Cs * Real.exp (-cs * R ^ (3 / 2 : ℝ)) + ε / 2) + ε / 2 := by
          refine add_le_add hm1 ?_
          rw [show R - -R = 2 * R by ring, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
      _ = Cs * Real.exp (-cs * R ^ (3 / 2 : ℝ)) + ε := by ring
  -- pass `R → ∞`
  have hlimit : Tendsto (fun R : ℝ => ∫ x in (-R)..R, (f (x : ℂ)).re) atTop
      (𝓝 (∫ x : ℝ, (f (x : ℂ)).re)) :=
    intervalIntegral_tendsto_integral hreint tendsto_neg_atTop_atBot tendsto_id
  have hdecay : Tendsto (fun R : ℝ => Cs * Real.exp (-cs * R ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => cs * R ^ (3 / 2 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hcs (tendsto_rpow_atTop (by norm_num))
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have h3 := h2.const_mul Cs
    simpa [Function.comp_def, neg_mul] using h3
  exact le_of_tendsto_of_tendsto hlimit hdecay
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR using hbound R hR)

/-- Nonnegativity of the limit on `(-∞, u₁]`. -/
lemma limit_nonneg (h : L8Limit J H F ω u₁ W) (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) (x : ℝ) (hx : x ≤ u₁) :
    0 ≤ (f (x : ℂ)).re := by
  set R : ℝ := |u₁| + |x| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hcd : -R < u₁ := by
    have := neg_abs_le u₁; have := abs_nonneg x; linarith
  have hmem : ∀ y ∈ Icc (-R) u₁, (y : ℂ) ∈ ball (0 : ℂ) (R + 1) := by
    intro y hy
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have h1 : y ≤ R := by have := le_abs_self u₁; have := abs_nonneg x; linarith [hy.2]
    have h2 : -R ≤ y := hy.1
    have : |y| ≤ R := abs_le.2 ⟨h2, h1⟩
    linarith
  have hcont : ∀ᶠ n in atTop, ∀ j < J n, ContinuousOn (H n j ∘ ((↑) : ℝ → ℂ)) (Icc (-R) u₁) := by
    filter_upwards [h.hol (R + 1) (by linarith)] with n hn j hj
    exact (hn j hj).continuousOn.comp Complex.continuous_ofReal.continuousOn (fun y hy => hmem y hy)
  have hfc : ContinuousOn (f ∘ ((↑) : ℝ → ℂ)) (Icc (-R) u₁) :=
    hf.continuous.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun y _ => mem_univ _)
  have hI := neg_mass_limit (J := J) (H := H) (v := ω) (w := ω) (θ := θ) (c := -R) (d := u₁)
    hθ.tendsto_atTop h.ω_nonneg (fun n j => le_rfl) hcont hcd (h.neg R hcd) hfc (by
      intro ε hε
      filter_upwards [unif_closedBall hlim (R + 1) hε] with m hm y hy
      exact hm (y : ℂ) (mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 (hmem y hy)).le))
  have hz := eq_zero_of_integral_nonpos hcd
    (by
      have h1 : ContinuousOn (fun y : ℝ => (f (y : ℂ)).re) (Icc (-R) u₁) :=
        Complex.continuous_re.comp_continuousOn hfc
      fun_prop)
    (fun y _ => le_max_right _ _) hI
  have hxm : x ∈ Ioc (-R) u₁ := by
    refine ⟨?_, hx⟩
    have := neg_abs_le x; have := abs_nonneg u₁; linarith
  have h0 := hz x hxm
  have := le_max_left (-(f (x : ℂ)).re) 0
  rw [h0] at this
  linarith

/-- Nontriviality of the limit. -/
lemma limit_ne_zero (h : L8Limit J H F ω u₁ W) (hθ : StrictMono θ)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) :
    ∃ z : ℂ, f z ≠ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨R₁, hR₁⟩ := h.nontriv
  set R : ℝ := max R₁ 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  set R' : ℝ := |u₁| + 1 with hR'
  have hcd : -R' < u₁ := by have := neg_abs_le u₁; linarith
  have hθt := hθ.tendsto_atTop
  have hNC := noCancel_integral (J := fun m => J (θ m)) (H := fun m => H (θ m))
    (v := fun m => ω (θ m)) (fun m j => h.ω_nonneg _ _) (fun m j => h.ω_le_one _ _)
    (fun R hR => hθt.eventually (h.hol R hR)) (fun R hR => hθt.eventually (h.conj_symm R hR))
    (by
      intro R hR
      obtain ⟨C, hC⟩ := h.bdd R hR
      exact ⟨C, hθt.eventually hC⟩)
    (by
      intro R hR ε hε
      filter_upwards [unif_closedBall hlim R hε] with m hm z hz
      have := hm z (mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz).le)
      rwa [hne z, sub_zero] at this)
    hcd ((h.neg R' hcd).comp hθt) hR0
  have h1 := (tendsto_order.1 hNC).2 (1 / 32) (by norm_num)
  have h2 := hθt.eventually (hR₁ R (le_max_left _ _))
  obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
  linarith

/-- The raw average `Ψ n → f` pointwise on the slit plane. -/
lemma psi_tendsto (h : L8Limit J H F ω u₁ W) (hθ : StrictMono θ)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ)
    {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    Tendsto (fun m => rowSum (J (θ m)) (ω (θ m)) (F (θ m)) w) atTop (𝓝 (f w)) :=
  h.toL8RowFacts.psi_tendsto hθ hlim hw

/-- `-z²` lies in the slit plane for `Im z > 0`. -/
lemma neg_sq_mem_slitPlane {z : ℂ} (hz : 0 < z.im) : -(z ^ 2) ∈ Complex.slitPlane :=
  L8RowFacts.neg_sq_mem_slitPlane hz

/-- **Hardy control of the limit** (the `∫|z f(-z²) E₁|` bound of the paper). -/
lemma limit_hardy (h : L8Limit J H F ω u₁ W) (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 0 < y →
      ∫⁻ x : ℝ, ‖airyQG f ((x : ℂ) + (y : ℂ) * I)‖ₑ ≤ ENNReal.ofReal B :=
  h.toL8RowFacts.limit_hardy hθ hf hlim

end limit

/-- **The limit argument of Theorem L.8.** From `L8Limit` data, `u₁ ≤ a₁` (`a₁` the largest zero of
`Ai`): the diagonal Montel limit `f` is a real entire function in `L¹(ℝ)` with the Hardy bound, hence
(`airy_lemHp_class`) in the Airy class, nonnegative on `(-∞, u₁]`, of non-positive mass and nonzero
(`limit_ne_zero`), and `airy_sign_uncertainty` gives `u₁ ≤ a₁`. -/
theorem le_airyZero (h : L8Limit J H F ω u₁ W) : u₁ ≤ airyZero 1 := by
  obtain ⟨θ, f, hθ, hf, hlim⟩ := exists_limit h
  obtain ⟨B, hB0, hB⟩ := limit_hardy h hθ hf hlim
  obtain ⟨C, ν, hC, hbound, hreal⟩ :=
    airy_lemHp_class hf (limit_conj h hθ hlim) hB0 hB
  exact airy_sign_uncertainty hf (limit_integrable h hθ hf hlim) hC hbound hreal
    (fun x hx => limit_nonneg h hθ hf hlim x hx) (limit_signed h hθ hf hlim)
    (limit_ne_zero h hθ hlim)

end L8Limit

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.L8Limit.le_airyZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms L8Limit.le_airyZero

end FormalResearch.ModularBootstrap.Spin.SpinZ
