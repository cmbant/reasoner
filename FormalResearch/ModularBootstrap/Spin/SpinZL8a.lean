module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL8Final
public import FormalResearch.Special.AiryCftSignEqualityMain

/-!
# SPIN-Z Part L (F2, first step): equality case of the Theorem L.8 limit (`spinnotes:L8a`)

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Corollary L.8a
(`spinnotes:L8a`), first paragraph of the proof.

With moving cutoffs `u₁ n → a₁` (`airyZero 1`), every locally uniform entire limit `f` of the
tapered original sums `𝓗 n = ∑_{j < J n} ω n j H n j` is nonzero, belongs to the Airy class,
is nonnegative on `(-∞, a₁]`, and satisfies `∫ f ≤ 0`; hence, by Theorem B at equality
(`airy_sign_equality_iff`, `FormalResearch/Special/AiryCftSignEqualityMain.lean`),
`f = c • airyExtremal` (`u ↦ c · (-Ai(u)²/(u - a₁))`) for some `c > 0`, and `∫ Re f = 0`.

## Contents

1. **Abstract moving-cutoff limit (`L8aLimit`):** extends `L8RowFacts` with `u₁ n → airyZero 1`,
   moving-cutoff negative mass `neg` on `[-R, u₁ n]`, exponential-tail `signed` mass, and
   `nontriv`. For every fixed `u < airyZero 1`, `L8aLimit.toL8Limit` produces `L8Limit` at `u`,
   reusing all lemmas of `SpinZL8Limit` (`exists_limit`, `limit_conj`, `limit_integrable`,
   `limit_signed`, `limit_ne_zero`, `limit_hardy`, and `limit_nonneg` on `(-∞, a₁)`). Passing to
   `a₁` by continuity gives `L8aLimit.limit_nonneg` on `(-∞, a₁]`, and `airy_sign_equality_iff`
   gives `L8aLimit.limit_eq_smul_airyExtremal` and `L8aLimit.limit_integral_eq_zero`.
2. **Concrete instance from enclosures (`SpinZAuxEnclosure`, `SpinZEnclosures`):**
   - `l8aSignFacts_of_localisation`: discharges `L8aSignRows` from `SpinZL6Localisation` using
     the moving-cutoff sign lemmas `l8_sign_{neg,nontriv,signed}_moving` (`SpinZL8Sign`);
   - `l8aLimit_of_enclosures`: combines `L8Seq.rowFacts` (`SpinZL8Hardy`),
     `spinZL6Localisation_holds` (`SpinZL8Final`), and `l8aSignFacts_of_localisation` to obtain
     `L8aLimit` for every moving-cutoff feasible sequence `L8MovingFeasible u₁ s` with
     `u₁ n → airyZero 1` and `C₁ ≤ s.C1`;
   - `spinZ_L8a_subseq_eq_smul_airyExtremal`: headline theorem combining existence of a locally
     uniformly convergent subsequence with the equality classification `f = c • airyExtremal`
     (`c > 0`) and `∫ Re f = 0` for every convergent subsequence.
-/

@[expose] public section

open Real Complex Filter Topology Metric Set MeasureTheory Finset
open scoped Real ComplexConjugate ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.Special

/-! ### Section 1: Abstract moving-cutoff limit structure (`L8aLimit`) -/

/-- **The moving-cutoff analytic input of Corollary L.8a (`spinnotes:L8a`):**
the row facts `L8RowFacts` together with a cutoff sequence `u₁ n → a₁` (`airyZero 1`),
vanishing negative mass on `[-R, u₁ n]`, exponential-tail signed mass, and nontriviality. -/
structure L8aLimit (J : ℕ → ℕ) (H F : ℕ → ℕ → ℂ → ℂ) (ω : ℕ → ℕ → ℝ) (u₁ : ℕ → ℝ)
    (W : ℕ → ℝ → ℝ) : Prop extends L8RowFacts J H F ω W where
  /-- the moving cutoffs converge to the largest Airy zero `a₁` -/
  tendsto_u₁ : Tendsto u₁ atTop (𝓝 (airyZero 1))
  /-- the negative mass on the feasible band vanishes: `∑_j ω ∫_{-R}^{u₁ n} (Re H_j)_- → 0` -/
  neg : ∀ R : ℝ, -R < airyZero 1 → Tendsto (fun n => ∑ j ∈ Finset.range (J n),
    ω n j * ∫ x in (-R)..(u₁ n), max (-(H n j (x : ℂ)).re) 0) atTop (𝓝 0)
  /-- the signed mass `∫_{-R}^R 𝓗 n ≤ C e^{-c R^{3/2}} + o(1)` -/
  signed : ∃ C c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R → ∀ ε > 0, ∀ᶠ n in atTop,
    ∫ x in (-R)..R, (rowSum (J n) (ω n) (H n) (x : ℂ)).re ≤ C * Real.exp (-c * R ^ (3 / 2 : ℝ)) + ε
  /-- nontriviality: the weighted absolute mass on `[-R, R]` stays `≥ 1/16` -/
  nontriv : ∃ R₁ : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ᶠ n in atTop,
    1 / 16 ≤ ∑ j ∈ Finset.range (J n), ω n j * ∫ x in (-R)..R, ‖H n j (x : ℂ)‖

namespace L8aLimit

variable {J : ℕ → ℕ} {H F : ℕ → ℕ → ℂ → ℂ} {ω : ℕ → ℕ → ℝ} {u₁ : ℕ → ℝ} {W : ℕ → ℝ → ℝ}

/-- **Reduction to fixed cutoff (`spinnotes:L8a`):** for every fixed `u < a₁`, moving-cutoff
data `L8aLimit` with `u₁ n → a₁` yields fixed-cutoff data `L8Limit` at `u`, because `u < u₁ n`
eventually and the nonnegative integrand `max (-(H n j x).re) 0` has smaller integral on
`[-R, u]` than on `[-R, u₁ n]`. -/
theorem toL8Limit (h : L8aLimit J H F ω u₁ W) {u : ℝ} (hu : u < airyZero 1) :
    L8Limit J H F ω u W := by
  refine L8Limit.ofRows h.toL8RowFacts ?_ h.signed h.nontriv
  intro R hRu
  have hRa : -R < airyZero 1 := hRu.trans hu
  have hneg := h.neg R hRa
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hneg ?_ ?_
  · exact Eventually.of_forall fun n => Finset.sum_nonneg fun j _ =>
      mul_nonneg (h.ω_nonneg n j)
        (intervalIntegral.integral_nonneg hRu.le fun _ _ => le_max_right _ _)
  · set R₀ : ℝ := max |R| (|airyZero 1| + 1) + 1 with hR₀_def
    have hR₀0 : 0 ≤ R₀ := by positivity
    filter_upwards [h.tendsto_u₁.eventually (Ioi_mem_nhds hu),
      h.tendsto_u₁.eventually (Iio_mem_nhds (lt_add_one (airyZero 1))),
      h.hol R₀ hR₀0] with n hgt hlt hhol
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (h.ω_nonneg n j)
    have hmem : ∀ y ∈ Icc (-R) (u₁ n), (y : ℂ) ∈ ball (0 : ℂ) R₀ := by
      intro y hy
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have hy_lo : -R₀ < y := by
        have h1 : -R ≤ y := hy.1
        have h2 : -|R| ≤ -R := neg_le_neg (le_abs_self R)
        have h3 : |R| ≤ max |R| (|airyZero 1| + 1) := le_max_left _ _
        linarith
      have hy_hi : y < R₀ := by
        have h1 : y ≤ u₁ n := hy.2
        have h2 : airyZero 1 ≤ |airyZero 1| := le_abs_self _
        have h3 : |airyZero 1| + 1 ≤ max |R| (|airyZero 1| + 1) := le_max_right _ _
        linarith
      exact abs_lt.2 ⟨hy_lo, hy_hi⟩
    have hcontH : ContinuousOn (fun y : ℝ => H n j (y : ℂ)) (Icc (-R) (u₁ n)) :=
      (hhol j (Finset.mem_range.1 hj)).continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun y hy => hmem y hy)
    have hcontM : ContinuousOn (fun y : ℝ => max (-(H n j (y : ℂ)).re) 0) (Icc (-R) (u₁ n)) :=
      (continuous_id.max continuous_const).comp_continuousOn
        (Complex.continuous_re.comp_continuousOn hcontH).neg
    have hint : IntervalIntegrable (fun y : ℝ => max (-(H n j (y : ℂ)).re) 0) volume (-R) (u₁ n) :=
      hcontM.intervalIntegrable_of_Icc (hRu.trans hgt).le
    exact intervalIntegral.integral_mono_interval le_rfl hRu.le hgt.le
      (Eventually.of_forall fun _ => le_max_right _ _) hint

/-- Diagonal Montel for `𝓗 n` (forwarded to `L8Limit.exists_limit`). -/
lemma exists_limit (h : L8aLimit J H F ω u₁ W) :
    ∃ (θ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono θ ∧ Differentiable ℂ f ∧
      TendstoLocallyUniformlyOn (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ :=
  (h.toL8Limit (sub_one_lt _)).exists_limit

section limit
variable {θ : ℕ → ℕ} {f : ℂ → ℂ}

/-- The limit is real-symmetric (forwarded to `L8Limit.limit_conj`). -/
lemma limit_conj (h : L8aLimit J H F ω u₁ W) (hθ : StrictMono θ)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) (z : ℂ) :
    f (conj z) = conj (f z) :=
  (h.toL8Limit (sub_one_lt _)).limit_conj hθ hlim z

/-- The limit is integrable on `ℝ` (forwarded to `L8Limit.limit_integrable`). -/
lemma limit_integrable (h : L8aLimit J H F ω u₁ W) (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) :
    Integrable (fun x : ℝ => f (x : ℂ)) :=
  (h.toL8Limit (sub_one_lt _)).limit_integrable hθ hf hlim

/-- Signed mass: `∫_ℝ Re f ≤ 0` (forwarded to `L8Limit.limit_signed`). -/
lemma limit_signed (h : L8aLimit J H F ω u₁ W) (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) :
    (∫ x : ℝ, (f (x : ℂ)).re) ≤ 0 :=
  (h.toL8Limit (sub_one_lt _)).limit_signed hθ hf hlim

/-- Nontriviality of the limit (forwarded to `L8Limit.limit_ne_zero`). -/
lemma limit_ne_zero (h : L8aLimit J H F ω u₁ W) (hθ : StrictMono θ)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) :
    ∃ z : ℂ, f z ≠ 0 :=
  (h.toL8Limit (sub_one_lt _)).limit_ne_zero hθ hlim

/-- Hardy control of the limit (forwarded to `L8Limit.limit_hardy`). -/
lemma limit_hardy (h : L8aLimit J H F ω u₁ W) (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 0 < y →
      ∫⁻ x : ℝ, ‖airyQG f ((x : ℂ) + (y : ℂ) * I)‖ₑ ≤ ENNReal.ofReal B :=
  (h.toL8Limit (sub_one_lt _)).limit_hardy hθ hf hlim

/-- **Nonnegativity of the limit on `(-∞, a₁]` (`spinnotes:L8a`):** obtained on `(-∞, a₁)` via
`toL8Limit` and `L8Limit.limit_nonneg`, then extended to `a₁` by continuity. -/
lemma limit_nonneg (h : L8aLimit J H F ω u₁ W) (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ)
    (x : ℝ) (hx : x ≤ airyZero 1) :
    0 ≤ (f (x : ℂ)).re := by
  have hcont : Continuous fun y : ℝ => (f (y : ℂ)).re :=
    Complex.continuous_re.comp (hf.continuous.comp Complex.continuous_ofReal)
  have hseq : Tendsto (fun k : ℕ => x - 1 / ((k : ℝ) + 1)) atTop (𝓝 x) := by
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h0
  refine ge_of_tendsto (hcont.continuousAt.tendsto.comp hseq) (Eventually.of_forall fun k => ?_)
  have hlt : x - 1 / ((k : ℝ) + 1) < airyZero 1 := by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  exact (h.toL8Limit hlt).limit_nonneg hθ hf hlim _ le_rfl

/-- **First step of Corollary L.8a (`spinnotes:L8a`, abstract form):** for moving cutoffs
`u₁ n → a₁` satisfying `L8aLimit`, every locally uniform entire limit `f` of a subsequence
`𝓗 (θ m)` is a positive real multiple of `airyExtremal` (`u ↦ -Ai(u)²/(u - a₁)`). -/
theorem limit_eq_smul_airyExtremal (h : L8aLimit J H F ω u₁ W) (hθ : StrictMono θ)
    (hf : Differentiable ℂ f)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) :
    ∃ c : ℝ, 0 < c ∧ f = c • airyExtremal := by
  obtain ⟨B, hB0, hB⟩ := h.limit_hardy hθ hf hlim
  obtain ⟨C, ν, hC, hbound, hreal⟩ := airy_lemHp_class hf (h.limit_conj hθ hlim) hB0 hB
  obtain ⟨c, hc, hfe⟩ := (airy_sign_equality_iff (f := f)).1
    ⟨hf, h.limit_integrable hθ hf hlim, ⟨C, ν, hC, hbound⟩, hreal,
      fun x hx => h.limit_nonneg hθ hf hlim x hx,
      h.limit_signed hθ hf hlim, h.limit_ne_zero hθ hlim⟩
  refine ⟨-c, by linarith, funext fun u => ?_⟩
  simpa [Pi.smul_apply, Complex.real_smul] using hfe u

/-- **Vanishing integral of every limit (`spinnotes:L8a`, first paragraph):** `∫_ℝ Re f = 0`. -/
theorem limit_integral_eq_zero (h : L8aLimit J H F ω u₁ W) (hθ : StrictMono θ)
    (hf : Differentiable ℂ f)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (J (θ m)) (ω (θ m)) (H (θ m))) f atTop univ) :
    (∫ x : ℝ, (f (x : ℂ)).re) = 0 := by
  obtain ⟨c, hc, rfl⟩ := h.limit_eq_smul_airyExtremal hθ hf hlim
  have hconv := (airy_sign_equality_converse (c := -c) (by linarith)).2.2.2.2.2.1
  simpa [Pi.smul_apply, Complex.real_smul, neg_neg] using hconv

end limit

end L8aLimit

/-! ### Section 2: Concrete SPIN-Z instance from the enclosures (`spinnotes:L8a`) -/

/-- The moving-cutoff sign facts for Corollary L.8a (`spinnotes:L8a`): the fields of `L8aLimit`
beyond `L8RowFacts` and `Tendsto u₁ atTop (𝓝 (airyZero 1))`. -/
structure L8aSignRows (J : ℕ → ℕ) (H : ℕ → ℕ → ℂ → ℂ) (ω : ℕ → ℕ → ℝ) (u₁ : ℕ → ℝ) : Prop where
  neg : ∀ R : ℝ, -R < airyZero 1 → Tendsto (fun n => ∑ j ∈ Finset.range (J n),
    ω n j * ∫ x in (-R)..(u₁ n), max (-(H n j (x : ℂ)).re) 0) atTop (𝓝 0)
  signed : ∃ C c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R → ∀ ε > 0, ∀ᶠ n in atTop,
    ∫ x in (-R)..R, (rowSum (J n) (ω n) (H n) (x : ℂ)).re ≤ C * Real.exp (-c * R ^ (3 / 2 : ℝ)) + ε
  nontriv : ∃ R₁ : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ᶠ n in atTop,
    1 / 16 ≤ ∑ j ∈ Finset.range (J n), ω n j * ∫ x in (-R)..R, ‖H n j (x : ℂ)‖

/-- Assembling `L8aLimit` from `L8RowFacts`, `u₁ n → a₁`, and `L8aSignRows`. -/
theorem L8aLimit.ofRowsSign {J : ℕ → ℕ} {H F : ℕ → ℕ → ℂ → ℂ} {ω : ℕ → ℕ → ℝ} {u₁ : ℕ → ℝ}
    {W : ℕ → ℝ → ℝ} (h : L8RowFacts J H F ω W) (hu₁ : Tendsto u₁ atTop (𝓝 (airyZero 1)))
    (hs : L8aSignRows J H ω u₁) :
    L8aLimit J H F ω u₁ W :=
  { h with tendsto_u₁ := hu₁, neg := hs.neg, signed := hs.signed, nontriv := hs.nontriv }

private lemma airyJMax_mono {C1 C1' a : ℝ} (hC : C1 ≤ C1') (ha : 1 ≤ a) :
    airyJMax C1 a ≤ airyJMax C1' a := by
  unfold airyJMax
  refine Nat.ceil_mono ?_
  have h1 : 0 ≤ a ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h2 : 0 ≤ (Real.log a) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Real.log_nonneg ha) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC h1) h2

/-- **Moving-cutoff sign facts from `SpinZL6Localisation` (`spinnotes:L8a`):** there is a spin
cutoff constant `C₁ > 0` (independent of `u₁` and `s`) such that for every `u₁ n → a₁` and every
moving feasible sequence `L8MovingFeasible u₁ s` with `C₁ ≤ s.C1`, all three fields of
`L8aSignRows` hold. -/
theorem l8aSignFacts_of_localisation (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    (hL6 : SpinZL6Localisation) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (u₁ : ℕ → ℝ) (s : L8Seq), C₁ ≤ s.C1 →
      Tendsto u₁ atTop (𝓝 (airyZero 1)) → L8MovingFeasible u₁ s →
      L8aSignRows s.J s.H s.ω u₁ := by
  set M : ℝ := |airyZero 1| + 1 with hM_def
  have hsf : 0 < airyScaleFactor := by
    unfold airyScaleFactor
    exact mul_pos cStar_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hU₀ : 0 < airyScaleFactor * M := mul_pos hsf (by positivity)
  obtain ⟨K₁, C₁, C_L6, a_L6, hK₁, hC₁, hC_L6, ha_L6, hloc⟩ := hL6 hU₀
  refine ⟨C₁, hC₁, fun u₁ s hC1le hu₁ hfs => ?_⟩
  have hsC1_pos : 0 < s.C1 := lt_of_lt_of_le hC₁ hC1le
  have habs_tendsto : Tendsto (fun n => |u₁ n|) atTop (𝓝 |airyZero 1|) :=
    continuous_abs.continuousAt.tendsto.comp hu₁
  have hu₁_M : ∀ᶠ n in atTop, |u₁ n| ≤ M :=
    (habs_tendsto.eventually (Iio_mem_nhds (lt_add_one |airyZero 1|))).mono fun _ h => h.le
  have hloc' : ∀ {a : ℝ}, a_L6 ≤ a →
      ∀ {T : ℝ}, |T - kappaStar * a| ≤ (airyScaleFactor * M) * a ^ (1 / 3 : ℝ) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      (∀ p : ℝ × ℝ, p ∈ narOmega → T ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) →
      -(a ^ 42)⁻¹ ≤ spinPhiVac a Φ →
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) = 1 →
        ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T ∧
            ¬ (|p.1 - p.2| ≤ (airyJMax s.C1 a : ℝ) ∧
                kappaStar * a - K₁ * a ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) ≤ p.1 + p.2)},
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a) ≤ ENNReal.ofReal (C_L6 * (a ^ 20)⁻¹) := by
    intro a ha T hT Φ hΦ hfeas hvac hmass
    refine (lintegral_mono_set ?_).trans (hloc ha hT hΦ hfeas hvac hmass)
    intro p hp
    refine ⟨hp.1, fun hbox => hp.2 ⟨?_, hbox.2⟩⟩
    have hJmono : (airyJMax C₁ a : ℝ) ≤ (airyJMax s.C1 a : ℝ) := by
      exact_mod_cast airyJMax_mono hC1le (by linarith : 1 ≤ a)
    exact hbox.1.trans hJmono
  refine ⟨?_, l8_sign_signed_moving E E' hu₁_M hK₁ hsC1_pos hC_L6 hloc' rfl hfs,
    l8_sign_nontriv_moving E E' hu₁_M hK₁ hsC1_pos hC_L6 hloc' rfl hfs⟩
  intro R hRa
  have habs_lt : |airyZero 1| < R := by
    rw [abs_of_neg (airyZero_neg 1)]; linarith
  have hu₁_R : ∀ᶠ n in atTop, |u₁ n| ≤ R :=
    (habs_tendsto.eventually (Iio_mem_nhds habs_lt)).mono fun _ h => h.le
  exact l8_sign_neg_moving E hsC1_pos hfs R hu₁_R

/-- **Concrete `L8aLimit` instance from the enclosures (`spinnotes:L8a`):** from
`SpinZAuxEnclosure` and `SpinZEnclosures`, there is `C₁ > 0` such that every moving-cutoff
feasible sequence `L8MovingFeasible u₁ s` with `u₁ n → a₁` and `C₁ ≤ s.C1` satisfies
`L8aLimit s.J s.H s.F s.ω u₁ W` for some near-slit density family `W`. -/
theorem l8aLimit_of_enclosures (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (u₁ : ℕ → ℝ) (s : L8Seq), C₁ ≤ s.C1 →
      Tendsto u₁ atTop (𝓝 (airyZero 1)) → L8MovingFeasible u₁ s →
      ∃ W : ℕ → ℝ → ℝ, L8aLimit s.J s.H s.F s.ω u₁ W := by
  obtain ⟨C₁, hC₁, hsign⟩ := l8aSignFacts_of_localisation E E' (spinZL6Localisation_holds E')
  refine ⟨C₁, hC₁, fun u₁ s hC1le hu₁ hfs => ?_⟩
  have hadm : s.Admissible 1 := by
    refine ⟨lt_of_lt_of_le hC₁ hC1le, hfs.tendsto_a, Eventually.of_forall hfs.test, ?_,
      Eventually.of_forall fun n => (hfs.mass_eq n).le⟩
    filter_upwards [hfs.tendsto_a.eventually eventually_nuTilde_shifts] with n hn
    rw [hfs.N_eq n, hfs.μ_eq n]
    exact ⟨dvd_mul_right _ _, hn.1, hn.2.1, hn.2.2⟩
  obtain ⟨W, -, hrows⟩ := L8Seq.rowFacts E' hadm
  exact ⟨W, L8aLimit.ofRowsSign hrows hu₁ (hsign u₁ s hC1le hu₁ hfs)⟩

/-- **First step of Corollary L.8a (`spinnotes:L8a`, concrete SPIN-Z headline from the
enclosures):** from `SpinZAuxEnclosure` and `SpinZEnclosures`, there is `C₁ > 0` such that for
every moving-cutoff feasible sequence `L8MovingFeasible u₁ s` with `u₁ n → a₁` and `C₁ ≤ s.C1`,
the tapered original sums `𝓗 n = ∑_{j < J n} ω n j H̃_j` have a locally uniformly convergent
subsequence, and every locally uniform entire limit `f` of a subsequence satisfies
`f = c • airyExtremal` for some `c > 0` and `∫_ℝ Re f = 0`. -/
theorem spinZ_L8a_subseq_eq_smul_airyExtremal (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (u₁ : ℕ → ℝ) (s : L8Seq), C₁ ≤ s.C1 →
      Tendsto u₁ atTop (𝓝 (airyZero 1)) → L8MovingFeasible u₁ s →
      (∃ (θ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono θ ∧ Differentiable ℂ f ∧
        TendstoLocallyUniformlyOn (fun m => rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m))) f atTop univ) ∧
      (∀ (θ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono θ → Differentiable ℂ f →
        TendstoLocallyUniformlyOn (fun m => rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m))) f atTop univ →
        (∃ c : ℝ, 0 < c ∧ f = c • airyExtremal) ∧ (∫ x : ℝ, (f (x : ℂ)).re) = 0) := by
  obtain ⟨C₁, hC₁, hlim⟩ := l8aLimit_of_enclosures E E'
  refine ⟨C₁, hC₁, fun u₁ s hC1le hu₁ hfs => ?_⟩
  obtain ⟨W, hL⟩ := hlim u₁ s hC1le hu₁ hfs
  exact ⟨hL.exists_limit, fun θ f hθ hf hconv =>
    ⟨hL.limit_eq_smul_airyExtremal hθ hf hconv, hL.limit_integral_eq_zero hθ hf hconv⟩⟩

/-! ### Dependency checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.L8aLimit.toL8Limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms L8aLimit.toL8Limit

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.L8aLimit.limit_eq_smul_airyExtremal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms L8aLimit.limit_eq_smul_airyExtremal

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.L8aLimit.limit_integral_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms L8aLimit.limit_integral_eq_zero

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l8aSignFacts_of_localisation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l8aSignFacts_of_localisation

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l8aLimit_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l8aLimit_of_enclosures

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L8a_subseq_eq_smul_airyExtremal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L8a_subseq_eq_smul_airyExtremal

end FormalResearch.ModularBootstrap.Spin.SpinZ
