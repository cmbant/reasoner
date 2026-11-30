module

public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassShrink
public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassConvex

/-!
# Near-raw masses on the fixed Airy window (`dsl:hb-near-raw`, fixed weight)

Terminal case of `Proposition E'-HB-M`, the clause `dsl:hb-near-raw` for `k = m_0`: on the fixed window
`W_{k,n} = {t > 0 : |u_n(t) - z_k| < r}`, with `D_{k,n} = sup_W |t - t*|` and `q_{k,n} = sup_W π/√(3t/n)`
(both suprema are over the window and are shown to be finite), the raw mass satisfies
`ν_n(W_{k,n}) / (2π V J(t*)) → ω_k` under `η_n e^{q D}/D → 0`.
The proof compares the spectral weights at `t*` and `t` through the exponential factor of the Cardy-Jacobian
ratio, bounded by convexity on `[0, D]`, and uses the first moment bound of `dsl:hb-mass`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ArgPrinciple

/-- The supremum of `|t - T|` over the fixed window: `D_{k,n}` of `dsl:hb-near-raw`. -/
noncomputable def nearD (c z r T : ℝ) : ℝ := sSup ((fun t => |t - T|) '' shrinkW c z r)

/-- The supremum of `π/√(3t/c)` over the fixed window: `q_{k,n}` of `dsl:hb-near-raw`. -/
noncomputable def nearQ (c z r : ℝ) : ℝ :=
  sSup ((fun t => Real.pi / Real.sqrt (3 * t / c)) '' shrinkW c z r)

/-- **Real limit lemma.** If `e_n → 0`, `e_n ≥ 0`, `A_n → ω`, and the ratio estimate
`|B_n - A_n| ≤ ε A_n + (ε + 1)(C e_n + e_n A_n)` holds for every `ε > 0` eventually, then `B_n → ω`. -/
lemma tendsto_of_ratio_bound {A B e : ℕ → ℝ} {ω C : ℝ} (hA : Tendsto A atTop (𝓝 ω))
    (he : Tendsto e atTop (𝓝 0)) (he_nn : ∀ᶠ n in atTop, 0 ≤ e n) (hC : 0 ≤ C)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |B n - A n| ≤ ε * A n + (ε + 1) * (C * e n + e n * A n)) :
    Tendsto B atTop (𝓝 ω) := by
  refine Metric.tendsto_nhds.2 fun η' hη' => ?_
  have hK : 0 < |ω| + 2 := by positivity
  set ε : ℝ := η' / (3 * (|ω| + 2)) with hε_def
  have hε : 0 < ε := by positivity
  have hA1 := Metric.tendsto_nhds.1 hA (η' / 3) (by positivity)
  have hA2 := Metric.tendsto_nhds.1 hA 1 one_pos
  have hsmall : ∀ᶠ n in atTop, (ε + 1) * (C + |ω| + 1) * e n < η' / 3 := by
    have h0 : Tendsto (fun n => (ε + 1) * (C + |ω| + 1) * e n) atTop (𝓝 0) := by
      simpa using he.const_mul ((ε + 1) * (C + |ω| + 1))
    exact h0.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hA1, hA2, hsmall, he_nn, hbound ε hε] with n h1 h2 h3 h4 h5
  rw [Real.dist_eq] at h1 h2 ⊢
  have hAle : A n ≤ |ω| + 1 := by
    have := (abs_sub_lt_iff.mp h2).1
    linarith [le_abs_self ω]
  have hterm : (ε + 1) * (C * e n + e n * A n) ≤ (ε + 1) * (C + |ω| + 1) * e n := by
    have : e n * A n ≤ e n * (|ω| + 1) := mul_le_mul_of_nonneg_left hAle h4
    have hε1 : 0 ≤ ε + 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hε1]
  have hεω : ε * A n ≤ ε * (|ω| + 1) := mul_le_mul_of_nonneg_left hAle hε.le
  have hεval : ε * (|ω| + 1) ≤ η' / 3 := by
    have : ε * (|ω| + 1) ≤ ε * (|ω| + 2) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    have hεK : ε * (|ω| + 2) = η' / 3 := by
      rw [hε_def]; field_simp
    linarith
  have htri : |B n - ω| ≤ |B n - A n| + |A n - ω| := abs_sub_le _ _ _
  linarith [abs_sub_comm (A n) ω]

/-- **Window spectral-weight comparison.** On a bounded Airy window containing `t` and `T` (both with
`|u| ≤ M`), for every `ε > 0` and eventually in the charge, the spectral weights satisfy
`|w(T) - w(t)| ≤ (ε + (ε + 1) K |t - T|) w(t)` with `K = (e^{qD} - 1)/D`, whenever `|t - T| ≤ D`,
`π/√(3t/c) ≤ q` and `π/√(3T/c) ≤ q`. -/
theorem sw_diff_le_window (prob : FixedWeightProblem) {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧
      ∀ {c t T D q : ℝ}, c₀ ≤ c → 0 < t → 0 < T → |uAiry c t| ≤ M → |uAiry c T| ≤ M →
        |t - T| ≤ D → 0 ≤ q → Real.pi / Real.sqrt (3 * t / c) ≤ q →
        Real.pi / Real.sqrt (3 * T / c) ≤ q →
        |spectralWeight prob c T - spectralWeight prob c t| ≤
          (ε + (ε + 1) * ((Real.exp (q * D) - 1) / D) * |t - T|) * spectralWeight prob c t := by
  obtain ⟨c₀, hc₀, H⟩ := cardyV_mul_jAiry_window_ratio prob hM (min ε 1) (lt_min hε one_pos)
  refine ⟨c₀, hc₀, fun {c t T D q} hc ht hT hu hu0 hD hq0 hqt hqT => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) (le_trans hc₀ hc)
  have hc12 : prob.totalShift ≤ c / 12 := by
    have : 24 * prob.totalShift ≤ c := le_trans (le_max_right _ _) (le_trans hc₀ hc)
    linarith
  obtain ⟨hx, hx0, hratio, hE, _⟩ := H hc ht hT hu hu0
  have hqmin : Real.pi / min (Real.sqrt (3 * t / c)) (Real.sqrt (3 * T / c)) ≤ q := by
    rcases le_total (Real.sqrt (3 * t / c)) (Real.sqrt (3 * T / c)) with h | h
    · rw [min_eq_left h]; exact hqt
    · rw [min_eq_right h]; exact hqT
  have hEq : |c * (2 * Real.pi / 3) * (Real.sqrt (3 * t / c) - Real.sqrt (3 * T / c))| ≤ q * |t - T| :=
    hE.trans (mul_le_mul_of_nonneg_right hqmin (abs_nonneg _))
  have hX : spectralWeight prob c T / spectralWeight prob c t =
      (prob.cardyV (c / 12) t * jAiry c t) / (prob.cardyV (c / 12) T * jAiry c T) := by
    have hV : 0 < prob.cardyV (c / 12) t := prob.cardyV_pos hc12 ht
    have hV₀ : 0 < prob.cardyV (c / 12) T := prob.cardyV_pos hc12 hT
    have hJ : 0 < jAiry c t := jAiry_pos hc0 ht
    have hJ₀ : 0 < jAiry c T := jAiry_pos hc0 hT
    unfold spectralWeight
    field_simp
  have hswt : 0 < spectralWeight prob c t := spectralWeight_pos hc0 hc12 ht
  set E := c * (2 * Real.pi / 3) * (Real.sqrt (3 * t / c) - Real.sqrt (3 * T / c)) with hEdef
  set P := (prob.cardyV (c / 12) t * jAiry c t) / (prob.cardyV (c / 12) T * jAiry c T) with hPdef
  have hYb : |P * Real.exp (-E) - 1| ≤ ε := hratio.trans (min_le_left _ _)
  have hexpq : Real.exp |E| - 1 ≤ ((Real.exp (q * D) - 1) / D) * |t - T| := by
    have h1 : Real.exp |E| ≤ Real.exp (q * |t - T|) := Real.exp_le_exp.mpr hEq
    have h2 := exp_mul_sub_one_le hq0 (abs_nonneg (t - T)) hD
    linarith
  have hsplit : P - 1 = (P * Real.exp (-E) - 1) * Real.exp E + (Real.exp E - 1) := by
    have h1 : P * Real.exp (-E) * Real.exp E = P := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have h2 : (P * Real.exp (-E) - 1) * Real.exp E = P * Real.exp (-E) * Real.exp E - Real.exp E := by
      ring
    linarith
  have hA1 : |(P * Real.exp (-E) - 1) * Real.exp E| ≤ ε * Real.exp |E| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos E)]
    exact mul_le_mul hYb (Real.exp_le_exp.mpr (le_abs_self E)) (Real.exp_pos E).le hε.le
  have hA2 := abs_exp_sub_one_le_exp_abs E
  have hPb : |P - 1| ≤ ε * Real.exp |E| + (Real.exp |E| - 1) := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hA1 hA2)
  have hK1 : Real.exp |E| ≤ 1 + ((Real.exp (q * D) - 1) / D) * |t - T| := by linarith [hexpq]
  have hPfin : |P - 1| ≤ ε + (ε + 1) * ((Real.exp (q * D) - 1) / D) * |t - T| := by
    have h3 : ε * Real.exp |E| ≤ ε * (1 + ((Real.exp (q * D) - 1) / D) * |t - T|) :=
      mul_le_mul_of_nonneg_left hK1 hε.le
    nlinarith [h3, hexpq, hPb]
  have hswT : spectralWeight prob c T = P * spectralWeight prob c t := by
    have := hX
    exact (div_eq_iff hswt.ne').mp this
  rw [hswT, show P * spectralWeight prob c t - spectralWeight prob c t =
    (P - 1) * spectralWeight prob c t by ring, abs_mul, abs_of_pos hswt]
  exact mul_le_mul_of_nonneg_right hPfin hswt.le

/-- **Quadratic window comparison** (second-order version of `sw_diff_le_window`): for `|t - T| ≤ D`,
`|w(T) - w(t)| ≤ (ε + (ε+1)(q|t-T| + (e^{qD}/D²)(t-T)²)) w(t)`, eventually in the charge. -/
theorem sw_diff_le_window_quad (prob : FixedWeightProblem) {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧
      ∀ {c t T D q : ℝ}, c₀ ≤ c → 0 < t → 0 < T → |uAiry c t| ≤ M → |uAiry c T| ≤ M →
        |t - T| ≤ D → 0 ≤ q → Real.pi / Real.sqrt (3 * t / c) ≤ q →
        Real.pi / Real.sqrt (3 * T / c) ≤ q →
        |spectralWeight prob c T - spectralWeight prob c t| ≤
          (ε + (ε + 1) * (q * |t - T| + (Real.exp (q * D) / D ^ 2) * (t - T) ^ 2)) * spectralWeight prob c t := by
  obtain ⟨c₀, hc₀, H⟩ := cardyV_mul_jAiry_window_ratio prob hM (min ε 1) (lt_min hε one_pos)
  refine ⟨c₀, hc₀, fun {c t T D q} hc ht hT hu hu0 hD hq0 hqt hqT => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) (le_trans hc₀ hc)
  have hc12 : prob.totalShift ≤ c / 12 := by
    have : 24 * prob.totalShift ≤ c := le_trans (le_max_right _ _) (le_trans hc₀ hc)
    linarith
  obtain ⟨hx, hx0, hratio, hE, _⟩ := H hc ht hT hu hu0
  have hqmin : Real.pi / min (Real.sqrt (3 * t / c)) (Real.sqrt (3 * T / c)) ≤ q := by
    rcases le_total (Real.sqrt (3 * t / c)) (Real.sqrt (3 * T / c)) with h | h
    · rw [min_eq_left h]; exact hqt
    · rw [min_eq_right h]; exact hqT
  have hEq : |c * (2 * Real.pi / 3) * (Real.sqrt (3 * t / c) - Real.sqrt (3 * T / c))| ≤ q * |t - T| :=
    hE.trans (mul_le_mul_of_nonneg_right hqmin (abs_nonneg _))
  have hX : spectralWeight prob c T / spectralWeight prob c t =
      (prob.cardyV (c / 12) t * jAiry c t) / (prob.cardyV (c / 12) T * jAiry c T) := by
    have hV : 0 < prob.cardyV (c / 12) t := prob.cardyV_pos hc12 ht
    have hV₀ : 0 < prob.cardyV (c / 12) T := prob.cardyV_pos hc12 hT
    have hJ : 0 < jAiry c t := jAiry_pos hc0 ht
    have hJ₀ : 0 < jAiry c T := jAiry_pos hc0 hT
    unfold spectralWeight
    field_simp
  have hswt : 0 < spectralWeight prob c t := spectralWeight_pos hc0 hc12 ht
  set E := c * (2 * Real.pi / 3) * (Real.sqrt (3 * t / c) - Real.sqrt (3 * T / c)) with hEdef
  set P := (prob.cardyV (c / 12) t * jAiry c t) / (prob.cardyV (c / 12) T * jAiry c T) with hPdef
  have hYb : |P * Real.exp (-E) - 1| ≤ ε := hratio.trans (min_le_left _ _)
  have hexpq : Real.exp |E| - 1 ≤ q * |t - T| + (Real.exp (q * D) / D ^ 2) * (t - T) ^ 2 := by
    have h1 : Real.exp |E| ≤ Real.exp (q * |t - T|) := Real.exp_le_exp.mpr hEq
    have h2 := exp_mul_sub_one_le_quad hq0 (abs_nonneg (t - T)) hD
    rw [sq_abs] at h2
    linarith
  have hsplit : P - 1 = (P * Real.exp (-E) - 1) * Real.exp E + (Real.exp E - 1) := by
    have h1 : P * Real.exp (-E) * Real.exp E = P := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have h2 : (P * Real.exp (-E) - 1) * Real.exp E = P * Real.exp (-E) * Real.exp E - Real.exp E := by
      ring
    linarith
  have hA1 : |(P * Real.exp (-E) - 1) * Real.exp E| ≤ ε * Real.exp |E| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos E)]
    exact mul_le_mul hYb (Real.exp_le_exp.mpr (le_abs_self E)) (Real.exp_pos E).le hε.le
  have hA2 := abs_exp_sub_one_le_exp_abs E
  have hPb : |P - 1| ≤ ε * Real.exp |E| + (Real.exp |E| - 1) := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hA1 hA2)
  have hK1 : Real.exp |E| ≤ 1 + (q * |t - T| + (Real.exp (q * D) / D ^ 2) * (t - T) ^ 2) := by
    linarith [hexpq]
  have hPfin : |P - 1| ≤ ε + (ε + 1) * (q * |t - T| + (Real.exp (q * D) / D ^ 2) * (t - T) ^ 2) := by
    have h3 : ε * Real.exp |E| ≤ ε * (1 + (q * |t - T| + (Real.exp (q * D) / D ^ 2) * (t - T) ^ 2)) :=
      mul_le_mul_of_nonneg_left hK1 hε.le
    nlinarith [h3, hexpq, hPb]
  have hswT : spectralWeight prob c T = P * spectralWeight prob c t := by
    have := hX
    exact (div_eq_iff hswt.ne').mp this
  rw [hswT, show P * spectralWeight prob c t - spectralWeight prob c t =
    (P - 1) * spectralWeight prob c t by ring, abs_mul, abs_of_pos hswt]
  exact mul_le_mul_of_nonneg_right hPfin hswt.le

/-- Finiteness of the nodes (as in `HbClusters`), used for eventual statements over all nodes. -/
private instance hbNodes_finite_near (H : HermiteBiehlerData) : Finite (HbNodes H) :=
  Finite.of_injective (fun i : HbNodes H => (⟨i.1, i.2.1⟩ : H.S))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

/-- **Sup facts on the fixed window.** Eventually in the charge, for any `T` in the window, the sets whose
suprema define `D_{k,n}` and `q_{k,n}` are bounded above, and the suprema dominate the values on the window. -/
lemma shrinkW_sup_facts (z r : ℝ) (hr : 0 ≤ r) :
    ∃ c₁ : ℝ, max 1 (|z| + r) ≤ c₁ ∧ ∀ {c T : ℝ}, c₁ ≤ c → T ∈ shrinkW c z r →
      BddAbove ((fun t => |t - T|) '' shrinkW c z r) ∧
      BddAbove ((fun t => Real.pi / Real.sqrt (3 * t / c)) '' shrinkW c z r) ∧
      (∀ t ∈ shrinkW c z r, |t - T| ≤ nearD c z r T) ∧
      (∀ t ∈ shrinkW c z r, Real.pi / Real.sqrt (3 * t / c) ≤ nearQ c z r) ∧
      0 ≤ nearD c z r T ∧ 0 ≤ nearQ c z r ∧ Real.pi / Real.sqrt (3 * T / c) ≤ nearQ c z r := by
  obtain ⟨c₀, hc₀, hbd⟩ := uAiry_window_t_bounds (M := |z| + r) (by positivity)
  refine ⟨c₀, hc₀, fun {c T} hc hT => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) (le_trans hc₀ hc)
  have hξ := xiStar_pos
  -- bounds on the window
  have hWb : ∀ t ∈ shrinkW c z r, c * (xiStar / 2) ^ 2 / 3 ≤ t ∧ t ≤ c * (3 * xiStar / 2) ^ 2 / 3 := by
    intro t ht
    apply hbd hc ht.1 (by
      have h := ht.2
      have := abs_add_le (uAiry c t - z) z
      rw [sub_add_cancel] at this
      have h1 : |uAiry c t - z| < r := abs_sub_lt_iff.mpr ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
      linarith)
  have hTb := hWb T hT
  have hT0 : 0 < T := hT.1
  have hBdd1 : BddAbove ((fun t => |t - T|) '' shrinkW c z r) := by
    refine ⟨c * (3 * xiStar / 2) ^ 2 / 3, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 := (hWb t ht).2
    have h2 := hTb.2
    have ht0 : (0 : ℝ) < t := ht.1
    have hT0' : (0 : ℝ) < T := hT.1
    simp only
    rw [abs_le]
    constructor <;> linarith
  have hsqrt : ∀ t ∈ shrinkW c z r, xiStar / 2 ≤ Real.sqrt (3 * t / c) := by
    intro t ht
    apply Real.le_sqrt_of_sq_le
    have h1 := (hWb t ht).1
    rw [le_div_iff₀ hc0]
    have : 3 * t ≥ c * (xiStar / 2) ^ 2 := by linarith
    nlinarith [this]
  have hBdd2 : BddAbove ((fun t => Real.pi / Real.sqrt (3 * t / c)) '' shrinkW c z r) := by
    refine ⟨2 * Real.pi / xiStar, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    simp only
    have h1 := hsqrt t ht
    have hpi := Real.pi_pos
    rw [div_le_div_iff₀ (by linarith) hξ]
    nlinarith [h1]
  have hD_mem : ∀ t ∈ shrinkW c z r, |t - T| ≤ nearD c z r T := fun t ht =>
    le_csSup hBdd1 ⟨t, ht, rfl⟩
  have hQ_mem : ∀ t ∈ shrinkW c z r, Real.pi / Real.sqrt (3 * t / c) ≤ nearQ c z r := fun t ht =>
    le_csSup hBdd2 ⟨t, ht, rfl⟩
  have hD0 : 0 ≤ nearD c z r T := by
    have := hD_mem T hT
    rw [sub_self, abs_zero] at this
    exact this.trans' (le_refl _) |> fun _ => le_trans (abs_nonneg _) (hD_mem T hT)
  have hQ0 : 0 ≤ nearQ c z r := le_trans (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)) (hQ_mem T hT)
  exact ⟨hBdd1, hBdd2, hD_mem, hQ_mem, hD0, hQ0, hQ_mem T hT⟩


/-- On the fixed window, `|u_c(t)| ≤ |z| + r`. -/
lemma abs_uAiry_le_of_mem {c z r t : ℝ} (ht : t ∈ shrinkW c z r) : |uAiry c t| ≤ |z| + r := by
  have h1 : |uAiry c t - z| < r := abs_sub_lt_iff.mpr ⟨by linarith [ht.2.1, ht.2.2], by linarith [ht.2.1, ht.2.2]⟩
  have := abs_add_le (uAiry c t - z) z
  rw [sub_add_cancel] at this
  linarith

/-- Sites of the prescribed set are eventually outside the window of the terminal node. -/
lemma hb_sites_out_window (D : ShellHBData) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (k : Fin CD.K) (hk : CD.z k = D.tm) {r : ℝ}
    (hr_sep : ∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|) :
    ∀ᶠ n in atTop, ∀ i : HbNodes (shellHBToHermiteBiehlerData D), s i n ∉ shrinkW (c n) (CD.z k) r := by
  have hfar : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ᶠ n in atTop,
      r < |uAiry (c n) (s i n) - CD.z k| := by
    intro i
    obtain ⟨j, hj⟩ := CD.hS_sub i.1 i.2.1
    have hgap : r < |i.1 - CD.z k| := by
      rw [hk, hj]
      exact hr_sep j (fun hz => i.2.2 (hj ▸ hz))
    have hρ : 0 < |i.1 - CD.z k| - r := by linarith
    have htend := Metric.tendsto_nhds.1 (hbSites_tend D hc hs i) _ hρ
    filter_upwards [htend] with n hn
    rw [Real.dist_eq] at hn
    have htri := abs_sub_le i.1 (uAiry (c n) (s i n)) (CD.z k)
    rw [abs_sub_comm i.1 (uAiry (c n) (s i n))] at htri
    linarith
  filter_upwards [eventually_all.2 hfar] with n hn i hmem
  have h1 := hmem.2
  have h2 : |uAiry (c n) (s i n) - CD.z k| < r :=
    abs_sub_lt_iff.mpr ⟨by linarith [h1.2], by linarith [h1.1]⟩
  linarith [hn i]

/-- Almost every point of the fixed window lies above `B_n - η_n`. -/
lemma hb_window_ae_lower {prob : FixedWeightProblem} (D : ShellHBData) {c : ℕ → ℝ}
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ} {η : ℕ → ℝ} (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (k : ℝ) (r : ℝ)
    (hso : ∀ᶠ n in atTop, ∀ i : HbNodes (shellHBToHermiteBiehlerData D), s i n ∉ shrinkW (c n) k r) :
    ∀ᶠ n in atTop, ∀ᵐ t ∂(ν n), t ∈ shrinkW (c n) k r →
      constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n ≤ t := by
  filter_upwards [hν, hso] with n ⟨meas, hνn, hcov⟩ hso_n
  rw [← hνn] at hcov
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcov] with t ht hW
  have hm : t ∈ hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n) :=
    not_not.mp ht
  rcases hm with ⟨i, rfl⟩ | hm
  · exact absurd hW (hso_n i)
  · exact hm


/-- **`dsl:hb-near-raw`, terminal node** (`k = m_0`, fixed weight, every strict Hermite-Biehler level): on the fixed
window `W = {t > 0 : |u_n(t) - z_{m_0}| < r}`, with `D_{k,n} = sup_W |t - B_n|` and `q_{k,n} = sup_W π/√(3t/n)`,
the raw mass satisfies `ν_n(W) / (2π V(c/12, B_n) J(B_n)) → ω_{m_0}` whenever
`η_n e^{q_{k,n} D_{k,n}} / D_{k,n} → 0` and `0 ≤ η_n = o(n^{1/3})`. The suprema are finite eventually (proved). -/
theorem gt_hb_near_raw_terminal_fixedWeight (prob : FixedWeightProblem) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (k : Fin CD.K) (hk : CD.z k = D.tm)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < D.tm - r) (hr_b : D.tm + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (hnear : Tendsto (fun n => η n * Real.exp (nearQ (c n) (CD.z k) r *
        nearD (c n) (CD.z k) r (constrainedThreshold prob (c n) (hbPrescribedSet s n))) /
        nearD (c n) (CD.z k) r (constrainedThreshold prob (c n) (hbPrescribedSet s n))) atTop (𝓝 0)) :
    Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
      (2 * Real.pi * prob.cardyV (c n / 12) (constrainedThreshold prob (c n) (hbPrescribedSet s n)) *
        jAiry (c n) (constrainedThreshold prob (c n) (hbPrescribedSet s n))))
      atTop (𝓝 (CD.ω k)) := by
  have hBtend := hbSites_B_tend D hc hs prob
  have hT_u : Tendsto (fun n => uAiry (c n) (constrainedThreshold prob (c n) (hbPrescribedSet s n)))
      atTop (𝓝 (CD.z k)) := by rw [hk]; exact hBtend
  have hBpos : ∀ᶠ n in atTop, 0 < constrainedThreshold prob (c n) (hbPrescribedSet s n) :=
    eventually_pos_of_uAiry_tendsto hc hT_u
  have hTclose : ∀ᶠ n in atTop,
      |uAiry (c n) (constrainedThreshold prob (c n) (hbPrescribedSet s n)) - CD.z k| < r := by
    have := hT_u.eventually (Metric.ball_mem_nhds (CD.z k) hr_pos)
    filter_upwards [this] with n hn
    rw [Real.dist_eq] at hn
    exact hn
  have hTW : ∀ᶠ n in atTop,
      constrainedThreshold prob (c n) (hbPrescribedSet s n) ∈ shrinkW (c n) (CD.z k) r := by
    filter_upwards [hBpos, hTclose] with n h1 h2
    have h3 := abs_sub_lt_iff.mp h2
    exact ⟨h1, by linarith [h3.1], by linarith [h3.2]⟩
  obtain ⟨c₁, hc₁, hfacts⟩ := shrinkW_sup_facts (CD.z k) r hr_pos.le
  have hloc := hb_locFin_eventually prob D hc hs hη_o ν hν
  have hwin := hb_window_mass_tendsto prob D hc hs K hK ha_lo ha_hi hb CD hCD hη_o ν hν k hr_pos
    (by rw [hk]; exact hr_a) (by rw [hk]; exact hr_b)
    (fun j hj => by
      rw [hk]
      exact hr_sep j (fun hz => hj (CD.hz_anti.injective (hz.trans hk.symm))))
  have hcs : ∀ᶠ n in atTop, 0 < c n ∧ prob.totalShift ≤ c n / 12 := by
    filter_upwards [hc.eventually_gt_atTop 0, hc.eventually_ge_atTop (12 * prob.totalShift)]
      with n h1 h2
    exact ⟨h1, by linarith⟩
  have hA_tend : Tendsto (fun n => ∫ t in shrinkW (c n) (CD.z k) r,
      spectralWeight prob (c n) t ∂(ν n)) atTop (𝓝 (CD.ω k)) := by
    refine hwin.congr' ?_
    filter_upwards [hcs] with n hn
    exact spectralMeasure_toReal_eq_setIntegral prob hn.1 hn.2 (ν n) measurableSet_Ioo
  obtain ⟨C_r, hCr, hmomC⟩ := gt_hb_mass_first_moment_fixedWeight prob D hc hs K hK ha_lo ha_hi hb CD hCD
    hη_nn hη_o hr_pos hr_a hr_b hr_sep
  have hWc_eq : ∀ n, shrinkWc (c n) (CD.z k) r =
      {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ |uAiry (c n) t - D.tm| ≤ r} := by
    intro n; unfold shrinkWc; rw [hk]
  have hso := hb_sites_out_window D hc hs CD k hk hr_sep
  have hae := hb_window_ae_lower (prob := prob) D ν hν (CD.z k) r hso
  have hfin : ∀ᶠ n in atTop, ν n (shrinkW (c n) (CD.z k) r) < ⊤ := by
    filter_upwards [hν, hc.eventually_ge_atTop c₁, hTW] with n ⟨meas, hνn, _⟩ hcn hTn
    obtain ⟨_, _, hDm, _, _, _, _⟩ := hfacts hcn hTn
    rw [hνn]
    refine lt_of_le_of_lt (measure_mono ?_) (measure_Icc_lt_top meas
      (constrainedThreshold prob (c n) (hbPrescribedSet s n) + nearD (c n) (CD.z k) r
        (constrainedThreshold prob (c n) (hbPrescribedSet s n))))
    intro t ht
    have h1 := (abs_le.mp (hDm t ht)).2
    exact ⟨le_of_lt ht.1, by linarith⟩
  -- the error sequence
  set e : ℕ → ℝ := fun n =>
    ((Real.exp (nearQ (c n) (CD.z k) r * nearD (c n) (CD.z k) r
        (constrainedThreshold prob (c n) (hbPrescribedSet s n))) - 1) /
      nearD (c n) (CD.z k) r (constrainedThreshold prob (c n) (hbPrescribedSet s n))) * η n with he_def
  have he_nn : ∀ᶠ n in atTop, 0 ≤ e n := by
    filter_upwards [hc.eventually_ge_atTop c₁, hTW, hη_nn] with n hcn hTn hηn
    obtain ⟨_, _, _, _, hD0, hQ0, _⟩ := hfacts hcn hTn
    have hK0 : 0 ≤ (Real.exp (nearQ (c n) (CD.z k) r * nearD (c n) (CD.z k) r
        (constrainedThreshold prob (c n) (hbPrescribedSet s n))) - 1) /
        nearD (c n) (CD.z k) r (constrainedThreshold prob (c n) (hbPrescribedSet s n)) := by
      apply div_nonneg _ hD0
      have := Real.one_le_exp (mul_nonneg hQ0 hD0)
      linarith
    exact mul_nonneg hK0 hηn
  have he_le : ∀ᶠ n in atTop, e n ≤ η n * Real.exp (nearQ (c n) (CD.z k) r *
      nearD (c n) (CD.z k) r (constrainedThreshold prob (c n) (hbPrescribedSet s n))) /
      nearD (c n) (CD.z k) r (constrainedThreshold prob (c n) (hbPrescribedSet s n)) := by
    filter_upwards [hc.eventually_ge_atTop c₁, hTW, hη_nn] with n hcn hTn hηn
    obtain ⟨_, _, _, _, hD0, _, _⟩ := hfacts hcn hTn
    show ((Real.exp _ - 1) / _) * η n ≤ _
    calc ((Real.exp _ - 1) / _) * η n
        = ((Real.exp _ - 1) * η n) / _ := div_mul_eq_mul_div _ _ _
      _ ≤ (Real.exp _ * η n) / _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (nearQ (c n) (CD.z k) r *
            nearD (c n) (CD.z k) r (constrainedThreshold prob (c n) (hbPrescribedSet s n)))]) hηn) hD0
      _ = η n * Real.exp _ / _ := by ring
  have he : Tendsto e atTop (𝓝 0) := squeeze_zero' he_nn he_le hnear
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |(ν n (shrinkW (c n) (CD.z k) r)).toReal *
          spectralWeight prob (c n) (constrainedThreshold prob (c n) (hbPrescribedSet s n)) -
        ∫ t in shrinkW (c n) (CD.z k) r, spectralWeight prob (c n) t ∂(ν n)| ≤
        ε * (∫ t in shrinkW (c n) (CD.z k) r, spectralWeight prob (c n) t ∂(ν n)) +
          (ε + 1) * (C_r * e n + e n * (∫ t in shrinkW (c n) (CD.z k) r, spectralWeight prob (c n) t ∂(ν n))) := by
    intro ε hε
    obtain ⟨c₀, hc₀, H⟩ := sw_diff_le_window prob (M := |CD.z k| + r) (by positivity) hε
    filter_upwards [hc.eventually_ge_atTop (max c₀ c₁), hcs, hloc, hfin, hTW, hae, hν, hη_nn, hBpos,
      hmomC] with n hcn hcs_n hl hfin_n hTW_n hae_n hν_n hηn hBn hm_n
    haveI := hl
    obtain ⟨meas, hνn, hcov⟩ := hν_n
    obtain ⟨hint_n, hle_n⟩ := hm_n meas hcov
    have hc0 : c₀ ≤ c n := le_trans (le_max_left _ _) hcn
    have hc1 : c₁ ≤ c n := le_trans (le_max_right _ _) hcn
    obtain ⟨_, _, hDm, hQm, hD0, hQ0, hQB⟩ := hfacts hc1 hTW_n
    set B := constrainedThreshold prob (c n) (hbPrescribedSet s n) with hBdef
    set W := shrinkW (c n) (CD.z k) r with hWdef
    set Dn := nearD (c n) (CD.z k) r B with hDdef
    set Qn := nearQ (c n) (CD.z k) r with hQdef
    set Kn := (Real.exp (Qn * Dn) - 1) / Dn with hKdef
    have hK0 : 0 ≤ Kn := by
      apply div_nonneg _ hD0
      have := Real.one_le_exp (mul_nonneg hQ0 hD0)
      linarith
    set A := ∫ t in W, spectralWeight prob (c n) t ∂(ν n) with hAdef
    have hsw_nn : ∀ t ∈ W, 0 ≤ spectralWeight prob (c n) t := fun t ht =>
      (spectralWeight_pos hcs_n.1 hcs_n.2 ht.1).le
    have hIsw : IntegrableOn (spectralWeight prob (c n)) W (ν n) :=
      spectralWeight_integrableOn_shrinkW prob hcs_n.1 hcs_n.2 (ν n) hr_pos
    -- pointwise comparison on the window
    have hpt : ∀ t ∈ W, |spectralWeight prob (c n) B - spectralWeight prob (c n) t| ≤
        (ε + (ε + 1) * Kn * |t - B|) * spectralWeight prob (c n) t := fun t ht =>
      H hc0 ht.1 hBn (abs_uAiry_le_of_mem ht) (abs_uAiry_le_of_mem hTW_n) (hDm t ht) hQ0
        (hQm t ht) hQB
    have hconst : (ν n W).toReal * spectralWeight prob (c n) B =
        ∫ t in W, spectralWeight prob (c n) B ∂(ν n) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def]
    have hdiff : (ν n W).toReal * spectralWeight prob (c n) B - A =
        ∫ t in W, (spectralWeight prob (c n) B - spectralWeight prob (c n) t) ∂(ν n) := by
      rw [hconst, integral_sub (integrableOn_const hfin_n.ne) hIsw]
    have hI2 : IntegrableOn (fun t => |t - B| * spectralWeight prob (c n) t) W (ν n) := by
      refine Integrable.mono' (hIsw.const_mul Dn)
        (((by fun_prop : Measurable fun t : ℝ => |t - B|)).mul
          (measurable_spectralWeight prob (c n))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_shrinkW _ _ _)] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hsw_nn t ht))]
      exact mul_le_mul_of_nonneg_right (hDm t ht) (hsw_nn t ht)
    have hg_int : IntegrableOn (fun t => (ε + (ε + 1) * Kn * |t - B|) * spectralWeight prob (c n) t)
        W (ν n) := by
      refine Integrable.mono' (hIsw.const_mul (ε + (ε + 1) * Kn * Dn))
        ((((by fun_prop : Measurable fun t : ℝ => ε + (ε + 1) * Kn * |t - B|))).mul
          (measurable_spectralWeight prob (c n))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_shrinkW _ _ _)] with t ht
      have hnn : 0 ≤ ε + (ε + 1) * Kn * |t - B| := by
        have := abs_nonneg (t - B)
        have : 0 ≤ (ε + 1) * Kn := mul_nonneg (by linarith) hK0
        nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (hsw_nn t ht))]
      apply mul_le_mul_of_nonneg_right _ (hsw_nn t ht)
      have : |t - B| ≤ Dn := hDm t ht
      have : (ε + 1) * Kn * |t - B| ≤ (ε + 1) * Kn * Dn :=
        mul_le_mul_of_nonneg_left this (mul_nonneg (by linarith) hK0)
      linarith
    have hbound1 : |∫ t in W, (spectralWeight prob (c n) B - spectralWeight prob (c n) t) ∂(ν n)| ≤
        ∫ t in W, (ε + (ε + 1) * Kn * |t - B|) * spectralWeight prob (c n) t ∂(ν n) := by
      have := norm_integral_le_of_norm_le hg_int
        ((ae_restrict_mem (measurableSet_shrinkW _ _ _)).mono fun t ht => by
          rw [Real.norm_eq_abs]
          exact hpt t ht)
      simpa only [Real.norm_eq_abs] using this
    have hsplit : ∫ t in W, (ε + (ε + 1) * Kn * |t - B|) * spectralWeight prob (c n) t ∂(ν n) =
        ε * A + (ε + 1) * Kn * ∫ t in W, |t - B| * spectralWeight prob (c n) t ∂(ν n) := by
      have hfun : (fun t => (ε + (ε + 1) * Kn * |t - B|) * spectralWeight prob (c n) t) =
          fun t => ε * spectralWeight prob (c n) t +
            ((ε + 1) * Kn) * (|t - B| * spectralWeight prob (c n) t) :=
        funext fun t => by ring
      rw [hfun, integral_add (hIsw.const_mul ε) (hI2.const_mul _), integral_const_mul,
        integral_const_mul]
    -- the moment bound on the window
    have hWc_int : IntegrableOn (fun t => max (t - B) 0 * spectralWeight prob (c n) t)
        (shrinkWc (c n) (CD.z k) r) (ν n) := by
      rw [hνn, hWc_eq n]
      exact hint_n
    have hWmono : IntegrableOn (fun t => max (t - B) 0 * spectralWeight prob (c n) t) W (ν n) :=
      hWc_int.mono_set (shrinkW_subset_shrinkWc _ _ _)
    have hMle : ∫ t in W, |t - B| * spectralWeight prob (c n) t ∂(ν n) ≤ C_r * η n + η n * A := by
      have hle1 : ∫ t in W, |t - B| * spectralWeight prob (c n) t ∂(ν n) ≤
          ∫ t in W, (max (t - B) 0 * spectralWeight prob (c n) t + η n * spectralWeight prob (c n) t)
            ∂(ν n) := by
        refine integral_mono_ae hI2 (hWmono.add (hIsw.const_mul (η n))) ?_
        filter_upwards [ae_restrict_mem (measurableSet_shrinkW _ _ _), ae_restrict_of_ae hae_n]
          with t ht hlow
        have hl' := hlow ht
        have hswt := hsw_nn t ht
        have hab : |t - B| ≤ max (t - B) 0 + η n := by
          rcases le_total B t with h | h
          · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h)]
            linarith
          · rw [abs_of_nonpos (sub_nonpos.2 h)]
            linarith [le_max_right (t - B) 0]
        calc |t - B| * spectralWeight prob (c n) t ≤ (max (t - B) 0 + η n) * spectralWeight prob (c n) t :=
              mul_le_mul_of_nonneg_right hab hswt
          _ = max (t - B) 0 * spectralWeight prob (c n) t + η n * spectralWeight prob (c n) t := by ring
      have hle2 : ∫ t in W, (max (t - B) 0 * spectralWeight prob (c n) t +
          η n * spectralWeight prob (c n) t) ∂(ν n) =
          ∫ t in W, max (t - B) 0 * spectralWeight prob (c n) t ∂(ν n) + η n * A := by
        rw [integral_add hWmono (hIsw.const_mul _), integral_const_mul]
      have hle3 : ∫ t in W, max (t - B) 0 * spectralWeight prob (c n) t ∂(ν n) ≤ C_r * η n := by
        have hnn : 0 ≤ᵐ[(ν n).restrict (shrinkWc (c n) (CD.z k) r)]
            fun t => max (t - B) 0 * spectralWeight prob (c n) t :=
          (ae_restrict_mem (measurableSet_shrinkWc _ _ _)).mono fun t ht =>
            mul_nonneg (le_max_right _ _) (spectralWeight_pos hcs_n.1 hcs_n.2 ht.1).le
        have h1 := setIntegral_mono_set hWc_int hnn
          (ae_of_all _ fun t ht => shrinkW_subset_shrinkWc _ _ _ ht)
        have h2 : ∫ t in shrinkWc (c n) (CD.z k) r, max (t - B) 0 * spectralWeight prob (c n) t ∂(ν n)
            ≤ C_r * η n := by
          rw [hνn, hWc_eq n]
          exact hle_n
        exact h1.trans h2
      linarith
    -- assemble
    have hfinal : |(ν n W).toReal * spectralWeight prob (c n) B - A| ≤
        ε * A + (ε + 1) * (C_r * e n + e n * A) := by
      rw [hdiff]
      have he_eq : e n = Kn * η n := rfl
      have hcoef : 0 ≤ (ε + 1) * Kn := mul_nonneg (by linarith) hK0
      calc |∫ t in W, (spectralWeight prob (c n) B - spectralWeight prob (c n) t) ∂(ν n)|
          ≤ ∫ t in W, (ε + (ε + 1) * Kn * |t - B|) * spectralWeight prob (c n) t ∂(ν n) := hbound1
        _ = ε * A + (ε + 1) * Kn * ∫ t in W, |t - B| * spectralWeight prob (c n) t ∂(ν n) := hsplit
        _ ≤ ε * A + (ε + 1) * Kn * (C_r * η n + η n * A) := by
            have := mul_le_mul_of_nonneg_left hMle hcoef
            linarith
        _ = ε * A + (ε + 1) * (C_r * e n + e n * A) := by rw [he_eq]; ring
    exact hfinal
  have hmain := tendsto_of_ratio_bound (A := fun n => ∫ t in shrinkW (c n) (CD.z k) r,
      spectralWeight prob (c n) t ∂(ν n)) (B := fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal *
      spectralWeight prob (c n) (constrainedThreshold prob (c n) (hbPrescribedSet s n)))
    (e := e) hA_tend he he_nn hCr.le hbound
  refine hmain.congr' (Eventually.of_forall fun n => ?_)
  unfold spectralWeight
  rw [mul_one_div]

/-- `q_{k,n} ≤ 2π/ξ_*` eventually in the charge: every value of the supremum is at most `2π/ξ_*`. -/
lemma nearQ_le_two_pi (z r : ℝ) (hr : 0 ≤ r) :
    ∃ c₁ : ℝ, ∀ {c T : ℝ}, c₁ ≤ c → T ∈ shrinkW c z r → nearQ c z r ≤ 2 * Real.pi / xiStar := by
  obtain ⟨c₀, hc₀, hbd⟩ := uAiry_window_t_bounds (M := |z| + r) (by positivity)
  refine ⟨c₀, fun {c T} hc hT => ?_⟩
  have h1 : (1 : ℝ) ≤ c₀ := le_trans (le_max_left _ _) hc₀
  have hc0 : 0 < c := by linarith
  have hξ := xiStar_pos
  unfold nearQ
  refine csSup_le ⟨_, ⟨T, hT, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have hWb := hbd hc ht.1 (abs_uAiry_le_of_mem ht)
  have hsq : xiStar / 2 ≤ Real.sqrt (3 * t / c) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hc0]
    have : 3 * t ≥ c * (xiStar / 2) ^ 2 := by linarith [hWb.1]
    nlinarith [this]
  have hpi := Real.pi_pos
  calc Real.pi / Real.sqrt (3 * t / c) ≤ Real.pi / (xiStar / 2) :=
        div_le_div_of_nonneg_left hpi.le (by linarith) hsq
    _ = 2 * Real.pi / xiStar := by field_simp

/-- Pointwise AM–GM: `|y| ≤ δ/2 + y²/(2δ)` for `δ > 0`. -/
lemma abs_le_half_add_sq (y δ : ℝ) (hδ : 0 < δ) : |y| ≤ δ / 2 + y ^ 2 / (2 * δ) := by
  have h : |y| * (2 * δ) ≤ δ ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (|y| - δ), sq_abs y]
  have h2 : |y| ≤ (δ ^ 2 + y ^ 2) / (2 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc |y| ≤ (δ ^ 2 + y ^ 2) / (2 * δ) := h2
    _ = δ / 2 + y ^ 2 / (2 * δ) := by field_simp

/-- **Linear moment by AM–GM.** `∫_W |t - T| w ≤ (δ/2) ∫_W w + (1/(2δ)) ∫_W (t - T)² w` for `w ≥ 0` on `W`. -/
lemma amgm_set_integral {μ : Measure ℝ} {W : Set ℝ} (hW : MeasurableSet W) {T δ : ℝ} (hδ : 0 < δ)
    {w : ℝ → ℝ} (hw_nn : ∀ t ∈ W, 0 ≤ w t) (h1 : IntegrableOn w W μ)
    (h2 : IntegrableOn (fun t => (t - T) ^ 2 * w t) W μ)
    (h3 : IntegrableOn (fun t => |t - T| * w t) W μ) :
    ∫ t in W, |t - T| * w t ∂μ ≤
      δ / 2 * ∫ t in W, w t ∂μ + (1 / (2 * δ)) * ∫ t in W, (t - T) ^ 2 * w t ∂μ := by
  have hrhs : IntegrableOn (fun t => δ / 2 * w t + (1 / (2 * δ)) * ((t - T) ^ 2 * w t)) W μ :=
    (h1.const_mul _).add (h2.const_mul _)
  have key : ∫ t in W, |t - T| * w t ∂μ ≤
      ∫ t in W, (δ / 2 * w t + (1 / (2 * δ)) * ((t - T) ^ 2 * w t)) ∂μ :=
    setIntegral_mono_on h3 hrhs hW (fun t ht => by
      have hwt := hw_nn t ht
      have hab := abs_le_half_add_sq (t - T) δ hδ
      have h4 := mul_le_mul_of_nonneg_right hab hwt
      have h5 : (δ / 2 + (t - T) ^ 2 / (2 * δ)) * w t =
          δ / 2 * w t + (1 / (2 * δ)) * ((t - T) ^ 2 * w t) := by
        field_simp
      rw [← h5]
      have h6 : |t - T| * w t ≤ (δ / 2 + (t - T) ^ 2 / (2 * δ)) * w t := h4
      exact h6)
  rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul] at key
  exact key

/-- **Ratio limit with a vanishing error.** If `|B_n - A_n| ≤ ε A_n + (ε + 1) f_n` eventually for every `ε > 0`
with `f_n → 0`, and `A_n → ω`, then `B_n → ω`. -/
lemma tendsto_of_ratio_bound_f {A B f : ℕ → ℝ} {ω : ℝ} (hA : Tendsto A atTop (𝓝 ω))
    (hf : Tendsto f atTop (𝓝 0))
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |B n - A n| ≤ ε * A n + (ε + 1) * f n) :
    Tendsto B atTop (𝓝 ω) := by
  refine Metric.tendsto_nhds.2 fun η' hη' => ?_
  have hK : 0 < |ω| + 2 := by positivity
  set ε : ℝ := η' / (3 * (|ω| + 2)) with hε_def
  have hε : 0 < ε := by positivity
  have hA1 := Metric.tendsto_nhds.1 hA (η' / 3) (by positivity)
  have hA2 := Metric.tendsto_nhds.1 hA 1 one_pos
  have hf' := Metric.tendsto_nhds.1 (hf.const_mul (ε + 1)) (η' / 3) (by positivity)
  filter_upwards [hA1, hA2, hf', hbound ε hε] with n h1 h2 h3 h5
  rw [Real.dist_eq] at h1 h2 h3 ⊢
  simp only [mul_zero, sub_zero] at h3
  have hAle : A n ≤ |ω| + 1 := by
    have := (abs_sub_lt_iff.mp h2).1
    linarith [le_abs_self ω]
  have hεA : ε * A n ≤ ε * (|ω| + 1) := mul_le_mul_of_nonneg_left hAle hε.le
  have hεval : ε * (|ω| + 1) ≤ η' / 3 := by
    have : ε * (|ω| + 1) ≤ ε * (|ω| + 2) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    have hεK : ε * (|ω| + 2) = η' / 3 := by
      rw [hε_def]; field_simp
    linarith
  have htri : |B n - ω| ≤ |B n - A n| + |A n - ω| := abs_sub_le _ _ _
  have hB := le_abs_self (B n - A n)
  linarith [le_abs_self ((ε + 1) * f n), h5, hεA, hεval, htri, h1, h3]

/-- **Vanishing of the linear moment.** If `A_n → ω`, `M₂,n → 0`, `M₁,n ≥ 0` eventually, and the AM–GM inequality
`M₁,n ≤ (δ/2) A_n + M₂,n/(2δ)` holds for each `δ > 0` eventually, then `M₁,n → 0`. -/
lemma tendsto_zero_of_amgm {M1 M2 A : ℕ → ℝ} {ω : ℝ} (hA : Tendsto A atTop (𝓝 ω))
    (hM2 : Tendsto M2 atTop (𝓝 0)) (hM1 : ∀ᶠ n in atTop, 0 ≤ M1 n)
    (hamgm : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, M1 n ≤ δ / 2 * A n + M2 n / (2 * δ)) :
    Tendsto M1 atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η' hη' => ?_
  have hK : 0 < |ω| + 2 := by positivity
  set δ : ℝ := η' / (2 * (|ω| + 2)) with hδ_def
  have hδ : 0 < δ := by positivity
  have hA2 := Metric.tendsto_nhds.1 hA 1 one_pos
  have hM2' : Tendsto (fun n => M2 n / (2 * δ)) atTop (𝓝 0) := by
    simpa using hM2.div_const (2 * δ)
  have hsmall := Metric.tendsto_nhds.1 hM2' (η' / 2) (by positivity)
  filter_upwards [hA2, hsmall, hM1, hamgm δ hδ] with n h2 h3 h4 h5
  rw [Real.dist_eq] at h2 h3 ⊢
  rw [sub_zero] at h3 ⊢
  have hAle : A n ≤ |ω| + 1 := by
    have := (abs_sub_lt_iff.mp h2).1
    linarith [le_abs_self ω]
  have hδA : δ / 2 * A n ≤ δ / 2 * (|ω| + 2) := by
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hδval : δ / 2 * (|ω| + 2) = η' / 4 := by
    rw [hδ_def]; field_simp; ring
  have hm2 : |M2 n / (2 * δ)| < η' / 2 := h3
  have hm2' : M2 n / (2 * δ) < η' / 2 := lt_of_le_of_lt (le_abs_self _) hm2
  rw [abs_of_nonneg h4]
  linarith

/-- The `(t - T)²`-weighted second moment on the window vanishes; the window integrability bundle. -/
lemma window_integrable_pieces (prob : FixedWeightProblem) {c T z r Dn : ℝ} {ν : Measure ℝ}
    [IsLocallyFiniteMeasure (spectralMeasure prob c ν)] (hc0 : 0 < c)
    (hcs : prob.totalShift ≤ c / 12) (hr : 0 < r) (hD : ∀ t ∈ shrinkW c z r, |t - T| ≤ Dn)
    (hint2 : IntegrableOn (fun t => (t - T) ^ 2 * spectralWeight prob c t) (shrinkWc c z r) ν) :
    IntegrableOn (spectralWeight prob c) (shrinkW c z r) ν ∧
      IntegrableOn (fun t => |t - T| * spectralWeight prob c t) (shrinkW c z r) ν ∧
      IntegrableOn (fun t => (t - T) ^ 2 * spectralWeight prob c t) (shrinkW c z r) ν := by
  have hIsw := spectralWeight_integrableOn_shrinkW prob (z := z) hc0 hcs ν hr
  refine ⟨hIsw, ?_, hint2.mono_set (shrinkW_subset_shrinkWc _ _ _)⟩
  refine Integrable.mono' (hIsw.const_mul Dn)
    (((by fun_prop : Measurable fun t : ℝ => |t - T|)).mul
      (measurable_spectralWeight prob c)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_shrinkW _ _ _)] with t ht
  have hsw : 0 ≤ spectralWeight prob c t := (spectralWeight_pos hc0 hcs ht.1).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hsw)]
  exact mul_le_mul_of_nonneg_right (hD t ht) hsw


/-- **`dsl:hb-near-raw`, double node** (`k > m_0`, `z_k ∉ D.S`, fixed weight, every strict Hermite-Biehler level).
With the double-zero positions `t*_{k,n}` (the common cluster positions, given through `htStar_zero`), `0 ≤ η_n`,
`η_n = o(n^{-1/3})` (i.e. `n^{1/3} η_n → 0`) and `n^{1/3} η_n e^{q D}/D² → 0`, where `D = sup_W |t - t*|` and
`q = sup_W π/√(3t/n)` over the fixed window `W = {|u_n - z_k| < r}`, the raw mass satisfies
`ν_n(W) / (2π V(c/12, t*) J(t*)) → ω_k`. The suprema are finite eventually (proved). -/
theorem gt_hb_near_raw_double_fixedWeight (prob : FixedWeightProblem) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η tStar : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hpow : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n) atTop (𝓝 0))
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    (htStar_tend : Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)))
    (htStar_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsWeakExtremal prob (c n) (hbPrescribedSet s n)
        (constrainedThreshold prob (c n) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTilde prob (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (hnear : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) (CD.z k) r *
        nearD (c n) (CD.z k) r (tStar n)) / (nearD (c n) (CD.z k) r (tStar n)) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
      (2 * Real.pi * prob.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
      atTop (𝓝 (CD.ω k)) := by
  have hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    have hcr : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
    have h1 := hpow.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hcr)
    refine h1.congr' ?_
    filter_upwards [hc.eventually_gt_atTop 0] with n hn
    have hpos : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn _
    simp only [Function.comp]
    field_simp
  have hTpos : ∀ᶠ n in atTop, 0 < tStar n := eventually_pos_of_uAiry_tendsto hc htStar_tend
  have hTclose : ∀ᶠ n in atTop, |uAiry (c n) (tStar n) - CD.z k| < r := by
    have := htStar_tend.eventually (Metric.ball_mem_nhds (CD.z k) hr_pos)
    filter_upwards [this] with n hn
    rw [Real.dist_eq] at hn
    exact hn
  have hTW : ∀ᶠ n in atTop, tStar n ∈ shrinkW (c n) (CD.z k) r := by
    filter_upwards [hTpos, hTclose] with n h1 h2
    have h3 := abs_sub_lt_iff.mp h2
    exact ⟨h1, by linarith [h3.1], by linarith [h3.2]⟩
  obtain ⟨c₁, hc₁, hfacts⟩ := shrinkW_sup_facts (CD.z k) r hr_pos.le
  obtain ⟨c₂, hQle⟩ := nearQ_le_two_pi (CD.z k) r hr_pos.le
  have hloc := hb_locFin_eventually prob D hc hs hη_o ν hν
  have hwin := hb_window_mass_tendsto prob D hc hs K hK ha_lo ha_hi hb CD hCD hη_o ν hν k hr_pos
    hr_a hr_b hr_sep
  have hcs : ∀ᶠ n in atTop, 0 < c n ∧ prob.totalShift ≤ c n / 12 := by
    filter_upwards [hc.eventually_gt_atTop 0, hc.eventually_ge_atTop (12 * prob.totalShift)]
      with n h1 h2
    exact ⟨h1, by linarith⟩
  have hA_tend : Tendsto (fun n => ∫ t in shrinkW (c n) (CD.z k) r,
      spectralWeight prob (c n) t ∂(ν n)) atTop (𝓝 (CD.ω k)) := by
    refine hwin.congr' ?_
    filter_upwards [hcs] with n hn
    exact spectralMeasure_toReal_eq_setIntegral prob hn.1 hn.2 (ν n) measurableSet_Ioo
  obtain ⟨C_kr, hCkr, hmomC⟩ := gt_hb_mass_second_moment_fixedWeight prob D hc hs K hK ha_lo ha_hi hb CD
    hCD hη_nn hη_o k hkS htStar_tend htStar_zero hr_pos hr_a hr_b hr_sep
  have hfin : ∀ᶠ n in atTop, ν n (shrinkW (c n) (CD.z k) r) < ⊤ := by
    filter_upwards [hν, hc.eventually_ge_atTop c₁, hTW] with n ⟨meas, hνn, _⟩ hcn hTn
    obtain ⟨_, _, hDm, _, _, _, _⟩ := hfacts hcn hTn
    rw [hνn]
    refine lt_of_le_of_lt (measure_mono ?_) (measure_Icc_lt_top meas
      (tStar n + nearD (c n) (CD.z k) r (tStar n)))
    intro t ht
    have h1 := (abs_le.mp (hDm t ht)).2
    exact ⟨le_of_lt ht.1, by linarith⟩
  -- the error terms
  let Dn : ℕ → ℝ := fun n => nearD (c n) (CD.z k) r (tStar n)
  let Qn : ℕ → ℝ := fun n => nearQ (c n) (CD.z k) r
  let Q2 : ℕ → ℝ := fun n => Real.exp (Qn n * Dn n) / (Dn n) ^ 2
  let M1 : ℕ → ℝ := fun n => ∫ t in shrinkW (c n) (CD.z k) r,
    |t - tStar n| * spectralWeight prob (c n) t ∂(ν n)
  let M2 : ℕ → ℝ := fun n => ∫ t in shrinkW (c n) (CD.z k) r,
    (t - tStar n) ^ 2 * spectralWeight prob (c n) t ∂(ν n)
  have hM2_nn : ∀ᶠ n in atTop, 0 ≤ M2 n := by
    filter_upwards [hcs] with n hcn
    refine setIntegral_nonneg (measurableSet_shrinkW _ _ _) ?_
    intro t ht
    exact mul_nonneg (sq_nonneg _) (spectralWeight_pos hcn.1 hcn.2 ht.1).le
  have hM2_le : ∀ᶠ n in atTop, M2 n ≤ C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n) := by
    filter_upwards [hmomC, hν, hcs] with n hm ⟨meas, hνn, hcov⟩ hcn
    obtain ⟨hint, hle⟩ := hm meas hcov
    have hint' : IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeight prob (c n) t)
        (shrinkWc (c n) (CD.z k) r) (ν n) := by
      rw [hνn]; exact hint
    have h1 : M2 n ≤ ∫ t in shrinkWc (c n) (CD.z k) r,
        (t - tStar n) ^ 2 * spectralWeight prob (c n) t ∂(ν n) := by
      refine setIntegral_mono_set hint' ?_ (ae_of_all _ fun t ht => shrinkW_subset_shrinkWc _ _ _ ht)
      exact (ae_restrict_mem (measurableSet_shrinkWc _ _ _)).mono fun t ht =>
        mul_nonneg (sq_nonneg _) (spectralWeight_pos hcn.1 hcn.2 ht.1).le
    have h2 : ∫ t in shrinkWc (c n) (CD.z k) r,
        (t - tStar n) ^ 2 * spectralWeight prob (c n) t ∂(ν n) ≤
        C_kr * (c n) ^ ((1 : ℝ) / 3) * η n := by
      rw [hνn]; exact hle
    have h3 : C_kr * (c n) ^ ((1 : ℝ) / 3) * η n = C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n) := by ring
    linarith
  have hM2_tend : Tendsto M2 atTop (𝓝 0) := by
    refine squeeze_zero' hM2_nn hM2_le ?_
    simpa using hpow.const_mul C_kr
  have hM1_nn : ∀ᶠ n in atTop, 0 ≤ M1 n := by
    filter_upwards [hcs] with n hcn
    refine setIntegral_nonneg (measurableSet_shrinkW _ _ _) ?_
    intro t ht
    exact mul_nonneg (abs_nonneg _) (spectralWeight_pos hcn.1 hcn.2 ht.1).le
  have hamgm : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      M1 n ≤ δ / 2 * (∫ t in shrinkW (c n) (CD.z k) r, spectralWeight prob (c n) t ∂(ν n)) +
        M2 n / (2 * δ) := by
    intro δ hδ
    filter_upwards [hcs, hloc, hc.eventually_ge_atTop c₁, hTW, hmomC, hν] with n hcn hl hc1n hTWn hm hν_n
    haveI := hl
    obtain ⟨meas, hνn, hcov⟩ := hν_n
    obtain ⟨hint, _⟩ := hm meas hcov
    have hint2 : IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeight prob (c n) t)
        (shrinkWc (c n) (CD.z k) r) (ν n) := by
      rw [hνn]; exact hint
    have hD := (hfacts hc1n hTWn).2.2.1
    obtain ⟨hpc1, hpc2, hpc3⟩ := window_integrable_pieces prob hcn.1 hcn.2 hr_pos hD hint2
    have hw_nn : ∀ t ∈ shrinkW (c n) (CD.z k) r, 0 ≤ spectralWeight prob (c n) t :=
      fun t ht => (spectralWeight_pos hcn.1 hcn.2 ht.1).le
    have key := amgm_set_integral (μ := ν n) (measurableSet_shrinkW _ _ _) (T := tStar n) hδ hw_nn
      hpc1 hpc3 hpc2
    have e : M2 n / (2 * δ) = 1 / (2 * δ) * M2 n := by ring
    rw [e]
    exact key
  have hM1_tend : Tendsto M1 atTop (𝓝 0) :=
    tendsto_zero_of_amgm (A := fun n => ∫ t in shrinkW (c n) (CD.z k) r,
      spectralWeight prob (c n) t ∂(ν n)) hA_tend hM2_tend hM1_nn hamgm
  let f : ℕ → ℝ := fun n => Qn n * M1 n + Q2 n * M2 n
  have hQ_nn : ∀ᶠ n in atTop, 0 ≤ Qn n := by
    filter_upwards [hc.eventually_ge_atTop c₁, hTW] with n hcn hTn
    exact (hfacts hcn hTn).2.2.2.2.2.1
  have hf_nn : ∀ᶠ n in atTop, 0 ≤ f n := by
    filter_upwards [hQ_nn, hM1_nn, hM2_nn] with n hq hm1 hm2
    exact add_nonneg (mul_nonneg hq hm1) (mul_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _)) hm2)
  have hf_le : ∀ᶠ n in atTop, f n ≤ 2 * Real.pi / xiStar * M1 n +
      C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (Qn n * Dn n) / (Dn n) ^ 2) := by
    filter_upwards [hQ_nn, hM1_nn, hM2_le, hc.eventually_ge_atTop c₂, hTW] with n hq hm1 hm2 hcn hTn
    have hqle : Qn n ≤ 2 * Real.pi / xiStar := hQle hcn hTn
    have hQ2 : 0 ≤ Q2 n := div_nonneg (Real.exp_pos _).le (sq_nonneg _)
    calc f n = Qn n * M1 n + Q2 n * M2 n := rfl
      _ ≤ 2 * Real.pi / xiStar * M1 n + Q2 n * (C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n)) :=
          add_le_add (mul_le_mul_of_nonneg_right hqle hm1)
            (mul_le_mul_of_nonneg_left hm2 hQ2)
      _ = 2 * Real.pi / xiStar * M1 n +
          C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (Qn n * Dn n) / (Dn n) ^ 2) := by
          simp only [Q2]; ring
  have hf_tend : Tendsto f atTop (𝓝 0) := by
    refine squeeze_zero' hf_nn hf_le ?_
    have h := (hM1_tend.const_mul (2 * Real.pi / xiStar)).add (hnear.const_mul C_kr)
    simpa using h
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |(ν n (shrinkW (c n) (CD.z k) r)).toReal *
          spectralWeight prob (c n) (tStar n) -
        ∫ t in shrinkW (c n) (CD.z k) r, spectralWeight prob (c n) t ∂(ν n)| ≤
        ε * (∫ t in shrinkW (c n) (CD.z k) r, spectralWeight prob (c n) t ∂(ν n)) +
          (ε + 1) * f n := by
    intro ε hε
    obtain ⟨c₀, hc₀, H⟩ := sw_diff_le_window_quad prob (M := |CD.z k| + r) (by positivity) hε
    filter_upwards [hc.eventually_ge_atTop (max c₀ c₁), hcs, hloc, hfin, hTW, hν, hTpos, hmomC]
      with n hcn hcs_n hl hfin_n hTW_n hν_n hTp hm_n
    haveI := hl
    obtain ⟨meas, hνn, hcov⟩ := hν_n
    obtain ⟨hint, _⟩ := hm_n meas hcov
    have hint2 : IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeight prob (c n) t)
        (shrinkWc (c n) (CD.z k) r) (ν n) := by
      rw [hνn]; exact hint
    have hc0 : c₀ ≤ c n := le_trans (le_max_left _ _) hcn
    have hc1 : c₁ ≤ c n := le_trans (le_max_right _ _) hcn
    obtain ⟨_, _, hDm, hQm, _, hQ0, hQT⟩ := hfacts hc1 hTW_n
    obtain ⟨hpc1, hpc2, hpc3⟩ := window_integrable_pieces prob hcs_n.1 hcs_n.2 hr_pos hDm hint2
    have hpt : ∀ t ∈ shrinkW (c n) (CD.z k) r,
        |spectralWeight prob (c n) (tStar n) - spectralWeight prob (c n) t| ≤
          (ε + (ε + 1) * (Qn n * |t - tStar n| + Q2 n * (t - tStar n) ^ 2)) *
            spectralWeight prob (c n) t := fun t ht =>
      H hc0 ht.1 hTp (abs_uAiry_le_of_mem ht) (abs_uAiry_le_of_mem hTW_n) (hDm t ht) hQ0
        (hQm t ht) hQT
    have hconst : (ν n (shrinkW (c n) (CD.z k) r)).toReal * spectralWeight prob (c n) (tStar n) =
        ∫ t in shrinkW (c n) (CD.z k) r, spectralWeight prob (c n) (tStar n) ∂(ν n) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def]
    have hdiff : (ν n (shrinkW (c n) (CD.z k) r)).toReal * spectralWeight prob (c n) (tStar n) -
        ∫ t in shrinkW (c n) (CD.z k) r, spectralWeight prob (c n) t ∂(ν n) =
        ∫ t in shrinkW (c n) (CD.z k) r,
          (spectralWeight prob (c n) (tStar n) - spectralWeight prob (c n) t) ∂(ν n) := by
      rw [hconst, integral_sub (integrableOn_const (hfin_n).ne) hpc1]
    have hgeq : (fun t => (ε + (ε + 1) * (Qn n * |t - tStar n| + Q2 n * (t - tStar n) ^ 2)) *
        spectralWeight prob (c n) t) = fun t => ε * spectralWeight prob (c n) t +
          ((ε + 1) * Qn n) * (|t - tStar n| * spectralWeight prob (c n) t) +
          ((ε + 1) * Q2 n) * ((t - tStar n) ^ 2 * spectralWeight prob (c n) t) :=
      funext fun t => by ring
    have hg_int : IntegrableOn (fun t => (ε + (ε + 1) * (Qn n * |t - tStar n| +
        Q2 n * (t - tStar n) ^ 2)) * spectralWeight prob (c n) t)
        (shrinkW (c n) (CD.z k) r) (ν n) := by
      rw [hgeq]
      exact (((hpc1.const_mul ε).add (hpc2.const_mul _))).add (hpc3.const_mul _)
    have hbound1 : |∫ t in shrinkW (c n) (CD.z k) r,
        (spectralWeight prob (c n) (tStar n) - spectralWeight prob (c n) t) ∂(ν n)| ≤
        ∫ t in shrinkW (c n) (CD.z k) r, (ε + (ε + 1) * (Qn n * |t - tStar n| +
          Q2 n * (t - tStar n) ^ 2)) * spectralWeight prob (c n) t ∂(ν n) := by
      have := norm_integral_le_of_norm_le hg_int
        ((ae_restrict_mem (measurableSet_shrinkW _ _ _)).mono fun t ht => by
          rw [Real.norm_eq_abs]
          exact hpt t ht)
      simpa only [Real.norm_eq_abs] using this
    have hsplit : ∫ t in shrinkW (c n) (CD.z k) r, (ε + (ε + 1) * (Qn n * |t - tStar n| +
          Q2 n * (t - tStar n) ^ 2)) * spectralWeight prob (c n) t ∂(ν n) =
        ε * (∫ t in shrinkW (c n) (CD.z k) r, spectralWeight prob (c n) t ∂(ν n)) +
          (ε + 1) * f n := by
      rw [hgeq, integral_add, integral_add, integral_const_mul, integral_const_mul,
        integral_const_mul]
      · simp only [f, Qn, Q2, M1, M2, Dn]
        ring
      all_goals first
        | exact hpc1.const_mul ε
        | exact hpc2.const_mul _
        | exact hpc3.const_mul _
        | exact (hpc1.const_mul ε).add (hpc2.const_mul _)
    rw [hdiff]
    calc |∫ t in shrinkW (c n) (CD.z k) r, (spectralWeight prob (c n) (tStar n) -
          spectralWeight prob (c n) t) ∂(ν n)|
        ≤ _ := hbound1
      _ = _ := hsplit
  have hmain := tendsto_of_ratio_bound_f
    (A := fun n => ∫ t in shrinkW (c n) (CD.z k) r, spectralWeight prob (c n) t ∂(ν n))
    (B := fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal *
      spectralWeight prob (c n) (tStar n))
    (f := f) hA_tend hf_tend hbound
  refine hmain.congr' (Eventually.of_forall fun n => ?_)
  unfold spectralWeight
  rw [mul_one_div]


/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_terminal_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_terminal_fixedWeight

/-- **`dsl:hb-near-raw` at a double node, with the cluster positions** (`k > m_0`, `z_k ∉ D.S`, fixed weight, every
strict level). The positions `t*_{k,n}` are those of `gt_hb_clusters_fixedWeight` (taken as an existential, not a
hypothesis). The rate hypothesis `hnear` is required for every sequence of double-zero positions `t*` of the
window, so it covers the clusters positions. -/
theorem gt_hb_near_raw_double_fixedWeight_nonS (prob : FixedWeightProblem) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hpow : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n) atTop (𝓝 0))
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (hnear : ∀ tStar : ℕ → ℝ, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) →
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsWeakExtremal prob (c n) (hbPrescribedSet s n)
          (constrainedThreshold prob (c n) (hbPrescribedSet s n)) gs →
        gs (tStar n) = 0 ∧
        analyticOrderNatAt (psiTilde prob (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2) →
      Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) (CD.z k) r *
        nearD (c n) (CD.z k) r (tStar n)) / (nearD (c n) (CD.z k) r (tStar n)) ^ 2) atTop (𝓝 0)) :
    ∃ tStar : ℕ → ℝ, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) ∧
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsWeakExtremal prob (c n) (hbPrescribedSet s n)
          (constrainedThreshold prob (c n) (hbPrescribedSet s n)) gs →
        gs (tStar n) = 0 ∧
        analyticOrderNatAt (psiTilde prob (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2) ∧
      Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
        (2 * Real.pi * prob.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
        atTop (𝓝 (CD.ω k)) := by
  obtain ⟨tS, hA, -, hC, -, -, -⟩ :=
    gt_hb_clusters_fixedWeight prob D hc hs K hK ha_lo ha_hi hb CD hCD
  have hzero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsWeakExtremal prob (c n) (hbPrescribedSet s n)
        (constrainedThreshold prob (c n) (hbPrescribedSet s n)) gs →
      gs (tS k n) = 0 ∧
      analyticOrderNatAt (psiTilde prob (c n) gs) (chartUT (c n) (tS k n) : ℂ) = 2 := by
    filter_upwards [hC] with n hn gs hgs
    have := hn gs hgs k
    rw [if_neg hkS] at this
    exact this
  have hend : Tendsto (fun n => uAiry (c n) (tS k n)) atTop (𝓝 (CD.z k)) := (hA k).1
  have hrate := hnear (fun n => tS k n) hend hzero
  have hlim := gt_hb_near_raw_double_fixedWeight prob D hc hs K hK ha_lo ha_hi hb CD hCD hη_nn hpow k hkS
    (tStar := fun n => tS k n) hend hzero hr_pos hr_a hr_b hr_sep ν hν hrate
  exact ⟨fun n => tS k n, hend, hzero, hlim⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_double_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_double_fixedWeight

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_double_fixedWeight_nonS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_double_fixedWeight_nonS

end FormalResearch.ModularBootstrap.Mixtures

