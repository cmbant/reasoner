module

public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassShrink
public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassConvex
public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassTools

/-!
# Near-raw masses: window and convexity lemmas (`dsl:hb-near-raw`, fixed weight)

Problem-independent helpers for the near-raw headlines of `HBRawMassNearTerminal` and `HBRawMassNear`:
the suprema `nearD`, `nearQ` over the fixed Airy window, the window spectral-weight comparisons, the
sup facts on the window, and the AM-GM / ratio limit lemmas used by the double-node proof.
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
    (he : Tendsto e atTop (𝓝 0)) (he_nn : ∀ᶠ n in atTop, 0 ≤ e n) (_hC : 0 ≤ C)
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
theorem sw_diff_le_window (C : CommonSource) {M : ℝ} (_hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ : ℝ, max (max 1 (24 * C.a₀)) (12 * C.a₀) ≤ c₀ ∧
      ∀ {c t T D q : ℝ}, c₀ ≤ c → 0 < t → 0 < T → |uAiry c t| ≤ M → |uAiry c T| ≤ M →
        |t - T| ≤ D → 0 ≤ q → Real.pi / Real.sqrt (3 * t / c) ≤ q →
        Real.pi / Real.sqrt (3 * T / c) ≤ q →
        |spectralWeightSrc C.src c T - spectralWeightSrc C.src c t| ≤
          (ε + (ε + 1) * ((Real.exp (q * D) - 1) / D) * |t - T|) * spectralWeightSrc C.src c t := by
  obtain ⟨c₀, hc₀, H⟩ := src_cardyV_mul_jAiry_window_ratio C (M := M) (min ε 1) (lt_min hε one_pos)
  refine ⟨c₀, hc₀, fun {c t T D q} hc ht hT hu hu0 hD hq0 hqt hqT => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le one_pos
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hc₀ hc))
  have hc12 : 12 * C.a₀ ≤ c := by
    exact le_trans (le_max_right _ _) (le_trans hc₀ hc)
  obtain ⟨hx, hx0, hratio, hE, _⟩ := H hc ht hT hu hu0
  have hqmin : Real.pi / min (Real.sqrt (3 * t / c)) (Real.sqrt (3 * T / c)) ≤ q := by
    rcases le_total (Real.sqrt (3 * t / c)) (Real.sqrt (3 * T / c)) with h | h
    · rw [min_eq_left h]; exact hqt
    · rw [min_eq_right h]; exact hqT
  have hEq : |c * (2 * Real.pi / 3) * (Real.sqrt (3 * t / c) - Real.sqrt (3 * T / c))| ≤ q * |t - T| :=
    hE.trans (mul_le_mul_of_nonneg_right hqmin (abs_nonneg _))
  have hX : spectralWeightSrc C.src c T / spectralWeightSrc C.src c t =
      (C.src.cardyV (c / 12) t * jAiry c t) / (C.src.cardyV (c / 12) T * jAiry c T) := by
    have hV : 0 < C.src.cardyV (c / 12) t := C.cardyV_pos_of hc12 ht
    have hV₀ : 0 < C.src.cardyV (c / 12) T := C.cardyV_pos_of hc12 hT
    have hJ : 0 < jAiry c t := jAiry_pos hc0 ht
    have hJ₀ : 0 < jAiry c T := jAiry_pos hc0 hT
    unfold spectralWeightSrc
    field_simp
  have hswt : 0 < spectralWeightSrc C.src c t := spectralWeightSrc_pos hc0 hc12 ht
  set E := c * (2 * Real.pi / 3) * (Real.sqrt (3 * t / c) - Real.sqrt (3 * T / c)) with hEdef
  set P := (C.src.cardyV (c / 12) t * jAiry c t) / (C.src.cardyV (c / 12) T * jAiry c T) with hPdef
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
  have hswT : spectralWeightSrc C.src c T = P * spectralWeightSrc C.src c t := by
    have := hX
    exact (div_eq_iff hswt.ne').mp this
  rw [hswT, show P * spectralWeightSrc C.src c t - spectralWeightSrc C.src c t =
    (P - 1) * spectralWeightSrc C.src c t by ring, abs_mul, abs_of_pos hswt]
  exact mul_le_mul_of_nonneg_right hPfin hswt.le

/-- **Quadratic window comparison** (second-order version of `sw_diff_le_window`): for `|t - T| ≤ D`,
`|w(T) - w(t)| ≤ (ε + (ε+1)(q|t-T| + (e^{qD}/D²)(t-T)²)) w(t)`, eventually in the charge. -/
theorem sw_diff_le_window_quad (C : CommonSource) {M : ℝ} (_hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ : ℝ, max (max 1 (24 * C.a₀)) (12 * C.a₀) ≤ c₀ ∧
      ∀ {c t T D q : ℝ}, c₀ ≤ c → 0 < t → 0 < T → |uAiry c t| ≤ M → |uAiry c T| ≤ M →
        |t - T| ≤ D → 0 ≤ q → Real.pi / Real.sqrt (3 * t / c) ≤ q →
        Real.pi / Real.sqrt (3 * T / c) ≤ q →
        |spectralWeightSrc C.src c T - spectralWeightSrc C.src c t| ≤
          (ε + (ε + 1) * (q * |t - T| + (Real.exp (q * D) / D ^ 2) * (t - T) ^ 2)) * spectralWeightSrc C.src c t := by
  obtain ⟨c₀, hc₀, H⟩ := src_cardyV_mul_jAiry_window_ratio C (M := M) (min ε 1) (lt_min hε one_pos)
  refine ⟨c₀, hc₀, fun {c t T D q} hc ht hT hu hu0 hD hq0 hqt hqT => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le one_pos
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hc₀ hc))
  have hc12 : 12 * C.a₀ ≤ c := by
    exact le_trans (le_max_right _ _) (le_trans hc₀ hc)
  obtain ⟨hx, hx0, hratio, hE, _⟩ := H hc ht hT hu hu0
  have hqmin : Real.pi / min (Real.sqrt (3 * t / c)) (Real.sqrt (3 * T / c)) ≤ q := by
    rcases le_total (Real.sqrt (3 * t / c)) (Real.sqrt (3 * T / c)) with h | h
    · rw [min_eq_left h]; exact hqt
    · rw [min_eq_right h]; exact hqT
  have hEq : |c * (2 * Real.pi / 3) * (Real.sqrt (3 * t / c) - Real.sqrt (3 * T / c))| ≤ q * |t - T| :=
    hE.trans (mul_le_mul_of_nonneg_right hqmin (abs_nonneg _))
  have hX : spectralWeightSrc C.src c T / spectralWeightSrc C.src c t =
      (C.src.cardyV (c / 12) t * jAiry c t) / (C.src.cardyV (c / 12) T * jAiry c T) := by
    have hV : 0 < C.src.cardyV (c / 12) t := C.cardyV_pos_of hc12 ht
    have hV₀ : 0 < C.src.cardyV (c / 12) T := C.cardyV_pos_of hc12 hT
    have hJ : 0 < jAiry c t := jAiry_pos hc0 ht
    have hJ₀ : 0 < jAiry c T := jAiry_pos hc0 hT
    unfold spectralWeightSrc
    field_simp
  have hswt : 0 < spectralWeightSrc C.src c t := spectralWeightSrc_pos hc0 hc12 ht
  set E := c * (2 * Real.pi / 3) * (Real.sqrt (3 * t / c) - Real.sqrt (3 * T / c)) with hEdef
  set P := (C.src.cardyV (c / 12) t * jAiry c t) / (C.src.cardyV (c / 12) T * jAiry c T) with hPdef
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
  have hswT : spectralWeightSrc C.src c T = P * spectralWeightSrc C.src c t := by
    have := hX
    exact (div_eq_iff hswt.ne').mp this
  rw [hswT, show P * spectralWeightSrc C.src c t - spectralWeightSrc C.src c t =
    (P - 1) * spectralWeightSrc C.src c t by ring, abs_mul, abs_of_pos hswt]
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
lemma hb_window_ae_lower {C : CommonSource} (D : ShellHBData) {c : ℕ → ℝ}
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ} {η : ℕ → ℝ} (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (k : ℝ) (r : ℝ)
    (hso : ∀ᶠ n in atTop, ∀ i : HbNodes (shellHBToHermiteBiehlerData D), s i n ∉ shrinkW (c n) k r) :
    ∀ᶠ n in atTop, ∀ᵐ t ∂(ν n), t ∈ shrinkW (c n) k r →
      constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n ≤ t := by
  filter_upwards [hν, hso] with n ⟨meas, hνn, hcov⟩ hso_n
  rw [← hνn] at hcov
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcov] with t ht hW
  have hm : t ∈ hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n) :=
    not_not.mp ht
  rcases hm with ⟨i, rfl⟩ | hm
  · exact absurd hW (hso_n i)
  · exact hm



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
lemma window_integrable_pieces (C : CommonSource) {c T z r Dn : ℝ} {ν : Measure ℝ}
    [IsLocallyFiniteMeasure (spectralMeasureSrc C.src c ν)] (hc0 : 0 < c)
    (hcs : 12 * C.a₀ ≤ c) (hr : 0 < r) (hD : ∀ t ∈ shrinkW c z r, |t - T| ≤ Dn)
    (hint2 : IntegrableOn (fun t => (t - T) ^ 2 * spectralWeightSrc C.src c t) (shrinkWc c z r) ν) :
    IntegrableOn (spectralWeightSrc C.src c) (shrinkW c z r) ν ∧
      IntegrableOn (fun t => |t - T| * spectralWeightSrc C.src c t) (shrinkW c z r) ν ∧
      IntegrableOn (fun t => (t - T) ^ 2 * spectralWeightSrc C.src c t) (shrinkW c z r) ν := by
  have hIsw := spectralWeight_integrableOn_shrinkW C (z := z) hc0 hcs ν hr
  refine ⟨hIsw, ?_, hint2.mono_set (shrinkW_subset_shrinkWc _ _ _)⟩
  refine Integrable.mono' (hIsw.const_mul Dn)
    (((by fun_prop : Measurable fun t : ℝ => |t - T|)).mul
      (measurable_spectralWeightSrc C.src c)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_shrinkW _ _ _)] with t ht
  have hsw : 0 ≤ spectralWeightSrc C.src c t := (spectralWeightSrc_pos hc0 hcs ht.1).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hsw)]
  exact mul_le_mul_of_nonneg_right (hD t ht) hsw
