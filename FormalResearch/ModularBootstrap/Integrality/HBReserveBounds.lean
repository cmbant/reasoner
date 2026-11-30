module

public import FormalResearch.ModularBootstrap.Integrality.HBReserveLower

/-!
# `int:hb-reserve`(a): the uniform lower reserve bound for general `m₀`

`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`)(a), at a general strict Hermite-Biehler datum
`D : ShellHBData` and `CommonSource` `C`, prescribed sites `F : HBSiteFamily D`, `B(c) = F.B C c`:
uniformly for `0 < η ≤ H(c)`, `H = o(c^{1/3})`, every nonzero test `g` nonnegative at the prescribed sites and on
`[B(c) - η, ∞)` satisfies `∫_0^∞ g V ≥ (1 - ε) κ_N^res c^{-1/3} η M[g]`.

* `hb_uniform_core`: tests with small vacuum slack satisfy both the slope bound and `P/M → p_N`, uniformly.
* `int_hb_reserve_lower`: (a).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.ModularBootstrap.Mixtures ConcreteBootstrap FixedWeightTip FixedWeightBand
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.TwoLevel
  FormalResearch.ModularBootstrap.Rigidity

/-- `c^{-1/3} H(c) → 0` for `H = o(c^{1/3})`. -/
lemma tendsto_neg_third_mul_H {H : ℝ → ℝ} (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    Tendsto (fun c : ℝ => c ^ (-(1 / 3 : ℝ)) * H c) atTop (𝓝 0) := by
  have hHo_ratio : Tendsto (fun c : ℝ => ‖H c / c ^ ((1 : ℝ) / 3)‖) atTop (𝓝 0) := by
    rw [Asymptotics.isLittleO_iff_tendsto' ?_] at hHo
    · simpa only [norm_zero, Function.comp_apply] using hHo.norm
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hcn hzero
      exact absurd hzero (Real.rpow_pos_of_pos hcn _).ne'
  refine (squeeze_zero_norm' ?_ hHo_ratio)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hcn
  have hp : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hcn _
  rw [Real.rpow_neg hcn.le, one_div, ← one_div, one_div_mul_eq_div, norm_div, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (show 0 < c ^ (3⁻¹ : ℝ) from by simpa only [one_div] using hp)]


/-- `H = o(c^{1/3})` gives `H c ≤ ε c^{1/3}` eventually. -/
lemma eventually_H_le {H : ℝ → ℝ} (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ c : ℝ in atTop, H c ≤ ε * c ^ ((1 : ℝ) / 3) := by
  filter_upwards [hHo.def hε, eventually_gt_atTop (0 : ℝ)] with c hc hc0
  have hp : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at hc
  exact (le_abs_self _).trans hc

/-- The uniform conclusion of the lower core at charge `c`: for tests with vacuum slack at most `s₀ M`. -/
def HBUniform (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) (H : ℝ → ℝ) (ε s₀ c : ℝ) :
    Prop :=
  ∀ η : ℝ, 0 < η → η ≤ H c → ∀ g : ℝ → ℝ, TestClass C.src (c / 12) g → 0 < C.src.cardyNorm (c / 12) g →
    (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) → (∀ t, F.B C c - η ≤ t → 0 ≤ g t) →
    (∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t) ≤ s₀ * C.src.cardyNorm (c / 12) g →
    (1 - ε) * hbKappa D * c ^ (-(1 / 3 : ℝ)) * η ≤
        (C.src.cardyNorm (c / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t ∧
      |(C.src.cardyNorm (c / 12) g)⁻¹ * (∫ t in Ioi (F.B C c - η), g t * C.src.cardyV (c / 12) t) -
        hbPN D| ≤ ε

/-- **Uniform core** (`int:hb-reserve`(a),(b)): there is a slack bound `s₀ > 0` such that, for all large `c`,
all `0 < η ≤ H(c)` and all normalised-slack tests nonnegative at the sites and on `[B - η, ∞)`, both the
slope bound `I/M ≥ (1-ε) κ c^{-1/3} η` and `P/M ≈ p_N` hold. -/
theorem hb_uniform_core (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {H : ℝ → ℝ}
    (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ᶠ c : ℝ in atTop, HBUniform C D F H ε s₀ c := by
  by_contra hne
  push Not at hne
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  have hex : ∀ k : ℕ, ∃ c : ℝ, (k : ℝ) ≤ c ∧ HBGood C D F c ∧
      ¬ HBUniform C D F H ε (1 / ((k : ℝ) + 1)) c := by
    intro k
    have h1 := hne (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨c, hc1, hc2, hc3⟩ := (h1.and_eventually ((hbGood_eventually C D F).and
      (eventually_ge_atTop (k : ℝ)))).exists
    exact ⟨c, hc3, hc2, hc1⟩
  choose c hck hgood hviol using hex
  have hc : Tendsto c atTop atTop :=
    tendsto_atTop_mono hck tendsto_natCast_atTop_atTop
  have hcpos : ∀ n, 0 < c n := fun n => (hgood n).1
  have hviol' : ∀ k, ∃ η : ℝ, 0 < η ∧ η ≤ H (c k) ∧ ∃ g : ℝ → ℝ, TestClass C.src (c k / 12) g ∧
      0 < C.src.cardyNorm (c k / 12) g ∧ (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s (c k) z)) ∧
      (∀ t, F.B C (c k) - η ≤ t → 0 ≤ g t) ∧
      (∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c k / 12) t) ≤
        1 / ((k : ℝ) + 1) * C.src.cardyNorm (c k / 12) g ∧
      ¬ ((1 - ε) * hbKappa D * c k ^ (-(1 / 3 : ℝ)) * η ≤
          (C.src.cardyNorm (c k / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c k / 12) t ∧
        |(C.src.cardyNorm (c k / 12) g)⁻¹ *
          (∫ t in Ioi (F.B C (c k) - η), g t * C.src.cardyV (c k / 12) t) - hbPN D| ≤ ε) := by
    intro k
    have := hviol k
    unfold HBUniform at this
    simp only [not_forall] at this
    obtain ⟨η, h0, h1, g, h2, h3, h4, h5, h6, h7⟩ := this
    exact ⟨η, h0, h1, g, h2, h3, h4, h5, h6, h7⟩
  choose η hη0 hηH g hg hM hsites hge hI hnot using hviol'
  set s : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hs
  have hs0 : ∀ n, 0 ≤ s n := fun n => by simp only [hs]; positivity
  have hsT : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hηo : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, η n ≤ ε' * (c n) ^ ((1 : ℝ) / 3) := fun ε' hε' => by
    filter_upwards [hc.eventually (eventually_H_le hHo hε')] with n hn
    exact (hηH n).trans hn
  have hsf : ∀ n, C.src.IsSlackFeasible (c n / 12) (F.B C (c n) - η n) (s n) (g n) := fun n =>
    ⟨hg n, hM n, hI n, fun t ht => hge n t ht⟩
  have h1 := hb_core_lower C D F hc hgood hη0 hηo hsT hs0 hsf hsites hε0 hε1
  -- the `P`-limit
  set T : ℕ → ℝ := fun n => F.B C (c n) - η n with hT
  have hTB : ∀ n, T n ≤ F.B C (c n) := fun n => by simp only [hT]; linarith [hη0 n]
  have hup := hb_hup C D F hc hTB
  have hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop, (T n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤ S_hi :=
    ⟨-cStar * D.tm + 1, hup 1 one_pos⟩
  have hnodes : ∀ i : HbNodes (shellHBToHermiteBiehlerData D),
      Tendsto (fun n => uAiry (c n) (F.s (c n) i.1)) atTop (𝓝 i.1) :=
    fun i => hb_nodes_tendsto D F hc hcpos i.2.1 i.2.2
  have hgn : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ᶠ n in atTop, 0 ≤ g n (F.s (c n) i.1) :=
    fun i => Eventually.of_forall fun n => hsites n i.1 i.2.1 i.2.2
  have h2 := hb_P_limit C Q D (T := T) (g := g) hc hsT (Eventually.of_forall hs0)
    (Eventually.of_forall hsf) hS hnodes hgn hup
  have h2' : ∀ᶠ n in atTop, |(C.src.cardyNorm (c n / 12) (g n))⁻¹ *
      (∫ t in Ioi (F.B C (c n) - η n), g n t * C.src.cardyV (c n / 12) t) - hbPN D| ≤ ε := by
    filter_upwards [h2.eventually (Metric.closedBall_mem_nhds (hbPN D) hε0)] with n hn
    simpa [Real.dist_eq] using hn
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2').exists
  exact hnot n ⟨hn1, hn2⟩

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_uniform_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_uniform_core

/-- Real-number step of (b): slope bound and `P/M ≈ p_N` give `I ≥ (1-ε)(κ/p_N) x P`. -/
lemma hb_b_alg {ε εU pN κ x M I P : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hpN : 0 < pN)
    (hεU : εU = ε * pN / (2 * (1 + pN))) (hκ : 0 < κ) (hx : 0 ≤ x) (hM : 0 < M)
    (hA : (1 - εU) * κ * x ≤ M⁻¹ * I) (hB : |M⁻¹ * P - pN| ≤ εU) :
    (1 - ε) * (κ / pN) * x * P ≤ I := by
  have hεU0 : 0 < εU := by rw [hεU]; positivity
  have hεU1 : εU * (1 + pN) = ε * pN / 2 := by rw [hεU]; field_simp
  have hεUl : εU < 1 := by nlinarith
  have hI : (1 - εU) * κ * x * M ≤ I := by
    have := (le_inv_mul_iff₀ hM).1 hA
    linarith
  have hPle : P ≤ M * (pN + εU) := by
    have h := (abs_le.1 hB).2
    have : M⁻¹ * P ≤ pN + εU := by linarith
    rw [inv_mul_le_iff₀ hM] at this
    linarith
  have hκx : 0 ≤ κ * x := by positivity
  have h1 : (1 - ε) * (κ / pN) * x * P ≤ (1 - ε) * (κ / pN) * x * (M * (pN + εU)) := by
    apply mul_le_mul_of_nonneg_left hPle
    have : 0 ≤ (κ / pN) * x := by positivity
    nlinarith
  refine h1.trans (le_trans ?_ hI)
  have : (1 - ε) * (κ / pN) * x * (M * (pN + εU)) =
      κ * x * M * ((1 - ε) * (pN + εU) / pN) := by field_simp
  rw [this]
  have h2 : (1 - ε) * (pN + εU) / pN ≤ 1 - εU := by
    rw [div_le_iff₀ hpN]
    nlinarith [mul_pos hε0 hεU0]
  have h3 : 0 ≤ κ * x * M := by positivity
  calc κ * x * M * ((1 - ε) * (pN + εU) / pN) ≤ κ * x * M * (1 - εU) := mul_le_mul_of_nonneg_left h2 h3
    _ = (1 - εU) * κ * x * M := by ring

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_b_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_b_alg

/-- **Lower reserve, part (a)** (`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`)(a); source `CommonSource`
`C`, strict Hermite-Biehler datum `D`, prescribed sites `F.s`, `B(c) = F.B C c`): for `ε ∈ (0,1)` and
`H = o(c^{1/3})`, for all large `c`, every `0 < η ≤ H c` and every nonzero test `g` nonnegative at the prescribed
sites and on `[B(c) - η, ∞)`, `(1-ε) κ_N^res c^{-1/3} η M[g] ≤ ∫_0^∞ g V` (here `κ_N^res = hbKappa D`). -/
theorem int_hb_reserve_lower (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {H : ℝ → ℝ}
    (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∀ g : ℝ → ℝ, TestClass C.src (c / 12) g →
      (∃ t ≥ 0, g t ≠ 0) → (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) →
      (∀ t, F.B C c - η ≤ t → 0 ≤ g t) →
      (1 - ε) * hbKappa D * c ^ (-(1 / 3 : ℝ)) * η * C.src.cardyNorm (c / 12) g ≤
        ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t := by
  obtain ⟨s₀, hs₀, hev⟩ := hb_uniform_core C D F hHo hε0 hε1
  have hκ := hbKappa_pos D
  filter_upwards [hev, eventually_ge_atTop (12 * C.a₀), eventually_gt_atTop (0 : ℝ),
    (tendsto_neg_third_mul_H hHo).eventually (ge_mem_nhds (show 0 < s₀ / hbKappa D by positivity))]
    with c hcore hc12 hc0 hsmall η hη hηH g hg hne hsites hge
  have hM : 0 < C.src.cardyNorm (c / 12) g :=
    cardyNorm_pos_of_nonzero_src C (by linarith) hg hne
  have hx : c ^ (-(1 / 3 : ℝ)) * η ≤ c ^ (-(1 / 3 : ℝ)) * H c :=
    mul_le_mul_of_nonneg_left hηH (Real.rpow_nonneg hc0.le _)
  by_cases hI : (∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t) ≤ s₀ * C.src.cardyNorm (c / 12) g
  · have := (hcore η hη hηH g hg hM hsites hge hI).1
    have h := (le_inv_mul_iff₀ hM).1 this
    calc _ = C.src.cardyNorm (c / 12) g * ((1 - ε) * hbKappa D * c ^ (-(1 / 3 : ℝ)) * η) := by ring
      _ ≤ _ := h
  · push Not at hI
    refine le_trans ?_ hI.le
    have h1 : hbKappa D * (c ^ (-(1 / 3 : ℝ)) * η) ≤ s₀ := by
      have := (le_div_iff₀ hκ).1 (hx.trans hsmall)
      linarith
    have h2 : (1 - ε) * hbKappa D * c ^ (-(1 / 3 : ℝ)) * η ≤ s₀ := by
      have : (1 - ε) * hbKappa D * c ^ (-(1 / 3 : ℝ)) * η =
          (1 - ε) * (hbKappa D * (c ^ (-(1 / 3 : ℝ)) * η)) := by ring
      rw [this]
      nlinarith [h1]
    exact mul_le_mul_of_nonneg_right h2 hM.le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_lower

end FormalResearch.ModularBootstrap.Integrality
