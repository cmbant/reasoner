module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Final
public import FormalResearch.ModularBootstrap.Upper.Comb.Riesz
public import FormalResearch.ModularBootstrap.Upper.Design.PerturbP

/-!
# FIVE-U package E9, part 5: the comb on the real axis below the tip

Real-axis facts for `f_x(y) = log |T_y(x)|` (`realLogT x y`, Paper I): `f_x ≤ 0`, increasing on `(x, ∞)`, Lipschitz
(`2/d`) on `[x + d, ∞)`.  Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE9

lemma realLogT_nonpos {x : ℝ} (y : ℝ) : realLogT x y ≤ 0 := by
  unfold realLogT
  have h1 : ‖blaschkeT (y : ℂ) (x : ℂ)‖ ≤ 1 := norm_blaschkeT_real_le_one y (by simp)
  exact Real.log_nonpos (norm_nonneg _) h1

lemma realLogT_strictMonoOn {x : ℝ} (hx : 0 ≤ x) : StrictMonoOn (fun y => realLogT x y) (Ioi x) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi x) ?_ ?_
  · intro y hy
    have hy' : x < y := hy
    exact (realLogT_hasDerivAt hx (hx.trans hy'.le) hy'.ne').1.continuousAt.continuousWithinAt
  · intro y hy
    have hy' : x < y := by simpa using hy
    have h := realLogT_hasDerivAt hx (hx.trans hy'.le) hy'.ne'
    rw [h.1.deriv]
    exact ((realLogT_deriv_bounds hx (hx.trans hy'.le) hy'.ne').2.2 hy').1

lemma realLogT_lipschitz {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) {y y' : ℝ} (hy : x + d ≤ y) (hy' : x + d ≤ y') :
    |realLogT x y - realLogT x y'| ≤ 2 / d * |y - y'| := by
  obtain ⟨_C, _hC, hb, _hb2⟩ := combH_bounds
  have hseg : ∀ t ∈ uIcc y y', x + d ≤ t := fun t ht => by
    rcases Set.mem_uIcc.mp ht with h | h
    · exact hy.trans h.1
    · exact hy'.trans h.1
  have hder : ∀ t ∈ uIcc y y', HasDerivWithinAt (fun s => realLogT x s) (realLogTDeriv x t) (uIcc y y') t := by
    intro t ht
    have ht' := hseg t ht
    exact (realLogT_hasDerivAt hx (by linarith) (by linarith : t ≠ x)).1.hasDerivWithinAt
  have hbd : ∀ t ∈ uIcc y y', ‖realLogTDeriv x t‖ ≤ 2 / d := by
    intro t ht
    have ht' := hseg t ht
    have htx : ¬ t < x := by intro h; linarith
    have h1 := hb (t - x) (by linarith)
    have h2 := hb (x + t) (by linarith)
    unfold realLogTDeriv
    simp only [htx, ↓reduceIte]
    rw [Real.norm_eq_abs, abs_of_pos (add_pos h1.1 h2.1)]
    have e1 : (t - x)⁻¹ ≤ 1 / d := by rw [one_div]; exact inv_anti₀ hd (by linarith)
    have e2 : (x + t)⁻¹ ≤ 1 / d := by rw [one_div]; exact inv_anti₀ hd (by linarith)
    have := h1.2.1; have := h2.2.1
    calc _ ≤ 1 / d + 1 / d := by linarith
      _ = 2 / d := by ring
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => realLogT x s)
    (f' := fun t => realLogTDeriv x t) (C := 2 / d) hder hbd (convex_uIcc y y')
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [abs_sub_comm, abs_sub_comm y]
  simpa [Real.norm_eq_abs] using key

/-- Shift of an integrable function on `Ioi s` to `Ioi 0`. -/
lemma integrableOn_Ioi_shift (f : ℝ → ℝ) (s : ℝ) (h : IntegrableOn f (Ioi s)) :
    IntegrableOn (fun t => f (t + s)) (Ioi 0) := by
  have hmp := measurePreserving_add_right volume s
  have := (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight s) (s := Ioi s)).mpr h
  simpa [Function.comp_def] using this

lemma integral_Ioi_shift (f : ℝ → ℝ) (s : ℝ) : ∫ t in Ioi 0, f (t + s) = ∫ a in Ioi s, f a := by
  have hmp := measurePreserving_add_right volume s
  have := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight s) f (Ioi s)
  simpa using this

/-- `χ^sh_a ≤ χ_{a + M}` with `M` absolute (`|δφ_δ| ≤ C_0`). -/
lemma chiSh_le_chiQuantile : ∃ M : ℝ, 0 ≤ M ∧ ∀ (P : CutoffParams) {c a : ℝ}, 0 < c → 1 ≤ a →
    chiSh P c a ≤ chiQuantile c (a + M) := by
  obtain ⟨C0, hC0, hd⟩ := UpperE1.dphi_abs_le_all
  refine ⟨C0 / (2 * π), by positivity, fun P c a hc ha => ?_⟩
  have hM0 : 0 ≤ C0 / (2 * π) := by positivity
  have hq : 1 / 4 ≤ a + C0 / (2 * π) := by linarith
  obtain ⟨hxq, hN⟩ := chiQuantile_spec hc hq
  have h1 := hd (delta P c) _ hxq
  have h2 : -(C0 / (2 * π)) ≤ OuterStrip.dphi (delta P c) (chiQuantile c (a + C0 / (2 * π))) / (2 * π) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (abs_le.mp h1).1 (by positivity)
  unfold chiSh
  refine csInf_le ⟨xiStar, fun x hx => hx.1⟩ ⟨hxq, ?_⟩
  unfold Mc
  linarith

/-- `a ↦ f_x(χ_a)` is increasing on `[1/4, ∞)` for `x < ξ_*`. -/
lemma realLogT_quantile_mono {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hxξ : x < xiStar) {a b : ℝ}
    (ha : 1 / 4 ≤ a) (hab : a ≤ b) :
    realLogT x (chiQuantile c a) ≤ realLogT x (chiQuantile c b) := by
  have h1 := (chiQuantile_spec hc ha).1
  have h2 := (chiQuantile_spec hc (ha.trans hab)).1
  exact (realLogT_strictMonoOn hx).monotoneOn (show chiQuantile c a ∈ Ioi x from lt_of_lt_of_le hxξ h1)
    (show chiQuantile c b ∈ Ioi x from lt_of_lt_of_le hxξ h2) (chiQuantile_mono_le hc ha hab)

/-- The sum-integral comparison along the quantiles: `∑_n f_x(χ_{n+s}) ≤ ∫_s^∞ f_x(χ_a) da`. -/
lemma sum_realLogT_quantile_le {c x s : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hxξ : x < xiStar) (hs : 1 / 4 ≤ s) :
    Summable (fun n : ℕ => realLogT x (chiQuantile c ((n : ℝ) + s))) ∧
    ∑' n : ℕ, realLogT x (chiQuantile c ((n : ℝ) + s)) ≤ ∫ a in Ioi s, realLogT x (chiQuantile c a) := by
  obtain ⟨-, hint, -⟩ := riesz_real_identities hc hx 1 le_rfl
  set φ : ℝ → ℝ := fun a => realLogT x (chiQuantile c a) with hφ
  set g : ℝ → ℝ := fun t => -φ (t + s) with hg
  have hanti : AntitoneOn g (Ici 0) := by
    intro t ht t' ht' htt'
    have ht0 : (0 : ℝ) ≤ t := ht
    exact neg_le_neg (realLogT_quantile_mono hc hx hxξ (by linarith) (by linarith))
  have hint' : IntegrableOn g (Ioi 0) :=
    (integrableOn_Ioi_shift φ s (hint.mono_set (Ioi_subset_Ioi hs))).neg
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t _ => neg_nonneg.mpr (realLogT_nonpos _)
  have hsum := hanti.summable_of_integrableOn_Ioi_zero hint' hnonneg
  have hle := hanti.integral_le_tsum hsum hnonneg
  have hsum' : Summable (fun n : ℕ => φ ((n : ℝ) + s)) := by
    have := hsum.neg
    simpa [hg] using this
  refine ⟨hsum', ?_⟩
  have e1 : ∫ t in Ioi (0 : ℝ), g t = -∫ a in Ioi s, φ a := by
    simp only [hg]
    rw [integral_neg, integral_Ioi_shift φ s]
  have e2 : ∑' n : ℕ, g (n : ℝ) = -∑' n : ℕ, φ ((n : ℝ) + s) := by
    simp only [hg]
    rw [tsum_neg]
  rw [e1, e2] at hle
  linarith

lemma tanh_mono' {a b : ℝ} (h : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_le_div_iff₀ (Real.cosh_pos a) (Real.cosh_pos b)]
  have h1 := Real.sinh_sub a b
  have h2 : Real.sinh (a - b) ≤ 0 := Real.sinh_nonpos_iff.mpr (by linarith)
  linarith [mul_comm (Real.cosh a) (Real.sinh b)]

lemma tanh_pos' {a : ℝ} (h : 0 < a) : 0 < Real.tanh a := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr h) (Real.cosh_pos a)

/-- The uniform lower bound `f_x(y) ≥ log tanh(π r/2) + log tanh(π ξ_*/2)` for `0 ≤ x`, `x + r ≤ y`, `ξ_* ≤ y`. -/
lemma realLogT_ge {x y r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hxy : x + r ≤ y) (hy : xiStar ≤ y) :
    Real.log (Real.tanh (π * r / 2)) + Real.log (Real.tanh (π * xiStar / 2)) ≤ realLogT x y := by
  have hpi := Real.pi_pos
  have hξ := xiStar_pos
  unfold realLogT
  rw [norm_blaschkeT_ofReal]
  have e1 : Real.tanh (π * (x - y) / 2) = -Real.tanh (π * (y - x) / 2) := by
    rw [← Real.tanh_neg]; congr 1; ring
  have p1 : 0 < Real.tanh (π * (y - x) / 2) := tanh_pos' (by nlinarith)
  have p2 : 0 < Real.tanh (π * (x + y) / 2) := tanh_pos' (by nlinarith)
  have q1 : Real.tanh (π * r / 2) ≤ Real.tanh (π * (y - x) / 2) := tanh_mono' (by nlinarith)
  have q2 : Real.tanh (π * xiStar / 2) ≤ Real.tanh (π * (x + y) / 2) := tanh_mono' (by nlinarith)
  have p0 : 0 < Real.tanh (π * r / 2) := tanh_pos' (by positivity)
  have p3 : 0 < Real.tanh (π * xiStar / 2) := tanh_pos' (by positivity)
  rw [e1, neg_mul, abs_neg, abs_of_pos (mul_pos p1 p2), Real.log_mul p1.ne' p2.ne']
  exact add_le_add (Real.log_le_log p0 q1) (Real.log_le_log p3 q2)

/-- A convergent product with `‖f_j‖ ≤ e^{a_j}` has norm `≤ e^{∑ a_j}`. -/
lemma norm_hasProd_le {f : ℕ → ℂ} {p : ℂ} (hf : HasProd f p) {a : ℕ → ℝ} (ha : Summable a)
    (h : ∀ j, ‖f j‖ ≤ Real.exp (a j)) : ‖p‖ ≤ Real.exp (∑' j, a j) := by
  have h1 : Tendsto (fun n : ℕ => ‖∏ j ∈ Finset.range n, f j‖) atTop (𝓝 ‖p‖) :=
    (hf.tendsto_prod_nat).norm
  have h2 : Tendsto (fun n : ℕ => Real.exp (∑ j ∈ Finset.range n, a j)) atTop (𝓝 (Real.exp (∑' j, a j))) :=
    (Real.continuous_exp.tendsto _).comp ha.hasSum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun n => ?_)
  show ‖∏ j ∈ Finset.range n, f j‖ ≤ Real.exp (∑ j ∈ Finset.range n, a j)
  rw [norm_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg (f j)) (fun j _ => h j)

/-- The tail integral bound: `2 ∫_{s_0}^∞ f_x(χ_a) da ≤ c U(x) + 2 Λ (s_0 - 1/4)`, `Λ = -(log tanh(π r/2) + log tanh(π ξ_*/2))`. -/
lemma two_integral_tail_le {c x r s0 : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hr : 0 < r) (hxr : x + r ≤ xiStar)
    (hs0 : 1 / 4 ≤ s0) :
    2 * ∫ a in Ioi s0, realLogT x (chiQuantile c a) ≤ c * majorantReal x +
      2 * (-(Real.log (Real.tanh (π * r / 2)) + Real.log (Real.tanh (π * xiStar / 2)))) * (s0 - 1 / 4) := by
  obtain ⟨-, hint, h3, -⟩ := riesz_real_identities hc hx 1 le_rfl
  set φ : ℝ → ℝ := fun a => realLogT x (chiQuantile c a) with hφ
  set Λ : ℝ := -(Real.log (Real.tanh (π * r / 2)) + Real.log (Real.tanh (π * xiStar / 2))) with hΛ
  have hsplit : ∫ a in Ioi (1 / 4 : ℝ), φ a = (∫ a in Ioc (1 / 4 : ℝ) s0, φ a) + ∫ a in Ioi s0, φ a := by
    rw [← Ioc_union_Ioi_eq_Ioi hs0]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hs0))
  have hlow : ∀ a ∈ Ioc (1 / 4 : ℝ) s0, -Λ ≤ φ a := by
    intro a ha
    have hq := (chiQuantile_spec hc ha.1.le).1
    have := realLogT_ge hx hr (show x + r ≤ chiQuantile c a by linarith) hq
    simp only [hφ, hΛ]
    linarith
  have hI : ∫ a in Ioc (1 / 4 : ℝ) s0, (-Λ) ≤ ∫ a in Ioc (1 / 4 : ℝ) s0, φ a :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc hlow
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hs0, smul_eq_mul] at hI
  have h3' : 2 * ∫ a in Ioi (1 / 4 : ℝ), φ a = c * majorantReal x := h3
  linarith

/-- **The pair product on the real axis** (abstract form): sites `s_j` at distance `≥ r/2` from `x`, reference sites `sh_j`
with `ξ_* ≤ sh_j ≤ χ_{j + s_0}`, widths `e_j ≤ 1/8`; if `∑ |s_j - sh_j| ≤ T` and `∑ e_j² e^{-π|s_j - x|} ≤ W` then
`‖∏ pairT‖ ≤ exp(c U(x) + 2 Λ (s_0 - 1/4) + (8/r) T + C_d W)`. -/
lemma pair_real_core {r : ℝ} (hr : 0 < r) : ∃ Cd : ℝ, 0 < Cd ∧ ∀ {c x s0 T W : ℝ} {s e sh : ℕ → ℝ} {p : ℂ},
    0 < c → 0 ≤ x → x + r ≤ xiStar → 1 / 4 ≤ s0 →
    (∀ j, xiStar ≤ sh j) → (∀ j, sh j ≤ chiQuantile c ((j : ℝ) + s0)) → (∀ j, x + r / 2 ≤ s j) →
    (∀ j, 0 ≤ e j ∧ e j ≤ 1 / 8) →
    Summable (fun j => |s j - sh j|) → ∑' j, |s j - sh j| ≤ T →
    Summable (fun j => e j ^ 2 * Real.exp (-(π * |s j - x|))) → ∑' j, e j ^ 2 * Real.exp (-(π * |s j - x|)) ≤ W →
    HasProd (fun j => pairT (s j) (e j) (x : ℂ)) p →
    ‖p‖ ≤ Real.exp (c * majorantReal x +
      2 * (-(Real.log (Real.tanh (π * r / 2)) + Real.log (Real.tanh (π * xiStar / 2)))) * (s0 - 1 / 4) +
      8 / r * T + Cd * W) := by
  have hpi := Real.pi_pos
  obtain ⟨Cd, hCd, hdet⟩ := deltaDetune_le_of_dist_ge (show 0 < r / 2 by positivity)
  refine ⟨Cd, hCd, fun {c x s0 T W s e sh p} hc hx hxr hs0 hsh hshq hs he hτ hT hw hW hp => ?_⟩
  obtain ⟨hφs, hφle⟩ := sum_realLogT_quantile_le hc hx (lt_of_lt_of_le (by linarith) hxr) hs0
  have hxξ : x < xiStar := by linarith
  set a : ℕ → ℝ := fun j => 2 * realLogT x (chiQuantile c ((j : ℝ) + s0)) + 8 / r * |s j - sh j| +
    Cd * (e j ^ 2 * Real.exp (-(π * |s j - x|))) with ha
  have hsa : Summable a :=
    ((hφs.mul_left 2).add (hτ.mul_left (8 / r))).add (hw.mul_left Cd)
  have hterm : ∀ j, ‖pairT (s j) (e j) (x : ℂ)‖ ≤ Real.exp (a j) := by
    intro j
    have hsj : x + r / 2 ≤ s j := hs j
    have hs0j : 0 ≤ s j := by linarith
    have hne : x ≠ s j := by intro h; linarith
    obtain ⟨he0, he1⟩ := he j
    have hq := blaschkePairQ_pos hs0j hx hne he0 (by linarith)
    have hlog := log_blaschkePairQ hs0j hx hne he0 (by linarith)
    have hδ := hdet hs0j hx (by rw [abs_of_neg (by linarith)]; linarith) he0 he1
    have hshj : x + r / 2 ≤ sh j := by linarith [hsh j]
    have hlip := realLogT_lipschitz (d := r / 2) hx (by positivity) hsj hshj
    have hmono : realLogT x (sh j) ≤ realLogT x (chiQuantile c ((j : ℝ) + s0)) :=
      (realLogT_strictMonoOn hx).monotoneOn (show sh j ∈ Ioi x by simp only [mem_Ioi]; linarith [hsh j])
        (show chiQuantile c ((j : ℝ) + s0) ∈ Ioi x by simp only [mem_Ioi]; linarith [hsh j, hshq j]) (hshq j)
    have hlip' : realLogT x (s j) ≤ realLogT x (sh j) + 4 / r * |s j - sh j| := by
      have := (abs_le.mp hlip).2
      have e4 : 2 / (r / 2) = 4 / r := by field_simp; ring
      rw [e4] at this
      linarith
    have habs : |x - s j| = |s j - x| := abs_sub_comm _ _
    have hδ' : deltaDetune (s j) (e j) x ≤ Cd * (e j ^ 2 * Real.exp (-(π * |s j - x|))) := by
      rw [habs] at hδ
      calc _ ≤ _ := hδ
        _ = _ := by ring_nf
    have hq_eq : ‖pairT (s j) (e j) (x : ℂ)‖ = blaschkePairQ (s j) (e j) x := rfl
    rw [hq_eq, ← Real.exp_log hq]
    refine Real.exp_le_exp.mpr ?_
    rw [hlog]
    simp only [ha]
    have e8 : 8 / r * |s j - sh j| = 2 * (4 / r * |s j - sh j|) := by ring
    linarith
  have hnorm := norm_hasProd_le hp hsa hterm
  refine hnorm.trans (Real.exp_le_exp.mpr ?_)
  have hsum_a : ∑' j, a j = 2 * ∑' j : ℕ, realLogT x (chiQuantile c ((j : ℝ) + s0)) +
      8 / r * ∑' j, |s j - sh j| + Cd * ∑' j, e j ^ 2 * Real.exp (-(π * |s j - x|)) := by
    simp only [ha]
    rw [((hφs.mul_left 2).add (hτ.mul_left (8 / r))).tsum_add (hw.mul_left Cd),
      (hφs.mul_left 2).tsum_add (hτ.mul_left (8 / r)), tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have htail := two_integral_tail_le hc hx hr hxr hs0
  have hr0 : 0 ≤ 8 / r := by positivity
  have h1 := mul_le_mul_of_nonneg_left hT hr0
  have h2 := mul_le_mul_of_nonneg_left hW hCd.le
  rw [hsum_a]
  linarith

/-- **The comb on the real axis below the tip**: for `0 < x ≤ ξ_* - r`, `‖B_D(x)‖ ≤ exp(c U(x) + A + B C_e)`,
`U = majorantReal` (Lemma G), where `C_e` is the constant of the `E1` site-shift sum and pair widths. -/
theorem norm_BD_real_le {rs : ℝ} (hrs : 0 < rs) (P0 : CutoffParams) : ∃ A B : ℝ, 0 ≤ B ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ Ce : ℝ, 0 ≤ Ce → ∀ P : UpperParams, P.toCutoffParams = P0 → P0.ν0 ≤ kTip / 10 →
    ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ,
    |chi1 P0 c d - chiSh P0 c 1| + ∑ k ∈ Finset.Icc 2 (2 * Nsplit P0 c),
        |chiTilde P0 c (k : ℝ) - chiSh P0 c (k : ℝ)| ≤ Ce * lam c →
    (∀ k : ℕ, 2 ≤ k → eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8 ∧
      epsPrime P c k ≤ Ce * lam c) →
    Summable (fun j : ℕ => Real.exp (-(π * chiTilde P0 c ((j + 2 : ℕ) : ℝ)))) →
    Ce * lam c ≤ rs / 2 →
    ∀ x : ℝ, 0 < x → x ≤ xiStar - rs →
      ‖BD P c d (x : ℂ)‖ ≤ Real.exp (c * majorantReal x + A + B * Ce) := by
  have hk := kTip_pos
  have hKd := P0.Kδ_pos
  obtain ⟨Cd, hCd, hcore⟩ := pair_real_core (r := rs) hrs
  obtain ⟨M, hM0, hMq⟩ := chiSh_le_chiQuantile
  obtain ⟨K, M', hK, hM', c1d, hc1d, hdet⟩ := UpperE2.detune_sum_le P0
  obtain ⟨c1c, hc1c, hcal⟩ := UpperE2.chiSh_calculus P0
  set Λ : ℝ := -(Real.log (Real.tanh (π * rs / 2)) + Real.log (Real.tanh (π * xiStar / 2))) with hΛ
  refine ⟨2 * Λ * ((2 + M) - 1 / 4) + Cd * (Real.exp 1 * M' ^ 2), 8 / rs + 3 / 8 * Cd * K, by positivity,
    max (max (max c1d c1c) ((16 * P0.Kδ) ^ 2 + 1)) (max (20 / kTip) (1 / kTip)), ?_, ?_⟩
  · exact le_trans hc1d ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  intro Ce hCe P hP hν c hc d hchi hw hsum hCes x hx0 hxr
  subst hP
  have hcd : c1d ≤ c := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hcc : c1c ≤ c := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hc4 : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc20 : 20 / kTip ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc1k : 1 / kTip ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  set P0 : CutoffParams := P.toCutoffParams with hP0
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P0.Kδ)]
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 ≤ lam c := by unfold lam lambdaComb; positivity
  have hlam1 := UpperE2.lam_le_one hc1k
  have hN2 := UpperE2.two_Nsplit_le P0 hν hc20
  obtain ⟨hj, hpos⟩ := hcal c hcc
  have hε : ∀ k : ℕ, 2 ≤ k → 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ Ce * lam c ∧
      epsPrime P c k ≤ UpperE1.xj1 P0 c k / 4 ∧ epsPrime P c k ≤ 1 / 8 := by
    intro k hk2
    obtain ⟨h1, h2, h3, h4⟩ := hw k hk2
    refine ⟨h2, h4, ?_, h3⟩
    rw [UpperE2.epsPrime_eq]
    have hx : 0 < UpperE1.xj1 P0 c k := hpos k (by exact_mod_cast (by omega : 1 ≤ k))
    nlinarith only [h1, hx]
  have hs : ∀ k : ℕ, 2 * Nsplit P0 c < k → chiTilde P0 c (k : ℝ) = chiSh P0 c (k : ℝ) :=
    fun k hk => UpperE2.chiTilde_eq_chiSh P0 c hk
  obtain ⟨hWs, hWb⟩ := hdet Ce hCe c hcd (fun k => epsPrime P c k) (fun k : ℕ => chiTilde P0 c (k : ℝ))
    x (Nsplit P0 c) hN2 hε hs hsum
  -- the shift sum
  have hg2 : HasSum (fun j : ℕ => |chiTilde P0 c ((j + 2 : ℕ) : ℝ) - chiSh P0 c ((j + 2 : ℕ) : ℝ)|)
      (∑ k ∈ Finset.Icc 2 (2 * Nsplit P0 c), |chiTilde P0 c (k : ℝ) - chiSh P0 c (k : ℝ)|) := by
    have := UpperE2.hasSum_finite_support
      (fun j : ℕ => |chiTilde P0 c ((j + 2 : ℕ) : ℝ) - chiSh P0 c ((j + 2 : ℕ) : ℝ)|) (Nsplit P0 c)
      (fun j hj => by rw [UpperE2.chiTilde_eq_chiSh P0 c (k := j + 2) hj, sub_self, abs_zero])
    convert this using 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have h2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    simp only [Nat.sub_add_cancel h2]
  have hS2 : ∑ k ∈ Finset.Icc 2 (2 * Nsplit P0 c), |chiTilde P0 c (k : ℝ) - chiSh P0 c (k : ℝ)| ≤ Ce * lam c := by
    have := abs_nonneg (chi1 P0 c d - chiSh P0 c 1)
    linarith only [hchi, this]
  have hτ1 : ∀ j : ℕ, |chiTilde P0 c ((j + 2 : ℕ) : ℝ) - chiSh P0 c ((j + 2 : ℕ) : ℝ)| ≤ Ce * lam c := by
    intro j
    by_cases hj2 : j + 2 ≤ 2 * Nsplit P0 c
    · have hmem : j + 2 ∈ Finset.Icc 2 (2 * Nsplit P0 c) := Finset.mem_Icc.mpr ⟨by omega, hj2⟩
      exact (Finset.single_le_sum (f := fun k : ℕ => |chiTilde P0 c (k : ℝ) - chiSh P0 c (k : ℝ)|)
        (fun k _ => abs_nonneg _) hmem).trans hS2
    · rw [UpperE2.chiTilde_eq_chiSh P0 c (by omega), sub_self, abs_zero]
      exact mul_nonneg hCe hlam0
  have hxξ : x + rs ≤ xiStar := by linarith
  have hsh : ∀ j : ℕ, xiStar ≤ chiSh P0 c ((j + 2 : ℕ) : ℝ) := fun j => by
    have h1 : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    exact (UpperE1.chiSh_spec P0 hc0 h1).1.le
  have hshq : ∀ j : ℕ, chiSh P0 c ((j + 2 : ℕ) : ℝ) ≤ chiQuantile c ((j : ℝ) + (2 + M)) := fun j => by
    have h1 : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have := hMq P0 hc0 h1
    have e : ((j + 2 : ℕ) : ℝ) + M = (j : ℝ) + (2 + M) := by push_cast; ring
    rwa [e] at this
  have hsj : ∀ j : ℕ, x + rs / 2 ≤ chiTilde P0 c ((j + 2 : ℕ) : ℝ) := fun j => by
    have h1 := hτ1 j
    have h2 := (abs_le.mp h1).1
    have := hsh j
    linarith
  have hHP := (bd_pair_hasProdLocallyUniformlyOn (P := P) hc0 (fun k hk => by
    obtain ⟨_, h2, h3, _⟩ := hw k hk
    rw [abs_of_nonneg h2]; exact h3)).hasProd (x := (x : ℂ)) (by simp)
  have hmain := hcore (c := c) (x := x) (s0 := 2 + M) (T := Ce * lam c)
    (W := (3 / 8 * K * Ce + Real.exp 1 * M' ^ 2) * lam c)
    (s := fun j => chiTilde P0 c ((j + 2 : ℕ) : ℝ)) (e := fun j => epsPrime P c (j + 2))
    (sh := fun j => chiSh P0 c ((j + 2 : ℕ) : ℝ)) hc0 hx0.le hxξ (by linarith) hsh hshq hsj
    (fun j => by obtain ⟨h1, h2, h3, h4⟩ := hε (j + 2) (by omega); exact ⟨h1, h4⟩)
    hg2.summable (by rw [hg2.tsum_eq]; exact hS2) hWs hWb hHP
  unfold BD
  rw [norm_mul]
  have h1 := norm_blaschkeT_real_le_one (chi1 P0 c d) (by simp : |((x : ℝ) : ℂ).im| ≤ 1 / 2)
  have hE : 2 * Λ * ((2 + M) - 1 / 4) + 8 / rs * (Ce * lam c) +
      Cd * ((3 / 8 * K * Ce + Real.exp 1 * M' ^ 2) * lam c) ≤
      2 * Λ * ((2 + M) - 1 / 4) + Cd * (Real.exp 1 * M' ^ 2) + (8 / rs + 3 / 8 * Cd * K) * Ce := by
    have hr0 : 0 ≤ 8 / rs := by positivity
    have e1 : 8 / rs * (Ce * lam c) ≤ 8 / rs * Ce := by
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hlam1, hCe]) hr0
    have e2 : Cd * ((3 / 8 * K * Ce + Real.exp 1 * M' ^ 2) * lam c) ≤ Cd * (3 / 8 * K * Ce + Real.exp 1 * M' ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hCd.le
      have : 0 ≤ 3 / 8 * K * Ce + Real.exp 1 * M' ^ 2 := by positivity
      nlinarith only [hlam1, this]
    nlinarith only [e1, e2]
  calc ‖blaschkeT (chi1 P0 c d : ℂ) (x : ℂ)‖ * ‖∏' j, pairT (chiTilde P0 c ((j + 2 : ℕ) : ℝ)) (epsPrime P c (j + 2)) (x : ℂ)‖
      ≤ 1 * Real.exp (c * majorantReal x + 2 * Λ * ((2 + M) - 1 / 4) + 8 / rs * (Ce * lam c) +
        Cd * ((3 / 8 * K * Ce + Real.exp 1 * M' ^ 2) * lam c)) := by
        refine mul_le_mul h1 hmain (norm_nonneg _) zero_le_one
    _ ≤ Real.exp (c * majorantReal x + (2 * Λ * ((2 + M) - 1 / 4) + Cd * (Real.exp 1 * M' ^ 2)) +
        (8 / rs + 3 / 8 * Cd * K) * Ce) := by
        rw [one_mul]
        exact Real.exp_le_exp.mpr (by linarith only [hE])

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.norm_BD_real_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_BD_real_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE9
