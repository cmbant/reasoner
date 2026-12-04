module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE5Strip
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

/-! ### General-weight real-axis comb bounds over `D : UpperDatum` (`ctu:upper-transfer`) -/

/-- `χ^sh_a(D) ≤ χ_{a + M}` with `M` depending only on `D : OuterStripDatum`. -/
lemma chiShOf_le_chiQuantile (D : OuterStrip.OuterStripDatum) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (P : CutoffParams) {c a : ℝ}, 0 < c → 1 ≤ a →
      UpperE1.chiShOf D P c a ≤ chiQuantile c (a + M) := by
  obtain ⟨C0, hC0, hd⟩ := UpperE1.dphiOf_abs_le_all D
  refine ⟨C0 / (2 * π), by positivity, fun P c a hc ha => ?_⟩
  have hM0 : 0 ≤ C0 / (2 * π) := by positivity
  have hq : 1 / 4 ≤ a + C0 / (2 * π) := by linarith
  obtain ⟨hxq, hN⟩ := chiQuantile_spec hc hq
  have h1 := hd (delta P c) _ hxq
  have h2 : -(C0 / (2 * π)) ≤ D.dphi (delta P c) (chiQuantile c (a + C0 / (2 * π))) / (2 * π) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (abs_le.mp h1).1 (by positivity)
  unfold UpperE1.chiShOf
  refine csInf_le ⟨xiStar, fun x hx => hx.1⟩ ⟨hxq, ?_⟩
  unfold UpperE1.McOf
  linarith

/-- `χ_j ≤ χ^sh_a(D)` whenever `1/4 ≤ j` and `j + M ≤ a`, with `M` depending only on `D`. -/
lemma chiQuantile_le_chiShOf_all (D : OuterStrip.OuterStripDatum) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (P : CutoffParams) {c a j : ℝ}, 0 < c → 1 / 4 ≤ j → j + M ≤ a →
      chiQuantile c j ≤ UpperE1.chiShOf D P c a := by
  obtain ⟨C0, hC0, hd⟩ := UpperE1.dphiOf_abs_le_all D
  set M : ℝ := C0 / (2 * π) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M, hM0, fun P c a j hc hj hja => ?_⟩
  have ha14 : 1 / 4 ≤ a := by linarith
  have hne : {x : ℝ | xiStar ≤ x ∧ a - 1 / 4 ≤ UpperE1.McOf D P c x}.Nonempty := by
    obtain ⟨hxq, hN⟩ := chiQuantile_spec hc (by linarith : 1 / 4 ≤ a + M)
    have h1 := hd (delta P c) _ hxq
    have h2 : -M ≤ D.dphi (delta P c) (chiQuantile c (a + M)) / (2 * π) := by
      rw [hM, ← neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp h1).1 (by positivity)
    exact ⟨chiQuantile c (a + M), hxq, by unfold UpperE1.McOf; linarith⟩
  unfold UpperE1.chiShOf
  apply le_csInf hne
  rintro x ⟨hx, hcross⟩
  obtain ⟨hq, hN⟩ := chiQuantile_spec hc hj
  by_contra hlt
  push Not at hlt
  have hstrict : c * cumulN x < c * cumulN (chiQuantile c j) :=
    mul_lt_mul_of_pos_left (cumulN_strictMonoOn hx hq hlt) hc
  have h1 := hd (delta P c) x hx
  have h2 : D.dphi (delta P c) x / (2 * π) ≤ M :=
    div_le_div_of_nonneg_right (abs_le.mp h1).2 (by positivity)
  unfold UpperE1.McOf at hcross
  linarith

private lemma rhoU_le_four_thirds_mul {y : ℝ} (hy : xiStar ≤ y) : rhoU y ≤ (4 / 3 : ℝ) * y := by
  have hpi := Real.pi_pos
  have hy0 : 0 < y := lt_of_lt_of_le xiStar_pos hy
  rw [rhoU_eq_of_ge hy]
  have hs : 1 ≤ Real.sinh (π * y) := by
    rw [← sinh_pi_mul_xiStar]
    exact Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hy hpi.le)
  have harg : Real.sinh (π * y) + Real.sqrt (Real.sinh (π * y) ^ 2 - 1) ≤ Real.exp (π * y) := by
    have h1 : Real.sqrt (Real.sinh (π * y) ^ 2 - 1) ≤ Real.sinh (π * y) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, by linarith⟩
    have h2 : 2 * Real.sinh (π * y) ≤ Real.exp (π * y) := by
      rw [Real.sinh_eq]
      have := Real.exp_pos (-(π * y))
      linarith
    linarith
  have hpos : 0 < Real.sinh (π * y) + Real.sqrt (Real.sinh (π * y) ^ 2 - 1) := by
    have := Real.sqrt_nonneg (Real.sinh (π * y) ^ 2 - 1); linarith
  have hlog : arccoshR (Real.sinh (π * y)) ≤ π * y := by
    unfold arccoshR
    calc Real.log (Real.sinh (π * y) + Real.sqrt (Real.sinh (π * y) ^ 2 - 1))
        ≤ Real.log (Real.exp (π * y)) := Real.log_le_log hpos harg
      _ = π * y := Real.log_exp _
  calc (4 / (3 * π)) * arccoshR (Real.sinh (π * y))
      ≤ (4 / (3 * π)) * (π * y) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (4 / 3 : ℝ) * y := by field_simp

/-- Linear-in-`c` bound on the reference-quantile exponential sum:
`∑' n, exp (-π χ_{n + 2}) ≤ C₀ * c`. -/
lemma tsum_exp_neg_pi_chiQuantile_le :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ {c : ℝ}, 0 < c →
      ∑' n : ℕ, Real.exp (-(π * chiQuantile c ((n : ℝ) + 2))) ≤ C0 * c := by
  have hpi := Real.pi_pos
  have hint_y : IntegrableOn (fun y : ℝ => (2 / 3 : ℝ) * y * Real.exp (-(π * y))) (Ioi xiStar) := by
    have h1 : IntegrableOn (fun y : ℝ => y ^ (1 : ℝ) * Real.exp (-π * y ^ (1 : ℝ))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos hpi
    have h2 : IntegrableOn (fun y : ℝ => (2 / 3 : ℝ) * (y ^ (1 : ℝ) * Real.exp (-π * y ^ (1 : ℝ)))) (Ioi xiStar) :=
      IntegrableOn.mono_set (h1.const_mul (2 / 3 : ℝ)) (Ioi_subset_Ioi xiStar_pos.le)
    refine h2.congr_fun (fun y _ => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_one, neg_mul]; ring
  set I0 : ℝ := ∫ y in Ioi xiStar, (2 / 3 : ℝ) * y * Real.exp (-(π * y)) with hI0
  have hI0_nn : 0 ≤ I0 := integral_nonneg_of_ae <|
    (ae_restrict_iff' measurableSet_Ioi).mpr <| Eventually.of_forall fun y hy => by
      have : 0 < y := lt_trans xiStar_pos hy
      positivity
  refine ⟨I0 + 1, by linarith, fun {c} hc => ?_⟩
  let φ : ℝ → ℝ := fun y => c * cumulN y + 1 / 4
  have hφ_deriv : ∀ y ∈ Ioi xiStar, HasDerivWithinAt φ (c * (rhoU y / 2)) (Ioi xiStar) y := fun y hy => by
    have hd := ((hasDerivAt_cumulN hy).const_mul c).add_const (1 / 4 : ℝ)
    exact hd.hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi xiStar) := by
    intro y1 hy1 y2 hy2 h
    have hN : cumulN y1 = cumulN y2 := mul_left_cancel₀ hc.ne' (by dsimp only [φ] at h; linarith)
    exact cumulN_strictMonoOn.injOn (le_of_lt hy1) (le_of_lt hy2) hN
  have hφ_img : φ '' Ioi xiStar = Ioi (1 / 4 : ℝ) := by
    ext a
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hpos : 0 < cumulN y := by
        rw [← cumulN_xiStar]; exact cumulN_strictMonoOn le_rfl (le_of_lt hy) hy
      show 1 / 4 < c * cumulN y + 1 / 4; nlinarith
    · intro ha
      obtain ⟨hxq, hN⟩ := chiQuantile_spec hc (le_of_lt ha)
      have hgt : xiStar < chiQuantile c a := by
        refine lt_of_le_of_ne hxq fun heq => ?_
        rw [← heq, cumulN_xiStar, mul_zero] at hN; linarith [mem_Ioi.mp ha]
      exact ⟨chiQuantile c a, hgt, by dsimp only [φ]; linarith⟩
  have hchi_φ : ∀ y ∈ Ioi xiStar, chiQuantile c (φ y) = y := by
    intro y hy
    have hpos : 0 < cumulN y := by
      rw [← cumulN_xiStar]; exact cumulN_strictMonoOn le_rfl (le_of_lt hy) hy
    obtain ⟨hxq, hN⟩ := chiQuantile_spec hc (by dsimp only [φ]; nlinarith : 1 / 4 ≤ φ y)
    have hN' : cumulN (chiQuantile c (φ y)) = cumulN y :=
      mul_left_cancel₀ hc.ne' (by dsimp only [φ] at hN; linarith)
    exact cumulN_strictMonoOn.injOn hxq (le_of_lt hy) hN'
  have hint_rho : IntegrableOn (fun y : ℝ => |c * (rhoU y / 2)| • Real.exp (-(π * chiQuantile c (φ y))))
      (Ioi xiStar) := by
    refine (hint_y.const_mul c).mono' ?_ ?_
    · have hcont : ContinuousOn (fun y : ℝ => (c * (rhoU y / 2)) * Real.exp (-(π * y))) (Ioi xiStar) :=
        ((continuousOn_const.mul ((continuousOn_rhoU.mono Ioi_subset_Ici_self).div_const 2)).mul
          (by fun_prop))
      refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [hchi_φ y hy, smul_eq_mul, abs_of_nonneg (mul_nonneg hc.le (div_nonneg (rhoU_nonneg y) two_pos.le))]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [hchi_φ y hy, smul_eq_mul, abs_of_nonneg (mul_nonneg hc.le (div_nonneg (rhoU_nonneg y) two_pos.le)),
        Real.norm_of_nonneg (by have := rhoU_nonneg y; positivity)]
      have hρ := rhoU_le_four_thirds_mul (le_of_lt hy)
      have hexp := (Real.exp_pos (-(π * y))).le
      nlinarith [mul_le_mul_of_nonneg_left hρ hc.le, mul_nonneg hc.le hexp]
  have hint_a : IntegrableOn (fun a : ℝ => Real.exp (-(π * chiQuantile c a))) (Ioi (1 / 4 : ℝ)) := by
    rw [← hφ_img]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj _).mpr hint_rho
  have hint_eq : ∫ a in Ioi (1 / 4 : ℝ), Real.exp (-(π * chiQuantile c a)) ≤ I0 * c := by
    rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
    have hle : ∫ y in Ioi xiStar, |c * (rhoU y / 2)| • Real.exp (-(π * chiQuantile c (φ y))) ≤
        ∫ y in Ioi xiStar, c * ((2 / 3 : ℝ) * y * Real.exp (-(π * y))) := by
      refine setIntegral_mono_on hint_rho (hint_y.const_mul c) measurableSet_Ioi fun y hy => ?_
      rw [hchi_φ y hy, smul_eq_mul, abs_of_nonneg (mul_nonneg hc.le (div_nonneg (rhoU_nonneg y) two_pos.le))]
      have hρ := rhoU_le_four_thirds_mul (le_of_lt hy)
      have hexp := (Real.exp_pos (-(π * y))).le
      nlinarith [mul_le_mul_of_nonneg_left hρ hc.le, mul_nonneg hc.le hexp]
    rw [integral_const_mul] at hle
    linarith
  -- Compare `∑' n, f(n + 2)` with `∫_{a > 1} f(a) ≤ ∫_{a > 1/4} f(a)` via antitone step intervals `[n+1, n+2]`
  have hsum : Summable (fun n : ℕ => Real.exp (-(π * chiQuantile c ((n : ℝ) + 2)))) := by
    have := summable_exp_neg_pi_chiQuantile hc 1
    refine this.congr fun n => ?_
    rw [neg_mul]; congr 3; push_cast; ring
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, Real.exp (-(π * chiQuantile c ((n : ℝ) + 2))) ≤
      ∫ a in Ioi (1 / 4 : ℝ), Real.exp (-(π * chiQuantile c a)) := by
    intro N
    have hstep : ∀ n : ℕ, Real.exp (-(π * chiQuantile c ((n : ℝ) + 2))) ≤
        ∫ a in Ioc ((n : ℝ) + 1) ((n : ℝ) + 2), Real.exp (-(π * chiQuantile c a)) := by
      intro n
      have hsub : Ioc ((n : ℝ) + 1) ((n : ℝ) + 2) ⊆ Ioi (1 / 4 : ℝ) := fun a ha => by
        show 1 / 4 < a
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith [ha.1]
      have hle_on : ∀ a ∈ Ioc ((n : ℝ) + 1) ((n : ℝ) + 2),
          Real.exp (-(π * chiQuantile c ((n : ℝ) + 2))) ≤ Real.exp (-(π * chiQuantile c a)) := by
        intro a ha
        apply Real.exp_le_exp.mpr
        have hq := chiQuantile_mono_le hc (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith [ha.1]) ha.2
        nlinarith [hpi]
      have hmono := setIntegral_mono_on (integrableOn_const (by simp)) (hint_a.mono_set hsub)
        measurableSet_Ioc hle_on
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul] at hmono
      linarith
    have hsum_int : ∑ n ∈ Finset.range N, ∫ a in Ioc ((n : ℝ) + 1) ((n : ℝ) + 2),
          Real.exp (-(π * chiQuantile c a)) =
        ∫ a in Ioc (1 : ℝ) ((N : ℝ) + 1), Real.exp (-(π * chiQuantile c a)) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : Ioc (1 : ℝ) ((k : ℝ) + 1) ∪ Ioc ((k : ℝ) + 1) (((k + 1 : ℕ) : ℝ) + 1) =
            Ioc (1 : ℝ) (((k + 1 : ℕ) : ℝ) + 1) := by
          apply Ioc_union_Ioc_eq_Ioc
          · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
          · push_cast; linarith
        have hsub1 : Ioc (1 : ℝ) ((k : ℝ) + 1) ⊆ Ioi (1 / 4 : ℝ) := fun a ha => by
          show 1 / 4 < a; linarith [ha.1]
        have hsub2 : Ioc ((k : ℝ) + 1) (((k + 1 : ℕ) : ℝ) + 1) ⊆ Ioi (1 / 4 : ℝ) := fun a ha => by
          show 1 / 4 < a; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith [ha.1]
        have heq_cast : ((k : ℝ) + 2) = (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
        rw [heq_cast, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_a.mono_set hsub1) (hint_a.mono_set hsub2), h1]
    calc ∑ n ∈ Finset.range N, Real.exp (-(π * chiQuantile c ((n : ℝ) + 2)))
        ≤ ∑ n ∈ Finset.range N, ∫ a in Ioc ((n : ℝ) + 1) ((n : ℝ) + 2),
            Real.exp (-(π * chiQuantile c a)) := Finset.sum_le_sum fun n _ => hstep n
      _ = ∫ a in Ioc (1 : ℝ) ((N : ℝ) + 1), Real.exp (-(π * chiQuantile c a)) := hsum_int
      _ ≤ ∫ a in Ioi (1 / 4 : ℝ), Real.exp (-(π * chiQuantile c a)) :=
          setIntegral_mono_set hint_a (Eventually.of_forall fun _ => (Real.exp_pos _).le)
            (Eventually.of_forall fun a ha => by show 1 / 4 < a; linarith [ha.1])
  have htsum_le : ∑' n : ℕ, Real.exp (-(π * chiQuantile c ((n : ℝ) + 2))) ≤
      ∫ a in Ioi (1 / 4 : ℝ), Real.exp (-(π * chiQuantile c a)) :=
    le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)
  linarith [htsum_le, hint_eq, hc]

/-- **General-weight comb on the real axis below the tip** (`ctu:upper-transfer`):
for every `D : UpperDatum` and `0 < x ≤ ξ_* - r_*`,
`‖BDOf D P c d x‖ ≤ exp (c * majorantReal x + A + B * (Ce + Ce²))`, with ZERO dependence on `UpperE2*`. -/
theorem norm_BDOf_real_le (D : OuterStrip.UpperDatum) {rs : ℝ} (hrs : 0 < rs) :
    ∃ A B : ℝ, 0 ≤ B ∧ ∀ Ce : ℝ, 0 ≤ Ce → ∀ (P : UpperParams) (c d : ℝ),
      1 ≤ c →
      |UpperE1.chi1Of D.toOuterTipDatum P.toCutoffParams c d -
          UpperE1.chiShOf D.toOuterStripDatum P.toCutoffParams c 1| +
        ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
          |UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) -
            UpperE1.chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ)| ≤ Ce * lam c →
      (∀ k : ℕ, 2 ≤ k → 0 ≤ OuterStrip.epsPrimeOf D P c k ∧
        OuterStrip.epsPrimeOf D P c k ≤ 1 / 8 ∧
        OuterStrip.epsPrimeOf D P c k ≤ Ce * lam c) →
      Ce * lam c ≤ min (rs / 2) 1 →
      ∀ x : ℝ, 0 < x → x ≤ xiStar - rs →
        ‖OuterStrip.BDOf D P c d (x : ℂ)‖ ≤ Real.exp (c * majorantReal x + A + B * (Ce + Ce ^ 2)) := by
  have hk := kTip_pos
  have hpi := Real.pi_pos
  obtain ⟨Cd, hCd, hcore⟩ := pair_real_core (r := rs) hrs
  obtain ⟨M, hM0, hMq⟩ := chiShOf_le_chiQuantile D.toOuterStripDatum
  obtain ⟨M', hM'0, hMq'⟩ := chiQuantile_le_chiShOf_all D.toOuterStripDatum
  obtain ⟨C0, hC0, hQsum⟩ := tsum_exp_neg_pi_chiQuantile_le
  set N0 : ℕ := ⌈M'⌉₊ + 1 with hN0
  set Kdet : ℝ := kTip ^ (-(4 / 3 : ℝ)) * Real.exp (π * (xiStar + 1)) * ((N0 : ℝ) + C0) with hKdet
  have hKdet0 : 0 ≤ Kdet := by positivity
  set Λ : ℝ := -(Real.log (Real.tanh (π * rs / 2)) + Real.log (Real.tanh (π * xiStar / 2))) with hΛ
  set A0 : ℝ := 2 * Λ * ((2 + M) - 1 / 4) with hA0
  set B0 : ℝ := max (8 / rs * kTip ^ (-(2 / 3 : ℝ))) (Cd * Kdet) with hB0
  refine ⟨A0, B0, le_trans (by positivity) (le_max_left _ _),
    fun Ce hCe P c d hc1 hchi hw hCes x hx0 hxr => ?_⟩
  set P0 : CutoffParams := P.toCutoffParams
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 ≤ lam c := by unfold lam lambdaComb; positivity
  have hlam_le : lam c ≤ kTip ^ (-(2 / 3 : ℝ)) := by
    unfold lam lambdaComb
    rw [Real.mul_rpow hk.le hc0.le]
    have hc_rpow : c ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    exact mul_le_of_le_one_right (by positivity) hc_rpow
  have hlam_sq_eq : lam c ^ 2 = kTip ^ (-(4 / 3 : ℝ)) * c ^ (-(4 / 3 : ℝ)) := by
    unfold lam lambdaComb
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (-(2 / 3 : ℝ)) * ((2 : ℕ) : ℝ) = -(4 / 3 : ℝ) by norm_num, Real.mul_rpow hk.le hc0.le]
  have htail_eq : ∀ k : ℕ, 2 * Nsplit P0 c < k →
      UpperE1.chiTildeOf D.toOuterTipDatum P0 c (k : ℝ) = UpperE1.chiShOf D.toOuterStripDatum P0 c (k : ℝ) := by
    intro k hk_gt
    unfold UpperE1.chiTildeOf
    have hnot : ¬ (k : ℝ) ≤ 2 * (Nsplit P0 c : ℝ) := by
      push Not; exact_mod_cast hk_gt
    simp only [hnot, ↓reduceIte]
  have hg2 : HasSum (fun j : ℕ =>
        |UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ) -
          UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + 2 : ℕ) : ℝ)|)
      (∑ k ∈ Finset.Icc 2 (2 * Nsplit P0 c),
        |UpperE1.chiTildeOf D.toOuterTipDatum P0 c (k : ℝ) -
          UpperE1.chiShOf D.toOuterStripDatum P0 c (k : ℝ)|) := by
    have := UpperE2.hasSum_finite_support
      (fun j : ℕ => |UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ) -
        UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + 2 : ℕ) : ℝ)|) (Nsplit P0 c)
      (fun j hj => by rw [htail_eq (j + 2) hj, sub_self, abs_zero])
    convert this using 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have h2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    simp only [Nat.sub_add_cancel h2]
  have hS2 : ∑ k ∈ Finset.Icc 2 (2 * Nsplit P0 c),
      |UpperE1.chiTildeOf D.toOuterTipDatum P0 c (k : ℝ) -
        UpperE1.chiShOf D.toOuterStripDatum P0 c (k : ℝ)| ≤ Ce * lam c := by
    linarith [abs_nonneg (UpperE1.chi1Of D.toOuterTipDatum P0 c d -
      UpperE1.chiShOf D.toOuterStripDatum P0 c 1), hchi]
  have hτ1 : ∀ j : ℕ, |UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ) -
      UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + 2 : ℕ) : ℝ)| ≤ Ce * lam c := by
    intro j
    by_cases hj2 : j + 2 ≤ 2 * Nsplit P0 c
    · exact (Finset.single_le_sum (f := fun k : ℕ =>
        |UpperE1.chiTildeOf D.toOuterTipDatum P0 c (k : ℝ) -
          UpperE1.chiShOf D.toOuterStripDatum P0 c (k : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_Icc.mpr ⟨by omega, hj2⟩)).trans hS2
    · rw [htail_eq (j + 2) (by omega), sub_self, abs_zero]
      exact mul_nonneg hCe hlam0
  have hsh : ∀ j : ℕ, xiStar ≤ UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + 2 : ℕ) : ℝ) := fun j =>
    (UpperE1.chiShOf_spec D.toOuterStripDatum P0 hc0 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).1.le
  have hshq : ∀ j : ℕ, UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + 2 : ℕ) : ℝ) ≤
      chiQuantile c ((j : ℝ) + (2 + M)) := fun j => by
    have := hMq P0 hc0 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j] : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ))
    have e : ((j + 2 : ℕ) : ℝ) + M = (j : ℝ) + (2 + M) := by push_cast; ring
    rwa [e] at this
  have hCes_rs : Ce * lam c ≤ rs / 2 := hCes.trans (min_le_left _ _)
  have hCes_1 : Ce * lam c ≤ 1 := hCes.trans (min_le_right _ _)
  have hsj : ∀ j : ℕ, x + rs / 2 ≤ UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ) := fun j => by
    have h1 := (abs_le.mp (hτ1 j)).1
    have := hsh j
    linarith
  -- Direct detuning sum bound: `∑ ε_k² e^{-π|s_k - x|} ≤ Ce² Kdet`
  have hsum_sh : Summable (fun j : ℕ =>
      Real.exp (-(π * UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + 2 : ℕ) : ℝ)))) := by
    apply (summable_nat_add_iff N0).mp
    refine (summable_exp_neg_pi_chiQuantile hc0 1).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun j => ?_
    apply Real.exp_le_exp.mpr
    have hq_le : chiQuantile c ((j : ℝ) + 2) ≤ UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + N0 + 2 : ℕ) : ℝ) := by
      refine hMq' P0 hc0 (by linarith [Nat.cast_nonneg (α := ℝ) j]) ?_
      have hceil : M' ≤ (⌈M'⌉₊ : ℝ) := Nat.le_ceil M'
      rw [hN0]; push_cast; linarith
    have hidx : ((1 + 1 + j : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
    rw [neg_mul, hidx]; nlinarith [hq_le, hpi]
  have hsum_sh_le : ∑' j : ℕ, Real.exp (-(π * UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + 2 : ℕ) : ℝ))) ≤
      (N0 : ℝ) + C0 * c := by
    rw [← hsum_sh.sum_add_tsum_nat_add N0]
    have hhead : ∑ j ∈ Finset.range N0,
        Real.exp (-(π * UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + 2 : ℕ) : ℝ))) ≤ (N0 : ℝ) := by
      calc ∑ j ∈ Finset.range N0,
              Real.exp (-(π * UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + 2 : ℕ) : ℝ)))
          ≤ ∑ _j ∈ Finset.range N0, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
              Real.exp_le_one_iff.mpr (by nlinarith [hsh j, xiStar_pos, hpi])
        _ = (N0 : ℝ) := by simp
    have hq_sum : Summable (fun j : ℕ => Real.exp (-(π * chiQuantile c ((j : ℝ) + 2)))) := by
      refine (summable_exp_neg_pi_chiQuantile hc0 1).congr fun j => ?_
      rw [neg_mul]; congr 3; push_cast; ring
    have htail : ∑' j : ℕ,
        Real.exp (-(π * UpperE1.chiShOf D.toOuterStripDatum P0 c (((j + N0) + 2 : ℕ) : ℝ))) ≤
        C0 * c := by
      calc ∑' j : ℕ, Real.exp (-(π * UpperE1.chiShOf D.toOuterStripDatum P0 c (((j + N0) + 2 : ℕ) : ℝ)))
          ≤ ∑' j : ℕ, Real.exp (-(π * chiQuantile c ((j : ℝ) + 2))) := by
            refine ((summable_nat_add_iff N0).mpr hsum_sh).tsum_le_tsum (fun j => ?_) hq_sum
            apply Real.exp_le_exp.mpr
            have hq_le : chiQuantile c ((j : ℝ) + 2) ≤
                UpperE1.chiShOf D.toOuterStripDatum P0 c (((j + N0) + 2 : ℕ) : ℝ) := by
              refine hMq' P0 hc0 (by linarith [Nat.cast_nonneg (α := ℝ) j]) ?_
              have hceil : M' ≤ (⌈M'⌉₊ : ℝ) := Nat.le_ceil M'
              rw [hN0]; push_cast; linarith
            nlinarith [hq_le, hpi]
        _ ≤ C0 * c := hQsum hc0
    linarith
  have hdet_pt : ∀ j : ℕ,
      OuterStrip.epsPrimeOf D P c (j + 2) ^ 2 *
          Real.exp (-(π * |UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ) - x|)) ≤
        ((Ce * lam c) ^ 2 * Real.exp (π * (xiStar + 1))) *
          Real.exp (-(π * UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + 2 : ℕ) : ℝ))) := by
    intro j
    obtain ⟨h0, -, hlamj⟩ := hw (j + 2) (by omega)
    have he2 : OuterStrip.epsPrimeOf D P c (j + 2) ^ 2 ≤ (Ce * lam c) ^ 2 :=
      pow_le_pow_left₀ h0 hlamj 2
    have habs_ge : UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + 2 : ℕ) : ℝ) - (xiStar + 1) ≤
        |UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ) - x| := by
      have h1 := (abs_le.mp (hτ1 j)).1
      have h2 : UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ) - x ≤
          |UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ) - x| := le_abs_self _
      linarith
    have hexp_le : Real.exp (-(π * |UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ) - x|)) ≤
        Real.exp (π * (xiStar + 1)) *
          Real.exp (-(π * UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + 2 : ℕ) : ℝ))) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [habs_ge, hpi])
    calc OuterStrip.epsPrimeOf D P c (j + 2) ^ 2 *
            Real.exp (-(π * |UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ) - x|))
        ≤ (Ce * lam c) ^ 2 * (Real.exp (π * (xiStar + 1)) *
            Real.exp (-(π * UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + 2 : ℕ) : ℝ)))) :=
          mul_le_mul he2 hexp_le (Real.exp_pos _).le (sq_nonneg _)
      _ = _ := by ring
  have hWs : Summable (fun j : ℕ => OuterStrip.epsPrimeOf D P c (j + 2) ^ 2 *
      Real.exp (-(π * |UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ) - x|))) :=
    (hsum_sh.mul_left _).of_nonneg_of_le (fun _ => by positivity) hdet_pt
  have hWb : ∑' j : ℕ, OuterStrip.epsPrimeOf D P c (j + 2) ^ 2 *
      Real.exp (-(π * |UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ) - x|)) ≤
      Ce ^ 2 * Kdet := by
    have h1 := hWs.tsum_le_tsum hdet_pt (hsum_sh.mul_left _)
    rw [tsum_mul_left] at h1
    have h2 : c ^ (-(4 / 3 : ℝ)) * ((N0 : ℝ) + C0 * c) ≤ (N0 : ℝ) + C0 := by
      have hc43 : c ^ (-(4 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
      have hc13 : c ^ (-(4 / 3 : ℝ)) * c ≤ 1 := by
        have : c ^ (-(4 / 3 : ℝ)) * c = c ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_add_one hc0.ne']; norm_num
        rw [this]; exact Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
      have hN0_nn : (0 : ℝ) ≤ (N0 : ℝ) := Nat.cast_nonneg N0
      calc c ^ (-(4 / 3 : ℝ)) * ((N0 : ℝ) + C0 * c)
          = (N0 : ℝ) * c ^ (-(4 / 3 : ℝ)) + C0 * (c ^ (-(4 / 3 : ℝ)) * c) := by ring
        _ ≤ (N0 : ℝ) * 1 + C0 * 1 := add_le_add (mul_le_mul_of_nonneg_left hc43 hN0_nn)
            (mul_le_mul_of_nonneg_left hc13 hC0.le)
        _ = (N0 : ℝ) + C0 := by ring
    calc _ ≤ (Ce * lam c) ^ 2 * Real.exp (π * (xiStar + 1)) * ((N0 : ℝ) + C0 * c) :=
          h1.trans (mul_le_mul_of_nonneg_left hsum_sh_le (by positivity))
      _ = Ce ^ 2 * kTip ^ (-(4 / 3 : ℝ)) * Real.exp (π * (xiStar + 1)) *
            (c ^ (-(4 / 3 : ℝ)) * ((N0 : ℝ) + C0 * c)) := by rw [mul_pow, hlam_sq_eq]; ring
      _ ≤ Ce ^ 2 * kTip ^ (-(4 / 3 : ℝ)) * Real.exp (π * (xiStar + 1)) * ((N0 : ℝ) + C0) := by
          gcongr
      _ = Ce ^ 2 * Kdet := by rw [hKdet]; ring
  have hHP := (UpperE5.bdOf_pair_hasProdLocallyUniformlyOn D (P := P) hc0 (fun k hk => by
    obtain ⟨h0, h8, _⟩ := hw k hk
    rw [abs_of_nonneg h0]; exact h8)).hasProd (x := (x : ℂ)) (by simp)
  have hmain := hcore (c := c) (x := x) (s0 := 2 + M) (T := Ce * lam c) (W := Ce ^ 2 * Kdet)
    (s := fun j => UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ))
    (e := fun j => OuterStrip.epsPrimeOf D P c (j + 2))
    (sh := fun j => UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + 2 : ℕ) : ℝ))
    hc0 hx0.le (by linarith) (by linarith) hsh hshq hsj
    (fun j => by obtain ⟨h0, h8, _⟩ := hw (j + 2) (by omega); exact ⟨h0, h8⟩)
    hg2.summable (by rw [hg2.tsum_eq]; exact hS2) hWs hWb hHP
  unfold OuterStrip.BDOf
  rw [norm_mul]
  have h1 := norm_blaschkeT_real_le_one (UpperE1.chi1Of D.toOuterTipDatum P0 c d)
    (by simp : |((x : ℝ) : ℂ).im| ≤ 1 / 2)
  have hE : 8 / rs * (Ce * lam c) + Cd * (Ce ^ 2 * Kdet) ≤ B0 * (Ce + Ce ^ 2) := by
    have e1 : 8 / rs * (Ce * lam c) ≤ (8 / rs * kTip ^ (-(2 / 3 : ℝ))) * Ce := by
      have : 8 / rs * (Ce * lam c) = (8 / rs * Ce) * lam c := by ring
      rw [this]
      calc (8 / rs * Ce) * lam c ≤ (8 / rs * Ce) * kTip ^ (-(2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlam_le (by positivity)
        _ = (8 / rs * kTip ^ (-(2 / 3 : ℝ))) * Ce := by ring
    have e2 : (8 / rs * kTip ^ (-(2 / 3 : ℝ))) * Ce ≤ B0 * Ce :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hCe
    have e3 : Cd * (Ce ^ 2 * Kdet) ≤ B0 * Ce ^ 2 := by
      have : Cd * (Ce ^ 2 * Kdet) = (Cd * Kdet) * Ce ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg Ce)
    linarith
  calc ‖blaschkeT (UpperE1.chi1Of D.toOuterTipDatum P0 c d : ℂ) (x : ℂ)‖ *
        ‖∏' j, pairT (UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ))
          (OuterStrip.epsPrimeOf D P c (j + 2)) (x : ℂ)‖
      ≤ 1 * Real.exp (c * majorantReal x + A0 + 8 / rs * (Ce * lam c) + Cd * (Ce ^ 2 * Kdet)) :=
        mul_le_mul h1 hmain (norm_nonneg _) zero_le_one
    _ ≤ Real.exp (c * majorantReal x + A0 + B0 * (Ce + Ce ^ 2)) := by
        rw [one_mul]; exact Real.exp_le_exp.mpr (by linarith)

/-! ### Global exponential decay of `BDOf D` on the entire real half-line `[0, ∞)` (short-lobe input for `p ≥ 1`) -/

/-- For `|u| ≤ π` and `|v| ≤ π / 16`, `‖tanh (u + i v)‖² ≤ 1 - (1 / 2) / cosh(π)²`. -/
private lemma norm_tanh_sq_le_of_strip {u v : ℝ} (hu : |u| ≤ π) (hv : |v| ≤ π / 16) :
    ‖Complex.tanh ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 ≤ 1 - (1 / 2 : ℝ) / Real.cosh π ^ 2 := by
  have hpi := Real.pi_pos
  have hcosh_norm : ‖Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
      Real.sinh u ^ 2 + Real.cos v ^ 2 := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    have hcs := Real.cosh_sq u
    have hsc := Real.sin_sq_add_cos_sq v
    nlinarith
  have hsinh_norm : ‖Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
      Real.sinh u ^ 2 + Real.sin v ^ 2 := by
    rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    have hcs := Real.cosh_sq u
    have hsc := Real.sin_sq_add_cos_sq v
    nlinarith
  have hcos2v : (1 / 2 : ℝ) ≤ Real.cos (2 * v) := by
    have h1 : |2 * v| ≤ π / 3 := by
      rw [abs_mul, abs_of_pos two_pos]; linarith
    have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (2 * v)) (by linarith) h1
    rw [Real.cos_abs, Real.cos_pi_div_three] at h2
    exact h2
  have hdiff : Real.cos v ^ 2 - Real.sin v ^ 2 = Real.cos (2 * v) := by
    rw [Real.cos_two_mul, Real.sin_sq]; ring
  have hcos_pos : 0 < Real.sinh u ^ 2 + Real.cos v ^ 2 := by
    have := Real.sin_sq_add_cos_sq v
    nlinarith [sq_nonneg (Real.sinh u), sq_nonneg (Real.sin v)]
  have hcosh_le : Real.sinh u ^ 2 + Real.cos v ^ 2 ≤ Real.cosh π ^ 2 := by
    have hsh_le : |Real.sinh u| ≤ Real.sinh π :=
      abs_le.mpr ⟨by rw [← Real.sinh_neg]; exact Real.sinh_le_sinh.mpr (abs_le.mp hu).1,
        Real.sinh_le_sinh.mpr (abs_le.mp hu).2⟩
    have hsh_sq : Real.sinh u ^ 2 ≤ Real.sinh π ^ 2 := by
      rw [← sq_abs (Real.sinh u)]; exact pow_le_pow_left₀ (abs_nonneg _) hsh_le 2
    have hcos_sq : Real.cos v ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq v, sq_nonneg (Real.sin v)]
    have hcs := Real.cosh_sq π
    linarith
  have htanh : ‖Complex.tanh ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
      (Real.sinh u ^ 2 + Real.sin v ^ 2) / (Real.sinh u ^ 2 + Real.cos v ^ 2) := by
    rw [Complex.tanh_eq_sinh_div_cosh, norm_div, div_pow, hsinh_norm, hcosh_norm]
  rw [htanh]
  have hfrac : (Real.sinh u ^ 2 + Real.sin v ^ 2) / (Real.sinh u ^ 2 + Real.cos v ^ 2) =
      1 - Real.cos (2 * v) / (Real.sinh u ^ 2 + Real.cos v ^ 2) := by
    field_simp [hcos_pos.ne']; linarith
  rw [hfrac]
  have hcmp : (1 / 2 : ℝ) / Real.cosh π ^ 2 ≤ Real.cos (2 * v) / (Real.sinh u ^ 2 + Real.cos v ^ 2) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos π)) hcos_pos]
    nlinarith [hcos2v, hcosh_le, hcos_pos]
  linarith

private lemma norm_tanh_sq_le_one_of_strip {u v : ℝ} (hv : |v| ≤ π / 16) :
    ‖Complex.tanh ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 ≤ 1 := by
  have hcosh_norm : ‖Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
      Real.sinh u ^ 2 + Real.cos v ^ 2 := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    nlinarith [Real.cosh_sq u, Real.sin_sq_add_cos_sq v]
  have hsinh_norm : ‖Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
      Real.sinh u ^ 2 + Real.sin v ^ 2 := by
    rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    nlinarith [Real.cosh_sq u, Real.sin_sq_add_cos_sq v]
  have hcos2v : (1 / 2 : ℝ) ≤ Real.cos (2 * v) := by
    have h1' : |2 * v| ≤ π / 3 := by
      rw [abs_mul, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]; linarith [Real.pi_pos]
    have h2' := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (2 * v)) (by linarith [Real.pi_pos]) h1'
    rw [Real.cos_abs, Real.cos_pi_div_three] at h2'; exact h2'
  have hdiff : Real.cos v ^ 2 - Real.sin v ^ 2 = Real.cos (2 * v) := by
    rw [Real.cos_two_mul, Real.sin_sq]; ring
  have hcos_pos : 0 < Real.sinh u ^ 2 + Real.cos v ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq v, sq_nonneg (Real.sinh u), sq_nonneg (Real.sin v)]
  rw [Complex.tanh_eq_sinh_div_cosh, norm_div, div_pow, hsinh_norm, hcosh_norm, div_le_one hcos_pos]
  linarith

private lemma norm_pairT_ofReal_eq (χ ε x : ℝ) :
    ‖pairT χ ε (x : ℂ)‖ = ‖blaschkeT ((χ : ℂ) + (ε : ℂ) * Complex.I) (x : ℂ)‖ ^ 2 := by
  unfold pairT
  have hconj : blaschkeT ((χ : ℂ) - (ε : ℂ) * Complex.I) (x : ℂ) =
      starRingEnd ℂ (blaschkeT ((χ : ℂ) + (ε : ℂ) * Complex.I) (x : ℂ)) := by
    rw [← blaschkeT_conj]
    simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
  rw [hconj, norm_mul, RCLike.norm_conj, sq]

private lemma norm_pairT_real_le_one {χ ε x : ℝ} (hε : |ε| ≤ 1 / 8) :
    ‖pairT χ ε (x : ℂ)‖ ≤ 1 := by
  have hpi := Real.pi_pos
  rw [norm_pairT_ofReal_eq]
  unfold blaschkeT
  rw [norm_mul, mul_pow]
  have h1 : ‖Complex.tanh ((π : ℂ) * ((x : ℂ) - ((χ : ℂ) + (ε : ℂ) * Complex.I)) / 2)‖ ^ 2 ≤ 1 := by
    rw [show (π : ℂ) * ((x : ℂ) - ((χ : ℂ) + (ε : ℂ) * Complex.I)) / 2 =
      (((π * (x - χ) / 2 : ℝ) : ℂ) + ((-(π * ε / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    refine norm_tanh_sq_le_one_of_strip ?_
    rw [abs_neg, abs_div, abs_mul, abs_of_pos hpi, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]; nlinarith
  have h2 : ‖Complex.tanh ((π : ℂ) * ((x : ℂ) + ((χ : ℂ) + (ε : ℂ) * Complex.I)) / 2)‖ ^ 2 ≤ 1 := by
    rw [show (π : ℂ) * ((x : ℂ) + ((χ : ℂ) + (ε : ℂ) * Complex.I)) / 2 =
      (((π * (x + χ) / 2 : ℝ) : ℂ) + (((π * ε / 2 : ℝ) : ℂ) * Complex.I)) by push_cast; ring]
    refine norm_tanh_sq_le_one_of_strip ?_
    rw [abs_div, abs_mul, abs_of_pos hpi, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]; nlinarith
  exact (mul_le_mul h1 h2 (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- For `|χ - x| ≤ 2` and `|ε| ≤ 1 / 8`, `‖pairT χ ε (x : ℂ)‖ ≤ 1 - (1 / 2) / cosh(π)²`. -/
private lemma norm_pairT_real_le_contraction {χ ε x : ℝ} (hdist : |χ - x| ≤ 2) (hε : |ε| ≤ 1 / 8) :
    ‖pairT χ ε (x : ℂ)‖ ≤ 1 - (1 / 2 : ℝ) / Real.cosh π ^ 2 := by
  have hpi := Real.pi_pos
  rw [norm_pairT_ofReal_eq]
  unfold blaschkeT
  rw [norm_mul, mul_pow]
  have h1 : ‖Complex.tanh ((π : ℂ) * ((x : ℂ) - ((χ : ℂ) + (ε : ℂ) * Complex.I)) / 2)‖ ^ 2 ≤
      1 - (1 / 2 : ℝ) / Real.cosh π ^ 2 := by
    have heq : (π : ℂ) * ((x : ℂ) - ((χ : ℂ) + (ε : ℂ) * Complex.I)) / 2 =
        (((π * (x - χ) / 2 : ℝ) : ℂ) + ((-(π * ε / 2) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [heq]
    refine norm_tanh_sq_le_of_strip ?_ ?_
    · rw [abs_div, abs_mul, abs_of_pos hpi, show |(2 : ℝ)| = 2 from abs_of_pos two_pos, abs_sub_comm]
      nlinarith
    · rw [abs_neg, abs_div, abs_mul, abs_of_pos hpi, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
      nlinarith
  have h2 : ‖Complex.tanh ((π : ℂ) * ((x : ℂ) + ((χ : ℂ) + (ε : ℂ) * Complex.I)) / 2)‖ ^ 2 ≤ 1 := by
    rw [show (π : ℂ) * ((x : ℂ) + ((χ : ℂ) + (ε : ℂ) * Complex.I)) / 2 =
      (((π * (x + χ) / 2 : ℝ) : ℂ) + (((π * ε / 2 : ℝ) : ℂ) * Complex.I)) by push_cast; ring]
    refine norm_tanh_sq_le_one_of_strip ?_
    rw [abs_div, abs_mul, abs_of_pos hpi, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]; nlinarith
  exact (mul_le_of_le_one_right (sq_nonneg _) h2).trans h1

/-- **Global exponential decay of `BDOf D` on `[0, ∞)`** (for the `p ≥ 1` short lobe `[0, t_0]`):
every point `x ≥ 0` has `Ω(c)` comb sites within distance `2` (lying in `[max x (ξ_*+1/4), max x (ξ_*+1/4) + 1/4]`),
each giving a uniform contraction factor `ρ_0 < 1`, while all other Blaschke factors have norm `≤ 1`. -/
theorem norm_BDOf_real_global_le (D : OuterStrip.UpperDatum) :
    ∃ C3 κ3 : ℝ, 0 < C3 ∧ 0 < κ3 ∧ ∀ (P : UpperParams) (c d : ℝ), 1 ≤ c →
      |UpperE1.chi1Of D.toOuterTipDatum P.toCutoffParams c d -
          UpperE1.chiShOf D.toOuterStripDatum P.toCutoffParams c 1| +
        ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
          |UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) -
            UpperE1.chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ)| ≤ 1 / 4 →
      (∀ k : ℕ, 2 ≤ k → |OuterStrip.epsPrimeOf D P c k| ≤ 1 / 8) →
      ∀ x : ℝ, 0 ≤ x → ‖OuterStrip.BDOf D P c d (x : ℂ)‖ ≤ C3 * Real.exp (-(κ3 * c)) := by
  obtain ⟨C0, hC0, hd⟩ := UpperE1.dphiOf_abs_le_all D.toOuterStripDatum
  set M : ℝ := C0 / (2 * π) with hM
  have hM0 : 0 ≤ M := by positivity
  set ρ0 : ℝ := 1 - (1 / 2 : ℝ) / Real.cosh π ^ 2 with hρ0
  have hcosh1 : (1 : ℝ) ≤ Real.cosh π := Real.one_le_cosh π
  have hρ0_pos : 0 < ρ0 := by
    rw [hρ0]
    have : (1 / 2 : ℝ) / Real.cosh π ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos π))]; nlinarith
    linarith
  have hρ0_lt1 : ρ0 < 1 := by
    rw [hρ0]; have : 0 < (1 / 2 : ℝ) / Real.cosh π ^ 2 := by positivity
    linarith
  set δN : ℝ := rhoU (xiStar + 1 / 4) / 8 with hδN
  have hδN_pos : 0 < δN := div_pos (rhoU_pos (by linarith)) (by norm_num)
  set κ3 : ℝ := δN * (-Real.log ρ0) with hκ3
  have hlog_neg : Real.log ρ0 < 0 := Real.log_neg hρ0_pos hρ0_lt1
  have hκ3_pos : 0 < κ3 := mul_pos hδN_pos (neg_pos.mpr hlog_neg)
  set C3 : ℝ := Real.exp ((2 * M + 5) * (-Real.log ρ0)) with hC3
  refine ⟨C3, κ3, Real.exp_pos _, hκ3_pos, fun P c d hc1 hchi hw x hx0 => ?_⟩
  set P0 : CutoffParams := P.toCutoffParams
  have hc0 : 0 < c := by linarith
  set y1 : ℝ := max x (xiStar + 1 / 4) with hy1
  set y2 : ℝ := y1 + 1 / 4 with hy2
  have hy1_xi : xiStar + 1 / 4 ≤ y1 := le_max_right _ _
  have hy1_x : x ≤ y1 := le_max_left _ _
  have hcumul_gap : δN ≤ cumulN y2 - cumulN y1 := by
    unfold cumulN
    have hsplit : (∫ t in xiStar..y2, rhoU t) - (∫ t in xiStar..y1, rhoU t) =
        ∫ t in y1..y2, rhoU t := by
      have := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_rhoU le_rfl (by linarith : xiStar ≤ y1))
        (intervalIntegrable_rhoU (by linarith : xiStar ≤ y1) (by linarith : xiStar ≤ y2))
      linarith
    have hmono : ∫ _t in y1..y2, rhoU (xiStar + 1 / 4) ≤ ∫ t in y1..y2, rhoU t :=
      intervalIntegral.integral_mono_on (by linarith : y1 ≤ y2) intervalIntegrable_const
        (intervalIntegrable_rhoU (by linarith : xiStar ≤ y1) (by linarith : xiStar ≤ y2))
        fun t ht => rhoU_strictMonoOn.monotoneOn
          (show xiStar ≤ xiStar + 1 / 4 by linarith)
          (show xiStar ≤ t by linarith [ht.1])
          (by linarith [ht.1])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    rw [hδN]
    have : (1 / 2 : ℝ) * (∫ t in xiStar..y2, rhoU t) - (1 / 2 : ℝ) * (∫ t in xiStar..y1, rhoU t) =
        (1 / 2 : ℝ) * (∫ t in y1..y2, rhoU t) := by rw [← mul_sub, hsplit]
    rw [this]
    have : y2 - y1 = 1 / 4 := by rw [hy2]; ring
    rw [this] at hmono
    linarith
  have htail_eq : ∀ k : ℕ, 2 * Nsplit P0 c < k →
      UpperE1.chiTildeOf D.toOuterTipDatum P0 c (k : ℝ) = UpperE1.chiShOf D.toOuterStripDatum P0 c (k : ℝ) := by
    intro k hk_gt
    unfold UpperE1.chiTildeOf
    have hnot : ¬ (k : ℝ) ≤ 2 * (Nsplit P0 c : ℝ) := by push Not; exact_mod_cast hk_gt
    simp only [hnot, ↓reduceIte]
  have hshift_le : ∀ j : ℕ, |UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ) -
      UpperE1.chiShOf D.toOuterStripDatum P0 c ((j + 2 : ℕ) : ℝ)| ≤ 1 / 4 := by
    intro j
    by_cases hj2 : j + 2 ≤ 2 * Nsplit P0 c
    · have hS2 : ∑ k ∈ Finset.Icc 2 (2 * Nsplit P0 c),
          |UpperE1.chiTildeOf D.toOuterTipDatum P0 c (k : ℝ) -
            UpperE1.chiShOf D.toOuterStripDatum P0 c (k : ℝ)| ≤ 1 / 4 := by
        linarith [abs_nonneg (UpperE1.chi1Of D.toOuterTipDatum P0 c d -
          UpperE1.chiShOf D.toOuterStripDatum P0 c 1), hchi]
      exact (Finset.single_le_sum (f := fun k : ℕ =>
        |UpperE1.chiTildeOf D.toOuterTipDatum P0 c (k : ℝ) -
          UpperE1.chiShOf D.toOuterStripDatum P0 c (k : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_Icc.mpr ⟨by omega, hj2⟩)).trans hS2
    · rw [htail_eq (j + 2) (by omega), sub_self, abs_zero]; norm_num
  set k0 : ℕ := ⌈c * cumulN y1 + M + 1 / 4⌉₊ + 2 with hk0
  set m : ℕ := ⌊c * δN - 2 * M - 4⌋₊ with hm
  have hm_ge : c * δN - 2 * M - 5 ≤ (m : ℝ) := by
    by_cases hneg : c * δN - 2 * M - 4 ≤ 0
    · have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
    · push Not at hneg
      have := Nat.sub_one_lt_floor (c * δN - 2 * M - 4)
      rw [hm]; linarith
  have hk_in : ∀ i < m, y1 ≤ UpperE1.chiShOf D.toOuterStripDatum P0 c ((k0 + i : ℕ) : ℝ) ∧
      UpperE1.chiShOf D.toOuterStripDatum P0 c ((k0 + i : ℕ) : ℝ) ≤ y2 := by
    intro i hi
    have hpos_fl : 0 < c * δN - 2 * M - 4 := by
      by_contra hle; push Not at hle
      rw [hm, Nat.floor_eq_zero.mpr (by linarith)] at hi; omega
    have hi_le : (i : ℝ) + 1 ≤ c * δN - 2 * M - 4 := by
      have : (i + 1 : ℕ) ≤ m := hi
      have h1 : ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr this
      have h2 : (m : ℝ) ≤ c * δN - 2 * M - 4 := Nat.floor_le hpos_fl.le
      push_cast at h1; linarith
    have hk_low : c * cumulN y1 + M + 1 / 4 < ((k0 + i : ℕ) : ℝ) := by
      have h1 : c * cumulN y1 + M + 1 / 4 ≤ (⌈c * cumulN y1 + M + 1 / 4⌉₊ : ℝ) := Nat.le_ceil _
      rw [hk0]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
    have hk_hi : ((k0 + i : ℕ) : ℝ) < c * cumulN y2 - M + 1 / 4 := by
      have hnn : 0 ≤ c * cumulN y1 + M + 1 / 4 := by
        have : 0 ≤ cumulN y1 := by
          rw [← cumulN_xiStar]
          exact cumulN_strictMonoOn.monotoneOn le_rfl (show xiStar ≤ y1 by linarith) (by linarith)
        positivity
      have h1 : (⌈c * cumulN y1 + M + 1 / 4⌉₊ : ℝ) < (c * cumulN y1 + M + 1 / 4) + 1 :=
        Nat.ceil_lt_add_one hnn
      have hgap : c * δN ≤ c * cumulN y2 - c * cumulN y1 := by nlinarith [hcumul_gap, hc0]
      rw [hk0]; push_cast; linarith
    have hk1 : (1 : ℝ) ≤ ((k0 + i : ℕ) : ℝ) := by rw [hk0]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
    obtain ⟨hchi_gt, hMc_eq, _⟩ := UpperE1.chiShOf_spec D.toOuterStripDatum P0 hc0 hk1
    constructor
    · by_contra hlt; push Not at hlt
      have hNle : cumulN (UpperE1.chiShOf D.toOuterStripDatum P0 c ((k0 + i : ℕ) : ℝ)) ≤ cumulN y1 :=
        cumulN_strictMonoOn.monotoneOn hchi_gt.le (show xiStar ≤ y1 by linarith) hlt.le
      have hdle : D.dphi (delta P0 c) (UpperE1.chiShOf D.toOuterStripDatum P0 c ((k0 + i : ℕ) : ℝ)) / (2 * π) ≤ M :=
        div_le_div_of_nonneg_right (abs_le.mp (hd _ _ hchi_gt.le)).2 (by positivity)
      unfold UpperE1.McOf at hMc_eq
      nlinarith [mul_le_mul_of_nonneg_left hNle hc0.le]
    · unfold UpperE1.chiShOf
      refine csInf_le ⟨xiStar, fun z hz => hz.1⟩ ⟨by linarith, ?_⟩
      have hdge : -M ≤ D.dphi (delta P0 c) y2 / (2 * π) := by
        rw [hM, ← neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp (hd _ y2 (by linarith))).1 (by positivity)
      unfold UpperE1.McOf; linarith
  -- Contraction on the `m` indices `j = (k0 - 2) + i` (`i < m`)
  have hHP := (UpperE5.bdOf_pair_hasProdLocallyUniformlyOn D (P := P) hc0 hw).hasProd (x := (x : ℂ)) (by simp)
  set f : ℕ → ℂ := fun j => pairT (UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ))
    (OuterStrip.epsPrimeOf D P c (j + 2)) (x : ℂ) with hf
  have hf_le1 : ∀ j : ℕ, ‖f j‖ ≤ 1 := fun j =>
    norm_pairT_real_le_one (hw (j + 2) (by omega))
  set S : Finset ℕ := (Finset.range m).image (fun i => (k0 - 2) + i) with hS
  have hScard : S.card = m := by
    rw [hS, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hf_S : ∀ j ∈ S, ‖f j‖ ≤ ρ0 := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hidx : (k0 - 2) + i + 2 = k0 + i := by rw [hk0]; omega
    obtain ⟨hlo, hhi⟩ := hk_in i hi_lt
    have hsh_dist : |UpperE1.chiShOf D.toOuterStripDatum P0 c ((k0 + i : ℕ) : ℝ) - x| ≤ 7 / 4 := by
      have hξ1 : xiStar < 1 := xiStar_lt_one
      rw [abs_le]
      constructor
      · linarith
      · rcases le_total x (xiStar + 1 / 4) with hle | hge
        · have : y1 = xiStar + 1 / 4 := max_eq_right hle
          linarith
        · have : y1 = x := max_eq_left hge
          linarith
    have htilde_dist : |UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((((k0 - 2) + i + 2 : ℕ) : ℝ)) - x| ≤ 2 := by
      have hs := hshift_le ((k0 - 2) + i)
      rw [hidx] at hs ⊢
      have htri := abs_add_le
        (UpperE1.chiTildeOf D.toOuterTipDatum P0 c ((k0 + i : ℕ) : ℝ) -
          UpperE1.chiShOf D.toOuterStripDatum P0 c ((k0 + i : ℕ) : ℝ))
        (UpperE1.chiShOf D.toOuterStripDatum P0 c ((k0 + i : ℕ) : ℝ) - x)
      rw [sub_add_sub_cancel] at htri
      linarith
    exact norm_pairT_real_le_contraction htilde_dist (hw _ (by omega))
  have hprod_le : ‖∏' j, f j‖ ≤ ρ0 ^ m := by
    have hlim : Tendsto (fun n : ℕ => ‖∏ j ∈ Finset.range n, f j‖) atTop (𝓝 ‖∏' j, f j‖) :=
      hHP.tendsto_prod_nat.norm
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (k0 + m)] with n hn
    have hsub : S ⊆ Finset.range n := fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (by omega)
    rw [norm_prod, ← Finset.prod_sdiff hsub]
    have h1 : ∏ j ∈ Finset.range n \ S, ‖f j‖ ≤ 1 :=
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hf_le1 j)).trans (by simp)
    have h2 : ∏ j ∈ S, ‖f j‖ ≤ ρ0 ^ m := by
      calc ∏ j ∈ S, ‖f j‖ ≤ ∏ _j ∈ S, ρ0 :=
            Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) hf_S
        _ = ρ0 ^ S.card := Finset.prod_const ρ0
        _ = ρ0 ^ m := by rw [hScard]
    exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) h1).trans h2
  have h1 := norm_blaschkeT_real_le_one (UpperE1.chi1Of D.toOuterTipDatum P0 c d)
    (by simp : |((x : ℝ) : ℂ).im| ≤ 1 / 2)
  have hρ_exp : ρ0 ^ m ≤ C3 * Real.exp (-(κ3 * c)) := by
    rw [← Real.exp_log (pow_pos hρ0_pos m), Real.log_pow, hC3, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hκ3]
    nlinarith [hm_ge, hlog_neg]
  unfold OuterStrip.BDOf
  rw [norm_mul]
  exact (mul_le_mul h1 hprod_le (norm_nonneg _) zero_le_one).trans (by rw [one_mul]; exact hρ_exp)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.norm_BDOf_real_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_BDOf_real_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.norm_BDOf_real_global_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_BDOf_real_global_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE9
