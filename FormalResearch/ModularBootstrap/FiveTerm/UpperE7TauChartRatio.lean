module

public import Mathlib
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7DslopeC1

/-!
# FIVE-U package E7, part 93: the divided-slope log ratio of a perturbed chart

For `f, h : ℝ → ℝ` twice differentiable on an open set `U ⊇ S` (`S` convex), with `f' ≥ m > 0`, `|f'| ≤ M₁`, `|f''| ≤ M₂`, `|h'|, |h''| ≤ ε ≤ m/2` on `S`,
and `a ∈ S`, the quotient `dslope f a x / dslope (f + h) a x` is the chart defect of the pair `(f, f + h)` (here `f = τ`, `h = c⁻¹ Ψ_δ ∘ τ`):

* `dslope_ratio_value`: `|log dslope f a x - log dslope (f+h) a x| ≤ 2ε/m`;
* `dslope_ratio_deriv`: the log ratio has derivative `D x` (continuous in `x`) with `|D x| ≤ 4 (M₁ + M₂) ε / m²`.

Used for `tauChartFirstOf` (`a = χ'_1`) and, for the same chart pair, as the pointwise size of every site term of `tauChartSiteOf`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- `|dslope f a x| ≤ K` when `|f'| ≤ K` on a convex set containing `a, x`. -/
theorem abs_dslope_le {f f1 : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S) {K : ℝ}
    (hd : ∀ t ∈ S, HasDerivAt f (f1 t) t) (hb : ∀ t ∈ S, |f1 t| ≤ K) {a x : ℝ} (ha : a ∈ S) (hx : x ∈ S) :
    |dslope f a x| ≤ K := by
  by_cases hxa : x = a
  · subst hxa
    rw [dslope_same, (hd x ha).deriv]; exact hb x ha
  · rw [dslope_of_ne _ hxa, slope_def_field, abs_div]
    have hpos : 0 < |x - a| := abs_pos.2 (sub_ne_zero.2 hxa)
    rw [div_le_iff₀ hpos]
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f1) (s := S) (C := K)
      (fun t ht => (hd t ht).hasDerivWithinAt) (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht) hS ha hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    rw [abs_sub_comm] at this
    rwa [abs_sub_comm (f a) (f x)] at this

/-- The first-order Taylor remainder: `|f'(x)(x-a) - (f x - f a)| ≤ K (x-a)²` when `|f''| ≤ K` on a convex set containing `a, x`. -/
theorem taylor_remainder_le {f f1 f2 : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S) {K : ℝ}
    (hd1 : ∀ t ∈ S, HasDerivAt f (f1 t) t) (hd2 : ∀ t ∈ S, HasDerivAt f1 (f2 t) t) (hb : ∀ t ∈ S, |f2 t| ≤ K)
    {a x : ℝ} (ha : a ∈ S) (hx : x ∈ S) : |f1 x * (x - a) - (f x - f a)| ≤ K * (x - a) ^ 2 := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hb x hx)
  have hlip : ∀ t ∈ S, |f1 t - f1 x| ≤ K * |t - x| := by
    intro t ht
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f1) (f' := f2) (s := S) (C := K)
      (fun s hs => (hd2 s hs).hasDerivWithinAt) (fun s hs => by rw [Real.norm_eq_abs]; exact hb s hs) hS hx ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    exact this
  have hseg : ∀ t ∈ uIcc a x, t ∈ S := fun t ht => (Convex.ordConnected hS).uIcc_subset ha hx ht
  have hder : ∀ t ∈ uIcc a x, HasDerivWithinAt (fun s => f s - f1 x * s) (f1 t - f1 x) (uIcc a x) t := by
    intro t ht
    have := ((hd1 t (hseg t ht)).sub ((hasDerivAt_id t).const_mul (f1 x)))
    have e : f1 t - f1 x * 1 = f1 t - f1 x := by ring
    rw [e] at this
    exact this.hasDerivWithinAt
  have hbd : ∀ t ∈ uIcc a x, ‖f1 t - f1 x‖ ≤ K * |x - a| := by
    intro t ht
    rw [Real.norm_eq_abs]
    refine (hlip t (hseg t ht)).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    have := Set.abs_sub_right_of_mem_uIcc (a := a) (b := x) (c := t) ht
    rw [abs_sub_comm t x]
    exact this
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_uIcc a x) Set.left_mem_uIcc
    Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  have e : (f x - f1 x * x) - (f a - f1 x * a) = -(f1 x * (x - a) - (f x - f a)) := by ring
  rw [e, abs_neg] at this
  calc |f1 x * (x - a) - (f x - f a)| ≤ K * |x - a| * |x - a| := this
    _ = K * (x - a) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- `deriv (dslope f a)` is bounded by `K` where `|f''| ≤ K` (convex `S`, `U` open with `S ⊆ U`). -/
theorem abs_deriv_dslope_le {f f1 f2 : ℝ → ℝ} {U S : Set ℝ} (hU : IsOpen U) (hSU : S ⊆ U) (hS : Convex ℝ S) {K : ℝ}
    (hd1 : ∀ t ∈ U, HasDerivAt f (f1 t) t) (hd2 : ∀ t ∈ U, HasDerivAt f1 (f2 t) t) (hb : ∀ t ∈ S, |f2 t| ≤ K)
    {a x : ℝ} (ha : a ∈ S) (hx : x ∈ S) : |deriv (dslope f a) x| ≤ K := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hb x hx)
  by_cases hxa : x = a
  · subst hxa
    have h1 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z := by
      filter_upwards [hU.mem_nhds (hSU hx)] with z hz using (hd1 z hz).differentiableAt
    have hev : deriv f =ᶠ[𝓝 x] f1 := by
      filter_upwards [hU.mem_nhds (hSU hx)] with z hz using (hd1 z hz).deriv
    have h2 : HasDerivAt (deriv f) (f2 x) x := (hd2 x (hSU hx)).congr_of_eventuallyEq hev
    rw [(dslope_hasDerivAt_same h1 h2).deriv]
    have := hb x hx
    rw [abs_div]; simp only [abs_two]; linarith
  · have hne : x - a ≠ 0 := sub_ne_zero.2 hxa
    have hev : dslope f a =ᶠ[𝓝 x] fun z => (f z - f a) / (z - a) := by
      filter_upwards [isOpen_ne.mem_nhds (show x ∈ {z : ℝ | z ≠ a} from hxa)] with z hz
      rw [dslope_of_ne _ hz, slope_def_field]
    have hd : HasDerivAt (fun z => (f z - f a) / (z - a)) ((f1 x * (x - a) - (f x - f a) * 1) / (x - a) ^ 2) x :=
      ((hd1 x (hSU hx)).sub_const (f a)).div ((hasDerivAt_id x).sub_const a) hne
    rw [hev.deriv_eq, hd.deriv]
    have hpos : 0 < (x - a) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have := taylor_remainder_le hS (fun t ht => hd1 t (hSU ht)) (fun t ht => hd2 t (hSU ht)) hb ha hx
    simpa using this

/-- Additivity of `dslope` at a point of differentiability. -/
theorem dslope_add' {f h : ℝ → ℝ} {a : ℝ} (hf : DifferentiableAt ℝ f a) (hh : DifferentiableAt ℝ h a) :
    dslope (fun t => f t + h t) a = fun x => dslope f a x + dslope h a x := by
  funext x
  by_cases hxa : x = a
  · subst hxa
    rw [dslope_same, dslope_same, dslope_same]
    exact deriv_add hf hh
  · rw [dslope_of_ne _ hxa, dslope_of_ne _ hxa, dslope_of_ne _ hxa, slope_def_field, slope_def_field, slope_def_field]
    field_simp
    ring

/-- `dslope f a x ≥ m` when `f' ≥ m` on a convex set containing `a, x`. -/
theorem le_dslope_of_deriv_ge {f f1 : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S) {m : ℝ}
    (hd : ∀ t ∈ S, HasDerivAt f (f1 t) t) (hb : ∀ t ∈ S, m ≤ f1 t) {a x : ℝ} (ha : a ∈ S) (hx : x ∈ S) :
    m ≤ dslope f a x := by
  by_cases hxa : x = a
  · subst hxa
    rw [dslope_same, (hd x ha).deriv]; exact hb x ha
  · rw [dslope_of_ne _ hxa]
    have key : ∀ p q : ℝ, p ∈ S → q ∈ S → p < q → m ≤ slope f p q := by
      intro p q hp hq hpq
      have hsub : Icc p q ⊆ S := (Convex.ordConnected hS).out hp hq
      obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f f1 hpq
        (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht => hd t (hsub (Ioo_subset_Icc_self ht)))
      rw [slope_def_field, ← hξe]; exact hb ξ (hsub (Ioo_subset_Icc_self hξ))
    rcases lt_or_gt_of_ne hxa with hlt | hgt
    · rw [slope_comm]; exact key x a hx ha hlt
    · exact key a x ha hx hgt

/-- `log A - log B` is bounded by `|A - B| / min`. -/
theorem abs_log_sub_log_le {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {μ : ℝ} (hμ : 0 < μ) (hAμ : μ ≤ A) (hBμ : μ ≤ B) :
    |Real.log A - Real.log B| ≤ |A - B| / μ := by
  have h1 : Real.log A - Real.log B ≤ |A - B| / μ := by
    have := Real.log_le_sub_one_of_pos (div_pos hA hB)
    rw [Real.log_div hA.ne' hB.ne'] at this
    have e : A / B - 1 = (A - B) / B := by field_simp
    rw [e] at this
    refine this.trans ?_
    calc (A - B) / B ≤ |A - B| / B := div_le_div_of_nonneg_right (le_abs_self _) hB.le
      _ ≤ |A - B| / μ := div_le_div_of_nonneg_left (abs_nonneg _) hμ hBμ
  have h2 : Real.log B - Real.log A ≤ |A - B| / μ := by
    have := Real.log_le_sub_one_of_pos (div_pos hB hA)
    rw [Real.log_div hB.ne' hA.ne'] at this
    have e : B / A - 1 = (B - A) / A := by field_simp
    rw [e] at this
    refine this.trans ?_
    calc (B - A) / A ≤ |A - B| / A := div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _) hA.le
      _ ≤ |A - B| / μ := div_le_div_of_nonneg_left (abs_nonneg _) hμ hAμ
  rw [abs_le]; constructor <;> linarith

/-- **The chart-ratio lemma** (see the module docstring). -/
theorem dslope_ratio {f h f1 f2 h1 h2 : ℝ → ℝ} {U S : Set ℝ} (hU : IsOpen U) (hSU : S ⊆ U) (hS : Convex ℝ S)
    (hf1 : ∀ t ∈ U, HasDerivAt f (f1 t) t) (hf2 : ∀ t ∈ U, HasDerivAt f1 (f2 t) t)
    (hh1 : ∀ t ∈ U, HasDerivAt h (h1 t) t) (hh2 : ∀ t ∈ U, HasDerivAt h1 (h2 t) t)
    {m M1 M2 ε : ℝ} (hm : 0 < m) (hε : ε ≤ m / 2)
    (hlow : ∀ t ∈ S, m ≤ f1 t) (hup : ∀ t ∈ S, |f1 t| ≤ M1) (hb2 : ∀ t ∈ S, |f2 t| ≤ M2)
    (hb3 : ∀ t ∈ S, |h1 t| ≤ ε) (hb4 : ∀ t ∈ S, |h2 t| ≤ ε) {a : ℝ} (ha : a ∈ S) :
    ∃ D : ℝ → ℝ, ContinuousOn D S ∧ ∀ x ∈ S, 0 < dslope f a x ∧ 0 < dslope (fun t => f t + h t) a x ∧
      |Real.log (dslope f a x) - Real.log (dslope (fun t => f t + h t) a x)| ≤ 2 * ε / m ∧
      HasDerivAt (fun y => Real.log (dslope f a y) - Real.log (dslope (fun t => f t + h t) a y)) (D x) x ∧
      |D x| ≤ 2 * (M1 + M2) * ε / m ^ 2 := by
  have haU : a ∈ U := hSU ha
  have hfd : ∀ t ∈ U, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t := by
    intro t ht
    have hev : deriv f =ᶠ[𝓝 t] f1 := by
      filter_upwards [hU.mem_nhds ht] with z hz using (hf1 z hz).deriv
    exact ⟨(hf1 t ht).differentiableAt, ((hf2 t ht).congr_of_eventuallyEq hev).differentiableAt⟩
  have hhd : ∀ t ∈ U, DifferentiableAt ℝ h t ∧ DifferentiableAt ℝ (deriv h) t := by
    intro t ht
    have hev : deriv h =ᶠ[𝓝 t] h1 := by
      filter_upwards [hU.mem_nhds ht] with z hz using (hh1 z hz).deriv
    exact ⟨(hh1 t ht).differentiableAt, ((hh2 t ht).congr_of_eventuallyEq hev).differentiableAt⟩
  have hadd := dslope_add' (hfd a haU).1 (hhd a haU).1
  set A : ℝ → ℝ := dslope f a with hA
  set H : ℝ → ℝ := dslope h a with hH
  have hAH : dslope (fun t => f t + h t) a = fun x => A x + H x := hadd
  have hAm : ∀ x ∈ S, m ≤ A x := fun x hx => le_dslope_of_deriv_ge hS (fun t ht => hf1 t (hSU ht)) hlow ha hx
  have hHb : ∀ x ∈ S, |H x| ≤ ε := fun x hx => abs_dslope_le hS (fun t ht => hh1 t (hSU ht)) hb3 ha hx
  have hAb : ∀ x ∈ S, |A x| ≤ M1 := fun x hx => abs_dslope_le hS (fun t ht => hf1 t (hSU ht)) hup ha hx
  have hA'b : ∀ x ∈ S, |deriv A x| ≤ M2 := fun x hx => abs_deriv_dslope_le hU hSU hS hf1 hf2 hb2 ha hx
  have hH'b : ∀ x ∈ S, |deriv H x| ≤ ε := fun x hx => abs_deriv_dslope_le hU hSU hS hh1 hh2 hb4 ha hx
  have hBm : ∀ x ∈ S, m / 2 ≤ A x + H x := by
    intro x hx
    have := (abs_le.1 (hHb x hx)).1
    have := hAm x hx
    linarith
  have hc1 : ∀ x ∈ U, DifferentiableAt ℝ A x ∧ ContinuousAt (deriv A) x := fun x hx =>
    dslope_c1_at hU hfd haU hx
  have hc2 : ∀ x ∈ U, DifferentiableAt ℝ H x ∧ ContinuousAt (deriv H) x := fun x hx =>
    dslope_c1_at hU hhd haU hx
  refine ⟨fun x => deriv A x / A x - (deriv A x + deriv H x) / (A x + H x), ?_, fun x hx => ?_⟩
  · intro x hx
    have hxU := hSU hx
    have hApos : A x ≠ 0 := (lt_of_lt_of_le hm (hAm x hx)).ne'
    have hBpos : A x + H x ≠ 0 := (lt_of_lt_of_le (half_pos hm) (hBm x hx)).ne'
    refine ContinuousAt.continuousWithinAt ?_
    exact ((hc1 x hxU).2.div (hc1 x hxU).1.continuousAt hApos).sub
      (((hc1 x hxU).2.add (hc2 x hxU).2).div ((hc1 x hxU).1.continuousAt.add (hc2 x hxU).1.continuousAt) hBpos)
  · have hxU := hSU hx
    have hApos : 0 < A x := lt_of_lt_of_le hm (hAm x hx)
    have hBpos : 0 < A x + H x := lt_of_lt_of_le (half_pos hm) (hBm x hx)
    rw [hAH]
    refine ⟨hApos, hBpos, ?_, ?_, ?_⟩
    · have := abs_log_sub_log_le hApos hBpos (μ := m / 2) (half_pos hm) ((half_le_self hm.le).trans (hAm x hx)) (hBm x hx)
      refine this.trans ?_
      rw [show A x - (A x + H x) = -H x by ring, abs_neg]
      calc |H x| / (m / 2) ≤ ε / (m / 2) := div_le_div_of_nonneg_right (hHb x hx) (half_pos hm).le
        _ = 2 * ε / m := by field_simp
    · have h1 := ((hc1 x hxU).1.hasDerivAt.log hApos.ne')
      have h2 := (((hc1 x hxU).1.hasDerivAt.add (hc2 x hxU).1.hasDerivAt).log hBpos.ne')
      exact h1.sub h2
    · have e : deriv A x / A x - (deriv A x + deriv H x) / (A x + H x) =
          (deriv A x * H x - A x * deriv H x) / (A x * (A x + H x)) := by
        field_simp; ring
      show |deriv A x / A x - (deriv A x + deriv H x) / (A x + H x)| ≤ _
      rw [e, abs_div, abs_of_pos (mul_pos hApos hBpos), div_le_iff₀ (mul_pos hApos hBpos)]
      have h1 : |deriv A x * H x| ≤ M2 * ε := by
        rw [abs_mul]; exact mul_le_mul (hA'b x hx) (hHb x hx) (abs_nonneg _) ((abs_nonneg _).trans (hA'b x hx))
      have h2 : |A x * deriv H x| ≤ M1 * ε := by
        rw [abs_mul]; exact mul_le_mul (hAb x hx) (hH'b x hx) (abs_nonneg _) ((abs_nonneg _).trans (hAb x hx))
      have h3 : |deriv A x * H x - A x * deriv H x| ≤ (M1 + M2) * ε := by
        calc _ ≤ |deriv A x * H x| + |A x * deriv H x| := abs_sub _ _
          _ ≤ M2 * ε + M1 * ε := add_le_add h1 h2
          _ = (M1 + M2) * ε := by ring
      have hM : 0 ≤ (M1 + M2) * ε := (abs_nonneg _).trans h3
      have h4 : m * (m / 2) ≤ A x * (A x + H x) :=
        mul_le_mul (hAm x hx) (hBm x hx) (half_pos hm).le hApos.le
      have : 2 * (M1 + M2) * ε / m ^ 2 * (A x * (A x + H x)) ≥ (M1 + M2) * ε := by
        rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h4 hM]
      linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.dslope_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dslope_ratio

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
