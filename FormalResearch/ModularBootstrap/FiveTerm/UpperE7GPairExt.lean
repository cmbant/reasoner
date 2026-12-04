module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauLip
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7DslopeC1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiDet

/-!
# FIVE-U package E7, part 75: `tauHat` is twice differentiable; the continuous extension of `GPair` over the chart sites

* `tauHat_d2`: at every `x > 0` with `τ(x) > -τ_0/4`, `τ̂` and `deriv τ̂` are differentiable (from `psiDelta_d2`).
* `GPairExt P c k x := 2 log λ - log((dslope τ̂ χ̃_k x)² / (dslope τ χ̃_k x)²)`: equal to `GPair` off the site `x = χ̃_k` (`gpair_eq_ext`), and `C¹` through
  it (`gpairExt_c1`: differentiable with derivative continuous), by `dslope_c1_at`.  This is the removable singularity of `GPair` at `Bad7`'s sites, with no
  continuity of `τ̂''` used.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`τ̂` is twice differentiable** wherever `x > 0` and `τ(x) > -τ_0/4`. -/
theorem tauHat_d2 : ∃ τ0 : ℝ, 0 < τ0 ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, 0 < x →
    -(τ0 / 4) < langerTau x → DifferentiableAt ℝ (tauHat P c) x ∧ DifferentiableAt ℝ (deriv (tauHat P c)) x := by
  obtain ⟨τ0, M0, hτ0, hM0, hψ⟩ := psiDelta_d2
  refine ⟨τ0, hτ0, fun P => ⟨(16 * P.Kδ) ^ 2 + 1, by nlinarith [sq_nonneg (16 * P.Kδ)], fun c hc x hx hxτ => ?_⟩⟩
  have hδ0 : 0 < delta P c := delta_pos P (by nlinarith [sq_nonneg (16 * P.Kδ), P.Kδ_pos])
  have hδ1 : delta P c < 1 / 4 := delta_lt_quarter P hc
  have hcont : ContinuousOn langerTau (Ioi 0) := (contDiffOn_langerTau 1).continuousOn
  have hnb : ∀ᶠ y in 𝓝 x, 0 < y ∧ -(τ0 / 4) < langerTau y := by
    have h1 : ∀ᶠ y in 𝓝 x, 0 < y := Ioi_mem_nhds hx
    have h2 : ∀ᶠ y in 𝓝 x, -(τ0 / 4) < langerTau y :=
      (hcont.continuousAt (Ioi_mem_nhds hx)).eventually (Ioi_mem_nhds hxτ)
    exact h1.and h2
  have hTd : ∀ y, 0 < y → -(τ0 / 4) < langerTau y → HasDerivAt (tauHat P c)
      (deriv langerTau y + c⁻¹ * (deriv (psiDelta (delta P c)) (langerTau y) * deriv langerTau y)) y := by
    intro y hy0 hyτ
    obtain ⟨hd1, -, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau y) hyτ
    have h1 := hd1.hasDerivAt.comp y (hasDerivAt_langerTau_pos hy0)
    exact (hasDerivAt_langerTau_pos hy0).add (h1.const_mul c⁻¹)
  refine ⟨(hTd x hx hxτ).differentiableAt, ?_⟩
  have hev : deriv (tauHat P c) =ᶠ[𝓝 x] fun y => deriv langerTau y +
      c⁻¹ * (deriv (psiDelta (delta P c)) (langerTau y) * deriv langerTau y) := by
    filter_upwards [hnb] with y hy using (hTd y hy.1 hy.2).deriv
  refine hev.differentiableAt_iff.2 ?_
  obtain ⟨-, hd2, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau x) hxτ
  have h1 := hd2.comp x (hasDerivAt_langerTau_pos hx).differentiableAt
  have h2 := h1.mul (hasDerivAt_deriv_langerTau hx).differentiableAt
  exact (hasDerivAt_deriv_langerTau hx).differentiableAt.add (h2.const_mul c⁻¹)

/-- The continuous extension of `GPair` over the site `x = χ̃_k`. -/
noncomputable def GPairExt (P : UpperParams) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  2 * Real.log (lam c) - Real.log (dslope (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) x ^ 2 /
    dslope langerTau (chiTilde P.toCutoffParams c (k : ℝ)) x ^ 2)

/-- `GPair = GPairExt` off the site. -/
theorem gpair_eq_ext (P : UpperParams) (c : ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ chiTilde P.toCutoffParams c (k : ℝ)) :
    GPair P c k x = GPairExt P c k x := by
  set y := chiTilde P.toCutoffParams c (k : ℝ) with hy
  have hne : x - y ≠ 0 := sub_ne_zero.2 hx
  unfold GPair GPairExt dHat dLan
  rw [← hy, dslope_of_ne _ hx, dslope_of_ne _ hx, slope_def_field, slope_def_field]
  congr 2
  field_simp

/-- **`C¹` of a log-ratio of two `C¹` nonvanishing functions** on an open set. -/
theorem c1_log_ratio {U : Set ℝ} (hU : IsOpen U) {A B : ℝ → ℝ}
    (hA : ∀ z ∈ U, DifferentiableAt ℝ A z ∧ ContinuousAt (deriv A) z ∧ A z ≠ 0)
    (hB : ∀ z ∈ U, DifferentiableAt ℝ B z ∧ ContinuousAt (deriv B) z ∧ B z ≠ 0) {x : ℝ} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun z => Real.log (A z ^ 2 / B z ^ 2)) x ∧
      ContinuousAt (deriv (fun z => Real.log (A z ^ 2 / B z ^ 2))) x := by
  have hd : ∀ z ∈ U, HasDerivAt (fun z => Real.log (A z ^ 2 / B z ^ 2))
      (2 * deriv A z / A z - 2 * deriv B z / B z) z := by
    intro z hz
    obtain ⟨dA, -, nA⟩ := hA z hz
    obtain ⟨dB, -, nB⟩ := hB z hz
    have h1 := (dA.hasDerivAt.pow 2).div (dB.hasDerivAt.pow 2) (pow_ne_zero 2 nB)
    have h2 := h1.log (div_ne_zero (pow_ne_zero 2 nA) (pow_ne_zero 2 nB))
    convert h2 using 1
    simp only [Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  refine ⟨(hd x hx).differentiableAt, ?_⟩
  have hev : deriv (fun z => Real.log (A z ^ 2 / B z ^ 2)) =ᶠ[𝓝 x] fun z => 2 * deriv A z / A z - 2 * deriv B z / B z := by
    filter_upwards [hU.mem_nhds hx] with z hz using (hd z hz).deriv
  refine ContinuousAt.congr ?_ hev.symm
  obtain ⟨dA, cA, nA⟩ := hA x hx
  obtain ⟨dB, cB, nB⟩ := hB x hx
  exact ((continuousAt_const.mul cA).div dA.continuousAt nA).sub ((continuousAt_const.mul cB).div dB.continuousAt nB)

theorem dslope_comm' (f : ℝ → ℝ) (a b : ℝ) : dslope f a b = dslope f b a := by
  by_cases h : a = b
  · rw [h]
  · rw [dslope_of_ne _ (Ne.symm h), dslope_of_ne _ h, slope_comm]

/-- On `[ξ_* - ρ, ξ_* + 2]` the divided slope of `τ̂` is positive (`τ̂' ≥ 1/4`, mean value theorem). -/
theorem dslope_pos_of_deriv_ge {f : ℝ → ℝ} {a b : ℝ} (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hq : ∀ t ∈ Icc a b, 1 / 4 ≤ deriv f t) {y z : ℝ} (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) : 0 < dslope f y z := by
  by_cases hzy : z = y
  · subst hzy; rw [dslope_same]; linarith [hq z hz]
  · have key : ∀ {p q : ℝ}, p ∈ Icc a b → q ∈ Icc a b → p < q → 0 < dslope f p q := by
      intro p q hp hq' hpq
      rw [dslope_of_ne _ hpq.ne', slope_def_field]
      have hsub : Icc p q ⊆ Icc a b := Icc_subset_Icc hp.1 hq'.2
      obtain ⟨t, ht, hdt⟩ := exists_deriv_eq_slope f hpq
        (fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (hsub (Ioo_subset_Icc_self hs))).differentiableWithinAt)
      have := hq t (hsub (Ioo_subset_Icc_self ht))
      rw [← hdt]
      linarith
    rcases lt_or_gt_of_ne hzy with h | h
    · rw [dslope_comm']; exact key hz hy h
    · exact key hy hz h

/-- **`GPairExt` is `C¹` through the sites**: for `x` and the site `χ̃_k` in `(ξ_* - ρ, ξ_* + 2)`, `GPairExt` is differentiable at `x` with `deriv GPairExt`
continuous at `x`. -/
theorem gpairExt_c1 (P : UpperParams) : ∃ ρ c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
    chiTilde P.toCutoffParams c (k : ℝ) ∈ Ioo (xiStar - ρ) (xiStar + 2) → ∀ x ∈ Ioo (xiStar - ρ) (xiStar + 2),
      DifferentiableAt ℝ (GPairExt P c k) x ∧ ContinuousAt (deriv (GPairExt P c k)) x := by
  obtain ⟨τ0, hτ0, hd2⟩ := tauHat_d2
  obtain ⟨c2, hc2, hd2c⟩ := hd2 P.toCutoffParams
  obtain ⟨ρa, M, c1a, hρa, hρaξ, hM, hc1a, hlip⟩ := tauHat_lip P.toCutoffParams
  obtain ⟨ρ1, hρ1, hρ1ξ, hnear⟩ := langerTau_near_tip (τ0 := τ0 / 2) (by positivity)
  have hxs := xiStar_pos
  refine ⟨min ρa ρ1, max c1a c2, lt_min hρa hρ1, lt_of_le_of_lt (min_le_left _ _) hρaξ, le_trans hc1a (le_max_left _ _),
    fun c hc k hy x hx => ?_⟩
  have hcA : c1a ≤ c := (le_max_left _ _).trans hc
  have hcB : c2 ≤ c := (le_max_right _ _).trans hc
  set ρ := min ρa ρ1 with hρ
  have hρa' : ρ ≤ ρa := min_le_left _ _
  have hρ1' : ρ ≤ ρ1 := min_le_right _ _
  set y := chiTilde P.toCutoffParams c (k : ℝ) with hydef
  set U : Set ℝ := Ioo (xiStar - ρ) (xiStar + 2) with hUdef
  have hU : IsOpen U := isOpen_Ioo
  have hUI : ∀ z ∈ U, z ∈ Icc (xiStar - ρa) (xiStar + 2) := fun z hz =>
    ⟨by linarith [hz.1], hz.2.le⟩
  have hpt : ∀ z ∈ U, 0 < z ∧ -(τ0 / 4) < langerTau z := by
    intro z hz
    have hz0 : 0 < z := by linarith [hz.1]
    refine ⟨hz0, ?_⟩
    rcases le_or_gt xiStar z with h | h
    · have := langerTau_strictMonoOn.monotoneOn (Set.mem_Ioi.2 hxs) (Set.mem_Ioi.2 hz0) h
      rw [langerTau_xiStar] at this
      linarith
    · have := (hnear z (by rw [abs_le]; constructor <;> linarith [hz.1])).1
      have h2 := (abs_lt.1 this).1
      linarith
  have hderiv : ∀ t ∈ Icc (xiStar - ρa) (xiStar + 2), DifferentiableAt ℝ (tauHat P.toCutoffParams c) t ∧
      1 / 4 ≤ deriv (tauHat P.toCutoffParams c) t := fun t ht => by
    obtain ⟨h1, h2, -⟩ := hlip c hcA t ht
    exact ⟨h1, h2⟩
  have hA : ∀ z ∈ U, DifferentiableAt ℝ (dslope (tauHat P.toCutoffParams c) y) z ∧
      ContinuousAt (deriv (dslope (tauHat P.toCutoffParams c) y)) z ∧ dslope (tauHat P.toCutoffParams c) y z ≠ 0 := by
    intro z hz
    obtain ⟨h1, h2⟩ := dslope_c1_at hU (f := tauHat P.toCutoffParams c) (fun w hw =>
      hd2c c hcB w (hpt w hw).1 (hpt w hw).2) hy hz
    exact ⟨h1, h2, (dslope_pos_of_deriv_ge (fun t ht => (hderiv t ht).1) (fun t ht => (hderiv t ht).2)
      (hUI y hy) (hUI z hz)).ne'⟩
  have hB : ∀ z ∈ U, DifferentiableAt ℝ (dslope langerTau y) z ∧
      ContinuousAt (deriv (dslope langerTau y)) z ∧ dslope langerTau y z ≠ 0 := by
    intro z hz
    have hlt : ∀ w ∈ U, DifferentiableAt ℝ langerTau w ∧ DifferentiableAt ℝ (deriv langerTau) w := fun w hw =>
      ⟨(hasDerivAt_langerTau_pos (hpt w hw).1).differentiableAt, (hasDerivAt_deriv_langerTau (hpt w hw).1).differentiableAt⟩
    obtain ⟨h1, h2⟩ := dslope_c1_at hU (f := langerTau) hlt hy hz
    refine ⟨h1, h2, ?_⟩
    have := langerD_pos (hpt z hz).1 (hpt y hy).1
    unfold langerD at this
    rw [dslope_comm'] at this
    exact this.ne'
  obtain ⟨h1, h2⟩ := c1_log_ratio hU hA hB hx
  have hG : GPairExt P c k = fun z => 2 * Real.log (lam c) - Real.log (dslope (tauHat P.toCutoffParams c) y z ^ 2 /
      dslope langerTau y z ^ 2) := rfl
  rw [hG]
  refine ⟨h1.const_sub _, ?_⟩
  have : deriv (fun z => 2 * Real.log (lam c) - Real.log (dslope (tauHat P.toCutoffParams c) y z ^ 2 /
      dslope langerTau y z ^ 2)) = fun z => -deriv (fun z => Real.log (dslope (tauHat P.toCutoffParams c) y z ^ 2 /
      dslope langerTau y z ^ 2)) z := funext fun z => deriv_const_sub _
  rw [this]
  exact h2.neg

/-- **Removable log singularity at a simple zero**: for `u ≠ a` and `f a = 0`, `log |f u| - log |u - a| = log |dslope f a u|`
(`Real.log` is `log |·|`; both sides are junk-free). -/
theorem log_sub_log_eq_dslope {f : ℝ → ℝ} {a u : ℝ} (hfa : f a = 0) (hu : u ≠ a) (hfu : f u ≠ 0) :
    Real.log (f u) - Real.log (u - a) = Real.log (dslope f a u) := by
  have hne : u - a ≠ 0 := sub_ne_zero.2 hu
  rw [dslope_of_ne _ hu, slope_def_field, hfa, sub_zero, Real.log_div hfu hne]

/-- **`C¹` of `log ∘ dslope f a`** where `dslope f a` does not vanish, on an open set where `f` is twice differentiable. -/
theorem c1_log_dslope {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x) {a : ℝ} (ha : a ∈ U)
    (hnz : ∀ x ∈ U, dslope f a x ≠ 0) {x : ℝ} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun z => Real.log (dslope f a z)) x ∧ ContinuousAt (deriv (fun z => Real.log (dslope f a z))) x := by
  have hd : ∀ z ∈ U, HasDerivAt (fun z => Real.log (dslope f a z)) (deriv (dslope f a) z / dslope f a z) z := fun z hz =>
    ((dslope_c1_at hU hf ha hz).1.hasDerivAt).log (hnz z hz)
  refine ⟨(hd x hx).differentiableAt, ?_⟩
  have hev : deriv (fun z => Real.log (dslope f a z)) =ᶠ[𝓝 x] fun z => deriv (dslope f a) z / dslope f a z := by
    filter_upwards [hU.mem_nhds hx] with z hz using (hd z hz).deriv
  exact ContinuousAt.congr ((dslope_c1_at hU hf ha hx).2.div (dslope_c1_at hU hf ha hx).1.continuousAt (hnz x hx)) hev.symm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.gpairExt_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gpairExt_c1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.gpair_eq_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gpair_eq_ext

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.c1_log_dslope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c1_log_dslope

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`τ̂` is twice differentiable** wherever `x > 0` and `τ(x) > -τ_0/4`. -/
theorem tauHat_d2Of (D : OuterTipDatum) : ∃ τ0 : ℝ, 0 < τ0 ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, 0 < x →
    -(τ0 / 4) < langerTau x → DifferentiableAt ℝ (tauHatOf D P c) x ∧ DifferentiableAt ℝ (deriv (tauHatOf D P c)) x := by
  obtain ⟨τ0, M0, hτ0, hM0, hψ⟩ := psiDeltaOf_d2 D
  refine ⟨τ0, hτ0, fun P => ⟨(16 * P.Kδ) ^ 2 + 1, by nlinarith [sq_nonneg (16 * P.Kδ)], fun c hc x hx hxτ => ?_⟩⟩
  have hδ0 : 0 < delta P c := delta_pos P (by nlinarith [sq_nonneg (16 * P.Kδ), P.Kδ_pos])
  have hδ1 : delta P c < 1 / 4 := delta_lt_quarter P hc
  have hcont : ContinuousOn langerTau (Ioi 0) := (contDiffOn_langerTau 1).continuousOn
  have hnb : ∀ᶠ y in 𝓝 x, 0 < y ∧ -(τ0 / 4) < langerTau y := by
    have h1 : ∀ᶠ y in 𝓝 x, 0 < y := Ioi_mem_nhds hx
    have h2 : ∀ᶠ y in 𝓝 x, -(τ0 / 4) < langerTau y :=
      (hcont.continuousAt (Ioi_mem_nhds hx)).eventually (Ioi_mem_nhds hxτ)
    exact h1.and h2
  have hTd : ∀ y, 0 < y → -(τ0 / 4) < langerTau y → HasDerivAt (tauHatOf D P c)
      (deriv langerTau y + c⁻¹ * (deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau y) * deriv langerTau y)) y := by
    intro y hy0 hyτ
    obtain ⟨hd1, -, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau y) hyτ
    have h1 := hd1.hasDerivAt.comp y (hasDerivAt_langerTau_pos hy0)
    exact (hasDerivAt_langerTau_pos hy0).add (h1.const_mul c⁻¹)
  refine ⟨(hTd x hx hxτ).differentiableAt, ?_⟩
  have hev : deriv (tauHatOf D P c) =ᶠ[𝓝 x] fun y => deriv langerTau y +
      c⁻¹ * (deriv (UpperE0.psiDeltaOf D (delta P c)) (langerTau y) * deriv langerTau y) := by
    filter_upwards [hnb] with y hy using (hTd y hy.1 hy.2).deriv
  refine hev.differentiableAt_iff.2 ?_
  obtain ⟨-, hd2, -, -⟩ := hψ (delta P c) hδ0 hδ1 (langerTau x) hxτ
  have h1 := hd2.comp x (hasDerivAt_langerTau_pos hx).differentiableAt
  have h2 := h1.mul (hasDerivAt_deriv_langerTau hx).differentiableAt
  exact (hasDerivAt_deriv_langerTau hx).differentiableAt.add (h2.const_mul c⁻¹)


/-- The continuous extension of `GPair` over the site `x = χ̃_k`. -/
noncomputable def GPairExtOf (D : OuterTipDatum) (P : UpperParams) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  2 * Real.log (lam c) - Real.log (dslope (tauHatOf D P.toCutoffParams c) (chiTildeOf D P.toCutoffParams c (k : ℝ)) x ^ 2 /
    dslope langerTau (chiTildeOf D P.toCutoffParams c (k : ℝ)) x ^ 2)


/-- **`GPairExt` is `C¹` through the sites**: for `x` and the site `χ̃_k` in `(ξ_* - ρ, ξ_* + 2)`, `GPairExt` is differentiable at `x` with `deriv GPairExt`
continuous at `x`. -/
theorem gpairExt_c1Of (D : OuterTipDatum) (P : UpperParams) : ∃ ρ c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
    chiTildeOf D P.toCutoffParams c (k : ℝ) ∈ Ioo (xiStar - ρ) (xiStar + 2) → ∀ x ∈ Ioo (xiStar - ρ) (xiStar + 2),
      DifferentiableAt ℝ (GPairExtOf D P c k) x ∧ ContinuousAt (deriv (GPairExtOf D P c k)) x := by
  obtain ⟨τ0, hτ0, hd2⟩ := tauHat_d2Of D
  obtain ⟨c2, hc2, hd2c⟩ := hd2 P.toCutoffParams
  obtain ⟨ρa, M, c1a, hρa, hρaξ, hM, hc1a, hlip⟩ := tauHat_lipOf D P.toCutoffParams
  obtain ⟨ρ1, hρ1, hρ1ξ, hnear⟩ := langerTau_near_tip (τ0 := τ0 / 2) (by positivity)
  have hxs := xiStar_pos
  refine ⟨min ρa ρ1, max c1a c2, lt_min hρa hρ1, lt_of_le_of_lt (min_le_left _ _) hρaξ, le_trans hc1a (le_max_left _ _),
    fun c hc k hy x hx => ?_⟩
  have hcA : c1a ≤ c := (le_max_left _ _).trans hc
  have hcB : c2 ≤ c := (le_max_right _ _).trans hc
  set ρ := min ρa ρ1 with hρ
  have hρa' : ρ ≤ ρa := min_le_left _ _
  have hρ1' : ρ ≤ ρ1 := min_le_right _ _
  set y := chiTildeOf D P.toCutoffParams c (k : ℝ) with hydef
  set U : Set ℝ := Ioo (xiStar - ρ) (xiStar + 2) with hUdef
  have hU : IsOpen U := isOpen_Ioo
  have hUI : ∀ z ∈ U, z ∈ Icc (xiStar - ρa) (xiStar + 2) := fun z hz =>
    ⟨by linarith [hz.1], hz.2.le⟩
  have hpt : ∀ z ∈ U, 0 < z ∧ -(τ0 / 4) < langerTau z := by
    intro z hz
    have hz0 : 0 < z := by linarith [hz.1]
    refine ⟨hz0, ?_⟩
    rcases le_or_gt xiStar z with h | h
    · have := langerTau_strictMonoOn.monotoneOn (Set.mem_Ioi.2 hxs) (Set.mem_Ioi.2 hz0) h
      rw [langerTau_xiStar] at this
      linarith
    · have := (hnear z (by rw [abs_le]; constructor <;> linarith [hz.1])).1
      have h2 := (abs_lt.1 this).1
      linarith
  have hderiv : ∀ t ∈ Icc (xiStar - ρa) (xiStar + 2), DifferentiableAt ℝ (tauHatOf D P.toCutoffParams c) t ∧
      1 / 4 ≤ deriv (tauHatOf D P.toCutoffParams c) t := fun t ht => by
    obtain ⟨h1, h2, -⟩ := hlip c hcA t ht
    exact ⟨h1, h2⟩
  have hA : ∀ z ∈ U, DifferentiableAt ℝ (dslope (tauHatOf D P.toCutoffParams c) y) z ∧
      ContinuousAt (deriv (dslope (tauHatOf D P.toCutoffParams c) y)) z ∧ dslope (tauHatOf D P.toCutoffParams c) y z ≠ 0 := by
    intro z hz
    obtain ⟨h1, h2⟩ := dslope_c1_at hU (f := tauHatOf D P.toCutoffParams c) (fun w hw =>
      hd2c c hcB w (hpt w hw).1 (hpt w hw).2) hy hz
    exact ⟨h1, h2, (dslope_pos_of_deriv_ge (fun t ht => (hderiv t ht).1) (fun t ht => (hderiv t ht).2)
      (hUI y hy) (hUI z hz)).ne'⟩
  have hB : ∀ z ∈ U, DifferentiableAt ℝ (dslope langerTau y) z ∧
      ContinuousAt (deriv (dslope langerTau y)) z ∧ dslope langerTau y z ≠ 0 := by
    intro z hz
    have hlt : ∀ w ∈ U, DifferentiableAt ℝ langerTau w ∧ DifferentiableAt ℝ (deriv langerTau) w := fun w hw =>
      ⟨(hasDerivAt_langerTau_pos (hpt w hw).1).differentiableAt, (hasDerivAt_deriv_langerTau (hpt w hw).1).differentiableAt⟩
    obtain ⟨h1, h2⟩ := dslope_c1_at hU (f := langerTau) hlt hy hz
    refine ⟨h1, h2, ?_⟩
    have := langerD_pos (hpt z hz).1 (hpt y hy).1
    unfold langerD at this
    rw [dslope_comm'] at this
    exact this.ne'
  obtain ⟨h1, h2⟩ := c1_log_ratio hU hA hB hx
  have hG : GPairExtOf D P c k = fun z => 2 * Real.log (lam c) - Real.log (dslope (tauHatOf D P.toCutoffParams c) y z ^ 2 /
      dslope langerTau y z ^ 2) := rfl
  rw [hG]
  refine ⟨h1.const_sub _, ?_⟩
  have : deriv (fun z => 2 * Real.log (lam c) - Real.log (dslope (tauHatOf D P.toCutoffParams c) y z ^ 2 /
      dslope langerTau y z ^ 2)) = fun z => -deriv (fun z => Real.log (dslope (tauHatOf D P.toCutoffParams c) y z ^ 2 /
      dslope langerTau y z ^ 2)) z := funext fun z => deriv_const_sub _
  rw [this]
  exact h2.neg


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_d2Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_d2Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.gpairExt_c1Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gpairExt_c1Of

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `GPair = GPairExt` off the site. -/
theorem gpair_eq_extOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) :
    GPairOf D P c k x = GPairExtOf D.toOuterTipDatum P c k x := by
  set y := chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) with hy
  have hne : x - y ≠ 0 := sub_ne_zero.2 hx
  unfold GPairOf GPairExtOf dHatOf dLanOf
  rw [← hy, dslope_of_ne _ hx, dslope_of_ne _ hx, slope_def_field, slope_def_field]
  congr 2
  field_simp


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.gpair_eq_extOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gpair_eq_extOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
