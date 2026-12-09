module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PApproxFam

/-!
# Paper J, Phase III P5a: a one-step row difference of order `h³` from two expansions and continuity

Source: `thmB.tex` *Local residual* (the row difference `|D_{n+1} - D_n| ≤ C h^{m+2}` of the defect, `m = 1`).

`paf_rowdiff` is the abstract step of gap G4.  Let `f b v h` be a function of a parameter `b`, a base point `v ∈ [0, c₂]` and `h`
with

* a uniform order-3 expansion in `h` at the base point `v` (`H1`) and at the shifted base point `v + h` (`H2`),
* a pointwise bound `f = O(h²)` (`H3`), and
* continuity in `v` for fixed small `h > 0` (`H4`).

Then `f(u + h, h) - f(u, h) = O(h³)` uniformly.  The proof: by `H1` and `H3` the coefficients of `h⁰, h¹` of the expansion at
`v` vanish, so `f(v, h)/h² → d₂(v)` uniformly in `v`, and `d₂` is continuous (a uniform limit of the continuous
functions `f(·, h)/h²`, `H4`) hence uniformly continuous on `[0, c₂]`.  The expansion of the difference
`f(u + h, h) - f(u, h)` (`H2`, `H1`) has vanishing coefficients of `h⁰, h¹` by `H3`, and of `h²` because
`(f(u + h, h) - f(u, h))/h² = d₂(u + h) - d₂(u) + O(h) → 0`.  No differentiability of the coefficients is used: the
Lipschitz continuity of the `h²` coefficient is obtained from the *shifted* expansion (`H2`), whose uniform constants come from the
smoothness of the data.
-/

@[expose] public section

noncomputable section

open Set Finset Polynomial Filter Topology

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Engine

/-- `p(x) = x · divX(p)(x) + p₀`. -/
lemma eval_split (p : ℝ[X]) (x : ℝ) : p.eval x = (p.divX).eval x * x + p.coeff 0 := by
  conv_lhs => rw [← Polynomial.divX_mul_X_add p]
  simp

/-- A polynomial that is `O(hⁿ)` on `(0, δ)` has vanishing coefficients below degree `n`. -/
lemma poly_coeff_vanish : ∀ (n : ℕ) (p : ℝ[X]) (A δ : ℝ), 0 < δ →
    (∀ h : ℝ, 0 < h → h < δ → |p.eval h| ≤ A * h ^ n) → ∀ j < n, p.coeff j = 0
  | 0, _, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, p, A, δ, hδ, H, j, hj => by
      have h0 : p.coeff 0 = 0 := by
        have hb : Tendsto (fun h : ℝ => A * h ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
          have : Tendsto (fun h : ℝ => A * h ^ (n + 1)) (𝓝 0) (𝓝 (A * 0 ^ (n + 1))) :=
            (continuous_const.mul (continuous_pow _)).tendsto 0
          simpa using this.mono_left nhdsWithin_le_nhds
        have hlim : Tendsto (fun h : ℝ => p.eval h) (𝓝[>] 0) (𝓝 0) := by
          refine squeeze_zero_norm' ?_ hb
          filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
          simpa using H h hh.1 hh.2
        have hlim' : Tendsto (fun h : ℝ => p.eval h) (𝓝[>] 0) (𝓝 (p.eval 0)) :=
          (p.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
        have := tendsto_nhds_unique hlim' hlim
        rwa [← Polynomial.coeff_zero_eq_eval_zero] at this
      rcases j with _ | j
      · exact h0
      · have hq : ∀ h : ℝ, 0 < h → h < δ → |(p.divX).eval h| ≤ A * h ^ n := by
          intro h hh0 hh1
          have e := eval_split p h
          rw [h0, add_zero] at e
          have := H h hh0 hh1
          rw [e, abs_mul, abs_of_pos hh0, pow_succ] at this
          have h2 : |(p.divX).eval h| * h ≤ A * h ^ n * h := by linarith
          exact le_of_mul_le_mul_right h2 hh0
        have := poly_coeff_vanish n p.divX A δ hδ hq j (by omega)
        rwa [Polynomial.coeff_divX] at this

/-- `p(x) = p₂ x² + x³ r(x)` with `|r| ≤ (D + 1) C` when `p₀ = p₁ = 0`. -/
lemma poly_sq_repr {p : ℝ[X]} {D : ℕ} {C : ℝ} (hD : p.natDegree ≤ D) (hC : ∀ n, |p.coeff n| ≤ C)
    (h0 : p.coeff 0 = 0) (h1 : p.coeff 1 = 0) {x : ℝ} (hx : |x| ≤ 1) :
    |p.eval x - p.coeff 2 * x ^ 2| ≤ (D + 1) * C * |x| ^ 3 := by
  set r := p.divX.divX with hr
  set r1 := r.divX with hr1
  have e1 := eval_split p x
  have e2 := eval_split p.divX x
  have e3 := eval_split r x
  have c1 : (p.divX).coeff 0 = 0 := by rw [Polynomial.coeff_divX]; exact h1
  have c2 : r.coeff 0 = p.coeff 2 := by rw [hr, Polynomial.coeff_divX, Polynomial.coeff_divX]
  rw [h0, add_zero] at e1
  rw [c1, add_zero] at e2
  rw [c2] at e3
  have e : p.eval x - p.coeff 2 * x ^ 2 = x ^ 3 * r1.eval x := by
    rw [e1, e2, e3]; ring
  have hdeg : r1.natDegree ≤ D :=
    (Polynomial.natDegree_divX_le.trans (Polynomial.natDegree_divX_le.trans Polynomial.natDegree_divX_le)).trans hD
  have hcf : ∀ n, |r1.coeff n| ≤ C := fun n => by
    rw [hr1, hr, Polynomial.coeff_divX, Polynomial.coeff_divX, Polynomial.coeff_divX]; exact hC _
  have := eval_abs_le hdeg hcf hx
  rw [e, abs_mul, abs_pow]
  calc |x| ^ 3 * |r1.eval x| ≤ |x| ^ 3 * ((D + 1) * C) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- **A row difference of order `h³` from the expansions at `v` and `v + h`, the bound `O(h²)` and continuity in `v`.** -/
theorem paf_rowdiff {β : Type*} {T : Set β} {c1 c2 : ℝ} (hc12 : c1 < c2)
    {f : β → ℝ → ℝ → ℝ}
    (H1 : PAF (T ×ˢ Icc 0 c2) 3 (fun a h => f a.1 a.2 h))
    (H2 : PAF (T ×ˢ Icc 0 c1) 3 (fun a h => f a.1 (a.2 + h) h))
    (H3 : ∃ C δ : ℝ, 0 < δ ∧ ∀ b ∈ T, ∀ v ∈ Icc 0 c2, ∀ h : ℝ, 0 < h → h < δ → |f b v h| ≤ C * h ^ 2)
    (H4 : ∃ δ4 : ℝ, 0 < δ4 ∧ ∀ b ∈ T, ∀ h : ℝ, 0 < h → h < δ4 → ContinuousOn (fun v => f b v h) (Icc 0 c2)) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ b ∈ T, ∀ u ∈ Icc 0 c1, ∀ h : ℝ, 0 < h → h < δ →
      |f b (u + h) h - f b u h| ≤ C * h ^ 3 := by
  classical
  obtain ⟨D1, C1, K1, δ1, hC1, hK1, hδ1, hδ11, Hp1⟩ := H1.norm
  have H1' : PAF (T ×ˢ Icc 0 c1) 3 (fun a h => f a.1 a.2 h) :=
    H1.subset (prod_mono le_rfl (Icc_subset_Icc le_rfl hc12.le))
  have H21 := H2.sub H1'
  obtain ⟨D2, C2, K2, δ2, hC2, hK2, hδ2, hδ21, Hp2⟩ := H21.norm
  obtain ⟨C3, δ3, hδ3, H3'⟩ := H3
  obtain ⟨δ4, hδ4, H4'⟩ := H4
  choose! q hqd hqc hqr using Hp1
  choose! p hpd hpc hpr using Hp2
  set Cp : ℝ := K1 + (D1 + 1) * C1 with hCp
  have hCp0 : 0 ≤ Cp := by positivity
  set Cpp : ℝ := K2 + (D2 + 1) * C2 with hCpp
  have hCpp0 : 0 ≤ Cpp := by positivity
  -- Claim 1: `f(v, h)/h² → d₂(v)` uniformly
  have claim1 : ∀ b ∈ T, ∀ v ∈ Icc 0 c2, ∀ h : ℝ, 0 < h → h < min δ1 δ3 →
      |f b v h / h ^ 2 - (q (b, v)).coeff 2| ≤ Cp * h := by
    intro b hb v hv h hh0 hh
    have hmem : (b, v) ∈ T ×ˢ Icc 0 c2 := ⟨hb, hv⟩
    have hhδ1 : h < δ1 := lt_of_lt_of_le hh (min_le_left _ _)
    have hhδ3 : h < δ3 := lt_of_lt_of_le hh (min_le_right _ _)
    have hsmall : ∀ t : ℝ, 0 < t → t < min δ1 δ3 → |(q (b, v)).eval t| ≤ (C3 + K1) * t ^ 2 := by
      intro t ht0 ht
      have t1 : t < δ1 := lt_of_lt_of_le ht (min_le_left _ _)
      have t3 : t < δ3 := lt_of_lt_of_le ht (min_le_right _ _)
      have e1 := hqr (b, v) hmem t (by rw [abs_of_pos ht0]; exact t1)
      rw [abs_of_pos ht0] at e1
      have e2 := H3' b hb v hv t ht0 t3
      have t4 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht0.le (by linarith) (by norm_num)
      have : |(q (b, v)).eval t| ≤ |f b v t| + |f b v t - (q (b, v)).eval t| := by
        have := abs_sub (f b v t) (f b v t - (q (b, v)).eval t)
        rwa [sub_sub_cancel] at this
      nlinarith [mul_le_mul_of_nonneg_left t4 hK1]
    have hz := poly_coeff_vanish 2 (q (b, v)) (C3 + K1) (min δ1 δ3) (lt_min hδ1 hδ3) hsmall
    have h0 := hz 0 (by norm_num)
    have h1 := hz 1 (by norm_num)
    have hh1 : |h| ≤ 1 := by rw [abs_of_pos hh0]; linarith [min_le_left δ1 δ3]
    have r1 := poly_sq_repr (hqd (b, v) hmem) (hqc (b, v) hmem) h0 h1 hh1
    have e1 := hqr (b, v) hmem h (by rw [abs_of_pos hh0]; exact hhδ1)
    rw [abs_of_pos hh0] at e1 r1
    have h2 : 0 < h ^ 2 := by positivity
    have key : |f b v h - (q (b, v)).coeff 2 * h ^ 2| ≤ Cp * h ^ 3 := by
      calc _ ≤ |f b v h - (q (b, v)).eval h| + |(q (b, v)).eval h - (q (b, v)).coeff 2 * h ^ 2| := by
            have := abs_add_le (f b v h - (q (b, v)).eval h) ((q (b, v)).eval h - (q (b, v)).coeff 2 * h ^ 2)
            rwa [sub_add_sub_cancel] at this
        _ ≤ K1 * h ^ 3 + (D1 + 1) * C1 * h ^ 3 := add_le_add e1 r1
        _ = Cp * h ^ 3 := by rw [hCp]; ring
    have e : f b v h / h ^ 2 - (q (b, v)).coeff 2 = (f b v h - (q (b, v)).coeff 2 * h ^ 2) / h ^ 2 := by
      field_simp
    rw [e, abs_div, abs_of_pos h2, div_le_iff₀ h2]
    nlinarith [key]
  -- Claim 2: `d₂` is continuous (uniform limit of continuous functions)
  have claim2 : ∀ b ∈ T, ContinuousOn (fun v => (q (b, v)).coeff 2) (Icc 0 c2) := by
    intro b hb
    have hU : TendstoUniformlyOn (fun (h : ℝ) (v : ℝ) => f b v h / h ^ 2) (fun v => (q (b, v)).coeff 2)
        (𝓝[>] (0 : ℝ)) (Icc 0 c2) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hpos : 0 < min (min δ1 δ3) (ε / (Cp + 1)) := lt_min (lt_min hδ1 hδ3) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hpos] with h hh v hv
      have hh1 : h < min δ1 δ3 := lt_of_lt_of_le hh.2 (min_le_left _ _)
      have hh2 : h < ε / (Cp + 1) := lt_of_lt_of_le hh.2 (min_le_right _ _)
      have := claim1 b hb v hv h hh.1 hh1
      rw [Real.dist_eq, abs_sub_comm]
      rw [lt_div_iff₀ (by positivity)] at hh2
      nlinarith [this]
    refine hU.continuousOn (Filter.Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ4] with h hh
    exact (H4' b hb h hh.1 hh.2).div_const _
  -- the main estimate
  refine ⟨(D2 + 1) * C2 + K2, min δ2 1, lt_min hδ2 one_pos, fun b hb u hu h hh0 hh => ?_⟩
  have hmemu : (b, u) ∈ T ×ˢ Icc 0 c1 := ⟨hb, hu⟩
  have hhδ2 : h < δ2 := lt_of_lt_of_le hh (min_le_left _ _)
  have hh1 : h < 1 := lt_of_lt_of_le hh (min_le_right _ _)
  -- the coefficients of `p (b, u)` of order `0, 1, 2` vanish
  have hsmall : ∀ t : ℝ, 0 < t → t < min (min δ2 δ3) (min (c2 - c1) 1) →
      |(p (b, u)).eval t| ≤ (2 * C3 + K2) * t ^ 2 := by
    intro t ht0 ht
    have t2 : t < δ2 := lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _))
    have t3 : t < δ3 := lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_right _ _))
    have t4 : t < c2 - c1 := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
    have t5 : t < 1 := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
    have e1 := hpr (b, u) hmemu t (by rw [abs_of_pos ht0]; exact t2)
    rw [abs_of_pos ht0] at e1
    have a1 := H3' b hb u ⟨hu.1, hu.2.trans hc12.le⟩ t ht0 t3
    have a2 := H3' b hb (u + t) ⟨by linarith [hu.1], by linarith [hu.2]⟩ t ht0 t3
    have t6 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht0.le t5.le (by norm_num)
    have : |(p (b, u)).eval t| ≤ |f b (u + t) t - f b u t| + |f b (u + t) t - f b u t - (p (b, u)).eval t| := by
      have := abs_sub (f b (u + t) t - f b u t) (f b (u + t) t - f b u t - (p (b, u)).eval t)
      rwa [sub_sub_cancel] at this
    have e2 : |f b (u + t) t - f b u t| ≤ 2 * C3 * t ^ 2 := by
      calc _ ≤ |f b (u + t) t| + |f b u t| := abs_sub _ _
        _ ≤ 2 * C3 * t ^ 2 := by linarith
    simp only at e1
    nlinarith [mul_le_mul_of_nonneg_left t6 hK2]
  have hz := poly_coeff_vanish 2 (p (b, u)) (2 * C3 + K2) _
    (lt_min (lt_min hδ2 hδ3) (lt_min (sub_pos.mpr hc12) one_pos)) hsmall
  have h0 := hz 0 (by norm_num)
  have h1 := hz 1 (by norm_num)
  have hc2 : (p (b, u)).coeff 2 = 0 := by
    -- the coefficient of `h²` is the limit of the row difference divided by `h²`
    have hUC := (isCompact_Icc (a := (0 : ℝ)) (b := c2)).uniformContinuousOn_of_continuous (claim2 b hb)
    rw [Metric.uniformContinuousOn_iff] at hUC
    have hle : ∀ ε : ℝ, 0 < ε → |(p (b, u)).coeff 2| ≤ ε := by
      intro ε hε
      obtain ⟨η, hη, hηH⟩ := hUC (ε / 2) (by positivity)
      set m := min (min (min δ2 δ3) (min (c2 - c1) 1)) (min (min δ1 η) (ε / (4 * Cp + 2 * Cpp + 2))) with hm
      have hmpos : 0 < m := lt_min (lt_min (lt_min hδ2 hδ3) (lt_min (sub_pos.mpr hc12) one_pos))
        (lt_min (lt_min hδ1 hη) (by positivity))
      set t := m / 2 with ht
      have ht0 : 0 < t := by positivity
      have htm : t < m := by linarith
      have m1 : m ≤ min (min δ2 δ3) (min (c2 - c1) 1) := min_le_left _ _
      have m2 : m ≤ min (min δ1 η) (ε / (4 * Cp + 2 * Cpp + 2)) := min_le_right _ _
      have ht1 : t < min (min δ2 δ3) (min (c2 - c1) 1) := lt_of_lt_of_le htm m1
      have tδ2 : t < δ2 := lt_of_lt_of_le ht1 ((min_le_left _ _).trans (min_le_left _ _))
      have tδ3 : t < δ3 := lt_of_lt_of_le ht1 ((min_le_left _ _).trans (min_le_right _ _))
      have tc : t < c2 - c1 := lt_of_lt_of_le ht1 ((min_le_right _ _).trans (min_le_left _ _))
      have t1 : t < 1 := lt_of_lt_of_le ht1 ((min_le_right _ _).trans (min_le_right _ _))
      have tδ1 : t < δ1 := lt_of_lt_of_le htm (m2.trans ((min_le_left _ _).trans (min_le_left _ _)))
      have tη : t < η := lt_of_lt_of_le htm (m2.trans ((min_le_left _ _).trans (min_le_right _ _)))
      have tε : t < ε / (4 * Cp + 2 * Cpp + 2) := lt_of_lt_of_le htm (m2.trans (min_le_right _ _))
      have hu2 : u + t ∈ Icc 0 c2 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu1 : u ∈ Icc 0 c2 := ⟨hu.1, hu.2.trans hc12.le⟩
      have c1' := claim1 b hb (u + t) hu2 t ht0 (lt_min tδ1 tδ3)
      have c2' := claim1 b hb u hu1 t ht0 (lt_min tδ1 tδ3)
      have hd : dist (u + t) u < η := by rw [Real.dist_eq]; simpa [abs_of_pos ht0] using tη
      have hd2 := hηH (u + t) hu2 u hu1 hd
      rw [Real.dist_eq] at hd2
      -- the expansion of the difference
      have e1 := hpr (b, u) hmemu t (by rw [abs_of_pos ht0]; exact tδ2)
      rw [abs_of_pos ht0] at e1
      simp only at e1
      have r1 := poly_sq_repr (hpd (b, u) hmemu) (hpc (b, u) hmemu) h0 h1 (x := t) (by rw [abs_of_pos ht0]; exact t1.le)
      rw [abs_of_pos ht0] at r1
      have t2 : 0 < t ^ 2 := by positivity
      -- `|c| t² ≤ |F| + Cpp t³`
      set F := f b (u + t) t - f b u t with hF
      have k1 : |(p (b, u)).coeff 2| * t ^ 2 ≤ |F| + Cpp * t ^ 3 := by
        have a1 : |(p (b, u)).coeff 2 * t ^ 2| ≤ |(p (b, u)).eval t| + |(p (b, u)).eval t - (p (b, u)).coeff 2 * t ^ 2| := by
          have := abs_sub ((p (b, u)).eval t) ((p (b, u)).eval t - (p (b, u)).coeff 2 * t ^ 2)
          rwa [sub_sub_cancel] at this
        have a2 : |(p (b, u)).eval t| ≤ |F| + K2 * t ^ 3 := by
          have := abs_sub F (F - (p (b, u)).eval t)
          rw [sub_sub_cancel] at this
          linarith
        rw [abs_mul, abs_of_pos t2] at a1
        have : Cpp * t ^ 3 = K2 * t ^ 3 + (D2 + 1) * C2 * t ^ 3 := by rw [hCpp]; ring
        linarith
      -- `|F|/t² ≤ ε/2 + 2 Cp t`
      have k2 : |F| ≤ (ε / 2 + 2 * Cp * t) * t ^ 2 := by
        have e : F / t ^ 2 = (f b (u + t) t / t ^ 2 - (q (b, u + t)).coeff 2) + ((q (b, u + t)).coeff 2 - (q (b, u)).coeff 2)
            + ((q (b, u)).coeff 2 - f b u t / t ^ 2) := by
          rw [hF]; field_simp; ring
        have : |F / t ^ 2| ≤ ε / 2 + 2 * Cp * t := by
          rw [e]
          refine (abs_add_three _ _ _).trans ?_
          have x3 : |(q (b, u)).coeff 2 - f b u t / t ^ 2| ≤ Cp * t := by rw [abs_sub_comm]; exact c2'
          linarith [c1', x3, hd2]
        rw [abs_div, abs_of_pos t2, div_le_iff₀ t2] at this
        exact this
      have k3 : |(p (b, u)).coeff 2| ≤ ε / 2 + 2 * Cp * t + Cpp * t := by
        have e3 : Cpp * t ^ 3 = Cpp * t * t ^ 2 := by ring
        have : |(p (b, u)).coeff 2| * t ^ 2 ≤ (ε / 2 + 2 * Cp * t + Cpp * t) * t ^ 2 := by linarith [k1, k2, e3]
        exact le_of_mul_le_mul_right this t2
      have k4 : (2 * Cp + Cpp) * t ≤ ε / 2 := by
        have h5 : t * (4 * Cp + 2 * Cpp + 2) < ε := by rwa [lt_div_iff₀ (by positivity)] at tε
        linarith
      linarith
    exact abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => by linarith [hle ε hε])
  -- the final bound
  have r1 := poly_sq_repr (hpd (b, u) hmemu) (hpc (b, u) hmemu) h0 h1 (x := h) (by rw [abs_of_pos hh0]; exact hh1.le)
  rw [hc2, abs_of_pos hh0] at r1
  have e1 := hpr (b, u) hmemu h (by rw [abs_of_pos hh0]; exact hhδ2)
  rw [abs_of_pos hh0] at e1
  simp only at e1 r1
  have : |f b (u + h) h - f b u h| ≤ |f b (u + h) h - f b u h - (p (b, u)).eval h| + |(p (b, u)).eval h| := by
    have := abs_add_le (f b (u + h) h - f b u h - (p (b, u)).eval h) ((p (b, u)).eval h)
    rwa [sub_add_cancel] at this
  have r2 : |(p (b, u)).eval h| ≤ (D2 + 1) * C2 * h ^ 3 := by simpa using r1
  nlinarith

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.paf_rowdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paf_rowdiff

end FormalResearch.JacobiEigenvectors.Charts
