module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidIn
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidRel

/-!
# FIVE-U assembly A4, Mid cells: the `q_sub` mismatch between the point `x` and the node `χ̃_n`

`mid_q`: from `q_x amp_x = N_x`, `q_n amp_n = N_n` (the `C_sub` identities, `csubOf_term_eq`), the node-relative bound `N_rel`,
`qdiff_le` and the amplitude ratio `|amp_n/amp_x - 1| ≤ r ≤ 1/2`, with the *normalised size* `k_{q0}` of `N_n` against `amp_n · r_n`:
`|q_x - q_n| ≤ r_n (3/2 k_{q0}(8D + C_b(4η_v + 3η_A)) + C_b k_{q0} r)` and `|q_n| ≤ C_b k_{q0} r_n`.
Class: proved (pure arithmetic).
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidQ

open UpperA4MidIn UpperA4MidRel

theorem mid_q {qx qn Nx Nn ax an Cx Cn Cb D cm k vx vn Ax An ηv ηA r kq0 rn : ℝ}
    (hax : 0 < ax) (han : 0 < an) (hx : qx * ax = Nx) (hn : qn * an = Nn)
    (hNx : Nx = Cx * cm * ((k * vx) ^ (1 / 2 : ℝ) * Real.exp (-Ax)))
    (hNn : Nn = Cn * cm * ((k * vn) ^ (1 / 2 : ℝ) * Real.exp (-An)))
    (hcm : 0 ≤ cm) (hk : 0 < k) (hvn : 0 < vn) (hvx : 0 < vx) (hC : |Cx - Cn| ≤ D) (hCn : |Cn| ≤ Cb)
    (hv : |vx - vn| ≤ ηv * vn) (hηv : ηv ≤ 1) (hA : |Ax - An| ≤ ηA) (hηA : ηA ≤ 1)
    (hD : 0 ≤ D) (hCb : 0 ≤ Cb) (hηv0 : 0 ≤ ηv) (hηA0 : 0 ≤ ηA)
    (hr : |an / ax - 1| ≤ r) (hr1 : r ≤ 1 / 2) (_hr0 : 0 ≤ r)
    (hkq0 : cm * ((k * vn) ^ (1 / 2 : ℝ) * Real.exp (-An)) ≤ kq0 * (an * rn)) (hkq00 : 0 ≤ kq0) (hrn : 0 ≤ rn) :
    |qx - qn| ≤ rn * (3 / 2 * kq0 * (8 * D + Cb * (4 * ηv + 3 * ηA)) + Cb * kq0 * r) ∧ |qn| ≤ Cb * kq0 * rn := by
  have hS : 0 ≤ cm * ((k * vn) ^ (1 / 2 : ℝ) * Real.exp (-An)) := by positivity
  have hrel := N_rel hcm hk hvn hvx hC hCn hv hηv hA hηA
  rw [← hNx, ← hNn] at hrel
  have hqd := qdiff_le hax hx hn
  -- |Nx - Nn| / ax ≤ 3/2 |Nx - Nn| / an
  have hr2 : an / ax ≤ 3 / 2 := by
    have := (abs_le.mp hr).2; linarith only [this, hr1]
  have h1 : |Nx - Nn| / ax ≤ 3 / 2 * (|Nx - Nn| / an) := by
    have : |Nx - Nn| / ax = (|Nx - Nn| / an) * (an / ax) := by field_simp
    rw [this]
    nlinarith only [hr2, div_nonneg (abs_nonneg (Nx - Nn)) han.le]
  set S : ℝ := cm * ((k * vn) ^ (1 / 2 : ℝ) * Real.exp (-An)) with hSdef
  have hE : 0 ≤ 8 * D + Cb * (4 * ηv + 3 * ηA) := by positivity
  have h2 : |Nx - Nn| / an ≤ kq0 * rn * (8 * D + Cb * (4 * ηv + 3 * ηA)) := by
    rw [div_le_iff₀ han]
    calc |Nx - Nn| ≤ S * (8 * D + Cb * (4 * ηv + 3 * ηA)) := hrel
      _ ≤ kq0 * (an * rn) * (8 * D + Cb * (4 * ηv + 3 * ηA)) := mul_le_mul_of_nonneg_right hkq0 hE
      _ = kq0 * rn * (8 * D + Cb * (4 * ηv + 3 * ηA)) * an := by ring
  have hqn : |qn| ≤ Cb * kq0 * rn := by
    have : |Nn| ≤ Cb * S := by
      rw [hNn, abs_mul, abs_mul, abs_of_nonneg hcm]
      have : |(k * vn) ^ (1 / 2 : ℝ) * Real.exp (-An)| = (k * vn) ^ (1 / 2 : ℝ) * Real.exp (-An) :=
        abs_of_nonneg (by positivity)
      rw [this, hSdef]
      nlinarith only [hCn, hS, mul_nonneg hcm (show 0 ≤ (k * vn) ^ (1 / 2 : ℝ) * Real.exp (-An) by positivity)]
    have h3 : |qn| * an ≤ Cb * kq0 * rn * an := by
      have : |qn| * an = |Nn| := by rw [← hn, abs_mul, abs_of_pos han]
      rw [this]
      nlinarith only [‹|Nn| ≤ Cb * S›, hkq0, hCb, mul_le_mul_of_nonneg_left hkq0 hCb]
    exact le_of_mul_le_mul_right h3 han
  refine ⟨?_, hqn⟩
  have h4 : |qn| * |an / ax - 1| ≤ Cb * kq0 * rn * r := by
    exact mul_le_mul hqn hr (abs_nonneg _) (by positivity)
  calc |qx - qn| ≤ |Nx - Nn| / ax + |qn| * |an / ax - 1| := hqd
    _ ≤ 3 / 2 * (kq0 * rn * (8 * D + Cb * (4 * ηv + 3 * ηA))) + Cb * kq0 * rn * r := by
        have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 3 / 2 by norm_num)
        linarith only [h1, this, h4]
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidQ.mid_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_q


/-- **The size of `N_n` against `amp_n r_n`**: with `Φ_n = C_pre c^{1/3} 2^{-1/3} √π v^{-1/2}`, `C_pre ≥ c_0`, `Φ_n ≤ 2 amp_n R_n`,
`c^{-1/3}(2^{2/3} v)^{1/2} e^{-A} ≤ (2/(c_0 √π) · c^{-2/3}/τ) · amp_n R_n (1 - e^{-A})`, `A = 2^{2/3} τ v`. -/
theorem kq0_bound {c τ v R amp Cp c0 : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hv : 0 < v) (hR : 0 < R) (hamp : 0 < amp)
    (hc0 : 0 < c0) (hCp : c0 ≤ Cp)
    (hΦ : Cp * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ)) ≤ 2 * (amp * R)) :
    c ^ (-(1 / 3) : ℝ) * ((2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) ≤
      (2 / (c0 * Real.sqrt π) * (c ^ (-(2 / 3) : ℝ) / τ)) *
        (amp * (R * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))))) := by
  set A : ℝ := 2 ^ (2 / 3 : ℝ) * τ * v with hA
  have hA0 : 0 < A := by positivity
  have hsq : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have h2 : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := by positivity
  have h2' : (0 : ℝ) < 2 ^ (-(1 / 3) : ℝ) := by positivity
  have hv12 : 0 < v ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hv _
  have hvm : 0 < v ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hv _
  have hc13 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  have hcm : c ^ (-(1 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hc]; norm_num
  have hc23 : c ^ (-(2 / 3) : ℝ) = c ^ (-(1 / 3) : ℝ) * c ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_add hc]; norm_num
  have hvv : v ^ (1 / 2 : ℝ) * v ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add hv]; norm_num
  have h22 : (2 : ℝ) ^ (2 / 3 : ℝ) * 2 ^ (-(1 / 3) : ℝ) = 2 ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hmul : (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) = (2 ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ) :=
    Real.mul_rpow h2.le hv.le
  have h21 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) = 2 ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  -- exp A ≤ (1 - e^{-A}) / A
  have hex : Real.exp (-A) ≤ (1 - Real.exp (-A)) / A := by
    rw [le_div_iff₀ hA0]
    have := UpperA4MidRel.exp_mul_le A
    linarith only [this]
  set E : ℝ := Real.exp (-A) with hE
  set Q : ℝ := Cp * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ)) with hQ
  have hQ0 : c0 * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ)) ≤ Q := by
    rw [hQ]
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCp hc13.le) (by positivity)
  have hRlow : c0 * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ)) ≤ 2 * (amp * R) :=
    hQ0.trans hΦ
  -- key: 1/(amp R) ≤ 2/(c0 c^{1/3} 2^{-1/3} √π v^{-1/2})
  have hlhs : c ^ (-(1 / 3) : ℝ) * ((2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * E) ≤
      c ^ (-(1 / 3) : ℝ) * ((2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * ((1 - E) / A)) := by
    gcongr
  refine hlhs.trans ?_
  have hamR : 0 < amp * R := mul_pos hamp hR
  have h1E : 0 ≤ 1 - E := by
    have : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  -- rewrite both sides
  have hL : c ^ (-(1 / 3) : ℝ) * ((2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * ((1 - E) / A)) =
      (1 - E) * (c ^ (-(1 / 3) : ℝ) * 2 ^ (1 / 3 : ℝ) * v ^ (1 / 2 : ℝ) / A) := by
    rw [hmul, h21]; ring
  rw [hL]
  have hAeq : A = 2 ^ (2 / 3 : ℝ) * τ * v := hA
  have hkey : c ^ (-(1 / 3) : ℝ) * 2 ^ (1 / 3 : ℝ) * v ^ (1 / 2 : ℝ) / A ≤
      (2 / (c0 * Real.sqrt π) * (c ^ (-(2 / 3) : ℝ) / τ)) * (amp * R) := by
    -- amp R ≥ c0 c^{1/3} 2^{-1/3} √π v^{-1/2} / 2
    have h3 : c0 * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ)) / 2 ≤ amp * R := by
      linarith only [hRlow]
    have hpos : 0 ≤ 2 / (c0 * Real.sqrt π) * (c ^ (-(2 / 3) : ℝ) / τ) := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hpos)
    -- identity
    have hid : 2 / (c0 * Real.sqrt π) * (c ^ (-(2 / 3) : ℝ) / τ) *
        (c0 * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ)) / 2) =
        c ^ (-(1 / 3) : ℝ) * (2 ^ (-(1 / 3) : ℝ) * v ^ (-(1 / 2) : ℝ)) / τ := by
      rw [hc23]
      field_simp
      have : c ^ (-(1 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = 1 := hcm
      nlinarith only [this]
    rw [hid, hAeq]
    have : c ^ (-(1 / 3) : ℝ) * 2 ^ (1 / 3 : ℝ) * v ^ (1 / 2 : ℝ) / (2 ^ (2 / 3 : ℝ) * τ * v) =
        c ^ (-(1 / 3) : ℝ) * (2 ^ (-(1 / 3) : ℝ) * v ^ (-(1 / 2) : ℝ)) / τ := by
      have e1 : (2 : ℝ) ^ (1 / 3 : ℝ) = 2 ^ (2 / 3 : ℝ) * 2 ^ (-(1 / 3) : ℝ) := h22.symm
      have e2 : v = v ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hv]; norm_num
      have e3 : v ^ (-(1 / 2) : ℝ) * v ^ (1 / 2 : ℝ) = 1 := by rw [mul_comm]; exact hvv
      rw [e1]
      field_simp
      nlinarith only [e3, e2, hv12]
    rw [this]
  calc (1 - E) * (c ^ (-(1 / 3) : ℝ) * 2 ^ (1 / 3 : ℝ) * v ^ (1 / 2 : ℝ) / A) ≤
      (1 - E) * ((2 / (c0 * Real.sqrt π) * (c ^ (-(2 / 3) : ℝ) / τ)) * (amp * R)) :=
        mul_le_mul_of_nonneg_left hkey h1E
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidQ.kq0_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kq0_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidQ
