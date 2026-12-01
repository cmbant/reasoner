module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarE
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidQ
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidIn
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidArith

/-!
# FIVE-U assembly A4, Mid cells: the comparison with the node (`P_1`, `q_sub`, amplitude ratio)

With `w = δ n^{-2/3}` (`δ = |v - |a_n||`) every mismatch between the point `x` and the node `χ̃_n` is `≤ K w`:
* `amp_ratio_pt`: `|amp_n / amp_x - 1| ≤ 4(ε_x + ε_n) + K_r w` (band clause at `x` and at the node, `phi_ratio`, `R_ratio`, `amp_ratio_close`);
* `P1_pt`: `(1 + ε_x) R_x (1 - e^{-A_x}) ≤ r_n (1 + 4 ε_x + K_P w)`;
* `q_pt`: `|q_x - q_n| ≤ r_n (K_q C_s 4(ε_x + ε_n) + K_w w)`, `|q_n| ≤ C_s K_q r_n`.
Class: proved (pure real arithmetic).
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarQ

open UpperA4MidIn UpperA4MidArith UpperA4MidQ

theorem amp_ratio_pt {c v an ax ann Rx Rn Cx Cn εx εn K1 K2 C4 c0 w : ℝ}
    (hc : 0 < c) (hc0 : 0 < c0) (hCx : c0 ≤ Cx) (hCn : c0 ≤ Cn)
    (hC : |Cn - Cx| ≤ C4 * (K1 * w)) (hw : 0 ≤ w) (hC4 : 0 ≤ C4) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (han : 0 < an) (hv : 0 < v) (hvd : |v - an| ≤ 2 / 5 * w * an) (hη : 2 / 5 * w ≤ 1 / 2)
    (hax : 0 < ax) (hann : 0 < ann) (hRx : 0 < Rx) (hRn : 0 < Rn) (hεx : 0 ≤ εx) (hεn : 0 ≤ εn)
    (hx : |Cx * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ)) - ax * Rx| ≤ εx * (ax * Rx))
    (hn : |Cn * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * an ^ (-(1 / 2) : ℝ)) - ann * Rn| ≤
      εn * (ann * Rn))
    (hRr : |Rx / Rn - 1| ≤ 3 * (K2 * w))
    (hs : 2 * (C4 * (K1 * w) / c0) + 2 / 5 * w + 3 * (K2 * w) + εx + εn ≤ 1 / 8) :
    |ann / ax - 1| ≤ 4 * (εx + εn) + 4 * (2 * (C4 * (K1 * w) / c0) + 2 / 5 * w + 3 * (K2 * w)) := by
  have hcpos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  have hCx0 : 0 < Cx := lt_of_lt_of_le hc0 hCx
  have hΦx : 0 < Cx * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ)) := by
    have : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
    positivity
  have hr1 := phi_ratio hc hc0 hCx hCn hC (mul_nonneg hK1 hw) hC4 (hvn := han) (hvx := hv) (η := 2 / 5 * w) hvd hη
  have hb1 : 0 ≤ 2 * (C4 * (K1 * w) / c0) + 2 / 5 * w := by positivity
  have hb2 : 0 ≤ 3 * (K2 * w) := by positivity
  have h := amp_ratio_close (b1 := 2 * (C4 * (K1 * w) / c0) + 2 / 5 * w) (b2 := 3 * (K2 * w)) hax hann hRx hRn hΦx
    hεx hεn hb1 hb2 (by linarith only [hs]) hx hn hr1 hRr
  linarith only [h]

theorem P1_pt {Rx Rn Ax An εx uR ηA K2 KA w : ℝ} (hRn : 0 ≤ Rn) (hAn : 0 < An) (hε : 0 ≤ εx) (hε1 : εx ≤ 1)
    (hw : 0 ≤ w) (hK2 : 0 ≤ K2) (hKA : 0 ≤ KA) (hu : 0 ≤ uR) (hu1 : uR ≤ 1 / 3) (huw : uR ≤ K2 * w)
    (hηA : ηA ≤ KA * w) (hηA1 : ηA ≤ 1) (hRR : Rx ≤ Rn * Real.exp uR)
    (hA : |Ax - An| ≤ ηA * An) (hf : 0 ≤ 1 - Real.exp (-Ax)) :
    (1 + εx) * (Rx * (1 - Real.exp (-Ax))) ≤
      Rn * (1 - Real.exp (-An)) * (1 + 4 * εx + (12 * K2 + 4 * KA) * w) := by
  have h := P1_bound hRn hAn hε hε1 hu hu1 hηA1 hRR hA hf
  have hrn : 0 ≤ Rn * (1 - Real.exp (-An)) := by
    have : Real.exp (-An) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    exact mul_nonneg hRn (by linarith)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hrn)
  nlinarith only [huw, hηA]

theorem q_pt {qx qn Nx Nn ax ann Csx Csn Cs cm k vx vn Ax An ηA r kq0 rn Lc K1 Kq K3 Kr εx εn w : ℝ}
    (hax : 0 < ax) (hann : 0 < ann) (hx : qx * ax = Nx) (hn : qn * ann = Nn)
    (hNx : Nx = Csx * cm * ((k * vx) ^ (1 / 2 : ℝ) * Real.exp (-Ax)))
    (hNn : Nn = Csn * cm * ((k * vn) ^ (1 / 2 : ℝ) * Real.exp (-An)))
    (hcm : 0 ≤ cm) (hk : 0 < k) (hvn : 0 < vn) (hvx : 0 < vx)
    (hC : |Csx - Csn| ≤ Lc * (K1 * w)) (hCn : |Csn| ≤ Cs)
    (hv : |vx - vn| ≤ 2 / 5 * w * vn) (hη : 2 / 5 * w ≤ 1) (hA : |Ax - An| ≤ ηA) (hηA : ηA ≤ 1) (hηA0 : 0 ≤ ηA)
    (hLc : 0 ≤ Lc) (hK1 : 0 ≤ K1) (hw : 0 ≤ w) (hCs : 0 ≤ Cs)
    (hr : |ann / ax - 1| ≤ 4 * (εx + εn) + Kr * w) (hr1 : 4 * (εx + εn) + Kr * w ≤ 1 / 2) (hεx : 0 ≤ εx) (hεn : 0 ≤ εn)
    (hKr : 0 ≤ Kr)
    (hkq0 : cm * ((k * vn) ^ (1 / 2 : ℝ) * Real.exp (-An)) ≤ kq0 * (ann * rn)) (hkq00 : 0 ≤ kq0) (hrn : 0 ≤ rn)
    (hKq : kq0 ≤ Kq) (hKq0 : 0 ≤ Kq) (hkA : kq0 * ηA ≤ K3 * w) :
    |qx - qn| ≤ rn * (4 * Cs * Kq * (εx + εn) +
        (3 / 2 * (8 * Kq * Lc * K1 + 8 / 5 * Cs * Kq + 3 * Cs * K3) + Cs * Kq * Kr) * w) ∧
      |qn| ≤ Cs * Kq * rn := by
  have hr0 : 0 ≤ 4 * (εx + εn) + Kr * w := by positivity
  have hD0 : 0 ≤ Lc * (K1 * w) := by positivity
  obtain ⟨h1, h2⟩ := mid_q (Cb := Cs) (D := Lc * (K1 * w)) (ηv := 2 / 5 * w) (ηA := ηA) (r := 4 * (εx + εn) + Kr * w)
    hax hann hx hn hNx hNn hcm hk hvn hvx hC hCn hv hη hA hηA hD0 hCs (by positivity) hηA0 hr hr1 hr0 hkq0 hkq00 hrn
  refine ⟨h1.trans (mul_le_mul_of_nonneg_left ?_ hrn), h2.trans ?_⟩
  · have e1 : kq0 * (Lc * (K1 * w)) ≤ Kq * (Lc * (K1 * w)) := mul_le_mul_of_nonneg_right hKq hD0
    have e2 : kq0 * (2 / 5 * w) ≤ Kq * (2 / 5 * w) := mul_le_mul_of_nonneg_right hKq (by positivity)
    have e3 : kq0 * (4 * (εx + εn) + Kr * w) ≤ Kq * (4 * (εx + εn) + Kr * w) := mul_le_mul_of_nonneg_right hKq hr0
    have e4 : Cs * (kq0 * (4 * (εx + εn) + Kr * w)) ≤ Cs * (Kq * (4 * (εx + εn) + Kr * w)) :=
      mul_le_mul_of_nonneg_left e3 hCs
    have e5 : Cs * (kq0 * (2 / 5 * w)) ≤ Cs * (Kq * (2 / 5 * w)) := mul_le_mul_of_nonneg_left e2 hCs
    have e6 : Cs * (kq0 * ηA) ≤ Cs * (K3 * w) := mul_le_mul_of_nonneg_left hkA hCs
    nlinarith only [e1, e4, e5, e6]
  · nlinarith only [mul_le_mul_of_nonneg_left hKq (mul_nonneg hCs hrn)]

/-- The exponent mismatch `A_x - A_n` and the size of `kq0`: with `E = 2^{2/3} c^{-2/3} L δ (C_τ K_1 K_v + K_t)`,
`|A_x - A_n| ≤ E`, `|A_x - A_n| ≤ K_A w A_n`, `kq0 E ≤ K_3 w`, `kq0 ≤ K_q`. -/
theorem A_bounds {c nr v an δ τx τn dxn K1 Cτ kt Kt Kv L c0 : ℝ}
    (hc : 0 < c) (hnr : 1 ≤ nr) (hnc : nr ≤ c) (hL : 1 ≤ L) (hδ : 0 ≤ δ) (hK1 : 0 ≤ K1) (hCτ : 0 ≤ Cτ)
    (hkt : 0 < kt) (hKt : 0 ≤ Kt) (hKv : 0 ≤ Kv) (hc0 : 0 < c0)
    (hv : v ≤ Kv * nr ^ (2 / 3 : ℝ)) (hv0 : 0 ≤ v) (han : 5 / 2 * nr ^ (2 / 3 : ℝ) ≤ an)
    (hτn : kt * (c ^ (-(2 / 3) : ℝ) * L) ≤ τn) (hτn1 : τn ≤ Kt * (c ^ (-(2 / 3) : ℝ) * L))
    (hδd : |v - an| = δ) (hdx : dxn ≤ K1 * (δ * nr ^ (-(2 / 3) : ℝ)))
    (hτ : |τx - τn| ≤ Cτ * (c ^ (-(2 / 3) : ℝ) * L) * dxn) (hd0 : 0 ≤ dxn) :
    |2 ^ (2 / 3 : ℝ) * τx * v - 2 ^ (2 / 3 : ℝ) * τn * an| ≤
        2 ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) * L * δ * (Cτ * K1 * Kv + Kt) ∧
      |2 ^ (2 / 3 : ℝ) * τx * v - 2 ^ (2 / 3 : ℝ) * τn * an| ≤
        (Cτ * K1 * Kv + Kt) / (5 / 2 * kt) * (δ * nr ^ (-(2 / 3) : ℝ)) * (2 ^ (2 / 3 : ℝ) * τn * an) ∧
      2 / (c0 * Real.sqrt π) * (c ^ (-(2 / 3) : ℝ) / τn) *
          (2 ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) * L * δ * (Cτ * K1 * Kv + Kt)) ≤
        (2 / (c0 * Real.sqrt π * kt) * 2 ^ (2 / 3 : ℝ) * (Cτ * K1 * Kv + Kt)) * (δ * nr ^ (-(2 / 3) : ℝ)) ∧
      2 / (c0 * Real.sqrt π) * (c ^ (-(2 / 3) : ℝ) / τn) ≤ 2 / (c0 * Real.sqrt π * kt) := by
  have hnr0 : 0 < nr := by linarith
  have hp : 0 < nr ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hnr0 _
  have hpm : 0 < nr ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hnr0 _
  have hpp : nr ^ (2 / 3 : ℝ) * nr ^ (-(2 / 3) : ℝ) = 1 := by rw [← Real.rpow_add hnr0]; norm_num
  have hc23 : 0 < c ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hc _
  have hr23 : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have hsq : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hτn0 : 0 < τn := lt_of_lt_of_le (by positivity) hτn
  have han0 : 0 < an := by linarith
  have hcL : 0 ≤ c ^ (-(2 / 3) : ℝ) * L := by positivity
  have hA := A_diff τx τn v an
  rw [abs_of_nonneg hv0] at hA
  have hτ' : |τn| = τn := abs_of_pos hτn0
  rw [hτ'] at hA
  -- |τx - τn| v ≤ Cτ c23 L (K1 w) Kv nr^{2/3} = Cτ K1 Kv c23 L δ
  have h1 : |τx - τn| * v ≤ Cτ * K1 * Kv * (c ^ (-(2 / 3) : ℝ) * L * δ) := by
    have e1 : |τx - τn| ≤ Cτ * (c ^ (-(2 / 3) : ℝ) * L) * (K1 * (δ * nr ^ (-(2 / 3) : ℝ))) :=
      hτ.trans (mul_le_mul_of_nonneg_left hdx (by positivity))
    calc |τx - τn| * v ≤ (Cτ * (c ^ (-(2 / 3) : ℝ) * L) * (K1 * (δ * nr ^ (-(2 / 3) : ℝ)))) * (Kv * nr ^ (2 / 3 : ℝ)) :=
          mul_le_mul e1 hv hv0 (by positivity)
      _ = Cτ * K1 * Kv * (c ^ (-(2 / 3) : ℝ) * L * δ) * (nr ^ (2 / 3 : ℝ) * nr ^ (-(2 / 3) : ℝ)) := by ring
      _ = _ := by rw [hpp, mul_one]
  have h2 : τn * |v - an| ≤ Kt * (c ^ (-(2 / 3) : ℝ) * L * δ) := by
    rw [hδd]
    calc τn * δ ≤ (Kt * (c ^ (-(2 / 3) : ℝ) * L)) * δ := mul_le_mul_of_nonneg_right hτn1 hδ
      _ = _ := by ring
  have hE : |2 ^ (2 / 3 : ℝ) * τx * v - 2 ^ (2 / 3 : ℝ) * τn * an| ≤
      2 ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) * L * δ * (Cτ * K1 * Kv + Kt) := by
    refine hA.trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hr23.le
    nlinarith only [this]
  have hcn : c ^ (-(2 / 3) : ℝ) ≤ nr ^ (-(2 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hnr0 hnc (by norm_num)
  have hkq : c ^ (-(2 / 3) : ℝ) / τn ≤ 1 / (kt * L) := by
    rw [div_le_div_iff₀ hτn0 (by positivity)]
    nlinarith only [hτn, hc23, hL]
  refine ⟨hE, ?_, ?_, ?_⟩
  · refine hE.trans ?_
    have hAn : 2 ^ (2 / 3 : ℝ) * (kt * (c ^ (-(2 / 3) : ℝ) * L)) * (5 / 2 * nr ^ (2 / 3 : ℝ)) ≤
        2 ^ (2 / 3 : ℝ) * τn * an := by
      have h1' : kt * (c ^ (-(2 / 3) : ℝ) * L) * (5 / 2 * nr ^ (2 / 3 : ℝ)) ≤ τn * an :=
        mul_le_mul hτn han (by positivity) hτn0.le
      nlinarith only [mul_le_mul_of_nonneg_left h1' hr23.le]
    have hKA : 0 ≤ (Cτ * K1 * Kv + Kt) / (5 / 2 * kt) * (δ * nr ^ (-(2 / 3) : ℝ)) := by positivity
    have := mul_le_mul_of_nonneg_left hAn hKA
    have e : (Cτ * K1 * Kv + Kt) / (5 / 2 * kt) * (δ * nr ^ (-(2 / 3) : ℝ)) *
        (2 ^ (2 / 3 : ℝ) * (kt * (c ^ (-(2 / 3) : ℝ) * L)) * (5 / 2 * nr ^ (2 / 3 : ℝ))) =
        2 ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) * L * δ * (Cτ * K1 * Kv + Kt) := by
      calc _ = 2 ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) * L * δ * (Cτ * K1 * Kv + Kt) *
            (nr ^ (2 / 3 : ℝ) * nr ^ (-(2 / 3) : ℝ)) := by field_simp
        _ = _ := by rw [hpp, mul_one]
    nlinarith only [this, e]
  · have hk1 : 2 / (c0 * Real.sqrt π) * (c ^ (-(2 / 3) : ℝ) / τn) ≤ 2 / (c0 * Real.sqrt π) * (1 / (kt * L)) :=
      mul_le_mul_of_nonneg_left hkq (by positivity)
    have hEnn : 0 ≤ 2 ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) * L * δ * (Cτ * K1 * Kv + Kt) := by positivity
    calc 2 / (c0 * Real.sqrt π) * (c ^ (-(2 / 3) : ℝ) / τn) *
          (2 ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) * L * δ * (Cτ * K1 * Kv + Kt))
        ≤ 2 / (c0 * Real.sqrt π) * (1 / (kt * L)) *
          (2 ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) * L * δ * (Cτ * K1 * Kv + Kt)) := mul_le_mul_of_nonneg_right hk1 hEnn
      _ = (2 / (c0 * Real.sqrt π * kt) * 2 ^ (2 / 3 : ℝ) * (Cτ * K1 * Kv + Kt)) * (c ^ (-(2 / 3) : ℝ) * δ) := by
          field_simp
      _ ≤ (2 / (c0 * Real.sqrt π * kt) * 2 ^ (2 / 3 : ℝ) * (Cτ * K1 * Kv + Kt)) * (δ * nr ^ (-(2 / 3) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith only [mul_le_mul_of_nonneg_right hcn hδ]
  · calc 2 / (c0 * Real.sqrt π) * (c ^ (-(2 / 3) : ℝ) / τn) ≤ 2 / (c0 * Real.sqrt π) * (1 / (kt * L)) :=
          mul_le_mul_of_nonneg_left hkq (by positivity)
      _ ≤ 2 / (c0 * Real.sqrt π) * (1 / kt) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply one_div_le_one_div_of_le hkt
          nlinarith only [hL, hkt]
      _ = 2 / (c0 * Real.sqrt π * kt) := by field_simp

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarQ
