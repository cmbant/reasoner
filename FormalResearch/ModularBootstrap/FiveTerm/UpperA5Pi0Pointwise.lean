module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidBand
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidQsub
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4AiryCell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Real

/-! # A5: pointwise size of the middle-band heights (`cts:upper-vac`, `ctu:upper-transfer`)

For `n_0 < k ≤ N_split` and `ν_0` small: `coshm1Of D P c k ≤ C c^(-4/3) log c k^(4/3)` and
`coshm1Of D P c k ≤ C λ k^(2/3)`. Generalised over `D : UpperDatum` (`coshm1Of_mid_size`,
`pi_model_sizeOf`, `pi_model_size_bufOf`), with the Virasoro declarations re-derived from them.
Class: proved. -/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

lemma rpow_sq_a {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm]; norm_num

/-- The `S_2` bracket is `O(c^(-4/3) k^(4/3))`. -/
lemma S2_size {c k τ B : ℝ} (hc : 1 ≤ c) (hk : 1 ≤ k) (hτ : τ ≤ B * c ^ (-(2 / 3) : ℝ)) (hτ0 : 0 ≤ τ) :
    c ^ (-(2 / 3) : ℝ) * τ * k ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * k ^ (1 / 3 : ℝ) +
      c ^ (-(5 / 3) : ℝ) * k ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * k ≤
      (B + 3) * (c ^ (-(4 / 3) : ℝ) * k ^ (4 / 3 : ℝ)) := by
  have hc0 : 0 < c := by linarith
  have hk0 : 0 < k := by linarith
  have hB : 0 ≤ B * c ^ (-(2 / 3) : ℝ) := hτ0.trans hτ
  have hB0 : 0 ≤ B := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h (Real.rpow_pos_of_pos hc0 (-(2 / 3) : ℝ)); linarith
  have hkk : 1 ≤ k ^ (4 / 3 : ℝ) := Real.one_le_rpow hk (by norm_num)
  have hk1 : k ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)
  have hk2 : k ^ (1 / 3 : ℝ) ≤ k ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
  have hk3 : k ^ (2 / 3 : ℝ) ≤ k ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
  have hk4 : k ≤ k ^ (4 / 3 : ℝ) := by
    calc k = k ^ (1 : ℝ) := (Real.rpow_one k).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
  have hc1 : c ^ (-(5 / 3) : ℝ) ≤ c ^ (-(4 / 3) : ℝ) := Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
  have hc2 : c ^ (-2 : ℝ) ≤ c ^ (-(4 / 3) : ℝ) := Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
  have hcc : c ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) = c ^ (-(4 / 3) : ℝ) := by
    rw [← Real.rpow_add hc0]; norm_num
  have hp : 0 < c ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hkp : 0 < k ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hk0 _
  have t1 : c ^ (-(2 / 3) : ℝ) * τ * k ^ (-(2 / 3) : ℝ) ≤ B * (c ^ (-(4 / 3) : ℝ) * k ^ (4 / 3 : ℝ)) := by
    have h1 : c ^ (-(2 / 3) : ℝ) * τ ≤ c ^ (-(2 / 3) : ℝ) * (B * c ^ (-(2 / 3) : ℝ)) :=
      mul_le_mul_of_nonneg_left hτ (Real.rpow_nonneg hc0.le _)
    have h2 : c ^ (-(2 / 3) : ℝ) * (B * c ^ (-(2 / 3) : ℝ)) = B * c ^ (-(4 / 3) : ℝ) := by
      rw [← hcc]; ring
    have h3 : c ^ (-(2 / 3) : ℝ) * τ * k ^ (-(2 / 3) : ℝ) ≤ c ^ (-(2 / 3) : ℝ) * τ :=
      mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hc0.le _) hτ0) hk1
    have h4 : B * c ^ (-(4 / 3) : ℝ) ≤ B * (c ^ (-(4 / 3) : ℝ) * k ^ (4 / 3 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le hkk) hB0
      linarith only [this]
    linarith only [h1, h2, h3, h4]
  have t2 : c ^ (-(4 / 3) : ℝ) * k ^ (1 / 3 : ℝ) ≤ c ^ (-(4 / 3) : ℝ) * k ^ (4 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left hk2 hp.le
  have t3 : c ^ (-(5 / 3) : ℝ) * k ^ (2 / 3 : ℝ) ≤ c ^ (-(4 / 3) : ℝ) * k ^ (4 / 3 : ℝ) :=
    mul_le_mul hc1 hk3 (Real.rpow_nonneg hk0.le _) hp.le
  have t4 : c ^ (-2 : ℝ) * k ≤ c ^ (-(4 / 3) : ℝ) * k ^ (4 / 3 : ℝ) :=
    mul_le_mul hc2 hk4 hk0.le hp.le
  linarith only [t1, t2, t3, t4]

/-- The explicit pointwise size of the `C_I` buffers of `coshm1`, after multiplying by the model weight
`k^(-4/3)`: the seven monomials summed in the buffer sum bound. -/
noncomputable def bufSize (c lamv k : ℝ) : ℝ :=
  c ^ (-(4 / 3) : ℝ) * Real.log c * k ^ (-(2 / 3) : ℝ) +
    c ^ (-(4 / 3) : ℝ) * Real.log c * (c ^ (-(1 / 3) : ℝ) * k ^ (2 / 3 : ℝ)) +
    c ^ (-(4 / 3) : ℝ) * Real.log c * (lamv * k) + c ^ (-(4 / 3) : ℝ) * k ^ (1 / 3 : ℝ) +
    lamv * (c ^ (-1 : ℝ) * Real.log c) * k ^ (2 / 3 : ℝ) + c ^ (-(5 / 3) : ℝ) * k ^ (2 / 3 : ℝ) +
    c ^ (-2 : ℝ) * k

lemma buf_algebra {c k lamv R Θ τ CI Υ ΥM CR CL Cτ : ℝ} (hc : 1 < c) (hk : 1 ≤ k) (hlog : 1 ≤ Real.log c)
    (hlam : 0 ≤ lamv) (hRΘ0 : 0 ≤ R * Θ) (hΥ : 0 < Υ) (hΥM : Υ ≤ ΥM) (hCI : 0 ≤ CI)
    (hCR : 0 ≤ CR) (hCL : 0 ≤ CL) (hCτ : 0 ≤ Cτ)
    (h1 : R * Θ ≤ CR * (c ^ (-(4 / 3) : ℝ) * Real.log c * k ^ (4 / 3 : ℝ)))
    (h2 : R * Θ ≤ CL * (lamv * k ^ (2 / 3 : ℝ)))
    (hτ : τ ≤ Cτ * Real.log c * c ^ (-(2 / 3) : ℝ)) (hτ0 : 0 ≤ τ) :
    Υ * (CI * R * Θ * (k ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ) + lamv * k ^ (-(1 / 3) : ℝ) +
        c ^ (-1 : ℝ) * Real.log c) +
      CI * (c ^ (-(2 / 3) : ℝ) * τ * k ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * k ^ (1 / 3 : ℝ) +
        c ^ (-(5 / 3) : ℝ) * k ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * k)) ≤
      ΥM * CI * (CR + CL + Cτ + 1) * bufSize c lamv k := by
  have hc0 : 0 < c := by linarith
  have hk0 : 0 < k := by linarith
  have p1 : k ^ (4 / 3 : ℝ) * k ^ (-2 : ℝ) = k ^ (-(2 / 3) : ℝ) := by rw [← Real.rpow_add hk0]; norm_num
  have p2 : k ^ (4 / 3 : ℝ) * k ^ (-(2 / 3) : ℝ) = k ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hk0]; norm_num
  have p3 : k ^ (4 / 3 : ℝ) * k ^ (-(1 / 3) : ℝ) = k := by
    rw [← Real.rpow_add hk0]; norm_num
  have q1 : c ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) = c ^ (-(4 / 3) : ℝ) := by rw [← Real.rpow_add hc0]; norm_num
  have hcl := (Real.rpow_pos_of_pos hc0 (-(4 / 3) : ℝ))
  have hcl' := (Real.rpow_pos_of_pos hc0 (-(1 / 3) : ℝ))
  have hcm1 : 0 ≤ c ^ (-1 : ℝ) := (Real.rpow_pos_of_pos hc0 _).le
  have hk1 := (Real.rpow_pos_of_pos hk0 (-(2 / 3) : ℝ))
  have hk2 := (Real.rpow_pos_of_pos hk0 (2 / 3 : ℝ))
  have hk3 := (Real.rpow_pos_of_pos hk0 (1 / 3 : ℝ))
  have hkm2 := (Real.rpow_pos_of_pos hk0 (-2 : ℝ))
  have hkm3 := (Real.rpow_pos_of_pos hk0 (-(1 / 3) : ℝ))
  have hlg : 0 ≤ Real.log c := by linarith
  set E : ℝ := c ^ (-(4 / 3) : ℝ) * Real.log c with hE
  have hE0 : 0 ≤ E := by positivity
  -- S1 part
  have s1a : R * Θ * (k ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ) + lamv * k ^ (-(1 / 3) : ℝ)) ≤
      CR * (E * k ^ (-(2 / 3) : ℝ) + E * (c ^ (-(1 / 3) : ℝ) * k ^ (2 / 3 : ℝ)) + E * (lamv * k)) := by
    have hh := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ k ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ) +
      lamv * k ^ (-(1 / 3) : ℝ))
    refine hh.trans (le_of_eq ?_)
    have : E * k ^ (4 / 3 : ℝ) * (k ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ) + lamv * k ^ (-(1 / 3) : ℝ)) =
      E * (k ^ (4 / 3 : ℝ) * k ^ (-2 : ℝ)) + E * c ^ (-(1 / 3) : ℝ) * (k ^ (4 / 3 : ℝ) * k ^ (-(2 / 3) : ℝ)) +
        E * lamv * (k ^ (4 / 3 : ℝ) * k ^ (-(1 / 3) : ℝ)) := by ring
    rw [hE] at this ⊢
    rw [mul_assoc, this, p1, p2, p3]; ring
  have s1b : R * Θ * (c ^ (-1 : ℝ) * Real.log c) ≤ CL * (lamv * (c ^ (-1 : ℝ) * Real.log c) * k ^ (2 / 3 : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ c ^ (-1 : ℝ) * Real.log c)
    refine hh.trans (le_of_eq ?_); ring
  have s2 : c ^ (-(2 / 3) : ℝ) * τ * k ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * k ^ (1 / 3 : ℝ) +
        c ^ (-(5 / 3) : ℝ) * k ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * k ≤
      Cτ * (c ^ (-(4 / 3) : ℝ) * Real.log c * k ^ (-(2 / 3) : ℝ)) + c ^ (-(4 / 3) : ℝ) * k ^ (1 / 3 : ℝ) +
        c ^ (-(5 / 3) : ℝ) * k ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * k := by
    have hh := mul_le_mul_of_nonneg_left hτ (by positivity : 0 ≤ c ^ (-(2 / 3) : ℝ))
    have hh2 := mul_le_mul_of_nonneg_right hh hk1.le
    have : c ^ (-(2 / 3) : ℝ) * (Cτ * Real.log c * c ^ (-(2 / 3) : ℝ)) * k ^ (-(2 / 3) : ℝ) =
        Cτ * (c ^ (-(4 / 3) : ℝ) * Real.log c * k ^ (-(2 / 3) : ℝ)) := by
      rw [← q1]; ring
    linarith only [hh2, this]
  -- assemble
  have hm : ∀ {m1 m2 m3 m4 m5 m6 m7 : ℝ}, 0 ≤ m1 → 0 ≤ m2 → 0 ≤ m3 → 0 ≤ m4 → 0 ≤ m5 → 0 ≤ m6 → 0 ≤ m7 →
      CR * (m1 + m2 + m3) + CL * m5 + (Cτ * m1 + m4 + m6 + m7) ≤
        (CR + CL + Cτ + 1) * (m1 + m2 + m3 + m4 + m5 + m6 + m7) := by
    intro m1 m2 m3 m4 m5 m6 m7 a1 a2 a3 a4 a5 a6 a7
    nlinarith only [mul_nonneg hCL a1, mul_nonneg hCL a2, mul_nonneg hCL a3, mul_nonneg hCL a4, mul_nonneg hCL a6,
      mul_nonneg hCL a7, mul_nonneg hCτ a2, mul_nonneg hCτ a3, mul_nonneg hCτ a4, mul_nonneg hCτ a5,
      mul_nonneg hCτ a6, mul_nonneg hCτ a7, mul_nonneg hCR a4, mul_nonneg hCR a5, mul_nonneg hCR a6,
      mul_nonneg hCR a7, a1, a2, a3, a4, a5, a6, a7]
  have hmon : CR * (E * k ^ (-(2 / 3) : ℝ) + E * (c ^ (-(1 / 3) : ℝ) * k ^ (2 / 3 : ℝ)) + E * (lamv * k)) +
      CL * (lamv * (c ^ (-1 : ℝ) * Real.log c) * k ^ (2 / 3 : ℝ)) +
      (Cτ * (E * k ^ (-(2 / 3) : ℝ)) + c ^ (-(4 / 3) : ℝ) * k ^ (1 / 3 : ℝ) +
        c ^ (-(5 / 3) : ℝ) * k ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * k) ≤ (CR + CL + Cτ + 1) * bufSize c lamv k := by
    unfold bufSize
    rw [← hE]
    exact hm (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity)
  have hX : 0 ≤ CI * R * Θ * (k ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ) + lamv * k ^ (-(1 / 3) : ℝ) +
        c ^ (-1 : ℝ) * Real.log c) +
      CI * (c ^ (-(2 / 3) : ℝ) * τ * k ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * k ^ (1 / 3 : ℝ) +
        c ^ (-(5 / 3) : ℝ) * k ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * k) := by
    have e0 : CI * R * Θ = CI * (R * Θ) := by ring
    rw [e0]
    exact add_nonneg (mul_nonneg (mul_nonneg hCI hRΘ0) (by positivity)) (mul_nonneg hCI (by positivity))
  have hmain : CI * R * Θ * (k ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ) + lamv * k ^ (-(1 / 3) : ℝ) +
        c ^ (-1 : ℝ) * Real.log c) +
      CI * (c ^ (-(2 / 3) : ℝ) * τ * k ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * k ^ (1 / 3 : ℝ) +
        c ^ (-(5 / 3) : ℝ) * k ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * k) ≤
      CI * ((CR + CL + Cτ + 1) * bufSize c lamv k) := by
    have e : CI * R * Θ * (k ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ) + lamv * k ^ (-(1 / 3) : ℝ) +
        c ^ (-1 : ℝ) * Real.log c) = CI * (R * Θ * (k ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ) +
          lamv * k ^ (-(1 / 3) : ℝ)) + R * Θ * (c ^ (-1 : ℝ) * Real.log c)) := by ring
    rw [e, ← mul_add]
    have h3 : R * Θ * (k ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ) + lamv * k ^ (-(1 / 3) : ℝ)) +
        R * Θ * (c ^ (-1 : ℝ) * Real.log c) +
        (c ^ (-(2 / 3) : ℝ) * τ * k ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * k ^ (1 / 3 : ℝ) +
        c ^ (-(5 / 3) : ℝ) * k ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * k) ≤ (CR + CL + Cτ + 1) * bufSize c lamv k :=
      (add_le_add (add_le_add s1a s1b) s2).trans hmon
    nlinarith only [h3, hCI]
  calc _ ≤ ΥM * (CI * ((CR + CL + Cτ + 1) * bufSize c lamv k)) :=
        (mul_le_mul_of_nonneg_left hmain hΥ.le).trans (mul_le_mul_of_nonneg_right hΥM (hX.trans hmain))
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- General-weight pointwise size and buffer comparison of the middle-band heights `coshm1Of D`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem coshm1Of_mid_size (D : UpperDatum) : ∃ νM : ℝ, 0 < νM ∧ ∀ P : UpperParams, P.ν0 ≤ νM →
    ∃ C Cb c1 : ℝ, ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, P.n0 < k → k ≤ Nsplit P.toCutoffParams c →
      coshm1Of D P c k ≤ C * (c ^ (-(4 / 3) : ℝ) * Real.log c * (k : ℝ) ^ (4 / 3 : ℝ)) ∧
      coshm1Of D P c k ≤ C * (lam c * (k : ℝ) ^ (2 / 3 : ℝ)) ∧
      (0 ≤ Upsilon c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) k *
          (Rdel (delta P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
                (aOfX (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) * |airyZero k|))) -
            qSubOf D P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) ∧
        Upsilon c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) k *
          (Rdel (delta P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
                (aOfX (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) * |airyZero k|))) -
            qSubOf D P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) ≤ coshm1Of D P c k ∧
        coshm1Of D P c k - Upsilon c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) k *
          (Rdel (delta P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
                (aOfX (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) * |airyZero k|))) -
            qSubOf D P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))) ≤ Cb * bufSize c (lam c) (k : ℝ)) := by
  obtain ⟨Q, B3, B4, rW, hQ, hB3, hB4, hrW, hrW1, Cσ, hCσ, hfacts⟩ := mid_factsOf D
  obtain ⟨ΥM, hΥM, hups⟩ := upsilon_boundsOf D.toOuterTipDatum
  obtain ⟨cs, Cs', hcs, hCs', hsite⟩ := airySite_two_sided
  have hkt := kTip_pos
  have hpi := Real.pi_pos
  have hC1 : 0 < C1c := Real.cosh_pos _
  have hS1 : 0 < S1c + 1 := by
    have : 0 < S1c := Real.sinh_pos_iff.mpr (by have := xiStar_pos; positivity)
    linarith
  set Cy : ℝ := C1c * π * (S1c + 1) / 8 with hCy
  have hCy0 : 0 < Cy := by positivity
  have hkp : 0 < kTip ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hkt _
  have hkn : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hkt _
  have hkpn : kTip ^ (2 / 3 : ℝ) * kTip ^ (-(2 / 3) : ℝ) = 1 := by
    rw [← Real.rpow_add hkt]; norm_num
  set ustar : ℝ := min (min (rW / 8) (1 / (2 * Q * kTip ^ (2 / 3 : ℝ) + 1))) (1 / (ΥM * (84 * Cy + 1))) with hustar
  have hus0 : 0 < ustar := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hus1 : ustar ≤ rW / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hus2 : ustar ≤ 1 / (2 * Q * kTip ^ (2 / 3 : ℝ) + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hus3 : ustar ≤ 1 / (ΥM * (84 * Cy + 1)) := min_le_right _ _
  refine ⟨min (kTip / 10) (kTip * ustar ^ (3 / 2 : ℝ)), lt_min (by positivity) (by positivity),
    fun P hP0 => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP0.trans (min_le_left _ _)
  have hu : (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ ustar := by
    have h1 : P.ν0 / kTip ≤ ustar ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hkt]; have := hP0.trans (min_le_right _ _); linarith
    calc (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ (ustar ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by have := P.ν0_pos; positivity) h1 (by norm_num)
      _ = ustar := by rw [← Real.rpow_mul hus0.le]; norm_num
  have hsm : 4 * (P.ν0 / kTip) ^ (2 / 3 : ℝ) < rW := by linarith only [hu, hus1, hrW]
  have hK := P.Kδ_pos
  have hCI := P.one_le_CI
  obtain ⟨c1a, hc1a, hf⟩ := hfacts P.toCutoffParams hν hsm
  obtain ⟨c1u, hc1u, hup⟩ := hups P.toCutoffParams hν
  obtain ⟨c1m, hc1m, hm⟩ := mid_pointOf D.toOuterTipDatum P.toCutoffParams hν
  -- thresholds
  set M1 : ℝ := 3 * B4 * P.Kδ + 1 + kTip ^ (-(2 / 3) : ℝ) + 3 with hM1
  have hM10 : 0 < M1 := by positivity
  set M2 : ℝ := 3 * Cσ * P.Kδ + 3 with hM2
  have hM20 : 0 < M2 := by positivity
  set ε : ℝ := min (min (1 / (P.CI * M1)) (kTip ^ (-(2 / 3) : ℝ) / (P.CI * M2))) 1 with hε
  have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) one_pos
  obtain ⟨c1e, hc1e, he⟩ := small_zc 1 hε0
  obtain ⟨Cfin, hCfin⟩ : ∃ Cfin : ℝ, Cfin = max (ΥM * ((2 + P.CI * (5 + kTip ^ (-(2 / 3) : ℝ))) *
      (14 * Cy * Cs' * kTip ^ (-(2 / 3) : ℝ) * B4 * P.Kδ) + P.CI * (Cσ * P.Kδ + 3)))
      (ΥM * (42 * Cy * Cs' + 1)) := ⟨_, rfl⟩
  refine ⟨Cfin, ΥM * P.CI * (14 * Cy * Cs' * kTip ^ (-(2 / 3) : ℝ) * B4 * P.Kδ + (42 * Cy * Cs' + 1) +
      Cσ * P.Kδ + 1), max (max (max (max c1a c1u) c1m) (max c1e ((8 * P.Kδ) ^ 2 + 1)))
    (max (Real.exp (2 * Q / (B3 * P.Kδ)) + 1) 3), fun c hc k hk hkN => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hca, hcu⟩, hcm⟩, hce, hc8⟩, hcL, hc3⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (8 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hk2 : 2 ≤ k := by have := P.two_le_n0; omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨⟨hxi, hxW⟩, ⟨hτ0, hτu⟩, hq, hAlo, hAhi⟩ := hf c hca k hk2 hkN
  obtain ⟨hΥ0, hΥM'⟩ := hup c hcu k hk2 hkN
  obtain ⟨-, htau, hx2, hx3, hlams, -⟩ := hm c hcm k hk2 hkN
  have hr1 : chiTildeOf D.toOuterTipDatum P.toCutoffParams c k - xiStar ≤ 1 := by linarith only [hxW, hrW1]
  set x := chiTildeOf D.toOuterTipDatum P.toCutoffParams c k with hxdef
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδ4 := delta_le_quarter P.toCutoffParams hc8
  obtain ⟨hR0, -, hR7⟩ := Rdel_facts hxi hδ0 hδ4
  set R := Rdel (delta P.toCutoffParams c) x with hRdef
  set A : ℝ := 2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c (aOfX x) * |airyZero k| with hA
  have hA0 : 0 ≤ A := by positivity
  set zc : ℝ := c ^ (-(1 / 3) : ℝ) with hzc
  set zk : ℝ := (k : ℝ) ^ (1 / 3 : ℝ) with hzk
  have hzc0 : 0 < zc := Real.rpow_pos_of_pos hc0 _
  have hzk0 : 0 < zk := Real.rpow_pos_of_pos hk0 _
  have hzc1 : zc ≤ 1 := by have := he c hce; linarith only [this, hε, min_le_right (min (1 / (P.CI * M1)) (kTip ^ (-(2 / 3) : ℝ) / (P.CI * M2))) 1]
  have hzcε1 : zc ≤ 1 / (P.CI * M1) := by
    have := he c hce
    have h2 : ε ≤ 1 / (P.CI * M1) := (min_le_left _ _).trans (min_le_left _ _)
    linarith only [this, h2]
  have hzcε2 : zc ≤ kTip ^ (-(2 / 3) : ℝ) / (P.CI * M2) := by
    have := he c hce
    have h2 : ε ≤ kTip ^ (-(2 / 3) : ℝ) / (P.CI * M2) := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [this, h2]
  have hzc2 : c ^ (-(2 / 3) : ℝ) = zc ^ 2 := rpow_eq_pow hc0.le _ 2 _ (by norm_num)
  have hg2 : (zc * zk) ^ 2 = c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) := by
    rw [mul_pow, ← hzc2, ← rpow_eq_pow hk0.le (1 / 3 : ℝ) 2 (2 / 3) (by norm_num)]
  have hlam : lam c = kTip ^ (-(2 / 3) : ℝ) * zc ^ 2 := by rw [lam_eq hc0, hzc2]
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  -- λ k^{2/3} and g²
  have hZu : lam c * (k : ℝ) ^ (2 / 3 : ℝ) ≤ ustar := (lam_mul_rpow_le P.toCutoffParams hc0 hkN).trans hu
  have hZeq : lam c * (k : ℝ) ^ (2 / 3 : ℝ) = kTip ^ (-(2 / 3) : ℝ) * (zc * zk) ^ 2 := by
    rw [hg2, hlam, hzc2]
    have : (k : ℝ) ^ (2 / 3 : ℝ) = zk ^ 2 := rpow_eq_pow hk0.le (1 / 3 : ℝ) 2 _ (by norm_num)
    rw [this]; ring
  have hgu : (zc * zk) ^ 2 ≤ kTip ^ (2 / 3 : ℝ) * ustar := by
    have h1 : kTip ^ (-(2 / 3) : ℝ) * (zc * zk) ^ 2 ≤ ustar := hZeq ▸ hZu
    have h2 : (zc * zk) ^ 2 = kTip ^ (2 / 3 : ℝ) * (kTip ^ (-(2 / 3) : ℝ) * (zc * zk) ^ 2) := by
      rw [← mul_assoc, hkpn, one_mul]
    rw [h2]; exact mul_le_mul_of_nonneg_left h1 hkp.le
  -- q_sub ≤ R Θ
  set Θ : ℝ := 1 - Real.exp (-A) with hΘ
  have hex0 : 0 < Real.exp (-A) := Real.exp_pos _
  have hΘ0 : 0 ≤ Θ := by
    have : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hΘ1 : Θ ≤ 1 := by linarith
  have hΘA : Θ ≤ A := by have := Real.add_one_le_exp (-A); linarith
  have hlogL : 2 * Q ≤ B3 * (P.Kδ * Real.log c) := by
    have h1 : 2 * Q / (B3 * P.Kδ) ≤ Real.log c := by
      have : Real.exp (2 * Q / (B3 * P.Kδ)) ≤ c := by linarith only [hcL]
      calc 2 * Q / (B3 * P.Kδ) = Real.log (Real.exp (2 * Q / (B3 * P.Kδ))) := (Real.log_exp _).symm
        _ ≤ Real.log c := Real.log_le_log (Real.exp_pos _) this
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith only [h1]
  have hQg : Q * (zc * zk) ^ 2 ≤ 1 / 2 := by
    have h1 : Q * (zc * zk) ^ 2 ≤ Q * (kTip ^ (2 / 3 : ℝ) * ustar) := mul_le_mul_of_nonneg_left hgu hQ.le
    have h2 : Q * (kTip ^ (2 / 3 : ℝ) * ustar) ≤ 1 / 2 := by
      have h3 : ustar * (2 * Q * kTip ^ (2 / 3 : ℝ) + 1) ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hus2; exact hus2
      nlinarith only [h3, hus0, mul_pos hQ hkp]
    linarith only [h1, h2]
  have hqT : Q * (zc * zk) ^ 2 * Real.exp (-A) ≤ Θ :=
    qTheta hQ.le (by positivity) hQg hAlo hlogL hA0
  have hq' : |qSubOf D P.toCutoffParams c x| ≤ R * Θ := by
    refine hq.trans ?_
    calc Q * (zc * zk) ^ 2 * Real.exp (-A) * R ≤ Θ * R := mul_le_mul_of_nonneg_right hqT hR0.le
      _ = R * Θ := by ring
  -- log c ≤ 3 c^{1/3}
  have hlog3 : Real.log c ≤ 3 * c ^ (1 / 3 : ℝ) := by
    have := Real.log_le_rpow_div hc0.le (by norm_num : (0 : ℝ) < 1 / 3)
    have e : c ^ (1 / 3 : ℝ) / (1 / 3) = 3 * c ^ (1 / 3 : ℝ) := by ring
    linarith only [this, e]
  have hc13 : c ^ (1 / 3 : ℝ) * zc = 1 := by
    rw [hzc, ← Real.rpow_add hc0]; norm_num
  have hlogz : Real.log c * zc ^ 2 ≤ 3 * zc := by
    have h1 := mul_le_mul_of_nonneg_right hlog3 (sq_nonneg zc)
    have : 3 * c ^ (1 / 3 : ℝ) * zc ^ 2 = 3 * zc * (c ^ (1 / 3 : ℝ) * zc) := by ring
    rw [hc13] at this; linarith only [h1, this]
  have hlogc3 : c ^ (-1 : ℝ) * Real.log c ≤ 3 * zc := by
    have e1 : c ^ (-1 : ℝ) = zc ^ 3 := rpow_eq_pow hc0.le _ 3 _ (by norm_num)
    have h0 : 0 ≤ Real.log c := Real.log_nonneg hc1'.le
    rw [e1]
    have h1 : zc ^ 3 * Real.log c = zc * (Real.log c * zc ^ 2) := by ring
    have h2 : zc * (Real.log c * zc ^ 2) ≤ zc * (3 * zc) := mul_le_mul_of_nonneg_left hlogz hzc0.le
    nlinarith only [h1, h2, hzc1, hzc0]
  -- C_I Θ S_1 ≤ 1
  have hS1 : P.CI * Θ * ((k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
      lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c) ≤ 1 := by
    have h1 := S1_le (c := c) (k := (k : ℝ)) (Θ := Θ) (A := A) (B := B4 * (P.Kδ * Real.log c)) (Λ := lam c)
      hc1' hk1 hΘ0 hΘ1 hΘA hAhi (mul_nonneg hB4.le (mul_nonneg hK.le (Real.log_nonneg hc1'.le))) hlam0.le
    have h2 : B4 * (P.Kδ * Real.log c) * c ^ (-(2 / 3) : ℝ) ≤ 3 * B4 * P.Kδ * zc := by
      rw [hzc2]
      have := mul_le_mul_of_nonneg_left hlogz (by positivity : 0 ≤ B4 * P.Kδ)
      nlinarith only [this]
    have h3 : lam c ≤ kTip ^ (-(2 / 3) : ℝ) * zc := by
      rw [hlam]; exact mul_le_mul_of_nonneg_left (by nlinarith only [hzc1, hzc0]) hkn.le
    have h4 : B4 * (P.Kδ * Real.log c) * c ^ (-(2 / 3) : ℝ) + c ^ (-(1 / 3) : ℝ) + lam c + c ^ (-1 : ℝ) * Real.log c ≤
        M1 * zc := by
      rw [hM1]; nlinarith only [h2, h3, hlogc3, hzc0]
    have h5 : P.CI * (M1 * zc) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hzcε1 (by positivity : 0 ≤ P.CI * M1)
      rw [mul_one_div_cancel (by positivity)] at this
      linarith only [this]
    have h6 := mul_le_mul_of_nonneg_left (h1.trans h4) (by positivity : 0 ≤ P.CI)
    calc P.CI * Θ * _ = P.CI * (Θ * _) := by ring
      _ ≤ _ := h6
      _ ≤ 1 := h5
  -- C_I S_2 ≤ λ k^{2/3}
  obtain ⟨hS2p, hS2⟩ := S2_le (c := c) (k := (k : ℝ)) (τ := tauReg P.toCutoffParams c (aOfX x)) hc0 hk1
    (by have := (Nat.cast_le (α := ℝ)).mpr hkN
        have h2 : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by have := P.ν0_pos; positivity)
        have h3 : P.ν0 * c ≤ c := by have := P.ν0_lt_one; nlinarith only [this, hc0]
        linarith only [this, h2, h3]) hτ0.le hzc1
  have hS2' : P.CI * (c ^ (-(2 / 3) : ℝ) * tauReg P.toCutoffParams c (aOfX x) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
      c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) + c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) +
      c ^ (-2 : ℝ) * (k : ℝ)) ≤ lam c * (k : ℝ) ^ (2 / 3 : ℝ) := by
    have hτz : tauReg P.toCutoffParams c (aOfX x) ≤ 3 * Cσ * P.Kδ * zc := by
      refine hτu.trans ?_
      rw [hzc2]
      have := mul_le_mul_of_nonneg_left hlogz (by positivity : 0 ≤ Cσ * P.Kδ)
      nlinarith only [this]
    have h1 : (tauReg P.toCutoffParams c (aOfX x) + 3 * zc) ≤ M2 * zc := by rw [hM2]; nlinarith only [hτz]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (zc * zk) ^ 2)
    have h3 := mul_le_mul_of_nonneg_left (hS2.trans h2) (by positivity : 0 ≤ P.CI)
    have h4 : P.CI * ((zc * zk) ^ 2 * (M2 * zc)) = (zc * zk) ^ 2 * (P.CI * M2 * zc) := by ring
    have h5 : P.CI * M2 * zc ≤ kTip ^ (-(2 / 3) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hzcε2 (by positivity : 0 ≤ P.CI * M2)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith only [this]
    have h6 : (zc * zk) ^ 2 * (P.CI * M2 * zc) ≤ (zc * zk) ^ 2 * kTip ^ (-(2 / 3) : ℝ) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    rw [hZeq]
    linarith only [h3, h4, h6]
  -- assemble
  have hcosh := coshm1Of_mid_eq D P c k (by omega) hkN
  rw [← hxdef] at hcosh
  rw [← hRdef, ← hA, ← hΘ] at hcosh
  have hS1nn : 0 ≤ (k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
      lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c := by
    have h1 := Real.log_nonneg hc1'.le
    have h2 : 0 ≤ (k : ℝ) ^ (-2 : ℝ) := (Real.rpow_pos_of_pos hk0 _).le
    have h3 : 0 ≤ (k : ℝ) ^ (-(2 / 3) : ℝ) := (Real.rpow_pos_of_pos hk0 _).le
    have h4 : 0 ≤ (k : ℝ) ^ (-(1 / 3) : ℝ) := (Real.rpow_pos_of_pos hk0 _).le
    have h5 : 0 ≤ c ^ (-1 : ℝ) := (Real.rpow_pos_of_pos hc0 _).le
    exact add_nonneg (add_nonneg (add_nonneg h2 (mul_nonneg hzc0.le h3)) (mul_nonneg hlam0.le h4)) (mul_nonneg h5 h1)
  obtain ⟨hpos, hle⟩ := core_bounds hΥ0 hΥM' hR0 hΘ0 hΘ1 hq' hCI hS1nn hS2p hS1 hS2'
  rw [← hcosh] at hpos hle
  -- the size of R
  have hy2 := yOfX_sq_le' hxi hr1
  rw [← hCy] at hy2
  have hRx : R ≤ 7 * Cy * (x - xiStar) := by nlinarith only [hR7, hy2]
  have hs_up : airySite k ≤ Cs' * (k : ℝ) ^ (2 / 3 : ℝ) := (hsite k hk2).2
  have hRa : 3 * R + lam c * (k : ℝ) ^ (2 / 3 : ℝ) ≤ (42 * Cy * Cs' + 1) * (lam c * (k : ℝ) ^ (2 / 3 : ℝ)) := by
    have h1 : x - xiStar ≤ 2 * (lam c * (Cs' * (k : ℝ) ^ (2 / 3 : ℝ))) := by
      have := mul_le_mul_of_nonneg_left hs_up hlam0.le
      linarith only [hx2, this]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 7 * Cy)
    nlinarith only [hRx, h2]
  -- the new bounds
  have hlogge : 1 ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc0]; have := Real.exp_one_lt_d9; linarith only [this, hc3]
  have hP2 : coshm1Of D P c k ≤ ΥM * (42 * Cy * Cs' + 1) * (lam c * (k : ℝ) ^ (2 / 3 : ℝ)) := by
    refine hle.trans ?_
    have := mul_le_mul_of_nonneg_left hRa hΥM.le
    linarith only [this]
  have hg4 : (zc * zk) ^ 2 * (zc * zk) ^ 2 = c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (4 / 3 : ℝ) := by
    rw [hg2, ← sq, mul_pow, rpow_sq_a hc0.le, rpow_sq_a hk0.le]; norm_num
  have hRc : R ≤ 14 * Cy * Cs' * kTip ^ (-(2 / 3) : ℝ) * (zc * zk) ^ 2 := by
    have h1 : x - xiStar ≤ 2 * (lam c * (Cs' * (k : ℝ) ^ (2 / 3 : ℝ))) := by
      have := mul_le_mul_of_nonneg_left hs_up hlam0.le
      linarith only [hx2, this]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 7 * Cy)
    have h3 : 7 * Cy * (2 * (lam c * (Cs' * (k : ℝ) ^ (2 / 3 : ℝ)))) =
        14 * Cy * Cs' * kTip ^ (-(2 / 3) : ℝ) * (zc * zk) ^ 2 := by
      rw [show lam c * (Cs' * (k : ℝ) ^ (2 / 3 : ℝ)) = Cs' * (lam c * (k : ℝ) ^ (2 / 3 : ℝ)) by ring, hZeq]
      ring
    linarith only [hRx, h2, h3]
  have hg0 : 0 ≤ (zc * zk) ^ 2 := by positivity
  have hRΘ : R * Θ ≤ 14 * Cy * Cs' * kTip ^ (-(2 / 3) : ℝ) * B4 * P.Kδ *
      (c ^ (-(4 / 3) : ℝ) * Real.log c * (k : ℝ) ^ (4 / 3 : ℝ)) := by
    have h1 : Θ ≤ B4 * (P.Kδ * Real.log c) * (zc * zk) ^ 2 := hΘA.trans hAhi
    have h2 := mul_le_mul hRc h1 hΘ0 (by positivity)
    have h3 : 14 * Cy * Cs' * kTip ^ (-(2 / 3) : ℝ) * (zc * zk) ^ 2 * (B4 * (P.Kδ * Real.log c) * (zc * zk) ^ 2) =
        14 * Cy * Cs' * kTip ^ (-(2 / 3) : ℝ) * B4 * P.Kδ * Real.log c *
          ((zc * zk) ^ 2 * (zc * zk) ^ 2) := by ring
    rw [h3, hg4] at h2
    linarith only [h2]
  have hlamle : lam c ≤ kTip ^ (-(2 / 3) : ℝ) := by
    rw [hlam]
    have : zc ^ 2 ≤ 1 := by nlinarith only [hzc1, hzc0]
    nlinarith only [this, hkn]
  have hS1b : (k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
      lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c ≤ 5 + kTip ^ (-(2 / 3) : ℝ) := by
    have a1 : (k : ℝ) ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
    have a2 : c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ 1 := by
      have := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num : -(2 / 3 : ℝ) ≤ 0)
      have h0 := (Real.rpow_pos_of_pos hk0 (-(2 / 3) : ℝ)).le
      calc _ ≤ 1 * 1 := mul_le_mul hzc1 this h0 zero_le_one
        _ = 1 := one_mul 1
    have a3 : lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) ≤ kTip ^ (-(2 / 3) : ℝ) := by
      have := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num : -(1 / 3 : ℝ) ≤ 0)
      exact (mul_le_of_le_one_right hlam0.le this).trans hlamle
    linarith only [a1, a2, a3, hlogc3, hzc1]
  have hS2b : P.CI * (c ^ (-(2 / 3) : ℝ) * tauReg P.toCutoffParams c (aOfX x) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
      c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) + c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) +
      c ^ (-2 : ℝ) * (k : ℝ)) ≤ P.CI * ((Cσ * P.Kδ + 3) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c * (k : ℝ) ^ (4 / 3 : ℝ))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := S2_size (c := c) (k := (k : ℝ)) (τ := tauReg P.toCutoffParams c (aOfX x))
      (B := Cσ * (P.Kδ * Real.log c)) hc1'.le hk1 hτu hτ0.le
    refine h.trans ?_
    have hG : 0 ≤ c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (4 / 3 : ℝ) := by positivity
    have : (Cσ * (P.Kδ * Real.log c) + 3) ≤ (Cσ * P.Kδ + 3) * Real.log c := by
      nlinarith only [hlogge, mul_pos hCσ hK]
    calc (Cσ * (P.Kδ * Real.log c) + 3) * (c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (4 / 3 : ℝ))
        ≤ (Cσ * P.Kδ + 3) * Real.log c * (c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right this hG
      _ = _ := by ring
  have hΘR : 0 ≤ R * Θ := mul_nonneg hR0.le hΘ0
  have hbr : R * Θ - qSubOf D P.toCutoffParams c x + P.CI * R * Θ * ((k : ℝ) ^ (-2 : ℝ) +
      c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) + lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) +
        c ^ (-1 : ℝ) * Real.log c) + P.CI * (c ^ (-(2 / 3) : ℝ) * tauReg P.toCutoffParams c (aOfX x) *
          (k : ℝ) ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) +
          c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * (k : ℝ)) ≤
      (2 + P.CI * (5 + kTip ^ (-(2 / 3) : ℝ))) * (R * Θ) + P.CI * ((Cσ * P.Kδ + 3) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c * (k : ℝ) ^ (4 / 3 : ℝ))) := by
    have h1 := abs_le.mp hq'
    have h2 := mul_le_mul_of_nonneg_left hS1b (by positivity : 0 ≤ P.CI * (R * Θ))
    have h3 : P.CI * R * Θ * ((k : ℝ) ^ (-2 : ℝ) +
      c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) + lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) +
        c ^ (-1 : ℝ) * Real.log c) ≤ P.CI * (R * Θ) * (5 + kTip ^ (-(2 / 3) : ℝ)) := by
      have e : P.CI * R * Θ = P.CI * (R * Θ) := by ring
      rw [e]; exact h2
    nlinarith only [h1.1, h3, hS2b, h1.2]
  have hbr0 : 0 < R * Θ - qSubOf D P.toCutoffParams c x + P.CI * R * Θ * ((k : ℝ) ^ (-2 : ℝ) +
      c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) + lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) +
        c ^ (-1 : ℝ) * Real.log c) + P.CI * (c ^ (-(2 / 3) : ℝ) * tauReg P.toCutoffParams c (aOfX x) *
          (k : ℝ) ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) +
          c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * (k : ℝ)) := by
    have h1 := hpos
    rw [hcosh] at h1
    exact (pos_iff_pos_of_mul_pos h1).mp hΥ0
  have hG0 : 0 ≤ c ^ (-(4 / 3) : ℝ) * Real.log c * (k : ℝ) ^ (4 / 3 : ℝ) := by
    have := Real.log_nonneg hc1'.le
    positivity
  have hP1 : coshm1Of D P c k ≤ ΥM * ((2 + P.CI * (5 + kTip ^ (-(2 / 3) : ℝ))) *
      (14 * Cy * Cs' * kTip ^ (-(2 / 3) : ℝ) * B4 * P.Kδ) + P.CI * (Cσ * P.Kδ + 3)) *
      (c ^ (-(4 / 3) : ℝ) * Real.log c * (k : ℝ) ^ (4 / 3 : ℝ)) := by
    rw [hcosh]
    have h1 := mul_le_mul_of_nonneg_right hΥM' hbr0.le
    have h2 := mul_le_mul_of_nonneg_left hbr hΥM.le
    have h3 := mul_le_mul_of_nonneg_left hRΘ (by positivity : 0 ≤ ΥM * (2 + P.CI * (5 + kTip ^ (-(2 / 3) : ℝ))))
    nlinarith only [h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩
  · refine hP1.trans (mul_le_mul_of_nonneg_right ?_ hG0)
    exact (le_max_left _ (ΥM * (42 * Cy * Cs' + 1))).trans hCfin.ge
  · refine hP2.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hlam0.le (Real.rpow_nonneg hk0.le _)))
    exact (le_max_right (ΥM * ((2 + P.CI * (5 + kTip ^ (-(2 / 3) : ℝ))) *
      (14 * Cy * Cs' * kTip ^ (-(2 / 3) : ℝ) * B4 * P.Kδ) + P.CI * (Cσ * P.Kδ + 3))) _).trans hCfin.ge
  · have hWd : coshm1Of D P c k - Upsilon c x k * (R * Θ - qSubOf D P.toCutoffParams c x) =
        Upsilon c x k * (P.CI * R * Θ * ((k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
          lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c) +
        P.CI * (c ^ (-(2 / 3) : ℝ) * tauReg P.toCutoffParams c (aOfX x) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
          c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) + c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) +
          c ^ (-2 : ℝ) * (k : ℝ))) := by
      rw [hcosh]; ring
    have hq1 := abs_le.mp hq'
    have hW0 : 0 ≤ Upsilon c x k * (R * Θ - qSubOf D P.toCutoffParams c x) :=
      mul_nonneg hΥ0.le (by linarith only [hq1.2])
    have hCI0 : 0 ≤ P.CI := by linarith only [hCI]
    have hbuf0 : 0 ≤ Upsilon c x k * (P.CI * R * Θ * ((k : ℝ) ^ (-2 : ℝ) +
        c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) + lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) +
        c ^ (-1 : ℝ) * Real.log c) +
        P.CI * (c ^ (-(2 / 3) : ℝ) * tauReg P.toCutoffParams c (aOfX x) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
          c ^ (-(4 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) + c ^ (-(5 / 3) : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) +
          c ^ (-2 : ℝ) * (k : ℝ))) := by
      have e0 : P.CI * R * Θ = P.CI * (R * Θ) := by ring
      rw [e0]
      exact mul_nonneg hΥ0.le (add_nonneg (mul_nonneg (mul_nonneg hCI0 hΘR) hS1nn) (mul_nonneg hCI0 hS2p.le))
    refine ⟨hW0, by linarith only [hWd, hbuf0], ?_⟩
    rw [hWd]
    have hCR : 0 ≤ 14 * Cy * Cs' * kTip ^ (-(2 / 3) : ℝ) * B4 * P.Kδ := by positivity
    have hCL : 0 ≤ 42 * Cy * Cs' + 1 := by positivity
    have hCτ : 0 ≤ Cσ * P.Kδ := by positivity
    have hRl : R * Θ ≤ (42 * Cy * Cs' + 1) * (lam c * (k : ℝ) ^ (2 / 3 : ℝ)) := by
      have h1 : R ≤ (42 * Cy * Cs' + 1) * (lam c * (k : ℝ) ^ (2 / 3 : ℝ)) := by
        have hl0 : 0 ≤ lam c * (k : ℝ) ^ (2 / 3 : ℝ) := mul_nonneg hlam0.le (Real.rpow_nonneg hk0.le _)
        linarith only [hRa, hR0, hl0]
      nlinarith only [h1, hΘ0, hΘ1, hR0]
    have hτ' : tauReg P.toCutoffParams c (aOfX x) ≤ Cσ * P.Kδ * Real.log c * c ^ (-(2 / 3) : ℝ) := by
      refine hτu.trans (le_of_eq ?_); ring
    exact buf_algebra hc1' hk1 hlogge hlam0.le hΘR hΥ0 hΥM' hCI0 hCR hCL hCτ hRΘ hRl hτ' hτ0.le

/-- Virasoro pointwise size and buffer comparison of middle-band heights (re-derived from
`coshm1Of_mid_size`). -/
theorem coshm1_mid_size : ∃ νM : ℝ, 0 < νM ∧ ∀ P : UpperParams, P.ν0 ≤ νM →
    ∃ C Cb c1 : ℝ, ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, P.n0 < k → k ≤ Nsplit P.toCutoffParams c →
      coshm1 P c k ≤ C * (c ^ (-(4 / 3) : ℝ) * Real.log c * (k : ℝ) ^ (4 / 3 : ℝ)) ∧
      coshm1 P c k ≤ C * (lam c * (k : ℝ) ^ (2 / 3 : ℝ)) ∧
      (0 ≤ Upsilon c (chiTilde P.toCutoffParams c (k : ℝ)) k *
          (Rdel (delta P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
                (aOfX (chiTilde P.toCutoffParams c (k : ℝ))) * |airyZero k|))) -
            qSub P.toCutoffParams c (chiTilde P.toCutoffParams c (k : ℝ))) ∧
        Upsilon c (chiTilde P.toCutoffParams c (k : ℝ)) k *
          (Rdel (delta P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
                (aOfX (chiTilde P.toCutoffParams c (k : ℝ))) * |airyZero k|))) -
            qSub P.toCutoffParams c (chiTilde P.toCutoffParams c (k : ℝ))) ≤ coshm1 P c k ∧
        coshm1 P c k - Upsilon c (chiTilde P.toCutoffParams c (k : ℝ)) k *
          (Rdel (delta P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
                (aOfX (chiTilde P.toCutoffParams c (k : ℝ))) * |airyZero k|))) -
            qSub P.toCutoffParams c (chiTilde P.toCutoffParams c (k : ℝ))) ≤ Cb * bufSize c (lam c) (k : ℝ)) := by
  obtain ⟨νM, hνM, hOf⟩ := coshm1Of_mid_size virasoroUpperDatum
  have hkt := kTip_pos
  refine ⟨min νM (kTip / 10), lt_min hνM (by positivity), fun P hP => ?_⟩
  obtain ⟨C, Cb, c1, hC⟩ := hOf P (hP.trans (min_le_left _ _))
  obtain ⟨c1m, hc1m, hm⟩ := mid_point P.toCutoffParams (hP.trans (min_le_right _ _))
  refine ⟨C, Cb, max c1 (max c1m 1), fun c hc k hk hkN => ?_⟩
  have hc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hcm : c1m ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcpos : 0 < c := by have := ((le_max_right c1m 1).trans (le_max_right c1 _)).trans hc; linarith
  have hk2 : 2 ≤ k := by have := P.two_le_n0; omega
  have hk1 : (1 / 2 : ℝ) ≤ (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hsh := (chiSh_spec_half P.toCutoffParams hcpos hk1).1.le
  have hct := (hm c hcm k hk2 hkN).1.le
  have hcteq : chiTildeOf virasoroOuterTipDatum P.toCutoffParams c (k : ℝ) = chiTilde P.toCutoffParams c (k : ℝ) :=
    UpperE6.chiTildeOf_virasoro_pos P.toCutoffParams hcpos (k : ℝ)
  have hres := hC c hc1 k hk hkN
  rw [virasoroUpperDatum_toOuterTipDatum, hcteq, coshm1Of_virasoro_mid P c hsh hct,
    qSubOf_virasoro P.toCutoffParams c hct] at hres
  exact hres

/-- The weight `(1/Ai'(a_n)²)² / (2π²(|a_n|-|a_1|))` of the E8 (iii) model is `O(n^(-4/3))`. -/
lemma model_weight_le {n : ℕ} (hn : 2 ≤ n) :
    (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) ≤
      (36 * π ^ 2) ^ 2 / (2 * π ^ 2 * (4 / 5)) * (n : ℝ) ^ (-(4 / 3) : ℝ) ∧
    0 ≤ (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have hAi := UpperA4AiryCell.deriv_sq_lower hn
  have hr0 : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hr3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hr125 : (5 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    by_contra h; push Not at h
    nlinarith only [h, hr3, hr0, hn2, sq_nonneg ((n : ℝ) ^ (1 / 3 : ℝ))]
  have hr2 : (n : ℝ) ^ (2 / 3 : ℝ) = ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hp32 : (3 / 2 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by rw [hr2]; nlinarith only [hr125]
  have h1 : 2.5 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ |airyZero n| := by
    rw [abs_of_neg (airyZero_neg n)]; exact (airyZero_abs_bounds hn).1
  have h2 := airyZero_one
  have h1a : |airyZero 1| < 2.35 := by rw [abs_of_neg (airyZero_neg 1)]; linarith only [h2.1]
  have hden : (4 / 5 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ |airyZero n| - |airyZero 1| := by
    nlinarith only [h1, h1a, hp32]
  have hinv : 1 / airyAi' (airyZero n) ^ 2 ≤ 36 * π ^ 2 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    have hpos : 0 < (n : ℝ) ^ (1 / 3 : ℝ) / (36 * π ^ 2) := by positivity
    rw [one_div, inv_le_comm₀ (lt_of_lt_of_le hpos hAi) (by positivity : 0 < 36 * π ^ 2 * (n : ℝ) ^ (-(1 / 3) : ℝ))]
    refine le_trans ?_ hAi
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv]
    rw [inv_div]
  have hinv0 : 0 ≤ 1 / airyAi' (airyZero n) ^ 2 := by positivity
  have hsq : (1 / airyAi' (airyZero n) ^ 2) ^ 2 ≤ (36 * π ^ 2) ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
    have := pow_le_pow_left₀ hinv0 hinv 2
    refine this.trans (le_of_eq ?_)
    rw [mul_pow, rpow_sq_a hn0.le]; norm_num
  have hdp : 0 < 2 * π ^ 2 * (4 / 5 * (n : ℝ) ^ (2 / 3 : ℝ)) := by positivity
  have hdpos : 0 < |airyZero n| - |airyZero 1| := lt_of_lt_of_le (by positivity) hden
  refine ⟨?_, by positivity⟩
  calc (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|))
      ≤ (36 * π ^ 2) ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) / (2 * π ^ 2 * (4 / 5 * (n : ℝ) ^ (2 / 3 : ℝ))) := by
        apply div_le_div₀ (by positivity) hsq hdp
        exact mul_le_mul_of_nonneg_left hden (by positivity)
    _ = _ := by
        rw [Real.rpow_neg hn0.le, show (-(4 / 3) : ℝ) = -(2 / 3) - 2 / 3 by norm_num,
          Real.rpow_sub hn0, Real.rpow_neg hn0.le]
        field_simp

/-- **General-weight pointwise size of the E8 (iii) model** on the middle band over `D : UpperDatum`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem pi_model_sizeOf (D : UpperDatum) : ∃ νM : ℝ, 0 < νM ∧ ∀ P : UpperParams, P.ν0 ≤ νM →
    ∃ C c1 : ℝ, ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, P.n0 < n → n ≤ Nsplit P.toCutoffParams c →
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1Of D P c n ≤
        C * (c ^ (-(4 / 3) : ℝ) * Real.log c) ∧
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1Of D P c n ≤
        C * (c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by
  obtain ⟨νM, hνM, h⟩ := coshm1Of_mid_size D
  refine ⟨νM, hνM, fun P hP => ?_⟩
  obtain ⟨C, _Cb, c1, hC⟩ := h P hP
  have hkn : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos kTip_pos _
  refine ⟨(36 * π ^ 2) ^ 2 / (2 * π ^ 2 * (4 / 5)) * |C| * (1 + kTip ^ (-(2 / 3) : ℝ)), max c1 1,
    fun c hc n hn hnN => ?_⟩
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hn2 : 2 ≤ n := by have := P.two_le_n0; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨h1, h2, -⟩ := hC c ((le_max_left _ _).trans hc) n hn hnN
  obtain ⟨hw, hw0⟩ := model_weight_le hn2
  set m := (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) with hm
  have hCm : 0 ≤ (36 * π ^ 2) ^ 2 / (2 * π ^ 2 * (4 / 5)) := by positivity
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hnp : (n : ℝ) ^ (-(4 / 3) : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hn0]; norm_num
  have hnp2 : (n : ℝ) ^ (-(4 / 3) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (-(2 / 3) : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  have hG0 : 0 ≤ c ^ (-(4 / 3) : ℝ) * Real.log c * (n : ℝ) ^ (4 / 3 : ℝ) := by positivity
  have hcl : (0 : ℝ) ≤ 1 + kTip ^ (-(2 / 3) : ℝ) := by positivity
  have hlam : lam c = kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) := lam_eq hc0
  have hA0 : 0 ≤ |C| := abs_nonneg C
  have hlam0 : 0 ≤ lam c := by rw [hlam]; positivity
  have hlN : 0 ≤ lam c * (n : ℝ) ^ (2 / 3 : ℝ) := mul_nonneg hlam0 (Real.rpow_nonneg hn0.le _)
  constructor
  · have e1 : coshm1Of D P c n ≤ |C| * (c ^ (-(4 / 3) : ℝ) * Real.log c * (n : ℝ) ^ (4 / 3 : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hG0)
    have e2 := (mul_le_mul_of_nonneg_left e1 hw0).trans
      (mul_le_mul_of_nonneg_right hw (mul_nonneg hA0 hG0))
    have e3 : (36 * π ^ 2) ^ 2 / (2 * π ^ 2 * (4 / 5)) * (n : ℝ) ^ (-(4 / 3) : ℝ) *
        (|C| * (c ^ (-(4 / 3) : ℝ) * Real.log c * (n : ℝ) ^ (4 / 3 : ℝ))) =
        (36 * π ^ 2) ^ 2 / (2 * π ^ 2 * (4 / 5)) * |C| * (c ^ (-(4 / 3) : ℝ) * Real.log c) *
          ((n : ℝ) ^ (-(4 / 3) : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ)) := by ring
    rw [e3, hnp, mul_one] at e2
    refine e2.trans ?_
    have hX : 0 ≤ (36 * π ^ 2) ^ 2 / (2 * π ^ 2 * (4 / 5)) * |C| *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) := by positivity
    nlinarith only [hX, hkn]
  · have e1 : coshm1Of D P c n ≤ |C| * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) :=
      h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hlN)
    have e2 := (mul_le_mul_of_nonneg_left e1 hw0).trans
      (mul_le_mul_of_nonneg_right hw (mul_nonneg hA0 hlN))
    have e3 : (36 * π ^ 2) ^ 2 / (2 * π ^ 2 * (4 / 5)) * (n : ℝ) ^ (-(4 / 3) : ℝ) *
        (|C| * (lam c * (n : ℝ) ^ (2 / 3 : ℝ))) =
        (36 * π ^ 2) ^ 2 / (2 * π ^ 2 * (4 / 5)) * |C| * kTip ^ (-(2 / 3) : ℝ) *
          (c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by
      rw [hlam, ← hnp2]; ring
    rw [e3] at e2
    refine e2.trans ?_
    have hX : 0 ≤ (36 * π ^ 2) ^ 2 / (2 * π ^ 2 * (4 / 5)) * |C| *
        (c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by positivity
    nlinarith only [hX, hkn]

/-- **Pointwise size of the E8 (iii) model** on the middle band (Virasoro specialization, re-derived
from `pi_model_sizeOf`). -/
theorem pi_model_size : ∃ νM : ℝ, 0 < νM ∧ ∀ P : UpperParams, P.ν0 ≤ νM →
    ∃ C c1 : ℝ, ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, P.n0 < n → n ≤ Nsplit P.toCutoffParams c →
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1 P c n ≤
        C * (c ^ (-(4 / 3) : ℝ) * Real.log c) ∧
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1 P c n ≤
        C * (c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by
  obtain ⟨νM, hνM, hOf⟩ := pi_model_sizeOf virasoroUpperDatum
  have hkt := kTip_pos
  refine ⟨min νM (kTip / 10), lt_min hνM (by positivity), fun P hP => ?_⟩
  obtain ⟨C, c1, hC⟩ := hOf P (hP.trans (min_le_left _ _))
  obtain ⟨c1m, hc1m, hm⟩ := mid_point P.toCutoffParams (hP.trans (min_le_right _ _))
  refine ⟨C, max c1 (max c1m 1), fun c hc n hn hnN => ?_⟩
  have hc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hcm : c1m ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcpos : 0 < c := by have := ((le_max_right c1m 1).trans (le_max_right c1 _)).trans hc; linarith
  have hn2 : 2 ≤ n := by have := P.two_le_n0; omega
  have hn1 : (1 / 2 : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hsh := (chiSh_spec_half P.toCutoffParams hcpos hn1).1.le
  have hct := (hm c hcm n hn2 hnN).1.le
  have hres := hC c hc1 n hn hnN
  rwa [coshm1Of_virasoro_mid P c hsh hct] at hres

/-- General-weight flat model bound as a `UniformEstBuf` estimate over `D : UpperDatum`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem pi_model_size_bufOf (D : UpperDatum) : UniformEstBuf fun _ _ C' P c _ =>
    ∀ n : ℕ, P.n0 < n → n ≤ Nsplit P.toCutoffParams c →
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1Of D P c n ≤
        C' * (c ^ (-(4 / 3) : ℝ) * Real.log c) ∧
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1Of D P c n ≤
        C' * (c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by
  obtain ⟨νM, hνM, h⟩ := pi_model_sizeOf D
  refine ⟨1, one_pos, fun rs _ _ => ⟨⟨νM, fun _ => 0, 0, 0⟩, hνM, fun P₀ hP₀ => ⟨1, le_rfl,
    fun P hP hPR => ?_⟩⟩⟩
  obtain ⟨C, c1, hC⟩ := h P (hP ▸ hP₀.1)
  refine ⟨|C|, abs_nonneg _, fun D_ hD => ⟨max c1 1, fun c hc d _ n hn hnN => ?_⟩⟩
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  obtain ⟨h1, h2⟩ := hC c ((le_max_left _ _).trans hc) n hn hnN
  have hn0 : (0 : ℝ) < n := by
    have := P.two_le_n0; exact_mod_cast (by omega : 0 < n)
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) ?_),
    h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) ?_)⟩
  · exact mul_nonneg (Real.rpow_nonneg hc0.le _) (Real.log_nonneg hc1)
  · exact mul_nonneg (Real.rpow_nonneg hc0.le _) (Real.rpow_nonneg hn0.le _)

/-- The flat model bound as a `UniformEstBuf` estimate (Virasoro specialization, re-derived from
`pi_model_size_bufOf`). -/
theorem pi_model_size_buf : UniformEstBuf fun _ _ C' P c _ =>
    ∀ n : ℕ, P.n0 < n → n ≤ Nsplit P.toCutoffParams c →
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1 P c n ≤
        C' * (c ^ (-(4 / 3) : ℝ) * Real.log c) ∧
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1 P c n ≤
        C' * (c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by
  obtain ⟨r0, hr0, hOf⟩ := pi_model_size_bufOf virasoroUpperDatum
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrsr => ?_⟩
  obtain ⟨R, hR, hP0⟩ := hOf rs hrs hrsr
  refine ⟨⟨min R.ν0max (kTip / 10), R.Kmin, R.CIlin, R.n0min⟩, lt_min hR (by positivity), fun P₀ hP₀ => ?_⟩
  have hP₀R : R.ok0 P₀ := ⟨hP₀.1.trans (min_le_left _ _), hP₀.2⟩
  obtain ⟨C, hC, hP⟩ := hP0 P₀ hP₀R
  obtain ⟨c1m, hc1m, hm⟩ := mid_point P₀ (hP₀.1.trans (min_le_right _ _))
  refine ⟨C, hC, fun P hPe hPR => ?_⟩
  have hPR' : R.ok P := ⟨hPe ▸ hP₀R, hPR.2.1, hPR.2.2⟩
  obtain ⟨C', hC', hD⟩ := hP P hPe hPR'
  refine ⟨C', hC', fun D_ hD_ => ?_⟩
  obtain ⟨c0, hc0⟩ := hD D_ hD_
  refine ⟨max c0 (max c1m 1), fun c hc d hd n hn hnN => ?_⟩
  have hcm : c1m ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcpos : 0 < c := by have := ((le_max_right c1m 1).trans (le_max_right c0 _)).trans hc; linarith
  have hn2 : 2 ≤ n := by have := P.two_le_n0; omega
  have hn1 : (1 / 2 : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hsh := (chiSh_spec_half P.toCutoffParams hcpos hn1).1.le
  have hct := (hm c hcm n hn2 (hPe ▸ hnN)).1.le
  have hct' : xiStar ≤ chiTilde P.toCutoffParams c (n : ℝ) := hPe ▸ hct
  have hres := hc0 c ((le_max_left _ _).trans hc) d hd n hn hnN
  rwa [coshm1Of_virasoro_mid P c hsh hct'] at hres

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.coshm1Of_mid_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coshm1Of_mid_size

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.coshm1_mid_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coshm1_mid_size

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.pi_model_sizeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi_model_sizeOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.pi_model_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi_model_size

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.pi_model_size_bufOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi_model_size_bufOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.pi_model_size_buf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi_model_size_buf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
