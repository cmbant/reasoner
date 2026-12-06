module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidRel

/-!
# FIVE-U assembly A4, Mid cells: abstract pointwise inputs of `mid_final`

* `P1_bound`: `(1 + ε₄) R_x (1 - e^{-A_x}) ≤ rn (1 + 4(ε₄ + 3 u_R + η_A))` from `R_x ≤ R_n e^{u_R}` (`Rdel_le_mul_exp`) and
  `|A_x - A_n| ≤ η_A A_n` (`mism_up`), `rn = R_n (1 - e^{-A_n})`.
* `qdiff_le`: `q_x amp_x = N_x`, `q_n amp_n = N_n` give `|q_x - q_n| ≤ |N_x - N_n|/amp_x + |q_n| |amp_n/amp_x - 1|`.
* `amp_ratio_close`: the band clause at `x` and at the node (`|Φ - a R| ≤ ε a R`) with `Φ_n/Φ_x ∈ [1 ∓ b₁]`, `R_x/R_n ∈ [1 ∓ b₂]`
  gives `|amp_n/amp_x - 1| ≤ 4 (b₁ + b₂ + ε_x + ε_n)` (all `≤ 1/8`).
Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidIn

open UpperA4MidRel

theorem P1_bound {Rx Rn Ax An ε4 uR ηA : ℝ} (hRn : 0 ≤ Rn) (hAn : 0 < An) (hε : 0 ≤ ε4) (hε1 : ε4 ≤ 1)
    (hu : 0 ≤ uR) (hu1 : uR ≤ 1 / 3) (hηA : ηA ≤ 1) (hRR : Rx ≤ Rn * Real.exp uR)
    (hA : |Ax - An| ≤ ηA * An) (hf : 0 ≤ 1 - Real.exp (-Ax)) :
    (1 + ε4) * (Rx * (1 - Real.exp (-Ax))) ≤
      Rn * (1 - Real.exp (-An)) * (1 + 4 * (ε4 + 3 * uR + ηA)) := by
  have hη0 : 0 ≤ ηA := by
    have := abs_nonneg (Ax - An); nlinarith only [this, hA, hAn]
  have hexp : Real.exp uR ≤ 1 + 3 * uR := by
    have := abs_exp_sub_one_le (u := uR) (by rw [abs_of_nonneg hu]; linarith)
    rw [abs_of_nonneg hu] at this
    have h2 := (abs_le.mp (by simpa [abs_of_nonneg hu] using this : |Real.exp uR - 1| ≤ 3 * uR)).2
    linarith only [h2]
  have hRR' : Rx ≤ (1 + 3 * uR) * Rn := by nlinarith only [hRR, hexp, hRn, Real.exp_pos uR]
  have hm := mism_up (R := Rn) (R' := Rx) (A := An) (A' := Ax) (m := 3 * uR) (η := ηA) hRn (by linarith) hAn hRR' hA hηA hf
  have hf0 : 0 ≤ Rn * (1 - Real.exp (-An)) := by
    have : 0 ≤ 1 - Real.exp (-An) := by
      have := Real.exp_lt_one_iff.mpr (by linarith : -An < 0); linarith
    positivity
  have h1 : (1 + ε4) * (Rx * (1 - Real.exp (-Ax))) ≤
      (1 + ε4) * ((1 + 3 * uR) * (1 + ηA) * (Rn * (1 - Real.exp (-An)))) :=
    mul_le_mul_of_nonneg_left hm (by linarith)
  have h2 : (1 + ε4) * ((1 + 3 * uR) * (1 + ηA)) ≤ 1 + 4 * (ε4 + 3 * uR + ηA) := by
    have h_ab : ε4 * (3 * uR) ≤ 3 * uR := by nlinarith only [hε1, hu]
    have h_ac : ε4 * ηA ≤ ηA := by nlinarith only [hε1, hη0]
    have h_bc : (3 * uR) * ηA ≤ 3 * uR := by nlinarith only [hηA, hu]
    have h_abc : ε4 * (3 * uR) * ηA ≤ ηA := by
      have h1 : ε4 * (3 * uR) ≤ 1 := by linarith only [h_ab, hu1]
      nlinarith only [h1, hη0, mul_nonneg hε hu]
    nlinarith only [h_ab, h_ac, h_bc, h_abc, hε, hu, hη0]
  calc (1 + ε4) * (Rx * (1 - Real.exp (-Ax))) ≤ (1 + ε4) * ((1 + 3 * uR) * (1 + ηA) * (Rn * (1 - Real.exp (-An)))) := h1
    _ = ((1 + ε4) * ((1 + 3 * uR) * (1 + ηA))) * (Rn * (1 - Real.exp (-An))) := by ring
    _ ≤ (1 + 4 * (ε4 + 3 * uR + ηA)) * (Rn * (1 - Real.exp (-An))) := mul_le_mul_of_nonneg_right h2 hf0
    _ = _ := by ring

theorem qdiff_le {qx qn Nx Nn ax an : ℝ} (hax : 0 < ax) (hx : qx * ax = Nx) (hn : qn * an = Nn) :
    |qx - qn| ≤ |Nx - Nn| / ax + |qn| * |an / ax - 1| := by
  have e : qx - qn = (Nx - Nn) / ax + qn * (an / ax - 1) := by
    rw [← hx, ← hn]; field_simp; ring
  rw [e]
  calc |(Nx - Nn) / ax + qn * (an / ax - 1)| ≤ |(Nx - Nn) / ax| + |qn * (an / ax - 1)| := abs_add_le _ _
    _ = |Nx - Nn| / ax + |qn| * |an / ax - 1| := by rw [abs_div, abs_of_pos hax, abs_mul]

lemma factor_up {b1 b2 ex en : ℝ} (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ ex) (h4 : 0 ≤ en)
    (hs : b1 + b2 + ex + en ≤ 1 / 8) :
    (1 + b1) * (1 + b2) * (1 + ex) ≤ (1 + 4 * (b1 + b2 + ex + en)) * (1 - en) := by
  have hb1 : b1 ≤ 1 / 8 := by linarith
  have hb2 : b2 ≤ 1 / 8 := by linarith
  have hx : ex ≤ 1 / 8 := by linarith
  have he : en ≤ 1 / 8 := by linarith
  nlinarith only [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3, mul_nonneg (mul_nonneg h1 h2) h3,
    mul_nonneg h1 h4, mul_nonneg h2 h4, mul_nonneg h3 h4, hb1, hb2, hx, he, h1, h2, h3, h4,
    mul_le_mul_of_nonneg_left hb2 h1, mul_le_mul_of_nonneg_left hx h1, mul_le_mul_of_nonneg_left hx h2,
    mul_le_mul_of_nonneg_left hx (mul_nonneg h1 h2)]

lemma factor_lo {b1 b2 ex en : ℝ} (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ ex) (h4 : 0 ≤ en)
    (hs : b1 + b2 + ex + en ≤ 1 / 8) :
    (1 - 4 * (b1 + b2 + ex + en)) * (1 + en) ≤ (1 - b1) * (1 - b2) * (1 - ex) := by
  have hb1 : b1 ≤ 1 / 8 := by linarith
  have hb2 : b2 ≤ 1 / 8 := by linarith
  have hx : ex ≤ 1 / 8 := by linarith
  have he : en ≤ 1 / 8 := by linarith
  nlinarith only [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3, mul_nonneg (mul_nonneg h1 h2) h3,
    mul_nonneg h1 h4, mul_nonneg h2 h4, mul_nonneg h3 h4, hb1, hb2, hx, he, h1, h2, h3, h4]

/-- **The `combAmp` ratio from the band clause at `x` and at the node** (`a = combAmp`, `Φ = C_pre c^{1/3} 2^{-1/3} √π v^{-1/2}`). -/
theorem amp_ratio_close {ax an Rx Rn Φx Φn εx εn b1 b2 : ℝ} (hax : 0 < ax) (_han : 0 < an) (hRx : 0 < Rx)
    (hRn : 0 < Rn) (hΦx : 0 < Φx) (hεx : 0 ≤ εx) (hεn : 0 ≤ εn) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (hs : b1 + b2 + εx + εn ≤ 1 / 8)
    (hx : |Φx - ax * Rx| ≤ εx * (ax * Rx)) (hn : |Φn - an * Rn| ≤ εn * (an * Rn))
    (hr1 : |Φn / Φx - 1| ≤ b1) (hr2 : |Rx / Rn - 1| ≤ b2) :
    |an / ax - 1| ≤ 4 * (b1 + b2 + εx + εn) := by
  have hx1 := abs_le.mp hx
  have hn1 := abs_le.mp hn
  have h1 := abs_le.mp hr1
  have h2 := abs_le.mp hr2
  set s : ℝ := b1 + b2 + εx + εn with hsd
  have hεn1 : εn < 1 := by linarith
  have hεx1 : εx < 1 := by linarith
  -- Rx = r2 Rn, Φn = r1 Φx
  have hRx' : (1 - b2) * Rn ≤ Rx ∧ Rx ≤ (1 + b2) * Rn := by
    have e : Rx = (Rx / Rn) * Rn := by field_simp
    constructor
    · rw [e]; nlinarith only [h2.1, hRn]
    · rw [e]; nlinarith only [h2.2, hRn]
  have hΦn' : (1 - b1) * Φx ≤ Φn ∧ Φn ≤ (1 + b1) * Φx := by
    have e : Φn = (Φn / Φx) * Φx := by field_simp
    constructor
    · rw [e]; nlinarith only [h1.1, hΦx]
    · rw [e]; nlinarith only [h1.2, hΦx]
  rw [abs_le]
  constructor
  · -- lower: an ≥ (1 - 4s) ax
    have hfl := factor_lo hb1 hb2 hεx hεn hs
    -- an Rn (1+εn) ≥ Φn ≥ (1-b1) Φx ≥ (1-b1)(1-εx)... use ax Rx ≤ Φx/(1-εx): Φx ≥ (1-εx)... we need Φx ≥ ax Rx (1-εx)
    have a1 : (1 - εx) * (ax * Rx) ≤ Φx := by nlinarith only [hx1.1]
    have a2 : Φn ≤ (1 + εn) * (an * Rn) := by nlinarith only [hn1.2]
    have a3 : (1 - b1) * ((1 - εx) * (ax * Rx)) ≤ Φn :=
      le_trans (mul_le_mul_of_nonneg_left a1 (by linarith)) hΦn'.1
    have a4 : (1 - b1) * (1 - εx) * (ax * ((1 - b2) * Rn)) ≤ (1 + εn) * (an * Rn) := by
      have h5 : (1 - b1) * (1 - εx) * (ax * ((1 - b2) * Rn)) ≤ (1 - b1) * (1 - εx) * (ax * Rx) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRx'.1 hax.le) (mul_nonneg (by linarith) (by linarith))
      nlinarith only [h5, a3, a2]
    have a5 : ((1 - b1) * (1 - b2) * (1 - εx)) * ax ≤ (1 + εn) * an := by
      have : (1 - b1) * (1 - εx) * (ax * ((1 - b2) * Rn)) = (((1 - b1) * (1 - b2) * (1 - εx)) * ax) * Rn := by ring
      rw [this] at a4
      have : (1 + εn) * (an * Rn) = ((1 + εn) * an) * Rn := by ring
      rw [this] at a4
      exact le_of_mul_le_mul_right a4 hRn
    have a6 : (1 - 4 * s) * (1 + εn) * ax ≤ (1 + εn) * an := by
      have := mul_le_mul_of_nonneg_right hfl hax.le
      linarith only [this, a5]
    have a7 : (1 - 4 * s) * ax ≤ an := by
      have h0 : 0 < 1 + εn := by linarith
      have : (1 + εn) * ((1 - 4 * s) * ax) ≤ (1 + εn) * an := by nlinarith only [a6]
      exact le_of_mul_le_mul_left this h0
    have : -(4 * s) ≤ an / ax - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hax]; nlinarith only [a7]
    exact this
  · have hfu := factor_up hb1 hb2 hεx hεn hs
    have a1 : Φx ≤ (1 + εx) * (ax * Rx) := by nlinarith only [hx1.2]
    have a2 : (1 - εn) * (an * Rn) ≤ Φn := by nlinarith only [hn1.1]
    have a3 : Φn ≤ (1 + b1) * ((1 + εx) * (ax * Rx)) :=
      le_trans hΦn'.2 (mul_le_mul_of_nonneg_left a1 (by linarith))
    have a4 : (1 - εn) * (an * Rn) ≤ (1 + b1) * (1 + εx) * (ax * ((1 + b2) * Rn)) := by
      have h5 : (1 + b1) * (1 + εx) * (ax * Rx) ≤ (1 + b1) * (1 + εx) * (ax * ((1 + b2) * Rn)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRx'.2 hax.le) (by positivity)
      nlinarith only [h5, a3, a2]
    have a5 : (1 - εn) * an ≤ ((1 + b1) * (1 + b2) * (1 + εx)) * ax := by
      have : (1 + b1) * (1 + εx) * (ax * ((1 + b2) * Rn)) = (((1 + b1) * (1 + b2) * (1 + εx)) * ax) * Rn := by ring
      rw [this] at a4
      have : (1 - εn) * (an * Rn) = ((1 - εn) * an) * Rn := by ring
      rw [this] at a4
      exact le_of_mul_le_mul_right a4 hRn
    have a6 : (1 - εn) * an ≤ (1 + 4 * s) * (1 - εn) * ax := by
      have := mul_le_mul_of_nonneg_right hfu hax.le
      linarith only [this, a5]
    have a7 : an ≤ (1 + 4 * s) * ax := by
      have h0 : 0 < 1 - εn := by linarith
      have : (1 - εn) * an ≤ (1 - εn) * ((1 + 4 * s) * ax) := by nlinarith only [a6]
      exact le_of_mul_le_mul_left this h0
    rw [sub_le_iff_le_add, div_le_iff₀ hax]; nlinarith only [a7]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidIn.P1_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P1_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidIn.qdiff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qdiff_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidIn.amp_ratio_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms amp_ratio_close

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidIn
