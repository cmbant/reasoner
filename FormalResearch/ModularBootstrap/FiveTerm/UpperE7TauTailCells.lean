module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailKernel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6FarTilde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Low
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Scale
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit

/-!
# FIVE-U package E7, part 91: the far midpoint cells `k ≥ 2 N_split + 1` of `realLogT x` and `∂_x realLogT x`

`tail_cells`: for `ν_0 ≤ k_tip/10` there are `q > 1`, `A ≥ 0`, `c_1` such that for `c ≥ c_1` and every
`0 < x ≤ ξ_* + q (x_split - ξ_*)` the midpoint defects of the cells `k = 2N + 1 + m` (`N = N_split`) of the kernel `y ↦ realLogT x y`
and of `y ↦ ∂_x realLogT x y` along the taper `χ̃` (`= χ^sh` there) are at most `A/k²`, uniformly in `x`.
Proof: `far_cell_sum` with `ScaleHyp`, `TailHyp`, `LowerHyp` of `χ̃` (`UpperE6`), separation `|x - χ̃_t| ≥ θ (χ̃_t - ξ_*)`
from the log-derivative growth `u(2N + 1/2) ≥ 2^b u(N)` and `x ≤ ξ_* + 2^{b/2} u(N)`, and `χ̃_t - ξ_* ≥ x_split - ξ_* ≥ r_ν` for the
`x`-kernel.  Class: proved.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE6
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1

lemma inv_pow_le_of_sep {d w θ : ℝ} (hθ : 0 < θ) (hw : 0 < w) (hd : θ * w ≤ d) (n : ℕ) :
    1 / d ^ n ≤ 1 / (θ * w) ^ n :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hd n)

lemma algA1 {θ w d z : ℝ} (hθ : 0 < θ) (hw : 0 < w) (hd : θ * w ≤ d) (hz : θ * w ≤ z) :
    1 / d + 1 / z ≤ (2 / θ) / w := by
  have e1 := inv_pow_le_of_sep hθ hw hd 1
  have e2 := inv_pow_le_of_sep hθ hw hz 1
  simp only [pow_one] at e1 e2
  have : (2 / θ) / w = 1 / (θ * w) + 1 / (θ * w) := by field_simp; ring
  rw [this]; linarith

lemma algA2 {θ w d z C : ℝ} (hθ : 0 < θ) (hw : 0 < w) (hC : 0 ≤ C) (hd : θ * w ≤ d) (hz : θ * w ≤ z) :
    C / d ^ 2 + C / z ^ 2 ≤ (2 * C / θ ^ 2) / w ^ 2 := by
  have e1 := inv_pow_le_of_sep hθ hw hd 2
  have e2 := inv_pow_le_of_sep hθ hw hz 2
  have f1 : C / d ^ 2 ≤ C * (1 / (θ * w) ^ 2) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left e1 hC
  have f2 : C / z ^ 2 ≤ C * (1 / (θ * w) ^ 2) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left e2 hC
  have : (2 * C / θ ^ 2) / w ^ 2 = C * (1 / (θ * w) ^ 2) + C * (1 / (θ * w) ^ 2) := by field_simp; ring
  rw [this]; linarith

lemma algB1 {θ w d z C r : ℝ} (hθ : 0 < θ) (hw : 0 < w) (hr : 0 < r) (hrw : r ≤ w) (hC : 0 ≤ C)
    (hd : θ * w ≤ d) (hz : θ * w ≤ z) : C / d ^ 2 + C / z ^ 2 ≤ (2 * C / (θ ^ 2 * r)) / w := by
  refine (algA2 hθ hw hC hd hz).trans ?_
  have : (2 * C / θ ^ 2) / w ^ 2 = (2 * C / (θ ^ 2 * r)) / w * (r / w) := by field_simp
  rw [this]
  have h1 : r / w ≤ 1 := (div_le_one hw).mpr hrw
  have h0 : 0 ≤ (2 * C / (θ ^ 2 * r)) / w := by positivity
  nlinarith

lemma algB2 {θ w d z r : ℝ} (hθ : 0 < θ) (hw : 0 < w) (hr : 0 < r) (hrw : r ≤ w)
    (hd : θ * w ≤ d) (hz : θ * w ≤ z) : 60 / d ^ 3 + 60 / z ^ 3 ≤ (120 / (θ ^ 3 * r)) / w ^ 2 := by
  have e1 := inv_pow_le_of_sep hθ hw hd 3
  have e2 := inv_pow_le_of_sep hθ hw hz 3
  have f1 : 60 / d ^ 3 ≤ 60 * (1 / (θ * w) ^ 3) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left e1 (by norm_num)
  have f2 : 60 / z ^ 3 ≤ 60 * (1 / (θ * w) ^ 3) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left e2 (by norm_num)
  have : 120 * (1 / (θ * w) ^ 3) = (120 / (θ ^ 3 * r)) / w ^ 2 * (r / w) := by field_simp
  have h1 : r / w ≤ 1 := (div_le_one hw).mpr hrw
  have h0 : 0 ≤ (120 / (θ ^ 3 * r)) / w ^ 2 := by positivity
  nlinarith

lemma sep_alg {q θ x ξ uN w : ℝ} (hq1 : 1 < q) (hθ : θ = 1 - 1 / q) (hx : x ≤ ξ + q * uN)
    (_hu : 0 ≤ uN) (hw : q * q * uN ≤ w) (hw0 : 0 < w) : x < ξ + w ∧ θ * w ≤ (ξ + w) - x := by
  have hq0 : 0 < q := by linarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; have : 0 < 1 / q := by positivity
                         linarith
  have hθw : θ * w = w - w / q := by rw [hθ]; field_simp
  rcases le_or_gt x ξ with hxx | hxx
  · refine ⟨by linarith, ?_⟩
    have : θ * w ≤ w := by
      have := mul_le_mul_of_nonneg_right hθ1 hw0.le
      linarith
    linarith
  · have hxw : x - ξ ≤ w / q := by
      rw [le_div_iff₀ hq0]
      have h1 : (x - ξ) * q ≤ (q * uN) * q := mul_le_mul_of_nonneg_right (by linarith) hq0.le
      nlinarith
    have : w / q < w := div_lt_self hw0 hq1
    exact ⟨by linarith, by linarith⟩

theorem tail_cells (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ q A θ r b c1 : ℝ, 1 < q ∧ 0 ≤ A ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < r ∧ 0 < b ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, 0 < x →
      x ≤ xiStar + q * (xsplit P c - xiStar) →
      (∀ t : ℝ, 2 * (Nsplit P c : ℝ) + 1 / 2 ≤ t →
        x < chiTilde P c t ∧ θ * (chiTilde P c t - xiStar) ≤ chiTilde P c t - x ∧
          θ * (chiTilde P c t - xiStar) ≤ x + chiTilde P c t ∧ r ≤ chiTilde P c t - xiStar ∧
          (t / (Nsplit P c : ℝ)) ^ b * r ≤ chiTilde P c t - xiStar) ∧
      ∀ m : ℕ,
        |cellRK (realLogT x) (chiTilde P c) (((2 * Nsplit P c + 1 : ℕ) : ℝ) + m)| ≤
            A / (((2 * Nsplit P c + 1 : ℕ) : ℝ) + m) ^ 2 ∧
          |cellRK (realLogTx x) (chiTilde P c) (((2 * Nsplit P c + 1 : ℕ) : ℝ) + m)| ≤
            A / (((2 * Nsplit P c + 1 : ℕ) : ℝ) + m) ^ 2 := by
  obtain ⟨C0, c1s, hc1s, hS⟩ := chiTilde_scaleHyp P hν
  obtain ⟨B, c1t, hB, hc1t, hT⟩ := tailHyp_chiTilde P hν
  obtain ⟨b, amin, c1l, hb, hamin, hc1l, hL⟩ := lowerHyp_chiTilde P hν
  obtain ⟨r, hr, c1x, hc1x, hx⟩ := xsplit_ge P hν
  obtain ⟨Cs, hCs, hfpp⟩ := fpp_bound2
  obtain ⟨Cx, hCx, hfx⟩ := realLogTx_bounds
  have hν0 := P.ν0_pos
  have hxi := xiStar_pos
  set q : ℝ := (2 : ℝ) ^ (b / 2) with hq
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) (by positivity)
  have hq2 : q * q = (2 : ℝ) ^ b := by
    rw [hq, ← Real.rpow_add (by norm_num)]; congr 1; ring
  set θ : ℝ := 1 - 1 / q with hθ
  have hq0 : 0 < q := by linarith
  have hθ0 : 0 < θ := by
    rw [hθ]; have : 1 / q < 1 := (div_lt_one hq0).mpr hq1
    linarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; have : 0 < 1 / q := by positivity
                         linarith
  -- constants
  set A1 : ℝ := 2 / θ with hA1
  set A2 : ℝ := 2 * Cs / θ ^ 2 with hA2
  set A1' : ℝ := 2 * Cx / (θ ^ 2 * r) with hA1'
  set A2' : ℝ := 120 / (θ ^ 3 * r) with hA2'
  set K1 : ℝ := A2 * B ^ 2 + A1 * C0 * B with hK1
  set K2 : ℝ := A2' * B ^ 2 + A1' * C0 * B with hK2
  have hA1p : 0 ≤ A1 := by positivity
  have hA2p : 0 ≤ A2 := by positivity
  have hA1'p : 0 ≤ A1' := by positivity
  have hA2'p : 0 ≤ A2' := by positivity
  have hC0 : 0 ≤ C0 := (hS c1s le_rfl).c0
  refine ⟨q, max (K1 / 6) (K2 / 6), θ, r, b, max (max (max c1s c1t) (max c1l c1x)) ((2 * amin + 2) / P.ν0 + 2), hq1,
    le_trans (by positivity) (le_max_left _ _), hθ0, hθ1, hr, hb, ?_, ?_⟩
  · exact le_trans hc1s ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  intro c hc x hx0 hxU
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcs, hct⟩, hcl, hcx⟩, hcN⟩ := hc
  have hc1 : 1 ≤ c := hc1s.trans hcs
  have hc0 : 0 < c := by linarith
  have hcν : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ (2 * amin + 2) / P.ν0 + 2 := by
      have : 2 / P.ν0 ≤ (2 * amin + 2) / P.ν0 := div_le_div_of_nonneg_right (by linarith) hν0.le
      linarith
    linarith
  obtain ⟨hN1, hN2⟩ := nsplit_ge P hcν
  set N : ℕ := Nsplit P c with hNdef
  have hNamin : amin ≤ (N : ℝ) := by
    have h1 : (2 * amin + 2) / P.ν0 ≤ c := by linarith
    rw [div_le_iff₀ hν0] at h1
    nlinarith
  have hsH := hS c hcs
  have htH := hT c hct
  have hlH := hL c hcl
  set s := chiTilde P c with hs
  -- the geometry of the tail
  have hrN : r ≤ s N - xiStar := by
    have := hx c hcx
    have e : xsplit P c = s N := rfl
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  set a0 : ℝ := 2 * (N : ℝ) + 1 / 2 with ha0
  have ha01 : 1 ≤ a0 := by rw [ha0]; linarith
  have hgrow := growth_of_lower hsH hlH hamin hNamin (a' := a0) (by rw [ha0]; linarith)
  have hpow : (2 : ℝ) ^ b ≤ (a0 / N) ^ b := by
    refine Real.rpow_le_rpow (by norm_num) ?_ hb.le
    rw [le_div_iff₀ hN0, ha0]; linarith
  have huN : 0 ≤ s N - xiStar := by linarith
  have hgrow2 : q * q * (s N - xiStar) ≤ s a0 - xiStar := by
    rw [hq2]
    exact le_trans (mul_le_mul_of_nonneg_right hpow huN) hgrow
  have hxU' : x ≤ xiStar + q * (s N - xiStar) := hxU
  -- separation
  have hsep : ∀ t : ℝ, a0 ≤ t → x < s t ∧ θ * (s t - xiStar) ≤ s t - x := by
    intro t hat
    have hmono := scaleHyp_mono hsH ha01 hat
    set w : ℝ := s t - xiStar with hw
    have hwa : q * q * (s N - xiStar) ≤ w := by rw [hw]; linarith
    have hw0 : 0 < w := by
      have := (htH.gt t (ha01.trans hat))
      rw [hw]; linarith
    have := sep_alg (ξ := xiStar) (uN := s N - xiStar) hq1 hθ hxU' huN hwa hw0
    rwa [show xiStar + w = s t by rw [hw]; ring] at this
  have hwr : ∀ t : ℝ, a0 ≤ t → r ≤ s t - xiStar := by
    intro t hat
    have hmono := scaleHyp_mono hsH ha01 hat
    have hmN := scaleHyp_mono hsH (by linarith : 1 ≤ (N : ℝ)) (by rw [ha0]; linarith : (N : ℝ) ≤ a0)
    linarith
  have hpos : ∀ t : ℝ, a0 ≤ t → 0 < s t - xiStar := fun t hat => by linarith [hwr t hat]
  have hN1n : 1 ≤ N := by exact_mod_cast hN1
  have hk0 : 2 ≤ 2 * N + 1 := by omega
  have hka : a0 + 1 / 2 ≤ (((2 * N + 1 : ℕ)) : ℝ) := by push_cast; rw [ha0]; linarith
  -- facts at a tail point
  have hpt : ∀ t : ℝ, a0 ≤ t → 0 < s t - xiStar ∧ r ≤ s t - xiStar ∧ x < s t ∧
      θ * (s t - xiStar) ≤ s t - x ∧ θ * (s t - xiStar) ≤ x + s t ∧ 0 ≤ s t := by
    intro t hat
    obtain ⟨hlt, hd⟩ := hsep t hat
    have hw0 := hpos t hat
    refine ⟨hw0, hwr t hat, hlt, hd, ?_, by linarith [htH.gt t (ha01.trans hat)]⟩
    have : θ * (s t - xiStar) ≤ s t - xiStar := by
      have := mul_le_mul_of_nonneg_right hθ1 hw0.le
      linarith only [this]
    linarith only [this, hx0, hxi]
  have hsd : ∀ t : ℝ, a0 ≤ t → |x - s t| = s t - x := fun t hat => by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hpt t hat).2.2.1)]
  -- kernel 1
  have hcellsA := far_cell_sum (s := s) (s1 := deriv s) (s2 := deriv (deriv s)) (s3 := deriv (deriv (deriv s)))
    (C0 := C0) (B := B) (A1 := A1) (A2 := A2) (a0 := a0) hsH htH
    (F := realLogT x) (F1 := realLogTDeriv x) (F2 := realLogTSecond x) hA1p hA2p ha01
    (fun t hat => realLogT_hasDerivAt hx0.le (hpt t hat).2.2.2.2.2 (ne_of_gt (hpt t hat).2.2.1))
    (fun t hat => by
      obtain ⟨hw0, -, hlt, hd, hz, hs0⟩ := hpt t hat
      have hb1 := fp_bound2 hx0.le hs0 (ne_of_gt hlt)
      rw [hsd t hat] at hb1
      exact hb1.trans (algA1 hθ0 hw0 hd hz))
    (fun t hat => by
      obtain ⟨hw0, -, hlt, hd, hz, hs0⟩ := hpt t hat
      have hb2 := hfpp hx0.le hs0 (ne_of_gt hlt)
      rw [hsd t hat] at hb2
      exact hb2.trans (algA2 hθ0 hw0 hCs.le hd hz))
    (2 * N + 1) hk0 hka
  -- kernel 2
  have hcellsB := far_cell_sum (s := s) (s1 := deriv s) (s2 := deriv (deriv s)) (s3 := deriv (deriv (deriv s)))
    (C0 := C0) (B := B) (A1 := A1') (A2 := A2') (a0 := a0) hsH htH
    (F := realLogTx x) (F1 := realLogTxy x) (F2 := realLogTxyy x) hA1'p hA2'p ha01
    (fun t hat => hasDerivAt_realLogTx_y hx0 (hpt t hat).2.2.1)
    (fun t hat => by
      obtain ⟨hw0, hrw, hlt, hd, hz, -⟩ := hpt t hat
      obtain ⟨hb1, -⟩ := hfx hx0 hlt
      exact hb1.trans (algB1 hθ0 hw0 hr hrw hCx.le hd hz))
    (fun t hat => by
      obtain ⟨hw0, hrw, hlt, hd, hz, -⟩ := hpt t hat
      obtain ⟨-, hb2⟩ := hfx hx0 hlt
      exact hb2.trans (algB2 hθ0 hw0 hr hrw hd hz))
    (2 * N + 1) hk0 hka
  refine ⟨fun t hat => ?_, fun m => ?_⟩
  · obtain ⟨-, hrw, hlt, hd, hz, -⟩ := hpt t hat
    refine ⟨hlt, hd, hz, hrw, ?_⟩
    have hg := growth_of_lower hsH hlH hamin hNamin (a' := t) (by linarith : (N : ℝ) ≤ t)
    have h0 : 0 ≤ (t / (N : ℝ)) ^ b := Real.rpow_nonneg (div_nonneg (by linarith) hN0.le) _
    exact le_trans (mul_le_mul_of_nonneg_left hrN h0) hg
  have hkm : (0 : ℝ) < (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · calc _ ≤ K1 / 6 * (1 / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2) := hcellsA.1 m
      _ ≤ max (K1 / 6) (K2 / 6) * (1 / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by rw [mul_one_div]
  · calc _ ≤ K2 / 6 * (1 / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2) := hcellsB.1 m
      _ ≤ max (K1 / 6) (K2 / 6) * (1 / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by rw [mul_one_div]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tail_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_cells

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem tail_cellsOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ q A θ r b c1 : ℝ, 1 < q ∧ 0 ≤ A ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < r ∧ 0 < b ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, 0 < x →
      x ≤ xiStar + q * (xsplitOf D P c - xiStar) →
      (∀ t : ℝ, 2 * (Nsplit P c : ℝ) + 1 / 2 ≤ t →
        x < chiTildeOf D P c t ∧ θ * (chiTildeOf D P c t - xiStar) ≤ chiTildeOf D P c t - x ∧
          θ * (chiTildeOf D P c t - xiStar) ≤ x + chiTildeOf D P c t ∧ r ≤ chiTildeOf D P c t - xiStar ∧
          (t / (Nsplit P c : ℝ)) ^ b * r ≤ chiTildeOf D P c t - xiStar) ∧
      ∀ m : ℕ,
        |cellRK (realLogT x) (chiTildeOf D P c) (((2 * Nsplit P c + 1 : ℕ) : ℝ) + m)| ≤
            A / (((2 * Nsplit P c + 1 : ℕ) : ℝ) + m) ^ 2 ∧
          |cellRK (realLogTx x) (chiTildeOf D P c) (((2 * Nsplit P c + 1 : ℕ) : ℝ) + m)| ≤
            A / (((2 * Nsplit P c + 1 : ℕ) : ℝ) + m) ^ 2 := by
  obtain ⟨C0, c1s, hc1s, hS⟩ := chiTildeOf_scaleHyp D P hν
  obtain ⟨B, c1t, hB, hc1t, hT⟩ := tailHyp_chiTildeOf D P hν
  obtain ⟨b, amin, c1l, hb, hamin, hc1l, hL⟩ := lowerHyp_chiTildeOf D P hν
  obtain ⟨r, hr, c1x, hc1x, hx⟩ := xsplit_geOf D P hν
  obtain ⟨Cs, hCs, hfpp⟩ := fpp_bound2
  obtain ⟨Cx, hCx, hfx⟩ := realLogTx_bounds
  have hν0 := P.ν0_pos
  have hxi := xiStar_pos
  set q : ℝ := (2 : ℝ) ^ (b / 2) with hq
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) (by positivity)
  have hq2 : q * q = (2 : ℝ) ^ b := by
    rw [hq, ← Real.rpow_add (by norm_num)]; congr 1; ring
  set θ : ℝ := 1 - 1 / q with hθ
  have hq0 : 0 < q := by linarith
  have hθ0 : 0 < θ := by
    rw [hθ]; have : 1 / q < 1 := (div_lt_one hq0).mpr hq1
    linarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; have : 0 < 1 / q := by positivity
                         linarith
  -- constants
  set A1 : ℝ := 2 / θ with hA1
  set A2 : ℝ := 2 * Cs / θ ^ 2 with hA2
  set A1' : ℝ := 2 * Cx / (θ ^ 2 * r) with hA1'
  set A2' : ℝ := 120 / (θ ^ 3 * r) with hA2'
  set K1 : ℝ := A2 * B ^ 2 + A1 * C0 * B with hK1
  set K2 : ℝ := A2' * B ^ 2 + A1' * C0 * B with hK2
  have hA1p : 0 ≤ A1 := by positivity
  have hA2p : 0 ≤ A2 := by positivity
  have hA1'p : 0 ≤ A1' := by positivity
  have hA2'p : 0 ≤ A2' := by positivity
  have hC0 : 0 ≤ C0 := (hS c1s le_rfl).c0
  refine ⟨q, max (K1 / 6) (K2 / 6), θ, r, b, max (max (max c1s c1t) (max c1l c1x)) ((2 * amin + 2) / P.ν0 + 2), hq1,
    le_trans (by positivity) (le_max_left _ _), hθ0, hθ1, hr, hb, ?_, ?_⟩
  · exact le_trans hc1s ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  intro c hc x hx0 hxU
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcs, hct⟩, hcl, hcx⟩, hcN⟩ := hc
  have hc1 : 1 ≤ c := hc1s.trans hcs
  have hc0 : 0 < c := by linarith
  have hcν : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ (2 * amin + 2) / P.ν0 + 2 := by
      have : 2 / P.ν0 ≤ (2 * amin + 2) / P.ν0 := div_le_div_of_nonneg_right (by linarith) hν0.le
      linarith
    linarith
  obtain ⟨hN1, hN2⟩ := nsplit_ge P hcν
  set N : ℕ := Nsplit P c with hNdef
  have hNamin : amin ≤ (N : ℝ) := by
    have h1 : (2 * amin + 2) / P.ν0 ≤ c := by linarith
    rw [div_le_iff₀ hν0] at h1
    nlinarith
  have hsH := hS c hcs
  have htH := hT c hct
  have hlH := hL c hcl
  set s := chiTildeOf D P c with hs
  -- the geometry of the tail
  have hrN : r ≤ s N - xiStar := by
    have := hx c hcx
    have e : xsplitOf D P c = s N := rfl
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  set a0 : ℝ := 2 * (N : ℝ) + 1 / 2 with ha0
  have ha01 : 1 ≤ a0 := by rw [ha0]; linarith
  have hgrow := growth_of_lower hsH hlH hamin hNamin (a' := a0) (by rw [ha0]; linarith)
  have hpow : (2 : ℝ) ^ b ≤ (a0 / N) ^ b := by
    refine Real.rpow_le_rpow (by norm_num) ?_ hb.le
    rw [le_div_iff₀ hN0, ha0]; linarith
  have huN : 0 ≤ s N - xiStar := by linarith
  have hgrow2 : q * q * (s N - xiStar) ≤ s a0 - xiStar := by
    rw [hq2]
    exact le_trans (mul_le_mul_of_nonneg_right hpow huN) hgrow
  have hxU' : x ≤ xiStar + q * (s N - xiStar) := hxU
  -- separation
  have hsep : ∀ t : ℝ, a0 ≤ t → x < s t ∧ θ * (s t - xiStar) ≤ s t - x := by
    intro t hat
    have hmono := scaleHyp_mono hsH ha01 hat
    set w : ℝ := s t - xiStar with hw
    have hwa : q * q * (s N - xiStar) ≤ w := by rw [hw]; linarith
    have hw0 : 0 < w := by
      have := (htH.gt t (ha01.trans hat))
      rw [hw]; linarith
    have := sep_alg (ξ := xiStar) (uN := s N - xiStar) hq1 hθ hxU' huN hwa hw0
    rwa [show xiStar + w = s t by rw [hw]; ring] at this
  have hwr : ∀ t : ℝ, a0 ≤ t → r ≤ s t - xiStar := by
    intro t hat
    have hmono := scaleHyp_mono hsH ha01 hat
    have hmN := scaleHyp_mono hsH (by linarith : 1 ≤ (N : ℝ)) (by rw [ha0]; linarith : (N : ℝ) ≤ a0)
    linarith
  have hpos : ∀ t : ℝ, a0 ≤ t → 0 < s t - xiStar := fun t hat => by linarith [hwr t hat]
  have hN1n : 1 ≤ N := by exact_mod_cast hN1
  have hk0 : 2 ≤ 2 * N + 1 := by omega
  have hka : a0 + 1 / 2 ≤ (((2 * N + 1 : ℕ)) : ℝ) := by push_cast; rw [ha0]; linarith
  -- facts at a tail point
  have hpt : ∀ t : ℝ, a0 ≤ t → 0 < s t - xiStar ∧ r ≤ s t - xiStar ∧ x < s t ∧
      θ * (s t - xiStar) ≤ s t - x ∧ θ * (s t - xiStar) ≤ x + s t ∧ 0 ≤ s t := by
    intro t hat
    obtain ⟨hlt, hd⟩ := hsep t hat
    have hw0 := hpos t hat
    refine ⟨hw0, hwr t hat, hlt, hd, ?_, by linarith [htH.gt t (ha01.trans hat)]⟩
    have : θ * (s t - xiStar) ≤ s t - xiStar := by
      have := mul_le_mul_of_nonneg_right hθ1 hw0.le
      linarith only [this]
    linarith only [this, hx0, hxi]
  have hsd : ∀ t : ℝ, a0 ≤ t → |x - s t| = s t - x := fun t hat => by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hpt t hat).2.2.1)]
  -- kernel 1
  have hcellsA := far_cell_sum (s := s) (s1 := deriv s) (s2 := deriv (deriv s)) (s3 := deriv (deriv (deriv s)))
    (C0 := C0) (B := B) (A1 := A1) (A2 := A2) (a0 := a0) hsH htH
    (F := realLogT x) (F1 := realLogTDeriv x) (F2 := realLogTSecond x) hA1p hA2p ha01
    (fun t hat => realLogT_hasDerivAt hx0.le (hpt t hat).2.2.2.2.2 (ne_of_gt (hpt t hat).2.2.1))
    (fun t hat => by
      obtain ⟨hw0, -, hlt, hd, hz, hs0⟩ := hpt t hat
      have hb1 := fp_bound2 hx0.le hs0 (ne_of_gt hlt)
      rw [hsd t hat] at hb1
      exact hb1.trans (algA1 hθ0 hw0 hd hz))
    (fun t hat => by
      obtain ⟨hw0, -, hlt, hd, hz, hs0⟩ := hpt t hat
      have hb2 := hfpp hx0.le hs0 (ne_of_gt hlt)
      rw [hsd t hat] at hb2
      exact hb2.trans (algA2 hθ0 hw0 hCs.le hd hz))
    (2 * N + 1) hk0 hka
  -- kernel 2
  have hcellsB := far_cell_sum (s := s) (s1 := deriv s) (s2 := deriv (deriv s)) (s3 := deriv (deriv (deriv s)))
    (C0 := C0) (B := B) (A1 := A1') (A2 := A2') (a0 := a0) hsH htH
    (F := realLogTx x) (F1 := realLogTxy x) (F2 := realLogTxyy x) hA1'p hA2'p ha01
    (fun t hat => hasDerivAt_realLogTx_y hx0 (hpt t hat).2.2.1)
    (fun t hat => by
      obtain ⟨hw0, hrw, hlt, hd, hz, -⟩ := hpt t hat
      obtain ⟨hb1, -⟩ := hfx hx0 hlt
      exact hb1.trans (algB1 hθ0 hw0 hr hrw hCx.le hd hz))
    (fun t hat => by
      obtain ⟨hw0, hrw, hlt, hd, hz, -⟩ := hpt t hat
      obtain ⟨-, hb2⟩ := hfx hx0 hlt
      exact hb2.trans (algB2 hθ0 hw0 hr hrw hd hz))
    (2 * N + 1) hk0 hka
  refine ⟨fun t hat => ?_, fun m => ?_⟩
  · obtain ⟨-, hrw, hlt, hd, hz, -⟩ := hpt t hat
    refine ⟨hlt, hd, hz, hrw, ?_⟩
    have hg := growth_of_lower hsH hlH hamin hNamin (a' := t) (by linarith : (N : ℝ) ≤ t)
    have h0 : 0 ≤ (t / (N : ℝ)) ^ b := Real.rpow_nonneg (div_nonneg (by linarith) hN0.le) _
    exact le_trans (mul_le_mul_of_nonneg_left hrN h0) hg
  have hkm : (0 : ℝ) < (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · calc _ ≤ K1 / 6 * (1 / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2) := hcellsA.1 m
      _ ≤ max (K1 / 6) (K2 / 6) * (1 / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by rw [mul_one_div]
  · calc _ ≤ K2 / 6 * (1 / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2) := hcellsB.1 m
      _ ≤ max (K1 / 6) (K2 / 6) * (1 / (((2 * N + 1 : ℕ) : ℝ) + m) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by rw [mul_one_div]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tail_cellsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_cellsOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
