module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Cut

/-!
# FIVE-U package E1, real inequalities for the jet of the site-level curve `S` (Lemma C11 (1))

Pure real algebra: with `S = R + θ (A - R + ...)` (`S = R + θ G`, `G = A - R`), weighted bounds for `R_j`, `A_j`, `θ_j`, `G_0`
give `ε ≲ a S_1 ≲ ε`, `|S_2| a ≤ C S_1`, `|S_3| a² ≤ C S_1`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1

lemma alg_S_one {a ε θ0 θ1 R1 A1 G0 L C0 CR CA : ℝ} (ha : 1 ≤ a) (hε : 0 < ε) (hL : 1 ≤ L) (_hC0 : 0 ≤ C0)
    (hθ0 : 0 ≤ θ0) (hθ0' : θ0 ≤ 1) (hθ1s : 2 * L * C0 * |θ1| ≤ 1)
    (hG0 : |G0| * a ≤ C0 * ε) (hR1lo : ε ≤ L * (a * R1)) (hR1hi : a * R1 ≤ CR * ε)
    (hA1lo : ε ≤ L * (a * A1)) (hA1hi : a * A1 ≤ CA * ε) :
    ε ≤ 2 * L * (a * (R1 + θ1 * G0 + θ0 * (A1 - R1))) ∧
      a * (R1 + θ1 * G0 + θ0 * (A1 - R1)) ≤ (max CR CA + 1) * ε := by
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  have h1 : |θ1 * G0| * a ≤ ε / (2 * L) := by
    rw [abs_mul]
    have h2 : |θ1| * (|G0| * a) ≤ |θ1| * (C0 * ε) := mul_le_mul_of_nonneg_left hG0 (abs_nonneg _)
    have h3 : C0 * |θ1| ≤ 1 / (2 * L) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith only [hθ1s]
    calc |θ1| * |G0| * a = |θ1| * (|G0| * a) := by ring
      _ ≤ |θ1| * (C0 * ε) := h2
      _ = (C0 * |θ1|) * ε := by ring
      _ ≤ (1 / (2 * L)) * ε := mul_le_mul_of_nonneg_right h3 hε.le
      _ = ε / (2 * L) := by ring
  have h1' := abs_le.mp ((le_abs_self _).trans' (le_refl (a * (θ1 * G0))) |> fun _ =>
    (show |a * (θ1 * G0)| ≤ ε / (2 * L) by
      rw [abs_mul, abs_of_pos ha0]; linarith only [h1, mul_comm a |θ1 * G0|]))
  have e : a * (R1 + θ1 * G0 + θ0 * (A1 - R1)) = (1 - θ0) * (a * R1) + θ0 * (a * A1) + a * (θ1 * G0) := by ring
  have hεL : ε / L ≤ a * R1 := by rw [div_le_iff₀ hL0]; linarith only [hR1lo, mul_comm L (a * R1)]
  have hεL' : ε / L ≤ a * A1 := by rw [div_le_iff₀ hL0]; linarith only [hA1lo, mul_comm L (a * A1)]
  have hlo : (1 - θ0) * (ε / L) + θ0 * (ε / L) ≤ (1 - θ0) * (a * R1) + θ0 * (a * A1) :=
    add_le_add (mul_le_mul_of_nonneg_left hεL (by linarith)) (mul_le_mul_of_nonneg_left hεL' hθ0)
  have hhi : (1 - θ0) * (a * R1) + θ0 * (a * A1) ≤ (1 - θ0) * (CR * ε) + θ0 * (CA * ε) :=
    add_le_add (mul_le_mul_of_nonneg_left hR1hi (by linarith)) (mul_le_mul_of_nonneg_left hA1hi hθ0)
  have hM1 : (1 - θ0) * (CR * ε) + θ0 * (CA * ε) ≤ max CR CA * ε := by
    have := le_max_left CR CA
    have := le_max_right CR CA
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 1 - θ0) hε.le, mul_nonneg hθ0 hε.le, le_max_left CR CA,
      le_max_right CR CA, mul_le_mul_of_nonneg_right (le_max_left CR CA) (mul_nonneg (by linarith : 0 ≤ 1 - θ0) hε.le),
      mul_le_mul_of_nonneg_right (le_max_right CR CA) (mul_nonneg hθ0 hε.le)]
  have hεL2 : ε / (2 * L) ≤ ε := by
    rw [div_le_iff₀ (by linarith)]; nlinarith only [hε, hL]
  constructor
  · rw [e]
    have e2 : ε / L = 2 * (ε / (2 * L)) := by field_simp
    have e3 : (1 - θ0) * (ε / L) + θ0 * (ε / L) = ε / L := by ring
    have h6 : ε / (2 * L) ≤ (1 - θ0) * (a * R1) + θ0 * (a * A1) + a * (θ1 * G0) := by
      linarith only [hlo, e2, e3, h1']
    rw [div_le_iff₀ (by linarith)] at h6
    linarith only [h6]
  · rw [e]
    linarith only [hhi, hM1, h1', hεL2]


/-- `|S_2| a² ≤ K ε`. -/
lemma alg_S_two {a ε θ0 θ1 θ2 R1 A1 R2 A2 G0 Bθ C0 CR CA : ℝ} (ha : 1 ≤ a) (_hε : 0 < ε) (hBθ : 0 ≤ Bθ)
    (_hC0 : 0 ≤ C0) (hCR : 0 ≤ CR) (hCA : 0 ≤ CA) (hθ0 : 0 ≤ θ0) (hθ0' : θ0 ≤ 1) (hθ1 : |θ1| * a ≤ Bθ)
    (hθ2 : |θ2| * a ^ 2 ≤ Bθ) (hG0 : |G0| * a ≤ C0 * ε) (hR1 : 0 ≤ R1) (hA1 : 0 ≤ A1)
    (hR1hi : a * R1 ≤ CR * ε) (hA1hi : a * A1 ≤ CA * ε) (hR2 : |R2| * a ≤ CR * R1) (hA2 : |A2| * a ≤ CA * A1) :
    |R2 + θ2 * G0 + 2 * (θ1 * (A1 - R1)) + θ0 * (A2 - R2)| * a ^ 2 ≤
      (CR ^ 2 + CA ^ 2 + Bθ * C0 + 2 * Bθ * (CA + CR)) * ε := by
  have ha0 : 0 < a := by linarith
  have e : R2 + θ2 * G0 + 2 * (θ1 * (A1 - R1)) + θ0 * (A2 - R2) =
      (1 - θ0) * R2 + θ0 * A2 + θ2 * G0 + 2 * (θ1 * (A1 - R1)) := by ring
  rw [e]
  have h1 : 0 ≤ 1 - θ0 := by linarith
  have hR2a : |R2| * a ^ 2 ≤ CR ^ 2 * ε := by
    calc |R2| * a ^ 2 = (|R2| * a) * a := by ring
      _ ≤ (CR * R1) * a := mul_le_mul_of_nonneg_right hR2 ha0.le
      _ = CR * (a * R1) := by ring
      _ ≤ CR * (CR * ε) := mul_le_mul_of_nonneg_left hR1hi hCR
      _ = _ := by ring
  have hA2a : |A2| * a ^ 2 ≤ CA ^ 2 * ε := by
    calc |A2| * a ^ 2 = (|A2| * a) * a := by ring
      _ ≤ (CA * A1) * a := mul_le_mul_of_nonneg_right hA2 ha0.le
      _ = CA * (a * A1) := by ring
      _ ≤ CA * (CA * ε) := mul_le_mul_of_nonneg_left hA1hi hCA
      _ = _ := by ring
  have t1 : |(1 - θ0) * R2| * a ^ 2 ≤ CR ^ 2 * ε := by
    rw [abs_mul, abs_of_nonneg h1]
    have : (1 - θ0) * (|R2| * a ^ 2) ≤ |R2| * a ^ 2 := mul_le_of_le_one_left (by positivity) (by linarith)
    calc (1 - θ0) * |R2| * a ^ 2 = (1 - θ0) * (|R2| * a ^ 2) := by ring
      _ ≤ _ := this.trans hR2a
  have t2 : |θ0 * A2| * a ^ 2 ≤ CA ^ 2 * ε := by
    rw [abs_mul, abs_of_nonneg hθ0]
    have : θ0 * (|A2| * a ^ 2) ≤ |A2| * a ^ 2 := mul_le_of_le_one_left (by positivity) hθ0'
    calc θ0 * |A2| * a ^ 2 = θ0 * (|A2| * a ^ 2) := by ring
      _ ≤ _ := this.trans hA2a
  have t3 : |θ2 * G0| * a ^ 2 ≤ Bθ * C0 * ε := by
    rw [abs_mul]
    have hG : |G0| ≤ C0 * ε := by
      have : |G0| ≤ |G0| * a := le_mul_of_one_le_right (abs_nonneg _) ha
      linarith only [this, hG0]
    calc |θ2| * |G0| * a ^ 2 = (|θ2| * a ^ 2) * |G0| := by ring
      _ ≤ Bθ * (C0 * ε) := mul_le_mul hθ2 hG (abs_nonneg _) hBθ
      _ = _ := by ring
  have t4 : |2 * (θ1 * (A1 - R1))| * a ^ 2 ≤ 2 * Bθ * (CA + CR) * ε := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hd : |A1 - R1| ≤ A1 + R1 := by
      rw [abs_le]; constructor <;> linarith
    have : |θ1| * a * (a * |A1 - R1|) ≤ Bθ * (CA * ε + CR * ε) := by
      refine mul_le_mul hθ1 ?_ (by positivity) hBθ
      calc a * |A1 - R1| ≤ a * (A1 + R1) := mul_le_mul_of_nonneg_left hd ha0.le
        _ = a * A1 + a * R1 := by ring
        _ ≤ CA * ε + CR * ε := add_le_add hA1hi hR1hi
    calc 2 * (|θ1| * |A1 - R1|) * a ^ 2 = 2 * (|θ1| * a * (a * |A1 - R1|)) := by ring
      _ ≤ 2 * (Bθ * (CA * ε + CR * ε)) := mul_le_mul_of_nonneg_left this (by norm_num)
      _ = _ := by ring
  have hsum := abs_add_le ((1 - θ0) * R2 + θ0 * A2 + θ2 * G0) (2 * (θ1 * (A1 - R1)))
  have hsum2 := abs_add_le ((1 - θ0) * R2 + θ0 * A2) (θ2 * G0)
  have hsum3 := abs_add_le ((1 - θ0) * R2) (θ0 * A2)
  have ha2 : 0 ≤ a ^ 2 := by positivity
  have k1 := mul_le_mul_of_nonneg_right hsum ha2
  have k2 := mul_le_mul_of_nonneg_right hsum2 ha2
  have k3 := mul_le_mul_of_nonneg_right hsum3 ha2
  nlinarith only [k1, k2, k3, t1, t2, t3, t4]


/-- `|S_3| a³ ≤ K ε`. -/
lemma alg_S_three {a ε θ0 θ1 θ2 θ3 R1 A1 R2 A2 R3 A3 G0 Bθ C0 CR CA : ℝ} (ha : 1 ≤ a) (_hε : 0 < ε)
    (hBθ : 0 ≤ Bθ) (_hC0 : 0 ≤ C0) (hCR : 0 ≤ CR) (hCA : 0 ≤ CA) (hθ0 : 0 ≤ θ0) (hθ0' : θ0 ≤ 1)
    (hθ1 : |θ1| * a ≤ Bθ) (hθ2 : |θ2| * a ^ 2 ≤ Bθ) (hθ3 : |θ3| * a ^ 3 ≤ Bθ) (hG0 : |G0| * a ≤ C0 * ε)
    (hR1 : 0 ≤ R1) (hA1 : 0 ≤ A1) (hR1hi : a * R1 ≤ CR * ε) (hA1hi : a * A1 ≤ CA * ε)
    (hR2 : |R2| * a ≤ CR * R1) (hA2 : |A2| * a ≤ CA * A1) (hR3 : |R3| * a ^ 2 ≤ CR * R1)
    (hA3 : |A3| * a ^ 2 ≤ CA * A1) :
    |R3 + θ3 * G0 + 3 * (θ2 * (A1 - R1)) + 3 * (θ1 * (A2 - R2)) + θ0 * (A3 - R3)| * a ^ 3 ≤
      (CR ^ 2 + CA ^ 2 + Bθ * C0 + 3 * Bθ * (CA + CR) + 3 * Bθ * (CA ^ 2 + CR ^ 2)) * ε := by
  have ha0 : 0 < a := by linarith
  have e : R3 + θ3 * G0 + 3 * (θ2 * (A1 - R1)) + 3 * (θ1 * (A2 - R2)) + θ0 * (A3 - R3) =
      (1 - θ0) * R3 + θ0 * A3 + θ3 * G0 + 3 * (θ2 * (A1 - R1)) + 3 * (θ1 * (A2 - R2)) := by ring
  rw [e]
  have h1 : 0 ≤ 1 - θ0 := by linarith
  have hR3a : |R3| * a ^ 3 ≤ CR ^ 2 * ε := by
    calc |R3| * a ^ 3 = (|R3| * a ^ 2) * a := by ring
      _ ≤ (CR * R1) * a := mul_le_mul_of_nonneg_right hR3 ha0.le
      _ = CR * (a * R1) := by ring
      _ ≤ CR * (CR * ε) := mul_le_mul_of_nonneg_left hR1hi hCR
      _ = _ := by ring
  have hA3a : |A3| * a ^ 3 ≤ CA ^ 2 * ε := by
    calc |A3| * a ^ 3 = (|A3| * a ^ 2) * a := by ring
      _ ≤ (CA * A1) * a := mul_le_mul_of_nonneg_right hA3 ha0.le
      _ = CA * (a * A1) := by ring
      _ ≤ CA * (CA * ε) := mul_le_mul_of_nonneg_left hA1hi hCA
      _ = _ := by ring
  have hR2a : |R2| * a ^ 2 ≤ CR ^ 2 * ε := by
    calc |R2| * a ^ 2 = (|R2| * a) * a := by ring
      _ ≤ (CR * R1) * a := mul_le_mul_of_nonneg_right hR2 ha0.le
      _ = CR * (a * R1) := by ring
      _ ≤ CR * (CR * ε) := mul_le_mul_of_nonneg_left hR1hi hCR
      _ = _ := by ring
  have hA2a : |A2| * a ^ 2 ≤ CA ^ 2 * ε := by
    calc |A2| * a ^ 2 = (|A2| * a) * a := by ring
      _ ≤ (CA * A1) * a := mul_le_mul_of_nonneg_right hA2 ha0.le
      _ = CA * (a * A1) := by ring
      _ ≤ CA * (CA * ε) := mul_le_mul_of_nonneg_left hA1hi hCA
      _ = _ := by ring
  have t1 : |(1 - θ0) * R3| * a ^ 3 ≤ CR ^ 2 * ε := by
    rw [abs_mul, abs_of_nonneg h1]
    have : (1 - θ0) * (|R3| * a ^ 3) ≤ |R3| * a ^ 3 := mul_le_of_le_one_left (by positivity) (by linarith)
    calc (1 - θ0) * |R3| * a ^ 3 = (1 - θ0) * (|R3| * a ^ 3) := by ring
      _ ≤ _ := this.trans hR3a
  have t2 : |θ0 * A3| * a ^ 3 ≤ CA ^ 2 * ε := by
    rw [abs_mul, abs_of_nonneg hθ0]
    have : θ0 * (|A3| * a ^ 3) ≤ |A3| * a ^ 3 := mul_le_of_le_one_left (by positivity) hθ0'
    calc θ0 * |A3| * a ^ 3 = θ0 * (|A3| * a ^ 3) := by ring
      _ ≤ _ := this.trans hA3a
  have t3 : |θ3 * G0| * a ^ 3 ≤ Bθ * C0 * ε := by
    rw [abs_mul]
    have hG : |G0| ≤ C0 * ε := by
      have : |G0| ≤ |G0| * a := le_mul_of_one_le_right (abs_nonneg _) ha
      linarith only [this, hG0]
    calc |θ3| * |G0| * a ^ 3 = (|θ3| * a ^ 3) * |G0| := by ring
      _ ≤ Bθ * (C0 * ε) := mul_le_mul hθ3 hG (abs_nonneg _) hBθ
      _ = _ := by ring
  have t4 : |3 * (θ2 * (A1 - R1))| * a ^ 3 ≤ 3 * Bθ * (CA + CR) * ε := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hd : |A1 - R1| ≤ A1 + R1 := by
      rw [abs_le]; constructor <;> linarith
    have : |θ2| * a ^ 2 * (a * |A1 - R1|) ≤ Bθ * (CA * ε + CR * ε) := by
      refine mul_le_mul hθ2 ?_ (by positivity) hBθ
      calc a * |A1 - R1| ≤ a * (A1 + R1) := mul_le_mul_of_nonneg_left hd ha0.le
        _ = a * A1 + a * R1 := by ring
        _ ≤ CA * ε + CR * ε := add_le_add hA1hi hR1hi
    calc 3 * (|θ2| * |A1 - R1|) * a ^ 3 = 3 * (|θ2| * a ^ 2 * (a * |A1 - R1|)) := by ring
      _ ≤ 3 * (Bθ * (CA * ε + CR * ε)) := mul_le_mul_of_nonneg_left this (by norm_num)
      _ = _ := by ring
  have t5 : |3 * (θ1 * (A2 - R2))| * a ^ 3 ≤ 3 * Bθ * (CA ^ 2 + CR ^ 2) * ε := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hd : |A2 - R2| ≤ |A2| + |R2| := abs_sub _ _
    have : |θ1| * a * (a ^ 2 * |A2 - R2|) ≤ Bθ * (CA ^ 2 * ε + CR ^ 2 * ε) := by
      refine mul_le_mul hθ1 ?_ (by positivity) hBθ
      calc a ^ 2 * |A2 - R2| ≤ a ^ 2 * (|A2| + |R2|) := mul_le_mul_of_nonneg_left hd (by positivity)
        _ = |A2| * a ^ 2 + |R2| * a ^ 2 := by ring
        _ ≤ CA ^ 2 * ε + CR ^ 2 * ε := add_le_add hA2a hR2a
    calc 3 * (|θ1| * |A2 - R2|) * a ^ 3 = 3 * (|θ1| * a * (a ^ 2 * |A2 - R2|)) := by ring
      _ ≤ 3 * (Bθ * (CA ^ 2 * ε + CR ^ 2 * ε)) := mul_le_mul_of_nonneg_left this (by norm_num)
      _ = _ := by ring
  have hsum := abs_add_le ((1 - θ0) * R3 + θ0 * A3 + θ3 * G0 + 3 * (θ2 * (A1 - R1))) (3 * (θ1 * (A2 - R2)))
  have hsum2 := abs_add_le ((1 - θ0) * R3 + θ0 * A3 + θ3 * G0) (3 * (θ2 * (A1 - R1)))
  have hsum3 := abs_add_le ((1 - θ0) * R3 + θ0 * A3) (θ3 * G0)
  have hsum4 := abs_add_le ((1 - θ0) * R3) (θ0 * A3)
  have ha3 : 0 ≤ a ^ 3 := by positivity
  have k1 := mul_le_mul_of_nonneg_right hsum ha3
  have k2 := mul_le_mul_of_nonneg_right hsum2 ha3
  have k3 := mul_le_mul_of_nonneg_right hsum3 ha3
  have k4 := mul_le_mul_of_nonneg_right hsum4 ha3
  nlinarith only [k1, k2, k3, k4, t1, t2, t3, t4, t5]


/-- Weighted bounds for the jet `R_j` of `R = τ̂ ∘ χ^sh` from those of `τ̂`'s jet and `χ^sh`'s jet. -/
lemma alg_R {a ε K B Bt t1 t2 t3 x1 x2 x3 : ℝ} (ha : 1 ≤ a) (hε : 0 < ε) (hK : 1 ≤ K) (hB : 1 ≤ B) (hBt : 0 ≤ Bt)
    (hx1 : 0 < x1) (hx1lo : K⁻¹ * ε ≤ a * x1) (hx1hi : a * x1 ≤ K * ε) (hx2 : |x2| * a ≤ K * x1)
    (hx3 : |x3| * a ^ 2 ≤ K * x1) (ht1lo : 1 / 2 ≤ t1) (ht1hi : t1 ≤ B) (ht2 : |t2| * ε ≤ Bt)
    (ht3 : |t3| * ε ^ 2 ≤ Bt) :
    ε ≤ 2 * K * (a * (t1 * x1)) ∧ a * (t1 * x1) ≤ 8 * (Bt + B + 1) * K ^ 2 * ε ∧ 0 ≤ t1 * x1 ∧
      |t2 * x1 ^ 2 + t1 * x2| * a ≤ 8 * (Bt + B + 1) * K ^ 2 * (t1 * x1) ∧
      |t3 * x1 ^ 3 + 3 * (t2 * (x1 * x2)) + t1 * x3| * a ^ 2 ≤ 8 * (Bt + B + 1) * K ^ 2 * (t1 * x1) := by
  have ha0 : 0 < a := by linarith
  have hK0 : 0 < K := by linarith
  have ht10 : 0 < t1 := by linarith
  have hR1 : 0 < t1 * x1 := mul_pos ht10 hx1
  have hxR : x1 ≤ 2 * (t1 * x1) := by nlinarith only [ht1lo, hx1]
  set Z : ℝ := 8 * (Bt + B + 1) * K ^ 2 with hZ
  have hK2 : K ≤ K ^ 2 := by nlinarith only [hK]
  have hBB : 0 ≤ Bt + B + 1 := by linarith
  refine ⟨?_, ?_, hR1.le, ?_, ?_⟩
  · have h1 : K⁻¹ * ε ≤ a * x1 := hx1lo
    have h2 : (1 / 2) * (a * x1) ≤ a * (t1 * x1) := by
      have := mul_le_mul_of_nonneg_left ht1lo (mul_nonneg ha0.le hx1.le)
      nlinarith only [this]
    have h3 : ε ≤ K * (a * x1) := by
      rw [inv_mul_le_iff₀ hK0] at h1; exact h1
    nlinarith only [h2, h3, hK0]
  · have h1 : a * (t1 * x1) ≤ B * (a * x1) := by
      have := mul_le_mul_of_nonneg_left ht1hi (mul_nonneg ha0.le hx1.le)
      nlinarith only [this]
    have h2 : B * (a * x1) ≤ B * (K * ε) := mul_le_mul_of_nonneg_left hx1hi (by linarith)
    have h3 : B * (K * ε) ≤ Z * ε := by
      rw [hZ]
      have : B * K ≤ 8 * (Bt + B + 1) * K ^ 2 := by nlinarith only [hK, hB, hBt, hK2]
      nlinarith only [this, hε]
    linarith only [h1, h2, h3]
  · -- R_2
    have e1 : |t2 * x1 ^ 2| * a ≤ Bt * K * x1 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < x1 ^ 2)]
      calc |t2| * x1 ^ 2 * a = (|t2| * ε) * x1 * ((a * x1) / ε) := by field_simp
        _ ≤ Bt * x1 * K := by
          have h4 : (a * x1) / ε ≤ K := by rw [div_le_iff₀ hε]; linarith only [hx1hi]
          have h5 : 0 ≤ (a * x1) / ε := by positivity
          calc (|t2| * ε) * x1 * ((a * x1) / ε) ≤ Bt * x1 * ((a * x1) / ε) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht2 hx1.le) h5
            _ ≤ Bt * x1 * K := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    have e2 : |t1 * x2| * a ≤ B * K * x1 := by
      rw [abs_mul, abs_of_pos ht10]
      calc t1 * |x2| * a = t1 * (|x2| * a) := by ring
        _ ≤ B * (K * x1) := mul_le_mul ht1hi hx2 (by positivity) (by linarith)
        _ = _ := by ring
    have hs := abs_add_le (t2 * x1 ^ 2) (t1 * x2)
    have hs' := mul_le_mul_of_nonneg_right hs ha0.le
    have : (Bt + B) * K * x1 ≤ Z * (t1 * x1) := by
      rw [hZ]
      have h6 : (Bt + B) * K * x1 ≤ (Bt + B) * K * (2 * (t1 * x1)) :=
        mul_le_mul_of_nonneg_left hxR (by positivity)
      have h7 : 2 * ((Bt + B) * K) ≤ 8 * (Bt + B + 1) * K ^ 2 := by nlinarith only [hK, hB, hBt, hK2]
      nlinarith only [h6, h7, hR1]
    nlinarith only [hs', e1, e2, this]
  · -- R_3
    have hx1a : a * x1 ≤ K * ε := hx1hi
    have e1 : |t3 * x1 ^ 3| * a ^ 2 ≤ Bt * K ^ 2 * x1 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < x1 ^ 3)]
      have h5 : (a * x1) ^ 2 ≤ (K * ε) ^ 2 := pow_le_pow_left₀ (by positivity) hx1a 2
      calc |t3| * x1 ^ 3 * a ^ 2 = |t3| * x1 * (a * x1) ^ 2 := by ring
        _ ≤ |t3| * x1 * (K * ε) ^ 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = (|t3| * ε ^ 2) * K ^ 2 * x1 := by ring
        _ ≤ Bt * K ^ 2 * x1 := by gcongr
    have e2 : |3 * (t2 * (x1 * x2))| * a ^ 2 ≤ 3 * Bt * K ^ 2 * x1 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hx1]
      have h4 : |t2| * (x1 * |x2|) * a ^ 2 ≤ |t2| * x1 * (K * x1) * a := by
        calc |t2| * (x1 * |x2|) * a ^ 2 = |t2| * x1 * (|x2| * a) * a := by ring
          _ ≤ |t2| * x1 * (K * x1) * a := by gcongr
      calc 3 * (|t2| * (x1 * |x2|)) * a ^ 2 = 3 * (|t2| * (x1 * |x2|) * a ^ 2) := by ring
        _ ≤ 3 * (|t2| * x1 * (K * x1) * a) := mul_le_mul_of_nonneg_left h4 (by norm_num)
        _ = 3 * (|t2| * x1 * K * (a * x1)) := by ring
        _ ≤ 3 * (|t2| * x1 * K * (K * ε)) := by gcongr
        _ = 3 * ((|t2| * ε) * K ^ 2 * x1) := by ring
        _ ≤ 3 * (Bt * K ^ 2 * x1) := by gcongr
        _ = _ := by ring
    have e3 : |t1 * x3| * a ^ 2 ≤ B * K * x1 := by
      rw [abs_mul, abs_of_pos ht10]
      calc t1 * |x3| * a ^ 2 = t1 * (|x3| * a ^ 2) := by ring
        _ ≤ B * (K * x1) := mul_le_mul ht1hi hx3 (by positivity) (by linarith)
        _ = _ := by ring
    have hs := abs_add_le (t3 * x1 ^ 3 + 3 * (t2 * (x1 * x2))) (t1 * x3)
    have hs2 := abs_add_le (t3 * x1 ^ 3) (3 * (t2 * (x1 * x2)))
    have ha2 : 0 ≤ a ^ 2 := by positivity
    have k1 := mul_le_mul_of_nonneg_right hs ha2
    have k2 := mul_le_mul_of_nonneg_right hs2 ha2
    have : (4 * Bt * K ^ 2 + B * K) * x1 ≤ Z * (t1 * x1) := by
      rw [hZ]
      have h6 : (4 * Bt * K ^ 2 + B * K) * x1 ≤ (4 * Bt * K ^ 2 + B * K) * (2 * (t1 * x1)) :=
        mul_le_mul_of_nonneg_left hxR (by positivity)
      have h7 : 2 * (4 * Bt * K ^ 2 + B * K) ≤ 8 * (Bt + B + 1) * K ^ 2 := by
        nlinarith only [hK, hB, hBt, hK2, sq_nonneg K, mul_nonneg hBt (sq_nonneg K)]
      nlinarith only [h6, h7, hR1]
    nlinarith only [k1, k2, e1, e2, e3, this]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
