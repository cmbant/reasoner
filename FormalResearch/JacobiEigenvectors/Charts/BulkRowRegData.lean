module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberFlowLip
public import FormalResearch.JacobiEigenvectors.Charts.WeberLadderExpansion
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrectorData

/-!
# Paper J, Phase III P5a: Lipschitz bounds for the Weber propagators along the lattice

Source: `lem:cha-weber-ladder`; `thmB.tex` *Local residual* (`|Π_+(u_{n+1}) - Π_+(u_n)| ≤ C h`, bullet 4 of `BulkRowReg`).

* `BSB.lip`, `BSB.second_diff`: a function with bounded derivatives is Lipschitz, and its second difference
  `g(x + 2t) - 2 g(x + t) + g(x)` is `O(t²)`.
* `weberPiP_lip`, `weberPiM_lip`: `Π_±(u + h, h) - Π_±(u, h) = O(h)` for `Y` with two bounded derivatives, uniformly in `h ∈ (0, 1]`:
  `Π_± = wFlow(Y(u), u ± h, h, σ_±) · M_±(u, h, Y(u))` with `wFlow` Lipschitz in its parameters (`wFlow_lip`), and the end points
  `σ_±(u + h) - σ_±(u)` are second differences of `Y` divided by `h`.
* `wFlow_continuous`: the Weber flow is jointly continuous in `(Z, V, σ)` (for fixed `h`), from `wFlow_lip`.
* `bulk_Q0_bsb`: the Langer symbol `𝒬₀ = bulkQQ0` has three bounded derivatives (it is `P₀ · weberLanger0(Y, Y', ·)`, `Y ∈ C^4`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
open FormalResearch.JacobiEigenvectors.Engine

/-! ### Elementary bounds from `BSB` -/

lemma BSB.lip {L R : ℝ} {N : ℕ} {B : ℝ} {g : ℝ → ℝ} (h : BSB (Icc L R) (N + 1) B g) {x y : ℝ}
    (hx : x ∈ Icc L R) (hy : y ∈ Icc L R) : |g y - g x| ≤ B * |y - x| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Icc L R) (C := B)
    (fun z hz => h.diff z hz) (fun z hz => by simpa using (h.2 1 (by omega) z hz)) (convex_Icc L R) hx hy
  simpa [Real.norm_eq_abs] using this

lemma BSB.second_diff {L R : ℝ} {N : ℕ} {B : ℝ} {g : ℝ → ℝ} (h : BSB (Icc L R) (N + 2) B g) {x t : ℝ} (ht : 0 ≤ t)
    (hx : x ∈ Icc L R) (hx2 : x + 2 * t ∈ Icc L R) : |g (x + 2 * t) - 2 * g (x + t) + g x| ≤ B * t ^ 2 := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) t, x + s ∈ Icc L R ∧ x + t + s ∈ Icc L R := fun s hs =>
    ⟨⟨by linarith [hx.1, hs.1], by linarith [hx2.2, hs.2]⟩, ⟨by linarith [hx.1, hs.1, ht], by linarith [hx2.2, hs.2]⟩⟩
  have hd : BSB (Icc L R) (N + 1) B (_root_.deriv g) := h.deriv
  have hdv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt (fun s => g (x + t + s) - g (x + s))
      (_root_.deriv g (x + t + s) - _root_.deriv g (x + s)) s := fun s hs => by
    have a1 := (h.diff _ (hmem s hs).1).hasDerivAt.comp_const_add x s
    have a2 := (h.diff _ (hmem s hs).2).hasDerivAt.comp_const_add (x + t) s
    exact a2.sub a1
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => g (x + t + s) - g (x + s)) (s := Icc (0 : ℝ) t)
    (C := B * t) (x := 0) (y := t)
    (fun s hs => (hdv s hs).differentiableAt)
    (fun s hs => by
      rw [(hdv s hs).deriv, Real.norm_eq_abs]
      have := hd.lip (hmem s hs).1 (hmem s hs).2
      calc |_root_.deriv g (x + t + s) - _root_.deriv g (x + s)| ≤ B * |x + t + s - (x + s)| := this
        _ = B * t := by rw [show x + t + s - (x + s) = t by ring, abs_of_nonneg ht])
    (convex_Icc 0 t) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  simp only [add_zero, Real.norm_eq_abs] at key
  have e : g (x + 2 * t) - 2 * g (x + t) + g x = (g (x + t + t) - g (x + t)) - (g (x + t) - g x) := by
    rw [show x + t + t = x + 2 * t by ring]; ring
  rw [e]
  calc _ ≤ B * t * |t - 0| := key
    _ = B * t ^ 2 := by rw [sub_zero, abs_of_nonneg ht]; ring

/-! ### Joint continuity of the Weber flow -/

/-- For fixed `h` (`|h| ≤ 1`), `(Z, V, σ) ↦ wFlow Z V h σ i j` is continuous. -/
lemma wFlow_continuous {h : ℝ} (hh : |h| ≤ 1) (i j : Fin 2) :
    Continuous (fun x : ℝ × ℝ × ℝ => wFlow x.1 x.2.1 h x.2.2 i j) := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := wFlow_lip (|x0.1| + 1) (|x0.2.1| + 1) (|x0.2.2| + 1) (by positivity) (by positivity) (by positivity)
  refine ⟨min 1 (ε / (3 * C + 1)), lt_min one_pos (by positivity), fun x hx => ?_⟩
  have hx1 : dist x x0 < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : dist x x0 < ε / (3 * C + 1) := lt_of_lt_of_le hx (min_le_right _ _)
  rw [Prod.dist_eq] at hx1 hx2
  have e1 : dist x.1 x0.1 < 1 := lt_of_le_of_lt (le_max_left _ _) hx1
  have e2 : dist x.2 x0.2 < 1 := lt_of_le_of_lt (le_max_right _ _) hx1
  rw [Prod.dist_eq] at e2
  have f1 : dist x.1 x0.1 < ε / (3 * C + 1) := lt_of_le_of_lt (le_max_left _ _) hx2
  have f2 : dist x.2 x0.2 < ε / (3 * C + 1) := lt_of_le_of_lt (le_max_right _ _) hx2
  rw [Prod.dist_eq] at f2
  have f2a : dist x.2.1 x0.2.1 < ε / (3 * C + 1) := lt_of_le_of_lt (le_max_left _ _) f2
  have f2b : dist x.2.2 x0.2.2 < ε / (3 * C + 1) := lt_of_le_of_lt (le_max_right _ _) f2
  have e2a : dist x.2.1 x0.2.1 < 1 := lt_of_le_of_lt (le_max_left _ _) e2
  have e2b : dist x.2.2 x0.2.2 < 1 := lt_of_le_of_lt (le_max_right _ _) e2
  rw [Real.dist_eq] at e1 e2a e2b f1 f2a f2b
  have b1 : |x.1| ≤ |x0.1| + 1 := by
    have := abs_sub_abs_le_abs_sub x.1 x0.1; linarith
  have b2 : |x.2.1| ≤ |x0.2.1| + 1 := by
    have := abs_sub_abs_le_abs_sub x.2.1 x0.2.1; linarith
  have b3 : |x.2.2| ≤ |x0.2.2| + 1 := by
    have := abs_sub_abs_le_abs_sub x.2.2 x0.2.2; linarith
  have := hC x.1 x.2.1 x0.1 x0.2.1 h x.2.2 x0.2.2 i j b1 b2 (by linarith [abs_nonneg x0.1])
    (by linarith [abs_nonneg x0.2.1]) hh b3 (by linarith [abs_nonneg x0.2.2])
  rw [Real.dist_eq]
  have hden : 0 < 3 * C + 1 := by positivity
  have hsum : |x.1 - x0.1| + |x.2.1 - x0.2.1| + |x.2.2 - x0.2.2| < 3 * (ε / (3 * C + 1)) := by linarith
  calc |wFlow x.1 x.2.1 h x.2.2 i j - wFlow x0.1 x0.2.1 h x0.2.2 i j|
      ≤ C * (|x.1 - x0.1| + |x.2.1 - x0.2.1| + |x.2.2 - x0.2.2|) := this
    _ ≤ C * (3 * (ε / (3 * C + 1))) := mul_le_mul_of_nonneg_left hsum.le hC0
    _ < ε := by
        rw [show C * (3 * (ε / (3 * C + 1))) = (3 * C) * ε / (3 * C + 1) by ring, div_lt_iff₀ hden]
        nlinarith

/-! ### Lipschitz bounds of the propagators -/

/-- The product `wFlow · M` with `M` bounded and Lipschitz is Lipschitz in the parameters. -/
lemma flowM_diff {BZ BV S : ℝ} (hBZ : 0 ≤ BZ) (hBV : 0 ≤ BV) (hS : 0 ≤ S) :
    ∃ C G : ℝ, 0 ≤ C ∧ 0 ≤ G ∧ ∀ (Z1 V1 Z2 V2 h σ1 σ2 : ℝ) (M1 M2 : M2) (BM d : ℝ), |Z1| ≤ BZ → |V1| ≤ BV → |Z2| ≤ BZ →
      |V2| ≤ BV → |h| ≤ 1 → |σ1| ≤ S → |σ2| ≤ S → 0 ≤ BM → (∀ k j, |M1 k j| ≤ BM) → (∀ k j, |M1 k j - M2 k j| ≤ d) →
      ∀ i j : Fin 2, |(wFlow Z1 V1 h σ1 * M1) i j - (wFlow Z2 V2 h σ2 * M2) i j| ≤
        2 * (C * (|Z1 - Z2| + |V1 - V2| + |σ1 - σ2|)) * BM + 2 * G * d := by
  obtain ⟨C, hC0, hC⟩ := wFlow_lip BZ BV S hBZ hBV hS
  set G := gronwallBound 1 (1 + flowQ BZ BV S) 0 S with hG
  have hG0 : 0 ≤ G := gronwallBound_nonneg zero_le_one (by unfold flowQ; positivity) le_rfl hS
  refine ⟨C, G, hC0, hG0, fun Z1 V1 Z2 V2 h σ1 σ2 M1 M2 BM d hZ1 hV1 hZ2 hV2 hh h1 h2 hBM hM1 hMd i j => ?_⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  set e := C * (|Z1 - Z2| + |V1 - V2| + |σ1 - σ2|) with he
  have a : ∀ k, |wFlow Z1 V1 h σ1 i k - wFlow Z2 V2 h σ2 i k| ≤ e := fun k => hC _ _ _ _ _ _ _ i k hZ1 hV1 hZ2 hV2 hh h1 h2
  have g : ∀ k, |wFlow Z2 V2 h σ2 i k| ≤ G := fun k => wFlow_entry_bound hBV hZ2 hV2 hh k i h2
  have t : ∀ k, |wFlow Z1 V1 h σ1 i k * M1 k j - wFlow Z2 V2 h σ2 i k * M2 k j| ≤ e * BM + G * d := fun k => by
    have e1 : wFlow Z1 V1 h σ1 i k * M1 k j - wFlow Z2 V2 h σ2 i k * M2 k j =
        (wFlow Z1 V1 h σ1 i k - wFlow Z2 V2 h σ2 i k) * M1 k j + wFlow Z2 V2 h σ2 i k * (M1 k j - M2 k j) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (a k) (hM1 k j) (abs_nonneg _) ((abs_nonneg _).trans (a k))
    · rw [abs_mul]; exact mul_le_mul (g k) (hMd k j) (abs_nonneg _) hG0
  have := abs_sub (wFlow Z1 V1 h σ1 i 0 * M1 0 j + wFlow Z1 V1 h σ1 i 1 * M1 1 j)
    (wFlow Z2 V2 h σ2 i 0 * M2 0 j + wFlow Z2 V2 h σ2 i 1 * M2 1 j)
  have e2 : (wFlow Z1 V1 h σ1 i 0 * M1 0 j + wFlow Z1 V1 h σ1 i 1 * M1 1 j) -
      (wFlow Z2 V2 h σ2 i 0 * M2 0 j + wFlow Z2 V2 h σ2 i 1 * M2 1 j) =
      (wFlow Z1 V1 h σ1 i 0 * M1 0 j - wFlow Z2 V2 h σ2 i 0 * M2 0 j) +
      (wFlow Z1 V1 h σ1 i 1 * M1 1 j - wFlow Z2 V2 h σ2 i 1 * M2 1 j) := by ring
  rw [e2]
  have := abs_add_le (wFlow Z1 V1 h σ1 i 0 * M1 0 j - wFlow Z2 V2 h σ2 i 0 * M2 0 j)
    (wFlow Z1 V1 h σ1 i 1 * M1 1 j - wFlow Z2 V2 h σ2 i 1 * M2 1 j)
  linarith [t 0, t 1]

lemma weberM_up_diff {Z1 Z2 U1 U2 h BZ : ℝ} (hZ1 : |Z1| ≤ BZ) (hZ2 : |Z2| ≤ BZ) (hBZ : 0 ≤ BZ) (k j : Fin 2) :
    |weberM_up U1 h Z1 k j - weberM_up U2 h Z2 k j| ≤ (1 + BZ) * (|Z1 - Z2| + |U1 - U2|) := by
  have a1 := abs_nonneg (Z1 - Z2)
  have a2 := abs_nonneg (U1 - U2)
  have hZ : |Z1 + Z2| ≤ 2 * BZ := (abs_add_le _ _).trans (by linarith)
  have sq : |Z1 ^ 2 - Z2 ^ 2| ≤ 2 * BZ * |Z1 - Z2| := by
    rw [show Z1 ^ 2 - Z2 ^ 2 = (Z1 - Z2) * (Z1 + Z2) by ring, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hZ a1]
  have hz : |Z1 / 2 - Z2 / 2| = |Z1 - Z2| / 2 := by rw [← sub_div, abs_div]; norm_num
  fin_cases k <;> fin_cases j <;> simp [weberM_up]
  · rw [hz]; nlinarith [mul_nonneg hBZ a1, mul_nonneg hBZ a2]
  · positivity
  · have e : U1 - Z1 ^ 2 / 4 - (U2 - Z2 ^ 2 / 4) = (U1 - U2) - (Z1 ^ 2 - Z2 ^ 2) / 4 := by ring
    rw [e]
    calc _ ≤ |U1 - U2| + |(Z1 ^ 2 - Z2 ^ 2) / 4| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_div]; norm_num
        nlinarith [mul_nonneg hBZ a1, mul_nonneg hBZ a2]
  · rw [hz]; nlinarith [mul_nonneg hBZ a1, mul_nonneg hBZ a2]

lemma weberM_dn_diff {Z1 Z2 U1 U2 h BZ : ℝ} (hZ1 : |Z1| ≤ BZ) (hZ2 : |Z2| ≤ BZ) (hBZ : 0 ≤ BZ) (k j : Fin 2) :
    |weberM_dn U1 h Z1 k j - weberM_dn U2 h Z2 k j| ≤ (1 + BZ) * (|Z1 - Z2| + |U1 - U2|) := by
  have a1 := abs_nonneg (Z1 - Z2)
  have a2 := abs_nonneg (U1 - U2)
  have hZ : |Z1 + Z2| ≤ 2 * BZ := (abs_add_le _ _).trans (by linarith)
  have sq : |Z1 ^ 2 - Z2 ^ 2| ≤ 2 * BZ * |Z1 - Z2| := by
    rw [show Z1 ^ 2 - Z2 ^ 2 = (Z1 - Z2) * (Z1 + Z2) by ring, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hZ a1]
  have hz : |Z1 / 2 - Z2 / 2| = |Z1 - Z2| / 2 := by rw [← sub_div, abs_div]; norm_num
  fin_cases k <;> fin_cases j <;> simp [weberM_dn]
  · rw [hz]; nlinarith [mul_nonneg hBZ a1, mul_nonneg hBZ a2]
  · positivity
  · have e : Z1 ^ 2 / 4 - U1 - (Z2 ^ 2 / 4 - U2) = (Z1 ^ 2 - Z2 ^ 2) / 4 - (U1 - U2) := by ring
    rw [e]
    calc _ ≤ |(Z1 ^ 2 - Z2 ^ 2) / 4| + |U1 - U2| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_div]; norm_num
        nlinarith [mul_nonneg hBZ a1, mul_nonneg hBZ a2]
  · rw [hz]; nlinarith [mul_nonneg hBZ a1, mul_nonneg hBZ a2]

lemma weberM_up_bd {Z U h B BU : ℝ} (hZ : |Z| ≤ B) (hU : |U| ≤ BU) (hh : |h| ≤ 1) (k j : Fin 2) :
    |weberM_up U h Z k j| ≤ B + B ^ 2 / 4 + BU + 2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hZ
  have hBU : 0 ≤ BU := (abs_nonneg _).trans hU
  have h1 : |h| ≤ 1 := hh
  have hz2 : Z ^ 2 ≤ B ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg Z) hZ 2
    rwa [sq_abs] at this
  fin_cases k <;> fin_cases j <;> simp [weberM_up]
  · rw [abs_div]; norm_num; nlinarith [sq_nonneg B]
  · nlinarith [sq_nonneg B]
  · rw [abs_le]
    have h3 := abs_le.mp hU
    have h4 := abs_le.mp hh
    constructor <;> nlinarith [sq_nonneg Z, sq_nonneg B]
  · rw [abs_div]; norm_num; nlinarith [sq_nonneg B]

lemma weberM_dn_bd {Z U h B BU : ℝ} (hZ : |Z| ≤ B) (hU : |U| ≤ BU) (hh : |h| ≤ 1) (k j : Fin 2) :
    |weberM_dn U h Z k j| ≤ B + B ^ 2 / 4 + BU + 2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hZ
  have hBU : 0 ≤ BU := (abs_nonneg _).trans hU
  have hz2 : Z ^ 2 ≤ B ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg Z) hZ 2
    rwa [sq_abs] at this
  fin_cases k <;> fin_cases j <;> simp [weberM_dn]
  · rw [abs_div]; norm_num; nlinarith [sq_nonneg B]
  · nlinarith [sq_nonneg B]
  · rw [abs_le]
    have h3 := abs_le.mp hU
    have h4 := abs_le.mp hh
    constructor <;> nlinarith [sq_nonneg Z, sq_nonneg B]
  · rw [abs_div]; norm_num; nlinarith [sq_nonneg B]

lemma abs_le_max_of_mem {L R x : ℝ} (hx : x ∈ Icc L R) : |x| ≤ max |L| |R| := by
  rw [abs_le]
  constructor
  · linarith [neg_abs_le L, le_max_left |L| |R|, hx.1]
  · linarith [le_abs_self R, le_max_right |L| |R|, hx.2]

/-- **`Π_±(u + h, h) - Π_±(u, h) = O(h)` uniformly** (`Y` with two bounded derivatives on `[L, R] ∋ u - h, u + 2h`). -/
theorem weberPi_lip {L R B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : ℝ → ℝ) (u h : ℝ), BSB (Icc L R) 2 B Y → 0 < h → h ≤ 1 → u - h ∈ Icc L R →
      u + 2 * h ∈ Icc L R →
      (∀ i j, |weberPiP Y (u + h) h i j - weberPiP Y u h i j| ≤ C * h) ∧
      (∀ i j, |weberPiM Y (u + h) h i j - weberPiM Y u h i j| ≤ C * h) := by
  set BV := max |L| |R| with hBVdef
  have hBV : 0 ≤ BV := le_max_of_le_left (abs_nonneg _)
  obtain ⟨Cw, G, hCw, hG, hw⟩ := flowM_diff (BZ := B) (BV := BV) (S := B) hB hBV hB
  set BM := B + B ^ 2 / 4 + BV + 2 with hBM
  have hBM0 : 0 ≤ BM := by positivity
  refine ⟨2 * (Cw * (2 * B + 1)) * BM + 2 * G * ((1 + B) * (B + 1)), by positivity, fun Y u h hY hh0 hh1 hl hr => ?_⟩
  have hh : |h| ≤ 1 := by rw [abs_of_pos hh0]; exact hh1
  have pu : u ∈ Icc L R := ⟨by linarith [hl.1], by linarith [hr.2]⟩
  have p1 : u + h ∈ Icc L R := ⟨by linarith [hl.1], by linarith [hr.2]⟩
  have p2 := hr
  have hYb : ∀ x ∈ Icc L R, |Y x| ≤ B := fun x hx => hY.bdd x hx
  have hVb : ∀ x ∈ Icc L R, |x| ≤ BV := fun x hx => abs_le_max_of_mem hx
  have hlip : ∀ x ∈ Icc L R, ∀ y ∈ Icc L R, |Y y - Y x| ≤ B * |y - x| := fun x hx y hy => hY.lip hx hy
  -- second differences
  have sd1 : |Y (u + 2 * h) - 2 * Y (u + h) + Y u| ≤ B * h ^ 2 := by
    have := hY.second_diff (x := u) hh0.le pu p2
    simpa using this
  have sd2 : |Y (u + h) - 2 * Y u + Y (u - h)| ≤ B * h ^ 2 := by
    have := hY.second_diff (x := u - h) hh0.le hl (by rw [show u - h + 2 * h = u + h by ring]; exact p1)
    rw [show u - h + 2 * h = u + h by ring, show u - h + h = u by ring] at this
    simpa [add_comm, add_left_comm, add_assoc] using this
  have lip1 : |Y (u + h) - Y u| ≤ B * h := by
    have := hlip u pu (u + h) p1; rwa [show u + h - u = h by ring, abs_of_pos hh0] at this
  have lip2 : |Y (u + 2 * h) - Y (u + h)| ≤ B * h := by
    have := hlip (u + h) p1 (u + 2 * h) p2
    rwa [show u + 2 * h - (u + h) = h by ring, abs_of_pos hh0] at this
  have lip3 : |Y (u - h) - Y u| ≤ B * h := by
    have := hlip u pu (u - h) hl
    rwa [show u - h - u = -h by ring, abs_neg, abs_of_pos hh0] at this
  have hdiv : ∀ a : ℝ, |a| ≤ B * h → |a / h| ≤ B := fun a ha => by
    rw [abs_div, abs_of_pos hh0, div_le_iff₀ hh0]; exact ha
  have hdiv2 : ∀ a : ℝ, |a| ≤ B * h ^ 2 → |a / h| ≤ B * h := fun a ha => by
    rw [abs_div, abs_of_pos hh0, div_le_iff₀ hh0]; nlinarith
  have hsu : ∀ x : ℝ, weberStepUp Y x h = (Y (x + h) - Y x) / h := fun x => by simp [weberStepUp, hh0.ne']
  have hsd : ∀ x : ℝ, weberStepDn Y x h = (Y (x - h) - Y x) / h := fun x => by simp [weberStepDn, hh0.ne']
  have hd1 : (1 + B) * (|Y (u + h) - Y u| + |u + h - u|) ≤ (1 + B) * (B + 1) * h := by
    rw [show u + h - u = h by ring, abs_of_pos hh0]
    nlinarith [mul_nonneg hB hh0.le]
  have close : ∀ sumd dd : ℝ, sumd ≤ (2 * B + 1) * h → dd ≤ (1 + B) * (B + 1) * h →
      2 * (Cw * sumd) * BM + 2 * G * dd ≤
        (2 * (Cw * (2 * B + 1)) * BM + 2 * G * ((1 + B) * (B + 1))) * h := by
    intro sumd dd hs hd
    have a : Cw * sumd ≤ Cw * ((2 * B + 1) * h) := mul_le_mul_of_nonneg_left hs hCw
    have b : 2 * (Cw * sumd) * BM ≤ 2 * (Cw * ((2 * B + 1) * h)) * BM := by gcongr
    have c : G * dd ≤ G * ((1 + B) * (B + 1) * h) := mul_le_mul_of_nonneg_left hd hG
    nlinarith [b, c]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · -- `Π₊`
    have e1 : weberPiP Y (u + h) h = wFlow (Y (u + h)) (u + h + h) h (weberStepUp Y (u + h) h) *
        weberM_up (u + h) h (Y (u + h)) := rfl
    have e2 : weberPiP Y u h = wFlow (Y u) (u + h) h (weberStepUp Y u h) * weberM_up u h (Y u) := rfl
    rw [e1, e2]
    have hσ1 : |weberStepUp Y (u + h) h| ≤ B := by
      rw [hsu]; exact hdiv _ (by rw [show u + h + h = u + 2 * h by ring]; exact lip2)
    have hσ2 : |weberStepUp Y u h| ≤ B := by rw [hsu]; exact hdiv _ lip1
    have hσd : |weberStepUp Y (u + h) h - weberStepUp Y u h| ≤ B * h := by
      rw [hsu, hsu, ← sub_div]
      refine (hdiv2 _ ?_)
      rw [show u + h + h = u + 2 * h by ring]
      calc _ = |Y (u + 2 * h) - 2 * Y (u + h) + Y u| := by ring_nf
        _ ≤ _ := sd1
    have hV : |u + h + h - (u + h)| = h := by rw [show u + h + h - (u + h) = h by ring, abs_of_pos hh0]
    have := hw (Y (u + h)) (u + h + h) (Y u) (u + h) h (weberStepUp Y (u + h) h) (weberStepUp Y u h)
      (weberM_up (u + h) h (Y (u + h))) (weberM_up u h (Y u)) BM ((1 + B) * (|Y (u + h) - Y u| + |u + h - u|))
      (hYb _ p1) (by rw [show u + h + h = u + 2 * h by ring]; exact hVb _ p2) (hYb _ pu) (hVb _ p1) hh hσ1 hσ2 hBM0
      (fun k j => weberM_up_bd (hYb _ p1) (hVb _ p1) hh k j)
      (fun k j => weberM_up_diff (hYb _ p1) (hYb _ pu) hB k j) i j
    refine this.trans ?_
    rw [hV]
    exact close _ _ (by nlinarith [lip1, hσd]) hd1
  · -- `Π₋`
    have e1 : weberPiM Y (u + h) h = wFlow (Y (u + h)) (u + h - h) h (weberStepDn Y (u + h) h) *
        weberM_dn (u + h) h (Y (u + h)) := rfl
    have e2 : weberPiM Y u h = wFlow (Y u) (u - h) h (weberStepDn Y u h) * weberM_dn u h (Y u) := rfl
    rw [e1, e2]
    have hσ1 : |weberStepDn Y (u + h) h| ≤ B := by
      rw [hsd, show u + h - h = u by ring]; exact hdiv _ (by rw [abs_sub_comm]; exact lip1)
    have hσ2 : |weberStepDn Y u h| ≤ B := by rw [hsd]; exact hdiv _ lip3
    have hσd : |weberStepDn Y (u + h) h - weberStepDn Y u h| ≤ B * h := by
      rw [hsd, hsd, show u + h - h = u by ring, ← sub_div]
      refine (hdiv2 _ ?_)
      calc _ = |Y (u + h) - 2 * Y u + Y (u - h)| := by
            rw [← abs_neg]; congr 1; ring
        _ ≤ _ := sd2
    have hV : |u + h - h - (u - h)| = h := by rw [show u + h - h - (u - h) = h by ring, abs_of_pos hh0]
    have := hw (Y (u + h)) (u + h - h) (Y u) (u - h) h (weberStepDn Y (u + h) h) (weberStepDn Y u h)
      (weberM_dn (u + h) h (Y (u + h))) (weberM_dn u h (Y u)) BM ((1 + B) * (|Y (u + h) - Y u| + |u + h - u|))
      (hYb _ p1) (by rw [show u + h - h = u by ring]; exact hVb _ pu) (hYb _ pu) (hVb _ hl) hh hσ1 hσ2 hBM0
      (fun k j => weberM_dn_bd (hYb _ p1) (hVb _ p1) hh k j)
      (fun k j => weberM_dn_diff (hYb _ p1) (hYb _ pu) hB k j) i j
    refine this.trans ?_
    rw [hV]
    exact close _ _ (by nlinarith [lip1, hσd]) hd1

/-! ### Three bounded derivatives of the Langer symbol -/

section Q0

variable {Par : Type*} [TopologicalSpace Par]

/-- **`𝒬₀ = bulkQQ0` has three bounded derivatives on `[-2η, c + 2η]`**, uniformly in `(μ, X) ∈ K × [Jlo, Jhi]`
(`𝒬₀ = P₀ · weberLanger0(Y, Y', ·)` with `Y ∈ C^4`, `P₀ ∈ C^4`; the jets of `Y`, `P₀` are jointly continuous). -/
theorem bulk_Q0_bsb {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 5)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    {η : ℝ} (hη : 0 < η) (hη4 : 4 * η ≤ σ) (hη32 : 32 * η < c + σ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, BSB (Icc (-(2 * η)) (c + 2 * η)) 3 B (bulkQQ0 F μ X) := by
  have hc0 : 0 < c := by linarith [hgeom.1, hgeom.2.1]
  have hσ : 0 < σ := hgeom.2.2.1
  have hctop : 0 < c + σ := by linarith
  set T : ℝ := c + σ with hT
  set S : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi with hS
  have hSc : IsCompact S := hK.prod isCompact_Icc
  set E : Set ℝ := Icc (-(T / 16)) T with hEdef
  have hE : UniqueDiffOn ℝ E := uniqueDiffOn_Icc (by linarith)
  have hJY : JetFam S (Icc 0 T) 4 (fun p u => bulkWeberY F p.1 p.2 u) :=
    bulkWeberY_jetFam hK hhyp hreg hband hgeom hoverlap
  have hJYx : JetFam S E 4 (fun p u => bulkWeberYExt F p.1 p.2 u) := jetFam_hestenes4 hctop hJY
  have hJP : JetFam S (Icc 0 T) 4 (fun p u => bulkP0 F p.1 u) :=
    (bulkP0_jetFam (Jlo := Jlo) (Jhi := Jhi) hhyp hreg hctop hgeom.2.2.2).mono_order (by norm_num)
  have hJPx : JetFam S E 4 (fun p u => bulkP0Ext F p.1 u) := jetFam_hestenes4 hctop hJP
  have hJQE : JetFam S E 3 (fun p u => bulkP0Ext F p.1 u *
      weberLanger0 (bulkWeberYExt F p.1 p.2 u) (derivWithin (bulkWeberYExt F p.1 p.2) E u) u) :=
    JetFam.mul hE 3 (hJPx.mono_order (by norm_num))
      (jetFam_comp_Y hE (k := 3) hJYx (Θ := fun x : Fin 3 → ℝ => weberLanger0 (x 0) (x 1) (x 2))
        contDiff_weberLanger0)
  have hlr : -(2 * η) < c + 2 * η := by linarith
  have hUD : UniqueDiffOn ℝ (Icc (-(2 * η)) (c + 2 * η)) := uniqueDiffOn_Icc hlr
  have hsub : Icc (-(2 * η)) (c + 2 * η) ⊆ E := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hderiv_eq : ∀ p ∈ S, ∀ x ∈ Icc (-(2 * η)) (c + 2 * η),
      derivWithin (bulkWeberYExt F p.1 p.2) E x = deriv (bulkWeberYExt F p.1 p.2) x := fun p hp x hx =>
    derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2]))
  have hJQ : JetFam S (Icc (-(2 * η)) (c + 2 * η)) 3 (fun p u => bulkQQ0 F p.1 p.2 u) := by
    refine (hJQE.restrict hE hUD hsub).congr fun p hp u hu => ?_
    beta_reduce
    rw [bulkQQ0, hderiv_eq p hp u hu]
  obtain ⟨BQ, hBQ0, hBQb⟩ := bsb_of_jetFam hSc hlr hJQ (fun p hp x hx => by
    have hx1 : -((c + σ) / 16) < x := by linarith [hx.1]
    have hx2 : x < c + σ := by linarith [hx.2]
    have hY4 := bulkYExt_contDiffAt hK hhyp hreg hband hgeom hoverlap hp.1 hp.2 hx1 hx2
    have hP4 := bulkP0Ext_contDiffAt hhyp hreg hc0 hσ hgeom.2.2.2 hp.1 hx1 hx2
    exact (hP4.of_le (by exact_mod_cast (by norm_num : 3 ≤ 4))).mul
      (weberLanger0_contDiffAt (n := 3) hY4))
  exact ⟨BQ, hBQ0, fun μ hμ X hX => hBQb (μ, X) ⟨hμ, hX⟩⟩

end Q0

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weberPi_lip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weberPi_lip

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.wFlow_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wFlow_continuous

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulk_Q0_bsb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulk_Q0_bsb

end FormalResearch.JacobiEigenvectors.Charts
