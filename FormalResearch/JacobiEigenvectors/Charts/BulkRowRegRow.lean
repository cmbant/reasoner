module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkRowRegLattice

/-!
# Paper J, Phase III P5a: the one-step difference of the lattice-minus-model defect row

Source: `thmB.tex` *Local residual*, `eq:eng-UC1`.

The defect row of the corrector chain with `A = g₀(u)`, `B = 0` is
`𝔇(u) = P(u + h/2) g(u + h) a(u) + P(u - h/2) g(u - h) b(u) - Q(u) g(u) e` (`defectRow_g_formula`, `a = Π₊ 0 k`, `b = Π₋ 0 k`).
Replacing the model symbols `p₀, q₀` by the lattice symbols `P, Q` changes it by `ε_P(u + h/2) g(u + h) a(u) + ε_P(u - h/2) g(u - h) b(u)
- ε_Q(u) g(u) e`, `ε = (symbol) - (model symbol)`.  `row_remainder_diff` bounds the difference of this change between `u` and `u + h`
by the sup bounds `E₂ ~ h²` and the shift bounds `E₃ ~ h³` of `ε`, with `g, a, b` bounded and `O(h)`-Lipschitz along one step.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

/-- Product difference: `|x₂ y₂ - x₁ y₁| ≤ d B_y + E_x d_y`. -/
lemma prod_diff {x1 x2 y1 y2 Ex d By dy : ℝ} (hx1 : |x1| ≤ Ex) (hx : |x2 - x1| ≤ d) (hy2 : |y2| ≤ By)
    (hy : |y2 - y1| ≤ dy) : |x2 * y2 - x1 * y1| ≤ d * By + Ex * dy := by
  have e : x2 * y2 - x1 * y1 = (x2 - x1) * y2 + x1 * (y2 - y1) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul hx hy2 (abs_nonneg _) ((abs_nonneg _).trans hx)
  · rw [abs_mul]
    exact mul_le_mul hx1 hy (abs_nonneg _) ((abs_nonneg _).trans hx1)

/-- The defect row of the chain with `A = g`, `B = 0`, as a function of the node. -/
def rowF (p g a b q : ℝ → ℝ) (e h u : ℝ) : ℝ :=
  p (u + h / 2) * (g (u + h) * a u) + p (u - h / 2) * (g (u - h) * b u) - q u * (g u * e)

/-- **The one-step difference of the symbol remainder of the defect row** (module docstring). -/
lemma row_remainder_diff {p0 pP q0 qQ g a b : ℝ → ℝ} {e h u E2 E3 Bg Dg Bp Dp : ℝ} (hBg : 0 ≤ Bg) (he : |e| ≤ 1)
    (hp1 : |pP (u - h / 2) - p0 (u - h / 2)| ≤ E2) (hp2 : |pP (u + h / 2) - p0 (u + h / 2)| ≤ E2)
    (hq1 : |qQ u - q0 u| ≤ E2)
    (hs1 : |(pP (u + h / 2) - p0 (u + h / 2)) - (pP (u - h / 2) - p0 (u - h / 2))| ≤ E3)
    (hs2 : |(pP (u + h + h / 2) - p0 (u + h + h / 2)) - (pP (u + h / 2) - p0 (u + h / 2))| ≤ E3)
    (hs3 : |(qQ (u + h) - q0 (u + h)) - (qQ u - q0 u)| ≤ E3)
    (hg0 : |g u| ≤ Bg) (hg1 : |g (u + h)| ≤ Bg) (hg2 : |g (u + h + h)| ≤ Bg) (hgm : |g (u - h)| ≤ Bg)
    (hdg0 : |g (u + h) - g u| ≤ Dg) (hdg1 : |g (u + h + h) - g (u + h)| ≤ Dg) (hdgm : |g u - g (u - h)| ≤ Dg)
    (ha0 : |a u| ≤ Bp) (ha1 : |a (u + h)| ≤ Bp) (hb1 : |b (u + h)| ≤ Bp)
    (hda : |a (u + h) - a u| ≤ Dp) (hdb : |b (u + h) - b u| ≤ Dp) :
    |(rowF pP g a b qQ e h (u + h) - rowF p0 g a b q0 e h (u + h)) -
        (rowF pP g a b qQ e h u - rowF p0 g a b q0 e h u)| ≤
      2 * (E3 * (Bg * Bp) + E2 * (Dg * Bp + Bg * Dp)) + (E3 * Bg + E2 * Dg) := by
  have hBp : 0 ≤ Bp := (abs_nonneg _).trans ha0
  have hmul : ∀ {x y : ℝ}, |x| ≤ Bg → |y| ≤ Bp → |x * y| ≤ Bg * Bp := fun hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hBg
  -- the three coefficient differences
  have c1 : |g (u + h + h) * a (u + h) - g (u + h) * a u| ≤ Dg * Bp + Bg * Dp :=
    prod_diff hg1 hdg1 ha1 hda
  have c2 : |g u * b (u + h) - g (u - h) * b u| ≤ Dg * Bp + Bg * Dp :=
    prod_diff hgm hdgm hb1 hdb
  have c3 : |g (u + h) * e - g u * e| ≤ Dg := by
    rw [← sub_mul, abs_mul]
    calc |g (u + h) - g u| * |e| ≤ Dg * 1 := mul_le_mul hdg0 he (abs_nonneg _) ((abs_nonneg _).trans hdg0)
      _ = Dg := mul_one _
  have b1 : |g (u + h + h) * a (u + h)| ≤ Bg * Bp := hmul hg2 ha1
  have b2 : |g u * b (u + h)| ≤ Bg * Bp := hmul hg0 hb1
  have b3 : |g (u + h) * e| ≤ Bg := by
    rw [abs_mul]
    calc |g (u + h)| * |e| ≤ Bg * 1 := mul_le_mul hg1 he (abs_nonneg _) hBg
      _ = Bg := mul_one _
  have t1 := prod_diff (x1 := pP (u + h / 2) - p0 (u + h / 2)) (x2 := pP (u + h + h / 2) - p0 (u + h + h / 2))
    (y1 := g (u + h) * a u) (y2 := g (u + h + h) * a (u + h)) hp2 hs2 b1 c1
  have t2 := prod_diff (x1 := pP (u - h / 2) - p0 (u - h / 2)) (x2 := pP (u + h / 2) - p0 (u + h / 2))
    (y1 := g (u - h) * b u) (y2 := g u * b (u + h)) hp1 hs1 b2 c2
  have t3 := prod_diff (x1 := qQ u - q0 u) (x2 := qQ (u + h) - q0 (u + h))
    (y1 := g u * e) (y2 := g (u + h) * e) hq1 hs3 b3 c3
  have eq : (rowF pP g a b qQ e h (u + h) - rowF p0 g a b q0 e h (u + h)) -
        (rowF pP g a b qQ e h u - rowF p0 g a b q0 e h u) =
      ((pP (u + h + h / 2) - p0 (u + h + h / 2)) * (g (u + h + h) * a (u + h)) -
        (pP (u + h / 2) - p0 (u + h / 2)) * (g (u + h) * a u)) +
      ((pP (u + h / 2) - p0 (u + h / 2)) * (g u * b (u + h)) -
        (pP (u - h / 2) - p0 (u - h / 2)) * (g (u - h) * b u)) -
      ((qQ (u + h) - q0 (u + h)) * (g (u + h) * e) - (qQ u - q0 u) * (g u * e)) := by
    simp only [rowF]
    rw [show u + h - h / 2 = u + h / 2 by ring, show u + h - h = u by ring]
    ring
  rw [eq]
  refine (abs_sub _ _).trans ?_
  have := abs_add_le ((pP (u + h + h / 2) - p0 (u + h + h / 2)) * (g (u + h + h) * a (u + h)) -
        (pP (u + h / 2) - p0 (u + h / 2)) * (g (u + h) * a u))
      ((pP (u + h / 2) - p0 (u + h / 2)) * (g u * b (u + h)) -
        (pP (u - h / 2) - p0 (u - h / 2)) * (g (u - h) * b u))
  nlinarith [this, t1, t2, t3]

/-- **The one-step difference of the lattice defect row**: the model row difference `D` plus the remainder of
`row_remainder_diff`. -/
lemma row_total_diff {p0 pP q0 qQ g a b : ℝ → ℝ} {e h u E2 E3 Bg Dg Bp Dp D : ℝ} (hBg : 0 ≤ Bg) (he : |e| ≤ 1)
    (hD : |rowF p0 g a b q0 e h (u + h) - rowF p0 g a b q0 e h u| ≤ D)
    (hp1 : |pP (u - h / 2) - p0 (u - h / 2)| ≤ E2) (hp2 : |pP (u + h / 2) - p0 (u + h / 2)| ≤ E2)
    (hq1 : |qQ u - q0 u| ≤ E2)
    (hs1 : |(pP (u + h / 2) - p0 (u + h / 2)) - (pP (u - h / 2) - p0 (u - h / 2))| ≤ E3)
    (hs2 : |(pP (u + h + h / 2) - p0 (u + h + h / 2)) - (pP (u + h / 2) - p0 (u + h / 2))| ≤ E3)
    (hs3 : |(qQ (u + h) - q0 (u + h)) - (qQ u - q0 u)| ≤ E3)
    (hg0 : |g u| ≤ Bg) (hg1 : |g (u + h)| ≤ Bg) (hg2 : |g (u + h + h)| ≤ Bg) (hgm : |g (u - h)| ≤ Bg)
    (hdg0 : |g (u + h) - g u| ≤ Dg) (hdg1 : |g (u + h + h) - g (u + h)| ≤ Dg) (hdgm : |g u - g (u - h)| ≤ Dg)
    (ha0 : |a u| ≤ Bp) (ha1 : |a (u + h)| ≤ Bp) (hb1 : |b (u + h)| ≤ Bp)
    (hda : |a (u + h) - a u| ≤ Dp) (hdb : |b (u + h) - b u| ≤ Dp) :
    |rowF pP g a b qQ e h (u + h) - rowF pP g a b qQ e h u| ≤
      D + (2 * (E3 * (Bg * Bp) + E2 * (Dg * Bp + Bg * Dp)) + (E3 * Bg + E2 * Dg)) := by
  have hr := row_remainder_diff hBg he hp1 hp2 hq1 hs1 hs2 hs3 hg0 hg1 hg2 hgm hdg0 hdg1 hdgm ha0 ha1 hb1 hda hdb
  have eq : rowF pP g a b qQ e h (u + h) - rowF pP g a b qQ e h u =
      ((rowF pP g a b qQ e h (u + h) - rowF p0 g a b q0 e h (u + h)) -
        (rowF pP g a b qQ e h u - rowF p0 g a b q0 e h u)) +
      (rowF p0 g a b q0 e h (u + h) - rowF p0 g a b q0 e h u) := by ring
  rw [eq]
  exact (abs_add_le _ _).trans (by linarith)

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.row_total_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms row_total_diff

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.row_remainder_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms row_remainder_diff

end FormalResearch.JacobiEigenvectors.Charts
