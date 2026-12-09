module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkLabelsRow

/-!
# Paper J, Phase III P5b: the Weber coordinate of a bulk chart is Lipschitz in `u` on the overlap (from `matchO` and the phase margin)

Source: Paper J `app_thmA.tex`, `lem:smo-bulkphase` (1) (the ratio `rho(u_{n+1}) / rho(u_n) = 1 + O(h)` needs the coordinate `t = Y / (2 sqrt u)` to move by `O(h)` between rows); `lem:cha-weber-coord`.

The chart field `matchO` says `Theta_L(u) = u phi(t(u))`, `phi(t) = arccos t - t sqrt(1 - t^2)` (`thetaL_eq`).  `phi' = -2 sqrt(1 - t^2)` is bounded away from `0` on `|t| <= sqrt(1 - delta)` (`bulk_row_margin`),
and `Theta_L` is Lipschitz (`thetaL_incr`), so `t`, and then `Y = 2 sqrt u t`, is Lipschitz on the overlap.  No smoothness field of the chart is used.

## Proved here (axiom-pinned)

* `phiW`, `phiW_hasDerivAt`, `phiW_gap`: `phi' = -2 sqrt(1 - x^2)` and the gap `phi(t') - phi(t) >= 2 sqrt(1 - s^2)(t - t')` on `[-s, s]`.
* `bulk_Y_step`: `|Y(u') - Y(u)| <= LY (u' - u)` for `c' <= u <= u' <= c`, uniformly in `(mu, X)`, from the standing assumptions.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Finset Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts

/-- `phi(x) = arccos x - x sqrt(1 - x^2)` (the phase of the Weber turning-point model: `Theta = u phi(t)`). -/
def phiW (x : ℝ) : ℝ := Real.arccos x - x * Real.sqrt (1 - x ^ 2)

lemma phiW_hasDerivAt {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : HasDerivAt phiW (-2 * Real.sqrt (1 - x ^ 2)) x := by
  have hx : 0 < 1 - x ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hx
  have ha := Real.hasDerivAt_arccos h1.ne' h2.ne
  have hq0 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
    have := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
    convert this using 1
    simp
  have hq := hq0.sqrt hx.ne'
  have hm := (hasDerivAt_id x).mul hq
  have hd := ha.sub hm
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hx.le
  have hx2 : x ^ 2 = 1 - Real.sqrt (1 - x ^ 2) ^ 2 := by linarith
  have hval : -(1 / Real.sqrt (1 - x ^ 2)) - (1 * Real.sqrt (1 - x ^ 2) + id x * (-(2 * x) / (2 * Real.sqrt (1 - x ^ 2))))
      = -2 * Real.sqrt (1 - x ^ 2) := by
    simp only [id]
    field_simp
    nlinarith [hx2]
  have hfun : phiW = Real.arccos - id * fun y : ℝ => Real.sqrt (1 - y ^ 2) := by
    funext y; simp [phiW]
  rw [hfun]
  exact hd.congr_deriv hval

lemma phiW_continuousOn {s : ℝ} (hs : s < 1) : ContinuousOn phiW (Icc (-s) s) := by
  intro x hx
  exact (phiW_hasDerivAt (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt

/-- The gap of `phi` on `[-s, s]`: `phi(t') - phi(t) >= 2 sqrt(1 - s^2) (t - t')` for `t' <= t`. -/
lemma phiW_gap {s t t' : ℝ} (hs : s < 1) (ht : t ∈ Icc (-s) s) (ht' : t' ∈ Icc (-s) s) (htt : t' ≤ t) :
    2 * Real.sqrt (1 - s ^ 2) * (t - t') ≤ phiW t' - phiW t := by
  have hdiff : DifferentiableOn ℝ phiW (interior (Icc (-s) s)) := by
    intro x hx
    rw [interior_Icc] at hx
    exact (phiW_hasDerivAt (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
  have hder : ∀ x ∈ interior (Icc (-s) s), deriv phiW x ≤ -(2 * Real.sqrt (1 - s ^ 2)) := by
    intro x hx
    rw [interior_Icc] at hx
    rw [(phiW_hasDerivAt (by linarith [hx.1]) (by linarith [hx.2])).deriv]
    have : Real.sqrt (1 - s ^ 2) ≤ Real.sqrt (1 - x ^ 2) := by
      apply Real.sqrt_le_sqrt
      have : x ^ 2 ≤ s ^ 2 := by nlinarith [hx.1, hx.2]
      linarith
    linarith
  have := (convex_Icc (-s) s).image_sub_le_mul_sub_of_deriv_le (phiW_continuousOn hs) hdiff hder t' ht' t ht htt
  linarith

lemma abs_phiW_le {x : ℝ} (hx : |x| ≤ 1) : |phiW x| ≤ Real.pi + 1 := by
  unfold phiW
  have h1 : 0 ≤ Real.arccos x := Real.arccos_nonneg x
  have h2 : Real.arccos x ≤ Real.pi := Real.arccos_le_pi x
  have h3 : Real.sqrt (1 - x ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [sq_nonneg x]
  have h4 : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have h5 : |x * Real.sqrt (1 - x ^ 2)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg h4]
    calc |x| * Real.sqrt (1 - x ^ 2) ≤ 1 * 1 := mul_le_mul hx h3 h4 zero_le_one
      _ = 1 := one_mul _
  have := abs_le.mp h5
  rw [abs_le]
  constructor <;> linarith [this.1, this.2]


/-- **The coordinate `t` is Lipschitz** (pure arithmetic): `Theta = u phi(t)`, `Theta' = u' phi(t')`, `0 <= Theta' - Theta <= pi (u' - u)`, `t, t'` in `[-s, s]` give `|t' - t| <= (2 pi + 1) (u' - u) / (c' 2 sqrt(1 - s^2))`. -/
lemma t_lip {s t t' u u' c' Θ Θ' : ℝ} (hs : s < 1) (hs0 : 0 ≤ s) (hc' : 0 < c') (hu : c' ≤ u) (huu' : u ≤ u')
    (ht : t ∈ Icc (-s) s) (ht' : t' ∈ Icc (-s) s) (hΘ : Θ = u * phiW t) (hΘ' : Θ' = u' * phiW t')
    (hΔ0 : 0 ≤ Θ' - Θ) (hΔ1 : Θ' - Θ ≤ Real.pi * (u' - u)) :
    |t' - t| ≤ (2 * Real.pi + 1) * (u' - u) / (c' * (2 * Real.sqrt (1 - s ^ 2))) := by
  have hupos : 0 < u := lt_of_lt_of_le hc' hu
  have hu'pos : 0 < u' := lt_of_lt_of_le hupos huu'
  have hu'c' : c' ≤ u' := hu.trans huu'
  have hd0 : 0 ≤ u' - u := by linarith
  have hs2 : 0 < 1 - s ^ 2 := by nlinarith
  have hsq : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hs2
  have hs1' : ∀ y ∈ Icc (-s) s, |y| ≤ 1 := fun y hy => abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hphB := abs_phiW_le (hs1' _ ht)
  have hkey : (phiW t - phiW t') * (u * u') = Θ * (u' - u) - u * (Θ' - Θ) := by
    have e1 : phiW t = Θ / u := by rw [hΘ]; field_simp
    have e2 : phiW t' = Θ' / u' := by rw [hΘ']; field_simp
    rw [e1, e2]
    field_simp
    ring
  have hΘb : |Θ| ≤ u * (Real.pi + 1) := by
    rw [hΘ, abs_mul, abs_of_pos hupos]
    exact mul_le_mul_of_nonneg_left hphB hupos.le
  have hnum : |Θ * (u' - u) - u * (Θ' - Θ)| ≤ (2 * Real.pi + 1) * u * (u' - u) := by
    have a1 : |Θ * (u' - u)| ≤ u * (Real.pi + 1) * (u' - u) := by
      rw [abs_mul, abs_of_nonneg hd0]; exact mul_le_mul_of_nonneg_right hΘb hd0
    have a2 : |u * (Θ' - Θ)| ≤ u * (Real.pi * (u' - u)) := by
      rw [abs_mul, abs_of_pos hupos, abs_of_nonneg hΔ0]; exact mul_le_mul_of_nonneg_left hΔ1 hupos.le
    calc |Θ * (u' - u) - u * (Θ' - Θ)| ≤ |Θ * (u' - u)| + |u * (Θ' - Θ)| := abs_sub _ _
      _ ≤ u * (Real.pi + 1) * (u' - u) + u * (Real.pi * (u' - u)) := add_le_add a1 a2
      _ = (2 * Real.pi + 1) * u * (u' - u) := by ring
  have hphid : |phiW t - phiW t'| ≤ (2 * Real.pi + 1) * (u' - u) / c' := by
    have h1 : |phiW t - phiW t'| * (u * u') ≤ (2 * Real.pi + 1) * u * (u' - u) := by
      calc |phiW t - phiW t'| * (u * u') = |(phiW t - phiW t') * (u * u')| := by
            rw [abs_mul, abs_of_pos (mul_pos hupos hu'pos)]
        _ = |Θ * (u' - u) - u * (Θ' - Θ)| := by rw [hkey]
        _ ≤ (2 * Real.pi + 1) * u * (u' - u) := hnum
    rw [le_div_iff₀ hc']
    have h2 : |phiW t - phiW t'| * u' ≤ (2 * Real.pi + 1) * (u' - u) := by
      have h3 : u * (|phiW t - phiW t'| * u') ≤ u * ((2 * Real.pi + 1) * (u' - u)) := by
        calc u * (|phiW t - phiW t'| * u') = |phiW t - phiW t'| * (u * u') := by ring
          _ ≤ (2 * Real.pi + 1) * u * (u' - u) := h1
          _ = u * ((2 * Real.pi + 1) * (u' - u)) := by ring
      exact le_of_mul_le_mul_left h3 hupos
    calc |phiW t - phiW t'| * c' ≤ |phiW t - phiW t'| * u' := mul_le_mul_of_nonneg_left hu'c' (abs_nonneg _)
      _ ≤ (2 * Real.pi + 1) * (u' - u) := h2
  have hg : 2 * Real.sqrt (1 - s ^ 2) * |t' - t| ≤ |phiW t - phiW t'| := by
    rcases le_total t' t with h | h
    · have := phiW_gap hs ht ht' h
      have hn : 0 ≤ 2 * Real.sqrt (1 - s ^ 2) * (t - t') := mul_nonneg (by positivity) (by linarith)
      rw [abs_of_nonpos (by linarith : t' - t ≤ 0), abs_of_nonpos (by linarith : phiW t - phiW t' ≤ 0)]
      linarith
    · have := phiW_gap hs ht' ht h
      have hn : 0 ≤ 2 * Real.sqrt (1 - s ^ 2) * (t' - t) := mul_nonneg (by positivity) (by linarith)
      rw [abs_of_nonneg (by linarith : 0 ≤ t' - t), abs_of_nonneg (by linarith : 0 ≤ phiW t - phiW t')]
      linarith
  rw [le_div_iff₀ (by positivity)]
  have h4 : |t' - t| * (2 * Real.sqrt (1 - s ^ 2)) ≤ (2 * Real.pi + 1) * (u' - u) / c' := by
    calc |t' - t| * (2 * Real.sqrt (1 - s ^ 2)) = 2 * Real.sqrt (1 - s ^ 2) * |t' - t| := by ring
      _ ≤ _ := hg.trans hphid
  rw [le_div_iff₀ hc'] at h4
  linarith

/-- From the Lipschitz bound of `t = Y / (2 sqrt u)` to that of `Y = 2 sqrt u t` (pure arithmetic): `|t| <= 1`, `|t' - t| <= Lt (u' - u)`, `0 < c' <= u <= u' <= c`. -/
lemma Y_lip_arith {Y Y' t t' u u' c c' Lt : ℝ} (hc' : 0 < c') (hu : c' ≤ u) (huu' : u ≤ u') (hu'c : u' ≤ c)
    (htd : t = Y / (2 * Real.sqrt u)) (htd' : t' = Y' / (2 * Real.sqrt u')) (ht : |t| ≤ 1) (htt : |t' - t| ≤ Lt * (u' - u)) :
    |Y' - Y| ≤ (2 * Real.sqrt c * Lt + 1 / Real.sqrt c') * (u' - u) := by
  have hupos : 0 < u := lt_of_lt_of_le hc' hu
  have hu'pos : 0 < u' := lt_of_lt_of_le hupos huu'
  have hd0 : 0 ≤ u' - u := by linarith
  have hsc' : 0 < Real.sqrt c' := Real.sqrt_pos.mpr hc'
  have hsu0 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hupos
  have hsu0' : 0 < Real.sqrt u' := Real.sqrt_pos.mpr hu'pos
  have hY : ∀ v Yv : ℝ, 0 < v → Yv = 2 * Real.sqrt v * (Yv / (2 * Real.sqrt v)) := by
    intro v Yv hv
    have : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    field_simp
  have hsu : Real.sqrt u' ≤ Real.sqrt c := Real.sqrt_le_sqrt hu'c
  have hsd : Real.sqrt u' - Real.sqrt u ≤ (u' - u) / (2 * Real.sqrt c') := by
    have hu1 : Real.sqrt c' ≤ Real.sqrt u := Real.sqrt_le_sqrt hu
    have e : (Real.sqrt u' - Real.sqrt u) * (Real.sqrt u' + Real.sqrt u) = u' - u := by
      nlinarith [Real.sq_sqrt hupos.le, Real.sq_sqrt hu'pos.le]
    have hsp : 2 * Real.sqrt c' ≤ Real.sqrt u' + Real.sqrt u := by
      have hu2 : Real.sqrt c' ≤ Real.sqrt u' := Real.sqrt_le_sqrt (hu.trans huu')
      linarith
    have hnn : 0 ≤ Real.sqrt u' - Real.sqrt u := sub_nonneg.mpr (Real.sqrt_le_sqrt huu')
    rw [le_div_iff₀ (by positivity)]
    calc (Real.sqrt u' - Real.sqrt u) * (2 * Real.sqrt c') ≤ (Real.sqrt u' - Real.sqrt u) * (Real.sqrt u' + Real.sqrt u) :=
          mul_le_mul_of_nonneg_left hsp hnn
      _ = u' - u := e
  have hsd0 : 0 ≤ Real.sqrt u' - Real.sqrt u := sub_nonneg.mpr (Real.sqrt_le_sqrt huu')
  have hdec : Y' - Y = 2 * Real.sqrt u' * (t' - t) + 2 * (Real.sqrt u' - Real.sqrt u) * t := by
    have a1 := hY u Y hupos
    have a2 := hY u' Y' hu'pos
    rw [← htd] at a1
    rw [← htd'] at a2
    linear_combination a2 - a1
  rw [hdec]
  have b1 : |2 * Real.sqrt u' * (t' - t)| ≤ 2 * Real.sqrt c * Lt * (u' - u) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt u')]
    calc 2 * Real.sqrt u' * |t' - t| ≤ 2 * Real.sqrt c * (Lt * (u' - u)) :=
          mul_le_mul (by linarith) htt (abs_nonneg _) (by positivity)
      _ = 2 * Real.sqrt c * Lt * (u' - u) := by ring
  have b2 : |2 * (Real.sqrt u' - Real.sqrt u) * t| ≤ 1 / Real.sqrt c' * (u' - u) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (Real.sqrt u' - Real.sqrt u))]
    calc 2 * (Real.sqrt u' - Real.sqrt u) * |t| ≤ 2 * ((u' - u) / (2 * Real.sqrt c')) * 1 :=
          mul_le_mul (by linarith) ht (abs_nonneg _) (by positivity)
      _ = 1 / Real.sqrt c' * (u' - u) := by field_simp
  calc _ ≤ |2 * Real.sqrt u' * (t' - t)| + |2 * (Real.sqrt u' - Real.sqrt u) * t| := abs_add_le _ _
    _ ≤ _ := add_le_add b1 b2
    _ = _ := by ring

section Chart

variable {Par : Type*} [TopologicalSpace Par] {G : SymbolFamily Par} {P : Set Par} {Jlo Jhi : ℝ} {m : ℕ} {U V : ℝ → ℝ → ℝ}

/-- **The Weber coordinate is Lipschitz in `u` on the overlap**: `|Y(u') - Y(u)| <= LY (u' - u)` for `c' <= u <= u' <= c`, uniformly in `(mu, X)`.  Proof: `Theta_L = u phi(t)` (`thetaL_eq`), `Theta_L` is Lipschitz
(`thetaL_incr`), `phi` has `|phi'| >= 2 sqrt(delta)` on the margin `|t| <= sqrt(1 - delta)` (`bulk_row_margin`, `phiW_gap`). -/
theorem bulk_Y_step (C : BulkWeberChart G P Jlo Jhi m U V) {Kd r : ℕ} (hr : StdAssump G P Kd r) :
    ∃ LY : ℝ, 0 ≤ LY ∧ ∀ μ ∈ P, ∀ X ∈ Icc Jlo Jhi, ∀ u u' : ℝ, C.c' ≤ u → u ≤ u' → u' ≤ C.c →
      |C.Y μ X u' - C.Y μ X u| ≤ LY * (u' - u) := by
  obtain ⟨hc'0, hc'c, hσ, hcL, hcH, -⟩ := C.consts_pos
  obtain ⟨ε, hε0, hε1, hmarg⟩ := C.theta_margin
  have hc0 : 0 < C.c := lt_trans hc'0 hc'c
  have hcLL : C.c < G.L := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = C.σ * C.cH / (4 * C.c) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hsqδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδpos
  obtain ⟨Lt, hLt⟩ : ∃ Lt : ℝ, Lt = (2 * Real.pi + 1) / (C.c' * (2 * Real.sqrt δ)) := ⟨_, rfl⟩
  have hLt0 : 0 ≤ Lt := by rw [hLt]; positivity
  refine ⟨2 * Real.sqrt C.c * Lt + 1 / Real.sqrt C.c', by positivity, ?_⟩
  intro μ hμ X hX u u' hu hu' hu'c
  have hupos : 0 < u := lt_of_lt_of_le hc'0 hu
  have hu'pos : 0 < u' := lt_of_lt_of_le hupos hu'
  have huc : u ≤ C.c := hu'.trans hu'c
  have hu'c' : C.c' ≤ u' := hu.trans hu'
  have hm1 : (C.Y μ X u / (2 * Real.sqrt u)) ^ 2 ≤ 1 - δ := by
    rw [hδ]; exact bulk_row_margin C hμ hX hu huc
  have hm2 : (C.Y μ X u' / (2 * Real.sqrt u')) ^ 2 ≤ 1 - δ := by
    rw [hδ]; exact bulk_row_margin C hμ hX hu'c' hu'c
  have hδ1 : δ ≤ 1 := by nlinarith [sq_nonneg (C.Y μ X u / (2 * Real.sqrt u))]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (1 - δ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hs1 : s < 1 := by rw [hs]; exact (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hss : 1 - s ^ 2 = δ := by rw [hs, Real.sq_sqrt (by linarith)]; ring
  have hts : ∀ y : ℝ, y ^ 2 ≤ 1 - δ → y ∈ Icc (-s) s := by
    intro y hy
    have := Real.abs_le_sqrt hy
    rw [← hs] at this
    exact abs_le.mp this
  have ht : C.Y μ X u / (2 * Real.sqrt u) ∈ Icc (-s) s := hts _ hm1
  have ht' : C.Y μ X u' / (2 * Real.sqrt u') ∈ Icc (-s) s := hts _ hm2
  obtain ⟨g, hyp, hG2, hB2⟩ := stdAssump_hyp_C2 hr hμ
  have hw := (C.overlap_in_well μ hμ X hX).1
  have hsabs : ∀ y ∈ Icc (-s) s, |y| ≤ 1 := fun y hy => abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hΘ := thetaL_eq C hμ hX (u := u) (by linarith) huc hupos (hsabs _ ht)
  have hΘ' := thetaL_eq C hμ hX (u := u') (by linarith) hu'c hu'pos (hsabs _ ht')
  have hinc := thetaL_incr (L := G.L) G.L_pos hyp hG2 hB2 X hc'0 hcLL hε1 (hmarg μ hμ X hX) hu hu' hu'c
  have hacos0 : 0 ≤ Real.arccos (1 - ε) := Real.arccos_nonneg _
  have hd0 : 0 ≤ u' - u := by linarith
  have hΔ0 : 0 ≤ thetaL G.L (G.G 0 μ) (G.B 0 μ) X u' - thetaL G.L (G.G 0 μ) (G.B 0 μ) X u := by
    have := mul_nonneg hd0 hacos0
    linarith [hinc.1]
  have hΔ1 : thetaL G.L (G.G 0 μ) (G.B 0 μ) X u' - thetaL G.L (G.G 0 μ) (G.B 0 μ) X u ≤ Real.pi * (u' - u) := by
    have := mul_nonneg hd0 hacos0
    nlinarith only [hinc.2, this]
  have htt := t_lip hs1 hs0 hc'0 hu hu' ht ht' hΘ hΘ' hΔ0 hΔ1
  rw [hss] at htt
  have htt' : |C.Y μ X u' / (2 * Real.sqrt u') - C.Y μ X u / (2 * Real.sqrt u)| ≤ Lt * (u' - u) := by
    refine htt.trans (le_of_eq ?_)
    rw [hLt]; ring
  exact Y_lip_arith hc'0 hu hu' hu'c rfl rfl (hsabs _ ht) htt'

end Chart

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulk_Y_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bulk_Y_step

end FormalResearch.JacobiEigenvectors.TheoremA

end
