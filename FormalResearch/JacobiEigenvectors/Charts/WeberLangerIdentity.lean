module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberLangerZero
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkReg
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordSoftModel
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkLocalOmod
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeber

/-!
# Paper J, charts (Phase III, `P2b`): the Langer identity from the matched actions

Source: `charts.tex` `lem:cha-L` (`eq:cha-G4`, `eq:cha-matched`), `app_engine.tex` (proof of `lem:cha-L`).

Differentiating the matched-action identities `eq:tha-matchO` (oscillatory side) and `eq:tha-matchF` (forbidden
side) along the coordinate `Y` gives `d/du S_mod(u, Y(u)) = θ_ph`; with the closed form of `Π_±(u, 0)`
(`WeberLangerZero.lean`) this is the Langer condition `P₀ (Π₊₁₁ + Π₋₁₁)(u, 0) = Q₀(u)` (`eq:eng-langer`).
The turning point `u_-` is covered by continuity: both sides are continuous on the closed interval, because the
closed form is built from the *entire* functions `f₁, f₂`.

* `weberLanger0_osc`, `weberLanger0_forb`: the pointwise trigonometric / hyperbolic algebra.
* `hasDerivAt_Omod_comp`, `hasDerivAt_Fmod_comp`: chain rule for the model actions along a curve.
* `hasDerivAt_thetaL`, `hasDerivAt_forbIntegral`: derivatives of the physical actions.
* `WeberLangerData`, `weberLanger_of_data`: the Langer identity on `[0, T]` for any `C¹` coordinate `Y` satisfying the
  matched actions (the bulk chart is `WeberLangerBulk.lean`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.Engine

/-! ### Pointwise algebra -/


/-- **Oscillatory side, pointwise** (`lem:cha-L`): if `Z² < 4u` and the derivative of the matched action
`S_mod(u, Y(u)) = u arccos t - ...` equals the physical phase, i.e.
`arccos(Z/(2√u)) - √(u - Z²/4) Z' = arccos(Q/(2√u P₀))` with `|Q| ≤ 2√u P₀`, then `P₀ Λ = Q` for the Langer
symbol `Λ = weberLanger0`.  (`Z a - 2 q b = 2√u cos(α - ω Z')` with `ω = √(u - Z²/4)`.) -/
lemma weberLanger0_osc {Z Z' u P0 Qv : ℝ} (hu : 0 < u) (hZ : Z ^ 2 < 4 * u) (hP : 0 < P0)
    (hQ : Qv ^ 2 ≤ 4 * u * P0 ^ 2)
    (hder : Real.arccos (Z / (2 * Real.sqrt u)) - Real.sqrt (u - Z ^ 2 / 4) * Z' =
      Real.arccos (Qv / (2 * Real.sqrt u * P0))) :
    P0 * weberLanger0 Z Z' u = Qv := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hs2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have h2s : 0 < 2 * Real.sqrt u := by positivity
  have hω2 : 0 < u - Z ^ 2 / 4 := by linarith
  set ω := Real.sqrt (u - Z ^ 2 / 4) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.mpr hω2
  have hωsq : ω ^ 2 = u - Z ^ 2 / 4 := Real.sq_sqrt hω2.le
  -- t = Z / (2 √u) ∈ (-1, 1)
  set t := Z / (2 * Real.sqrt u) with ht
  have htsq : t ^ 2 = Z ^ 2 / (4 * u) := by
    rw [ht, div_pow, mul_pow, hs2]; norm_num
  have ht1 : t ^ 2 < 1 := by rw [htsq, div_lt_one (by linarith)]; exact hZ
  have ht_le : -1 ≤ t ∧ t ≤ 1 := ⟨by nlinarith only [ht1], by nlinarith only [ht1]⟩
  have hcos : Real.cos (Real.arccos t) = t := Real.cos_arccos ht_le.1 ht_le.2
  have hsin : Real.sin (Real.arccos t) = Real.sqrt (1 - t ^ 2) := Real.sin_arccos t
  -- ω = √u · sin α
  have hωs : ω = Real.sqrt u * Real.sqrt (1 - t ^ 2) := by
    rw [hω, ← Real.sqrt_mul hu.le]
    congr 1
    rw [htsq]; field_simp
  -- r = Qv / (2 √u P0) ∈ [-1, 1]
  set r := Qv / (2 * Real.sqrt u * P0) with hr
  have h2sP : 0 < 2 * Real.sqrt u * P0 := by positivity
  have hrsq : r ^ 2 ≤ 1 := by
    rw [hr, div_pow, div_le_one (by positivity), mul_pow, mul_pow, hs2]; nlinarith only [hQ]
  have hr_le : -1 ≤ r ∧ r ≤ 1 := ⟨by nlinarith only [hrsq], by nlinarith only [hrsq]⟩
  have hcosr : Real.cos (Real.arccos r) = r := Real.cos_arccos hr_le.1 hr_le.2
  -- α - φ = arccos r
  set α := Real.arccos t
  have hαφ : α - ω * Z' = Real.arccos r := hder
  have hcosd : Real.cos (α - ω * Z') = r := by rw [hαφ, hcosr]
  rw [Real.cos_sub, hcos, hsin] at hcosd
  -- closed form of a, b
  have hq : weberQ0 Z u = -(ω ^ 2) := by unfold weberQ0; rw [hωsq]; ring
  have hqneg : weberQ0 Z u < 0 := by rw [hq]; nlinarith only [hω0]
  have hsqrt : Real.sqrt (-weberQ0 Z u) = ω := by
    rw [hq, neg_neg, Real.sqrt_sq hω0.le]
  have ha : weberA0 Z Z' u = Real.cos (ω * Z') := by
    unfold weberA0; rw [weberFlowA_neg_q hqneg, hsqrt]
  have hb : weberB0 Z Z' u = Real.sin (ω * Z') / ω := by
    unfold weberB0; rw [weberFlowB_neg_q hqneg, hsqrt]
  have hLam : weberLanger0 Z Z' u = 2 * Real.sqrt u * r := by
    unfold weberLanger0
    rw [ha, hb, hq]
    have hZt : Z = 2 * Real.sqrt u * t := by rw [ht]; field_simp
    generalize ω * Z' = φ at hcosd ⊢
    have e1 : ω ^ 2 * (Real.sin φ / ω) = ω * Real.sin φ := by field_simp
    have e2 : Z * Real.cos φ - 2 * -ω ^ 2 * (Real.sin φ / ω) = Z * Real.cos φ + 2 * (ω * Real.sin φ) := by
      rw [← e1]; ring
    rw [e2, hωs, hZt, ← hcosd]
    ring
  rw [hLam, hr]
  field_simp





/-- **Forbidden side, pointwise** (`lem:cha-L`): if `Z² > 4u`, `ε Z > 0`, `ε = ±1`, `ε Q ≥ 2√u P₀` and the
derivative of the matched action satisfies
`arccosh(εZ/(2√u)) - ε √(Z²/4 - u) Z' = arccosh(εQ/(2√u P₀))`, then `P₀ Λ = Q`.
(`Z a - 2 q b = 2√u ε cosh(β - ε Ω Z')`.) -/
lemma weberLanger0_forb {Z Z' u P0 Qv ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hu : 0 < u) (hZ : 4 * u < Z ^ 2)
    (hεZ : 0 < ε * Z) (hP : 0 < P0) (hρ : 1 ≤ ε * Qv / (2 * Real.sqrt u * P0))
    (hder : arccoshR (ε * Z / (2 * Real.sqrt u)) - ε * Real.sqrt (Z ^ 2 / 4 - u) * Z' =
      arccoshR (ε * Qv / (2 * Real.sqrt u * P0))) :
    P0 * weberLanger0 Z Z' u = Qv := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with h | h <;> simp [h]
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hs2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have h2s : 0 < 2 * Real.sqrt u := by positivity
  have hΩ2 : 0 < Z ^ 2 / 4 - u := by linarith
  set Ω := Real.sqrt (Z ^ 2 / 4 - u) with hΩ
  have hΩ0 : 0 < Ω := Real.sqrt_pos.mpr hΩ2
  have hΩsq : Ω ^ 2 = Z ^ 2 / 4 - u := Real.sq_sqrt hΩ2.le
  set x := ε * Z / (2 * Real.sqrt u) with hx
  have hx0 : 0 < x := div_pos hεZ h2s
  have hxsq : x ^ 2 = Z ^ 2 / (4 * u) := by
    rw [hx, div_pow, mul_pow, mul_pow, hs2, hε2]; norm_num
  have hx1 : 1 < x ^ 2 := by rw [hxsq, one_lt_div (by linarith)]; exact hZ
  have hx1' : 1 ≤ x := by nlinarith only [hx1, hx0]
  have hcoshβ : Real.cosh (Real.arcosh x) = x := Real.cosh_arcosh hx1'
  have hsinhβ : Real.sinh (Real.arcosh x) = Real.sqrt (x ^ 2 - 1) := Real.sinh_arcosh hx1'
  have hΩs : Ω = Real.sqrt u * Real.sqrt (x ^ 2 - 1) := by
    rw [hΩ, ← Real.sqrt_mul hu.le]
    congr 1
    rw [hxsq]; field_simp
  set ρ := ε * Qv / (2 * Real.sqrt u * P0) with hρdef
  have hcoshγ : Real.cosh (Real.arcosh ρ) = ρ := Real.cosh_arcosh hρ
  have hβγ : Real.arcosh x - ε * (Ω * Z') = Real.arcosh ρ := by
    have : arccoshR x = Real.arcosh x := rfl
    have h2 : arccoshR ρ = Real.arcosh ρ := rfl
    rw [← h2, ← this, ← hder]; ring
  -- closed form of a, b
  have hq : weberQ0 Z u = Ω ^ 2 := by unfold weberQ0; rw [hΩsq]
  have hqpos : 0 < weberQ0 Z u := by rw [hq]; positivity
  have hsqrt : Real.sqrt (weberQ0 Z u) = Ω := by rw [hq, Real.sqrt_sq hΩ0.le]
  have ha : weberA0 Z Z' u = Real.cosh (Ω * Z') := by
    unfold weberA0; rw [weberFlowA_pos hqpos, hsqrt]
  have hb : weberB0 Z Z' u = Real.sinh (Ω * Z') / Ω := by
    unfold weberB0; rw [weberFlowB_pos hqpos, hsqrt]
  have hLam : weberLanger0 Z Z' u = 2 * Real.sqrt u * ε * ρ := by
    unfold weberLanger0
    rw [ha, hb, hq]
    have hZt : Z = 2 * Real.sqrt u * ε * x := by
      have : 2 * Real.sqrt u * ε * x = ε ^ 2 * Z := by rw [hx]; field_simp
      rw [this, hε2, one_mul]
    generalize Ω * Z' = φ at hβγ ⊢
    have e1 : Ω ^ 2 * (Real.sinh φ / Ω) = Ω * Real.sinh φ := by field_simp
    have e2 : Z * Real.cosh φ - 2 * Ω ^ 2 * (Real.sinh φ / Ω) = Z * Real.cosh φ - 2 * (Ω * Real.sinh φ) := by
      rw [← e1]; ring
    have hc : Real.cosh (Real.arcosh x - ε * φ) = Real.cosh (Real.arcosh x) * Real.cosh φ -
        ε * (Real.sinh (Real.arcosh x) * Real.sinh φ) := by
      rw [Real.cosh_sub]
      rcases hε with h | h
      · simp [h]
      · simp [h, Real.cosh_neg, Real.sinh_neg]
    rw [hβγ, hcoshγ, hcoshβ, hsinhβ] at hc
    rw [e2, hc, hΩs, hZt]
    linear_combination (2 * Real.sqrt u * Real.sqrt (x ^ 2 - 1) * Real.sinh φ) * hε2
  rw [hLam, hρdef]
  field_simp
  linear_combination Qv * hε2



/-! ### Chain rule for the model actions -/



/-- Chain rule from partial derivatives: if `Φ` is differentiable at `(u, z(u))` with partials `a` (in `u`) and
`b` (in `z`), then `d/du Φ(u, z(u)) = a + b z'`. -/
lemma hasDerivAt_comp_partials {Φ : ℝ → ℝ → ℝ} {u a b z' : ℝ} {zf : ℝ → ℝ}
    (hΦ : DifferentiableAt ℝ (fun p : ℝ × ℝ => Φ p.1 p.2) (u, zf u))
    (ha : HasDerivAt (fun v => Φ v (zf u)) a u) (hb : HasDerivAt (Φ u) b (zf u))
    (hz : HasDerivAt zf z' u) :
    HasDerivAt (fun v => Φ v (zf v)) (a + b * z') u := by
  set g : ℝ × ℝ → ℝ := fun p => Φ p.1 p.2 with hg
  have hF := hΦ.hasFDerivAt
  have hc : HasDerivAt (fun v : ℝ => (v, zf v)) ((1 : ℝ), z') u := (hasDerivAt_id u).prodMk hz
  have h1 := hF.comp_hasDerivAt u hc
  have hc1 : HasDerivAt (fun v : ℝ => (v, zf u)) ((1 : ℝ), (0 : ℝ)) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u (zf u))
  have h1a := hF.comp_hasDerivAt u hc1
  have hc2 : HasDerivAt (fun z : ℝ => (u, z)) ((0 : ℝ), (1 : ℝ)) (zf u) :=
    (hasDerivAt_const (zf u) u).prodMk (hasDerivAt_id (zf u))
  have h2 := hF.comp_hasDerivAt (zf u) hc2
  have e1 : fderiv ℝ g (u, zf u) (1, 0) = a := h1a.unique ha
  have e2 : fderiv ℝ g (u, zf u) (0, 1) = b := h2.unique hb
  have hsplit : ((1 : ℝ), z') = ((1 : ℝ), (0 : ℝ)) + z' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have : (fderiv ℝ g (u, zf u)) ((1 : ℝ), z') = a + b * z' := by
    rw [hsplit, map_add, map_smul, e1, e2]; simp [mul_comm]
  rw [this] at h1
  exact h1

/-- Chain rule for the oscillatory model action `Omod` along a curve `Y` in the open oscillatory region:
`d/du Omod(u, Y(u)) = arccos(Y/(2√u)) - (1/2) √(4u - Y²) Y'`. -/
lemma hasDerivAt_Omod_comp {Y : ℝ → ℝ} {u y' : ℝ} (hu : 0 < u) (hz : |Y u| < 2 * Real.sqrt u)
    (hY : HasDerivAt Y y' u) :
    HasDerivAt (fun v => Omod v (Y v))
      (Real.arccos (Y u / (2 * Real.sqrt u)) + (-(1 / 2) * Real.sqrt (4 * u - Y u ^ 2)) * y') u := by
  have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ |q.2| < 2 * Real.sqrt q.1} :=
    (isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_fst).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) (continuous_const.mul (Real.continuous_sqrt.comp continuous_fst)))
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => Omod p.1 p.2) (u, Y u) :=
    ((Omod_contDiffOn3.contDiffAt (hopen.mem_nhds ⟨hu, hz⟩)).differentiableAt (by norm_num))
  exact hasDerivAt_comp_partials hd (hasDerivAt_Omod_u hu hz) (hasDerivAt_Omod_z hu hz) hY

lemma hasDerivAt_Fmod_z {u z : ℝ} (hz : 0 < z) (h : 4 * u < z ^ 2) :
    HasDerivAt (Fmod u) ((1 / 2) * Real.sqrt (z ^ 2 - 4 * u)) z := by
  have := (hasDerivAt_Ftilde_z hz h).add_const ((1 / 2) * u * Real.log u)
  exact this

lemma hasDerivAt_Fmod_u {u z : ℝ} (hu : 0 < u) (hz : 0 < z) (h : 4 * u < z ^ 2) :
    HasDerivAt (fun v => Fmod v z) (-arccoshR (z / (2 * Real.sqrt u))) u := by
  have h1 := hasDerivAt_Ftilde_u hz h
  have h2 := (((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')).const_mul (1 / 2))
  have h3 := h1.add h2
  have e : (fun v => Fmod v z) = fun v => Ftilde v z + (1 / 2) * (id v * Real.log v) := by
    funext v; simp [Fmod]; ring
  rw [e]
  refine h3.congr_deriv ?_
  have hd : 0 < z ^ 2 - 4 * u := by linarith
  have hpos : 0 < z + Real.sqrt (z ^ 2 - 4 * u) := by
    have := Real.sqrt_nonneg (z ^ 2 - 4 * u); linarith
  rw [arccoshR_div_two_sqrt hu h.le hz, Real.log_div hpos.ne' (by norm_num)]
  simp only [id_eq]
  field_simp
  ring

/-- Chain rule for the forbidden model action `Fmod` along a curve `z` in the open forbidden region:
`d/du Fmod(u, z(u)) = -arccosh(z/(2√u)) + (1/2) √(z² - 4u) z'`. -/
lemma hasDerivAt_Fmod_comp {z : ℝ → ℝ} {u z' : ℝ} (hu : 0 < u) (hz : 0 < z u) (h : 4 * u < z u ^ 2)
    (hzd : HasDerivAt z z' u) :
    HasDerivAt (fun v => Fmod v (z v))
      (-arccoshR (z u / (2 * Real.sqrt u)) + ((1 / 2) * Real.sqrt (z u ^ 2 - 4 * u)) * z') u := by
  have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ 4 * q.1 < q.2 ^ 2} :=
    (isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_snd).inter
      (isOpen_lt (continuous_const.mul continuous_fst) (continuous_snd.pow 2))
  have hF : DifferentiableAt ℝ (fun p : ℝ × ℝ => Ftilde p.1 p.2) (u, z u) :=
    (Ftilde_contDiffOn3.contDiffAt (hopen.mem_nhds ⟨hz, h⟩)).differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => Fmod p.1 p.2) (u, z u) := by
    have : (fun p : ℝ × ℝ => Fmod p.1 p.2) = fun p => Ftilde p.1 p.2 + (1 / 2) * (p.1 * Real.log p.1) := by
      funext p; simp [Fmod]; ring
    rw [this]
    exact hF.add ((differentiableAt_fst.mul (differentiableAt_fst.log hu.ne')).const_mul _)
  exact hasDerivAt_comp_partials hd (hasDerivAt_Fmod_u hu hz h) (hasDerivAt_Fmod_z hz h) hzd



/-! ### Derivatives of the physical actions -/



/-- `√E₀(u) = √u · P₀(u)` with `P₀ = √((L - u) G₀)`. -/
lemma sqrt_E0_eq {L u : ℝ} {G0 : ℝ → ℝ} (hu : 0 ≤ u) :
    Real.sqrt (E0 L G0 u) = Real.sqrt u * Real.sqrt ((L - u) * G0 u) := by
  unfold E0
  rw [mul_assoc, Real.sqrt_mul hu]

/-- On `(0, L)` the denominator `2 √E₀` is positive. -/
lemma E0_pos {L u : ℝ} {G0 : ℝ → ℝ} (hu : 0 < u) (huL : u < L) (hG : 0 < G0 u) : 0 < E0 L G0 u := by
  unfold E0; have : 0 < L - u := by linarith
  positivity

lemma continuousOn_ratio {L X : ℝ} {G0 B0 : ℝ → ℝ} (hG : ContinuousOn G0 (Icc 0 L))
    (hB : ContinuousOn B0 (Icc 0 L)) (hGpos : ∀ v ∈ Icc 0 L, 0 < G0 v) {s : Set ℝ} (hs : s ⊆ Ioo 0 L) (ε : ℝ) :
    ContinuousOn (fun v => ε * (X - B0 v) / (2 * Real.sqrt (E0 L G0 v))) s := by
  have hsI : s ⊆ Icc 0 L := fun v hv => Ioo_subset_Icc_self (hs hv)
  refine (continuousOn_const.mul (continuousOn_const.sub (hB.mono hsI))).div ?_ ?_
  · refine continuousOn_const.mul (ContinuousOn.sqrt ?_)
    unfold E0
    exact ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (hG.mono hsI))
  · intro v hv
    have := hs hv
    have := E0_pos this.1 this.2 (hGpos v (hsI hv))
    positivity

/-- `d/du Θ_L(u) = arccos(Q₀/(2√E₀))` (`eq:tha-matchO`), for `0 < u < L`, `G₀ > 0`, `G₀, B₀` continuous. -/
lemma hasDerivAt_thetaL {L X u : ℝ} {G0 B0 : ℝ → ℝ} (hu : 0 < u) (huL : u < L)
    (hG : ContinuousOn G0 (Icc 0 L)) (hB : ContinuousOn B0 (Icc 0 L)) (hGpos : ∀ v ∈ Icc 0 L, 0 < G0 v) :
    HasDerivAt (thetaL L G0 B0 X) (Real.arccos ((X - B0 u) / (2 * Real.sqrt (E0 L G0 u)))) u := by
  set f : ℝ → ℝ := fun v => Real.arccos ((X - B0 v) / (2 * Real.sqrt (E0 L G0 v))) with hf
  have hcontOn : ContinuousOn f (Ioo 0 L) := by
    have := continuousOn_ratio (X := X) hG hB hGpos (subset_refl (Ioo 0 L)) 1
    refine Real.continuous_arccos.comp_continuousOn (this.congr fun v _ => by simp)
  have hmem : u ∈ Ioo 0 L := ⟨hu, huL⟩
  have hint : IntervalIntegrable f volume 0 u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le]
    refine IntegrableOn.of_bound (isCompact_Icc.measure_lt_top.trans_le' (measure_mono Ioc_subset_Icc_self))
      ((hcontOn.mono (fun v (hv : v ∈ Ioc 0 u) => (⟨hv.1, lt_of_le_of_lt hv.2 huL⟩ : v ∈ Ioo 0 L))).aestronglyMeasurable measurableSet_Ioc)
      Real.pi (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi _
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcontOn.stronglyMeasurableAtFilter isOpen_Ioo u hmem) (hcontOn.continuousAt (isOpen_Ioo.mem_nhds hmem))

lemma continuousOn_arccoshR : ContinuousOn arccoshR (Ici 1) := by
  unfold arccoshR
  refine ContinuousOn.log (by fun_prop) fun x hx => ?_
  have : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
  have : (1 : ℝ) ≤ x := hx
  positivity

/-- `d/du ∫_u^{u_-} arccosh(ε Q₀/(2√E₀)) = -arccosh(ε Q₀(u)/(2√E₀(u)))` on `(0, u_-)` (`eq:tha-matchF`), provided the
argument is `≥ 1` on `(0, u_-]`. -/
lemma hasDerivAt_forbIntegral {L X us ε u : ℝ} {G0 B0 : ℝ → ℝ} (hu : 0 < u) (hus : u < us) (husL : us < L)
    (hG : ContinuousOn G0 (Icc 0 L)) (hB : ContinuousOn B0 (Icc 0 L)) (hGpos : ∀ v ∈ Icc 0 L, 0 < G0 v)
    (hge : ∀ v ∈ Ioc 0 us, 1 ≤ ε * (X - B0 v) / (2 * Real.sqrt (E0 L G0 v))) :
    HasDerivAt (fun w => ∫ v in w..us, arccoshR (ε * (X - B0 v) / (2 * Real.sqrt (E0 L G0 v))))
      (-arccoshR (ε * (X - B0 u) / (2 * Real.sqrt (E0 L G0 u)))) u := by
  set g : ℝ → ℝ := fun v => arccoshR (ε * (X - B0 v) / (2 * Real.sqrt (E0 L G0 v))) with hg
  have hsub : Ioc 0 us ⊆ Ioo 0 L := fun v hv => ⟨hv.1, lt_of_le_of_lt hv.2 husL⟩
  have hcontIoc : ContinuousOn g (Ioc 0 us) :=
    continuousOn_arccoshR.comp (continuousOn_ratio hG hB hGpos hsub ε) (fun v hv => hge v hv)
  have hmem : u ∈ Ioo 0 us := ⟨hu, hus⟩
  have hcontOo : ContinuousOn g (Ioo 0 us) := hcontIoc.mono Ioo_subset_Ioc_self
  have hint : IntervalIntegrable g volume u us :=
    (hcontIoc.mono (fun v hv => ⟨lt_of_lt_of_le hu hv.1, hv.2⟩ : Icc u us ⊆ Ioc 0 us)).intervalIntegrable_of_Icc hus.le
  have hrew : (fun w => ∫ v in w..us, g v) = fun w => -(∫ v in us..w, g v) := by
    ext w; exact intervalIntegral.integral_symm us w
  rw [hrew]
  exact (intervalIntegral.integral_hasDerivAt_right hint.symm
    (hcontOo.stronglyMeasurableAtFilter isOpen_Ioo u hmem) (hcontOo.continuousAt (isOpen_Ioo.mem_nhds hmem))).neg




/-! ### The Langer identity on `[0, T]` -/

/-- **Inputs of the Langer identity** on `[0, T]` for a coordinate `Y` (`lem:cha-L`): the principal symbols
`G₀ > 0`, `B₀` (continuous on `[0, L]`), the turning point `u_- = us ∈ [0, T)` with `T(·; X) < 0` before and `> 0`
after it, the sign `ε = sgn(X - B₀(0)) = ±1` of the forbidden collar (when it is non-empty, `us > 0`), and `Y` of class `C¹` on `[0, T]` with the matched
actions `eq:tha-matchO` (`Omod u (Y u) = Θ_L(u)` on `[u_-, T]`) and `eq:tha-matchF` (`Fmod u (ε Y(u)) = ∫_u^{u_-} …`,
`ε Y > 0`, on `(0, u_-)`).  The chart `Y = bulkWeberY` satisfies these (`WeberLangerBulk.lean`). -/
structure WeberLangerData (L : ℝ) (G0 B0 : ℝ → ℝ) (X us T ε : ℝ) (Y : ℝ → ℝ) : Prop where
  hT : 0 < T
  hus0 : 0 ≤ us
  hus : us < T
  hTL : T < L
  hG : ContinuousOn G0 (Icc 0 L)
  hB : ContinuousOn B0 (Icc 0 L)
  hGpos : ∀ v ∈ Icc 0 L, 0 < G0 v
  Tpos : ∀ u ∈ Ioc us T, 0 < Tfun L G0 B0 X u
  Tneg : ∀ u ∈ Ico 0 us, Tfun L G0 B0 X u < 0
  Tus : Tfun L G0 B0 X us = 0
  hε : 0 < us → ε = 1 ∨ ε = -1
  hεQ : 0 < us → ∀ v ∈ Icc 0 us, 0 < ε * (X - B0 v)
  hY : ∀ u ∈ Icc 0 T, ContDiffAt ℝ 1 Y u
  Ysq_osc : ∀ u ∈ Ioc us T, Y u ^ 2 < 4 * u
  Ysq_forb : ∀ u ∈ Ico 0 us, 4 * u < Y u ^ 2
  matchO : ∀ u ∈ Icc us T, Omod u (Y u) = thetaL L G0 B0 X u
  matchF : ∀ u ∈ Ioo 0 us, 0 < ε * Y u ∧
    Fmod u (ε * Y u) = ∫ v in u..us, arccoshR (ε * (X - B0 v) / (2 * Real.sqrt (E0 L G0 v)))

namespace WeberLangerData

variable {L : ℝ} {G0 B0 : ℝ → ℝ} {X us T ε : ℝ} {Y : ℝ → ℝ}

lemma P0_pos (D : WeberLangerData L G0 B0 X us T ε Y) {u : ℝ} (hu : u ∈ Icc 0 T) :
    0 < Real.sqrt ((L - u) * G0 u) :=
  Real.sqrt_pos.mpr (mul_pos (by linarith [hu.2, D.hTL]) (D.hGpos u ⟨hu.1, by linarith [hu.2, D.hTL]⟩))

lemma sq_P0 (D : WeberLangerData L G0 B0 X us T ε Y) {u : ℝ} (hu : u ∈ Icc 0 T) :
    Real.sqrt ((L - u) * G0 u) ^ 2 = (L - u) * G0 u :=
  Real.sq_sqrt (D.P0_pos hu).le |> fun _ => Real.sq_sqrt (mul_pos (by linarith [hu.2, D.hTL])
    (D.hGpos u ⟨hu.1, by linarith [hu.2, D.hTL]⟩)).le

/-- `T > 0` gives `Q² ≤ 4 u P₀²`. -/
lemma Q_sq_le (D : WeberLangerData L G0 B0 X us T ε Y) {u : ℝ} (hu : u ∈ Icc 0 T)
    (hT : 0 ≤ Tfun L G0 B0 X u) : (X - B0 u) ^ 2 ≤ 4 * u * Real.sqrt ((L - u) * G0 u) ^ 2 := by
  rw [D.sq_P0 hu]
  unfold Tfun E0 at hT
  nlinarith only [hT]

lemma hasDerivAt_Y (D : WeberLangerData L G0 B0 X us T ε Y) {u : ℝ} (hu : u ∈ Icc 0 T) :
    HasDerivAt Y (deriv Y u) u :=
  ((D.hY u hu).differentiableAt (by norm_num)).hasDerivAt

/-- `√(4u - Z²) = 2 √(u - Z²/4)`. -/
lemma sqrt_four_sub (u Z : ℝ) : Real.sqrt (4 * u - Z ^ 2) = 2 * Real.sqrt (u - Z ^ 2 / 4) := by
  rw [show 4 * u - Z ^ 2 = 4 * (u - Z ^ 2 / 4) by ring, Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]

/-- The oscillatory interior `(u_-, T)`. -/
lemma langer_osc (D : WeberLangerData L G0 B0 X us T ε Y) {u : ℝ} (hu : u ∈ Ioo us T) :
    Real.sqrt ((L - u) * G0 u) * weberLanger0 (Y u) (deriv Y u) u = X - B0 u := by
  have hu0 : 0 < u := lt_of_le_of_lt D.hus0 hu.1
  have huI : u ∈ Icc 0 T := ⟨hu0.le, hu.2.le⟩
  have huL : u < L := lt_trans hu.2 D.hTL
  have hz : |Y u| < 2 * Real.sqrt u := by
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hu0.le]; nlinarith only [D.Ysq_osc u ⟨hu.1, hu.2.le⟩]
  have hOd := hasDerivAt_Omod_comp hu0 hz (D.hasDerivAt_Y huI)
  have heq : thetaL L G0 B0 X =ᶠ[𝓝 u] fun v => Omod v (Y v) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact (D.matchO v ⟨hv.1.le, hv.2.le⟩).symm
  have hd1 := hOd.congr_of_eventuallyEq heq
  have hd2 := hasDerivAt_thetaL (X := X) hu0 huL D.hG D.hB D.hGpos
  have hD := hd1.unique hd2
  have hP := D.P0_pos huI
  have hE : Real.sqrt (E0 L G0 u) = Real.sqrt u * Real.sqrt ((L - u) * G0 u) := sqrt_E0_eq hu0.le
  rw [hE, show 2 * (Real.sqrt u * Real.sqrt ((L - u) * G0 u)) =
    2 * Real.sqrt u * Real.sqrt ((L - u) * G0 u) by ring, sqrt_four_sub] at hD
  refine weberLanger0_osc hu0 (D.Ysq_osc u ⟨hu.1, hu.2.le⟩) hP (D.Q_sq_le huI (D.Tpos u ⟨hu.1, hu.2.le⟩).le) ?_
  rw [← hD]; ring

/-- The forbidden interior `(0, u_-)`. -/
lemma langer_forb (D : WeberLangerData L G0 B0 X us T ε Y) {u : ℝ} (hu : u ∈ Ioo 0 us) :
    Real.sqrt ((L - u) * G0 u) * weberLanger0 (Y u) (deriv Y u) u = X - B0 u := by
  have hus : 0 < us := lt_trans hu.1 hu.2
  have huI : u ∈ Icc 0 T := ⟨hu.1.le, by linarith [hu.2, D.hus]⟩
  have huL : u < L := by linarith [hu.2, D.hus, D.hTL]
  have husL : us < L := by linarith [D.hus, D.hTL]
  have hε2 : ε ^ 2 = 1 := by rcases D.hε hus with h | h <;> simp [h]
  obtain ⟨hzpos, hFeq⟩ := D.matchF u hu
  have h4 : 4 * u < (ε * Y u) ^ 2 := by rw [mul_pow, hε2, one_mul]; exact D.Ysq_forb u ⟨hu.1.le, hu.2⟩
  have hzd : HasDerivAt (fun v => ε * Y v) (ε * deriv Y u) u := (D.hasDerivAt_Y huI).const_mul ε
  have hFd := hasDerivAt_Fmod_comp hu.1 hzpos h4 hzd
  -- ratio ≥ 1 on `(0, u_-]`
  have hge : ∀ v ∈ Ioc 0 us, 1 ≤ ε * (X - B0 v) / (2 * Real.sqrt (E0 L G0 v)) := by
    intro v hv
    have hvL : v < L := lt_of_le_of_lt hv.2 husL
    have hEpos := E0_pos hv.1 hvL (D.hGpos v ⟨hv.1.le, hvL.le⟩)
    have h2 : 0 < 2 * Real.sqrt (E0 L G0 v) := by positivity
    have hTle : Tfun L G0 B0 X v ≤ 0 := by
      rcases hv.2.eq_or_lt with rfl | hlt
      · exact D.Tus.le
      · exact (D.Tneg v ⟨hv.1.le, hlt⟩).le
    have hq := D.hεQ hus v ⟨hv.1.le, hv.2⟩
    rw [one_le_div h2]
    unfold Tfun at hTle
    have hsq : (2 * Real.sqrt (E0 L G0 v)) ^ 2 = 4 * E0 L G0 v := by
      rw [mul_pow, Real.sq_sqrt hEpos.le]; ring
    by_contra hlt
    have hlt := not_le.mp hlt
    nlinarith only [hlt, hq, hTle, hsq, h2, hε2]
  have hRd := hasDerivAt_forbIntegral (X := X) (ε := ε) hu.1 hu.2 husL D.hG D.hB D.hGpos hge
  have heq : (fun w => ∫ v in w..us, arccoshR (ε * (X - B0 v) / (2 * Real.sqrt (E0 L G0 v)))) =ᶠ[𝓝 u]
      fun v => Fmod v (ε * Y v) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact (D.matchF v hv).2.symm
  have hd1 := hFd.congr_of_eventuallyEq heq
  have hD := hd1.unique hRd
  have hP := D.P0_pos huI
  have hE : Real.sqrt (E0 L G0 u) = Real.sqrt u * Real.sqrt ((L - u) * G0 u) := sqrt_E0_eq hu.1.le
  have hrat := hge u ⟨hu.1, hu.2.le⟩
  rw [hE, show 2 * (Real.sqrt u * Real.sqrt ((L - u) * G0 u)) =
    2 * Real.sqrt u * Real.sqrt ((L - u) * G0 u) by ring] at hD hrat
  have hsq : Real.sqrt ((ε * Y u) ^ 2 - 4 * u) = 2 * Real.sqrt ((ε * Y u) ^ 2 / 4 - u) := by
    rw [show (ε * Y u) ^ 2 - 4 * u = 4 * ((ε * Y u) ^ 2 / 4 - u) by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  rw [hsq] at hD
  have hεY2 : (ε * Y u) ^ 2 / 4 = Y u ^ 2 / 4 := by rw [mul_pow, hε2, one_mul]
  rw [hεY2] at hD
  refine weberLanger0_forb (D.hε hus) hu.1 (D.Ysq_forb u ⟨hu.1.le, hu.2⟩) hzpos hP hrat ?_
  have : arccoshR (ε * Y u / (2 * Real.sqrt u)) - ε * Real.sqrt (Y u ^ 2 / 4 - u) * deriv Y u =
      arccoshR (ε * (X - B0 u) / (2 * Real.sqrt u * Real.sqrt ((L - u) * G0 u))) := by
    linarith only [hD]
  exact this

/-- **The Langer identity on `[0, T]`** (`lem:cha-L`, `eq:eng-langer`): for every `u ∈ [0, T]`,
`P₀(u) (Π₊(u,0)₁₁ + Π₋(u,0)₁₁) = X - B₀(u)` with `P₀ = √((L - u) G₀(u))`.  The oscillatory and forbidden
interiors come from `langer_osc`, `langer_forb`; the turning point and the end points follow by continuity. -/
theorem langer (D : WeberLangerData L G0 B0 X us T ε Y) :
    ∀ u ∈ Icc 0 T, Real.sqrt ((L - u) * G0 u) * (weberPiP Y u 0 0 0 + weberPiM Y u 0 0 0) = X - B0 u := by
  have hcont : ContinuousOn (fun u => Real.sqrt ((L - u) * G0 u) * weberLanger0 (Y u) (deriv Y u) u - (X - B0 u))
      (Icc 0 T) := by
    have hsub : Icc 0 T ⊆ Icc 0 L := Icc_subset_Icc le_rfl D.hTL.le
    refine ContinuousOn.sub (ContinuousOn.mul (ContinuousOn.sqrt ((continuousOn_const.sub continuousOn_id).mul
      (D.hG.mono hsub))) ?_) (continuousOn_const.sub (D.hB.mono hsub))
    intro u hu
    have h0 : ContDiffAt ℝ ((0 : ℕ) : WithTop ℕ∞) (fun v => weberLanger0 (Y v) (deriv Y v) v) u :=
      weberLanger0_contDiffAt (n := 0) (D.hY u hu)
    exact h0.continuousAt.continuousWithinAt
  have hclosed : IsClosed (Icc 0 T ∩ (fun u => Real.sqrt ((L - u) * G0 u) * weberLanger0 (Y u) (deriv Y u) u -
      (X - B0 u)) ⁻¹' {0}) := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hD : Ioo 0 us ∪ Ioo us T ⊆ Icc 0 T ∩ (fun u => Real.sqrt ((L - u) * G0 u) * weberLanger0 (Y u) (deriv Y u) u -
      (X - B0 u)) ⁻¹' {0} := by
    intro u hu
    rcases hu with hu | hu
    · exact ⟨⟨hu.1.le, by linarith [hu.2, D.hus]⟩, by simp [D.langer_forb hu]⟩
    · exact ⟨⟨(lt_of_le_of_lt D.hus0 hu.1).le, hu.2.le⟩, by simp [D.langer_osc hu]⟩
  have hdense : Icc 0 T ⊆ closure (Ioo 0 us ∪ Ioo us T) := by
    rcases D.hus0.eq_or_lt with h0 | h0
    · subst h0
      simp only [Ioo_self, empty_union]
      rw [closure_Ioo D.hT.ne]
    · rw [closure_union, closure_Ioo h0.ne, closure_Ioo (ne_of_lt D.hus)]
      intro u hu
      rcases le_total u us with h | h
      · exact Or.inl ⟨hu.1, h⟩
      · exact Or.inr ⟨h, hu.2⟩
  intro u hu
  have := closure_minimal hD hclosed (hdense hu)
  have h0 := this.2
  simp only [mem_preimage, mem_singleton_iff] at h0
  rw [weberPiP_add_weberPiM_zero]
  linarith only [h0]

end WeberLangerData


/-- info: 'FormalResearch.JacobiEigenvectors.Charts.WeberLangerData.langer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeberLangerData.langer

end FormalResearch.JacobiEigenvectors.Charts
