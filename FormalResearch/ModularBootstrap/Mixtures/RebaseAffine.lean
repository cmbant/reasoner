module

public import FormalResearch.ModularBootstrap.Mixtures.RebaseVague

/-!
# `pmix:rebase` (c): the exact affine transport between the original and the rebased chart

`positive_mixtures.tex`, Lemma PM.1 (c).  With `m = n^{1/6}`, `m' = (n')^{1/6}` (`n' = n - 12 r`) the two Airy charts
of the same crossing measure are exactly affinely related on `t ≥ 0`:

`u_n(t) = l(u_{n'}(t))`, `l(s) = (m/m') s + β ξ_* m (m^3 - m'^3)`, and `J_n(t) = (m'/m) J_{n'}(t)`.

Hence the weighted push-forwards are related by `wpush_n = (m/m') • (l_* wpush_{n'})` (`wpush_eq_affine`), and
local finiteness of the rebased push-forward gives local finiteness of the original one
(`isLocallyFiniteMeasure_wpush_of_rebase`).  This discharges the local-finiteness hypothesis `hlf₁` of
`rebase_vague_iff` (`rebase_vague_iff_of_lf`): for measures carried by `(0, ∞)` only the rebased push-forwards need to
be locally finite.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Rigidity

section SixthRoot

variable {n : ℝ}

private lemma sixth_pow' (hn : 0 < n) : (n ^ ((1 : ℝ) / 6)) ^ 6 = n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num

private lemma rpow_two_thirds_eq' (hn : 0 < n) : n ^ ((2 : ℝ) / 3) = (n ^ ((1 : ℝ) / 6)) ^ 4 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num

private lemma rpow_third_eq' (hn : 0 < n) : n ^ ((1 : ℝ) / 3) = (n ^ ((1 : ℝ) / 6)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num

private lemma sqrt_eq_cube' (hn : 0 < n) : √n = (n ^ ((1 : ℝ) / 6)) ^ 3 := by
  have hm : 0 < n ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn _
  conv_lhs => rw [← sixth_pow' hn]
  rw [show (n ^ ((1 : ℝ) / 6)) ^ 6 = ((n ^ ((1 : ℝ) / 6)) ^ 3) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

/-- `uAiry n t = -β (√(3t) m - ξ_* m^4)`, `m = n^{1/6}`. -/
lemma uAiry_eq_sixth (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    uAiry n t = -betaTip * (√(3 * t) * (n ^ ((1 : ℝ) / 6)) - xiStar * (n ^ ((1 : ℝ) / 6)) ^ 4) := by
  have hm : 0 < n ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn _
  unfold uAiry
  rw [Real.sqrt_div (by linarith) n, sqrt_eq_cube' hn, rpow_two_thirds_eq' hn]
  field_simp

/-- `jAiry n t = 2 √(3t) / (3 β m)`, `m = n^{1/6}`. -/
lemma jAiry_eq_sixth (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    jAiry n t = 2 * √(3 * t) / (3 * betaTip * (n ^ ((1 : ℝ) / 6))) := by
  have hm : 0 < n ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn _
  have hb := betaTip_pos
  unfold jAiry
  rw [Real.sqrt_div (by linarith) n, sqrt_eq_cube' hn, rpow_third_eq' hn]
  field_simp

end SixthRoot

/-- The affine map `l_n` of the transport `u_n = l_n ∘ u_{n'}` (`m = n^{1/6}`, `m' = (n')^{1/6}`):
`l(s) = (m/m') s + β ξ_* m (m^3 - m'^3)`. -/
noncomputable def chartAffine (n n' s : ℝ) : ℝ :=
  (n ^ ((1 : ℝ) / 6) / n' ^ ((1 : ℝ) / 6)) * s +
    betaTip * xiStar * n ^ ((1 : ℝ) / 6) * ((n ^ ((1 : ℝ) / 6)) ^ 3 - (n' ^ ((1 : ℝ) / 6)) ^ 3)

/-- **Exact affine transport of the Airy chart**: for `n, n' > 0` and `t ≥ 0`, `u_n(t) = l(u_{n'}(t))`. -/
theorem uAiry_eq_chartAffine {n n' : ℝ} (hn : 0 < n) (hn' : 0 < n') {t : ℝ} (ht : 0 ≤ t) :
    uAiry n t = chartAffine n n' (uAiry n' t) := by
  have hm' : 0 < n' ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn' _
  rw [uAiry_eq_sixth hn ht, uAiry_eq_sixth hn' ht]
  unfold chartAffine
  field_simp
  ring

/-- **Exact transport of the Jacobian**: `J_n(t) = (m'/m) J_{n'}(t)` for `t ≥ 0`. -/
theorem jAiry_eq_ratio {n n' : ℝ} (hn : 0 < n) (hn' : 0 < n') {t : ℝ} (ht : 0 ≤ t) :
    jAiry n t = (n' ^ ((1 : ℝ) / 6) / n ^ ((1 : ℝ) / 6)) * jAiry n' t := by
  have hm : 0 < n ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn _
  have hm' : 0 < n' ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn' _
  have hb := betaTip_pos
  rw [jAiry_eq_sixth hn ht, jAiry_eq_sixth hn' ht]
  field_simp

lemma chartAffine_eq (n n' s : ℝ) :
    chartAffine n n' s = (n ^ ((1 : ℝ) / 6) / n' ^ ((1 : ℝ) / 6)) * s + (chartAffine n n' 0) := by
  unfold chartAffine; ring

lemma continuous_chartAffine (n n' : ℝ) : Continuous (chartAffine n n') := by
  unfold chartAffine; fun_prop

/-- The weighted push-forwards of the two charts are related by the affine map `l`:
`wpush_n = (m/m') • (l_* wpush_{n'})`, for `ν` carried by `(0, ∞)`. -/
theorem wpush_eq_affine {n n' : ℝ} (hn : 0 < n) (hn' : 0 < n') (W : ℝ → ℝ) (hW : Measurable W)
    (ν : Measure ℝ) (hν : ν (Iic 0) = 0) :
    wpush (uAiry n) (jAiry n) W ν =
      ENNReal.ofReal (n ^ ((1 : ℝ) / 6) / n' ^ ((1 : ℝ) / 6)) •
        (wpush (uAiry n') (jAiry n') W ν).map (chartAffine n n') := by
  have hm : 0 < n ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn _
  have hm' : 0 < n' ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn' _
  have hae : ∀ᵐ t ∂ν, 0 < t := by
    rw [ae_iff, show {t : ℝ | ¬ 0 < t} = Iic 0 by ext t; simp]
    exact hν
  have hmeasJ : ∀ c : ℝ, Measurable fun t => ENNReal.ofReal (W t / jAiry c t) := fun c => by
    have : Measurable (jAiry c) := by unfold jAiry; fun_prop
    fun_prop
  have hmu : ∀ c : ℝ, Measurable (uAiry c) := fun c => by unfold uAiry; fun_prop
  set k : ℝ := n ^ ((1 : ℝ) / 6) / n' ^ ((1 : ℝ) / 6) with hk
  have hk0 : 0 ≤ k := by positivity
  -- density comparison
  have hdens : (fun t => ENNReal.ofReal (W t / jAiry n t)) =ᵐ[ν]
      fun t => ENNReal.ofReal k * ENNReal.ofReal (W t / jAiry n' t) := by
    filter_upwards [hae] with t ht
    rw [← ENNReal.ofReal_mul hk0, jAiry_eq_ratio hn hn' ht.le]
    congr 1
    rw [hk]
    field_simp
  have hwd : ν.withDensity (fun t => ENNReal.ofReal (W t / jAiry n t)) =
      ENNReal.ofReal k • ν.withDensity (fun t => ENNReal.ofReal (W t / jAiry n' t)) := by
    rw [withDensity_congr_ae hdens]
    have := withDensity_smul (μ := ν) (r := ENNReal.ofReal k) (hmeasJ n')
    simpa [Pi.smul_def, smul_eq_mul] using this
  unfold wpush
  rw [hwd, Measure.map_smul, Measure.map_map (continuous_chartAffine n n').measurable (hmu n')]
  · congr 1
    refine Measure.map_congr ?_
    have hac : ν.withDensity (fun t => ENNReal.ofReal (W t / jAiry n' t)) ≪ ν :=
      withDensity_absolutelyContinuous _ _
    exact hac.ae_le (hae.mono fun t ht => uAiry_eq_chartAffine hn hn' ht.le)
  · exact (hmu n).aemeasurable

/-- Local finiteness of the rebased weighted push-forward gives that of the original one. -/
theorem isLocallyFiniteMeasure_wpush_of_rebase {n n' : ℝ} (hn : 0 < n) (hn' : 0 < n') (W : ℝ → ℝ)
    (hW : Measurable W) (ν : Measure ℝ) (hν : ν (Iic 0) = 0)
    [h : IsLocallyFiniteMeasure (wpush (uAiry n') (jAiry n') W ν)] :
    IsLocallyFiniteMeasure (wpush (uAiry n) (jAiry n) W ν) := by
  have hm : 0 < n ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn _
  have hm' : 0 < n' ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn' _
  set k : ℝ := n ^ ((1 : ℝ) / 6) / n' ^ ((1 : ℝ) / 6) with hk
  have hk0 : 0 < k := by positivity
  have heq := wpush_eq_affine hn hn' W hW ν hν
  -- preimage of a compact set under the affine map is compact
  have hpre : ∀ K : Set ℝ, IsCompact K → IsCompact (chartAffine n n' ⁻¹' K) := fun K hK => by
    have himg : chartAffine n n' ⁻¹' K =
        (fun s => k⁻¹ * (s - chartAffine n n' 0)) '' K := by
      ext s
      constructor
      · intro hs
        refine ⟨chartAffine n n' s, hs, ?_⟩
        have e : chartAffine n n' s = k * s + chartAffine n n' 0 := chartAffine_eq n n' s
        show k⁻¹ * (chartAffine n n' s - chartAffine n n' 0) = s
        rw [e, add_sub_cancel_right, inv_mul_cancel_left₀ hk0.ne']
      · rintro ⟨x, hx, rfl⟩
        show chartAffine n n' _ ∈ K
        have e : chartAffine n n' (k⁻¹ * (x - chartAffine n n' 0)) =
            k * (k⁻¹ * (x - chartAffine n n' 0)) + chartAffine n n' 0 := chartAffine_eq _ _ _
        rw [e, mul_inv_cancel_left₀ hk0.ne', sub_add_cancel]
        exact hx
    rw [himg]
    exact hK.image (by fun_prop)
  refine ⟨fun x => ?_⟩
  obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds x
  refine ⟨K, hKnhds, ?_⟩
  rw [heq, smul_apply, Measure.map_apply (continuous_chartAffine n n').measurable hKc.measurableSet]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hpre K hKc).measure_lt_top)

/-- **`pmix:rebase` (c)**, vague convergence, with only the rebased push-forwards assumed locally finite
(`rebase_vague_iff` with `hlf₁` discharged by the exact affine transport). -/
theorem rebase_vague_iff_of_lf {r : ℝ} (hr : 0 ≤ r) {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hn0 : ∀ j, 12 * r < n j)
    (ν : ℕ → Measure ℝ) (hν : ∀ j, ν j (Iic 0) = 0) (W : ℕ → ℝ → ℝ)
    (hW : ∀ j, Measurable (W j)) (hW0 : ∀ j t, 0 < t → 0 ≤ W j t)
    (hlf₂ : ∀ j, IsLocallyFiniteMeasure
      (wpush (uAiry (n j - 12 * r)) (jAiry (n j - 12 * r)) (W j) (ν j)))
    (μ₀ : Measure ℝ) :
    IsVagueLimit atTop (fun j => wpush (uAiry (n j)) (jAiry (n j)) (W j) (ν j)) μ₀ ↔
      IsVagueLimit atTop (fun j => wpush (uAiry (n j - 12 * r)) (jAiry (n j - 12 * r)) (W j) (ν j))
        μ₀ := by
  have hlf₁ : ∀ j, IsLocallyFiniteMeasure (wpush (uAiry (n j)) (jAiry (n j)) (W j) (ν j)) := fun j => by
    have h1 : 0 < n j := by linarith [hn0 j]
    have h2 : 0 < n j - 12 * r := by linarith [hn0 j]
    have := hlf₂ j
    exact isLocallyFiniteMeasure_wpush_of_rebase h1 h2 (W j) (hW j) (ν j) (hν j)
  exact rebase_vague_iff hr hn hn0 ν hν W hW hW0 hlf₁ hlf₂ μ₀

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.rebase_vague_iff_of_lf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rebase_vague_iff_of_lf

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.wpush_eq_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wpush_eq_affine

end FormalResearch.ModularBootstrap.Mixtures
