module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL5Shift
public import FormalResearch.ModularBootstrap.Spin.SpinZNuV
public import FormalResearch.ModularBootstrap.Spin.SpinZH8Shift

/-!
# SPIN-Z Part L (L8, `spinnotes:L5`(2)): the shifted measure `ν̃_V` and the change of variables

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.5 (`spinnotes:L5`),
part (2), in the step "Changing variables in the seven nonidentity translations and applying
`eq:L27`" that gives `∫_{t≤10a} |H_n - Φ_n| dν̃_V = O(a^{-42})`.

Objects (all in the `(E, J)` slice parametrisation of `nuV`, `SpinZNuV`):
* `nuTildeDens a p = g(t_L) g(t_R)` with `g = nuTildeG` (`g(u) = D_a(2u)/√u`, zero for `u ≤ 0`);
* `nuTildeSlice a J`, `nuTildeV a = ∑_J (slice_J)_* (E ↦ (t_L, t_R))`: the measure
  `dν̃_V = g(t_L) g(t_R) dE` on the integer-spin cone, built exactly as `nuV` with the density
  `ρ_V` replaced by `g(t_L) g(t_R)` (`2 D_a(E+J) D_a(E-J)/√(E²-J²)`, which is `ρ_V` without the
  `D_0` term, so `ν̃_V - ν_V` is the `D_0` part).
* `nuTildeHn a F N M p = H_{|t_L-t_R|}(√(min(t_L,t_R)/(2a)))` (`eq:L26`), written through
  `h8ShiftOp` (`SpinZH8Shift`) on the `t`-coordinate function `F` (for `F = spinEvalT Φ` this is
  `h8Shift`, `nuTildeHn_spinEvalT`).

Main results:
* `lintegral_nuTildeV` (slice formula, as `lintegral_nuV`); `lintegral_nuTildeV_shift` (change of
  variables for one translation `Δ = (ΔL, ΔR)` with `ΔL - ΔR ∈ ℤ`: `∫ f(p + Δ) dν̃_V` becomes the
  slice integral of `f` against the density `g(t_L - ΔL) g(t_R - ΔR)`); `lintegral_nuTildeV_shift_le`
  (one translation, under the one-step ratio bound of `eq:L27` in the form `hstep`).
* `nuTildeHn_eq`: `H_n = h8ShiftOp` at each integer-spin point, by the swap symmetry of `F`;
  `nuTildeHn_spinEvalT`: for `F = spinEvalT Φ`, `nuTildeHn` is `h8Shift` (`eq:L26`).
* `spinZ_eqL28_shift`: with `N = 6K`, `M = 3K`, `K = ⌈10 log a⌉` (`nuTildeK`), for `a ≥ a₀` and any
  measurable swap-symmetric `F`,
  `∑_J ∫_{E ∈ (|J|, 10a]} |H_n - F| g(t_L) g(t_R) dE ≤ C a^{-42} ∫_{t ≤ 10a+2(N+M)} |F| dν̃_V`,
  with `C = 7 C₀`, `C₀ = 1` the constant of `spinZ_eqL27` (so `C = 7`). The seven nonidentity
  translations of `eq:L26` each contribute one application of `eq:L27`.

Class: **proved, unconditional** for the shift algebra and the change of variables. Scope relative
to the paper (see the report):
* The LHS of `spinZ_eqL28_shift` is written as the slice decomposition (`lintegral_nuTildeV`'s
  right-hand side) of `∫_{t≤10a}|H_n - F| dν̃_V`; its `ν̃_V`-integral form, with `H_n` measurable,
  is `spinZ_eqL28_shift_integral` (`Spin/SpinZNuTildeIntegral`). The pointwise identification of `H_n` with
  `h8ShiftOp` holds on the slices `E > |J|`, where `t_L, t_R > 0` and `t_L - t_R = J ∈ ℤ`.
* The right-hand side is the honest `ν̃_V`-integral of the measurable `1_{t≤T} |F|`.
* `F` is any measurable swap-symmetric function of `(t_L, t_R)`; `F = spinEvalT Φ` gives `Φ_n`.

Not in this module: `eq:L24a`, `eq:L14`, `eq:L16` and the rest of `eq:L28` (the `Φ_vac` and
sign bounds, and the box localisation of `spinnotes:L6`).
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set Filter

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The density `g(t_L) g(t_R)` of `ν̃_V` (`spinnotes:L5`) on the `(t_L, t_R)` plane. -/
noncomputable def nuTildeDens (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  nuTildeG a p.1 * nuTildeG a p.2

/-- The spin-`J` slice of `ν̃_V`: `dE` on `E > |J|` with density `g(t_L) g(t_R)`, the analogue of
`nuVSlice` with the density `ρ_V` replaced by `g(t_L) g(t_R)`. -/
noncomputable def nuTildeSlice (a : ℝ) (J : ℤ) : Measure ℝ :=
  (volume.restrict (Ioi |(J : ℝ)|)).withDensity
    (fun E => ENNReal.ofReal (nuTildeDens a (sliceMap J E)))

/-- The shifted measure `ν̃_V = g(t_L) g(t_R) dE` on the integer-spin cone (`spinnotes:L5`), built
slice by slice exactly as `nuV` (`sliceMap J E = (t_L, t_R)` with `t_L + t_R = E`, `t_L - t_R = J`). -/
noncomputable def nuTildeV (a : ℝ) : Measure (ℝ × ℝ) :=
  Measure.sum (fun J : ℤ => (nuTildeSlice a J).map (sliceMap J))

/-- The paper's `H_n(t_L, t_R) = H_{|t_L - t_R|}(√(min(t_L, t_R)/(2a)))` (`eq:L26`, with
`H_j(b) = [(1 - S_L^N)(1 - S_R^N)(1 - S_L^M S_R^M) Φ](2ab² + j, 2ab²)`), for the `t`-coordinate
function `F`. The index `j = |t_L - t_R|` is read as the integer `round (t_L - t_R)` (exact on the
integer-spin slices). -/
noncomputable def nuTildeHn (a : ℝ) (F : ℝ × ℝ → ℝ) (N M : ℕ) (p : ℝ × ℝ) : ℝ :=
  h8ShiftOp N M F
    (2 * a * (Real.sqrt (min p.1 p.2 / (2 * a))) ^ 2 + ((round (p.1 - p.2)).natAbs : ℝ))
    (2 * a * (Real.sqrt (min p.1 p.2 / (2 * a))) ^ 2)

lemma measurable_nuTildeG (a : ℝ) : Measurable (nuTildeG a) := by
  unfold nuTildeG
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  unfold Da
  fun_prop

lemma measurable_nuTildeDens_slice (a : ℝ) (J : ℤ) :
    Measurable (fun E : ℝ => ENNReal.ofReal (nuTildeDens a (sliceMap J E))) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold nuTildeDens
  exact ((measurable_nuTildeG a).comp (measurable_fst.comp (measurable_sliceMap J))).mul
    ((measurable_nuTildeG a).comp (measurable_snd.comp (measurable_sliceMap J)))

/-- Slice formula for `ν̃_V` on measurable nonnegative functions (as `lintegral_nuV`). -/
theorem lintegral_nuTildeV (a : ℝ) {f : ℝ × ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ p, f p ∂(nuTildeV a) =
      ∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|,
        f (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E)) := by
  unfold nuTildeV
  rw [lintegral_sum_measure]
  congr 1
  ext J
  rw [lintegral_map hf (measurable_sliceMap J)]
  unfold nuTildeSlice
  rw [lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi |(J : ℝ)|))
      (measurable_nuTildeDens_slice a J) (g := fun E => f (sliceMap J E))
      (hf.comp (measurable_sliceMap J))]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun E _ => ?_)
  simp [mul_comm]

lemma nuTildeG_of_nonpos {a u : ℝ} (hu : u ≤ 0) : nuTildeG a u = 0 := by
  unfold nuTildeG
  simp [not_lt.2 hu]

/-- The density, shifted by `Δ = (ΔL, ΔR)` with `ΔL, ΔR ≥ 0`, vanishes on `E ≤ |K|`. -/
lemma nuTildeDens_shift_eq_zero {a : ℝ} {ΔL ΔR : ℝ} (hL : 0 ≤ ΔL) (hR : 0 ≤ ΔR) (K : ℤ)
    {E : ℝ} (hE : E ≤ |(K : ℝ)|) :
    nuTildeG a ((sliceMap K E).1 - ΔL) * nuTildeG a ((sliceMap K E).2 - ΔR) = 0 := by
  rcases le_abs.1 hE with h | h
  · have h2 : (sliceMap K E).2 - ΔR ≤ 0 := by unfold sliceMap; linarith
    rw [nuTildeG_of_nonpos h2, mul_zero]
  · have h1 : (sliceMap K E).1 - ΔL ≤ 0 := by unfold sliceMap; linarith
    rw [nuTildeG_of_nonpos h1, zero_mul]

/-- Change of variables for one translation `Δ = (ΔL, ΔR)` on `ν̃_V`, with `ΔL - ΔR = d ∈ ℤ`:
the translated integral `∫ f(p + Δ) dν̃_V` equals the slice integral of `f` against the density
`g(t_L - ΔL) g(t_R - ΔR)`. -/
theorem lintegral_nuTildeV_shift (a : ℝ) {f : ℝ × ℝ → ENNReal} (hf : Measurable f)
    {ΔL ΔR : ℝ} (hL : 0 ≤ ΔL) (hR : 0 ≤ ΔR) (hd : ∃ d : ℤ, ΔL - ΔR = d) :
    ∫⁻ p, f (p.1 + ΔL, p.2 + ΔR) ∂(nuTildeV a) =
      ∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) *
        ENNReal.ofReal (nuTildeG a ((sliceMap J E).1 - ΔL) * nuTildeG a ((sliceMap J E).2 - ΔR)) := by
  obtain ⟨d, hd⟩ := hd
  have hfs : Measurable (fun p : ℝ × ℝ => f (p.1 + ΔL, p.2 + ΔR)) :=
    hf.comp ((measurable_fst.add_const ΔL).prodMk (measurable_snd.add_const ΔR))
  rw [lintegral_nuTildeV a hfs]
  set G : ℤ → ℝ → ENNReal := fun K E => f (sliceMap K E) *
    ENNReal.ofReal (nuTildeG a ((sliceMap K E).1 - ΔL) * nuTildeG a ((sliceMap K E).2 - ΔR)) with hG
  have hterm : ∀ J : ℤ,
      (∫⁻ E in Ioi |(J : ℝ)|, (fun p : ℝ × ℝ => f (p.1 + ΔL, p.2 + ΔR)) (sliceMap J E) *
        ENNReal.ofReal (nuTildeDens a (sliceMap J E)))
        = ∫⁻ E in Ioi |((J + d : ℤ) : ℝ)|, G (J + d) E := by
    intro J
    have hsupp1 : Function.support (fun E => (fun p : ℝ × ℝ => f (p.1 + ΔL, p.2 + ΔR))
        (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E))) ⊆ Ioi |(J : ℝ)| := by
      intro E hE
      by_contra hcon
      apply hE
      have hz := nuTildeDens_shift_eq_zero (a := a) (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) J
        (E := E) (not_lt.1 hcon)
      simp only [sub_zero] at hz
      simp [nuTildeDens, hz]
    rw [setLIntegral_eq_of_support_subset hsupp1]
    have hpt : ∀ E : ℝ, (fun p : ℝ × ℝ => f (p.1 + ΔL, p.2 + ΔR)) (sliceMap J E) *
        ENNReal.ofReal (nuTildeDens a (sliceMap J E)) = G (J + d) (E + (ΔL + ΔR)) := by
      intro E
      have h1 : (sliceMap J E).1 + ΔL = (sliceMap (J + d) (E + (ΔL + ΔR))).1 := by
        unfold sliceMap; push_cast; linarith
      have h2 : (sliceMap J E).2 + ΔR = (sliceMap (J + d) (E + (ΔL + ΔR))).2 := by
        unfold sliceMap; push_cast; linarith
      have h1' : (sliceMap (J + d) (E + (ΔL + ΔR))).1 - ΔL = (sliceMap J E).1 := by linarith
      have h2' : (sliceMap (J + d) (E + (ΔL + ΔR))).2 - ΔR = (sliceMap J E).2 := by linarith
      have hpair : ((sliceMap J E).1 + ΔL, (sliceMap J E).2 + ΔR)
          = sliceMap (J + d) (E + (ΔL + ΔR)) := Prod.ext h1 h2
      simp only [G]
      show f ((sliceMap J E).1 + ΔL, (sliceMap J E).2 + ΔR) *
          ENNReal.ofReal (nuTildeDens a (sliceMap J E)) =
        f (sliceMap (J + d) (E + (ΔL + ΔR))) *
          ENNReal.ofReal (nuTildeG a ((sliceMap (J + d) (E + (ΔL + ΔR))).1 - ΔL) *
            nuTildeG a ((sliceMap (J + d) (E + (ΔL + ΔR))).2 - ΔR))
      rw [hpair, h1', h2']
      rfl
    have hsuppG : Function.support (G (J + d)) ⊆ Ioi |((J + d : ℤ) : ℝ)| := by
      intro E hE
      by_contra hcon
      apply hE
      have hz := nuTildeDens_shift_eq_zero (a := a) hL hR (J + d) (E := E) (not_lt.1 hcon)
      simp only [G, hz, ENNReal.ofReal_zero, mul_zero]
    rw [lintegral_congr hpt, lintegral_add_right_eq_self (G (J + d)) (ΔL + ΔR),
      ← setLIntegral_eq_of_support_subset hsuppG]
  calc _ = ∑' J : ℤ, ∫⁻ E in Ioi |((J + d : ℤ) : ℝ)|, G (J + d) E := tsum_congr hterm
    _ = ∑' K : ℤ, ∫⁻ E in Ioi |(K : ℝ)|, G K E :=
        (Equiv.addRight d).tsum_eq (fun K => ∫⁻ E in Ioi |(K : ℝ)|, G K E)

/-- One-step bound for a translation on `ν̃_V`, under `eq:L27` in the form `hstep`: the translated
integral of `f` (supported on `{t ≤ T}`) is at most `C'` times the untranslated integral. -/
theorem lintegral_nuTildeV_shift_le (a : ℝ) {f : ℝ × ℝ → ENNReal} (hf : Measurable f)
    {T C' : ℝ} (hC' : 0 ≤ C') (hsupp : ∀ q : ℝ × ℝ, T < q.1 + q.2 → f q = 0)
    {ΔL ΔR : ℝ} (hL : 0 ≤ ΔL) (hR : 0 ≤ ΔR) (hd : ∃ d : ℤ, ΔL - ΔR = d)
    (hstep : ∀ tL tR : ℝ, tL + tR ≤ T →
      nuTildeG a (tL - ΔL) * nuTildeG a (tR - ΔR) ≤ C' * (nuTildeG a tL * nuTildeG a tR)) :
    ∫⁻ p, f (p.1 + ΔL, p.2 + ΔR) ∂(nuTildeV a) ≤
      ENNReal.ofReal C' * ∫⁻ q, f q ∂(nuTildeV a) := by
  rw [lintegral_nuTildeV_shift a hf hL hR hd, lintegral_nuTildeV a hf, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun J => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun E => ?_
  by_cases hT : (sliceMap J E).1 + (sliceMap J E).2 ≤ T
  · have h := hstep _ _ hT
    have h' : ENNReal.ofReal (nuTildeG a ((sliceMap J E).1 - ΔL) * nuTildeG a ((sliceMap J E).2 - ΔR))
        ≤ ENNReal.ofReal C' * ENNReal.ofReal (nuTildeDens a (sliceMap J E)) := by
      rw [← ENNReal.ofReal_mul hC']
      exact ENNReal.ofReal_le_ofReal h
    calc f (sliceMap J E) * ENNReal.ofReal (nuTildeG a ((sliceMap J E).1 - ΔL) *
            nuTildeG a ((sliceMap J E).2 - ΔR))
        ≤ f (sliceMap J E) * (ENNReal.ofReal C' * ENNReal.ofReal (nuTildeDens a (sliceMap J E))) :=
          by gcongr
      _ = ENNReal.ofReal C' * (f (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E))) := by
          ring
  · rw [hsupp _ (not_le.1 hT), zero_mul]
    exact bot_le

/-! ### Section 2: the 8-point operator on the integer-spin slices -/

lemma h8ShiftOp_swap_of_symm (N M : ℕ) (F : ℝ × ℝ → ℝ) (hF : ∀ x y : ℝ, F (y, x) = F (x, y))
    (x y : ℝ) : h8ShiftOp N M F y x = h8ShiftOp N M F x y := by
  unfold h8ShiftOp
  rw [hF x y, hF x (y + N), hF (x + N) y, hF (x + N) (y + N), hF (x + M) (y + M),
    hF (x + M) (y + M + N), hF (x + M + N) (y + M), hF (x + M + N) (y + M + N)]
  ring

/-- Expansion of `h8ShiftOp - F` into the seven nonidentity translations, in the forms
`(x + ΔL, y + ΔR)` used by `lintegral_nuTildeV_shift_le` (`Δ = (N ε_L + M η, N ε_R + M η)`). -/
lemma h8ShiftOp_sub_eq (N M : ℕ) (F : ℝ × ℝ → ℝ) (x y : ℝ) :
    h8ShiftOp N M F x y - F (x, y) =
      -F (x + N, y + 0) - F (x + 0, y + N) + F (x + N, y + N) - F (x + M, y + M)
        + F (x + (M + N), y + M) + F (x + M, y + (M + N)) - F (x + (M + N), y + (M + N)) := by
  unfold h8ShiftOp
  simp only [add_zero, add_assoc]
  ring

/-- The paper's `H_n` on an integer-spin point `p` with `p.1 - p.2 = J ∈ ℤ` and `0 ≤ min(p.1, p.2)`
is the 8-point operator at `p` (`eq:L26`), using the swap symmetry of `F`. -/
lemma nuTildeHn_eq (a : ℝ) (ha : 0 < a) (F : ℝ × ℝ → ℝ) (hF : ∀ x y : ℝ, F (y, x) = F (x, y))
    (N M : ℕ) {p : ℝ × ℝ} (hp : 0 ≤ min p.1 p.2) (J : ℤ) (hJ : p.1 - p.2 = (J : ℝ)) :
    nuTildeHn a F N M p = h8ShiftOp N M F p.1 p.2 := by
  have hb : 2 * a * (Real.sqrt (min p.1 p.2 / (2 * a))) ^ 2 = min p.1 p.2 := by
    rw [Real.sq_sqrt (div_nonneg hp (by positivity))]
    field_simp
  unfold nuTildeHn
  rw [hb, hJ, round_intCast]
  rcases le_total p.2 p.1 with h | h
  · have hmin : min p.1 p.2 = p.2 := min_eq_right h
    have hJ0 : (0 : ℤ) ≤ J := by
      have : (0 : ℝ) ≤ (J : ℝ) := by rw [← hJ]; linarith
      exact_mod_cast this
    have hn : ((J.natAbs : ℕ) : ℝ) = p.1 - p.2 := by
      have h0 : (0 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ0
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg h0]
      linarith
    rw [hmin, hn]
    have e : p.2 + (p.1 - p.2) = p.1 := by ring
    rw [e]
  · have hmin : min p.1 p.2 = p.1 := min_eq_left h
    have hJ0 : J ≤ 0 := by
      have : (J : ℝ) ≤ 0 := by rw [← hJ]; linarith
      exact_mod_cast this
    have hn : ((J.natAbs : ℕ) : ℝ) = p.2 - p.1 := by
      have h0 : (J : ℝ) ≤ 0 := by exact_mod_cast hJ0
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonpos h0]
      linarith
    rw [hmin, hn]
    have e : p.1 + (p.2 - p.1) = p.2 := by ring
    rw [e]
    exact h8ShiftOp_swap_of_symm N M F hF p.1 p.2

/-! ### Section 3: the seven-term bound and the headline `eq:L28` change of variables -/

/-- The integrand `1_{t ≤ T} |F|` on the right of `eq:L28` (as an `ENNReal`-valued function). -/
noncomputable def nuTildeTail (T : ℝ) (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ENNReal :=
  Set.indicator {q : ℝ × ℝ | q.1 + q.2 ≤ T} (fun q => ENNReal.ofReal |F q|) q

lemma measurable_nuTildeTail (T : ℝ) {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    Measurable (nuTildeTail T F) := by
  unfold nuTildeTail
  refine Measurable.indicator ?_ (measurableSet_le (by fun_prop) measurable_const)
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hF)

lemma nuTildeTail_of_le {T : ℝ} {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h : q.1 + q.2 ≤ T) :
    nuTildeTail T F q = ENNReal.ofReal |F q| :=
  Set.indicator_of_mem (show q ∈ {q : ℝ × ℝ | q.1 + q.2 ≤ T} from h) _

lemma nuTildeTail_of_lt {T : ℝ} {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h : T < q.1 + q.2) :
    nuTildeTail T F q = 0 :=
  Set.indicator_of_notMem (show q ∉ {q : ℝ × ℝ | q.1 + q.2 ≤ T} from not_le.2 h) _

lemma abs_seven_le (s1 s2 s3 s4 s5 s6 s7 : ℝ) :
    |-s1 - s2 + s3 - s4 + s5 + s6 - s7| ≤
      |s1| + |s2| + |s3| + |s4| + |s5| + |s6| + |s7| := by
  have a1 := le_abs_self s1
  have a1' := neg_le_abs s1
  have a2 := le_abs_self s2
  have a2' := neg_le_abs s2
  have a3 := le_abs_self s3
  have a3' := neg_le_abs s3
  have a4 := le_abs_self s4
  have a4' := neg_le_abs s4
  have a5 := le_abs_self s5
  have a5' := neg_le_abs s5
  have a6 := le_abs_self s6
  have a6' := neg_le_abs s6
  have a7 := le_abs_self s7
  have a7' := neg_le_abs s7
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma ofReal_seven_le (t1 t2 t3 t4 t5 t6 t7 : ℝ) :
    ENNReal.ofReal (t1 + t2 + t3 + t4 + t5 + t6 + t7) ≤
      ENNReal.ofReal t1 + ENNReal.ofReal t2 + ENNReal.ofReal t3 + ENNReal.ofReal t4 +
        ENNReal.ofReal t5 + ENNReal.ofReal t6 + ENNReal.ofReal t7 := by
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  exact ENNReal.ofReal_add_le

/-- Pointwise bound for the 8-point operator (`eq:L26`): `|h8ShiftOp F - F|` is at most the sum of
the seven translated values of `1_{t ≤ T}|F|`, when the base point has `t ≤ T - 2(N+M)`. -/
lemma ofReal_h8ShiftOp_sub_le (N M : ℕ) (F : ℝ × ℝ → ℝ) (T x y : ℝ)
    (hT : x + y + 2 * ((N + M : ℕ) : ℝ) ≤ T) :
    ENNReal.ofReal |h8ShiftOp N M F x y - F (x, y)| ≤
      nuTildeTail T F (x + N, y + 0) + nuTildeTail T F (x + 0, y + N) +
        nuTildeTail T F (x + N, y + N) + nuTildeTail T F (x + M, y + M) +
        nuTildeTail T F (x + (M + N), y + M) + nuTildeTail T F (x + M, y + (M + N)) +
        nuTildeTail T F (x + (M + N), y + (M + N)) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  push_cast at hT
  have m1 : x + (N : ℝ) + (y + 0) ≤ T := by linarith
  have m2 : x + 0 + (y + (N : ℝ)) ≤ T := by linarith
  have m3 : x + (N : ℝ) + (y + (N : ℝ)) ≤ T := by linarith
  have m4 : x + (M : ℝ) + (y + (M : ℝ)) ≤ T := by linarith
  have m5 : x + ((M : ℝ) + N) + (y + (M : ℝ)) ≤ T := by linarith
  have m6 : x + (M : ℝ) + (y + ((M : ℝ) + N)) ≤ T := by linarith
  have m7 : x + ((M : ℝ) + N) + (y + ((M : ℝ) + N)) ≤ T := by linarith
  rw [nuTildeTail_of_le (q := (x + N, y + 0)) m1, nuTildeTail_of_le (q := (x + 0, y + N)) m2,
    nuTildeTail_of_le (q := (x + N, y + N)) m3, nuTildeTail_of_le (q := (x + M, y + M)) m4,
    nuTildeTail_of_le (q := (x + (M + N), y + M)) m5,
    nuTildeTail_of_le (q := (x + M, y + (M + N))) m6,
    nuTildeTail_of_le (q := (x + (M + N), y + (M + N))) m7]
  rw [h8ShiftOp_sub_eq]
  refine (ENNReal.ofReal_le_ofReal (abs_seven_le _ _ _ _ _ _ _)).trans ?_
  exact ofReal_seven_le _ _ _ _ _ _ _

/-- Measurability of a shifted tail integrand. -/
lemma measurable_nuTildeTail_shift (T : ℝ) {F : ℝ × ℝ → ℝ} (hF : Measurable F) (ΔL ΔR : ℝ) :
    Measurable (fun p : ℝ × ℝ => nuTildeTail T F (p.1 + ΔL, p.2 + ΔR)) :=
  (measurable_nuTildeTail T hF).comp ((measurable_fst.add_const ΔL).prodMk
    (measurable_snd.add_const ΔR))

/-- Additivity of the lower integral over a sum of seven measurable terms. -/
lemma lintegral_seven_split {μ : Measure (ℝ × ℝ)} (g1 g2 g3 g4 g5 g6 g7 : ℝ × ℝ → ENNReal)
    (h1 : Measurable g1) (h2 : Measurable g2) (h3 : Measurable g3) (h4 : Measurable g4)
    (h5 : Measurable g5) (h6 : Measurable g6) :
    ∫⁻ p, (g1 p + g2 p + g3 p + g4 p + g5 p + g6 p + g7 p) ∂μ =
      ∫⁻ p, g1 p ∂μ + ∫⁻ p, g2 p ∂μ + ∫⁻ p, g3 p ∂μ + ∫⁻ p, g4 p ∂μ + ∫⁻ p, g5 p ∂μ +
        ∫⁻ p, g6 p ∂μ + ∫⁻ p, g7 p ∂μ := by
  have hA6 : Measurable (fun p => g1 p + g2 p + g3 p + g4 p + g5 p + g6 p) := by fun_prop
  have hA5 : Measurable (fun p => g1 p + g2 p + g3 p + g4 p + g5 p) := by fun_prop
  have hA4 : Measurable (fun p => g1 p + g2 p + g3 p + g4 p) := by fun_prop
  have hA3 : Measurable (fun p => g1 p + g2 p + g3 p) := by fun_prop
  have hA2 : Measurable (fun p => g1 p + g2 p) := by fun_prop
  rw [lintegral_add_left hA6, lintegral_add_left hA5, lintegral_add_left hA4,
    lintegral_add_left hA3, lintegral_add_left hA2, lintegral_add_left h1]

/-- The seven-translation integrand `∑_k 1_{t ≤ T}|F|(p + Δ_k)` of the `eq:L28` bound. -/
noncomputable def nuTildeSeven (T : ℝ) (F : ℝ × ℝ → ℝ) (N M : ℕ) (p : ℝ × ℝ) : ENNReal :=
  nuTildeTail T F (p.1 + N, p.2 + 0) + nuTildeTail T F (p.1 + 0, p.2 + N) +
    nuTildeTail T F (p.1 + N, p.2 + N) + nuTildeTail T F (p.1 + M, p.2 + M) +
    nuTildeTail T F (p.1 + (M + N), p.2 + M) + nuTildeTail T F (p.1 + M, p.2 + (M + N)) +
    nuTildeTail T F (p.1 + (M + N), p.2 + (M + N))

lemma measurable_nuTildeSeven (T : ℝ) {F : ℝ × ℝ → ℝ} (hF : Measurable F) (N M : ℕ) :
    Measurable (nuTildeSeven T F N M) := by
  unfold nuTildeSeven
  exact (((((measurable_nuTildeTail_shift T hF _ _).add
    (measurable_nuTildeTail_shift T hF _ _)).add (measurable_nuTildeTail_shift T hF _ _)).add
    (measurable_nuTildeTail_shift T hF _ _)).add (measurable_nuTildeTail_shift T hF _ _)).add
    (measurable_nuTildeTail_shift T hF _ _) |>.add (measurable_nuTildeTail_shift T hF _ _)

/-- **`eq:L28` change of variables (`spinnotes:L5`(2), the shift step).** For `a ≥ a₀`, `N = 6K`,
`M = 3K` with `K = ⌈10 log a⌉` (`nuTildeK`), and any measurable swap-symmetric `F : ℝ × ℝ → ℝ`,
the integral of `|H_n - F|` over `{t ≤ 10a}` against `dν̃_V` (in the slice form of
`lintegral_nuTildeV`, with `H_n = nuTildeHn`) is at most `C a^{-42}` times the mass of `|F|` on
`{t ≤ 10a + 2(N+M)}` against `dν̃_V`, with `C = 7 C₀` and `C₀` the constant of `spinZ_eqL27`. -/
theorem spinZ_eqL28_shift :
    ∃ a₀ C : ℝ, 0 < C ∧ ∀ a : ℝ, a₀ ≤ a → ∀ F : ℝ × ℝ → ℝ, Measurable F →
      (∀ x y : ℝ, F (y, x) = F (x, y)) →
      ∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)| ∩ Iic (10 * a),
          ENNReal.ofReal |nuTildeHn a F (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E)
              - F (sliceMap J E)| * ENNReal.ofReal (nuTildeDens a (sliceMap J E))
        ≤ ENNReal.ofReal (C * (a ^ 42)⁻¹) *
          ∫⁻ q in {q : ℝ × ℝ | q.1 + q.2 ≤ 10 * a + 2 * ((6 * nuTildeK a + 3 * nuTildeK a : ℕ) : ℝ)},
            ENNReal.ofReal |F q| ∂(nuTildeV a) := by
  obtain ⟨a₀, C₀, hC₀, hL27⟩ := spinZ_eqL27
  refine ⟨max a₀ 2, 7 * C₀, by positivity, ?_⟩
  intro a ha F hF hswap
  have ha₀ : a₀ ≤ a := le_of_max_le_left ha
  have ha2 : 2 ≤ a := le_of_max_le_right ha
  have ha0 : 0 < a := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 6 * nuTildeK a := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 3 * nuTildeK a := ⟨_, rfl⟩
  rw [← hN, ← hM]
  -- the shifts of `nuTildeShift` in the form of the 8-point operator
  have hS00 : nuTildeShift a 0 0 = 0 := by simp [nuTildeShift]
  have hS10 : nuTildeShift a 1 0 = (N : ℝ) := by rw [hN]; simp [nuTildeShift]
  have hS01 : nuTildeShift a 0 1 = (M : ℝ) := by rw [hM]; simp [nuTildeShift]
  have hS11 : nuTildeShift a 1 1 = (M : ℝ) + (N : ℝ) := by
    rw [hN, hM]; simp [nuTildeShift]; ring
  have hTeq : 10 * a + 2 * ((N + M : ℕ) : ℝ) = 10 * a + 2 * ((6 * nuTildeK a + 3 * nuTildeK a : ℕ) : ℝ) := by
    rw [hN, hM]
  have hstep : ∀ εL εR η : ℕ, εL ≤ 1 → εR ≤ 1 → η ≤ 1 → (εL, εR, η) ≠ (0, 0, 0) →
      ∀ tL tR : ℝ, tL + tR ≤ 10 * a + 2 * ((N + M : ℕ) : ℝ) →
        nuTildeG a (tL - nuTildeShift a εL η) * nuTildeG a (tR - nuTildeShift a εR η)
          ≤ C₀ * (a ^ 42)⁻¹ * (nuTildeG a tL * nuTildeG a tR) := by
    intro εL εR η h1 h2 h3 h4 tL tR h
    rw [hTeq] at h
    exact hL27 a ha₀ εL εR η h1 h2 h3 h4 tL tR h
  have hC'0 : 0 ≤ C₀ * (a ^ 42)⁻¹ := by positivity
  set T : ℝ := 10 * a + 2 * ((N + M : ℕ) : ℝ) with hTdef
  have hsupp : ∀ q : ℝ × ℝ, T < q.1 + q.2 → nuTildeTail T F q = 0 :=
    fun q hq => nuTildeTail_of_lt hq
  have hfT : Measurable (nuTildeTail T F) := measurable_nuTildeTail T hF
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hMr : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  -- the seven one-step applications of `eq:L27` (`lintegral_nuTildeV_shift_le`)
  have s1 : ∫⁻ p, nuTildeTail T F (p.1 + (N : ℝ), p.2 + 0) ∂(nuTildeV a) ≤
      ENNReal.ofReal (C₀ * (a ^ 42)⁻¹) * ∫⁻ q, nuTildeTail T F q ∂(nuTildeV a) :=
    lintegral_nuTildeV_shift_le a hfT hC'0 hsupp (ΔL := (N : ℝ)) (ΔR := 0) hNr le_rfl
      ⟨(N : ℤ), by push_cast; ring⟩ (fun tL tR h => by
        have := hstep 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by decide) tL tR h
        rwa [hS10, hS00] at this)
  have s2 : ∫⁻ p, nuTildeTail T F (p.1 + 0, p.2 + (N : ℝ)) ∂(nuTildeV a) ≤
      ENNReal.ofReal (C₀ * (a ^ 42)⁻¹) * ∫⁻ q, nuTildeTail T F q ∂(nuTildeV a) :=
    lintegral_nuTildeV_shift_le a hfT hC'0 hsupp (ΔL := 0) (ΔR := (N : ℝ)) le_rfl hNr
      ⟨-(N : ℤ), by push_cast; ring⟩ (fun tL tR h => by
        have := hstep 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by decide) tL tR h
        rwa [hS10, hS00] at this)
  have s3 : ∫⁻ p, nuTildeTail T F (p.1 + (N : ℝ), p.2 + (N : ℝ)) ∂(nuTildeV a) ≤
      ENNReal.ofReal (C₀ * (a ^ 42)⁻¹) * ∫⁻ q, nuTildeTail T F q ∂(nuTildeV a) :=
    lintegral_nuTildeV_shift_le a hfT hC'0 hsupp (ΔL := (N : ℝ)) (ΔR := (N : ℝ)) hNr hNr
      ⟨0, by push_cast; ring⟩ (fun tL tR h => by
        have := hstep 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by decide) tL tR h
        rwa [hS10] at this)
  have s4 : ∫⁻ p, nuTildeTail T F (p.1 + (M : ℝ), p.2 + (M : ℝ)) ∂(nuTildeV a) ≤
      ENNReal.ofReal (C₀ * (a ^ 42)⁻¹) * ∫⁻ q, nuTildeTail T F q ∂(nuTildeV a) :=
    lintegral_nuTildeV_shift_le a hfT hC'0 hsupp (ΔL := (M : ℝ)) (ΔR := (M : ℝ)) hMr hMr
      ⟨0, by push_cast; ring⟩ (fun tL tR h => by
        have := hstep 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by decide) tL tR h
        rwa [hS01] at this)
  have s5 : ∫⁻ p, nuTildeTail T F (p.1 + ((M : ℝ) + N), p.2 + (M : ℝ)) ∂(nuTildeV a) ≤
      ENNReal.ofReal (C₀ * (a ^ 42)⁻¹) * ∫⁻ q, nuTildeTail T F q ∂(nuTildeV a) :=
    lintegral_nuTildeV_shift_le a hfT hC'0 hsupp (ΔL := (M : ℝ) + N) (ΔR := (M : ℝ))
      (by positivity) hMr ⟨(N : ℤ), by push_cast; ring⟩ (fun tL tR h => by
        have := hstep 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by decide) tL tR h
        rwa [hS11, hS01] at this)
  have s6 : ∫⁻ p, nuTildeTail T F (p.1 + (M : ℝ), p.2 + ((M : ℝ) + N)) ∂(nuTildeV a) ≤
      ENNReal.ofReal (C₀ * (a ^ 42)⁻¹) * ∫⁻ q, nuTildeTail T F q ∂(nuTildeV a) :=
    lintegral_nuTildeV_shift_le a hfT hC'0 hsupp (ΔL := (M : ℝ)) (ΔR := (M : ℝ) + N) hMr
      (by positivity) ⟨-(N : ℤ), by push_cast; ring⟩ (fun tL tR h => by
        have := hstep 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide) tL tR h
        rwa [hS01, hS11] at this)
  have s7 : ∫⁻ p, nuTildeTail T F (p.1 + ((M : ℝ) + N), p.2 + ((M : ℝ) + N)) ∂(nuTildeV a) ≤
      ENNReal.ofReal (C₀ * (a ^ 42)⁻¹) * ∫⁻ q, nuTildeTail T F q ∂(nuTildeV a) :=
    lintegral_nuTildeV_shift_le a hfT hC'0 hsupp (ΔL := (M : ℝ) + N) (ΔR := (M : ℝ) + N)
      (by positivity) (by positivity) ⟨0, by push_cast; ring⟩ (fun tL tR h => by
        have := hstep 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide) tL tR h
        rwa [hS11] at this)
  -- the seven-term integral splits
  have hsplit : ∫⁻ p, nuTildeSeven T F N M p ∂(nuTildeV a) =
      ∫⁻ p, nuTildeTail T F (p.1 + (N : ℝ), p.2 + 0) ∂(nuTildeV a) +
      ∫⁻ p, nuTildeTail T F (p.1 + 0, p.2 + (N : ℝ)) ∂(nuTildeV a) +
      ∫⁻ p, nuTildeTail T F (p.1 + (N : ℝ), p.2 + (N : ℝ)) ∂(nuTildeV a) +
      ∫⁻ p, nuTildeTail T F (p.1 + (M : ℝ), p.2 + (M : ℝ)) ∂(nuTildeV a) +
      ∫⁻ p, nuTildeTail T F (p.1 + ((M : ℝ) + N), p.2 + (M : ℝ)) ∂(nuTildeV a) +
      ∫⁻ p, nuTildeTail T F (p.1 + (M : ℝ), p.2 + ((M : ℝ) + N)) ∂(nuTildeV a) +
      ∫⁻ p, nuTildeTail T F (p.1 + ((M : ℝ) + N), p.2 + ((M : ℝ) + N)) ∂(nuTildeV a) := by
    have m1 := measurable_nuTildeTail_shift T hF (N : ℝ) 0
    have m2 := measurable_nuTildeTail_shift T hF 0 (N : ℝ)
    have m3 := measurable_nuTildeTail_shift T hF (N : ℝ) (N : ℝ)
    have m4 := measurable_nuTildeTail_shift T hF (M : ℝ) (M : ℝ)
    have m5 := measurable_nuTildeTail_shift T hF ((M : ℝ) + N) (M : ℝ)
    have m6 := measurable_nuTildeTail_shift T hF (M : ℝ) ((M : ℝ) + N)
    have m7 := measurable_nuTildeTail_shift T hF ((M : ℝ) + N) ((M : ℝ) + N)
    unfold nuTildeSeven
    exact lintegral_seven_split _ _ _ _ _ _ _ m1 m2 m3 m4 m5 m6
  -- the pointwise slice bound: `|H_n - F| ≤ ∑_k 1_{t ≤ T}|F|(p + Δ_k)` for `E ≤ 10a`
  have hpt : ∀ J : ℤ, ∫⁻ E in Ioi |(J : ℝ)| ∩ Iic (10 * a),
      ENNReal.ofReal |nuTildeHn a F N M (sliceMap J E) - F (sliceMap J E)| *
        ENNReal.ofReal (nuTildeDens a (sliceMap J E))
      ≤ ∫⁻ E in Ioi |(J : ℝ)|, nuTildeSeven T F N M (sliceMap J E) *
          ENNReal.ofReal (nuTildeDens a (sliceMap J E)) := by
    intro J
    refine le_trans (setLIntegral_mono' (measurableSet_Ioi.inter measurableSet_Iic) (fun E hE => ?_))
      (lintegral_mono' (Measure.restrict_mono Set.inter_subset_left le_rfl) le_rfl)
    obtain ⟨hE1, hE2⟩ := hE
    have hE1' : |(J : ℝ)| < E := hE1
    have hE2' : E ≤ 10 * a := hE2
    have hsum : (sliceMap J E).1 + (sliceMap J E).2 = E := by unfold sliceMap; ring
    have hdiff : (sliceMap J E).1 - (sliceMap J E).2 = (J : ℝ) := by unfold sliceMap; ring
    have hp1 : 0 ≤ (sliceMap J E).1 := by
      unfold sliceMap; linarith [neg_abs_le (J : ℝ)]
    have hp2 : 0 ≤ (sliceMap J E).2 := by
      unfold sliceMap; linarith [le_abs_self (J : ℝ)]
    have hid := nuTildeHn_eq a ha0 F hswap N M (p := sliceMap J E) (le_min hp1 hp2) J hdiff
    have hT' : (sliceMap J E).1 + (sliceMap J E).2 + 2 * ((N + M : ℕ) : ℝ) ≤ T := by
      rw [hsum, hTdef]; linarith
    have key := ofReal_h8ShiftOp_sub_le N M F T (sliceMap J E).1 (sliceMap J E).2 hT'
    gcongr
    rw [hid]
    exact key
  -- assembly
  have hS_meas : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 ≤ T} :=
    measurableSet_le (by fun_prop) measurable_const
  have hRHS : ∫⁻ q, nuTildeTail T F q ∂(nuTildeV a) =
      ∫⁻ q in {q : ℝ × ℝ | q.1 + q.2 ≤ T}, ENNReal.ofReal |F q| ∂(nuTildeV a) := by
    unfold nuTildeTail
    exact lintegral_indicator hS_meas _
  have hc : ENNReal.ofReal (7 * C₀ * (a ^ 42)⁻¹) = 7 * ENNReal.ofReal (C₀ * (a ^ 42)⁻¹) := by
    rw [show 7 * C₀ * (a ^ 42)⁻¹ = 7 * (C₀ * (a ^ 42)⁻¹) by ring, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [← hRHS]
  refine le_trans (tsum_le_tsum hpt) ?_
  rw [← lintegral_nuTildeV a (measurable_nuTildeSeven T hF N M), hsplit, hc]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add s1 s2) s3)
    s4) s5) s6) s7
  refine le_trans hsum (le_of_eq ?_)
  ring

/-- For `F = spinEvalT Φ`, `nuTildeHn` is the paper's `H_{|t_L - t_R|}(√(min(t_L,t_R)/(2a)))` of
`h8Shift` (`SpinZH8Shift`), with the index `j = |t_L - t_R|` and `b = √(min/(2a))`. -/
lemma nuTildeHn_spinEvalT (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N M : ℕ) (p : ℝ × ℝ) :
    nuTildeHn a (spinEvalT Φ) N M p =
      h8Shift a Φ N M (round (p.1 - p.2)).natAbs (Real.sqrt (min p.1 p.2 / (2 * a))) := rfl

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_nuTildeV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_nuTildeV

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_nuTildeV_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_nuTildeV_shift

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_nuTildeV_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_nuTildeV_shift_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.nuTildeHn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nuTildeHn_eq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL28_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_eqL28_shift

end FormalResearch.ModularBootstrap.Spin.SpinZ
