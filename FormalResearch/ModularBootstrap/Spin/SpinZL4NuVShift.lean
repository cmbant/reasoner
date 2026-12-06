module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL5Shift
public import FormalResearch.ModularBootstrap.Spin.SpinZNuV
public import FormalResearch.ModularBootstrap.Spin.SpinZBeffBound
public import FormalResearch.ModularBootstrap.Spin.SpinZEqL18
public import FormalResearch.ModularBootstrap.Spin.SpinZL4Beff

/-!
# SPIN-Z Part L (L7): the transfer step against `dν_V`, and Part II of Lemma L.4

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.4 (`spinnotes:L4`),
paragraph "Part II (`t' ≥ T_cut`)" against `dν_V`, and the transfer from a pointwise slice bound to a
`ν_V`-integral used by "Part I against `dν_V`".

**Proved, unconditional** (guards `[propext, Classical.choice, Quot.sound]`):
* `rhoV_le_nuTildeG`, `nuTildeG_mul_le_rhoV`: `ρ_V ≤ g(t_L) g(t_R)` and, once `max(t_L, t_R) ≥ 1`,
  `g(t_L) g(t_R) ≤ 2 ρ_V`, with `g = nuTildeG` (`g(u) = D_a(2u)/√u`).
* `lintegral_nuV_shift_le`: for an integer shift `σ ∈ ℕ²` (`σ_L + σ_R ≥ 2`) and a measurable set `S` on
  which `g g ≤ R g(·+σ_L) g(·+σ_R)`, `∫_S f(x + σ) dν_V ≤ 2R ∫ f dν_V`.
* `partIITailSum_nuV_le` (Part II against `dν_V`): for `0 < T ≤ a`, `2 ≤ P = T_cut - T ≤ a`,
  `∫_{Ω_0^ℤ ∩ {t<T}} Part II dν_V ≤ 16(1+48/0.4⁴)³ e^{-(√2/2)P} M[Φ]`; the Virasoro shift ratio is
  `nuTildeG_product_le` (`SpinZL5Shift`) and `rate_ge`.  `l4PartIINuV` (in `SpinZL4`) is the paper's
  `a^{-D}` form at `T = (κ_* - δ_c) a`, `T_cut = (κ_* - 11δ_c/12) a`.
* `partISum_nuV_le_of_slice` (Part I against `dν_V`, transfer only): a pointwise slice bound
  `partITerm ≤ β e^{-2Y(x')}` (`2Y(x') = 12 a L_{Δ'}(b')`) gives the `ν_V`-integral bound; the slice
  bound itself (`L.4` cases (a)-(c)) is proved elsewhere (`SpinZL4PartIa`, `SpinZL4PartIb`, `SpinZL4PartIc`,
  `SpinZL4BoxSlice`).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: `ρ_V` against the product density `g(t_L) g(t_R)` -/

lemma nuTildeG_of_pos {a u : ℝ} (hu : 0 < u) : nuTildeG a u = Da a (2 * u) / Real.sqrt u := by
  unfold nuTildeG; simp [hu]

lemma sqrt_sq_sub_sq_eq {E J : ℝ} (h1 : -E < J) (_h2 : J < E) :
    Real.sqrt (E ^ 2 - J ^ 2) = 2 * (Real.sqrt ((E + J) / 2) * Real.sqrt ((E - J) / 2)) := by
  have e : E ^ 2 - J ^ 2 = 4 * (((E + J) / 2) * ((E - J) / 2)) := by ring
  have hu : 0 ≤ (E + J) / 2 := by linarith
  rw [e, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul hu,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- `ρ_V(E, J) ≤ g(t_L) g(t_R)` with `g = nuTildeG`, `t_{L,R} = (E ± J)/2`. -/
lemma rhoV_le_nuTildeG {a E : ℝ} (ha : 2 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| < E) :
    rhoV a E J ≤ nuTildeG a ((E + J) / 2) * nuTildeG a ((E - J) / 2) := by
  have h1 := abs_lt.mp hEJ
  have hu : 0 < (E + J) / 2 := by linarith
  have hv : 0 < (E - J) / 2 := by linarith
  have h := rhoV_le_Da ha hEJ
  rw [sqrt_sq_sub_sq_eq h1.1 h1.2] at h
  rw [nuTildeG_of_pos hu, nuTildeG_of_pos hv, show 2 * ((E + J) / 2) = E + J by ring,
    show 2 * ((E - J) / 2) = E - J by ring]
  have hsu := Real.sqrt_pos.2 hu
  have hsv := Real.sqrt_pos.2 hv
  refine h.trans (le_of_eq ?_)
  field_simp

/-- `g(t_L) g(t_R) ≤ 2 ρ_V(E, J)` once `max(t_L, t_R) ≥ 1`. -/
lemma nuTildeG_mul_le_rhoV {a E : ℝ} (ha : 2 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| < E)
    (hmax : 2 ≤ E + J ∨ 2 ≤ E - J) :
    nuTildeG a ((E + J) / 2) * nuTildeG a ((E - J) / 2) ≤ 2 * rhoV a E J := by
  have h1 := abs_lt.mp hEJ
  have hu : 0 < (E + J) / 2 := by linarith
  have hv : 0 < (E - J) / 2 := by linarith
  have h := rhoV_ge ha hEJ hmax
  rw [sqrt_sq_sub_sq_eq h1.1 h1.2] at h
  rw [nuTildeG_of_pos hu, nuTildeG_of_pos hv, show 2 * ((E + J) / 2) = E + J by ring,
    show 2 * ((E - J) / 2) = E - J by ring]
  have hsu := Real.sqrt_pos.2 hu
  have hsv := Real.sqrt_pos.2 hv
  have e : Da a (E + J) / Real.sqrt ((E + J) / 2) * (Da a (E - J) / Real.sqrt ((E - J) / 2)) =
      2 * (Da a (E + J) * Da a (E - J) / (2 * (Real.sqrt ((E + J) / 2) * Real.sqrt ((E - J) / 2)))) := by
    field_simp
  rw [e]
  linarith


/-! ### Section 2: the integer shift change of variables against `ν_V` -/

lemma setLIntegral_Ioi_comp_add (b c : ℝ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ E in Ioi b, h (E + c) = ∫⁻ E in Ioi (b + c), h E := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_right_eq_self ((Ioi (b + c)).indicator h) c]
  refine lintegral_congr fun E => ?_
  simp only [indicator, mem_Ioi]
  by_cases hE : b < E
  · simp [hE, show b + c < E + c by linarith]
  · simp [hE, show ¬ (b + c < E + c) by linarith]

/-- **Shift transfer against `ν_V`.**  Let `σ = (σ_L, σ_R) ∈ ℕ²` with `σ_L + σ_R ≥ 2` and `S`
measurable such that `g(t_L) g(t_R) ≤ R g(t_L + σ_L) g(t_R + σ_R)` on `S` (`g = nuTildeG`).  Then for
measurable `f ≥ 0`, `∫_S f(x + σ) dν_V(x) ≤ 2R ∫ f dν_V`.  Proof: slice by slice, `ρ_V(E, J) ≤ g g`
(`rhoV_le_nuTildeG`), the hypothesis, `g g ≤ 2ρ_V` at the shifted point (`nuTildeG_mul_le_rhoV`), and
the translation `(E, J) ↦ (E + σ_L + σ_R, J + σ_L - σ_R)` of the slices. -/
lemma lintegral_nuV_shift_le {a : ℝ} (ha : 2 ≤ a) (σL σR : ℕ) (h2 : 2 ≤ σL + σR)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ S, 0 < x.1 → 0 < x.2 →
      nuTildeG a x.1 * nuTildeG a x.2 ≤ R * (nuTildeG a (x.1 + σL) * nuTildeG a (x.2 + σR)))
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in S, f (x.1 + σL, x.2 + σR) ∂(nuV a) ≤
      ENNReal.ofReal (2 * R) * ∫⁻ y, f y ∂(nuV a) := by
  have hFm : Measurable fun x : ℝ × ℝ => f (x.1 + σL, x.2 + σR) :=
    hf.comp ((measurable_fst.add_const _).prodMk (measurable_snd.add_const _))
  rw [← lintegral_indicator hS, lintegral_nuV a (hFm.indicator hS), lintegral_nuV a hf]
  set k : ℤ := (σL : ℤ) - σR with hk
  set c : ℝ := (σL : ℝ) + σR with hc
  have hc0 : 0 ≤ c := by positivity
  set B : ℤ → ℝ≥0∞ := fun J => ∫⁻ E in Ioi |(J : ℝ)|,
    f ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) * ENNReal.ofReal (rhoV a E J) with hB
  have hper : ∀ J : ℤ, (∫⁻ E in Ioi |(J : ℝ)|,
      S.indicator (fun x : ℝ × ℝ => f (x.1 + σL, x.2 + σR)) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) *
        ENNReal.ofReal (rhoV a E J)) ≤ ENNReal.ofReal (2 * R) * B (J + k) := by
    intro J
    have hstep : (∫⁻ E in Ioi |(J : ℝ)|,
        S.indicator (fun x : ℝ × ℝ => f (x.1 + σL, x.2 + σR)) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) *
          ENNReal.ofReal (rhoV a E J)) ≤
        ∫⁻ E in Ioi |(J : ℝ)|, ENNReal.ofReal (2 * R) *
          ((fun E' : ℝ => f ((E' + ((J + k : ℤ) : ℝ)) / 2, (E' - ((J + k : ℤ) : ℝ)) / 2) *
            ENNReal.ofReal (rhoV a E' (J + k))) (E + c)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun E hE => ?_
      have hEJ : |(J : ℝ)| < E := hE
      have h1 := abs_lt.mp hEJ
      by_cases hxS : ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) ∈ S
      · rw [indicator_of_mem hxS]
        have hJk : (((J + k : ℤ)) : ℝ) = (J : ℝ) + σL - σR := by simp [hk]; ring
        have hEJ' : |(((J + k : ℤ)) : ℝ)| < E + c := by
          rw [hJk]
          refine abs_lt.2 ⟨?_, ?_⟩ <;> · rw [hc]; have := Nat.cast_nonneg (α := ℝ) σL;
                                           have := Nat.cast_nonneg (α := ℝ) σR; linarith
        have hmax : 2 ≤ (E + c) + (((J + k : ℤ)) : ℝ) ∨ 2 ≤ (E + c) - (((J + k : ℤ)) : ℝ) := by
          rw [hJk, hc]
          rcases Nat.eq_zero_or_pos σL with h0 | hpos
          · right
            have : (2 : ℝ) ≤ σR := by
              have : 2 ≤ σR := by omega
              exact_mod_cast this
            linarith
          · left
            have : (1 : ℝ) ≤ σL := by exact_mod_cast hpos
            linarith
        have hρ := rhoV_le_nuTildeG ha hEJ
        have hlow := nuTildeG_mul_le_rhoV ha hEJ' hmax
        have e1 : (E + c + (((J + k : ℤ)) : ℝ)) / 2 = (E + (J : ℝ)) / 2 + σL := by
          rw [hJk, hc]; ring
        have e2 : (E + c - (((J + k : ℤ)) : ℝ)) / 2 = (E - (J : ℝ)) / 2 + σR := by
          rw [hJk, hc]; ring
        rw [e1, e2] at hlow
        have hRx := hR _ hxS (by linarith) (by linarith)
        have hρ' : rhoV a E J ≤ 2 * R * rhoV a (E + c) (J + k) := by
          simp only at hRx
          nlinarith [hRx, hlow, hρ]
        have e3 : ((E + c + (((J + k : ℤ)) : ℝ)) / 2, (E + c - (((J + k : ℤ)) : ℝ)) / 2) =
            ((E + (J : ℝ)) / 2 + σL, (E - (J : ℝ)) / 2 + σR) := by rw [e1, e2]
        simp only
        rw [e3, mul_left_comm]
        refine mul_le_mul' le_rfl ?_
        rw [← ENNReal.ofReal_mul (by linarith)]
        exact ENNReal.ofReal_le_ofReal hρ'
      · rw [indicator_of_notMem hxS]; simp
    refine hstep.trans ?_
    set H : ℝ → ℝ≥0∞ := fun E' : ℝ => f ((E' + ((J + k : ℤ) : ℝ)) / 2, (E' - ((J + k : ℤ) : ℝ)) / 2) *
      ENNReal.ofReal (rhoV a E' (J + k)) with hH
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_Ioi_comp_add]
    refine mul_le_mul' le_rfl ?_
    refine lintegral_mono_set (Ioi_subset_Ioi ?_)
    have hJk : (((J + k : ℤ)) : ℝ) = (J : ℝ) + σL - σR := by simp [hk]; ring
    rw [hJk, hc]
    have := Nat.cast_nonneg (α := ℝ) σL
    have := Nat.cast_nonneg (α := ℝ) σR
    refine abs_le.2 ⟨?_, ?_⟩ <;> cases abs_cases (J : ℝ) <;> linarith
  refine (tsum_le_tsum hper).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl (le_of_eq ?_)
  exact (Equiv.addRight k).tsum_eq B


/-! ### Section 3: the elementary estimates for Part II -/

/-- The eight shifts `(c, d)` of `h8ShiftOp 6 1`. -/
def h8Off : Fin 8 → ℕ × ℕ :=
  ![(0, 0), (6, 0), (0, 6), (6, 6), (1, 1), (7, 1), (1, 7), (7, 7)]

lemma abs_h8ShiftOp_le_sum (f : ℝ × ℝ → ℝ) (u v : ℝ) :
    |h8ShiftOp 6 1 f u v| ≤ ∑ i : Fin 8, |f (u + ((h8Off i).1 : ℕ), v + ((h8Off i).2 : ℕ))| := by
  rw [Fin.sum_univ_eight]
  simp only [h8Off, h8ShiftOp]
  norm_num [add_assoc]
  have h : ∀ z : ℝ, -|z| ≤ z ∧ z ≤ |z| := fun z => ⟨neg_abs_le z, le_abs_self z⟩
  refine abs_le.2 ⟨?_, ?_⟩ <;>
  linarith [h (f (u, v)), h (f (u + 6, v)), h (f (u, v + 6)), h (f (u + 6, v + 6)),
    h (f (u + 1, v + 1)), h (f (u + 7, v + 1)), h (f (u + 1, v + 7)), h (f (u + 7, v + 7))]

lemma nuTildeA_ge {a : ℝ} (_ha : 2 ≤ a) : 4 * Real.sqrt a ≤ nuTildeA a := by
  unfold nuTildeA
  have hsq2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hπ2 : 4 ≤ π * Real.sqrt 2 := by
    have := mul_le_mul (Real.pi_gt_three.le) hsq2 (by norm_num) Real.pi_pos.le
    linarith
  have h1 := Real.sqrt_nonneg (a - 2)
  have h2 := Real.sqrt_nonneg a
  nlinarith [mul_le_mul_of_nonneg_right hπ2 h2,
    mul_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg 2)) h1]


/-- The decay rate of the shift ratio:
`A S/(2√(T+S)) ≥ √2 √S √min(S, a)` for `0 < T ≤ a`, `S > 0`. -/
lemma rate_ge {a T S : ℝ} (ha : 2 ≤ a) (hT0 : 0 < T) (hTa : T ≤ a) (hS : 0 < S) :
    Real.sqrt 2 * (Real.sqrt S * Real.sqrt (min S a)) ≤
      nuTildeA a * S / (2 * Real.sqrt (T + S)) := by
  have ha0 : 0 < a := by linarith
  have hsa := Real.sqrt_pos.2 ha0
  have hsS := Real.sqrt_pos.2 hS
  have hw : 0 < Real.sqrt (T + S) := Real.sqrt_pos.2 (by linarith)
  have hwa0 : 0 < Real.sqrt (a + S) := Real.sqrt_pos.2 (by linarith)
  have hwa : Real.sqrt (T + S) ≤ Real.sqrt (a + S) := Real.sqrt_le_sqrt (by linarith)
  have hA := nuTildeA_ge ha
  have hstep : 2 * Real.sqrt a * S / Real.sqrt (a + S) ≤
      nuTildeA a * S / (2 * Real.sqrt (T + S)) := by
    rw [div_le_div_iff₀ hwa0 (by positivity)]
    have := mul_le_mul hA hwa hw.le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right this hS.le]
  refine le_trans ?_ hstep
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
  have hSS : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS.le
  rw [le_div_iff₀ hwa0]
  rcases le_total S a with h | h
  · rw [min_eq_left h, hSS]
    have h1 : Real.sqrt (a + S) ≤ Real.sqrt 2 * Real.sqrt a := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hs2.le hS.le)
    have e : Real.sqrt 2 * S * (Real.sqrt 2 * Real.sqrt a) = 2 * Real.sqrt a * S := by
      linear_combination (S * Real.sqrt a) * h22
    linarith [this, e]
  · rw [min_eq_right h]
    have h1 : Real.sqrt (a + S) ≤ Real.sqrt 2 * Real.sqrt S := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hs2.le hsS.le) hsa.le)
    have e : Real.sqrt 2 * Real.sqrt S * Real.sqrt a * (Real.sqrt 2 * Real.sqrt S) =
        2 * Real.sqrt a * S := by
      linear_combination (Real.sqrt a * (Real.sqrt S * Real.sqrt S)) * h22 +
        (2 * Real.sqrt a) * hSS
    linarith [this, e]


lemma nuTildeG_shift_ratio {a T : ℝ} (ha : 2 ≤ a) (σL σR : ℕ) {x : ℝ × ℝ} (hx1 : 0 < x.1)
    (hx2 : 0 < x.2) (hxT : x.1 + x.2 < T) :
    nuTildeG a x.1 * nuTildeG a x.2 ≤
      Real.exp (-(nuTildeA a * ((σL : ℝ) + σR) / (2 * Real.sqrt (T + ((σL : ℝ) + σR))))) *
        (nuTildeG a (x.1 + σL) * nuTildeG a (x.2 + σR)) := by
  have hσL := Nat.cast_nonneg (α := ℝ) σL
  have hσR := Nat.cast_nonneg (α := ℝ) σR
  have h := nuTildeG_product_le (T := T + ((σL : ℝ) + σR)) ha (tL := x.1 + σL) (tR := x.2 + σR)
    (by linarith) (by linarith) hσL hσR (by linarith)
  simpa only [add_sub_cancel_right] using h

/-- The shifted pairing of `|Φ|` against `ν_V` over `Ω_0^ℤ ∩ {t < T}` (`σ ∈ ℕ²`, `σ_L + σ_R ≥ P ≥ 2`,
`P ≤ a`, `0 < T ≤ a`): at most `2 e^{-(√2/2)(P + √(σ_L+σ_R))} M[Φ]` (`lintegral_nuV_shift_le`,
the shift ratio `nuTildeG_shift_ratio`, the rate `rate_ge`). -/
lemma nuV_shift_abs_le {a T P : ℝ} (ha : 2 ≤ a) (hT0 : 0 < T) (hTa : T ≤ a) (hP2 : 2 ≤ P)
    (hPa : P ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) (σL σR : ℕ)
    (hσ : P ≤ (σL : ℝ) + σR) :
    ∫⁻ x in narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T},
        ENNReal.ofReal |spinEvalT Φ (x.1 + σL, x.2 + σR)| ∂(nuV a) ≤
      ENNReal.ofReal (2 * (Real.exp (-(Real.sqrt 2 / 2) * P) *
          Real.exp (-(Real.sqrt 2 / 2) * Real.sqrt ((σL : ℝ) + σR)))) *
        ENNReal.ofReal (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
  set Sig : ℝ := (σL : ℝ) + σR with hSig
  have hSig0 : 0 < Sig := by linarith
  have h2 : 2 ≤ σL + σR := by
    have : (2 : ℝ) ≤ ((σL + σR : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hSm : MeasurableSet (narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}) :=
    measurableSet_narOmega.inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
  set R : ℝ := Real.exp (-(nuTildeA a * Sig / (2 * Real.sqrt (T + Sig)))) with hR
  have hR0 : 0 ≤ R := (Real.exp_pos _).le
  have hratio : ∀ x ∈ narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}, 0 < x.1 → 0 < x.2 →
      nuTildeG a x.1 * nuTildeG a x.2 ≤
        R * (nuTildeG a (x.1 + σL) * nuTildeG a (x.2 + σR)) := fun x hx h1 h2 =>
    nuTildeG_shift_ratio ha σL σR h1 h2 hx.2
  have hfm : Measurable fun y : ℝ × ℝ => ENNReal.ofReal |spinEvalT Φ y| :=
    ENNReal.measurable_ofReal.comp (continuous_spinEvalT hΦ).measurable.abs
  have h1 := lintegral_nuV_shift_le ha σL σR h2 hSm hR0 hratio hfm
  have hint := ((spinZ_L0b_part1 ha).choose_spec.2 hΦ).2.1
  have hM : ∫⁻ y, ENNReal.ofReal |spinEvalT Φ y| ∂(nuV a) ≤
      ENNReal.ofReal (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => abs_nonneg _)]
    exact lintegral_mono' (by unfold muPlus; exact Measure.le_add_right le_rfl) le_rfl
  -- the exponent
  have hrate := rate_ge (T := T) (S := Sig) ha hT0 hTa hSig0
  have hm : P ≤ min Sig a := le_min hσ hPa
  have hX1 : P ≤ Real.sqrt Sig * Real.sqrt (min Sig a) := by
    have hP0 : 0 ≤ P := by linarith
    calc P = Real.sqrt P * Real.sqrt P := (Real.mul_self_sqrt hP0).symm
      _ ≤ Real.sqrt Sig * Real.sqrt (min Sig a) :=
        mul_le_mul (Real.sqrt_le_sqrt hσ) (Real.sqrt_le_sqrt hm) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
  have hX2 : Real.sqrt Sig ≤ Real.sqrt Sig * Real.sqrt (min Sig a) := by
    have : 1 ≤ Real.sqrt (min Sig a) := by
      rw [Real.one_le_sqrt]; linarith
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) this
  have hs2 := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
  have hRle : R ≤ Real.exp (-(Real.sqrt 2 / 2) * P) *
      Real.exp (-(Real.sqrt 2 / 2) * Real.sqrt Sig) := by
    rw [hR, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hX1 hX2) hs2.le]
  calc _ ≤ ENNReal.ofReal (2 * R) * ∫⁻ y, ENNReal.ofReal |spinEvalT Φ y| ∂(nuV a) := h1
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) hM


/-! ### Section 4: Part II against `ν_V` -/

/-- The left (resp. right) integer shift of the `i`-th of the eight terms of
`H^{(8,6,1)}_{Φ}` at the index `n = (p, q, r)` (`t_L' = t_L + 6p + r`, `t_R' = t_R + 6q + r`). -/
def partShiftL (i : Fin 8) (n : ℕ × ℕ × ℕ) : ℕ := 6 * n.1 + n.2.2 + (h8Off i).1

/-- See `partShiftL`. -/
def partShiftR (i : Fin 8) (n : ℕ × ℕ × ℕ) : ℕ := 6 * n.2.1 + n.2.2 + (h8Off i).2

/-- The decay weight of the index `n`. -/
noncomputable def partIIWeight (P : ℝ) (n : ℕ × ℕ × ℕ) : ℝ :=
  Real.exp (-(Real.sqrt 2 / 2) * P) *
    Real.exp (-0.4 * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ)))

lemma partIIWeight_nonneg (P : ℝ) (n : ℕ × ℕ × ℕ) : 0 ≤ partIIWeight P n :=
  mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

lemma partIIWeight_summable (P : ℝ) : Summable (partIIWeight P) := by
  obtain ⟨hs, -⟩ := summable_triple_exp_neg_mul_sqrt (c := 0.4) (by norm_num)
  exact hs.mul_left _

lemma partIIWeight_tsum_le (P : ℝ) :
    ∑' n, partIIWeight P n ≤ Real.exp (-(Real.sqrt 2 / 2) * P) * (1 + 48 / (0.4 : ℝ) ^ 4) ^ 3 := by
  obtain ⟨hs, hb⟩ := summable_triple_exp_neg_mul_sqrt (c := 0.4) (by norm_num)
  unfold partIIWeight
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

/-- `√2/2 · √S ≥ 0.4 (√p + √q + √r)` when `S ≥ 6p + 6q + 2r`. -/
lemma sqrt_triple_le {p q r S : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hS : 6 * p + 6 * q + 2 * r ≤ S) :
    0.4 * (Real.sqrt p + Real.sqrt q + Real.sqrt r) ≤ Real.sqrt 2 / 2 * Real.sqrt S := by
  have h3 : Real.sqrt p + Real.sqrt q + Real.sqrt r ≤ Real.sqrt 3 * Real.sqrt S := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.le_sqrt_of_sq_le ?_
    have e1 := Real.sq_sqrt hp
    have e2 := Real.sq_sqrt hq
    have e3 := Real.sq_sqrt hr
    nlinarith [sq_nonneg (Real.sqrt p - Real.sqrt q), sq_nonneg (Real.sqrt p - Real.sqrt r),
      sq_nonneg (Real.sqrt q - Real.sqrt r)]
  have h4 : 0.4 * Real.sqrt 3 ≤ Real.sqrt 2 / 2 := by
    have : 0.8 * Real.sqrt 3 ≤ Real.sqrt 2 := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hSs := Real.sqrt_nonneg S
  nlinarith [mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 0.4),
    mul_le_mul_of_nonneg_right h4 hSs]


lemma partIITailTerm_nonneg (Φ : ℝ × ℝ → ℝ) (Tcut : ℝ) (x : ℝ × ℝ) (n : ℕ × ℕ × ℕ) :
    0 ≤ partIITailTerm Φ Tcut x n := by
  unfold partIITailTerm; split_ifs <;> positivity

/-- The Part II term at `x` with `t < T` is dominated by the eight shifted `|Φ|` values, when the shift
`6p + 6q + 2r` exceeds `T_cut - T`, and vanishes otherwise. -/
lemma partIITailTerm_le_shifts (Φ : ℝ × ℝ → ℝ) {Tcut T : ℝ} {x : ℝ × ℝ} (hx : x.1 + x.2 < T)
    (n : ℕ × ℕ × ℕ) :
    ENNReal.ofReal (partIITailTerm Φ Tcut x n) ≤
      if Tcut - T < 6 * (n.1 : ℝ) + 6 * (n.2.1 : ℝ) + 2 * (n.2.2 : ℝ) then
        ∑ i : Fin 8, ENNReal.ofReal |spinEvalT Φ (x.1 + (partShiftL i n : ℕ),
          x.2 + (partShiftR i n : ℕ))| else 0 := by
  by_cases h1 : Tcut ≤ (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))
  · have h2 : Tcut - T < 6 * (n.1 : ℝ) + 6 * (n.2.1 : ℝ) + 2 * (n.2.2 : ℝ) := by linarith
    simp only [h2, ↓reduceIte]
    unfold partIITailTerm
    simp only [h1, ↓reduceIte]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((abs_h8ShiftOp_le_sum _ _ _).trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold partShiftL partShiftR
    congr 3 <;> push_cast <;> ring
  · unfold partIITailTerm
    simp [h1]

lemma measurable_shifted_abs {a : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) (σL σR : ℕ) :
    Measurable fun x : ℝ × ℝ => ENNReal.ofReal |spinEvalT Φ (x.1 + σL, x.2 + σR)| :=
  ENNReal.measurable_ofReal.comp ((continuous_spinEvalT hΦ).measurable.comp
    ((measurable_fst.add_const _).prodMk (measurable_snd.add_const _))).abs

/-- **Part II against `dν_V`** (`spinnotes:L4`, "Part II ($t' \ge T_{\rm cut}$)", the Virasoro shift
ratio), for any `0 < T ≤ a` and `T_cut` with `2 ≤ P := T_cut - T ≤ a`:
`∫_{Ω_0^ℤ ∩ {t<T}} Part II dν_V ≤ C e^{-(√2/2) P} M[Φ]` with the absolute `C = 16 (1 + 48/0.4⁴)³`.
With `P = (K/12) a^{1/3} (log a)^{2/3}` this is the paper's `e^{-cK a^{1/3}(log a)^{2/3}}` (the paper's
`C a⁴` prefactor is not needed: the ratio of the exact densities `g = D_a(2u)/√u` of `nuTildeG` is
used, `nuTildeG_product_le`). -/
theorem partIITailSum_nuV_le {a T Tcut : ℝ} (ha : 2 ≤ a) (hT0 : 0 < T) (hTa : T ≤ a)
    (hP2 : 2 ≤ Tcut - T) (hPa : Tcut - T ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    IntegrableOn (partIITailSum Φ Tcut) (narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}) (nuV a) ∧
    ∫ x in narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}, partIITailSum Φ Tcut x ∂(nuV a) ≤
      16 * (1 + 48 / (0.4 : ℝ) ^ 4) ^ 3 * Real.exp (-(Real.sqrt 2 / 2) * (Tcut - T)) *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  set P : ℝ := Tcut - T with hP
  set S : Set (ℝ × ℝ) := narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T} with hS
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hSm : MeasurableSet S :=
    measurableSet_narOmega.inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
  -- the dominating function
  set DG : ℕ × ℕ × ℕ → ℝ × ℝ → ℝ≥0∞ := fun n x =>
    if P < 6 * (n.1 : ℝ) + 6 * (n.2.1 : ℝ) + 2 * (n.2.2 : ℝ) then
      ∑ i : Fin 8, ENNReal.ofReal |spinEvalT Φ (x.1 + (partShiftL i n : ℕ),
        x.2 + (partShiftR i n : ℕ))| else 0 with hDG
  have hDGm : ∀ n, Measurable (DG n) := by
    intro n
    simp only [hDG]
    by_cases h : P < 6 * (n.1 : ℝ) + 6 * (n.2.1 : ℝ) + 2 * (n.2.2 : ℝ)
    · simp only [h, ↓reduceIte]
      exact Finset.measurable_sum _ fun i _ => measurable_shifted_abs hΦ _ _
    · simp only [h, ↓reduceIte]; exact measurable_const
  -- the pointwise `ofReal` bound by the `tsum` of dominating functions
  have hpt : ∀ x ∈ S, ENNReal.ofReal (partIITailSum Φ Tcut x) ≤ ∑' n, DG n x := by
    intro x hx
    have hxT : x.1 + x.2 < T := hx.2
    by_cases hsum : Summable (partIITailTerm Φ Tcut x)
    · unfold partIITailSum
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => partIITailTerm_nonneg Φ Tcut x n) hsum]
      exact tsum_le_tsum fun n => partIITailTerm_le_shifts Φ hxT n
    · unfold partIITailSum
      rw [tsum_eq_zero_of_not_summable hsum]; simp
  -- the per-index bound
  have hper : ∀ n : ℕ × ℕ × ℕ, ∫⁻ x in S, DG n x ∂(nuV a) ≤
      ENNReal.ofReal (16 * partIIWeight P n) * ENNReal.ofReal M := by
    intro n
    simp only [hDG]
    by_cases h : P < 6 * (n.1 : ℝ) + 6 * (n.2.1 : ℝ) + 2 * (n.2.2 : ℝ)
    · simp only [h, ↓reduceIte]
      rw [lintegral_finsetSum _ fun i _ => measurable_shifted_abs hΦ _ _]
      have hi : ∀ i : Fin 8, ∫⁻ x in S, ENNReal.ofReal |spinEvalT Φ (x.1 + (partShiftL i n : ℕ),
          x.2 + (partShiftR i n : ℕ))| ∂(nuV a) ≤
          ENNReal.ofReal (2 * partIIWeight P n) * ENNReal.ofReal M := by
        intro i
        have hσ : P ≤ ((partShiftL i n : ℕ) : ℝ) + ((partShiftR i n : ℕ) : ℝ) := by
          unfold partShiftL partShiftR
          push_cast
          have := Nat.cast_nonneg (α := ℝ) (h8Off i).1
          have := Nat.cast_nonneg (α := ℝ) (h8Off i).2
          linarith
        refine (nuV_shift_abs_le ha hT0 hTa hP2 hPa hΦ _ _ hσ).trans ?_
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        unfold partIIWeight
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        have hsq := sqrt_triple_le (p := (n.1 : ℝ)) (q := (n.2.1 : ℝ)) (r := (n.2.2 : ℝ))
          (S := ((partShiftL i n : ℕ) : ℝ) + ((partShiftR i n : ℕ) : ℝ))
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by
            unfold partShiftL partShiftR
            push_cast
            have := Nat.cast_nonneg (α := ℝ) (h8Off i).1
            have := Nat.cast_nonneg (α := ℝ) (h8Off i).2
            linarith)
        linarith
      calc ∑ i : Fin 8, ∫⁻ x in S, ENNReal.ofReal |spinEvalT Φ (x.1 + (partShiftL i n : ℕ),
            x.2 + (partShiftR i n : ℕ))| ∂(nuV a)
          ≤ ∑ _i : Fin 8, ENNReal.ofReal (2 * partIIWeight P n) * ENNReal.ofReal M :=
            Finset.sum_le_sum fun i _ => hi i
        _ = ENNReal.ofReal (16 * partIIWeight P n) * ENNReal.ofReal M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc]
            congr 1
            rw [show ((8 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 8 by simp,
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
    · simp only [h, ↓reduceIte]; simp
  -- sum over `n`
  have hW := partIIWeight_summable P
  have hsum_le : ∫⁻ x in S, ENNReal.ofReal (partIITailSum Φ Tcut x) ∂(nuV a) ≤
      ENNReal.ofReal (16 * (1 + 48 / (0.4 : ℝ) ^ 4) ^ 3 * Real.exp (-(Real.sqrt 2 / 2) * P) * M) := by
    calc ∫⁻ x in S, ENNReal.ofReal (partIITailSum Φ Tcut x) ∂(nuV a)
        ≤ ∫⁻ x in S, ∑' n, DG n x ∂(nuV a) :=
          setLIntegral_mono' hSm hpt
      _ = ∑' n, ∫⁻ x in S, DG n x ∂(nuV a) :=
          lintegral_tsum fun n => (hDGm n).aemeasurable
      _ ≤ ∑' n : ℕ × ℕ × ℕ, ENNReal.ofReal (16 * partIIWeight P n) * ENNReal.ofReal M :=
          tsum_le_tsum hper
      _ = (∑' n : ℕ × ℕ × ℕ, ENNReal.ofReal (16 * partIIWeight P n)) * ENNReal.ofReal M :=
          ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (∑' n : ℕ × ℕ × ℕ, 16 * partIIWeight P n) * ENNReal.ofReal M := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by
            have := partIIWeight_nonneg P n; positivity) (hW.mul_left 16)]
      _ ≤ ENNReal.ofReal (16 * (1 + 48 / (0.4 : ℝ) ^ 4) ^ 3 * Real.exp (-(Real.sqrt 2 / 2) * P)) *
            ENNReal.ofReal M := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          rw [tsum_mul_left]
          have := partIIWeight_tsum_le P
          nlinarith [this]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  have hnn : ∀ x, 0 ≤ partIITailSum Φ Tcut x := fun x =>
    tsum_nonneg fun n => partIITailTerm_nonneg Φ Tcut x n
  have hmeas := measurable_partIITailSum hΦ Tcut
  have hint : IntegrableOn (partIITailSum Φ Tcut) S (nuV a) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
    exact lt_of_le_of_lt hsum_le ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hsum_le


/-! ### Section 5: the pointwise slice-bound transfer (Part I against `dν_V`)

Part I of `spinnotes:L4` supplies, for the shifted points `x' = x + (6p + r, 6q + r)` with
`t' < T_cut`, a bound `|H^{(8,6,1)}_{Φ,|j'|}(b')| e^{12 a L_{Δ'}(b')} ≤ β` (`β = O(a^p e^{-ca}) M[Φ]`),
where `12 a L_{Δ'}(b') = 4π a (b' + √(b'² + Δ')) = 2Y(x')` and
`Y(x) = π(√(2a t_L) + √(2a t_R))`.  The transfer below turns such a pointwise bound into a
`ν_V`-integral bound: `ρ_V(x) ≲ T e^{2Y(x)}` (`rhoV_le_exp`), `Y(x) ≤ Y(x')`, and the count of
slices `J`.  Part I then needs only the pointwise bound `hslice`. -/

/-- The exponential growth of `ρ_V`: `ρ_V(E, J) ≤ 32π⁴ E e^{2π√(2a t_L) + 2π√(2a t_R)}`,
`t_{L,R} = (E ± J)/2` (from `rhoV_le_Da` and `Da_le`). -/
lemma rhoV_le_exp {a E : ℝ} (ha : 2 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| < E) :
    rhoV a E J ≤ 32 * π ^ 4 * E * Real.exp (2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
      2 * π * Real.sqrt (2 * a * ((E - J) / 2))) := by
  have h1 := abs_lt.mp hEJ
  have hu : 0 < (E + J) / 2 := by linarith
  have hv : 0 < (E - J) / 2 := by linarith
  have h := rhoV_le_Da ha hEJ
  rw [sqrt_sq_sub_sq_eq h1.1 h1.2] at h
  have hDu := Da_le ha (by linarith : 0 ≤ E + (J : ℝ))
  have hDv := Da_le ha (by linarith : 0 ≤ E - (J : ℝ))
  have eu : a * (E + J) = 2 * a * ((E + J) / 2) := by ring
  have ev : a * (E - J) = 2 * a * ((E - J) / 2) := by ring
  rw [eu] at hDu
  rw [ev] at hDv
  set x := (E + (J : ℝ)) / 2 with hx
  set y := (E - (J : ℝ)) / 2 with hy
  have hsx := Real.sqrt_pos.2 hu
  have hsy := Real.sqrt_pos.2 hv
  have hEx : E = x + y := by rw [hx, hy]; ring
  have hxx : E + (J : ℝ) = 2 * x := by rw [hx]; ring
  have hyy : E - (J : ℝ) = 2 * y := by rw [hy]; ring
  rw [hxx] at hDu
  rw [hyy] at hDv
  have hDA : 0 ≤ Da a (2 * x) := by
    have := Da_ge_quad ha (by linarith : 0 ≤ 2 * x)
    have h0 : 0 ≤ 4 * π ^ 2 * (2 * x) := by positivity
    linarith
  have hDB : 0 ≤ Da a (2 * y) := by
    have := Da_ge_quad ha (by linarith : 0 ≤ 2 * y)
    have h0 : 0 ≤ 4 * π ^ 2 * (2 * y) := by positivity
    linarith
  rw [hxx, hyy] at h
  have hprod : Da a (2 * x) * Da a (2 * y) ≤
      (4 * π ^ 2 * (2 * x) * Real.exp (2 * π * Real.sqrt (2 * a * x))) *
        (4 * π ^ 2 * (2 * y) * Real.exp (2 * π * Real.sqrt (2 * a * y))) :=
    mul_le_mul hDu hDv hDB (by positivity)
  have hcross : Real.sqrt x * Real.sqrt y ≤ (x + y) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
  have hxy : x * y = (Real.sqrt x * Real.sqrt y) * (Real.sqrt x * Real.sqrt y) := by
    rw [show (Real.sqrt x * Real.sqrt y) * (Real.sqrt x * Real.sqrt y) =
      (Real.sqrt x * Real.sqrt x) * (Real.sqrt y * Real.sqrt y) by ring,
      Real.mul_self_sqrt hu.le, Real.mul_self_sqrt hv.le]
  have hfin : 2 / (2 * (Real.sqrt x * Real.sqrt y)) *
      ((4 * π ^ 2 * (2 * x) * Real.exp (2 * π * Real.sqrt (2 * a * x))) *
        (4 * π ^ 2 * (2 * y) * Real.exp (2 * π * Real.sqrt (2 * a * y)))) =
      64 * π ^ 4 * (Real.sqrt x * Real.sqrt y) * Real.exp (2 * π * Real.sqrt (2 * a * x) +
        2 * π * Real.sqrt (2 * a * y)) := by
    have hst : 0 < Real.sqrt x * Real.sqrt y := mul_pos hsx hsy
    have hq : x * y / (Real.sqrt x * Real.sqrt y) = Real.sqrt x * Real.sqrt y := by
      rw [div_eq_iff hst.ne', hxy]
    rw [Real.exp_add]
    calc _ = 64 * π ^ 4 * (x * y / (Real.sqrt x * Real.sqrt y)) *
          (Real.exp (2 * π * Real.sqrt (2 * a * x)) * Real.exp (2 * π * Real.sqrt (2 * a * y))) := by
          field_simp; norm_num
      _ = _ := by rw [hq]
  have hpos : 0 ≤ 2 / (2 * (Real.sqrt x * Real.sqrt y)) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hprod hpos
  rw [hfin] at h2
  calc rhoV a E J ≤ _ := h
    _ ≤ _ := h2
    _ ≤ 32 * π ^ 4 * E * Real.exp (2 * π * Real.sqrt (2 * a * x) +
          2 * π * Real.sqrt (2 * a * y)) := by
        rw [hEx]
        have he : 0 < Real.exp (2 * π * Real.sqrt (2 * a * x) + 2 * π * Real.sqrt (2 * a * y)) :=
          Real.exp_pos _
        have hp4 : 0 < π ^ 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hcross (mul_pos hp4 he).le]

/-- Slice-by-slice `ν_V` bound: if `F · ρ_V ≤ c` on the points of `Ω_0^ℤ ∩ {t < T}` then
`∫_{Ω_0^ℤ ∩ {t<T}} F dν_V ≤ c T (2⌈T⌉ + 1)`. -/
lemma lintegral_nuV_le_of_density {a T c : ℝ} (hc0 : 0 ≤ c) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F)
    (hc : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → E < T →
      F ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) * ENNReal.ofReal (rhoV a E J) ≤ ENNReal.ofReal c) :
    ∫⁻ x in narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}, F x ∂(nuV a) ≤
      ENNReal.ofReal (c * T * (2 * (⌈T⌉₊ : ℝ) + 1)) := by
  have hSm : MeasurableSet (narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}) :=
    measurableSet_narOmega.inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
  rw [← lintegral_indicator hSm, lintegral_nuV a (hF.indicator hSm)]
  have hJ : ∀ J : ℤ, (∫⁻ E in Ioi |(J : ℝ)|,
      (narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}).indicator F
        ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) * ENNReal.ofReal (rhoV a E J)) ≤
      if |(J : ℝ)| < T then ENNReal.ofReal (c * T) else 0 := by
    intro J
    by_cases hJT : |(J : ℝ)| < T
    · simp only [hJT, ↓reduceIte]
      calc _ ≤ ∫⁻ E in Ioi |(J : ℝ)|, (Iio T).indicator (fun _ => ENNReal.ofReal c) E := by
            refine setLIntegral_mono' measurableSet_Ioi fun E hE => ?_
            have hEJ : |(J : ℝ)| < E := hE
            by_cases hET : E < T
            · rw [indicator_of_mem (show E ∈ Iio T from hET)]
              have hmem : ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) ∈
                  narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T} := by
                refine ⟨?_, ?_⟩
                · have := sliceMap_mem_narOmega hEJ
                  simpa [sliceMap] using this
                · show (E + (J : ℝ)) / 2 + (E - (J : ℝ)) / 2 < T
                  linarith
              rw [indicator_of_mem hmem]
              exact hc J E hEJ hET
            · rw [indicator_of_notMem (show E ∉ Iio T from hET)]
              have hnm : ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) ∉
                  narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T} := fun hm => hET (by
                have := hm.2
                simp only [mem_ofPred_eq] at this
                linarith)
              rw [indicator_of_notMem hnm]; simp
        _ = ∫⁻ E in Ioi |(J : ℝ)| ∩ Iio T, ENNReal.ofReal c := by
            rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
            simp [Set.inter_comm]
        _ = ENNReal.ofReal c * volume (Ioo |(J : ℝ)| T) := by
            rw [setLIntegral_const, show Ioi |(J : ℝ)| ∩ Iio T = Ioo |(J : ℝ)| T from rfl]
        _ ≤ ENNReal.ofReal c * ENNReal.ofReal T := by
            refine mul_le_mul' le_rfl ?_
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg (J : ℝ)])
        _ = ENNReal.ofReal (c * T) := (ENNReal.ofReal_mul hc0).symm
    · simp only [hJT, ↓reduceIte]
      calc _ ≤ ∫⁻ E in Ioi |(J : ℝ)|, (0 : ℝ≥0∞) := by
            refine setLIntegral_mono' measurableSet_Ioi fun E hE => ?_
            have hEJ : |(J : ℝ)| < E := hE
            have hnm : ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) ∉
                narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T} := fun hm => by
              have := hm.2
              simp only [mem_ofPred_eq] at this
              linarith [not_lt.mp hJT]
            rw [indicator_of_notMem hnm]; simp
        _ = 0 := by simp
  refine (tsum_le_tsum hJ).trans ?_
  set N : ℕ := ⌈T⌉₊ with hN
  have hsupp : ∀ J : ℤ, J ∉ Finset.Icc (-(N : ℤ)) N →
      (if |(J : ℝ)| < T then ENNReal.ofReal (c * T) else 0) = 0 := by
    intro J hJ
    have hnot : ¬ |(J : ℝ)| < T := by
      intro hlt
      apply hJ
      have hTN : T ≤ (N : ℝ) := Nat.le_ceil T
      have h1 := abs_lt.mp hlt
      have h2 : (J : ℝ) < (N : ℤ) := by push_cast; linarith [h1.2]
      have h2' : J < (N : ℤ) := by exact_mod_cast h2
      have h3' : -(N : ℤ) < J := by
        have : ((-(N : ℤ) : ℤ) : ℝ) < (J : ℝ) := by push_cast; linarith [h1.1]
        exact_mod_cast this
      exact Finset.mem_Icc.2 ⟨h3'.le, h2'.le⟩
    simp [hnot]
  rw [tsum_eq_sum hsupp]
  calc ∑ J ∈ Finset.Icc (-(N : ℤ)) N, (if |(J : ℝ)| < T then ENNReal.ofReal (c * T) else 0)
      ≤ ∑ _J ∈ Finset.Icc (-(N : ℤ)) N, ENNReal.ofReal (c * T) :=
        Finset.sum_le_sum fun J _ => by split_ifs <;> simp
    _ = ENNReal.ofReal (c * T * (2 * (N : ℝ) + 1)) := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        have hcard : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
        rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast; ring

lemma partISum_nonneg (Φ : ℝ × ℝ → ℝ) (Tcut : ℝ) (x : ℝ × ℝ) : 0 ≤ partISum Φ Tcut x :=
  Finset.sum_nonneg fun n _ => partITerm_nonneg Φ Tcut x n

/-- **Part I against `dν_V`: transfer from a pointwise slice bound.**  Suppose that for every
`x ∈ Ω_0^ℤ ∩ {t < T}` and every shift `n = (p, q, r)` of the Part I box, the Part I term at the shifted
point `x' = x + (6p + r, 6q + r)` (`= |H^{(8,6,1)}_{Φ,|j'|}(b')|` if `t' < T_cut`, else `0`) satisfies
`partITerm ≤ β e^{-2Y(x')}`, `Y(x') = π(√(2a t_L') + √(2a t_R'))`; this is the paper's
`|H_{j'}(b')| e^{12 a L_{Δ'}(b')} ≤ β` since `12 a L_{Δ'}(b') = 4π a (b' + √(b'² + Δ')) = 2Y(x')`.
Then `∫_{Ω_0^ℤ ∩ {t<T}} Part I dν_V ≤ 32π⁴ T² (2⌈T⌉+1) (⌈T_cut⌉+1)³ β`: `ρ_V ≲ T e^{2Y(x)}`
(`rhoV_le_exp`), `Y(x) ≤ Y(x')`, and the count `2⌈T⌉+1` of the spin slices
(`lintegral_nuV_le_of_density`).  No input from Part I beyond `hslice` is used. -/
theorem partISum_nuV_le_of_slice {a T Tcut β : ℝ} (ha : 2 ≤ a) (hT0 : 0 < T) (hβ : 0 ≤ β)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (hslice : ∀ x ∈ narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}, ∀ n ∈ partIIdx Tcut,
      partITerm Φ Tcut x n ≤ β * Real.exp (-(2 * (π *
        (Real.sqrt (2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
          Real.sqrt (2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)))))))) :
    IntegrableOn (partISum Φ Tcut) (narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}) (nuV a) ∧
    ∫ x in narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}, partISum Φ Tcut x ∂(nuV a) ≤
      32 * π ^ 4 * T * ((⌈Tcut⌉₊ : ℝ) + 1) ^ 3 * β * T * (2 * (⌈T⌉₊ : ℝ) + 1) := by
  set S : Set (ℝ × ℝ) := narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T} with hS
  set c : ℝ := 32 * π ^ 4 * T * ((⌈Tcut⌉₊ : ℝ) + 1) ^ 3 * β with hc
  have hc0 : 0 ≤ c := by positivity
  have hcard : ((partIIdx Tcut).card : ℝ) = ((⌈Tcut⌉₊ : ℝ) + 1) ^ 3 := by
    unfold partIIdx
    simp only [Finset.card_product, Finset.card_range]
    push_cast; ring
  have hFm : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (partISum Φ Tcut x) :=
    ENNReal.measurable_ofReal.comp (measurable_partISum hΦ Tcut)
  have hdens : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → E < T →
      ENNReal.ofReal (partISum Φ Tcut ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2)) *
        ENNReal.ofReal (rhoV a E J) ≤ ENNReal.ofReal c := by
    intro J E hEJ hET
    have h1 := abs_lt.mp hEJ
    have hx : ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) ∈ S := by
      refine ⟨?_, ?_⟩
      · simpa [sliceMap] using sliceMap_mem_narOmega hEJ
      · show (E + (J : ℝ)) / 2 + (E - (J : ℝ)) / 2 < T
        linarith
    set x : ℝ × ℝ := ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) with hxdef
    have hx1 : 0 < x.1 := by simp only [hxdef]; linarith
    have hx2 : 0 < x.2 := by simp only [hxdef]; linarith
    set Yx : ℝ := 2 * (π * (Real.sqrt (2 * a * x.1) + Real.sqrt (2 * a * x.2))) with hYx
    have hterm : ∀ n ∈ partIIdx Tcut, partITerm Φ Tcut x n ≤ β * Real.exp (-Yx) := by
      intro n hn
      refine (hslice x hx n hn).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ
      have ha0 : 0 < a := by linarith
      have hp := Nat.cast_nonneg (α := ℝ) n.1
      have hq := Nat.cast_nonneg (α := ℝ) n.2.1
      have hr := Nat.cast_nonneg (α := ℝ) n.2.2
      have e1 : Real.sqrt (2 * a * x.1) ≤ Real.sqrt (2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have e2 : Real.sqrt (2 * a * x.2) ≤ Real.sqrt (2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rw [hYx]
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add e1 e2) Real.pi_pos.le]
    have hsum : partISum Φ Tcut x ≤ ((⌈Tcut⌉₊ : ℝ) + 1) ^ 3 * (β * Real.exp (-Yx)) := by
      unfold partISum
      calc ∑ n ∈ partIIdx Tcut, partITerm Φ Tcut x n
          ≤ ∑ _n ∈ partIIdx Tcut, β * Real.exp (-Yx) := Finset.sum_le_sum hterm
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hρ := rhoV_le_exp ha hEJ
    have hρ0 : 0 ≤ rhoV a E J := (rhoV_pos ha hEJ).le
    have hYe : 2 * π * Real.sqrt (2 * a * ((E + (J : ℝ)) / 2)) +
        2 * π * Real.sqrt (2 * a * ((E - (J : ℝ)) / 2)) = Yx := by
      simp only [hYx, hxdef]; ring
    rw [hYe] at hρ
    rw [← ENNReal.ofReal_mul (partISum_nonneg Φ Tcut x)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hE0 : 0 ≤ E := by linarith [abs_nonneg (J : ℝ)]
    have hexp : Real.exp (-Yx) * Real.exp Yx = 1 := by rw [← Real.exp_add]; simp
    have hpref : 0 ≤ 32 * π ^ 4 * E := by positivity
    calc partISum Φ Tcut x * rhoV a E J
        ≤ (((⌈Tcut⌉₊ : ℝ) + 1) ^ 3 * (β * Real.exp (-Yx))) *
            (32 * π ^ 4 * E * Real.exp Yx) :=
          mul_le_mul hsum hρ hρ0 (by positivity)
      _ = (32 * π ^ 4 * E * ((⌈Tcut⌉₊ : ℝ) + 1) ^ 3 * β) * (Real.exp (-Yx) * Real.exp Yx) := by
          ring
      _ = 32 * π ^ 4 * E * ((⌈Tcut⌉₊ : ℝ) + 1) ^ 3 * β := by rw [hexp, mul_one]
      _ ≤ c := by
          rw [hc]
          have : 0 ≤ 32 * π ^ 4 * ((⌈Tcut⌉₊ : ℝ) + 1) ^ 3 * β := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hET.le this]
  have hle := lintegral_nuV_le_of_density (a := a) (T := T) hc0 hFm hdens
  have hnn : ∀ x, 0 ≤ partISum Φ Tcut x := partISum_nonneg Φ Tcut
  have hint : IntegrableOn (partISum Φ Tcut) S (nuV a) := by
    refine ⟨(measurable_partISum hΦ Tcut).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
    (measurable_partISum hΦ Tcut).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hle.trans (le_of_eq ?_))
  rw [hc]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.partISum_nuV_le_of_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.partISum_nuV_le_of_slice

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoV_le_nuTildeG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoV_le_nuTildeG

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.nuTildeG_mul_le_rhoV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.nuTildeG_mul_le_rhoV

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_nuV_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_nuV_shift_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.nuV_shift_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.nuV_shift_abs_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.partIITailSum_nuV_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.partIITailSum_nuV_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
