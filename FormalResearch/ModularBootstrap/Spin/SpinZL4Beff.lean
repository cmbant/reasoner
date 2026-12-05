module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL6Scaled
public import FormalResearch.ModularBootstrap.Spin.SpinZAuxMargin
public import FormalResearch.ModularBootstrap.Spin.SpinZEqL18
public import FormalResearch.ModularBootstrap.Spin.SpinZF3Compare

/-!
# SPIN-Z Part L (L7): the `dB_eff` half of Lemma L.4

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.4 (`spinnotes:L4`),
paragraphs "Part I geometry and `dB_eff`" (`eq:L25`) and the second bound of `eq:L24a`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: the plain row bound for every `Δ ≤ 1` -/

/-- **`isl:eq-F29a` for the plain row, all `Δ = j/(2a) ≤ 1`.**  This is `plainRow_bound` with the
`Δ ≤ 2/25` restriction removed: the strip-edge input is the `M[Φ]` bound `norm_h8F_le_muPlus`
(`spinnotes:L2`(2)), valid for every `j`, instead of the Wiener edge bound `plainEdge_bound`. -/
theorem plainRow_bound_all {B0 Z : ℝ} (hB0 : 0 ≤ B0) (hZ : 0 < Z) :
    ∃ C P : ℝ, 0 < C ∧ 0 ≤ P ∧ ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ}, 100 ≤ a → 6 ∣ N → 1 ≤ N →
      1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 → SpinTestClass a Φ →
      ∀ {bt : ℝ}, 0 < bt → bt ≤ B0 → ∀ {b : ℂ}, b ∈ slitStrip bt →
        ‖zetaB (aOfBt bt) b‖ ≤ Z →
        ‖h8F a Φ N μ j b‖ ≤
          C * (1 + (zetaB (aOfBt bt) b).re⁻¹) ^ P *
            ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            Real.exp (a * slitHarmonicExt (aOfBt bt) ((j : ℝ) / (2 * a)) (fun _ => 0) (fun _ => 0)
              (zetaB (aOfBt bt) b)) := by
  obtain ⟨CF, PF, hCF, hPF, hF⟩ := spinZ_eqF29a B0 Z 3 8 hB0 hZ (by norm_num) (by norm_num)
  obtain ⟨CS, hCS, hS⟩ := plainSlit_bound
  have hCm : 0 < max CS 2000000 := lt_max_of_lt_left hCS
  refine ⟨CF * max CS (2000000 * π ^ 2), PF, by positivity, hPF, ?_⟩
  intro a N μ j Φ ha hN hN1 hμ hNμ hΔ hΦ bt hbt hbtB b hb hZb
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔdef
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by positivity
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one ha
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hμ1' : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  set T : ℝ := (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hfac : (1 : ℝ) ≤ (N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1'
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 * (μ : ℝ) := by nlinarith
    nlinarith
  set CE : ℝ := 2000000 * π ^ 2 with hCE
  set Bs : ℝ := CS * a * M with hBs
  set Be : ℝ := CE * T with hBe
  have hBs0 : 0 ≤ Bs := by positivity
  have hBe0 : 0 ≤ Be := by positivity
  set Bmax : ℝ := max CS CE * T with hBmax
  have hBmax0 : 0 ≤ Bmax := by positivity
  have hBs_le : Bs ≤ Bmax := by
    have h1 : CS * a * M ≤ CS * (a * M * ((N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a))) * a := by
      have : 0 ≤ CS * (a * M) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hfac this]
    have h2 : CS ≤ max CS CE := le_max_left _ _
    calc Bs ≤ CS * (a * M * ((N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a))) * a := h1
      _ = CS * T := by rw [hTdef]; ring
      _ ≤ Bmax := by rw [hBmax]; exact mul_le_mul_of_nonneg_right h2 hT0
  have hBe_le : Be ≤ Bmax := by
    have h2 : CE ≤ max CS CE := le_max_right _ _
    exact mul_le_mul_of_nonneg_right h2 hT0
  -- hypotheses of `eq:F29a`
  have hΔ1 : Δ ≤ 1 := hΔ
  have hgrowthK : ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ slitStrip bt, ‖h8F a Φ N μ j w‖ ≤
      Real.exp (K * (1 + |w.re|)) := by
    set B : ℝ := 2 * ((4 * a + 8 * π ^ 2) * N) ^ 2 * spinM2 a Φ with hB
    have hlog : 0 ≤ Real.log (max 1 B) := Real.log_nonneg (le_max_left 1 B)
    refine ⟨Real.log (max 1 B), hlog, fun w hw => ?_⟩
    have h1 := (spinZ_H8_strip (by linarith) hΦ hN1 μ j).2.1 w (le_of_lt hw.1)
    have hB_le : B ≤ Real.exp (Real.log (max 1 B)) := by
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 B))]
      exact le_max_right 1 B
    have hlog_le : Real.log (max 1 B) ≤ Real.log (max 1 B) * (1 + |w.re|) :=
      le_mul_of_one_le_right hlog (by linarith [abs_nonneg w.re])
    exact h1.trans (hB_le.trans (Real.exp_le_exp.2 hlog_le))
  obtain ⟨K, hK0, hK⟩ := hgrowthK
  obtain ⟨hint, hle⟩ := hS ha hNμ hΔ1 hbt.le hΦ
  have hedge : ∀ u : ℝ, 0 < u → ‖h8F a Φ N μ j ((u : ℂ) + Complex.I / 2)‖ ≤
      Be * (1 + u) ^ (3 : ℝ) * Real.exp (a * (fun _ : ℝ => (0 : ℝ)) u) := by
    intro u hu
    have h1 := norm_h8F_le_muPlus ha hN hN1 hμ j (b := (u : ℂ) + Complex.I / 2)
      (by simp) hΦ
    have h3 : (1 : ℝ) ≤ (1 + u) ^ (3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hX0 : 0 ≤ (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * M := by positivity
    have hlogX : (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * M ≤
        (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M := by
      have : 0 ≤ (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * M := hX0
      nlinarith [mul_le_mul_of_nonneg_left hL1 this]
    have hBe1 : Be ≤ Be * (1 + u) ^ (3 : ℝ) := le_mul_of_one_le_right hBe0 h3
    have hπ : 0 < π ^ 2 := by positivity
    refine h1.trans (le_trans ?_ hBe1)
    rw [hBe, hCE, hTdef]
    nlinarith [mul_le_mul_of_nonneg_left hlogX hπ.le]
  have hhol : DifferentiableOn ℂ (h8F a Φ N μ j) (slitStrip bt) :=
    (spinZ_H8_strip (by linarith) hΦ hN1 μ j).1.mono (fun w hw => by
      have : |w.im| < 1 / 2 := hw.1
      exact this)
  have hcont := h8F_continuousOn_strip (by linarith : 2 ≤ a) hΦ hN1 μ j
  have hmain := hF hbt hbtB (a := a) (Δ := Δ) (Bs := Bs) (Be := Be) (K := K) (KS := 0) (KE := 0)
    hΔ0 hBs0 hBe0 hK0 le_rfl le_rfl (S := fun _ => 0) (E := fun _ => 0) measurable_const
    measurable_const (fun x _ => by simp) (fun u _ => by simp) (h := h8F a Φ N μ j)
    (h_slit := fun x => h8F a Φ N μ j (x : ℂ)) (h_edge := fun u => h8F a Φ N μ j ((u : ℂ) + Complex.I / 2))
    hhol (fun w _ => (spinZ_H8_strip (by linarith) hΦ hN1 μ j).2.2 w)
    (fun w _ => h8F_conj a Φ N μ j w) hK
    (fun x _ => by
      have hx : (x : ℂ) ∈ {b : ℂ | |b.im| ≤ 1 / 2} := by simp
      exact ((hcont _ hx).tendsto).mono_left (nhdsWithin_mono _ (fun w hw => by
        have h1 := hw.2.2; have h2 := hw.2.1
        show |w.im| ≤ 1 / 2; rw [abs_of_pos h2]; linarith)))
    (fun u _ => by
      have hx : ((u : ℂ) + Complex.I / 2) ∈ {b : ℂ | |b.im| ≤ 1 / 2} := by
        simp
      exact ((hcont _ hx).tendsto).mono_left (nhdsWithin_mono _ (fun w hw => by
        have h1 := hw.2.2; have h2 := hw.2.1
        show |w.im| ≤ 1 / 2; rw [abs_of_pos h2]; linarith)))
    hint hle hedge hb hZb
  dsimp only at hmain
  set ζ : ℂ := zetaB (aOfBt bt) b with hζdef
  have hζ : 0 < ζ.re := zetaB_re_pos hbt hb
  set m : ℝ := slitHarmonicMass ζ with hm
  have hm0 : 0 < m := slitHarmonicMass_pos hζ
  have hm1 : m < 1 := slitHarmonicMass_lt_one hζ
  have hprod : Bs ^ m * Be ^ (1 - m) ≤ Bmax := by
    calc Bs ^ m * Be ^ (1 - m) ≤ Bmax ^ m * Bmax ^ (1 - m) :=
          mul_le_mul (Real.rpow_le_rpow hBs0 hBs_le hm0.le)
            (Real.rpow_le_rpow hBe0 hBe_le (by linarith)) (by positivity) (by positivity)
      _ = Bmax ^ (m + (1 - m)) := (Real.rpow_add' hBmax0 (by linarith)).symm
      _ = Bmax := by rw [add_sub_cancel, Real.rpow_one]
  have hX : 0 ≤ (1 + ζ.re⁻¹) ^ PF := Real.rpow_nonneg (by have := inv_pos.2 hζ; linarith) _
  have hexp := (Real.exp_pos (a * slitHarmonicExt (aOfBt bt) Δ (fun _ => 0) (fun _ => 0) ζ)).le
  calc ‖h8F a Φ N μ j b‖
      ≤ CF * (1 + ζ.re⁻¹) ^ PF * Bs ^ m * Be ^ (1 - m) * Real.exp (a * slitHarmonicExt (aOfBt bt) Δ
          (fun _ => 0) (fun _ => 0) ζ) := hmain
    _ = CF * (1 + ζ.re⁻¹) ^ PF * (Bs ^ m * Be ^ (1 - m)) * Real.exp (a * slitHarmonicExt (aOfBt bt) Δ
          (fun _ => 0) (fun _ => 0) ζ) := by ring
    _ ≤ CF * (1 + ζ.re⁻¹) ^ PF * Bmax * Real.exp (a * slitHarmonicExt (aOfBt bt) Δ
          (fun _ => 0) (fun _ => 0) ζ) := by gcongr
    _ = _ := by rw [hBmax, hCE]; ring


/-! ### Section 2: `eq:L25`, the distance of the evaluation point from the slit tip -/

/-- `sinh² x - sinh² y = sinh (x + y) sinh (x - y)`. -/
lemma sinh_sq_sub_sinh_sq (x y : ℝ) :
    Real.sinh x ^ 2 - Real.sinh y ^ 2 = Real.sinh (x + y) * Real.sinh (x - y) := by
  rw [Real.sinh_add, Real.sinh_sub]
  have hx := Real.cosh_sq x
  have hy := Real.cosh_sq y
  nlinarith [hx, hy]

/-- `sinh² (π b_t) - sinh² (π b') ≥ π² (b_t² - b'²)` for `0 ≤ b' ≤ b_t`
(`sinh z ≥ z` on the factors of `sinh² x - sinh² y = sinh (x + y) sinh (x - y)`). -/
lemma sinh_sq_sub_ge {bt b' : ℝ} (hb' : 0 ≤ b') (hle : b' ≤ bt) :
    π ^ 2 * (bt ^ 2 - b' ^ 2) ≤ Real.sinh (π * bt) ^ 2 - Real.sinh (π * b') ^ 2 := by
  rw [sinh_sq_sub_sinh_sq]
  have hbt0 : 0 ≤ bt := hb'.trans hle
  have h1 : π * (bt + b') ≤ Real.sinh (π * bt + π * b') := by
    have := Real.self_le_sinh_iff.mpr (by positivity : (0 : ℝ) ≤ π * bt + π * b')
    linarith
  have h2 : π * (bt - b') ≤ Real.sinh (π * bt - π * b') := by
    have := Real.self_le_sinh_iff.mpr (by nlinarith [Real.pi_pos] : (0 : ℝ) ≤ π * bt - π * b')
    linarith
  have h3 : 0 ≤ π * (bt - b') := by nlinarith [Real.pi_pos]
  have h4 : 0 ≤ π * (bt + b') := by nlinarith [Real.pi_pos]
  calc π ^ 2 * (bt ^ 2 - b' ^ 2) = (π * (bt + b')) * (π * (bt - b')) := by ring
    _ ≤ Real.sinh (π * bt + π * b') * Real.sinh (π * bt - π * b') := mul_le_mul h1 h2 h3
      (le_trans h4 h1)

/-- **`eq:L25`** (`spinnotes:L4`): if `0 ≤ b' ≤ ξ_*` and `b_t² - b'² ≥ (5/8) ε₀`, the real chart
value `ξ' = ζ_{b_t}(b') = √(sinh²(π b_t) - sinh²(π b'))/cosh(π b')` satisfies
`ξ' ≥ (π √5/4) √ε₀` (`cosh(π b') ≤ √2` since `sinh(π b') ≤ 1`). -/
theorem eqL25_xi_lower {bt b' ε0 : ℝ} (hbt : 0 ≤ bt) (hb' : 0 ≤ b') (hb'x : b' ≤ xiStar) (hε : 0 ≤ ε0)
    (hgap : 5 / 8 * ε0 ≤ bt ^ 2 - b' ^ 2) :
    π * √5 / 4 * √ε0 ≤
      √(Real.sinh (π * bt) ^ 2 - Real.sinh (π * b') ^ 2) / Real.cosh (π * b') := by
  have hle : b' ≤ bt := by
    by_contra h
    have h' : bt < b' := not_le.mp h
    nlinarith [mul_nonneg hε (by norm_num : (0 : ℝ) ≤ 5 / 8),
      mul_pos (by linarith : (0 : ℝ) < b' - bt) (by linarith [hb'] : (0 : ℝ) < b' + bt)]
  have hc : 0 < Real.cosh (π * b') := Real.cosh_pos _
  have hs1 : Real.sinh (π * b') ≤ 1 := by
    rw [← sinh_pi_mul_xiStar]
    exact Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hb'x Real.pi_pos.le)
  have hs0 : 0 ≤ Real.sinh (π * b') := Real.sinh_nonneg_iff.mpr (by positivity)
  have hc2 : Real.cosh (π * b') ^ 2 ≤ 2 := by
    nlinarith [Real.cosh_sq (π * b')]
  have hD := sinh_sq_sub_ge hb' hle
  have hnum : (π * √5 / 4 * √ε0 * Real.cosh (π * b')) ^ 2 ≤
      Real.sinh (π * bt) ^ 2 - Real.sinh (π * b') ^ 2 := by
    have e1 : (π * √5 / 4 * √ε0 * Real.cosh (π * b')) ^ 2 =
        (5 * π ^ 2 / 16) * ε0 * Real.cosh (π * b') ^ 2 := by
      have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hε2 : √ε0 ^ 2 = ε0 := Real.sq_sqrt hε
      calc _ = π ^ 2 * √5 ^ 2 * √ε0 ^ 2 * Real.cosh (π * b') ^ 2 / 16 := by ring
        _ = _ := by rw [h5, hε2]; ring
    rw [e1]
    have hpi2 : 0 ≤ π ^ 2 := by positivity
    have : (5 * π ^ 2 / 16) * ε0 * Real.cosh (π * b') ^ 2 ≤ (5 * π ^ 2 / 16) * ε0 * 2 :=
      mul_le_mul_of_nonneg_left hc2 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hgap hpi2]
  rw [le_div_iff₀ hc]
  exact Real.le_sqrt_of_sq_le hnum

/-! ### Section 3: the exponent on the real chart -/

/-- On the positive real chart the harmonic extension of `-12 L_Δ` (zero edge data) is
`-auxIntegral b_t Δ ξ` (`eq:K-aux`'s `I`, `-12 U_orig`). -/
theorem slitHarmonicExt_real_eq {bt Δ ξ : ℝ} (hΔ : 0 ≤ Δ) (hξ : 0 < ξ) :
    slitHarmonicExt (aOfBt bt) Δ (fun _ => 0) (fun _ => 0) (ξ : ℂ) = -auxIntegral bt Δ ξ := by
  have hre : 0 < (ξ : ℂ).re := by simpa using hξ
  rw [← twelve_mul_uOrigHolo_re_eq_slitHarmonicExt hΔ hre, uOrigHolo_re_pos_real hΔ hξ]
  unfold auxIntegral
  ring

/-! ### Section 4: the Part I terms and their pointwise bound -/

/-- Part I term of the outward triple telescoping at `x = (t_L, t_R)` and index `n = (p, q, r)`:
`|H^{(8,6,1)}_{Φ,|j'|}(b')|` if `t' < Tcut`, else `0` (`spinnotes:L4`, "Part I"); the complement of
`partIITailTerm`. -/
noncomputable def partITerm (Φ : ℝ × ℝ → ℝ) (Tcut : ℝ) (x : ℝ × ℝ) (n : ℕ × ℕ × ℕ) : ℝ :=
  if (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) < Tcut then
    |h8ShiftOp 6 1 (spinEvalT Φ) (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))
      (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))|
  else 0

/-- The finite index box containing the support of the Part I terms on `narOmega`. -/
noncomputable def partIIdx (Tcut : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (⌈Tcut⌉₊ + 1) ×ˢ (Finset.range (⌈Tcut⌉₊ + 1) ×ˢ Finset.range (⌈Tcut⌉₊ + 1))

/-- The Part I sum (finite). -/
noncomputable def partISum (Φ : ℝ × ℝ → ℝ) (Tcut : ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ n ∈ partIIdx Tcut, partITerm Φ Tcut x n

lemma partITerm_nonneg (Φ : ℝ × ℝ → ℝ) (Tcut : ℝ) (x : ℝ × ℝ) (n : ℕ × ℕ × ℕ) :
    0 ≤ partITerm Φ Tcut x n := by
  unfold partITerm; split_ifs <;> positivity

/-- On `narOmega`, the Part I terms vanish outside `partIIdx`. -/
lemma partITerm_eq_zero_of_notMem {Φ : ℝ × ℝ → ℝ} {Tcut : ℝ} {x : ℝ × ℝ} (hx : x ∈ narOmega)
    {n : ℕ × ℕ × ℕ} (hn : n ∉ partIIdx Tcut) : partITerm Φ Tcut x n = 0 := by
  unfold partITerm
  split_ifs with hlt
  · exfalso
    apply hn
    have hp : (0 : ℝ) ≤ n.1 := Nat.cast_nonneg _
    have hq : (0 : ℝ) ≤ n.2.1 := Nat.cast_nonneg _
    have hr : (0 : ℝ) ≤ n.2.2 := Nat.cast_nonneg _
    have h1 : (n.1 : ℝ) < Tcut := by linarith [hx.1, hx.2.1]
    have h2 : (n.2.1 : ℝ) < Tcut := by linarith [hx.1, hx.2.1]
    have h3 : (n.2.2 : ℝ) < Tcut := by linarith [hx.1, hx.2.1]
    have key : ∀ m : ℕ, (m : ℝ) < Tcut → m < ⌈Tcut⌉₊ + 1 := fun m hm =>
      Nat.lt_succ_of_le (Nat.le_ceil Tcut |> fun h => by
        have : (m : ℝ) ≤ (⌈Tcut⌉₊ : ℝ) := hm.le.trans h
        exact_mod_cast this)
    unfold partIIdx
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨key _ h1, key _ h2, key _ h3⟩
  · rfl

/-- The unconditional identification of `|h8ShiftOp|` with `‖h8F‖` on `narOmega`:
`(⌊t_L' - t_R'⌋).natAbs = |t_L' - t_R'|` is the spin `j'`. -/
lemma abs_h8ShiftOp_eq_norm_h8F {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {x : ℝ × ℝ} (hx : x ∈ narOmega) (n : ℕ × ℕ × ℕ) :
    |h8ShiftOp 6 1 (spinEvalT Φ) (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))
        (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))| =
      ‖h8F a Φ 6 1
        (Int.floor ((x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) -
          (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)))).natAbs
        ((Real.sqrt (min (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))
          (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) / (2 * a)) : ℝ) : ℂ)‖ := by
  have h := partIITailTerm_eq_norm_h8F ha hΦ 0 hx n
  have ht : (0 : ℝ) ≤ (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) := by
    have := Nat.cast_nonneg (α := ℝ) n.1
    have := Nat.cast_nonneg (α := ℝ) n.2.1
    have := Nat.cast_nonneg (α := ℝ) n.2.2
    linarith [hx.1, hx.2.1]
  dsimp only at h
  simp only [ht, ↓reduceIte] at h
  unfold partIITailTerm at h
  simp only [ht, ↓reduceIte] at h
  exact h

/-- The spin `j'` of a shifted point of `narOmega` is `|t_L' - t_R'|`. -/
lemma natAbs_floor_shift_cast {x : ℝ × ℝ} (hx : x ∈ narOmega) (n : ℕ × ℕ × ℕ) :
    (((Int.floor ((x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) -
      (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)))).natAbs : ℕ) : ℝ) =
      |(x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) - (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))| := by
  obtain ⟨k0, hk0⟩ := hx.2.2
  have hdiff : (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) - (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) =
      ((k0 + 6 * ((n.1 : ℤ) - (n.2.1 : ℤ)) : ℤ) : ℝ) := by
    push_cast; linarith
  rw [hdiff, Int.floor_intCast, Nat.cast_natAbs, Int.cast_abs]

set_option maxHeartbeats 800000 in
/-- **Pointwise `dB_eff` bound for a Part I term** (`spinnotes:L4`, "Part I geometry and `dB_eff`",
`isl:eq-F29a` with `eq:L25` and `eq:K-aux`).  Let `κ_* - 10⁻⁴ ≤ κ ≤ κ_*`, `ε₀ > 0` and
`Tcut ≤ (κ - 5ε₀/2) a`.  For every `x ∈ Ω_0^ℤ` and every shift `n = (p, q, r)`,
the term with `t' < Tcut` satisfies
`|H^{(8,6,1)}_{Φ,|j'|}(b')| ≤ C (1 + ε₀^{-1/2})^P a² log(2+a) M[Φ] exp(-a(2π κ_* + 2γ + 1/20))`.
The only enclosure used is `aux_d0`, `aux_plus` through `aux_margin_plus`. -/
theorem partITerm_le (E : SpinZAuxEnclosure) : ∃ C P : ℝ, 0 < C ∧ 0 ≤ P ∧
    ∀ {a ε0 κ Tcut : ℝ}, 100 ≤ a → 0 < ε0 → kappaStar - 1 / 10000 ≤ κ → κ ≤ kappaStar →
    Tcut ≤ (κ - 5 / 2 * ε0) * a →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {x : ℝ × ℝ}, x ∈ narOmega → ∀ n : ℕ × ℕ × ℕ,
      partITerm Φ Tcut x n ≤
        C * (1 + (√ε0)⁻¹) ^ P *
          (a ^ 2 * Real.log (2 + a) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
          Real.exp (-(a * (2 * π * kappaStar + 2 * gammaK + 1 / 20))) := by
  obtain ⟨CF, PF, hCF, hPF, hF⟩ := plainRow_bound_all (B0 := xiStar) (Z := 1)
    xiStar_pos.le one_pos
  refine ⟨CF * 36, PF, by positivity, hPF, ?_⟩
  intro a ε0 κ Tcut ha hε hκlo hκhi hTcut Φ hΦ x hx n
  have ha0 : 0 < a := by linarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one ha
  have hsqε : 0 < √ε0 := Real.sqrt_pos.2 hε
  have hRHS_nn : 0 ≤ CF * 36 * (1 + (√ε0)⁻¹) ^ PF *
      (a ^ 2 * Real.log (2 + a) * M) * Real.exp (-(a * (2 * π * kappaStar + 2 * gammaK + 1 / 20))) := by
    have : 0 ≤ (1 + (√ε0)⁻¹) ^ PF := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ Real.log (2 + a) := by linarith
    positivity
  unfold partITerm
  split_ifs with hlt
  swap
  · exact hRHS_nn
  rw [abs_h8ShiftOp_eq_norm_h8F ha0 hΦ hx n]
  set tL : ℝ := x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ) with htL
  set tR : ℝ := x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ) with htR
  set j' : ℕ := (Int.floor (tL - tR)).natAbs with hj'
  have hjcast : (j' : ℝ) = |tL - tR| := natAbs_floor_shift_cast hx n
  have htL0 : 0 ≤ tL := by
    have := Nat.cast_nonneg (α := ℝ) n.1; have := Nat.cast_nonneg (α := ℝ) n.2.2
    linarith [hx.1]
  have htR0 : 0 ≤ tR := by
    have := Nat.cast_nonneg (α := ℝ) n.2.1; have := Nat.cast_nonneg (α := ℝ) n.2.2
    linarith [hx.2.1]
  have hmin0 : 0 ≤ min tL tR := le_min htL0 htR0
  have hsum : tL + tR = max tL tR + min tL tR := by linarith [min_add_max tL tR]
  have habs : |tL - tR| = max tL tR - min tL tR := by
    rcases le_total tL tR with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right h, min_eq_left h]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left h, min_eq_right h]
  set Δ : ℝ := (j' : ℝ) / (2 * a) with hΔ
  set b' : ℝ := √(min tL tR / (2 * a)) with hb'
  have hb'sq : b' ^ 2 = min tL tR / (2 * a) := Real.sq_sqrt (div_nonneg hmin0 (by positivity))
  have hb'0 : 0 ≤ b' := Real.sqrt_nonneg _
  have hΔ0 : 0 ≤ Δ := by positivity
  have h2Δ : 2 * Δ = (max tL tR - min tL tR) / a := by
    rw [hΔ, hjcast, habs]; field_simp
  have hmaxmin : max tL tR - min tL tR ≤ tL + tR := by linarith
  have hκ_lt : κ ≤ 1 / 2 := by
    have h1 : xiStar ^ 2 < (3 / 10) ^ 2 :=
      pow_lt_pow_left₀ xiStar_lt_three_tenths xiStar_pos.le (by norm_num)
    have h2 : kappaStar = 4 * xiStar ^ 2 := rfl
    linarith
  have hεa : 0 < ε0 * a := mul_pos hε ha0
  have hTcut' : Tcut ≤ κ * a - 5 / 2 * (ε0 * a) := by
    have e : (κ - 5 / 2 * ε0) * a = κ * a - 5 / 2 * (ε0 * a) := by ring
    linarith
  have hTc : Tcut ≤ κ * a := by linarith
  have hΔκ : 2 * Δ < κ := by
    rw [h2Δ, div_lt_iff₀ ha0]
    linarith
  have hΔ1 : Δ ≤ 1 := by linarith
  set bt : ℝ := btOf κ Δ with hbt
  have hbt_sq : bt ^ 2 = (κ - 2 * Δ) / 4 := by
    rw [hbt]; unfold btOf
    rw [max_eq_right (by linarith), Real.sq_sqrt (by linarith)]
  have hbt_pos : 0 < bt := by
    rw [hbt]; unfold btOf
    exact Real.sqrt_pos.2 (by rw [max_eq_right (by linarith)]; linarith)
  clear_value bt
  have hgap_eq : bt ^ 2 - b' ^ 2 = (κ * a - (tL + tR)) / (4 * a) := by
    rw [hbt_sq, hb'sq, h2Δ]; field_simp; linarith
  have hgap : 5 / 8 * ε0 ≤ bt ^ 2 - b' ^ 2 := by
    rw [hgap_eq, le_div_iff₀ (by positivity)]
    have e : 5 / 8 * ε0 * (4 * a) = 5 / 2 * (ε0 * a) := by ring
    linarith
  have hgap_pos : 0 < bt ^ 2 - b' ^ 2 := by
    have : 0 < 5 / 8 * ε0 := by positivity
    linarith
  have hb'lt : b' < bt :=
    (pow_lt_pow_iff_left₀ hb'0 hbt_pos.le (two_ne_zero (α := ℕ))).1 (by linarith)
  have hbtx : bt ≤ xiStar := by
    have : bt ^ 2 ≤ xiStar ^ 2 := by
      rw [hbt_sq]
      have h2 : kappaStar = 4 * xiStar ^ 2 := rfl
      linarith
    exact (pow_le_pow_iff_left₀ hbt_pos.le xiStar_pos.le (by norm_num)).1 this
  have hb'x : b' ≤ xiStar := (hb'lt.trans_le hbtx).le
  -- the real chart value
  set A : ℝ := aOfBt bt with hA
  have hAdef : A = Real.sinh (π * bt) ^ 2 := rfl
  have hsinh_le : Real.sinh (π * b') ^ 2 ≤ A := by
    have h0 : 0 ≤ Real.sinh (π * b') := Real.sinh_nonneg_iff.mpr (by positivity)
    have h1 : Real.sinh (π * b') ≤ Real.sinh (π * bt) :=
      Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hb'lt.le Real.pi_pos.le)
    rw [hAdef]; exact pow_le_pow_left₀ h0 h1 2
  set ξ : ℝ := √(A - Real.sinh (π * b') ^ 2) / Real.cosh (π * b') with hξ
  have hζ : zetaB A (b' : ℂ) = (ξ : ℂ) := zetaB_real hsinh_le
  have hξlow : π * √5 / 4 * √ε0 ≤ ξ := by
    have := eqL25_xi_lower hbt_pos.le hb'0 hb'x hε.le hgap
    rwa [← hAdef] at this
  have hπ5 : 1 ≤ π * √5 / 4 := by
    have h5 : (2 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
    have : 6 ≤ π * √5 := by nlinarith [Real.pi_gt_three]
    linarith
  have hξ_ge : √ε0 ≤ ξ :=
    calc √ε0 = 1 * √ε0 := (one_mul _).symm
      _ ≤ π * √5 / 4 * √ε0 := mul_le_mul_of_nonneg_right hπ5 hsqε.le
      _ ≤ ξ := hξlow
  have hξpos : 0 < ξ := lt_of_lt_of_le hsqε hξ_ge
  have hξ_le_sinh : ξ ≤ Real.sinh (π * bt) := by
    have hc1 : 1 ≤ Real.cosh (π * b') := Real.one_le_cosh _
    calc ξ ≤ √(A - Real.sinh (π * b') ^ 2) := div_le_self (Real.sqrt_nonneg _) hc1
      _ ≤ √A := Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
      _ = Real.sinh (π * bt) := by
        rw [hAdef]; exact Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (by positivity))
  have hξ_le_one : ξ ≤ 1 := by
    refine hξ_le_sinh.trans ?_
    rw [← sinh_pi_mul_xiStar]
    exact Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hbtx Real.pi_pos.le)
  have hstrip : (b' : ℂ) ∈ slitStrip bt := by
    refine ⟨by simp, ?_⟩
    rintro ⟨-, h⟩
    simp only [Complex.ofReal_re] at h
    rw [abs_of_nonneg hb'0] at h
    linarith
  have hζnorm : ‖zetaB (aOfBt bt) (b' : ℂ)‖ ≤ 1 := by
    rw [← hA, hζ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξpos]
    exact hξ_le_one
  have hN6 : (6 : ℕ) ∣ 6 := dvd_refl _
  have hNμ : ((6 : ℕ) + (1 : ℕ) : ℝ) ≤ a := by norm_num; linarith
  have hmain := hF (a := a) (N := 6) (μ := 1) (j := j') (Φ := Φ) ha hN6 (by norm_num) le_rfl hNμ
    hΔ1 hΦ hbt_pos hbtx hstrip hζnorm
  rw [← hA, hζ, Complex.ofReal_re, ← hΔ, slitHarmonicExt_real_eq hΔ0 hξpos] at hmain
  -- the margin `eq:K-aux`
  have hlm : √((kappaStar - 1 / 10000) / 2 - bt ^ 2) ≤ √(bt ^ 2 + Δ) := by
    refine Real.sqrt_le_sqrt ?_
    rw [hbt_sq]; linarith only [hκlo]
  have hlp : bt = 0 ∨ √(bt ^ 2 + Δ) ≤ √(kappaStar / 2 - bt ^ 2) :=
    Or.inr (Real.sqrt_le_sqrt (by rw [hbt_sq]; linarith only [hκhi]))
  have hmargin := aux_margin_plus E (b := bt) (Δ := Δ) (ξ := ξ) (e := kappaStar)
    ⟨hbt_pos.le, hbtx⟩ hΔ0 hξpos hξ_le_sinh le_rfl hlm hlp
  have hexp : Real.exp (a * -auxIntegral bt Δ ξ) ≤
      Real.exp (-(a * (2 * π * kappaStar + 2 * gammaK + 1 / 20))) := by
    apply Real.exp_le_exp.2
    have := mul_lt_mul_of_pos_left hmargin ha0
    linarith only [this]
  have hpow : (1 + ξ⁻¹) ^ PF ≤ (1 + (√ε0)⁻¹) ^ PF := by
    apply Real.rpow_le_rpow (by positivity) _ hPF
    have : ξ⁻¹ ≤ (√ε0)⁻¹ := inv_anti₀ hsqε hξ_ge
    linarith only [this]
  have hT0 : 0 ≤ (6 : ℝ) ^ 2 * (1 : ℝ) * a ^ 2 * Real.log (2 + a) * M := by
    have : 0 ≤ Real.log (2 + a) := by linarith
    positivity
  calc ‖h8F a Φ 6 1 j' (b' : ℂ)‖
      ≤ CF * (1 + ξ⁻¹) ^ PF * (((6 : ℕ) : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
          Real.exp (a * -auxIntegral bt Δ ξ) := hmain
    _ ≤ CF * (1 + (√ε0)⁻¹) ^ PF * (((6 : ℕ) : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
          Real.exp (-(a * (2 * π * kappaStar + 2 * gammaK + 1 / 20))) := by
        push_cast
        gcongr
    _ = _ := by push_cast; ring

/-! ### Section 5: integration against `B_eff` -/

lemma measurable_partITerm {a : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) (Tcut : ℝ)
    (n : ℕ × ℕ × ℕ) : Measurable fun x => partITerm Φ Tcut x n := by
  have hc := continuous_spinEvalT hΦ
  unfold partITerm
  refine Measurable.ite (measurableSet_lt ?_ measurable_const) ?_ measurable_const
  · fun_prop
  · unfold h8ShiftOp
    refine (Continuous.measurable ?_).abs
    fun_prop

lemma measurable_partISum {a : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) (Tcut : ℝ) :
    Measurable (partISum Φ Tcut) := by
  unfold partISum
  exact Finset.measurable_sum _ fun n _ => measurable_partITerm hΦ Tcut n

/-- A function bounded in `[0, c]` on a measurable set of finite measure is integrable there with
integral at most `c · μ(s)`. -/
lemma integrableOn_and_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) (hμ : μ s ≠ ∞) {f : α → ℝ} (hf : Measurable f) {c : ℝ}
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hc : ∀ x ∈ s, f x ≤ c) :
    IntegrableOn f s μ ∧ ∫ x in s, f x ∂μ ≤ c * (μ s).toReal := by
  have hint : IntegrableOn f s μ := by
    refine Measure.integrableOn_of_bounded (M := c) hμ hf.aestronglyMeasurable ?_
    refine (ae_restrict_iff' hs).2 (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_of_nonneg (h0 x hx)]
    exact hc x hx
  refine ⟨hint, ?_⟩
  have hconst : IntegrableOn (fun _ : α => c) s μ := integrableOn_const hμ
  calc ∫ x in s, f x ∂μ ≤ ∫ _ in s, c ∂μ := setIntegral_mono_on hint hconst hs hc
    _ = c * (μ s).toReal := by simp [Measure.real, mul_comm]

/-- **`dB_eff` bound for Part I** (`spinnotes:L4`, "Part I geometry and `dB_eff`").  With
`κ_* - 10⁻⁴ ≤ κ ≤ κ_*`, `ε₀ > 0`, `T ≤ κ_* a` and `Tcut ≤ (κ - 5ε₀/2) a` the Part I sum
`∑_{t' < Tcut} |H^{(8,6,1)}_{Φ,|j'|}(b')|` is `B_eff`-integrable on `Ω_0^ℤ ∩ {t < T}` with
`∫ ≤ C (1 + ε₀^{-1/2})^P a⁵ log(2+a) M[Φ] e^{-a/20}`: `isl:eq-F29a` (`plainRow_bound_all`) gives each
term `≲ exp(-a·I)`, `eq:L25` (`eqL25_xi_lower`) keeps the polynomial prefactor, `eq:K-aux`
(`aux_margin_plus`) gives `2π κ_* + 2γ + 1/20 < I`, and `B_eff{t < T} ≲ e^{2πT + 2γa}`
(`narainBeff_lt_le`). -/
theorem partI_beff_bound (E : SpinZAuxEnclosure) : ∃ C P : ℝ, 0 < C ∧ 0 ≤ P ∧
    ∀ {a ε0 κ T Tcut : ℝ}, 100 ≤ a → 0 < ε0 → kappaStar - 1 / 10000 ≤ κ → κ ≤ kappaStar →
    T ≤ kappaStar * a → Tcut ≤ (κ - 5 / 2 * ε0) * a →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      IntegrableOn (partISum Φ Tcut) (narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}) (narainBeff a) ∧
      ∫ x in narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}, partISum Φ Tcut x ∂(narainBeff a) ≤
        C * (1 + (√ε0)⁻¹) ^ P *
          (a ^ 5 * Real.log (2 + a) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
          Real.exp (-(a / 20)) := by
  obtain ⟨C0, P0, hC0, hP0, hpt⟩ := partITerm_le E
  refine ⟨C0 * (2 * CSing + 2), P0, by have : 0 ≤ CSing := ENNReal.toReal_nonneg; positivity, hP0, ?_⟩
  intro a ε0 κ T Tcut ha hε hκlo hκhi hT hTcut Φ hΦ
  have ha0 : 0 < a := by linarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL0 : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  have hCS : 0 ≤ CSing := ENNReal.toReal_nonneg
  set S : Set (ℝ × ℝ) := narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T} with hS
  have hSm : MeasurableSet S :=
    measurableSet_narOmega.inter (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
  have hmass : narainBeff a S ≤
      ENNReal.ofReal ((2 * CSing + 2) * Real.exp (2 * π * T + 2 * gammaK * a)) :=
    (measure_mono Set.inter_subset_right).trans (narainBeff_lt_le ha0 T)
  have hμS : narainBeff a S ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass
  have hmassR : (narainBeff a S).toReal ≤ (2 * CSing + 2) * Real.exp (2 * π * T + 2 * gammaK * a) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  -- the pointwise bound for the finite sum
  set Bpt : ℝ := C0 * (1 + (√ε0)⁻¹) ^ P0 * (a ^ 2 * Real.log (2 + a) * M) *
    Real.exp (-(a * (2 * π * kappaStar + 2 * gammaK + 1 / 20))) with hBpt
  have hBpt0 : 0 ≤ Bpt := by
    have : 0 ≤ (1 + (√ε0)⁻¹) ^ P0 := Real.rpow_nonneg (by positivity) _
    positivity
  have hcard : ((partIIdx Tcut).card : ℝ) ≤ a ^ 3 := by
    unfold partIIdx
    simp only [Finset.card_product, Finset.card_range]
    have hκ2 : κ ≤ 1 / 2 := by
      have h1 : xiStar ^ 2 < (3 / 10) ^ 2 :=
        pow_lt_pow_left₀ xiStar_lt_three_tenths xiStar_pos.le (by norm_num)
      have h2 : kappaStar = 4 * xiStar ^ 2 := rfl
      linarith
    have hTc : Tcut ≤ a / 2 := by
      have : (κ - 5 / 2 * ε0) * a ≤ κ * a := by nlinarith [mul_pos hε ha0]
      nlinarith
    have hK : ((⌈Tcut⌉₊ + 1 : ℕ) : ℝ) ≤ a := by
      push_cast
      rcases lt_or_ge Tcut 0 with hneg | hnn
      · rw [Nat.ceil_eq_zero.mpr hneg.le]; norm_num; linarith
      · have := Nat.ceil_lt_add_one hnn
        linarith
    push_cast
    push_cast at hK
    calc ((⌈Tcut⌉₊ : ℝ) + 1) * (((⌈Tcut⌉₊ : ℝ) + 1) * ((⌈Tcut⌉₊ : ℝ) + 1))
        ≤ a * (a * a) := by gcongr
      _ = a ^ 3 := by ring
  have hsum_le : ∀ x ∈ S, partISum Φ Tcut x ≤ a ^ 3 * Bpt := by
    intro x hx
    have hxΩ : x ∈ narOmega := hx.1
    unfold partISum
    calc ∑ n ∈ partIIdx Tcut, partITerm Φ Tcut x n
        ≤ (partIIdx Tcut).card • Bpt :=
          Finset.sum_le_card_nsmul _ _ _ fun n _ =>
            hpt ha hε hκlo hκhi hTcut hΦ hxΩ n
      _ = ((partIIdx Tcut).card : ℝ) * Bpt := by rw [nsmul_eq_mul]
      _ ≤ a ^ 3 * Bpt := mul_le_mul_of_nonneg_right hcard hBpt0
  have hsum_nn : ∀ x ∈ S, 0 ≤ partISum Φ Tcut x := fun x _ =>
    Finset.sum_nonneg fun n _ => partITerm_nonneg Φ Tcut x n
  obtain ⟨hint, hle⟩ := integrableOn_and_integral_le hSm hμS (measurable_partISum hΦ Tcut)
    hsum_nn hsum_le
  refine ⟨hint, hle.trans ?_⟩
  have hexp : Real.exp (-(a * (2 * π * kappaStar + 2 * gammaK + 1 / 20))) *
      Real.exp (2 * π * T + 2 * gammaK * a) ≤ Real.exp (-(a / 20)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : 2 * π * T ≤ 2 * π * (kappaStar * a) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    nlinarith only [this]
  have hpos : 0 ≤ a ^ 3 * Bpt := by positivity
  calc a ^ 3 * Bpt * (narainBeff a S).toReal
      ≤ a ^ 3 * Bpt * ((2 * CSing + 2) * Real.exp (2 * π * T + 2 * gammaK * a)) :=
        mul_le_mul_of_nonneg_left hmassR hpos
    _ = C0 * (2 * CSing + 2) * (1 + (√ε0)⁻¹) ^ P0 *
          (a ^ 5 * Real.log (2 + a) * M) *
          (Real.exp (-(a * (2 * π * kappaStar + 2 * gammaK + 1 / 20))) *
            Real.exp (2 * π * T + 2 * gammaK * a)) := by
        rw [hBpt]; ring
    _ ≤ C0 * (2 * CSing + 2) * (1 + (√ε0)⁻¹) ^ P0 *
          (a ^ 5 * Real.log (2 + a) * M) * Real.exp (-(a / 20)) := by
        gcongr

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.plainRow_bound_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.plainRow_bound_all

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eqL25_xi_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eqL25_xi_lower

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.slitHarmonicExt_real_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.slitHarmonicExt_real_eq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.partITerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.partITerm_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.partI_beff_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.partI_beff_bound

end FormalResearch.ModularBootstrap.Spin.SpinZ
