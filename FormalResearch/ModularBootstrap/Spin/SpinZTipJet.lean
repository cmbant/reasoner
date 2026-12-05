module

public import FormalResearch.ModularBootstrap.Spin.SpinZK1Growth
public import FormalResearch.ModularBootstrap.Spin.SpinZP4Identities

/-!
# SPIN-Z: the tip jet of the symbol `P_4` (`eq:L-symbol-jet`) and the inversion cost `K = O(Δ)`

Paper `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, proof of Lemma L.3a,
`eq:L-symbol-jet` (with the identity `eq:K16` of `spinning_integer_exact_slope.tex`, Lemma K.1(4),
`SpinZP4Identities`), and the sentence "Hence the inversion constant is `K = O(Δ)`".

Route (no explicit series).  On `‖ζ‖ < 1/2` the inverse-chart square roots of `SpinZFStarDescent`
(`fN, fD, fE, fU, fB`) on the closed fourth quadrant agree with the principal-branch holomorphic
functions `tjN, tjD, tjE, tjB (ζ²), tjU` of `s = ζ²` (resp. `ζ`) on a small disc; hence on the closed
fourth quadrant `G₁ bCothHat − 2 = tjG(ζ²)` and `FStarHat = tjF`.  `tjG` is holomorphic on a disc with
`tjG 0 = 0`, `tjG'(0) = −c_g` (`hasDerivAt_tjG_zero`), so the Taylor/`dslope` bound (`jet2_of_differentiableOn`)
gives `G₁ bCothHat − 2 = −c_g ζ² + O(ζ⁴)` (`g1_bCothHat_jet`; on `Im ζ > 0` by real symmetry), and
`tjF` Lipschitz at `0` gives `FStarHat = π/ξ_* + O(ζ)` (`FStarHat_lip`).  With `g_1 q_* = G₁ bCothHat − 2`,
`‖BC ζ‖ ≤ 2‖ζ‖` (`g_2, g_3, A_4 = O(ζ³)`, `p4DataHat_small_coeffs`), `Re e_a(0) ≥ 2`
(`eaHat_zero_re`, so `|w| ≤ 1/2` near `0`), and `P4Data.P_sub_h_eq_K16`, this yields

* `p4_tip_jet`: for `Re ζ ≥ 0`, `|ζ| ≤ δ`, `|q| ≤ 3/2`:  `1 − w q ≠ 0` and
  `|P_4(q;ζ) − h_4(ζ) + c_g ζ² (q/q_0 − 1)| ≤ C |ζ|³`, `c_g = √2/(π ξ_*) − 1 > 0`
  (`cg_pos`), `q_0 = e^{−π/ξ_*}` (`q0`);
* `p4_tip_inversion_cost`: `|Δ (P_4(q;ζ) − h_4(ζ))| ≤ K' Δ |ζ|²` for all `Δ ≥ 0`.

Everything is `proved`; no certified input (`SpinZEnclosures`) and no `K1PosHyp` is used.
-/

@[expose] public section

open Real Complex Filter Topology Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Generic Taylor bounds from holomorphy on a disc -/

/-- A function holomorphic on a disc about `0` is Lipschitz at `0`, with a constant uniform on a
smaller disc. -/
lemma lip_of_differentiableOn {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ r → ‖f z - f 0‖ ≤ C * ‖z‖ := by
  have hd : DifferentiableOn ℂ (dslope f 0) (ball 0 R) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 hR)).2 hf
  have hc : ContinuousOn (dslope f 0) (closedBall 0 (R / 2)) :=
    hd.continuousOn.mono (closedBall_subset_ball (by linarith))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (R / 2)).exists_bound_of_continuousOn hc
  refine ⟨R / 2, by positivity, C, fun z hz => ?_⟩
  have h1 := hC z (by simpa using hz)
  have h2 : f z - f 0 = z * dslope f 0 z := by
    simpa using (sub_smul_dslope f 0 z).symm
  rw [h2, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- Second-order Taylor bound at `0` for a function holomorphic on a disc. -/
lemma jet2_of_differentiableOn {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ r →
      ‖f z - f 0 - deriv f 0 * z‖ ≤ C * ‖z‖ ^ 2 := by
  have hd : DifferentiableOn ℂ (dslope f 0) (ball 0 R) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 hR)).2 hf
  have hd2 : DifferentiableOn ℂ (dslope (dslope f 0) 0) (ball 0 R) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 hR)).2 hd
  have hc : ContinuousOn (dslope (dslope f 0) 0) (closedBall 0 (R / 2)) :=
    hd2.continuousOn.mono (closedBall_subset_ball (by linarith))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (R / 2)).exists_bound_of_continuousOn hc
  refine ⟨R / 2, by positivity, C, fun z hz => ?_⟩
  have h1 := hC z (by simpa using hz)
  have e1 : f z - f 0 = z * dslope f 0 z := by
    simpa using (sub_smul_dslope f 0 z).symm
  have e2 : dslope f 0 z - dslope f 0 0 = z * dslope (dslope f 0) 0 z := by
    simpa using (sub_smul_dslope (dslope f 0) 0 z).symm
  have e3 : f z - f 0 - deriv f 0 * z = z * z * dslope (dslope f 0) 0 z := by
    have : dslope f 0 0 = deriv f 0 := dslope_same f 0
    rw [← this]
    linear_combination e1 + z * e2
  rw [e3, norm_mul, norm_mul, sq]
  calc ‖z‖ * ‖z‖ * ‖dslope (dslope f 0) 0 z‖ ≤ ‖z‖ * ‖z‖ * C :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C * (‖z‖ * ‖z‖) := by ring


/-! ### The model functions in `s = ζ²` -/

/-- `√(1 - s)`, the chart square root `f_N(ζ)` as a function of `s = ζ²`. -/
noncomputable def tjN (s : ℂ) : ℂ := csqrt (1 - s)

/-- `√(1 + s)`. -/
noncomputable def tjD (s : ℂ) : ℂ := csqrt (1 + s)

/-- `exp(π b)` as a function of `s = ζ²`. -/
noncomputable def tjE (s : ℂ) : ℂ := (((√2 : ℝ) : ℂ) + tjN s) / tjD s

/-- The chart `b(ζ) = π⁻¹ log(√2 + √(1-s))/√(1+s)` as a function of `s = ζ²`. -/
noncomputable def tjB (s : ℂ) : ℂ := Complex.log (tjE s) / (π : ℂ)

/-- `G_1 b coth(π b) - 2 = 2 b/(ξ_* √(1-s)) - 2` as a function of `s = ζ²`. -/
noncomputable def tjG (s : ℂ) : ℂ := (2 / (xiStar : ℂ)) * (tjB s / tjN s) - 2

/-- `(√2 ζ + i √(1-ζ²))/√(1+ζ²)`. -/
noncomputable def tjU (ζ : ℂ) : ℂ :=
  (((√2 : ℝ) : ℂ) * ζ + Complex.I * tjN (ζ ^ 2)) / tjD (ζ ^ 2)

/-- The holomorphic model `-2 i log(U)/b` of `F_*` near `ζ = 0`. -/
noncomputable def tjF (ζ : ℂ) : ℂ := (-2 * Complex.I * Complex.log (tjU ζ)) / tjB (ζ ^ 2)

/-- `c_g = √2/(π ξ_*) - 1`. -/
noncomputable def cg : ℝ := √2 / (π * xiStar) - 1

lemma one_sub_mem_slitPlane {s : ℂ} (hs : ‖s‖ < 1) : 1 - s ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have := (abs_le.mp (Complex.abs_re_le_norm s)).2
  simp only [Complex.sub_re, Complex.one_re]; linarith

lemma one_add_mem_slitPlane {s : ℂ} (hs : ‖s‖ < 1) : 1 + s ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have := (abs_le.mp (Complex.abs_re_le_norm s)).1
  simp only [Complex.add_re, Complex.one_re]; linarith

lemma csqrt_ne_zero_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : csqrt z ≠ 0 := by
  intro h
  have := csqrt_sq z
  rw [h] at this
  exact Complex.slitPlane_ne_zero hz (by simpa using this.symm)

lemma tjN_ne_zero {s : ℂ} (hs : ‖s‖ < 1) : tjN s ≠ 0 :=
  csqrt_ne_zero_of_mem_slitPlane (one_sub_mem_slitPlane hs)

lemma tjD_ne_zero {s : ℂ} (hs : ‖s‖ < 1) : tjD s ≠ 0 :=
  csqrt_ne_zero_of_mem_slitPlane (one_add_mem_slitPlane hs)

lemma tjN_diff {s : ℂ} (hs : ‖s‖ < 1) : DifferentiableAt ℂ tjN s :=
  csqrt_differentiableAt (f := fun s => 1 - s) (by fun_prop) (one_sub_mem_slitPlane hs)

lemma tjD_diff {s : ℂ} (hs : ‖s‖ < 1) : DifferentiableAt ℂ tjD s :=
  csqrt_differentiableAt (f := fun s => 1 + s) (by fun_prop) (one_add_mem_slitPlane hs)

lemma tjE_diff {s : ℂ} (hs : ‖s‖ < 1) : DifferentiableAt ℂ tjE s :=
  ((differentiableAt_const _).add (tjN_diff hs)).div (tjD_diff hs) (tjD_ne_zero hs)

lemma tjB_diff {s : ℂ} (hs : ‖s‖ < 1) (hE : tjE s ∈ slitPlane) : DifferentiableAt ℂ tjB s :=
  ((tjE_diff hs).clog hE).div_const _

lemma tjG_diff {s : ℂ} (hs : ‖s‖ < 1) (hE : tjE s ∈ slitPlane) : DifferentiableAt ℂ tjG s :=
  ((differentiableAt_const _).mul ((tjB_diff hs hE).div (tjN_diff hs) (tjN_ne_zero hs))).sub_const 2

lemma tjN_zero : tjN 0 = 1 := by simp [tjN, csqrt]

lemma tjD_zero : tjD 0 = 1 := by simp [tjD, csqrt]

lemma tjE_zero : tjE 0 = ((√2 : ℝ) : ℂ) + 1 := by simp [tjE, tjN_zero, tjD_zero]

lemma tjB_zero : tjB 0 = (xiStar : ℂ) := by
  have h2 : (0 : ℝ) ≤ √2 + 1 := by positivity
  have : tjE 0 = (((√2 + 1 : ℝ)) : ℂ) := by rw [tjE_zero]; push_cast; ring
  unfold tjB
  rw [this, ← Complex.ofReal_log h2]
  unfold xiStar
  rw [Real.arsinh]
  have : (1 : ℝ) + √(1 + 1 ^ 2) = √2 + 1 := by norm_num; ring
  rw [this]
  push_cast
  rfl


lemma cg_pos : 0 < cg := by
  have hπ := Real.pi_pos
  have hs2 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hξ : π * xiStar = Real.log (1 + √2) := by
    unfold xiStar
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.arsinh]
    norm_num
  have hpos : 0 < π * xiStar := by
    rw [hξ]; exact Real.log_pos (by linarith)
  have hlt : Real.log (1 + √2) < √2 := by
    have h := Real.log_lt_sub_one_of_pos (x := 1 + √2) (by positivity) (by linarith)
    linarith
  unfold cg
  rw [sub_pos, one_lt_div hpos, hξ]
  exact hlt

lemma hasDerivAt_tjN_zero : HasDerivAt tjN (-(1 / 2 : ℂ)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => 1 - s) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
  have h2 := h1.cpow_const (c := (1 / 2 : ℂ)) (by simp)
  have h3 : (1 / 2 : ℂ) * (1 - 0) ^ ((1 / 2 : ℂ) - 1) * -1 = -(1 / 2 : ℂ) := by simp
  rw [h3] at h2
  exact h2

lemma hasDerivAt_tjD_zero : HasDerivAt tjD (1 / 2 : ℂ) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => 1 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_add 1
  have h2 := h1.cpow_const (c := (1 / 2 : ℂ)) (by simp)
  have h3 : (1 / 2 : ℂ) * (1 + 0) ^ ((1 / 2 : ℂ) - 1) * 1 = (1 / 2 : ℂ) := by simp
  rw [h3] at h2
  exact h2

lemma tjE_zero_mem : tjE 0 ∈ slitPlane := by
  rw [tjE_zero, Complex.mem_slitPlane_iff]; left
  simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
  positivity

lemma tjN_zero_ne : tjN 0 ≠ 0 := by rw [tjN_zero]; exact one_ne_zero

lemma hasDerivAt_tjG_zero : HasDerivAt tjG (-(cg : ℂ)) 0 := by
  have hD0 : tjD 0 ≠ 0 := by rw [tjD_zero]; exact one_ne_zero
  have hE : HasDerivAt tjE _ 0 :=
    (((hasDerivAt_const (0 : ℂ) (((√2 : ℝ) : ℂ))).add hasDerivAt_tjN_zero).div
      hasDerivAt_tjD_zero hD0)
  have hB : HasDerivAt tjB _ 0 := (hE.clog tjE_zero_mem).div_const (π : ℂ)
  have hG : HasDerivAt tjG _ 0 :=
    (((hasDerivAt_const (0 : ℂ) (2 / (xiStar : ℂ))).mul
      (hB.div hasDerivAt_tjN_zero tjN_zero_ne)).sub_const 2)
  refine hG.congr_deriv ?_
  have hs2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := sqrt_two_sq_C
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hξ : (xiStar : ℂ) ≠ 0 := by exact_mod_cast xiStar_pos.ne'
  have h21 : ((√2 : ℝ) : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    have : (0:ℝ) ≤ √2 := Real.sqrt_nonneg 2
    linarith
  simp only [Pi.add_apply, Pi.div_apply, tjN_zero, tjD_zero, tjE_zero, tjB_zero, cg]
  push_cast
  field_simp
  ring_nf
  rw [hs2]
  ring


/-! ### The holomorphic disc and the second-order jet of `tjG` -/

lemma tj_disc : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
    ∀ s : ℂ, ‖s‖ < ε → tjE s ∈ slitPlane ∧ tjB s ≠ 0 := by
  have hE0 : DifferentiableAt ℂ tjE 0 := tjE_diff (by simp)
  have hB0 : DifferentiableAt ℂ tjB 0 := tjB_diff (by simp) tjE_zero_mem
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), tjE s ∈ slitPlane :=
    hE0.continuousAt.eventually (isOpen_slitPlane.mem_nhds tjE_zero_mem)
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), tjB s ≠ 0 :=
    hB0.continuousAt.eventually_ne (by rw [tjB_zero]; exact_mod_cast xiStar_pos.ne')
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_right _ _, fun s hs => h ?_⟩
  rw [dist_zero_right]
  exact lt_of_lt_of_le hs (min_le_left _ _)

lemma tjG_zero : tjG 0 = 0 := by
  have hξ : (xiStar : ℂ) ≠ 0 := by exact_mod_cast xiStar_pos.ne'
  unfold tjG
  rw [tjB_zero, tjN_zero]
  field_simp
  ring

/-- **Second-order jet of `G_1 b coth(π b) - 2` in `s = ζ²`**: `tjG(s) = -c_g s + O(s²)`. -/
lemma tjG_jet : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ s : ℂ, ‖s‖ ≤ r →
    ‖tjG s + (cg : ℂ) * s‖ ≤ C * ‖s‖ ^ 2 := by
  obtain ⟨ε, hε, hε2, hd⟩ := tj_disc
  have hdiff : DifferentiableOn ℂ tjG (ball 0 ε) := by
    intro s hs
    have hs' : ‖s‖ < ε := by simpa using hs
    exact (tjG_diff (by linarith) (hd s hs').1).differentiableWithinAt
  obtain ⟨r, hr, C, h⟩ := jet2_of_differentiableOn hε hdiff
  refine ⟨r, hr, C, fun s hs => ?_⟩
  have := h s hs
  rw [tjG_zero, hasDerivAt_tjG_zero.deriv] at this
  simpa [sub_neg_eq_add] using this

/-! ### Identification of the reference-chart symbols on the small fourth quadrant -/

lemma sqrtUpper_eq_csqrt_of_re_pos {w : ℂ} (hre : 0 < w.re) (him : 0 ≤ w.im) :
    sqrtUpper w = csqrt w := by
  have hsq := sqrtUpper_sq w
  obtain ⟨h1, _⟩ := sqrtUpper_re_im_nonneg him
  have hpos : 0 < (sqrtUpper w).re := by
    rcases h1.eq_or_lt with h | h
    · exfalso
      have h2 : (sqrtUpper w ^ 2).re = (sqrtUpper w).re * (sqrtUpper w).re -
          (sqrtUpper w).im * (sqrtUpper w).im := by simp [sq, Complex.mul_re]
      rw [hsq, ← h] at h2
      nlinarith [mul_self_nonneg (sqrtUpper w).im]
    · exact h
  have := csqrt_sq_of_re_pos hpos
  rw [hsq] at this
  exact this.symm

lemma sqrtLower_eq_csqrt_of_re_pos {w : ℂ} (hre : 0 < w.re) (him : w.im ≤ 0) :
    sqrtLower w = csqrt w := by
  have hsq := sqrtLower_sq w
  obtain ⟨h1, _⟩ := sqrtLower_re_nonneg_im_nonpos him
  have hpos : 0 < (sqrtLower w).re := by
    rcases h1.eq_or_lt with h | h
    · exfalso
      have h2 : (sqrtLower w ^ 2).re = (sqrtLower w).re * (sqrtLower w).re -
          (sqrtLower w).im * (sqrtLower w).im := by simp [sq, Complex.mul_re]
      rw [hsq, ← h] at h2
      nlinarith [mul_self_nonneg (sqrtLower w).im]
    · exact h
  have := csqrt_sq_of_re_pos hpos
  rw [hsq] at this
  exact this.symm

lemma re_one_sub_sq_pos {ζ : ℂ} (hζ : ‖ζ‖ < 1) : 0 < (1 - ζ ^ 2).re := by
  have h1 : |(ζ ^ 2).re| ≤ ‖ζ ^ 2‖ := Complex.abs_re_le_norm _
  have h2 : ‖ζ ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg ζ]
  have := (abs_le.mp h1).2
  simp only [Complex.sub_re, Complex.one_re]; linarith

lemma re_one_add_sq_pos {ζ : ℂ} (hζ : ‖ζ‖ < 1) : 0 < (1 + ζ ^ 2).re := by
  have h1 : |(ζ ^ 2).re| ≤ ‖ζ ^ 2‖ := Complex.abs_re_le_norm _
  have h2 : ‖ζ ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg ζ]
  have := (abs_le.mp h1).1
  simp only [Complex.add_re, Complex.one_re]; linarith

lemma fN_eq_tjN {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (h1 : ‖ζ‖ < 1) : fN ζ = tjN (ζ ^ 2) := by
  unfold fN tjN
  exact sqrtUpper_eq_csqrt_of_re_pos (re_one_sub_sq_pos h1) (one_sub_sq_im_nonneg hζ)

lemma fD_eq_tjD {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (h1 : ‖ζ‖ < 1) : fD ζ = tjD (ζ ^ 2) := by
  unfold fD tjD
  exact sqrtLower_eq_csqrt_of_re_pos (re_one_add_sq_pos h1) (one_add_sq_im_nonpos hζ)

lemma fB_eq_tjB {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (h1 : ‖ζ‖ < 1) : fB ζ = tjB (ζ ^ 2) := by
  unfold fB tjB fE tjE
  rw [fN_eq_tjN hζ h1, fD_eq_tjD hζ h1]

lemma fU_eq_tjU {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (h1 : ‖ζ‖ < 1) : fU ζ = tjU ζ := by
  unfold fU tjU
  rw [fN_eq_tjN hζ h1, fD_eq_tjD hζ h1]

lemma ne_neg_I_of_norm_lt_one {ζ : ℂ} (h1 : ‖ζ‖ < 1) : ζ ≠ -Complex.I := by
  rintro rfl; simp at h1

lemma ne_one_of_norm_lt_one {ζ : ℂ} (h1 : ‖ζ‖ < 1) : ζ ≠ 1 := by
  rintro rfl; simp at h1

/-- On the small fourth quadrant, `G_1 · bCothHat ζ - 2 = tjG (ζ²)`. -/
lemma g1_bCothHat_eq {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (h1 : ‖ζ‖ < 1) :
    (G1 : ℂ) * bCothHat ζ - 2 = tjG (ζ ^ 2) := by
  have hne := ne_neg_I_of_norm_lt_one h1
  have hB0 : fB ζ ≠ 0 := fB_ne_zero hζ (ne_one_of_norm_lt_one h1) hne
  obtain ⟨hs, hc⟩ := sinh_cosh_fB hζ hne
  have hD0 : fD ζ ≠ 0 := fD_ne_zero hζ hne
  have hN0 : fN ζ ≠ 0 := by
    rw [fN_eq_tjN hζ h1]; exact tjN_ne_zero (by rw [norm_pow]; nlinarith [norm_nonneg ζ])
  have hcoth : cothC (fB ζ) = ((√2 : ℝ) : ℂ) / fN ζ := by
    unfold cothC
    rw [hc, hs]
    field_simp
  have hb : bCothHat ζ = fB ζ * (((√2 : ℝ) : ℂ) / fN ζ) := by
    simp only [bCothHat, hζ.2, ite_true]
    rw [bCoth_of_ne_zero hB0, hcoth]
  rw [hb, fB_eq_tjB hζ h1, fN_eq_tjN hζ h1]
  unfold tjG G1
  have hs2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := sqrt_two_sq_C
  have hξ : (xiStar : ℂ) ≠ 0 := by exact_mod_cast xiStar_pos.ne'
  have hN1 : tjN (ζ ^ 2) ≠ 0 := by rw [← fN_eq_tjN hζ h1]; exact hN0
  push_cast
  field_simp
  rw [hs2]
  ring


/-! ### Lipschitz bound of `F_*` and the jet of `g_1 q_*` on the closed half-disc -/

lemma norm_sq_lt_one {ζ : ℂ} (hζ : ‖ζ‖ < 1) : ‖ζ ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg ζ]

lemma tjU_diff {ζ : ℂ} (hζ : ‖ζ‖ < 1) : DifferentiableAt ℂ tjU ζ := by
  have hs := norm_sq_lt_one hζ
  have hsq : DifferentiableAt ℂ (fun z : ℂ => z ^ 2) ζ := by fun_prop
  have hN : DifferentiableAt ℂ (fun z : ℂ => tjN (z ^ 2)) ζ := DifferentiableAt.comp (g := tjN) (f := fun z : ℂ => z ^ 2) ζ (tjN_diff hs) hsq
  have hD : DifferentiableAt ℂ (fun z : ℂ => tjD (z ^ 2)) ζ := DifferentiableAt.comp (g := tjD) (f := fun z : ℂ => z ^ 2) ζ (tjD_diff hs) hsq
  exact ((((differentiableAt_const _).mul differentiableAt_id).add
    ((differentiableAt_const _).mul hN)).div hD (tjD_ne_zero hs))

lemma tjB_sq_diff {ζ : ℂ} (hζ : ‖ζ‖ < 1) (hE : tjE (ζ ^ 2) ∈ slitPlane) :
    DifferentiableAt ℂ (fun z : ℂ => tjB (z ^ 2)) ζ :=
  DifferentiableAt.comp (g := tjB) (f := fun z : ℂ => z ^ 2) ζ (tjB_diff (norm_sq_lt_one hζ) hE)
    (by fun_prop)

lemma tjU_zero : tjU 0 = Complex.I := by simp [tjU, tjN_zero, tjD_zero]

lemma tjU_zero_mem : tjU 0 ∈ slitPlane := by
  rw [tjU_zero, Complex.mem_slitPlane_iff]; right; simp

lemma tjF_lip : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ C : ℝ, ∀ ζ : ℂ, ‖ζ‖ ≤ r →
    ‖tjF ζ - tjF 0‖ ≤ C * ‖ζ‖ := by
  obtain ⟨ε, hε, hε2, hd⟩ := tj_disc
  have hU0 : DifferentiableAt ℂ tjU 0 := tjU_diff (by simp)
  have h1 : ∀ᶠ ζ in 𝓝 (0 : ℂ), tjU ζ ∈ slitPlane :=
    hU0.continuousAt.eventually (isOpen_slitPlane.mem_nhds tjU_zero_mem)
  have h2 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖ζ ^ 2‖ < ε := by
    have : ContinuousAt (fun ζ : ℂ => ‖ζ ^ 2‖) 0 := by fun_prop
    exact this.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  have hδ' : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hdiff : DifferentiableOn ℂ tjF (ball 0 (min δ (1 / 2))) := by
    intro ζ hζ
    have hζ' : ‖ζ‖ < min δ (1 / 2) := by simpa using hζ
    have hζδ : ‖ζ‖ < δ := lt_of_lt_of_le hζ' (min_le_left _ _)
    have hζ1 : ‖ζ‖ < 1 := lt_of_lt_of_le hζ' ((min_le_right _ _).trans (by norm_num))
    obtain ⟨hU, hs⟩ := h (by rwa [dist_zero_right])
    obtain ⟨hE, hB0⟩ := hd _ hs
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (((differentiableAt_const _).mul ((tjU_diff hζ1).clog hU)).div
      (tjB_sq_diff hζ1 hE) hB0)
  obtain ⟨r, hr, C, hC⟩ := lip_of_differentiableOn hδ' hdiff
  refine ⟨min r (1 / 2), lt_min hr (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    C, fun ζ hζ => hC ζ (hζ.trans (min_le_left _ _))⟩

lemma zero_mem_closedFourthQuad : (0 : ℂ) ∈ closedFourthQuad := by
  simp [closedFourthQuad]

lemma FStarHat_eq_tjF {ζ : ℂ} (hζ : ζ ∈ closedFourthQuad) (h1 : ‖ζ‖ < 1) :
    FStarHat ζ = tjF ζ := by
  have hne := ne_neg_I_of_norm_lt_one h1
  have hne1 := ne_one_of_norm_lt_one h1
  unfold FStarHat
  simp only [hζ.2, ↓reduceIte]
  unfold FStarHatQ
  simp only [hne1, hne, ↓reduceIte]
  unfold tjF
  rw [fU_eq_tjU hζ h1, fB_eq_tjB hζ h1]

lemma tjF_zero : tjF 0 = ((π / xiStar : ℝ) : ℂ) := by
  rw [← FStarHat_eq_tjF zero_mem_closedFourthQuad (by simp), FStarHat_zero]

/-- **`F_*` is Lipschitz at the tip** on the closed half-disc (`F_*(ζ) = π/ξ_* + O(ζ)`). -/
theorem FStarHat_lip : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ C : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.re → ‖ζ‖ ≤ r →
    ‖FStarHat ζ - ((π / xiStar : ℝ) : ℂ)‖ ≤ C * ‖ζ‖ := by
  obtain ⟨r, hr, hr1, C, hC⟩ := tjF_lip
  refine ⟨r, hr, hr1, C, fun ζ hre hζ => ?_⟩
  have hζ1 : ‖ζ‖ < 1 := lt_of_le_of_lt hζ hr1
  by_cases him : ζ.im ≤ 0
  · rw [FStarHat_eq_tjF ⟨hre, him⟩ hζ1, ← tjF_zero]
    exact hC ζ hζ
  · push Not at him
    have hq : starRingEnd ℂ ζ ∈ closedFourthQuad := ⟨by simpa using hre, by simp; linarith⟩
    have hn : ‖starRingEnd ℂ ζ‖ = ‖ζ‖ := by simp
    have h := FStarHat_conj (ζ := starRingEnd ℂ ζ) (by simpa using hre)
    rw [Complex.conj_conj] at h
    rw [h, FStarHat_eq_tjF hq (by rwa [hn]), ← tjF_zero]
    have h2 := hC (starRingEnd ℂ ζ) (by rwa [hn])
    have h3 : ‖starRingEnd ℂ (tjF (starRingEnd ℂ ζ)) - tjF 0‖ =
        ‖tjF (starRingEnd ℂ ζ) - tjF 0‖ := by
      rw [← norm_conj, map_sub, Complex.conj_conj, tjF_zero, Complex.conj_ofReal]
    rw [h3]
    rwa [hn] at h2


/-- **Jet of `g_1 q_*`**: `G_1 b coth(π b) - 2 = -c_g ζ² + O(ζ³)` on the closed half-disc, in the
reference chart (`g_1 q_* = 2b/(ξ_*√(1-ζ²)) - 2` of the paper, `spinnotes:K1`). -/
theorem g1_bCothHat_jet : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ C : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.re → ‖ζ‖ ≤ r →
    ‖(G1 : ℂ) * bCothHat ζ - 2 + (cg : ℂ) * ζ ^ 2‖ ≤ C * ‖ζ‖ ^ 3 := by
  obtain ⟨rs, hrs, C, hC⟩ := tjG_jet
  refine ⟨min rs (1 / 2), lt_min hrs (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), |C|, fun ζ hre hζ => ?_⟩
  have key : ∀ z : ℂ, z ∈ closedFourthQuad → ‖z‖ ≤ min rs (1 / 2) →
      ‖(G1 : ℂ) * bCothHat z - 2 + (cg : ℂ) * z ^ 2‖ ≤ |C| * ‖z‖ ^ 3 := by
    intro z hz hzr
    have hz1 : ‖z‖ < 1 :=
      lt_of_le_of_lt (hzr.trans (min_le_right _ _)) (by norm_num)
    have hzs : ‖z‖ ≤ rs := hzr.trans (min_le_left _ _)
    rw [g1_bCothHat_eq hz hz1]
    have h := hC (z ^ 2) (by rw [norm_pow]; nlinarith [norm_nonneg z])
    rw [norm_pow, ← pow_mul] at h
    have h0 := norm_nonneg z
    have h4 : C * ‖z‖ ^ (2 * 2) ≤ |C| * ‖z‖ ^ 3 := by
      calc C * ‖z‖ ^ (2 * 2) ≤ |C| * ‖z‖ ^ (2 * 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * ‖z‖ ^ 3 := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
            have : ‖z‖ ^ (2 * 2) = ‖z‖ * ‖z‖ ^ 3 := by ring
            rw [this]
            nlinarith [pow_nonneg h0 3, hz1]
    exact h.trans h4
  by_cases him : ζ.im ≤ 0
  · exact key ζ ⟨hre, him⟩ hζ
  · push Not at him
    have hq : starRingEnd ℂ ζ ∈ closedFourthQuad := ⟨by simpa using hre, by simp; linarith⟩
    have hn : ‖starRingEnd ℂ ζ‖ = ‖ζ‖ := by simp
    have hb := bCothHat_conj (ζ := starRingEnd ℂ ζ) (by simpa using hre)
    rw [Complex.conj_conj] at hb
    have h2 := key _ hq (by rwa [hn])
    rw [hn] at h2
    have : (G1 : ℂ) * bCothHat ζ - 2 + (cg : ℂ) * ζ ^ 2 =
        starRingEnd ℂ ((G1 : ℂ) * bCothHat (starRingEnd ℂ ζ) - 2 +
          (cg : ℂ) * (starRingEnd ℂ ζ) ^ 2) := by
      rw [hb]; simp [map_ofNat]
    rw [this, norm_conj]
    exact h2

/-! ### Pole position: `‖w‖ ≤ 1/2` near the tip -/

lemma exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  have h := Real.exp_one_gt_d9
  rw [Real.exp_neg]
  have : (2 : ℝ) ≤ Real.exp 1 := by linarith
  calc (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
    _ = 1 / 2 := by norm_num

lemma pi_mul_xiStar_lt : π * xiStar < √2 := by
  have hs2 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hξ : π * xiStar = Real.log (1 + √2) := by
    unfold xiStar
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.arsinh]
    norm_num
  rw [hξ]
  have h := Real.log_lt_sub_one_of_pos (x := 1 + √2) (by positivity) (by linarith)
  linarith

lemma one_le_pi_div_xiStar : 1 ≤ π / xiStar := by
  have hπ := Real.pi_gt_three
  have h := pi_mul_xiStar_lt
  have hs : √2 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [le_div_iff₀ xiStar_pos]
  nlinarith [xiStar_pos]

lemma eaHat_zero_re : 2 ≤ (eaHat 0).re := by
  have hF1 := one_le_pi_div_xiStar
  set Fr : ℝ := π / xiStar with hFr
  have hexp : Real.exp (-Fr) ≤ 1 / 2 := by
    calc Real.exp (-Fr) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 2 := exp_neg_one_le_half
  have hz0 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-Fr) := by linarith
  set zr : ℝ := 1 - Real.exp (-Fr) with hzr
  have hzpos : 0 < zr := by linarith
  have hz : (1 : ℂ) - Complex.exp (-((Fr : ℝ) : ℂ)) = ((zr : ℝ) : ℂ) := by
    rw [hzr]; push_cast; rfl
  have hsq : 0 < √zr := Real.sqrt_pos.mpr hzpos
  have hcs : csqrt ((zr : ℝ) : ℂ) = ((√zr : ℝ) : ℂ) := csqrt_ofReal hzpos.le
  have hBC : BC 0 = 0 := by simp [BC]
  have hval : eaHat 0 = (((zr * (zr / 100 + 3 / 20 * √zr / (3 / 100 * √zr)) + 1 / 50 * (1 - 0) : ℝ)) : ℂ) := by
    unfold eaHat eaOf
    rw [FStarHat_zero]
    simp only []
    rw [hz, hcs, hBC]
    push_cast
    ring
  rw [hval, Complex.ofReal_re]
  have h5 : 3 / 20 * √zr / (3 / 100 * √zr) = 5 := by field_simp; norm_num
  rw [h5]
  nlinarith

lemma eaHat_re_ge_one : ∃ r : ℝ, 0 < r ∧ ∀ ζ : ℂ, 0 ≤ ζ.re → ‖ζ‖ ≤ r → 1 ≤ (eaHat ζ).re := by
  have hc := eaHat_continuousOn 0 (by simp)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 hc 1 one_pos
  refine ⟨δ / 2, by positivity, fun ζ hre hζ => ?_⟩
  have h1 := h (by simpa using hre) (by rw [dist_zero_right]; linarith)
  rw [dist_eq_norm] at h1
  have h2 : |((eaHat ζ) - eaHat 0).re| ≤ ‖eaHat ζ - eaHat 0‖ := Complex.abs_re_le_norm _
  have h3 := (abs_le.mp h2).1
  rw [Complex.sub_re] at h3
  have := eaHat_zero_re
  linarith


/-! ### Small coefficients: `g_2, g_3 = O(ζ³)`, `A_4 = O(ζ⁶)` -/

lemma norm_BC_le_two_mul {ζ : ℂ} (hζ : 0 ≤ ζ.re) : ‖BC ζ‖ ≤ 2 * ‖ζ‖ := by
  unfold BC
  have h1 : (1 : ℝ) ≤ ‖ζ + 1‖ := by
    have := Complex.re_le_norm (ζ + 1)
    simp only [Complex.add_re, Complex.one_re] at this; linarith
  rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
  have h2 : (1 : ℝ) ≤ ‖ζ + 1‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg ζ]

lemma p4DataHat_small_coeffs :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, 0 ≤ ζ.re →
      ‖(p4DataHat ζ).g2‖ ≤ C * ‖BC ζ‖ ^ 3 ∧ ‖(p4DataHat ζ).g3‖ ≤ C * ‖BC ζ‖ ^ 3 ∧
      ‖(p4DataHat ζ).A4‖ ≤ C * ‖BC ζ‖ ^ 3 := by
  set M2 : ℝ := |p2Tuple 0| + |p2Tuple 1| + 2 * (|p2Tuple 2| + |p2Tuple 3| + |p2Tuple 4|)
  set M3 : ℝ := |p3Tuple 0| + |p3Tuple 1| + 2 * (|p3Tuple 2| + |p3Tuple 3| + |p3Tuple 4|)
  have hM2 : 0 ≤ M2 := by positivity
  have hM3 : 0 ≤ M3 := by positivity
  refine ⟨52 + 4 * M2 + 4 * M3 + 1, by positivity, fun ζ hζ => ?_⟩
  have hB : ‖BC ζ‖ ≤ 1 := norm_BC_le_one hζ
  have hτ : ‖tauC ζ‖ ≤ 1 := norm_tauC_le_one hζ
  have hz : ‖1 - Complex.exp (-FStarHat ζ)‖ ≤ 2 := by
    have hqs : ‖Complex.exp (-FStarHat ζ)‖ ≤ 1 := norm_p4DataHat_qs_le_one hζ
    calc ‖1 - Complex.exp (-FStarHat ζ)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-FStarHat ζ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hB3 : 0 ≤ ‖BC ζ‖ ^ 3 := by positivity
  have hz2 : ‖(1 - Complex.exp (-FStarHat ζ)) ^ 2‖ ≤ 4 := by
    rw [norm_pow]; nlinarith [norm_nonneg (1 - Complex.exp (-FStarHat ζ))]
  have hg2 : ‖(p4DataHat ζ).g2‖ ≤ (4 * M2) * ‖BC ζ‖ ^ 3 := by
    show ‖BC ζ ^ 3 * (1 - Complex.exp (-FStarHat ζ)) ^ 2 * pOmB p2Tuple (tauC ζ) (BC ζ)‖ ≤ _
    rw [norm_mul, norm_mul, norm_pow]
    have := mul_le_mul hz2 (norm_pOmB_le p2Tuple hτ hB) (norm_nonneg _) (by norm_num)
    nlinarith [norm_nonneg (pOmB p2Tuple (tauC ζ) (BC ζ)), norm_nonneg ((1 - Complex.exp (-FStarHat ζ)) ^ 2)]
  have hg3 : ‖(p4DataHat ζ).g3‖ ≤ (4 * M3) * ‖BC ζ‖ ^ 3 := by
    show ‖BC ζ ^ 3 * (1 - Complex.exp (-FStarHat ζ)) ^ 2 * pOmB p3Tuple (tauC ζ) (BC ζ)‖ ≤ _
    rw [norm_mul, norm_mul, norm_pow]
    have := mul_le_mul hz2 (norm_pOmB_le p3Tuple hτ hB) (norm_nonneg _) (by norm_num)
    nlinarith [norm_nonneg (pOmB p3Tuple (tauC ζ) (BC ζ)), norm_nonneg ((1 - Complex.exp (-FStarHat ζ)) ^ 2)]
  have hcs : ‖csqrt (1 - Complex.exp (-FStarHat ζ))‖ ≤ 2 := by
    rw [norm_csqrt]
    have := Real.sqrt_le_sqrt (hz.trans (by norm_num : (2 : ℝ) ≤ 4))
    linarith [show √(4 : ℝ) = 2 by norm_num]
  have hfac : ‖(1 : ℂ) + (1 / 4 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ)) * tauC ζ‖ ≤ 2 := by
    have hquarter : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    calc ‖(1 : ℂ) + (1 / 4 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ)) * tauC ζ‖
        ≤ ‖(1 : ℂ)‖ + ‖(1 / 4 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ)) * tauC ζ‖ :=
          norm_add_le _ _
      _ = 1 + (1 / 4) * ‖csqrt (1 - Complex.exp (-FStarHat ζ))‖ * ‖tauC ζ‖ := by
          rw [norm_one, norm_mul, norm_mul, hquarter]
      _ ≤ 1 + (1 / 4) * 2 * 1 := by
          have : (1 / 4 : ℝ) * ‖csqrt (1 - Complex.exp (-FStarHat ζ))‖ * ‖tauC ζ‖ ≤
              (1 / 4) * 2 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcs (by norm_num)) hτ (norm_nonneg _) (by norm_num)
          linarith
      _ ≤ 2 := by norm_num
  have hB6 : ‖BC ζ‖ ^ 6 ≤ ‖BC ζ‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg _) hB (by norm_num)
  have hA4 : ‖(p4DataHat ζ).A4‖ ≤ 52 * ‖BC ζ‖ ^ 3 := by
    show ‖BC ζ ^ 6 * 13 * (1 - Complex.exp (-FStarHat ζ)) *
      (1 + (1 / 4 : ℂ) * csqrt (1 - Complex.exp (-FStarHat ζ)) * tauC ζ)‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
    have h1 : 13 * ‖1 - Complex.exp (-FStarHat ζ)‖ * ‖(1 : ℂ) + (1 / 4 : ℂ) *
        csqrt (1 - Complex.exp (-FStarHat ζ)) * tauC ζ‖ ≤ 13 * 2 * 2 :=
      mul_le_mul (by linarith) hfac (norm_nonneg _) (by norm_num)
    nlinarith [norm_nonneg (1 - Complex.exp (-FStarHat ζ)), norm_nonneg ((1 : ℂ) + (1 / 4 : ℂ) *
        csqrt (1 - Complex.exp (-FStarHat ζ)) * tauC ζ), pow_nonneg (norm_nonneg (BC ζ)) 6]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith


/-! ### The jet -/

/-- `q_0 = exp(-π/ξ_*)`, the tip value of `q_*(ζ) = exp(-F_*(ζ))`. -/
noncomputable def q0 : ℝ := Real.exp (-(π / xiStar))

lemma q0_pos : 0 < q0 := Real.exp_pos _

/-- **The tip jet `eq:L-symbol-jet`** (`spinning_integer_liouville.tex`, proof of `spinnotes:L3a`).
There are `δ > 0`, `C ≥ 0` such that for every `ζ` with `Re ζ ≥ 0`, `|ζ| ≤ δ` on the reference chart:
`|w(ζ)| ≤ 1/2` (so `1 - w q ≠ 0` on `|q| ≤ 3/2`) and, uniformly for `|q| ≤ 3/2`,
`P_4(q; ζ) - h_4(ζ) = -c_g ζ² (q/q_0 - 1) + O(|ζ|³)`, with `c_g = √2/(π ξ_*) - 1`. -/
theorem p4_tip_jet : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ ζ : ℂ, 0 ≤ ζ.re → ‖ζ‖ ≤ δ →
    ‖(p4DataHat ζ).w‖ ≤ 1 / 2 ∧ ∀ q : ℂ, ‖q‖ ≤ 3 / 2 →
      1 - (p4DataHat ζ).w * q ≠ 0 ∧
      ‖(p4DataHat ζ).P q - (p4DataHat ζ).h + (cg : ℂ) * ζ ^ 2 * (q / (q0 : ℂ) - 1)‖
        ≤ C * ‖ζ‖ ^ 3 := by
  obtain ⟨r1, hr1, hr11, C1, h1⟩ := g1_bCothHat_jet
  obtain ⟨r2, hr2, hr21, C2, h2⟩ := FStarHat_lip
  obtain ⟨r3, hr3, h3⟩ := eaHat_re_ge_one
  obtain ⟨Cc, hCc, hc⟩ := p4DataHat_small_coeffs
  have hcg := cg_pos.le
  set Ec : ℂ := Complex.exp (((π / xiStar : ℝ) : ℂ)) with hEc
  set Mc : ℝ := ‖Ec‖ with hMc
  have hMc0 : 0 ≤ Mc := norm_nonneg _
  have hq0c : (q0 : ℂ) = Complex.exp (-((π / xiStar : ℝ) : ℂ)) := by
    simp only [q0]; push_cast; rfl
  have hq0E : (q0 : ℂ) * Ec = 1 := by
    rw [hq0c, hEc, ← Complex.exp_add]; simp
  have hinv : (q0 : ℂ)⁻¹ = Ec := inv_eq_of_mul_eq_one_right hq0E
  refine ⟨min (min r1 r2) (min r3 (1 / (|C2| + 1))),
    |C1| * ((9 / 2) * Mc + 1) + cg * 3 * Mc * |C2| + 8 * Cc * (25 / 4 + 25 / 4 * (7 / 2) + 25),
    lt_min (lt_min hr1 hr2) (lt_min hr3 (by positivity)), by positivity, ?_⟩
  intro ζ hre hζ
  have hζ1 : ‖ζ‖ ≤ r1 := hζ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hζ2 : ‖ζ‖ ≤ r2 := hζ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hζ3 : ‖ζ‖ ≤ r3 := hζ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hζ4 : ‖ζ‖ ≤ 1 / (|C2| + 1) := hζ.trans ((min_le_right _ _).trans (min_le_right _ _))
  set n : ℝ := ‖ζ‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have hn1 : n ≤ 1 := hζ1.trans hr11.le
  -- the pole
  have hw : ‖(p4DataHat ζ).w‖ ≤ 1 / 2 := by
    show ‖Complex.exp (-(eaHat ζ))‖ ≤ 1 / 2
    rw [Complex.norm_exp, Complex.neg_re]
    have := h3 ζ hre hζ3
    calc Real.exp (-(eaHat ζ).re) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 2 := exp_neg_one_le_half
  refine ⟨hw, fun q hq => ?_⟩
  set S := p4DataHat ζ with hS
  have hqs1 : ‖S.qs‖ ≤ 1 := norm_p4DataHat_qs_le_one hre
  have hwq : ‖S.w * q‖ ≤ 3 / 4 := by
    rw [norm_mul]; nlinarith [norm_nonneg S.w, norm_nonneg q]
  have hwqs : ‖S.w * S.qs‖ ≤ 1 / 2 := by
    rw [norm_mul]; nlinarith [norm_nonneg S.w, norm_nonneg S.qs]
  have hlow1 : 1 / 4 ≤ ‖1 - S.w * q‖ := by
    have := norm_sub_norm_le (1 : ℂ) (S.w * q)
    rw [norm_one] at this; linarith
  have hlow2 : 1 / 2 ≤ ‖1 - S.w * S.qs‖ := by
    have := norm_sub_norm_le (1 : ℂ) (S.w * S.qs)
    rw [norm_one] at this; linarith
  have hne1 : 1 - S.w * q ≠ 0 := by
    intro h; rw [h, norm_zero] at hlow1; linarith
  have hne2 : 1 - S.w * S.qs ≠ 0 := by
    intro h; rw [h, norm_zero] at hlow2; linarith
  refine ⟨hne1, ?_⟩
  rw [P4Data.P_sub_h_eq_K16 S hne1 hne2]
  -- the data
  set F := FStarHat ζ with hF
  set d : ℂ := F - ((π / xiStar : ℝ) : ℂ) with hd
  have hdn : ‖d‖ ≤ |C2| * n :=
    (h2 ζ hre hζ2).trans (mul_le_mul_of_nonneg_right (le_abs_self C2) hn0)
  have hd1 : ‖d‖ ≤ 1 := by
    refine hdn.trans ?_
    rw [le_div_iff₀ (by positivity)] at hζ4
    nlinarith
  have hexp_d : ‖Complex.exp d - 1‖ ≤ 2 * ‖d‖ := Complex.norm_exp_sub_one_le hd1
  have hexp_d3 : ‖Complex.exp d‖ ≤ 3 := by
    have := norm_add_le (Complex.exp d - 1) 1
    rw [sub_add_cancel, norm_one] at this
    linarith
  have hFcd : F = ((π / xiStar : ℝ) : ℂ) + d := by rw [hd]; ring
  have hExpF : Complex.exp F = Ec * Complex.exp d := by
    rw [hFcd, Complex.exp_add]
  have hg1 : S.g1 = ((G1 : ℂ) * bCothHat ζ - 2) * Complex.exp F := rfl
  have hqsF : S.qs = Complex.exp (-F) := rfl
  have hexpmul : Complex.exp F * Complex.exp (-F) = 1 := by
    rw [← Complex.exp_add]; simp
  set u : ℂ := (G1 : ℂ) * bCothHat ζ - 2 with hu
  have hun : ‖u + (cg : ℂ) * ζ ^ 2‖ ≤ |C1| * n ^ 3 :=
    (h1 ζ hre hζ1).trans (mul_le_mul_of_nonneg_right (le_abs_self C1) (by positivity))
  set X : ℂ := q * Complex.exp F - 1 with hX
  have hXn : ‖X‖ ≤ (9 / 2) * Mc + 1 := by
    have hq' : ‖q * Complex.exp F‖ ≤ (9 / 2) * Mc := by
      rw [hExpF, norm_mul, norm_mul]
      have := mul_le_mul hq (mul_le_mul_of_nonneg_left hexp_d3 hMc0) (by positivity) (by norm_num)
      exact this.trans_eq (by ring)
    have := norm_sub_le (q * Complex.exp F) 1
    rw [norm_one] at this; linarith
  have hYX : ‖q / (q0 : ℂ) - 1 - X‖ ≤ 3 * Mc * |C2| * n := by
    have e : q / (q0 : ℂ) - 1 - X = q * Ec * (1 - Complex.exp d) := by
      rw [hX, hExpF, div_eq_mul_inv, hinv]; ring
    rw [e, norm_mul, norm_mul, norm_sub_rev, mul_assoc]
    have h12 : ‖Complex.exp d - 1‖ ≤ 2 * (|C2| * n) := hexp_d.trans (by linarith)
    have := mul_le_mul hq (mul_le_mul_of_nonneg_left h12 hMc0) (by positivity) (by norm_num)
    exact this.trans_eq (by ring)
  have e1 : S.g1 * (q - S.qs) = u * X := by
    rw [hg1, hqsF, hX]
    linear_combination (-u) * hexpmul
  -- the remainder terms
  have hqq : ‖q - S.qs‖ ≤ 5 / 2 := by
    have := norm_sub_le q S.qs; linarith
  obtain ⟨hg2, hg3, hA4⟩ := hc ζ hre
  have hBC : ‖BC ζ‖ ^ 3 ≤ 8 * n ^ 3 := by
    have := norm_BC_le_two_mul hre
    calc ‖BC ζ‖ ^ 3 ≤ (2 * n) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) this 3
      _ = 8 * n ^ 3 := by ring
  have hr1' : ‖S.w * (q - S.qs) / (1 - S.w * S.qs)‖ ≤ 5 / 2 := by
    rw [norm_div, div_le_iff₀ (by linarith), norm_mul]
    nlinarith [norm_nonneg S.w, norm_nonneg (q - S.qs)]
  have hr2' : ‖(1 : ℂ) / (1 - S.w * q)‖ ≤ 4 := by
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
    linarith
  have hA4t : ‖S.A4 * (S.w * (q - S.qs) / (1 - S.w * S.qs)) ^ 2 * (1 / (1 - S.w * q))‖ ≤
      8 * Cc * 25 * n ^ 3 := by
    rw [norm_mul, norm_mul, norm_pow]
    have hA : ‖S.A4‖ ≤ Cc * (8 * n ^ 3) := hA4.trans (mul_le_mul_of_nonneg_left hBC hCc.le)
    have hsq : ‖S.w * (q - S.qs) / (1 - S.w * S.qs)‖ ^ 2 ≤ (5 / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hr1' 2
    have h2' : ‖S.A4‖ * ‖S.w * (q - S.qs) / (1 - S.w * S.qs)‖ ^ 2 ≤ (Cc * (8 * n ^ 3)) * (5 / 2) ^ 2 :=
      mul_le_mul hA hsq (by positivity) (by positivity)
    have := mul_le_mul h2' hr2' (norm_nonneg _) (by positivity)
    exact this.trans_eq (by ring)
  have hsq5 : ‖q - S.qs‖ ^ 2 ≤ 25 / 4 := by nlinarith only [norm_nonneg (q - S.qs), hqq]
  have hg2t : ‖S.g2 * (q ^ 2 - S.qs ^ 2 - 2 * S.qs * (q - S.qs))‖ ≤ 8 * Cc * (25 / 4) * n ^ 3 := by
    have e : q ^ 2 - S.qs ^ 2 - 2 * S.qs * (q - S.qs) = (q - S.qs) ^ 2 := by ring
    rw [e, norm_mul, norm_pow]
    have hg : ‖S.g2‖ ≤ Cc * (8 * n ^ 3) := hg2.trans (mul_le_mul_of_nonneg_left hBC hCc.le)
    have := mul_le_mul hg hsq5 (by positivity) (by positivity)
    exact this.trans_eq (by ring)
  have hg3t : ‖S.g3 * (q ^ 3 - S.qs ^ 3 - 3 * S.qs ^ 2 * (q - S.qs))‖ ≤
      8 * Cc * (25 / 4 * (7 / 2)) * n ^ 3 := by
    have e : q ^ 3 - S.qs ^ 3 - 3 * S.qs ^ 2 * (q - S.qs) = (q - S.qs) ^ 2 * (q + 2 * S.qs) := by
      ring
    have hq2 : ‖q + 2 * S.qs‖ ≤ 7 / 2 := by
      have := norm_add_le q (2 * S.qs)
      rw [norm_mul, Complex.norm_ofNat] at this
      linarith
    rw [e, norm_mul, norm_mul, norm_pow]
    have hg : ‖S.g3‖ ≤ Cc * (8 * n ^ 3) := hg3.trans (mul_le_mul_of_nonneg_left hBC hCc.le)
    have h4 : ‖q - S.qs‖ ^ 2 * ‖q + 2 * S.qs‖ ≤ 25 / 4 * (7 / 2) :=
      mul_le_mul hsq5 hq2 (norm_nonneg _) (by norm_num)
    have := mul_le_mul hg h4 (by positivity) (by positivity)
    rw [mul_assoc]
    exact this.trans_eq (by ring)
  -- assemble
  have hT : S.g1 * (q - S.qs) +
      S.A4 * (S.w * (q - S.qs) / (1 - S.w * S.qs)) ^ 2 * (1 / (1 - S.w * q)) +
      (S.g2 * (q ^ 2 - S.qs ^ 2 - 2 * S.qs * (q - S.qs)) +
        S.g3 * (q ^ 3 - S.qs ^ 3 - 3 * S.qs ^ 2 * (q - S.qs))) +
      (cg : ℂ) * ζ ^ 2 * (q / (q0 : ℂ) - 1) =
      (u + (cg : ℂ) * ζ ^ 2) * X + (cg : ℂ) * ζ ^ 2 * (q / (q0 : ℂ) - 1 - X) +
      S.A4 * (S.w * (q - S.qs) / (1 - S.w * S.qs)) ^ 2 * (1 / (1 - S.w * q)) +
      S.g2 * (q ^ 2 - S.qs ^ 2 - 2 * S.qs * (q - S.qs)) +
      S.g3 * (q ^ 3 - S.qs ^ 3 - 3 * S.qs ^ 2 * (q - S.qs)) := by
    linear_combination e1
  rw [hT]
  have t1 : ‖(u + (cg : ℂ) * ζ ^ 2) * X‖ ≤ |C1| * ((9 / 2) * Mc + 1) * n ^ 3 := by
    rw [norm_mul]
    have := mul_le_mul hun hXn (norm_nonneg _) (by positivity)
    exact this.trans_eq (by ring)
  have t2 : ‖(cg : ℂ) * ζ ^ 2 * (q / (q0 : ℂ) - 1 - X)‖ ≤ cg * 3 * Mc * |C2| * n ^ 3 := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hcg]
    have := mul_le_mul_of_nonneg_left hYX (by positivity : 0 ≤ cg * n ^ 2)
    exact this.trans_eq (by ring)
  have k1 := norm_add_le ((u + (cg : ℂ) * ζ ^ 2) * X + (cg : ℂ) * ζ ^ 2 * (q / (q0 : ℂ) - 1 - X) +
      S.A4 * (S.w * (q - S.qs) / (1 - S.w * S.qs)) ^ 2 * (1 / (1 - S.w * q)) +
      S.g2 * (q ^ 2 - S.qs ^ 2 - 2 * S.qs * (q - S.qs)))
    (S.g3 * (q ^ 3 - S.qs ^ 3 - 3 * S.qs ^ 2 * (q - S.qs)))
  have k2 := norm_add_le ((u + (cg : ℂ) * ζ ^ 2) * X + (cg : ℂ) * ζ ^ 2 * (q / (q0 : ℂ) - 1 - X) +
      S.A4 * (S.w * (q - S.qs) / (1 - S.w * S.qs)) ^ 2 * (1 / (1 - S.w * q)))
    (S.g2 * (q ^ 2 - S.qs ^ 2 - 2 * S.qs * (q - S.qs)))
  have k3 := norm_add_le ((u + (cg : ℂ) * ζ ^ 2) * X + (cg : ℂ) * ζ ^ 2 * (q / (q0 : ℂ) - 1 - X))
    (S.A4 * (S.w * (q - S.qs) / (1 - S.w * S.qs)) ^ 2 * (1 / (1 - S.w * q)))
  have k4 := norm_add_le ((u + (cg : ℂ) * ζ ^ 2) * X) ((cg : ℂ) * ζ ^ 2 * (q / (q0 : ℂ) - 1 - X))
  have hn3 : 0 ≤ n ^ 3 := by positivity
  nlinarith only [k1, k2, k3, k4, t1, t2, hA4t, hg2t, hg3t, hn3]


/-- **The inversion cost `K = O(Δ)`** (`spinning_integer_liouville.tex`, after `eq:L-symbol-jet`;
the constant `K` of `spinnotes:L3a`, `sup_{|q|=3/2}|-Q + Δ h| ≤ K|ζ|²` with `Q = -Δ P_4`):
there are `δ > 0` and `K' ≥ 0`, independent of `Δ`, such that for `Re ζ ≥ 0`, `|ζ| ≤ δ`,
`|q| ≤ 3/2` and every `Δ ≥ 0`: `|Δ (P_4(q; ζ) - h_4(ζ))| ≤ K' Δ |ζ|²`. -/
theorem p4_tip_inversion_cost : ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ ζ : ℂ, 0 ≤ ζ.re → ‖ζ‖ ≤ δ →
    ∀ q : ℂ, ‖q‖ ≤ 3 / 2 → ∀ Δ : ℝ, 0 ≤ Δ →
      ‖(Δ : ℂ) * ((p4DataHat ζ).P q - (p4DataHat ζ).h)‖ ≤ K * Δ * ‖ζ‖ ^ 2 := by
  obtain ⟨δ, C, hδ, hC, h⟩ := p4_tip_jet
  have hcg := cg_pos.le
  have hq0 := q0_pos
  refine ⟨min δ 1, cg * (3 / 2 / q0 + 1) + C, lt_min hδ one_pos, by positivity, ?_⟩
  intro ζ hre hζ q hq Δ hΔ
  have hn1 : ‖ζ‖ ≤ 1 := hζ.trans (min_le_right _ _)
  obtain ⟨-, hqq⟩ := h ζ hre (hζ.trans (min_le_left _ _))
  obtain ⟨-, hj⟩ := hqq q hq
  have hn0 : 0 ≤ ‖ζ‖ := norm_nonneg _
  have hqb : ‖q / (q0 : ℂ) - 1‖ ≤ 3 / 2 / q0 + 1 := by
    have h1 := norm_sub_le (q / (q0 : ℂ)) 1
    rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg hq0.le] at h1
    have : ‖q‖ / q0 ≤ 3 / 2 / q0 := div_le_div_of_nonneg_right hq hq0.le
    linarith
  have h2 : ‖(cg : ℂ) * ζ ^ 2 * (q / (q0 : ℂ) - 1)‖ ≤ cg * ‖ζ‖ ^ 2 * (3 / 2 / q0 + 1) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hcg]
    exact mul_le_mul_of_nonneg_left hqb (by positivity)
  have h3 : ‖(p4DataHat ζ).P q - (p4DataHat ζ).h‖ ≤
      (cg * (3 / 2 / q0 + 1) + C) * ‖ζ‖ ^ 2 := by
    have h4 := norm_sub_le ((p4DataHat ζ).P q - (p4DataHat ζ).h + (cg : ℂ) * ζ ^ 2 * (q / (q0 : ℂ) - 1))
      ((cg : ℂ) * ζ ^ 2 * (q / (q0 : ℂ) - 1))
    rw [add_sub_cancel_right] at h4
    have h5 : C * ‖ζ‖ ^ 3 ≤ C * ‖ζ‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hC
      nlinarith [pow_nonneg hn0 2]
    nlinarith only [h4, h2, hj, h5]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ]
  calc Δ * ‖(p4DataHat ζ).P q - (p4DataHat ζ).h‖ ≤ Δ * ((cg * (3 / 2 / q0 + 1) + C) * ‖ζ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 hΔ
    _ = _ := by ring

/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.cg_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cg_pos

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.FStarHat_lip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FStarHat_lip

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.g1_bCothHat_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g1_bCothHat_jet

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p4_tip_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms p4_tip_jet

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p4_tip_inversion_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms p4_tip_inversion_cost

end FormalResearch.ModularBootstrap.Spin.SpinZ
