module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuTableBlocks

/-!
# `ctu:table`, part 2: `I₁(μ)`, `I₃(μ)` for `μ ∈ {1/2, 1, 2, 3}` (`ctu:piece4`)

For `A_μ(x) = 1 - e^{-4πμx}` and `μ = n/4`, `ℓ_μ = ellAmp A_μ` equals `(n/2) / (((a+b)^n - 1) q a b)`
(`a = √q`, `b = √(1+q)`, `e^{πx(t)} = a + b`), and for `n = 2, 4, 8, 12` this is the explicit block combination

* `μ = 1/2`: `½ q⁻² - ½ P`,  `μ = 1`: `½ q⁻² + ½ B₁ - P`,
* `μ = 2`: `½ q⁻² + ½ B₁ + B_{1/2} - 2P`,  `μ = 3`: `½ q⁻² + ½ B₁ + B_{1/4} + B_{3/4} - 3P`,

with `P = 1/(a³b)`, `B₁ = 1/(q(1+q))`, `B_λ = 1/(q(q+λ))`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Mixtures

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuTable

lemma exp_pi_xChart (t : ℝ) : Real.exp (π * xChart t) = √(qChart t) + √(1 + qChart t) := by
  have hq := qChart_pos t
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  have h : π * xChart t = Real.arsinh (√(qChart t)) := by
    unfold xChart; field_simp
  rw [h, Real.exp_arsinh, Real.sq_sqrt hq.le]

lemma ellAmp_exp {μ : ℝ} (t : ℝ) :
    ellAmp (fun x => 1 - Real.exp (-4 * π * μ * x)) t =
      4 * π * μ * Real.exp (-4 * π * μ * xChart t) / (1 - Real.exp (-4 * π * μ * xChart t)) *
        shiftDensity t := by
  unfold ellAmp
  have hd : ∀ x : ℝ, HasDerivAt (fun t => 1 - Real.exp (-4 * π * μ * t))
      (4 * π * μ * Real.exp (-4 * π * μ * x)) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => -4 * π * μ * t) (-4 * π * μ) x := by
      simpa using (hasDerivAt_id x).const_mul (-4 * π * μ)
    exact (h1.exp.const_sub 1).congr_deriv (by ring)
  rw [(hd _).deriv]

lemma ellAmp_nat {μ : ℝ} {n : ℕ} (hn : 0 < n) (hμ : 4 * μ = n) (t : ℝ) :
    ellAmp (fun x => 1 - Real.exp (-4 * π * μ * x)) t =
      (n / 2 : ℝ) / (((√(qChart t) + √(1 + qChart t)) ^ n - 1) *
        ((qChart t * √(qChart t)) * √(1 + qChart t))) := by
  have hμ0 : 0 < μ := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  rw [ellAmp_exp]
  have hqp := qChart_pos t
  have hs : 0 < √(qChart t) := Real.sqrt_pos.2 hqp
  have hs1 : 0 < √(1 + qChart t) := Real.sqrt_pos.2 (by linarith)
  have hE : Real.exp (-4 * π * μ * xChart t) = ((√(qChart t) + √(1 + qChart t)) ^ n)⁻¹ := by
    rw [← exp_pi_xChart, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    have : (n : ℝ) = 4 * μ := hμ.symm
    rw [this]; ring
  have hab : 1 < √(qChart t) + √(1 + qChart t) := by
    have : 1 ≤ √(1 + qChart t) := Real.one_le_sqrt.2 (by linarith)
    linarith
  have hpow : 1 < (√(qChart t) + √(1 + qChart t)) ^ n := one_lt_pow₀ hab hn.ne'
  rw [hE]
  unfold shiftDensity
  have hn' : (n : ℝ) = 4 * μ := hμ.symm
  rw [hn']
  generalize (√(qChart t) + √(1 + qChart t)) ^ n = X at *
  field_simp

lemma ab_param {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ^ 2 = 1 + a ^ 2) :
    ∃ s : ℝ, 0 < s ∧ a = (1 - s ^ 2) / (2 * s) ∧ b = (1 + s ^ 2) / (2 * s) := by
  have hba : a < b := by nlinarith
  refine ⟨b - a, by linarith, ?_, ?_⟩
  · have : (b - a) ≠ 0 := by linarith
    field_simp; nlinarith
  · have : (b - a) ≠ 0 := by linarith
    field_simp; linarith


lemma alg2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ^ 2 = 1 + a ^ 2) :
    (2 / 2 : ℝ) / (((a + b) ^ 2 - 1) * ((a ^ 2 * a) * b)) = 1 / 2 * (1 / (a ^ 2) ^ 2) - 1 / 2 * (1 / ((a ^ 2 * a) * b)) := by
  obtain ⟨s, hs, rfl, rfl⟩ := ab_param ha hb h
  have hs1 : 0 < 1 - s ^ 2 := by
    have : 0 < (1 - s ^ 2) / (2 * s) := ha
    have h2 : 0 < 2 * s := by positivity
    exact (div_pos_iff_of_pos_right h2).1 this
  have hsn : 1 - s ^ 2 ≠ 0 := by
    have h1 : s ^ 2 < 1 := by linarith
    have h2 : s ^ 2 < 1 := by
      calc s ^ 2 = (s ^ 2) ^ 1 := by ring
        _ < 1 := pow_lt_one₀ (by positivity) h1 (by norm_num)
    linarith
  have hab : (1 - s ^ 2) / (2 * s) + (1 + s ^ 2) / (2 * s) = 1 / s := by field_simp; ring
  rw [hab]
  have h3 : 1 + s ^ 2 ≠ 0 := by positivity
  have h4 : 1 - s ^ 2 ≠ 0 := hs1.ne'
  have h5 : s ≠ 0 := hs.ne'
  field_simp
  ring

lemma alg4 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ^ 2 = 1 + a ^ 2) :
    (4 / 2 : ℝ) / (((a + b) ^ 4 - 1) * ((a ^ 2 * a) * b)) = 1 / 2 * (1 / (a ^ 2) ^ 2) + 1 / 2 * (1 / (a ^ 2 * (1 + a ^ 2))) - 1 / ((a ^ 2 * a) * b) := by
  obtain ⟨s, hs, rfl, rfl⟩ := ab_param ha hb h
  have hs1 : 0 < 1 - s ^ 2 := by
    have : 0 < (1 - s ^ 2) / (2 * s) := ha
    have h2 : 0 < 2 * s := by positivity
    exact (div_pos_iff_of_pos_right h2).1 this
  have hsn : 1 - s ^ 4 ≠ 0 := by
    have h1 : s ^ 2 < 1 := by linarith
    have h2 : s ^ 4 < 1 := by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ < 1 := pow_lt_one₀ (by positivity) h1 (by norm_num)
    linarith
  have hab : (1 - s ^ 2) / (2 * s) + (1 + s ^ 2) / (2 * s) = 1 / s := by field_simp; ring
  rw [hab]
  have h3 : 1 + s ^ 2 ≠ 0 := by positivity
  have h4 : 1 - s ^ 2 ≠ 0 := hs1.ne'
  have h5 : s ≠ 0 := hs.ne'
  field_simp
  ring

lemma alg8 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ^ 2 = 1 + a ^ 2) :
    (8 / 2 : ℝ) / (((a + b) ^ 8 - 1) * ((a ^ 2 * a) * b)) = 1 / 2 * (1 / (a ^ 2) ^ 2) + 1 / 2 * (1 / (a ^ 2 * (1 + a ^ 2))) +
        1 / (a ^ 2 * (a ^ 2 + 1 / 2)) - 2 * (1 / ((a ^ 2 * a) * b)) := by
  obtain ⟨s, hs, rfl, rfl⟩ := ab_param ha hb h
  have hs1 : 0 < 1 - s ^ 2 := by
    have : 0 < (1 - s ^ 2) / (2 * s) := ha
    have h2 : 0 < 2 * s := by positivity
    exact (div_pos_iff_of_pos_right h2).1 this
  have hsn : 1 - s ^ 8 ≠ 0 := by
    have h1 : s ^ 2 < 1 := by linarith
    have h2 : s ^ 8 < 1 := by
      calc s ^ 8 = (s ^ 2) ^ 4 := by ring
        _ < 1 := pow_lt_one₀ (by positivity) h1 (by norm_num)
    linarith
  have hab : (1 - s ^ 2) / (2 * s) + (1 + s ^ 2) / (2 * s) = 1 / s := by field_simp; ring
  rw [hab]
  have h3 : 1 + s ^ 2 ≠ 0 := by positivity
  have h4 : 1 - s ^ 2 ≠ 0 := hs1.ne'
  have h5 : s ≠ 0 := hs.ne'
  field_simp
  ring

lemma alg12 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ^ 2 = 1 + a ^ 2) :
    (12 / 2 : ℝ) / (((a + b) ^ 12 - 1) * ((a ^ 2 * a) * b)) = 1 / 2 * (1 / (a ^ 2) ^ 2) + 1 / 2 * (1 / (a ^ 2 * (1 + a ^ 2))) +
        1 / (a ^ 2 * (a ^ 2 + 1 / 4)) + 1 / (a ^ 2 * (a ^ 2 + 3 / 4)) - 3 * (1 / ((a ^ 2 * a) * b)) := by
  obtain ⟨s, hs, rfl, rfl⟩ := ab_param ha hb h
  have hs1 : 0 < 1 - s ^ 2 := by
    have : 0 < (1 - s ^ 2) / (2 * s) := ha
    have h2 : 0 < 2 * s := by positivity
    exact (div_pos_iff_of_pos_right h2).1 this
  have hsn : 1 - s ^ 12 ≠ 0 := by
    have h1 : s ^ 2 < 1 := by linarith
    have h2 : s ^ 12 < 1 := by
      calc s ^ 12 = (s ^ 2) ^ 6 := by ring
        _ < 1 := pow_lt_one₀ (by positivity) h1 (by norm_num)
    linarith
  have hab : (1 - s ^ 2) / (2 * s) + (1 + s ^ 2) / (2 * s) = 1 / s := by field_simp; ring
  rw [hab]
  have h3 : 1 + s ^ 2 ≠ 0 := by positivity
  have h4 : 1 - s ^ 2 ≠ 0 := hs1.ne'
  have h5 : s ≠ 0 := hs.ne'
  field_simp
  ring

lemma ab_t (t : ℝ) : 0 < √(qChart t) ∧ 0 < √(1 + qChart t) ∧
    √(1 + qChart t) ^ 2 = 1 + √(qChart t) ^ 2 ∧ qChart t = √(qChart t) ^ 2 := by
  have hqp := qChart_pos t
  have e : √(qChart t) ^ 2 = qChart t := Real.sq_sqrt hqp.le
  refine ⟨Real.sqrt_pos.2 hqp, Real.sqrt_pos.2 (by linarith), ?_, e.symm⟩
  rw [e]; exact Real.sq_sqrt (by linarith)

/-- `ℓ_{1/2} = ½ q⁻² - ½ P`. -/
lemma ell_half (t : ℝ) :
    ellAmp (fun x => 1 - Real.exp (-4 * π * (1 / 2) * x)) t = 1 / 2 * bl2 t - 1 / 2 * blRad t := by
  rw [ellAmp_nat (n := 2) (by norm_num) (by norm_num)]
  obtain ⟨ha, hb, h, hq⟩ := ab_t t
  have key := alg2 ha hb h
  unfold bl2 blRad
  generalize √(qChart t) = a at *
  generalize √(1 + qChart t) = b at *
  rw [hq]
  simpa using key

/-- `ℓ_1 = ½ q⁻² + ½ B₁ - P`. -/
lemma ell_one (t : ℝ) :
    ellAmp (fun x => 1 - Real.exp (-4 * π * 1 * x)) t = 1 / 2 * bl2 t + 1 / 2 * bl1 t - blRad t := by
  rw [ellAmp_nat (n := 4) (by norm_num) (by norm_num)]
  obtain ⟨ha, hb, h, hq⟩ := ab_t t
  have key := alg4 ha hb h
  unfold bl2 bl1 blRad
  generalize √(qChart t) = a at *
  generalize √(1 + qChart t) = b at *
  rw [hq]
  simpa using key

/-- `ℓ_2 = ½ q⁻² + ½ B₁ + B_{1/2} - 2P`. -/
lemma ell_two (t : ℝ) :
    ellAmp (fun x => 1 - Real.exp (-4 * π * 2 * x)) t =
      1 / 2 * bl2 t + 1 / 2 * bl1 t + blLam (1 / 2) t - 2 * blRad t := by
  rw [ellAmp_nat (n := 8) (by norm_num) (by norm_num)]
  obtain ⟨ha, hb, h, hq⟩ := ab_t t
  have key := alg8 ha hb h
  unfold bl2 bl1 blLam blRad
  generalize √(qChart t) = a at *
  generalize √(1 + qChart t) = b at *
  rw [hq]
  simpa using key

/-- `ℓ_3 = ½ q⁻² + ½ B₁ + B_{1/4} + B_{3/4} - 3P`. -/
lemma ell_three (t : ℝ) :
    ellAmp (fun x => 1 - Real.exp (-4 * π * 3 * x)) t =
      1 / 2 * bl2 t + 1 / 2 * bl1 t + blLam (1 / 4) t + blLam (3 / 4) t - 3 * blRad t := by
  rw [ellAmp_nat (n := 12) (by norm_num) (by norm_num)]
  obtain ⟨ha, hb, h, hq⟩ := ab_t t
  have key := alg12 ha hb h
  unfold bl2 bl1 blLam blRad
  generalize √(qChart t) = a at *
  generalize √(1 + qChart t) = b at *
  rw [hq]
  simpa using key

/-! ### The `Good` values -/

lemma good_blLam_half : Good (blLam (1 / 2)) (2 * √3 * π / 9)
    ((1 / 2 - 2 * √3 * π / 9) / (1 - (1 / 2) ^ 2)) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h := good_blLam (l := 1 / 2) (κ := (√3)⁻¹) (C := 4 * √3 / 3) (by norm_num) (by norm_num)
    (by field_simp; nlinarith [h3]) (by field_simp; nlinarith [h3])
  rw [Real.arctan_inv_sqrt_three] at h
  have e : 4 * √3 / 3 * (π / 6) = 2 * √3 * π / 9 := by ring
  rwa [e] at h

/-- `M_{1/4} = ∫₀^∞ dt/(q(q+1/4))`. -/
noncomputable def M14 : ℝ := 8 / √15 * Real.arctan (√15 / 5)
/-- `M_{3/4} = ∫₀^∞ dt/(q(q+3/4))`. -/
noncomputable def M34 : ℝ := 8 * √7 / 7 * Real.arctan (√7)⁻¹

lemma good_blLam_14 : Good (blLam (1 / 4)) M14 ((1 / 4 - M14) / (1 - (1 / 4) ^ 2)) := by
  have h15 : √15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h150 : (0 : ℝ) < √15 := Real.sqrt_pos.2 (by norm_num)
  exact good_blLam (l := 1 / 4) (κ := √15 / 5) (C := 8 / √15) (by norm_num) (by norm_num)
    (by field_simp; nlinarith [h15]) (by field_simp; nlinarith [h15])

lemma good_blLam_34 : Good (blLam (3 / 4)) M34 ((3 / 4 - M34) / (1 - (3 / 4) ^ 2)) := by
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h70 : (0 : ℝ) < √7 := Real.sqrt_pos.2 (by norm_num)
  exact good_blLam (l := 3 / 4) (κ := (√7)⁻¹) (C := 8 * √7 / 7) (by norm_num) (by norm_num)
    (by field_simp; nlinarith [h7]) (by field_simp; nlinarith [h7])

lemma Good.congr_val {f : ℝ → ℝ} {a b a' b' : ℝ} (h : Good f a b) (ha : a = a') (hb : b = b') :
    Good f a' b' := by subst ha hb; exact h

/-- Real amplitude factor `A_μ(x) = 1 - e^{-4πμx}`. -/
noncomputable abbrev Aexp (μ : ℝ) : ℝ → ℝ := fun x => 1 - Real.exp (-4 * π * μ * x)

lemma good_ell_half : Good (ellAmp (Aexp (1 / 2))) (π / 4 - √2 / 2 * Real.arsinh 1)
    (-(π / 4) + 1 / 8 + 5 * √2 / 16 * Real.arsinh 1) := by
  have h := (good_bl2.smul (1 / 2)).sub (good_blRad.smul (1 / 2))
  refine Good.congr_val (Good.congr h (fun t => ?_)) ?_ ?_
  · exact (ell_half t).symm
  · ring
  · ring

lemma good_ell_one : Good (ellAmp (Aexp 1)) (π / 4 + 1 / 2 - √2 * Real.arsinh 1)
    (-(π / 4) - 1 / 12 + 5 * √2 / 8 * Real.arsinh 1) := by
  have h := ((good_bl2.smul (1 / 2)).add (good_bl1.smul (1 / 2))).sub good_blRad
  refine Good.congr_val (Good.congr h (fun t => ?_)) ?_ ?_
  · exact (ell_one t).symm
  · ring
  · ring

lemma good_ell_two : Good (ellAmp (Aexp 2))
    (π / 4 + 1 / 2 + 2 * √3 * π / 9 - 2 * √2 * Real.arsinh 1)
    (5 / 6 - π / 4 - 8 * √3 * π / 27 + 5 * √2 / 4 * Real.arsinh 1) := by
  have h := (((good_bl2.smul (1 / 2)).add (good_bl1.smul (1 / 2))).add good_blLam_half).sub
    (good_blRad.smul 2)
  refine Good.congr_val (Good.congr h (fun t => ?_)) ?_ ?_
  · exact (ell_two t).symm
  · ring
  · ring

lemma good_ell_three : Good (ellAmp (Aexp 3))
    (π / 4 + 1 / 2 + M14 + M34 - 3 * √2 * Real.arsinh 1)
    (-(π / 4) + 5 / 12 + (1 / 4 - M14) / (1 - (1 / 4) ^ 2) + (3 / 4 - M34) / (1 - (3 / 4) ^ 2) +
      15 * √2 / 8 * Real.arsinh 1) := by
  have h := ((((good_bl2.smul (1 / 2)).add (good_bl1.smul (1 / 2))).add good_blLam_14).add
    good_blLam_34).sub (good_blRad.smul 3)
  refine Good.congr_val (Good.congr h (fun t => ?_)) ?_ ?_
  · exact (ell_three t).symm
  · ring
  · ring

/-! ### `I₁`, `I₃` of the descendant factors -/

lemma I1Amp_half : I1Amp (Aexp (1 / 2)) = π / 4 - √2 / 2 * Real.arsinh 1 := good_ell_half.2.1
lemma I3Amp_half : I3Amp (Aexp (1 / 2)) = -(π / 4) + 1 / 8 + 5 * √2 / 16 * Real.arsinh 1 :=
  good_ell_half.2.2.2
lemma I1Amp_one' : I1Amp (Aexp 1) = π / 4 + 1 / 2 - √2 * Real.arsinh 1 := good_ell_one.2.1
lemma I3Amp_one' : I3Amp (Aexp 1) = -(π / 4) - 1 / 12 + 5 * √2 / 8 * Real.arsinh 1 :=
  good_ell_one.2.2.2
lemma I1Amp_two : I1Amp (Aexp 2) = π / 4 + 1 / 2 + 2 * √3 * π / 9 - 2 * √2 * Real.arsinh 1 :=
  good_ell_two.2.1
lemma I3Amp_two : I3Amp (Aexp 2) =
    5 / 6 - π / 4 - 8 * √3 * π / 27 + 5 * √2 / 4 * Real.arsinh 1 := good_ell_two.2.2.2
lemma I1Amp_three : I1Amp (Aexp 3) = π / 4 + 1 / 2 + M14 + M34 - 3 * √2 * Real.arsinh 1 :=
  good_ell_three.2.1
lemma I3Amp_three : I3Amp (Aexp 3) =
    -(π / 4) + 5 / 12 + (1 / 4 - M14) / (1 - (1 / 4) ^ 2) + (3 / 4 - M34) / (1 - (3 / 4) ^ 2) +
      15 * √2 / 8 * Real.arsinh 1 := good_ell_three.2.2.2


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.I1Amp_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms I1Amp_half

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.I3Amp_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms I3Amp_half

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.I1Amp_one'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms I1Amp_one'

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.I3Amp_one'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms I3Amp_one'

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.I1Amp_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms I1Amp_two

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.I3Amp_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms I3Amp_two

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.I1Amp_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms I1Amp_three

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.I3Amp_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms I3Amp_three

end FormalResearch.ModularBootstrap.FiveTerm.CtuTable
