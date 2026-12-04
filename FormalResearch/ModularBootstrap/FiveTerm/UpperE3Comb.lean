module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Inst
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCombData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9Hat
public import FormalResearch.ModularBootstrap.FiveTerm.OuterDeltaPhiBdry

/-!
# The comb remainder and the conjugated Hankel representation, packaged for `E3` (`cts:SDV-upper`)

From `E1`, `E2` (through `upperCfu_comb_data`, `h0Vir_edgeHankelHyp_of_e1`, `upperCfu_hankel_of_edgeHyp`): over the `UniformEst`
shell, for large `c'`, one comb remainder `F` with `CombData C F` (the `E2` bounds on `λ ≤ 1`, holomorphy, Hermitian symmetry),
`Re F = 0` on the edge, and the conjugated Hankel representation of `-ĥ_0 e^{c'L}` through the same `F`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Comb

lemma lam_eq (c : ℝ) (hc : 0 < c) : lam c = kTip ^ (-(2 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) := by
  unfold lam lambdaComb
  exact Real.mul_rpow kTip_pos.le hc.le

lemma lam_le_one {c : ℝ} (hc : 1 / kTip ≤ c) : lam c ≤ 1 := by
  have hk := kTip_pos
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have h1 : 1 ≤ kTip * c := by
    have := mul_le_mul_of_nonneg_left hc hk.le
    rwa [mul_one_div_cancel hk.ne'] at this
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)

/-- `CombData 1 F` from the `E2` bounds once `C λ ≤ 1`. -/
lemma combData_of_small {C c : ℝ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (bandUpper (1 / 8)))
    (hb : ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
      ‖F b‖ ≤ C * lam c ∧ ‖deriv F b‖ ≤ C * lam c ∧ ‖deriv (deriv F) b‖ ≤ C * lam c)
    (hherm : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → F (-starRingEnd ℂ b) = starRingEnd ℂ (F b))
    (hsmall : C * lam c ≤ 1) : CombData 1 F :=
  ⟨hF, fun b hbb => ⟨(hb b hbb).1.trans hsmall, (hb b hbb).2.1.trans hsmall, (hb b hbb).2.2.trans hsmall⟩, hherm⟩

theorem e3_comb_rep (h₁ : E1) (h₂ : E2) :
    UniformEst fun _ C P c d =>
      let δ := delta P.toCutoffParams c
      1 < c ∧ 0 < δ ∧ δ < 1 / 10 ∧ lam c ≤ 1 ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (bandUpper (1 / 8)) ∧
        (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
          ‖F b‖ ≤ C * lam c ∧ ‖deriv F b‖ ≤ C * lam c ∧ ‖deriv (deriv F) b‖ ≤ C * lam c) ∧
        (∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) ∧
        (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) ∧
        ∀ x : ℝ, 0 < x →
          ((-hhatProf P c d x * Real.exp (c * Lfun x) : ℝ) : ℂ) =
            (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
              ∫ v : ℝ, starRingEnd ℂ (upperAmp δ F (4 * π * c * x / 3) ((v : ℂ) + Complex.I / 2)) *
                Complex.exp (Complex.I * ((c * phiDual v x : ℝ) : ℂ)) := by
  obtain ⟨r₁, hr₁, h₁'⟩ := h0Vir_edgeHankelHyp_of_e1 h₁
  obtain ⟨r₂, hr₂, h₂'⟩ := upperCfu_comb_data h₁ h₂
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun rs hrs hsr => ?_⟩
  obtain ⟨R₁, hR₁, h₁'⟩ := h₁' rs hrs (hsr.trans (min_le_left _ _))
  obtain ⟨R₂, hR₂, h₂'⟩ := h₂' rs hrs (hsr.trans (min_le_right _ _))
  let R : ParamRange :=
    ⟨min R₁.ν0max R₂.ν0max, fun ν => max (R₁.Kmin ν) (R₂.Kmin ν),
      max R₁.CIlin R₂.CIlin, max R₁.n0min R₂.n0min⟩
  refine ⟨R, lt_min hR₁ hR₂, fun P₀ hP₀ => ?_⟩
  have hP₁ : R₁.ok0 P₀ := ⟨hP₀.1.trans (min_le_left _ _), (le_max_left _ _).trans hP₀.2⟩
  have hP₂ : R₂.ok0 P₀ := ⟨hP₀.1.trans (min_le_right _ _), (le_max_right _ _).trans hP₀.2⟩
  obtain ⟨_, _, h₁'⟩ := h₁' P₀ hP₁
  obtain ⟨C, hC, h₂'⟩ := h₂' P₀ hP₂
  refine ⟨C, hC, fun P hP hPR D hD => ?_⟩
  have hPR₁ : R₁.ok P :=
    ⟨hP ▸ hP₁, (add_le_add le_rfl (le_max_left _ _)).trans hPR.2.1,
      (le_max_left _ _).trans hPR.2.2⟩
  have hPR₂ : R₂.ok P :=
    ⟨hP ▸ hP₂, (add_le_add le_rfl (le_max_right _ _)).trans hPR.2.1,
      (le_max_right _ _).trans hPR.2.2⟩
  obtain ⟨c₁, h₁'⟩ := h₁' P hP hPR₁ D hD
  obtain ⟨c₂, h₂'⟩ := h₂' P hP hPR₂ D hD
  refine ⟨max (max c₁ c₂) (max 2 (1 / kTip)), fun c hc d hd => ?_⟩
  have hc₁ : c₁ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc₂ : c₂ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc3 : 2 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc4 : 1 / kTip ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  obtain ⟨hcpos, hδ, hδ10, hSD⟩ := h₁' c hc₁ d hd
  obtain ⟨-, -, -, F, hF, hF0, hB, hFb, hFre, hFherm⟩ := h₂' c hc₂ d hd
  have hδ4 := hδ10.trans (by norm_num : (1 : ℝ) / 10 < 1 / 4)
  have hlam := lam_le_one hc4
  have hlam0 : 0 ≤ lam c := by
    unfold lam lambdaComb; exact Real.rpow_nonneg (mul_nonneg kTip_pos.le hcpos.le) _
  refine ⟨by linarith, hδ, hδ10, hlam, F, hF, hFb, hFherm, hFre, fun x hx => ?_⟩
  · exact upperCfu_hankel_of_edgeHyp hcpos hx (by positivity) hδ hδ4 hSD hB

/-! ### General-weight comb remainder and order-`p` conjugated Hankel representation -/

open FormalResearch.ModularBootstrap.Upper.Hankel

private lemma exp_neg_I_pi_div_two_mul_nat (p : ℕ) :
    Complex.exp (-(Complex.I * (π : ℂ) * (p : ℂ) / 2)) = (-Complex.I) ^ p := by
  have h1 : Complex.exp (-(Complex.I * (π : ℂ) / 2)) = -Complex.I := by
    have : -(Complex.I * (π : ℂ) / 2) = -(((π / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have h2 : -(Complex.I * (π : ℂ) * (p : ℂ) / 2) = (p : ℂ) * (-(Complex.I * (π : ℂ) / 2)) := by ring
  rw [h2, Complex.exp_nat_mul, h1]

private lemma upperCfu_half_prefactor' {k : ℝ} (hk : 0 < k) {b : ℂ} (hb : 0 < b.im) :
    (2 / ((π : ℂ) * ((k : ℂ) * b))) ^ (1 / 2 : ℂ) * b =
      (Real.sqrt (2 / (π * k)) : ℝ) * b ^ (1 / 2 : ℂ) := by
  have hr : 0 < 2 / (π * k) := by positivity
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  have he : 2 / ((π : ℂ) * ((k : ℂ) * b)) = ((2 / (π * k) : ℝ) : ℂ) * b⁻¹ := by
    push_cast; field_simp
  have hpower : (b ^ (1 / 2 : ℂ)) ^ 2 = b := by
    simpa only [one_div] using Complex.cpow_ofNat_inv_pow b 2
  rw [he, Complex.mul_cpow (by
    rw [Complex.arg_ofReal_of_nonneg hr.le, zero_add]
    exact Complex.arg_mem_Ioc _), Complex.inv_cpow _ _ (arg_ne_pi_of_im_pos hb),
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hr.le,
    ← Real.sqrt_eq_rpow]
  have hpow_ne : b ^ (1 / 2 : ℂ) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hb'
  have hcancel : (b ^ (1 / 2 : ℂ))⁻¹ * b = b ^ (1 / 2 : ℂ) := by
    nth_rewrite 2 [← hpower]
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
  rw [mul_assoc, ← show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, hcancel]

/-- `BDOf D (-b̄) = conj (BDOf D b)` on `|Im b| < 7/8` under the physical-width bound. -/
lemma bdOf_neg_conj (D : UpperDatum) {P : UpperParams} {c d : ℝ} (hc : 0 < c)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrimeOf D P c k| ≤ 1 / 8) {b : ℂ} (hb : |b.im| < 7 / 8) :
    BDOf D P c d (-starRingEnd ℂ b) = starRingEnd ℂ (BDOf D P c d b) := by
  have hP := (UpperE5.bdOf_pair_hasProdLocallyUniformlyOn D hc hw).hasProd (x := b) hb
  have h := hP.map (starRingEnd ℂ) Complex.continuous_conj
  have e : (starRingEnd ℂ ∘ fun j : ℕ =>
        pairT (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
          (epsPrimeOf D P c (j + 2)) b) =
      fun j : ℕ => pairT (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
        (epsPrimeOf D P c (j + 2)) (-starRingEnd ℂ b) := by
    funext j; simp [Function.comp, pairT_neg_conj]
  rw [e] at h
  unfold BDOf
  rw [map_mul, h.tprod_eq, hP.tprod_eq, blaschkeT_ofReal_neg_conj]

/-- Hermitian symmetry `Φ̃(-b̄) = conj Φ̃(b)` of the general-weight comb remainder on `|Im b - 1/2| < 1/8`. -/
lemma PhitOf_neg_conj (D : UpperDatum) {P : UpperParams} {c d : ℝ} (hc : 0 < c)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrimeOf D P c k| ≤ 1 / 8) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L {b : ℂ | |b.im - 1 / 2| < 1 / 8})
    (hexp : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → Complex.exp (L b) = BDOf D P c d b)
    (hL0 : L (Complex.I / 2) = π * Complex.I) (δ : ℝ) {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8) :
    (L (-starRingEnd ℂ b) - (c : ℂ) * Phi0 (-starRingEnd ℂ b) - D.DeltaPhi δ (-starRingEnd ℂ b) -
        (π * Complex.I - (3 / 2 : ℂ) * phiY xiStar (-starRingEnd ℂ b))) =
      starRingEnd ℂ (L b - (c : ℂ) * Phi0 b - D.DeltaPhi δ b - (π * Complex.I - (3 / 2 : ℂ) * phiY xiStar b)) := by
  have hbd : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → BDOf D P c d (-starRingEnd ℂ b) = starRingEnd ℂ (BDOf D P c d b) := by
    intro b hb
    refine bdOf_neg_conj D hc hw ?_
    have := abs_lt.mp hb
    rw [abs_lt]; constructor <;> linarith [this.1, this.2]
  rw [log_neg_conj hL hexp hbd hL0 hb, Phi0_neg_conj, DeltaPhiOf_neg_conj, phiY_neg_conj]
  simp only [map_sub, map_mul, map_ofNat, map_div₀, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Order-`(w - 1)` conjugated Hankel representation of `-ĥ_0^{(D)}(x) e^{c' L(x)}`
(`ctu:upper-transfer`, `fw:e1.2a`, `cts:regI-vdC`). -/
theorem upperCfu_hankel_of_edgeHypOf (D : UpperDatum) {P : UpperParams} {c d x a C : ℝ}
    (hc : 0 < c) (hx : 0 < x) (ha : 0 < a)
    (hδ₀ : 0 < delta P.toCutoffParams c) (hδ₁ : delta P.toCutoffParams c < 1 / 4)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrimeOf D P c k| ≤ 1 / 8)
    (hSD : EdgeHankelHyp (h0Of D P c d) a C)
    {F : ℂ → ℂ}
    (hB : ∀ b ∈ bandUpper (1 / 8), BDOf D P c d b = -Complex.exp
      ((c : ℂ) * Phi0 b + D.DeltaPhi (delta P.toCutoffParams c) b - (3 / 2 : ℂ) * phiY xiStar b + F b)) :
    let k := 4 * π * c * x / 3
    let δ := delta P.toCutoffParams c
    ((-hhatProfOf D P c d x * Real.exp (c * Lfun x) : ℝ) : ℂ) =
      ((Real.sqrt (2 * c / (3 * x)) / x ^ (D.prob.w - 1) : ℝ) : ℂ) *
        Complex.exp ((π : ℂ) * Complex.I / 4) *
        ∫ v : ℝ, starRingEnd ℂ (upperAmpOf D δ F k ((v : ℂ) + Complex.I / 2)) *
          Complex.exp (Complex.I * ((c * phiDual v x : ℝ) : ℂ)) := by
  intro k δ
  set p : ℕ := D.prob.w - 1 with hp
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨-, -, -, hlink⟩ := UpperE9.hhatOf_facts D hc ha hδ₀ hδ₁ hw hSD
  have hhat : (hhatProfOf D P c d x : ℂ) = edgeHankelP p c (h0Of D P c d) (c * x ^ 2 / 3) :=
    hlink x hx
  let S (v : ℝ) : ℂ := upperAmpOf D δ F k ((v : ℂ) + Complex.I / 2)
  let phase (v : ℝ) : ℂ := (c : ℂ) * (Phi0 ((v : ℂ) + Complex.I / 2) +
    Complex.I * ((4 * π / 3 * x * v : ℝ) : ℂ))
  let pref : ℝ := Real.sqrt (2 / (π * k)) / x ^ p
  let e0 : ℂ := Complex.exp (-(c * Lfun x : ℝ) - (π : ℂ) * Complex.I / 4)
  have hpref : (2 * π * c / 3 : ℝ) * pref = Real.sqrt (2 * c / (3 * x)) / x ^ p := by
    have hL : 0 ≤ (2 * π * c / 3 : ℝ) * Real.sqrt (2 / (π * k)) := by positivity
    have hR : 0 ≤ Real.sqrt (2 * c / (3 * x)) := Real.sqrt_nonneg _
    have hsq : ((2 * π * c / 3 : ℝ) * Real.sqrt (2 / (π * k))) ^ 2 = (Real.sqrt (2 * c / (3 * x))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      dsimp [k]; field_simp [Real.pi_ne_zero, hc.ne', hx.ne']; ring
    have hbase : (2 * π * c / 3 : ℝ) * Real.sqrt (2 / (π * k)) = Real.sqrt (2 * c / (3 * x)) := by
      nlinarith only [hsq, hL, hR]
    dsimp [pref]; rw [← mul_div_assoc, hbase]
  have hintegrand (v : ℝ) :
      edgeIntegrandP p c (h0Of D P c d) x v =
        -((pref : ℂ) * e0) * (S v * Complex.exp (phase v)) := by
    set b : ℂ := (v : ℂ) + Complex.I / 2 with hbdef
    have hb : 0 < b.im := by simp [hbdef]
    have hkb : 0 < ((k : ℂ) * b).im := by
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using mul_pos hk hb
    have hpf := upperCfu_half_prefactor' hk hb
    have harg : Complex.I * (((k : ℂ) * b) - (π : ℂ) * (p : ℂ) / 2 - (π : ℂ) / 4) =
        -(Complex.I * (π : ℂ) * (p : ℂ) / 2) + (-(c * Lfun x : ℝ) - (π : ℂ) * Complex.I / 4) +
        (c : ℂ) * (Complex.I * ((4 * π / 3 * x * v : ℝ) : ℂ)) := by
      dsimp [hbdef, k, Lfun]; push_cast
      linear_combination (2 * (π : ℂ) * (c : ℂ) * (x : ℂ) / 3) * Complex.I_mul_I
    have hh : (b / (x : ℂ)) ^ p * hankelOrd p ((k : ℂ) * b) * b =
        (pref : ℂ) * (-Complex.I * b) ^ p * b ^ (1 / 2 : ℂ) * e0 *
        Complex.exp ((c : ℂ) * (Complex.I * ((4 * π / 3 * x * v : ℝ) : ℂ))) *
        ampF4Ord p k b := by
      rw [hankelOrd_expansion p hkb, harg, Complex.exp_add, Complex.exp_add,
        exp_neg_I_pi_div_two_mul_nat p]
      have hpow_eq : (b / (x : ℂ)) ^ p * (-Complex.I) ^ p =
          ((x ^ p : ℝ) : ℂ)⁻¹ * (-Complex.I * b) ^ p := by
        rw [div_pow, div_eq_mul_inv, mul_right_comm, ← mul_pow, ← Complex.ofReal_pow, mul_comm]
        congr 2; ring
      have hpref_c : (pref : ℂ) = ((Real.sqrt (2 / (π * k)) : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ)⁻¹ := by
        dsimp [pref]; push_cast; rw [div_eq_mul_inv]
      calc (b / (x : ℂ)) ^ p * ((2 / ((π : ℂ) * ((k : ℂ) * b))) ^ (1 / 2 : ℂ) *
              ((-Complex.I) ^ p * e0 * Complex.exp ((c : ℂ) * (Complex.I * ((4 * π / 3 * x * v : ℝ) : ℂ)))) *
              (1 + hankelEpsOrd p ((k : ℂ) * b))) * b
          = ((b / (x : ℂ)) ^ p * (-Complex.I) ^ p) * ((2 / ((π : ℂ) * ((k : ℂ) * b))) ^ (1 / 2 : ℂ) * b) *
              e0 * Complex.exp ((c : ℂ) * (Complex.I * ((4 * π / 3 * x * v : ℝ) : ℂ))) *
              ampF4Ord p k b := by dsimp only [e0, ampF4Ord]; ring
        _ = (((x ^ p : ℝ) : ℂ)⁻¹ * (-Complex.I * b) ^ p) *
              (((Real.sqrt (2 / (π * k)) : ℝ) : ℂ) * b ^ (1 / 2 : ℂ)) *
              e0 * Complex.exp ((c : ℂ) * (Complex.I * ((4 * π / 3 * x * v : ℝ) : ℂ))) *
              ampF4Ord p k b := by rw [hpow_eq, hpf]
        _ = _ := by rw [hpref_c]; ring
    unfold edgeIntegrandP
    have hbe : b ∈ bandUpper (1 / 8) := by change |b.im - 1 / 2| < 1 / 8; simp [hbdef]
    calc h0Of D P c d b * (b / (x : ℂ)) ^ p * hankelOrd p ((k : ℂ) * b) * b
        = h0Of D P c d b * ((b / (x : ℂ)) ^ p * hankelOrd p ((k : ℂ) * b) * b) := by ring
      _ = (D.EeExt δ b * BDOf D P c d b) *
            ((pref : ℂ) * (-Complex.I * b) ^ p * b ^ (1 / 2 : ℂ) * e0 *
              Complex.exp ((c : ℂ) * (Complex.I * ((4 * π / 3 * x * v : ℝ) : ℂ))) *
              ampF4Ord p k b) := by rw [hh]; rfl
      _ = (D.EeExt δ b * (-Complex.exp ((c : ℂ) * Phi0 b + D.DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b))) *
            ((pref : ℂ) * (-Complex.I * b) ^ p * b ^ (1 / 2 : ℂ) * e0 *
              Complex.exp ((c : ℂ) * (Complex.I * ((4 * π / 3 * x * v : ℝ) : ℂ))) *
              ampF4Ord p k b) := by rw [hB b hbe]
      _ = -((pref : ℂ) * e0) * (S v * Complex.exp (phase v)) := by
            dsimp only [S, phase, upperAmpOf]
            have hexp :
                Complex.exp ((c : ℂ) * Phi0 b + D.DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b) =
                Complex.exp ((c : ℂ) * Phi0 b) *
                  Complex.exp (D.DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b) := by
              rw [← Complex.exp_add]; congr 1; ring
            rw [← hbdef, hexp]
            simp only [mul_add, Complex.exp_add]
            ring
  have hH := edge_hankel_representation_P ha hSD p hc hx
  rw [← hhat] at hH
  unfold edgeIntegralP at hH
  simp_rw [hintegrand, integral_const_mul] at hH
  have hphase (v : ℝ) : starRingEnd ℂ (phase v) = Complex.I * ((c * phiDual v x : ℝ) : ℂ) := by
    dsimp [phase]
    rw [map_mul, Complex.conj_ofReal, upperCfu_conj_phase]
    push_cast; ring
  have hconj := congrArg (starRingEnd ℂ) hH
  simp only [map_mul, Complex.conj_ofReal, map_div₀, map_neg, map_ofNat,
    ← integral_conj, ← Complex.exp_conj] at hconj
  simp only [hphase] at hconj
  have hreal : (2 * π * c / 3 : ℂ) * (pref : ℂ) = ((Real.sqrt (2 * c / (3 * x)) / x ^ p : ℝ) : ℂ) := by
    exact_mod_cast hpref
  have he0 : starRingEnd ℂ e0 = Complex.exp (-(c * Lfun x : ℝ)) * Complex.exp ((π : ℂ) * Complex.I / 4) := by
    dsimp [e0]
    rw [← Complex.exp_conj, map_sub, map_neg, Complex.conj_ofReal, map_div₀, map_mul,
      Complex.conj_ofReal, Complex.conj_I, map_ofNat, mul_neg, neg_div, sub_neg_eq_add, Complex.exp_add]
  rw [he0] at hconj
  change ((-hhatProfOf D P c d x * Real.exp (c * Lfun x) : ℝ) : ℂ) =
    ((Real.sqrt (2 * c / (3 * x)) / x ^ p : ℝ) : ℂ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
      ∫ v : ℝ, starRingEnd ℂ (S v) * Complex.exp (Complex.I * ((c * phiDual v x : ℝ) : ℂ))
  rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_exp, hconj]
  have hC : Complex.exp (-(c * Lfun x : ℝ)) * Complex.exp (c * Lfun x : ℝ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  let J := ∫ v : ℝ, starRingEnd ℂ (S v) * Complex.exp (Complex.I * ((c * phiDual v x : ℝ) : ℂ))
  calc _ = ((2 * π * c / 3 : ℂ) * (pref : ℂ)) * Complex.exp ((π : ℂ) * Complex.I / 4) * J *
          (Complex.exp (-(c * Lfun x : ℝ)) * Complex.exp (c * Lfun x : ℝ)) := by
        dsimp only [J]; ring
    _ = _ := by rw [hreal, hC, mul_one]

private lemma eventually_delta_pos_lt_comb (P : CutoffParams) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∀ᶠ c : ℝ in atTop, 1 < c ∧ 0 < delta P c ∧ delta P c < δ₀ := by
  have hlim : Tendsto (fun c : ℝ => Real.log c / c) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hdelta : Tendsto (delta P) atTop (𝓝 0) := by
    convert hlim.const_mul P.Kδ using 1
    · ext c; unfold delta; rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
    · rw [mul_zero]
  filter_upwards [eventually_gt_atTop (1 : ℝ), hdelta.eventually (Iio_mem_nhds hδ₀)] with c hc hδ
  exact ⟨hc, mul_pos (mul_pos P.Kδ_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hc) _))
    (Real.log_pos hc), hδ⟩

/-- **General-weight comb remainder and conjugated order-`p` Hankel representation** from `E1Of D` and `E2Of D`
(`cts:SDV-upper`, `ctu:upper-transfer`). -/
theorem e3_comb_repOf (D : UpperDatum) (h₁ : UpperE1.E1Of D) (h₂ : UpperE2.E2Of D) :
    UniformEst fun _ C P c d =>
      let δ := delta P.toCutoffParams c
      1 < c ∧ 0 < δ ∧ δ < 1 / 10 ∧ lam c ≤ 1 ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (bandUpper (1 / 8)) ∧
        (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
          ‖F b‖ ≤ C * lam c ∧ ‖deriv F b‖ ≤ C * lam c ∧ ‖deriv (deriv F) b‖ ≤ C * lam c) ∧
        (∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) ∧
        (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) ∧
        ∀ x : ℝ, 0 < x →
          ((-hhatProfOf D P c d x * Real.exp (c * Lfun x) : ℝ) : ℂ) =
            ((Real.sqrt (2 * c / (3 * x)) / x ^ (D.prob.w - 1) : ℝ) : ℂ) *
              Complex.exp ((π : ℂ) * Complex.I / 4) *
              ∫ v : ℝ, starRingEnd ℂ (upperAmpOf D δ F (4 * π * c * x / 3) ((v : ℂ) + Complex.I / 2)) *
                Complex.exp (Complex.I * ((c * phiDual v x : ℝ) : ℂ)) := by
  obtain ⟨δ₀, Csd, hδ₀, hδ₀10, _, hSDall⟩ := UpperE5.h0Of_edgeHankelHyp D
  obtain ⟨r₁, hr₁, h₁'⟩ := h₁
  obtain ⟨r₂, hr₂, h₂'⟩ := h₂
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun rs hrs hsr => ?_⟩
  obtain ⟨R₁, hR₁, h₁'⟩ := h₁' rs hrs (hsr.trans (min_le_left _ _))
  obtain ⟨R₂, hR₂, h₂'⟩ := h₂' rs hrs (hsr.trans (min_le_right _ _))
  let R : ParamRange :=
    ⟨min R₁.ν0max R₂.ν0max, fun ν => max (R₁.Kmin ν) (R₂.Kmin ν),
      max R₁.CIlin R₂.CIlin, max R₁.n0min R₂.n0min⟩
  refine ⟨R, lt_min hR₁ hR₂, fun P₀ hP₀ => ?_⟩
  have hP₁ : R₁.ok0 P₀ := ⟨hP₀.1.trans (min_le_left _ _), (le_max_left _ _).trans hP₀.2⟩
  have hP₂ : R₂.ok0 P₀ := ⟨hP₀.1.trans (min_le_right _ _), (le_max_right _ _).trans hP₀.2⟩
  obtain ⟨_, _, h₁'⟩ := h₁' P₀ hP₁
  obtain ⟨C, hC, h₂'⟩ := h₂' P₀ hP₂
  refine ⟨C, hC, fun P hP hPR Dom hDom => ?_⟩
  have hPR₁ : R₁.ok P :=
    ⟨hP ▸ hP₁, (add_le_add le_rfl (le_max_left _ _)).trans hPR.2.1,
      (le_max_left _ _).trans hPR.2.2⟩
  have hPR₂ : R₂.ok P :=
    ⟨hP ▸ hP₂, (add_le_add le_rfl (le_max_right _ _)).trans hPR.2.1,
      (le_max_right _ _).trans hPR.2.2⟩
  obtain ⟨c₁, h₁'⟩ := h₁' P hP hPR₁ Dom hDom
  obtain ⟨c₂, h₂'⟩ := h₂' P hP hPR₂ Dom hDom
  obtain ⟨c₃, hδev⟩ := eventually_atTop.mp (eventually_delta_pos_lt_comb P.toCutoffParams hδ₀)
  refine ⟨max (max c₁ c₂) (max c₃ (max 2 (1 / kTip))), fun c hc d hd => ?_⟩
  have hc₁ : c₁ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc₂ : c₂ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc₃ : c₃ ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc4 : 2 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hc5 : 1 / kTip ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  obtain ⟨hcone, hδpos, hδlt⟩ := hδev c hc₃
  have hcpos : 0 < c := zero_lt_one.trans hcone
  have hδ10 : delta P.toCutoffParams c < 1 / 10 := hδlt.trans hδ₀10
  have hδ4 : delta P.toCutoffParams c < 1 / 4 := hδ10.trans (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, hw, _, _, _⟩ := h₁' c hc₁ d hd
  have hwidth (k : ℕ) (hk : 2 ≤ k) : |epsPrimeOf D P c k| ≤ 1 / 8 := by
    obtain ⟨_, _, hnn, hle, _⟩ := hw k hk
    rwa [abs_of_nonneg hnn]
  obtain ⟨L, hL, hexp, hL0, -, hbd, -, hre⟩ := h₂' c hc₂ d hd
  let δ := delta P.toCutoffParams c
  let F (b : ℂ) := L b - (c : ℂ) * Phi0 b - D.DeltaPhi δ b -
    ((π : ℂ) * Complex.I - (3 / 2 : ℂ) * phiY xiStar b)
  have hF : DifferentiableOn ℂ F (bandUpper (1 / 8)) := by
    have hsub : bandUpper (1 / 8) ⊆ imStrip := fun _ hb =>
      band_sub_strip (lt_trans hb (by norm_num : (1 / 8 : ℝ) < 1 / 4))
    have hΔ := (differentiableOn_DeltaPhiOf_imStrip D.toOuterStripDatum hδpos hδ4).mono hsub
    have hφ : DifferentiableOn ℂ (phiY xiStar) (bandUpper (1 / 8)) := fun _ hb =>
      (hasDerivAt_phiY (hsub hb)).differentiableAt.differentiableWithinAt
    have hLN : DifferentiableOn ℂ L (bandUpper (1 / 8)) := hL.mono fun b hb => hb
    exact ((hLN.sub (differentiableOn_Phi0_band.const_mul (c : ℂ))).sub hΔ).sub
      ((differentiableOn_const (c := (π : ℂ) * Complex.I)).sub (hφ.const_mul (3 / 2)))
  have hexp' : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → Complex.exp (L b) = BDOf D P c d b := hexp
  have hB : ∀ b ∈ bandUpper (1 / 8), BDOf D P c d b = -Complex.exp
      ((c : ℂ) * Phi0 b + D.DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b) := by
    intro b hb
    rw [← hexp' b hb, ← Complex.exp_add_pi_mul_I]
    congr 1; dsimp [F]; ring
  have hSD := hSDall P c d hcpos hδpos hδlt hwidth
  refine ⟨by linarith, hδpos, hδ10, lam_le_one hc5, F, hF,
    fun b hb => (hbd b hb).2.2.2,
    fun b hb => PhitOf_neg_conj D hcpos hwidth hL hexp' hL0 δ hb, hre,
    fun x hx => upperCfu_hankel_of_edgeHypOf D hcpos hx (by positivity) hδpos hδ4 hwidth hSD hB⟩

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
