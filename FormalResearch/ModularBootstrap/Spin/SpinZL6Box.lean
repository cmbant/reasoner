module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL5Sign
public import FormalResearch.ModularBootstrap.Spin.SpinZNuTildeIntegral
public import FormalResearch.ModularBootstrap.Spin.SpinZEqL18a
public import FormalResearch.ModularBootstrap.Spin.SpinZL6ScaledFull
public import FormalResearch.ModularBootstrap.Spin.SpinZL4NuVShift
public import FormalResearch.ModularBootstrap.Spin.SpinZL4TipNeg
public import FormalResearch.ModularBootstrap.Spin.SpinZL6CircleGen

/-!
# SPIN-Z Part L (L8, `spinnotes:L6`): the box localisation `eq:L29`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.6 (`spinnotes:L6`),
under the hypotheses of Lemma L.5. With `H_n = nuTildeHn a Φ (6K) (3K)` (`K = ⌈10 log a⌉`), the
energy cut `l6Low K1 a = κ_* a - K1 a^{1/3} (log a)^{2/3}`, the box cut
`J_max = l6Jmax C1 a = ⌈C1 a^{2/3} (log a)^{1/3}⌉` and the box `l6Box K1 C1 a`
(`t ≥ l6Low`, `|t_L - t_R| ≤ J_max`), Lemma L.6 has two parts:

* (a) the **outside-box estimate** `L6OutsideBox CT`: the absolute mass of `H_n` against `dν̃_V` on
  `{t < T_n}` outside the box is `O(a^{-20}) M[Φ]`, for `|T_n - κ_* a| ≤ CT a^{1/3}`;
* (b) **`eq:L29`**: `1/4 - O(a^{-20}) ≤ ∑_{j ≤ J_max} ∫_{l6Low ≤ t < T_n, |t_L - t_R| = j} (H_j)_- dν̃_V`,
  where each summand is restricted to its spin-`j` slice, so the sum is the box integral of `(H_n)_-`.

**Status.**
* Part (b) is **proved**: `spinZ_L6_eqL29_slice` from `L6OutsideBox`, and `spinZ_L6_eqL29_of_missing`
  from the pieces of `L6OutsideMissing`. It uses `L5`(4) (`spinZ_L5_eqL28`), the ENNReal split of the region
  into box and outside, and the spin-slice box sum `l6_box_le_slice_sum`. The constant obtained is
  `1/2 - O(a^{-20})`, which implies the paper's `1/4`.
* Part (a) is reduced to the pieces of `L6OutsideMissing CT` (`l6_outside_of_missing`), each proved from
  `SpinZEnclosures` in a later module (`l6OutsideBox_of_lowE`, `SpinZL6RangeII`):
  - range (i) `Δ = j/(2a) ≤ 5·10⁻⁵` on the Airy window (`l6_rangeI`, from
    `spinZ_scaledTip_poly_full`); range (iv) `b' ≤ ρ` (`l6_rangeIV`, from `spinZ_eqL18a`); the
    `ν̃_V` slice transfer `lintegral_nuTildeV_le_of_slice` (from `lintegral_nuTildeV`, the density
    bound `gg ≤ 2ρ_V` and `rhoV_le_exp`); the window `0 < T ≤ 2a` (`l6_window`);
  - the low-energy bound `L6LowE K1` on `{t < max(l6Low, 2)}` (paper: `eq:L24a` for `H_n`;
    `L6LowE_holds`, `SpinZL6LowUncovered`), range (ii) `L6RangeII CT K1 ρ` (`5·10⁻⁵ < Δ ≤ 0.072`, the
    `(6K,3K)` box-symbol range; `l6_rangeII`; `L4PartIBoxSlice` is for the `(6,1)` operator of
    `partITerm` and is not used), and range (iii) `L6RangeIII CT K1 ρ` (`Δ > 0.072`; `l6_rangeIII`).
  The common threshold `ρ` must satisfy `L6RangeIV ρ`; `l6_rangeIV_exists` gives such a `ρ`, and
  `l6_rangeIII_iv` (`SpinZL6RangeIII`) shows that it serves range (iii) as well.

This module takes `L6OutsideBox`, `L6LowE`, `L6RangeII`, `L6RangeIII` as hypotheses (Props below).
Enclosure inputs: `SpinZAuxEnclosure` (through `spinZ_L5_eqL28`), `SpinZEnclosures` (through
`spinZ_scaledTip_poly_full`).
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set Filter

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- The box index cut `J_max = ⌈C₁ a^{2/3} (log a)^{1/3}⌉` of `spinnotes:L6`. -/
noncomputable def l6Jmax (C1 a : ℝ) : ℕ :=
  ⌈C1 * a ^ ((2 : ℝ) / 3) * Real.log a ^ ((1 : ℝ) / 3)⌉₊

/-- The lower energy edge `κ_* a - K₁ a^{1/3} (log a)^{2/3}` of the box in `spinnotes:L6`. -/
noncomputable def l6Low (K1 a : ℝ) : ℝ :=
  kappaStar * a - K1 * a ^ ((1 : ℝ) / 3) * Real.log a ^ ((2 : ℝ) / 3)

/-- The spin-slice function `H_j(p) = h8Shift a Φ N M j (√(min(p₁, p₂)/(2a)))` on `Ω_0^ℤ`, for a
fixed slice index `j`. The paper's `H_n(t_L, t_R) = H_{|t_L - t_R|}(√(min/(2a)))` is `nuTildeHn`,
and `nuTildeHn_eq_l6Hj` reads it as `l6Hj` at the index `|t_L - t_R|`. -/
noncomputable def l6Hj (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N M j : ℕ) (p : ℝ × ℝ) : ℝ :=
  h8Shift a Φ N M j (Real.sqrt (min p.1 p.2 / (2 * a)))

/-- The box `{t ≥ l6Low} ∩ {|t_L - t_R| ≤ J_max}` of `spinnotes:L6`. -/
def l6Box (K1 C1 a : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2 ∧ (round (p.1 - p.2)).natAbs ≤ l6Jmax C1 a}

/-- The negative part of `H_n` as an extended nonnegative function, `(H_n)_-`. -/
noncomputable def l6Neg (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N M : ℕ) (p : ℝ × ℝ) : ENNReal :=
  ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M p) 0)

/-- **The outside-box estimate of `spinnotes:L6`, part (a)** (proved from `SpinZEnclosures` as
`l6OutsideBox_of_lowE`, `SpinZL6RangeII`).
For a window `|T - κ_* a| ≤ CT a^{1/3}` of `T_n`, there are `K₁, C₁ > 0` such that for all large
`a` the absolute mass of `H_n = nuTildeHn a Φ (6K) (3K)` against `dν̃_V` on `{t < T}` outside the
box is `≤ C a^{-20} M[Φ]`. See the module docstring for its pieces. -/
def L6OutsideBox (CT : ℝ) : Prop :=
  ∃ K1 C1 : ℝ, 0 < K1 ∧ 0 < C1 ∧ ∃ a0 C : ℝ, 0 < C ∧ ∀ a : ℝ, a0 ≤ a →
    ∀ T : ℝ, |T - kappaStar * a| ≤ CT * a ^ ((1 : ℝ) / 3) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
        ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T} \ l6Box K1 C1 a,
            ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
              ∂(nuTildeV a)
          ≤ ENNReal.ofReal (C * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))

lemma nuTildeHn_eq_l6Hj (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N M : ℕ) (p : ℝ × ℝ) :
    nuTildeHn a (spinEvalT Φ) N M p = l6Hj a Φ N M (round (p.1 - p.2)).natAbs p :=
  nuTildeHn_spinEvalT a Φ N M p

lemma measurable_l6Hj (a : ℝ) (Φ : ℝ × ℝ → ℝ) (hΦ : Continuous (spinEvalT Φ)) (N M j : ℕ) :
    Measurable (l6Hj a Φ N M j) := by
  have hF : Measurable (spinEvalT Φ) := hΦ.measurable
  have h1 := measurable_h8ShiftOp_uncurry N M hF
  have hb : Measurable fun p : ℝ × ℝ => 2 * a * (Real.sqrt (min p.1 p.2 / (2 * a))) ^ 2 := by
    fun_prop
  have hpair : Measurable fun p : ℝ × ℝ =>
      (2 * a * (Real.sqrt (min p.1 p.2 / (2 * a))) ^ 2 + (j : ℝ),
        2 * a * (Real.sqrt (min p.1 p.2 / (2 * a))) ^ 2) :=
    (hb.add measurable_const).prodMk hb
  exact h1.comp hpair

lemma measurable_l6Neg_slice (a : ℝ) (Φ : ℝ × ℝ → ℝ) (hΦ : Continuous (spinEvalT Φ))
    (N M j : ℕ) :
    Measurable fun p : ℝ × ℝ => ENNReal.ofReal (max (-l6Hj a Φ N M j p) 0) :=
  (((measurable_l6Hj a Φ hΦ N M j).neg).max measurable_const).ennreal_ofReal

/-- Cancellation of a nonnegative `ofReal` offset: `ofReal x ≤ Y + ofReal w` with `0 ≤ w` gives
`ofReal (x - w) ≤ Y`. -/
lemma l6_ofReal_sub_le {x w : ℝ} {Y : ENNReal} (hw : 0 ≤ w)
    (h : ENNReal.ofReal x ≤ Y + ENNReal.ofReal w) :
    ENNReal.ofReal (x - w) ≤ Y := by
  by_cases hxw : 0 ≤ x - w
  · have hsum : ENNReal.ofReal (x - w) + ENNReal.ofReal w = ENNReal.ofReal x := by
      rw [← ENNReal.ofReal_add hxw hw, sub_add_cancel]
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (hsum.trans_le h)
  · rw [ENNReal.ofReal_of_nonpos (not_le.1 hxw).le]
    exact zero_le

/-- Slice-by-slice `ν̃_V` bound on `{t < T}`. -/
lemma lintegral_nuTildeV_le_of_slice {a T c : ℝ} (hc0 : 0 ≤ c) (hT : 0 < T)
    {F : ℝ × ℝ → ENNReal} (hF : Measurable F)
    (hc : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → E < T →
      F (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E)) ≤ ENNReal.ofReal c) :
    ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, F p ∂(nuTildeV a) ≤
      ENNReal.ofReal (c * T * (2 * (⌈T⌉₊ : ℝ) + 1)) := by
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 < T} with hS
  have hSm : MeasurableSet S :=
    measurableSet_lt (measurable_fst.add measurable_snd) measurable_const
  have hmemS : ∀ (J : ℤ) (E : ℝ), sliceMap J E ∈ S ↔ E < T := by
    intro J E
    have hsum : (sliceMap J E).1 + (sliceMap J E).2 = E := by
      simp only [sliceMap]; ring
    show (sliceMap J E).1 + (sliceMap J E).2 < T ↔ E < T
    rw [hsum]
  rw [← lintegral_indicator hSm, lintegral_nuTildeV a (hF.indicator hSm)]
  have hJ : ∀ J : ℤ, (∫⁻ E in Ioi |(J : ℝ)|,
      S.indicator F (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E))) ≤
      if |(J : ℝ)| < T then ENNReal.ofReal (c * T) else 0 := by
    intro J
    by_cases hJT : |(J : ℝ)| < T
    · rw [ite_eq_left hJT]
      calc _ ≤ ∫⁻ E in Ioi |(J : ℝ)|, (Iio T).indicator (fun _ => ENNReal.ofReal c) E := by
            refine setLIntegral_mono' measurableSet_Ioi fun E hE => ?_
            have hEJ : |(J : ℝ)| < E := hE
            by_cases hET : E < T
            · rw [indicator_of_mem (show E ∈ Iio T from hET)]
              rw [indicator_of_mem ((hmemS J E).2 hET)]
              exact hc J E hEJ hET
            · rw [indicator_of_notMem (show E ∉ Iio T from hET)]
              rw [indicator_of_notMem (fun h => hET ((hmemS J E).1 h)), zero_mul]
        _ = ENNReal.ofReal c * volume (Ioi |(J : ℝ)| ∩ Iio T) := by
            rw [setLIntegral_indicator measurableSet_Iio, setLIntegral_const, Set.inter_comm]
        _ = ENNReal.ofReal c * ENNReal.ofReal (T - |(J : ℝ)|) := by
            rw [Ioi_inter_Iio, Real.volume_Ioo]
        _ ≤ ENNReal.ofReal c * ENNReal.ofReal T :=
            by gcongr; linarith [abs_nonneg (J : ℝ)]
        _ = ENNReal.ofReal (c * T) := (ENNReal.ofReal_mul hc0).symm
    · rw [ite_eq_right hJT]
      have hT' : T ≤ |(J : ℝ)| := not_lt.1 hJT
      calc _ ≤ ∫⁻ E in Ioi |(J : ℝ)|, (0 : ENNReal) := by
            refine setLIntegral_mono' measurableSet_Ioi fun E hE => ?_
            have hEJ : |(J : ℝ)| < E := hE
            rw [indicator_of_notMem (fun h => by
              have := (hmemS J E).1 h
              linarith)]
            simp
        _ = 0 := by simp
  calc ∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|,
        S.indicator F (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E))
      ≤ ∑' J : ℤ, (if |(J : ℝ)| < T then ENNReal.ofReal (c * T) else 0) :=
        tsum_le_tsum hJ
    _ ≤ ENNReal.ofReal (c * T * (2 * (⌈T⌉₊ : ℝ) + 1)) := by
        set N : ℕ := ⌈T⌉₊ with hNdef
        have hN : T ≤ (N : ℝ) := Nat.le_ceil T
        rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))]
        · calc ∑ J ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                (if |(J : ℝ)| < T then ENNReal.ofReal (c * T) else 0)
              ≤ ∑ J ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ENNReal.ofReal (c * T) :=
                Finset.sum_le_sum fun J _ => by split_ifs <;> simp
            _ = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ENNReal) * ENNReal.ofReal (c * T) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ENNReal.ofReal (c * T * (2 * (N : ℝ) + 1)) := by
                have hcard : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
                have hk : (2 * (N : ℝ) + 1) = ((2 * N + 1 : ℕ) : ℝ) := by push_cast; ring
                rw [Int.card_Icc, hcard, hk, ENNReal.ofReal_mul (mul_nonneg hc0 hT.le),
                  ENNReal.ofReal_natCast, ENNReal.ofReal_mul hc0]
                ring
        · intro J hJ
          rw [ite_eq_right]
          intro hlt
          apply hJ
          rw [Finset.mem_Icc]
          have h1 := abs_lt.1 (show |(J : ℝ)| < (N : ℝ) by linarith)
          constructor
          · have : (-(N : ℤ) : ℝ) < (J : ℝ) := by push_cast; linarith [h1.1]
            exact_mod_cast this.le
          · have : (J : ℝ) < ((N : ℤ) : ℝ) := by push_cast; linarith [h1.2]
            exact_mod_cast this.le


lemma measurableSet_l6Box (K1 C1 a : ℝ) : MeasurableSet (l6Box K1 C1 a) := by
  have hnat : Measurable (fun p : ℝ × ℝ => (((round (p.1 - p.2)).natAbs : ℕ) : ℝ)) :=
    measurable_natAbs_round_sub
  have hEq : l6Box K1 C1 a = {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2} ∩
      {p : ℝ × ℝ | (((round (p.1 - p.2)).natAbs : ℕ) : ℝ) ≤ ((l6Jmax C1 a : ℕ) : ℝ)} := by
    ext p
    simp only [l6Box, Set.mem_ofPred_eq, mem_inter_iff, Nat.cast_le]
  rw [hEq]
  exact (measurableSet_le measurable_const (measurable_fst.add measurable_snd)).inter
    (measurableSet_le hnat measurable_const)


lemma l6_le_sum_nat (F : ℕ → ℝ × ℝ → ENNReal) (n J : ℕ) (hn : n ≤ J) (p : ℝ × ℝ) :
    F n p ≤ ∑ j ∈ Finset.range (J + 1), F j p :=
  Finset.single_le_sum (f := fun j => F j p) (fun _ _ => zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hn))

lemma l6_pointwise_slice (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N M : ℕ) (K1 C1 T : ℝ) (p : ℝ × ℝ)
    (hp : p ∈ {p : ℝ × ℝ | p.1 + p.2 < T} ∩ l6Box K1 C1 a) :
    l6Neg a Φ N M p ≤ ∑ j ∈ Finset.range (l6Jmax C1 a + 1),
      ({p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2 ∧ p.1 + p.2 < T ∧
        (round (p.1 - p.2)).natAbs = j}).indicator
        (fun p => ENNReal.ofReal (max (-l6Hj a Φ N M j p) 0)) p := by
  have hj0 : (round (p.1 - p.2)).natAbs ≤ l6Jmax C1 a := hp.2.2
  have hpR : p ∈ {q : ℝ × ℝ | l6Low K1 a ≤ q.1 + q.2 ∧ q.1 + q.2 < T ∧
      (round (q.1 - q.2)).natAbs = (round (p.1 - p.2)).natAbs} :=
    ⟨hp.2.1, hp.1, rfl⟩
  have hfeq : l6Neg a Φ N M p =
      ENNReal.ofReal (max (-l6Hj a Φ N M (round (p.1 - p.2)).natAbs p) 0) := by
    unfold l6Neg
    rw [nuTildeHn_eq_l6Hj]
  have hterm : l6Neg a Φ N M p =
      ({q : ℝ × ℝ | l6Low K1 a ≤ q.1 + q.2 ∧ q.1 + q.2 < T ∧
        (round (q.1 - q.2)).natAbs = (round (p.1 - p.2)).natAbs}).indicator
        (fun q => ENNReal.ofReal (max (-l6Hj a Φ N M (round (p.1 - p.2)).natAbs q) 0)) p := by
    rw [indicator_of_mem hpR, hfeq]
  rw [hterm]
  exact l6_le_sum_nat (fun j q => ({q : ℝ × ℝ | l6Low K1 a ≤ q.1 + q.2 ∧ q.1 + q.2 < T ∧
      (round (q.1 - q.2)).natAbs = j}).indicator
      (fun q => ENNReal.ofReal (max (-l6Hj a Φ N M j q) 0)) q)
    (round (p.1 - p.2)).natAbs (l6Jmax C1 a) hj0 p

lemma l6_box_le_slice_sum (a : ℝ) (Φ : ℝ × ℝ → ℝ) (hΦ : Continuous (spinEvalT Φ))
    (N M : ℕ) (K1 C1 T : ℝ) :
    ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T} ∩ l6Box K1 C1 a,
        l6Neg a Φ N M p ∂(nuTildeV a) ≤
      ∑ j ∈ Finset.range (l6Jmax C1 a + 1),
        ∫⁻ p in {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2 ∧ p.1 + p.2 < T ∧
            (round (p.1 - p.2)).natAbs = j},
          ENNReal.ofReal (max (-l6Hj a Φ N M j p) 0) ∂(nuTildeV a) := by
  have hnat : Measurable (fun p : ℝ × ℝ => (((round (p.1 - p.2)).natAbs : ℕ) : ℝ)) :=
    measurable_natAbs_round_sub
  have hRj : ∀ j : ℕ, MeasurableSet {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2 ∧ p.1 + p.2 < T ∧
      (round (p.1 - p.2)).natAbs = j} := by
    intro j
    have hEq : {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2 ∧ p.1 + p.2 < T ∧
        (round (p.1 - p.2)).natAbs = j} = {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2} ∩
        {p : ℝ × ℝ | p.1 + p.2 < T} ∩
        {p : ℝ × ℝ | (((round (p.1 - p.2)).natAbs : ℕ) : ℝ) = (j : ℝ)} := by
      ext p
      simp only [Set.mem_ofPred_eq, mem_inter_iff, Nat.cast_inj]
      tauto
    rw [hEq]
    exact (((measurableSet_le measurable_const (measurable_fst.add measurable_snd)).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)).inter
      (measurableSet_eq_fun hnat measurable_const))
  have hSB : MeasurableSet ({p : ℝ × ℝ | p.1 + p.2 < T} ∩ l6Box K1 C1 a) :=
    (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const).inter
      (measurableSet_l6Box K1 C1 a)
  have hmeasG : ∀ j : ℕ, Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (max (-l6Hj a Φ N M j p) 0) :=
    fun j => measurable_l6Neg_slice a Φ hΦ N M j
  calc ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T} ∩ l6Box K1 C1 a, l6Neg a Φ N M p ∂(nuTildeV a)
      = ∫⁻ p, ({p : ℝ × ℝ | p.1 + p.2 < T} ∩ l6Box K1 C1 a).indicator (l6Neg a Φ N M) p
          ∂(nuTildeV a) := by rw [lintegral_indicator hSB]
    _ ≤ ∫⁻ p, ∑ j ∈ Finset.range (l6Jmax C1 a + 1),
          ({p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2 ∧ p.1 + p.2 < T ∧
            (round (p.1 - p.2)).natAbs = j}).indicator
            (fun p => ENNReal.ofReal (max (-l6Hj a Φ N M j p) 0)) p ∂(nuTildeV a) := by
        refine lintegral_mono fun p => ?_
        by_cases hp : p ∈ {p : ℝ × ℝ | p.1 + p.2 < T} ∩ l6Box K1 C1 a
        · rw [indicator_of_mem hp]
          exact l6_pointwise_slice a Φ N M K1 C1 T p hp
        · rw [indicator_of_notMem hp]
          exact zero_le
    _ = ∑ j ∈ Finset.range (l6Jmax C1 a + 1), ∫⁻ p,
          ({p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2 ∧ p.1 + p.2 < T ∧
            (round (p.1 - p.2)).natAbs = j}).indicator
            (fun p => ENNReal.ofReal (max (-l6Hj a Φ N M j p) 0)) p ∂(nuTildeV a) :=
        lintegral_finsetSum _ fun j _ => (hmeasG j).indicator (hRj j)
    _ = ∑ j ∈ Finset.range (l6Jmax C1 a + 1),
        ∫⁻ p in {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2 ∧ p.1 + p.2 < T ∧
            (round (p.1 - p.2)).natAbs = j},
          ENNReal.ofReal (max (-l6Hj a Φ N M j p) 0) ∂(nuTildeV a) :=
        Finset.sum_congr rfl fun j _ => by rw [lintegral_indicator (hRj j)]

/-- **Lemma L.6, `eq:L29` (slice form, reduction to the outside-box estimate).** Under the
hypotheses of Lemma L.5 (`spinZ_L5_eqL28`), given `L6OutsideBox CT`, with `M[Φ] = 1`:
`1/4 - C a^{-20} ≤ ∑_{j=0}^{J_max} ∫_{l6Low ≤ t < T, |t_L - t_R| = j} (H_j)_- dν̃_V`,
where each summand is restricted to the spin-`j` slice, so the sum equals the box integral of
`(H_n)_-`. -/
theorem spinZ_L6_eqL29_slice (E : SpinZAuxEnclosure) {CT : ℝ} (hOut : L6OutsideBox CT) :
    ∃ K1 C1 : ℝ, 0 < K1 ∧ 0 < C1 ∧ ∃ a0 C : ℝ, 0 < C ∧ 100 ≤ a0 ∧ ∀ a : ℝ, a0 ≤ a →
      ∀ T : ℝ, |T - kappaStar * a| ≤ CT * a ^ ((1 : ℝ) / 3) →
      T ≤ (kappaStar + 1 / 100) * a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
        (∀ p : ℝ × ℝ, p ∈ narOmega → T ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) →
        -(a ^ 42)⁻¹ ≤ spinPhiVac a Φ →
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) = 1 →
        ENNReal.ofReal (1 / 4 - C * (a ^ 20)⁻¹) ≤
          ∑ j ∈ Finset.range (l6Jmax C1 a + 1),
            ∫⁻ p in {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2 ∧ p.1 + p.2 < T ∧
                (round (p.1 - p.2)).natAbs = j},
              ENNReal.ofReal (max (-l6Hj a Φ (6 * nuTildeK a) (3 * nuTildeK a) j p) 0)
                ∂(nuTildeV a) := by
  obtain ⟨K1, C1, hK1, hC1, a0o, Co, hCo, hOut'⟩ := hOut
  obtain ⟨a₀, C5, hC5, ha₀, hL5⟩ := spinZ_L5_eqL28 E
  refine ⟨K1, C1, hK1, hC1, max a₀ (max a0o 100), C5 + Co, by positivity,
    le_max_of_le_right (le_max_right _ _), ?_⟩
  intro a ha T hTw hT Φ hΦ hsign hvac hM
  have ha₀' : a₀ ≤ a := le_trans (le_max_left _ _) ha
  have hao : a0o ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have h100 : (100 : ℝ) ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  have ha1 : (1 : ℝ) ≤ a := by linarith
  have h5 : ENNReal.ofReal (1 / 2 - C5 * (a ^ 42)⁻¹) ≤
      ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, l6Neg a Φ (6 * nuTildeK a) (3 * nuTildeK a) p
        ∂(nuTildeV a) :=
    (hL5 a ha₀' T hT hΦ hsign hvac hM).2.2.2
  have hsplit : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, l6Neg a Φ (6 * nuTildeK a) (3 * nuTildeK a) p
        ∂(nuTildeV a) ≤
      ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T} ∩ l6Box K1 C1 a,
          l6Neg a Φ (6 * nuTildeK a) (3 * nuTildeK a) p ∂(nuTildeV a) +
        ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T} \ l6Box K1 C1 a,
          l6Neg a Φ (6 * nuTildeK a) (3 * nuTildeK a) p ∂(nuTildeV a) := by
    calc ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, l6Neg a Φ (6 * nuTildeK a) (3 * nuTildeK a) p
          ∂(nuTildeV a)
        = ∫⁻ p in ({p : ℝ × ℝ | p.1 + p.2 < T} ∩ l6Box K1 C1 a) ∪
            ({p : ℝ × ℝ | p.1 + p.2 < T} \ l6Box K1 C1 a),
            l6Neg a Φ (6 * nuTildeK a) (3 * nuTildeK a) p ∂(nuTildeV a) := by
          rw [inter_union_sdiff]
      _ ≤ _ := by apply lintegral_union_le
  have hout : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T} \ l6Box K1 C1 a,
        l6Neg a Φ (6 * nuTildeK a) (3 * nuTildeK a) p ∂(nuTildeV a) ≤
      ENNReal.ofReal (Co * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
    refine (lintegral_mono ?_).trans (hOut' a hao T hTw hΦ)
    intro p
    unfold l6Neg
    exact ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))
  rw [hM, mul_one] at hout
  have hΦc : Continuous (spinEvalT Φ) := continuous_spinEvalT hΦ
  have hbox := l6_box_le_slice_sum a Φ hΦc (6 * nuTildeK a) (3 * nuTildeK a)
    K1 C1 T
  have hcomb : ENNReal.ofReal (1 / 2 - C5 * (a ^ 42)⁻¹) ≤
      (∑ j ∈ Finset.range (l6Jmax C1 a + 1),
        ∫⁻ p in {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2 ∧ p.1 + p.2 < T ∧
            (round (p.1 - p.2)).natAbs = j},
          ENNReal.ofReal (max (-l6Hj a Φ (6 * nuTildeK a) (3 * nuTildeK a) j p) 0)
            ∂(nuTildeV a)) +
        ENNReal.ofReal (Co * (a ^ 20)⁻¹) :=
    h5.trans (hsplit.trans (add_le_add hbox hout))
  have hw0 : (0 : ℝ) ≤ Co * (a ^ 20)⁻¹ := by positivity
  have hfin := l6_ofReal_sub_le hw0 hcomb
  have hx : (a ^ 42)⁻¹ ≤ (a ^ 20)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ ha1 (by norm_num)
  have hC5x : C5 * (a ^ 42)⁻¹ ≤ C5 * (a ^ 20)⁻¹ := mul_le_mul_of_nonneg_left hx hC5.le
  have hcalc : 1 / 4 - (C5 + Co) * (a ^ 20)⁻¹ ≤
      (1 / 2 - C5 * (a ^ 42)⁻¹) - Co * (a ^ 20)⁻¹ := by
    have e : (C5 + Co) * (a ^ 20)⁻¹ = C5 * (a ^ 20)⁻¹ + Co * (a ^ 20)⁻¹ := by ring
    linarith
  exact (ENNReal.ofReal_le_ofReal hcalc).trans hfin


lemma l6_weight_identity {a m D : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hD : 0 ≤ D) :
    12 * a * spinL (D / (2 * a)) (Real.sqrt (m / (2 * a))) =
      2 * π * (Real.sqrt (2 * a * (m + D)) + Real.sqrt (2 * a * m)) := by
  have hb2 : (Real.sqrt (m / (2 * a))) ^ 2 = m / (2 * a) := Real.sq_sqrt (by positivity)
  have hbabs : |Real.sqrt (m / (2 * a))| = Real.sqrt (m / (2 * a)) :=
    abs_of_nonneg (Real.sqrt_nonneg _)
  have hsum : m / (2 * a) + D / (2 * a) = (m + D) / (2 * a) := by
    field_simp
  have key : ∀ y : ℝ, 0 ≤ y → Real.sqrt (2 * a * y) = 2 * a * Real.sqrt (y / (2 * a)) := by
    intro y hy
    have h2 : (2 * a * y) = (2 * a) ^ 2 * (y / (2 * a)) := by
      field_simp
    rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  unfold spinL
  rw [hb2, hbabs, hsum, key (m + D) (by positivity), key m hm]
  ring

/-- `K = ⌈10 log a⌉` satisfies `1 ≤ K` and `9K ≤ a` for large `a`. -/
lemma l6_eventually_K : ∃ a1 : ℝ, 100 ≤ a1 ∧ ∀ a : ℝ, a1 ≤ a →
    1 ≤ nuTildeK a ∧ 9 * (nuTildeK a : ℝ) ≤ a := by
  refine ⟨40000, by norm_num, fun a ha => ?_⟩
  have ha0 : 0 < a := by linarith
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
  have hs200 : 200 ≤ Real.sqrt a := by
    have : (200 : ℝ) ^ 2 ≤ a := by norm_num; linarith
    exact Real.le_sqrt_of_sq_le this |> fun h => by simpa using h
  have hlogsq : Real.log a = 2 * Real.log (Real.sqrt a) := by
    rw [Real.log_sqrt ha0.le]; ring
  have hlog_le : Real.log (Real.sqrt a) ≤ Real.sqrt a - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hK0 : 0 ≤ 10 * Real.log a := by linarith
  have hKlt : (nuTildeK a : ℝ) < 10 * Real.log a + 1 := by
    unfold nuTildeK
    exact Nat.ceil_lt_add_one hK0
  have hKpos : 0 < nuTildeK a := by
    unfold nuTildeK
    exact Nat.ceil_pos.2 (by linarith)
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 hKpos), ?_⟩
  nlinarith

/-- `a^q e^{-ca} ≤ 1` for large `a`. -/
lemma l6_exp_pow_le (q : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ a0 : ℝ, 1 ≤ a0 ∧ ∀ a : ℝ, a0 ≤ a → a ^ q * Real.exp (-c * a) ≤ 1 := by
  have ht : Filter.Tendsto (fun x : ℝ => x ^ q * Real.exp (-x)) Filter.atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero q
  have ht2 : Filter.Tendsto (fun a : ℝ => (c * a) ^ q * Real.exp (-(c * a))) Filter.atTop
      (nhds 0) :=
    ht.comp (Filter.tendsto_id.const_mul_atTop hc)
  have hev := (ht2.eventually (gt_mem_nhds (show (0 : ℝ) < c ^ q by positivity)))
  obtain ⟨a1, ha1⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max a1 1, le_max_right _ _, fun a ha => ?_⟩
  have h1 := ha1 a (le_trans (le_max_left _ _) ha)
  have hc0 : 0 < c ^ q := by positivity
  have hexp : -c * a = -(c * a) := by ring
  rw [hexp]
  have hcq : (c * a) ^ q = c ^ q * a ^ q := mul_pow c a q
  rw [hcq] at h1
  have : c ^ q * (a ^ q * Real.exp (-(c * a))) ≤ c ^ q * 1 := by
    nlinarith
  exact le_of_mul_le_mul_left this hc0

/-- **Range (iv) of Lemma L.6 (proved).** Near `b = 0` (`b' ≤ r/4`, the `eq:L18a` range), the
absolute mass of `H_n` against `dν̃_V` on `{t < T} ∩ {t ≥ 2, √(min/(2a)) ≤ ρ}` is `O(a^{-20})`
uniformly in `T ≤ 2a`, with `ρ = r/4` from `spinZ_eqL18a`. -/
theorem l6_rangeIV : ∃ ρ : ℝ, 0 < ρ ∧ ∃ a0 C : ℝ, 0 < C ∧ ∀ a : ℝ, a0 ≤ a →
    ∀ T : ℝ, 0 < T → T ≤ 2 * a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T} ∩
          {p : ℝ × ℝ | 2 ≤ p.1 + p.2 ∧ Real.sqrt (min p.1 p.2 / (2 * a)) ≤ ρ},
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
          ∂(nuTildeV a)
      ≤ ENNReal.ofReal (C * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
  obtain ⟨r, c, C0, p, hr, hc, hC0, hL18⟩ := spinZ_eqL18a 1 zero_le_one
  obtain ⟨a1, ha1, hK⟩ := l6_eventually_K
  obtain ⟨a2, ha2, hexp⟩ := l6_exp_pow_le (p + 23) hc
  refine ⟨r / 4, by positivity, max a1 a2, 1792 * π ^ 4 * C0, by positivity,
    fun a ha T hT0 hT2 Φ hΦ => ?_⟩
  have ha1' : a1 ≤ a := le_trans (le_max_left _ _) ha
  have ha2' : a2 ≤ a := le_trans (le_max_right _ _) ha
  have ha100 : (100 : ℝ) ≤ a := le_trans ha1 ha1'
  have ha0 : 0 < a := by linarith
  have ha1le : (1 : ℝ) ≤ a := le_trans ha2 ha2'
  have hA2 : (2 : ℝ) ≤ a := by linarith
  obtain ⟨hK1, h9⟩ := hK a ha1'
  have hM0 : 0 ≤ ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have hΦc : Continuous (spinEvalT Φ) := continuous_spinEvalT hΦ
  set M : ℝ := ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) with hMdef
  set SIV : Set (ℝ × ℝ) := {p : ℝ × ℝ | 2 ≤ p.1 + p.2 ∧
    Real.sqrt (min p.1 p.2 / (2 * a)) ≤ r / 4} with hSIV
  set Bnd : ℝ := C0 * a ^ p * Real.exp (-c * a) * M with hBnd
  have hBnd0 : 0 ≤ Bnd := by
    rw [hBnd]; have := Real.exp_pos (-c * a); positivity
  set F : ℝ × ℝ → ENNReal := SIV.indicator
    (fun q => ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) q|)
    with hF
  have hSIVm : MeasurableSet SIV := by
    rw [hSIV]
    exact (measurableSet_le measurable_const (measurable_fst.add measurable_snd)).inter
      (measurableSet_le (show Measurable fun q : ℝ × ℝ => Real.sqrt (min q.1 q.2 / (2 * a))
        by fun_prop) measurable_const)
  have hHm : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) q| :=
    (((measurable_nuTildeHn a (6 * nuTildeK a) (3 * nuTildeK a) hΦc.measurable).abs).ennreal_ofReal)
  have hFm : Measurable F := hHm.indicator hSIVm
  have hslice : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → E < T →
      F (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E)) ≤
        ENNReal.ofReal (64 * π ^ 4 * T * Bnd) := by
    intro J E hJE hET
    by_cases hmem : sliceMap J E ∈ SIV
    · have hmem' := hmem
      rw [hSIV] at hmem'
      obtain ⟨h2, hb⟩ := hmem'
      have hsumE : (sliceMap J E).1 + (sliceMap J E).2 = E := by
        simp only [sliceMap]; ring
      have hE2 : 2 ≤ E := by linarith
      have hm0 : 0 ≤ (E - |(J : ℝ)|) / 2 := by linarith
      have hminEq : min (sliceMap J E).1 (sliceMap J E).2 = (E - |(J : ℝ)|) / 2 := by
        simp only [sliceMap]
        rcases abs_cases (J : ℝ) with ⟨habs, hJnn⟩ | ⟨habs, hJneg⟩
        · rw [habs]; exact min_eq_right (by linarith)
        · rw [habs]
          have e : (E - -(J : ℝ)) / 2 = (E + (J : ℝ)) / 2 := by ring
          rw [e]; exact min_eq_left (by linarith)
      have hnat : (round ((sliceMap J E).1 - (sliceMap J E).2)).natAbs = J.natAbs := by
        have h1 : (sliceMap J E).1 - (sliceMap J E).2 = (J : ℝ) := by
          simp only [sliceMap]; ring
        rw [h1, round_intCast]
      have hDj : ((J.natAbs : ℕ) : ℝ) = |(J : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      have hnu : nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E) =
          h8Shift a Φ (6 * nuTildeK a) (3 * nuTildeK a) J.natAbs
            (Real.sqrt ((E - |(J : ℝ)|) / 2 / (2 * a))) := by
        rw [nuTildeHn_spinEvalT, hnat, hminEq]
      have hb' : Real.sqrt ((E - |(J : ℝ)|) / 2 / (2 * a)) ≤ r / 4 := by
        rw [← hminEq]; exact hb
      have hJa : (J.natAbs : ℝ) / (2 * a) ≤ 1 := by
        rw [div_le_one (by positivity), hDj]
        have := abs_nonneg (J : ℝ)
        linarith
      have hL := hL18 (a := a) ha100 (N := 6 * nuTildeK a) (M := 3 * nuTildeK a)
        (j := J.natAbs) (dvd_mul_right 6 _) (by omega) (by omega)
        (by push_cast; linarith) hJa hΦ (b' := Real.sqrt ((E - |(J : ℝ)|) / 2 / (2 * a)))
        (Real.sqrt_nonneg _) hb'
      rw [h8F_eq_shift_real ha0 hΦ, Complex.norm_real, Real.norm_eq_abs] at hL
      have hW := l6_weight_identity (a := a) (m := (E - |(J : ℝ)|) / 2) (D := |(J : ℝ)|)
        ha0 hm0 (abs_nonneg _)
      rw [hDj] at hL
      rw [hW] at hL
      have hmax : 2 ≤ E + (J : ℝ) ∨ 2 ≤ E - (J : ℝ) := by
        by_contra hcon
        push Not at hcon
        linarith [hcon.1, hcon.2]
      have hρ := rhoV_le_exp (a := a) (E := E) (J := J) hA2 hJE
      have hG := nuTildeG_mul_le_rhoV (a := a) (E := E) (J := J) hA2 hJE hmax
      have hexp_eq : 2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
          2 * π * Real.sqrt (2 * a * ((E - J) / 2)) =
          2 * π * (Real.sqrt (2 * a * ((E - |(J : ℝ)|) / 2 + |(J : ℝ)|)) +
            Real.sqrt (2 * a * ((E - |(J : ℝ)|) / 2))) := by
        rcases abs_cases (J : ℝ) with ⟨habs, hJnn⟩ | ⟨habs, hJneg⟩
        · rw [habs]
          have e1 : (E - (J : ℝ)) / 2 + (J : ℝ) = (E + (J : ℝ)) / 2 := by ring
          rw [e1]; ring
        · rw [habs]
          have e1 : (E - -(J : ℝ)) / 2 + -(J : ℝ) = (E - (J : ℝ)) / 2 := by ring
          have e2 : (E - -(J : ℝ)) / 2 = (E + (J : ℝ)) / 2 := by ring
          rw [e1, e2]; ring
      rw [hexp_eq] at hρ
      have hdens : nuTildeDens a (sliceMap J E) ≤ 64 * π ^ 4 * E *
          Real.exp (2 * π * (Real.sqrt (2 * a * ((E - |(J : ℝ)|) / 2 + |(J : ℝ)|)) +
            Real.sqrt (2 * a * ((E - |(J : ℝ)|) / 2)))) := by
        have h1 : nuTildeDens a (sliceMap J E) =
            nuTildeG a ((E + J) / 2) * nuTildeG a ((E - J) / 2) := rfl
        rw [h1]
        have h2 : 2 * rhoV a E J ≤ 2 * (32 * π ^ 4 * E *
            Real.exp (2 * π * (Real.sqrt (2 * a * ((E - |(J : ℝ)|) / 2 + |(J : ℝ)|)) +
              Real.sqrt (2 * a * ((E - |(J : ℝ)|) / 2))))) :=
          mul_le_mul_of_nonneg_left hρ zero_le_two
        nlinarith [hG, h2]
      have hH : |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E)| *
          Real.exp (2 * π * (Real.sqrt (2 * a * ((E - |(J : ℝ)|) / 2 + |(J : ℝ)|)) +
            Real.sqrt (2 * a * ((E - |(J : ℝ)|) / 2)))) ≤ Bnd := by
        rw [hnu]; exact hL
      rw [hF, Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E)| *
            nuTildeDens a (sliceMap J E)
          ≤ |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E)| *
            (64 * π ^ 4 * E *
              Real.exp (2 * π * (Real.sqrt (2 * a * ((E - |(J : ℝ)|) / 2 + |(J : ℝ)|)) +
                Real.sqrt (2 * a * ((E - |(J : ℝ)|) / 2))))) :=
            mul_le_mul_of_nonneg_left hdens (abs_nonneg _)
        _ = 64 * π ^ 4 * E * (|nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a)
              (sliceMap J E)| * Real.exp (2 * π * (Real.sqrt (2 * a * ((E - |(J : ℝ)|) / 2 +
                |(J : ℝ)|)) + Real.sqrt (2 * a * ((E - |(J : ℝ)|) / 2))))) := by ring
        _ ≤ 64 * π ^ 4 * E * Bnd := mul_le_mul_of_nonneg_left hH (by positivity)
        _ ≤ 64 * π ^ 4 * T * Bnd := by gcongr
    · rw [hF, Set.indicator_of_notMem hmem, zero_mul]
      exact zero_le
  have hc0 : 0 ≤ 64 * π ^ 4 * T * Bnd :=
    mul_nonneg (mul_nonneg (by positivity) hT0.le) hBnd0
  have key := lintegral_nuTildeV_le_of_slice (a := a) (T := T) (c := 64 * π ^ 4 * T * Bnd)
    hc0 hT0 hFm hslice
  have hLHS : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T} ∩ SIV,
      ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
        ∂(nuTildeV a) =
      ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, F p ∂(nuTildeV a) := by
    rw [hF, setLIntegral_indicator hSIVm, Set.inter_comm]
  have hceil : (⌈T⌉₊ : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one hT0.le).le
  have hP : 2 * (⌈T⌉₊ : ℝ) + 1 ≤ 7 * a := by linarith
  have hTT : T * T ≤ 4 * a ^ 2 := by nlinarith
  have hX0 : 0 ≤ a ^ p * Real.exp (-c * a) := by positivity
  have hq : a ^ 3 * (a ^ p * Real.exp (-c * a)) ≤ (a ^ 20)⁻¹ := by
    have h1 : a ^ 3 * (a ^ p * Real.exp (-c * a)) =
        (a ^ (p + 23) * Real.exp (-c * a)) * (a ^ 20)⁻¹ := by
      rw [pow_add]
      field_simp
    rw [h1]
    exact mul_le_of_le_one_left (by positivity) (hexp a ha2')
  have hK : 0 ≤ 64 * π ^ 4 * C0 * M * (a ^ p * Real.exp (-c * a)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC0.le) hM0) hX0
  have hnum : 64 * π ^ 4 * T * Bnd * T * (2 * (⌈T⌉₊ : ℝ) + 1) ≤
      1792 * π ^ 4 * C0 * (a ^ 20)⁻¹ * M := by
    calc 64 * π ^ 4 * T * Bnd * T * (2 * (⌈T⌉₊ : ℝ) + 1)
        = (64 * π ^ 4 * C0 * M * (a ^ p * Real.exp (-c * a))) * (T * T) *
            (2 * (⌈T⌉₊ : ℝ) + 1) := by rw [hBnd]; ring
      _ ≤ (64 * π ^ 4 * C0 * M * (a ^ p * Real.exp (-c * a))) * (4 * a ^ 2) * (7 * a) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hTT hK) hP (by positivity)
            (mul_nonneg hK (by positivity))
      _ = 1792 * π ^ 4 * C0 * M * (a ^ 3 * (a ^ p * Real.exp (-c * a))) := by ring
      _ ≤ 1792 * π ^ 4 * C0 * M * (a ^ 20)⁻¹ :=
          mul_le_mul_of_nonneg_left hq (mul_nonneg (mul_nonneg (by positivity) hC0.le) hM0)
      _ = 1792 * π ^ 4 * C0 * (a ^ 20)⁻¹ * M := by ring
  calc ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T} ∩ SIV,
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
          ∂(nuTildeV a)
      = ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, F p ∂(nuTildeV a) := hLHS
    _ ≤ ENNReal.ofReal (64 * π ^ 4 * T * Bnd * T * (2 * (⌈T⌉₊ : ℝ) + 1)) := key
    _ ≤ ENNReal.ofReal (1792 * π ^ 4 * C0 * (a ^ 20)⁻¹ * M) := ENNReal.ofReal_le_ofReal hnum


lemma l6_cube_root {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma l6_rpow_two_thirds {x : ℝ} (hx : 0 ≤ x) : x ^ ((2 : ℝ) / 3) = (x ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- The spin-`j` slice region of the range (i) (`Δ ≤ 5·10⁻⁵`, `j > J_max`, `b' > ρ`, `t ≥ 2`). -/
def l6RegI (K1 C1 ρ a T : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2 ∧ p.1 + p.2 < T ∧ 2 ≤ p.1 + p.2 ∧
    ρ < Real.sqrt (min p.1 p.2 / (2 * a)) ∧ l6Jmax C1 a < (round (p.1 - p.2)).natAbs ∧
    ((round (p.1 - p.2)).natAbs : ℝ) / (2 * a) ≤ 1 / 20000}


lemma measurableSet_l6RegI (K1 C1 ρ a T : ℝ) : MeasurableSet (l6RegI K1 C1 ρ a T) := by
  have hn : Measurable (fun p : ℝ × ℝ => (((round (p.1 - p.2)).natAbs : ℕ) : ℝ)) :=
    measurable_natAbs_round_sub
  have hsq : Measurable (fun p : ℝ × ℝ => Real.sqrt (min p.1 p.2 / (2 * a))) := by fun_prop
  have hEq : l6RegI K1 C1 ρ a T =
      {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 < T} ∩
      {p : ℝ × ℝ | 2 ≤ p.1 + p.2} ∩ {p : ℝ × ℝ | ρ < Real.sqrt (min p.1 p.2 / (2 * a))} ∩
      {p : ℝ × ℝ | ((l6Jmax C1 a : ℕ) : ℝ) < (((round (p.1 - p.2)).natAbs : ℕ) : ℝ)} ∩
      {p : ℝ × ℝ | (((round (p.1 - p.2)).natAbs : ℕ) : ℝ) / (2 * a) ≤ 1 / 20000} := by
    ext p
    simp only [l6RegI, Set.mem_ofPred_eq, mem_inter_iff, Nat.cast_lt]
    tauto
  rw [hEq]
  exact (((((measurableSet_le measurable_const (measurable_fst.add measurable_snd)).inter
    (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)).inter
    (measurableSet_le measurable_const (measurable_fst.add measurable_snd))).inter
    (measurableSet_lt measurable_const hsq)).inter
    (measurableSet_lt measurable_const hn)).inter
    (measurableSet_le (hn.div_const _) measurable_const)

set_option maxHeartbeats 1600000 in
/-- **Range (i) of Lemma L.6 (proved from `spinZ_scaledTip_poly_full`).** On the Airy window
`Δ = j/(2a) ≤ 5·10⁻⁵`, `j > J_max`, the absolute mass of `H_n` against `dν̃_V` on `l6RegI` is
`O(a^{-20}) M[Φ]`, for `T` in the window `|T - κ_* a| ≤ CT a^{1/3}`. The constant `C₁` (the box
cut) is chosen from the scaled-tip constants. -/
theorem l6_rangeI (E : SpinZEnclosures) {K1 CT : ℝ} (hK1 : 0 < K1) (hCT : 0 ≤ CT) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∃ a0 C : ℝ, 0 < C ∧ ∀ a : ℝ, a0 ≤ a → ∀ ρ T : ℝ,
      |T - kappaStar * a| ≤ CT * a ^ ((1 : ℝ) / 3) → 0 < T → T ≤ 2 * a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
        ∫⁻ p in l6RegI K1 C1 ρ a T,
            ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
          ∂(nuTildeV a)
        ≤ ENNReal.ofReal (C * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
  obtain ⟨Cs, ε, c, m, hCs, hε, hc, hsc⟩ := spinZ_scaledTip_poly_full E
  obtain ⟨a1, ha1, hK⟩ := l6_eventually_K
  have hκ : 0 < kappaStar - 1 / 100 := by linarith [kappaStar_sub_pos]
  set β0 : ℝ := Real.sqrt ((kappaStar - 1 / 100) / 4) with hβ0def
  have hβ0 : 0 < β0 := Real.sqrt_pos.2 (div_pos hκ (by norm_num))
  set Q : ℝ := 4 * (K1 + CT) / (β0 * ε ^ 2) with hQdef
  have hQ0 : 0 ≤ Q := by rw [hQdef]; positivity
  set C1 : ℝ := 1 + Real.sqrt Q + (240 + 16 * (m : ℝ)) / c with hC1def
  have hC1 : 0 < C1 := by rw [hC1def]; positivity
  refine ⟨C1, hC1, a1, 1792 * π ^ 4 * Cs * 4 ^ m, by positivity, fun a ha ρ T hTw hT0 hT2 Φ hΦ => ?_⟩
  have ha100 : (100 : ℝ) ≤ a := le_trans ha1 ha
  have ha0 : 0 < a := by linarith
  have ha1le : (1 : ℝ) ≤ a := by linarith
  have hA2 : (2 : ℝ) ≤ a := by linarith
  obtain ⟨hK1N, h9⟩ := hK a ha
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha1le
  have hlog1 : 1 ≤ Real.log a := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  -- the cube roots `t = a^{1/3}`, `s = (log a)^{1/3}`
  set t : ℝ := a ^ ((1 : ℝ) / 3) with htdef
  set s : ℝ := (Real.log a) ^ ((1 : ℝ) / 3) with hsdef
  have ht3 : t ^ 3 = a := l6_cube_root ha0.le
  have hs3 : s ^ 3 = Real.log a := l6_cube_root hlog0
  have ht1 : 1 ≤ t := Real.one_le_rpow ha1le (by norm_num)
  have hs1 : 1 ≤ s := Real.one_le_rpow hlog1 (by norm_num)
  have hL2 : (Real.log a) ^ ((2 : ℝ) / 3) = s ^ 2 := l6_rpow_two_thirds hlog0
  have hLow : l6Low K1 a = kappaStar * a - K1 * t * s ^ 2 := by
    unfold l6Low
    rw [hL2, ← htdef]
  have hJ : C1 * t ^ 2 * s ≤ (l6Jmax C1 a : ℝ) := by
    unfold l6Jmax
    have e : a ^ ((2 : ℝ) / 3) = t ^ 2 := by rw [htdef, l6_rpow_two_thirds ha0.le]
    rw [e, hsdef]
    exact Nat.le_ceil _
  have hCT' : |T - kappaStar * a| ≤ CT * t := by rw [htdef]; exact hTw
  set Bs : ℝ := Cs * 4 ^ m * (a ^ 24)⁻¹ * ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) with hBs
  have hM0 : 0 ≤ ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have hBs0 : 0 ≤ Bs := by
    rw [hBs]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCs.le (by positivity))
      (by positivity)) hM0
  have hΦc : Continuous (spinEvalT Φ) := continuous_spinEvalT hΦ
  set F : ℝ × ℝ → ENNReal := (l6RegI K1 C1 ρ a T).indicator
    (fun p => ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|)
    with hF
  have hHm : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) q| :=
    (((measurable_nuTildeHn a (6 * nuTildeK a) (3 * nuTildeK a) hΦc.measurable).abs).ennreal_ofReal)
  have hFm : Measurable F := hHm.indicator (measurableSet_l6RegI K1 C1 ρ a T)
  have hslice : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → E < T →
      F (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E)) ≤
        ENNReal.ofReal (64 * π ^ 4 * T * Bs) := by
    intro J E hJE hET
    by_cases hmem : sliceMap J E ∈ l6RegI K1 C1 ρ a T
    · have hmem0 := hmem
      simp only [l6RegI, Set.mem_ofPred_eq] at hmem0
      obtain ⟨hlow, _, h2, hρb, hjm, hΔ⟩ := hmem0
      have hsumE : (sliceMap J E).1 + (sliceMap J E).2 = E := by
        simp only [sliceMap]; ring
      have hE2 : 2 ≤ E := by linarith
      have hm0 : 0 ≤ (E - |(J : ℝ)|) / 2 := by linarith
      have hminEq : min (sliceMap J E).1 (sliceMap J E).2 = (E - |(J : ℝ)|) / 2 := by
        simp only [sliceMap]
        rcases abs_cases (J : ℝ) with ⟨habs, hJnn⟩ | ⟨habs, hJneg⟩
        · rw [habs]; exact min_eq_right (by linarith)
        · rw [habs]
          have e : (E - -(J : ℝ)) / 2 = (E + (J : ℝ)) / 2 := by ring
          rw [e]; exact min_eq_left (by linarith)
      have hnat : (round ((sliceMap J E).1 - (sliceMap J E).2)).natAbs = J.natAbs := by
        have h1 : (sliceMap J E).1 - (sliceMap J E).2 = (J : ℝ) := by
          simp only [sliceMap]; ring
        rw [h1, round_intCast]
      have hDj : ((J.natAbs : ℕ) : ℝ) = |(J : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      -- `x = |J|` and the lower bound on `x`
      have hx_gt : C1 * t ^ 2 * s < |(J : ℝ)| := by
        have h1 : (l6Jmax C1 a : ℝ) < ((round ((sliceMap J E).1 - (sliceMap J E).2)).natAbs : ℝ) :=
          by exact_mod_cast hjm
        rw [hnat, hDj] at h1
        linarith
      have hx1 : 1 ≤ |(J : ℝ)| := by
        have h1 : 1 ≤ J.natAbs := by
          have h3 : l6Jmax C1 a < (round ((sliceMap J E).1 - (sliceMap J E).2)).natAbs := hjm
          rw [hnat] at h3
          omega
        rw [← hDj]
        exact_mod_cast h1
      set x : ℝ := |(J : ℝ)| with hxdef
      set Δ : ℝ := (J.natAbs : ℝ) / (2 * a) with hΔdef
      have hΔx : Δ = x / (2 * a) := by rw [hΔdef, hDj]
      have hΔ0 : 0 < Δ := by rw [hΔx]; exact div_pos (by linarith) (by positivity)
      have hΔle : Δ ≤ 1 / 20000 := by
        have h := hΔ
        rw [hnat, hDj] at h
        rw [hΔdef, hDj]; exact h
      have ha_t : a = t ^ 3 := ht3.symm
      -- the window: `|b - b_t| ≤ ε² Δ²/4`
      set b : ℝ := Real.sqrt ((E - x) / 2 / (2 * a)) with hbdef
      have hb0 : 0 ≤ b := Real.sqrt_nonneg _
      have hb2 : b ^ 2 = (E - x) / 2 / (2 * a) :=
        Real.sq_sqrt (div_nonneg hm0 (by positivity))
      have hκΔ : 0 ≤ kappaStar - 2 * Δ := by linarith
      set bt : ℝ := btOf kappaStar Δ with hbtdef
      have hbt2 : bt = Real.sqrt ((kappaStar - 2 * Δ) / 4) := by
        rw [hbtdef]; unfold btOf; rw [max_eq_right hκΔ]
      have hβ0 : 0 < Real.sqrt ((kappaStar - 1 / 100) / 4) := by
        exact Real.sqrt_pos.2 (div_pos (by linarith) (by norm_num))
      have hbt_lo : Real.sqrt ((kappaStar - 1 / 100) / 4) ≤ bt := by
        rw [hbt2]; exact Real.sqrt_le_sqrt (by linarith)
      have hbt0 : 0 < bt := lt_of_lt_of_le hβ0 hbt_lo
      have hbt2' : bt ^ 2 = (kappaStar - 2 * Δ) / 4 := by
        rw [hbt2]; exact Real.sq_sqrt (by linarith)
      have hdiff : b ^ 2 - bt ^ 2 = (E - kappaStar * a) / (4 * a) := by
        rw [hb2, hbt2', hΔx]; field_simp; ring
      have hElow : kappaStar * a - K1 * t * s ^ 2 ≤ E := by
        rw [hsumE] at hlow; rw [← hLow]; exact hlow
      have hEup : E - kappaStar * a < CT * t := by
        have := (abs_le.1 hCT').2
        linarith
      have hEabs : |E - kappaStar * a| ≤ (K1 * s ^ 2 + CT) * t := by
        have ht0 : 0 ≤ t := by linarith
        have e1 : (K1 * s ^ 2 + CT) * t = K1 * t * s ^ 2 + CT * t := by ring
        have f1 : 0 ≤ CT * t := mul_nonneg hCT ht0
        have f2 : 0 ≤ K1 * t * s ^ 2 := by
          have := mul_nonneg (mul_nonneg hK1.le ht0) (sq_nonneg s); linarith
        rw [abs_le]
        constructor <;> linarith
      have hprod : |b - bt| * (b + bt) = |(E - kappaStar * a) / (4 * a)| := by
        rw [← hdiff, ← abs_of_nonneg (add_nonneg hb0 hbt0.le), ← abs_mul]
        congr 1; ring
      have hwin_pre : |b - bt| * Real.sqrt ((kappaStar - 1 / 100) / 4) ≤
          (K1 * s ^ 2 + CT) * t / (4 * a) := by
        have h3 : Real.sqrt ((kappaStar - 1 / 100) / 4) ≤ b + bt := by linarith
        have h4 : |b - bt| * Real.sqrt ((kappaStar - 1 / 100) / 4) ≤ |b - bt| * (b + bt) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        have h5 : |(E - kappaStar * a) / (4 * a)| = |E - kappaStar * a| / (4 * a) := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * a)]
        rw [hprod, h5] at h4
        have h6 : |E - kappaStar * a| / (4 * a) ≤ (K1 * s ^ 2 + CT) * t / (4 * a) :=
          div_le_div_of_nonneg_right hEabs (by positivity)
        linarith
      -- `Δ > C₁ s/(2t)`: from `x > C₁ t² s`
      have hxΔ : C1 * s < 2 * t * Δ := by
        rw [hΔx]
        rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
        rw [ha_t]
        have e : C1 * s * (2 * t ^ 3) = 2 * t * (C1 * t ^ 2 * s) := by ring
        rw [e]
        exact mul_lt_mul_of_pos_left hx_gt (by linarith)
      have hkey1 : 4 * (K1 * s ^ 2 + CT) ≤ β0 * ε ^ 2 * C1 ^ 2 * s ^ 2 := by
        have hC1sq : Q ≤ C1 ^ 2 := by
          have h1 : Real.sqrt Q ≤ C1 := by
            rw [hC1def]
            have : (0:ℝ) ≤ (240 + 16 * (m : ℝ)) / c := by positivity
            linarith
          have h2 : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ0
          have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg Q) h1 2
          rw [h2] at h3
          exact h3
        have hQeq : β0 * ε ^ 2 * Q = 4 * (K1 + CT) := by
          rw [hQdef]; field_simp
        have hβε : 0 ≤ β0 * ε ^ 2 := by positivity
        have h1 : 4 * (K1 + CT) ≤ β0 * ε ^ 2 * C1 ^ 2 := by
          rw [← hQeq]; exact mul_le_mul_of_nonneg_left hC1sq hβε
        have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
        have h2 : CT * 1 ≤ CT * s ^ 2 := mul_le_mul_of_nonneg_left hs2 hCT
        have h3 : 4 * (K1 * s ^ 2 + CT) ≤ 4 * (K1 + CT) * s ^ 2 := by
          have e : 4 * (K1 + CT) * s ^ 2 = 4 * K1 * s ^ 2 + 4 * (CT * s ^ 2) := by ring
          linarith
        have h4 : 4 * (K1 + CT) * s ^ 2 ≤ β0 * ε ^ 2 * C1 ^ 2 * s ^ 2 := by
          have := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
          linarith
        linarith
      have hwin_real : |b - bt| ≤ ε ^ 2 * Δ ^ 2 / 4 := by
        have hA : (K1 * s ^ 2 + CT) / t ^ 2 ≤ β0 * ε ^ 2 * Δ ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          have h3 : (C1 * s) ^ 2 < (2 * t * Δ) ^ 2 :=
            pow_lt_pow_left₀ hxΔ (by positivity) two_ne_zero
          have h3' : C1 ^ 2 * s ^ 2 < (2 * t * Δ) ^ 2 := by rw [← mul_pow]; exact h3
          have hpos' : 0 < β0 * ε ^ 2 := by positivity
          have h5 : β0 * ε ^ 2 * (C1 ^ 2 * s ^ 2) < β0 * ε ^ 2 * (2 * t * Δ) ^ 2 :=
            mul_lt_mul_of_pos_left h3' hpos'
          have e1 : β0 * ε ^ 2 * (2 * t * Δ) ^ 2 = 4 * (β0 * ε ^ 2 * Δ ^ 2 * t ^ 2) := by ring
          have e2 : β0 * ε ^ 2 * C1 ^ 2 * s ^ 2 = β0 * ε ^ 2 * (C1 ^ 2 * s ^ 2) := by ring
          linarith
        have hq : (K1 * s ^ 2 + CT) * t / (4 * a) = (K1 * s ^ 2 + CT) / t ^ 2 / 4 := by
          rw [ha_t]; field_simp
        have hpos : 0 < Real.sqrt ((kappaStar - 1 / 100) / 4) := hβ0
        have hbound : |b - bt| * Real.sqrt ((kappaStar - 1 / 100) / 4) ≤
            ε ^ 2 * Δ ^ 2 / 4 * Real.sqrt ((kappaStar - 1 / 100) / 4) := by
          rw [hq] at hwin_pre
          have : (K1 * s ^ 2 + CT) / t ^ 2 / 4 ≤ β0 * ε ^ 2 * Δ ^ 2 / 4 := by linarith
          have e : β0 * ε ^ 2 * Δ ^ 2 / 4 = ε ^ 2 * Δ ^ 2 / 4 * β0 := by ring
          linarith
        exact le_of_mul_le_mul_right hbound hpos
      -- the scaled tip (`spinZ_scaledTip_poly_full`, `δ = 0`, `d = Δ²`)
      have hwinC : ‖(b : ℂ) - ((btOf (kappaStar - 0) Δ : ℝ) : ℂ)‖ ≤ ε ^ 2 * (0 + Δ ^ 2) / 4 := by
        rw [sub_zero, zero_add, ← hbtdef, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        exact hwin_real
      have hd : (0 : ℝ) < 0 + Δ ^ 2 := by positivity
      have tip := hsc (a := a) (N := 6 * nuTildeK a) (μ := 3 * nuTildeK a) (j := J.natAbs)
        (Φ := Φ) (δ := 0) (Δ := Δ) (d := 0 + Δ ^ 2) ha100 (dvd_mul_right 6 _) (by omega)
        (by omega) (by push_cast; linarith) hΦ rfl le_rfl (by norm_num) hΔle rfl hd hwinC
      rw [norm_tipRow, h8F_eq_shift_real ha0 hΦ, Complex.norm_real, Real.norm_eq_abs,
        spinLC_ofReal hΔ0.le hb0] at tip
      have hx0 : 0 ≤ x := by linarith
      have hW : 12 * a * spinL Δ b = 2 * π * (Real.sqrt (2 * a * ((E - x) / 2 + x)) +
          Real.sqrt (2 * a * ((E - x) / 2))) := by
        rw [hΔx]
        exact l6_weight_identity ha0 hm0 hx0
      rw [hW] at tip
      have hsq : Real.sqrt (0 + Δ ^ 2) = Δ := by rw [zero_add]; exact Real.sqrt_sq hΔ0.le
      rw [hsq, zero_add] at tip
      -- decay: `c a Δ³ ≥ (30 + 2m) log a`
      have h8 : 8 * a ^ 2 * (a * Δ ^ 3) = x ^ 3 := by
        rw [hΔx]; field_simp
        ring
      have hx3 : (C1 * t ^ 2 * s) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hx_gt.le 3
      have hcube : (C1 * t ^ 2 * s) ^ 3 = C1 ^ 3 * a ^ 2 * Real.log a := by
        rw [← hs3, ha_t]; ring
      have h9' : C1 ^ 3 * Real.log a ≤ 8 * (a * Δ ^ 3) := by
        have hA2 : 0 < a ^ 2 := by positivity
        have h1 : a ^ 2 * (C1 ^ 3 * Real.log a) ≤ a ^ 2 * (8 * (a * Δ ^ 3)) := by
          have e : a ^ 2 * (8 * (a * Δ ^ 3)) = x ^ 3 := by rw [← h8]; ring
          rw [e]
          calc a ^ 2 * (C1 ^ 3 * Real.log a) = C1 ^ 3 * a ^ 2 * Real.log a := by ring
            _ = (C1 * t ^ 2 * s) ^ 3 := hcube.symm
            _ ≤ x ^ 3 := hx3
        exact le_of_mul_le_mul_left h1 hA2
      have hC1ge1 : 1 ≤ C1 := by
        have h0 : 0 ≤ (240 + 16 * (m : ℝ)) / c := by positivity
        rw [hC1def]; linarith [Real.sqrt_nonneg Q]
      have hcC1 : 240 + 16 * (m : ℝ) ≤ c * C1 := by
        have e : c * ((240 + 16 * (m : ℝ)) / c) = 240 + 16 * (m : ℝ) := by
          field_simp
        have h' : (240 + 16 * (m : ℝ)) / c ≤ C1 := by
          rw [hC1def]; linarith [Real.sqrt_nonneg Q]
        calc 240 + 16 * (m : ℝ) = c * ((240 + 16 * (m : ℝ)) / c) := e.symm
          _ ≤ c * C1 := mul_le_mul_of_nonneg_left h' hc.le
      have hC1cube : C1 ≤ C1 ^ 3 := by
        calc C1 = C1 * 1 := (mul_one C1).symm
          _ ≤ C1 * C1 ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hC1ge1) (by linarith)
          _ = C1 ^ 3 := by ring
      have hcC : (30 + 2 * (m : ℝ)) * 8 ≤ c * C1 ^ 3 := by
        calc (30 + 2 * (m : ℝ)) * 8 = 240 + 16 * (m : ℝ) := by ring
          _ ≤ c * C1 := hcC1
          _ ≤ c * C1 ^ 3 := mul_le_mul_of_nonneg_left hC1cube hc.le
      have hdecay : (30 + 2 * (m : ℝ)) * Real.log a ≤ c * a * (Δ ^ 2 * Δ) := by
        have h10 : c * (C1 ^ 3 * Real.log a) ≤ c * (8 * (a * Δ ^ 3)) :=
          mul_le_mul_of_nonneg_left h9' hc.le
        have h11 : (30 + 2 * (m : ℝ)) * 8 * Real.log a ≤ c * C1 ^ 3 * Real.log a :=
          mul_le_mul_of_nonneg_right hcC hlog0
        have e1 : c * (8 * (a * Δ ^ 3)) = 8 * (c * a * (Δ ^ 2 * Δ)) := by ring
        have e2 : c * (C1 ^ 3 * Real.log a) = c * C1 ^ 3 * Real.log a := by ring
        linarith
      have hexpA : Real.exp (-(c * a * (Δ ^ 2 * Δ))) ≤ (a ^ (30 + 2 * m))⁻¹ := by
        have hpow : a ^ (30 + 2 * m) = Real.exp (((30 + 2 * m : ℕ) : ℝ) * Real.log a) := by
          rw [Real.exp_nat_mul, Real.exp_log ha0]
        rw [hpow, ← Real.exp_neg]
        apply Real.exp_le_exp.2
        push_cast
        linarith
      -- `(Δ²)^{-m} ≤ (4a²)^m`, from `x ≥ 1`
      have hinv : ((Δ ^ 2) ^ m)⁻¹ ≤ (4 * a ^ 2) ^ m := by
        rw [← inv_pow]
        apply pow_le_pow_left₀ (by positivity)
        have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
        rw [hΔx, div_pow, inv_div, div_le_iff₀ (by positivity)]
        calc (2 * a) ^ 2 = 4 * a ^ 2 * 1 := by ring
          _ ≤ 4 * a ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left hx2 (by positivity)
      have hM0' : 0 ≤ ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) := hM0
      have hstep : Cs * a ^ 6 * ((Δ ^ 2) ^ m)⁻¹ * Real.exp (-(c * a * (Δ ^ 2 * Δ))) *
          (∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a)) ≤
          Cs * a ^ 6 * (4 * a ^ 2) ^ m * (a ^ (30 + 2 * m))⁻¹ *
            (∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a)) := by
        apply mul_le_mul_of_nonneg_right _ hM0'
        apply mul_le_mul _ hexpA (Real.exp_nonneg _)
          (mul_nonneg (mul_nonneg hCs.le (by positivity)) (by positivity))
        exact mul_le_mul_of_nonneg_left hinv (mul_nonneg hCs.le (by positivity))
      have hEq : Cs * a ^ 6 * (4 * a ^ 2) ^ m * (a ^ (30 + 2 * m))⁻¹ *
          (∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a)) = Bs := by
        rw [hBs, show a ^ (30 + 2 * m) = a ^ 6 * a ^ 24 * (a ^ 2) ^ m by ring, mul_pow]
        field_simp
      have hHB : |h8Shift a Φ (6 * nuTildeK a) (3 * nuTildeK a) J.natAbs b| *
          Real.exp (2 * π * (Real.sqrt (2 * a * ((E - x) / 2 + x)) +
            Real.sqrt (2 * a * ((E - x) / 2)))) ≤ Bs :=
        le_trans tip (hstep.trans (le_of_eq hEq))
      have hnu : nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E) =
          h8Shift a Φ (6 * nuTildeK a) (3 * nuTildeK a) J.natAbs b := by
        rw [nuTildeHn_spinEvalT, hnat, hminEq]
      rw [← hnu] at hHB
      have hmax : 2 ≤ E + (J : ℝ) ∨ 2 ≤ E - (J : ℝ) := by
        by_contra hcon
        push Not at hcon
        linarith [hcon.1, hcon.2]
      have hρ := rhoV_le_exp (a := a) (E := E) (J := J) hA2 hJE
      have hG := nuTildeG_mul_le_rhoV (a := a) (E := E) (J := J) hA2 hJE hmax
      have hexp_eq : 2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
          2 * π * Real.sqrt (2 * a * ((E - J) / 2)) =
          2 * π * (Real.sqrt (2 * a * ((E - x) / 2 + x)) + Real.sqrt (2 * a * ((E - x) / 2))) := by
        rcases abs_cases (J : ℝ) with ⟨habs, hJnn⟩ | ⟨habs, hJneg⟩
        · rw [hxdef, habs]
          have e1 : (E - (J : ℝ)) / 2 + (J : ℝ) = (E + (J : ℝ)) / 2 := by ring
          rw [e1]; ring
        · rw [hxdef, habs]
          have e1 : (E - -(J : ℝ)) / 2 + -(J : ℝ) = (E - (J : ℝ)) / 2 := by ring
          have e2 : (E - -(J : ℝ)) / 2 = (E + (J : ℝ)) / 2 := by ring
          rw [e1, e2]; ring
      rw [hexp_eq] at hρ
      have hdens : nuTildeDens a (sliceMap J E) ≤ 64 * π ^ 4 * E *
          Real.exp (2 * π * (Real.sqrt (2 * a * ((E - x) / 2 + x)) +
            Real.sqrt (2 * a * ((E - x) / 2)))) := by
        have h1 : nuTildeDens a (sliceMap J E) =
            nuTildeG a ((E + J) / 2) * nuTildeG a ((E - J) / 2) := rfl
        rw [h1]
        have h2 : 2 * rhoV a E J ≤ 2 * (32 * π ^ 4 * E *
            Real.exp (2 * π * (Real.sqrt (2 * a * ((E - x) / 2 + x)) +
              Real.sqrt (2 * a * ((E - x) / 2))))) :=
          mul_le_mul_of_nonneg_left hρ zero_le_two
        linarith [hG, h2]
      rw [hF, Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hEnn : 0 ≤ 64 * π ^ 4 * E := by positivity
      calc |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E)| *
            nuTildeDens a (sliceMap J E)
          ≤ |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E)| *
            (64 * π ^ 4 * E * Real.exp (2 * π * (Real.sqrt (2 * a * ((E - x) / 2 + x)) +
              Real.sqrt (2 * a * ((E - x) / 2))))) :=
            mul_le_mul_of_nonneg_left hdens (abs_nonneg _)
        _ = 64 * π ^ 4 * E * (|nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a)
              (sliceMap J E)| * Real.exp (2 * π * (Real.sqrt (2 * a * ((E - x) / 2 + x)) +
                Real.sqrt (2 * a * ((E - x) / 2))))) := by ring
        _ ≤ 64 * π ^ 4 * E * Bs := mul_le_mul_of_nonneg_left hHB hEnn
        _ ≤ 64 * π ^ 4 * T * Bs := by
            have : E ≤ T := hET.le
            have hpi : 0 ≤ 64 * π ^ 4 := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hpi) hBs0
    · rw [hF, Set.indicator_of_notMem hmem, zero_mul]
      exact zero_le
  have hc0 : 0 ≤ 64 * π ^ 4 * T * Bs := mul_nonneg (mul_nonneg (by positivity) hT0.le) hBs0
  have key := lintegral_nuTildeV_le_of_slice (a := a) (T := T) (c := 64 * π ^ 4 * T * Bs)
    hc0 hT0 hFm hslice
  have hsub : l6RegI K1 C1 ρ a T ⊆ {p : ℝ × ℝ | p.1 + p.2 < T} := fun p hp => hp.2.1
  have hLHS : ∫⁻ p in l6RegI K1 C1 ρ a T,
      ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
        ∂(nuTildeV a) =
      ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, F p ∂(nuTildeV a) := by
    rw [hF, setLIntegral_indicator (measurableSet_l6RegI K1 C1 ρ a T),
      Set.inter_eq_left.2 hsub]
  have hTT : T * T ≤ 4 * a ^ 2 := by
    have := mul_le_mul hT2 hT2 hT0.le (by linarith)
    nlinarith [this]
  have hceil : (⌈T⌉₊ : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one hT0.le).le
  have hP : 2 * (⌈T⌉₊ : ℝ) + 1 ≤ 7 * a := by linarith
  have hK' : 0 ≤ 64 * π ^ 4 * Bs := mul_nonneg (by positivity) hBs0
  have hq2 : a ^ 3 * (a ^ 24)⁻¹ ≤ (a ^ 20)⁻¹ := by
    have h4 : a ^ 3 * (a ^ 4)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact pow_le_pow_right₀ ha1le (by norm_num)
    calc a ^ 3 * (a ^ 24)⁻¹ = (a ^ 20)⁻¹ * (a ^ 3 * (a ^ 4)⁻¹) := by
          rw [show a ^ 24 = a ^ 20 * a ^ 4 by ring, mul_inv]; ring
      _ ≤ (a ^ 20)⁻¹ * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (a ^ 20)⁻¹ := mul_one _
  have hnum : 64 * π ^ 4 * T * Bs * T * (2 * (⌈T⌉₊ : ℝ) + 1) ≤
      1792 * π ^ 4 * Cs * 4 ^ m * (a ^ 20)⁻¹ * (∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a)) := by
    calc 64 * π ^ 4 * T * Bs * T * (2 * (⌈T⌉₊ : ℝ) + 1)
        = (64 * π ^ 4 * Bs) * (T * T) * (2 * (⌈T⌉₊ : ℝ) + 1) := by ring
      _ ≤ (64 * π ^ 4 * Bs) * (4 * a ^ 2) * (7 * a) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hTT hK') hP (by positivity)
            (mul_nonneg hK' (by positivity))
      _ = 1792 * π ^ 4 * Cs * 4 ^ m * (∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a)) *
            (a ^ 3 * (a ^ 24)⁻¹) := by rw [hBs]; ring
      _ ≤ 1792 * π ^ 4 * Cs * 4 ^ m * (∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a)) *
            (a ^ 20)⁻¹ := mul_le_mul_of_nonneg_left hq2 (mul_nonneg (mul_nonneg (mul_nonneg
              (by positivity) hCs.le) (by positivity)) hM0)
      _ = 1792 * π ^ 4 * Cs * 4 ^ m * (a ^ 20)⁻¹ *
            (∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a)) := by ring
  calc ∫⁻ p in l6RegI K1 C1 ρ a T,
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
          ∂(nuTildeV a)
      = ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, F p ∂(nuTildeV a) := hLHS
    _ ≤ ENNReal.ofReal (64 * π ^ 4 * T * Bs * T * (2 * (⌈T⌉₊ : ℝ) + 1)) := key
    _ ≤ ENNReal.ofReal (1792 * π ^ 4 * Cs * 4 ^ m * (a ^ 20)⁻¹ *
          (∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a))) := ENNReal.ofReal_le_ofReal hnum


/-- The window: for large `a`, `|T - κ_* a| ≤ CT a^{1/3}` gives `0 < T ≤ 2a`. -/
lemma l6_window {CT : ℝ} (hCT : 0 ≤ CT) : ∃ a0 : ℝ, 1 ≤ a0 ∧ ∀ a : ℝ, a0 ≤ a → ∀ T : ℝ,
    |T - kappaStar * a| ≤ CT * a ^ ((1 : ℝ) / 3) → 0 < T ∧ T ≤ 2 * a := by
  have hκ : 0 < kappaStar := by linarith [kappaStar_sub_pos]
  have hκ1 : kappaStar < 1 := kappaStar_lt_one
  set X : ℝ := max 1 ((CT + 1) / kappaStar) with hX
  have hX1 : 1 ≤ X := le_max_left _ _
  have hXk : (CT + 1) / kappaStar ≤ X := le_max_right _ _
  have hXk' : CT + 1 ≤ kappaStar * X := by
    rw [div_le_iff₀ hκ] at hXk; linarith
  refine ⟨X ^ 3, one_le_pow₀ hX1, fun a ha T hTw => ?_⟩
  have ha0 : 0 < a := by linarith [pow_pos (by linarith : (0 : ℝ) < X) 3]
  set t : ℝ := a ^ ((1 : ℝ) / 3) with htdef
  have ht3 : t ^ 3 = a := l6_cube_root ha0.le
  have ht0 : 0 ≤ t := Real.rpow_nonneg ha0.le _
  have htX : X ≤ t := by
    by_contra hcon
    push Not at hcon
    have : t ^ 3 < X ^ 3 := pow_lt_pow_left₀ hcon ht0 (by norm_num)
    linarith
  have ht2 : CT + 1 ≤ kappaStar * t ^ 2 := by
    have h1 : X ≤ X * t := by nlinarith
    have h2 : X ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) htX 2
    have h3 : kappaStar * X ≤ kappaStar * t ^ 2 := by nlinarith
    have h4 : X ≤ X ^ 2 := by nlinarith
    linarith
  have hT := (abs_le.1 hTw)
  have htpos : 0 < t := by linarith
  have hlow : 0 < kappaStar * a - CT * t := by
    rw [← ht3]
    have : kappaStar * t ^ 3 - CT * t = t * (kappaStar * t ^ 2 - CT) := by ring
    have hp : 0 < t * (kappaStar * t ^ 2 - CT) := mul_pos htpos (by linarith)
    linarith
  constructor
  · linarith [hT.1]
  · have hCT2 : CT * t ≤ a := by
      rw [← ht3]
      have : CT ≤ t ^ 2 := by nlinarith
      nlinarith
    have hka : kappaStar * a ≤ a := by nlinarith
    linarith [hT.2]

/-- **The low-energy bound at `(6K, 3K)`** (`spinnotes:L6` part (a), the first
region; the paper cites `eq:L24a` for `H_n`). Region `{t < max(l6Low, 2)}`. Proved from
`SpinZEnclosures` as `L6LowE_holds` (`SpinZL6LowUncovered`). -/
def L6LowE (K1 : ℝ) : Prop :=
  ∃ a0 C : ℝ, 0 < C ∧ ∀ a : ℝ, a0 ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
    ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < max (l6Low K1 a) 2},
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
          ∂(nuTildeV a)
      ≤ ENNReal.ofReal (C * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))

/-- The range-(ii)/(iii) region `Δ = j/(2a) ∈ (5·10⁻⁵, 0.072]` with `b' > ρ`. -/
def l6RegII (K1 ρ a T : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2 ∧ p.1 + p.2 < T ∧ 2 ≤ p.1 + p.2 ∧
    ρ < Real.sqrt (min p.1 p.2 / (2 * a)) ∧ 1 / 20000 < ((round (p.1 - p.2)).natAbs : ℝ) / (2 * a) ∧
    ((round (p.1 - p.2)).natAbs : ℝ) / (2 * a) ≤ 72 / 1000}

/-- The range-(iii) region `Δ = j/(2a) > 0.072` with `b' > ρ`. -/
def l6RegIII (K1 ρ a T : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2 ∧ p.1 + p.2 < T ∧ 2 ≤ p.1 + p.2 ∧
    ρ < Real.sqrt (min p.1 p.2 / (2 * a)) ∧ 72 / 1000 < ((round (p.1 - p.2)).natAbs : ℝ) / (2 * a)}

/-- **Range (ii)** (`spinnotes:L6` (a), `5·10⁻⁵ ≤ Δ ≤ 0.072`, the `(6K,3K)` box-symbol
range; proved from `SpinZEnclosures` as `l6_rangeII`, `SpinZL6RangeII`). -/
def L6RangeII (CT K1 ρ : ℝ) : Prop :=
  ∃ a0 C : ℝ, 0 < C ∧ ∀ a : ℝ, a0 ≤ a → ∀ T : ℝ, |T - kappaStar * a| ≤ CT * a ^ ((1 : ℝ) / 3) →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∫⁻ p in l6RegII K1 ρ a T,
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a)
        ≤ ENNReal.ofReal (C * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))

/-- **Range (iii)** (`spinnotes:L6` (a), `Δ ≥ 0.072`, the plain-row range; proved from
`SpinZEnclosures` as `l6_rangeIII`, `SpinZL6RangeIII`). -/
def L6RangeIII (CT K1 ρ : ℝ) : Prop :=
  ∃ a0 C : ℝ, 0 < C ∧ ∀ a : ℝ, a0 ≤ a → ∀ T : ℝ, |T - kappaStar * a| ≤ CT * a ^ ((1 : ℝ) / 3) →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∫⁻ p in l6RegIII K1 ρ a T,
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a)
        ≤ ENNReal.ofReal (C * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))

/-- **Range (iv) of Lemma L.6 as a Prop** (proved for some `ρ > 0`, `l6_rangeIV_exists`). -/
def L6RangeIV (ρ : ℝ) : Prop :=
  ∃ a0 C : ℝ, 0 < C ∧ ∀ a : ℝ, a0 ≤ a → ∀ T : ℝ, 0 < T → T ≤ 2 * a →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T} ∩
          {p : ℝ × ℝ | 2 ≤ p.1 + p.2 ∧ Real.sqrt (min p.1 p.2 / (2 * a)) ≤ ρ},
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
          ∂(nuTildeV a)
        ≤ ENNReal.ofReal (C * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))

lemma l6_rangeIV_exists : ∃ ρ : ℝ, 0 < ρ ∧ L6RangeIV ρ := by
  obtain ⟨ρ, hρ, h⟩ := l6_rangeIV
  exact ⟨ρ, hρ, h⟩

/-- The pieces of Lemma L.6(a): the low-energy bound, and ranges (ii), (iii), for a
common `ρ` at which range (iv) holds. Ranges (i) and (iv) are proved in this file. -/
def L6OutsideMissing (CT : ℝ) : Prop :=
  ∃ K1 ρ : ℝ, 0 < K1 ∧ 0 < ρ ∧ L6RangeIV ρ ∧ L6LowE K1 ∧ L6RangeII CT K1 ρ ∧ L6RangeIII CT K1 ρ

lemma l6_lintegral_five {μ : Measure (ℝ × ℝ)} (f : ℝ × ℝ → ENNReal) (A B C D E : Set (ℝ × ℝ)) :
    ∫⁻ p in A ∪ B ∪ C ∪ D ∪ E, f p ∂μ ≤
      ∫⁻ p in A, f p ∂μ + ∫⁻ p in B, f p ∂μ + ∫⁻ p in C, f p ∂μ + ∫⁻ p in D, f p ∂μ +
        ∫⁻ p in E, f p ∂μ := by
  have h1 : ∫⁻ p in A ∪ B ∪ C ∪ D ∪ E, f p ∂μ ≤ ∫⁻ p in A ∪ B ∪ C ∪ D, f p ∂μ +
      ∫⁻ p in E, f p ∂μ := by apply lintegral_union_le
  have h2 : ∫⁻ p in A ∪ B ∪ C ∪ D, f p ∂μ ≤ ∫⁻ p in A ∪ B ∪ C, f p ∂μ + ∫⁻ p in D, f p ∂μ := by
    apply lintegral_union_le
  have h3 : ∫⁻ p in A ∪ B ∪ C, f p ∂μ ≤ ∫⁻ p in A ∪ B, f p ∂μ + ∫⁻ p in C, f p ∂μ := by
    apply lintegral_union_le
  have h4 : ∫⁻ p in A ∪ B, f p ∂μ ≤ ∫⁻ p in A, f p ∂μ + ∫⁻ p in B, f p ∂μ := by
    apply lintegral_union_le
  calc _ ≤ _ := h1
    _ ≤ (∫⁻ p in A ∪ B ∪ C, f p ∂μ + ∫⁻ p in D, f p ∂μ) + ∫⁻ p in E, f p ∂μ :=
        add_le_add h2 le_rfl
    _ ≤ ((∫⁻ p in A ∪ B, f p ∂μ + ∫⁻ p in C, f p ∂μ) + ∫⁻ p in D, f p ∂μ) +
        ∫⁻ p in E, f p ∂μ := add_le_add (add_le_add h3 le_rfl) le_rfl
    _ ≤ (((∫⁻ p in A, f p ∂μ + ∫⁻ p in B, f p ∂μ) + ∫⁻ p in C, f p ∂μ) +
        ∫⁻ p in D, f p ∂μ) + ∫⁻ p in E, f p ∂μ :=
        add_le_add (add_le_add (add_le_add h4 le_rfl) le_rfl) le_rfl
    _ = _ := by ring


lemma l6_ofReal_sum5 {x1 x2 x3 x4 x5 : ℝ} (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) :
    ENNReal.ofReal x1 + ENNReal.ofReal x2 + ENNReal.ofReal x3 + ENNReal.ofReal x4 +
      ENNReal.ofReal x5 = ENNReal.ofReal (x1 + x2 + x3 + x4 + x5) := by
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (by linarith) h3,
    ← ENNReal.ofReal_add (by linarith) h4, ← ENNReal.ofReal_add (by linarith) h5]

/-- **Lemma L.6(a) from `L6OutsideMissing`.** Ranges (i) and (iv) are proved here; the outside
region `{t < T} \ box` is covered by the low-energy region, range (iv), and ranges (i), (ii), (iii),
each with its `O(a^{-20})` bound. -/
theorem l6_outside_of_missing (E : SpinZEnclosures) {CT : ℝ} (hCT : 0 ≤ CT)
    (h : L6OutsideMissing CT) : L6OutsideBox CT := by
  obtain ⟨K1, ρ, hK1, hρ, hIV, hLow, hII, hIII⟩ := h
  obtain ⟨C1, hC1, a0I, CI, hCI, hI⟩ := l6_rangeI E hK1 hCT
  obtain ⟨a0IV, CIV, hCIV, hIVb⟩ := hIV
  obtain ⟨a0L, CL, hCL, hLb⟩ := hLow
  obtain ⟨a0II, CII, hCII, hIIb⟩ := hII
  obtain ⟨a0III, CIII, hCIII, hIIIb⟩ := hIII
  obtain ⟨a0W, _, hW⟩ := l6_window hCT
  refine ⟨K1, C1, hK1, hC1, max (max (max a0I a0IV) (max a0L a0II)) (max a0III a0W),
    CL + CIV + CI + CII + CIII, by linarith, fun a ha T hTw Φ hΦ => ?_⟩
  have haI : a0I ≤ a := le_trans (le_trans (le_trans (le_max_left a0I a0IV)
    (le_max_left _ (max a0L a0II))) (le_max_left _ (max a0III a0W))) ha
  have haIV : a0IV ≤ a := le_trans (le_trans (le_trans (le_max_right a0I a0IV)
    (le_max_left _ (max a0L a0II))) (le_max_left _ (max a0III a0W))) ha
  have haL : a0L ≤ a := le_trans (le_trans (le_trans (le_max_left a0L a0II)
    (le_max_right (max a0I a0IV) _)) (le_max_left _ (max a0III a0W))) ha
  have haII : a0II ≤ a := le_trans (le_trans (le_trans (le_max_right a0L a0II)
    (le_max_right (max a0I a0IV) _)) (le_max_left _ (max a0III a0W))) ha
  have haIII : a0III ≤ a := le_trans (le_trans (le_max_left a0III a0W)
    (le_max_right _ _)) ha
  have haW : a0W ≤ a := le_trans (le_trans (le_max_right a0III a0W) (le_max_right _ _)) ha
  obtain ⟨hT0, hT2⟩ := hW a haW T hTw
  have hM0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  -- the pointwise cover of `{t < T} \ box`
  have hsub : {p : ℝ × ℝ | p.1 + p.2 < T} \ l6Box K1 C1 a ⊆
      {p : ℝ × ℝ | p.1 + p.2 < max (l6Low K1 a) 2} ∪
        ({p : ℝ × ℝ | p.1 + p.2 < T} ∩
          {p : ℝ × ℝ | 2 ≤ p.1 + p.2 ∧ Real.sqrt (min p.1 p.2 / (2 * a)) ≤ ρ}) ∪
        l6RegI K1 C1 ρ a T ∪ l6RegII K1 ρ a T ∪ l6RegIII K1 ρ a T := by
    intro p hp
    obtain ⟨hpT, hpbox⟩ := hp
    have hpT' : p.1 + p.2 < T := hpT
    by_cases hlt : p.1 + p.2 < max (l6Low K1 a) 2
    · exact Or.inl (Or.inl (Or.inl (Or.inl hlt)))
    · have hlow : l6Low K1 a ≤ p.1 + p.2 := le_trans (le_max_left _ _) (not_lt.1 hlt)
      have h2 : (2 : ℝ) ≤ p.1 + p.2 := le_trans (le_max_right _ _) (not_lt.1 hlt)
      have hJ : l6Jmax C1 a < (round (p.1 - p.2)).natAbs := by
        by_contra hc
        push Not at hc
        exact hpbox ⟨hlow, hc⟩
      by_cases hb : Real.sqrt (min p.1 p.2 / (2 * a)) ≤ ρ
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hpT', h2, hb⟩)))
      · have hb' : ρ < Real.sqrt (min p.1 p.2 / (2 * a)) := not_le.1 hb
        by_cases hd1 : ((round (p.1 - p.2)).natAbs : ℝ) / (2 * a) ≤ 1 / 20000
        · exact Or.inl (Or.inl (Or.inr ⟨hlow, hpT', h2, hb', hJ, hd1⟩))
        · have hd1' : 1 / 20000 < ((round (p.1 - p.2)).natAbs : ℝ) / (2 * a) := not_le.1 hd1
          by_cases hd2 : ((round (p.1 - p.2)).natAbs : ℝ) / (2 * a) ≤ 72 / 1000
          · exact Or.inl (Or.inr ⟨hlow, hpT', h2, hb', hd1', hd2⟩)
          · exact Or.inr ⟨hlow, hpT', h2, hb', not_le.1 hd2⟩
  have hLowb := hLb a haL hΦ
  have hIVb' := hIVb a haIV T hT0 hT2 hΦ
  have hI' := hI a haI ρ T hTw hT0 hT2 hΦ
  have hII' := hIIb a haII T hTw hΦ
  have hIII' := hIIIb a haIII T hTw hΦ
  have hn1 : 0 ≤ CL * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    mul_nonneg (mul_nonneg hCL.le (by positivity)) hM0
  have hn2 : 0 ≤ CIV * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    mul_nonneg (mul_nonneg hCIV.le (by positivity)) hM0
  have hn3 : 0 ≤ CI * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    mul_nonneg (mul_nonneg hCI.le (by positivity)) hM0
  have hn4 : 0 ≤ CII * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    mul_nonneg (mul_nonneg hCII.le (by positivity)) hM0
  have hn5 : 0 ≤ CIII * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    mul_nonneg (mul_nonneg hCIII.le (by positivity)) hM0
  calc ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T} \ l6Box K1 C1 a,
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
          ∂(nuTildeV a)
      ≤ ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < max (l6Low K1 a) 2} ∪
          ({p : ℝ × ℝ | p.1 + p.2 < T} ∩
            {p : ℝ × ℝ | 2 ≤ p.1 + p.2 ∧ Real.sqrt (min p.1 p.2 / (2 * a)) ≤ ρ}) ∪
          l6RegI K1 C1 ρ a T ∪ l6RegII K1 ρ a T ∪ l6RegIII K1 ρ a T,
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a) := lintegral_mono_set hsub
    _ ≤ (∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < max (l6Low K1 a) 2},
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a)) +
        (∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T} ∩
            {p : ℝ × ℝ | 2 ≤ p.1 + p.2 ∧ Real.sqrt (min p.1 p.2 / (2 * a)) ≤ ρ},
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a)) +
        (∫⁻ p in l6RegI K1 C1 ρ a T,
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a)) +
        (∫⁻ p in l6RegII K1 ρ a T,
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a)) +
        (∫⁻ p in l6RegIII K1 ρ a T,
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a)) :=
        l6_lintegral_five _ _ _ _ _ _
    _ ≤ ENNReal.ofReal (CL * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) +
        ENNReal.ofReal (CIV * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) +
        ENNReal.ofReal (CI * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) +
        ENNReal.ofReal (CII * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) +
        ENNReal.ofReal (CIII * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
        add_le_add (add_le_add (add_le_add (add_le_add hLowb hIVb') hI') hII') hIII'
    _ = ENNReal.ofReal ((CL * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) +
        (CIV * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) +
        (CI * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) +
        (CII * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) +
        (CIII * (a ^ 20)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))) :=
        l6_ofReal_sum5 hn1 hn2 hn3 hn4 hn5
    _ ≤ ENNReal.ofReal ((CL + CIV + CI + CII + CIII) * (a ^ 20)⁻¹ *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
        ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **Lemma L.6, `eq:L29` from `L6OutsideMissing`** (slice form). -/
theorem spinZ_L6_eqL29_of_missing (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) {CT : ℝ}
    (hCT : 0 ≤ CT) (h : L6OutsideMissing CT) :
    ∃ K1 C1 : ℝ, 0 < K1 ∧ 0 < C1 ∧ ∃ a0 C : ℝ, 0 < C ∧ 100 ≤ a0 ∧ ∀ a : ℝ, a0 ≤ a →
      ∀ T : ℝ, |T - kappaStar * a| ≤ CT * a ^ ((1 : ℝ) / 3) →
      T ≤ (kappaStar + 1 / 100) * a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
        (∀ p : ℝ × ℝ, p ∈ narOmega → T ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) →
        -(a ^ 42)⁻¹ ≤ spinPhiVac a Φ →
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) = 1 →
        ENNReal.ofReal (1 / 4 - C * (a ^ 20)⁻¹) ≤
          ∑ j ∈ Finset.range (l6Jmax C1 a + 1),
            ∫⁻ p in {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2 ∧ p.1 + p.2 < T ∧
                (round (p.1 - p.2)).natAbs = j},
              ENNReal.ofReal (max (-l6Hj a Φ (6 * nuTildeK a) (3 * nuTildeK a) j p) 0)
                ∂(nuTildeV a) :=
  spinZ_L6_eqL29_slice E (l6_outside_of_missing E' hCT h)


/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.nuTildeHn_eq_l6Hj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nuTildeHn_eq_l6Hj

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_nuTildeV_le_of_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_nuTildeV_le_of_slice

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6_box_le_slice_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l6_box_le_slice_sum

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L6_eqL29_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L6_eqL29_slice

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6_rangeIV_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l6_rangeIV_exists

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6_rangeI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l6_rangeI

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6_outside_of_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l6_outside_of_missing

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L6_eqL29_of_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L6_eqL29_of_missing

end FormalResearch.ModularBootstrap.Spin.SpinZ
