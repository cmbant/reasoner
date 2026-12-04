module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Delta

/-!
# FIVE-U package E8, part 4: the widths `ε_{k,u}² ≤ K λ`

`ε_{k,u} = κ σ̂'(χ̃_k) ε'_k` with `ε'_k = η_k / M_c'(χ^sh_k)` (`epsU`).  From `σ̂' ≤ B/λ` on the window (`E1`, `tilde_derivs`),
`1/(M_c' r_k) ≤ C_5/k` with `r_k = χ^sh_k - ξ_* ≤ (5/2) λ k^{2/3}` (`E1`, `chiSh_sizes`) and `η_k² ≤ C_e λ k^{2/3}`
(`E1`): `ε_{k,u}² ≤ κ² B² C_5² (25/4) C_e λ` for all `k ≥ 2` (`epsU = 0` for `k > 2 N_split`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Comb

/-- **Width bound over `D : UpperDatum`**: `ε_{k,u}^{(D)}² ≤ K λ` for `k ≥ 2`. -/
theorem eps_sq_boundOf (D : OuterStrip.UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c)
    {B C5 Ce : ℝ} (hCe : 0 ≤ Ce)
    (hderiv : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      |deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
        (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))| ≤ B / lam c)
    (hr : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      xiStar < chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ∧
        chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ) - xiStar ≤ 5 / 2 * epsA c (k : ℝ))
    (hM : ∀ k : ℕ, 1 ≤ k →
      1 / (deriv (McOf D.toOuterStripDatum P.toCutoffParams c)
          (chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ)) *
        (chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ) - xiStar)) ≤ C5 / k)
    (heps : ∀ k : ℕ, 2 ≤ k → 0 ≤ OuterStrip.epsPrimeOf D P c k)
    (heta : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      OuterStrip.etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) (k : ℕ) (hk : 2 ≤ k) :
    epsUOf D P c k ^ 2 ≤ (kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (25 / 4) * Ce) * lam c := by
  have hl := lam_pos' hc
  have hkap := kappaComb_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hK0 : 0 ≤ (kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (25 / 4) * Ce) * lam c := by
    have : 0 ≤ kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (25 / 4) * Ce :=
      mul_nonneg (by positivity) hCe
    exact mul_nonneg this hl.le
  by_cases hk2 : k ≤ 2 * Nsplit P.toCutoffParams c
  · have hu : epsUOf D P c k = kappaComb * (deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
        (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) * OuterStrip.epsPrimeOf D P c k) := by
      simp only [epsUOf, hk, hk2, and_self, ite_true]
    obtain ⟨hr0, hr1⟩ := hr k hk hk2
    set r := chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ) - xiStar with hrdef
    have hrpos : 0 < r := by linarith
    set η := OuterStrip.etaOf D P c k with hη
    have hη0 : 0 ≤ η := etaOfCoshm1_nonneg _
    set q := (k : ℝ) ^ (2 / 3 : ℝ) with hq
    have hqpos : 0 < q := Real.rpow_pos_of_pos hk0 _
    have hk2' : (k : ℝ) ^ 2 = q ^ 3 := (rpow23_cube hk0).symm
    have hM' := hM k (by omega)
    set M' := deriv (McOf D.toOuterStripDatum P.toCutoffParams c)
      (chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ)) with hM'def
    have hε' : OuterStrip.epsPrimeOf D P c k ≤ η * r * (C5 / k) := by
      have e : OuterStrip.epsPrimeOf D P c k = η * r * (1 / (M' * r)) := by
        unfold OuterStrip.epsPrimeOf
        rw [← hM'def, ← hη, mul_one_div, mul_div_mul_right _ _ hrpos.ne']
      rw [e]
      exact mul_le_mul_of_nonneg_left hM' (mul_nonneg hη0 hrpos.le)
    have hε0 := heps k hk
    set Dv := deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) with hD
    have hD' := hderiv k hk hk2
    have habs : |epsUOf D P c k| ≤ kappaComb * (B / lam c) * (η * r * (C5 / k)) := by
      rw [hu, abs_mul, abs_of_pos hkap, abs_mul, abs_of_nonneg hε0]
      have hBnn : 0 ≤ B / lam c := (abs_nonneg Dv).trans hD'
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hkap.le
      exact mul_le_mul hD' hε' hε0 hBnn
    have hsq : epsUOf D P c k ^ 2 ≤ (kappaComb * (B / lam c) * (η * r * (C5 / k))) ^ 2 := by
      rw [← sq_abs (epsUOf D P c k)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hr2 : r ^ 2 ≤ (25 / 4) * (lam c * q) ^ 2 := by
      have h1 : r ≤ 5 / 2 * (lam c * q) := by
        have : epsA c (k : ℝ) = lam c * q := rfl
        rw [this] at hr1; exact hr1
      have := pow_le_pow_left₀ hrpos.le h1 2
      nlinarith only [this]
    have hη2 := heta k hk hk2
    have hprod : η ^ 2 * r ^ 2 ≤ (Ce * lam c * q) * ((25 / 4) * (lam c * q) ^ 2) :=
      mul_le_mul hη2 hr2 (sq_nonneg _) (by positivity)
    have hB : (kappaComb * (B / lam c) * (η * r * (C5 / k))) ^ 2 =
        kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (η ^ 2 * r ^ 2) / (lam c ^ 2 * (k : ℝ) ^ 2) := by
      field_simp
    refine hsq.trans ?_
    rw [hB]
    have hden : 0 < lam c ^ 2 * (k : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    have hpos : 0 ≤ kappaComb ^ 2 * B ^ 2 * C5 ^ 2 := by positivity
    calc kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (η ^ 2 * r ^ 2)
        ≤ kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * ((Ce * lam c * q) * ((25 / 4) * (lam c * q) ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod hpos
      _ = (kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (25 / 4) * Ce) * lam c * (lam c ^ 2 * q ^ 3) := by ring
      _ = _ := by rw [hk2']
  · have : epsUOf D P c k = 0 := by simp only [epsUOf, hk2, and_false, ite_false]
    rw [this]
    simpa using hK0

/-- **Width bound in terms of the height over `D : UpperDatum`**. -/
theorem eps_eta_boundOf (D : OuterStrip.UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) {B C5 : ℝ}
    (hderiv : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      |deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
        (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))| ≤ B / lam c)
    (hr : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      xiStar < chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ∧
        chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ) - xiStar ≤ 5 / 2 * epsA c (k : ℝ))
    (hM : ∀ k : ℕ, 1 ≤ k →
      1 / (deriv (McOf D.toOuterStripDatum P.toCutoffParams c)
          (chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ)) *
        (chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ) - xiStar)) ≤ C5 / k)
    (heps : ∀ k : ℕ, 2 ≤ k → 0 ≤ OuterStrip.epsPrimeOf D P c k) (k : ℕ) (hk : 2 ≤ k)
    (hk2 : k ≤ 2 * Nsplit P.toCutoffParams c) :
    epsUOf D P c k ^ 2 ≤ (kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (25 / 4)) *
      OuterStrip.etaOf D P c k ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
  have hl := lam_pos' hc
  have hkap := kappaComb_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hu : epsUOf D P c k = kappaComb * (deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) * OuterStrip.epsPrimeOf D P c k) := by
    simp only [epsUOf, hk, hk2, and_self, ite_true]
  obtain ⟨hr0, hr1⟩ := hr k hk hk2
  set r := chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ) - xiStar with hrdef
  have hrpos : 0 < r := by linarith
  set η := OuterStrip.etaOf D P c k with hη
  have hη0 : 0 ≤ η := etaOfCoshm1_nonneg _
  set q := (k : ℝ) ^ (2 / 3 : ℝ) with hq
  have hqpos : 0 < q := Real.rpow_pos_of_pos hk0 _
  have hk2' : (k : ℝ) ^ 2 = q ^ 3 := (rpow23_cube hk0).symm
  have hM' := hM k (by omega)
  set M' := deriv (McOf D.toOuterStripDatum P.toCutoffParams c)
    (chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ)) with hM'def
  have hε' : OuterStrip.epsPrimeOf D P c k ≤ η * r * (C5 / k) := by
    have e : OuterStrip.epsPrimeOf D P c k = η * r * (1 / (M' * r)) := by
      unfold OuterStrip.epsPrimeOf
      rw [← hM'def, ← hη, mul_one_div, mul_div_mul_right _ _ hrpos.ne']
    rw [e]
    exact mul_le_mul_of_nonneg_left hM' (mul_nonneg hη0 hrpos.le)
  have hε0 := heps k hk
  set Dv := deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
    (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) with hD
  have hD' := hderiv k hk hk2
  have habs : |epsUOf D P c k| ≤ kappaComb * (B / lam c) * (η * r * (C5 / k)) := by
    rw [hu, abs_mul, abs_of_pos hkap, abs_mul, abs_of_nonneg hε0]
    have hBnn : 0 ≤ B / lam c := (abs_nonneg Dv).trans hD'
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hkap.le
    exact mul_le_mul hD' hε' hε0 hBnn
  have hsq : epsUOf D P c k ^ 2 ≤ (kappaComb * (B / lam c) * (η * r * (C5 / k))) ^ 2 := by
    rw [← sq_abs (epsUOf D P c k)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hr2 : r ^ 2 ≤ (25 / 4) * (lam c * q) ^ 2 := by
    have h1 : r ≤ 5 / 2 * (lam c * q) := by
      have : epsA c (k : ℝ) = lam c * q := rfl
      rw [this] at hr1; exact hr1
    have := pow_le_pow_left₀ hrpos.le h1 2
    nlinarith only [this]
  have hB : (kappaComb * (B / lam c) * (η * r * (C5 / k))) ^ 2 =
      kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (η ^ 2 * r ^ 2) / (lam c ^ 2 * (k : ℝ) ^ 2) := by
    field_simp
  have ht : (k : ℝ) ^ (-(2 / 3) : ℝ) = (q ^ 2) / (k : ℝ) ^ 2 := by
    rw [hk2', hq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le, ← Real.rpow_mul hk0.le,
      ← Real.rpow_sub hk0]
    norm_num
  refine hsq.trans ?_
  rw [hB, ht]
  have hden : 0 < lam c ^ 2 * (k : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have hpos : 0 ≤ kappaComb ^ 2 * B ^ 2 * C5 ^ 2 := by positivity
  have hprod : η ^ 2 * r ^ 2 ≤ η ^ 2 * ((25 / 4) * (lam c * q) ^ 2) :=
    mul_le_mul_of_nonneg_left hr2 (sq_nonneg _)
  calc kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (η ^ 2 * r ^ 2)
      ≤ kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (η ^ 2 * ((25 / 4) * (lam c * q) ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod hpos
    _ = (kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (25 / 4)) * η ^ 2 * (q ^ 2 / (k : ℝ) ^ 2) * (lam c ^ 2 * (k : ℝ) ^ 2) := by
        field_simp

/-- **Width bound**: `ε_{k,u}² ≤ K λ` for `k ≥ 2`, with `K = κ² B² C_5² (25/4) C_e`. -/
theorem eps_sq_bound (P : UpperParams) {c : ℝ} (hc : 0 < c) {B C5 Ce : ℝ} (hCe : 0 ≤ Ce)
    (hderiv : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      |deriv (sigmaHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ))| ≤ B / lam c)
    (hr : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      xiStar < chiSh P.toCutoffParams c (k : ℝ) ∧
        chiSh P.toCutoffParams c (k : ℝ) - xiStar ≤ 5 / 2 * epsA c (k : ℝ))
    (hM : ∀ k : ℕ, 1 ≤ k →
      1 / (deriv (Mc P.toCutoffParams c) (chiSh P.toCutoffParams c (k : ℝ)) *
        (chiSh P.toCutoffParams c (k : ℝ) - xiStar)) ≤ C5 / k)
    (heps : ∀ k : ℕ, 2 ≤ k → 0 ≤ epsPrime P c k)
    (heta : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) (k : ℕ) (hk : 2 ≤ k) :
    epsU P c k ^ 2 ≤ (kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (25 / 4) * Ce) * lam c := by
  have hl := lam_pos' hc
  have hkap := kappaComb_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hK0 : 0 ≤ (kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (25 / 4) * Ce) * lam c := by
    have : 0 ≤ kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (25 / 4) * Ce :=
      mul_nonneg (by positivity) hCe
    exact mul_nonneg this hl.le
  by_cases hk2 : k ≤ 2 * Nsplit P.toCutoffParams c
  · have hu : epsU P c k = kappaComb * (deriv (sigmaHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) *
        epsPrime P c k) := by
      simp only [epsU, hk, hk2, and_self, ite_true]
    obtain ⟨hr0, hr1⟩ := hr k hk hk2
    set r := chiSh P.toCutoffParams c (k : ℝ) - xiStar with hrdef
    have hrpos : 0 < r := by linarith
    set η := eta P c k with hη
    have hη0 : 0 ≤ η := etaOfCoshm1_nonneg _
    set q := (k : ℝ) ^ (2 / 3 : ℝ) with hq
    have hqpos : 0 < q := Real.rpow_pos_of_pos hk0 _
    have hk2' : (k : ℝ) ^ 2 = q ^ 3 := (rpow23_cube hk0).symm
    have hM' := hM k (by omega)
    set M' := deriv (Mc P.toCutoffParams c) (chiSh P.toCutoffParams c (k : ℝ)) with hM'def
    have hε' : epsPrime P c k ≤ η * r * (C5 / k) := by
      have e : epsPrime P c k = η * r * (1 / (M' * r)) := by
        unfold epsPrime
        rw [← hM'def, ← hη]
        rw [mul_one_div, mul_div_mul_right _ _ hrpos.ne']
      rw [e]
      exact mul_le_mul_of_nonneg_left hM' (mul_nonneg hη0 hrpos.le)
    have hε0 := heps k hk
    set D := deriv (sigmaHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) with hD
    have hD' := hderiv k hk hk2
    have habs : |epsU P c k| ≤ kappaComb * (B / lam c) * (η * r * (C5 / k)) := by
      rw [hu, abs_mul, abs_of_pos hkap, abs_mul, abs_of_nonneg hε0]
      have hBnn : 0 ≤ B / lam c := (abs_nonneg D).trans hD'
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hkap.le
      exact mul_le_mul hD' hε' hε0 hBnn
    have hX0 : 0 ≤ kappaComb * (B / lam c) * (η * r * (C5 / k)) := (abs_nonneg _).trans habs
    have hsq : epsU P c k ^ 2 ≤ (kappaComb * (B / lam c) * (η * r * (C5 / k))) ^ 2 := by
      rw [← sq_abs (epsU P c k)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hr2 : r ^ 2 ≤ (25 / 4) * (lam c * q) ^ 2 := by
      have h1 : r ≤ 5 / 2 * (lam c * q) := by
        have : epsA c (k : ℝ) = lam c * q := rfl
        rw [this] at hr1; exact hr1
      have := pow_le_pow_left₀ hrpos.le h1 2
      nlinarith only [this]
    have hη2 := heta k hk hk2
    have hprod : η ^ 2 * r ^ 2 ≤ (Ce * lam c * q) * ((25 / 4) * (lam c * q) ^ 2) :=
      mul_le_mul hη2 hr2 (sq_nonneg _) (by positivity)
    have hB : (kappaComb * (B / lam c) * (η * r * (C5 / k))) ^ 2 =
        kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (η ^ 2 * r ^ 2) / (lam c ^ 2 * (k : ℝ) ^ 2) := by
      field_simp
    refine hsq.trans ?_
    rw [hB]
    have hden : 0 < lam c ^ 2 * (k : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    have hpos : 0 ≤ kappaComb ^ 2 * B ^ 2 * C5 ^ 2 := by positivity
    calc kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (η ^ 2 * r ^ 2)
        ≤ kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * ((Ce * lam c * q) * ((25 / 4) * (lam c * q) ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod hpos
      _ = (kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (25 / 4) * Ce) * lam c * (lam c ^ 2 * q ^ 3) := by ring
      _ = _ := by rw [hk2']
  · have : epsU P c k = 0 := by simp only [epsU, hk2, and_false, ite_false]
    rw [this]
    simpa using hK0

/-- **Width bound in terms of the height**: `ε_{k,u}² ≤ κ² B² C_5² (25/4) η_k² k^{-2/3}` for `2 ≤ k ≤ 2 N_split`. -/
theorem eps_eta_bound (P : UpperParams) {c : ℝ} (hc : 0 < c) {B C5 : ℝ}
    (hderiv : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      |deriv (sigmaHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ))| ≤ B / lam c)
    (hr : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      xiStar < chiSh P.toCutoffParams c (k : ℝ) ∧
        chiSh P.toCutoffParams c (k : ℝ) - xiStar ≤ 5 / 2 * epsA c (k : ℝ))
    (hM : ∀ k : ℕ, 1 ≤ k →
      1 / (deriv (Mc P.toCutoffParams c) (chiSh P.toCutoffParams c (k : ℝ)) *
        (chiSh P.toCutoffParams c (k : ℝ) - xiStar)) ≤ C5 / k)
    (heps : ∀ k : ℕ, 2 ≤ k → 0 ≤ epsPrime P c k) (k : ℕ) (hk : 2 ≤ k)
    (hk2 : k ≤ 2 * Nsplit P.toCutoffParams c) :
    epsU P c k ^ 2 ≤ (kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (25 / 4)) * eta P c k ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
  have hl := lam_pos' hc
  have hkap := kappaComb_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hu : epsU P c k = kappaComb * (deriv (sigmaHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) *
      epsPrime P c k) := by
    simp only [epsU, hk, hk2, and_self, ite_true]
  obtain ⟨hr0, hr1⟩ := hr k hk hk2
  set r := chiSh P.toCutoffParams c (k : ℝ) - xiStar with hrdef
  have hrpos : 0 < r := by linarith
  set η := eta P c k with hη
  have hη0 : 0 ≤ η := etaOfCoshm1_nonneg _
  set q := (k : ℝ) ^ (2 / 3 : ℝ) with hq
  have hqpos : 0 < q := Real.rpow_pos_of_pos hk0 _
  have hk2' : (k : ℝ) ^ 2 = q ^ 3 := (rpow23_cube hk0).symm
  have hM' := hM k (by omega)
  set M' := deriv (Mc P.toCutoffParams c) (chiSh P.toCutoffParams c (k : ℝ)) with hM'def
  have hε' : epsPrime P c k ≤ η * r * (C5 / k) := by
    have e : epsPrime P c k = η * r * (1 / (M' * r)) := by
      unfold epsPrime
      rw [← hM'def, ← hη]
      rw [mul_one_div, mul_div_mul_right _ _ hrpos.ne']
    rw [e]
    exact mul_le_mul_of_nonneg_left hM' (mul_nonneg hη0 hrpos.le)
  have hε0 := heps k hk
  set D := deriv (sigmaHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) with hD
  have hD' := hderiv k hk hk2
  have habs : |epsU P c k| ≤ kappaComb * (B / lam c) * (η * r * (C5 / k)) := by
    rw [hu, abs_mul, abs_of_pos hkap, abs_mul, abs_of_nonneg hε0]
    have hBnn : 0 ≤ B / lam c := (abs_nonneg D).trans hD'
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hkap.le
    exact mul_le_mul hD' hε' hε0 hBnn
  have hX0 : 0 ≤ kappaComb * (B / lam c) * (η * r * (C5 / k)) := (abs_nonneg _).trans habs
  have hsq : epsU P c k ^ 2 ≤ (kappaComb * (B / lam c) * (η * r * (C5 / k))) ^ 2 := by
    rw [← sq_abs (epsU P c k)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hr2 : r ^ 2 ≤ (25 / 4) * (lam c * q) ^ 2 := by
    have h1 : r ≤ 5 / 2 * (lam c * q) := by
      have : epsA c (k : ℝ) = lam c * q := rfl
      rw [this] at hr1; exact hr1
    have := pow_le_pow_left₀ hrpos.le h1 2
    nlinarith only [this]
  have hB : (kappaComb * (B / lam c) * (η * r * (C5 / k))) ^ 2 =
      kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (η ^ 2 * r ^ 2) / (lam c ^ 2 * (k : ℝ) ^ 2) := by
    field_simp
  have ht : (k : ℝ) ^ (-(2 / 3) : ℝ) = (q ^ 2) / (k : ℝ) ^ 2 := by
    rw [hk2', hq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le, ← Real.rpow_mul hk0.le,
      ← Real.rpow_sub hk0]
    norm_num
  refine hsq.trans ?_
  rw [hB, ht]
  have hden : 0 < lam c ^ 2 * (k : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have hpos : 0 ≤ kappaComb ^ 2 * B ^ 2 * C5 ^ 2 := by positivity
  have hprod : η ^ 2 * r ^ 2 ≤ η ^ 2 * ((25 / 4) * (lam c * q) ^ 2) :=
    mul_le_mul_of_nonneg_left hr2 (sq_nonneg _)
  calc kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (η ^ 2 * r ^ 2)
      ≤ kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (η ^ 2 * ((25 / 4) * (lam c * q) ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod hpos
    _ = (kappaComb ^ 2 * B ^ 2 * C5 ^ 2 * (25 / 4)) * η ^ 2 * (q ^ 2 / (k : ℝ) ^ 2) * (lam c ^ 2 * (k : ℝ) ^ 2) := by
        field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.eps_sq_boundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eps_sq_boundOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.eps_eta_boundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eps_eta_boundOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.eps_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eps_sq_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.eps_eta_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eps_eta_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
