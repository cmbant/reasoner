module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordSoft
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkPhasesPC

/-!
# Paper J, Phase II (WP3b, part 1a): Hestenes extension and oscillatory model action

Split from `WeberCoordBulkLocal.lean`. Contains the explicit 5-point Hestenes `C^4` reflection
extension past `u = 0` (`lem:smo-refl`, section 1) and the oscillatory model action `Omod`
(`eq:tha-matchO`, `eq:smo-RS.2`) with its derivatives, monotonicity and unique inversion (section 2).
Imported by `WeberCoordBulkLocal.lean`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting

/-! ### 1. Hestenes `C^4` reflection extension past `u = 0` (`lem:smo-refl`) -/

/-- Piecewise gluing of two `C^k` functions at `0` whose derivatives up to order `k` agree at `0`. -/
lemma contDiffOn_piecewise_zero {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∀ (k : ℕ) (gL gR : ℝ → ℝ),
      ContDiffOn ℝ (k : WithTop ℕ∞) gL (Icc a 0) →
      ContDiffOn ℝ (k : WithTop ℕ∞) gR (Icc 0 b) →
      (∀ i ≤ k, iteratedDerivWithin i gL (Icc a 0) 0 = iteratedDerivWithin i gR (Icc 0 b) 0) →
      ContDiffOn ℝ (k : WithTop ℕ∞) (fun u => if 0 ≤ u then gR u else gL u) (Icc a b) ∧
      (∀ i ≤ k, ∀ u ∈ Icc a b,
        iteratedDerivWithin i (fun v => if 0 ≤ v then gR v else gL v) (Icc a b) u =
          if 0 ≤ u then iteratedDerivWithin i gR (Icc 0 b) u
          else iteratedDerivWithin i gL (Icc a 0) u) := by
  intro k
  induction k with
  | zero =>
    intro gL gR hL hR h0
    have h0eq : gL 0 = gR 0 := by simpa [iteratedDerivWithin_zero] using h0 0 le_rfl
    have hcontL : ContinuousOn gL (Icc a 0) := contDiffOn_zero.mp hL
    have hcontR : ContinuousOn gR (Icc 0 b) := contDiffOn_zero.mp hR
    have hcont : ContinuousOn (fun u => if 0 ≤ u then gR u else gL u) (Icc a b) := by
      have hunion : Icc a b = Icc a 0 ∪ Icc 0 b := (Icc_union_Icc_eq_Icc ha.le hb.le).symm
      rw [hunion]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine hcontL.congr fun u hu => ?_
        rcases hu.2.eq_or_lt with rfl | hlt
        · simp [h0eq]
        · simp [not_le.mpr hlt]
      · refine hcontR.congr fun u hu => ?_
        simp [hu.1]
    refine ⟨contDiffOn_zero.mpr hcont, fun i hi u _ => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simp [iteratedDerivWithin_zero]
  | succ k ih =>
    intro gL gR hL hR hmatch
    have hudL : UniqueDiffOn ℝ (Icc a 0) := uniqueDiffOn_Icc ha
    have hudR : UniqueDiffOn ℝ (Icc 0 b) := uniqueDiffOn_Icc hb
    have hudAB : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc (lt_trans ha hb)
    have hL' : ContDiffOn ℝ ((k : ℕ∞) + 1) gL (Icc a 0) := by exact_mod_cast hL
    have hR' : ContDiffOn ℝ ((k : ℕ∞) + 1) gR (Icc 0 b) := by exact_mod_cast hR
    have ⟨hdiffL, _, hcdL'⟩ := (contDiffOn_succ_iff_derivWithin hudL).mp hL'
    have ⟨hdiffR, _, hcdR'⟩ := (contDiffOn_succ_iff_derivWithin hudR).mp hR'
    have h0eq : gL 0 = gR 0 := by simpa [iteratedDerivWithin_zero] using hmatch 0 (by omega)
    have h1eq : derivWithin gL (Icc a 0) 0 = derivWithin gR (Icc 0 b) 0 := by
      simpa [iteratedDerivWithin_one] using hmatch 1 (by omega)
    set f : ℝ → ℝ := fun u => if 0 ≤ u then gR u else gL u
    set f' : ℝ → ℝ := fun u => if 0 ≤ u then derivWithin gR (Icc 0 b) u else derivWithin gL (Icc a 0) u
    have hf_deriv : ∀ u ∈ Icc a b, HasDerivWithinAt f (f' u) (Icc a b) u := by
      intro u hu
      rcases lt_trichotomy u 0 with hlt | rfl | hgt
      · have hd := (hdiffL u ⟨hu.1, hlt.le⟩).hasDerivWithinAt
        have hev : f =ᶠ[𝓝[Icc a b] u] gL := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with v hv
          simp [f, not_le.mpr hv]
        have hnhds : 𝓝[Icc a b] u = 𝓝[Icc a 0] u := by
          apply le_antisymm
          · rw [nhdsWithin_le_iff]
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with v hv hvm
            exact ⟨hvm.1, hv.le⟩
          · exact nhdsWithin_mono u (Icc_subset_Icc le_rfl hb.le)
        simp only [f', not_le.mpr hlt, ↓reduceIte]
        have h1 : HasDerivWithinAt gL (derivWithin gL (Icc a 0) u) (Icc a b) u := by
          rw [HasDerivWithinAt, hnhds]; exact hd
        exact h1.congr_of_eventuallyEq hev (by simp [f, not_le.mpr hlt])
      · -- At `u = 0`: combine left derivative on `Icc a 0` and right derivative on `Icc 0 b`
        have hdL : HasDerivWithinAt f (derivWithin gR (Icc 0 b) 0) (Icc a 0) 0 := by
          have h1 := (hdiffL 0 ⟨ha.le, le_rfl⟩).hasDerivWithinAt
          rw [h1eq] at h1
          refine h1.congr (fun v hv => ?_) (by simp [f, h0eq])
          rcases hv.2.eq_or_lt with rfl | hlt
          · simp [f, h0eq]
          · simp [f, not_le.mpr hlt]
        have hdR : HasDerivWithinAt f (derivWithin gR (Icc 0 b) 0) (Icc 0 b) 0 := by
          have h1 := (hdiffR 0 ⟨le_rfl, hb.le⟩).hasDerivWithinAt
          exact h1.congr (fun v hv => by simp [f, hv.1]) (by simp [f])
        have hunion : Icc a b = Icc a 0 ∪ Icc 0 b := (Icc_union_Icc_eq_Icc ha.le hb.le).symm
        rw [hunion]
        simpa [f'] using hdL.union hdR
      · have hd := (hdiffR u ⟨hgt.le, hu.2⟩).hasDerivWithinAt
        have hev : f =ᶠ[𝓝[Icc a b] u] gR := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with v hv
          simp [f, hv.le]
        have hnhds : 𝓝[Icc a b] u = 𝓝[Icc 0 b] u := by
          apply le_antisymm
          · rw [nhdsWithin_le_iff]
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with v hv hvm
            exact ⟨hv.le, hvm.2⟩
          · exact nhdsWithin_mono u (Icc_subset_Icc ha.le le_rfl)
        simp only [f', hgt.le, ↓reduceIte]
        have h1 : HasDerivWithinAt gR (derivWithin gR (Icc 0 b) u) (Icc a b) u := by
          rw [HasDerivWithinAt, hnhds]; exact hd
        exact h1.congr_of_eventuallyEq hev (by simp [f, hgt.le])
    have hf_diff : DifferentiableOn ℝ f (Icc a b) := fun u hu => (hf_deriv u hu).differentiableWithinAt
    have hdeq : EqOn (derivWithin f (Icc a b)) f' (Icc a b) :=
      fun u hu => (hf_deriv u hu).derivWithin (hudAB u hu)
    have hmatch' : ∀ i ≤ k, iteratedDerivWithin i (derivWithin gL (Icc a 0)) (Icc a 0) 0 =
        iteratedDerivWithin i (derivWithin gR (Icc 0 b)) (Icc 0 b) 0 := by
      intro i hi
      rw [← iteratedDerivWithin_succ', ← iteratedDerivWithin_succ']
      exact hmatch (i + 1) (by omega)
    have ⟨hcd_f', hiter_f'⟩ := ih (derivWithin gL (Icc a 0)) (derivWithin gR (Icc 0 b))
      (by exact_mod_cast hcdL') (by exact_mod_cast hcdR') hmatch'
    have hcd_f : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Icc a b) := by
      have hsucc : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ∞) + 1 := by simp [Nat.cast_add]
      rw [hsucc, contDiffOn_succ_iff_derivWithin hudAB]
      exact ⟨hf_diff, by simp, (by exact_mod_cast hcd_f' : ContDiffOn ℝ (k : ℕ∞) f' (Icc a b)).congr hdeq⟩
    refine ⟨hcd_f, fun i hi u hu => ?_⟩
    rcases i with _ | j
    · simp [iteratedDerivWithin_zero, f]
    · rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hdeq hu, hiter_f' j (by omega) u hu]
      split_ifs <;> rw [iteratedDerivWithin_succ']

/-- Explicit 5-point Hestenes `C^4` extension of `f` from `[0, L]` to `[-L/16, L]` (`lem:smo-refl`). -/
def hestenes4 (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  if 0 ≤ u then f u
  else (51 / 7 : ℝ) * f (-u) - (255 / 28 : ℝ) * f (-2 * u) +
    (51 / 16 : ℝ) * f (-4 * u) - (85 / 224 : ℝ) * f (-8 * u) +
    (3 / 224 : ℝ) * f (-16 * u)

lemma hestenes4_of_nonneg (f : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) : hestenes4 f u = f u := by
  unfold hestenes4; simp [hu]

/-- Iterated derivative within a set of `u ↦ f (c * u)` for `c < 0` on `[-(L / (-c)), 0]`. -/
lemma iteratedDerivWithin_comp_neg_mul {L c : ℝ} (hL : 0 < L) (hc : c < 0) :
    ∀ (k : ℕ) (f : ℝ → ℝ), ContDiffOn ℝ (k : WithTop ℕ∞) f (Icc 0 L) →
      ∀ (a : ℝ), -(L / (-c)) ≤ a → a < 0 →
      ContDiffOn ℝ (k : WithTop ℕ∞) (fun u => f (c * u)) (Icc a 0) ∧
      ∀ i ≤ k, ∀ u ∈ Icc a 0,
        iteratedDerivWithin i (fun v => f (c * v)) (Icc a 0) u =
          c ^ i * iteratedDerivWithin i f (Icc 0 L) (c * u) := by
  intro k
  induction k with
  | zero =>
    intro f hf a ha ha0
    have hmaps : MapsTo (fun u : ℝ => c * u) (Icc a 0) (Icc 0 L) := by
      intro u hu
      refine ⟨by nlinarith only [hc, hu.2], ?_⟩
      have h1 : (-c) * (-a) ≤ L := by
        have hpos : 0 < -c := by linarith
        have := mul_le_mul_of_nonneg_left (show -a ≤ L / (-c) by linarith) hpos.le
        rwa [mul_div_cancel₀ _ hpos.ne'] at this
      nlinarith only [hc, hu.1, h1]
    refine ⟨contDiffOn_zero.mpr ((contDiffOn_zero.mp hf).comp (continuousOn_const.mul continuousOn_id) hmaps),
      fun i hi u _ => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simp [iteratedDerivWithin_zero]
  | succ k ih =>
    intro f hf a ha ha0
    have hmaps : MapsTo (fun u : ℝ => c * u) (Icc a 0) (Icc 0 L) := by
      intro u hu
      refine ⟨by nlinarith only [hc, hu.2], ?_⟩
      have h1 : (-c) * (-a) ≤ L := by
        have hpos : 0 < -c := by linarith
        have := mul_le_mul_of_nonneg_left (show -a ≤ L / (-c) by linarith) hpos.le
        rwa [mul_div_cancel₀ _ hpos.ne'] at this
      nlinarith only [hc, hu.1, h1]
    have hudA : UniqueDiffOn ℝ (Icc a 0) := uniqueDiffOn_Icc ha0
    have hudL : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
    have hf' : ContDiffOn ℝ ((k : ℕ∞) + 1) f (Icc 0 L) := by exact_mod_cast hf
    have ⟨hdiff, _, hcdf'⟩ := (contDiffOn_succ_iff_derivWithin hudL).mp hf'
    have hcomp_d : ∀ u ∈ Icc a 0, HasDerivWithinAt (fun v => f (c * v))
        (c * derivWithin f (Icc 0 L) (c * u)) (Icc a 0) u := by
      intro u hu
      have hfd := (hdiff (c * u) (hmaps hu)).hasDerivWithinAt
      have hlin : HasDerivWithinAt (fun v : ℝ => c * v) c (Icc a 0) u := by
        simpa using (hasDerivWithinAt_id u (Icc a 0)).const_mul c
      have h := hfd.comp u hlin hmaps
      refine h.congr_deriv ?_; ring
    have hdeq : EqOn (derivWithin (fun v => f (c * v)) (Icc a 0))
        (fun u => c * derivWithin f (Icc 0 L) (c * u)) (Icc a 0) :=
      fun u hu => (hcomp_d u hu).derivWithin (hudA u hu)
    have ⟨hcd_f', hiter_f'⟩ := ih (derivWithin f (Icc 0 L)) (by exact_mod_cast hcdf') a ha ha0
    have hcd_all : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun u => f (c * u)) (Icc a 0) := by
      have hsucc : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ∞) + 1 := by simp [Nat.cast_add]
      rw [hsucc, contDiffOn_succ_iff_derivWithin hudA]
      exact ⟨fun u hu => (hcomp_d u hu).differentiableWithinAt, by simp,
        (contDiffOn_const.mul (by exact_mod_cast hcd_f' : ContDiffOn ℝ (k : ℕ∞) _ (Icc a 0))).congr hdeq⟩
    refine ⟨hcd_all, fun i hi u hu => ?_⟩
    rcases i with _ | j
    · simp [iteratedDerivWithin_zero]
    · rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hdeq hu]
      have hj_le : ((j : ℕ) : WithTop ℕ∞) ≤ (k : ℕ) := by exact_mod_cast (by omega : j ≤ k)
      have hcm : iteratedDerivWithin j (fun v => c * derivWithin f (Icc 0 L) (c * v)) (Icc a 0) u =
          c * iteratedDerivWithin j (fun v => derivWithin f (Icc 0 L) (c * v)) (Icc a 0) u :=
        iteratedDerivWithin_const_mul hu hudA c ((hcd_f'.contDiffWithinAt hu).of_le hj_le)
      rw [hcm, hiter_f' j (by omega) u hu, iteratedDerivWithin_succ']
      ring

/-- `hestenes4 f` is `C^4` on `Icc (-(L / 16)) L` whenever `f` is `C^4` on `Icc 0 L`,
with explicit formula for its iterated derivatives up to order `4`. -/
theorem hestenes4_contDiffOn {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ContDiffOn ℝ 4 f (Icc 0 L)) :
    ContDiffOn ℝ 4 (hestenes4 f) (Icc (-(L / 16)) L) ∧
    ∀ i ≤ 4, ∀ u ∈ Icc (-(L / 16)) L,
      iteratedDerivWithin i (hestenes4 f) (Icc (-(L / 16)) L) u =
        if 0 ≤ u then iteratedDerivWithin i f (Icc 0 L) u
        else (51 / 7 : ℝ) * (-1 : ℝ) ^ i * iteratedDerivWithin i f (Icc 0 L) (-u) -
          (255 / 28 : ℝ) * (-2 : ℝ) ^ i * iteratedDerivWithin i f (Icc 0 L) (-2 * u) +
          (51 / 16 : ℝ) * (-4 : ℝ) ^ i * iteratedDerivWithin i f (Icc 0 L) (-4 * u) -
          (85 / 224 : ℝ) * (-8 : ℝ) ^ i * iteratedDerivWithin i f (Icc 0 L) (-8 * u) +
          (3 / 224 : ℝ) * (-16 : ℝ) ^ i * iteratedDerivWithin i f (Icc 0 L) (-16 * u) := by
  set a := -(L / 16)
  have ha0 : a < 0 := by simp only [a]; linarith
  have h1 := iteratedDerivWithin_comp_neg_mul hL (c := -1) (by norm_num) 4 f hf a (by simp only [a]; linarith) ha0
  have h2 := iteratedDerivWithin_comp_neg_mul hL (c := -2) (by norm_num) 4 f hf a (by simp only [a]; linarith) ha0
  have h4 := iteratedDerivWithin_comp_neg_mul hL (c := -4) (by norm_num) 4 f hf a (by simp only [a]; linarith) ha0
  have h8 := iteratedDerivWithin_comp_neg_mul hL (c := -8) (by norm_num) 4 f hf a (by simp only [a]; linarith) ha0
  have h16 := iteratedDerivWithin_comp_neg_mul hL (c := -16) (by norm_num) 4 f hf a (by simp only [a]; linarith) ha0
  set gL : ℝ → ℝ := fun u =>
    (51 / 7 : ℝ) * f (-1 * u) + (-(255 / 28 : ℝ)) * f (-2 * u) +
    (51 / 16 : ℝ) * f (-4 * u) + (-(85 / 224 : ℝ)) * f (-8 * u) +
    (3 / 224 : ℝ) * f (-16 * u)
  have hgL_cd : ContDiffOn ℝ 4 gL (Icc a 0) :=
    ((((contDiffOn_const.mul h1.1).add (contDiffOn_const.mul h2.1)).add
      (contDiffOn_const.mul h4.1)).add (contDiffOn_const.mul h8.1)).add (contDiffOn_const.mul h16.1)
  have hudA : UniqueDiffOn ℝ (Icc a 0) := uniqueDiffOn_Icc ha0
  have hgL_iter : ∀ i ≤ 4, ∀ u ∈ Icc a 0,
      iteratedDerivWithin i gL (Icc a 0) u =
        (51 / 7 : ℝ) * (-1 : ℝ) ^ i * iteratedDerivWithin i f (Icc 0 L) (-u) -
        (255 / 28 : ℝ) * (-2 : ℝ) ^ i * iteratedDerivWithin i f (Icc 0 L) (-2 * u) +
        (51 / 16 : ℝ) * (-4 : ℝ) ^ i * iteratedDerivWithin i f (Icc 0 L) (-4 * u) -
        (85 / 224 : ℝ) * (-8 : ℝ) ^ i * iteratedDerivWithin i f (Icc 0 L) (-8 * u) +
        (3 / 224 : ℝ) * (-16 : ℝ) ^ i * iteratedDerivWithin i f (Icc 0 L) (-16 * u) := by
    intro i hi u hu
    have hle : (i : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hi
    have hc1 := ((contDiffOn_const (c := (51 / 7 : ℝ))).mul h1.1).contDiffWithinAt hu |>.of_le hle
    have hc2 := ((contDiffOn_const (c := (-(255 / 28 : ℝ)))).mul h2.1).contDiffWithinAt hu |>.of_le hle
    have hc4 := ((contDiffOn_const (c := (51 / 16 : ℝ))).mul h4.1).contDiffWithinAt hu |>.of_le hle
    have hc8 := ((contDiffOn_const (c := (-(85 / 224 : ℝ)))).mul h8.1).contDiffWithinAt hu |>.of_le hle
    have hc16 := ((contDiffOn_const (c := (3 / 224 : ℝ))).mul h16.1).contDiffWithinAt hu |>.of_le hle
    unfold gL
    rw [iteratedDerivWithin_fun_add hu hudA (((hc1.add hc2).add hc4).add hc8) hc16,
      iteratedDerivWithin_fun_add hu hudA ((hc1.add hc2).add hc4) hc8,
      iteratedDerivWithin_fun_add hu hudA (hc1.add hc2) hc4,
      iteratedDerivWithin_fun_add hu hudA hc1 hc2,
      iteratedDerivWithin_const_mul hu hudA (51 / 7 : ℝ) (h1.1.contDiffWithinAt hu |>.of_le hle),
      iteratedDerivWithin_const_mul hu hudA (-(255 / 28 : ℝ)) (h2.1.contDiffWithinAt hu |>.of_le hle),
      iteratedDerivWithin_const_mul hu hudA (51 / 16 : ℝ) (h4.1.contDiffWithinAt hu |>.of_le hle),
      iteratedDerivWithin_const_mul hu hudA (-(85 / 224 : ℝ)) (h8.1.contDiffWithinAt hu |>.of_le hle),
      iteratedDerivWithin_const_mul hu hudA (3 / 224 : ℝ) (h16.1.contDiffWithinAt hu |>.of_le hle),
      h1.2 i hi u hu, h2.2 i hi u hu, h4.2 i hi u hu, h8.2 i hi u hu, h16.2 i hi u hu]
    simp only [neg_one_mul]
    ring
  have hmatch : ∀ i ≤ 4, iteratedDerivWithin i gL (Icc a 0) 0 = iteratedDerivWithin i f (Icc 0 L) 0 := by
    intro i hi
    rw [hgL_iter i hi 0 ⟨ha0.le, le_rfl⟩]
    simp only [neg_zero, mul_zero]
    have hcoeff : (51 / 7 : ℝ) * (-1 : ℝ) ^ i - (255 / 28 : ℝ) * (-2 : ℝ) ^ i +
        (51 / 16 : ℝ) * (-4 : ℝ) ^ i - (85 / 224 : ℝ) * (-8 : ℝ) ^ i +
        (3 / 224 : ℝ) * (-16 : ℝ) ^ i = 1 := by
      interval_cases i <;> norm_num
    linear_combination iteratedDerivWithin i f (Icc 0 L) 0 * hcoeff
  have ⟨hcd, hiter⟩ := contDiffOn_piecewise_zero ha0 hL 4 gL f hgL_cd hf hmatch
  have hfn : (fun u => if 0 ≤ u then f u else gL u) = hestenes4 f := by
    ext u; unfold hestenes4 gL; split_ifs <;> ring
  rw [hfn] at hcd hiter
  refine ⟨hcd, fun i hi u hu => ?_⟩
  rw [hiter i hi u hu]
  split_ifs with h0
  · rfl
  · exact hgL_iter i hi u ⟨hu.1, le_of_not_ge h0⟩

/-! ### 2. The oscillatory model action `Omod` (`eq:tha-matchO`, `eq:smo-RS.2`) -/

/-- The oscillatory model action `Omod u z = ∫ t in z..(2 sqrt u), sqrt(u - t^2 / 4) dt`. -/
def Omod (u z : ℝ) : ℝ := ∫ t in z..(2 * Real.sqrt u), Real.sqrt (u - t ^ 2 / 4)

lemma Omod_top (u : ℝ) : Omod u (2 * Real.sqrt u) = 0 := by
  unfold Omod; exact integral_same

lemma Omod_eq_arccos {u z : ℝ} (hu : 0 < u) (hz : |z| ≤ 2 * Real.sqrt u) :
    Omod u z = u * (Real.arccos (z / (2 * Real.sqrt u)) -
      (z / (2 * Real.sqrt u)) * Real.sqrt (1 - (z / (2 * Real.sqrt u)) ^ 2)) := by
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h2su : 0 < 2 * Real.sqrt u := by positivity
  have ht : |z / (2 * Real.sqrt u)| ≤ 1 := by
    rw [abs_div, abs_of_pos h2su, div_le_one h2su]; exact hz
  have h1 : 2 * Real.sqrt u * (z / (2 * Real.sqrt u)) = z := by field_simp
  have h := integral_sqrt_sub_sq hu (abs_le.mp ht).1 (abs_le.mp ht).2
  rwa [h1] at h

lemma Omod_bot {u : ℝ} (hu : 0 ≤ u) : Omod u (-(2 * Real.sqrt u)) = Real.pi * u := by
  rcases hu.eq_or_lt with rfl | hpos
  · unfold Omod; simp
  · rw [Omod_eq_arccos hpos (by rw [abs_neg, abs_of_nonneg (by positivity)])]
    have h2su : 2 * Real.sqrt u ≠ 0 := by positivity
    rw [neg_div, div_self h2su]
    simp only [Real.arccos_neg_one, even_two, Even.neg_pow, one_pow, sub_self, Real.sqrt_zero, mul_zero, sub_zero]
    ring

lemma Omod_zero : Omod 0 0 = 0 := by
  unfold Omod; simp

lemma hasDerivAt_Omod_z {u z : ℝ} (hu : 0 < u) (hz : |z| < 2 * Real.sqrt u) :
    HasDerivAt (Omod u) (-(1 / 2) * Real.sqrt (4 * u - z ^ 2)) z := by
  have hrew : Omod u = fun w => -(∫ t in (2 * Real.sqrt u)..w, Real.sqrt (u - t ^ 2 / 4)) := by
    ext w; unfold Omod; exact intervalIntegral.integral_symm (2 * Real.sqrt u) w
  rw [hrew]
  have hcont : Continuous (fun t : ℝ => Real.sqrt (u - t ^ 2 / 4)) := by fun_prop
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (Continuous.intervalIntegrable (μ := volume) hcont (2 * Real.sqrt u) z)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 z)) hcont.continuousAt).neg
  refine hd.congr_deriv ?_
  have h4 : u - z ^ 2 / 4 = (4 * u - z ^ 2) / 4 := by ring
  rw [h4, Real.sqrt_div (by
    have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by rw [mul_pow, Real.sq_sqrt hu.le]; ring
    have hz' := abs_lt.mp hz
    nlinarith only [hz'.1, hz'.2, hsq, Real.sqrt_nonneg u]),
    show Real.sqrt 4 = 2 by norm_num]
  ring

lemma hasDerivAt_Omod_u {u z : ℝ} (hu : 0 < u) (hz : |z| < 2 * Real.sqrt u) :
    HasDerivAt (fun v => Omod v z) (Real.arccos (z / (2 * Real.sqrt u))) u := by
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h2su : 0 < 2 * Real.sqrt u := by positivity
  have ht_abs : |z / (2 * Real.sqrt u)| < 1 := by
    rw [abs_div, abs_of_pos h2su, div_lt_one h2su]; exact hz
  have ht1 : -1 < z / (2 * Real.sqrt u) := (abs_lt.mp ht_abs).1
  have ht2 : z / (2 * Real.sqrt u) < 1 := (abs_lt.mp ht_abs).2
  have hev : (fun v => Omod v z) =ᶠ[𝓝 u]
      (fun v => v * (Real.arccos (z / (2 * Real.sqrt v)) -
        (z / (2 * Real.sqrt v)) * Real.sqrt (1 - (z / (2 * Real.sqrt v)) ^ 2))) := by
    have hcont : ContinuousAt (fun v : ℝ => 2 * Real.sqrt v - |z|) u := by fun_prop
    have h1 : ∀ᶠ v in 𝓝 u, 0 < 2 * Real.sqrt v - |z| :=
      Filter.Tendsto.eventually_const_lt (by linarith) hcont
    filter_upwards [Ioi_mem_nhds hu, h1] with v hv1 hv2
    exact Omod_eq_arccos hv1 (by linarith)
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  -- Differentiate `v * g(t(v))` where `g(t) = arccos t - t sqrt(1 - t^2)` has `g'(t) = -2 sqrt(1 - t^2)`
  set t := z / (2 * Real.sqrt u)
  have h1mt : 0 < 1 - t ^ 2 := by nlinarith only [ht1, ht2]
  have hsq1 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt.le
  have ht_d : HasDerivAt (fun v : ℝ => z / (2 * Real.sqrt v)) (-(z / (4 * u * Real.sqrt u))) u := by
    have hsq_d : HasDerivAt (fun v : ℝ => 2 * Real.sqrt v) (1 / Real.sqrt u) u := by
      have h := (Real.hasDerivAt_sqrt hu.ne').const_mul 2
      refine h.congr_deriv ?_; field_simp
    have hdiv := (hasDerivAt_const u z).div hsq_d h2su.ne'
    refine hdiv.congr_deriv ?_
    have hsqu : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
    field_simp
    rw [hsqu]; ring
  have hg_d : HasDerivAt (fun s : ℝ => Real.arccos s - s * Real.sqrt (1 - s ^ 2))
      (-2 * Real.sqrt (1 - t ^ 2)) t := by
    have hsub : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
      refine h.congr_deriv ?_; ring
    have hsq := hsub.sqrt h1mt.ne'
    have hprod := (hasDerivAt_id' t).mul hsq
    have harc := Real.hasDerivAt_arccos ht1.ne' ht2.ne
    refine (harc.sub hprod).congr_deriv ?_
    have hne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mt).ne'
    field_simp
    nlinarith only [hsq1]
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt.le
  have hcomp := hg_d.comp u ht_d
  have hfull := (hasDerivAt_id' u).mul hcomp
  refine hfull.congr_deriv ?_
  have hne : Real.sqrt u ≠ 0 := hsu.ne'
  have hne2 : 2 * Real.sqrt u ≠ 0 := h2su.ne'
  have hne3 : u ≠ 0 := hu.ne'
  have ht_def : t = z / (2 * Real.sqrt u) := rfl
  have hmul_t : u * (-2 * Real.sqrt (1 - t ^ 2) * -(z / (4 * u * Real.sqrt u))) = t * Real.sqrt (1 - t ^ 2) := by
    rw [ht_def]; field_simp; ring
  simp only [Function.comp_apply]
  rw [← ht_def, hmul_t]; ring

lemma Omod_strictAntiOn {u : ℝ} (hu : 0 < u) :
    StrictAntiOn (Omod u) (Icc (-(2 * Real.sqrt u)) (2 * Real.sqrt u)) := by
  intro z1 hz1 z2 hz2 hlt
  unfold Omod
  have h1 : (∫ t in z1..z2, Real.sqrt (u - t ^ 2 / 4)) +
      (∫ t in z2..(2 * Real.sqrt u), Real.sqrt (u - t ^ 2 / 4)) =
      ∫ t in z1..(2 * Real.sqrt u), Real.sqrt (u - t ^ 2 / 4) :=
    intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun t => Real.sqrt (u - t ^ 2 / 4)) z1 z2)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun t => Real.sqrt (u - t ^ 2 / 4)) z2 (2 * Real.sqrt u))
  suffices hpos : 0 < ∫ t in z1..z2, Real.sqrt (u - t ^ 2 / 4) by linarith
  have hcont : ContinuousOn (fun t => Real.sqrt (u - t ^ 2 / 4)) (Icc z1 z2) := by fun_prop
  have hnn : ∀ t ∈ Ioc z1 z2, 0 ≤ Real.sqrt (u - t ^ 2 / 4) := fun _ _ => Real.sqrt_nonneg _
  have hmid_mem : (z1 + z2) / 2 ∈ Icc z1 z2 := ⟨by linarith, by linarith⟩
  have hmid_pos : 0 < Real.sqrt (u - ((z1 + z2) / 2) ^ 2 / 4) := by
    have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by rw [mul_pow, Real.sq_sqrt hu.le]; ring
    have hlo : -(2 * Real.sqrt u) < (z1 + z2) / 2 := by linarith [hz1.1]
    have hhi : (z1 + z2) / 2 < 2 * Real.sqrt u := by linarith [hz2.2]
    have h4 : ((z1 + z2) / 2) ^ 2 < 4 * u := by nlinarith only [hlo, hhi, hsq]
    exact Real.sqrt_pos.mpr (by linarith)
  exact intervalIntegral.integral_pos hlt hcont hnn ⟨(z1 + z2) / 2, hmid_mem, hmid_pos⟩

lemma existsUnique_Omod_eq {u Θ : ℝ} (hu : 0 ≤ u) (hΘ0 : 0 ≤ Θ) (hΘ1 : Θ ≤ Real.pi * u) :
    ∃! z : ℝ, z ∈ Icc (-(2 * Real.sqrt u)) (2 * Real.sqrt u) ∧ Omod u z = Θ := by
  rcases hu.eq_or_lt with rfl | hpos
  · have hΘ : Θ = 0 := by linarith [mul_zero Real.pi]
    refine ⟨0, ⟨by simp, by simp [Omod, hΘ]⟩, ?_⟩
    intro w ⟨hw, _⟩
    simp only [Real.sqrt_zero, mul_zero, neg_zero, mem_Icc] at hw
    linarith [hw.1, hw.2]
  · have hcont : ContinuousOn (Omod u) (Icc (-(2 * Real.sqrt u)) (2 * Real.sqrt u)) := by
      have hrew : Omod u = fun w => -(∫ t in (2 * Real.sqrt u)..w, Real.sqrt (u - t ^ 2 / 4)) := by
        ext w; unfold Omod; exact intervalIntegral.integral_symm (2 * Real.sqrt u) w
      rw [hrew]
      exact (intervalIntegral.continuous_primitive (Continuous.intervalIntegrable (μ := volume)
        (by fun_prop : Continuous fun t => Real.sqrt (u - t ^ 2 / 4))) (2 * Real.sqrt u)).continuousOn.neg
    have hle : -(2 * Real.sqrt u) ≤ 2 * Real.sqrt u := by linarith [Real.sqrt_nonneg u]
    have hmem : Θ ∈ Icc (Omod u (2 * Real.sqrt u)) (Omod u (-(2 * Real.sqrt u))) := by
      rw [Omod_top, Omod_bot hpos.le]; exact ⟨hΘ0, hΘ1⟩
    obtain ⟨z, hz, hOz⟩ := intermediate_value_Icc' hle hcont hmem
    refine ⟨z, ⟨hz, hOz⟩, ?_⟩
    intro w ⟨hw, hOw⟩
    exact (Omod_strictAntiOn hpos).injOn hw hz (hOw.trans hOz.symm)
end FormalResearch.JacobiEigenvectors.Charts
