module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordSoft
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkPhasesPC

/-!
# Paper J, Phase II (WP3b, Part 1): Hestenes extension, oscillatory model action, and the scalar implicit equation at a turning point / collision

Source: Paper J `app_smooth.tex` Sections `sec:smo-swc` (`eq:smo-SWC.4`--`eq:smo-SWC.15`) and
`sec:smo-rsw` (`eq:smo-RS.2`--`eq:smo-RS.8`, `lem:smo-refl`).

This module provides the local analytic machinery for the bulk Weber–Langer coordinate `Y(u; X)`
through simple turning points and hard-edge collisions (`X = B_0(0)`):
1. `hestenes4`: explicit 5-point Hestenes `C^4` reflection extension past `u = 0` (`lem:smo-refl`).
2. `Omod`: the oscillatory model action `int_z^{2 sqrt u} sqrt(u - t^2 / 4) dt`, its derivatives,
   strict monotonicity, and unique inversion `existsUnique_Omod_eq`.
3. The scalar implicit equation `eq:smo-SWC.15`:
   `Lfun x ρ η = Rfun q ustar ρ x`, where `Hfac x ρ y = 4 - 4 ρ y - x y^2`,
   `Lfun x ρ η = (1/2) int_0^η sqrt(Hfac x ρ y) dy`, and
   `Rfun q ustar ρ x = 2 int_0^1 t^2 Dfun q ustar ρ (t^2 x) dt`.
   We prove the exact identities at `x = 0` (`etaStar`), the `(x ∂_x + 3/2)` differential
   identities, `ContDiffOn ℝ 3` of `Lfun` and `Rfun` via `ContDiffOn.parametric_integral`,
   and that any `C^1` solution `η` produces `Z_loc(u) = 2 ρ + (u - u_*) η(u - u_*)` satisfying
   both `matchO` (`u ≥ u_*`) and `matchF` (`0 < u ≤ u_*`).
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

/-! ### 3. The scalar implicit equation `eq:smo-SWC.15` at a signed turn -/

/-- The turning factor `H(x, ρ, y) = 4 - 4 ρ y - x y^2` (`eq:smo-SWC.7`). -/
def Hfac (x ρ y : ℝ) : ℝ := 4 - 4 * ρ * y - x * y ^ 2

/-- Algebraic factorisation `4 u - (2 ρ + x y)^2 = x * Hfac x ρ y` (`eq:smo-SWC.7`). -/
lemma turn_factor_eq (ρ x y : ℝ) :
    4 * (ρ ^ 2 + x) - (2 * ρ + x * y) ^ 2 = x * Hfac x ρ y := by
  unfold Hfac; ring

/-- Hadamard quotient `q_1(x) = ∫_0^1 q'(u_* + t x) dt` (`eq:smo-SWC.4`, `eq:smo-RS.6`). -/
def qHadamard (q : ℝ → ℝ) (ustar x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv q (ustar + t * x)

/-- Fundamental Hadamard identity: `q(u_* + x) = q(u_*) + x * qHadamard q ustar x`. -/
lemma hadamard_eq {q : ℝ → ℝ} {ustar x : ℝ}
    (hq : ContDiffOn ℝ 1 q (uIcc ustar (ustar + x)))
    (hd : ∀ s ∈ uIcc ustar (ustar + x), HasDerivAt q (deriv q s) s) :
    q (ustar + x) = q ustar + x * qHadamard q ustar x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [qHadamard]
  · unfold qHadamard
    have hcont : ContinuousOn (fun t : ℝ => deriv q (ustar + t * x)) (Icc 0 1) := by
      -- `deriv q` is continuous on `uIcc ustar (ustar + x)`
      have hmaps : MapsTo (fun t : ℝ => ustar + t * x) (Icc 0 1) (uIcc ustar (ustar + x)) := by
        intro t ht
        rcases le_total 0 x with hx0 | hx0
        · rw [uIcc_of_le (by linarith)]; exact ⟨by nlinarith only [ht.1, hx0], by nlinarith only [ht.2, hx0]⟩
        · rw [uIcc_of_ge (by linarith)]; exact ⟨by nlinarith only [ht.2, hx0], by nlinarith only [ht.1, hx0]⟩
      have hud : UniqueDiffOn ℝ (uIcc ustar (ustar + x)) :=
        uniqueDiffOn_Icc (by
          rcases lt_or_gt_of_ne hx with h | h
          · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
          · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith)
      have hcd1 : ContDiffOn ℝ ((0 : ℕ∞) + 1) q (uIcc ustar (ustar + x)) := hq
      have hdw : ContinuousOn (derivWithin q (uIcc ustar (ustar + x))) (uIcc ustar (ustar + x)) :=
        ((contDiffOn_succ_iff_derivWithin hud).mp hcd1).2.2.continuousOn
      have hdeq : ContinuousOn (deriv q) (uIcc ustar (ustar + x)) :=
        hdw.congr fun s hs => ((hd s hs).hasDerivWithinAt.derivWithin (hud s hs)).symm
      exact hdeq.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) hmaps
    have h1 : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => q (ustar + s * x)) (x * deriv q (ustar + t * x)) t := by
      intro t ht
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      have hmem : ustar + t * x ∈ uIcc ustar (ustar + x) := by
        rcases le_total 0 x with hx0 | hx0
        · rw [uIcc_of_le (by linarith)]; exact ⟨by nlinarith only [ht.1, hx0], by nlinarith only [ht.2, hx0]⟩
        · rw [uIcc_of_ge (by linarith)]; exact ⟨by nlinarith only [ht.2, hx0], by nlinarith only [ht.1, hx0]⟩
      have hlin : HasDerivAt (fun s : ℝ => ustar + s * x) x t := by
        have h := (hasDerivAt_const t ustar).add ((hasDerivAt_id' t).mul_const x)
        refine h.congr_deriv ?_; ring
      have h := (hd (ustar + t * x) hmem).comp t hlin
      refine h.congr_deriv ?_; ring
    have hint : IntervalIntegrable (fun t : ℝ => x * deriv q (ustar + t * x)) volume 0 1 :=
      (continuousOn_const.mul hcont).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hint
    rw [intervalIntegral.integral_const_mul] at hftc
    simp only [one_mul, zero_mul, add_zero] at hftc
    linarith

/-- The LHS of `eq:smo-SWC.15`: `Lfun x ρ η = (1/2) ∫_0^η sqrt(H(x, ρ, y)) dy`. -/
def Lfun (x ρ η : ℝ) : ℝ :=
  (η / 2) * ∫ t in (0 : ℝ)..1, Real.sqrt (Hfac x ρ (t * η))

lemma Lfun_eq_integral (x ρ η : ℝ) :
    Lfun x ρ η = (1 / 2) * ∫ y in (0 : ℝ)..η, Real.sqrt (Hfac x ρ y) := by
  unfold Lfun
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  · have h := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
      (fun y => Real.sqrt (Hfac x ρ y)) hη
    simp only [zero_mul, one_mul, smul_eq_mul] at h
    rw [h]
    field_simp

/-- The integrand `D(x) = ∫_0^{q_1(x)} H(x, ρ, y)^{-1/2} dy` (`eq:smo-SWC.15`). -/
def Dfun (q : ℝ → ℝ) (ustar ρ x : ℝ) : ℝ :=
  qHadamard q ustar x * ∫ s in (0 : ℝ)..1, 1 / Real.sqrt (Hfac x ρ (s * qHadamard q ustar x))

lemma Dfun_eq_integral (q : ℝ → ℝ) (ustar ρ x : ℝ) :
    Dfun q ustar ρ x = ∫ y in (0 : ℝ)..(qHadamard q ustar x), 1 / Real.sqrt (Hfac x ρ y) := by
  unfold Dfun
  set q1 := qHadamard q ustar x
  rcases eq_or_ne q1 0 with hq1 | hq1
  · simp [hq1]
  · have h := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
      (fun y => 1 / Real.sqrt (Hfac x ρ y)) hq1
    simp only [zero_mul, one_mul, smul_eq_mul] at h
    rw [h]
    field_simp

/-- The RHS of `eq:smo-SWC.15`: `Rfun q ustar ρ x = 2 ∫_0^1 t^2 D(t^2 x) dt`
(obtained from `∫_0^1 v^{1/2} D(v x) dv` by `v = t^2`, removing the `v^{1/2}` singularity at `0`). -/
def Rfun (q : ℝ → ℝ) (ustar ρ x : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, t ^ 2 * Dfun q ustar ρ (t ^ 2 * x)

/-- Removable formula for the `x = 0` root `η_*` (`eq:smo-SWC.12`):
`etaStar ρ b = b * ∫_0^1 (1/3) (1 - t ρ b)^{-2/3} dt`, satisfying `1 - ρ η_* = (1 - ρ b)^{1/3}`. -/
def etaStar (ρ b : ℝ) : ℝ :=
  b * ∫ t in (0 : ℝ)..1, (1 / 3 : ℝ) * (1 - t * ρ * b) ^ (-(2 / 3 : ℝ))

private lemma convex_pos_of_pos {t a : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 < a) :
    0 < (1 - t) + t * a := by
  rcases ht0.eq_or_lt with rfl | ht
  · linarith
  · nlinarith

lemma one_sub_mul_etaStar {ρ b : ℝ} (hpos : 0 < 1 - ρ * b) :
    1 - ρ * etaStar ρ b = (1 - ρ * b) ^ ((1 : ℝ) / 3) := by
  unfold etaStar
  rcases eq_or_ne (ρ * b) 0 with h0 | hne
  · have h1 : ρ * (b * ∫ t in (0 : ℝ)..1, (1 / 3 : ℝ) * (1 - t * ρ * b) ^ (-(2 / 3 : ℝ))) = 0 := by
      have : ρ * (b * ∫ t in (0 : ℝ)..1, (1 / 3 : ℝ) * (1 - t * ρ * b) ^ (-(2 / 3 : ℝ))) =
          (ρ * b) * ∫ t in (0 : ℝ)..1, (1 / 3 : ℝ) * (1 - t * ρ * b) ^ (-(2 / 3 : ℝ)) := by ring
      rw [this, h0, zero_mul]
    rw [h1, h0]; simp
  · have hpos_t : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * (ρ * b) := by
      intro t ht
      have hconv : 1 - t * (ρ * b) = (1 - t) + t * (1 - ρ * b) := by ring
      rw [hconv]; exact convex_pos_of_pos ht.1 ht.2 hpos
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => -((1 - s * (ρ * b)) ^ ((1 : ℝ) / 3)))
          ((1 / 3 : ℝ) * (ρ * b) * (1 - t * (ρ * b)) ^ (-(2 / 3 : ℝ))) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hlin : HasDerivAt (fun s : ℝ => 1 - s * (ρ * b)) (-(ρ * b)) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).mul_const (ρ * b))
        refine h.congr_deriv ?_; ring
      have hrp := (hlin.rpow_const (Or.inl (hpos_t t ht).ne') (p := (1 : ℝ) / 3)).neg
      refine hrp.congr_deriv ?_
      have hexp : (1 : ℝ) / 3 - 1 = -(2 / 3 : ℝ) := by norm_num
      rw [hexp]; ring
    have hcont : ContinuousOn (fun t : ℝ => (1 / 3 : ℝ) * (ρ * b) * (1 - t * (ρ * b)) ^ (-(2 / 3 : ℝ))) (Icc 0 1) := by
      refine continuousOn_const.mul ?_
      exact ContinuousOn.rpow_const (by fun_prop) (fun t ht => Or.inl (hpos_t t ht).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc zero_le_one)
    simp only [one_mul, zero_mul, sub_zero, Real.one_rpow] at hftc
    have hrew : (∫ t in (0 : ℝ)..1, (1 / 3 : ℝ) * (ρ * b) * (1 - t * (ρ * b)) ^ (-(2 / 3 : ℝ))) =
        ρ * (b * ∫ t in (0 : ℝ)..1, (1 / 3 : ℝ) * (1 - t * ρ * b) ^ (-(2 / 3 : ℝ))) := by
      have hmul : ∀ t : ℝ, (1 / 3 : ℝ) * (ρ * b) * (1 - t * (ρ * b)) ^ (-(2 / 3 : ℝ)) =
          (ρ * b) * ((1 / 3 : ℝ) * (1 - t * ρ * b) ^ (-(2 / 3 : ℝ))) := fun t => by ring
      simp_rw [hmul, intervalIntegral.integral_const_mul]
      ring
    linarith only [hftc, hrew]

lemma Hfac_zero_etaStar_pos {ρ b : ℝ} (hpos : 0 < 1 - ρ * b) (t : ℝ) (ht : t ∈ Icc 0 1) :
    0 < Hfac 0 ρ (t * etaStar ρ b) := by
  unfold Hfac
  have h1 := one_sub_mul_etaStar hpos
  have h2 : 0 < 1 - ρ * etaStar ρ b := by rw [h1]; exact Real.rpow_pos_of_pos hpos _
  have hlin : 0 < 1 - t * (ρ * etaStar ρ b) := by
    have hconv : 1 - t * (ρ * etaStar ρ b) = (1 - t) + t * (1 - ρ * etaStar ρ b) := by ring
    rw [hconv]; exact convex_pos_of_pos ht.1 ht.2 h2
  nlinarith only [hlin]

/-- Exact solution at `x = 0` (`eq:smo-SWC.12`): `Lfun 0 ρ (etaStar ρ b) = Rfun q ustar ρ 0`
when `b = deriv q ustar` and `1 - ρ b > 0`. -/
lemma Lfun_zero_etaStar_eq_Rfun_zero {q : ℝ → ℝ} {ustar ρ : ℝ}
    (hpos : 0 < 1 - ρ * deriv q ustar) :
    Lfun 0 ρ (etaStar ρ (deriv q ustar)) = Rfun q ustar ρ 0 := by
  set b := deriv q ustar
  have hq1_0 : qHadamard q ustar 0 = b := by
    unfold qHadamard; simp [b]
  -- Evaluate `Rfun q ustar ρ 0 = (2/3) Dfun q ustar ρ 0`
  have hR0 : Rfun q ustar ρ 0 = (2 / 3) * Dfun q ustar ρ 0 := by
    unfold Rfun
    simp only [mul_zero]
    rw [intervalIntegral.integral_mul_const]
    have hcube : ∫ t in (0 : ℝ)..1, (t : ℝ) ^ 2 = 1 / 3 := by
      rw [integral_pow]; norm_num
    rw [hcube]; ring
  -- Evaluate `Lfun 0 ρ η` and `Dfun q ustar ρ 0`
  rw [Lfun_eq_integral, hR0, Dfun_eq_integral, hq1_0]
  rcases eq_or_ne ρ 0 with rfl | hρ
  · -- Collision case `ρ = 0`: `etaStar 0 b = b / 3`, `Hfac 0 0 y = 4`
    have heta0 : etaStar 0 b = b / 3 := by
      unfold etaStar; simp; ring
    rw [heta0]
    simp only [Hfac, mul_zero, zero_mul, sub_zero, show Real.sqrt 4 = 2 by norm_num,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  · -- Non-collision case `ρ ≠ 0`: integrate `(4 - 4 ρ y)^{1/2}` and `(4 - 4 ρ y)^{-1/2}` by FTC
    set η := etaStar ρ b
    have hη_eq : 1 - ρ * η = (1 - ρ * b) ^ ((1 : ℝ) / 3) := one_sub_mul_etaStar hpos
    have hη_pos : 0 < 1 - ρ * η := by rw [hη_eq]; exact Real.rpow_pos_of_pos hpos _
    have hseg_η : ∀ y ∈ uIcc (0 : ℝ) η, 0 < 1 - ρ * y := by
      intro y hy
      rcases le_total 0 η with h | h
      · rw [uIcc_of_le h] at hy
        rcases h.eq_or_lt with h0 | hlt
        · have : y = 0 := by linarith [hy.1, hy.2, h0]
          simp [this]
        · have ht1 : 0 ≤ y / η := div_nonneg hy.1 hlt.le
          have ht2 : y / η ≤ 1 := (div_le_one hlt).mpr hy.2
          have hηne : η ≠ 0 := hlt.ne'
          have hconv : 1 - ρ * y = (1 - y / η) + (y / η) * (1 - ρ * η) := by field_simp; ring
          rw [hconv]; exact convex_pos_of_pos ht1 ht2 hη_pos
      · rw [uIcc_of_ge h] at hy
        rcases h.eq_or_lt with h0 | hlt
        · have : y = 0 := by linarith [hy.1, hy.2, h0]
          simp [this]
        · have ht1 : 0 ≤ y / η := div_nonneg_of_nonpos hy.2 hlt.le
          have ht2 : y / η ≤ 1 := (div_le_one_of_neg hlt).mpr hy.1
          have hηne : η ≠ 0 := hlt.ne
          have hconv : 1 - ρ * y = (1 - y / η) + (y / η) * (1 - ρ * η) := by field_simp; ring
          rw [hconv]; exact convex_pos_of_pos ht1 ht2 hη_pos
    have hseg_b : ∀ y ∈ uIcc (0 : ℝ) b, 0 < 1 - ρ * y := by
      intro y hy
      rcases le_total 0 b with h | h
      · rw [uIcc_of_le h] at hy
        rcases h.eq_or_lt with h0 | hlt
        · have : y = 0 := by linarith [hy.1, hy.2, h0]
          simp [this]
        · have ht1 : 0 ≤ y / b := div_nonneg hy.1 hlt.le
          have ht2 : y / b ≤ 1 := (div_le_one hlt).mpr hy.2
          have hbne : b ≠ 0 := hlt.ne'
          have hconv : 1 - ρ * y = (1 - y / b) + (y / b) * (1 - ρ * b) := by field_simp; ring
          rw [hconv]; exact convex_pos_of_pos ht1 ht2 hpos
      · rw [uIcc_of_ge h] at hy
        rcases h.eq_or_lt with h0 | hlt
        · have : y = 0 := by linarith [hy.1, hy.2, h0]
          simp [this]
        · have ht1 : 0 ≤ y / b := div_nonneg_of_nonpos hy.2 hlt.le
          have ht2 : y / b ≤ 1 := (div_le_one_of_neg hlt).mpr hy.1
          have hbne : b ≠ 0 := hlt.ne
          have hconv : 1 - ρ * y = (1 - y / b) + (y / b) * (1 - ρ * b) := by field_simp; ring
          rw [hconv]; exact convex_pos_of_pos ht1 ht2 hpos
    -- LHS integral: `∫_0^η 2 sqrt(1 - ρ y) dy = (4 / (3 ρ)) (1 - (1 - ρ η)^{3/2})`
    have hLHS : (1 / 2) * ∫ y in (0 : ℝ)..η, Real.sqrt (Hfac 0 ρ y) =
        (2 / (3 * ρ)) * (1 - (1 - ρ * η) ^ ((3 : ℝ) / 2)) := by
      have hd : ∀ y ∈ uIcc (0 : ℝ) η,
          HasDerivAt (fun s : ℝ => -(4 / (3 * ρ)) * (1 - ρ * s) ^ ((3 : ℝ) / 2))
            (Real.sqrt (Hfac 0 ρ y)) y := by
        intro y hy
        have hlin : HasDerivAt (fun s : ℝ => 1 - ρ * s) (-ρ) y := by
          have h := (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id' y).const_mul ρ)
          refine h.congr_deriv ?_; ring
        have hrp := (hlin.rpow_const (Or.inl (hseg_η y hy).ne') (p := (3 : ℝ) / 2)).const_mul (-(4 / (3 * ρ)))
        refine hrp.congr_deriv ?_
        have hexp : (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 := by norm_num
        rw [hexp, ← Real.sqrt_eq_rpow]
        unfold Hfac
        have h4 : 4 - 4 * ρ * y - 0 * y ^ 2 = 4 * (1 - ρ * y) := by ring
        rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
        field_simp; ring
      have hint : IntervalIntegrable (fun y => Real.sqrt (Hfac 0 ρ y)) volume 0 η := by
        apply Continuous.intervalIntegrable; unfold Hfac; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp only [mul_zero, sub_zero, Real.one_rpow]
      ring
    -- RHS integral: `∫_0^b 1 / (2 sqrt(1 - ρ y)) dy = (1 / ρ) (1 - (1 - ρ b)^{1/2})`
    have hRHS : ∫ y in (0 : ℝ)..b, 1 / Real.sqrt (Hfac 0 ρ y) =
        (1 / ρ) * (1 - (1 - ρ * b) ^ ((1 : ℝ) / 2)) := by
      have hd : ∀ y ∈ uIcc (0 : ℝ) b,
          HasDerivAt (fun s : ℝ => -(1 / ρ) * (1 - ρ * s) ^ ((1 : ℝ) / 2))
            (1 / Real.sqrt (Hfac 0 ρ y)) y := by
        intro y hy
        have hlin : HasDerivAt (fun s : ℝ => 1 - ρ * s) (-ρ) y := by
          have h := (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id' y).const_mul ρ)
          refine h.congr_deriv ?_; ring
        have hrp := (hlin.rpow_const (Or.inl (hseg_b y hy).ne') (p := (1 : ℝ) / 2)).const_mul (-(1 / ρ))
        refine hrp.congr_deriv ?_
        have hexp : (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg (hseg_b y hy).le, ← Real.sqrt_eq_rpow]
        unfold Hfac
        have h4 : 4 - 4 * ρ * y - 0 * y ^ 2 = 4 * (1 - ρ * y) := by ring
        rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
        field_simp
      have hcont : ContinuousOn (fun y => 1 / Real.sqrt (Hfac 0 ρ y)) (uIcc 0 b) := by
        refine continuousOn_const.div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
        intro y hy
        have h4 : Hfac 0 ρ y = 4 * (1 - ρ * y) := by unfold Hfac; ring
        rw [h4]
        exact (Real.sqrt_pos.mpr (by linarith [hseg_b y hy])).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
      simp only [mul_zero, sub_zero, Real.one_rpow]
      ring
    rw [hLHS, hRHS, hη_eq, ← Real.rpow_mul hpos.le]
    norm_num
    ring_nf

/-- Derivative of `Lfun x ρ` with respect to `η`: `∂_η Lfun x ρ η = (1/2) sqrt(Hfac x ρ η)`. -/
lemma hasDerivAt_Lfun_eta (x ρ η : ℝ) :
    HasDerivAt (Lfun x ρ) ((1 / 2) * Real.sqrt (Hfac x ρ η)) η := by
  have hrew : Lfun x ρ = fun w => (1 / 2) * ∫ y in (0 : ℝ)..w, Real.sqrt (Hfac x ρ y) := by
    ext w; exact Lfun_eq_integral x ρ w
  rw [hrew]
  have hcont : Continuous (fun y : ℝ => Real.sqrt (Hfac x ρ y)) := by unfold Hfac; fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (Continuous.intervalIntegrable (μ := volume) hcont 0 η)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 η)) hcont.continuousAt).const_mul (1 / 2)

/-- Derivative of `Lfun x ρ η` with respect to `x` at fixed `ρ, η` when `Hfac x ρ y > 0` on `uIcc 0 η`. -/
lemma hasDerivAt_Lfun_x {x ρ η : ℝ} (hpos : ∀ y ∈ uIcc 0 η, 0 < Hfac x ρ y) :
    HasDerivAt (fun s => Lfun s ρ η)
      ((1 / 2) * ∫ y in (0 : ℝ)..η, -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y))) x := by
  have hrew : (fun s => Lfun s ρ η) = fun s => (1 / 2) * ∫ y in (0 : ℝ)..η, Real.sqrt (Hfac s ρ y) := by
    ext s; exact Lfun_eq_integral s ρ η
  rw [hrew]
  -- Find `ε > 0` such that `Hfac s ρ y ≥ c > 0` on `ball x ε × uIcc 0 η`
  have hcontH : Continuous (fun p : ℝ × ℝ => Hfac p.1 ρ p.2) := by unfold Hfac; fun_prop
  obtain ⟨y0, hy0, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc
    (hcontH.comp (continuous_const.prodMk continuous_id)).continuousOn
  set c := Hfac x ρ y0
  have hc : 0 < c := hpos y0 hy0
  set M := max |η| 1
  set ε := c / (2 * M ^ 2)
  have hε : 0 < ε := by positivity
  have hH_ge : ∀ s ∈ Metric.ball x ε, ∀ y ∈ uIcc 0 η, c / 2 ≤ Hfac s ρ y := by
    intro s hs y hy
    have hy_le : |y| ≤ M := by
      rcases le_total 0 η with h | h
      · rw [uIcc_of_le h] at hy
        rw [abs_of_nonneg hy.1]; exact hy.2.trans ((le_abs_self η).trans (le_max_left _ _))
      · rw [uIcc_of_ge h] at hy
        rw [abs_of_nonpos hy.2]
        have : -y ≤ -η := by linarith [hy.1]
        have : -η = |η| := (abs_of_nonpos h).symm
        linarith [le_max_left |η| 1]
    have hdiff : |Hfac s ρ y - Hfac x ρ y| ≤ c / 2 := by
      have heq : Hfac s ρ y - Hfac x ρ y = -(s - x) * y ^ 2 := by unfold Hfac; ring
      rw [heq, abs_mul, abs_neg, abs_sq]
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hsq : |y| ^ 2 ≤ M ^ 2 := by nlinarith only [hy_le, abs_nonneg y]
      have h1 : |s - x| * |y| ^ 2 ≤ ε * M ^ 2 := mul_le_mul hs.le hsq (sq_nonneg _) hε.le
      have h2 : ε * M ^ 2 = c / 2 := by
        have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right |η| 1)
        simp only [ε]; field_simp
      rw [sq_abs] at h1
      linarith only [h1, h2]
    have hge_x : c ≤ Hfac x ρ y := hmin hy
    linarith [(abs_le.mp hdiff).1]
  have hd_pt : ∀ s ∈ Metric.ball x ε, ∀ y ∈ uIcc 0 η,
      HasDerivAt (fun s' => Real.sqrt (Hfac s' ρ y)) (-(y ^ 2) / (2 * Real.sqrt (Hfac s ρ y))) s := by
    intro s hs y hy
    have hlin : HasDerivAt (fun s' => Hfac s' ρ y) (-(y ^ 2)) s := by
      unfold Hfac
      have h := (hasDerivAt_const s (4 - 4 * ρ * y)).sub ((hasDerivAt_id' s).mul_const (y ^ 2))
      refine h.congr_deriv ?_; ring
    exact hlin.sqrt (by linarith [hH_ge s hs y hy])
  have hbound : ∀ s ∈ Metric.ball x ε, ∀ y ∈ uIcc 0 η,
      ‖-(y ^ 2) / (2 * Real.sqrt (Hfac s ρ y))‖ ≤ M ^ 2 / (2 * Real.sqrt (c / 2)) := by
    intro s hs y hy
    have hHpos : 0 < Hfac s ρ y := by linarith [hH_ge s hs y hy]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_sq, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (Hfac s ρ y))]
    have hy_le : |y| ≤ M := by
      rcases le_total 0 η with h | h
      · rw [uIcc_of_le h] at hy
        rw [abs_of_nonneg hy.1]; exact hy.2.trans ((le_abs_self η).trans (le_max_left _ _))
      · rw [uIcc_of_ge h] at hy
        rw [abs_of_nonpos hy.2]
        have : -η = |η| := (abs_of_nonpos h).symm
        linarith [hy.1, le_max_left |η| 1]
    have hnum : y ^ 2 ≤ M ^ 2 := by nlinarith only [hy_le, abs_nonneg y, sq_abs y]
    have hden : 2 * Real.sqrt (c / 2) ≤ 2 * Real.sqrt (Hfac s ρ y) := by
      gcongr; exact hH_ge s hs y hy
    exact div_le_div₀ (sq_nonneg M) hnum (by positivity) hden
  have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (Metric.ball_mem_nhds x hε)
    (Filter.Eventually.of_forall fun s =>
      (by unfold Hfac; fun_prop : Continuous fun y => Real.sqrt (Hfac s ρ y)).aestronglyMeasurable)
    (Continuous.intervalIntegrable (μ := volume) (by unfold Hfac; fun_prop : Continuous fun y => Real.sqrt (Hfac x ρ y)) 0 η)
    (by
      have hcont : ContinuousOn (fun y => -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y))) (uIcc 0 η) := by
        refine (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
        intro y hy; have := hpos y hy; exact (by positivity : 0 < 2 * Real.sqrt (Hfac x ρ y)).ne'
      exact (hcont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun y hy => fun s hs => hbound s hs y (uIoc_subset_uIcc hy))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun y hy => fun s hs => hd_pt s hs y (uIoc_subset_uIcc hy))
  exact hdiff_int.2.const_mul (1 / 2)

/-- The key `(x ∂_x + 3/2)` identity for `Lfun` (`app_smooth.tex` line 530):
for any `C^1` function `η` at `x` with `Hfac x ρ y > 0` on `uIcc 0 (η x)`,
`x * d/dx [Lfun x ρ (η x)] + (3/2) * Lfun x ρ (η x) = (1/2) * sqrt(Hfac x ρ (η x)) * (η x + x * η'(x)) + ∫_0^{η x} H(x, ρ, y)^{-1/2} dy`. -/
lemma euler_op_Lfun {x ρ η0 η' : ℝ} {η : ℝ → ℝ}
    (hη0 : η x = η0) (hηd : HasDerivAt η η' x) (hpos : ∀ y ∈ uIcc 0 η0, 0 < Hfac x ρ y) :
    HasDerivAt (fun s => Lfun s ρ (η s))
      (((1 / 2) * ∫ y in (0 : ℝ)..η0, -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y))) +
        ((1 / 2) * Real.sqrt (Hfac x ρ η0)) * η') x ∧
    x * (((1 / 2) * ∫ y in (0 : ℝ)..η0, -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y))) +
        ((1 / 2) * Real.sqrt (Hfac x ρ η0)) * η') + (3 / 2) * Lfun x ρ η0 =
      (1 / 2) * Real.sqrt (Hfac x ρ η0) * (η0 + x * η') +
        ∫ y in (0 : ℝ)..η0, 1 / Real.sqrt (Hfac x ρ y) := by
  -- Step 1: Total derivative of `s ↦ Lfun s ρ (η s)` at `x` via `ContDiffAt` of `(s, w) ↦ Lfun s ρ w`
  -- Wait: `Lfun s ρ w = (w / 2) * ∫ t in 0..1, √(Hfac s ρ (t * w))` is `C^∞` at `(x, η0)`!
  have hpos_t : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Hfac x ρ (t * η0) := by
    intro t ht
    apply hpos
    rcases le_total 0 η0 with h | h
    · rw [uIcc_of_le h]; exact ⟨by nlinarith only [ht.1, h], by nlinarith only [ht.2, h]⟩
    · rw [uIcc_of_ge h]; exact ⟨by nlinarith only [ht.2, h], by nlinarith only [ht.1, h]⟩
  have hL_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Lfun p.1 ρ p.2) (x, η0) := by
    -- Open neighbourhood `U` of `(x, η0)` where `Hfac p.1 ρ (t * p.2) > 0` for all `t ∈ [0, 1]`
    have hcontH : Continuous (fun q : (ℝ × ℝ) × ℝ => Hfac q.1.1 ρ (q.2 * q.1.2)) := by unfold Hfac; fun_prop
    -- By compactness of `Icc 0 1`, there is an open `U ∋ (x, η0)` on which `Hfac > 0` on `U × Icc 0 1`
    have hU : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (x, η0) ∈ U ∧ ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, 0 < Hfac p.1 ρ (t * p.2) := by
      have hopen : IsOpen {q : (ℝ × ℝ) × ℝ | 0 < Hfac q.1.1 ρ (q.2 * q.1.2)} :=
        isOpen_lt continuous_const hcontH
      have hsub : {(x, η0)} ×ˢ Icc (0 : ℝ) 1 ⊆ {q : (ℝ × ℝ) × ℝ | 0 < Hfac q.1.1 ρ (q.2 * q.1.2)} := by
        rintro ⟨p, t⟩ ⟨hp, ht⟩
        have hp' : p = (x, η0) := mem_singleton_iff.mp hp
        rw [hp']
        exact hpos_t t ht
      obtain ⟨U, V, hUo, _, hUmem, hVsub, hprod⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
      exact ⟨U, hUo, hUmem (mem_singleton _), fun p hp t ht => hprod (Set.mk_mem_prod hp (hVsub ht))⟩
    obtain ⟨U, hUo, hUmem, hUpos⟩ := hU
    have hint_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, Real.sqrt (Hfac p.1 ρ (t * p.2))) U := by
      have hrew : (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, Real.sqrt (Hfac p.1 ρ (t * p.2))) =
          fun p : ℝ × ℝ => ∫ t in Ioc (0 : ℝ) 1, Real.sqrt (Hfac p.1 ρ (t * p.2)) := by
        ext p; rw [intervalIntegral.integral_of_le zero_le_one]
      rw [hrew]
      refine ContDiffOn.parametric_integral hUo isCompact_Icc Ioc_subset_Icc_self ?_ (by simp)
      have hH_cd : ContDiffOn ℝ 1 (fun q : (ℝ × ℝ) × ℝ => Hfac q.1.1 ρ (q.2 * q.1.2)) (U ×ˢ Icc 0 1) := by
        unfold Hfac; fun_prop
      exact hH_cd.sqrt (fun q hq => (hUpos q.1 hq.1 q.2 hq.2).ne')
    have hL_on : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => Lfun p.1 ρ p.2) U := by
      unfold Lfun
      exact (contDiffOn_snd.div_const 2).mul hint_cd
    exact hL_on.contDiffAt (hUo.mem_nhds hUmem)
  have hfd := hL_cd.differentiableAt one_ne_zero |>.hasFDerivAt
  have h1 : fderiv ℝ (fun p : ℝ × ℝ => Lfun p.1 ρ p.2) (x, η0) (1, 0) =
      (1 / 2) * ∫ y in (0 : ℝ)..η0, -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y)) := by
    have hc := hfd.comp x ((hasDerivAt_id x).prodMk (hasDerivAt_const x η0)).hasFDerivAt
    simpa using hc.hasDerivAt.unique (hasDerivAt_Lfun_x hpos)
  have h2 : fderiv ℝ (fun p : ℝ × ℝ => Lfun p.1 ρ p.2) (x, η0) (0, 1) =
      (1 / 2) * Real.sqrt (Hfac x ρ η0) := by
    have hc := hfd.comp η0 ((hasDerivAt_const η0 x).prodMk (hasDerivAt_id η0)).hasFDerivAt
    simpa using hc.hasDerivAt.unique (hasDerivAt_Lfun_eta x ρ η0)
  have htot : HasDerivAt (fun s => Lfun s ρ (η s))
      (((1 / 2) * ∫ y in (0 : ℝ)..η0, -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y))) +
        ((1 / 2) * Real.sqrt (Hfac x ρ η0)) * η') x := by
    have hfd' : HasFDerivAt (fun p : ℝ × ℝ => Lfun p.1 ρ p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => Lfun p.1 ρ p.2) (x, η0)) (x, η x) := by
      rwa [hη0]
    have hcomp2 := (hfd'.comp x ((hasDerivAt_id' x).prodMk hηd).hasFDerivAt).hasDerivAt
    refine hcomp2.congr_deriv ?_
    have hsplit : ((1 : ℝ), η') = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + η' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [hsplit, map_add, map_smul, map_smul, h1, h2]
    simp only [smul_eq_mul, one_mul]
    ring
  refine ⟨htot, ?_⟩
  -- Step 2: Algebraic integral identity `(x ∂_x + 3/2) ((1/2) √H) = (1/2) ∂_y (y √H) + 1/√H`
  rw [Lfun_eq_integral]
  have hftc : (1 / 2) * (η0 * Real.sqrt (Hfac x ρ η0)) =
      ∫ y in (0 : ℝ)..η0, (1 / 2) * (Real.sqrt (Hfac x ρ y) + y * (-4 * ρ - 2 * x * y) / (2 * Real.sqrt (Hfac x ρ y))) := by
    have hd : ∀ y ∈ uIcc 0 η0,
        HasDerivAt (fun s => (1 / 2) * (s * Real.sqrt (Hfac x ρ s)))
          ((1 / 2) * (Real.sqrt (Hfac x ρ y) + y * (-4 * ρ - 2 * x * y) / (2 * Real.sqrt (Hfac x ρ y)))) y := by
      intro y hy
      have hH_d : HasDerivAt (fun s => Hfac x ρ s) (-4 * ρ - 2 * x * y) y := by
        unfold Hfac
        have h := ((hasDerivAt_const y (4 : ℝ)).sub ((hasDerivAt_id' y).const_mul (4 * ρ))).sub
          ((hasDerivAt_pow 2 y).const_mul x)
        refine h.congr_deriv ?_; ring
      have hsq := hH_d.sqrt (hpos y hy).ne'
      have hprod := ((hasDerivAt_id' y).mul hsq).const_mul (1 / 2 : ℝ)
      refine hprod.congr_deriv ?_; ring
    have hcont : ContinuousOn (fun y => (1 / 2) * (Real.sqrt (Hfac x ρ y) +
        y * (-4 * ρ - 2 * x * y) / (2 * Real.sqrt (Hfac x ρ y)))) (uIcc 0 η0) := by
      have hden : ∀ y ∈ uIcc 0 η0, 2 * Real.sqrt (Hfac x ρ y) ≠ 0 :=
        fun y hy => by have := hpos y hy; exact (by positivity : 0 < 2 * Real.sqrt (Hfac x ρ y)).ne'
      refine continuousOn_const.mul ((Continuous.continuousOn (by unfold Hfac; fun_prop)).add
        ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by unfold Hfac; fun_prop)) hden))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    simp
  have hint1 : IntervalIntegrable (fun y => -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y))) volume 0 η0 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
    intro y hy; have := hpos y hy; exact (by positivity : 0 < 2 * Real.sqrt (Hfac x ρ y)).ne'
  have hint2 : IntervalIntegrable (fun y => Real.sqrt (Hfac x ρ y)) volume 0 η0 :=
    Continuous.intervalIntegrable (by unfold Hfac; fun_prop) 0 η0
  have hint3 : IntervalIntegrable (fun y => 1 / Real.sqrt (Hfac x ρ y)) volume 0 η0 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
    intro y hy; exact (Real.sqrt_pos.mpr (hpos y hy)).ne'
  have hpt : ∀ y ∈ uIcc 0 η0,
      x * ((1 / 2) * (-(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y)))) + (3 / 2) * ((1 / 2) * Real.sqrt (Hfac x ρ y)) =
        (1 / 2) * (Real.sqrt (Hfac x ρ y) + y * (-4 * ρ - 2 * x * y) / (2 * Real.sqrt (Hfac x ρ y))) +
        1 / Real.sqrt (Hfac x ρ y) := by
    intro y hy
    have hs : 0 < Real.sqrt (Hfac x ρ y) := Real.sqrt_pos.mpr (hpos y hy)
    have hsq : Real.sqrt (Hfac x ρ y) ^ 2 = Hfac x ρ y := Real.sq_sqrt (hpos y hy).le
    have hne : Real.sqrt (Hfac x ρ y) ≠ 0 := hs.ne'
    field_simp
    rw [hsq]; unfold Hfac; ring
  have hint_eq : ∫ y in (0 : ℝ)..η0,
      (x * ((1 / 2) * (-(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y)))) + (3 / 2) * ((1 / 2) * Real.sqrt (Hfac x ρ y))) =
      ∫ y in (0 : ℝ)..η0,
        ((1 / 2) * (Real.sqrt (Hfac x ρ y) + y * (-4 * ρ - 2 * x * y) / (2 * Real.sqrt (Hfac x ρ y))) +
          1 / Real.sqrt (Hfac x ρ y)) :=
    intervalIntegral.integral_congr hpt
  have hint_a : IntervalIntegrable (fun y => (1 / 2) * (Real.sqrt (Hfac x ρ y) +
      y * (-4 * ρ - 2 * x * y) / (2 * Real.sqrt (Hfac x ρ y)))) volume 0 η0 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hden : ∀ y ∈ uIcc 0 η0, 2 * Real.sqrt (Hfac x ρ y) ≠ 0 :=
      fun y hy => by have := hpos y hy; exact (by positivity : 0 < 2 * Real.sqrt (Hfac x ρ y)).ne'
    refine continuousOn_const.mul ((Continuous.continuousOn (by unfold Hfac; fun_prop)).add
      ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by unfold Hfac; fun_prop)) hden))
  rw [intervalIntegral.integral_add ((hint1.const_mul (1 / 2)).const_mul x) ((hint2.const_mul (1 / 2)).const_mul (3 / 2)),
    intervalIntegral.integral_add hint_a hint3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hftc] at hint_eq
  nlinarith only [hint_eq]

/-- The `(x ∂_x + 3/2)` identity for `Rfun`: if `D` is `C^1` on an open set `U` containing `uIcc 0 x`,
then `R(s) = 2 ∫_0^1 t^2 D(t^2 s) dt` has derivative `2 ∫_0^1 t^4 D'(t^2 x) dt` at `x`, and
`x * R'(x) + (3/2) * R(x) = D(x)`. -/
lemma euler_op_Rfun {D : ℝ → ℝ} {U : Set ℝ} {x : ℝ} (hU : IsOpen U) (hxU : uIcc 0 x ⊆ U)
    (hD : ContDiffOn ℝ 1 D U) :
    HasDerivAt (fun s => 2 * ∫ t in (0 : ℝ)..1, t ^ 2 * D (t ^ 2 * s))
      (2 * ∫ t in (0 : ℝ)..1, t ^ 4 * deriv D (t ^ 2 * x)) x ∧
    x * (2 * ∫ t in (0 : ℝ)..1, t ^ 4 * deriv D (t ^ 2 * x)) +
      (3 / 2) * (2 * ∫ t in (0 : ℝ)..1, t ^ 2 * D (t ^ 2 * x)) = D x := by
  -- Find `ε > 0` such that `t^2 * s ∈ U` for `s ∈ ball x ε`, `t ∈ [0, 1]`
  have hcont_mul : Continuous (fun q : ℝ × ℝ => q.2 ^ 2 * q.1) := by fun_prop
  have hopen : IsOpen {q : ℝ × ℝ | q.2 ^ 2 * q.1 ∈ U} := hU.preimage hcont_mul
  have hsub : {x} ×ˢ Icc (0 : ℝ) 1 ⊆ {q : ℝ × ℝ | q.2 ^ 2 * q.1 ∈ U} := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hs' : s = x := mem_singleton_iff.mp hs
    rw [hs']
    apply hxU
    have ht2 : t ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg t, by nlinarith only [ht.1, ht.2]⟩
    rcases le_total 0 x with hx0 | hx0
    · rw [uIcc_of_le hx0]; exact ⟨by nlinarith only [ht2.1, hx0], by nlinarith only [ht2.2, hx0]⟩
    · rw [uIcc_of_ge hx0]; exact ⟨by nlinarith only [ht2.2, hx0], by nlinarith only [ht2.1, hx0]⟩
  obtain ⟨V, W, hVo, _, hVx, hWsub, hprod⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo x (hVx (mem_singleton x))
  have hball_in : ∀ s ∈ Metric.closedBall x (ε / 2), ∀ t ∈ Icc (0 : ℝ) 1, t ^ 2 * s ∈ U := fun s hs t ht =>
    hprod (Set.mk_mem_prod (hball (Metric.closedBall_subset_ball (by linarith only [hε] : ε / 2 < ε) hs)) (hWsub ht))
  have hD'c : ContinuousOn (deriv D) U := by
    have h1 : ContDiffOn ℝ ((0 : ℕ∞) + 1) D U := hD
    exact ((contDiffOn_succ_iff_derivWithin hU.uniqueDiffOn).mp h1).2.2.continuousOn.congr
      (fun y hy => (derivWithin_of_isOpen hU hy).symm)
  -- Uniform bound on `|deriv D (t^2 * s)|` on `closedBall x (ε/2) × Icc 0 1`
  have hcomp : IsCompact (Metric.closedBall x (ε / 2) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x (ε / 2)).prod isCompact_Icc
  have hcomp_cont : ContinuousOn (fun q : ℝ × ℝ => q.2 ^ 4 * deriv D (q.2 ^ 2 * q.1))
      (Metric.closedBall x (ε / 2) ×ˢ Icc (0 : ℝ) 1) := by
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    exact hD'c.comp hcont_mul.continuousOn (fun q hq => hball_in q.1 hq.1 q.2 hq.2)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcomp_cont
  have hd_pt : ∀ s ∈ Metric.ball x (ε / 2), ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s' => t ^ 2 * D (t ^ 2 * s')) (t ^ 4 * deriv D (t ^ 2 * s)) s := by
    intro s hs t ht
    have hmem : t ^ 2 * s ∈ U := hball_in s (Metric.ball_subset_closedBall hs) t ht
    have hDd : HasDerivAt D (deriv D (t ^ 2 * s)) (t ^ 2 * s) :=
      ((hD.differentiableOn one_ne_zero _ hmem).differentiableAt (hU.mem_nhds hmem)).hasDerivAt
    have hlin : HasDerivAt (fun s' : ℝ => t ^ 2 * s') (t ^ 2) s := by
      simpa using (hasDerivAt_id' s).const_mul (t ^ 2)
    have h := (hDd.comp s hlin).const_mul (t ^ 2)
    refine h.congr_deriv ?_; ring
  have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F' := fun s t => t ^ 4 * deriv D (t ^ 2 * s))
    (Metric.ball_mem_nhds x (half_pos hε))
    (by
      filter_upwards [Metric.ball_mem_nhds x (half_pos hε)] with s hs
      have hc : ContinuousOn (fun t : ℝ => t ^ 2 * D (t ^ 2 * s)) (Icc 0 1) :=
        (Continuous.continuousOn (by fun_prop)).mul
          (hD.continuousOn.comp (Continuous.continuousOn (by fun_prop))
            (fun t ht => hball_in s (Metric.ball_subset_closedBall hs) t ht))
      exact (hc.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
    (by
      have hc : ContinuousOn (fun t : ℝ => t ^ 2 * D (t ^ 2 * x)) (Icc 0 1) :=
        (Continuous.continuousOn (by fun_prop)).mul
          (hD.continuousOn.comp (Continuous.continuousOn (by fun_prop))
            (fun t ht => hball_in x (Metric.mem_closedBall_self (half_pos hε).le) t ht))
      exact hc.intervalIntegrable_of_Icc zero_le_one)
    (by
      have hc : ContinuousOn (fun t : ℝ => t ^ 4 * deriv D (t ^ 2 * x)) (Icc 0 1) :=
        (Continuous.continuousOn (by fun_prop)).mul
          (hD'c.comp (Continuous.continuousOn (by fun_prop))
            (fun t ht => hball_in x (Metric.mem_closedBall_self (half_pos hε).le) t ht))
      exact (hc.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht => fun s hs => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hM (s, t) ⟨Metric.ball_subset_closedBall hs, ht.1.le, ht.2⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht => fun s hs => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hd_pt s hs t ⟨ht.1.le, ht.2⟩)
  refine ⟨hdiff_int.2.const_mul 2, ?_⟩
  -- FTC on `t ↦ t^3 * D(t^2 * x)` on `[0, 1]`
  have hftc : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s ^ 3 * D (s ^ 2 * x))
        (3 * t ^ 2 * D (t ^ 2 * x) + 2 * x * t ^ 4 * deriv D (t ^ 2 * x)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hmem : t ^ 2 * x ∈ U := hball_in x (Metric.mem_closedBall_self (half_pos hε).le) t ht
    have hDd : HasDerivAt D (deriv D (t ^ 2 * x)) (t ^ 2 * x) :=
      ((hD.differentiableOn one_ne_zero _ hmem).differentiableAt (hU.mem_nhds hmem)).hasDerivAt
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 * x) (2 * t * x) t := by
      have h := (hasDerivAt_pow 2 t).mul_const x
      refine h.congr_deriv ?_; ring
    have hprod := (hasDerivAt_pow 3 t).mul (hDd.comp t hsq)
    refine hprod.congr_deriv ?_; simp only [Function.comp_apply]; ring
  have hint1 : IntervalIntegrable (fun t : ℝ => t ^ 2 * D (t ^ 2 * x)) volume 0 1 :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (hD.continuousOn.comp (Continuous.continuousOn (by fun_prop))
        (fun t ht => hball_in x (Metric.mem_closedBall_self (half_pos hε).le) t ht))).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun t : ℝ => t ^ 4 * deriv D (t ^ 2 * x)) volume 0 1 :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (hD'c.comp (Continuous.continuousOn (by fun_prop))
        (fun t ht => hball_in x (Metric.mem_closedBall_self (half_pos hε).le) t ht))).intervalIntegrable_of_Icc zero_le_one
  have hint_sum : IntervalIntegrable (fun t : ℝ => 3 * t ^ 2 * D (t ^ 2 * x) + 2 * x * t ^ 4 * deriv D (t ^ 2 * x)) volume 0 1 := by
    have h1 := (hint1.const_mul 3).add (hint2.const_mul (2 * x))
    refine h1.congr fun t _ => by ring
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_sum
  simp only [one_pow, one_mul, zero_pow (by norm_num : 3 ≠ 0), zero_mul, sub_zero] at hval
  have hsplit : ∫ t in (0 : ℝ)..1, (3 * t ^ 2 * D (t ^ 2 * x) + 2 * x * t ^ 4 * deriv D (t ^ 2 * x)) =
      3 * (∫ t in (0 : ℝ)..1, t ^ 2 * D (t ^ 2 * x)) + 2 * x * (∫ t in (0 : ℝ)..1, t ^ 4 * deriv D (t ^ 2 * x)) := by
    have hrew : (fun t : ℝ => 3 * t ^ 2 * D (t ^ 2 * x) + 2 * x * t ^ 4 * deriv D (t ^ 2 * x)) =
        fun t : ℝ => 3 * (t ^ 2 * D (t ^ 2 * x)) + (2 * x) * (t ^ 4 * deriv D (t ^ 2 * x)) := by
      ext t; ring
    rw [hrew, intervalIntegral.integral_add (hint1.const_mul 3) (hint2.const_mul (2 * x)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

/-- **Local Langer equation implies matched actions** (`app_smooth.tex` Section `sec:smo-swc`,
Proof of Lemma `lem:cha-weber-coord`): if `η` is `C^1` on an open interval `I ∋ 0` and solves
`Lfun x ρ (η x) = Rfun q ustar ρ x` on `I` with `Hfac x ρ y > 0` on the integration segments
from `0` to `η x` and `qHadamard q ustar x`, then `Z_loc(u) = 2 ρ + (u - u_*) η(u - u_*)`
satisfies:
1. `4 u - Z_loc(u)^2 = (u - u_*) * Hfac (u - u_*) ρ (η (u - u_*))`;
2. On `u_* ≤ u` (`u - u_* ∈ I`), `Omod u (Z_loc u) = Omod u_* (2 ρ) + ∫ s in u_*..u, Real.arccos (q s / (2 * Real.sqrt s))`;
3. On `0 < u ≤ u_*` (`u - u_* ∈ I`, `ε ∈ {-1, 1}` with `ε * ρ > 0`),
   `Fmod u (ε * Z_loc u) = ∫ s in u..u_*, arccoshR (ε * q s / (2 * Real.sqrt s))`. -/
theorem local_weber_coord_eq_action {q η : ℝ → ℝ} {ustar ρ : ℝ} {I : Set ℝ}
    (hustar : ustar = ρ ^ 2) (hqu : q ustar = 2 * ρ)
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (h0I : (0 : ℝ) ∈ I)
    (hq_cd : ContDiffOn ℝ 2 q ((fun x => ustar + x) '' I))
    (hη_cd : ContDiffOn ℝ 1 η I)
    (hH_η : ∀ x ∈ I, ∀ y ∈ uIcc 0 (η x), 0 < Hfac x ρ y)
    (hH_q : ∀ x ∈ I, ∀ y ∈ uIcc 0 (qHadamard q ustar x), 0 < Hfac x ρ y)
    (hsol : ∀ x ∈ I, Lfun x ρ (η x) = Rfun q ustar ρ x) :
    let Z : ℝ → ℝ := fun u => 2 * ρ + (u - ustar) * η (u - ustar)
    (∀ u, 4 * u - Z u ^ 2 = (u - ustar) * Hfac (u - ustar) ρ (η (u - ustar))) ∧
    (∀ u, ustar ≤ u → u - ustar ∈ I →
      |Z u| ≤ 2 * Real.sqrt u ∧
      Omod u (Z u) = Omod ustar (2 * ρ) + ∫ s in ustar..u, Real.arccos (q s / (2 * Real.sqrt s))) ∧
    (∀ ε : ℝ, (ε = 1 ∨ ε = -1) → 0 < ε * ρ →
      ∀ u, 0 < u → u ≤ ustar → u - ustar ∈ I →
        2 * Real.sqrt u ≤ ε * Z u ∧
        Fmod u (ε * Z u) = ∫ s in u..ustar, arccoshR (ε * q s / (2 * Real.sqrt s))) := by
  intro Z
  -- 1. Factorisation
  have hfac : ∀ u, 4 * u - Z u ^ 2 = (u - ustar) * Hfac (u - ustar) ρ (η (u - ustar)) := by
    intro u
    have h := turn_factor_eq ρ (u - ustar) (η (u - ustar))
    have hu : ρ ^ 2 + (u - ustar) = u := by rw [← hustar]; ring
    simpa only [Z, hu] using h
  -- Auxiliary: `Dfun q ustar ρ` is `C^1` on `I`
  have hI_img_open : IsOpen ((fun x => ustar + x) '' I) := by
    have : (fun x => ustar + x) '' I = (fun u => u - ustar) ⁻¹' I := by
      ext u
      exact ⟨fun ⟨x, hx, he⟩ => by simpa [← he] using hx, fun hu => ⟨u - ustar, hu, by ring⟩⟩
    rw [this]; exact hI_open.preimage (continuous_id.sub continuous_const)
  have hq_deriv : ∀ u ∈ (fun x => ustar + x) '' I, HasDerivAt q (deriv q u) u := fun u hu =>
    ((hq_cd.differentiableOn (by norm_num) u hu).differentiableAt (hI_img_open.mem_nhds hu)).hasDerivAt
  have hq'_cd : ContDiffOn ℝ 1 (deriv q) ((fun x => ustar + x) '' I) := by
    have h2 : ContDiffOn ℝ ((1 : ℕ∞) + 1) q ((fun x => ustar + x) '' I) := hq_cd
    exact ((contDiffOn_succ_iff_derivWithin hI_img_open.uniqueDiffOn).mp h2).2.2.congr
      (fun u hu => (derivWithin_of_isOpen hI_img_open hu).symm)
  have hq1_cd : ContDiffOn ℝ 1 (qHadamard q ustar) I := by
    have hrew : qHadamard q ustar = fun x => ∫ t in Ioc (0 : ℝ) 1, deriv q (ustar + t * x) := by
      ext x; unfold qHadamard; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [hrew]
    refine ContDiffOn.parametric_integral hI_open isCompact_Icc Ioc_subset_Icc_self ?_ (by simp)
    refine hq'_cd.comp (contDiffOn_const.add (contDiffOn_snd.mul contDiffOn_fst)) ?_
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    refine ⟨t * x, ?_, rfl⟩
    have hconv := hI_conv h0I hx (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
    simpa [smul_eq_mul] using hconv
  have hD_cd : ContDiffOn ℝ 1 (Dfun q ustar ρ) I := by
    have hrew : Dfun q ustar ρ = fun x => qHadamard q ustar x *
        ∫ s in Ioc (0 : ℝ) 1, 1 / Real.sqrt (Hfac x ρ (s * qHadamard q ustar x)) := by
      ext x; unfold Dfun; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [hrew]
    refine hq1_cd.mul (ContDiffOn.parametric_integral hI_open isCompact_Icc Ioc_subset_Icc_self ?_ (by simp))
    have hH_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => Hfac p.1 ρ (p.2 * qHadamard q ustar p.1)) (I ×ˢ Icc 0 1) := by
      unfold Hfac
      have hq1p : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => qHadamard q ustar p.1) (I ×ˢ Icc 0 1) :=
        hq1_cd.comp contDiffOn_fst (fun p hp => hp.1)
      exact (contDiffOn_const.sub ((contDiffOn_const.mul (contDiffOn_snd.mul hq1p)))).sub
        (contDiffOn_fst.mul ((contDiffOn_snd.mul hq1p).pow 2))
    have hH_pos : ∀ p ∈ I ×ˢ Icc (0 : ℝ) 1, 0 < Hfac p.1 ρ (p.2 * qHadamard q ustar p.1) := by
      rintro ⟨x, s⟩ ⟨hx, hs⟩
      apply hH_q x hx
      rcases le_total 0 (qHadamard q ustar x) with h | h
      · rw [uIcc_of_le h]; exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      · rw [uIcc_of_ge h]; exact ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
    exact contDiffOn_const.div (hH_cd.sqrt (fun p hp => (hH_pos p hp).ne'))
      (fun p hp => (Real.sqrt_pos.mpr (hH_pos p hp)).ne')
  -- Key ODE identity on `I`: `(1/2) sqrt(H(x, ρ, η x)) * Z'(u) = ∫_{η x}^{q_1 x} H(x, ρ, y)^{-1/2} dy`
  have hLanger_ode : ∀ x ∈ I,
      (1 / 2) * Real.sqrt (Hfac x ρ (η x)) * (η x + x * deriv η x) =
        ∫ y in (η x)..(qHadamard q ustar x), 1 / Real.sqrt (Hfac x ρ y) := by
    intro x hx
    have hηd : HasDerivAt η (deriv η x) x :=
      ((hη_cd.differentiableOn one_ne_zero x hx).differentiableAt (hI_open.mem_nhds hx)).hasDerivAt
    have ⟨hLd, hLeul⟩ := euler_op_Lfun rfl hηd (hH_η x hx)
    have hsub_uIcc : uIcc 0 x ⊆ I := hI_conv.ordConnected.uIcc_subset h0I hx
    have ⟨hRd, hReul⟩ := euler_op_Rfun hI_open hsub_uIcc hD_cd
    have hev : (fun s => Lfun s ρ (η s)) =ᶠ[𝓝 x] (fun s => Rfun q ustar ρ s) := by
      filter_upwards [hI_open.mem_nhds hx] with s hs
      exact hsol s hs
    have hderiv_eq : ((1 / 2) * ∫ y in (0 : ℝ)..(η x), -(y ^ 2) / (2 * Real.sqrt (Hfac x ρ y))) +
        ((1 / 2) * Real.sqrt (Hfac x ρ (η x))) * deriv η x =
        2 * ∫ t in (0 : ℝ)..1, t ^ 4 * deriv (Dfun q ustar ρ) (t ^ 2 * x) :=
      (hLd.congr_of_eventuallyEq hev.symm).unique hRd
    have hval_eq : Lfun x ρ (η x) = Rfun q ustar ρ x := hsol x hx
    have hD_eq : (1 / 2) * Real.sqrt (Hfac x ρ (η x)) * (η x + x * deriv η x) +
        ∫ y in (0 : ℝ)..(η x), 1 / Real.sqrt (Hfac x ρ y) = Dfun q ustar ρ x := by
      unfold Rfun at hval_eq
      rw [hderiv_eq, hval_eq] at hLeul
      linarith only [hLeul, hReul]
    rw [Dfun_eq_integral] at hD_eq
    have hint1 : IntervalIntegrable (fun y => 1 / Real.sqrt (Hfac x ρ y)) volume 0 (η x) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
      intro y hy; exact (Real.sqrt_pos.mpr (hH_η x hx y hy)).ne'
    have hint2 : IntervalIntegrable (fun y => 1 / Real.sqrt (Hfac x ρ y)) volume (η x) (qHadamard q ustar x) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
      intro y hy
      have hmem : y ∈ uIcc 0 (η x) ∪ uIcc 0 (qHadamard q ustar x) := by
        rcases le_total 0 y with hy0 | hy0
        · rcases le_total (η x) (qHadamard q ustar x) with hle | hle
          · rw [uIcc_of_le hle] at hy
            exact Or.inr (by rw [uIcc_of_le (le_trans hy0 hy.2)]; exact ⟨hy0, hy.2⟩)
          · rw [uIcc_of_ge hle] at hy
            exact Or.inl (by rw [uIcc_of_le (le_trans hy0 hy.2)]; exact ⟨hy0, hy.2⟩)
        · rcases le_total (η x) (qHadamard q ustar x) with hle | hle
          · rw [uIcc_of_le hle] at hy
            exact Or.inl (by rw [uIcc_of_ge (le_trans hy.1 hy0)]; exact ⟨hy.1, hy0⟩)
          · rw [uIcc_of_ge hle] at hy
            exact Or.inr (by rw [uIcc_of_ge (le_trans hy.1 hy0)]; exact ⟨hy.1, hy0⟩)
      rcases hmem with h1 | h2
      · exact (Real.sqrt_pos.mpr (hH_η x hx y h1)).ne'
      · exact (Real.sqrt_pos.mpr (hH_q x hx y h2)).ne'
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    linarith
  -- Helper: `Hfac x ρ y > 0` on `uIcc (η x) (qHadamard q ustar x)`
  have hH_seg : ∀ x ∈ I, ∀ y ∈ uIcc (η x) (qHadamard q ustar x), 0 < Hfac x ρ y := by
    intro x hx y hy
    rcases le_total 0 y with hy0 | hy0
    · rcases le_total (η x) (qHadamard q ustar x) with hle | hle
      · rw [uIcc_of_le hle] at hy
        exact hH_q x hx y (by rw [uIcc_of_le (le_trans hy0 hy.2)]; exact ⟨hy0, hy.2⟩)
      · rw [uIcc_of_ge hle] at hy
        exact hH_η x hx y (by rw [uIcc_of_le (le_trans hy0 hy.2)]; exact ⟨hy0, hy.2⟩)
    · rcases le_total (η x) (qHadamard q ustar x) with hle | hle
      · rw [uIcc_of_le hle] at hy
        exact hH_η x hx y (by rw [uIcc_of_ge (le_trans hy.1 hy0)]; exact ⟨hy.1, hy0⟩)
      · rw [uIcc_of_ge hle] at hy
        exact hH_q x hx y (by rw [uIcc_of_ge (le_trans hy.1 hy0)]; exact ⟨hy.1, hy0⟩)
  -- Helper: Hadamard identity on `I`: `q (ustar + x) = 2 ρ + x * qHadamard q ustar x`
  have hq_had : ∀ x ∈ I, q (ustar + x) = 2 * ρ + x * qHadamard q ustar x := by
    intro x hx
    have hsub : uIcc ustar (ustar + x) ⊆ (fun s => ustar + s) '' I := by
      intro u hu
      refine ⟨u - ustar, ?_, by ring⟩
      have hconv := hI_conv.ordConnected.uIcc_subset h0I hx
      apply hconv
      rcases le_total 0 x with h | h
      · rw [uIcc_of_le (by linarith)] at hu; rw [uIcc_of_le h]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · rw [uIcc_of_ge (by linarith)] at hu; rw [uIcc_of_ge h]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [← hqu]
    exact hadamard_eq ((hq_cd.of_le (by norm_num)).mono hsub) (fun s hs => hq_deriv s (hsub hs))
  refine ⟨hfac, ?_, ?_⟩
  · -- 2. Oscillatory side `ustar ≤ u`
    intro u hu huI
    have hZ_le : |Z u| ≤ 2 * Real.sqrt u := by
      have h4 : 0 ≤ 4 * u - Z u ^ 2 := by
        rw [hfac u]
        exact mul_nonneg (by linarith) (hH_η (u - ustar) huI (η (u - ustar)) right_mem_uIcc).le
      have hu0 : 0 ≤ u := by rw [hustar] at hu; linarith [sq_nonneg ρ]
      have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by rw [mul_pow, Real.sq_sqrt hu0]; ring
      rw [abs_le]
      constructor <;> nlinarith only [h4, hsq, Real.sqrt_nonneg u]
    refine ⟨hZ_le, ?_⟩
    rcases hu.eq_or_lt with rfl | hult
    · simp [Z]
    · -- Prove by FTC on `s ∈ [ustar, u]`!
      have hI_seg : ∀ s ∈ Icc ustar u, s - ustar ∈ I := fun s hs =>
        hI_conv.ordConnected.uIcc_subset h0I huI (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hcont_O : ContinuousOn (fun s => Omod s (Z s)) (Icc ustar u) := by
        -- `s ↦ Omod s (Z s)` is continuous on `[ustar, u]`
        have hZ_cont : ContinuousOn Z (Icc ustar u) := by
          unfold Z
          refine continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul ?_)
          exact hη_cd.continuousOn.comp (continuousOn_id.sub continuousOn_const) hI_seg
        -- `Omod s z = ∫ t in z..(2√s), √(s - t^2/4) = (2√s - z) ∫ w in 0..1, √(s - (z + w(2√s - z))^2/4)`
        rw [continuousOn_iff_continuous_domRestrict]
        have hrew : (fun p : Icc ustar u => Omod p.1 (Z p.1)) =
            fun p : Icc ustar u => (2 * Real.sqrt p.1 - Z p.1) *
              ∫ w in (0 : ℝ)..1, Real.sqrt (p.1 - (Z p.1 + w * (2 * Real.sqrt p.1 - Z p.1)) ^ 2 / 4) := by
          ext ⟨s, hs⟩
          unfold Omod
          set d := 2 * Real.sqrt s - Z s with hd_def
          rcases eq_or_ne d 0 with hd | hd
          · have heq : 2 * Real.sqrt s = Z s := by linarith only [hd, hd_def]
            rw [heq, integral_same, hd, zero_mul]
          · have h1 := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
              (fun y => Real.sqrt (s - (Z s + y) ^ 2 / 4)) hd
            simp only [zero_mul, one_mul, smul_eq_mul] at h1
            have h2 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := d)
              (fun t => Real.sqrt (s - t ^ 2 / 4)) (Z s)
            simp only [add_zero, show Z s + d = 2 * Real.sqrt s by linarith only [hd_def]] at h2
            rw [← h2, h1]; field_simp
        change Continuous (fun p : Icc ustar u => Omod p.1 (Z p.1))
        rw [hrew]
        refine ((continuous_const.mul (Real.continuous_sqrt.comp continuous_subtype_val)).sub
          (continuousOn_iff_continuous_domRestrict.mp hZ_cont)).mul ?_
        refine continuous_integral_Icc_of_continuous zero_le_one ?_
        have hZc : Continuous (fun q : Icc ustar u × Icc (0 : ℝ) 1 => Z q.1.1) :=
          (continuousOn_iff_continuous_domRestrict.mp hZ_cont).comp continuous_fst
        have h1c : Continuous (fun q : Icc ustar u × Icc (0 : ℝ) 1 => (q.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have h2c : Continuous (fun q : Icc ustar u × Icc (0 : ℝ) 1 => (q.2 : ℝ)) :=
          continuous_subtype_val.comp continuous_snd
        exact (h1c.sub (((hZc.add (h2c.mul ((continuous_const.mul h1c.sqrt).sub hZc))).pow 2).div_const 4)).sqrt
      have hd_O : ∀ s ∈ Ioo ustar u, HasDerivAt (fun v => Omod v (Z v)) (Real.arccos (q s / (2 * Real.sqrt s))) s := by
        intro s hs
        have hxI : s - ustar ∈ I := hI_seg s ⟨hs.1.le, hs.2.le⟩
        have hs_pos : 0 < s := by rw [hustar] at hs; linarith [sq_nonneg ρ, hs.1]
        have hZ_lt : |Z s| < 2 * Real.sqrt s := by
          have h4 : 0 < 4 * s - Z s ^ 2 := by
            rw [hfac s]; exact mul_pos (by linarith [hs.1]) (hH_η (s - ustar) hxI (η (s - ustar)) right_mem_uIcc)
          have hsq : (2 * Real.sqrt s) ^ 2 = 4 * s := by rw [mul_pow, Real.sq_sqrt hs_pos.le]; ring
          rw [abs_lt]; constructor <;> nlinarith only [h4, hsq, Real.sqrt_nonneg s]
        -- Total derivative of `v ↦ Omod v (Z v)` at `s`
        have hZ_d : HasDerivAt Z (η (s - ustar) + (s - ustar) * deriv η (s - ustar)) s := by
          have hηd : HasDerivAt η (deriv η (s - ustar)) (s - ustar) :=
            ((hη_cd.differentiableOn one_ne_zero _ hxI).differentiableAt (hI_open.mem_nhds hxI)).hasDerivAt
          have hsub : HasDerivAt (fun v : ℝ => v - ustar) 1 s := by
            simpa using (hasDerivAt_id' s).sub_const ustar
          have hprod := hsub.mul (hηd.comp s hsub)
          have hfull := (hasDerivAt_const s (2 * ρ)).add hprod
          refine hfull.congr_deriv ?_; simp only [Function.comp_apply]; ring
        -- `Omod` is `C^1` at `(s, Z s)` since `Omod v z = v (arccos(z/(2√v)) - (z/(2√v)) √(1 - (z/(2√v))^2))` near `(s, Z s)`
        have hO_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Omod p.1 p.2) (s, Z s) := by
          have hev : (fun p : ℝ × ℝ => Omod p.1 p.2) =ᶠ[𝓝 (s, Z s)]
              (fun p : ℝ × ℝ => p.1 * (Real.arccos (p.2 / (2 * Real.sqrt p.1)) -
                (p.2 / (2 * Real.sqrt p.1)) * Real.sqrt (1 - (p.2 / (2 * Real.sqrt p.1)) ^ 2))) := by
            have hcont1 : ContinuousAt (fun p : ℝ × ℝ => p.1) (s, Z s) := continuousAt_fst
            have hcont2 : ContinuousAt (fun p : ℝ × ℝ => 2 * Real.sqrt p.1 - |p.2|) (s, Z s) := by fun_prop
            filter_upwards [Filter.Tendsto.eventually_const_lt hs_pos hcont1,
              Filter.Tendsto.eventually_const_lt (by linarith : 0 < 2 * Real.sqrt s - |Z s|) hcont2] with p hp1 hp2
            exact Omod_eq_arccos hp1 (by linarith)
          refine ContDiffAt.congr_of_eventuallyEq ?_ hev
          have ht_abs : |Z s / (2 * Real.sqrt s)| < 1 := by
            have h2s : 0 < 2 * Real.sqrt s := by positivity
            rw [abs_div, abs_of_pos h2s, div_lt_one h2s]; exact hZ_lt
          have hsq1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.sqrt p.1) (s, Z s) :=
            contDiffAt_fst.sqrt hs_pos.ne'
          have ht_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => p.2 / (2 * Real.sqrt p.1)) (s, Z s) :=
            contDiffAt_snd.div (contDiffAt_const.mul hsq1) (by positivity)
          have h1mt : 0 < 1 - (Z s / (2 * Real.sqrt s)) ^ 2 := by
            have := abs_lt.mp ht_abs; nlinarith only [this.1, this.2]
          have harc_base : ContDiffAt ℝ 1 Real.arccos (Z s / (2 * Real.sqrt s)) :=
            Real.contDiffAt_arccos (abs_lt.mp ht_abs).1.ne' (abs_lt.mp ht_abs).2.ne
          have harc : ContDiffAt ℝ 1 (Real.arccos ∘ fun p : ℝ × ℝ => p.2 / (2 * Real.sqrt p.1)) (s, Z s) :=
            harc_base.comp (s, Z s) ht_cd
          have hsq2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.sqrt (1 - (p.2 / (2 * Real.sqrt p.1)) ^ 2)) (s, Z s) :=
            (contDiffAt_const.sub (ht_cd.pow 2)).sqrt h1mt.ne'
          exact contDiffAt_fst.mul (harc.sub (ht_cd.mul hsq2))
        have hfd := (hO_cd.differentiableAt one_ne_zero).hasFDerivAt
        have hO1 : fderiv ℝ (fun p : ℝ × ℝ => Omod p.1 p.2) (s, Z s) (1, 0) = Real.arccos (Z s / (2 * Real.sqrt s)) := by
          have hc := hfd.comp s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (Z s))).hasFDerivAt
          have h := hc.hasDerivAt.unique (hasDerivAt_Omod_u hs_pos hZ_lt)
          dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply] at h
          rw [one_smul] at h
          exact h
        have hO2 : fderiv ℝ (fun p : ℝ × ℝ => Omod p.1 p.2) (s, Z s) (0, 1) = -(1 / 2) * Real.sqrt (4 * s - Z s ^ 2) := by
          have hc := hfd.comp (Z s) ((hasDerivAt_const (Z s) s).prodMk (hasDerivAt_id (Z s))).hasFDerivAt
          simpa using hc.hasDerivAt.unique (hasDerivAt_Omod_z hs_pos hZ_lt)
        have hcomp := (hfd.comp s ((hasDerivAt_id' s).prodMk hZ_d).hasFDerivAt).hasDerivAt
        refine hcomp.congr_deriv ?_
        have hsplit : ((1 : ℝ), η (s - ustar) + (s - ustar) * deriv η (s - ustar)) =
            (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (η (s - ustar) + (s - ustar) * deriv η (s - ustar)) • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        rw [hsplit, map_add, map_smul, map_smul, hO1, hO2]
        simp only [smul_eq_mul, one_mul]
        set x := s - ustar with hx_def
        have hx_pos : 0 < x := by linarith [hs.1]
        have hode := hLanger_ode x hxI
        have h4s : Real.sqrt (4 * s - Z s ^ 2) = Real.sqrt x * Real.sqrt (Hfac x ρ (η x)) := by
          rw [hfac s, Real.sqrt_mul hx_pos.le]
        have hint_arc : Real.sqrt x * ∫ y in (η x)..(qHadamard q ustar x), 1 / Real.sqrt (Hfac x ρ y) =
            Real.arccos (Z s / (2 * Real.sqrt s)) - Real.arccos (q s / (2 * Real.sqrt s)) := by
          have hd_arc : ∀ y ∈ uIcc (η x) (qHadamard q ustar x),
              HasDerivAt (fun w : ℝ => -Real.arccos ((2 * ρ + x * w) / (2 * Real.sqrt s)))
                (Real.sqrt x / Real.sqrt (Hfac x ρ y)) y := by
            intro y hy
            have hHpos : 0 < Hfac x ρ y := hH_seg x hxI y hy
            have h4y : 4 * s - (2 * ρ + x * y) ^ 2 = x * Hfac x ρ y := by
              have h := turn_factor_eq ρ x y
              have : ρ ^ 2 + x = s := by rw [← hustar, hx_def]; ring
              rwa [this] at h
            have h4y_pos : 0 < 4 * s - (2 * ρ + x * y) ^ 2 := by rw [h4y]; exact mul_pos hx_pos hHpos
            have h2s : 0 < 2 * Real.sqrt s := by positivity
            have hsq2s : (2 * Real.sqrt s) ^ 2 = 4 * s := by rw [mul_pow, Real.sq_sqrt hs_pos.le]; ring
            have habs : |(2 * ρ + x * y) / (2 * Real.sqrt s)| < 1 := by
              rw [abs_div, abs_of_pos h2s, div_lt_one h2s, abs_lt]
              constructor <;> nlinarith only [h4y_pos, hsq2s, h2s]
            have hlin : HasDerivAt (fun w : ℝ => (2 * ρ + x * w) / (2 * Real.sqrt s)) (x / (2 * Real.sqrt s)) y := by
              have h := ((hasDerivAt_const y (2 * ρ)).add ((hasDerivAt_id' y).const_mul x)).div_const (2 * Real.sqrt s)
              refine h.congr_deriv ?_; ring
            have harc := ((Real.hasDerivAt_arccos (abs_lt.mp habs).1.ne' (abs_lt.mp habs).2.ne).comp y hlin).neg
            refine harc.congr_deriv ?_
            have hsqrt_rel : Real.sqrt (1 - ((2 * ρ + x * y) / (2 * Real.sqrt s)) ^ 2) =
                Real.sqrt x * Real.sqrt (Hfac x ρ y) / (2 * Real.sqrt s) := by
              have h1 : 1 - ((2 * ρ + x * y) / (2 * Real.sqrt s)) ^ 2 = (x * Hfac x ρ y) / (2 * Real.sqrt s) ^ 2 := by
                field_simp; nlinarith only [h4y, hsq2s]
              rw [h1, Real.sqrt_div (mul_pos hx_pos hHpos).le, Real.sqrt_mul hx_pos.le, Real.sqrt_sq h2s.le]
            rw [hsqrt_rel]
            have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
            have hne1 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
            have hne2 : Real.sqrt (Hfac x ρ y) ≠ 0 := (Real.sqrt_pos.mpr hHpos).ne'
            have hne3 : 2 * Real.sqrt s ≠ 0 := h2s.ne'
            field_simp
            nlinarith only [hsqx]
          have hcont_i : ContinuousOn (fun y => Real.sqrt x / Real.sqrt (Hfac x ρ y)) (uIcc (η x) (qHadamard q ustar x)) := by
            refine continuousOn_const.div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
            intro y hy; exact (Real.sqrt_pos.mpr (hH_seg x hxI y hy)).ne'
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_arc hcont_i.intervalIntegrable
          have htop : 2 * ρ + x * qHadamard q ustar x = q s := by
            have := hq_had x hxI
            have hux : ustar + x = s := by rw [hx_def]; ring
            rw [hux] at this; exact this.symm
          have hbot : 2 * ρ + x * η x = Z s := rfl
          rw [htop, hbot] at hftc
          have hmul : (∫ y in (η x)..(qHadamard q ustar x), Real.sqrt x / Real.sqrt (Hfac x ρ y)) =
              Real.sqrt x * ∫ y in (η x)..(qHadamard q ustar x), 1 / Real.sqrt (Hfac x ρ y) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun y _ => by ring
          linarith only [hftc, hmul]
        have hprod_eq : (η x + x * deriv η x) * (-(1 / 2) * Real.sqrt (4 * s - Z s ^ 2)) =
            -(Real.sqrt x * ((1 / 2) * Real.sqrt (Hfac x ρ (η x)) * (η x + x * deriv η x))) := by
          rw [h4s]; ring
        rw [hode, hint_arc] at hprod_eq
        linarith only [hprod_eq]
      -- Integrability of `s ↦ arccos(q s / (2 √s))` on `[ustar, u]`
      have hint_arc_s : IntervalIntegrable (fun s => Real.arccos (q s / (2 * Real.sqrt s))) volume ustar u := by
        refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
        have hmeas : AEStronglyMeasurable (fun s => Real.arccos (q s / (2 * Real.sqrt s))) (volume.restrict (uIcc ustar u)) := by
          have hcont_ioo : ContinuousOn (fun s => Real.arccos (q s / (2 * Real.sqrt s))) (Ioo ustar u) := by
            have hsub : Ioo ustar u ⊆ (fun x => ustar + x) '' I := fun s hs =>
              ⟨s - ustar, hI_seg s ⟨hs.1.le, hs.2.le⟩, by ring⟩
            have hqc : ContinuousOn q (Ioo ustar u) := hq_cd.continuousOn.mono hsub
            refine Real.continuous_arccos.comp_continuousOn (hqc.div (Continuous.continuousOn (by fun_prop)) ?_)
            intro s hs
            have hs_pos : 0 < s := by rw [hustar] at hs; linarith [sq_nonneg ρ, hs.1]
            positivity
          rw [uIcc_of_le hult.le]
          have hae : Measure.restrict volume (Icc ustar u) = Measure.restrict volume (Ioo ustar u) :=
            Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc.symm
          rw [hae]
          exact hcont_ioo.aestronglyMeasurable measurableSet_Ioo
        refine MeasureTheory.Integrable.mono' (MeasureTheory.integrableOn_const (C := Real.pi)
          (hs := by rw [uIcc_of_le hult.le]; exact measure_Icc_lt_top.ne)) hmeas ?_
        filter_upwards with s
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.arccos_nonneg _)]
        exact Real.arccos_le_pi _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hult.le hcont_O hd_O hint_arc_s
      have hZ0 : Z ustar = 2 * ρ := by simp [Z]
      rw [hZ0] at hftc
      linarith
  · -- 3. Forbidden side `0 < u ≤ ustar` with `ε ∈ {1, -1}`, `ε * ρ > 0`
    intro ε hε hερ u hu0 hu huI
    have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hεsq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hZ_ge : 2 * Real.sqrt u ≤ ε * Z u := by
      have hI_seg : ∀ s ∈ Icc u ustar, s - ustar ∈ I := fun s hs =>
        hI_conv.ordConnected.uIcc_subset h0I huI (by rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hZ_cont : ContinuousOn (fun s => ε * Z s) (Icc u ustar) := by
        refine continuousOn_const.mul (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul ?_))
        exact hη_cd.continuousOn.comp (continuousOn_id.sub continuousOn_const) hI_seg
      have hne0 : ∀ s ∈ Icc u ustar, ε * Z s ≠ 0 := by
        intro s hs hzero
        have hZs0 : Z s = 0 := (mul_eq_zero.mp hzero).resolve_left hεne
        have h4 : 4 * s - Z s ^ 2 ≤ 0 := by
          rw [hfac s]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (hH_η (s - ustar) (hI_seg s hs) (η (s - ustar)) right_mem_uIcc).le
        rw [hZs0] at h4
        linarith [hs.1, hu0]
      have hpos_end : 0 < ε * Z ustar := by simp [Z]; linarith
      have hpos_u : 0 < ε * Z u := by
        by_contra hle
        push Not at hle
        have hmem : (0 : ℝ) ∈ Icc (ε * Z u) (ε * Z ustar) := ⟨hle, hpos_end.le⟩
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hu hZ_cont hmem
        exact hne0 s hs hs0
      have h4u : 4 * u ≤ (ε * Z u) ^ 2 := by
        have h4 : 4 * u - Z u ^ 2 ≤ 0 := by
          rw [hfac u]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hH_η (u - ustar) huI (η (u - ustar)) right_mem_uIcc).le
        rw [mul_pow, hεsq, one_mul]; linarith
      have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by rw [mul_pow, Real.sq_sqrt hu0.le]; ring
      nlinarith only [h4u, hsq, hpos_u, Real.sqrt_nonneg u]
    refine ⟨hZ_ge, ?_⟩
    rcases hu.eq_or_lt with rfl | hult
    · simp only [integral_same]
      have hZu : ε * Z u = 2 * Real.sqrt u := by
        have hZ0 : Z u = 2 * ρ := by simp [Z]
        rw [hZ0, hustar, Real.sqrt_sq_eq_abs]
        have hρ_abs : |ρ| = ε * ρ := by
          rcases hε with rfl | rfl
          · rw [one_mul] at hερ ⊢; exact abs_of_pos hερ
          · rw [neg_one_mul] at hερ ⊢; exact abs_of_neg (by linarith)
        linarith
      rw [hZu, Fmod_diag hu0.le]
    · -- Prove by FTC on `s ∈ [u, ustar]`!
      have hI_seg : ∀ s ∈ Icc u ustar, s - ustar ∈ I := fun s hs =>
        hI_conv.ordConnected.uIcc_subset h0I huI (by rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hZ_cont : ContinuousOn (fun s => ε * Z s) (Icc u ustar) := by
        refine continuousOn_const.mul (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul ?_))
        exact hη_cd.continuousOn.comp (continuousOn_id.sub continuousOn_const) hI_seg
      have hZ_pos_seg : ∀ s ∈ Icc u ustar, 0 < ε * Z s ∧ 4 * s ≤ (ε * Z s) ^ 2 := by
        intro s hs
        have h4s : 4 * s - Z s ^ 2 ≤ 0 := by
          rw [hfac s]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (hH_η (s - ustar) (hI_seg s hs) (η (s - ustar)) right_mem_uIcc).le
        have hsq : 4 * s ≤ (ε * Z s) ^ 2 := by rw [mul_pow, hεsq, one_mul]; linarith
        have hne0 : ∀ t ∈ Icc s ustar, ε * Z t ≠ 0 := by
          intro t ht hzero
          have hZt0 : Z t = 0 := (mul_eq_zero.mp hzero).resolve_left hεne
          have h4t : 4 * t - Z t ^ 2 ≤ 0 := by
            rw [hfac t]
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (hH_η (t - ustar) (hI_seg t ⟨le_trans hs.1 ht.1, ht.2⟩) (η (t - ustar)) right_mem_uIcc).le
          rw [hZt0] at h4t; linarith [ht.1, hs.1, hu0]
        have hpos_end : 0 < ε * Z ustar := by simp [Z]; linarith
        have hpos_s : 0 < ε * Z s := by
          by_contra hle; push Not at hle
          obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hs.2 (hZ_cont.mono (Icc_subset_Icc hs.1 le_rfl)) ⟨hle, hpos_end.le⟩
          exact hne0 t ht ht0
        exact ⟨hpos_s, hsq⟩
      have hcont_F : ContinuousOn (fun s => -Fmod s (ε * Z s)) (Icc u ustar) := by
        unfold Fmod Ftilde
        have hsq : ContinuousOn (fun s => Real.sqrt ((ε * Z s) ^ 2 - 4 * s)) (Icc u ustar) :=
          ((hZ_cont.pow 2).sub (continuousOn_const.mul continuousOn_id)).sqrt
        have hlog1 : ContinuousOn (fun s => Real.log (ε * Z s + Real.sqrt ((ε * Z s) ^ 2 - 4 * s))) (Icc u ustar) :=
          (hZ_cont.add hsq).log (fun s hs => (by have := (hZ_pos_seg s hs).1; positivity :
            0 < ε * Z s + Real.sqrt ((ε * Z s) ^ 2 - 4 * s)).ne')
        have hlog2 : ContinuousOn (fun s => Real.log s) (Icc u ustar) :=
          continuousOn_id.log (fun s hs => (lt_of_lt_of_le hu0 hs.1).ne')
        exact ((((hZ_cont.div_const 4).mul hsq).sub (continuousOn_id.mul hlog1)).add
          (continuousOn_id.mul continuousOn_const)).add ((continuousOn_const.mul continuousOn_id).mul hlog2) |>.neg
      have hd_F : ∀ s ∈ Ioo u ustar,
          HasDerivAt (fun v => -Fmod v (ε * Z v)) (arccoshR (ε * q s / (2 * Real.sqrt s))) s := by
        intro s hs
        have hs_pos : 0 < s := lt_trans hu0 hs.1
        have hxI : s - ustar ∈ I := hI_seg s ⟨hs.1.le, hs.2.le⟩
        set x := s - ustar with hx_def
        have hx_neg : x < 0 := by linarith [hs.2]
        have hZpos : 0 < ε * Z s := (hZ_pos_seg s ⟨hs.1.le, hs.2.le⟩).1
        have h4s_lt : 4 * s < (ε * Z s) ^ 2 := by
          have h4 : 4 * s - Z s ^ 2 < 0 := by
            rw [hfac s]
            exact mul_neg_of_neg_of_pos hx_neg (hH_η x hxI (η x) right_mem_uIcc)
          rw [mul_pow, hεsq, one_mul]; linarith
        have hZ_d : HasDerivAt (fun v => ε * Z v) (ε * (η x + x * deriv η x)) s := by
          have hηd : HasDerivAt η (deriv η x) x :=
            ((hη_cd.differentiableOn one_ne_zero _ hxI).differentiableAt (hI_open.mem_nhds hxI)).hasDerivAt
          have hsub : HasDerivAt (fun v : ℝ => v - ustar) 1 s := by
            simpa using (hasDerivAt_id' s).sub_const ustar
          have hfull := ((hasDerivAt_const s (2 * ρ)).add (hsub.mul (hηd.comp s hsub))).const_mul ε
          refine hfull.congr_deriv ?_; simp only [Function.comp_apply, hx_def]; ring
        have hF_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Fmod p.1 p.2) (s, ε * Z s) := by
          unfold Fmod Ftilde
          have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.sqrt (p.2 ^ 2 - 4 * p.1)) (s, ε * Z s) :=
            ((contDiffAt_snd.pow 2).sub (contDiffAt_const.mul contDiffAt_fst)).sqrt (by linarith)
          have h2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.log (p.2 + Real.sqrt (p.2 ^ 2 - 4 * p.1))) (s, ε * Z s) :=
            (contDiffAt_snd.add h1).log (by positivity : 0 < ε * Z s + Real.sqrt ((ε * Z s) ^ 2 - 4 * s)).ne'
          have h3 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.log p.1) (s, ε * Z s) :=
            contDiffAt_fst.log hs_pos.ne'
          fun_prop
        have hfd := (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
        have hF1 : fderiv ℝ (fun p : ℝ × ℝ => Fmod p.1 p.2) (s, ε * Z s) (1, 0) =
            -arccoshR (ε * Z s / (2 * Real.sqrt s)) := by
          have hFt := hasDerivAt_Ftilde_u hZpos h4s_lt
          have hlog : HasDerivAt (fun v => (1 / 2) * v * Real.log v) ((1 / 2) * Real.log s + 1 / 2) s := by
            have h1 := ((hasDerivAt_id' s).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_log hs_pos.ne')
            refine h1.congr_deriv ?_; field_simp
          have hFm : HasDerivAt (fun v => Fmod v (ε * Z s)) (-arccoshR (ε * Z s / (2 * Real.sqrt s))) s := by
            refine (hFt.add hlog).congr_deriv ?_
            rw [arccoshR_div_two_sqrt hs_pos h4s_lt.le hZpos,
              Real.log_div (by positivity : 0 < ε * Z s + Real.sqrt ((ε * Z s) ^ 2 - 4 * s)).ne' (by norm_num)]
            ring
          have hc := hfd.comp s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (ε * Z s))).hasFDerivAt
          simpa using hc.hasDerivAt.unique hFm
        have hF2 : fderiv ℝ (fun p : ℝ × ℝ => Fmod p.1 p.2) (s, ε * Z s) (0, 1) =
            (1 / 2) * Real.sqrt ((ε * Z s) ^ 2 - 4 * s) := by
          have hFm : HasDerivAt (Fmod s) ((1 / 2) * Real.sqrt ((ε * Z s) ^ 2 - 4 * s)) (ε * Z s) := by
            unfold Fmod
            simpa using (hasDerivAt_Ftilde_z hZpos h4s_lt).add_const ((1 / 2) * s * Real.log s)
          have hc := hfd.comp (ε * Z s) ((hasDerivAt_const (ε * Z s) s).prodMk (hasDerivAt_id (ε * Z s))).hasFDerivAt
          simpa using hc.hasDerivAt.unique hFm
        have hcomp := ((hfd.comp s ((hasDerivAt_id' s).prodMk hZ_d).hasFDerivAt).hasDerivAt).neg
        refine hcomp.congr_deriv ?_
        have hsplit : ((1 : ℝ), ε * (η x + x * deriv η x)) =
            (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (ε * (η x + x * deriv η x)) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        rw [hsplit, map_add, map_smul, map_smul, hF1, hF2]
        simp only [smul_eq_mul, one_mul]
        have hode := hLanger_ode x hxI
        have h4s : Real.sqrt ((ε * Z s) ^ 2 - 4 * s) = Real.sqrt (-x) * Real.sqrt (Hfac x ρ (η x)) := by
          have hrew : (ε * Z s) ^ 2 - 4 * s = (-x) * Hfac x ρ (η x) := by
            have := hfac s; rw [mul_pow, hεsq, one_mul]; linarith
          rw [hrew, Real.sqrt_mul (by linarith)]
        have hpos_seg_y : ∀ y ∈ uIcc (η x) (qHadamard q ustar x), 0 < ε * (2 * ρ + x * y) := by
          have hcont_y : ContinuousOn (fun y => ε * (2 * ρ + x * y)) (uIcc (η x) (qHadamard q ustar x)) := by fun_prop
          have hne_y : ∀ y ∈ uIcc (η x) (qHadamard q ustar x), ε * (2 * ρ + x * y) ≠ 0 := by
            intro y hy h0
            have h2y : 2 * ρ + x * y = 0 := (mul_eq_zero.mp h0).resolve_left hεne
            have h4y : 4 * s - (2 * ρ + x * y) ^ 2 = x * Hfac x ρ y := by
              have h := turn_factor_eq ρ x y
              have : ρ ^ 2 + x = s := by rw [← hustar, hx_def]; ring
              rwa [this] at h
            have hneg : x * Hfac x ρ y < 0 := mul_neg_of_neg_of_pos hx_neg (hH_seg x hxI y hy)
            rw [h2y] at h4y; linarith
          intro y hy
          by_contra hle; push Not at hle
          have hpos_η : 0 < ε * (2 * ρ + x * η x) := hZpos
          have hsub_uIcc : uIcc (η x) y ⊆ uIcc (η x) (qHadamard q ustar x) :=
            (convex_uIcc _ _).ordConnected.uIcc_subset left_mem_uIcc hy
          rcases le_total (η x) y with hly | hly
          · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hly (hcont_y.mono (by rw [← uIcc_of_le hly]; exact hsub_uIcc)) ⟨hle, hpos_η.le⟩
            exact hne_y w (hsub_uIcc (by rwa [uIcc_of_le hly])) hw0
          · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hly (hcont_y.mono (by rw [← uIcc_of_ge hly]; exact hsub_uIcc)) ⟨hle, hpos_η.le⟩
            exact hne_y w (hsub_uIcc (by rwa [uIcc_of_ge hly])) hw0
        have hint_cosh : Real.sqrt (-x) * ∫ y in (η x)..(qHadamard q ustar x), 1 / Real.sqrt (Hfac x ρ y) =
            ε * (arccoshR (ε * Z s / (2 * Real.sqrt s)) - arccoshR (ε * q s / (2 * Real.sqrt s))) := by
          have hd_c : ∀ y ∈ uIcc (η x) (qHadamard q ustar x),
              HasDerivAt (fun w : ℝ => -ε * arccoshR (ε * (2 * ρ + x * w) / (2 * Real.sqrt s)))
                (Real.sqrt (-x) / Real.sqrt (Hfac x ρ y)) y := by
            intro y hy
            have hHpos : 0 < Hfac x ρ y := hH_seg x hxI y hy
            have hpy : 0 < ε * (2 * ρ + x * y) := hpos_seg_y y hy
            have h4y : (ε * (2 * ρ + x * y)) ^ 2 - 4 * s = (-x) * Hfac x ρ y := by
              have h := turn_factor_eq ρ x y
              have : ρ ^ 2 + x = s := by rw [← hustar, hx_def]; ring
              rw [this] at h; rw [mul_pow, hεsq, one_mul]; linarith
            have h4y_pos : 0 < (ε * (2 * ρ + x * y)) ^ 2 - 4 * s := by
              rw [h4y]; exact mul_pos (by linarith) hHpos
            have hev_c : (fun w => -ε * arccoshR (ε * (2 * ρ + x * w) / (2 * Real.sqrt s))) =ᶠ[𝓝 y]
                (fun w => -ε * (Real.log (ε * (2 * ρ + x * w) + Real.sqrt ((ε * (2 * ρ + x * w)) ^ 2 - 4 * s)) -
                  Real.log 2 - (1 / 2) * Real.log s)) := by
              have hc1 : ContinuousAt (fun w => ε * (2 * ρ + x * w)) y := by fun_prop
              have hc2 : ContinuousAt (fun w => (ε * (2 * ρ + x * w)) ^ 2 - 4 * s) y := by fun_prop
              filter_upwards [Filter.Tendsto.eventually_const_lt hpy hc1,
                Filter.Tendsto.eventually_const_lt h4y_pos hc2] with w hw1 hw2
              rw [arccoshR_div_two_sqrt hs_pos (by linarith) hw1]
            refine HasDerivAt.congr_of_eventuallyEq ?_ hev_c
            have hlin : HasDerivAt (fun w => ε * (2 * ρ + x * w)) (ε * x) y := by
              have h := ((hasDerivAt_const y (2 * ρ)).add ((hasDerivAt_id' y).const_mul x)).const_mul ε
              refine h.congr_deriv ?_; ring
            have hsq_d : HasDerivAt (fun w => Real.sqrt ((ε * (2 * ρ + x * w)) ^ 2 - 4 * s))
                ((ε * (2 * ρ + x * y)) * (ε * x) / Real.sqrt ((ε * (2 * ρ + x * y)) ^ 2 - 4 * s)) y := by
              have h := ((hlin.pow 2).sub_const (4 * s)).sqrt h4y_pos.ne'
              refine h.congr_deriv ?_; simp only [Pi.pow_apply]; ring
            have hlog_d : HasDerivAt (fun w => Real.log (ε * (2 * ρ + x * w) +
                Real.sqrt ((ε * (2 * ρ + x * w)) ^ 2 - 4 * s)) - Real.log 2 - (1 / 2) * Real.log s)
                ((ε * x + (ε * (2 * ρ + x * y)) * (ε * x) / Real.sqrt ((ε * (2 * ρ + x * y)) ^ 2 - 4 * s)) /
                  (ε * (2 * ρ + x * y) + Real.sqrt ((ε * (2 * ρ + x * y)) ^ 2 - 4 * s))) y := by
              have h := (((hlin.add hsq_d).log (by positivity :
                0 < ε * (2 * ρ + x * y) + Real.sqrt ((ε * (2 * ρ + x * y)) ^ 2 - 4 * s)).ne').sub_const (Real.log 2)).sub_const
                  ((1 / 2) * Real.log s)
              exact h
            refine (hlog_d.const_mul (-ε)).congr_deriv ?_
            have hsqrt_rel : Real.sqrt ((ε * (2 * ρ + x * y)) ^ 2 - 4 * s) =
                Real.sqrt (-x) * Real.sqrt (Hfac x ρ y) := by
              rw [h4y, Real.sqrt_mul (by linarith)]
            rw [hsqrt_rel]
            have hsqx : Real.sqrt (-x) ^ 2 = -x := Real.sq_sqrt (by linarith)
            have hne1 : Real.sqrt (-x) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
            have hne2 : Real.sqrt (Hfac x ρ y) ≠ 0 := (Real.sqrt_pos.mpr hHpos).ne'
            have hne3 : ε * (2 * ρ + x * y) + Real.sqrt (-x) * Real.sqrt (Hfac x ρ y) ≠ 0 := by positivity
            field_simp
            rw [hεsq, hsqx]; ring
          have hcont_i : ContinuousOn (fun y => Real.sqrt (-x) / Real.sqrt (Hfac x ρ y)) (uIcc (η x) (qHadamard q ustar x)) := by
            refine continuousOn_const.div (Continuous.continuousOn (by unfold Hfac; fun_prop)) ?_
            intro y hy; exact (Real.sqrt_pos.mpr (hH_seg x hxI y hy)).ne'
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_c hcont_i.intervalIntegrable
          have htop : 2 * ρ + x * qHadamard q ustar x = q s := by
            have := hq_had x hxI
            have hux : ustar + x = s := by rw [hx_def]; ring
            rw [hux] at this; exact this.symm
          have hbot : 2 * ρ + x * η x = Z s := rfl
          rw [htop, hbot] at hftc
          have hmul : (∫ y in (η x)..(qHadamard q ustar x), Real.sqrt (-x) / Real.sqrt (Hfac x ρ y)) =
              Real.sqrt (-x) * ∫ y in (η x)..(qHadamard q ustar x), 1 / Real.sqrt (Hfac x ρ y) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun y _ => by ring
          linarith only [hftc, hmul]
        have h1 : (1 / 2) * Real.sqrt ((ε * Z s) ^ 2 - 4 * s) * (ε * (η x + x * deriv η x)) =
            ε * (Real.sqrt (-x) * ((1 / 2) * Real.sqrt (Hfac x ρ (η x)) * (η x + x * deriv η x))) := by
          rw [h4s]; ring
        rw [hode, hint_cosh] at h1
        have h1' : (1 / 2) * Real.sqrt ((ε * Z s) ^ 2 - 4 * s) * (ε * (η x + x * deriv η x)) =
            arccoshR (ε * Z s / (2 * Real.sqrt s)) - arccoshR (ε * q s / (2 * Real.sqrt s)) := by
          rw [h1, ← mul_assoc, ← sq, hεsq, one_mul]
        linarith only [h1']
      -- Integrability of `s ↦ arccoshR(ε * q s / (2 √s))` on `[u, ustar]`
      have hint_cosh_s : IntervalIntegrable (fun s => arccoshR (ε * q s / (2 * Real.sqrt s))) volume u ustar := by
        refine ContinuousOn.intervalIntegrable_of_Icc hult.le ?_
        have hsub : Icc u ustar ⊆ (fun x => ustar + x) '' I := fun s hs =>
          ⟨s - ustar, hI_seg s hs, by ring⟩
        have hqc : ContinuousOn q (Icc u ustar) := hq_cd.continuousOn.mono hsub
        have hrat : ContinuousOn (fun s => ε * q s / (2 * Real.sqrt s)) (Icc u ustar) := by
          refine (continuousOn_const.mul hqc).div (Continuous.continuousOn (by fun_prop)) ?_
          intro s hs; have hs_pos : 0 < s := lt_of_lt_of_le hu0 hs.1; positivity
        unfold arccoshR
        refine (hrat.add ((hrat.pow 2).sub continuousOn_const).sqrt).log ?_
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le hu0 hs.1
        have hqs_pos : 0 < ε * q s := by
          rcases hs.2.eq_or_lt with rfl | hslt
          · rw [hqu]; linarith
          · have hne_q : ∀ t ∈ Icc s ustar, ε * q t ≠ 0 := by
              intro t ht h0
              have hqt0 : q t = 0 := (mul_eq_zero.mp h0).resolve_left hεne
              have htx := hI_seg t ⟨le_trans hs.1 ht.1, ht.2⟩
              have hqt := hq_had (t - ustar) htx
              have h1 : ustar + (t - ustar) = t := by ring
              rw [h1] at hqt
              have h4t : 4 * t - q t ^ 2 = (t - ustar) * Hfac (t - ustar) ρ (qHadamard q ustar (t - ustar)) := by
                have h := turn_factor_eq ρ (t - ustar) (qHadamard q ustar (t - ustar))
                have h2 : ρ ^ 2 + (t - ustar) = t := by rw [← hustar]; ring
                rwa [h2, ← hqt] at h
              have hle0 : (t - ustar) * Hfac (t - ustar) ρ (qHadamard q ustar (t - ustar)) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (hH_q (t - ustar) htx _ right_mem_uIcc).le
              rw [hqt0] at h4t; linarith [ht.1, hs.1, hu0]
            by_contra hle; push Not at hle
            have hpos_end : 0 < ε * q ustar := by rw [hqu]; linarith
            obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hs.2
              ((continuousOn_const.mul hqc).mono (Icc_subset_Icc hs.1 le_rfl)) ⟨hle, hpos_end.le⟩
            exact hne_q t ht ht0
        exact (by positivity : 0 < ε * q s / (2 * Real.sqrt s) +
          Real.sqrt ((ε * q s / (2 * Real.sqrt s)) ^ 2 - 1)).ne'
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hult.le hcont_F hd_F hint_cosh_s
      have htop : Fmod ustar (ε * Z ustar) = 0 := by
        have hZu : ε * Z ustar = 2 * Real.sqrt ustar := by
          simp only [Z, sub_self, zero_mul, add_zero]
          rw [hustar, Real.sqrt_sq_eq_abs]
          have hρ_abs : |ρ| = ε * ρ := by
            rcases hε with rfl | rfl
            · rw [one_mul] at hερ ⊢; exact abs_of_pos hερ
            · rw [neg_one_mul] at hερ ⊢; exact abs_of_neg (by linarith)
          linarith
        rw [hZu, Fmod_diag (by rw [hustar]; exact sq_nonneg ρ)]
      linarith

end FormalResearch.JacobiEigenvectors.Charts
